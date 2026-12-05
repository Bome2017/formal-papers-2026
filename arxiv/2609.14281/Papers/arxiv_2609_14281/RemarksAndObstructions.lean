module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick White, "Tuza's Ryser-conjecture
   claim for four-partite hypergraphs with matching number two", arXiv:2609.14281,
   https://arxiv.org/abs/2609.14281. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.IntersectingFivePartite
public import PaperLib.Combinatorics.Hypergraph.ProjPlaneFour
public import Papers.arxiv_2609_14281.Basic
public import Papers.arxiv_2609_14281.MainTheorem

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Remarks, Threshold Obstructions, and Conditional Higher-Rank Bounds

This module formalizes Section 4 ("Remarks") of Patrick White's paper `arXiv:2609.14281`, together
with joint non-vacuity and sharpness of `ryser_four_two`, Remark 4.4's conditional `(r, 2)`
reduction and unconditional `(5, 2)` bound (`τ ≤ 9` via Tuza's `r = 5` intersecting theorem), and
exact edge counts documenting the Remark 4.2 discrepancy logged in `README.md#formalization-notes`.
All results are
proved under standard Lean axioms.

## Main declarations

- `msySix`, `msySixParts`: the `6`-edge Mansour–Song–Yuster intersecting `4`-partite `4`-uniform
  extremal on `Fin 4 × Fin 3`, with `matchingNum = 1`, `vertexCoverNum = 3`, edge count `6`,
  and two-part projections of edge count `6` and matching number `3` for all `i ≠ j`.
- `edgeSet_ncard_truncatedProjPlaneThree`, `twoPartProj_edgeSet_ncard_truncatedProjPlaneThree`:
  exact edge counts showing `truncatedProjPlaneThree` has `9` hyperedges and projects to `K_{3,3}`
  (`9` edges) in every `2 | 2` split rather than `8` edges (`K_{3,3}` minus an edge), while
  `msySix` projects to `6` edges; both extremals nonetheless have projected matching number `3`.
- `disjointDoubleCopy`, `disjointDoubleParts`: disjoint double copy `H ⊔ H` on `V ⊕ V` and its
  inherited `r`-partition, proving additivity of `matchingNum`, `vertexCoverNum`, and
  `twoPartProj.matchingNum`.
- `msySixDouble`, `truncatedProjPlaneThreeDouble`, `mainTheorem_tight_and_nonvacuous`: double-copy
  threshold obstructions achieving `IsPartite 4`, `ν = 2`, `τ = 6`, and projected matching number
  `6` in every `2 | 2` split, witnessing joint non-vacuity and tightness of `ryser_four_two`.
- `disjointNeighborhood_bound_of_matchingNum_le_two`,
  `vertexCoverNum_le_two_mul_sub_one_of_intersecting_bound`,
  `vertexCoverNum_le_seven_of_isPartite_four_matchingNum_le_two`,
  `vertexCoverNum_le_nine_of_isPartite_five_matchingNum_le_two`,
  `remarkFourFour_five_two_nonvacuous`: Remark 4.4 disjointness-neighborhood reduction for general
  `r ≥ 2` assuming `Hypergraph.IntersectingRyserConjectureFor r`, its `r = 4` instantiation
  (`τ ≤ 7`), its unconditional `r = 5` instantiation (`τ ≤ 9`) via Tuza's intersecting `r = 5`
  theorem, and non-vacuity witness `disjointDoubleCopy truncatedProjPlaneFour`.

## Source correspondence

- `arXiv:2609.14281`, Section 4, Remark 4.1 (`ryser42.tex:177-179`): `msySix`,
  `truncatedProjPlaneThree`, `disjointDoubleCopy`, `msySixDouble`,
  `truncatedProjPlaneThreeDouble`.
- `arXiv:2609.14281`, Section 4, Remark 4.2 (`ryser42.tex:181-183`):
  `twoPartProj_matchingNum_msySix`, `msySixDouble_twoPartProj_matchingNum`,
  `truncatedProjPlaneThreeDouble_twoPartProj_matchingNum`, `edgeSet_ncard_msySix`,
  `twoPartProj_edgeSet_ncard_msySix`, `edgeSet_ncard_truncatedProjPlaneThree`,
  `twoPartProj_edgeSet_ncard_truncatedProjPlaneThree`.
- `arXiv:2609.14281`, Section 4, Remark 4.4 (`ryser42.tex:189-191`):
  `disjointNeighborhood_bound_of_matchingNum_le_two`,
  `vertexCoverNum_le_two_mul_sub_one_of_intersecting_bound`,
  `vertexCoverNum_le_seven_of_isPartite_four_matchingNum_le_two`,
  `vertexCoverNum_le_nine_of_isPartite_five_matchingNum_le_two`,
  `remarkFourFour_five_two_nonvacuous`.

## Formalization Notes

- Remark 4.2 (`ryser42.tex:182`) states that each intersecting extremal named in Remark 4.1
  projects to `K_{3,3}` minus an edge (`8` edges); in fact `msySix` has `6` edges and projects to
  `6` edges in every `2 | 2` split (`twoPartProj_edgeSet_ncard_msySix`), while
  `truncatedProjPlaneThree` has `9` edges and projects to `K_{3,3}` (`9` edges) in every `2 | 2`
  split (`twoPartProj_edgeSet_ncard_truncatedProjPlaneThree`). Both extremals still have projected
  matching number `3`, so Remark 4.2's conclusion `ν(B_∅) = 6` for both double copies holds.
-/

public section

open scoped Finset

namespace Papers.arxiv_2609_14281

open Hypergraph

section MansourSongYuster

/-- The `6`-edge Mansour–Song–Yuster intersecting `4`-partite `4`-uniform hypergraph on
`Fin 4 × Fin 3`, whose hyperedges are `{(0, u), (1, v), (2, u + v), (3, 2 * u + v)}` for
`u, v : Fin 3` with `u.val + v.val ≤ 2`. -/
def msySix : Hypergraph (Fin 4 × Fin 3) where
  vertexSet := Set.univ
  edgeSet :=
    {e | ∃ u v : Fin 3, u.val + v.val ≤ 2 ∧ e = {(0, u), (1, v), (2, u + v), (3, 2 * u + v)}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `msySix` is `Set.univ`. -/
@[simp]
theorem msySix_vertexSet : V(msySix) = Set.univ := by rfl

/-- The hyperedge set of `msySix`. -/
theorem msySix_edgeSet :
    E(msySix) =
      {e | ∃ u v : Fin 3, u.val + v.val ≤ 2 ∧
        e = {(0, u), (1, v), (2, u + v), (3, 2 * u + v)}} := by rfl

/-- Membership characterization for `E(msySix)`. -/
@[simp, grind =]
theorem mem_msySix_edgeSet_iff {e : Set (Fin 4 × Fin 3)} :
    e ∈ E(msySix) ↔
      ∃ u v : Fin 3, u.val + v.val ≤ 2 ∧
        e = {(0, u), (1, v), (2, u + v), (3, 2 * u + v)} := by rfl

/-- The canonical `4`-partition `fun i ↦ {x : Fin 4 × Fin 3 | x.1 = i}` of `msySix`. -/
def msySixParts : Fin 4 → Set (Fin 4 × Fin 3) :=
  fun i ↦ {x | x.1 = i}

/-- Definitional unfolding of `msySixParts`. -/
lemma msySixParts_def : msySixParts = fun i : Fin 4 ↦ {x : Fin 4 × Fin 3 | x.1 = i} := by rfl

/-- Evaluation of `msySixParts` at `i : Fin 4`. -/
@[simp]
theorem msySixParts_apply (i : Fin 4) : msySixParts i = {x : Fin 4 × Fin 3 | x.1 = i} := by rfl

/-- `msySix` is `4`-partite with explicit partition `msySixParts`. -/
theorem isPartiteWith_msySix : msySix.IsPartiteWith msySixParts := by
  rw [isPartiteWith_def]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨k, y⟩ hi hj
    simp only [msySixParts_apply, Set.mem_ofPred_eq] at hi hj
    exact hij (hi.symm.trans hj)
  · ext ⟨i, y⟩
    simp
  · intro e he i
    rw [mem_msySix_edgeSet_iff] at he
    obtain ⟨u, v, -, rfl⟩ := he
    fin_cases i
    · refine ⟨(0, u), ⟨by simp, by simp⟩, fun ⟨k, y⟩ ⟨hy, hk⟩ ↦ ?_⟩
      simp only [msySixParts_apply, Set.mem_ofPred_eq] at hk; subst hk; simp_all
    · refine ⟨(1, v), ⟨by simp, by simp⟩, fun ⟨k, y⟩ ⟨hy, hk⟩ ↦ ?_⟩
      simp only [msySixParts_apply, Set.mem_ofPred_eq] at hk; subst hk; simp_all
    · refine ⟨(2, u + v), ⟨by simp, by simp⟩, fun ⟨k, y⟩ ⟨hy, hk⟩ ↦ ?_⟩
      simp only [msySixParts_apply, Set.mem_ofPred_eq] at hk; subst hk; simp_all
    · refine ⟨(3, 2 * u + v), ⟨by simp, by simp⟩, fun ⟨k, y⟩ ⟨hy, hk⟩ ↦ ?_⟩
      simp only [msySixParts_apply, Set.mem_ofPred_eq] at hk; subst hk; simp_all

/-- `msySix` is `4`-partite. -/
theorem isPartite_msySix : msySix.IsPartite 4 :=
  isPartiteWith_msySix.isPartite

/-- Every two hyperedges of `msySix` intersect. -/
theorem intersecting_msySix : E(msySix).Intersecting := by
  rw [Set.intersecting_iff_pairwise_not_disjoint]
  refine ⟨?_, ?_⟩
  · rintro e₁ he₁ e₂ he₂ -
    rw [mem_msySix_edgeSet_iff] at he₁ he₂
    obtain ⟨u₁, v₁, huv₁, rfl⟩ := he₁
    obtain ⟨u₂, v₂, huv₂, rfl⟩ := he₂
    have hcoord :
        u₁ = u₂ ∨ v₁ = v₂ ∨ u₁ + v₁ = u₂ + v₂ ∨ 2 * u₁ + v₁ = 2 * u₂ + v₂ := by
      revert u₁ v₁ u₂ v₂
      decide
    rw [Set.not_disjoint_iff]
    rcases hcoord with h0 | h1 | h2 | h3
    · exact ⟨(0, u₁), by simp, by simp [h0]⟩
    · exact ⟨(1, v₁), by simp, by simp [h1]⟩
    · exact ⟨(2, u₁ + v₁), by simp, by simp [h2]⟩
    · exact ⟨(3, 2 * u₁ + v₁), by simp, by simp [h3]⟩
  · intro hbot
    have hmem : ({(0, 0), (1, 0), (2, 0), (3, 0)} : Set (Fin 4 × Fin 3)) ∈ E(msySix) := by
      rw [mem_msySix_edgeSet_iff]
      exact ⟨0, 0, by decide, by simp⟩
    rw [hbot, Set.mem_singleton_iff] at hmem
    exact (Set.insert_nonempty _ _).ne_empty hmem

/-- The extended matching number of `msySix` is `1`. -/
@[simp]
theorem matchingNum_msySix : msySix.matchingNum = 1 := by
  refine le_antisymm (matchingNum_le_one_of_intersecting intersecting_msySix) ?_
  have hM : msySix.IsMatching {{(0, 0), (1, 0), (2, 0), (3, 0)}} :=
    ⟨Set.singleton_subset_iff.mpr
        (by rw [mem_msySix_edgeSet_iff]; exact ⟨0, 0, by decide, by simp⟩),
      Set.pairwise_singleton _ _⟩
  simpa using hM.encard_le_matchingNum

private def msyIdx : Fin 6 → Fin 3 × Fin 3
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 0)
  | 4 => (1, 1)
  | 5 => (2, 0)

private def msyCoord (i : Fin 4) (u v : Fin 3) : Fin 3 :=
  match i with
  | 0 => u
  | 1 => v
  | 2 => u + v
  | 3 => 2 * u + v

private def msyEdge (t : Fin 6) : Set (Fin 4 × Fin 3) :=
  let u := (msyIdx t).1
  let v := (msyIdx t).2
  {(0, u), (1, v), (2, u + v), (3, 2 * u + v)}

private def msyEdgeMem (t : Fin 6) (x : Fin 4 × Fin 3) : Bool :=
  let u := (msyIdx t).1
  let v := (msyIdx t).2
  x = (0, u) || x = (1, v) || x = (2, u + v) || x = (3, 2 * u + v)

private lemma mem_msyEdge_iff {t : Fin 6} {x : Fin 4 × Fin 3} :
    x ∈ msyEdge t ↔ msyEdgeMem t x = true := by
  simp [msyEdge, msyEdgeMem, or_assoc]

private lemma msyEdge_mem_edgeSet (t : Fin 6) : msyEdge t ∈ E(msySix) := by
  rw [mem_msySix_edgeSet_iff]
  refine ⟨(msyIdx t).1, (msyIdx t).2, ?_, rfl⟩
  fin_cases t <;> decide

private lemma msyEdgeSet_eq_range : E(msySix) = Set.range msyEdge := by
  ext e
  rw [mem_msySix_edgeSet_iff, Set.mem_range]
  constructor
  · rintro ⟨u, v, huv, rfl⟩
    fin_cases u <;> fin_cases v <;>
      first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
      | exact absurd huv (by decide)
  · rintro ⟨t, rfl⟩
    exact mem_msySix_edgeSet_iff.mp (msyEdge_mem_edgeSet t)

private lemma exists_msyEdge_avoid (a b : Fin 4 × Fin 3) :
    ∃ t : Fin 6, a ∉ msyEdge t ∧ b ∉ msyEdge t := by
  have hdec :
      ∃ t : Fin 6, msyEdgeMem t a = false ∧ msyEdgeMem t b = false := by
    revert a b
    decide
  obtain ⟨t, ha, hb⟩ := hdec
  refine ⟨t, ?_, ?_⟩
  · simp [mem_msyEdge_iff, ha]
  · simp [mem_msyEdge_iff, hb]

/-- The extended vertex-cover number of `msySix` is `3`. -/
@[simp]
theorem vertexCoverNum_msySix : msySix.vertexCoverNum = 3 := by
  refine le_antisymm ?_ ?_
  · exact isPartite_msySix.vertexCoverNum_le_three_of_intersecting
      (Set.toFinite _) intersecting_msySix
  · refine le_sInf fun _ ⟨T, hT, hm⟩ ↦ hm ▸ ?_
    by_contra! hlt
    have hTle : T.encard ≤ 2 := Order.le_of_lt_add_one (show T.encard < (2 : ℕ∞) + 1 from hlt)
    have hTfin : T.Finite := Set.finite_of_encard_le_coe hTle
    have hcard : hTfin.toFinset.card ≤ 2 := by
      simpa [hTfin.encard_eq_coe_toFinset_card] using hTle
    obtain ⟨a, b, hTab⟩ : ∃ a b : Fin 4 × Fin 3, T ⊆ {a, b} := by
      rcases hc : hTfin.toFinset.card with _ | _ | _ | _
      · exact ⟨(0, 0), (0, 0), fun x hx ↦
          absurd ((hTfin.mem_toFinset).mpr hx) (by simp [Finset.card_eq_zero.mp hc])⟩
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
        exact ⟨a, a, fun x hx ↦ by simpa [ha] using (hTfin.mem_toFinset).mpr hx⟩
      · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hc
        exact ⟨a, b, fun x hx ↦ by simpa [hab] using (hTfin.mem_toFinset).mpr hx⟩
      · omega
    obtain ⟨t, hat, hbt⟩ := exists_msyEdge_avoid a b
    obtain ⟨x, hxe, hxT⟩ := hT _ (msyEdge_mem_edgeSet t)
    rcases hTab hxT with rfl | rfl
    · exact hat hxe
    · exact hbt hxe

private lemma msyCoord_mem_msyEdge (t : Fin 6) (k : Fin 4) :
    (k, msyCoord k (msyIdx t).1 (msyIdx t).2) ∈ msyEdge t := by
  fin_cases k <;> simp [msyCoord, msyEdge]

private lemma eq_msyCoord_of_mem_msyEdge {t : Fin 6} {x : Fin 4 × Fin 3} (hx : x ∈ msyEdge t) :
    x.2 = msyCoord x.1 (msyIdx t).1 (msyIdx t).2 := by
  simp only [msyEdge, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

private lemma msyIdx_inj_of_two_coords {i j : Fin 4} (hij : i ≠ j) {s t : Fin 6}
    (hi : msyCoord i (msyIdx s).1 (msyIdx s).2 = msyCoord i (msyIdx t).1 (msyIdx t).2)
    (hj : msyCoord j (msyIdx s).1 (msyIdx s).2 = msyCoord j (msyIdx t).1 (msyIdx t).2) :
    s = t := by
  revert i j s t
  decide

private def msyProjEdge (i j : Fin 4) (t : Fin 6) : Set (Fin 4 × Fin 3) :=
  msyEdge t ∩ (msySixParts i ∪ msySixParts j)

private lemma msyProjEdge_range (i j : Fin 4) :
    Set.range (msyProjEdge i j) = E(msySix.twoPartProj msySixParts i j) := by
  ext b
  rw [Set.mem_range, mem_twoPartProj_edgeSet_iff, msyEdgeSet_eq_range]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨msyEdge t, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩

private lemma msyProjEdge_injective {i j : Fin 4} (hij : i ≠ j) :
    Function.Injective (msyProjEdge i j) := by
  intro s t heq
  have his : (i, msyCoord i (msyIdx s).1 (msyIdx s).2) ∈ msyProjEdge i j s :=
    ⟨msyCoord_mem_msyEdge s i, Or.inl (by simp)⟩
  have hjs : (j, msyCoord j (msyIdx s).1 (msyIdx s).2) ∈ msyProjEdge i j s :=
    ⟨msyCoord_mem_msyEdge s j, Or.inr (by simp)⟩
  rw [heq] at his hjs
  exact msyIdx_inj_of_two_coords hij
    (eq_msyCoord_of_mem_msyEdge his.1) (eq_msyCoord_of_mem_msyEdge hjs.1)

/-- `msySix` has exactly `6` hyperedges. -/
theorem edgeSet_ncard_msySix : E(msySix).ncard = 6 := by
  have hinj : Function.Injective msyEdge := fun s t heq ↦ by
    apply msyProjEdge_injective (by decide : (0 : Fin 4) ≠ 1)
    simp only [msyProjEdge, heq]
  rw [msyEdgeSet_eq_range, Set.ncard_range_of_injective hinj, Nat.card_fin]

/-- Every two-part projection of `msySix` onto distinct parts `i ≠ j` has exactly `6` edges (not
`8` as `K_{3,3}` minus an edge). -/
theorem twoPartProj_edgeSet_ncard_msySix {i j : Fin 4} (hij : i ≠ j) :
    E(msySix.twoPartProj msySixParts i j).ncard = 6 := by
  rw [← msyProjEdge_range i j, Set.ncard_range_of_injective (msyProjEdge_injective hij),
    Nat.card_fin]

private def msyProjTriple (i j : Fin 4) : Fin 3 → Fin 6 :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then ![2, 4, 5]
  else if i = 0 ∨ j = 0 then ![0, 3, 5]
  else ![0, 1, 2]

private lemma msyProjTriple_inj {i j : Fin 4} (hij : i ≠ j) :
    Function.Injective
      (fun t ↦ msyCoord i (msyIdx (msyProjTriple i j t)).1 (msyIdx (msyProjTriple i j t)).2) ∧
    Function.Injective
      (fun t ↦ msyCoord j (msyIdx (msyProjTriple i j t)).1 (msyIdx (msyProjTriple i j t)).2) := by
  dsimp only [Function.Injective]
  revert i j hij
  decide

/-- Every two-part projection of `msySix` onto distinct parts `i ≠ j` has extended matching number
`3`. -/
theorem twoPartProj_matchingNum_msySix {i j : Fin 4} (hij : i ≠ j) :
    (msySix.twoPartProj msySixParts i j).matchingNum = 3 := by
  let B := msySix.twoPartProj msySixParts i j
  have hBp : B.IsPartite 2 := isPartiteWith_msySix.twoPartProj_isPartite hij
  have hpart_card : ∀ k : Fin 4, (msySixParts k).encard = 3 := fun k ↦ by
    have hrange : Set.range (fun y : Fin 3 ↦ (k, y)) = msySixParts k := by
      ext ⟨a, y⟩
      simp [eq_comm]
    have hinj : Function.Injective (fun y : Fin 3 ↦ (k, y)) :=
      fun y₁ y₂ h ↦ (Prod.ext_iff.mp h).2
    rw [← hrange, ← Set.image_univ, hinj.encard_image]
    simp
  have hle : B.matchingNum ≤ 3 := by
    have hmul : (2 : ℕ∞) * B.matchingNum ≤ V(B).encard := hBp.mul_matchingNum_le_encard_vertexSet
    have hV6 : V(B).encard ≤ 6 := by
      rw [show V(B) = msySixParts i ∪ msySixParts j from twoPartProj_vertexSet _ _ _ _]
      calc (msySixParts i ∪ msySixParts j).encard
          ≤ (msySixParts i).encard + (msySixParts j).encard := Set.encard_union_le _ _
        _ = 3 + 3 := by rw [hpart_card i, hpart_card j]
        _ = 6 := rfl
    have h2le6 : (2 : ℕ∞) * B.matchingNum ≤ 6 := hmul.trans hV6
    have hfin : B.matchingNum < ⊤ := matchingNum_lt_top (Set.toFinite _)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    rw [← hm] at h2le6 ⊢
    norm_cast at h2le6 ⊢
    omega
  have hge : 3 ≤ B.matchingNum := by
    let idx : Fin 3 → Fin 6 := msyProjTriple i j
    let b : Fin 3 → Set (Fin 4 × Fin 3) := fun t ↦ msyProjEdge i j (idx t)
    have hmem : ∀ t : Fin 3, b t ∈ E(B) := fun t ↦
      mem_twoPartProj_edgeSet_iff.mpr ⟨msyEdge (idx t), msyEdge_mem_edgeSet (idx t), rfl⟩
    have hmem_coord : ∀ (t : Fin 3) (x : Fin 4 × Fin 3),
        x ∈ b t →
          (x.1 = i ∨ x.1 = j) ∧ x.2 = msyCoord x.1 (msyIdx (idx t)).1 (msyIdx (idx t)).2 := by
      intro t x hx
      have hx_parts : x.1 = i ∨ x.1 = j := by
        simpa [msySixParts_apply] using hx.2
      exact ⟨hx_parts, eq_msyCoord_of_mem_msyEdge hx.1⟩
    obtain ⟨hi_inj, hj_inj⟩ := msyProjTriple_inj hij
    have hdisj : ∀ {s t : Fin 3}, s ≠ t → Disjoint (b s) (b t) := fun {s t} hst ↦ by
      rw [Set.disjoint_left]
      intro x hxs hxt
      obtain ⟨hk, hxs'⟩ := hmem_coord s x hxs
      obtain ⟨-, hxt'⟩ := hmem_coord t x hxt
      have heq :
          msyCoord x.1 (msyIdx (idx s)).1 (msyIdx (idx s)).2 =
            msyCoord x.1 (msyIdx (idx t)).1 (msyIdx (idx t)).2 :=
        hxs'.symm.trans hxt'
      rcases hk with hxi | hxj
      · rw [hxi] at heq; exact hst (hi_inj heq)
      · rw [hxj] at heq; exact hst (hj_inj heq)
    have hbinj : Function.Injective b := fun s t heq ↦ by
      by_contra hst
      have hx : (i, msyCoord i (msyIdx (idx s)).1 (msyIdx (idx s)).2) ∈ b s :=
        ⟨msyCoord_mem_msyEdge (idx s) i, Or.inl (by simp)⟩
      exact Set.disjoint_left.mp (hdisj hst) hx (heq ▸ hx)
    have hM : B.IsMatching (Set.range b) :=
      ⟨by rintro _ ⟨t, rfl⟩; exact hmem t,
        by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne; exact hdisj (fun h ↦ hne (congrArg b h))⟩
    have hcard3 : (Set.range b).encard = 3 := by
      rw [← Set.image_univ, hbinj.encard_image]
      simp
    exact hcard3 ▸ hM.encard_le_matchingNum
  exact le_antisymm hle hge

end MansourSongYuster

section TruncatedProjPlaneEdgeCount

private def pg23Coord (i : Fin 4) (u v : Fin 3) : Fin 3 :=
  match i with
  | 0 => u
  | 1 => v
  | 2 => u + v
  | 3 => u - v

private def pg23Edge (p : Fin 3 × Fin 3) : Set (Fin 4 × Fin 3) :=
  {(0, p.1), (1, p.2), (2, p.1 + p.2), (3, p.1 - p.2)}

private lemma pg23EdgeSet_eq_range : E(truncatedProjPlaneThree) = Set.range pg23Edge := by
  ext e
  rw [mem_truncatedProjPlaneThree_edgeSet_iff, Set.mem_range]
  exact ⟨fun ⟨u, v, h⟩ ↦ ⟨(u, v), h.symm⟩, fun ⟨p, h⟩ ↦ ⟨p.1, p.2, h.symm⟩⟩

private lemma pg23Coord_mem_pg23Edge (p : Fin 3 × Fin 3) (k : Fin 4) :
    (k, pg23Coord k p.1 p.2) ∈ pg23Edge p := by
  fin_cases k <;> simp [pg23Coord, pg23Edge]

private lemma eq_pg23Coord_of_mem_pg23Edge {p : Fin 3 × Fin 3} {x : Fin 4 × Fin 3}
    (hx : x ∈ pg23Edge p) : x.2 = pg23Coord x.1 p.1 p.2 := by
  simp only [pg23Edge, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

private lemma pg23_inj_of_two_coords {i j : Fin 4} (hij : i ≠ j) {p q : Fin 3 × Fin 3}
    (hi : pg23Coord i p.1 p.2 = pg23Coord i q.1 q.2)
    (hj : pg23Coord j p.1 p.2 = pg23Coord j q.1 q.2) :
    p = q := by
  revert i j p q
  decide

private def pg23ProjEdge (i j : Fin 4) (p : Fin 3 × Fin 3) : Set (Fin 4 × Fin 3) :=
  pg23Edge p ∩ (truncatedProjPlaneThreeParts i ∪ truncatedProjPlaneThreeParts j)

private lemma pg23ProjEdge_range (i j : Fin 4) :
    Set.range (pg23ProjEdge i j) =
      E(truncatedProjPlaneThree.twoPartProj truncatedProjPlaneThreeParts i j) := by
  ext b
  rw [Set.mem_range, mem_twoPartProj_edgeSet_iff, pg23EdgeSet_eq_range]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨pg23Edge p, ⟨p, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, rfl⟩

private lemma pg23ProjEdge_injective {i j : Fin 4} (hij : i ≠ j) :
    Function.Injective (pg23ProjEdge i j) := by
  intro p q heq
  have hip : (i, pg23Coord i p.1 p.2) ∈ pg23ProjEdge i j p :=
    ⟨pg23Coord_mem_pg23Edge p i, Or.inl (by simp)⟩
  have hjp : (j, pg23Coord j p.1 p.2) ∈ pg23ProjEdge i j p :=
    ⟨pg23Coord_mem_pg23Edge p j, Or.inr (by simp)⟩
  rw [heq] at hip hjp
  exact pg23_inj_of_two_coords hij
    (eq_pg23Coord_of_mem_pg23Edge hip.1) (eq_pg23Coord_of_mem_pg23Edge hjp.1)

/-- `truncatedProjPlaneThree` has exactly `9` hyperedges. -/
theorem edgeSet_ncard_truncatedProjPlaneThree : E(truncatedProjPlaneThree).ncard = 9 := by
  have hinj : Function.Injective pg23Edge := fun p q heq ↦ by
    apply pg23ProjEdge_injective (by decide : (0 : Fin 4) ≠ 1)
    simp only [pg23ProjEdge, heq]
  rw [pg23EdgeSet_eq_range, Set.ncard_range_of_injective hinj, Nat.card_prod, Nat.card_fin]

/-- Every two-part projection of `truncatedProjPlaneThree` onto distinct parts `i ≠ j` has `9`
edges (`K_{3,3}`, rather than `8` = `K_{3,3}` minus an edge). -/
theorem twoPartProj_edgeSet_ncard_truncatedProjPlaneThree {i j : Fin 4} (hij : i ≠ j) :
    E(truncatedProjPlaneThree.twoPartProj truncatedProjPlaneThreeParts i j).ncard = 9 := by
  rw [← pg23ProjEdge_range i j, Set.ncard_range_of_injective (pg23ProjEdge_injective hij),
    Nat.card_prod, Nat.card_fin]

end TruncatedProjPlaneEdgeCount

section DisjointDoubleCopy

/-- The disjoint union of two isomorphic copies of a hypergraph `H` on the sum type `V ⊕ V`. -/
def disjointDoubleCopy {V : Type*} (H : Hypergraph V) : Hypergraph (V ⊕ V) where
  vertexSet := Sum.inl '' V(H) ∪ Sum.inr '' V(H)
  edgeSet := (fun e ↦ Sum.inl '' e) '' E(H) ∪ (fun e ↦ Sum.inr '' e) '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · exact (Set.image_mono (H.subset_vertexSet_of_mem_edgeSet he)).trans Set.subset_union_left
    · exact (Set.image_mono (H.subset_vertexSet_of_mem_edgeSet he)).trans Set.subset_union_right

/-- The vertex set of `disjointDoubleCopy H` is `Sum.inl '' V(H) ∪ Sum.inr '' V(H)`. -/
@[simp]
theorem disjointDoubleCopy_vertexSet {V : Type*} (H : Hypergraph V) :
    V(disjointDoubleCopy H) = Sum.inl '' V(H) ∪ Sum.inr '' V(H) := by rfl

/-- The hyperedge set of `disjointDoubleCopy H`. -/
theorem disjointDoubleCopy_edgeSet {V : Type*} (H : Hypergraph V) :
    E(disjointDoubleCopy H) =
      (fun e ↦ Sum.inl '' e) '' E(H) ∪ (fun e ↦ Sum.inr '' e) '' E(H) := by rfl

/-- Membership characterization for `E(disjointDoubleCopy H)`. -/
@[simp, grind =]
theorem mem_disjointDoubleCopy_edgeSet_iff {V : Type*} {H : Hypergraph V} {f : Set (V ⊕ V)} :
    f ∈ E(disjointDoubleCopy H) ↔
      (∃ e ∈ E(H), Sum.inl '' e = f) ∨ (∃ e ∈ E(H), Sum.inr '' e = f) := by rfl

/-- The doubled `r`-partition on `V ⊕ V` induced by `P : Fin r → Set V`. -/
def disjointDoubleParts {V : Type*} {r : ℕ} (P : Fin r → Set V) : Fin r → Set (V ⊕ V) :=
  fun i ↦ Sum.inl '' P i ∪ Sum.inr '' P i

/-- Definitional unfolding of `disjointDoubleParts`. -/
lemma disjointDoubleParts_def {V : Type*} {r : ℕ} (P : Fin r → Set V) :
    disjointDoubleParts P = fun i ↦ Sum.inl '' P i ∪ Sum.inr '' P i := by rfl

/-- Evaluation of `disjointDoubleParts P` at `i : Fin r`. -/
@[simp]
theorem disjointDoubleParts_apply {V : Type*} {r : ℕ} (P : Fin r → Set V) (i : Fin r) :
    disjointDoubleParts P i = Sum.inl '' P i ∪ Sum.inr '' P i := by rfl

private lemma disjoint_inl_image_inr_image {V : Type*} (A B : Set V) :
    Disjoint (Sum.inl '' A) (Sum.inr '' B) :=
  Set.disjoint_left.mpr fun _ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ↦ Sum.inl_ne_inr (h₁.trans h₂.symm)

private lemma inl_image_ne_inr_image_of_nonempty {V : Type*} {A B : Set V} (hA : A.Nonempty) :
    Sum.inl '' A ≠ Sum.inr '' B := fun heq ↦ by
  obtain ⟨a, ha⟩ := hA
  have hmem : Sum.inl a ∈ Sum.inr '' B := heq ▸ ⟨a, ha, rfl⟩
  obtain ⟨_, _, h⟩ := hmem
  exact Sum.inr_ne_inl h

private lemma inl_image_inter_union {V : Type*} (e A B : Set V) :
    (Sum.inl '' e) ∩ (Sum.inl '' A ∪ Sum.inr '' B) = Sum.inl '' (e ∩ A) := by
  ext x
  rcases x with v | v <;> simp

private lemma inr_image_inter_union {V : Type*} (e A B : Set V) :
    (Sum.inr '' e) ∩ (Sum.inl '' A ∪ Sum.inr '' B) = Sum.inr '' (e ∩ B) := by
  ext x
  rcases x with v | v <;> simp

/-- `disjointDoubleCopy H` preserves an explicit `r`-partition `P` via `disjointDoubleParts P`. -/
theorem isPartiteWith_disjointDoubleCopy {V : Type*} {H : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} (hP : H.IsPartiteWith P) :
    (disjointDoubleCopy H).IsPartiteWith (disjointDoubleParts P) := by
  rw [isPartiteWith_def]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, disjointDoubleParts_apply, disjointDoubleParts_apply]
    refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact Set.disjoint_union_right.mpr
        ⟨(hP.part_disjoint hij).image Sum.inl_injective.injOn (Set.subset_univ _)
            (Set.subset_univ _),
          disjoint_inl_image_inr_image (P i) (P j)⟩
    · exact Set.disjoint_union_right.mpr
        ⟨(disjoint_inl_image_inr_image (P j) (P i)).symm,
          (hP.part_disjoint hij).image Sum.inr_injective.injOn (Set.subset_univ _)
            (Set.subset_univ _)⟩
  · ext x
    simp only [Set.mem_iUnion, disjointDoubleParts_apply, disjointDoubleCopy_vertexSet,
      Set.mem_union, Set.mem_image, ← hP.iUnion_eq]
    rcases x with v | v <;> simp
  · intro f hf i
    rw [mem_disjointDoubleCopy_edgeSet_iff] at hf
    rcases hf with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · obtain ⟨v, ⟨hve, hvP⟩, hvuniq⟩ := hP.exists_unique_mem he i
      refine ⟨Sum.inl v, ⟨⟨v, hve, rfl⟩, Or.inl ⟨v, hvP, rfl⟩⟩, ?_⟩
      rintro _ ⟨⟨w, hwe, rfl⟩, hwP⟩
      rcases hwP with ⟨w', hw'P, hw'eq⟩ | ⟨_, _, hw'eq⟩
      · exact congrArg Sum.inl (hvuniq w ⟨hwe, (Sum.inl.inj hw'eq) ▸ hw'P⟩)
      · exact absurd hw'eq Sum.inr_ne_inl
    · obtain ⟨v, ⟨hve, hvP⟩, hvuniq⟩ := hP.exists_unique_mem he i
      refine ⟨Sum.inr v, ⟨⟨v, hve, rfl⟩, Or.inr ⟨v, hvP, rfl⟩⟩, ?_⟩
      rintro _ ⟨⟨w, hwe, rfl⟩, hwP⟩
      rcases hwP with ⟨_, _, hw'eq⟩ | ⟨w', hw'P, hw'eq⟩
      · exact absurd hw'eq Sum.inl_ne_inr
      · exact congrArg Sum.inr (hvuniq w ⟨hwe, (Sum.inr.inj hw'eq) ▸ hw'P⟩)

/-- `disjointDoubleCopy H` preserves `r`-partiteness. -/
theorem isPartite_disjointDoubleCopy {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hp : H.IsPartite r) : (disjointDoubleCopy H).IsPartite r := by
  obtain ⟨P, hP⟩ := isPartite_iff_exists_isPartiteWith.mp hp
  exact (isPartiteWith_disjointDoubleCopy hP).isPartite

private lemma disjointDoubleCopy_isMatching_union {V : Type*} {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) {M₁ M₂ : Set (Set V)}
    (hM₁ : H.IsMatching M₁) (hM₂ : H.IsMatching M₂) :
    (disjointDoubleCopy H).IsMatching
        ((fun e ↦ Sum.inl '' e) '' M₁ ∪ (fun e ↦ Sum.inr '' e) '' M₂) ∧
      ((fun e ↦ Sum.inl '' e) '' M₁ ∪ (fun e ↦ Sum.inr '' e) '' M₂).encard =
        M₁.encard + M₂.encard := by
  let L : Set (Set (V ⊕ V)) := (fun e ↦ Sum.inl '' e) '' M₁
  let R : Set (Set (V ⊕ V)) := (fun e ↦ Sum.inr '' e) '' M₂
  have hmatch : (disjointDoubleCopy H).IsMatching (L ∪ R) := by
    refine ⟨?_, ?_⟩
    · rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
      · exact Or.inl ⟨e, hM₁.1 he, rfl⟩
      · exact Or.inr ⟨e, hM₂.1 he, rfl⟩
    · rintro _ (⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩) _ (⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩) hne12
      · have he12 : e₁ ≠ e₂ := fun heq ↦ hne12 (congrArg (Sum.inl '' ·) heq)
        exact (hM₁.2 he₁ he₂ he12).image Sum.inl_injective.injOn
          (Set.subset_univ _) (Set.subset_univ _)
      · exact disjoint_inl_image_inr_image e₁ e₂
      · exact (disjoint_inl_image_inr_image e₂ e₁).symm
      · have he12 : e₁ ≠ e₂ := fun heq ↦ hne12 (congrArg (Sum.inr '' ·) heq)
        exact (hM₂.2 he₁ he₂ he12).image Sum.inr_injective.injOn
          (Set.subset_univ _) (Set.subset_univ _)
  have hdisj : Disjoint L R := by
    rw [Set.disjoint_left]
    rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, _, heq⟩
    exact inl_image_ne_inr_image_of_nonempty (hne e₁ (hM₁.1 he₁)) heq.symm
  have hcard : (L ∪ R).encard = M₁.encard + M₂.encard := by
    have hunion := Set.encard_union_add_encard_inter L R
    rw [hdisj.inter_eq, Set.encard_empty, add_zero] at hunion
    have hL : L.encard = M₁.encard := Sum.inl_injective.image_injective.encard_image M₁
    have hR : R.encard = M₂.encard := Sum.inr_injective.image_injective.encard_image M₂
    rw [hunion, hL, hR]
  exact ⟨hmatch, hcard⟩

/-- For any hypergraph `H` with nonempty hyperedges, the extended matching number of
`disjointDoubleCopy H` equals `H.matchingNum + H.matchingNum`. -/
theorem matchingNum_disjointDoubleCopy {V : Type*} {H : Hypergraph V} (hne : H.HasNonemptyEdges) :
    (disjointDoubleCopy H).matchingNum = H.matchingNum + H.matchingNum := by
  refine le_antisymm ?_ ?_
  · rw [matchingNum_def]
    refine sSup_le ?_
    rintro _ ⟨M, hM, rfl⟩
    let M₁ : Set (Set V) := {e ∈ E(H) | Sum.inl '' e ∈ M}
    let M₂ : Set (Set V) := {e ∈ E(H) | Sum.inr '' e ∈ M}
    have hM₁ : H.IsMatching M₁ := by
      refine ⟨fun _ he ↦ he.1, fun e₁ he₁ e₂ he₂ he12 ↦ ?_⟩
      have him : (Sum.inl '' e₁ : Set (V ⊕ V)) ≠ Sum.inl '' e₂ :=
        fun h ↦ he12 ((Sum.inl_injective (α := V) (β := V)).image_injective h)
      exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        Set.disjoint_left.mp (hM.2 he₁.2 he₂.2 him) ⟨v, hv₁, rfl⟩ ⟨v, hv₂, rfl⟩
    have hM₂ : H.IsMatching M₂ := by
      refine ⟨fun _ he ↦ he.1, fun e₁ he₁ e₂ he₂ he12 ↦ ?_⟩
      have him : (Sum.inr '' e₁ : Set (V ⊕ V)) ≠ Sum.inr '' e₂ :=
        fun h ↦ he12 ((Sum.inr_injective (α := V) (β := V)).image_injective h)
      exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        Set.disjoint_left.mp (hM.2 he₁.2 he₂.2 him) ⟨v, hv₁, rfl⟩ ⟨v, hv₂, rfl⟩
    let L : Set (Set (V ⊕ V)) := (fun e ↦ Sum.inl '' e) '' M₁
    let R : Set (Set (V ⊕ V)) := (fun e ↦ Sum.inr '' e) '' M₂
    have hMeq : L ∪ R = M := by
      ext f
      constructor
      · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
        · exact he.2
        · exact he.2
      · intro hfM
        have hfE := hM.1 hfM
        rw [mem_disjointDoubleCopy_edgeSet_iff] at hfE
        rcases hfE with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · exact Or.inl ⟨e, ⟨he, hfM⟩, rfl⟩
        · exact Or.inr ⟨e, ⟨he, hfM⟩, rfl⟩
    have hcard := (disjointDoubleCopy_isMatching_union hne hM₁ hM₂).2
    rw [hMeq] at hcard
    rw [hcard]
    exact add_le_add hM₁.encard_le_matchingNum hM₂.encard_le_matchingNum
  · by_cases hfin : H.matchingNum < ⊤
    · obtain ⟨M, hM, hMcard⟩ := exists_finset_matching_encard_eq_matchingNum hfin
      have hU := disjointDoubleCopy_isMatching_union hne hM hM
      calc
        H.matchingNum + H.matchingNum = (M.card : ℕ∞) + (M.card : ℕ∞) := by rw [hMcard]
        _ = (M : Set (Set V)).encard + (M : Set (Set V)).encard := by
          rw [Set.encard_coe_eq_coe_finsetCard]
        _ = ((fun e ↦ Sum.inl '' e) '' (M : Set (Set V)) ∪
              (fun e ↦ Sum.inr '' e) '' (M : Set (Set V))).encard := hU.2.symm
        _ ≤ (disjointDoubleCopy H).matchingNum := hU.1.encard_le_matchingNum
    · have htop : H.matchingNum = ⊤ := top_le_iff.mp (not_lt.mp hfin)
      have hle : H.matchingNum ≤ (disjointDoubleCopy H).matchingNum := by
        rw [matchingNum_def]
        refine sSup_le ?_
        rintro _ ⟨M, hM, rfl⟩
        have hU := disjointDoubleCopy_isMatching_union hne hM (isMatching_empty H)
        have hcard :
            ((fun e ↦ Sum.inl '' e) '' M ∪
              (fun e ↦ Sum.inr '' e) '' (∅ : Set (Set V))).encard = M.encard := by
          simpa using hU.2
        exact hcard ▸ hU.1.encard_le_matchingNum
      rw [htop, top_add]
      exact htop ▸ hle

/-- For any hypergraph `H`, the extended vertex-cover number of `disjointDoubleCopy H` equals
`H.vertexCoverNum + H.vertexCoverNum`. -/
theorem vertexCoverNum_disjointDoubleCopy {V : Type*} (H : Hypergraph V) :
    (disjointDoubleCopy H).vertexCoverNum = H.vertexCoverNum + H.vertexCoverNum := by
  refine le_antisymm ?_ ?_
  · by_cases htop : H.vertexCoverNum = ⊤
    · rw [htop, top_add]
      exact le_top
    · have hcov_ne : (Set.encard '' {T : Set V | H.IsVertexCover T}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact htop (by rw [vertexCoverNum_def, hemp, sInf_empty])
      obtain ⟨T, hT, hTeq⟩ := csInf_mem hcov_ne
      have hT₂ : (disjointDoubleCopy H).IsVertexCover (Sum.inl '' T ∪ Sum.inr '' T) := by
        rw [isVertexCover_iff]
        intro f hf
        rw [mem_disjointDoubleCopy_edgeSet_iff] at hf
        rcases hf with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        · obtain ⟨v, hve, hvT⟩ := hT e he
          exact ⟨Sum.inl v, ⟨v, hve, rfl⟩, Or.inl ⟨v, hvT, rfl⟩⟩
        · obtain ⟨v, hve, hvT⟩ := hT e he
          exact ⟨Sum.inr v, ⟨v, hve, rfl⟩, Or.inr ⟨v, hvT, rfl⟩⟩
      calc
        (disjointDoubleCopy H).vertexCoverNum ≤ (Sum.inl '' T ∪ Sum.inr '' T).encard :=
          hT₂.vertexCoverNum_le_encard
        _ ≤ (Sum.inl '' T).encard + (Sum.inr '' T).encard := Set.encard_union_le _ _
        _ = T.encard + T.encard := by
          rw [Sum.inl_injective.encard_image, Sum.inr_injective.encard_image]
        _ = H.vertexCoverNum + H.vertexCoverNum := by rw [hTeq, ← vertexCoverNum_def]
  · rw [vertexCoverNum_def]
    refine le_sInf ?_
    rintro _ ⟨T, hT, rfl⟩
    let T₁ : Set V := Sum.inl ⁻¹' T
    let T₂ : Set V := Sum.inr ⁻¹' T
    have hT₁ : H.IsVertexCover T₁ := by
      rw [isVertexCover_iff]
      intro e he
      obtain ⟨x, hx, hxT⟩ := hT (Sum.inl '' e) (Or.inl ⟨e, he, rfl⟩)
      obtain ⟨v, hve, rfl⟩ := hx
      exact ⟨v, hve, hxT⟩
    have hT₂ : H.IsVertexCover T₂ := by
      rw [isVertexCover_iff]
      intro e he
      obtain ⟨x, hx, hxT⟩ := hT (Sum.inr '' e) (Or.inr ⟨e, he, rfl⟩)
      obtain ⟨v, hve, rfl⟩ := hx
      exact ⟨v, hve, hxT⟩
    have hdisj : Disjoint (Sum.inl '' T₁) (Sum.inr '' T₂) :=
      disjoint_inl_image_inr_image T₁ T₂
    have hsub : Sum.inl '' T₁ ∪ Sum.inr '' T₂ ⊆ T := by
      rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> exact hv
    have hunion := Set.encard_union_add_encard_inter (Sum.inl '' T₁) (Sum.inr '' T₂)
    rw [hdisj.inter_eq, Set.encard_empty, add_zero] at hunion
    calc
      H.vertexCoverNum + H.vertexCoverNum ≤ T₁.encard + T₂.encard :=
        add_le_add hT₁.vertexCoverNum_le_encard hT₂.vertexCoverNum_le_encard
      _ = (Sum.inl '' T₁).encard + (Sum.inr '' T₂).encard := by
        rw [Sum.inl_injective.encard_image, Sum.inr_injective.encard_image]
      _ = (Sum.inl '' T₁ ∪ Sum.inr '' T₂).encard := hunion.symm
      _ ≤ T.encard := Set.encard_le_encard hsub

/-- Two-part projections commute with `disjointDoubleCopy`. -/
theorem twoPartProj_disjointDoubleCopy {V : Type*} (H : Hypergraph V) {r : ℕ}
    (P : Fin r → Set V) (i j : Fin r) :
    (disjointDoubleCopy H).twoPartProj (disjointDoubleParts P) i j =
      disjointDoubleCopy (H.twoPartProj P i j) := by
  ext x
  · simp only [twoPartProj_vertexSet, disjointDoubleCopy_vertexSet, disjointDoubleParts_apply]
    rcases x with v | v <;> simp [Set.mem_image]
  · simp only [mem_twoPartProj_edgeSet_iff, mem_disjointDoubleCopy_edgeSet_iff,
      disjointDoubleParts_apply]
    have hparts :
        (Sum.inl '' P i ∪ Sum.inr '' P i) ∪ (Sum.inl '' P j ∪ Sum.inr '' P j) =
          Sum.inl '' (P i ∪ P j) ∪ Sum.inr '' (P i ∪ P j) := by
      ext y
      rcases y with v | v <;> simp
    rw [hparts]
    constructor
    · rintro ⟨f, ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩, rfl⟩
      · refine Or.inl ⟨e ∩ (P i ∪ P j), ⟨e, he, rfl⟩, ?_⟩
        exact (inl_image_inter_union e (P i ∪ P j) (P i ∪ P j)).symm
      · refine Or.inr ⟨e ∩ (P i ∪ P j), ⟨e, he, rfl⟩, ?_⟩
        exact (inr_image_inter_union e (P i ∪ P j) (P i ∪ P j)).symm
    · rintro (⟨_, ⟨e, he, rfl⟩, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl '' e, Or.inl ⟨e, he, rfl⟩,
          inl_image_inter_union e (P i ∪ P j) (P i ∪ P j)⟩
      · exact ⟨Sum.inr '' e, Or.inr ⟨e, he, rfl⟩,
          inr_image_inter_union e (P i ∪ P j) (P i ∪ P j)⟩

/-- Every two-part projection (`i ≠ j`) of `disjointDoubleCopy H` has matching number equal to
twice the projected matching number of `H`. -/
theorem twoPartProj_matchingNum_disjointDoubleCopy {V : Type*} {H : Hypergraph V} {r : ℕ}
    {P : Fin r → Set V} (hP : H.IsPartiteWith P) {i j : Fin r} (hij : i ≠ j) :
    ((disjointDoubleCopy H).twoPartProj (disjointDoubleParts P) i j).matchingNum =
      (H.twoPartProj P i j).matchingNum + (H.twoPartProj P i j).matchingNum := by
  rw [twoPartProj_disjointDoubleCopy]
  exact matchingNum_disjointDoubleCopy
    ((hP.twoPartProj_isPartiteWith hij).hasNonemptyEdges (by decide))

end DisjointDoubleCopy

section ThresholdObstructions

/-- Disjoint double copy of the `6`-edge Mansour–Song–Yuster extremal `msySix`. -/
def msySixDouble : Hypergraph ((Fin 4 × Fin 3) ⊕ (Fin 4 × Fin 3)) :=
  disjointDoubleCopy msySix

/-- Definitional unfolding of `msySixDouble`. -/
lemma msySixDouble_def : msySixDouble = disjointDoubleCopy msySix := by rfl

/-- `msySixDouble` is `4`-partite. -/
theorem msySixDouble_isPartite : msySixDouble.IsPartite 4 :=
  isPartite_disjointDoubleCopy isPartite_msySix

/-- `msySixDouble` has extended matching number `2`. -/
theorem msySixDouble_matchingNum : msySixDouble.matchingNum = 2 := by
  rw [msySixDouble_def,
    matchingNum_disjointDoubleCopy (isPartite_msySix.hasNonemptyEdges (by decide)),
    matchingNum_msySix]
  rfl

/-- `msySixDouble` has extended vertex-cover number `6`. -/
theorem msySixDouble_vertexCoverNum : msySixDouble.vertexCoverNum = 6 := by
  rw [msySixDouble_def, vertexCoverNum_disjointDoubleCopy, vertexCoverNum_msySix]
  rfl

/-- Every `2 | 2` projection (`i ≠ j`) of `msySixDouble` has matching number `6`, sitting one
below the `ν(B_∅) ≥ 7` threshold in the proof of `ryser_four_two`. -/
theorem msySixDouble_twoPartProj_matchingNum {i j : Fin 4} (hij : i ≠ j) :
    (msySixDouble.twoPartProj (disjointDoubleParts msySixParts) i j).matchingNum = 6 := by
  rw [msySixDouble_def, twoPartProj_matchingNum_disjointDoubleCopy isPartiteWith_msySix hij,
    twoPartProj_matchingNum_msySix hij]
  rfl

/-- Disjoint double copy of `truncatedProjPlaneThree` (the truncated projective plane `PG(2, 3)`
minus a point, `18` hyperedges on `24` vertices). -/
def truncatedProjPlaneThreeDouble : Hypergraph ((Fin 4 × Fin 3) ⊕ (Fin 4 × Fin 3)) :=
  disjointDoubleCopy truncatedProjPlaneThree

/-- Definitional unfolding of `truncatedProjPlaneThreeDouble`. -/
lemma truncatedProjPlaneThreeDouble_def :
    truncatedProjPlaneThreeDouble = disjointDoubleCopy truncatedProjPlaneThree := by rfl

/-- `truncatedProjPlaneThreeDouble` is `4`-partite. -/
theorem truncatedProjPlaneThreeDouble_isPartite : truncatedProjPlaneThreeDouble.IsPartite 4 :=
  isPartite_disjointDoubleCopy isPartite_truncatedProjPlaneThree

/-- `truncatedProjPlaneThreeDouble` has extended matching number `2`. -/
theorem truncatedProjPlaneThreeDouble_matchingNum :
    truncatedProjPlaneThreeDouble.matchingNum = 2 := by
  rw [truncatedProjPlaneThreeDouble_def,
    matchingNum_disjointDoubleCopy
      (isPartite_truncatedProjPlaneThree.hasNonemptyEdges (by decide)),
    matchingNum_truncatedProjPlaneThree]
  rfl

/-- `truncatedProjPlaneThreeDouble` has extended vertex-cover number `6`. -/
theorem truncatedProjPlaneThreeDouble_vertexCoverNum :
    truncatedProjPlaneThreeDouble.vertexCoverNum = 6 := by
  rw [truncatedProjPlaneThreeDouble_def, vertexCoverNum_disjointDoubleCopy,
    vertexCoverNum_truncatedProjPlaneThree]
  rfl

/-- Every `2 | 2` projection (`i ≠ j`) of `truncatedProjPlaneThreeDouble` has matching number `6`,
sitting one below the `ν(B_∅) ≥ 7` threshold in the proof of `ryser_four_two`. -/
theorem truncatedProjPlaneThreeDouble_twoPartProj_matchingNum {i j : Fin 4} (hij : i ≠ j) :
    (truncatedProjPlaneThreeDouble.twoPartProj
      (disjointDoubleParts truncatedProjPlaneThreeParts) i j).matchingNum = 6 := by
  rw [truncatedProjPlaneThreeDouble_def,
    twoPartProj_matchingNum_disjointDoubleCopy isPartiteWith_truncatedProjPlaneThree hij,
    twoPartProj_matchingNum_truncatedProjPlaneThree hij]
  rfl

/-- **Joint non-vacuity and sharpness of `ryser_four_two`.** The `4`-partite hypergraph
`msySixDouble` satisfies `IsPartite 4`, `matchingNum = 2`, the `ryser_four_two` upper bound
`vertexCoverNum ≤ 6`, exact equality `vertexCoverNum = 6`, and projected matching number `6` in
every `2 | 2` split. -/
theorem mainTheorem_tight_and_nonvacuous :
    ∃ (H : Hypergraph ((Fin 4 × Fin 3) ⊕ (Fin 4 × Fin 3)))
      (P : Fin 4 → Set ((Fin 4 × Fin 3) ⊕ (Fin 4 × Fin 3))),
      H.IsPartiteWith P ∧ H.IsPartite 4 ∧ H.matchingNum = 2 ∧
        H.vertexCoverNum ≤ 6 ∧ H.vertexCoverNum = 6 ∧
        ∀ i j : Fin 4, i ≠ j → (H.twoPartProj P i j).matchingNum = 6 :=
  ⟨msySixDouble, disjointDoubleParts msySixParts,
    isPartiteWith_disjointDoubleCopy isPartiteWith_msySix, msySixDouble_isPartite,
    msySixDouble_matchingNum, ryser_four_two msySixDouble_isPartite msySixDouble_matchingNum,
    msySixDouble_vertexCoverNum, fun _ _ hij ↦ msySixDouble_twoPartProj_matchingNum hij⟩

end ThresholdObstructions

section RemarkFourFour

/-- **Disjointness-neighborhood reduction for `ν(H) ≤ 2` at arbitrary rank `r ≥ 2`.** For every
hyperedge `e ∈ E(H)`, `disjointNeighborhood H e` is intersecting and `r`-partite, and
`H.vertexCoverNum ≤ r + (disjointNeighborhood H e).vertexCoverNum`. -/
theorem disjointNeighborhood_bound_of_matchingNum_le_two {V : Type*} {H : Hypergraph V} {r : ℕ}
    (hr : 2 ≤ r) (hp : H.IsPartite r) (hν : H.matchingNum ≤ 2) {e : Set V} (he : e ∈ E(H)) :
    (disjointNeighborhood H e).IsPartite r ∧ E(disjointNeighborhood H e).Intersecting ∧
      H.vertexCoverNum ≤ (r : ℕ∞) + (disjointNeighborhood H e).vertexCoverNum := by
  refine ⟨isPartite_disjointNeighborhood hp e,
    disjointNeighborhood_intersecting_of_matchingNum_le_two
      (hp.hasNonemptyEdges (by omega)) hν he, ?_⟩
  have he_fin : e.Finite := hp.isUniform.finite_of_mem he
  have he_encard : e.encard = r := by
    rw [← he_fin.cast_ncard_eq, hp.isUniform.ncard_eq he]
  exact (vertexCoverNum_le_edge_add_disjointNeighborhood H e).trans_eq (by rw [he_encard])

/-- **Conditional `(r, 2)` cover bound from the `(r, 1)` intersecting bound (Remark 4.4).**
For any `r ≥ 2`, if `IntersectingRyserConjectureFor r` holds (every finite intersecting
`r`-partite hypergraph satisfies `τ ≤ r - 1`), then every `r`-partite hypergraph
`H : Hypergraph V` with `H.matchingNum ≤ 2` satisfies `H.vertexCoverNum ≤ 2 * r - 1`. -/
theorem vertexCoverNum_le_two_mul_sub_one_of_intersecting_bound {V : Type*}
    {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r) (hp : H.IsPartite r) (hν : H.matchingNum ≤ 2)
    (hinter : IntersectingRyserConjectureFor r) :
    H.vertexCoverNum ≤ 2 * r - 1 := by
  refine vertexCoverNum_le_of_forall_finset_subhypergraph hp fun H' hV' _ hp' hν' ↦ ?_
  by_cases hemp : E(H') = ∅
  · have hcov : H'.IsVertexCover ∅ := by simp [isVertexCover_iff, hemp]
    have hvc : H'.vertexCoverNum = 0 :=
      nonpos_iff_eq_zero.mp (by simpa using hcov.vertexCoverNum_le_encard)
    simp [hvc]
  · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hD := disjointNeighborhood_bound_of_matchingNum_le_two hr hp' (hν'.trans hν) he
    have hVD : V(disjointNeighborhood H' e).Finite := by
      rw [disjointNeighborhood_vertexSet]
      exact hV'
    have hDτ : (disjointNeighborhood H' e).vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) :=
      hinter.vertexCoverNum_le hVD hD.1 hD.2.1
    have hsub : (r : ℕ∞) + ((r - 1 : ℕ) : ℕ∞) = ((2 * r - 1 : ℕ) : ℕ∞) := by
      norm_cast
      omega
    calc
      H'.vertexCoverNum ≤ (r : ℕ∞) + (disjointNeighborhood H' e).vertexCoverNum := hD.2.2
      _ ≤ (r : ℕ∞) + ((r - 1 : ℕ) : ℕ∞) := add_le_add_right hDτ (r : ℕ∞)
      _ = ((2 * r - 1 : ℕ) : ℕ∞) := hsub

/-- Instantiating `vertexCoverNum_le_two_mul_sub_one_of_intersecting_bound` at `r = 4` with
Gyárfás's intersecting theorem (`IntersectingRyserConjectureFor 4`, `τ ≤ 3`) gives the baseline
bound `τ(H) ≤ 7` whenever `ν(H) ≤ 2` (sharpened to `τ(H) ≤ 6` by
`ryser_four_of_matchingNum_le_two`). -/
theorem vertexCoverNum_le_seven_of_isPartite_four_matchingNum_le_two {V : Type*}
    {H : Hypergraph V} (hp : H.IsPartite 4) (hν : H.matchingNum ≤ 2) :
    H.vertexCoverNum ≤ 7 :=
  vertexCoverNum_le_two_mul_sub_one_of_intersecting_bound (r := 4) (by decide) hp hν
    intersectingRyserConjectureFor_four

/-- **Remark 4.4 unconditional `(5, 2)` bound (`τ ≤ 9`).** Instantiating
`vertexCoverNum_le_two_mul_sub_one_of_intersecting_bound` at `r = 5` with Tuza's intersecting
`5`-partite theorem (`IntersectingRyserConjectureFor 5`, `τ ≤ 4`) yields `τ(H) ≤ 9` for every
`5`-partite `5`-uniform hypergraph `H` with `ν(H) ≤ 2`. -/
theorem vertexCoverNum_le_nine_of_isPartite_five_matchingNum_le_two {V : Type*}
    {H : Hypergraph V} (hp : H.IsPartite 5) (hν : H.matchingNum ≤ 2) :
    H.vertexCoverNum ≤ 9 :=
  vertexCoverNum_le_two_mul_sub_one_of_intersecting_bound (r := 5) (by decide) hp hν
    intersectingRyserConjectureFor_five

/-- Joint non-vacuity of `vertexCoverNum_le_nine_of_isPartite_five_matchingNum_le_two`: the
disjoint double copy of `truncatedProjPlaneFour` is `5`-partite with `ν = 2`, `τ = 8`, and
satisfies the Remark 4.4 bound `τ ≤ 9`. -/
theorem remarkFourFour_five_two_nonvacuous :
    ∃ H : Hypergraph ((Fin 5 × (Fin 2 × Fin 2)) ⊕ (Fin 5 × (Fin 2 × Fin 2))),
      H.IsPartite 5 ∧ H.matchingNum = 2 ∧ H.vertexCoverNum = 8 ∧ H.vertexCoverNum ≤ 9 := by
  let H := disjointDoubleCopy truncatedProjPlaneFour
  have hp : H.IsPartite 5 := isPartite_disjointDoubleCopy isPartite_truncatedProjPlaneFour
  have hν : H.matchingNum = 2 := by
    rw [matchingNum_disjointDoubleCopy
        (isPartite_truncatedProjPlaneFour.hasNonemptyEdges (by decide)),
      matchingNum_truncatedProjPlaneFour]
    rfl
  have hτ : H.vertexCoverNum = 8 := by
    rw [vertexCoverNum_disjointDoubleCopy, vertexCoverNum_truncatedProjPlaneFour]
    rfl
  exact ⟨H, hp, hν, hτ, vertexCoverNum_le_nine_of_isPartite_five_matchingNum_le_two hp hν.le⟩

end RemarkFourFour

end Papers.arxiv_2609_14281
