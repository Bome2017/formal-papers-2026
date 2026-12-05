module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamaan Attwa, Matías Azócar Carvajal,
   Simona Boyadzhiyska, Théo Pierron, Anusch Taraz, "The density of graphs with no $\ell$-path
   connecting equal-degree vertices: a short proof", arXiv:2605.09798,
   https://arxiv.org/abs/2605.09798. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2605_09798.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Long Paths Between High-Degree Vertices and Degree-Sum Infrastructure

Formalizes the technical path-building lemma for high-degree vertices, its counterexample and
sharp repair for neighborhood-pair edges, and the degree-sorting and degree-sum lemmas used in
the even- and odd-length cases.

## Main declarations

* `Papers.arxiv_2605_09798.card_commonNeighbors_ge` and
  `Papers.arxiv_2605_09798.exists_commonNeighbor_notMem`: pigeonhole common-neighbor bounds
  avoiding a forbidden vertex finset.
* `Papers.arxiv_2605_09798.large_vertices_path_even`: existence of an `xy`-path of length
  `2 * t + 2` under the high-degree hypotheses.
* `Papers.arxiv_2605_09798.large_vertices_path_odd_sub`: existence of an `xy`-path of length
  `2 * t + 1` when `G[B]` contains an edge.
* `Papers.arxiv_2605_09798.large_vertices_path_odd_add`: sharp repaired version of the
  neighborhood-edge case, yielding an `xy`-path of length `2 * t + 3` when an edge joins
  `N(b_i) \ (B ∪ {x, y})` and `N(b_j) \ (B ∪ {x, y})`.
* `Papers.arxiv_2605_09798.erratum1Graph` and
  `Papers.arxiv_2605_09798.erratum1_counterexample`: explicit 14-vertex counterexample showing
  that the unrepaired hypothesis `E(N(b_i), N(b_j)) ≠ ∅` does not guarantee an `xy`-path of
  length `2 * t + 3`.
* `Papers.arxiv_2605_09798.exists_top_degree_subset` and
  `Papers.arxiv_2605_09798.four_mul_card_edgeFinset_le_of_injOn_high`: degree-threshold
  partition and injective high-degree sum bound.

## Source correspondence

* `lem:large-vertices-paths` (`lvp:simple-path`): `large_vertices_path_even`
* `lem:large-vertices-paths` (`lvp:b-independent`): `large_vertices_path_odd_sub`
* `lem:large-vertices-paths` (`lvp:independent-neighborhoods`): `large_vertices_path_odd_add`
  (repaired statement) and `erratum1_counterexample` (disproof of unrepaired statement)
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2605_09798

section CommonNeighbors

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Any two vertices `u, v` have at least `G.degree u + G.degree v - Fintype.card V` common
neighbors. -/
theorem card_commonNeighbors_ge [DecidableEq V] (u v : V) :
    G.degree u + G.degree v ≤
      Fintype.card V + (G.neighborFinset u ∩ G.neighborFinset v).card := by
  rw [← G.card_neighborFinset_eq_degree u, ← G.card_neighborFinset_eq_degree v]
  have hunion := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  have hle : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

/-- If `Fintype.card V + ((S.erase u).erase v).card < G.degree u + G.degree v`, then `u` and `v`
have a common neighbor outside `S`. -/
theorem exists_commonNeighbor_notMem [DecidableEq V] (u v : V) (S : Finset V)
    (hdeg : Fintype.card V + ((S.erase u).erase v).card < G.degree u + G.degree v) :
    ∃ z : V, G.Adj u z ∧ G.Adj v z ∧ z ∉ S := by
  have hsub : (G.neighborFinset u ∩ G.neighborFinset v) ∩ S ⊆ (S.erase u).erase v := by
    intro z hz
    rw [Finset.mem_inter, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨?_, ?_, hz.2⟩
    · rintro rfl
      exact G.ne_of_adj hz.1.2 rfl
    · rintro rfl
      exact G.ne_of_adj hz.1.1 rfl
  have hcard_inter : ((G.neighborFinset u ∩ G.neighborFinset v) ∩ S).card ≤
      ((S.erase u).erase v).card :=
    Finset.card_le_card hsub
  have hcommon := card_commonNeighbors_ge G u v
  have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset u ∩ G.neighborFinset v) S
  have hpos : 0 < ((G.neighborFinset u ∩ G.neighborFinset v) \ S).card := by
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hz
  exact ⟨z, hz.1.1, hz.1.2, hz.2⟩

end CommonNeighbors

section AlternatingWalks

variable {V : Type*} (G : SimpleGraph V)

/-- Builds an alternating walk `b 0 - a 0 - b 1 - ... - a (m - 1) - b m` of length `2 * m`. -/
private def buildAltWalk (b a : ℕ → V) :
    (m : ℕ) → (∀ i < m, G.Adj (b i) (a i) ∧ G.Adj (a i) (b (i + 1))) →
      G.Walk (b 0) (b m)
  | 0, _ => Walk.nil
  | m + 1, ha =>
      (buildAltWalk b a m (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi))).append
        (Walk.cons (ha m (Nat.lt_succ_self m)).1
          (Walk.cons (ha m (Nat.lt_succ_self m)).2 Walk.nil))

private lemma length_buildAltWalk (b a : ℕ → V) (m : ℕ)
    (ha : ∀ i < m, G.Adj (b i) (a i) ∧ G.Adj (a i) (b (i + 1))) :
    (buildAltWalk G b a m ha).length = 2 * m := by
  induction m with
  | zero => simp [buildAltWalk]
  | succ m ih =>
    simp [buildAltWalk, ih]
    omega

private lemma mem_support_buildAltWalk (b a : ℕ → V) (m : ℕ)
    (ha : ∀ i < m, G.Adj (b i) (a i) ∧ G.Adj (a i) (b (i + 1))) :
    ∀ v ∈ (buildAltWalk G b a m ha).support,
      (∃ i ≤ m, v = b i) ∨ (∃ i < m, v = a i) := by
  induction m with
  | zero =>
    intro v hv
    simp only [buildAltWalk, Walk.support_nil, List.mem_singleton] at hv
    exact Or.inl ⟨0, le_rfl, hv⟩
  | succ m ih =>
    intro v hv
    simp only [buildAltWalk] at hv
    simp only [Walk.support_append, Walk.support_cons, Walk.support_nil, List.mem_append,
      List.mem_cons, List.tail_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h1 | rfl | rfl
    · rcases ih (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)) v h1 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact Or.inl ⟨i, Nat.le_succ_of_le hi, rfl⟩
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · exact Or.inr ⟨m, Nat.lt_succ_self m, rfl⟩
    · exact Or.inl ⟨m + 1, le_rfl, rfl⟩

private lemma nodup_support_buildAltWalk (b a : ℕ → V) (m : ℕ)
    (ha : ∀ i < m, G.Adj (b i) (a i) ∧ G.Adj (a i) (b (i + 1)))
    (hb : ∀ i ≤ m, ∀ j ≤ m, b i = b j → i = j)
    (ha_inj : ∀ i < m, ∀ j < m, a i = a j → i = j)
    (hba : ∀ i ≤ m, ∀ j < m, b i ≠ a j) :
    (buildAltWalk G b a m ha).support.Nodup := by
  induction m with
  | zero =>
    simp [buildAltWalk]
  | succ m ih =>
    have ih' : (buildAltWalk G b a m (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi))).support.Nodup :=
      ih (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi))
        (fun i hi j hj ↦ hb i (Nat.le_succ_of_le hi) j (Nat.le_succ_of_le hj))
        (fun i hi j hj ↦ ha_inj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
        (fun i hi j hj ↦ hba i (Nat.le_succ_of_le hi) j (Nat.lt_succ_of_lt hj))
    let p := buildAltWalk G b a m (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi))
    let q : G.Walk (b m) (b (m + 1)) :=
      Walk.cons (ha m (Nat.lt_succ_self m)).1
        (Walk.cons (ha m (Nat.lt_succ_self m)).2 Walk.nil)
    change (p.append q).support.Nodup
    rw [Walk.support_append]
    have hq_tail : q.support.tail = [a m, b (m + 1)] := by
      simp [q]
    rw [hq_tail]
    have hdisj : List.Disjoint p.support [a m, b (m + 1)] := by
      intro v hvp hvq
      simp only [List.mem_cons] at hvq
      rcases mem_support_buildAltWalk G b a m
          (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi)) v hvp with
        ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · rcases hvq with h | h | hfalse
        · exact hba i (Nat.le_succ_of_le hi) m (Nat.lt_succ_self m) h
        · have hij := hb i (Nat.le_succ_of_le hi) (m + 1) le_rfl h
          omega
        · exact absurd hfalse List.not_mem_nil
      · rcases hvq with h | h | hfalse
        · have hij := ha_inj i (Nat.lt_succ_of_lt hi) m (Nat.lt_succ_self m) h
          omega
        · exact (hba (m + 1) le_rfl i (Nat.lt_succ_of_lt hi)) h.symm
        · exact absurd hfalse List.not_mem_nil
    have hne_am : a m ≠ b (m + 1) := (hba (m + 1) le_rfl m (Nat.lt_succ_self m)).symm
    have hnd2 : ([a m, b (m + 1)] : List V).Nodup := by
      simp [hne_am]
    exact List.Nodup.append ih' hnd2 hdisj

end AlternatingWalks

section SeqHelpers

variable {V : Type*}

/-- Enumerates a `t`-element finset `B` together with `x` at index `0` and `y` at index `t + 1`. -/
private lemma exists_seq_of_finset (B : Finset V) {t : ℕ} (hB : B.card = t)
    (x y : V) (hxy : x ≠ y) (hxB : x ∉ B) (hyB : y ∉ B) :
    ∃ b : ℕ → V,
      b 0 = x ∧
      b (t + 1) = y ∧
      (∀ i, 1 ≤ i → i ≤ t → b i ∈ B) ∧
      (∀ i ≤ t + 1, ∀ j ≤ t + 1, b i = b j → i = j) := by
  classical
  let e : B ≃ Fin t := B.equivFinOfCardEq hB
  let b : ℕ → V := fun i ↦
    if hi0 : i = 0 then x
    else if hit : i ≤ t then (e.symm ⟨i - 1, by omega⟩).1
    else y
  have hb0 : b 0 = x := by simp [b]
  have hbt1 : b (t + 1) = y := by
    have h2 : ¬ (t + 1 ≤ t) := by omega
    simp [b, h2]
  have hmemB : ∀ i, 1 ≤ i → i ≤ t → b i ∈ B := by
    intro i hi1 hit
    have hi0 : i ≠ 0 := by omega
    simp only [b, hi0, ↓reduceDIte, hit]
    exact (e.symm ⟨i - 1, by omega⟩).2
  refine ⟨b, hb0, hbt1, hmemB, ?_⟩
  intro i hi j hj hij
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
  · omega
  · subst hi0
    by_cases hjt : j ≤ t
    · rw [hb0] at hij
      exact absurd (hij ▸ hmemB j (by omega) hjt) hxB
    · have hj_eq : j = t + 1 := by omega
      subst hj_eq
      rw [hb0, hbt1] at hij
      exact absurd hij hxy
  · subst hj0
    by_cases hit : i ≤ t
    · rw [hb0] at hij
      exact absurd (hij.symm ▸ hmemB i (by omega) hit) hxB
    · have hi_eq : i = t + 1 := by omega
      subst hi_eq
      rw [hb0, hbt1] at hij
      exact absurd hij.symm hxy
  · by_cases hit : i ≤ t <;> by_cases hjt : j ≤ t
    · simp only [b, hi0, ↓reduceDIte, hit, hj0, hjt] at hij
      have hinj : (⟨i - 1, by omega⟩ : Fin t) = ⟨j - 1, by omega⟩ :=
        e.symm.injective (Subtype.ext hij)
      have hval := Fin.mk.inj hinj
      omega
    · have hj_eq : j = t + 1 := by omega
      subst hj_eq
      rw [hbt1] at hij
      exact absurd (hij ▸ hmemB i (by omega) hit) hyB
    · have hi_eq : i = t + 1 := by omega
      subst hi_eq
      rw [hbt1] at hij
      exact absurd (hij.symm ▸ hmemB j (by omega) hjt) hyB
    · omega

/-- Same as `exists_seq_of_finset`, placing designated distinct elements `u, w ∈ B` at indices
`1` and `2`. -/
private lemma exists_seq_of_finset_pair (B : Finset V) {t : ℕ} (hB : B.card = t)
    (u w : V) (huB : u ∈ B) (hwB : w ∈ B) (huw : u ≠ w)
    (x y : V) (hxy : x ≠ y) (hxB : x ∉ B) (hyB : y ∉ B) :
    ∃ b : ℕ → V,
      b 0 = x ∧
      b 1 = u ∧
      b 2 = w ∧
      b (t + 1) = y ∧
      (∀ i, 1 ≤ i → i ≤ t → b i ∈ B) ∧
      (∀ i ≤ t + 1, ∀ j ≤ t + 1, b i = b j → i = j) := by
  classical
  have ht2 : 2 ≤ t := by
    rw [← hB]
    exact Finset.one_lt_card.mpr ⟨u, huB, w, hwB, huw⟩
  let B' := (B.erase u).erase w
  have hB' : B'.card = t - 2 := by
    have h1 : (B.erase u).card = t - 1 := by rw [Finset.card_erase_of_mem huB, hB]
    have hw' : w ∈ B.erase u := Finset.mem_erase.mpr ⟨huw.symm, hwB⟩
    rw [Finset.card_erase_of_mem hw', h1]
    omega
  let e : B' ≃ Fin (t - 2) := B'.equivFinOfCardEq hB'
  let b : ℕ → V := fun i ↦
    if hi0 : i = 0 then x
    else if hi1 : i = 1 then u
    else if hi2 : i = 2 then w
    else if hit : i ≤ t then (e.symm ⟨i - 3, by omega⟩).1
    else y
  have hb0 : b 0 = x := by simp [b]
  have hb1 : b 1 = u := by simp [b]
  have hb2 : b 2 = w := by simp [b]
  have hbt1 : b (t + 1) = y := by
    have h1 : t + 1 ≠ 0 := by omega
    have h2 : t + 1 ≠ 1 := by omega
    have h3 : t + 1 ≠ 2 := by omega
    have h4 : ¬ (t + 1 ≤ t) := by omega
    simp only [b, h1, ↓reduceDIte, h2, h3, h4]
  have hmemB : ∀ i, 1 ≤ i → i ≤ t → b i ∈ B := by
    intro i hi1 hit
    by_cases hi_1 : i = 1
    · rw [hi_1, hb1]; exact huB
    · by_cases hi_2 : i = 2
      · rw [hi_2, hb2]; exact hwB
      · have hi0 : i ≠ 0 := by omega
        simp only [b, hi0, ↓reduceDIte, hi_1, hi_2, hit]
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (e.symm ⟨i - 3, by omega⟩).2)
  refine ⟨b, hb0, hb1, hb2, hbt1, hmemB, ?_⟩
  intro i hi j hj hij
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
  · omega
  · subst hi0
    by_cases hjt : j ≤ t
    · rw [hb0] at hij
      exact absurd (hij ▸ hmemB j (by omega) hjt) hxB
    · have hj_eq : j = t + 1 := by omega
      subst hj_eq
      rw [hb0, hbt1] at hij
      exact absurd hij hxy
  · subst hj0
    by_cases hit : i ≤ t
    · rw [hb0] at hij
      exact absurd (hij.symm ▸ hmemB i (by omega) hit) hxB
    · have hi_eq : i = t + 1 := by omega
      subst hi_eq
      rw [hb0, hbt1] at hij
      exact absurd hij.symm hxy
  · by_cases hit : i ≤ t <;> by_cases hjt : j ≤ t
    · by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1
      · omega
      · subst hi1
        rw [hb1] at hij
        by_cases hj2 : j = 2
        · subst hj2; rw [hb2] at hij; exact absurd hij huw
        · simp only [b, hj0, ↓reduceDIte, hj1, hj2, hjt] at hij
          have hmem := (e.symm ⟨j - 3, by omega⟩).2
          exact absurd hij.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
      · subst hj1
        rw [hb1] at hij
        by_cases hi2 : i = 2
        · subst hi2; rw [hb2] at hij; exact absurd hij.symm huw
        · simp only [b, hi0, ↓reduceDIte, hi1, hi2, hit] at hij
          have hmem := (e.symm ⟨i - 3, by omega⟩).2
          exact absurd hij (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
      · by_cases hi2 : i = 2 <;> by_cases hj2 : j = 2
        · omega
        · subst hi2
          rw [hb2] at hij
          simp only [b, hj0, ↓reduceDIte, hj1, hj2, hjt] at hij
          have hmem := (e.symm ⟨j - 3, by omega⟩).2
          exact absurd hij.symm (Finset.mem_erase.mp hmem).1
        · subst hj2
          rw [hb2] at hij
          simp only [b, hi0, ↓reduceDIte, hi1, hi2, hit] at hij
          have hmem := (e.symm ⟨i - 3, by omega⟩).2
          exact absurd hij (Finset.mem_erase.mp hmem).1
        · simp only [b, hi0, ↓reduceDIte, hi1, hi2, hit, hj0, hj1, hj2, hjt] at hij
          have hinj : (⟨i - 3, by omega⟩ : Fin (t - 2)) = ⟨j - 3, by omega⟩ :=
            e.symm.injective (Subtype.ext hij)
          have hval := Fin.mk.inj hinj
          omega
    · have hj_eq : j = t + 1 := by omega
      subst hj_eq
      rw [hbt1] at hij
      exact absurd (hij ▸ hmemB i (by omega) hit) hyB
    · have hi_eq : i = t + 1 := by omega
      subst hi_eq
      rw [hbt1] at hij
      exact absurd (hij.symm ▸ hmemB j (by omega) hjt) hyB
    · omega

end SeqHelpers

section LargeVerticesPaths

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Recursive construction of internal common neighbors `f r ∈ N(b r) ∩ N(b (r + 1))` avoiding
`S_base` for `r₀ ≤ r < t`. -/
private lemma exists_internal_commonNeighbors (b : ℕ → V) (t r₀ D : ℕ)
    (hD : Fintype.card V + 2 * t + 2 ≤ 2 * D)
    (hb_deg : ∀ i, 1 ≤ i → i ≤ t → D ≤ G.degree (b i))
    (S_base : Finset V) (hS_card : S_base.card ≤ t + 4 + r₀)
    (hb_S : ∀ i, 1 ≤ i → i ≤ t → b i ∈ S_base)
    (hb_inj : ∀ i ≤ t + 1, ∀ j ≤ t + 1, b i = b j → i = j)
    (hr₀ : 1 ≤ r₀) :
    ∃ f : ℕ → V,
      ∀ r, r₀ ≤ r → r < t →
        G.Adj (b r) (f r) ∧ G.Adj (f r) (b (r + 1)) ∧ f r ∉ S_base ∧
        ∀ r', r₀ ≤ r' → r' < r → f r ≠ f r' := by
  classical
  have hrec : ∀ m : ℕ, ∃ f : ℕ → V,
      ∀ r, r₀ ≤ r → r < m → r < t →
        G.Adj (b r) (f r) ∧ G.Adj (f r) (b (r + 1)) ∧ f r ∉ S_base ∧
        ∀ r', r₀ ≤ r' → r' < r → f r ≠ f r' := by
    intro m
    induction m with
    | zero => exact ⟨fun _ ↦ b 0, fun r _ hr0 _ ↦ by omega⟩
    | succ m ih =>
      obtain ⟨f, hf⟩ := ih
      by_cases hrm : r₀ ≤ m
      · by_cases hmt : m < t
        · let Sm : Finset V := S_base ∪ (Finset.Ico r₀ m).image f
          have hSm_card : Sm.card ≤ t + 4 + m := by
            have h1 : (S_base ∪ (Finset.Ico r₀ m).image f).card ≤
                S_base.card + ((Finset.Ico r₀ m).image f).card :=
              Finset.card_union_le S_base _
            have h2 : ((Finset.Ico r₀ m).image f).card ≤ (Finset.Ico r₀ m).card :=
              Finset.card_image_le
            have h3 : (Finset.Ico r₀ m).card = m - r₀ := Nat.card_Ico r₀ m
            change (S_base ∪ (Finset.Ico r₀ m).image f).card ≤ t + 4 + m
            omega
          have hbm : b m ∈ Sm := Finset.mem_union_left _ (hb_S m (by omega) (by omega))
          have hbm1 : b (m + 1) ∈ Sm :=
            Finset.mem_union_left _ (hb_S (m + 1) (by omega) (by omega))
          have hbne : b m ≠ b (m + 1) := by
            intro h
            have := hb_inj m (by omega) (m + 1) (by omega) h
            omega
          have hdegm : Fintype.card V + ((Sm.erase (b m)).erase (b (m + 1))).card <
              G.degree (b m) + G.degree (b (m + 1)) := by
            have he1 : (Sm.erase (b m)).card = Sm.card - 1 := Finset.card_erase_of_mem hbm
            have hbm1' : b (m + 1) ∈ Sm.erase (b m) := Finset.mem_erase.mpr ⟨hbne.symm, hbm1⟩
            have he2 : ((Sm.erase (b m)).erase (b (m + 1))).card = (Sm.erase (b m)).card - 1 :=
              Finset.card_erase_of_mem hbm1'
            have hdm := hb_deg m (by omega) (by omega)
            have hdm1 := hb_deg (m + 1) (by omega) (by omega)
            omega
          obtain ⟨z, hzm, hzm1, hzSm⟩ :=
            exists_commonNeighbor_notMem G (b m) (b (m + 1)) Sm hdegm
          refine ⟨fun r ↦ if r = m then z else f r, fun r hr1 hrm' hrt ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hrm') with hlt | rfl
          · have hne : r ≠ m := by omega
            simp only [hne, ↓reduceIte]
            refine ⟨(hf r hr1 hlt hrt).1, (hf r hr1 hlt hrt).2.1, (hf r hr1 hlt hrt).2.2.1,
              fun r' hr'1 hr'r ↦ ?_⟩
            have hr'ne : r' ≠ m := by omega
            simp only [hr'ne, ↓reduceIte]
            exact (hf r hr1 hlt hrt).2.2.2 r' hr'1 hr'r
          · simp only [↓reduceIte]
            have hzS : z ∉ S_base := fun h ↦ hzSm (Finset.mem_union_left _ h)
            refine ⟨hzm, hzm1.symm, hzS, fun r' hr'1 hr'r ↦ ?_⟩
            have hr'ne : r' ≠ r := by omega
            simp only [hr'ne, ↓reduceIte]
            intro hzeq
            apply hzSm
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r', ?_, hzeq.symm⟩)
            exact Finset.mem_Ico.mpr ⟨hr'1, hr'r⟩
        · refine ⟨f, fun r hr1 hrm' hrt ↦ hf r hr1 (by omega) hrt⟩
      · refine ⟨f, fun r hr1 hrm' hrt ↦ hf r hr1 (by omega) hrt⟩
  obtain ⟨f, hf⟩ := hrec t
  exact ⟨f, fun r hr1 hrt ↦ hf r hr1 hrt hrt⟩

private lemma walk_support_cons_tail {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : 0 < w.length) :
    w.support = a :: w.support.tail := by
  cases w with
  | nil => simp at hw
  | cons _ _ => rfl

/-- **Lemma 2.1(a)** (`lem:large-vertices-paths`, part `(a)`):
If `2 * D ≥ |V| + 2 * k + 2`, `B` is a set of `2 ≤ t ≤ k` vertices of degree at least `D`, and
`x, y ∉ B` are distinct vertices of degree at least `|V| - D + t + 4`, then there exists an
`xy`-path of length `2 * t + 2`. -/
theorem large_vertices_path_even {k t D : ℕ} (ht_ge : 2 ≤ t) (ht_le : t ≤ k)
    (hD : Fintype.card V + 2 * k + 2 ≤ 2 * D)
    (B : Finset V) (hB_card : B.card = t) (hB_deg : ∀ b ∈ B, D ≤ G.degree b)
    (x y : V) (hxy : x ≠ y) (hxB : x ∉ B) (hyB : y ∉ B)
    (hx_deg : Fintype.card V + t + 4 ≤ D + G.degree x)
    (hy_deg : Fintype.card V + t + 4 ≤ D + G.degree y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 * t + 2 := by
  classical
  obtain ⟨b, hb0, hbt1, hb_mem, hb_inj⟩ :=
    exists_seq_of_finset B hB_card x y hxy hxB hyB
  have hb_deg_all : ∀ i, 1 ≤ i → i ≤ t → D ≤ G.degree (b i) :=
    fun i hi1 hit ↦ hB_deg (b i) (hb_mem i hi1 hit)
  let S₀ : Finset V := insert x (insert y B)
  have hS₀_card : S₀.card ≤ t + 2 := by
    have h1 : (insert x (insert y B)).card ≤ (insert y B).card + 1 := Finset.card_insert_le x _
    have h2 : (insert y B).card ≤ B.card + 1 := Finset.card_insert_le y B
    change (insert x (insert y B)).card ≤ t + 2
    omega
  have hxS₀ : x ∈ S₀ := Finset.mem_insert_self x _
  have hb1S₀ : b 1 ∈ S₀ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hb_mem 1 (by omega) (by omega)))
  have hxb1 : x ≠ b 1 := fun h ↦ hxB (h ▸ hb_mem 1 (by omega) (by omega))
  have hdeg0 : Fintype.card V + ((S₀.erase (b 0)).erase (b 1)).card <
      G.degree (b 0) + G.degree (b 1) := by
    rw [hb0]
    have he1 : (S₀.erase x).card = S₀.card - 1 := Finset.card_erase_of_mem hxS₀
    have hb1' : b 1 ∈ S₀.erase x := Finset.mem_erase.mpr ⟨hxb1.symm, hb1S₀⟩
    have he2 : ((S₀.erase x).erase (b 1)).card = (S₀.erase x).card - 1 :=
      Finset.card_erase_of_mem hb1'
    have hdb1 := hb_deg_all 1 (by omega) (by omega)
    omega
  obtain ⟨a₀, ha₀_0, ha₀_1, ha₀_S₀⟩ := exists_commonNeighbor_notMem G (b 0) (b 1) S₀ hdeg0
  let S₁ : Finset V := insert a₀ S₀
  have hS₁_card : S₁.card ≤ t + 3 := by
    have h1 : (insert a₀ S₀).card ≤ S₀.card + 1 := Finset.card_insert_le a₀ S₀
    change (insert a₀ S₀).card ≤ t + 3
    omega
  have hbtS₁ : b t ∈ S₁ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hb_mem t (by omega) le_rfl)))
  have hyS₁ : y ∈ S₁ :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self y B))
  have hbty : b t ≠ y := fun h ↦ hyB (h ▸ hb_mem t (by omega) le_rfl)
  have hdegt : Fintype.card V + ((S₁.erase (b t)).erase (b (t + 1))).card <
      G.degree (b t) + G.degree (b (t + 1)) := by
    rw [hbt1]
    have he1 : (S₁.erase (b t)).card = S₁.card - 1 := Finset.card_erase_of_mem hbtS₁
    have hy' : y ∈ S₁.erase (b t) := Finset.mem_erase.mpr ⟨hbty.symm, hyS₁⟩
    have he2 : ((S₁.erase (b t)).erase y).card = (S₁.erase (b t)).card - 1 :=
      Finset.card_erase_of_mem hy'
    have hdbt := hb_deg_all t (by omega) le_rfl
    omega
  obtain ⟨a_last, hal_t, hal_t1, hal_S₁⟩ :=
    exists_commonNeighbor_notMem G (b t) (b (t + 1)) S₁ hdegt
  let S₂ : Finset V := insert a_last S₁
  have hS₂_card : S₂.card ≤ t + 4 + 1 := by
    have h1 : (insert a_last S₁).card ≤ S₁.card + 1 := Finset.card_insert_le a_last S₁
    change (insert a_last S₁).card ≤ t + 4 + 1
    omega
  obtain ⟨f, hf⟩ := exists_internal_commonNeighbors G b t 1 D (by omega) hb_deg_all
    S₂ hS₂_card (fun i hi1 hit ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hb_mem i hi1 hit))))) hb_inj le_rfl
  let a : ℕ → V := fun i ↦ if i = 0 then a₀ else if i = t then a_last else f i
  have ha_adj : ∀ i < t + 1, G.Adj (b i) (a i) ∧ G.Adj (a i) (b (i + 1)) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp [a, ha₀_0, ha₀_1.symm]
    · by_cases hit : i = t
      · rw [hit]; simp [a, show t ≠ 0 by omega, hal_t, hal_t1.symm]
      · have hi1 : 1 ≤ i := by omega
        have hit' : i < t := by omega
        simp only [a, hi0, ↓reduceIte, hit]
        exact ⟨(hf i hi1 hit').1, (hf i hi1 hit').2.1⟩
  have ha_not_S₀ : ∀ i < t + 1, a i ∉ S₀ := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simp [a, ha₀_S₀]
    · by_cases hit : i = t
      · rw [hit]
        simp only [a, show t ≠ 0 by omega, ↓reduceIte]
        exact fun h ↦ hal_S₁ (Finset.mem_insert_of_mem h)
      · have hi1 : 1 ≤ i := by omega
        have hit' : i < t := by omega
        simp only [a, hi0, ↓reduceIte, hit]
        have hzS₂ := (hf i hi1 hit').2.2.1
        exact fun h ↦ hzS₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have ha_inj : ∀ i < t + 1, ∀ j < t + 1, a i = a j → i = j := by
    intro i hi j hj hij
    wlog hij_le : i ≤ j generalizing i j
    · exact (this j hj i hi hij.symm (by omega)).symm
    rcases eq_or_lt_of_le hij_le with rfl | hij_lt
    · rfl
    · by_cases hi0 : i = 0
      · subst hi0
        by_cases hjt : j = t
        · rw [hjt] at hij
          simp only [a, ↓reduceIte, show t ≠ 0 by omega] at hij
          exact absurd hij.symm (fun h ↦ hal_S₁ (h ▸ Finset.mem_insert_self a₀ S₀))
        · have hj1 : 1 ≤ j := by omega
          have hjt' : j < t := by omega
          simp only [a, ↓reduceIte, show j ≠ 0 by omega, hjt] at hij
          have hzS₂ := (hf j hj1 hjt').2.2.1
          exact absurd hij.symm (fun h ↦ hzS₂ (Finset.mem_insert_of_mem
            (h ▸ Finset.mem_insert_self a₀ S₀)))
      · by_cases hjt : j = t
        · have hi1 : 1 ≤ i := by omega
          have hit' : i < t := by omega
          rw [hjt] at hij
          simp only [a, hi0, ↓reduceIte, show i ≠ t by omega, show t ≠ 0 by omega] at hij
          have hzS₂ := (hf i hi1 hit').2.2.1
          exact absurd hij (fun h ↦ hzS₂ (h ▸ Finset.mem_insert_self a_last S₁))
        · have hi1 : 1 ≤ i := by omega
          have hit' : i < t := by omega
          have hjt' : j < t := by omega
          simp only [a, hi0, ↓reduceIte, show i ≠ t by omega, show j ≠ 0 by omega, hjt] at hij
          exact absurd hij.symm ((hf j (by omega) hjt').2.2.2 i hi1 hij_lt)
  have hba : ∀ i ≤ t + 1, ∀ j < t + 1, b i ≠ a j := by
    intro i hi j hj hbij
    apply ha_not_S₀ j hj
    rw [← hbij]
    by_cases hi0 : i = 0
    · subst hi0; rw [hb0]; exact hxS₀
    · by_cases hit1 : i = t + 1
      · subst hit1; rw [hbt1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y B)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hb_mem i (by omega) (by omega)))
  let w := buildAltWalk G b a (t + 1) ha_adj
  refine ⟨w.copy hb0 hbt1, (Walk.isPath_copy w hb0 hbt1).mpr (Walk.IsPath.mk'
    (nodup_support_buildAltWalk G b a (t + 1) ha_adj hb_inj ha_inj hba)), ?_⟩
  rw [Walk.length_copy, length_buildAltWalk]
  omega

/-- Shared splicing helper for parts `(b)` and `(c)` of Lemma 2.1: given designated distinct
vertices `u, w ∈ B` and a walk `q : G.Walk u w` whose support has no duplicates and meets
`B ∪ {x, y}` only at `u` and `w`, extends `q` to an `xy`-path of length `2 * t + q.length`. -/
private lemma large_vertices_splice_walk [DecidableEq V] {k t D : ℕ}
    (ht_ge : 2 ≤ t) (ht_le : t ≤ k)
    (hD : Fintype.card V + 2 * k + 2 ≤ 2 * D)
    (B : Finset V) (hB_card : B.card = t) (hB_deg : ∀ b ∈ B, D ≤ G.degree b)
    (x y : V) (hxy : x ≠ y) (hxB : x ∉ B) (hyB : y ∉ B)
    (hx_deg : Fintype.card V + t + 4 ≤ D + G.degree x)
    (hy_deg : Fintype.card V + t + 4 ≤ D + G.degree y)
    (u w : V) (huB : u ∈ B) (hwB : w ∈ B) (huw : u ≠ w)
    (q : G.Walk u w) (hq_nd : q.support.Nodup)
    (hq_disj : ∀ v ∈ q.support, v ≠ u → v ≠ w → v ∉ B ∧ v ≠ x ∧ v ≠ y)
    (hq_card : (q.support.toFinset \ {u, w}).card ≤ 2) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 * t + q.length := by
  obtain ⟨b, hb0, hb1, hb2, hbt1, hb_mem, hb_inj⟩ :=
    exists_seq_of_finset_pair B hB_card u w huB hwB huw x y hxy hxB hyB
  have hb_deg_all : ∀ i, 1 ≤ i → i ≤ t → D ≤ G.degree (b i) :=
    fun i hi1 hit ↦ hB_deg (b i) (hb_mem i hi1 hit)
  let Q_int : Finset V := q.support.toFinset \ {u, w}
  have hQ_sub : ∀ v ∈ Q_int, v ∉ B ∧ v ≠ x ∧ v ≠ y := by
    intro v hv
    simp only [Q_int, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hv
    exact hq_disj v hv.1 hv.2.1 hv.2.2
  let S₀ : Finset V := insert x (insert y B) ∪ Q_int
  have hS₀_card : S₀.card ≤ t + 4 := by
    have h1 := Finset.card_union_le (insert x (insert y B)) Q_int
    have h2 : (insert x (insert y B)).card ≤ (insert y B).card + 1 := Finset.card_insert_le x _
    have h3 : (insert y B).card ≤ B.card + 1 := Finset.card_insert_le y B
    have hQ : Q_int.card ≤ 2 := hq_card
    change (insert x (insert y B) ∪ Q_int).card ≤ t + 4
    omega
  have hxS₀ : x ∈ S₀ := Finset.mem_union_left _ (Finset.mem_insert_self x _)
  have hb1S₀ : b 1 ∈ S₀ :=
    Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hb_mem 1 (by omega) (by omega))))
  have hxb1 : x ≠ b 1 := fun h ↦ hxB (h ▸ hb_mem 1 (by omega) (by omega))
  have hdeg0 : Fintype.card V + ((S₀.erase (b 0)).erase (b 1)).card <
      G.degree (b 0) + G.degree (b 1) := by
    rw [hb0]
    have he1 : (S₀.erase x).card = S₀.card - 1 := Finset.card_erase_of_mem hxS₀
    have hb1' : b 1 ∈ S₀.erase x := Finset.mem_erase.mpr ⟨hxb1.symm, hb1S₀⟩
    have he2 : ((S₀.erase x).erase (b 1)).card = (S₀.erase x).card - 1 :=
      Finset.card_erase_of_mem hb1'
    have hdb1 := hb_deg_all 1 (by omega) (by omega)
    omega
  obtain ⟨a₀, ha₀_0, ha₀_1, ha₀_S₀⟩ := exists_commonNeighbor_notMem G (b 0) (b 1) S₀ hdeg0
  let S₁ : Finset V := insert a₀ S₀
  have hS₁_card : S₁.card ≤ t + 5 := by
    have h1 := Finset.card_insert_le a₀ S₀
    change (insert a₀ S₀).card ≤ t + 5
    omega
  have hbtS₁ : b t ∈ S₁ :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hb_mem t (by omega) le_rfl))))
  have hyS₁ : y ∈ S₁ :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_insert_self y B)))
  have hbty : b t ≠ y := fun h ↦ hyB (h ▸ hb_mem t (by omega) le_rfl)
  have hdegt : Fintype.card V + ((S₁.erase (b t)).erase (b (t + 1))).card <
      G.degree (b t) + G.degree (b (t + 1)) := by
    rw [hbt1]
    have he1 : (S₁.erase (b t)).card = S₁.card - 1 := Finset.card_erase_of_mem hbtS₁
    have hy' : y ∈ S₁.erase (b t) := Finset.mem_erase.mpr ⟨hbty.symm, hyS₁⟩
    have he2 : ((S₁.erase (b t)).erase y).card = (S₁.erase (b t)).card - 1 :=
      Finset.card_erase_of_mem hy'
    have hdbt := hb_deg_all t (by omega) le_rfl
    omega
  obtain ⟨a_last, hal_t, hal_t1, hal_S₁⟩ :=
    exists_commonNeighbor_notMem G (b t) (b (t + 1)) S₁ hdegt
  let S₂ : Finset V := insert a_last S₁
  have hS₂_card : S₂.card ≤ t + 4 + 2 := by
    have h1 := Finset.card_insert_le a_last S₁
    change (insert a_last S₁).card ≤ t + 4 + 2
    omega
  obtain ⟨f, hf⟩ := exists_internal_commonNeighbors G b t 2 D (by omega) hb_deg_all
    S₂ hS₂_card (fun i hi1 hit ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (hb_mem i hi1 hit)))))) hb_inj (by omega)
  let bR : ℕ → V := fun i ↦ b (i + 2)
  let aR : ℕ → V := fun i ↦ if i + 2 = t then a_last else f (i + 2)
  have haR_adj : ∀ i < t - 1, G.Adj (bR i) (aR i) ∧ G.Adj (aR i) (bR (i + 1)) := by
    intro i hi
    dsimp only [bR, aR]
    by_cases hit : i + 2 = t
    · simp only [hit, ↓reduceIte]
      have h1 : G.Adj (b t) a_last := hal_t
      have h2 : G.Adj a_last (b (t + 1)) := hal_t1.symm
      rw [show i + 1 + 2 = t + 1 by omega]
      exact ⟨h1, h2⟩
    · simp only [hit, ↓reduceIte]
      have hi2 : 2 ≤ i + 2 := by omega
      have hit' : i + 2 < t := by omega
      rw [show i + 1 + 2 = i + 2 + 1 by omega]
      exact ⟨(hf (i + 2) hi2 hit').1, (hf (i + 2) hi2 hit').2.1⟩
  have hbR_inj : ∀ i ≤ t - 1, ∀ j ≤ t - 1, bR i = bR j → i = j := by
    intro i hi j hj hij
    have := hb_inj (i + 2) (by omega) (j + 2) (by omega) hij
    omega
  have haR_inj : ∀ i < t - 1, ∀ j < t - 1, aR i = aR j → i = j := by
    intro i hi j hj hij
    wlog hij_le : i ≤ j generalizing i j
    · exact (this j hj i hi hij.symm (by omega)).symm
    rcases eq_or_lt_of_le hij_le with rfl | hij_lt
    · rfl
    · have hit : i + 2 ≠ t := by omega
      by_cases hjt : j + 2 = t
      · simp only [aR, hit, ↓reduceIte, hjt] at hij
        have hzS₂ := (hf (i + 2) (by omega) (by omega)).2.2.1
        exact absurd hij (fun h ↦ hzS₂ (h ▸ Finset.mem_insert_self a_last S₁))
      · simp only [aR, hit, ↓reduceIte, hjt] at hij
        have := (hf (j + 2) (by omega) (by omega)).2.2.2 (i + 2) (by omega) (by omega)
        exact absurd hij.symm this
  have haR_not_S₀ : ∀ i < t - 1, aR i ∉ S₀ := by
    intro i hi
    by_cases hit : i + 2 = t
    · simp only [aR, hit, ↓reduceIte]
      exact fun h ↦ hal_S₁ (Finset.mem_insert_of_mem h)
    · simp only [aR, hit, ↓reduceIte]
      have hzS₂ := (hf (i + 2) (by omega) (by omega)).2.2.1
      exact fun h ↦ hzS₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have haR_ne_a₀ : ∀ i < t - 1, aR i ≠ a₀ := by
    intro i hi hai
    by_cases hit : i + 2 = t
    · simp only [aR, hit, ↓reduceIte] at hai
      exact hal_S₁ (hai ▸ Finset.mem_insert_self a₀ S₀)
    · simp only [aR, hit, ↓reduceIte] at hai
      have hzS₂ := (hf (i + 2) (by omega) (by omega)).2.2.1
      exact hzS₂ (Finset.mem_insert_of_mem (hai ▸ Finset.mem_insert_self a₀ S₀))
  have hbR_ne_aR : ∀ i ≤ t - 1, ∀ j < t - 1, bR i ≠ aR j := by
    intro i hi j hj hbij
    apply haR_not_S₀ j hj
    rw [← hbij]
    by_cases hit : i + 2 = t + 1
    · dsimp only [bR]; rw [hit, hbt1]
      exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_self y B))
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (hb_mem (i + 2) (by omega) (by omega))))
  let pL : G.Walk (b 0) (b 1) := Walk.cons ha₀_0 (Walk.cons ha₀_1.symm Walk.nil)
  let pR : G.Walk (bR 0) (bR (t - 1)) := buildAltWalk G bR aR (t - 1) haR_adj
  have hq_start : b 1 = u := hb1
  have hq_end : b 2 = w := hb2
  let q' : G.Walk (b 1) (b 2) := q.copy hq_start.symm hq_end.symm
  have hR_start : bR 0 = b 2 := rfl
  have hR_end : bR (t - 1) = b (t + 1) := by
    dsimp only [bR]
    rw [show t - 1 + 2 = t + 1 by omega]
  let pR' : G.Walk (b 2) (b (t + 1)) := pR.copy hR_start hR_end
  let full : G.Walk (b 0) (b (t + 1)) := pL.append (q'.append pR')
  refine ⟨full.copy hb0 hbt1, (Walk.isPath_copy full hb0 hbt1).mpr (Walk.IsPath.mk' ?_), ?_⟩
  · have hq'_nd : q'.support.Nodup := by
      simpa [q', Walk.support_copy] using hq_nd
    have hpR'_nd : pR'.support.Nodup := by
      simpa [pR', Walk.support_copy] using
        nodup_support_buildAltWalk G bR aR (t - 1) haR_adj hbR_inj haR_inj hbR_ne_aR
    have hq'_mem : ∀ v ∈ q'.support, v = u ∨ v = w ∨ v ∈ Q_int := by
      intro v hv
      have hvq : v ∈ q.support := by simpa [q', Walk.support_copy] using hv
      by_cases hvu : v = u
      · exact Or.inl hvu
      · by_cases hvw : v = w
        · exact Or.inr (Or.inl hvw)
        · refine Or.inr (Or.inr ?_)
          simp [Q_int, hvq, hvu, hvw]
    have hpR'_mem : ∀ v ∈ pR'.support,
        (∃ i ≤ t - 1, v = b (i + 2)) ∨ (∃ i < t - 1, v = aR i) := by
      intro v hv
      have hvpR : v ∈ pR.support := by simpa [pR', Walk.support_copy] using hv
      exact mem_support_buildAltWalk G bR aR (t - 1) haR_adj v hvpR
    have hpR'_pos : 0 < pR'.length := by
      have hlen : pR'.length = 2 * (t - 1) := by
        simp [pR', pR, length_buildAltWalk]
      omega
    have hq'pR'_disj : List.Disjoint q'.support pR'.support.tail := by
      intro v hvq hvp
      have hvp' : v ∈ pR'.support := List.mem_of_mem_tail hvp
      have hv_ne_b2 : v ≠ b 2 := by
        intro hveq
        have hnd := hpR'_nd
        rw [walk_support_cons_tail pR' hpR'_pos, List.nodup_cons] at hnd
        exact hnd.1 (hveq ▸ hvp)
      rcases hpR'_mem v hvp' with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · have hi_pos : 1 ≤ i := by
          by_contra hi0
          have hi0' : i = 0 := by omega
          subst hi0'
          exact hv_ne_b2 rfl
        have hmemB' : b (i + 2) ∈ B ∨ b (i + 2) = y := by
          by_cases hit : i + 2 = t + 1
          · exact Or.inr (by rw [hit, hbt1])
          · exact Or.inl (hb_mem (i + 2) (by omega) (by omega))
        rcases hq'_mem (b (i + 2)) hvq with h | h | hQ
        · have := hb_inj (i + 2) (by omega) 1 (by omega) (h.trans hb1.symm)
          omega
        · have := hb_inj (i + 2) (by omega) 2 (by omega) (h.trans hb2.symm)
          omega
        · rcases hmemB' with hB' | hy'
          · exact (hQ_sub _ hQ).1 hB'
          · exact (hQ_sub _ hQ).2.2 hy'
      · rcases hq'_mem (aR i) hvq with rfl | rfl | hQ
        · exact haR_not_S₀ i hi (Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huB)))
        · exact haR_not_S₀ i hi (Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwB)))
        · exact haR_not_S₀ i hi (Finset.mem_union_right _ hQ)
    have hmid_nd : (q'.append pR').support.Nodup := by
      rw [Walk.support_append]
      exact List.Nodup.append hq'_nd (List.Nodup.tail hpR'_nd) hq'pR'_disj
    have hmid_mem : ∀ v ∈ (q'.append pR').support, v ∈ q'.support ∨ v ∈ pR'.support := by
      intro v hv
      rw [Walk.support_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_of_mem_tail h2)
    have hpL_nd : pL.support.Nodup := by
      have hxb1' : b 0 ≠ b 1 := fun h ↦ hxb1 (hb0 ▸ h)
      have hxa0 : b 0 ≠ a₀ := by rw [hb0]; exact fun h ↦ ha₀_S₀ (h ▸ hxS₀)
      have ha0b1 : a₀ ≠ b 1 := fun h ↦ ha₀_S₀ (h.symm ▸ hb1S₀)
      simp [pL, hxa0, hxb1', ha0b1]
    have hmid_pos : 0 < (q'.append pR').length := by
      rw [Walk.length_append]
      omega
    have hpL_mid_disj : List.Disjoint pL.support (q'.append pR').support.tail := by
      intro v hvpL hvmid
      have hvmid' : v ∈ (q'.append pR').support := List.mem_of_mem_tail hvmid
      have hv_ne_b1 : v ≠ b 1 := by
        intro hveq
        have hnd := hmid_nd
        rw [walk_support_cons_tail (q'.append pR') hmid_pos, List.nodup_cons] at hnd
        exact hnd.1 (hveq ▸ hvmid)
      have hvpL' : v = b 0 ∨ v = a₀ := by
        simp only [pL, Walk.support_cons, Walk.support_nil, List.mem_cons] at hvpL
        rcases hvpL with rfl | rfl | rfl | hfalse
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hv_ne_b1
        · exact absurd hfalse List.not_mem_nil
      obtain rfl | hva₀ := hvpL'
      · rcases hmid_mem (b 0) hvmid' with hvq | hvpR
        · rcases hq'_mem (b 0) hvq with h | h | hQ
          · exact hxb1 (hb0 ▸ h.trans hb1.symm)
          · have hxw : x = w := by rw [← hb0, h]
            rw [hxw] at hxB
            exact hxB hwB
          · exact (hQ_sub _ hQ).2.1 hb0
        · rcases hpR'_mem (b 0) hvpR with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
          · have := hb_inj 0 (by omega) (i + 2) (by omega) heq
            omega
          · exact haR_not_S₀ i hi (by rw [← heq, hb0]; exact hxS₀)
      · rw [hva₀] at hvmid'
        rcases hmid_mem a₀ hvmid' with hvq | hvpR
        · rcases hq'_mem a₀ hvq with h | h | hQ
          · exact ha₀_S₀ (h ▸ hb1 ▸ hb1S₀)
          · exact ha₀_S₀ (h ▸ Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwB)))
          · exact ha₀_S₀ (Finset.mem_union_right _ hQ)
        · rcases hpR'_mem a₀ hvpR with ⟨i, hi, heq⟩ | ⟨i, hi, heq⟩
          · apply ha₀_S₀
            rw [heq]
            by_cases hit : i + 2 = t + 1
            · rw [hit, hbt1]
              exact Finset.mem_union_left _
                (Finset.mem_insert_of_mem (Finset.mem_insert_self y B))
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (hb_mem (i + 2) (by omega) (by omega))))
          · exact haR_ne_a₀ i hi heq.symm
    change (pL.append (q'.append pR')).support.Nodup
    rw [Walk.support_append]
    exact List.Nodup.append hpL_nd (List.Nodup.tail hmid_nd) hpL_mid_disj
  · rw [Walk.length_copy]
    change (pL.append (q'.append pR')).length = 2 * t + q.length
    rw [Walk.length_append, Walk.length_append]
    have hpL_len : pL.length = 2 := by simp [pL]
    have hq'_len : q'.length = q.length := by simp [q']
    have hpR'_len : pR'.length = 2 * (t - 1) := by
      simp [pR', pR, length_buildAltWalk]
    omega

/-- **Lemma 2.1(b)** (`lem:large-vertices-paths`, part `(b)`):
Under the hypotheses of Lemma 2.1, if `G[B]` contains an edge, then there exists an `xy`-path of
length `2 * t + 1`. -/
theorem large_vertices_path_odd_sub {k t D : ℕ} (ht_ge : 2 ≤ t) (ht_le : t ≤ k)
    (hD : Fintype.card V + 2 * k + 2 ≤ 2 * D)
    (B : Finset V) (hB_card : B.card = t) (hB_deg : ∀ b ∈ B, D ≤ G.degree b)
    (x y : V) (hxy : x ≠ y) (hxB : x ∉ B) (hyB : y ∉ B)
    (hx_deg : Fintype.card V + t + 4 ≤ D + G.degree x)
    (hy_deg : Fintype.card V + t + 4 ≤ D + G.degree y)
    (hB_edge : ∃ u ∈ B, ∃ w ∈ B, G.Adj u w) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 * t + 1 := by
  classical
  obtain ⟨u, huB, w, hwB, huw⟩ := hB_edge
  let q : G.Walk u w := Walk.cons huw Walk.nil
  have hq_nd : q.support.Nodup := by
    simp [q, G.ne_of_adj huw]
  have hq_disj : ∀ v ∈ q.support, v ≠ u → v ≠ w → v ∉ B ∧ v ≠ x ∧ v ≠ y := by
    intro v hv hvu hvw
    simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons] at hv
    rcases hv with rfl | rfl | hfalse
    · exact absurd rfl hvu
    · exact absurd rfl hvw
    · exact absurd hfalse List.not_mem_nil
  have hq_card : (q.support.toFinset \ {u, w}).card ≤ 2 := by
    have hsub : q.support.toFinset \ {u, w} = ∅ := by
      ext v
      simp [q]
    rw [hsub, Finset.card_empty]
    omega
  obtain ⟨p, hp_path, hp_len⟩ :=
    large_vertices_splice_walk G ht_ge ht_le hD B hB_card hB_deg x y hxy hxB hyB hx_deg hy_deg
      u w huB hwB (G.ne_of_adj huw) q hq_nd hq_disj hq_card
  exact ⟨p, hp_path, by simpa [q] using hp_len⟩

/-- **Lemma 2.1(c), repaired** (`lem:large-vertices-paths`, part `(c)`):
Under the hypotheses of Lemma 2.1, if there exist distinct `b_i, b_j ∈ B` and an edge `a₂ a₂'`
with `a₂ ∈ N(b_i) \ (B ∪ {x, y})` and `a₂' ∈ N(b_j) \ (B ∪ {x, y})`, then there exists an
`xy`-path of length `2 * t + 3`. -/
theorem large_vertices_path_odd_add {k t D : ℕ} (ht_ge : 2 ≤ t) (ht_le : t ≤ k)
    (hD : Fintype.card V + 2 * k + 2 ≤ 2 * D)
    (B : Finset V) (hB_card : B.card = t) (hB_deg : ∀ b ∈ B, D ≤ G.degree b)
    (x y : V) (hxy : x ≠ y) (hxB : x ∉ B) (hyB : y ∉ B)
    (hx_deg : Fintype.card V + t + 4 ≤ D + G.degree x)
    (hy_deg : Fintype.card V + t + 4 ≤ D + G.degree y)
    (u w : V) (huB : u ∈ B) (hwB : w ∈ B) (huw : u ≠ w)
    (a₂ a₂' : V) (ha₂_u : G.Adj u a₂) (ha₂'_w : G.Adj w a₂') (ha₂_adj : G.Adj a₂ a₂')
    (ha₂B : a₂ ∉ B) (ha₂x : a₂ ≠ x) (ha₂y : a₂ ≠ y)
    (ha₂'B : a₂' ∉ B) (ha₂'x : a₂' ≠ x) (ha₂'y : a₂' ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length = 2 * t + 3 := by
  classical
  let q : G.Walk u w :=
    Walk.cons ha₂_u (Walk.cons ha₂_adj (Walk.cons ha₂'_w.symm Walk.nil))
  have ha₂_ne_a₂' : a₂ ≠ a₂' := G.ne_of_adj ha₂_adj
  have ha₂_ne_u : a₂ ≠ u := (G.ne_of_adj ha₂_u).symm
  have ha₂'_ne_w : a₂' ≠ w := (G.ne_of_adj ha₂'_w).symm
  have ha₂_ne_w : a₂ ≠ w := fun h ↦ ha₂B (h ▸ hwB)
  have ha₂'_ne_u : a₂' ≠ u := fun h ↦ ha₂'B (h ▸ huB)
  have hq_nd : q.support.Nodup := by
    simp [q, ha₂_ne_u.symm, ha₂'_ne_u.symm, huw, ha₂_ne_a₂', ha₂_ne_w, ha₂'_ne_w]
  have hq_disj : ∀ v ∈ q.support, v ≠ u → v ≠ w → v ∉ B ∧ v ≠ x ∧ v ≠ y := by
    intro v hv hvu hvw
    simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | rfl | hfalse
    · exact absurd rfl hvu
    · exact ⟨ha₂B, ha₂x, ha₂y⟩
    · exact ⟨ha₂'B, ha₂'x, ha₂'y⟩
    · exact absurd rfl hvw
    · exact absurd hfalse List.not_mem_nil
  have hq_card : (q.support.toFinset \ {u, w}).card ≤ 2 := by
    have hsub : q.support.toFinset \ {u, w} ⊆ ({a₂, a₂'} : Finset V) := by
      intro v hv
      simp only [q, Finset.mem_sdiff, List.mem_toFinset, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hv
      rcases hv.1 with rfl | rfl | rfl | rfl
      · exact absurd rfl hv.2.1
      · simp
      · simp
      · exact absurd rfl hv.2.2
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  obtain ⟨p, hp_path, hp_len⟩ :=
    large_vertices_splice_walk G ht_ge ht_le hD B hB_card hB_deg x y hxy hxB hyB hx_deg hy_deg
      u w huB hwB huw q hq_nd hq_disj hq_card
  exact ⟨p, hp_path, by simpa [q] using hp_len⟩

end LargeVerticesPaths

section Erratum1Counterexample

/-- Explicit 14-vertex counterexample graph refuting the unrepaired Lemma 2.1(c).
Vertices `0, 1, 2, 3` correspond to `x, y, b₁, b₂`, and `{4, ..., 13}` is a 10-vertex independent
set completely joined to `{0, 1, 2, 3}`, plus the single edge `0 ~ 2` (`x ~ b₁`). -/
def erratum1Graph : SimpleGraph (Fin 14) where
  Adj u v :=
    (u.1 < 4 ∧ 4 ≤ v.1) ∨ (4 ≤ u.1 ∧ v.1 < 4) ∨ (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

instance : DecidableRel erratum1Graph.Adj :=
  fun u v ↦ decidable_of_iff
    ((u.1 < 4 ∧ 4 ≤ v.1) ∨ (4 ≤ u.1 ∧ v.1 < 4) ∨ (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0))
    Iff.rfl

private lemma erratum1Graph_adj_iff (u v : Fin 14) :
    erratum1Graph.Adj u v ↔
      (u.1 < 4 ∧ 4 ≤ v.1) ∨ (4 ≤ u.1 ∧ v.1 < 4) ∨
      (u.1 = 0 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) :=
  Iff.rfl

private lemma erratum1Graph_degree_eq (v : Fin 14) :
    erratum1Graph.degree v =
      (Finset.univ.filter (fun w : Fin 14 ↦
        (v.1 < 4 ∧ 4 ≤ w.1) ∨ (4 ≤ v.1 ∧ w.1 < 4) ∨
        (v.1 = 0 ∧ w.1 = 2) ∨ (v.1 = 2 ∧ w.1 = 0))).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    erratum1Graph_adj_iff]

/-- Every simple path between vertices `< 4` in `erratum1Graph` has length at most `6`. -/
private lemma erratum1Graph_path_length_le_six {u v : Fin 14} (hu : u.1 < 4) (hv : v.1 < 4)
    (p : erratum1Graph.Walk u v) (hp : p.IsPath) : p.length ≤ 6 := by
  classical
  let C : Finset (Fin 14) := Finset.univ.filter (fun z : Fin 14 ↦ z.1 < 4)
  let U : Finset (Fin 14) := Finset.univ.filter (fun z : Fin 14 ↦ 4 ≤ z.1)
  have hC_card : C.card = 4 := by decide
  have hU_indep : ∀ a ∈ U, ∀ b ∈ U, ¬ erratum1Graph.Adj a b := by
    intro a ha b hb hadj
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [erratum1Graph_adj_iff] at hadj
    omega
  have hWalk : ∀ (m : ℕ) {a b : Fin 14} (w : erratum1Graph.Walk a b) (K : Finset (Fin 14)),
      w.length = m → a ∈ C → b ∈ C → w.support.Nodup →
      K ⊆ C → Disjoint K w.support.toFinset →
      (w.support.toFinset ∩ U).card ≤ 3 - K.card := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro a b w K hlen haC hbC hnd hKC hKdisj
      cases w with
      | nil =>
        have hsub : ({a} ∩ U : Finset (Fin 14)) = ∅ := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro rfl hzU
          simp only [C, U, Finset.mem_filter, Finset.mem_univ, true_and] at haC hzU
          omega
        simp [hsub]
      | @cons a y b hadj q =>
        rw [Walk.support_cons, List.nodup_cons] at hnd
        have ha_not_q : a ∉ q.support := hnd.1
        have hKq : Disjoint K q.support.toFinset :=
          Finset.disjoint_left.mpr fun z hzK hzq ↦ Finset.disjoint_left.mp hKdisj hzK
            (List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp hzq)))
        by_cases hyC : y ∈ C
        · have hq_len : q.length < m := by simp at hlen; omega
          have ih' := ih q.length hq_len q K rfl hyC hbC hnd.2 hKC hKq
          have hsub1 : ((Walk.cons hadj q).support.toFinset ∩ U) ⊆
              (q.support.toFinset ∩ U) := by
            intro z hz
            simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter,
              Finset.mem_insert] at hz ⊢
            rcases hz.1 with rfl | hzq
            · simp only [C, U, Finset.mem_filter, Finset.mem_univ, true_and] at haC hz
              omega
            · exact ⟨hzq, hz.2⟩
          exact (Finset.card_le_card hsub1).trans ih'
        · have hyU : y ∈ U := by
            simp only [C, U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hyC ⊢
            exact hyC
          cases q with
          | nil =>
            exact absurd hbC hyC
          | @cons y w₂ b hadj2 r =>
            have hw₂C : w₂ ∈ C := by
              by_contra hw₂C'
              have hw₂U : w₂ ∈ U := by
                simp only [C, U, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hw₂C' ⊢
                exact hw₂C'
              exact hU_indep y hyU w₂ hw₂U hadj2
            rw [Walk.support_cons, List.nodup_cons] at hnd
            have hr_len : r.length < m := by simp at hlen; omega
            have ha_not_K : a ∉ K :=
              Finset.disjoint_right.mp hKdisj (List.mem_toFinset.mpr (Walk.start_mem_support _))
            have ha_not_r : a ∉ r.support := fun h ↦ ha_not_q (List.mem_cons_of_mem y h)
            have hK'C : insert a K ⊆ C := Finset.insert_subset_iff.mpr ⟨haC, hKC⟩
            have hK'r : Disjoint (insert a K) r.support.toFinset := by
              rw [Finset.disjoint_insert_left]
              refine ⟨fun h ↦ ha_not_r (List.mem_toFinset.mp h), ?_⟩
              exact Finset.disjoint_left.mpr fun z hzK hzr ↦
                Finset.disjoint_left.mp hKq hzK
                  (List.mem_toFinset.mpr (List.mem_cons_of_mem y (List.mem_toFinset.mp hzr)))
            have hb_not_K' : b ∉ insert a K :=
              Finset.disjoint_right.mp hK'r (List.mem_toFinset.mpr r.end_mem_support)
            have hK'subCb : insert a K ⊆ C \ {b} :=
              Finset.subset_sdiff.mpr ⟨hK'C, Finset.disjoint_singleton_right.mpr hb_not_K'⟩
            have hCb_card : (C \ {b}).card = 3 := by
              rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hbC), hC_card,
                Finset.card_singleton]
            have hK'card_le : (insert a K).card ≤ 3 :=
              (Finset.card_le_card hK'subCb).trans hCb_card.le
            have ih' := ih r.length hr_len r (insert a K) rfl hw₂C hbC hnd.2.2 hK'C hK'r
            have hsub1 : ((Walk.cons hadj (Walk.cons hadj2 r)).support.toFinset ∩ U) ⊆
                insert y (r.support.toFinset ∩ U) := by
              intro z hz
              simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter,
                Finset.mem_insert] at hz ⊢
              rcases hz.1 with rfl | rfl | hzr
              · simp only [C, U, Finset.mem_filter, Finset.mem_univ, true_and] at haC hz
                omega
              · exact Or.inl rfl
              · exact Or.inr ⟨hzr, hz.2⟩
            have h1 : ((Walk.cons hadj (Walk.cons hadj2 r)).support.toFinset ∩ U).card ≤
                (r.support.toFinset ∩ U).card + 1 :=
              (Finset.card_le_card hsub1).trans (Finset.card_insert_le y _)
            have hK'card : (insert a K).card = K.card + 1 :=
              Finset.card_insert_of_notMem ha_not_K
            have hK'card_le2 : K.card + 1 ≤ 3 := by omega
            omega
  have h_U_bound : (p.support.toFinset ∩ U).card ≤ 3 := by
    have h0 := hWalk p.length p ∅ rfl (by simp [C, hu]) (by simp [C, hv]) hp.support_nodup
      (Finset.empty_subset C) (Finset.disjoint_empty_left _)
    simpa using h0
  have h_C_le : (p.support.toFinset ∩ C).card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hC_card.le
  have h_split : p.support.toFinset = (p.support.toFinset ∩ C) ∪ (p.support.toFinset ∩ U) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, C, U, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases lt_or_ge z.1 4 with h | h <;> simp [h]
  have hdisj : Disjoint (p.support.toFinset ∩ C) (p.support.toFinset ∩ U) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_inter, C, U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion := Finset.card_union_of_disjoint hdisj
  rw [← h_split] at hunion
  have h_tot : p.support.toFinset.card ≤ 7 := by omega
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  rw [← List.toFinset_card_of_nodup hp.support_nodup] at hlen
  omega

/-- **Erratum 1 Counterexample**: `erratum1Graph` on `14` vertices satisfies every hypothesis of
`lem:large-vertices-paths` (with `k = 2, t = 2, D = 10`, `B = {2, 3}`, `x = 0`, `y = 1`),
including `E(N(2), N(3)) ≠ ∅` (witnessed by `0 ∈ N(2)`, `4 ∈ N(3)`, `Adj 0 4`), yet contains no
`0-1` path of length `2 * t + 3 = 7`. -/
theorem erratum1_counterexample :
    let B : Finset (Fin 14) := {2, 3}
    2 ≤ 2 ∧ 2 ≤ 2 ∧
    Fintype.card (Fin 14) + 2 * 2 + 2 ≤ 2 * 10 ∧
    B.card = 2 ∧
    (∀ b ∈ B, 10 ≤ erratum1Graph.degree b) ∧
    (0 : Fin 14) ≠ 1 ∧ (0 : Fin 14) ∉ B ∧ (1 : Fin 14) ∉ B ∧
    Fintype.card (Fin 14) + 2 + 4 ≤ 10 + erratum1Graph.degree (0 : Fin 14) ∧
    Fintype.card (Fin 14) + 2 + 4 ≤ 10 + erratum1Graph.degree (1 : Fin 14) ∧
    (∃ i ∈ B, ∃ j ∈ B, i ≠ j ∧ ∃ a₂ ∈ erratum1Graph.neighborSet i,
      ∃ a₂' ∈ erratum1Graph.neighborSet j, erratum1Graph.Adj a₂ a₂') ∧
    ¬ ∃ p : erratum1Graph.Walk 0 1, p.IsPath ∧ p.length = 2 * 2 + 3 := by
  simp only [erratum1Graph_degree_eq, mem_neighborSet, erratum1Graph_adj_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_, ?_⟩
  · refine ⟨2, by decide, 3, by decide, by decide, 0, by decide, 4, by decide, by decide⟩
  · rintro ⟨p, hp, hlen⟩
    have hle := erratum1Graph_path_length_le_six (u := 0) (v := 1) (by decide) (by decide) p hp
    omega

end Erratum1Counterexample

section DegreeInfrastructure

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For any `m ≤ |V|`, there exists an `m`-element vertex subset `B` and a threshold `Δ` such
that every vertex in `B` has degree at least `Δ` and every vertex outside `B` has degree at most
`Δ` (with `Δ ≤ |V| - 1` when `1 ≤ m`). -/
theorem exists_top_degree_subset {m : ℕ} (hm : m ≤ Fintype.card V) :
    ∃ (B : Finset V) (Δ : ℕ),
      B.card = m ∧
      (∀ v ∈ B, Δ ≤ G.degree v) ∧
      (∀ v ∉ B, G.degree v ≤ Δ) ∧
      (1 ≤ m → Δ ≤ Fintype.card V - 1) := by
  classical
  induction m with
  | zero =>
    refine ⟨∅, Fintype.card V, Finset.card_empty, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun v _ ↦ (G.degree_lt_card_verts v).le, fun h ↦ by omega⟩
  | succ m ih =>
    obtain ⟨B, Δ, hB_card, hB_ge, hB_le, _⟩ := ih (Nat.le_of_succ_le hm)
    have hne : (Finset.univ \ B).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : B ⊆ Finset.univ := Finset.subset_univ B
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hB_card]
      omega
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
      Finset.exists_max_image (Finset.univ \ B) (fun v ↦ G.degree v) hne
    rw [Finset.mem_sdiff] at hv₀_mem
    have hcard_ins : (insert v₀ B).card = m + 1 := by
      rw [Finset.card_insert_of_notMem hv₀_mem.2, hB_card]
    refine ⟨insert v₀ B, G.degree v₀, hcard_ins, ?_, ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hvB
      · exact le_rfl
      · exact (hB_le v₀ hv₀_mem.2).trans (hB_ge v hvB)
    · intro v hv
      rw [Finset.mem_insert, not_or] at hv
      exact hv₀_max v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv.2⟩)
    · intro _
      have hlt := G.degree_lt_card_verts v₀
      omega

private lemma two_mul_sum_Icc_one (m : ℕ) :
    2 * (∑ j ∈ Finset.Icc 1 m, j) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsub, Finset.sum_insert (by simp)]
    linarith

/-- Degree-sum bound for graphs whose high-degree vertices outside `B ∪ F` have distinct degrees:
if every `v ∉ B` has `G.degree v ≤ Δ`, and any two distinct `x, y ∉ B ∪ F` with
`Fintype.card V - Δ + c ≤ G.degree x` and `Fintype.card V - Δ + c ≤ G.degree y` have distinct
degrees, then `4 * G.edgeFinset.card ≤ |V|^2 + 2 * (B.card + F.card + c) * |V|`. -/
theorem four_mul_card_edgeFinset_le_of_injOn_high
    (B F : Finset V) (Δ c : ℕ) (hc : 3 ≤ c)
    (hΔ_le : Δ ≤ Fintype.card V)
    (hB_le : ∀ v ∉ B, G.degree v ≤ Δ)
    (h_inj : ∀ x y : V, x ∉ B → x ∉ F → y ∉ B → y ∉ F → x ≠ y →
      Fintype.card V - Δ + c ≤ G.degree x → Fintype.card V - Δ + c ≤ G.degree y →
      G.degree x ≠ G.degree y) :
    4 * G.edgeFinset.card ≤
      Fintype.card V ^ 2 + 2 * (B.card + F.card + c) * Fintype.card V := by
  classical
  set n := Fintype.card V
  set H := B ∪ F
  set U := Finset.univ \ H
  have hsum_eq : 2 * G.edgeFinset.card = ∑ v : V, G.degree v :=
    (sum_degrees_eq_twice_card_edges G).symm
  have hpart : ∑ v : V, G.degree v = (∑ v ∈ H, G.degree v) + (∑ v ∈ U, G.degree v) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ H), add_comm]
  have hH_sum : ∑ v ∈ H, G.degree v ≤ (B.card + F.card) * n := by
    calc ∑ v ∈ H, G.degree v ≤ ∑ _v ∈ H, n :=
          Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
      _ = H.card * n := by simp
      _ ≤ (B.card + F.card) * n := Nat.mul_le_mul_right n (Finset.card_union_le B F)
  have hU_card : U.card ≤ n := by
    simpa [U, n] using Finset.card_le_univ U
  have hU_sum : 2 * (∑ v ∈ U, G.degree v) ≤ n ^ 2 + 2 * c * n := by
    by_cases hΔ_small : 2 * Δ < n + c
    · have h1 : ∑ v ∈ U, G.degree v ≤ U.card * Δ := by
        calc ∑ v ∈ U, G.degree v ≤ ∑ _v ∈ U, Δ := by
              refine Finset.sum_le_sum fun v hv ↦ hB_le v ?_
              rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hv
              exact hv.2.1
          _ = U.card * Δ := by simp
      have h2 : U.card * Δ ≤ n * Δ := Nat.mul_le_mul_right Δ hU_card
      nlinarith
    · have hΔ_big : n + c ≤ 2 * Δ := by omega
      let u := Fintype.card V - Δ
      let L := u + c
      let r := Fintype.card V - (2 * u + c)
      have hL_ge : 3 ≤ L := by dsimp [L]; omega
      let S : Finset V := U.filter (fun v ↦ L ≤ G.degree v)
      have hU_split : ∑ v ∈ U, G.degree v =
          (∑ v ∈ U \ S, G.degree v) + (∑ v ∈ S, G.degree v) := by
        rw [← Finset.sum_sdiff (Finset.filter_subset (fun v ↦ L ≤ G.degree v) U), add_comm]
      have hUS_le : ∑ v ∈ U \ S, G.degree v ≤ (U \ S).card * (L - 1) := by
        calc ∑ v ∈ U \ S, G.degree v ≤ ∑ _v ∈ U \ S, (L - 1) := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              rw [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hv
              have hlt := hv.2 hv.1
              omega
          _ = (U \ S).card * (L - 1) := by simp
      have hS_inj : Set.InjOn (fun v ↦ G.degree v - (L - 1)) (S : Set V) := by
        intro x hx y hy hxy
        by_contra hne
        simp only [S, Finset.coe_filter, Set.mem_ofPred_eq, U, Finset.mem_sdiff, Finset.mem_univ,
          true_and] at hx hy
        have hxB : x ∉ B := fun h ↦ hx.1 (Finset.mem_union_left F h)
        have hxF : x ∉ F := fun h ↦ hx.1 (Finset.mem_union_right B h)
        have hyB : y ∉ B := fun h ↦ hy.1 (Finset.mem_union_left F h)
        have hyF : y ∉ F := fun h ↦ hy.1 (Finset.mem_union_right B h)
        have hxL : Fintype.card V - Δ + c ≤ G.degree x := hx.2
        have hyL : Fintype.card V - Δ + c ≤ G.degree y := hy.2
        have hdeg_ne := h_inj x y hxB hxF hyB hyF hne hxL hyL
        dsimp [L, u] at hxy
        omega
      have hS_img_sub : S.image (fun v ↦ G.degree v - (L - 1)) ⊆ Finset.Icc 1 (r + 1) := by
        intro j hj
        rw [Finset.mem_image] at hj
        rcases hj with ⟨v, hv, rfl⟩
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, not_or] at hv
        have hv_deg := hB_le v hv.1.2.1
        have hvL : L ≤ G.degree v := hv.2
        rw [Finset.mem_Icc]
        dsimp [L, u, r] at hvL ⊢
        omega
      have hS_sum : ∑ v ∈ S, G.degree v ≤ S.card * (L - 1) + (r + 1) * (r + 2) / 2 := by
        have h4 := two_mul_sum_Icc_one (r + 1)
        have hdiv : ∑ j ∈ Finset.Icc 1 (r + 1), j = (r + 1) * (r + 2) / 2 :=
          Nat.eq_div_of_mul_eq_left (by decide) (by rw [mul_comm]; exact h4)
        have himg : ∑ v ∈ S, (G.degree v - (L - 1)) =
            ∑ j ∈ S.image (fun v ↦ G.degree v - (L - 1)), id j :=
          (Finset.sum_image (f := id) (g := fun v ↦ G.degree v - (L - 1))
            fun x hx y hy hxy ↦ hS_inj hx hy hxy).symm
        calc ∑ v ∈ S, G.degree v
            = ∑ v ∈ S, ((L - 1) + (G.degree v - (L - 1))) :=
              Finset.sum_congr rfl fun v hv ↦ by
                rw [Finset.mem_filter] at hv
                have hvL : L ≤ G.degree v := hv.2
                omega
          _ = S.card * (L - 1) + ∑ v ∈ S, (G.degree v - (L - 1)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          _ = S.card * (L - 1) + ∑ j ∈ S.image (fun v ↦ G.degree v - (L - 1)), id j := by
              rw [himg]
          _ ≤ S.card * (L - 1) + ∑ j ∈ Finset.Icc 1 (r + 1), j :=
              Nat.add_le_add_left (Finset.sum_le_sum_of_subset hS_img_sub) _
          _ = S.card * (L - 1) + (r + 1) * (r + 2) / 2 := by rw [hdiv]
      have hcard_split : (U \ S).card + S.card = U.card := by
        rw [← Finset.card_sdiff_add_card_inter U S]
        congr 2
        ext v
        simp [S]
      have hU_total : 2 * (∑ v ∈ U, G.degree v) ≤
          2 * n * (L - 1) + (r + 1) * (r + 2) := by
        have h1 : ∑ v ∈ U, G.degree v ≤ U.card * (L - 1) + (r + 1) * (r + 2) / 2 := by
          calc ∑ v ∈ U, G.degree v
              = (∑ v ∈ U \ S, G.degree v) + (∑ v ∈ S, G.degree v) := hU_split
            _ ≤ (U \ S).card * (L - 1) + (S.card * (L - 1) + (r + 1) * (r + 2) / 2) :=
                Nat.add_le_add hUS_le hS_sum
            _ = ((U \ S).card + S.card) * (L - 1) + (r + 1) * (r + 2) / 2 := by ring
            _ = U.card * (L - 1) + (r + 1) * (r + 2) / 2 := by rw [hcard_split]
        have h2 : U.card * (L - 1) ≤ n * (L - 1) := Nat.mul_le_mul_right (L - 1) hU_card
        have h3 : 2 * ((r + 1) * (r + 2) / 2) ≤ (r + 1) * (r + 2) := Nat.mul_div_le _ 2
        linarith
      have hn_eq : n = 2 * u + c + r := by dsimp [n, u, r]; omega
      have hL_sub : L - 1 = u + c - 1 := rfl
      rw [hL_sub] at hU_total
      have halg : 2 * n * (u + c - 1) + (r + 1) * (r + 2) ≤ n ^ 2 + 2 * c * n := by
        set k1 := u + c - 1
        have hk1 : k1 + 1 = u + c := by omega
        nlinarith
      exact hU_total.trans halg
  change 4 * G.edgeFinset.card ≤ n ^ 2 + 2 * (B.card + F.card + c) * n
  have h2G : 2 * G.edgeFinset.card ≤ (B.card + F.card) * n + ∑ v ∈ U, G.degree v := by
    omega
  have hmul2 : 2 * ((B.card + F.card) * n) = 2 * (B.card + F.card) * n := by ring
  have hmul3 : 2 * (B.card + F.card + c) * n = 2 * (B.card + F.card) * n + 2 * c * n := by ring
  linarith

end DegreeInfrastructure

end Papers.arxiv_2605_09798
