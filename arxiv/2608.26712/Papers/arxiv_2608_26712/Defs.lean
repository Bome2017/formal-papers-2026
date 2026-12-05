/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang
   Chen, "Signless Laplacian spectral conditions for rainbow matchings in a collection of
   bipartite graphs", arXiv:2608.26712, https://arxiv.org/abs/2608.26712. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for arXiv:2608.26712

This module defines the combinatorial and spectral objects used in the formalization of
Guo, Pan, Li, and Chen, *Signless Laplacian spectral conditions for rainbow matchings in a
collection of bipartite graphs* (`arXiv:2608.26712`, v2):

- Matchings (`HasMatching`), matching numbers (`matchingNumber`), rainbow matchings
  (`HasRainbowMatching`), rainbow matching numbers (`rainbowMatchingNumber`), and rainbow
  perfect matchings (`HasRainbowPerfectMatching`).
- Shifted graphs (`IsShifted`), bipartite-shifted graphs (`IsBipartiteShifted`), and Kelmans
  shift step relations (`KelmansShiftStep`, `ShiftStep`, `BipartiteShiftStep`).
- The extremal bipartite graph $K_{k-1, b} \cup \overline{K_{a-k+1}}$ (`extremalBipartiteGraph`),
  the extremal family $\mathfrak E_{a,b,t}$ (`ExtremalBipartiteSet`), and the extremal signless
  Laplacian spectral threshold $b + k - 1$ (`sharpThreshold`).
- Ordered signless Laplacian spectral radii $q_t^\downarrow(\mathcal G)$ (`qDown`), the spectral
  level $T$ (`maxSpectralLevel`), the extremal collection class $\mathfrak C_t$
  (`ExtremalCollectionClass`), and the symmetric-difference distance $d_\triangle(\mathcal G,
  \mathfrak C_t)$ (`edgeSymmDiffDist`, `distToExtremalCollection`).
- The Section 4 comparison graphs $H_r$ (`graphHr`), matching edges $e_j$ (`matchingEdge`),
  equitable quotient matrix $B$ (`quotientMatrixHr`), and polynomials $g(x) = x f(x)$
  (`charPolyHr`, `cubicFactorHr`).
-/

namespace Papers.arxiv_2608_26712

open SimpleGraph Polynomial

public section

/-! ### Rainbow matchings and rainbow perfect matchings -/

/-- A collection `G : ι → SimpleGraph V` admits a rainbow matching of size `r` if there exist `r`
distinct indices `c : Fin r ↪ ι` and `r` pairwise vertex-disjoint edges `e : Fin r → Sym2 V` such
that `e j ∈ (G (c j)).edgeSet` for every `j : Fin r`. -/
def HasRainbowMatching {V ι : Type*} (G : ι → SimpleGraph V) (r : ℕ) : Prop :=
  ∃ (c : Fin r ↪ ι) (e : Fin r → Sym2 V),
    (∀ j, e j ∈ (G (c j)).edgeSet) ∧
    Pairwise fun i j ↦ ∀ v : V, v ∈ e i → v ∉ e j

theorem hasRainbowMatching_def {V ι : Type*} (G : ι → SimpleGraph V) (r : ℕ) :
    HasRainbowMatching G r ↔
      ∃ (c : Fin r ↪ ι) (e : Fin r → Sym2 V),
        (∀ j, e j ∈ (G (c j)).edgeSet) ∧
        Pairwise fun i j ↦ ∀ v : V, v ∈ e i → v ∉ e j := by
  rfl

/-- A collection `G : ι → SimpleGraph V` admits a rainbow perfect matching if there exist distinct
indices `c : Fin r ↪ ι` and pairwise vertex-disjoint edges `e : Fin r → Sym2 V` with
`e j ∈ (G (c j)).edgeSet` that cover every vertex of `V`. -/
def HasRainbowPerfectMatching {V ι : Type*} (G : ι → SimpleGraph V) : Prop :=
  ∃ (r : ℕ) (c : Fin r ↪ ι) (e : Fin r → Sym2 V),
    (∀ j, e j ∈ (G (c j)).edgeSet) ∧
    (Pairwise fun i j ↦ ∀ v : V, v ∈ e i → v ∉ e j) ∧
    (∀ v : V, ∃ j : Fin r, v ∈ e j)

theorem hasRainbowPerfectMatching_def {V ι : Type*} (G : ι → SimpleGraph V) :
    HasRainbowPerfectMatching G ↔
      ∃ (r : ℕ) (c : Fin r ↪ ι) (e : Fin r → Sym2 V),
        (∀ j, e j ∈ (G (c j)).edgeSet) ∧
        (Pairwise fun i j ↦ ∀ v : V, v ∈ e i → v ∉ e j) ∧
        (∀ v : V, ∃ j : Fin r, v ∈ e j) := by
  rfl

/-- For a family `G : Fin k → SimpleGraph V` indexed by `Fin k`, admitting a rainbow matching of
size `k` is equivalent to selecting one edge from each `G i` so that the edges are pairwise
vertex-disjoint. -/
theorem hasRainbowMatching_fin_iff {V : Type*} {k : ℕ} (G : Fin k → SimpleGraph V) :
    HasRainbowMatching G k ↔
      ∃ e : Fin k → Sym2 V,
        (∀ i, e i ∈ (G i).edgeSet) ∧
        Pairwise fun i j ↦ ∀ v : V, v ∈ e i → v ∉ e j := by
  constructor
  · rintro ⟨c, e, he, hdisj⟩
    have hbij : Function.Bijective c := (Finite.injective_iff_bijective).mp c.injective
    let eqv := Equiv.ofBijective c hbij
    refine ⟨fun i ↦ e (eqv.symm i), fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have h := he (eqv.symm i)
      have hc : c (eqv.symm i) = i := eqv.apply_symm_apply i
      rwa [hc] at h
    · exact hdisj (fun h ↦ hij (eqv.symm.injective h))
  · rintro ⟨e, he, hdisj⟩
    exact ⟨Function.Embedding.refl _, e, he, hdisj⟩

private theorem mem_edgeSet_map_iff {V W : Type*} (φ : V ≃ W) (G : SimpleGraph V)
    (e : Sym2 V) :
    Sym2.map φ e ∈ (G.map φ.toEmbedding).edgeSet ↔ e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ u v =>
    change (G.map φ.toEmbedding).Adj (φ u) (φ v) ↔ G.Adj u v
    simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply, EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro ⟨u', v', hadj, rfl, rfl⟩
      exact hadj
    · intro hadj
      exact ⟨u, v, hadj, rfl, rfl⟩

/-- Transporting a family of graphs along a vertex equivalence preserves the existence of a
rainbow matching of size `r`. -/
theorem hasRainbowMatching_congr_equiv {V W ι : Type*} (φ : V ≃ W)
    (G : ι → SimpleGraph V) (r : ℕ) :
    HasRainbowMatching (fun i ↦ (G i).map φ.toEmbedding) r ↔ HasRainbowMatching G r := by
  constructor
  · rintro ⟨c, e, he, hdisj⟩
    refine ⟨c, fun j ↦ Sym2.map φ.symm (e j), fun j ↦ ?_, fun i j hij v hv hw ↦ ?_⟩
    · have h := he j
      have hmap : Sym2.map φ (Sym2.map φ.symm (e j)) = e j := by
        rw [Sym2.map_map]
        have hcomp : (φ : V → W) ∘ (φ.symm : W → V) = id := funext φ.apply_symm_apply
        rw [hcomp, Sym2.map_id]
        rfl
      exact (mem_edgeSet_map_iff φ (G (c j)) _).mp (hmap.symm ▸ h)
    · rw [Sym2.mem_map] at hv hw
      obtain ⟨v₁, hv₁, rfl⟩ := hv
      obtain ⟨v₂, hv₂, hvEq⟩ := hw
      have h12 : v₁ = v₂ := φ.symm.injective hvEq.symm
      subst h12
      exact hdisj hij v₁ hv₁ hv₂
  · rintro ⟨c, e, he, hdisj⟩
    refine ⟨c, fun j ↦ Sym2.map φ (e j), fun j ↦ ?_, fun i j hij w hw₁ hw₂ ↦ ?_⟩
    · exact (mem_edgeSet_map_iff φ (G (c j)) (e j)).mpr (he j)
    · rw [Sym2.mem_map] at hw₁ hw₂
      obtain ⟨v₁, hv₁, rfl⟩ := hw₁
      obtain ⟨v₂, hv₂, hvEq⟩ := hw₂
      have h12 : v₁ = v₂ := φ.injective hvEq.symm
      subst h12
      exact hdisj hij v₁ hv₁ hv₂

/-- Transporting a family of graphs along a vertex equivalence preserves the existence of a
rainbow perfect matching. -/
theorem hasRainbowPerfectMatching_congr_equiv {V W ι : Type*} (φ : V ≃ W)
    (G : ι → SimpleGraph V) :
    HasRainbowPerfectMatching (fun i ↦ (G i).map φ.toEmbedding) ↔
      HasRainbowPerfectMatching G := by
  constructor
  · rintro ⟨r, c, e, he, hdisj, hcov⟩
    refine ⟨r, c, fun j ↦ Sym2.map φ.symm (e j), fun j ↦ ?_, fun i j hij v hv hw ↦ ?_,
      fun v ↦ ?_⟩
    · have h := he j
      have hmap : Sym2.map φ (Sym2.map φ.symm (e j)) = e j := by
        rw [Sym2.map_map]
        have hcomp : (φ : V → W) ∘ (φ.symm : W → V) = id := funext φ.apply_symm_apply
        rw [hcomp, Sym2.map_id]
        rfl
      exact (mem_edgeSet_map_iff φ (G (c j)) _).mp (hmap.symm ▸ h)
    · rw [Sym2.mem_map] at hv hw
      obtain ⟨v₁, hv₁, rfl⟩ := hv
      obtain ⟨v₂, hv₂, hvEq⟩ := hw
      exact hdisj hij v₁ hv₁ (φ.symm.injective hvEq.symm ▸ hv₂)
    · obtain ⟨j, hj⟩ := hcov (φ v)
      exact ⟨j, Sym2.mem_map.mpr ⟨φ v, hj, by simp⟩⟩
  · rintro ⟨r, c, e, he, hdisj, hcov⟩
    refine ⟨r, c, fun j ↦ Sym2.map φ (e j), fun j ↦ ?_, fun i j hij w hw₁ hw₂ ↦ ?_,
      fun w ↦ ?_⟩
    · exact (mem_edgeSet_map_iff φ (G (c j)) (e j)).mpr (he j)
    · rw [Sym2.mem_map] at hw₁ hw₂
      obtain ⟨v₁, hv₁, rfl⟩ := hw₁
      obtain ⟨v₂, hv₂, hvEq⟩ := hw₂
      exact hdisj hij v₁ hv₁ (φ.injective hvEq.symm ▸ hv₂)
    · obtain ⟨j, hj⟩ := hcov (φ.symm w)
      exact ⟨j, Sym2.mem_map.mpr ⟨φ.symm w, hj, by simp⟩⟩

/-- On a finite vertex set of size `2 * n`, a collection of `n` graphs admits a rainbow perfect
matching if and only if it admits a rainbow matching of size `n`. -/
theorem hasRainbowPerfectMatching_iff_hasRainbowMatching {V : Type*} [Fintype V]
    {n : ℕ} (hcard : Fintype.card V = 2 * n) (G : Fin n → SimpleGraph V) :
    HasRainbowPerfectMatching G ↔ HasRainbowMatching G n := by
  classical
  constructor
  · rintro ⟨r, c, e, he, hdisj, hcov⟩
    have hr_le : r ≤ n := by
      have := Fintype.card_le_of_injective c c.injective
      simpa using this
    have hcov_card : Fintype.card V ≤ 2 * r := by
      let S : Finset V := Finset.univ.biUnion fun j : Fin r ↦ (e j).toFinset
      have hS_univ : S = Finset.univ := by
        ext v
        simp only [S, Finset.mem_biUnion, Finset.mem_univ, Sym2.mem_toFinset, true_and, iff_true]
        exact hcov v
      calc Fintype.card V = S.card := by rw [hS_univ, Finset.card_univ]
        _ ≤ ∑ j : Fin r, (e j).toFinset.card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin r, 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            induction e j using Sym2.ind with
            | _ u v =>
              rw [Sym2.toFinset_mk_eq]
              exact Finset.card_le_two
        _ = 2 * r := by simp [mul_comm]
    have hr_eq : r = n := by omega
    subst hr_eq
    exact ⟨c, e, he, hdisj⟩
  · rintro ⟨c, e, he, hdisj⟩
    refine ⟨n, c, e, he, hdisj, fun v ↦ ?_⟩
    let S : Finset V := Finset.univ.biUnion fun j : Fin n ↦ (e j).toFinset
    have hpair : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        fun j ↦ (e j).toFinset := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hy
      exact hdisj hij x (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hy)
    have hcard_each : ∀ j : Fin n, (e j).toFinset.card = 2 := by
      intro j
      have hne : ¬ (e j).IsDiag := (G (c j)).not_isDiag_of_mem_edgeSet (he j)
      exact Sym2.card_toFinset_of_not_isDiag _ hne
    have hS_card : S.card = Fintype.card V := by
      rw [Finset.card_biUnion hpair]
      simp [hcard_each, hcard, mul_comm]
    have hS_eq : S = Finset.univ := Finset.eq_univ_of_card S hS_card
    have hv : v ∈ S := by rw [hS_eq]; exact Finset.mem_univ v
    simpa [S] using hv

/-! ### Matchings, matching number, and rainbow matching number -/

/-- A graph `G` admits a matching of size `r` if there exist `r` pairwise vertex-disjoint edges
in `G.edgeSet` (`Main.tex`, Section 1). -/
@[expose] def HasMatching {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ e : Fin r → Sym2 V,
    (∀ j, e j ∈ G.edgeSet) ∧
    Pairwise fun i j ↦ ∀ v : V, v ∈ e i → v ∉ e j

theorem hasMatching_zero {V : Type*} (G : SimpleGraph V) : HasMatching G 0 :=
  ⟨Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0⟩

theorem hasRainbowMatching_zero {V ι : Type*} (G : ι → SimpleGraph V) :
    HasRainbowMatching G 0 :=
  ⟨Function.Embedding.ofIsEmpty, Fin.elim0, fun j ↦ j.elim0, fun i ↦ i.elim0⟩

theorem HasMatching.of_le {V : Type*} {G : SimpleGraph V} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : HasMatching G r₂) : HasMatching G r₁ := by
  obtain ⟨e, he, hdisj⟩ := h
  exact ⟨fun j ↦ e (Fin.castLE hr j), fun j ↦ he _,
    fun i j hij ↦ hdisj (fun hEq ↦ hij (Fin.castLE_injective hr hEq))⟩

theorem HasRainbowMatching.of_le {V ι : Type*} {G : ι → SimpleGraph V} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) (h : HasRainbowMatching G r₂) : HasRainbowMatching G r₁ := by
  obtain ⟨c, e, he, hdisj⟩ := h
  exact ⟨(Fin.castLEEmb hr).trans c, fun j ↦ e (Fin.castLE hr j), fun j ↦ he _,
    fun i j hij ↦ hdisj (fun hEq ↦ hij (Fin.castLE_injective hr hEq))⟩

theorem HasRainbowMatching.mono_le {V ι : Type*} {G H : ι → SimpleGraph V}
    (hGH : ∀ i, G i ≤ H i) {r : ℕ} (h : HasRainbowMatching G r) :
    HasRainbowMatching H r := by
  obtain ⟨c, e, he, hdisj⟩ := h
  exact ⟨c, e, fun j ↦ SimpleGraph.edgeSet_mono (hGH (c j)) (he j), hdisj⟩

theorem HasRainbowMatching.hasMatching_of_forall_le {V ι : Type*} {G : ι → SimpleGraph V}
    {H : SimpleGraph V} (hGH : ∀ i, G i ≤ H) {r : ℕ} (h : HasRainbowMatching G r) :
    HasMatching H r := by
  obtain ⟨c, e, he, hdisj⟩ := h
  exact ⟨e, fun j ↦ SimpleGraph.edgeSet_mono (hGH (c j)) (he j), hdisj⟩

private theorem two_mul_le_card_of_pairwise_disjoint_edges {V : Type*} [Fintype V]
    {r : ℕ} (e : Fin r → Sym2 V)
    (hnotdiag : ∀ j, ¬ (e j).IsDiag)
    (hdisj : Pairwise fun i j ↦ ∀ v : V, v ∈ e i → v ∉ e j) :
    2 * r ≤ Fintype.card V := by
  classical
  let S : Finset V := Finset.univ.biUnion fun j : Fin r ↦ (e j).toFinset
  have hpair : (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      fun j ↦ (e j).toFinset := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hdisj hij x (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hy)
  have hcard_each : ∀ j : Fin r, (e j).toFinset.card = 2 := fun j ↦
    Sym2.card_toFinset_of_not_isDiag _ (hnotdiag j)
  have hS_card : S.card = 2 * r := by
    rw [Finset.card_biUnion hpair]
    simp [hcard_each, mul_comm]
  rw [← hS_card]
  exact Finset.card_le_univ S

theorem two_mul_le_card_of_hasMatching {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ}
    (h : HasMatching G r) : 2 * r ≤ Fintype.card V := by
  obtain ⟨e, he, hdisj⟩ := h
  exact two_mul_le_card_of_pairwise_disjoint_edges e
    (fun j ↦ G.not_isDiag_of_mem_edgeSet (he j)) hdisj

theorem two_mul_le_card_of_hasRainbowMatching {V ι : Type*} [Fintype V]
    {G : ι → SimpleGraph V} {r : ℕ} (h : HasRainbowMatching G r) :
    2 * r ≤ Fintype.card V := by
  obtain ⟨c, e, he, hdisj⟩ := h
  exact two_mul_le_card_of_pairwise_disjoint_edges e
    (fun j ↦ (G (c j)).not_isDiag_of_mem_edgeSet (he j)) hdisj

/-- The matching number $\nu(G)$ of a finite simple graph `G` (`Main.tex`, Section 1). -/
noncomputable def matchingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {r : ℕ | r ≤ Fintype.card V ∧ HasMatching G r}

theorem le_matchingNumber_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} :
    r ≤ matchingNumber G ↔ HasMatching G r := by
  let S : Set ℕ := {k : ℕ | k ≤ Fintype.card V ∧ HasMatching G k}
  have hne : S.Nonempty := ⟨0, Nat.zero_le _, hasMatching_zero G⟩
  have hbdd : BddAbove S := ⟨Fintype.card V, fun _ hk ↦ hk.1⟩
  constructor
  · intro hr
    exact (Nat.sSup_mem hne hbdd).2.of_le hr
  · intro hr
    have hcard : r ≤ Fintype.card V := by
      have := two_mul_le_card_of_hasMatching hr; omega
    exact le_csSup hbdd ⟨hcard, hr⟩

private theorem matchingNumber_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    matchingNumber G ≤ matchingNumber H := by
  rw [le_matchingNumber_iff]
  obtain ⟨m, hm, hdisj⟩ := le_matchingNumber_iff.mp (le_refl (matchingNumber G))
  refine ⟨fun j ↦ Sym2.map φ (m j), fun j ↦ ?_, fun i j hij w hw₁ hw₂ ↦ ?_⟩
  · induction hmj : m j using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := by
        have := hm j
        rwa [hmj] at this
      dsimp only
      rw [hmj]
      change H.Adj (φ u) (φ v)
      exact φ.map_rel_iff.mpr hadj
  · rw [Sym2.mem_map] at hw₁ hw₂
    obtain ⟨u₁, hu₁, rfl⟩ := hw₁
    obtain ⟨u₂, hu₂, huEq⟩ := hw₂
    exact hdisj hij u₁ hu₁ (φ.injective huEq.symm ▸ hu₂)

/-- Graph isomorphisms preserve the matching number. -/
theorem Iso.matchingNumber_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    matchingNumber G = matchingNumber H :=
  le_antisymm (matchingNumber_le_of_iso e) (matchingNumber_le_of_iso e.symm)

/-- The rainbow matching number $\nu_r(\mathcal G)$ of a collection of simple graphs on a finite
vertex set (`Main.tex`, Section 1). -/
noncomputable def rainbowMatchingNumber {V ι : Type*} [Fintype V]
    (G : ι → SimpleGraph V) : ℕ :=
  sSup {r : ℕ | r ≤ Fintype.card V ∧ HasRainbowMatching G r}

theorem le_rainbowMatchingNumber_iff {V ι : Type*} [Fintype V]
    {G : ι → SimpleGraph V} {r : ℕ} :
    r ≤ rainbowMatchingNumber G ↔ HasRainbowMatching G r := by
  let S : Set ℕ := {k : ℕ | k ≤ Fintype.card V ∧ HasRainbowMatching G k}
  have hne : S.Nonempty := ⟨0, Nat.zero_le _, hasRainbowMatching_zero G⟩
  have hbdd : BddAbove S := ⟨Fintype.card V, fun _ hk ↦ hk.1⟩
  constructor
  · intro hr
    exact (Nat.sSup_mem hne hbdd).2.of_le hr
  · intro hr
    have hcard : r ≤ Fintype.card V := by
      have := two_mul_le_card_of_hasRainbowMatching hr; omega
    exact le_csSup hbdd ⟨hcard, hr⟩

theorem rainbowMatchingNumber_lt_iff {V ι : Type*} [Fintype V]
    {G : ι → SimpleGraph V} {t : ℕ} :
    rainbowMatchingNumber G < t ↔ ¬ HasRainbowMatching G t := by
  rw [← not_le, le_rainbowMatchingNumber_iff]

theorem rainbowMatchingNumber_le_matchingNumber {V ι : Type*} [Fintype V]
    {G : ι → SimpleGraph V} {H : SimpleGraph V} (hGH : ∀ i, G i ≤ H) :
    rainbowMatchingNumber G ≤ matchingNumber H := by
  rw [le_matchingNumber_iff]
  exact (le_rainbowMatchingNumber_iff.mp le_rfl).hasMatching_of_forall_le hGH

theorem rainbowMatchingNumber_congr_equiv {V W ι : Type*} [Fintype V] [Fintype W]
    (φ : V ≃ W) (G : ι → SimpleGraph V) :
    rainbowMatchingNumber (fun i ↦ (G i).map φ.toEmbedding) = rainbowMatchingNumber G := by
  apply le_antisymm
  · rw [le_rainbowMatchingNumber_iff, ← hasRainbowMatching_congr_equiv φ G]
    exact le_rainbowMatchingNumber_iff.mp le_rfl
  · rw [le_rainbowMatchingNumber_iff, hasRainbowMatching_congr_equiv φ G]
    exact le_rainbowMatchingNumber_iff.mp le_rfl

/-! ### Shifted graphs, bipartite-shifted graphs, and shift steps -/

/-- A graph `G` on `Fin n` is shifted if every $(x, y)$-shift with $x < y$ leaves `G`
unchanged (`Main.tex`, Section 3). -/
def IsShifted {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x y : Fin n, x < y → G.kelmans x y = G

theorem isShifted_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsShifted G ↔ ∀ x y : Fin n, x < y → G.kelmans x y = G := by
  rfl

/-- A bipartite graph `G` on `Fin a ⊕ Fin b` is bipartite-shifted if `G ≤ K_{a, b}` and every
within-part $(x, y)$-shift with $x < y$ leaves `G` unchanged (`Main.tex`, Section 3). -/
def IsBipartiteShifted {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) : Prop :=
  G ≤ completeBipartiteGraph (Fin a) (Fin b) ∧
  (∀ x₁ x₂ : Fin a, x₁ < x₂ → G.kelmans (.inl x₁) (.inl x₂) = G) ∧
  (∀ y₁ y₂ : Fin b, y₁ < y₂ → G.kelmans (.inr y₁) (.inr y₂) = G)

theorem isBipartiteShifted_def {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) :
    IsBipartiteShifted G ↔
      G ≤ completeBipartiteGraph (Fin a) (Fin b) ∧
      (∀ x₁ x₂ : Fin a, x₁ < x₂ → G.kelmans (.inl x₁) (.inl x₂) = G) ∧
      (∀ y₁ y₂ : Fin b, y₁ < y₂ → G.kelmans (.inr y₁) (.inr y₂) = G) := by
  rfl

/-- `KelmansShiftStep G G'` holds when `G'` is obtained from `G` by a single $(x, y)$-shift
with `x ≠ y` (`Main.tex`, Section 3, line 191). -/
inductive KelmansShiftStep {V : Type*} : SimpleGraph V → SimpleGraph V → Prop where
  | shift (G : SimpleGraph V) {x y : V} (h : x ≠ y) : KelmansShiftStep G (G.kelmans x y)

/-- `ShiftStep G G'` holds when `G'` is obtained from `G` on `Fin n` by a single $(x, y)$-shift
with `x < y` (`Main.tex`, Section 3, line 197). -/
inductive ShiftStep {n : ℕ} : SimpleGraph (Fin n) → SimpleGraph (Fin n) → Prop where
  | shift (G : SimpleGraph (Fin n)) {x y : Fin n} (h : x < y) :
      ShiftStep G (G.kelmans x y)

/-- `BipartiteShiftStep G G'` holds when `G'` is obtained from `G` by a single within-part
$(x, y)$-shift (`x < y` in `Fin a` or `Fin b`, `Main.tex`, Section 3, line 209). -/
inductive BipartiteShiftStep {a b : ℕ} :
    SimpleGraph (Fin a ⊕ Fin b) → SimpleGraph (Fin a ⊕ Fin b) → Prop where
  | left (G : SimpleGraph (Fin a ⊕ Fin b)) {x₁ x₂ : Fin a} (h : x₁ < x₂) :
      BipartiteShiftStep G (G.kelmans (.inl x₁) (.inl x₂))
  | right (G : SimpleGraph (Fin a ⊕ Fin b)) {y₁ y₂ : Fin b} (h : y₁ < y₂) :
      BipartiteShiftStep G (G.kelmans (.inr y₁) (.inr y₂))

theorem ShiftStep.to_kelmansShiftStep {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (h : ShiftStep G G') : KelmansShiftStep G G' := by
  cases h with
  | shift hlt => exact KelmansShiftStep.shift G (ne_of_lt hlt)

theorem BipartiteShiftStep.to_kelmansShiftStep {a b : ℕ}
    {G G' : SimpleGraph (Fin a ⊕ Fin b)} (h : BipartiteShiftStep G G') :
    KelmansShiftStep G G' := by
  cases h with
  | left hlt =>
      exact KelmansShiftStep.shift G (fun hEq ↦ ne_of_lt hlt (Sum.inl.inj hEq))
  | right hlt =>
      exact KelmansShiftStep.shift G (fun hEq ↦ ne_of_lt hlt (Sum.inr.inj hEq))

/-! ### Extremal bipartite graph, extremal families, and spectral threshold -/

/-- The extremal bipartite graph $K_{k-1, b} \cup \overline{K_{a-k+1}}$ appearing in Theorem 2.1
and Figure 1 of `Main.tex`. -/
def extremalBipartiteGraph (k a b : ℕ) :
    SimpleGraph ((Fin (k - 1) ⊕ Fin b) ⊕ Fin (a - k + 1)) :=
  (completeBipartiteGraph (Fin (k - 1)) (Fin b)) ⊕g (⊥ : SimpleGraph (Fin (a - k + 1)))

theorem extremalBipartiteGraph_def (k a b : ℕ) :
    extremalBipartiteGraph k a b =
      (completeBipartiteGraph (Fin (k - 1)) (Fin b)) ⊕g
        (⊥ : SimpleGraph (Fin (a - k + 1))) := by
  rfl

/-- Decidability of adjacency in `extremalBipartiteGraph k a b`. -/
scoped instance decidableRel_extremalBipartiteGraph (k a b : ℕ) :
    DecidableRel (extremalBipartiteGraph k a b).Adj := by
  rintro (x | x) (y | y)
  · rw [extremalBipartiteGraph_def, SimpleGraph.sum_adj_inl]
    rw [completeBipartiteGraph_adj]
    infer_instance
  · rw [extremalBipartiteGraph_def]
    exact isFalse (by simp)
  · rw [extremalBipartiteGraph_def]
    exact isFalse (by simp)
  · rw [extremalBipartiteGraph_def, SimpleGraph.sum_adj_inr]
    exact isFalse (by simp)

/-- The set $\mathfrak E_{a,b,t}$ of all bipartite graphs on `(X, Y)` isomorphic to
$K_{t-1, b} \cup \overline{K_{a-t+1}}$ (`Main.tex`, Section 2, line 160). -/
@[expose] def ExtremalBipartiteSet {V : Type*} (X Y : Finset V) (t a b : ℕ) :
    Set (SimpleGraph V) :=
  {H : SimpleGraph V |
    H.IsBipartiteWith (X : Set V) (Y : Set V) ∧ Nonempty (H ≃g extremalBipartiteGraph t a b)}

/-- The signless Laplacian spectral threshold $b + k - 1$ of
$K_{k-1, b} \cup \overline{K_{a-k+1}}$ (`Main.tex`, Section 2, Theorem 2.1). -/
def sharpThreshold (k b : ℕ) : ℝ :=
  (b : ℝ) + (k : ℝ) - 1

theorem sharpThreshold_def (k b : ℕ) :
    sharpThreshold k b = (b : ℝ) + (k : ℝ) - 1 := by
  rfl

/-! ### Ordered spectral radii, spectral level $T$, and stability distance -/

/-- The `t`-th largest signless Laplacian spectral radius $q_t^\downarrow(\mathcal G)$ (1-indexed
for `1 ≤ t ≤ m`, taking value `0` out of range) (`Main.tex`, Section 2, lines 167–168). -/
noncomputable def qDown {V : Type*} [Fintype V] {m : ℕ}
    (G : Fin m → SimpleGraph V) [∀ i, DecidableRel (G i).Adj] (t : ℕ) : ℝ :=
  if _ : 1 ≤ t ∧ t ≤ m then
    let σ := Tuple.sort fun i : Fin m ↦ - (G i).signlessLapSpectralRadius
    (G (σ ⟨t - 1, by omega⟩)).signlessLapSpectralRadius
  else 0

theorem qDown_antitone {V : Type*} [Fintype V] {m : ℕ}
    (G : Fin m → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ m) :
    qDown G t₂ ≤ qDown G t₁ := by
  have h1 : 1 ≤ t₁ ∧ t₁ ≤ m := ⟨ht₁, le_trans ht₁₂ ht₂⟩
  have h2 : 1 ≤ t₂ ∧ t₂ ≤ m := ⟨le_trans ht₁ ht₁₂, ht₂⟩
  simp only [qDown, h1, h2, and_self, ↓reduceDIte]
  have hmono := Tuple.monotone_sort (fun i : Fin m ↦ - (G i).signlessLapSpectralRadius)
  have hle : (⟨t₁ - 1, by omega⟩ : Fin m) ≤ ⟨t₂ - 1, by omega⟩ := by
    change t₁ - 1 ≤ t₂ - 1; omega
  have hneg := hmono hle
  dsimp only [Function.comp_apply] at hneg
  linarith

theorem le_qDown_iff {V : Type*} [Fintype V] {m : ℕ}
    (G : Fin m → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    {c : ℝ} {t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) :
    c ≤ qDown G t ↔
      ∃ I : Finset (Fin m), t ≤ I.card ∧ ∀ i ∈ I, c ≤ (G i).signlessLapSpectralRadius := by
  classical
  let f : Fin m → ℝ := fun i ↦ (G i).signlessLapSpectralRadius
  let σ : Equiv.Perm (Fin m) := Tuple.sort (fun i ↦ -f i)
  have hanti : Antitone (fun j : Fin m ↦ f (σ j)) := fun j₁ j₂ hj ↦ by
    have hneg := Tuple.monotone_sort (fun i ↦ -f i) hj
    dsimp only [Function.comp_apply] at hneg
    linarith
  have hq : qDown G t = f (σ ⟨t - 1, by omega⟩) := by
    simp only [qDown, ht1, htm, and_self, ↓reduceDIte]
    rfl
  rw [hq]
  constructor
  · intro hc
    let J : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.val < t
    refine ⟨J.image σ, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ σ.injective]
      have hcardJ : J.card = t := by
        let e : Fin t ↪ Fin m :=
          ⟨fun j ↦ ⟨j.val, Nat.lt_of_lt_of_le j.isLt htm⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
        have hJ : J = Finset.univ.map e := by
          ext j
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
          exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.isLt⟩
        rw [hJ, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact hcardJ.ge
    · intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      have hj_le : j ≤ ⟨t - 1, by omega⟩ := by
        change j.val ≤ t - 1
        have := (Finset.mem_filter.mp hj).2
        omega
      exact hc.trans (hanti hj_le)
  · rintro ⟨I, hIcard, hI⟩
    by_contra hlt
    push Not at hlt
    let K : Finset (Fin m) := I.image σ.symm
    have hKcard : t ≤ K.card := by
      rw [Finset.card_image_of_injective _ σ.symm.injective]
      exact hIcard
    have hKsub : K ⊆ Finset.univ.filter fun j : Fin m ↦ j.val < t - 1 := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hge
      push Not at hge
      have hj_ge : (⟨t - 1, by omega⟩ : Fin m) ≤ j := by
        change t - 1 ≤ j.val; exact hge
      have hle_j : f (σ j) ≤ f (σ ⟨t - 1, by omega⟩) := hanti hj_ge
      rw [Finset.mem_image] at hj
      obtain ⟨i, hiI, hij⟩ := hj
      have hσj : σ j = i := by rw [← hij, σ.apply_symm_apply]
      have hci : c ≤ f i := hI i hiI
      rw [← hσj] at hci
      linarith
    have hfilt_card : (Finset.univ.filter fun j : Fin m ↦ j.val < t - 1).card = t - 1 := by
      let e : Fin (t - 1) ↪ Fin m :=
        ⟨fun j ↦ ⟨j.val, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
      have hset : (Finset.univ.filter fun j : Fin m ↦ j.val < t - 1) = Finset.univ.map e := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.isLt⟩
      rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hKsub
    rw [hfilt_card] at hle
    omega

/-- The threshold level $T = \max(\{1\} \cup \{t : 2 \le t \le \min(m, a),\
q_t^\downarrow(\mathcal G) \ge b + t - 1\})$ (`Main.tex`, Section 2, line 168). -/
@[expose] noncomputable def maxSpectralLevel {V : Type*} [Fintype V] {m : ℕ}
    (G : Fin m → SimpleGraph V) [∀ i, DecidableRel (G i).Adj] (a b : ℕ) : ℕ :=
  let s := min m a
  max 1 (((Finset.Icc 2 s).filter fun t ↦ sharpThreshold t b ≤ qDown G t).sup id)

/-- The set $\mathfrak C_t$ of collections $\mathcal F = \{F_1, \dots, F_m\}$ for which there
exists $H \in \mathfrak E_{a,b,t}$ such that every $F_i$ is a spanning subgraph of $H$ and at
least $t$ members equal $H$ (`Main.tex`, Section 2, line 175). -/
@[expose] def ExtremalCollectionClass {V : Type*} (X Y : Finset V) (m t a b : ℕ) :
    Set (Fin m → SimpleGraph V) :=
  {F : Fin m → SimpleGraph V |
    ∃ H ∈ ExtremalBipartiteSet X Y t a b,
      (∀ i : Fin m, F i ≤ H) ∧
      ∃ I : Finset (Fin m), t ≤ I.card ∧ ∀ i ∈ I, F i = H}

/-- The normalized maximum edge symmetric difference
$\max_{i \in [m]} |E(G_i) \triangle E(F_i)| / (a b)$ (`Main.tex`, Section 2, line 178). -/
@[expose] noncomputable def edgeSymmDiffDist {V : Type*} [Fintype V] {m : ℕ}
    (G F : Fin m → SimpleGraph V) (a b : ℕ) : ℝ := by
  classical
  exact (((Finset.univ : Finset (Fin m)).sup fun i ↦
    (symmDiff (G i).edgeFinset (F i).edgeFinset).card : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ))

/-- The distance $d_\triangle(\mathcal G, \mathfrak C_t)$ from a collection `G` to the extremal
collection class $\mathfrak C_t$ (`Main.tex`, Section 2, line 177). -/
@[expose] noncomputable def distToExtremalCollection {V : Type*} [Fintype V] {m : ℕ}
    (G : Fin m → SimpleGraph V) (X Y : Finset V) (t a b : ℕ) : ℝ :=
  sInf ((fun F ↦ edgeSymmDiffDist G F a b) '' ExtremalCollectionClass X Y m t a b)

/-! ### Section 4 comparison graphs $H_r$, matching edges $e_j$, and quotient matrix $B$ -/

/-- The matching edge $e_j = \{j, (k - j + 1)'\}$ (0-indexed: `inl j` and `inr (k - 1 - j)`)
used in Section 4 of `Main.tex`. -/
def matchingEdge {k a b : ℕ} (hka : k ≤ a) (hkb : k ≤ b) (j : Fin k) :
    Sym2 (Fin a ⊕ Fin b) :=
  s(Sum.inl ⟨j.val, Nat.lt_of_lt_of_le j.isLt hka⟩,
    Sum.inr ⟨k - 1 - j.val, by omega⟩)

theorem matchingEdge_def {k a b : ℕ} (hka : k ≤ a) (hkb : k ≤ b) (j : Fin k) :
    matchingEdge hka hkb j =
      s(Sum.inl ⟨j.val, Nat.lt_of_lt_of_le j.isLt hka⟩,
        Sum.inr ⟨k - 1 - j.val, by omega⟩) := by
  rfl

/-- The matching edges `e_0, ..., e_{k-1}` are pairwise vertex-disjoint. -/
theorem pairwise_disjoint_matchingEdge {k a b : ℕ} (hka : k ≤ a) (hkb : k ≤ b) :
    Pairwise fun i j : Fin k ↦ ∀ v, v ∈ matchingEdge hka hkb i → v ∉ matchingEdge hka hkb j := by
  intro i j hij v hvi hvj
  rw [matchingEdge_def, Sym2.mem_iff] at hvi hvj
  rcases hvi with rfl | rfl <;> rcases hvj with h | h
  · exact hij (Fin.ext (by simpa using congrArg (fun x ↦ x.val) (Sum.inl.inj h)))
  · exact Sum.inl_ne_inr h
  · exact Sum.inr_ne_inl h
  · have hval : k - 1 - i.val = k - 1 - j.val := by
      simpa using congrArg (fun x ↦ x.val) (Sum.inr.inj h)
    exact hij (Fin.ext (by omega))

/-- The Section 4 comparison graph $H_r = K_{a, b} - \{u v' \mid u \in [r, a], v' \in [k-r+1, b]'\}$
on `Fin a ⊕ Fin b` (0-indexed: an edge between `inl u` and `inr v` is present iff
`u.val < r - 1 ∨ v.val < k - r`).
Note that $H_k$ (`r = k`) is $K_{k-1, b} \cup \overline{K_{a-k+1}}$ and $H_1$ (`r = 1`) is
$K_{a, k-1} \cup \overline{K_{b-k+1}}$. -/
def graphHr (k a b r : ℕ) : SimpleGraph (Fin a ⊕ Fin b) where
  Adj x y :=
    match x, y with
    | .inl u, .inr v => u.val < r - 1 ∨ v.val < k - r
    | .inr v, .inl u => u.val < r - 1 ∨ v.val < k - r
    | _, _ => False
  symm := ⟨by rintro (u | v) (u' | v') h <;> exact h⟩
  loopless := ⟨by rintro (u | v) h <;> exact h⟩

@[simp]
theorem graphHr_adj_inl_inr (k a b r : ℕ) (u : Fin a) (v : Fin b) :
    (graphHr k a b r).Adj (.inl u) (.inr v) ↔ u.val < r - 1 ∨ v.val < k - r := by
  rfl

@[simp]
theorem graphHr_adj_inr_inl (k a b r : ℕ) (v : Fin b) (u : Fin a) :
    (graphHr k a b r).Adj (.inr v) (.inl u) ↔ u.val < r - 1 ∨ v.val < k - r := by
  rfl

@[simp]
theorem graphHr_adj_inl_inl (k a b r : ℕ) (u u' : Fin a) :
    ¬ (graphHr k a b r).Adj (.inl u) (.inl u') := by
  intro h; exact h

@[simp]
theorem graphHr_adj_inr_inr (k a b r : ℕ) (v v' : Fin b) :
    ¬ (graphHr k a b r).Adj (.inr v) (.inr v') := by
  intro h; exact h

/-- Decidability of adjacency in `graphHr k a b r`. -/
scoped instance decidableRel_graphHr (k a b r : ℕ) : DecidableRel (graphHr k a b r).Adj := by
  rintro (u | v) (u' | v')
  · exact isFalse (graphHr_adj_inl_inl k a b r u u')
  · exact decidable_of_iff' _ (graphHr_adj_inl_inr k a b r u v')
  · exact decidable_of_iff' _ (graphHr_adj_inr_inl k a b r v u')
  · exact isFalse (graphHr_adj_inr_inr k a b r v v')

theorem graphHr_le_completeBipartiteGraph (k a b r : ℕ) :
    graphHr k a b r ≤ completeBipartiteGraph (Fin a) (Fin b) := by
  rintro (u | v) (u' | v') h
  · exact (graphHr_adj_inl_inl k a b r u u' h).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (graphHr_adj_inr_inr k a b r v v' h).elim

/-- Explicit graph isomorphism $H_k \cong K_{k-1, b} \cup \overline{K_{a-k+1}}$ when
`1 ≤ k ≤ a`. -/
def graphHkIsoExtremal {k a b : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) :
    graphHr k a b k ≃g extremalBipartiteGraph k a b where
  toFun
    | .inl u =>
        if h : u.val < k - 1 then .inl (.inl ⟨u.val, h⟩)
        else .inr ⟨u.val - (k - 1), by omega⟩
    | .inr v => .inl (.inr v)
  invFun
    | .inl (.inl u) => .inl ⟨u.val, by omega⟩
    | .inl (.inr v) => .inr v
    | .inr u => .inl ⟨u.val + (k - 1), by omega⟩
  left_inv := by
    rintro (u | v)
    · by_cases h : u.val < k - 1
      · simp [h]
      · simp only [h, ↓reduceDIte, Sum.inl.injEq]
        apply Fin.ext
        dsimp
        omega
    · rfl
  right_inv := by
    rintro ((u | v) | u)
    · simp [u.isLt]
    · rfl
    · have h : ¬ (u.val + (k - 1) < k - 1) := by omega
      simp [h]
  map_rel_iff' := by
    rintro (u | v) (u' | v')
    · by_cases hu : u.val < k - 1 <;> by_cases hu' : u'.val < k - 1 <;>
        simp [hu, hu', extremalBipartiteGraph_def]
    · by_cases hu : u.val < k - 1 <;> simp [hu, extremalBipartiteGraph_def]
    · by_cases hu' : u'.val < k - 1 <;> simp [hu', extremalBipartiteGraph_def]
    · simp [extremalBipartiteGraph_def]

/-- Explicit graph isomorphism $H_1 \cong K_{k-1, a} \cup \overline{K_{b-k+1}}$ when
`1 ≤ k ≤ b`. -/
def graphH1IsoExtremal {k a b : ℕ} (hk : 1 ≤ k) (hkb : k ≤ b) :
    graphHr k a b 1 ≃g extremalBipartiteGraph k b a where
  toFun
    | .inl u => .inl (.inr u)
    | .inr v =>
        if h : v.val < k - 1 then .inl (.inl ⟨v.val, h⟩)
        else .inr ⟨v.val - (k - 1), by omega⟩
  invFun
    | .inl (.inl v) => .inr ⟨v.val, by omega⟩
    | .inl (.inr u) => .inl u
    | .inr v => .inr ⟨v.val + (k - 1), by omega⟩
  left_inv := by
    rintro (u | v)
    · rfl
    · by_cases h : v.val < k - 1
      · simp [h]
      · simp only [h, ↓reduceDIte, Sum.inr.injEq]
        apply Fin.ext
        dsimp
        omega
  right_inv := by
    rintro ((v | u) | v)
    · simp [v.isLt]
    · rfl
    · have h : ¬ (v.val + (k - 1) < k - 1) := by omega
      simp [h]
  map_rel_iff' := by
    rintro (u | v) (u' | v')
    · simp [extremalBipartiteGraph_def]
    · by_cases hv' : v'.val < k - 1 <;> simp [hv', extremalBipartiteGraph_def]
    · by_cases hv : v.val < k - 1 <;> simp [hv, extremalBipartiteGraph_def]
    · by_cases hv : v.val < k - 1 <;> by_cases hv' : v'.val < k - 1 <;>
        simp [hv, hv', extremalBipartiteGraph_def]

/-- The $4 \times 4$ quotient matrix $B$ of $Q(H_r)$ with respect to the equitable partition
$V_1 = [r-1]$, $V_2 = [r, a]$, $V_3 = [(k-r)']$, $V_4 = [(k-r+1)', b']$ (`Main.tex`, Section 4,
lines 301–306). -/
def quotientMatrixHr (k a b r : ℕ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(b : ℝ), 0, ((k - r : ℕ) : ℝ), ((b - (k - r) : ℕ) : ℝ);
     0, ((k - r : ℕ) : ℝ), ((k - r : ℕ) : ℝ), 0;
     ((r - 1 : ℕ) : ℝ), ((a - (r - 1) : ℕ) : ℝ), (a : ℝ), 0;
     ((r - 1 : ℕ) : ℝ), 0, 0, ((r - 1 : ℕ) : ℝ)]

theorem quotientMatrixHr_def (k a b r : ℕ) :
    quotientMatrixHr k a b r =
      !![(b : ℝ), 0, ((k - r : ℕ) : ℝ), ((b - (k - r) : ℕ) : ℝ);
         0, ((k - r : ℕ) : ℝ), ((k - r : ℕ) : ℝ), 0;
         ((r - 1 : ℕ) : ℝ), ((a - (r - 1) : ℕ) : ℝ), (a : ℝ), 0;
         ((r - 1 : ℕ) : ℝ), 0, 0, ((r - 1 : ℕ) : ℝ)] := by
  rfl

/-- The cubic factor $f(x) = x^3 - (a+b+t)x^2 + (2mh+mb+ah+ab)x - mh(a+b)$ from `Main.tex`
line 311, where $m = k - r$, $h = r - 1$, and $t = m + h$. -/
noncomputable def cubicFactorHr (k a b r : ℕ) : ℝ[X] :=
  let m : ℝ := ((k - r : ℕ) : ℝ)
  let h : ℝ := ((r - 1 : ℕ) : ℝ)
  let t : ℝ := m + h
  X ^ 3 - C ((a : ℝ) + (b : ℝ) + t) * X ^ 2 +
    C (2 * m * h + m * (b : ℝ) + (a : ℝ) * h + (a : ℝ) * (b : ℝ)) * X -
    C (m * h * ((a : ℝ) + (b : ℝ)))

theorem cubicFactorHr_def (k a b r : ℕ) :
    cubicFactorHr k a b r =
      let m : ℝ := ((k - r : ℕ) : ℝ)
      let h : ℝ := ((r - 1 : ℕ) : ℝ)
      let t : ℝ := m + h
      X ^ 3 - C ((a : ℝ) + (b : ℝ) + t) * X ^ 2 +
        C (2 * m * h + m * (b : ℝ) + (a : ℝ) * h + (a : ℝ) * (b : ℝ)) * X -
        C (m * h * ((a : ℝ) + (b : ℝ))) := by
  rfl

/-- The characteristic polynomial $g(x) = x f(x)$ of the quotient matrix $B$ (`Main.tex`,
line 311). -/
noncomputable def charPolyHr (k a b r : ℕ) : ℝ[X] :=
  X * cubicFactorHr k a b r

theorem charPolyHr_def (k a b r : ℕ) :
    charPolyHr k a b r = X * cubicFactorHr k a b r := by
  rfl

end

end Papers.arxiv_2608_26712
