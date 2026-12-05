module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2608_24740.BipartiteRegularity
public import Papers.arxiv_2608_24740.ConspiracyRemoval
public import Papers.arxiv_2608_24740.Defs
public import Papers.arxiv_2608_24740.TriadPartitions
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse Counting Lemma for $\mathcal{C}_7^-$ (`arXiv:2608.24740v1`, Section 4)

This module formalizes the `4`-partite hypergraph regularity setup (`FourPartiteSetup`), the
tight-path extension lemma (`fourPartite_tightPath_extension`), the tight-path bridge lemma
(`fourPartite_tightPath_bridge`), the reachable-pair density bound in equitable partitions
(`card_reachable_pairs_half_part`), and the sparse counting lemma for $\mathcal{C}_7^-$ in
$K_{1,2,2}$-free `3`-uniform hypergraphs (`sparse_counting_c7Minus`) from Basu, Reiher, Rödl, and
Schacht (`arXiv:2608.24740v1`, `sparse-removal.tex`), proved under
standard Lean axioms.

## Main declarations

- **Congruence and `4`-partite setup**: `bipEdgeCount_congr`, `isBipartiteRegular_congr`,
  `triadPaths_congr`, `triadDensity_congr`, `isTriadRegular_congr`, `isTriadSelfRegular_congr`,
  `FourPartiteSetup`, `FourPartiteSetup.leftTriad`, `FourPartiteSetup.rightTriad`,
  `FourPartiteSetup.IsDisjoint`, and `FourPartiteSetup.IsRegular`.
- **Tight-path counting in `4`-partite setups**: `fourPartite_tightPath_extension` and
  `fourPartite_tightPath_bridge`.
- **Equitable-partition reachability and $\mathcal{C}_7^-$ counting**:
  `leftTriadCandidates`, `rightTriadCandidates`, `reachablePairsLeft`, `reachablePairsRight`,
  `card_reachable_pairs_half_part`, and `sparse_counting_c7Minus`.

## Source correspondence

- Section 2 (`sparse-removal.tex`, lines 639–654, Proposition 2.7 `\label{prop:counting}`):
  `sparse_counting_c7Minus`.
- Section 4 (`sparse-removal.tex`, lines 1097–1509):
  - Setup 4.1: `FourPartiteSetup`, `FourPartiteSetup.IsRegular`.
  - Lemma 4.2: `fourPartite_tightPath_extension`.
  - Lemma 4.3: `fourPartite_tightPath_bridge`.
  - Claim 4.4: `leftTriadCandidates`, `rightTriadCandidates`,
    `reachablePairsLeft`, `reachablePairsRight`, `card_reachable_pairs_half_part`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset
open TauCeti (UniformHypergraph)

/-! ### 1. Congruence Lemmas, Triad Reversal, and Four-Partite Setup -/

section SetupAndCongruence

variable {V : Type*}

/-- Bipartite edge counts coincide whenever two graphs have the same adjacencies on `A × B`. -/
theorem bipEdgeCount_congr {G₁ G₂ : SimpleGraph V} {A B : Finset V}
    (h : ∀ a ∈ A, ∀ b ∈ B, G₁.Adj a b ↔ G₂.Adj a b) :
    bipEdgeCount G₁ A B = bipEdgeCount G₂ A B := by
  classical
  rw [bipEdgeCount_def, bipEdgeCount_def]
  congr 1; ext q
  simp only [mem_filter, mem_product, and_congr_right_iff]
  exact fun hq ↦ h q.1 hq.1 q.2 hq.2

/-- Bipartite `(ε, d)`-regularity transfers across graphs agreeing on `A × B`. -/
theorem isBipartiteRegular_congr {G₁ G₂ : SimpleGraph V} {A B : Finset V} {ε d : ℝ}
    (h : ∀ a ∈ A, ∀ b ∈ B, G₁.Adj a b ↔ G₂.Adj a b) :
    IsBipartiteRegular G₁ A B ε d ↔ IsBipartiteRegular G₂ A B ε d := by
  rw [isBipartiteRegular_iff, isBipartiteRegular_iff]
  refine forall₂_congr fun A' hA' ↦ forall₂_congr fun B' hB' ↦ ?_
  rw [bipEdgeCount_congr fun a ha b hb ↦ h a (hA' ha) b (hB' hb)]

/-- Two-edge triad path sets coincide when vertex classes match and left/right graphs agree on
`X × Y` and `Y × Z`. -/
theorem triadPaths_congr {T₁ T₂ : TriadGraph V}
    (hX : T₁.X = T₂.X) (hY : T₁.Y = T₂.Y) (hZ : T₁.Z = T₂.Z)
    (hL : ∀ x ∈ T₁.X, ∀ y ∈ T₁.Y, T₁.leftGraph.Adj x y ↔ T₂.leftGraph.Adj x y)
    (hR : ∀ y ∈ T₁.Y, ∀ z ∈ T₁.Z, T₁.rightGraph.Adj y z ↔ T₂.rightGraph.Adj y z) :
    triadPaths T₁ = triadPaths T₂ := by
  ext t; simp only [mem_triadPaths_iff]
  refine ⟨fun ht ↦ ⟨hX ▸ ht.1, hY ▸ ht.2.1, hZ ▸ ht.2.2.1,
    (hL t.1 ht.1 t.2.1 ht.2.1).mp ht.2.2.2.1,
    (hR t.2.1 ht.2.1 t.2.2 ht.2.2.1).mp ht.2.2.2.2⟩, fun ht ↦ ?_⟩
  have hx : t.1 ∈ T₁.X := hX.symm ▸ ht.1
  have hy : t.2.1 ∈ T₁.Y := hY.symm ▸ ht.2.1
  have hz : t.2.2 ∈ T₁.Z := hZ.symm ▸ ht.2.2.1
  exact ⟨hx, hy, hz, (hL t.1 hx t.2.1 hy).mpr ht.2.2.2.1, (hR t.2.1 hy t.2.2 hz).mpr ht.2.2.2.2⟩

/-- Triad hypergraph density coincides when two triads agree on their vertex classes and cross
pairs. -/
theorem triadDensity_congr [DecidableEq V] (H : UniformHypergraph 3 V) {T₁ T₂ : TriadGraph V}
    (hX : T₁.X = T₂.X) (hY : T₁.Y = T₂.Y) (hZ : T₁.Z = T₂.Z)
    (hL : ∀ x ∈ T₁.X, ∀ y ∈ T₁.Y, T₁.leftGraph.Adj x y ↔ T₂.leftGraph.Adj x y)
    (hR : ∀ y ∈ T₁.Y, ∀ z ∈ T₁.Z, T₁.rightGraph.Adj y z ↔ T₂.rightGraph.Adj y z) :
    triadDensity H T₁ = triadDensity H T₂ := by
  rw [triadDensity_def, triadDensity_def, supportedEdgeCount_def, supportedEdgeCount_def,
    supportedEdges_def, supportedEdges_def, triadPaths_congr hX hY hZ hL hR]

/-- `(δ, d, p)`-triad regularity transfers across triads agreeing on their vertex classes and
cross pairs. -/
theorem isTriadRegular_congr [DecidableEq V] (H : UniformHypergraph 3 V) {δ d p : ℝ}
    {T₁ T₂ : TriadGraph V}
    (hX : T₁.X = T₂.X) (hY : T₁.Y = T₂.Y) (hZ : T₁.Z = T₂.Z)
    (hL : ∀ x ∈ T₁.X, ∀ y ∈ T₁.Y, T₁.leftGraph.Adj x y ↔ T₂.leftGraph.Adj x y)
    (hR : ∀ y ∈ T₁.Y, ∀ z ∈ T₁.Z, T₁.rightGraph.Adj y z ↔ T₂.rightGraph.Adj y z) :
    IsTriadRegular H δ d p T₁ ↔ IsTriadRegular H δ d p T₂ := by
  have hsub : ∀ Q : TriadGraph V, Q.IsSubtriad T₁ ↔ Q.IsSubtriad T₂ := fun Q ↦ by
    rw [TriadGraph.isSubtriad_iff, TriadGraph.isSubtriad_iff, ← hX, ← hY, ← hZ]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr
      (forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ imp_congr_right fun _ ↦ hL x hx y hy)
      (forall₂_congr fun y hy ↦ forall₂_congr fun z hz ↦ imp_congr_right fun _ ↦ hR y hy z hz)
  rw [isTriadRegular_iff, isTriadRegular_iff, triadPaths_congr hX hY hZ hL hR]
  exact forall_congr' fun Q ↦ imp_congr_left (hsub Q)

/-- `(δ, p)`-self-regularity transfers across triads agreeing on their vertex classes and cross
pairs. -/
theorem isTriadSelfRegular_congr [DecidableEq V] (H : UniformHypergraph 3 V) {δ p : ℝ}
    {T₁ T₂ : TriadGraph V}
    (hX : T₁.X = T₂.X) (hY : T₁.Y = T₂.Y) (hZ : T₁.Z = T₂.Z)
    (hL : ∀ x ∈ T₁.X, ∀ y ∈ T₁.Y, T₁.leftGraph.Adj x y ↔ T₂.leftGraph.Adj x y)
    (hR : ∀ y ∈ T₁.Y, ∀ z ∈ T₁.Z, T₁.rightGraph.Adj y z ↔ T₂.rightGraph.Adj y z) :
    IsTriadSelfRegular H δ p T₁ ↔ IsTriadSelfRegular H δ p T₂ := by
  rw [isTriadSelfRegular_iff, isTriadSelfRegular_iff, triadDensity_congr H hX hY hZ hL hR]
  exact isTriadRegular_congr H hX hY hZ hL hR

private def triadReverse (T : TriadGraph V) : TriadGraph V :=
  ⟨T.Z, T.Y, T.X, T.rightGraph, T.leftGraph⟩

private lemma card_triadPaths_triadReverse (T : TriadGraph V) :
    #(triadPaths (triadReverse T)) = #(triadPaths T) := by
  classical
  refine card_bij (fun t _ ↦ (t.2.2, t.2.1, t.1))
    (fun t ht ↦ by
      rw [mem_triadPaths_iff] at ht ⊢
      exact ⟨ht.2.2.1, ht.2.1, ht.1, ht.2.2.2.2.symm, ht.2.2.2.1.symm⟩)
    (fun ⟨z₁, y₁, x₁⟩ _ ⟨z₂, y₂, x₂⟩ _ hEq ↦ by
      simp only [Prod.mk.injEq] at hEq; rw [hEq.1, hEq.2.1, hEq.2.2])
    (fun ⟨x, y, z⟩ ht ↦ ⟨(z, y, x), by
      rw [mk_mem_triadPaths_iff] at ht ⊢
      exact ⟨ht.2.2.1, ht.2.1, ht.1, ht.2.2.2.2.symm, ht.2.2.2.1.symm⟩, rfl⟩)

private lemma supportedEdges_triadReverse [DecidableEq V] (H : UniformHypergraph 3 V)
    (T : TriadGraph V) : supportedEdges H (triadReverse T) = supportedEdges H T := by
  ext e; simp only [mem_supportedEdges_iff]
  have hrev : ∀ a b c : V, ({c, b, a} : Finset V) = {a, b, c} := fun a b c ↦ by
    ext u; simp only [mem_insert, mem_singleton]; tauto
  refine and_congr_right fun _ ↦ ⟨fun ⟨z, y, x, ht, he⟩ ↦ ?_, fun ⟨x, y, z, ht, he⟩ ↦ ?_⟩
  · rw [mk_mem_triadPaths_iff] at ht
    exact ⟨x, y, z, mk_mem_triadPaths_iff.mpr
      ⟨ht.2.2.1, ht.2.1, ht.1, ht.2.2.2.2.symm, ht.2.2.2.1.symm⟩, (hrev x y z).symm.trans he⟩
  · rw [mk_mem_triadPaths_iff] at ht
    exact ⟨z, y, x, mk_mem_triadPaths_iff.mpr
      ⟨ht.2.2.1, ht.2.1, ht.1, ht.2.2.2.2.symm, ht.2.2.2.1.symm⟩, (hrev x y z).trans he⟩

private lemma triadDensity_triadReverse [DecidableEq V] (H : UniformHypergraph 3 V)
    (T : TriadGraph V) : triadDensity H (triadReverse T) = triadDensity H T := by
  rw [triadDensity_def, triadDensity_def, supportedEdgeCount_def, supportedEdgeCount_def,
    supportedEdges_triadReverse, card_triadPaths_triadReverse]

private lemma isTriadSelfRegular_triadReverse [DecidableEq V] (H : UniformHypergraph 3 V)
    {δ p : ℝ} {T : TriadGraph V} (h : IsTriadSelfRegular H δ p T) :
    IsTriadSelfRegular H δ p (triadReverse T) := by
  rw [isTriadSelfRegular_iff, isTriadRegular_iff] at h ⊢
  rw [triadDensity_triadReverse, card_triadPaths_triadReverse]
  intro Q hQ hpaths
  rw [TriadGraph.isSubtriad_iff] at hQ
  have hQ' : (triadReverse Q).IsSubtriad T := TriadGraph.isSubtriad_iff.mpr
    ⟨hQ.2.2.1, hQ.2.1, hQ.1,
      fun x hx y hy hadj ↦ (hQ.2.2.2.2 y hy x hx hadj.symm).symm,
      fun y hy z hz hadj ↦ (hQ.2.2.2.1 z hz y hy hadj.symm).symm⟩
  rw [← triadDensity_triadReverse H Q]
  exact h (triadReverse Q) hQ' (by rwa [card_triadPaths_triadReverse])

/-- Four-partite graph setup `(W, X, Y, Z, P)` for counting tight paths in a `3`-uniform
hypergraph. -/
structure FourPartiteSetup (V : Type*) where
  /-- First vertex class `W`. -/
  W : Finset V
  /-- Second vertex class `X`. -/
  X : Finset V
  /-- Third vertex class `Y`. -/
  Y : Finset V
  /-- Fourth vertex class `Z`. -/
  Z : Finset V
  /-- Underlying `4`-partite graph `P` with edges between `(W, X)`, `(X, Y)`, and `(Y, Z)`. -/
  P : SimpleGraph V

/-- Left cherry-partite triad `P[W, X, Y]` of a `FourPartiteSetup`. -/
def FourPartiteSetup.leftTriad (S : FourPartiteSetup V) : TriadGraph V :=
  ⟨S.W, S.X, S.Y, S.P, S.P⟩

/-- Definitional unfolding of `FourPartiteSetup.leftTriad`. -/
theorem FourPartiteSetup.leftTriad_def (S : FourPartiteSetup V) :
    S.leftTriad = ⟨S.W, S.X, S.Y, S.P, S.P⟩ := by rfl

/-- Left vertex class of `S.leftTriad`. -/
@[simp] theorem FourPartiteSetup.leftTriad_X (S : FourPartiteSetup V) : S.leftTriad.X = S.W := by
  rfl

/-- Middle vertex class of `S.leftTriad`. -/
@[simp] theorem FourPartiteSetup.leftTriad_Y (S : FourPartiteSetup V) : S.leftTriad.Y = S.X := by
  rfl

/-- Right vertex class of `S.leftTriad`. -/
@[simp] theorem FourPartiteSetup.leftTriad_Z (S : FourPartiteSetup V) : S.leftTriad.Z = S.Y := by
  rfl

/-- Left bipartite graph of `S.leftTriad`. -/
@[simp] theorem FourPartiteSetup.leftTriad_leftGraph (S : FourPartiteSetup V) :
    S.leftTriad.leftGraph = S.P := by rfl

/-- Right bipartite graph of `S.leftTriad`. -/
@[simp] theorem FourPartiteSetup.leftTriad_rightGraph (S : FourPartiteSetup V) :
    S.leftTriad.rightGraph = S.P := by rfl

/-- Right cherry-partite triad `P[X, Y, Z]` of a `FourPartiteSetup`. -/
def FourPartiteSetup.rightTriad (S : FourPartiteSetup V) : TriadGraph V :=
  ⟨S.X, S.Y, S.Z, S.P, S.P⟩

/-- Definitional unfolding of `FourPartiteSetup.rightTriad`. -/
theorem FourPartiteSetup.rightTriad_def (S : FourPartiteSetup V) :
    S.rightTriad = ⟨S.X, S.Y, S.Z, S.P, S.P⟩ := by rfl

/-- Left vertex class of `S.rightTriad`. -/
@[simp] theorem FourPartiteSetup.rightTriad_X (S : FourPartiteSetup V) : S.rightTriad.X = S.X := by
  rfl

/-- Middle vertex class of `S.rightTriad`. -/
@[simp] theorem FourPartiteSetup.rightTriad_Y (S : FourPartiteSetup V) : S.rightTriad.Y = S.Y := by
  rfl

/-- Right vertex class of `S.rightTriad`. -/
@[simp] theorem FourPartiteSetup.rightTriad_Z (S : FourPartiteSetup V) : S.rightTriad.Z = S.Z := by
  rfl

/-- Left bipartite graph of `S.rightTriad`. -/
@[simp] theorem FourPartiteSetup.rightTriad_leftGraph (S : FourPartiteSetup V) :
    S.rightTriad.leftGraph = S.P := by rfl

/-- Right bipartite graph of `S.rightTriad`. -/
@[simp] theorem FourPartiteSetup.rightTriad_rightGraph (S : FourPartiteSetup V) :
    S.rightTriad.rightGraph = S.P := by rfl

/-- Pairwise disjointness of the four vertex classes `(W, X, Y, Z)` of a `FourPartiteSetup`. -/
def FourPartiteSetup.IsDisjoint (S : FourPartiteSetup V) : Prop :=
  Disjoint S.W S.X ∧ Disjoint S.W S.Y ∧ Disjoint S.W S.Z ∧
    Disjoint S.X S.Y ∧ Disjoint S.X S.Z ∧ Disjoint S.Y S.Z

/-- Definitional unfolding of `FourPartiteSetup.IsDisjoint`. -/
theorem FourPartiteSetup.isDisjoint_def (S : FourPartiteSetup V) :
    S.IsDisjoint = (Disjoint S.W S.X ∧ Disjoint S.W S.Y ∧ Disjoint S.W S.Z ∧
      Disjoint S.X S.Y ∧ Disjoint S.X S.Z ∧ Disjoint S.Y S.Z) := by rfl

/-- Characterization of `FourPartiteSetup.IsDisjoint`. -/
@[simp] theorem FourPartiteSetup.isDisjoint_iff {S : FourPartiteSetup V} :
    S.IsDisjoint ↔ Disjoint S.W S.X ∧ Disjoint S.W S.Y ∧ Disjoint S.W S.Z ∧
      Disjoint S.X S.Y ∧ Disjoint S.X S.Z ∧ Disjoint S.Y S.Z := by rfl

/-- Full regularity hypotheses on a `FourPartiteSetup` with respect to a `3`-uniform hypergraph `H`
and parameters `ℓ, ε, δ, d, p`: pairwise disjoint classes `(W, X, Y, Z)`, `P` supported on
`(W, X) ∪ (X, Y) ∪ (Y, Z)` and `(ε, 1 / ℓ)`-regular on each consecutive pair, and `H` both
`(δ, p)`-regular and of triad density at least `d * p` on `leftTriad` and `rightTriad`. -/
def FourPartiteSetup.IsRegular [DecidableEq V] (S : FourPartiteSetup V)
    (H : UniformHypergraph 3 V) (ℓ : ℕ) (ε δ d p : ℝ) : Prop :=
  S.IsDisjoint ∧
    (∀ u v : V, S.P.Adj u v → (u ∈ S.W ∧ v ∈ S.X) ∨ (u ∈ S.X ∧ v ∈ S.W) ∨
      (u ∈ S.X ∧ v ∈ S.Y) ∨ (u ∈ S.Y ∧ v ∈ S.X) ∨ (u ∈ S.Y ∧ v ∈ S.Z) ∨ (u ∈ S.Z ∧ v ∈ S.Y)) ∧
    1 ≤ ℓ ∧ 0 < ε ∧ 0 < δ ∧ 0 < d ∧ 0 < p ∧
    IsBipartiteRegular S.P S.W S.X ε (1 / (ℓ : ℝ)) ∧
    IsBipartiteRegular S.P S.X S.Y ε (1 / (ℓ : ℝ)) ∧
    IsBipartiteRegular S.P S.Y S.Z ε (1 / (ℓ : ℝ)) ∧
    IsTriadSelfRegular H δ p S.leftTriad ∧ IsTriadSelfRegular H δ p S.rightTriad ∧
    d * p ≤ triadDensity H S.leftTriad ∧ d * p ≤ triadDensity H S.rightTriad

/-- Definitional unfolding of `FourPartiteSetup.IsRegular`. -/
theorem FourPartiteSetup.isRegular_def [DecidableEq V] (S : FourPartiteSetup V)
    (H : UniformHypergraph 3 V) (ℓ : ℕ) (ε δ d p : ℝ) :
    S.IsRegular H ℓ ε δ d p = (S.IsDisjoint ∧
      (∀ u v : V, S.P.Adj u v → (u ∈ S.W ∧ v ∈ S.X) ∨ (u ∈ S.X ∧ v ∈ S.W) ∨
        (u ∈ S.X ∧ v ∈ S.Y) ∨ (u ∈ S.Y ∧ v ∈ S.X) ∨ (u ∈ S.Y ∧ v ∈ S.Z) ∨ (u ∈ S.Z ∧ v ∈ S.Y)) ∧
      1 ≤ ℓ ∧ 0 < ε ∧ 0 < δ ∧ 0 < d ∧ 0 < p ∧
      IsBipartiteRegular S.P S.W S.X ε (1 / (ℓ : ℝ)) ∧
      IsBipartiteRegular S.P S.X S.Y ε (1 / (ℓ : ℝ)) ∧
      IsBipartiteRegular S.P S.Y S.Z ε (1 / (ℓ : ℝ)) ∧
      IsTriadSelfRegular H δ p S.leftTriad ∧ IsTriadSelfRegular H δ p S.rightTriad ∧
      d * p ≤ triadDensity H S.leftTriad ∧ d * p ≤ triadDensity H S.rightTriad) := by rfl

/-- Characterization of `FourPartiteSetup.IsRegular`. -/
@[simp] theorem FourPartiteSetup.isRegular_iff [DecidableEq V] {S : FourPartiteSetup V}
    {H : UniformHypergraph 3 V} {ℓ : ℕ} {ε δ d p : ℝ} :
    S.IsRegular H ℓ ε δ d p ↔ S.IsDisjoint ∧
      (∀ u v : V, S.P.Adj u v → (u ∈ S.W ∧ v ∈ S.X) ∨ (u ∈ S.X ∧ v ∈ S.W) ∨
        (u ∈ S.X ∧ v ∈ S.Y) ∨ (u ∈ S.Y ∧ v ∈ S.X) ∨ (u ∈ S.Y ∧ v ∈ S.Z) ∨ (u ∈ S.Z ∧ v ∈ S.Y)) ∧
      1 ≤ ℓ ∧ 0 < ε ∧ 0 < δ ∧ 0 < d ∧ 0 < p ∧
      IsBipartiteRegular S.P S.W S.X ε (1 / (ℓ : ℝ)) ∧
      IsBipartiteRegular S.P S.X S.Y ε (1 / (ℓ : ℝ)) ∧
      IsBipartiteRegular S.P S.Y S.Z ε (1 / (ℓ : ℝ)) ∧
      IsTriadSelfRegular H δ p S.leftTriad ∧ IsTriadSelfRegular H δ p S.rightTriad ∧
      d * p ≤ triadDensity H S.leftTriad ∧ d * p ≤ triadDensity H S.rightTriad := by rfl

private def FourPartiteSetup.reverse (S : FourPartiteSetup V) : FourPartiteSetup V :=
  ⟨S.Z, S.Y, S.X, S.W, S.P⟩

private lemma FourPartiteSetup.IsRegular.reverse [DecidableEq V] {S : FourPartiteSetup V}
    {H : UniformHypergraph 3 V} {ℓ : ℕ} {ε δ d p : ℝ}
    (hS : S.IsRegular H ℓ ε δ d p) : S.reverse.IsRegular H ℓ ε δ d p := by
  rcases isRegular_iff.mp hS with
    ⟨hdisj, hedges, hℓ, hε, hδ, hd, hp, hWX, hXY, hYZ, hregL, hregR, hdenL, hdenR⟩
  rcases isDisjoint_iff.mp hdisj with ⟨hWX_d, hWY_d, hWZ_d, hXY_d, hXZ_d, hYZ_d⟩
  have hL_eq : S.reverse.leftTriad = triadReverse S.rightTriad := rfl
  have hR_eq : S.reverse.rightTriad = triadReverse S.leftTriad := rfl
  refine isRegular_iff.mpr ⟨isDisjoint_iff.mpr
    ⟨hYZ_d.symm, hXZ_d.symm, hWZ_d.symm, hXY_d.symm, hWY_d.symm, hWX_d.symm⟩,
    fun u v huv ↦ by have h := hedges u v huv; dsimp only [FourPartiteSetup.reverse]; tauto,
    hℓ, hε, hδ, hd, hp, hYZ.symm, hXY.symm, hWX.symm,
    hL_eq ▸ isTriadSelfRegular_triadReverse H hregR,
    hR_eq ▸ isTriadSelfRegular_triadReverse H hregL,
    by rw [hL_eq, triadDensity_triadReverse]; exact hdenR,
    by rw [hR_eq, triadDensity_triadReverse]; exact hdenL⟩

private lemma triadPaths_nonempty_of_density_pos [DecidableEq V] {H : UniformHypergraph 3 V}
    {T : TriadGraph V} (h : 0 < triadDensity H T) : (triadPaths T).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  exact lt_irrefl 0 (triadDensity_of_triadPaths_empty H hemp ▸ h)

private lemma FourPartiteSetup.IsRegular.cards_pos [DecidableEq V] {S : FourPartiteSetup V}
    {H : UniformHypergraph 3 V} {ℓ : ℕ} {ε δ d p : ℝ} (hS : S.IsRegular H ℓ ε δ d p) :
    0 < (#S.W : ℝ) ∧ 0 < (#S.X : ℝ) ∧ 0 < (#S.Y : ℝ) ∧ 0 < (#S.Z : ℝ) := by
  rcases isRegular_iff.mp hS with ⟨_, _, _, _, _, hd, hp, _, _, _, _, _, hdenL, hdenR⟩
  rcases triadPaths_nonempty_of_density_pos (lt_of_lt_of_le (mul_pos hd hp) hdenL) with ⟨tL, htL⟩
  rcases triadPaths_nonempty_of_density_pos (lt_of_lt_of_le (mul_pos hd hp) hdenR) with ⟨tR, htR⟩
  rw [mem_triadPaths_iff] at htL htR
  exact ⟨Nat.cast_pos.mpr (card_pos.mpr ⟨tL.1, htL.1⟩),
    Nat.cast_pos.mpr (card_pos.mpr ⟨tL.2.1, htL.2.1⟩),
    Nat.cast_pos.mpr (card_pos.mpr ⟨tL.2.2, htL.2.2.1⟩),
    Nat.cast_pos.mpr (card_pos.mpr ⟨tR.2.2, htR.2.2.1⟩)⟩

private def bipGraphOfPairs (E : Finset (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma bipGraphOfPairs_adj_iff {A B : Finset V} (hdisj : Disjoint A B)
    {E : Finset (V × V)} (hE : E ⊆ A ×ˢ B) {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    (bipGraphOfPairs E).Adj a b ↔ (a, b) ∈ E := by
  have hab : a ≠ b := fun hEq ↦ Finset.disjoint_left.mp hdisj ha (hEq ▸ hb)
  have hnot_swap : (b, a) ∉ E := fun hmem ↦
    Finset.disjoint_left.mp hdisj (mem_product.mp (hE hmem)).1 hb
  dsimp only [bipGraphOfPairs]
  exact ⟨fun h ↦ h.2.resolve_right hnot_swap, fun h ↦ ⟨hab, Or.inl h⟩⟩

private lemma bipEdgeCount_bipGraphOfPairs {A B : Finset V} (hdisj : Disjoint A B)
    {E : Finset (V × V)} (hE : E ⊆ A ×ˢ B) : bipEdgeCount (bipGraphOfPairs E) A B = #E := by
  classical
  rw [bipEdgeCount_def]
  congr 1; ext q
  simp only [mem_filter, mem_product]
  exact ⟨fun ⟨hq, hadj⟩ ↦ (bipGraphOfPairs_adj_iff hdisj hE hq.1 hq.2).mp hadj,
    fun hqE ↦ ⟨mem_product.mp (hE hqE), (bipGraphOfPairs_adj_iff hdisj hE
      (mem_product.mp (hE hqE)).1 (mem_product.mp (hE hqE)).2).mpr hqE⟩⟩

private lemma bipGraphOfPairs_le_of_subset {G : SimpleGraph V}
    {E : Finset (V × V)} (h : ∀ q ∈ E, G.Adj q.1 q.2) : bipGraphOfPairs E ≤ G := by
  rintro u v ⟨_, huv | hvu⟩
  · exact h (u, v) huv
  · exact (h (v, u) hvu).symm

private lemma sum_card_image_le_of_disjoint {α β γ : Type*}
    {S : Finset α} {F : α → Finset β} {T : Finset γ} (emb : α → β → γ)
    (hmem : ∀ a ∈ S, ∀ b ∈ F a, emb a b ∈ T)
    (hinj : ∀ a ∈ S, Function.Injective (emb a))
    (hdisj : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≠ a₂ → ∀ b₁ b₂, emb a₁ b₁ = emb a₂ b₂ → False) :
    ∑ a ∈ S, #(F a) ≤ #T := by
  classical
  have hsub : (S.biUnion fun a ↦ (F a).image (emb a)) ⊆ T := fun c hc ↦ by
    rcases mem_biUnion.mp hc with ⟨a, ha, hc'⟩
    rcases mem_image.mp hc' with ⟨b, hb, rfl⟩
    exact hmem a ha b hb
  refine le_trans ?_ (card_le_card hsub)
  rw [card_biUnion]
  · exact le_of_eq (sum_congr rfl fun a ha ↦ (card_image_of_injective _ (hinj a ha)).symm)
  · exact fun a₁ ha₁ a₂ ha₂ hne ↦ Finset.disjoint_left.mpr fun _ hc₁ hc₂ ↦ by
      rcases mem_image.mp hc₁ with ⟨b₁, _, rfl⟩
      rcases mem_image.mp hc₂ with ⟨b₂, _, hEq⟩
      exact hdisj a₁ ha₁ a₂ ha₂ hne b₁ b₂ hEq.symm

private lemma triad_counts_bipGraphOfPairs_left [DecidableEq V] (H : UniformHypergraph 3 V)
    {X Y Z : Finset V} (hXY : Disjoint X Y) (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z)
    {R : Finset (V × V)} (hR : R ⊆ X ×ˢ Y) (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(triadPaths ⟨X, Y, Z, bipGraphOfPairs R, G⟩) = ∑ q ∈ R, bipEdgeCount G {q.2} Z ∧
      supportedEdgeCount H ⟨X, Y, Z, bipGraphOfPairs R, G⟩ =
        ∑ q ∈ R, #(Z.filter fun z ↦ G.Adj q.2 z ∧ ({q.1, q.2, z} : Finset V) ∈ H.edges) := by
  classical
  let T : TriadGraph V := ⟨X, Y, Z, bipGraphOfPairs R, G⟩
  have hdisj : T.IsDisjoint := TriadGraph.isDisjoint_iff.mpr ⟨hXY, hXZ, hYZ⟩
  have h1 : triadPaths T =
      R.biUnion fun q ↦ (Z.filter (G.Adj q.2)).image fun z ↦ (q.1, q.2, z) := by
    ext ⟨x, y, z⟩
    simp only [mk_mem_triadPaths_iff, mem_biUnion, mem_image, mem_filter, Prod.mk.injEq, T]
    constructor
    · rintro ⟨hx, hy, hz, hxy, hyz⟩
      exact ⟨(x, y), (bipGraphOfPairs_adj_iff hXY hR hx hy).mp hxy, z, ⟨hz, hyz⟩, rfl, rfl, rfl⟩
    · rintro ⟨⟨x', y'⟩, hxyR, z', ⟨hz, hyz⟩, hx_eq, hy_eq, hz_eq⟩
      subst hx_eq hy_eq hz_eq
      rcases mem_product.mp (hR hxyR) with ⟨hx, hy⟩
      exact ⟨hx, hy, hz, (bipGraphOfPairs_adj_iff hXY hR hx hy).mpr hxyR, hyz⟩
  have hp_disj : ∀ F : V × V → Finset V, (R : Set (V × V)).PairwiseDisjoint
      (fun q ↦ (F q).image fun z ↦ (q.1, q.2, z)) :=
    fun _ q₁ _ q₂ _ hne ↦ Finset.disjoint_left.mpr fun _ ht₁ ht₂ ↦ by
      rcases mem_image.mp ht₁ with ⟨_, _, rfl⟩
      rcases mem_image.mp ht₂ with ⟨_, _, hEq⟩
      simp only [Prod.mk.injEq] at hEq
      exact hne (Prod.ext hEq.1 hEq.2.1).symm
  have h_inj : ∀ q : V × V, Function.Injective (fun z : V ↦ (q.1, q.2, z)) :=
    fun _ _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2
  refine ⟨?_, ?_⟩
  · change #(triadPaths T) = _
    rw [h1, card_biUnion (hp_disj _)]
    exact sum_congr rfl fun q _ ↦ by
      rw [card_image_of_injective _ (h_inj q), bipEdgeCount_singleton_left]
  · rw [supportedEdgeCount_eq_card_filter_triadPaths H hdisj]
    have h2 : (triadPaths T).filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.edges) =
        R.biUnion fun q ↦
          (Z.filter fun z ↦ G.Adj q.2 z ∧ ({q.1, q.2, z} : Finset V) ∈ H.edges).image
            fun z ↦ (q.1, q.2, z) := by
      ext ⟨x, y, z⟩; rw [mem_filter, h1]
      simp only [mem_biUnion, mem_image, mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨x', y'⟩, hq, z', ⟨hz, hyz⟩, hx_eq, hy_eq, hz_eq⟩, he⟩
        subst hx_eq hy_eq hz_eq
        exact ⟨(x', y'), hq, z', ⟨hz, hyz, he⟩, rfl, rfl, rfl⟩
      · rintro ⟨⟨x', y'⟩, hq, z', ⟨hz, hyz, he⟩, hx_eq, hy_eq, hz_eq⟩
        subst hx_eq hy_eq hz_eq
        exact ⟨⟨(x', y'), hq, z', ⟨hz, hyz⟩, rfl, rfl, rfl⟩, he⟩
    change #((triadPaths T).filter _) = _
    rw [h2, card_biUnion (hp_disj _)]
    exact sum_congr rfl fun q _ ↦ card_image_of_injective _ (h_inj q)

private lemma card_triadPaths_lt_mul_delta_of_density_lt [DecidableEq V]
    {H : UniformHypergraph 3 V} {T Q : TriadGraph V} {δ p : ℝ}
    (hreg : IsTriadSelfRegular H δ p T) (hsub : Q.IsSubtriad T)
    (hdens : triadDensity H Q < triadDensity H T - δ * p) :
    (#(triadPaths Q) : ℝ) < δ * (#(triadPaths T) : ℝ) := by
  by_contra! hge
  linarith [(abs_le.mp ((isTriadRegular_iff.mp (isTriadSelfRegular_iff.mp hreg)) Q hsub hge)).1]

private lemma card_bad_pairs_le_of_triadSelfRegular [DecidableEq V]
    {H : UniformHypergraph 3 V} {T : TriadGraph V} {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : Finset (V × V)} {δ d p c α : ℝ}
    (hXY : Disjoint T.X T.Y) (hXZ : Disjoint T.X T.Z) (hYZ : Disjoint T.Y T.Z)
    (hR : R ⊆ T.X ×ˢ T.Y)
    (hL_sub : ∀ q ∈ R, T.leftGraph.Adj q.1 q.2)
    (hR_sub : ∀ y ∈ T.Y, ∀ z ∈ T.Z, G.Adj y z → T.rightGraph.Adj y z)
    (hc0 : 0 < c) (hα0 : 0 ≤ α) (hd0 : 0 < d) (hp0 : 0 < p) (hδ0 : 0 < δ)
    (hreg : IsTriadSelfRegular H δ p T)
    (hgap : α * d * p ≤ triadDensity H T - δ * p)
    (hdeg : ∀ q ∈ R, c ≤ (bipEdgeCount G {q.2} T.Z : ℝ))
    (hbad : ∀ q ∈ R,
      (#(T.Z.filter fun z ↦ G.Adj q.2 z ∧ ({q.1, q.2, z} : Finset V) ∈ H.edges) : ℝ) <
        α * d * p * c) :
    (#R : ℝ) * c ≤ δ * (#(triadPaths T) : ℝ) := by
  classical
  by_cases hemp : R = ∅
  · rw [hemp, card_empty, Nat.cast_zero, zero_mul]; positivity
  · have hne : R.Nonempty := nonempty_iff_ne_empty.mpr hemp
    let Q : TriadGraph V := ⟨T.X, T.Y, T.Z, bipGraphOfPairs R, G⟩
    have hsub : Q.IsSubtriad T := TriadGraph.isSubtriad_iff.mpr
      ⟨rfl, rfl, rfl,
        fun x hx y hy hadj ↦ hL_sub (x, y) ((bipGraphOfPairs_adj_iff hXY hR hx hy).mp hadj),
        hR_sub⟩
    obtain ⟨hQp_eq, hQs_eq⟩ := triad_counts_bipGraphOfPairs_left H hXY hXZ hYZ hR G
    have hQp_ge : (#R : ℝ) * c ≤ (#(triadPaths Q) : ℝ) := by
      change _ ≤ (#(triadPaths ⟨T.X, T.Y, T.Z, bipGraphOfPairs R, G⟩) : ℝ)
      rw [hQp_eq, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hdeg
    have hR_pos : 0 < (#R : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
    have hQp_pos : 0 < (#(triadPaths Q) : ℝ) := lt_of_lt_of_le (mul_pos hR_pos hc0) hQp_ge
    have hQs_lt : (supportedEdgeCount H Q : ℝ) < α * d * p * (#(triadPaths Q) : ℝ) := by
      change (supportedEdgeCount H ⟨T.X, T.Y, T.Z, bipGraphOfPairs R, G⟩ : ℝ) <
        _ * (#(triadPaths ⟨T.X, T.Y, T.Z, bipGraphOfPairs R, G⟩) : ℝ)
      rw [hQs_eq, hQp_eq, Nat.cast_sum, Nat.cast_sum, mul_sum]
      refine sum_lt_sum_of_nonempty hne fun q hq ↦ ?_
      exact (hbad q hq).trans_le (mul_le_mul_of_nonneg_left (hdeg q hq) (by positivity))
    have hdens_lt : triadDensity H Q < triadDensity H T - δ * p := by
      rw [triadDensity_def, div_lt_iff₀ hQp_pos]
      exact hQs_lt.trans_le (mul_le_mul_of_nonneg_right hgap hQp_pos.le)
    exact hQp_ge.trans (card_triadPaths_lt_mul_delta_of_density_lt hreg hsub hdens_lt).le

private lemma card_low_deg_le_of_regular {G : SimpleGraph V} {A B B' : Finset V}
    {ε β γ : ℝ} {ℓ : ℕ} (hB0 : 0 < (#B : ℝ)) (hℓ0 : 0 < (ℓ : ℝ)) (hB' : B' ⊆ B)
    (hB'_card : β * (#B : ℝ) ≤ (#B' : ℝ))
    (hreg : IsBipartiteRegular G A B ε (1 / (ℓ : ℝ))) :
    (β - γ) * (#(A.filter (fun a ↦ @decide ((bipEdgeCount G {a} B' : ℝ) ≤ γ * (#B : ℝ) / (ℓ : ℝ))
        (Classical.propDecidable _))) : ℝ) ≤
      ε * (ℓ : ℝ) * (#A : ℝ) := by
  classical
  obtain ⟨A_low, hA_def⟩ : ∃ s, s = A.filter fun a ↦
      (bipEdgeCount G {a} B' : ℝ) ≤ γ * (#B : ℝ) / (ℓ : ℝ) := ⟨_, rfl⟩
  have hA_eq : A.filter (fun a ↦ @decide ((bipEdgeCount G {a} B' : ℝ) ≤ γ * (#B : ℝ) / (ℓ : ℝ))
      (Classical.propDecidable _)) = A_low := by
    rw [hA_def]; ext a; simp only [mem_filter, decide_eq_true_eq]
  rw [hA_eq]
  have hsubA : A_low ⊆ A := hA_def ▸ filter_subset _ A
  have hup : (bipEdgeCount G A_low B' : ℝ) ≤ (#A_low : ℝ) * (γ * (#B : ℝ) / (ℓ : ℝ)) := by
    rw [bipEdgeCount_sum_left, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha ↦ ?_
    rw [hA_def, mem_filter] at ha; exact ha.2
  have hlow := (abs_le.mp ((isBipartiteRegular_iff.mp hreg) A_low hsubA B' hB')).1
  have hB'_prod :
      β * (#A_low : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) ≤ 1 / (ℓ : ℝ) * (#A_low : ℝ) * (#B' : ℝ) := by
    have := mul_le_mul_of_nonneg_left hB'_card (show 0 ≤ (#A_low : ℝ) / (ℓ : ℝ) by positivity)
    linarith [show (#A_low : ℝ) / (ℓ : ℝ) * (β * (#B : ℝ)) =
        β * (#A_low : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) by ring,
      show (#A_low : ℝ) / (ℓ : ℝ) * (#B' : ℝ) = 1 / (ℓ : ℝ) * (#A_low : ℝ) * (#B' : ℝ) by ring]
  refine le_of_mul_le_mul_right ?_ (div_pos hB0 hℓ0)
  have hε_eq : ε * (ℓ : ℝ) * (#A : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) = ε * (#A : ℝ) * (#B : ℝ) := by
    have : (ℓ : ℝ) ≠ 0 := hℓ0.ne'; field_simp
  linarith [show (#A_low : ℝ) * (γ * (#B : ℝ) / (ℓ : ℝ)) =
      γ * (#A_low : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) by ring,
    show (β - γ) * (#A_low : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) =
      β * (#A_low : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) - γ * (#A_low : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) by ring]

private lemma card_high_deg_ge_of_subgraph {G G' : SimpleGraph V} {A B : Finset V}
    {ε α γ : ℝ} {ℓ : ℕ} (hB0 : 0 < (#B : ℝ)) (hℓ0 : 0 < (ℓ : ℝ))
    (hle : G' ≤ G) (hreg : IsBipartiteRegular G A B ε (1 / (ℓ : ℝ)))
    (hedges : α * (#A : ℝ) * (#B : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount G' A B : ℝ)) :
    (α - γ - ε * (ℓ : ℝ)) * (#A : ℝ) ≤
      (1 - γ) * (#(A.filter (fun a ↦ @decide (γ * (#B : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount G' {a} B : ℝ))
        (Classical.propDecidable _))) : ℝ) := by
  classical
  obtain ⟨A', hA'_def⟩ : ∃ s, s = A.filter fun a ↦
      γ * (#B : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount G' {a} B : ℝ) := ⟨_, rfl⟩
  have hA'_eq : A.filter (fun a ↦ @decide (γ * (#B : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount G' {a} B : ℝ))
      (Classical.propDecidable _)) = A' := by
    rw [hA'_def]; ext a; simp only [mem_filter, decide_eq_true_eq]
  rw [hA'_eq]
  have hsubA : A' ⊆ A := hA'_def ▸ filter_subset _ A
  obtain ⟨Ab, hAb_def⟩ : ∃ s, s = A \ A' := ⟨_, rfl⟩
  have hdisjA : Disjoint A' Ab := hAb_def ▸ disjoint_sdiff_self_right
  have hu : A' ∪ Ab = A := hAb_def ▸ union_sdiff_of_subset hsubA
  have hpart : (#A' : ℝ) + (#Ab : ℝ) = (#A : ℝ) := by
    have h := card_union_of_disjoint hdisjA
    rw [hu] at h; exact_mod_cast h.symm
  have hsplit : (bipEdgeCount G' A B : ℝ) =
      (bipEdgeCount G' A' B : ℝ) + (bipEdgeCount G' Ab B : ℝ) := by
    have h := bipEdgeCount_union_left G' hdisjA B
    rw [hu] at h; exact_mod_cast h
  have hAb_up : (bipEdgeCount G' Ab B : ℝ) ≤ (#Ab : ℝ) * (γ * (#B : ℝ) / (ℓ : ℝ)) := by
    rw [bipEdgeCount_sum_left, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha ↦ ?_
    rw [hAb_def, mem_sdiff, hA'_def, mem_filter] at ha
    linarith [show ¬ (γ * (#B : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount G' {a} B : ℝ)) from
      fun h ↦ ha.2 ⟨ha.1, h⟩]
  have hA'_le : (bipEdgeCount G' A' B : ℝ) ≤ (bipEdgeCount G A' B : ℝ) :=
    Nat.cast_le.mpr (bipEdgeCount_mono_graph hle A' B)
  have hA'_up := (abs_le.mp ((isBipartiteRegular_iff.mp hreg) A' hsubA B Subset.rfl)).2
  refine le_of_mul_le_mul_right ?_ (div_pos hB0 hℓ0)
  have hε_eq : ε * (ℓ : ℝ) * (#A : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) = ε * (#A : ℝ) * (#B : ℝ) := by
    have : (ℓ : ℝ) ≠ 0 := hℓ0.ne'; field_simp
  have hAb_eq : (#Ab : ℝ) * (γ * (#B : ℝ) / (ℓ : ℝ)) =
      γ * ((#A : ℝ) - (#A' : ℝ)) * ((#B : ℝ) / (ℓ : ℝ)) := by
    rw [show (#Ab : ℝ) = (#A : ℝ) - (#A' : ℝ) by linarith]; ring
  linarith [show α * (#A : ℝ) * (#B : ℝ) / (ℓ : ℝ) = α * (#A : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) by ring,
    show 1 / (ℓ : ℝ) * (#A' : ℝ) * (#B : ℝ) = (#A' : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) by ring,
    show (α - γ - ε * (ℓ : ℝ)) * (#A : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) =
      α * (#A : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) - γ * (#A : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) -
        ε * (ℓ : ℝ) * (#A : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) by ring,
    show (1 - γ) * (#A' : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) =
      (#A' : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) - γ * (#A' : ℝ) * ((#B : ℝ) / (ℓ : ℝ)) by ring]

private lemma eps_mul_ell_le {ε c : ℝ} {ℓ : ℕ} (hε0 : 0 ≤ ε) (hℓ1 : 1 ≤ ℓ)
    (hε : ε ≤ c / (2 ^ 8 * (ℓ : ℝ) ^ 2)) : ε * (ℓ : ℝ) ≤ c / 256 := by
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ_one : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
  have h1 : ε * (2 ^ 8 * (ℓ : ℝ) ^ 2) ≤ c := (le_div_iff₀ (by positivity)).mp hε
  have h2 : ε * (ℓ : ℝ) ≤ ε * (ℓ : ℝ) ^ 2 := by nlinarith [mul_nonneg hε0 hℓ0.le]
  linarith [show (2 ^ 8 : ℝ) = 256 by norm_num]

private lemma card_triadPaths_le_const_div_sq {T : TriadGraph V} {ε κ : ℝ} {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hL : IsBipartiteRegular T.leftGraph T.X T.Y ε (1 / (ℓ : ℝ)))
    (hR : IsBipartiteRegular T.rightGraph T.Y T.Z ε (1 / (ℓ : ℝ)))
    (hε : ε ≤ 1 / (2 ^ 8 * (ℓ : ℝ) ^ 2)) (hκ : (129 / 128 : ℝ) ≤ κ) :
    (#(triadPaths T) : ℝ) ≤ κ * (#T.X : ℝ) * (#T.Y : ℝ) * (#T.Z : ℝ) / (ℓ : ℝ) ^ 2 := by
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hup := card_triadPaths_le_of_regular hℓ1 hL hR
  have h2ε : 1 / (ℓ : ℝ) ^ 2 + 2 * ε ≤ κ / (ℓ : ℝ) ^ 2 := by
    have h1 : ε * (256 * (ℓ : ℝ) ^ 2) ≤ 1 := by
      have := (le_div_iff₀ (by positivity)).mp hε
      linarith [show (2 ^ 8 : ℝ) = 256 by norm_num]
    rw [show 1 / (ℓ : ℝ) ^ 2 + 2 * ε = (1 + 2 * ε * (ℓ : ℝ) ^ 2) / (ℓ : ℝ) ^ 2 by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  calc
    (#(triadPaths T) : ℝ)
      ≤ (1 / (ℓ : ℝ) ^ 2 + 2 * ε) * ((#T.X : ℝ) * (#T.Y : ℝ) * (#T.Z : ℝ)) := hup
    _ ≤ (κ / (ℓ : ℝ) ^ 2) * ((#T.X : ℝ) * (#T.Y : ℝ) * (#T.Z : ℝ)) :=
        mul_le_mul_of_nonneg_right h2ε (by positivity)
    _ = κ * (#T.X : ℝ) * (#T.Y : ℝ) * (#T.Z : ℝ) / (ℓ : ℝ) ^ 2 := by ring

end SetupAndCongruence

/-! ### 2. Tight-Path Extension Lemma in Four-Partite Setups -/

section TightPathExtension

private lemma card_bad_W_second_le {V : Type*} [DecidableEq V]
    {S : FourPartiteSetup V} {H : UniformHypergraph 3 V} {ℓ : ℕ} {ε δ d p : ℝ}
    (hS : S.IsRegular H ℓ ε δ d p) (hε : ε ≤ 1 / (2 ^ 8 * (ℓ : ℝ) ^ 2))
    (hδ_d : δ ≤ d / 16) (hδ_c : δ ≤ 1 / 128)
    {X' W' : Finset V} {S_set : Finset (V × V)}
    (hX'_sub : X' ⊆ S.X) (hS_sub : S_set ⊆ S.X ×ˢ S.Y)
    (hS_adj : ∀ q ∈ S_set, S.P.Adj q.1 q.2)
    (hX'_deg : ∀ x ∈ X',
      (1 / 2 : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount (bipGraphOfPairs S_set) {x} S.Y : ℝ))
    (hW'_not : ∀ w ∈ S.W \ W', (5 / 8 : ℝ) * (#S.X : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount S.P {w} X' : ℝ)) :
    (#((S.W \ W').filter (fun w ↦ @decide (
      (#(S_set.filter (fun q ↦ @decide (S.P.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges)
          (Classical.propDecidable _))) : ℝ) ≤
        (2 / 7 : ℝ) * d * p * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2)
      (Classical.propDecidable _))) : ℝ) ≤ (1 / 16 : ℝ) * (#S.W : ℝ) := by
  classical
  rcases hS.cards_pos with ⟨_, hX0, hY0, _⟩
  rcases FourPartiteSetup.isRegular_iff.mp hS with
    ⟨hdisj, _, hℓ1, _, hδ0, hd0, hp0, hregWX, hregXY, _, hregL, _, hdenL, _⟩
  rcases FourPartiteSetup.isDisjoint_iff.mp hdisj with ⟨hWX_d, hWY_d, _, hXY_d, _, _⟩
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  obtain ⟨W'', hW''_def⟩ : ∃ s, s = (S.W \ W').filter fun w ↦
      (#(S_set.filter fun q ↦ S.P.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges) : ℝ) ≤
        (2 / 7 : ℝ) * d * p * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2 := ⟨_, rfl⟩
  have hW''_eq : (S.W \ W').filter (fun w ↦ @decide (
      (#(S_set.filter (fun q ↦ @decide (S.P.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges)
          (Classical.propDecidable _))) : ℝ) ≤
        (2 / 7 : ℝ) * d * p * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2)
      (Classical.propDecidable _)) = W'' := by
    rw [hW''_def]; ext w
    simp only [mem_filter, decide_eq_true_eq]
  rw [hW''_eq]
  by_cases hW''_emp : W'' = ∅
  · rw [hW''_emp, card_empty, Nat.cast_zero]; positivity
  · have hW''_ne : W''.Nonempty := nonempty_iff_ne_empty.mpr hW''_emp
    have hW''_subW : W'' ⊆ S.W := hW''_def ▸ (filter_subset _ _).trans sdiff_subset
    obtain ⟨L_W, hLW_def⟩ : ∃ s, s = (W'' ×ˢ X').filter fun q ↦ S.P.Adj q.1 q.2 := ⟨_, rfl⟩
    have hLW_sub : L_W ⊆ S.W ×ˢ S.X :=
      hLW_def ▸ (filter_subset _ _).trans (product_subset_product hW''_subW hX'_sub)
    let T_tr : TriadGraph V := ⟨S.W, S.X, S.Y, bipGraphOfPairs L_W, bipGraphOfPairs S_set⟩
    have hT_sub : T_tr.IsSubtriad S.leftTriad := TriadGraph.isSubtriad_iff.mpr
      ⟨rfl, rfl, rfl, fun w hw x hx hadj ↦ by
          have hm := (bipGraphOfPairs_adj_iff hWX_d hLW_sub hw hx).mp hadj
          rw [hLW_def, mem_filter] at hm; exact hm.2,
        fun _ _ _ _ hadj ↦ bipGraphOfPairs_le_of_subset hS_adj hadj⟩
    obtain ⟨hTp_eq, _⟩ :=
      triad_counts_bipGraphOfPairs_left H hWX_d hWY_d hXY_d hLW_sub (bipGraphOfPairs S_set)
    have hTp_ge :
        (5 / 16 : ℝ) * (#W'' : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2 ≤
          (#(triadPaths T_tr) : ℝ) := by
      have hLW_ge : (5 / 8 : ℝ) * (#W'' : ℝ) * (#S.X : ℝ) / (ℓ : ℝ) ≤ (#L_W : ℝ) := by
        have hLW_eq : #L_W = bipEdgeCount S.P W'' X' := by rw [hLW_def, bipEdgeCount_def]
        rw [hLW_eq, bipEdgeCount_sum_left, Nat.cast_sum]
        calc
          (5 / 8 : ℝ) * (#W'' : ℝ) * (#S.X : ℝ) / (ℓ : ℝ)
            = ∑ _w ∈ W'', ((5 / 8 : ℝ) * (#S.X : ℝ) / (ℓ : ℝ)) := by
                rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ w ∈ W'', (bipEdgeCount S.P {w} X' : ℝ) := sum_le_sum fun w hw ↦ by
              rw [hW''_def, mem_filter] at hw; exact hW'_not w hw.1
      change _ ≤ (#(triadPaths ⟨S.W, S.X, S.Y, bipGraphOfPairs L_W, bipGraphOfPairs S_set⟩) : ℝ)
      rw [hTp_eq, Nat.cast_sum]
      calc
        (5 / 16 : ℝ) * (#W'' : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2
          = ((5 / 8 : ℝ) * (#W'' : ℝ) * (#S.X : ℝ) / (ℓ : ℝ)) *
              ((1 / 2 : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) := by ring
        _ ≤ (#L_W : ℝ) * ((1 / 2 : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hLW_ge (by positivity)
        _ = ∑ _q ∈ L_W, ((1 / 2 : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ L_W, (bipEdgeCount (bipGraphOfPairs S_set) {q.2} S.Y : ℝ) :=
            sum_le_sum fun q hq ↦ by
              rw [hLW_def, mem_filter, mem_product] at hq; exact hX'_deg q.2 hq.1.2
    have hW''_pos : 0 < (#W'' : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hW''_ne)
    have hTp_pos : 0 < (#(triadPaths T_tr) : ℝ) := lt_of_lt_of_le (by positivity) hTp_ge
    have hTs_le :
        (supportedEdgeCount H T_tr : ℝ) ≤
          (#W'' : ℝ) * ((2 / 7 : ℝ) * d * p * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) := by
      have hdisj_T : T_tr.IsDisjoint := TriadGraph.isDisjoint_iff.mpr ⟨hWX_d, hWY_d, hXY_d⟩
      have hsub_bi :
          (triadPaths T_tr).filter (fun t ↦ ({t.1, t.2.1, t.2.2} : Finset V) ∈ H.edges) ⊆
            W''.biUnion fun w ↦
              (S_set.filter fun q ↦ S.P.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges).image
                fun q ↦ (w, q.1, q.2) := by
        intro ⟨w, x, y⟩ ht
        rcases mem_filter.mp ht with ⟨htp, he⟩
        rw [mk_mem_triadPaths_iff] at htp
        have hwxL := (bipGraphOfPairs_adj_iff hWX_d hLW_sub htp.1 htp.2.1).mp htp.2.2.2.1
        rw [hLW_def, mem_filter, mem_product] at hwxL
        have hxyS := (bipGraphOfPairs_adj_iff hXY_d hS_sub htp.2.1 htp.2.2.1).mp htp.2.2.2.2
        exact mem_biUnion.mpr ⟨w, hwxL.1.1,
          mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨hxyS, hwxL.2, he⟩, rfl⟩⟩
      have hle_nat := (card_le_card hsub_bi).trans
        (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le))
      rw [← supportedEdgeCount_eq_card_filter_triadPaths H hdisj_T] at hle_nat
      calc
        (supportedEdgeCount H T_tr : ℝ)
          ≤ ∑ w ∈ W'', (#(S_set.filter fun q ↦
              S.P.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges) : ℝ) := by
              exact_mod_cast hle_nat
        _ ≤ ∑ _w ∈ W'', ((2 / 7 : ℝ) * d * p * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) :=
            sum_le_sum fun w hw ↦ by rw [hW''_def, mem_filter] at hw; exact hw.2
        _ = (#W'' : ℝ) * ((2 / 7 : ℝ) * d * p * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) := by
            rw [sum_const, nsmul_eq_mul]
    have hdens_lt : triadDensity H T_tr < triadDensity H S.leftTriad - δ * p := by
      have hle_dens : triadDensity H T_tr ≤ (32 / 35 : ℝ) * d * p := by
        rw [triadDensity_def, div_le_iff₀ hTp_pos]
        calc
          (supportedEdgeCount H T_tr : ℝ)
            ≤ (#W'' : ℝ) * ((2 / 7 : ℝ) * d * p * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) := hTs_le
          _ = (32 / 35 : ℝ) * d * p *
                ((5 / 16 : ℝ) * (#W'' : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) := by ring
          _ ≤ (32 / 35 : ℝ) * d * p * (#(triadPaths T_tr) : ℝ) :=
              mul_le_mul_of_nonneg_left hTp_ge (by positivity)
      have hgap : (32 / 35 : ℝ) * d * p < triadDensity H S.leftTriad - δ * p := by
        have := mul_le_mul_of_nonneg_right hδ_d hp0.le
        nlinarith [mul_pos hd0 hp0]
      exact lt_of_le_of_lt hle_dens hgap
    have hlt_δ := card_triadPaths_lt_mul_delta_of_density_lt hregL hT_sub hdens_lt
    have hL_up := card_triadPaths_le_const_div_sq (T := S.leftTriad) hℓ1 hregWX hregXY hε
      (κ := 2) (by norm_num)
    simp only [FourPartiteSetup.leftTriad_X, FourPartiteSetup.leftTriad_Y,
      FourPartiteSetup.leftTriad_Z] at hL_up
    have hcomb :
        (5 / 16 : ℝ) * (#W'' : ℝ) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) ≤
          2 * δ * (#S.W : ℝ) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hL_up hδ0.le
      linarith [show (5 / 16 : ℝ) * (#W'' : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2 =
          (5 / 16 : ℝ) * (#W'' : ℝ) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) by ring,
        show δ * (2 * (#S.W : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) =
          2 * δ * (#S.W : ℝ) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) by ring]
    have hW''_δ := le_of_mul_le_mul_right hcomb
      (show 0 < (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2 by positivity)
    nlinarith [show (0 : ℝ) ≤ (#S.W : ℝ) from Nat.cast_nonneg #S.W]

/-- Number of tight-path `(x, y, z)` triples extending `w` across `(X, Y, Z)` in `(P, H)`. -/
noncomputable def tightPathExtCount {V : Type*} [DecidableEq V] (S : FourPartiteSetup V)
    (H : UniformHypergraph 3 V) (w : V) : ℕ := by
  classical
  exact #((S.X ×ˢ S.Y ×ˢ S.Z).filter fun t ↦
    S.P.Adj w t.1 ∧ S.P.Adj t.1 t.2.1 ∧ S.P.Adj t.2.1 t.2.2 ∧
      IsTightPath H w t.1 t.2.1 t.2.2)

/-- Membership characterization of `tightPathExtCount` via `mem_filter`. -/
private lemma tightPathExtCount_eq_classical {V : Type*} [DecidableEq V] (S : FourPartiteSetup V)
    (H : UniformHypergraph 3 V) (w : V) :
    tightPathExtCount S H w =
      @Finset.card (V × V × V) (@Finset.filter (V × V × V) (fun t ↦
        S.P.Adj w t.1 ∧ S.P.Adj t.1 t.2.1 ∧ S.P.Adj t.2.1 t.2.2 ∧
          IsTightPath H w t.1 t.2.1 t.2.2)
        (fun _ ↦ Classical.propDecidable _) (S.X ×ˢ S.Y ×ˢ S.Z)) := by
  classical
  unfold tightPathExtCount
  congr!

/-- In a regular `4`-partite setup with `ε ≤ 1 / (2 ^ 8 * ℓ ^ 2)` and
`δ ≤ min (d / 2 ^ 4) (1 / 2 ^ 7)`, at least `(7 / 8) * #W` vertices `w ∈ W` extend to at least
`d ^ 2 * p ^ 2 * #X * #Y * #Z / (4 * ℓ ^ 3)` triples `(x, y, z) ∈ X × Y × Z` forming both a path
in `P` and a tight path in `H`. -/
theorem fourPartite_tightPath_extension {V : Type*} [DecidableEq V]
    {S : FourPartiteSetup V} {H : UniformHypergraph 3 V} {ℓ : ℕ} {ε δ d p : ℝ}
    (hS : S.IsRegular H ℓ ε δ d p)
    (hε : ε ≤ 1 / (2 ^ 8 * (ℓ : ℝ) ^ 2))
    (hδ : δ ≤ min (d / 2 ^ 4) (1 / 2 ^ 7)) :
    (7 / 8 : ℝ) * (#S.W : ℝ) ≤
      (#(S.W.filter (fun w ↦ @decide (
        d ^ 2 * p ^ 2 * (#S.X : ℝ) * (#S.Y : ℝ) * (#S.Z : ℝ) / (4 * (ℓ : ℝ) ^ 3) ≤
          (tightPathExtCount S H w : ℝ)) (Classical.propDecidable _))) : ℝ) := by
  classical
  rcases hS.cards_pos with ⟨_, hX0, hY0, hZ0⟩
  rcases FourPartiteSetup.isRegular_iff.mp hS with
    ⟨hdisj, _, hℓ1, hε0, hδ0, hd0, hp0, hregWX, hregXY, hregYZ, _, hregR, _, hdenR⟩
  rcases FourPartiteSetup.isDisjoint_iff.mp hdisj with
    ⟨_, _, _, hXY_d, hXZ_d, hYZ_d⟩
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hδ_d : δ ≤ d / 16 := (hδ.trans (min_le_left _ _)).trans_eq (by norm_num)
  have hδ_c : δ ≤ 1 / 128 := (hδ.trans (min_le_right _ _)).trans_eq (by norm_num)
  have hεℓ : ε * (ℓ : ℝ) ≤ 1 / 256 := eps_mul_ell_le hε0.le hℓ1 hε
  -- Step 1: High-degree subset Y' ⊆ Y
  obtain ⟨Y', hY'_def⟩ : ∃ s, s = S.Y.filter fun y ↦
      (15 / 16 : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount S.P {y} S.Z : ℝ) := ⟨_, rfl⟩
  have hY'_sub : Y' ⊆ S.Y := hY'_def ▸ filter_subset _ S.Y
  have hY'_card : (15 / 16 : ℝ) * (#S.Y : ℝ) ≤ (#Y' : ℝ) := by
    obtain ⟨Yb, hYb_def⟩ : ∃ s, s = S.Y.filter fun y ↦
        (bipEdgeCount S.P {y} S.Z : ℝ) ≤ (15 / 16 : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ) := ⟨_, rfl⟩
    have hYb := card_low_deg_le_of_regular hZ0 hℓ0 Subset.rfl
      (show (1 : ℝ) * (#S.Z : ℝ) ≤ (#S.Z : ℝ) by ring_nf; rfl) hregYZ (γ := 15 / 16)
    have hYb_eq : S.Y.filter (fun y ↦ @decide
        ((bipEdgeCount S.P {y} S.Z : ℝ) ≤ (15 / 16 : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ))
        (Classical.propDecidable _)) = Yb := by
      rw [hYb_def]; ext y; simp only [mem_filter, decide_eq_true_eq]
    rw [hYb_eq] at hYb
    have hcov : S.Y ⊆ Y' ∪ Yb := fun y hy ↦ by
      rw [mem_union, hY'_def, hYb_def, mem_filter, mem_filter]
      rcases le_total ((15 / 16 : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ))
          (bipEdgeCount S.P {y} S.Z : ℝ) with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    have hcard_u : (#S.Y : ℝ) ≤ (#Y' : ℝ) + (#Yb : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans (card_union_le Y' Yb)
    linarith [mul_le_mul_of_nonneg_right hεℓ (Nat.cast_nonneg #S.Y)]
  -- Step 2: Exceptional edge set R_set ⊆ X × Y'
  obtain ⟨R_set, hR_def⟩ : ∃ s, s = (S.X ×ˢ Y').filter fun q ↦
      S.P.Adj q.1 q.2 ∧
        (#(S.Z.filter fun z ↦ S.P.Adj q.2 z ∧ ({q.1, q.2, z} : Finset V) ∈ H.edges) : ℝ) <
          (7 / 8 : ℝ) * d * p * (#S.Z : ℝ) / (ℓ : ℝ) := ⟨_, rfl⟩
  have hR_sub_XY : R_set ⊆ S.X ×ˢ S.Y :=
    hR_def ▸ (filter_subset _ _).trans (product_subset_product Subset.rfl hY'_sub)
  have hR_card : (#R_set : ℝ) ≤ (#S.X : ℝ) * (#S.Y : ℝ) / (32 * (ℓ : ℝ)) := by
    have hgap : (14 / 15 : ℝ) * d * p ≤ triadDensity H S.rightTriad - δ * p := by
      have := mul_le_mul_of_nonneg_right hδ_d hp0.le
      nlinarith [mul_pos hd0 hp0]
    have hbad_le := card_bad_pairs_le_of_triadSelfRegular (T := S.rightTriad) (G := S.P)
      hXY_d hXZ_d hYZ_d hR_sub_XY
      (fun q hq ↦ by rw [hR_def, mem_filter] at hq; exact hq.2.1)
      (fun _ _ _ _ h ↦ h)
      (c := (15 / 16 : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ)) (α := (14 / 15 : ℝ))
      (by positivity) (by norm_num) hd0 hp0 hδ0 hregR hgap
      (fun q hq ↦ by
        rw [hR_def, mem_filter, mem_product] at hq
        have hy := hq.1.2; rw [hY'_def, mem_filter] at hy
        exact hy.2)
      (fun q hq ↦ by
        rw [hR_def, mem_filter] at hq
        rw [FourPartiteSetup.rightTriad_Z]
        exact hq.2.2.trans_eq (by ring))
    have hR_up := card_triadPaths_le_const_div_sq (T := S.rightTriad) hℓ1 hregXY hregYZ hε
      (κ := 2) (by norm_num)
    simp only [FourPartiteSetup.rightTriad_X, FourPartiteSetup.rightTriad_Y,
      FourPartiteSetup.rightTriad_Z] at hR_up
    have hcomb :
        (15 / 16 : ℝ) * (#R_set : ℝ) * ((#S.Z : ℝ) / (ℓ : ℝ)) ≤
          (2 * δ * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) * ((#S.Z : ℝ) / (ℓ : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hR_up hδ0.le
      linarith [show (#R_set : ℝ) * ((15 / 16 : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ)) =
          (15 / 16 : ℝ) * (#R_set : ℝ) * ((#S.Z : ℝ) / (ℓ : ℝ)) by ring,
        show δ * (2 * (#S.X : ℝ) * (#S.Y : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ) ^ 2) =
          (2 * δ * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) * ((#S.Z : ℝ) / (ℓ : ℝ)) by ring]
    have hR_step := le_of_mul_le_mul_right hcomb (div_pos hZ0 hℓ0)
    have hδXY := mul_le_mul_of_nonneg_right hδ_c
      (show 0 ≤ (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) by positivity)
    linarith [show 2 * δ * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) =
        2 * (δ * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ))) by ring,
      show (#S.X : ℝ) * (#S.Y : ℝ) / (32 * (ℓ : ℝ)) =
        (1 / 32 : ℝ) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) by ring]
  -- Step 3: Good middle graph S_gr = P[X, Y'] - R_set and high-degree subset X' ⊆ X
  obtain ⟨S_set, hS_def⟩ : ∃ s, s = ((S.X ×ˢ Y').filter fun q ↦ S.P.Adj q.1 q.2) \ R_set :=
    ⟨_, rfl⟩
  have hS_sub_XY : S_set ⊆ S.X ×ˢ S.Y :=
    hS_def ▸ sdiff_subset.trans ((filter_subset _ _).trans
      (product_subset_product Subset.rfl hY'_sub))
  have hS_adj : ∀ q ∈ S_set, S.P.Adj q.1 q.2 := fun q hq ↦ by
    rw [hS_def, mem_sdiff, mem_filter] at hq; exact hq.1.2
  have hS_le_P : bipGraphOfPairs S_set ≤ S.P := bipGraphOfPairs_le_of_subset hS_adj
  have hS_edges :
      (7 / 8 : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ≤
        (bipEdgeCount (bipGraphOfPairs S_set) S.X S.Y : ℝ) := by
    rw [bipEdgeCount_bipGraphOfPairs hXY_d hS_sub_XY]
    have hR_sub_P : R_set ⊆ (S.X ×ˢ Y').filter fun q ↦ S.P.Adj q.1 q.2 := fun q hq ↦ by
      rw [hR_def, mem_filter] at hq; exact mem_filter.mpr ⟨hq.1, hq.2.1⟩
    have hdiff : (#S_set : ℝ) + (#R_set : ℝ) = (bipEdgeCount S.P S.X Y' : ℝ) := by
      have h := card_sdiff_add_card_eq_card hR_sub_P
      rw [← hS_def, ← bipEdgeCount_def S.P S.X Y'] at h; exact_mod_cast h
    have hlow := (abs_le.mp ((isBipartiteRegular_iff.mp hregXY) S.X Subset.rfl Y' hY'_sub)).1
    have hY'_prod :
        (15 / 16 : ℝ) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) ≤
          1 / (ℓ : ℝ) * (#S.X : ℝ) * (#Y' : ℝ) := by
      have := mul_le_mul_of_nonneg_left hY'_card (show 0 ≤ (#S.X : ℝ) / (ℓ : ℝ) by positivity)
      linarith [show (#S.X : ℝ) / (ℓ : ℝ) * ((15 / 16 : ℝ) * (#S.Y : ℝ)) =
          (15 / 16 : ℝ) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) by ring,
        show (#S.X : ℝ) / (ℓ : ℝ) * (#Y' : ℝ) = 1 / (ℓ : ℝ) * (#S.X : ℝ) * (#Y' : ℝ) by ring]
    have hε_XY : ε * (#S.X : ℝ) * (#S.Y : ℝ) ≤
        (1 / 256 : ℝ) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hεℓ
        (show 0 ≤ (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) by positivity)
      have hne : (ℓ : ℝ) ≠ 0 := hℓ0.ne'
      rwa [show (ε * (ℓ : ℝ)) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) =
        ε * (#S.X : ℝ) * (#S.Y : ℝ) by field_simp] at h1
    linarith [show (#S.X : ℝ) * (#S.Y : ℝ) / (32 * (ℓ : ℝ)) =
        (1 / 32 : ℝ) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) by ring,
      show (7 / 8 : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) =
        (7 / 8 : ℝ) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) by ring]
  obtain ⟨X', hX'_def⟩ : ∃ s, s = S.X.filter fun x ↦
      (1 / 2 : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ≤
        (bipEdgeCount (bipGraphOfPairs S_set) {x} S.Y : ℝ) := ⟨_, rfl⟩
  have hX'_sub : X' ⊆ S.X := hX'_def ▸ filter_subset _ S.X
  have hX'_card : (11 / 16 : ℝ) * (#S.X : ℝ) ≤ (#X' : ℝ) := by
    have h := card_high_deg_ge_of_subgraph (γ := 1 / 2) hY0 hℓ0 hS_le_P hregXY hS_edges
    have hX'_eq : S.X.filter (fun x ↦ @decide
        ((1 / 2 : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ≤
          (bipEdgeCount (bipGraphOfPairs S_set) {x} S.Y : ℝ))
        (Classical.propDecidable _)) = X' := by
      rw [hX'_def]; ext x; simp only [mem_filter, decide_eq_true_eq]
    rw [hX'_eq] at h
    linarith [mul_le_mul_of_nonneg_right hεℓ (Nat.cast_nonneg #S.X)]
  -- Step 4: Exceptional subsets W' and W'' of W
  obtain ⟨W', hW'_def⟩ : ∃ s, s = S.W.filter fun w ↦
      (bipEdgeCount S.P {w} X' : ℝ) ≤ (5 / 8 : ℝ) * (#S.X : ℝ) / (ℓ : ℝ) := ⟨_, rfl⟩
  have hW'_card : (#W' : ℝ) ≤ (1 / 16 : ℝ) * (#S.W : ℝ) := by
    have h := card_low_deg_le_of_regular hX0 hℓ0 hX'_sub hX'_card hregWX (γ := 5 / 8)
    have hW'_eq : S.W.filter (fun w ↦ @decide
        ((bipEdgeCount S.P {w} X' : ℝ) ≤ (5 / 8 : ℝ) * (#S.X : ℝ) / (ℓ : ℝ))
        (Classical.propDecidable _)) = W' := by
      rw [hW'_def]; ext w; simp only [mem_filter, decide_eq_true_eq]
    rw [hW'_eq] at h
    linarith [mul_le_mul_of_nonneg_right hεℓ (Nat.cast_nonneg #S.W)]
  obtain ⟨W'', hW''_def⟩ : ∃ s, s = (S.W \ W').filter fun w ↦
      (#(S_set.filter fun q ↦ S.P.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges) : ℝ) ≤
        (2 / 7 : ℝ) * d * p * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2 := ⟨_, rfl⟩
  have hW''_card : (#W'' : ℝ) ≤ (1 / 16 : ℝ) * (#S.W : ℝ) := by
    have h := card_bad_W_second_le hS hε hδ_d hδ_c hX'_sub hS_sub_XY hS_adj
      (fun x hx ↦ by rw [hX'_def, mem_filter] at hx; exact hx.2) (fun w hw ↦ by
        rcases mem_sdiff.mp hw with ⟨hwW, hw_nW'⟩
        by_contra! hlt
        exact hw_nW' (hW'_def ▸ mem_filter.mpr ⟨hwW, hlt.le⟩))
    have hW''_eq : (S.W \ W').filter (fun w ↦ @decide (
        (#(S_set.filter (fun q ↦ @decide (S.P.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges)
            (Classical.propDecidable _))) : ℝ) ≤
          (2 / 7 : ℝ) * d * p * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2)
        (Classical.propDecidable _)) = W'' := by
      rw [hW''_def]; ext w; simp only [mem_filter, decide_eq_true_eq]
    rwa [hW''_eq] at h
  -- Step 5: Every w ∈ W \ (W' ∪ W'') has ≥ d^2 * p^2 * #X * #Y * #Z / (4 * ℓ^3) extensions
  obtain ⟨W_good, hWg_def⟩ : ∃ s, s = S.W \ (W' ∪ W'') := ⟨_, rfl⟩
  have hWg_card : (7 / 8 : ℝ) * (#S.W : ℝ) ≤ (#W_good : ℝ) := by
    have hsub : W' ∪ W'' ⊆ S.W := union_subset (hW'_def ▸ filter_subset _ S.W)
      (hW''_def ▸ (filter_subset _ _).trans sdiff_subset)
    have h1 : (#W_good : ℝ) + (#(W' ∪ W'') : ℝ) = (#S.W : ℝ) := by
      have h := card_sdiff_add_card_eq_card hsub; rw [← hWg_def] at h; exact_mod_cast h
    have h2 : (#(W' ∪ W'') : ℝ) ≤ (#W' : ℝ) + (#W'' : ℝ) := by exact_mod_cast card_union_le W' W''
    linarith
  obtain ⟨W_out, hWo_def⟩ : ∃ s, s = S.W.filter (fun w ↦ @decide (
      d ^ 2 * p ^ 2 * (#S.X : ℝ) * (#S.Y : ℝ) * (#S.Z : ℝ) / (4 * (ℓ : ℝ) ^ 3) ≤
        (tightPathExtCount S H w : ℝ)) (Classical.propDecidable _)) := ⟨_, rfl⟩
  rw [← hWo_def]
  refine hWg_card.trans (Nat.cast_le.mpr (card_le_card fun w hw ↦ ?_))
  rw [hWg_def, mem_sdiff, mem_union] at hw
  push Not at hw
  rcases hw with ⟨hwW, hw_nW', hw_nW''⟩
  rw [hWo_def, mem_filter]
  refine ⟨hwW, decide_eq_true ?_⟩
  rw [tightPathExtCount_eq_classical]
  obtain ⟨GP, hGP_def⟩ : ∃ s, s = S_set.filter fun q ↦
      S.P.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges := ⟨_, rfl⟩
  have hw_pairs : (2 / 7 : ℝ) * d * p * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2 ≤ (#GP : ℝ) := by
    by_contra! hlt
    exact hw_nW'' (hW''_def ▸ mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwW, hw_nW'⟩, hGP_def ▸ hlt.le⟩)
  obtain ⟨Z_ext, hZ_def⟩ : ∃ f : V × V → Finset V, f = fun q ↦
      S.Z.filter fun z ↦ S.P.Adj q.2 z ∧ ({q.1, q.2, z} : Finset V) ∈ H.edges := ⟨_, rfl⟩
  obtain ⟨Target, hT_def⟩ : ∃ s, s = (S.X ×ˢ S.Y ×ˢ S.Z).filter fun t ↦
      S.P.Adj w t.1 ∧ S.P.Adj t.1 t.2.1 ∧ S.P.Adj t.2.1 t.2.2 ∧
        IsTightPath H w t.1 t.2.1 t.2.2 := ⟨_, rfl⟩
  have hT_eq : @Finset.filter (V × V × V) (fun t ↦
      S.P.Adj w t.1 ∧ S.P.Adj t.1 t.2.1 ∧ S.P.Adj t.2.1 t.2.2 ∧
        IsTightPath H w t.1 t.2.1 t.2.2)
      (fun _ ↦ Classical.propDecidable _) (S.X ×ˢ S.Y ×ˢ S.Z) =
      Target := by rw [hT_def]; congr!
  rw [hT_eq]
  have hbi_card : ∑ q ∈ GP, #(Z_ext q) ≤ #Target :=
    sum_card_image_le_of_disjoint (fun q z ↦ (q.1, q.2, z))
      (fun ⟨x, y⟩ hq z hz ↦ by
        rw [hGP_def, mem_filter] at hq
        rcases mem_product.mp (hS_sub_XY hq.1) with ⟨hxX, hyY⟩
        have hz' : z ∈ Z_ext (x, y) := hz
        rw [hZ_def, mem_filter] at hz'
        rw [hT_def, mem_filter]
        exact ⟨mem_product.mpr ⟨hxX, mem_product.mpr ⟨hyY, hz'.1⟩⟩,
          hq.2.1, hS_adj (x, y) hq.1, hz'.2.1, isTightPath_iff.mpr ⟨hq.2.2, hz'.2.2⟩⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)
      (fun _ _ _ _ hne _ _ hEq ↦
        hne (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).1))
  have hZ_ge : ∀ q ∈ GP,
      (7 / 8 : ℝ) * d * p * (#S.Z : ℝ) / (ℓ : ℝ) ≤ (#(Z_ext q) : ℝ) := by
    intro q hq
    rw [hGP_def, mem_filter] at hq
    have hqS := hq.1; rw [hS_def, mem_sdiff, mem_filter] at hqS
    by_contra! hlt
    exact hqS.2 (hR_def ▸ mem_filter.mpr ⟨hqS.1.1, hqS.1.2, congrFun hZ_def q ▸ hlt⟩)
  have hZ_nn : 0 ≤ (7 / 8 : ℝ) * d * p * (#S.Z : ℝ) / (ℓ : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0.le) hp0.le) hZ0.le) hℓ0.le
  calc
    d ^ 2 * p ^ 2 * (#S.X : ℝ) * (#S.Y : ℝ) * (#S.Z : ℝ) / (4 * (ℓ : ℝ) ^ 3)
      = ((2 / 7 : ℝ) * d * p * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) *
          ((7 / 8 : ℝ) * d * p * (#S.Z : ℝ) / (ℓ : ℝ)) := by ring
    _ ≤ (#GP : ℝ) * ((7 / 8 : ℝ) * d * p * (#S.Z : ℝ) / (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_right hw_pairs hZ_nn
    _ = ∑ _q ∈ GP, ((7 / 8 : ℝ) * d * p * (#S.Z : ℝ) / (ℓ : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ GP, (#(Z_ext q) : ℝ) := sum_le_sum hZ_ge
    _ ≤ (#Target : ℝ) := by exact_mod_cast hbi_card

end TightPathExtension

/-! ### 3. Tight-Path Bridge Lemma in Four-Partite Setups -/

section TightPathBridge

private lemma bridge_one_sided_bounds {V : Type*} [DecidableEq V]
    {S : FourPartiteSetup V} {H : UniformHypergraph 3 V} {ℓ : ℕ} {ε δ d p ζ : ℝ}
    (hS : S.IsRegular H ℓ ε δ d p)
    (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hε : ε ≤ ζ ^ 2 / (2 ^ 8 * (ℓ : ℝ) ^ 2))
    (hδ : δ ≤ min (d / 2 ^ 3) (ζ ^ 3 / 2 ^ 8))
    {Q : SimpleGraph V} (hQ : Q ≤ S.P)
    (hQ_WX : ζ * (#S.W : ℝ) * (#S.X : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q S.W S.X : ℝ)) :
    (7 / 16 : ℝ) * ζ * (#S.X : ℝ) ≤
      (#(S.X.filter (fun x ↦ @decide
        ((1 / 2 : ℝ) * ζ * (#S.W : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q S.W {x} : ℝ))
        (Classical.propDecidable _))) : ℝ) ∧
      (#(((S.X.filter (fun x ↦ @decide
          ((1 / 2 : ℝ) * ζ * (#S.W : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q S.W {x} : ℝ))
          (Classical.propDecidable _))) ×ˢ S.Y).filter (fun q ↦ @decide (S.P.Adj q.1 q.2 ∧
          (#(S.W.filter (fun w ↦ @decide (Q.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges)
              (Classical.propDecidable _))) : ℝ) <
            (7 / 16 : ℝ) * d * p * ζ * (#S.W : ℝ) / (ℓ : ℝ))
          (Classical.propDecidable _))) : ℝ) ≤
        (1 / 96 : ℝ) * ζ ^ 2 * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) := by
  classical
  rcases hS.cards_pos with ⟨hW0, _, _, _⟩
  rcases FourPartiteSetup.isRegular_iff.mp hS with
    ⟨hdisj, _, hℓ1, hε0, hδ0, hd0, hp0, hregWX, hregXY, _, hregL, _, hdenL, _⟩
  rcases FourPartiteSetup.isDisjoint_iff.mp hdisj with ⟨hWX_d, hWY_d, _, hXY_d, _, _⟩
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hδ_d : δ ≤ d / 8 := (hδ.trans (min_le_left _ _)).trans_eq (by norm_num)
  have hδ_ζ : δ ≤ ζ ^ 3 / 256 := (hδ.trans (min_le_right _ _)).trans_eq (by norm_num)
  have hεℓ : ε * (ℓ : ℝ) ≤ ζ ^ 2 / 256 := eps_mul_ell_le hε0.le hℓ1 hε
  obtain ⟨X', hX'_def⟩ : ∃ s, s = S.X.filter fun x ↦
      (1 / 2 : ℝ) * ζ * (#S.W : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q S.W {x} : ℝ) := ⟨_, rfl⟩
  obtain ⟨R_W, hRW_def⟩ : ∃ s, s = (X' ×ˢ S.Y).filter fun q ↦
      S.P.Adj q.1 q.2 ∧
        (#(S.W.filter fun w ↦ Q.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges) : ℝ) <
          (7 / 16 : ℝ) * d * p * ζ * (#S.W : ℝ) / (ℓ : ℝ) := ⟨_, rfl⟩
  have hX'_eq0 : S.X.filter (fun x ↦ @decide
      ((1 / 2 : ℝ) * ζ * (#S.W : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q S.W {x} : ℝ))
      (Classical.propDecidable _)) = X' := by
    rw [hX'_def]; ext x; simp only [mem_filter, decide_eq_true_eq]
  have hRW_eq0 : ((X' ×ˢ S.Y).filter (fun q ↦ @decide (S.P.Adj q.1 q.2 ∧
      (#(S.W.filter (fun w ↦ @decide (Q.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges)
          (Classical.propDecidable _))) : ℝ) <
        (7 / 16 : ℝ) * d * p * ζ * (#S.W : ℝ) / (ℓ : ℝ))
      (Classical.propDecidable _))) = R_W := by
    rw [hRW_def]; ext q; simp only [mem_filter, decide_eq_true_eq]
  rw [hX'_eq0, hRW_eq0]
  have hX'_card : (7 / 16 : ℝ) * ζ * (#S.X : ℝ) ≤ (#X' : ℝ) := by
    have hQ_XW : ζ * (#S.X : ℝ) * (#S.W : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q S.X S.W : ℝ) := by
      rw [bipEdgeCount_comm Q S.X S.W]
      linarith [show ζ * (#S.X : ℝ) * (#S.W : ℝ) / (ℓ : ℝ) =
        ζ * (#S.W : ℝ) * (#S.X : ℝ) / (ℓ : ℝ) by ring]
    have h := card_high_deg_ge_of_subgraph (γ := (1 / 2 : ℝ) * ζ) hW0 hℓ0 hQ hregWX.symm hQ_XW
    have hX'_eq : S.X.filter (fun x ↦ @decide
        ((1 / 2 : ℝ) * ζ * (#S.W : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q {x} S.W : ℝ))
        (Classical.propDecidable _)) = X' := by
      rw [hX'_def]; ext x; simp only [mem_filter, decide_eq_true_eq, bipEdgeCount_comm Q {x} S.W]
    rw [hX'_eq] at h
    have h1 : (1 - (1 / 2 : ℝ) * ζ) * (#X' : ℝ) ≤ (#X' : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (#X' : ℝ) from Nat.cast_nonneg #X']
    have h2 : ζ ^ 2 ≤ ζ := by nlinarith
    nlinarith [show (0 : ℝ) ≤ (#S.X : ℝ) from Nat.cast_nonneg #S.X]
  refine ⟨hX'_card, ?_⟩
  have hRW_sub_XY : R_W ⊆ S.X ×ˢ S.Y :=
    hRW_def ▸ (filter_subset _ _).trans
      (product_subset_product (hX'_def ▸ filter_subset _ S.X) Subset.rfl)
  obtain ⟨R_swap, hRs_def⟩ : ∃ s, s = R_W.image Prod.swap := ⟨_, rfl⟩
  have hRs_sub : R_swap ⊆ S.Y ×ˢ S.X := by
    rw [hRs_def]; intro q hq
    rcases mem_image.mp hq with ⟨p₀, hp₀, rfl⟩
    exact mem_product.mpr ⟨(mem_product.mp (hRW_sub_XY hp₀)).2, (mem_product.mp (hRW_sub_XY hp₀)).1⟩
  have hRs_card : #R_swap = #R_W := by
    rw [hRs_def]; exact card_image_of_injective _ Prod.swap_injective
  have hgap : (7 / 8 : ℝ) * d * p ≤ triadDensity H (triadReverse S.leftTriad) - δ * p := by
    rw [triadDensity_triadReverse]
    have := mul_le_mul_of_nonneg_right hδ_d hp0.le
    linarith
  have hbad_le := card_bad_pairs_le_of_triadSelfRegular (T := triadReverse S.leftTriad) (G := Q)
    hXY_d.symm hWY_d.symm hWX_d.symm hRs_sub
    (fun q hq ↦ by
      rcases mem_image.mp (hRs_def ▸ hq) with ⟨⟨x, y⟩, hp₀, rfl⟩
      rw [hRW_def, mem_filter] at hp₀
      exact hp₀.2.1.symm)
    (fun _ _ _ _ hadj ↦ hQ hadj)
    (c := (1 / 2 : ℝ) * ζ * (#S.W : ℝ) / (ℓ : ℝ)) (α := (7 / 8 : ℝ))
    (by positivity) (by norm_num) hd0 hp0 hδ0
    (isTriadSelfRegular_triadReverse H hregL) hgap
    (fun q hq ↦ by
      rcases mem_image.mp (hRs_def ▸ hq) with ⟨⟨x, y⟩, hp₀, rfl⟩
      rw [hRW_def, mem_filter, mem_product] at hp₀
      have hxX' := hp₀.1.1; rw [hX'_def, mem_filter] at hxX'
      dsimp only [Prod.swap, triadReverse]
      rw [FourPartiteSetup.leftTriad_X, bipEdgeCount_comm Q {x} S.W]
      exact hxX'.2)
    (fun q hq ↦ by
      rcases mem_image.mp (hRs_def ▸ hq) with ⟨⟨x, y⟩, hp₀, rfl⟩
      rw [hRW_def, mem_filter] at hp₀
      have hset : (S.W.filter fun w ↦ Q.Adj x w ∧ ({y, x, w} : Finset V) ∈ H.edges) =
          S.W.filter fun w ↦ Q.Adj w x ∧ ({w, x, y} : Finset V) ∈ H.edges := by
        ext w; simp only [mem_filter, Q.adj_comm]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
        have heq : ({y, x, w} : Finset V) = {w, x, y} := by
          ext u; simp only [mem_insert, mem_singleton]; tauto
        rw [heq]
      dsimp only [Prod.swap, triadReverse]
      rw [FourPartiteSetup.leftTriad_X, hset]
      exact hp₀.2.2.trans_eq (by ring))
  rw [hRs_card, card_triadPaths_triadReverse] at hbad_le
  have hε1 : ε ≤ 1 / (2 ^ 8 * (ℓ : ℝ) ^ 2) :=
    hε.trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
  have hL_up := card_triadPaths_le_const_div_sq (T := S.leftTriad) hℓ1 hregWX hregXY hε1
    (κ := 4 / 3) (by norm_num)
  simp only [FourPartiteSetup.leftTriad_X, FourPartiteSetup.leftTriad_Y,
    FourPartiteSetup.leftTriad_Z] at hL_up
  have hcomb :
      (1 / 2 : ℝ) * (#R_W : ℝ) * (ζ * (#S.W : ℝ) / (ℓ : ℝ)) ≤
        ((4 / 3 : ℝ) * δ * ζ⁻¹ * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) *
          (ζ * (#S.W : ℝ) / (ℓ : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hL_up hδ0.le
    have hneζ : ζ ≠ 0 := hζ0.ne'
    have hrhs :
        δ * ((4 / 3 : ℝ) * (#S.W : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ^ 2) =
          ((4 / 3 : ℝ) * δ * ζ⁻¹ * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) *
            (ζ * (#S.W : ℝ) / (ℓ : ℝ)) := by field_simp
    linarith [show (#R_W : ℝ) * ((1 / 2 : ℝ) * ζ * (#S.W : ℝ) / (ℓ : ℝ)) =
      (1 / 2 : ℝ) * (#R_W : ℝ) * (ζ * (#S.W : ℝ) / (ℓ : ℝ)) by ring]
  have hRW_step := le_of_mul_le_mul_right hcomb (div_pos (mul_pos hζ0 hW0) hℓ0)
  have hδζ_le : δ * ζ⁻¹ ≤ ζ ^ 2 / 256 := by
    have h1 := mul_le_mul_of_nonneg_right hδ_ζ (inv_nonneg.mpr hζ0.le)
    have hneζ : ζ ≠ 0 := hζ0.ne'
    exact h1.trans_eq (by field_simp)
  have hfin := mul_le_mul_of_nonneg_right hδζ_le
    (div_nonneg (mul_nonneg (Nat.cast_nonneg #S.X) (Nat.cast_nonneg #S.Y)) hℓ0.le)
  linarith [show (4 / 3 : ℝ) * δ * ζ⁻¹ * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) =
      (4 / 3 : ℝ) * ((δ * ζ⁻¹) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ))) by ring,
    show (1 / 96 : ℝ) * ζ ^ 2 * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) =
      (8 / 3 : ℝ) * ((ζ ^ 2 / 256) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ))) by ring]

/-- Number of bridge tight paths `(w, x, y, z) ∈ W × X × Y × Z` in `H` with `wx, yz ∈ E(Q)`
and `xy ∈ E(S.P)`. -/
noncomputable def tightPathBridgeCount {V : Type*} [DecidableEq V] (S : FourPartiteSetup V)
    (H : UniformHypergraph 3 V) (Q : SimpleGraph V) : ℕ := by
  classical
  exact #((S.W ×ˢ S.X ×ˢ S.Y ×ˢ S.Z).filter fun q ↦
    Q.Adj q.1 q.2.1 ∧ S.P.Adj q.2.1 q.2.2.1 ∧ Q.Adj q.2.2.1 q.2.2.2 ∧
      IsTightPath H q.1 q.2.1 q.2.2.1 q.2.2.2)

private lemma tightPathBridgeCount_eq_classical {V : Type*} [DecidableEq V]
    (S : FourPartiteSetup V) (H : UniformHypergraph 3 V) (Q : SimpleGraph V) :
    tightPathBridgeCount S H Q =
      @Finset.card (V × V × V × V) (@Finset.filter (V × V × V × V) (fun q ↦
        Q.Adj q.1 q.2.1 ∧ S.P.Adj q.2.1 q.2.2.1 ∧ Q.Adj q.2.2.1 q.2.2.2 ∧
          IsTightPath H q.1 q.2.1 q.2.2.1 q.2.2.2)
        (fun _ ↦ Classical.propDecidable _) (S.W ×ˢ S.X ×ˢ S.Y ×ˢ S.Z)) := by
  classical
  unfold tightPathBridgeCount
  congr!

/-- Given a regular `4`-partite setup, `ζ ∈ (0, 1]`, `ε ≤ ζ ^ 2 / (2 ^ 8 * ℓ ^ 2)`,
`δ ≤ min (d / 2 ^ 3) (ζ ^ 3 / 2 ^ 8)`, `θ = ζ ^ 4 * d ^ 2 / (2 ^ 5 * ℓ ^ 3)`, and a subgraph
`Q ≤ S.P` with `e_Q(W, X) ≥ ζ * #W * #X / ℓ` and `e_Q(Y, Z) ≥ ζ * #Y * #Z / ℓ`, there are at
least `θ * p ^ 2 * #W * #X * #Y * #Z` tight paths `(w, x, y, z) ∈ W × X × Y × Z` in `H` with
`wx, yz ∈ E(Q)` and `xy ∈ E(P)`. -/
theorem fourPartite_tightPath_bridge {V : Type*} [DecidableEq V]
    {S : FourPartiteSetup V} {H : UniformHypergraph 3 V} {ℓ : ℕ} {ε δ d p ζ θ : ℝ}
    (hS : S.IsRegular H ℓ ε δ d p)
    (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hε : ε ≤ ζ ^ 2 / (2 ^ 8 * (ℓ : ℝ) ^ 2))
    (hδ : δ ≤ min (d / 2 ^ 3) (ζ ^ 3 / 2 ^ 8))
    (hθ : θ = ζ ^ 4 * d ^ 2 / (2 ^ 5 * (ℓ : ℝ) ^ 3))
    {Q : SimpleGraph V} (hQ : Q ≤ S.P)
    (hQ_WX : ζ * (#S.W : ℝ) * (#S.X : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q S.W S.X : ℝ))
    (hQ_YZ : ζ * (#S.Y : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q S.Y S.Z : ℝ)) :
    θ * p ^ 2 * (#S.W : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) * (#S.Z : ℝ) ≤
      (tightPathBridgeCount S H Q : ℝ) := by
  classical
  rw [tightPathBridgeCount_eq_classical]
  rcases hS.cards_pos with ⟨hW0, hX0, hY0, hZ0⟩
  rcases FourPartiteSetup.isRegular_iff.mp hS with
    ⟨_, _, hℓ1, hε0, _, hd0, hp0, _, hregXY, _, _, _, _, _⟩
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hεℓ : ε * (ℓ : ℝ) ≤ ζ ^ 2 / 256 := eps_mul_ell_le hε0.le hℓ1 hε
  obtain ⟨X', hX'_def⟩ : ∃ s, s = S.X.filter fun x ↦
      (1 / 2 : ℝ) * ζ * (#S.W : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q S.W {x} : ℝ) := ⟨_, rfl⟩
  obtain ⟨Y', hY'_def⟩ : ∃ s, s = S.Y.filter fun y ↦
      (1 / 2 : ℝ) * ζ * (#S.Z : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q {y} S.Z : ℝ) := ⟨_, rfl⟩
  obtain ⟨R_W, hRW_def⟩ : ∃ s, s = (X' ×ˢ S.Y).filter fun q ↦
      S.P.Adj q.1 q.2 ∧
        (#(S.W.filter fun w ↦ Q.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges) : ℝ) <
          (7 / 16 : ℝ) * d * p * ζ * (#S.W : ℝ) / (ℓ : ℝ) := ⟨_, rfl⟩
  obtain ⟨R_Z, hRZ_def⟩ : ∃ s, s = (S.X ×ˢ Y').filter fun q ↦
      S.P.Adj q.1 q.2 ∧
        (#(S.Z.filter fun z ↦ Q.Adj q.2 z ∧ ({q.1, q.2, z} : Finset V) ∈ H.edges) : ℝ) <
          (7 / 16 : ℝ) * d * p * ζ * (#S.Z : ℝ) / (ℓ : ℝ) := ⟨_, rfl⟩
  obtain ⟨hX'_card, hRW_card⟩ := bridge_one_sided_bounds hS hζ0 hζ1 hε hδ hQ hQ_WX
  have hX'_eq1 : S.X.filter (fun x ↦ @decide
      ((1 / 2 : ℝ) * ζ * (#S.W : ℝ) / (ℓ : ℝ) ≤ (bipEdgeCount Q S.W {x} : ℝ))
      (Classical.propDecidable _)) = X' := by
    rw [hX'_def]; ext x; simp only [mem_filter, decide_eq_true_eq]
  rw [hX'_eq1] at hX'_card hRW_card
  have hRW_eq1 : ((X' ×ˢ S.Y).filter (fun q ↦ @decide (S.P.Adj q.1 q.2 ∧
      (#(S.W.filter (fun w ↦ @decide (Q.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges)
          (Classical.propDecidable _))) : ℝ) <
        (7 / 16 : ℝ) * d * p * ζ * (#S.W : ℝ) / (ℓ : ℝ))
      (Classical.propDecidable _))) = R_W := by
    rw [hRW_def]; ext q; simp only [mem_filter, decide_eq_true_eq]
  rw [hRW_eq1] at hRW_card
  have hQ_ZY : ζ * (#S.reverse.W : ℝ) * (#S.reverse.X : ℝ) / (ℓ : ℝ) ≤
      (bipEdgeCount Q S.reverse.W S.reverse.X : ℝ) := by
    dsimp only [FourPartiteSetup.reverse]; rw [bipEdgeCount_comm Q S.Z S.Y]
    linarith [show ζ * (#S.Z : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) =
      ζ * (#S.Y : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ) by ring]
  obtain ⟨hY'_card_rev, hRZ_card_rev⟩ :=
    bridge_one_sided_bounds hS.reverse hζ0 hζ1 hε hδ hQ hQ_ZY
  have hY'_eq : S.reverse.X.filter (fun y ↦ @decide
      ((1 / 2 : ℝ) * ζ * (#S.reverse.W : ℝ) / (ℓ : ℝ) ≤
        (bipEdgeCount Q S.reverse.W {y} : ℝ))
      (Classical.propDecidable _)) = Y' := by
    rw [hY'_def]; ext y
    simp only [mem_filter, decide_eq_true_eq]
    dsimp only [FourPartiteSetup.reverse]
    rw [bipEdgeCount_comm Q {y} S.Z]
  rw [hY'_eq] at hY'_card_rev hRZ_card_rev
  have hY'_card : (7 / 16 : ℝ) * ζ * (#S.Y : ℝ) ≤ (#Y' : ℝ) := hY'_card_rev
  have hRZ_card : (#R_Z : ℝ) ≤ (1 / 96 : ℝ) * ζ ^ 2 * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) := by
    have hle_nat : #R_Z ≤ #((Y' ×ˢ S.reverse.Y).filter (fun q ↦ @decide (
        S.reverse.P.Adj q.1 q.2 ∧
          (#(S.reverse.W.filter (fun z ↦ @decide
              (Q.Adj z q.1 ∧ ({z, q.1, q.2} : Finset V) ∈ H.edges)
              (Classical.propDecidable _))) : ℝ) <
            (7 / 16 : ℝ) * d * p * ζ * (#S.reverse.W : ℝ) / (ℓ : ℝ))
        (Classical.propDecidable _))) := by
      refine card_le_card_of_injOn Prod.swap (fun ⟨x, y⟩ hq ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
      rw [mem_coe, hRZ_def, mem_filter, mem_product] at hq
      rw [mem_coe, mem_filter, mem_product]
      refine ⟨⟨hq.1.2, hq.1.1⟩, ?_⟩
      refine @decide_eq_true _ (Classical.propDecidable _) ?_
      refine ⟨hq.2.1.symm, ?_⟩
      have hset : (S.Z.filter (fun z ↦ @decide
          (Q.Adj z y ∧ ({z, y, x} : Finset V) ∈ H.edges) (Classical.propDecidable _))) =
          S.Z.filter fun z ↦ Q.Adj y z ∧ ({x, y, z} : Finset V) ∈ H.edges := by
        ext z; simp only [mem_filter, decide_eq_true_eq, Q.adj_comm]
        refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
        have heq : ({z, y, x} : Finset V) = {x, y, z} := by
          ext u; simp only [mem_insert, mem_singleton]; tauto
        rw [heq]
      dsimp only [FourPartiteSetup.reverse, Prod.swap]
      rw [hset]; exact hq.2.2
    exact (Nat.cast_le.mpr hle_nat).trans (hRZ_card_rev.trans_eq (by
      dsimp only [FourPartiteSetup.reverse]; ring))
  -- Good middle edges S_mid = P[X', Y'] \ (R_W ∪ R_Z)
  obtain ⟨S_mid, hSm_def⟩ : ∃ s, s = ((X' ×ˢ Y').filter fun q ↦ S.P.Adj q.1 q.2) \ (R_W ∪ R_Z) :=
    ⟨_, rfl⟩
  have hS_mid_card : (1 / 6 : ℝ) * ζ ^ 2 * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) ≤ (#S_mid : ℝ) := by
    have hsdiff_nat : bipEdgeCount S.P X' Y' ≤ #S_mid + #R_W + #R_Z := by
      rw [bipEdgeCount_def, hSm_def]
      have h1 := card_sdiff_add_card_inter ((X' ×ˢ Y').filter fun q ↦ S.P.Adj q.1 q.2) (R_W ∪ R_Z)
      have h2 : #(((X' ×ˢ Y').filter fun q ↦ S.P.Adj q.1 q.2) ∩ (R_W ∪ R_Z)) ≤ #(R_W ∪ R_Z) :=
        card_le_card inter_subset_right
      have h3 : #(R_W ∪ R_Z) ≤ #R_W + #R_Z := card_union_le R_W R_Z
      omega
    have hsdiffR : (bipEdgeCount S.P X' Y' : ℝ) ≤ (#S_mid : ℝ) + (#R_W : ℝ) + (#R_Z : ℝ) := by
      exact_mod_cast hsdiff_nat
    have hlow_P := (abs_le.mp ((isBipartiteRegular_iff.mp hregXY)
      X' (hX'_def ▸ filter_subset _ S.X) Y' (hY'_def ▸ filter_subset _ S.Y))).1
    have hXYℓ_nn : 0 ≤ (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) :=
      div_nonneg (mul_nonneg hX0.le hY0.le) hℓ0.le
    have hX'Y'_prod :
        (49 / 256 : ℝ) * ζ ^ 2 * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) ≤
          1 / (ℓ : ℝ) * (#X' : ℝ) * (#Y' : ℝ) := by
      have hprod := mul_le_mul hX'_card hY'_card
        (mul_nonneg (mul_nonneg (by norm_num) hζ0.le) hY0.le)
        (Nat.cast_nonneg #X')
      have hdiv := mul_le_mul_of_nonneg_left hprod (div_nonneg zero_le_one hℓ0.le)
      linarith [show 1 / (ℓ : ℝ) *
            (((7 / 16 : ℝ) * ζ * (#S.X : ℝ)) * ((7 / 16 : ℝ) * ζ * (#S.Y : ℝ))) =
          (49 / 256 : ℝ) * ζ ^ 2 * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) by ring,
        show 1 / (ℓ : ℝ) * ((#X' : ℝ) * (#Y' : ℝ)) = 1 / (ℓ : ℝ) * (#X' : ℝ) * (#Y' : ℝ) by ring]
    have hε_XY : ε * (#S.X : ℝ) * (#S.Y : ℝ) ≤
        (1 / 256 : ℝ) * ζ ^ 2 * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hεℓ hXYℓ_nn
      have hne : (ℓ : ℝ) ≠ 0 := hℓ0.ne'
      rw [show (ε * (ℓ : ℝ)) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) =
        ε * (#S.X : ℝ) * (#S.Y : ℝ) by field_simp] at h1
      linarith [show (ζ ^ 2 / 256) * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) =
        (1 / 256 : ℝ) * ζ ^ 2 * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) by ring]
    linarith [show (1 / 96 : ℝ) * ζ ^ 2 * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) =
        (1 / 96 : ℝ) * ζ ^ 2 * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) by ring,
      show (1 / 6 : ℝ) * ζ ^ 2 * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ) =
        (1 / 6 : ℝ) * ζ ^ 2 * ((#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) by ring]
  -- Count tight-path quadruples via sum_card_image_le_of_disjoint
  obtain ⟨WZ_ext, hWZ_def⟩ : ∃ f : V × V → Finset (V × V), f = fun q ↦
      (S.W.filter fun w ↦ Q.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges) ×ˢ
        (S.Z.filter fun z ↦ Q.Adj q.2 z ∧ ({q.1, q.2, z} : Finset V) ∈ H.edges) := ⟨_, rfl⟩
  obtain ⟨Target, hT_def⟩ : ∃ s, s = (S.W ×ˢ S.X ×ˢ S.Y ×ˢ S.Z).filter fun q ↦
      Q.Adj q.1 q.2.1 ∧ S.P.Adj q.2.1 q.2.2.1 ∧ Q.Adj q.2.2.1 q.2.2.2 ∧
        IsTightPath H q.1 q.2.1 q.2.2.1 q.2.2.2 := ⟨_, rfl⟩
  have hT_eq : @Finset.filter (V × V × V × V) (fun q ↦
      Q.Adj q.1 q.2.1 ∧ S.P.Adj q.2.1 q.2.2.1 ∧ Q.Adj q.2.2.1 q.2.2.2 ∧
        IsTightPath H q.1 q.2.1 q.2.2.1 q.2.2.2)
      (fun _ ↦ Classical.propDecidable _) (S.W ×ˢ S.X ×ˢ S.Y ×ˢ S.Z) = Target := by
    rw [hT_def]; congr!
  rw [hT_eq]
  have hbi_card : ∑ q ∈ S_mid, #(WZ_ext q) ≤ #Target :=
    sum_card_image_le_of_disjoint (fun q wz ↦ (wz.1, q.1, q.2, wz.2))
      (fun ⟨x, y⟩ hq ⟨w, z⟩ hwz ↦ by
        rw [hSm_def, mem_sdiff, mem_filter, mem_product] at hq
        have hwz' : (w, z) ∈ WZ_ext (x, y) := hwz
        rw [hWZ_def, mem_product, mem_filter, mem_filter] at hwz'
        rw [hT_def, mem_filter]
        exact ⟨mem_product.mpr ⟨hwz'.1.1, mem_product.mpr
          ⟨(hX'_def ▸ filter_subset _ S.X) hq.1.1.1,
            mem_product.mpr ⟨(hY'_def ▸ filter_subset _ S.Y) hq.1.1.2, hwz'.2.1⟩⟩⟩,
          hwz'.1.2.1, hq.1.2, hwz'.2.2.1, isTightPath_iff.mpr ⟨hwz'.1.2.2, hwz'.2.2.2⟩⟩)
      (fun _ _ ⟨w₁, z₁⟩ ⟨w₂, z₂⟩ h ↦
        Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2)
      (fun _ _ _ _ hne _ _ hEq ↦ hne (Prod.ext
        (Prod.mk.inj (Prod.mk.inj hEq).2).1
        (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).1))
  have hW_factor_nn : 0 ≤ (7 / 16 : ℝ) * d * p * ζ * (#S.W : ℝ) / (ℓ : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0.le) hp0.le)
      hζ0.le) hW0.le) hℓ0.le
  have hZ_factor_nn : 0 ≤ (7 / 16 : ℝ) * d * p * ζ * (#S.Z : ℝ) / (ℓ : ℝ) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0.le) hp0.le)
      hζ0.le) hZ0.le) hℓ0.le
  have hWZ_ge : ∀ q ∈ S_mid,
      ((7 / 16 : ℝ) * d * p * ζ * (#S.W : ℝ) / (ℓ : ℝ)) *
        ((7 / 16 : ℝ) * d * p * ζ * (#S.Z : ℝ) / (ℓ : ℝ)) ≤ (#(WZ_ext q) : ℝ) := by
    intro q hq
    rw [hSm_def, mem_sdiff, mem_union, mem_filter, mem_product] at hq
    rcases hq with ⟨⟨⟨hxX', hyY'⟩, hxy⟩, hq_not⟩
    push Not at hq_not
    have hW_ge : (7 / 16 : ℝ) * d * p * ζ * (#S.W : ℝ) / (ℓ : ℝ) ≤
        (#(S.W.filter fun w ↦ Q.Adj w q.1 ∧ ({w, q.1, q.2} : Finset V) ∈ H.edges) : ℝ) := by
      by_contra! hlt
      exact hq_not.1 (hRW_def ▸ mem_filter.mpr
        ⟨mem_product.mpr ⟨hxX', (hY'_def ▸ filter_subset _ S.Y) hyY'⟩, hxy, hlt⟩)
    have hZ_ge : (7 / 16 : ℝ) * d * p * ζ * (#S.Z : ℝ) / (ℓ : ℝ) ≤
        (#(S.Z.filter fun z ↦ Q.Adj q.2 z ∧ ({q.1, q.2, z} : Finset V) ∈ H.edges) : ℝ) := by
      by_contra! hlt
      exact hq_not.2 (hRZ_def ▸ mem_filter.mpr
        ⟨mem_product.mpr ⟨(hX'_def ▸ filter_subset _ S.X) hxX', hyY'⟩, hxy, hlt⟩)
    rw [congrFun hWZ_def q, card_product, Nat.cast_mul]
    exact mul_le_mul hW_ge hZ_ge hZ_factor_nn (Nat.cast_nonneg _)
  have hconst_le : (1 / 32 : ℝ) ≤ (1 / 6 : ℝ) * (7 / 16 : ℝ) * (7 / 16 : ℝ) := by norm_num
  have hbase_nn : 0 ≤ ζ ^ 4 * d ^ 2 * p ^ 2 *
      (#S.W : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ) ^ 3 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hζ0.le 4) (sq_nonneg d)) (sq_nonneg p))
      hW0.le) hX0.le) hY0.le) hZ0.le) (pow_nonneg hℓ0.le 3)
  calc
    θ * p ^ 2 * (#S.W : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) * (#S.Z : ℝ)
      = (1 / 32 : ℝ) * (ζ ^ 4 * d ^ 2 * p ^ 2 *
          (#S.W : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ) ^ 3) := by
        rw [hθ]; ring
    _ ≤ ((1 / 6 : ℝ) * (7 / 16 : ℝ) * (7 / 16 : ℝ)) * (ζ ^ 4 * d ^ 2 * p ^ 2 *
          (#S.W : ℝ) * (#S.X : ℝ) * (#S.Y : ℝ) * (#S.Z : ℝ) / (ℓ : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hconst_le hbase_nn
    _ = ((1 / 6 : ℝ) * ζ ^ 2 * (#S.X : ℝ) * (#S.Y : ℝ) / (ℓ : ℝ)) *
          (((7 / 16 : ℝ) * d * p * ζ * (#S.W : ℝ) / (ℓ : ℝ)) *
            ((7 / 16 : ℝ) * d * p * ζ * (#S.Z : ℝ) / (ℓ : ℝ))) := by ring
    _ ≤ (#S_mid : ℝ) *
          (((7 / 16 : ℝ) * d * p * ζ * (#S.W : ℝ) / (ℓ : ℝ)) *
            ((7 / 16 : ℝ) * d * p * ζ * (#S.Z : ℝ) / (ℓ : ℝ))) :=
        mul_le_mul_of_nonneg_right hS_mid_card (mul_nonneg hW_factor_nn hZ_factor_nn)
    _ = ∑ _q ∈ S_mid,
          (((7 / 16 : ℝ) * d * p * ζ * (#S.W : ℝ) / (ℓ : ℝ)) *
            ((7 / 16 : ℝ) * d * p * ζ * (#S.Z : ℝ) / (ℓ : ℝ))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ S_mid, (#(WZ_ext q) : ℝ) := sum_le_sum hWZ_ge
    _ ≤ (#Target : ℝ) := by exact_mod_cast hbi_card

end TightPathBridge

end Papers.arxiv_2608_24740
