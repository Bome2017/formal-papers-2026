module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Saraswati Girish Nanoti, "On
   Eternal Connected Vertex Cover", arXiv:2609.39103, https://arxiv.org/abs/2609.39103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Eternal Connected Vertex Cover: Definitions and General Bounds

Core definitions, game-theoretic characterizations, guard-movement combinators, and introductory
bounds for connected vertex covers and the eternal connected vertex cover game on simple graphs,
formalized under standard Lean axioms.

Given a simple graph `G` on vertex type `V`:
- A vertex subset `S : Set V` is a *connected vertex cover* (`IsConnectedVertexCover G S`) if `S`
  covers every edge of `G` and the induced subgraph `G.induce S` is connected. Its minimum finite
  cardinality is `cvc G`.
- A *legal guard move* (`IsLegalGuardMove G e S T`) across an attacked edge `e ∈ G.edgeSet` is a
  bijection `f : ↥S ≃ ↥T` under which each guard either stays at its vertex or moves to an adjacent
  vertex, and at least one guard traverses `e`.
- An initial configuration `S₀ : Set V` is *eternally winning* (`IsEternallyWinning G S₀`) if the
  defender has a history-dependent strategy maintaining a connected induced subgraph and responding
  to every edge attack by a legal guard move. Every eternally winning configuration is proved to be
  a connected vertex cover, and eternal winning is equivalent to membership in an invariant family
  closed under legal guard responses to all edge attacks. The minimum finite cardinality of an
  eternally winning configuration is `ecvc G`.

## Main declarations

- **Connected vertex covers and minimum size**:
  `Papers.arxiv_2609_39103.IsConnectedVertexCover`,
  `Papers.arxiv_2609_39103.IsMinConnectedVertexCover`,
  `Papers.arxiv_2609_39103.cvc`,
  `Papers.arxiv_2609_39103.exists_isMinConnectedVertexCover_ncard_eq_cvc`,
  `Papers.arxiv_2609_39103.isMinConnectedVertexCover_iff_ncard_eq_cvc`,
  `Papers.arxiv_2609_39103.cvc_pos`,
  `Papers.arxiv_2609_39103.cvc_le_natCard_sub_one`,
  `Papers.arxiv_2609_39103.Iso.cvc_eq`.
- **Eternal connected vertex cover game and combinators**:
  `Papers.arxiv_2609_39103.IsGuardShift`,
  `Papers.arxiv_2609_39103.IsLegalGuardMove`,
  `Papers.arxiv_2609_39103.IsLegalGuardMove.ncard_inter_le`,
  `Papers.arxiv_2609_39103.isLegalGuardMove_self_of_mem_of_mem`,
  `Papers.arxiv_2609_39103.isLegalGuardMove_insert_diff_of_isPath`,
  `Papers.arxiv_2609_39103.IsEternallyWinning`,
  `Papers.arxiv_2609_39103.IsEternallyWinning.isConnectedVertexCover`,
  `Papers.arxiv_2609_39103.isEternallyWinning_iff_exists_invariant`,
  `Papers.arxiv_2609_39103.isEternallyWinning_of_invariant_cvc`,
  `Papers.arxiv_2609_39103.IsEternallyWinning.exists_play_for_sequence`,
  `Papers.arxiv_2609_39103.not_isEternallyWinning_of_no_response`,
  `Papers.arxiv_2609_39103.not_isEternallyWinning_of_two_step_trap`,
  `Papers.arxiv_2609_39103.ecvc`,
  `Papers.arxiv_2609_39103.Iso.ecvc_eq`.
- **General bounds and necessary conditions**:
  `Papers.arxiv_2609_39103.cvc_le_ecvc`,
  `Papers.arxiv_2609_39103.ecvc_le_cvc_add_one`,
  `Papers.arxiv_2609_39103.cvc_le_ecvc_and_ecvc_le_cvc_add_one`,
  `Papers.arxiv_2609_39103.exists_isMinConnectedVertexCover_mem_of_ecvc_eq_cvc`,
  `Papers.arxiv_2609_39103.not_mem_isMinConnectedVertexCover_of_degree_one`,
  `Papers.arxiv_2609_39103.ecvc_eq_cvc_add_one_of_degree_one`,
  `Papers.arxiv_2609_39103.cvc_top`,
  `Papers.arxiv_2609_39103.ecvc_top`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (lines 42–88):
- Lines 43–46: `IsConnectedVertexCover`, `IsMinConnectedVertexCover`, `cvc`.
- Lines 54–58: `IsLegalGuardMove`, `IsEternallyWinning`,
  `IsEternallyWinning.isConnectedVertexCover`, `ecvc`.
- Lines 65–71: `cvc_le_ecvc`, `ecvc_le_cvc_add_one`, `cvc_le_ecvc_and_ecvc_le_cvc_add_one`.
- Lines 77–81: `exists_isMinConnectedVertexCover_mem_of_ecvc_eq_cvc`.
- Line 87: `not_mem_isMinConnectedVertexCover_of_degree_one`, `ecvc_eq_cvc_add_one_of_degree_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39103

/-! ### 1. Induced Subgraph Connectivity Helpers -/

private def induceUnivIso {V : Type*} (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := Iff.rfl

private def isoInducePreimage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (S : Set W) : G.induce (φ ⁻¹' S) ≃g H.induce S where
  toFun x := ⟨φ x.1, x.2⟩
  invFun y := ⟨φ.symm y.1, by simp [y.2]⟩
  left_inv x := Subtype.ext (φ.left_inv x.1)
  right_inv y := Subtype.ext (φ.right_inv y.1)
  map_rel_iff' := φ.map_rel_iff

private theorem connected_induce_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {S : Set V} : (H.induce (φ '' S)).Connected ↔ (G.induce S).Connected := by
  rw [φ.image_eq_preimage_symm]
  exact (isoInducePreimage φ.symm S).connected_iff

/-- If a proper nonempty subset `S' ⊆ S` has no edges in `G` to `S \ S'`, then `G.induce S` is
disconnected. -/
theorem not_connected_induce_of_closed_subset {V : Type*} {G : SimpleGraph V} {S S' : Set V}
    (hsub : S' ⊆ S) (hne : S'.Nonempty) (hdiff : (S \ S').Nonempty)
    (hclosed : ∀ u ∈ S', ∀ v ∈ S, G.Adj u v → v ∈ S') :
    ¬(G.induce S).Connected := by
  intro hconn
  obtain ⟨u, hu'⟩ := hne
  obtain ⟨v, hvS, hvNot⟩ := hdiff
  obtain ⟨p⟩ := hconn ⟨u, hsub hu'⟩ ⟨v, hvS⟩
  have hmem : ∀ {x y : ↥S} (q : (G.induce S).Walk x y), x.1 ∈ S' → y.1 ∈ S' := by
    intro x y q hx
    induction q with
    | nil => exact hx
    | @cons a b c hab _ ih => exact ih (hclosed a.1 hx b.1 b.2 hab)
  exact hvNot (hmem p hu')

/-- If `C ⊆ S` induces a connected subgraph and every vertex of `S` can reach some vertex of `C`
inside `G.induce S`, then `G.induce S` is connected. -/
theorem connected_induce_of_core {V : Type*} {G : SimpleGraph V} {C S : Set V}
    (hCS : C ⊆ S) (hC : (G.induce C).Connected)
    (hreach : ∀ x : ↥S, ∃ y : ↥C, (G.induce S).Reachable x ⟨y.1, hCS y.2⟩) :
    (G.induce S).Connected := by
  obtain ⟨c₀⟩ := hC.nonempty
  let emb : G.induce C →g G.induce S :=
    { toFun := fun y ↦ ⟨y.1, hCS y.2⟩
      map_rel' := fun h ↦ h }
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨emb c₀, fun x ↦ ?_⟩
  obtain ⟨y, hxy⟩ := hreach x
  exact ((hC c₀ y).map emb).trans hxy.symm

/-! ### 2. Connected Vertex Covers and `cvc` -/

/-- A subset `S` of vertices of a simple graph `G` is a connected vertex cover if `S` covers every
edge of `G` and the induced subgraph `G.induce S` is connected. -/
def IsConnectedVertexCover {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsVertexCover S ∧ (G.induce S).Connected

theorem isConnectedVertexCover_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsConnectedVertexCover G S = (G.IsVertexCover S ∧ (G.induce S).Connected) :=
  rfl

@[simp, grind =]
theorem isConnectedVertexCover_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsConnectedVertexCover G S ↔ G.IsVertexCover S ∧ (G.induce S).Connected :=
  Iff.rfl

theorem IsConnectedVertexCover.isVertexCover {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : IsConnectedVertexCover G S) : G.IsVertexCover S :=
  h.1

theorem IsConnectedVertexCover.connected {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : IsConnectedVertexCover G S) : (G.induce S).Connected :=
  h.2

theorem IsConnectedVertexCover.nonempty {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : IsConnectedVertexCover G S) : S.Nonempty :=
  Set.nonempty_coe_sort.mp h.2.nonempty

theorem isConnectedVertexCover_univ {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) :
    IsConnectedVertexCover G Set.univ :=
  ⟨SimpleGraph.isVertexCover_univ, (induceUnivIso G).connected_iff.mpr hconn⟩

/-- Adding a vertex adjacent to an existing vertex of a connected vertex cover yields a connected
vertex cover. -/
theorem IsConnectedVertexCover.insert_of_adj {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (hS : IsConnectedVertexCover G S) (hu : u ∈ S) (hadj : G.Adj u v) :
    IsConnectedVertexCover G (insert v S) := by
  refine ⟨hS.isVertexCover.subset (Set.subset_insert v S), ?_⟩
  refine connected_induce_of_core (Set.subset_insert v S) hS.connected ?_
  rintro ⟨x, rfl | hxS⟩
  · refine ⟨⟨u, hu⟩, SimpleGraph.Adj.reachable ?_⟩
    exact hadj.symm
  · exact ⟨⟨x, hxS⟩, SimpleGraph.Reachable.rfl⟩

theorem not_isConnectedVertexCover_of_closed_subset {V : Type*} {G : SimpleGraph V} {S S' : Set V}
    (hsub : S' ⊆ S) (hne : S'.Nonempty) (hdiff : (S \ S').Nonempty)
    (hclosed : ∀ u ∈ S', ∀ v ∈ S, G.Adj u v → v ∈ S') :
    ¬IsConnectedVertexCover G S :=
  fun h ↦ not_connected_induce_of_closed_subset hsub hne hdiff hclosed h.connected

theorem Iso.isConnectedVertexCover_preimage_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {S : Set W} :
    IsConnectedVertexCover G (φ ⁻¹' S) ↔ IsConnectedVertexCover H S := by
  rw [isConnectedVertexCover_iff, isConnectedVertexCover_iff,
    SimpleGraph.isVertexCover_preimage_iso φ, (isoInducePreimage φ S).connected_iff]

theorem Iso.isConnectedVertexCover_image_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {S : Set V} :
    IsConnectedVertexCover H (φ '' S) ↔ IsConnectedVertexCover G S := by
  rw [isConnectedVertexCover_iff, isConnectedVertexCover_iff,
    SimpleGraph.isVertexCover_image_iso φ, connected_induce_image_iff φ]

/-- A subset `S` is a minimum connected vertex cover of `G` if it is a connected vertex cover of
minimum extended cardinality among all connected vertex covers of `G`. -/
def IsMinConnectedVertexCover {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  IsConnectedVertexCover G S ∧ ∀ T : Set V, IsConnectedVertexCover G T → S.encard ≤ T.encard

theorem isMinConnectedVertexCover_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsMinConnectedVertexCover G S =
      (IsConnectedVertexCover G S ∧
        ∀ T : Set V, IsConnectedVertexCover G T → S.encard ≤ T.encard) :=
  rfl

theorem isMinConnectedVertexCover_iff {V : Type*} {G : SimpleGraph V} {S : Set V} :
    IsMinConnectedVertexCover G S ↔
      IsConnectedVertexCover G S ∧
        ∀ T : Set V, IsConnectedVertexCover G T → S.encard ≤ T.encard :=
  Iff.rfl

theorem IsMinConnectedVertexCover.isConnectedVertexCover {V : Type*} {G : SimpleGraph V}
    {S : Set V} (h : IsMinConnectedVertexCover G S) : IsConnectedVertexCover G S :=
  h.1

theorem IsMinConnectedVertexCover.encard_le {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (h : IsMinConnectedVertexCover G S) (hT : IsConnectedVertexCover G T) :
    S.encard ≤ T.encard :=
  h.2 T hT

theorem Iso.isMinConnectedVertexCover_preimage_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {S : Set W} :
    IsMinConnectedVertexCover G (φ ⁻¹' S) ↔ IsMinConnectedVertexCover H S := by
  have henc : ∀ A : Set W, (φ ⁻¹' A).encard = A.encard := fun A ↦ by
    have hEq : φ ⁻¹' A = φ.symm '' A := by
      ext x
      exact ⟨fun hx ↦ ⟨φ x, hx, φ.left_inv x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [hEq, φ.symm.injective.encard_image]
  refine ⟨fun ⟨hc, hmin⟩ ↦ ⟨(Iso.isConnectedVertexCover_preimage_iff φ).mp hc, fun T hT ↦ ?_⟩,
    fun ⟨hc, hmin⟩ ↦ ⟨(Iso.isConnectedVertexCover_preimage_iff φ).mpr hc, fun T hT ↦ ?_⟩⟩
  · have hle := hmin (φ ⁻¹' T) ((Iso.isConnectedVertexCover_preimage_iff φ).mpr hT)
    rwa [henc S, henc T] at hle
  · have himg : IsConnectedVertexCover H (φ '' T) :=
      (Iso.isConnectedVertexCover_image_iff φ).mpr hT
    have hle := hmin (φ '' T) himg
    rw [henc S]
    rwa [φ.injective.encard_image] at hle

theorem Iso.isMinConnectedVertexCover_image_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {S : Set V} :
    IsMinConnectedVertexCover H (φ '' S) ↔ IsMinConnectedVertexCover G S := by
  rw [φ.image_eq_preimage_symm]
  exact Iso.isMinConnectedVertexCover_preimage_iff φ.symm

/-- The connected vertex cover number $\mathrm{cvc}(G)$: the minimum cardinality of a finite
connected vertex cover of `G`. -/
noncomputable def cvc {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsConnectedVertexCover G S}

theorem cvc_def {V : Type*} (G : SimpleGraph V) :
    cvc G = sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsConnectedVertexCover G S} :=
  rfl

theorem IsConnectedVertexCover.cvc_le_ncard {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsConnectedVertexCover G S) (hfin : S.Finite := by toFinite_tac) :
    cvc G ≤ S.ncard :=
  Nat.sInf_le ⟨S, hfin, rfl, hS⟩

theorem exists_isConnectedVertexCover_ncard_eq_cvc {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ S : Set V, IsConnectedVertexCover G S ∧ S.ncard = cvc G := by
  have hne : {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsConnectedVertexCover G S}.Nonempty :=
    ⟨Set.univ.ncard, Set.univ, Set.univ.toFinite, rfl, isConnectedVertexCover_univ hconn⟩
  obtain ⟨S, _, hcard, hS⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, hcard⟩

theorem le_cvc_iff {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ} :
    k ≤ cvc G ↔ ∀ S : Set V, IsConnectedVertexCover G S → k ≤ S.ncard := by
  refine ⟨fun hk S hS ↦ hk.trans hS.cvc_le_ncard, fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_isConnectedVertexCover_ncard_eq_cvc hconn
  exact hcard ▸ h S hS

theorem cvc_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ} :
    cvc G ≤ k ↔ ∃ S : Set V, IsConnectedVertexCover G S ∧ S.ncard ≤ k := by
  refine ⟨fun hk ↦ ?_, fun ⟨S, hS, hSk⟩ ↦ hS.cvc_le_ncard.trans hSk⟩
  obtain ⟨S, hS, hcard⟩ := exists_isConnectedVertexCover_ncard_eq_cvc hconn
  exact ⟨S, hS, hcard.le.trans hk⟩

theorem isMinConnectedVertexCover_iff_ncard_eq_cvc {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {S : Set V} :
    IsMinConnectedVertexCover G S ↔ IsConnectedVertexCover G S ∧ S.ncard = cvc G := by
  refine ⟨fun ⟨hScvc, hmin⟩ ↦ ⟨hScvc, le_antisymm ?_ hScvc.cvc_le_ncard⟩,
    fun ⟨hScvc, hcard⟩ ↦ ⟨hScvc, fun T hT ↦ ?_⟩⟩
  · obtain ⟨T, hT, hTcard⟩ := exists_isConnectedVertexCover_ncard_eq_cvc hconn
    have hle := hmin T hT
    rw [← S.toFinite.cast_ncard_eq, ← T.toFinite.cast_ncard_eq, Nat.cast_le] at hle
    exact hTcard ▸ hle
  · rw [← S.toFinite.cast_ncard_eq, ← T.toFinite.cast_ncard_eq, Nat.cast_le, hcard]
    exact hT.cvc_le_ncard

theorem IsMinConnectedVertexCover.ncard_eq_cvc {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : IsMinConnectedVertexCover G S) : S.ncard = cvc G := by
  refine le_antisymm ?_ hS.isConnectedVertexCover.cvc_le_ncard
  have hne : {k : ℕ | ∃ T : Set V, T.Finite ∧ T.ncard = k ∧ IsConnectedVertexCover G T}.Nonempty :=
    ⟨S.ncard, S, S.toFinite, rfl, hS.isConnectedVertexCover⟩
  obtain ⟨T, _, hTcard, hT⟩ := Nat.sInf_mem hne
  change T.ncard = cvc G at hTcard
  have hle := hS.encard_le hT
  rw [← S.toFinite.cast_ncard_eq, ← T.toFinite.cast_ncard_eq, Nat.cast_le, hTcard] at hle
  exact hle

theorem exists_isMinConnectedVertexCover_ncard_eq_cvc {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ S : Set V, IsMinConnectedVertexCover G S ∧ S.ncard = cvc G := by
  obtain ⟨S, hS, hcard⟩ := exists_isConnectedVertexCover_ncard_eq_cvc hconn
  exact ⟨S, (isMinConnectedVertexCover_iff_ncard_eq_cvc hconn).mpr ⟨hS, hcard⟩, hcard⟩

theorem cvc_pos {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    1 ≤ cvc G := by
  rw [le_cvc_iff hconn]
  intro S hS
  exact Nat.succ_le_of_lt ((Set.ncard_pos S.toFinite).mpr hS.nonempty)

theorem cvc_le_natCard_sub_one {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Nat.card V) :
    cvc G ≤ Nat.card V - 1 := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hvconn⟩ := hconn.exists_connected_induce_compl_singleton_of_finite_nontrivial
  have hvc : G.IsVertexCover ({v}ᶜ : Set V) := by
    rw [SimpleGraph.isVertexCover_compl]
    exact Set.subsingleton_singleton.pairwise _
  have hcvc : IsConnectedVertexCover G ({v}ᶜ : Set V) := ⟨hvc, hvconn⟩
  have hle : cvc G ≤ ({v}ᶜ : Set V).ncard := hcvc.cvc_le_ncard
  have hcompl : ({v}ᶜ : Set V) = Set.univ \ {v} := Set.compl_eq_univ_sdiff {v}
  rw [hcompl, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v), Set.ncard_univ] at hle
  exact hle

theorem Iso.cvc_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    cvc G = cvc H := by
  unfold cvc
  congr 1
  ext k
  refine ⟨fun ⟨S, hfin, hcard, hS⟩ ↦ ?_, fun ⟨T, hfin, hcard, hT⟩ ↦ ?_⟩
  · refine ⟨φ '' S, hfin.image φ, ?_, (Iso.isConnectedVertexCover_image_iff φ).mpr hS⟩
    rwa [Set.ncard_image_of_injective S φ.injective]
  · refine ⟨φ.symm '' T, hfin.image φ.symm, ?_,
      (Iso.isConnectedVertexCover_image_iff φ.symm).mpr hT⟩
    rwa [Set.ncard_image_of_injective T φ.symm.injective]

/-! ### 3. Guard Shifts and Legal Guard Moves -/

/-- A simultaneous one-step guard shift on `G` from `S` to `T` is a bijection `f : ↥S ≃ ↥T` under
which every guard either stays at its vertex or moves to an adjacent vertex. -/
def IsGuardShift {V : Type*} (G : SimpleGraph V) (S T : Set V) : Prop :=
  ∃ f : ↥S ≃ ↥T, ∀ x : ↥S, (f x : V) = x.1 ∨ G.Adj x.1 (f x : V)

theorem isGuardShift_def {V : Type*} (G : SimpleGraph V) (S T : Set V) :
    IsGuardShift G S T = (∃ f : ↥S ≃ ↥T, ∀ x : ↥S, (f x : V) = x.1 ∨ G.Adj x.1 (f x : V)) :=
  rfl

theorem isGuardShift_iff {V : Type*} {G : SimpleGraph V} {S T : Set V} :
    IsGuardShift G S T ↔ ∃ f : ↥S ≃ ↥T, ∀ x : ↥S, (f x : V) = x.1 ∨ G.Adj x.1 (f x : V) :=
  Iff.rfl

theorem IsGuardShift.refl {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsGuardShift G S S :=
  ⟨Equiv.refl ↥S, fun _ ↦ Or.inl rfl⟩

theorem IsGuardShift.symm {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (h : IsGuardShift G S T) : IsGuardShift G T S := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, fun y ↦ ?_⟩
  rcases hf (f.symm y) with heq | hadj
  · rw [f.apply_symm_apply] at heq
    exact Or.inl heq.symm
  · rw [f.apply_symm_apply] at hadj
    exact Or.inr hadj.symm

/-- A simultaneous guard move on `G` responding to an attack on `e` from `S` to `T` is legal if
`e ∈ G.edgeSet` and there is a bijection `f : ↥S ≃ ↥T` moving each guard to itself or a neighbor
such that at least one guard traverses `e`. -/
def IsLegalGuardMove {V : Type*} (G : SimpleGraph V) (e : Sym2 V) (S T : Set V) : Prop :=
  e ∈ G.edgeSet ∧
    ∃ f : ↥S ≃ ↥T,
      (∀ x : ↥S, (f x : V) = x.1 ∨ G.Adj x.1 (f x : V)) ∧
      ∃ x : ↥S, s(x.1, (f x : V)) = e

theorem isLegalGuardMove_def {V : Type*} (G : SimpleGraph V) (e : Sym2 V) (S T : Set V) :
    IsLegalGuardMove G e S T =
      (e ∈ G.edgeSet ∧
        ∃ f : ↥S ≃ ↥T,
          (∀ x : ↥S, (f x : V) = x.1 ∨ G.Adj x.1 (f x : V)) ∧
          ∃ x : ↥S, s(x.1, (f x : V)) = e) :=
  rfl

theorem isLegalGuardMove_iff {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {S T : Set V} :
    IsLegalGuardMove G e S T ↔
      e ∈ G.edgeSet ∧
        ∃ f : ↥S ≃ ↥T,
          (∀ x : ↥S, (f x : V) = x.1 ∨ G.Adj x.1 (f x : V)) ∧
          ∃ x : ↥S, s(x.1, (f x : V)) = e :=
  Iff.rfl

theorem IsLegalGuardMove.mem_edgeSet {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {S T : Set V}
    (hm : IsLegalGuardMove G e S T) : e ∈ G.edgeSet :=
  hm.1

theorem IsLegalGuardMove.adj {V : Type*} {G : SimpleGraph V} {u v : V} {S T : Set V}
    (hm : IsLegalGuardMove G s(u, v) S T) : G.Adj u v :=
  hm.1

theorem IsLegalGuardMove.isGuardShift {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {S T : Set V}
    (hm : IsLegalGuardMove G e S T) : IsGuardShift G S T := by
  obtain ⟨_, f, hf, _⟩ := hm
  exact ⟨f, hf⟩

theorem IsLegalGuardMove.symm {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {S T : Set V}
    (hm : IsLegalGuardMove G e S T) : IsLegalGuardMove G e T S := by
  obtain ⟨he, f, hf, x, hx⟩ := hm
  refine ⟨he, f.symm, fun y ↦ ?_, f x, ?_⟩
  · rcases hf (f.symm y) with heq | hadj
    · rw [f.apply_symm_apply] at heq
      exact Or.inl heq.symm
    · rw [f.apply_symm_apply] at hadj
      exact Or.inr hadj.symm
  · rw [f.symm_apply_apply, Sym2.eq_swap, hx]

theorem isLegalGuardMove_comm {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {S T : Set V} :
    IsLegalGuardMove G e S T ↔ IsLegalGuardMove G e T S :=
  ⟨IsLegalGuardMove.symm, IsLegalGuardMove.symm⟩

theorem IsLegalGuardMove.encard_eq {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {S T : Set V}
    (hm : IsLegalGuardMove G e S T) : T.encard = S.encard := by
  obtain ⟨_, f, _, _⟩ := hm
  exact (Set.encard_congr f).symm

theorem IsLegalGuardMove.ncard_eq {V : Type*} {G : SimpleGraph V} {e : Sym2 V} {S T : Set V}
    (hm : IsLegalGuardMove G e S T) : T.ncard = S.ncard := by
  obtain ⟨_, f, _, _⟩ := hm
  simp only [Set.ncard_def]
  exact Nat.card_congr f.symm

theorem IsLegalGuardMove.not_disjoint_endpoints {V : Type*} {G : SimpleGraph V} {u v : V}
    {S T : Set V} (hm : IsLegalGuardMove G s(u, v) S T) : u ∈ S ∨ v ∈ S := by
  obtain ⟨_, f, _, x, hx⟩ := hm
  rcases Sym2.eq_iff.mp hx with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Or.inl x.2
  · exact Or.inr x.2

theorem IsLegalGuardMove.mem_right_of_notMem_left {V : Type*} {G : SimpleGraph V} {u v : V}
    {S T : Set V} (hm : IsLegalGuardMove G s(u, v) S T) (hv : v ∉ S) : v ∈ T := by
  obtain ⟨_, f, _, x, hx⟩ := hm
  rcases Sym2.eq_iff.mp hx with ⟨_, hfx⟩ | ⟨hxv, _⟩
  · exact hfx ▸ (f x).2
  · exact absurd (hxv ▸ x.2) hv

/-- Neighborhood-capacity bound: after one legal guard move from `S` to `T`, the number of guards
occupying `X` is at most the number of guards initially occupying `X` or a neighbor of `X`. -/
theorem IsLegalGuardMove.ncard_inter_le {V : Type*} [Finite V] {G : SimpleGraph V} {e : Sym2 V}
    {S T X : Set V} (hm : IsLegalGuardMove G e S T) :
    (T ∩ X).ncard ≤ (S ∩ (X ∪ {y : V | ∃ x ∈ X, G.Adj y x})).ncard := by
  obtain ⟨_, f, hf, _⟩ := hm
  let g : ↥(T ∩ X) → ↥(S ∩ (X ∪ {y : V | ∃ x ∈ X, G.Adj y x})) := fun z ↦
    ⟨(f.symm ⟨z.1, z.2.1⟩).1, (f.symm ⟨z.1, z.2.1⟩).2, by
      rcases hf (f.symm ⟨z.1, z.2.1⟩) with heq | hadj
      · rw [f.apply_symm_apply] at heq
        exact Or.inl (heq ▸ z.2.2)
      · rw [f.apply_symm_apply] at hadj
        exact Or.inr ⟨z.1, z.2.2, hadj⟩⟩
  have hginj : Function.Injective g := by
    intro z₁ z₂ hz
    have hz1 : (g z₁).1 = (g z₂).1 := congrArg Subtype.val hz
    have hsub : f.symm ⟨z₁.1, z₁.2.1⟩ = f.symm ⟨z₂.1, z₂.2.1⟩ := Subtype.ext hz1
    have hval : (⟨z₁.1, z₁.2.1⟩ : ↥T) = ⟨z₂.1, z₂.2.1⟩ := f.symm.injective hsub
    have hval1 : z₁.1 = z₂.1 := congrArg (Subtype.val : ↥T → V) hval
    exact Subtype.ext hval1
  simp only [Set.ncard_def]
  exact Nat.card_le_card_of_injective g hginj

/-- If every neighbor outside `X` of any vertex in `X` belongs to `B`, then after one legal guard
move from `S` to `T`, `(T ∩ X).ncard ≤ (S ∩ (X ∪ B)).ncard`. -/
theorem IsLegalGuardMove.ncard_inter_le_of_boundary {V : Type*} [Finite V] {G : SimpleGraph V}
    {e : Sym2 V} {S T X B : Set V} (hm : IsLegalGuardMove G e S T)
    (hB : ∀ y x, x ∈ X → y ∉ X → G.Adj y x → y ∈ B) :
    (T ∩ X).ncard ≤ (S ∩ (X ∪ B)).ncard := by
  refine hm.ncard_inter_le.trans (Set.ncard_le_ncard ?_)
  rintro y ⟨hyS, hyX | ⟨x, hxX, hadj⟩⟩
  · exact ⟨hyS, Or.inl hyX⟩
  · by_cases hyX : y ∈ X
    · exact ⟨hyS, Or.inl hyX⟩
    · exact ⟨hyS, Or.inr (hB y x hxX hyX hadj)⟩

/-- Swap move: when both endpoints of an edge `s(u, v)` are occupied in `S`, swapping the guards on
`u` and `v` while keeping all other guards fixed is a legal guard move preserving `S`. -/
theorem isLegalGuardMove_self_of_mem_of_mem {V : Type*} {G : SimpleGraph V} {u v : V} {S : Set V}
    (hadj : G.Adj u v) (hu : u ∈ S) (hv : v ∈ S) :
    IsLegalGuardMove G s(u, v) S S := by
  classical
  refine ⟨hadj, Equiv.swap ⟨u, hu⟩ ⟨v, hv⟩, fun x ↦ ?_, ⟨u, hu⟩, ?_⟩
  · by_cases hxu : x = ⟨u, hu⟩
    · subst hxu
      rw [Equiv.swap_apply_left]
      exact Or.inr hadj
    · by_cases hxv : x = ⟨v, hv⟩
      · subst hxv
        rw [Equiv.swap_apply_right]
        exact Or.inr hadj.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
        exact Or.inl rfl
  · rw [Equiv.swap_apply_left]

private noncomputable def extendEquivAt {V : Type*} {S T : Set V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ T) (e : ↥(S \ {a}) ≃ ↥(T \ {b})) : ↥S ≃ ↥T := by
  classical
  refine
    { toFun := fun x ↦
        if hx : x.1 = a then ⟨b, hb⟩
        else ⟨(e ⟨x.1, x.2, hx⟩).1, (e ⟨x.1, x.2, hx⟩).2.1⟩
      invFun := fun y ↦
        if hy : y.1 = b then ⟨a, ha⟩
        else ⟨(e.symm ⟨y.1, y.2, hy⟩).1, (e.symm ⟨y.1, y.2, hy⟩).2.1⟩
      left_inv := fun x ↦ ?_
      right_inv := fun y ↦ ?_ }
  · dsimp only
    split_ifs with hx h1 h2
    · exact Subtype.ext hx.symm
    · exact absurd rfl h1
    · exact absurd h2 (Set.notMem_singleton_iff.mp (e ⟨x.1, x.2, hx⟩).2.2)
    · apply Subtype.ext
      change (e.symm (e ⟨x.1, x.2, hx⟩)).1 = x.1
      rw [e.symm_apply_apply]
  · dsimp only
    split_ifs with hy h1 h2
    · exact Subtype.ext hy.symm
    · exact absurd rfl h1
    · exact absurd h2 (Set.notMem_singleton_iff.mp (e.symm ⟨y.1, y.2, hy⟩).2.2)
    · apply Subtype.ext
      change (e (e.symm ⟨y.1, y.2, hy⟩)).1 = y.1
      rw [e.apply_symm_apply]

private theorem extendEquivAt_apply_self {V : Type*} {S T : Set V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ T) (e : ↥(S \ {a}) ≃ ↥(T \ {b})) :
    (extendEquivAt ha hb e ⟨a, ha⟩ : V) = b := by
  simp [extendEquivAt]

private theorem extendEquivAt_apply_of_ne {V : Type*} {S T : Set V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ T) (e : ↥(S \ {a}) ≃ ↥(T \ {b})) {x : ↥S} (hx : x.1 ≠ a) :
    (extendEquivAt ha hb e x : V) = (e ⟨x.1, x.2, hx⟩ : V) := by
  simp [extendEquivAt, hx]

/-- Path-shift move: given a path `p : G.Walk z u` whose vertices all lie in `S` and an adjacent
unoccupied vertex `w ∉ S` (`G.Adj u w`), shifting each guard on `p` one step toward `u` and moving
the guard on `u` across `s(u, w)` to `w` (fixing `S \ {x | x ∈ p.support}`) is a legal guard move
from `S` to `insert w S \ {z}`. This covers both `z = u` (single step `u ↦ w`) and `z ≠ u`. -/
theorem isLegalGuardMove_insert_diff_of_isPath {V : Type*} {G : SimpleGraph V} {z u w : V}
    {S : Set V} (p : G.Walk z u) (hp : p.IsPath) (hsupp : ∀ x ∈ p.support, x ∈ S)
    (hadj : G.Adj u w) (hw : w ∉ S) :
    IsLegalGuardMove G s(u, w) S (insert w S \ {z}) := by
  induction p generalizing S with
  | nil =>
    rename_i u
    have huS : u ∈ S := hsupp u (SimpleGraph.Walk.start_mem_support .nil)
    have hwu : w ≠ u := fun h ↦ hw (h ▸ huS)
    have hwT : w ∈ insert w S \ {u} := ⟨Or.inl rfl, hwu⟩
    have hset : S \ {u} = (insert w S \ {u}) \ {w} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hxS, hxu⟩ ↦ ⟨⟨Or.inr hxS, hxu⟩, fun hxw ↦ hw (hxw ▸ hxS)⟩,
        fun ⟨⟨hxwS, hxu⟩, hxw⟩ ↦ ⟨hxwS.resolve_left hxw, hxu⟩⟩
    let f := extendEquivAt huS hwT (Set.equivOfEq hset)
    refine ⟨hadj, f, fun x ↦ ?_, ⟨u, huS⟩, ?_⟩
    · by_cases hxu : x.1 = u
      · have hxEq : x = ⟨u, huS⟩ := Subtype.ext hxu
        rw [hxEq, extendEquivAt_apply_self]
        exact Or.inr (hxu ▸ hadj)
      · rw [extendEquivAt_apply_of_ne huS hwT _ hxu]
        exact Or.inl rfl
    · rw [extendEquivAt_apply_self]
  | @cons z v u hzv q ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    obtain ⟨hq, hz_not_q⟩ := hp
    have hzS : z ∈ S := by
      apply hsupp z
      simp
    have hvS : v ∈ S := by
      apply hsupp v
      simp [q.start_mem_support]
    have hvz : v ≠ z := hzv.ne.symm
    have hsupp_q : ∀ x ∈ q.support, x ∈ S \ {z} := fun x hx ↦
      ⟨hsupp x (by simp [hx]), fun hxz ↦ hz_not_q (hxz ▸ hx)⟩
    have hw_not_Sz : w ∉ S \ {z} := fun h ↦ hw h.1
    obtain ⟨_, f₁, hf₁, x₀, hx₀⟩ := ih hq hsupp_q hadj hw_not_Sz
    have hvT : v ∈ insert w S \ {z} := ⟨Or.inr hvS, hvz⟩
    have hset : insert w (S \ {z}) \ {v} = (insert w S \ {z}) \ {v} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hx, hxv⟩ ↦ ⟨?_, hxv⟩, fun ⟨⟨hxwS, hxz⟩, hxv⟩ ↦ ⟨?_, hxv⟩⟩
      · rcases hx with rfl | ⟨hxS, hxz⟩
        · exact ⟨Or.inl rfl, fun h ↦ hw (h ▸ hzS)⟩
        · exact ⟨Or.inr hxS, hxz⟩
      · rcases hxwS with rfl | hxS
        · exact Or.inl rfl
        · exact Or.inr ⟨hxS, hxz⟩
    let f := extendEquivAt hzS hvT (f₁.trans (Set.equivOfEq hset))
    refine ⟨hadj, f, fun x ↦ ?_, ⟨x₀.1, x₀.2.1⟩, ?_⟩
    · by_cases hxz : x.1 = z
      · have hxEq : x = ⟨z, hzS⟩ := Subtype.ext hxz
        rw [hxEq, extendEquivAt_apply_self]
        exact Or.inr (hxz ▸ hzv)
      · rw [extendEquivAt_apply_of_ne hzS hvT _ hxz]
        exact hf₁ ⟨x.1, x.2, hxz⟩
    · rw [extendEquivAt_apply_of_ne hzS hvT _ (Set.notMem_singleton_iff.mp x₀.2.2)]
      exact hx₀

theorem isGuardShift_insert_diff_of_isPath {V : Type*} {G : SimpleGraph V} {z u w : V}
    {S : Set V} (p : G.Walk z u) (hp : p.IsPath) (hsupp : ∀ x ∈ p.support, x ∈ S)
    (hadj : G.Adj u w) (hw : w ∉ S) :
    IsGuardShift G S (insert w S \ {z}) :=
  (isLegalGuardMove_insert_diff_of_isPath p hp hsupp hadj hw).isGuardShift

private noncomputable def unionEquivOfDisjoint {V : Type*} {S₁ S₂ T₁ T₂ : Set V}
    (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂) (f₁ : ↥S₁ ≃ ↥T₁) (f₂ : ↥S₂ ≃ ↥T₂) :
    ↥(S₁ ∪ S₂) ≃ ↥(T₁ ∪ T₂) := by
  classical
  refine
    { toFun := fun x ↦
        if hx : x.1 ∈ S₁ then ⟨(f₁ ⟨x.1, hx⟩).1, Or.inl (f₁ ⟨x.1, hx⟩).2⟩
        else ⟨(f₂ ⟨x.1, x.2.resolve_left hx⟩).1, Or.inr (f₂ ⟨x.1, x.2.resolve_left hx⟩).2⟩
      invFun := fun y ↦
        if hy : y.1 ∈ T₁ then ⟨(f₁.symm ⟨y.1, hy⟩).1, Or.inl (f₁.symm ⟨y.1, hy⟩).2⟩
        else ⟨(f₂.symm ⟨y.1, y.2.resolve_left hy⟩).1, Or.inr (f₂.symm ⟨y.1, y.2.resolve_left hy⟩).2⟩
      left_inv := fun x ↦ ?_
      right_inv := fun y ↦ ?_ }
  · dsimp only
    split_ifs with hx h1 h2
    · apply Subtype.ext
      change (f₁.symm (f₁ ⟨x.1, hx⟩)).1 = x.1
      rw [f₁.symm_apply_apply]
    · exact absurd (f₁ ⟨x.1, hx⟩).2 h1
    · exact absurd h2 (Set.disjoint_left.mp hT.symm (f₂ ⟨x.1, x.2.resolve_left hx⟩).2)
    · apply Subtype.ext
      change (f₂.symm (f₂ ⟨x.1, x.2.resolve_left hx⟩)).1 = x.1
      rw [f₂.symm_apply_apply]
  · dsimp only
    split_ifs with hy h1 h2
    · apply Subtype.ext
      change (f₁ (f₁.symm ⟨y.1, hy⟩)).1 = y.1
      rw [f₁.apply_symm_apply]
    · exact absurd (f₁.symm ⟨y.1, hy⟩).2 h1
    · exact absurd h2 (Set.disjoint_left.mp hS.symm (f₂.symm ⟨y.1, y.2.resolve_left hy⟩).2)
    · apply Subtype.ext
      change (f₂ (f₂.symm ⟨y.1, y.2.resolve_left hy⟩)).1 = y.1
      rw [f₂.apply_symm_apply]

private theorem unionEquivOfDisjoint_apply_left {V : Type*} {S₁ S₂ T₁ T₂ : Set V}
    (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂) (f₁ : ↥S₁ ≃ ↥T₁) (f₂ : ↥S₂ ≃ ↥T₂)
    (x : ↥S₁) :
    (unionEquivOfDisjoint hS hT f₁ f₂ ⟨x.1, Or.inl x.2⟩ : V) = (f₁ x : V) := by
  simp [unionEquivOfDisjoint, x.2]

private theorem unionEquivOfDisjoint_apply_right {V : Type*} {S₁ S₂ T₁ T₂ : Set V}
    (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂) (f₁ : ↥S₁ ≃ ↥T₁) (f₂ : ↥S₂ ≃ ↥T₂)
    (x : ↥S₂) :
    (unionEquivOfDisjoint hS hT f₁ f₂ ⟨x.1, Or.inr x.2⟩ : V) = (f₂ x : V) := by
  have hx1 : x.1 ∉ S₁ := Set.disjoint_left.mp hS.symm x.2
  simp [unionEquivOfDisjoint, hx1]

theorem IsGuardShift.union {V : Type*} {G : SimpleGraph V} {S₁ S₂ T₁ T₂ : Set V}
    (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂)
    (h₁ : IsGuardShift G S₁ T₁) (h₂ : IsGuardShift G S₂ T₂) :
    IsGuardShift G (S₁ ∪ S₂) (T₁ ∪ T₂) := by
  obtain ⟨f₁, hf₁⟩ := h₁
  obtain ⟨f₂, hf₂⟩ := h₂
  refine ⟨unionEquivOfDisjoint hS hT f₁ f₂, ?_⟩
  rintro ⟨x, hx₁ | hx₂⟩
  · rw [unionEquivOfDisjoint_apply_left hS hT f₁ f₂ ⟨x, hx₁⟩]
    exact hf₁ ⟨x, hx₁⟩
  · rw [unionEquivOfDisjoint_apply_right hS hT f₁ f₂ ⟨x, hx₂⟩]
    exact hf₂ ⟨x, hx₂⟩

theorem IsLegalGuardMove.union_isGuardShift {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    {S₁ S₂ T₁ T₂ : Set V} (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂)
    (hm : IsLegalGuardMove G e S₁ T₁) (hs : IsGuardShift G S₂ T₂) :
    IsLegalGuardMove G e (S₁ ∪ S₂) (T₁ ∪ T₂) := by
  obtain ⟨he, f₁, hf₁, x₀, hx₀⟩ := hm
  obtain ⟨f₂, hf₂⟩ := hs
  refine ⟨he, unionEquivOfDisjoint hS hT f₁ f₂, ?_, ⟨x₀.1, Or.inl x₀.2⟩, ?_⟩
  · rintro ⟨x, hx₁ | hx₂⟩
    · rw [unionEquivOfDisjoint_apply_left hS hT f₁ f₂ ⟨x, hx₁⟩]
      exact hf₁ ⟨x, hx₁⟩
    · rw [unionEquivOfDisjoint_apply_right hS hT f₁ f₂ ⟨x, hx₂⟩]
      exact hf₂ ⟨x, hx₂⟩
  · rw [unionEquivOfDisjoint_apply_left hS hT f₁ f₂ x₀]
    exact hx₀

theorem Iso.isLegalGuardMove_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {e : Sym2 V} {S T : Set V} :
    IsLegalGuardMove H (e.map φ) (φ '' S) (φ '' T) ↔ IsLegalGuardMove G e S T := by
  have heEdge : e.map φ ∈ H.edgeSet ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | _ u v => exact φ.map_rel_iff
  refine ⟨fun ⟨he, f, hf, y, hy⟩ ↦ ?_, fun ⟨he, f, hf, x, hx⟩ ↦ ?_⟩
  · let eS : ↥S ≃ ↥(φ '' S) := Equiv.Set.image φ S φ.injective
    let eT : ↥T ≃ ↥(φ '' T) := Equiv.Set.image φ T φ.injective
    let g : ↥S ≃ ↥T := eS.trans (f.trans eT.symm)
    have hg_val : ∀ x : ↥S, φ (g x).1 = (f (eS x)).1 := fun x ↦ by
      change φ (eT.symm (f (eS x))).1 = (f (eS x)).1
      have h := congrArg Subtype.val (eT.apply_symm_apply (f (eS x)))
      exact h
    refine ⟨heEdge.mp he, g, fun x ↦ ?_, eS.symm y, ?_⟩
    · rcases hf (eS x) with heq | hadj
      · left
        apply φ.injective
        rw [hg_val x, heq]
        rfl
      · right
        rw [← φ.map_rel_iff, hg_val x]
        exact hadj
    · apply Sym2.map.injective φ.injective
      calc
        (s((eS.symm y).1, (g (eS.symm y)).1)).map φ
            = s(φ (eS.symm y).1, φ (g (eS.symm y)).1) := rfl
        _ = s(y.1, (f y).1) := by
          have hy1 : φ (eS.symm y).1 = y.1 :=
            congrArg Subtype.val (eS.apply_symm_apply y)
          rw [hg_val (eS.symm y), eS.apply_symm_apply, hy1]
        _ = e.map φ := hy
  · let eS : ↥S ≃ ↥(φ '' S) := Equiv.Set.image φ S φ.injective
    let eT : ↥T ≃ ↥(φ '' T) := Equiv.Set.image φ T φ.injective
    let g : ↥(φ '' S) ≃ ↥(φ '' T) := eS.symm.trans (f.trans eT)
    have hg_val : ∀ y : ↥(φ '' S), (g y : W) = φ (f (eS.symm y)).1 := fun _ ↦ rfl
    refine ⟨heEdge.mpr he, g, fun y ↦ ?_, eS x, ?_⟩
    · have hy1 : y.1 = φ (eS.symm y).1 :=
        (congrArg Subtype.val (eS.apply_symm_apply y)).symm
      rcases hf (eS.symm y) with heq | hadj
      · left
        rw [hg_val y, hy1, heq]
      · right
        rw [hg_val y, hy1]
        exact φ.map_rel_iff.mpr hadj
    · rw [hg_val (eS x), eS.symm_apply_apply]
      change (s(x.1, (f x).1)).map φ = e.map φ
      rw [hx]

/-! ### 4. Eternally Winning Configurations and `ecvc` -/

/-- An initial configuration `S₀ : Set V` is eternally winning in the eternal connected vertex
cover game on `G` if the defender has a strategy assigning to every finite sequence of edge attacks
a connected guard configuration, starting at `S₀` and responding to each attacked edge by a legal
guard move. -/
def IsEternallyWinning {V : Type*} (G : SimpleGraph V) (S₀ : Set V) : Prop :=
  ∃ strat : List {e : Sym2 V // e ∈ G.edgeSet} → Set V,
    strat [] = S₀ ∧
    (∀ es, (G.induce (strat es)).Connected) ∧
    ∀ es (e : {e : Sym2 V // e ∈ G.edgeSet}),
      IsLegalGuardMove G e.1 (strat es) (strat (es ++ [e]))

theorem isEternallyWinning_def {V : Type*} (G : SimpleGraph V) (S₀ : Set V) :
    IsEternallyWinning G S₀ =
      (∃ strat : List {e : Sym2 V // e ∈ G.edgeSet} → Set V,
        strat [] = S₀ ∧
        (∀ es, (G.induce (strat es)).Connected) ∧
        ∀ es (e : {e : Sym2 V // e ∈ G.edgeSet}),
          IsLegalGuardMove G e.1 (strat es) (strat (es ++ [e]))) :=
  rfl

private theorem strat_isConnectedVertexCover {V : Type*} {G : SimpleGraph V}
    {strat : List {e : Sym2 V // e ∈ G.edgeSet} → Set V}
    (hconn : ∀ es, (G.induce (strat es)).Connected)
    (hmove : ∀ es (e : {e : Sym2 V // e ∈ G.edgeSet}),
      IsLegalGuardMove G e.1 (strat es) (strat (es ++ [e])))
    (es : List {e : Sym2 V // e ∈ G.edgeSet}) :
    IsConnectedVertexCover G (strat es) := by
  refine ⟨fun u v hadj ↦ ?_, hconn es⟩
  exact (hmove es ⟨s(u, v), hadj⟩).not_disjoint_endpoints

private theorem strat_encard_eq {V : Type*} {G : SimpleGraph V}
    {strat : List {e : Sym2 V // e ∈ G.edgeSet} → Set V}
    (hmove : ∀ es (e : {e : Sym2 V // e ∈ G.edgeSet}),
      IsLegalGuardMove G e.1 (strat es) (strat (es ++ [e])))
    (es : List {e : Sym2 V // e ∈ G.edgeSet}) :
    (strat es).encard = (strat []).encard := by
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e ih => exact (hmove es e).encard_eq.trans ih

private theorem strat_ncard_eq {V : Type*} {G : SimpleGraph V}
    {strat : List {e : Sym2 V // e ∈ G.edgeSet} → Set V}
    (hmove : ∀ es (e : {e : Sym2 V // e ∈ G.edgeSet}),
      IsLegalGuardMove G e.1 (strat es) (strat (es ++ [e])))
    (es : List {e : Sym2 V // e ∈ G.edgeSet}) :
    (strat es).ncard = (strat []).ncard := by
  induction es using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e ih => exact (hmove es e).ncard_eq.trans ih

/-- Every eternally winning configuration is a connected vertex cover of `G`. -/
theorem IsEternallyWinning.isConnectedVertexCover {V : Type*} {G : SimpleGraph V} {S₀ : Set V}
    (h : IsEternallyWinning G S₀) : IsConnectedVertexCover G S₀ := by
  obtain ⟨strat, rfl, hconn, hmove⟩ := h
  exact strat_isConnectedVertexCover hconn hmove []

/-- From an eternally winning configuration `S₀`, every edge attack `e ∈ G.edgeSet` has a legal
guard move to an eternally winning configuration `S₁` of the same cardinality. -/
theorem IsEternallyWinning.exists_step {V : Type*} {G : SimpleGraph V} {S₀ : Set V} {e : Sym2 V}
    (h : IsEternallyWinning G S₀) (he : e ∈ G.edgeSet) :
    ∃ S₁ : Set V,
      IsEternallyWinning G S₁ ∧
      S₁.encard = S₀.encard ∧
      S₁.ncard = S₀.ncard ∧
      IsLegalGuardMove G e S₀ S₁ := by
  obtain ⟨strat, h0, hconn, hmove⟩ := h
  let e' : {a : Sym2 V // a ∈ G.edgeSet} := ⟨e, he⟩
  refine ⟨strat [e'], ?_, ?_, ?_, ?_⟩
  · refine ⟨fun es ↦ strat ([e'] ++ es), rfl, fun es ↦ hconn ([e'] ++ es), fun es a ↦ ?_⟩
    dsimp only
    rw [← List.append_assoc]
    exact hmove ([e'] ++ es) a
  · rw [strat_encard_eq hmove [e'], h0]
  · rw [strat_ncard_eq hmove [e'], h0]
  · simpa [h0] using hmove [] e'

/-- Coinductive characterization: `S₀` is eternally winning if and only if `S₀` belongs to a family
`W` of connected vertex sets closed under legal guard responses to every edge attack. -/
theorem isEternallyWinning_iff_exists_invariant {V : Type*} {G : SimpleGraph V} {S₀ : Set V} :
    IsEternallyWinning G S₀ ↔
      ∃ W : Set (Set V),
        S₀ ∈ W ∧
        ∀ S ∈ W, (G.induce S).Connected ∧ ∀ e ∈ G.edgeSet, ∃ T ∈ W, IsLegalGuardMove G e S T := by
  refine ⟨fun ⟨strat, h0, hconn, hmove⟩ ↦ ?_, fun ⟨W, hS₀, hW⟩ ↦ ?_⟩
  · refine ⟨Set.range strat, ⟨[], h0⟩, ?_⟩
    rintro _ ⟨es, rfl⟩
    exact ⟨hconn es, fun e he ↦ ⟨strat (es ++ [⟨e, he⟩]), ⟨es ++ [⟨e, he⟩], rfl⟩,
      hmove es ⟨e, he⟩⟩⟩
  · classical
    let step : {S : Set V // S ∈ W} → {e : Sym2 V // e ∈ G.edgeSet} → {S : Set V // S ∈ W} :=
      fun S e ↦
        ⟨((hW S.1 S.2).2 e.1 e.2).choose, ((hW S.1 S.2).2 e.1 e.2).choose_spec.1⟩
    let state : List {e : Sym2 V // e ∈ G.edgeSet} → {S : Set V // S ∈ W} :=
      List.foldl step ⟨S₀, hS₀⟩
    refine ⟨fun es ↦ (state es).1, rfl, fun es ↦ (hW (state es).1 (state es).2).1, fun es e ↦ ?_⟩
    change IsLegalGuardMove G e.1 (state es).1 (List.foldl step ⟨S₀, hS₀⟩ (es ++ [e])).1
    rw [List.foldl_append]
    exact ((hW (state es).1 (state es).2).2 e.1 e.2).choose_spec.2

/-- Variant invariant-family criterion in terms of connected vertex covers. -/
theorem isEternallyWinning_of_invariant_cvc {V : Type*} {G : SimpleGraph V} {S₀ : Set V}
    {W : Set (Set V)} (hS₀ : S₀ ∈ W)
    (hW : ∀ S ∈ W, IsConnectedVertexCover G S ∧
      ∀ e ∈ G.edgeSet, ∃ T ∈ W, IsLegalGuardMove G e S T) :
    IsEternallyWinning G S₀ :=
  isEternallyWinning_iff_exists_invariant.mpr
    ⟨W, hS₀, fun S hS ↦ ⟨(hW S hS).1.connected, (hW S hS).2⟩⟩

/-- Against any infinite sequence of edge attacks, an eternally winning configuration admits an
infinite sequence of connected vertex covers of constant cardinality linked by legal guard moves. -/
theorem IsEternallyWinning.exists_play_for_sequence {V : Type*} {G : SimpleGraph V} {S₀ : Set V}
    (h : IsEternallyWinning G S₀) (seq : ℕ → {e : Sym2 V // e ∈ G.edgeSet}) :
    ∃ play : ℕ → Set V,
      play 0 = S₀ ∧
      (∀ t, IsConnectedVertexCover G (play t) ∧ (play t).encard = S₀.encard) ∧
      ∀ t, IsLegalGuardMove G (seq t).1 (play t) (play (t + 1)) := by
  obtain ⟨strat, h0, hconn, hmove⟩ := h
  refine ⟨fun t ↦ strat ((List.range t).map seq), h0, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact ⟨strat_isConnectedVertexCover hconn hmove _,
      (strat_encard_eq hmove _).trans (h0 ▸ rfl)⟩
  · dsimp only
    rw [List.range_succ, List.map_append, List.map_singleton]
    exact hmove ((List.range t).map seq) (seq t)

/-- One-step attacker refutation: if some edge `e` admits no legal guard move from `S₀` to a
connected vertex cover of the same extended cardinality, then `S₀` is not eternally winning. -/
theorem not_isEternallyWinning_of_no_response {V : Type*} {G : SimpleGraph V} {S₀ : Set V}
    {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hno : ∀ T : Set V, IsConnectedVertexCover G T → T.encard = S₀.encard →
      ¬IsLegalGuardMove G e S₀ T) :
    ¬IsEternallyWinning G S₀ := by
  intro hwin
  obtain ⟨T, hTwin, henc, _, hm⟩ := hwin.exists_step he
  exact hno T hTwin.isConnectedVertexCover henc hm

/-- Finite-graph `ncard` version of `not_isEternallyWinning_of_no_response`. -/
theorem not_isEternallyWinning_of_no_response_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    {S₀ : Set V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hno : ∀ T : Set V, IsConnectedVertexCover G T → T.ncard = S₀.ncard →
      ¬IsLegalGuardMove G e S₀ T) :
    ¬IsEternallyWinning G S₀ := by
  refine not_isEternallyWinning_of_no_response he (fun T hT henc ↦ hno T hT ?_)
  rw [← T.toFinite.cast_ncard_eq, ← S₀.toFinite.cast_ncard_eq, Nat.cast_inj] at henc
  exact henc

/-- Two-step attacker refutation: if an initial edge attack `e₁` forces every legal connected
vertex cover response `S₁` into a position with an unanswerable second attack `e₂`, then `S₀` is
not eternally winning. -/
theorem not_isEternallyWinning_of_two_step_trap {V : Type*} {G : SimpleGraph V} {S₀ : Set V}
    (htrap : ∃ e₁ ∈ G.edgeSet,
      ∀ S₁ : Set V, IsConnectedVertexCover G S₁ → S₁.encard = S₀.encard →
        IsLegalGuardMove G e₁ S₀ S₁ →
        ∃ e₂ ∈ G.edgeSet, ∀ S₂ : Set V, IsConnectedVertexCover G S₂ → S₂.encard = S₁.encard →
          ¬IsLegalGuardMove G e₂ S₁ S₂) :
    ¬IsEternallyWinning G S₀ := by
  intro hwin
  obtain ⟨e₁, he₁, hstep₁⟩ := htrap
  obtain ⟨S₁, hS₁win, hS₁enc, _, hm₁⟩ := hwin.exists_step he₁
  obtain ⟨e₂, he₂, hno₂⟩ := hstep₁ S₁ hS₁win.isConnectedVertexCover hS₁enc hm₁
  exact not_isEternallyWinning_of_no_response he₂ hno₂ hS₁win

/-- Finite-graph `ncard` version of `not_isEternallyWinning_of_two_step_trap`. -/
theorem not_isEternallyWinning_of_two_step_trap_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    {S₀ : Set V}
    (htrap : ∃ e₁ ∈ G.edgeSet,
      ∀ S₁ : Set V, IsConnectedVertexCover G S₁ → S₁.ncard = S₀.ncard →
        IsLegalGuardMove G e₁ S₀ S₁ →
        ∃ e₂ ∈ G.edgeSet, ∀ S₂ : Set V, IsConnectedVertexCover G S₂ → S₂.ncard = S₁.ncard →
          ¬IsLegalGuardMove G e₂ S₁ S₂) :
    ¬IsEternallyWinning G S₀ := by
  refine not_isEternallyWinning_of_two_step_trap ?_
  obtain ⟨e₁, he₁, hstep₁⟩ := htrap
  refine ⟨e₁, he₁, fun S₁ hS₁ henc₁ hm₁ ↦ ?_⟩
  rw [← S₁.toFinite.cast_ncard_eq, ← S₀.toFinite.cast_ncard_eq, Nat.cast_inj] at henc₁
  obtain ⟨e₂, he₂, hno₂⟩ := hstep₁ S₁ hS₁ henc₁ hm₁
  refine ⟨e₂, he₂, fun S₂ hS₂ henc₂ ↦ hno₂ S₂ hS₂ ?_⟩
  rw [← S₂.toFinite.cast_ncard_eq, ← S₁.toFinite.cast_ncard_eq, Nat.cast_inj] at henc₂
  exact henc₂

theorem isEternallyWinning_univ {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) :
    IsEternallyWinning G Set.univ := by
  refine isEternallyWinning_of_invariant_cvc (W := {Set.univ}) rfl ?_
  rintro _ rfl
  refine ⟨isConnectedVertexCover_univ hconn, fun e he ↦ ⟨Set.univ, rfl, ?_⟩⟩
  induction e using Sym2.ind with
  | _ u v => exact isLegalGuardMove_self_of_mem_of_mem he trivial trivial

private theorem isEternallyWinning_image_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) {S₀ : Set V} (hS₀ : IsEternallyWinning G S₀) :
    IsEternallyWinning H (φ '' S₀) := by
  obtain ⟨W₀, hUW, hW⟩ := isEternallyWinning_iff_exists_invariant.mp hS₀
  refine isEternallyWinning_iff_exists_invariant.mpr
    ⟨(fun S ↦ φ '' S) '' W₀, ⟨S₀, hUW, rfl⟩, ?_⟩
  rintro _ ⟨S, hSW, rfl⟩
  refine ⟨(connected_induce_image_iff φ).mpr (hW S hSW).1, fun e he ↦ ?_⟩
  have he' : e.map φ.symm ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | _ u v => exact φ.symm.map_rel_iff.mpr he
  obtain ⟨T, hTW, hm⟩ := (hW S hSW).2 (e.map φ.symm) he'
  refine ⟨φ '' T, ⟨T, hTW, rfl⟩, ?_⟩
  have hm' := (Iso.isLegalGuardMove_image_iff φ).mpr hm
  have heMap : (e.map φ.symm).map φ = e := by
    induction e using Sym2.ind with
    | _ u v => simp
  rwa [heMap] at hm'

theorem Iso.isEternallyWinning_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {S₀ : Set V} :
    IsEternallyWinning H (φ '' S₀) ↔ IsEternallyWinning G S₀ := by
  refine ⟨fun h ↦ ?_, isEternallyWinning_image_of_iso φ⟩
  have h' := isEternallyWinning_image_of_iso φ.symm h
  have hEq : φ.symm '' (φ '' S₀) = S₀ := by
    ext x
    simp
  rwa [hEq] at h'

theorem Iso.isEternallyWinning_preimage_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {S₀ : Set W} :
    IsEternallyWinning G (φ ⁻¹' S₀) ↔ IsEternallyWinning H S₀ := by
  have hEq : φ ⁻¹' S₀ = φ.symm '' S₀ := by
    ext x
    exact ⟨fun hx ↦ ⟨φ x, hx, φ.left_inv x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  rw [hEq]
  exact Iso.isEternallyWinning_image_iff φ.symm

/-- The eternal connected vertex cover number $\mathrm{ecvc}(G)$: the minimum cardinality of a
finite eternally winning guard configuration on `G`. -/
noncomputable def ecvc {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsEternallyWinning G S}

theorem ecvc_def {V : Type*} (G : SimpleGraph V) :
    ecvc G = sInf {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsEternallyWinning G S} :=
  rfl

theorem IsEternallyWinning.ecvc_le_ncard {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsEternallyWinning G S) (hfin : S.Finite := by toFinite_tac) :
    ecvc G ≤ S.ncard :=
  Nat.sInf_le ⟨S, hfin, rfl, hS⟩

theorem exists_isEternallyWinning_ncard_eq_ecvc {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ S : Set V, IsEternallyWinning G S ∧ S.ncard = ecvc G := by
  have hne : {k : ℕ | ∃ S : Set V, S.Finite ∧ S.ncard = k ∧ IsEternallyWinning G S}.Nonempty :=
    ⟨Set.univ.ncard, Set.univ, Set.univ.toFinite, rfl, isEternallyWinning_univ hconn⟩
  obtain ⟨S, _, hcard, hS⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, hcard⟩

theorem le_ecvc_iff {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ} :
    k ≤ ecvc G ↔ ∀ S : Set V, IsEternallyWinning G S → k ≤ S.ncard := by
  refine ⟨fun hk S hS ↦ hk.trans hS.ecvc_le_ncard, fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := exists_isEternallyWinning_ncard_eq_ecvc hconn
  exact hcard ▸ h S hS

theorem ecvc_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected) {k : ℕ} :
    ecvc G ≤ k ↔ ∃ S : Set V, IsEternallyWinning G S ∧ S.ncard ≤ k := by
  refine ⟨fun hk ↦ ?_, fun ⟨S, hS, hSk⟩ ↦ hS.ecvc_le_ncard.trans hSk⟩
  obtain ⟨S, hS, hcard⟩ := exists_isEternallyWinning_ncard_eq_ecvc hconn
  exact ⟨S, hS, hcard.le.trans hk⟩

theorem Iso.ecvc_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    ecvc G = ecvc H := by
  unfold ecvc
  congr 1
  ext k
  refine ⟨fun ⟨S, hfin, hcard, hS⟩ ↦ ?_, fun ⟨T, hfin, hcard, hT⟩ ↦ ?_⟩
  · refine ⟨φ '' S, hfin.image φ, ?_, (Iso.isEternallyWinning_image_iff φ).mpr hS⟩
    rwa [Set.ncard_image_of_injective S φ.injective]
  · refine ⟨φ.symm '' T, hfin.image φ.symm, ?_,
      (Iso.isEternallyWinning_image_iff φ.symm).mpr hT⟩
    rwa [Set.ncard_image_of_injective T φ.symm.injective]

/-! ### 5. General Bounds and Necessary Conditions -/

/-- Every finite connected graph satisfies $\mathrm{cvc}(G) \le \mathrm{ecvc}(G)$. -/
theorem cvc_le_ecvc {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    cvc G ≤ ecvc G := by
  obtain ⟨S, hSwin, hScard⟩ := exists_isEternallyWinning_ncard_eq_ecvc hconn
  exact hScard ▸ hSwin.isConnectedVertexCover.cvc_le_ncard

private theorem ecvc_extra_guard_step {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hScvc : IsConnectedVertexCover G S) {v z u w : V} (hv : v ∉ S) (hzS : z ∈ S)
    (hvz : G.Adj v z) (huS : u ∈ S) (hw : w ∉ insert v S) (huw : G.Adj u w) :
    IsLegalGuardMove G s(u, w) (insert v S) (insert w S) := by
  obtain ⟨p₀, hp₀⟩ := hScvc.connected.exists_isPath ⟨z, hzS⟩ ⟨u, huS⟩
  let emb : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  let q : G.Walk z u := (p₀.map emb.toHom).copy rfl rfl
  have hq : q.IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).mpr (hp₀.map emb.injective)
  have hq_supp : ∀ x ∈ q.support, x ∈ S := by
    intro x hx
    change x ∈ ((p₀.map emb.toHom).copy rfl rfl).support at hx
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  have hv_not_q : v ∉ q.support := fun hvp ↦ hv (hq_supp v hvp)
  let p : G.Walk v u := SimpleGraph.Walk.cons hvz q
  have hp : p.IsPath := (SimpleGraph.Walk.cons_isPath_iff hvz q).mpr ⟨hq, hv_not_q⟩
  have hp_supp : ∀ x ∈ p.support, x ∈ insert v S := by
    intro x hx
    change x ∈ (SimpleGraph.Walk.cons hvz q).support at hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx₁
    · exact Or.inl rfl
    · exact Or.inr (hq_supp x hx₁)
  have hm := isLegalGuardMove_insert_diff_of_isPath p hp hp_supp huw hw
  have hT : insert w (insert v S) \ {v} = insert w S := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxwv, hxv⟩ ↦ ?_, fun hxwS ↦ ⟨?_, ?_⟩⟩
    · rcases hxwv with rfl | hxvS
      · exact Or.inl rfl
      · exact Or.inr (hxvS.resolve_left hxv)
    · rcases hxwS with rfl | hxS
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hxS)
    · rcases hxwS with rfl | hxS
      · exact fun hwv ↦ hw (hwv ▸ Or.inl rfl)
      · exact fun hxv ↦ hv (hxv ▸ hxS)
  rwa [hT] at hm

/-- Every finite connected graph on at least two vertices satisfies
$\mathrm{ecvc}(G) \le \mathrm{cvc}(G) + 1$ (Fujito and Nakamura). -/
theorem ecvc_le_cvc_add_one {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Nat.card V) :
    ecvc G ≤ cvc G + 1 := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨S, hSmin, hScard⟩ := exists_isMinConnectedVertexCover_ncard_eq_cvc hconn
  have hScvc : IsConnectedVertexCover G S := hSmin.isConnectedVertexCover
  have hSlt : S.ncard < (Set.univ : Set V).ncard := by
    have hle := cvc_le_natCard_sub_one hconn hcard
    rw [Set.ncard_univ, hScard]
    omega
  have hSne : S ≠ Set.univ := fun hEq ↦ (hEq ▸ hSlt).false
  obtain ⟨v₀, _, hv₀⟩ := Set.not_subset.mp (fun h ↦ hSne (Set.eq_univ_of_univ_subset h))
  let W : Set (Set V) := {T : Set V | ∃ v ∉ S, T = insert v S}
  have hwin : IsEternallyWinning G (insert v₀ S) := by
    refine isEternallyWinning_of_invariant_cvc (W := W) ⟨v₀, hv₀, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, hvz⟩ := hconn.preconnected.exists_adj_of_nontrivial v
    have hzS : z ∈ S := (hScvc.isVertexCover hvz).resolve_left hv
    refine ⟨hScvc.insert_of_adj hzS hvz.symm, fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := he
      by_cases ha : a ∈ insert v S
      · by_cases hb : b ∈ insert v S
        · exact ⟨insert v S, ⟨v, hv, rfl⟩, isLegalGuardMove_self_of_mem_of_mem hab ha hb⟩
        · have haS : a ∈ S := (hScvc.isVertexCover hab).resolve_right fun hbS ↦ hb (Or.inr hbS)
          have hbS : b ∉ S := fun hbS ↦ hb (Or.inr hbS)
          exact ⟨insert b S, ⟨b, hbS, rfl⟩,
            ecvc_extra_guard_step hScvc hv hzS hvz haS hb hab⟩
      · have hbS : b ∈ S := (hScvc.isVertexCover hab).resolve_left fun haS ↦ ha (Or.inr haS)
        have haS : a ∉ S := fun haS ↦ ha (Or.inr haS)
        have hm := ecvc_extra_guard_step hScvc hv hzS hvz hbS ha hab.symm
        rw [Sym2.eq_swap] at hm
        exact ⟨insert a S, ⟨a, haS, rfl⟩, hm⟩
  calc
    ecvc G ≤ (insert v₀ S).ncard := hwin.ecvc_le_ncard
    _ = S.ncard + 1 := Set.ncard_insert_of_notMem hv₀
    _ = cvc G + 1 := by rw [hScard]

/-- Combined Fujito–Nakamura bounds: for any finite connected graph on at least two vertices,
$\mathrm{cvc}(G) \le \mathrm{ecvc}(G) \le \mathrm{cvc}(G) + 1$. -/
theorem cvc_le_ecvc_and_ecvc_le_cvc_add_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 2 ≤ Nat.card V) :
    cvc G ≤ ecvc G ∧ ecvc G ≤ cvc G + 1 :=
  ⟨cvc_le_ecvc hconn, ecvc_le_cvc_add_one hconn hcard⟩

/-- If `G` admits at least one minimum connected vertex cover that is eternally winning, then
$\mathrm{ecvc}(G) = \mathrm{cvc}(G)$. -/
theorem ecvc_eq_cvc_of_exists_isMinConnectedVertexCover_isEternallyWinning {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected)
    (h : ∃ S : Set V, IsMinConnectedVertexCover G S ∧ IsEternallyWinning G S) :
    ecvc G = cvc G := by
  obtain ⟨S, hSmin, hSwin⟩ := h
  exact le_antisymm (hSmin.ncard_eq_cvc ▸ hSwin.ecvc_le_ncard) (cvc_le_ecvc hconn)

/-- Vertex-membership necessary condition: if $\mathrm{ecvc}(G) = \mathrm{cvc}(G)$ on a finite
connected graph with at least two vertices, then every vertex of `G` belongs to some minimum
connected vertex cover of `G`. -/
theorem exists_isMinConnectedVertexCover_mem_of_ecvc_eq_cvc {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 2 ≤ Nat.card V) (heq : ecvc G = cvc G)
    (v : V) :
    ∃ S : Set V, IsMinConnectedVertexCover G S ∧ v ∈ S := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨S₀, hS₀win, hS₀card⟩ := exists_isEternallyWinning_ncard_eq_ecvc hconn
  rw [heq] at hS₀card
  have hS₀min : IsMinConnectedVertexCover G S₀ :=
    (isMinConnectedVertexCover_iff_ncard_eq_cvc hconn).mpr
      ⟨hS₀win.isConnectedVertexCover, hS₀card⟩
  by_cases hv : v ∈ S₀
  · exact ⟨S₀, hS₀min, hv⟩
  · obtain ⟨u, huv⟩ := hconn.preconnected.exists_adj_of_nontrivial v
    have he : s(u, v) ∈ G.edgeSet := huv.symm
    obtain ⟨S₁, hS₁win, _, hS₁ncard, hm⟩ := hS₀win.exists_step he
    have hv₁ : v ∈ S₁ := hm.mem_right_of_notMem_left hv
    have hS₁min : IsMinConnectedVertexCover G S₁ :=
      (isMinConnectedVertexCover_iff_ncard_eq_cvc hconn).mpr
        ⟨hS₁win.isConnectedVertexCover, hS₁ncard.trans hS₀card⟩
    exact ⟨S₁, hS₁min, hv₁⟩

/-- Degree-one obstruction: in a finite connected graph with more than one edge, a vertex of
degree one cannot belong to any minimum connected vertex cover. -/
theorem not_mem_isMinConnectedVertexCover_of_degree_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hedges : 1 < G.edgeSet.ncard) {v : V}
    (hdeg : (G.neighborSet v).ncard = 1) {S : Set V} (hS : IsMinConnectedVertexCover G S) :
    v ∉ S := by
  obtain ⟨hScvc, hScard⟩ := (isMinConnectedVertexCover_iff_ncard_eq_cvc hconn).mp hS
  intro hvS
  obtain ⟨u, hnu⟩ := Set.ncard_eq_one.mp hdeg
  have hvu : G.Adj v u := by
    have : u ∈ G.neighborSet v := hnu ▸ Set.mem_singleton u
    exact this
  have hadj_eq : ∀ w : V, G.Adj v w → w = u := fun w hvw ↦ by
    have : w ∈ G.neighborSet v := hvw
    rwa [hnu, Set.mem_singleton_iff] at this
  have huS : u ∈ S := by
    by_contra huNot
    have hSub : S ⊆ {v} := by
      intro x hxS
      rw [Set.mem_singleton_iff]
      by_contra hxv
      obtain ⟨p⟩ := hScvc.connected ⟨v, hvS⟩ ⟨x, hxS⟩
      have hne : (⟨v, hvS⟩ : ↥S) ≠ ⟨x, hxS⟩ := fun h ↦ hxv (congrArg Subtype.val h).symm
      have hnp : ¬p.Nil := SimpleGraph.Walk.not_nil_of_ne hne
      have hadj_snd : G.Adj v p.snd.1 := p.adj_snd hnp
      exact huNot (hadj_eq p.snd.1 hadj_snd ▸ p.snd.2)
    have hedges_sub : G.edgeSet ⊆ {s(v, u)} := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := he
        rcases hScvc.isVertexCover hab with haS | hbS
        · have hav : a = v := hSub haS
          subst hav
          rw [Set.mem_singleton_iff, hadj_eq b hab]
        · have hbv : b = v := hSub hbS
          subst hbv
          rw [Set.mem_singleton_iff, hadj_eq a hab.symm, Sym2.eq_swap]
    have hle1 : G.edgeSet.ncard ≤ 1 := by
      calc
        G.edgeSet.ncard ≤ ({s(v, u)} : Set (Sym2 V)).ncard := Set.ncard_le_ncard hedges_sub
        _ = 1 := Set.ncard_singleton s(v, u)
    omega
  have huv_ne : u ≠ v := hvu.ne.symm
  have huSv : u ∈ S \ {v} := ⟨huS, huv_ne⟩
  have hvc' : G.IsVertexCover (S \ {v}) := by
    intro a b hab
    by_cases hav : a = v
    · subst hav
      exact Or.inr ⟨hadj_eq b hab ▸ huS, hadj_eq b hab ▸ huv_ne⟩
    · by_cases hbv : b = v
      · subst hbv
        exact Or.inl ⟨hadj_eq a hab.symm ▸ huS, hadj_eq a hab.symm ▸ huv_ne⟩
      · rcases hScvc.isVertexCover hab with haS | hbS
        · exact Or.inl ⟨haS, hav⟩
        · exact Or.inr ⟨hbS, hbv⟩
  have hconn' : (G.induce (S \ {v})).Connected := by
    have hpre : (G.induce (S \ {v})).Preconnected := by
      rintro ⟨x, hxS, hxv⟩ ⟨y, hyS, hyv⟩
      obtain ⟨p, hp⟩ := hScvc.connected.exists_isPath ⟨x, hxS⟩ ⟨y, hyS⟩
      have hsub_nb : ((G.induce S).neighborSet ⟨v, hvS⟩).Subsingleton := by
        intro w₁ hw₁ w₂ hw₂
        exact Subtype.ext ((hadj_eq w₁.1 hw₁).trans (hadj_eq w₂.1 hw₂).symm)
      have hvx : (⟨v, hvS⟩ : ↥S) ≠ ⟨x, hxS⟩ :=
        fun h ↦ (Set.notMem_singleton_iff.mp hxv) (congrArg Subtype.val h).symm
      have hvy : (⟨v, hvS⟩ : ↥S) ≠ ⟨y, hyS⟩ :=
        fun h ↦ (Set.notMem_singleton_iff.mp hyv) (congrArg Subtype.val h).symm
      have hv_not_p : (⟨v, hvS⟩ : ↥S) ∉ p.support :=
        hp.isTrail.notMem_support_of_subsingleton_neighborSet hvx hvy hsub_nb
      let emb : G.induce S →g G :=
        { toFun := Subtype.val
          map_rel' := id }
      have hq_mem : ∀ z ∈ (p.map emb).support, z ∈ S \ {v} := by
        intro z hz
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        refine ⟨w.2, fun hwv ↦ hv_not_p ?_⟩
        have hwv' : w.1 = v := Set.mem_singleton_iff.mp hwv
        have hwEq : w = ⟨v, hvS⟩ := Subtype.ext hwv'
        exact hwEq ▸ hw
      exact ⟨(p.map emb).induce (S \ {v}) hq_mem⟩
    exact @SimpleGraph.Connected.mk _ _ hpre ⟨⟨u, huSv⟩⟩
  have hcvc' : IsConnectedVertexCover G (S \ {v}) := ⟨hvc', hconn'⟩
  have hle : cvc G ≤ (S \ {v}).ncard := hcvc'.cvc_le_ncard
  have hpos : 1 ≤ S.ncard := by
    rw [hScard]
    exact cvc_pos hconn
  rw [Set.ncard_sdiff_singleton_of_mem hvS, hScard] at hle
  omega

/-- Every finite connected graph with more than one edge and at least one degree-one vertex
satisfies $\mathrm{ecvc}(G) = \mathrm{cvc}(G) + 1$. -/
theorem ecvc_eq_cvc_add_one_of_degree_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hedges : 1 < G.edgeSet.ncard) {v : V}
    (hdeg : (G.neighborSet v).ncard = 1) :
    ecvc G = cvc G + 1 := by
  obtain ⟨u, hnu⟩ := Set.ncard_eq_one.mp hdeg
  have hvu : G.Adj v u := by
    have : u ∈ G.neighborSet v := hnu ▸ Set.mem_singleton u
    exact this
  have hnt : Nontrivial V := ⟨⟨v, u, hvu.ne⟩⟩
  have hcard : 2 ≤ Nat.card V := by
    have := Finite.one_lt_card_iff_nontrivial.mpr hnt
    omega
  obtain ⟨hle1, hle2⟩ := cvc_le_ecvc_and_ecvc_le_cvc_add_one hconn hcard
  by_contra hne
  have heq : ecvc G = cvc G := by omega
  obtain ⟨S, hSmin, hvS⟩ :=
    exists_isMinConnectedVertexCover_mem_of_ecvc_eq_cvc hconn hcard heq v
  exact not_mem_isMinConnectedVertexCover_of_degree_one hconn hedges hdeg hSmin hvS

theorem ecvc_pos {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    1 ≤ ecvc G :=
  (cvc_pos hconn).trans (cvc_le_ecvc hconn)

/-- On a complete graph with at least two vertices, $\mathrm{cvc}(K_n) = n - 1$. -/
theorem cvc_top {V : Type*} [Finite V] (hcard : 2 ≤ Nat.card V) :
    cvc (⊤ : SimpleGraph V) = Nat.card V - 1 := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  refine le_antisymm (cvc_le_natCard_sub_one hconn hcard) ?_
  rw [le_cvc_iff hconn]
  intro S hS
  by_contra hlt
  have hcompl_card : 1 < (Sᶜ : Set V).ncard := by
    have hEq : (Sᶜ : Set V) = Set.univ \ S := Set.compl_eq_univ_sdiff S
    rw [hEq, Set.ncard_sdiff (Set.subset_univ S), Set.ncard_univ]
    omega
  have hcompl_enc : 1 < (Sᶜ : Set V).encard := by
    rw [← (Sᶜ : Set V).toFinite.cast_ncard_eq]
    exact_mod_cast hcompl_card
  obtain ⟨u, v, hu, hv, huv⟩ := Set.one_lt_encard_iff.mp hcompl_enc
  have hadj : (⊤ : SimpleGraph V).Adj u v := huv
  rcases hS.isVertexCover hadj with huS | hvS
  · exact hu huS
  · exact hv hvS

/-- On a complete graph with at least two vertices,
$\mathrm{ecvc}(K_n) = \mathrm{cvc}(K_n) = n - 1$. -/
theorem ecvc_top {V : Type*} [Finite V] (hcard : 2 ≤ Nat.card V) :
    ecvc (⊤ : SimpleGraph V) = Nat.card V - 1 := by
  have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  refine le_antisymm ?_ ((cvc_top hcard).symm ▸ cvc_le_ecvc hconn)
  obtain ⟨w₀, _⟩ := exists_pair_ne V
  let W : Set (Set V) := {S : Set V | ∃ w : V, S = {w}ᶜ}
  have hwin : IsEternallyWinning (⊤ : SimpleGraph V) ({w₀}ᶜ : Set V) := by
    refine isEternallyWinning_of_invariant_cvc (W := W) ⟨w₀, rfl⟩ ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨u₀, hu₀w⟩ := exists_ne w
    have hvc : (⊤ : SimpleGraph V).IsVertexCover ({w}ᶜ : Set V) := by
      rw [SimpleGraph.isVertexCover_compl]
      exact Set.subsingleton_singleton.pairwise _
    have hconn_w : ((⊤ : SimpleGraph V).induce ({w}ᶜ : Set V)).Connected := by
      rw [SimpleGraph.induce_top]
      let _ : Nonempty ↥({w}ᶜ : Set V) := ⟨⟨u₀, hu₀w⟩⟩
      exact SimpleGraph.connected_top
    refine ⟨⟨hvc, hconn_w⟩, fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := he
      by_cases haw : a = w
      · subst haw
        have hba : b ∈ ({a}ᶜ : Set V) := hab.symm
        have ha_not : a ∉ ({a}ᶜ : Set V) := fun h ↦ h rfl
        have hm := isLegalGuardMove_insert_diff_of_isPath (G := (⊤ : SimpleGraph V))
          (.nil : (⊤ : SimpleGraph V).Walk b b) SimpleGraph.Walk.IsPath.nil
          (fun x hx ↦ by
            rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
            exact hx ▸ hba)
          hab.symm ha_not
        have hset : insert a ({a}ᶜ : Set V) \ {b} = ({b}ᶜ : Set V) := by
          ext x
          simp [Set.mem_sdiff]
          tauto
        rw [hset, Sym2.eq_swap] at hm
        exact ⟨{b}ᶜ, ⟨b, rfl⟩, hm⟩
      · by_cases hbw : b = w
        · subst hbw
          have hab' : a ∈ ({b}ᶜ : Set V) := haw
          have hb_not : b ∉ ({b}ᶜ : Set V) := fun h ↦ h rfl
          have hm := isLegalGuardMove_insert_diff_of_isPath (G := (⊤ : SimpleGraph V))
            (.nil : (⊤ : SimpleGraph V).Walk a a) SimpleGraph.Walk.IsPath.nil
            (fun x hx ↦ by
              rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
              exact hx ▸ hab')
            hab hb_not
          have hset : insert b ({b}ᶜ : Set V) \ {a} = ({a}ᶜ : Set V) := by
            ext x
            simp [Set.mem_sdiff]
            tauto
          rw [hset] at hm
          exact ⟨{a}ᶜ, ⟨a, rfl⟩, hm⟩
        · exact ⟨{w}ᶜ, ⟨w, rfl⟩, isLegalGuardMove_self_of_mem_of_mem hab haw hbw⟩
  calc
    ecvc (⊤ : SimpleGraph V) ≤ ({w₀}ᶜ : Set V).ncard := hwin.ecvc_le_ncard
    _ = (Set.univ \ {w₀} : Set V).ncard := by rw [Set.compl_eq_univ_sdiff]
    _ = Nat.card V - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ w₀), Set.ncard_univ]

end Papers.arxiv_2609_39103
