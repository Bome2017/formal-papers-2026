module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.JordanCurve
public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PaperLib.Combinatorics.StructuralDecomposition.WagnerEdgeSurgery

/-!
# Planar Triangulations, Combinatorial Maps, and $\mathbb{F}_2$ Cycle Space Acyclicity

This module establishes the combinatorial planar-map backbone used by
`Papers.arxiv_2608_04583.PlanarCycle` and `Papers.arxiv_2608_04583.PlanarSeparator` in our
unconditional proof of the Lipton–Tarjan $2\sqrt{2}\sqrt{n}$ Planar Separator Theorem
(`thm:planar-separator`, `main.tex:655-657`) under standard Lean axioms:

1. **Full planar triangulation**: every finite Wagner-planar graph on at least `3` vertices embeds
   as a spanning subgraph of a `2`-vertex-connected simple graph `H` admitting a `PlanarMap H` in
   which every face is a triangle (`(M.facePerm ^ 3) d = d`).
2. **Bridge to $\mathbb{F}_2$ combinatorial Jordan curve**: converts `(H, M)` into a simple
   connected planar `CombMap V H.Dart` with identical face permutation `M.facePerm`.
3. **$\mathbb{F}_2$ cycle-space acyclicity**: any cycle in `ker CM.boundaryMap` supported inside an
   acyclic subgraph vanishes identically, and erasing one edge from a simple cycle yields an
   acyclic graph.

## Main definitions

* `Papers.arxiv_2608_04583.planarMapToCombMap`: conversion from a `PlanarMap H` to a
  `CombMap V H.Dart`.

## Main results

* `Papers.arxiv_2608_04583.exists_planarTriangulation`: every finite Wagner-planar graph on
  at least `3` vertices embeds into a `2`-connected full planar triangulation.
* `Papers.arxiv_2608_04583.planarMapToCombMap_isPlanar`: the induced combinatorial map of a
  `2`-connected `PlanarMap` is planar.
* `Papers.arxiv_2608_04583.eq_zero_of_mem_ker_of_isAcyclic`: vanishing of $\mathbb{F}_2$-cycles
  supported on acyclic subgraphs.
* `Papers.arxiv_2608_04583.isAcyclic_cycle_erase`: erasing any edge from a simple cycle yields
  an acyclic graph.
-/

public section

namespace Papers.arxiv_2608_04583

open scoped BigOperators
open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Full Triangulation of Finite Wagner-Planar Graphs -/

section Triangulation

/-- Every `2`-connected finite planar map embeds as a spanning subgraph of a `2`-connected full
triangulation (every face has length `3`). -/
private lemma exists_fullTriangulation_of_planarMap {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) :
    ∃ (H : SimpleGraph V) (MH : PlanarMap H),
      G ≤ H ∧ H.IsVertexConnected 2 ∧ ∀ d : H.Dart, (MH.facePerm ^ 3) d = d := by
  classical
  let _ := Fintype.ofFinite V
  suffices h : ∀ (k : ℕ) (G : SimpleGraph V),
      Fintype.card (Sym2 V) - G.edgeFinset.card = k →
      G.IsVertexConnected 2 → ∀ (M : PlanarMap G),
      ∃ (H : SimpleGraph V) (MH : PlanarMap H),
        G ≤ H ∧ H.IsVertexConnected 2 ∧ ∀ d : H.Dart, (MH.facePerm ^ 3) d = d from
    h (Fintype.card (Sym2 V) - G.edgeFinset.card) G rfl h2 M
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hk h2 M
    by_cases htri : ∀ d : G.Dart, (M.facePerm ^ 3) d = d
    · exact ⟨G, M, le_rfl, h2, htri⟩
    · push Not at htri
      obtain ⟨d₀, hne3⟩ := htri
      obtain ⟨m, hm3, hper, _, hc_inj, _, _⟩ := M.exists_faceCycle_enum h2 d₀
      have hm4 : 4 ≤ m := by
        by_contra hlt
        have hm_eq : m = 3 := by omega
        subst hm_eq
        exact hne3 hper
      let d₁ := M.facePerm d₀
      let d₂ := (M.facePerm ^ 2) d₀
      let d₃ := (M.facePerm ^ 3) d₀
      have hne02 : d₀.fst ≠ d₂.fst := fun heq ↦ by
        have hEq : (⟨0, by omega⟩ : Fin m) = ⟨2, by omega⟩ :=
          hc_inj (by simpa [d₂] using heq)
        have : (0 : ℕ) = 2 := congrArg Fin.val hEq
        omega
      have hne13 : d₁.fst ≠ d₃.fst := fun heq ↦ by
        have hEq : (⟨1, by omega⟩ : Fin m) = ⟨3, by omega⟩ :=
          hc_inj (by simpa [d₁, d₃] using heq)
        have : (1 : ℕ) = 3 := congrArg Fin.val hEq
        omega
      have hpair : ∃ a b : G.Dart, M.SameFace a b ∧ a.fst ≠ b.fst ∧ ¬ G.Adj a.fst b.fst := by
        by_cases h02 : G.Adj d₀.fst d₂.fst
        · have hn13 : ¬ G.Adj d₁.fst d₃.fst := M.not_adj_of_face_quad h2 hne3 h02
          refine ⟨d₁, d₃, ⟨2, ?_⟩, hne13, hn13⟩
          dsimp only [d₁, d₃]
          rw [zpow_ofNat, ← Perm.mul_apply, ← pow_succ]
        · exact ⟨d₀, d₂, ⟨2, rfl⟩, hne02, h02⟩
      obtain ⟨a, b, hface, hne, hnadj⟩ := hpair
      let G₁ := addEdgeGraph G a.fst b.fst
      let M₁ := M.addChord hface hne hnadj
      have hle₁ : G ≤ G₁ := le_addEdgeGraph G a.fst b.fst
      have h2₁ : G₁.IsVertexConnected 2 := isVertexConnected_two_of_le hle₁ h2
      have hcard_lt : G.edgeFinset.card < G₁.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
        · rw [mem_edgeFinset] at hx ⊢; exact edgeSet_mono hle₁ hx
        · have hmem₁ : s(a.fst, b.fst) ∈ G₁.edgeFinset := by
            rw [mem_edgeFinset, mem_edgeSet]; exact addEdgeGraph_adj_of_ne G hne
          rw [← heq, mem_edgeFinset, mem_edgeSet] at hmem₁
          exact hnadj hmem₁
      have hle_univ : G₁.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      obtain ⟨H, MH, hle₂, h2H, htriH⟩ :=
        ih (Fintype.card (Sym2 V) - G₁.edgeFinset.card) (by omega) G₁ rfl h2₁ M₁
      exact ⟨H, MH, hle₁.trans hle₂, h2H, htriH⟩

/-- Every finite Wagner-planar graph on at least `3` vertices embeds as a spanning subgraph of a
`2`-connected full planar triangulation. -/
theorem exists_planarTriangulation {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hW : G.IsWagnerPlanar) :
    ∃ (H : SimpleGraph V) (M : PlanarMap H),
      G ≤ H ∧ H.IsVertexConnected 2 ∧ ∀ d : H.Dart, (M.facePerm ^ 3) d = d := by
  obtain ⟨G₁, hGG₁, hWG₁, h2G₁⟩ := exists_twoConnected_isWagnerPlanar_sup hcard hW
  obtain ⟨G₂, hG₁G₂, _, h2G₂, ⟨M₂⟩⟩ :=
    exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2G₁ hWG₁
  obtain ⟨H, MH, hG₂H, h2H, htri⟩ := exists_fullTriangulation_of_planarMap h2G₂ M₂
  exact ⟨H, MH, hGG₁.trans (hG₁G₂.trans hG₂H), h2H, htri⟩

end Triangulation

/-! ### 2. Converting a `2`-Connected `PlanarMap` to a Simple Planar `CombMap` -/

section CombMapBridge

/-- Every vertex in a `2`-connected graph has an incident outgoing dart. -/
theorem exists_dart_of_twoConnected {V : Type*} [Finite V] {H : SimpleGraph V}
    (h2 : H.IsVertexConnected 2) (v : V) : ∃ d : H.Dart, d.fst = v := by
  classical
  let _ := Fintype.ofFinite V
  have hdeg : 2 ≤ H.degree v := h2.two_le_degree_of_two v
  obtain ⟨w, hw⟩ := (H.degree_pos_iff_exists_adj v).mp (by omega)
  exact ⟨⟨(v, w), hw⟩, rfl⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combinatorial map induced by a `PlanarMap H`. -/
@[expose] def planarMapToCombMap {H : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (M : PlanarMap H) : CombMap V H.Dart where
  α := H.dartSymmPerm
  α_invol := H.involutive_dartSymmPerm
  α_ne := H.dartSymmPerm_ne_self
  σ := M.rot
  src := fun d ↦ d.fst
  src_σ := M.rot_fst
  σ_trans := fun d₁ d₂ h ↦ (M.sameCycle_of_fst_eq d₁ d₂ h).exists_nat_pow_eq

/-- The underlying simple graph of `planarMapToCombMap M` is `H`. -/
theorem planarMapToCombMap_toSimpleGraph {H : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (M : PlanarMap H) :
    (planarMapToCombMap M).toSimpleGraph = H := by
  ext u v
  simp only [CombMap.toSimpleGraph_adj, ← CombMap.src_α, planarMapToCombMap]
  constructor
  · rintro ⟨_, d, rfl, rfl⟩; exact d.adj
  · intro hadj; exact ⟨hadj.ne, ⟨(u, v), hadj⟩, rfl, rfl⟩

/-- The induced combinatorial map of any `PlanarMap` is simple. -/
theorem planarMapToCombMap_isSimple {H : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (M : PlanarMap H) :
    (planarMapToCombMap M).IsSimple := by
  refine ⟨fun d ↦ d.adj.ne, fun d₁ d₂ h1 h2 ↦ ?_⟩
  apply Dart.ext
  exact Prod.ext h1 h2

/-- The face permutation `φ` of `planarMapToCombMap M` coincides with `M.facePerm`. -/
theorem planarMapToCombMap_φ {H : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (M : PlanarMap H) :
    (planarMapToCombMap M).φ = M.facePerm := rfl

/-- The induced combinatorial map of a `2`-connected `PlanarMap` is planar. -/
theorem planarMapToCombMap_isPlanar {H : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H) :
    (planarMapToCombMap M).IsPlanar := by
  classical
  let CM := planarMapToCombMap M
  have hconnH : H.Connected := h2.connected (by decide)
  have hconnCM : CM.toSimpleGraph.Connected := by
    rw [planarMapToCombMap_toSimpleGraph]; exact hconnH
  have hC1 : CM.numComps = 1 := CM.numComps_eq_one_of_connected hconnCM
  have hIso0 : CM.numIsolated = 0 :=
    CM.numIsolated_eq_zero_of_forall (exists_dart_of_twoConnected h2)
  have hV_eq : Fintype.card V = TauCeti.orbitCount M.rot := by
    let _ : Finite (Quotient (SameCycle.setoid M.rot)) := Quotient.finite _
    let _ : Fintype (Quotient (SameCycle.setoid M.rot)) := Fintype.ofFinite _
    let f : Quotient (SameCycle.setoid M.rot) → V :=
      Quotient.lift (fun d : H.Dart ↦ d.fst) (fun d₁ d₂ h ↦ by
        obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
        clear h
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply, M.rot_fst]; exact ih)
    have hf : Function.Bijective f := by
      refine ⟨fun q₁ q₂ hEq ↦ ?_, fun v ↦ ?_⟩
      · refine Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ hEq ↦ ?_) hEq
        exact Quotient.sound (M.sameCycle_of_fst_eq d₁ d₂ hEq)
      · obtain ⟨d, rfl⟩ := exists_dart_of_twoConnected h2 v
        exact ⟨Quotient.mk _ d, rfl⟩
    rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm
  have hE_eq : TauCeti.orbitCount H.dartSymmPerm = CM.numEdges := by
    let _ : Finite (Quotient (SameCycle.setoid H.dartSymmPerm)) := Quotient.finite _
    let _ : Fintype (Quotient (SameCycle.setoid H.dartSymmPerm)) := Fintype.ofFinite _
    have h1 : TauCeti.orbitCount H.dartSymmPerm = Fintype.card CM.Edge := by
      let e : Quotient (SameCycle.setoid H.dartSymmPerm) ≃ CM.Edge :=
        { toFun := Quotient.lift (fun d ↦ CM.edgeOf d) (fun d₁ d₂ h ↦ by
            obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
            clear h
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [pow_succ', Perm.mul_apply]
              exact ih.trans (CM.edgeOf_α _).symm)
          invFun := Quotient.lift (fun d ↦ Quotient.mk _ d) (fun d₁ d₂ h ↦ by
            rcases h with rfl | rfl
            · rfl
            · exact Quotient.sound ⟨1, by simp [CM, planarMapToCombMap]⟩)
          left_inv := fun q ↦ Quotient.inductionOn q (fun _ ↦ rfl)
          right_inv := fun q ↦ Quotient.inductionOn q (fun _ ↦ rfl) }
      rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
      exact Fintype.card_congr e
    rw [h1, CM.card_edge_eq_numEdges]
  have hF_eq : CM.numFaces = TauCeti.orbitCount (H.dartSymmPerm * M.rot) := by
    let _ : Finite CM.Face := Quotient.finite _
    let _ : Fintype CM.Face := Fintype.ofFinite _
    let _ : Finite (Quotient (SameCycle.setoid CM.φ)) := Quotient.finite _
    let _ : Fintype (Quotient (SameCycle.setoid CM.φ)) := Fintype.ofFinite _
    let _ : Finite (Quotient (SameCycle.setoid (H.dartSymmPerm * M.rot))) := Quotient.finite _
    let _ : Fintype (Quotient (SameCycle.setoid (H.dartSymmPerm * M.rot))) := Fintype.ofFinite _
    have hfc : Fintype.card CM.Face = Fintype.card (Quotient (SameCycle.setoid CM.φ)) :=
      Fintype.card_congr (Equiv.refl _)
    rw [CM.numFaces_eq_card_face hIso0, hfc, ← permOrbitCount_eq_card CM.φ,
      planarMapToCombMap_φ, M.facePerm_def, permOrbitCount_mul_comm,
      permOrbitCount_eq_card, TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  have h2E : 2 * CM.numEdges = Fintype.card H.Dart := CM.two_mul_numEdges
  have heuler := M.euler_eq_two
  rw [Nat.card_eq_fintype_card] at heuler
  rw [CombMap.isPlanar_iff, CombMap.eulerChar_def]
  dsimp only [CM] at hC1 hV_eq hE_eq hF_eq h2E
  rw [hC1, hV_eq, hF_eq]
  omega

/-- In a `2`-connected planar map, no dart lies on the same face as its reverse. -/
theorem faceOf_ne_faceOf_symm {H : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart]
    (h2 : H.IsVertexConnected 2) (M : PlanarMap H) (d : H.Dart) :
    (planarMapToCombMap M).faceOf d ≠ (planarMapToCombMap M).faceOf d.symm := by
  intro hEq
  have hsf : M.SameFace d d.symm := Quotient.exact hEq
  obtain ⟨m, hm3, _, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 d
  obtain ⟨⟨j, hj⟩, hj_eq⟩ := (hsame d.symm).mp hsf
  have hj1 : (⟨j, hj⟩ : Fin m) = ⟨1, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ j) d).fst = (M.facePerm d).fst
    rw [hj_eq, M.facePerm_fst]; rfl)
  have hj_val : j = 1 := congrArg Fin.val hj1
  subst hj_val
  have hfp : M.facePerm d = d.symm := by simpa using hj_eq
  have h2_eq : (⟨2, by omega⟩ : Fin m) = ⟨0, by omega⟩ := hc_inj (by
    change ((M.facePerm ^ 2) d).fst = ((M.facePerm ^ 0) d).fst
    rw [pow_two, Perm.mul_apply, hfp, M.facePerm_fst]; simp)
  have : (2 : ℕ) = 0 := congrArg Fin.val h2_eq
  omega

/-- Every face of a `2`-connected triangulation has exactly `3` darts `d, φ d, φ² d` with distinct
tail vertices. -/
theorem triangle_face_darts {H : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart]
    (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (htri : ∀ e : H.Dart, (M.facePerm ^ 3) e = e) (d : H.Dart) :
    let d₁ := M.facePerm d
    let d₂ := (M.facePerm ^ 2) d
    d₁.fst = d.snd ∧ d₂.fst = d₁.snd ∧ d₂.snd = d.fst ∧
      d.fst ≠ d₁.fst ∧ d.fst ≠ d₂.fst ∧ d₁.fst ≠ d₂.fst ∧
      ∀ e : H.Dart, (planarMapToCombMap M).faceOf e = (planarMapToCombMap M).faceOf d →
        e = d ∨ e = d₁ ∨ e = d₂ := by
  obtain ⟨m, hm3, hper, _, hc_inj, _, hsame⟩ := M.exists_faceCycle_enum h2 d
  have hm_eq : m = 3 := by
    by_contra hne
    have h4 : 4 ≤ m := by omega
    have h03 : (⟨0, by omega⟩ : Fin m) = ⟨3, by omega⟩ := hc_inj (by
      change ((M.facePerm ^ 0) d).fst = ((M.facePerm ^ 3) d).fst
      rw [htri d]; rfl)
    have : (0 : ℕ) = 3 := congrArg Fin.val h03
    omega
  subst hm_eq
  dsimp only
  have hf1 : (M.facePerm d).fst = d.snd := M.facePerm_fst d
  have hf2 : ((M.facePerm ^ 2) d).fst = (M.facePerm d).snd := by
    rw [pow_two, Perm.mul_apply, M.facePerm_fst]
  have hs2 : ((M.facePerm ^ 2) d).snd = d.fst := by
    have h1 := M.facePerm_fst ((M.facePerm ^ 2) d)
    have h2' : M.facePerm ((M.facePerm ^ 2) d) = d := by
      have : M.facePerm ((M.facePerm ^ 2) d) = (M.facePerm ^ 3) d := by
        rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, Perm.mul_apply]
      rw [this, htri d]
    rw [h2'] at h1
    exact h1.symm
  have hne01 : d.fst ≠ (M.facePerm d).fst := fun h ↦ by
    have : (⟨0, by omega⟩ : Fin 3) = ⟨1, by omega⟩ := hc_inj (by simpa using h)
    have : (0 : ℕ) = 1 := congrArg Fin.val this; omega
  have hne02 : d.fst ≠ ((M.facePerm ^ 2) d).fst := fun h ↦ by
    have : (⟨0, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := hc_inj (by simpa using h)
    have : (0 : ℕ) = 2 := congrArg Fin.val this; omega
  have hne12 : (M.facePerm d).fst ≠ ((M.facePerm ^ 2) d).fst := fun h ↦ by
    have : (⟨1, by omega⟩ : Fin 3) = ⟨2, by omega⟩ := hc_inj (by simpa using h)
    have : (1 : ℕ) = 2 := congrArg Fin.val this; omega
  refine ⟨hf1, hf2, hs2, hne01, hne02, hne12, fun e he ↦ ?_⟩
  have hsf : M.SameFace d e := (Quotient.exact he).symm
  obtain ⟨⟨j, hj⟩, hj_eq⟩ := (hsame e).mp hsf
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj_cases with rfl | rfl | rfl
  · left; simpa using hj_eq.symm
  · right; left; simpa using hj_eq.symm
  · right; right; exact hj_eq.symm

end CombMapBridge

/-! ### 3. $\mathbb{F}_2$ Cycle Space Acyclicity & Path Helpers -/

section CycleSpaceHelpers

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Given any two vertices `a, b` on a simple path `p`, there exists a simple subpath between `a`
and `b` whose edges are contained in `p.edges`. -/
theorem exists_subpath_of_mem_support {V : Type*} {H : SimpleGraph V} {x y : V}
    (p : H.Walk x y) (hp : p.IsPath) {a b : V} (ha : a ∈ p.support) (hb : b ∈ p.support) :
    ∃ q : H.Walk a b, q.IsPath ∧ ∀ e ∈ q.edges, e ∈ p.edges := by
  classical
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha hb
    subst ha; subst hb
    exact ⟨.nil, .nil, fun _ h ↦ h⟩
  | @cons u v w huv r ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · have hb_c : b ∈ (SimpleGraph.Walk.cons huv r).support := by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact hb
      exact ⟨(SimpleGraph.Walk.cons huv r).takeUntil b hb_c, hp.takeUntil hb_c,
        fun e he ↦ SimpleGraph.Walk.edges_takeUntil_subset_edges _ hb_c he⟩
    · rcases hb with rfl | hb'
      · have ha_c : a ∈ (SimpleGraph.Walk.cons huv r).support := by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr ha'
        refine ⟨((SimpleGraph.Walk.cons huv r).takeUntil a ha_c).reverse,
          (hp.takeUntil ha_c).reverse, fun e he ↦ ?_⟩
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
        exact SimpleGraph.Walk.edges_takeUntil_subset_edges _ ha_c he
      · obtain ⟨q, hq, hq_sub⟩ := ih hp.of_cons ha' hb'
        exact ⟨q, hq, fun e he ↦ List.mem_cons_of_mem _ (hq_sub e he)⟩

/-- Any $\mathbb{F}_2$-cycle in `ker CM.boundaryMap` whose support lies inside an acyclic graph
`F : SimpleGraph V` is identically zero. -/
theorem eq_zero_of_mem_ker_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    {H F : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (M : PlanarMap H)
    (hF : F.IsAcyclic) {z : (planarMapToCombMap M).Edge → ZMod 2}
    (hz : z ∈ LinearMap.ker (planarMapToCombMap M).boundaryMap)
    (hsupp : ∀ d : H.Dart, z ((planarMapToCombMap M).edgeOf d) ≠ 0 → F.Adj d.fst d.snd) :
    z = 0 := by
  classical
  let CM := planarMapToCombMap M
  by_contra hne
  have hex : ∃ d : H.Dart, z (CM.edgeOf d) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext e
    obtain ⟨d, rfl⟩ := Quotient.exists_rep e
    exact hall d
  let Gz : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ d : H.Dart, d.fst = u ∧ d.snd = v ∧ z (CM.edgeOf d) ≠ 0
      symm := ⟨fun _ _ ⟨d, h1, h2, hnz⟩ ↦ ⟨d.symm, h2, h1, by
        change z (CM.edgeOf (CM.α d)) ≠ 0; rwa [CM.edgeOf_α]⟩⟩
      loopless := ⟨fun _ ⟨d, h1, h2, _⟩ ↦ d.adj.ne (h1.trans h2.symm)⟩ }
  have hGz_le_F : Gz ≤ F := fun _ _ ⟨d, h1, h2, hnz⟩ ↦ by
    subst h1; subst h2; exact hsupp d hnz
  have hGz_acyc : Gz.IsAcyclic := fun _ p hp ↦
    hF (p.map (SimpleGraph.Hom.ofLE hGz_le_F)) (hp.map Function.injective_id)
  obtain ⟨d₀, hd₀⟩ := hex
  have hex_path : ∃ (k : ℕ), 1 ≤ k ∧ ∃ (a b : V) (p : Gz.Walk a b),
      p.IsPath ∧ p.length = k :=
    ⟨1, le_rfl, d₀.fst, d₀.snd, SimpleGraph.Walk.cons ⟨d₀, rfl, rfl, hd₀⟩ .nil,
      SimpleGraph.Walk.IsPath.cons .nil (by simp [d₀.adj.ne]), rfl⟩
  have hlen_le : ∀ (a b : V) (p : Gz.Walk a b), p.IsPath → p.length ≤ Fintype.card V := by
    intro a b p hp
    have hle : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support] at hle
    omega
  let lens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
    (fun k ↦ ∃ (a b : V) (p : Gz.Walk a b), p.IsPath ∧ p.length = k)
  have hlens_ne : lens.Nonempty := by
    obtain ⟨k, _, a, b, p, hp, hlen⟩ := hex_path
    exact ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen ▸ hlen_le a b p hp)), a, b, p, hp, hlen⟩⟩
  let kMax := lens.max' hlens_ne
  have hkMax_mem : kMax ∈ lens := Finset.max'_mem lens hlens_ne
  have hkMax_ge1 : 1 ≤ kMax := by
    obtain ⟨k, hk1, a, b, p, hp, hlen⟩ := hex_path
    have hk_mem : k ∈ lens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hlen ▸ hlen_le a b p hp)), a, b, p, hp, hlen⟩
    exact hk1.trans (Finset.le_max' lens k hk_mem)
  obtain ⟨a, b, p, hp, hplen⟩ := (Finset.mem_filter.mp hkMax_mem).2
  have hrev_len : p.reverse.length = kMax := by
    rw [SimpleGraph.Walk.length_reverse]; exact hplen
  cases hrev : p.reverse with
  | nil => rw [hrev] at hrev_len; simp at hrev_len; omega
  | @cons _ prev _ hbp q =>
    have hrev_path : (SimpleGraph.Walk.cons hbp q).IsPath := hrev ▸ hp.reverse
    have huniq : ∀ c : V, Gz.Adj b c → c = prev := by
      intro c hbc
      by_contra hne_prev
      by_cases hc_mem : c ∈ (SimpleGraph.Walk.cons hbp q).support
      · have hc_q : c ∈ q.support := by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hc_mem
          exact hc_mem.resolve_left hbc.ne.symm
        let seg := q.takeUntil c hc_q
        have hseg_path : seg.IsPath := hrev_path.of_cons.takeUntil hc_q
        have hb_not_seg : b ∉ seg.support := fun hb ↦
          (List.nodup_cons.mp hrev_path.support_nodup).1
            (SimpleGraph.Walk.support_takeUntil_subset_support q hc_q hb)
        let cyc : Gz.Walk b b := SimpleGraph.Walk.cons hbp (seg.concat hbc.symm)
        have hcyc_ne : cyc ≠ .nil := by simp [cyc]
        have hcyc_tail : cyc.support.tail.Nodup := by
          change (seg.concat hbc.symm).support.Nodup
          rw [SimpleGraph.Walk.support_concat, List.nodup_append]
          refine ⟨hseg_path.support_nodup, List.nodup_singleton b, ?_⟩
          intro x hx y hy hxy
          rw [List.mem_singleton] at hy; subst hy; subst hxy
          exact hb_not_seg hx
        have hcyc_edge : ¬ s(b, prev) ∈ (seg.concat hbc.symm).edges := by
          intro hmem
          rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hmem
          rcases hmem with hmem_seg | hEq
          · exact hb_not_seg (SimpleGraph.Walk.fst_mem_support_of_mem_edges seg hmem_seg)
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hbc.ne h1
            · exact hne_prev h2.symm
        have hcyc_trail : cyc.IsTrail := by
          rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
          refine ⟨hcyc_edge, ?_⟩
          rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.nodup_append]
          refine ⟨hseg_path.isTrail.edges_nodup, List.nodup_singleton _, ?_⟩
          intro e he e' he' hEq
          rw [List.mem_singleton] at he'; subst he'; subst hEq
          exact hb_not_seg (SimpleGraph.Walk.snd_mem_support_of_mem_edges seg he)
        exact hGz_acyc cyc ⟨⟨hcyc_trail, hcyc_ne⟩, hcyc_tail⟩
      · let p' : Gz.Walk c a := SimpleGraph.Walk.cons hbc.symm (SimpleGraph.Walk.cons hbp q)
        have hp' : p'.IsPath := SimpleGraph.Walk.IsPath.cons hrev_path hc_mem
        have hp'_len : p'.length = kMax + 1 := by
          have hcons_len : (SimpleGraph.Walk.cons hbp q).length = kMax := hrev ▸ hrev_len
          change (SimpleGraph.Walk.cons hbc.symm (SimpleGraph.Walk.cons hbp q)).length = kMax + 1
          rw [SimpleGraph.Walk.length_cons, hcons_len]
        have hmem_lens : kMax + 1 ∈ lens := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hp'_len ▸ hlen_le c a p' hp')),
            c, a, p', hp', hp'_len⟩
        have hle := Finset.le_max' lens (kMax + 1) hmem_lens
        omega
    obtain ⟨d_bp, hd_fst, hd_snd, hd_nz⟩ := hbp
    have hbd0 : CM.boundaryMap z b = 0 := by
      rw [LinearMap.mem_ker] at hz
      exact congrFun hz b
    rw [CombMap.boundaryMap_apply] at hbd0
    have hd_mem : d_bp ∈ Finset.univ.filter (fun d : H.Dart ↦ CM.src d = b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_fst⟩
    have hothers : ∀ d ∈ Finset.univ.filter (fun d : H.Dart ↦ CM.src d = b),
        d ≠ d_bp → z (CM.edgeOf d) = 0 := by
      intro d hd hne_d
      by_contra hnz
      have hsrc : d.fst = b := (Finset.mem_filter.mp hd).2
      have hGadj : Gz.Adj b d.snd := ⟨d, hsrc, rfl, hnz⟩
      have hsnd : d.snd = prev := huniq d.snd hGadj
      exact hne_d (Dart.ext _ _ (Prod.ext (hsrc.trans hd_fst.symm) (hsnd.trans hd_snd.symm)))
    rw [Finset.sum_eq_single d_bp hothers (fun h ↦ (h hd_mem).elim)] at hbd0
    exact hd_nz hbd0

/-- On a simple path ending at `u`, the only edge incident to `u` is its final edge. -/
private lemma walk_last_edge_of_mem {V : Type*} {H : SimpleGraph V} {x u : V}
    (r : H.Walk x u) (hr : r.IsPath) {e : Sym2 V} (he : e ∈ r.edges) (hu_e : u ∈ e) :
    e = s((r.reverse).snd, u) := by
  induction r with
  | nil => simp at he
  | @cons a₁ b₁ u₁ hab s ih =>
    have ha_ne_u : a₁ ≠ u₁ := fun hEq ↦ by
      subst hEq
      exact (List.nodup_cons.mp hr.support_nodup).1 s.end_mem_support
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hes
    · cases s with
      | nil => simp
      | @cons _ c₁ _ hbc t =>
        have hb_ne_u : b₁ ≠ u₁ := fun hEq ↦ by
          subst hEq
          exact (List.nodup_cons.mp hr.of_cons.support_nodup).1 t.end_mem_support
        rw [Sym2.mem_iff] at hu_e
        exact (hu_e.elim (fun h ↦ ha_ne_u h.symm) (fun h ↦ hb_ne_u h.symm)).elim
    · have hEq := ih hr.of_cons hes hu_e
      cases s with
      | nil => simp at hes
      | cons hbc t =>
        have hsd :
            (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc t)).reverse.snd =
              (SimpleGraph.Walk.cons hbc t).reverse.snd := by
          rw [SimpleGraph.Walk.reverse_cons]
          cases hr2 : (SimpleGraph.Walk.cons hbc t).reverse with
          | nil =>
            have : (SimpleGraph.Walk.cons hbc t).reverse.length = 0 := by
              rw [hr2]; rfl
            rw [SimpleGraph.Walk.length_reverse] at this; simp at this
          | cons _ _ => rw [SimpleGraph.Walk.cons_append]; simp [SimpleGraph.Walk.snd]
        rw [hsd]; exact hEq

/-- Deleting a single edge `e₀` from a simple cycle `C` yields an acyclic graph. -/
theorem isAcyclic_cycle_erase {V : Type*} {H : SimpleGraph V} {a : V} {C : H.Walk a a}
    (hC : C.IsCycle) {e₀ : Sym2 V} (he₀ : e₀ ∈ C.edges) :
    (SimpleGraph.fromEdgeSet {e : Sym2 V | e ∈ C.edges ∧ e ≠ e₀}).IsAcyclic := by
  classical
  have hrotate : ∃ (u v : V) (q : H.Walk v u),
      q.IsPath ∧ s(u, v) = e₀ ∧ ∀ e ∈ C.edges, e ≠ e₀ → e ∈ q.edges := by
    have hex_u : ∃ u ∈ C.support, ∃ v : V, s(u, v) = e₀ := by
      refine Sym2.ind
        (fun u v h ↦ ⟨u, SimpleGraph.Walk.fst_mem_support_of_mem_edges C h, v, rfl⟩) e₀ he₀
    obtain ⟨u, hu, v₀, hv₀_eq⟩ := hex_u
    have hu_e₀ : u ∈ e₀ := hv₀_eq ▸ Sym2.mem_mk_left u v₀
    let C' := C.rotate u hu
    have hC'_cyc : C'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hu).mpr hC
    have he₀' : e₀ ∈ C'.edges := (SimpleGraph.Walk.rotate_edges C u hu).perm.mem_iff.mpr he₀
    cases hC'eq : C' with
    | nil => exact (hC'_cyc.ne_nil hC'eq).elim
    | @cons _ w _ huw tail =>
      by_cases hfirst : s(u, w) = e₀
      · refine ⟨u, w, tail, ?_, hfirst, fun e he hne ↦ ?_⟩
        · have hnd : (SimpleGraph.Walk.cons huw tail).support.tail.Nodup :=
            hC'eq ▸ hC'_cyc.support_nodup
          exact SimpleGraph.Walk.IsPath.mk' hnd
        · have he' : e ∈ (SimpleGraph.Walk.cons huw tail).edges := by
            rw [← hC'eq]; exact (SimpleGraph.Walk.rotate_edges C u hu).perm.mem_iff.mpr he
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
          exact he'.resolve_left (fun h ↦ hne (h.trans hfirst))
      · have hC'rev_cyc : C'.reverse.IsCycle := hC'_cyc.reverse
        cases hrev : C'.reverse with
        | nil => exact (hC'rev_cyc.ne_nil hrev).elim
        | @cons _ w' _ huw' tail' =>
          have htail'_path : tail'.IsPath := by
            have hnd : (SimpleGraph.Walk.cons huw' tail').support.tail.Nodup :=
              hrev ▸ hC'rev_cyc.support_nodup
            exact SimpleGraph.Walk.IsPath.mk' hnd
          have hlast : s(u, w') = e₀ := by
            by_contra hne_last
            have he₀_rev : e₀ ∈ (SimpleGraph.Walk.cons huw' tail').edges := by
              rw [← hrev, SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact he₀'
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he₀_rev
            have he₀_tail' : e₀ ∈ tail'.edges := he₀_rev.resolve_left (Ne.symm hne_last)
            have hEq := walk_last_edge_of_mem tail' htail'_path he₀_tail' hu_e₀
            have hC'_cat : C' = tail'.reverse.concat huw'.symm := by
              have h1 : (SimpleGraph.Walk.cons huw' tail').reverse = C' := by
                rw [← hrev, SimpleGraph.Walk.reverse_reverse]
              rw [← h1, SimpleGraph.Walk.reverse_cons, ← SimpleGraph.Walk.concat_eq_append]
            have hsnd_eq : tail'.reverse.snd = w := by
              cases htr : tail'.reverse with
              | nil =>
                have hlen : tail'.reverse.length = 0 := by rw [htr]; rfl
                rw [SimpleGraph.Walk.length_reverse] at hlen
                have hnil' : tail'.edges = [] := by
                  cases tail' with
                  | nil => rfl
                  | cons _ _ => simp at hlen
                rw [hnil'] at he₀_tail'; simp at he₀_tail'
              | cons h1 t1 =>
                have h2 : (SimpleGraph.Walk.cons huw tail).snd =
                    ((SimpleGraph.Walk.cons h1 t1).concat huw'.symm).snd := by
                  rw [← hC'eq, hC'_cat, htr]
                simpa [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.cons_append,
                  SimpleGraph.Walk.snd] using h2.symm
            rw [hsnd_eq, Sym2.eq_swap] at hEq
            exact hfirst hEq.symm
          refine ⟨u, w', tail', htail'_path, hlast, fun e he hne ↦ ?_⟩
          have he' : e ∈ (SimpleGraph.Walk.cons huw' tail').edges := by
            rw [← hrev, SimpleGraph.Walk.edges_reverse, List.mem_reverse]
            exact (SimpleGraph.Walk.rotate_edges C u hu).perm.mem_iff.mpr he
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
          exact he'.resolve_left (fun h ↦ hne (h.trans hlast))
  obtain ⟨u, v, q, hq, _, hsub⟩ := hrotate
  intro x cyc hcyc
  have hmem_q : ∀ {y z : V},
      (SimpleGraph.fromEdgeSet {e : Sym2 V | e ∈ C.edges ∧ e ≠ e₀}).Adj y z →
      s(y, z) ∈ q.edges := fun {y z} hadj ↦ by
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact hsub s(y, z) hadj.1.1 hadj.1.2
  let S : Finset V := cyc.support.toFinset
  have hSne : S.Nonempty := ⟨x, List.mem_toFinset.mpr cyc.start_mem_support⟩
  obtain ⟨yMax, hyMax_S, hyMax_max⟩ :=
    Finset.exists_max_image S (fun y ↦ q.support.idxOf y) hSne
  have hyMax_supp : yMax ∈ cyc.support := List.mem_toFinset.mp hyMax_S
  let cyc' := cyc.rotate yMax hyMax_supp
  have hcyc'_cyc : cyc'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hyMax_supp).mpr hcyc
  have h3 : 3 ≤ cyc'.length := hcyc'_cyc.three_le_length
  cases hc1 : cyc' with
  | nil => rw [hc1] at h3; simp at h3
  | @cons _ n₁ _ hyn₁ rest =>
    cases hrev : cyc'.reverse with
    | nil => exact (hcyc'_cyc.reverse.ne_nil hrev).elim
    | @cons _ n₂ _ hyn₂ rest' =>
      have hn₁_mem : n₁ ∈ S := List.mem_toFinset.mpr
        ((SimpleGraph.Walk.mem_support_rotate_iff cyc yMax hyMax_supp).mp
          (by
            change n₁ ∈ cyc'.support
            rw [hc1]
            exact List.mem_cons_of_mem _ rest.start_mem_support))
      have hn₂_mem : n₂ ∈ S := List.mem_toFinset.mpr
        ((SimpleGraph.Walk.mem_support_rotate_iff cyc yMax hyMax_supp).mp
          (by
            have h2 : n₂ ∈ cyc'.reverse.support := by
              rw [hrev]; exact List.mem_cons_of_mem _ rest'.start_mem_support
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2))
      have hn12 : n₁ ≠ n₂ := by
        intro hEq; subst hEq
        have htail_nd : (SimpleGraph.Walk.cons hyn₁ rest).support.tail.Nodup :=
          hc1 ▸ hcyc'_cyc.support_nodup
        have hrev_eq : cyc'.reverse = rest.reverse.concat hyn₁.symm := by
          rw [hc1, SimpleGraph.Walk.reverse_cons, ← SimpleGraph.Walk.concat_eq_append]
        have hrest_len : 2 ≤ rest.length := by
          rw [hc1, SimpleGraph.Walk.length_cons] at h3; omega
        cases hrr : rest.reverse with
        | nil => rw [← SimpleGraph.Walk.length_reverse, hrr] at hrest_len; simp at hrest_len
        | @cons _ p₂ _ hp₂ t₂ =>
          have hp₂_eq : p₂ = n₁ := by
            have h1 : (SimpleGraph.Walk.cons hyn₂ rest').snd =
                ((SimpleGraph.Walk.cons hp₂ t₂).concat hyn₁.symm).snd := by
              rw [← hrev, hrev_eq, hrr]
            simpa [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.cons_append,
              SimpleGraph.Walk.snd] using h1.symm
          subst hp₂_eq
          have hnd_rev : rest.reverse.support.Nodup := by
            rw [SimpleGraph.Walk.support_reverse, List.nodup_reverse]
            exact htail_nd
          rw [hrr, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_rev
          have ht₂_ne : t₂ ≠ .nil := by
            intro hnil; subst hnil
            have : rest.reverse.length = 1 := by rw [hrr]; rfl
            rw [SimpleGraph.Walk.length_reverse] at this; omega
          cases ht₂ : t₂ with
          | nil => exact ht₂_ne ht₂
          | @cons _ z _ _ t₃ =>
            have hnd2 := hnd_rev.2
            rw [ht₂, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd2
            exact hnd2.1 t₃.end_mem_support
      have hadj_idx : ∀ {y z : V}, s(y, z) ∈ q.edges →
          q.support.idxOf z + 1 = q.support.idxOf y ∨
          q.support.idxOf y + 1 = q.support.idxOf z := by
        intro y z hyz
        have hstep : ∀ {a' b' : V} (r : H.Walk a' b'), r.IsPath → s(y, z) ∈ r.edges →
            r.support.idxOf z + 1 = r.support.idxOf y ∨
            r.support.idxOf y + 1 = r.support.idxOf z := by
          intro a' b' r
          induction r with
          | nil => intro _ h; simp at h
          | @cons x₁ x₂ _ hx12 r' ih =>
            intro hr hmem
            have hnd := List.nodup_cons.mp hr.support_nodup
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
            rcases hmem with hEq | hmem'
            · have hx1 : (SimpleGraph.Walk.cons hx12 r').support.idxOf x₁ = 0 := by
                simp [SimpleGraph.Walk.support_cons]
              have hx2 : (SimpleGraph.Walk.cons hx12 r').support.idxOf x₂ = 1 := by
                rw [SimpleGraph.Walk.support_cons, List.idxOf_cons_ne _ hx12.ne]
                have : r'.support.idxOf x₂ = 0 := by
                  cases r' <;> simp [SimpleGraph.Walk.support_cons]
                rw [this]
              rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · right; rw [h1, h2, hx1, hx2]
              · left; rw [h1, h2, hx1, hx2]
            · have hy_r' : y ∈ r'.support :=
                SimpleGraph.Walk.fst_mem_support_of_mem_edges r' hmem'
              have hz_r' : z ∈ r'.support :=
                SimpleGraph.Walk.snd_mem_support_of_mem_edges r' hmem'
              have hne1 : x₁ ≠ y := fun h ↦ hnd.1 (h ▸ hy_r')
              have hne2 : x₁ ≠ z := fun h ↦ hnd.1 (h ▸ hz_r')
              rw [SimpleGraph.Walk.support_cons, List.idxOf_cons_ne _ hne1,
                List.idxOf_cons_ne _ hne2]
              rcases ih hr.of_cons hmem' with h1 | h2
              · left; omega
              · right; omega
        exact hstep q hq hyz
      have h1 : q.support.idxOf n₁ + 1 = q.support.idxOf yMax := by
        rcases hadj_idx (hmem_q hyn₁) with h | h
        · exact h
        · have hle := hyMax_max n₁ hn₁_mem; omega
      have h2 : q.support.idxOf n₂ + 1 = q.support.idxOf yMax := by
        rcases hadj_idx (hmem_q hyn₂) with h | h
        · exact h
        · have hle := hyMax_max n₂ hn₂_mem; omega
      have hidx_eq : q.support.idxOf n₁ = q.support.idxOf n₂ := by omega
      have hn₁_q : n₁ ∈ q.support :=
        SimpleGraph.Walk.snd_mem_support_of_mem_edges q (hmem_q hyn₁)
      have hn₂_q : n₂ ∈ q.support :=
        SimpleGraph.Walk.snd_mem_support_of_mem_edges q (hmem_q hyn₂)
      have hn1_eq_n2 : n₁ = n₂ := by
        have hlt1 : q.support.idxOf n₁ < q.support.length := List.idxOf_lt_length_iff.mpr hn₁_q
        have hlt2 : q.support.idxOf n₂ < q.support.length := List.idxOf_lt_length_iff.mpr hn₂_q
        have hg1 := List.getElem_idxOf hlt1
        have hg2 := List.getElem_idxOf hlt2
        rw [← hg1, ← hg2]
        congr 1
      exact hn12 hn1_eq_n2

end CycleSpaceHelpers

end Papers.arxiv_2608_04583
