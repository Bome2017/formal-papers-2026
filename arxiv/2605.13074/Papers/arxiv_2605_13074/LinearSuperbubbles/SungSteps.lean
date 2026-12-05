module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.SCCExtractProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.SungCorrectness
public import Papers.arxiv_2605_13074.LinearSuperbubbles.DAGProg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 2c-ii (Steps): Sung DAG Construction and Certified Word-RAM Loops

Constructs the compact `(C.length + 3)`-vertex Sung DAG `sungGraph G C rLoc` for an SCC `C`
rooted at `rLoc : Fin C.length`, proves it satisfies `IsSungDAG` and encodes all intra-`C` weak
superbubbles of `G` whenever `C[rLoc]` is not a strict interior vertex of any intra-`C` weak
superbubble, and implements the `O(|C| + |E(C)|)` Word-RAM passes (`buildSungPosProg`,
`emitSungRowsProg`, `emitSungExtProg`) constructing its arc list `sungPairs G C rLoc`.

## Main definitions

* `Papers.«arxiv-2605.13074».sungPos`, `Papers.«arxiv-2605.13074».sungPairs`,
  `Papers.«arxiv-2605.13074».sungGraph`, `Papers.«arxiv-2605.13074».sungWeakSuperbubbles`.
* `Papers.«arxiv-2605.13074».buildSungPosProg`, `Papers.«arxiv-2605.13074».emitSungRowsProg`,
  `Papers.«arxiv-2605.13074».emitSungExtProg`: standalone zero-work loop wrappers.

## Main results

* `Papers.«arxiv-2605.13074».isSungDAG_sungGraph`,
  `Papers.«arxiv-2605.13074».sungWeakSuperbubbles_spec`,
  `Papers.«arxiv-2605.13074».length_sungPairs_le`.
* `Papers.«arxiv-2605.13074».buildSungPos_spec`, `Papers.«arxiv-2605.13074».emitSungRows_spec`,
  `Papers.«arxiv-2605.13074».emitSungExt_spec`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pure Sung DAG pair list, `IsSungDAG`, and decoded weak superbubbles -/

/-- DFS reverse-finishing position on `indGraph G C` rooted at `rLoc`. -/
@[expose] def sungPos (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length)
    (x : Fin C.length) : ℕ :=
  (dfs (indGraph G C).adj C.length [rLoc]).finished.idxOf x

/-- Sung DAG arc pairs emitted for a single induced arc `(a, b)`. -/
@[expose] def sungArcPair (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length)
    (a b : Fin C.length) : List (Fin (C.length + 3) × Fin (C.length + 3)) :=
  let k := C.length
  if b = rLoc then
    [(⟨a.val, by omega⟩, ⟨k, by omega⟩)]
  else if sungPos G C rLoc a < sungPos G C rLoc b then
    [(⟨a.val, by omega⟩, ⟨b.val, by omega⟩)]
  else
    [(⟨a.val, by omega⟩, ⟨k + 2, by omega⟩), (⟨k + 1, by omega⟩, ⟨b.val, by omega⟩)]

/-- Sung DAG arc pairs emitted from all induced outgoing arcs of local vertex `a`. -/
@[expose] def sungArcRowPairs (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length)
    (a : Fin C.length) : List (Fin (C.length + 3) × Fin (C.length + 3)) :=
  ((indGraph G C).adj a).flatMap (sungArcPair G C rLoc a)

/-- All induced-arc contributions to the Sung DAG pair list. -/
@[expose] def sungArcPairs (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length) :
    List (Fin (C.length + 3) × Fin (C.length + 3)) :=
  (List.finRange C.length).flatMap (sungArcRowPairs G C rLoc)

/-- External-arc contributions for local vertex `a`. -/
@[expose] def sungExtPair (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length)
    (a : Fin C.length) : List (Fin (C.length + 3) × Fin (C.length + 3)) :=
  let k := C.length
  let inL : List (Fin (k + 3) × Fin (k + 3)) :=
    if hasExtInB G C a then
      if a = rLoc then
        [(⟨k + 1, by omega⟩, ⟨a.val, by omega⟩), (⟨k + 1, by omega⟩, ⟨k, by omega⟩)]
      else [(⟨k + 1, by omega⟩, ⟨a.val, by omega⟩)]
    else []
  let outL : List (Fin (k + 3) × Fin (k + 3)) :=
    if hasExtOutB G C a then
      if a = rLoc then
        [(⟨a.val, by omega⟩, ⟨k + 2, by omega⟩), (⟨k, by omega⟩, ⟨k + 2, by omega⟩)]
      else [(⟨a.val, by omega⟩, ⟨k + 2, by omega⟩)]
    else []
  inL ++ outL

/-- All external-arc contributions to the Sung DAG pair list. -/
@[expose] def sungExtPairs (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length) :
    List (Fin (C.length + 3) × Fin (C.length + 3)) :=
  (List.finRange C.length).flatMap (sungExtPair G C rLoc)

theorem sungExtPairs_eq (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length) :
    sungExtPairs G C rLoc = (List.finRange C.length).flatMap (sungExtPair G C rLoc) := rfl

/-- Complete Sung DAG arc pair list. -/
@[expose] def sungPairs (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length) :
    List (Fin (C.length + 3) × Fin (C.length + 3)) :=
  sungArcPairs G C rLoc ++ sungExtPairs G C rLoc

/-- Concrete `(C.length + 3)`-vertex Sung DAG constructed from `sungPairs G C rLoc`. -/
@[expose] def sungGraph (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length) : Graph :=
  ⟨C.length + 3, adjFromPairs (C.length + 3) (sungPairs G C rLoc)⟩

theorem length_sungArcPair_le (G : Graph) (C : List (Fin G.n)) (rLoc a b : Fin C.length) :
    (sungArcPair G C rLoc a b).length ≤ 2 := by
  dsimp only [sungArcPair]; split_ifs <;> simp

theorem length_sungArcRowPairs_le (G : Graph) (C : List (Fin G.n)) (rLoc a : Fin C.length) :
    (sungArcRowPairs G C rLoc a).length ≤ 2 * ((indGraph G C).adj a).length := by
  have hgo : ∀ l : List (Fin C.length),
      (l.flatMap (sungArcPair G C rLoc a)).length ≤ 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons b r ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := length_sungArcPair_le G C rLoc a b; omega
  exact hgo _

theorem length_sungArcPairs_le (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length) :
    (sungArcPairs G C rLoc).length ≤ 2 * (indPairs G C).length := by
  let adjC : Fin C.length → List (Fin C.length) := (indGraph G C).adj
  have htake : ∀ t ≤ C.length,
      (((List.finRange C.length).take t).flatMap (sungArcRowPairs G C rLoc)).length ≤
        2 * csrOffset adjC t := by
    intro t
    induction t with
    | zero => intro _; simp [csrOffset]
    | succ t ih =>
      intro ht
      have hlt : t < (List.finRange C.length).length := by simp; omega
      let tF : Fin C.length := ⟨t, by omega⟩
      rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
        List.flatMap_singleton, List.getElem_finRange]
      have h1 := ih (by omega)
      have h2 : (sungArcRowPairs G C rLoc tF).length ≤ 2 * (adjC tF).length :=
        length_sungArcRowPairs_le G C rLoc tF
      have h3 : csrOffset adjC (t + 1) = csrOffset adjC t + (adjC tF).length :=
        csrOffset_succ_fin' adjC tF
      change _ + (sungArcRowPairs G C rLoc tF).length ≤ _
      omega
  have hfull := htake C.length le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  have hm : csrOffset adjC C.length = (indPairs G C).length :=
    csrOffset_adjFromPairs_full (indPairs G C)
  dsimp only [sungArcPairs]; omega

theorem length_sungExtPair_le (G : Graph) (C : List (Fin G.n)) (rLoc a : Fin C.length) :
    (sungExtPair G C rLoc a).length ≤ if a = rLoc then 4 else 2 := by
  dsimp only [sungExtPair]
  by_cases ha : a = rLoc <;> cases hasExtInB G C a <;> cases hasExtOutB G C a <;> simp [ha]

theorem length_sungExtPairs_le (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length) :
    (sungExtPairs G C rLoc).length ≤ 2 * C.length + 2 := by
  have htake : ∀ t ≤ C.length,
      (((List.finRange C.length).take t).flatMap (sungExtPair G C rLoc)).length ≤
        2 * t + if rLoc.val < t then 2 else 0 := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hlt : t < (List.finRange C.length).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
        List.flatMap_singleton, List.getElem_finRange]
      have h1 := ih (by omega)
      have h2 := length_sungExtPair_le G C rLoc ⟨t, by omega⟩
      dsimp only [Fin.cast]
      by_cases heq : (⟨t, by omega⟩ : Fin C.length) = rLoc
      · have hv : t = rLoc.val := congrArg Fin.val heq
        simp only [heq, ↓reduceIte] at h2 ⊢
        split_ifs at h1 ⊢ <;> omega
      · have hv : t ≠ rLoc.val := fun h => heq (Fin.ext h)
        simp only [heq, ↓reduceIte] at h2
        split_ifs at h1 ⊢ <;> omega
  have hfull := htake C.length le_rfl
  rw [List.take_of_length_le (by simp), ite_eq_left rLoc.isLt] at hfull
  exact hfull

theorem length_sungPairs_le (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length) :
    (sungPairs G C rLoc).length ≤ 2 * (indPairs G C).length + 2 * C.length + 2 := by
  rw [sungPairs, List.length_append]
  have := length_sungArcPairs_le G C rLoc
  have := length_sungExtPairs_le G C rLoc
  omega

/-- `sungGraph G C rLoc` satisfies `IsSungDAG G C rLoc (indGraph G C).adj`. -/
theorem isSungDAG_sungGraph (G : Graph) {C : List (Fin G.n)} (hnd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v) (rLoc : Fin C.length) :
    IsSungDAG G C rLoc (indGraph G C).adj (sungGraph G C rLoc) where
  n_eq := rfl
  adj_iff := by
    have hind := isInducedSubgraph_indGraph G hnd
    have hpos := posC_props hnd hC_scc rLoc hind
    dsimp only; intro (u : Fin (C.length + 3)) (v : Fin (C.length + 3))
    change v ∈ adjFromPairs (C.length + 3) (sungPairs G C rLoc) u ↔ _
    rw [mem_adjFromPairs_iff]
    simp only [sungPairs, sungArcPairs, sungExtPairs, List.mem_append, List.mem_flatMap,
      List.mem_finRange, true_and]
    have hrow : ∀ a : Fin C.length, (u, v) ∈ sungArcRowPairs G C rLoc a ↔
        ∃ b ∈ (indGraph G C).adj a, (u, v) ∈ sungArcPair G C rLoc a b :=
      fun _ => List.mem_flatMap
    simp only [hrow]
    constructor
    · rintro (⟨a, b, hab, hmem⟩ | ⟨a, hmem⟩)
      · dsimp only [sungArcPair] at hmem
        split_ifs at hmem with hbr hlt
        · subst hbr
          simp only [List.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at hmem
          exact Or.inr (Or.inl ⟨a, hab, hmem.1, hmem.2⟩)
        · simp only [List.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at hmem
          exact Or.inl ⟨a, b, hab, hlt, hmem.1, hmem.2⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.ext_iff] at hmem
          rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, Nat.le_of_not_lt hlt, hbr,
              Or.inl ⟨h1, h2⟩⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, Nat.le_of_not_lt hlt, hbr,
              Or.inr ⟨h1, h2⟩⟩))
      · dsimp only [sungExtPair] at hmem
        rw [List.mem_append] at hmem
        rcases hmem with hin | hout
        · split_ifs at hin with hbi har
          · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Fin.ext_iff] at hin
            rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, (hasExtInB_eq_true_iff G C a).mp hbi,
                h1, Or.inl h2⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, (hasExtInB_eq_true_iff G C a).mp hbi,
                h1, Or.inr ⟨har, h2⟩⟩)))
          · simp only [List.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at hin
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, (hasExtInB_eq_true_iff G C a).mp hbi,
              hin.1, Or.inl hin.2⟩)))
          · simp at hin
        · split_ifs at hout with hbo har
          · simp only [List.mem_cons, List.not_mem_nil, or_false,
              Prod.mk.injEq, Fin.ext_iff] at hout
            rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, (hasExtOutB_eq_true_iff G C a).mp hbo,
                h2, Or.inl h1⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, (hasExtOutB_eq_true_iff G C a).mp hbo,
                h2, Or.inr ⟨har, h1⟩⟩)))
          · simp only [List.mem_singleton, Prod.mk.injEq, Fin.ext_iff] at hout
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, (hasExtOutB_eq_true_iff G C a).mp hbo,
              hout.2, Or.inl hout.1⟩)))
          · simp at hout
    · rintro (⟨a, b, hab, hlt, hu, hv⟩ | ⟨a, hab, hu, hv⟩ | ⟨a, b, hab, hle, hbr, huv⟩ |
        ⟨a, hei, hu, hv⟩ | ⟨a, heo, hv, hu⟩)
      · left; refine ⟨a, b, hab, ?_⟩
        have hbr : b ≠ rLoc := fun h => by subst h; have := hpos.2.2.2.2.2; omega
        have hplt : sungPos G C rLoc a < sungPos G C rLoc b := hlt
        simp only [sungArcPair, hbr, ↓reduceIte, hplt, List.mem_singleton, Prod.mk.injEq,
          Fin.ext_iff]
        exact ⟨hu, hv⟩
      · left; refine ⟨a, rLoc, hab, ?_⟩
        simp only [sungArcPair, ↓reduceIte, List.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        exact ⟨hu, hv⟩
      · left; refine ⟨a, b, hab, ?_⟩
        have hnotlt : ¬sungPos G C rLoc a < sungPos G C rLoc b := Nat.not_lt.mpr hle
        simp only [sungArcPair, hbr, ↓reduceIte, hnotlt, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq, Fin.ext_iff]
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      · right; refine ⟨a, ?_⟩
        have hbi : hasExtInB G C a = true := (hasExtInB_eq_true_iff G C a).mpr hei
        simp only [sungExtPair, hbi, ↓reduceIte, List.mem_append]; left
        rcases hv with hv1 | ⟨rfl, hv2⟩
        · split_ifs
          · simp only [List.mem_cons, Prod.mk.injEq, Fin.ext_iff]; exact Or.inl ⟨hu, hv1⟩
          · simp only [List.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; exact ⟨hu, hv1⟩
        · simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, Fin.ext_iff]
          exact Or.inr (Or.inl ⟨hu, hv2⟩)
      · right; refine ⟨a, ?_⟩
        have hbo : hasExtOutB G C a = true := (hasExtOutB_eq_true_iff G C a).mpr heo
        simp only [sungExtPair, hbo, ↓reduceIte, List.mem_append]; right
        rcases hu with hu1 | ⟨rfl, hu2⟩
        · split_ifs
          · simp only [List.mem_cons, Prod.mk.injEq, Fin.ext_iff]; exact Or.inl ⟨hu1, hv⟩
          · simp only [List.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; exact ⟨hu1, hv⟩
        · simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, Fin.ext_iff]
          exact Or.inr (Or.inl ⟨hu2, hv⟩)

/-- Decode a candidate pair `(u, v)` from `dagSuperbubbles (sungGraph G C rLoc)` into a global
intra-`C` pair `(C[u], C[t])`, rejecting virtual vertices and the degenerate `(rLoc, r₂)` pair. -/
@[expose] def decodeSungPair (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length)
    (p : Fin (C.length + 3) × Fin (C.length + 3)) : Option (Fin G.n × Fin G.n) :=
  if hu : p.1.val < C.length then
    if hv : p.2.val < C.length then
      some (C[p.1.val]'hu, C[p.2.val]'hv)
    else if p.2.val = C.length then
      if p.1.val = rLoc.val then none else some (C[p.1.val]'hu, C[rLoc])
    else none
  else none

theorem decodeSungPair_eq (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length)
    (p : Fin (C.length + 3) × Fin (C.length + 3)) :
    decodeSungPair G C rLoc p =
      if hu : p.1.val < C.length then
        if hv : p.2.val < C.length then some (C[p.1.val]'hu, C[p.2.val]'hv)
        else if p.2.val = C.length then
          if p.1.val = rLoc.val then none else some (C[p.1.val]'hu, C[rLoc])
        else none
      else none := rfl

/-- Exact list of intra-`C` weak superbubbles decoded from `dagSuperbubbles (sungGraph G C rLoc)`.
-/
@[expose] def sungWeakSuperbubbles (G : Graph) (C : List (Fin G.n)) (rLoc : Fin C.length) :
    List (Fin G.n × Fin G.n) :=
  (dagSuperbubbles (sungGraph G C rLoc)).filterMap (decodeSungPair G C rLoc)

/-- Exact specification of `sungWeakSuperbubbles G C rLoc`: `Nodup`, length `≤ C.length`, and exact
membership equivalence with intra-`C` weak superbubbles whenever `C[rLoc]` is not a strict interior
vertex of any intra-`C` weak superbubble. -/
theorem sungWeakSuperbubbles_spec (G : Graph) {C : List (Fin G.n)} (hnd : C.Nodup)
    (hC_scc : ∀ u ∈ C, ∀ v, v ∈ C ↔ StronglyConnected G.adj u v) (rLoc : Fin C.length)
    (hwit : ∀ s t : Fin C.length, s ≠ t →
      IsWeakSuperbubbleSimplified (toDigraph G) C[s] C[t] →
      C[rLoc] ∈ (weakSuperbubbleComponent (toDigraph G) C[s] C[t]).verts →
        rLoc = s ∨ rLoc = t) :
    (sungWeakSuperbubbles G C rLoc).Nodup ∧
    (sungWeakSuperbubbles G C rLoc).length ≤ C.length ∧
    ∀ s t : Fin G.n, (s, t) ∈ sungWeakSuperbubbles G C rLoc ↔
      s ∈ C ∧ t ∈ C ∧ IsWeakSuperbubbleSimplified (toDigraph G) s t := by
  have hind := isInducedSubgraph_indGraph G hnd
  have hD := isSungDAG_sungGraph G hnd hC_scc rLoc
  have hacyc := isDigraphAcyclic_of_isSungDAG hnd hC_scc rLoc hind hD
  have hdag := dagSuperbubbles_spec (G := sungGraph G C rLoc) hacyc
  have hpos := posC_props hnd hC_scc rLoc hind
  have hno_to_r : ∀ (u v : Fin (C.length + 3)),
      IsWeakSuperbubbleSimplified (toDigraph (sungGraph G C rLoc)) u v →
      u.val < C.length → v.val ≠ rLoc.val := by
    intro u v hws hu hvr
    obtain ⟨p, hp⟩ := hws.1.2.1
    let adjC : Fin C.length → List (Fin C.length) := (indGraph G C).adj
    have hphi_u : sungPhi rLoc adjC (D := sungGraph G C rLoc) u =
        (dfs adjC C.length [rLoc]).finished.idxOf ⟨u.val, hu⟩ + 1 := by
      have h := sungPhi_eq (D := sungGraph G C rLoc) rLoc adjC u
      simp only [hu, ↓reduceDIte] at h; exact h
    have hphi_v : sungPhi rLoc adjC (D := sungGraph G C rLoc) v = 1 := by
      have hv_lt : v.val < C.length := by rw [hvr]; exact rLoc.isLt
      have hv_eq : (⟨v.val, hv_lt⟩ : Fin C.length) = rLoc := Fin.ext hvr
      have h := sungPhi_eq (D := sungGraph G C rLoc) rLoc adjC v
      simp only [hv_lt, ↓reduceDIte, hv_eq] at h
      have hr0 : (dfs adjC C.length [rLoc]).finished.idxOf rLoc = 0 := hpos.2.2.2.2.2
      rw [hr0] at h; exact h
    have hle : sungPhi rLoc adjC (D := sungGraph G C rLoc) u ≤
        sungPhi rLoc adjC (D := sungGraph G C rLoc) v :=
      sungPhi_mono hnd hC_scc rLoc hind hD (reflTransGen_of_isDiwalk hp.2)
    rw [hphi_u, hphi_v] at hle
    have hle0 : (dfs adjC C.length [rLoc]).finished.idxOf ⟨u.val, hu⟩ = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hle)
    have hu_r : (⟨u.val, hu⟩ : Fin C.length) = rLoc :=
      hpos.2.2.2.2.1 _ _ (by rw [hpos.2.2.2.2.2]; exact hle0)
    exact hws.1.1 (Fin.ext ((congrArg Fin.val hu_r).trans hvr.symm))
  have hmem : ∀ s t : Fin G.n, (s, t) ∈ sungWeakSuperbubbles G C rLoc ↔
      s ∈ C ∧ t ∈ C ∧ IsWeakSuperbubbleSimplified (toDigraph G) s t := by
    intro s t
    unfold sungWeakSuperbubbles
    refine List.mem_filterMap.trans ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, huv_dag, hdec⟩
      have hwsD : IsWeakSuperbubbleSimplified (toDigraph (sungGraph G C rLoc)) u v :=
        (hdag.2 u v).mp huv_dag
      dsimp only [decodeSungPair] at hdec
      by_cases hu : u.val < C.length
      · rw [dite_eq_left hu] at hdec
        by_cases hv : v.val < C.length
        · rw [dite_eq_left hv] at hdec
          simp only [Option.some.injEq, Prod.mk.injEq] at hdec
          rcases hdec with ⟨rfl, rfl⟩
          have hvr : (⟨v.val, hv⟩ : Fin C.length) ≠ rLoc := fun h =>
            hno_to_r u v hwsD hu (congrArg (Fin.val (n := C.length)) h)
          have hne : (⟨u.val, hu⟩ : Fin C.length) ≠ ⟨v.val, hv⟩ := fun h =>
            hwsD.1.1 (Fin.ext (congrArg (Fin.val (n := C.length)) h))
          have hsu : (⟨u.val, by rw [hD.n_eq]; omega⟩ : Fin (sungGraph G C rLoc).n) = u :=
            Fin.ext rfl
          have hsex : sungExit hD.n_eq rLoc ⟨v.val, hv⟩ = v := by
            simp only [sungExit_eq, hvr, ↓reduceIte]; exact Fin.ext rfl
          have hwsG := isWeakSuperbubble_of_sungDAG hnd hC_scc rLoc hind hD hne (by
            simpa [hsu, hsex] using hwsD)
          exact ⟨List.getElem_mem hu, List.getElem_mem hv, hwsG⟩
        · rw [dite_eq_right hv] at hdec
          by_cases hvk : v.val = C.length
          · rw [ite_eq_left hvk] at hdec
            by_cases hur : u.val = rLoc.val
            · rw [ite_eq_left hur] at hdec; simp at hdec
            · rw [ite_eq_right hur] at hdec
              simp only [Option.some.injEq, Prod.mk.injEq] at hdec
              rcases hdec with ⟨rfl, rfl⟩
              have hne : (⟨u.val, hu⟩ : Fin C.length) ≠ rLoc := fun h =>
                hur (congrArg (Fin.val (n := C.length)) h)
              have hsu : (⟨u.val, by rw [hD.n_eq]; omega⟩ : Fin (sungGraph G C rLoc).n) = u :=
                Fin.ext rfl
              have hsex : sungExit hD.n_eq rLoc rLoc = v := by
                simp only [sungExit_eq, ↓reduceIte]; exact Fin.ext hvk.symm
              have hwsG := isWeakSuperbubble_of_sungDAG hnd hC_scc rLoc hind hD hne (by
                simpa [hsu, hsex] using hwsD)
              exact ⟨List.getElem_mem hu, List.getElem_mem rLoc.isLt, hwsG⟩
          · rw [ite_eq_right hvk] at hdec; simp at hdec
      · rw [dite_eq_right hu] at hdec; simp at hdec
    · rintro ⟨hsC, htC, hwsG⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsC
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem htC
      let a : Fin C.length := ⟨i, hi⟩
      let b : Fin C.length := ⟨j, hj⟩
      have hab : a ≠ b := fun h =>
        hwsG.1.1 (by have hij : i = j := congrArg Fin.val h; subst hij; rfl)
      have hwsD := (isWeakSuperbubble_sungDAG_iff_of_not_interior hnd hC_scc rLoc hind hD hab
        (hwit a b hab)).mpr hwsG
      refine ⟨(⟨a.val, by omega⟩, sungExit hD.n_eq rLoc b), (hdag.2 _ _).mpr hwsD, ?_⟩
      have hsex : (sungExit hD.n_eq rLoc b : Fin (C.length + 3)) =
          if b = rLoc then ⟨C.length, by omega⟩ else ⟨b.val, by omega⟩ :=
        sungExit_eq hD.n_eq rLoc b
      rw [hsex]
      dsimp only [decodeSungPair]
      by_cases hbr : b = rLoc
      · have hij : i ≠ j := fun h => hab (Fin.ext h)
        have hjeq : rLoc.val = j := (congrArg Fin.val hbr).symm
        simp [hbr, a.isLt, a, hjeq, hij]
      · simp [hbr, a.isLt, b.isLt, a, b]
  have hnd_fst : ((sungWeakSuperbubbles G C rLoc).map Prod.fst).Nodup := by
    have hgo : ∀ l : List (Fin (C.length + 3) × Fin (C.length + 3)),
        l.Nodup → (∀ p ∈ l, IsWeakSuperbubbleSimplified (toDigraph (sungGraph G C rLoc)) p.1 p.2) →
        ((l.filterMap (decodeSungPair G C rLoc)).map Prod.fst).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons p r ih =>
        intro hnd_l hall_l
        rw [List.nodup_cons] at hnd_l
        have hr := ih hnd_l.2 (fun q hq => hall_l q (List.mem_cons_of_mem _ hq))
        rw [List.filterMap_cons]
        cases hp : decodeSungPair G C rLoc p with
        | none => exact hr
        | some st =>
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem_fst => ?_, hr⟩
          rw [List.mem_map] at hmem_fst
          obtain ⟨st', hst', hfst_eq⟩ := hmem_fst
          rw [List.mem_filterMap] at hst'
          obtain ⟨q, hqr, hq_dec⟩ := hst'
          have hdec_fst : ∀ (x : Fin (C.length + 3) × Fin (C.length + 3)) (y : Fin G.n × Fin G.n),
              decodeSungPair G C rLoc x = some y →
              ∃ hx : x.1.val < C.length, y.1 = C[x.1.val]'hx := by
            intro x y hxy; dsimp only [decodeSungPair] at hxy
            split_ifs at hxy with hx1 hx2 hx3 hx4 <;>
              simp only [Option.some.injEq] at hxy
            · exact ⟨hx1, (congrArg Prod.fst hxy).symm⟩
            · exact ⟨hx1, (congrArg Prod.fst hxy).symm⟩
          obtain ⟨hp1, hst1⟩ := hdec_fst p st hp
          obtain ⟨hq1, hst2⟩ := hdec_fst q st' hq_dec
          have hCeq : C[p.1.val]'hp1 = C[q.1.val]'hq1 := by rw [← hst1, ← hst2, hfst_eq]
          have hidx_eq : (⟨p.1.val, hp1⟩ : Fin C.length) = ⟨q.1.val, hq1⟩ :=
            (List.nodup_iff_injective_getElem.mp hnd) hCeq
          have hpq1 : p.1 = q.1 := Fin.ext (congrArg (Fin.val (n := C.length)) hidx_eq)
          have hp_ws := hall_l p List.mem_cons_self
          have hq_ws := hall_l q (List.mem_cons_of_mem _ hqr)
          have hpq2 : p.2 = q.2 := weakSuperbubble_exit_unique (by rwa [hpq1] at hp_ws) hq_ws
          exact hnd_l.1 (Prod.ext hpq1 hpq2 ▸ hqr)
    exact hgo _ hdag.1 (fun p hp => (hdag.2 p.1 p.2).mp hp)
  have hnd_out : (sungWeakSuperbubbles G C rLoc).Nodup := List.Nodup.of_map Prod.fst hnd_fst
  have hlen_out : (sungWeakSuperbubbles G C rLoc).length ≤ C.length := by
    have hsub : ((sungWeakSuperbubbles G C rLoc).map Prod.fst).toFinset ⊆ C.toFinset := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨⟨s, t⟩, hst, rfl⟩ := hx
      exact List.mem_toFinset.mpr ((hmem s t).mp hst).1
    have hc := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd_fst, List.length_map, List.toFinset_card_of_nodup hnd] at hc
    exact hc
  exact ⟨hnd_out, hlen_out, hmem⟩

/-! ### Pass 1: Reverse-finishing position array `posB` from `dfsVisitProg` output `finB` -/

/-- Populate `posB[finB[q]] := k - 1 - q` across `q = 0 .. k - 1`. -/
def buildSungPosStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((finB, posB), k), q) => do
    let v ← Memory.read (finB + q)
    Memory.write (posB + v) (k - 1 - q)
    pure (q + 1)

/-- Realization precondition for `buildSungPosStep`. -/
@[expose] def buildSungPosSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let (((finB, posB), k), q) := d
  q < k ∧ Fits w (finB + q) ∧ Fits w (posB + s.mem (finB + q)) ∧ Fits w k ∧ Fits w 1

theorem buildSungPosStep_realizes :
    Realizes .exact buildSungPosStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) buildSungPosSafe (fun _ _ => 0) := by
  unfold buildSungPosStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨fB, pB⟩, k⟩, q⟩
    dsimp only [buildSungPosSafe] at h ⊢
    obtain ⟨hqk, h1, h2, hk, hf1⟩ := h
    first
    | exact h1 | exact h2 | exact hk.of_le (by omega) | omega)

/-- Standalone loop wrapper for `buildSungPosStep`. -/
@[expose] def buildSungPosProg : ((ℕ × ℕ) × ℕ) → Memory.Prog ℕ
  | env => iterate buildSungPosStep env env.2 0

theorem buildSungPosProg_realizes :
    Realizes .exact buildSungPosProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe buildSungPosStep buildSungPosSafe w d d.2 0 s)
      (fun _ _ => 0) := by
  unfold buildSungPosProg
  realize [buildSungPosStep_realizes]
  exact h

theorem buildSungPos_spec {w k finB posB : ℕ} {ord : List (Fin k)}
    (hnd : ord.Nodup) (hlen : ord.length = k)
    (hdisj : finB + k ≤ posB) (hfit : Fits w (max (posB + k) 1))
    {s : Memory.State} (hfr : posB + k ≤ s.frontier)
    (hfin : FinAt ord.reverse finB s.mem) :
    let prog := iterate buildSungPosStep ((finB, posB), k) k 0
    let t := (Memory.spec 0).clientState s prog
    iterationSafe buildSungPosStep buildSungPosSafe w ((finB, posB), k) k 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * k ∧
    t.frontier = s.frontier ∧
    (∀ x : Fin k, t.mem (posB + x.val) = ord.idxOf x) ∧
    (∀ addr, addr < posB ∨ posB + k ≤ addr → t.mem addr = s.mem addr) := by
  have hall_mem : ∀ x : Fin k, x ∈ ord := by
    have hcard : ord.toFinset.card = Fintype.card (Fin k) := by
      rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
    have huniv : ord.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
    intro x; exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ x)
  have hgo : ∀ (rem q : ℕ) (t : Memory.State),
      (hsum : q + rem = k) → t.frontier = s.frontier →
      (∀ i (hi : i < q), t.mem (posB + (ord.reverse[i]'(by rw [List.length_reverse]; omega)).val) =
        k - 1 - i) →
      (∀ addr, addr < posB ∨ posB + k ≤ addr → t.mem addr = s.mem addr) →
      let prog := iterate buildSungPosStep ((finB, posB), k) rem q
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe buildSungPosStep buildSungPosSafe w ((finB, posB), k) rem q t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 2 * rem ∧
      tEnd.frontier = s.frontier ∧
      (∀ i (hi : i < k), tEnd.mem (posB + (ord.reverse[i]'(by rw [List.length_reverse]; omega)).val)
        = k - 1 - i) ∧
      (∀ addr, addr < posB ∨ posB + k ≤ addr → tEnd.mem addr = s.mem addr) := by
    intro rem
    induction rem with
    | zero =>
      intro q t hsum hfr_t hdone hout
      have hq : q = k := by omega
      subst hq
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure, hfr_t],
        fun i hi => by unfold iterate; rw [clientState_pure]; exact hdone i hi,
        fun addr ha => by unfold iterate; rw [clientState_pure]; exact hout addr ha⟩
    | succ rem ih =>
      intro q t hsum hfr_t hdone hout
      have hq_lt : q < k := by omega
      have hq_rev : q < ord.reverse.length := by rw [List.length_reverse]; omega
      set vF : Fin k := ord.reverse[q]'hq_rev
      have hv_mem : t.mem (finB + q) = vF.val :=
        (hout _ (Or.inl (by omega))).trans (hfin q hq_rev)
      set t1 : Memory.State := ⟨Function.update t.mem (posB + vF.val) (k - 1 - q), t.frontier⟩
      have hres1 : (Memory.spec 0).clientResult t (buildSungPosStep (((finB, posB), k), q)) =
          q + 1 := by
        unfold buildSungPosStep; rw [clientResult_bind_read, hv_mem, clientResult_bind_write,
          clientResult_pure]
      have hst1 : (Memory.spec 0).clientState t (buildSungPosStep (((finB, posB), k), q)) = t1 := by
        unfold buildSungPosStep; rw [clientState_bind_read, hv_mem, clientState_bind_write,
          clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (buildSungPosStep (((finB, posB), k), q))) := by
        unfold buildSungPosStep
        refine validHistory_read_bind (by omega) ?_
        rw [hv_mem]
        exact validHistory_write_bind (by have := vF.isLt; omega) (hfit.of_le (by omega))
          (validHistory_pure _ _ _)
      have hmc1 : memoryCost (buildSungPosStep (((finB, posB), k), q)) t = 2 := by
        unfold buildSungPosStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
      have hsafe1 : buildSungPosSafe w (((finB, posB), k), q) t := by
        dsimp only [buildSungPosSafe]; rw [hv_mem]
        exact ⟨hq_lt, hfit.of_le (by omega), hfit.of_le (by have := vF.isLt; omega),
          hfit.of_le (by omega), hfit.of_le (by omega)⟩
      have hnd_rev : ord.reverse.Nodup := List.nodup_reverse.mpr hnd
      have hih := ih (q + 1) t1 (by omega) hfr_t (fun i hi => by
        dsimp only [t1]
        by_cases hiq : i = q
        · subst hiq; rw [Function.update_self]
        · have hne : (ord.reverse[i]'(by rw [List.length_reverse]; omega)).val ≠ vF.val :=
            fun heq => hiq (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_rev)
              (a₁ := ⟨i, by rw [List.length_reverse]; omega⟩) (a₂ := ⟨q, hq_rev⟩) (Fin.ext heq)))
          rw [Function.update_of_ne (by omega)]; exact hdone i (by omega))
        (fun addr ha => by
          dsimp only [t1]
          rw [Function.update_of_ne (by have := vF.isLt; omega)]
          exact hout addr ha)
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hmc1, hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
  have hres := hgo k 0 s (Nat.zero_add _) rfl (fun _ h => by omega) (fun _ _ => rfl)
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun x => ?_, hres.2.2.2.2.2⟩
  have hx_lt : ord.idxOf x < k := by
    have := List.idxOf_lt_length_of_mem (hall_mem x); omega
  set j := k - 1 - ord.idxOf x
  have hj_lt : j < k := by omega
  have hget : ord.reverse[j]'(by rw [List.length_reverse]; omega) = x := by
    rw [List.getElem_reverse]
    have hidx_eq : ord.length - 1 - j = ord.idxOf x := by omega
    simp only [hidx_eq]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hall_mem x))
  have h1 := hres.2.2.2.2.1 j hj_lt
  rw [hget] at h1
  rw [h1]; omega

/-! ### Pass 2: Emit Sung DAG pairs for all induced arcs (`emitSungRowsProg`) -/

private def emitSungArcStep :
    (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((((indEdgeB, posB), (pairB, k)), (rLoc, a, pa)), (j, jEnd, pCnt)) => do
    let b ← Memory.read (indEdgeB + j)
    if b = rLoc then
      Memory.write (pairB + pCnt + pCnt) a
      Memory.write (pairB + pCnt + pCnt + 1) k
      pure (j + 1, jEnd, pCnt + 1)
    else
      let pb ← Memory.read (posB + b)
      if pa < pb then
        Memory.write (pairB + pCnt + pCnt) a
        Memory.write (pairB + pCnt + pCnt + 1) b
        pure (j + 1, jEnd, pCnt + 1)
      else
        Memory.write (pairB + pCnt + pCnt) a
        Memory.write (pairB + pCnt + pCnt + 1) (k + 2)
        Memory.write (pairB + pCnt + pCnt + 2) (k + 1)
        Memory.write (pairB + pCnt + pCnt + 3) b
        pure (j + 1, jEnd, pCnt + 2)

private def emitSungArcSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((indEdgeB, posB), (pairB, k)), (_rLoc, _a, _pa)), (j, _jEnd, pCnt)) := d
  let b := s.mem (indEdgeB + j)
  Fits w (indEdgeB + j) ∧ Fits w (posB + b) ∧ Fits w (pairB + 2 * pCnt + 3) ∧
  Fits w (k + 2) ∧ Fits w (j + 1) ∧ Fits w (pCnt + 2)

private theorem emitSungArcStep_realizes :
    Realizes .exact emitSungArcStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ)) emitSungArcSafe (fun _ _ => 0) := by
  unfold emitSungArcStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨ieB, pB⟩, ⟨prB, k⟩⟩, ⟨rL, a, pa⟩⟩, ⟨j, jEnd, pC⟩⟩
    dsimp only [emitSungArcSafe] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    first
    | exact h1 | exact h2 | exact h3.of_le (by omega) | exact h4.of_le (by omega)
    | exact h5)

private theorem memoryCost_emitSungArcStep_le
    (x : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (emitSungArcStep x) s ∧ memoryCost (emitSungArcStep x) s ≤ 6 := by
  rcases x with ⟨⟨⟨⟨ieB, pB⟩, ⟨prB, k⟩⟩, ⟨rL, a, pa⟩⟩, ⟨j, jEnd, pC⟩⟩
  unfold emitSungArcStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
  · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
    · rw [memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, clientState_write,
        memoryCost_bind', memoryCost_write, memoryCost_pure]; omega

/-- Emit Sung DAG pairs for all outgoing induced arcs of local vertex `a`. -/
def emitSungRowStep : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((indOffB, indEdgeB), (posB, pairB)), (k, rLoc)), (a, pCnt)) => do
    let pa ← Memory.read (posB + a)
    let j0 ← Memory.read (indOffB + a)
    let j1 ← Memory.read (indOffB + a + 1)
    let (_, _, pCnt') ← boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitSungArcStep
      (((indEdgeB, posB), (pairB, k)), (rLoc, a, pa)) (j1 - j0) (j0, j1, pCnt)
    pure (a + 1, pCnt')

/-- Realization precondition for `emitSungRowStep`. -/
@[expose] def emitSungRowSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((indOffB, indEdgeB), (posB, pairB)), (k, _rLoc)), (a, pCnt)) := d
  let j0 := s.mem (indOffB + a)
  let j1 := s.mem (indOffB + a + 1)
  a < k ∧ j0 ≤ j1 ∧ Fits w (posB + k) ∧ Fits w (indOffB + a + 1) ∧ Fits w (indEdgeB + j1) ∧
  Fits w (pairB + 2 * (pCnt + 2 * (j1 - j0)) + 3) ∧ Fits w (k + 2) ∧ Fits w (a + 1) ∧
  (∀ j, j0 ≤ j → j < j1 → s.mem (indEdgeB + j) < k) ∧ indEdgeB + j1 ≤ pairB

theorem emitSungRowStep_realizes :
    Realizes .exact emitSungRowStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) emitSungRowSafe (fun _ _ => 0) := by
  unfold emitSungRowStep
  have hpos : ∀ x s, 1 ≤ memoryCost (emitSungArcStep x) s := fun x s =>
    (memoryCost_emitSungArcStep_le x s).1
  realize [emitSungArcStep_realizes, hpos]
  all_goals (
    rcases d with ⟨⟨⟨⟨ioB, ieB⟩, ⟨pB, prB⟩⟩, ⟨k, rL⟩⟩, ⟨a, pC⟩⟩
    dsimp only [emitSungRowSafe] at h ⊢
    obtain ⟨hak, hj01, hfp, hfo, hfe, hfpr, hfk, hfa, hlt_e, hdisj⟩ := h
    first
    | exact hfp.of_le (by omega)
    | exact hfo.of_le (by omega)
    | ( intro _
        have hgo : ∀ (rem j pc : ℕ) (t : Memory.State),
            j + rem = s.mem (ioB + a + 1) →
            pc + 2 * rem ≤ pC + 2 * (s.mem (ioB + a + 1) - s.mem (ioB + a)) →
            (∀ q, j ≤ q → q < s.mem (ioB + a + 1) → t.mem (ieB + q) < k) →
            whileSafe (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitSungArcStep emitSungArcSafe w
              (((ieB, pB), (prB, k)), (rL, a, s.mem (pB + a))) rem
              (j, s.mem (ioB + a + 1), pc) t := by
          intro rem
          induction rem with
          | zero => intro j pc t hsum _ _; unfold whileSafe; dsimp only; omega
          | succ rem ih =>
            intro j pc t hsum hpc hlt_t
            unfold whileSafe
            have hlt : j < s.mem (ioB + a + 1) := by omega
            rw [ite_eq_left hlt]
            have hbe : t.mem (ieB + j) < k := hlt_t j le_rfl hlt
            refine ⟨⟨hfe.of_le (by omega), hfp.of_le (by omega), hfpr.of_le (by omega), hfk,
              hfe.of_le (by omega), hfpr.of_le (by omega)⟩, ?_⟩
            unfold emitSungArcStep
            rw [clientResult_bind_read, clientState_bind_read]
            split_ifs
            · rw [clientResult_bind_write, clientState_bind_write,
                clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              exact ih (j + 1) (pc + 1) _ (by omega) (by omega) (fun q hq1 hq2 => by
                dsimp only
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hlt_t q (by omega) hq2)
            · rw [clientResult_bind_read, clientState_bind_read]
              split_ifs
              · rw [clientResult_bind_write, clientState_bind_write,
                  clientResult_bind_write, clientState_bind_write,
                  clientResult_pure, clientState_pure]
                exact ih (j + 1) (pc + 1) _ (by omega) (by omega) (fun q hq1 hq2 => by
                  dsimp only
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  exact hlt_t q (by omega) hq2)
              · rw [clientResult_bind_write, clientState_bind_write,
                  clientResult_bind_write, clientState_bind_write,
                  clientResult_bind_write, clientState_bind_write,
                  clientResult_bind_write, clientState_bind_write,
                  clientResult_pure, clientState_pure]
                exact ih (j + 1) (pc + 2) _ (by omega) (by omega) (fun q hq1 hq2 => by
                  dsimp only
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                    Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                  exact hlt_t q (by omega) hq2)
        exact whileSafe_mono (s₁ := emitSungArcSafe)
          (s₂ := fun w x s_1 => emitSungArcSafe w
            ((((ieB, pB), prB, k), rL, a, s.mem (pB + a)), x.2.1, x.2.2.1, x.2.2.2) s_1)
          (fun _ _ hs => hs)
          (hgo (s.mem (ioB + a + 1) - s.mem (ioB + a)) (s.mem (ioB + a)) pC s
            (by omega) (by omega) hlt_e)))

/-- Standalone loop wrapper for `emitSungRowStep`. -/
@[expose] def emitSungRowsProg : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | env => iterate emitSungRowStep env env.2.1 (0, 0)

theorem emitSungRowsProg_realizes :
    Realizes .exact emitSungRowsProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe emitSungRowStep emitSungRowSafe w d d.2.1 (0, 0) s)
      (fun _ _ => 0) := by
  unfold emitSungRowsProg
  realize [emitSungRowStep_realizes]
  exact h

theorem emitSungRows_spec (G : Graph) {C : List (Fin G.n)} (rLoc : Fin C.length)
    {w indOffB indEdgeB posB pairB : ℕ}
    (hdio : indOffB + C.length + 1 ≤ pairB) (hdie : indEdgeB + (indPairs G C).length ≤ pairB)
    (hdp : posB + C.length ≤ pairB)
    (hfit : Fits w (pairB + 4 * (indPairs G C).length + C.length + 4))
    {s : Memory.State} (hfr : pairB + 4 * (indPairs G C).length ≤ s.frontier)
    (hcsr : CSRAt (indGraph G C).adj indOffB indEdgeB s.mem)
    (hpos : ∀ a : Fin C.length, s.mem (posB + a.val) = sungPos G C rLoc a) :
    let env := (((indOffB, indEdgeB), (posB, pairB)), (C.length, rLoc.val))
    let prog := iterate emitSungRowStep env C.length (0, 0)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitSungRowStep emitSungRowSafe w env C.length (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * C.length + 6 * (indPairs G C).length ∧
    (Memory.spec 0).clientResult s prog = (C.length, (sungArcPairs G C rLoc).length) ∧
    t.frontier = s.frontier ∧
    PairsAt (sungArcPairs G C rLoc) pairB t.mem ∧
    (∀ addr, addr < pairB ∨ pairB + 2 * (sungArcPairs G C rLoc).length ≤ addr →
      t.mem addr = s.mem addr) := by
  let adjC : Fin C.length → List (Fin C.length) := (indGraph G C).adj
  have hm_eq : csrOffset adjC C.length = (indPairs G C).length :=
    csrOffset_adjFromPairs_full (indPairs G C)
  have hrow : ∀ (a : Fin C.length) (pc0 : ℕ) (t : Memory.State),
      pc0 + 2 * (adjC a).length ≤ 2 * (indPairs G C).length →
      t.frontier = s.frontier → CSRAt adjC indOffB indEdgeB t.mem →
      (∀ x : Fin C.length, t.mem (posB + x.val) = sungPos G C rLoc x) →
      let j0 := csrOffset adjC a.val
      let j1 := csrOffset adjC (a.val + 1)
      let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitSungArcStep
        (((indEdgeB, posB), (pairB, C.length)), (rLoc.val, a.val, sungPos G C rLoc a))
        (j1 - j0) (j0, j1, pc0)
      let tEnd := (Memory.spec 0).clientState t prog
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 6 * (adjC a).length ∧
      (Memory.spec 0).clientResult t prog = (j1, j1, pc0 + (sungArcRowPairs G C rLoc a).length) ∧
      tEnd.frontier = s.frontier ∧
      PairsAt (sungArcRowPairs G C rLoc a) (pairB + 2 * pc0) tEnd.mem ∧
      (∀ addr, addr < pairB + 2 * pc0 ∨
        pairB + 2 * (pc0 + (sungArcRowPairs G C rLoc a).length) ≤ addr →
        tEnd.mem addr = t.mem addr) := by
    intro a pc0 t hpc0 hfr_t hcsr_t hpos_t
    have hoff := csrOffset_succ_fin' adjC a
    have hj1_le : csrOffset adjC (a.val + 1) ≤ (indPairs G C).length :=
      hm_eq ▸ csrOffset_mono adjC (Nat.succ_le_of_lt a.isLt)
    have hgo_arc : ∀ (rem idx pc : ℕ) (t' : Memory.State),
        (hsum : idx + rem = (adjC a).length) →
        pc + 2 * rem ≤ 2 * (indPairs G C).length →
        t'.frontier = s.frontier → CSRAt adjC indOffB indEdgeB t'.mem →
        (∀ x : Fin C.length, t'.mem (posB + x.val) = sungPos G C rLoc x) →
        pc = pc0 + (((adjC a).take idx).flatMap (sungArcPair G C rLoc a)).length →
        PairsAt (((adjC a).take idx).flatMap (sungArcPair G C rLoc a)) (pairB + 2 * pc0) t'.mem →
        (∀ addr, addr < pairB + 2 * pc0 ∨ pairB + 2 * pc ≤ addr → t'.mem addr = t.mem addr) →
        let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitSungArcStep
          (((indEdgeB, posB), (pairB, C.length)), (rLoc.val, a.val, sungPos G C rLoc a)) rem
          (csrOffset adjC a.val + idx, csrOffset adjC (a.val + 1), pc)
        let tEnd := (Memory.spec 0).clientState t' prog
        (Memory.spec w).ValidHistory t' ((Memory.spec w).clientHistory t' prog) ∧
        memoryCost prog t' ≤ 6 * rem ∧
        (Memory.spec 0).clientResult t' prog =
          (csrOffset adjC (a.val + 1), csrOffset adjC (a.val + 1),
            pc0 + (sungArcRowPairs G C rLoc a).length) ∧
        tEnd.frontier = s.frontier ∧
        PairsAt (sungArcRowPairs G C rLoc a) (pairB + 2 * pc0) tEnd.mem ∧
        (∀ addr, addr < pairB + 2 * pc0 ∨
          pairB + 2 * (pc0 + (sungArcRowPairs G C rLoc a).length) ≤ addr →
          tEnd.mem addr = t.mem addr) := by
      intro rem
      induction rem with
      | zero =>
        intro idx pc t' hsum _ hfr' _ _ hpc_eq hpairs' hout'
        have hidx : idx = (adjC a).length := by omega
        subst hidx
        have htk : (adjC a).take (adjC a).length = adjC a := List.take_length
        rw [htk] at hpc_eq hpairs'
        subst hpc_eq
        refine ⟨validHistory_pure _ _ _, by unfold boundedWhile; simp [memoryCost_pure],
          by unfold boundedWhile; simp [clientResult_pure, hoff, sungArcRowPairs, adjC],
          by unfold boundedWhile; rw [clientState_pure]; exact hfr',
          by unfold boundedWhile; rw [clientState_pure]; exact hpairs',
          fun addr ha => by
            unfold boundedWhile; rw [clientState_pure]
            exact hout' addr (by simpa [sungArcRowPairs, adjC] using ha)⟩
      | succ rem ih =>
        intro idx pc t' hsum hpc_rem hfr' hcsr' hpos' hpc_eq hpairs' hout'
        have hidx_lt : idx < (adjC a).length := by omega
        have hlt_j : csrOffset adjC a.val + idx < csrOffset adjC (a.val + 1) := by omega
        set bF : Fin C.length := (adjC a)[idx]'hidx_lt
        have hb_mem : t'.mem (indEdgeB + (csrOffset adjC a.val + idx)) = bF.val := by
          have h1 := hcsr'.2 a idx hidx_lt; simpa [Nat.add_assoc] using h1
        have htake_s : (adjC a).take (idx + 1) = (adjC a).take idx ++ [bF] :=
          List.take_succ_eq_append_getElem hidx_lt
        set envA := (((indEdgeB, posB), (pairB, C.length)), (rLoc.val, a.val, sungPos G C rLoc a))
        set stA := (csrOffset adjC a.val + idx, csrOffset adjC (a.val + 1), pc)
        set prefL := ((adjC a).take idx).flatMap (sungArcPair G C rLoc a)
        have hfm_s : ((adjC a).take (idx + 1)).flatMap (sungArcPair G C rLoc a) =
            prefL ++ sungArcPair G C rLoc a bF := by
          rw [htake_s, List.flatMap_append, List.flatMap_singleton]
        by_cases hbr : bF = rLoc
        · have hbval : bF.val = rLoc.val := congrArg Fin.val hbr
          have hsp : sungArcPair G C rLoc a bF =
              [(⟨a.val, by omega⟩, ⟨C.length, by omega⟩)] := by simp [sungArcPair, hbr]
          set t1 : Memory.State :=
            ⟨Function.update (Function.update t'.mem (pairB + pc + pc) a.val)
              (pairB + pc + pc + 1) C.length, t'.frontier⟩
          have hres1 : (Memory.spec 0).clientResult t' (emitSungArcStep (envA, stA)) =
              (csrOffset adjC a.val + (idx + 1), csrOffset adjC (a.val + 1), pc + 1) := by
            unfold emitSungArcStep
            rw [clientResult_bind_read, hb_mem, ite_eq_left hbval,
              clientResult_bind_write, clientResult_bind_write, clientResult_pure, Nat.add_assoc]
          have hst1 : (Memory.spec 0).clientState t' (emitSungArcStep (envA, stA)) = t1 := by
            unfold emitSungArcStep
            rw [clientState_bind_read, hb_mem, ite_eq_left hbval,
              clientState_bind_write, clientState_bind_write, clientState_pure]
          have hvh1 : (Memory.spec w).ValidHistory t'
              ((Memory.spec w).clientHistory t' (emitSungArcStep (envA, stA))) := by
            unfold emitSungArcStep
            refine validHistory_read_bind (by omega) ?_
            rw [hb_mem, ite_eq_left hbval]
            exact validHistory_write_bind (by omega) (hfit.of_le (by have := a.isLt; omega))
              (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                (validHistory_pure _ _ _))
          have hmc1 : memoryCost (emitSungArcStep (envA, stA)) t' ≤ 6 :=
            (memoryCost_emitSungArcStep_le _ _).2
          have ht1_out : ∀ addr, addr ≠ pairB + pc + pc → addr ≠ pairB + pc + pc + 1 →
              t1.mem addr = t'.mem addr := fun addr h1 h2 => by
            dsimp only [t1]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
          have hcsr1 : CSRAt adjC indOffB indEdgeB t1.mem :=
            csrAt_of_eqOn hcsr' (le_of_eq hm_eq)
              (fun addr _ ha2 => ht1_out addr (by omega) (by omega))
              (fun addr _ ha2 => ht1_out addr (by omega) (by omega))
          have hpos1 : ∀ x : Fin C.length, t1.mem (posB + x.val) = sungPos G C rLoc x := fun x => by
            rw [ht1_out _ (by have := x.isLt; omega) (by have := x.isLt; omega)]; exact hpos' x
          have hpairs1 : PairsAt (prefL ++ sungArcPair G C rLoc a bF) (pairB + 2 * pc0) t1.mem := by
            intro q hq
            let rhsL : List (Fin (C.length + 3) × Fin (C.length + 3)) :=
              [(⟨a.val, by omega⟩, ⟨C.length, by omega⟩)]
            have hq' : q < (prefL ++ rhsL).length := by dsimp only [rhsL]; rwa [← hsp]
            have hget : (prefL ++ sungArcPair G C rLoc a bF)[q]'hq = (prefL ++ rhsL)[q]'hq' := by
              simp [hsp, rhsL]
            rw [hget]
            by_cases hql : q < prefL.length
            · rw [List.getElem_append_left hql,
                ht1_out _ (by omega) (by omega), ht1_out _ (by omega) (by omega)]
              exact hpairs' q hql
            · have hqeq : q = prefL.length := by
                rw [List.length_append, List.length_singleton] at hq'; omega
              have hget' : (prefL ++ rhsL)[q]'hq' =
                  (⟨a.val, by omega⟩, ⟨C.length, by omega⟩) := by subst hqeq; simp [rhsL]
              rw [hget']; subst hqeq
              have h0 : pairB + 2 * pc0 + prefL.length + prefL.length = pairB + pc + pc := by omega
              simp only [h0, t1]
              exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                by rw [Function.update_self]⟩
          have hih := ih (idx + 1) (pc + 1) t1 (by omega) (by omega) hfr' hcsr1 hpos1
            (by rw [hfm_s, hsp, List.length_append, List.length_singleton]; omega)
            (by rwa [hfm_s])
            (fun addr ha => (ht1_out addr (by omega) (by omega)).trans (hout' addr (by omega)))
          have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1)
            (body := emitSungArcStep) (g := envA) (n := rem) (a := stA) hlt_j
          refine ⟨by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.1),
            by rw [hbw, memoryCost_bind', hres1, hst1]; have := hih.2.1; omega,
            by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
            by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
        · have hbval : bF.val ≠ rLoc.val := fun h => hbr (Fin.ext h)
          have hpb_mem : t'.mem (posB + bF.val) = sungPos G C rLoc bF := hpos' bF
          by_cases hlt_p : sungPos G C rLoc a < sungPos G C rLoc bF
          · have hsp : sungArcPair G C rLoc a bF =
                [(⟨a.val, by omega⟩, ⟨bF.val, by omega⟩)] := by
              simp [sungArcPair, hbr, hlt_p]
            set t1 : Memory.State :=
              ⟨Function.update (Function.update t'.mem (pairB + pc + pc) a.val)
                (pairB + pc + pc + 1) bF.val, t'.frontier⟩
            have hres1 : (Memory.spec 0).clientResult t' (emitSungArcStep (envA, stA)) =
                (csrOffset adjC a.val + (idx + 1), csrOffset adjC (a.val + 1), pc + 1) := by
              unfold emitSungArcStep
              rw [clientResult_bind_read, hb_mem, ite_eq_right hbval,
                clientResult_bind_read, hpb_mem, ite_eq_left hlt_p,
                clientResult_bind_write, clientResult_bind_write, clientResult_pure, Nat.add_assoc]
            have hst1 : (Memory.spec 0).clientState t' (emitSungArcStep (envA, stA)) = t1 := by
              unfold emitSungArcStep
              rw [clientState_bind_read, hb_mem, ite_eq_right hbval,
                clientState_bind_read, hpb_mem, ite_eq_left hlt_p,
                clientState_bind_write, clientState_bind_write, clientState_pure]
            have hvh1 : (Memory.spec w).ValidHistory t'
                ((Memory.spec w).clientHistory t' (emitSungArcStep (envA, stA))) := by
              unfold emitSungArcStep
              refine validHistory_read_bind (by omega) ?_
              rw [hb_mem, ite_eq_right hbval]
              refine validHistory_read_bind (by have := bF.isLt; omega) ?_
              rw [hpb_mem, ite_eq_left hlt_p]
              exact validHistory_write_bind (by omega) (hfit.of_le (by have := a.isLt; omega))
                (validHistory_write_bind (by dsimp only; omega)
                  (hfit.of_le (by have := bF.isLt; omega)) (validHistory_pure _ _ _))
            have hmc1 : memoryCost (emitSungArcStep (envA, stA)) t' ≤ 6 :=
              (memoryCost_emitSungArcStep_le _ _).2
            have ht1_out : ∀ addr, addr ≠ pairB + pc + pc → addr ≠ pairB + pc + pc + 1 →
                t1.mem addr = t'.mem addr := fun addr h1 h2 => by
              dsimp only [t1]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
            have hcsr1 : CSRAt adjC indOffB indEdgeB t1.mem :=
              csrAt_of_eqOn hcsr' (le_of_eq hm_eq)
                (fun addr _ ha2 => ht1_out addr (by omega) (by omega))
                (fun addr _ ha2 => ht1_out addr (by omega) (by omega))
            have hpos1 : ∀ x : Fin C.length, t1.mem (posB + x.val) = sungPos G C rLoc x :=
              fun x => by
                rw [ht1_out _ (by have := x.isLt; omega) (by have := x.isLt; omega)]; exact hpos' x
            have hpairs1 : PairsAt (prefL ++ sungArcPair G C rLoc a bF)
                (pairB + 2 * pc0) t1.mem := by
              intro q hq
              let rhsL : List (Fin (C.length + 3) × Fin (C.length + 3)) :=
                [(⟨a.val, by omega⟩, ⟨bF.val, by omega⟩)]
              have hq' : q < (prefL ++ rhsL).length := by dsimp only [rhsL]; rwa [← hsp]
              have hget : (prefL ++ sungArcPair G C rLoc a bF)[q]'hq =
                  (prefL ++ rhsL)[q]'hq' := by
                simp [hsp, rhsL]
              rw [hget]
              by_cases hql : q < prefL.length
              · rw [List.getElem_append_left hql,
                  ht1_out _ (by omega) (by omega), ht1_out _ (by omega) (by omega)]
                exact hpairs' q hql
              · have hqeq : q = prefL.length := by
                  rw [List.length_append, List.length_singleton] at hq'; omega
                have hget' : (prefL ++ rhsL)[q]'hq' =
                    (⟨a.val, by omega⟩, ⟨bF.val, by omega⟩) := by subst hqeq; simp [rhsL]
                rw [hget']; subst hqeq
                have h0 : pairB + 2 * pc0 + prefL.length + prefL.length = pairB + pc + pc := by
                  omega
                simp only [h0, t1]
                exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                  by rw [Function.update_self]⟩
            have hih := ih (idx + 1) (pc + 1) t1 (by omega) (by omega) hfr' hcsr1 hpos1
              (by rw [hfm_s, hsp, List.length_append, List.length_singleton]; omega)
              (by rwa [hfm_s])
              (fun addr ha => (ht1_out addr (by omega) (by omega)).trans (hout' addr (by omega)))
            have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1)
              (body := emitSungArcStep) (g := envA) (n := rem) (a := stA) hlt_j
            refine ⟨by rw [hbw]; exact validHistory_bind_step hvh1
                         (by rw [hres1, hst1]; exact hih.1),
              by rw [hbw, memoryCost_bind', hres1, hst1]; have := hih.2.1; omega,
              by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.1,
              by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
              by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
              by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
          · have hsp : sungArcPair G C rLoc a bF =
                [(⟨a.val, by omega⟩, ⟨C.length + 2, by omega⟩),
                 (⟨C.length + 1, by omega⟩, ⟨bF.val, by omega⟩)] := by
              simp [sungArcPair, hbr, hlt_p]
            set m0 := Function.update t'.mem (pairB + pc + pc) a.val
            set m1 := Function.update m0 (pairB + pc + pc + 1) (C.length + 2)
            set m2 := Function.update m1 (pairB + pc + pc + 2) (C.length + 1)
            set t1 : Memory.State := ⟨Function.update m2 (pairB + pc + pc + 3) bF.val, t'.frontier⟩
            have hres1 : (Memory.spec 0).clientResult t' (emitSungArcStep (envA, stA)) =
                (csrOffset adjC a.val + (idx + 1), csrOffset adjC (a.val + 1), pc + 2) := by
              unfold emitSungArcStep
              rw [clientResult_bind_read, hb_mem, ite_eq_right hbval,
                clientResult_bind_read, hpb_mem, ite_eq_right hlt_p,
                clientResult_bind_write, clientResult_bind_write,
                clientResult_bind_write, clientResult_bind_write, clientResult_pure, Nat.add_assoc]
            have hst1 : (Memory.spec 0).clientState t' (emitSungArcStep (envA, stA)) = t1 := by
              unfold emitSungArcStep
              rw [clientState_bind_read, hb_mem, ite_eq_right hbval,
                clientState_bind_read, hpb_mem, ite_eq_right hlt_p,
                clientState_bind_write, clientState_bind_write,
                clientState_bind_write, clientState_bind_write, clientState_pure]
            have hvh1 : (Memory.spec w).ValidHistory t'
                ((Memory.spec w).clientHistory t' (emitSungArcStep (envA, stA))) := by
              unfold emitSungArcStep
              refine validHistory_read_bind (by omega) ?_
              rw [hb_mem, ite_eq_right hbval]
              refine validHistory_read_bind (by have := bF.isLt; omega) ?_
              rw [hpb_mem, ite_eq_right hlt_p]
              exact validHistory_write_bind (by omega) (hfit.of_le (by have := a.isLt; omega))
                (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                  (validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega))
                    (validHistory_write_bind (by dsimp only; omega)
                      (hfit.of_le (by have := bF.isLt; omega)) (validHistory_pure _ _ _))))
            have hmc1 : memoryCost (emitSungArcStep (envA, stA)) t' ≤ 6 :=
              (memoryCost_emitSungArcStep_le _ _).2
            have ht1_out : ∀ addr, addr < pairB + 2 * pc ∨ pairB + 2 * (pc + 2) ≤ addr →
                t1.mem addr = t'.mem addr := fun addr ha => by
              dsimp only [t1, m2, m1, m0]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            have hcsr1 : CSRAt adjC indOffB indEdgeB t1.mem :=
              csrAt_of_eqOn hcsr' (le_of_eq hm_eq)
                (fun addr _ ha2 => ht1_out addr (Or.inl (by omega)))
                (fun addr _ ha2 => ht1_out addr (Or.inl (by omega)))
            have hpos1 : ∀ x : Fin C.length, t1.mem (posB + x.val) = sungPos G C rLoc x :=
              fun x => by rw [ht1_out _ (Or.inl (by have := x.isLt; omega))]; exact hpos' x
            have hpairs1 : PairsAt (prefL ++ sungArcPair G C rLoc a bF)
                (pairB + 2 * pc0) t1.mem := by
              intro q hq
              let rhsL : List (Fin (C.length + 3) × Fin (C.length + 3)) :=
                [(⟨a.val, by omega⟩, ⟨C.length + 2, by omega⟩),
                 (⟨C.length + 1, by omega⟩, ⟨bF.val, by omega⟩)]
              have hq' : q < (prefL ++ rhsL).length := by dsimp only [rhsL]; rwa [← hsp]
              have hget : (prefL ++ sungArcPair G C rLoc a bF)[q]'hq = (prefL ++ rhsL)[q]'hq' := by
                simp [hsp, rhsL]
              rw [hget]
              by_cases hql : q < prefL.length
              · rw [List.getElem_append_left hql,
                  ht1_out _ (Or.inl (by omega)), ht1_out _ (Or.inl (by omega))]
                exact hpairs' q hql
              · by_cases hq0 : q = prefL.length
                · have hget' : (prefL ++ rhsL)[q]'hq' =
                      (⟨a.val, by omega⟩, ⟨C.length + 2, by omega⟩) := by
                    subst hq0; simp [rhsL]
                  rw [hget']; subst hq0
                  have ha0 : pairB + 2 * pc0 + prefL.length + prefL.length = pairB + pc + pc := by
                    omega
                  simp only [ha0, t1, m2, m1, m0]
                  exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                      Function.update_of_ne (by omega), Function.update_self],
                    by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                      Function.update_self]⟩
                · have hq1 : q = prefL.length + 1 := by simp [rhsL] at hq'; omega
                  have hget' : (prefL ++ rhsL)[q]'hq' =
                      (⟨C.length + 1, by omega⟩, ⟨bF.val, by omega⟩) := by
                    subst hq1; rw [List.getElem_append_right (by omega)]; simp [rhsL]
                  rw [hget']; subst hq1
                  have ha0 : pairB + 2 * pc0 + (prefL.length + 1) + (prefL.length + 1) =
                      pairB + pc + pc + 2 := by omega
                  simp only [ha0, t1, m2, m1, m0]
                  exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                    by rw [Function.update_self]⟩
            have hih := ih (idx + 1) (pc + 2) t1 (by omega) (by omega) hfr' hcsr1 hpos1
              (by rw [hfm_s, hsp, List.length_append]; simp; omega)
              (by rwa [hfm_s])
              (fun addr ha => (ht1_out addr (by omega)).trans (hout' addr (by omega)))
            have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1)
              (body := emitSungArcStep) (g := envA) (n := rem) (a := stA) hlt_j
            refine ⟨by rw [hbw]; exact validHistory_bind_step hvh1
                         (by rw [hres1, hst1]; exact hih.1),
              by rw [hbw, memoryCost_bind', hres1, hst1]; have := hih.2.1; omega,
              by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.1,
              by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
              by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
              by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
    have h0 := hgo_arc (adjC a).length 0 pc0 t (Nat.zero_add _) hpc0 hfr_t hcsr_t hpos_t
      (by simp [List.take_zero, List.flatMap_nil])
      (fun _ h => by simp [List.take_zero, List.flatMap_nil] at h) (fun _ _ => rfl)
    have hdiff : csrOffset adjC (a.val + 1) - csrOffset adjC a.val = (adjC a).length := by omega
    simpa [hdiff] using h0
  have hgo : ∀ (rem a : ℕ) (t : Memory.State),
      (hsum : a + rem = C.length) → t.frontier = s.frontier →
      CSRAt adjC indOffB indEdgeB t.mem →
      (∀ x : Fin C.length, t.mem (posB + x.val) = sungPos G C rLoc x) →
      PairsAt (((List.finRange C.length).take a).flatMap (sungArcRowPairs G C rLoc)) pairB t.mem →
      (∀ addr, addr < pairB ∨
        pairB + 2 * (((List.finRange C.length).take a).flatMap (sungArcRowPairs G C rLoc)).length ≤
          addr → t.mem addr = s.mem addr) →
      let env := (((indOffB, indEdgeB), (posB, pairB)), (C.length, rLoc.val))
      let pref := ((List.finRange C.length).take a).flatMap (sungArcRowPairs G C rLoc)
      let prog := iterate emitSungRowStep env rem (a, pref.length)
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe emitSungRowStep emitSungRowSafe w env rem (a, pref.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * rem + 6 * ((indPairs G C).length - csrOffset adjC a) ∧
      (Memory.spec 0).clientResult t prog = (C.length, (sungArcPairs G C rLoc).length) ∧
      tEnd.frontier = s.frontier ∧
      PairsAt (sungArcPairs G C rLoc) pairB tEnd.mem ∧
      (∀ addr, addr < pairB ∨ pairB + 2 * (sungArcPairs G C rLoc).length ≤ addr →
        tEnd.mem addr = s.mem addr) := by
    intro rem
    induction rem with
    | zero =>
      intro a t hsum hfr_t _ _ hpairs_t hout_t
      have ha : a = C.length := by omega
      subst ha
      have htake : ((List.finRange C.length).take C.length).flatMap (sungArcRowPairs G C rLoc) =
          sungArcPairs G C rLoc := by
        rw [sungArcPairs, List.take_of_length_le (by simp)]
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure]; omega,
        by unfold iterate; rw [clientResult_pure, htake],
        by unfold iterate; rw [clientState_pure, hfr_t],
        by unfold iterate; rw [clientState_pure]; rwa [← htake],
        fun addr ha' => by
          unfold iterate; rw [clientState_pure]; exact hout_t addr (by rwa [htake])⟩
    | succ rem ih =>
      intro a t hsum hfr_t hcsr_t hpos_t hpairs_t hout_t
      have ha_lt : a < C.length := by omega
      let aF : Fin C.length := ⟨a, ha_lt⟩
      set pref := ((List.finRange C.length).take a).flatMap (sungArcRowPairs G C rLoc)
      set pref' := ((List.finRange C.length).take (a + 1)).flatMap (sungArcRowPairs G C rLoc)
      have hpref'_eq : pref' = pref ++ sungArcRowPairs G C rLoc aF := by
        have hlt : a < (List.finRange C.length).length := by simp [ha_lt]
        simp only [pref', pref, List.take_succ_eq_append_getElem hlt, List.flatMap_append,
          List.flatMap_singleton, List.getElem_finRange]; rfl
      have hpref_le : pref.length ≤ 2 * csrOffset adjC a := by
        have htk : ∀ k ≤ C.length,
            (((List.finRange C.length).take k).flatMap (sungArcRowPairs G C rLoc)).length ≤
              2 * csrOffset adjC k := by
          intro k
          induction k with
          | zero => intro _; simp [csrOffset]
          | succ k ihk =>
            intro hk
            have hlt : k < (List.finRange C.length).length := by simp; omega
            let kF : Fin C.length := ⟨k, by omega⟩
            rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
              List.flatMap_singleton, List.getElem_finRange]
            have h1 := ihk (by omega)
            have h2 : (sungArcRowPairs G C rLoc kF).length ≤ 2 * (adjC kF).length :=
              length_sungArcRowPairs_le G C rLoc kF
            have h3 : csrOffset adjC (k + 1) = csrOffset adjC k + (adjC kF).length :=
              csrOffset_succ_fin' adjC kF
            change _ + (sungArcRowPairs G C rLoc kF).length ≤ _
            omega
        exact htk a (le_of_lt ha_lt)
      have hoff : csrOffset adjC (a + 1) = csrOffset adjC a + (adjC aF).length :=
        csrOffset_succ_fin' adjC aF
      have hj1_le : csrOffset adjC (a + 1) ≤ (indPairs G C).length :=
        hm_eq ▸ csrOffset_mono adjC (Nat.succ_le_of_lt ha_lt)
      have hpa : t.mem (posB + a) = sungPos G C rLoc aF := hpos_t aF
      have hj0 : t.mem (indOffB + a) = csrOffset adjC a := hcsr_t.1 a (le_of_lt ha_lt)
      have hj1 : t.mem (indOffB + a + 1) = csrOffset adjC (a + 1) := by
        have := hcsr_t.1 (a + 1) (Nat.succ_le_of_lt ha_lt); simpa [Nat.add_assoc] using this
      have hrs := hrow aF pref.length t (by omega) hfr_t hcsr_t hpos_t
      set bw := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitSungArcStep
        (((indEdgeB, posB), (pairB, C.length)), (rLoc.val, a, sungPos G C rLoc aF))
        (csrOffset adjC (a + 1) - csrOffset adjC a)
        (csrOffset adjC a, csrOffset adjC (a + 1), pref.length)
      set t1 := (Memory.spec 0).clientState t bw
      set env := (((indOffB, indEdgeB), (posB, pairB)), (C.length, rLoc.val))
      have hstep_res : (Memory.spec 0).clientResult t (emitSungRowStep (env, (a, pref.length))) =
          (a + 1, pref'.length) := by
        unfold emitSungRowStep
        rw [clientResult_bind_read, hpa, clientResult_bind_read, hj0, clientResult_bind_read, hj1,
          clientResult_bind, hrs.2.2.1, clientResult_pure, hpref'_eq, List.length_append]
      have hstep_st : (Memory.spec 0).clientState t (emitSungRowStep (env, (a, pref.length))) =
          t1 := by
        unfold emitSungRowStep
        rw [clientState_bind_read, hpa, clientState_bind_read, hj0, clientState_bind_read, hj1,
          clientState_bind, clientState_pure]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (emitSungRowStep (env, (a, pref.length)))) := by
        unfold emitSungRowStep
        refine validHistory_read_bind (by omega) ?_; rw [hpa]
        refine validHistory_read_bind (by omega) ?_; rw [hj0]
        refine validHistory_read_bind (by omega) ?_; rw [hj1]
        exact validHistory_bind_step hrs.1 (validHistory_pure _ _ _)
      have hstep_mc : memoryCost (emitSungRowStep (env, (a, pref.length))) t ≤
          3 + 6 * (adjC aF).length := by
        unfold emitSungRowStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hpa,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj0,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj1,
          memoryCost_bind', memoryCost_pure]
        have hmc_bw : memoryCost bw t ≤ 6 * (adjC aF).length := hrs.2.1
        change 1 + (1 + (1 + (memoryCost bw t + 0))) ≤ _; omega
      have hstep_safe : emitSungRowSafe w (env, (a, pref.length)) t := by
        dsimp only [emitSungRowSafe, env]; rw [hj0, hj1]
        refine ⟨ha_lt, by omega, hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), fun j hj1' hj2' => ?_, by omega⟩
        have hidx_lt : j - csrOffset adjC a < (adjC aF).length := by omega
        have heq := hcsr_t.2 aF (j - csrOffset adjC a) hidx_lt
        have hj_eq : indEdgeB + csrOffset adjC a + (j - csrOffset adjC a) = indEdgeB + j := by omega
        rw [hj_eq] at heq; rw [heq]; exact ((adjC aF)[j - csrOffset adjC a]'hidx_lt).isLt
      have hcsr1 : CSRAt adjC indOffB indEdgeB t1.mem :=
        csrAt_of_eqOn hcsr_t (le_of_eq hm_eq)
          (fun addr _ ha2 => hrs.2.2.2.2.2 addr (Or.inl (by omega)))
          (fun addr _ ha2 => hrs.2.2.2.2.2 addr (Or.inl (by omega)))
      have hpos1 : ∀ x : Fin C.length, t1.mem (posB + x.val) = sungPos G C rLoc x := fun x => by
        rw [hrs.2.2.2.2.2 _ (Or.inl (by have := x.isLt; omega))]; exact hpos_t x
      have hpairs1 : PairsAt pref' pairB t1.mem := by
        intro q hq
        have hq' : q < (pref ++ sungArcRowPairs G C rLoc aF).length := by rwa [← hpref'_eq]
        have hget : pref'[q]'hq = (pref ++ sungArcRowPairs G C rLoc aF)[q]'hq' := by
          simp [hpref'_eq]
        rw [hget]
        by_cases hql : q < pref.length
        · rw [List.getElem_append_left hql,
            hrs.2.2.2.2.2 _ (Or.inl (by omega)), hrs.2.2.2.2.2 _ (Or.inl (by omega))]
          exact hpairs_t q hql
        · rw [List.getElem_append_right (by omega)]
          have h1 := hrs.2.2.2.2.1 (q - pref.length) (by rw [List.length_append] at hq'; omega)
          have ha1 : pairB + 2 * pref.length + (q - pref.length) + (q - pref.length) =
              pairB + q + q := by omega
          rw [ha1] at h1; exact h1
      have hout1 : ∀ addr, addr < pairB ∨ pairB + 2 * pref'.length ≤ addr →
          t1.mem addr = s.mem addr := fun addr ha => by
        rw [hpref'_eq, List.length_append] at ha
        exact (hrs.2.2.2.2.2 addr (by
          rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
          (hout_t addr (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]))
      have hih := ih (a + 1) t1 (by omega) hrs.2.2.2.1 hcsr1 hpos1 hpairs1 hout1
      refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
        validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hstep_res, hstep_st]
           have hmc_ih := hih.2.2.1; dsimp only [pref'] at hmc_ih ⊢; omega,
        by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.2⟩
  have hres := hgo C.length 0 s (Nat.zero_add _) rfl hcsr hpos (fun _ h => by simp at h)
    (fun _ _ => rfl)
  simpa [csrOffset] using hres

theorem buildSungPosProg_eq_iterate (env : (ℕ × ℕ) × ℕ) :
    buildSungPosProg env = iterate buildSungPosStep env env.2 0 := rfl

theorem emitSungRowsProg_eq_iterate (env : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) :
    emitSungRowsProg env = iterate emitSungRowStep env env.2.1 (0, 0) := rfl

end Papers.arxiv_2605_13074
