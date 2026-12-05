module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04984.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bitmask Graph Helpers and Zachary's Karate Club Optimal $k$-Vertex Cuts

Formalizes computable bitmask graph representations, component-counting certificates, and the exact
unit-cost optimal $k$-vertex cuts for $k \in \{3, 5, 10\}$ on the 34-vertex, 76-edge Zachary's
karate club network from Section 1 (`\label{fig:karate_example}`, `FIGURES/karatek{3,5,10}.tex`)
and Appendix B of Ciccarelli, Furini, Hojny, and Lübbecke
(`arXiv:2602.04984v2`):

## Main declarations

- **Finite bitmask and component-counting helpers:** `maskGraph`, `maskGraphDecidable`,
  `remainingComponents_le_of_hubCover`, `stepPrioBool`, `iterStepBool`, `compRootsList`,
  `remainingComponents_le_compRootsList`, `edgeInvBool`, `remainingComponents_eq_compRootsList`,
  `connected_of_remainingComponents_empty_eq_one`, and `cutCost_const_one`.
- **Zachary's karate club benchmark:**
  `karateEdgePairs`, `karateGraph`, `karateGraph_adj_iff_mem_edgePairs`,
  `karateGraph_remainingComponents_empty`, `karateGraph_connected`,
  `karateGraph_remainingComponents_k3`, `karateGraph_remainingComponents_k5`,
  `karateGraph_remainingComponents_k10`, `karateGraph_opt_cut_k3`, `karateGraph_opt_cut_k5`, and
  `karateGraph_opt_cut_k10`.

## Source correspondence

- Section 1, Figure 1 (`\label{fig:karate_example}`, `FIGURES/karatek{3,5,10}.tex`).
- Appendix B.

## Formalization Notes

None for Figure 1 and Appendix B.
-/

@[expose] public section

namespace Papers.arxiv_2602_04984

open scoped BigOperators

section BitmaskAndComponentHelpers

/-- Symmetric loopless graph on `Fin n` defined by adjacency bitmasks `mask`. -/
def maskGraph {n : ℕ} (mask : Fin n → ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((mask u).testBit v.1 = true ∨ (mask v).testBit u.1 = true)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency for `maskGraph mask`. -/
@[instance_reducible]
def maskGraphDecidable {n : ℕ} (mask : Fin n → ℕ) :
    DecidableRel (maskGraph mask).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ((mask u).testBit v.1 = true ∨ (mask v).testBit u.1 = true)))

/-- Upper bound on `remainingComponents G V₀` via a finite hub cover `R`. -/
lemma remainingComponents_le_of_hubCover {V : Type*} [Finite V]
    {G : SimpleGraph V} {V₀ R : Finset V}
    (hcov : ∀ u : V, (hu : u ∉ V₀) →
      ∃ r ∈ R, ∃ hr : r ∉ V₀, (remainingGraph G V₀).Reachable ⟨u, hu⟩ ⟨r, hr⟩) :
    remainingComponents G V₀ ≤ R.card := by
  classical
  let _ := Fintype.ofFinite V
  let H := remainingGraph G V₀
  have : Finite H.ConnectedComponent := Finite.of_surjective _ fun C ↦ C.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let R' := R \ V₀
  let φ : R' → H.ConnectedComponent :=
    fun r ↦ H.connectedComponentMk ⟨r.1, (Finset.mem_sdiff.mp r.2).2⟩
  have hsurj : Function.Surjective φ := fun C ↦ by
    obtain ⟨⟨u, hu⟩, rfl⟩ := C.exists_rep
    obtain ⟨r, hrR, hrV, hreach⟩ := hcov u (Finset.mem_coe.not.mp hu)
    exact ⟨⟨r, Finset.mem_sdiff.mpr ⟨hrR, hrV⟩⟩,
      SimpleGraph.ConnectedComponent.sound hreach.symm⟩
  rw [remainingComponents_def, Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_surjective φ hsurj).trans
    ((Fintype.card_coe R').trans_le (Finset.card_le_card Finset.sdiff_subset))

private lemma remainingComponents_eq_of_repSet {V : Type*} [Finite V]
    {G : SimpleGraph V} {V₀ R : Finset V} {f : V → V}
    (hreach : ∀ u : V, (hu : u ∉ V₀) →
      f u ∈ R ∧ ∃ hfu : f u ∉ V₀, (remainingGraph G V₀).Reachable ⟨u, hu⟩ ⟨f u, hfu⟩)
    (hR : ∀ r ∈ R, ∃ u : V, u ∉ V₀ ∧ f u = r)
    (hinv : ∀ u : V, u ∉ V₀ → ∀ v : V, v ∉ V₀ → G.Adj u v → f u = f v) :
    remainingComponents G V₀ = R.card := by
  classical
  let _ := Fintype.ofFinite V
  let H := remainingGraph G V₀
  have : Finite H.ConnectedComponent := Finite.of_surjective _ fun C ↦ C.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hwalk_eq : ∀ {a b : ↑((V₀ : Set V)ᶜ)}, H.Walk a b → f a.1 = f b.1 := by
    intro a b w
    induction w with
    | nil => rfl
    | @cons x y _ hadj _ ih =>
      exact (hinv x.1 (Finset.mem_coe.not.mp x.2) y.1 (Finset.mem_coe.not.mp y.2) hadj).trans ih
  have hR_notMem : ∀ y ∈ R, y ∉ V₀ := fun y hy ↦ by
    obtain ⟨u, hu, rfl⟩ := hR y hy; exact (hreach u hu).2.1
  let φ : R → H.ConnectedComponent := fun y ↦ H.connectedComponentMk ⟨y.1, hR_notMem y.1 y.2⟩
  have hsurj : Function.Surjective φ := fun C ↦ by
    obtain ⟨⟨u, hu⟩, rfl⟩ := C.exists_rep
    have hu' := Finset.mem_coe.not.mp hu
    obtain ⟨hmem, _, hr⟩ := hreach u hu'
    exact ⟨⟨f u, hmem⟩, SimpleGraph.ConnectedComponent.sound hr.symm⟩
  have hinj : Function.Injective φ := fun y₁ y₂ hEq ↦ by
    obtain ⟨u₁, hu₁, hy₁⟩ := hR y₁.1 y₁.2
    obtain ⟨u₂, hu₂, hy₂⟩ := hR y₂.1 y₂.2
    obtain ⟨_, ⟨w₁⟩⟩ := (hreach u₁ hu₁).2
    obtain ⟨_, ⟨w₂⟩⟩ := (hreach u₂ hu₂).2
    obtain ⟨w₁₂⟩ := SimpleGraph.ConnectedComponent.exact hEq
    have hw₁ : f u₁ = f (f u₁) := hwalk_eq w₁
    have hw₂ : f u₂ = f (f u₂) := hwalk_eq w₂
    have hidem₁ : y₁.1 = f y₁.1 := hy₁.symm.trans (hw₁.trans (congrArg f hy₁))
    have hidem₂ : y₂.1 = f y₂.1 := hy₂.symm.trans (hw₂.trans (congrArg f hy₂))
    exact Subtype.ext (hidem₁.trans ((hwalk_eq w₁₂).trans hidem₂.symm))
  rw [remainingComponents_def, Nat.card_eq_fintype_card]
  exact (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm.trans (Fintype.card_coe R)

/-- Iterated priority-propagation map on `Fin n` via memoized vertex table `iterTableBool`,
linear in `d * E` instead of exponential in `d`. -/
def iterStepTable {n : ℕ} (nbrs : Fin n → List (Fin n)) (prio : Fin n → ℕ)
    (cut : Fin n → Bool) : ℕ → List (Fin n)
  | 0 => List.finRange n
  | d + 1 =>
    let cur := iterStepTable nbrs prio cut d
    (List.finRange n).map fun u ↦
      if cut u then u
      else (nbrs u).foldl (fun acc v ↦
        if cut v then acc
        else
          let pv := cur.getD v.1 v
          if Nat.blt (prio pv) (prio acc) then pv else acc) (cur.getD u.1 u)

/-- Deduplicated list of component representatives produced by `iterStepTable`. -/
def compRootsTable {n : ℕ} (nbrs : Fin n → List (Fin n)) (prio : Fin n → ℕ)
    (cut : Fin n → Bool) (d : ℕ) : List (Fin n) :=
  let tbl := iterStepTable nbrs prio cut d
  (List.finRange n).foldl (fun acc u ↦
    if cut u then acc
    else
      let r := tbl.getD u.1 u
      if acc.contains r then acc else r :: acc) []

/-- Single priority-propagation step across un-deleted neighbors in `nbrs`. -/
def stepPrioBool {n : ℕ} (nbrs : Fin n → List (Fin n)) (prio : Fin n → ℕ)
    (cut : Fin n → Bool) (u : Fin n) : Fin n :=
  if cut u then u
  else (nbrs u).foldl (fun acc v ↦ if !cut v && Nat.blt (prio v) (prio acc) then v else acc) u

/-- Iterated priority-propagation map on `Fin n`. -/
def iterStepBool {n : ℕ} (nbrs : Fin n → List (Fin n)) (prio : Fin n → ℕ)
    (cut : Fin n → Bool) : ℕ → Fin n → Fin n
  | 0, u => u
  | d + 1, u => stepPrioBool nbrs prio cut (iterStepBool nbrs prio cut d u)

/-- Deduplicated list of component representatives produced after `d` propagation steps. -/
def compRootsList {n : ℕ} (nbrs : Fin n → List (Fin n)) (prio : Fin n → ℕ)
    (cut : Fin n → Bool) (d : ℕ) : List (Fin n) :=
  (List.finRange n).foldl (fun acc u ↦
    if cut u then acc
    else
      let r := iterStepBool nbrs prio cut d u
      if acc.contains r then acc else r :: acc) []

private lemma iterStepTable_length {n : ℕ} (nbrs : Fin n → List (Fin n)) (prio : Fin n → ℕ)
    (cut : Fin n → Bool) : ∀ d : ℕ, (iterStepTable nbrs prio cut d).length = n
  | 0 => List.length_finRange
  | d + 1 => by simp [iterStepTable]

private lemma iterStepTable_getD_reach {n : ℕ} {G : SimpleGraph (Fin n)}
    {nbrs : Fin n → List (Fin n)} (hnbrs : ∀ u v, v ∈ nbrs u → G.Adj u v)
    (prio : Fin n → ℕ) {V₀ : Finset (Fin n)} {cut : Fin n → Bool}
    (hcut : ∀ u, cut u = true ↔ u ∈ V₀) :
    ∀ (d : ℕ) (u : Fin n) (hu : u ∉ V₀),
      let r := (iterStepTable nbrs prio cut d).getD u.1 u
      ∃ hr : r ∉ V₀, (remainingGraph G V₀).Reachable ⟨u, hu⟩ ⟨r, hr⟩
  | 0, u, hu => by
    have hget : (List.finRange n).getD u.1 u = u := by
      simp [List.getD_eq_getElem?_getD]
    simp only [iterStepTable, hget]
    exact ⟨hu, .refl _⟩
  | d + 1, u, hu => by
    let cur := iterStepTable nbrs prio cut d
    have hcu : cut u = false := Bool.eq_false_iff.mpr fun h ↦ hu ((hcut u).mp h)
    have ih : ∀ w : Fin n, (hw : w ∉ V₀) →
        ∃ hr : cur.getD w.1 w ∉ V₀, (remainingGraph G V₀).Reachable ⟨w, hw⟩ ⟨cur.getD w.1 w, hr⟩ :=
      iterStepTable_getD_reach hnbrs prio hcut d
    obtain ⟨hacc0, hracc0⟩ := ih u hu
    have hfold : ∀ (l : List (Fin n)) (hl : ∀ v ∈ l, G.Adj u v) (acc : Fin n)
        (hacc : acc ∉ V₀) (hracc : (remainingGraph G V₀).Reachable ⟨u, hu⟩ ⟨acc, hacc⟩),
        let z := l.foldl (fun a v ↦
          if cut v then a
          else let pv := cur.getD v.1 v
               if Nat.blt (prio pv) (prio a) then pv else a) acc
        ∃ hz : z ∉ V₀, (remainingGraph G V₀).Reachable ⟨u, hu⟩ ⟨z, hz⟩ := by
      intro l; induction l with
      | nil => intro _ acc hacc hracc; exact ⟨hacc, hracc⟩
      | cons v vs ihL =>
        intro hl acc hacc hracc; simp only [List.foldl_cons]
        by_cases hcv : cut v = true
        · simp only [hcv, ↓reduceIte]
          exact ihL (fun w hw ↦ hl w (.tail _ hw)) acc hacc hracc
        · have hcvf : cut v = false := Bool.eq_false_iff.mpr hcv
          simp only [hcvf, Bool.false_eq_true, ↓reduceIte]
          have hv : v ∉ V₀ := fun hvV ↦ by rw [(hcut v).mpr hvV] at hcvf; cases hcvf
          obtain ⟨hpv, hrpv⟩ := ih v hv
          have hreach_uv : (remainingGraph G V₀).Reachable ⟨u, hu⟩ ⟨cur.getD v.1 v, hpv⟩ :=
            (SimpleGraph.Adj.reachable (show (remainingGraph G V₀).Adj ⟨u, hu⟩ ⟨v, hv⟩ from
              hl v (.head _))).trans hrpv
          split_ifs
          · exact ihL (fun w hw ↦ hl w (.tail _ hw)) _ hpv hreach_uv
          · exact ihL (fun w hw ↦ hl w (.tail _ hw)) acc hacc hracc
    obtain ⟨hz, hrz⟩ := hfold (nbrs u) (hnbrs u) (cur.getD u.1 u) hacc0 hracc0
    have hget : (iterStepTable nbrs prio cut (d + 1)).getD u.1 u =
        (nbrs u).foldl (fun acc v ↦
          if cut v then acc
          else let pv := cur.getD v.1 v
               if Nat.blt (prio pv) (prio acc) then pv else acc) (cur.getD u.1 u) := by
      rw [List.getD_eq_getElem?_getD]
      conv_lhs => dsimp only [iterStepTable]
      rw [List.getElem?_map,
        List.getElem?_eq_getElem (by simp : u.1 < (List.finRange n).length)]
      simp only [List.getElem_finRange, Option.map_some, Option.getD_some]
      have hcast : ∀ {m} (h1 : m = n) (h2 : u.1 < m),
          (Fin.cast h1 ⟨u.1, h2⟩ : Fin n) = u := fun _ _ ↦ Fin.ext rfl
      rw [hcast]
      simp only [hcu, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hget]
    exact ⟨hz, hrz⟩

private lemma iterStepBool_reach {n : ℕ} {G : SimpleGraph (Fin n)} {nbrs : Fin n → List (Fin n)}
    (hnbrs : ∀ u v, v ∈ nbrs u → G.Adj u v) (prio : Fin n → ℕ)
    {V₀ : Finset (Fin n)} {cut : Fin n → Bool} (hcut : ∀ u, cut u = true ↔ u ∈ V₀) :
    ∀ (d : ℕ) (u : Fin n) (hu : u ∉ V₀),
      ∃ hfu : iterStepBool nbrs prio cut d u ∉ V₀,
        (remainingGraph G V₀).Reachable ⟨u, hu⟩ ⟨iterStepBool nbrs prio cut d u, hfu⟩
  | 0, _, hu => ⟨hu, .refl _⟩
  | d + 1, u, hu => by
    obtain ⟨hy, hry⟩ := iterStepBool_reach hnbrs prio hcut d u hu
    let y := iterStepBool nbrs prio cut d u
    have hy_cut : cut y = false := Bool.eq_false_iff.mpr fun h ↦ hy ((hcut y).mp h)
    have hstep : ∀ (l : List (Fin n)) (hl : ∀ v ∈ l, G.Adj y v) (acc : Fin n)
        (hacc : acc ∉ V₀) (hracc : (remainingGraph G V₀).Reachable ⟨y, hy⟩ ⟨acc, hacc⟩),
        let z := l.foldl (fun a v ↦ if !cut v && Nat.blt (prio v) (prio a) then v else a) acc
        ∃ hz : z ∉ V₀, (remainingGraph G V₀).Reachable ⟨y, hy⟩ ⟨z, hz⟩ := by
      intro l; induction l with
      | nil => intro _ acc hacc hracc; exact ⟨hacc, hracc⟩
      | cons v vs ih =>
        intro hl acc hacc hracc; simp only [List.foldl_cons]
        split_ifs with hcond
        · have hv : v ∉ V₀ := fun hvV ↦ by
            have hc := (hcut v).mpr hvV; simp [hc] at hcond
          exact ih (fun w hw ↦ hl w (.tail _ hw)) v hv
            (SimpleGraph.Adj.reachable (show (remainingGraph G V₀).Adj ⟨y, hy⟩ ⟨v, hv⟩ from
              hl v (.head _)))
        · exact ih (fun w hw ↦ hl w (.tail _ hw)) acc hacc hracc
    obtain ⟨hz, hrz⟩ := hstep (nbrs y) (hnbrs y) y hy (.refl _)
    change ∃ hstep_y : stepPrioBool nbrs prio cut y ∉ V₀,
      (remainingGraph G V₀).Reachable ⟨u, hu⟩ ⟨stepPrioBool nbrs prio cut y, hstep_y⟩
    simp only [stepPrioBool, hy_cut, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hz, hry.trans hrz⟩

private lemma compRootsList_props_of_fn {n : ℕ} (f : Fin n → Fin n) (cut : Fin n → Bool) :
    let L := (List.finRange n).foldl (fun acc u ↦
      if cut u then acc else if acc.contains (f u) then acc else f u :: acc) []
    L.Nodup ∧ (∀ u : Fin n, cut u = false → f u ∈ L) ∧
    (∀ r ∈ L, ∃ u : Fin n, cut u = false ∧ f u = r) := by
  let step := fun (acc : List (Fin n)) (u : Fin n) ↦
    if cut u then acc else if acc.contains (f u) then acc else f u :: acc
  have hfold : ∀ (us : List (Fin n)) (acc : List (Fin n)), acc.Nodup →
      (∀ r ∈ acc, ∃ u : Fin n, cut u = false ∧ f u = r) →
      let res := us.foldl step acc
      res.Nodup ∧ (∀ x ∈ acc, x ∈ res) ∧
      (∀ u ∈ us, cut u = false → f u ∈ res) ∧
      (∀ r ∈ res, ∃ u : Fin n, cut u = false ∧ f u = r) := by
    intro us; induction us with
    | nil =>
      intro acc hnd hsrc
      refine ⟨hnd, fun _ h ↦ h, fun _ h ↦ ?_, hsrc⟩
      cases h
    | cons u us ih =>
      intro acc hnd hsrc; simp only [List.foldl_cons]
      have hnext : (step acc u).Nodup ∧ (∀ x ∈ acc, x ∈ step acc u) ∧
          (cut u = false → f u ∈ step acc u) ∧
          (∀ r ∈ step acc u, ∃ w : Fin n, cut w = false ∧ f w = r) := by
        dsimp only [step]
        cases hcu : cut u
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hmem : acc.contains (f u) = true
          · simp only [hmem, ↓reduceIte]
            exact ⟨hnd, fun _ h ↦ h, fun _ ↦ List.contains_iff_mem.mp hmem, hsrc⟩
          · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
            have hnmem : f u ∉ acc := fun hm ↦ hmem (List.contains_iff_mem.mpr hm)
            exact ⟨List.nodup_cons.mpr ⟨hnmem, hnd⟩, fun _ h ↦ .tail _ h, fun _ ↦ .head _,
              fun r hr ↦ (List.mem_cons.mp hr).elim (fun hr0 ↦ ⟨u, hcu, hr0.symm⟩) (hsrc r)⟩
        · simp only [↓reduceIte]
          exact ⟨hnd, fun _ h ↦ h, (fun h ↦ by cases h), hsrc⟩
      obtain ⟨hnd', hsub', hus', hsrc'⟩ := ih (step acc u) hnext.1 hnext.2.2.2
      refine ⟨hnd', fun x hx ↦ hsub' x (hnext.2.1 x hx), fun w hw hcw ↦ ?_, hsrc'⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hsub' _ (hnext.2.2.1 hcw)
      · exact hus' w hw' hcw
  obtain ⟨hnd, _, hall, hsrc⟩ := hfold (List.finRange n) [] List.nodup_nil (fun _ h ↦ nomatch h)
  exact ⟨hnd, fun u hcu ↦ hall u (List.mem_finRange u) hcu, hsrc⟩

private lemma compRootsList_props {n : ℕ} (nbrs : Fin n → List (Fin n)) (prio : Fin n → ℕ)
    (cut : Fin n → Bool) (d : ℕ) :
    let L := compRootsList nbrs prio cut d
    L.Nodup ∧
    (∀ u : Fin n, cut u = false → iterStepBool nbrs prio cut d u ∈ L) ∧
    (∀ r ∈ L, ∃ u : Fin n, cut u = false ∧ iterStepBool nbrs prio cut d u = r) :=
  compRootsList_props_of_fn (iterStepBool nbrs prio cut d) cut

/-- `remainingComponents G V₀` is at most `(compRootsTable nbrs prio cut d).length`. -/
lemma remainingComponents_le_compRootsTable {n : ℕ} {G : SimpleGraph (Fin n)}
    {nbrs : Fin n → List (Fin n)} (hnbrs : ∀ u v, v ∈ nbrs u → G.Adj u v)
    (prio : Fin n → ℕ) {V₀ : Finset (Fin n)} {cut : Fin n → Bool}
    (hcut : ∀ u, cut u = true ↔ u ∈ V₀) (d : ℕ) :
    remainingComponents G V₀ ≤ (compRootsTable nbrs prio cut d).length := by
  let tbl := iterStepTable nbrs prio cut d
  obtain ⟨hnd, hmem, _⟩ := compRootsList_props_of_fn (fun u ↦ tbl.getD u.1 u) cut
  have hnd' : (compRootsTable nbrs prio cut d).Nodup := hnd
  have hle := remainingComponents_le_of_hubCover (G := G) (V₀ := V₀)
    (R := (compRootsTable nbrs prio cut d).toFinset) fun u hu ↦ by
      have hcu : cut u = false := Bool.eq_false_iff.mpr fun h ↦ hu ((hcut u).mp h)
      obtain ⟨hfu, hr⟩ := iterStepTable_getD_reach hnbrs prio hcut d u hu
      exact ⟨_, List.mem_toFinset.mpr (hmem u hcu), hfu, hr⟩
  rwa [List.toFinset_card_of_nodup hnd'] at hle

/-- `remainingComponents G V₀` is at most `(compRootsList nbrs prio cut d).length`. -/
lemma remainingComponents_le_compRootsList {n : ℕ} {G : SimpleGraph (Fin n)}
    {nbrs : Fin n → List (Fin n)} (hnbrs : ∀ u v, v ∈ nbrs u → G.Adj u v)
    (prio : Fin n → ℕ) {V₀ : Finset (Fin n)} {cut : Fin n → Bool}
    (hcut : ∀ u, cut u = true ↔ u ∈ V₀) (d : ℕ) :
    remainingComponents G V₀ ≤ (compRootsList nbrs prio cut d).length := by
  obtain ⟨hnd, hmem, _⟩ := compRootsList_props nbrs prio cut d
  have hle := remainingComponents_le_of_hubCover (G := G) (V₀ := V₀)
    (R := (compRootsList nbrs prio cut d).toFinset) fun u hu ↦ by
      have hcu : cut u = false := Bool.eq_false_iff.mpr fun h ↦ hu ((hcut u).mp h)
      obtain ⟨hfu, hr⟩ := iterStepBool_reach hnbrs prio hcut d u hu
      exact ⟨_, List.mem_toFinset.mpr (hmem u hcu), hfu, hr⟩
  rwa [List.toFinset_card_of_nodup hnd] at hle

/-- Boolean certificate checking that `iterStepBool` is constant across surviving edges. -/
def edgeInvBool {n : ℕ} (nbrs : Fin n → List (Fin n)) (prio : Fin n → ℕ)
    (cut : Fin n → Bool) (d : ℕ) : Bool :=
  (List.finRange n).all fun u ↦ cut u || (nbrs u).all fun v ↦
    cut v || (iterStepBool nbrs prio cut d u == iterStepBool nbrs prio cut d v)

/-- Exact evaluation of `remainingComponents G V₀` when `edgeInvBool` holds. -/
lemma remainingComponents_eq_compRootsList {n : ℕ} {G : SimpleGraph (Fin n)}
    {nbrs : Fin n → List (Fin n)} (hnbrs : ∀ u v : Fin n, v ∈ nbrs u ↔ G.Adj u v)
    (prio : Fin n → ℕ) {V₀ : Finset (Fin n)} {cut : Fin n → Bool}
    (hcut : ∀ u, cut u = true ↔ u ∈ V₀) (d : ℕ)
    (hinv : edgeInvBool nbrs prio cut d = true) :
    remainingComponents G V₀ = (compRootsList nbrs prio cut d).length := by
  obtain ⟨hnd, hmem, hsrc⟩ := compRootsList_props nbrs prio cut d
  have heq := remainingComponents_eq_of_repSet (G := G) (V₀ := V₀)
    (R := (compRootsList nbrs prio cut d).toFinset) (f := iterStepBool nbrs prio cut d)
    (fun u hu ↦ ⟨List.mem_toFinset.mpr (hmem u (Bool.eq_false_iff.mpr fun h ↦ hu ((hcut u).mp h))),
      iterStepBool_reach (fun a b h ↦ (hnbrs a b).mp h) prio hcut d u hu⟩)
    (fun r hr ↦
      let ⟨u, hcu, hfu⟩ := hsrc r (List.mem_toFinset.mp hr)
      ⟨u, (fun huV ↦ by rw [(hcut u).mpr huV] at hcu; cases hcu), hfu⟩)
    (fun u hu v hv hadj ↦ by
      have hu_all := (List.all_eq_true.mp hinv) u (List.mem_finRange u)
      have hcu : cut u = false := Bool.eq_false_iff.mpr fun h ↦ hu ((hcut u).mp h)
      have hcv : cut v = false := Bool.eq_false_iff.mpr fun h ↦ hv ((hcut v).mp h)
      simp only [hcu, Bool.false_or, List.all_eq_true] at hu_all
      have hv_eq := hu_all v ((hnbrs u v).mpr hadj)
      simp only [hcv, Bool.false_or, beq_iff_eq] at hv_eq
      exact hv_eq)
  rwa [List.toFinset_card_of_nodup hnd] at heq

/-- A nonempty graph with `remainingComponents G ∅ = 1` is connected. -/
lemma connected_of_remainingComponents_empty_eq_one {V : Type*} [Nonempty V]
    {G : SimpleGraph V} (h : remainingComponents G ∅ = 1) : G.Connected := by
  rw [remainingComponents_def] at h
  have hsub : Subsingleton (remainingGraph G ∅).ConnectedComponent :=
    Nat.card_eq_one_iff_unique.mp h |>.1
  refine ⟨fun u v ↦ ?_⟩
  have hEq : (remainingGraph G ∅).connectedComponentMk ⟨u, by simp⟩ =
      (remainingGraph G ∅).connectedComponentMk ⟨v, by simp⟩ := Subsingleton.elim _ _
  exact (SimpleGraph.ConnectedComponent.exact hEq).map ⟨Subtype.val, fun hadj ↦ hadj⟩


/-- Under unit vertex costs `c ≡ 1`, `cutCost` equals cut cardinality. -/
lemma cutCost_const_one {V : Type*} (V₀ : Finset V) :
    cutCost (fun _ : V ↦ (1 : ℝ)) V₀ = (V₀.card : ℝ) := by simp [cutCost_def]

end BitmaskAndComponentHelpers

/-! ## Zachary's Karate Club Benchmark Network -/

section KarateClubBenchmarks

/-- The exact 76 undirected edges `(u, v)` (`u < v`, 0-indexed on `Fin 34`) of the Zachary's
karate club benchmark network in `FIGURES/karatek{3,5,10}.tex`. -/
def karateEdgePairs : List (Fin 34 × Fin 34) :=
  [(0, 1), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 10), (0, 11), (0, 12),
   (0, 13), (0, 17), (0, 19), (0, 21), (0, 31), (1, 2), (1, 3), (1, 7), (1, 13), (1, 17),
   (1, 19), (1, 21), (1, 30), (2, 3), (2, 7), (2, 8), (2, 9), (2, 13), (2, 27), (2, 28),
   (2, 32), (3, 7), (3, 12), (3, 13), (4, 6), (4, 10), (5, 6), (5, 10), (5, 16), (6, 16),
   (8, 30), (8, 32), (8, 33), (9, 33), (14, 32), (14, 33), (15, 32), (15, 33), (18, 32),
   (18, 33), (19, 33), (20, 32), (20, 33), (22, 32), (22, 33), (23, 25), (23, 27), (23, 29),
   (23, 32), (23, 33), (24, 25), (24, 27), (24, 31), (25, 31), (26, 29), (26, 33), (27, 33),
   (28, 31), (28, 33), (29, 32), (29, 33), (30, 32), (30, 33), (31, 32), (31, 33), (32, 33)]

lemma karateEdgePairs_length : karateEdgePairs.length = 76 := (rfl)

/-- Adjacency bitmask for the 34-vertex Zachary's karate club network (`karateGraph`). -/
def karateMask (u : Fin 34) : ℕ :=
  match u.1 with
  | 0 => 2150252026 | 1 => 1076502669 | 2 => 4697629578 | 3 => 12423
  | 4 => 1089 | 5 => 66625 | 6 => 65585 | 7 => 15
  | 8 => 13958643717 | 9 => 8589934596 | 10 => 49 | 11 => 1
  | 12 => 9 | 13 => 15 | 14 => 12884901888 | 15 => 12884901888
  | 16 => 96 | 17 => 3 | 18 => 12884901888 | 19 => 8589934595
  | 20 => 12884901888 | 21 => 3 | 22 => 12884901888 | 23 => 13589544960
  | 24 => 2315255808 | 25 => 2172649472 | 26 => 9126805504
  | 27 => 8615100420 | 28 => 10737418244 | 29 => 12960399360
  | 30 => 12884902146 | 31 => 13203668993 | 32 => 12361974020
  | 33 => 8537293568
  | _ => 0

/-- The 34-vertex, 76-edge Zachary's karate club benchmark network from `FIGURES/karatek3.tex`. -/
def karateGraph : SimpleGraph (Fin 34) := maskGraph karateMask

/-- Decidable adjacency on `karateGraph`. -/
instance instDecidableRelKarateGraphAdj : DecidableRel karateGraph.Adj :=
  maskGraphDecidable karateMask

/-- Exact agreement between `karateGraph.Adj` and the 76-edge list `karateEdgePairs` transcribed
from `FIGURES/karatek3.tex`. -/
theorem karateGraph_adj_iff_mem_edgePairs (u v : Fin 34) :
    karateGraph.Adj u v ↔ (u, v) ∈ karateEdgePairs ∨ (v, u) ∈ karateEdgePairs := by
  fin_cases u <;> revert v <;> decide

private def karateNbrs (u : Fin 34) : List (Fin 34) :=
  match u.1 with
  | 0 => [1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 17, 19, 21, 31]
  | 1 => [0, 2, 3, 7, 13, 17, 19, 21, 30]
  | 2 => [1, 3, 7, 8, 9, 13, 27, 28, 32]
  | 3 => [0, 1, 2, 7, 12, 13] | 4 => [0, 6, 10] | 5 => [0, 6, 10, 16]
  | 6 => [0, 4, 5, 16] | 7 => [0, 1, 2, 3] | 8 => [0, 2, 30, 32, 33]
  | 9 => [2, 33] | 10 => [0, 4, 5] | 11 => [0] | 12 => [0, 3]
  | 13 => [0, 1, 2, 3] | 14 => [32, 33] | 15 => [32, 33] | 16 => [5, 6]
  | 17 => [0, 1] | 18 => [32, 33] | 19 => [0, 1, 33] | 20 => [32, 33]
  | 21 => [0, 1] | 22 => [32, 33] | 23 => [25, 27, 29, 32, 33]
  | 24 => [25, 27, 31] | 25 => [23, 24, 31] | 26 => [29, 33]
  | 27 => [2, 23, 24, 33] | 28 => [2, 31, 33] | 29 => [23, 26, 32, 33]
  | 30 => [1, 8, 32, 33] | 31 => [0, 24, 25, 28, 32, 33]
  | 32 => [2, 8, 14, 15, 18, 20, 22, 23, 29, 30, 31, 33]
  | 33 => [8, 9, 14, 15, 18, 19, 20, 22, 23, 26, 27, 28, 29, 30, 31, 32]
  | _ => []

private lemma karateNbrs_iff :
    ∀ u v : Fin 34, v ∈ karateNbrs u ↔ karateGraph.Adj u v := by
  intro u; fin_cases u <;> decide

private def karatePrio (u : Fin 34) : ℕ :=
  match u.1 with
  | 0 => 0 | 31 => 1 | 33 => 2 | 32 => 3 | 30 => 4
  | 1 => 5 | 8 => 6 | 2 => 7 | 3 => 8 | 12 => 9
  | 25 => 10 | 23 => 11 | 29 => 12 | 27 => 13 | 28 => 14
  | 24 => 15 | 26 => 16 | 6 => 17 | 4 => 18 | 5 => 19
  | 10 => 20 | 16 => 21 | k => k + 22

/-- `karateGraph` has `1` connected component before vertex removal. -/
theorem karateGraph_remainingComponents_empty : remainingComponents karateGraph ∅ = 1 := by
  rw [remainingComponents_eq_compRootsList karateNbrs_iff karatePrio
    (cut := fun _ ↦ false) (by simp) 6 (by decide)]
  decide

/-- `karateGraph` is connected. -/
theorem karateGraph_connected : karateGraph.Connected :=
  connected_of_remainingComponents_empty_eq_one karateGraph_remainingComponents_empty

/-- Removing vertex `0` (instructor, 1-indexed vertex `1`) splits `karateGraph` into `3` connected
components. -/
theorem karateGraph_remainingComponents_k3 : remainingComponents karateGraph {0} = 3 := by
  rw [remainingComponents_eq_compRootsList karateNbrs_iff karatePrio
    (cut := fun u ↦ u == 0) (by simp) 6 (by decide)]
  decide

/-- Removing vertices `{0, 1}` (1-indexed `{1, 2}`) splits `karateGraph` into `5` connected
components. -/
theorem karateGraph_remainingComponents_k5 : remainingComponents karateGraph {0, 1} = 5 := by
  rw [remainingComponents_eq_compRootsList karateNbrs_iff karatePrio
    (cut := fun u ↦ (u == 0) || (u == 1)) (by simp) 6 (by decide)]
  decide

/-- Removing vertices `{0, 2, 32, 33}` (1-indexed `{1, 3, 33, 34}`) splits `karateGraph` into `10`
connected components. -/
theorem karateGraph_remainingComponents_k10 :
    remainingComponents karateGraph {0, 2, 32, 33} = 10 := by
  rw [remainingComponents_eq_compRootsList karateNbrs_iff karatePrio
    (cut := fun u ↦ (u == 0) || (u == 2) || (u == 32) || (u == 33))
    (fun u ↦ by simp [or_assoc]) 6 (by decide)]
  decide

/-- `{0}` is an optimal unit-cost `3`-vertex cut of `karateGraph`. -/
theorem karateGraph_opt_cut_k3 : IsOptKVertexCut karateGraph (fun _ ↦ 1) 3 {0} := by
  refine ⟨isKVertexCut_iff.mpr (by rw [karateGraph_remainingComponents_k3]), fun V₀ hcut ↦ ?_⟩
  rw [cutCost_const_one, cutCost_const_one]
  have hne : V₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
    subst he; have := isKVertexCut_iff.mp hcut
    rw [karateGraph_remainingComponents_empty] at this; omega
  exact_mod_cast hne.card_pos

private lemma karate_reach_adj_or_eq {V₀ : Finset (Fin 34)} {u r : Fin 34}
    (hu : u ∉ V₀) (hr : r ∉ V₀) (h : u = r ∨ karateGraph.Adj u r) :
    (remainingGraph karateGraph V₀).Reachable ⟨u, hu⟩ ⟨r, hr⟩ :=
  h.elim (fun heq ↦ by subst heq; exact .refl _) fun hadj ↦ SimpleGraph.Adj.reachable hadj

private lemma karate_reach_two_hop {V₀ : Finset (Fin 34)} {u v w : Fin 34}
    (hu : u ∉ V₀) (hv : v ∉ V₀) (hw : w ∉ V₀)
    (h1 : karateGraph.Adj u v) (h2 : karateGraph.Adj v w) :
    (remainingGraph karateGraph V₀).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
  (SimpleGraph.Adj.reachable
    (show (remainingGraph karateGraph V₀).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h1)).trans
    (SimpleGraph.Adj.reachable
      (show (remainingGraph karateGraph V₀).Adj ⟨v, hv⟩ ⟨w, hw⟩ from h2))

private lemma exists_triple_of_pair_subset {V : Type*} [DecidableEq V] {V₀ : Finset V}
    {a b : V} (hab : a ≠ b) (ha : a ∈ V₀) (hb : b ∈ V₀) (hcard : V₀.card ≤ 3) :
    ∃ x : V, V₀ = {a, b, x} := by
  by_cases hsub : V₀ ⊆ {a, b}
  · refine ⟨b, le_antisymm (hsub.trans fun w hw ↦ ?_) fun w hw ↦ ?_⟩
    · rcases Finset.mem_insert.mp hw with rfl | hw' <;> simp_all
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
  · obtain ⟨x, hxV, hxab⟩ := Finset.not_subset.mp hsub
    have hsub3 : ({a, b, x} : Finset V) ⊆ V₀ := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hxa : a ≠ x := fun h ↦ hxab (h ▸ Finset.mem_insert_self a {b})
    have hxb : b ≠ x := fun h ↦ hxab (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hcard3 : ({a, b, x} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hxa]), Finset.card_pair hxb]
    exact ⟨x, (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm⟩

/-- `{0, 1}` is an optimal unit-cost `5`-vertex cut of `karateGraph`. -/
theorem karateGraph_opt_cut_k5 : IsOptKVertexCut karateGraph (fun _ ↦ 1) 5 {0, 1} := by
  refine ⟨isKVertexCut_iff.mpr (by rw [karateGraph_remainingComponents_k5]), fun V₀ hcut ↦ ?_⟩
  rw [cutCost_const_one, cutCost_const_one, show ({0, 1} : Finset (Fin 34)).card = 2 by decide]
  by_contra! hlt
  have hcard : V₀.card < 2 := by exact_mod_cast hlt
  have hk5 := isKVertexCut_iff.mp hcut
  rcases (by omega : V₀.card = 0 ∨ V₀.card = 1) with hc0 | hc1
  · rw [Finset.card_eq_zero.mp hc0, karateGraph_remainingComponents_empty] at hk5; omega
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    have hle : remainingComponents karateGraph {x} ≤ 4 := by
      by_cases hx0 : x = 0
      · subst hx0; rw [karateGraph_remainingComponents_k3]; decide
      · have h0n : (0 : Fin 34) ∉ ({x} : Finset (Fin 34)) :=
          fun h ↦ hx0 (Finset.mem_singleton.mp h).symm
        have hstep : ∀ u : Fin 34, u = 0 ∨ karateGraph.Adj u 0 ∨
            (karateGraph.Adj u 32 ∧ karateGraph.Adj u 33) ∨
            (karateGraph.Adj u 2 ∧ karateGraph.Adj u 33) ∨ u = 32 ∨ u = 33 ∨
            u = 2 ∨ u = 16 ∨ u = 24 ∨ u = 25 ∨ u = 26 := by decide
        have h2d : karateGraph.Adj 2 1 ∧ karateGraph.Adj 1 0 ∧
            karateGraph.Adj 2 3 ∧ karateGraph.Adj 3 0 := by decide
        have h16d : karateGraph.Adj 16 5 ∧ karateGraph.Adj 5 0 ∧
            karateGraph.Adj 16 6 ∧ karateGraph.Adj 6 0 := by decide
        have h32d : karateGraph.Adj 32 2 ∧ karateGraph.Adj 32 8 ∧ karateGraph.Adj 8 0 := by decide
        have h33d : karateGraph.Adj 33 19 ∧ karateGraph.Adj 19 0 ∧
            karateGraph.Adj 33 8 ∧ karateGraph.Adj 8 0 := by decide
        have h24d : karateGraph.Adj 24 31 ∧ karateGraph.Adj 31 0 := by decide
        have h25d : karateGraph.Adj 25 31 ∧ karateGraph.Adj 31 0 := by decide
        have h26d : karateGraph.Adj 26 29 ∧ karateGraph.Adj 26 33 := by decide
        have h29_32 : karateGraph.Adj 29 32 ∧ karateGraph.Adj 29 33 := by decide
        have h32_31 : karateGraph.Adj 32 31 ∧ karateGraph.Adj 24 27 ∧
            karateGraph.Adj 27 2 ∧ karateGraph.Adj 25 23 ∧ karateGraph.Adj 23 32 := by decide
        have reach2 : ∀ (hx2 : (2 : Fin 34) ∉ ({x} : Finset (Fin 34))),
            (remainingGraph karateGraph {x}).Reachable ⟨2, hx2⟩ ⟨0, h0n⟩ := fun hx2 ↦ by
          by_cases hx1 : (1 : Fin 34) ∈ ({x} : Finset (Fin 34))
          · have hx3 : (3 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
              have hx1' : x = 1 := (Finset.mem_singleton.mp hx1).symm
              have hx3' : x = 3 := (Finset.mem_singleton.mp h).symm; omega
            exact karate_reach_two_hop hx2 hx3 h0n h2d.2.2.1 h2d.2.2.2
          · exact karate_reach_two_hop hx2 hx1 h0n h2d.1 h2d.2.1
        have reach32 : ∀ (hx32 : (32 : Fin 34) ∉ ({x} : Finset (Fin 34))),
            (remainingGraph karateGraph {x}).Reachable ⟨32, hx32⟩ ⟨0, h0n⟩ := fun hx32 ↦ by
          by_cases hx8 : (8 : Fin 34) ∈ ({x} : Finset (Fin 34))
          · have hx2 : (2 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
              have hx8' : x = 8 := (Finset.mem_singleton.mp hx8).symm
              have hx2' : x = 2 := (Finset.mem_singleton.mp h).symm; omega
            exact (SimpleGraph.Adj.reachable
              (show (remainingGraph karateGraph {x}).Adj ⟨32, hx32⟩ ⟨2, hx2⟩ from h32d.1)).trans
              (reach2 hx2)
          · exact karate_reach_two_hop hx32 hx8 h0n h32d.2.1 h32d.2.2
        have reach33 : ∀ (hx33 : (33 : Fin 34) ∉ ({x} : Finset (Fin 34))),
            (remainingGraph karateGraph {x}).Reachable ⟨33, hx33⟩ ⟨0, h0n⟩ := fun hx33 ↦ by
          by_cases hx19 : (19 : Fin 34) ∈ ({x} : Finset (Fin 34))
          · have hx8 : (8 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
              have hx19' : x = 19 := (Finset.mem_singleton.mp hx19).symm
              have hx8' : x = 8 := (Finset.mem_singleton.mp h).symm; omega
            exact karate_reach_two_hop hx33 hx8 h0n h33d.2.2.1 h33d.2.2.2
          · exact karate_reach_two_hop hx33 hx19 h0n h33d.1 h33d.2.1
        have hleR : remainingComponents karateGraph {x} ≤ ({0} : Finset (Fin 34)).card := by
          refine remainingComponents_le_of_hubCover fun u hu ↦ ?_
          refine ⟨0, Finset.mem_singleton_self 0, h0n, ?_⟩
          rcases hstep u with
            rfl | ha0 | ⟨ha32, ha33⟩ | ⟨ha2, ha33⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact .refl _
          · exact SimpleGraph.Adj.reachable ha0
          · by_cases hx32 : (32 : Fin 34) ∈ ({x} : Finset (Fin 34))
            · have hx33 : (33 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
                have hx32' : x = 32 := (Finset.mem_singleton.mp hx32).symm
                have hx33' : x = 33 := (Finset.mem_singleton.mp h).symm; omega
              exact (SimpleGraph.Adj.reachable
                (show (remainingGraph karateGraph {x}).Adj ⟨u, hu⟩ ⟨33, hx33⟩ from ha33)).trans
                (reach33 hx33)
            · exact (SimpleGraph.Adj.reachable
                (show (remainingGraph karateGraph {x}).Adj ⟨u, hu⟩ ⟨32, hx32⟩ from ha32)).trans
                (reach32 hx32)
          · by_cases hx2 : (2 : Fin 34) ∈ ({x} : Finset (Fin 34))
            · have hx33 : (33 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
                have hx2' : x = 2 := (Finset.mem_singleton.mp hx2).symm
                have hx33' : x = 33 := (Finset.mem_singleton.mp h).symm; omega
              exact (SimpleGraph.Adj.reachable
                (show (remainingGraph karateGraph {x}).Adj ⟨u, hu⟩ ⟨33, hx33⟩ from ha33)).trans
                (reach33 hx33)
            · exact (SimpleGraph.Adj.reachable
                (show (remainingGraph karateGraph {x}).Adj ⟨u, hu⟩ ⟨2, hx2⟩ from ha2)).trans
                (reach2 hx2)
          · exact reach32 hu
          · exact reach33 hu
          · exact reach2 hu
          · by_cases hx5 : (5 : Fin 34) ∈ ({x} : Finset (Fin 34))
            · have hx6 : (6 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
                have hx5' : x = 5 := (Finset.mem_singleton.mp hx5).symm
                have hx6' : x = 6 := (Finset.mem_singleton.mp h).symm; omega
              exact karate_reach_two_hop hu hx6 h0n h16d.2.2.1 h16d.2.2.2
            · exact karate_reach_two_hop hu hx5 h0n h16d.1 h16d.2.1
          · by_cases hx31 : (31 : Fin 34) ∈ ({x} : Finset (Fin 34))
            · have hx27 : (27 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
                have hx31' : x = 31 := (Finset.mem_singleton.mp hx31).symm
                have hx27' : x = 27 := (Finset.mem_singleton.mp h).symm; omega
              have hx2 : (2 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
                have hx31' : x = 31 := (Finset.mem_singleton.mp hx31).symm
                have hx2' : x = 2 := (Finset.mem_singleton.mp h).symm; omega
              exact (karate_reach_two_hop hu hx27 hx2 h32_31.2.1 h32_31.2.2.1).trans (reach2 hx2)
            · exact karate_reach_two_hop hu hx31 h0n h24d.1 h24d.2
          · by_cases hx31 : (31 : Fin 34) ∈ ({x} : Finset (Fin 34))
            · have hx23 : (23 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
                have hx31' : x = 31 := (Finset.mem_singleton.mp hx31).symm
                have hx23' : x = 23 := (Finset.mem_singleton.mp h).symm; omega
              have hx32 : (32 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
                have hx31' : x = 31 := (Finset.mem_singleton.mp hx31).symm
                have hx32' : x = 32 := (Finset.mem_singleton.mp h).symm; omega
              exact (karate_reach_two_hop hu hx23 hx32 h32_31.2.2.2.1 h32_31.2.2.2.2).trans
                (reach32 hx32)
            · exact karate_reach_two_hop hu hx31 h0n h25d.1 h25d.2
          · by_cases hx33 : (33 : Fin 34) ∈ ({x} : Finset (Fin 34))
            · have hx29 : (29 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
                have hx33' : x = 33 := (Finset.mem_singleton.mp hx33).symm
                have hx29' : x = 29 := (Finset.mem_singleton.mp h).symm; omega
              have hx32 : (32 : Fin 34) ∉ ({x} : Finset (Fin 34)) := fun h ↦ by
                have hx33' : x = 33 := (Finset.mem_singleton.mp hx33).symm
                have hx32' : x = 32 := (Finset.mem_singleton.mp h).symm; omega
              exact (karate_reach_two_hop hu hx29 hx32 h26d.1 h29_32.1).trans (reach32 hx32)
            · exact (SimpleGraph.Adj.reachable
                (show (remainingGraph karateGraph {x}).Adj ⟨26, hu⟩ ⟨33, hx33⟩ from
                  h26d.2)).trans (reach33 hx33)
        exact hleR.trans (by simp)
    omega

private lemma karate_reach_pair_two_hop {V₀ : Finset (Fin 34)} {u w a b : Fin 34}
    (hu : u ∉ V₀) (hw : w ∉ V₀) (hdisj : a ∉ V₀ ∨ b ∉ V₀)
    (h1a : karateGraph.Adj u a) (h2a : karateGraph.Adj a w)
    (h1b : karateGraph.Adj u b) (h2b : karateGraph.Adj b w) :
    (remainingGraph karateGraph V₀).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
  hdisj.elim
    (fun ha ↦ karate_reach_two_hop hu ha hw h1a h2a)
    (fun hb ↦ karate_reach_two_hop hu hb hw h1b h2b)

private lemma not_mem_pair_of_triple {p q x a b : Fin 34} (hab : a ≠ b)
    (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p) (hbq : b ≠ q) :
    a ∉ ({p, q, x} : Finset (Fin 34)) ∨ b ∉ ({p, q, x} : Finset (Fin 34)) := by
  by_cases hax : a = x
  · subst hax; right; simp [hab.symm, hbp, hbq]
  · left; simp [hap, haq, hax]

private lemma karate_reach_triple_two_hop {p q x u w a b : Fin 34}
    (hu : u ∉ ({p, q, x} : Finset (Fin 34))) (hw : w ∉ ({p, q, x} : Finset (Fin 34)))
    (hab : a ≠ b) (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p) (hbq : b ≠ q)
    (h1a : karateGraph.Adj u a) (h2a : karateGraph.Adj a w)
    (h1b : karateGraph.Adj u b) (h2b : karateGraph.Adj b w) :
    (remainingGraph karateGraph {p, q, x}).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
  karate_reach_pair_two_hop hu hw (not_mem_pair_of_triple hab hap haq hbp hbq) h1a h2a h1b h2b

private lemma karate_reach_three_hop {V₀ : Finset (Fin 34)} {u a b w : Fin 34}
    (hu : u ∉ V₀) (ha : a ∉ V₀) (hb : b ∉ V₀) (hw : w ∉ V₀)
    (h1 : karateGraph.Adj u a) (h2 : karateGraph.Adj a b) (h3 : karateGraph.Adj b w) :
    (remainingGraph karateGraph V₀).Reachable ⟨u, hu⟩ ⟨w, hw⟩ :=
  (SimpleGraph.Adj.reachable
    (show (remainingGraph karateGraph V₀).Adj ⟨u, hu⟩ ⟨a, ha⟩ from h1)).trans
    (karate_reach_two_hop ha hb hw h2 h3)

private lemma card_insert_le_add {α : Type*} [DecidableEq α] (a : α) (s : Finset α) {n : ℕ}
    (h : s.card ≤ n) : (insert a s).card ≤ n + 1 :=
  (Finset.card_insert_le a s).trans (Nat.add_le_add_right h 1)

private lemma karate_block4_reach {q x u : Fin 34}
    (hq4 : q ≠ 4) (hq5 : q ≠ 5) (hq6 : q ≠ 6) (hq10 : q ≠ 10)
    (huV : u ∉ ({0, q, x} : Finset (Fin 34)))
    (huB : u ∈ ({4, 5, 6, 10, 16} : Finset (Fin 34))) :
    let r4 : Fin 34 := if x = 4 then 6 else 4
    ∃ hr4 : r4 ∉ ({0, q, x} : Finset (Fin 34)),
      (remainingGraph karateGraph {0, q, x}).Reachable ⟨u, huV⟩ ⟨r4, hr4⟩ := by
  have hB : karateGraph.Adj 4 6 ∧ karateGraph.Adj 4 10 ∧ karateGraph.Adj 5 6 ∧
      karateGraph.Adj 5 10 ∧ karateGraph.Adj 5 16 ∧ karateGraph.Adj 6 16 := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at huB
  dsimp only
  by_cases hx4 : x = 4
  · subst hx4
    simp only [↓reduceIte]
    have h6n : (6 : Fin 34) ∉ ({0, q, 4} : Finset (Fin 34)) := by simp [hq6.symm]
    have h5n : (5 : Fin 34) ∉ ({0, q, 4} : Finset (Fin 34)) := by simp [hq5.symm]
    refine ⟨h6n, ?_⟩
    rcases huB with rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) huV
    · exact SimpleGraph.Adj.reachable hB.2.2.1
    · exact .refl _
    · exact karate_reach_two_hop huV h5n h6n hB.2.2.2.1.symm hB.2.2.1
    · exact SimpleGraph.Adj.reachable hB.2.2.2.2.2.symm
  · simp only [hx4, ↓reduceIte]
    have h4n : (4 : Fin 34) ∉ ({0, q, x} : Finset (Fin 34)) := by
      simp [Ne.symm hx4, hq4.symm]
    refine ⟨h4n, ?_⟩
    rcases huB with rfl | rfl | rfl | rfl | rfl
    · exact .refl _
    · by_cases hx6 : x = 6
      · have h10n : (10 : Fin 34) ∉ ({0, q, x} : Finset (Fin 34)) := by
          simp [hx6, hq10.symm]
        exact karate_reach_two_hop huV h10n h4n hB.2.2.2.1 hB.2.1.symm
      · have h6n : (6 : Fin 34) ∉ ({0, q, x} : Finset (Fin 34)) := by
          simp [Ne.symm hx6, hq6.symm]
        exact karate_reach_two_hop huV h6n h4n hB.2.2.1 hB.1.symm
    · exact SimpleGraph.Adj.reachable hB.1.symm
    · exact SimpleGraph.Adj.reachable hB.2.1.symm
    · by_cases hx6 : x = 6
      · have h5n : (5 : Fin 34) ∉ ({0, q, x} : Finset (Fin 34)) := by
          simp [hx6, hq5.symm]
        have h10n : (10 : Fin 34) ∉ ({0, q, x} : Finset (Fin 34)) := by
          simp [hx6, hq10.symm]
        exact karate_reach_three_hop huV h5n h10n h4n hB.2.2.2.2.1.symm hB.2.2.2.1 hB.2.1.symm
      · have h6n : (6 : Fin 34) ∉ ({0, q, x} : Finset (Fin 34)) := by
          simp [Ne.symm hx6, hq6.symm]
        exact karate_reach_two_hop huV h6n h4n hB.2.2.2.2.2.symm hB.1.symm

private lemma karateGraph_remainingComponents_0_32_33_lt :
    remainingComponents karateGraph {0, 32, 33} < 10 := by
  let V₀ : Finset (Fin 34) := {0, 32, 33}
  let R : Finset (Fin 34) := {1, 4, 11, 14, 15, 18, 20, 22}
  have hcov : ∀ u : Fin 34, u ∈ V₀ ∨ u ∈ R ∨ karateGraph.Adj u 1 ∨
      u ∈ ({5, 6, 10, 16} : Finset (Fin 34)) ∨ karateGraph.Adj u 2 ∨
      u = 12 ∨ u = 23 ∨ u = 24 ∨ u = 25 ∨ u = 31 ∨ u = 29 ∨ u = 26 := by decide
  have ha1 : karateGraph.Adj 2 1 ∧ karateGraph.Adj 12 3 ∧ karateGraph.Adj 3 1 ∧
      karateGraph.Adj 23 27 ∧ karateGraph.Adj 24 27 ∧ karateGraph.Adj 27 2 := by decide
  have ha2 : karateGraph.Adj 25 24 ∧ karateGraph.Adj 31 24 ∧ karateGraph.Adj 29 23 ∧
      karateGraph.Adj 26 29 := by decide
  have haB : karateGraph.Adj 4 6 ∧ karateGraph.Adj 4 10 ∧ karateGraph.Adj 5 6 ∧
      karateGraph.Adj 16 6 := by decide
  have h1n : (1 : Fin 34) ∉ V₀ := by decide
  have h2n : (2 : Fin 34) ∉ V₀ := by decide
  have h3n : (3 : Fin 34) ∉ V₀ := by decide
  have h4n : (4 : Fin 34) ∉ V₀ := by decide
  have h6n : (6 : Fin 34) ∉ V₀ := by decide
  have h23n : (23 : Fin 34) ∉ V₀ := by decide
  have h24n : (24 : Fin 34) ∉ V₀ := by decide
  have h27n : (27 : Fin 34) ∉ V₀ := by decide
  have h29n : (29 : Fin 34) ∉ V₀ := by decide
  have hr27 : (remainingGraph karateGraph V₀).Reachable ⟨27, h27n⟩ ⟨1, h1n⟩ :=
    karate_reach_two_hop h27n h2n h1n ha1.2.2.2.2.2 ha1.1
  have hr24 : (remainingGraph karateGraph V₀).Reachable ⟨24, h24n⟩ ⟨1, h1n⟩ :=
    (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph V₀).Adj
      ⟨24, h24n⟩ ⟨27, h27n⟩ from ha1.2.2.2.2.1)).trans hr27
  have hr23 : (remainingGraph karateGraph V₀).Reachable ⟨23, h23n⟩ ⟨1, h1n⟩ :=
    (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph V₀).Adj
      ⟨23, h23n⟩ ⟨27, h27n⟩ from ha1.2.2.2.1)).trans hr27
  have hle : remainingComponents karateGraph V₀ ≤ R.card := by
    refine remainingComponents_le_of_hubCover fun u hu ↦ ?_
    rcases hcov u with h0 | hR | ha1u | hB | ha2u | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h0 hu
    · exact ⟨u, hR, hu, .refl _⟩
    · exact ⟨1, by simp [R], h1n, SimpleGraph.Adj.reachable ha1u⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl | rfl
      · exact ⟨4, by simp [R], h4n, karate_reach_two_hop hu h6n h4n haB.2.2.1 haB.1.symm⟩
      · exact ⟨4, by simp [R], h4n, SimpleGraph.Adj.reachable haB.1.symm⟩
      · exact ⟨4, by simp [R], h4n, SimpleGraph.Adj.reachable haB.2.1.symm⟩
      · exact ⟨4, by simp [R], h4n, karate_reach_two_hop hu h6n h4n haB.2.2.2 haB.1.symm⟩
    · exact ⟨1, by simp [R], h1n, karate_reach_two_hop hu h2n h1n ha2u ha1.1⟩
    · exact ⟨1, by simp [R], h1n, karate_reach_two_hop hu h3n h1n ha1.2.1 ha1.2.2.1⟩
    · exact ⟨1, by simp [R], h1n, hr23⟩
    · exact ⟨1, by simp [R], h1n, hr24⟩
    · exact ⟨1, by simp [R], h1n,
        (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph V₀).Adj
          ⟨25, hu⟩ ⟨24, h24n⟩ from ha2.1)).trans hr24⟩
    · exact ⟨1, by simp [R], h1n,
        (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph V₀).Adj
          ⟨31, hu⟩ ⟨24, h24n⟩ from ha2.2.1)).trans hr24⟩
    · exact ⟨1, by simp [R], h1n,
        (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph V₀).Adj
          ⟨29, hu⟩ ⟨23, h23n⟩ from ha2.2.2.1)).trans hr23⟩
    · exact ⟨1, by simp [R], h1n,
        (karate_reach_two_hop hu h29n h23n ha2.2.2.2 ha2.2.2.1).trans hr23⟩
  have hRcard : R.card = 8 := by decide
  exact lt_of_le_of_lt (hle.trans_eq hRcard) (by decide)

/-- `{0, 2, 32, 33}` is an optimal unit-cost `10`-vertex cut of `karateGraph`. -/
theorem karateGraph_opt_cut_k10 : IsOptKVertexCut karateGraph (fun _ ↦ 1) 10 {0, 2, 32, 33} := by
  refine ⟨isKVertexCut_iff.mpr (by rw [karateGraph_remainingComponents_k10]), fun V₀ hcut ↦ ?_⟩
  rw [cutCost_const_one, cutCost_const_one,
    show ({0, 2, 32, 33} : Finset (Fin 34)).card = 4 by decide]
  by_contra! hlt
  have hcard : V₀.card ≤ 3 := by
    have : V₀.card < 4 := by exact_mod_cast hlt
    omega
  have hk10 : 10 ≤ remainingComponents karateGraph V₀ := isKVertexCut_iff.mp hcut
  have hnot10 : remainingComponents karateGraph V₀ < 10 := by
    by_cases h0 : (0 : Fin 34) ∈ V₀
    · by_cases h1 : (1 : Fin 34) ∈ V₀
      · obtain ⟨x, rfl⟩ := exists_triple_of_pair_subset (by decide) h0 h1 hcard
        let r2 : Fin 34 := if x = 2 then 33 else 2
        let r4 : Fin 34 := if x = 4 then 6 else 4
        let R : Finset (Fin 34) := {r2, r4, 11, 12, 17, 19, 21}
        have hRcard : R.card ≤ 7 :=
          card_insert_le_add _ _ (card_insert_le_add _ _ (by decide))
        have hcov : ∀ u : Fin 34, u ∈ ({0, 1} : Finset (Fin 34)) ∨
            u ∈ ({11, 12, 17, 19, 21} : Finset (Fin 34)) ∨
            u ∈ ({4, 5, 6, 10, 16} : Finset (Fin 34)) ∨
            u ∈ ({2, 3, 7, 13} : Finset (Fin 34)) ∨
            (u = 24 ∨ u = 25) ∨
            (u = 33 ∨ karateGraph.Adj u 33) := by decide
        have h33_split : ∀ u : Fin 34, (u = 33 ∨ karateGraph.Adj u 33) →
            u ∈ ({11, 12, 17, 19, 21} : Finset (Fin 34)) ∨ u = 33 ∨ u = 32 ∨
            karateGraph.Adj u 2 ∨ karateGraph.Adj u 32 ∨ u = 26 := by decide
        have hadj_a : karateGraph.Adj 2 32 ∧ karateGraph.Adj 32 33 ∧ karateGraph.Adj 2 8 ∧
            karateGraph.Adj 8 33 ∧ karateGraph.Adj 3 12 ∧ karateGraph.Adj 7 3 ∧
            karateGraph.Adj 13 3 ∧ karateGraph.Adj 3 2 ∧ karateGraph.Adj 7 2 ∧
            karateGraph.Adj 13 2 := by decide
        have hadj_b : karateGraph.Adj 24 27 ∧ karateGraph.Adj 27 2 ∧ karateGraph.Adj 27 33 ∧
            karateGraph.Adj 24 25 ∧ karateGraph.Adj 25 23 ∧ karateGraph.Adj 23 33 ∧
            karateGraph.Adj 23 32 ∧ karateGraph.Adj 26 29 ∧ karateGraph.Adj 29 32 := by decide
        have hleR : remainingComponents karateGraph {0, 1, x} ≤ R.card := by
          refine remainingComponents_le_of_hubCover fun u hu ↦ ?_
          have hr2n : r2 ∉ ({0, 1, x} : Finset (Fin 34)) := by
            by_cases hx2 : x = 2
            · simp [r2, hx2]
            · simp [r2, hx2, Ne.symm hx2]
          have hreach2 : ∀ (h2 : (2 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34))),
              (remainingGraph karateGraph {0, 1, x}).Reachable ⟨2, h2⟩ ⟨r2, hr2n⟩ := fun h2 ↦ by
            by_cases hx2 : x = 2
            · subst hx2
              exact absurd (by simp : (2 : Fin 34) ∈ ({0, 1, 2} : Finset (Fin 34))) h2
            · have : (⟨2, h2⟩ : ↑((({0, 1, x} : Finset (Fin 34)) : Set (Fin 34))ᶜ)) =
                  ⟨r2, hr2n⟩ := Subtype.ext (by simp [r2, hx2])
              rw [this]
          have hreach33 : ∀ (h33 : (33 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34))),
              (remainingGraph karateGraph {0, 1, x}).Reachable ⟨33, h33⟩ ⟨r2, hr2n⟩ := fun h33 ↦ by
            by_cases hx2 : x = 2
            · have : (⟨33, h33⟩ : ↑((({0, 1, x} : Finset (Fin 34)) : Set (Fin 34))ᶜ)) =
                  ⟨r2, hr2n⟩ := Subtype.ext (by simp [r2, hx2])
              rw [this]
            · have h2 : (2 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [Ne.symm hx2]
              exact (karate_reach_triple_two_hop h33 h2 (by decide) (by decide) (by decide)
                (by decide) (by decide) hadj_a.2.1.symm hadj_a.1.symm
                hadj_a.2.2.2.1.symm hadj_a.2.2.1.symm).trans (hreach2 h2)
          have hreach_n33 : ∀ {w : Fin 34} (hw : w ∉ ({0, 1, x} : Finset (Fin 34))),
              (w = 33 ∨ karateGraph.Adj w 33) → w ∉ ({11, 12, 17, 19, 21} : Finset (Fin 34)) →
              (remainingGraph karateGraph {0, 1, x}).Reachable ⟨w, hw⟩ ⟨r2, hr2n⟩ :=
            fun {w} hw hw33 hwnR ↦ by
              by_cases hx33 : x = 33
              · have h2 : (2 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [hx33]
                have h32 : (32 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [hx33]
                have h29 : (29 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [hx33]
                rcases h33_split w hw33 with hR | rfl | rfl | ha2 | ha32 | rfl
                · exact absurd hR hwnR
                · exact absurd (by simp [hx33]) hw
                · exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph {0, 1, x}).Adj
                    ⟨32, hw⟩ ⟨2, h2⟩ from hadj_a.1.symm)).trans (hreach2 h2)
                · exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph {0, 1, x}).Adj
                    ⟨w, hw⟩ ⟨2, h2⟩ from ha2)).trans (hreach2 h2)
                · exact (karate_reach_two_hop hw h32 h2 ha32 hadj_a.1.symm).trans (hreach2 h2)
                · exact (karate_reach_three_hop hw h29 h32 h2 hadj_b.2.2.2.2.2.2.2.1
                    hadj_b.2.2.2.2.2.2.2.2 hadj_a.1.symm).trans (hreach2 h2)
              · have h33n : (33 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by
                  simp [Ne.symm hx33]
                exact (karate_reach_adj_or_eq hw h33n hw33).trans (hreach33 h33n)
          rcases hcov u with h01 | hRmem | hB | h237 | h245 | h33c
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h01
            rcases h01 with rfl | rfl <;> exact absurd (by simp) hu
          · refine ⟨u, ?_, hu, .refl _⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hRmem
            rcases hRmem with rfl | rfl | rfl | rfl | rfl <;> simp [R]
          · obtain ⟨hr4, hru⟩ := karate_block4_reach (by decide) (by decide) (by decide)
              (by decide) hu hB
            exact ⟨r4, by simp [R], hr4, hru⟩
          · by_cases hx2 : x = 2
            · have h12n : (12 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [hx2]
              have h3n : (3 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [hx2]
              simp only [Finset.mem_insert, Finset.mem_singleton] at h237
              rcases h237 with rfl | rfl | rfl | rfl
              · exact absurd (by simp [hx2]) hu
              · exact ⟨12, by simp [R], h12n, SimpleGraph.Adj.reachable hadj_a.2.2.2.2.1⟩
              · exact ⟨12, by simp [R], h12n,
                  karate_reach_two_hop hu h3n h12n hadj_a.2.2.2.2.2.1 hadj_a.2.2.2.2.1⟩
              · exact ⟨12, by simp [R], h12n,
                  karate_reach_two_hop hu h3n h12n hadj_a.2.2.2.2.2.2.1 hadj_a.2.2.2.2.1⟩
            · have h2n : (2 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by
                simp [Ne.symm hx2]
              refine ⟨r2, by simp [R], hr2n, (karate_reach_adj_or_eq hu h2n ?_).trans (hreach2 h2n)⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at h237
              rcases h237 with rfl | rfl | rfl | rfl
              · exact .inl rfl
              · exact .inr hadj_a.2.2.2.2.2.2.2.1
              · exact .inr hadj_a.2.2.2.2.2.2.2.2.1
              · exact .inr hadj_a.2.2.2.2.2.2.2.2.2
          · rcases h245 with rfl | rfl
            · refine ⟨r2, by simp [R], hr2n, ?_⟩
              by_cases hx27 : x = 27
              · have h25n : (25 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [hx27]
                have h23n : (23 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [hx27]
                have h33n : (33 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [hx27]
                exact (karate_reach_three_hop hu h25n h23n h33n hadj_b.2.2.2.1 hadj_b.2.2.2.2.1
                  hadj_b.2.2.2.2.2.1).trans (hreach33 h33n)
              · have h27n : (27 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by
                  simp [Ne.symm hx27]
                exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph {0, 1, x}).Adj
                  ⟨24, hu⟩ ⟨27, h27n⟩ from hadj_b.1)).trans
                  (hreach_n33 h27n (.inr hadj_b.2.2.1) (by decide))
            · refine ⟨r2, by simp [R], hr2n, ?_⟩
              by_cases hx23 : x = 23
              · have h24n : (24 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [hx23]
                have h27n : (27 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [hx23]
                have h2n : (2 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by simp [hx23]
                exact (karate_reach_three_hop hu h24n h27n h2n hadj_b.2.2.2.1.symm hadj_b.1
                  hadj_b.2.1).trans (hreach2 h2n)
              · have h23n : (23 : Fin 34) ∉ ({0, 1, x} : Finset (Fin 34)) := by
                  simp [Ne.symm hx23]
                exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph {0, 1, x}).Adj
                  ⟨25, hu⟩ ⟨23, h23n⟩ from hadj_b.2.2.2.2.1)).trans
                  (hreach_n33 h23n (.inr hadj_b.2.2.2.2.2.1) (by decide))
          · by_cases huR : u ∈ ({11, 12, 17, 19, 21} : Finset (Fin 34))
            · refine ⟨u, ?_, hu, .refl _⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at huR
              rcases huR with rfl | rfl | rfl | rfl | rfl <;> simp [R]
            · exact ⟨r2, by simp [R], hr2n, hreach_n33 hu h33c huR⟩
        omega
      · by_cases h32 : (32 : Fin 34) ∈ V₀
        · obtain ⟨x, rfl⟩ := exists_triple_of_pair_subset (by decide) h0 h32 hcard
          by_cases hx33 : x = 33
          · subst hx33; exact karateGraph_remainingComponents_0_32_33_lt
          · have h33n : (33 : Fin 34) ∉ ({0, 32, x} : Finset (Fin 34)) := by
              simp [Ne.symm hx33]
            let r4 : Fin 34 := if x = 4 then 6 else 4
            let R : Finset (Fin 34) := {33, r4, 11, 12, 17, 21}
            have hRcard : R.card ≤ 6 :=
              card_insert_le_add _ _ (card_insert_le_add _ _ (by decide))
            have hcov : ∀ u : Fin 34, u ∈ ({0, 32} : Finset (Fin 34)) ∨
                u ∈ ({11, 12, 17, 21} : Finset (Fin 34)) ∨
                u ∈ ({4, 5, 6, 10, 16} : Finset (Fin 34)) ∨
                (u = 33 ∨ karateGraph.Adj u 33) ∨
                u = 2 ∨ u = 1 ∨ u ∈ ({3, 7, 13} : Finset (Fin 34)) ∨
                u = 24 ∨ u = 25 := by decide
            have hadj2 : karateGraph.Adj 2 8 ∧ karateGraph.Adj 8 33 ∧ karateGraph.Adj 2 27 ∧
                karateGraph.Adj 27 33 ∧ karateGraph.Adj 1 30 ∧ karateGraph.Adj 30 33 ∧
                karateGraph.Adj 1 19 ∧ karateGraph.Adj 19 33 := by decide
            have hadj3 : karateGraph.Adj 3 1 ∧ karateGraph.Adj 7 1 ∧ karateGraph.Adj 13 1 ∧
                karateGraph.Adj 3 2 ∧ karateGraph.Adj 7 2 ∧ karateGraph.Adj 13 2 ∧
                karateGraph.Adj 24 27 ∧ karateGraph.Adj 24 25 ∧ karateGraph.Adj 25 23 ∧
                karateGraph.Adj 23 33 := by decide
            have hleR : remainingComponents karateGraph {0, 32, x} ≤ R.card := by
              refine remainingComponents_le_of_hubCover fun u hu ↦ ?_
              have hreach2 : ∀ h2 : (2 : Fin 34) ∉ ({0, 32, x} : Finset (Fin 34)),
                  (remainingGraph karateGraph {0, 32, x}).Reachable ⟨2, h2⟩ ⟨33, h33n⟩ :=
                fun h2 ↦ karate_reach_triple_two_hop h2 h33n (by decide) (by decide) (by decide)
                  (by decide) (by decide) hadj2.1 hadj2.2.1 hadj2.2.2.1 hadj2.2.2.2.1
              have hreach1 : ∀ h1 : (1 : Fin 34) ∉ ({0, 32, x} : Finset (Fin 34)),
                  (remainingGraph karateGraph {0, 32, x}).Reachable ⟨1, h1⟩ ⟨33, h33n⟩ :=
                fun h1 ↦ karate_reach_triple_two_hop h1 h33n (by decide) (by decide) (by decide)
                  (by decide) (by decide) hadj2.2.2.2.2.1 hadj2.2.2.2.2.2.1
                  hadj2.2.2.2.2.2.2.1 hadj2.2.2.2.2.2.2.2
              rcases hcov u with h032 | hRmem | hB | h33c | rfl | rfl | h37 | rfl | rfl
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h032
                rcases h032 with rfl | rfl <;> exact absurd (by simp) hu
              · refine ⟨u, ?_, hu, .refl _⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hRmem
                rcases hRmem with rfl | rfl | rfl | rfl <;> simp [R]
              · obtain ⟨hr4, hru⟩ := karate_block4_reach (by decide) (by decide) (by decide)
                  (by decide) hu hB
                exact ⟨r4, by simp [R], hr4, hru⟩
              · exact ⟨33, by simp [R], h33n, karate_reach_adj_or_eq hu h33n h33c⟩
              · exact ⟨33, by simp [R], h33n, hreach2 hu⟩
              · exact ⟨33, by simp [R], h33n, hreach1 hu⟩
              · refine ⟨33, by simp [R], h33n, ?_⟩
                by_cases hx1 : x = 1
                · have h2n : (2 : Fin 34) ∉ ({0, 32, x} : Finset (Fin 34)) := by simp [hx1]
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h37
                  rcases h37 with rfl | rfl | rfl
                  · exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                      {0, 32, x}).Adj ⟨3, hu⟩ ⟨2, h2n⟩ from hadj3.2.2.2.1)).trans (hreach2 h2n)
                  · exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                      {0, 32, x}).Adj ⟨7, hu⟩ ⟨2, h2n⟩ from hadj3.2.2.2.2.1)).trans (hreach2 h2n)
                  · exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                      {0, 32, x}).Adj ⟨13, hu⟩ ⟨2, h2n⟩ from hadj3.2.2.2.2.2.1)).trans
                      (hreach2 h2n)
                · have h1n : (1 : Fin 34) ∉ ({0, 32, x} : Finset (Fin 34)) := by
                    simp [Ne.symm hx1]
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h37
                  rcases h37 with rfl | rfl | rfl
                  · exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                      {0, 32, x}).Adj ⟨3, hu⟩ ⟨1, h1n⟩ from hadj3.1)).trans (hreach1 h1n)
                  · exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                      {0, 32, x}).Adj ⟨7, hu⟩ ⟨1, h1n⟩ from hadj3.2.1)).trans (hreach1 h1n)
                  · exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                      {0, 32, x}).Adj ⟨13, hu⟩ ⟨1, h1n⟩ from hadj3.2.2.1)).trans (hreach1 h1n)
              · refine ⟨33, by simp [R], h33n, ?_⟩
                by_cases hx27 : x = 27
                · have h25n : (25 : Fin 34) ∉ ({0, 32, x} : Finset (Fin 34)) := by
                    simp [hx27]
                  have h23n : (23 : Fin 34) ∉ ({0, 32, x} : Finset (Fin 34)) := by
                    simp [hx27]
                  exact karate_reach_three_hop hu h25n h23n h33n
                    hadj3.2.2.2.2.2.2.2.1 hadj3.2.2.2.2.2.2.2.2.1 hadj3.2.2.2.2.2.2.2.2.2
                · have h27n : (27 : Fin 34) ∉ ({0, 32, x} : Finset (Fin 34)) := by
                    simp [Ne.symm hx27]
                  exact karate_reach_two_hop hu h27n h33n hadj3.2.2.2.2.2.2.1 hadj2.2.2.2.1
              · refine ⟨33, by simp [R], h33n, ?_⟩
                by_cases hx23 : x = 23
                · have h24n : (24 : Fin 34) ∉ ({0, 32, x} : Finset (Fin 34)) := by
                    simp [hx23]
                  have h27n : (27 : Fin 34) ∉ ({0, 32, x} : Finset (Fin 34)) := by
                    simp [hx23]
                  exact karate_reach_three_hop hu h24n h27n h33n
                    hadj3.2.2.2.2.2.2.2.1.symm hadj3.2.2.2.2.2.2.1 hadj2.2.2.2.1
                · have h23n : (23 : Fin 34) ∉ ({0, 32, x} : Finset (Fin 34)) := by
                    simp [Ne.symm hx23]
                  exact karate_reach_two_hop hu h23n h33n
                    hadj3.2.2.2.2.2.2.2.2.1 hadj3.2.2.2.2.2.2.2.2.2
            omega
        · by_cases h33 : (33 : Fin 34) ∈ V₀
          · obtain ⟨x, rfl⟩ := exists_triple_of_pair_subset (by decide) h0 h33 hcard
            by_cases hx32 : x = 32
            · have heq : ({0, 33, x} : Finset (Fin 34)) = {0, 32, 33} := by
                subst hx32; decide
              rw [heq]; exact karateGraph_remainingComponents_0_32_33_lt
            · have h32n : (32 : Fin 34) ∉ ({0, 33, x} : Finset (Fin 34)) := by
                simp [Ne.symm hx32]
              let r4 : Fin 34 := if x = 4 then 6 else 4
              let R : Finset (Fin 34) := {32, r4, 9, 11, 12, 17, 19, 21, 26}
              have hRcard : R.card ≤ 9 :=
                card_insert_le_add _ _ (card_insert_le_add _ _ (by decide))
              have hcov : ∀ u : Fin 34, u ∈ ({0, 33} : Finset (Fin 34)) ∨
                  u ∈ ({9, 11, 12, 17, 19, 21, 26} : Finset (Fin 34)) ∨
                  u ∈ ({4, 5, 6, 10, 16} : Finset (Fin 34)) ∨
                  (u = 32 ∨ karateGraph.Adj u 32) ∨
                  u = 1 ∨ u ∈ ({3, 7, 13} : Finset (Fin 34)) ∨
                  u = 27 ∨ u = 28 ∨ u = 25 ∨ u = 24 := by decide
              have hadj1 : karateGraph.Adj 1 2 ∧ karateGraph.Adj 2 32 ∧ karateGraph.Adj 1 30 ∧
                  karateGraph.Adj 30 32 ∧ karateGraph.Adj 3 1 ∧ karateGraph.Adj 7 1 ∧
                  karateGraph.Adj 13 1 ∧ karateGraph.Adj 3 2 ∧ karateGraph.Adj 7 2 ∧
                  karateGraph.Adj 13 2 := by decide
              have hadj2 : karateGraph.Adj 27 2 ∧ karateGraph.Adj 27 23 ∧ karateGraph.Adj 23 32 ∧
                  karateGraph.Adj 28 2 ∧ karateGraph.Adj 28 31 ∧ karateGraph.Adj 31 32 ∧
                  karateGraph.Adj 25 23 ∧ karateGraph.Adj 25 31 ∧ karateGraph.Adj 24 31 ∧
                  karateGraph.Adj 24 25 := by decide
              have hleR : remainingComponents karateGraph {0, 33, x} ≤ R.card := by
                refine remainingComponents_le_of_hubCover fun u hu ↦ ?_
                have hreach1 : ∀ h1 : (1 : Fin 34) ∉ ({0, 33, x} : Finset (Fin 34)),
                    (remainingGraph karateGraph {0, 33, x}).Reachable ⟨1, h1⟩ ⟨32, h32n⟩ :=
                  fun h1 ↦ karate_reach_triple_two_hop h1 h32n (by decide) (by decide) (by decide)
                    (by decide) (by decide) hadj1.1 hadj1.2.1 hadj1.2.2.1 hadj1.2.2.2.1
                rcases hcov u with h033 | hRmem | hB | h32c | rfl | h37 | rfl | rfl | rfl | rfl
                · simp only [Finset.mem_insert, Finset.mem_singleton] at h033
                  rcases h033 with rfl | rfl <;> exact absurd (by simp) hu
                · refine ⟨u, ?_, hu, .refl _⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hRmem
                  rcases hRmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [R]
                · obtain ⟨hr4, hru⟩ := karate_block4_reach (by decide) (by decide) (by decide)
                    (by decide) hu hB
                  exact ⟨r4, by simp [R], hr4, hru⟩
                · exact ⟨32, by simp [R], h32n, karate_reach_adj_or_eq hu h32n h32c⟩
                · exact ⟨32, by simp [R], h32n, hreach1 hu⟩
                · refine ⟨32, by simp [R], h32n, ?_⟩
                  by_cases hx2 : x = 2
                  · have h1n : (1 : Fin 34) ∉ ({0, 33, x} : Finset (Fin 34)) := by simp [hx2]
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h37
                    rcases h37 with rfl | rfl | rfl
                    · exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                        {0, 33, x}).Adj ⟨3, hu⟩ ⟨1, h1n⟩ from hadj1.2.2.2.2.1)).trans (hreach1 h1n)
                    · exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                        {0, 33, x}).Adj ⟨7, hu⟩ ⟨1, h1n⟩ from hadj1.2.2.2.2.2.1)).trans
                        (hreach1 h1n)
                    · exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                        {0, 33, x}).Adj ⟨13, hu⟩ ⟨1, h1n⟩ from hadj1.2.2.2.2.2.2.1)).trans
                        (hreach1 h1n)
                  · have h2n : (2 : Fin 34) ∉ ({0, 33, x} : Finset (Fin 34)) := by
                      simp [Ne.symm hx2]
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h37
                    rcases h37 with rfl | rfl | rfl
                    · exact karate_reach_two_hop hu h2n h32n hadj1.2.2.2.2.2.2.2.1 hadj1.2.1
                    · exact karate_reach_two_hop hu h2n h32n hadj1.2.2.2.2.2.2.2.2.1 hadj1.2.1
                    · exact karate_reach_two_hop hu h2n h32n hadj1.2.2.2.2.2.2.2.2.2 hadj1.2.1
                · exact ⟨32, by simp [R], h32n, karate_reach_triple_two_hop hu h32n (by decide)
                    (by decide) (by decide) (by decide) (by decide)
                    hadj2.1 hadj1.2.1 hadj2.2.1 hadj2.2.2.1⟩
                · exact ⟨32, by simp [R], h32n, karate_reach_triple_two_hop hu h32n (by decide)
                    (by decide) (by decide) (by decide) (by decide)
                    hadj2.2.2.2.1 hadj1.2.1 hadj2.2.2.2.2.1 hadj2.2.2.2.2.2.1⟩
                · exact ⟨32, by simp [R], h32n, karate_reach_triple_two_hop hu h32n (by decide)
                    (by decide) (by decide) (by decide) (by decide)
                    hadj2.2.2.2.2.2.2.1 hadj2.2.2.1 hadj2.2.2.2.2.2.2.2.1 hadj2.2.2.2.2.2.1⟩
                · refine ⟨32, by simp [R], h32n, ?_⟩
                  by_cases hx31 : x = 31
                  · have h25n : (25 : Fin 34) ∉ ({0, 33, x} : Finset (Fin 34)) := by
                      simp [hx31]
                    have h23n : (23 : Fin 34) ∉ ({0, 33, x} : Finset (Fin 34)) := by
                      simp [hx31]
                    exact karate_reach_three_hop hu h25n h23n h32n
                      hadj2.2.2.2.2.2.2.2.2.2 hadj2.2.2.2.2.2.2.1 hadj2.2.2.1
                  · have h31n : (31 : Fin 34) ∉ ({0, 33, x} : Finset (Fin 34)) := by
                      simp [Ne.symm hx31]
                    exact karate_reach_two_hop hu h31n h32n
                      hadj2.2.2.2.2.2.2.2.2.1 hadj2.2.2.2.2.2.1
              omega
          · let r4 : Fin 34 := if (4 : Fin 34) ∉ V₀ then 4 else 10
            let r24 : Fin 34 := if (24 : Fin 34) ∉ V₀ then 24 else 25
            let R : Finset (Fin 34) := {1, 32, r4, r24, 5, 6, 11, 12, 16}
            have hRcard : R.card ≤ 9 := by
              dsimp only [R]
              refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)) 1)) 1)) 1)
              decide
            have hcov_all : ∀ u : Fin 34, u = 0 ∨ (u = 1 ∨ karateGraph.Adj u 1) ∨
                (u = 32 ∨ karateGraph.Adj u 32) ∨ karateGraph.Adj u 33 ∨
                (u = 4 ∨ u = 10) ∨ (u = 24 ∨ u = 25) ∨
                u ∈ ({5, 6, 11, 12, 16} : Finset (Fin 34)) := by decide
            have hadj33_32 : karateGraph.Adj 33 32 := by decide
            have hadj10_4 : karateGraph.Adj 10 4 := by decide
            have hadj25_24 : karateGraph.Adj 25 24 := by decide
            have hleR : remainingComponents karateGraph V₀ ≤ R.card := by
              refine remainingComponents_le_of_hubCover fun u hu ↦ ?_
              rcases hcov_all u with rfl | hc1 | hc32 | hc33 | hc4 | hc24 | hrest
              · exact absurd h0 hu
              · exact ⟨1, by simp [R], h1, karate_reach_adj_or_eq hu h1 hc1⟩
              · exact ⟨32, by simp [R], h32, karate_reach_adj_or_eq hu h32 hc32⟩
              · exact ⟨32, by simp [R], h32,
                  (SimpleGraph.Adj.reachable
                    (show (remainingGraph karateGraph V₀).Adj ⟨u, hu⟩ ⟨33, h33⟩ from hc33)).trans
                  (SimpleGraph.Adj.reachable
                    (show (remainingGraph karateGraph V₀).Adj ⟨33, h33⟩ ⟨32, h32⟩ from hadj33_32))⟩
              · by_cases h4 : (4 : Fin 34) ∉ V₀
                · have hr4 : r4 = 4 := ite_eq_left_iff.mpr fun h ↦ (h h4).elim
                  have hr : (remainingGraph karateGraph V₀).Reachable ⟨u, hu⟩ ⟨4, h4⟩ :=
                    karate_reach_adj_or_eq hu h4
                      (hc4.imp id fun h10 ↦ by rw [h10]; exact hadj10_4)
                  refine ⟨r4, by simp [R], hr4 ▸ h4, ?_⟩
                  simpa only [hr4] using hr
                · push Not at h4
                  rcases hc4 with rfl | rfl
                  · exact absurd h4 hu
                  · have hr4 : r4 = 10 := ite_eq_right_iff.mpr fun h ↦ (h h4).elim
                    refine ⟨r4, by simp [R], hr4 ▸ hu, ?_⟩
                    simpa only [hr4] using (SimpleGraph.Reachable.refl (⟨10, hu⟩ :
                      ↑((V₀ : Set (Fin 34))ᶜ)))
              · by_cases h24 : (24 : Fin 34) ∉ V₀
                · have hr24 : r24 = 24 := ite_eq_left_iff.mpr fun h ↦ (h h24).elim
                  have hr : (remainingGraph karateGraph V₀).Reachable ⟨u, hu⟩ ⟨24, h24⟩ :=
                    karate_reach_adj_or_eq hu h24
                      (hc24.imp id fun h25 ↦ by rw [h25]; exact hadj25_24)
                  refine ⟨r24, by simp [R], hr24 ▸ h24, ?_⟩
                  simpa only [hr24] using hr
                · push Not at h24
                  rcases hc24 with rfl | rfl
                  · exact absurd h24 hu
                  · have hr24 : r24 = 25 := ite_eq_right_iff.mpr fun h ↦ (h h24).elim
                    refine ⟨r24, by simp [R], hr24 ▸ hu, ?_⟩
                    simpa only [hr24] using (SimpleGraph.Reachable.refl (⟨25, hu⟩ :
                      ↑((V₀ : Set (Fin 34))ᶜ)))
              · refine ⟨u, ?_, hu, .refl _⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hrest
                rcases hrest with rfl | rfl | rfl | rfl | rfl <;> simp [R]
            omega
    · by_cases h32 : (32 : Fin 34) ∈ V₀
      · by_cases h33 : (33 : Fin 34) ∈ V₀
        · obtain ⟨x, rfl⟩ := exists_triple_of_pair_subset (by decide) h32 h33 hcard
          by_cases hx0 : x = 0
          · have heq : ({32, 33, x} : Finset (Fin 34)) = {0, 32, 33} := by
              subst hx0; decide
            rw [heq]; exact karateGraph_remainingComponents_0_32_33_lt
          · have h0n : (0 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
              simp [Ne.symm hx0]
            let R : Finset (Fin 34) := {0, 9, 14, 15, 18, 20, 22, 26, 29}
            have hRcard : R.card = 9 := by decide
            have hcov : ∀ u : Fin 34, u ∈ ({32, 33} : Finset (Fin 34)) ∨
                u ∈ ({9, 14, 15, 18, 20, 22, 26, 29} : Finset (Fin 34)) ∨
                (u = 0 ∨ karateGraph.Adj u 0) ∨
                u = 16 ∨ u = 2 ∨ u = 30 ∨ u = 28 ∨ u = 24 ∨ u = 25 ∨ u = 27 ∨ u = 23 := by decide
            have hadj_a : karateGraph.Adj 16 5 ∧ karateGraph.Adj 5 0 ∧ karateGraph.Adj 16 6 ∧
                karateGraph.Adj 6 0 ∧ karateGraph.Adj 2 1 ∧ karateGraph.Adj 1 0 ∧
                karateGraph.Adj 2 3 ∧ karateGraph.Adj 3 0 ∧ karateGraph.Adj 30 1 ∧
                karateGraph.Adj 30 8 ∧ karateGraph.Adj 8 0 := by decide
            have hadj_b : karateGraph.Adj 28 31 ∧ karateGraph.Adj 31 0 ∧ karateGraph.Adj 28 2 ∧
                karateGraph.Adj 24 31 ∧ karateGraph.Adj 24 27 ∧ karateGraph.Adj 27 2 ∧
                karateGraph.Adj 25 31 ∧ karateGraph.Adj 25 24 ∧ karateGraph.Adj 23 25 ∧
                karateGraph.Adj 23 27 := by decide
            have hleR : remainingComponents karateGraph {32, 33, x} ≤ R.card := by
              refine remainingComponents_le_of_hubCover fun u hu ↦ ?_
              have hreach2 : ∀ h2 : (2 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)),
                  (remainingGraph karateGraph {32, 33, x}).Reachable ⟨2, h2⟩ ⟨0, h0n⟩ :=
                fun h2 ↦ karate_reach_triple_two_hop h2 h0n (by decide) (by decide) (by decide)
                  (by decide) (by decide) hadj_a.2.2.2.2.1 hadj_a.2.2.2.2.2.1
                  hadj_a.2.2.2.2.2.2.1 hadj_a.2.2.2.2.2.2.2.1
              rcases hcov u with h323 | hRmem | h0c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h323
                rcases h323 with rfl | rfl <;> exact absurd (by simp) hu
              · refine ⟨u, ?_, hu, .refl _⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hRmem
                rcases hRmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [R]
              · exact ⟨0, by simp [R], h0n, karate_reach_adj_or_eq hu h0n h0c⟩
              · exact ⟨0, by simp [R], h0n, karate_reach_triple_two_hop hu h0n (by decide)
                  (by decide) (by decide) (by decide) (by decide)
                  hadj_a.1 hadj_a.2.1 hadj_a.2.2.1 hadj_a.2.2.2.1⟩
              · exact ⟨0, by simp [R], h0n, hreach2 hu⟩
              · exact ⟨0, by simp [R], h0n, karate_reach_triple_two_hop hu h0n (by decide)
                  (by decide) (by decide) (by decide) (by decide)
                  hadj_a.2.2.2.2.2.2.2.2.1 hadj_a.2.2.2.2.2.1
                  hadj_a.2.2.2.2.2.2.2.2.2.1 hadj_a.2.2.2.2.2.2.2.2.2.2⟩
              · refine ⟨0, by simp [R], h0n, ?_⟩
                by_cases hx31 : x = 31
                · have h2n : (2 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by simp [hx31]
                  exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                    {32, 33, x}).Adj ⟨28, hu⟩ ⟨2, h2n⟩ from hadj_b.2.2.1)).trans (hreach2 h2n)
                · have h31n : (31 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                    simp [Ne.symm hx31]
                  exact karate_reach_two_hop hu h31n h0n hadj_b.1 hadj_b.2.1
              · refine ⟨0, by simp [R], h0n, ?_⟩
                by_cases hx31 : x = 31
                · have h27n : (27 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                    simp [hx31]
                  have h2n : (2 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by simp [hx31]
                  exact (karate_reach_two_hop hu h27n h2n hadj_b.2.2.2.2.1
                    hadj_b.2.2.2.2.2.1).trans (hreach2 h2n)
                · have h31n : (31 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                    simp [Ne.symm hx31]
                  exact karate_reach_two_hop hu h31n h0n hadj_b.2.2.2.1 hadj_b.2.1
              · refine ⟨0, by simp [R], h0n, ?_⟩
                by_cases hx31 : x = 31
                · have h24n : (24 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                    simp [hx31]
                  have h27n : (27 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                    simp [hx31]
                  have h2n : (2 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by simp [hx31]
                  exact (karate_reach_three_hop hu h24n h27n h2n hadj_b.2.2.2.2.2.2.2.1
                    hadj_b.2.2.2.2.1 hadj_b.2.2.2.2.2.1).trans (hreach2 h2n)
                · have h31n : (31 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                    simp [Ne.symm hx31]
                  exact karate_reach_two_hop hu h31n h0n hadj_b.2.2.2.2.2.2.1 hadj_b.2.1
              · refine ⟨0, by simp [R], h0n, ?_⟩
                by_cases hx31 : x = 31
                · have h2n : (2 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by simp [hx31]
                  exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                    {32, 33, x}).Adj ⟨27, hu⟩ ⟨2, h2n⟩ from hadj_b.2.2.2.2.2.1)).trans
                    (hreach2 h2n)
                · by_cases hx24 : x = 24
                  · have h2n : (2 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                      simp [hx24]
                    exact (SimpleGraph.Adj.reachable (show (remainingGraph karateGraph
                      {32, 33, x}).Adj ⟨27, hu⟩ ⟨2, h2n⟩ from hadj_b.2.2.2.2.2.1)).trans
                      (hreach2 h2n)
                  · have h24n : (24 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                      simp [Ne.symm hx24]
                    have h31n : (31 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                      simp [Ne.symm hx31]
                    exact karate_reach_three_hop hu h24n h31n h0n hadj_b.2.2.2.2.1.symm
                      hadj_b.2.2.2.1 hadj_b.2.1
              · refine ⟨0, by simp [R], h0n, ?_⟩
                by_cases hx31 : x = 31
                · have h27n : (27 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                    simp [hx31]
                  have h2n : (2 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by simp [hx31]
                  exact (karate_reach_two_hop hu h27n h2n hadj_b.2.2.2.2.2.2.2.2.2
                    hadj_b.2.2.2.2.2.1).trans (hreach2 h2n)
                · by_cases hx25 : x = 25
                  · have h27n : (27 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                      simp [hx25]
                    have h2n : (2 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                      simp [hx25]
                    exact (karate_reach_two_hop hu h27n h2n hadj_b.2.2.2.2.2.2.2.2.2
                      hadj_b.2.2.2.2.2.1).trans (hreach2 h2n)
                  · have h25n : (25 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                      simp [Ne.symm hx25]
                    have h31n : (31 : Fin 34) ∉ ({32, 33, x} : Finset (Fin 34)) := by
                      simp [Ne.symm hx31]
                    exact karate_reach_three_hop hu h25n h31n h0n hadj_b.2.2.2.2.2.2.2.2.1
                      hadj_b.2.2.2.2.2.2.1 hadj_b.2.1
            omega
        · let R : Finset (Fin 34) := {0, 33, 2, 16, 24, 25}
          have hcov033 : ∀ u : Fin 34, (u = 0 ∨ karateGraph.Adj u 0) ∨
              (u = 33 ∨ karateGraph.Adj u 33) ∨
              u ∈ ({2, 16, 24, 25} : Finset (Fin 34)) := by decide
          have hleR : remainingComponents karateGraph V₀ ≤ R.card := by
            refine remainingComponents_le_of_hubCover fun u hu ↦ ?_
            rcases hcov033 u with hc0 | hc33 | hrest
            · exact ⟨0, by simp [R], h0, karate_reach_adj_or_eq hu h0 hc0⟩
            · exact ⟨33, by simp [R], h33, karate_reach_adj_or_eq hu h33 hc33⟩
            · refine ⟨u, ?_, hu, .refl _⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hrest
              rcases hrest with rfl | rfl | rfl | rfl <;> simp [R]
          have hRcard : R.card = 6 := by decide
          omega
      · let R : Finset (Fin 34) := {0, 32, 9, 16, 24, 25, 26, 27, 28}
        have hcov032 : ∀ u : Fin 34, (u = 0 ∨ karateGraph.Adj u 0) ∨
            (u = 32 ∨ karateGraph.Adj u 32) ∨
            u ∈ ({9, 16, 24, 25, 26, 27, 28} : Finset (Fin 34)) := by decide
        have hleR : remainingComponents karateGraph V₀ ≤ R.card := by
          refine remainingComponents_le_of_hubCover fun u hu ↦ ?_
          rcases hcov032 u with hc0 | hc32 | hrest
          · exact ⟨0, by simp [R], h0, karate_reach_adj_or_eq hu h0 hc0⟩
          · exact ⟨32, by simp [R], h32, karate_reach_adj_or_eq hu h32 hc32⟩
          · refine ⟨u, ?_, hu, .refl _⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hrest
            rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [R]
        have hRcard : R.card = 9 := by decide
        omega
  omega

end KarateClubBenchmarks

end Papers.arxiv_2602_04984
