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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.DAGProg
public import Papers.arxiv_2605_13074.LinearSuperbubbles.KosarajuProg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 2b (Word-RAM): Cross-SCC Specification and Step Primitives

Implements the cross-SCC weak superbubble enumeration (`crossSCCProg`) over `Basis.exact`:

1. Marks trivial vertices (`|SCC(u)| = 1` and no self-loop `u → u`) in `trivB[0 .. n - 1]`.
2. Emits the `(n + 2)`-vertex cross-SCC DAG edge pairs `crossPairs G` (length `≤ m`), builds its
   CSR via `buildCSRFromPairs`, runs Engine 1 (`dagSuperbubblesProg`), and filters weak superbubbles
   `(s, t)` with `s < n ∧ t < n` into `outB`.

## Main definitions

* `Papers.«arxiv-2605.13074».crossPairs`, `Papers.«arxiv-2605.13074».crossGraph`: canonical
  `(G.n + 2)`-vertex cross-SCC DAG `D₀`.
* `Papers.«arxiv-2605.13074».crossWeakSuperbubbles`: exact list of cross-SCC weak superbubbles.
* `Papers.«arxiv-2605.13074».crossSCCProg`: `O(n + m)` Word-RAM program emitting
  `crossWeakSuperbubbles G`.

## Main results

* `Papers.«arxiv-2605.13074».length_le_of_nodup_weakSuperbubbles`: any `Nodup` list of weak
  superbubbles of `G` has length `≤ G.n`.
* `Papers.«arxiv-2605.13074».crossWeakSuperbubbles_spec`: exact `Nodup` and membership spec.
* `Papers.«arxiv-2605.13074».crossSCCProg_spec`,
  `Papers.«arxiv-2605.13074».crossSCCProg_realizes`: `ValidHistory`, `O(n + m)` memory cost,
  exact `PairsAt` output, framing, and `Basis.exact` realization certificate.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pure cross-SCC DAG construction and weak superbubble length bound -/

/-- Any duplicate-free list of weak superbubbles of `G` has length at most `G.n` (by entrance
uniqueness `weakSuperbubble_exit_unique`). -/
theorem length_le_of_nodup_weakSuperbubbles (G : Graph) {l : List (Fin G.n × Fin G.n)}
    (hnd : l.Nodup) (hws : ∀ p ∈ l, IsWeakSuperbubbleSimplified (toDigraph G) p.1 p.2) :
    l.length ≤ G.n := by
  have hnd_fst : (l.map Prod.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro p hp q hq hf
    have heq : p.2 = q.2 :=
      weakSuperbubble_exit_unique (hws p hp) (hf ▸ hws q hq)
    exact Prod.ext hf heq
  have hcard := List.toFinset_card_of_nodup hnd_fst
  have hle : (l.map Prod.fst).toFinset.card ≤ G.n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (l.map Prod.fst).toFinset
  rw [List.length_map] at hcard; omega

theorem compPrefixLen_succ {α : Type*} (comps : List (List α)) {c : ℕ} (hc : c < comps.length) :
    compPrefixLen comps (c + 1) = compPrefixLen comps c + comps[c].length := by
  simp only [compPrefixLen_eq]
  rw [List.take_succ_eq_append_getElem hc, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

/-- Computable Boolean trivial-vertex predicate (singleton Kosaraju SCC and no self-loop). -/
@[expose] def isTrivB (G : Graph) (u : Fin G.n) : Bool :=
  decide (((kosarajuComps G)[indexComponents (kosarajuComps G) u]'
    ((isSCCCondensation_kosarajuComps G).indexComponents_lt u)).length = 1) &&
  decide (u ∉ G.adj u)

theorem isTrivB_eq_true_iff (G : Graph) (u : Fin G.n) :
    isTrivB G u = true ↔ isTrivialVertex G u := by
  rw [isTrivialVertex_iff_comp_length_one (isSCCCondensation_kosarajuComps G) u]
  simp [isTrivB, Edge]

/-- Cross-SCC DAG arc(s) emitted for a single arc `(u, v)` of `G` (0 or 1 pair). -/
@[expose] def crossArcPair (G : Graph) (u v : Fin G.n) : List (Fin (G.n + 2) × Fin (G.n + 2)) :=
  match isTrivB G u, isTrivB G v with
  | true, true => [(⟨u.val, by omega⟩, ⟨v.val, by omega⟩)]
  | true, false => [(⟨u.val, by omega⟩, ⟨G.n + 1, by omega⟩)]
  | false, true => [(⟨G.n, by omega⟩, ⟨v.val, by omega⟩)]
  | false, false => []

/-- Cross-SCC DAG pairs emitted from vertex `u`'s adjacency list. -/
@[expose] def crossRowPairs (G : Graph) (u : Fin G.n) : List (Fin (G.n + 2) × Fin (G.n + 2)) :=
  (G.adj u).flatMap (crossArcPair G u)

/-- Full cross-SCC DAG edge-pair list of `G`. -/
@[expose] def crossPairs (G : Graph) : List (Fin (G.n + 2) × Fin (G.n + 2)) :=
  (List.finRange G.n).flatMap (crossRowPairs G)

private theorem length_crossArcPair_le (G : Graph) (u v : Fin G.n) :
    (crossArcPair G u v).length ≤ 1 := by
  unfold crossArcPair; cases isTrivB G u <;> cases isTrivB G v <;> simp

private theorem length_crossRowPairs_le (G : Graph) (u : Fin G.n) :
    (crossRowPairs G u).length ≤ (G.adj u).length := by
  unfold crossRowPairs
  induction (G.adj u) with
  | nil => simp
  | cons v vs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := length_crossArcPair_le G u v; omega

theorem length_crossPairs_le (G : Graph) : (crossPairs G).length ≤ G.m := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  rw [hm_eq]
  have htake : ∀ k ≤ G.n,
      (((List.finRange G.n).take k).flatMap (crossRowPairs G)).length ≤ csrOffset G.adj k := by
    intro k
    induction k with
    | zero => intro _; simp [csrOffset]
    | succ k ih =>
      intro hk
      have hlt : k < (List.finRange G.n).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
        List.flatMap_singleton, List.getElem_finRange]
      have h1 := ih (by omega)
      let kF : Fin G.n := ⟨k, by omega⟩
      have h2 := length_crossRowPairs_le G kF
      have h3 : csrOffset G.adj (k + 1) = csrOffset G.adj k + (G.adj kF).length := by
        simp [csrOffset, List.take_succ_eq_append_getElem hlt, List.getElem_finRange, kF]
      change (((List.finRange G.n).take k).flatMap (crossRowPairs G)).length +
          (crossRowPairs G kF).length ≤ csrOffset G.adj (k + 1)
      omega
  have hfull := htake G.n le_rfl
  rwa [List.take_of_length_le (by simp)] at hfull

/-- Concrete `(G.n + 2)`-vertex cross-SCC DAG constructed by `crossSCCProg`. -/
@[expose] def crossGraph (G : Graph) : Graph :=
  ⟨G.n + 2, adjFromPairs (G.n + 2) (crossPairs G)⟩

theorem crossGraph_n (G : Graph) : (crossGraph G).n = G.n + 2 := rfl

theorem isCrossSCCGraph_crossGraph (G : Graph) : IsCrossSCCGraph G (crossGraph G) := by
  refine ⟨rfl, fun u v => ?_⟩
  refine (mem_adjFromPairs_iff (edges := crossPairs G) u v).trans ?_
  simp only [crossPairs, crossRowPairs, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, b, hab, hmem⟩
    refine ⟨a, b, hab, ?_⟩
    unfold crossArcPair at hmem
    cases hta : isTrivB G a <;> cases htb : isTrivB G b
    · rw [hta, htb] at hmem; simp at hmem
    · rw [hta, htb] at hmem
      simp only [List.mem_singleton] at hmem
      exact Or.inr (Or.inr ⟨by rw [← isTrivB_eq_true_iff, hta]; decide,
        (isTrivB_eq_true_iff G b).mp htb,
        congrArg (fun p => p.1.val) hmem, congrArg (fun p => p.2.val) hmem⟩)
    · rw [hta, htb] at hmem
      simp only [List.mem_singleton] at hmem
      exact Or.inr (Or.inl ⟨(isTrivB_eq_true_iff G a).mp hta,
        by rw [← isTrivB_eq_true_iff, htb]; decide,
        congrArg (fun p => p.1.val) hmem, congrArg (fun p => p.2.val) hmem⟩)
    · rw [hta, htb] at hmem
      simp only [List.mem_singleton] at hmem
      exact Or.inl ⟨(isTrivB_eq_true_iff G a).mp hta, (isTrivB_eq_true_iff G b).mp htb,
        congrArg (fun p => p.1.val) hmem, congrArg (fun p => p.2.val) hmem⟩
  · rintro ⟨a, b, hab, hcases⟩
    refine ⟨a, b, hab, ?_⟩
    unfold crossArcPair
    rcases hcases with ⟨ha, hb, hu, hv⟩ | ⟨ha, hb, hu, hv⟩ | ⟨ha, hb, hu, hv⟩
    · have hta : isTrivB G a = true := (isTrivB_eq_true_iff G a).mpr ha
      have htb : isTrivB G b = true := (isTrivB_eq_true_iff G b).mpr hb
      rw [hta, htb]; simp only [List.mem_singleton]
      exact Prod.ext (Fin.ext hu) (Fin.ext hv)
    · have hta : isTrivB G a = true := (isTrivB_eq_true_iff G a).mpr ha
      have htb : isTrivB G b = false := Bool.eq_false_iff.mpr fun h =>
        hb ((isTrivB_eq_true_iff G b).mp h)
      rw [hta, htb]; simp only [List.mem_singleton]
      exact Prod.ext (Fin.ext hu) (Fin.ext hv)
    · have hta : isTrivB G a = false := Bool.eq_false_iff.mpr fun h =>
        ha ((isTrivB_eq_true_iff G a).mp h)
      have htb : isTrivB G b = true := (isTrivB_eq_true_iff G b).mpr hb
      rw [hta, htb]; simp only [List.mem_singleton]
      exact Prod.ext (Fin.ext hu) (Fin.ext hv)

/-- Filtered cross-SCC weak superbubbles obtained from Engine 1 on `crossGraph G`. -/
@[expose] def crossWeakSuperbubbles (G : Graph) : List (Fin G.n × Fin G.n) :=
  (dagSuperbubbles (crossGraph G)).filterMap fun p =>
    if h : p.1.val < G.n ∧ p.2.val < G.n then some (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩) else none

theorem crossWeakSuperbubbles_spec (G : Graph) :
    (crossWeakSuperbubbles G).Nodup ∧
    (crossWeakSuperbubbles G).length ≤ G.n ∧
    ∀ s t : Fin G.n,
      (s, t) ∈ crossWeakSuperbubbles G ↔
        IsWeakSuperbubbleSimplified (toDigraph G) s t ∧ ¬StronglyConnected G.adj s t := by
  have hD := isCrossSCCGraph_crossGraph G
  have hacyc := isDigraphAcyclic_of_isCrossSCCGraph hD
  have hdag := dagSuperbubbles_spec (G := crossGraph G) hacyc
  have hmem : ∀ s t : Fin G.n, (s, t) ∈ crossWeakSuperbubbles G ↔
      IsWeakSuperbubbleSimplified (toDigraph G) s t ∧ ¬StronglyConnected G.adj s t := by
    intro s t
    rw [crossWeakSuperbubbles, List.mem_filterMap]
    rw [← isWeakSuperbubble_crossSCC_iff hD s t, ← hdag.2 (embedCross hD s) (embedCross hD t)]
    constructor
    · rintro ⟨⟨u, v⟩, huv, hsome⟩
      split_ifs at hsome with hlt
      have hpair := Option.some.inj hsome
      rcases Prod.mk.inj hpair with ⟨hs, ht⟩
      have hu : u = embedCross hD s := Fin.ext (by simpa [embedCross_val] using congrArg Fin.val hs)
      have hv : v = embedCross hD t := Fin.ext (by simpa [embedCross_val] using congrArg Fin.val ht)
      rwa [← hu, ← hv]
    · intro h
      refine ⟨(embedCross hD s, embedCross hD t), h, ?_⟩
      simp [embedCross_val, s.isLt, t.isLt]
  have hnd : (crossWeakSuperbubbles G).Nodup := by
    refine List.Nodup.filterMap (fun a b c ha hb => ?_) hdag.1
    split_ifs at ha with ha'
    · split_ifs at hb with hb'
      · have heq := (Option.some.inj ha).trans (Option.some.inj hb).symm
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1))
          (Fin.ext (by simpa using congrArg Fin.val h2))
      · simp at hb
    · simp at ha
  exact ⟨hnd, length_le_of_nodup_weakSuperbubbles G hnd fun p hp => ((hmem p.1 p.2).mp hp).1, hmem⟩

/-! ### Word-RAM steps for `crossSCCProg` -/

/-- Single step marking singleton SCCs in the trivial-component flag array. -/
def initTrivStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((compOfB, compOffB), trivB), u) => do
    let c ← Memory.read (compOfB + u)
    let c0 ← Memory.read (compOffB + c)
    let c1 ← Memory.read (compOffB + c + 1)
    if c0 + 1 = c1 then
      Memory.write (trivB + u) 1
    else
      Memory.write (trivB + u) 0
    pure (u + 1)

/-- Realization precondition for `initTrivStep`. -/
@[expose] def initTrivSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let (((compOfB, compOffB), trivB), u) := d
  let c := s.mem (compOfB + u)
  Fits w 1 ∧ Fits w (compOfB + u) ∧ Fits w (compOffB + c + 1) ∧
  Fits w (s.mem (compOffB + c) + 1) ∧ Fits w (trivB + u) ∧ Fits w (u + 1)

theorem initTrivStep_realizes :
    Realizes .exact initTrivStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) initTrivSafe (fun _ _ => 0) := by
  unfold initTrivStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨coB, cfB⟩, tB⟩, u⟩
    dsimp only [initTrivSafe] at h ⊢
    obtain ⟨hf1, hf2, hf3, hf4, hf5, hf6⟩ := h
    first | exact hf2 | exact hf3.of_le (by omega) | exact hf4 | exact hf5 | exact hf6)

private def clearLoopArcStep : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((edgeB, trivB), u), (j, jEnd)) => do
    let v ← Memory.read (edgeB + j)
    if v = u then
      Memory.write (trivB + u) 0
      pure (j + 1, jEnd)
    else
      pure (j + 1, jEnd)

private def clearLoopArcSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (_s : Memory.State) : Prop :=
  let (((edgeB, trivB), u), (j, _jEnd)) := d
  Fits w (edgeB + j) ∧ Fits w (trivB + u) ∧ Fits w (j + 1)

private theorem clearLoopArcStep_realizes :
    Realizes .exact clearLoopArcStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) clearLoopArcSafe (fun _ _ => 0) := by
  unfold clearLoopArcStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨eB, tB⟩, u⟩, ⟨j, jEnd⟩⟩
    dsimp only [clearLoopArcSafe] at h ⊢
    first | exact h.1 | exact h.2.1 | exact h.2.2)

private theorem memoryCost_clearLoopArcStep_le (x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (clearLoopArcStep x) s ∧ memoryCost (clearLoopArcStep x) s ≤ 2 := by
  rcases x with ⟨⟨⟨eB, tB⟩, u⟩, ⟨j, jEnd⟩⟩
  unfold clearLoopArcStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-- Single step clearing trivial-component flags for vertices with self-loops. -/
def clearLoopRowStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((offB, edgeB), trivB), u) => do
    let j0 ← Memory.read (offB + u)
    let j1 ← Memory.read (offB + u + 1)
    let _ ← boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) clearLoopArcStep
      ((edgeB, trivB), u) (j1 - j0) (j0, j1)
    pure (u + 1)

/-- Realization precondition for `clearLoopRowStep`. -/
@[expose] def clearLoopRowSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let (((offB, edgeB), trivB), u) := d
  let j0 := s.mem (offB + u)
  let j1 := s.mem (offB + u + 1)
  j0 ≤ j1 ∧ Fits w (offB + u + 1) ∧ Fits w (edgeB + j1) ∧ Fits w (trivB + u)

theorem clearLoopRowStep_realizes :
    Realizes .exact clearLoopRowStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) clearLoopRowSafe (fun _ _ => 0) := by
  unfold clearLoopRowStep
  have hpos : ∀ x s, 1 ≤ memoryCost (clearLoopArcStep x) s := fun x s =>
    (memoryCost_clearLoopArcStep_le x s).1
  realize [clearLoopArcStep_realizes, hpos]
  all_goals (
    rcases d with ⟨⟨⟨oB, eB⟩, tB⟩, u⟩
    dsimp only [clearLoopRowSafe] at h ⊢
    obtain ⟨hj01, hfo, hfe, hft⟩ := h
    first
    | exact hfo.of_le (by omega)
    | ( intro _
        have hgo : ∀ (rem j : ℕ) (t : Memory.State),
            j + rem = s.mem (oB + u + 1) →
            whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) clearLoopArcStep clearLoopArcSafe w
              ((eB, tB), u) rem (j, s.mem (oB + u + 1)) t := by
          intro rem
          induction rem with
          | zero => intro j t hsum; unfold whileSafe; dsimp only; omega
          | succ rem ih =>
            intro j t hsum
            unfold whileSafe
            have hlt : j < s.mem (oB + u + 1) := by omega
            rw [ite_eq_left hlt]
            refine ⟨⟨hfe.of_le (by omega), hft, hfe.of_le (by omega)⟩, ?_⟩
            have hres : (Memory.spec 0).clientResult t
                (clearLoopArcStep (((eB, tB), u), (j, s.mem (oB + u + 1)))) =
                (j + 1, s.mem (oB + u + 1)) := by
              unfold clearLoopArcStep
              rw [clientResult_bind_read]
              split_ifs
              · rw [clientResult_bind_write, clientResult_pure]
              · rw [clientResult_pure]
            rw [hres]; exact ih (j + 1) _ (by omega)
        exact whileSafe_mono (s₁ := clearLoopArcSafe)
          (s₂ := fun w x s => clearLoopArcSafe w (((eB, tB), u), x.2.1, x.2.2) s)
          (fun _ _ hs => hs)
          (hgo (s.mem (oB + u + 1) - s.mem (oB + u)) (s.mem (oB + u)) s (by omega))))

/-- Single arc step emitting cross-SCC condensation edge pairs. -/
def emitCrossArcStep :
    (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) → Memory.Prog (ℕ × ℕ × ℕ)
  | ((((edgeB, trivB), pairB), (u, tu, n)), (j, jEnd, pCnt)) => do
    let v ← Memory.read (edgeB + j)
    let tv ← Memory.read (trivB + v)
    if tu = 1 then
      if tv = 1 then
        Memory.write (pairB + pCnt + pCnt) u
        Memory.write (pairB + pCnt + pCnt + 1) v
        pure (j + 1, jEnd, pCnt + 1)
      else
        Memory.write (pairB + pCnt + pCnt) u
        Memory.write (pairB + pCnt + pCnt + 1) (n + 1)
        pure (j + 1, jEnd, pCnt + 1)
    else
      if tv = 1 then
        Memory.write (pairB + pCnt + pCnt) n
        Memory.write (pairB + pCnt + pCnt + 1) v
        pure (j + 1, jEnd, pCnt + 1)
      else
        pure (j + 1, jEnd, pCnt)

/-- Realization precondition for `emitCrossArcStep`. -/
@[expose] def emitCrossArcSafe (w : ℕ)
    (d : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((((edgeB, trivB), pairB), (_u, _tu, n)), (j, _jEnd, pCnt)) := d
  Fits w (edgeB + j) ∧ Fits w (trivB + s.mem (edgeB + j)) ∧
  Fits w (pairB + 2 * pCnt + 1) ∧ Fits w (n + 1) ∧ Fits w (j + 1) ∧ Fits w (pCnt + 1)

theorem emitCrossArcStep_realizes :
    Realizes .exact emitCrossArcStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ)) emitCrossArcSafe (fun _ _ => 0) := by
  unfold emitCrossArcStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨eB, tB⟩, pB⟩, ⟨u, tu, n⟩⟩, ⟨j, jEnd, pCnt⟩⟩
    dsimp only [emitCrossArcSafe] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    first
    | exact h1
    | exact h2
    | exact h3.of_le (by omega)
    | exact h4
    | exact h5)

theorem memoryCost_emitCrossArcStep_le
    (x : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (emitCrossArcStep x) s ∧ memoryCost (emitCrossArcStep x) s ≤ 4 := by
  rcases x with ⟨⟨⟨⟨eB, tB⟩, pB⟩, ⟨u, tu, n⟩⟩, ⟨j, jEnd, pCnt⟩⟩
  unfold emitCrossArcStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind', memoryCost_write,
      memoryCost_pure]; omega
  · rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind', memoryCost_write,
      memoryCost_pure]; omega
  · rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind', memoryCost_write,
      memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-- Single vertex-row step emitting outgoing cross-SCC condensation edge pairs. -/
def emitCrossRowStep : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((offB, edgeB), (trivB, pairB)), n), (u, pCnt)) => do
    let tu ← Memory.read (trivB + u)
    let j0 ← Memory.read (offB + u)
    let j1 ← Memory.read (offB + u + 1)
    let (_, _, pCnt') ← boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitCrossArcStep
      (((edgeB, trivB), pairB), (u, tu, n)) (j1 - j0) (j0, j1, pCnt)
    pure (u + 1, pCnt')

/-- Realization precondition for `emitCrossRowStep`. -/
@[expose] def emitCrossRowSafe (w : ℕ) (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let ((((offB, edgeB), (trivB, pairB)), n), (u, pCnt)) := d
  let j0 := s.mem (offB + u)
  let j1 := s.mem (offB + u + 1)
  u < n ∧ j0 ≤ j1 ∧ Fits w (trivB + n) ∧ Fits w (offB + u + 1) ∧ Fits w (edgeB + j1) ∧
  Fits w (pairB + 2 * (pCnt + (j1 - j0)) + 1) ∧ Fits w (n + 1) ∧
  (∀ j, j0 ≤ j → j < j1 → s.mem (edgeB + j) < n) ∧
  (edgeB + j1 ≤ pairB ∧ trivB + n ≤ pairB)

theorem emitCrossRowStep_realizes :
    Realizes .exact emitCrossRowStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) emitCrossRowSafe (fun _ _ => 0) := by
  unfold emitCrossRowStep
  have hpos : ∀ x s, 1 ≤ memoryCost (emitCrossArcStep x) s := fun x s =>
    (memoryCost_emitCrossArcStep_le x s).1
  realize [emitCrossArcStep_realizes, hpos]
  all_goals (
    rcases d with ⟨⟨⟨⟨oB, eB⟩, ⟨tB, pB⟩⟩, n⟩, ⟨u, pCnt⟩⟩
    dsimp only [emitCrossRowSafe] at h ⊢
    obtain ⟨hun, hj01, hft, hfo, hfe, hfp, hfn, hedge_lt, he_disj, ht_disj⟩ := h
    first
    | exact hft.of_le (by omega)
    | exact hfo.of_le (by omega)
    | ( intro _
        have hgo : ∀ (rem j pc : ℕ) (t : Memory.State),
            j + rem = s.mem (oB + u + 1) → pc + rem ≤ pCnt + (s.mem (oB + u + 1) - s.mem (oB + u)) →
            (∀ k, j ≤ k → k < s.mem (oB + u + 1) → t.mem (eB + k) < n) →
            whileSafe (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitCrossArcStep emitCrossArcSafe w
              (((eB, tB), pB), (u, s.mem (tB + u), n)) rem (j, s.mem (oB + u + 1), pc) t := by
          intro rem
          induction rem with
          | zero => intro j pc t hsum _ _; unfold whileSafe; dsimp only; omega
          | succ rem ih =>
            intro j pc t hsum hpc hlt_e
            unfold whileSafe
            have hlt : j < s.mem (oB + u + 1) := by omega
            rw [ite_eq_left hlt]
            have hve : t.mem (eB + j) < n := hlt_e j le_rfl hlt
            refine ⟨⟨hfe.of_le (by omega), hft.of_le (by omega), hfp.of_le (by omega), hfn,
              hfe.of_le (by omega), hfp.of_le (by omega)⟩, ?_⟩
            unfold emitCrossArcStep
            rw [clientResult_bind_read, clientState_bind_read,
              clientResult_bind_read, clientState_bind_read]
            split_ifs
            · rw [clientResult_bind_write, clientState_bind_write,
                clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              exact ih (j + 1) (pc + 1) _ (by omega) (by omega) (fun k hk1 hk2 => by
                dsimp only
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hlt_e k (by omega) hk2)
            · rw [clientResult_bind_write, clientState_bind_write,
                clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              exact ih (j + 1) (pc + 1) _ (by omega) (by omega) (fun k hk1 hk2 => by
                dsimp only
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hlt_e k (by omega) hk2)
            · rw [clientResult_bind_write, clientState_bind_write,
                clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              exact ih (j + 1) (pc + 1) _ (by omega) (by omega) (fun k hk1 hk2 => by
                dsimp only
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hlt_e k (by omega) hk2)
            · rw [clientResult_pure, clientState_pure]
              exact ih (j + 1) pc t (by omega) (by omega) (fun k hk1 hk2 => hlt_e k (by omega) hk2)
        exact whileSafe_mono (s₁ := emitCrossArcSafe)
          (s₂ := fun w x s => emitCrossArcSafe w
            ((((eB, tB), pB), (u, s.mem (tB + u), n)), x.2.1, x.2.2.1, x.2.2.2) s)
          (fun _ _ hs => hs)
          (hgo (s.mem (oB + u + 1) - s.mem (oB + u)) (s.mem (oB + u)) pCnt s
            (by omega) (by omega) hedge_lt)))

theorem initTriv_spec (G : Graph) {w compOfB compOffB trivB : ℕ}
    (h1 : compOfB + G.n ≤ trivB) (h2 : compOffB + G.n + 1 ≤ trivB)
    (hfit : Fits w (trivB + G.n + 1)) {s : Memory.State} (hfr : trivB + G.n ≤ s.frontier)
    (hco : ∀ v : Fin G.n, s.mem (compOfB + v.val) = indexComponents (kosarajuComps G) v)
    (hcoff : ∀ c, c ≤ (kosarajuComps G).length →
      s.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c) :
    let prog := iterate initTrivStep ((compOfB, compOffB), trivB) G.n 0
    let t := (Memory.spec 0).clientState s prog
    iterationSafe initTrivStep initTrivSafe w ((compOfB, compOffB), trivB) G.n 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 4 * G.n ∧
    t.frontier = s.frontier ∧
    (∀ u : Fin G.n, t.mem (trivB + u.val) =
      (decide (((kosarajuComps G)[indexComponents (kosarajuComps G) u]'
        ((isSCCCondensation_kosarajuComps G).indexComponents_lt u)).length = 1)).toNat) ∧
    (∀ a, a < trivB ∨ trivB + G.n ≤ a → t.mem a = s.mem a) := by
  have hcond := isSCCCondensation_kosarajuComps G
  have hlen_c : (kosarajuComps G).length ≤ G.n := by
    simpa [Fintype.card_fin] using hcond.length_le_card
  have hflat_len : (kosarajuComps G).flatten.length = G.n := by
    simpa [Fintype.card_fin] using hcond.length_flatten_eq_card
  have hpref_le : ∀ c ≤ (kosarajuComps G).length, compPrefixLen (kosarajuComps G) c ≤ G.n := by
    intro c hc
    have hsub := List.take_sublist c (kosarajuComps G)
    have hle : ((kosarajuComps G).take c).flatten.length ≤ (kosarajuComps G).flatten.length :=
      (List.Sublist.flatten hsub).length_le
    simp only [compPrefixLen_eq, ← List.length_flatten]; omega
  have hgo : ∀ (rem u : ℕ) (t : Memory.State),
      u + rem = G.n → t.frontier = s.frontier →
      (∀ v : Fin G.n, v.val < u → t.mem (trivB + v.val) =
        (decide (((kosarajuComps G)[indexComponents (kosarajuComps G) v]'
          (hcond.indexComponents_lt v)).length = 1)).toNat) →
      (∀ a, a < trivB ∨ trivB + G.n ≤ a → t.mem a = s.mem a) →
      let prog := iterate initTrivStep ((compOfB, compOffB), trivB) rem u
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe initTrivStep initTrivSafe w ((compOfB, compOffB), trivB) rem u t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 4 * rem ∧
      tEnd.frontier = s.frontier ∧
      (∀ v : Fin G.n, tEnd.mem (trivB + v.val) =
        (decide (((kosarajuComps G)[indexComponents (kosarajuComps G) v]'
          (hcond.indexComponents_lt v)).length = 1)).toNat) ∧
      (∀ a, a < trivB ∨ trivB + G.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro u t hsum hfr_t hdone hout
      have hun : u = G.n := by omega
      subst hun
      exact ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure, hfr_t],
        fun v => by unfold iterate; rw [clientState_pure]; exact hdone v v.isLt,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro u t hsum hfr_t hdone hout
      have hu_lt : u < G.n := by omega
      let uF : Fin G.n := ⟨u, hu_lt⟩
      set c := indexComponents (kosarajuComps G) uF
      have hc_lt : c < (kosarajuComps G).length := hcond.indexComponents_lt uF
      have hcu : t.mem (compOfB + u) = c := (hout _ (Or.inl (by omega))).trans (hco uF)
      have hc0 : t.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c :=
        (hout _ (Or.inl (by omega))).trans (hcoff c (le_of_lt hc_lt))
      have hc1 : t.mem (compOffB + c + 1) = compPrefixLen (kosarajuComps G) (c + 1) := by
        simpa [Nat.add_assoc] using (hout (compOffB + (c + 1)) (Or.inl (by omega))).trans
          (hcoff (c + 1) (Nat.succ_le_of_lt hc_lt))
      have hsucc := compPrefixLen_succ (kosarajuComps G) hc_lt
      have hiff : compPrefixLen (kosarajuComps G) c + 1 =
          compPrefixLen (kosarajuComps G) (c + 1) ↔ ((kosarajuComps G)[c]'hc_lt).length = 1 := by
        omega
      set bVal := (decide (((kosarajuComps G)[c]'hc_lt).length = 1)).toNat
      set t1 : Memory.State := ⟨Function.update t.mem (trivB + u) bVal, t.frontier⟩
      have hstep_res : (Memory.spec 0).clientResult t
          (initTrivStep (((compOfB, compOffB), trivB), u)) = u + 1 := by
        unfold initTrivStep
        rw [clientResult_bind_read, hcu, clientResult_bind_read, hc0,
          clientResult_bind_read, hc1]
        split_ifs <;> rw [clientResult_bind_write, clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState t
          (initTrivStep (((compOfB, compOffB), trivB), u)) = t1 := by
        unfold initTrivStep
        rw [clientState_bind_read, hcu, clientState_bind_read, hc0,
          clientState_bind_read, hc1]
        split_ifs with heq
        · rw [clientState_bind_write, clientState_pure]
          have h1 : ((kosarajuComps G)[c]'hc_lt).length = 1 := hiff.mp heq
          simp [t1, bVal, h1]
        · rw [clientState_bind_write, clientState_pure]
          have h1 : ((kosarajuComps G)[c]'hc_lt).length ≠ 1 := fun h => heq (hiff.mpr h)
          simp [t1, bVal, h1]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (initTrivStep (((compOfB, compOffB), trivB), u))) := by
        unfold initTrivStep
        refine validHistory_read_bind (by omega) ?_
        rw [hcu]
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        rw [hc0, hc1]
        split_ifs
        · exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
            (validHistory_pure _ _ _)
        · exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure _ _ _)
      have hstep_mc : memoryCost (initTrivStep (((compOfB, compOffB), trivB), u)) t = 4 := by
        unfold initTrivStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
        split_ifs <;> rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
      have hstep_safe : initTrivSafe w (((compOfB, compOffB), trivB), u) t := by
        dsimp only [initTrivSafe]; rw [hcu, hc0]
        have hple := hpref_le c (le_of_lt hc_lt)
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
      have hih := ih (u + 1) t1 (by omega) hfr_t (fun v hv => by
        dsimp only [t1]
        by_cases hvu : v.val = u
        · have hveq : v = uF := Fin.ext hvu; subst hveq
          rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hdone v (by omega))
        (fun a ha => by
          dsimp only [t1]; rw [Function.update_of_ne (by omega)]; exact hout a ha)
      refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
        validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hstep_mc, hstep_res, hstep_st]
           have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2⟩
  exact hgo G.n 0 s (Nat.zero_add _) rfl (fun _ h => by omega) (fun _ _ => rfl)

theorem clearLoop_spec (G : Graph) {w offB edgeB trivB : ℕ}
    (hdo : offB + G.n + 1 ≤ trivB) (hde : edgeB + G.m ≤ trivB)
    (hfit : Fits w (trivB + G.n + 1)) {s : Memory.State} (hfr : trivB + G.n ≤ s.frontier)
    (hcsr : CSRAt G.adj offB edgeB s.mem)
    (htriv0 : ∀ u : Fin G.n, s.mem (trivB + u.val) =
      (decide (((kosarajuComps G)[indexComponents (kosarajuComps G) u]'
        ((isSCCCondensation_kosarajuComps G).indexComponents_lt u)).length = 1)).toNat) :
    let prog := iterate clearLoopRowStep ((offB, edgeB), trivB) G.n 0
    let t := (Memory.spec 0).clientState s prog
    iterationSafe clearLoopRowStep clearLoopRowSafe w ((offB, edgeB), trivB) G.n 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * G.n + 2 * G.m ∧
    t.frontier = s.frontier ∧
    (∀ u : Fin G.n, t.mem (trivB + u.val) = (isTrivB G u).toNat) ∧
    (∀ a, a < trivB ∨ trivB + G.n ≤ a → t.mem a = s.mem a) := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  have hrow : ∀ (u : Fin G.n) (t : Memory.State), t.frontier = s.frontier →
      CSRAt G.adj offB edgeB t.mem →
      t.mem (trivB + u.val) =
        (decide (((kosarajuComps G)[indexComponents (kosarajuComps G) u]'
          ((isSCCCondensation_kosarajuComps G).indexComponents_lt u)).length = 1)).toNat →
      let j0 := csrOffset G.adj u.val
      let j1 := csrOffset G.adj (u.val + 1)
      let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) clearLoopArcStep
        ((edgeB, trivB), u.val) (j1 - j0) (j0, j1)
      let t1 := (Memory.spec 0).clientState t prog
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 2 * (G.adj u).length ∧
      t1.frontier = s.frontier ∧
      t1.mem (trivB + u.val) = (isTrivB G u).toNat ∧
      (∀ a, a ≠ trivB + u.val → t1.mem a = t.mem a) := by
    intro u t hfr_t hcsr_t htu0
    have hoff : csrOffset G.adj (u.val + 1) = csrOffset G.adj u.val + (G.adj u).length := by
      have hlt : u.val < (List.finRange G.n).length := by simp [u.isLt]
      simp [csrOffset, List.take_succ_eq_append_getElem hlt, List.getElem_finRange]
    have hj1_le : csrOffset G.adj (u.val + 1) ≤ G.m :=
      hm_eq ▸ csrOffset_mono G.adj (by have := u.isLt; omega : u.val + 1 ≤ G.n)
    have hgo_a : ∀ (rem idx : ℕ) (t' : Memory.State),
        (hsum : idx + rem = (G.adj u).length) → t'.frontier = s.frontier →
        CSRAt G.adj offB edgeB t'.mem →
        t'.mem (trivB + u.val) =
          (decide (((kosarajuComps G)[indexComponents (kosarajuComps G) u]'
            ((isSCCCondensation_kosarajuComps G).indexComponents_lt u)).length = 1) &&
           decide (u ∉ (G.adj u).take idx)).toNat →
        (∀ a, a ≠ trivB + u.val → t'.mem a = t.mem a) →
        let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) clearLoopArcStep
          ((edgeB, trivB), u.val) rem (csrOffset G.adj u.val + idx, csrOffset G.adj (u.val + 1))
        let tEnd := (Memory.spec 0).clientState t' prog
        (Memory.spec w).ValidHistory t' ((Memory.spec w).clientHistory t' prog) ∧
        memoryCost prog t' ≤ 2 * rem ∧
        tEnd.frontier = s.frontier ∧
        tEnd.mem (trivB + u.val) = (isTrivB G u).toNat ∧
        (∀ a, a ≠ trivB + u.val → tEnd.mem a = t.mem a) := by
      intro rem
      induction rem with
      | zero =>
        intro idx t' hsum hfr' _ htu' hout'
        have hidx : idx = (G.adj u).length := by omega
        subst hidx
        refine ⟨validHistory_pure _ _ _, by simp [boundedWhile, memoryCost_pure], hfr', ?_, hout'⟩
        rw [boundedWhile, clientState_pure, isTrivB]
        simpa [List.take_length] using htu'
      | succ rem ih =>
        intro idx t' hsum hfr' hcsr' htu' hout'
        have hidx_lt : idx < (G.adj u).length := by omega
        have hlt_j : csrOffset G.adj u.val + idx < csrOffset G.adj (u.val + 1) := by omega
        set j := csrOffset G.adj u.val + idx
        have hv_mem : t'.mem (edgeB + j) = ((G.adj u)[idx]'hidx_lt).val := by
          have := hcsr'.2 u idx hidx_lt; simpa [j, Nat.add_assoc] using this
        have hbw_eq : boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) clearLoopArcStep
              ((edgeB, trivB), u.val) (rem + 1) (j, csrOffset G.adj (u.val + 1)) =
            (do
              let a' ← clearLoopArcStep (((edgeB, trivB), u.val), (j, csrOffset G.adj (u.val + 1)))
              boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) clearLoopArcStep
                ((edgeB, trivB), u.val) rem a') := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt_j]
        have hstep_res : (Memory.spec 0).clientResult t'
            (clearLoopArcStep (((edgeB, trivB), u.val), (j, csrOffset G.adj (u.val + 1)))) =
            (j + 1, csrOffset G.adj (u.val + 1)) := by
          unfold clearLoopArcStep; rw [clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_write, clientResult_pure]
          · rw [clientResult_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t'
            ((Memory.spec w).clientHistory t'
              (clearLoopArcStep (((edgeB, trivB), u.val), (j, csrOffset G.adj (u.val + 1))))) := by
          unfold clearLoopArcStep
          refine validHistory_read_bind (by omega) ?_
          split_ifs
          · exact validHistory_write_bind (by have := u.isLt; omega) (fits_zero w)
              (validHistory_pure _ _ _)
          · exact validHistory_pure _ _ _
        set t2 := (Memory.spec 0).clientState t'
          (clearLoopArcStep (((edgeB, trivB), u.val), (j, csrOffset G.adj (u.val + 1))))
        have ht2_fr : t2.frontier = s.frontier := by
          dsimp only [t2]; unfold clearLoopArcStep; rw [clientState_bind_read]
          split_ifs
          · rw [clientState_bind_write, clientState_pure]; exact hfr'
          · rw [clientState_pure]; exact hfr'
        have ht2_out : ∀ a, a ≠ trivB + u.val → t2.mem a = t.mem a := fun a ha => by
          dsimp only [t2]; unfold clearLoopArcStep; rw [clientState_bind_read]
          split_ifs
          · rw [clientState_bind_write, clientState_pure]; dsimp only
            rw [Function.update_of_ne ha]; exact hout' a ha
          · rw [clientState_pure]; exact hout' a ha
        have hcsr2 : CSRAt G.adj offB edgeB t2.mem := csrAt_of_eqOn hcsr' (le_of_eq hm_eq.symm)
          (fun a _ ha2 => (ht2_out a (by omega)).trans (hout' a (by omega)).symm)
          (fun a _ ha2 => (ht2_out a (by omega)).trans (hout' a (by omega)).symm)
        have ht2_u : t2.mem (trivB + u.val) =
            (decide (((kosarajuComps G)[indexComponents (kosarajuComps G) u]'
              ((isSCCCondensation_kosarajuComps G).indexComponents_lt u)).length = 1) &&
             decide (u ∉ (G.adj u).take (idx + 1))).toNat := by
          have hnotmem : (u ∉ (G.adj u).take (idx + 1)) ↔
              (u ∉ (G.adj u).take idx ∧ u ≠ (G.adj u)[idx]'hidx_lt) := by
            rw [List.take_succ_eq_append_getElem hidx_lt, List.mem_append, List.mem_singleton,
              not_or]
          dsimp only [t2]; unfold clearLoopArcStep; rw [clientState_bind_read, hv_mem]
          split_ifs with heq
          · rw [clientState_bind_write, clientState_pure]; dsimp only
            rw [Function.update_self]
            have hveq : (G.adj u)[idx]'hidx_lt = u := Fin.ext heq
            have hnot : ¬(u ∉ (G.adj u).take (idx + 1)) := fun h => (hnotmem.mp h).2 hveq.symm
            rw [decide_eq_false hnot, Bool.and_false, Bool.toNat_false]
          · rw [clientState_pure, htu']
            have hvne : u ≠ (G.adj u)[idx]'hidx_lt := fun h => heq (congrArg Fin.val h).symm
            have hiff : (u ∉ (G.adj u).take (idx + 1)) ↔ u ∉ (G.adj u).take idx :=
              hnotmem.trans ⟨fun h => h.1, fun h => ⟨h, hvne⟩⟩
            rw [decide_eq_decide.mpr hiff]
        have hih := ih (idx + 1) t2 (by omega) ht2_fr hcsr2 ht2_u ht2_out
        have hst_bw : (Memory.spec 0).clientState t'
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) clearLoopArcStep
              ((edgeB, trivB), u.val) (rem + 1) (j, csrOffset G.adj (u.val + 1))) =
            (Memory.spec 0).clientState t2
              (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) clearLoopArcStep
                ((edgeB, trivB), u.val) rem
                (csrOffset G.adj u.val + (idx + 1), csrOffset G.adj (u.val + 1))) := by
          rw [hbw_eq, clientState_bind, hstep_res]; simp [t2, j, Nat.add_assoc]
        refine ⟨?_, ?_, by rw [hst_bw]; exact hih.2.2.1,
          by rw [hst_bw]; exact hih.2.2.2.1, fun a ha => by rw [hst_bw]; exact hih.2.2.2.2 a ha⟩
        · rw [hbw_eq]
          exact validHistory_bind_step hstep_vh (by
            rw [hstep_res]; simpa [t2, j, Nat.add_assoc] using hih.1)
        · rw [hbw_eq, memoryCost_bind', hstep_res]
          have h1 := (memoryCost_clearLoopArcStep_le
            (((edgeB, trivB), u.val), (j, csrOffset G.adj (u.val + 1))) t').2
          have h2 := hih.2.1
          simp only [t2, j, Nat.add_assoc] at h1 h2 ⊢; omega
    have h0 := hgo_a (G.adj u).length 0 t (Nat.zero_add _) hfr_t hcsr_t
      (by simpa using htu0) (fun _ _ => rfl)
    simpa [hoff] using h0
  have hgo : ∀ (rem u : ℕ) (t : Memory.State),
      u + rem = G.n → t.frontier = s.frontier → CSRAt G.adj offB edgeB t.mem →
      (∀ v : Fin G.n, t.mem (trivB + v.val) =
        if v.val < u then (isTrivB G v).toNat
        else (decide (((kosarajuComps G)[indexComponents (kosarajuComps G) v]'
          ((isSCCCondensation_kosarajuComps G).indexComponents_lt v)).length = 1)).toNat) →
      (∀ a, a < trivB ∨ trivB + G.n ≤ a → t.mem a = s.mem a) →
      let prog := iterate clearLoopRowStep ((offB, edgeB), trivB) rem u
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe clearLoopRowStep clearLoopRowSafe w ((offB, edgeB), trivB) rem u t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 2 * rem + 2 * (G.m - csrOffset G.adj u) ∧
      tEnd.frontier = s.frontier ∧
      (∀ v : Fin G.n, tEnd.mem (trivB + v.val) = (isTrivB G v).toNat) ∧
      (∀ a, a < trivB ∨ trivB + G.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro u t hsum hfr_t _ htv hout
      have hun : u = G.n := by omega
      subst hun
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure]; omega,
        by unfold iterate; rw [clientState_pure, hfr_t],
        fun v => by unfold iterate; rw [clientState_pure, htv v, ite_eq_left v.isLt],
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro u t hsum hfr_t hcsr_t htv hout
      have hu_lt : u < G.n := by omega
      let uF : Fin G.n := ⟨u, hu_lt⟩
      have hj0 : t.mem (offB + u) = csrOffset G.adj u := hcsr_t.1 u (by omega)
      have hj1 : t.mem (offB + u + 1) = csrOffset G.adj (u + 1) := by
        simpa [Nat.add_assoc] using hcsr_t.1 (u + 1) (by omega)
      have hoff : csrOffset G.adj (u + 1) = csrOffset G.adj u + (G.adj ⟨u, hu_lt⟩).length := by
        have hlt : u < (List.finRange G.n).length := by simp [hu_lt]
        simp [csrOffset, List.take_succ_eq_append_getElem hlt, List.getElem_finRange]
      have hj1_le : csrOffset G.adj (u + 1) ≤ G.m := hm_eq ▸ csrOffset_mono G.adj (by omega)
      have htu0 : t.mem (trivB + u) =
          (decide (((kosarajuComps G)[indexComponents (kosarajuComps G) uF]'
            ((isSCCCondensation_kosarajuComps G).indexComponents_lt uF)).length = 1)).toNat := by
        simpa [uF] using htv uF
      have hrs := hrow uF t hfr_t hcsr_t htu0
      dsimp only [uF] at hrs
      set bw := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) clearLoopArcStep
        ((edgeB, trivB), u) (csrOffset G.adj (u + 1) - csrOffset G.adj u)
        (csrOffset G.adj u, csrOffset G.adj (u + 1))
      set t1 := (Memory.spec 0).clientState t bw
      have hstep_res : (Memory.spec 0).clientResult t
          (clearLoopRowStep (((offB, edgeB), trivB), u)) = u + 1 := by
        unfold clearLoopRowStep
        rw [clientResult_bind_read, clientResult_bind_read, hj0, hj1, clientResult_bind,
          clientResult_pure]
      have hstep_st : (Memory.spec 0).clientState t
          (clearLoopRowStep (((offB, edgeB), trivB), u)) = t1 := by
        unfold clearLoopRowStep
        rw [clientState_bind_read, clientState_bind_read, hj0, hj1, clientState_bind,
          clientState_pure]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (clearLoopRowStep (((offB, edgeB), trivB), u))) := by
        unfold clearLoopRowStep
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        rw [hj0, hj1]; exact validHistory_bind_step hrs.1 (validHistory_pure _ _ _)
      have hstep_mc : memoryCost (clearLoopRowStep (((offB, edgeB), trivB), u)) t ≤
          2 + 2 * (G.adj ⟨u, hu_lt⟩).length := by
        unfold clearLoopRowStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          hj0, hj1, memoryCost_bind', memoryCost_pure]
        have := hrs.2.1; dsimp only [bw] at this; omega
      have hstep_safe : clearLoopRowSafe w (((offB, edgeB), trivB), u) t := by
        dsimp only [clearLoopRowSafe]; rw [hj0, hj1]
        exact ⟨by omega, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
      have hcsr1 : CSRAt G.adj offB edgeB t1.mem := csrAt_of_eqOn hcsr_t (le_of_eq hm_eq.symm)
        (fun a _ ha2 => hrs.2.2.2.2 a (by omega))
        (fun a _ ha2 => hrs.2.2.2.2 a (by omega))
      have htv1 : ∀ v : Fin G.n, t1.mem (trivB + v.val) =
          if v.val < u + 1 then (isTrivB G v).toNat
          else (decide (((kosarajuComps G)[indexComponents (kosarajuComps G) v]'
            ((isSCCCondensation_kosarajuComps G).indexComponents_lt v)).length = 1)).toNat := by
        intro v
        by_cases hvu : v.val = u
        · have hveq : v = ⟨u, hu_lt⟩ := Fin.ext hvu; subst hveq
          rw [ite_eq_left (by omega)]; exact hrs.2.2.2.1
        · rw [hrs.2.2.2.2 _ (by omega), htv v]
          by_cases hlt : v.val < u
          · rw [ite_eq_left hlt, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt, ite_eq_right (by omega)]
      have hout1 : ∀ a, a < trivB ∨ trivB + G.n ≤ a → t1.mem a = s.mem a := fun a ha =>
        (hrs.2.2.2.2 a (by rcases ha with h | h <;> omega)).trans (hout a ha)
      have hih := ih (u + 1) t1 (by omega) hrs.2.2.1 hcsr1 htv1 hout1
      refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
        validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hstep_res, hstep_st]
           have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2⟩
  have hres := hgo G.n 0 s (Nat.zero_add _) rfl hcsr (fun v => by simpa using htriv0 v)
    (fun _ _ => rfl)
  exact ⟨hres.1, hres.2.1, by simpa [csrOffset] using hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1,
    hres.2.2.2.2.2⟩

theorem emitCross_spec (G : Graph) {w offB edgeB trivB pairB : ℕ}
    (hdo : offB + G.n + 1 ≤ trivB) (hde : edgeB + G.m ≤ trivB) (hdt : trivB + G.n ≤ pairB)
    (hfit : Fits w (pairB + 2 * G.m + G.n + 2))
    {s : Memory.State} (hfr : pairB + 2 * G.m ≤ s.frontier)
    (hcsr : CSRAt G.adj offB edgeB s.mem)
    (htriv : ∀ u : Fin G.n, s.mem (trivB + u.val) = (isTrivB G u).toNat) :
    let env := (((offB, edgeB), (trivB, pairB)), G.n)
    let prog := iterate emitCrossRowStep env G.n (0, 0)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe emitCrossRowStep emitCrossRowSafe w env G.n (0, 0) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 3 * G.n + 4 * G.m ∧
    (Memory.spec 0).clientResult s prog = (G.n, (crossPairs G).length) ∧
    t.frontier = s.frontier ∧
    PairsAt (crossPairs G) pairB t.mem ∧
    (∀ a, a < pairB ∨ pairB + 2 * G.m ≤ a → t.mem a = s.mem a) := by
  have hm_eq : G.m = csrOffset G.adj G.n := rfl
  have hrow : ∀ (u : Fin G.n) (pc0 : ℕ) (t : Memory.State),
      pc0 + (G.adj u).length ≤ G.m → t.frontier = s.frontier →
      CSRAt G.adj offB edgeB t.mem →
      (∀ v : Fin G.n, t.mem (trivB + v.val) = (isTrivB G v).toNat) →
      let j0 := csrOffset G.adj u.val
      let j1 := csrOffset G.adj (u.val + 1)
      let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitCrossArcStep
        (((edgeB, trivB), pairB), (u.val, (isTrivB G u).toNat, G.n)) (j1 - j0) (j0, j1, pc0)
      let t1 := (Memory.spec 0).clientState t prog
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 4 * (G.adj u).length ∧
      (Memory.spec 0).clientResult t prog = (j1, j1, pc0 + (crossRowPairs G u).length) ∧
      t1.frontier = s.frontier ∧
      PairsAt (crossRowPairs G u) (pairB + 2 * pc0) t1.mem ∧
      (∀ a, a < pairB + 2 * pc0 ∨ pairB + 2 * (pc0 + (crossRowPairs G u).length) ≤ a →
        t1.mem a = t.mem a) := by
    intro u pc0 t hpc_le hfr_t hcsr_t htv_t
    have hoff : csrOffset G.adj (u.val + 1) = csrOffset G.adj u.val + (G.adj u).length := by
      have hlt : u.val < (List.finRange G.n).length := by simp [u.isLt]
      simp [csrOffset, List.take_succ_eq_append_getElem hlt, List.getElem_finRange]
    have hj1_le : csrOffset G.adj (u.val + 1) ≤ G.m :=
      hm_eq ▸ csrOffset_mono G.adj (by have := u.isLt; omega : u.val + 1 ≤ G.n)
    have hgo_a : ∀ (rem idx pc : ℕ) (t' : Memory.State),
        (hsum : idx + rem = (G.adj u).length) → pc + rem ≤ G.m →
        t'.frontier = s.frontier → CSRAt G.adj offB edgeB t'.mem →
        (∀ v : Fin G.n, t'.mem (trivB + v.val) = (isTrivB G v).toNat) →
        let pref := ((G.adj u).take idx).flatMap (crossArcPair G u)
        pc = pc0 + pref.length →
        PairsAt pref (pairB + 2 * pc0) t'.mem →
        (∀ a, a < pairB + 2 * pc0 ∨ pairB + 2 * pc ≤ a → t'.mem a = t.mem a) →
        let prog := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitCrossArcStep
          (((edgeB, trivB), pairB), (u.val, (isTrivB G u).toNat, G.n)) rem
          (csrOffset G.adj u.val + idx, csrOffset G.adj (u.val + 1), pc)
        let tEnd := (Memory.spec 0).clientState t' prog
        (Memory.spec w).ValidHistory t' ((Memory.spec w).clientHistory t' prog) ∧
        memoryCost prog t' ≤ 4 * rem ∧
        (Memory.spec 0).clientResult t' prog =
          (csrOffset G.adj (u.val + 1), csrOffset G.adj (u.val + 1),
            pc0 + (crossRowPairs G u).length) ∧
        tEnd.frontier = s.frontier ∧
        PairsAt (crossRowPairs G u) (pairB + 2 * pc0) tEnd.mem ∧
        (∀ a, a < pairB + 2 * pc0 ∨ pairB + 2 * (pc0 + (crossRowPairs G u).length) ≤ a →
          tEnd.mem a = t.mem a) := by
      intro rem
      induction rem with
      | zero =>
        intro idx pc t' hsum _ hfr' _ _ pref hpc_eq hpairs' hout'
        have hidx : idx = (G.adj u).length := by omega
        subst hidx
        have hpref_eq : pref = crossRowPairs G u := by
          dsimp only [pref]; simp [crossRowPairs, List.take_length]
        rw [hpref_eq] at hpc_eq hpairs'
        subst hpc_eq
        refine ⟨validHistory_pure _ _ _, by unfold boundedWhile; simp [memoryCost_pure],
          by unfold boundedWhile; simp [clientResult_pure, hoff],
          by unfold boundedWhile; rw [clientState_pure]; exact hfr',
          by unfold boundedWhile; rw [clientState_pure]; exact hpairs',
          fun a ha => by unfold boundedWhile; rw [clientState_pure]; exact hout' a ha⟩
      | succ rem ih =>
        intro idx pc t' hsum hpc_rem hfr' hcsr' htv' pref hpc_eq hpairs' hout'
        have hidx_lt : idx < (G.adj u).length := by omega
        have hlt_j : csrOffset G.adj u.val + idx < csrOffset G.adj (u.val + 1) := by omega
        set j := csrOffset G.adj u.val + idx
        set vF : Fin G.n := (G.adj u)[idx]'hidx_lt
        have hv_mem : t'.mem (edgeB + j) = vF.val := by
          have := hcsr'.2 u idx hidx_lt; simpa [j, vF, Nat.add_assoc] using this
        have htv_v : t'.mem (trivB + vF.val) = (isTrivB G vF).toNat := htv' vF
        set pref' := ((G.adj u).take (idx + 1)).flatMap (crossArcPair G u)
        have hpref'_eq : pref' = pref ++ crossArcPair G u vF := by
          dsimp only [pref', pref, vF]
          rw [List.take_succ_eq_append_getElem hidx_lt, List.flatMap_append, List.flatMap_singleton]
        have hbw_eq : boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitCrossArcStep
              (((edgeB, trivB), pairB), (u.val, (isTrivB G u).toNat, G.n)) (rem + 1)
              (j, csrOffset G.adj (u.val + 1), pc) =
            (do
              let a' ← emitCrossArcStep
                ((((edgeB, trivB), pairB), (u.val, (isTrivB G u).toNat, G.n)),
                  (j, csrOffset G.adj (u.val + 1), pc))
              boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitCrossArcStep
                (((edgeB, trivB), pairB), (u.val, (isTrivB G u).toNat, G.n)) rem a') := by
          conv_lhs => unfold boundedWhile; rw [ite_eq_left hlt_j]
        set step := emitCrossArcStep
          ((((edgeB, trivB), pairB), (u.val, (isTrivB G u).toNat, G.n)),
            (j, csrOffset G.adj (u.val + 1), pc))
        set t2 := (Memory.spec 0).clientState t' step
        have hstep_all :
            (Memory.spec w).ValidHistory t' ((Memory.spec w).clientHistory t' step) ∧
            (Memory.spec 0).clientResult t' step =
              (j + 1, csrOffset G.adj (u.val + 1), pc + (crossArcPair G u vF).length) ∧
            t2.frontier = s.frontier ∧
            PairsAt pref' (pairB + 2 * pc0) t2.mem ∧
            (∀ a, a < pairB + 2 * pc0 ∨
              pairB + 2 * (pc + (crossArcPair G u vF).length) ≤ a → t2.mem a = t.mem a) ∧
            (∀ a, a < pairB → t2.mem a = t'.mem a) := by
          have hpairs_ext : ∀ (p0 : Fin (G.n + 2) × Fin (G.n + 2)),
              crossArcPair G u vF = [p0] →
              let tW : Memory.State := ⟨Function.update (Function.update t'.mem (pairB + pc + pc)
                p0.1.val) (pairB + pc + pc + 1) p0.2.val, t'.frontier⟩
              PairsAt pref' (pairB + 2 * pc0) tW.mem ∧
              (∀ a, a < pairB + 2 * pc0 ∨ pairB + 2 * (pc + 1) ≤ a → tW.mem a = t.mem a) ∧
              (∀ a, a < pairB → tW.mem a = t'.mem a) := by
            intro p0 hpair_eq
            refine ⟨fun k hk => ?_, fun a ha => ?_, fun a ha => ?_⟩
            · have hk' : k < (pref ++ [p0]).length := by rwa [← hpair_eq, ← hpref'_eq]
              have hget : pref'[k]'hk = (pref ++ [p0])[k]'hk' := by simp [hpref'_eq, hpair_eq]
              rw [hget]
              rw [List.length_append, List.length_singleton] at hk'
              by_cases hkl : k < pref.length
              · rw [List.getElem_append_left hkl]
                dsimp only
                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                exact hpairs' k hkl
              · have hkeq : k = pref.length := by omega
                subst hkeq
                simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
                have ha1 : pairB + 2 * pc0 + pref.length + pref.length = pairB + pc + pc := by
                  omega
                rw [ha1, Function.update_of_ne (by omega), Function.update_self,
                  Function.update_self]
                exact ⟨rfl, rfl⟩
            · dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
              exact hout' a (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
            · dsimp only
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have h0ne1 : (0 : ℕ) ≠ 1 := by decide
          cases htu : isTrivB G u <;> cases htvb : isTrivB G vF
          · have hpair : crossArcPair G u vF = [] := by simp [crossArcPair, htu, htvb]
            have htv_0 : t'.mem (trivB + vF.val) = 0 := by rw [htv_v, htvb]; rfl
            have hstep_eq : step = (do
                let v ← Memory.read (edgeB + j)
                let tv ← Memory.read (trivB + v)
                if tv = 1 then
                  Memory.write (pairB + pc + pc) G.n
                  Memory.write (pairB + pc + pc + 1) v
                  pure (j + 1, csrOffset G.adj (u.val + 1), pc + 1)
                else pure (j + 1, csrOffset G.adj (u.val + 1), pc)) := by
              dsimp only [step]; unfold emitCrossArcStep; rw [htu]; simp [h0ne1]
            have ht2_eq : t2 = t' := by
              dsimp only [t2]; rw [hstep_eq, clientState_bind_read, hv_mem, clientState_bind_read,
                htv_0, ite_eq_right h0ne1, clientState_pure]
            refine ⟨?_, ?_, by rw [ht2_eq, hfr'],
              by rw [ht2_eq, hpref'_eq, hpair, List.append_nil]; exact hpairs',
              fun a ha => by rw [ht2_eq]; rw [hpair, List.length_nil, Nat.add_zero] at ha
                             exact hout' a ha,
              fun _ _ => by rw [ht2_eq]⟩
            · rw [hstep_eq]
              refine validHistory_read_bind (by omega) ?_
              rw [hv_mem]
              refine validHistory_read_bind (by have := vF.isLt; omega) ?_
              rw [htv_0, ite_eq_right h0ne1]; exact validHistory_pure _ _ _
            · rw [hstep_eq, clientResult_bind_read, hv_mem, clientResult_bind_read, htv_0,
                ite_eq_right h0ne1, clientResult_pure, hpair, List.length_nil]
              simp only [Nat.add_zero]
          · have hpair : crossArcPair G u vF = [(⟨G.n, by omega⟩, ⟨vF.val, by omega⟩)] := by
              simp [crossArcPair, htu, htvb]
            have htv_1 : t'.mem (trivB + vF.val) = 1 := by rw [htv_v, htvb]; rfl
            have hex := hpairs_ext _ hpair
            have hstep_eq : step = (do
                let v ← Memory.read (edgeB + j)
                let tv ← Memory.read (trivB + v)
                if tv = 1 then
                  Memory.write (pairB + pc + pc) G.n
                  Memory.write (pairB + pc + pc + 1) v
                  pure (j + 1, csrOffset G.adj (u.val + 1), pc + 1)
                else pure (j + 1, csrOffset G.adj (u.val + 1), pc)) := by
              dsimp only [step]; unfold emitCrossArcStep; rw [htu]; simp [h0ne1]
            have ht2_eq : t2 = ⟨Function.update (Function.update t'.mem (pairB + pc + pc) G.n)
                (pairB + pc + pc + 1) vF.val, t'.frontier⟩ := by
              dsimp only [t2]; rw [hstep_eq, clientState_bind_read, hv_mem, clientState_bind_read,
                htv_1, ite_eq_left rfl, clientState_bind_write, clientState_bind_write,
                clientState_pure]
            refine ⟨?_, ?_, by rw [ht2_eq]; exact hfr', by rw [ht2_eq]; exact hex.1,
              fun a ha => by rw [ht2_eq]; rw [hpair, List.length_singleton] at ha
                             exact hex.2.1 a ha,
              fun a ha => by rw [ht2_eq]; exact hex.2.2 a ha⟩
            · rw [hstep_eq]
              refine validHistory_read_bind (by omega) ?_
              rw [hv_mem]
              refine validHistory_read_bind (by have := vF.isLt; omega) ?_
              rw [htv_1, ite_eq_left rfl]
              exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega)
                  (hfit.of_le (by have := vF.isLt; omega)) (validHistory_pure _ _ _))
            · rw [hstep_eq, clientResult_bind_read, hv_mem, clientResult_bind_read, htv_1,
                ite_eq_left rfl, clientResult_bind_write, clientResult_bind_write,
                clientResult_pure, hpair, List.length_singleton]
          · have hpair : crossArcPair G u vF = [(⟨u.val, by omega⟩, ⟨G.n + 1, by omega⟩)] := by
              simp [crossArcPair, htu, htvb]
            have htv_0 : t'.mem (trivB + vF.val) = 0 := by rw [htv_v, htvb]; rfl
            have hex := hpairs_ext _ hpair
            have hstep_eq : step = (do
                let v ← Memory.read (edgeB + j)
                let tv ← Memory.read (trivB + v)
                if tv = 1 then
                  Memory.write (pairB + pc + pc) u.val
                  Memory.write (pairB + pc + pc + 1) v
                  pure (j + 1, csrOffset G.adj (u.val + 1), pc + 1)
                else
                  Memory.write (pairB + pc + pc) u.val
                  Memory.write (pairB + pc + pc + 1) (G.n + 1)
                  pure (j + 1, csrOffset G.adj (u.val + 1), pc + 1)) := by
              dsimp only [step]; unfold emitCrossArcStep; rw [htu]; simp
            have ht2_eq : t2 = ⟨Function.update (Function.update t'.mem (pairB + pc + pc) u.val)
                (pairB + pc + pc + 1) (G.n + 1), t'.frontier⟩ := by
              dsimp only [t2]; rw [hstep_eq, clientState_bind_read, hv_mem, clientState_bind_read,
                htv_0, ite_eq_right h0ne1, clientState_bind_write, clientState_bind_write,
                clientState_pure]
            refine ⟨?_, ?_, by rw [ht2_eq]; exact hfr', by rw [ht2_eq]; exact hex.1,
              fun a ha => by rw [ht2_eq]; rw [hpair, List.length_singleton] at ha
                             exact hex.2.1 a ha,
              fun a ha => by rw [ht2_eq]; exact hex.2.2 a ha⟩
            · rw [hstep_eq]
              refine validHistory_read_bind (by omega) ?_
              rw [hv_mem]
              refine validHistory_read_bind (by have := vF.isLt; omega) ?_
              rw [htv_0, ite_eq_right h0ne1]
              exact validHistory_write_bind (by omega) (hfit.of_le (by have := u.isLt; omega))
                (validHistory_write_bind (by dsimp only; omega)
                  (hfit.of_le (by omega)) (validHistory_pure _ _ _))
            · rw [hstep_eq, clientResult_bind_read, hv_mem, clientResult_bind_read, htv_0,
                ite_eq_right h0ne1, clientResult_bind_write, clientResult_bind_write,
                clientResult_pure, hpair, List.length_singleton]
          · have hpair : crossArcPair G u vF = [(⟨u.val, by omega⟩, ⟨vF.val, by omega⟩)] := by
              simp [crossArcPair, htu, htvb]
            have htv_1 : t'.mem (trivB + vF.val) = 1 := by rw [htv_v, htvb]; rfl
            have hex := hpairs_ext _ hpair
            have hstep_eq : step = (do
                let v ← Memory.read (edgeB + j)
                let tv ← Memory.read (trivB + v)
                if tv = 1 then
                  Memory.write (pairB + pc + pc) u.val
                  Memory.write (pairB + pc + pc + 1) v
                  pure (j + 1, csrOffset G.adj (u.val + 1), pc + 1)
                else
                  Memory.write (pairB + pc + pc) u.val
                  Memory.write (pairB + pc + pc + 1) (G.n + 1)
                  pure (j + 1, csrOffset G.adj (u.val + 1), pc + 1)) := by
              dsimp only [step]; unfold emitCrossArcStep; rw [htu]; simp
            have ht2_eq : t2 = ⟨Function.update (Function.update t'.mem (pairB + pc + pc) u.val)
                (pairB + pc + pc + 1) vF.val, t'.frontier⟩ := by
              dsimp only [t2]; rw [hstep_eq, clientState_bind_read, hv_mem, clientState_bind_read,
                htv_1, ite_eq_left rfl, clientState_bind_write, clientState_bind_write,
                clientState_pure]
            refine ⟨?_, ?_, by rw [ht2_eq]; exact hfr', by rw [ht2_eq]; exact hex.1,
              fun a ha => by rw [ht2_eq]; rw [hpair, List.length_singleton] at ha
                             exact hex.2.1 a ha,
              fun a ha => by rw [ht2_eq]; exact hex.2.2 a ha⟩
            · rw [hstep_eq]
              refine validHistory_read_bind (by omega) ?_
              rw [hv_mem]
              refine validHistory_read_bind (by have := vF.isLt; omega) ?_
              rw [htv_1, ite_eq_left rfl]
              exact validHistory_write_bind (by omega) (hfit.of_le (by have := u.isLt; omega))
                (validHistory_write_bind (by dsimp only; omega)
                  (hfit.of_le (by have := vF.isLt; omega)) (validHistory_pure _ _ _))
            · rw [hstep_eq, clientResult_bind_read, hv_mem, clientResult_bind_read, htv_1,
                ite_eq_left rfl, clientResult_bind_write, clientResult_bind_write,
                clientResult_pure, hpair, List.length_singleton]
        have hlen_p : (crossArcPair G u vF).length ≤ 1 := length_crossArcPair_le G u vF
        have hcsr2 : CSRAt G.adj offB edgeB t2.mem := csrAt_of_eqOn hcsr' (le_of_eq hm_eq.symm)
          (fun a _ ha2 => hstep_all.2.2.2.2.2 a (by omega))
          (fun a _ ha2 => hstep_all.2.2.2.2.2 a (by omega))
        have htv2 : ∀ v : Fin G.n, t2.mem (trivB + v.val) = (isTrivB G v).toNat := fun v =>
          (hstep_all.2.2.2.2.2 _ (by have := v.isLt; omega)).trans (htv' v)
        have hih := ih (idx + 1) (pc + (crossArcPair G u vF).length) t2 (by omega) (by omega)
          hstep_all.2.2.1 hcsr2 htv2
          (by change pc + (crossArcPair G u vF).length = pc0 + pref'.length
              rw [hpref'_eq, List.length_append]; omega)
          hstep_all.2.2.2.1 hstep_all.2.2.2.2.1
        have hst_bw : (Memory.spec 0).clientState t'
            (boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitCrossArcStep
              (((edgeB, trivB), pairB), (u.val, (isTrivB G u).toNat, G.n)) (rem + 1)
              (j, csrOffset G.adj (u.val + 1), pc)) =
            (Memory.spec 0).clientState t2
              (boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitCrossArcStep
                (((edgeB, trivB), pairB), (u.val, (isTrivB G u).toNat, G.n)) rem
                (csrOffset G.adj u.val + (idx + 1), csrOffset G.adj (u.val + 1),
                  pc + (crossArcPair G u vF).length)) := by
          rw [hbw_eq, clientState_bind, hstep_all.2.1]; simp [t2, step, j, Nat.add_assoc]
        refine ⟨?_, ?_, ?_, by rw [hst_bw]; exact hih.2.2.2.1,
          by rw [hst_bw]; exact hih.2.2.2.2.1,
          fun a ha => by rw [hst_bw]; exact hih.2.2.2.2.2 a ha⟩
        · rw [hbw_eq]
          exact validHistory_bind_step hstep_all.1 (by
            rw [hstep_all.2.1]; simpa [t2, step, j, Nat.add_assoc] using hih.1)
        · rw [hbw_eq, memoryCost_bind', hstep_all.2.1]
          have h1 := (memoryCost_emitCrossArcStep_le
            ((((edgeB, trivB), pairB), (u.val, (isTrivB G u).toNat, G.n)),
              (j, csrOffset G.adj (u.val + 1), pc)) t').2
          have h2 := hih.2.1
          simp only [t2, step, j, Nat.add_assoc] at h1 h2 ⊢; omega
        · rw [hbw_eq, clientResult_bind, hstep_all.2.1]
          simpa [t2, step, j, Nat.add_assoc] using hih.2.2.1
    have h0 := hgo_a (G.adj u).length 0 pc0 t (Nat.zero_add _) hpc_le hfr_t hcsr_t htv_t
      (by simp) (fun _ h => by simp at h) (fun _ _ => rfl)
    simpa [hoff] using h0
  have hgo : ∀ (rem u : ℕ) (t : Memory.State),
      u + rem = G.n → t.frontier = s.frontier → CSRAt G.adj offB edgeB t.mem →
      (∀ v : Fin G.n, t.mem (trivB + v.val) = (isTrivB G v).toNat) →
      let pref := ((List.finRange G.n).take u).flatMap (crossRowPairs G)
      PairsAt pref pairB t.mem →
      (∀ a, a < pairB ∨ pairB + 2 * pref.length ≤ a → t.mem a = s.mem a) →
      let env := (((offB, edgeB), (trivB, pairB)), G.n)
      let prog := iterate emitCrossRowStep env rem (u, pref.length)
      let tEnd := (Memory.spec 0).clientState t prog
      iterationSafe emitCrossRowStep emitCrossRowSafe w env rem (u, pref.length) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t prog) ∧
      memoryCost prog t ≤ 3 * rem + 4 * (G.m - csrOffset G.adj u) ∧
      (Memory.spec 0).clientResult t prog = (G.n, (crossPairs G).length) ∧
      tEnd.frontier = s.frontier ∧
      PairsAt (crossPairs G) pairB tEnd.mem ∧
      (∀ a, a < pairB ∨ pairB + 2 * G.m ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro u t hsum hfr_t _ _ pref hpairs_t hout_t
      have hun : u = G.n := by omega
      subst hun
      have htake : pref = crossPairs G := by
        dsimp only [pref]; simp [crossPairs, List.take_of_length_le]
      have hle_m := length_crossPairs_le G
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure]; omega,
        by unfold iterate; rw [clientResult_pure, htake],
        by unfold iterate; rw [clientState_pure, hfr_t],
        by unfold iterate; rw [clientState_pure]; rwa [← htake],
        fun a ha => by
          unfold iterate; rw [clientState_pure]
          exact hout_t a (by
            rw [htake]; rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])⟩
    | succ rem ih =>
      intro u t hsum hfr_t hcsr_t htv_t pref hpairs_t hout_t
      have hu_lt : u < G.n := by omega
      let uF : Fin G.n := ⟨u, hu_lt⟩
      set pref' := ((List.finRange G.n).take (u + 1)).flatMap (crossRowPairs G)
      have hpref'_eq : pref' = pref ++ crossRowPairs G uF := by
        have hlt : u < (List.finRange G.n).length := by simp [hu_lt]
        simp only [pref', pref, List.take_succ_eq_append_getElem hlt, List.flatMap_append,
          List.flatMap_singleton, List.getElem_finRange]; rfl
      have hpref_le : pref.length ≤ csrOffset G.adj u := by
        have htake : ∀ k ≤ G.n,
            (((List.finRange G.n).take k).flatMap (crossRowPairs G)).length ≤
              csrOffset G.adj k := by
          intro k
          induction k with
          | zero => intro _; simp [csrOffset]
          | succ k ihk =>
            intro hk
            have hlt : k < (List.finRange G.n).length := by simp; omega
            rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.length_append,
              List.flatMap_singleton, List.getElem_finRange]
            have h1 := ihk (by omega)
            let kF : Fin G.n := ⟨k, by omega⟩
            have h2 := length_crossRowPairs_le G kF
            have h3 : csrOffset G.adj (k + 1) =
                csrOffset G.adj k + (G.adj kF).length := by
              simp [csrOffset, List.take_succ_eq_append_getElem hlt, List.getElem_finRange, kF]
            change (((List.finRange G.n).take k).flatMap (crossRowPairs G)).length +
                (crossRowPairs G kF).length ≤ csrOffset G.adj (k + 1)
            omega
        exact htake u (le_of_lt hu_lt)
      have hoff : csrOffset G.adj (u + 1) = csrOffset G.adj u + (G.adj uF).length := by
        have hlt : u < (List.finRange G.n).length := by simp [hu_lt]
        simp [csrOffset, List.take_succ_eq_append_getElem hlt, List.getElem_finRange, uF]
      have hj1_le : csrOffset G.adj (u + 1) ≤ G.m := hm_eq ▸ csrOffset_mono G.adj (by omega)
      have htu : t.mem (trivB + u) = (isTrivB G uF).toNat := htv_t uF
      have hj0 : t.mem (offB + u) = csrOffset G.adj u := hcsr_t.1 u (by omega)
      have hj1 : t.mem (offB + u + 1) = csrOffset G.adj (u + 1) := by
        simpa [Nat.add_assoc] using hcsr_t.1 (u + 1) (by omega)
      have hrs := hrow uF pref.length t (by omega) hfr_t hcsr_t htv_t
      set bw := boundedWhile (fun _ (p : ℕ × ℕ × ℕ) => p.1 < p.2.1) emitCrossArcStep
        (((edgeB, trivB), pairB), (u, (isTrivB G uF).toNat, G.n))
        (csrOffset G.adj (u + 1) - csrOffset G.adj u)
        (csrOffset G.adj u, csrOffset G.adj (u + 1), pref.length)
      set t1 := (Memory.spec 0).clientState t bw
      have hstep_res : (Memory.spec 0).clientResult t
          (emitCrossRowStep ((((offB, edgeB), (trivB, pairB)), G.n), (u, pref.length))) =
          (u + 1, pref'.length) := by
        unfold emitCrossRowStep
        rw [clientResult_bind_read, htu, clientResult_bind_read, hj0, clientResult_bind_read, hj1,
          clientResult_bind, hrs.2.2.1, clientResult_pure, hpref'_eq, List.length_append]
      have hstep_st : (Memory.spec 0).clientState t
          (emitCrossRowStep ((((offB, edgeB), (trivB, pairB)), G.n), (u, pref.length))) = t1 := by
        unfold emitCrossRowStep
        rw [clientState_bind_read, htu, clientState_bind_read, hj0, clientState_bind_read, hj1,
          clientState_bind, clientState_pure]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (emitCrossRowStep ((((offB, edgeB), (trivB, pairB)), G.n), (u, pref.length)))) := by
        unfold emitCrossRowStep
        refine validHistory_read_bind (by omega) ?_
        rw [htu]
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        rw [hj0, hj1]
        exact validHistory_bind_step hrs.1 (validHistory_pure _ _ _)
      have hstep_mc : memoryCost
          (emitCrossRowStep ((((offB, edgeB), (trivB, pairB)), G.n), (u, pref.length))) t ≤
          3 + 4 * (G.adj uF).length := by
        unfold emitCrossRowStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, htu,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj0,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj1,
          memoryCost_bind', memoryCost_pure]
        have h2 : memoryCost bw t ≤ 4 * (G.adj uF).length := hrs.2.1
        dsimp only [bw] at h2; omega
      have hstep_safe : emitCrossRowSafe w
          ((((offB, edgeB), (trivB, pairB)), G.n), (u, pref.length)) t := by
        dsimp only [emitCrossRowSafe]; rw [hj0, hj1]
        refine ⟨hu_lt, by omega, hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          fun j hj1' hj2' => ?_, by omega, by omega⟩
        have hidx_lt : j - csrOffset G.adj u < (G.adj uF).length := by omega
        have heq := hcsr_t.2 uF (j - csrOffset G.adj u) hidx_lt
        have hj_eq : edgeB + csrOffset G.adj u + (j - csrOffset G.adj u) = edgeB + j := by omega
        rw [hj_eq] at heq; rw [heq]; exact ((G.adj uF)[j - csrOffset G.adj u]'hidx_lt).isLt
      have hcsr1 : CSRAt G.adj offB edgeB t1.mem := csrAt_of_eqOn hcsr_t (le_of_eq hm_eq.symm)
        (fun a _ ha2 => hrs.2.2.2.2.2 a (Or.inl (by omega)))
        (fun a _ ha2 => hrs.2.2.2.2.2 a (Or.inl (by omega)))
      have htv1 : ∀ v : Fin G.n, t1.mem (trivB + v.val) = (isTrivB G v).toNat := fun v =>
        (hrs.2.2.2.2.2 _ (Or.inl (by have := v.isLt; omega))).trans (htv_t v)
      have hpairs1 : PairsAt pref' pairB t1.mem := by
        intro k hk
        have hk' : k < (pref ++ crossRowPairs G uF).length := by rwa [← hpref'_eq]
        have hget : pref'[k]'hk = (pref ++ crossRowPairs G uF)[k]'hk' := by simp [hpref'_eq]
        rw [hget]
        rw [List.length_append] at hk'
        by_cases hkl : k < pref.length
        · rw [List.getElem_append_left hkl,
            hrs.2.2.2.2.2 _ (Or.inl (by omega)), hrs.2.2.2.2.2 _ (Or.inl (by omega))]
          exact hpairs_t k hkl
        · rw [List.getElem_append_right (by omega)]
          have h1 := hrs.2.2.2.2.1 (k - pref.length) (by omega)
          have ha1 : pairB + 2 * pref.length + (k - pref.length) + (k - pref.length) =
              pairB + k + k := by omega
          rw [ha1] at h1; exact h1
      have hout1 : ∀ a, a < pairB ∨ pairB + 2 * pref'.length ≤ a → t1.mem a = s.mem a := by
        intro a ha
        rw [hpref'_eq, List.length_append] at ha
        exact (hrs.2.2.2.2.2 a (by
          rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
          (hout_t a (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]))
      have hih := ih (u + 1) t1 (by omega) hrs.2.2.2.1 hcsr1 htv1 hpairs1 hout1
      refine ⟨⟨hstep_safe, by rw [hstep_res, hstep_st]; exact hih.1⟩,
        validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hstep_res, hstep_st]
           have h2 : memoryCost (iterate emitCrossRowStep (((offB, edgeB), (trivB, pairB)), G.n)
             rem (u + 1, pref'.length)) t1 ≤ 3 * rem + 4 * (G.m - csrOffset G.adj (u + 1)) :=
             hih.2.2.1
           omega,
        by unfold iterate; rw [clientResult_bind, hstep_res, hstep_st]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hstep_res, hstep_st]; exact hih.2.2.2.2.2.2⟩
  have hres := hgo G.n 0 s (Nat.zero_add _) rfl hcsr htriv (fun _ h => by simp at h)
    (fun _ _ => rfl)
  simpa [csrOffset] using hres

theorem memoryCost_initTrivStep_pos (x : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (initTrivStep x) s := by
  rcases x with ⟨⟨⟨coB, cfB⟩, tB⟩, u⟩
  unfold initTrivStep; rw [memoryCost_bind', memoryCost_read]; omega

theorem memoryCost_clearLoopRowStep_pos (x : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (clearLoopRowStep x) s := by
  rcases x with ⟨⟨⟨oB, eB⟩, tB⟩, u⟩
  unfold clearLoopRowStep; rw [memoryCost_bind', memoryCost_read]; omega

theorem memoryCost_emitCrossRowStep_pos
    (x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (emitCrossRowStep x) s := by
  rcases x with ⟨⟨⟨⟨oB, eB⟩, ⟨tB, pB⟩⟩, n⟩, ⟨u, pc⟩⟩
  unfold emitCrossRowStep; rw [memoryCost_bind', memoryCost_read]; omega

/-- Standalone trivial-flag initialization loop wrapper for zero-work `realize` composition. -/
@[expose] def initTrivProg : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog ℕ
  | (env, n) => iterate initTrivStep env n 0

theorem initTrivProg_realizes :
    Realizes .exact initTrivProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe initTrivStep initTrivSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold initTrivProg
  realize [initTrivStep_realizes]
  rcases d with ⟨⟨⟨coB, cfB⟩, tB⟩, n⟩
  refine iterationSafe_map (step := initTrivStep) (safe := initTrivSafe)
    ?_ ?_ _ _ _ h <;> intros <;> first | rfl | assumption

/-- Standalone self-loop clearing loop wrapper for zero-work `realize` composition. -/
@[expose] def clearLoopProg : (((ℕ × ℕ) × ℕ) × ℕ) → Memory.Prog ℕ
  | (env, n) => iterate clearLoopRowStep env n 0

theorem clearLoopProg_realizes :
    Realizes .exact clearLoopProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe clearLoopRowStep clearLoopRowSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold clearLoopProg
  realize [clearLoopRowStep_realizes]
  rcases d with ⟨⟨⟨oB, eB⟩, tB⟩, n⟩
  refine iterationSafe_map (step := clearLoopRowStep) (safe := clearLoopRowSafe)
    ?_ ?_ _ _ _ h <;> intros <;> first | rfl | assumption

/-- Standalone cross-edge emission loop wrapper for zero-work `realize` composition. -/
@[expose] def emitCrossProg : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) → Memory.Prog (ℕ × ℕ)
  | env => iterate emitCrossRowStep env env.2 (0, 0)

theorem emitCrossProg_realizes :
    Realizes .exact emitCrossProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => iterationSafe emitCrossRowStep emitCrossRowSafe w d d.2 (0, 0) s)
      (fun _ _ => 0) := by
  unfold emitCrossProg
  realize [emitCrossRowStep_realizes]
  exact h

theorem initTrivProg_eq_iterate (env : (ℕ × ℕ) × ℕ) (n : ℕ) :
    initTrivProg (env, n) = iterate initTrivStep env n 0 := rfl

theorem clearLoopProg_eq_iterate (env : (ℕ × ℕ) × ℕ) (n : ℕ) :
    clearLoopProg (env, n) = iterate clearLoopRowStep env n 0 := rfl

theorem emitCrossProg_eq_iterate (env : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) :
    emitCrossProg env = iterate emitCrossRowStep env env.2 (0, 0) := rfl

end Papers.arxiv_2605_13074
