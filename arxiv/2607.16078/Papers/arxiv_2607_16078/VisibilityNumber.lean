module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Scheder, Johannes Tantow, "Solving
   Stackelberg Vertex Cover on trees using split and join", arXiv:2607.16078,
   https://arxiv.org/abs/2607.16078. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16078.FPTPad
public import Papers.arxiv_2607_16078.Instances
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Visibility Number Computation and Exactness

This module implements and verifies the polynomial-time computation of the visibility number
`treeVisibility` (Definition `def:visibility`, Section 1.2 of Dominik Scheder and Johannes Tantow,
*Solving Stackelberg Vertex Cover on trees using split and join*, `arXiv:2607.16078`):

* `fixedReach inst u` performs fixed-price BFS from `u` inside `G \ P`.
* `visiblePriceableList inst u` collects all priceable vertices adjacent to `fixedReach inst u`.
* `treeVisibilityBool inst` computes the maximum length of `visiblePriceableList inst u` over all
  fixed-price vertices `u ∉ P` in polynomial time (output in unary `encUnary`).
* `treeVisibilityBool_eq_treeVisibility` proves exact equality `treeVisibilityBool inst =
  treeVisibility inst` on every graph instance.

## Main definitions

* `Papers.arxiv_2607_16078.fixedBfsStep`, `fixedReach`, `visiblePriceableList`,
  `treeVisibilityBool`.

## Main results

* `Papers.arxiv_2607_16078.computableInPolyTime_fixedReach`,
  `computableInPolyTime_visiblePriceableList`, `computableInPolyTime_treeVisibilityBool`.
* `Papers.arxiv_2607_16078.mem_fixedReach_iff`, `mem_visiblePriceableList_iff`,
  `treeVisibilityBool_eq_treeVisibility`.
-/

public section

namespace Papers.arxiv_2607_16078

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section VisibilityNumberDefs

/-- One fixed-price BFS expansion step: append vertices in `verts \ (visited ∪ P)` adjacent to
some vertex in `visited`. -/
@[expose] def fixedBfsStep (inst : StackelbergVCTreeInstance) (verts visited : List ℕ) :
    List ℕ :=
  visited ++ verts.filter fun v =>
    !(visited.contains v) && !(inst.priceable.contains v) &&
      visited.any fun x => inst.graph.adjBool x v

/-- All fixed-price vertices reachable from `u` via fixed-price vertices (assuming `u ∉ P`). -/
@[expose] def fixedReach (inst : StackelbergVCTreeInstance) (u : ℕ) : List ℕ :=
  (fixedBfsStep inst inst.graph.distinctVertices)^[inst.graph.distinctVertices.length] [u]

/-- Distinct priceable vertices visible from a fixed-price vertex `u`. -/
@[expose] def visiblePriceableList (inst : StackelbergVCTreeInstance) (u : ℕ) : List ℕ :=
  let reach := fixedReach inst u
  inst.graph.distinctVertices.filter fun q =>
    inst.priceable.contains q && reach.any fun x => inst.graph.adjBool x q

/-- Exact visibility number computed by running fixed-price BFS from every fixed-price vertex. -/
@[expose] def treeVisibilityBool (inst : StackelbergVCTreeInstance) : ℕ :=
  (inst.graph.distinctVertices.filter fun u => !(inst.priceable.contains u)).foldl
    (fun acc u =>
      let c := (visiblePriceableList inst u).length
      if decide (acc < c) then c else acc) 0

end VisibilityNumberDefs

section VisibilityNumberPolyTime

private def encFixedBfsPar : (StackelbergVCTreeInstance × List ℕ) ↪ List Bool :=
  encPair encStackelbergVCTreeInstance (encList encNat)

private lemma pt_notV {α : Type} {enc : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => !(f x)) enc encBool :=
  (ComputableInPolyTime.ite' hf (ComputableInPolyTime.const false)
    (ComputableInPolyTime.const true)).of_enc_eq fun x => by cases f x <;> rfl

private lemma pt_andV {α : Type} {enc : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x => f x && g x) enc encBool :=
  (ComputableInPolyTime.ite' hf hg (ComputableInPolyTime.const false)).of_enc_eq fun x => by
    cases f x <;> rfl

private lemma nodup_len_le_of_subset {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  calc
    l₁.length = l₁.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ l₂.toFinset.card := Finset.card_le_card fun x hx =>
      List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
    _ ≤ l₂.length := List.toFinset_card_le l₂

private lemma pt_fixedBfsStep :
    ComputableInPolyTime
      (fun p : (StackelbergVCTreeInstance × List ℕ) × List ℕ =>
        fixedBfsStep p.1.1 p.1.2 p.2)
      (encPair encFixedBfsPar (encList encNat)) (encList encNat) := by
  let encP := encPair encFixedBfsPar (encList encNat)
  have hinst : ComputableInPolyTime
      (fun p : (StackelbergVCTreeInstance × List ℕ) × List ℕ => p.1.1)
      encP encStackelbergVCTreeInstance :=
    (ComputableInPolyTime.fst encStackelbergVCTreeInstance (encList encNat)).comp
      (ComputableInPolyTime.fst encFixedBfsPar (encList encNat))
  have hV : ComputableInPolyTime
      (fun p : (StackelbergVCTreeInstance × List ℕ) × List ℕ => p.1.2) encP (encList encNat) :=
    (ComputableInPolyTime.snd encStackelbergVCTreeInstance (encList encNat)).comp
      (ComputableInPolyTime.fst encFixedBfsPar (encList encNat))
  have hvis : ComputableInPolyTime
      (fun p : (StackelbergVCTreeInstance × List ℕ) × List ℕ => p.2) encP (encList encNat) :=
    ComputableInPolyTime.snd encFixedBfsPar (encList encNat)
  have hnotVis : ComputableInPolyTime
      (fun q : ((StackelbergVCTreeInstance × List ℕ) × List ℕ) × ℕ => !(q.1.2.contains q.2))
      (encPair encP encNat) encBool :=
    pt_notV (ComputableInPolyTime.contains (hvis.comp (ComputableInPolyTime.fst encP encNat))
      (ComputableInPolyTime.snd encP encNat))
  have hnotP : ComputableInPolyTime
      (fun q : ((StackelbergVCTreeInstance × List ℕ) × List ℕ) × ℕ =>
        !(q.1.1.1.priceable.contains q.2))
      (encPair encP encNat) encBool :=
    pt_notV (ComputableInPolyTime.contains
      (encStackelbergVCTreeInstance_priceable_polyTime
        (hinst.comp (ComputableInPolyTime.fst encP encNat)))
      (ComputableInPolyTime.snd encP encNat))
  have hany : ComputableInPolyTime
      (fun q : ((StackelbergVCTreeInstance × List ℕ) × List ℕ) × ℕ =>
        q.1.2.any fun x => q.1.1.1.graph.adjBool x q.2)
      (encPair encP encNat) encBool :=
    ComputableInPolyTime.anyWithInput
      (test := fun (q : ((StackelbergVCTreeInstance × List ℕ) × List ℕ) × ℕ) (x : ℕ) =>
        q.1.1.1.graph.adjBool x q.2)
      (hvis.comp (ComputableInPolyTime.fst encP encNat))
      (Graph.computableInPolyTime_adjBool_comp
        (encStackelbergVCTreeInstance_graph_polyTime
          (hinst.comp ((ComputableInPolyTime.fst encP encNat).comp
            (ComputableInPolyTime.fst (encPair encP encNat) encNat))))
        (ComputableInPolyTime.snd (encPair encP encNat) encNat)
        ((ComputableInPolyTime.snd encP encNat).comp
          (ComputableInPolyTime.fst (encPair encP encNat) encNat)))
  have hpred : ComputableInPolyTime
      (fun q : ((StackelbergVCTreeInstance × List ℕ) × List ℕ) × ℕ =>
        !(q.1.2.contains q.2) && !(q.1.1.1.priceable.contains q.2) &&
          q.1.2.any fun x => q.1.1.1.graph.adjBool x q.2)
      (encPair encP encNat) encBool :=
    pt_andV (pt_andV hnotVis hnotP) hany
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun p v => !(p.2.contains v) && !(p.1.1.priceable.contains v) &&
      p.2.any fun x => p.1.1.graph.adjBool x v) hV hpred
  exact ((ComputableInPolyTime.listAppend encNat).comp (hvis.prod hfilt)).of_enc_eq
    fun _ => congrArg (encList encNat) rfl

private lemma fixedBfsStep_nodup_subset {inst : StackelbergVCTreeInstance} {verts vis : List ℕ}
    {u : ℕ} (hndV : verts.Nodup) (hndVis : vis.Nodup) (hsub : ∀ v ∈ vis, v = u ∨ v ∈ verts) :
    (fixedBfsStep inst verts vis).Nodup ∧
      ∀ v ∈ fixedBfsStep inst verts vis, v = u ∨ v ∈ verts := by
  dsimp only [fixedBfsStep]
  constructor
  · rw [List.nodup_append]
    refine ⟨hndVis, hndV.filter _, fun a ha b hb hab => ?_⟩
    subst hab
    rw [List.mem_filter] at hb
    simp [ha] at hb
  · intro v hv
    rw [List.mem_append] at hv
    rcases hv with hv | hv
    · exact hsub v hv
    · exact Or.inr (List.mem_filter.mp hv).1

/-- Polynomial-time computability of `fixedReach`. -/
theorem computableInPolyTime_fixedReach :
    ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => fixedReach p.1 p.2)
      (encPair encStackelbergVCTreeInstance encNat) (encList encNat) := by
  let encIn := encPair encStackelbergVCTreeInstance encNat
  have hinst : ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => p.1)
      encIn encStackelbergVCTreeInstance :=
    ComputableInPolyTime.fst encStackelbergVCTreeInstance encNat
  have hu : ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => p.2) encIn encNat :=
    ComputableInPolyTime.snd encStackelbergVCTreeInstance encNat
  have hV : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => p.1.graph.distinctVertices)
      encIn (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp
      (encStackelbergVCTreeInstance_graph_polyTime hinst)
  have hpar : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => (p.1, p.1.graph.distinctVertices))
      encIn encFixedBfsPar := hinst.prod hV
  have hcount : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => p.1.graph.distinctVertices.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hinit : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => [p.2]) encIn (encList encNat) :=
    hu.cons' (ComputableInPolyTime.const [])
  have hpolyLen : PolyBounded (fun p => (encIn p).length)
      (fun p => (p.1.graph.distinctVertices.length + 1) *
        (2 * ((encNat p.2).length + (encList encNat p.1.graph.distinctVertices).length) + 1)) := by
    have h1 : PolyBounded (fun p => (encIn p).length)
        (fun p => p.1.graph.distinctVertices.length + 1) :=
      (hcount.polyBounded_length.mono fun p => by simp [encUnary_apply]).add (PolyBounded.const 1)
    have h2 : PolyBounded (fun p => (encIn p).length) (fun p => (encNat p.2).length) :=
      hu.polyBounded_length
    have h3 : PolyBounded (fun p => (encIn p).length)
        (fun p => (encList encNat p.1.graph.distinctVertices).length) := hV.polyBounded_length
    exact h1.mul (((PolyBounded.const 2).mul (h2.add h3)).add (PolyBounded.const 1))
  have hspec := ComputableInPolyTime.iterateWith_spec
    (par := fun p => (p.1, p.1.graph.distinctVertices))
    (count := fun p => p.1.graph.distinctVertices.length)
    (init := fun p => [p.2])
    (step := fun par vis => fixedBfsStep par.1 par.2 vis)
    hpar hcount hinit pt_fixedBfsStep
    (invariant := fun p _ vis =>
      vis.Nodup ∧ ∀ v ∈ vis, v = p.2 ∨ v ∈ p.1.graph.distinctVertices)
    (fun _ => ⟨List.nodup_singleton _, fun v hv => Or.inl (List.mem_singleton.mp hv)⟩)
    (fun p _ _ _ h => fixedBfsStep_nodup_subset p.1.graph.nodup_distinctVertices h.1 h.2)
    hpolyLen
    (fun p _ vis _ ⟨hnd, hsub⟩ => by
      have hsub' : ∀ v ∈ vis, v ∈ p.2 :: p.1.graph.distinctVertices := fun v hv => by
        rcases hsub v hv with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ hmem
      have hlen : vis.length ≤ p.1.graph.distinctVertices.length + 1 := by
        simpa using nodup_len_le_of_subset hnd hsub'
      have helem : ∀ v ∈ vis,
          (encNat v).length ≤ (encNat p.2).length +
            (encList encNat p.1.graph.distinctVertices).length := fun v hv => by
        rcases hsub v hv with rfl | hmem
        · omega
        · have := SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat)
            p.1.graph.distinctVertices v hmem
          omega
      exact (length_encList_le encNat vis helem).trans (Nat.mul_le_mul_right _ hlen))
  exact hspec.1.of_enc_eq fun _ => congrArg (encList encNat) rfl

/-- Polynomial-time computability of `visiblePriceableList`. -/
theorem computableInPolyTime_visiblePriceableList :
    ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => visiblePriceableList p.1 p.2)
      (encPair encStackelbergVCTreeInstance encNat) (encList encNat) := by
  let encIn := encPair encStackelbergVCTreeInstance encNat
  have hinst : ComputableInPolyTime (fun p : StackelbergVCTreeInstance × ℕ => p.1)
      encIn encStackelbergVCTreeInstance :=
    ComputableInPolyTime.fst encStackelbergVCTreeInstance encNat
  have hreach := computableInPolyTime_fixedReach
  have hpar : ComputableInPolyTime
      (fun p : StackelbergVCTreeInstance × ℕ => (p.1, fixedReach p.1 p.2))
      encIn encFixedBfsPar := hinst.prod hreach
  have hfilt : ComputableInPolyTime
      (fun r : (StackelbergVCTreeInstance × List ℕ) =>
        r.1.graph.distinctVertices.filter fun q =>
          r.1.priceable.contains q && r.2.any fun x => r.1.graph.adjBool x q)
      encFixedBfsPar (encList encNat) := by
    have hinstR : ComputableInPolyTime
        (fun r : StackelbergVCTreeInstance × List ℕ => r.1)
        encFixedBfsPar encStackelbergVCTreeInstance :=
      ComputableInPolyTime.fst encStackelbergVCTreeInstance (encList encNat)
    have hreachR : ComputableInPolyTime
        (fun r : StackelbergVCTreeInstance × List ℕ => r.2) encFixedBfsPar (encList encNat) :=
      ComputableInPolyTime.snd encStackelbergVCTreeInstance (encList encNat)
    have hDVR := Graph.computableInPolyTime_distinctVertices.comp
      (encStackelbergVCTreeInstance_graph_polyTime hinstR)
    have htest : ComputableInPolyTime
        (fun q : (StackelbergVCTreeInstance × List ℕ) × ℕ =>
          q.1.1.priceable.contains q.2 && q.1.2.any fun x => q.1.1.graph.adjBool x q.2)
        (encPair encFixedBfsPar encNat) encBool :=
      pt_andV
        (ComputableInPolyTime.contains
          (encStackelbergVCTreeInstance_priceable_polyTime
            (hinstR.comp (ComputableInPolyTime.fst encFixedBfsPar encNat)))
          (ComputableInPolyTime.snd encFixedBfsPar encNat))
        (ComputableInPolyTime.anyWithInput
          (test := fun (q : (StackelbergVCTreeInstance × List ℕ) × ℕ) (x : ℕ) =>
            q.1.1.graph.adjBool x q.2)
          (hreachR.comp (ComputableInPolyTime.fst encFixedBfsPar encNat))
          (Graph.computableInPolyTime_adjBool_comp
            (encStackelbergVCTreeInstance_graph_polyTime
              (hinstR.comp ((ComputableInPolyTime.fst encFixedBfsPar encNat).comp
                (ComputableInPolyTime.fst (encPair encFixedBfsPar encNat) encNat))))
            (ComputableInPolyTime.snd (encPair encFixedBfsPar encNat) encNat)
            ((ComputableInPolyTime.snd encFixedBfsPar encNat).comp
              (ComputableInPolyTime.fst (encPair encFixedBfsPar encNat) encNat))))
    exact ComputableInPolyTime.filterWithInput
      (test := fun r q => r.1.priceable.contains q && r.2.any fun x => r.1.graph.adjBool x q)
      hDVR htest
  exact (hfilt.comp hpar).of_enc_eq fun _ => congrArg (encList encNat) rfl

private def encVisMaxPar : (StackelbergVCTreeInstance × ℕ) ↪ List Bool :=
  encPair encStackelbergVCTreeInstance encUnary

private def visMaxStep (inst : StackelbergVCTreeInstance) (acc u : ℕ) : ℕ :=
  let c := (visiblePriceableList inst u).length
  if decide (acc < c) then c else acc

private lemma pt_visMaxStep :
    ComputableInPolyTime
      (fun q : (StackelbergVCTreeInstance × ℕ) × ℕ => visMaxStep q.1.1 q.1.2 q.2)
      (encPair encVisMaxPar encNat) encUnary := by
  let encQ := encPair encVisMaxPar encNat
  have hinst : ComputableInPolyTime (fun q : (StackelbergVCTreeInstance × ℕ) × ℕ => q.1.1)
      encQ encStackelbergVCTreeInstance :=
    (ComputableInPolyTime.fst encStackelbergVCTreeInstance encUnary).comp
      (ComputableInPolyTime.fst encVisMaxPar encNat)
  have hacc : ComputableInPolyTime (fun q : (StackelbergVCTreeInstance × ℕ) × ℕ => q.1.2)
      encQ encUnary :=
    (ComputableInPolyTime.snd encStackelbergVCTreeInstance encUnary).comp
      (ComputableInPolyTime.fst encVisMaxPar encNat)
  have hu : ComputableInPolyTime (fun q : (StackelbergVCTreeInstance × ℕ) × ℕ => q.2)
      encQ encNat :=
    ComputableInPolyTime.snd encVisMaxPar encNat
  have hcur : ComputableInPolyTime
      (fun q : (StackelbergVCTreeInstance × ℕ) × ℕ => (visiblePriceableList q.1.1 q.2).length)
      encQ encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (computableInPolyTime_visiblePriceableList.comp (hinst.prod hu))
  exact (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hacc hcur) hcur hacc).of_enc_eq
    fun _ => congrArg encUnary rfl

/-- Polynomial-time computability of `treeVisibilityBool` (output in `encUnary`). -/
theorem computableInPolyTime_treeVisibilityBool :
    ComputableInPolyTime treeVisibilityBool encStackelbergVCTreeInstance encUnary := by
  have hid : ComputableInPolyTime (fun inst : StackelbergVCTreeInstance => inst)
      encStackelbergVCTreeInstance encStackelbergVCTreeInstance :=
    ComputableInPolyTime.id' (encIn := encStackelbergVCTreeInstance)
  have hDV := Graph.computableInPolyTime_distinctVertices.comp
    (encStackelbergVCTreeInstance_graph_polyTime hid)
  have hfixed : ComputableInPolyTime
      (fun inst : StackelbergVCTreeInstance =>
        inst.graph.distinctVertices.filter fun u => !(inst.priceable.contains u))
      encStackelbergVCTreeInstance (encList encNat) :=
    ComputableInPolyTime.filterWithInput
      (test := fun inst u => !(inst.priceable.contains u)) hDV
      (pt_notV (ComputableInPolyTime.contains
        (encStackelbergVCTreeInstance_priceable_polyTime
          (ComputableInPolyTime.fst encStackelbergVCTreeInstance encNat))
        (ComputableInPolyTime.snd encStackelbergVCTreeInstance encNat)))
  have hbound : PolyBounded (fun inst => (encStackelbergVCTreeInstance inst).length)
      (fun inst => inst.graph.distinctVertices.length) :=
    ((ComputableInPolyTime.length_list encNat).comp hDV).polyBounded_length.mono
      fun inst => by simp [encUnary_apply]
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encStackelbergVCTreeInstance) (encP := encStackelbergVCTreeInstance)
    (encB := encUnary) (encA := encNat) (encL := encList encNat)
    (par := id)
    (list := fun inst => inst.graph.distinctVertices.filter fun u => !(inst.priceable.contains u))
    (init := fun _ => 0)
    (step := visMaxStep)
    hid hfixed (ComputableInPolyTime.const 0) pt_visMaxStep
    (invariant := fun inst _ acc => acc ≤ inst.graph.distinctVertices.length)
    (fun _ => Nat.zero_le _)
    (fun inst _ acc u _ hinv => by
      dsimp only [visMaxStep, id]
      have hlen : (visiblePriceableList inst u).length ≤ inst.graph.distinctVertices.length :=
        List.length_filter_le _ _
      split_ifs <;> omega)
    hbound
    (fun _ _ _ _ hinv => by simpa [encUnary_apply] using hinv)
  exact hfold.1.of_enc_eq fun _ => congrArg encUnary rfl

end VisibilityNumberPolyTime

section VisibilityNumberExactness

private lemma mem_fixedBfsIter_mono {inst : StackelbergVCTreeInstance} {u v : ℕ} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂)
    (hv : v ∈ (fixedBfsStep inst inst.graph.distinctVertices)^[k₁] [u]) :
    v ∈ (fixedBfsStep inst inst.graph.distinctVertices)^[k₂] [u] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using hv
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    dsimp only [fixedBfsStep]
    exact List.mem_append_left _ ih

private lemma fixedBfsIter_spec (inst : StackelbergVCTreeInstance) {u : ℕ}
    (hu : u ∈ inst.graph.vertices) (huNotP : u ∉ inst.priceable) :
    ∀ k v, v ∈ (fixedBfsStep inst inst.graph.distinctVertices)^[k] [u] →
      ∃ (hv : v ∈ inst.graph.vertices)
        (p : inst.graph.induced.Walk ⟨u, hu⟩ ⟨v, hv⟩),
        ∀ x ∈ p.support, x.1 ∉ inst.priceable := by
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hv
    subst hv
    exact ⟨hu, Walk.nil, fun x hx => by
      simp only [Walk.support_nil, List.mem_singleton] at hx
      rw [hx]; exact huNotP⟩
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    dsimp only [fixedBfsStep] at hv
    rw [List.mem_append] at hv
    rcases hv with hprev | hnew
    · exact ih v hprev
    · rw [List.mem_filter] at hnew
      have hvVert : v ∈ inst.graph.vertices := Graph.mem_distinctVertices.mp hnew.1
      have hcond := hnew.2
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
        Graph.adjBool_eq_true_iff] at hcond
      obtain ⟨⟨_, hvNotP⟩, x, hxPrev, hxv⟩ := hcond
      have hvNotP' : v ∉ inst.priceable := by
        intro hm; rw [List.contains_iff_mem.mpr hm] at hvNotP; exact Bool.false_ne_true hvNotP.symm
      obtain ⟨hxVert, p, hp⟩ := ih x hxPrev
      refine ⟨hvVert, p.concat (Graph.induced_adj.mpr hxv), fun y hy => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hp y hy
      · exact hvNotP'

private lemma mem_fixedBfsIter_of_revWalk {inst : StackelbergVCTreeInstance} :
    ∀ {v w : {x // x ∈ inst.graph.vertices}} (r : inst.graph.induced.Walk v w),
      (∀ x ∈ r.support, x.1 ∉ inst.priceable) →
      v.1 ∈ (fixedBfsStep inst inst.graph.distinctVertices)^[r.length] [w.1] := by
  intro v w r
  induction r with
  | nil => intro _; simp
  | @cons y x w hyx rest ih =>
    intro hr
    have hrest : ∀ z ∈ rest.support, z.1 ∉ inst.priceable := fun z hz =>
      hr z (List.mem_cons_of_mem _ hz)
    have hyNotP : y.1 ∉ inst.priceable := hr y List.mem_cons_self
    have hxIn := ih hrest
    rw [Walk.length_cons, Function.iterate_succ_apply']
    dsimp only [fixedBfsStep]
    by_cases hyIn : y.1 ∈ (fixedBfsStep inst inst.graph.distinctVertices)^[rest.length] [w.1]
    · exact List.mem_append_left _ hyIn
    · apply List.mem_append_right
      rw [List.mem_filter]
      refine ⟨Graph.mem_distinctVertices.mpr y.2, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
        Graph.adjBool_eq_true_iff]
      refine ⟨⟨?_, ?_⟩, x.1, hxIn, Graph.induced_adj.mp hyx.symm⟩
      · exact Bool.eq_false_iff.mpr fun h => hyIn (List.contains_iff_mem.mp h)
      · exact Bool.eq_false_iff.mpr fun h => hyNotP (List.contains_iff_mem.mp h)

private lemma mem_fixedBfsIter_of_walk {inst : StackelbergVCTreeInstance}
    {u v : {x // x ∈ inst.graph.vertices}}
    (p : inst.graph.induced.Walk u v) (hp : ∀ x ∈ p.support, x.1 ∉ inst.priceable) :
    v.1 ∈ (fixedBfsStep inst inst.graph.distinctVertices)^[p.length] [u.1] := by
  have hrev := mem_fixedBfsIter_of_revWalk p.reverse (fun x hx => by
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact hp x hx)
  simpa only [Walk.length_reverse] using hrev

/-- Exact walk characterization of `fixedReach inst u` for any fixed-price vertex `u ∈ V \ P`. -/
theorem mem_fixedReach_iff (inst : StackelbergVCTreeInstance) {u : ℕ}
    (hu : u ∈ inst.graph.vertices) (huNotP : u ∉ inst.priceable) (v : ℕ) :
    v ∈ fixedReach inst u ↔
      ∃ (hv : v ∈ inst.graph.vertices) (p : inst.graph.induced.Walk ⟨u, hu⟩ ⟨v, hv⟩),
        ∀ x ∈ p.support, x.1 ∉ inst.priceable := by
  constructor
  · exact fixedBfsIter_spec inst hu huNotP _ v
  · rintro ⟨hv, p, hp⟩
    let q := p.toPath
    have hqNotP : ∀ x ∈ q.1.support, x.1 ∉ inst.priceable := fun x hx =>
      hp x (Walk.support_toPath_subset_support p hx)
    have hqLen : q.1.length ≤ inst.graph.distinctVertices.length := by
      have hcard : q.1.support.length ≤ Fintype.card {x // x ∈ inst.graph.vertices} :=
        q.2.support_nodup.length_le_card
      rw [Walk.length_support, Graph.card_vertexSubtype, ← Graph.length_distinctVertices] at hcard
      omega
    exact mem_fixedBfsIter_mono hqLen (mem_fixedBfsIter_of_walk q.1 hqNotP)

theorem nodup_fixedReach (inst : StackelbergVCTreeInstance) (u : ℕ) :
    (fixedReach inst u).Nodup := by
  have h : ∀ k, ((fixedBfsStep inst inst.graph.distinctVertices)^[k] [u]).Nodup ∧
      ∀ v ∈ (fixedBfsStep inst inst.graph.distinctVertices)^[k] [u],
        v = u ∨ v ∈ inst.graph.distinctVertices := by
    intro k
    induction k with
    | zero => exact ⟨List.nodup_singleton u, fun v hv => Or.inl (List.mem_singleton.mp hv)⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact fixedBfsStep_nodup_subset inst.graph.nodup_distinctVertices ih.1 ih.2
  exact (h _).1

theorem nodup_visiblePriceableList (inst : StackelbergVCTreeInstance) (u : ℕ) :
    (visiblePriceableList inst u).Nodup :=
  inst.graph.nodup_distinctVertices.filter _

/-- Exact characterization of `visiblePriceableList inst u` for any fixed-price vertex `u ∉ P`. -/
theorem mem_visiblePriceableList_iff (inst : StackelbergVCTreeInstance) {u : ℕ}
    (hu : u ∈ inst.graph.vertices) (huNotP : u ∉ inst.priceable) (q : ℕ) :
    q ∈ visiblePriceableList inst u ↔
      ∃ hq : q ∈ inst.graph.vertices,
        ⟨q, hq⟩ ∈ visiblePriceable inst.graph.induced inst.toPriceable ⟨u, hu⟩ := by
  dsimp only [visiblePriceableList]
  rw [List.mem_filter]
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨hqD, hqP, x, hxReach, hxq⟩
    have hqV : q ∈ inst.graph.vertices := Graph.mem_distinctVertices.mp hqD
    refine ⟨hqV, mem_visiblePriceable.mpr
      ⟨(StackelbergVCTreeInstance.mem_toPriceable inst _).mpr hqP, ?_⟩⟩
    obtain ⟨hxV, p, hp⟩ := (mem_fixedReach_iff inst hu huNotP x).mp hxReach
    have hxq' : inst.graph.induced.Adj ⟨x, hxV⟩ ⟨q, hqV⟩ := Graph.induced_adj.mpr hxq
    let w := p.concat hxq'
    let path := w.toPath
    rw [canSee_iff]
    refine ⟨path.1, path.2, fun y hy _ hyq hyP => ?_⟩
    have hyW : y ∈ w.support := Walk.support_toPath_subset_support w hy
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hyW
    rcases hyW with hyP' | rfl
    · exact hp y hyP' ((StackelbergVCTreeInstance.mem_toPriceable inst y).mp hyP)
    · exact hyq rfl
  · rintro ⟨hqV, hvis⟩
    rw [mem_visiblePriceable, canSee_iff] at hvis
    obtain ⟨hqP, p, hpPath, hpInt⟩ := hvis
    have hqP' : q ∈ inst.priceable := (StackelbergVCTreeInstance.mem_toPriceable inst _).mp hqP
    have hne : (⟨q, hqV⟩ : {x // x ∈ inst.graph.vertices}) ≠ ⟨u, hu⟩ := by
      intro hEq
      have : q = u := congrArg Subtype.val hEq
      exact huNotP (this ▸ hqP')
    cases hrev : p.reverse with
    | nil => exact absurd rfl hne
    | @cons _ x _ hqx rest =>
      have hrevPath : (Walk.cons hqx rest).IsPath := hrev ▸ hpPath.reverse
      have hqNotRest : (⟨q, hqV⟩ : {z // z ∈ inst.graph.vertices}) ∉ rest.support :=
        (Walk.cons_isPath_iff hqx rest).mp hrevPath |>.2
      have hrestNotP : ∀ y ∈ rest.reverse.support, y.1 ∉ inst.priceable := by
        intro y hy hyP
        rw [Walk.support_reverse, List.mem_reverse] at hy
        have hyInP : y ∈ p.support := by
          have : y ∈ p.reverse.support := by rw [hrev]; exact List.mem_cons_of_mem _ hy
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have hyNeQ : y ≠ ⟨q, hqV⟩ := fun h => hqNotRest (h ▸ hy)
        by_cases hyU : y = ⟨u, hu⟩
        · rw [hyU] at hyP
          exact huNotP hyP
        · exact hpInt y hyInP hyU hyNeQ
            ((StackelbergVCTreeInstance.mem_toPriceable inst y).mpr hyP)
      have hxReach : x.1 ∈ fixedReach inst u :=
        (mem_fixedReach_iff inst hu huNotP x.1).mpr ⟨x.2, rest.reverse, hrestNotP⟩
      exact ⟨Graph.mem_distinctVertices.mpr hqV, hqP', x.1, hxReach,
        Graph.induced_adj.mp hqx.symm⟩

theorem length_visiblePriceableList_eq (inst : StackelbergVCTreeInstance) {u : ℕ}
    (hu : u ∈ inst.graph.vertices) (huNotP : u ∉ inst.priceable) :
    (visiblePriceableList inst u).length =
      (visiblePriceable inst.graph.induced inst.toPriceable ⟨u, hu⟩).card := by
  rw [← List.toFinset_card_of_nodup (nodup_visiblePriceableList inst u)]
  refine Finset.card_bij (fun (q : ℕ) (hq : q ∈ (visiblePriceableList inst u).toFinset) =>
      ⟨q, ((mem_visiblePriceableList_iff inst hu huNotP q).mp (List.mem_toFinset.mp hq)).1⟩)
    (fun q hq => ((mem_visiblePriceableList_iff inst hu huNotP q).mp (List.mem_toFinset.mp hq)).2)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun v hv => ⟨v.1, List.mem_toFinset.mpr
      ((mem_visiblePriceableList_iff inst hu huNotP v.1).mpr ⟨v.2, hv⟩), Subtype.ext rfl⟩)

/-- **Exactness of `treeVisibilityBool`**: on every instance `inst`, `treeVisibilityBool inst`
equals the mathematical visibility number `treeVisibility inst`. -/
theorem treeVisibilityBool_eq_treeVisibility (inst : StackelbergVCTreeInstance) :
    treeVisibilityBool inst = treeVisibility inst := by
  dsimp only [treeVisibilityBool]
  rw [treeVisibility_eq]
  have hfoldMax : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc u =>
        let c := (visiblePriceableList inst u).length
        if decide (acc < c) then c else acc) init =
      max init (l.toFinset.sup fun u => (visiblePriceableList inst u).length) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      rw [List.foldl_cons, ih, List.toFinset_cons, Finset.sup_insert]
      have hstep : (if decide (init < (visiblePriceableList inst a).length) then
          (visiblePriceableList inst a).length else init) =
          max init (visiblePriceableList inst a).length := by
        by_cases h : init < (visiblePriceableList inst a).length
        · simp [h, le_of_lt h]
        · simp [h, Nat.le_of_not_lt h]
      rw [hstep, max_assoc]
  rw [hfoldMax, Nat.zero_max]
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro u hu
    rw [List.mem_toFinset, List.mem_filter] at hu
    have huV : u ∈ inst.graph.vertices := Graph.mem_distinctVertices.mp hu.1
    have huNotP : u ∉ inst.priceable := by simpa using hu.2
    rw [length_visiblePriceableList_eq inst huV huNotP]
    exact card_visiblePriceable_le_visibilityNum inst.graph.induced inst.toPriceable
      fun h => huNotP ((StackelbergVCTreeInstance.mem_toPriceable inst _).mp h)
  · rw [visibilityNum_le_iff]
    intro v hvNotP
    have hvNotP' : v.1 ∉ inst.priceable := fun h =>
      hvNotP ((StackelbergVCTreeInstance.mem_toPriceable inst v).mpr h)
    rw [← length_visiblePriceableList_eq inst v.2 hvNotP']
    refine Finset.le_sup (f := fun u => (visiblePriceableList inst u).length) ?_
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨Graph.mem_distinctVertices.mpr v.2, by simpa using hvNotP'⟩

end VisibilityNumberExactness

end Papers.arxiv_2607_16078
