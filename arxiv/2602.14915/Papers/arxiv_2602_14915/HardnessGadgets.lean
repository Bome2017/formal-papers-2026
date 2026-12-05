module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Probability.StatisticalDistance
public import Papers.arxiv_2602_14915.DagGadget
public import Papers.arxiv_2602_14915.GraphClasses
public import Papers.arxiv_2602_14915.Ising
public import Papers.arxiv_2602_14915.StarGadget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import Papers.arxiv_2602_14915.Mixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-time gadget graph builders and isomorphism transport

This module provides the universal interaction parameter `hardnessMu = 2 ^ 3067`, spin decoding
`decodeSpins`, isomorphism invariance of Ising partition functions and Gibbs PMFs, and executable
polynomial-time builders `buildStarGraph` and `buildDagGraph` with certified graph isomorphisms to
`starGraph` and `dagGraph`.
-/

public section

open Finset SimpleGraph Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Papers.arxiv_2602_14915

/-! ### Universal interaction parameter `μ₀ = 2 ^ 3067` and spin decoding -/

/-- Universal interaction parameter `μ₀ = 2 ^ 3067 > 1` for Theorem 3 and Corollary 5. -/
@[irreducible] noncomputable def hardnessMu : ℝ := (2 : ℝ) ^ 3067

/-- Definitional equation for `hardnessMu`. -/
theorem hardnessMu_eq : hardnessMu = (2 : ℝ) ^ 3067 := by
  unfold hardnessMu
  rfl

theorem one_lt_hardnessMu : 1 < hardnessMu := by
  unfold hardnessMu
  exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by norm_num)

theorem one_le_hardnessMu : 1 ≤ hardnessMu := one_lt_hardnessMu.le

theorem hardnessMu_pos : 0 < hardnessMu := zero_lt_one.trans one_lt_hardnessMu

/-- Decode a bitstring `bits : List Bool` into a spin configuration on the declared vertices of
`H : Cslib.Complexity.Graph`, assigning to vertex `u` the bit at position `H.vertices.idxOf u.1`
(defaulting to `false`). -/
@[expose] def decodeSpins (H : Cslib.Complexity.Graph) (bits : List Bool)
    (u : {v // v ∈ H.vertices}) : Bool :=
  bits.getD (H.vertices.idxOf u.1) false

/-- Definitional equation for `decodeSpins`. -/
theorem decodeSpins_eq (H : Cslib.Complexity.Graph) (bits : List Bool)
    (u : {v // v ∈ H.vertices}) :
    decodeSpins H bits u = bits.getD (H.vertices.idxOf u.1) false := rfl

/-! ### Isomorphism invariance of Ising partition functions, Gibbs PMFs, and graph classes -/

section IsoTransport

private theorem cutSize_congr {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (σ : W → Bool) :
    cutSize G (σ ∘ e) = cutSize H σ := by
  classical
  rw [cutSize_eq, cutSize_eq]
  refine Finset.card_bij (fun s _ => Sym2.map e s) ?_ ?_ ?_
  · intro s hs
    refine Sym2.ind (fun u v => ?_) s hs
    intro huv
    rw [mem_cutEdges_mk] at huv
    change s(e u, e v) ∈ cutEdges H σ
    rw [mem_cutEdges_mk]
    exact ⟨e.map_rel_iff.2 huv.1, huv.2⟩
  · intro s₁ _ s₂ _ h
    exact (Sym2.map.injective e.injective) h
  · intro s hs
    refine Sym2.ind (fun u v => ?_) s hs
    intro huv
    rw [mem_cutEdges_mk] at huv
    refine ⟨s(e.symm u, e.symm v), ?_, by simp⟩
    rw [mem_cutEdges_mk]
    exact ⟨e.symm.map_rel_iff.2 huv.1, by simp [huv.2]⟩

theorem isingPartition_congr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (μ : ℝ) :
    isingPartition G μ = isingPartition H μ := by
  simp only [isingPartition_eq, isingWeight_eq]
  let eqv : (W → Bool) ≃ (V → Bool) := Equiv.arrowCongr e.toEquiv.symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp eqv]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hfn : eqv σ = σ ∘ e := by ext v; rfl
  rw [hfn, cutSize_congr e σ]

theorem gibbsPMF_congr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {μ : ℝ} (hμ : 0 < μ)
    (σ : W → Bool) :
    gibbsPMF G hμ (σ ∘ e) = gibbsPMF H hμ σ := by
  rw [gibbsPMF_apply, gibbsPMF_apply, isingPartition_congr e μ, isingWeight_eq, isingWeight_eq,
    cutSize_congr e σ]

theorem isSubgraphOfLineGraphMaxDeg_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ}
    (hH : IsSubgraphOfLineGraphMaxDeg H d) :
    IsSubgraphOfLineGraphMaxDeg G d := by
  classical
  rcases hH with ⟨L, instL, hHL, hLine, hdeg⟩
  let L' : SimpleGraph V := L.comap e
  refine ⟨L', inferInstance, ?_, ?_, ?_⟩
  · intro u v huv
    exact hHL (e.map_rel_iff.2 huv)
  · let eL : L' ≃g L :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact IsLineGraph.of_iso eL hLine
  · intro v
    have hd : L'.degree v = L.degree (e v) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw
        exact (SimpleGraph.mem_neighborFinset L (e v) (e w)).2
          ((SimpleGraph.mem_neighborFinset L' v w).1 hw)
      · intro w₁ _ w₂ _ h; exact e.injective h
      · intro w hw
        refine ⟨e.symm w, (SimpleGraph.mem_neighborFinset L' v (e.symm w)).2 ?_,
          e.apply_symm_apply w⟩
        change L.Adj (e v) (e (e.symm w))
        rw [e.apply_symm_apply]
        exact (SimpleGraph.mem_neighborFinset L (e v) w).1 hw
    rw [hd]
    exact hdeg (e v)

theorem dag_gap_ineq_0997 {n C c : ℕ} {μ : ℝ} (hn : 10 ≤ n) (hCn : n ≤ C)
    (hc : 1000 * c ≤ 997 * C) (hμ : (2 : ℝ) ^ 3067 ≤ μ) :
    (2 : ℝ) ^ (6 * n + 2) * μ ^ (9 * n + c) ≤ μ ^ (9 * n + C) := by
  have h1 : 3 * n ≤ 1000 * (C - c) := by omega
  have h2 : 1000 * (6 * n + 2) ≤ 3067 * (3 * n) := by omega
  have h3 : 6 * n + 2 ≤ 3067 * (C - c) := by
    have : 1000 * (6 * n + 2) ≤ 3067 * (1000 * (C - c)) :=
      h2.trans (Nat.mul_le_mul_left 3067 h1)
    omega
  have hcC : c ≤ C := by omega
  have hμ0 : (0 : ℝ) ≤ μ := (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 3067).trans hμ
  calc (2 : ℝ) ^ (6 * n + 2) * μ ^ (9 * n + c)
      ≤ (2 : ℝ) ^ (3067 * (C - c)) * μ ^ (9 * n + c) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h3) (pow_nonneg hμ0 _)
    _ = ((2 : ℝ) ^ 3067) ^ (C - c) * μ ^ (9 * n + c) := by rw [pow_mul]
    _ ≤ μ ^ (C - c) * μ ^ (9 * n + c) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hμ _) (pow_nonneg hμ0 _)
    _ = μ ^ (9 * n + C) := by rw [← pow_add, show C - c + (9 * n + c) = 9 * n + C by omega]

end IsoTransport

/-! ### Executable polynomial-time constructions of `G*` and `G†` -/

section Builders

/-- Terminal vertices `T_v` for vertex `v = G.vertices[i]` in `buildStarGraph G`. -/
@[expose] def starTermVerts (G : Cslib.Complexity.Graph) (u i : ℕ) : List ℕ :=
  (G.vertices.zipIdx.filter fun q => G.adjBool u q.1).map
    fun q => i * (G.vertices.length + 6) + q.2

/-- Clique vertices `A_v` for vertex index `i` in `buildStarGraph G`. -/
@[expose] def starAVerts (n i : ℕ) : List ℕ :=
  (List.range 3).map fun k => i * (n + 6) + n + k

/-- Clique vertices `B_v` for vertex index `i` in `buildStarGraph G`. -/
@[expose] def starBVerts (n i : ℕ) : List ℕ :=
  (List.range 3).map fun k => i * (n + 6) + n + 3 + k

/-- Executable polynomial-time construction of the quasi-line gadget graph `G*` from `G`. -/
@[expose] def buildStarGraph (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let n := G.vertices.length
  let vs := G.vertices.zipIdx
  let verts := vs.flatMap fun p =>
    starTermVerts G p.1 p.2 ++ starAVerts n p.2 ++ starBVerts n p.2
  let taEdges := vs.flatMap fun p =>
    let ta := starTermVerts G p.1 p.2 ++ starAVerts n p.2
    ta.flatMap fun x => ta.map fun y => (x, y)
  let abEdges := vs.flatMap fun p =>
    let ab := starAVerts n p.2 ++ starBVerts n p.2
    ab.flatMap fun x => ab.map fun y => (x, y)
  let extEdges := vs.flatMap fun p =>
    (vs.filter fun q => G.adjBool p.1 q.1).map fun q =>
      (p.2 * (n + 6) + q.2, q.2 * (n + 6) + p.2)
  ⟨verts, taEdges ++ abEdges ++ extEdges⟩

/-- Terminal vertices `T_v` for vertex `v = G.vertices[i]` in `buildDagGraph G`. -/
@[expose] def dagTermVerts (G : Cslib.Complexity.Graph) (u i : ℕ) : List ℕ :=
  (G.vertices.zipIdx.filter fun q => G.adjBool u q.1).map
    fun q => i * (G.vertices.length + 3) + q.2

/-- Bipartite vertices `A_v` for vertex index `i` in `buildDagGraph G`. -/
@[expose] def dagAVerts (n i : ℕ) : List ℕ :=
  (List.range 3).map fun k => i * (n + 3) + n + k

/-- Executable polynomial-time construction of the line-graph-subgraph gadget `G†` from `G`. -/
@[expose] def buildDagGraph (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let n := G.vertices.length
  let vs := G.vertices.zipIdx
  let verts := vs.flatMap fun p => dagTermVerts G p.1 p.2 ++ dagAVerts n p.2
  let intEdges := vs.flatMap fun p =>
    (dagTermVerts G p.1 p.2).flatMap fun x => (dagAVerts n p.2).map fun y => (x, y)
  let extEdges := vs.flatMap fun p =>
    (vs.filter fun q => G.adjBool p.1 q.1).map fun q =>
      (p.2 * (n + 3) + q.2, q.2 * (n + 3) + p.2)
  ⟨verts, intEdges ++ extEdges⟩

/-! #### Polynomial-time computability of `buildStarGraph` and `buildDagGraph` -/

private theorem computableInPolyTime_starTermVerts {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Cslib.Complexity.Graph} {u i : γ → ℕ}
    (hg : ComputableInPolyTime g encIn Cslib.Complexity.encGraph)
    (hu : ComputableInPolyTime u encIn encNat)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => starTermVerts (g x) (u x) (i x)) encIn (encList encNat) := by
  unfold starTermVerts
  have hzip : ComputableInPolyTime (fun x => (g x).vertices.zipIdx) encIn
      (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp
      (Cslib.Complexity.encGraph_vertices_polyTime hg)
  have hfilt : ComputableInPolyTime
      (fun x => (g x).vertices.zipIdx.filter fun q => (g x).adjBool (u x) q.1)
      encIn (encList (encPair encNat encUnary)) :=
    ComputableInPolyTime.filterWithInput hzip
      (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp
        (hg.comp (ComputableInPolyTime.fst _ _))
        (hu.comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _)))
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hlen : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (g p.1).vertices.length)
      (encPair encIn (encPair encNat encUnary)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.encGraph_vertices_polyTime (hg.comp (ComputableInPolyTime.fst _ _)))
  have hi' : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => i p.1)
      (encPair encIn (encPair encNat encUnary)) encUnary :=
    hi.comp (ComputableInPolyTime.fst _ _)
  have hq2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.2)
      (encPair encIn (encPair encNat encUnary)) encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _)
  have hval : ComputableInPolyTime
      (fun p : γ × (ℕ × ℕ) => i p.1 * ((g p.1).vertices.length + 6) + p.2.2)
      (encPair encIn (encPair encNat encUnary)) encUnary := by
    fun_prop
  exact ComputableInPolyTime.unary_to_binary.comp hval

private theorem computableInPolyTime_offsetRange3 {γ : Type} {encIn : γ ↪ List Bool}
    {n i : γ → ℕ} (stride off : ℕ)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime
      (fun x => (List.range 3).map fun k => i x * (n x + stride) + n x + off + k)
      encIn (encList encNat) := by
  refine ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.const (List.range 3)) ?_
  have hval : ComputableInPolyTime
      (fun p : γ × ℕ => i p.1 * (n p.1 + stride) + n p.1 + off + p.2)
      (encPair encIn encUnary) encUnary := by
    have hn' := hn.comp (ComputableInPolyTime.fst encIn encUnary)
    have hi' := hi.comp (ComputableInPolyTime.fst encIn encUnary)
    have hk := ComputableInPolyTime.snd encIn encUnary
    fun_prop
  exact ComputableInPolyTime.unary_to_binary.comp hval

private theorem computableInPolyTime_starAVerts {γ : Type} {encIn : γ ↪ List Bool}
    {n i : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => starAVerts (n x) (i x)) encIn (encList encNat) :=
  computableInPolyTime_offsetRange3 6 0 hn hi

private theorem computableInPolyTime_starBVerts {γ : Type} {encIn : γ ↪ List Bool}
    {n i : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => starBVerts (n x) (i x)) encIn (encList encNat) :=
  computableInPolyTime_offsetRange3 6 3 hn hi

theorem computableInPolyTime_buildStarGraph :
    ComputableInPolyTime buildStarGraph
      Cslib.Complexity.encGraph Cslib.Complexity.encGraph := by
  unfold buildStarGraph
  let encG := Cslib.Complexity.encGraph
  let encP := encPair encNat encUnary
  have hzip : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.vertices.zipIdx)
      encG (encList encP) :=
    (ComputableInPolyTime.zipIdx encNat).comp
      (Cslib.Complexity.encGraph_vertices_polyTime ComputableInPolyTime.id')
  have hlenG : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => p.1.vertices.length)
      (encPair encG encP) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.encGraph_vertices_polyTime (ComputableInPolyTime.fst _ _))
  have hT : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => starTermVerts p.1 p.2.1 p.2.2)
      (encPair encG encP) (encList encNat) :=
    computableInPolyTime_starTermVerts (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _))
  have hA : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => starAVerts p.1.vertices.length p.2.2)
      (encPair encG encP) (encList encNat) :=
    computableInPolyTime_starAVerts hlenG
      ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _))
  have hB : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => starBVerts p.1.vertices.length p.2.2)
      (encPair encG encP) (encList encNat) :=
    computableInPolyTime_starBVerts hlenG
      ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _))
  have hTA : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) =>
        starTermVerts p.1 p.2.1 p.2.2 ++ starAVerts p.1.vertices.length p.2.2)
      (encPair encG encP) (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp (hT.prod hA)
  have hAB : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) =>
        starAVerts p.1.vertices.length p.2.2 ++ starBVerts p.1.vertices.length p.2.2)
      (encPair encG encP) (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp (hA.prod hB)
  have hverts : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.vertices.zipIdx.flatMap fun p =>
        starTermVerts G p.1 p.2 ++ starAVerts G.vertices.length p.2 ++
        starBVerts G.vertices.length p.2)
      encG (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hzip
      ((ComputableInPolyTime.listAppend encNat).comp (hTA.prod hB))
  have hpairList : ∀ {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ},
      ComputableInPolyTime f encIn (encList encNat) →
      ComputableInPolyTime (fun x => (f x).flatMap fun a => (f x).map fun b => (a, b))
        encIn (encList (encPair encNat encNat)) := by
    intro γ encIn f hf
    refine ComputableInPolyTime.flatMapWithInput hf ?_
    refine ComputableInPolyTime.mapWithInput (hf.comp (ComputableInPolyTime.fst _ _)) ?_
    exact ((ComputableInPolyTime.snd encIn encNat).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  have htaE : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.vertices.zipIdx.flatMap fun p =>
        let ta := starTermVerts G p.1 p.2 ++ starAVerts G.vertices.length p.2
        ta.flatMap fun x => ta.map fun y => (x, y))
      encG (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput hzip (hpairList hTA)
  have habE : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.vertices.zipIdx.flatMap fun p =>
        let ab := starAVerts G.vertices.length p.2 ++ starBVerts G.vertices.length p.2
        ab.flatMap fun x => ab.map fun y => (x, y))
      encG (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.flatMapWithInput hzip (hpairList hAB)
  have hextE : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.vertices.zipIdx.flatMap fun p =>
        (G.vertices.zipIdx.filter fun q => G.adjBool p.1 q.1).map fun q =>
          (p.2 * (G.vertices.length + 6) + q.2, q.2 * (G.vertices.length + 6) + p.2))
      encG (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    have hfilt : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) =>
          p.1.vertices.zipIdx.filter fun q => p.1.adjBool p.2.1 q.1)
        (encPair encG encP) (encList encP) :=
      ComputableInPolyTime.filterWithInput
        (hzip.comp (ComputableInPolyTime.fst _ _))
        (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp
          ((ComputableInPolyTime.fst encG encP).comp (ComputableInPolyTime.fst _ _))
          (((ComputableInPolyTime.fst encNat encUnary).comp
            (ComputableInPolyTime.snd encG encP)).comp (ComputableInPolyTime.fst _ _))
          ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _)))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hlen' : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.1.vertices.length)
        (encPair (encPair encG encP) encP) encUnary :=
      hlenG.comp (ComputableInPolyTime.fst _ _)
    have hp2 : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.2.2)
        (encPair (encPair encG encP) encP) encUnary :=
      ((ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd encG encP)).comp (ComputableInPolyTime.fst _ _)
    have hq2 : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => x.2.2)
        (encPair (encPair encG encP) encP) encUnary :=
      (ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _)
    have hl : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) =>
          x.1.2.2 * (x.1.1.vertices.length + 6) + x.2.2)
        (encPair (encPair encG encP) encP) encUnary := by fun_prop
    have hr : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) =>
          x.2.2 * (x.1.1.vertices.length + 6) + x.1.2.2)
        (encPair (encPair encG encP) encP) encUnary := by fun_prop
    exact (ComputableInPolyTime.unary_to_binary.comp hl).prod
      (ComputableInPolyTime.unary_to_binary.comp hr)
  have hedges : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (G.vertices.zipIdx.flatMap fun p =>
          let ta := starTermVerts G p.1 p.2 ++ starAVerts G.vertices.length p.2
          ta.flatMap fun x => ta.map fun y => (x, y)) ++
        (G.vertices.zipIdx.flatMap fun p =>
          let ab := starAVerts G.vertices.length p.2 ++ starBVerts G.vertices.length p.2
          ab.flatMap fun x => ab.map fun y => (x, y)) ++
        (G.vertices.zipIdx.flatMap fun p =>
          (G.vertices.zipIdx.filter fun q => G.adjBool p.1 q.1).map fun q =>
            (p.2 * (G.vertices.length + 6) + q.2, q.2 * (G.vertices.length + 6) + p.2)))
      encG (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      (((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
        (htaE.prod habE)).prod hextE)
  exact Cslib.Complexity.encGraph_mk_polyTime hverts hedges

private theorem computableInPolyTime_dagTermVerts {γ : Type} {encIn : γ ↪ List Bool}
    {g : γ → Cslib.Complexity.Graph} {u i : γ → ℕ}
    (hg : ComputableInPolyTime g encIn Cslib.Complexity.encGraph)
    (hu : ComputableInPolyTime u encIn encNat)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => dagTermVerts (g x) (u x) (i x)) encIn (encList encNat) := by
  unfold dagTermVerts
  have hzip : ComputableInPolyTime (fun x => (g x).vertices.zipIdx) encIn
      (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp
      (Cslib.Complexity.encGraph_vertices_polyTime hg)
  have hfilt : ComputableInPolyTime
      (fun x => (g x).vertices.zipIdx.filter fun q => (g x).adjBool (u x) q.1)
      encIn (encList (encPair encNat encUnary)) :=
    ComputableInPolyTime.filterWithInput hzip
      (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp
        (hg.comp (ComputableInPolyTime.fst _ _))
        (hu.comp (ComputableInPolyTime.fst _ _))
        ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _)))
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hlen : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (g p.1).vertices.length)
      (encPair encIn (encPair encNat encUnary)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.encGraph_vertices_polyTime (hg.comp (ComputableInPolyTime.fst _ _)))
  have hi' : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => i p.1)
      (encPair encIn (encPair encNat encUnary)) encUnary :=
    hi.comp (ComputableInPolyTime.fst _ _)
  have hq2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => p.2.2)
      (encPair encIn (encPair encNat encUnary)) encUnary :=
    (ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _)
  have hval : ComputableInPolyTime
      (fun p : γ × (ℕ × ℕ) => i p.1 * ((g p.1).vertices.length + 3) + p.2.2)
      (encPair encIn (encPair encNat encUnary)) encUnary := by
    fun_prop
  exact ComputableInPolyTime.unary_to_binary.comp hval

private theorem computableInPolyTime_dagAVerts {γ : Type} {encIn : γ ↪ List Bool}
    {n i : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => dagAVerts (n x) (i x)) encIn (encList encNat) :=
  computableInPolyTime_offsetRange3 3 0 hn hi

theorem computableInPolyTime_buildDagGraph :
    ComputableInPolyTime buildDagGraph
      Cslib.Complexity.encGraph Cslib.Complexity.encGraph := by
  unfold buildDagGraph
  let encG := Cslib.Complexity.encGraph
  let encP := encPair encNat encUnary
  have hzip : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.vertices.zipIdx)
      encG (encList encP) :=
    (ComputableInPolyTime.zipIdx encNat).comp
      (Cslib.Complexity.encGraph_vertices_polyTime ComputableInPolyTime.id')
  have hlenG : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => p.1.vertices.length)
      (encPair encG encP) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.encGraph_vertices_polyTime (ComputableInPolyTime.fst _ _))
  have hT : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => dagTermVerts p.1 p.2.1 p.2.2)
      (encPair encG encP) (encList encNat) :=
    computableInPolyTime_dagTermVerts (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _))
  have hA : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) => dagAVerts p.1.vertices.length p.2.2)
      (encPair encG encP) (encList encNat) :=
    computableInPolyTime_dagAVerts hlenG
      ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _))
  have hverts : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.vertices.zipIdx.flatMap fun p =>
        dagTermVerts G p.1 p.2 ++ dagAVerts G.vertices.length p.2)
      encG (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput hzip
      ((ComputableInPolyTime.listAppend encNat).comp (hT.prod hA))
  have hintE : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.vertices.zipIdx.flatMap fun p =>
        (dagTermVerts G p.1 p.2).flatMap fun x =>
          (dagAVerts G.vertices.length p.2).map fun y => (x, y))
      encG (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    refine ComputableInPolyTime.flatMapWithInput hT ?_
    refine ComputableInPolyTime.mapWithInput (hA.comp (ComputableInPolyTime.fst _ _)) ?_
    exact ((ComputableInPolyTime.snd (encPair encG encP) encNat).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  have hextE : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.vertices.zipIdx.flatMap fun p =>
        (G.vertices.zipIdx.filter fun q => G.adjBool p.1 q.1).map fun q =>
          (p.2 * (G.vertices.length + 3) + q.2, q.2 * (G.vertices.length + 3) + p.2))
      encG (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    have hfilt : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) =>
          p.1.vertices.zipIdx.filter fun q => p.1.adjBool p.2.1 q.1)
        (encPair encG encP) (encList encP) :=
      ComputableInPolyTime.filterWithInput
        (hzip.comp (ComputableInPolyTime.fst _ _))
        (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp
          ((ComputableInPolyTime.fst encG encP).comp (ComputableInPolyTime.fst _ _))
          (((ComputableInPolyTime.fst encNat encUnary).comp
            (ComputableInPolyTime.snd encG encP)).comp (ComputableInPolyTime.fst _ _))
          ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _)))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hlen' : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.1.vertices.length)
        (encPair (encPair encG encP) encP) encUnary :=
      hlenG.comp (ComputableInPolyTime.fst _ _)
    have hp2 : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.2.2)
        (encPair (encPair encG encP) encP) encUnary :=
      ((ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd encG encP)).comp (ComputableInPolyTime.fst _ _)
    have hq2 : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) => x.2.2)
        (encPair (encPair encG encP) encP) encUnary :=
      (ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd _ _)
    have hl : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) =>
          x.1.2.2 * (x.1.1.vertices.length + 3) + x.2.2)
        (encPair (encPair encG encP) encP) encUnary := by fun_prop
    have hr : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) =>
          x.2.2 * (x.1.1.vertices.length + 3) + x.1.2.2)
        (encPair (encPair encG encP) encP) encUnary := by fun_prop
    exact (ComputableInPolyTime.unary_to_binary.comp hl).prod
      (ComputableInPolyTime.unary_to_binary.comp hr)
  have hedges := (ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
    (hintE.prod hextE)
  exact Cslib.Complexity.encGraph_mk_polyTime hverts hedges

/-! #### Nodup and graph isomorphism proofs for `buildStarGraph` and `buildDagGraph` -/

private theorem div_mod_stride {s i r i' r' : ℕ} (hr : r < s) (hr' : r' < s)
    (h : i * s + r = i' * s + r') : i = i' ∧ r = r' := by
  have hs : 0 < s := by omega
  have h1 : (i * s + r) / s = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (i' * s + r') / s = i' := by
    rw [Nat.mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hr', add_zero]
  have hi : i = i' := by rw [← h1, ← h2, h]
  subst hi
  exact ⟨rfl, by omega⟩

theorem nodup_zipIdx {α : Type*} (l : List α) : l.zipIdx.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j h
  have h2 : (l.zipIdx[i.val]'i.isLt).2 = (l.zipIdx[j.val]'j.isLt).2 := congrArg Prod.snd h
  simp only [List.getElem_zipIdx] at h2
  exact Fin.ext (by omega)

theorem mem_zipIdx_iff_idxOf {l : List ℕ} (hnd : l.Nodup) (p : ℕ × ℕ) :
    p ∈ l.zipIdx ↔ p.1 ∈ l ∧ p.2 = l.idxOf p.1 := by
  rcases p with ⟨a, i⟩
  dsimp only
  constructor
  · intro hp
    obtain ⟨_, hlt, hget⟩ := List.mem_zipIdx hp
    simp only [zero_add, Nat.sub_zero] at hlt hget
    have hmem : a ∈ l := hget ▸ List.getElem_mem hlt
    have hidx : l.idxOf a = i := by
      rw [hget]
      exact hnd.idxOf_getElem i hlt
    exact ⟨hmem, hidx.symm⟩
  · rintro ⟨hmem, rfl⟩
    have hlt : l.idxOf a < l.length := List.idxOf_lt_length_of_mem hmem
    have hlt' : l.idxOf a < l.zipIdx.length := by simpa using hlt
    have heq : l.zipIdx[l.idxOf a]'hlt' = (a, l.idxOf a) := by
      simp [List.getElem_zipIdx, List.getElem_idxOf hlt]
    exact heq ▸ List.getElem_mem hlt'

theorem buildStarGraph_verts_nodup {G : Cslib.Complexity.Graph} :
    (buildStarGraph G).vertices.Nodup := by
  set n := G.vertices.length
  set s := n + 6
  have hblk_nd : ∀ p ∈ G.vertices.zipIdx,
      (starTermVerts G p.1 p.2 ++ starAVerts n p.2 ++ starBVerts n p.2).Nodup := by
    intro p _
    have hT_nd : (starTermVerts G p.1 p.2).Nodup := by
      unfold starTermVerts
      refine ((nodup_zipIdx G.vertices).filter _).map_on fun q1 hq1 q2 hq2 heq => ?_
      rcases q1 with ⟨v1, i1⟩
      rcases q2 with ⟨v2, i2⟩
      have h1 := (List.mem_filter.1 hq1).1
      have h2 := (List.mem_filter.1 hq2).1
      have h2eq : i1 = i2 := by dsimp only at heq; omega
      subst h2eq
      obtain ⟨_, _, hg1⟩ := List.mem_zipIdx h1
      obtain ⟨_, _, hg2⟩ := List.mem_zipIdx h2
      exact Prod.ext (hg1.trans hg2.symm) rfl
    have hA_nd : (starAVerts n p.2).Nodup := by
      unfold starAVerts
      exact List.nodup_range.map fun _ _ h => by omega
    have hB_nd : (starBVerts n p.2).Nodup := by
      unfold starBVerts
      exact List.nodup_range.map fun _ _ h => by omega
    refine (List.nodup_append.2 ⟨List.nodup_append.2 ⟨hT_nd, hA_nd, ?_⟩, hB_nd, ?_⟩)
    · intro x hxT y hyA heq
      subst heq
      rcases List.mem_map.1 hxT with ⟨q, hq, rfl⟩
      rcases List.mem_map.1 hyA with ⟨k, hk, heq⟩
      have hqlt := (List.mem_zipIdx (List.mem_filter.1 hq).1).2.1
      have hklt := List.mem_range.1 hk
      dsimp only [n] at *; omega
    · intro x hxTA y hyB heq
      subst heq
      rcases List.mem_map.1 hyB with ⟨k, hk, heq⟩
      have hklt := List.mem_range.1 hk
      rcases List.mem_append.1 hxTA with hxT | hxA
      · rcases List.mem_map.1 hxT with ⟨q, hq, rfl⟩
        have hqlt := (List.mem_zipIdx (List.mem_filter.1 hq).1).2.1
        dsimp only [n] at *; omega
      · rcases List.mem_map.1 hxA with ⟨j, hj, rfl⟩
        have hjlt := List.mem_range.1 hj
        dsimp only [n] at *; omega
  have hmem_range : ∀ p ∈ G.vertices.zipIdx, ∀ x ∈
      starTermVerts G p.1 p.2 ++ starAVerts n p.2 ++ starBVerts n p.2,
      ∃ r < s, x = p.2 * s + r := by
    intro p _ x hx
    rcases List.mem_append.1 hx with hxTA | hxB
    · rcases List.mem_append.1 hxTA with hxT | hxA
      · rcases List.mem_map.1 hxT with ⟨q, hq, rfl⟩
        have hqlt := (List.mem_zipIdx (List.mem_filter.1 hq).1).2.1
        exact ⟨q.2, by dsimp only [n, s] at *; omega, rfl⟩
      · rcases List.mem_map.1 hxA with ⟨k, hk, rfl⟩
        have hklt := List.mem_range.1 hk
        exact ⟨n + k, by dsimp only [n, s] at *; omega, by dsimp only [n, s]; omega⟩
    · rcases List.mem_map.1 hxB with ⟨k, hk, rfl⟩
      have hklt := List.mem_range.1 hk
      exact ⟨n + 3 + k, by dsimp only [n, s] at *; omega, by dsimp only [n, s]; omega⟩
  unfold buildStarGraph
  dsimp only
  rw [List.nodup_flatMap]
  refine ⟨hblk_nd,
    (nodup_zipIdx G.vertices).pairwise_of_forall_ne fun p1 hp1 p2 hp2 hne => ?_⟩
  rcases p1 with ⟨v1, i1⟩
  rcases p2 with ⟨v2, i2⟩
  intro x hx1 hx2
  obtain ⟨r1, hr1, rfl⟩ := hmem_range (v1, i1) hp1 x hx1
  obtain ⟨r2, hr2, heq⟩ := hmem_range (v2, i2) hp2 _ hx2
  have hi : i1 = i2 := (div_mod_stride hr1 hr2 heq).1
  subst hi
  obtain ⟨_, _, hg1⟩ := List.mem_zipIdx hp1
  obtain ⟨_, _, hg2⟩ := List.mem_zipIdx hp2
  exact hne (Prod.ext (hg1.trans hg2.symm) rfl)

theorem buildDagGraph_verts_nodup {G : Cslib.Complexity.Graph} :
    (buildDagGraph G).vertices.Nodup := by
  set n := G.vertices.length
  set s := n + 3
  have hblk_nd : ∀ p ∈ G.vertices.zipIdx,
      (dagTermVerts G p.1 p.2 ++ dagAVerts n p.2).Nodup := by
    intro p _
    have hT_nd : (dagTermVerts G p.1 p.2).Nodup := by
      unfold dagTermVerts
      refine ((nodup_zipIdx G.vertices).filter _).map_on fun q1 hq1 q2 hq2 heq => ?_
      rcases q1 with ⟨v1, i1⟩
      rcases q2 with ⟨v2, i2⟩
      have h1 := (List.mem_filter.1 hq1).1
      have h2 := (List.mem_filter.1 hq2).1
      have h2eq : i1 = i2 := by dsimp only at heq; omega
      subst h2eq
      obtain ⟨_, _, hg1⟩ := List.mem_zipIdx h1
      obtain ⟨_, _, hg2⟩ := List.mem_zipIdx h2
      exact Prod.ext (hg1.trans hg2.symm) rfl
    have hA_nd : (dagAVerts n p.2).Nodup := by
      unfold dagAVerts
      exact List.nodup_range.map fun _ _ h => by omega
    refine List.nodup_append.2 ⟨hT_nd, hA_nd, fun x hxT y hyA heq => ?_⟩
    subst heq
    rcases List.mem_map.1 hxT with ⟨q, hq, rfl⟩
    rcases List.mem_map.1 hyA with ⟨k, hk, heq⟩
    have hqlt := (List.mem_zipIdx (List.mem_filter.1 hq).1).2.1
    have hklt := List.mem_range.1 hk
    dsimp only [n] at *; omega
  have hmem_range : ∀ p ∈ G.vertices.zipIdx, ∀ x ∈
      dagTermVerts G p.1 p.2 ++ dagAVerts n p.2,
      ∃ r < s, x = p.2 * s + r := by
    intro p _ x hx
    rcases List.mem_append.1 hx with hxT | hxA
    · rcases List.mem_map.1 hxT with ⟨q, hq, rfl⟩
      have hqlt := (List.mem_zipIdx (List.mem_filter.1 hq).1).2.1
      exact ⟨q.2, by dsimp only [n, s] at *; omega, rfl⟩
    · rcases List.mem_map.1 hxA with ⟨k, hk, rfl⟩
      have hklt := List.mem_range.1 hk
      exact ⟨n + k, by dsimp only [n, s] at *; omega, by dsimp only [n, s]; omega⟩
  unfold buildDagGraph
  dsimp only
  rw [List.nodup_flatMap]
  refine ⟨hblk_nd,
    (nodup_zipIdx G.vertices).pairwise_of_forall_ne fun p1 hp1 p2 hp2 hne => ?_⟩
  rcases p1 with ⟨v1, i1⟩
  rcases p2 with ⟨v2, i2⟩
  intro x hx1 hx2
  obtain ⟨r1, hr1, rfl⟩ := hmem_range (v1, i1) hp1 x hx1
  obtain ⟨r2, hr2, heq⟩ := hmem_range (v2, i2) hp2 _ hx2
  have hi : i1 = i2 := (div_mod_stride hr1 hr2 heq).1
  subst hi
  obtain ⟨_, _, hg1⟩ := List.mem_zipIdx hp1
  obtain ⟨_, _, hg2⟩ := List.mem_zipIdx hp2
  exact hne (Prod.ext (hg1.trans hg2.symm) rfl)

/-- Vertex ID of a `StarVertex G.induced` inside `buildStarGraph G`. -/
@[expose] def starVertexId (G : Cslib.Complexity.Graph) : StarVertex G.induced → ℕ
  | ⟨v, .inl w⟩ => G.vertices.idxOf v.1 * (G.vertices.length + 6) + G.vertices.idxOf w.1.1
  | ⟨v, .inr (.inl k)⟩ => G.vertices.idxOf v.1 * (G.vertices.length + 6) + G.vertices.length + k.val
  | ⟨v, .inr (.inr k)⟩ =>
      G.vertices.idxOf v.1 * (G.vertices.length + 6) + G.vertices.length + 3 + k.val

/-- Definitional equation for `starVertexId` on terminal vertices. -/
theorem starVertexId_inl_eq (G : Cslib.Complexity.Graph) (v : {x // x ∈ G.vertices})
    (w : {w // G.induced.Adj v w}) :
    starVertexId G ⟨v, .inl w⟩ =
      G.vertices.idxOf v.1 * (G.vertices.length + 6) + G.vertices.idxOf w.1.1 := rfl

private theorem starVertexId_mem {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup)
    (x : StarVertex G.induced) : starVertexId G x ∈ (buildStarGraph G).vertices := by
  unfold buildStarGraph
  dsimp only
  rw [List.mem_flatMap]
  rcases x with ⟨v, s⟩
  have hp : (v.1, G.vertices.idxOf v.1) ∈ G.vertices.zipIdx :=
    (mem_zipIdx_iff_idxOf hnd _).2 ⟨v.2, rfl⟩
  refine ⟨(v.1, G.vertices.idxOf v.1), hp, ?_⟩
  rcases s with ⟨w, hadj⟩ | k | k
  · refine List.mem_append_left _ (List.mem_append_left _ ?_)
    refine List.mem_map.2 ⟨(w.1, G.vertices.idxOf w.1), List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
    · exact (mem_zipIdx_iff_idxOf hnd _).2 ⟨w.2, rfl⟩
    · exact (Cslib.Complexity.Graph.adjBool_eq_true_iff G v.1 w.1).2 hadj
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, rfl⟩
  · refine List.mem_append_right _ ?_
    exact List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, rfl⟩

private theorem starVertexId_inj {G : Cslib.Complexity.Graph} (_hnd : G.vertices.Nodup) :
    Function.Injective (starVertexId G) := by
  intro x y heq
  set n := G.vertices.length
  set s := n + 6
  have hdec : ∀ z : StarVertex G.induced, ∃ r < s,
      starVertexId G z = G.vertices.idxOf z.1.1 * s + r := by
    rintro ⟨v, ⟨w, _⟩ | k | k⟩
    · exact ⟨G.vertices.idxOf w.1, by
        have := List.idxOf_lt_length_of_mem w.2; omega, rfl⟩
    · exact ⟨n + k.val, by omega, by simp [starVertexId, s, n, Nat.add_assoc]⟩
    · exact ⟨n + 3 + k.val, by omega, by simp [starVertexId, s, n, Nat.add_assoc]⟩
  obtain ⟨rx, hrx, hxeq⟩ := hdec x
  obtain ⟨ry, hry, hyeq⟩ := hdec y
  have hdm := div_mod_stride hrx hry (hxeq.symm.trans (heq.trans hyeq))
  have hv : x.1 = y.1 := by
    apply Subtype.ext
    have hxlt := List.idxOf_lt_length_of_mem x.1.2
    have hylt := List.idxOf_lt_length_of_mem y.1.2
    rw [← List.getElem_idxOf hxlt, ← List.getElem_idxOf hylt]
    congr 1
    exact hdm.1
  rcases x with ⟨vx, sx⟩
  rcases y with ⟨vy, sy⟩
  dsimp only at hv
  subst hv
  congr 1
  rcases sx with ⟨wx, hwx⟩ | kx | kx <;> rcases sy with ⟨wy, hwy⟩ | ky | ky
  · have hidx : G.vertices.idxOf wx.1 = G.vertices.idxOf wy.1 := by
      simp only [starVertexId] at heq; omega
    have hw : wx = wy := by
      apply Subtype.ext
      have h1 := List.idxOf_lt_length_of_mem wx.2
      have h2 := List.idxOf_lt_length_of_mem wy.2
      rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
      congr 1
    subst hw; rfl
  · exfalso; simp only [starVertexId] at heq
    have := List.idxOf_lt_length_of_mem wx.2; omega
  · exfalso; simp only [starVertexId] at heq
    have := List.idxOf_lt_length_of_mem wx.2; omega
  · exfalso; simp only [starVertexId] at heq
    have := List.idxOf_lt_length_of_mem wy.2; omega
  · simp only [starVertexId] at heq
    exact congrArg Sum.inr (congrArg Sum.inl (Fin.ext (by omega)))
  · exfalso; simp only [starVertexId] at heq; omega
  · exfalso; simp only [starVertexId] at heq
    have := List.idxOf_lt_length_of_mem wy.2; omega
  · exfalso; simp only [starVertexId] at heq; omega
  · simp only [starVertexId] at heq
    exact congrArg Sum.inr (congrArg Sum.inr (Fin.ext (by omega)))

private theorem starVertexId_surj {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup) :
    ∀ u : {v // v ∈ (buildStarGraph G).vertices}, ∃ x : StarVertex G.induced,
      starVertexId G x = u.1 := by
  intro ⟨u, hu⟩
  unfold buildStarGraph at hu
  dsimp only at hu
  rcases List.mem_flatMap.1 hu with ⟨p, hp, hblk⟩
  obtain ⟨hp1, hp2⟩ := (mem_zipIdx_iff_idxOf hnd p).1 hp
  let v : {x // x ∈ G.vertices} := ⟨p.1, hp1⟩
  rcases List.mem_append.1 hblk with hTA | hB
  · rcases List.mem_append.1 hTA with hT | hA
    · rcases List.mem_map.1 hT with ⟨q, hq, rfl⟩
      rcases List.mem_filter.1 hq with ⟨hqz, hadj⟩
      obtain ⟨hq1, hq2⟩ := (mem_zipIdx_iff_idxOf hnd q).1 hqz
      have hGadj : G.induced.Adj v ⟨q.1, hq1⟩ :=
        (Cslib.Complexity.Graph.adjBool_eq_true_iff G p.1 q.1).1 hadj
      refine ⟨⟨v, .inl ⟨⟨q.1, hq1⟩, hGadj⟩⟩, ?_⟩
      simp [starVertexId, v, hp2, hq2]
    · rcases List.mem_map.1 hA with ⟨k, hk, rfl⟩
      refine ⟨⟨v, .inr (.inl ⟨k, List.mem_range.1 hk⟩)⟩, ?_⟩
      simp [starVertexId, v, hp2]
  · rcases List.mem_map.1 hB with ⟨k, hk, rfl⟩
    refine ⟨⟨v, .inr (.inr ⟨k, List.mem_range.1 hk⟩)⟩, ?_⟩
    simp [starVertexId, v, hp2]

/-- Canonical graph isomorphism `starGraph G.induced ≃g (buildStarGraph G).induced` when
`G.vertices.Nodup`. -/
noncomputable def buildStarGraph_iso {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup) :
    starGraph G.induced ≃g (buildStarGraph G).induced := by
  let f : StarVertex G.induced → {v // v ∈ (buildStarGraph G).vertices} :=
    fun x => ⟨starVertexId G x, starVertexId_mem hnd x⟩
  have hbij : Function.Bijective f :=
    ⟨fun x y h => starVertexId_inj hnd (congrArg Subtype.val h),
     fun u => by obtain ⟨x, hx⟩ := starVertexId_surj hnd u; exact ⟨x, Subtype.ext hx⟩⟩
  refine { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := ?_ }
  intro x y
  change (buildStarGraph G).induced.Adj (f x) (f y) ↔ (starGraph G.induced).Adj x y
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  have hne_iff : (f x).1 ≠ (f y).1 ↔ x ≠ y := by
    constructor
    · intro h heq; exact h (by rw [heq])
    · intro h heq; exact h (starVertexId_inj hnd heq)
  have hmem_ta : ∀ (z : StarVertex G.induced) (p : ℕ × ℕ), p ∈ G.vertices.zipIdx →
      (starVertexId G z ∈ starTermVerts G p.1 p.2 ++ starAVerts G.vertices.length p.2 ↔
        z.1.1 = p.1 ∧ (z.2.isLeft ∨ ∃ i, z.2 = .inr (.inl i))) := by
    intro z p hp
    obtain ⟨hp1, hp2⟩ := (mem_zipIdx_iff_idxOf hnd p).1 hp
    constructor
    · intro hz
      rcases List.mem_append.1 hz with hT | hA
      · rcases List.mem_map.1 hT with ⟨q, hq, heq⟩
        rcases List.mem_filter.1 hq with ⟨hqz, hadj⟩
        obtain ⟨hq1, hq2⟩ := (mem_zipIdx_iff_idxOf hnd q).1 hqz
        let z' : StarVertex G.induced :=
          ⟨⟨p.1, hp1⟩, .inl ⟨⟨q.1, hq1⟩,
            (Cslib.Complexity.Graph.adjBool_eq_true_iff G p.1 q.1).1 hadj⟩⟩
        have hzz' : z = z' := starVertexId_inj hnd (by rw [← heq, hp2, hq2]; rfl)
        subst hzz'; exact ⟨rfl, Or.inl rfl⟩
      · rcases List.mem_map.1 hA with ⟨k, hk, heq⟩
        let z' : StarVertex G.induced := ⟨⟨p.1, hp1⟩, .inr (.inl ⟨k, List.mem_range.1 hk⟩)⟩
        have hzz' : z = z' := starVertexId_inj hnd (by rw [← heq, hp2]; rfl)
        subst hzz'; exact ⟨rfl, Or.inr ⟨⟨k, List.mem_range.1 hk⟩, rfl⟩⟩
    · rintro ⟨hv, hcl⟩
      rcases z with ⟨vz, sz⟩
      dsimp only at hv hcl
      rcases hcl with hL | ⟨i, rfl⟩
      · rcases sz with ⟨w, hadj⟩ | _ | _
        · refine List.mem_append_left _ (List.mem_map.2 ⟨(w.1, G.vertices.idxOf w.1),
            List.mem_filter.2 ⟨(mem_zipIdx_iff_idxOf hnd _).2 ⟨w.2, rfl⟩, ?_⟩, ?_⟩)
          · exact (Cslib.Complexity.Graph.adjBool_eq_true_iff G p.1 w.1).2 (hv ▸ hadj)
          · simp [starVertexId, hv, hp2]
        · cases hL
        · cases hL
      · refine List.mem_append_right _ (List.mem_map.2 ⟨i.val, List.mem_range.2 i.isLt, ?_⟩)
        simp [starVertexId, hv, hp2]
  have hmem_ab : ∀ (z : StarVertex G.induced) (p : ℕ × ℕ), p ∈ G.vertices.zipIdx →
      (starVertexId G z ∈ starAVerts G.vertices.length p.2 ++ starBVerts G.vertices.length p.2 ↔
        z.1.1 = p.1 ∧ z.2.isRight) := by
    intro z p hp
    obtain ⟨hp1, hp2⟩ := (mem_zipIdx_iff_idxOf hnd p).1 hp
    constructor
    · intro hz
      rcases List.mem_append.1 hz with hA | hB
      · rcases List.mem_map.1 hA with ⟨k, hk, heq⟩
        let z' : StarVertex G.induced := ⟨⟨p.1, hp1⟩, .inr (.inl ⟨k, List.mem_range.1 hk⟩)⟩
        have hzz' : z = z' := starVertexId_inj hnd (by rw [← heq, hp2]; rfl)
        subst hzz'; exact ⟨rfl, rfl⟩
      · rcases List.mem_map.1 hB with ⟨k, hk, heq⟩
        let z' : StarVertex G.induced := ⟨⟨p.1, hp1⟩, .inr (.inr ⟨k, List.mem_range.1 hk⟩)⟩
        have hzz' : z = z' := starVertexId_inj hnd (by rw [← heq, hp2]; rfl)
        subst hzz'; exact ⟨rfl, rfl⟩
    · rintro ⟨hv, hR⟩
      rcases z with ⟨vz, sz⟩
      dsimp only at hv hR
      rcases sz with _ | k | k
      · cases hR
      · refine List.mem_append_left _ (List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, ?_⟩)
        simp [starVertexId, hv, hp2]
      · refine List.mem_append_right _ (List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, ?_⟩)
        simp [starVertexId, hv, hp2]
  have hedge_iff : ∀ a b : StarVertex G.induced,
      (starVertexId G a, starVertexId G b) ∈ (buildStarGraph G).edges ↔
        ((a.1 = b.1 ∧
          (((a.2.isLeft ∨ ∃ i, a.2 = .inr (.inl i)) ∧
            (b.2.isLeft ∨ ∃ i, b.2 = .inr (.inl i))) ∨
           (a.2.isRight ∧ b.2.isRight))) ∨
         (∃ h : G.induced.Adj a.1 b.1,
            a.2 = .inl ⟨b.1, h⟩ ∧ b.2 = .inl ⟨a.1, h.symm⟩)) := by
    intro a b
    unfold buildStarGraph
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ((⟨p, hp, x, hx, y, hy, rfl, rfl⟩ | ⟨p, hp, x, hx, y, hy, rfl, rfl⟩) |
        ⟨p, hp, q, hq, heq1, heq2⟩)
      · obtain ⟨ha1, ha2⟩ := (hmem_ta a p hp).1 (List.mem_append.2 hx)
        obtain ⟨hb1, hb2⟩ := (hmem_ta b p hp).1 (List.mem_append.2 hy)
        exact Or.inl ⟨Subtype.ext (ha1.trans hb1.symm), Or.inl ⟨ha2, hb2⟩⟩
      · obtain ⟨ha1, ha2⟩ := (hmem_ab a p hp).1 (List.mem_append.2 hx)
        obtain ⟨hb1, hb2⟩ := (hmem_ab b p hp).1 (List.mem_append.2 hy)
        exact Or.inl ⟨Subtype.ext (ha1.trans hb1.symm), Or.inr ⟨ha2, hb2⟩⟩
      · rcases List.mem_filter.1 hq with ⟨hqz, hadj⟩
        obtain ⟨hp1, hp2⟩ := (mem_zipIdx_iff_idxOf hnd p).1 hp
        obtain ⟨hq1, hq2⟩ := (mem_zipIdx_iff_idxOf hnd q).1 hqz
        have hGadj : G.induced.Adj ⟨p.1, hp1⟩ ⟨q.1, hq1⟩ :=
          (Cslib.Complexity.Graph.adjBool_eq_true_iff G p.1 q.1).1 hadj
        let a' : StarVertex G.induced := ⟨⟨p.1, hp1⟩, .inl ⟨⟨q.1, hq1⟩, hGadj⟩⟩
        let b' : StarVertex G.induced := ⟨⟨q.1, hq1⟩, .inl ⟨⟨p.1, hp1⟩, hGadj.symm⟩⟩
        have ha : a = a' := starVertexId_inj hnd (by rw [← heq1, hp2, hq2]; rfl)
        have hb : b = b' := starVertexId_inj hnd (by rw [← heq2, hp2, hq2]; rfl)
        subst ha; subst hb
        exact Or.inr ⟨hGadj, rfl, rfl⟩
    · rintro (⟨hab, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ | ⟨hGadj, ha, hb⟩)
      · left; left
        have hp : (a.1.1, G.vertices.idxOf a.1.1) ∈ G.vertices.zipIdx :=
          (mem_zipIdx_iff_idxOf hnd _).2 ⟨a.1.2, rfl⟩
        exact ⟨_, hp, starVertexId G a, List.mem_append.1 ((hmem_ta a _ hp).2 ⟨rfl, ha⟩),
          starVertexId G b,
          List.mem_append.1 ((hmem_ta b _ hp).2 ⟨congrArg Subtype.val hab.symm, hb⟩), rfl, rfl⟩
      · left; right
        have hp : (a.1.1, G.vertices.idxOf a.1.1) ∈ G.vertices.zipIdx :=
          (mem_zipIdx_iff_idxOf hnd _).2 ⟨a.1.2, rfl⟩
        exact ⟨_, hp, starVertexId G a, List.mem_append.1 ((hmem_ab a _ hp).2 ⟨rfl, ha⟩),
          starVertexId G b,
          List.mem_append.1 ((hmem_ab b _ hp).2 ⟨congrArg Subtype.val hab.symm, hb⟩), rfl, rfl⟩
      · right
        have hp : (a.1.1, G.vertices.idxOf a.1.1) ∈ G.vertices.zipIdx :=
          (mem_zipIdx_iff_idxOf hnd _).2 ⟨a.1.2, rfl⟩
        have hq : (b.1.1, G.vertices.idxOf b.1.1) ∈ G.vertices.zipIdx :=
          (mem_zipIdx_iff_idxOf hnd _).2 ⟨b.1.2, rfl⟩
        refine ⟨_, hp, _, List.mem_filter.2 ⟨hq,
          (Cslib.Complexity.Graph.adjBool_eq_true_iff G a.1.1 b.1.1).2 hGadj⟩, ?_, ?_⟩
        · cases a with | mk va sa => dsimp only at ha; rw [ha]; rfl
        · cases b with | mk vb sb => dsimp only at hb; rw [hb]; rfl
  rw [hne_iff, hedge_iff x y, hedge_iff y x]
  change (x ≠ y ∧ _) ↔ starGraphAdj G.induced x y
  rw [starGraphAdj_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro (h | h)
    · exact h
    · rcases h with ⟨hyx, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h, h1, h2⟩
      · exact Or.inl ⟨hyx.symm, Or.inl ⟨h2, h1⟩⟩
      · exact Or.inl ⟨hyx.symm, Or.inr ⟨h2, h1⟩⟩
      · exact Or.inr ⟨h.symm, h2, h1⟩
  · exact Or.inl

theorem buildStarGraph_iso_val {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup)
    (x : StarVertex G.induced) : (buildStarGraph_iso hnd x).1 = starVertexId G x := by
  unfold buildStarGraph_iso
  rfl

/-- Vertex ID of a `DagVertex G.induced` inside `buildDagGraph G`. -/
@[expose] def dagVertexId (G : Cslib.Complexity.Graph) : DagVertex G.induced → ℕ
  | ⟨v, .inl w⟩ => G.vertices.idxOf v.1 * (G.vertices.length + 3) + G.vertices.idxOf w.1.1
  | ⟨v, .inr k⟩ => G.vertices.idxOf v.1 * (G.vertices.length + 3) + G.vertices.length + k.val

/-- Definitional equation for `dagVertexId` on terminal vertices. -/
theorem dagVertexId_inl_eq (G : Cslib.Complexity.Graph) (v : {x // x ∈ G.vertices})
    (w : {w // G.induced.Adj v w}) :
    dagVertexId G ⟨v, .inl w⟩ =
      G.vertices.idxOf v.1 * (G.vertices.length + 3) + G.vertices.idxOf w.1.1 := rfl

private theorem dagVertexId_mem {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup)
    (x : DagVertex G.induced) : dagVertexId G x ∈ (buildDagGraph G).vertices := by
  unfold buildDagGraph
  dsimp only
  rw [List.mem_flatMap]
  rcases x with ⟨v, s⟩
  have hp : (v.1, G.vertices.idxOf v.1) ∈ G.vertices.zipIdx :=
    (mem_zipIdx_iff_idxOf hnd _).2 ⟨v.2, rfl⟩
  refine ⟨(v.1, G.vertices.idxOf v.1), hp, ?_⟩
  rcases s with ⟨w, hadj⟩ | k
  · refine List.mem_append_left _ ?_
    refine List.mem_map.2 ⟨(w.1, G.vertices.idxOf w.1), List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
    · exact (mem_zipIdx_iff_idxOf hnd _).2 ⟨w.2, rfl⟩
    · exact (Cslib.Complexity.Graph.adjBool_eq_true_iff G v.1 w.1).2 hadj
  · refine List.mem_append_right _ ?_
    exact List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, rfl⟩

private theorem dagVertexId_inj {G : Cslib.Complexity.Graph} (_hnd : G.vertices.Nodup) :
    Function.Injective (dagVertexId G) := by
  intro x y heq
  set n := G.vertices.length
  set s := n + 3
  have hdec : ∀ z : DagVertex G.induced, ∃ r < s,
      dagVertexId G z = G.vertices.idxOf z.1.1 * s + r := by
    rintro ⟨v, ⟨w, _⟩ | k⟩
    · exact ⟨G.vertices.idxOf w.1, by
        have := List.idxOf_lt_length_of_mem w.2; omega, rfl⟩
    · exact ⟨n + k.val, by omega, by simp [dagVertexId, s, n, Nat.add_assoc]⟩
  obtain ⟨rx, hrx, hxeq⟩ := hdec x
  obtain ⟨ry, hry, hyeq⟩ := hdec y
  have hdm := div_mod_stride hrx hry (hxeq.symm.trans (heq.trans hyeq))
  have hv : x.1 = y.1 := by
    apply Subtype.ext
    have hxlt := List.idxOf_lt_length_of_mem x.1.2
    have hylt := List.idxOf_lt_length_of_mem y.1.2
    rw [← List.getElem_idxOf hxlt, ← List.getElem_idxOf hylt]
    congr 1; exact hdm.1
  rcases x with ⟨vx, sx⟩; rcases y with ⟨vy, sy⟩
  dsimp only at hv; subst hv
  congr 1
  rcases sx with ⟨wx, hwx⟩ | kx <;> rcases sy with ⟨wy, hwy⟩ | ky
  · have hidx : G.vertices.idxOf wx.1 = G.vertices.idxOf wy.1 := by
      simp only [dagVertexId] at heq; omega
    have hw : wx = wy := by
      apply Subtype.ext
      have h1 := List.idxOf_lt_length_of_mem wx.2
      have h2 := List.idxOf_lt_length_of_mem wy.2
      rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
      congr 1
    subst hw; rfl
  · exfalso; simp only [dagVertexId] at heq
    have := List.idxOf_lt_length_of_mem wx.2; omega
  · exfalso; simp only [dagVertexId] at heq
    have := List.idxOf_lt_length_of_mem wy.2; omega
  · simp only [dagVertexId] at heq
    exact congrArg Sum.inr (Fin.ext (by omega))

private theorem dagVertexId_surj {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup) :
    ∀ u : {v // v ∈ (buildDagGraph G).vertices}, ∃ x : DagVertex G.induced,
      dagVertexId G x = u.1 := by
  intro ⟨u, hu⟩
  unfold buildDagGraph at hu; dsimp only at hu
  rcases List.mem_flatMap.1 hu with ⟨p, hp, hblk⟩
  obtain ⟨hp1, hp2⟩ := (mem_zipIdx_iff_idxOf hnd p).1 hp
  let v : {x // x ∈ G.vertices} := ⟨p.1, hp1⟩
  rcases List.mem_append.1 hblk with hT | hA
  · rcases List.mem_map.1 hT with ⟨q, hq, rfl⟩
    rcases List.mem_filter.1 hq with ⟨hqz, hadj⟩
    obtain ⟨hq1, hq2⟩ := (mem_zipIdx_iff_idxOf hnd q).1 hqz
    have hGadj : G.induced.Adj v ⟨q.1, hq1⟩ :=
      (Cslib.Complexity.Graph.adjBool_eq_true_iff G p.1 q.1).1 hadj
    refine ⟨⟨v, .inl ⟨⟨q.1, hq1⟩, hGadj⟩⟩, ?_⟩
    simp [dagVertexId, v, hp2, hq2]
  · rcases List.mem_map.1 hA with ⟨k, hk, rfl⟩
    refine ⟨⟨v, .inr ⟨k, List.mem_range.1 hk⟩⟩, ?_⟩
    simp [dagVertexId, v, hp2]

/-- Canonical graph isomorphism `dagGraph G.induced ≃g (buildDagGraph G).induced` when
`G.vertices.Nodup`. -/
noncomputable def buildDagGraph_iso {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup) :
    dagGraph G.induced ≃g (buildDagGraph G).induced := by
  let f : DagVertex G.induced → {v // v ∈ (buildDagGraph G).vertices} :=
    fun x => ⟨dagVertexId G x, dagVertexId_mem hnd x⟩
  have hbij : Function.Bijective f :=
    ⟨fun x y h => dagVertexId_inj hnd (congrArg Subtype.val h),
     fun u => by obtain ⟨x, hx⟩ := dagVertexId_surj hnd u; exact ⟨x, Subtype.ext hx⟩⟩
  refine { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := ?_ }
  intro x y
  change (buildDagGraph G).induced.Adj (f x) (f y) ↔ (dagGraph G.induced).Adj x y
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  have hne_iff : (f x).1 ≠ (f y).1 ↔ x ≠ y :=
    ⟨fun h heq => h (by rw [heq]), fun h heq => h (dagVertexId_inj hnd heq)⟩
  have hmem_t : ∀ (z : DagVertex G.induced) (p : ℕ × ℕ), p ∈ G.vertices.zipIdx →
      (dagVertexId G z ∈ dagTermVerts G p.1 p.2 ↔ z.1.1 = p.1 ∧ z.2.isLeft) := by
    intro z p hp
    obtain ⟨hp1, hp2⟩ := (mem_zipIdx_iff_idxOf hnd p).1 hp
    constructor
    · intro hz
      rcases List.mem_map.1 hz with ⟨q, hq, heq⟩
      rcases List.mem_filter.1 hq with ⟨hqz, hadj⟩
      obtain ⟨hq1, hq2⟩ := (mem_zipIdx_iff_idxOf hnd q).1 hqz
      let z' : DagVertex G.induced :=
        ⟨⟨p.1, hp1⟩, .inl ⟨⟨q.1, hq1⟩,
          (Cslib.Complexity.Graph.adjBool_eq_true_iff G p.1 q.1).1 hadj⟩⟩
      have hzz' : z = z' := dagVertexId_inj hnd (by rw [← heq, hp2, hq2]; rfl)
      subst hzz'; exact ⟨rfl, rfl⟩
    · rintro ⟨hv, hL⟩
      rcases z with ⟨vz, sz⟩; dsimp only at hv hL
      rcases sz with ⟨w, hadj⟩ | _
      · refine List.mem_map.2 ⟨(w.1, G.vertices.idxOf w.1),
          List.mem_filter.2 ⟨(mem_zipIdx_iff_idxOf hnd _).2 ⟨w.2, rfl⟩,
            (Cslib.Complexity.Graph.adjBool_eq_true_iff G p.1 w.1).2 (hv ▸ hadj)⟩, ?_⟩
        simp [dagVertexId, hv, hp2]
      · cases hL
  have hmem_a : ∀ (z : DagVertex G.induced) (p : ℕ × ℕ), p ∈ G.vertices.zipIdx →
      (dagVertexId G z ∈ dagAVerts G.vertices.length p.2 ↔ z.1.1 = p.1 ∧ z.2.isRight) := by
    intro z p hp
    obtain ⟨hp1, hp2⟩ := (mem_zipIdx_iff_idxOf hnd p).1 hp
    constructor
    · intro hz
      rcases List.mem_map.1 hz with ⟨k, hk, heq⟩
      let z' : DagVertex G.induced := ⟨⟨p.1, hp1⟩, .inr ⟨k, List.mem_range.1 hk⟩⟩
      have hzz' : z = z' := dagVertexId_inj hnd (by rw [← heq, hp2]; rfl)
      subst hzz'; exact ⟨rfl, rfl⟩
    · rintro ⟨hv, hR⟩
      rcases z with ⟨vz, sz⟩; dsimp only at hv hR
      rcases sz with _ | k
      · cases hR
      · refine List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, ?_⟩
        simp [dagVertexId, hv, hp2]
  have hedge_iff : ∀ a b : DagVertex G.induced,
      (dagVertexId G a, dagVertexId G b) ∈ (buildDagGraph G).edges ↔
        ((a.1 = b.1 ∧ a.2.isLeft ∧ b.2.isRight) ∨
         (∃ h : G.induced.Adj a.1 b.1,
            a.2 = .inl ⟨b.1, h⟩ ∧ b.2 = .inl ⟨a.1, h.symm⟩)) := by
    intro a b
    unfold buildDagGraph
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨p, hp, x, hx, y, hy, rfl, rfl⟩ | ⟨p, hp, q, hq, heq1, heq2⟩)
      · obtain ⟨ha1, ha2⟩ := (hmem_t a p hp).1 hx
        obtain ⟨hb1, hb2⟩ := (hmem_a b p hp).1 hy
        exact Or.inl ⟨Subtype.ext (ha1.trans hb1.symm), ha2, hb2⟩
      · rcases List.mem_filter.1 hq with ⟨hqz, hadj⟩
        obtain ⟨hp1, hp2⟩ := (mem_zipIdx_iff_idxOf hnd p).1 hp
        obtain ⟨hq1, hq2⟩ := (mem_zipIdx_iff_idxOf hnd q).1 hqz
        have hGadj : G.induced.Adj ⟨p.1, hp1⟩ ⟨q.1, hq1⟩ :=
          (Cslib.Complexity.Graph.adjBool_eq_true_iff G p.1 q.1).1 hadj
        let a' : DagVertex G.induced := ⟨⟨p.1, hp1⟩, .inl ⟨⟨q.1, hq1⟩, hGadj⟩⟩
        let b' : DagVertex G.induced := ⟨⟨q.1, hq1⟩, .inl ⟨⟨p.1, hp1⟩, hGadj.symm⟩⟩
        have ha : a = a' := dagVertexId_inj hnd (by rw [← heq1, hp2, hq2]; rfl)
        have hb : b = b' := dagVertexId_inj hnd (by rw [← heq2, hp2, hq2]; rfl)
        subst ha; subst hb
        exact Or.inr ⟨hGadj, rfl, rfl⟩
    · rintro (⟨hab, ha, hb⟩ | ⟨hGadj, ha, hb⟩)
      · left
        have hp : (a.1.1, G.vertices.idxOf a.1.1) ∈ G.vertices.zipIdx :=
          (mem_zipIdx_iff_idxOf hnd _).2 ⟨a.1.2, rfl⟩
        exact ⟨_, hp, dagVertexId G a, (hmem_t a _ hp).2 ⟨rfl, ha⟩,
          dagVertexId G b, (hmem_a b _ hp).2 ⟨congrArg Subtype.val hab.symm, hb⟩, rfl, rfl⟩
      · right
        have hp : (a.1.1, G.vertices.idxOf a.1.1) ∈ G.vertices.zipIdx :=
          (mem_zipIdx_iff_idxOf hnd _).2 ⟨a.1.2, rfl⟩
        have hq : (b.1.1, G.vertices.idxOf b.1.1) ∈ G.vertices.zipIdx :=
          (mem_zipIdx_iff_idxOf hnd _).2 ⟨b.1.2, rfl⟩
        refine ⟨_, hp, _, List.mem_filter.2 ⟨hq,
          (Cslib.Complexity.Graph.adjBool_eq_true_iff G a.1.1 b.1.1).2 hGadj⟩, ?_, ?_⟩
        · cases a with | mk va sa => dsimp only at ha; rw [ha]; rfl
        · cases b with | mk vb sb => dsimp only at hb; rw [hb]; rfl
  rw [hne_iff, hedge_iff x y, hedge_iff y x]
  change (x ≠ y ∧ _) ↔ dagGraphAdj G.induced x y
  rw [dagGraphAdj_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ((⟨h1, h2, h3⟩ | ⟨h, h1, h2⟩) | (⟨h1, h2, h3⟩ | ⟨h, h1, h2⟩))
    · exact Or.inl ⟨h1, Or.inl ⟨h2, h3⟩⟩
    · exact Or.inr ⟨h, h1, h2⟩
    · exact Or.inl ⟨h1.symm, Or.inr ⟨h3, h2⟩⟩
    · exact Or.inr ⟨h.symm, h2, h1⟩
  · rintro (⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h, h1, h2⟩)
    · exact Or.inl (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1.symm, h3, h2⟩)
    · exact Or.inl (Or.inr ⟨h, h1, h2⟩)

theorem buildDagGraph_iso_val {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup)
    (x : DagVertex G.induced) : (buildDagGraph_iso hnd x).1 = dagVertexId G x := by
  unfold buildDagGraph_iso
  rfl

end Builders

end Papers.arxiv_2602_14915
