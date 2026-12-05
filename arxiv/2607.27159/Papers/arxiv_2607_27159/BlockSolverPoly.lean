module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import Papers.arxiv_2607_27159.BlockSolver

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-time and streaming step primitives for the block list-coloring solver

This module proves polynomial-time graph conversion (`AdjGraph.ofCslibGraph`), projection
lemmas for `AdjGraph` and `ListColorInstance`, polynomial-time step callbacks for
`blockListColorDecide`, and streaming complexity bounds for `deinterleave ∘ chunkEmit`,
`singleZetaPass`, `blockZetaStep`, and `incExclAcc`.

## Main results

* `Papers.arxiv_2607_27159.computableInPolyTime_ofCslibGraph`: polynomial-time conversion from
  `Cslib.Complexity.Graph` to `AdjGraph`.
* `Papers.arxiv_2607_27159.computableInPolyTime_adjGraph_n_unary`: polynomial-time extraction
  of vertex count `G.n` in unary from `AdjGraph`.
* `Papers.arxiv_2607_27159.computableInO_deinterleave_chunkEmit`: generic streaming complexity
  of chunk-transform plus fixed-stride deinterleaving.
* `Papers.arxiv_2607_27159.computableInO_singleZetaPass`,
  `Papers.arxiv_2607_27159.computableInO_blockZetaStep`: per-pass streaming bounds for the
  block-product zeta transform.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

/-! ### Graph and `ListColorInstance` polynomial-time projections -/

/-- `G.n` is bounded by the bit-length of `AdjGraph.encAdjGraph G`. -/
theorem adjGraph_n_le_enc_length (G : AdjGraph) : G.n ≤ (AdjGraph.encAdjGraph G).length := by
  rw [AdjGraph.encAdjGraph_apply, length_encPair, encBits_apply, G.adj_length]
  rcases Nat.eq_zero_or_pos G.n with h | h
  · omega
  · have : G.n ≤ G.n * G.n := Nat.le_mul_self G.n
    omega

/-- `inst.G.n` is bounded by the bit-length of `encListColorInstance inst`. -/
theorem listColor_n_le_enc_length (inst : ListColorInstance) :
    inst.G.n ≤ (encListColorInstance inst).length := by
  rw [encListColorInstance_apply, length_encPair]
  dsimp only
  have := adjGraph_n_le_enc_length inst.G
  omega

/-- Extracting `(G.n, G.adj)` from `AdjGraph` is polynomial-time computable. -/
theorem computableInPolyTime_adjGraph_unpack :
    ComputableInPolyTime (fun G : AdjGraph => (G.n, G.adj))
      AdjGraph.encAdjGraph (encPair encNat encBits) :=
  (ComputableInPolyTime.id' (encIn := AdjGraph.encAdjGraph)).of_enc_eq fun G =>
    (AdjGraph.encAdjGraph_apply G).symm

/-- Extracting `G.n` in binary from `AdjGraph` is polynomial-time computable. -/
theorem computableInPolyTime_adjGraph_n :
    ComputableInPolyTime (fun G : AdjGraph => G.n) AdjGraph.encAdjGraph encNat :=
  (fst encNat encBits).comp computableInPolyTime_adjGraph_unpack

/-- Extracting `G.adj` from `AdjGraph` is polynomial-time computable. -/
theorem computableInPolyTime_adjGraph_adj :
    ComputableInPolyTime (fun G : AdjGraph => G.adj) AdjGraph.encAdjGraph encBits :=
  (snd encNat encBits).comp computableInPolyTime_adjGraph_unpack

/-- Extracting `G.n` in unary from `AdjGraph` is polynomial-time computable. -/
theorem computableInPolyTime_adjGraph_n_unary :
    ComputableInPolyTime (fun G : AdjGraph => G.n) AdjGraph.encAdjGraph encUnary :=
  binary_to_unary_bounded computableInPolyTime_adjGraph_n
    (ComputableInLogSpace.bitsLength.computableInPolyTime.comp computableInPolyTime_adjGraph_adj)
    fun G => by dsimp only [Function.comp_apply]; rw [G.adj_length]; exact Nat.le_mul_self G.n

private theorem computableInPolyTime_listColor_unpack :
    ComputableInPolyTime (fun inst : ListColorInstance => (inst.G, inst.lists))
      encListColorInstance (encPair AdjGraph.encAdjGraph (encList encBits)) :=
  (ComputableInPolyTime.id' (encIn := encListColorInstance)).of_enc_eq fun inst =>
    (encListColorInstance_apply inst).symm

/-- Extracting `inst.G` from `ListColorInstance` is polynomial-time computable. -/
theorem computableInPolyTime_listColor_G :
    ComputableInPolyTime (fun inst : ListColorInstance => inst.G)
      encListColorInstance AdjGraph.encAdjGraph :=
  (fst AdjGraph.encAdjGraph (encList encBits)).comp computableInPolyTime_listColor_unpack

/-- Extracting `inst.lists` from `ListColorInstance` is polynomial-time computable. -/
theorem computableInPolyTime_listColor_lists :
    ComputableInPolyTime (fun inst : ListColorInstance => inst.lists)
      encListColorInstance (encList encBits) :=
  (snd AdjGraph.encAdjGraph (encList encBits)).comp computableInPolyTime_listColor_unpack

/-- Converting `Cslib.Complexity.Graph` to `AdjGraph` is polynomial-time computable. -/
theorem computableInPolyTime_ofCslibGraph :
    ComputableInPolyTime AdjGraph.ofCslibGraph encGraph AdjGraph.encAdjGraph := by
  have hvs : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices)
      encGraph (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hn_u : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInLogSpace.listLength (encOut := encNat)).computableInPolyTime.comp hvs
  have hn_b : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encNat :=
    unary_to_binary.comp hn_u
  have hrange : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) :=
    unary_range' hn_u
  have hcell : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        p.1.1.adjBool (p.1.1.distinctVertices.getD p.1.2 0)
          (p.1.1.distinctVertices.getD p.2 0))
      (encPair (encPair encGraph encUnary) encUnary) encBool := by
    have hG : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1)
        (encPair (encPair encGraph encUnary) encUnary) encGraph :=
      (fst encGraph encUnary).comp (fst _ _)
    have hi : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary :=
      (snd encGraph encUnary).comp (fst _ _)
    have hj : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.2)
        (encPair (encPair encGraph encUnary) encUnary) encUnary :=
      snd _ _
    have hvs' := hvs.comp hG
    exact Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG
      (listGetDWithInput hvs' hi 0) (listGetDWithInput hvs' hj 0)
  have hrow : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range p.1.distinctVertices.length).map fun j =>
          p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      (encPair encGraph encUnary) encBits :=
    mapToBitsWithInput (hrange.comp (fst encGraph encUnary)) hcell
  have hadj : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => (AdjGraph.ofCslibGraph G).adj)
      encGraph encBits :=
    (flatMapToBitsWithInput hrange hrow).of_enc_eq fun G => by
      rw [AdjGraph.ofCslibGraph_adj]
  exact (hn_b.prod hadj).of_enc_eq fun G => by
    rw [AdjGraph.encAdjGraph_apply, AdjGraph.ofCslibGraph_n]

/-! ### Polynomial-time step primitives for `blockListColorDecide` -/

/-- Binary natural-number equality is polynomial-time computable. -/
theorem computableInPolyTime_natEq_binary {α : Type} {encIn : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f encIn encNat)
    (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun a => decide (f a = g a)) encIn encBool :=
  (bool_not.comp (bool_or.comp ((binary_lt' hf hg).prod (binary_lt' hg hf)))).of_enc_eq fun a => by
    congr 1; dsimp only [Function.comp_apply]
    by_cases h : f a = g a
    · simp [h]
    · rcases Nat.lt_or_gt_of_ne h with h1 | h2
      · simp [h, h1]
      · simp [h, h2]

private theorem computableInPolyTime_subBits (d : ℕ) :
    ComputableInPolyTime (fun p : List Bool × List Bool => subBits d p.1 p.2)
      (encPair encBits encBits) encBool := by
  have hpred : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × ℕ => !p.1.1.getD p.2 false || p.1.2.getD p.2 false)
      (encPair (encPair encBits encBits) encUnary) encBool :=
    (bool_or.comp
      ((bool_not.comp
        (bitsGetDWithInput ((fst encBits encBits).comp (fst _ _)) (snd _ _) false)).prod
        (bitsGetDWithInput ((snd encBits encBits).comp (fst _ _)) (snd _ _) false))).of_enc_eq
      fun _ => rfl
  exact (allWithInput (list := fun _ : List Bool × List Bool => List.range d)
    (const (List.range d)) hpred).of_enc_eq fun p => by rw [subBits_eq]

private theorem computableInPolyTime_eqConstBits (target : List Bool) :
    ComputableInPolyTime (fun bs : List Bool => decide (bs = target)) encBits encBool := by
  have hlen : ComputableInPolyTime (fun bs : List Bool => decide (bs.length = target.length))
      encBits encBool :=
    unary_beq (ComputableInLogSpace.bitsLength.computableInPolyTime) (const target.length)
  have hsub1 : ComputableInPolyTime (fun bs : List Bool => subBits target.length bs target)
      encBits encBool :=
    (computableInPolyTime_subBits target.length).comp (id'.prod (const target))
  have hsub2 : ComputableInPolyTime (fun bs : List Bool => subBits target.length target bs)
      encBits encBool :=
    (computableInPolyTime_subBits target.length).comp ((const target).prod id')
  exact (bool_and' hlen (bool_and' hsub1 hsub2)).of_enc_eq fun bs => by
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, subBits_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro rfl
      refine ⟨rfl, fun i _ => ?_, fun i _ => ?_⟩ <;> cases bs.getD i false <;> simp
    · rintro ⟨hl, h1, h2⟩
      refine List.ext_getElem hl fun i hi1 hi2 => ?_
      have a1 := h1 i hi2
      have a2 := h2 i hi2
      rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at a1 a2
      cases hbi : bs[i] <;> cases hti : target[i] <;> simp_all

private theorem computableInPolyTime_blockLe (d : ℕ) :
    ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) => blockLe d p.1 p.2.1 p.2.2)
      (encPair encBool (encPair encBits encBits)) encBool := by
  let enc := encPair encBool (encPair encBits encBits)
  have hA : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) => p.1) enc encBool :=
    fst _ _
  have hP : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) => p.2.1) enc encBits :=
    (fst encBits encBits).comp (snd _ _)
  have hY : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) => p.2.2) enc encBits :=
    (snd encBits encBits).comp (snd _ _)
  have hsub : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) => subBits d p.2.1 p.2.2)
      enc encBool :=
    (computableInPolyTime_subBits d).comp (hP.prod hY)
  have heq : ComputableInPolyTime
      (fun p : Bool × (List Bool × List Bool) =>
        decide (p.2.1 = true :: List.replicate (d - 1) false)) enc encBool :=
    (computableInPolyTime_eqConstBits (true :: List.replicate (d - 1) false)).comp hP
  have hp0 : ComputableInPolyTime (fun p : Bool × (List Bool × List Bool) => !p.2.1.getD 0 false)
      enc encBool :=
    bool_not.comp (bitsGetDWithInput hP (const 0) false)
  exact (hA.ite hsub (bool_or.comp (heq.prod (bool_and' hp0 hsub)))).of_enc_eq fun p => by
    rw [blockLe_eq]; rfl

private theorem computableInPolyTime_decodeBlock (d : ℕ) :
    ComputableInPolyTime (fun p : Bool × List Bool => decodeBlock d p.1 p.2)
      (encPair encBool encBits) (encOption encBits) := by
  have hA : ComputableInPolyTime (fun p : Bool × List Bool => p.1)
      (encPair encBool encBits) encBool := fst _ _
  have hB : ComputableInPolyTime (fun p : Bool × List Bool => p.2)
      (encPair encBool encBits) encBits := snd _ _
  have heq : ComputableInPolyTime
      (fun p : Bool × List Bool => decide (p.2 = true :: List.replicate (d - 1) false))
      (encPair encBool encBits) encBool :=
    (computableInPolyTime_eqConstBits (true :: List.replicate (d - 1) false)).comp hB
  have hb0 : ComputableInPolyTime (fun p : Bool × List Bool => !p.2.getD 0 false)
      (encPair encBool encBits) encBool :=
    bool_not.comp (bitsGetDWithInput hB (const 0) false)
  have hsomeB : ComputableInPolyTime (fun p : Bool × List Bool => some p.2)
      (encPair encBool encBits) (encOption encBits) :=
    (optionSome encBits).comp hB
  have hbody := hA.ite hsomeB (heq.ite (const (some (List.replicate d false)))
    (hb0.ite hsomeB (const none)))
  exact hbody.of_enc_eq fun p => by rw [decodeBlock_eq]

private theorem computableInPolyTime_validDecodedSet (d c : ℕ) :
    ComputableInPolyTime
      (fun p : (ListColorInstance × ℕ) × List Bool => validDecodedSet d p.1.1 p.1.2 c p.2)
      (encPair (encPair encListColorInstance encUnary) encBits) encBool := by
  let enc := encPair (encPair encListColorInstance encUnary) encBits
  have hinst : ComputableInPolyTime (fun p : (ListColorInstance × ℕ) × List Bool => p.1.1)
      enc encListColorInstance := (fst _ _).comp (fst _ _)
  have hm : ComputableInPolyTime (fun p : (ListColorInstance × ℕ) × List Bool => p.1.2)
      enc encUnary := (snd _ _).comp (fst _ _)
  have hbs : ComputableInPolyTime (fun p : (ListColorInstance × ℕ) × List Bool => p.2)
      enc encBits := snd _ _
  have hG : ComputableInPolyTime (fun p : (ListColorInstance × ℕ) × List Bool => p.1.1.G)
      enc AdjGraph.encAdjGraph := computableInPolyTime_listColor_G.comp hinst
  have hlists : ComputableInPolyTime (fun p : (ListColorInstance × ℕ) × List Bool => p.1.1.lists)
      enc (encList encBits) := computableInPolyTime_listColor_lists.comp hinst
  have hn : ComputableInPolyTime (fun p : (ListColorInstance × ℕ) × List Bool => p.1.1.G.n)
      enc encUnary := computableInPolyTime_adjGraph_n_unary.comp hG
  have hadj : ComputableInPolyTime (fun p : (ListColorInstance × ℕ) × List Bool => p.1.1.G.adj)
      enc encBits := computableInPolyTime_adjGraph_adj.comp hG
  have hdecJ : ComputableInPolyTime
      (fun q : ((ListColorInstance × ℕ) × List Bool) × ℕ =>
        decodeBlock d ((q.1.1.1.lists.getD (q.2 * d) []).getD c false)
          ((q.1.2.drop (q.2 * d)).take d))
      (encPair enc encUnary) (encOption encBits) := by
    have hjd : ComputableInPolyTime
        (fun q : ((ListColorInstance × ℕ) × List Bool) × ℕ => q.2 * d)
        (encPair enc encUnary) encUnary :=
      unary_mul.comp ((snd enc encUnary).prod (const d))
    have hallow : ComputableInPolyTime
        (fun q : ((ListColorInstance × ℕ) × List Bool) × ℕ =>
          (q.1.1.1.lists.getD (q.2 * d) []).getD c false)
        (encPair enc encUnary) encBool :=
      bitsGetDWithInput (listGetDWithInput (hlists.comp (fst enc encUnary)) hjd []) (const c) false
    have hslice : ComputableInPolyTime
        (fun q : ((ListColorInstance × ℕ) × List Bool) × ℕ => (q.1.2.drop (q.2 * d)).take d)
        (encPair enc encUnary) encBits :=
      bitsTakeWithInput (bitsDropWithInput (hbs.comp (fst enc encUnary)) hjd) (const d)
    exact (computableInPolyTime_decodeBlock d).comp (hallow.prod hslice)
  have hokBlocks : ComputableInPolyTime
      (fun p : (ListColorInstance × ℕ) × List Bool =>
        (List.range p.1.2).all fun j =>
          (decodeBlock d ((p.1.1.lists.getD (j * d) []).getD c false)
            ((p.2.drop (j * d)).take d)).isSome)
      enc encBool :=
    allWithInput (unary_range' hm) (optionIsSome hdecJ)
  have hrealBs : ComputableInPolyTime
      (fun p : (ListColorInstance × ℕ) × List Bool =>
        ((List.range p.1.2).flatMap fun j =>
          (decodeBlock d ((p.1.1.lists.getD (j * d) []).getD c false)
            ((p.2.drop (j * d)).take d)).getD []) ++ p.2.drop (p.1.2 * d))
      enc encBits :=
    bitsAppend
      (flatMapToBitsWithInput (unary_range' hm) (optionGetDWithInput hdecJ (const [])))
      (bitsDropWithInput hbs (unary_mul.comp (hm.prod (const d))))
  have hokLists : ComputableInPolyTime
      (fun p : (ListColorInstance × ℕ) × List Bool =>
        (List.range p.1.1.G.n).all fun u =>
          !((((List.range p.1.2).flatMap fun j =>
              (decodeBlock d ((p.1.1.lists.getD (j * d) []).getD c false)
                ((p.2.drop (j * d)).take d)).getD []) ++ p.2.drop (p.1.2 * d)).getD u false) ||
            (p.1.1.lists.getD u []).getD c false)
      enc encBool :=
    allWithInput (unary_range' hn)
      (bool_or.comp
        ((bool_not.comp (bitsGetDWithInput (hrealBs.comp (fst enc encUnary)) (snd enc encUnary)
          false)).prod
          (bitsGetDWithInput (listGetDWithInput (hlists.comp (fst enc encUnary))
            (snd enc encUnary) []) (const c) false)))
  have hokIndepInner : ComputableInPolyTime
      (fun q : (((ListColorInstance × ℕ) × List Bool) × ℕ) × ℕ =>
        !((((List.range q.1.1.1.2).flatMap fun j =>
              (decodeBlock d ((q.1.1.1.1.lists.getD (j * d) []).getD c false)
                ((q.1.1.2.drop (j * d)).take d)).getD []) ++
            q.1.1.2.drop (q.1.1.1.2 * d)).getD q.2 false) ||
          !q.1.1.1.1.G.adj.getD (q.1.2 * q.1.1.1.1.G.n + q.2) false)
      (encPair (encPair enc encUnary) encUnary) encBool := by
    have hp : ComputableInPolyTime
        (fun q : (((ListColorInstance × ℕ) × List Bool) × ℕ) × ℕ => q.1.1)
        (encPair (encPair enc encUnary) encUnary) enc := (fst _ _).comp (fst _ _)
    have hu : ComputableInPolyTime
        (fun q : (((ListColorInstance × ℕ) × List Bool) × ℕ) × ℕ => q.1.2)
        (encPair (encPair enc encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
    have hv : ComputableInPolyTime
        (fun q : (((ListColorInstance × ℕ) × List Bool) × ℕ) × ℕ => q.2)
        (encPair (encPair enc encUnary) encUnary) encUnary := snd _ _
    exact bool_or.comp
      ((bool_not.comp (bitsGetDWithInput (hrealBs.comp hp) hv false)).prod
        (bool_not.comp (bitsGetDWithInput (hadj.comp hp)
          (unary_add' (unary_mul.comp (hu.prod (hn.comp hp))) hv) false)))
  have hokIndep : ComputableInPolyTime
      (fun p : (ListColorInstance × ℕ) × List Bool =>
        (List.range p.1.1.G.n).all fun u =>
          !((((List.range p.1.2).flatMap fun j =>
              (decodeBlock d ((p.1.1.lists.getD (j * d) []).getD c false)
                ((p.2.drop (j * d)).take d)).getD []) ++ p.2.drop (p.1.2 * d)).getD u false) ||
            (List.range p.1.1.G.n).all fun v =>
              !(((List.range p.1.2).flatMap fun j =>
                  (decodeBlock d ((p.1.1.lists.getD (j * d) []).getD c false)
                    ((p.2.drop (j * d)).take d)).getD []) ++
                  p.2.drop (p.1.2 * d)).getD v false ||
                !p.1.1.G.adj.getD (u * p.1.1.G.n + v) false)
      enc encBool :=
    allWithInput (unary_range' hn)
      (bool_or.comp
        ((bool_not.comp (bitsGetDWithInput (hrealBs.comp (fst enc encUnary)) (snd enc encUnary)
          false)).prod
          (allWithInput (unary_range' (hn.comp (fst enc encUnary))) hokIndepInner)))
  exact ((bool_not.comp hokBlocks).ite (const false) (bool_and' hokLists hokIndep)).of_enc_eq
    fun p => by rw [validDecodedSet_eq]; rfl

/-- `initBlockRow k d` is polynomial-time computable. -/
theorem computableInPolyTime_initBlockRow (k d : ℕ) :
    ComputableInPolyTime
      (fun p : (ListColorInstance × ℕ) × List Bool => initBlockRow k d p.1.1 p.1.2 p.2)
      (encPair (encPair encListColorInstance encUnary) encBits) encBlockRow := by
  have hvals : ComputableInPolyTime
      (fun p : (ListColorInstance × ℕ) × List Bool =>
        (List.range k).map fun c => if validDecodedSet d p.1.1 p.1.2 c p.2 then (1 : ℕ) else 0)
      (encPair (encPair encListColorInstance encUnary) encBits) (encList encNat) :=
    mapConst (List.range k) fun c _ =>
      (computableInPolyTime_validDecodedSet d c).ite (const 1) (const 0)
  exact ((snd (encPair encListColorInstance encUnary) encBits).prod hvals).of_enc_eq fun p => by
    rw [encBlockRow_apply, initBlockRow_eq]

private theorem computableInPolyTime_rotR_iter :
    ∀ d : ℕ, ComputableInPolyTime (rotR^[d]) encBits encBits
  | 0 => id'
  | d + 1 =>
    (computableInPolyTime_rotR.comp (computableInPolyTime_rotR_iter d)).of_enc_eq fun bs => by
      rw [Function.comp_apply, Function.iterate_succ_apply']

private theorem computableInPolyTime_singleZetaChunk (k : ℕ) :
    ComputableInPolyTime (singleZetaChunk k)
      (encPair encUnit (encList encBlockRow)) (encList encBlockRow) := by
  let enc := encPair encUnit (encList encBlockRow)
  have hL : ComputableInPolyTime (fun q : Unit × List BlockRow => q.2) enc (encList encBlockRow) :=
    snd _ _
  have hr0 : ComputableInPolyTime (fun q : Unit × List BlockRow => q.2.getD 0 ([], []))
      enc encBlockRow := listGetDWithInput hL (const 0) ([], [])
  have hr1 : ComputableInPolyTime (fun q : Unit × List BlockRow => q.2.getD 1 ([], []))
      enc encBlockRow := listGetDWithInput hL (const 1) ([], [])
  have hr0p : ComputableInPolyTime (fun q : Unit × List BlockRow => q.2.getD 0 ([], []))
      enc (encPair encBits (encList encNat)) := hr0.of_enc_eq fun _ => by rw [encBlockRow_apply]
  have hr1p : ComputableInPolyTime (fun q : Unit × List BlockRow => q.2.getD 1 ([], []))
      enc (encPair encBits (encList encNat)) := hr1.of_enc_eq fun _ => by rw [encBlockRow_apply]
  have hk0 := computableInPolyTime_rotR.comp ((fst encBits (encList encNat)).comp hr0p)
  have hv0 := (snd encBits (encList encNat)).comp hr0p
  have hk1 := computableInPolyTime_rotR.comp ((fst encBits (encList encNat)).comp hr1p)
  have hv1 := (snd encBits (encList encNat)).comp hr1p
  have hout0 : ComputableInPolyTime
      (fun q : Unit × List BlockRow => (rotR (q.2.getD 0 ([], [])).1, (q.2.getD 0 ([], [])).2))
      enc encBlockRow := (hk0.prod hv0).of_enc_eq fun _ => by rw [encBlockRow_apply]; rfl
  have hvsum : ComputableInPolyTime
      (fun q : Unit × List BlockRow =>
        (List.range k).map fun c =>
          (q.2.getD 0 ([], [])).2.getD c 0 + (q.2.getD 1 ([], [])).2.getD c 0)
      enc (encList encNat) :=
    mapConst (List.range k) fun c _ =>
      binary_add' (listGetDWithInput hv0 (const c) 0) (listGetDWithInput hv1 (const c) 0)
  have hout1 : ComputableInPolyTime
      (fun q : Unit × List BlockRow =>
        (rotR (q.2.getD 1 ([], [])).1,
          (List.range k).map fun c =>
            (q.2.getD 0 ([], [])).2.getD c 0 + (q.2.getD 1 ([], [])).2.getD c 0))
      enc encBlockRow := (hk1.prod hvsum).of_enc_eq fun _ => by rw [encBlockRow_apply]; rfl
  exact (hout0.cons' (hout1.cons' (const []))).of_enc_eq fun q => by
    rw [singleZetaChunk_eq]

private theorem computableInPolyTime_blockZetaChunk (k d : ℕ) :
    ComputableInPolyTime (blockZetaChunk k d)
      (encPair (encPair encListColorInstance (encPair encUnary encUnary)) (encList encBlockRow))
      (encList encBlockRow) := by
  let encP := encPair encListColorInstance (encPair encUnary encUnary)
  let enc := encPair encP (encList encBlockRow)
  let B := 2 ^ d - 1
  let pats := nonemptyPatterns d
  have hlists : ComputableInPolyTime
      (fun q : (ListColorInstance × ℕ × ℕ) × List BlockRow => q.1.1.lists)
      enc (encList encBits) :=
    computableInPolyTime_listColor_lists.comp ((fst _ _).comp (fst _ _))
  have hm : ComputableInPolyTime
      (fun q : (ListColorInstance × ℕ × ℕ) × List BlockRow => q.1.2.1)
      enc encUnary := (fst encUnary encUnary).comp ((snd _ _).comp (fst _ _))
  have hp : ComputableInPolyTime
      (fun q : (ListColorInstance × ℕ × ℕ) × List BlockRow => q.1.2.2)
      enc encUnary := (snd encUnary encUnary).comp ((snd _ _).comp (fst _ _))
  have hj : ComputableInPolyTime
      (fun q : (ListColorInstance × ℕ × ℕ) × List BlockRow => q.1.2.1 - 1 - q.1.2.2)
      enc encUnary := unary_sub' (unary_sub' hm (const 1)) hp
  have hL : ComputableInPolyTime
      (fun q : (ListColorInstance × ℕ × ℕ) × List BlockRow => q.2)
      enc (encList encBlockRow) := snd _ _
  have hbody := mapConst (List.range B) fun yIdx _ => by
    have hrowY : ComputableInPolyTime
        (fun q : (ListColorInstance × ℕ × ℕ) × List BlockRow => q.2.getD yIdx ([], []))
        enc (encPair encBits (encList encNat)) :=
      (listGetDWithInput hL (const yIdx) ([], [])).of_enc_eq fun _ => by rw [encBlockRow_apply]
    have hnewKey := (computableInPolyTime_rotR_iter d).comp ((fst _ _).comp hrowY)
    have hnewVals : ComputableInPolyTime
        (fun q : (ListColorInstance × ℕ × ℕ) × List BlockRow =>
          (List.range k).map fun c =>
            ((List.range B).map fun tIdx =>
              if blockLe d ((q.1.1.lists.getD ((q.1.2.1 - 1 - q.1.2.2) * d) []).getD c false)
                (pats.getD tIdx []) (pats.getD yIdx []) then
                (q.2.getD tIdx ([], [])).2.getD c 0
              else 0).sum)
        enc (encList encNat) :=
      mapConst (List.range k) fun c _ => by
        have hallow : ComputableInPolyTime
            (fun q : (ListColorInstance × ℕ × ℕ) × List BlockRow =>
              (q.1.1.lists.getD ((q.1.2.1 - 1 - q.1.2.2) * d) []).getD c false)
            enc encBool :=
          bitsGetDWithInput
            (listGetDWithInput hlists (unary_mul.comp (hj.prod (const d))) []) (const c) false
        have hterms : ComputableInPolyTime
            (fun q : (ListColorInstance × ℕ × ℕ) × List BlockRow =>
              (List.range B).map fun tIdx =>
                if blockLe d ((q.1.1.lists.getD ((q.1.2.1 - 1 - q.1.2.2) * d) []).getD c false)
                  (pats.getD tIdx []) (pats.getD yIdx []) then
                  (q.2.getD tIdx ([], [])).2.getD c 0
                else 0)
            enc (encList encNat) :=
          mapConst (List.range B) fun tIdx _ => by
            have hcond := (computableInPolyTime_blockLe d).comp
              (hallow.prod ((const (pats.getD tIdx [])).prod (const (pats.getD yIdx []))))
            have hrowT : ComputableInPolyTime
                (fun q : (ListColorInstance × ℕ × ℕ) × List BlockRow => q.2.getD tIdx ([], []))
                enc (encPair encBits (encList encNat)) :=
              (listGetDWithInput hL (const tIdx) ([], [])).of_enc_eq fun _ => by
                rw [encBlockRow_apply]
            have hvalT := listGetDWithInput ((snd _ _).comp hrowT) (const c) 0
            exact hcond.ite hvalT (const 0)
        exact binary_sum.comp hterms
    exact (hnewKey.prod hnewVals).of_enc_eq fun _ => by rw [encBlockRow_apply]
  exact hbody.of_enc_eq fun q => by rw [blockZetaChunk_eq]; rfl

private theorem computableInPolyTime_prodTake :
    ∀ k : ℕ, ComputableInPolyTime (fun vals : List ℕ => prodTake vals k) (encList encNat) encNat
  | 0 => (const 1).of_enc_eq fun _ => by rw [prodTake_zero]
  | k + 1 =>
    (binary_mul.comp ((computableInPolyTime_prodTake k).prod
      (listGetDWithInput id' (const k) 0))).of_enc_eq fun vals => by
        rw [prodTake_succ]; rfl

private theorem headD_natBits_eq_decide_odd (m : ℕ) :
    (!(Nat.bits m).headD false) = decide (m % 2 = 0) := by
  induction m using Nat.binaryRec with
  | zero => simp
  | bit b m _ =>
    by_cases h : b = false ∧ m = 0
    · rcases h with ⟨rfl, rfl⟩; simp
    · rw [Nat.bits_append_bit _ _ (fun hm => by subst hm; cases b <;> simp_all)]
      cases b <;> simp [Nat.bit_val]

/-- `incExclAcc k` transition is polynomial-time computable. -/
theorem computableInPolyTime_incExclAcc (k : ℕ) :
    ComputableInPolyTime
      (fun q : (ℕ × IntPair) × BlockRow => (q.1.1, incExclAcc k q.1.1 q.1.2 q.2))
      (encPair (encPair encUnary encIntPair) encBlockRow) (encPair encUnary encIntPair) := by
  let encS := encPair encUnary encIntPair
  let enc := encPair encS encBlockRow
  have hn : ComputableInPolyTime (fun q : (ℕ × IntPair) × BlockRow => q.1.1) enc encUnary :=
    (fst encUnary encIntPair).comp (fst _ _)
  have hacc1 : ComputableInPolyTime (fun q : (ℕ × IntPair) × BlockRow => q.1.2.1) enc encNat :=
    (fst encNat encNat).comp ((snd encUnary encIntPair).comp (fst _ _))
  have hacc2 : ComputableInPolyTime (fun q : (ℕ × IntPair) × BlockRow => q.1.2.2) enc encNat :=
    (snd encNat encNat).comp ((snd encUnary encIntPair).comp (fst _ _))
  have hrp : ComputableInPolyTime (fun q : (ℕ × IntPair) × BlockRow => q.2)
      enc (encPair encBits (encList encNat)) :=
    (snd encS encBlockRow).of_enc_eq fun _ => by rw [encBlockRow_apply]
  have hr1 := (fst encBits (encList encNat)).comp hrp
  have hr2 := (snd encBits (encList encNat)).comp hrp
  have hp := (computableInPolyTime_prodTake k).comp hr2
  have hdiff_b : ComputableInPolyTime
      (fun q : (ℕ × IntPair) × BlockRow => q.1.1 - bitWeight q.2.1) enc encNat :=
    unary_to_binary.comp (unary_sub' hn (computableInPolyTime_bitWeight.comp hr1))
  have heven : ComputableInPolyTime
      (fun q : (ℕ × IntPair) × BlockRow => decide ((q.1.1 - bitWeight q.2.1) % 2 = 0))
      enc encBool :=
    (bool_not.comp ((ComputableInLogSpace.bitsHeadD false).computableInPolyTime.comp
      (natBits.comp hdiff_b))).of_enc_eq fun q => by
        dsimp only [Function.comp_apply]
        rw [headD_natBits_eq_decide_odd]
  have hnextAcc := heven.ite ((binary_add' hacc1 hp).prod hacc2) (hacc1.prod (binary_add' hacc2 hp))
  exact (hn.prod hnextAcc).of_enc_eq fun q => by rw [incExclAcc_eq]; rfl

/-! ### Encoding-length and per-step complexity bounds -/

/-- Encoding length bound for a `BlockRow`. -/
theorem length_encBlockRow_le {n k P : ℕ} {r : BlockRow}
    (h1 : r.1.length = n) (h2 : r.2.length = k) (hv : ∀ v ∈ r.2, v < 2 ^ P) :
    (encBlockRow r).length ≤ 2 * n + 1 + k * (2 * (P + 1) + 1) := by
  rw [encBlockRow_apply, length_encPair, encBits_apply, h1]
  have hL := length_encList_le encNat r.2 (b := P) fun v hvm =>
    length_encNat_le_of_lt_two_pow (hv v hvm)
  rw [h2] at hL
  have hstep : k * (2 * P + 1) ≤ k * (2 * (P + 1) + 1) := Nat.mul_le_mul_left k (by omega)
  omega

/-- `(2 ^ d - 1) ^ m * 2 ^ r ≤ 2 ^ n` whenever `m * d + r = n`. -/
theorem block_cap_le_two_pow {d m r n : ℕ} (hnr : m * d + r = n) :
    (2 ^ d - 1) ^ m * 2 ^ r ≤ 2 ^ n := by
  calc (2 ^ d - 1) ^ m * 2 ^ r
      ≤ (2 ^ d) ^ m * 2 ^ r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) m)
    _ = 2 ^ (d * m) * 2 ^ r := by rw [← pow_mul]
    _ = 2 ^ (m * d + r) := by rw [Nat.mul_comm d m, ← pow_add]
    _ = 2 ^ n := by rw [hnr]

/-- Combined streaming complexity of `deinterleave B ∘ chunkEmit B f`. -/
theorem computableInO_deinterleave_chunkEmit {α π β : Type}
    {encA : α ↪ List Bool} {encP : π ↪ List Bool} {encB : β ↪ List Bool}
    {B : ℕ} (hB : 0 < B) {f : π × List α → List β}
    (hf : ComputableInPolyTime f (encPair encP (encList encA)) (encList encB)) :
    ∃ e, ComputableInO
      (fun q : π × List α => deinterleave B (chunkEmit B f q.1 q.2))
      (encPair encP (encList encA)) (encList encB)
      (fun q => (encPair encP (encList encA) q).length +
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ e)
      (fun q => (encPair encP (encList encA) q).length +
        (q.2.length + 1) *
          ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) ^ e) := by
  obtain ⟨d1, hch⟩ := computableInO_chunkEmit (encA := encA) (encP := encP) (encB := encB) hB hf
  obtain ⟨d2, hde⟩ := computableInO_deinterleave (encA := encB) hB
  obtain ⟨cf, df, hcf⟩ := hf.polyBounded_length.exists_le
  have hcf' : ∀ p buf, (encList encB (f (p, buf))).length ≤
      (cf + 1) * ((encPair encP (encList encA) (p, buf)).length + 1) ^ df := fun p buf =>
    (hcf (p, buf)).trans (Nat.mul_le_mul_right _ (Nat.le_succ cf))
  have hchunk_bd : ∀ q : π × List α,
      let M := (encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1
      let cap := (cf + 1) * ((2 * B + 4) * M) ^ df
      (chunkEmit B f q.1 q.2).length ≤ q.2.length * cap ∧
      (encList encB (chunkEmit B f q.1 q.2)).length ≤ q.2.length * cap ∧
      listMax (fun b => (encB b).length) (chunkEmit B f q.1 q.2) ≤ cap := fun q => by
    refine chunkEmit_bounds (encA := encA) (encB := encB) hB q.1 q.2 fun buf hbl hbm => ?_
    have hpair_le : (encPair encP (encList encA) (q.1, buf)).length + 1 ≤
        (2 * B + 4) * ((encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1) := by
      rw [length_encPair]
      have hblen := (length_encList_le encA buf hbm).trans (Nat.mul_le_mul_right _ hbl)
      nlinarith
    exact (hcf' q.1 buf).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair_le df))
  let e := max d1 ((d2 + 1) * df) + 1
  let K0 := (cf + 1) * (2 * B + 4) ^ df
  let K := 2 * (K0 + 1) ^ (d2 + 1) + 4
  refine ⟨e, (hde.comp hch).mono K (fun q => ?_) (fun q => ?_)⟩
  all_goals
    set A := (encPair encP (encList encA) q).length
    set M := (encP q.1).length + listMax (fun a => (encA a).length) q.2 + 1
    set C := chunkEmit B f q.1 q.2
    obtain ⟨hCl, hCe, hCm⟩ := hchunk_bd q
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have hcap_eq : (cf + 1) * ((2 * B + 4) * M) ^ df = K0 * M ^ df := by
      dsimp only [K0]; rw [Nat.mul_pow, ← mul_assoc]
    rw [hcap_eq] at hCl hCe hCm
    have hK0_pos : 1 ≤ K0 := Nat.mul_pos (Nat.succ_pos cf) (Nat.pow_pos (by omega))
    have hMd1 : M ^ d1 ≤ M ^ e := Nat.pow_le_pow_right hM1 (by omega)
    have hCmax1 : listMax (fun b => (encB b).length) C + 1 ≤ (K0 + 1) * M ^ df := by
      have h1 : 1 ≤ M ^ df := Nat.one_le_pow df M hM1
      have h2 : K0 * M ^ df + M ^ df = (K0 + 1) * M ^ df := by ring
      dsimp only [C]; omega
    have hCpow : (listMax (fun b => (encB b).length) C + 1) ^ d2 ≤
        (K0 + 1) ^ d2 * M ^ (d2 * df) := by
      calc _ ≤ ((K0 + 1) * M ^ df) ^ d2 := Nat.pow_le_pow_left hCmax1 d2
        _ = (K0 + 1) ^ d2 * (M ^ df) ^ d2 := Nat.mul_pow _ _ _
        _ = (K0 + 1) ^ d2 * M ^ (d2 * df) := by rw [← pow_mul, Nat.mul_comm df d2]
    have hCl1 : C.length + 1 ≤ (q.2.length + 1) * (K0 + 1) * M ^ df := by
      have h1 : 1 ≤ M ^ df := Nat.one_le_pow df M hM1
      have h2 : (q.2.length + 1) * (K0 + 1) * M ^ df =
          q.2.length * (K0 * M ^ df) + q.2.length * M ^ df + K0 * M ^ df + M ^ df := by ring
      dsimp only [C]; omega
    have hde_term : (C.length + 1) * (listMax (fun b => (encB b).length) C + 1) ^ d2 ≤
        (K0 + 1) ^ (d2 + 1) * ((q.2.length + 1) * M ^ e) := by
      have hexp : M ^ ((d2 + 1) * df) ≤ M ^ e := Nat.pow_le_pow_right hM1 (by omega)
      have hexp_eq : M ^ ((d2 + 1) * df) = M ^ df * M ^ (d2 * df) := by
        rw [Nat.add_mul, one_mul, pow_add, mul_comm (M ^ df)]
      calc _ ≤ ((q.2.length + 1) * (K0 + 1) * M ^ df) * ((K0 + 1) ^ d2 * M ^ (d2 * df)) :=
            Nat.mul_le_mul hCl1 hCpow
        _ = (K0 + 1) ^ (d2 + 1) * ((q.2.length + 1) * (M ^ df * M ^ (d2 * df))) := by
            rw [pow_succ']; ring
        _ = (K0 + 1) ^ (d2 + 1) * ((q.2.length + 1) * M ^ ((d2 + 1) * df)) := by rw [hexp_eq]
        _ ≤ (K0 + 1) ^ (d2 + 1) * ((q.2.length + 1) * M ^ e) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hexp)
    have hCe_term : (encList encB C).length ≤ K0 * ((q.2.length + 1) * M ^ e) := by
      have hMdf : M ^ df ≤ M ^ e :=
        Nat.pow_le_pow_right hM1 (by
          have : df ≤ (d2 + 1) * df := Nat.le_mul_of_pos_left df (Nat.succ_pos d2)
          omega)
      calc _ ≤ q.2.length * (K0 * M ^ df) := hCe
        _ ≤ (q.2.length + 1) * (K0 * M ^ e) := Nat.mul_le_mul (Nat.le_succ _)
            (Nat.mul_le_mul_left _ hMdf)
        _ = K0 * ((q.2.length + 1) * M ^ e) := by ring
    have hK0_le : K0 ≤ (K0 + 1) ^ (d2 + 1) :=
      (Nat.le_succ K0).trans (Nat.le_self_pow (Nat.succ_ne_zero d2) (K0 + 1))
    set T := (q.2.length + 1) * M ^ e
    have hch_term : (q.2.length + 1) * M ^ d1 ≤ T := Nat.mul_le_mul_left _ hMd1
    have hK_A : A ≤ K * A := Nat.le_mul_of_pos_left A (by dsimp only [K]; omega)
    have hK_T : (1 + K0 + (K0 + 1) ^ (d2 + 1)) * T ≤ K * T :=
      Nat.mul_le_mul_right T (by dsimp only [K]; omega)
    have hdist : (1 + K0 + (K0 + 1) ^ (d2 + 1)) * T = T + K0 * T + (K0 + 1) ^ (d2 + 1) * T := by
      ring
    have hKdist : K * (A + T + 1) = K * A + K * T + K := by ring
    omega

/-- Streaming complexity of one remainder zeta pass `singleZetaPass k`. -/
theorem computableInO_singleZetaPass (k : ℕ) :
    ∃ e, ComputableInO (singleZetaPass k) (encList encBlockRow) (encList encBlockRow)
      (fun L => (encList encBlockRow L).length +
        (L.length + 1) * (listMax (fun r => (encBlockRow r).length) L + 1) ^ e)
      (fun L => (encList encBlockRow L).length +
        (L.length + 1) * (listMax (fun r => (encBlockRow r).length) L + 1) ^ e) := by
  obtain ⟨e, h⟩ := computableInO_deinterleave_chunkEmit (encA := encBlockRow) (encP := encUnit)
    (encB := encBlockRow) (by decide : 0 < 2) (computableInPolyTime_singleZetaChunk k)
  have hwrap : ComputableInO (fun L : List BlockRow => ((), L))
      (encList encBlockRow) (encPair encUnit (encList encBlockRow))
      (fun L => (encList encBlockRow L).length) (fun L => (encList encBlockRow L).length) :=
    ((ComputableInO.const (encIn := encList encBlockRow) (encMid := encUnit) ()).prod
      (ComputableInO.id' (encMid := encList encBlockRow))).mono 2
      (fun _ => by omega) (fun _ => by omega)
  refine ⟨e, ((h.comp hwrap).of_enc_eq fun L => by rw [singleZetaPass_eq]; rfl).mono 4
    (fun L => ?_) (fun L => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply]
    rw [length_encPair, encUnit_apply, List.length_nil, Nat.mul_zero, zero_add, zero_add]
    dsimp only [Prod.snd]
    omega

/-- Streaming complexity of one block zeta pass `blockZetaStep k d`. -/
theorem computableInO_blockZetaStep (k d : ℕ) (hd : 1 ≤ d) :
    let encP := encPair encListColorInstance (encPair encUnary encUnary)
    let encSt := encPair encP (encList encBlockRow)
    ∃ e, ComputableInO (blockZetaStep k d) encSt encSt
      (fun st => (encSt st).length +
        (st.2.length + 1) *
          ((encP st.1).length + listMax (fun r => (encBlockRow r).length) st.2 + 1) ^ e)
      (fun st => (encSt st).length +
        (st.2.length + 1) *
          ((encP st.1).length + listMax (fun r => (encBlockRow r).length) st.2 + 1) ^ e) := by
  intro encP encSt
  have hB : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  obtain ⟨e1, hbody⟩ := computableInO_deinterleave_chunkEmit (encA := encBlockRow) (encP := encP)
    (encB := encBlockRow) hB (computableInPolyTime_blockZetaChunk k d)
  have hbump_p : ComputableInPolyTime
      (fun p : ListColorInstance × ℕ × ℕ => (p.1, p.2.1, p.2.2 + 1)) encP encP :=
    (fst _ _).prod (((fst _ _).comp (snd _ _)).prod (unary_add' ((snd _ _).comp (snd _ _))
      (const 1)))
  obtain ⟨Tb, Sb, hTb, hSb, hb⟩ := hbump_p.exists_computableInO
  have hpb : PolyBounded (fun p : ListColorInstance × ℕ × ℕ => (encP p).length)
      (fun p => Tb p + Sb p) := hTb.add hSb
  obtain ⟨cb, db, hcb⟩ := hpb.exists_le
  have hbump : ComputableInO
      (fun st : (ListColorInstance × ℕ × ℕ) × List BlockRow =>
        (st.1.1, st.1.2.1, st.1.2.2 + 1)) encSt encP
      (fun st => (encSt st).length + Tb st.1) (fun st => (encSt st).length + Sb st.1) :=
    (hb.comp (ComputableInO.fst encP (encList encBlockRow))).mono 2
      (fun _ => by dsimp only [encSt]; omega) (fun _ => by dsimp only [encSt]; omega)
  let e := max e1 db
  refine ⟨e, ((hbump.prod hbody).of_enc_eq fun st => by rw [blockZetaStep_eq]).mono (cb + 4)
    (fun st => ?_) (fun st => ?_)⟩
  all_goals
    set A := (encSt st).length
    set M := (encP st.1).length + listMax (fun r => (encBlockRow r).length) st.2 + 1
    have hM1 : 1 ≤ M := by dsimp only [M]; omega
    have h1 := hcb st.1
    have hTb_le : Tb st.1 + Sb st.1 ≤ cb * ((st.2.length + 1) * M ^ e) := by
      have hp : ((encP st.1).length + 1) ^ db ≤ M ^ e :=
        (Nat.pow_le_pow_left (by dsimp only [M]; omega) db).trans
          (Nat.pow_le_pow_right hM1 (by omega))
      calc Tb st.1 + Sb st.1 ≤ cb * ((encP st.1).length + 1) ^ db := h1
        _ ≤ cb * M ^ e := Nat.mul_le_mul_left cb hp
        _ ≤ cb * ((st.2.length + 1) * M ^ e) :=
            Nat.mul_le_mul_left cb (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hMe1 : (st.2.length + 1) * M ^ e1 ≤ (st.2.length + 1) * M ^ e :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega))
    set T := (st.2.length + 1) * M ^ e
    have hKA : 2 * A ≤ (cb + 4) * A := Nat.mul_le_mul_right A (by omega)
    have hKT : (cb + 1) * T ≤ (cb + 4) * T := Nat.mul_le_mul_right T (by omega)
    have hdist1 : (cb + 1) * T = cb * T + T := by ring
    have hdist2 : (cb + 4) * (A + T + 1) = (cb + 4) * A + (cb + 4) * T + (cb + 4) := by ring
    omega

/-- Sentinel emission function for streaming `incExclSum`. -/
def incExclEmit (_k : ℕ) (q : (ℕ × IntPair) × Option BlockRow) : List IntPair :=
  match q.2 with
  | none => [q.1.2]
  | some _ => []

/-- Sentinel state transition for streaming `incExclSum`. -/
def incExclNext (k : ℕ) (q : (ℕ × IntPair) × Option BlockRow) : ℕ × IntPair :=
  match q.2 with
  | none => q.1
  | some r => (q.1.1, incExclAcc k q.1.1 q.1.2 r)

/-- Exact unfolding of `incExclEmit`. -/
theorem incExclEmit_eq (k : ℕ) (q : (ℕ × IntPair) × Option BlockRow) :
    incExclEmit k q = match q.2 with | none => [q.1.2] | some _ => [] := by rfl

/-- Exact unfolding of `incExclNext`. -/
theorem incExclNext_eq (k : ℕ) (q : (ℕ × IntPair) × Option BlockRow) :
    incExclNext k q =
      match q.2 with | none => q.1 | some r => (q.1.1, incExclAcc k q.1.1 q.1.2 r) := by rfl

/-- `incExclNext k` is polynomial-time computable. -/
theorem computableInPolyTime_incExclNext (k : ℕ) :
    ComputableInPolyTime (incExclNext k)
      (encPair (encPair encUnary encIntPair) (encOption encBlockRow))
      (encPair encUnary encIntPair) :=
  (optionElimWithInput (snd (encPair encUnary encIntPair) (encOption encBlockRow))
    (fst _ _)
    ((computableInPolyTime_incExclAcc k).comp
      (((fst _ _).comp (fst _ _)).prod (snd _ _)))).of_enc_eq fun q => by
        rw [incExclNext_eq]; cases q.2 <;> rfl

/-- `incExclEmit k` is polynomial-time computable. -/
theorem computableInPolyTime_incExclEmit (k : ℕ) :
    ComputableInPolyTime (incExclEmit k)
      (encPair (encPair encUnary encIntPair) (encOption encBlockRow))
      (encList encIntPair) :=
  (optionElimWithInput (snd (encPair encUnary encIntPair) (encOption encBlockRow))
    (((snd encUnary encIntPair).comp (fst _ _)).cons' (const []))
    (const [])).of_enc_eq fun q => by
      rw [incExclEmit_eq]; cases q.2 <;> rfl

/-- Streaming sentinel fold computes `incExclSum`. -/
theorem streamFoldEmit_incExcl (k n : ℕ) (acc : IntPair) (L : List BlockRow) :
    streamFoldEmit (incExclNext k) (incExclEmit k) (n, acc) (L.map some ++ [none]) =
      [L.foldl (incExclAcc k n) acc] := by
  induction L generalizing acc with
  | nil => simp [incExclEmit, incExclNext]
  | cons r L ih =>
    simp only [List.map_cons, List.cons_append, streamFoldEmit_cons, incExclEmit, incExclNext,
      List.nil_append, List.foldl_cons]
    exact ih (incExclAcc k n acc r)

/-- First state coordinate `n` is invariant under `incExclNext`. -/
theorem streamState_incExcl_fst (k n : ℕ) (acc : IntPair) (L : List BlockRow) (j : ℕ) :
    (streamState (n, acc) (incExclNext k) (L.map some ++ [none]) j).1 = n := by
  unfold streamState
  have haux : ∀ (xs : List (Option BlockRow)) (a : IntPair),
      (xs.foldl (fun s r => incExclNext k (s, r)) (n, a)).1 = n := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons o xs ih =>
      intro a
      cases o with
      | none => exact ih a
      | some r => exact ih (incExclAcc k n a r)
  exact haux _ acc

/-- Intermediate accumulator bound during streaming `incExclSum`. -/
theorem streamState_incExcl_bound (k n : ℕ) (L : List BlockRow) (V : ℕ)
    (hV : ∀ r ∈ L, ∀ v ∈ r.2, v ≤ V) :
    ∀ j,
      let st := streamState (n, (0, 0)) (incExclNext k) (L.map some ++ [none]) j
      st.2.1 + st.2.2 ≤ L.length * (V + 1) ^ k := by
  have hprod_le : ∀ (vals : List ℕ) (h : ∀ v ∈ vals, v ≤ V) (m : ℕ),
      prodTake vals m ≤ (V + 1) ^ m := by
    intro vals h m
    induction m with
    | zero => simp [prodTake_zero]
    | succ m ih =>
      rw [prodTake_succ, pow_succ]
      refine Nat.mul_le_mul ih ?_
      by_cases hm : m < vals.length
      · rw [List.getD_eq_getElem _ _ hm]; exact (h _ (List.getElem_mem hm)).trans (Nat.le_succ V)
      · rw [List.getD_eq_default _ _ (by omega)]; omega
  intro j
  unfold streamState
  have hnone : ∀ (a0 : IntPair) (ys : List BlockRow) (t : ℕ),
      ((ys.map some ++ [none]).take t).foldl (fun s o => incExclNext k (s, o)) (n, a0) =
        (ys.take t).foldl (fun s r => (n, incExclAcc k n s.2 r)) (n, a0) := by
    intro a0 ys
    induction ys generalizing a0 with
    | nil => intro t; cases t <;> simp [incExclNext]
    | cons b ys ihy =>
      intro t
      cases t with
      | zero => rfl
      | succ t =>
        simp only [List.map_cons, List.cons_append, List.take_succ_cons, List.foldl_cons,
          incExclNext]
        exact ihy (incExclAcc k n a0 b) t
  rw [hnone (0, 0) L j]
  have hfold_b : ∀ (ys : List BlockRow) (acc : IntPair),
      (∀ r ∈ ys, r ∈ L) →
      let res := ys.foldl (fun s r => (n, incExclAcc k n s.2 r)) (n, acc)
      res.2.1 + res.2.2 ≤ acc.1 + acc.2 + ys.length * (V + 1) ^ k := by
    intro ys
    induction ys with
    | nil => intro acc _; simp
    | cons r ys ih =>
      intro acc hsub
      simp only [List.foldl_cons, List.length_cons]
      have hp := hprod_le r.2 (hV r (hsub r List.mem_cons_self)) k
      have hstep := ih (incExclAcc k n acc r) fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      have hacc : (incExclAcc k n acc r).1 + (incExclAcc k n acc r).2 =
          acc.1 + acc.2 + prodTake r.2 k := by
        rw [incExclAcc_eq]; dsimp only; split_ifs <;> omega
      rw [hacc] at hstep
      rw [Nat.add_mul, one_mul]; omega
  have hres := hfold_b (L.take j) (0, 0) fun r hr => List.mem_of_mem_take hr
  have htl : (L.take j).length ≤ L.length := by simp
  have hmul : (L.take j).length * (V + 1) ^ k ≤ L.length * (V + 1) ^ k :=
    Nat.mul_le_mul_right _ htl
  dsimp only at hres ⊢
  omega

end Papers.arxiv_2607_27159

