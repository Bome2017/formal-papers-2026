module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geevarghese Philip, Erlend Raa Vågset,
   "ETH-Tight Complexity of Optimal Morse Matching on Bounded-Treewidth Complexes",
   arXiv:2603.05406, https://arxiv.org/abs/2603.05406, DOI:
   https://doi.org/10.4230/LIPIcs.SoCG.2026.85. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05406.WiPSFlatGen
public import Papers.arxiv_2603_05406.DFVSHardness
public import Papers.arxiv_2603_05406.Algorithm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Polynomial-Time WiPS Reduction and ETH-Tight Complexity of Erasibility & Optimal Morse Matching

This module completes the hardness pipeline of Section 4 (`00ARXIVmain.tex:603-755`) and combines it
with the $2^{O(k \log k)} n$-transition algorithm of `Algorithm.lean` to establish the main
ETH-tightness results of Geevarghese Philip and Erlend Raa Vågset, *ETH-Tight Complexity of Optimal
Morse Matching on Bounded-Treewidth Complexes* (`arXiv:2603.05406`, SoCG 2026):

* `bpisCoreOps`, `bpisToErasibility`, and `computableInPolyTime_bpisToErasibility`: polynomial-time
  join-free WiPS reduction from `BipartitePermutationIndependentSet` to two-dimensional
  `Erasibility` on complexes of top coface degree at most `4`.
* `opsToTree_bpisCoreOps_props`, `bpisToErasibility_mem_iff`, `bpisToErasibility_mem_coface4_iff`,
  and `erasibilityTreewidth_bpisToErasibility_le`: exact membership equivalence and linear Hasse
  treewidth bound `erasibilityTreewidth (bpisToErasibility G) ≤ 2100 * G.1 + 2260`.
* **Theorem 13**: `erasibility_coface4_eth_lower_bound`,
  `erasibility_eth_lower_bound`, and `SH` companions.
* **Theorem 2 (Main ETH-Tightness Theorem for OMM)**: `omm_coface4_eth_lower_bound`,
  `omm_eth_lower_bound`, `SH` companions, and combined `omm_eth_tight`.
* Concrete non-degenerate intended-domain witnesses (`wips_cycle2_witness`, `bpis_witness_yes`,
  `bpis_witness_no`) verifying joint non-vacuity of all main statements.
-/

public section

namespace Papers.arxiv_2603_05406

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Star clique operation script for `bpisCoreGraph` and polynomial-time reduction -/

section BPISWiPSReduction

/-- Left slot-separation leaf cliques `(vs, es)` for `i < n`, `d < n - 1`. -/
@[expose] def bpisSlotLCliques (n : ℕ) : List (List ℕ × List (ℕ × ℕ)) :=
  (List.range n).flatMap fun i =>
    (List.range (n - 1)).map fun d =>
      let x₀ := xLVert n i d 0
      let x₁ := xLVert n i d 1
      ([x₀, x₁], biCliqueEdges [x₀, x₁] ++
        [mkArc (aPrimeVert n i) x₀, mkArc x₀ (pVert n (d + 1)),
         mkArc (pVert n (d + 1)) x₁, mkArc x₁ (aVert n i)])

/-- Right slot-separation leaf cliques `(vs, es)` for `i < n`, `d < n - 1`. -/
@[expose] def bpisSlotRCliques (n : ℕ) : List (List ℕ × List (ℕ × ℕ)) :=
  (List.range n).flatMap fun i =>
    (List.range (n - 1)).map fun d =>
      let x₀ := xRVert n i d 0
      let x₁ := xRVert n i d 1
      ([x₀, x₁], biCliqueEdges [x₀, x₁] ++
        [mkArc (bPrimeVert n i) x₀, mkArc x₀ (qVert n (d + 1)),
         mkArc (qVert n (d + 1)) x₁, mkArc x₁ (bVert n i)])

/-- Left surjectivity leaf cliques `(vs, es)` for `s < n`. -/
@[expose] def bpisSurjLCliques (n : ℕ) : List (List ℕ × List (ℕ × ℕ)) :=
  (List.range n).map fun s =>
    let vs := (List.range n).map (mLVert n s)
    (vs, biCliqueEdges vs ++
      (List.range n).flatMap fun i =>
        let m := mLVert n s i
        [mkArc (pVert n s) m, mkArc (aVert n i) m,
         mkArc m (aPrimeVert n i), mkArc m (pVert n (s + 1))])

/-- Right surjectivity leaf cliques `(vs, es)` for `s < n`. -/
@[expose] def bpisSurjRCliques (n : ℕ) : List (List ℕ × List (ℕ × ℕ)) :=
  (List.range n).map fun s =>
    let vs := (List.range n).map (mRVert n s)
    (vs, biCliqueEdges vs ++
      (List.range n).flatMap fun i =>
        let m := mRVert n s i
        [mkArc (qVert n s) m, mkArc (bVert n i) m,
         mkArc m (bPrimeVert n i), mkArc m (qVert n (s + 1))])

/-- Conflict 4-cliques `(vs, es)` for `(e, r) ∈ validE.zipIdx`. -/
@[expose] def bpisConflictCliques (n : ℕ) (validE : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    List (List ℕ × List (ℕ × ℕ)) :=
  validE.zipIdx.map fun er =>
    let e := er.1
    let r := er.2
    let c₀ := cVert n r 0
    let c₁ := cVert n r 1
    let c₂ := cVert n r 2
    let c₃ := cVert n r 3
    ([c₀, c₁, c₂, c₃], biCliqueEdges [c₀, c₁, c₂, c₃] ++
      [mkArc (aPrimeVert n e.1.1) c₀, mkArc c₀ (pVert n e.1.2),
       mkArc (pVert n (e.1.2 + 1)) c₁, mkArc c₁ (aVert n e.1.1),
       mkArc (bPrimeVert n e.2.1) c₂, mkArc c₂ (qVert n e.2.2),
       mkArc (qVert n (e.2.2 + 1)) c₃, mkArc c₃ (bVert n e.2.1)])

/-- Complete list of disjoint leaf cliques of `bpisCoreGraph n validE`. -/
@[expose] def bpisCliquesList (n : ℕ) (validE : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    List (List ℕ × List (ℕ × ℕ)) :=
  bpisSlotLCliques n ++ bpisSlotRCliques n ++
  bpisSurjLCliques n ++ bpisSurjRCliques n ++ bpisConflictCliques n validE

/-- Join-free `WipsOp` script building `bpisCoreGraph n validE` with bag width `≤ 7n + 5`. -/
@[expose] def bpisCoreOps (n : ℕ) (validE : List ((ℕ × ℕ) × (ℕ × ℕ))) : List WipsOp :=
  (List.range (bpisHubCard n)).map opIntroV ++
  (bpisHubEdges n).map (fun e => opIntroE e.1 e.2) ++
  (bpisCliquesList n validE).flatMap (fun c => cliqueOps c.1 c.2) ++
  (List.range (bpisHubCard n)).map opForgetV

/-- Polynomial-time many-one reduction from `BipartitePermutationIndependentSet` to two-dimensional
`Erasibility` (`Erasibility2DCoface4` and `Erasibility2D`). -/
@[expose] def bpisToErasibility (G : BipartitePermutationGraph) : ErasibilityInstance :=
  if G.1 == 0 then
    ⟨⟨[]⟩, 0⟩
  else
    let validE := bpisValidEdges G
    ⟨⟨wipsFlatTris (bpisCoreOps G.1 validE)⟩, bpisBudgetAux G.1 validE.length⟩

private abbrev encArcU : (ℕ × ℕ) ↪ List Bool := encPair encUnary encUnary
private abbrev encCliqueU : (List ℕ × List (ℕ × ℕ)) ↪ List Bool :=
  encPair (encList encUnary) (encList encArcU)
private abbrev encE4U : ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encUnary encUnary)

@[local fun_prop]
private theorem computableInPolyTime_mkArc_u {γ : Type} {encIn : γ ↪ List Bool}
    {u v : γ → ℕ} (hu : ComputableInPolyTime u encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => mkArc (u x) (v x)) encIn encArcU :=
  hu.prod hv

@[local fun_prop]
private theorem computableInPolyTime_biCliqueEdges_u_comp {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℕ} (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => biCliqueEdges (f x)) encIn (encList encArcU) :=
  computableInPolyTime_biCliqueEdges_u.comp hf

private theorem computableInPolyTime_bpisSlotLCliques :
    ComputableInPolyTime bpisSlotLCliques encUnary (encList encCliqueU) := by
  refine flatMapWithInput range ?_
  have hnm1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - 1)
      (encPair encUnary encUnary) encUnary := by fun_prop
  refine mapWithInput (range.comp hnm1) ?_
  let enc3 := encPair (encPair encUnary encUnary) encUnary
  have hx0 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => xLVert x.1.1 x.1.2 x.2 0)
      enc3 encUnary := by
    simp only [xLVert_val, baseSL_val, bpisHubCard_val]; dsimp only [enc3]; fun_prop
  have hx1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => xLVert x.1.1 x.1.2 x.2 1)
      enc3 encUnary := by
    simp only [xLVert_val, baseSL_val, bpisHubCard_val]; dsimp only [enc3]; fun_prop
  have hap : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => aPrimeVert x.1.1 x.1.2)
      enc3 encUnary := by simp only [aPrimeVert_val]; dsimp only [enc3]; fun_prop
  have hp1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => pVert x.1.1 (x.2 + 1))
      enc3 encUnary := by simp only [pVert_val]; dsimp only [enc3]; fun_prop
  have ha : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => aVert x.1.1 x.1.2)
      enc3 encUnary := by simp only [aVert_val]; dsimp only [enc3]; fun_prop
  have hvs := cons' hx0 (cons' hx1 (const []))
  exact hvs.prod (listAppend' (computableInPolyTime_biCliqueEdges_u.comp hvs)
    (cons' (computableInPolyTime_mkArc_u hap hx0)
      (cons' (computableInPolyTime_mkArc_u hx0 hp1)
        (cons' (computableInPolyTime_mkArc_u hp1 hx1)
          (cons' (computableInPolyTime_mkArc_u hx1 ha) (const []))))))

private theorem computableInPolyTime_bpisSlotRCliques :
    ComputableInPolyTime bpisSlotRCliques encUnary (encList encCliqueU) := by
  refine flatMapWithInput range ?_
  have hnm1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - 1)
      (encPair encUnary encUnary) encUnary := by fun_prop
  refine mapWithInput (range.comp hnm1) ?_
  let enc3 := encPair (encPair encUnary encUnary) encUnary
  have hx0 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => xRVert x.1.1 x.1.2 x.2 0)
      enc3 encUnary := by
    simp only [xRVert_val, baseSR_val, baseSL_val, bpisHubCard_val]; dsimp only [enc3]; fun_prop
  have hx1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => xRVert x.1.1 x.1.2 x.2 1)
      enc3 encUnary := by
    simp only [xRVert_val, baseSR_val, baseSL_val, bpisHubCard_val]; dsimp only [enc3]; fun_prop
  have hbp : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => bPrimeVert x.1.1 x.1.2)
      enc3 encUnary := by simp only [bPrimeVert_val]; dsimp only [enc3]; fun_prop
  have hq1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => qVert x.1.1 (x.2 + 1))
      enc3 encUnary := by simp only [qVert_val]; dsimp only [enc3]; fun_prop
  have hb : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => bVert x.1.1 x.1.2)
      enc3 encUnary := by simp only [bVert_val]; dsimp only [enc3]; fun_prop
  have hvs := cons' hx0 (cons' hx1 (const []))
  exact hvs.prod (listAppend' (computableInPolyTime_biCliqueEdges_u.comp hvs)
    (cons' (computableInPolyTime_mkArc_u hbp hx0)
      (cons' (computableInPolyTime_mkArc_u hx0 hq1)
        (cons' (computableInPolyTime_mkArc_u hq1 hx1)
          (cons' (computableInPolyTime_mkArc_u hx1 hb) (const []))))))

private theorem computableInPolyTime_bpisSurjLCliques :
    ComputableInPolyTime bpisSurjLCliques encUnary (encList encCliqueU) := by
  refine mapWithInput range ?_
  let enc2 := encPair encUnary encUnary
  let enc3 := encPair enc2 encUnary
  have hn2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) enc2 encUnary := fst _ _
  have hm_map : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map (mLVert p.1 p.2)) enc2 (encList encUnary) := by
    refine mapWithInput (range.comp hn2) ?_
    simp only [mLVert_val, baseML_val, baseSR_val, baseSL_val, bpisHubCard_val]
    dsimp only [enc2]; fun_prop
  have hconn : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).flatMap fun i =>
        let m := mLVert p.1 p.2 i
        [mkArc (pVert p.1 p.2) m, mkArc (aVert p.1 i) m,
         mkArc m (aPrimeVert p.1 i), mkArc m (pVert p.1 (p.2 + 1))])
      enc2 (encList encArcU) := by
    refine flatMapWithInput (range.comp hn2) ?_
    have hm : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => mLVert x.1.1 x.1.2 x.2)
        enc3 encUnary := by
      simp only [mLVert_val, baseML_val, baseSR_val, baseSL_val, bpisHubCard_val]
      dsimp only [enc3, enc2]; fun_prop
    have hps : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => pVert x.1.1 x.1.2)
        enc3 encUnary := by simp only [pVert_val]; dsimp only [enc3, enc2]; fun_prop
    have hai : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => aVert x.1.1 x.2)
        enc3 encUnary := by simp only [aVert_val]; dsimp only [enc3, enc2]; fun_prop
    have hap : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => aPrimeVert x.1.1 x.2)
        enc3 encUnary := by simp only [aPrimeVert_val]; dsimp only [enc3, enc2]; fun_prop
    have hps1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => pVert x.1.1 (x.1.2 + 1))
        enc3 encUnary := by simp only [pVert_val]; dsimp only [enc3, enc2]; fun_prop
    exact cons' (computableInPolyTime_mkArc_u hps hm)
      (cons' (computableInPolyTime_mkArc_u hai hm)
        (cons' (computableInPolyTime_mkArc_u hm hap)
          (cons' (computableInPolyTime_mkArc_u hm hps1) (const []))))
  exact hm_map.prod (listAppend' (computableInPolyTime_biCliqueEdges_u.comp hm_map) hconn)

private theorem computableInPolyTime_bpisSurjRCliques :
    ComputableInPolyTime bpisSurjRCliques encUnary (encList encCliqueU) := by
  refine mapWithInput range ?_
  let enc2 := encPair encUnary encUnary
  let enc3 := encPair enc2 encUnary
  have hn2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) enc2 encUnary := fst _ _
  have hm_map : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map (mRVert p.1 p.2)) enc2 (encList encUnary) := by
    refine mapWithInput (range.comp hn2) ?_
    simp only [mRVert_val, baseMR_val, baseML_val, baseSR_val, baseSL_val, bpisHubCard_val]
    dsimp only [enc2]; fun_prop
  have hconn : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).flatMap fun i =>
        let m := mRVert p.1 p.2 i
        [mkArc (qVert p.1 p.2) m, mkArc (bVert p.1 i) m,
         mkArc m (bPrimeVert p.1 i), mkArc m (qVert p.1 (p.2 + 1))])
      enc2 (encList encArcU) := by
    refine flatMapWithInput (range.comp hn2) ?_
    have hm : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => mRVert x.1.1 x.1.2 x.2)
        enc3 encUnary := by
      simp only [mRVert_val, baseMR_val, baseML_val, baseSR_val, baseSL_val, bpisHubCard_val]
      dsimp only [enc3, enc2]; fun_prop
    have hqs : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => qVert x.1.1 x.1.2)
        enc3 encUnary := by simp only [qVert_val]; dsimp only [enc3, enc2]; fun_prop
    have hbi : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => bVert x.1.1 x.2)
        enc3 encUnary := by simp only [bVert_val]; dsimp only [enc3, enc2]; fun_prop
    have hbp : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => bPrimeVert x.1.1 x.2)
        enc3 encUnary := by simp only [bPrimeVert_val]; dsimp only [enc3, enc2]; fun_prop
    have hqs1 : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => qVert x.1.1 (x.1.2 + 1))
        enc3 encUnary := by simp only [qVert_val]; dsimp only [enc3, enc2]; fun_prop
    exact cons' (computableInPolyTime_mkArc_u hqs hm)
      (cons' (computableInPolyTime_mkArc_u hbi hm)
        (cons' (computableInPolyTime_mkArc_u hm hbp)
          (cons' (computableInPolyTime_mkArc_u hm hqs1) (const []))))
  exact hm_map.prod (listAppend' (computableInPolyTime_biCliqueEdges_u.comp hm_map) hconn)

private theorem computableInPolyTime_bpisConflictCliques :
    ComputableInPolyTime (fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) => bpisConflictCliques p.1 p.2)
      (encPair encUnary (encList encE4U)) (encList encCliqueU) := by
  unfold bpisConflictCliques
  let encIn := encPair encUnary (encList encE4U)
  let encER := encPair encE4U encUnary
  let encStep := encPair encUnary encER
  have hzip : ComputableInPolyTime
      (fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) => p.2.zipIdx) encIn (encList encER) := by
    dsimp only [encIn, encER]; fun_prop
  have hstep : ComputableInPolyTime
      (fun x : ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
        let n := x.1; let e := x.2.1; let r := x.2.2
        let c₀ := cVert n r 0; let c₁ := cVert n r 1
        let c₂ := cVert n r 2; let c₃ := cVert n r 3
        ([c₀, c₁, c₂, c₃], biCliqueEdges [c₀, c₁, c₂, c₃] ++
          [mkArc (aPrimeVert n e.1.1) c₀, mkArc c₀ (pVert n e.1.2),
           mkArc (pVert n (e.1.2 + 1)) c₁, mkArc c₁ (aVert n e.1.1),
           mkArc (bPrimeVert n e.2.1) c₂, mkArc c₂ (qVert n e.2.2),
           mkArc (qVert n (e.2.2 + 1)) c₃, mkArc c₃ (bVert n e.2.1)]))
      encStep encCliqueU := by
    have hc : ∀ j : ℕ, ComputableInPolyTime
        (fun x : ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => cVert x.1 x.2.2 j) encStep encUnary := fun j => by
      simp only [cVert_val, baseK_val, baseMR_val, baseML_val, baseSR_val, baseSL_val,
        bpisHubCard_val]
      dsimp only [encStep, encER, encE4U]; fun_prop
    have hap : ComputableInPolyTime
        (fun x : ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => aPrimeVert x.1 x.2.1.1.1) encStep encUnary := by
      simp only [aPrimeVert_val]; dsimp only [encStep, encER, encE4U]; fun_prop
    have hp0 : ComputableInPolyTime
        (fun x : ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => pVert x.1 x.2.1.1.2) encStep encUnary := by
      simp only [pVert_val]; dsimp only [encStep, encER, encE4U]; fun_prop
    have hp1 : ComputableInPolyTime
        (fun x : ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => pVert x.1 (x.2.1.1.2 + 1)) encStep encUnary := by
      simp only [pVert_val]; dsimp only [encStep, encER, encE4U]; fun_prop
    have ha : ComputableInPolyTime
        (fun x : ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => aVert x.1 x.2.1.1.1) encStep encUnary := by
      simp only [aVert_val]; dsimp only [encStep, encER, encE4U]; fun_prop
    have hbp : ComputableInPolyTime
        (fun x : ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => bPrimeVert x.1 x.2.1.2.1) encStep encUnary := by
      simp only [bPrimeVert_val]; dsimp only [encStep, encER, encE4U]; fun_prop
    have hq0 : ComputableInPolyTime
        (fun x : ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => qVert x.1 x.2.1.2.2) encStep encUnary := by
      simp only [qVert_val]; dsimp only [encStep, encER, encE4U]; fun_prop
    have hq1 : ComputableInPolyTime
        (fun x : ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => qVert x.1 (x.2.1.2.2 + 1)) encStep encUnary := by
      simp only [qVert_val]; dsimp only [encStep, encER, encE4U]; fun_prop
    have hb : ComputableInPolyTime
        (fun x : ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => bVert x.1 x.2.1.2.1) encStep encUnary := by
      simp only [bVert_val]; dsimp only [encStep, encER, encE4U]; fun_prop
    have hvs := cons' (hc 0) (cons' (hc 1) (cons' (hc 2) (cons' (hc 3) (const []))))
    exact hvs.prod (listAppend' (computableInPolyTime_biCliqueEdges_u.comp hvs)
      (cons' (computableInPolyTime_mkArc_u hap (hc 0))
        (cons' (computableInPolyTime_mkArc_u (hc 0) hp0)
          (cons' (computableInPolyTime_mkArc_u hp1 (hc 1))
            (cons' (computableInPolyTime_mkArc_u (hc 1) ha)
              (cons' (computableInPolyTime_mkArc_u hbp (hc 2))
                (cons' (computableInPolyTime_mkArc_u (hc 2) hq0)
                  (cons' (computableInPolyTime_mkArc_u hq1 (hc 3))
                    (cons' (computableInPolyTime_mkArc_u (hc 3) hb) (const []))))))))))
  exact mapWith hstep (fst _ _) hzip

/-- Multi-tape Turing-machine polynomial-time certificate for `bpisToErasibility`. -/
theorem computableInPolyTime_bpisToErasibility :
    ComputableInPolyTime bpisToErasibility encBipartitePermutationGraph encErasibility := by
  unfold bpisToErasibility
  have hn : ComputableInPolyTime (fun G : BipartitePermutationGraph => G.1)
      encBipartitePermutationGraph encUnary := fst _ _
  have hvalid : ComputableInPolyTime bpisValidEdges
      encBipartitePermutationGraph (encList encE4U) := computableInPolyTime_bpisValidEdges_u
  have hcard : ComputableInPolyTime (fun G : BipartitePermutationGraph => bpisHubCard G.1)
      encBipartitePermutationGraph encUnary := by
    simp only [bpisHubCard_val]
    unfold encBipartitePermutationGraph; fun_prop
  have hhubV : ComputableInPolyTime
      (fun G : BipartitePermutationGraph => (List.range (bpisHubCard G.1)).map opIntroV)
      encBipartitePermutationGraph (encList encWipsOp) :=
    mapWith (computableInPolyTime_opIntroV.comp (snd encBool encUnary)) (const true)
      (range.comp hcard)
  have hhubF : ComputableInPolyTime
      (fun G : BipartitePermutationGraph => (List.range (bpisHubCard G.1)).map opForgetV)
      encBipartitePermutationGraph (encList encWipsOp) :=
    mapWith (computableInPolyTime_opForgetV.comp (snd encBool encUnary)) (const true)
      (range.comp hcard)
  have hhubE : ComputableInPolyTime
      (fun G : BipartitePermutationGraph => (bpisHubEdges G.1).map fun e => opIntroE e.1 e.2)
      encBipartitePermutationGraph (encList encWipsOp) :=
    mapWith (computableInPolyTime_opIntroE.comp (snd encBool encArcU)) (const true)
      (computableInPolyTime_bpisHubEdges_u.comp hn)
  have hclq : ComputableInPolyTime
      (fun G : BipartitePermutationGraph => bpisCliquesList G.1 (bpisValidEdges G))
      encBipartitePermutationGraph (encList encCliqueU) := by
    unfold bpisCliquesList
    have h1 := computableInPolyTime_bpisSlotLCliques.comp hn
    have h2 := computableInPolyTime_bpisSlotRCliques.comp hn
    have h3 := computableInPolyTime_bpisSurjLCliques.comp hn
    have h4 := computableInPolyTime_bpisSurjRCliques.comp hn
    have h5 := computableInPolyTime_bpisConflictCliques.comp (hn.prod hvalid)
    exact listAppend' (listAppend' (listAppend' (listAppend' h1 h2) h3) h4) h5
  have hclqOps : ComputableInPolyTime
      (fun G : BipartitePermutationGraph =>
        (bpisCliquesList G.1 (bpisValidEdges G)).flatMap fun c => cliqueOps c.1 c.2)
      encBipartitePermutationGraph (encList encWipsOp) :=
    flatMapWith (computableInPolyTime_cliqueOps.comp (snd encBool encCliqueU)) (const true) hclq
  have hops : ComputableInPolyTime
      (fun G : BipartitePermutationGraph => bpisCoreOps G.1 (bpisValidEdges G))
      encBipartitePermutationGraph (encList encWipsOp) := by
    unfold bpisCoreOps
    exact listAppend' (listAppend' (listAppend' hhubV hhubE) hclqOps) hhubF
  have htris : ComputableInPolyTime
      (fun G : BipartitePermutationGraph => wipsFlatTris (bpisCoreOps G.1 (bpisValidEdges G)))
      encBipartitePermutationGraph (encList (encList encNat)) :=
    computableInPolyTime_wipsFlatTris.comp hops
  have hcx := encSimplicialComplex_mk_polyTime htris
  have hbud_u : ComputableInPolyTime
      (fun G : BipartitePermutationGraph => bpisBudgetAux G.1 (bpisValidEdges G).length)
      encBipartitePermutationGraph encUnary := by
    simp only [bpisBudgetAux_val]
    have hlen : ComputableInPolyTime
        (fun G : BipartitePermutationGraph => (bpisValidEdges G).length)
        encBipartitePermutationGraph encUnary := (length_list encE4U).comp hvalid
    fun_prop
  have hbud := unary_to_binary.comp hbud_u
  have helse := encErasibility_mk_polyTime hcx hbud
  have hcond : ComputableInPolyTime (fun G : BipartitePermutationGraph => G.1 == 0)
      encBipartitePermutationGraph encBool := by
    unfold encBipartitePermutationGraph; fun_prop
  exact ite' hcond (const _) helse

/-! ### Structural verification of `opsToTree (bpisCoreOps n validE)` -/

private theorem bpisCliquesList_edges_eq (n : ℕ) (validE : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    (bpisCliquesList n validE).flatMap Prod.snd =
      bpisSlotLEdges n ++ bpisSlotREdges n ++
      bpisSurjLEdges n ++ bpisSurjREdges n ++ bpisConflictEdges n validE := by
  rw [bpisSlotLEdges_eq_flatMap, bpisSlotREdges_eq_flatMap, bpisSurjLEdges_eq_flatMap,
    bpisSurjREdges_eq_flatMap, bpisConflictEdges_eq_flatMap]
  simp only [bpisCliquesList, bpisSlotLCliques, bpisSlotRCliques, bpisSurjLCliques,
    bpisSurjRCliques, bpisConflictCliques, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_map]

private theorem pairwise_disjoint_of_bounds {cs : List (List ℕ × List (ℕ × ℕ))}
    {lo hi : ℕ} (h1 : ∀ c ∈ cs, ∀ v ∈ c.1, v < hi)
    {cs₂ : List (List ℕ × List (ℕ × ℕ))} (h2 : ∀ c ∈ cs₂, ∀ v ∈ c.1, lo ≤ v) (h : hi ≤ lo) :
    ∀ c₁ ∈ cs, ∀ c₂ ∈ cs₂, Disjoint c₁.1.toFinset c₂.1.toFinset := by
  intro c₁ hc₁ c₂ hc₂
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
  have := h1 c₁ hc₁ v (List.mem_toFinset.mp hv₁)
  have := h2 c₂ hc₂ v (List.mem_toFinset.mp hv₂)
  omega

private theorem bpisCliquesList_props {n : ℕ} (hn : 1 ≤ n)
    {validE : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hvalid : ∀ e ∈ validE, e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < n ∧ e.2.2 < n) :
    (∀ c ∈ bpisCliquesList n validE,
      c.1.Nodup ∧ c.1.length ≤ max n 4 ∧ c.2.Nodup ∧
      Disjoint c.1.toFinset (Finset.range (bpisHubCard n)) ∧
      ∀ e ∈ c.2, e.1 ∈ Finset.range (bpisHubCard n) ∪ c.1.toFinset ∧
        e.2 ∈ Finset.range (bpisHubCard n) ∪ c.1.toFinset ∧
        e.1 ≠ e.2 ∧ (e.1 ∈ c.1 ∨ e.2 ∈ c.1)) ∧
    (bpisCliquesList n validE).Pairwise
      (fun c₁ c₂ => Disjoint c₁.1.toFinset c₂.1.toFinset) := by
  have hslotL_bd : ∀ c ∈ bpisSlotLCliques n, ∀ v ∈ c.1, baseSL n ≤ v ∧ v < baseSR n := by
    intro c hc v hv
    obtain ⟨i, hi, d, hd, rfl⟩ := by
      simpa [bpisSlotLCliques, List.mem_flatMap, List.mem_map, List.mem_range] using hc
    have hq : i * (n - 1) + d < n * (n - 1) := by
      calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
        _ = (i + 1) * (n - 1) := by ring
        _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> (simp only [xLVert_val, baseSR_val]; omega)
  have hslotR_bd : ∀ c ∈ bpisSlotRCliques n, ∀ v ∈ c.1, baseSR n ≤ v ∧ v < baseML n := by
    intro c hc v hv
    obtain ⟨i, hi, d, hd, rfl⟩ := by
      simpa [bpisSlotRCliques, List.mem_flatMap, List.mem_map, List.mem_range] using hc
    have hq : i * (n - 1) + d < n * (n - 1) := by
      calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
        _ = (i + 1) * (n - 1) := by ring
        _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> (simp only [xRVert_val, baseML_val]; omega)
  have hsurjL_bd : ∀ c ∈ bpisSurjLCliques n, ∀ v ∈ c.1, baseML n ≤ v ∧ v < baseMR n := by
    intro c hc v hv
    obtain ⟨s, hs, rfl⟩ := by simpa [bpisSurjLCliques, List.mem_map, List.mem_range] using hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have hi' := List.mem_range.mp hi
    have hq : s * n + i < n * n := by
      calc s * n + i < s * n + n := by omega
        _ = (s + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right _ hs
    simp only [mLVert_val, baseMR_val]; omega
  have hsurjR_bd : ∀ c ∈ bpisSurjRCliques n, ∀ v ∈ c.1, baseMR n ≤ v ∧ v < baseK n := by
    intro c hc v hv
    obtain ⟨s, hs, rfl⟩ := by simpa [bpisSurjRCliques, List.mem_map, List.mem_range] using hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have hi' := List.mem_range.mp hi
    have hq : s * n + i < n * n := by
      calc s * n + i < s * n + n := by omega
        _ = (s + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right _ hs
    simp only [mRVert_val, baseK_val]; omega
  have hconf_bd : ∀ c ∈ bpisConflictCliques n validE, ∀ v ∈ c.1, baseK n ≤ v := by
    intro c hc v hv
    obtain ⟨⟨e, r⟩, _, rfl⟩ := List.mem_map.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> (simp only [cVert_val]; omega)
  constructor
  · intro c hc
    have hdisj_of : (∀ v ∈ c.1, bpisHubCard n ≤ v) →
        Disjoint c.1.toFinset (Finset.range (bpisHubCard n)) := fun h =>
      Finset.disjoint_left.mpr fun v hv1 hv2 => by
        have := h v (List.mem_toFinset.mp hv1); have := Finset.mem_range.mp hv2; omega
    simp only [bpisCliquesList, List.mem_append] at hc
    rcases hc with (((hc | hc) | hc) | hc) | hc
    · obtain ⟨i, hi, d, hd, rfl⟩ := by
        simpa [bpisSlotLCliques, List.mem_flatMap, List.mem_map, List.mem_range] using hc
      have hvs_nd : ([xLVert n i d 0, xLVert n i d 1]).Nodup := by
        simp [xLVert_val]
      have hge : ∀ v ∈ ([xLVert n i d 0, xLVert n i d 1]), bpisHubCard n ≤ v := fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> (simp only [xLVert_val, baseSL_val]; omega)
      refine ⟨hvs_nd, by simp, ?_, hdisj_of hge, fun e he => ?_⟩
      · rw [List.nodup_append]
        refine ⟨nodup_biCliqueEdges hvs_nd, ?_, fun e₁ he1 e₂ he2 heq => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            and_true, not_or, not_false_eq_true, mkArc_val, Prod.mk.injEq, xLVert_val,
              baseSL_val, bpisHubCard_val,
            aPrimeVert_val, pVert_val, aVert_val]
          (repeat' constructor) <;> omega
        · subst heq
          rw [mem_biCliqueEdges] at he1
          have h1 := hge e₁.1 he1.1; have h2 := hge e₁.2 he1.2.1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
          rcases he2 with rfl | rfl | rfl | rfl <;>
            (simp only [mkArc_val, aPrimeVert_val, pVert_val, aVert_val,
              bpisHubCard_val] at h1 h2; omega)
      · rcases List.mem_append.mp he with hbi | hconn
        · rw [mem_biCliqueEdges] at hbi
          exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hbi.1),
            Finset.mem_union_right _ (List.mem_toFinset.mpr hbi.2.1), hbi.2.2, Or.inl hbi.1⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hconn
          rcases hconn with rfl | rfl | rfl | rfl
          · exact ⟨Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, aPrimeVert_val, bpisHubCard_val]; omega)),
              Finset.mem_union_right _ (by simp [mkArc_val]),
              by simp only [mkArc_val, aPrimeVert_val, xLVert_val, baseSL_val,
                bpisHubCard_val]; omega,
                Or.inr (by simp [mkArc_val])⟩
          · exact ⟨Finset.mem_union_right _ (by simp [mkArc_val]),
              Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, pVert_val, bpisHubCard_val]; omega)),
              by simp only [mkArc_val, pVert_val, xLVert_val, baseSL_val,
                bpisHubCard_val]; omega, Or.inl (by simp [mkArc_val])⟩
          · exact ⟨Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, pVert_val, bpisHubCard_val]; omega)),
              Finset.mem_union_right _ (by simp [mkArc_val]),
              by simp only [mkArc_val, pVert_val, xLVert_val, baseSL_val,
                bpisHubCard_val]; omega, Or.inr (by simp [mkArc_val])⟩
          · exact ⟨Finset.mem_union_right _ (by simp [mkArc_val]),
              Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, aVert_val, bpisHubCard_val]; omega)),
              by simp only [mkArc_val, aVert_val, xLVert_val, baseSL_val,
                bpisHubCard_val]; omega, Or.inl (by simp [mkArc_val])⟩
    · obtain ⟨i, hi, d, hd, rfl⟩ := by
        simpa [bpisSlotRCliques, List.mem_flatMap, List.mem_map, List.mem_range] using hc
      have hvs_nd : ([xRVert n i d 0, xRVert n i d 1]).Nodup := by simp [xRVert_val]
      have hge : ∀ v ∈ ([xRVert n i d 0, xRVert n i d 1]), bpisHubCard n ≤ v := fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> (simp only [xRVert_val, baseSR_val, baseSL_val]; omega)
      refine ⟨hvs_nd, by simp, ?_, hdisj_of hge, fun e he => ?_⟩
      · rw [List.nodup_append]
        refine ⟨nodup_biCliqueEdges hvs_nd, ?_, fun e₁ he1 e₂ he2 heq => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            and_true, not_or, not_false_eq_true, mkArc_val, Prod.mk.injEq, xRVert_val,
              baseSR_val, baseSL_val,
            bpisHubCard_val, bPrimeVert_val, qVert_val, bVert_val]
          (repeat' constructor) <;> omega
        · subst heq
          rw [mem_biCliqueEdges] at he1
          have h1 := hge e₁.1 he1.1; have h2 := hge e₁.2 he1.2.1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
          rcases he2 with rfl | rfl | rfl | rfl <;>
            (simp only [mkArc_val, bPrimeVert_val, qVert_val, bVert_val,
              bpisHubCard_val] at h1 h2; omega)
      · rcases List.mem_append.mp he with hbi | hconn
        · rw [mem_biCliqueEdges] at hbi
          exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hbi.1),
            Finset.mem_union_right _ (List.mem_toFinset.mpr hbi.2.1), hbi.2.2, Or.inl hbi.1⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hconn
          rcases hconn with rfl | rfl | rfl | rfl
          · exact ⟨Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, bPrimeVert_val, bpisHubCard_val]; omega)),
              Finset.mem_union_right _ (by simp [mkArc_val]),
              by simp only [mkArc_val, bPrimeVert_val, xRVert_val, baseSR_val, baseSL_val,
                bpisHubCard_val]; omega,
              Or.inr (by simp [mkArc_val])⟩
          · exact ⟨Finset.mem_union_right _ (by simp [mkArc_val]),
              Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, qVert_val, bpisHubCard_val]; omega)),
              by simp only [mkArc_val, qVert_val, xRVert_val, baseSR_val, baseSL_val,
                bpisHubCard_val]; omega,
              Or.inl (by simp [mkArc_val])⟩
          · exact ⟨Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, qVert_val, bpisHubCard_val]; omega)),
              Finset.mem_union_right _ (by simp [mkArc_val]),
              by simp only [mkArc_val, qVert_val, xRVert_val, baseSR_val, baseSL_val,
                bpisHubCard_val]; omega,
              Or.inr (by simp [mkArc_val])⟩
          · exact ⟨Finset.mem_union_right _ (by simp [mkArc_val]),
              Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, bVert_val, bpisHubCard_val]; omega)),
              by simp only [mkArc_val, bVert_val, xRVert_val, baseSR_val, baseSL_val,
                bpisHubCard_val]; omega,
              Or.inl (by simp [mkArc_val])⟩
    · obtain ⟨s, hs, rfl⟩ := by simpa [bpisSurjLCliques, List.mem_map, List.mem_range] using hc
      have hvs_nd : ((List.range n).map (mLVert n s)).Nodup :=
        List.nodup_range.map fun a b h => by simp only [mLVert_val] at h; omega
      have hge : ∀ v ∈ (List.range n).map (mLVert n s), bpisHubCard n ≤ v := fun v hv => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
        simp only [mLVert_val, baseML_val, baseSR_val, baseSL_val]; omega
      refine ⟨hvs_nd, by simp, ?_, hdisj_of hge, fun e he => ?_⟩
      · rw [List.nodup_append]
        refine ⟨nodup_biCliqueEdges hvs_nd, ?_, fun e₁ he1 e₂ he2 heq => ?_⟩
        · rw [List.nodup_flatMap]
          refine ⟨fun i hi => ?_, ?_⟩
          · have hi' := List.mem_range.mp hi
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
              and_true, not_or, true_and, not_false_eq_true, mkArc_val, Prod.mk.injEq, pVert_val,
                aVert_val,
              aPrimeVert_val, mLVert_val, baseML_val, baseSR_val, baseSL_val, bpisHubCard_val]
            (repeat' constructor) <;> omega
          · refine List.nodup_range.imp_of_mem fun {i j} hi hj hne e he₁ he₂ => ?_
            have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
            simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc_val] at he₁ he₂
            rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with h | h | h | h <;>
              (simp only [Prod.mk.injEq, pVert_val, aVert_val, aPrimeVert_val, mLVert_val,
                baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val] at h; omega)
        · subst heq
          rw [mem_biCliqueEdges] at he1
          have h1 := hge e₁.1 he1.1; have h2 := hge e₁.2 he1.2.1
          obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp he2
          have hi' := List.mem_range.mp hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;>
            (simp only [mkArc_val, pVert_val, aVert_val, aPrimeVert_val,
              bpisHubCard_val] at h1 h2; omega)
      · rcases List.mem_append.mp he with hbi | hconn
        · rw [mem_biCliqueEdges] at hbi
          exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hbi.1),
            Finset.mem_union_right _ (List.mem_toFinset.mpr hbi.2.1), hbi.2.2, Or.inl hbi.1⟩
        · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hconn
          have hi' := List.mem_range.mp hi
          have hmi : mLVert n s i ∈ (List.range n).map (mLVert n s) :=
            List.mem_map_of_mem hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact ⟨Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, pVert_val, bpisHubCard_val]; omega)),
              Finset.mem_union_right _ (List.mem_toFinset.mpr hmi),
              by simp only [mkArc_val, pVert_val, mLVert_val, baseML_val, baseSR_val, baseSL_val,
                bpisHubCard_val]; omega,
              Or.inr hmi⟩
          · exact ⟨Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, aVert_val, bpisHubCard_val]; omega)),
              Finset.mem_union_right _ (List.mem_toFinset.mpr hmi),
              by simp only [mkArc_val, aVert_val, mLVert_val, baseML_val, baseSR_val, baseSL_val,
                bpisHubCard_val]; omega,
              Or.inr hmi⟩
          · exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hmi),
              Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, aPrimeVert_val, bpisHubCard_val]; omega)),
              by simp only [mkArc_val, aPrimeVert_val, mLVert_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]; omega,
              Or.inl hmi⟩
          · exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hmi),
              Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, pVert_val, bpisHubCard_val]; omega)),
              by simp only [mkArc_val, pVert_val, mLVert_val, baseML_val, baseSR_val, baseSL_val,
                bpisHubCard_val]; omega,
              Or.inl hmi⟩
    · obtain ⟨s, hs, rfl⟩ := by simpa [bpisSurjRCliques, List.mem_map, List.mem_range] using hc
      have hvs_nd : ((List.range n).map (mRVert n s)).Nodup :=
        List.nodup_range.map fun a b h => by simp only [mRVert_val] at h; omega
      have hge : ∀ v ∈ (List.range n).map (mRVert n s), bpisHubCard n ≤ v := fun v hv => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
        simp only [mRVert_val, baseMR_val, baseML_val, baseSR_val, baseSL_val]; omega
      refine ⟨hvs_nd, by simp, ?_, hdisj_of hge, fun e he => ?_⟩
      · rw [List.nodup_append]
        refine ⟨nodup_biCliqueEdges hvs_nd, ?_, fun e₁ he1 e₂ he2 heq => ?_⟩
        · rw [List.nodup_flatMap]
          refine ⟨fun i hi => ?_, ?_⟩
          · have hi' := List.mem_range.mp hi
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
              and_true, not_or, true_and, not_false_eq_true, mkArc_val, Prod.mk.injEq, qVert_val,
                bVert_val,
              bPrimeVert_val, mRVert_val, baseMR_val, baseML_val, baseSR_val, baseSL_val,
                bpisHubCard_val]
            (repeat' constructor) <;> omega
          · refine List.nodup_range.imp_of_mem fun {i j} hi hj hne e he₁ he₂ => ?_
            have hi' := List.mem_range.mp hi; have hj' := List.mem_range.mp hj
            simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc_val] at he₁ he₂
            rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with h | h | h | h <;>
              (simp only [Prod.mk.injEq, qVert_val, bVert_val, bPrimeVert_val, mRVert_val,
                baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val] at h; omega)
        · subst heq
          rw [mem_biCliqueEdges] at he1
          have h1 := hge e₁.1 he1.1; have h2 := hge e₁.2 he1.2.1
          obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp he2
          have hi' := List.mem_range.mp hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;>
            (simp only [mkArc_val, qVert_val, bVert_val, bPrimeVert_val,
              bpisHubCard_val] at h1 h2; omega)
      · rcases List.mem_append.mp he with hbi | hconn
        · rw [mem_biCliqueEdges] at hbi
          exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hbi.1),
            Finset.mem_union_right _ (List.mem_toFinset.mpr hbi.2.1), hbi.2.2, Or.inl hbi.1⟩
        · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hconn
          have hi' := List.mem_range.mp hi
          have hmi : mRVert n s i ∈ (List.range n).map (mRVert n s) :=
            List.mem_map_of_mem hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl
          · exact ⟨Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, qVert_val, bpisHubCard_val]; omega)),
              Finset.mem_union_right _ (List.mem_toFinset.mpr hmi),
              by simp only [mkArc_val, qVert_val, mRVert_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]; omega,
              Or.inr hmi⟩
          · exact ⟨Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, bVert_val, bpisHubCard_val]; omega)),
              Finset.mem_union_right _ (List.mem_toFinset.mpr hmi),
              by simp only [mkArc_val, bVert_val, mRVert_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]; omega,
              Or.inr hmi⟩
          · exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hmi),
              Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, bPrimeVert_val, bpisHubCard_val]; omega)),
              by simp only [mkArc_val, bPrimeVert_val, mRVert_val, baseMR_val, baseML_val,
                baseSR_val, baseSL_val, bpisHubCard_val]
                 omega,
              Or.inl hmi⟩
          · exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hmi),
              Finset.mem_union_left _ (Finset.mem_range.mpr
                (by simp only [mkArc_val, qVert_val, bpisHubCard_val]; omega)),
              by simp only [mkArc_val, qVert_val, mRVert_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]; omega,
              Or.inl hmi⟩
    · obtain ⟨⟨e0, r⟩, her, rfl⟩ := List.mem_map.mp hc
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp her
      simp only [List.length_zipIdx] at hidx
      simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨hu₁, hu₂, hv₁, hv₂⟩ := hvalid validE[idx] (List.getElem_mem hidx)
      have hvs_nd : ([cVert n idx 0, cVert n idx 1, cVert n idx 2, cVert n idx 3]).Nodup := by
        simp [cVert_val]
      have hge : ∀ v ∈ [cVert n idx 0, cVert n idx 1, cVert n idx 2, cVert n idx 3],
          bpisHubCard n ≤ v := fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;>
          (simp only [cVert_val, baseK_val, baseMR_val, baseML_val, baseSR_val, baseSL_val]; omega)
      refine ⟨hvs_nd, by simp, ?_, hdisj_of hge, fun e he => ?_⟩
      · rw [List.nodup_append]
        refine ⟨nodup_biCliqueEdges hvs_nd, ?_, fun e₁ he1 e₂ he2 heq => ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
            and_true, not_or, not_false_eq_true, mkArc_val, Prod.mk.injEq, cVert_val, baseK_val,
              baseMR_val,
            baseML_val, baseSR_val, baseSL_val, bpisHubCard_val, aPrimeVert_val, pVert_val,
              aVert_val, bPrimeVert_val, qVert_val, bVert_val]
          (repeat' constructor) <;> omega
        · subst heq
          rw [mem_biCliqueEdges] at he1
          have h1 := hge e₁.1 he1.1; have h2 := hge e₁.2 he1.2.1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
          rcases he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [mkArc_val, aPrimeVert_val, pVert_val, aVert_val, bPrimeVert_val,
              qVert_val, bVert_val,
              bpisHubCard_val] at h1 h2; omega)
      · rcases List.mem_append.mp he with hbi | hconn
        · rw [mem_biCliqueEdges] at hbi
          exact ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hbi.1),
            Finset.mem_union_right _ (List.mem_toFinset.mpr hbi.2.1), hbi.2.2, Or.inl hbi.1⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hconn
          rcases hconn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact ⟨Finset.mem_union_left _ (Finset.mem_range.mpr
                  (by simp only [mkArc_val, aPrimeVert_val, pVert_val, bPrimeVert_val, qVert_val,
                        bpisHubCard_val]; omega)),
                Finset.mem_union_right _ (by simp [mkArc_val]),
                by simp only [mkArc_val, aPrimeVert_val, pVert_val, bPrimeVert_val, qVert_val,
                     cVert_val, baseK_val, baseMR_val, baseML_val, baseSR_val, baseSL_val,
                     bpisHubCard_val]; omega,
                Or.inr (by simp [mkArc_val])⟩
            | exact ⟨Finset.mem_union_right _ (by simp [mkArc_val]),
                Finset.mem_union_left _ (Finset.mem_range.mpr
                  (by simp only [mkArc_val, pVert_val, aVert_val, qVert_val, bVert_val,
                        bpisHubCard_val]; omega)),
                by simp only [mkArc_val, pVert_val, aVert_val, qVert_val, bVert_val, cVert_val,
                     baseK_val, baseMR_val, baseML_val, baseSR_val, baseSL_val,
                     bpisHubCard_val]; omega,
                Or.inl (by simp [mkArc_val])⟩
  · have hpw_sL : (bpisSlotLCliques n).Pairwise
        (fun c₁ c₂ => Disjoint c₁.1.toFinset c₂.1.toFinset) := by
      unfold bpisSlotLCliques
      rw [List.pairwise_flatMap]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [List.pairwise_map]
        refine List.pairwise_lt_range.imp_of_mem fun {d₁ d₂} hd₁ hd₂ hlt => ?_
        have hd₁' := List.mem_range.mp hd₁; have hd₂' := List.mem_range.mp hd₂
        refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty, Finset.mem_insert,
          Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> (simp only [xLVert_val] at h; omega)
      · refine List.pairwise_lt_range.imp_of_mem fun {i₁ i₂} _ _ hlt c₁ hc₁ c₂ hc₂ => ?_
        obtain ⟨d₁, hd₁, rfl⟩ := List.mem_map.mp hc₁
        obtain ⟨d₂, hd₂, rfl⟩ := List.mem_map.mp hc₂
        have hd₁' := List.mem_range.mp hd₁; have hd₂' := List.mem_range.mp hd₂
        have hlt_q : i₁ * (n - 1) + d₁ < i₂ * (n - 1) + d₂ := by
          calc i₁ * (n - 1) + d₁ < i₁ * (n - 1) + (n - 1) := by omega
            _ = (i₁ + 1) * (n - 1) := by ring
            _ ≤ i₂ * (n - 1) := Nat.mul_le_mul_right _ hlt
            _ ≤ i₂ * (n - 1) + d₂ := Nat.le_add_right _ _
        refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty, Finset.mem_insert,
          Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> (simp only [xLVert_val] at h; omega)
    have hpw_sR : (bpisSlotRCliques n).Pairwise
        (fun c₁ c₂ => Disjoint c₁.1.toFinset c₂.1.toFinset) := by
      unfold bpisSlotRCliques
      rw [List.pairwise_flatMap]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [List.pairwise_map]
        refine List.pairwise_lt_range.imp_of_mem fun {d₁ d₂} hd₁ hd₂ hlt => ?_
        have hd₁' := List.mem_range.mp hd₁; have hd₂' := List.mem_range.mp hd₂
        refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty, Finset.mem_insert,
          Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> (simp only [xRVert_val] at h; omega)
      · refine List.pairwise_lt_range.imp_of_mem fun {i₁ i₂} _ _ hlt c₁ hc₁ c₂ hc₂ => ?_
        obtain ⟨d₁, hd₁, rfl⟩ := List.mem_map.mp hc₁
        obtain ⟨d₂, hd₂, rfl⟩ := List.mem_map.mp hc₂
        have hd₁' := List.mem_range.mp hd₁; have hd₂' := List.mem_range.mp hd₂
        have hlt_q : i₁ * (n - 1) + d₁ < i₂ * (n - 1) + d₂ := by
          calc i₁ * (n - 1) + d₁ < i₁ * (n - 1) + (n - 1) := by omega
            _ = (i₁ + 1) * (n - 1) := by ring
            _ ≤ i₂ * (n - 1) := Nat.mul_le_mul_right _ hlt
            _ ≤ i₂ * (n - 1) + d₂ := Nat.le_add_right _ _
        refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty, Finset.mem_insert,
          Finset.mem_singleton] at hv1 hv2
        rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> (simp only [xRVert_val] at h; omega)
    have hpw_uL : (bpisSurjLCliques n).Pairwise
        (fun c₁ c₂ => Disjoint c₁.1.toFinset c₂.1.toFinset) := by
      unfold bpisSurjLCliques
      rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {s₁ s₂} _ _ hlt => ?_
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv1)
      obtain ⟨i₂, hi₂, h⟩ := List.mem_map.mp (List.mem_toFinset.mp hv2)
      have hi₁' := List.mem_range.mp hi₁; have hi₂' := List.mem_range.mp hi₂
      have hlt_q : s₁ * n + i₁ < s₂ * n + i₂ := by
        calc s₁ * n + i₁ < s₁ * n + n := by omega
          _ = (s₁ + 1) * n := by ring
          _ ≤ s₂ * n := Nat.mul_le_mul_right _ hlt
          _ ≤ s₂ * n + i₂ := Nat.le_add_right _ _
      simp only [mLVert_val] at h; omega
    have hpw_uR : (bpisSurjRCliques n).Pairwise
        (fun c₁ c₂ => Disjoint c₁.1.toFinset c₂.1.toFinset) := by
      unfold bpisSurjRCliques
      rw [List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun {s₁ s₂} _ _ hlt => ?_
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv1)
      obtain ⟨i₂, hi₂, h⟩ := List.mem_map.mp (List.mem_toFinset.mp hv2)
      have hi₁' := List.mem_range.mp hi₁; have hi₂' := List.mem_range.mp hi₂
      have hlt_q : s₁ * n + i₁ < s₂ * n + i₂ := by
        calc s₁ * n + i₁ < s₁ * n + n := by omega
          _ = (s₁ + 1) * n := by ring
          _ ≤ s₂ * n := Nat.mul_le_mul_right _ hlt
          _ ≤ s₂ * n + i₂ := Nat.le_add_right _ _
      simp only [mRVert_val] at h; omega
    have hpw_cf : (bpisConflictCliques n validE).Pairwise
        (fun c₁ c₂ => Disjoint c₁.1.toFinset c₂.1.toFinset) := by
      unfold bpisConflictCliques
      rw [List.pairwise_map]
      have hzip_pw : validE.zipIdx.Pairwise fun a b => a.2 < b.2 := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hlt
        simp only [List.getElem_zipIdx]
        omega
      refine hzip_pw.imp fun {a b} hlt => ?_
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty, Finset.mem_insert,
        Finset.mem_singleton] at hv1 hv2
      rcases hv1 with rfl | rfl | rfl | rfl <;> rcases hv2 with h | h | h | h <;>
        (simp only [cVert_val] at h; omega)
    unfold bpisCliquesList
    have h12 := List.pairwise_append.mpr ⟨hpw_sL, hpw_sR,
      pairwise_disjoint_of_bounds (fun c hc v hv => (hslotL_bd c hc v hv).2)
        (fun c hc v hv => (hslotR_bd c hc v hv).1) le_rfl⟩
    have h12_hi : ∀ c ∈ bpisSlotLCliques n ++ bpisSlotRCliques n, ∀ v ∈ c.1, v < baseML n := by
      intro c hc v hv
      rcases List.mem_append.mp hc with h | h
      · have hlt := (hslotL_bd c h v hv).2; simp only [baseML_val] at hlt ⊢; omega
      · exact (hslotR_bd c h v hv).2
    have h123 := List.pairwise_append.mpr ⟨h12, hpw_uL,
      pairwise_disjoint_of_bounds h12_hi (fun c hc v hv => (hsurjL_bd c hc v hv).1) le_rfl⟩
    have h123_hi : ∀ c ∈ bpisSlotLCliques n ++ bpisSlotRCliques n ++ bpisSurjLCliques n,
        ∀ v ∈ c.1, v < baseMR n := by
      intro c hc v hv
      rcases List.mem_append.mp hc with h | h
      · have hlt := h12_hi c h v hv; simp only [baseMR_val] at hlt ⊢; omega
      · exact (hsurjL_bd c h v hv).2
    have h1234 := List.pairwise_append.mpr ⟨h123, hpw_uR,
      pairwise_disjoint_of_bounds h123_hi (fun c hc v hv => (hsurjR_bd c hc v hv).1) le_rfl⟩
    have h1234_hi : ∀ c ∈ bpisSlotLCliques n ++ bpisSlotRCliques n ++ bpisSurjLCliques n ++
        bpisSurjRCliques n, ∀ v ∈ c.1, v < baseK n := by
      intro c hc v hv
      rcases List.mem_append.mp hc with h | h
      · have hlt := h123_hi c h v hv; simp only [baseK_val] at hlt ⊢; omega
      · exact (hsurjR_bd c h v hv).2
    exact List.pairwise_append.mpr ⟨h1234, hpw_cf,
      pairwise_disjoint_of_bounds h1234_hi hconf_bd le_rfl⟩

theorem opsToTree_bpisCoreOps_props {n : ℕ} (hn : 1 ≤ n)
    {validE : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hvalid : ∀ e ∈ validE, e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < n ∧ e.2.2 < n) :
    let t := opsToTree (bpisCoreOps n validE)
    t.Valid ∧
    t.bag = ∅ ∧
    t.width ≤ 7 * n + 5 ∧
    (∀ a b, t.processedGraph.Adj a b ↔ (a, b) ∈ (bpisCoreGraph n validE).edges) := by
  dsimp only [bpisCoreOps]
  rw [← applyOps_leaf, applyOps_append, applyOps_append, applyOps_append]
  set t1 := applyOps (.leaf : EdgeNiceTree ℕ) ((List.range (bpisHubCard n)).map opIntroV)
  set t2 := applyOps t1 ((bpisHubEdges n).map fun e => opIntroE e.1 e.2)
  set t3 := applyOps t2 ((bpisCliquesList n validE).flatMap fun c => cliqueOps c.1 c.2)
  have hleaf : (EdgeNiceTree.leaf : EdgeNiceTree ℕ).Valid := trivial
  obtain ⟨hv1, hbag1, hsub1, hpg1, hmax1⟩ := applyOps_introVerts (List.range (bpisHubCard n))
    .leaf hleaf List.nodup_range (by simp)
  change t1.Valid at hv1; change t1.bag = _ at hbag1; change t1.subtreeVerts = _ at hsub1
  change t1.processedGraph = _ at hpg1; change t1.maxBagCard ≤ _ at hmax1
  have hbag1' : t1.bag = Finset.range (bpisHubCard n) := by
    rw [hbag1]; ext x; simp
  have hsub1' : t1.subtreeVerts = Finset.range (bpisHubCard n) := by
    rw [hsub1]; ext x; simp
  have hhubE_ok : ∀ e ∈ bpisHubEdges n,
      e.1 ∈ t1.bag ∧ e.2 ∈ t1.bag ∧ e.1 ≠ e.2 ∧ ¬ t1.processedGraph.Adj e.1 e.2 := by
    intro e he
    obtain ⟨h1, h2, hne⟩ := bpisHubEdges_props hn he
    rw [hbag1', hpg1]
    exact ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2, hne, fun h => h⟩
  obtain ⟨hv2, hbag2, hsub2, hpg2, hmax2⟩ :=
    applyOps_introEdges (bpisHubEdges n) t1 hv1 (bpisHubEdges_nodup hn) hhubE_ok
  change t2.Valid at hv2; change t2.bag = _ at hbag2; change t2.subtreeVerts = _ at hsub2
  change ∀ a b, t2.processedGraph.Adj a b ↔ _ at hpg2; change t2.maxBagCard = _ at hmax2
  have hbag2' : t2.bag = Finset.range (bpisHubCard n) := hbag2.trans hbag1'
  have hsub2' : t2.subtreeVerts = Finset.range (bpisHubCard n) := hsub2.trans hsub1'
  obtain ⟨hclq_all, hclq_pw⟩ := bpisCliquesList_props hn hvalid
  have hclq_ok : ∀ c ∈ bpisCliquesList n validE,
      c.1.Nodup ∧ c.1.length ≤ max n 4 ∧ c.2.Nodup ∧
      Disjoint c.1.toFinset t2.subtreeVerts ∧
      ∀ e ∈ c.2, e.1 ∈ t2.bag ∪ c.1.toFinset ∧ e.2 ∈ t2.bag ∪ c.1.toFinset ∧
        e.1 ≠ e.2 ∧ (e.1 ∈ c.1 ∨ e.2 ∈ c.1) := by
    intro c hc; rw [hbag2', hsub2']; exact hclq_all c hc
  obtain ⟨hv3, hbag3, _, hpg3, hmax3⟩ :=
    applyOps_cliques (bpisCliquesList n validE) (max n 4) t2 hv2 hclq_ok hclq_pw
  change t3.Valid at hv3; change t3.bag = _ at hbag3
  change ∀ a b, t3.processedGraph.Adj a b ↔ _ at hpg3; change t3.maxBagCard ≤ _ at hmax3
  have hbag3' : t3.bag = Finset.range (bpisHubCard n) := hbag3.trans hbag2'
  have hsub_for : (List.range (bpisHubCard n)).toFinset ⊆ t3.bag := by
    rw [hbag3']; intro x hx; simpa using hx
  obtain ⟨hv4, hbag4, _, hpg4, hmax4⟩ :=
    applyOps_forgetVerts (List.range (bpisHubCard n)) t3 hv3 List.nodup_range hsub_for
  refine ⟨hv4, ?_, ?_, fun a b => ?_⟩
  · rw [hbag4, hbag3']; ext x; simp
  · rw [EdgeNiceTree.width_eq_maxBagCard_sub_one, hmax4]
    rw [hbag2', hmax2, Finset.card_range] at hmax3
    simp only [EdgeNiceTree.maxBagCard_leaf, EdgeNiceTree.bag_leaf, Finset.card_empty, zero_add,
      List.length_range] at hmax1
    simp only [bpisHubCard_val] at hmax1 hmax3
    omega
  · rw [hpg4, hpg3, hpg2, hpg1, bpisCliquesList_edges_eq, bpisCoreGraph_edges]
    simp only [EdgeNiceTree.processedGraph_leaf, Digraph.bot_adj, false_or, List.mem_append,
      or_assoc]

/-! ### Exact equivalence, treewidth bound, and ETH / SH lower bounds -/

private theorem dfvs_core_iff_fvs {n : ℕ} (hn : 1 ≤ n)
    {validE : List ((ℕ × ℕ) × (ℕ × ℕ))}
    (hvalid : ∀ e ∈ validE, e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < n ∧ e.2.2 < n)
    {D : _root_.Digraph ℕ}
    (hD : ∀ a b, D.Adj a b ↔ (a, b) ∈ (bpisCoreGraph n validE).edges) (B : ℕ) :
    (⟨bpisCoreGraph n validE, B⟩ : DFVSInstance) ∈ DFVS ↔
      ∃ J : Finset ℕ, J.card ≤ B ∧ IsFeedbackVertexSet D (J : Set ℕ) := by
  classical
  rw [mem_FeedbackVertexSet_iff]
  constructor
  · rintro ⟨R, _, hRcard, hacyc⟩
    obtain ⟨f, _, hf⟩ := Graph.exists_rank_of_isDirAcyclic hacyc
    refine ⟨R, hRcard, fun v₀ hcyc => ?_⟩
    have hlt : ∀ {a b : ((R : Set ℕ)ᶜ : Set ℕ)},
        Relation.TransGen (D.induce (R : Set ℕ)ᶜ).Adj a b → f a.1 < f b.1 := by
      intro a b htr
      induction htr with
      | single h =>
        rename_i b'
        have he : (a.1, b'.1) ∈ (bpisCoreGraph n validE).edges :=
          (hD _ _).mp (Digraph.induce_adj.mp h)
        obtain ⟨_, ha_lt, hb_lt, _⟩ := bpisCoreGraph_edge_props hn hvalid he
        exact hf a.1 b'.1 (Graph.dirAdj_deleteVerts.mpr
          ⟨⟨List.mem_range.mpr ha_lt, List.mem_range.mpr hb_lt, he⟩, a.2, b'.2⟩)
      | @tail c d _ h ih =>
        have he : (c.1, d.1) ∈ (bpisCoreGraph n validE).edges :=
          (hD _ _).mp (Digraph.induce_adj.mp h)
        obtain ⟨_, hc_lt, hd_lt, _⟩ := bpisCoreGraph_edge_props hn hvalid he
        exact ih.trans (hf c.1 d.1 (Graph.dirAdj_deleteVerts.mpr
          ⟨⟨List.mem_range.mpr hc_lt, List.mem_range.mpr hd_lt, he⟩, c.2, d.2⟩))
    exact Nat.lt_irrefl _ (hlt hcyc)
  · rintro ⟨J, hJcard, hFVS⟩
    set N := bpisTotalVertsAux n validE.length
    let R := J ∩ Finset.range N
    refine ⟨R, fun v hv => List.mem_range.mpr (Finset.mem_range.mp (Finset.mem_inter.mp hv).2),
      (Finset.card_le_card Finset.inter_subset_left).trans hJcard, ?_⟩
    let anc (v : ℕ) : Finset ℕ := (Finset.range N).filter fun u =>
      ∃ hu : u ∉ J, ∃ hv : v ∉ J,
        Relation.TransGen (D.induce (J : Set ℕ)ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩
    refine Graph.isDirAcyclic_of_rank (f := fun v => (anc v).card) fun u v huv => ?_
    obtain ⟨⟨huV, hvV, he⟩, huR, hvR⟩ := Graph.dirAdj_deleteVerts.mp huv
    have hu_lt : u < N := List.mem_range.mp huV
    have hv_lt : v < N := List.mem_range.mp hvV
    have huJ : u ∉ J := fun h => huR (Finset.mem_inter.mpr ⟨h, Finset.mem_range.mpr hu_lt⟩)
    have hvJ : v ∉ J := fun h => hvR (Finset.mem_inter.mpr ⟨h, Finset.mem_range.mpr hv_lt⟩)
    have hadj : D.Adj u v := (hD u v).mpr he
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩)
    · obtain ⟨hxN, hxJ, _, htr⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxN, hxJ, hvJ, htr.tail (Digraph.induce_adj.mpr hadj)⟩
    · have hu_in : u ∈ anc v :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, huJ, hvJ,
          .single (Digraph.induce_adj.mpr hadj)⟩
      rw [← heq] at hu_in
      obtain ⟨_, huJ', _, htr⟩ := Finset.mem_filter.mp hu_in
      exact hFVS ⟨u, huJ'⟩ htr

/-- **Exact Membership Equivalence for `Erasibility2D`**: `bpisToErasibility G` belongs to
`Erasibility2D` if and only if `G` belongs to `BipartitePermutationIndependentSet`. -/
theorem bpisToErasibility_mem_iff (G : BipartitePermutationGraph) :
    bpisToErasibility G ∈ Erasibility2D ↔ G ∈ BipartitePermutationIndependentSet := by
  rw [← bpisToDFVS_mem_iff G]
  unfold bpisToErasibility
  by_cases h0 : G.1 == 0
  · have hG0 : G.1 = 0 := by simpa using h0
    rw [bpisToDFVS_of_zero hG0]
    simp only [h0, ↓reduceIte]
    have hK_eq : (EncodedSimplicialComplex.mk []).toComplex =
      wipsComplex (.leaf : EdgeNiceTree ℕ) 0 :=
      encodedComplex_wipsFlatTris_eq [] trivial
    constructor
    · intro _
      rw [mem_FeedbackVertexSet_iff]
      refine ⟨∅, by simp, Nat.zero_le _, Graph.isDirAcyclic_of_rank (f := fun _ => 0) ?_⟩
      intro u v huv; simp [Graph.DirAdj, Graph.deleteVerts] at huv
    · intro _
      refine ⟨hK_eq ▸ isTwoDim_wipsComplex (t := (.leaf : EdgeNiceTree ℕ)) trivial 0,
        ∅, fun _ h => (Finset.notMem_empty _ h).elim, Nat.zero_le _, ?_⟩
      rw [hK_eq]
      exact (forward_fvs_to_erasibility (t := (.leaf : EdgeNiceTree ℕ)) trivial rfl 0
        (J := ∅) (fun _ h => by
          cases h with
          | single h1 => exact Digraph.induce_adj.mp h1
          | tail _ h1 => exact Digraph.induce_adj.mp h1)).2.2
  · have hn : 1 ≤ G.1 := by simp at h0; omega
    rw [bpisToDFVS_of_pos hn]
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    set validE := bpisValidEdges G
    have hvalid : ∀ e ∈ validE, e.1.1 < G.1 ∧ e.1.2 < G.1 ∧ e.2.1 < G.1 ∧ e.2.2 < G.1 :=
      fun _ he => (mem_bpisValidEdges.mp he).2
    obtain ⟨hval, hbag, _, hadj⟩ := opsToTree_bpisCoreOps_props hn hvalid
    have hK_eq : (EncodedSimplicialComplex.mk (wipsFlatTris (bpisCoreOps G.1 validE))).toComplex =
        wipsComplex (opsToTree (bpisCoreOps G.1 validE)) 0 :=
      encodedComplex_wipsFlatTris_eq _ hval
    have h2 : Morse.PreAbstractSimplicialComplex.IsTwoDim
        (EncodedSimplicialComplex.mk (wipsFlatTris (bpisCoreOps G.1 validE))).toComplex :=
      hK_eq ▸ isTwoDim_wipsComplex hval 0
    rw [mem_erasibility2D_iff, and_iff_right h2, hK_eq,
      ← exists_fvs_card_le_iff_exists_erasible_card_le hval hbag 0
        (bpisBudgetAux G.1 validE.length),
      ← dfvs_core_iff_fvs hn hvalid hadj]

/-- **Exact Membership Equivalence for `Erasibility2DCoface4`**: every complex produced by
`bpisToErasibility G` has top coface degree at most `4`, so `bpisToErasibility G ∈
Erasibility2DCoface4 ↔ G ∈ BipartitePermutationIndependentSet`. -/
theorem hasTopCofaceDegreeAtMost_bpisToErasibility (G : BipartitePermutationGraph) :
    HasTopCofaceDegreeAtMost (bpisToErasibility G).complex.toComplex 4 := by
  unfold bpisToErasibility
  by_cases h0 : G.1 == 0
  · simp only [h0, ↓reduceIte]
    have hK0 : (EncodedSimplicialComplex.mk []).toComplex =
      wipsComplex (.leaf : EdgeNiceTree ℕ) 0 :=
      encodedComplex_wipsFlatTris_eq [] trivial
    rw [hK0]
    exact hasTopCofaceDegreeAtMost_wipsComplex (t := (.leaf : EdgeNiceTree ℕ)) trivial 0
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hn : 1 ≤ G.1 := by simp at h0; omega
    have hvalid : ∀ e ∈ bpisValidEdges G, e.1.1 < G.1 ∧ e.1.2 < G.1 ∧ e.2.1 < G.1 ∧ e.2.2 < G.1 :=
      fun _ he => (mem_bpisValidEdges.mp he).2
    obtain ⟨hval, _, _, _⟩ := opsToTree_bpisCoreOps_props hn hvalid
    rw [encodedComplex_wipsFlatTris_eq _ hval]
    exact hasTopCofaceDegreeAtMost_wipsComplex hval 0

theorem bpisToErasibility_mem_coface4_iff (G : BipartitePermutationGraph) :
    bpisToErasibility G ∈ Erasibility2DCoface4 ↔ G ∈ BipartitePermutationIndependentSet :=
  ⟨fun h => (bpisToErasibility_mem_iff G).mp h.1,
   fun h => ⟨(bpisToErasibility_mem_iff G).mpr h, hasTopCofaceDegreeAtMost_bpisToErasibility G⟩⟩

/-- **Linear Hasse-diagram treewidth bound for `bpisToErasibility`**:
`erasibilityTreewidth (bpisToErasibility G) ≤ 2100 * G.1 + 2260`. -/
theorem erasibilityTreewidth_bpisToErasibility_le (G : BipartitePermutationGraph) :
    erasibilityTreewidth (bpisToErasibility G) ≤ 2100 * G.1 + 2260 := by
  rw [erasibilityTreewidth_eq_complexTreewidth]
  unfold bpisToErasibility
  by_cases h0 : G.1 == 0
  · simp only [h0, ↓reduceIte]
    have hK0 : (EncodedSimplicialComplex.mk []).toComplex =
      wipsComplex (.leaf : EdgeNiceTree ℕ) 0 :=
      encodedComplex_wipsFlatTris_eq [] trivial
    rw [hK0]
    exact (complexTreewidth_wipsComplex_le (t := (.leaf : EdgeNiceTree ℕ)) trivial 0).trans
      (by simp [EdgeNiceTree.width_eq_maxBagCard_sub_one])
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hn : 1 ≤ G.1 := by simp at h0; omega
    have hvalid : ∀ e ∈ bpisValidEdges G, e.1.1 < G.1 ∧ e.1.2 < G.1 ∧ e.2.1 < G.1 ∧ e.2.2 < G.1 :=
      fun _ he => (mem_bpisValidEdges.mp he).2
    obtain ⟨hval, _, hw, _⟩ := opsToTree_bpisCoreOps_props hn hvalid
    rw [encodedComplex_wipsFlatTris_eq _ hval]
    have htw := complexTreewidth_wipsComplex_le hval 0
    omega

/-- **Unconditional Subexponential-Time Transfer (`BPIS ← Erasibility2DCoface4`)**. -/
theorem decidableInSubexpTime_bpis_of_erasibility_coface4_treewidth
    (h : DecidableInSubexpTime Erasibility2DCoface4 encErasibility
      fun x => erasibilityTreewidth x * Nat.log 2 (erasibilityTreewidth x)) :
    DecidableInSubexpTime BipartitePermutationIndependentSet encBipartitePermutationGraph
      fun G => G.1 * Nat.log 2 G.1 := by
  refine h.of_reduction computableInPolyTime_bpisToErasibility
    (fun G => (bpisToErasibility_mem_coface4_iff G).symm) (c := 122136) fun G => ?_
  have hlin := mul_log_le_of_linear (erasibilityTreewidth_bpisToErasibility_le G)
  have hlog : Nat.log 2 (2100 + 2260 + 2) = 12 := by decide
  rw [hlog] at hlin
  omega

/-- **Unconditional Subexponential-Time Transfer (`BPIS ← Erasibility2D`)**. -/
theorem decidableInSubexpTime_bpis_of_erasibility_treewidth
    (h : DecidableInSubexpTime Erasibility2D encErasibility
      fun x => erasibilityTreewidth x * Nat.log 2 (erasibilityTreewidth x)) :
    DecidableInSubexpTime BipartitePermutationIndependentSet encBipartitePermutationGraph
      fun G => G.1 * Nat.log 2 G.1 := by
  refine h.of_reduction computableInPolyTime_bpisToErasibility
    (fun G => (bpisToErasibility_mem_iff G).symm) (c := 122136) fun G => ?_
  have hlin := mul_log_le_of_linear (erasibilityTreewidth_bpisToErasibility_le G)
  have hlog : Nat.log 2 (2100 + 2260 + 2) = 12 := by decide
  rw [hlog] at hlin
  omega

/-- **Theorem 13 (`\label{thm:erasibility-eth}`, `00ARXIVmain.tex:609-615`, coface degree `≤ 4`)**:
assuming `ETH`, two-dimensional **Erasibility** on complexes of top coface degree at most `4`
parameterized by Hasse treewidth $k$ cannot be decided in time $2^{o(k \log k)} \cdot
\mathrm{poly}(|x|)$. -/
theorem erasibility_coface4_eth_lower_bound (hETH : ETH) :
    ¬ DecidableInSubexpTime Erasibility2DCoface4 encErasibility
      fun x => erasibilityTreewidth x * Nat.log 2 (erasibilityTreewidth x) :=
  fun hsub => hETH.not_decidableInSubexpTime_BipartitePermutationIndependentSet
    (decidableInSubexpTime_bpis_of_erasibility_coface4_treewidth hsub)

/-- **Theorem 13 (`\label{thm:erasibility-eth}`, general two-dimensional `Erasibility`)**: assuming
`ETH`, `Erasibility2D` parameterized by Hasse treewidth $k$ admits no $2^{o(k \log k)} \cdot
\mathrm{poly}(|x|)$-time algorithm. -/
theorem erasibility_eth_lower_bound (hETH : ETH) :
    ¬ DecidableInSubexpTime Erasibility2D encErasibility
      fun x => erasibilityTreewidth x * Nat.log 2 (erasibilityTreewidth x) :=
  fun hsub => hETH.not_decidableInSubexpTime_BipartitePermutationIndependentSet
    (decidableInSubexpTime_bpis_of_erasibility_treewidth hsub)

/-- **Satisfiability Hypothesis (`SH`) lower bound for `Erasibility2DCoface4`**. -/
theorem erasibility_coface4_sh_lower_bound (hSH : SH) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ¬ DecidableInPowerExpTime Erasibility2DCoface4 encErasibility erasibilityTreewidth p := by
  intro hFast
  apply hSH.not_decidableInPowerExpTime_BipartitePermutationIndependentSet hp hp1
  have hsize : ∀ G : BipartitePermutationGraph,
      (erasibilityTreewidth (bpisToErasibility G) + 1 : ℝ) ≤
        ((2260 : ℕ) + 1 : ℝ) * (G.1 + 1 : ℝ) ^ (1 : ℝ) := by
    intro G
    rw [Real.rpow_one]
    have htw := erasibilityTreewidth_bpisToErasibility_le G
    exact_mod_cast (show erasibilityTreewidth (bpisToErasibility G) + 1 ≤
      (2260 + 1) * (G.1 + 1) by omega)
  simpa only [one_mul] using hFast.of_polyTime_reduction computableInPolyTime_bpisToErasibility
    (fun G => (bpisToErasibility_mem_coface4_iff G).symm) hsize zero_le_one hp.le

/-- **Satisfiability Hypothesis (`SH`) lower bound for `Erasibility2D`**. -/
theorem erasibility_sh_lower_bound (hSH : SH) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ¬ DecidableInPowerExpTime Erasibility2D encErasibility erasibilityTreewidth p := by
  intro hFast
  apply hSH.not_decidableInPowerExpTime_BipartitePermutationIndependentSet hp hp1
  have hsize : ∀ G : BipartitePermutationGraph,
      (erasibilityTreewidth (bpisToErasibility G) + 1 : ℝ) ≤
        ((2260 : ℕ) + 1 : ℝ) * (G.1 + 1 : ℝ) ^ (1 : ℝ) := by
    intro G
    rw [Real.rpow_one]
    have htw := erasibilityTreewidth_bpisToErasibility_le G
    exact_mod_cast (show erasibilityTreewidth (bpisToErasibility G) + 1 ≤
      (2260 + 1) * (G.1 + 1) by omega)
  simpa only [one_mul] using hFast.of_polyTime_reduction computableInPolyTime_bpisToErasibility
    (fun G => (bpisToErasibility_mem_iff G).symm) hsize zero_le_one hp.le

/-- **Main Lower Bound for Optimal Morse Matching (`00ARXIVmain.tex:203-206`,
coface degree `≤ 4`)**: assuming `ETH`, two-dimensional **Optimal Morse Matching** on complexes of
top coface degree at most `4` parameterized by Hasse treewidth $k$ cannot be decided in
$2^{o(k \log k)} \cdot \mathrm{poly}(|x|)$ time. -/
theorem omm_coface4_eth_lower_bound (hETH : ETH) :
    ¬ DecidableInSubexpTime OptimalMorseMatching2DCoface4 encOMMDecision
      fun x => ommTreewidth x * Nat.log 2 (ommTreewidth x) := by
  intro hFast
  apply erasibility_coface4_eth_lower_bound hETH
  exact hFast.of_reduction computableInPolyTime_erasibilityToOMM
    (fun x => (erasibilityToOMM_mem_coface4_iff x).symm) (c := 1) fun x => by
      rw [ommTreewidth_erasibilityToOMM]; omega

/-- **Main Lower Bound for Optimal Morse Matching (general 2D complexes)**. -/
theorem omm_eth_lower_bound (hETH : ETH) :
    ¬ DecidableInSubexpTime OptimalMorseMatching2D encOMMDecision
      fun x => ommTreewidth x * Nat.log 2 (ommTreewidth x) := by
  intro hFast
  apply erasibility_eth_lower_bound hETH
  exact hFast.of_reduction computableInPolyTime_erasibilityToOMM
    (fun x => (erasibilityToOMM_mem_iff x).symm) (c := 1) fun x => by
      rw [ommTreewidth_erasibilityToOMM]; omega

/-- **Satisfiability Hypothesis (`SH`) lower bound for `OptimalMorseMatching2DCoface4`**. -/
theorem omm_coface4_sh_lower_bound (hSH : SH) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ¬ DecidableInPowerExpTime OptimalMorseMatching2DCoface4 encOMMDecision ommTreewidth p := by
  intro hFast
  apply erasibility_coface4_sh_lower_bound hSH hp hp1
  have hsize : ∀ x : ErasibilityInstance,
      (ommTreewidth (erasibilityToOMM x) + 1 : ℝ) ≤
        ((0 : ℕ) + 1 : ℝ) * (erasibilityTreewidth x + 1 : ℝ) ^ (1 : ℝ) := fun x => by
    rw [ommTreewidth_erasibilityToOMM, Real.rpow_one, Nat.cast_zero, zero_add, one_mul]
  simpa only [one_mul] using hFast.of_polyTime_reduction computableInPolyTime_erasibilityToOMM
    (fun x => (erasibilityToOMM_mem_coface4_iff x).symm) hsize zero_le_one hp.le

/-- **Satisfiability Hypothesis (`SH`) lower bound for `OptimalMorseMatching2D`**. -/
theorem omm_sh_lower_bound (hSH : SH) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ¬ DecidableInPowerExpTime OptimalMorseMatching2D encOMMDecision ommTreewidth p := by
  intro hFast
  apply erasibility_sh_lower_bound hSH hp hp1
  have hsize : ∀ x : ErasibilityInstance,
      (ommTreewidth (erasibilityToOMM x) + 1 : ℝ) ≤
        ((0 : ℕ) + 1 : ℝ) * (erasibilityTreewidth x + 1 : ℝ) ^ (1 : ℝ) := fun x => by
    rw [ommTreewidth_erasibilityToOMM, Real.rpow_one, Nat.cast_zero, zero_add, one_mul]
  simpa only [one_mul] using hFast.of_polyTime_reduction computableInPolyTime_erasibilityToOMM
    (fun x => (erasibilityToOMM_mem_iff x).symm) hsize zero_le_one hp.le

/-- **Main ETH-Tightness Theorem (`00ARXIVmain.tex:193-206`)**:
1. **Upper bound (`Algorithm.lean`)**: for every finite simplicial complex `K` of Hasse treewidth
   `≤ k` and every real weight function `ω : Face K → ℝ`, `solveFMM` computes `ommOpt K ω` in at
   most `2 ^ (12 * (k + 2) * (log₂ (k + 2) + 1)) * (|Face K| + 1)` DP transitions;
2. **Matching ETH lower bound**: assuming `ETH`, neither two-dimensional `OptimalMorseMatching2D`
   nor its restriction `OptimalMorseMatching2DCoface4` to complexes of top coface degree at most `4`
   can be decided in time $2^{o(k \log k)} \cdot \mathrm{poly}(|x|)$. -/
theorem omm_eth_tight :
    (∀ {ι : Type*} [DecidableEq ι] (K : _root_.PreAbstractSimplicialComplex ι)
        [Fintype (TauCeti.SetLike.Face K)] {k : ℕ}, complexTreewidth K ≤ k →
        ∀ ω : TauCeti.SetLike.Face K → ℝ,
          ∃ N : (underlyingGraph
              (Morse.PreAbstractSimplicialComplex.hasseDigraph K)).NiceTreeDecomposition,
            N.width ≤ k ∧
            solveFMM (Morse.PreAbstractSimplicialComplex.hasseDigraph K) ω N = ommOpt K ω ∧
            totalTransitions
                (refineNiceTree (Morse.PreAbstractSimplicialComplex.hasseDigraph K) N.tree) ≤
              2 ^ (12 * (k + 2) * (Nat.log 2 (k + 2) + 1)) *
                (Fintype.card (TauCeti.SetLike.Face K) + 1)) ∧
    (ETH →
      ¬ DecidableInSubexpTime OptimalMorseMatching2DCoface4 encOMMDecision
          (fun x => ommTreewidth x * Nat.log 2 (ommTreewidth x)) ∧
      ¬ DecidableInSubexpTime OptimalMorseMatching2D encOMMDecision
          (fun x => ommTreewidth x * Nat.log 2 (ommTreewidth x))) :=
  ⟨fun {_} [_] K [_] {_} htw ω => omm_tw_algorithm K htw ω,
   fun hETH => ⟨omm_coface4_eth_lower_bound hETH, omm_eth_lower_bound hETH⟩⟩

end BPISWiPSReduction

/-! ### Non-degenerate intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness: on a directed 2-cycle `0 → 1 → 0`, the WiPS complex is 2D
with top coface degree `≤ 4`, Hasse treewidth `≤ 1060`, non-erasible with `0` deletions, and
erasible after deleting `1` detonator triangle. -/
theorem wips_cycle2_witness :
    let ops : List WipsOp :=
      [opIntroV 0, opIntroV 1, opIntroE 0 1, opIntroE 1 0, opForgetV 0, opForgetV 1]
    let t := opsToTree ops
    t.Valid ∧ t.bag = ∅ ∧
    Morse.PreAbstractSimplicialComplex.IsTwoDim (wipsComplex t 0) ∧
    HasTopCofaceDegreeAtMost (wipsComplex t 0) 4 ∧
    complexTreewidth (wipsComplex t 0) ≤ 1060 ∧
    (¬ Morse.PreAbstractSimplicialComplex.IsErasible (wipsComplex t 0)) ∧
    (∃ S_del : Finset (Finset ℕ),
      (∀ τ ∈ S_del, τ ∈ wipsComplex t 0 ∧ τ.card = 3) ∧
      S_del.card ≤ 1 ∧
      Morse.PreAbstractSimplicialComplex.IsErasible
        (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
          (wipsComplex t 0) (S_del : Set (Finset ℕ)))) := by
  dsimp only
  let ops : List WipsOp :=
    [opIntroV 0, opIntroV 1, opIntroE 0 1, opIntroE 1 0, opForgetV 0, opForgetV 1]
  have ht_eq : opsToTree ops =
      .forgetVertex 1 (.forgetVertex 0 (.introduceEdge 1 0
        (.introduceEdge 0 1 (.introduceVertex 1 (.introduceVertex 0 .leaf))))) := by
    simp only [ops, opsToTree_cons, applyOps_cons, applyOps_nil,
      applyOp_introV, applyOp_introE, applyOp_forgetV]
  have hval : (opsToTree ops).Valid := by
    rw [ht_eq]
    simp [EdgeNiceTree.valid_forgetVertex_iff, EdgeNiceTree.valid_introduceEdge_iff,
      EdgeNiceTree.valid_introduceVertex_iff, EdgeNiceTree.valid_leaf]
  have hbag : (opsToTree ops).bag = ∅ := by
    rw [ht_eq]
    simp only [EdgeNiceTree.bag_forgetVertex, EdgeNiceTree.bag_introduceEdge,
      EdgeNiceTree.bag_introduceVertex, EdgeNiceTree.bag_leaf, insert_empty_eq]
    decide
  have hw : (opsToTree ops).width ≤ 1 := by
    rw [ht_eq, EdgeNiceTree.width_eq_maxBagCard_sub_one]; simp
  have hadj01 : (opsToTree ops).processedGraph.Adj 0 1 := by
    rw [ht_eq]; simp
  have hadj10 : (opsToTree ops).processedGraph.Adj 1 0 := by
    rw [ht_eq]; simp
  refine ⟨hval, hbag, isTwoDim_wipsComplex hval 0, hasTopCofaceDegreeAtMost_wipsComplex hval 0,
    (complexTreewidth_wipsComplex_le hval 0).trans (by omega), ?_, ?_⟩
  · intro her
    have h0 : ∃ S_del : Finset (Finset ℕ),
        (∀ τ ∈ S_del, τ ∈ wipsComplex (opsToTree ops) 0 ∧ τ.card = 3) ∧
        S_del.card ≤ 0 ∧
        Morse.PreAbstractSimplicialComplex.IsErasible
          (Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
            (wipsComplex (opsToTree ops) 0) (S_del : Set (Finset ℕ))) := by
      refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, le_rfl, ?_⟩
      have hdel : Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
          (wipsComplex (opsToTree ops) 0) (↑(∅ : Finset (Finset ℕ)) : Set (Finset ℕ)) =
          wipsComplex (opsToTree ops) 0 := by
        ext s
        change s ∈ Morse.PreAbstractSimplicialComplex.deleteTwoSimplices
          (wipsComplex (opsToTree ops) 0) (↑(∅ : Finset (Finset ℕ)) : Set (Finset ℕ)) ↔
          s ∈ wipsComplex (opsToTree ops) 0
        rw [Morse.PreAbstractSimplicialComplex.mem_deleteTwoSimplices_of_isTwoDim
          (isTwoDim_wipsComplex hval 0)]
        simp
      rw [hdel]; exact her
    obtain ⟨J, hJ0, hFVS⟩ :=
      (exists_fvs_card_le_iff_exists_erasible_card_le hval hbag 0 0).mpr h0
    have hJe : J = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hJ0)
    subst hJe
    simp only [Finset.coe_empty] at hFVS
    have hcyc : Relation.TransGen ((opsToTree ops).processedGraph.induce (∅ : Set ℕ)ᶜ).Adj
        ⟨0, by simp⟩ ⟨0, by simp⟩ :=
      Relation.TransGen.tail (b := ⟨1, by simp⟩) (.single (Digraph.induce_adj.mpr hadj01))
        (Digraph.induce_adj.mpr hadj10)
    exact hFVS ⟨0, by simp⟩ hcyc
  · rw [← exists_fvs_card_le_iff_exists_erasible_card_le hval hbag 0 1]
    refine ⟨{0}, by simp, fun v₀ hcyc => ?_⟩
    have hno : ∀ u v : ((({0} : Finset ℕ) : Set ℕ)ᶜ : Set ℕ),
        ¬ ((opsToTree ops).processedGraph.induce (({0} : Finset ℕ) : Set ℕ)ᶜ).Adj u v := by
      intro u v huv
      have hadj : (opsToTree ops).processedGraph.Adj u.1 v.1 := Digraph.induce_adj.mp huv
      have hadj' : (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) := by
        rw [ht_eq] at hadj; simpa using hadj
      rcases hadj' with ⟨hu0, _⟩ | ⟨_, hv0⟩
      · exact u.2 (by simp [hu0])
      · exact v.2 (by simp [hv0])
    cases hcyc with
    | single h => exact hno _ _ h
    | tail _ h => exact hno _ _ h

/-- Concrete non-trivial `BipartitePermutationIndependentSet` yes-instance witness (`n = 2`)
transferred through both `bpisToErasibility` and `erasibilityToOMM`. -/
theorem bpis_witness_yes :
    let G : BipartitePermutationGraph := (2, [((0, 0), (0, 0))])
    bpisToErasibility G ∈ Erasibility2DCoface4 ∧
    erasibilityToOMM (bpisToErasibility G) ∈ OptimalMorseMatching2DCoface4 := by
  dsimp only
  let G : BipartitePermutationGraph := (2, [((0, 0), (0, 0))])
  have hG : G ∈ BipartitePermutationIndependentSet := by
    refine ⟨Equiv.swap 0 1, Equiv.refl _, fun e he hu₁ hu₂ hv₁ hv₂ h1 => ?_⟩
    simp only [G, List.mem_singleton] at he
    subst he
    simp [Equiv.swap_apply_left] at h1
  have hEr := (bpisToErasibility_mem_coface4_iff G).mpr hG
  exact ⟨hEr, (erasibilityToOMM_mem_coface4_iff _).mpr hEr⟩

/-- Concrete non-trivial `BipartitePermutationIndependentSet` no-instance witness (`n = 2`)
transferred through both `bpisToErasibility` and `erasibilityToOMM`. -/
theorem bpis_witness_no :
    let G : BipartitePermutationGraph :=
      (2, [((0, 0), (0, 0)), ((0, 0), (0, 1)), ((0, 1), (0, 0)), ((0, 1), (0, 1))])
    bpisToErasibility G ∉ Erasibility2D ∧
    erasibilityToOMM (bpisToErasibility G) ∉ OptimalMorseMatching2D := by
  dsimp only
  let G : BipartitePermutationGraph :=
    (2, [((0, 0), (0, 0)), ((0, 0), (0, 1)), ((0, 1), (0, 0)), ((0, 1), (0, 1))])
  have hG : G ∉ BipartitePermutationIndependentSet := by
    rintro ⟨π₁, π₂, hsat⟩
    have h1lt : (π₁ 0).1 < 2 := (π₁ 0).2
    have h2lt : (π₂ 0).1 < 2 := (π₂ 0).2
    have h1 : (π₁ 0).1 = 0 ∨ (π₁ 0).1 = 1 := by omega
    have h2 : (π₂ 0).1 = 0 ∨ (π₂ 0).1 = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hsat ((0, 0), (0, 0)) (by simp [G]) (by decide) (by decide) (by decide) (by decide)
        (Fin.ext h1) (Fin.ext h2)
    · exact hsat ((0, 0), (0, 1)) (by simp [G]) (by decide) (by decide) (by decide) (by decide)
        (Fin.ext h1) (Fin.ext h2)
    · exact hsat ((0, 1), (0, 0)) (by simp [G]) (by decide) (by decide) (by decide) (by decide)
        (Fin.ext h1) (Fin.ext h2)
    · exact hsat ((0, 1), (0, 1)) (by simp [G]) (by decide) (by decide) (by decide) (by decide)
        (Fin.ext h1) (Fin.ext h2)
  have hEr : bpisToErasibility G ∉ Erasibility2D := fun h =>
    hG ((bpisToErasibility_mem_iff G).mp h)
  exact ⟨hEr, fun h => hEr ((erasibilityToOMM_mem_iff _).mp h)⟩

end NonVacuityWitnesses

end Papers.arxiv_2603_05406
