module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Arun Jambulapati,
   Thatchaphol Saranurak, "Expander Decomposition with Almost Optimal Overhead",
   arXiv:2602.15015, https://arxiv.org/abs/2602.15015. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15015.PolyTimeMWUDefs
public import Papers.arxiv_2602_15015.ScaleVoting
public import CslibFrontier.Computability.Complexity.Problems.Graph
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Expander Decomposition: Executable Integer Algorithm Definitions

This module defines the fully computable, exact-integer partition-refinement realization of
Algorithm 1 from Nikhil Bansal, Arun Jambulapati, and Thatchaphol Saranurak, *Expander
Decomposition with Almost Optimal Overhead* (`arXiv:2602.15015`), together with its exact integer
scale parameters `(γ̂, L̂)` and unconditional partition-conservation invariants.

Every subroutine operates on finite integer lists (`List ℕ`, `List (ℕ × ℕ)`) with zero floating
point or real-number arithmetic so that `PolyTimeEDComplexity.lean` proves unconditional
`Turing.MultiTapeTM.ComputableInPolyTime` directly on the same executable functions whose
mathematical correctness is proved in `PolyTimeED.lean`.

## Main definitions

- `Papers.arxiv_2602_15015.edK1`, `edK2`, `edS`, `edGammaNat`, `edLNat`: exact integer scale
  parameters satisfying `γ̂ = 2^s`, `L̂ = s + 1`, `γ̂^L̂ > log₂ W`, and `γ̂ ≤ 4 k₁`.
- `Papers.arxiv_2602_15015.edHeavySweepCut`: exact integer sweep-cut subroutine (Lemma 4.1 / 3.6).
- `Papers.arxiv_2602_15015.edRadiusScale`, `edMassScale`, `edWinningScale`: exact integer scale
  voting (Propositions 3.3–3.4 and Steps 4–5 of Algorithm 1).
- `Papers.arxiv_2602_15015.edPackingNet`, `edCarveOneBall`, `edCarveAll`: greedy packing net and
  exact-integer GVY ball carving (Lemma 3.2 and Steps 6–7 of Algorithm 1).
- `Papers.arxiv_2602_15015.edSplitCluster`, `edStep`, `edRunParts`: outer partition-refinement
  loop (iterated `2 * n` times).
- `Papers.arxiv_2602_15015.polyTimeED`: polynomial-time algorithm for Theorem 3.1.
- `Papers.arxiv_2602_15015.polyTimeFlowExpanderDecomp`: polynomial-time algorithm for
  Theorem 1.1.
-/

public section

namespace Papers.arxiv_2602_15015

open Turing.MultiTapeTM
open Cslib.Complexity

/-! ### Encodings -/

/-- Encoding for Theorem 3.1 input `((G, A_list), (p, q))`. -/
abbrev encEDIn : ((Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ)) ↪ List Bool :=
  encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)

/-- Encoding for Theorem 1.1 input `(G, (p, q))`. -/
abbrev encEDFlowIn : (Cslib.Complexity.Graph × (ℕ × ℕ)) ↪ List Bool :=
  encPair encGraph (encPair encNat encNat)

/-- Encoding for cut-edge output `List (ℕ × ℕ)` in original vertex labels. -/
abbrev encEDOut : List (ℕ × ℕ) ↪ List Bool :=
  encList (encPair encNat encNat)

/-- Encoding for outer partition-refinement state `(active, done)` over unary vertex indices. -/
abbrev encEDState : (List (List ℕ) × List (List ℕ)) ↪ List Bool :=
  encPair (encList (encList encUnary)) (encList (encList encUnary))

/-! ### Executable Integer Algorithm Definitions -/

section EDAlgo

/-- Canonical undirected edge list on `{0, ..., n - 1}` extracted from a `Cslib.Complexity.Graph`.
-/
@[expose] def edGraphEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  (mwuPairs vs.length).filter fun uv =>
    G.adjBool (vs.getD uv.1 0) (vs.getD uv.2 0)

/-- Induced edge list on local vertex indices `{0, ..., W.length - 1}` for a vertex cluster `W`. -/
@[expose] def edSubgraphEdges (edges_all : List (ℕ × ℕ)) (W : List ℕ) : List (ℕ × ℕ) :=
  (mwuPairs W.length).filter fun uv =>
    let a := W.getD uv.1 0
    let b := W.getD uv.2 0
    edges_all.any fun e =>
      (decide (e.1 = a) && decide (e.2 = b)) || (decide (e.1 = b) && decide (e.2 = a))

/-- Local vertex weights `A_W` of length `W.length` restricted from `A_idx`. -/
@[expose] def edSubgraphWeights (A_idx : List ℕ) (W : List ℕ) : List ℕ :=
  W.map fun v => A_idx.getD v 0

/-- Boolean membership test in a `List ℕ`. -/
@[expose] def edListMem (S : List ℕ) (v : ℕ) : Bool :=
  S.any fun x => decide (x = v)

/-- Total `A_W`-mass of a list of local vertex indices `S`. -/
@[expose] def edSubsetMass (A_W : List ℕ) (S : List ℕ) : ℕ :=
  (S.map fun v => A_W.getD v 0).sum

/-- Cut size `|δ(S)|` counted over `edges_W`. -/
@[expose] def edCutSize (edges_W : List (ℕ × ℕ)) (S : List ℕ) : ℕ :=
  (edges_W.filter fun e =>
    (edListMem S e.1 && !edListMem S e.2) || (!edListMem S e.1 && edListMem S e.2)).length

/-- Remaining-graph cut size `|δ_{G[U]}(S)|` counted over `edges_W`. -/
@[expose] def edRemCutSize (edges_W : List (ℕ × ℕ)) (U S : List ℕ) : ℕ :=
  (edges_W.filter fun e =>
    edListMem U e.1 && edListMem U e.2 &&
      ((edListMem S e.1 && !edListMem S e.2) || (!edListMem S e.1 && edListMem S e.2))).length

/-- Unnormalized integer touch weight `∑_{e ∈ touchedEdges(U, S)} L[e]`. -/
@[expose] def edTouchWeightInt (edges_W : List (ℕ × ℕ)) (L : List ℕ) (U S : List ℕ) : ℕ :=
  (((List.range edges_W.length).filter fun ei =>
      let e := edges_W.getD ei (0, 0)
      edListMem U e.1 && edListMem U e.2 && (edListMem S e.1 || edListMem S e.2)).map
    fun ei => L.getD ei 0).sum

/-- Exact integer ball membership test `den * dist(x, u) ≤ num`. -/
@[expose] def edInBall (Dmat : List (List (Option ℕ))) (num den x u : ℕ) : Bool :=
  (((Dmat.getD x []).getD u none).map fun d => decide (den * d ≤ num)).getD false

/-- Vertices in `{0, ..., k - 1}` inside the exact integer ball `{u | den * dist(x, u) ≤ num}`. -/
@[expose] def edBall (k : ℕ) (Dmat : List (List (Option ℕ))) (num den x : ℕ) : List ℕ :=
  (List.range k).filter fun u => edInBall Dmat num den x u

/-- First heavy positive-weight vertex `x < k` satisfying `A(B(x, Δ₀)) ≥ |A| / 2`, if any. -/
@[expose] def edHeavyVertex (k : ℕ) (Dmat : List (List (Option ℕ))) (A_W : List ℕ)
    (p' q S_L : ℕ) : Option ℕ :=
  let W_tot := A_W.sum
  (((List.range k).filter fun x =>
      decide (0 < A_W.getD x 0) &&
        decide (W_tot ≤ 2 * edSubsetMass A_W (edBall k Dmat (q * S_L) (4 * p' * W_tot) x))).map
    Option.some).headD none

/-- Minimum of two optional natural numbers (`none` represents `+∞`). -/
@[expose] def optMinNat (a b : Option ℕ) : Option ℕ :=
  if a.isSome then
    if b.isSome then
      some (if decide (a.getD 0 ≤ b.getD 0) then a.getD 0 else b.getD 0)
    else a
  else b

/-- Unnormalized integer distance from vertex set `K` to `v` using `Dmat`. -/
@[expose] def edDistToSetOpt (Dmat : List (List (Option ℕ))) (K : List ℕ) (v : ℕ) : Option ℕ :=
  K.foldl (fun acc w => optMinNat acc ((Dmat.getD w []).getD v none)) none

/-- Exact integer sweep-cut subroutine around a heavy ball `K = B(x₀, Δ₀)`: returns a subset `S`
of `{0, ..., k - 1}` with `0 < A(S) < |A|` and `|δ(S)| ≤ 12 φ' min(A(S), |A| - A(S))`. -/
@[expose] def edHeavySweepCut (k : ℕ) (edges_W : List (ℕ × ℕ)) (Dmat : List (List (Option ℕ)))
    (A_W : List ℕ) (p' q S_L x₀ : ℕ) : List ℕ :=
  let W_tot := A_W.sum
  let K := edBall k Dmat (q * S_L) (4 * p' * W_tot) x₀
  let dK : List (Option ℕ) := (List.range k).map fun v => edDistToSetOpt Dmat K v
  let U_list : List ℕ := (List.range k).filter fun v => (dK.getD v none).isSome
  let cands : List (List ℕ) :=
    U_list :: (List.range k).map fun y =>
      (List.range k).filter fun v => decide ((dK.getD v none).getD 0 ≤ (dK.getD y none).getD 0)
  let good := cands.filter fun S =>
    let mS := edSubsetMass A_W S
    let mC := W_tot - mS
    let mn := if decide (mS ≤ mC) then mS else mC
    decide (0 < mS) && decide (mS < W_tot) &&
      decide (q * edCutSize edges_W S ≤ 12 * p' * mn)
  good.headD []

/-- Integer upper bound `k₁ = ⌊log₂ W⌋ + 2 > log₂ W`. -/
@[expose] def edK1 (W : ℕ) : ℕ :=
  Nat.log 2 W + 2

/-- Integer upper bound `k₂ = ⌊log₂ k₁⌋ + 2 > log₂ k₁`. -/
@[expose] def edK2 (W : ℕ) : ℕ :=
  Nat.log 2 (edK1 W) + 2

/-- Exact integer square-root scale `s = ⌊√k₂⌋ + 1`, computed in unary via `List.filter`. -/
@[expose] def edS (W : ℕ) : ℕ :=
  let k₂ := edK2 W
  ((List.range (k₂ + 1)).filter fun r => decide (r * r ≤ k₂)).length

/-- Exact integer scale-voting ratio `γ̂ = min(4 k₁, 2^s) = 2^s` (polynomial in unary!). -/
@[expose] def edGammaNat (W : ℕ) : ℕ :=
  min (4 * edK1 W) (2 ^ edS W)

/-- Exact integer scale count `L̂ = s + 1`. -/
@[expose] def edLNat (W : ℕ) : ℕ :=
  edS W + 1

/-- Clamped integer power `min cap (base ^ exp)` computed in unary without exponential blowup. -/
@[expose] def clampPow (cap base exp : ℕ) : ℕ :=
  (fun st => min cap (st * base))^[exp] 1

/-- `A_W`-mass of the radius-`Δ_i` ball around `x` (`Δ_i = q / (4 p' W 8^i)`). -/
@[expose] def edBallMassAt (k : ℕ) (Dmat : List (List (Option ℕ))) (A_W : List ℕ)
    (p' q S_L x i : ℕ) : ℕ :=
  edSubsetMass A_W (edBall k Dmat (q * S_L) (4 * p' * A_W.sum * (8 ^ i)) x)

/-- Exact integer radius scale `i_x ∈ {1, ..., L̂}` (Step 4 of Algorithm 1). -/
@[expose] def edRadiusScale (k : ℕ) (Dmat : List (List (Option ℕ))) (A_W : List ℕ)
    (p' q S_L x : ℕ) : ℕ :=
  let W := A_W.sum
  let γ := edGammaNat W
  let L := edLNat W
  let Wpow := W ^ γ
  (((List.range L).map fun t => t + 1).filter fun i =>
      let m_prev := edBallMassAt k Dmat A_W p' q S_L x (i - 1)
      let m_cur := edBallMassAt k Dmat A_W p' q S_L x i
      decide (W * (m_prev ^ γ) ≤ m_cur * Wpow)).headD 0

/-- Exact integer mass scale `j_x ∈ {1, ..., L̂}` (Step 4 of Algorithm 1). -/
@[expose] def edMassScale (k : ℕ) (Dmat : List (List (Option ℕ))) (A_W : List ℕ)
    (p' q S_L x : ℕ) : ℕ :=
  let W := A_W.sum
  let k₁ := edK1 W
  let γ := edGammaNat W
  let L := edLNat W
  let i := edRadiusScale k Dmat A_W p' q S_L x
  let m_i := edBallMassAt k Dmat A_W p' q S_L x i
  (((List.range L).map fun t => t + 1).filter fun j =>
      let cp := clampPow k₁ γ j
      decide (k₁ ≤ cp) || decide (W < m_i * (2 ^ cp))).headD 0

/-- Vertices in `supp(A_W)` belonging to scale class `(i, j)`. -/
@[expose] def edScaleClass (k : ℕ) (Dmat : List (List (Option ℕ))) (A_W : List ℕ)
    (p' q S_L i j : ℕ) : List ℕ :=
  (List.range k).filter fun x =>
    decide (0 < A_W.getD x 0) &&
      decide (edRadiusScale k Dmat A_W p' q S_L x = i) &&
      decide (edMassScale k Dmat A_W p' q S_L x = j)

/-- Winning scale pair `(i*, j*) ∈ {1, ..., L̂}²` maximizing `A_W(V_{i, j})` (Step 5). -/
@[expose] def edWinningScale (k : ℕ) (Dmat : List (List (Option ℕ))) (A_W : List ℕ)
    (p' q S_L : ℕ) : ℕ × ℕ :=
  let L := edLNat A_W.sum
  let pairs := ((List.range L).map fun t => t + 1).flatMap fun i =>
    ((List.range L).map fun t => t + 1).map fun j => (i, j)
  pairs.foldl (fun best ij =>
    if decide (edSubsetMass A_W (edScaleClass k Dmat A_W p' q S_L best.1 best.2) <
        edSubsetMass A_W (edScaleClass k Dmat A_W p' q S_L ij.1 ij.2))
    then ij else best) (1, 1)

/-- Greedy maximal packing net of `Vstar` with pairwise distance strictly greater than `num / den`.
-/
@[expose] def edPackingNet (Dmat : List (List (Option ℕ))) (num den : ℕ)
    (Vstar : List ℕ) : List ℕ :=
  Vstar.foldl (fun acc x =>
    if acc.any fun y => edInBall Dmat num den y x then acc else acc ++ [x]) []

/-- Single deterministic GVY ball carving around terminal `v` from remaining vertices `U`,
minimizing `remCutSize(S) / (S_L + nNet * touchWeightInt(S))` over candidate radii in `[R, 2R)`
where `R = R_num / R_den`. -/
@[expose] def edCarveOneBall (edges_W : List (ℕ × ℕ)) (L : List ℕ)
    (Dmat : List (List (Option ℕ))) (R_num R_den S_L nNet : ℕ) (U : List ℕ) (v : ℕ) : List ℕ :=
  let S0 := U.filter fun u => edInBall Dmat (R_num * S_L) R_den v u
  let cands := (U.filter fun w =>
      (((Dmat.getD v []).getD w none).map fun dw =>
        decide (R_num * S_L < R_den * dw) && decide (R_den * dw < 2 * R_num * S_L)).getD false).map
    fun w =>
      let dw := ((Dmat.getD v []).getD w none).getD 0
      U.filter fun u =>
        (((Dmat.getD v []).getD u none).map fun d => decide (d ≤ dw)).getD false
  cands.foldl (fun best S =>
    let cS := edRemCutSize edges_W U S
    let dS := S_L + nNet * edTouchWeightInt edges_W L U S
    let cB := edRemCutSize edges_W U best
    let dB := S_L + nNet * edTouchWeightInt edges_W L U best
    if decide (cS * dB < cB * dS) then S else best) S0

/-- Sequential deterministic GVY ball carving over all terminals in `Nnet`: returns
`(carved clusters, remaining vertices)`. -/
@[expose] def edCarveAll (k : ℕ) (edges_W : List (ℕ × ℕ)) (L : List ℕ)
    (Dmat : List (List (Option ℕ))) (R_num R_den S_L : ℕ) (Nnet : List ℕ) :
    List (List ℕ) × List ℕ :=
  Nnet.foldl (fun st v =>
    let C := edCarveOneBall edges_W L Dmat R_num R_den S_L Nnet.length st.2 v
    let U' := st.2.filter fun u => !edListMem C u
    (st.1 ++ [C], U')) ([], List.range k)

/-- Single cluster processing step: returns `none` if `W` is certified `φ`-flow-expanding (or has
total weight `≤ 1`), or `some pieces` splitting `W` into nonempty disjoint sublists. -/
@[expose] def edSplitCluster (edges_all : List (ℕ × ℕ)) (A_idx : List ℕ) (p q : ℕ)
    (W : List ℕ) : Option (List (List ℕ)) :=
  let k := W.length
  let edges_W := edSubgraphEdges edges_all W
  let A_W := edSubgraphWeights A_idx W
  if decide (A_W.sum ≤ 1) then none
  else
    let u0 := ((List.range k).filter fun u => decide (0 < A_W.getD u 0)).headD 0
    let comp := reachComponent k edges_W u0
    let disconn := (List.range k).any fun v =>
      decide (0 < A_W.getD v 0) && !edListMem comp v
    if disconn then
      let W1 := ((List.range k).filter fun i => edListMem comp i).map fun i => W.getD i 0
      let W2 := ((List.range k).filter fun i => !edListMem comp i).map fun i => W.getD i 0
      some ([W1, W2].filter fun P => !P.isEmpty)
    else
      let p' := 2 * p
      match mwuConcurrentFlow k edges_W A_W p' q with
      | none => none
      | some L =>
        let Dmat := allPairsDist k edges_W L
        let S_L := L.sum
        match edHeavyVertex k Dmat A_W p' q S_L with
        | some x0 =>
          let Sbest := edHeavySweepCut k edges_W Dmat A_W p' q S_L x0
          let W1 := ((List.range k).filter fun i => edListMem Sbest i).map fun i => W.getD i 0
          let W2 := ((List.range k).filter fun i => !edListMem Sbest i).map fun i => W.getD i 0
          some ([W1, W2].filter fun P => !P.isEmpty)
        | none =>
          let W_tot := A_W.sum
          let ij := edWinningScale k Dmat A_W p' q S_L
          let Vstar := edScaleClass k Dmat A_W p' q S_L ij.1 ij.2
          let R_den := 2 * p' * W_tot * (8 ^ ij.1)
          let Nnet := edPackingNet Dmat (q * S_L) R_den Vstar
          let carved := edCarveAll k edges_W L Dmat q R_den S_L Nnet
          let pieces := ((carved.1 ++ [carved.2]).map fun P => P.map fun i => W.getD i 0).filter
            fun P => !P.isEmpty
          some pieces

/-- One outer partition-refinement iteration on `(active, done)`. -/
@[expose] def edStep (edges_all : List (ℕ × ℕ)) (A_idx : List ℕ) (p q : ℕ)
    (st : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  match st.1 with
  | [] => st
  | W :: rest =>
    match edSplitCluster edges_all A_idx p q W with
    | none => (rest, W :: st.2)
    | some pieces => (pieces ++ rest, st.2)

/-- Run the partition-refinement loop for `2 * n` iterations and return the finished partition. -/
@[expose] def edRunParts (n : ℕ) (edges_all : List (ℕ × ℕ)) (A_idx : List ℕ) (p q : ℕ) :
    List (List ℕ) :=
  let initActive : List (List ℕ) := if decide (n = 0) then [] else [List.range n]
  ((edStep edges_all A_idx p q)^[2 * n] (initActive, [])).2

/-- Index-level crossing edges in `edges_all` whose endpoints lie in different parts of `parts`. -/
@[expose] def edCutIndices (edges_all : List (ℕ × ℕ)) (parts : List (List ℕ)) : List (ℕ × ℕ) :=
  edges_all.filter fun e =>
    !parts.any fun P => edListMem P e.1 && edListMem P e.2

/-- **Polynomial-time Algorithm 1 (Theorem 3.1)**: given a graph `G`,
integral vertex weights `A_list` (indexed by `G.distinctVertices`), and rational expansion
parameter `φ = p / q`, outputs the list of cut edges `(u, v)` in original vertex labels. -/
@[expose] def polyTimeED (G : Cslib.Complexity.Graph) (A_list : List ℕ) (p q : ℕ) :
    List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n := vs.length
  let edges_all := edGraphEdges G
  let A_idx := (List.range n).map fun i => A_list.getD i 0
  let parts := edRunParts n edges_all A_idx p q
  let cutIdx := edCutIndices edges_all parts
  cutIdx.map fun e => (vs.getD e.1 0, vs.getD e.2 0)

/-- Vertex degrees on `{0, ..., n - 1}` computed from `edges_all`. -/
@[expose] def edDegWeights (n : ℕ) (edges_all : List (ℕ × ℕ)) : List ℕ :=
  (List.range n).map fun i =>
    (edges_all.filter fun e => decide (e.1 = i) || decide (e.2 = i)).length

/-- **Polynomial-time Flow-Expander Decomposition (Theorem 1.1)**:
sets `A = deg_G` and runs `polyTimeED G A p q`. -/
@[expose] def polyTimeFlowExpanderDecomp (G : Cslib.Complexity.Graph) (p q : ℕ) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let edges_all := edGraphEdges G
  let A_deg := edDegWeights vs.length edges_all
  polyTimeED G A_deg p q

theorem mem_edGraphEdges_iff (G : Cslib.Complexity.Graph) (uv : ℕ × ℕ) :
    uv ∈ edGraphEdges G ↔
      uv.1 < uv.2 ∧ uv.2 < G.distinctVertices.length ∧
        G.adjBool (G.distinctVertices.getD uv.1 0) (G.distinctVertices.getD uv.2 0) = true := by
  unfold edGraphEdges
  simp only [List.mem_filter, mem_mwuPairs_iff]
  tauto

theorem mem_edSubgraphEdges_iff (edges_all : List (ℕ × ℕ)) (W : List ℕ) (uv : ℕ × ℕ) :
    uv ∈ edSubgraphEdges edges_all W ↔
      uv.1 < uv.2 ∧ uv.2 < W.length ∧
        ∃ e ∈ edges_all,
          (e.1 = W.getD uv.1 0 ∧ e.2 = W.getD uv.2 0) ∨
          (e.1 = W.getD uv.2 0 ∧ e.2 = W.getD uv.1 0) := by
  unfold edSubgraphEdges
  simp only [List.mem_filter, mem_mwuPairs_iff, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  exact and_assoc

theorem edSubgraphWeights_length (A_idx W : List ℕ) :
    (edSubgraphWeights A_idx W).length = W.length := by
  unfold edSubgraphWeights
  exact List.length_map _

theorem edSubgraphWeights_getD (A_idx W : List ℕ) {i : ℕ} (hi : i < W.length) :
    (edSubgraphWeights A_idx W).getD i 0 = A_idx.getD (W.getD i 0) 0 := by
  unfold edSubgraphWeights
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem W 0 hi]

theorem edCutSize_eq_length (edges_W : List (ℕ × ℕ)) (S : List ℕ) :
    edCutSize edges_W S =
      (edges_W.filter fun e =>
        (edListMem S e.1 && !edListMem S e.2) || (!edListMem S e.1 && edListMem S e.2)).length :=
  rfl

theorem edRemCutSize_eq_length (edges_W : List (ℕ × ℕ)) (U S : List ℕ) :
    edRemCutSize edges_W U S =
      (edges_W.filter fun e =>
        edListMem U e.1 && edListMem U e.2 &&
          ((edListMem S e.1 && !edListMem S e.2) ||
            (!edListMem S e.1 && edListMem S e.2))).length := rfl

theorem edInBall_eq_getD (Dmat : List (List (Option ℕ))) (num den x u : ℕ) :
    edInBall Dmat num den x u =
      (((Dmat.getD x []).getD u none).map fun d => decide (den * d ≤ num)).getD false := rfl

theorem edInBall_den_one (Dmat : List (List (Option ℕ))) (num x u : ℕ) :
    edInBall Dmat num 1 x u =
      (((Dmat.getD x []).getD u none).map fun d => decide (d ≤ num)).getD false := by
  unfold edInBall
  simp only [one_mul]

theorem mem_edBall_iff (k : ℕ) (Dmat : List (List (Option ℕ))) (num den x u : ℕ) :
    u ∈ edBall k Dmat num den x ↔ u < k ∧ edInBall Dmat num den x u = true := by
  unfold edBall
  simp only [List.mem_filter, List.mem_range]

theorem edBallMassAt_eq_subsetMass (k : ℕ) (Dmat : List (List (Option ℕ))) (A_W : List ℕ)
    (p' q S_L x i : ℕ) :
    edBallMassAt k Dmat A_W p' q S_L x i =
      edSubsetMass A_W (edBall k Dmat (q * S_L) (4 * p' * A_W.sum * (8 ^ i)) x) := rfl

theorem edBallMassAt_zero (k : ℕ) (Dmat : List (List (Option ℕ))) (A_W : List ℕ)
    (p' q S_L x : ℕ) :
    edBallMassAt k Dmat A_W p' q S_L x 0 =
      edSubsetMass A_W (edBall k Dmat (q * S_L) (4 * p' * A_W.sum) x) := by
  unfold edBallMassAt
  simp only [pow_zero, mul_one]

theorem edHeavyVertex_some_mem {k : ℕ} {Dmat : List (List (Option ℕ))} {A_W : List ℕ}
    {p' q S_L x0 : ℕ} (hsome : edHeavyVertex k Dmat A_W p' q S_L = some x0) :
    x0 < k ∧ 0 < A_W.getD x0 0 ∧
      A_W.sum ≤ 2 * edBallMassAt k Dmat A_W p' q S_L x0 0 := by
  unfold edHeavyVertex at hsome
  dsimp only at hsome
  set filt := (List.range k).filter fun x =>
    decide (0 < A_W.getD x 0) &&
      decide (A_W.sum ≤ 2 * edSubsetMass A_W (edBall k Dmat (q * S_L) (4 * p' * A_W.sum) x))
  cases hf : filt with
  | nil => rw [hf] at hsome; simp at hsome
  | cons y ys =>
    rw [hf] at hsome
    simp only [List.map_cons, List.headD_cons, Option.some.injEq] at hsome
    subst hsome
    have hmem : y ∈ filt := by rw [hf]; exact List.mem_cons_self ..
    have hmem' := List.mem_filter.mp hmem
    simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hmem'
    rw [edBallMassAt_zero]
    exact ⟨hmem'.1, hmem'.2.1, hmem'.2.2⟩

theorem edHeavyVertex_none_lt {k : ℕ} {Dmat : List (List (Option ℕ))} {A_W : List ℕ}
    {p' q S_L : ℕ} (hnone : edHeavyVertex k Dmat A_W p' q S_L = none)
    {x : ℕ} (hxk : x < k) (hxpos : 0 < A_W.getD x 0) :
    2 * edBallMassAt k Dmat A_W p' q S_L x 0 < A_W.sum := by
  unfold edHeavyVertex at hnone
  dsimp only at hnone
  set filt := (List.range k).filter fun y =>
    decide (0 < A_W.getD y 0) &&
      decide (A_W.sum ≤ 2 * edSubsetMass A_W (edBall k Dmat (q * S_L) (4 * p' * A_W.sum) y))
  have hnil : filt = [] := by
    cases hf : filt with
    | nil => rfl
    | cons y ys => rw [hf] at hnone; simp at hnone
  have hfail : ¬(A_W.sum ≤ 2 * edSubsetMass A_W
      (edBall k Dmat (q * S_L) (4 * p' * A_W.sum) x)) := by
    intro hle
    have hmem : x ∈ filt := List.mem_filter.mpr
      ⟨List.mem_range.mpr hxk, by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hxpos, hle⟩⟩
    rw [hnil] at hmem; simp at hmem
  rw [edBallMassAt_zero]
  omega

theorem optMinNat_none_left (b : Option ℕ) : optMinNat none b = b := rfl

theorem optMinNat_none_right (a : Option ℕ) : optMinNat a none = a := by
  cases a <;> rfl

theorem optMinNat_some_some (x y : ℕ) :
    optMinNat (some x) (some y) = some (min x y) := by
  unfold optMinNat
  simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
  by_cases h : x ≤ y
  · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (le_of_not_ge h)]

theorem edDistToSetOpt_eq_foldl (Dmat : List (List (Option ℕ))) (K : List ℕ) (v : ℕ) :
    edDistToSetOpt Dmat K v =
      K.foldl (fun acc w => optMinNat acc ((Dmat.getD w []).getD v none)) none := rfl

theorem edHeavySweepCut_eq_headD (k : ℕ) (edges_W : List (ℕ × ℕ)) (Dmat : List (List (Option ℕ)))
    (A_W : List ℕ) (p' q S_L x₀ : ℕ) :
    edHeavySweepCut k edges_W Dmat A_W p' q S_L x₀ =
      let W_tot := A_W.sum
      let K := edBall k Dmat (q * S_L) (4 * p' * W_tot) x₀
      let dK : List (Option ℕ) := (List.range k).map fun v => edDistToSetOpt Dmat K v
      let U_list : List ℕ := (List.range k).filter fun v => (dK.getD v none).isSome
      let cands : List (List ℕ) :=
        U_list :: (List.range k).map fun y =>
          (List.range k).filter fun v =>
            decide ((dK.getD v none).getD 0 ≤ (dK.getD y none).getD 0)
      let good := cands.filter fun S =>
        let mS := edSubsetMass A_W S
        let mC := W_tot - mS
        let mn := if decide (mS ≤ mC) then mS else mC
        decide (0 < mS) && decide (mS < W_tot) &&
          decide (q * edCutSize edges_W S ≤ 12 * p' * mn)
      good.headD [] := rfl

theorem edK1_eq_log_add_two (W : ℕ) : edK1 W = Nat.log 2 W + 2 := rfl

theorem edK2_eq_log_add_two (W : ℕ) : edK2 W = Nat.log 2 (edK1 W) + 2 := rfl

theorem edLNat_eq_edS_add_one (W : ℕ) : edLNat W = edS W + 1 := rfl

theorem edRadiusScale_eq_headD (k : ℕ) (Dmat : List (List (Option ℕ))) (A_W : List ℕ)
    (p' q S_L x : ℕ) :
    edRadiusScale k Dmat A_W p' q S_L x =
      let W := A_W.sum
      let γ := edGammaNat W
      let L := edLNat W
      let Wpow := W ^ γ
      (((List.range L).map fun t => t + 1).filter fun i =>
          let m_prev := edBallMassAt k Dmat A_W p' q S_L x (i - 1)
          let m_cur := edBallMassAt k Dmat A_W p' q S_L x i
          decide (W * (m_prev ^ γ) ≤ m_cur * Wpow)).headD 0 := rfl

theorem edMassScale_eq_headD (k : ℕ) (Dmat : List (List (Option ℕ))) (A_W : List ℕ)
    (p' q S_L x : ℕ) :
    edMassScale k Dmat A_W p' q S_L x =
      let W := A_W.sum
      let k₁ := edK1 W
      let γ := edGammaNat W
      let L := edLNat W
      let i := edRadiusScale k Dmat A_W p' q S_L x
      let m_i := edBallMassAt k Dmat A_W p' q S_L x i
      (((List.range L).map fun t => t + 1).filter fun j =>
          let cp := clampPow k₁ γ j
          decide (k₁ ≤ cp) || decide (W < m_i * (2 ^ cp))).headD 0 := rfl

theorem mem_edScaleClass_iff (k : ℕ) (Dmat : List (List (Option ℕ))) (A_W : List ℕ)
    (p' q S_L i j x : ℕ) :
    x ∈ edScaleClass k Dmat A_W p' q S_L i j ↔
      x < k ∧ 0 < A_W.getD x 0 ∧
        edRadiusScale k Dmat A_W p' q S_L x = i ∧
        edMassScale k Dmat A_W p' q S_L x = j := by
  unfold edScaleClass
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  tauto

theorem edSplitCluster_eq_ite (edges_all : List (ℕ × ℕ)) (A_idx : List ℕ) (p q : ℕ)
    (W : List ℕ) :
    edSplitCluster edges_all A_idx p q W =
      let k := W.length
      let edges_W := edSubgraphEdges edges_all W
      let A_W := edSubgraphWeights A_idx W
      if decide (A_W.sum ≤ 1) then none
      else
        let u0 := ((List.range k).filter fun u => decide (0 < A_W.getD u 0)).headD 0
        let comp := reachComponent k edges_W u0
        let disconn := (List.range k).any fun v =>
          decide (0 < A_W.getD v 0) && !edListMem comp v
        if disconn then
          let W1 := ((List.range k).filter fun i => edListMem comp i).map fun i => W.getD i 0
          let W2 := ((List.range k).filter fun i => !edListMem comp i).map fun i => W.getD i 0
          some ([W1, W2].filter fun P => !P.isEmpty)
        else
          let p' := 2 * p
          match mwuConcurrentFlow k edges_W A_W p' q with
          | none => none
          | some L =>
            let Dmat := allPairsDist k edges_W L
            let S_L := L.sum
            match edHeavyVertex k Dmat A_W p' q S_L with
            | some x0 =>
              let Sbest := edHeavySweepCut k edges_W Dmat A_W p' q S_L x0
              let W1 := ((List.range k).filter fun i => edListMem Sbest i).map fun i => W.getD i 0
              let W2 := ((List.range k).filter fun i => !edListMem Sbest i).map fun i => W.getD i 0
              some ([W1, W2].filter fun P => !P.isEmpty)
            | none =>
              let W_tot := A_W.sum
              let ij := edWinningScale k Dmat A_W p' q S_L
              let Vstar := edScaleClass k Dmat A_W p' q S_L ij.1 ij.2
              let R_den := 2 * p' * W_tot * (8 ^ ij.1)
              let Nnet := edPackingNet Dmat (q * S_L) R_den Vstar
              let carved := edCarveAll k edges_W L Dmat q R_den S_L Nnet
              let pieces := ((carved.1 ++ [carved.2]).map fun P => P.map fun i => W.getD i 0).filter
                fun P => !P.isEmpty
              some pieces := rfl

theorem edStep_nil (edges_all : List (ℕ × ℕ)) (A_idx : List ℕ) (p q : ℕ)
    (done : List (List ℕ)) :
    edStep edges_all A_idx p q ([], done) = ([], done) := rfl

theorem edStep_cons (edges_all : List (ℕ × ℕ)) (A_idx : List ℕ) (p q : ℕ)
    (W : List ℕ) (rest done : List (List ℕ)) :
    edStep edges_all A_idx p q (W :: rest, done) =
      match edSplitCluster edges_all A_idx p q W with
      | none => (rest, W :: done)
      | some pieces => (pieces ++ rest, done) := rfl

theorem mem_edCutIndices_iff (edges_all : List (ℕ × ℕ)) (parts : List (List ℕ)) (e : ℕ × ℕ) :
    e ∈ edCutIndices edges_all parts ↔
      e ∈ edges_all ∧
        ∀ P ∈ parts, ¬(edListMem P e.1 = true ∧ edListMem P e.2 = true) := by
  unfold edCutIndices
  simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true]

theorem edDegWeights_getD (n : ℕ) (edges_all : List (ℕ × ℕ)) {i : ℕ} (hi : i < n) :
    (edDegWeights n edges_all).getD i 0 =
      (edges_all.filter fun e => decide (e.1 = i) || decide (e.2 = i)).length := by
  unfold edDegWeights
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

end EDAlgo

/-! ### Exact Integer Scale Parameter Analysis -/

section IntegerScaleParams

theorem edK1_ge_two (W : ℕ) : 2 ≤ edK1 W := by
  unfold edK1; omega

theorem edK2_ge_three (W : ℕ) : 3 ≤ edK2 W := by
  have h1 : 2 ≤ edK1 W := edK1_ge_two W
  have hlog : 1 ≤ Nat.log 2 (edK1 W) := Nat.le_log_of_pow_le (by decide) (by omega)
  unfold edK2; omega

theorem edS_eq_sqrt_add_one (W : ℕ) : edS W = Nat.sqrt (edK2 W) + 1 := by
  unfold edS
  set k₂ := edK2 W
  have hfilter : (List.range (k₂ + 1)).filter (fun r => decide (r * r ≤ k₂)) =
      List.range (Nat.sqrt k₂ + 1) := by
    have hsqrt_le : Nat.sqrt k₂ ≤ k₂ := Nat.sqrt_le_self k₂
    have hsplit : List.range (k₂ + 1) =
        List.range (Nat.sqrt k₂ + 1) ++
          (List.range (k₂ - Nat.sqrt k₂)).map ((Nat.sqrt k₂ + 1) + ·) := by
      rw [← List.range_add]
      congr 1; omega
    rw [hsplit, List.filter_append]
    have hleft : (List.range (Nat.sqrt k₂ + 1)).filter (fun r => decide (r * r ≤ k₂)) =
        List.range (Nat.sqrt k₂ + 1) := by
      apply List.filter_eq_self.mpr
      intro r hr
      rw [List.mem_range] at hr
      simp only [decide_eq_true_eq]
      exact (Nat.mul_le_mul (by omega) (by omega)).trans (Nat.sqrt_le k₂)
    have hright : ((List.range (k₂ - Nat.sqrt k₂)).map ((Nat.sqrt k₂ + 1) + ·)).filter
        (fun r => decide (r * r ≤ k₂)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      rcases List.mem_map.mp hr with ⟨t, _, rfl⟩
      simp only [decide_eq_true_eq, not_le]
      have hlt : k₂ < (Nat.sqrt k₂ + 1) * (Nat.sqrt k₂ + 1) := Nat.lt_succ_sqrt k₂
      have hle : (Nat.sqrt k₂ + 1) * (Nat.sqrt k₂ + 1) ≤
          ((Nat.sqrt k₂ + 1) + t) * ((Nat.sqrt k₂ + 1) + t) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [hleft, hright, List.append_nil]
  dsimp only
  rw [hfilter, List.length_range]

theorem edS_ge_two (W : ℕ) : 2 ≤ edS W := by
  rw [edS_eq_sqrt_add_one]
  have h3 := edK2_ge_three W
  have h1 : 1 ≤ Nat.sqrt (edK2 W) := Nat.le_sqrt.mpr (by omega)
  omega

theorem edS_le_edK2 (W : ℕ) : edS W ≤ edK2 W := by
  rw [edS_eq_sqrt_add_one]
  have h3 := edK2_ge_three W
  have hlt : Nat.sqrt (edK2 W) < edK2 W := by
    by_contra hge
    have hle : edK2 W ≤ Nat.sqrt (edK2 W) := by omega
    have hsq : edK2 W * edK2 W ≤ edK2 W :=
      (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le _)
    nlinarith
  omega

theorem edGammaNat_eq_two_pow (W : ℕ) : edGammaNat W = 2 ^ edS W := by
  unfold edGammaNat
  apply Nat.min_eq_right
  have hs := edS_le_edK2 W
  calc 2 ^ edS W ≤ 2 ^ edK2 W := Nat.pow_le_pow_right (by decide) hs
    _ = 4 * 2 ^ Nat.log 2 (edK1 W) := by unfold edK2; rw [Nat.pow_add]; ring
    _ ≤ 4 * edK1 W := Nat.mul_le_mul_left 4
        (Nat.pow_log_le_self 2 (by have := edK1_ge_two W; omega))

theorem edGammaNat_ge_four (W : ℕ) : 4 ≤ edGammaNat W := by
  rw [edGammaNat_eq_two_pow]
  have h2 := edS_ge_two W
  calc 4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ edS W := Nat.pow_le_pow_right (by decide) h2

theorem edLNat_ge_three (W : ℕ) : 3 ≤ edLNat W := by
  unfold edLNat; have := edS_ge_two W; omega

theorem edGammaNat_mono {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) : edGammaNat W₁ ≤ edGammaNat W₂ := by
  rw [edGammaNat_eq_two_pow, edGammaNat_eq_two_pow]
  apply Nat.pow_le_pow_right (by decide)
  rw [edS_eq_sqrt_add_one, edS_eq_sqrt_add_one]
  have hk1 : edK1 W₁ ≤ edK1 W₂ := Nat.add_le_add_right (Nat.log_mono_right h) 2
  have hk2 : edK2 W₁ ≤ edK2 W₂ := Nat.add_le_add_right (Nat.log_mono_right hk1) 2
  exact Nat.add_le_add_right (Nat.sqrt_le_sqrt hk2) 1

theorem edLNat_mono {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) : edLNat W₁ ≤ edLNat W₂ := by
  unfold edLNat
  rw [edS_eq_sqrt_add_one, edS_eq_sqrt_add_one]
  have hk1 : edK1 W₁ ≤ edK1 W₂ := Nat.add_le_add_right (Nat.log_mono_right h) 2
  have hk2 : edK2 W₁ ≤ edK2 W₂ := Nat.add_le_add_right (Nat.log_mono_right hk1) 2
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.sqrt_le_sqrt hk2) 1) 1

theorem edGammaNat_pow_edLNat_gt_edK1 (W : ℕ) : edK1 W < (edGammaNat W) ^ (edLNat W) := by
  rw [edGammaNat_eq_two_pow, ← Nat.pow_mul]
  have hk2_lt : edK2 W < edS W * edLNat W := by
    have hsq : edK2 W < edS W * edS W := by
      rw [edS_eq_sqrt_add_one]; exact Nat.lt_succ_sqrt (edK2 W)
    have hle : edS W ≤ edLNat W := by unfold edLNat; omega
    exact lt_of_lt_of_le hsq (Nat.mul_le_mul_left _ hle)
  have hpow1 : edK1 W < 2 ^ edK2 W := by
    unfold edK2
    have hlt : edK1 W < 2 ^ (Nat.log 2 (edK1 W) + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hle : 2 ^ (Nat.log 2 (edK1 W) + 1) ≤ 2 ^ (Nat.log 2 (edK1 W) + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact lt_of_lt_of_le hpow1 (Nat.pow_le_pow_right (by decide) hk2_lt.le)

theorem logb_lt_edK1 {W : ℕ} (hW : 0 < W) : Real.logb 2 (W : ℝ) < (edK1 W : ℝ) := by
  have hlt : W < 2 ^ edK1 W := by
    have h1 : W < 2 ^ (Nat.log 2 W + 1) := Nat.lt_pow_succ_log_self (by decide) W
    have h2 : 2 ^ (Nat.log 2 W + 1) ≤ 2 ^ edK1 W :=
      Nat.pow_le_pow_right (by decide) (by unfold edK1; omega)
    omega
  have hltR : (W : ℝ) < (2 : ℝ) ^ (edK1 W) := by exact_mod_cast hlt
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  calc Real.logb 2 (W : ℝ)
      < Real.logb 2 ((2 : ℝ) ^ (edK1 W)) := Real.logb_lt_logb (by norm_num) hWpos hltR
    _ = (edK1 W : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem edGammaNat_pow_edLNat_gt_logb {W : ℕ} (hW : 0 < W) :
    Real.logb 2 (W : ℝ) < ((edGammaNat W : ℝ) ^ (edLNat W)) := by
  have h1 := logb_lt_edK1 hW
  have h2 : (edK1 W : ℝ) < ((edGammaNat W : ℝ) ^ (edLNat W)) := by
    exact_mod_cast edGammaNat_pow_edLNat_gt_edK1 W
  linarith

theorem clampPow_eq_min {cap : ℕ} (hcap : 1 ≤ cap) (base exp : ℕ) :
    clampPow cap base exp = min cap (base ^ exp) := by
  unfold clampPow
  induction exp with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]
    omega
  | succ e ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    rcases le_total cap (base ^ e) with h | h
    · rw [Nat.min_eq_left h]
      by_cases hb : base = 0
      · subst hb; simp
      · have hle : cap ≤ cap * base := Nat.le_mul_of_pos_right cap (by omega)
        have hle2 : cap ≤ base ^ e * base := h.trans (Nat.le_mul_of_pos_right _ (by omega))
        rw [Nat.min_eq_left hle, Nat.min_eq_left hle2]
    · rw [Nat.min_eq_right h]

/-- Sub-logarithmic overhead factor `edBetaPoly N = 2 * edBeta (edGammaNat N) (edLNat N)`
for the polynomial-time 2-approximate MWU algorithm (absorbs the `φ' = 2 φ` factor). -/
noncomputable def edBetaPoly (N : ℕ) : ℝ :=
  2 * edBeta (edGammaNat N : ℝ) (edLNat N)

theorem edBetaPoly_eq (N : ℕ) :
    edBetaPoly N = 2 * edBeta (edGammaNat N : ℝ) (edLNat N) := by rfl

theorem edBetaPoly_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : edBetaPoly N₁ ≤ edBetaPoly N₂ := by
  unfold edBetaPoly
  have hg : (edGammaNat N₁ : ℝ) ≤ (edGammaNat N₂ : ℝ) := by exact_mod_cast edGammaNat_mono h
  have hL : edLNat N₁ ≤ edLNat N₂ := edLNat_mono h
  have hle := edBeta_mono (Nat.cast_nonneg _) hg hL
  linarith

theorem edBetaPoly_le_exp {N : ℕ} (hN : 3 ≤ N) :
    edBetaPoly N ≤ Real.exp (60 * Real.sqrt (Real.logb 2 (Real.logb 2 (N : ℝ)))) := by
  let u := Real.sqrt (Real.logb 2 (Real.logb 2 (N : ℝ)))
  have hu : 1 / 2 < u := half_lt_sqrt_logb_logb_of_three_le hN
  have hll_gt : 1 / 4 < Real.logb 2 (Real.logb 2 (N : ℝ)) := by
    have hsq := Real.sq_sqrt (show 0 ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) by
      linarith [half_lt_logb_logb_of_three_le hN])
    nlinarith
  have hll_pos : 0 < Real.logb 2 (Real.logb 2 (N : ℝ)) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_gt1 : (1 : ℝ) < Real.logb 2 (N : ℝ) := by
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith [logb_three_gt_three_halves,
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hN3]
  have hnat_log_le : (Nat.log 2 N : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    exact h1
  have hk1_le : (edK1 N : ℝ) ≤ 3 * Real.logb 2 (N : ℝ) := by
    unfold edK1; push_cast; linarith
  have hk1_pos : (0 : ℝ) < (edK1 N : ℝ) := by exact_mod_cast (show 0 < edK1 N by
    have := edK1_ge_two N; omega)
  have hnat_log_k1 : (Nat.log 2 (edK1 N) : ℝ) ≤ Real.logb 2 (edK1 N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 (edK1 N)) ≤ (edK1 N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by have := edK1_ge_two N; omega)
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    exact h1
  have hk2_le : (edK2 N : ℝ) ≤ 9 * Real.logb 2 (Real.logb 2 (N : ℝ)) := by
    have hlog3_le : Real.logb 2 (3 : ℝ) ≤ 2 := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
        (show (3 : ℝ) ≤ 2 ^ (2 : ℕ) by norm_num)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
      exact h1
    have hlogk1 : Real.logb 2 (edK1 N : ℝ) ≤ 2 + Real.logb 2 (Real.logb 2 (N : ℝ)) := by
      calc Real.logb 2 (edK1 N : ℝ)
          ≤ Real.logb 2 (3 * Real.logb 2 (N : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hk1_pos hk1_le
        _ = Real.logb 2 3 + Real.logb 2 (Real.logb 2 (N : ℝ)) :=
            Real.logb_mul (by norm_num) (by linarith)
        _ ≤ 2 + Real.logb 2 (Real.logb 2 (N : ℝ)) := by linarith
    have hhalf := half_lt_logb_logb_of_three_le hN
    unfold edK2; push_cast; linarith
  have hs_le : (edS N : ℝ) ≤ 5 * u := by
    rw [edS_eq_sqrt_add_one]; push_cast
    have hsqrt_le : (Nat.sqrt (edK2 N) : ℝ) ≤ 3 * u := by
      have hsq : ((Nat.sqrt (edK2 N) : ℝ)) ^ 2 ≤ (edK2 N : ℝ) := by
        have := Nat.sqrt_le (edK2 N)
        have hcast : ((Nat.sqrt (edK2 N) * Nat.sqrt (edK2 N) : ℕ) : ℝ) ≤ (edK2 N : ℝ) := by
          exact_mod_cast this
        simpa [sq] using hcast
      have h9 : (edK2 N : ℝ) ≤ (3 * u) ^ 2 := by
        have hu_sq : u ^ 2 = Real.logb 2 (Real.logb 2 (N : ℝ)) := Real.sq_sqrt hll_pos.le
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (edK2 N))]
    linarith
  have hL_le : (edLNat N : ℝ) ≤ 7 * u := by
    unfold edLNat; push_cast; linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8_bound : (8 : ℝ) ^ (edLNat N) ≤ Real.exp (21 * u) := by
    have h8e : (8 : ℝ) ≤ Real.exp 3 := by
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) h2e 3
      rw [← Real.exp_nat_mul] at this
      norm_num at this; exact this
    calc (8 : ℝ) ^ (edLNat N)
        ≤ (Real.exp 3) ^ (edLNat N) := pow_le_pow_left₀ (by norm_num) h8e _
      _ = Real.exp ((edLNat N : ℝ) * 3) := (Real.exp_nat_mul 3 _).symm
      _ ≤ Real.exp (21 * u) := Real.exp_le_exp.mpr (by linarith)
  have hγ2_bound : ((edGammaNat N : ℝ)) ^ 2 ≤ Real.exp (10 * u) := by
    rw [edGammaNat_eq_two_pow]
    have hcast : (((2 ^ edS N : ℕ) : ℝ)) ^ 2 = (4 : ℝ) ^ (edS N) := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hcast]
    have h4e : (4 : ℝ) ≤ Real.exp 2 := by
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) h2e 2
      rw [← Real.exp_nat_mul] at this
      norm_num at this; exact this
    calc (4 : ℝ) ^ (edS N)
        ≤ (Real.exp 2) ^ (edS N) := pow_le_pow_left₀ (by norm_num) h4e _
      _ = Real.exp ((edS N : ℝ) * 2) := (Real.exp_nat_mul 2 _).symm
      _ ≤ Real.exp (10 * u) := Real.exp_le_exp.mpr (by linarith)
  have hL2_bound : ((edLNat N : ℝ)) ^ 2 ≤ 49 * Real.exp (2 * u) := by
    have hu_le_e : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hu2 : u ^ 2 ≤ Real.exp (2 * u) := by
      calc u ^ 2 ≤ (Real.exp u) ^ 2 := by nlinarith
        _ = Real.exp (2 * u) := by rw [sq, ← Real.exp_add]; ring_nf
    nlinarith [sq_nonneg (7 * u - (edLNat N : ℝ))]
  have hconst : (32 : ℝ) * 49 ≤ Real.exp (27 * u) := by
    have h1 : (32 : ℝ) * 49 ≤ (2 : ℝ) ^ 11 := by norm_num
    have h2 : (2 : ℝ) ^ 11 ≤ Real.exp 11 := by
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) h2e 11
      rw [← Real.exp_nat_mul] at this; simpa using this
    exact (h1.trans h2).trans (Real.exp_le_exp.mpr (by linarith))
  unfold edBetaPoly
  rw [edBeta_eq]
  have hrearr : 2 * (16 * (8 : ℝ) ^ (edLNat N) * (edLNat N : ℝ) ^ 2 * (edGammaNat N : ℝ) ^ 2) =
      32 * ((8 : ℝ) ^ (edLNat N) * (edGammaNat N : ℝ) ^ 2 * (edLNat N : ℝ) ^ 2) := by ring
  rw [hrearr]
  calc 32 * ((8 : ℝ) ^ (edLNat N) * (edGammaNat N : ℝ) ^ 2 * (edLNat N : ℝ) ^ 2)
      ≤ 32 * (Real.exp (21 * u) * Real.exp (10 * u) * (49 * Real.exp (2 * u))) := by gcongr
    _ = (32 * 49) * (Real.exp (21 * u) * Real.exp (10 * u) * Real.exp (2 * u)) := by ring
    _ ≤ Real.exp (27 * u) * (Real.exp (21 * u) * Real.exp (10 * u) * Real.exp (2 * u)) := by gcongr
    _ = Real.exp (60 * u) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

end IntegerScaleParams

/-! ### Unconditional List-Partition Conservation Invariants -/

section PartitionConservation

theorem edListMem_iff {S : List ℕ} {v : ℕ} : edListMem S v = true ↔ v ∈ S := by
  simp [edListMem]

theorem edListMem_false_iff {S : List ℕ} {v : ℕ} : edListMem S v = false ↔ v ∉ S := by
  rw [← Bool.not_eq_true, edListMem_iff]

theorem edCarveOneBall_sublist (edges_W : List (ℕ × ℕ)) (L : List ℕ)
    (Dmat : List (List (Option ℕ))) (R_num R_den S_L nNet : ℕ) (U : List ℕ) (v : ℕ) :
    (edCarveOneBall edges_W L Dmat R_num R_den S_L nNet U v).Sublist U := by
  unfold edCarveOneBall
  set S0 := U.filter fun u => edInBall Dmat (R_num * S_L) R_den v u
  set cands := (U.filter fun w =>
      (((Dmat.getD v []).getD w none).map fun dw =>
        decide (R_num * S_L < R_den * dw) && decide (R_den * dw < 2 * R_num * S_L)).getD false).map
    fun w =>
      let dw := ((Dmat.getD v []).getD w none).getD 0
      U.filter fun u =>
        (((Dmat.getD v []).getD u none).map fun d => decide (d ≤ dw)).getD false
  have hS0 : S0.Sublist U := List.filter_sublist
  have hcands : ∀ S ∈ cands, S.Sublist U := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨w, _, rfl⟩
    exact List.filter_sublist
  have hfold : ∀ (cs : List (List ℕ)) (init : List ℕ),
      init.Sublist U → (∀ S ∈ cs, S.Sublist U) →
      (cs.foldl (fun best S =>
        let cS := edRemCutSize edges_W U S
        let dS := S_L + nNet * edTouchWeightInt edges_W L U S
        let cB := edRemCutSize edges_W U best
        let dB := S_L + nNet * edTouchWeightInt edges_W L U best
        if decide (cS * dB < cB * dS) then S else best) init).Sublist U := by
    intro cs
    induction cs with
    | nil => intro init hi _; exact hi
    | cons S rest ih =>
      intro init hi hcs
      dsimp only [List.foldl_cons]
      apply ih _ _ (fun T hT => hcs T (List.mem_cons_of_mem _ hT))
      split_ifs
      · exact hcs S (List.mem_cons_self ..)
      · exact hi
  exact hfold cands S0 hS0 hcands

private lemma length_sublist_add_filter_not {C U : List ℕ} (hsub : C.Sublist U) (hnd : U.Nodup) :
    C.length + (U.filter fun u => !edListMem C u).length = U.length := by
  have hC_nd : C.Nodup := hnd.sublist hsub
  have h1 : (U.filter fun u => edListMem C u).length +
      (U.filter fun u => !edListMem C u).length = U.length := by
    have haux : ∀ (l : List ℕ) (p : ℕ → Bool),
        (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
      intro l p; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.filter_cons]
        cases p a <;> simp <;> omega
    exact haux U (edListMem C)
  have h2 : (U.filter fun u => edListMem C u).length = C.length := by
    have hperm : (U.filter fun u => edListMem C u).Perm C := by
      refine (List.perm_ext_iff_of_nodup (hnd.filter _) hC_nd).mpr fun x => ?_
      simp only [List.mem_filter, edListMem_iff]
      exact ⟨fun h => h.2, fun h => ⟨hsub.subset h, h⟩⟩
    exact hperm.length_eq
  omega

/-- Unconditional conservation law for `edCarveAll`: for any input `Nnet`, the carved lists and
remainder are pairwise disjoint `Nodup` sublists of `{0, ..., k - 1}` whose lengths sum to `k`. -/
theorem edCarveAll_conservation (k : ℕ) (edges_W : List (ℕ × ℕ)) (L : List ℕ)
    (Dmat : List (List (Option ℕ))) (R_num R_den S_L : ℕ) (Nnet : List ℕ) :
    let res := edCarveAll k edges_W L Dmat R_num R_den S_L Nnet
    res.1.length = Nnet.length ∧
    res.2.Nodup ∧
    (∀ u ∈ res.2, u < k) ∧
    (∀ C ∈ res.1, C.Nodup ∧ ∀ u ∈ C, u < k) ∧
    ((res.1.map List.length).sum + res.2.length = k) := by
  unfold edCarveAll
  have hinv : ∀ (ns : List ℕ) (acc : List (List ℕ)) (U : List ℕ),
      U.Nodup → (∀ u ∈ U, u < k) → (∀ C ∈ acc, C.Nodup ∧ ∀ u ∈ C, u < k) →
      (acc.map List.length).sum + U.length = k →
      let res := ns.foldl (fun st v =>
        let C := edCarveOneBall edges_W L Dmat R_num R_den S_L Nnet.length st.2 v
        let U' := st.2.filter fun u => !edListMem C u
        (st.1 ++ [C], U')) (acc, U)
      res.1.length = acc.length + ns.length ∧
      res.2.Nodup ∧
      (∀ u ∈ res.2, u < k) ∧
      (∀ C ∈ res.1, C.Nodup ∧ ∀ u ∈ C, u < k) ∧
      ((res.1.map List.length).sum + res.2.length = k) := by
    intro ns
    induction ns with
    | nil =>
      intro acc U hUnd hUlt hacc hsum
      exact ⟨by simp, hUnd, hUlt, hacc, hsum⟩
    | cons v rest ih =>
      intro acc U hUnd hUlt hacc hsum
      dsimp only [List.foldl_cons]
      set C := edCarveOneBall edges_W L Dmat R_num R_den S_L Nnet.length U v
      set U' := U.filter fun u => !edListMem C u
      have hCsub : C.Sublist U := edCarveOneBall_sublist edges_W L Dmat R_num R_den S_L
        Nnet.length U v
      have hCnd : C.Nodup := hUnd.sublist hCsub
      have hClt : ∀ u ∈ C, u < k := fun u hu => hUlt u (hCsub.subset hu)
      have hU'nd : U'.Nodup := hUnd.filter _
      have hU'lt : ∀ u ∈ U', u < k := fun u hu => hUlt u (List.mem_filter.mp hu).1
      have hacc' : ∀ D ∈ acc ++ [C], D.Nodup ∧ ∀ u ∈ D, u < k := by
        intro D hD
        rcases List.mem_append.mp hD with h | h
        · exact hacc D h
        · rw [List.mem_singleton] at h; subst h; exact ⟨hCnd, hClt⟩
      have hsum' : ((acc ++ [C]).map List.length).sum + U'.length = k := by
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hsplit : C.length + U'.length = U.length := length_sublist_add_filter_not hCsub hUnd
        omega
      obtain ⟨hlen, h2, h3, h4, h5⟩ := ih (acc ++ [C]) U' hU'nd hU'lt hacc' hsum'
      refine ⟨?_, h2, h3, h4, h5⟩
      rw [hlen, List.length_append, List.length_singleton, List.length_cons]
      omega
  have hall := hinv Nnet [] (List.range k) List.nodup_range
    (fun u hu => List.mem_range.mp hu) (fun _ h => by simp at h) (by simp)
  dsimp only at hall
  simpa using hall

/-- Unconditional conservation law for `edSplitCluster`: whenever `edSplitCluster` returns
`some pieces`, every piece is nonempty, every element belongs to `W`, and the sum of piece lengths
equals `W.length`. -/
theorem edSplitCluster_conservation {edges_all : List (ℕ × ℕ)} {A_idx : List ℕ} {p q : ℕ}
    {W : List ℕ} {pieces : List (List ℕ)}
    (hsplit : edSplitCluster edges_all A_idx p q W = some pieces) :
    (∀ P ∈ pieces, P ≠ []) ∧
    (∀ P ∈ pieces, ∀ v ∈ P, v ∈ W) ∧
    (pieces.map List.length).sum = W.length := by
  have hfilter_nonempty : ∀ (ls : List (List ℕ)),
      ((ls.filter fun P => !P.isEmpty).map List.length).sum = (ls.map List.length).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons P rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases P with
      | nil => simp [ih]
      | cons x xs => simp [ih]
  have htwo_split : ∀ (f : ℕ → Bool),
      let W1 := ((List.range W.length).filter f).map fun i => W.getD i 0
      let W2 := ((List.range W.length).filter fun i => !f i).map fun i => W.getD i 0
      let ps := [W1, W2].filter fun P => !P.isEmpty
      (∀ P ∈ ps, P ≠ []) ∧ (∀ P ∈ ps, ∀ v ∈ P, v ∈ W) ∧
        (ps.map List.length).sum = W.length := by
    intro f
    dsimp only
    refine ⟨fun P hP => by
        have h := (List.mem_filter.mp hP).2
        cases P with | nil => simp at h | cons _ _ => simp,
      fun P hP v hv => by
        have hmem := (List.mem_filter.mp hP).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;>
        · rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
          have hilt : i < W.length := List.mem_range.mp (List.mem_filter.mp hi).1
          rw [List.getD_eq_getElem W 0 hilt]
          exact List.getElem_mem hilt,
      ?_⟩
    rw [hfilter_nonempty]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_map]
    have haux : ∀ (l : List ℕ),
        (l.filter f).length + (l.filter fun i => !f i).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp only [List.filter_cons]; cases f a <;> simp <;> omega
    simpa [List.length_range] using haux (List.range W.length)
  unfold edSplitCluster at hsplit
  dsimp only at hsplit
  by_cases hle : decide ((edSubgraphWeights A_idx W).sum ≤ 1) = true
  · simp only [hle, ↓reduceIte] at hsplit; cases hsplit
  · simp only [hle, Bool.false_eq_true, ↓reduceIte] at hsplit
    by_cases hdis : ((List.range W.length).any fun v =>
        decide (0 < (edSubgraphWeights A_idx W).getD v 0) &&
          !edListMem (reachComponent W.length (edSubgraphEdges edges_all W)
            (((List.range W.length).filter fun u =>
              decide (0 < (edSubgraphWeights A_idx W).getD u 0)).headD 0)) v) = true
    · simp only [hdis, ↓reduceIte, Option.some.injEq] at hsplit
      subst hsplit
      exact htwo_split _
    · simp only [hdis, Bool.false_eq_true, ↓reduceIte] at hsplit
      cases hmwu : mwuConcurrentFlow W.length (edSubgraphEdges edges_all W)
          (edSubgraphWeights A_idx W) (2 * p) q with
      | none => rw [hmwu] at hsplit; cases hsplit
      | some L =>
        rw [hmwu] at hsplit
        dsimp only at hsplit
        cases hhv : edHeavyVertex W.length (allPairsDist W.length (edSubgraphEdges edges_all W) L)
            (edSubgraphWeights A_idx W) (2 * p) q L.sum with
        | some x0 =>
          rw [hhv] at hsplit
          simp only [Option.some.injEq] at hsplit; subst hsplit
          exact htwo_split _
        | none =>
          rw [hhv] at hsplit
          simp only [Option.some.injEq] at hsplit; subst hsplit
          set Dmat := allPairsDist W.length (edSubgraphEdges edges_all W) L
          set ij := edWinningScale W.length Dmat (edSubgraphWeights A_idx W) (2 * p) q L.sum
          set R_den := 2 * (2 * p) * (edSubgraphWeights A_idx W).sum * 8 ^ ij.1
          set Nnet := edPackingNet Dmat (q * L.sum) R_den
            (edScaleClass W.length Dmat (edSubgraphWeights A_idx W) (2 * p) q L.sum ij.1 ij.2)
          set carved := edCarveAll W.length (edSubgraphEdges edges_all W) L Dmat q R_den L.sum Nnet
          have hcons := edCarveAll_conservation W.length (edSubgraphEdges edges_all W) L Dmat q
            R_den L.sum Nnet
          dsimp only at hcons
          obtain ⟨_, _, h2lt, h1lt, hsum⟩ := hcons
          refine ⟨fun P hP => by
              have h := (List.mem_filter.mp hP).2
              cases P with | nil => simp at h | cons _ _ => simp,
            fun P hP v hv => by
              rcases List.mem_map.mp (List.mem_filter.mp hP).1 with ⟨Q, hQ, rfl⟩
              rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
              have hilt : i < W.length := by
                rcases List.mem_append.mp hQ with hQ1 | hQ2
                · exact (h1lt Q hQ1).2 i hi
                · rw [List.mem_singleton] at hQ2; subst hQ2; exact h2lt i hi
              rw [List.getD_eq_getElem W 0 hilt]
              exact List.getElem_mem hilt,
            ?_⟩
          rw [hfilter_nonempty, List.map_map, List.map_append, List.sum_append,
            List.map_singleton, List.sum_singleton]
          have hlen_map : ((carved.1.map (List.length ∘ List.map (fun i => W.getD i 0))).sum) =
              (carved.1.map List.length).sum := by
            congr 1; apply List.map_congr_left; intro Q _; simp
          rw [hlen_map]
          simpa [Function.comp_def] using hsum

/-- Unconditional size conservation of `edStep` for `iterateWith_spec`: every piece in
`active ++ done` remains nonempty with entries `< n`, and total element count remains `= n`. -/
theorem edStep_conservation {n : ℕ} {edges_all : List (ℕ × ℕ)} {A_idx : List ℕ} {p q : ℕ}
    {st : List (List ℕ) × List (List ℕ)}
    (hne : ∀ P ∈ st.1 ++ st.2, P ≠ [])
    (hlt : ∀ P ∈ st.1 ++ st.2, ∀ v ∈ P, v < n)
    (hsum : (st.1.map List.length).sum + (st.2.map List.length).sum = n) :
    let st' := edStep edges_all A_idx p q st
    (∀ P ∈ st'.1 ++ st'.2, P ≠ []) ∧
    (∀ P ∈ st'.1 ++ st'.2, ∀ v ∈ P, v < n) ∧
    ((st'.1.map List.length).sum + (st'.2.map List.length).sum = n) := by
  cases hact : st.1 with
  | nil =>
    unfold edStep; rw [hact]; exact ⟨hne, hlt, hsum⟩
  | cons W rest =>
    unfold edStep; rw [hact]
    dsimp only
    cases hsp : edSplitCluster edges_all A_idx p q W with
    | none =>
      refine ⟨?_, ?_, ?_⟩
      · intro P hP
        rcases List.mem_append.mp hP with h | h
        · exact hne P (by rw [hact]; simp [h])
        · rcases List.mem_cons.mp h with rfl | h2
          · exact hne P (by rw [hact]; simp)
          · exact hne P (by rw [hact]; simp [h2])
      · intro P hP v hv
        rcases List.mem_append.mp hP with h | h
        · exact hlt P (by rw [hact]; simp [h]) v hv
        · rcases List.mem_cons.mp h with rfl | h2
          · exact hlt P (by rw [hact]; simp) v hv
          · exact hlt P (by rw [hact]; simp [h2]) v hv
      · rw [hact] at hsum; simp only [List.map_cons, List.sum_cons] at hsum ⊢; omega
    | some pieces =>
      obtain ⟨hp_ne, hp_sub, hp_sum⟩ := edSplitCluster_conservation hsp
      have hW_lt : ∀ v ∈ W, v < n := hlt W (by rw [hact]; simp)
      refine ⟨?_, ?_, ?_⟩
      · intro P hP
        rcases List.mem_append.mp hP with h | h
        · rcases List.mem_append.mp h with hp | hr
          · exact hp_ne P hp
          · exact hne P (by rw [hact]; simp [hr])
        · exact hne P (by rw [hact]; simp [h])
      · intro P hP v hv
        rcases List.mem_append.mp hP with h | h
        · rcases List.mem_append.mp h with hp | hr
          · exact hW_lt v (hp_sub P hp v hv)
          · exact hlt P (by rw [hact]; simp [hr]) v hv
        · exact hlt P (by rw [hact]; simp [h]) v hv
      · rw [hact] at hsum
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hsum ⊢
        omega

end PartitionConservation

end Papers.arxiv_2602_15015
