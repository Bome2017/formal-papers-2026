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
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Probability.StatisticalDistance
public import Papers.arxiv_2602_14915.CubicMaxCut
public import Papers.arxiv_2602_14915.DagGadget
public import Papers.arxiv_2602_14915.GraphClasses
public import Papers.arxiv_2602_14915.HardnessGadgets
public import Papers.arxiv_2602_14915.Ising
public import Papers.arxiv_2602_14915.StarGadget
import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import Papers.arxiv_2602_14915.Mixing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity hardness for the antiferromagnetic Ising model (Theorem 3 and Corollary 5)

This module proves **Theorem 3** (`thm:NPhard`) and the complexity part of **Corollary 5** of
arXiv:2602.14915 unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using `hardnessMu = 2 ^ 3067 > 1`:

1. **Theorem 3 (`thm:NPhard`)**: on quasi-line graphs of maximum degree at most `8`:
   - (i) any polynomial-time factor-`2` rational approximation algorithm for `isingPartition H μ`
     implies `P = NP` (`P_eq_NP_of_quasiLine_isingPartition_approx_two`);
   - (ii) any strict PPT sampler (`Cslib.Probability.IsPPTOn`) producing spin configurations within
     total variation distance `1 / 4` of `gibbsPMF H μ` implies `RP = NP`
     (`RP_eq_NP_of_quasiLine_gibbs_sampler`).
   Both parts are packaged together in `theorem_3_quasiLine_hardness`.
2. **Corollary 5 (complexity part)**: the exact same two hardness results hold when replacing
   quasi-line graphs of maximum degree at most `8` by subgraphs of line graphs of maximum degree
   at most `6` (`P_eq_NP_of_lineSubgraph_isingPartition_approx_two`,
   `RP_eq_NP_of_lineSubgraph_gibbs_sampler`, `corollary_5_lineSubgraph_hardness`).
-/

public section

open Finset SimpleGraph Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal Cslib.Probability.PMF

namespace Papers.arxiv_2602_14915

private theorem card_induced_eq_length {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup) :
    Fintype.card {v // v ∈ G.vertices} = G.vertices.length := by
  rw [Fintype.card_of_subtype G.vertices.toFinset (fun _ => List.mem_toFinset),
    List.toFinset_card_of_nodup hnd]

/-! ### Part (i): NP-hardness of factor-2 partition-function approximation -/

section PartitionHardness

/-- Clamp a binary natural number `K` to `min K (3 * n + 1)` in unary, computable in polynomial
time from `(G, K)` via `List.range (3 * G.vertices.length + 1)`. -/
private def clampK (p : Cslib.Complexity.Graph × ℕ) : ℕ :=
  (List.range (3 * p.1.vertices.length + 1)).countP fun k => decide (k < p.2)

private theorem clampK_eq {p : Cslib.Complexity.Graph × ℕ}
    (hK : p.2 ≤ 3 * p.1.vertices.length) : clampK p = p.2 := by
  unfold clampK
  have hfilt : ((List.range (3 * p.1.vertices.length + 1)).filter
      fun k => decide (k < p.2)) = List.range p.2 := by
    have haux : ∀ m : ℕ, p.2 ≤ m →
        ((List.range m).filter fun k => decide (k < p.2)) = List.range p.2 := by
      intro m
      induction m with
      | zero =>
        intro h
        have h0 : p.2 = 0 := by omega
        rw [h0]
        simp
      | succ m ih =>
        intro h
        rw [List.range_succ, List.filter_append]
        by_cases hlt : m < p.2
        · have hm : p.2 = m + 1 := by omega
          rw [hm, List.range_succ]
          have h1 : ((List.range m).filter fun k => decide (k < m + 1)) = List.range m := by
            rw [List.filter_eq_self]
            intro k hk
            exact decide_eq_true (by have := List.mem_range.1 hk; omega)
          rw [h1]
          simp
        · have hle : p.2 ≤ m := by omega
          simp [ih hle, hlt]
    exact haux (3 * p.1.vertices.length + 1) (by omega)
  rw [List.countP_eq_length_filter, hfilt, List.length_range]

private theorem computableInPolyTime_clampK :
    ComputableInPolyTime clampK (encPair Cslib.Complexity.encGraph encNat) encUnary := by
  unfold clampK
  let encIn := encPair Cslib.Complexity.encGraph encNat
  have hlen : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.vertices.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.encGraph_vertices_polyTime (ComputableInPolyTime.fst _ _))
  have hrange : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => List.range (3 * p.1.vertices.length + 1))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (by fun_prop)
  refine ComputableInPolyTime.countPWithInput hrange ?_
  have h1 : ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => x.2)
      (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have h2 : ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => x.1.2)
      (encPair encIn encUnary) encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hle : ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (x.1.2 ≤ x.2))
      (encPair encIn encUnary) encBool :=
    ComputableInPolyTime.binary_le' h2 h1
  have hnot := ComputableInPolyTime.bool_not.comp hle
  have heq : (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (x.2 < x.1.2)) =
      (not ∘ fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => decide (x.1.2 ≤ x.2)) := by
    funext x
    simp only [Function.comp_apply]
    by_cases h : x.2 < x.1.2
    · simp [h, Nat.not_le.2 h]
    · simp [h, Nat.le_of_not_lt h]
  rw [heq]
  exact hnot

/-- **Theorem 3, Part (i) (`thm:NPhard`)**:
Approximating the antiferromagnetic Ising partition function `Z(H, hardnessMu)` within factor `2`
on quasi-line graphs `H` of maximum degree at most `8` in polynomial time implies `P = NP`. -/
theorem P_eq_NP_of_quasiLine_isingPartition_approx_two {α : Type} {enc : α ↪ List Bool}
    (A : Cslib.Complexity.Graph → ℚ)
    (hA_poly : ComputableInPolyTime A Cslib.Complexity.encGraph encRat)
    (hA_approx : ∀ H : Cslib.Complexity.Graph,
      H.vertices.Nodup → IsQuasiLine H.induced → (∀ v, H.induced.degree v ≤ 8) →
      (1 / 2 : ℝ) * isingPartition H.induced hardnessMu ≤ (A H : ℝ) ∧
        (A H : ℝ) ≤ 2 * isingPartition H.induced hardnessMu) :
    P enc = NP enc := by
  let encIn := encPair Cslib.Complexity.encGraph encNat
  let thresh : Cslib.Complexity.Graph × ℕ → ℚ := fun p =>
    ((2 ^ (3067 * (18 * p.1.vertices.length + clampK p)) : ℕ) : ℚ)
  have hdec : GapCubicMaxCut ∈ PromiseP encIn := by
    refine ⟨{p | thresh p ≤ A (buildStarGraph p.1)}, ?_, ?_, ?_⟩
    · refine ⟨fun p => decide (thresh p ≤ A (buildStarGraph p.1)), ?_, fun p => by simp⟩
      have hlen : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.vertices.length)
          encIn encUnary :=
        (ComputableInPolyTime.length_list encNat).comp
          (Cslib.Complexity.encGraph_vertices_polyTime (ComputableInPolyTime.fst _ _))
      have hexp : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × ℕ => 3067 * (18 * p.1.vertices.length + clampK p))
          encIn encUnary := by
        have hk := computableInPolyTime_clampK
        fun_prop
      have hpow : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × ℕ =>
            2 ^ (3067 * (18 * p.1.vertices.length + clampK p)))
          encIn encNat :=
        ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) hexp
      have hL : ComputableInPolyTime thresh encIn encRat :=
        ComputableInPolyTime.rat_natCast.comp hpow
      have hR : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => A (buildStarGraph p.1))
          encIn encRat :=
        hA_poly.comp (computableInPolyTime_buildStarGraph.comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.rat_le' hL hR
    · intro p hp
      obtain ⟨⟨hnd, h10, hcub⟩, hleK, hKle3, hKmax⟩ := hp
      let e := buildStarGraph_iso hnd
      have hql : IsQuasiLine (buildStarGraph p.1).induced :=
        IsQuasiLine.of_iso e.symm (isQuasiLine_starGraph p.1.induced)
      have hdeg8 : ∀ v, (buildStarGraph p.1).induced.degree v ≤ 8 := fun v => by
        have hd : (buildStarGraph p.1).induced.degree v =
            (starGraph p.1.induced).degree (e.symm v) := (e.symm.degree_eq v).symm
        rw [hd]
        exact degree_starGraph_le_eight p.1.induced hcub (e.symm v)
      have hap := hA_approx (buildStarGraph p.1) buildStarGraph_verts_nodup hql hdeg8
      rw [← isingPartition_congr e hardnessMu] at hap
      have hcard : Fintype.card {v // v ∈ p.1.vertices} = p.1.vertices.length :=
        card_induced_eq_length hnd
      have : Nonempty {v // v ∈ p.1.vertices} :=
        Fintype.card_pos_iff.1 (by omega)
      have hgap := star_gap_ineq_0997 (n := Fintype.card {v // v ∈ p.1.vertices})
        (C := p.2) (c := (997 * p.2) / 1000) (μ := hardnessMu)
        (by omega) (by omega) (by omega) hardnessMu_eq.ge
      have hsep := (partition_approx_two_separates_starGraph p.1.induced hcub
        one_le_hardnessMu hap hgap).1 hKmax
      have hth : (thresh p : ℝ) =
          hardnessMu ^ (18 * Fintype.card {v // v ∈ p.1.vertices} + p.2) := by
        dsimp only [thresh]
        rw [hardnessMu_eq, clampK_eq hKle3, hcard, ← pow_mul]
        norm_cast
      change thresh p ≤ A (buildStarGraph p.1)
      exact_mod_cast (hth.symm ▸ hsep)
    · rw [Set.disjoint_left]
      intro p hmem hp
      obtain ⟨⟨hnd, h10, hcub⟩, hleK, hKle3, hno⟩ := hp
      let e := buildStarGraph_iso hnd
      have hql : IsQuasiLine (buildStarGraph p.1).induced :=
        IsQuasiLine.of_iso e.symm (isQuasiLine_starGraph p.1.induced)
      have hdeg8 : ∀ v, (buildStarGraph p.1).induced.degree v ≤ 8 := fun v => by
        have hd : (buildStarGraph p.1).induced.degree v =
            (starGraph p.1.induced).degree (e.symm v) := (e.symm.degree_eq v).symm
        rw [hd]
        exact degree_starGraph_le_eight p.1.induced hcub (e.symm v)
      have hap := hA_approx (buildStarGraph p.1) buildStarGraph_verts_nodup hql hdeg8
      rw [← isingPartition_congr e hardnessMu] at hap
      have hcard : Fintype.card {v // v ∈ p.1.vertices} = p.1.vertices.length :=
        card_induced_eq_length hnd
      have : Nonempty {v // v ∈ p.1.vertices} :=
        Fintype.card_pos_iff.1 (by omega)
      have hgap := star_gap_ineq_0997 (n := Fintype.card {v // v ∈ p.1.vertices})
        (C := p.2) (c := maxCutSize p.1.induced) (μ := hardnessMu)
        (by omega) (by omega) (by omega) hardnessMu_eq.ge
      have hsep := (partition_approx_two_separates_starGraph p.1.induced hcub
        one_le_hardnessMu hap hgap).2 le_rfl
      have hth : (thresh p : ℝ) =
          hardnessMu ^ (18 * Fintype.card {v // v ∈ p.1.vertices} + p.2) := by
        dsimp only [thresh]
        rw [hardnessMu_eq, clampK_eq hKle3, hcard, ← pow_mul]
        norm_cast
      have hmemR : (thresh p : ℝ) ≤ (A (buildStarGraph p.1) : ℝ) := by exact_mod_cast hmem
      have hpos : 0 < hardnessMu ^ (18 * Fintype.card {v // v ∈ p.1.vertices} + p.2) :=
        pow_pos hardnessMu_pos _
      linarith
  refine Set.Subset.antisymm P_subset_NP fun L hL => ?_
  have hred := gapCubicMaxCut_0997_npHard enc L hL
  exact (ofSet_mem_PromiseP (enc := enc) (A := L)).1
    (hred.mem_PromiseP hdec)

/-- **Corollary 5, Part (i)**:
Approximating the antiferromagnetic Ising partition function `Z(H, hardnessMu)` within factor `2`
on subgraphs of line graphs `H` of maximum degree at most `6` in polynomial time
implies `P = NP`. -/
theorem P_eq_NP_of_lineSubgraph_isingPartition_approx_two {α : Type} {enc : α ↪ List Bool}
    (A : Cslib.Complexity.Graph → ℚ)
    (hA_poly : ComputableInPolyTime A Cslib.Complexity.encGraph encRat)
    (hA_approx : ∀ H : Cslib.Complexity.Graph,
      H.vertices.Nodup → IsSubgraphOfLineGraphMaxDeg H.induced 6 →
      (1 / 2 : ℝ) * isingPartition H.induced hardnessMu ≤ (A H : ℝ) ∧
        (A H : ℝ) ≤ 2 * isingPartition H.induced hardnessMu) :
    P enc = NP enc := by
  let encIn := encPair Cslib.Complexity.encGraph encNat
  let thresh : Cslib.Complexity.Graph × ℕ → ℚ := fun p =>
    ((2 ^ (3067 * (9 * p.1.vertices.length + clampK p)) : ℕ) : ℚ)
  have hdec : GapCubicMaxCut ∈ PromiseP encIn := by
    refine ⟨{p | thresh p ≤ A (buildDagGraph p.1)}, ?_, ?_, ?_⟩
    · refine ⟨fun p => decide (thresh p ≤ A (buildDagGraph p.1)), ?_, fun p => by simp⟩
      have hlen : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.vertices.length)
          encIn encUnary :=
        (ComputableInPolyTime.length_list encNat).comp
          (Cslib.Complexity.encGraph_vertices_polyTime (ComputableInPolyTime.fst _ _))
      have hexp : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × ℕ => 3067 * (9 * p.1.vertices.length + clampK p))
          encIn encUnary := by
        have hk := computableInPolyTime_clampK
        fun_prop
      have hpow : ComputableInPolyTime
          (fun p : Cslib.Complexity.Graph × ℕ =>
            2 ^ (3067 * (9 * p.1.vertices.length + clampK p)))
          encIn encNat :=
        ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 2) hexp
      have hL : ComputableInPolyTime thresh encIn encRat :=
        ComputableInPolyTime.rat_natCast.comp hpow
      have hR : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => A (buildDagGraph p.1))
          encIn encRat :=
        hA_poly.comp (computableInPolyTime_buildDagGraph.comp (ComputableInPolyTime.fst _ _))
      exact ComputableInPolyTime.rat_le' hL hR
    · intro p hp
      obtain ⟨⟨hnd, h10, hcub⟩, hleK, hKle3, hKmax⟩ := hp
      let e := buildDagGraph_iso hnd
      have hsub6 : IsSubgraphOfLineGraphMaxDeg (buildDagGraph p.1).induced 6 :=
        isSubgraphOfLineGraphMaxDeg_of_iso e.symm
          (isSubgraphOfLineGraphMaxDeg_dagGraph p.1.induced hcub)
      have hap := hA_approx (buildDagGraph p.1) buildDagGraph_verts_nodup hsub6
      rw [← isingPartition_congr e hardnessMu] at hap
      have hcard : Fintype.card {v // v ∈ p.1.vertices} = p.1.vertices.length :=
        card_induced_eq_length hnd
      have : Nonempty {v // v ∈ p.1.vertices} :=
        Fintype.card_pos_iff.1 (by omega)
      have hgap := dag_gap_ineq_0997 (n := Fintype.card {v // v ∈ p.1.vertices})
        (C := p.2) (c := (997 * p.2) / 1000) (μ := hardnessMu)
        (by omega) (by omega) (by omega) hardnessMu_eq.ge
      have hsep := (partition_approx_two_separates_dagGraph p.1.induced hcub
        one_le_hardnessMu hap hgap).1 hKmax
      have hth : (thresh p : ℝ) =
          hardnessMu ^ (9 * Fintype.card {v // v ∈ p.1.vertices} + p.2) := by
        dsimp only [thresh]
        rw [hardnessMu_eq, clampK_eq hKle3, hcard, ← pow_mul]
        norm_cast
      change thresh p ≤ A (buildDagGraph p.1)
      exact_mod_cast (hth.symm ▸ hsep)
    · rw [Set.disjoint_left]
      intro p hmem hp
      obtain ⟨⟨hnd, h10, hcub⟩, hleK, hKle3, hno⟩ := hp
      let e := buildDagGraph_iso hnd
      have hsub6 : IsSubgraphOfLineGraphMaxDeg (buildDagGraph p.1).induced 6 :=
        isSubgraphOfLineGraphMaxDeg_of_iso e.symm
          (isSubgraphOfLineGraphMaxDeg_dagGraph p.1.induced hcub)
      have hap := hA_approx (buildDagGraph p.1) buildDagGraph_verts_nodup hsub6
      rw [← isingPartition_congr e hardnessMu] at hap
      have hcard : Fintype.card {v // v ∈ p.1.vertices} = p.1.vertices.length :=
        card_induced_eq_length hnd
      have : Nonempty {v // v ∈ p.1.vertices} :=
        Fintype.card_pos_iff.1 (by omega)
      have hgap := dag_gap_ineq_0997 (n := Fintype.card {v // v ∈ p.1.vertices})
        (C := p.2) (c := maxCutSize p.1.induced) (μ := hardnessMu)
        (by omega) (by omega) (by omega) hardnessMu_eq.ge
      have hsep := (partition_approx_two_separates_dagGraph p.1.induced hcub
        one_le_hardnessMu hap hgap).2 le_rfl
      have hth : (thresh p : ℝ) =
          hardnessMu ^ (9 * Fintype.card {v // v ∈ p.1.vertices} + p.2) := by
        dsimp only [thresh]
        rw [hardnessMu_eq, clampK_eq hKle3, hcard, ← pow_mul]
        norm_cast
      have hmemR : (thresh p : ℝ) ≤ (A (buildDagGraph p.1) : ℝ) := by exact_mod_cast hmem
      have hpos : 0 < hardnessMu ^ (9 * Fintype.card {v // v ∈ p.1.vertices} + p.2) :=
        pow_pos hardnessMu_pos _
      linarith
  refine Set.Subset.antisymm P_subset_NP fun L hL => ?_
  have hred := gapCubicMaxCut_0997_npHard enc L hL
  exact (ofSet_mem_PromiseP (enc := enc) (A := L)).1
    (hred.mem_PromiseP hdec)

end PartitionHardness

/-! ### Part (ii): Approximate Gibbs sampling implies `RP = NP` -/

section SamplingHardness

/-- Executable majority projection of `bits` on `H = buildStarGraph G` (or `buildDagGraph G` with
offset `off`) to a spin list indexed by `G.vertices`. -/
@[expose] def gadgetProjList (off : ℕ) (G H : Cslib.Complexity.Graph) (bits : List Bool) :
    List Bool :=
  G.vertices.zipIdx.map fun p =>
    decide (2 ≤ (G.vertices.zipIdx.filter fun q =>
      G.adjBool p.1 q.1 &&
        bits.getD (H.vertices.idxOf (p.2 * (G.vertices.length + off) + q.2)) false).length)

/-- Executable cut size of a spin list `σ` indexed by `G.vertices`. -/
@[expose] def graphCutCount (G : Cslib.Complexity.Graph) (σ : List Bool) : ℕ :=
  (G.vertices.zipIdx.flatMap fun p =>
    G.vertices.zipIdx.filter fun q =>
      G.adjBool p.1 q.1 && (σ.getD p.2 false != σ.getD q.2 false)).length / 2

/-- Polynomial-time cut check from a sampled bitstring on `H = buildStarGraph G` (with `off = 6`)
or `H = buildDagGraph G` (with `off = 3`). -/
@[expose] def gadgetCutCheck (off : ℕ) (builder : Cslib.Complexity.Graph → Cslib.Complexity.Graph)
    (p : Cslib.Complexity.Graph × ℕ) (bits : List Bool) : Bool :=
  decide (997 * p.2 ≤ 1000 * graphCutCount p.1 (gadgetProjList off p.1 (builder p.1) bits))

private theorem computableInPolyTime_gadgetProjList (off : ℕ)
    (builder : Cslib.Complexity.Graph → Cslib.Complexity.Graph)
    (hbuild : ComputableInPolyTime builder Cslib.Complexity.encGraph Cslib.Complexity.encGraph) :
    ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × ℕ) × List Bool =>
        gadgetProjList off x.1.1 (builder x.1.1) x.2)
      (encPair (encPair Cslib.Complexity.encGraph encNat) encBits) (encList encBool) := by
  unfold gadgetProjList
  let encIn := encPair (encPair Cslib.Complexity.encGraph encNat) encBits
  let encP := encPair encNat encUnary
  let encY := encPair (encPair encIn encP) encP
  have hG : ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × ℕ) × List Bool => x.1.1)
      encIn Cslib.Complexity.encGraph :=
    (ComputableInPolyTime.fst Cslib.Complexity.encGraph encNat).comp
      (ComputableInPolyTime.fst (encPair Cslib.Complexity.encGraph encNat) encBits)
  have hzip : ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × ℕ) × List Bool => x.1.1.vertices.zipIdx)
      encIn (encList encP) :=
    (ComputableInPolyTime.zipIdx encNat).comp
      (Cslib.Complexity.encGraph_vertices_polyTime hG)
  refine ComputableInPolyTime.mapWithInput hzip ?_
  have hfilt : ComputableInPolyTime
      (fun xp : ((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ) =>
        xp.1.1.1.vertices.zipIdx.filter fun q =>
          xp.1.1.1.adjBool xp.2.1 q.1 &&
            xp.1.2.getD
              ((builder xp.1.1.1).vertices.idxOf
                (xp.2.2 * (xp.1.1.1.vertices.length + off) + q.2)) false)
      (encPair encIn encP) (encList encP) := by
    refine ComputableInPolyTime.filterWithInput
      (hzip.comp (ComputableInPolyTime.fst encIn encP)) ?_
    have hG' : ComputableInPolyTime
        (fun y : (((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => y.1.1.1.1)
        encY Cslib.Complexity.encGraph :=
      hG.comp ((ComputableInPolyTime.fst encIn encP).comp
        (ComputableInPolyTime.fst (encPair encIn encP) encP))
    have hadj : ComputableInPolyTime
        (fun y : (((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          y.1.1.1.1.adjBool y.1.2.1 y.2.1)
        encY encBool :=
      Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG'
        (((ComputableInPolyTime.fst encNat encUnary).comp
          (ComputableInPolyTime.snd encIn encP)).comp
          (ComputableInPolyTime.fst (encPair encIn encP) encP))
        ((ComputableInPolyTime.fst encNat encUnary).comp
          (ComputableInPolyTime.snd (encPair encIn encP) encP))
    have hlen : ComputableInPolyTime
        (fun y : (((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          y.1.1.1.1.vertices.length)
        encY encUnary :=
      (ComputableInPolyTime.length_list encNat).comp
        (Cslib.Complexity.encGraph_vertices_polyTime hG')
    have hp2 : ComputableInPolyTime
        (fun y : (((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => y.1.2.2)
        encY encUnary :=
      ((ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd encIn encP)).comp
        (ComputableInPolyTime.fst (encPair encIn encP) encP)
    have hq2 : ComputableInPolyTime
        (fun y : (((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => y.2.2)
        encY encUnary :=
      (ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd (encPair encIn encP) encP)
    have hvid : ComputableInPolyTime
        (fun y : (((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          y.1.2.2 * (y.1.1.1.1.vertices.length + off) + y.2.2)
        encY encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
    have hHverts : ComputableInPolyTime
        (fun y : (((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          (builder y.1.1.1.1).vertices)
        encY (encList encNat) :=
      Cslib.Complexity.encGraph_vertices_polyTime (hbuild.comp hG')
    have hidx : ComputableInPolyTime
        (fun y : (((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          (builder y.1.1.1.1).vertices.idxOf (y.1.2.2 * (y.1.1.1.1.vertices.length + off) + y.2.2))
        encY encUnary :=
      ComputableInPolyTime.idxOfWithInput hHverts hvid
    have hbits : ComputableInPolyTime
        (fun y : (((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => y.1.1.2)
        encY encBits :=
      ((ComputableInPolyTime.snd (encPair Cslib.Complexity.encGraph encNat) encBits).comp
        (ComputableInPolyTime.fst encIn encP)).comp
        (ComputableInPolyTime.fst (encPair encIn encP) encP)
    have hbit : ComputableInPolyTime
        (fun y : (((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          y.1.1.2.getD
            ((builder y.1.1.1.1).vertices.idxOf
              (y.1.2.2 * (y.1.1.1.1.vertices.length + off) + y.2.2)) false)
        encY encBool :=
      ComputableInPolyTime.bitsGetDWithInput hbits hidx false
    exact ComputableInPolyTime.bool_and.comp (hadj.prod hbit)
  have hcnt : ComputableInPolyTime
      (fun xp : ((Cslib.Complexity.Graph × ℕ) × List Bool) × (ℕ × ℕ) =>
        (xp.1.1.1.vertices.zipIdx.filter fun q =>
          xp.1.1.1.adjBool xp.2.1 q.1 &&
            xp.1.2.getD
              ((builder xp.1.1.1).vertices.idxOf
                (xp.2.2 * (xp.1.1.1.vertices.length + off) + q.2)) false).length)
      (encPair encIn encP) encUnary :=
    (ComputableInPolyTime.length_list encP).comp hfilt
  exact (ComputableInPolyTime.unary_le).comp ((ComputableInPolyTime.const 2).prod hcnt)

private theorem computableInPolyTime_graphCutCount :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × List Bool => graphCutCount x.1 x.2)
      (encPair Cslib.Complexity.encGraph (encList encBool)) encUnary := by
  unfold graphCutCount
  let encIn := encPair Cslib.Complexity.encGraph (encList encBool)
  let encP := encPair encNat encUnary
  let encY := encPair (encPair encIn encP) encP
  have hzip : ComputableInPolyTime
      (fun x : Cslib.Complexity.Graph × List Bool => x.1.vertices.zipIdx)
      encIn (encList encP) :=
    (ComputableInPolyTime.zipIdx encNat).comp
      (Cslib.Complexity.encGraph_vertices_polyTime
        (ComputableInPolyTime.fst Cslib.Complexity.encGraph (encList encBool)))
  have hflat : ComputableInPolyTime
      (fun x : Cslib.Complexity.Graph × List Bool =>
        x.1.vertices.zipIdx.flatMap fun p =>
          x.1.vertices.zipIdx.filter fun q =>
            x.1.adjBool p.1 q.1 && (x.2.getD p.2 false != x.2.getD q.2 false))
      encIn (encList encP) := by
    refine ComputableInPolyTime.flatMapWithInput hzip ?_
    refine ComputableInPolyTime.filterWithInput
      (hzip.comp (ComputableInPolyTime.fst encIn encP)) ?_
    have hadj : ComputableInPolyTime
        (fun y : ((Cslib.Complexity.Graph × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          y.1.1.1.adjBool y.1.2.1 y.2.1)
        encY encBool :=
      Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp
        (((ComputableInPolyTime.fst Cslib.Complexity.encGraph (encList encBool)).comp
          (ComputableInPolyTime.fst encIn encP)).comp
          (ComputableInPolyTime.fst (encPair encIn encP) encP))
        (((ComputableInPolyTime.fst encNat encUnary).comp
          (ComputableInPolyTime.snd encIn encP)).comp
          (ComputableInPolyTime.fst (encPair encIn encP) encP))
        ((ComputableInPolyTime.fst encNat encUnary).comp
          (ComputableInPolyTime.snd (encPair encIn encP) encP))
    have hσ : ComputableInPolyTime
        (fun y : ((Cslib.Complexity.Graph × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) => y.1.1.2)
        encY (encList encBool) :=
      ((ComputableInPolyTime.snd Cslib.Complexity.encGraph (encList encBool)).comp
        (ComputableInPolyTime.fst encIn encP)).comp
        (ComputableInPolyTime.fst (encPair encIn encP) encP)
    have hb1 : ComputableInPolyTime
        (fun y : ((Cslib.Complexity.Graph × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          y.1.1.2.getD y.1.2.2 false)
        encY encBool :=
      ComputableInPolyTime.listGetDWithInput hσ
        (((ComputableInPolyTime.snd encNat encUnary).comp
          (ComputableInPolyTime.snd encIn encP)).comp
          (ComputableInPolyTime.fst (encPair encIn encP) encP)) false
    have hb2 : ComputableInPolyTime
        (fun y : ((Cslib.Complexity.Graph × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          y.1.1.2.getD y.2.2 false)
        encY encBool :=
      ComputableInPolyTime.listGetDWithInput hσ
        ((ComputableInPolyTime.snd encNat encUnary).comp
          (ComputableInPolyTime.snd (encPair encIn encP) encP)) false
    have hne : ComputableInPolyTime
        (fun y : ((Cslib.Complexity.Graph × List Bool) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          y.1.1.2.getD y.1.2.2 false != y.1.1.2.getD y.2.2 false)
        encY encBool :=
      ComputableInPolyTime.bool_xor.comp (hb1.prod hb2)
    exact ComputableInPolyTime.bool_and.comp (hadj.prod hne)
  exact (ComputableInPolyTime.unary_div_const 2).comp
    ((ComputableInPolyTime.length_list encP).comp hflat)

private theorem computableInPolyTime_cutCheck_aux
    {f : (Cslib.Complexity.Graph × ℕ) × List Bool → ℕ}
    (hf : ComputableInPolyTime f
      (encPair (encPair Cslib.Complexity.encGraph encNat) encBits) encUnary) :
    ComputableInPolyTime (fun x => decide (997 * x.1.2 ≤ 1000 * f x))
      (encPair (encPair Cslib.Complexity.encGraph encNat) encBits) encBool := by
  let encIn := encPair (encPair Cslib.Complexity.encGraph encNat) encBits
  have hK : ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × List Bool => x.1.2)
      encIn encNat :=
    (ComputableInPolyTime.snd Cslib.Complexity.encGraph encNat).comp
      (ComputableInPolyTime.fst (encPair Cslib.Complexity.encGraph encNat) encBits)
  have hL : ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × List Bool => 997 * x.1.2)
      encIn encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 997) hK
  have hR : ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × ℕ) × List Bool => 1000 * f x) encIn encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 1000)
      (ComputableInPolyTime.unary_to_binary.comp hf)
  exact ComputableInPolyTime.binary_le' hL hR

private theorem computableInPolyTime_congr {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f g : α → β}
    (h : ComputableInPolyTime f encA encB) (heq : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  have : f = g := funext heq
  rwa [← this]

private theorem computableInPolyTime_gadgetCutCheck (off : ℕ)
    (builder : Cslib.Complexity.Graph → Cslib.Complexity.Graph)
    (hbuild : ComputableInPolyTime builder Cslib.Complexity.encGraph Cslib.Complexity.encGraph) :
    ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × ℕ) × List Bool => gadgetCutCheck off builder x.1 x.2)
      (encPair (encPair Cslib.Complexity.encGraph encNat) encBits) encBool := by
  let encIn := encPair (encPair Cslib.Complexity.encGraph encNat) encBits
  have hproj : ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × ℕ) × List Bool =>
        gadgetProjList off x.1.1 (builder x.1.1) x.2)
      encIn (encList encBool) :=
    computableInPolyTime_gadgetProjList off builder hbuild
  have hG : ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × List Bool => x.1.1)
      encIn Cslib.Complexity.encGraph :=
    (ComputableInPolyTime.fst Cslib.Complexity.encGraph encNat).comp
      (ComputableInPolyTime.fst (encPair Cslib.Complexity.encGraph encNat) encBits)
  have hcutU : ComputableInPolyTime
      (fun x : (Cslib.Complexity.Graph × ℕ) × List Bool =>
        graphCutCount x.1.1 (gadgetProjList off x.1.1 (builder x.1.1) x.2))
      encIn encUnary :=
    computableInPolyTime_congr (computableInPolyTime_graphCutCount.comp (hG.prod hproj))
      fun x => by simp only [Function.comp_apply]
  exact computableInPolyTime_congr (computableInPolyTime_cutCheck_aux hcutU)
    fun x => by simp only [gadgetCutCheck]

private theorem graphCutCount_eq_cutSize {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup)
    (σ : List Bool) :
    graphCutCount G σ =
      cutSize G.induced (fun v => σ.getD (G.vertices.idxOf v.1) false) := by
  classical
  let τ : {v // v ∈ G.vertices} → Bool := fun v => σ.getD (G.vertices.idxOf v.1) false
  have hsum : (G.vertices.zipIdx.map fun p =>
      (G.vertices.zipIdx.filter fun q =>
        G.adjBool p.1 q.1 && (σ.getD p.2 false != σ.getD q.2 false)).length).sum =
      ∑ v : {v // v ∈ G.vertices},
        ((G.induced.neighborFinset v).filter fun w => τ w ≠ τ v).card := by
    have hmap_sum : ∀ (f : ℕ × ℕ → ℕ),
        (G.vertices.zipIdx.map f).sum =
          ∑ v : {v // v ∈ G.vertices}, f (v.1, G.vertices.idxOf v.1) := by
      intro f
      rw [← List.sum_toFinset _ (nodup_zipIdx G.vertices)]
      refine Finset.sum_bij (fun p hp => ⟨p.1, ((mem_zipIdx_iff_idxOf hnd p).1
        (List.mem_toFinset.1 hp)).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 h
        have h1 := (mem_zipIdx_iff_idxOf hnd p1).1 (List.mem_toFinset.1 hp1)
        have h2 := (mem_zipIdx_iff_idxOf hnd p2).1 (List.mem_toFinset.1 hp2)
        have hv : p1.1 = p2.1 := congrArg Subtype.val h
        exact Prod.ext hv (h1.2.trans (by rw [hv]; exact h2.2.symm))
      · intro v _
        exact ⟨(v.1, G.vertices.idxOf v.1),
          List.mem_toFinset.2 ((mem_zipIdx_iff_idxOf hnd _).2 ⟨v.2, rfl⟩), rfl⟩
      · intro p hp
        have h1 := (mem_zipIdx_iff_idxOf hnd p).1 (List.mem_toFinset.1 hp)
        exact congrArg f (Prod.ext rfl h1.2)
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfilt_nd : (G.vertices.zipIdx.filter fun q =>
        G.adjBool v.1 q.1 && (σ.getD (G.vertices.idxOf v.1) false != σ.getD q.2 false)).Nodup :=
      (nodup_zipIdx G.vertices).filter _
    rw [← List.toFinset_card_of_nodup hfilt_nd]
    refine Finset.card_bij (fun q hq => ⟨q.1, ((mem_zipIdx_iff_idxOf hnd q).1
      (List.mem_filter.1 (List.mem_toFinset.1 hq)).1).1⟩) ?_ ?_ ?_
    · intro q hq
      rcases List.mem_filter.1 (List.mem_toFinset.1 hq) with ⟨hqz, hcond⟩
      obtain ⟨hq1, hq2⟩ := (mem_zipIdx_iff_idxOf hnd q).1 hqz
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨(Cslib.Complexity.Graph.adjBool_eq_true_iff G v.1 q.1).1 hcond.1, ?_⟩
      dsimp only [τ]
      rw [← hq2]
      exact Ne.symm hcond.2
    · intro q1 hq1 q2 hq2 h
      have h1 := (mem_zipIdx_iff_idxOf hnd q1).1 (List.mem_filter.1 (List.mem_toFinset.1 hq1)).1
      have h2 := (mem_zipIdx_iff_idxOf hnd q2).1 (List.mem_filter.1 (List.mem_toFinset.1 hq2)).1
      have hv : q1.1 = q2.1 := congrArg Subtype.val h
      exact Prod.ext hv (h1.2.trans (by rw [hv]; exact h2.2.symm))
    · intro w hw
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      refine ⟨(w.1, G.vertices.idxOf w.1), List.mem_toFinset.2 (List.mem_filter.2 ⟨
        (mem_zipIdx_iff_idxOf hnd _).2 ⟨w.2, rfl⟩, ?_⟩), rfl⟩
      simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨(Cslib.Complexity.Graph.adjBool_eq_true_iff G v.1 w.1).2 hw.1, Ne.symm hw.2⟩
  unfold graphCutCount
  rw [List.length_flatMap, hsum, ← two_mul_cutSize G.induced τ]
  exact Nat.mul_div_right _ (by decide)

private theorem starProjList_eq {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup)
    (bits : List Bool) (v : {x // x ∈ G.vertices}) :
    (gadgetProjList 6 G (buildStarGraph G) bits).getD (G.vertices.idxOf v.1) false =
      starProj G.induced (fun x => decodeSpins (buildStarGraph G) bits (buildStarGraph_iso hnd x))
        v := by
  classical
  have hlt : G.vertices.idxOf v.1 < G.vertices.length := List.idxOf_lt_length_of_mem v.2
  have hlen : (gadgetProjList 6 G (buildStarGraph G) bits).length = G.vertices.length := by
    simp [gadgetProjList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [gadgetProjList, List.getElem_map, List.getElem_zipIdx, List.getElem_idxOf hlt,
    zero_add]
  rw [starProj_eq]
  congr 1
  congr 1
  have hfilt_nd : (G.vertices.zipIdx.filter fun q =>
      G.adjBool v.1 q.1 &&
        bits.getD ((buildStarGraph G).vertices.idxOf
          (G.vertices.idxOf v.1 * (G.vertices.length + 6) + q.2)) false).Nodup :=
    (nodup_zipIdx G.vertices).filter _
  rw [← List.toFinset_card_of_nodup hfilt_nd]
  refine Finset.card_bij (fun q hq => ?_) ?_ ?_ ?_
  · have hq' := List.mem_filter.1 (List.mem_toFinset.1 hq)
    have hq1 := ((mem_zipIdx_iff_idxOf hnd q).1 hq'.1).1
    have hcond : G.adjBool v.1 q.1 = true := by
      have := hq'.2
      simp only [Bool.and_eq_true] at this
      exact this.1
    exact ⟨⟨q.1, hq1⟩, (Cslib.Complexity.Graph.adjBool_eq_true_iff G v.1 q.1).1 hcond⟩
  · intro q hq
    rcases List.mem_filter.1 (List.mem_toFinset.1 hq) with ⟨hqz, hcond⟩
    obtain ⟨hq1, hq2⟩ := (mem_zipIdx_iff_idxOf hnd q).1 hqz
    simp only [Bool.and_eq_true] at hcond
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [decodeSpins_eq, buildStarGraph_iso_val, starVertexId_inl_eq, ← hq2]
    exact hcond.2
  · intro q1 hq1 q2 hq2 h
    have h1 := (mem_zipIdx_iff_idxOf hnd q1).1 (List.mem_filter.1 (List.mem_toFinset.1 hq1)).1
    have h2 := (mem_zipIdx_iff_idxOf hnd q2).1 (List.mem_filter.1 (List.mem_toFinset.1 hq2)).1
    have hv : q1.1 = q2.1 := congrArg (fun w => w.1.1) h
    exact Prod.ext hv (h1.2.trans (by rw [hv]; exact h2.2.symm))
  · intro w hw
    rw [Finset.mem_filter] at hw
    have hw2 : bits.getD ((buildStarGraph G).vertices.idxOf
        (G.vertices.idxOf v.1 * (G.vertices.length + 6) + G.vertices.idxOf w.1.1)) false =
        true := by
      have h := hw.2
      rw [decodeSpins_eq, buildStarGraph_iso_val, starVertexId_inl_eq] at h
      exact h
    refine ⟨(w.1.1, G.vertices.idxOf w.1.1), List.mem_toFinset.2 (List.mem_filter.2 ⟨
      (mem_zipIdx_iff_idxOf hnd _).2 ⟨w.1.2, rfl⟩, ?_⟩), Subtype.ext (Subtype.ext rfl)⟩
    simp only [Bool.and_eq_true]
    exact ⟨(Cslib.Complexity.Graph.adjBool_eq_true_iff G v.1 w.1.1).2 w.2, hw2⟩

private theorem dagProjList_eq {G : Cslib.Complexity.Graph} (hnd : G.vertices.Nodup)
    (bits : List Bool) (v : {x // x ∈ G.vertices}) :
    (gadgetProjList 3 G (buildDagGraph G) bits).getD (G.vertices.idxOf v.1) false =
      dagProj G.induced (fun x => decodeSpins (buildDagGraph G) bits (buildDagGraph_iso hnd x))
        v := by
  classical
  have hlt : G.vertices.idxOf v.1 < G.vertices.length := List.idxOf_lt_length_of_mem v.2
  have hlen : (gadgetProjList 3 G (buildDagGraph G) bits).length = G.vertices.length := by
    simp [gadgetProjList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  simp only [gadgetProjList, List.getElem_map, List.getElem_zipIdx, List.getElem_idxOf hlt,
    zero_add]
  rw [dagProj_eq]
  congr 1
  congr 1
  have hfilt_nd : (G.vertices.zipIdx.filter fun q =>
      G.adjBool v.1 q.1 &&
        bits.getD ((buildDagGraph G).vertices.idxOf
          (G.vertices.idxOf v.1 * (G.vertices.length + 3) + q.2)) false).Nodup :=
    (nodup_zipIdx G.vertices).filter _
  rw [← List.toFinset_card_of_nodup hfilt_nd]
  refine Finset.card_bij (fun q hq => ?_) ?_ ?_ ?_
  · have hq' := List.mem_filter.1 (List.mem_toFinset.1 hq)
    have hq1 := ((mem_zipIdx_iff_idxOf hnd q).1 hq'.1).1
    have hcond : G.adjBool v.1 q.1 = true := by
      have := hq'.2
      simp only [Bool.and_eq_true] at this
      exact this.1
    exact ⟨⟨q.1, hq1⟩, (Cslib.Complexity.Graph.adjBool_eq_true_iff G v.1 q.1).1 hcond⟩
  · intro q hq
    rcases List.mem_filter.1 (List.mem_toFinset.1 hq) with ⟨hqz, hcond⟩
    obtain ⟨hq1, hq2⟩ := (mem_zipIdx_iff_idxOf hnd q).1 hqz
    simp only [Bool.and_eq_true] at hcond
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [decodeSpins_eq, buildDagGraph_iso_val, dagVertexId_inl_eq, ← hq2]
    exact hcond.2
  · intro q1 hq1 q2 hq2 h
    have h1 := (mem_zipIdx_iff_idxOf hnd q1).1 (List.mem_filter.1 (List.mem_toFinset.1 hq1)).1
    have h2 := (mem_zipIdx_iff_idxOf hnd q2).1 (List.mem_filter.1 (List.mem_toFinset.1 hq2)).1
    have hv : q1.1 = q2.1 := congrArg (fun w => w.1.1) h
    exact Prod.ext hv (h1.2.trans (by rw [hv]; exact h2.2.symm))
  · intro w hw
    rw [Finset.mem_filter] at hw
    have hw2 : bits.getD ((buildDagGraph G).vertices.idxOf
        (G.vertices.idxOf v.1 * (G.vertices.length + 3) + G.vertices.idxOf w.1.1)) false =
        true := by
      have h := hw.2
      rw [decodeSpins_eq, buildDagGraph_iso_val, dagVertexId_inl_eq] at h
      exact h
    refine ⟨(w.1.1, G.vertices.idxOf w.1.1), List.mem_toFinset.2 (List.mem_filter.2 ⟨
      (mem_zipIdx_iff_idxOf hnd _).2 ⟨w.1.2, rfl⟩, ?_⟩), Subtype.ext (Subtype.ext rfl)⟩
    simp only [Bool.and_eq_true]
    exact ⟨(Cslib.Complexity.Graph.adjBool_eq_true_iff G v.1 w.1.1).2 w.2, hw2⟩

private theorem prob_map_event_ge {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ν π : PMF Ω) (A : Finset Ω)
    (hdist : dist ν π ≤ 1 / 4) (hπ : (3 / 4 : ℝ) ≤ ∑ x ∈ A, (π x).toReal) :
    (1 / 2 : ℝ) ≤ ((ν.map fun x => decide (x ∈ A)) true).toReal := by
  have hsum : ((ν.map fun x => decide (x ∈ A)) true).toReal = ∑ x ∈ A, (ν x).toReal := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
      split_ifs <;> simp [PMF.apply_ne_top])]
    simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero, Bool.true_eq, decide_eq_true_eq,
      Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum]
  have habs := abs_sum_sub_le_dist ν π A
  linarith [(abs_le.1 habs).1]

/-- **Theorem 3, Part (ii) (`thm:NPhard`)**:
If there is a strict PPT sampler (`Cslib.Probability.IsPPTOn`) producing spin configurations within
total variation distance `1 / 4` of the Gibbs distribution `gibbsPMF H hardnessMu` on every
quasi-line graph `H` of maximum degree at most `8`, then `RP = NP`. -/
theorem RP_eq_NP_of_quasiLine_gibbs_sampler {α : Type} {enc : α ↪ List Bool}
    (S : Cslib.Complexity.Graph → Cslib.ProbComp (List Bool))
    (hS_ppt : IsPPTOn Cslib.Complexity.encGraph encBits S)
    (hS_tv : ∀ H : Cslib.Complexity.Graph,
      H.vertices.Nodup → IsQuasiLine H.induced → (∀ v, H.induced.degree v ≤ 8) →
      dist ((Cslib.ProbComp.eval (S H)).map (decodeSpins H))
        (gibbsPMF H.induced hardnessMu_pos) ≤ 1 / 4) :
    RP enc = NP enc := by
  let encIn := encPair Cslib.Complexity.encGraph encNat
  let M : Cslib.Complexity.Graph × ℕ → Cslib.ProbComp Bool :=
    fun p => (fun bits => gadgetCutCheck 6 buildStarGraph p bits) <$> S (buildStarGraph p.1)
  have hM_ppt : IsPPTOn encIn encBool M :=
    IsPPTOn.map_with
      (IsPPTOn.preprocess hS_ppt
        (computableInPolyTime_buildStarGraph.comp
          (ComputableInPolyTime.fst Cslib.Complexity.encGraph encNat)))
      (computableInPolyTime_gadgetCutCheck 6 buildStarGraph computableInPolyTime_buildStarGraph)
  have hRP : GapCubicMaxCut ∈ PromiseRP encIn := by
    rw [mem_PromiseRP_iff_exists_isPPTOn]
    refine ⟨M, hM_ppt, fun p hp => ?_, fun p hp hsupp => ?_⟩
    · -- YES instance: Gibbs prob of cut > c is ≥ 3/4, so sampler prob is ≥ 1/2.
      obtain ⟨⟨hnd, h10, hcub⟩, hleK, _, hKmax⟩ := hp
      let H := buildStarGraph p.1
      let e := buildStarGraph_iso hnd
      have hql : IsQuasiLine H.induced :=
        IsQuasiLine.of_iso e.symm (isQuasiLine_starGraph p.1.induced)
      have hdeg8 : ∀ v, H.induced.degree v ≤ 8 := fun v => by
        have hd : H.induced.degree v = (starGraph p.1.induced).degree (e.symm v) :=
          (e.symm.degree_eq v).symm
        rw [hd]
        exact degree_starGraph_le_eight p.1.induced hcub (e.symm v)
      have htv := hS_tv H buildStarGraph_verts_nodup hql hdeg8
      let c := (997 * p.2 - 1) / 1000
      have hc_lt : c < maxCutSize p.1.induced := by omega
      have hcard : Fintype.card {v // v ∈ p.1.vertices} = p.1.vertices.length :=
        card_induced_eq_length hnd
      have : Nonempty {v // v ∈ p.1.vertices} := Fintype.card_pos_iff.1 (by omega)
      have hgap := star_gap_ineq_0997 (n := Fintype.card {v // v ∈ p.1.vertices})
        (C := maxCutSize p.1.induced) (c := c) (μ := hardnessMu)
        (by omega) (by omega) (by omega) hardnessMu_eq.ge
      have hgibbs := gibbs_prob_large_cut_starGraph p.1.induced hcub one_le_hardnessMu hc_lt hgap
      -- Transport event `A_star` along `e` to `A_H` on `H.induced → Bool`.
      let A_H : Finset ({v // v ∈ H.vertices} → Bool) :=
        Finset.univ.filter fun τ => c < cutSize p.1.induced (starProj p.1.induced (τ ∘ e))
      have hgibbs_H : (3 / 4 : ℝ) ≤
          ∑ τ ∈ A_H, (gibbsPMF H.induced hardnessMu_pos τ).toReal := by
        refine hgibbs.trans_eq ?_
        let eqv : (StarVertex p.1.induced → Bool) ≃ ({v // v ∈ H.vertices} → Bool) :=
          Equiv.arrowCongr e.toEquiv (Equiv.refl Bool)
        refine Finset.sum_bij (fun τ _ => eqv τ) ?_ ?_ ?_ ?_
        · intro τ hτ
          have hfn : eqv τ ∘ e = τ := by
            ext x
            exact congrArg τ (e.symm_apply_apply x)
          simp only [A_H, Finset.mem_filter, Finset.mem_univ, true_and, hfn]
          exact (Finset.mem_filter.1 hτ).2
        · intro _ _ _ _ h; exact eqv.injective h
        · intro τ hτ
          refine ⟨τ ∘ e, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩, ?_⟩
          ext u
          exact congrArg τ (e.apply_symm_apply u)
        · intro τ _
          have hfn : eqv τ ∘ e = τ := by
            ext x
            exact congrArg τ (e.symm_apply_apply x)
          have hg := gibbsPMF_congr e hardnessMu_pos (eqv τ)
          rw [hfn] at hg
          rw [hg]
      have hcheck_eq : ∀ bits : List Bool,
          gadgetCutCheck 6 buildStarGraph p bits =
            decide (decodeSpins H bits ∈ A_H) := by
        intro bits
        unfold gadgetCutCheck
        rw [graphCutCount_eq_cutSize hnd]
        have hproj : (fun v : {x // x ∈ p.1.vertices} =>
            (gadgetProjList 6 p.1 H bits).getD (p.1.vertices.idxOf v.1) false) =
            starProj p.1.induced (decodeSpins H bits ∘ e) := by
          ext v; exact starProjList_eq hnd bits v
        rw [hproj]
        simp only [A_H, Finset.mem_filter, Finset.mem_univ, true_and]
        have hiff : 997 * p.2 ≤
              1000 * cutSize p.1.induced (starProj p.1.induced (decodeSpins H bits ∘ e)) ↔
            c < cutSize p.1.induced (starProj p.1.induced (decodeSpins H bits ∘ e)) := by
          dsimp only [c]; omega
        exact decide_eq_decide.2 hiff
      have heval : Cslib.ProbComp.eval (M p) =
          ((Cslib.ProbComp.eval (S H)).map (decodeSpins H)).map
            (fun τ => decide (τ ∈ A_H)) := by
        simp only [M, Cslib.ProbComp.eval_map, PMF.map_comp]
        congr 1; funext bits; exact hcheck_eq bits
      change (1 / 2 : ℝ) ≤ (Cslib.ProbComp.eval (M p) true).toReal
      rw [heval]
      exact prob_map_event_ge _ _ A_H htv hgibbs_H
    · -- NO instance: every bitstring gives cut ≤ maxCutSize < 0.997 * K,
      -- so `M p` never outputs `true`.
      obtain ⟨⟨hnd, _, _⟩, _, _, hno⟩ := hp
      simp only [M, Cslib.ProbComp.eval_map, PMF.mem_support_map_iff] at hsupp
      rcases hsupp with ⟨bits, _, htrue⟩
      unfold gadgetCutCheck at htrue
      rw [graphCutCount_eq_cutSize hnd] at htrue
      have hle := cutSize_le_maxCutSize p.1.induced
        (fun v => (gadgetProjList 6 p.1 (buildStarGraph p.1) bits).getD
          (p.1.vertices.idxOf v.1) false)
      have hdec : 997 * p.2 ≤ 1000 * cutSize p.1.induced
          (fun v => (gadgetProjList 6 p.1 (buildStarGraph p.1) bits).getD
            (p.1.vertices.idxOf v.1) false) := of_decide_eq_true htrue
      omega
  refine Set.Subset.antisymm RP_subset_NP fun L hL => ?_
  have hred := gapCubicMaxCut_0997_npHard enc L hL
  exact (ofSet_mem_PromiseRP (enc := enc) (A := L)).1 (hred.mem_PromiseRP hRP)

/-- **Corollary 5, Part (ii)**:
If there is a strict PPT sampler (`Cslib.Probability.IsPPTOn`) producing spin configurations within
total variation distance `1 / 4` of the Gibbs distribution `gibbsPMF H hardnessMu` on every
subgraph `H` of a line graph of maximum degree at most `6`, then `RP = NP`. -/
theorem RP_eq_NP_of_lineSubgraph_gibbs_sampler {α : Type} {enc : α ↪ List Bool}
    (S : Cslib.Complexity.Graph → Cslib.ProbComp (List Bool))
    (hS_ppt : IsPPTOn Cslib.Complexity.encGraph encBits S)
    (hS_tv : ∀ H : Cslib.Complexity.Graph,
      H.vertices.Nodup → IsSubgraphOfLineGraphMaxDeg H.induced 6 →
      dist ((Cslib.ProbComp.eval (S H)).map (decodeSpins H))
        (gibbsPMF H.induced hardnessMu_pos) ≤ 1 / 4) :
    RP enc = NP enc := by
  let encIn := encPair Cslib.Complexity.encGraph encNat
  let M : Cslib.Complexity.Graph × ℕ → Cslib.ProbComp Bool :=
    fun p => (fun bits => gadgetCutCheck 3 buildDagGraph p bits) <$> S (buildDagGraph p.1)
  have hM_ppt : IsPPTOn encIn encBool M :=
    IsPPTOn.map_with
      (IsPPTOn.preprocess hS_ppt
        (computableInPolyTime_buildDagGraph.comp
          (ComputableInPolyTime.fst Cslib.Complexity.encGraph encNat)))
      (computableInPolyTime_gadgetCutCheck 3 buildDagGraph computableInPolyTime_buildDagGraph)
  have hRP : GapCubicMaxCut ∈ PromiseRP encIn := by
    rw [mem_PromiseRP_iff_exists_isPPTOn]
    refine ⟨M, hM_ppt, fun p hp => ?_, fun p hp hsupp => ?_⟩
    · obtain ⟨⟨hnd, h10, hcub⟩, hleK, _, hKmax⟩ := hp
      let H := buildDagGraph p.1
      let e := buildDagGraph_iso hnd
      have hsub6 : IsSubgraphOfLineGraphMaxDeg H.induced 6 :=
        isSubgraphOfLineGraphMaxDeg_of_iso e.symm
          (isSubgraphOfLineGraphMaxDeg_dagGraph p.1.induced hcub)
      have htv := hS_tv H buildDagGraph_verts_nodup hsub6
      let c := (997 * p.2 - 1) / 1000
      have hc_lt : c < maxCutSize p.1.induced := by omega
      have hcard : Fintype.card {v // v ∈ p.1.vertices} = p.1.vertices.length :=
        card_induced_eq_length hnd
      have : Nonempty {v // v ∈ p.1.vertices} := Fintype.card_pos_iff.1 (by omega)
      have hgap := dag_gap_ineq_0997 (n := Fintype.card {v // v ∈ p.1.vertices})
        (C := maxCutSize p.1.induced) (c := c) (μ := hardnessMu)
        (by omega) (by omega) (by omega) hardnessMu_eq.ge
      have hgibbs := gibbs_prob_large_cut_dagGraph p.1.induced hcub one_le_hardnessMu hc_lt hgap
      let A_H : Finset ({v // v ∈ H.vertices} → Bool) :=
        Finset.univ.filter fun τ => c < cutSize p.1.induced (dagProj p.1.induced (τ ∘ e))
      have hgibbs_H : (3 / 4 : ℝ) ≤
          ∑ τ ∈ A_H, (gibbsPMF H.induced hardnessMu_pos τ).toReal := by
        refine hgibbs.trans_eq ?_
        let eqv : (DagVertex p.1.induced → Bool) ≃ ({v // v ∈ H.vertices} → Bool) :=
          Equiv.arrowCongr e.toEquiv (Equiv.refl Bool)
        refine Finset.sum_bij (fun τ _ => eqv τ) ?_ ?_ ?_ ?_
        · intro τ hτ
          have hfn : eqv τ ∘ e = τ := by
            ext x
            exact congrArg τ (e.symm_apply_apply x)
          simp only [A_H, Finset.mem_filter, Finset.mem_univ, true_and, hfn]
          exact (Finset.mem_filter.1 hτ).2
        · intro _ _ _ _ h; exact eqv.injective h
        · intro τ hτ
          refine ⟨τ ∘ e, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩, ?_⟩
          ext u
          exact congrArg τ (e.apply_symm_apply u)
        · intro τ _
          have hfn : eqv τ ∘ e = τ := by
            ext x
            exact congrArg τ (e.symm_apply_apply x)
          have hg := gibbsPMF_congr e hardnessMu_pos (eqv τ)
          rw [hfn] at hg
          rw [hg]
      have hcheck_eq : ∀ bits : List Bool,
          gadgetCutCheck 3 buildDagGraph p bits =
            decide (decodeSpins H bits ∈ A_H) := by
        intro bits
        unfold gadgetCutCheck
        rw [graphCutCount_eq_cutSize hnd]
        have hproj : (fun v : {x // x ∈ p.1.vertices} =>
            (gadgetProjList 3 p.1 H bits).getD (p.1.vertices.idxOf v.1) false) =
            dagProj p.1.induced (decodeSpins H bits ∘ e) := by
          ext v; exact dagProjList_eq hnd bits v
        rw [hproj]
        simp only [A_H, Finset.mem_filter, Finset.mem_univ, true_and]
        have hiff : 997 * p.2 ≤
              1000 * cutSize p.1.induced (dagProj p.1.induced (decodeSpins H bits ∘ e)) ↔
            c < cutSize p.1.induced (dagProj p.1.induced (decodeSpins H bits ∘ e)) := by
          dsimp only [c]; omega
        exact decide_eq_decide.2 hiff
      have heval : Cslib.ProbComp.eval (M p) =
          ((Cslib.ProbComp.eval (S H)).map (decodeSpins H)).map
            (fun τ => decide (τ ∈ A_H)) := by
        simp only [M, Cslib.ProbComp.eval_map, PMF.map_comp]
        congr 1; funext bits; exact hcheck_eq bits
      change (1 / 2 : ℝ) ≤ (Cslib.ProbComp.eval (M p) true).toReal
      rw [heval]
      exact prob_map_event_ge _ _ A_H htv hgibbs_H
    · obtain ⟨⟨hnd, _, _⟩, _, _, hno⟩ := hp
      simp only [M, Cslib.ProbComp.eval_map, PMF.mem_support_map_iff] at hsupp
      rcases hsupp with ⟨bits, _, htrue⟩
      unfold gadgetCutCheck at htrue
      rw [graphCutCount_eq_cutSize hnd] at htrue
      have hle := cutSize_le_maxCutSize p.1.induced
        (fun v => (gadgetProjList 3 p.1 (buildDagGraph p.1) bits).getD
          (p.1.vertices.idxOf v.1) false)
      have hdec : 997 * p.2 ≤ 1000 * cutSize p.1.induced
          (fun v => (gadgetProjList 3 p.1 (buildDagGraph p.1) bits).getD
            (p.1.vertices.idxOf v.1) false) := of_decide_eq_true htrue
      omega
  refine Set.Subset.antisymm RP_subset_NP fun L hL => ?_
  have hred := gapCubicMaxCut_0997_npHard enc L hL
  exact (ofSet_mem_PromiseRP (enc := enc) (A := L)).1 (hred.mem_PromiseRP hRP)

end SamplingHardness

/-! ### Packaged headline statements: Theorem 3 and Corollary 5 (complexity part) -/

/-- **Theorem 3 (`thm:NPhard`, arXiv:2602.14915)**:
There exists a universal constant `μ > 1` (`μ = 2 ^ 3067`) such that on the class of quasi-line
graphs of maximum degree at most `8`:
1. Factor-`2` polynomial-time approximation of the antiferromagnetic Ising partition function
   `Z(H, μ)` implies `P = NP`.
2. Strict PPT sampling within total variation distance `1 / 4` of the Gibbs distribution
   `gibbsPMF H μ` implies `RP = NP`. -/
theorem theorem_3_quasiLine_hardness :
    ∃ (μ : ℝ) (hμ : 1 < μ),
      (∀ {α : Type} {enc : α ↪ List Bool} (A : Cslib.Complexity.Graph → ℚ),
        ComputableInPolyTime A Cslib.Complexity.encGraph encRat →
        (∀ H : Cslib.Complexity.Graph, H.vertices.Nodup → IsQuasiLine H.induced →
          (∀ v, H.induced.degree v ≤ 8) →
          (1 / 2 : ℝ) * isingPartition H.induced μ ≤ (A H : ℝ) ∧
            (A H : ℝ) ≤ 2 * isingPartition H.induced μ) →
        P enc = NP enc) ∧
      (∀ {α : Type} {enc : α ↪ List Bool}
        (S : Cslib.Complexity.Graph → Cslib.ProbComp (List Bool)),
        IsPPTOn Cslib.Complexity.encGraph encBits S →
        (∀ H : Cslib.Complexity.Graph, H.vertices.Nodup → IsQuasiLine H.induced →
          (∀ v, H.induced.degree v ≤ 8) →
          dist ((Cslib.ProbComp.eval (S H)).map (decodeSpins H))
            (gibbsPMF H.induced (zero_lt_one.trans hμ)) ≤ 1 / 4) →
        RP enc = NP enc) :=
  ⟨hardnessMu, one_lt_hardnessMu,
   fun A hA hAp => P_eq_NP_of_quasiLine_isingPartition_approx_two A hA hAp,
   fun S hS hStv => RP_eq_NP_of_quasiLine_gibbs_sampler S hS hStv⟩

/-- **Corollary 5 (complexity part, arXiv:2602.14915)**:
There exists a universal constant `μ > 1` (`μ = 2 ^ 3067`) such that on the class of subgraphs of
line graphs of maximum degree at most `6`:
1. Factor-`2` polynomial-time approximation of the antiferromagnetic Ising partition function
   `Z(H, μ)` implies `P = NP`.
2. Strict PPT sampling within total variation distance `1 / 4` of the Gibbs distribution
   `gibbsPMF H μ` implies `RP = NP`. -/
theorem corollary_5_lineSubgraph_hardness :
    ∃ (μ : ℝ) (hμ : 1 < μ),
      (∀ {α : Type} {enc : α ↪ List Bool} (A : Cslib.Complexity.Graph → ℚ),
        ComputableInPolyTime A Cslib.Complexity.encGraph encRat →
        (∀ H : Cslib.Complexity.Graph, H.vertices.Nodup →
          IsSubgraphOfLineGraphMaxDeg H.induced 6 →
          (1 / 2 : ℝ) * isingPartition H.induced μ ≤ (A H : ℝ) ∧
            (A H : ℝ) ≤ 2 * isingPartition H.induced μ) →
        P enc = NP enc) ∧
      (∀ {α : Type} {enc : α ↪ List Bool}
        (S : Cslib.Complexity.Graph → Cslib.ProbComp (List Bool)),
        IsPPTOn Cslib.Complexity.encGraph encBits S →
        (∀ H : Cslib.Complexity.Graph, H.vertices.Nodup →
          IsSubgraphOfLineGraphMaxDeg H.induced 6 →
          dist ((Cslib.ProbComp.eval (S H)).map (decodeSpins H))
            (gibbsPMF H.induced (zero_lt_one.trans hμ)) ≤ 1 / 4) →
        RP enc = NP enc) :=
  ⟨hardnessMu, one_lt_hardnessMu,
   fun A hA hAp => P_eq_NP_of_lineSubgraph_isingPartition_approx_two A hA hAp,
   fun S hS hStv => RP_eq_NP_of_lineSubgraph_gibbs_sampler S hS hStv⟩

end Papers.arxiv_2602_14915
