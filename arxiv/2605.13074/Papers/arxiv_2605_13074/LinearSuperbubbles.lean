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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.SCCLoopProg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Weak Superbubble Enumeration (`lem:linear-superbubbles`)

Formalizes Lemma `lem:linear-superbubbles` (`main.tex:704-707`): all weak superbubbles of a
directed graph `G = (V, E)` in CSR format (`Graph.encodeCSR`) can be computed without duplicates in
`O(|V| + |E|)` Word-RAM instructions by a single uniform, width-blind, rand-free
`Program .standard r`.

Composes:
1. Engine 2a (`kosarajuProg`): Kosaraju strongly connected component decomposition.
2. Engine 2b (`crossSCCProg`): cross-SCC weak superbubbles via the acyclic condensation DAG `D₀`.
3. Per-SCC loop (`sccLoopProg`): for each nontrivial SCC `C` (`|C| ≥ 2`), extracts `C`
   (`extractSCCProg`), finds a non-interior witness vertex `rLoc < |C|` (a boundary vertex for
   non-isolated SCCs, or Engine 3 `isolatedSCCWitnessProg` for isolated SCCs), and enumerates all
   intra-`C` weak superbubbles via Engine 2c (`sungProg`).

## Main definitions

* `Papers.«arxiv-2605.13074».weakSuperbubblesCoreProg`: `O(n + m)` Word-RAM subroutine taking a
  CSR graph `(offB, edgeB, n, m)` and returning `(outHdrB, totalCnt)` with all weak superbubbles
  stored consecutively as pairs starting at `outHdrB + 1`.
* `Papers.«arxiv-2605.13074».weakSuperbubblesListProg`: top-level `Unit → Memory.Prog ℕ` program
  reading `Graph.encodeCSR` from initial memory and outputting the flat list of weak superbubble
  pairs.
* `Papers.«arxiv-2605.13074».weakSuperbubblesWordBound`: linear word-width envelope
  `460 * G.n + 150 * G.m + 150`.

## Main results

* `Papers.«arxiv-2605.13074».weakSuperbubblesCoreProg_spec`,
  `Papers.«arxiv-2605.13074».weakSuperbubblesCoreProg_realizes`: functional soundness (`Nodup`,
  exact membership equivalence with `IsWeakSuperbubbleSimplified (toDigraph G)`), `ValidHistory`,
  linear cost, frontier bound, and `Basis.exact` realization.
* `Papers.«arxiv-2605.13074».exists_weakSuperbubbles_program` (**Lemma `lem:linear-superbubbles`**):
  existence of a uniform, width-blind, rand-free `Program .standard r` computing all weak
  superbubbles of any CSR directed graph `G` in `O(G.n + G.m)` instructions.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Top-level core weak-superbubble subroutine (`weakSuperbubblesCoreProg`) -/

/-- Core `O(n + m)` weak-superbubble enumeration subroutine for any CSR graph at `(offB, edgeB)`
with `n` vertices and `m` arcs. Allocates output buffer `outHdrB` (returning `(outHdrB, totalCnt)`
with all weak superbubbles stored consecutively as pairs at `outHdrB + 1`). -/
def weakSuperbubblesCoreProg : ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | ((offB, edgeB), (n, m)) => do
    let outHdrB ← Memory.allocDirty
      (n + n + n + n + n + n + n + n + n + n + n + n + n + n + n + m + m + m + 3)
    let outB := outHdrB + 1
    let kosBase := outB + n + n + n + n
    let compVertsB := kosBase + n
    let compOfB := kosBase + n + n + n + n + n + n
    let compOffB := kosBase + n + n + n + n + n + n + n
    let revOffB := kosBase + n + n + n + n + n + n + n + n + 1
    let revEdgeB := kosBase + n + n + n + n + n + n + n + n + n + 2
    let locIdB := kosBase + n + n + n + n + n + n + n + n + n + n + m + m + m + 2
    let numC ← kosarajuProg (((offB, edgeB), (n, m)), kosBase)
    let outCnt0 ← crossSCCProg (((offB, edgeB), (compOfB, compOffB)), (outB, n, m))
    let (_, totalCnt) ← sccLoopProg
      (((((offB, edgeB), (revOffB, revEdgeB)),
        ((compOfB, compOffB), (compVertsB, locIdB, outB)))), (numC, outCnt0))
    pure (outHdrB, totalCnt)

/-- Realization precondition for `weakSuperbubblesCoreProg`. -/
@[expose] def weakSuperbubblesCoreSafe (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let ((offB, edgeB), (n, m)) := d
  ∃ G : Graph, G.n = n ∧ G.m = m ∧
    offB + n + 1 ≤ s.frontier ∧ edgeB + m ≤ s.frontier ∧
    Memory.WellFormed w s ∧
    Fits w (s.frontier + 450 * n + 145 * m + 140) ∧
    CSRAt G.adj offB edgeB s.mem

private theorem weakSuperbubblesCore_internal (G : Graph) {w offB edgeB : ℕ} {s : Memory.State}
    (hfr_o : offB + G.n + 1 ≤ s.frontier) (hfr_e : edgeB + G.m ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hfit : Fits w (s.frontier + 450 * G.n + 145 * G.m + 140))
    (hcsr : CSRAt G.adj offB edgeB s.mem) :
    let n := G.n; let m := G.m
    let outHdrB := s.frontier
    let outB := outHdrB + 1
    let kosBase := outB + n + n + n + n
    let compVertsB := kosBase + n
    let compOfB := kosBase + n + n + n + n + n + n
    let compOffB := kosBase + n + n + n + n + n + n + n
    let revOffB := kosBase + n + n + n + n + n + n + n + n + 1
    let revEdgeB := kosBase + n + n + n + n + n + n + n + n + n + 2
    let locIdB := kosBase + n + n + n + n + n + n + n + n + n + n + m + m + m + 2
    let allocSz := n + n + n + n + n + n + n + n + n + n + n + n + n + n + n + m + m + m + 3
    let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
    let p1 := kosarajuProg (((offB, edgeB), (n, m)), kosBase)
    let numC := (Memory.spec 0).clientResult s0 p1
    let s1 := (Memory.spec 0).clientState s0 p1
    let p2 := crossSCCProg (((offB, edgeB), (compOfB, compOffB)), (outB, n, m))
    let outCnt0 := (Memory.spec 0).clientResult s1 p2
    let s2 := (Memory.spec 0).clientState s1 p2
    let env : SCCLoopEnv :=
      (((offB, edgeB), (revOffB, revEdgeB)), ((compOfB, compOffB), (compVertsB, locIdB, outB)))
    let prog := weakSuperbubblesCoreProg ((offB, edgeB), (n, m))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    (offB + n + 1 ≤ kosBase ∧ edgeB + m ≤ kosBase ∧
      Fits w (kosBase + kosarajuSpace n m + m + 4) ∧
      kosBase + kosarajuSpace n m ≤ s0.frontier ∧
      ∃ G' : Graph, G'.n = n ∧ G'.m = m ∧ CSRAt G'.adj offB edgeB s0.mem) ∧
    (offB + n + 1 ≤ s1.frontier ∧ edgeB + m ≤ s1.frontier ∧
      compOfB + n ≤ s1.frontier ∧ compOffB + n + 1 ≤ s1.frontier ∧ outB + 2 * n ≤ s1.frontier ∧
      Fits w (s1.frontier + 17 * n + 4 * m + 40) ∧
      ∃ G' : Graph, G'.n = n ∧ G'.m = m ∧ CSRAt G'.adj offB edgeB s1.mem ∧
        (∀ v : Fin G'.n, s1.mem (compOfB + v.val) = indexComponents (kosarajuComps G') v) ∧
        (∀ c ≤ (kosarajuComps G').length,
          s1.mem (compOffB + c) = compPrefixLen (kosarajuComps G') c)) ∧
    iterationSafe sccLoopStep sccLoopStepSafe w env numC (0, outCnt0) s2 ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 1170 * n + 490 * m + 150 ∧
    res.1 = outHdrB ∧
    s.frontier + 15 * n + 3 * m + 3 ≤ t.frontier ∧
    t.frontier ≤ s.frontier + 267 * n + 73 * m + 36 ∧
    (∃ outL : List (Fin G.n × Fin G.n),
      outL.Nodup ∧ outL.length ≤ 2 * G.n ∧
      res.2 = outL.length ∧
      PairsAt outL (outHdrB + 1) t.mem ∧
      ∀ u v : Fin G.n, (u, v) ∈ outL ↔ IsWeakSuperbubbleSimplified (toDigraph G) u v) ∧
    (∀ a < s.frontier, t.mem a = s.mem a) := by
  dsimp only
  let n := G.n; let m := G.m
  have hG_m : csrOffset G.adj G.n = G.m := rfl
  let outHdrB := s.frontier
  let outB := outHdrB + 1
  let kosBase := outB + n + n + n + n
  let compVertsB := kosBase + n
  let compOfB := kosBase + n + n + n + n + n + n
  let compOffB := kosBase + n + n + n + n + n + n + n
  let revOffB := kosBase + n + n + n + n + n + n + n + n + 1
  let revEdgeB := kosBase + n + n + n + n + n + n + n + n + n + 2
  let locIdB := kosBase + n + n + n + n + n + n + n + n + n + n + m + m + m + 2
  let allocSz := n + n + n + n + n + n + n + n + n + n + n + n + n + n + n + m + m + m + 3
  -- Step 0: allocDirty
  have hv0 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.allocDirty allocSz)) :=
    validHistory_allocDirty (hfit.of_le (by dsimp only [allocSz, n, m]; omega))
  let s0 : Memory.State := { mem := s.mem, frontier := s.frontier + allocSz }
  have hs0_eq : (Memory.spec 0).clientState s (Memory.allocDirty allocSz) = s0 :=
    clientState_allocDirty 0 s _
  have hwf0 : Memory.WellFormed w s0 := hs0_eq ▸ wellFormed_clientState hwf hv0
  have hs0_fr : s0.frontier = outHdrB + 15 * n + 3 * m + 3 := by
    dsimp only [s0, allocSz, outHdrB, n, m]; omega
  -- Step 1: kosarajuProg
  have h1 := kosarajuProg_spec G (w := w) (offB := offB) (edgeB := edgeB) (base := kosBase)
    (by dsimp only [kosBase, outB, outHdrB, n]; omega)
    (by dsimp only [kosBase, outB, outHdrB, n]; omega)
    (hfit.of_le (by simp only [kosarajuSpace_eq, kosBase, outB, outHdrB, n]; omega)) hwf0
    (by rw [hs0_fr]; simp only [kosarajuSpace_eq, kosBase, outB, outHdrB, n, m]; omega) hcsr
  let p1 := kosarajuProg (((offB, edgeB), (n, m)), kosBase)
  let numC := (Memory.spec 0).clientResult s0 p1
  let s1 := (Memory.spec 0).clientState s0 p1
  have hnumC_eq : numC = (kosarajuComps G).length := h1.2.2.1
  have hs1_fr : s1.frontier = outHdrB + 15 * n + 3 * m + 3 := by rw [h1.2.2.2.1, hs0_fr]
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf0 h1.1
  have hs1_lt_kos : ∀ a < kosBase, s1.mem a = s.mem a := fun a ha =>
    h1.2.2.2.2.2.2.2.2 a (Or.inl ha)
  have hcsr1 : CSRAt G.adj offB edgeB s1.mem :=
    csrAt_of_eqOn hcsr le_rfl
      (fun a _ ha2 => hs1_lt_kos a (by dsimp only [kosBase, outB, outHdrB, n]; omega))
      (fun a _ ha2 => hs1_lt_kos a (by dsimp only [kosBase, outB, outHdrB, n]; omega))
  have hco1 : ∀ v : Fin G.n, s1.mem (compOfB + v.val) = indexComponents (kosarajuComps G) v :=
    fun v => by
      have ha : compOfB + v.val = kCompOfB kosBase n + v.val := by
        simp only [kCompOfB_eq, compOfB]; omega
      rw [ha]; exact h1.2.2.2.2.2.1 v
  have hcf1 : ∀ c ≤ (kosarajuComps G).length,
      s1.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c := fun c hc => by
    have ha : compOffB + c = kCompOffB kosBase n + c := by
      simp only [kCompOffB_eq, compOffB]; omega
    rw [ha]; exact h1.2.2.2.2.2.2.1 c hc
  have hcv1 : FinAt (kosarajuComps G).flatten compVertsB s1.mem := fun q hq => by
    have ha : compVertsB + q = kCompVertsB kosBase n + q := rfl
    rw [ha]; exact h1.2.2.2.2.2.2.2.1 q hq
  have hrcsr1 : CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB s1.mem := by
    have hro : revOffB = kRevOffB kosBase n := by simp only [kRevOffB_eq, revOffB]; omega
    have hre : revEdgeB = kRevEdgeB kosBase n := by simp only [kRevEdgeB_eq, revEdgeB]; omega
    rw [hro, hre]; exact h1.2.2.2.2.1
  -- Step 2: crossSCCProg
  have h2 := crossSCCProg_spec G (w := w) (offB := offB) (edgeB := edgeB)
    (compOfB := compOfB) (compOffB := compOffB) (outB := outB) hwf1
    (by rw [hs1_fr]; dsimp only [outHdrB, n, m]; omega)
    (by rw [hs1_fr]; dsimp only [outHdrB, n, m]; omega)
    (by rw [hs1_fr]; dsimp only [compOfB, kosBase, outB, outHdrB, n, m]; omega)
    (by rw [hs1_fr]; dsimp only [compOffB, kosBase, outB, outHdrB, n, m]; omega)
    (by rw [hs1_fr]; dsimp only [outB, outHdrB, n, m]; omega)
    (hfit.of_le (by rw [hs1_fr]; dsimp only [outHdrB, n, m]; omega)) hcsr1 hco1 hcf1
  let p2 := crossSCCProg (((offB, edgeB), (compOfB, compOffB)), (outB, n, m))
  let outCnt0 := (Memory.spec 0).clientResult s1 p2
  let s2 := (Memory.spec 0).clientState s1 p2
  have hout0_eq : outCnt0 = (crossWeakSuperbubbles G).length := h2.2.2.1
  have hs2_fr : s2.frontier = outHdrB + 32 * n + 6 * m + 36 := by
    rw [h2.2.2.2.1, hs1_fr]; dsimp only [outHdrB, n, m]; omega
  have hwf2 : Memory.WellFormed w s2 := wellFormed_clientState hwf1 h2.1
  have hs2_out : ∀ a < s1.frontier, (a < outB ∨ outB + 2 * n ≤ a) → s2.mem a = s1.mem a :=
    h2.2.2.2.2.2
  have hrev_m : csrOffset (transposeAdj G.adj (List.finRange G.n)) G.n = G.m := by
    rw [show transposeAdj G.adj (List.finRange G.n) = adjFromPairs G.n (revPairs G) from
      (adjFromPairs_revPairs G).symm, csrOffset_adjFromPairs_full, length_revPairs]; rfl
  have hcsr2 : CSRAt G.adj offB edgeB s2.mem :=
    csrAt_of_eqOn hcsr1 le_rfl
      (fun a _ ha2 => hs2_out a (by rw [hs1_fr]; dsimp only [outHdrB, n, m]; omega)
        (Or.inl (by dsimp only [outB, outHdrB]; omega)))
      (fun a _ ha2 => hs2_out a (by rw [hs1_fr]; dsimp only [outHdrB, n, m]; omega)
        (Or.inl (by dsimp only [outB, outHdrB]; omega)))
  have hrcsr2 : CSRAt (transposeAdj G.adj (List.finRange G.n)) revOffB revEdgeB s2.mem :=
    csrAt_of_eqOn hrcsr1 (le_of_eq hrev_m)
      (fun a _ ha2 => hs2_out a
        (by rw [hs1_fr]; dsimp only [revOffB, kosBase, outB, outHdrB, n, m]; omega)
        (Or.inr (by dsimp only [revOffB, kosBase, outB, n]; omega)))
      (fun a _ ha2 => hs2_out a
        (by rw [hs1_fr]; dsimp only [revEdgeB, kosBase, outB, outHdrB, n, m]; omega)
        (Or.inr (by dsimp only [revEdgeB, kosBase, outB, n]; omega)))
  have hco2 : ∀ v : Fin G.n, s2.mem (compOfB + v.val) = indexComponents (kosarajuComps G) v :=
    fun v => (hs2_out _ (by
      have := v.isLt; rw [hs1_fr]; dsimp only [compOfB, kosBase, outB, outHdrB, n, m]; omega)
      (Or.inr (by dsimp only [compOfB, kosBase, outB, n]; omega))).trans (hco1 v)
  have hcf2 : ∀ c ≤ (kosarajuComps G).length,
      s2.mem (compOffB + c) = compPrefixLen (kosarajuComps G) c := fun c hc => by
    have hcl : (kosarajuComps G).length ≤ G.n := by
      have hcond := isSCCCondensation_kosarajuComps G
      have hfl : (kosarajuComps G).flatten.length = G.n := by
        simpa [Fintype.card_fin] using hcond.length_flatten_eq_card
      have h1 : ∀ ls : List (List (Fin G.n)),
          (∀ x ∈ ls, x ≠ []) → ls.length ≤ ls.flatten.length := by
        intro ls; induction ls with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hx; simp only [List.length_cons, List.flatten_cons, List.length_append]
          have := List.length_pos_of_ne_nil (hx x List.mem_cons_self)
          have := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)); omega
      have := h1 (kosarajuComps G) hcond.ne_nil; omega
    exact (hs2_out _ (by rw [hs1_fr]; dsimp only [compOffB, kosBase, outB, outHdrB, n, m]; omega)
      (Or.inr (by dsimp only [compOffB, kosBase, outB, n]; omega))).trans (hcf1 c hc)
  have hcv2 : FinAt (kosarajuComps G).flatten compVertsB s2.mem := fun q hq => by
    have hfl : (kosarajuComps G).flatten.length = G.n := by
      simpa [Fintype.card_fin] using (isSCCCondensation_kosarajuComps G).length_flatten_eq_card
    exact (hs2_out _ (by rw [hs1_fr]; dsimp only [compVertsB, kosBase, outB, outHdrB, n, m]; omega)
      (Or.inr (by dsimp only [compVertsB, kosBase, outB, n]; omega))).trans (hcv1 q hq)
  -- Step 3: sccLoopProg
  let env : SCCLoopEnv :=
    (((offB, edgeB), (revOffB, revEdgeB)), ((compOfB, compOffB), (compVertsB, locIdB, outB)))
  have h3 := sccLoop_spec G (locIdB := locIdB) hwf2
    (by dsimp only [outB, outHdrB]; omega)
    (by dsimp only [outB, outHdrB]; omega)
    (by dsimp only [revOffB, locIdB, n, m]; omega)
    (by dsimp only [revEdgeB, locIdB, n, m]; omega)
    (by dsimp only [compOfB, locIdB, n, m]; omega)
    (by dsimp only [compOffB, locIdB, n, m]; omega)
    (by dsimp only [compVertsB, locIdB, n, m]; omega)
    (by dsimp only [locIdB, kosBase, outB, n, m]; omega)
    (by dsimp only [revOffB, kosBase, outB, n]; omega)
    (by dsimp only [revEdgeB, kosBase, outB, n]; omega)
    (by dsimp only [compOfB, kosBase, outB, n]; omega)
    (by dsimp only [compOffB, kosBase, outB, n]; omega)
    (by dsimp only [compVertsB, kosBase, outB, n]; omega)
    (by rw [hs2_fr]; dsimp only [locIdB, kosBase, outB, outHdrB, n, m]; omega)
    (hfit.of_le (by rw [hs2_fr]; dsimp only [outHdrB, n, m]; omega))
    hcsr2 hrcsr2 hco2 hcf2 hcv2 h2.2.2.2.2.1
  let p3 := sccLoopProg (env, (numC, outCnt0))
  have hp3_rw : p3 = sccLoopProg (env, ((kosarajuComps G).length,
      (crossWeakSuperbubbles G).length)) := by dsimp only [p3]; rw [hnumC_eq, hout0_eq]
  have hres_all : (Memory.spec 0).clientResult s
      (weakSuperbubblesCoreProg ((offB, edgeB), (n, m))) =
      (outHdrB, ((Memory.spec 0).clientResult s2 p3).2) := by
    unfold weakSuperbubblesCoreProg
    rw [clientResult_bind, clientResult_allocDirty, hs0_eq,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s (weakSuperbubblesCoreProg ((offB, edgeB), (n, m))) =
      (Memory.spec 0).clientState s2 p3 := by
    unfold weakSuperbubblesCoreProg
    rw [clientState_bind, clientResult_allocDirty, hs0_eq,
      clientState_bind, clientState_bind, clientState_bind, clientState_pure]
  have h3_fr1 : s2.frontier ≤ ((Memory.spec 0).clientState s2 p3).frontier := by
    rw [hp3_rw]; exact h3.2.2.2.1
  have h3_fr2 : ((Memory.spec 0).clientState s2 p3).frontier ≤
      s2.frontier + 235 * G.n + 67 * G.m := by
    rw [hp3_rw]; exact h3.2.2.2.2.1
  refine ⟨⟨by omega,
      by omega,
      hfit.of_le (by simp only [kosarajuSpace_eq]; omega),
      by simp only [kosarajuSpace_eq]; omega,
      ⟨G, rfl, rfl, hcsr⟩⟩,
    ⟨by rw [hs1_fr]; dsimp only [outHdrB, n, m]; omega,
      by rw [hs1_fr]; dsimp only [outHdrB, n, m]; omega,
      by rw [hs1_fr]; dsimp only [compOfB, kosBase, outB, outHdrB, n, m]; omega,
      by rw [hs1_fr]; dsimp only [compOffB, kosBase, outB, outHdrB, n, m]; omega,
      by rw [hs1_fr]; dsimp only [outB, outHdrB, n, m]; omega,
      hfit.of_le (by rw [hs1_fr]; dsimp only [outHdrB, n, m]; omega),
      ⟨G, rfl, rfl, hcsr1, hco1, hcf1⟩⟩,
    by change iterationSafe sccLoopStep sccLoopStepSafe w env numC (0, outCnt0) s2
       rw [hnumC_eq, hout0_eq]; exact h3.1,
    ?_, ?_,
    by rw [hres_all],
    by rw [hst_all]; rw [hs2_fr] at h3_fr1; dsimp only [outHdrB, n, m] at h3_fr1; omega,
    by rw [hst_all]; rw [hs2_fr] at h3_fr2; dsimp only [outHdrB, n, m] at h3_fr2; omega,
    ?_,
    fun a ha => by
      rw [hst_all, hp3_rw, h3.2.2.2.2.2.2 a (by dsimp only [outB, outHdrB]; omega),
        hs2_out a (by rw [hs1_fr]; dsimp only [outHdrB, n, m]; omega)
          (Or.inl (by dsimp only [outB, outHdrB]; omega)),
        hs1_lt_kos a (by dsimp only [kosBase, outB, outHdrB, n]; omega)]⟩
  · unfold weakSuperbubblesCoreProg
    refine validHistory_bind_step hv0 ?_
    rw [clientResult_allocDirty, hs0_eq]
    refine validHistory_bind_step h1.1 (validHistory_bind_step h2.1 ?_)
    have hv3 : (Memory.spec w).ValidHistory s2 ((Memory.spec w).clientHistory s2 p3) := by
      rw [hp3_rw]; exact h3.2.1
    exact validHistory_bind_step hv3 (validHistory_pure _ _ _)
  · unfold weakSuperbubblesCoreProg
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty, hs0_eq,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
    change 1 + (memoryCost p1 s0 + (memoryCost p2 s1 + (memoryCost p3 s2 + 0))) ≤ _
    have mc1 : memoryCost p1 s0 ≤ 72 * n + 35 * m + 2 := h1.2.1
    have mc2 : memoryCost p2 s1 ≤ 77 * n + 35 * m + 140 := h2.2.1
    have mc3 : memoryCost p3 s2 ≤ 1016 * n + 416 * m := by rw [hp3_rw]; exact h3.2.2.1
    omega
  · obtain ⟨outL, hnd_o, hlen_o, hres_o, hp_o, hmem_o⟩ := h3.2.2.2.2.2.1
    exact ⟨outL, hnd_o, hlen_o, by rw [hres_all, hp3_rw]; exact hres_o,
      by rw [hst_all, hp3_rw]; exact hp_o, hmem_o⟩

/-- Exact-basis realization certificate for `weakSuperbubblesCoreProg` with zero absorbed work. -/
theorem weakSuperbubblesCoreProg_realizes :
    Realizes .exact weakSuperbubblesCoreProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) weakSuperbubblesCoreSafe (fun _ _ => 0) := by
  unfold weakSuperbubblesCoreProg
  realize [kosarajuProg_realizes, crossSCCProg_realizes, sccLoopProg_realizes]
  all_goals (
    rcases d with ⟨⟨offB, edgeB⟩, ⟨n, m⟩⟩
    dsimp only [weakSuperbubblesCoreSafe] at h ⊢
    obtain ⟨G, rfl, rfl, hfo, hfe, hwf, hfit, hcsr⟩ := h
    first
    | exact hfit.of_le (by omega)
    | (have hi := weakSuperbubblesCore_internal G hfo hfe hwf hfit hcsr
       first
       | exact hi.1.1
       | exact hi.1.2.1
       | exact hi.1.2.2.1
       | exact hi.1.2.2.2.1
       | exact hi.1.2.2.2.2
       | exact hi.2.1.1
       | exact hi.2.1.2.1
       | exact hi.2.1.2.2.1
       | exact hi.2.1.2.2.2.1
       | exact hi.2.1.2.2.2.2.1
       | exact hi.2.1.2.2.2.2.2.1
       | exact hi.2.1.2.2.2.2.2.2
       | exact hi.2.2.1))

/-- Full specification of `weakSuperbubblesCoreProg`. -/
theorem weakSuperbubblesCoreProg_spec (G : Graph) {w offB edgeB : ℕ} {s : Memory.State}
    (hfr_o : offB + G.n + 1 ≤ s.frontier) (hfr_e : edgeB + G.m ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hfit : Fits w (s.frontier + 450 * G.n + 145 * G.m + 140))
    (hcsr : CSRAt G.adj offB edgeB s.mem) :
    let prog := weakSuperbubblesCoreProg ((offB, edgeB), (G.n, G.m))
    let res := (Memory.spec 0).clientResult s prog
    let t := (Memory.spec 0).clientState s prog
    weakSuperbubblesCoreSafe w ((offB, edgeB), (G.n, G.m)) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 1170 * G.n + 490 * G.m + 150 ∧
    res.1 = s.frontier ∧
    s.frontier + 15 * G.n + 3 * G.m + 3 ≤ t.frontier ∧
    t.frontier ≤ s.frontier + 267 * G.n + 73 * G.m + 36 ∧
    (∃ outL : List (Fin G.n × Fin G.n),
      outL.Nodup ∧ outL.length ≤ 2 * G.n ∧
      res.2 = outL.length ∧
      PairsAt outL (s.frontier + 1) t.mem ∧
      ∀ u v : Fin G.n, (u, v) ∈ outL ↔ IsWeakSuperbubbleSimplified (toDigraph G) u v) ∧
    (∀ a < s.frontier, t.mem a = s.mem a) := by
  have hi := weakSuperbubblesCore_internal G hfr_o hfr_e hwf hfit hcsr
  exact ⟨⟨G, rfl, rfl, hfr_o, hfr_e, hwf, hfit, hcsr⟩,
    hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1,
    hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2⟩

/-! ### Top-level list program (`weakSuperbubblesListProg`) & Lemma `lem:linear-superbubbles` -/

/-- Linear word-width envelope for `weakSuperbubblesListProg` on a CSR graph `G`. -/
@[expose] def weakSuperbubblesWordBound (G : Graph) : ℕ :=
  460 * G.n + 150 * G.m + 150

/-- Top-level `Unit → Memory.Prog ℕ` program computing all weak superbubbles of the input CSR graph
`G.encodeCSR` and returning the output list header address `outHdrB`. -/
def weakSuperbubblesListProg : Unit → Memory.Prog ℕ
  | () => do
    let n ← Memory.read 1
    let m ← Memory.read 2
    let (outHdrB, cnt) ← weakSuperbubblesCoreProg ((3, 3 + n + 1), (n, m))
    Memory.write outHdrB (cnt + cnt)
    pure outHdrB

/-- Flat word-list encoding `[u₁, v₁, u₂, v₂, …]` of a list of vertex pairs. -/
@[expose] def encodePairs {n : ℕ} (pairs : List (Fin n × Fin n)) : List ℕ :=
  pairs.flatMap fun p => [p.1.val, p.2.val]

private theorem outputList_of_pairsAt {n : ℕ} (pairs : List (Fin n × Fin n)) {outHdrB : ℕ}
    {mem : ℕ → ℕ} (hlen : mem outHdrB = 2 * pairs.length)
    (hp : PairsAt pairs (outHdrB + 1) mem) :
    outputList mem outHdrB = encodePairs pairs := by
  have helen_gen : ∀ l : List (Fin n × Fin n), (encodePairs l).length = 2 * l.length := by
    intro l; unfold encodePairs; induction l with
    | nil => simp
    | cons _ _ ih => simp; omega
  have helen : (encodePairs pairs).length = 2 * pairs.length := helen_gen pairs
  rw [outputList_eq_iff]
  refine ⟨by rw [hlen, helen], fun i => ?_⟩
  change mem (outHdrB + 1 + i.val) = (encodePairs pairs)[i.val]
  have hi_lt : i.val < 2 * pairs.length := by rw [← helen]; exact i.isLt
  have hk_lt : i.val / 2 < pairs.length := by omega
  have hget : ∀ (l : List (Fin n × Fin n)) (j : ℕ) (hj : j < (encodePairs l).length),
      (encodePairs l)[j]'hj =
        if j % 2 = 0 then (l[j / 2]'(by have := helen_gen l; omega)).1.val
        else (l[j / 2]'(by have := helen_gen l; omega)).2.val := by
    intro l
    induction l with
    | nil => intro j hj; simp [encodePairs] at hj
    | cons p ps ih =>
      intro j hj
      match j with
      | 0 => simp [encodePairs]
      | 1 => simp [encodePairs]
      | j' + 2 =>
        have hj' : j' < (encodePairs ps).length := by
          have h1 := helen_gen (p :: ps); have h2 := helen_gen ps
          simp only [List.length_cons] at h1; omega
        have hrec := ih j' hj'
        simp only [encodePairs, List.flatMap_cons, List.cons_append, List.nil_append,
          List.getElem_cons_succ] at hrec ⊢
        rw [hrec]
        have hmod : (j' + 2) % 2 = j' % 2 := by omega
        have hdiv : (j' + 2) / 2 = j' / 2 + 1 := by omega
        simp only [hmod, hdiv, List.getElem_cons_succ]
  rw [hget pairs i.val i.isLt]
  have hpk := hp (i.val / 2) hk_lt
  split_ifs with hmod
  · have ha : outHdrB + 1 + i.val = outHdrB + 1 + i.val / 2 + i.val / 2 := by omega
    rw [ha]; exact hpk.1
  · have ha : outHdrB + 1 + i.val = outHdrB + 1 + i.val / 2 + i.val / 2 + 1 := by omega
    rw [ha]; exact hpk.2

private theorem init_encodeCSR_props (G : Graph) :
    let s0 := Memory.State.init G.encodeCSR
    s0.frontier = G.n + G.m + 4 ∧
    s0.mem 1 = G.n ∧ s0.mem 2 = G.m ∧
    CSRAt G.adj 3 (3 + G.n + 1) s0.mem := by
  have hlen : G.encodeCSR.length = G.n + G.m + 3 := by
    simp only [Graph.encodeCSR, List.length_cons, List.length_append, List.length_map,
      List.length_range]
    have harcs : ((List.finRange G.n).flatMap fun u => (G.adj u).map Fin.val).length = G.m := by
      have h1 : ∀ u, (((List.finRange G.n).take u).flatMap fun v => (G.adj v).map Fin.val).length =
          csrOffset G.adj u := fun u => by simp [csrOffset, List.length_flatMap]
      have h2 := h1 G.n; rw [List.take_of_length_le (by simp)] at h2; exact h2
    rw [harcs]; omega
  refine ⟨by simp [Memory.State.init, hlen],
    by simp [Memory.State.init, Data.init, Graph.encodeCSR],
    by simp [Memory.State.init, Data.init, Graph.encodeCSR], ?_⟩
  have hmem_eq : (Memory.State.init G.encodeCSR).mem = (Data.init G.encodeCSR : Data 28).mem := rfl
  rw [hmem_eq]
  simpa [kOffAddr, kEdgeAddr] using G.csrAt_init

theorem weakSuperbubblesListProg_realizes :
    Realizes .exact weakSuperbubblesListProg
      (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        ∃ G : Graph, s = Memory.State.init G.encodeCSR ∧ Fits w (weakSuperbubblesWordBound G))
      (fun _ _ => 0) := by
  unfold weakSuperbubblesListProg
  realize [weakSuperbubblesCoreProg_realizes]
  all_goals (
    obtain ⟨G, rfl, hfit⟩ := h
    obtain ⟨hfr0, hm1, hm2, hcsr0⟩ := init_encodeCSR_props G
    have hwf0 : Memory.WellFormed w (Memory.State.init G.encodeCSR) :=
      Memory.wellFormed_init
        (Graph.inputFits_encodeCSR G
          (hfit.of_le (by dsimp [weakSuperbubblesWordBound, Graph.wordBound]; omega)))
        (hfit.of_le (by
          have : G.encodeCSR.length + 1 = (Memory.State.init G.encodeCSR).frontier := rfl
          rw [hfr0] at this; dsimp [weakSuperbubblesWordBound]; omega))
    have hcore := weakSuperbubblesCoreProg_spec G (w := w) (offB := 3) (edgeB := 3 + G.n + 1)
      (by rw [hfr0]; omega) (by rw [hfr0]; omega) hwf0
      (hfit.of_le (by rw [hfr0]; dsimp [weakSuperbubblesWordBound]; omega)) hcsr0
    first
    | exact hfit.of_le (by dsimp [weakSuperbubblesWordBound]; omega)
    | (rw [hm1, hm2]; exact hfit.of_le (by dsimp [weakSuperbubblesWordBound]; omega))
    | (rw [hm1, hm2]; exact hcore.1))

/-- **Lemma `lem:linear-superbubbles` (`main.tex:704-707`):**
There exists a uniform, width-blind, rand-free standard-basis Word-RAM program that, given any
directed graph `G = (V, E)` in CSR format (`G.encodeCSR`), outputs a duplicate-free list of
precisely all weak superbubbles of `toDigraph G` in `O(|V| + |E|)` instructions. -/
theorem exists_weakSuperbubbles_program :
    ∃ r C : ℕ, 0 < C ∧ ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ (G : Graph) (w : ℕ),
        Fits w (weakSuperbubblesWordBound G) →
        ∃ (pairs : List (Fin G.n × Fin G.n)) (steps : ℕ),
          pairs.Nodup ∧
          (∀ s t : Fin G.n,
            (s, t) ∈ pairs ↔ IsWeakSuperbubbleSimplified (toDigraph G) s t) ∧
          ExecutesList w prog (State.init G.encodeCSR) (encodePairs pairs) steps ∧
          steps ≤ C * (G.n + G.m + 1) := by
  obtain ⟨r, C₀, hC₀, prog, hnw, hrf, hprog⟩ :=
    exists_standard_list_program weakSuperbubblesListProg_realizes
  refine ⟨r, 1180 * C₀, by omega, prog, hnw, hrf, ?_⟩
  intro G w hfit
  obtain ⟨hfr0, hm1, hm2, hcsr0⟩ := init_encodeCSR_props G
  have hin : InputFits w G.encodeCSR := Graph.inputFits_encodeCSR G
    (hfit.of_le (by dsimp [weakSuperbubblesWordBound, Graph.wordBound]; omega))
  have hwf0 : Memory.WellFormed w (Memory.State.init G.encodeCSR) :=
    Memory.wellFormed_init hin (hfit.of_le (by
      have : G.encodeCSR.length + 1 = (Memory.State.init G.encodeCSR).frontier := rfl
      rw [hfr0] at this; dsimp [weakSuperbubblesWordBound]; omega))
  have hcore := weakSuperbubblesCoreProg_spec G (w := w) (offB := 3) (edgeB := 3 + G.n + 1)
    (by rw [hfr0]; omega) (by rw [hfr0]; omega) hwf0
    (hfit.of_le (by rw [hfr0]; dsimp [weakSuperbubblesWordBound]; omega)) hcsr0
  obtain ⟨outL, hnd_o, hlen_o, hres_o, hp_o, hmem_o⟩ := hcore.2.2.2.2.2.2.1
  set s0 := Memory.State.init G.encodeCSR
  set pC := weakSuperbubblesCoreProg ((3, 3 + G.n + 1), (G.n, G.m))
  set rC := (Memory.spec 0).clientResult s0 pC
  set sC := (Memory.spec 0).clientState s0 pC
  have hres_all : (Memory.spec 0).clientResult s0 (weakSuperbubblesListProg ()) = s0.frontier := by
    unfold weakSuperbubblesListProg
    rw [clientResult_bind_read, hm1, clientResult_bind_read, hm2, clientResult_bind,
      clientResult_bind_write, clientResult_pure]
    exact hcore.2.2.2.1
  have hst_all : (Memory.spec 0).clientState s0 (weakSuperbubblesListProg ()) =
      ⟨Function.update sC.mem s0.frontier (2 * outL.length), sC.frontier⟩ := by
    unfold weakSuperbubblesListProg
    rw [clientState_bind_read, hm1, clientState_bind_read, hm2, clientState_bind,
      clientState_bind_write, clientState_pure]
    have h1 : rC.1 = s0.frontier := hcore.2.2.2.1
    have h2 : rC.2 + rC.2 = 2 * outL.length := by rw [hres_o]; omega
    rw [h1, h2]
  have hvh_all : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (weakSuperbubblesListProg ())) := by
    unfold weakSuperbubblesListProg
    refine validHistory_read_bind (by rw [hfr0]; omega) ?_; rw [hm1]
    refine validHistory_read_bind (by rw [hfr0]; omega) ?_; rw [hm2]
    refine validHistory_bind_step hcore.2.1 ?_
    change (Memory.spec w).ValidHistory sC ((Memory.spec w).clientHistory sC
      (Memory.write rC.1 (rC.2 + rC.2) >>= fun _ => pure rC.1))
    have h1 : rC.1 = s0.frontier := hcore.2.2.2.1
    have h2 : rC.2 + rC.2 = 2 * outL.length := by rw [hres_o]; omega
    have hsC_fr : s0.frontier + 15 * G.n + 3 * G.m + 3 ≤ sC.frontier := hcore.2.2.2.2.1
    rw [h1, h2]
    exact validHistory_write_bind (by omega)
      (hfit.of_le (by dsimp [weakSuperbubblesWordBound]; omega)) (validHistory_pure _ _ _)
  have hmc_all : memoryCost (weakSuperbubblesListProg ()) s0 ≤ 1170 * G.n + 490 * G.m + 153 := by
    unfold weakSuperbubblesListProg
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hm1,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hm2,
      memoryCost_bind', memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
    change 1 + (1 + (memoryCost pC s0 + (1 + 0))) ≤ _
    have := hcore.2.2.1; omega
  have hout : outputList ((Memory.spec 0).clientState s0 (weakSuperbubblesListProg ())).mem
      ((Memory.spec 0).clientResult s0 (weakSuperbubblesListProg ())) = encodePairs outL := by
    rw [hres_all, hst_all]
    refine outputList_of_pairsAt outL (by dsimp only; rw [Function.update_self]) fun q hq => ?_
    dsimp only
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hp_o q hq
  have helen : (encodePairs outL).length = 2 * outL.length := by
    unfold encodePairs; induction outL with
    | nil => simp
    | cons _ _ ih => simp; omega
  obtain ⟨steps, hexec, hbound⟩ := hprog w G.encodeCSR (encodePairs outL)
    (hfit.of_le (by have : G.encodeCSR.length + 1 = s0.frontier := rfl; rw [hfr0] at this
                    dsimp [weakSuperbubblesWordBound]; omega))
    hin ⟨G, rfl, hfit⟩ hvh_all hout
    (by rw [hres_all, helen, hfr0]; exact hfit.of_le (by dsimp [weakSuperbubblesWordBound]; omega))
  refine ⟨outL, steps, hnd_o, hmem_o, hexec, ?_⟩
  calc steps
      ≤ C₀ * (memoryCost (weakSuperbubblesListProg ()) s0 + 1) := hbound
    _ ≤ C₀ * (1170 * G.n + 490 * G.m + 154) := Nat.mul_le_mul_left C₀ (by omega)
    _ ≤ 1180 * C₀ * (G.n + G.m + 1) := by nlinarith

end Papers.arxiv_2605_13074
