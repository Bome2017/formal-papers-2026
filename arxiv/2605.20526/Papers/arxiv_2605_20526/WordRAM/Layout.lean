module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "An $O(n^5)$-Time
   Algorithm for Optimal Broadcast Domination", arXiv:2605.20526,
   https://arxiv.org/abs/2605.20526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.Karger.Contract
public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
public import Papers.arxiv_2605_20526.Defs
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith

/-!
# Word-RAM memory layout, bounded-space lifting, and array primitives

Shared Word-RAM input encoding, relocatable `O(s^3)` workspace layout `PathCtx`, frontier-bounded
uniform flat-program compilation (`exists_bounded_standard_program_of_realizesBounded`), and
array fill / copy primitives used by both Algorithm 1 (`Fast-Path-Broadcast`) and Algorithm 2
(`Fast-Optimal-Broadcast`) in `arXiv:2605.20526`.

## Main definitions

* `encodeGraph`: Word-RAM adjacency-matrix input encoding `n :: flattenMatrix adj`.
* `PathCtx`, `pathScratch`, `pathWorkspace`, `pathOutAddr`: relocatable `O(s^3)` workspace layout.
* `fillRangeProg`, `copyRangeProg`: frontier-bounded `Memory.Prog` range fill and copy primitives.

## Main results

* `exists_bounded_standard_program_of_realizesBounded`: compiles any `RealizesBounded .exact`
  `Unit → Memory.Prog ℕ` client into a uniform, width-blind, randomness-free `Program .standard R`
  and `Code .standard R` satisfying `ExecBounded` with address bound equal to the final frontier.
* `fillRangeProg_spec`, `copyRangeProg_spec`: correctness, `O(len)` cost, and `ValidHistory`.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.Karger
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

section EncodingAndLayout

/-- Word-RAM input encoding of a simple graph `G` on `Fin n`: `n` at address `1`, followed by the
row-major `0/1` adjacency matrix at addresses `2 + u * n + v`. -/
@[expose] def encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  n :: flattenMatrix (fun u v : Fin n => if G.Adj u v then 1 else 0)

/-- Relocatable context for the `O(s^3)` path-case solver on an `s`-vertex graph whose `0/1`
adjacency matrix sits at `adjBase` and whose `O(s^3)` scratch workspace sits at `wsBase`. -/
@[ext] structure PathCtx where
  /-- Number of vertices `s`. -/
  s : ℕ
  /-- Base address of the row-major `s × s` adjacency matrix. -/
  adjBase : ℕ
  /-- Base address of the `pathScratch s`-word scratch workspace. -/
  wsBase : ℕ

/-- Equivalence between `PathCtx` and `ℕ × ℕ × ℕ` for Word-RAM register encoding. -/
@[expose] def PathCtx.equiv : PathCtx ≃ ℕ × ℕ × ℕ where
  toFun c := (c.s, c.adjBase, c.wsBase)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding PathCtx := .ofEquiv PathCtx.equiv

/-- Base address of the `s × s` all-pairs distance matrix inside `PathCtx`. -/
abbrev PathCtx.distBase (c : PathCtx) : ℕ := c.wsBase

/-- Base address of the `s`-word eccentricity table inside `PathCtx`. -/
abbrev PathCtx.eccBase (c : PathCtx) : ℕ := c.distBase + c.s * c.s

/-- Base address of the `s`-word active-component scratch array inside `PathCtx`. -/
abbrev PathCtx.curCompBase (c : PathCtx) : ℕ := c.eccBase + c.s

/-- Base address of the `s × s` component-count table `κ(v, p)`. -/
abbrev PathCtx.kappaBase (c : PathCtx) : ℕ := c.curCompBase + c.s

/-- Base address of the `s × s × s` component-label table `Comp(v, p, u) ∈ {0, 1, 2}`. -/
abbrev PathCtx.compLblBase (c : PathCtx) : ℕ := c.kappaBase + c.s * c.s

/-- Base address of the `2 * s × s` component-size table `compSz(v, p, c)`. -/
abbrev PathCtx.compSzBase (c : PathCtx) : ℕ := c.compLblBase + c.s * c.s * c.s

/-- Base address of the `2 * s × s × s` requirement table `Req(v, p, c, w)`. -/
abbrev PathCtx.reqBase (c : PathCtx) : ℕ := c.compSzBase + 2 * (c.s * c.s)

/-- Base address of the `2 * s × s` DP distance table `d[σ]`. -/
abbrev PathCtx.dpDistBase (c : PathCtx) : ℕ := c.reqBase + 2 * (c.s * c.s * c.s)

/-- Base address of the `2 * s × s` DP predecessor table `pred[σ]`. -/
abbrev PathCtx.dpPredBase (c : PathCtx) : ℕ := c.dpDistBase + 2 * (c.s * c.s)

/-- Base address of the `s`-word output broadcast array `g[v]`. -/
abbrev PathCtx.outBase (c : PathCtx) : ℕ := c.dpPredBase + 2 * (c.s * c.s)

/-- Total scratch words required by the path-case solver on `s` vertices:
`3 * s^3 + 8 * s^2 + 3 * s = O(s^3)`. -/
abbrev pathScratch (s : ℕ) : ℕ :=
  3 * (s * s * s) + 8 * (s * s) + 3 * s

/-- Total memory frontier (`input + scratch`) used by standalone Algorithm 1 on `s` vertices. -/
abbrev pathWorkspace (s : ℕ) : ℕ :=
  2 + s * s + pathScratch s

/-- Output address of vertex `v`'s broadcast power left by standalone Algorithm 1. -/
abbrev pathOutAddr (s v : ℕ) : ℕ :=
  (PathCtx.mk s 2 (2 + s * s)).outBase + v

/-- Word-width envelope for `PathCtx`: every address and intermediate value fits in `w` bits. -/
abbrev PathCtxFits (w : ℕ) (c : PathCtx) : Prop :=
  c.adjBase + c.s * c.s ≤ c.wsBase ∧ Fits w (c.wsBase + pathScratch c.s + 16)

/-- `c.outBase + c.s = c.wsBase + pathScratch c.s`. -/
theorem PathCtx.outBase_add_s (c : PathCtx) :
    c.outBase + c.s = c.wsBase + pathScratch c.s := by
  dsimp only [PathCtx.outBase, PathCtx.dpPredBase, PathCtx.dpDistBase, PathCtx.reqBase,
    PathCtx.compSzBase, PathCtx.compLblBase, PathCtx.kappaBase, PathCtx.curCompBase,
    PathCtx.eccBase, PathCtx.distBase, pathScratch]
  ring

/-- Linear region-offset equations for all arrays in `PathCtx` and total `pathScratch`. -/
theorem PathCtx.layout_spec (c : PathCtx) :
    c.distBase = c.wsBase ∧
    c.eccBase = c.distBase + c.s * c.s ∧
    c.curCompBase = c.eccBase + c.s ∧
    c.kappaBase = c.curCompBase + c.s ∧
    c.compLblBase = c.kappaBase + c.s * c.s ∧
    c.compSzBase = c.compLblBase + c.s * c.s * c.s ∧
    c.reqBase = c.compSzBase + 2 * (c.s * c.s) ∧
    c.dpDistBase = c.reqBase + 2 * (c.s * c.s * c.s) ∧
    c.dpPredBase = c.dpDistBase + 2 * (c.s * c.s) ∧
    c.outBase = c.dpPredBase + 2 * (c.s * c.s) ∧
    c.outBase + c.s = c.wsBase + pathScratch c.s ∧
    pathScratch c.s = 3 * (c.s * c.s * c.s) + 8 * (c.s * c.s) + 3 * c.s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, c.outBase_add_s, rfl⟩

/-- Exact formula for `pathWorkspace s` and `pathScratch s`. -/
theorem pathWorkspace_spec (s : ℕ) :
    pathWorkspace s = 2 + s * s + pathScratch s ∧
    pathScratch s = 3 * (s * s * s) + 8 * (s * s) + 3 * s :=
  ⟨rfl, rfl⟩

/-- `pathScratch` is monotone in `s`, enabling Algorithm 2 to reuse one `O(n^3)` workspace across
all induced subgraphs `H` of size `s ≤ n`. -/
theorem pathScratch_mono {s n : ℕ} (hsn : s ≤ n) : pathScratch s ≤ pathScratch n := by
  dsimp only [pathScratch]
  have h2 : s * s ≤ n * n := Nat.mul_le_mul hsn hsn
  have h3 : s * s * s ≤ n * n * n := Nat.mul_le_mul h2 hsn
  omega

/-- Cubic upper bound on `pathWorkspace s`. -/
theorem pathWorkspace_le (s : ℕ) : pathWorkspace s ≤ 16 * (s + 1) ^ 3 := by
  dsimp only [pathWorkspace, pathScratch]
  have hexp : (s + 1) ^ 3 = s * s * s + 3 * (s * s) + 3 * s + 1 := by ring
  omega

/-- Length of `encodeGraph G`. -/
theorem length_encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (encodeGraph G).length = 1 + n * n := by
  simp [encodeGraph, length_flattenMatrix, Nat.add_comm]

/-- Reading `encodeGraph G` at address `1` returns `n`. -/
theorem init_mem_one_encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Memory.State.init (encodeGraph G)).mem 1 = n := by
  simp [Memory.State.init, encodeGraph]

/-- Initial frontier of `Memory.State.init (encodeGraph G)` is `2 + n * n`. -/
theorem init_frontier_encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Memory.State.init (encodeGraph G)).frontier = 2 + n * n := by
  simp only [Memory.State.init, length_encodeGraph]
  omega

/-- Reading `encodeGraph G` at `2 + u * n + v` returns `1` if `G.Adj u v` and `0` otherwise. -/
theorem init_mem_adj_encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    (Memory.State.init (encodeGraph G)).mem (2 + u.1 * n + v.1) =
      if G.Adj u v then 1 else 0 := by
  have hlt : u.1 * n + v.1 < n * n := List.mul_add_lt_sq u.2 v.2
  have hidx : 2 + u.1 * n + v.1 = 2 + (u.1 * n + v.1) := by omega
  rw [hidx]
  change (if 2 + (u.1 * n + v.1) = 0 then (encodeGraph G).length
    else (encodeGraph G).getD (2 + (u.1 * n + v.1) - 1) 0) = _
  have hne : 2 + (u.1 * n + v.1) ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  rw [show 2 + (u.1 * n + v.1) - 1 = (u.1 * n + v.1) + 1 by omega]
  change (flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0)).getD (u.1 * n + v.1) 0 = _
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [length_flattenMatrix]; exact hlt), Option.getD_some,
    getElem_flattenMatrix]

/-- `encodeGraph G` fits any word width `w` with `Fits w (2 + n * n)`. -/
theorem inputFits_encodeGraph {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hw : Fits w (2 + n * n)) : InputFits w (encodeGraph G) := by
  refine ⟨hw.of_le (by rw [length_encodeGraph]; omega), fun x hx => ?_⟩
  simp only [encodeGraph, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hw.of_le (by nlinarith)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [length_flattenMatrix] at hi
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hi
    have hu : i / n < n := Nat.div_lt_of_lt_mul hi
    have hv : i % n < n := Nat.mod_lt i hn
    have hidx : i = (⟨i / n, hu⟩ : Fin n).1 * n + (⟨i % n, hv⟩ : Fin n).1 :=
      (Nat.div_add_mod' i n).symm
    have hval : (flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0))[i]'
        (by rw [length_flattenMatrix]; exact hi) ≤ 1 := by
      have hget := getElem_flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0)
        ⟨i / n, hu⟩ ⟨i % n, hv⟩
      have heq : (flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0))[i]'
          (by rw [length_flattenMatrix]; exact hi) =
          if G.Adj ⟨i / n, hu⟩ ⟨i % n, hv⟩ then 1 else 0 := by
        simpa [← hidx] using hget
      rw [heq]
      split_ifs <;> omega
    exact hw.of_le (by omega)

/-- Predicate stating that memory at `[adjBase, adjBase + s * s)` holds the `0/1` adjacency
matrix of `H : SimpleGraph (Fin s)`. -/
@[expose] def HoldsAdj {s : ℕ} (H : SimpleGraph (Fin s)) [DecidableRel H.Adj] (adjBase : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  ∀ u v : Fin s, mem (adjBase + u.1 * s + v.1) = if H.Adj u v then 1 else 0

/-- `Memory.State.init (encodeGraph G)` satisfies `HoldsAdj G 2`. -/
theorem holdsAdj_init_encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    HoldsAdj G 2 (Memory.State.init (encodeGraph G)).mem :=
  init_mem_adj_encodeGraph G

/-- Bound on `iterationWork` when each step's local work is at most `B`. -/
theorem iterationWork_le_of {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (work : δ × σ → Memory.State → ℕ) (B : ℕ) (d : δ)
    (hB : ∀ a t, work (d, a) t ≤ B) (n : ℕ) (a : σ) (s : Memory.State) :
    iterationWork body work d n a s ≤ n * (B + 1) := by
  induction n generalizing a s with
  | zero => simp [iterationWork]
  | succ m ih =>
    simp only [iterationWork]
    have h1 := hB a s
    have h2 := ih ((Memory.spec 0).clientResult s (body (d, a)))
      ((Memory.spec 0).clientState s (body (d, a)))
    rw [Nat.succ_mul]
    omega

/-- Fast address bound: `adj[i, j] < fr` when `c.adjBase + c.s^2 ≤ c.wsBase` and workspace fits. -/
theorem PathCtx.adj_lt_fr {c : PathCtx} {i j fr : ℕ} (hdisj : c.adjBase + c.s * c.s ≤ c.wsBase)
    (hfr : c.wsBase + pathScratch c.s ≤ fr) (hi : i < c.s) (hj : j < c.s) :
    c.adjBase + i * c.s + j < fr := by
  have h1 : i * c.s + j < c.s * c.s := List.mul_add_lt_sq hi hj
  omega

/-- Fast address bound: `dist[i, j] < fr`. -/
theorem PathCtx.dist_lt_fr {c : PathCtx} {i j fr : ℕ}
    (hfr : c.wsBase + pathScratch c.s ≤ fr) (hi : i < c.s) (hj : j < c.s) :
    c.distBase + i * c.s + j < fr := by
  have h1 : i * c.s + j < c.s * c.s := List.mul_add_lt_sq hi hj
  dsimp only [PathCtx.distBase, pathScratch] at *
  omega

/-- Fast address bound: `ecc[v] < fr`. -/
theorem PathCtx.ecc_lt_fr {c : PathCtx} {v fr : ℕ}
    (hfr : c.wsBase + pathScratch c.s ≤ fr) (hv : v < c.s) :
    c.eccBase + v < fr := by
  dsimp only [PathCtx.eccBase, PathCtx.distBase, pathScratch] at *
  omega

/-- Fast address bound: `curComp[v] < fr`. -/
theorem PathCtx.curComp_lt_fr {c : PathCtx} {v fr : ℕ}
    (hfr : c.wsBase + pathScratch c.s ≤ fr) (hv : v < c.s) :
    c.curCompBase + v < fr := by
  dsimp only [PathCtx.curCompBase, PathCtx.eccBase, PathCtx.distBase, pathScratch] at *
  omega

/-- Fast address bound: `kappa[v, p] < fr`. -/
theorem PathCtx.kappa_lt_fr {c : PathCtx} {v p fr : ℕ}
    (hfr : c.wsBase + pathScratch c.s ≤ fr) (hv : v < c.s) (hp : p < c.s) :
    c.kappaBase + v * c.s + p < fr := by
  have h1 : v * c.s + p < c.s * c.s := List.mul_add_lt_sq hv hp
  dsimp only [PathCtx.kappaBase, PathCtx.curCompBase, PathCtx.eccBase, PathCtx.distBase,
    pathScratch] at *
  omega

/-- Fast address bound: `compLbl[v, p, u] < fr`. -/
theorem PathCtx.compLbl_lt_fr {c : PathCtx} {v p u fr : ℕ}
    (hfr : c.wsBase + pathScratch c.s ≤ fr) (hv : v < c.s) (hp : p < c.s) (hu : u < c.s) :
    c.compLblBase + (v * c.s + p) * c.s + u < fr := by
  have h1 : v * c.s + p < c.s * c.s := List.mul_add_lt_sq hv hp
  have h2 : (v * c.s + p) * c.s + u < c.s * c.s * c.s := by
    have : (v * c.s + p + 1) * c.s ≤ c.s * c.s * c.s := Nat.mul_le_mul_right c.s h1
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  dsimp only [PathCtx.compLblBase, PathCtx.kappaBase, PathCtx.curCompBase, PathCtx.eccBase,
    PathCtx.distBase, pathScratch] at *
  omega

/-- Fast address bound: `compSz[v, p, b] < fr`. -/
theorem PathCtx.compSz_lt_fr {c : PathCtx} {v p b fr : ℕ}
    (hfr : c.wsBase + pathScratch c.s ≤ fr) (hv : v < c.s) (hp : p < c.s) (hb : b < 2) :
    c.compSzBase + (v * c.s + p) * 2 + b < fr := by
  have h1 : v * c.s + p < c.s * c.s := List.mul_add_lt_sq hv hp
  dsimp only [PathCtx.compSzBase, PathCtx.compLblBase, PathCtx.kappaBase, PathCtx.curCompBase,
    PathCtx.eccBase, PathCtx.distBase, pathScratch] at *
  omega

/-- Fast address bound: `req[v, p, b, w] < fr`. -/
theorem PathCtx.req_lt_fr {c : PathCtx} {v p b w fr : ℕ}
    (hfr : c.wsBase + pathScratch c.s ≤ fr) (hv : v < c.s) (hp : p < c.s)
    (hb : b < 2) (hw : w < c.s) :
    c.reqBase + ((v * c.s + p) * 2 + b) * c.s + w < fr := by
  have h1 : v * c.s + p < c.s * c.s := List.mul_add_lt_sq hv hp
  have h2 : (v * c.s + p) * 2 + b < 2 * (c.s * c.s) := by omega
  have h3 : ((v * c.s + p) * 2 + b) * c.s + w < 2 * (c.s * c.s * c.s) := by
    have : ((v * c.s + p) * 2 + b + 1) * c.s ≤ 2 * (c.s * c.s) * c.s :=
      Nat.mul_le_mul_right c.s h2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at this
    omega
  dsimp only [PathCtx.reqBase, PathCtx.compSzBase, PathCtx.compLblBase, PathCtx.kappaBase,
    PathCtx.curCompBase, PathCtx.eccBase, PathCtx.distBase, pathScratch] at *
  omega

/-- Fast address bound: `dpDist[v, p, o] < fr`. -/
theorem PathCtx.dpDist_lt_fr {c : PathCtx} {v p o fr : ℕ}
    (hfr : c.wsBase + pathScratch c.s ≤ fr) (hv : v < c.s) (hp : p < c.s) (ho : o < 2) :
    c.dpDistBase + (v * c.s + p) * 2 + o < fr := by
  have h1 : v * c.s + p < c.s * c.s := List.mul_add_lt_sq hv hp
  dsimp only [PathCtx.dpDistBase, PathCtx.reqBase, PathCtx.compSzBase, PathCtx.compLblBase,
    PathCtx.kappaBase, PathCtx.curCompBase, PathCtx.eccBase, PathCtx.distBase, pathScratch] at *
  omega

/-- Fast address bound: `dpPred[v, p, o] < fr`. -/
theorem PathCtx.dpPred_lt_fr {c : PathCtx} {v p o fr : ℕ}
    (hfr : c.wsBase + pathScratch c.s ≤ fr) (hv : v < c.s) (hp : p < c.s) (ho : o < 2) :
    c.dpPredBase + (v * c.s + p) * 2 + o < fr := by
  have h1 : v * c.s + p < c.s * c.s := List.mul_add_lt_sq hv hp
  dsimp only [PathCtx.dpPredBase, PathCtx.dpDistBase, PathCtx.reqBase, PathCtx.compSzBase,
    PathCtx.compLblBase, PathCtx.kappaBase, PathCtx.curCompBase, PathCtx.eccBase, PathCtx.distBase,
    pathScratch] at *
  omega

/-- Fast address bound: `out[v] < fr`. -/
theorem PathCtx.out_lt_fr {c : PathCtx} {v fr : ℕ}
    (hfr : c.wsBase + pathScratch c.s ≤ fr) (hv : v < c.s) :
    c.outBase + v < fr := by
  have := c.outBase_add_s
  omega

end EncodingAndLayout

section BoundedProgramLift

/-- Bounded-access execution of the `k = 0` `inputPrefix`: reads only address `0`, taking `5`
instructions and preserving all memory cells. -/
private theorem inputPrefix_zero_execBounded {r w L : ℕ} (frontier ptr : Fin r)
    (src : Fin 0 → Fin r) (words : List ℕ) (hp : ptr ≠ frontier) (hL : 1 ≤ L)
    (hw : Fits w (words.length + 1)) (hin : InputFits w words) :
    ∃ y, ExecBounded w L (inputPrefix frontier ptr src) (Data.init words) y 5 ∧
      y.Bounded w ∧ memoryState frontier y = Memory.State.init words ∧
      (∀ i : Fin 0, y.regs (src i) = words.getD i.val 0) := by
  let x : Data r := Data.init words
  let x₁ := x.set ptr 0
  let x₂ := x₁.set frontier words.length
  let x₃ := x₂.set ptr 1
  let x₄ := x₃.set frontier (words.length + 1)
  have e₁ : ExecBoundedExact (B := .exact) w L (.op (.const ptr 0)) x x₁ 1 :=
    .op trivial (by simp [Op.eval, x₁, Data.put_of_fits (fits_zero w)])
  have e₂ : ExecBoundedExact (B := .exact) w L (.op (.load frontier ptr)) x₁ x₂ 1 :=
    .op (by dsimp only [Op.BoundedAccess, x₁, Data.set]; simp only [Function.update_self]; omega)
      (by simp [Op.eval, x₂, x₁, x, Data.init_mem_zero])
  have e₃ : ExecBoundedExact (B := .exact) w L (.op (.const ptr 1)) x₂ x₃ 1 :=
    .op trivial (by
      simp [Op.eval, x₃, Data.put_of_fits (hw.of_le (Nat.le_add_left 1 words.length))])
  have e₄ : ExecBoundedExact (B := .exact) w L
      (.op (.exactBin .add frontier frontier ptr)) x₃ x₄ 1 :=
    .op trivial (by
      simp [Op.eval_exactBin, BinOp.evalExact, x₄, x₃, x₂, hp.symm, Data.put_of_fits hw])
  have e₅ : ExecBoundedExact (B := .exact) w L (.op (.copy ptr ptr)) x₄ x₄ 1 :=
    .op trivial (by simp [Op.eval, Data.set])
  have he : ExecBoundedExact w L (inputPrefix frontier ptr src) x x₄ 5 :=
    e₁.seq (e₂.seq (e₃.seq (e₄.seq e₅)))
  have hmem : memoryState frontier x₄ = Memory.State.init words :=
    Memory.State.ext rfl (by simp [memoryState, x₄, Memory.State.init])
  refine ⟨x₄, ⟨5, le_rfl, he⟩, he.toExec.bounded (Data.Bounded.init hin), hmem, fun i => i.elim0⟩

/-- Compile any `RealizesBounded .exact` `Unit → Memory.Prog ℕ` client into a uniform,
width-blind, randomness-free `Program .standard R` AND structured `Code .standard R` satisfying
BOTH `Runs`/`step = .halt` AND `ExecBounded` with address bound equal to the final frontier
`y.regs frontier` (so every load and store during the entire run accesses `< y.regs frontier`). -/
theorem exists_bounded_standard_program_of_realizesBounded
    {p : Unit → Memory.Prog ℕ} {safe : ℕ → Unit → Memory.State → Prop}
    {work : Unit → Memory.State → ℕ}
    (h : RealizesBounded .exact p (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ)) safe work) :
    ∃ (r C pc : ℕ) (code : Code .standard r) (prog : Program .standard r)
      (frontier : Fin r) (out : Fin r),
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∀ w words, Fits w (words.length + 1) → InputFits w words →
        safe w () (Memory.State.init words) →
        (Memory.spec w).ValidHistory (Memory.State.init words)
          ((Memory.spec w).clientHistory (Memory.State.init words) (p ())) →
        ∃ y steps,
          ExecBounded w (y.regs frontier) code (Data.init words) y steps ∧
          Runs w prog (State.init words) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ =
            .halt ((Memory.spec 0).clientResult (Memory.State.init words) (p ())) ∧
          y.regs out = (Memory.spec 0).clientResult (Memory.State.init words) (p ()) ∧
          memoryState frontier y = (Memory.spec 0).clientState (Memory.State.init words) (p ()) ∧
          steps + 1 ≤ C * (memoryCost (p ()) (Memory.State.init words) +
            work () (Memory.State.init words) + 1) + 1 := by
  obtain ⟨n, C, emit, he⟩ := h
  let r := 0 + 1 + n + 2
  let frontier : Fin r := ⟨0, by omega⟩
  let src : Fin 0 → Fin r := fun i => i.elim0
  let tmp : Fin (1 + n + 1) → Fin r := fun j => ⟨j.1 + 1, by omega⟩
  have htmp : Function.Injective tmp := fun i j hij => Fin.ext (by
    have := congrArg Fin.val hij; dsimp only [tmp] at this; omega)
  have hd : ∀ i j, src i ≠ tmp j := fun i => i.elim0
  have hf : ∀ j, tmp j ≠ frontier := fun j h => by
    have := congrArg Fin.val h; dsimp only [tmp, frontier] at this; omega
  have hs : ∀ i, src i ≠ frontier := fun i => i.elim0
  let codeExact : Code .exact r :=
    Code.seq (inputPrefix frontier (tmp (Fin.last (1 + n))) src) (emit frontier src tmp)
  let code : Code .standard r := codeExact.mapSimulates .exactStandard
  let out : Fin r := tmp (Fin.castAdd (n + 1) 0)
  let prog : Program .standard r := stripRand (code.program out)
  have hnw_pref : ¬(inputPrefix frontier (tmp (Fin.last (1 + n))) src).ReadsWidth := by
    simp [inputPrefix, inputLoads, Code.ReadsWidth, Op.ReadsWidth, Op.exactBin, Basis.exact]
  have hnw_exact : ¬codeExact.ReadsWidth := by
    simp only [codeExact, Code.ReadsWidth, not_or]
    exact ⟨hnw_pref, (he frontier src tmp htmp hd hf hs).1⟩
  have hnw_prog : ¬prog.ReadsWidth :=
    not_readsWidth_stripRand
      (Code.not_readsWidth_program
        (fun h => hnw_exact (Code.readsWidth_of_mapSimulates .exactStandard h)) _)
  have hrf_prog : prog.IsRandFree := isRandFree_stripRand _
  refine ⟨r, C + 5, code.size, code, prog, frontier, out, hnw_prog, hrf_prog, ?_⟩
  intro w words hw hin hsafe hv
  have hfr_init : (Memory.State.init words).frontier = words.length + 1 := rfl
  obtain ⟨x, hx_eb_tmp, hx_bd, hxm, harg'⟩ :=
    inputPrefix_zero_execBounded frontier (tmp (Fin.last (1 + n))) src words (hf _) le_rfl hw hin
  have harg : x.regs ∘ src = WordEncoding.encode (α := Unit) () := funext fun i => i.elim0
  obtain ⟨y, hy_eb, hmem, hout, _⟩ := (he frontier src tmp htmp hd hf hs).2 w () x hx_bd harg
    (hxm.symm ▸ hsafe) (hxm.symm ▸ hv)
  rw [hxm] at hy_eb hmem hout
  have hfr_ge : 1 ≤ y.regs frontier := by
    have hmono : (Memory.State.init words).frontier ≤
        ((Memory.spec w).clientState (Memory.State.init words) (p ())).frontier :=
      Memory.frontier_le_clientState _ _
    have hyfr : y.regs frontier =
        ((Memory.spec w).clientState (Memory.State.init words) (p ())).frontier :=
      congrArg Memory.State.frontier hmem
    omega
  obtain ⟨t₁, ht₁, ex₁⟩ := hx_eb_tmp
  obtain ⟨t₂, ht₂, ex₂⟩ := hy_eb
  have ex_all : ExecBoundedExact w (y.regs frontier) codeExact (Data.init words) y (t₁ + t₂) :=
    (ex₁.mono_bound hfr_ge).seq ex₂
  have ex_std : ExecBoundedExact w (y.regs frontier) code (Data.init words) y (t₁ + t₂) :=
    ex_all.mapSimulates .exactStandard
  have hruns_raw : Runs w (code.program out) (State.init words) ⟨code.size, y⟩ (t₁ + t₂) := by
    simpa only [Nat.zero_add, State.init] using
      ex_std.runs (pc := 0) (p := code.program out) (Program.Contains.self _).append_left
  have hruns : Runs w prog (State.init words) ⟨code.size, y⟩ (t₁ + t₂) :=
    runs_stripRand hruns_raw
  have hout0 : y.regs out = (Memory.spec 0).clientResult (Memory.State.init words) (p ()) := by
    have h0 := hout 0
    rw [clientResult_width w (p ())] at h0
    simpa [out, WordEncoding.encode] using h0
  have hmem0 : memoryState frontier y =
      (Memory.spec 0).clientState (Memory.State.init words) (p ()) := by
    rwa [clientState_width w (p ())] at hmem
  have hhalt_raw : step w (code.program out) ⟨code.size, y⟩ =
      .halt ((Memory.spec 0).clientResult (Memory.State.init words) (p ())) := by
    rw [← hout0]
    exact step_halt (by simp [Code.program])
  have hhalt : step w prog ⟨code.size, y⟩ =
      .halt ((Memory.spec 0).clientResult (Memory.State.init words) (p ())) :=
    step_stripRand_of_halt hhalt_raw
  have hbound : (t₁ + t₂) + 1 ≤
      (C + 5) * (memoryCost (p ()) (Memory.State.init words) +
        work () (Memory.State.init words) + 1) + 1 := by
    have h5 : 5 ≤ 5 * (memoryCost (p ()) (Memory.State.init words) +
        work () (Memory.State.init words) + 1) :=
      Nat.le_mul_of_pos_right 5 (Nat.succ_pos _)
    rw [Nat.add_mul]
    omega
  exact ⟨y, t₁ + t₂, ⟨t₁ + t₂, le_rfl, ex_std⟩, hruns, hhalt, hout0, hmem0, hbound⟩

end BoundedProgramLift

section Primitives

/-- One step of `fillRangeProg`: write `val` at `base + idx`. -/
private def fillStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  Memory.write (d.1.1 + d.2) d.1.2
  pure (d.2 + 1)

/-- Write `val` to the `len` consecutive cells `[base, base + len)` (`d = ((base, val), len)`). -/
def fillRangeProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate fillStep d.1 d.2 0
  pure ()

private theorem fillStep_realizesBounded :
    RealizesBounded .exact fillStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.2 + 1)) (fun _ _ => 0) := by
  unfold fillStep
  realize
  · exact h.1
  · exact h.2

/-- `fillRangeProg` compiles to `Basis.exact` with frontier-bounded memory accesses. -/
theorem fillRangeProg_realizesBounded :
    RealizesBounded .exact fillRangeProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => let ((base, _), len) := d; Fits w (base + len)) (fun _ _ => 0) := by
  unfold fillRangeProg
  realize [fillStep_realizesBounded]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1.1 + d.2)) ?_ ⟨Nat.zero_add _, h⟩
  intro rem idx _ ⟨hsum, hfit⟩
  dsimp only [fillStep]
  simp only [client_simps]
  exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩, by omega, hfit⟩

/-- `fillRangeProg` writes `val` on `[base, base + len)` and leaves all other cells and the
frontier unchanged. -/
theorem fillRangeProg_spec (base val len : ℕ) (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (fillRangeProg ((base, val), len))
    s'.frontier = s.frontier ∧
      (∀ i < len, s'.mem (base + i) = val) ∧
      (∀ a, (a < base ∨ base + len ≤ a) → s'.mem a = s.mem a) := by
  have hinv := iterate_invariant_of fillStep (base, val)
    (fun rem (idx : ℕ) t =>
      idx + rem = len ∧ t.frontier = s.frontier ∧
      (∀ j < idx, t.mem (base + j) = val) ∧
      (∀ a, (a < base ∨ base + idx ≤ a) → t.mem a = s.mem a))
    (fun rem idx t ⟨hsum, hfr, hfill, hframe⟩ => by
      dsimp only [fillStep]
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
      refine ⟨by omega, hfr, fun j hj => ?_, fun a ha => ?_⟩
      · rcases eq_or_ne j idx with rfl | hne
        · simp
        · rw [Function.update_of_ne (by omega)]
          exact hfill j (by omega)
      · rw [Function.update_of_ne (by omega)]
        exact hframe a (by omega))
    (n := len) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  dsimp only [fillRangeProg]
  rw [clientState_bind, clientState_pure]
  exact ⟨hinv.2.1, fun i hi => hinv.2.2.1 i (by omega), fun a ha => hinv.2.2.2 a (by omega)⟩

/-- Memory cost of `fillRangeProg`: at most `len` operations. -/
theorem memoryCost_fillRangeProg_le (base val len : ℕ) (s : Memory.State) :
    memoryCost (fillRangeProg ((base, val), len)) s ≤ len := by
  unfold fillRangeProg
  exact (memoryCost_bind_le (memoryCost_iterate_le_of fillStep 1 (base, val)
    (fun _ _ => le_rfl) len 0 s) fun _ t => (memoryCost_pure () t).le).trans (by omega)

/-- Valid history for `fillRangeProg`. -/
theorem validHistory_fillRangeProg {w base val len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hend : base + len ≤ s.frontier) (hval : Fits w val) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (fillRangeProg ((base, val), len))) := by
  unfold fillRangeProg
  refine validHistory_bind_step
    (validHistory_iterate_nat (Inv := fun t => Memory.WellFormed w t ∧ base + len ≤ t.frontier)
      len 0 (fun idx hidx t ht => ⟨?_, ?_⟩) ⟨hwf, hend⟩)
    (validHistory_pure _ _ _)
  · unfold fillStep
    exact validHistory_write_bind (by have := ht.2; dsimp only; omega) hval
      (validHistory_pure _ _ _)
  · unfold fillStep; simp only [client_simps]

/-- One step of `copyRangeProg`: copy `mem[src + idx]` to `mem[dst + idx]`. -/
private def copyStep (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let x ← Memory.read (d.1.1 + d.2)
  Memory.write (d.1.2 + d.2) x
  pure (d.2 + 1)

/-- Copy `len` words from `[src, src + len)` to `[dst, dst + len)` (`d = ((src, dst), len)`).
Requires `[src, src + len)` and `[dst, dst + len)` to be disjoint. -/
def copyRangeProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate copyStep d.1 d.2 0
  pure ()

private theorem copyStep_realizesBounded :
    RealizesBounded .exact copyStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2) ∧ Fits w (d.2 + 1))
      (fun _ _ => 0) := by
  unfold copyStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- `copyRangeProg` compiles to `Basis.exact` with frontier-bounded accesses. -/
theorem copyRangeProg_realizesBounded :
    RealizesBounded .exact copyRangeProg (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => let ((src, dst), len) := d; Fits w (src + len) ∧ Fits w (dst + len))
      (fun _ _ => 0) := by
  unfold copyRangeProg
  realize [copyStep_realizesBounded]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (idx : ℕ) _ => idx + rem = d.2 ∧ Fits w (d.1.1 + d.2) ∧ Fits w (d.1.2 + d.2))
    ?_ ⟨Nat.zero_add _, h.1, h.2⟩
  intro rem idx _ ⟨hsum, hs, hd⟩
  dsimp only [copyStep]
  simp only [client_simps]
  exact ⟨⟨hs.of_le (by omega), hd.of_le (by omega), hd.of_le (by omega)⟩, by omega, hs, hd⟩

/-- Specification of `copyRangeProg` for disjoint source and destination ranges. -/
theorem copyRangeProg_spec {src dst len : ℕ} (hdisj : src + len ≤ dst ∨ dst + len ≤ src)
    (s : Memory.State) :
    let s' := (Memory.spec 0).clientState s (copyRangeProg ((src, dst), len))
    s'.frontier = s.frontier ∧
      (∀ i < len, s'.mem (dst + i) = s.mem (src + i)) ∧
      (∀ a, (a < dst ∨ dst + len ≤ a) → s'.mem a = s.mem a) := by
  have hinv := iterate_invariant_of copyStep (src, dst)
    (fun rem (idx : ℕ) t =>
      idx + rem = len ∧ t.frontier = s.frontier ∧
      (∀ j < idx, t.mem (dst + j) = s.mem (src + j)) ∧
      (∀ a, (a < dst ∨ dst + idx ≤ a) → t.mem a = s.mem a))
    (fun rem idx t ⟨hsum, hfr, hcp, hframe⟩ => by
      dsimp only [copyStep]
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
      have hsrc_eq : t.mem (src + idx) = s.mem (src + idx) := hframe (src + idx) (by omega)
      refine ⟨by omega, hfr, fun j hj => ?_, fun a ha => ?_⟩
      · rcases eq_or_ne j idx with rfl | hne
        · simp [hsrc_eq]
        · rw [Function.update_of_ne (by omega)]
          exact hcp j (by omega)
      · rw [Function.update_of_ne (by omega)]
        exact hframe a (by omega))
    (n := len) (a := 0) (s := s)
    ⟨Nat.zero_add _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  dsimp only [copyRangeProg]
  rw [clientState_bind, clientState_pure]
  exact ⟨hinv.2.1, fun i hi => hinv.2.2.1 i (by omega), fun a ha => hinv.2.2.2 a (by omega)⟩

/-- Memory cost of `copyRangeProg`: at most `2 * len`. -/
theorem memoryCost_copyRangeProg_le (src dst len : ℕ) (s : Memory.State) :
    memoryCost (copyRangeProg ((src, dst), len)) s ≤ 2 * len := by
  unfold copyRangeProg
  have hstep : ∀ (idx : ℕ) t, memoryCost (copyStep ((src, dst), idx)) t ≤ 2 := fun _ _ => le_rfl
  exact (memoryCost_bind_le (memoryCost_iterate_le_of copyStep 2 (src, dst) hstep len 0 s)
    fun _ t => (memoryCost_pure () t).le).trans (by omega)

/-- Valid history for `copyRangeProg`. -/
theorem validHistory_copyRangeProg {w src dst len : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsrc : src + len ≤ s.frontier) (hdst : dst + len ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (copyRangeProg ((src, dst), len))) := by
  unfold copyRangeProg
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun t => Memory.WellFormed w t ∧ src + len ≤ t.frontier ∧ dst + len ≤ t.frontier)
      len 0 (fun idx hidx t ht => ⟨?_, ?_⟩) ⟨hwf, hsrc, hdst⟩)
    (validHistory_pure _ _ _)
  · unfold copyStep
    have h1 : src + idx < t.frontier := by have := ht.2.1; omega
    have h2 : dst + idx < t.frontier := by have := ht.2.2; omega
    refine validHistory_read_bind h1 ?_
    exact validHistory_write_bind h2 (ht.1.2 _) (validHistory_pure _ _ _)
  · unfold copyStep; simp only [client_simps]

end Primitives

end Papers.arxiv_2605_20526
