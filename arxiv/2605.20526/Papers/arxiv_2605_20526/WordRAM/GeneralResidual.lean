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

public import Papers.arxiv_2605_20526.WordRAM.PathAlgo
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Tactic.Linarith

/-!
# Algorithm 2 (`Fast-Optimal-Broadcast`): workspace layout and residual-graph Word-RAM subroutines

Defines the relocatable `O(n^3)` workspace layout `GeneralCtx` and the five residual-subgraph
Word-RAM `Memory.Prog` subroutines (`collectResProg`, `buildResAdjProg`, `checkConnProg`,
`sumCappedProg`, `writeCappedProg`) used by Algorithm 2 (`Fast-Optimal-Broadcast`) from Section 5
of Kleitos Papadopoulos, *An $O(n^5)$-Time Algorithm for Optimal Broadcast Domination*
(`arXiv:2605.20526`), together with their semantic evaluation lemmas, `RealizesBounded .exact`,
`memoryCost`, and width-`w` `ValidHistory` proofs.

## Main definitions

* `GeneralCtx`, `generalScratch`, `generalWorkspace`, `generalOutAddr`, `GeneralCtxFits`:
  relocatable `O(n^3)` workspace layout reusing one `pathScratch n` region across all `O(n^2)`
  peel-one-ball residual subproblems.
* `collectResProg`, `buildResAdjProg`, `checkConnProg`, `sumCappedProg`, `writeCappedProg`:
  residual-subgraph extraction, connectivity testing, and capped-broadcast accumulation.

## Main results

* `GeneralCtx.layout_spec`, `generalWorkspace_spec`, `generalWorkspace_le`: layout arithmetic and
  cubic `O(n^3)` workspace bound.
* `collectResProg_realizesBounded`, `buildResAdjProg_realizesBounded`,
  `checkConnProg_realizesBounded`, `sumCappedProg_realizesBounded`,
  `writeCappedProg_realizesBounded`: `Basis.exact` realization for residual subroutines.
* `memoryCost_collectResProg_le`, `memoryCost_buildResAdjProg_le`,
  `memoryCost_checkConnProg_le`, `memoryCost_sumCappedProg_le`,
  `memoryCost_writeCappedProg_le`: unconditional memory-operation bounds.
* `validHistory_collectResProg`, `validHistory_buildResAdjProg`, `validHistory_checkConnProg`,
  `validHistory_sumCappedProg`, `validHistory_writeCappedProg`: width-`w` history validity.
-/

public section

namespace Papers.arxiv_2605_20526

open SimpleGraph Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

section GeneralLayout

/-- Relocatable context for Algorithm 2 (`Fast-Optimal-Broadcast`) on an `n`-vertex graph whose
`0/1` adjacency matrix sits at `adjBase` and whose `O(n^3)` scratch workspace sits at `wsBase`. -/
@[ext] structure GeneralCtx where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Base address of the row-major `n × n` adjacency matrix of `G`. -/
  adjBase : ℕ
  /-- Base address of the `generalScratch n`-word scratch workspace. -/
  wsBase : ℕ

/-- Equivalence between `GeneralCtx` and `ℕ × ℕ × ℕ` for Word-RAM register encoding. -/
@[expose] def GeneralCtx.equiv : GeneralCtx ≃ ℕ × ℕ × ℕ where
  toFun c := (c.n, c.adjBase, c.wsBase)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding GeneralCtx := .ofEquiv GeneralCtx.equiv

/-- Base address of the `n × n` APSP distance matrix of `G`. -/
abbrev GeneralCtx.gDistBase (c : GeneralCtx) : ℕ := c.wsBase

/-- Base address of the `n`-word eccentricity table of `G`. -/
abbrev GeneralCtx.gEccBase (c : GeneralCtx) : ℕ := c.gDistBase + c.n * c.n

/-- Base address of the `n`-word incumbent optimal broadcast output array `f*`. -/
abbrev GeneralCtx.bestOutBase (c : GeneralCtx) : ℕ := c.gEccBase + c.n

/-- Base address of the `n`-word residual vertex list `resVert[0..s-1]`. -/
abbrev GeneralCtx.resVertBase (c : GeneralCtx) : ℕ := c.bestOutBase + c.n

/-- Base address of the `n × n` residual subgraph adjacency matrix `resAdj`. -/
abbrev GeneralCtx.resAdjBase (c : GeneralCtx) : ℕ := c.resVertBase + c.n

/-- Base address of the reusable `pathScratch n`-word Algorithm 1 scratch workspace. -/
abbrev GeneralCtx.pathWsBase (c : GeneralCtx) : ℕ := c.resAdjBase + c.n * c.n

/-- Top-level `PathCtx` sharing `gDistBase` and `gEccBase` for APSP and radius of `G`. -/
abbrev GeneralCtx.topPathCtx (c : GeneralCtx) : PathCtx := ⟨c.n, c.adjBase, c.wsBase⟩

/-- Residual `PathCtx` on `s ≤ c.n` vertices inside the reused `[c.pathWsBase, ...)` workspace. -/
abbrev GeneralCtx.subPathCtx (c : GeneralCtx) (s : ℕ) : PathCtx :=
  ⟨s, c.resAdjBase, c.pathWsBase⟩

/-- Total scratch words required by Algorithm 2 on `n` vertices (`O(n^3)`). -/
abbrev generalScratch (n : ℕ) : ℕ := 2 * (n * n) + 3 * n + pathScratch n

/-- Total memory frontier (`input + scratch`) used by standalone Algorithm 2 on `n` vertices. -/
abbrev generalWorkspace (n : ℕ) : ℕ := 2 + n * n + generalScratch n

/-- Output address of vertex `v`'s broadcast power left by standalone Algorithm 2. -/
abbrev generalOutAddr (n v : ℕ) : ℕ := (GeneralCtx.mk n 2 (2 + n * n)).bestOutBase + v

/-- Word-width envelope for `GeneralCtx`. -/
abbrev GeneralCtxFits (w : ℕ) (c : GeneralCtx) : Prop :=
  c.adjBase + c.n * c.n ≤ c.wsBase ∧ Fits w (c.wsBase + generalScratch c.n + 16)

/-- `c.pathWsBase + pathScratch c.n = c.wsBase + generalScratch c.n`. -/
theorem GeneralCtx.pathWsBase_add_scratch (c : GeneralCtx) :
    c.pathWsBase + pathScratch c.n = c.wsBase + generalScratch c.n := by
  dsimp only [GeneralCtx.pathWsBase, GeneralCtx.resAdjBase, GeneralCtx.resVertBase,
    GeneralCtx.bestOutBase, GeneralCtx.gEccBase, GeneralCtx.gDistBase, generalScratch]
  ring

/-- Linear region-offset equations for all arrays in `GeneralCtx` and total `generalScratch`. -/
theorem GeneralCtx.layout_spec (c : GeneralCtx) :
    c.gDistBase = c.wsBase ∧
    c.gEccBase = c.gDistBase + c.n * c.n ∧
    c.bestOutBase = c.gEccBase + c.n ∧
    c.resVertBase = c.bestOutBase + c.n ∧
    c.resAdjBase = c.resVertBase + c.n ∧
    c.pathWsBase = c.resAdjBase + c.n * c.n ∧
    c.pathWsBase + pathScratch c.n = c.wsBase + generalScratch c.n ∧
    generalScratch c.n = 2 * (c.n * c.n) + 3 * c.n + pathScratch c.n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, c.pathWsBase_add_scratch, rfl⟩

/-- Field equalities for `c.topPathCtx`. -/
theorem GeneralCtx.topPathCtx_spec (c : GeneralCtx) :
    c.topPathCtx.s = c.n ∧ c.topPathCtx.adjBase = c.adjBase ∧ c.topPathCtx.wsBase = c.wsBase :=
  ⟨rfl, rfl, rfl⟩

/-- Field equalities for `c.subPathCtx s`. -/
theorem GeneralCtx.subPathCtx_spec (c : GeneralCtx) (s : ℕ) :
    (c.subPathCtx s).s = s ∧ (c.subPathCtx s).adjBase = c.resAdjBase ∧
    (c.subPathCtx s).wsBase = c.pathWsBase :=
  ⟨rfl, rfl, rfl⟩

/-- Exact formula for `generalWorkspace n` and `generalScratch n`. -/
theorem generalWorkspace_spec (n : ℕ) :
    generalWorkspace n = 2 + n * n + generalScratch n ∧
    generalScratch n = 2 * (n * n) + 3 * n + pathScratch n :=
  ⟨rfl, rfl⟩

/-- `GeneralCtxFits w c` implies `PathCtxFits w c.topPathCtx`. -/
theorem GeneralCtx.topPathCtx_fits {w : ℕ} {c : GeneralCtx} (h : GeneralCtxFits w c) :
    PathCtxFits w c.topPathCtx :=
  ⟨h.1, h.2.of_le (by dsimp only [generalScratch]; omega)⟩

/-- `GeneralCtxFits w c` and `s ≤ c.n` imply `PathCtxFits w (c.subPathCtx s)`. -/
theorem GeneralCtx.subPathCtx_fits {w s : ℕ} {c : GeneralCtx} (h : GeneralCtxFits w c)
    (hsn : s ≤ c.n) : PathCtxFits w (c.subPathCtx s) := by
  refine ⟨?_, ?_⟩
  · have h2 : s * s ≤ c.n * c.n := Nat.mul_le_mul hsn hsn
    dsimp only [GeneralCtx.subPathCtx, GeneralCtx.pathWsBase]; omega
  · have hpm := pathScratch_mono hsn
    have hend := c.pathWsBase_add_scratch
    exact h.2.of_le (by dsimp only [GeneralCtx.subPathCtx]; omega)

/-- Cubic upper bound on `generalWorkspace n`. -/
theorem generalWorkspace_le (n : ℕ) : generalWorkspace n ≤ 20 * (n + 1) ^ 3 := by
  have hp := (pathWorkspace_spec n).2
  have hg := generalWorkspace_spec n
  have hexp : (n + 1) ^ 3 = n * n * n + 3 * (n * n) + 3 * n + 1 := by ring
  omega

/-- Fast address bound: `adj[i, j] < fr`. -/
theorem GeneralCtx.adj_lt_fr {c : GeneralCtx} {i j fr : ℕ}
    (hdisj : c.adjBase + c.n * c.n ≤ c.wsBase) (hfr : c.wsBase + generalScratch c.n ≤ fr)
    (hi : i < c.n) (hj : j < c.n) : c.adjBase + i * c.n + j < fr := by
  have h1 := List.mul_add_lt_sq hi hj; omega

/-- Fast address bound: `gDist[i, j] < fr`. -/
theorem GeneralCtx.gDist_lt_fr {c : GeneralCtx} {i j fr : ℕ}
    (hfr : c.wsBase + generalScratch c.n ≤ fr) (hi : i < c.n) (hj : j < c.n) :
    c.gDistBase + i * c.n + j < fr := by
  have h1 := List.mul_add_lt_sq hi hj
  dsimp only [GeneralCtx.gDistBase, generalScratch] at *; omega

/-- Fast address bound: `gEcc[v] < fr`. -/
theorem GeneralCtx.gEcc_lt_fr {c : GeneralCtx} {v fr : ℕ}
    (hfr : c.wsBase + generalScratch c.n ≤ fr) (hv : v < c.n) : c.gEccBase + v < fr := by
  dsimp only [GeneralCtx.gEccBase, GeneralCtx.gDistBase, generalScratch] at *; omega

/-- Fast address bound: `bestOut[v] < fr`. -/
theorem GeneralCtx.bestOut_lt_fr {c : GeneralCtx} {v fr : ℕ}
    (hfr : c.wsBase + generalScratch c.n ≤ fr) (hv : v < c.n) : c.bestOutBase + v < fr := by
  dsimp only [GeneralCtx.bestOutBase, GeneralCtx.gEccBase, GeneralCtx.gDistBase,
    generalScratch] at *; omega

/-- Fast address bound: `resVert[i] < fr`. -/
theorem GeneralCtx.resVert_lt_fr {c : GeneralCtx} {i fr : ℕ}
    (hfr : c.wsBase + generalScratch c.n ≤ fr) (hi : i < c.n) : c.resVertBase + i < fr := by
  dsimp only [GeneralCtx.resVertBase, GeneralCtx.bestOutBase, GeneralCtx.gEccBase,
    GeneralCtx.gDistBase, generalScratch] at *; omega

/-- Fast address bound: `resAdj[i, j] < fr` for `s ≤ c.n`. -/
theorem GeneralCtx.resAdj_lt_fr {c : GeneralCtx} {s i j fr : ℕ}
    (hfr : c.wsBase + generalScratch c.n ≤ fr) (hsn : s ≤ c.n) (hi : i < s) (hj : j < s) :
    c.resAdjBase + i * s + j < fr := by
  have h1 := List.mul_add_lt_sq hi hj
  have h2 : s * s ≤ c.n * c.n := Nat.mul_le_mul hsn hsn
  dsimp only [GeneralCtx.resAdjBase, GeneralCtx.resVertBase, GeneralCtx.bestOutBase,
    GeneralCtx.gEccBase, GeneralCtx.gDistBase, generalScratch] at *; omega

/-- Fast address bound: `(c.subPathCtx s).distBase + j < fr` for `s ≤ c.n`, `j < s`. -/
theorem GeneralCtx.subDist0_lt_fr {c : GeneralCtx} {s j fr : ℕ}
    (hfr : c.wsBase + generalScratch c.n ≤ fr) (hsn : s ≤ c.n) (hj : j < s) :
    (c.subPathCtx s).distBase + j < fr := by
  have h1 : j < s * s := by nlinarith
  have hpm := pathScratch_mono hsn
  have hend := c.pathWsBase_add_scratch
  have hlay := (c.subPathCtx s).layout_spec
  have hsub := c.subPathCtx_spec s
  rw [hsub.1, hsub.2.2] at hlay
  omega

/-- Fast address bound: `(c.subPathCtx s).outBase + i < fr` for `s ≤ c.n`, `i < s`. -/
theorem GeneralCtx.subOut_lt_fr {c : GeneralCtx} {s i fr : ℕ}
    (hfr : c.wsBase + generalScratch c.n ≤ fr) (hsn : s ≤ c.n) (hi : i < s) :
    (c.subPathCtx s).outBase + i < fr := by
  have hout := (c.subPathCtx s).outBase_add_s
  have hpm := pathScratch_mono hsn
  have hend := c.pathWsBase_add_scratch
  dsimp only [GeneralCtx.subPathCtx] at hout ⊢; omega

/-- Frontier bound for `c.topPathCtx`. -/
theorem GeneralCtx.topPath_fr_le {c : GeneralCtx} {fr : ℕ}
    (hfr : c.wsBase + generalScratch c.n ≤ fr) :
    c.topPathCtx.wsBase + pathScratch c.topPathCtx.s ≤ fr := by
  dsimp only [GeneralCtx.topPathCtx, generalScratch] at *; omega

/-- Frontier bound for `c.subPathCtx s` when `s ≤ c.n`. -/
theorem GeneralCtx.subPath_fr_le {c : GeneralCtx} {s fr : ℕ}
    (hfr : c.wsBase + generalScratch c.n ≤ fr) (hsn : s ≤ c.n) :
    (c.subPathCtx s).wsBase + pathScratch (c.subPathCtx s).s ≤ fr := by
  have hpm := pathScratch_mono hsn
  have hend := c.pathWsBase_add_scratch
  dsimp only [GeneralCtx.subPathCtx] at *; omega

end GeneralLayout

section ResidualPrograms

/-- One step of `collectResProg`: append `u` to `resVert` iff `k < gDist[x, u]`. -/
@[expose] def collectResStep (d : (GeneralCtx × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let c := d.1.1
  let x := d.1.2.1
  let k := d.1.2.2
  let u := d.2.1
  let cnt := d.2.2
  let dist ← Memory.read (c.gDistBase + x * c.n + u)
  if k < dist then
    Memory.write (c.resVertBase + cnt) u
    pure (u + 1, cnt + 1)
  else
    pure (u + 1, cnt)

/-- Collect all residual vertices `S = {u | k < gDist[x, u]}` into `resVert[0..s-1]` and return
`s = |S|`. -/
@[expose] def collectResProg (d : GeneralCtx × ℕ × ℕ) : Memory.Prog ℕ := do
  let res ← iterate collectResStep d d.1.n (0, 0)
  pure res.2

/-- Inner step of `buildResAdjProg`: populate `resAdj[i, j]` from `adj[resVert[i], resVert[j]]`. -/
@[expose] def buildResAdjInner (d : ((GeneralCtx × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1.1
  let s := d.1.1.2
  let i := d.1.2
  let j := d.2
  let ui ← Memory.read (c.resVertBase + i)
  let uj ← Memory.read (c.resVertBase + j)
  if ui < c.n ∧ uj < c.n then
    let a ← Memory.read (c.adjBase + ui * c.n + uj)
    Memory.write (c.resAdjBase + i * s + j) a
    pure (j + 1)
  else
    Memory.write (c.resAdjBase + i * s + j) 0
    pure (j + 1)

/-- Outer step of `buildResAdjProg`. -/
@[expose] def buildResAdjOuter (d : (GeneralCtx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let _ ← iterate buildResAdjInner d d.1.2 0
  pure (d.2 + 1)

/-- Build the `s × s` induced adjacency matrix of `H = G[resVert[0..s-1]]` at `c.resAdjBase`. -/
@[expose] def buildResAdjProg (d : GeneralCtx × ℕ) : Memory.Prog Unit := do
  let _ ← iterate buildResAdjOuter d d.2 0
  pure ()

/-- One step of `checkConnProg`: check `subDist[0, j] < s`. -/
@[expose] def checkConnStep (d : (GeneralCtx × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let c := d.1.1
  let s := d.1.2
  let j := d.2.1
  let ok := d.2.2
  let dist ← Memory.read ((c.subPathCtx s).distBase + j)
  if dist < s then pure (j + 1, ok) else pure (j + 1, 0)

/-- Return `1` iff `subDist[0, j] < s` for all `j < s` (checking connectivity of `H` after
`floydWarshallProg (c.subPathCtx s)`). -/
@[expose] def checkConnProg (d : GeneralCtx × ℕ) : Memory.Prog ℕ := do
  let res ← iterate checkConnStep d d.2 (0, 1)
  pure res.2

/-- One step of `sumCappedProg`: add `min g[i] ecc_G[resVert[i]]` (guarded by `≤ c.n`). -/
@[expose] def sumCappedStep (d : (GeneralCtx × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let c := d.1.1
  let subOut := d.1.2
  let i := d.2.1
  let acc := d.2.2
  let vi ← Memory.read (c.resVertBase + i)
  let gi ← Memory.read (subOut + i)
  if vi < c.n then
    let ev ← Memory.read (c.gEccBase + vi)
    let cap := if gi ≤ ev then gi else ev
    if cap ≤ c.n then pure (i + 1, acc + cap) else pure (i + 1, acc)
  else
    pure (i + 1, acc)

/-- Compute `∑_{i < s} min (subOut[i]) (gEcc[resVert[i]])`. -/
@[expose] def sumCappedProg (d : GeneralCtx × ℕ) : Memory.Prog ℕ := do
  let res ← iterate sumCappedStep (d.1, (d.1.subPathCtx d.2).outBase) d.2 (0, 0)
  pure res.2

/-- One step of `writeCappedProg`: write `min g[i] ecc_G[resVert[i]]` at `bestOut[resVert[i]]`. -/
@[expose] def writeCappedStep (d : (GeneralCtx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let c := d.1.1
  let subOut := d.1.2
  let i := d.2
  let vi ← Memory.read (c.resVertBase + i)
  let gi ← Memory.read (subOut + i)
  if vi < c.n then
    let ev ← Memory.read (c.gEccBase + vi)
    let cap := if gi ≤ ev then gi else ev
    Memory.write (c.bestOutBase + vi) cap
    pure (i + 1)
  else
    pure (i + 1)

/-- Write `min (subOut[i]) (gEcc[resVert[i]])` to `bestOut[resVert[i]]` for all `i < s`. -/
@[expose] def writeCappedProg (d : GeneralCtx × ℕ) : Memory.Prog Unit := do
  let _ ← iterate writeCappedStep (d.1, (d.1.subPathCtx d.2).outBase) d.2 0
  pure ()

end ResidualPrograms

section ResidualEval

theorem collectResStep_eval (c : GeneralCtx) (x k u cnt : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (collectResStep ((c, x, k), (u, cnt))) =
      (if k < t.mem (c.gDistBase + x * c.n + u) then (u + 1, cnt + 1) else (u + 1, cnt)) ∧
    (Memory.spec 0).clientState t (collectResStep ((c, x, k), (u, cnt))) =
      (if k < t.mem (c.gDistBase + x * c.n + u) then
        ⟨Function.update t.mem (c.resVertBase + cnt) u, t.frontier⟩
      else t) := by
  dsimp only [collectResStep]
  rw [clientResult_bind_read, clientState_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_pure, clientState_bind_write, clientState_pure]
    exact ⟨rfl, rfl⟩
  · rw [clientResult_pure, clientState_pure]
    exact ⟨rfl, rfl⟩

theorem collectResProg_eval (c : GeneralCtx) (x k : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (collectResProg (c, x, k)) =
      ((Memory.spec 0).clientResult s (iterate collectResStep (c, x, k) c.n (0, 0))).2 ∧
    (Memory.spec 0).clientState s (collectResProg (c, x, k)) =
      (Memory.spec 0).clientState s (iterate collectResStep (c, x, k) c.n (0, 0)) := by
  dsimp only [collectResProg]
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem buildResAdjInner_eval_lt (c : GeneralCtx) (s i j : ℕ) (u : Memory.State)
    (hui : u.mem (c.resVertBase + i) < c.n) (huj : u.mem (c.resVertBase + j) < c.n) :
    (Memory.spec 0).clientResult u (buildResAdjInner (((c, s), i), j)) = j + 1 ∧
    (Memory.spec 0).clientState u (buildResAdjInner (((c, s), i), j)) =
      ⟨Function.update u.mem (c.resAdjBase + i * s + j)
        (u.mem (c.adjBase + u.mem (c.resVertBase + i) * c.n + u.mem (c.resVertBase + j))),
       u.frontier⟩ := by
  dsimp only [buildResAdjInner]
  rw [clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read]
  have hcond : u.mem (c.resVertBase + i) < c.n ∧ u.mem (c.resVertBase + j) < c.n := ⟨hui, huj⟩
  simp only [hcond, and_self, ↓reduceIte]
  rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
    clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem buildResAdjOuter_eval (c : GeneralCtx) (s i : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (buildResAdjOuter ((c, s), i)) = i + 1 ∧
    (Memory.spec 0).clientState t (buildResAdjOuter ((c, s), i)) =
      (Memory.spec 0).clientState t (iterate buildResAdjInner ((c, s), i) s 0) := by
  dsimp only [buildResAdjOuter]
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem buildResAdjProg_state (c : GeneralCtx) (s : ℕ) (st : Memory.State) :
    (Memory.spec 0).clientState st (buildResAdjProg (c, s)) =
      (Memory.spec 0).clientState st (iterate buildResAdjOuter (c, s) s 0) := by
  dsimp only [buildResAdjProg]
  rw [clientState_bind, clientState_pure]

theorem checkConnStep_eval (c : GeneralCtx) (s j ok : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (checkConnStep ((c, s), (j, ok))) =
      (if t.mem ((c.subPathCtx s).distBase + j) < s then (j + 1, ok) else (j + 1, 0)) ∧
    (Memory.spec 0).clientState t (checkConnStep ((c, s), (j, ok))) = t := by
  dsimp only [checkConnStep]
  rw [clientResult_bind_read, clientState_bind_read]
  split_ifs <;> rw [clientResult_pure, clientState_pure] <;> exact ⟨rfl, rfl⟩

theorem checkConnProg_eval (c : GeneralCtx) (s : ℕ) (st : Memory.State) :
    (Memory.spec 0).clientResult st (checkConnProg (c, s)) =
      ((Memory.spec 0).clientResult st (iterate checkConnStep (c, s) s (0, 1))).2 ∧
    (Memory.spec 0).clientState st (checkConnProg (c, s)) =
      (Memory.spec 0).clientState st (iterate checkConnStep (c, s) s (0, 1)) := by
  dsimp only [checkConnProg]
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem sumCappedStep_eval (c : GeneralCtx) (subOut i acc : ℕ) (t : Memory.State)
    (hvi : t.mem (c.resVertBase + i) < c.n)
    (hcap : min (t.mem (subOut + i)) (t.mem (c.gEccBase + t.mem (c.resVertBase + i))) ≤ c.n) :
    (Memory.spec 0).clientResult t (sumCappedStep ((c, subOut), (i, acc))) =
      (i + 1, acc + min (t.mem (subOut + i))
        (t.mem (c.gEccBase + t.mem (c.resVertBase + i)))) ∧
    (Memory.spec 0).clientState t (sumCappedStep ((c, subOut), (i, acc))) = t := by
  dsimp only [sumCappedStep]
  rw [clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read]
  simp only [hvi, ↓reduceIte]
  rw [clientResult_bind_read, clientState_bind_read]
  have hmin : (if t.mem (subOut + i) ≤ t.mem (c.gEccBase + t.mem (c.resVertBase + i))
      then t.mem (subOut + i) else t.mem (c.gEccBase + t.mem (c.resVertBase + i))) =
      min (t.mem (subOut + i)) (t.mem (c.gEccBase + t.mem (c.resVertBase + i))) :=
    (min_def _ _).symm
  rw [hmin]
  simp only [hcap, ↓reduceIte]
  rw [clientResult_pure, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem sumCappedProg_eval (c : GeneralCtx) (s : ℕ) (st : Memory.State) :
    (Memory.spec 0).clientResult st (sumCappedProg (c, s)) =
      ((Memory.spec 0).clientResult st
        (iterate sumCappedStep (c, (c.subPathCtx s).outBase) s (0, 0))).2 ∧
    (Memory.spec 0).clientState st (sumCappedProg (c, s)) =
      (Memory.spec 0).clientState st
        (iterate sumCappedStep (c, (c.subPathCtx s).outBase) s (0, 0)) := by
  dsimp only [sumCappedProg]
  rw [clientResult_bind, clientResult_pure, clientState_bind, clientState_pure]
  exact ⟨rfl, rfl⟩

theorem writeCappedStep_eval (c : GeneralCtx) (subOut i : ℕ) (t : Memory.State)
    (hvi : t.mem (c.resVertBase + i) < c.n) :
    (Memory.spec 0).clientResult t (writeCappedStep ((c, subOut), i)) = i + 1 ∧
    (Memory.spec 0).clientState t (writeCappedStep ((c, subOut), i)) =
      ⟨Function.update t.mem (c.bestOutBase + t.mem (c.resVertBase + i))
        (min (t.mem (subOut + i)) (t.mem (c.gEccBase + t.mem (c.resVertBase + i)))),
       t.frontier⟩ := by
  dsimp only [writeCappedStep]
  rw [clientResult_bind_read, clientState_bind_read,
    clientResult_bind_read, clientState_bind_read]
  simp only [hvi, ↓reduceIte]
  rw [clientResult_bind_read, clientState_bind_read,
    clientResult_bind_write, clientState_bind_write, clientResult_pure, clientState_pure]
  exact ⟨rfl, by simp only [min_def]⟩

theorem writeCappedProg_state (c : GeneralCtx) (s : ℕ) (st : Memory.State) :
    (Memory.spec 0).clientState st (writeCappedProg (c, s)) =
      (Memory.spec 0).clientState st
        (iterate writeCappedStep (c, (c.subPathCtx s).outBase) s 0) := by
  dsimp only [writeCappedProg]
  rw [clientState_bind, clientState_pure]

theorem collectResProg_result_le (c : GeneralCtx) (x k : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (collectResProg (c, x, k)) ≤ c.n := by
  have hinv := iterate_invariant_of collectResStep (c, x, k)
    (fun rem (p : ℕ × ℕ) _ => p.1 + rem = c.n ∧ p.2 ≤ p.1)
    (fun rem p t ⟨hsum, hle⟩ => by
      dsimp only [collectResStep]
      rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_write, clientResult_pure]; exact ⟨by omega, by omega⟩
      · rw [clientResult_pure]; exact ⟨by omega, by omega⟩)
    (n := c.n) (a := (0, 0)) (s := s) ⟨Nat.zero_add _, le_rfl⟩
  dsimp only [collectResProg]; rw [clientResult_bind, clientResult_pure]; omega

theorem buildResAdjOuter_result (c : GeneralCtx) (s i : ℕ) (st : Memory.State) :
    (Memory.spec 0).clientResult st (buildResAdjOuter ((c, s), i)) = i + 1 :=
  (buildResAdjOuter_eval c s i st).1

theorem sumCappedProg_result_le (c : GeneralCtx) (s : ℕ) (st : Memory.State) :
    (Memory.spec 0).clientResult st (sumCappedProg (c, s)) ≤ s * c.n := by
  have hinv := iterate_invariant_of sumCappedStep (c, (c.subPathCtx s).outBase)
    (fun rem (p : ℕ × ℕ) _ => p.1 + rem = s ∧ p.2 ≤ p.1 * c.n)
    (fun rem p t ⟨hsum, hle⟩ => by
      dsimp only [sumCappedStep]
      rw [clientResult_bind_read, clientResult_bind_read]
      split_ifs with hv
      · rw [clientResult_bind_read]
        split_ifs <;> rw [clientResult_pure] <;>
          (refine ⟨by omega, ?_⟩; rw [Nat.add_mul, Nat.one_mul]; omega)
      · rw [clientResult_pure]; refine ⟨by omega, ?_⟩
        rw [Nat.add_mul, Nat.one_mul]; omega)
    (n := s) (a := (0, 0)) (s := st) ⟨Nat.zero_add _, by simp⟩
  dsimp only [sumCappedProg]; rw [clientResult_bind, clientResult_pure]
  have h1 : ((Memory.spec 0).clientResult st
      (iterate sumCappedStep (c, (c.subPathCtx s).outBase) s (0, 0))).1 = s := by
    have := hinv.1; omega
  have h2 := hinv.2; rw [h1] at h2; exact h2

end ResidualEval

section ResidualRealization

private theorem collectResStep_realizesBounded :
    RealizesBounded .exact collectResStep
      (WordEncoding.encode (α := (GeneralCtx × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1 ∧ d.1.2.1 < d.1.1.n ∧ d.2.1 < d.1.1.n ∧
        d.2.2 < d.1.1.n)
      (fun _ _ => 0) := by
  unfold collectResStep
  realize
  all_goals
    obtain ⟨⟨_, hfit⟩, hx, hu, hcnt⟩ := h
    apply hfit.of_le
    first
    | exact (le_of_lt (GeneralCtx.gDist_lt_fr le_rfl hx hu)).trans (by omega)
    | exact (le_of_lt (GeneralCtx.resVert_lt_fr le_rfl hcnt)).trans (by omega)
    | (have := List.mul_add_lt_sq hx hu
       dsimp only [GeneralCtx.gDistBase, generalScratch] at *; omega)

theorem collectResProg_realizesBounded :
    RealizesBounded .exact collectResProg
      (WordEncoding.encode (α := GeneralCtx × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => GeneralCtxFits w d.1 ∧ d.2.1 < d.1.n) (fun _ _ => 0) := by
  unfold collectResProg
  realize [collectResStep_realizesBounded]
  refine iterationSafe_of_stepInv _ _ w d
    (fun rem (p : ℕ × ℕ) _ => p.1 + rem = d.1.n ∧ p.2 ≤ p.1) ?_ ⟨Nat.zero_add _, le_rfl⟩
  intro rem p t ⟨hsum, hle⟩
  refine ⟨⟨h.1, h.2, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
  dsimp only [collectResStep]; rw [clientResult_bind_read]
  split_ifs
  · rw [clientResult_bind_write, clientResult_pure]; exact ⟨by omega, by omega⟩
  · rw [clientResult_pure]; exact ⟨by omega, by omega⟩

private theorem buildResAdjInner_realizesBounded :
    RealizesBounded .exact buildResAdjInner
      (WordEncoding.encode (α := ((GeneralCtx × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1.1 ∧ d.1.1.2 ≤ d.1.1.1.n ∧ d.1.2 < d.1.1.2 ∧
        d.2 < d.1.1.2)
      (fun _ _ => 0) := by
  unfold buildResAdjInner
  realize
  all_goals
    obtain ⟨⟨hdisj, hfit⟩, hsn, hi, hj⟩ := h
    apply hfit.of_le
    first
    | exact (le_of_lt (GeneralCtx.resVert_lt_fr le_rfl (lt_of_lt_of_le hi hsn))).trans (by omega)
    | exact (le_of_lt (GeneralCtx.resVert_lt_fr le_rfl (lt_of_lt_of_le hj hsn))).trans (by omega)
    | exact (le_of_lt (GeneralCtx.resAdj_lt_fr le_rfl hsn hi hj)).trans (by omega)
    | (have h1 := List.mul_add_lt_sq hi hj
       have h2 : d.1.1.2 * d.1.1.2 ≤ d.1.1.1.n * d.1.1.1.n := Nat.mul_le_mul hsn hsn
       dsimp only [GeneralCtx.resAdjBase, GeneralCtx.resVertBase, GeneralCtx.bestOutBase,
         GeneralCtx.gEccBase, GeneralCtx.gDistBase, generalScratch] at *; omega)
    | (have hui : s.mem (d.1.1.1.resVertBase + d.1.2) < d.1.1.1.n := by omega
       have huj : s.mem (d.1.1.1.resVertBase + d.2) < d.1.1.1.n := by omega
       have h1 := List.mul_add_lt_sq hui huj
       dsimp only [generalScratch] at *; omega)

private theorem buildResAdjOuter_realizesBounded :
    RealizesBounded .exact buildResAdjOuter
      (WordEncoding.encode (α := (GeneralCtx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1 ∧ d.1.2 ≤ d.1.1.n ∧ d.2 < d.1.2) (fun _ _ => 0) := by
  unfold buildResAdjOuter
  realize [buildResAdjInner_realizesBounded]
  · refine iterationSafe_of_stepInv _ _ w d (fun rem (j : ℕ) _ => j + rem = d.1.2) ?_
      (Nat.zero_add _)
    intro rem j t hsum
    refine ⟨⟨h.1, h.2.1, h.2.2, by dsimp only; omega⟩, ?_⟩
    dsimp only [buildResAdjInner]; rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]; omega
    · rw [clientResult_bind_write, clientResult_pure]; omega
  · obtain ⟨⟨_, hfit⟩, hsn, hi⟩ := h
    apply hfit.of_le; dsimp only [generalScratch]; omega

theorem buildResAdjProg_realizesBounded :
    RealizesBounded .exact buildResAdjProg
      (WordEncoding.encode (α := GeneralCtx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => GeneralCtxFits w d.1 ∧ d.2 ≤ d.1.n) (fun d _ => d.2) := by
  unfold buildResAdjProg
  realize [buildResAdjOuter_realizesBounded]
  · refine iterationSafe_of_stepInv _ _ w d (fun rem (i : ℕ) _ => i + rem = d.2) ?_ (Nat.zero_add _)
    intro rem i t hsum
    refine ⟨⟨h.1, h.2, by dsimp only; omega⟩, ?_⟩
    rw [buildResAdjOuter_result]; omega
  · simp [iterationWork_zero]

private theorem checkConnStep_realizesBounded :
    RealizesBounded .exact checkConnStep
      (WordEncoding.encode (α := (GeneralCtx × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1 ∧ d.1.2 ≤ d.1.1.n ∧ d.2.1 < d.1.2)
      (fun _ _ => 0) := by
  unfold checkConnStep
  realize
  all_goals
    obtain ⟨⟨_, hfit⟩, hsn, hj⟩ := h
    apply hfit.of_le
    first
    | exact (le_of_lt (GeneralCtx.subDist0_lt_fr le_rfl hsn hj)).trans (by omega)
    | (have hlay := (d.1.1.subPathCtx d.1.2).layout_spec
       have hsub := d.1.1.subPathCtx_spec d.1.2
       have hglay := d.1.1.layout_spec
       omega)

theorem checkConnProg_realizesBounded :
    RealizesBounded .exact checkConnProg
      (WordEncoding.encode (α := GeneralCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => GeneralCtxFits w d.1 ∧ d.2 ≤ d.1.n) (fun _ _ => 0) := by
  unfold checkConnProg
  realize [checkConnStep_realizesBounded]
  · exact h.1.2.of_le (by omega)
  · refine iterationSafe_of_stepInv _ _ w d (fun rem (p : ℕ × ℕ) _ => p.1 + rem = d.2) ?_
      (show (0, 1).1 + d.2 = d.2 from Nat.zero_add _)
    intro rem p t hsum
    refine ⟨⟨h.1, h.2, by dsimp only; omega⟩, ?_⟩
    dsimp only [checkConnStep]; rw [clientResult_bind_read]
    split_ifs <;> simp only [clientResult_pure] <;> omega

private theorem sumCappedStep_realizesBounded :
    RealizesBounded .exact sumCappedStep
      (WordEncoding.encode (α := (GeneralCtx × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1 ∧ d.2.1 < d.1.1.n ∧
        d.1.2 + d.2.1 < d.1.1.wsBase + generalScratch d.1.1.n ∧
        d.2.2 ≤ d.2.1 * d.1.1.n)
      (fun _ _ => 0) := by
  unfold sumCappedStep
  realize
  all_goals
    obtain ⟨⟨_, hfit⟩, hi, hout, hacc⟩ := h
    apply hfit.of_le
    first
    | exact (le_of_lt (GeneralCtx.resVert_lt_fr le_rfl hi)).trans (by omega)
    | exact (le_of_lt hout).trans (by omega)
    | (have h1 : (d.2.1 + 1) * d.1.1.n ≤ d.1.1.n * d.1.1.n := Nat.mul_le_mul_right d.1.1.n hi
       rw [Nat.add_mul, Nat.one_mul] at h1
       dsimp only [GeneralCtx.gEccBase, GeneralCtx.gDistBase, generalScratch] at *
       (try split_ifs at *) <;> omega)

theorem sumCappedProg_realizesBounded :
    RealizesBounded .exact sumCappedProg
      (WordEncoding.encode (α := GeneralCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => GeneralCtxFits w d.1 ∧ d.2 ≤ d.1.n) (fun _ _ => 0) := by
  unfold sumCappedProg
  realize [sumCappedStep_realizesBounded]
  obtain ⟨⟨hdisj, hfit⟩, hsn⟩ := h
  have h2 : d.2 * d.2 ≤ d.1.n * d.1.n := Nat.mul_le_mul hsn hsn
  have h3 : d.2 * d.2 * d.2 ≤ d.1.n * d.1.n * d.1.n := Nat.mul_le_mul h2 hsn
  have hpm := pathScratch_mono hsn
  have hglay := d.1.layout_spec
  have hsub := d.1.subPathCtx_spec d.2
  have hlay := (d.1.subPathCtx d.2).layout_spec
  rw [hsub.1, hsub.2.2] at hlay
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (p : ℕ × ℕ) _ => p.1 + rem = d.2 ∧ p.2 ≤ p.1 * d.1.n) ?_
    ⟨Nat.zero_add _, by simp⟩
  intro rem p t ⟨hsum, hacc⟩
  have hi : p.1 < d.2 := by omega
  refine ⟨⟨?_, ⟨hdisj, hfit⟩, lt_of_lt_of_le hi hsn,
    GeneralCtx.subOut_lt_fr le_rfl hsn hi, hacc⟩, ?_⟩
  · repeat' apply And.intro
    all_goals
      apply hfit.of_le
      (try dsimp only); omega
  · dsimp only [sumCappedStep]; rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs <;> rw [clientResult_pure] <;>
        (refine ⟨by omega, ?_⟩; rw [Nat.add_mul, Nat.one_mul]; omega)
    · rw [clientResult_pure]; refine ⟨by omega, ?_⟩; rw [Nat.add_mul, Nat.one_mul]; omega

private theorem writeCappedStep_realizesBounded :
    RealizesBounded .exact writeCappedStep
      (WordEncoding.encode (α := (GeneralCtx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => GeneralCtxFits w d.1.1 ∧ d.2 < d.1.1.n ∧
        d.1.2 + d.2 < d.1.1.wsBase + generalScratch d.1.1.n)
      (fun _ _ => 0) := by
  unfold writeCappedStep
  realize
  all_goals
    obtain ⟨⟨_, hfit⟩, hi, hout⟩ := h
    apply hfit.of_le
    first
    | exact (le_of_lt (GeneralCtx.resVert_lt_fr le_rfl hi)).trans (by omega)
    | exact (le_of_lt hout).trans (by omega)
    | (dsimp only [GeneralCtx.bestOutBase, GeneralCtx.gEccBase, GeneralCtx.gDistBase,
         generalScratch] at *; omega)

theorem writeCappedProg_realizesBounded :
    RealizesBounded .exact writeCappedProg
      (WordEncoding.encode (α := GeneralCtx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => GeneralCtxFits w d.1 ∧ d.2 ≤ d.1.n) (fun _ _ => 0) := by
  unfold writeCappedProg
  realize [writeCappedStep_realizesBounded]
  obtain ⟨⟨hdisj, hfit⟩, hsn⟩ := h
  have h2 : d.2 * d.2 ≤ d.1.n * d.1.n := Nat.mul_le_mul hsn hsn
  have h3 : d.2 * d.2 * d.2 ≤ d.1.n * d.1.n * d.1.n := Nat.mul_le_mul h2 hsn
  have hpm := pathScratch_mono hsn
  have hglay := d.1.layout_spec
  have hsub := d.1.subPathCtx_spec d.2
  have hlay := (d.1.subPathCtx d.2).layout_spec
  rw [hsub.1, hsub.2.2] at hlay
  refine iterationSafe_of_stepInv _ _ w _ (fun rem (i : ℕ) _ => i + rem = d.2) ?_ (Nat.zero_add _)
  intro rem i t hsum
  have hi : i < d.2 := by omega
  refine ⟨⟨?_, ⟨hdisj, hfit⟩, lt_of_lt_of_le hi hsn, GeneralCtx.subOut_lt_fr le_rfl hsn hi⟩, ?_⟩
  · repeat' apply And.intro
    all_goals
      apply hfit.of_le
      (try dsimp only); omega
  · dsimp only [writeCappedStep]; rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]; omega
    · rw [clientResult_pure]; omega

end ResidualRealization

section ResidualMemoryCost

theorem memoryCost_collectResProg_le (c : GeneralCtx) (x k : ℕ) (s : Memory.State) :
    memoryCost (collectResProg (c, x, k)) s ≤ 2 * c.n := by
  have hst : ∀ (p : ℕ × ℕ) t, memoryCost (collectResStep ((c, x, k), p)) t ≤ 2 := fun _ _ => by
    unfold collectResStep
    refine (memoryCost_read_bind_le fun _ _ => memoryCost_ite_le (k := 1)
      (memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)
      ((memoryCost_pure _ _).le.trans (Nat.zero_le 1))).trans (by omega)
  unfold collectResProg
  exact (memoryCost_bind_le (memoryCost_iterate_le_of collectResStep 2 (c, x, k) hst c.n (0, 0) s)
    fun _ _ => (memoryCost_pure _ _).le).trans (by omega)

theorem memoryCost_buildResAdjProg_le (c : GeneralCtx) (s : ℕ) (st : Memory.State) :
    memoryCost (buildResAdjProg (c, s)) st ≤ 4 * (s * s) := by
  have hin : ∀ (i j : ℕ) u, memoryCost (buildResAdjInner (((c, s), i), j)) u ≤ 4 := fun _ _ _ => by
    unfold buildResAdjInner
    refine (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (k := 2)
        (memoryCost_read_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)
        ((memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le).trans
          (by omega))).trans (by omega)
  have hout : ∀ (i : ℕ) t, memoryCost (buildResAdjOuter ((c, s), i)) t ≤ 4 * s := fun i t => by
    unfold buildResAdjOuter
    exact (memoryCost_bind_le
      (memoryCost_iterate_le_of buildResAdjInner 4 ((c, s), i) (hin i) s 0 t)
      fun _ _ => (memoryCost_pure _ _).le).trans (by omega)
  unfold buildResAdjProg
  exact (memoryCost_bind_le (memoryCost_iterate_le_of buildResAdjOuter (4 * s) (c, s) hout s 0 st)
    fun _ _ => (memoryCost_pure _ _).le).trans (by nlinarith)

theorem memoryCost_checkConnProg_le (c : GeneralCtx) (s : ℕ) (st : Memory.State) :
    memoryCost (checkConnProg (c, s)) st ≤ s := by
  have hst : ∀ (p : ℕ × ℕ) t, memoryCost (checkConnStep ((c, s), p)) t ≤ 1 := fun _ _ => by
    unfold checkConnStep
    exact memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (k := 0) (memoryCost_pure _ _).le (memoryCost_pure _ _).le
  unfold checkConnProg
  exact (memoryCost_bind_le (memoryCost_iterate_le_of checkConnStep 1 (c, s) hst s (0, 1) st)
    fun _ _ => (memoryCost_pure _ _).le).trans (by omega)

theorem memoryCost_sumCappedProg_le (c : GeneralCtx) (s : ℕ) (st : Memory.State) :
    memoryCost (sumCappedProg (c, s)) st ≤ 3 * s := by
  have hst : ∀ (p : ℕ × ℕ) t,
      memoryCost (sumCappedStep ((c, (c.subPathCtx s).outBase), p)) t ≤ 3 := fun _ _ => by
    unfold sumCappedStep
    refine (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (k := 1)
        (memoryCost_read_bind_le fun _ _ =>
          memoryCost_ite_le (k := 0) (memoryCost_pure _ _).le (memoryCost_pure _ _).le)
        ((memoryCost_pure _ _).le.trans (Nat.zero_le 1))).trans (by omega)
  unfold sumCappedProg
  exact (memoryCost_bind_le
    (memoryCost_iterate_le_of sumCappedStep 3 (c, (c.subPathCtx s).outBase) hst s (0, 0) st)
    fun _ _ => (memoryCost_pure _ _).le).trans (by omega)

theorem memoryCost_writeCappedProg_le (c : GeneralCtx) (s : ℕ) (st : Memory.State) :
    memoryCost (writeCappedProg (c, s)) st ≤ 4 * s := by
  have hst : ∀ (i : ℕ) t,
      memoryCost (writeCappedStep ((c, (c.subPathCtx s).outBase), i)) t ≤ 4 := fun _ _ => by
    unfold writeCappedStep
    refine (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le (k := 2)
        (memoryCost_read_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ _ => (memoryCost_pure _ _).le)
        ((memoryCost_pure _ _).le.trans (Nat.zero_le 2))).trans (by omega)
  unfold writeCappedProg
  exact (memoryCost_bind_le
    (memoryCost_iterate_le_of writeCappedStep 4 (c, (c.subPathCtx s).outBase) hst s 0 st)
    fun _ _ => (memoryCost_pure _ _).le).trans (by omega)

end ResidualMemoryCost

section ResidualValidHistory

theorem validHistory_collectResProg {w x k : ℕ} {c : GeneralCtx} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hfit : GeneralCtxFits w c) (hx : x < c.n)
    (hfr : c.wsBase + generalScratch c.n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (collectResProg (c, x, k))) := by
  have hfit_n : Fits w c.n := hfit.2.of_le (by dsimp only [generalScratch]; omega)
  have hloop : ∀ (rem u cnt : ℕ) (t : Memory.State), u + rem = c.n → cnt ≤ u →
      Memory.WellFormed w t → c.wsBase + generalScratch c.n ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate collectResStep (c, x, k) rem (u, cnt))) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ r ih =>
      intro u cnt t hsum hle hwft hfrt
      have hu : u < c.n := by omega
      have hcnt : cnt < c.n := by omega
      have hst : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (collectResStep ((c, x, k), (u, cnt)))) := by
        unfold collectResStep; dsimp only
        refine validHistory_read_bind (c.gDist_lt_fr hfrt hx hu) ?_
        split_ifs
        · exact validHistory_write_bind (c.resVert_lt_fr hfrt hcnt)
            (hfit_n.of_le (by omega)) (validHistory_pure _ _ _)
        · exact validHistory_pure _ _ _
      refine validHistory_bind_step hst ?_
      rw [clientResult_width, clientState_width]
      set r1 := (Memory.spec 0).clientResult t (collectResStep ((c, x, k), (u, cnt)))
      have hres : r1.1 = u + 1 ∧ r1.2 ≤ u + 1 := by
        dsimp only [r1, collectResStep]; rw [clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientResult_pure]; exact ⟨rfl, by omega⟩
        · rw [clientResult_pure]; exact ⟨rfl, by omega⟩
      have hprod : (r1.1, r1.2) = r1 := by rcases r1 with ⟨_, _⟩; rfl
      rw [← hprod]
      exact ih r1.1 r1.2 _ (by omega) (by omega) (wellFormed_clientState hwft hst)
        (hfrt.trans (Memory.frontier_le_clientState (w := 0) _ _))
  unfold collectResProg
  exact validHistory_bind_step (hloop c.n 0 0 s (Nat.zero_add _) le_rfl hwf hfr)
    (validHistory_pure _ _ _)

theorem validHistory_buildResAdjProg {w s : ℕ} {c : GeneralCtx} {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hfit : GeneralCtxFits w c) (hsn : s ≤ c.n)
    (hfr : c.wsBase + generalScratch c.n ≤ st.frontier) :
    (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st (buildResAdjProg (c, s))) := by
  unfold buildResAdjProg
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun t => Memory.WellFormed w t ∧ c.wsBase + generalScratch c.n ≤ t.frontier)
      s 0 (fun i hi t ht => ⟨?_, buildResAdjOuter_result c s i t⟩) ⟨hwf, hfr⟩)
    (validHistory_pure _ _ _)
  unfold buildResAdjOuter
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun u => Memory.WellFormed w u ∧ c.wsBase + generalScratch c.n ≤ u.frontier)
      s 0 (fun j hj u hu => ⟨?_, ?_⟩) ht)
    (validHistory_pure _ _ _)
  · unfold buildResAdjInner; dsimp only
    refine validHistory_read_bind (c.resVert_lt_fr hu.2 (by omega)) ?_
    refine validHistory_read_bind (c.resVert_lt_fr hu.2 (by omega)) ?_
    split_ifs with hguard
    · refine validHistory_read_bind (c.adj_lt_fr hfit.1 hu.2 hguard.1 hguard.2) ?_
      exact validHistory_write_bind (c.resAdj_lt_fr hu.2 hsn (by omega) (by omega))
        (hu.1.2 _) (validHistory_pure _ _ _)
    · exact validHistory_write_bind (c.resAdj_lt_fr hu.2 hsn (by omega) (by omega))
        (fits_zero w) (validHistory_pure _ _ _)
  · unfold buildResAdjInner; rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
    · rw [clientResult_bind_write, clientResult_pure]

theorem validHistory_checkConnProg {w s : ℕ} {c : GeneralCtx} {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hsn : s ≤ c.n)
    (hfr : c.wsBase + generalScratch c.n ≤ st.frontier) :
    (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (checkConnProg (c, s))) := by
  unfold checkConnProg
  refine validHistory_bind_step
    (validHistory_iterate_fst
      (Inv := fun t => Memory.WellFormed w t ∧ c.wsBase + generalScratch c.n ≤ t.frontier)
      s 0 1 (fun j hj ok t ht => ⟨?_, ?_⟩) ⟨hwf, hfr⟩)
    (validHistory_pure _ _ _)
  · unfold checkConnStep; dsimp only
    refine validHistory_read_bind (c.subDist0_lt_fr ht.2 hsn (by omega)) ?_
    split_ifs <;> exact validHistory_pure _ _ _
  · unfold checkConnStep; rw [clientResult_bind_read]; split_ifs <;> rfl

theorem validHistory_sumCappedProg {w s : ℕ} {c : GeneralCtx} {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hsn : s ≤ c.n)
    (hfr : c.wsBase + generalScratch c.n ≤ st.frontier) :
    (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (sumCappedProg (c, s))) := by
  unfold sumCappedProg; dsimp only
  refine validHistory_bind_step
    (validHistory_iterate_fst
      (Inv := fun t => Memory.WellFormed w t ∧ c.wsBase + generalScratch c.n ≤ t.frontier)
      s 0 0 (fun i hi acc t ht => ⟨?_, ?_⟩) ⟨hwf, hfr⟩)
    (validHistory_pure _ _ _)
  · unfold sumCappedStep; dsimp only
    refine validHistory_read_bind (c.resVert_lt_fr ht.2 (by omega)) ?_
    refine validHistory_read_bind (c.subOut_lt_fr ht.2 hsn (by omega)) ?_
    split_ifs with hvi
    · refine validHistory_read_bind (c.gEcc_lt_fr ht.2 hvi) ?_
      split_ifs <;> exact validHistory_pure _ _ _
    · exact validHistory_pure _ _ _
  · unfold sumCappedStep; rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]; dsimp only; split_ifs <;> rfl
    · rfl

theorem validHistory_writeCappedProg {w s : ℕ} {c : GeneralCtx} {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hsn : s ≤ c.n)
    (hfr : c.wsBase + generalScratch c.n ≤ st.frontier) :
    (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st (writeCappedProg (c, s))) := by
  unfold writeCappedProg; dsimp only
  refine validHistory_bind_step
    (validHistory_iterate_nat
      (Inv := fun t => Memory.WellFormed w t ∧ c.wsBase + generalScratch c.n ≤ t.frontier)
      s 0 (fun i hi t ht => ⟨?_, ?_⟩) ⟨hwf, hfr⟩)
    (validHistory_pure _ _ _)
  · unfold writeCappedStep; dsimp only
    refine validHistory_read_bind (c.resVert_lt_fr ht.2 (by omega)) ?_
    refine validHistory_read_bind (c.subOut_lt_fr ht.2 hsn (by omega)) ?_
    split_ifs with hvi
    · refine validHistory_read_bind (c.gEcc_lt_fr ht.2 hvi) ?_
      refine validHistory_write_bind (c.bestOut_lt_fr ht.2 hvi) ?_ (validHistory_pure _ _ _)
      split_ifs <;> exact ht.1.2 _
    · exact validHistory_pure _ _ _
  · unfold writeCappedStep; rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read, clientResult_bind_write, clientResult_pure]
    · rw [clientResult_pure]

end ResidualValidHistory

end Papers.arxiv_2605_20526
