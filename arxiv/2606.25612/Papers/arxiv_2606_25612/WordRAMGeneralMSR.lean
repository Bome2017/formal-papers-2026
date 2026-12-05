module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25612.WordRAMDireachability
public import Papers.arxiv_2606_25612.WordRAMGeneralMSRLift
public import Papers.arxiv_2606_25612.WordRAMWitnessProgram
public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
import Mathlib.Tactic.Ring

/-!
# General-Graph Multi-Source Reachability Word-RAM Subroutine

This module assembles the reusable deterministic, width-blind Word-RAM general-graph multi-source
reachability subroutine `msrCode mm : Code .standard (r + 64)` by composing:

1. `pow2CeilCode`: computes the padded power-of-two size `N = 2 ^ Nat.clog 2 n` in `O(log n)`.
2. `adjToCSRCode`: converts the dense `n × n` adjacency matrix to CSR form in `O(n^2)`.
3. `Cslib.Algorithms.WordRAM.DFS.sccIndexCode`: Kosaraju's SCC algorithm in `O(n + n^2)`
   (reused from `CslibFrontier`).
4. `fillBlockCode` + `buildCondCode`: constructs the padded condensation DAG
   `padDigraph N _ (condensationDigraph G)` and `sccHasInternalEdge G` in `O(n^2 + N^2)`.
5. `mapSourcesCode`: maps sources `S i` to SCC indices in `O(a)`.
6. `direachReachCode mm`: computes exact condensation-DAG reachability via Lemma 2.1 and
   Lemma 2.2 in `O(N^{ω(σ)} log N + N * a)`.
7. `liftReachCode`: lifts condensation reachability back to exact non-reflexive reachability in
   `G` in `O(a * n)`.

## Main definitions

* `Papers.arxiv_2606_25612.MSRInstance`: general-graph multi-source reachability instance with
  `1 ≤ a ≤ ⌈n^σ⌉`, `1 ≤ n`, adjacency matrix `adjMat`, and source map `S : Fin a → Fin n`.
* `Papers.arxiv_2606_25612.encodeMSRInput`, `Papers.arxiv_2606_25612.encodeMSROutput`: flat
  list encodings for Word-RAM `Program.ComputesListInTime`.
* `Papers.arxiv_2606_25612.msrCode`: compiled Word-RAM general-graph multi-source reachability
  subroutine.

## Main results

* `Papers.arxiv_2606_25612.msrCode_spec`: exact functional correctness, instruction budget, and
  memory frame of `msrCode mm` on any general digraph `G` and source list `S`.
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM
open Cslib.Algorithms.Lean.DFS
open Cslib.Algorithms.WordRAM.DFS

/-! ### Instance representation and flat list encodings -/

/-- General-graph multi-source reachability instance (`main.tex:372-374`): `1 ≤ n` vertices,
`1 ≤ a ≤ ⌈n^σ⌉` sources `S : Fin a → Fin n`, and an arbitrary directed graph given by its Boolean
adjacency matrix `adjMat : Matrix (Fin n) (Fin n) Bool`. -/
structure MSRInstance (σ : ℝ) where
  /-- Number of source vertices. -/
  a : ℕ
  /-- Number of vertices in the directed graph. -/
  n : ℕ
  ha : 1 ≤ a
  hn : 1 ≤ n
  ha_le : a ≤ Nat.ceil ((n : ℝ) ^ σ)
  /-- Boolean adjacency matrix of the directed graph. -/
  adjMat : Matrix (Fin n) (Fin n) Bool
  /-- Indexed family of source vertices. -/
  S : Fin a → Fin n

/-- The `Digraph (Fin inst.n)` defined by `inst.adjMat`. -/
@[expose] def MSRInstance.digraph {σ : ℝ} (inst : MSRInstance σ) : Digraph (Fin inst.n) where
  Adj u v := inst.adjMat u v = true

/-- Adjacency characterization of `MSRInstance.digraph`. -/
theorem MSRInstance.digraph_adj_iff {σ : ℝ} (inst : MSRInstance σ) (u v : Fin inst.n) :
    inst.digraph.Adj u v ↔ inst.adjMat u v = true :=
  Iff.rfl

/-- Constructive decidability of `inst.digraph.Adj`. -/
instance instDecidableRelMSRDigraph {σ : ℝ} (inst : MSRInstance σ) :
    DecidableRel inst.digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (inst.adjMat u v = true))

/-- Exact `a × n` non-reflexive reachability matrix of `inst`. -/
@[expose] def MSRInstance.reachMatrix {σ : ℝ} (inst : MSRInstance σ) :
    Matrix (Fin inst.a) (Fin inst.n) Bool :=
  Matrix.of fun i v ↦ decide (Reachable inst.digraph (inst.S i) v)

/-- Entry characterization of `MSRInstance.reachMatrix`. -/
theorem MSRInstance.reachMatrix_apply {σ : ℝ} (inst : MSRInstance σ) (i : Fin inst.a)
    (v : Fin inst.n) :
    inst.reachMatrix i v = decide (Reachable inst.digraph (inst.S i) v) := rfl

/-- Flat input encoding `[a, n] ++ flatBoolMat inst.adjMat ++ [S 0, ..., S (a - 1)]`. -/
@[expose] def encodeMSRInput {σ : ℝ} (inst : MSRInstance σ) : List ℕ :=
  inst.a :: inst.n :: (flatBoolMat inst.adjMat ++ (List.finRange inst.a).map fun i ↦ (inst.S i).val)

/-- Cons-list expansion of `encodeMSRInput`. -/
theorem encodeMSRInput_eq_cons {σ : ℝ} (inst : MSRInstance σ) :
    encodeMSRInput inst =
      inst.a :: inst.n ::
        (flatBoolMat inst.adjMat ++ (List.finRange inst.a).map fun i ↦ (inst.S i).val) := rfl

/-- Flat row-major `0/1` encoding of the `a × n` reachability matrix `inst.reachMatrix`. -/
@[expose] def encodeMSROutput {σ : ℝ} (inst : MSRInstance σ) : List ℕ :=
  flatBoolMat inst.reachMatrix

/-- Equivalence of `encodeMSROutput` with `flatBoolMat inst.reachMatrix`. -/
theorem encodeMSROutput_eq_flatBoolMat {σ : ℝ} (inst : MSRInstance σ) :
    encodeMSROutput inst = flatBoolMat inst.reachMatrix := rfl

/-! ### Register allocation, scratch layout, and compiled `msrCode` -/

/-- Caller register `l` (`0 ≤ l < 28`) inside the `Fin (r + 64)` frame of `msrCode`, disjoint from
all callee registers `0 .. r + 35`. -/
@[expose] def mReg (r : ℕ) (l : Fin 28) : Fin (r + 64) :=
  ⟨r + 36 + l.val, by omega⟩

/-- Numeric index of caller register `mReg r l`. -/
theorem mReg_val (r : ℕ) (l : Fin 28) : (mReg r l).val = r + 36 + l.val := rfl

theorem mReg_eq_iff {r : ℕ} {l₁ l₂ : Fin 28} : mReg r l₁ = mReg r l₂ ↔ l₁ = l₂ := by
  constructor
  · intro h; ext; have := congrArg Fin.val h; simp only [mReg] at this; omega
  · rintro rfl; rfl

/-- Embed a callee register file `Fin m` (`m ≤ r + 36`) into the low slice of `Fin (r + 64)`. -/
@[expose] def embedM (r m : ℕ) (hm : m ≤ r + 36) : Fin m → Fin (r + 64) :=
  fun j ↦ ⟨j.val, by omega⟩

theorem embedM_injective {r m : ℕ} (hm : m ≤ r + 36) : Function.Injective (embedM r m hm) := by
  intro i j h; ext; simpa [embedM] using congrArg Fin.val h

theorem embedM_ne_mReg {r m : ℕ} (hm : m ≤ r + 36) (j : Fin m) (l : Fin 28) :
    embedM r m hm j ≠ mReg r l := by
  intro h; have := congrArg Fin.val h; simp only [embedM, mReg] at this; omega

/-- Total scratch words starting at `wb` required by `msrCode mm` on `a` sources and `n`
vertices. -/
@[expose] def msrScratch {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    (a n : ℕ) : ℕ :=
  let N := 2 ^ Nat.clog 2 n
  (10 * n + 3 + 2 * (n * n)) + N + N * N + a + a * N + direachScratch mm a N

/-- Additive breakdown of `msrScratch`. -/
theorem msrScratch_eq_add {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    (a n : ℕ) :
    msrScratch mm a n =
      (10 * n + 3 + 2 * (n * n)) + 2 ^ Nat.clog 2 n + 2 ^ Nat.clog 2 n * 2 ^ Nat.clog 2 n + a +
        a * 2 ^ Nat.clog 2 n + direachScratch mm a (2 ^ Nat.clog 2 n) := rfl

/-- Word-width envelope sufficient for all addresses and intermediate values of `msrCode mm`. -/
@[expose] def msrWordBound {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    (a n wb : ℕ) : ℕ :=
  let N := 2 ^ Nat.clog 2 n
  wb + msrScratch mm a n + N ^ 3 + 2 * (a * N) + 2 * N + n * n + 64

/-- Additive breakdown of `msrWordBound`. -/
theorem msrWordBound_eq_sum {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    (a n wb : ℕ) :
    msrWordBound mm a n wb =
      wb + msrScratch mm a n + (2 ^ Nat.clog 2 n) ^ 3 + 2 * (a * 2 ^ Nat.clog 2 n) +
        2 * 2 ^ Nat.clog 2 n + n * n + 64 := rfl

/-- `wb + 64` fits inside `msrWordBound`. -/
theorem msrWordBound_ge_wb_add {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    (a n wb : ℕ) : wb + 64 ≤ msrWordBound mm a n wb := by
  dsimp only [msrWordBound]; omega

/-- Total Word-RAM instruction bound of `msrCode mm` on `a` sources and `n` vertices. -/
@[expose] def msrTime (T : ℕ → ℕ) (a n : ℕ) : ℕ :=
  let k := Nat.clog 2 n
  let N := 2 ^ k
  (3 * k + 5) + 17 + (6 + (n * (n * 11 + 10) + 8)) + (24 + (220 * n + 92 * (n * n) + 42)) +
    (3 + (N * 5 + 4)) + (3 + (N * N * 5 + 4)) + (6 + (n * (n * 19 + 10) + 5)) +
    (4 + (a * 9 + 4)) + (6 + direachReachTime T a k) + (8 + (a * (n * 11 + 12) + 4))

/-- Additive breakdown of `msrTime`. -/
theorem msrTime_eq_sum (T : ℕ → ℕ) (a n : ℕ) :
    msrTime T a n =
      (3 * Nat.clog 2 n + 5) + 17 + (6 + (n * (n * 11 + 10) + 8)) +
        (24 + (220 * n + 92 * (n * n) + 42)) + (3 + (2 ^ Nat.clog 2 n * 5 + 4)) +
        (3 + (2 ^ Nat.clog 2 n * 2 ^ Nat.clog 2 n * 5 + 4)) + (6 + (n * (n * 19 + 10) + 5)) +
        (4 + (a * 9 + 4)) + (6 + direachReachTime T a (Nat.clog 2 n)) +
        (8 + (a * (n * 11 + 12) + 4)) := rfl

/-- `msrTime T a n` is monotone in the source count `a`. -/
theorem msrTime_mono_a {T : ℕ → ℕ} {a₁ a₂ n : ℕ} (h : a₁ ≤ a₂) :
    msrTime T a₁ n ≤ msrTime T a₂ n := by
  unfold msrTime
  dsimp only
  have h1 : a₁ * 9 ≤ a₂ * 9 := Nat.mul_le_mul_right 9 h
  have h2 : a₁ * (n * 11 + 12) ≤ a₂ * (n * 11 + 12) := Nat.mul_le_mul_right _ h
  have h3 := direachReachTime_mono_a (T := T) (k := Nat.clog 2 n) h
  omega

private def msrLayoutCode (r : ℕ) : Code .standard (r + 64) :=
  let rA := mReg r 0; let rN := mReg r 1; let rWB := mReg r 5
  let rPadN := mReg r 6; let rMc := mReg r 7; let rComp := mReg r 8
  let rInt := mReg r 9; let rCondG := mReg r 10; let rCondS := mReg r 11
  let rCondR := mReg r 12; let rDirScr := mReg r 13
  let r0 := mReg r 14; let r1 := mReg r 15; let rNN := mReg r 16; let rT := mReg r 17
  ram[
    r0 ← #0;
    r1 ← #1;
    rMc ← rN * rN;
    rT ← #9;
    rT ← rT * rN;
    rComp ← rWB + rT;
    rT ← #3;
    rComp ← rComp + rT;
    rComp ← rComp + rMc;
    rComp ← rComp + rMc;
    rInt ← rComp + rN;
    rCondG ← rInt + rPadN;
    rNN ← rPadN * rPadN;
    rCondS ← rCondG + rNN;
    rCondR ← rCondS + rA;
    rT ← rA * rPadN;
    rDirScr ← rCondR + rT
  ]

private def msrPrepCSRCode (r : ℕ) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩
  let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩
  let c3 : Fin (r + 64) := ⟨3, by omega⟩
  let rN := mReg r 1; let rBG := mReg r 2; let rWB := mReg r 5; let r1 := mReg r 15
  ram[
    c0 ← rN;
    c1 ← rBG;
    c2 ← rWB;
    c3 ← rWB + rN;
    c3 ← c3 + r1;
    c0 ← rN
  ]

private def msrPrepSCC1 (r : ℕ) (hr : 6 ≤ r) : Code .standard (r + 64) :=
  let emb := embedM r 28 (by omega)
  let z0 := emb Reg.cZero; let z1 := emb Reg.cOne; let z3 := emb Reg.cThree
  let zN := emb Reg.nVerts; let zOff := emb Reg.offB; let zEdge := emb Reg.edgeB
  let zVis := emb Reg.visB; let zCur := emb Reg.curB
  let zROff := emb Reg.revOffB; let zREdge := emb Reg.revEdgeB
  let rN := mReg r 1; let rWB := mReg r 5; let rMc := mReg r 7
  ram[
    z0 ← #0;
    z1 ← #1;
    z3 ← #3;
    zN ← rN;
    zOff ← rWB;
    zEdge ← zOff + zN;
    zEdge ← zEdge + z1;
    zROff ← zEdge + rMc;
    zREdge ← zROff + zN;
    zREdge ← zREdge + z1;
    zCur ← zREdge + rMc;
    zVis ← zCur + zN
  ]

private def msrPrepSCC2 (r : ℕ) (hr : 6 ≤ r) : Code .standard (r + 64) :=
  let emb := embedM r 28 (by omega)
  let z0 := emb Reg.cZero; let z1 := emb Reg.cOne; let z3 := emb Reg.cThree
  let zN := emb Reg.nVerts; let zVis := emb Reg.visB; let zFin := emb Reg.finB
  let zStk := emb Reg.stkB; let zOrd := emb Reg.ordB; let zComp := emb Reg.compB
  let rN := mReg r 1
  ram[
    zVis ← zVis + z1;
    zOrd ← zVis + zN;
    zFin ← zOrd;
    zStk ← zOrd + zN;
    zStk ← zStk + zN;
    zComp ← zStk + zN;
    zComp ← zComp + zN;
    zComp ← zComp + zN;
    z0 ← #0;
    z1 ← #1;
    z3 ← #3;
    zN ← rN
  ]

private def msrPrepSCCCode (r : ℕ) (hr : 6 ≤ r) : Code .standard (r + 64) :=
  .seq (msrPrepSCC1 r hr) (msrPrepSCC2 r hr)

private def msrPrepFill (r : ℕ) (dst len : Fin 28) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩
  let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩
  let rDst := mReg r dst; let rLen := mReg r len; let r0 := mReg r 14
  ram[ c0 ← rDst; c1 ← rLen; c2 ← r0 ]

private def msrPrepBuildCond (r : ℕ) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩; let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩; let c3 : Fin (r + 64) := ⟨3, by omega⟩
  let c4 : Fin (r + 64) := ⟨4, by omega⟩; let c5 : Fin (r + 64) := ⟨5, by omega⟩
  let rN := mReg r 1; let rPadN := mReg r 6; let rBG := mReg r 2
  let rComp := mReg r 8; let rInt := mReg r 9; let rCondG := mReg r 10
  ram[ c0 ← rN; c1 ← rPadN; c2 ← rBG; c3 ← rComp; c4 ← rInt; c5 ← rCondG ]

private def msrPrepMapSources (r : ℕ) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩; let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩; let c3 : Fin (r + 64) := ⟨3, by omega⟩
  let rA := mReg r 0; let rBS := mReg r 3; let rComp := mReg r 8; let rCondS := mReg r 11
  ram[ c0 ← rA; c1 ← rBS; c2 ← rComp; c3 ← rCondS ]

private def msrPrepDireach (r : ℕ) : Code .standard (r + 64) :=
  let emb := embedM r (r + 36) le_rfl
  let d0 := emb (dReg r 0); let d1 := emb (dReg r 1); let d2 := emb (dReg r 2)
  let d3 := emb (dReg r 3); let d4 := emb (dReg r 4); let d5 := emb (dReg r 5)
  let rA := mReg r 0; let rPadN := mReg r 6; let rCondG := mReg r 10
  let rCondS := mReg r 11; let rCondR := mReg r 12; let rDirScr := mReg r 13
  ram[ d0 ← rA; d1 ← rPadN; d2 ← rCondG; d3 ← rCondS; d4 ← rCondR; d5 ← rDirScr ]

private def msrPrepLiftReach (r : ℕ) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩; let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let c2 : Fin (r + 64) := ⟨2, by omega⟩; let c3 : Fin (r + 64) := ⟨3, by omega⟩
  let c4 : Fin (r + 64) := ⟨4, by omega⟩; let c5 : Fin (r + 64) := ⟨5, by omega⟩
  let c6 : Fin (r + 64) := ⟨6, by omega⟩; let c7 : Fin (r + 64) := ⟨7, by omega⟩
  let rA := mReg r 0; let rN := mReg r 1; let rPadN := mReg r 6
  let rCondS := mReg r 11; let rComp := mReg r 8; let rInt := mReg r 9
  let rCondR := mReg r 12; let rBR := mReg r 4
  ram[
    c0 ← rA; c1 ← rN; c2 ← rPadN; c3 ← rCondS;
    c4 ← rComp; c5 ← rInt; c6 ← rCondR; c7 ← rBR
  ]

private def msrCodePart1 (r : ℕ) (hr : 6 ≤ r) : Code .standard (r + 64) :=
  let c0 : Fin (r + 64) := ⟨0, by omega⟩
  let c1 : Fin (r + 64) := ⟨1, by omega⟩
  let p2 := Code.rename (embedM r 6 (by omega)) pow2CeilCode
  let csr := Code.rename (embedM r 14 (by omega)) adjToCSRCode
  let scc := Code.rename (embedM r 28 (by omega)) sccIndexCode
  let fb := Code.rename (embedM r 8 (by omega)) fillBlockCode
  .seq (.op (.copy c0 (mReg r 1)))
    (.seq p2
      (.seq (.op (.copy (mReg r 6) c1))
        (.seq (msrLayoutCode r)
          (.seq (msrPrepCSRCode r)
            (.seq csr
              (.seq (msrPrepSCCCode r hr)
                (.seq scc
                  (.seq (.seq (msrPrepFill r 9 6) fb)
                    (.seq (msrPrepFill r 10 16) fb)))))))))

private def msrCodePart2 {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r) :
    Code .standard (r + 64) :=
  let bc := Code.rename (embedM r 16 (by omega)) buildCondCode
  let ms := Code.rename (embedM r 10 (by omega)) mapSourcesCode
  let dr := Code.rename (embedM r (r + 36) le_rfl) (direachReachCode mm)
  let lr := Code.rename (embedM r 16 (by omega)) liftReachCode
  .seq (msrPrepBuildCond r)
    (.seq bc
      (.seq (msrPrepMapSources r)
        (.seq ms
          (.seq (msrPrepDireach r)
            (.seq dr
              (.seq (msrPrepLiftReach r) lr))))))

/-- Reusable compiled Word-RAM general-graph multi-source reachability subroutine
(`Code .standard (r + 64)`).

Calling convention (`mReg r 0 .. 5`):
* `mReg r 0 = a` (`1 ≤ a ≤ ⌈n^σ⌉`), `mReg r 1 = n` (`1 ≤ n`),
* `mReg r 2 = baseG` (`n × n` Boolean adjacency matrix, `baseG + n * n ≤ wb`),
* `mReg r 3 = baseS` (`a` source vertices, `baseS + a ≤ wb`),
* `mReg r 4 = baseR` (`a × n` output reachability matrix, `baseR + a * n ≤ wb`),
* `mReg r 5 = wb` (scratch workspace `[wb, wb + msrScratch mm a n)`).

Preserves `mReg r 18` (`outHdr`) and all memory strictly below `wb` outside
`[baseR, baseR + a * n)`. -/
def msrCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r) :
    Code .standard (r + 64) :=
  .seq (msrCodePart1 r mm.hr) (msrCodePart2 mm)

/-- `msrCode mm` is deterministic (`IsRandFree`). -/
theorem isRandFree_msrCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r) :
    (msrCode mm).IsRandFree := by
  have h1 := isRandFree_rename (embedM r 6 (by omega)) isRandFree_pow2CeilCode
  have h2 := isRandFree_rename (embedM r 14 (by omega)) isRandFree_adjToCSRCode
  have h3 := isRandFree_rename (embedM r 28 (by have := mm.hr; omega)) isRandFree_sccIndexCode
  have h4 := isRandFree_rename (embedM r 8 (by omega)) isRandFree_fillBlockCode
  have h5 := isRandFree_rename (embedM r 16 (by omega)) isRandFree_buildCondCode
  have h6 := isRandFree_rename (embedM r 10 (by omega)) isRandFree_mapSourcesCode
  have h7 := isRandFree_rename (embedM r (r + 36) le_rfl) (isRandFree_direachReachCode mm)
  have h8 := isRandFree_rename (embedM r 16 (by omega)) isRandFree_liftReachCode
  simp only [msrCode, msrCodePart1, msrCodePart2, msrLayoutCode, msrPrepCSRCode, msrPrepSCCCode,
    msrPrepSCC1, msrPrepSCC2, msrPrepFill, msrPrepBuildCond, msrPrepMapSources, msrPrepDireach,
    msrPrepLiftReach, Code.IsRandFree, h1, h2, h3, h4, h5, h6, h7, h8, and_self]

/-- `msrCode mm` is width-blind (`¬ ReadsWidth`). -/
theorem not_readsWidth_msrCode {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r) :
    ¬ (msrCode mm).ReadsWidth := by
  have h1 := not_readsWidth_rename (embedM r 6 (by omega)) not_readsWidth_pow2CeilCode
  have h2 := not_readsWidth_rename (embedM r 14 (by omega)) not_readsWidth_adjToCSRCode
  have h3 := not_readsWidth_rename (embedM r 28 (by have := mm.hr; omega))
    not_readsWidth_sccIndexCode
  have h4 := not_readsWidth_rename (embedM r 8 (by omega)) not_readsWidth_fillBlockCode
  have h5 := not_readsWidth_rename (embedM r 16 (by omega)) not_readsWidth_buildCondCode
  have h6 := not_readsWidth_rename (embedM r 10 (by omega)) not_readsWidth_mapSourcesCode
  have h7 := not_readsWidth_rename (embedM r (r + 36) le_rfl) (not_readsWidth_direachReachCode mm)
  have h8 := not_readsWidth_rename (embedM r 16 (by omega)) not_readsWidth_liftReachCode
  simp [msrCode, msrCodePart1, msrCodePart2, msrLayoutCode, msrPrepCSRCode, msrPrepSCCCode,
    msrPrepSCC1, msrPrepSCC2, msrPrepFill, msrPrepBuildCond, msrPrepMapSources, msrPrepDireach,
    msrPrepLiftReach, Code.ReadsWidth, Op.ReadsWidth, Op.bin, h1, h2, h3, h4, h5, h6, h7, h8]

/-! ### Step-by-step verification of `msrCode` -/

private structure MsrFrame {r : ℕ} (a n baseG baseS baseR wb N : ℕ) (s : Data (r + 64)) : Prop where
  hA : s.regs (mReg r 0) = a
  hN : s.regs (mReg r 1) = n
  hBG : s.regs (mReg r 2) = baseG
  hBS : s.regs (mReg r 3) = baseS
  hBR : s.regs (mReg r 4) = baseR
  hWB : s.regs (mReg r 5) = wb
  hPadN : s.regs (mReg r 6) = N
  hMc : s.regs (mReg r 7) = n * n
  hComp : s.regs (mReg r 8) = kCompAddr wb n (n * n)
  hInt : s.regs (mReg r 9) = kTopAddr wb n (n * n)
  hCondG : s.regs (mReg r 10) = kTopAddr wb n (n * n) + N
  hCondS : s.regs (mReg r 11) = kTopAddr wb n (n * n) + N + N * N
  hCondR : s.regs (mReg r 12) = kTopAddr wb n (n * n) + N + N * N + a
  hDirScr : s.regs (mReg r 13) = kTopAddr wb n (n * n) + N + N * N + a + a * N
  hZero : s.regs (mReg r 14) = 0
  hOne : s.regs (mReg r 15) = 1
  hNN : s.regs (mReg r 16) = N * N

private theorem MsrFrame.of_agree {r a n baseG baseS baseR wb N : ℕ} {s₁ s₂ : Data (r + 64)}
    (hf : MsrFrame a n baseG baseS baseR wb N s₁)
    (hag : ∀ l : Fin 28, l.val < 17 → s₂.regs (mReg r l) = s₁.regs (mReg r l)) :
    MsrFrame a n baseG baseS baseR wb N s₂ :=
  ⟨(hag 0 (by decide)).trans hf.hA, (hag 1 (by decide)).trans hf.hN,
   (hag 2 (by decide)).trans hf.hBG, (hag 3 (by decide)).trans hf.hBS,
   (hag 4 (by decide)).trans hf.hBR, (hag 5 (by decide)).trans hf.hWB,
   (hag 6 (by decide)).trans hf.hPadN, (hag 7 (by decide)).trans hf.hMc,
   (hag 8 (by decide)).trans hf.hComp, (hag 9 (by decide)).trans hf.hInt,
   (hag 10 (by decide)).trans hf.hCondG, (hag 11 (by decide)).trans hf.hCondS,
   (hag 12 (by decide)).trans hf.hCondR, (hag 13 (by decide)).trans hf.hDirScr,
   (hag 14 (by decide)).trans hf.hZero, (hag 15 (by decide)).trans hf.hOne,
   (hag 16 (by decide)).trans hf.hNN⟩

private theorem msrLayoutCode_spec {r a n baseG baseS baseR wb N w : ℕ}
    (hfit : Fits w (kTopAddr wb n (n * n) + N + N * N + a + a * N + 16))
    {x : Data (r + 64)}
    (h0 : x.regs (mReg r 0) = a) (h1 : x.regs (mReg r 1) = n)
    (h2 : x.regs (mReg r 2) = baseG) (h3 : x.regs (mReg r 3) = baseS)
    (h4 : x.regs (mReg r 4) = baseR) (h5 : x.regs (mReg r 5) = wb)
    (h6 : x.regs (mReg r 6) = N) :
    ∃ y : Data (r + 64),
      ExecWithin w (msrLayoutCode r) x y 17 ∧
      MsrFrame a n baseG baseS baseR wb N y ∧
      y.regs (mReg r 18) = x.regs (mReg r 18) ∧
      y.mem = x.mem := by
  have hkC : kCompAddr wb n (n * n) = wb + 9 * n + 3 + n * n + n * n := by
    unfold kCompAddr; omega
  have hkT : kTopAddr wb n (n * n) = kCompAddr wb n (n * n) + n := by
    unfold kTopAddr kCompAddr; omega
  have hfit_le : ∀ v ≤ kTopAddr wb n (n * n) + N + N * N + a + a * N + 16, Fits w v :=
    fun _ hv ↦ hfit.of_le hv
  let s1 := x.set (mReg r 14) 0
  let s2 := s1.set (mReg r 15) 1
  let s3 := s2.set (mReg r 7) (n * n)
  let s4 := s3.set (mReg r 17) 9
  let s5 := s4.set (mReg r 17) (9 * n)
  let s6 := s5.set (mReg r 8) (wb + 9 * n)
  let s7 := s6.set (mReg r 17) 3
  let s8 := s7.set (mReg r 8) (wb + 9 * n + 3)
  let s9 := s8.set (mReg r 8) (wb + 9 * n + 3 + n * n)
  let s10 := s9.set (mReg r 8) (kCompAddr wb n (n * n))
  let s11 := s10.set (mReg r 9) (kTopAddr wb n (n * n))
  let s12 := s11.set (mReg r 10) (kTopAddr wb n (n * n) + N)
  let s13 := s12.set (mReg r 16) (N * N)
  let s14 := s13.set (mReg r 11) (kTopAddr wb n (n * n) + N + N * N)
  let s15 := s14.set (mReg r 12) (kTopAddr wb n (n * n) + N + N * N + a)
  let s16 := s15.set (mReg r 17) (a * N)
  let s17 := s16.set (mReg r 13) (kTopAddr wb n (n * n) + N + N * N + a + a * N)
  have e1 : ExecWithin (B := .standard) w (.op (.const (mReg r 14) 0)) x s1 1 :=
    execConst (hfit_le 0 (by omega))
  have e2 : ExecWithin (B := .standard) w (.op (.const (mReg r 15) 1)) s1 s2 1 :=
    execConst (hfit_le 1 (by omega))
  have e3 : ExecWithin (B := .standard) w
      (.op (.bin .mul (mReg r 7) (mReg r 1) (mReg r 1))) s2 s3 1 :=
    execBin (by simp [BinOp.eval, s2, s1, mReg_eq_iff, h1]) (hfit_le _ (by omega))
  have e4 : ExecWithin (B := .standard) w (.op (.const (mReg r 17) 9)) s3 s4 1 :=
    execConst (hfit_le 9 (by omega))
  have e5 : ExecWithin (B := .standard) w
      (.op (.bin .mul (mReg r 17) (mReg r 17) (mReg r 1))) s4 s5 1 :=
    execBin (by simp [BinOp.eval, s4, s3, s2, s1, mReg_eq_iff, h1]) (hfit_le _ (by omega))
  have e6 : ExecWithin (B := .standard) w
      (.op (.bin .add (mReg r 8) (mReg r 5) (mReg r 17))) s5 s6 1 :=
    execBin (by simp [BinOp.eval, s5, s4, s3, s2, s1, mReg_eq_iff, h5]) (hfit_le _ (by omega))
  have e7 : ExecWithin (B := .standard) w (.op (.const (mReg r 17) 3)) s6 s7 1 :=
    execConst (hfit_le 3 (by omega))
  have e8 : ExecWithin (B := .standard) w
      (.op (.bin .add (mReg r 8) (mReg r 8) (mReg r 17))) s7 s8 1 :=
    execBin (by simp [BinOp.eval, s7, s6, mReg_eq_iff]) (hfit_le _ (by omega))
  have e9 : ExecWithin (B := .standard) w
      (.op (.bin .add (mReg r 8) (mReg r 8) (mReg r 7))) s8 s9 1 :=
    execBin (by simp [BinOp.eval, s8, s7, s6, s5, s4, s3, mReg_eq_iff]) (hfit_le _ (by omega))
  have e10 : ExecWithin (B := .standard) w
      (.op (.bin .add (mReg r 8) (mReg r 8) (mReg r 7))) s9 s10 1 :=
    execBin (by simp [BinOp.eval, s9, s8, s7, s6, s5, s4, s3, mReg_eq_iff, hkC])
      (hfit_le _ (by omega))
  have e11 : ExecWithin (B := .standard) w
      (.op (.bin .add (mReg r 9) (mReg r 8) (mReg r 1))) s10 s11 1 :=
    execBin (by simp [BinOp.eval, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, mReg_eq_iff, h1, hkT])
      (hfit_le _ (by omega))
  have e12 : ExecWithin (B := .standard) w
      (.op (.bin .add (mReg r 10) (mReg r 9) (mReg r 6))) s11 s12 1 :=
    execBin (by simp [BinOp.eval, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, mReg_eq_iff, h6])
      (hfit_le _ (by omega))
  have e13 : ExecWithin (B := .standard) w
      (.op (.bin .mul (mReg r 16) (mReg r 6) (mReg r 6))) s12 s13 1 :=
    execBin (by simp [BinOp.eval, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      mReg_eq_iff, h6]) (hfit_le _ (by omega))
  have e14 : ExecWithin (B := .standard) w
      (.op (.bin .add (mReg r 11) (mReg r 10) (mReg r 16))) s13 s14 1 :=
    execBin (by simp [BinOp.eval, s13, s12, mReg_eq_iff]) (hfit_le _ (by omega))
  have e15 : ExecWithin (B := .standard) w
      (.op (.bin .add (mReg r 12) (mReg r 11) (mReg r 0))) s14 s15 1 :=
    execBin (by simp [BinOp.eval, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      mReg_eq_iff, h0]) (hfit_le _ (by omega))
  have e16 : ExecWithin (B := .standard) w
      (.op (.bin .mul (mReg r 17) (mReg r 0) (mReg r 6))) s15 s16 1 :=
    execBin (by simp [BinOp.eval, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      mReg_eq_iff, h0, h6]) (hfit_le _ (by omega))
  have e17 : ExecWithin (B := .standard) w
      (.op (.bin .add (mReg r 13) (mReg r 12) (mReg r 17))) s16 s17 1 :=
    execBin (by simp [BinOp.eval, s16, s15, mReg_eq_iff]) (hfit_le _ (by omega))
  refine ⟨s17, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq
    (e10.seq (e11.seq (e12.seq (e13.seq (e14.seq (e15.seq (e16.seq e17)))))))))))))))).mono
    (by omega),
    ⟨by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
       mReg_eq_iff, h0],
     by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
       mReg_eq_iff, h1],
     by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
       mReg_eq_iff, h2],
     by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
       mReg_eq_iff, h3],
     by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
       mReg_eq_iff, h4],
     by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
       mReg_eq_iff, h5],
     by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
       mReg_eq_iff, h6],
     by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, mReg_eq_iff],
     by simp [s17, s16, s15, s14, s13, s12, s11, s10, mReg_eq_iff],
     by simp [s17, s16, s15, s14, s13, s12, s11, mReg_eq_iff],
     by simp [s17, s16, s15, s14, s13, s12, mReg_eq_iff],
     by simp [s17, s16, s15, s14, mReg_eq_iff],
     by simp [s17, s16, s15, mReg_eq_iff],
     by simp [s17],
     by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
       mReg_eq_iff],
     by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, mReg_eq_iff],
     by simp [s17, s16, s15, s14, s13, mReg_eq_iff]⟩,
    by simp [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1,
      mReg_eq_iff], rfl⟩

private theorem msrPrepSCC1_spec {r a n baseG baseS baseR wb N w : ℕ} (hr : 6 ≤ r)
    (hfit : Fits w (kTopAddr wb n (n * n) + 4))
    {x : Data (r + 64)} (hf : MsrFrame a n baseG baseS baseR wb N x) :
    let emb := embedM r 28 (by omega)
    ∃ mid : Data (r + 64),
      ExecWithin w (msrPrepSCC1 r hr) x mid 12 ∧
      mid.regs (emb Reg.cOne) = 1 ∧
      mid.regs (emb Reg.nVerts) = n ∧
      mid.regs (emb Reg.offB) = wb ∧
      mid.regs (emb Reg.edgeB) = kEdgeAddr wb n ∧
      mid.regs (emb Reg.revOffB) = kRevOffAddr wb n (n * n) ∧
      mid.regs (emb Reg.revEdgeB) = kRevEdgeAddr wb n (n * n) ∧
      mid.regs (emb Reg.curB) = kCurAddr wb n (n * n) ∧
      mid.regs (emb Reg.visB) = kCurAddr wb n (n * n) + n ∧
      (∀ l : Fin 28, mid.regs (mReg r l) = x.regs (mReg r l)) ∧
      mid.mem = x.mem := by
  intro emb
  have hemb_ne : ∀ j : Fin 28, ∀ l : Fin 28, emb j ≠ mReg r l := fun j l ↦
    embedM_ne_mReg (by omega) j l
  have hemb_inj : Function.Injective emb := embedM_injective (by omega)
  have hfit_le : ∀ v ≤ kTopAddr wb n (n * n) + 4, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hdef : kOffAddr wb = wb ∧ kEdgeAddr wb n = wb + n + 1 ∧
      kRevOffAddr wb n (n * n) = wb + n + 1 + n * n ∧
      kRevEdgeAddr wb n (n * n) = wb + n + 1 + n * n + n + 1 ∧
      kCurAddr wb n (n * n) = wb + n + 1 + n * n + n + 1 + n * n := by
    unfold kOffAddr kEdgeAddr kRevOffAddr kRevEdgeAddr kCurAddr; omega
  exact by
    let s1 := x.set (emb Reg.cZero) 0
    let s2 := s1.set (emb Reg.cOne) 1
    let s3 := s2.set (emb Reg.cThree) 3
    let s4 := s3.set (emb Reg.nVerts) n
    let s5 := s4.set (emb Reg.offB) wb
    let s6 := s5.set (emb Reg.edgeB) (wb + n)
    let s7 := s6.set (emb Reg.edgeB) (kEdgeAddr wb n)
    let s8 := s7.set (emb Reg.revOffB) (kRevOffAddr wb n (n * n))
    let s9 := s8.set (emb Reg.revEdgeB) (kRevOffAddr wb n (n * n) + n)
    let s10 := s9.set (emb Reg.revEdgeB) (kRevEdgeAddr wb n (n * n))
    let s11 := s10.set (emb Reg.curB) (kCurAddr wb n (n * n))
    let s12 := s11.set (emb Reg.visB) (kCurAddr wb n (n * n) + n)
    have e1 : ExecWithin (B := .standard) w (.op (.const (emb Reg.cZero) 0)) x s1 1 :=
      execConst (hfit_le 0 (by omega))
    have e2 : ExecWithin (B := .standard) w (.op (.const (emb Reg.cOne) 1)) s1 s2 1 :=
      execConst (hfit_le 1 (by omega))
    have e3 : ExecWithin (B := .standard) w (.op (.const (emb Reg.cThree) 3)) s2 s3 1 :=
      execConst (hfit_le 3 (by omega))
    have e4 : ExecWithin (B := .standard) w (.op (.copy (emb Reg.nVerts) (mReg r 1))) s3 s4 1 :=
      execCopy (by simp [s3, s2, s1, (hemb_ne _ _).symm, hf.hN])
    have e5 : ExecWithin (B := .standard) w (.op (.copy (emb Reg.offB) (mReg r 5))) s4 s5 1 :=
      execCopy (by simp [s4, s3, s2, s1, (hemb_ne _ _).symm, hf.hWB])
    have e6 : ExecWithin (B := .standard) w
        (.op (.bin .add (emb Reg.edgeB) (emb Reg.offB) (emb Reg.nVerts))) s5 s6 1 :=
      execBin (by simp [BinOp.eval, s5, s4,
        hemb_inj.eq_iff]) (hfit_le _ (by unfold kTopAddr; omega))
    have e7 : ExecWithin (B := .standard) w
        (.op (.bin .add (emb Reg.edgeB) (emb Reg.edgeB) (emb Reg.cOne))) s6 s7 1 :=
      execBin (by simp [BinOp.eval, s6, s5, s4, s3, s2, hemb_inj.eq_iff, hdef.2.1])
        (hfit_le _ (by unfold kEdgeAddr kTopAddr; omega))
    have e8 : ExecWithin (B := .standard) w
        (.op (.bin .add (emb Reg.revOffB) (emb Reg.edgeB) (mReg r 7))) s7 s8 1 :=
      execBin (by simp [BinOp.eval, s7, s6, s5, s4, s3, s2, s1, (hemb_ne _ _).symm, hf.hMc,
        hdef.2.1, hdef.2.2.1]) (hfit_le _ (by unfold kRevOffAddr kTopAddr; omega))
    have e9 : ExecWithin (B := .standard) w
        (.op (.bin .add (emb Reg.revEdgeB) (emb Reg.revOffB) (emb Reg.nVerts))) s8 s9 1 :=
      execBin (by simp [BinOp.eval, s8, s7, s6, s5, s4, hemb_inj.eq_iff])
        (hfit_le _ (by unfold kRevOffAddr kTopAddr; omega))
    have e10 : ExecWithin (B := .standard) w
        (.op (.bin .add (emb Reg.revEdgeB) (emb Reg.revEdgeB) (emb Reg.cOne))) s9 s10 1 :=
      execBin (by simp [BinOp.eval, s9, s8, s7, s6, s5, s4, s3, s2, hemb_inj.eq_iff,
        hdef.2.2.1, hdef.2.2.2.1]) (hfit_le _ (by unfold kRevEdgeAddr kTopAddr; omega))
    have e11 : ExecWithin (B := .standard) w
        (.op (.bin .add (emb Reg.curB) (emb Reg.revEdgeB) (mReg r 7))) s10 s11 1 :=
      execBin (by simp [BinOp.eval, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, (hemb_ne _ _).symm,
        hf.hMc, hdef.2.2.2.1, hdef.2.2.2.2]) (hfit_le _ (by unfold kCurAddr kTopAddr; omega))
    have e12 : ExecWithin (B := .standard) w
        (.op (.bin .add (emb Reg.visB) (emb Reg.curB) (emb Reg.nVerts))) s11 s12 1 :=
      execBin (by simp [BinOp.eval, s11, s10, s9, s8, s7, s6, s5, s4, hemb_inj.eq_iff])
        (hfit_le _ (by unfold kCurAddr kTopAddr; omega))
    refine ⟨s12, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq
      (e11.seq e12))))))))))).mono (by omega),
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, hemb_inj.eq_iff],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, hemb_inj.eq_iff],
      by simp [s12, s11, s10, s9, s8, s7, s6, s5, hemb_inj.eq_iff],
      by simp [s12, s11, s10, s9, s8, s7, hemb_inj.eq_iff],
      by simp [s12, s11, s10, s9, s8, hemb_inj.eq_iff],
      by simp [s12, s11, s10, hemb_inj.eq_iff],
      by simp [s12, s11, hemb_inj.eq_iff],
      by simp [s12],
      fun l ↦ by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, (hemb_ne _ l).symm], rfl⟩
private theorem msrPrepSCC2_spec {r n wb w : ℕ} (hr : 6 ≤ r)
    (hfit : Fits w (kTopAddr wb n (n * n) + 4))
    {mid : Data (r + 64)}
    (hm1 : mid.regs (embedM r 28 (by omega) Reg.cOne) = 1)
    (hmN : mid.regs (embedM r 28 (by omega) Reg.nVerts) = n)
    (hmOff : mid.regs (embedM r 28 (by omega) Reg.offB) = wb)
    (hmEdge : mid.regs (embedM r 28 (by omega) Reg.edgeB) = kEdgeAddr wb n)
    (hmROff : mid.regs (embedM r 28 (by omega) Reg.revOffB) = kRevOffAddr wb n (n * n))
    (hmREdge : mid.regs (embedM r 28 (by omega) Reg.revEdgeB) = kRevEdgeAddr wb n (n * n))
    (hmCur : mid.regs (embedM r 28 (by omega) Reg.curB) = kCurAddr wb n (n * n))
    (hmVis : mid.regs (embedM r 28 (by omega) Reg.visB) = kCurAddr wb n (n * n) + n)
    (hmRN : mid.regs (mReg r 1) = n) :
    ∃ y : Data (r + 64),
      ExecWithin w (msrPrepSCC2 r hr) mid y 12 ∧
      let yc := y.comap (embedM r 28 (by omega))
      DfsRegs (kOffAddr wb) (kEdgeAddr wb n) (kVisAddr wb n (n * n)) (kOrdAddr wb n (n * n))
        (kStkAddr wb n (n * n)) yc ∧
      yc.regs Reg.nVerts = n ∧
      yc.regs Reg.curB = kCurAddr wb n (n * n) ∧
      yc.regs Reg.revOffB = kRevOffAddr wb n (n * n) ∧
      yc.regs Reg.revEdgeB = kRevEdgeAddr wb n (n * n) ∧
      yc.regs Reg.ordB = kOrdAddr wb n (n * n) ∧
      yc.regs Reg.compB = kCompAddr wb n (n * n) ∧
      (∀ l : Fin 28, y.regs (mReg r l) = mid.regs (mReg r l)) ∧
      y.mem = mid.mem := by
  let emb := embedM r 28 (by omega)
  change mid.regs (emb Reg.cOne) = 1 at hm1
  change mid.regs (emb Reg.nVerts) = n at hmN
  change mid.regs (emb Reg.offB) = wb at hmOff
  change mid.regs (emb Reg.edgeB) = kEdgeAddr wb n at hmEdge
  change mid.regs (emb Reg.revOffB) = kRevOffAddr wb n (n * n) at hmROff
  change mid.regs (emb Reg.revEdgeB) = kRevEdgeAddr wb n (n * n) at hmREdge
  change mid.regs (emb Reg.curB) = kCurAddr wb n (n * n) at hmCur
  change mid.regs (emb Reg.visB) = kCurAddr wb n (n * n) + n at hmVis
  have hemb_ne : ∀ j : Fin 28, ∀ l : Fin 28, emb j ≠ mReg r l := fun j l ↦
    embedM_ne_mReg (by omega) j l
  have hemb_inj : Function.Injective emb := embedM_injective (by omega)
  have hfit_le : ∀ v ≤ kTopAddr wb n (n * n) + 4, Fits w v := fun _ hv ↦ hfit.of_le hv
  have hdef : kVisAddr wb n (n * n) = kCurAddr wb n (n * n) + n + 1 ∧
      kOrdAddr wb n (n * n) = kVisAddr wb n (n * n) + n ∧
      kStkAddr wb n (n * n) = kOrdAddr wb n (n * n) + n + n ∧
      kCompAddr wb n (n * n) = kStkAddr wb n (n * n) + n + n + n := by
    unfold kCurAddr kVisAddr kOrdAddr kStkAddr kCompAddr; omega
  let t1 := mid.set (emb Reg.visB) (kVisAddr wb n (n * n))
  let t2 := t1.set (emb Reg.ordB) (kOrdAddr wb n (n * n))
  let t3 := t2.set (emb Reg.finB) (kOrdAddr wb n (n * n))
  let t4 := t3.set (emb Reg.stkB) (kOrdAddr wb n (n * n) + n)
  let t5 := t4.set (emb Reg.stkB) (kStkAddr wb n (n * n))
  let t6 := t5.set (emb Reg.compB) (kStkAddr wb n (n * n) + n)
  let t7 := t6.set (emb Reg.compB) (kStkAddr wb n (n * n) + n + n)
  let t8 := t7.set (emb Reg.compB) (kCompAddr wb n (n * n))
  let t9 := t8.set (emb Reg.cZero) 0
  let t10 := t9.set (emb Reg.cOne) 1
  let t11 := t10.set (emb Reg.cThree) 3
  let t12 := t11.set (emb Reg.nVerts) n
  have e13 : ExecWithin (B := .standard) w
      (.op (.bin .add (emb Reg.visB) (emb Reg.visB) (emb Reg.cOne))) mid t1 1 :=
    execBin (by change mid.regs (emb Reg.visB) + mid.regs (emb Reg.cOne) = _
                rw [hmVis, hm1, hdef.1]) (hfit_le _ (by unfold kVisAddr kTopAddr; omega))
  have e14 : ExecWithin (B := .standard) w
      (.op (.bin .add (emb Reg.ordB) (emb Reg.visB) (emb Reg.nVerts))) t1 t2 1 :=
    execBin (by simp [BinOp.eval, t1, hemb_inj.eq_iff, hmN, hdef.2.1])
      (hfit_le _ (by unfold kOrdAddr kTopAddr; omega))
  have e15 : ExecWithin (B := .standard) w (.op (.copy (emb Reg.finB) (emb Reg.ordB))) t2 t3 1 :=
    execCopy (by simp [t2])
  have e16 : ExecWithin (B := .standard) w
      (.op (.bin .add (emb Reg.stkB) (emb Reg.ordB) (emb Reg.nVerts))) t3 t4 1 :=
    execBin (by simp [BinOp.eval, t3, t2, t1, hemb_inj.eq_iff, hmN])
      (hfit_le _ (by unfold kOrdAddr kTopAddr; omega))
  have e17 : ExecWithin (B := .standard) w
      (.op (.bin .add (emb Reg.stkB) (emb Reg.stkB) (emb Reg.nVerts))) t4 t5 1 :=
    execBin (by simp [BinOp.eval, t4, t3, t2, t1, hemb_inj.eq_iff, hmN, hdef.2.2.1])
      (hfit_le _ (by unfold kStkAddr kTopAddr; omega))
  have e18 : ExecWithin (B := .standard) w
      (.op (.bin .add (emb Reg.compB) (emb Reg.stkB) (emb Reg.nVerts))) t5 t6 1 :=
    execBin (by simp [BinOp.eval, t5, t4, t3, t2, t1, hemb_inj.eq_iff, hmN])
      (hfit_le _ (by unfold kStkAddr kTopAddr; omega))
  have e19 : ExecWithin (B := .standard) w
      (.op (.bin .add (emb Reg.compB) (emb Reg.compB) (emb Reg.nVerts))) t6 t7 1 :=
    execBin (by simp [BinOp.eval, t6, t5, t4, t3, t2, t1, hemb_inj.eq_iff, hmN])
      (hfit_le _ (by unfold kStkAddr kTopAddr; omega))
  have e20 : ExecWithin (B := .standard) w
      (.op (.bin .add (emb Reg.compB) (emb Reg.compB) (emb Reg.nVerts))) t7 t8 1 :=
    execBin (by simp [BinOp.eval, t7, t6, t5, t4, t3, t2, t1, hemb_inj.eq_iff, hmN, hdef.2.2.2])
      (hfit_le _ (by unfold kCompAddr kTopAddr; omega))
  have e21 : ExecWithin (B := .standard) w (.op (.const (emb Reg.cZero) 0)) t8 t9 1 :=
    execConst (hfit_le 0 (by omega))
  have e22 : ExecWithin (B := .standard) w (.op (.const (emb Reg.cOne) 1)) t9 t10 1 :=
    execConst (hfit_le 1 (by omega))
  have e23 : ExecWithin (B := .standard) w (.op (.const (emb Reg.cThree) 3)) t10 t11 1 :=
    execConst (hfit_le 3 (by omega))
  have e24 : ExecWithin (B := .standard) w (.op (.copy (emb Reg.nVerts) (mReg r 1))) t11 t12 1 :=
    execCopy (by simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, (hemb_ne _ _).symm, hmRN])
  refine ⟨t12, (e13.seq (e14.seq (e15.seq (e16.seq (e17.seq (e18.seq (e19.seq (e20.seq (e21.seq
    (e22.seq (e23.seq e24))))))))))).mono (by omega),
    ⟨by change t12.regs (emb Reg.cZero) = 0; simp [t12, t11, t10, t9, hemb_inj.eq_iff],
     by change t12.regs (emb Reg.cOne) = 1; simp [t12, t11, t10, hemb_inj.eq_iff],
     by change t12.regs (emb Reg.cThree) = 3; simp [t12, t11, hemb_inj.eq_iff],
     by change t12.regs (emb Reg.offB) = kOffAddr wb
        simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hemb_inj.eq_iff, hmOff, kOffAddr],
     by change t12.regs (emb Reg.edgeB) = kEdgeAddr wb n
        simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hemb_inj.eq_iff, hmEdge],
     by change t12.regs (emb Reg.visB) = kVisAddr wb n (n * n)
        simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hemb_inj.eq_iff],
     by change t12.regs (emb Reg.finB) = kOrdAddr wb n (n * n)
        simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, hemb_inj.eq_iff],
     by change t12.regs (emb Reg.stkB) = kStkAddr wb n (n * n)
        simp [t12, t11, t10, t9, t8, t7, t6, t5, hemb_inj.eq_iff]⟩,
    by change t12.regs (emb Reg.nVerts) = n; simp [t12],
    by change t12.regs (emb Reg.curB) = kCurAddr wb n (n * n)
       simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hemb_inj.eq_iff, hmCur],
    by change t12.regs (emb Reg.revOffB) = kRevOffAddr wb n (n * n)
       simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hemb_inj.eq_iff, hmROff],
    by change t12.regs (emb Reg.revEdgeB) = kRevEdgeAddr wb n (n * n)
       simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hemb_inj.eq_iff, hmREdge],
    by change t12.regs (emb Reg.ordB) = kOrdAddr wb n (n * n)
       simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, hemb_inj.eq_iff],
    by change t12.regs (emb Reg.compB) = kCompAddr wb n (n * n)
       simp [t12, t11, t10, t9, t8, hemb_inj.eq_iff],
    fun l ↦ by
      simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, (hemb_ne _ l).symm], rfl⟩

private theorem msrPrepSCCCode_spec {r a n baseG baseS baseR wb N w : ℕ} (hr : 6 ≤ r)
    (hfit : Fits w (kTopAddr wb n (n * n) + 4))
    {x : Data (r + 64)} (hf : MsrFrame a n baseG baseS baseR wb N x) :
    ∃ y : Data (r + 64),
      ExecWithin w (msrPrepSCCCode r hr) x y 24 ∧
      let yc := y.comap (embedM r 28 (by omega))
      DfsRegs (kOffAddr wb) (kEdgeAddr wb n) (kVisAddr wb n (n * n)) (kOrdAddr wb n (n * n))
        (kStkAddr wb n (n * n)) yc ∧
      yc.regs Reg.nVerts = n ∧
      yc.regs Reg.curB = kCurAddr wb n (n * n) ∧
      yc.regs Reg.revOffB = kRevOffAddr wb n (n * n) ∧
      yc.regs Reg.revEdgeB = kRevEdgeAddr wb n (n * n) ∧
      yc.regs Reg.ordB = kOrdAddr wb n (n * n) ∧
      yc.regs Reg.compB = kCompAddr wb n (n * n) ∧
      (∀ l : Fin 28, y.regs (mReg r l) = x.regs (mReg r l)) ∧
      y.mem = x.mem := by
  obtain ⟨mid, h1, hm1, hmN, hmOff, hmEdge, hmROff, hmREdge, hmCur, hmVis, hm_m, hm_mem⟩ :=
    msrPrepSCC1_spec hr hfit hf
  obtain ⟨y, h2, hdr, hN, hcur, hroff, hredge, hord, hcomp, hy_m, hy_mem⟩ :=
    msrPrepSCC2_spec hr hfit hm1 hmN hmOff hmEdge hmROff hmREdge hmCur hmVis
      ((hm_m 1).trans hf.hN)
  exact ⟨y, (h1.seq h2).mono (by omega), hdr, hN, hcur, hroff, hredge, hord, hcomp,
    fun l ↦ (hy_m l).trans (hm_m l), hy_mem.trans hm_mem⟩

private theorem msrCodePart1_spec {σ : ℝ} {T : ℕ → ℕ} {r a n baseG baseS baseR wb w : ℕ}
    (mm : RectMatMulSubroutine σ T r) (hn1 : 1 ≤ n)
    (G : Digraph (Fin n)) [DecidableRel G.Adj]
    (hG_wb : baseG + n * n ≤ wb)
    (hfit : Fits w (msrWordBound mm a n wb))
    {x : Data (r + 64)}
    (h0 : x.regs (mReg r 0) = a) (h1 : x.regs (mReg r 1) = n)
    (h2 : x.regs (mReg r 2) = baseG) (h3 : x.regs (mReg r 3) = baseS)
    (h4 : x.regs (mReg r 4) = baseR) (h5 : x.regs (mReg r 5) = wb)
    (hG : BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG x.mem) :
    let k := Nat.clog 2 n
    let N := 2 ^ k
    let bComp := kCompAddr wb n (n * n)
    let bInt := kTopAddr wb n (n * n)
    let bCondG := bInt + N
    ∃ s4 : Data (r + 64),
      ExecWithin w (msrCodePart1 r mm.hr) x s4
        ((3 * k + 5) + 17 + (6 + (n * (n * 11 + 10) + 8)) +
          (24 + (220 * n + 92 * (n * n) + 42)) + (3 + (N * 5 + 4)) + (3 + (N * N * 5 + 4))) ∧
      MsrFrame a n baseG baseS baseR wb N s4 ∧
      s4.regs (mReg r 18) = x.regs (mReg r 18) ∧
      (∀ addr < wb, s4.mem addr = x.mem addr) ∧
      (∀ u : Fin n, s4.mem (bComp + u.val) = (sccIndex G u).val) ∧
      (∀ c < N, s4.mem (bInt + c) = 0) ∧
      (∀ j < N * N, s4.mem (bCondG + j) = 0) ∧
      BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG s4.mem := by
  intro k N bComp bInt bCondG
  have hr6 := mm.hr
  have hnN : n ≤ N := (pow_clog_two_bounds hn1).1
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hbInt_def : bInt = wb + (10 * n + 3 + 2 * (n * n)) := by
    dsimp only [bInt]; unfold kTopAddr; omega
  have hbComp_lt : bComp + n = bInt := by dsimp only [bComp, bInt]; unfold kCompAddr kTopAddr; omega
  have hbCondG_def : bCondG = bInt + N := rfl
  have hscr_def : msrScratch mm a n =
      (10 * n + 3 + 2 * (n * n)) + N + N * N + a + a * N + direachScratch mm a N := rfl
  have hwb_def : msrWordBound mm a n wb =
      wb + msrScratch mm a n + N ^ 3 + 2 * (a * N) + 2 * N + n * n + 64 := rfl
  let c (j : Fin 8) : Fin (r + 64) := ⟨j.val, by omega⟩
  have hne_cm : ∀ (j : Fin 8) (l : Fin 28), c j ≠ mReg r l := fun j l h ↦ by
    have := congrArg Fin.val h; simp only [c, mReg] at this; omega
  have hne_c : ∀ j₁ j₂ : Fin 8, j₁ ≠ j₂ → c j₁ ≠ c j₂ := fun j₁ j₂ hne h ↦
    hne (Fin.ext (by have := congrArg Fin.val h; simp only [c] at this; omega))
  -- Step 1: pow2CeilCode computes N = 2 ^ Nat.clog 2 n into mReg r 6
  let p0 := x.set (c 0) n
  have ep0 : ExecWithin (B := .standard) w (.op (.copy (c 0) (mReg r 1))) x p0 1 := execCopy h1
  obtain ⟨y1, hy1_ex, _, hy1_1, hy1_mem⟩ :=
    pow2CeilCode_spec hn1 (hfit.of_le (by omega)) (x := p0.comap (embedM r 6 (by omega)))
      (by change p0.regs (c 0) = n; simp [p0])
  obtain ⟨p1, hp1_ex, ⟨hp1_1, hp1_mem⟩, hp1_pres⟩ := ExecWithin.rename_post
    (embedM_injective (r := r) (m := 6) (by omega))
    (Q := fun st ↦ st.regs 1 = N ∧ st.mem = p0.mem) ⟨y1, hy1_ex, hy1_1, hy1_mem⟩
  dsimp only [Data.comap] at hp1_1 hp1_mem
  have hp1_m : ∀ l : Fin 28, p1.regs (mReg r l) = x.regs (mReg r l) := fun l ↦ by
    rw [hp1_pres (mReg r l) (fun j ↦ embedM_ne_mReg (by omega) j l)]
    simp only [p0, Data.set_regs, Function.update_of_ne (hne_cm 0 l).symm]
  let p2 := p1.set (mReg r 6) N
  have ep2 : ExecWithin (B := .standard) w (.op (.copy (mReg r 6) (c 1))) p1 p2 1 :=
    execCopy hp1_1
  -- Step 2: msrLayoutCode populates MsrFrame
  obtain ⟨s0, hs0_ex, hf0, hs0_18, hs0_mem⟩ := msrLayoutCode_spec
    (a := a) (n := n) (baseG := baseG) (baseS := baseS) (baseR := baseR) (wb := wb) (N := N)
    (hfit.of_le (by omega)) (x := p2)
    (by simp [p2, mReg_eq_iff, hp1_m 0, h0]) (by simp [p2, mReg_eq_iff, hp1_m 1, h1])
    (by simp [p2, mReg_eq_iff, hp1_m 2, h2]) (by simp [p2, mReg_eq_iff, hp1_m 3, h3])
    (by simp [p2, mReg_eq_iff, hp1_m 4, h4]) (by simp [p2, mReg_eq_iff, hp1_m 5, h5])
    (by simp [p2])
  have hs0_mem0 : s0.mem = x.mem := hs0_mem.trans hp1_mem
  have hs0_18_x : s0.regs (mReg r 18) = x.regs (mReg r 18) :=
    hs0_18.trans (by simp [p2, mReg_eq_iff, hp1_m 18])
  -- Step 3: adjToCSRCode writes CSR at kOffAddr wb = wb and kEdgeAddr wb n = wb + n + 1
  let a1 := s0.set (c 0) n
  let a2 := a1.set (c 1) baseG
  let a3 := a2.set (c 2) wb
  let a4 := a3.set (c 3) (wb + n)
  let a5 := a4.set (c 3) (wb + n + 1)
  let a6 := a5.set (c 0) n
  have ea1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (mReg r 1))) s0 a1 1 := execCopy hf0.hN
  have ea2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (mReg r 2))) a1 a2 1 :=
    execCopy (by simp [a1, (hne_cm 0 2).symm, hf0.hBG])
  have ea3 : ExecWithin (B := .standard) w (.op (.copy (c 2) (mReg r 5))) a2 a3 1 :=
    execCopy (by simp [a2, a1, (hne_cm 1 5).symm, (hne_cm 0 5).symm, hf0.hWB])
  have ea4 : ExecWithin (B := .standard) w (.op (.bin .add (c 3) (mReg r 5) (mReg r 1))) a3 a4 1 :=
    execBin (by simp [BinOp.eval, a3, a2, a1, (hne_cm 2 5).symm, (hne_cm 1 5).symm,
      (hne_cm 0 5).symm, (hne_cm 2 1).symm, (hne_cm 1 1).symm, (hne_cm 0 1).symm, hf0.hWB, hf0.hN])
      (hfit.of_le (by omega))
  have ea5 : ExecWithin (B := .standard) w (.op (.bin .add (c 3) (c 3) (mReg r 15))) a4 a5 1 :=
    execBin (by simp [BinOp.eval, a4, a3, a2, a1, (hne_cm 3 15).symm,
      (hne_cm 2 15).symm, (hne_cm 1 15).symm, (hne_cm 0 15).symm, hf0.hOne]) (hfit.of_le (by omega))
  have ea6 : ExecWithin (B := .standard) w (.op (.copy (c 0) (mReg r 1))) a5 a6 1 :=
    execCopy (by simp [a5, a4, a3, a2, a1, (hne_cm 3 1).symm, (hne_cm 2 1).symm,
      (hne_cm 1 1).symm, (hne_cm 0 1).symm, hf0.hN])
  have ha_ex : ExecWithin w (msrPrepCSRCode r) s0 a6 6 :=
    (ea1.seq (ea2.seq (ea3.seq (ea4.seq (ea5.seq ea6))))).mono (by omega)
  obtain ⟨y2, hy2_ex, hy2_csr, hy2_out⟩ := adjToCSRCode_spec
    (baseG := baseG) (offBase := wb) (edgeBase := wb + n + 1) G
    (Or.inr hG_wb) (Or.inr (by omega)) (Or.inl (by omega))
    (hfit.of_le (by omega)) (x := a6.comap (embedM r 14 (by omega)))
    (by change a6.regs (c 0) = n; simp [a6])
    (by change a6.regs (c 1) = baseG; simp [a6, a5, a4, a3, a2, hne_c])
    (by change a6.regs (c 2) = wb; simp [a6, a5, a4, a3, hne_c])
    (by change a6.regs (c 3) = wb + n + 1; simp [a6, a5, hne_c])
    (hs0_mem0 ▸ hG)
  obtain ⟨s1, hs1_ex, ⟨hs1_csr, hs1_out⟩, hs1_pres⟩ := ExecWithin.rename_post
    (embedM_injective (r := r) (m := 14) (by omega))
    (Q := fun st ↦ CSRAt (adjListOfDigraph G) wb (wb + n + 1) st.mem ∧
      ∀ addr, ¬ (wb ≤ addr ∧ addr < wb + n + 1) →
        ¬ (wb + n + 1 ≤ addr ∧ addr < wb + n + 1 + n * n) → st.mem addr = a6.mem addr)
    ⟨y2, hy2_ex, hy2_csr, hy2_out⟩
  dsimp only [Data.comap] at hs1_csr hs1_out
  have hs1_m : ∀ l : Fin 28, s1.regs (mReg r l) = s0.regs (mReg r l) := fun l ↦ by
    rw [hs1_pres (mReg r l) (fun j ↦ embedM_ne_mReg (by omega) j l)]
    simp [a6, a5, a4, a3, a2, a1, (hne_cm 3 l).symm, (hne_cm 2 l).symm,
      (hne_cm 1 l).symm, (hne_cm 0 l).symm]
  have hf1 := hf0.of_agree fun l _ ↦ hs1_m l
  have hs1_lo : ∀ addr < wb, s1.mem addr = x.mem addr := fun addr hlt ↦
    (hs1_out addr (by omega) (by omega)).trans (by change s0.mem addr = x.mem addr; rw [hs0_mem0])
  -- Step 4: Kosaraju SCC via Cslib.Algorithms.WordRAM.DFS.sccIndexCode
  obtain ⟨s2a, hs2a_ex, hdregs, hNv, hcur, hroff, hredge, hordB, hcompB, hs2a_m, hs2a_mem⟩ :=
    msrPrepSCCCode_spec hr6 (hfit.of_le (by omega)) hf1
  obtain ⟨y3, hy3_ex, hy3_comp, hy3_lo, _⟩ := sccIndexCode_spec (by omega : 0 < n)
    (adjListOfDigraph G) wb (n * n) (csrOffset_adjListOfDigraph_le G)
    (hfit.of_le (by omega)) hdregs hNv hcur hroff hredge hordB hcompB
    (by simpa [Data.comap, hs2a_mem, kOffAddr, kEdgeAddr] using hs1_csr)
  obtain ⟨s2, hs2_ex, ⟨hs2_comp, hs2_lo⟩, hs2_pres⟩ := ExecWithin.rename_post
    (embedM_injective (r := r) (m := 28) (by omega))
    (Q := fun st ↦
      (∀ u : Fin n, st.mem (bComp + u.val) = (sccIndex G u).val) ∧
      (∀ addr < wb, st.mem addr = s2a.mem addr))
    ⟨y3, hy3_ex, hy3_comp, hy3_lo⟩
  dsimp only [Data.comap] at hs2_comp hs2_lo
  have hs2_m : ∀ l : Fin 28, s2.regs (mReg r l) = s0.regs (mReg r l) := fun l ↦
    (hs2_pres (mReg r l) (fun j ↦ embedM_ne_mReg (by omega) j l)).trans
      ((hs2a_m l).trans (hs1_m l))
  have hf2 := hf0.of_agree fun l _ ↦ hs2_m l
  have hs2_lo0 : ∀ addr < wb, s2.mem addr = x.mem addr := fun addr hlt ↦
    (hs2_lo addr hlt).trans ((hs2a_mem ▸ rfl : s2a.mem addr = s1.mem addr).trans (hs1_lo addr hlt))
  -- Helper for prepFill + fillBlockCode
  have runFill : ∀ (s : Data (r + 64)) (dRegIdx lRegIdx : Fin 28) (dst len : ℕ),
      MsrFrame a n baseG baseS baseR wb N s →
      s.regs (mReg r dRegIdx) = dst → s.regs (mReg r lRegIdx) = len →
      Fits w (dst + len + 2) →
      ∃ s' : Data (r + 64),
        ExecWithin w (.seq (msrPrepFill r dRegIdx lRegIdx)
          (Code.rename (embedM r 8 (by omega)) fillBlockCode)) s s' (3 + (len * 5 + 4)) ∧
        (∀ j < len, s'.mem (dst + j) = 0) ∧
        (∀ addr, ¬ (dst ≤ addr ∧ addr < dst + len) → s'.mem addr = s.mem addr) ∧
        (∀ l : Fin 28, s'.regs (mReg r l) = s.regs (mReg r l)) := by
    intro s dIdx lIdx dst len hfs hdReg hlReg hfitF
    let f1 := s.set (c 0) dst
    let f2 := f1.set (c 1) len
    let f3 := f2.set (c 2) 0
    have ef1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (mReg r dIdx))) s f1 1 :=
      execCopy hdReg
    have ef2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (mReg r lIdx))) f1 f2 1 :=
      execCopy (by simp [f1, (hne_cm 0 lIdx).symm, hlReg])
    have ef3 : ExecWithin (B := .standard) w (.op (.copy (c 2) (mReg r 14))) f2 f3 1 :=
      execCopy (by simp [f2, f1, (hne_cm 1 14).symm, (hne_cm 0 14).symm, hfs.hZero])
    obtain ⟨yf, hyf_ex, hyf_z, hyf_out⟩ := fillBlockCode_spec (dst := dst) (len := len) (val := 0)
      hfitF (x := f3.comap (embedM r 8 (by omega)))
      (by change f3.regs (c 0) = dst; simp [f3, f2, f1, hne_c])
      (by change f3.regs (c 1) = len; simp [f3, f2, hne_c])
      (by change f3.regs (c 2) = 0; simp [f3])
    obtain ⟨s', hs'_ex, ⟨hs'_z, hs'_out⟩, hs'_pres⟩ := ExecWithin.rename_post
      (embedM_injective (r := r) (m := 8) (by omega))
      (Q := fun st ↦ (∀ j < len, st.mem (dst + j) = 0) ∧
        ∀ addr, ¬ (dst ≤ addr ∧ addr < dst + len) → st.mem addr = f3.mem addr)
      ⟨yf, hyf_ex, hyf_z, hyf_out⟩
    dsimp only [Data.comap] at hs'_z hs'_out
    refine ⟨s', ((ef1.seq (ef2.seq ef3)).seq hs'_ex).mono (by omega), hs'_z, hs'_out, fun l ↦ by
      rw [hs'_pres (mReg r l) (fun j ↦ embedM_ne_mReg (by omega) j l)]
      simp [f3, f2, f1, (hne_cm 2 l).symm, (hne_cm 1 l).symm, (hne_cm 0 l).symm]⟩
  -- Step 5: Zero baseHasInt (len N) and baseCondG (len N * N)
  obtain ⟨s3, hs3_ex, hs3_int0, hs3_out, hs3_m⟩ := runFill s2 9 6 bInt N hf2 hf2.hInt hf2.hPadN
    (hfit.of_le (by omega))
  have hf3 := hf2.of_agree fun l _ ↦ hs3_m l
  obtain ⟨s4, hs4_ex, hs4_cg0, hs4_out, hs4_m⟩ := runFill s3 10 16 bCondG (N * N) hf3 hf3.hCondG
    hf3.hNN (hfit.of_le (by omega))
  have hf4 := hf3.of_agree fun l _ ↦ hs4_m l
  have hs4_lo0 : ∀ addr < wb, s4.mem addr = x.mem addr := fun addr hlt ↦
    (hs4_out addr (by omega)).trans ((hs3_out addr (by omega)).trans (hs2_lo0 addr hlt))
  have hs4_comp : ∀ u : Fin n, s4.mem (bComp + u.val) = (sccIndex G u).val := fun u ↦ by
    have hu := u.isLt
    rw [hs4_out _ (by omega), hs3_out _ (by omega)]; exact hs2_comp u
  have hs4_int0 : ∀ c < N, s4.mem (bInt + c) = 0 := fun c hc ↦
    (hs4_out _ (by omega)).trans (hs3_int0 c hc)
  have hs4_G : BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG s4.mem := fun u v ↦ by
    have := fin_addr_lt u v
    rw [hs4_lo0 _ (by omega)]; exact hG u v
  have hs4_18 : s4.regs (mReg r 18) = x.regs (mReg r 18) := by
    rw [hs4_m 18, hs3_m 18, hs2_m 18, hs0_18_x]
  have hp1 := ep0.seq (hp1_ex.seq (ep2.seq (hs0_ex.seq (ha_ex.seq (hs1_ex.seq
    (hs2a_ex.seq (hs2_ex.seq (hs3_ex.seq hs4_ex))))))))
  exact ⟨s4, hp1.mono (by omega), hf4, hs4_18, hs4_lo0, hs4_comp, hs4_int0, hs4_cg0, hs4_G⟩

private theorem msrCodePart2_spec {σ : ℝ} {T : ℕ → ℕ} {r a n baseG baseS baseR wb w : ℕ}
    (mm : RectMatMulSubroutine σ T r) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ha1 : 1 ≤ a) (hn1 : 1 ≤ n) (ha_le : a ≤ Nat.ceil ((n : ℝ) ^ σ))
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (S : Fin a → Fin n)
    (hG_wb : baseG + n * n ≤ wb) (hS_wb : baseS + a ≤ wb) (hR_wb : baseR + a * n ≤ wb)
    (hfit : Fits w (msrWordBound mm a n wb))
    {s4 : Data (r + 64)}
    (hf4 : MsrFrame a n baseG baseS baseR wb (2 ^ Nat.clog 2 n) s4)
    (hs4_comp : ∀ u : Fin n, s4.mem (kCompAddr wb n (n * n) + u.val) = (sccIndex G u).val)
    (hs4_int0 : ∀ c < 2 ^ Nat.clog 2 n, s4.mem (kTopAddr wb n (n * n) + c) = 0)
    (hs4_cg0 : ∀ j < 2 ^ Nat.clog 2 n * 2 ^ Nat.clog 2 n,
      s4.mem (kTopAddr wb n (n * n) + 2 ^ Nat.clog 2 n + j) = 0)
    (hs4_G : BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG s4.mem)
    (hs4_S : ∀ i : Fin a, s4.mem (baseS + i.val) = (S i).val) :
    let k := Nat.clog 2 n
    ∃ y : Data (r + 64),
      ExecWithin w (msrCodePart2 mm) s4 y
        ((6 + (n * (n * 19 + 10) + 5)) + (4 + (a * 9 + 4)) + (6 + direachReachTime T a k) +
          (8 + (a * (n * 11 + 12) + 4))) ∧
      BoolMatAt (Matrix.of fun i v ↦ decide (Reachable G (S i) v)) baseR y.mem ∧
      y.regs (mReg r 18) = s4.regs (mReg r 18) ∧
      (∀ addr, addr < wb → ¬ (baseR ≤ addr ∧ addr < baseR + a * n) →
        y.mem addr = s4.mem addr) := by
  intro k
  let N := 2 ^ k
  have hN_eq : N = 2 ^ k := rfl
  have hnN : n ≤ N := (pow_clog_two_bounds hn1).1
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hm : (sccList G).length ≤ N := le_trans (sccList_length_le G) hnN
  let bComp := kCompAddr wb n (n * n)
  let bInt := kTopAddr wb n (n * n)
  let bCondG := bInt + N
  let bCondS := bCondG + N * N
  let bCondR := bCondS + a
  let bDirScr := bCondR + a * N
  have hbInt_def : bInt = wb + (10 * n + 3 + 2 * (n * n)) := by
    dsimp only [bInt]; unfold kTopAddr; omega
  have hbComp_lt : bComp + n = bInt := by dsimp only [bComp, bInt]; unfold kCompAddr kTopAddr; omega
  have hbCondG_def : bCondG = bInt + N := rfl
  have hbCondS_def : bCondS = bCondG + N * N := rfl
  have hbCondR_def : bCondR = bCondS + a := rfl
  have hbDirScr_def : bDirScr = bCondR + a * N := rfl
  have hscr_def : msrScratch mm a n =
      (10 * n + 3 + 2 * (n * n)) + N + N * N + a + a * N + direachScratch mm a N := rfl
  have hwb_def : msrWordBound mm a n wb =
      wb + msrScratch mm a n + N ^ 3 + 2 * (a * N) + 2 * N + n * n + 64 := rfl
  have ha_le_aN : a ≤ a * N := Nat.le_mul_of_pos_right a hN1
  have hN_le_NN : N ≤ N * N := Nat.le_mul_of_pos_left N hN1
  have hNN_le_N3 : N * N ≤ N ^ 3 := by rw [pow_succ, sq]; exact Nat.le_mul_of_pos_right _ hN1
  have ha_le_N : a ≤ Nat.ceil ((N : ℝ) ^ σ) := by
    have hpow : (n : ℝ) ^ σ ≤ (N : ℝ) ^ σ :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN) hσ0
    exact le_trans ha_le (Nat.ceil_mono hpow)
  let c (j : Fin 8) : Fin (r + 64) := ⟨j.val, by omega⟩
  have hne_cm : ∀ (j : Fin 8) (l : Fin 28), c j ≠ mReg r l := fun j l h ↦ by
    have := congrArg Fin.val h; simp only [c, mReg] at this; omega
  have hne_c : ∀ j₁ j₂ : Fin 8, j₁ ≠ j₂ → c j₁ ≠ c j₂ := fun j₁ j₂ hne h ↦
    hne (Fin.ext (by have := congrArg Fin.val h; simp only [c] at this; omega))
  -- Step 6: buildCondCode
  let b1 := s4.set (c 0) n; let b2 := b1.set (c 1) N; let b3 := b2.set (c 2) baseG
  let b4 := b3.set (c 3) bComp; let b5 := b4.set (c 4) bInt; let b6 := b5.set (c 5) bCondG
  have eb1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (mReg r 1))) s4 b1 1 := execCopy hf4.hN
  have eb2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (mReg r 6))) b1 b2 1 :=
    execCopy (by simp [b1, (hne_cm 0 6).symm, hf4.hPadN]; rfl)
  have eb3 : ExecWithin (B := .standard) w (.op (.copy (c 2) (mReg r 2))) b2 b3 1 :=
    execCopy (by simp [b2, b1, (hne_cm 1 2).symm, (hne_cm 0 2).symm, hf4.hBG])
  have eb4 : ExecWithin (B := .standard) w (.op (.copy (c 3) (mReg r 8))) b3 b4 1 :=
    execCopy (by simp [b3, b2, b1, (hne_cm 2 8).symm, (hne_cm 1 8).symm,
      (hne_cm 0 8).symm, hf4.hComp]; rfl)
  have eb5 : ExecWithin (B := .standard) w (.op (.copy (c 4) (mReg r 9))) b4 b5 1 :=
    execCopy (by simp [b4, b3, b2, b1, (hne_cm 3 9).symm, (hne_cm 2 9).symm,
      (hne_cm 1 9).symm, (hne_cm 0 9).symm, hf4.hInt]; rfl)
  have eb6 : ExecWithin (B := .standard) w (.op (.copy (c 5) (mReg r 10))) b5 b6 1 :=
    execCopy (by simp [b5, b4, b3, b2, b1, (hne_cm 4 10).symm,
      (hne_cm 3 10).symm, (hne_cm 2 10).symm, (hne_cm 1 10).symm, (hne_cm 0 10).symm,
      hf4.hCondG]; rfl)
  have hpb_ex : ExecWithin w (msrPrepBuildCond r) s4 b6 6 :=
    (eb1.seq (eb2.seq (eb3.seq (eb4.seq (eb5.seq eb6))))).mono (by omega)
  obtain ⟨y5, hy5_ex, hy5_cG, hy5_int, hy5_out⟩ := buildCondCode_spec
    (baseG := baseG) (baseComp := bComp) (baseHasInt := bInt) (baseCondG := bCondG) hnN G
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inl (by omega)) (hfit.of_le (by omega)) (x := b6.comap (embedM r 16 (by omega)))
    (by change b6.regs (c 0) = n; simp [b6, b5, b4, b3, b2, b1, hne_c])
    (by change b6.regs (c 1) = N; simp [b6, b5, b4, b3, b2, hne_c])
    (by change b6.regs (c 2) = baseG; simp [b6, b5, b4, b3, hne_c])
    (by change b6.regs (c 3) = bComp; simp [b6, b5, b4, hne_c])
    (by change b6.regs (c 4) = bInt; simp [b6, b5, hne_c])
    (by change b6.regs (c 5) = bCondG; simp [b6])
    hs4_G hs4_comp hs4_int0 hs4_cg0
  obtain ⟨s5, hs5_ex, ⟨hs5_cG, hs5_int, hs5_out⟩, hs5_pres⟩ := ExecWithin.rename_post
    (embedM_injective (r := r) (m := 16) (by omega))
    (Q := fun st ↦
      BoolMatAt (Matrix.of fun c₁ c₂ ↦
        decide ((padDigraph N hm (condensationDigraph G)).Adj c₁ c₂)) bCondG st.mem ∧
      (∀ c : Fin (sccList G).length,
        st.mem (bInt + c.val) = if sccHasInternalEdge G c then 1 else 0) ∧
      (∀ addr, ¬ (bInt ≤ addr ∧ addr < bInt + N) →
        ¬ (bCondG ≤ addr ∧ addr < bCondG + N * N) → st.mem addr = b6.mem addr))
    ⟨y5, hy5_ex, hy5_cG, hy5_int, hy5_out⟩
  dsimp only [Data.comap] at hs5_cG hs5_int hs5_out
  have hs5_m : ∀ l : Fin 28, s5.regs (mReg r l) = s4.regs (mReg r l) := fun l ↦ by
    rw [hs5_pres (mReg r l) (fun j ↦ embedM_ne_mReg (by omega) j l)]
    simp [b6, b5, b4, b3, b2, b1, (hne_cm 5 l).symm, (hne_cm 4 l).symm,
      (hne_cm 3 l).symm, (hne_cm 2 l).symm, (hne_cm 1 l).symm, (hne_cm 0 l).symm]
  have hf5 := hf4.of_agree fun l _ ↦ hs5_m l
  have hs5_lo0 : ∀ addr < wb, s5.mem addr = s4.mem addr := fun addr hlt ↦
    hs5_out addr (by omega) (by omega)
  have hs5_comp : ∀ u : Fin n, s5.mem (bComp + u.val) = (sccIndex G u).val := fun u ↦ by
    have hu := u.isLt
    exact (hs5_out _ (by omega) (by omega)).trans (hs4_comp u)
  -- Step 7: mapSourcesCode
  let m1 := s5.set (c 0) a; let m2 := m1.set (c 1) baseS; let m3 := m2.set (c 2) bComp
  let m4 := m3.set (c 3) bCondS
  have em1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (mReg r 0))) s5 m1 1 := execCopy hf5.hA
  have em2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (mReg r 3))) m1 m2 1 :=
    execCopy (by simp [m1, (hne_cm 0 3).symm, hf5.hBS])
  have em3 : ExecWithin (B := .standard) w (.op (.copy (c 2) (mReg r 8))) m2 m3 1 :=
    execCopy (by simp [m2, m1, (hne_cm 1 8).symm, (hne_cm 0 8).symm, hf5.hComp]; rfl)
  have em4 : ExecWithin (B := .standard) w (.op (.copy (c 3) (mReg r 11))) m3 m4 1 :=
    execCopy (by simp [m3, m2, m1, (hne_cm 2 11).symm, (hne_cm 1 11).symm,
      (hne_cm 0 11).symm, hf5.hCondS]; rfl)
  have hpm_ex : ExecWithin w (msrPrepMapSources r) s5 m4 4 :=
    (em1.seq (em2.seq (em3.seq em4))).mono (by omega)
  obtain ⟨y6, hy6_ex, hy6_cs, hy6_out⟩ := mapSourcesCode_spec
    (baseS := baseS) (baseComp := bComp) (baseOut := bCondS) S (fun u ↦ (sccIndex G u).val)
    (Or.inr (by omega)) (Or.inr (by omega)) (hfit.of_le (by omega))
    (x := m4.comap (embedM r 10 (by omega)))
    (by change m4.regs (c 0) = a; simp [m4, m3, m2, m1, hne_c])
    (by change m4.regs (c 1) = baseS; simp [m4, m3, m2, hne_c])
    (by change m4.regs (c 2) = bComp; simp [m4, m3, hne_c])
    (by change m4.regs (c 3) = bCondS; simp [m4])
    (fun i ↦ (hs5_lo0 _ (by have := i.isLt; omega)).trans (hs4_S i)) hs5_comp
  obtain ⟨s6, hs6_ex, ⟨hs6_cs, hs6_out⟩, hs6_pres⟩ := ExecWithin.rename_post
    (embedM_injective (r := r) (m := 10) (by omega))
    (Q := fun st ↦ (∀ i : Fin a, st.mem (bCondS + i.val) = (sccIndex G (S i)).val) ∧
      ∀ addr, ¬ (bCondS ≤ addr ∧ addr < bCondS + a) → st.mem addr = m4.mem addr)
    ⟨y6, hy6_ex, hy6_cs, hy6_out⟩
  dsimp only [Data.comap] at hs6_cs hs6_out
  have hs6_m : ∀ l : Fin 28, s6.regs (mReg r l) = s5.regs (mReg r l) := fun l ↦ by
    rw [hs6_pres (mReg r l) (fun j ↦ embedM_ne_mReg (by omega) j l)]
    simp [m4, m3, m2, m1, (hne_cm 3 l).symm, (hne_cm 2 l).symm,
      (hne_cm 1 l).symm, (hne_cm 0 l).symm]
  have hf6 := hf5.of_agree fun l _ ↦ hs6_m l
  -- Step 8: direachReachCode mm on padded condensation DAG
  let embD := embedM r (r + 36) le_rfl
  have hne_d : ∀ j : Fin 24, ∀ l : Fin 28, embD (dReg r j) ≠ mReg r l := fun j l ↦
    embedM_ne_mReg le_rfl (dReg r j) l
  have hdeq : ∀ j₁ j₂ : Fin 24, embD (dReg r j₁) = embD (dReg r j₂) ↔ j₁ = j₂ := fun j₁ j₂ ↦ by
    rw [(embedM_injective le_rfl).eq_iff, dReg_eq_iff]
  let d1 := s6.set (embD (dReg r 0)) a
  let d2 := d1.set (embD (dReg r 1)) N
  let d3 := d2.set (embD (dReg r 2)) bCondG
  let d4 := d3.set (embD (dReg r 3)) bCondS
  let d5 := d4.set (embD (dReg r 4)) bCondR
  let d6 := d5.set (embD (dReg r 5)) bDirScr
  have ed1 : ExecWithin (B := .standard) w (.op (.copy (embD (dReg r 0)) (mReg r 0))) s6 d1 1 :=
    execCopy hf6.hA
  have ed2 : ExecWithin (B := .standard) w (.op (.copy (embD (dReg r 1)) (mReg r 6))) d1 d2 1 :=
    execCopy (by simp [d1, (hne_d 0 6).symm, hf6.hPadN]; rfl)
  have ed3 : ExecWithin (B := .standard) w (.op (.copy (embD (dReg r 2)) (mReg r 10))) d2 d3 1 :=
    execCopy (by simp [d2, d1, (hne_d 1 10).symm, (hne_d 0 10).symm, hf6.hCondG]; rfl)
  have ed4 : ExecWithin (B := .standard) w (.op (.copy (embD (dReg r 3)) (mReg r 11))) d3 d4 1 :=
    execCopy (by simp [d3, d2, d1, (hne_d 2 11).symm, (hne_d 1 11).symm, (hne_d 0 11).symm,
      hf6.hCondS]; rfl)
  have ed5 : ExecWithin (B := .standard) w (.op (.copy (embD (dReg r 4)) (mReg r 12))) d4 d5 1 :=
    execCopy (by simp [d4, d3, d2, d1, (hne_d 3 12).symm, (hne_d 2 12).symm, (hne_d 1 12).symm,
      (hne_d 0 12).symm, hf6.hCondR]; rfl)
  have ed6 : ExecWithin (B := .standard) w (.op (.copy (embD (dReg r 5)) (mReg r 13))) d5 d6 1 :=
    execCopy (by simp [d5, d4, d3, d2, d1, (hne_d 4 13).symm, (hne_d 3 13).symm,
      (hne_d 2 13).symm, (hne_d 1 13).symm, (hne_d 0 13).symm, hf6.hDirScr]; rfl)
  have hpd_ex : ExecWithin w (msrPrepDireach r) s6 d6 6 :=
    (ed1.seq (ed2.seq (ed3.seq (ed4.seq (ed5.seq ed6))))).mono (by omega)
  let Gpad : Digraph (Fin N) := padDigraph N hm (condensationDigraph G)
  let Spad : Fin a → Fin N := fun i ↦ Fin.castLE hm (sccIndex G (S i))
  have hdD : DireachDisjoint a N bCondG bCondS bCondR bDirScr (direachScratch mm a N) :=
    ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
  have hfitD : Fits w (direachWordBound mm a N bCondG bCondS bCondR bDirScr) :=
    hfit.of_le (by rw [direachWordBound_eq_sum]; omega)
  have hd6_G : BoolMatAt (Matrix.of fun u v ↦ decide (Gpad.Adj u v)) bCondG
      (d6.comap embD).mem := fun u v ↦ by
    have := fin_addr_lt u v
    change s6.mem _ = _
    rw [hs6_out _ (by omega)]; exact hs5_cG u v
  obtain ⟨y7, hy7_ex, hy7_R, _, hy7_out⟩ := direachReachCode_spec mm hσ1 ha1 ha_le_N Gpad Spad
    hdD hfitD (x := d6.comap embD)
    (by change d6.regs (embD (dReg r 0)) = a; simp [d6, d5, d4, d3, d2, d1, hdeq])
    (by change d6.regs (embD (dReg r 1)) = N; simp [d6, d5, d4, d3, d2, hdeq])
    (by change d6.regs (embD (dReg r 2)) = bCondG; simp [d6, d5, d4, d3, hdeq])
    (by change d6.regs (embD (dReg r 3)) = bCondS; simp [d6, d5, d4, hdeq])
    (by change d6.regs (embD (dReg r 4)) = bCondR; simp [d6, d5, hdeq])
    (by change d6.regs (embD (dReg r 5)) = bDirScr; simp [d6])
    hd6_G (fun i ↦ hs6_cs i)
  obtain ⟨s7, hs7_ex, ⟨hs7_R, hs7_out⟩, hs7_pres⟩ := ExecWithin.rename_post
    (embedM_injective (r := r) (m := r + 36) le_rfl)
    (Q := fun st ↦ BoolMatAt (direachabilityIter Gpad Spad) bCondR st.mem ∧
      ∀ addr, ¬ (bCondR ≤ addr ∧ addr < bCondR + a * N) →
        ¬ (bDirScr ≤ addr ∧ addr < bDirScr + direachScratch mm a N) → st.mem addr = d6.mem addr)
    ⟨y7, hy7_ex, hy7_R, hy7_out⟩
  dsimp only [Data.comap] at hs7_R hs7_out
  have hs7_m : ∀ l : Fin 28, s7.regs (mReg r l) = s6.regs (mReg r l) := fun l ↦ by
    rw [hs7_pres (mReg r l) (fun j ↦ embedM_ne_mReg le_rfl j l)]
    simp [d6, d5, d4, d3, d2, d1, (hne_d 5 l).symm, (hne_d 4 l).symm, (hne_d 3 l).symm,
      (hne_d 2 l).symm, (hne_d 1 l).symm, (hne_d 0 l).symm]
  have hf7 := hf6.of_agree fun l _ ↦ hs7_m l
  -- Step 9: liftReachCode writes final reachability matrix at baseR
  let l1 := s7.set (c 0) a; let l2 := l1.set (c 1) n; let l3 := l2.set (c 2) N
  let l4 := l3.set (c 3) bCondS; let l5 := l4.set (c 4) bComp; let l6 := l5.set (c 5) bInt
  let l7 := l6.set (c 6) bCondR; let l8 := l7.set (c 7) baseR
  have el1 : ExecWithin (B := .standard) w (.op (.copy (c 0) (mReg r 0))) s7 l1 1 := execCopy hf7.hA
  have el2 : ExecWithin (B := .standard) w (.op (.copy (c 1) (mReg r 1))) l1 l2 1 :=
    execCopy (by simp [l1, (hne_cm 0 1).symm, hf7.hN])
  have el3 : ExecWithin (B := .standard) w (.op (.copy (c 2) (mReg r 6))) l2 l3 1 :=
    execCopy (by simp [l2, l1, (hne_cm 1 6).symm, (hne_cm 0 6).symm, hf7.hPadN]; rfl)
  have el4 : ExecWithin (B := .standard) w (.op (.copy (c 3) (mReg r 11))) l3 l4 1 :=
    execCopy (by simp [l3, l2, l1, (hne_cm 2 11).symm, (hne_cm 1 11).symm,
      (hne_cm 0 11).symm, hf7.hCondS]; rfl)
  have el5 : ExecWithin (B := .standard) w (.op (.copy (c 4) (mReg r 8))) l4 l5 1 :=
    execCopy (by simp [l4, l3, l2, l1, (hne_cm 3 8).symm, (hne_cm 2 8).symm,
      (hne_cm 1 8).symm, (hne_cm 0 8).symm, hf7.hComp]; rfl)
  have el6 : ExecWithin (B := .standard) w (.op (.copy (c 5) (mReg r 9))) l5 l6 1 :=
    execCopy (by simp [l5, l4, l3, l2, l1, (hne_cm 4 9).symm,
      (hne_cm 3 9).symm, (hne_cm 2 9).symm, (hne_cm 1 9).symm, (hne_cm 0 9).symm, hf7.hInt]; rfl)
  have el7 : ExecWithin (B := .standard) w (.op (.copy (c 6) (mReg r 12))) l6 l7 1 :=
    execCopy (by simp [l6, l5, l4, l3, l2, l1, (hne_cm 5 12).symm,
      (hne_cm 4 12).symm, (hne_cm 3 12).symm, (hne_cm 2 12).symm, (hne_cm 1 12).symm,
      (hne_cm 0 12).symm, hf7.hCondR]; rfl)
  have el8 : ExecWithin (B := .standard) w (.op (.copy (c 7) (mReg r 4))) l7 l8 1 :=
    execCopy (by simp [l7, l6, l5, l4, l3, l2, l1, (hne_cm 6 4).symm,
      (hne_cm 5 4).symm, (hne_cm 4 4).symm, (hne_cm 3 4).symm, (hne_cm 2 4).symm,
      (hne_cm 1 4).symm, (hne_cm 0 4).symm, hf7.hBR])
  have hpl_ex : ExecWithin w (msrPrepLiftReach r) s7 l8 8 :=
    (el1.seq (el2.seq (el3.seq (el4.seq (el5.seq (el6.seq (el7.seq el8))))))).mono (by omega)
  have hGpad_topo : IsTopoOrdered Gpad :=
    isTopoOrdered_padDigraph hm (isTopoOrdered_condensationDigraph G)
  have hs7_CR : ∀ (i : Fin a) (c' : Fin (sccList G).length),
      l8.mem (bCondR + i.val * N + c'.val) =
        if Reachable (condensationDigraph G) (sccIndex G (S i)) c' then 1 else 0 := fun i c' ↦ by
    change s7.mem (bCondR + i.val * N + (Fin.castLE hm c').val) = _
    rw [hs7_R i (Fin.castLE hm c')]
    have hiff : direachabilityIter Gpad Spad i (Fin.castLE hm c') = true ↔
        Reachable (condensationDigraph G) (sccIndex G (S i)) c' := by
      rw [direachabilityIter_correct hGpad_topo Spad i (Fin.castLE hm c')]
      exact reachable_padDigraph_iff hm (sccIndex G (S i)) c'
    by_cases hr : Reachable (condensationDigraph G) (sccIndex G (S i)) c'
    · simp [hiff.mpr hr, hr]
    · have hfalse : direachabilityIter Gpad Spad i (Fin.castLE hm c') = false :=
        Bool.eq_false_iff.mpr (fun ht ↦ hr (hiff.mp ht))
      simp [hfalse, hr]
  obtain ⟨y8, hy8_ex, hy8_R, hy8_out⟩ := liftReachCode_spec
    (baseCondS := bCondS) (baseComp := bComp) (baseHasInt := bInt) (baseCondR := bCondR)
    (baseR := baseR) hnN G S
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (hfit.of_le (by omega)) (x := l8.comap (embedM r 16 (by omega)))
    (by change l8.regs (c 0) = a; simp [l8, l7, l6, l5, l4, l3, l2, l1, hne_c])
    (by change l8.regs (c 1) = n; simp [l8, l7, l6, l5, l4, l3, l2, hne_c])
    (by change l8.regs (c 2) = N; simp [l8, l7, l6, l5, l4, l3, hne_c])
    (by change l8.regs (c 3) = bCondS; simp [l8, l7, l6, l5, l4, hne_c])
    (by change l8.regs (c 4) = bComp; simp [l8, l7, l6, l5, hne_c])
    (by change l8.regs (c 5) = bInt; simp [l8, l7, l6, hne_c])
    (by change l8.regs (c 6) = bCondR; simp [l8, l7, hne_c])
    (by change l8.regs (c 7) = baseR; simp [l8])
    (fun i ↦ by
      have hi := i.isLt
      change s7.mem _ = _; rw [hs7_out _ (by omega) (by omega)]; exact hs6_cs i)
    (fun v ↦ by
      have hv := v.isLt
      change s7.mem _ = _
      rw [hs7_out _ (by omega) (by omega)]
      change s6.mem _ = _
      rw [hs6_out _ (by omega)]; exact hs5_comp v)
    (fun c' ↦ by
      have hc := lt_of_lt_of_le c'.isLt hm
      change s7.mem _ = _
      rw [hs7_out _ (by omega) (by omega)]
      change s6.mem _ = _
      rw [hs6_out _ (by omega)]; exact hs5_int c')
    hs7_CR
  obtain ⟨s8, hs8_ex, ⟨hs8_R, hs8_out⟩, hs8_pres⟩ := ExecWithin.rename_post
    (embedM_injective (r := r) (m := 16) (by omega))
    (Q := fun st ↦ BoolMatAt (Matrix.of fun i v ↦ decide (Reachable G (S i) v)) baseR st.mem ∧
      ∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * n) → st.mem addr = l8.mem addr)
    ⟨y8, hy8_ex, hy8_R, hy8_out⟩
  dsimp only [Data.comap] at hs8_R hs8_out
  have hs8_18 : s8.regs (mReg r 18) = s4.regs (mReg r 18) := by
    rw [hs8_pres (mReg r 18) (fun j ↦ embedM_ne_mReg (by omega) j 18)]
    have h18_l : l8.regs (mReg r 18) = s7.regs (mReg r 18) := by
      simp [l8, l7, l6, l5, l4, l3, l2, l1, (hne_cm 7 18).symm,
        (hne_cm 6 18).symm, (hne_cm 5 18).symm, (hne_cm 4 18).symm, (hne_cm 3 18).symm,
        (hne_cm 2 18).symm, (hne_cm 1 18).symm, (hne_cm 0 18).symm]
    rw [h18_l, hs7_m 18, hs6_m 18, hs5_m 18]
  have hs8_lo : ∀ addr, addr < wb → ¬ (baseR ≤ addr ∧ addr < baseR + a * n) →
      s8.mem addr = s4.mem addr := fun addr hlt hnotR ↦ by
    rw [hs8_out addr hnotR]
    change s7.mem addr = s4.mem addr
    rw [hs7_out addr (by omega) (by omega)]
    change s6.mem addr = s4.mem addr
    rw [hs6_out addr (by omega)]
    exact hs5_lo0 addr hlt
  have hp2 := hpb_ex.seq (hs5_ex.seq (hpm_ex.seq (hs6_ex.seq
    (hpd_ex.seq (hs7_ex.seq (hpl_ex.seq hs8_ex))))))
  exact ⟨s8, hp2.mono (by omega), hs8_R, hs8_18, hs8_lo⟩

/-- **Exact Word-RAM specification of `msrCode mm`** on any general `n`-vertex digraph `G` and `a`
sources `S` (`1 ≤ a ≤ ⌈n^σ⌉`, `1 ≤ n`): computes exact non-reflexive reachability at `baseR` in at
most `msrTime T a n` instructions, preserving `mReg r 18` and all memory `< wb` outside
`[baseR, baseR + a * n)`. -/
theorem msrCode_spec {σ : ℝ} {T : ℕ → ℕ} {r a n baseG baseS baseR wb w : ℕ}
    (mm : RectMatMulSubroutine σ T r) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (ha1 : 1 ≤ a) (hn1 : 1 ≤ n) (ha_le : a ≤ Nat.ceil ((n : ℝ) ^ σ))
    (G : Digraph (Fin n)) [DecidableRel G.Adj] (S : Fin a → Fin n)
    (hG_wb : baseG + n * n ≤ wb) (hS_wb : baseS + a ≤ wb) (hR_wb : baseR + a * n ≤ wb)
    (hfit : Fits w (msrWordBound mm a n wb))
    {x : Data (r + 64)}
    (h0 : x.regs (mReg r 0) = a) (h1 : x.regs (mReg r 1) = n)
    (h2 : x.regs (mReg r 2) = baseG) (h3 : x.regs (mReg r 3) = baseS)
    (h4 : x.regs (mReg r 4) = baseR) (h5 : x.regs (mReg r 5) = wb)
    (hG : BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG x.mem)
    (hS : ∀ i : Fin a, x.mem (baseS + i.val) = (S i).val) :
    ∃ y : Data (r + 64),
      ExecWithin w (msrCode mm) x y (msrTime T a n) ∧
      BoolMatAt (Matrix.of fun i v ↦ decide (Reachable G (S i) v)) baseR y.mem ∧
      y.regs (mReg r 18) = x.regs (mReg r 18) ∧
      (∀ addr, addr < wb → ¬ (baseR ≤ addr ∧ addr < baseR + a * n) → y.mem addr = x.mem addr) := by
  obtain ⟨s4, h1, hf4, h18_4, hlo4, hcomp4, hint4, hcg4, hG4⟩ :=
    msrCodePart1_spec mm hn1 G hG_wb hfit h0 h1 h2 h3 h4 h5 hG
  have hs4_S : ∀ i : Fin a, s4.mem (baseS + i.val) = (S i).val := fun i ↦
    (hlo4 _ (by have := i.isLt; omega)).trans (hS i)
  obtain ⟨y, h2, hyR, h18_y, hlo_y⟩ :=
    msrCodePart2_spec mm hσ0 hσ1 ha1 hn1 ha_le G S hG_wb hS_wb hR_wb hfit hf4
      hcomp4 hint4 hcg4 hG4 hs4_S
  refine ⟨y, (h1.seq h2).mono (by unfold msrTime; dsimp only; omega), hyR, h18_y.trans h18_4,
    fun addr hlt hnotR ↦ (hlo_y addr hlt hnotR).trans (hlo4 addr hlt)⟩

end Papers.arxiv_2606_25612
