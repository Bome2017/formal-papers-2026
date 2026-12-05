module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lujia Wang, Huan Zhou, "A planar signed
   graph with circular chromatic number five", arXiv:2610.34118,
   https://arxiv.org/abs/2610.34118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.Simple
public import Mathlib.Data.Set.Card

/-!
# Concrete Signed Graphs: $T^-$, $T^+$, $H_{\mathrm{base}}$, $\widehat{H}$, and $(G, \sigma)$

This module constructs the finite signed simple graphs from Section 2 of Wang and Zhou:
the negative filling $T^-$ on $4$ vertices, the positive filling $T^+$ on $9$ vertices
(Figure 1), the $11$-vertex base $H_{\mathrm{base}}$ and $30$-vertex gadget $\widehat{H}$
(Figure 2), and the $85$-vertex signed triangulation $(G, \sigma)$ (Figure 3). It establishes
cyclic symmetry of $T^+$, exact signed embeddings of all constituent pieces, and the edge count
$|E(G)| = 249 = 3 \cdot 85 - 6$.

## Main declarations

* `Papers.arxiv_2610_34118.ofSignFn`: build a `SimpleGraph.SignedGraph V` from a
  symmetric zero-diagonal `{-1, 0, 1}`-valued sign function.
* `Papers.arxiv_2610_34118.TMinus`, `TPlus`, `tpRot`, `TPlusSwitched`.
* `Papers.arxiv_2610_34118.HBase`, `HHat`, `embedHBase`, `embedRed`, `embedP`, `embedQ`.
* `Papers.arxiv_2610_34118.G85`, `embedK4`, `embedHHat`, `ncard_edgeSet_G85`.
-/

public section

namespace Papers.arxiv_2610_34118

/-! ### 1. Signed Simple Graphs from Computable Sign Functions -/

/-- Convert a nonzero integer sign to `ℤˣ` (`1` if `z = 1`, `-1` otherwise). -/
@[expose] def intToUnit (z : ℤ) : ℤˣ := if z = 1 then 1 else -1

theorem intToUnit_def (z : ℤ) : intToUnit z = if z = 1 then 1 else -1 := by rfl

@[simp] theorem intToUnit_one : intToUnit 1 = 1 := by rw [intToUnit_def]; simp
@[simp] theorem intToUnit_neg_one : intToUnit (-1) = -1 := by rw [intToUnit_def]; decide

/-- Build a `SimpleGraph.SignedGraph V` from a symmetric, zero-diagonal integer sign function
`f : V → V → ℤ`, where `f u v ≠ 0` indicates adjacency and `intToUnit (f u v)` gives the sign. -/
def ofSignFn {V : Type*} (f : V → V → ℤ) (hsym : ∀ u v, f u v = f v u)
    (hdiag : ∀ u, f u u = 0) : SimpleGraph.SignedGraph V where
  ground :=
    { Adj := fun u v ↦ f u v ≠ 0
      symm := ⟨fun u v h ↦ by rwa [hsym v u]⟩
      loopless := ⟨fun u h ↦ h (hdiag u)⟩ }
  sign e := Sym2.lift ⟨fun u v ↦ intToUnit (f u v), fun u v ↦ congrArg intToUnit (hsym u v)⟩ e.1

@[simp]
theorem ofSignFn_adj {V : Type*} (f : V → V → ℤ) (hsym : ∀ u v, f u v = f v u)
    (hdiag : ∀ u, f u u = 0) {u v : V} :
    (ofSignFn f hsym hdiag).ground.Adj u v ↔ f u v ≠ 0 := by rfl

@[simp]
theorem ofSignFn_edgeSign {V : Type*} (f : V → V → ℤ) (hsym : ∀ u v, f u v = f v u)
    (hdiag : ∀ u, f u u = 0) {u v : V} (h : (ofSignFn f hsym hdiag).ground.Adj u v) :
    (ofSignFn f hsym hdiag).edgeSign h = intToUnit (f u v) := by rfl

/-- Look up an undirected signed edge `(u, v)` in an explicit list of `(a, b, s)` entries. -/
@[expose] def listSignFn {n : ℕ} (edges : List (Fin n × Fin n × ℤ)) (u v : Fin n) : ℤ :=
  match edges.find? (fun e ↦ (e.1 == u && e.2.1 == v) || (e.1 == v && e.2.1 == u)) with
  | some e => e.2.2
  | none => 0

theorem listSignFn_symm {n : ℕ} (edges : List (Fin n × Fin n × ℤ)) (u v : Fin n) :
    listSignFn edges u v = listSignFn edges v u := by
  unfold listSignFn
  have hpred : (fun e : Fin n × Fin n × ℤ ↦
        (e.1 == u && e.2.1 == v) || (e.1 == v && e.2.1 == u)) =
      (fun e ↦ (e.1 == v && e.2.1 == u) || (e.1 == u && e.2.1 == v)) := by
    funext e; exact Bool.or_comm _ _
  rw [hpred]

theorem listSignFn_diag {n : ℕ} (edges : List (Fin n × Fin n × ℤ))
    (hloop : ∀ e ∈ edges, e.1 ≠ e.2.1) (u : Fin n) :
    listSignFn edges u u = 0 := by
  unfold listSignFn
  have hnone :
      edges.find? (fun e ↦ (e.1 == u && e.2.1 == u) || (e.1 == u && e.2.1 == u)) = none := by
    rw [List.find?_eq_none]
    intro e he
    simp only [Bool.or_self, Bool.and_eq_true, beq_iff_eq, not_and]
    intro h1 h2
    exact hloop e he (h1.trans h2.symm)
  rw [hnone]

/-! ### 2. The Triangular Fillings $T^-$ and $T^+$ (Figure 1) -/

/-- Outer vertex `u` of $T^-$ (`Fin 4`). -/
abbrev tmU : Fin 4 := 0
/-- Outer vertex `v` of $T^-$ (`Fin 4`). -/
abbrev tmV : Fin 4 := 1
/-- Outer vertex `w` of $T^-$ (`Fin 4`). -/
abbrev tmW : Fin 4 := 2
/-- Interior vertex `t` of $T^-$ (`Fin 4`). -/
abbrev tmT : Fin 4 := 3

/-- The negative filling $T^- = (K_4, -)$ on `Fin 4` (Figure 1(a)). -/
def TMinus : SimpleGraph.SignedGraph (Fin 4) :=
  (SimpleGraph.completeGraph (Fin 4)).toAllNeg

theorem TMinus_def : TMinus = (SimpleGraph.completeGraph (Fin 4)).toAllNeg := by rfl

@[simp]
theorem TMinus_adj {u v : Fin 4} : TMinus.ground.Adj u v ↔ u ≠ v := by rfl

@[simp]
theorem TMinus_edgeSign {u v : Fin 4} (h : TMinus.ground.Adj u v) : TMinus.edgeSign h = -1 := by
  rfl

instance instDecidableRelTMinusAdj : DecidableRel TMinus.ground.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v) TMinus_adj.symm

/-- Outer vertex `u` of $T^+$ (`Fin 9`, Figure 1(b)). -/
abbrev tpU : Fin 9 := 0
/-- Outer vertex `v` of $T^+$ (`Fin 9`). -/
abbrev tpV : Fin 9 := 1
/-- Outer vertex `w` of $T^+$ (`Fin 9`). -/
abbrev tpW : Fin 9 := 2
/-- Inner triangle vertex `x` of $T^+$ (`Fin 9`). -/
abbrev tpX : Fin 9 := 3
/-- Inner triangle vertex `y` of $T^+$ (`Fin 9`). -/
abbrev tpY : Fin 9 := 4
/-- Inner triangle vertex `z` of $T^+$ (`Fin 9`). -/
abbrev tpZ : Fin 9 := 5
/-- Subdivided interior vertex `t_u` of $T^+$ (`Fin 9`). -/
abbrev tpTu : Fin 9 := 6
/-- Subdivided interior vertex `t_v` of $T^+$ (`Fin 9`). -/
abbrev tpTv : Fin 9 := 7
/-- Subdivided interior vertex `t_w` of $T^+$ (`Fin 9`). -/
abbrev tpTw : Fin 9 := 8

/-- Explicit list of the 21 signed edges of $T^+$ (12 positive, 9 negative; Figure 1(b)). -/
@[expose] def tpEdges : List (Fin 9 × Fin 9 × ℤ) :=
  -- Positive edges (12):
  [ (tpV, tpU, 1), (tpU, tpW, 1), (tpW, tpV, 1),
    (tpV, tpY, 1), (tpU, tpZ, 1), (tpW, tpX, 1),
    (tpV, tpTv, 1), (tpTv, tpX, 1),
    (tpU, tpTu, 1), (tpTu, tpY, 1),
    (tpW, tpTw, 1), (tpTw, tpZ, 1),
  -- Negative edges (9):
    (tpV, tpX, -1), (tpU, tpY, -1), (tpW, tpZ, -1),
    (tpX, tpY, -1), (tpY, tpZ, -1), (tpZ, tpX, -1),
    (tpTv, tpY, -1), (tpTu, tpZ, -1), (tpTw, tpX, -1) ]

/-- Computable sign function of $T^+$ on `Fin 9`. -/
@[expose] def tpSignFn (u v : Fin 9) : ℤ := listSignFn tpEdges u v

theorem tpSignFn_symm (u v : Fin 9) : tpSignFn u v = tpSignFn v u := listSignFn_symm tpEdges u v

theorem tpSignFn_diag (u : Fin 9) : tpSignFn u u = 0 :=
  listSignFn_diag tpEdges (by decide) u

/-- The positive filling $T^+$ on `Fin 9` (Figure 1(b)). -/
def TPlus : SimpleGraph.SignedGraph (Fin 9) :=
  ofSignFn tpSignFn tpSignFn_symm tpSignFn_diag

theorem TPlus_adj {u v : Fin 9} : TPlus.ground.Adj u v ↔ tpSignFn u v ≠ 0 := by rfl

theorem TPlus_edgeSign {u v : Fin 9} (h : TPlus.ground.Adj u v) :
    TPlus.edgeSign h = intToUnit (tpSignFn u v) := by rfl

instance instDecidableRelTPlusAdj : DecidableRel TPlus.ground.Adj :=
  fun u v ↦ decidable_of_iff (tpSignFn u v ≠ 0) TPlus_adj.symm

/-- Cyclic order-3 automorphism of $T^+$:
`(u, v, w) ↦ (v, w, u)`, `(y, x, z) ↦ (x, z, y)`, `(t_u, t_v, t_w) ↦ (t_v, t_w, t_u)`. -/
@[expose] def tpRot : Fin 9 → Fin 9
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 5
  | 4 => 3
  | 5 => 4
  | 6 => 7
  | 7 => 8
  | 8 => 6

theorem tpRot_signFn (a b : Fin 9) : tpSignFn (tpRot a) (tpRot b) = tpSignFn a b := by
  revert a b; decide

theorem tpRot_adj {a b : Fin 9} (h : TPlus.ground.Adj a b) :
    TPlus.ground.Adj (tpRot a) (tpRot b) := by
  rw [TPlus_adj, tpRot_signFn]; exact TPlus_adj.mp h

theorem tpRot_edgeSign {a b : Fin 9} (h : TPlus.ground.Adj a b) :
    TPlus.edgeSign (tpRot_adj h) = TPlus.edgeSign h := by
  rw [TPlus_edgeSign, TPlus_edgeSign, tpRot_signFn]

/-- Switching potential for $T^+$ that switches only vertex `u = 0` (Figure 5(c)). -/
@[expose] def tpSwitchU : Fin 9 → ℤˣ := fun v ↦ if v = tpU then -1 else 1

/-- $T^+$ after switching vertex `u`, used to fill the blue regions $P$ and $Q$ in $\widehat{H}$. -/
def TPlusSwitched : SimpleGraph.SignedGraph (Fin 9) := TPlus.switchBy tpSwitchU

theorem TPlusSwitched_def : TPlusSwitched = TPlus.switchBy tpSwitchU := by rfl

theorem TPlusSwitched_adj {a b : Fin 9} :
    TPlusSwitched.ground.Adj a b ↔ TPlus.ground.Adj a b := by rfl

/-- Computable sign function of $T^+$ switched at `u`. -/
@[expose] def tpSwitchedSignFn (a b : Fin 9) : ℤ :=
  if (a == tpU) != (b == tpU) then -tpSignFn a b else tpSignFn a b

theorem tpSwitchedSignFn_eq {a b : Fin 9} (h : TPlusSwitched.ground.Adj a b) :
    TPlusSwitched.edgeSign h = intToUnit (tpSwitchedSignFn a b) := by
  have hval : ∀ x y : Fin 9, tpSignFn x y = 0 ∨ tpSignFn x y = 1 ∨ tpSignFn x y = -1 := by decide
  have hadj : TPlus.ground.Adj a b := TPlusSwitched_adj.mp h
  have hsign_eq : TPlusSwitched.edgeSign h =
      tpSwitchU a * TPlus.edgeSign hadj * tpSwitchU b := by
    change (TPlus.switchBy tpSwitchU).edgeSign hadj = _
    exact TPlus.edgeSign_switchBy tpSwitchU hadj
  rw [hsign_eq, TPlus_edgeSign]
  rcases hval a b with h0 | h1 | h2
  · exact absurd h0 (TPlus_adj.mp hadj)
  · rw [h1, intToUnit_one]
    unfold tpSwitchU tpSwitchedSignFn
    rw [h1]
    by_cases ha : a = tpU <;> by_cases hb : b = tpU <;> simp [ha, hb]
  · rw [h2, intToUnit_neg_one]
    unfold tpSwitchU tpSwitchedSignFn
    rw [h2]
    by_cases ha : a = tpU <;> by_cases hb : b = tpU <;> simp [ha, hb]

/-! ### 3. The 11-Vertex Base $H_{\mathrm{base}}$ and 30-Vertex Gadget $\widehat{H}$ (Figure 2) -/

/-- Outer vertex `w_1` of $H_{\mathrm{base}}$ (`Fin 11`, Figure 2(a)). -/
abbrev hbW1 : Fin 11 := 0
/-- Outer vertex `w_2` of $H_{\mathrm{base}}$ (`Fin 11`). -/
abbrev hbW2 : Fin 11 := 1
/-- Outer vertex `w_3` of $H_{\mathrm{base}}$ (`Fin 11`). -/
abbrev hbW3 : Fin 11 := 2
/-- Interior vertex `s_1` of $H_{\mathrm{base}}$ (`Fin 11`). -/
abbrev hbS1 : Fin 11 := 3
/-- Interior vertex `s_2` of $H_{\mathrm{base}}$ (`Fin 11`). -/
abbrev hbS2 : Fin 11 := 4
/-- Interior vertex `t` of $H_{\mathrm{base}}$ (`Fin 11`). -/
abbrev hbT : Fin 11 := 5
/-- Interior vertex `t_3` of $H_{\mathrm{base}}$ (`Fin 11`). -/
abbrev hbT3 : Fin 11 := 6
/-- Interior vertex `z` of $H_{\mathrm{base}}$ (`Fin 11`). -/
abbrev hbZ : Fin 11 := 7
/-- Interior vertex `t_1` of $H_{\mathrm{base}}$ (`Fin 11`). -/
abbrev hbT1 : Fin 11 := 8
/-- Interior vertex `s` of $H_{\mathrm{base}}$ (`Fin 11`). -/
abbrev hbS : Fin 11 := 9
/-- Interior vertex `t_2` of $H_{\mathrm{base}}$ (`Fin 11`). -/
abbrev hbT2 : Fin 11 := 10

/-- Explicit list of the 27 signed edges of $H_{\mathrm{base}}$ (2 positive, 25 negative;
Figure 2(a)). -/
@[expose] def hbEdges : List (Fin 11 × Fin 11 × ℤ) :=
  [ (hbW1, hbW3, -1), (hbW1, hbW2, -1), (hbW1, hbS1, -1), (hbW1, hbT, -1),
    (hbW1, hbT3, -1), (hbW1, hbT1, -1),
    (hbW3, hbW2, -1), (hbW3, hbS1, -1), (hbW3, hbS2, -1), (hbW3, hbZ, -1),
    (hbW2, hbT3, -1), (hbW2, hbZ, -1),
    (hbS1, hbS2, -1), (hbS1, hbT, -1), (hbS1, hbS, 1),
    (hbS2, hbZ, -1), (hbS2, hbS, 1), (hbS2, hbT2, -1),
    (hbT, hbT1, -1), (hbT, hbS, -1),
    (hbT3, hbZ, -1), (hbT3, hbT1, -1), (hbT3, hbT2, -1),
    (hbZ, hbT2, -1),
    (hbT1, hbS, -1), (hbT1, hbT2, -1),
    (hbS, hbT2, -1) ]

/-- Computable sign function of $H_{\mathrm{base}}$ on `Fin 11`. -/
@[expose] def hbSignFn (u v : Fin 11) : ℤ := listSignFn hbEdges u v

theorem hbSignFn_symm (u v : Fin 11) : hbSignFn u v = hbSignFn v u := listSignFn_symm hbEdges u v

theorem hbSignFn_diag (u : Fin 11) : hbSignFn u u = 0 :=
  listSignFn_diag hbEdges (by decide) u

/-- The 11-vertex signed base graph $H_{\mathrm{base}}$ of $\widehat{H}$ (Figure 2(a)). -/
def HBase : SimpleGraph.SignedGraph (Fin 11) :=
  ofSignFn hbSignFn hbSignFn_symm hbSignFn_diag

theorem HBase_adj {u v : Fin 11} : HBase.ground.Adj u v ↔ hbSignFn u v ≠ 0 := by rfl

instance instDecidableRelHBaseAdj : DecidableRel HBase.ground.Adj :=
  fun u v ↦ decidable_of_iff (hbSignFn u v ≠ 0) HBase_adj.symm

/-- Outer vertex `w_1` of $\widehat{H}$ (`Fin 30`, Figure 2(a)). -/
abbrev hhW1 : Fin 30 := 0
/-- Outer vertex `w_2` of $\widehat{H}$ (`Fin 30`). -/
abbrev hhW2 : Fin 30 := 1
/-- Outer vertex `w_3` of $\widehat{H}$ (`Fin 30`). -/
abbrev hhW3 : Fin 30 := 2
/-- Base vertex `s_1` of $\widehat{H}$ (`Fin 30`). -/
abbrev hhS1 : Fin 30 := 3
/-- Base vertex `s_2` of $\widehat{H}$ (`Fin 30`). -/
abbrev hhS2 : Fin 30 := 4
/-- Base vertex `t` of $\widehat{H}$ (`Fin 30`). -/
abbrev hhT : Fin 30 := 5
/-- Base vertex `t_3` of $\widehat{H}$ (`Fin 30`). -/
abbrev hhT3 : Fin 30 := 6
/-- Base vertex `z` of $\widehat{H}$ (`Fin 30`). -/
abbrev hhZ : Fin 30 := 7
/-- Base vertex `t_1` of $\widehat{H}$ (`Fin 30`). -/
abbrev hhT1 : Fin 30 := 8
/-- Base vertex `s` of $\widehat{H}$ (`Fin 30`). -/
abbrev hhS : Fin 30 := 9
/-- Base vertex `t_2` of $\widehat{H}$ (`Fin 30`). -/
abbrev hhT2 : Fin 30 := 10

/-- The 7 red triangular faces of $H_{\mathrm{base}}$ filled with $T^-$:
`R, E, H, U, K, F, L`. -/
@[expose] def redFaces : Fin 7 → Fin 11 × Fin 11 × Fin 11
  | 0 => (hbW1, hbS1, hbW3) -- R
  | 1 => (hbW3, hbZ, hbW2)  -- E
  | 2 => (hbW3, hbS2, hbZ)  -- H
  | 3 => (hbS2, hbT2, hbZ)  -- U
  | 4 => (hbT3, hbZ, hbT2)  -- K
  | 5 => (hbW2, hbZ, hbT3)  -- F
  | 6 => (hbW1, hbT3, hbT1) -- L

/-- Embed $H_{\mathrm{base}}$ (`Fin 11`) into $\widehat{H}$ (`Fin 30`). -/
@[expose] def embedHBase (v : Fin 11) : Fin 30 := Fin.castLE (by decide) v

/-- Embed the `k`-th red $T^-$ filling (`Fin 4`) into $\widehat{H}$ (`Fin 30`). -/
@[expose] def embedRed (k : Fin 7) : Fin 4 → Fin 30
  | 0 => embedHBase (redFaces k).1
  | 1 => embedHBase (redFaces k).2.1
  | 2 => embedHBase (redFaces k).2.2
  | 3 => ⟨11 + k.val, by omega⟩

/-- Embed the blue $T^+$ filling of region $P$ (`u ↦ t, v ↦ s1, w ↦ s`) into $\widehat{H}$. -/
@[expose] def embedP : Fin 9 → Fin 30
  | 0 => hhT   -- u = t
  | 1 => hhS1  -- v = s1
  | 2 => hhS   -- w = s
  | 3 => 18    -- x
  | 4 => 19    -- y
  | 5 => 20    -- z
  | 6 => 21    -- t_u
  | 7 => 22    -- t_v
  | 8 => 23    -- t_w

/-- Embed the blue $T^+$ filling of region $Q$ (`u ↦ t2, v ↦ s2, w ↦ s`) into $\widehat{H}$. -/
@[expose] def embedQ : Fin 9 → Fin 30
  | 0 => hhT2  -- u = t2
  | 1 => hhS2  -- v = s2
  | 2 => hhS   -- w = s
  | 3 => 24    -- x
  | 4 => 25    -- y
  | 5 => 26    -- z
  | 6 => 27    -- t_u
  | 7 => 28    -- t_v
  | 8 => 29    -- t_w

/-- All signed edges of $\widehat{H}$:
27 base edges + 21 red filling edges + 18 edges for $P$ + 18 edges for $Q$ = 84 edges. -/
@[expose] def hhEdges : List (Fin 30 × Fin 30 × ℤ) :=
  let baseE := hbEdges.map fun (a, b, s) ↦ (embedHBase a, embedHBase b, s)
  let redE := (List.finRange 7).flatMap fun k ↦
    let v : Fin 30 := ⟨11 + k.val, by omega⟩
    let (a, b, c) := redFaces k
    [(v, embedHBase a, -1), (v, embedHBase b, -1), (v, embedHBase c, -1)]
  let tpIntEdges := tpEdges.filter fun (a, b, _) ↦ 3 ≤ a.val ∨ 3 ≤ b.val
  let pE := tpIntEdges.map fun (a, b, _) ↦ (embedP a, embedP b, tpSwitchedSignFn a b)
  let qE := tpIntEdges.map fun (a, b, _) ↦ (embedQ a, embedQ b, tpSwitchedSignFn a b)
  baseE ++ redE ++ pE ++ qE

/-- Computable sign function of $\widehat{H}$ on `Fin 30`. -/
@[expose] def hhSignFn (u v : Fin 30) : ℤ := listSignFn hhEdges u v

theorem hhSignFn_symm (u v : Fin 30) : hhSignFn u v = hhSignFn v u := listSignFn_symm hhEdges u v

theorem hhSignFn_diag (u : Fin 30) : hhSignFn u u = 0 :=
  listSignFn_diag hhEdges (by decide) u

/-- The 30-vertex signed gadget $\widehat{H}$ (Figure 2). -/
def HHat : SimpleGraph.SignedGraph (Fin 30) :=
  ofSignFn hhSignFn hhSignFn_symm hhSignFn_diag

theorem HHat_adj {u v : Fin 30} : HHat.ground.Adj u v ↔ hhSignFn u v ≠ 0 := by rfl

theorem HHat_edgeSign {u v : Fin 30} (h : HHat.ground.Adj u v) :
    HHat.edgeSign h = intToUnit (hhSignFn u v) := by rfl

instance instDecidableRelHHatAdj : DecidableRel HHat.ground.Adj :=
  fun u v ↦ decidable_of_iff (hhSignFn u v ≠ 0) HHat_adj.symm

/-- `embedHBase` preserves edge signs into `HHat`. -/
theorem hhSignFn_embedHBase (a b : Fin 11) :
    hhSignFn (embedHBase a) (embedHBase b) = hbSignFn a b := by
  revert a b; decide

/-- Each `embedRed k` is a signed embedding of `TMinus` into `HHat`. -/
theorem hhSignFn_embedRed (k : Fin 7) (a b : Fin 4) (hab : a ≠ b) :
    hhSignFn (embedRed k a) (embedRed k b) = -1 := by
  revert k a b hab; decide

/-- `embedP` is a signed embedding of `TPlusSwitched` into `HHat`. -/
theorem hhSignFn_embedP (a b : Fin 9) :
    hhSignFn (embedP a) (embedP b) = tpSwitchedSignFn a b := by
  revert a b; decide

/-- `embedQ` is a signed embedding of `TPlusSwitched` into `HHat`. -/
theorem hhSignFn_embedQ (a b : Fin 9) :
    hhSignFn (embedQ a) (embedQ b) = tpSwitchedSignFn a b := by
  revert a b; decide

/-- `embedRed k` preserves adjacency from `TMinus` to `HHat`. -/
theorem embedRed_adj (k : Fin 7) {a b : Fin 4} (h : TMinus.ground.Adj a b) :
    HHat.ground.Adj (embedRed k a) (embedRed k b) := by
  rw [HHat_adj, hhSignFn_embedRed k a b (TMinus_adj.mp h)]; decide

/-- `embedRed k` preserves edge signs from `TMinus` to `HHat`. -/
theorem embedRed_edgeSign (k : Fin 7) {a b : Fin 4} (h : TMinus.ground.Adj a b) :
    HHat.edgeSign (embedRed_adj k h) = TMinus.edgeSign h := by
  rw [HHat_edgeSign, hhSignFn_embedRed k a b (TMinus_adj.mp h), intToUnit_neg_one, TMinus_edgeSign]

/-- `embedP` preserves adjacency from `TPlusSwitched` to `HHat`. -/
theorem embedP_adj {a b : Fin 9} (h : TPlusSwitched.ground.Adj a b) :
    HHat.ground.Adj (embedP a) (embedP b) := by
  have htp : tpSignFn a b ≠ 0 := TPlus_adj.mp (TPlusSwitched_adj.mp h)
  rw [HHat_adj, hhSignFn_embedP]
  unfold tpSwitchedSignFn
  split_ifs <;> [exact neg_ne_zero.mpr htp; exact htp]

/-- `embedP` preserves edge signs from `TPlusSwitched` to `HHat`. -/
theorem embedP_edgeSign {a b : Fin 9} (h : TPlusSwitched.ground.Adj a b) :
    HHat.edgeSign (embedP_adj h) = TPlusSwitched.edgeSign h := by
  rw [HHat_edgeSign, hhSignFn_embedP, tpSwitchedSignFn_eq h]

/-- `embedQ` preserves adjacency from `TPlusSwitched` to `HHat`. -/
theorem embedQ_adj {a b : Fin 9} (h : TPlusSwitched.ground.Adj a b) :
    HHat.ground.Adj (embedQ a) (embedQ b) := by
  have htp : tpSignFn a b ≠ 0 := TPlus_adj.mp (TPlusSwitched_adj.mp h)
  rw [HHat_adj, hhSignFn_embedQ]
  unfold tpSwitchedSignFn
  split_ifs <;> [exact neg_ne_zero.mpr htp; exact htp]

/-- `embedQ` preserves edge signs from `TPlusSwitched` to `HHat`. -/
theorem embedQ_edgeSign {a b : Fin 9} (h : TPlusSwitched.ground.Adj a b) :
    HHat.edgeSign (embedQ_adj h) = TPlusSwitched.edgeSign h := by
  rw [HHat_edgeSign, hhSignFn_embedQ, tpSwitchedSignFn_eq h]

/-- $\widehat{H}$ has exactly 84 edges (`3 * 30 - 6`). -/
theorem card_edgeFinset_HHat : HHat.ground.edgeFinset.card = 84 := by
  decide

/-! ### 4. The 85-Vertex Signed Triangulation $(G, \sigma)$ (Figure 3) -/

/-- Frame vertex `u` of $(G, \sigma)$ (`Fin 85`, Figure 3). -/
abbrev gU : Fin 85 := 0
/-- Frame vertex `v` of $(G, \sigma)$ (`Fin 85`). -/
abbrev gV : Fin 85 := 1
/-- Frame vertex `x` of $(G, \sigma)$ (`Fin 85`). -/
abbrev gX : Fin 85 := 2
/-- Frame vertex `y` of $(G, \sigma)$ (`Fin 85`). -/
abbrev gY : Fin 85 := 3

/-- Boundary triple `(w1, w2, w3)` in the frame `K_4` for copy `c : Fin 3` of $\widehat{H}$:
copy 0 on `(u, v, y)`, copy 1 on `(v, x, y)`, copy 2 on `(x, u, y)`. -/
@[expose] def frameBoundary : Fin 3 → Fin 85 × Fin 85 × Fin 85
  | 0 => (gU, gV, gY)
  | 1 => (gV, gX, gY)
  | 2 => (gX, gU, gY)

/-- Embed copy `c : Fin 3` of $\widehat{H}$ (`Fin 30`) into $G_{85}$ (`Fin 85`). -/
@[expose] def embedHHat (c : Fin 3) (v : Fin 30) : Fin 85 :=
  if v.val = 0 then (frameBoundary c).1
  else if v.val = 1 then (frameBoundary c).2.1
  else if v.val = 2 then (frameBoundary c).2.2
  else ⟨4 + 27 * c.val + (v.val - 3), by omega⟩

/-- Embed the all-negative frame $K_4$ (`TMinus`) into $G_{85}$ (`Fin 85`). -/
@[expose] def embedK4 (v : Fin 4) : Fin 85 := Fin.castLE (by decide) v

/-- Map a vertex `v : Fin 85` back to its local vertex in copy `c : Fin 3` of $\widehat{H}$, if it
belongs to copy `c`. -/
@[expose] def invHHat (c : Fin 3) (v : Fin 85) : Option (Fin 30) :=
  if v = (frameBoundary c).1 then some hhW1
  else if v = (frameBoundary c).2.1 then some hhW2
  else if v = (frameBoundary c).2.2 then some hhW3
  else if h : 4 + 27 * c.val ≤ v.val ∧ v.val < 4 + 27 * (c.val + 1) then
    some ⟨v.val - (4 + 27 * c.val) + 3, by omega⟩
  else none

/-- Computable sign function of $G_{85}$ on `Fin 85`:
- Frame $K_4$ edges (both endpoints `< 4`, distinct): `-1`.
- Edges with at least one interior vertex in copy `c`: inherited from `hhSignFn`. -/
@[expose] def g85SignFn (u v : Fin 85) : ℤ :=
  if u = v then 0
  else if u.val < 4 ∧ v.val < 4 then -1
  else
    match invHHat 0 u, invHHat 0 v with
    | some a, some b => hhSignFn a b
    | _, _ =>
      match invHHat 1 u, invHHat 1 v with
      | some a, some b => hhSignFn a b
      | _, _ =>
        match invHHat 2 u, invHHat 2 v with
        | some a, some b => hhSignFn a b
        | _, _ => 0

theorem g85SignFn_diag (u : Fin 85) : g85SignFn u u = 0 := by
  unfold g85SignFn; simp

theorem g85SignFn_symm (u v : Fin 85) : g85SignFn u v = g85SignFn v u := by
  unfold g85SignFn
  by_cases huv : u = v
  · subst huv; rfl
  · have hvu : v ≠ u := Ne.symm huv
    simp only [huv, hvu, ite_false]
    by_cases h4 : u.val < 4 ∧ v.val < 4
    · simp [h4]
    · have h4' : ¬ (v.val < 4 ∧ u.val < 4) := fun h ↦ h4 ⟨h.2, h.1⟩
      simp only [h4, h4', ite_false]
      cases h0u : invHHat 0 u <;> cases h0v : invHHat 0 v
      · cases h1u : invHHat 1 u <;> cases h1v : invHHat 1 v
        · cases h2u : invHHat 2 u <;> cases h2v : invHHat 2 v <;> simp [hhSignFn_symm]
        · cases h2u : invHHat 2 u <;> cases h2v : invHHat 2 v <;> simp [hhSignFn_symm]
        · cases h2u : invHHat 2 u <;> cases h2v : invHHat 2 v <;> simp [hhSignFn_symm]
        · simp [hhSignFn_symm]
      · cases h1u : invHHat 1 u <;> cases h1v : invHHat 1 v
        · cases h2u : invHHat 2 u <;> cases h2v : invHHat 2 v <;> simp [hhSignFn_symm]
        · cases h2u : invHHat 2 u <;> cases h2v : invHHat 2 v <;> simp [hhSignFn_symm]
        · cases h2u : invHHat 2 u <;> cases h2v : invHHat 2 v <;> simp [hhSignFn_symm]
        · simp [hhSignFn_symm]
      · cases h1u : invHHat 1 u <;> cases h1v : invHHat 1 v
        · cases h2u : invHHat 2 u <;> cases h2v : invHHat 2 v <;> simp [hhSignFn_symm]
        · cases h2u : invHHat 2 u <;> cases h2v : invHHat 2 v <;> simp [hhSignFn_symm]
        · cases h2u : invHHat 2 u <;> cases h2v : invHHat 2 v <;> simp [hhSignFn_symm]
        · simp [hhSignFn_symm]
      · simp [hhSignFn_symm]

/-- The 85-vertex simple signed graph $(G, \sigma)$ of Theorem 1.1 (Figure 3). -/
def G85 : SimpleGraph.SignedGraph (Fin 85) :=
  ofSignFn g85SignFn g85SignFn_symm g85SignFn_diag

theorem G85_adj {u v : Fin 85} : G85.ground.Adj u v ↔ g85SignFn u v ≠ 0 := by rfl

theorem G85_edgeSign {u v : Fin 85} (h : G85.ground.Adj u v) :
    G85.edgeSign h = intToUnit (g85SignFn u v) := by rfl

instance instDecidableRelG85Adj : DecidableRel G85.ground.Adj :=
  fun u v ↦ decidable_of_iff (g85SignFn u v ≠ 0) G85_adj.symm

private theorem embedK4_injective : Function.Injective embedK4 := fun a b h ↦
  Fin.ext (by simpa [embedK4] using congrArg Fin.val h)

/-- `embedK4` preserves adjacency from `TMinus` to `G85`. -/
theorem embedK4_adj {a b : Fin 4} (h : TMinus.ground.Adj a b) :
    G85.ground.Adj (embedK4 a) (embedK4 b) := by
  have hne : embedK4 a ≠ embedK4 b := embedK4_injective.ne (TMinus_adj.mp h)
  have ha : (embedK4 a).val < 4 := a.isLt
  have hb : (embedK4 b).val < 4 := b.isLt
  rw [G85_adj, g85SignFn]
  simp [hne, ha, hb]

/-- `embedK4` preserves edge signs from `TMinus` to `G85`. -/
theorem embedK4_edgeSign {a b : Fin 4} (h : TMinus.ground.Adj a b) :
    G85.edgeSign (embedK4_adj h) = TMinus.edgeSign h := by
  have hne : embedK4 a ≠ embedK4 b := embedK4_injective.ne (TMinus_adj.mp h)
  have ha : (embedK4 a).val < 4 := a.isLt
  have hb : (embedK4 b).val < 4 := b.isLt
  rw [G85_edgeSign, g85SignFn, TMinus_edgeSign]
  simp [hne, ha, hb]

private theorem invHHat_embedHHat (c : Fin 3) (v : Fin 30) :
    invHHat c (embedHHat c v) = some v := by
  revert c v; decide

private theorem invHHat_embedHHat_ne (c c' : Fin 3) (hcc : c ≠ c') (v : Fin 30)
    (hv : 3 ≤ v.val) : invHHat c' (embedHHat c v) = none := by
  revert c c' hcc v hv; decide

private theorem embedHHat_injective (c : Fin 3) : Function.Injective (embedHHat c) := by
  intro a b h
  have := congrArg (invHHat c) h
  rw [invHHat_embedHHat, invHHat_embedHHat] at this
  exact Option.some.inj this

/-- Every copy `embedHHat c` preserves exact edge signs from `HHat` into `G85`. -/
theorem g85SignFn_embedHHat (c : Fin 3) (a b : Fin 30) :
    g85SignFn (embedHHat c a) (embedHHat c b) = hhSignFn a b := by
  by_cases hab : a = b
  · subst hab; rw [g85SignFn_diag, hhSignFn_diag]
  · have hne : embedHHat c a ≠ embedHHat c b := (embedHHat_injective c).ne hab
    unfold g85SignFn
    simp only [hne, ite_false]
    by_cases h4 : (embedHHat c a).val < 4 ∧ (embedHHat c b).val < 4
    · simp only [h4]
      have ha3 : a.val < 3 := by
        by_contra ha; push Not at ha
        have : (embedHHat c a).val = 4 + 27 * c.val + (a.val - 3) := by
          unfold embedHHat; simp [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega,
            show a.val ≠ 2 by omega]
        omega
      have hb3 : b.val < 3 := by
        by_contra hb; push Not at hb
        have : (embedHHat c b).val = 4 + 27 * c.val + (b.val - 3) := by
          unfold embedHHat; simp [show b.val ≠ 0 by omega, show b.val ≠ 1 by omega,
            show b.val ≠ 2 by omega]
        omega
      have houter : ∀ x y : Fin 30, x.val < 3 → y.val < 3 → x ≠ y → hhSignFn x y = -1 := by decide
      exact (houter a b ha3 hb3 hab).symm
    · simp only [h4, ite_false]
      have hge3 : 3 ≤ a.val ∨ 3 ≤ b.val := by
        by_contra hlt; push Not at hlt
        apply h4
        have hlt4 : ∀ (k : Fin 3) (x : Fin 30), x.val < 3 → (embedHHat k x).val < 4 := by decide
        exact ⟨hlt4 c a hlt.1, hlt4 c b hlt.2⟩
      have hcase : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases hcase with rfl | rfl | rfl
      · simp only [invHHat_embedHHat]
      · have h0 : invHHat 0 (embedHHat 1 a) = none ∨ invHHat 0 (embedHHat 1 b) = none :=
          hge3.imp (invHHat_embedHHat_ne 1 0 (by decide) a)
            (invHHat_embedHHat_ne 1 0 (by decide) b)
        rcases h0 with h0a | h0b
        · simp only [h0a, invHHat_embedHHat]
        · simp only [h0b, invHHat_embedHHat]
          cases invHHat 0 (embedHHat 1 a) <;> rfl
      · have h0 : invHHat 0 (embedHHat 2 a) = none ∨ invHHat 0 (embedHHat 2 b) = none :=
          hge3.imp (invHHat_embedHHat_ne 2 0 (by decide) a)
            (invHHat_embedHHat_ne 2 0 (by decide) b)
        have h1 : invHHat 1 (embedHHat 2 a) = none ∨ invHHat 1 (embedHHat 2 b) = none :=
          hge3.imp (invHHat_embedHHat_ne 2 1 (by decide) a)
            (invHHat_embedHHat_ne 2 1 (by decide) b)
        rcases h0 with h0a | h0b <;> rcases h1 with h1a | h1b
        · simp only [h0a, h1a, invHHat_embedHHat]
        · simp only [h0a, h1b, invHHat_embedHHat]; cases invHHat 1 (embedHHat 2 a) <;> rfl
        · simp only [h0b, h1a, invHHat_embedHHat]; cases invHHat 0 (embedHHat 2 a) <;> rfl
        · simp only [h0b, h1b, invHHat_embedHHat]
          cases invHHat 0 (embedHHat 2 a) <;> cases invHHat 1 (embedHHat 2 a) <;> rfl

/-- `embedHHat c` preserves adjacency from `HHat` to `G85`. -/
theorem embedHHat_adj (c : Fin 3) {a b : Fin 30} (h : HHat.ground.Adj a b) :
    G85.ground.Adj (embedHHat c a) (embedHHat c b) := by
  rw [G85_adj, g85SignFn_embedHHat]; exact HHat_adj.mp h

/-- `embedHHat c` preserves edge signs from `HHat` to `G85`. -/
theorem embedHHat_edgeSign (c : Fin 3) {a b : Fin 30} (h : HHat.ground.Adj a b) :
    G85.edgeSign (embedHHat_adj c h) = HHat.edgeSign h := by
  rw [G85_edgeSign, g85SignFn_embedHHat, HHat_edgeSign]

/-- Characterization of edges of `G85`: either a frame $K_4$ edge, or an edge with at least one
interior vertex inside one of the three copies of $\widehat{H}$. -/
theorem G85_adj_iff_cases {u v : Fin 85} :
    G85.ground.Adj u v ↔
      (u ≠ v ∧ u.val < 4 ∧ v.val < 4) ∨
      ∃ (c : Fin 3) (a b : Fin 30),
        (3 ≤ a.val ∨ 3 ≤ b.val) ∧ HHat.ground.Adj a b ∧
        u = embedHHat c a ∧ v = embedHHat c b := by
  constructor
  · intro h
    rw [G85_adj] at h
    unfold g85SignFn at h
    by_cases huv : u = v
    · simp [huv] at h
    · simp only [huv, ite_false] at h
      by_cases h4 : u.val < 4 ∧ v.val < 4
      · exact Or.inl ⟨huv, h4.1, h4.2⟩
      · simp only [h4, ite_false] at h
        have extract : ∀ c : Fin 3, ∀ a b : Fin 30,
            invHHat c u = some a → invHHat c v = some b → hhSignFn a b ≠ 0 →
            ∃ (c' : Fin 3) (a' b' : Fin 30), (3 ≤ a'.val ∨ 3 ≤ b'.val) ∧
              HHat.ground.Adj a' b' ∧ u = embedHHat c' a' ∧ v = embedHHat c' b' := by
          intro c a b ha hb hne
          have hinv : ∀ (k : Fin 3) (w : Fin 85) (x : Fin 30),
              invHHat k w = some x → w = embedHHat k x := by
            intro k w x hx
            unfold invHHat at hx
            split_ifs at hx with h1 h2 h3 h4'
            · simp only [Option.some.injEq] at hx; subst hx; subst h1
              unfold embedHHat; rfl
            · simp only [Option.some.injEq] at hx; subst hx; subst h2
              unfold embedHHat; rfl
            · simp only [Option.some.injEq] at hx; subst hx; subst h3
              unfold embedHHat; rfl
            · simp only [Option.some.injEq] at hx; subst hx
              unfold embedHHat
              have hx0 : (w.val - (4 + 27 * k.val) + 3) ≠ 0 := by omega
              have hx1 : (w.val - (4 + 27 * k.val) + 3) ≠ 1 := by omega
              have hx2 : (w.val - (4 + 27 * k.val) + 3) ≠ 2 := by omega
              simp only [hx0, hx1, hx2, ite_false]
              ext; dsimp; omega
          have hu := hinv c u a ha
          have hv := hinv c v b hb
          have hge3 : 3 ≤ a.val ∨ 3 ≤ b.val := by
            by_contra hlt; push Not at hlt
            apply h4
            have hlt4 : ∀ (k : Fin 3) (x : Fin 30), x.val < 3 → (embedHHat k x).val < 4 := by decide
            rw [hu, hv]; exact ⟨hlt4 c a hlt.1, hlt4 c b hlt.2⟩
          exact ⟨c, a, b, hge3, HHat_adj.mpr hne, hu, hv⟩
        cases h0u : invHHat 0 u <;> cases h0v : invHHat 0 v
        all_goals rw [h0u, h0v] at h
        case some.some a b => exact Or.inr (extract 0 a b h0u h0v h)
        all_goals
          cases h1u : invHHat 1 u <;> cases h1v : invHHat 1 v
          all_goals rw [h1u, h1v] at h
          case some.some a b => exact Or.inr (extract 1 a b h1u h1v h)
          all_goals
            cases h2u : invHHat 2 u <;> cases h2v : invHHat 2 v
            all_goals rw [h2u, h2v] at h
            case some.some a b => exact Or.inr (extract 2 a b h2u h2v h)
            all_goals exact absurd rfl h
  · rintro (⟨hne, hu, hv⟩ | ⟨c, a, b, _, hadj, rfl, rfl⟩)
    · rw [G85_adj, g85SignFn]; simp [hne, hu, hv]
    · exact embedHHat_adj c hadj

/-- The 85-vertex graph $G_{85}$ has exactly $249 = 3 \cdot 85 - 6$ edges. -/
theorem card_edgeFinset_G85 : G85.ground.edgeFinset.card = 249 := by
  let frameE : Finset (Sym2 (Fin 85)) :=
    TMinus.ground.edgeFinset.map ⟨Sym2.map embedK4, Sym2.map.injective embedK4_injective⟩
  let hhIntE : Finset (Sym2 (Fin 30)) :=
    HHat.ground.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun a b : Fin 30 ↦ decide (3 ≤ a.val ∨ 3 ≤ b.val),
        fun _ _ ↦ by simp [or_comm]⟩ e = true
  let copyE (c : Fin 3) : Finset (Sym2 (Fin 85)) :=
    hhIntE.map ⟨Sym2.map (embedHHat c), Sym2.map.injective (embedHHat_injective c)⟩
  have hframe_card : frameE.card = 6 := by
    rw [Finset.card_map]; decide
  have hhhInt_card : hhIntE.card = 81 := by
    decide
  have hcopy_card : ∀ c : Fin 3, (copyE c).card = 81 := fun c ↦ by
    rw [Finset.card_map, hhhInt_card]
  have hmem_frame : ∀ e, e ∈ frameE ↔
      ∃ a b : Fin 4, a ≠ b ∧ e = s(embedK4 a, embedK4 b) := by
    intro e
    simp only [frameE, Finset.mem_map, SimpleGraph.mem_edgeFinset, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e', he', rfl⟩
      rcases e' with ⟨a, b⟩
      exact ⟨a, b, TMinus_adj.mp he', rfl⟩
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨s(a, b), TMinus_adj.mpr hab, rfl⟩
  have hmem_copy : ∀ c e, e ∈ copyE c ↔
      ∃ a b : Fin 30, (3 ≤ a.val ∨ 3 ≤ b.val) ∧ HHat.ground.Adj a b ∧
        e = s(embedHHat c a, embedHHat c b) := by
    intro c e
    simp only [copyE, hhIntE, Finset.mem_map, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨e', ⟨he', hint⟩, rfl⟩
      rcases e' with ⟨a, b⟩
      exact ⟨a, b, of_decide_eq_true hint, he', rfl⟩
    · rintro ⟨a, b, hint, hadj, rfl⟩
      exact ⟨s(a, b), ⟨hadj, decide_eq_true hint⟩, rfl⟩
  have hunion : G85.ground.edgeFinset = frameE ∪ copyE 0 ∪ copyE 1 ∪ copyE 2 := by
    ext e
    rcases e with ⟨u, v⟩
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
      hmem_frame, hmem_copy, G85_adj_iff_cases]
    constructor
    · rintro (⟨hne, hu, hv⟩ | ⟨c, a, b, hint, hadj, rfl, rfl⟩)
      · left; left; left
        exact ⟨⟨u.val, hu⟩, ⟨v.val, hv⟩, fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)),
          rfl⟩
      · have hcase : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        rcases hcase with rfl | rfl | rfl
        · left; left; right; exact ⟨a, b, hint, hadj, rfl⟩
        · left; right; exact ⟨a, b, hint, hadj, rfl⟩
        · right; exact ⟨a, b, hint, hadj, rfl⟩
    · rintro (((⟨a, b, hab, heq⟩ | ⟨a, b, hint, hadj, heq⟩) | ⟨a, b, hint, hadj, heq⟩) |
          ⟨a, b, hint, hadj, heq⟩)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨embedK4_injective.ne hab, a.isLt, b.isLt⟩
        · exact Or.inl ⟨embedK4_injective.ne hab.symm, b.isLt, a.isLt⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨0, a, b, hint, hadj, rfl, rfl⟩
        · exact Or.inr ⟨0, b, a, hint.symm, hadj.symm, rfl, rfl⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨1, a, b, hint, hadj, rfl, rfl⟩
        · exact Or.inr ⟨1, b, a, hint.symm, hadj.symm, rfl, rfl⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨2, a, b, hint, hadj, rfl, rfl⟩
        · exact Or.inr ⟨2, b, a, hint.symm, hadj.symm, rfl, rfl⟩
  have hcopy_ge4 : ∀ (c : Fin 3) (x : Fin 30), 3 ≤ x.val →
      4 + 27 * c.val ≤ (embedHHat c x).val ∧ (embedHHat c x).val < 4 + 27 * (c.val + 1) := by
    intro c x hx
    unfold embedHHat
    simp only [show x.val ≠ 0 by omega, show x.val ≠ 1 by omega, show x.val ≠ 2 by omega,
      ite_false]
    omega
  have hdisj_fc : ∀ c : Fin 3, Disjoint frameE (copyE c) := by
    intro c
    rw [Finset.disjoint_left]
    intro e hf hc
    obtain ⟨u, v, _, rfl⟩ := (hmem_frame e).mp hf
    obtain ⟨a, b, hint, _, heq⟩ := (hmem_copy c _).mp hc
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hint with ha | hb
      · have := (hcopy_ge4 c a ha).1; have : (embedK4 u).val < 4 := u.isLt
        rw [h1] at this; omega
      · have := (hcopy_ge4 c b hb).1; have : (embedK4 v).val < 4 := v.isLt
        rw [h2] at this; omega
    · rcases hint with ha | hb
      · have := (hcopy_ge4 c a ha).1; have : (embedK4 v).val < 4 := v.isLt
        rw [h2] at this; omega
      · have := (hcopy_ge4 c b hb).1; have : (embedK4 u).val < 4 := u.isLt
        rw [h1] at this; omega
  have hdisj_cc : ∀ {c₁ c₂ : Fin 3}, c₁ ≠ c₂ → Disjoint (copyE c₁) (copyE c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨a₁, b₁, hint₁, _, rfl⟩ := (hmem_copy c₁ e).mp h1
    obtain ⟨a₂, b₂, _, _, heq⟩ := (hmem_copy c₂ _).mp h2
    have hlt4 : ∀ (k : Fin 3) (x : Fin 30), x.val < 3 → (embedHHat k x).val < 4 := by decide
    have hbot : ∀ (k : Fin 3) (x : Fin 30) (y : Fin 30), 3 ≤ x.val →
        embedHHat c₁ x = embedHHat k y → k = c₁ := by
      intro k x y hx hxy
      have h1' := hcopy_ge4 c₁ x hx
      by_cases hy : 3 ≤ y.val
      · have h2' := hcopy_ge4 k y hy
        rw [hxy] at h1'; ext; omega
      · have := hlt4 k y (by omega); rw [← hxy] at this; omega
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases hint₁ with h | h
      · exact hne (hbot c₂ a₁ a₂ h ha).symm
      · exact hne (hbot c₂ b₁ b₂ h hb).symm
    · rcases hint₁ with h | h
      · exact hne (hbot c₂ a₁ b₂ h ha).symm
      · exact hne (hbot c₂ b₁ a₂ h hb).symm
  rw [hunion,
    Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hdisj_fc 2, hdisj_cc (by decide)⟩, hdisj_cc (by decide)⟩),
    Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨hdisj_fc 1, hdisj_cc (by decide)⟩),
    Finset.card_union_of_disjoint (hdisj_fc 0),
    hframe_card, hcopy_card 0, hcopy_card 1, hcopy_card 2]

/-- In `Set.ncard` form: `G85.ground.edgeSet.ncard = 249 = 3 * 85 - 6`. -/
theorem ncard_edgeSet_G85 : G85.ground.edgeSet.ncard = 249 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_G85]

end Papers.arxiv_2610_34118
