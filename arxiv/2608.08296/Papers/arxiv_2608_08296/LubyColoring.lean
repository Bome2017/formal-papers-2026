module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.Bootstrapping
public import Papers.arxiv_2608_08296.LubyColoringAct
public import Papers.arxiv_2608_08296.LubyColoringSub
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Deterministic Linear-Work `(deg + 1)`-Coloring and `(Δ + 1)`-Coloring

This module packages `(deg + 1)`-coloring as an `ExtendableGraphProblem .commonCRCW`
(`coloringProblem`) and applies `extendable_linear` (**Theorem~\ref{thm:extendable-linear}**) to
prove **Corollary~\ref{cor:coloring-linear}** (`coloring_linear`, `main.tex` L479–488) and
**Theorem~\ref{thm:intro-coloring}** (`intro_coloring`, `main.tex` L161–165): deterministic
`(deg + 1)`-coloring and `(Δ + 1)`-coloring of any graph in `O(n + m + 1)` work and
`O((log (n + 2)) ^ 20)` depth on a COMMON CRCW PRAM under standard Lean axioms.

## Main definitions

- `coloringProblem`: `(deg + 1)`-coloring as an `ExtendableGraphProblem .commonCRCW`.
- `coloringLinearProg`: the full deterministic linear-work COMMON CRCW PRAM coloring program.

## Main results

- `coloring_linear`: **Corollary~\ref{cor:coloring-linear}** (`main.tex` L479–488).
- `intro_coloring`: **Theorem~\ref{thm:intro-coloring}** (`main.tex` L161–165), also exhibiting
  a Mathlib `SimpleGraph.Coloring (Fin (G.maxDegree + 1))`.
-/

public section

namespace Papers.arxiv_2608_08296

/-- `(deg + 1)`-coloring packaged as an `ExtendableGraphProblem .commonCRCW` with Property (A)
parameters `cA = 1600, dA = 1` and Luby's strict-CREW sorted-list-coloring Property (B) subroutine
with `a = 3, cB = 15000000, dB = 5`, `wordScale = 16000000, wordExp = 14`. -/
def coloringProblem : ExtendableGraphProblem .commonCRCW where
  a := 3
  cA := 1600
  dA := 1
  cB := 15000000
  dB := 5
  wordScale := 16000000
  wordScale_ge := by omega
  wordExp := 14
  wordExp_pos := by omega
  SolValid := ColoringSolValid
  IsInstance := ColoringIsInstance
  InstSolValid := fun w H _ ↦ ColoringInstSolValid w H
  initSolProg := coloringInitSolProg
  resolveIsoProg := coloringResolveIsoProg
  extendActProg := coloringExtendActProg
  subroutineProg := lubyColoringSubProg
  initSol_spec := fun G _ s hw hBnd he0 ↦ by
    rcases eval_coloringInitSolProg G hw (by omega) he0 with
      ⟨s', W, D, R, T, hE, hSc, hNx, hA0, hPres, hSol, hFit, hW, hD⟩
    exact ⟨s', W, D, R, T, hE, hSc, hNx, hA0, hPres, hSol, hFit, by omega, by omega⟩
  resolveIso_spec := fun G _ U W_iso _ s hw hBnd he0 he1 he2 hFresh hNe4 hCut hIso hSolU hFit ↦ by
    rcases eval_coloringResolveIsoProg G U W_iso hw (by omega) he0 he1 he2 hFresh hNe4 hCut hIso
        hSolU hFit with
      ⟨s', W, D, R, T, hE, hSc, hNx, hPres, hSol, hFit', hW, hD⟩
    refine ⟨s', W, D, R, T, hE, hSc, hNx, hPres, hSol, hFit', by omega, ?_⟩
    rw [pow_one]; omega
  extendAct_spec := fun G _ U W_act s hw hBnd he0 he1 he2 hFresh hCut hSolU hFit ↦ by
    rcases eval_coloringExtendActProg G U W_act hw (by omega) he0 he1 he2 hFresh hCut hSolU hFit
      with ⟨s', W, D, R, T, n', H, hDec, hE, hSc, hNx, hE0, hE1, hCard, hEdge, hAlloc, hPres,
        hInst, hLt, hNodup, hComb, hW, hD⟩
    refine ⟨s', W, D, R, T, n', H, hDec, hE, hSc, hNx, hE0, hE1, hCard, hEdge, hAlloc, hPres,
      hInst, hLt, hNodup, hComb, by omega, ?_⟩
    rw [pow_one]; omega
  subroutine_spec := fun H _ s hw hn'n hBnd he0 _ _ hFresh hInst ↦ by
    rcases eval_lubyColoringSubProg H hw hn'n hBnd he0 hFresh hInst.1 hInst.2 with
      ⟨s', W, D, R, T, hE, hSc, hNx, hA0, hPres, hPal, hAdj, hFit, hW, hD⟩
    exact ⟨s', W, D, R, T, hE.toCommonCRCW, hSc, hNx, hA0, hPres, ⟨hPal, hAdj⟩, hFit, hW, hD⟩

/-- Full deterministic linear-work COMMON CRCW PRAM `(deg + 1)`-coloring algorithm
(`Corollary~\ref{cor:coloring-linear}`, `Theorem~\ref{thm:intro-coloring}`). -/
def coloringLinearProg : PRAMProg :=
  extendableLinearProg coloringProblem

/-- Explicit universal work constant for `coloringLinearProg`. -/
def coloringWorkConst : ℕ :=
  let K := 4 * (5 * coloringProblem.a + 1) ^ (5 * coloringProblem.a)
  26000000 * (K + 1) + (20 * coloringProblem.cA + 4 * coloringProblem.cB + 100) * (16 * K + 4) +
  20 * coloringProblem.a + 200

/-- Explicit universal depth constant for `coloringLinearProg`. -/
def coloringDepthConst : ℕ :=
  16 * (4 * coloringProblem.cA + 2 * coloringProblem.cB + 30) +
  70010 * (5 * coloringProblem.a + 2) * (5 * coloringProblem.a + 7) +
  20 * coloringProblem.a + coloringProblem.cA + 200

/-- **Corollary~\ref{cor:coloring-linear}** (`main.tex` L479–488):
A `(deg + 1)`-coloring (and in particular a `(Δ + 1)`-coloring) of any finite graph `G` on `n`
vertices and `m` edges can be computed deterministically on a COMMON CRCW PRAM by
`coloringLinearProg` in `O(n + m + 1)` work and `O((log (n + 2)) ^ 20)` depth. -/
theorem coloring_linear {w n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16000000 *
      ((n + 2) ^ 14 + 2 * G.edgeFinset.card + 80 * (Nat.clog 2 (n + 2)) ^ 15 + 2) < 2 ^ w)
    (he0 : s.env 0 = n)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hCSR : CSRGraph G w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    ∃ s' W D R T,
      Eval .commonCRCW w coloringLinearProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n, s'.mem (s'.arrEnv 0) v.1 < G.degree v + 1) ∧
      (∀ u v : Fin n, G.Adj u v → s'.mem (s'.arrEnv 0) u.1 ≠ s'.mem (s'.arrEnv 0) v.1) ∧
      (∀ v : Fin n, s'.mem (s'.arrEnv 0) v.1 < G.maxDegree + 1) ∧
      W ≤ coloringWorkConst * (n + G.edgeFinset.card + 1) ∧
      D ≤ coloringDepthConst * (Nat.clog 2 (n + 2)) ^ 20 := by
  have haLt : coloringProblem.a < 2 ^ w := by
    have h4 : 16 ≤ 2 ^ w := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    change 3 < 2 ^ w; omega
  rcases extendable_linear coloringProblem (G := G) (s := s) hw hBound haLt he0 hFresh0 hCSR with
    ⟨s', W, D, R, T, hE, hSc, hNx, hA0, hPres, hSol, _, hW, hD⟩
  have hDegCol : ∀ v : Fin n, s'.mem (s'.arrEnv 0) v.1 < G.degree v + 1 :=
    fun v ↦ hSol.1 v (Finset.mem_univ v)
  have hAdjCol : ∀ u v : Fin n, G.Adj u v →
      s'.mem (s'.arrEnv 0) u.1 ≠ s'.mem (s'.arrEnv 0) v.1 :=
    fun u v hadj ↦ hSol.2 u (Finset.mem_univ u) v (Finset.mem_univ v) hadj
  have hMaxCol : ∀ v : Fin n, s'.mem (s'.arrEnv 0) v.1 < G.maxDegree + 1 := fun v ↦
    lt_of_lt_of_le (hDegCol v) (Nat.succ_le_succ (G.degree_le_maxDegree v))
  exact ⟨s', W, D, R, T, hE, hSc, hNx, hA0, hPres, hDegCol, hAdjCol, hMaxCol, hW, hD⟩

/-- **Theorem~\ref{thm:intro-coloring}** (`main.tex` L161–165):
A `(deg + 1)`-coloring—and in particular a Mathlib `G.Coloring (Fin (G.maxDegree + 1))`—of any
graph `G` can be computed deterministically in `O(n + m + 1)` work and `O(polylog n)` depth. -/
theorem intro_coloring :
    ∃ (C_W C_D E : ℕ) (prog : PRAMProg),
      ∀ {w n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {s : PRAMState},
        4 ≤ w →
        16000000 *
          ((n + 2) ^ 14 + 2 * G.edgeFinset.card + 80 * (Nat.clog 2 (n + 2)) ^ 15 + 2) < 2 ^ w →
        s.env 0 = n →
        ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0) →
        CSRGraph G w s.mem (s.arrEnv 0) (s.arrEnv 1) →
        ∃ (s' : PRAMState) (W D : ℕ) (R T : ArrId × ℕ → Prop)
          (col : G.Coloring (Fin (G.maxDegree + 1))),
          Eval .commonCRCW w prog s s' W D R T ∧
          (∀ v : Fin n, (col v).1 = s'.mem (s'.arrEnv 0) v.1) ∧
          (∀ v : Fin n, (col v).1 < G.degree v + 1) ∧
          W ≤ C_W * (n + G.edgeFinset.card + 1) ∧
          D ≤ C_D * (Nat.clog 2 (n + 2)) ^ E := by
  refine ⟨coloringWorkConst, coloringDepthConst, 20, coloringLinearProg, ?_⟩
  intro w n G _ s hw hBnd he0 hFresh0 hCSR
  rcases coloring_linear (G := G) (s := s) hw hBnd he0 hFresh0 hCSR with
    ⟨s', W, D, R, T, hE, _, _, _, _, hDeg, hAdj, hMax, hW, hD⟩
  let col : G.Coloring (Fin (G.maxDegree + 1)) :=
    SimpleGraph.Coloring.mk
      (fun v ↦ ⟨s'.mem (s'.arrEnv 0) v.1, hMax v⟩)
      (fun hadj hEq ↦ hAdj _ _ hadj (congrArg Fin.val hEq))
  exact ⟨s', W, D, R, T, col, hE, fun _ ↦ rfl, hDeg, hW, hD⟩

end Papers.arxiv_2608_08296
