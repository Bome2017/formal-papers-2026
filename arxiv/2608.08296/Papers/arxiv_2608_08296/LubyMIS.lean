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
public import Papers.arxiv_2608_08296.LubyMISAct
public import Papers.arxiv_2608_08296.LubyMISSub
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Deterministic Linear-Work Maximal Independent Set

This module packages Maximal Independent Set as an `ExtendableGraphProblem .crew` (`misProblem`)
and applies `extendable_linear` (**Theorem~\ref{thm:extendable-linear}**) to prove
**Corollary~\ref{cor:mis-linear}** (`mis_linear`, `main.tex` L472–477) and
**Theorem~\ref{thm:intro-mis}** (`intro_mis`, `main.tex` L156–159): a deterministic Maximal
Independent Set of any graph can be computed in `O(n + m + 1)` work and
`O((log (n + 2)) ^ 29)` depth on a strict CREW PRAM under standard Lean axioms.

## Main definitions

- `misProblem`: Maximal Independent Set as an `ExtendableGraphProblem .crew`.
- `misLinearProg`: the full deterministic linear-work strict-CREW PRAM MIS program.

## Main results

- `mis_linear`: **Corollary~\ref{cor:mis-linear}** (`main.tex` L472–477).
- `intro_mis`: **Theorem~\ref{thm:intro-mis}** (`main.tex` L156–159), also exhibiting a Mathlib
  `Maximal G.IsIndepSet I`.
-/

public section

namespace Papers.arxiv_2608_08296

/-- Maximal Independent Set packaged as an `ExtendableGraphProblem .crew` with strict-CREW
Property (A) parameters `cA = 2500, dA = 1` and strict-CREW Luby-derandomized Property (B)
subroutine parameters `a = 5, cB = 2000000000, dB = 6`, `wordScale = 16000000, wordExp = 14`. -/
def misProblem : ExtendableGraphProblem .crew where
  a := 5
  cA := 2500
  dA := 1
  cB := 2000000000
  dB := 6
  wordScale := 16000000
  wordScale_ge := by omega
  wordExp := 14
  wordExp_pos := by omega
  SolValid := fun G _ ↦ MISSolValid G
  IsInstance := MISIsInstance
  InstSolValid := fun w H _ ↦ MISInstSolValid w H
  initSolProg := misInitSolProg
  resolveIsoProg := misResolveIsoProg
  extendActProg := misExtendActProg
  subroutineProg := lubyMISSubProg
  initSol_spec := fun G _ s hw hBnd he0 ↦ by
    rcases eval_misInitSolProg G hw (by omega) he0 with
      ⟨s', W, D, R, T, hE, hSc, hNx, hA0, hPres, hSol, hFit, hW, hD⟩
    exact ⟨s', W, D, R, T, hE, hSc, hNx, hA0, hPres, hSol, hFit, by omega, by omega⟩
  resolveIso_spec := fun G _ U W_iso _ s hw hBnd he0 he1 he2 hFresh hNe4 hCut hIso hSolU hFit ↦ by
    rcases eval_misResolveIsoProg G U W_iso hw (by omega) he0 he1 he2 hFresh hNe4 hCut hIso
        hSolU hFit with
      ⟨s', W, D, R, T, hE, hSc, hNx, hPres, hSol, hFit', hW, hD⟩
    refine ⟨s', W, D, R, T, hE, hSc, hNx, hPres, hSol, hFit', by omega, ?_⟩
    rw [pow_one]; omega
  extendAct_spec := fun G _ U W_act s hw hBnd he0 he1 he2 hFresh hCut hSolU hFit ↦ by
    rcases eval_misExtendActProg G U W_act hw (by omega) he0 he1 he2 hFresh hCut hSolU hFit with
      ⟨s', W, D, R, T, n', H, hDec, hE, hSc, hNx, hE0, hE1, hCard, hEdge, hAlloc, hPres,
        hInst, hLt, hNodup, hComb, hW, hD⟩
    refine ⟨s', W, D, R, T, n', H, hDec, hE, hSc, hNx, hE0, hE1, hCard, hEdge, hAlloc, hPres,
      hInst, hLt, hNodup, hComb, by omega, ?_⟩
    rw [pow_one]; omega
  subroutine_spec := fun H _ s hw hn'n hBnd he0 he1 he2 hFresh hInst ↦
    eval_lubyMISSubProg H hw hn'n hBnd he0 he1 he2 hFresh hInst

/-- Full deterministic linear-work strict-CREW PRAM Maximal Independent Set algorithm
(`Corollary~\ref{cor:mis-linear}`, `Theorem~\ref{thm:intro-mis}`). -/
def misLinearProg : PRAMProg :=
  extendableLinearProg misProblem

/-- Explicit universal work constant for `misLinearProg`. -/
def misWorkConst : ℕ :=
  let K := 4 * (5 * misProblem.a + 1) ^ (5 * misProblem.a)
  26000000 * (K + 1) + (20 * misProblem.cA + 4 * misProblem.cB + 100) * (16 * K + 4) +
  20 * misProblem.a + 200

/-- Explicit universal depth constant for `misLinearProg`. -/
def misDepthConst : ℕ :=
  16 * (4 * misProblem.cA + 2 * misProblem.cB + 30) +
  70010 * (5 * misProblem.a + 2) * (5 * misProblem.a + 7) +
  20 * misProblem.a + misProblem.cA + 200

/-- **Corollary~\ref{cor:mis-linear}** (`main.tex` L472–477):
A maximal independent set of any finite graph `G` on `n` vertices and `m` edges can be computed
deterministically on a strict CREW PRAM by `misLinearProg` in `O(n + m + 1)` work and
`O((log (n + 2)) ^ 29)` depth. -/
theorem mis_linear {w n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16000000 *
      ((n + 2) ^ 14 + 2 * G.edgeFinset.card + 80 * (Nat.clog 2 (n + 2)) ^ 25 + 2) < 2 ^ w)
    (he0 : s.env 0 = n)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hCSR : CSRGraph G w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    ∃ s' W D R T,
      Eval .crew w misLinearProg s s' W D R T ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n, s'.mem (s'.arrEnv 0) v.1 ≤ 1) ∧
      (∀ u v : Fin n, G.Adj u v → s'.mem (s'.arrEnv 0) u.1 = 1 → s'.mem (s'.arrEnv 0) v.1 = 0) ∧
      (∀ v : Fin n, s'.mem (s'.arrEnv 0) v.1 = 0 →
        ∃ u : Fin n, G.Adj v u ∧ s'.mem (s'.arrEnv 0) u.1 = 1) ∧
      W ≤ misWorkConst * (n + G.edgeFinset.card + 1) ∧
      D ≤ misDepthConst * (Nat.clog 2 (n + 2)) ^ 29 := by
  have haLt : misProblem.a < 2 ^ w := by
    have h4 : 16 ≤ 2 ^ w := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    change 5 < 2 ^ w; omega
  rcases extendable_linear misProblem (G := G) (s := s) hw hBound haLt he0 hFresh0 hCSR with
    ⟨s', W, D, R, T, hE, hSc, hNx, hA0, hPres, hSol, _, hW, hD⟩
  have h01 : ∀ v : Fin n, s'.mem (s'.arrEnv 0) v.1 ≤ 1 := hSol.1
  have hInd : ∀ u v : Fin n, G.Adj u v →
      s'.mem (s'.arrEnv 0) u.1 = 1 → s'.mem (s'.arrEnv 0) v.1 = 0 :=
    fun u v hadj hu ↦ hSol.2.2.1 u (Finset.mem_univ u) v (Finset.mem_univ v) hadj hu
  have hDom : ∀ v : Fin n, s'.mem (s'.arrEnv 0) v.1 = 0 →
      ∃ u : Fin n, G.Adj v u ∧ s'.mem (s'.arrEnv 0) u.1 = 1 := fun v hv0 ↦ by
    rcases hSol.2.2.2 v (Finset.mem_univ v) hv0 with ⟨u, _, hadj, hu1⟩
    exact ⟨u, hadj, hu1⟩
  exact ⟨s', W, D, R, T, hE, hSc, hNx, hA0, hPres, h01, hInd, hDom, hW, hD⟩

/-- **Theorem~\ref{thm:intro-mis}** (`main.tex` L156–159):
A maximal independent set `I` (`Maximal G.IsIndepSet I`) of any finite graph `G` can be computed
deterministically on a strict CREW PRAM in `O(n + m + 1)` work and `O(polylog n)` depth. -/
theorem intro_mis :
    ∃ (C_W C_D E : ℕ) (prog : PRAMProg),
      ∀ {w n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {s : PRAMState},
        4 ≤ w →
        16000000 *
          ((n + 2) ^ 14 + 2 * G.edgeFinset.card + 80 * (Nat.clog 2 (n + 2)) ^ 25 + 2) < 2 ^ w →
        s.env 0 = n →
        ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0) →
        CSRGraph G w s.mem (s.arrEnv 0) (s.arrEnv 1) →
        ∃ (s' : PRAMState) (W D : ℕ) (R T : ArrId × ℕ → Prop) (I : Set (Fin n)),
          Eval .crew w prog s s' W D R T ∧
          (∀ v : Fin n, v ∈ I ↔ s'.mem (s'.arrEnv 0) v.1 = 1) ∧
          Maximal G.IsIndepSet I ∧
          W ≤ C_W * (n + G.edgeFinset.card + 1) ∧
          D ≤ C_D * (Nat.clog 2 (n + 2)) ^ E := by
  refine ⟨misWorkConst, misDepthConst, 29, misLinearProg, ?_⟩
  intro w n G _ s hw hBnd he0 hFresh0 hCSR
  rcases mis_linear (G := G) (s := s) hw hBnd he0 hFresh0 hCSR with
    ⟨s', W, D, R, T, hE, _, _, _, _, h01, hInd, hDom, hW, hD⟩
  let I : Set (Fin n) := {v | s'.mem (s'.arrEnv 0) v.1 = 1}
  have hIsInd : G.IsIndepSet I := fun u hu v hv _ hadj ↦ by
    have := hInd u v hadj hu
    have hv1 : s'.mem (s'.arrEnv 0) v.1 = 1 := hv
    omega
  have hMax : Maximal G.IsIndepSet I := by
    refine ⟨hIsInd, fun J hJ hIJ v hvJ ↦ ?_⟩
    by_contra hvNot
    have hv0 : s'.mem (s'.arrEnv 0) v.1 = 0 := by
      have h1 := h01 v
      have hne : s'.mem (s'.arrEnv 0) v.1 ≠ 1 := hvNot
      omega
    rcases hDom v hv0 with ⟨u, hadj, hu1⟩
    have huJ : u ∈ J := hIJ hu1
    exact hJ hvJ huJ (G.ne_of_adj hadj) hadj
  exact ⟨s', W, D, R, T, I, hE, fun _ ↦ Iff.rfl, hMax, hW, hD⟩

end Papers.arxiv_2608_08296
