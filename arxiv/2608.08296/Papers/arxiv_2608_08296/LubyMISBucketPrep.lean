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

public import Papers.arxiv_2608_08296.LubyMISMath
public import Papers.arxiv_2608_08296.LubyColoringExtract
import Papers.arxiv_2608_08296.LubyColoringStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict-CREW 2D Degree Bucketing (Stages 1–2) for Deterministic MIS

This module implements Stages 1–2 of the strict-CREW 2D degree/in-degree bucketing stage of our
deterministic MIS subroutine (used for Property (B) in **Corollary~\ref{cor:mis-linear}**,
`main.tex` L472–477). Given a CSR graph `H` on `n_r ≥ 1` vertices with `m_r ≥ 1` edges:

1. `lubyMISBucketPrepProg`: extracts CSR owners `own[0..2*m_r)` via `lubyExtractEdgesProg`,
   computes `deg[v] = H.degree v`, computes forward/reverse orientation flags `isOri[j]` and
   `isRevOri[j]` for `misEdgeLt H`, and computes `K = Nat.clog 2 (n_r + 2)`.
2. `lubyMISFindKProg`: finds `kStar < K` maximizing `misBucketSEdges H k` and builds `inS`.
3. `lubyMISFindRProg`: computes `inDegS[w] = misInDeg H S w`, finds `rStar < K` maximizing
   `misBucketTEdges H kStar r`, builds `inT`, and computes `M = max (2^kStar) (2^rStar)`.

## Main definitions

- `lubyMISBucketSelectProg`: strict-CREW 2D degree/in-degree bucket selector.

## Main results

- `CSRGraph.sum_slice_eq_neighborFinset`, `CSRGraph.sum_all_slots_eq`: general CSR summation
  identities reused across the MIS subroutine.
- `eval_lubyMISBucketSelectProg`: exact strict-CREW specification producing `(kStar, rStar, D, R,
  M, K)` and indicator arrays `(own, deg, isOri, isRevOri, inS, inT)` satisfying `mis_bucket_good`.
-/

public section

namespace Papers.arxiv_2608_08296

/-! ### General CSR Summation Identities -/

/-- Summing a function over the CSR adjacency slice `[adjOff[v], adjOff[v+1])` equals summing
over `H.neighborFinset v`. -/
theorem CSRGraph.sum_slice_eq_neighborFinset {n w : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] {mem : Mem} {adjOff adjData : ArrId}
    (hCSR : CSRGraph H w mem adjOff adjData) (v : Fin n) (g : Fin n → ℕ) :
    ∑ j ∈ Finset.Ico (mem adjOff v.1) (mem adjOff (v.1 + 1)),
      (if h : mem adjData j < n then g ⟨mem adjData j, h⟩ else 0) =
      ∑ u ∈ H.neighborFinset v, g u := by
  refine Finset.sum_bij
    (fun j hj ↦ ⟨mem adjData j,
      (hCSR.adj_mem v j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2).1⟩)
    ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
    exact (SimpleGraph.mem_neighborFinset H v _).mpr (hCSR.adj_mem v j h1 h2).2
  · intro j₁ h1 j₂ h2 hEq
    rcases Finset.mem_Ico.mp h1 with ⟨a1, b1⟩
    rcases Finset.mem_Ico.mp h2 with ⟨a2, b2⟩
    exact hCSR.adj_nodup v j₁ j₂ a1 b1 a2 b2 (congrArg Fin.val hEq)
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    rcases hCSR.exists_pos_of_adj hu with ⟨j, hj1, hj2, hjd⟩
    exact ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩, Fin.ext hjd⟩
  · intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
    have hlt := (hCSR.adj_mem v j h1 h2).1
    simp only [hlt, ↓reduceDIte]

/-- Summing a function over all `2 * m` CSR slots `(own[j], adjData[j])` equals the double sum
`∑ v : Fin n, ∑ u ∈ H.neighborFinset v, f v u`. -/
theorem CSRGraph.sum_all_slots_eq {n w : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {mem : Mem} {adjOff adjData own : ArrId}
    (hCSR : CSRGraph H w mem adjOff adjData)
    (hOwn : ∀ v : Fin n, ∀ j, mem adjOff v.1 ≤ j → j < mem adjOff (v.1 + 1) → mem own j = v.1)
    (f : Fin n → Fin n → ℕ) :
    ∑ j ∈ Finset.range (2 * H.edgeFinset.card),
      (if h : mem own j < n ∧ mem adjData j < n then
        f ⟨mem own j, h.1⟩ ⟨mem adjData j, h.2⟩ else 0) =
      ∑ v : Fin n, ∑ u ∈ H.neighborFinset v, f v u := by
  have hPart : ∀ b ≤ n,
      ∑ j ∈ Finset.range (mem adjOff b),
        (if h : mem own j < n ∧ mem adjData j < n then
          f ⟨mem own j, h.1⟩ ⟨mem adjData j, h.2⟩ else 0) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < b), ∑ u ∈ H.neighborFinset v, f v u := by
    intro b hb
    induction b with
    | zero => simp [hCSR.off_zero]
    | succ k ih =>
      have hk : k < n := Nat.lt_of_succ_le hb
      let vk : Fin n := ⟨k, hk⟩
      have hStep := hCSR.off_succ vk
      dsimp only [vk] at hStep
      have hSplit : Finset.range (mem adjOff (k + 1)) =
          Finset.range (mem adjOff k) ∪ Finset.Ico (mem adjOff k) (mem adjOff (k + 1)) := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hDisj : Disjoint (Finset.range (mem adjOff k))
          (Finset.Ico (mem adjOff k) (mem adjOff (k + 1))) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      rw [hSplit, Finset.sum_union hDisj, ih (le_of_lt hk)]
      have hSlice :
          ∑ j ∈ Finset.Ico (mem adjOff k) (mem adjOff (k + 1)),
            (if h : mem own j < n ∧ mem adjData j < n then
              f ⟨mem own j, h.1⟩ ⟨mem adjData j, h.2⟩ else 0) =
          ∑ u ∈ H.neighborFinset vk, f vk u := by
        rw [← hCSR.sum_slice_eq_neighborFinset vk (f vk)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
        have ho := hOwn vk j h1 h2
        have hlt := (hCSR.adj_mem vk j h1 h2).1
        dsimp only [vk] at ho ⊢
        simp only [ho, hk, hlt, and_self, ↓reduceDIte]
      rw [hSlice]
      have hFlt : Finset.univ.filter (fun v : Fin n ↦ v.1 < k + 1) =
          insert vk (Finset.univ.filter (fun v : Fin n ↦ v.1 < k)) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, vk]; omega
      rw [hFlt, Finset.sum_insert (by simp [vk]), add_comm]
  rw [← hCSR.off_end_eq_two_mul_edges, hPart n (le_refl n)]
  congr 1; ext v; simp

/-- Prefix-sum slice difference equals the sum over `Finset.Ico a b`. -/
theorem sum_range_sub_eq_sum_Ico (g : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Finset.range b, g j) - (∑ j ∈ Finset.range a, g j) =
      ∑ j ∈ Finset.Ico a b, g j := by
  have hU : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hD : Disjoint (Finset.range a) (Finset.Ico a b) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
  rw [hU, Finset.sum_union hD, Nat.add_sub_cancel_left]

/-! ### Stage 1: Orientation Flags & `K` (`lubyMISBucketPrepProg`) -/

/-- Helper expression: `1` iff `(deg[u], u) < (deg[v], v)` lexicographically (`deg` in `arr 5`). -/
private def exprOriLt (uE vE : WExpr) : WExpr :=
  .add (.lt (.load 5 uE) (.load 5 vE))
    (.mul (.eq (.load 5 uE) (.load 5 vE)) (.lt uE vE))

/-- Helper expression: `1` iff `loE ≤ xE < 2 * loE`. -/
@[expose] def exprInPow2Range (xE loE : WExpr) : WExpr :=
  .mul (.sub (.const 1) (.lt xE loE)) (.lt xE (.mul (.const 2) loE))

/-- Exact evaluation of `exprInPow2Range`: returns `1` iff `lo ≤ x < 2 * lo`. -/
theorem exprInPow2Range_eval (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ)
    (xE loE : WExpr) :
    (exprInPow2Range xE loE).eval w mem arrEnv env =
      if loE.eval w mem arrEnv env ≤ xE.eval w mem arrEnv env ∧
          xE.eval w mem arrEnv env < 2 * loE.eval w mem arrEnv env then 1 else 0 := by
  simp only [exprInPow2Range, WExpr.eval_binop, WExpr.eval_const, WordBinOp.eval_mul,
    WordBinOp.eval_sub, WordBinOp.eval_lt]
  by_cases h1 : loE.eval w mem arrEnv env ≤ xE.eval w mem arrEnv env <;>
    by_cases h2 : xE.eval w mem arrEnv env < 2 * loE.eval w mem arrEnv env <;>
    simp [h1, h2, show (xE.eval w mem arrEnv env < loE.eval w mem arrEnv env ↔
      ¬ loE.eval w mem arrEnv env ≤ xE.eval w mem arrEnv env) by omega]

/-- Operation cost of `exprInPow2Range xE loE`. -/
theorem exprInPow2Range_cost (xE loE : WExpr) :
    (exprInPow2Range xE loE).cost = 7 + 2 * xE.cost + 2 * loE.cost := by
  simp only [exprInPow2Range, WExpr.cost_binop, WExpr.cost_const]
  omega

/-- `exprInPow2Range xE loE` fits in `w` bits whenever `xE`, `loE`, and `2 * loE` fit. -/
theorem exprInPow2Range_fits {w : ℕ} {mem : Mem} {arrEnv : ℕ → ArrId} {env : ℕ → ℕ}
    {xE loE : WExpr} (hw : 4 ≤ w)
    (hx : xE.Fits w mem arrEnv env) (hlo : loE.Fits w mem arrEnv env)
    (h2lo : 2 * loE.eval w mem arrEnv env < 2 ^ w) :
    (exprInPow2Range xE loE).Fits w mem arrEnv env := by
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have h2F : (WExpr.mul (.const 2) loE).Fits w mem arrEnv env :=
    WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega)) hlo (by simpa using h2lo)
  refine WExpr.fits_mul
    (WExpr.fits_sub (WExpr.fits_const (c := 1) (by omega)) (WExpr.fits_lt (by omega) hx hlo))
    (WExpr.fits_lt (by omega) hx h2F) ?_
  simp only [WExpr.eval_const, WExpr.eval_binop, WordBinOp.eval_mul, WordBinOp.eval_sub,
    WordBinOp.eval_lt]
  have h1 : (1 - if xE.eval w mem arrEnv env < loE.eval w mem arrEnv env then 1 else 0) ≤ 1 :=
    Nat.sub_le _ _
  have h2 : (if xE.eval w mem arrEnv env <
      2 * loE.eval w mem arrEnv env then 1 else 0) ≤ 1 := by
    split_ifs <;> omega
  have hProd : (1 - if xE.eval w mem arrEnv env < loE.eval w mem arrEnv env then 1 else 0) *
      (if xE.eval w mem arrEnv env < 2 * loE.eval w mem arrEnv env then 1 else 0) ≤ 1 :=
    Nat.mul_le_mul h1 h2
  omega

/-- `exprInPow2Range xE loE` always evaluates to `0` or `1`. -/
theorem exprInPow2Range_eval_le_one (w : ℕ) (mem : Mem) (arrEnv : ℕ → ArrId) (env : ℕ → ℕ)
    (xE loE : WExpr) :
    (exprInPow2Range xE loE).eval w mem arrEnv env ≤ 1 := by
  rw [exprInPow2Range_eval]
  split_ifs <;> omega

/-- Stage 1 of `lubyMISBucketSelectProg`: extracts CSR owners (`arr 4`), vertex degrees (`arr 5`),
forward/reverse orientation flags (`arr 6, 7`), `2 * m_r` (`env 1`), and `K = clog 2 (n_r + 2)`
(`env 3`). -/
def lubyMISBucketPrepProg : PRAMProg :=
  .seq (.setReg 1 (.load 0 (.reg 0))) <|
  .seq (.call [.reg 0] [0, 1] [2] [2, 3, 4] lubyExtractEdgesProg) <|
  .seq (.allocFill 5 15 (.reg 0)
    (.sub (.load 0 (.add (.reg 15) (.const 1))) (.load 0 (.reg 15)))) <|
  .seq (.allocFill 6 15 (.reg 1) (exprOriLt (.load 4 (.reg 15)) (.load 1 (.reg 15)))) <|
  .seq (.allocFill 7 15 (.reg 1) (exprOriLt (.load 1 (.reg 15)) (.load 4 (.reg 15)))) <|
  .call [.add (.reg 0) (.const 2)] [] [3, 4] [] ceilLog2Prog

/-- Exact strict-CREW specification of `lubyMISBucketPrepProg`. -/
theorem eval_lubyMISBucketPrepProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s : PRAMState}
    (hw : 4 ≤ w)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hFresh1 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let m_r := H.edgeFinset.card
    let K := Nat.clog 2 (n_r + 2)
    ∃ s6 W D R T,
      Eval .crew w lubyMISBucketPrepProg s s6 W D R T ∧
      s6.scope = s.scope ∧ s6.nextArr = s.nextArr + 5 ∧
      s6.env 0 = n_r ∧ s6.env 1 = 2 * m_r ∧ s6.env 3 = K ∧
      s6.arrEnv 0 = s.arrEnv 0 ∧ s6.arrEnv 1 = s.arrEnv 1 ∧
      (∀ r ∈ [4, 5, 6, 7], AllocUnder s.scope s.nextArr (s6.arrEnv r) ∧
        ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s6.mem (s6.arrEnv 4) j = v.1) ∧
      (∀ v : Fin n_r, s6.mem (s6.arrEnv 5) v.1 = H.degree v) ∧
      (∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j) (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
        s6.mem (s6.arrEnv 6) j =
          if misEdgeLt H v ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ then 1 else 0) ∧
      (∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j) (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
        s6.mem (s6.arrEnv 7) j =
          if misEdgeLt H ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ v then 1 else 0) ∧
      W ≤ 1500 * (n_r + 2 * m_r + 2) ∧
      D ≤ 1100 * (K + 1) + 700 := by
  intro m_r K
  have hEnd := hCSR.off_end_eq_two_mul_edges
  have hKpos : 1 ≤ K := Nat.clog_pos (by omega) (by omega)
  have hClog2m : Nat.clog 2 (2 * m_r) ≤ 2 * K := by
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    have h2mLe : 2 * m_r ≤ n_r * n_r := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
      calc ∑ v : Fin n_r, H.degree v ≤ ∑ _v : Fin n_r, n_r :=
            Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using H.degree_lt_card_verts v)
        _ = n_r * n_r := by simp
    have hNLe : n_r + 2 ≤ 2 ^ K := Nat.le_pow_clog (by omega) (n_r + 2)
    calc 2 * m_r ≤ n_r * n_r := h2mLe
      _ ≤ (n_r + 2) * (n_r + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul hNLe hNLe
      _ = 2 ^ (2 * K) := by rw [← pow_add, two_mul]
  -- Step 1: `reg 1 := adjOff[n_r] = 2 * m_r`
  let s1 := s.setReg 1 (2 * m_r)
  have hE1 : Eval .crew w (.setReg 1 (.load 0 (.reg 0))) s s1 2 2 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_load (WExpr.fits_reg (by rw [he0]; omega))
        (by simp only [WExpr.eval_reg, he0, hEnd]; omega))
      (by simp only [WExpr.eval_reg, WExpr.eval_load, he0]; exact hEnd) (by funext r; rfl)
  -- Step 2: `call lubyExtractEdgesProg` → `arr 4 = own`
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun r ↦ ([WExpr.reg 0].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD r 0
      arrEnv := fun r ↦ s1.arrEnv ([0, 1].getD r 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  have hsc2_0 : sc2.env 0 = n_r := by simp [sc2, s1, he0]
  rcases eval_lubyExtractEdgesProg (w := w) (n_r := n_r) (H := H) (s := sc2) hw (by omega) hsc2_0
      (fun hA ↦ hFresh0 (AllocUnder.of_child hA)) (fun hA ↦ hFresh1 (AllocUnder.of_child hA))
      hCSR with
    ⟨sb2, W2, D2, _, _, hEb2, _, _, _, hsb2Alloc, hsb2Pres, hsb2Own, _, _, _, hW2, hD2⟩
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [0, 1])
    (retRegs := [2]) (retArrs := [2, 3, 4]) (body := lubyExtractEdgesProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simp [s1, he0]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [2] ((List.range 1).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [2, 3, 4] ((List.range 3).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Sc : s2.scope = s.scope := rfl
  have hs2Nx : s2.nextArr = s.nextArr + 1 := rfl
  have hs2E0 : s2.env 0 = n_r := by simp [s2, List.range_one, s1, he0]
  have hs2E1 : s2.env 1 = 2 * m_r := by simp [s2, List.range_one, s1]
  have hs2A0 : s2.arrEnv 0 = s.arrEnv 0 := by
    simp [s2, List.range_succ, s1]
  have hs2A1 : s2.arrEnv 1 = s.arrEnv 1 := by
    simp [s2, List.range_succ, s1]
  have hs2A4 : s2.arrEnv 4 = sb2.arrEnv 2 := by simp [s2, List.range_succ]
  have hs2Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ hsb2Pres aid j fun hA ↦ hNA (AllocUnder.of_child hA)
  -- Step 3: `allocFill 5` (`deg[v] = adjOff[v + 1] - adjOff[v]`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 5) (var := 15) (countExpr := .reg 0)
      (valExpr := .sub (.load 0 (.add (.reg 15) (.const 1))) (.load 0 (.reg 15))) (s := s2)
      (WExpr.fits_reg (by rw [hs2E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs2E0] using hv
        have hOff1 : s.mem (s.arrEnv 0) (v + 1) ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt hvn) (le_refl n_r)
        have hOff0 : s.mem (s.arrEnv 0) v ≤ 2 * m_r :=
          hEnd ▸ hCSR.off_mono (le_of_lt hvn) (le_refl n_r)
        exact ⟨by omega, WExpr.fits_sub
          (WExpr.fits_load
            (WExpr.fits_add (WExpr.fits_reg (by simp; omega)) (WExpr.fits_const (c := 1) (by omega))
              (by simp; omega))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                Function.update_self, hs2A0, hs2Pres0 _ _ hFresh0]; omega))
          (WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hs2A0,
                hs2Pres0 _ _ hFresh0]; omega))⟩)
      with ⟨s3, hE3, hs3Sc, hs3Nx, hs3A5, hs3AOth, hs3E, hs3W, hs3O, _, _⟩
  have hs3Pres2 : ∀ aid j, ¬ AllocUnder s.scope (s.nextArr + 1) aid → s3.mem aid j = s2.mem aid j :=
    fun aid j hNA ↦ hs3O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs3Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ (hs3Pres2 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans
      (hs2Pres0 aid j hNA)
  have hs3Deg : ∀ v : Fin n_r, s3.mem (s3.arrEnv 5) v.1 = H.degree v := fun v ↦ by
    rw [hs3A5, hs3W v.1 (by rw [WExpr.eval_reg, hs2E0]; exact v.isLt)]
    simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
        WordBinOp.eval_sub, WordBinOp.eval_add, Function.update_self, hs2A0, hs2Pres0 _ _ hFresh0]
    have hs := hCSR.off_succ v; omega
  have hs3Own : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s3.mem (s3.arrEnv 4) j = v.1 := fun v j h1 h2 ↦ by
    rw [hs3AOth 4 (by omega), hs2A4,
      hs3Pres2 _ j (not_allocUnder_succ_of_child (hsb2Alloc 2 (by decide)))]
    exact hsb2Own v j h1 h2
  have hs3A1 : s3.arrEnv 1 = s.arrEnv 1 := (hs3AOth 1 (by omega)).trans hs2A1
  have hs3A4 : s3.arrEnv 4 = sb2.arrEnv 2 := (hs3AOth 4 (by omega)).trans hs2A4
  have hSlotMem : ∀ j < 2 * m_r,
      ∃ v : Fin n_r, s.mem (s.arrEnv 0) v.1 ≤ j ∧ j < s.mem (s.arrEnv 0) (v.1 + 1) ∧
        s3.mem (s3.arrEnv 4) j = v.1 ∧ s3.mem (s3.arrEnv 1) j = s.mem (s.arrEnv 1) j ∧
        s.mem (s.arrEnv 1) j < n_r := fun j hj ↦ by
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
    exact ⟨v, hv1, hv2, hs3Own v j hv1 hv2, by rw [hs3A1, hs3Pres0 _ j hFresh1],
      (hCSR.adj_mem v j hv1 hv2).1⟩
  have hOriFits : ∀ (st : PRAMState) (j : ℕ), j < 2 * m_r →
      st.arrEnv 1 = s.arrEnv 1 → st.arrEnv 4 = sb2.arrEnv 2 →
      st.arrEnv 5 = (s.nextArr + 1) :: s.scope →
      (∀ j, st.mem (s.arrEnv 1) j = s.mem (s.arrEnv 1) j) →
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        st.mem (sb2.arrEnv 2) j = v.1) →
      (∀ v : Fin n_r, st.mem ((s.nextArr + 1) :: s.scope) v.1 = H.degree v) →
      (exprOriLt (.load 4 (.reg 15)) (.load 1 (.reg 15))).Fits w st.mem st.arrEnv
        (Function.update st.env 15 j) ∧
      (exprOriLt (.load 1 (.reg 15)) (.load 4 (.reg 15))).Fits w st.mem st.arrEnv
        (Function.update st.env 15 j) := fun st j hj hA1 hA4 hA5 hM1 hMO hMD ↦ by
    rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hj)).exists with ⟨v, hv1, hv2⟩
    have huLt := (hCSR.adj_mem v j hv1 hv2).1
    let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, huLt⟩
    have hDv : H.degree v < n_r := by simpa using H.degree_lt_card_verts v
    have hDu : H.degree u < n_r := by simpa using H.degree_lt_card_verts u
    have hF4 : (WExpr.load 4 (.reg 15)).Fits w st.mem st.arrEnv (Function.update st.env 15 j) :=
      WExpr.fits_load (WExpr.fits_reg (by simp; omega))
        (by simp only [WExpr.eval_reg, Function.update_self, hA4, hMO v j hv1 hv2]
            have := v.isLt; omega)
    have hF1 : (WExpr.load 1 (.reg 15)).Fits w st.mem st.arrEnv (Function.update st.env 15 j) :=
      WExpr.fits_load (WExpr.fits_reg (by simp; omega))
        (by simp only [WExpr.eval_reg, Function.update_self, hA1, hM1]; omega)
    have hFD4 : (WExpr.load 5 (.load 4 (.reg 15))).Fits w st.mem st.arrEnv
        (Function.update st.env 15 j) :=
      WExpr.fits_load hF4
        (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hA4, hA5,
            hMO v j hv1 hv2, hMD v]; omega)
    have hFD1 : (WExpr.load 5 (.load 1 (.reg 15))).Fits w st.mem st.arrEnv
        (Function.update st.env 15 j) :=
      WExpr.fits_load hF1
        (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hA1, hA5, hM1]
            change st.mem ((s.nextArr + 1) :: s.scope) u.1 < 2 ^ w; rw [hMD u]; omega)
    have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
    have hOriHelper : ∀ (eA eB eC eD : WExpr),
        eA.Fits w st.mem st.arrEnv (Function.update st.env 15 j) →
        eB.Fits w st.mem st.arrEnv (Function.update st.env 15 j) →
        eC.Fits w st.mem st.arrEnv (Function.update st.env 15 j) →
        eD.Fits w st.mem st.arrEnv (Function.update st.env 15 j) →
        (WExpr.add (.lt eA eB) (.mul (.eq eA eB) (.lt eC eD))).Fits w st.mem st.arrEnv
          (Function.update st.env 15 j) := fun eA eB eC eD hA hB hC hD ↦ by
      have hMul : (WExpr.mul (.eq eA eB) (.lt eC eD)).Fits w st.mem st.arrEnv
          (Function.update st.env 15 j) := by
        refine WExpr.fits_mul (WExpr.fits_eq (by omega) hA hB) (WExpr.fits_lt (by omega) hC hD) ?_
        simp only [WExpr.eval_binop, WordBinOp.eval_eq, WordBinOp.eval_lt]
        have h1 : (if eA.eval w st.mem st.arrEnv (Function.update st.env 15 j) =
            eB.eval w st.mem st.arrEnv (Function.update st.env 15 j) then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        have h2 : (if eC.eval w st.mem st.arrEnv (Function.update st.env 15 j) <
            eD.eval w st.mem st.arrEnv (Function.update st.env 15 j) then 1 else 0) ≤ 1 := by
          split_ifs <;> omega
        have hP : (if eA.eval w st.mem st.arrEnv (Function.update st.env 15 j) =
            eB.eval w st.mem st.arrEnv (Function.update st.env 15 j) then 1 else 0) *
            (if eC.eval w st.mem st.arrEnv (Function.update st.env 15 j) <
              eD.eval w st.mem st.arrEnv (Function.update st.env 15 j) then 1 else 0) ≤ 1 :=
          Nat.mul_le_mul h1 h2
        omega
      refine WExpr.fits_add (WExpr.fits_lt (by omega) hA hB) hMul ?_
      simp only [WExpr.eval_binop, WordBinOp.eval_eq, WordBinOp.eval_lt, WordBinOp.eval_mul]
      have h0 : (if eA.eval w st.mem st.arrEnv (Function.update st.env 15 j) <
          eB.eval w st.mem st.arrEnv (Function.update st.env 15 j) then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      have h1 : (if eA.eval w st.mem st.arrEnv (Function.update st.env 15 j) =
          eB.eval w st.mem st.arrEnv (Function.update st.env 15 j) then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      have h2 : (if eC.eval w st.mem st.arrEnv (Function.update st.env 15 j) <
          eD.eval w st.mem st.arrEnv (Function.update st.env 15 j) then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      have hP : (if eA.eval w st.mem st.arrEnv (Function.update st.env 15 j) =
          eB.eval w st.mem st.arrEnv (Function.update st.env 15 j) then 1 else 0) *
          (if eC.eval w st.mem st.arrEnv (Function.update st.env 15 j) <
            eD.eval w st.mem st.arrEnv (Function.update st.env 15 j) then 1 else 0) ≤ 1 :=
        Nat.mul_le_mul h1 h2
      omega
    exact ⟨hOriHelper _ _ _ _ hFD4 hFD1 hF4 hF1, hOriHelper _ _ _ _ hFD1 hFD4 hF1 hF4⟩
  -- Step 4: `allocFill 6` (`isOri`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 6) (var := 15) (countExpr := .reg 1)
      (valExpr := exprOriLt (.load 4 (.reg 15)) (.load 1 (.reg 15))) (s := s3)
      (WExpr.fits_reg (by rw [hs3E, hs2E1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [hs3E, hs2E1] using hj
        exact ⟨by omega, (hOriFits s3 j hjm hs3A1 hs3A4 hs3A5 (fun i ↦ hs3Pres0 _ i hFresh1)
          (fun v i h1 h2 ↦ hs3A4 ▸ hs3Own v i h1 h2) (fun v ↦ hs3A5 ▸ hs3Deg v)).1⟩) with
    ⟨s4, hE4, hs4Sc, hs4Nx, hs4A6, hs4AOth, hs4E, hs4W, hs4O, _, _⟩
  have hs4Pres3 : ∀ aid j, ¬ AllocUnder s.scope (s.nextArr + 2) aid → s4.mem aid j = s3.mem aid j :=
    fun aid j hNA ↦ hs4O aid j (AllocUnder.ne_of_not hNA
      (by rw [hs3Sc, hs3Nx]; exact AllocUnder.self _ _))
  have hs4Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s4.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ (hs4Pres3 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans
      (hs3Pres0 aid j hNA)
  have hs4A1 : s4.arrEnv 1 = s.arrEnv 1 := (hs4AOth 1 (by omega)).trans hs3A1
  have hs4A4 : s4.arrEnv 4 = sb2.arrEnv 2 := (hs4AOth 4 (by omega)).trans hs3A4
  have hs4A5 : s4.arrEnv 5 = (s.nextArr + 1) :: s.scope := (hs4AOth 5 (by omega)).trans hs3A5
  have hs4Own : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s4.mem (sb2.arrEnv 2) j = v.1 := fun v j h1 h2 ↦ by
    rw [hs4Pres3 _ j (fun hA ↦ not_allocUnder_succ_of_child (hsb2Alloc 2 (by decide))
      (AllocUnder.mono (show s1.nextArr + 1 ≤ s.nextArr + 2 by change s.nextArr + 1 ≤ _; omega)
        hA))]
    exact hs3A4 ▸ hs3Own v j h1 h2
  have hs4Deg : ∀ v : Fin n_r, s4.mem ((s.nextArr + 1) :: s.scope) v.1 = H.degree v := fun v ↦ by
    rw [hs4Pres3 _ v.1 (not_allocUnder_cons_of_lt (by omega))]
    exact hs3A5 ▸ hs3Deg v
  -- Step 5: `allocFill 7` (`isRevOri`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15) (countExpr := .reg 1)
      (valExpr := exprOriLt (.load 1 (.reg 15)) (.load 4 (.reg 15))) (s := s4)
      (WExpr.fits_reg (by rw [hs4E, hs3E, hs2E1]; omega))
      (fun j hj ↦ by
        have hjm : j < 2 * m_r := by simpa [hs4E, hs3E, hs2E1] using hj
        exact ⟨by omega, (hOriFits s4 j hjm hs4A1 hs4A4 hs4A5 (fun i ↦ hs4Pres0 _ i hFresh1)
          hs4Own hs4Deg).2⟩) with
    ⟨s5, hE5, hs5Sc, hs5Nx, hs5A7, hs5AOth, hs5E, hs5W, hs5O, _, _⟩
  have hs5Sc' : s5.scope = s.scope := hs5Sc.trans (hs4Sc.trans (hs3Sc.trans hs2Sc))
  have hs5Nx' : s5.nextArr = s.nextArr + 4 := by omega
  have hs5Pres4 : ∀ aid j, ¬ AllocUnder s.scope (s.nextArr + 3) aid → s5.mem aid j = s4.mem aid j :=
    fun aid j hNA ↦ hs5O aid j (AllocUnder.ne_of_not hNA
      (by rw [hs4Sc, hs4Nx, hs3Sc, hs3Nx]; exact AllocUnder.self _ _))
  have hs5Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s5.mem aid j = s.mem aid j :=
    fun aid j hNA ↦ (hs5Pres4 aid j fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans
      (hs4Pres0 aid j hNA)
  -- Step 6: `call ceilLog2Prog` on `n_r + 2` → `reg 3 = K`
  let sc6 : PRAMState :=
    { mem := s5.mem
      env := fun r ↦
        ([WExpr.add (.reg 0) (.const 2)].map (WExpr.eval w s5.mem s5.arrEnv s5.env)).getD r 0
      arrEnv := fun r ↦ s5.arrEnv (([] : List ℕ).getD r 0)
      scope := s5.nextArr :: s5.scope
      nextArr := 0 }
  have hsc6_0 : sc6.env 0 = n_r + 2 := by
    simp [sc6, hs5E, hs4E, hs3E, hs2E0]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sc6) (by omega) (by rw [hsc6_0]; omega)
    with ⟨sb6, W6, D6, _, _, hEb6, hM6, _, _, _, hKeq, _, hW6, hD6, _, _⟩
  rw [hsc6_0] at hKeq hW6 hD6
  have hCall6 := Eval.call (mode := .crew) (w := w) (argExprs := [.add (.reg 0) (.const 2)])
    (arrArgs := []) (retRegs := [3, 4]) (retArrs := []) (body := ceilLog2Prog) (s := s5)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_add (WExpr.fits_reg (by rw [hs5E, hs4E, hs3E, hs2E0]; omega))
        (WExpr.fits_const (c := 2) (by omega))
        (by simp [hs5E, hs4E, hs3E, hs2E0]; omega)) hEb6
  set s6 : PRAMState :=
    { s5 with
      mem := sb6.mem
      env := writeRegs s5.env [3, 4] ((List.range 2).map sb6.env)
      arrEnv := writeRegs s5.arrEnv [] ((List.range 0).map sb6.arrEnv)
      nextArr := s5.nextArr + 1 }
  have hs6Mem : s6.mem = s5.mem := hM6
  have hs6A : s6.arrEnv 0 = s.arrEnv 0 ∧ s6.arrEnv 1 = s.arrEnv 1 ∧
      s6.arrEnv 4 = sb2.arrEnv 2 ∧ s6.arrEnv 5 = (s.nextArr + 1) :: s.scope ∧
      s6.arrEnv 6 = (s.nextArr + 2) :: s.scope ∧ s6.arrEnv 7 = (s.nextArr + 3) :: s.scope := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s5.arrEnv 0 = _
      rw [hs5AOth 0 (by omega), hs4AOth 0 (by omega), hs3AOth 0 (by omega), hs2A0]
    · change s5.arrEnv 1 = _; rw [hs5AOth 1 (by omega), hs4A1]
    · change s5.arrEnv 4 = _; rw [hs5AOth 4 (by omega), hs4A4]
    · change s5.arrEnv 5 = _; rw [hs5AOth 5 (by omega), hs4A5]
    · change s5.arrEnv 6 = _; rw [hs5AOth 6 (by omega), hs4A6, hs3Sc, hs3Nx, hs2Sc, hs2Nx]
    · change s5.arrEnv 7 = _; rw [hs5A7, hs4Sc, hs3Sc, hs2Sc, hs4Nx, hs3Nx, hs2Nx]
  have hOriEval : ∀ (a b dA dB : ℕ) (hadj : Prop) [Decidable hadj], hadj →
      (if dA < dB then 1 else 0) + (if dA = dB then 1 else 0) * (if a < b then 1 else 0) =
        if hadj ∧ (dA < dB ∨ dA = dB ∧ a < b) then 1 else 0 := fun a b dA dB _ _ h ↦ by
    by_cases h1 : dA < dB
    · have hne : dA ≠ dB := by omega
      simp [h1, hne, h]
    · by_cases h2 : dA = dB
      · by_cases h3 : a < b <;> simp [h2, h3, h]
      · simp [h1, h2]
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISBucketPrepProg s s6 _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hCall2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hE5 hCall6))))⟩
  refine ⟨s6, _, _, Rall, Tall, hAll, hs5Sc', by change s5.nextArr + 1 = _; omega,
    by simp [s6, List.range_succ, hs5E, hs4E, hs3E, hs2E0],
    by simp [s6, List.range_succ, hs5E, hs4E, hs3E, hs2E1],
    by simp [s6, List.range_succ, hKeq, K],
    hs6A.1, hs6A.2.1,
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      have hSc6 : s6.scope = s.scope := hs5Sc'
      have hNx6 : s6.nextArr = s.nextArr + 5 := by change s5.nextArr + 1 = _; omega
      rw [hSc6, hNx6]
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hs6A.2.2.1]
        exact ⟨AllocUnder.of_child (hsb2Alloc 2 (by decide)),
          fun hA ↦ not_allocUnder_succ_of_child (hsb2Alloc 2 (by decide))
            (AllocUnder.mono
              (show s1.nextArr + 1 ≤ s.nextArr + 5 by change s.nextArr + 1 ≤ _; omega)
              hA)⟩
      · rw [hs6A.2.2.2.1]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs6A.2.2.2.2.1]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩
      · rw [hs6A.2.2.2.2.2]
        exact ⟨AllocUnder.mono (by omega) (AllocUnder.self _ _),
          not_allocUnder_cons_of_lt (by omega)⟩,
    fun aid j hNA ↦ hs6Mem.symm ▸ hs5Pres0 aid j hNA,
    fun v j h1 h2 ↦ by
      rw [hs6Mem, hs6A.2.2.1, hs5Pres4 _ j (fun hA ↦ not_allocUnder_succ_of_child
        (hsb2Alloc 2 (by decide))
        (AllocUnder.mono (show s1.nextArr + 1 ≤ s.nextArr + 3 by change s.nextArr + 1 ≤ _; omega)
          hA))]
      exact hs4Own v j h1 h2,
    fun v ↦ by
      rw [hs6Mem, hs6A.2.2.2.1, hs5Pres4 _ v.1 (not_allocUnder_cons_of_lt (by omega))]
      exact hs4Deg v,
    fun v j h1 h2 ↦ by
      rw [hs6Mem, hs6A.2.2.2.2.1, hs5Pres4 _ j (not_allocUnder_cons_of_lt (by omega))]
      have hjLt : j < 2 * m_r :=
        lt_of_lt_of_le h2 (hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r))
      have hId : (s.nextArr + 2) :: s.scope = s3.nextArr :: s3.scope := by
        rw [hs3Sc, hs3Nx, hs2Sc, hs2Nx]
      rw [hId, hs4W j (by rw [WExpr.eval_reg, hs3E, hs2E1]; exact hjLt)]
      simp only [exprOriLt, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
          WordBinOp.eval_mul, WordBinOp.eval_lt, WordBinOp.eval_eq, Function.update_self, hs3A1,
          hs3A4, hs3A5, hs3Pres0 _ j hFresh1, hs3A4 ▸ hs3Own v j h1 h2, hs3A5 ▸ hs3Deg v]
      let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩
      have hDu : s3.mem ((s.nextArr + 1) :: s.scope) u.1 = H.degree u := hs3A5 ▸ hs3Deg u
      change (if H.degree v < s3.mem ((s.nextArr + 1) :: s.scope) u.1 then 1 else 0) +
          (if H.degree v = s3.mem ((s.nextArr + 1) :: s.scope) u.1 then 1 else 0) *
            (if v.1 < u.1 then 1 else 0) = _
      rw [hDu]
      exact hOriEval v.1 u.1 (H.degree v) (H.degree u) (H.Adj v u) (hCSR.adj_mem v j h1 h2).2,
    fun v j h1 h2 ↦ by
      rw [hs6Mem, hs6A.2.2.2.2.2]
      have hjLt : j < 2 * m_r :=
        lt_of_lt_of_le h2 (hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r))
      have hId : (s.nextArr + 3) :: s.scope = s4.nextArr :: s4.scope := by
        rw [hs4Sc, hs3Sc, hs2Sc, hs4Nx, hs3Nx, hs2Nx]
      rw [hId, hs5W j (by rw [WExpr.eval_reg, hs4E, hs3E, hs2E1]; exact hjLt)]
      simp only [exprOriLt, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop, WordBinOp.eval_add,
          WordBinOp.eval_mul, WordBinOp.eval_lt, WordBinOp.eval_eq, Function.update_self, hs4A1,
          hs4A4, hs4A5, hs4Pres0 _ j hFresh1, hs4Own v j h1 h2, hs4Deg v]
      let u : Fin n_r := ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩
      have hDu : s4.mem ((s.nextArr + 1) :: s.scope) u.1 = H.degree u := hs4Deg u
      change (if s4.mem ((s.nextArr + 1) :: s.scope) u.1 < H.degree v then 1 else 0) +
          (if s4.mem ((s.nextArr + 1) :: s.scope) u.1 = H.degree v then 1 else 0) *
            (if u.1 < v.1 then 1 else 0) = _
      rw [hDu]
      exact hOriEval u.1 v.1 (H.degree u) (H.degree v) (H.Adj u v) (hCSR.adj_mem v j h1 h2).2.symm,
    ?_, ?_⟩
  · have hL2 : (WExpr.reg 0).eval w s2.mem s2.arrEnv s2.env = n_r := hs2E0
    have hL3 : (WExpr.reg 1).eval w s3.mem s3.arrEnv s3.env = 2 * m_r := by
      rw [WExpr.eval_reg, hs3E, hs2E1]
    have hL4 : (WExpr.reg 1).eval w s4.mem s4.arrEnv s4.env = 2 * m_r := by
      rw [WExpr.eval_reg, hs4E, hs3E, hs2E1]
    rw [hL2, hL3, hL4]
    simp only [exprOriLt, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hMn : max 1 n_r ≤ n_r + 1 := max_le (by omega) (by omega)
    have hMm : max 1 (2 * m_r) ≤ 2 * m_r + 1 := max_le (by omega) (by omega)
    have hKLe : K ≤ n_r + 2 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt Nat.lt_two_pow_self)
    omega
  · change D2 ≤ 500 * Nat.clog 2 (2 * m_r) + 600 at hD2
    simp only [exprOriLt, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop,
        List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    omega

/-! ### Stage 2: Choosing Optimal Degree Bucket `kStar` and `inS` (`lubyMISFindKProg`) -/

/-- Stage 2 of `lubyMISBucketSelectProg`: loops `k = 0..K-1`, summing oriented edges from `S_k`
via `prefixSumProg` to find `kStar` maximizing `misBucketSEdges H k`, then builds `inS`
(`arr 8`). -/
def lubyMISFindKProg : PRAMProg :=
  .seq (.setReg 5 (.const 1)) <|
  .seq (.setReg 6 (.const 0)) <|
  .seq (.setReg 7 (.const 1)) <|
  .seq (.setReg 8 (.const 0)) <|
  .seq (.forLoop 9 (.reg 3)
    (.seq (.allocFill 8 15 (.reg 1)
        (.mul (.load 6 (.reg 15)) (exprInPow2Range (.load 5 (.load 4 (.reg 15))) (.reg 5)))) <|
     .seq (.call [.reg 1] [8] [10] [9] prefixSumProg) <|
     .seq (.ifNz (.lt (.reg 8) (.reg 10))
       (.seq (.setReg 6 (.reg 9)) (.seq (.setReg 7 (.reg 5)) (.setReg 8 (.reg 10)))) .skip) <|
     .setReg 5 (.mul (.const 2) (.reg 5)))) <|
  .allocFill 8 15 (.reg 0) (exprInPow2Range (.load 5 (.reg 15)) (.reg 7))

/-- Exact strict-CREW specification of `lubyMISFindKProg`. -/
theorem eval_lubyMISFindKProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {s s6 : PRAMState}
    (hw : 4 ≤ w) (hmPos : 1 ≤ H.edgeFinset.card)
    (hBound : 16 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (hs6Sc : s6.scope = s.scope) (_hs6Nx : s.nextArr < s6.nextArr)
    (hs6E0 : s6.env 0 = n_r) (hs6E1 : s6.env 1 = 2 * H.edgeFinset.card)
    (hs6E3 : s6.env 3 = Nat.clog 2 (n_r + 2))
    (hs6A0 : s6.arrEnv 0 = s.arrEnv 0) (hs6A1 : s6.arrEnv 1 = s.arrEnv 1)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hFresh1 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hs6NA : ∀ r ∈ [0, 1, 4, 5, 6, 7], ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv r))
    (hs6Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j)
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hs6Own : ∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
      s6.mem (s6.arrEnv 4) j = v.1)
    (hs6Deg : ∀ v : Fin n_r, s6.mem (s6.arrEnv 5) v.1 = H.degree v)
    (hs6Ori : ∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j)
      (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
      s6.mem (s6.arrEnv 6) j =
        if misEdgeLt H v ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩ then 1 else 0) :
    let m_r := H.edgeFinset.card
    let K := Nat.clog 2 (n_r + 2)
    ∃ sF W D R T kStar,
      Eval .crew w lubyMISFindKProg s6 sF W D R T ∧
      sF.scope = s.scope ∧ s6.nextArr < sF.nextArr ∧
      sF.env 0 = n_r ∧ sF.env 1 = 2 * m_r ∧ sF.env 3 = K ∧
      sF.env 6 = kStar ∧ sF.env 7 = 2 ^ kStar ∧
      kStar < K ∧ (∀ k < K, misBucketSEdges H k ≤ misBucketSEdges H kStar) ∧
      (∀ r ∈ [0, 1, 4, 5, 6, 7], sF.arrEnv r = s6.arrEnv r) ∧
      AllocUnder s6.scope s6.nextArr (sF.arrEnv 8) ∧
      (∀ r ∈ [0, 1, 4, 5, 6, 7, 8], ¬ AllocUnder sF.scope sF.nextArr (sF.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → sF.mem aid j = s6.mem aid j) ∧
      (∀ v : Fin n_r, sF.mem (sF.arrEnv 8) v.1 = if v ∈ misBucketS H kStar then 1 else 0) ∧
      W ≤ 1000 * (n_r + 2 * m_r + 2) * (K + 1) ∧
      D ≤ 500 * (K + 1) ^ 2 + 100 := by
  intro m_r K
  have hEnd := hCSR.off_end_eq_two_mul_edges
  have hKpos : 1 ≤ K := Nat.clog_pos (by omega) (by omega)
  have hPowKLe : 2 ^ K ≤ 2 * (n_r + 2) := by
    cases hK : K with
    | zero => omega
    | succ k' =>
      have hLt : 2 ^ k' < n_r + 2 :=
        (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (by omega : k' < Nat.clog 2 (n_r + 2))
      rw [pow_succ]; omega
  have hKLtW : K < 2 ^ w := by
    have : K ≤ n_r + 2 := (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt Nat.lt_two_pow_self)
    omega
  -- Steps 1–4: initialize registers `5..8 := [1, 0, 1, 0]`
  let s1 := s6.setReg 5 1
  have hE1 : Eval .crew w (.setReg 5 (.const 1)) s6 s1 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 1) (by omega)) rfl (by funext r; rfl)
  let s2 := s1.setReg 6 0
  have hE2 : Eval .crew w (.setReg 6 (.const 0)) s1 s2 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 0) (by omega)) rfl (by funext r; rfl)
  let s3 := s2.setReg 7 1
  have hE3 : Eval .crew w (.setReg 7 (.const 1)) s2 s3 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 1) (by omega)) rfl (by funext r; rfl)
  let s4 := s3.setReg 8 0
  have hE4 : Eval .crew w (.setReg 8 (.const 0)) s3 s4 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 0) (by omega)) rfl (by funext r; rfl)
  -- Helper: sum of `flag[j]` over `j < 2*m_r` equals `misBucketSEdges H k`
  have hSumK : ∀ (k : ℕ) (f : ℕ → ℕ),
      (∀ v : Fin n_r, ∀ j (h1 : s.mem (s.arrEnv 0) v.1 ≤ j)
        (h2 : j < s.mem (s.arrEnv 0) (v.1 + 1)),
        f j = (if misEdgeLt H v ⟨s.mem (s.arrEnv 1) j, (hCSR.adj_mem v j h1 h2).1⟩
            then 1 else 0) *
          ((1 - if H.degree v < 2 ^ k then 1 else 0) * (if H.degree v < 2 * 2 ^ k then 1 else 0))) →
      ∑ j ∈ Finset.range (2 * m_r), f j = misBucketSEdges H k := fun k f hf ↦ by
    have hCSR6 : CSRGraph H w s6.mem (s6.arrEnv 0) (s6.arrEnv 1) := by
      rw [hs6A0, hs6A1]
      have hM0 : ∀ i, s6.mem (s.arrEnv 0) i = s.mem (s.arrEnv 0) i := fun i ↦
        hs6Pres0 _ i hFresh0
      have hM1 : ∀ i, s6.mem (s.arrEnv 1) i = s.mem (s.arrEnv 1) i := fun i ↦
        hs6Pres0 _ i hFresh1
      exact ⟨by rw [hM0 0]; exact hCSR.off_zero,
        fun v ↦ by rw [hM0 _, hM0 _]; exact hCSR.off_succ v,
        by rw [hM0 _]; exact hCSR.total_lt, hCSR.n_lt,
        fun v j a b ↦ by rw [hM0] at a b; rw [hM1 j]; exact hCSR.adj_mem v j a b,
        fun v j₁ j₂ a b c d e ↦ by
          rw [hM0] at a b c d; rw [hM1 j₁, hM1 j₂] at e; exact hCSR.adj_nodup v j₁ j₂ a b c d e⟩
    have hLHS : ∑ j ∈ Finset.range (2 * m_r), f j =
        ∑ j ∈ Finset.range (2 * H.edgeFinset.card),
          (if h : s6.mem (s6.arrEnv 4) j < n_r ∧ s6.mem (s6.arrEnv 1) j < n_r then
            (if misEdgeLt H ⟨s6.mem (s6.arrEnv 4) j, h.1⟩ ⟨s6.mem (s6.arrEnv 1) j, h.2⟩ ∧
                ⟨s6.mem (s6.arrEnv 4) j, h.1⟩ ∈ misBucketS H k then (1 : ℕ) else 0)
           else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm := Finset.mem_range.mp hj
      rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hjm)).exists with ⟨v, hv1, hv2⟩
      have hM1 : s6.mem (s6.arrEnv 1) j = s.mem (s.arrEnv 1) j := by
        rw [hs6A1]; exact hs6Pres0 _ j hFresh1
      have ho := hs6Own v j hv1 hv2
      have huLt := (hCSR.adj_mem v j hv1 hv2).1
      rw [hf v j hv1 hv2]
      simp only [ho, hM1, v.isLt, huLt, and_self, ↓reduceDIte, Fin.eta, mem_misBucketS, pow_succ']
      by_cases h1 : misEdgeLt H v ⟨s.mem (s.arrEnv 1) j, huLt⟩ <;>
        by_cases h2 : 2 ^ k ≤ H.degree v <;> by_cases h3 : H.degree v < 2 * 2 ^ k <;>
        simp [h1, h2, h3, show (H.degree v < 2 ^ k ↔ ¬ 2 ^ k ≤ H.degree v) by omega]
    rw [hLHS, hCSR6.sum_all_slots_eq (own := s6.arrEnv 4)
      (f := fun v u ↦ if misEdgeLt H v u ∧ v ∈ misBucketS H k then (1 : ℕ) else 0)
      (fun v j h1 h2 ↦ by
      have hM0 : ∀ i, s6.mem (s6.arrEnv 0) i = s.mem (s.arrEnv 0) i := fun i ↦ by
        rw [hs6A0]; exact hs6Pres0 _ i hFresh0
      rw [hM0] at h1 h2; exact hs6Own v j h1 h2)]
    simp only [misBucketSEdges_eq_sum, misInDeg_eq_sum]
    have hSwap : ∑ w : Fin n_r, ∑ v ∈ misBucketS H k, (if misEdgeLt H v w then (1 : ℕ) else 0) =
        ∑ v : Fin n_r, ∑ w : Fin n_r,
          if misEdgeLt H v w ∧ v ∈ misBucketS H k then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
      rw [show misBucketS H k = Finset.univ.filter (fun v ↦ v ∈ misBucketS H k) by ext; simp,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ misBucketS H k
      · simp [hv]
      · simp [hv]
    rw [hSwap]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hEqSet : Finset.univ.filter (fun u : Fin n_r ↦ H.Adj v u) = H.neighborFinset v := by
      ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [← hEqSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hadj : H.Adj v u
    · simp [hadj]
    · have hNot : ¬ misEdgeLt H v u := fun h ↦ hadj h.1
      simp [hadj, hNot]
  -- Loop invariant for `k = 0..K`
  let Inv : ℕ → PRAMState → Prop := fun k st ↦
    st.scope = s.scope ∧ s6.nextArr ≤ st.nextArr ∧
    st.env 0 = n_r ∧ st.env 1 = 2 * m_r ∧ st.env 3 = K ∧
    st.env 5 = 2 ^ k ∧ st.env 7 = 2 ^ (st.env 6) ∧
    (k = 0 → st.env 6 = 0 ∧ st.env 8 = 0) ∧
    (0 < k → st.env 6 < k ∧ st.env 8 = misBucketSEdges H (st.env 6) ∧
      ∀ k' < k, misBucketSEdges H k' ≤ st.env 8) ∧
    (∀ r ∈ [0, 1, 4, 5, 6, 7], st.arrEnv r = s6.arrEnv r) ∧
    (∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → st.mem aid j = s6.mem aid j)
  have hInv0 : Inv 0 s4 := by
    refine ⟨hs6Sc, le_refl _, by simp [s4, s3, s2, s1, hs6E0],
      by simp [s4, s3, s2, s1, hs6E1, m_r],
      by simp [s4, s3, s2, s1, hs6E3, K],
      by simp [s4, s3, s2, s1],
      by simp [s4, s3, s2, s1],
      fun _ ↦ ⟨by simp [s4, s3, s2, s1], by simp [s4]⟩,
      fun h ↦ absurd h (by omega), fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  let Wstep : ℕ := 900 * (n_r + 2 * m_r + 2)
  let Dstep : ℕ := 450 * (K + 1)
  have hClog2m : Nat.clog 2 (2 * m_r) ≤ 2 * K := by
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    have h2mLe : 2 * m_r ≤ n_r * n_r := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
      calc ∑ v : Fin n_r, H.degree v ≤ ∑ _v : Fin n_r, n_r :=
            Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using H.degree_lt_card_verts v)
        _ = n_r * n_r := by simp
    have hNLe : n_r + 2 ≤ 2 ^ K := Nat.le_pow_clog (by omega) (n_r + 2)
    calc 2 * m_r ≤ n_r * n_r := h2mLe
      _ ≤ (n_r + 2) * (n_r + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul hNLe hNLe
      _ = 2 ^ (2 * K) := by rw [← pow_add, two_mul]
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 9) (countExpr := .reg 3)
      (body :=
        .seq (.allocFill 8 15 (.reg 1)
            (.mul (.load 6 (.reg 15)) (exprInPow2Range (.load 5 (.load 4 (.reg 15))) (.reg 5)))) <|
        .seq (.call [.reg 1] [8] [10] [9] prefixSumProg) <|
        .seq (.ifNz (.lt (.reg 8) (.reg 10))
          (.seq (.setReg 6 (.reg 9)) (.seq (.setReg 7 (.reg 5)) (.setReg 8 (.reg 10)))) .skip) <|
        .setReg 5 (.mul (.const 2) (.reg 5)))
      (s := s4) (WExpr.fits_reg (by simp [s4, s3, s2, s1, hs6E3]; omega))
      Inv (fun _ ↦ Wstep) (fun _ ↦ Dstep) (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun k hk st hI ↦ by
        have hkK : k < K := by simpa [s4, s3, s2, s1, hs6E3] using hk
        rcases hI with ⟨hSc, hNx, hE0, hE1, hE3, hE5, hE7, hZero, hPos, hArr, hPres⟩
        have hPowLe : 2 * 2 ^ k ≤ 2 ^ K := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
        let st0 := st.setReg 9 k
        have hst0E : st0.env 0 = n_r ∧ st0.env 1 = 2 * m_r ∧ st0.env 3 = K ∧
            st0.env 5 = 2 ^ k ∧ st0.env 6 = st.env 6 ∧ st0.env 7 = 2 ^ (st.env 6) ∧
            st0.env 8 = st.env 8 ∧ st0.env 9 = k := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [st0, hE0, hE1, hE3, hE5, hE7]
        have hst0Pres : ∀ r ∈ [4, 5, 6], ∀ j, st0.mem (st0.arrEnv r) j = s6.mem (s6.arrEnv r) j :=
          fun r hr j ↦ by
            have hr' : r ∈ [0, 1, 4, 5, 6, 7] := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
            change st.mem (st.arrEnv r) j = _
            rw [hArr r hr']; exact hPres _ j (hs6NA r hr')
        -- Substep a: `allocFill 8` (`flag`)
        rcases allocFill_step (mode := .crew) (w := w) (arrReg := 8) (var := 15)
          (countExpr := .reg 1)
            (valExpr := .mul (.load 6 (.reg 15))
              (exprInPow2Range (.load 5 (.load 4 (.reg 15))) (.reg 5))) (s := st0)
            (WExpr.fits_reg (by rw [hst0E.2.1]; omega))
            (fun j hj ↦ by
              have hjm : j < 2 * m_r := by simpa [hst0E.2.1] using hj
              rcases (hCSR.existsUnique_owner (hEnd.symm ▸ hjm)).exists with ⟨v, hv1, hv2⟩
              have hDv : H.degree v < n_r := by simpa using H.degree_lt_card_verts v
              have hF4 : (WExpr.load 4 (.reg 15)).Fits w st0.mem st0.arrEnv
                  (Function.update st0.env 15 j) :=
                WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                  (by simp only [WExpr.eval_reg, Function.update_self, hst0Pres 4 (by decide),
                      hs6Own v j hv1 hv2]; have := v.isLt; omega)
              have hF5 : (WExpr.load 5 (.load 4 (.reg 15))).Fits w st0.mem st0.arrEnv
                  (Function.update st0.env 15 j) :=
                WExpr.fits_load hF4
                  (by simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                      hst0Pres 4 (by decide), hst0Pres 5 (by decide), hs6Own v j hv1 hv2,
                      hs6Deg v]; omega)
              have hF6 : (WExpr.load 6 (.reg 15)).Fits w st0.mem st0.arrEnv
                  (Function.update st0.env 15 j) :=
                WExpr.fits_load (WExpr.fits_reg (by simp; omega))
                  (by simp only [WExpr.eval_reg, Function.update_self, hst0Pres 6 (by decide),
                      hs6Ori v j hv1 hv2]; split_ifs <;> omega)
              have hFr5 : (WExpr.reg 5).Fits w st0.mem st0.arrEnv (Function.update st0.env 15 j) :=
                WExpr.fits_reg (by simp [hst0E.2.2.2.1]; omega)
              have hFR : (exprInPow2Range (.load 5 (.load 4 (.reg 15))) (.reg 5)).Fits w
                  st0.mem st0.arrEnv (Function.update st0.env 15 j) :=
                exprInPow2Range_fits hw hF5 hFr5 (by simp [hst0E.2.2.2.1]; omega)
              exact ⟨by omega, WExpr.fits_mul hF6 hFR
                (by have hRLe := exprInPow2Range_eval_le_one w st0.mem st0.arrEnv
                      (Function.update st0.env 15 j) (.load 5 (.load 4 (.reg 15))) (.reg 5)
                    have h6Le : (WExpr.load 6 (.reg 15)).eval w st0.mem st0.arrEnv
                        (Function.update st0.env 15 j) ≤ 1 := by
                      simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self,
                        hst0Pres 6 (by decide), hs6Ori v j hv1 hv2]; split_ifs <;> omega
                    have hP := Nat.mul_le_mul h6Le hRLe
                    have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
                    omega)⟩) with
          ⟨st1, hEa, hst1Sc, hst1Nx, hst1A8, hst1AOth, hst1E, hst1W, hst1O, _, _⟩
        have hst1Pres0 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid →
            st1.mem aid j = s6.mem aid j :=
          fun aid j hNA ↦
            (hst1O aid j (AllocUnder.ne_of_not
              (fun hA ↦ by
                change AllocUnder st.scope st.nextArr aid at hA
                rw [hSc, ← hs6Sc] at hA; exact hNA (AllocUnder.mono hNx hA))
              (AllocUnder.self _ _))).trans (hPres aid j hNA)
        -- Substep b: `call prefixSumProg` on `flag` → `reg 10 = misBucketSEdges H k`
        let scB : PRAMState :=
          { mem := st1.mem
            env := fun r ↦ ([WExpr.reg 1].map (WExpr.eval w st1.mem st1.arrEnv st1.env)).getD r 0
            arrEnv := fun r ↦ st1.arrEnv ([8].getD r 0)
            scope := st1.nextArr :: st1.scope
            nextArr := 0 }
        have hscB_0 : scB.env 0 = 2 * m_r := by simp [scB, hst1E, hst0E.2.1]
        have hSumFlag : ∑ j ∈ Finset.range (2 * m_r), scB.mem (scB.arrEnv 0) j =
            misBucketSEdges H k := by
          refine hSumK k _ fun v j h1 h2 ↦ ?_
          have hjLt : j < 2 * m_r := lt_of_lt_of_le h2
            (hEnd ▸ hCSR.off_mono (Nat.succ_le_of_lt v.isLt) (le_refl n_r))
          change st1.mem (st1.arrEnv 8) j = _
          rw [hst1A8, hst1W j (by rw [WExpr.eval_reg, hst0E.2.1]; exact hjLt)]
          simp only [exprInPow2Range, WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load,
              WExpr.eval_binop, WordBinOp.eval_mul, WordBinOp.eval_sub, WordBinOp.eval_lt,
              Function.update_self, Function.update_of_ne (by decide : (5 : ℕ) ≠ 15), hst0E.2.2.2.1,
              hst0Pres 4 (by decide), hst0Pres 5 (by decide), hst0Pres 6 (by decide),
              hs6Own v j h1 h2, hs6Deg v, hs6Ori v j h1 h2]
        have hCntLe : misBucketSEdges H k ≤ m_r := by
          change misBucketSEdges H k ≤ H.edgeFinset.card
          rw [← sum_card_misEdgeLt_eq_edges H]
          refine Finset.sum_le_sum fun w _ ↦ Finset.card_le_card fun v hv ↦ ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
        rcases eval_prefixSumProg (w := w) (s := scB) hw (by rw [hscB_0]; omega)
            (by rw [hscB_0, hSumFlag]; omega) with
          ⟨sbB, WB, DB, _, _, hEbB, _, _, _, hTbB, _, hsbB_E0, _, hWB, hDB⟩
        have hCallB := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 1]) (arrArgs := [8])
          (retRegs := [10]) (retArrs := [9]) (body := prefixSumProg) (s := st1)
          (fun e he ↦ by
            simp only [List.mem_singleton] at he; subst he
            exact WExpr.fits_reg (by rw [hst1E, hst0E.2.1]; omega)) hEbB
        set st2 : PRAMState :=
          { st1 with
            mem := sbB.mem
            env := writeRegs st1.env [10] ((List.range 1).map sbB.env)
            arrEnv := writeRegs st1.arrEnv [9] ((List.range 1).map sbB.arrEnv)
            nextArr := st1.nextArr + 1 }
        have hst2Pres0 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid →
            st2.mem aid j = s6.mem aid j :=
          fun aid j hNA ↦
            (Eval.mem_eq_of_not_writes hEbB fun hT ↦ by
              have h1 := AllocUnder.of_child (hTbB aid j hT)
              rw [hst1Sc] at h1
              change AllocUnder st.scope st1.nextArr aid at h1
              rw [hSc, ← hs6Sc] at h1
              exact hNA (AllocUnder.mono (by rw [hst1Nx]; change s6.nextArr ≤ st.nextArr + 1; omega)
                h1)).trans (hst1Pres0 aid j hNA)
        have hst2E10 : st2.env 10 = misBucketSEdges H k := by
          simp only [st2, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
              List.map_nil, Function.update_self]
          rw [hsbB_E0, hscB_0, hSumFlag]
        have hst2E8 : st2.env 8 = st.env 8 := by
          simp [st2, List.range_one, hst1E, hst0E.2.2.2.2.2.2.1]
        have hst2E5 : st2.env 5 = 2 ^ k := by
          simp [st2, List.range_one, hst1E, hst0E.2.2.2.1]
        have hst2E6 : st2.env 6 = st.env 6 := by
          simp [st2, List.range_one, hst1E, hst0E.2.2.2.2.1]
        have hst2E7 : st2.env 7 = 2 ^ (st.env 6) := by
          simp [st2, List.range_one, hst1E, hst0E.2.2.2.2.2.1]
        have hst2E9 : st2.env 9 = k := by
          simp [st2, List.range_one, hst1E, hst0E.2.2.2.2.2.2.2]
        have hst2E8Le : st.env 8 ≤ m_r := by
          cases k with
          | zero => rw [(hZero rfl).2]; omega
          | succ k' =>
            have ⟨_, hEq8, _⟩ := hPos (by omega)
            change st.env 8 ≤ H.edgeFinset.card
            rw [hEq8, ← sum_card_misEdgeLt_eq_edges H]
            refine Finset.sum_le_sum fun w _ ↦ Finset.card_le_card fun v hv ↦ ?_
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
        -- Substep c: `ifNz (lt (reg 8) (reg 10))` updating `(bestK, bestD, bestCntS)`
        have hCondFit : (WExpr.lt (.reg 8) (.reg 10)).Fits w st2.mem st2.arrEnv st2.env :=
          WExpr.fits_lt (by omega) (WExpr.fits_reg (by rw [hst2E8]; omega))
            (WExpr.fits_reg (by rw [hst2E10]; omega))
        have hStepC : ∃ st3 WC DC RC TC,
            Eval .crew w (.ifNz (.lt (.reg 8) (.reg 10))
              (.seq (.setReg 6 (.reg 9)) (.seq (.setReg 7 (.reg 5)) (.setReg 8 (.reg 10)))) .skip)
              st2 st3 WC DC RC TC ∧
            st3.mem = st2.mem ∧ st3.arrEnv = st2.arrEnv ∧
            st3.scope = st2.scope ∧ st3.nextArr = st2.nextArr ∧
            st3.env 0 = n_r ∧ st3.env 1 = 2 * m_r ∧ st3.env 3 = K ∧ st3.env 5 = 2 ^ k ∧
            st3.env 7 = 2 ^ (st3.env 6) ∧
            st3.env 6 < k + 1 ∧ st3.env 8 = misBucketSEdges H (st3.env 6) ∧
            (∀ k' < k + 1, misBucketSEdges H k' ≤ st3.env 8) ∧
            WC ≤ 20 ∧ DC ≤ 20 := by
          by_cases hLt : st.env 8 < misBucketSEdges H k
          · let sa := st2.setReg 6 k
            have hA : Eval .crew w (.setReg 6 (.reg 9)) st2 sa 1 1 _ _ :=
              Eval.setReg_eq (WExpr.fits_reg (by rw [hst2E9]; omega))
                (by simp [hst2E9]) (by funext r; rfl)
            let sb := sa.setReg 7 (2 ^ k)
            have hB : Eval .crew w (.setReg 7 (.reg 5)) sa sb 1 1 _ _ :=
              Eval.setReg_eq (WExpr.fits_reg (by simp [sa, hst2E5]; omega))
                (by simp [sa, hst2E5]) (by funext r; rfl)
            let sc := sb.setReg 8 (misBucketSEdges H k)
            have hC : Eval .crew w (.setReg 8 (.reg 10)) sb sc 1 1 _ _ :=
              Eval.setReg_eq (WExpr.fits_reg (by simp [sb, sa, hst2E10]; omega))
                (by simp [sb, sa, hst2E10]) (by funext r; rfl)
            have hIf := Eval.ifNz_true (pElse := .skip) hCondFit
              (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, hst2E8, hst2E10,
                  hLt, ↓reduceIte]
                  omega) (Eval.seq hA (Eval.seq hB hC))
            refine ⟨sc, _, _, _, _, hIf, rfl, rfl, rfl, rfl,
              by simp [sc, sb, sa, st2, List.range_one, hst1E, hst0E.1],
              by simp [sc, sb, sa, st2, List.range_one, hst1E, hst0E.2.1],
              by simp [sc, sb, sa, st2, List.range_one, hst1E, hst0E.2.2.1],
              by simp [sc, sb, sa, hst2E5],
              by simp [sc, sb, sa],
              by simp [sc, sb, sa],
              by simp [sc, sb, sa],
              fun k' hk' ↦ by
                simp only [sc, sb, sa, PRAMState.setReg_env, Function.update_self]
                by_cases heq : k' = k
                · subst heq; exact le_refl _
                · have hk'Lt : k' < k := by omega
                  have hLe := (hPos (by omega)).2.2 k' hk'Lt
                  omega,
              by simp, by simp⟩
          · have hIf := Eval.ifNz_false (mode := .crew) (pThen := .seq (.setReg 6 (.reg 9))
                (.seq (.setReg 7 (.reg 5)) (.setReg 8 (.reg 10)))) (pElse := .skip) hCondFit
              (by simp only [WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_lt, hst2E8, hst2E10,
                  hLt, ↓reduceIte])
              (Eval.skip (mode := .crew) (w := w) st2)
            refine ⟨st2, _, _, _, _, hIf, rfl, rfl, rfl, rfl,
              by simp [st2, List.range_one, hst1E, hst0E.1],
              by simp [st2, List.range_one, hst1E, hst0E.2.1],
              by simp [st2, List.range_one, hst1E, hst0E.2.2.1],
              hst2E5, by rw [hst2E6, hst2E7], ?_, ?_, ?_,
              by simp, by simp⟩
            · rw [hst2E6]
              cases k with
              | zero => rw [(hZero rfl).1]; omega
              | succ k' => have := (hPos (by omega)).1; omega
            · rw [hst2E6, hst2E8]
              cases k with
              | zero =>
                rcases hZero rfl with ⟨h6, h8⟩
                rw [h8] at hLt ⊢; rw [h6]; omega
              | succ k' => exact (hPos (by omega)).2.1
            · intro k' hk'
              rw [hst2E8]
              by_cases heq : k' = k
              · subst heq; omega
              · exact (hPos (by omega)).2.2 k' (by omega)
        rcases hStepC with ⟨st3, WC, DC, _, _, hEc, hM3, hA3, hSc3, hNx3, h3E0, h3E1, h3E3,
          h3E5, h3E7, h3Klt, h3E8, h3Max, hWC, hDC⟩
        -- Substep d: `reg 5 := 2 * reg 5`
        let st4 := st3.setReg 5 (2 ^ (k + 1))
        have hEd : Eval .crew w (.setReg 5 (.mul (.const 2) (.reg 5))) st3 st4 3 3 _ _ :=
          Eval.setReg_eq
            (WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
              (WExpr.fits_reg (by rw [h3E5]; omega)) (by simp [h3E5]; omega))
            (by simp [h3E5, pow_succ']) (by funext r; rfl)
        refine ⟨by omega, st4, _, _, _, _, Eval.seq hEa (Eval.seq hCallB (Eval.seq hEc hEd)),
          ⟨hSc3.trans (hst1Sc.trans hSc),
           by change s6.nextArr ≤ st3.nextArr; rw [hNx3]
              change s6.nextArr ≤ st1.nextArr + 1; rw [hst1Nx]
              change s6.nextArr ≤ st.nextArr + 1 + 1; omega,
           by simp [st4, h3E0], by simp [st4, h3E1],
           by simp [st4, h3E3], by simp [st4],
           by simp [st4, h3E7], fun h ↦ absurd h (by omega),
           fun _ ↦ ⟨by simp [st4, h3Klt], by simp [st4, h3E8],
             fun k' hk' ↦ by
               simp only [st4, PRAMState.setReg_env,
                   Function.update_of_ne (by decide : (8 : ℕ) ≠ 5)]
               exact h3Max k' hk'⟩,
           fun r hr ↦ by
             have hne8 : r ≠ 8 := by
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
             have hne9 : r ≠ 9 := by
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
             change st3.arrEnv r = _; rw [hA3]
             simp only [st2, writeRegs_cons, writeRegs_nil_left, List.range_one, List.map_cons,
                 List.map_nil, Function.update_of_ne hne9]
             rw [hst1AOth r hne8]; exact hArr r hr,
           fun aid j hNA ↦ by change st3.mem aid j = _; rw [hM3]; exact hst2Pres0 aid j hNA⟩,
          by rw [hscB_0] at hWB
             have hL0 : (WExpr.reg 1).eval w st0.mem st0.arrEnv st0.env = 2 * m_r := hst0E.2.1
             rw [hL0]
             simp only [Wstep, exprInPow2Range, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
                 WExpr.cost_binop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
             have hMm : max 1 (2 * m_r) ≤ 2 * m_r + 1 := max_le (by omega) (by omega)
             omega,
          by rw [hscB_0] at hDB
             simp only [Dstep, exprInPow2Range, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
                 WExpr.cost_binop, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
             omega,
          fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩) with
    ⟨s5, Wl, Dl, _, _, hLoop, hInvF, hWl, hDl, _, _⟩
  have hCntEq : WExpr.eval w s4.mem s4.arrEnv s4.env (.reg 3) = K := by
    simp [s4, s3, s2, s1, hs6E3, K]
  rw [hCntEq] at hInvF hWl hDl
  rcases hInvF with ⟨hs5Sc, hs5Nx, hs5E0, hs5E1, hs5E3, _, hs5E7, _, hs5Pos, hs5Arr, hs5Pres⟩
  rcases hs5Pos hKpos with ⟨hkStarLt, hEq8, hkMax⟩
  set kStar := s5.env 6
  have hkMax' : ∀ k < K, misBucketSEdges H k ≤ misBucketSEdges H kStar := fun k hk ↦
    hEq8 ▸ hkMax k hk
  have hPowStar : 2 * 2 ^ kStar ≤ 2 ^ K := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
  -- Final step: `allocFill 8` (`inS[v] = (2^kStar ≤ deg[v] < 2 * 2^kStar)`)
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 8) (var := 15) (countExpr := .reg 0)
      (valExpr := exprInPow2Range (.load 5 (.reg 15)) (.reg 7)) (s := s5)
      (WExpr.fits_reg (by rw [hs5E0]; omega))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs5E0] using hv
        have hDv : H.degree ⟨v, hvn⟩ < n_r := by simpa using H.degree_lt_card_verts ⟨v, hvn⟩
        have hM5 : s5.mem (s5.arrEnv 5) v = H.degree ⟨v, hvn⟩ := by
          rw [hs5Arr 5 (by decide), hs5Pres _ v (hs6NA 5 (by decide))]; exact hs6Deg ⟨v, hvn⟩
        have hF5 : (WExpr.load 5 (.reg 15)).Fits w s5.mem s5.arrEnv (Function.update s5.env 15 v) :=
          WExpr.fits_load (WExpr.fits_reg (by simp; omega))
            (by simp only [WExpr.eval_reg, Function.update_self, hM5]; omega)
        have hFr7 : (WExpr.reg 7).Fits w s5.mem s5.arrEnv (Function.update s5.env 15 v) :=
          WExpr.fits_reg (by simp [hs5E7]; omega)
        exact ⟨by omega, exprInPow2Range_fits hw hF5 hFr7 (by simp [hs5E7]; omega)⟩)
      with ⟨sF, hEfin, hsFSc, hsFNx, hsFA8, hsFAOth, hsFE, hsFW, hsFO, _, _⟩
  have hsFPres : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → sF.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦
      (hsFO aid j (AllocUnder.ne_of_not
        (fun hA ↦ hNA (by rw [hs5Sc] at hA; exact hs6Sc ▸ AllocUnder.mono hs5Nx hA))
        (AllocUnder.self _ _))).trans (hs5Pres aid j hNA)
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISFindKProg s6 sF _ _ R T :=
    ⟨_, _, Eval.seq hE1 (Eval.seq hE2 (Eval.seq hE3 (Eval.seq hE4 (Eval.seq hLoop hEfin))))⟩
  refine ⟨sF, _, _, Rall, Tall, kStar, hAll, hsFSc.trans hs5Sc, by omega,
    by rw [hsFE, hs5E0], by rw [hsFE, hs5E1], by rw [hsFE, hs5E3],
    by rw [hsFE], by rw [hsFE, hs5E7], hkStarLt, hkMax',
    fun r hr ↦ by
      have hne8 : r ≠ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega
      rw [hsFAOth r hne8, hs5Arr r hr],
    by rw [hsFA8, hs5Sc, hs6Sc]; exact AllocUnder.mono hs5Nx (AllocUnder.self _ _),
    fun r hr ↦ by
      rw [hsFSc, hs5Sc, hsFNx]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hsFAOth 0 (by omega), hs5Arr 0 (by decide)]
        exact fun hA ↦ hs6NA 0 (by decide) (hs6Sc ▸ AllocUnder.mono (by omega) hA)
      · rw [hsFAOth 1 (by omega), hs5Arr 1 (by decide)]
        exact fun hA ↦ hs6NA 1 (by decide) (hs6Sc ▸ AllocUnder.mono (by omega) hA)
      · rw [hsFAOth 4 (by omega), hs5Arr 4 (by decide)]
        exact fun hA ↦ hs6NA 4 (by decide) (hs6Sc ▸ AllocUnder.mono (by omega) hA)
      · rw [hsFAOth 5 (by omega), hs5Arr 5 (by decide)]
        exact fun hA ↦ hs6NA 5 (by decide) (hs6Sc ▸ AllocUnder.mono (by omega) hA)
      · rw [hsFAOth 6 (by omega), hs5Arr 6 (by decide)]
        exact fun hA ↦ hs6NA 6 (by decide) (hs6Sc ▸ AllocUnder.mono (by omega) hA)
      · rw [hsFAOth 7 (by omega), hs5Arr 7 (by decide)]
        exact fun hA ↦ hs6NA 7 (by decide) (hs6Sc ▸ AllocUnder.mono (by omega) hA)
      · rw [hsFA8, hs5Sc]; exact not_allocUnder_cons_of_lt (by omega),
    hsFPres,
    fun v ↦ by
      rw [hsFA8, hsFW v.1 (by rw [WExpr.eval_reg, hs5E0]; exact v.isLt)]
      have hM5 : s5.mem (s5.arrEnv 5) v.1 = H.degree v := by
        rw [hs5Arr 5 (by decide), hs5Pres _ v.1 (hs6NA 5 (by decide))]; exact hs6Deg v
      simp only [exprInPow2Range_eval, WExpr.eval_load, WExpr.eval_reg, Function.update_self,
          Function.update_of_ne (by decide : (7 : ℕ) ≠ 15), hM5, hs5E7, mem_misBucketS, pow_succ'],
    ?_, ?_⟩
  · have hSumW : ∑ _i ∈ Finset.range K, Wstep = K * Wstep := by simp
    rw [hSumW] at hWl
    have hL5 : (WExpr.reg 0).eval w s5.mem s5.arrEnv s5.env = n_r := hs5E0
    rw [hL5]
    simp only [exprInPow2Range, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
        WExpr.cost_binop] at hWl ⊢
    have hMn : max 1 n_r ≤ n_r + 2 * m_r + 2 := max_le (by omega) (by omega)
    have hKLe : K * Wstep ≤ 900 * ((n_r + 2 * m_r + 2) * (K + 1)) := by
      have : K * Wstep = 900 * ((n_r + 2 * m_r + 2) * K) := by simp only [Wstep]; ring
      rw [this]; exact Nat.mul_le_mul_left 900 (Nat.mul_le_mul_left _ (by omega))
    have hBase : n_r + 2 * m_r + 2 ≤ (n_r + 2 * m_r + 2) * (K + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hKL : K ≤ (n_r + 2 * m_r + 2) * (K + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    have hEq : 1000 * (n_r + 2 * m_r + 2) * (K + 1) =
        1000 * ((n_r + 2 * m_r + 2) * (K + 1)) := by ring
    omega
  · have hSumD : ∑ _i ∈ Finset.range K, Dstep = K * Dstep := by simp
    rw [hSumD] at hDl
    simp only [exprInPow2Range, WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load,
        WExpr.cost_binop] at hDl ⊢
    have hKD : K * Dstep ≤ 450 * (K + 1) ^ 2 := by
      have : K * Dstep = 450 * (K * (K + 1)) := by simp only [Dstep]; ring
      rw [this, sq]; exact Nat.mul_le_mul_left 450 (Nat.mul_le_mul_right (K + 1) (by omega))
    have hKL : K ≤ (K + 1) ^ 2 := by nlinarith
    omega


end Papers.arxiv_2608_08296
