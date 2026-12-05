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

public import Papers.arxiv_2608_08296.LubyColoringBitRound
public import Papers.arxiv_2608_08296.LubyColoringExtract
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Setup Phase for Single Coloring Round of Luby `(deg + 1)`-List Coloring

This module provides the polynomial word-width parameter lemma `lubyRound_param_bounds` and the
setup phase `lubyColorRoundSetupProg` (Steps 1–10: undirected edge extraction, `ceilLog2Prog`
parameter computation, and initial palette-slice allocation) for `lubyColorRoundProg`.

## Main definitions

- `lubyColorRoundSetupProg`: setup subprogram computing `(m_r, B, 2^B, bsSteps, t, 2^t, S)` and
  allocating `(edgeU, edgeV, owner, lo, hi, pref)`.

## Main results

- `lubyRound_param_bounds`: polynomial word-width bounds for all intermediate parameters.
- `eval_lubyColorRoundSetupProg`: exact CREW PRAM specification of `lubyColorRoundSetupProg`.
-/

public section

namespace Papers.arxiv_2608_08296

private theorem two_pow_four_mul_ge (x : ℕ) (hx : 2 ≤ x) : 64 * x * x ≤ 2 ^ (4 * x) := by
  induction x with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; norm_num
    · have hk2 : 2 ≤ k := by omega
      specialize ih hk2
      have h1 : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by
        rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add]; ring
      have h2 : 64 * (k + 1) * (k + 1) ≤ 16 * (64 * k * k) := by nlinarith
      have h3 : 16 * (64 * k * k) ≤ 16 * 2 ^ (4 * k) := Nat.mul_le_mul_left 16 ih
      omega

/-- Elementary polynomial word-width bounds for all parameters of `lubyColorRoundProg`. -/
theorem lubyRound_param_bounds {n_r m_r colorBound w : ℕ}
    (hCBpos : 1 ≤ colorBound)
    (h2mLe : 2 * m_r ≤ n_r * n_r)
    (hWord : 12000000 * (n_r + colorBound + 2) ^ 7 < 2 ^ w) :
    let B := Nat.clog 2 (colorBound + 1)
    let bsSteps := Nat.clog 2 (n_r + 2)
    let t := Nat.clog 2 (64 * (n_r + 1) * (B + 1))
    let S := 32 * (n_r + 1) * (B + 1) * (t + 1)
    let totalPal := n_r + 2 * m_r
    1 ≤ B ∧ 1 ≤ t ∧ 1 ≤ S ∧
    B ≤ colorBound + 1 ∧ bsSteps ≤ n_r + 2 ∧
    8 * (n_r + totalPal + bsSteps + 2 ^ B + 2) < 2 ^ w ∧
    16 * (n_r + m_r + 2) < 2 ^ w ∧
    4 * (m_r + 1) * (2 * S + 1) < 2 ^ w ∧
    4 * 2 ^ t * 2 ^ t * (S + 1) < 2 ^ w ∧
    2 ^ t * (totalPal + 1) < 2 ^ w ∧
    4 * (colorBound + totalPal + S + t + 2) < 2 ^ w := by
  intro B bsSteps t S totalPal
  set x := n_r + colorBound + 2
  have hx2 : 2 ≤ x := by omega
  have hBpos : 1 ≤ B := Nat.clog_pos (by omega) (by omega)
  have hArgPos : 2 ≤ 64 * (n_r + 1) * (B + 1) := by
    have h1 : 1 ≤ (n_r + 1) * (B + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h2 : 64 * 1 ≤ 64 * ((n_r + 1) * (B + 1)) := Nat.mul_le_mul_left 64 h1
    have h3 : 64 * (n_r + 1) * (B + 1) = 64 * ((n_r + 1) * (B + 1)) := by ring
    omega
  have htpos : 1 ≤ t := Nat.clog_pos (by omega) (by omega)
  have hSpos : 1 ≤ S := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _))
    (Nat.succ_pos _)) (Nat.succ_pos _)
  have hBLe : B ≤ colorBound + 1 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt (Nat.lt_pow_self (by omega)))
  have hbsLe : bsSteps ≤ n_r + 2 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt (Nat.lt_pow_self (by omega)))
  have h2BLt : 2 ^ B < 2 * (colorBound + 1) := pow_clog_lt_two_mul (by omega)
  have hArgLe : 64 * (n_r + 1) * (B + 1) ≤ 64 * x * x := by
    have h1 : (n_r + 1) * (B + 1) ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
    calc 64 * (n_r + 1) * (B + 1) = 64 * ((n_r + 1) * (B + 1)) := by ring
      _ ≤ 64 * (x * x) := Nat.mul_le_mul_left 64 h1
      _ = 64 * x * x := by ring
  have htLe : t ≤ 4 * x :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr (le_trans hArgLe (two_pow_four_mul_ge x hx2))
  have h2tLt : 2 ^ t ≤ 128 * x ^ 2 := by
    have hlt : 2 ^ t < 2 * (64 * (n_r + 1) * (B + 1)) :=
      pow_clog_lt_two_mul (k := 64 * (n_r + 1) * (B + 1)) (by omega)
    have h2 : 2 * (64 * (n_r + 1) * (B + 1)) ≤ 2 * (64 * x * x) := Nat.mul_le_mul_left 2 hArgLe
    have h3 : 2 * (64 * x * x) = 128 * x ^ 2 := by ring
    omega
  have hSLe : S ≤ 160 * x ^ 3 := by
    have h1 : (n_r + 1) * (B + 1) ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
    have h2 : t + 1 ≤ 5 * x := by omega
    calc S = 32 * ((n_r + 1) * (B + 1)) * (t + 1) := by ring
      _ ≤ 32 * (x * x) * (5 * x) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 32 h1) h2
      _ = 160 * x ^ 3 := by ring
  have hX2 : x * x = x ^ 2 := by ring
  have h2mLeX : 2 * m_r ≤ x ^ 2 := by
    rw [← hX2]; exact le_trans h2mLe (Nat.mul_le_mul (by omega) (by omega))
  have hxPow : x ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 3 ∧ x ^ 3 ≤ x ^ 4 ∧ x ^ 4 ≤ x ^ 5 ∧ x ^ 5 ≤ x ^ 7 := by
    have hx1 : 1 ≤ x := by omega
    refine ⟨by simpa using Nat.pow_le_pow_right hx1 (show 1 ≤ 2 by omega),
      Nat.pow_le_pow_right hx1 (by omega), Nat.pow_le_pow_right hx1 (by omega),
      Nat.pow_le_pow_right hx1 (by omega), Nat.pow_le_pow_right hx1 (by omega)⟩
  have hPalLe : totalPal ≤ 2 * x ^ 2 := by omega
  have hX7 : 12000000 * x ^ 7 < 2 ^ w := hWord
  refine ⟨hBpos, htpos, hSpos, hBLe, hbsLe, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : n_r + totalPal + bsSteps + 2 ^ B + 2 ≤ 8 * x ^ 2 := by omega
    have h2 : 8 * (n_r + totalPal + bsSteps + 2 ^ B + 2) ≤ 64 * x ^ 2 := by omega
    have h3 : 64 * x ^ 2 ≤ 12000000 * x ^ 7 :=
      Nat.mul_le_mul (by omega) (le_trans hxPow.2.1 (le_trans hxPow.2.2.1
        (le_trans hxPow.2.2.2.1 hxPow.2.2.2.2)))
    omega
  · have h1 : 16 * (n_r + m_r + 2) ≤ 48 * x ^ 2 := by omega
    have h2 : 48 * x ^ 2 ≤ 12000000 * x ^ 7 :=
      Nat.mul_le_mul (by omega) (le_trans hxPow.2.1 (le_trans hxPow.2.2.1
        (le_trans hxPow.2.2.2.1 hxPow.2.2.2.2)))
    omega
  · have h1 : m_r + 1 ≤ x ^ 2 := by omega
    have h2 : 2 * S + 1 ≤ 321 * x ^ 3 := by omega
    have h3 : 4 * (m_r + 1) * (2 * S + 1) ≤ 4 * x ^ 2 * (321 * x ^ 3) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2
    have h4 : 4 * x ^ 2 * (321 * x ^ 3) = 1284 * x ^ 5 := by ring
    have h5 : 1284 * x ^ 5 ≤ 12000000 * x ^ 7 := Nat.mul_le_mul (by omega) hxPow.2.2.2.2
    omega
  · have h1 : 2 ^ t * 2 ^ t ≤ (128 * x ^ 2) * (128 * x ^ 2) := Nat.mul_le_mul h2tLt h2tLt
    have h2 : S + 1 ≤ 161 * x ^ 3 := by omega
    have h3 : 4 * 2 ^ t * 2 ^ t * (S + 1) ≤
      4 * ((128 * x ^ 2) * (128 * x ^ 2)) * (161 * x ^ 3) := by
      calc 4 * 2 ^ t * 2 ^ t * (S + 1) = 4 * (2 ^ t * 2 ^ t) * (S + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2
    have h4 : 4 * ((128 * x ^ 2) * (128 * x ^ 2)) * (161 * x ^ 3) = 10551296 * x ^ 7 := by ring
    omega
  · have h1 : totalPal + 1 ≤ 3 * x ^ 2 := by omega
    have h2 : 2 ^ t * (totalPal + 1) ≤ (128 * x ^ 2) * (3 * x ^ 2) := Nat.mul_le_mul h2tLt h1
    have h3 : (128 * x ^ 2) * (3 * x ^ 2) = 384 * x ^ 4 := by ring
    have h4 : 384 * x ^ 4 ≤ 12000000 * x ^ 7 :=
      Nat.mul_le_mul (by omega) (le_trans hxPow.2.2.2.1 hxPow.2.2.2.2)
    omega
  · have h1 : 4 * (colorBound + totalPal + S + t + 2) ≤ 1000 * x ^ 3 := by omega
    have h2 : 1000 * x ^ 3 ≤ 12000000 * x ^ 7 :=
      Nat.mul_le_mul (by omega) (le_trans hxPow.2.2.1 (le_trans hxPow.2.2.2.1 hxPow.2.2.2.2))
    omega

private def lubyColorRoundParams1Prog : PRAMProg :=
  .seq (.call [.reg 0] [0, 1] [2] [4, 5, 6] lubyExtractEdgesProg) <|
  .seq (.call [.add (.reg 1) (.const 1)] [] [3, 4] [] ceilLog2Prog) <|
  .call [.add (.reg 0) (.const 2)] [] [5, 11] [] ceilLog2Prog

private def lubyColorRoundParams2Prog : PRAMProg :=
  .seq (.setReg 12 (.mul (.mul (.const 64) (.add (.reg 0) (.const 1)))
    (.add (.reg 3) (.const 1)))) <|
  .seq (.call [.reg 12] [] [6, 7] [] ceilLog2Prog) <|
  .setReg 8 (.mul (.mul (.mul (.const 32) (.add (.reg 0) (.const 1)))
    (.add (.reg 3) (.const 1))) (.add (.reg 6) (.const 1)))

private def lubyColorRoundParamsProg : PRAMProg :=
  .seq lubyColorRoundParams1Prog lubyColorRoundParams2Prog

private def lubyColorRoundInitProg : PRAMProg :=
  .seq (.allocFill 7 15 (.reg 0) (.load 2 (.reg 15))) <|
  .seq (.allocFill 8 15 (.reg 0) (.load 2 (.add (.reg 15) (.const 1)))) <|
  .seq (.allocFill 9 15 (.reg 0) (.const 0)) <|
  .setReg 9 (.reg 4)

/-- Setup phase of `lubyColorRoundProg`: extracts undirected edges, computes scalar parameters
`(B, 2^B, bsSteps, t, 2^t, S)`, and allocates initial `(lo, hi, pref)` arrays. -/
def lubyColorRoundSetupProg : PRAMProg :=
  .seq lubyColorRoundParamsProg lubyColorRoundInitProg

private theorem call_ceilLog2_add_step {w rArg cArg rRet1 rRet2 : ℕ} {s : PRAMState}
    (hw : 2 ≤ w) (hVal : 2 * (s.env rArg + cArg) < 2 ^ w) :
    ∃ s' W D R T,
      Eval .crew w (.call [.add (.reg rArg) (.const cArg)] [] [rRet1, rRet2] [] ceilLog2Prog)
        s s' W D R T ∧
      s'.mem = s.mem ∧ s'.scope = s.scope ∧ s'.nextArr = s.nextArr + 1 ∧ s'.arrEnv = s.arrEnv ∧
      s'.env = Function.update (Function.update s.env rRet1 (Nat.clog 2 (s.env rArg + cArg)))
        rRet2 (2 ^ Nat.clog 2 (s.env rArg + cArg)) ∧
      W ≤ 12 * (Nat.clog 2 (s.env rArg + cArg) + 1) + 5 ∧
      D ≤ 12 * (Nat.clog 2 (s.env rArg + cArg) + 1) + 5 := by
  let sc : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.add (.reg rArg) (.const cArg)].map
        (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv (([] : List ℕ).getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  have hsc0 : sc.env 0 = s.env rArg + cArg := by
    simp only [sc, List.map_cons, List.map_nil, List.getD_cons_zero, WExpr.eval_const,
        WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sc) hw (by rw [hsc0]; exact hVal) with
    ⟨sb, W, D, _, _, hEb, hM, _, _, _, hL, hP, hW, hD, _, _⟩
  rw [hsc0] at hL hP hW hD
  have hCall := Eval.call (mode := .crew) (w := w) (argExprs := [.add (.reg rArg) (.const cArg)])
    (arrArgs := []) (retRegs := [rRet1, rRet2]) (retArrs := []) (body := ceilLog2Prog) (s := s)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_add (WExpr.fits_reg (by omega)) (WExpr.fits_const (by omega))
        (by simp only [WExpr.eval_const, WExpr.eval_reg]; omega)) hEb
  refine ⟨_, _, _, _, _, hCall, hM, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change Function.update (Function.update s.env rRet1 (sb.env 0)) rRet2 (sb.env 1) = _
    rw [hL, hP]
  · simp
    omega
  · simp
    omega

private theorem call_lubyExtractEdges_step {w n_r : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s : PRAMState}
    (hw : 4 ≤ w) (hBnd : 8 * (n_r + 2 * H.edgeFinset.card + 2) < 2 ^ w)
    (he0 : s.env 0 = n_r)
    (hF0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hF1 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let m_r := H.edgeFinset.card
    ∃ s1 W1 D1 R1 T1,
      Eval .crew w (.call [.reg 0] [0, 1] [2] [4, 5, 6] lubyExtractEdgesProg) s s1 W1 D1 R1 T1 ∧
      s1.scope = s.scope ∧ s1.nextArr = s.nextArr + 1 ∧
      s1.env = Function.update s.env 2 m_r ∧
      s1.arrEnv 0 = s.arrEnv 0 ∧ s1.arrEnv 1 = s.arrEnv 1 ∧
      s1.arrEnv 2 = s.arrEnv 2 ∧ s1.arrEnv 3 = s.arrEnv 3 ∧
      (∀ r ∈ [4, 5, 6], AllocUnder (s.nextArr :: s.scope) 0 (s1.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s1.mem (s1.arrEnv 6) j = v.1) ∧
      (∀ e < m_r,
        s1.mem (s1.arrEnv 4) e < n_r ∧ s1.mem (s1.arrEnv 5) e < n_r ∧
        s1.mem (s1.arrEnv 4) e < s1.mem (s1.arrEnv 5) e) ∧
      (∀ f : Fin n_r → Fin n_r → ℝ,
        ∑ e : Fin m_r,
          (if h : s1.mem (s1.arrEnv 4) e.1 < n_r ∧ s1.mem (s1.arrEnv 5) e.1 < n_r then
            f ⟨s1.mem (s1.arrEnv 4) e.1, h.1⟩ ⟨s1.mem (s1.arrEnv 5) e.1, h.2⟩ else 0) =
        ∑ u : Fin n_r, ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v),
          f u v) ∧
      (∀ f : Fin n_r → Fin n_r → ℕ,
        ∑ e : Fin m_r,
          (if h : s1.mem (s1.arrEnv 4) e.1 < n_r ∧ s1.mem (s1.arrEnv 5) e.1 < n_r then
            f ⟨s1.mem (s1.arrEnv 4) e.1, h.1⟩ ⟨s1.mem (s1.arrEnv 5) e.1, h.2⟩ else 0) =
        ∑ u : Fin n_r, ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v),
          f u v) ∧
      W1 ≤ 1400 * (n_r + 2 * m_r + 2) + 5 ∧
      D1 ≤ 500 * (Nat.clog 2 (2 * m_r) + 1) + 105 := by
  intro m_r
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun i ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD i 0
      arrEnv := fun i ↦ s.arrEnv ([0, 1].getD i 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  rcases eval_lubyExtractEdgesProg (w := w) (n_r := n_r) (H := H) (s := sc1) hw hBnd
      (by simp only [sc1, List.map_cons, List.map_nil, List.getD_cons_zero, WExpr.eval_reg, he0])
      (fun hA ↦ hF0 (AllocUnder.of_child hA))
      (fun hA ↦ hF1 (AllocUnder.of_child hA)) hCSR with
    ⟨sb1, W1, D1, _, _, hEb1, _, _, hsb1E0, hsb1A02, hsb1Pres, hOwn1, hEdgeLt1,
      hSumR1, hSumN1, hW1, hD1⟩
  have hCall1 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [0, 1])
    (retRegs := [2]) (retArrs := [4, 5, 6]) (body := lubyExtractEdgesProg) (s := s)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [he0]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [2] ((List.range 1).map sb1.env)
      arrEnv := writeRegs s.arrEnv [4, 5, 6] ((List.range 3).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1Env : s1.env = Function.update s.env 2 m_r := by
    change Function.update s.env 2 (sb1.env 0) = _; rw [hsb1E0]
  have hs1Arr : s1.arrEnv = Function.update
      (Function.update (Function.update s.arrEnv 4 (sb1.arrEnv 0)) 5 (sb1.arrEnv 1)) 6
      (sb1.arrEnv 2) := rfl
  have hs1A : s1.arrEnv 0 = s.arrEnv 0 ∧ s1.arrEnv 1 = s.arrEnv 1 ∧
      s1.arrEnv 2 = s.arrEnv 2 ∧ s1.arrEnv 3 = s.arrEnv 3 ∧
      s1.arrEnv 4 = sb1.arrEnv 0 ∧ s1.arrEnv 5 = sb1.arrEnv 1 ∧
      s1.arrEnv 6 = sb1.arrEnv 2 := by
    rw [hs1Arr]
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine ⟨s1, _, _, _, _, hCall1, rfl, rfl, hs1Env, hs1A.1, hs1A.2.1, hs1A.2.2.1, hs1A.2.2.2.1,
    fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hs1A.2.2.2.2.1]; exact hsb1A02 0 (by decide)
      · rw [hs1A.2.2.2.2.2.1]; exact hsb1A02 1 (by decide)
      · rw [hs1A.2.2.2.2.2.2]; exact hsb1A02 2 (by decide),
    fun aid j hNA ↦ hsb1Pres aid j fun hA ↦ hNA (AllocUnder.of_child hA),
    fun v j h1 h2 ↦ by rw [hs1A.2.2.2.2.2.2]; exact hOwn1 v j h1 h2,
    fun e he ↦ by rw [hs1A.2.2.2.2.1, hs1A.2.2.2.2.2.1]; exact hEdgeLt1 e he,
    fun f ↦ by rw [hs1A.2.2.2.2.1, hs1A.2.2.2.2.2.1]; exact hSumR1 f,
    fun f ↦ by rw [hs1A.2.2.2.2.1, hs1A.2.2.2.2.2.1]; exact hSumN1 f,
    ?_, ?_⟩
  · simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hW1' : W1 ≤ 1400 * (n_r + 2 * m_r + 2) := hW1
    omega
  · simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    have hD1' : D1 ≤ 500 * (Nat.clog 2 (2 * m_r) + 1) + 100 := hD1
    omega

private lemma two_mul_edges_le_sq {n_r : ℕ} (H : SimpleGraph (Fin n_r)) [DecidableRel H.Adj] :
    2 * H.edgeFinset.card ≤ n_r * n_r := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
  calc ∑ v : Fin n_r, H.degree v ≤ ∑ _v : Fin n_r, n_r :=
        Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using H.degree_lt_card_verts v)
    _ = n_r * n_r := by simp

private theorem eval_lubyColorRoundParams1Prog {w n_r colorBound : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s : PRAMState}
    (hw : 4 ≤ w) (hnr : 1 ≤ n_r)
    (hWord : 12000000 * (n_r + colorBound + 2) ^ 7 < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = colorBound)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hPal : SortedPalette H w colorBound s.mem (s.arrEnv 2) (s.arrEnv 3)) :
    let m_r := H.edgeFinset.card
    let B := Nat.clog 2 (colorBound + 1)
    let bsSteps := Nat.clog 2 (n_r + 2)
    ∃ s3 W D R T,
      Eval .crew w lubyColorRoundParams1Prog s s3 W D R T ∧
      s3.scope = s.scope ∧ s3.nextArr = s.nextArr + 3 ∧
      s3.env 0 = n_r ∧ s3.env 2 = m_r ∧ s3.env 3 = B ∧ s3.env 4 = 2 ^ B ∧
      s3.env 5 = bsSteps ∧
      s3.arrEnv 0 = s.arrEnv 0 ∧ s3.arrEnv 1 = s.arrEnv 1 ∧
      s3.arrEnv 2 = s.arrEnv 2 ∧ s3.arrEnv 3 = s.arrEnv 3 ∧
      (∀ r ∈ [4, 5, 6], AllocUnder s.scope s.nextArr (s3.arrEnv r) ∧
        ¬ AllocUnder s3.scope s3.nextArr (s3.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s3.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s3.mem (s3.arrEnv 6) j = v.1) ∧
      (∀ e < m_r,
        s3.mem (s3.arrEnv 4) e < n_r ∧ s3.mem (s3.arrEnv 5) e < n_r ∧
        s3.mem (s3.arrEnv 4) e < s3.mem (s3.arrEnv 5) e) ∧
      (∀ f : Fin n_r → Fin n_r → ℝ,
        ∑ e : Fin m_r,
          (if h : s3.mem (s3.arrEnv 4) e.1 < n_r ∧ s3.mem (s3.arrEnv 5) e.1 < n_r then
            f ⟨s3.mem (s3.arrEnv 4) e.1, h.1⟩ ⟨s3.mem (s3.arrEnv 5) e.1, h.2⟩ else 0) =
        ∑ u : Fin n_r, ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v),
          f u v) ∧
      (∀ f : Fin n_r → Fin n_r → ℕ,
        ∑ e : Fin m_r,
          (if h : s3.mem (s3.arrEnv 4) e.1 < n_r ∧ s3.mem (s3.arrEnv 5) e.1 < n_r then
            f ⟨s3.mem (s3.arrEnv 4) e.1, h.1⟩ ⟨s3.mem (s3.arrEnv 5) e.1, h.2⟩ else 0) =
        ∑ u : Fin n_r, ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v),
          f u v) ∧
      W ≤ 1400 * (n_r + 2 * m_r + 2) + 12 * (B + bsSteps + 2) + 25 ∧
      D ≤ 500 * (Nat.clog 2 (2 * m_r) + 1) + 12 * (B + bsSteps + 2) + 120 := by
  intro m_r B bsSteps
  let t := Nat.clog 2 (64 * (n_r + 1) * (B + 1))
  let S := 32 * (n_r + 1) * (B + 1) * (t + 1)
  set totalPal := n_r + 2 * m_r
  have h2mLe : 2 * m_r ≤ n_r * n_r := two_mul_edges_le_sq H
  have hCBpos : 1 ≤ colorBound := by
    have h0 := hPal.off_succ ⟨0, by omega⟩; dsimp only at h0
    have hc := hPal.color_lt ⟨0, by omega⟩ (s.mem (s.arrEnv 2) 0)
      (by dsimp only; exact le_refl _) (by dsimp only; omega)
    omega
  have hPrms := lubyRound_param_bounds hCBpos h2mLe hWord
  rcases hPrms with ⟨hBpos, htpos, hSpos, hBLe, hbsLe, hBndBS0, hBndBP, hBndW, hBndH, hBndP, hBndC⟩
  have hEndPal : s.mem (s.arrEnv 2) n_r = totalPal := hPal.off_end
  have hBndP' : 2 ^ t * (totalPal + 1) < 2 ^ w := hBndP
  have hBndC' : 4 * (colorBound + totalPal + S + t + 2) < 2 ^ w := hBndC
  have hBndBS0' : 8 * (n_r + totalPal + bsSteps + 2 ^ B + 2) < 2 ^ w := hBndBS0
  have hBnd16 : 16 * (n_r + 2 * m_r + 2) < 2 ^ w := by
    have h1 : 16 * (n_r + 2 * m_r + 2) ≤ 4 * (4 * (n_r + 2 * m_r + 2)) := by omega
    have h2 : 2 ^ t * (totalPal + 1) < 2 ^ w := hBndP'
    have h3 : 8 * (n_r + totalPal + bsSteps + 2 ^ B + 2) < 2 ^ w := hBndBS0'
    -- Use `hBndBS0'` directly? Actually `16 * totalPal`: compare with `hWord`!
    have h4 : n_r + 2 * m_r + 2 ≤ (n_r + colorBound + 2) ^ 2 := by
      have : (n_r + colorBound + 2) ^ 2 = n_r * n_r + 2 * n_r * (colorBound + 2) +
          (colorBound + 2) ^ 2 := by ring
      have : 4 ≤ (colorBound + 2) ^ 2 := by nlinarith
      have : n_r ≤ 2 * n_r * (colorBound + 2) := by nlinarith
      omega
    have h5 : (n_r + colorBound + 2) ^ 2 ≤ (n_r + colorBound + 2) ^ 7 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : 16 * (n_r + 2 * m_r + 2) ≤ 12000000 * (n_r + colorBound + 2) ^ 7 :=
      Nat.mul_le_mul (by omega) (le_trans h4 h5)
    exact lt_of_le_of_lt h6 hWord
  have hSLt : S < 2 ^ w := lt_of_le_of_lt (by omega : S ≤ 4 * (colorBound + totalPal + S + t + 2))
    hBndC'
  have h2BLt : 2 ^ B < 2 ^ w :=
    lt_of_le_of_lt (by omega : 2 ^ B ≤ 8 * (n_r + totalPal + bsSteps + 2 ^ B + 2)) hBndBS0'
  have hTotalPalLt : totalPal < 2 ^ w :=
    lt_of_le_of_lt (by omega : totalPal ≤ 16 * (n_r + 2 * m_r + 2)) hBnd16
  have hNrLt : n_r < 2 ^ w := lt_of_le_of_lt (by omega : n_r ≤ 16 * (n_r + 2 * m_r + 2)) hBnd16
  have hColorLt : colorBound + 1 < 2 ^ w :=
    lt_of_le_of_lt (by omega : colorBound + 1 ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  have h2ColorLt : 2 * (colorBound + 1) < 2 ^ w :=
    lt_of_le_of_lt
      (by omega : 2 * (colorBound + 1) ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  have h2Nr2Lt : 2 * (n_r + 2) < 2 ^ w :=
    lt_of_le_of_lt (by omega : 2 * (n_r + 2) ≤ 16 * (n_r + 2 * m_r + 2)) hBnd16
  -- Step 1: call `lubyExtractEdgesProg`
  rcases call_lubyExtractEdges_step (w := w) (n_r := n_r) (H := H) (s := s) hw
      (lt_of_le_of_lt (by omega : 8 * (n_r + 2 * m_r + 2) ≤ 16 * (n_r + 2 * m_r + 2)) hBnd16)
      he0 (hFresh 0 (by decide)) (hFresh 1 (by decide)) hCSR with
    ⟨s1, W1, D1, _, _, hCall1, hs1Sc, hs1Nx, hs1Env, hs1A0, hs1A1, hs1A2, hs1A3, hs1A46,
      hs1Pres, hOwn1, hEdgeLt1, hSumR1, hSumN1, hW1, hD1⟩
  have hs1E : s1.env 0 = n_r ∧ s1.env 1 = colorBound ∧ s1.env 2 = m_r := by
    rw [hs1Env]
    exact ⟨by simp [he0], by simp [he1], by simp [m_r]⟩
  -- Step 2: `call ceilLog2Prog` on `colorBound + 1` → `reg 3 = B`, `reg 4 = 2 ^ B`
  rcases call_ceilLog2_add_step (w := w) (rArg := 1) (cArg := 1) (rRet1 := 3) (rRet2 := 4)
      (s := s1) (by omega) (by rw [hs1E.2.1]; exact h2ColorLt) with
    ⟨s2, W2, D2, _, _, hCall2, hs2Mem, hs2Sc, hs2Nx, hs2Arr, hs2Env, hW2, hD2⟩
  rw [hs1E.2.1] at hs2Env hW2 hD2
  have hs2E : s2.env 0 = n_r ∧ s2.env 2 = m_r ∧ s2.env 3 = B ∧ s2.env 4 = 2 ^ B := by
    rw [hs2Env]
    refine ⟨by simp [hs1E.1], by simp [hs1E.2.2], by simp [B], by simp [B]⟩
  -- Step 3: `call ceilLog2Prog` on `n_r + 2` → `reg 5 = bsSteps`
  rcases call_ceilLog2_add_step (w := w) (rArg := 0) (cArg := 2) (rRet1 := 5) (rRet2 := 11)
      (s := s2) (by omega) (by rw [hs2E.1]; exact h2Nr2Lt) with
    ⟨s3, W3, D3, _, _, hCall3, hs3Mem', hs3Sc', hs3Nx', hs3Arr', hs3Env, hW3, hD3⟩
  rw [hs2E.1] at hs3Env hW3 hD3
  have hs3Mem : s3.mem = s1.mem := hs3Mem'.trans hs2Mem
  have hs3E : s3.env 0 = n_r ∧ s3.env 2 = m_r ∧ s3.env 3 = B ∧ s3.env 4 = 2 ^ B ∧
      s3.env 5 = bsSteps := by
    rw [hs3Env]
    refine ⟨by simp [hs2E.1], by simp [hs2E.2.1], by simp [hs2E.2.2.1], by simp [hs2E.2.2.2],
      by simp [bsSteps]⟩
  have hs3Sc : s3.scope = s.scope := hs3Sc'.trans (hs2Sc.trans hs1Sc)
  have hs3Nx : s3.nextArr = s.nextArr + 3 := by rw [hs3Nx', hs2Nx, hs1Nx]
  have hs3Arr : s3.arrEnv = s1.arrEnv := hs3Arr'.trans hs2Arr
  obtain ⟨R13, T13, hE13⟩ : ∃ R T, Eval .crew w lubyColorRoundParams1Prog s s3 _ _ R T :=
    ⟨_, _, Eval.seq hCall1 (Eval.seq hCall2 hCall3)⟩
  refine ⟨s3, _, _, R13, T13, hE13, hs3Sc, hs3Nx, hs3E.1, hs3E.2.1, hs3E.2.2.1, hs3E.2.2.2.1,
    hs3E.2.2.2.2, by rw [hs3Arr, hs1A0], by rw [hs3Arr, hs1A1], by rw [hs3Arr, hs1A2],
    by rw [hs3Arr, hs1A3],
    fun r hr ↦ by
      rw [hs3Sc, hs3Nx, hs3Arr]
      exact ⟨AllocUnder.of_child (hs1A46 r hr),
        fun hA ↦ not_allocUnder_succ_of_child (hs1A46 r hr) (AllocUnder.mono (by omega) hA)⟩,
    fun aid j hNA ↦ hs3Mem.symm ▸ hs1Pres aid j hNA,
    fun v j h1 h2 ↦ by rw [hs3Mem, hs3Arr]; exact hOwn1 v j h1 h2,
    fun e he ↦ by rw [hs3Mem, hs3Arr]; exact hEdgeLt1 e he,
    fun f ↦ by rw [hs3Mem, hs3Arr]; exact hSumR1 f,
    fun f ↦ by rw [hs3Mem, hs3Arr]; exact hSumN1 f,
    ?_, ?_⟩
  · have hW1' : W1 ≤ 1400 * (n_r + 2 * m_r + 2) + 5 := hW1
    have hW2' : W2 ≤ 12 * (B + 1) + 5 := hW2
    have hW3' : W3 ≤ 12 * (bsSteps + 1) + 5 := hW3
    omega
  · have hD1' : D1 ≤ 500 * (Nat.clog 2 (2 * m_r) + 1) + 105 := hD1
    have hD2' : D2 ≤ 12 * (B + 1) + 5 := hD2
    have hD3' : D3 ≤ 12 * (bsSteps + 1) + 5 := hD3
    omega

private theorem eval_lubyColorRoundParams2Prog {w n_r colorBound : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s3 : PRAMState}
    (hw : 4 ≤ w) (hnr : 1 ≤ n_r)
    (hWord : 12000000 * (n_r + colorBound + 2) ^ 7 < 2 ^ w)
    (hCBpos : 1 ≤ colorBound)
    (hs3E0 : s3.env 0 = n_r) (hs3E2 : s3.env 2 = H.edgeFinset.card)
    (hs3E3 : s3.env 3 = Nat.clog 2 (colorBound + 1))
    (hs3E4 : s3.env 4 = 2 ^ Nat.clog 2 (colorBound + 1))
    (hs3E5 : s3.env 5 = Nat.clog 2 (n_r + 2)) :
    let B := Nat.clog 2 (colorBound + 1)
    let t := Nat.clog 2 (64 * (n_r + 1) * (B + 1))
    ∃ s6 W D R T,
      Eval .crew w lubyColorRoundParams2Prog s3 s6 W D R T ∧
      s6.scope = s3.scope ∧ s6.nextArr = s3.nextArr + 1 ∧
      s6.mem = s3.mem ∧ s6.arrEnv = s3.arrEnv ∧
      s6.env 0 = n_r ∧ s6.env 2 = H.edgeFinset.card ∧ s6.env 3 = B ∧ s6.env 4 = 2 ^ B ∧
      s6.env 5 = Nat.clog 2 (n_r + 2) ∧ s6.env 6 = t ∧ s6.env 7 = 2 ^ t ∧
      s6.env 8 = 32 * (n_r + 1) * (B + 1) * (t + 1) ∧
      W ≤ 12 * (t + 1) + 35 ∧ D ≤ 12 * (t + 1) + 30 := by
  intro B t
  set m_r := H.edgeFinset.card
  set bsSteps := Nat.clog 2 (n_r + 2)
  set S := 32 * (n_r + 1) * (B + 1) * (t + 1)
  set totalPal := n_r + 2 * m_r
  have h2mLe : 2 * m_r ≤ n_r * n_r := two_mul_edges_le_sq H
  rcases lubyRound_param_bounds hCBpos h2mLe hWord with
    ⟨_, _, _, _, _, _, _, _, _, hBndP, hBndC⟩
  have hBndP' : 2 ^ t * (totalPal + 1) < 2 ^ w := hBndP
  have hBndC' : 4 * (colorBound + totalPal + S + t + 2) < 2 ^ w := hBndC
  have hSLt : S < 2 ^ w := lt_of_le_of_lt (by omega : S ≤ 4 * (colorBound + totalPal + S + t + 2))
    hBndC'
  have hNrLt : n_r < 2 ^ w :=
    lt_of_le_of_lt (by omega : n_r ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  have h2Nr2Lt : 2 * (n_r + 2) < 2 ^ w :=
    lt_of_le_of_lt (by omega : 2 * (n_r + 2) ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  have h2ColorLt : 2 * (colorBound + 1) < 2 ^ w :=
    lt_of_le_of_lt
      (by omega : 2 * (colorBound + 1) ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  have hBLe : B ≤ colorBound + 1 := (Nat.clog_le_iff_le_pow (by omega)).mpr
    (le_of_lt Nat.lt_two_pow_self)
  have hArgLe2t : 64 * (n_r + 1) * (B + 1) ≤ 2 ^ t := Nat.le_pow_clog (by omega) _
  have h2tLeP : 2 * 2 ^ t ≤ 2 ^ t * (totalPal + 1) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h2ArgLt : 2 * (64 * (n_r + 1) * (B + 1)) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 hArgLe2t) (lt_of_le_of_lt h2tLeP hBndP')
  have hArgLt : 64 * (n_r + 1) * (B + 1) < 2 ^ w :=
    lt_of_le_of_lt (by omega : 64 * (n_r + 1) * (B + 1) ≤ 2 * (64 * (n_r + 1) * (B + 1))) h2ArgLt
  have h64Lt : 64 < 2 ^ w := by
    have h1 : 1 ≤ (n_r + 1) * (B + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h2 : 64 * 1 ≤ 64 * ((n_r + 1) * (B + 1)) := Nat.mul_le_mul_left 64 h1
    have h3 : 64 * (n_r + 1) * (B + 1) = 64 * ((n_r + 1) * (B + 1)) := by ring
    exact lt_of_le_of_lt (by omega : 64 ≤ 64 * (n_r + 1) * (B + 1)) hArgLt
  have hBLtW : B + 1 < 2 ^ w := lt_of_le_of_lt (by omega : B + 1 ≤ colorBound + 2)
    (lt_of_le_of_lt (by omega : colorBound + 2 ≤ 2 * (colorBound + 1)) h2ColorLt)
  let s4 := s3.setReg 12 (64 * (n_r + 1) * (B + 1))
  have hE4 : Eval .crew w (.setReg 12 (.mul (.mul (.const 64) (.add (.reg 0) (.const 1)))
      (.add (.reg 3) (.const 1)))) s3 s4 9 9 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_mul
        (WExpr.fits_mul (WExpr.fits_const (c := 64) h64Lt)
          (WExpr.fits_add (WExpr.fits_reg (by rw [hs3E0]; exact hNrLt))
            (WExpr.fits_const (c := 1) (by omega))
            (by simp only [WExpr.eval_const, WExpr.eval_reg,
                hs3E0]; exact lt_of_le_of_lt (by omega) h2Nr2Lt))
          (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
              hs3E0]
              exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos B)) hArgLt))
        (WExpr.fits_add (WExpr.fits_reg (by rw [hs3E3]; exact lt_of_le_of_lt (by omega) hBLtW))
          (WExpr.fits_const (c := 1) (by omega)) (by
            simp only [WExpr.eval_const, WExpr.eval_reg, hs3E3]; exact hBLtW))
        (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul,
            WordBinOp.eval_add, hs3E0, hs3E3]
            exact hArgLt))
      (by simp [hs3E0, hs3E3, B])
      (by funext q; rfl)
  let sc5 : PRAMState :=
    { mem := s4.mem
      env := fun i ↦ ([WExpr.reg 12].map (WExpr.eval w s4.mem s4.arrEnv s4.env)).getD i 0
      arrEnv := fun i ↦ s4.arrEnv (([] : List ℕ).getD i 0)
      scope := s4.nextArr :: s4.scope
      nextArr := 0 }
  have hsc5_0 : sc5.env 0 = 64 * (n_r + 1) * (B + 1) := by
    simp [sc5, s4]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sc5) (by omega)
      (by rw [hsc5_0]; exact h2ArgLt) with
    ⟨sb5, W5, D5, _, _, hEb5, hM5, _, _, _, ht_eq, h2t_eq, hW5, hD5, _, _⟩
  rw [hsc5_0] at ht_eq h2t_eq hW5 hD5
  have hCall5 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 12])
    (arrArgs := []) (retRegs := [6, 7]) (retArrs := []) (body := ceilLog2Prog) (s := s4)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by simpa [s4] using hArgLt)) hEb5
  set s5 : PRAMState :=
    { s4 with
      mem := sb5.mem
      env := writeRegs s4.env [6, 7] ((List.range 2).map sb5.env)
      arrEnv := writeRegs s4.arrEnv [] ((List.range 0).map sb5.arrEnv)
      nextArr := s4.nextArr + 1 }
  have hs5Env : s5.env = Function.update (Function.update s4.env 6 (sb5.env 0)) 7 (sb5.env 1) := rfl
  have hs5E0 : s5.env 0 = n_r := by rw [hs5Env]; simp [s4, hs3E0]
  have hs5E2 : s5.env 2 = m_r := by rw [hs5Env]; simp [s4, hs3E2, m_r]
  have hs5E3 : s5.env 3 = B := by rw [hs5Env]; simp [s4, hs3E3, B]
  have hs5E4 : s5.env 4 = 2 ^ B := by rw [hs5Env]; simp [s4, hs3E4, B]
  have hs5E5 : s5.env 5 = bsSteps := by rw [hs5Env]; simp [s4, hs3E5, bsSteps]
  have hs5E6 : s5.env 6 = t := by rw [hs5Env]; simp [ht_eq, t]
  have hs5E7 : s5.env 7 = 2 ^ t := by rw [hs5Env]; simp [h2t_eq, t]
  have hTLtW : t + 1 < 2 ^ w :=
    lt_of_le_of_lt (by omega : t + 1 ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  let s6 := s5.setReg 8 S
  have hE6 : Eval .crew w (.setReg 8 (.mul (.mul (.mul (.const 32) (.add (.reg 0) (.const 1)))
      (.add (.reg 3) (.const 1))) (.add (.reg 6) (.const 1)))) s5 s6 13 13 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_mul
        (WExpr.fits_mul
          (WExpr.fits_mul (WExpr.fits_const (c := 32) (lt_of_le_of_lt (by omega) h64Lt))
            (WExpr.fits_add (WExpr.fits_reg (by rw [hs5E0]; exact hNrLt))
              (WExpr.fits_const (c := 1) (by omega))
              (by simp only [WExpr.eval_const, WExpr.eval_reg,
                  hs5E0]; exact lt_of_le_of_lt (by omega) h2Nr2Lt))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
                hs5E0]
                have h1 : 1 ≤ (B + 1) * (t + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
                have hLe : 32 * (n_r + 1) ≤ S := by
                  calc 32 * (n_r + 1) = 32 * (n_r + 1) * 1 := by ring
                    _ ≤ 32 * (n_r + 1) * ((B + 1) * (t + 1)) := Nat.mul_le_mul_left _ h1
                    _ = S := by ring
                exact lt_of_le_of_lt hLe hSLt))
          (WExpr.fits_add (WExpr.fits_reg (by rw [hs5E3]; exact lt_of_le_of_lt (by omega) hBLtW))
            (WExpr.fits_const (c := 1) (by omega)) (by
              simp only [WExpr.eval_const, WExpr.eval_reg, hs5E3]; exact hBLtW))
          (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul,
              WordBinOp.eval_add, hs5E0, hs5E3]
              exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos t)) hSLt))
        (WExpr.fits_add (WExpr.fits_reg (by rw [hs5E6]; exact lt_of_le_of_lt (by omega) hTLtW))
          (WExpr.fits_const (c := 1) (by omega)) (by
            simp only [WExpr.eval_const, WExpr.eval_reg, hs5E6]; exact hTLtW))
        (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_mul,
            WordBinOp.eval_add, hs5E0, hs5E3, hs5E6]
            exact hSLt))
      (by simp [hs5E0, hs5E3, hs5E6, S])
      (by funext q; rfl)
  obtain ⟨R46, T46, hE46⟩ : ∃ R T, Eval .crew w lubyColorRoundParams2Prog s3 s6 _ _ R T :=
    ⟨_, _, Eval.seq hE4 (Eval.seq hCall5 hE6)⟩
  refine ⟨s6, _, _, R46, T46, hE46, rfl, rfl, hM5, rfl,
    by simp [s6, hs5E0], by simp [s6, hs5E2],
    by simp [s6, hs5E3], by simp [s6, hs5E4],
    by simp [s6, hs5E5], by simp [s6, hs5E6],
    by simp [s6, hs5E7], by simp [s6], ?_, ?_⟩
  · simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hW5' : W5 ≤ 12 * (t + 1) := hW5
    linarith
  · simp only [WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    have hD5' : D5 ≤ 12 * (t + 1) := hD5
    omega

private theorem eval_lubyColorRoundParamsProg {w n_r colorBound : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s : PRAMState}
    (hw : 4 ≤ w) (hnr : 1 ≤ n_r)
    (hWord : 12000000 * (n_r + colorBound + 2) ^ 7 < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = colorBound)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hPal : SortedPalette H w colorBound s.mem (s.arrEnv 2) (s.arrEnv 3)) :
    let B := Nat.clog 2 (colorBound + 1)
    let t := Nat.clog 2 (64 * (n_r + 1) * (B + 1))
    ∃ s6 W D R T,
      Eval .crew w lubyColorRoundParamsProg s s6 W D R T ∧
      s6.scope = s.scope ∧ s6.nextArr = s.nextArr + 4 ∧
      s6.env 0 = n_r ∧ s6.env 2 = H.edgeFinset.card ∧ s6.env 3 = B ∧ s6.env 4 = 2 ^ B ∧
      s6.env 5 = Nat.clog 2 (n_r + 2) ∧ s6.env 6 = t ∧ s6.env 7 = 2 ^ t ∧
      s6.env 8 = 32 * (n_r + 1) * (B + 1) * (t + 1) ∧
      s6.arrEnv 0 = s.arrEnv 0 ∧ s6.arrEnv 1 = s.arrEnv 1 ∧
      s6.arrEnv 2 = s.arrEnv 2 ∧ s6.arrEnv 3 = s.arrEnv 3 ∧
      (∀ r ∈ [4, 5, 6], AllocUnder s.scope s.nextArr (s6.arrEnv r) ∧
        ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s6.mem (s6.arrEnv 6) j = v.1) ∧
      (∀ e < H.edgeFinset.card,
        s6.mem (s6.arrEnv 4) e < n_r ∧ s6.mem (s6.arrEnv 5) e < n_r ∧
        s6.mem (s6.arrEnv 4) e < s6.mem (s6.arrEnv 5) e) ∧
      (∀ f : Fin n_r → Fin n_r → ℝ,
        ∑ e : Fin H.edgeFinset.card,
          (if h : s6.mem (s6.arrEnv 4) e.1 < n_r ∧ s6.mem (s6.arrEnv 5) e.1 < n_r then
            f ⟨s6.mem (s6.arrEnv 4) e.1, h.1⟩ ⟨s6.mem (s6.arrEnv 5) e.1, h.2⟩ else 0) =
        ∑ u : Fin n_r, ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v),
          f u v) ∧
      (∀ f : Fin n_r → Fin n_r → ℕ,
        ∑ e : Fin H.edgeFinset.card,
          (if h : s6.mem (s6.arrEnv 4) e.1 < n_r ∧ s6.mem (s6.arrEnv 5) e.1 < n_r then
            f ⟨s6.mem (s6.arrEnv 4) e.1, h.1⟩ ⟨s6.mem (s6.arrEnv 5) e.1, h.2⟩ else 0) =
        ∑ u : Fin n_r, ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v),
          f u v) ∧
      W ≤ 1400 * (n_r + 2 * H.edgeFinset.card + 2) + 12 * (B + Nat.clog 2 (n_r + 2) + t + 3) + 60 ∧
      D ≤ 500 * (Nat.clog 2 (2 * H.edgeFinset.card) + 1) +
        12 * (B + Nat.clog 2 (n_r + 2) + t + 3) + 150 := by
  intro B t
  have hCBpos : 1 ≤ colorBound := by
    have h0 := hPal.off_succ ⟨0, by omega⟩; dsimp only at h0
    have hc := hPal.color_lt ⟨0, by omega⟩ (s.mem (s.arrEnv 2) 0)
      (by dsimp only; exact le_refl _) (by dsimp only; omega)
    omega
  rcases eval_lubyColorRoundParams1Prog hw hnr hWord he0 he1 hFresh hCSR hPal with
    ⟨s3, W1, D1, _, _, hE1, hs3Sc, hs3Nx, hs3E0, hs3E2, hs3E3, hs3E4, hs3E5, hs3A0, hs3A1, hs3A2,
      hs3A3, hs3Alloc, hs3Pres, hs3Own, hs3Edge, hs3SumR, hs3SumN, hW1, hD1⟩
  rcases eval_lubyColorRoundParams2Prog (H := H) hw hnr hWord hCBpos hs3E0 hs3E2 hs3E3 hs3E4
      hs3E5 with
    ⟨s6, W2, D2, _, _, hE2, hs6Sc, hs6Nx, hs6Mem, hs6Arr, hs6E0, hs6E2, hs6E3, hs6E4, hs6E5, hs6E6,
      hs6E7, hs6E8, hW2, hD2⟩
  refine ⟨s6, _, _, _, _, Eval.seq hE1 hE2, hs6Sc.trans hs3Sc, by omega,
    hs6E0, hs6E2, hs6E3, hs6E4, hs6E5, hs6E6, hs6E7, hs6E8,
    hs6Arr.symm ▸ hs3A0, hs6Arr.symm ▸ hs3A1, hs6Arr.symm ▸ hs3A2, hs6Arr.symm ▸ hs3A3,
    fun r hr ↦ by
      rw [hs6Arr, hs6Sc, hs6Nx]
      have hA := hs3Alloc r hr
      exact ⟨hA.1, fun h ↦ hA.2 (AllocUnder.mono (Nat.le_succ _) h)⟩,
    fun aid j hNA ↦ hs6Mem.symm ▸ hs3Pres aid j hNA,
    fun v j h1 h2 ↦ by rw [hs6Mem, hs6Arr]; exact hs3Own v j h1 h2,
    fun e he ↦ by rw [hs6Mem, hs6Arr]; exact hs3Edge e he,
    fun f ↦ by rw [hs6Mem, hs6Arr]; exact hs3SumR f,
    fun f ↦ by rw [hs6Mem, hs6Arr]; exact hs3SumN f,
    by linarith, by linarith⟩

private theorem eval_lubyColorRoundInitProg {w n_r colorBound : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s s6 : PRAMState}
    (hnr : 1 ≤ n_r)
    (hWord : 12000000 * (n_r + colorBound + 2) ^ 7 < 2 ^ w)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hPal : SortedPalette H w colorBound s.mem (s.arrEnv 2) (s.arrEnv 3))
    (hs6Sc : s6.scope = s.scope) (hs6Nx : s6.nextArr = s.nextArr + 4)
    (hs6E0 : s6.env 0 = n_r) (hs6E2 : s6.env 2 = H.edgeFinset.card)
    (hs6E3 : s6.env 3 = Nat.clog 2 (colorBound + 1))
    (hs6E4 : s6.env 4 = 2 ^ Nat.clog 2 (colorBound + 1))
    (hs6E5 : s6.env 5 = Nat.clog 2 (n_r + 2))
    (hs6E6 : s6.env 6 = Nat.clog 2 (64 * (n_r + 1) * (Nat.clog 2 (colorBound + 1) + 1)))
    (hs6E7 : s6.env 7 = 2 ^ Nat.clog 2 (64 * (n_r + 1) * (Nat.clog 2 (colorBound + 1) + 1)))
    (hs6E8 : s6.env 8 = 32 * (n_r + 1) * (Nat.clog 2 (colorBound + 1) + 1) *
      (Nat.clog 2 (64 * (n_r + 1) * (Nat.clog 2 (colorBound + 1) + 1)) + 1))
    (hs6A0 : s6.arrEnv 0 = s.arrEnv 0) (hs6A1 : s6.arrEnv 1 = s.arrEnv 1)
    (hs6A2 : s6.arrEnv 2 = s.arrEnv 2) (hs6A3 : s6.arrEnv 3 = s.arrEnv 3)
    (hs6Alloc46 : ∀ r ∈ [4, 5, 6], AllocUnder s.scope s.nextArr (s6.arrEnv r) ∧
      ¬ AllocUnder s6.scope s6.nextArr (s6.arrEnv r))
    (hs6Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s6.mem aid j = s.mem aid j) :
    let B := Nat.clog 2 (colorBound + 1)
    let t := Nat.clog 2 (64 * (n_r + 1) * (B + 1))
    ∃ s10 W D R T,
      Eval .crew w lubyColorRoundInitProg s6 s10 W D R T ∧
      s10.scope = s.scope ∧ s10.nextArr = s.nextArr + 7 ∧
      s10.env 0 = n_r ∧ s10.env 2 = H.edgeFinset.card ∧ s10.env 3 = B ∧
      s10.env 5 = Nat.clog 2 (n_r + 2) ∧
      s10.env 6 = t ∧ s10.env 7 = 2 ^ t ∧
      s10.env 8 = 32 * (n_r + 1) * (B + 1) * (t + 1) ∧ s10.env 9 = 2 ^ B ∧
      s10.arrEnv 0 = s.arrEnv 0 ∧ s10.arrEnv 1 = s.arrEnv 1 ∧
      s10.arrEnv 2 = s.arrEnv 2 ∧ s10.arrEnv 3 = s.arrEnv 3 ∧
      s10.arrEnv 4 = s6.arrEnv 4 ∧ s10.arrEnv 5 = s6.arrEnv 5 ∧ s10.arrEnv 6 = s6.arrEnv 6 ∧
      (∀ r ∈ [4, 5, 6], AllocUnder s.scope s.nextArr (s10.arrEnv r) ∧
        ¬ AllocUnder s10.scope s10.nextArr (s10.arrEnv r)) ∧
      (∀ r ∈ [7, 8, 9], ¬ AllocUnder s10.scope s10.nextArr (s10.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s10.mem aid j = s6.mem aid j) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s10.mem aid j = s.mem aid j) ∧
      (∀ v < n_r,
        s10.mem (s10.arrEnv 7) v = s.mem (s.arrEnv 2) v ∧
        s10.mem (s10.arrEnv 8) v = s.mem (s.arrEnv 2) (v + 1) ∧
        s10.mem (s10.arrEnv 9) v = 0) ∧
      W ≤ 30 * (n_r + 1) + 40 ∧ D ≤ 50 := by
  intro B t
  set m_r := H.edgeFinset.card
  set bsSteps := Nat.clog 2 (n_r + 2)
  set S := 32 * (n_r + 1) * (B + 1) * (t + 1)
  set totalPal := n_r + 2 * m_r
  have h2mLe : 2 * m_r ≤ n_r * n_r := two_mul_edges_le_sq H
  have hCBpos : 1 ≤ colorBound := by
    have h0 := hPal.off_succ ⟨0, by omega⟩; dsimp only at h0
    have hc := hPal.color_lt ⟨0, by omega⟩ (s.mem (s.arrEnv 2) 0)
      (by dsimp only; exact le_refl _) (by dsimp only; omega)
    omega
  rcases lubyRound_param_bounds hCBpos h2mLe hWord with
    ⟨_, _, _, _, _, hBndBS0, _, _, _, _, hBndC⟩
  have hEndPal : s.mem (s.arrEnv 2) n_r = totalPal := hPal.off_end
  have hBndC' : 4 * (colorBound + totalPal + S + t + 2) < 2 ^ w := hBndC
  have hBndBS0' : 8 * (n_r + totalPal + bsSteps + 2 ^ B + 2) < 2 ^ w := hBndBS0
  have h2BLt : 2 ^ B < 2 ^ w :=
    lt_of_le_of_lt (by omega : 2 ^ B ≤ 8 * (n_r + totalPal + bsSteps + 2 ^ B + 2)) hBndBS0'
  have hTotalPalLt : totalPal < 2 ^ w :=
    lt_of_le_of_lt (by omega : totalPal ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  have hNrLt : n_r < 2 ^ w :=
    lt_of_le_of_lt (by omega : n_r ≤ 4 * (colorBound + totalPal + S + t + 2)) hBndC'
  have hs6M2 : ∀ i, s6.mem (s6.arrEnv 2) i = s.mem (s.arrEnv 2) i := fun i ↦ by
    rw [hs6A2]; exact hs6Pres0 _ i (hFresh 2 (by decide))
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 7) (var := 15)
      (countExpr := .reg 0) (valExpr := .load 2 (.reg 15)) (s := s6)
      (WExpr.fits_reg (by rw [hs6E0]; exact hNrLt))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs6E0] using hv
        have hle : s.mem (s.arrEnv 2) v ≤ totalPal :=
          hEndPal ▸ hPal.off_mono (le_of_lt hvn) (le_refl n_r)
        exact ⟨lt_trans hvn hNrLt, WExpr.fits_load
          (WExpr.fits_reg (by simp only [Function.update_self]; exact lt_trans hvn hNrLt))
          (by simp only [WExpr.eval_reg, Function.update_self, hs6M2]
              exact lt_of_le_of_lt hle hTotalPalLt)⟩) with
    ⟨s7, hE7, hs7Sc, hs7Nx, hs7A7, hs7AOth, hs7E, hs7W, hs7O, _, _⟩
  have hs7Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s7.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦ hs7O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))
  have hs7M2 : ∀ i, s7.mem (s7.arrEnv 2) i = s.mem (s.arrEnv 2) i := fun i ↦ by
    rw [hs7AOth 2 (by omega), hs7Pres6 _ i (by
      rw [hs6A2, hs6Sc, hs6Nx]
      exact fun hA ↦ hFresh 2 (by decide) (AllocUnder.mono (by omega) hA))]
    exact hs6M2 i
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 8) (var := 15)
      (countExpr := .reg 0) (valExpr := .load 2 (.add (.reg 15) (.const 1))) (s := s7)
      (WExpr.fits_reg (by rw [hs7E, hs6E0]; exact hNrLt))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs7E, hs6E0] using hv
        have hle : s.mem (s.arrEnv 2) (v + 1) ≤ totalPal :=
          hEndPal ▸ hPal.off_mono (Nat.succ_le_of_lt hvn) (le_refl n_r)
        exact ⟨lt_trans hvn hNrLt, WExpr.fits_load
          (WExpr.fits_add
            (WExpr.fits_reg (by simp only [Function.update_self]; exact lt_trans hvn hNrLt))
            (WExpr.fits_const (c := 1) (by omega))
            (by simp only [WExpr.eval_const, WExpr.eval_reg, Function.update_self]
                exact lt_of_le_of_lt (by omega) hNrLt))
          (by simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_binop, WordBinOp.eval_add,
              Function.update_self, hs7M2]
              exact lt_of_le_of_lt hle hTotalPalLt)⟩) with
    ⟨s8, hE8, hs8Sc, hs8Nx, hs8A8, hs8AOth, hs8E, hs8W, hs8O, _, _⟩
  rcases allocFill_step (mode := .crew) (w := w) (arrReg := 9) (var := 15)
      (countExpr := .reg 0) (valExpr := .const 0) (s := s8)
      (WExpr.fits_reg (by rw [hs8E, hs7E, hs6E0]; exact hNrLt))
      (fun v hv ↦ by
        have hvn : v < n_r := by simpa [hs8E, hs7E, hs6E0] using hv
        exact ⟨lt_trans hvn hNrLt, WExpr.fits_const (c := 0) (by omega)⟩) with
    ⟨s9, hE9, hs9Sc, hs9Nx, hs9A9, hs9AOth, hs9E, hs9W, hs9O, _, _⟩
  let s10 := s9.setReg 9 (2 ^ B)
  have hE10 : Eval .crew w (.setReg 9 (.reg 4)) s9 s10 1 1 _ _ :=
    Eval.setReg_eq
      (WExpr.fits_reg (by rw [hs9E, hs8E, hs7E, hs6E4]; exact h2BLt))
      (by simp [hs9E, hs8E, hs7E, hs6E4, B]) (by funext q; rfl)
  have hs10Sc : s10.scope = s.scope := hs9Sc.trans (hs8Sc.trans (hs7Sc.trans hs6Sc))
  have hs10Nx : s10.nextArr = s.nextArr + 7 := by change s9.nextArr = _; omega
  have hs10Pres6 : ∀ aid j, ¬ AllocUnder s6.scope s6.nextArr aid → s10.mem aid j = s6.mem aid j :=
    fun aid j hNA ↦ by
      change s9.mem aid j = _
      rw [hs9O aid j (AllocUnder.ne_of_not hNA (by
            rw [hs8Sc, hs7Sc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))),
          hs8O aid j (AllocUnder.ne_of_not hNA (by
            rw [hs7Sc]; exact AllocUnder.mono (by omega) (AllocUnder.self _ _))),
          hs7O aid j (AllocUnder.ne_of_not hNA (AllocUnder.self _ _))]
  have hs10Pres0 : ∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s10.mem aid j = s.mem aid j :=
    fun aid j hNA ↦
      (hs10Pres6 aid j fun hA ↦ by
        rw [hs6Sc, hs6Nx] at hA; exact hNA (AllocUnder.mono (by omega) hA)).trans
        (hs6Pres0 aid j hNA)
  have hs10A : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6], s10.arrEnv r = s6.arrEnv r := fun r hr ↦ by
    have h7 : r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    change s9.arrEnv r = _
    rw [hs9AOth r h7.2.2, hs8AOth r h7.2.1, hs7AOth r h7.1]
  have hs10A7 : s10.arrEnv 7 = (s.nextArr + 4) :: s.scope := by
    change s9.arrEnv 7 = _; rw [hs9AOth 7 (by omega), hs8AOth 7 (by omega), hs7A7, hs6Sc, hs6Nx]
  have hs10A8 : s10.arrEnv 8 = (s.nextArr + 5) :: s.scope := by
    change s9.arrEnv 8 = _; rw [hs9AOth 8 (by omega), hs8A8, hs7Sc, hs6Sc, hs7Nx, hs6Nx]
  have hs10A9 : s10.arrEnv 9 = (s.nextArr + 6) :: s.scope := by
    change s9.arrEnv 9 = _; rw [hs9A9, hs8Sc, hs7Sc, hs6Sc, hs8Nx, hs7Nx, hs6Nx]
  obtain ⟨R710, T710, hE710⟩ : ∃ R T, Eval .crew w lubyColorRoundInitProg s6 s10 _ _ R T :=
    ⟨_, _, Eval.seq hE7 (Eval.seq hE8 (Eval.seq hE9 hE10))⟩
  refine ⟨s10, _, _, R710, T710, hE710, hs10Sc, hs10Nx,
    by simp [s10, hs9E, hs8E, hs7E, hs6E0],
    by simp [s10, hs9E, hs8E, hs7E, hs6E2, m_r],
    by simp [s10, hs9E, hs8E, hs7E, hs6E3, B],
    by simp [s10, hs9E, hs8E, hs7E, hs6E5, bsSteps],
    by simp [s10, hs9E, hs8E, hs7E, hs6E6, t, B],
    by simp [s10, hs9E, hs8E, hs7E, hs6E7, t, B],
    by simp [s10, hs9E, hs8E, hs7E, hs6E8, S, t, B],
    by simp [s10],
    (hs10A 0 (by decide)).trans hs6A0, (hs10A 1 (by decide)).trans hs6A1,
    (hs10A 2 (by decide)).trans hs6A2, (hs10A 3 (by decide)).trans hs6A3,
    hs10A 4 (by decide), hs10A 5 (by decide), hs10A 6 (by decide),
    fun r hr ↦ by
      have h7 : r ∈ [0, 1, 2, 3, 4, 5, 6] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp
      rw [hs10A r h7, hs10Sc, hs10Nx]
      have hA := hs6Alloc46 r hr
      exact ⟨hA.1, fun h ↦ hA.2 (by rw [hs6Sc, hs6Nx]; exact AllocUnder.mono (by omega) h)⟩,
    fun r hr ↦ by
      rw [hs10Sc, hs10Nx]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hs10A7]; exact not_allocUnder_cons_of_lt (by omega)
      · rw [hs10A8]; exact not_allocUnder_cons_of_lt (by omega)
      · rw [hs10A9]; exact not_allocUnder_cons_of_lt (by omega),
    hs10Pres6, hs10Pres0,
    fun v hv ↦ by
      refine ⟨?_, ?_, ?_⟩
      · rw [hs10A7]; change s9.mem ((s.nextArr + 4) :: s.scope) v = _
        rw [hs9O _ v (AllocUnder.ne_of_not (by
              rw [hs8Sc, hs7Sc, hs6Sc, hs8Nx, hs7Nx, hs6Nx]
              exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _)),
            hs8O _ v (AllocUnder.ne_of_not (by
              rw [hs7Sc, hs6Sc, hs7Nx, hs6Nx]
              exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _)),
            ← hs6Sc, ← hs6Nx, hs7W v (by simpa [hs6E0] using hv)]
        simp only [WExpr.eval_reg, WExpr.eval_load, Function.update_self, hs6M2]
      · rw [hs10A8]; change s9.mem ((s.nextArr + 5) :: s.scope) v = _
        have hId5 : (s.nextArr + 5) :: s.scope = s7.nextArr :: s7.scope := by
          rw [hs7Sc, hs6Sc, hs7Nx, hs6Nx]
        rw [hs9O _ v (AllocUnder.ne_of_not (by
              rw [hs8Sc, hs7Sc, hs6Sc, hs8Nx, hs7Nx, hs6Nx]
              exact not_allocUnder_cons_of_lt (by omega)) (AllocUnder.self _ _)),
            hId5, hs8W v (by simpa [hs7E, hs6E0] using hv)]
        simp only [WExpr.eval_const, WExpr.eval_reg, WExpr.eval_load, WExpr.eval_binop,
            WordBinOp.eval_add, Function.update_self, hs7M2]
      · rw [hs10A9]; change s9.mem ((s.nextArr + 6) :: s.scope) v = _
        have hId6 : (s.nextArr + 6) :: s.scope = s8.nextArr :: s8.scope := by
          rw [hs8Sc, hs7Sc, hs6Sc, hs8Nx, hs7Nx, hs6Nx]
        rw [hId6, hs9W v (by simpa [hs8E, hs7E, hs6E0] using hv)]
        rfl,
    ?_, ?_⟩
  · have hL6 : (WExpr.reg 0).eval w s6.mem s6.arrEnv s6.env = n_r := hs6E0
    have hL7 : (WExpr.reg 0).eval w s7.mem s7.arrEnv s7.env = n_r := hs7E.symm ▸ hs6E0
    have hL8 : (WExpr.reg 0).eval w s8.mem s8.arrEnv s8.env = n_r :=
      (hs8E.trans hs7E).symm ▸ hs6E0
    rw [hL6, hL7, hL8]
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop]
    have hM : max 1 n_r ≤ n_r + 1 := max_le (by omega) (by omega)
    linarith
  · simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_load, WExpr.cost_binop]; linarith

/-- Exact CREW PRAM specification of `lubyColorRoundSetupProg`. -/
theorem eval_lubyColorRoundSetupProg {w n_r colorBound : ℕ} {H : SimpleGraph (Fin n_r)}
    [DecidableRel H.Adj] {s : PRAMState}
    (hw : 4 ≤ w) (hnr : 1 ≤ n_r)
    (hWord : 12000000 * (n_r + colorBound + 2) ^ 7 < 2 ^ w)
    (he0 : s.env 0 = n_r) (he1 : s.env 1 = colorBound)
    (hFresh : ∀ r ∈ [0, 1, 2, 3], ¬ AllocUnder s.scope s.nextArr (s.arrEnv r))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1))
    (hPal : SortedPalette H w colorBound s.mem (s.arrEnv 2) (s.arrEnv 3)) :
    let m_r := H.edgeFinset.card
    let B := Nat.clog 2 (colorBound + 1)
    let bsSteps := Nat.clog 2 (n_r + 2)
    let t := Nat.clog 2 (64 * (n_r + 1) * (B + 1))
    let S := 32 * (n_r + 1) * (B + 1) * (t + 1)
    ∃ s10 W D R T,
      Eval .crew w lubyColorRoundSetupProg s s10 W D R T ∧
      s10.scope = s.scope ∧ s10.nextArr = s.nextArr + 7 ∧
      s10.env 0 = n_r ∧ s10.env 2 = m_r ∧ s10.env 3 = B ∧ s10.env 5 = bsSteps ∧
      s10.env 6 = t ∧ s10.env 7 = 2 ^ t ∧ s10.env 8 = S ∧ s10.env 9 = 2 ^ B ∧
      s10.arrEnv 0 = s.arrEnv 0 ∧ s10.arrEnv 1 = s.arrEnv 1 ∧
      s10.arrEnv 2 = s.arrEnv 2 ∧ s10.arrEnv 3 = s.arrEnv 3 ∧
      (∀ r ∈ [4, 5, 6], AllocUnder s.scope s.nextArr (s10.arrEnv r) ∧
        ¬ AllocUnder s10.scope s10.nextArr (s10.arrEnv r)) ∧
      (∀ r ∈ [7, 8, 9], ¬ AllocUnder s10.scope s10.nextArr (s10.arrEnv r)) ∧
      (∀ aid j, ¬ AllocUnder s.scope s.nextArr aid → s10.mem aid j = s.mem aid j) ∧
      (∀ v : Fin n_r, ∀ j, s.mem (s.arrEnv 0) v.1 ≤ j → j < s.mem (s.arrEnv 0) (v.1 + 1) →
        s10.mem (s10.arrEnv 6) j = v.1) ∧
      (∀ e < m_r,
        s10.mem (s10.arrEnv 4) e < n_r ∧ s10.mem (s10.arrEnv 5) e < n_r ∧
        s10.mem (s10.arrEnv 4) e < s10.mem (s10.arrEnv 5) e) ∧
      (∀ f : Fin n_r → Fin n_r → ℝ,
        ∑ e : Fin m_r,
          (if h : s10.mem (s10.arrEnv 4) e.1 < n_r ∧ s10.mem (s10.arrEnv 5) e.1 < n_r then
            f ⟨s10.mem (s10.arrEnv 4) e.1, h.1⟩ ⟨s10.mem (s10.arrEnv 5) e.1, h.2⟩ else 0) =
        ∑ u : Fin n_r, ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v),
          f u v) ∧
      (∀ f : Fin n_r → Fin n_r → ℕ,
        ∑ e : Fin m_r,
          (if h : s10.mem (s10.arrEnv 4) e.1 < n_r ∧ s10.mem (s10.arrEnv 5) e.1 < n_r then
            f ⟨s10.mem (s10.arrEnv 4) e.1, h.1⟩ ⟨s10.mem (s10.arrEnv 5) e.1, h.2⟩ else 0) =
        ∑ u : Fin n_r, ∑ v ∈ Finset.univ.filter (fun v : Fin n_r ↦ u.1 < v.1 ∧ H.Adj u v),
          f u v) ∧
      (∀ v < n_r,
        s10.mem (s10.arrEnv 7) v = s.mem (s.arrEnv 2) v ∧
        s10.mem (s10.arrEnv 8) v = s.mem (s.arrEnv 2) (v + 1) ∧
        s10.mem (s10.arrEnv 9) v = 0) ∧
      W ≤ 1400 * (n_r + 2 * m_r + 2) + 12 * (B + bsSteps + t + 3) + 30 * (n_r + 1) + 100 ∧
      D ≤ 500 * (Nat.clog 2 (2 * m_r) + 1) + 12 * (B + bsSteps + t + 3) + 200 := by
  intro m_r B bsSteps t S
  rcases eval_lubyColorRoundParamsProg hw hnr hWord he0 he1 hFresh hCSR hPal with
    ⟨s6, Wp, Dp, _, _, hEp, hs6Sc, hs6Nx, hs6E0, hs6E2, hs6E3, hs6E4, hs6E5, hs6E6, hs6E7, hs6E8,
      hs6A0, hs6A1, hs6A2, hs6A3, hs6Alloc46, hs6Pres0, hs6Own, hs6Edge, hs6SumR, hs6SumN,
      hWp, hDp⟩
  rcases eval_lubyColorRoundInitProg hnr hWord hFresh hPal hs6Sc hs6Nx hs6E0 hs6E2 hs6E3 hs6E4
      hs6E5 hs6E6 hs6E7 hs6E8 hs6A0 hs6A1 hs6A2 hs6A3 hs6Alloc46 hs6Pres0 with
    ⟨s10, Wi, Di, _, _, hEi, hs10Sc, hs10Nx, hs10E0, hs10E2, hs10E3, hs10E5, hs10E6, hs10E7,
      hs10E8, hs10E9, hs10A0, hs10A1, hs10A2, hs10A3, hs10A4, hs10A5, hs10A6, hs10Alloc46,
      hs10NA79, hs10Pres6, hs10Pres0, hs10Vals, hWi, hDi⟩
  have hM4 : ∀ j, s10.mem (s10.arrEnv 4) j = s6.mem (s6.arrEnv 4) j := fun j ↦ by
    rw [hs10A4]; exact hs10Pres6 _ j (hs6Alloc46 4 (by decide)).2
  have hM5 : ∀ j, s10.mem (s10.arrEnv 5) j = s6.mem (s6.arrEnv 5) j := fun j ↦ by
    rw [hs10A5]; exact hs10Pres6 _ j (hs6Alloc46 5 (by decide)).2
  have hM6 : ∀ j, s10.mem (s10.arrEnv 6) j = s6.mem (s6.arrEnv 6) j := fun j ↦ by
    rw [hs10A6]; exact hs10Pres6 _ j (hs6Alloc46 6 (by decide)).2
  refine ⟨s10, _, _, _, _, Eval.seq hEp hEi, hs10Sc, hs10Nx, hs10E0, hs10E2, hs10E3, hs10E5,
    hs10E6, hs10E7, hs10E8, hs10E9, hs10A0, hs10A1, hs10A2, hs10A3, hs10Alloc46, hs10NA79,
    hs10Pres0,
    fun v j h1 h2 ↦ by rw [hM6 j]; exact hs6Own v j h1 h2,
    fun e he ↦ by rw [hM4 e, hM5 e]; exact hs6Edge e he,
    fun f ↦ by
      rw [← hs6SumR f]; refine Finset.sum_congr rfl fun e _ ↦ by rw [hM4 e.1, hM5 e.1],
    fun f ↦ by
      rw [← hs6SumN f]; refine Finset.sum_congr rfl fun e _ ↦ by rw [hM4 e.1, hM5 e.1],
    hs10Vals, by linarith, by linarith⟩

end Papers.arxiv_2608_08296
