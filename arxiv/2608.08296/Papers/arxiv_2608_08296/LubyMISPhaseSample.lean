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

public import Papers.arxiv_2608_08296.PRAMUtil
public import Papers.arxiv_2608_08296.LubyMISBucket
public import Papers.arxiv_2608_08296.LubyMISBucketArrays
public import Papers.arxiv_2608_08296.LubyMISBitRound
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Phase Sampling Loop (`lubyMISPhaseSampleProg`) for Parallel Deterministic MIS

This module composes the strict-CREW 2D bucket selector (`lubyMISBucketSelectProg`),
sorted bucket edge-array builder (`lubyMISBucketArraysProg`), and `q = ⌈log₂(4M)⌉` iterations of
the derandomized halving round (`lubyMISHalveProg`) into `lubyMISPhaseSampleProg`.

Given any nonempty graph `H` with `m_r ≥ 1` edges, `lubyMISPhaseSampleProg` outputs a 0/1
indicator array for a subset `U_q ⊆ S_{k*}` satisfying all hypotheses of `mis_edges_removed_ge`
in `O((n_r + m_r + 1) * log^2(n_r + 2))` work and `O(log^3(n_r + 2))` depth on a strict CREW PRAM.
-/

namespace Papers.arxiv_2608_08296

public section

private lemma mis_phase_arith {n_r m_r K q B M j lenST lenSS w : ℕ}
    (h2m : 2 * m_r ≤ n_r * n_r)
    (hPowK : 2 ^ K ≤ 2 * (n_r + 2)) (hKLt : K ≤ n_r + 2)
    (hMLe : M < 2 ^ K) (hq1 : 2 ^ q < 8 * M) (hj : j ≤ q) (hBLe : B ≤ K)
    (hSTLe : lenST ≤ m_r) (hSSLe : lenSS ≤ 2 * m_r)
    (hBound : 1000 * (n_r + 2) ^ 6 < 2 ^ w) :
    16 * M * lenST + 8 * 2 ^ j * (lenST * lenST + n_r * lenSS) +
      lenST * lenST + 4 * n_r * lenSS + (n_r + 1) * (n_r + 1) + 2 ^ B +
      16 * (n_r + M + 2 ^ j + lenST + lenSS + B + 2) < 2 ^ w := by
  set N := n_r + 2
  have hN2 : 2 ≤ N := by omega
  have hN2p : 1 ≤ N := by omega
  have hN_le_N2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN2p
  have hN2_le_N3 : N ^ 2 ≤ N ^ 3 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN2p
  have hN3_le_N4 : N ^ 3 ≤ N ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN2p
  have hN4_le_N5 : N ^ 4 ≤ N ^ 5 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN2p
  have hN5_le_N6 : N ^ 5 ≤ N ^ 6 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hN2p
  have h2mN2 : 2 * m_r ≤ N ^ 2 := by
    rw [sq]; exact le_trans h2m (Nat.mul_le_mul (by omega) (by omega))
  have hML : M ≤ 2 * N := by omega
  have hPowJ : 2 ^ j ≤ 16 * N := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hj; omega
  have hPowB : 2 ^ B ≤ 2 * N := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hBLe; omega
  have h1 : 16 * M * lenST ≤ 32 * N ^ 3 := by
    have ha : 16 * M ≤ 32 * N := by omega
    have hb : lenST ≤ N ^ 2 := by omega
    calc 16 * M * lenST ≤ (32 * N) * N ^ 2 := Nat.mul_le_mul ha hb
      _ = 32 * N ^ 3 := by ring
  have hSTsq : lenST * lenST ≤ N ^ 4 := by
    calc lenST * lenST ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul (by omega) (by omega)
      _ = N ^ 4 := by ring
  have hnSS : n_r * lenSS ≤ N ^ 3 := by
    calc n_r * lenSS ≤ N * N ^ 2 := Nat.mul_le_mul (by omega) (by omega)
      _ = N ^ 3 := by ring
  have h2 : 8 * 2 ^ j * (lenST * lenST + n_r * lenSS) ≤ 256 * N ^ 5 := by
    have ha : 8 * 2 ^ j ≤ 128 * N := by omega
    have hb : lenST * lenST + n_r * lenSS ≤ 2 * N ^ 4 := by omega
    calc 8 * 2 ^ j * (lenST * lenST + n_r * lenSS)
        ≤ (128 * N) * (2 * N ^ 4) := Nat.mul_le_mul ha hb
      _ = 256 * N ^ 5 := by ring
  have h3 : (n_r + 1) * (n_r + 1) ≤ N ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have h4 : 16 * (n_r + M + 2 ^ j + lenST + lenSS + B + 2) ≤ 400 * N ^ 2 := by
    have : n_r + M + 2 ^ j + lenST + lenSS + B + 2 ≤ 22 * N + 2 * N ^ 2 := by omega
    omega
  have h4nSS : 4 * n_r * lenSS = 4 * (n_r * lenSS) := by ring
  omega

/-- Strict-CREW phase sampling program: selects optimal 2D buckets `(S, T)`, constructs sorted
bucket arrays `(outDegT, E_ST, E_SS)`, runs `q = ⌈log₂(4M)⌉` derandomized halving rounds, and
outputs the final subset indicator `arr 0 = inUq`.
Inputs: `env 0 = n_r`, `arr 0 = adjOff`, `arr 1 = adjData`.
Output: `arr 0 = inUq`. -/
def lubyMISPhaseSampleProg : PRAMProg :=
  .seq (.call [.reg 0] [0, 1] [1, 2, 3, 4, 5, 6, 7] [2, 3, 4, 5, 6, 7]
    lubyMISBucketSelectProg) <|
  .seq (.call [.reg 0, .reg 7] [0, 1, 2, 4, 5, 6, 7] [8, 9] [8, 9, 10, 11, 12]
    lubyMISBucketArraysProg) <|
  .seq (.call [.mul (.const 4) (.reg 5)] [] [10, 11] [] ceilLog2Prog) <|
  .seq (.call [.add (.reg 0) (.const 1)] [] [12, 13] [] ceilLog2Prog) <|
  .seq (.setReg 14 (.const 1)) <|
  .seq (.forLoop 15 (.reg 10)
    (.seq (.call [.reg 0, .reg 5, .reg 14, .reg 12, .reg 8, .reg 9]
        [6, 9, 10, 11, 12, 8] [8, 9] [6, 9, 10, 11, 12] lubyMISHalveProg)
      (.setReg 14 (.mul (.const 2) (.reg 14))))) <|
  .copyArrReg 0 6

/-- Exact strict-CREW specification of `lubyMISPhaseSampleProg`. -/
theorem eval_lubyMISPhaseSampleProg {w n_r : ℕ} {H : SimpleGraph (Fin n_r)} [DecidableRel H.Adj]
    {s : PRAMState}
    (hw : 4 ≤ w) (hmPos : 1 ≤ H.edgeFinset.card)
    (hBound : 1000 * (n_r + 2) ^ 6 < 2 ^ w)
    (he0 : s.env 0 = n_r)
    (hFresh0 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 0))
    (hFresh1 : ¬ AllocUnder s.scope s.nextArr (s.arrEnv 1))
    (hCSR : CSRGraph H w s.mem (s.arrEnv 0) (s.arrEnv 1)) :
    let m_r := H.edgeFinset.card
    let K := Nat.clog 2 (n_r + 2)
    ∃ s' W D R T_set, ∃ (U_q : Finset (Fin n_r)) (kStar rStar q : ℕ),
      Eval .crew w lubyMISPhaseSampleProg s s' W D R T_set ∧
      s'.scope = s.scope ∧ s.nextArr < s'.nextArr ∧
      AllocUnder s.scope s.nextArr (s'.arrEnv 0) ∧
      (∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s'.mem aid idx = s.mem aid idx) ∧
      (∀ v : Fin n_r, s'.mem (s'.arrEnv 0) v.1 = if v ∈ U_q then 1 else 0) ∧
      kStar < K ∧ rStar < K ∧
      (∀ w' ∈ misBucketT H kStar rStar, max (2 ^ kStar) (2 ^ rStar) ≤ H.degree w') ∧
      m_r ≤ K ^ 2 * misA H (misBucketT H kStar rStar) (misBucketS H kStar) ∧
      4 * max (2 ^ kStar) (2 ^ rStar) ≤ 2 ^ q ∧ 2 ^ q < 8 * max (2 ^ kStar) (2 ^ rStar) ∧
      (4 * max (2 ^ kStar) (2 ^ rStar) : ℤ) *
        (misA H (misBucketT H kStar rStar) (misBucketS H kStar) : ℤ) ≤
        (2 ^ q : ℤ) *
          misPhi H (misBucketT H kStar rStar) (max (2 ^ kStar) (2 ^ rStar)) q U_q ∧
      W ≤ 600000 * (n_r + 2 * m_r + 2) * (K + 1) ^ 2 ∧
      D ≤ 70000 * (K + 1) ^ 3 := by
  intro m_r K
  have h16 : 16 ≤ 2 ^ w := by simpa using two_pow_le_of_le hw
  have hnPos : 1 ≤ n_r := by
    by_contra h0
    have hn0 : n_r = 0 := by omega
    subst hn0
    have hE0 : H.edgeFinset.card = 0 := by
      have : H.edgeFinset = ∅ := by
        ext e; simp only [Finset.notMem_empty, iff_false]
        induction e using Sym2.ind with
        | _ u _ => exact Fin.elim0 u
      simp [this]
    omega
  have h2mLe : 2 * m_r ≤ n_r * n_r := by
    change 2 * H.edgeFinset.card ≤ n_r * n_r
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges H]
    calc ∑ v : Fin n_r, H.degree v ≤ ∑ _v : Fin n_r, n_r :=
          Finset.sum_le_sum fun v _ ↦ le_of_lt (by simpa using H.degree_lt_card_verts v)
      _ = n_r * n_r := by simp
  have hKpos : 1 ≤ K := Nat.clog_pos (by omega) (by omega)
  have hPowKLe : 2 ^ K ≤ 2 * (n_r + 2) := by
    cases hK : K with
    | zero => omega
    | succ k' =>
      have hLt : 2 ^ k' < n_r + 2 :=
        (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mp (by omega : k' < Nat.clog 2 (n_r + 2))
      rw [pow_succ]; omega
  have hKLeN : K ≤ n_r + 2 := (Nat.clog_le_iff_le_pow (by omega)).mpr (le_of_lt Nat.lt_two_pow_self)
  have hN2Le6 : (n_r + 2) ^ 2 ≤ (n_r + 2) ^ 6 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hBasicBnd : n_r * n_r + 16 * (n_r + 2 * m_r + 2) < 2 ^ w := by
    have hSq : n_r * n_r ≤ (n_r + 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have hN1 : n_r + 2 ≤ (n_r + 2) ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- Step 1: `call lubyMISBucketSelectProg`
  let sc1 : PRAMState :=
    { mem := s.mem
      env := fun q ↦ ([WExpr.reg 0].map (WExpr.eval w s.mem s.arrEnv s.env)).getD q 0
      arrEnv := fun q ↦ s.arrEnv ([0, 1].getD q 0)
      scope := s.nextArr :: s.scope
      nextArr := 0 }
  rcases eval_lubyMISBucketSelectProg (s := sc1) hw hmPos (by omega)
      (by simp [sc1, he0])
      (fun hA ↦ hFresh0 (AllocUnder.of_child hA))
      (fun hA ↦ hFresh1 (AllocUnder.of_child hA)) hCSR with
    ⟨sb1, W1, D1, _, _, kStar, rStar, hEb1, _, _, hsb1E0, hsb1E1, hsb1E2, hsb1E3, hsb1E4,
      hsb1E5, hsb1E6, hkStar, hrStar, hkMax, hrMax, hsb1Al, hsb1Pres,
      hsb1Own, hsb1Deg, hsb1Ori, hsb1RevOri, hsb1InS, hsb1InT, hW1, hD1⟩
  have hCall1 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0]) (arrArgs := [0, 1])
    (retRegs := [1, 2, 3, 4, 5, 6, 7]) (retArrs := [2, 3, 4, 5, 6, 7])
    (body := lubyMISBucketSelectProg) (s := s)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_reg (by rw [he0]; omega)) hEb1
  set s1 : PRAMState :=
    { s with
      mem := sb1.mem
      env := writeRegs s.env [1, 2, 3, 4, 5, 6, 7] ((List.range 7).map sb1.env)
      arrEnv := writeRegs s.arrEnv [2, 3, 4, 5, 6, 7] ((List.range 6).map sb1.arrEnv)
      nextArr := s.nextArr + 1 }
  have hs1Nx : s1.nextArr = s.nextArr + 1 := rfl
  set S := misBucketS H kStar
  set T := misBucketT H kStar rStar
  set D_b := 2 ^ kStar
  set R_b := 2 ^ rStar
  set M := max D_b R_b
  have hGood := mis_bucket_good H hkStar hrStar hkMax hrMax
  have hMPos : 1 ≤ M := hGood.2.2.2.1
  have hMLt2K : M < 2 ^ K := max_lt (Nat.pow_lt_pow_right (by omega) hkStar)
    (Nat.pow_lt_pow_right (by omega) hrStar)
  have hInitPhi : (4 * M : ℤ) * (misA H T S : ℤ) ≤ misPhi H T M 0 S :=
    misPhi_init_ge H hGood.2.2.2.2.1 (fun w' hw' ↦ ⟨(hGood.2.2.2.2.2 w' hw').1,
      (hGood.2.2.2.2.2 w' hw').2.1⟩)
  have hs1Pres0 : ∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s1.mem aid idx = s.mem aid idx :=
    fun aid idx hNA ↦ hsb1Pres aid idx fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs1E : s1.env 0 = n_r ∧ s1.env 5 = M ∧ s1.env 6 = K ∧ s1.env 7 = 2 * m_r := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [s1, List.range_succ, he0]
    · simp [s1, List.range_succ, hsb1E4, M, D_b, R_b]
    · simp [s1, List.range_succ, hsb1E5, K]
    · simp [s1, List.range_succ, hsb1E6, m_r]
  have hs1A : s1.arrEnv 0 = s.arrEnv 0 ∧ s1.arrEnv 1 = s.arrEnv 1 ∧
      s1.arrEnv 2 = sb1.arrEnv 0 ∧ s1.arrEnv 4 = sb1.arrEnv 2 ∧ s1.arrEnv 5 = sb1.arrEnv 3 ∧
      s1.arrEnv 6 = sb1.arrEnv 4 ∧ s1.arrEnv 7 = sb1.arrEnv 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s1, List.range_succ]
  have hs1NA : ∀ q ∈ [0, 1, 2, 4, 5, 6, 7], ¬ AllocUnder s1.scope s1.nextArr (s1.arrEnv q) :=
    fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hs1A.1]; exact fun hA ↦ hFresh0 (AllocUnder.mono (by omega) hA)
      · rw [hs1A.2.1]; exact fun hA ↦ hFresh1 (AllocUnder.mono (by omega) hA)
      · rw [hs1A.2.2.1]; exact not_allocUnder_succ_of_child (hsb1Al 0 (by decide))
      · rw [hs1A.2.2.2.1]; exact not_allocUnder_succ_of_child (hsb1Al 2 (by decide))
      · rw [hs1A.2.2.2.2.1]; exact not_allocUnder_succ_of_child (hsb1Al 3 (by decide))
      · rw [hs1A.2.2.2.2.2.1]; exact not_allocUnder_succ_of_child (hsb1Al 4 (by decide))
      · rw [hs1A.2.2.2.2.2.2]; exact not_allocUnder_succ_of_child (hsb1Al 5 (by decide))
  have hs1M0 : ∀ idx, s1.mem (s1.arrEnv 0) idx = s.mem (s.arrEnv 0) idx := fun idx ↦ by
    rw [hs1A.1]; exact hs1Pres0 _ idx hFresh0
  have hs1M1 : ∀ idx, s1.mem (s1.arrEnv 1) idx = s.mem (s.arrEnv 1) idx := fun idx ↦ by
    rw [hs1A.2.1]; exact hs1Pres0 _ idx hFresh1
  have hs1CSR : CSRGraph H w s1.mem (s1.arrEnv 0) (s1.arrEnv 1) :=
    ⟨by rw [hs1M0 0]; exact hCSR.off_zero,
     fun v ↦ by rw [hs1M0 _, hs1M0 _]; exact hCSR.off_succ v,
     by rw [hs1M0 _]; exact hCSR.total_lt, hCSR.n_lt,
     fun v j a b ↦ by rw [hs1M0] at a b; rw [hs1M1 j]; exact hCSR.adj_mem v j a b,
     fun v j₁ j₂ a b c d e ↦ by
       rw [hs1M0] at a b c d; rw [hs1M1 j₁, hs1M1 j₂] at e; exact hCSR.adj_nodup v j₁ j₂ a b c d e⟩
  -- Step 2: `call lubyMISBucketArraysProg`
  let sc2 : PRAMState :=
    { mem := s1.mem
      env := fun q ↦ ([WExpr.reg 0, .reg 7].map (WExpr.eval w s1.mem s1.arrEnv s1.env)).getD q 0
      arrEnv := fun q ↦ s1.arrEnv ([0, 1, 2, 4, 5, 6, 7].getD q 0)
      scope := s1.nextArr :: s1.scope
      nextArr := 0 }
  rcases eval_lubyMISBucketArraysProg (S := S) (T := T) (s := sc2) hw hnPos (by omega)
      (by simp [sc2, hs1E.1]) (by simp [sc2, hs1E.2.2.2, m_r])
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun hA ↦ hs1NA 0 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs1NA 1 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs1NA 2 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs1NA 4 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs1NA 5 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs1NA 6 (by decide) (AllocUnder.of_child hA)
        · exact fun hA ↦ hs1NA 7 (by decide) (AllocUnder.of_child hA))
      hs1CSR
      (fun v j h1 h2 ↦ by
        change s1.mem (s1.arrEnv 0) v.1 ≤ j at h1
        change j < s1.mem (s1.arrEnv 0) (v.1 + 1) at h2
        change s1.mem (s1.arrEnv 2) j = v.1
        rw [hs1M0] at h1 h2; rw [hs1A.2.2.1]; exact hsb1Own v j h1 h2)
      (fun v j h1 h2 ↦ by
        change s1.mem (s1.arrEnv 0) v.1 ≤ j at h1
        change j < s1.mem (s1.arrEnv 0) (v.1 + 1) at h2
        have h1' : s.mem (s.arrEnv 0) v.1 ≤ j := by rwa [hs1M0] at h1
        have h2' : j < s.mem (s.arrEnv 0) (v.1 + 1) := by rwa [hs1M0] at h2
        have hEq := hsb1Ori v j h1' h2'
        dsimp only [sc2, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        rw [hs1A.2.2.2.1]; simp only [hs1M1 j]; exact hEq)
      (fun v j h1 h2 ↦ by
        change s1.mem (s1.arrEnv 0) v.1 ≤ j at h1
        change j < s1.mem (s1.arrEnv 0) (v.1 + 1) at h2
        have h1' : s.mem (s.arrEnv 0) v.1 ≤ j := by rwa [hs1M0] at h1
        have h2' : j < s.mem (s.arrEnv 0) (v.1 + 1) := by rwa [hs1M0] at h2
        have hEq := hsb1RevOri v j h1' h2'
        dsimp only [sc2, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        rw [hs1A.2.2.2.2.1]; simp only [hs1M1 j]; exact hEq)
      (fun v ↦ by change s1.mem (s1.arrEnv 6) v.1 = _; rw [hs1A.2.2.2.2.2.1]; exact hsb1InS v)
      (fun w' ↦ by change s1.mem (s1.arrEnv 7) w'.1 = _; rw [hs1A.2.2.2.2.2.2]; exact hsb1InT w')
      with
    ⟨sb2, W2, D2, _, _, lenST0, lenSS0, hEb2, _, _, hsb2E0, hsb2E1, hsb2Al, hsb2Pres,
      hsb2OutDeg, hsb2ST, hsb2SS, hW2, hD2⟩
  have hCall2 := Eval.call (mode := .crew) (w := w) (argExprs := [.reg 0, .reg 7])
    (arrArgs := [0, 1, 2, 4, 5, 6, 7]) (retRegs := [8, 9]) (retArrs := [8, 9, 10, 11, 12])
    (body := lubyMISBucketArraysProg) (s := s1)
    (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact WExpr.fits_reg (by rw [hs1E.1]; omega)
      · exact WExpr.fits_reg (by rw [hs1E.2.2.2]; omega)) hEb2
  set s2 : PRAMState :=
    { s1 with
      mem := sb2.mem
      env := writeRegs s1.env [8, 9] ((List.range 2).map sb2.env)
      arrEnv := writeRegs s1.arrEnv [8, 9, 10, 11, 12] ((List.range 5).map sb2.arrEnv)
      nextArr := s1.nextArr + 1 }
  have hs2Nx : s2.nextArr = s1.nextArr + 1 := rfl
  have hs2Pres1 :
      ∀ aid idx, ¬ AllocUnder s1.scope s1.nextArr aid → s2.mem aid idx = s1.mem aid idx :=
    fun aid idx hNA ↦ hsb2Pres aid idx fun hA ↦ hNA (AllocUnder.of_child hA)
  have hs2Pres0 : ∀ aid idx, ¬ AllocUnder s.scope s.nextArr aid → s2.mem aid idx = s.mem aid idx :=
    fun aid idx hNA ↦
      (hs2Pres1 aid idx fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans (hs1Pres0 aid idx hNA)
  have hLenST0Le : lenST0 ≤ m_r := hsb2ST.len_le_edges
  have hLenSS0Le : lenSS0 ≤ 2 * m_r := hsb2SS.len_le_two_mul_edges
  -- Step 3: `call ceilLog2Prog` on `4 * M` → `reg 10 = q`, `reg 11 = 2 ^ q`
  set q := Nat.clog 2 (4 * M)
  have hq1 : 4 * M ≤ 2 ^ q := Nat.le_pow_clog (by omega) (4 * M)
  have hq2 : 2 ^ q < 8 * M := by
    have hlt := pow_clog_lt_two_mul (k := 4 * M) (by omega)
    change 2 ^ q < 2 * (4 * M) at hlt; omega
  have hqLe : q ≤ K + 2 := by
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    have : 2 ^ (K + 2) = 4 * 2 ^ K := by rw [pow_add]; ring
    omega
  have hs2E : s2.env 0 = n_r ∧ s2.env 5 = M ∧ s2.env 8 = lenST0 ∧ s2.env 9 = lenSS0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [s2, List.range_succ, hs1E.1]
    · simp [s2, List.range_succ, hs1E.2.1]
    · simp [s2, List.range_succ, hsb2E0]
    · simp [s2, List.range_succ, hsb2E1]
  let sc3 : PRAMState :=
    { mem := s2.mem
      env := fun r ↦
        ([WExpr.mul (.const 4) (.reg 5)].map (WExpr.eval w s2.mem s2.arrEnv s2.env)).getD r 0
      arrEnv := fun r ↦ s2.arrEnv ([].getD r 0)
      scope := s2.nextArr :: s2.scope
      nextArr := 0 }
  have hsc3_0 : sc3.env 0 = 4 * M := by
    simp [sc3, hs2E.2.1]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sc3) (by omega)
      (by rw [hsc3_0]; omega) with
    ⟨sb3, W3, D3, _, _, hEb3, hsb3M, _, _, _, hsb3E0, hsb3E1, hW3, hD3, _, _⟩
  have hCall3 := Eval.call (mode := .crew) (w := w)
    (argExprs := [.mul (.const 4) (.reg 5)]) (arrArgs := [])
    (retRegs := [10, 11]) (retArrs := []) (body := ceilLog2Prog) (s := s2)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_mul (WExpr.fits_const (c := 4) (by omega))
        (WExpr.fits_reg (by rw [hs2E.2.1]; omega)) (by simp [hs2E.2.1]; omega)) hEb3
  set s3 : PRAMState :=
    { s2 with
      mem := sb3.mem
      env := writeRegs s2.env [10, 11] ((List.range 2).map sb3.env)
      arrEnv := writeRegs s2.arrEnv [] ((List.range 0).map sb3.arrEnv)
      nextArr := s2.nextArr + 1 }
  have hs3Nx : s3.nextArr = s2.nextArr + 1 := rfl
  -- Step 4: `call ceilLog2Prog` on `n_r + 1` → `reg 12 = B`, `reg 13 = 2 ^ B`
  set B := Nat.clog 2 (n_r + 1)
  have hBn : n_r ≤ 2 ^ B := le_trans (by omega) (Nat.le_pow_clog (by omega) (n_r + 1))
  have hBLeK : B ≤ K := Nat.clog_mono_right 2 (by omega)
  let sc4 : PRAMState :=
    { mem := s3.mem
      env := fun r ↦
        ([WExpr.add (.reg 0) (.const 1)].map (WExpr.eval w s3.mem s3.arrEnv s3.env)).getD r 0
      arrEnv := fun r ↦ s3.arrEnv ([].getD r 0)
      scope := s3.nextArr :: s3.scope
      nextArr := 0 }
  have hsc4_0 : sc4.env 0 = n_r + 1 := by
    simp [sc4, s3, List.range_succ, hs2E.1]
  rcases eval_ceilLog2Prog (mode := .crew) (w := w) (s := sc4) (by omega)
      (by rw [hsc4_0]; omega) with
    ⟨sb4, W4, D4, _, _, hEb4, hsb4M, _, _, _, hsb4E0, hsb4E1, hW4, hD4, _, _⟩
  have hCall4 := Eval.call (mode := .crew) (w := w)
    (argExprs := [.add (.reg 0) (.const 1)]) (arrArgs := [])
    (retRegs := [12, 13]) (retArrs := []) (body := ceilLog2Prog) (s := s3)
    (fun e he ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact WExpr.fits_add
        (WExpr.fits_reg (by simp [s3, List.range_succ, hs2E.1]; omega))
        (WExpr.fits_const (c := 1) (by omega))
        (by simp [s3, List.range_succ, hs2E.1]; omega)) hEb4
  set s4 : PRAMState :=
    { s3 with
      mem := sb4.mem
      env := writeRegs s3.env [12, 13] ((List.range 2).map sb4.env)
      arrEnv := writeRegs s3.arrEnv [] ((List.range 0).map sb4.arrEnv)
      nextArr := s3.nextArr + 1 }
  have hs4Nx : s4.nextArr = s3.nextArr + 1 := rfl
  have hs4M2 : s4.mem = s2.mem := hsb4M.trans hsb3M
  -- Step 5: `reg 14 := 1` (`pow2j = 1`)
  let s5 := s4.setReg 14 1
  have hs5Nx : s5.nextArr = s4.nextArr := rfl
  have hE5 : Eval .crew w (.setReg 14 (.const 1)) s4 s5 1 1 _ _ :=
    Eval.setReg_eq (WExpr.fits_const (c := 1) (by omega)) rfl (by funext r; rfl)
  -- Step 6: `forLoop` of `q` halving rounds
  have hs5A : s5.arrEnv 6 = sb1.arrEnv 4 ∧ s5.arrEnv 8 = sb2.arrEnv 0 ∧
      s5.arrEnv 9 = sb2.arrEnv 1 ∧ s5.arrEnv 10 = sb2.arrEnv 2 ∧
      s5.arrEnv 11 = sb2.arrEnv 3 ∧ s5.arrEnv 12 = sb2.arrEnv 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s2.arrEnv 6 = _; simp [s2, List.range_succ, hs1A.2.2.2.2.2.1]
    · change s2.arrEnv 8 = _; simp [s2, List.range_succ]
    · change s2.arrEnv 9 = _; simp [s2, List.range_succ]
    · change s2.arrEnv 10 = _; simp [s2, List.range_succ]
    · change s2.arrEnv 11 = _; simp [s2, List.range_succ]
    · change s2.arrEnv 12 = _; simp [s2, List.range_succ]
  have hs5A8NA : ¬ AllocUnder s5.scope s5.nextArr (s5.arrEnv 8) := by
    rw [hs5A.2.1]
    change ¬ AllocUnder s.scope (s.nextArr + 1 + 1 + 1 + 1) _
    exact fun hA ↦ not_allocUnder_succ_of_child (hsb2Al 0 (by decide))
      (AllocUnder.mono (by omega) hA)
  let Inv : ℕ → PRAMState → Prop := fun j st ↦
    st.scope = s.scope ∧ s5.nextArr ≤ st.nextArr ∧
    st.env 0 = n_r ∧ st.env 5 = M ∧ st.env 10 = q ∧ st.env 12 = B ∧ st.env 14 = 2 ^ j ∧
    st.arrEnv 8 = sb2.arrEnv 0 ∧
    (∀ r ∈ [6, 9, 10, 11, 12],
      AllocUnder s.scope s.nextArr (st.arrEnv r) ∧
      ¬ AllocUnder st.scope st.nextArr (st.arrEnv r)) ∧
    (∀ aid idx, ¬ AllocUnder s5.scope s5.nextArr aid → st.mem aid idx = s5.mem aid idx) ∧
    ∃ (U : Finset (Fin n_r)) (lenST lenSS : ℕ),
      st.env 8 = lenST ∧ st.env 9 = lenSS ∧ lenST ≤ m_r ∧ lenSS ≤ 2 * m_r ∧
      (∀ v : Fin n_r, st.mem (st.arrEnv 6) v.1 = if v ∈ U then 1 else 0) ∧
      MISSortedST H T U lenST st.mem (st.arrEnv 9) (st.arrEnv 10) ∧
      MISDirectedSS H U lenSS st.mem (st.arrEnv 11) (st.arrEnv 12) ∧
      (4 * M : ℤ) * (misA H T S : ℤ) ≤ (2 ^ j : ℤ) * misPhi H T M j U
  have hInv0 : Inv 0 s5 := by
    refine ⟨rfl, le_refl _,
      by simp [s5, s4, s3, List.range_succ, hs2E.1],
      by simp [s5, s4, s3, List.range_succ, hs2E.2.1],
      by simp [s5, s4, s3, List.range_succ, hsb3E0, hsc3_0, q],
      by simp [s5, s4, List.range_succ, hsb4E0, hsc4_0, B],
      by simp [s5],
      hs5A.2.1,
      fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · rw [hs5A.1]
          exact ⟨AllocUnder.of_child (hsb1Al 4 (by decide)),
            fun hA ↦ not_allocUnder_succ_of_child (hsb1Al 4 (by decide))
              (AllocUnder.mono (by omega) hA)⟩
        · rw [hs5A.2.2.1]
          exact ⟨AllocUnder.mono (by omega) (AllocUnder.of_child (hsb2Al 1 (by decide))),
            fun hA ↦ not_allocUnder_succ_of_child (hsb2Al 1 (by decide))
              (AllocUnder.mono (by omega) hA)⟩
        · rw [hs5A.2.2.2.1]
          exact ⟨AllocUnder.mono (by omega) (AllocUnder.of_child (hsb2Al 2 (by decide))),
            fun hA ↦ not_allocUnder_succ_of_child (hsb2Al 2 (by decide))
              (AllocUnder.mono (by omega) hA)⟩
        · rw [hs5A.2.2.2.2.1]
          exact ⟨AllocUnder.mono (by omega) (AllocUnder.of_child (hsb2Al 3 (by decide))),
            fun hA ↦ not_allocUnder_succ_of_child (hsb2Al 3 (by decide))
              (AllocUnder.mono (by omega) hA)⟩
        · rw [hs5A.2.2.2.2.2]
          exact ⟨AllocUnder.mono (by omega) (AllocUnder.of_child (hsb2Al 4 (by decide))),
            fun hA ↦ not_allocUnder_succ_of_child (hsb2Al 4 (by decide))
              (AllocUnder.mono (by omega) hA)⟩,
      fun _ _ _ ↦ rfl,
      S, lenST0, lenSS0,
      by simp [s5, s4, s3, List.range_succ, hs2E.2.2.1],
      by simp [s5, s4, s3, List.range_succ, hs2E.2.2.2],
      hLenST0Le, hLenSS0Le,
      fun v ↦ by
        change s4.mem (s5.arrEnv 6) v.1 = _
        rw [hs4M2, hs5A.1, hs2Pres1 _ v.1 (not_allocUnder_succ_of_child (hsb1Al 4 (by decide)))]
        exact hsb1InS v,
      by change MISSortedST H T S lenST0 s4.mem (s5.arrEnv 9) (s5.arrEnv 10)
         rw [hs4M2, hs5A.2.2.1, hs5A.2.2.2.1]; exact hsb2ST,
      by change MISDirectedSS H S lenSS0 s4.mem (s5.arrEnv 11) (s5.arrEnv 12)
         rw [hs4M2, hs5A.2.2.2.2.1, hs5A.2.2.2.2.2]; exact hsb2SS,
      by simpa using hInitPhi⟩
  let Wstep := 23000 * (n_r + 2 * m_r + 2) * (K + 1)
  let Dstep := 14000 * (K + 1) ^ 2
  have hClogLen : Nat.clog 2 (m_r + 2 * m_r + 2) ≤ 2 * K + 1 := by
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    have h1 : m_r + 2 * m_r + 2 ≤ 2 * (n_r + 2) ^ 2 := by
      have hSqEq : (n_r + 2) ^ 2 = n_r * n_r + 4 * n_r + 4 := by ring
      omega
    have h2 : n_r + 2 ≤ 2 ^ K := Nat.le_pow_clog (by omega) (n_r + 2)
    calc m_r + 2 * m_r + 2 ≤ 2 * (n_r + 2) ^ 2 := h1
      _ ≤ 2 * (2 ^ K) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h2 2)
      _ = 2 ^ (2 * K + 1) := by rw [← pow_mul, pow_succ', mul_comm K 2]
  rcases Eval.forLoop_of_inv (mode := .crew) (w := w) (var := 15) (countExpr := .reg 10)
      (body := .seq (.call [.reg 0, .reg 5, .reg 14, .reg 12, .reg 8, .reg 9]
        [6, 9, 10, 11, 12, 8] [8, 9] [6, 9, 10, 11, 12] lubyMISHalveProg)
        (.setReg 14 (.mul (.const 2) (.reg 14))))
      (s := s5)
      (WExpr.fits_reg (by
        simp [s5, s4, s3, List.range_succ, hsb3E0, hsc3_0]; omega))
      Inv (fun _ ↦ Wstep) (fun _ ↦ Dstep) (fun _ _ ↦ True) (fun _ _ ↦ True) hInv0
      (fun j hj st hI ↦ by
        have hjq : j < q := by
          simpa [s5, s4, s3, List.range_succ, hsb3E0, hsc3_0, q] using hj
        rcases hI with ⟨hSc, hNx, hE0, hE5, hE10, hE12, hE14, hA8, hArrB, hPres,
          U, lenST, lenSS, hE8, hE9, hSTLe, hSSLe, hInU, hST, hSS, hPhi⟩
        let st0 := st.setReg 15 j
        have hSt0Bnd := mis_phase_arith h2mLe hPowKLe hKLeN hMLt2K hq2 (le_of_lt hjq)
          hBLeK hSTLe hSSLe hBound
        let scH : PRAMState :=
          { mem := st0.mem
            env := fun r ↦
              ([WExpr.reg 0, .reg 5, .reg 14, .reg 12, .reg 8, .reg 9].map
                (WExpr.eval w st0.mem st0.arrEnv st0.env)).getD r 0
            arrEnv := fun r ↦ st0.arrEnv ([6, 9, 10, 11, 12, 8].getD r 0)
            scope := st0.nextArr :: st0.scope
            nextArr := 0 }
        have hOut8 : ∀ v : Fin n_r, st0.mem (st0.arrEnv 8) v.1 = misOutDegT H T v := fun v ↦ by
          change st.mem (st.arrEnv 8) v.1 = _
          rw [hA8, hPres _ v.1 (by rw [← hs5A.2.1]; exact hs5A8NA)]
          change s4.mem (sb2.arrEnv 0) v.1 = _
          rw [hs4M2]; exact hsb2OutDeg v
        rcases eval_lubyMISHalveProg (T := T) (U := U) (M := M) (j := j) (B := B) (s := scH)
            hw hBn hSt0Bnd
            (by simp [scH, st0, hE0])
            (by simp [scH, st0, hE5])
            (by simp [scH, st0, hE14])
            (by simp [scH, st0, hE12])
            (by simp [scH, st0, hE8])
            (by simp [scH, st0, hE9])
            (fun r hr ↦ by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
              · exact fun hA ↦ (hArrB 6 (by decide)).2 (AllocUnder.of_child hA)
              · exact fun hA ↦ (hArrB 9 (by decide)).2 (AllocUnder.of_child hA)
              · exact fun hA ↦ (hArrB 10 (by decide)).2 (AllocUnder.of_child hA)
              · exact fun hA ↦ (hArrB 11 (by decide)).2 (AllocUnder.of_child hA)
              · exact fun hA ↦ (hArrB 12 (by decide)).2 (AllocUnder.of_child hA)
              · exact fun hA ↦ hs5A8NA (by
                  have h1 := AllocUnder.of_child hA
                  change AllocUnder st.scope st.nextArr (st.arrEnv 8) at h1
                  rw [hSc, hA8] at h1; rw [hs5A.2.1]
                  exact AllocUnder.mono hNx h1))
            hInU hST hSS hOut8 with
          ⟨sbH, WH, DH, _, _, U', lenST', lenSS', hEbH, _, _, _, hsbHE0, hsbHE1,
            hLeST', hLeSS', hsbHAl, hsbHPres, hsbHInU, hsbHST, hsbHSS, hPhiStep, hWH, hDH⟩
        have hCallH := Eval.call (mode := .crew) (w := w)
          (argExprs := [.reg 0, .reg 5, .reg 14, .reg 12, .reg 8, .reg 9])
          (arrArgs := [6, 9, 10, 11, 12, 8]) (retRegs := [8, 9]) (retArrs := [6, 9, 10, 11, 12])
          (body := lubyMISHalveProg) (s := st0)
          (fun e he ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl
            · exact WExpr.fits_reg (by simp [st0, hE0]; omega)
            · exact WExpr.fits_reg (by simp [st0, hE5]; omega)
            · exact WExpr.fits_reg (by simp [st0, hE14]; omega)
            · exact WExpr.fits_reg (by simp [st0, hE12]; omega)
            · exact WExpr.fits_reg (by simp [st0, hE8]; omega)
            · exact WExpr.fits_reg (by simp [st0, hE9]; omega)) hEbH
        set st1 : PRAMState :=
          { st0 with
            mem := sbH.mem
            env := writeRegs st0.env [8, 9] ((List.range 2).map sbH.env)
            arrEnv := writeRegs st0.arrEnv [6, 9, 10, 11, 12] ((List.range 5).map sbH.arrEnv)
            nextArr := st0.nextArr + 1 }
        have h2j1Lt : 2 ^ (j + 1) < 2 ^ w := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.succ_le_of_lt hjq); omega
        let st2 := st1.setReg 14 (2 ^ (j + 1))
        have hEd : Eval .crew w (.setReg 14 (.mul (.const 2) (.reg 14))) st1 st2 3 3 _ _ :=
          Eval.setReg_eq
            (WExpr.fits_mul (WExpr.fits_const (c := 2) (by omega))
              (WExpr.fits_reg (by
                simp [st1, st0, List.range_succ, hE14]; omega))
              (by simpa [st1, st0, List.range_succ, hE14, ← pow_succ'] using h2j1Lt))
            (by simp [st1, st0, List.range_succ, hE14, pow_succ'])
            (by funext r; rfl)
        have hPhiNext : (4 * M : ℤ) * (misA H T S : ℤ) ≤
            (2 ^ (j + 1) : ℤ) * misPhi H T M (j + 1) U' := by
          have h1 : (2 ^ j : ℤ) * misPhi H T M j U ≤
              (2 ^ j : ℤ) * (2 * misPhi H T M (j + 1) U') :=
            mul_le_mul_of_nonneg_left hPhiStep (pow_nonneg (by omega) j)
          have h2 : (2 ^ j : ℤ) * (2 * misPhi H T M (j + 1) U') =
              (2 ^ (j + 1) : ℤ) * misPhi H T M (j + 1) U' := by rw [pow_succ]; ring
          exact le_trans hPhi (h2 ▸ h1)
        have hst0Nx : st0.nextArr = st.nextArr := rfl
        refine ⟨by omega, st2, _, _, _, _, Eval.seq hCallH hEd,
          ⟨hSc, by change s5.nextArr ≤ st.nextArr + 1; omega,
           by simp [st2, st1, st0, List.range_succ, hE0],
           by simp [st2, st1, st0, List.range_succ, hE5],
           by simp [st2, st1, st0, List.range_succ, hE10],
           by simp [st2, st1, st0, List.range_succ, hE12],
           by simp [st2],
           by change st1.arrEnv 8 = _
              simp [st1, st0, List.range_succ, hA8],
           fun r hr ↦ by
             simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
             rcases hr with rfl | rfl | rfl | rfl | rfl
             · have hE : st2.arrEnv 6 = sbH.arrEnv 0 := by
                 simp [st2, st1, List.range_succ]
               rw [hE]
               exact ⟨AllocUnder.mono (by omega) (hSc ▸ AllocUnder.of_child (hsbHAl 0 (by decide))),
                 not_allocUnder_succ_of_child (hsbHAl 0 (by decide))⟩
             · have hE : st2.arrEnv 9 = sbH.arrEnv 1 := by
                 simp [st2, st1, List.range_succ]
               rw [hE]
               exact ⟨AllocUnder.mono (by omega) (hSc ▸ AllocUnder.of_child (hsbHAl 1 (by decide))),
                 not_allocUnder_succ_of_child (hsbHAl 1 (by decide))⟩
             · have hE : st2.arrEnv 10 = sbH.arrEnv 2 := by
                 simp [st2, st1, List.range_succ]
               rw [hE]
               exact ⟨AllocUnder.mono (by omega) (hSc ▸ AllocUnder.of_child (hsbHAl 2 (by decide))),
                 not_allocUnder_succ_of_child (hsbHAl 2 (by decide))⟩
             · have hE : st2.arrEnv 11 = sbH.arrEnv 3 := by
                 simp [st2, st1, List.range_succ]
               rw [hE]
               exact ⟨AllocUnder.mono (by omega) (hSc ▸ AllocUnder.of_child (hsbHAl 3 (by decide))),
                 not_allocUnder_succ_of_child (hsbHAl 3 (by decide))⟩
             · have hE : st2.arrEnv 12 = sbH.arrEnv 4 := by
                 simp [st2, st1, List.range_succ]
               rw [hE]
               exact ⟨AllocUnder.mono (by omega) (hSc ▸ AllocUnder.of_child (hsbHAl 4 (by decide))),
                 not_allocUnder_succ_of_child (hsbHAl 4 (by decide))⟩,
           fun aid idx hNA ↦
             (hsbHPres aid idx fun hA ↦ hNA (by
               have h1 := AllocUnder.of_child hA
               change AllocUnder st.scope st.nextArr aid at h1
               rw [hSc] at h1; exact AllocUnder.mono hNx h1)).trans (hPres aid idx hNA),
           U', lenST', lenSS',
           by simp [st2, st1, List.range_succ, hsbHE0],
           by simp [st2, st1, List.range_succ, hsbHE1],
           le_trans hLeST' hSTLe, le_trans hLeSS' hSSLe,
           fun v ↦ by
             have hE : st2.arrEnv 6 = sbH.arrEnv 0 := by
               simp [st2, st1, List.range_succ]
             change sbH.mem (st2.arrEnv 6) v.1 = _; rw [hE]; exact hsbHInU v,
           by have hE1 : st2.arrEnv 9 = sbH.arrEnv 1 := by
                simp [st2, st1, List.range_succ]
              have hE2 : st2.arrEnv 10 = sbH.arrEnv 2 := by
                simp [st2, st1, List.range_succ]
              change MISSortedST H T U' lenST' sbH.mem (st2.arrEnv 9) (st2.arrEnv 10)
              rw [hE1, hE2]; exact hsbHST,
           by have hE1 : st2.arrEnv 11 = sbH.arrEnv 3 := by
                simp [st2, st1, List.range_succ]
              have hE2 : st2.arrEnv 12 = sbH.arrEnv 4 := by
                simp [st2, st1, List.range_succ]
              change MISDirectedSS H U' lenSS' sbH.mem (st2.arrEnv 11) (st2.arrEnv 12)
              rw [hE1, hE2]; exact hsbHSS,
           hPhiNext⟩,
          ?_, ?_, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
        · have hWH' : WH ≤ 22400 * (n_r + 2 * m_r + 2) * (K + 1) := by
            have hS : n_r + lenST + lenSS + 1 ≤ 2 * (n_r + 2 * m_r + 2) := by omega
            have h1 := Nat.mul_le_mul hS (by omega : B + 1 ≤ K + 1)
            have h2 := Nat.mul_le_mul_left 11200 h1
            have hEq : 11200 * (2 * (n_r + 2 * m_r + 2) * (K + 1)) =
                22400 * (n_r + 2 * m_r + 2) * (K + 1) := by ring
            have hEq0 : 11200 * (n_r + lenST + lenSS + 1) * (B + 1) =
                11200 * ((n_r + lenST + lenSS + 1) * (B + 1)) := by ring
            linarith only [hWH, h2, hEq, hEq0]
          simp only [Wstep, WExpr.cost_reg, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil]
          have hBase : 1 ≤ (n_r + 2 * m_r + 2) * (K + 1) := Nat.mul_pos (by omega) (by omega)
          have hEqW1 : 22400 * (n_r + 2 * m_r + 2) * (K + 1) =
              22400 * ((n_r + 2 * m_r + 2) * (K + 1)) := by ring
          have hEqW2 : 23000 * (n_r + 2 * m_r + 2) * (K + 1) =
              23000 * ((n_r + 2 * m_r + 2) * (K + 1)) := by ring
          linarith only [hWH', hBase, hEqW1, hEqW2]
        · have hC : Nat.clog 2 (lenST + lenSS + 2) ≤ 2 * K + 1 :=
            le_trans (Nat.clog_mono_right 2 (by omega)) hClogLen
          have hDH' : DH ≤ 12000 * (K + 1) ^ 2 + 1200 := by
            have h1 : (Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1) ≤
                2 * (K + 1) * (K + 1) :=
              Nat.mul_le_mul (by omega) (by omega)
            have h2 := Nat.mul_le_mul_left 6000 h1
            have hEq : 6000 * (2 * (K + 1) * (K + 1)) = 12000 * (K + 1) ^ 2 := by ring
            have hEq0 : 6000 * (Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1) =
                6000 * ((Nat.clog 2 (lenST + lenSS + 2) + 1) * (B + 1)) := by ring
            omega
          have hK2 : 1 ≤ (K + 1) ^ 2 := by rw [sq]; exact Nat.mul_pos (by omega) (by omega)
          simp only [Dstep, WExpr.cost_reg, List.map_cons, List.map_nil, List.foldr_cons,
              List.foldr_nil]
          omega) with
    ⟨s6, Wl, Dl, _, _, hLoop, hInvF, hWl, hDl, _, _⟩
  have hCntEq : (WExpr.reg 10).eval w s5.mem s5.arrEnv s5.env = q := by
    simp [s5, s4, s3, List.range_succ, hsb3E0, hsc3_0, q]
  rw [hCntEq] at hInvF hWl hDl
  rcases hInvF with ⟨hs6Sc, hs6Nx, _, _, _, _, _, _, hs6ArrB, hs6Pres5,
    U_q, _, _, _, _, _, _, hs6InU, _, _, hPhiFinal⟩
  let s7 := s6.setArr 0 (s6.arrEnv 6)
  have hE7 : Eval .crew w (.copyArrReg 0 6) s6 s7 1 1 (fun _ ↦ False) (fun _ ↦ False) :=
    Eval.copyArrReg 0 6 s6
  obtain ⟨Rall, Tall, hAll⟩ : ∃ R T, Eval .crew w lubyMISPhaseSampleProg s s7 _ _ R T :=
    ⟨_, _, Eval.seq hCall1 (Eval.seq hCall2 (Eval.seq hCall3
      (Eval.seq hCall4 (Eval.seq hE5 (Eval.seq hLoop hE7)))))⟩
  refine ⟨s7, _, _, Rall, Tall, U_q, kStar, rStar, q, hAll, hs6Sc,
    by change s.nextArr < s6.nextArr; change s.nextArr + 1 + 1 + 1 + 1 ≤ s6.nextArr at hs6Nx; omega,
    by change AllocUnder s.scope s.nextArr (s6.arrEnv 6); exact (hs6ArrB 6 (by decide)).1,
    fun aid idx hNA ↦
      (hs6Pres5 aid idx fun hA ↦ hNA (AllocUnder.mono (by omega) hA)).trans
        (by change s4.mem aid idx = _; rw [hs4M2]; exact hs2Pres0 aid idx hNA),
    fun v ↦ by change s6.mem (s6.arrEnv 6) v.1 = _; exact hs6InU v,
    hkStar, hrStar,
    fun w' hw' ↦ (hGood.2.2.2.2.2 w' hw').2.2,
    hGood.1, hq1, hq2,
    by simpa only [M, D_b, R_b, Nat.cast_max, Nat.cast_pow, Nat.cast_ofNat] using hPhiFinal,
    ?_, ?_⟩
  · have hSumW : ∑ _i ∈ Finset.range q, Wstep = q * Wstep := by simp
    rw [hSumW] at hWl; rw [hsc3_0] at hW3; rw [hsc4_0] at hW4
    change W1 ≤ 4000 * (n_r + 2 * m_r + 2) * (K + 1) at hW1
    change W2 ≤ 500000 * (n_r + 2 * m_r + 2) * (K + 1) at hW2
    change W3 ≤ 12 * q + 12 at hW3
    change W4 ≤ 12 * B + 12 at hW4
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_binop, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at hWl ⊢
    have hqK : q ≤ 2 * (K + 1) := by omega
    have hqW : q * Wstep ≤ 46000 * (n_r + 2 * m_r + 2) * (K + 1) ^ 2 := by
      have h1 : q * Wstep ≤ (2 * (K + 1)) * (23000 * (n_r + 2 * m_r + 2) * (K + 1)) :=
        Nat.mul_le_mul_right _ hqK
      have h2 : (2 * (K + 1)) * (23000 * (n_r + 2 * m_r + 2) * (K + 1)) =
          46000 * (n_r + 2 * m_r + 2) * (K + 1) ^ 2 := by ring
      omega
    have hK1Le2 : (n_r + 2 * m_r + 2) * (K + 1) ≤ (n_r + 2 * m_r + 2) * (K + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
    have hBase : K + 1 ≤ (n_r + 2 * m_r + 2) * (K + 1) ^ 2 :=
      le_trans (Nat.le_mul_of_pos_left _ (by omega)) hK1Le2
    have hEq1 : 4000 * (n_r + 2 * m_r + 2) * (K + 1) =
        4000 * ((n_r + 2 * m_r + 2) * (K + 1)) := by ring
    have hEq2 : 500000 * (n_r + 2 * m_r + 2) * (K + 1) =
        500000 * ((n_r + 2 * m_r + 2) * (K + 1)) := by ring
    have hEq3 : 600000 * (n_r + 2 * m_r + 2) * (K + 1) ^ 2 =
        600000 * ((n_r + 2 * m_r + 2) * (K + 1) ^ 2) := by ring
    have hEq4 : 46000 * (n_r + 2 * m_r + 2) * (K + 1) ^ 2 =
        46000 * ((n_r + 2 * m_r + 2) * (K + 1) ^ 2) := by ring
    linarith only [hW1, hW2, hW3, hW4, hWl, hqW, hqK, hBLeK, hK1Le2, hBase, hKpos,
      hEq1, hEq2, hEq3, hEq4]
  · have hSumD : ∑ _i ∈ Finset.range q, Dstep = q * Dstep := by simp
    rw [hSumD] at hDl; rw [hsc3_0] at hD3; rw [hsc4_0] at hD4
    change D1 ≤ 2500 * (K + 1) ^ 2 + 1500 at hD1
    change D2 ≤ 20000 * (K + 1) + 900 at hD2
    change D3 ≤ 12 * q + 12 at hD3
    change D4 ≤ 12 * B + 12 at hD4
    simp only [WExpr.cost_const, WExpr.cost_reg, WExpr.cost_binop, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil] at hDl ⊢
    have hqK : q ≤ 2 * (K + 1) := by omega
    have hqD : q * Dstep ≤ 28000 * (K + 1) ^ 3 := by
      have h1 : q * Dstep ≤ (2 * (K + 1)) * (14000 * (K + 1) ^ 2) := Nat.mul_le_mul_right _ hqK
      have h2 : (2 * (K + 1)) * (14000 * (K + 1) ^ 2) = 28000 * (K + 1) ^ 3 := by ring
      omega
    have hK1Le2 : K + 1 ≤ (K + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hK2Le3 : (K + 1) ^ 2 ≤ (K + 1) ^ 3 := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h8 : 8 ≤ (K + 1) ^ 3 := by
      have h23 : 2 ^ 3 ≤ (K + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have hM0 : max 1 0 = 1 := rfl
    have hM1 : max 1 1 = 1 := rfl
    have hM2 : max (1 + 1 + 1) 0 = 3 := rfl
    rw [hM0, hM1, hM2]
    linarith only [hD1, hD2, hD3, hD4, hDl, hqD, hqK, hBLeK, hK1Le2, hK2Le3, h8, hKpos]

end

end Papers.arxiv_2608_08296
