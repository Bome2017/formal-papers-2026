module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.GeneratorsPSBSGS
public import Papers.arxiv_2606_23162.GeneratorsPSRadix
public import Papers.arxiv_2606_23162.GeneratorsPSSplitBoxLeft
public import Papers.arxiv_2606_23162.HandleOracle
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Right Table `S_R⁻¹` and Combined Balanced Split-Box Builder (`buildSplitBoxProg`)

Completes the balanced square-root subgroup split-box builder on top of
`GeneratorsPSSplitBoxLeft.lean`:

1. `splitBoxRightProg`: computes inverse generators `(a_s ^ d)⁻¹` and `a_j⁻¹` (`j > s`) via
   `ramPowProg` (using `g ^ |H| = 1`) and builds `S_R⁻¹` (`arrSRK`/`arrSRV`, length `< 2 B + 2`)
   via `buildRadixTableProg`.
2. `buildSplitBoxProg`: dispatches `t = 0` (`|H| = 1`) vs `t ≥ 1` (`isqrtProg` → `splitBoxFindProg`
   → `splitBoxLeftProg` → `splitBoxRightProg`), with both magma-independent universal bounds
   (`buildSplitBoxProg_bounds`) and full group-correctness (`buildSplitBoxProg_spec`).

## Main definitions

* `buildSplitBoxProg`.

## Main results

* `buildSplitBoxProg_isDetFS`, `buildSplitBoxProg_bounds`, `buildSplitBoxProg_spec`.
-/

public section

namespace Papers.arxiv_2606_23162

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

private theorem ne_of_lt_100 {r t : ℕ} (hr : r < 100) (ht : 100 ≤ t) : r ≠ t := by omega

private theorem ne_of_out_t1 {r t : ℕ} (hr : r < 110 ∨ r ≥ 125) (ht1 : 110 ≤ t) (ht2 : t < 125) :
    r ≠ t := by omega

/-! ### Right Table `S_R⁻¹` Builder (`splitBoxRightProg`) -/

private def splitBoxRightInvLoop : RAMStmt :=
  forUpProg regT2_0 regT2_1 (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx))
    (ramSeq
      [ .assign regT2_2 (.add (.add (.reg regSplitIdx) (.const 1)) (.reg regT2_0)),
        .assign regT2_3 (.load arrGen (.reg regT2_2)),
        ramPowProg regId regT2_3 regT2_12 regBitsB2 regT2_4 regT1_0 regT1_1 regT1_2 regT1_3,
        .store arrRad (.add (.reg regT2_0) (.const 1)) (.load arrK (.reg regT2_2)),
        .store arrRadGen (.add (.reg regT2_0) (.const 1)) (.reg regT2_4) ])

private def splitBoxRightProg : RAMStmt :=
  ramSeq
    [ .assign regT2_12 (.sub (.reg regHSize) (.const 1)),
      .assign regT2_0 (.load arrGen (.reg regSplitIdx)),
      ramPowProg regId regT2_0 regSplitD regBitsB2 regT2_11 regT1_0 regT1_1 regT1_2 regT1_3,
      ramPowProg regId regT2_11 regT2_12 regBitsB2 regT2_0 regT1_0 regT1_1 regT1_2 regT1_3,
      .store arrRad (.const 0) (.reg regSplitQ),
      .store arrRadGen (.const 0) (.reg regT2_0),
      splitBoxRightInvLoop,
      .assign regT2_11 (.sub (.reg regT) (.reg regSplitIdx)),
      buildRadixTableProg arrSRK arrSRV regT2_11 regLenR ]

private theorem splitBoxRightProg_isDetFS : splitBoxRightProg.IsDetFS :=
  ⟨trivial, trivial, ramPowProg_isDetFS .., ramPowProg_isDetFS .., trivial, trivial,
   forUpProg_isDetFS ⟨trivial, trivial, ramPowProg_isDetFS .., trivial, trivial⟩,
   trivial, buildRadixTableProg_isDetFS ..⟩

private theorem splitBoxRightInvLoop_bounds {G : Type} {op : G → G → G}
    (O : DetHandleOracle G op) (s₀ : RAMState) (ω₀ : O.Ω) :
    let res := splitBoxRightInvLoop.execDetH O s₀ ω₀
    let rem := s₀.regs regT - 1 - s₀.regs regSplitIdx
    let bits2 := s₀.regs regBitsB2
    res.1.arrs arrRad 0 = s₀.arrs arrRad 0 ∧
    (∀ k < rem, res.1.arrs arrRad (k + 1) = s₀.arrs arrK (s₀.regs regSplitIdx + 1 + k)) ∧
    (∀ a, a ≠ arrRad → a ≠ arrRadGen → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 110, res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ rem * (35 * bits2 + 50) + 15 ∧
    res.2.2.2 ≤ rem * (2 * bits2) := by
  set t := s₀.regs regT
  set s := s₀.regs regSplitIdx
  set rem := t - 1 - s
  set bits2 := s₀.regs regBitsB2
  let body : RAMStmt := ramSeq
    [ .assign regT2_2 (.add (.add (.reg regSplitIdx) (.const 1)) (.reg regT2_0)),
      .assign regT2_3 (.load arrGen (.reg regT2_2)),
      ramPowProg regId regT2_3 regT2_12 regBitsB2 regT2_4 regT1_0 regT1_1 regT1_2 regT1_3,
      .store arrRad (.add (.reg regT2_0) (.const 1)) (.load arrK (.reg regT2_2)),
      .store arrRadGen (.add (.reg regT2_0) (.const 1)) (.reg regT2_4) ]
  let Inv (k : ℕ) (u : RAMState) (_ : O.Ω) : Prop :=
    u.arrs arrRad 0 = s₀.arrs arrRad 0 ∧
    (∀ j < k, u.arrs arrRad (j + 1) = s₀.arrs arrK (s + 1 + j)) ∧
    (∀ a, a ≠ arrRad → a ≠ arrRadGen → u.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 110 ∨ r = regT2_12) → u.regs r = s₀.regs r)
  have hL := forUpProg_detH_spec O (by decide : regT2_0 ≠ regT2_1)
    (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)) body s₀ ω₀ Inv
    (35 * bits2 + 42) (2 * bits2)
    ⟨by simp, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => by simp, fun r hr => by
      have h0 : r ≠ regT2_0 := by
        rcases hr with h | h <;> (have : regT2_0 = 125 := rfl; have : regT2_12 = 137 := rfl; omega)
      have h1 : r ≠ regT2_1 := by
        rcases hr with h | h <;> (have : regT2_1 = 126 := rfl; have : regT2_12 = 137 := rfl; omega)
      simp [RAMState.setReg_regs_ne _ h0, RAMState.setReg_regs_ne _ h1]⟩
    (fun k u ω _ hI hL ⟨hR0, hRad, hArr, hReg⟩ => by
      have huS : u.regs regSplitIdx = s := hReg regSplitIdx (Or.inl (by decide))
      have huBi : u.regs regBitsB2 = bits2 := hReg regBitsB2 (Or.inl (by decide))
      set uPre := (u.setReg regT2_2 (s + 1 + k)).setReg regT2_3 (u.arrs arrGen (s + 1 + k))
      have hPow := ramPowProg_bounds O (regId := regId) (regBase := regT2_3) (regExp := regT2_12)
        (regBits := regBitsB2) (regRes := regT2_4) (regCur := regT1_0) (regE := regT1_1)
        (regI := regT1_2) (regILim := regT1_3) (by decide) uPre ω
      rcases hrP : (ramPowProg regId regT2_3 regT2_12 regBitsB2 regT2_4 regT1_0 regT1_1 regT1_2
        regT1_3).execDetH O uPre ω with ⟨uP, ωP, cP, qP⟩
      rw [hrP] at hPow; dsimp only at hPow
      obtain ⟨hPArr, hPReg, hPc, hPq⟩ := hPow
      have huPreBi : uPre.regs regBitsB2 = bits2 := by
        rw [← huBi]; simp [uPre]
      rw [huPreBi] at hPc hPq
      have huP0 : uP.regs regT2_0 = k :=
        (hPReg regT2_0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by rw [← hI]; simp [uPre])
      have huP1 : uP.regs regT2_1 = RAMExpr.eval s₀
          (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)) :=
        (hPReg regT2_1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by rw [← hL]; simp [uPre])
      have huP2 : uP.regs regT2_2 = s + 1 + k :=
        (hPReg regT2_2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by simp [uPre])
      have huPK : uP.arrs arrK (s + 1 + k) = s₀.arrs arrK (s + 1 + k) := by
        rw [hPArr]; simp only [uPre, RAMState.setReg_arrs]
        exact congrFun (hArr arrK (by decide) (by decide)) _
      have hbody_eq : body.execDetH O u ω =
          ((uP.setArr arrRad (k + 1) (s₀.arrs arrK (s + 1 + k))).setArr arrRadGen (k + 1)
            (uP.regs regT2_4), ωP, 20 + cP, qP) := by
        simp only [body, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_assign,
          execDetH_store, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
          RAMExpr.cost_add, huS, hI, RAMState.setReg_regs_same, RAMState.setReg_arrs,
          show (u.setReg regT2_2 (s + 1 + k)).setReg regT2_3 (u.arrs arrGen (s + 1 + k)) =
            uPre from rfl,
          hrP, huP0, huP2, huPK, RAMState.setArr_regs, zero_add, add_zero]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
      rw [hbody_eq]; dsimp only
      refine ⟨by simp [huP0], by simp [huP1],
        ⟨by simp only [RAMState.setReg_arrs,
              RAMState.setArr_arrs_ne_arr _ (by decide : arrRad ≠ arrRadGen),
              RAMState.setArr_arrs_ne_idx _ _ (Nat.succ_ne_zero k).symm, hPArr, uPre]
            exact hR0,
         fun j hj => by
           simp only [RAMState.setReg_arrs,
             RAMState.setArr_arrs_ne_arr _ (by decide : arrRad ≠ arrRadGen)]
           by_cases hjk : j = k
           · subst hjk; rw [RAMState.setArr_arrs_same]
           · rw [RAMState.setArr_arrs_ne_idx _ _ (by omega : j + 1 ≠ k + 1), hPArr]
             simp only [uPre, RAMState.setReg_arrs]; exact hRad j (by omega),
         fun a ha1 ha2 => by
           ext i; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha2,
             RAMState.setArr_arrs_ne_arr _ ha1, hPArr, uPre]
           exact congrFun (hArr a ha1 ha2) i,
         fun r hr => by
           have h0 : r ≠ regT2_0 := by
             have : regT2_0 = 125 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have h2 : r ≠ regT2_2 := by
             have : regT2_2 = 127 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have h3 : r ≠ regT2_3 := by
             have : regT2_3 = 128 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have h4 : r ≠ regT2_4 := by
             have : regT2_4 = 129 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have ht10 : r ≠ regT1_0 := by
             have : regT1_0 = 110 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have ht11 : r ≠ regT1_1 := by
             have : regT1_1 = 111 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have ht12 : r ≠ regT1_2 := by
             have : regT1_2 = 112 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have ht13 : r ≠ regT1_3 := by
             have : regT1_3 = 113 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           simp only [RAMState.setReg_regs_ne _ h0, RAMState.setArr_regs]
           exact (hPReg r h4 ht10 ht11 ht12 ht13).trans (by
             simp only [uPre, RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h2]
             exact hReg r hr)⟩,
        by omega, hPq⟩)
  have hev : RAMExpr.eval s₀ (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)) = rem := rfl
  rw [hev] at hL
  obtain ⟨hR0, hRad, hArr, hReg⟩ := hL.2.2.1
  refine ⟨hR0, hRad, hArr, fun r hr => hReg r (Or.inl hr), ?_, hL.2.2.2.2⟩
  have hc := hL.2.2.2.1
  have hcost5 : (RAMExpr.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)).cost = 5 := rfl
  rw [hcost5] at hc
  have hmul : rem * (35 * bits2 + 42 + 7) ≤ rem * (35 * bits2 + 50) :=
    Nat.mul_le_mul_left rem (by omega)
  dsimp only [splitBoxRightInvLoop, body, rem, bits2, t, s] at hc hmul ⊢
  omega

private theorem splitBoxRightProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s₀ : RAMState) (ω₀ : O.Ω)
    (hs : s₀.regs regSplitIdx < s₀.regs regT)
    (hK : ∀ j < s₀.regs regT, 1 ≤ s₀.arrs arrK j)
    (hQ1 : 1 ≤ s₀.regs regSplitQ) :
    let res := splitBoxRightProg.execDetH O s₀ ω₀
    let t := s₀.regs regT
    let s := s₀.regs regSplitIdx
    let bits2 := s₀.regs regBitsB2
    let lenR := s₀.regs regSplitQ * ∏ k ∈ Finset.range (t - 1 - s), s₀.arrs arrK (s + 1 + k)
    res.1.regs regLenR = lenR ∧
    (∀ a, a ≠ arrSRK → a ≠ arrSRV → a ≠ arrRad → a ≠ arrRadGen → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 110, r ≠ regLenR → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ (t - 1 - s) * (35 * bits2 + 50) + 70 * bits2 + 42 * lenR + 35 * (t - s) + 120 ∧
    res.2.2.2 ≤ (t - 1 - s) * (2 * bits2) + 4 * bits2 + (lenR - 1) := by
  set t := s₀.regs regT
  set s := s₀.regs regSplitIdx
  set bits2 := s₀.regs regBitsB2
  set Q := s₀.regs regSplitQ
  set rem := t - 1 - s
  set lenR := Q * ∏ k ∈ Finset.range rem, s₀.arrs arrK (s + 1 + k)
  set s1 := (s₀.setReg regT2_12 (s₀.regs regHSize - 1)).setReg regT2_0 (s₀.arrs arrGen s)
  have hP1 := ramPowProg_bounds O (regId := regId) (regBase := regT2_0) (regExp := regSplitD)
    (regBits := regBitsB2) (regRes := regT2_11) (regCur := regT1_0) (regE := regT1_1)
    (regI := regT1_2) (regILim := regT1_3) (by decide) s1 ω₀
  rcases hr1 : (ramPowProg regId regT2_0 regSplitD regBitsB2 regT2_11 regT1_0 regT1_1 regT1_2
    regT1_3).execDetH O s1 ω₀ with ⟨s2, ω2, c2, q2⟩
  rw [hr1] at hP1; dsimp only at hP1
  have hs1Bi : s1.regs regBitsB2 = bits2 := by simp [s1, bits2]
  rw [hs1Bi] at hP1
  have hP2 := ramPowProg_bounds O (regId := regId) (regBase := regT2_11) (regExp := regT2_12)
    (regBits := regBitsB2) (regRes := regT2_0) (regCur := regT1_0) (regE := regT1_1)
    (regI := regT1_2) (regILim := regT1_3) (by decide) s2 ω2
  rcases hr2 : (ramPowProg regId regT2_11 regT2_12 regBitsB2 regT2_0 regT1_0 regT1_1 regT1_2
    regT1_3).execDetH O s2 ω2 with ⟨s3, ω3, c3, q3⟩
  rw [hr2] at hP2; dsimp only at hP2
  have hs2Bi : s2.regs regBitsB2 = bits2 :=
    (hP1.2.1 regBitsB2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1Bi
  rw [hs2Bi] at hP2
  have hs3Reg : ∀ r < 110, s3.regs r = s₀.regs r := fun r hr =>
    (hP2.2.1 r
      (by have : regT2_0 = 125 := rfl; omega) (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))).trans
      ((hP1.2.1 r
        (by have : regT2_11 = 136 := rfl; omega) (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
        (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
        (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
        (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))).trans
        (by simp only [s1, RAMState.setReg_regs_ne _
          (by have : regT2_0 = 125 := rfl; omega : r ≠ regT2_0),
              RAMState.setReg_regs_ne _ (by have : regT2_12 = 137 := rfl; omega : r ≠ regT2_12)]))
  have hs3Arr : s3.arrs = s₀.arrs := hP2.1.trans (hP1.1.trans (by simp [s1]))
  set s4 := (s3.setArr arrRad 0 Q).setArr arrRadGen 0 (s3.regs regT2_0)
  have hs4Reg : ∀ r < 110, s4.regs r = s₀.regs r := fun r hr => by
    simp only [s4, RAMState.setArr_regs]; exact hs3Reg r hr
  have hInv := splitBoxRightInvLoop_bounds O s4 ω3
  rcases hr3 : splitBoxRightInvLoop.execDetH O s4 ω3 with ⟨s5, ω5, c5, q5⟩
  rw [hr3] at hInv; dsimp only at hInv
  have hs4T : s4.regs regT = t := hs4Reg regT (by decide)
  have hs4S : s4.regs regSplitIdx = s := hs4Reg regSplitIdx (by decide)
  have hs4Bi : s4.regs regBitsB2 = bits2 := hs4Reg regBitsB2 (by decide)
  have hs4K : s4.arrs arrK = s₀.arrs arrK := by
    ext i; simp only [s4, RAMState.setArr_arrs_ne_arr _ (by decide : arrK ≠ arrRadGen),
      RAMState.setArr_arrs_ne_arr _ (by decide : arrK ≠ arrRad), hs3Arr]
  have hs4R0 : s4.arrs arrRad 0 = Q := by
    simp only [s4, RAMState.setArr_arrs_ne_arr _ (by decide : arrRad ≠ arrRadGen),
      RAMState.setArr_arrs_same]
  rw [hs4T, hs4S, hs4Bi, hs4K, hs4R0] at hInv
  obtain ⟨hs5R0, hs5Rk, hs5Arr, hs5Reg, hc5, hq5⟩ := hInv
  set s6 := s5.setReg regT2_11 (t - s)
  have hrad6 : ∀ j < s6.regs regT2_11, 1 ≤ s6.arrs arrRad j := by
    intro j hj
    simp only [s6, RAMState.setReg_regs_same, RAMState.setReg_arrs] at hj ⊢
    cases j with
    | zero => rw [hs5R0]; exact hQ1
    | succ k => rw [hs5Rk k (by omega)]; exact hK (s + 1 + k) (by omega)
  have hprod6 : ∏ j ∈ Finset.range (s6.regs regT2_11), s6.arrs arrRad j = lenR := by
    simp only [s6, RAMState.setReg_regs_same, RAMState.setReg_arrs]
    have hsub : t - s = rem + 1 := by omega
    rw [hsub, Finset.prod_range_succ', mul_comm, hs5R0]
    congr 1
    exact Finset.prod_congr rfl fun k hk => hs5Rk k (Finset.mem_range.mp hk)
  have hRad := buildRadixTableProg_bounds O (arrOutK := arrSRK) (arrOutV := arrSRV)
    (regM := regT2_11) (regLen := regLenR)
    (by decide) (by decide) (by decide) (by decide) s6 ω5 hrad6
  rcases hr4 : (buildRadixTableProg arrSRK arrSRV regT2_11 regLenR).execDetH O s6 ω5
    with ⟨s7, ω7, c7, q7⟩
  rw [hr4] at hRad; dsimp only at hRad
  rw [hprod6] at hRad
  have hs6M : s6.regs regT2_11 = t - s := RAMState.setReg_regs_same _ _ _
  rw [hs6M] at hRad
  obtain ⟨hs7Len, hs7Arr, hs7Reg, hc7, hq7⟩ := hRad
  have hfull : splitBoxRightProg.execDetH O s₀ ω₀ =
      (s7, ω7, 7 + (c2 + (c3 + (6 + (c5 + (4 + c7))))), q2 + (q3 + (q5 + q7))) := by
    have hs3Q : s3.regs regSplitQ = Q := hs3Reg regSplitQ (by decide)
    have hs5T : s5.regs regT = t := (hs5Reg regT (by decide)).trans hs4T
    have hs5S : s5.regs regSplitIdx = s := (hs5Reg regSplitIdx (by decide)).trans hs4S
    have hs0S : s₀.regs regSplitIdx = s := rfl
    simp only [splitBoxRightProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
      execDetH_assign, execDetH_store, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load,
      RAMExpr.eval_sub, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
      RAMExpr.cost_sub, RAMState.setReg_regs_ne _ (by decide : regSplitIdx ≠ regT2_12),
      RAMState.setReg_arrs, hs0S,
      show (s₀.setReg regT2_12 (s₀.regs regHSize - 1)).setReg regT2_0 (s₀.arrs arrGen s) = s1
        from rfl,
      hr1, hr2, hs3Q, RAMState.setArr_regs,
      show (s3.setArr arrRad 0 Q).setArr arrRadGen 0 (s3.regs regT2_0) = s4 from rfl, hr3, hs5T,
      hs5S, show s5.setReg regT2_11 (t - s) = s6 from rfl, hr4, zero_add]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
  rw [hfull]; dsimp only
  refine ⟨hs7Len,
    fun a h1 h2 h3 h4 =>
      (hs7Arr a h1 h2).trans (by
        simp only [s6, RAMState.setReg_arrs]
        exact (hs5Arr a h3 h4).trans (by
          ext i; simp only [s4, RAMState.setArr_arrs_ne_arr _ h4, RAMState.setArr_arrs_ne_arr _ h3,
            hs3Arr])),
    fun r hr hrR =>
      (hs7Reg r (Or.inl (by omega)) hrR).trans (by
        rw [RAMState.setReg_regs_ne _ (by have : regT2_11 = 136 := rfl; omega : r ≠ regT2_11)]
        exact (hs5Reg r hr).trans (hs4Reg r hr)),
    by have hc2 : c2 ≤ 35 * bits2 + 20 := hP1.2.2.1
       have hc3 : c3 ≤ 35 * bits2 + 20 := hP2.2.2.1
       dsimp only [t, s, bits2, rem, lenR] at hc5 hc7 hc2 hc3 ⊢; omega,
    by have hq2 : q2 ≤ 2 * bits2 := hP1.2.2.2
       have hq3 : q3 ≤ 2 * bits2 := hP2.2.2.2
       dsimp only [t, s, bits2, rem, lenR] at hq5 hq7 hq2 hq3 ⊢; omega⟩

private theorem splitBoxRightInvLoop_spec {G : Type} [CommGroup G]
    (O : DetHandleOracle G (· * ·)) (s₀ : RAMState) (ω₀ : O.Ω) (inv : GenPSInv O s₀ ω₀)
    (hs : s₀.regs regSplitIdx < inv.t)
    (hM_bits : s₀.regs regHSize - 1 < 2 ^ s₀.regs regBitsB2)
    (hT2_12 : s₀.regs regT2_12 = s₀.regs regHSize - 1)
    (hR0 : s₀.arrs arrRad 0 = s₀.regs regSplitQ)
    (hG0 : O.decode ω₀ (s₀.arrs arrRadGen 0) =
      some ((inv.a ⟨s₀.regs regSplitIdx, hs⟩ ^ s₀.regs regSplitD)⁻¹)) :
    let res := splitBoxRightInvLoop.execDetH O s₀ ω₀
    let s := s₀.regs regSplitIdx
    let rem := inv.t - 1 - s
    (∀ j < rem + 1, res.1.arrs arrRad j = splitRadR (extNat inv.K) s (s₀.regs regSplitQ) j) ∧
    (∀ j < rem + 1, O.decode res.2.1 (res.1.arrs arrRadGen j) =
      some (splitGenR (extElem inv.a) s (s₀.regs regSplitD) j)) ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
    (∀ a, a ≠ arrRad → a ≠ arrRadGen → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 110, res.1.regs r = s₀.regs r) := by
  set s := s₀.regs regSplitIdx
  set rem := inv.t - 1 - s
  set bits2 := s₀.regs regBitsB2
  set M := s₀.regs regHSize
  have hM_pos : 1 ≤ M := by
    rw [show M = ∏ i : Fin inv.t, inv.K i from inv.hHSize]
    exact Finset.one_le_prod fun i _ => by have := inv.hK2 i; omega
  have hInv_pow : ∀ i : Fin inv.t, (inv.a i) ^ (M - 1) = (inv.a i)⁻¹ := by
    intro i
    have hmem : inv.a i ∈ inv.subgroup := by
      let hK : ∀ j, 0 < inv.K j := fun j => by have := inv.hK2 j; omega
      exact ⟨monomialGen inv.K inv.L hK i, evalHom_monomialGen inv.K inv.L hK inv.a inv.hrel i⟩
    have h1 := inv.pow_prod_K_eq_one hmem
    rw [← inv.hHSize] at h1
    have hsub : M - 1 + 1 = M := by omega
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hsub, h1])
  let body : RAMStmt := ramSeq
    [ .assign regT2_2 (.add (.add (.reg regSplitIdx) (.const 1)) (.reg regT2_0)),
      .assign regT2_3 (.load arrGen (.reg regT2_2)),
      ramPowProg regId regT2_3 regT2_12 regBitsB2 regT2_4 regT1_0 regT1_1 regT1_2 regT1_3,
      .store arrRad (.add (.reg regT2_0) (.const 1)) (.load arrK (.reg regT2_2)),
      .store arrRadGen (.add (.reg regT2_0) (.const 1)) (.reg regT2_4) ]
  let Inv (k : ℕ) (u : RAMState) (ω : O.Ω) : Prop :=
    (∀ j < k + 1, u.arrs arrRad j = splitRadR (extNat inv.K) s (s₀.regs regSplitQ) j) ∧
    (∀ j < k + 1, O.decode ω (u.arrs arrRadGen j) =
      some (splitGenR (extElem inv.a) s (s₀.regs regSplitD) j)) ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode ω h = some g) ∧
    (∀ a, a ≠ arrRad → a ≠ arrRadGen → u.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 110 ∨ r = regT2_12) → u.regs r = s₀.regs r)
  have hL := forUpProg_detH_spec O (by decide : regT2_0 ≠ regT2_1)
    (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)) body s₀ ω₀ Inv
    (35 * bits2 + 42) (2 * bits2)
    ⟨fun j hj => by
       have hj0 : j = 0 := by omega
       subst hj0; simp [splitRadR_eq, hR0],
     fun j hj => by
       have hj0 : j = 0 := by omega
       subst hj0; simpa [splitGenR_eq, extElem_eq, hs] using hG0,
     fun _ _ h => h, fun _ _ _ => by simp, fun r hr => by
       have h0 : r ≠ regT2_0 := by
         rcases hr with h | h <;> (have : regT2_0 = 125 := rfl; have : regT2_12 = 137 := rfl; omega)
       have h1 : r ≠ regT2_1 := by
         rcases hr with h | h <;> (have : regT2_1 = 126 := rfl; have : regT2_12 = 137 := rfl; omega)
       simp [RAMState.setReg_regs_ne _ h0, RAMState.setReg_regs_ne _ h1]⟩
    (fun k u ω hk_lt hI hL ⟨hRad, hGenR, hMono, hArr, hReg⟩ => by
      have hk_rem : k < rem := by simpa [inv.hT, rem, s] using hk_lt
      have hkt : s + 1 + k < inv.t := by omega
      have huS : u.regs regSplitIdx = s := hReg regSplitIdx (Or.inl (by decide))
      have huId : u.regs regId = s₀.regs regId := hReg regId (Or.inl (by decide))
      have hu12 : u.regs regT2_12 = M - 1 := (hReg regT2_12 (Or.inr rfl)).trans hT2_12
      have huBi : u.regs regBitsB2 = bits2 := hReg regBitsB2 (Or.inl (by decide))
      have huGen : u.arrs arrGen (s + 1 + k) = s₀.arrs arrGen (s + 1 + k) :=
        congrFun (hArr arrGen (by decide) (by decide)) _
      set uPre := (u.setReg regT2_2 (s + 1 + k)).setReg regT2_3 (s₀.arrs arrGen (s + 1 + k))
      have huPre12 : uPre.regs regT2_12 = M - 1 := by
        rw [← hu12]; simp [uPre]
      have huPreBi : uPre.regs regBitsB2 = bits2 := by
        rw [← huBi]; simp [uPre]
      have hPow := ramPowProg_spec O (regId := regId) (regBase := regT2_3) (regExp := regT2_12)
        (regBits := regBitsB2) (regRes := regT2_4) (regCur := regT1_0) (regE := regT1_1)
        (regI := regT1_2) (regILim := regT1_3) (by decide) uPre ω (inv.a ⟨s + 1 + k, hkt⟩)
        (by simp only [uPre, RAMState.setReg_regs_ne _ (by decide : regId ≠ regT2_3),
              RAMState.setReg_regs_ne _ (by decide : regId ≠ regT2_2), huId]
            exact hMono _ _ inv.hId)
        (by dsimp only [uPre]; rw [RAMState.setReg_regs_same]
            exact hMono _ _ (inv.hGen ⟨s + 1 + k, hkt⟩))
        (by rw [huPre12, huPreBi]; exact hM_bits)
      rcases hrP : (ramPowProg regId regT2_3 regT2_12 regBitsB2 regT2_4 regT1_0 regT1_1 regT1_2
        regT1_3).execDetH O uPre ω with ⟨uP, ωP, cP, qP⟩
      rw [hrP] at hPow; dsimp only at hPow
      obtain ⟨hPRes, hPMono, hPArr, hPReg, hPc, hPq⟩ := hPow
      rw [huPre12, hInv_pow ⟨s + 1 + k, hkt⟩] at hPRes
      rw [huPreBi] at hPc hPq
      have huP0 : uP.regs regT2_0 = k :=
        (hPReg regT2_0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by rw [← hI]; simp [uPre])
      have huP1 : uP.regs regT2_1 = RAMExpr.eval s₀
          (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)) :=
        (hPReg regT2_1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by rw [← hL]; simp [uPre])
      have huP2 : uP.regs regT2_2 = s + 1 + k :=
        (hPReg regT2_2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by simp [uPre])
      have huPK : uP.arrs arrK (s + 1 + k) = inv.K ⟨s + 1 + k, hkt⟩ := by
        rw [hPArr]; simp only [uPre, RAMState.setReg_arrs]
        rw [congrFun (hArr arrK (by decide) (by decide)) _]
        exact inv.hKarr ⟨s + 1 + k, hkt⟩
      have hbody_eq : body.execDetH O u ω =
          ((uP.setArr arrRad (k + 1) (inv.K ⟨s + 1 + k, hkt⟩)).setArr arrRadGen (k + 1)
            (uP.regs regT2_4), ωP, 20 + cP, qP) := by
        simp only [body, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, execDetH_assign,
          execDetH_store, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
          RAMExpr.cost_add, huS, hI, huGen, RAMState.setReg_regs_same, RAMState.setReg_arrs,
          show (u.setReg regT2_2 (s + 1 + k)).setReg regT2_3 (s₀.arrs arrGen (s + 1 + k)) =
            uPre from rfl,
          hrP, huP0, huP2, huPK, RAMState.setArr_regs, zero_add, add_zero]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
      rw [hbody_eq]; dsimp only
      refine ⟨by simp [huP0], by simp [huP1],
        ⟨fun j hj => by
           simp only [RAMState.setReg_arrs,
             RAMState.setArr_arrs_ne_arr _ (by decide : arrRad ≠ arrRadGen)]
           by_cases hje : j = k + 1
           · subst hje
             rw [RAMState.setArr_arrs_same]
             have hsum : s + (k + 1) = s + 1 + k := by omega
             have hlt' : s + (k + 1) < inv.t := by omega
             simp only [splitRadR_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
               extNat_eq, hlt', ↓reduceDIte]
             congr 1; exact Fin.ext hsum.symm
           · rw [RAMState.setArr_arrs_ne_idx _ _ hje, hPArr]
             simp only [uPre, RAMState.setReg_arrs]; exact hRad j (by omega),
         fun j hj => by
           simp only [RAMState.setReg_arrs]
           by_cases hje : j = k + 1
           · subst hje
             rw [RAMState.setArr_arrs_same]
             have hsum : s + (k + 1) = s + 1 + k := by omega
             have hlt' : s + (k + 1) < inv.t := by omega
             simp only [splitGenR_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
               extElem_eq, hlt', ↓reduceDIte]
             convert hPRes using 2; congr 2; exact Fin.ext hsum
           · rw [RAMState.setArr_arrs_ne_idx _ _ hje,
               RAMState.setArr_arrs_ne_arr _ (by decide : arrRadGen ≠ arrRad), hPArr]
             simp only [uPre, RAMState.setReg_arrs]
             exact hPMono _ _ (hGenR j (by omega)),
         fun h g hg => hPMono h g (hMono h g hg),
         fun a ha1 ha2 => by
           ext i; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha2,
             RAMState.setArr_arrs_ne_arr _ ha1, hPArr, uPre]
           exact congrFun (hArr a ha1 ha2) i,
         fun r hr => by
           have h0 : r ≠ regT2_0 := by
             have : regT2_0 = 125 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have h2 : r ≠ regT2_2 := by
             have : regT2_2 = 127 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have h3 : r ≠ regT2_3 := by
             have : regT2_3 = 128 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have h4 : r ≠ regT2_4 := by
             have : regT2_4 = 129 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have ht10 : r ≠ regT1_0 := by
             have : regT1_0 = 110 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have ht11 : r ≠ regT1_1 := by
             have : regT1_1 = 111 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have ht12 : r ≠ regT1_2 := by
             have : regT1_2 = 112 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           have ht13 : r ≠ regT1_3 := by
             have : regT1_3 = 113 := rfl; have : regT2_12 = 137 := rfl
             rcases hr with h | h <;> omega
           simp only [RAMState.setReg_regs_ne _ h0, RAMState.setArr_regs]
           exact (hPReg r h4 ht10 ht11 ht12 ht13).trans (by
             simp only [uPre, RAMState.setReg_regs_ne _ h3, RAMState.setReg_regs_ne _ h2]
             exact hReg r hr)⟩,
        by omega, hPq⟩)
  have hev : RAMExpr.eval s₀ (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)) = rem := by
    simp [inv.hT, rem, s]
  rw [hev] at hL
  obtain ⟨hRad, hGenR, hMono, hArr, hReg⟩ := hL.2.2.1
  exact ⟨hRad, hGenR, hMono, hArr, fun r hr => hReg r (Or.inl hr)⟩

private theorem splitBoxRightProg_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    (s₀ : RAMState) (ω₀ : O.Ω) (inv : GenPSInv O s₀ ω₀)
    (hs : s₀.regs regSplitIdx < inv.t)
    (hdK : s₀.regs regSplitD ≤ inv.K ⟨s₀.regs regSplitIdx, hs⟩)
    (hQ1 : 1 ≤ s₀.regs regSplitQ)
    (hM_bits : s₀.regs regHSize < 2 ^ s₀.regs regBitsB2) :
    let res := splitBoxRightProg.execDetH O s₀ ω₀
    let s := s₀.regs regSplitIdx
    let d := s₀.regs regSplitD
    let Q := s₀.regs regSplitQ
    let lenR := Q * ∏ k ∈ Finset.range (inv.t - 1 - s), extNat inv.K (s + 1 + k)
    res.1.regs regLenR = lenR ∧
    (∀ codeR < lenR,
      O.decode res.2.1 (res.1.arrs arrSRK codeR) =
        some (mixedRadixProd (splitRadR (extNat inv.K) s Q) (splitGenR (extElem inv.a) s d)
          (inv.t - s) codeR) ∧
      res.1.arrs arrSRV codeR = codeR) ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
    (∀ a, a ≠ arrSRK → a ≠ arrSRV → a ≠ arrRad → a ≠ arrRadGen → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 110, r ≠ regLenR → res.1.regs r = s₀.regs r) := by
  set s := s₀.regs regSplitIdx
  set d := s₀.regs regSplitD
  set Q := s₀.regs regSplitQ
  set M := s₀.regs regHSize
  set bits2 := s₀.regs regBitsB2
  set lenR := Q * ∏ k ∈ Finset.range (inv.t - 1 - s), extNat inv.K (s + 1 + k)
  have hs' : s < inv.t := hs
  have hM_pos : 1 ≤ M := by
    rw [show M = ∏ i : Fin inv.t, inv.K i from inv.hHSize]
    exact Finset.one_le_prod fun i _ => by have := inv.hK2 i; omega
  have hd_bits : d < 2 ^ bits2 := by
    have hKs_le : inv.K ⟨s, hs⟩ ≤ M := by
      rw [show M = ∏ i : Fin inv.t, inv.K i from inv.hHSize]
      have h1 : 1 ≤ ∏ i ∈ Finset.univ.erase ⟨s, hs⟩, inv.K i :=
        Finset.one_le_prod fun i _ => by have := inv.hK2 i; omega
      rw [← Finset.mul_prod_erase Finset.univ inv.K (Finset.mem_univ ⟨s, hs⟩)]
      exact Nat.le_mul_of_pos_right _ h1
    have hdK' : d ≤ inv.K ⟨s, hs⟩ := hdK
    have hMb : M < 2 ^ bits2 := hM_bits
    omega
  have hM1_bits : M - 1 < 2 ^ bits2 := by omega
  have hpow_inv : (inv.a ⟨s, hs⟩ ^ d) ^ (M - 1) = (inv.a ⟨s, hs⟩ ^ d)⁻¹ := by
    let hK : ∀ j, 0 < inv.K j := fun j => by have := inv.hK2 j; omega
    have hmem : inv.a ⟨s, hs⟩ ∈ inv.subgroup :=
      ⟨monomialGen inv.K inv.L hK ⟨s, hs⟩,
       evalHom_monomialGen inv.K inv.L hK inv.a inv.hrel ⟨s, hs⟩⟩
    have hmemd : inv.a ⟨s, hs⟩ ^ d ∈ inv.subgroup := Subgroup.pow_mem _ hmem d
    have h1 := inv.pow_prod_K_eq_one hmemd
    rw [← inv.hHSize] at h1
    have hsub : M - 1 + 1 = M := by omega
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hsub, h1])
  set s1 := (s₀.setReg regT2_12 (M - 1)).setReg regT2_0 (s₀.arrs arrGen s)
  have hs1Id : s1.regs regId = s₀.regs regId := by simp [s1]
  have hs1D : s1.regs regSplitD = d := by simp [s1, d]
  have hs1Bi : s1.regs regBitsB2 = bits2 := by simp [s1, bits2]
  have hs112 : s1.regs regT2_12 = M - 1 := by simp [s1]
  have hP1 := ramPowProg_spec O (regId := regId) (regBase := regT2_0) (regExp := regSplitD)
    (regBits := regBitsB2) (regRes := regT2_11) (regCur := regT1_0) (regE := regT1_1)
    (regI := regT1_2) (regILim := regT1_3) (by decide) s1 ω₀ (inv.a ⟨s, hs⟩)
    (by rw [hs1Id]; exact inv.hId)
    (by dsimp only [s1]; rw [RAMState.setReg_regs_same]; exact inv.hGen ⟨s, hs⟩)
    (by rw [hs1D, hs1Bi]; exact hd_bits)
  rcases hr1 : (ramPowProg regId regT2_0 regSplitD regBitsB2 regT2_11 regT1_0 regT1_1 regT1_2
    regT1_3).execDetH O s1 ω₀ with ⟨s2, ω2, c2, q2⟩
  rw [hr1] at hP1; dsimp only at hP1
  obtain ⟨hP1R, hP1M, hP1A, hP1Reg, _, _⟩ := hP1
  rw [hs1D] at hP1R
  have hs212 : s2.regs regT2_12 = M - 1 :=
    (hP1Reg regT2_12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs112
  have hs2Bi : s2.regs regBitsB2 = bits2 :=
    (hP1Reg regBitsB2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1Bi
  have hs2Id : s2.regs regId = s₀.regs regId :=
    (hP1Reg regId (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs1Id
  have hP2 := ramPowProg_spec O (regId := regId) (regBase := regT2_11) (regExp := regT2_12)
    (regBits := regBitsB2) (regRes := regT2_0) (regCur := regT1_0) (regE := regT1_1)
    (regI := regT1_2) (regILim := regT1_3) (by decide) s2 ω2 (inv.a ⟨s, hs⟩ ^ d)
    (by rw [hs2Id]; exact hP1M _ _ inv.hId) hP1R (by rw [hs212, hs2Bi]; exact hM1_bits)
  rcases hr2 : (ramPowProg regId regT2_11 regT2_12 regBitsB2 regT2_0 regT1_0 regT1_1 regT1_2
    regT1_3).execDetH O s2 ω2 with ⟨s3, ω3, c3, q3⟩
  rw [hr2] at hP2; dsimp only at hP2
  obtain ⟨hP2R, hP2M, hP2A, hP2Reg, _, _⟩ := hP2
  rw [hs212, hpow_inv] at hP2R
  have hs3Reg : ∀ r < 110, s3.regs r = s₀.regs r := fun r hr =>
    (hP2Reg r
      (by have : regT2_0 = 125 := rfl; omega) (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
      (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))).trans
      ((hP1Reg r
        (by have : regT2_11 = 136 := rfl; omega) (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
        (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
        (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))
        (ne_of_out_t1 (Or.inl hr) (by decide) (by decide))).trans
        (by simp only [s1, RAMState.setReg_regs_ne _
          (by have : regT2_0 = 125 := rfl; omega : r ≠ regT2_0),
              RAMState.setReg_regs_ne _ (by have : regT2_12 = 137 := rfl; omega : r ≠ regT2_12)]))
  have hs3Arr : s3.arrs = s₀.arrs := hP2A.trans (hP1A.trans (by simp [s1]))
  have hs312 : s3.regs regT2_12 = M - 1 :=
    (hP2Reg regT2_12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs212
  set s4 := (s3.setArr arrRad 0 Q).setArr arrRadGen 0 (s3.regs regT2_0)
  have hs4Reg : ∀ r < 110, s4.regs r = s₀.regs r := fun r hr => by
    simp only [s4, RAMState.setArr_regs]; exact hs3Reg r hr
  have hMono3 : ∀ h g, O.decode ω₀ h = some g → O.decode ω3 h = some g :=
    fun h g hg => hP2M h g (hP1M h g hg)
  let inv4 : GenPSInv O s4 ω3 :=
    { t := inv.t, K := inv.K, L := inv.L, a := inv.a, hK2 := inv.hK2, hLlt := inv.hLlt,
      hLzero := inv.hLzero, hrel := inv.hrel, hinj := inv.hinj,
      hId := by rw [hs4Reg regId (by decide)]; exact hMono3 _ _ inv.hId,
      hT := (hs4Reg regT (by decide)).trans inv.hT,
      hHSize := (hs4Reg regHSize (by decide)).trans inv.hHSize,
      hGen := fun i => by
        simp only [s4, RAMState.setArr_arrs_ne_arr _ (by decide : arrGen ≠ arrRadGen),
          RAMState.setArr_arrs_ne_arr _ (by decide : arrGen ≠ arrRad), hs3Arr]
        exact hMono3 _ _ (inv.hGen i),
      hKarr := fun i => by
        simp only [s4, RAMState.setArr_arrs_ne_arr _ (by decide : arrK ≠ arrRadGen),
          RAMState.setArr_arrs_ne_arr _ (by decide : arrK ≠ arrRad), hs3Arr]
        exact inv.hKarr i,
      hLFarr := fun i j hij => by
        simp only [s4, RAMState.setArr_regs, hs3Reg regBitsB2 (by decide),
          RAMState.setArr_arrs_ne_arr _ (by decide : arrLFlat ≠ arrRadGen),
          RAMState.setArr_arrs_ne_arr _ (by decide : arrLFlat ≠ arrRad), hs3Arr]
        exact inv.hLFarr i j hij }
  have hLoop := splitBoxRightInvLoop_spec O s4 ω3 inv4
    (by simpa [s4, hs3Reg regSplitIdx (by decide)] using hs)
    (by simpa [s4, hs3Reg regHSize (by decide), hs3Reg regBitsB2 (by decide)] using hM1_bits)
    (by simpa [s4, hs3Reg regHSize (by decide)] using hs312)
    (by simp [s4, hs3Reg regSplitQ (by decide), RAMState.setArr_arrs_same, Q])
    (by simp only [s4, RAMState.setArr_regs, hs3Reg regSplitIdx (by decide),
        hs3Reg regSplitD (by decide), RAMState.setArr_arrs_same]; exact hP2R)
  rcases hr3 : splitBoxRightInvLoop.execDetH O s4 ω3 with ⟨s5, ω5, c5, q5⟩
  rw [hr3] at hLoop; dsimp only at hLoop
  have hs4Idx : s4.regs regSplitIdx = s := hs4Reg regSplitIdx (by decide)
  have hs4D : s4.regs regSplitD = d := hs4Reg regSplitD (by decide)
  have hs4Q : s4.regs regSplitQ = Q := hs4Reg regSplitQ (by decide)
  rw [hs4Idx, hs4D, hs4Q] at hLoop
  obtain ⟨hs5Rad, hs5Gen, hs5Mono, hs5Arr, hs5Reg⟩ := hLoop
  dsimp only [inv4] at hs5Rad hs5Gen
  set s6 := s5.setReg regT2_11 (inv.t - s)
  have hrad6 : ∀ j < s6.regs regT2_11, 1 ≤ s6.arrs arrRad j := by
    intro j hj
    simp only [s6, RAMState.setReg_regs_same, RAMState.setReg_arrs] at hj ⊢
    rw [hs5Rad j (by omega)]; simp only [splitRadR_eq]
    split_ifs with h0
    · exact hQ1
    · have hjt : s + j < inv.t := by omega
      have hK2j : 2 ≤ inv.K ⟨s + j, hjt⟩ := inv.hK2 ⟨s + j, hjt⟩
      simp only [extNat_eq, hjt, ↓reduceDIte]; omega
  have hgen6 : ∀ j < s6.regs regT2_11,
      O.decode ω5 (s6.arrs arrRadGen j) = some (splitGenR (extElem inv.a) s d j) := by
    intro j hj
    simp only [s6, RAMState.setReg_regs_same, RAMState.setReg_arrs] at hj ⊢
    exact hs5Gen j (by omega)
  have hRad := buildRadixTableProg_spec O (arrOutK := arrSRK) (arrOutV := arrSRV)
    (regM := regT2_11) (regLen := regLenR)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    s6 ω5 (splitGenR (extElem inv.a) s d)
    (by rw [RAMState.setReg_regs_ne _ (by decide : regId ≠ regT2_11),
            hs5Reg regId (by decide), hs4Reg regId (by decide)]
        exact hs5Mono _ _ (hMono3 _ _ inv.hId)) hrad6 hgen6
  rcases hr4 : (buildRadixTableProg arrSRK arrSRV regT2_11 regLenR).execDetH O s6 ω5
    with ⟨s7, ω7, c7, q7⟩
  rw [hr4] at hRad; dsimp only at hRad
  have hs6M : s6.regs regT2_11 = inv.t - s := RAMState.setReg_regs_same _ _ _
  have hprod6 : ∏ j ∈ Finset.range (s6.regs regT2_11), s6.arrs arrRad j = lenR := by
    rw [hs6M]
    have hcongr : ∏ j ∈ Finset.range (inv.t - s), s6.arrs arrRad j =
        ∏ j ∈ Finset.range (inv.t - s), splitRadR (extNat inv.K) s Q j :=
      Finset.prod_congr rfl fun j hj => by
        simp only [s6, RAMState.setReg_arrs]
        exact hs5Rad j (by have := Finset.mem_range.mp hj; omega)
    rw [hcongr, splitRadR_prod inv.K hs']
  rw [hprod6, hs6M] at hRad
  obtain ⟨hs7Len, hs7Tab, hs7Mono, hs7Arr, hs7Reg, _, _⟩ := hRad
  have hprod_congr : ∀ code,
      mixedRadixProd (s6.arrs arrRad) (splitGenR (extElem inv.a) s d) (inv.t - s) code =
      mixedRadixProd (splitRadR (extNat inv.K) s Q) (splitGenR (extElem inv.a) s d) (inv.t - s) code
      := by
    intro code
    simp only [mixedRadixProd_eq]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjt : j < inv.t - s := Finset.mem_range.mp hj
    congr 1; simp only [mixedRadixDigit_eq]
    simp only [s6, RAMState.setReg_arrs, hs5Rad j (by omega)]
    congr 2
    exact Finset.prod_congr rfl fun i hi => hs5Rad i (by have := Finset.mem_range.mp hi; omega)
  have hfull : splitBoxRightProg.execDetH O s₀ ω₀ =
      (s7, ω7, 7 + (c2 + (c3 + (6 + (c5 + (4 + c7))))), q2 + (q3 + (q5 + q7))) := by
    have hs3Q : s3.regs regSplitQ = Q := hs3Reg regSplitQ (by decide)
    have hs5T : s5.regs regT = inv.t := (hs5Reg regT (by decide)).trans
      ((hs4Reg regT (by decide)).trans inv.hT)
    have hs5S : s5.regs regSplitIdx = s := (hs5Reg regSplitIdx (by decide)).trans hs4Idx
    have hs0S : s₀.regs regSplitIdx = s := rfl
    have hs0M : s₀.regs regHSize = M := rfl
    simp only [splitBoxRightProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
      execDetH_assign, execDetH_store, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load,
      RAMExpr.eval_sub, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
      RAMExpr.cost_sub, RAMState.setReg_regs_ne _ (by decide : regSplitIdx ≠ regT2_12),
      RAMState.setReg_arrs, hs0S, hs0M,
      show (s₀.setReg regT2_12 (M - 1)).setReg regT2_0 (s₀.arrs arrGen s) = s1 from rfl, hr1,
      hr2, hs3Q, RAMState.setArr_regs,
      show (s3.setArr arrRad 0 Q).setArr arrRadGen 0 (s3.regs regT2_0) = s4 from rfl, hr3, hs5T,
      hs5S, show s5.setReg regT2_11 (inv.t - s) = s6 from rfl, hr4, zero_add]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
  rw [hfull]; dsimp only
  refine ⟨hs7Len,
    fun codeR hc => by simpa [hprod_congr codeR] using hs7Tab codeR hc,
    fun h g hg => hs7Mono h g (hs5Mono h g (hMono3 h g hg)),
    fun a h1 h2 h3 h4 =>
      (hs7Arr a h1 h2).trans (by
        simp only [s6, RAMState.setReg_arrs]
        exact (hs5Arr a h3 h4).trans (by
          ext i; simp only [s4, RAMState.setArr_arrs_ne_arr _ h4, RAMState.setArr_arrs_ne_arr _ h3,
            hs3Arr])),
    fun r hr hrR =>
      (hs7Reg r (Or.inl (by omega)) hrR).trans (by
        rw [RAMState.setReg_regs_ne _ (by have : regT2_11 = 136 := rfl; omega : r ≠ regT2_11)]
        exact (hs5Reg r hr).trans (hs4Reg r hr))⟩

/-! ### Combined `buildSplitBoxProg` and Both Bounds & Group-Correctness Specs -/

private def splitBoxZeroProg : RAMStmt :=
  ramSeq
    [ .assign regLenL (.const 1),
      .assign regLenR (.const 1),
      .assign regBitsL (.const 1),
      .store arrSLK (.const 0) (.reg regId),
      .store arrSLV (.const 0) (.const 0),
      .store arrSRK (.const 0) (.reg regId),
      .store arrSRV (.const 0) (.const 0) ]

private def splitBoxPosProg : RAMStmt :=
  ramSeq
    [ isqrtProg regHSize regBitsB2 regSplitS regT1_0 regT1_1 regT1_2 regT1_3,
      .assign regSplitS (.add (.reg regSplitS) (.const 1)),
      splitBoxFindProg,
      splitBoxLeftProg,
      splitBoxRightProg ]

/-- Balanced split-box builder (`S_L` sorted in `arrSLK`/`arrSLV`, `S_R⁻¹` in `arrSRK`/`arrSRV`).
Handles both `t = 0` (`|H| = 1`) and `t ≥ 1` (`2 ≤ |H| ≤ B²`). -/
def buildSplitBoxProg : RAMStmt :=
  .ite (.eq (.reg regT) (.const 0)) splitBoxZeroProg splitBoxPosProg

/-- `buildSplitBoxProg` is `.oracleMul`-only (`IsDetFS`). -/
theorem buildSplitBoxProg_isDetFS : buildSplitBoxProg.IsDetFS :=
  ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
   ⟨(isqrtProg_isPure ..).isDetFS, trivial, splitBoxFindProg_isPure.isDetFS,
    splitBoxLeftProg_isDetFS, splitBoxRightProg_isDetFS⟩⟩

/-- Magma-independent universal query, step, and arithmetic bounds for `buildSplitBoxProg`. -/
theorem buildSplitBoxProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s₀ : RAMState) (ω₀ : O.Ω) (hA : GenPSArith s₀) :
    let res := buildSplitBoxProg.execDetH O s₀ ω₀
    let B := s₀.regs regPSB
    let bitsB := s₀.regs regBitsB
    let bits2 := s₀.regs regBitsB2
    SplitBoxArith res.1 ∧
    (∀ a, a ≠ arrSLK → a ≠ arrSLV → a ≠ arrSRK → a ≠ arrSRV →
      a ≠ arrSortTK → a ≠ arrSortTV → a ≠ arrRad → a ≠ arrRadGen → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 100, res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤
      (bitsB + 2) * (240 * B + 320) + 35 * bits2 * bits2 + 300 * bits2 + 200 * B + 420 ∧
    res.2.2.2 ≤ 4 * B + 2 * bits2 * bits2 + 4 * bits2 + 4 := by
  set B := s₀.regs regPSB
  set bitsB := s₀.regs regBitsB
  set bits2 := s₀.regs regBitsB2
  set t := s₀.regs regT
  by_cases ht0 : t = 0
  · set sf := ((((((s₀.setReg regLenL 1).setReg regLenR 1).setReg regBitsL 1).setArr
        arrSLK 0 (s₀.regs regId)).setArr arrSLV 0 0).setArr
        arrSRK 0 (s₀.regs regId)).setArr arrSRV 0 0
    have hzero : buildSplitBoxProg.execDetH O s₀ ω₀ = (sf, ω₀, 21, 0) := by
      simp only [buildSplitBoxProg, splitBoxZeroProg, ramSeq_cons_cons, ramSeq_singleton,
        execDetH_ite, execDetH_seq, execDetH_assign, execDetH_store, RAMExpr.eval_const,
        RAMExpr.eval_reg, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq,
        show s₀.regs regT = 0 from ht0, ↓reduceIte, ite_one_ne_zero, RAMState.setArr_regs,
        RAMState.setReg_regs_ne _ (by decide : regId ≠ regBitsL),
        RAMState.setReg_regs_ne _ (by decide : regId ≠ regLenR),
        RAMState.setReg_regs_ne _ (by decide : regId ≠ regLenL), sf, add_zero]
    rw [hzero]; dsimp only
    have hR100 : ∀ r < 100, sf.regs r = s₀.regs r := fun r hr => by
      simp only [sf, RAMState.setArr_regs,
        RAMState.setReg_regs_ne _ (by have : regBitsL = 106 := rfl; omega : r ≠ regBitsL),
        RAMState.setReg_regs_ne _ (by have : regLenR = 105 := rfl; omega : r ≠ regLenR),
        RAMState.setReg_regs_ne _ (by have : regLenL = 104 := rfl; omega : r ≠ regLenL)]
    have hsfK : sf.arrs arrK = s₀.arrs arrK := by
      ext i; simp [sf]
    have hLenL : sf.regs regLenL = 1 := by simp [sf]
    have hLenR : sf.regs regLenR = 1 := by simp [sf]
    have hBitsL : sf.regs regBitsL = 1 := by simp [sf]
    have hA' : GenPSArith sf :=
      ⟨by rw [hR100 regPSB (by decide)]; exact hA.hB1,
       by rw [hR100 regPSB (by decide), hR100 regBitsB (by decide)]; exact hA.hBbits,
       by rw [hR100 regB2 (by decide), hR100 regPSB (by decide)]; exact hA.hB2,
       by rw [hR100 regB2 (by decide), hR100 regBitsB2 (by decide)]; exact hA.hB2bits,
       fun i hi => by rw [hR100 regT (by decide)] at hi; omega,
       by rw [hR100 regHSize (by decide), hR100 regT (by decide), hsfK]; exact hA.hHSize,
       by rw [hR100 regHSize (by decide), hR100 regB2 (by decide)]; exact hA.hHle,
       by rw [hR100 regT (by decide), hR100 regBitsB2 (by decide)]; exact hA.ht_lt⟩
    refine ⟨⟨hA', by omega, by rw [hR100 regPSB (by decide)]; omega,
        by omega, by rw [hR100 regPSB (by decide)]; omega,
        by rw [hR100 regBitsB (by decide)]; omega, by rw [hLenL, hBitsL]; norm_num,
        fun _ => ⟨hLenL, hLenR, hBitsL⟩,
        fun h => by rw [hR100 regT (by decide)] at h; omega,
        fun h => by rw [hR100 regT (by decide)] at h; omega,
        fun h => by rw [hR100 regT (by decide)] at h; omega,
        fun h => by rw [hR100 regT (by decide)] at h; omega,
        fun h => by rw [hR100 regT (by decide)] at h; omega,
        fun h => by rw [hR100 regT (by decide)] at h; omega,
        fun i j hij hj => by
          rw [hLenL] at hj
          have hij' : i = j := by omega
          subst hij'; exact le_rfl⟩,
      fun a h1 h2 h3 h4 _ _ _ _ => by
        ext i; dsimp only [sf]
        simp only [RAMState.setArr_arrs_ne_arr _ h4, RAMState.setArr_arrs_ne_arr _ h3,
          RAMState.setArr_arrs_ne_arr _ h2, RAMState.setArr_arrs_ne_arr _ h1, RAMState.setReg_arrs],
      hR100, by omega, by omega⟩
  · have ht_pos : 0 < t := by omega
    have hSqH := RAMStmt.execDetH_pure O
      (p := isqrtProg regHSize regBitsB2 regSplitS regT1_0 regT1_1 regT1_2 regT1_3)
      (isqrtProg_isPure ..) s₀ ω₀
    have hSqP := isqrtProg_spec (regIn := regHSize) (regBits := regBitsB2) (regLo := regSplitS)
      (regHi := regT1_0) (regMid := regT1_1) (regI := regT1_2) (regILim := regT1_3) (by decide) s₀
      (lt_of_le_of_lt hA.hHle hA.hB2bits)
    set s1 := (isqrtProg regHSize regBitsB2 regSplitS regT1_0 regT1_1 regT1_2 regT1_3
      |>.execPure s₀).1
    set c1 := (isqrtProg regHSize regBitsB2 regSplitS regT1_0 regT1_1 regT1_2 regT1_3
      |>.execPure s₀).2
    set s2 := s1.setReg regSplitS (Nat.sqrt (s₀.regs regHSize) + 1)
    have hs2R100 : ∀ r < 100, s2.regs r = s₀.regs r := fun r hr =>
      (RAMState.setReg_regs_ne _ (ne_of_lt_100 hr (by decide : 100 ≤ regSplitS)) _).trans
        (hSqP.2.2.1 r (ne_of_lt_100 hr (by decide)) (ne_of_lt_100 hr (by decide))
          (ne_of_lt_100 hr (by decide)) (ne_of_lt_100 hr (by decide)) (ne_of_lt_100 hr (by decide)))
    have hs2Arr : s2.arrs = s₀.arrs := (RAMState.setReg_arrs _ _ _).trans hSqP.2.1
    have hs2A : GenPSArith s2 :=
      ⟨by rw [hs2R100 regPSB (by decide)]; exact hA.hB1,
       by rw [hs2R100 regPSB (by decide), hs2R100 regBitsB (by decide)]; exact hA.hBbits,
       by rw [hs2R100 regB2 (by decide), hs2R100 regPSB (by decide)]; exact hA.hB2,
       by rw [hs2R100 regB2 (by decide), hs2R100 regBitsB2 (by decide)]; exact hA.hB2bits,
       fun i hi => by rw [hs2R100 regT (by decide)] at hi; rw [hs2Arr]; exact hA.hK2 i hi,
       by rw [hs2Arr, hs2R100 regHSize (by decide), hs2R100 regT (by decide)]; exact hA.hHSize,
       by rw [hs2R100 regHSize (by decide), hs2R100 regB2 (by decide)]; exact hA.hHle,
       by rw [hs2R100 regT (by decide), hs2R100 regBitsB2 (by decide)]; exact hA.ht_lt⟩
    have hFindH := RAMStmt.execDetH_pure O splitBoxFindProg_isPure s2 ω₀
    have hFindP := splitBoxFindProg_spec s2 hs2A
      (by rw [hs2R100 regT (by decide)]; exact ht_pos)
      (by rw [hs2R100 regHSize (by decide)]; exact RAMState.setReg_regs_same _ _ _)
    set s3 := (splitBoxFindProg.execPure s2).1
    set c3 := (splitBoxFindProg.execPure s2).2
    rw [hs2Arr, hs2R100 regT (by decide), hs2R100 regPSB (by decide),
      hs2R100 regBitsB (by decide)] at hFindP
    obtain ⟨hs_lt, hPL_eq, hd1, hdK, hQ1, hKs_dQ, hLenL1, hLenL_lt, hLenR1, hLenR_lt,
      hBitsL_eq, hLenL_bits, hs3Arr, hs3R100, hc3⟩ := hFindP
    set sIdx := s3.regs regSplitIdx
    set P_L := s3.regs regPrefL
    set d := s3.regs regSplitD
    set Q := s3.regs regSplitQ
    have hLeft := splitBoxLeftProg_bounds O s3 ω₀
      (fun j hj => by rw [hs3Arr]; have := hA.hK2 j (lt_trans hj hs_lt); omega)
      hd1 (by rw [hs3Arr]; exact hPL_eq) hLenL_bits
    rcases hrL : splitBoxLeftProg.execDetH O s3 ω₀ with ⟨s4, ω4, c4, q4⟩
    rw [hrL] at hLeft; dsimp only at hLeft
    rw [hBitsL_eq] at hLeft
    obtain ⟨hs4LenL, hs4Sort, hs4Arr, hs4Reg, hc4, hq4⟩ := hLeft
    have hs4R100 : ∀ r < 100, s4.regs r = s₀.regs r := fun r hr =>
      (hs4Reg r (by omega) (ne_of_lt_100 hr (by decide))).trans
        ((hs3R100 r hr).trans (hs2R100 r hr))
    have hs4K : s4.arrs arrK = s₀.arrs arrK :=
      (hs4Arr arrK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (congrFun hs3Arr arrK)
    have hs4Idx : s4.regs regSplitIdx = sIdx := hs4Reg regSplitIdx (by decide) (by decide)
    have hs4Q : s4.regs regSplitQ = Q := hs4Reg regSplitQ (by decide) (by decide)
    have hRight := splitBoxRightProg_bounds O s4 ω4
      (by rw [hs4Idx, hs4R100 regT (by decide)]; exact hs_lt)
      (fun j hj => by rw [hs4R100 regT (by decide)] at hj; rw [hs4K]; have := hA.hK2 j hj; omega)
      (by rw [hs4Q]; exact hQ1)
    rcases hrR : splitBoxRightProg.execDetH O s4 ω4 with ⟨s5, ω5, c5, q5⟩
    rw [hrR] at hRight; dsimp only at hRight
    rw [hs4R100 regT (by decide), hs4Idx, hs4R100 regBitsB2 (by decide), hs4Q, hs4K] at hRight
    obtain ⟨hs5LenR, hs5Arr, hs5Reg, hc5, hq5⟩ := hRight
    have hpos_eq : buildSplitBoxProg.execDetH O s₀ ω₀ =
        (s5, ω5, 3 + (c1 + (4 + (c3 + (c4 + c5)))), q4 + q5) := by
      simp only [buildSplitBoxProg, splitBoxPosProg, ramSeq_cons_cons, ramSeq_singleton,
        execDetH_ite, execDetH_seq, execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
        RAMExpr.eval_add, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg,
        RAMExpr.cost_add, RAMExpr.cost_eq, show s₀.regs regT = t from rfl, ht0, ↓reduceIte,
        ite_zero_ne_zero, hSqH, hSqP.1,
        show s1.setReg regSplitS (Nat.sqrt (s₀.regs regHSize) + 1) = s2 from rfl, hFindH, hrL,
        hrR, s1, c1, s3, c3, zero_add]
    rw [hpos_eq]; dsimp only
    have hs5R100 : ∀ r < 100, s5.regs r = s₀.regs r := fun r hr =>
      (hs5Reg r (by omega) (ne_of_lt_100 hr (by decide))).trans (hs4R100 r hr)
    have hs5ArrFull : ∀ a, a ≠ arrSLK → a ≠ arrSLV → a ≠ arrSRK → a ≠ arrSRV →
        a ≠ arrSortTK → a ≠ arrSortTV → a ≠ arrRad → a ≠ arrRadGen → s5.arrs a = s₀.arrs a :=
      fun a h1 h2 h3 h4 h5 h6 h7 h8 =>
        (hs5Arr a h3 h4 h7 h8).trans
          ((hs4Arr a h1 h2 h5 h6 h7 h8).trans (congrFun hs3Arr a))
    have hs5K : s5.arrs arrK = s₀.arrs arrK :=
      hs5ArrFull arrK (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    have hs5Idx : s5.regs regSplitIdx = sIdx :=
      (hs5Reg regSplitIdx (by decide) (by decide)).trans hs4Idx
    have hs5PL : s5.regs regPrefL = P_L :=
      (hs5Reg regPrefL (by decide) (by decide)).trans (hs4Reg regPrefL (by decide) (by decide))
    have hs5D : s5.regs regSplitD = d :=
      (hs5Reg regSplitD (by decide) (by decide)).trans (hs4Reg regSplitD (by decide) (by decide))
    have hs5Q : s5.regs regSplitQ = Q :=
      (hs5Reg regSplitQ (by decide) (by decide)).trans hs4Q
    have hs5LenL : s5.regs regLenL = P_L * d :=
      (hs5Reg regLenL (by decide) (by decide)).trans hs4LenL
    have hs5BitsL : s5.regs regBitsL = bitsB + 2 :=
      (hs5Reg regBitsL (by decide) (by decide)).trans
        ((hs4Reg regBitsL (by decide) (by decide)).trans hBitsL_eq)
    have hA5 : GenPSArith s5 :=
      ⟨by rw [hs5R100 regPSB (by decide)]; exact hA.hB1,
       by rw [hs5R100 regPSB (by decide), hs5R100 regBitsB (by decide)]; exact hA.hBbits,
       by rw [hs5R100 regB2 (by decide), hs5R100 regPSB (by decide)]; exact hA.hB2,
       by rw [hs5R100 regB2 (by decide), hs5R100 regBitsB2 (by decide)]; exact hA.hB2bits,
       fun i hi => by rw [hs5R100 regT (by decide)] at hi; rw [hs5K]; exact hA.hK2 i hi,
       by rw [hs5K, hs5R100 regHSize (by decide), hs5R100 regT (by decide)]; exact hA.hHSize,
       by rw [hs5R100 regHSize (by decide), hs5R100 regB2 (by decide)]; exact hA.hHle,
       by rw [hs5R100 regT (by decide), hs5R100 regBitsB2 (by decide)]; exact hA.ht_lt⟩
    refine ⟨⟨hA5, by rw [hs5LenL]; exact hLenL1,
        by rw [hs5LenL, hs5R100 regPSB (by decide)]; exact hLenL_lt,
        by rw [hs5LenR]; exact hLenR1,
        by rw [hs5LenR, hs5R100 regPSB (by decide)]; exact hLenR_lt,
        by rw [hs5BitsL, hs5R100 regBitsB (by decide)],
        by rw [hs5LenL, hs5BitsL]; simpa [hBitsL_eq] using hLenL_bits,
        fun h => by rw [hs5R100 regT (by decide)] at h; omega,
        fun _ => by rw [hs5Idx, hs5R100 regT (by decide)]; exact hs_lt,
        fun _ => by rw [hs5PL, hs5Idx, hs5K]; exact hPL_eq,
        fun _ => by rw [hs5D, hs5Idx, hs5K]; exact ⟨hd1, hdK⟩,
        fun _ => by rw [hs5Q, hs5D, hs5Idx, hs5K]; exact ⟨hQ1, hKs_dQ⟩,
        fun _ => by rw [hs5LenL, hs5PL, hs5D],
        fun _ => by rw [hs5LenR, hs5Q, hs5Idx, hs5R100 regT (by decide), hs5K],
        fun i j hij hj => by
          rw [hs5LenL] at hj
          rw [hs5Arr arrSLK (by decide) (by decide) (by decide) (by decide)]
          exact hs4Sort i j hij hj⟩,
      hs5ArrFull, hs5R100, ?_, ?_⟩
    · have ht_lt : t < bits2 := hA.ht_lt
      have hs_lt2 : sIdx < bits2 := lt_trans hs_lt ht_lt
      have hrem_le : t - 1 - sIdx ≤ bits2 := by omega
      have hts_le : t - sIdx ≤ bits2 := by omega
      have hm1 : (bitsB + 2) * (120 * (P_L * d) + 80) ≤ (bitsB + 2) * (240 * B + 320) :=
        Nat.mul_le_mul_left _ (by omega)
      have hm2 : (t - 1 - sIdx) * (35 * bits2 + 50) ≤ bits2 * (35 * bits2 + 50) :=
        Nat.mul_le_mul_right _ hrem_le
      have hm3 : bits2 * (35 * bits2 + 50) = 35 * bits2 * bits2 + 50 * bits2 := by ring
      have hc1_le : c1 ≤ 35 * bits2 + 20 := hSqP.2.2.2
      dsimp only [B, bitsB, bits2, t, sIdx, P_L, d, Q] at *
      omega
    · have ht_lt : t < bits2 := hA.ht_lt
      have hrem_le : t - 1 - sIdx ≤ bits2 := by omega
      have hm1 : (t - 1 - sIdx) * (2 * bits2) ≤ bits2 * (2 * bits2) :=
        Nat.mul_le_mul_right _ hrem_le
      have hm2 : bits2 * (2 * bits2) = 2 * bits2 * bits2 := by ring
      dsimp only [B, bits2, t, sIdx, P_L, d, Q] at hq4 hq5 hm1 hm2 hLenL_lt hLenR_lt ⊢
      omega

/-- Full group-correctness specification of `buildSplitBoxProg`: establishes `SplitBoxReady` and
preserves `inv : GenPSInv O` under the extended oracle state. -/
theorem buildSplitBoxProg_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    (s₀ : RAMState) (ω₀ : O.Ω) (inv : GenPSInv O s₀ ω₀) (hA : GenPSArith s₀) :
    let res := buildSplitBoxProg.execDetH O s₀ ω₀
    ∃ inv' : GenPSInv O res.1 res.2.1,
      inv'.t = inv.t ∧
      (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
      SplitBoxReady O res.1 res.2.1 inv' ∧
      (∀ a, a ≠ arrSLK → a ≠ arrSLV → a ≠ arrSRK → a ≠ arrSRV →
        a ≠ arrSortTK → a ≠ arrSortTV → a ≠ arrRad → a ≠ arrRadGen → res.1.arrs a = s₀.arrs a) ∧
      (∀ r < 100, res.1.regs r = s₀.regs r) := by
  have hBnd := buildSplitBoxProg_bounds O s₀ ω₀ hA
  set res := buildSplitBoxProg.execDetH O s₀ ω₀
  have hR100 : ∀ r < 100, res.1.regs r = s₀.regs r := hBnd.2.2.1
  have hArrF : ∀ a, a ≠ arrSLK → a ≠ arrSLV → a ≠ arrSRK → a ≠ arrSRV →
      a ≠ arrSortTK → a ≠ arrSortTV → a ≠ arrRad → a ≠ arrRadGen → res.1.arrs a = s₀.arrs a :=
    hBnd.2.1
  by_cases ht0 : inv.t = 0
  · set sf := ((((((s₀.setReg regLenL 1).setReg regLenR 1).setReg regBitsL 1).setArr
        arrSLK 0 (s₀.regs regId)).setArr arrSLV 0 0).setArr
        arrSRK 0 (s₀.regs regId)).setArr arrSRV 0 0
    have hzero : res = (sf, ω₀, 21, 0) := by
      simp only [res, buildSplitBoxProg, splitBoxZeroProg, ramSeq_cons_cons, ramSeq_singleton,
        execDetH_ite, execDetH_seq, execDetH_assign, execDetH_store, RAMExpr.eval_const,
        RAMExpr.eval_reg, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq,
        inv.hT, ht0, ↓reduceIte, ite_one_ne_zero, RAMState.setArr_regs,
        RAMState.setReg_regs_ne _ (by decide : regId ≠ regBitsL),
        RAMState.setReg_regs_ne _ (by decide : regId ≠ regLenR),
        RAMState.setReg_regs_ne _ (by decide : regId ≠ regLenL), sf, add_zero]
    have hMono : ∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g := by
      rw [hzero]; exact fun _ _ h => h
    let inv' : GenPSInv O res.1 res.2.1 :=
      { t := inv.t, K := inv.K, L := inv.L, a := inv.a, hK2 := inv.hK2, hLlt := inv.hLlt,
        hLzero := inv.hLzero, hrel := inv.hrel, hinj := inv.hinj,
        hId := by rw [hR100 regId (by decide)]; exact hMono _ _ inv.hId,
        hT := (hR100 regT (by decide)).trans inv.hT,
        hHSize := (hR100 regHSize (by decide)).trans inv.hHSize,
        hGen := fun i => by
          rw [congrFun (hArrF arrGen (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)) i.val]
          exact hMono _ _ (inv.hGen i),
        hKarr := fun i => by
          rw [congrFun (hArrF arrK (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)) i.val]
          exact inv.hKarr i,
        hLFarr := fun i j hij => by
          rw [hR100 regBitsB2 (by decide),
            congrFun (hArrF arrLFlat (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)) _]
          exact inv.hLFarr i j hij }
    refine ⟨inv', rfl, hMono,
      ⟨hBnd.1, fun _ => ?_,
        fun h => by dsimp only [inv'] at h; omega,
        fun h => by dsimp only [inv'] at h; omega,
        fun h => by dsimp only [inv'] at h; omega,
        fun h => by dsimp only [inv'] at h; omega⟩, hArrF, hR100⟩
    rw [hzero]; dsimp only [sf]
    simp only [RAMState.setArr_arrs_ne_arr _ (by decide : arrSLK ≠ arrSRV),
      RAMState.setArr_arrs_ne_arr _ (by decide : arrSLK ≠ arrSRK),
      RAMState.setArr_arrs_ne_arr _ (by decide : arrSLK ≠ arrSLV),
      RAMState.setArr_arrs_ne_arr _ (by decide : arrSRK ≠ arrSRV),
      RAMState.setArr_arrs_same]
    exact ⟨inv.hId, inv.hId⟩
  · have ht_pos : 0 < inv.t := by omega
    have hSqH := RAMStmt.execDetH_pure O
      (p := isqrtProg regHSize regBitsB2 regSplitS regT1_0 regT1_1 regT1_2 regT1_3)
      (isqrtProg_isPure ..) s₀ ω₀
    have hSqP := isqrtProg_spec (regIn := regHSize) (regBits := regBitsB2) (regLo := regSplitS)
      (regHi := regT1_0) (regMid := regT1_1) (regI := regT1_2) (regILim := regT1_3) (by decide) s₀
      (lt_of_le_of_lt hA.hHle hA.hB2bits)
    set s1 := (isqrtProg regHSize regBitsB2 regSplitS regT1_0 regT1_1 regT1_2 regT1_3
      |>.execPure s₀).1
    set s2 := s1.setReg regSplitS (Nat.sqrt (s₀.regs regHSize) + 1)
    have hs2R100 : ∀ r < 100, s2.regs r = s₀.regs r := fun r hr =>
      (RAMState.setReg_regs_ne _ (ne_of_lt_100 hr (by decide : 100 ≤ regSplitS)) _).trans
        (hSqP.2.2.1 r (ne_of_lt_100 hr (by decide)) (ne_of_lt_100 hr (by decide))
          (ne_of_lt_100 hr (by decide)) (ne_of_lt_100 hr (by decide)) (ne_of_lt_100 hr (by decide)))
    have hs2Arr : s2.arrs = s₀.arrs := (RAMState.setReg_arrs _ _ _).trans hSqP.2.1
    have hs2A : GenPSArith s2 :=
      ⟨by rw [hs2R100 regPSB (by decide)]; exact hA.hB1,
       by rw [hs2R100 regPSB (by decide), hs2R100 regBitsB (by decide)]; exact hA.hBbits,
       by rw [hs2R100 regB2 (by decide), hs2R100 regPSB (by decide)]; exact hA.hB2,
       by rw [hs2R100 regB2 (by decide), hs2R100 regBitsB2 (by decide)]; exact hA.hB2bits,
       fun i hi => by rw [hs2R100 regT (by decide)] at hi; rw [hs2Arr]; exact hA.hK2 i hi,
       by rw [hs2Arr, hs2R100 regHSize (by decide), hs2R100 regT (by decide)]; exact hA.hHSize,
       by rw [hs2R100 regHSize (by decide), hs2R100 regB2 (by decide)]; exact hA.hHle,
       by rw [hs2R100 regT (by decide), hs2R100 regBitsB2 (by decide)]; exact hA.ht_lt⟩
    have hFindH := RAMStmt.execDetH_pure O splitBoxFindProg_isPure s2 ω₀
    have hFindP := splitBoxFindProg_spec s2 hs2A
      (by rw [hs2R100 regT (by decide), inv.hT]; exact ht_pos)
      (by rw [hs2R100 regHSize (by decide)]; exact RAMState.setReg_regs_same _ _ _)
    set s3 := (splitBoxFindProg.execPure s2).1
    rw [hs2Arr, hs2R100 regT (by decide), inv.hT] at hFindP
    obtain ⟨hs_lt, hPL_eq, hd1, hdK, hQ1, _, _, _, _, _, _, hLenL_bits, hs3Arr, hs3R100, _⟩ :=
      hFindP
    have hs3R100' : ∀ r < 100, s3.regs r = s₀.regs r := fun r hr =>
      (hs3R100 r hr).trans (hs2R100 r hr)
    let inv3 : GenPSInv O s3 ω₀ :=
      { t := inv.t, K := inv.K, L := inv.L, a := inv.a, hK2 := inv.hK2, hLlt := inv.hLlt,
        hLzero := inv.hLzero, hrel := inv.hrel, hinj := inv.hinj,
        hId := by rw [hs3R100' regId (by decide)]; exact inv.hId,
        hT := (hs3R100' regT (by decide)).trans inv.hT,
        hHSize := (hs3R100' regHSize (by decide)).trans inv.hHSize,
        hGen := fun i => by rw [hs3Arr]; exact inv.hGen i,
        hKarr := fun i => by rw [hs3Arr]; exact inv.hKarr i,
        hLFarr := fun i j hij => by
          rw [hs3R100' regBitsB2 (by decide), hs3Arr]; exact inv.hLFarr i j hij }
    have hPL_ext : s3.regs regPrefL = ∏ j ∈ Finset.range (s3.regs regSplitIdx), extNat inv.K j := by
      rw [hPL_eq]
      exact Finset.prod_congr rfl fun j hj => by
        have hjt : j < inv.t := lt_trans (Finset.mem_range.mp hj) hs_lt
        simpa [extNat_eq, hjt] using inv.hKarr ⟨j, hjt⟩
    have hLeft := splitBoxLeftProg_spec O s3 ω₀ inv3 hs_lt hd1 hPL_ext hLenL_bits
    rcases hrL : splitBoxLeftProg.execDetH O s3 ω₀ with ⟨s4, ω4, c4, q4⟩
    rw [hrL] at hLeft; dsimp only at hLeft
    obtain ⟨hs4LenL, hs4Sort, hs4TabL, hs4HasL, hs4Mono, hs4Arr, hs4Reg⟩ := hLeft
    have hs4R100 : ∀ r < 100, s4.regs r = s₀.regs r := fun r hr =>
      (hs4Reg r (by omega) (ne_of_lt_100 hr (by decide))).trans (hs3R100' r hr)
    let inv4 : GenPSInv O s4 ω4 :=
      { t := inv.t, K := inv.K, L := inv.L, a := inv.a, hK2 := inv.hK2, hLlt := inv.hLlt,
        hLzero := inv.hLzero, hrel := inv.hrel, hinj := inv.hinj,
        hId := by rw [hs4R100 regId (by decide)]; exact hs4Mono _ _ inv.hId,
        hT := (hs4R100 regT (by decide)).trans inv.hT,
        hHSize := (hs4R100 regHSize (by decide)).trans inv.hHSize,
        hGen := fun i => by
          rw [congrFun (hs4Arr arrGen (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)) i.val, hs3Arr]
          exact hs4Mono _ _ (inv.hGen i),
        hKarr := fun i => by
          rw [congrFun (hs4Arr arrK (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)) i.val, hs3Arr]
          exact inv.hKarr i,
        hLFarr := fun i j hij => by
          rw [hs4R100 regBitsB2 (by decide),
            congrFun (hs4Arr arrLFlat (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)) _, hs3Arr]
          exact inv.hLFarr i j hij }
    have hs4Idx : s4.regs regSplitIdx = s3.regs regSplitIdx :=
      hs4Reg regSplitIdx (by decide) (by decide)
    have hs4D : s4.regs regSplitD = s3.regs regSplitD := hs4Reg regSplitD (by decide) (by decide)
    have hs4Q : s4.regs regSplitQ = s3.regs regSplitQ := hs4Reg regSplitQ (by decide) (by decide)
    have hdK' : s4.regs regSplitD ≤ inv.K ⟨s4.regs regSplitIdx, by rw [hs4Idx]; exact hs_lt⟩ := by
      rw [hs4D]
      have hKeq : s₀.arrs arrK (s3.regs regSplitIdx) =
          inv.K ⟨s4.regs regSplitIdx, by rw [hs4Idx]; exact hs_lt⟩ := by
        simpa [hs4Idx] using inv.hKarr ⟨s3.regs regSplitIdx, hs_lt⟩
      rwa [← hKeq]
    have hRight := splitBoxRightProg_spec O s4 ω4 inv4 (by rw [hs4Idx]; exact hs_lt) hdK'
      (by rw [hs4Q]; exact hQ1)
      (by rw [hs4R100 regHSize (by decide), hs4R100 regBitsB2 (by decide)]
          exact lt_of_le_of_lt hA.hHle hA.hB2bits)
    rcases hrR : splitBoxRightProg.execDetH O s4 ω4 with ⟨s5, ω5, c5, q5⟩
    rw [hrR] at hRight; dsimp only at hRight
    obtain ⟨hs5LenR, hs5TabR, hs5Mono, hs5Arr, hs5Reg⟩ := hRight
    have hpos_eq : res.1 = s5 ∧ res.2.1 = ω5 := by
      have h1 : res =
          (s5, ω5, 3 + ((isqrtProg regHSize regBitsB2 regSplitS regT1_0 regT1_1 regT1_2
            regT1_3 |>.execPure s₀).2 + (4 + ((splitBoxFindProg.execPure s2).2 + (c4 + c5)))),
           q4 + q5) := by
        simp only [res, buildSplitBoxProg, splitBoxPosProg, ramSeq_cons_cons, ramSeq_singleton,
          execDetH_ite, execDetH_seq, execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
          RAMExpr.eval_add, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_add, RAMExpr.cost_eq, inv.hT, ht0, ↓reduceIte, ite_zero_ne_zero, hSqH,
          hSqP.1, show s1.setReg regSplitS (Nat.sqrt (s₀.regs regHSize) + 1) = s2 from rfl,
          hFindH, hrL, hrR, s1, s3, zero_add]
      rw [h1]; exact ⟨rfl, rfl⟩
    have hMono : ∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g := fun h g hg => by
      rw [hpos_eq.2]; exact hs5Mono h g (hs4Mono h g hg)
    let inv' : GenPSInv O res.1 res.2.1 :=
      { t := inv.t, K := inv.K, L := inv.L, a := inv.a, hK2 := inv.hK2, hLlt := inv.hLlt,
        hLzero := inv.hLzero, hrel := inv.hrel, hinj := inv.hinj,
        hId := by rw [hR100 regId (by decide)]; exact hMono _ _ inv.hId,
        hT := (hR100 regT (by decide)).trans inv.hT,
        hHSize := (hR100 regHSize (by decide)).trans inv.hHSize,
        hGen := fun i => by
          rw [congrFun (hArrF arrGen (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)) i.val]
          exact hMono _ _ (inv.hGen i),
        hKarr := fun i => by
          rw [congrFun (hArrF arrK (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)) i.val]
          exact inv.hKarr i,
        hLFarr := fun i j hij => by
          rw [hR100 regBitsB2 (by decide),
            congrFun (hArrF arrLFlat (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)) _]
          exact inv.hLFarr i j hij }
    have hs5Idx : res.1.regs regSplitIdx = s3.regs regSplitIdx := by
      rw [hpos_eq.1]; exact (hs5Reg regSplitIdx (by decide) (by decide)).trans hs4Idx
    have hs5D : res.1.regs regSplitD = s3.regs regSplitD := by
      rw [hpos_eq.1]; exact (hs5Reg regSplitD (by decide) (by decide)).trans hs4D
    have hs5Q : res.1.regs regSplitQ = s3.regs regSplitQ := by
      rw [hpos_eq.1]; exact (hs5Reg regSplitQ (by decide) (by decide)).trans hs4Q
    have hs5LenL : res.1.regs regLenL = s3.regs regPrefL * s3.regs regSplitD := by
      rw [hpos_eq.1]; exact (hs5Reg regLenL (by decide) (by decide)).trans hs4LenL
    have hs5SLK : res.1.arrs arrSLK = s4.arrs arrSLK := by
      rw [hpos_eq.1]; exact hs5Arr arrSLK (by decide) (by decide) (by decide) (by decide)
    have hs5SLV : res.1.arrs arrSLV = s4.arrs arrSLV := by
      rw [hpos_eq.1]; exact hs5Arr arrSLV (by decide) (by decide) (by decide) (by decide)
    refine ⟨inv', rfl, hMono,
      ⟨hBnd.1, fun h => by dsimp only [inv'] at h; omega,
       fun _ i j hij hj => by
         rw [hs5LenL] at hj; rw [hs5SLK]; exact hs4Sort i j hij hj,
       fun _ i hi => by
         dsimp only [inv']
         rw [hs5LenL] at hi ⊢; rw [hs5SLK, hs5SLV, hs5Idx, hs5D, hpos_eq.2]
         obtain ⟨h1, h2⟩ := hs4TabL i hi
         exact ⟨h1, hs5Mono _ _ h2⟩,
       fun _ codeL hc => by
         dsimp only [inv']
         rw [hs5LenL] at hc ⊢; rw [hs5SLK, hs5SLV, hs5Idx, hs5D, hpos_eq.2]
         obtain ⟨i, hi, hvi, hki⟩ := hs4HasL codeL hc
         exact ⟨i, hi, hvi, hs5Mono _ _ hki⟩,
       fun _ codeR hc => by
         dsimp only [inv']
         rw [hpos_eq.1, hs5LenR] at hc
         rw [hpos_eq.1, hpos_eq.2, hs5Reg regSplitIdx (by decide) (by decide),
           hs5Reg regSplitQ (by decide) (by decide), hs5Reg regSplitD (by decide) (by decide)]
         exact hs5TabR codeR hc⟩,
      hArrF, hR100⟩

end Papers.arxiv_2606_23162
