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
public import Papers.arxiv_2606_23162.GeneratorsPSSplitBox
public import Papers.arxiv_2606_23162.HandleOracle
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split-Box Subgroup Membership and Coordinate Decoding (`memberHProg`)

Given a balanced split-box `(S_L, S_R⁻¹)` built by `buildSplitBoxProg` for the current subgroup
`H = range (evalHom K L a)` of order `≤ B²`, implements `memberHProg regZ` testing whether the
handle in `regZ` belongs to `H` in `≤ 2 * B + 1` multiplication queries and
`O(B * log B + log(B²))` RAM steps, and—whenever `z ∈ H`—decoding its unique `MonomialGroup`
coordinates into `arrPSCoord[0..t-1]`.

## Main definitions

* `memberHProg`.

## Main results

* `memberHProg_isDetFS`, `memberHProg_bounds`, `memberHProg_spec`.
-/

public section

namespace Papers.arxiv_2606_23162

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

/-- Helper predicate for registers untouched by `memberHProg`. -/
private def memberHPresReg (r : ℕ) : Prop :=
  r < 97 ∨ (100 ≤ r ∧ r < 110) ∨ 130 ≤ r

private theorem memberHPres_ne {r : ℕ} (t : ℕ) (hr : memberHPresReg r)
    (ht : (97 ≤ t ∧ t < 100) ∨ (110 ≤ t ∧ t < 130)) : r ≠ t := by
  rcases hr with h | ⟨h1, h2⟩ | h <;> rcases ht with ⟨t1, t2⟩ | ⟨t1, t2⟩ <;> omega

/-! ### Split-Box Membership Search and Pure-RAM Coordinate Decoder -/

private def memberHZeroProg (regZ : ℕ) : RAMStmt :=
  .ite (.eq (.reg regZ) (.load arrSLK (.const 0)))
    (.assign regMemFound (.const 1))
    (.assign regMemFound (.const 0))

private def memberHHitChk : RAMStmt :=
  .ite (.lt (.reg regT1_0) (.reg regLenL))
    (.ite (.eq (.load arrSLK (.reg regT1_0)) (.reg regT2_2))
      (ramSeq
        [ .assign regT2_3 (.load arrSLV (.reg regT1_0)),
          .assign regT2_4
            (.add (.div (.reg regT2_3) (.reg regPrefL))
              (.mul (.reg regSplitD) (.mod (.reg regT2_0) (.reg regSplitQ)))),
          .ite (.lt (.reg regT2_4) (.load arrK (.reg regSplitIdx)))
            (ramSeq
              [ .assign regMemFound (.const 1),
                .assign regMemCodeL (.reg regT2_3),
                .assign regMemCodeR (.reg regT2_0) ])
            .skip ])
      .skip)
    .skip

private def memberHSearchBody (regZ : ℕ) : RAMStmt :=
  .ite (.eq (.reg regMemFound) (.const 0))
    (ramSeq
      [ .oracleMul regT2_2 (.reg regZ) (.load arrSRK (.reg regT2_0)),
        binSearchProg arrSLK regLenL regBitsL regT2_2
          regT1_0 regT1_1 regT1_2 regT1_3 regT1_4,
        memberHHitChk ])
    .skip

private def memberHSearchProg (regZ : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regMemFound (.const 0),
      .assign regMemCodeL (.const 0),
      .assign regMemCodeR (.const 0),
      forUpProg regT2_0 regT2_1 (.reg regLenR) (memberHSearchBody regZ) ]

private def memberHDecodeLeft : RAMStmt :=
  ramSeq
    [ .assign regT2_2 (.reg regMemCodeL),
      forUpProg regT2_0 regT2_1 (.reg regSplitIdx)
        (ramSeq
          [ .assign regT2_3 (.load arrK (.reg regT2_0)),
            .store arrPSCoord (.reg regT2_0) (.mod (.reg regT2_2) (.reg regT2_3)),
            .assign regT2_2 (.div (.reg regT2_2) (.reg regT2_3)) ]) ]

private def memberHDecodeRight : RAMStmt :=
  ramSeq
    [ .assign regT2_3 (.reg regMemCodeR),
      .store arrPSCoord (.reg regSplitIdx)
        (.add (.reg regT2_2) (.mul (.reg regSplitD) (.mod (.reg regT2_3) (.reg regSplitQ)))),
      .assign regT2_3 (.div (.reg regT2_3) (.reg regSplitQ)),
      forUpProg regT2_0 regT2_1 (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx))
        (ramSeq
          [ .assign regT2_4 (.add (.add (.reg regSplitIdx) (.const 1)) (.reg regT2_0)),
            .assign regT2_2 (.load arrK (.reg regT2_4)),
            .store arrPSCoord (.reg regT2_4) (.mod (.reg regT2_3) (.reg regT2_2)),
            .assign regT2_3 (.div (.reg regT2_3) (.reg regT2_2)) ]) ]

private def memberHDecodeProg : RAMStmt :=
  .ite (.reg regMemFound)
    (ramSeq [ memberHDecodeLeft, memberHDecodeRight ])
    .skip

private def memberHPosProg (regZ : ℕ) : RAMStmt :=
  ramSeq [ memberHSearchProg regZ, memberHDecodeProg ]

/-- Meet-in-the-middle subgroup membership test and `MonomialGroup` coordinate decoder for the
handle in `regZ` against the balanced split-box built by `buildSplitBoxProg`. Sets
`regMemFound ∈ {0, 1}` (`1` iff `z ∈ H`) and writes the coordinates of `u` (`evalHom u = z`)
into `arrPSCoord[0..t-1]`, using `≤ 2 * B + 1` queries and `O(B * log B + log(B²))` RAM steps. -/
def memberHProg (regZ : ℕ) : RAMStmt :=
  .ite (.eq (.reg regT) (.const 0)) (memberHZeroProg regZ) (memberHPosProg regZ)

private theorem memberHHitChk_isPure : memberHHitChk.IsPure :=
  ⟨⟨⟨trivial, trivial, ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩, trivial⟩, trivial⟩

private theorem memberHDecodeProg_isPure : memberHDecodeProg.IsPure :=
  ⟨⟨⟨trivial, forUpProg_isPure ⟨trivial, trivial, trivial⟩⟩,
    ⟨trivial, trivial, trivial, forUpProg_isPure ⟨trivial, trivial, trivial, trivial⟩⟩⟩, trivial⟩

/-- `memberHProg` is `.oracleMul`-only (`IsDetFS`). -/
theorem memberHProg_isDetFS (regZ : ℕ) : (memberHProg regZ).IsDetFS :=
  ⟨⟨trivial, trivial⟩,
   ⟨⟨trivial, trivial, trivial,
     forUpProg_isDetFS ⟨⟨trivial, (binSearchProg_isPure ..).isDetFS, memberHHitChk_isPure.isDetFS⟩,
       trivial⟩⟩,
    memberHDecodeProg_isPure.isDetFS⟩⟩

/-! ### Part 1: Pure Coordinate Decoder Specification (`memberHDecodeProg_spec`) -/

private theorem prod_splitRadR_succ {K : ℕ → ℕ} {sIdx Q : ℕ} (k : ℕ) :
    ∏ j ∈ Finset.range (k + 1), splitRadR K sIdx Q j =
      Q * ∏ i ∈ Finset.range k, K (sIdx + 1 + i) := by
  rw [Finset.prod_range_succ', mul_comm]
  simp only [splitRadR_eq, ↓reduceIte]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1; omega

private theorem memberHDecodeLeft_spec (s₀ : RAMState) :
    let res := memberHDecodeLeft.execPure s₀
    let s := s₀.regs regSplitIdx
    let K := s₀.arrs arrK
    let codeL := s₀.regs regMemCodeL
    res.1.regs regT2_2 = codeL / (∏ i ∈ Finset.range s, K i) ∧
    (∀ j < s, res.1.arrs arrPSCoord j =
      mixedRadixDigit (splitRadL K s (s₀.regs regSplitD)) codeL j) ∧
    (∀ a, a ≠ arrPSCoord → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 110 ∨ 130 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 27 * s + 15 := by
  set s := s₀.regs regSplitIdx
  set K := s₀.arrs arrK
  set codeL := s₀.regs regMemCodeL
  set d := s₀.regs regSplitD
  set s1 := s₀.setReg regT2_2 codeL
  let body : RAMStmt := ramSeq
    [ .assign regT2_3 (.load arrK (.reg regT2_0)),
      .store arrPSCoord (.reg regT2_0) (.mod (.reg regT2_2) (.reg regT2_3)),
      .assign regT2_2 (.div (.reg regT2_2) (.reg regT2_3)) ]
  let Inv (k : ℕ) (u : RAMState) : Prop :=
    u.regs regT2_2 = codeL / (∏ i ∈ Finset.range k, K i) ∧
    (∀ j < k, u.arrs arrPSCoord j = mixedRadixDigit (splitRadL K s d) codeL j) ∧
    (∀ a, a ≠ arrPSCoord → u.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 110 ∨ 130 ≤ r) → u.regs r = s₀.regs r)
  have hLoop := forUpProg_spec (by decide : regT2_0 ≠ regT2_1) (.reg regSplitIdx) body s1 Inv 19
    ⟨by simp [s1],
     fun _ h => absurd h (Nat.not_lt_zero _),
     fun _ _ => by simp [s1],
     fun r hr => by
       have h0 : r ≠ regT2_0 := by have : regT2_0 = 125 := rfl; omega
       have h1 : r ≠ regT2_1 := by have : regT2_1 = 126 := rfl; omega
       have h2 : r ≠ regT2_2 := by have : regT2_2 = 127 := rfl; omega
       simp [s1, RAMState.setReg_regs_ne _ h0, RAMState.setReg_regs_ne _ h1,
         RAMState.setReg_regs_ne _ h2]⟩
    (fun k u hk hI hL ⟨huCur, huC, huA, huR⟩ => by
      have hks : k < s := by
        simpa [s1, s] using hk
      have huK : u.arrs arrK k = K k := congrFun (huA arrK (by decide)) k
      set q := codeL / (∏ i ∈ Finset.range k, K i)
      have hst : body.execPure u =
          (((u.setReg regT2_3 (K k)).setArr arrPSCoord k (q % K k)).setReg regT2_2 (q / K k),
           12) := by
        simp only [body, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
          RAMStmt.execPure_store, RAMStmt.execPure_seq, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_div, RAMExpr.eval_mod, RAMExpr.cost_reg, RAMExpr.cost_load,
          RAMExpr.cost_div, RAMExpr.cost_mod, hI, huK, huCur, RAMState.setArr_regs,
          RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_3),
          RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_3), RAMState.setReg_regs_same, q]
      rw [hst]; dsimp only
      refine ⟨by rw [← hI]; simp,
        by rw [← hL]; simp,
        ⟨by simp only [RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_0),
              RAMState.setReg_regs_same, q, Finset.prod_range_succ, Nat.div_div_eq_div_mul],
         fun j hj => by
           simp only [RAMState.setReg_arrs]
           by_cases hjk : j = k
           · subst hjk
             rw [RAMState.setArr_arrs_same]
             simp only [mixedRadixDigit_eq]
             have hrad : splitRadL K s d j = K j := by simp [splitRadL_eq, hks]
             have hprod : ∏ i ∈ Finset.range j, splitRadL K s d i =
                 ∏ i ∈ Finset.range j, K i :=
               Finset.prod_congr rfl fun i hi => by
                 simp [splitRadL_eq, lt_trans (Finset.mem_range.mp hi) hks]
             rw [hrad, hprod]
           · rw [RAMState.setArr_arrs_ne_idx _ _ hjk, RAMState.setReg_arrs]
             exact huC j (by omega),
         fun a ha => by
           ext i; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha]
           exact congrFun (huA a ha) i,
         fun r hr => by
           have h0 : r ≠ regT2_0 := by have : regT2_0 = 125 := rfl; omega
           have h2 : r ≠ regT2_2 := by have : regT2_2 = 127 := rfl; omega
           have h3 : r ≠ regT2_3 := by have : regT2_3 = 128 := rfl; omega
           simp only [RAMState.setReg_regs_ne _ h0, RAMState.setReg_regs_ne _ h2,
             RAMState.setArr_regs, RAMState.setReg_regs_ne _ h3]
           exact huR r hr⟩,
        by omega⟩)
  have hev : RAMExpr.eval s1 (.reg regSplitIdx) = s := by
    simp [s1, s]
  rw [hev] at hLoop
  have hfull : memberHDecodeLeft.execPure s₀ =
      let r := (forUpProg regT2_0 regT2_1 (.reg regSplitIdx) body).execPure s1
      (r.1, 2 + r.2) := by
    simp only [memberHDecodeLeft, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
      RAMStmt.execPure_seq, RAMExpr.eval_reg, RAMExpr.cost_reg, s1, body]
    rfl
  rw [hfull]; dsimp only
  have hc : ((forUpProg regT2_0 regT2_1 (.reg regSplitIdx) body).execPure s1).2 ≤
      1 + 6 + s * (19 + 7) := by simpa using hLoop.2.2.2
  exact ⟨hLoop.2.2.1.1, hLoop.2.2.1.2.1, hLoop.2.2.1.2.2.1, hLoop.2.2.1.2.2.2, by omega⟩

private theorem memberHDecodeRight_spec (s₀ : RAMState) :
    let res := memberHDecodeRight.execPure s₀
    let t := s₀.regs regT
    let s := s₀.regs regSplitIdx
    let d := s₀.regs regSplitD
    let Q := s₀.regs regSplitQ
    let K := s₀.arrs arrK
    let codeR := s₀.regs regMemCodeR
    (∀ j < s, res.1.arrs arrPSCoord j = s₀.arrs arrPSCoord j) ∧
    res.1.arrs arrPSCoord s = s₀.regs regT2_2 + d * (codeR % Q) ∧
    (∀ k < t - 1 - s, res.1.arrs arrPSCoord (s + 1 + k) =
      mixedRadixDigit (splitRadR K s Q) codeR (k + 1)) ∧
    (∀ a, a ≠ arrPSCoord → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 110 ∨ 130 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 32 * (t - 1 - s) + 35 := by
  set t := s₀.regs regT
  set s := s₀.regs regSplitIdx
  set d := s₀.regs regSplitD
  set Q := s₀.regs regSplitQ
  set K := s₀.arrs arrK
  set codeR := s₀.regs regMemCodeR
  set rem := t - 1 - s
  set es := s₀.regs regT2_2 + d * (codeR % Q)
  set s1 := ((s₀.setReg regT2_3 codeR).setArr arrPSCoord s es).setReg regT2_3 (codeR / Q)
  let body : RAMStmt := ramSeq
    [ .assign regT2_4 (.add (.add (.reg regSplitIdx) (.const 1)) (.reg regT2_0)),
      .assign regT2_2 (.load arrK (.reg regT2_4)),
      .store arrPSCoord (.reg regT2_4) (.mod (.reg regT2_3) (.reg regT2_2)),
      .assign regT2_3 (.div (.reg regT2_3) (.reg regT2_2)) ]
  let Inv (k : ℕ) (u : RAMState) : Prop :=
    u.regs regT2_3 = codeR / (Q * ∏ i ∈ Finset.range k, K (s + 1 + i)) ∧
    (∀ j < s, u.arrs arrPSCoord j = s₀.arrs arrPSCoord j) ∧
    u.arrs arrPSCoord s = es ∧
    (∀ i < k, u.arrs arrPSCoord (s + 1 + i) = mixedRadixDigit (splitRadR K s Q) codeR (i + 1)) ∧
    (∀ a, a ≠ arrPSCoord → u.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 110 ∨ 130 ≤ r) → u.regs r = s₀.regs r)
  have hLoop := forUpProg_spec (by decide : regT2_0 ≠ regT2_1)
    (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)) body s1 Inv 25
    ⟨by simp [s1],
     fun j hj => by
       simp only [RAMState.setReg_arrs, s1,
         RAMState.setArr_arrs_ne_idx _ _ (by omega : j ≠ s)],
     by simp [s1],
     fun _ h => absurd h (Nat.not_lt_zero _),
     fun a ha => by
       ext i; simp only [RAMState.setReg_arrs, s1, RAMState.setArr_arrs_ne_arr _ ha],
     fun r hr => by
       have h0 : r ≠ regT2_0 := by have : regT2_0 = 125 := rfl; omega
       have h1 : r ≠ regT2_1 := by have : regT2_1 = 126 := rfl; omega
       have h3 : r ≠ regT2_3 := by have : regT2_3 = 128 := rfl; omega
       simp only [RAMState.setReg_regs_ne _ h0, RAMState.setReg_regs_ne _ h1, s1,
         RAMState.setReg_regs_ne _ h3, RAMState.setArr_regs]⟩
    (fun k u _ hI hL ⟨huCur, huL, huS, huRgt, huA, huR⟩ => by
      have huIdx : u.regs regSplitIdx = s := huR regSplitIdx (Or.inl (by decide))
      have huK : u.arrs arrK (s + 1 + k) = K (s + 1 + k) := congrFun (huA arrK (by decide)) _
      set q := codeR / (Q * ∏ i ∈ Finset.range k, K (s + 1 + i))
      have hst : body.execPure u =
          ((((u.setReg regT2_4 (s + 1 + k)).setReg regT2_2 (K (s + 1 + k))).setArr arrPSCoord
            (s + 1 + k) (q % K (s + 1 + k))).setReg regT2_3 (q / K (s + 1 + k)), 18) := by
        simp only [body, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
          RAMStmt.execPure_store, RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg,
          RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_div, RAMExpr.eval_mod,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
          RAMExpr.cost_div, RAMExpr.cost_mod, huIdx, hI, huK, huCur, RAMState.setReg_arrs,
          RAMState.setArr_regs, RAMState.setReg_regs_ne _ (by decide : regT2_4 ≠ regT2_2),
          RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_2),
          RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_4), RAMState.setReg_regs_same, q]
      rw [hst]; dsimp only
      refine ⟨by rw [← hI]; simp,
        by rw [← hL]; simp,
        ⟨by simp only [RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_0),
              RAMState.setReg_regs_same, q, Finset.prod_range_succ, Nat.div_div_eq_div_mul,
              mul_assoc],
         fun j hj => by
           simp only [RAMState.setReg_arrs,
             RAMState.setArr_arrs_ne_idx _ _ (by omega : j ≠ s + 1 + k)]
           exact huL j hj,
         by simp only [RAMState.setReg_arrs,
              RAMState.setArr_arrs_ne_idx _ _ (by omega : s ≠ s + 1 + k)]
            exact huS,
         fun i hi => by
           simp only [RAMState.setReg_arrs]
           by_cases hik : i = k
           · subst hik
             rw [RAMState.setArr_arrs_same]
             simp only [mixedRadixDigit_eq]
             rw [prod_splitRadR_succ i]
             have hrad : splitRadR K s Q (i + 1) = K (s + 1 + i) := by
               simp only [splitRadR_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
               congr 1; omega
             rw [hrad]
           · rw [RAMState.setArr_arrs_ne_idx _ _ (by omega : s + 1 + i ≠ s + 1 + k),
               RAMState.setReg_arrs, RAMState.setReg_arrs]
             exact huRgt i (by omega),
         fun a ha => by
           ext i; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha]
           exact congrFun (huA a ha) i,
         fun r hr => by
           have h0 : r ≠ regT2_0 := by have : regT2_0 = 125 := rfl; omega
           have h2 : r ≠ regT2_2 := by have : regT2_2 = 127 := rfl; omega
           have h3 : r ≠ regT2_3 := by have : regT2_3 = 128 := rfl; omega
           have h4 : r ≠ regT2_4 := by have : regT2_4 = 129 := rfl; omega
           simp only [RAMState.setReg_regs_ne _ h0, RAMState.setReg_regs_ne _ h3,
             RAMState.setArr_regs, RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h4]
           exact huR r hr⟩,
        by omega⟩)
  have hev : RAMExpr.eval s1 (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)) = rem := by
    simp [s1, rem, t, s]
  rw [hev] at hLoop
  have hfull : memberHDecodeRight.execPure s₀ =
      let r := (forUpProg regT2_0 regT2_1
        (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)) body).execPure s1
      (r.1, 15 + r.2) := by
    have hs0R : s₀.regs regMemCodeR = codeR := rfl
    have hs0Idx : s₀.regs regSplitIdx = s := rfl
    have hs0D : s₀.regs regSplitD = d := rfl
    have hs0Q : s₀.regs regSplitQ = Q := rfl
    simp only [memberHDecodeRight, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
      RAMStmt.execPure_store, RAMStmt.execPure_seq, RAMExpr.eval_reg, RAMExpr.eval_add,
      RAMExpr.eval_mul, RAMExpr.eval_div, RAMExpr.eval_mod, RAMExpr.cost_reg, RAMExpr.cost_add,
      RAMExpr.cost_mul, RAMExpr.cost_div, RAMExpr.cost_mod, RAMState.setReg_regs_same,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ (by decide : regSplitIdx ≠ regT2_3),
      RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_3),
      RAMState.setReg_regs_ne _ (by decide : regSplitD ≠ regT2_3),
      RAMState.setReg_regs_ne _ (by decide : regSplitQ ≠ regT2_3), hs0R, hs0Idx, hs0D, hs0Q, s1,
      es, body]
    exact Prod.ext rfl (by
      let c := ((forUpProg regT2_0 regT2_1
        (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)) body).execPure s1).2
      change 2 + (9 + (4 + c)) = 15 + c
      omega)
  rw [hfull]; dsimp only
  have hc : ((forUpProg regT2_0 regT2_1
      (.sub (.sub (.reg regT) (.const 1)) (.reg regSplitIdx)) body).execPure s1).2 ≤
      5 + 6 + rem * (25 + 7) := by simpa using hLoop.2.2.2
  have hmul : rem * (25 + 7) = 32 * rem := by ring
  exact ⟨hLoop.2.2.1.2.1, hLoop.2.2.1.2.2.1, hLoop.2.2.1.2.2.2.1, hLoop.2.2.1.2.2.2.2.1,
    hLoop.2.2.1.2.2.2.2.2, by dsimp only [rem, t, s] at hc hmul ⊢; omega⟩

private theorem memberHDecodeProg_spec (s₀ : RAMState) (hA : SplitBoxArith s₀)
    (ht : 0 < s₀.regs regT) (hFound : s₀.regs regMemFound = 0 ∨ s₀.regs regMemFound = 1)
    (hLlt : s₀.regs regMemFound = 1 → s₀.regs regMemCodeL < s₀.regs regLenL) :
    let res := memberHDecodeProg.execPure s₀
    let t := s₀.regs regT
    let s := s₀.regs regSplitIdx
    let d := s₀.regs regSplitD
    let Q := s₀.regs regSplitQ
    let K := s₀.arrs arrK
    let codeL := s₀.regs regMemCodeL
    let codeR := s₀.regs regMemCodeR
    (s₀.regs regMemFound = 1 →
      (∀ j < s, res.1.arrs arrPSCoord j = mixedRadixDigit (splitRadL K s d) codeL j) ∧
      res.1.arrs arrPSCoord s =
        mixedRadixDigit (splitRadL K s d) codeL s +
        d * mixedRadixDigit (splitRadR K s Q) codeR 0 ∧
      (∀ j, s < j → j < t →
        res.1.arrs arrPSCoord j = mixedRadixDigit (splitRadR K s Q) codeR (j - s))) ∧
    (∀ a, a ≠ arrPSCoord → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 110 ∨ 130 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 32 * t + 60 := by
  set t := s₀.regs regT
  set s := s₀.regs regSplitIdx
  set d := s₀.regs regSplitD
  set Q := s₀.regs regSplitQ
  set K := s₀.arrs arrK
  set codeL := s₀.regs regMemCodeL
  set codeR := s₀.regs regMemCodeR
  rcases hFound with hF0 | hF1
  · simp [memberHDecodeProg, hF0]
  · have hLeft := memberHDecodeLeft_spec s₀
    set s1 := (memberHDecodeLeft.execPure s₀).1
    set c1 := (memberHDecodeLeft.execPure s₀).2
    have hRight := memberHDecodeRight_spec s1
    set s2 := (memberHDecodeRight.execPure s1).1
    set c2 := (memberHDecodeRight.execPure s1).2
    have hs1T : s1.regs regT = t := hLeft.2.2.2.1 regT (Or.inl (by decide))
    have hs1S : s1.regs regSplitIdx = s := hLeft.2.2.2.1 regSplitIdx (Or.inl (by decide))
    have hs1D : s1.regs regSplitD = d := hLeft.2.2.2.1 regSplitD (Or.inl (by decide))
    have hs1Q : s1.regs regSplitQ = Q := hLeft.2.2.2.1 regSplitQ (Or.inl (by decide))
    have hs1R : s1.regs regMemCodeR = codeR := hLeft.2.2.2.1 regMemCodeR (Or.inl (by decide))
    have hs1K : s1.arrs arrK = K := hLeft.2.2.1 arrK (by decide)
    rw [hs1T, hs1S, hs1D, hs1Q, hs1R, hs1K] at hRight
    have hfull : memberHDecodeProg.execPure s₀ = (s2, 1 + (c1 + c2)) := by
      simp only [memberHDecodeProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_seq,
        RAMStmt.execPure_ite, RAMExpr.eval_reg, RAMExpr.cost_reg, hF1, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, s1, c1, s2, c2]
    rw [hfull]; dsimp only
    have hs_lt : s < t := hA.hSplitIdx ht
    have hPL_eq : s₀.regs regPrefL = ∏ i ∈ Finset.range s, K i := hA.hPrefL ht
    have hd1 : 1 ≤ d := (hA.hSplitD ht).1
    have hcodeL_lt : codeL < (∏ i ∈ Finset.range s, K i) * d := by
      have h1 := hLlt hF1
      rw [hA.hLenL_eq ht, hPL_eq] at h1; exact h1
    have hPL_pos : 1 ≤ ∏ i ∈ Finset.range s, K i :=
      Finset.one_le_prod fun i hi => by
        have : 2 ≤ K i := hA.arith.hK2 i (lt_trans (Finset.mem_range.mp hi) hs_lt); omega
    have hdigS : mixedRadixDigit (splitRadL K s d) codeL s =
        codeL / (∏ i ∈ Finset.range s, K i) := by
      simp only [mixedRadixDigit_eq]
      have hrad : splitRadL K s d s = d := by simp [splitRadL_eq]
      have hprod : ∏ i ∈ Finset.range s, splitRadL K s d i = ∏ i ∈ Finset.range s, K i :=
        Finset.prod_congr rfl fun i hi => by simp [splitRadL_eq, Finset.mem_range.mp hi]
      rw [hrad, hprod, Nat.mod_eq_of_lt]
      exact (Nat.div_lt_iff_lt_mul hPL_pos).mpr (by rw [mul_comm]; exact hcodeL_lt)
    have hdig0 : mixedRadixDigit (splitRadR K s Q) codeR 0 = codeR % Q := by
      simp [mixedRadixDigit_eq, splitRadR_eq]
    refine ⟨fun _ => ⟨fun j hj => (hRight.1 j hj).trans (hLeft.2.1 j hj),
        by rw [hRight.2.1, hLeft.1, hdigS, hdig0],
        fun j hj1 hj2 => by
          have hk : j - s - 1 < t - 1 - s := by omega
          have hsum : s + 1 + (j - s - 1) = j := by omega
          have hsub : j - s - 1 + 1 = j - s := by omega
          simpa [hsum, hsub] using hRight.2.2.1 (j - s - 1) hk⟩,
      fun a ha => (hRight.2.2.2.1 a ha).trans (hLeft.2.2.1 a ha),
      fun r hr => (hRight.2.2.2.2.1 r hr).trans (hLeft.2.2.2.1 r hr),
      ?_⟩
    have hc1 : c1 ≤ 27 * s + 15 := hLeft.2.2.2.2
    have hc2 : c2 ≤ 32 * (t - 1 - s) + 35 := hRight.2.2.2.2.2
    have hmul : 27 * s + 32 * (t - 1 - s) ≤ 32 * t := by omega
    dsimp only [t, s] at hc1 hc2 hmul ⊢; omega

private theorem memberHDecodeProg_bounds (s₀ : RAMState) (hA : SplitBoxArith s₀)
    (ht : 0 < s₀.regs regT) :
    let res := memberHDecodeProg.execPure s₀
    (∀ a, a ≠ arrPSCoord → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 110 ∨ 130 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 32 * s₀.regs regT + 60 := by
  by_cases hF0 : s₀.regs regMemFound = 0
  · simp [memberHDecodeProg, hF0]
  · have hLeft := memberHDecodeLeft_spec s₀
    set s1 := (memberHDecodeLeft.execPure s₀).1
    set c1 := (memberHDecodeLeft.execPure s₀).2
    have hRight := memberHDecodeRight_spec s1
    set s2 := (memberHDecodeRight.execPure s1).1
    set c2 := (memberHDecodeRight.execPure s1).2
    have hs1T : s1.regs regT = s₀.regs regT := hLeft.2.2.2.1 regT (Or.inl (by decide))
    have hs1S : s1.regs regSplitIdx = s₀.regs regSplitIdx :=
      hLeft.2.2.2.1 regSplitIdx (Or.inl (by decide))
    have hfull : memberHDecodeProg.execPure s₀ = (s2, 1 + (c1 + c2)) := by
      simp only [memberHDecodeProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_seq,
        RAMStmt.execPure_ite, RAMExpr.eval_reg, RAMExpr.cost_reg, hF0, ne_eq, not_false_eq_true,
        ↓reduceIte, s1, c1, s2, c2]
    rw [hfull]; dsimp only
    have hs_lt : s₀.regs regSplitIdx < s₀.regs regT := hA.hSplitIdx ht
    have hc1 : c1 ≤ 27 * s₀.regs regSplitIdx + 15 := hLeft.2.2.2.2
    have hc2 : c2 ≤ 32 * (s₀.regs regT - 1 - s₀.regs regSplitIdx) + 35 := by
      simpa [hs1T, hs1S] using hRight.2.2.2.2.2
    exact ⟨fun a ha => (hRight.2.2.2.1 a ha).trans (hLeft.2.2.1 a ha),
      fun r hr => (hRight.2.2.2.2.1 r hr).trans (hLeft.2.2.2.1 r hr), by omega⟩

/-! ### Part 2: Pure Hit-Check Helper (`memberHHitChk_spec`) -/

private theorem memberHHitChk_spec (s₀ : RAMState) :
    let res := memberHHitChk.execPure s₀
    let lo := s₀.regs regT1_0
    let hit := lo < s₀.regs regLenL ∧ s₀.arrs arrSLK lo = s₀.regs regT2_2 ∧
      s₀.arrs arrSLV lo / s₀.regs regPrefL +
        s₀.regs regSplitD * (s₀.regs regT2_0 % s₀.regs regSplitQ) <
        s₀.arrs arrK (s₀.regs regSplitIdx)
    (hit → res.1.regs regMemFound = 1 ∧ res.1.regs regMemCodeL = s₀.arrs arrSLV lo ∧
      res.1.regs regMemCodeR = s₀.regs regT2_0) ∧
    (¬ hit → res.1.regs regMemFound = s₀.regs regMemFound ∧
      res.1.regs regMemCodeL = s₀.regs regMemCodeL ∧
      res.1.regs regMemCodeR = s₀.regs regMemCodeR) ∧
    res.1.arrs = s₀.arrs ∧
    (∀ r, (r < 97 ∨ (100 ≤ r ∧ r < 127) ∨ 130 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 35 := by
  set lo := s₀.regs regT1_0
  set lenL := s₀.regs regLenL
  set w := s₀.regs regT2_2
  set codeL := s₀.arrs arrSLV lo
  set codeR := s₀.regs regT2_0
  set es := codeL / s₀.regs regPrefL + s₀.regs regSplitD * (codeR % s₀.regs regSplitQ)
  set Ks := s₀.arrs arrK (s₀.regs regSplitIdx)
  by_cases h1 : lo < lenL
  · by_cases h2 : s₀.arrs arrSLK lo = w
    · set s1 := (s₀.setReg regT2_3 codeL).setReg regT2_4 es
      by_cases h3 : es < Ks
      · have hst : memberHHitChk.execPure s₀ =
            (((s1.setReg regMemFound 1).setReg regMemCodeL codeL).setReg regMemCodeR codeR,
             (memberHHitChk.execPure s₀).2) ∧ (memberHHitChk.execPure s₀).2 ≤ 35 := by
          simp only [memberHHitChk, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
            RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite,
            RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
            RAMExpr.eval_mul, RAMExpr.eval_div, RAMExpr.eval_mod, RAMExpr.eval_eq,
            RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
            RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_div, RAMExpr.cost_mod,
            RAMExpr.cost_eq, RAMExpr.cost_lt, show s₀.regs regT1_0 = lo from rfl,
            show s₀.regs regLenL = lenL from rfl, show s₀.regs regT2_2 = w from rfl, h1, h2,
            ↓reduceIte, ite_one_ne_zero, RAMState.setReg_regs_same, RAMState.setReg_arrs,
            RAMState.setReg_regs_ne _ (by decide : regPrefL ≠ regT2_3),
            RAMState.setReg_regs_ne _ (by decide : regSplitD ≠ regT2_3),
            RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_3),
            RAMState.setReg_regs_ne _ (by decide : regSplitQ ≠ regT2_3),
            RAMState.setReg_regs_ne _ (by decide : regSplitIdx ≠ regT2_4),
            RAMState.setReg_regs_ne _ (by decide : regSplitIdx ≠ regT2_3),
            RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regMemFound),
            RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_4),
            RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regMemCodeL),
            RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regMemFound),
            RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_4),
            show s₀.arrs arrSLV lo = codeL from rfl, show s₀.regs regT2_0 = codeR from rfl,
            show codeL / s₀.regs regPrefL + s₀.regs regSplitD * (codeR % s₀.regs regSplitQ) = es
              from rfl,
            show s₀.arrs arrK (s₀.regs regSplitIdx) = Ks from rfl, h3, s1]
          exact ⟨trivial, by omega⟩
        rw [hst.1]; dsimp only
        refine ⟨fun _ => ⟨by simp [s1],
            by simp [s1, codeL, lo], by simp [s1, codeR]⟩,
          fun hnh => absurd ⟨h1, h2, h3⟩ hnh, by simp [s1],
          fun r hr => by
            have hF : r ≠ regMemFound := by have : regMemFound = 97 := rfl; omega
            have hL : r ≠ regMemCodeL := by have : regMemCodeL = 98 := rfl; omega
            have hR : r ≠ regMemCodeR := by have : regMemCodeR = 99 := rfl; omega
            have h3' : r ≠ regT2_3 := by have : regT2_3 = 128 := rfl; omega
            have h4' : r ≠ regT2_4 := by have : regT2_4 = 129 := rfl; omega
            simp only [s1, RAMState.setReg_regs_ne _ hR, RAMState.setReg_regs_ne _ hL,
              RAMState.setReg_regs_ne _ hF, RAMState.setReg_regs_ne _ h4',
              RAMState.setReg_regs_ne _ h3'],
          hst.2⟩
      · have hst : memberHHitChk.execPure s₀ = (s1, (memberHHitChk.execPure s₀).2) ∧
            (memberHHitChk.execPure s₀).2 ≤ 35 := by
          simp only [memberHHitChk, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
            RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite,
            RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
            RAMExpr.eval_mul, RAMExpr.eval_div, RAMExpr.eval_mod, RAMExpr.eval_eq,
            RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
            RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_div, RAMExpr.cost_mod,
            RAMExpr.cost_eq, RAMExpr.cost_lt, show s₀.regs regT1_0 = lo from rfl,
            show s₀.regs regLenL = lenL from rfl, show s₀.regs regT2_2 = w from rfl, h1, h2,
            ↓reduceIte, ite_one_ne_zero, ite_zero_ne_zero, RAMState.setReg_regs_same,
            RAMState.setReg_arrs, RAMState.setReg_regs_ne _ (by decide : regPrefL ≠ regT2_3),
            RAMState.setReg_regs_ne _ (by decide : regSplitD ≠ regT2_3),
            RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_3),
            RAMState.setReg_regs_ne _ (by decide : regSplitQ ≠ regT2_3),
            RAMState.setReg_regs_ne _ (by decide : regSplitIdx ≠ regT2_4),
            RAMState.setReg_regs_ne _ (by decide : regSplitIdx ≠ regT2_3),
            show s₀.arrs arrSLV lo = codeL from rfl, show s₀.regs regT2_0 = codeR from rfl,
            show codeL / s₀.regs regPrefL + s₀.regs regSplitD * (codeR % s₀.regs regSplitQ) = es
              from rfl,
            show s₀.arrs arrK (s₀.regs regSplitIdx) = Ks from rfl, h3, s1]
          exact ⟨trivial, by omega⟩
        rw [hst.1]; dsimp only
        refine ⟨fun hh => absurd hh.2.2 h3,
          fun _ => ⟨by simp [s1],
            by simp [s1],
            by simp [s1]⟩,
          by simp [s1],
          fun r hr => by
            have h3' : r ≠ regT2_3 := by have : regT2_3 = 128 := rfl; omega
            have h4' : r ≠ regT2_4 := by have : regT2_4 = 129 := rfl; omega
            simp only [s1, RAMState.setReg_regs_ne _ h4', RAMState.setReg_regs_ne _ h3'],
          hst.2⟩
    · have hst : memberHHitChk.execPure s₀ = (s₀, 8) := by
        simp only [memberHHitChk, RAMStmt.execPure_skip, RAMStmt.execPure_ite, RAMExpr.eval_reg,
          RAMExpr.eval_load, RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_reg,
          RAMExpr.cost_load, RAMExpr.cost_eq, RAMExpr.cost_lt,
          show s₀.regs regT1_0 = lo from rfl, show s₀.regs regLenL = lenL from rfl,
          show s₀.regs regT2_2 = w from rfl, h1, h2, ↓reduceIte, ite_one_ne_zero,
          ite_zero_ne_zero]
      rw [hst]; dsimp only
      exact ⟨fun hh => absurd hh.2.1 h2, fun _ => ⟨rfl, rfl, rfl⟩, rfl, fun _ _ => rfl, by omega⟩
  · have hst : memberHHitChk.execPure s₀ = (s₀, 4) := by
      simp only [memberHHitChk, RAMStmt.execPure_skip, RAMStmt.execPure_ite, RAMExpr.eval_reg,
        RAMExpr.eval_load, RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_reg, RAMExpr.cost_load,
        RAMExpr.cost_eq, RAMExpr.cost_lt, show s₀.regs regT1_0 = lo from rfl,
        show s₀.regs regLenL = lenL from rfl, h1, ↓reduceIte, ite_zero_ne_zero]
    rw [hst]; dsimp only
    exact ⟨fun hh => absurd hh.1 h1, fun _ => ⟨rfl, rfl, rfl⟩, rfl, fun _ _ => rfl, by omega⟩

/-! ### Part 3: Magma-Independent Universal Bounds (`memberHProg_bounds`) -/

/-- Magma-independent query, step, and frame bounds for `memberHProg`. -/
theorem memberHProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    {regZ : ℕ} (hZ : regZ < 97 ∨ 130 ≤ regZ)
    (s₀ : RAMState) (ω₀ : O.Ω) (hA : SplitBoxArith s₀) :
    let res := (memberHProg regZ).execDetH O s₀ ω₀
    let B := s₀.regs regPSB
    let bitsB := s₀.regs regBitsB
    let bits2 := s₀.regs regBitsB2
    (res.1.regs regMemFound = 0 ∨ res.1.regs regMemFound = 1) ∧
    (∀ a, a ≠ arrPSCoord → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 97 ∨ (100 ≤ r ∧ r < 110) ∨ 130 ≤ r) → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ (2 * B + 2) * (35 * (bitsB + 2) + 72) + 32 * bits2 + 120 ∧
    res.2.2.2 ≤ 2 * B + 1 := by
  set B := s₀.regs regPSB
  set bitsB := s₀.regs regBitsB
  set bits2 := s₀.regs regBitsB2
  set t := s₀.regs regT
  have _ : memberHPresReg regZ := hZ.elim Or.inl (fun h => Or.inr (Or.inr h))
  by_cases ht0 : t = 0
  · by_cases heq : s₀.regs regZ = s₀.arrs arrSLK 0
    · have h0 : (memberHProg regZ).execDetH O s₀ ω₀ =
          (s₀.setReg regMemFound 1, ω₀, 9, 0) := by
        simp only [memberHProg, memberHZeroProg, execDetH_ite, execDetH_assign,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq,
          show s₀.regs regT = 0 from ht0, heq, ↓reduceIte, ite_one_ne_zero]
      rw [h0]; dsimp only
      exact ⟨Or.inr (RAMState.setReg_regs_same _ _ _), fun _ _ => by simp,
        fun r hr => RAMState.setReg_regs_ne _
          (memberHPres_ne regMemFound hr (Or.inl (by decide))) _,
        by omega, by omega⟩
    · have h0 : (memberHProg regZ).execDetH O s₀ ω₀ =
          (s₀.setReg regMemFound 0, ω₀, 9, 0) := by
        simp only [memberHProg, memberHZeroProg, execDetH_ite, execDetH_assign,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq,
          show s₀.regs regT = 0 from ht0, heq, ↓reduceIte, ite_one_ne_zero, ite_zero_ne_zero]
      rw [h0]; dsimp only
      exact ⟨Or.inl (RAMState.setReg_regs_same _ _ _), fun _ _ => by simp,
        fun r hr => RAMState.setReg_regs_ne _
          (memberHPres_ne regMemFound hr (Or.inl (by decide))) _,
        by omega, by omega⟩
  · have ht_pos : 0 < t := by omega
    set lenL := s₀.regs regLenL
    set lenR := s₀.regs regLenR
    set bitsL := s₀.regs regBitsL
    set s1 := ((s₀.setReg regMemFound 0).setReg regMemCodeL 0).setReg regMemCodeR 0
    let Inv (k : ℕ) (u : RAMState) (_ : O.Ω) : Prop :=
      (u.regs regMemFound = 0 ∨ u.regs regMemFound = 1) ∧
      u.arrs = s₀.arrs ∧
      (∀ r, memberHPresReg r → u.regs r = s₀.regs r)
    have hLoop := forUpProg_detH_spec O (by decide : regT2_0 ≠ regT2_1) (.reg regLenR)
      (memberHSearchBody regZ) s1 ω₀ Inv (35 * bitsL + 65) 1
      ⟨Or.inl (by simp [s1]),
       by simp [s1],
       fun r hr => by
         simp only [s1,
           RAMState.setReg_regs_ne _ (memberHPres_ne regT2_0 hr (Or.inr (by decide))),
           RAMState.setReg_regs_ne _ (memberHPres_ne regT2_1 hr (Or.inr (by decide))),
           RAMState.setReg_regs_ne _ (memberHPres_ne regMemCodeR hr (Or.inl (by decide))),
           RAMState.setReg_regs_ne _ (memberHPres_ne regMemCodeL hr (Or.inl (by decide))),
           RAMState.setReg_regs_ne _ (memberHPres_ne regMemFound hr (Or.inl (by decide)))]⟩
      (fun k u ω _ hI hL ⟨hu01, huA, huR⟩ => by
        by_cases hF0 : u.regs regMemFound = 0
        · have huLenL : u.regs regLenL = lenL := huR regLenL (Or.inr (Or.inl (by decide)))
          have huBitsL : u.regs regBitsL = bitsL := huR regBitsL (Or.inr (Or.inl (by decide)))
          set w := (O.mulStep ω (u.regs regZ) (s₀.arrs arrSRK k)).1
          set ω1 := (O.mulStep ω (u.regs regZ) (s₀.arrs arrSRK k)).2
          set u1 := u.setReg regT2_2 w
          have hu1LenL : u1.regs regLenL = lenL := by
            rw [← huLenL]; simp [u1]
          have hu1BitsL : u1.regs regBitsL = bitsL := by
            rw [← huBitsL]; simp [u1]
          have hBSH := RAMStmt.execDetH_pure O (p := binSearchProg arrSLK regLenL regBitsL regT2_2
            regT1_0 regT1_1 regT1_2 regT1_3 regT1_4) (binSearchProg_isPure ..) u1 ω1
          have hBS := binSearchProg_spec (arrK := arrSLK) (regLen := regLenL) (regBits := regBitsL)
            (regTarget := regT2_2) (regLo := regT1_0) (regHi := regT1_1) (regMid := regT1_2)
            (regI := regT1_3) (regILim := regT1_4) (by decide) u1
            (by rw [RAMState.setReg_arrs, huA, hu1LenL]; exact hA.hSortedL)
            (by rw [hu1LenL, hu1BitsL]; exact hA.hLenL_bits)
          set u2 := ((binSearchProg arrSLK regLenL regBitsL regT2_2 regT1_0 regT1_1 regT1_2
            regT1_3 regT1_4).execPure u1).1
          set c2 := ((binSearchProg arrSLK regLenL regBitsL regT2_2 regT1_0 regT1_1 regT1_2
            regT1_3 regT1_4).execPure u1).2
          have hu2R : ∀ r, (r < 110 ∨ 125 ≤ r) → u2.regs r = u1.regs r := fun r hr =>
            hBS.2.2.2.2.2.1 r (by have : regT1_0 = 110 := rfl; omega)
              (by have : regT1_1 = 111 := rfl; omega)
              (by have : regT1_2 = 112 := rfl; omega)
              (by have : regT1_3 = 113 := rfl; omega)
              (by have : regT1_4 = 114 := rfl; omega)
          have hu2A : u2.arrs = s₀.arrs := hBS.2.2.2.2.1.trans (by simp [u1, huA])
          have hChkH := RAMStmt.execDetH_pure O memberHHitChk_isPure u2 ω1
          have hChkP := memberHHitChk_spec u2
          set u3 := (memberHHitChk.execPure u2).1
          set c3 := (memberHHitChk.execPure u2).2
          have hbody : (memberHSearchBody regZ).execDetH O u ω =
              (u3, ω1, 3 + (4 + (c2 + c3)), 1) := by
            have huSRK : u.arrs arrSRK k = s₀.arrs arrSRK k := congrFun huA arrSRK ▸ rfl
            simp only [memberHSearchBody, ramSeq_cons_cons, ramSeq_singleton, execDetH_ite,
              execDetH_seq, execDetH_oracleMul, RAMExpr.eval_const, RAMExpr.eval_reg,
              RAMExpr.eval_load, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg,
              RAMExpr.cost_load, RAMExpr.cost_eq, hF0, ↓reduceIte, ite_one_ne_zero, hI, huSRK,
              show (O.mulStep ω (u.regs regZ) (s₀.arrs arrSRK k)).1 = w from rfl,
              show (O.mulStep ω (u.regs regZ) (s₀.arrs arrSRK k)).2 = ω1 from rfl,
              show u.setReg regT2_2 w = u1 from rfl, hBSH, hChkH, u2, c2, u3, c3, add_zero]
          rw [hbody]; dsimp only
          have hu30 : u3.regs regT2_0 = k :=
            (hChkP.2.2.2.1 regT2_0 (Or.inr (Or.inl (by decide)))).trans
              ((hu2R regT2_0 (Or.inr (by decide))).trans
                (by rw [← hI]; simp [u1]))
          have hu31 : u3.regs regT2_1 = RAMExpr.eval s1 (.reg regLenR) :=
            (hChkP.2.2.2.1 regT2_1 (Or.inr (Or.inl (by decide)))).trans
              ((hu2R regT2_1 (Or.inr (by decide))).trans
                (by rw [← hL]; simp [u1]))
          have hc2 : c2 ≤ 35 * bitsL + 20 := by simpa [c2, hu1BitsL] using hBS.2.2.2.2.2.2
          have hc3 : c3 ≤ 35 := hChkP.2.2.2.2
          refine ⟨hu30, hu31, ⟨?_, by rw [RAMState.setReg_arrs, hChkP.2.2.1, hu2A],
              fun r hr => by
                rw [RAMState.setReg_regs_ne _
                  (memberHPres_ne regT2_0 hr (Or.inr (by decide)))]
                have hrChk : r < 97 ∨ (100 ≤ r ∧ r < 127) ∨ 130 ≤ r := by
                  rcases hr with h | ⟨h1, h2⟩ | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl ⟨h1, by omega⟩)
                  · exact Or.inr (Or.inr h)
                have hr2 : r < 110 ∨ 125 ≤ r := by
                  rcases hr with h | ⟨h1, h2⟩ | h <;> omega
                rw [hChkP.2.2.2.1 r hrChk, hu2R r hr2,
                  RAMState.setReg_regs_ne _
                    (memberHPres_ne regT2_2 hr (Or.inr (by decide)))]
                exact huR r hr⟩,
            by omega, le_rfl⟩
          · rw [RAMState.setReg_regs_ne _ (by decide : regMemFound ≠ regT2_0)]
            by_cases hhit : u2.regs regT1_0 < u2.regs regLenL ∧
                u2.arrs arrSLK (u2.regs regT1_0) = u2.regs regT2_2 ∧
                u2.arrs arrSLV (u2.regs regT1_0) / u2.regs regPrefL +
                  u2.regs regSplitD * (u2.regs regT2_0 % u2.regs regSplitQ) <
                  u2.arrs arrK (u2.regs regSplitIdx)
            · exact Or.inr (hChkP.1 hhit).1
            · left; rw [(hChkP.2.1 hhit).1, hu2R regMemFound (Or.inl (by decide)),
                show u1.regs regMemFound = u.regs regMemFound from
                  RAMState.setReg_regs_ne _ (by decide) _, hF0]
        · have hF1 : u.regs regMemFound = 1 := by omega
          have hbody : (memberHSearchBody regZ).execDetH O u ω = (u, ω, 4, 0) := by
            simp only [memberHSearchBody, execDetH_ite, execDetH_skip, RAMExpr.eval_const,
              RAMExpr.eval_reg, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg,
              RAMExpr.cost_eq, hF1, one_ne_zero, ↓reduceIte, ite_zero_ne_zero]
          rw [hbody]; dsimp only
          refine ⟨hI, hL,
            ⟨by rw [RAMState.setReg_regs_ne _ (by decide : regMemFound ≠ regT2_0)]
                exact Or.inr hF1,
             by simp [huA],
             fun r hr => by
               rw [RAMState.setReg_regs_ne _
                 (memberHPres_ne regT2_0 hr (Or.inr (by decide)))]
               exact huR r hr⟩,
            by omega, Nat.zero_le 1⟩)
    have hs1LenR : RAMExpr.eval s1 (.reg regLenR) = lenR := by
      simp [s1, lenR]
    rw [hs1LenR] at hLoop
    rcases hrS : (forUpProg regT2_0 regT2_1 (.reg regLenR) (memberHSearchBody regZ)).execDetH O
        s1 ω₀ with ⟨sS, ωS, cS, qS⟩
    rw [hrS] at hLoop; dsimp only at hLoop
    obtain ⟨_, _, ⟨hS01, hSArr, hSReg⟩, hcS, hqS⟩ := hLoop
    have hSA : SplitBoxArith sS :=
      ⟨⟨by rw [hSReg regPSB (Or.inl (by decide))]; exact hA.arith.hB1,
        by rw [hSReg regPSB (Or.inl (by decide)), hSReg regBitsB (Or.inl (by decide))]
           exact hA.arith.hBbits,
        by rw [hSReg regB2 (Or.inl (by decide)), hSReg regPSB (Or.inl (by decide))]
           exact hA.arith.hB2,
        by rw [hSReg regB2 (Or.inl (by decide)), hSReg regBitsB2 (Or.inl (by decide))]
           exact hA.arith.hB2bits,
        fun i hi => by
          rw [hSReg regT (Or.inl (by decide))] at hi; rw [hSArr]; exact hA.arith.hK2 i hi,
        by rw [hSReg regHSize (Or.inl (by decide)), hSReg regT (Or.inl (by decide)), hSArr]
           exact hA.arith.hHSize,
        by rw [hSReg regHSize (Or.inl (by decide)), hSReg regB2 (Or.inl (by decide))]
           exact hA.arith.hHle,
        by rw [hSReg regT (Or.inl (by decide)), hSReg regBitsB2 (Or.inl (by decide))]
           exact hA.arith.ht_lt⟩,
       by rw [hSReg regLenL (Or.inr (Or.inl (by decide)))]; exact hA.hLenL_pos,
       by rw [hSReg regLenL (Or.inr (Or.inl (by decide))), hSReg regPSB (Or.inl (by decide))]
          exact hA.hLenL_lt,
       by rw [hSReg regLenR (Or.inr (Or.inl (by decide)))]; exact hA.hLenR_pos,
       by rw [hSReg regLenR (Or.inr (Or.inl (by decide))), hSReg regPSB (Or.inl (by decide))]
          exact hA.hLenR_lt,
       by rw [hSReg regBitsL (Or.inr (Or.inl (by decide))), hSReg regBitsB (Or.inl (by decide))]
          exact hA.hBitsL_le,
       by rw [hSReg regLenL (Or.inr (Or.inl (by decide))),
            hSReg regBitsL (Or.inr (Or.inl (by decide)))]; exact hA.hLenL_bits,
       fun h => by rw [hSReg regT (Or.inl (by decide))] at h; omega,
       fun _ => by
         rw [hSReg regSplitIdx (Or.inr (Or.inl (by decide))), hSReg regT (Or.inl (by decide))]
         exact hA.hSplitIdx ht_pos,
       fun _ => by
         rw [hSReg regPrefL (Or.inr (Or.inl (by decide))),
           hSReg regSplitIdx (Or.inr (Or.inl (by decide))), hSArr]
         exact hA.hPrefL ht_pos,
       fun _ => by
         rw [hSReg regSplitD (Or.inr (Or.inl (by decide))),
           hSReg regSplitIdx (Or.inr (Or.inl (by decide))), hSArr]
         exact hA.hSplitD ht_pos,
       fun _ => by
         rw [hSReg regSplitQ (Or.inr (Or.inl (by decide))),
           hSReg regSplitD (Or.inr (Or.inl (by decide))),
           hSReg regSplitIdx (Or.inr (Or.inl (by decide))), hSArr]
         exact hA.hSplitQ ht_pos,
       fun _ => by
         rw [hSReg regLenL (Or.inr (Or.inl (by decide))),
           hSReg regPrefL (Or.inr (Or.inl (by decide))),
           hSReg regSplitD (Or.inr (Or.inl (by decide)))]
         exact hA.hLenL_eq ht_pos,
       fun _ => by
         rw [hSReg regLenR (Or.inr (Or.inl (by decide))),
           hSReg regSplitQ (Or.inr (Or.inl (by decide))),
           hSReg regT (Or.inl (by decide)), hSReg regSplitIdx (Or.inr (Or.inl (by decide))), hSArr]
         exact hA.hLenR_eq ht_pos,
       fun i j hij hj => by
         rw [hSReg regLenL (Or.inr (Or.inl (by decide)))] at hj
         rw [hSArr]; exact hA.hSortedL i j hij hj⟩
    have hDecH := RAMStmt.execDetH_pure O memberHDecodeProg_isPure sS ωS
    have hDecP := memberHDecodeProg_bounds sS hSA
      (by rw [hSReg regT (Or.inl (by decide))]; exact ht_pos)
    set sF := (memberHDecodeProg.execPure sS).1
    set cD := (memberHDecodeProg.execPure sS).2
    have hfull : (memberHProg regZ).execDetH O s₀ ω₀ =
        (sF, ωS, 3 + (6 + cS + cD), qS) := by
      simp only [memberHProg, memberHPosProg, memberHSearchProg, ramSeq_cons_cons,
        ramSeq_singleton, execDetH_ite, execDetH_seq, execDetH_assign, RAMExpr.eval_const,
        RAMExpr.eval_reg, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq,
        show s₀.regs regT = t from rfl, ht0, ↓reduceIte, ite_zero_ne_zero,
        show ((s₀.setReg regMemFound 0).setReg regMemCodeL 0).setReg regMemCodeR 0 = s1 from rfl,
        hrS, hDecH, sF, cD, add_zero, zero_add]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
    rw [hfull]; dsimp only
    have hS01' : sF.regs regMemFound = 0 ∨ sF.regs regMemFound = 1 := by
      rw [hDecP.2.1 regMemFound (Or.inl (by decide))]; exact hS01
    refine ⟨hS01',
      fun a ha => (hDecP.1 a ha).trans (congrFun hSArr a),
      fun r hr => (hDecP.2.1 r (by rcases hr with h | ⟨h1, h2⟩ | h <;> omega)).trans (hSReg r hr),
      ?_, ?_⟩
    · have hcS' : cS ≤ 1 + 6 + lenR * (35 * bitsL + 65 + 7) := by
        simpa using hcS
      have hcD' : cD ≤ 32 * t + 60 := by
        simpa [hSReg regT (Or.inl (by decide))] using hDecP.2.2
      have hLenR_lt : lenR < 2 * B + 2 := hA.hLenR_lt
      have hBitsL_le : bitsL ≤ bitsB + 2 := hA.hBitsL_le
      have ht_lt : t < bits2 := hA.arith.ht_lt
      have hm1 : lenR * (35 * bitsL + 65 + 7) ≤ (2 * B + 2) * (35 * (bitsB + 2) + 72) :=
        Nat.mul_le_mul (le_of_lt hLenR_lt) (by omega)
      dsimp only [B, bitsB, bits2, t, lenR, bitsL] at hcS' hcD' hm1 ht_lt ⊢
      omega
    · have hqS' : qS ≤ lenR := by simpa using hqS
      have hLenR_lt : lenR < 2 * B + 2 := hA.hLenR_lt
      dsimp only [B, lenR] at hqS' hLenR_lt ⊢; omega

/-! ### Part 4: Full Group-Correctness Specification (`memberHProg_spec`) -/

/-- Full group-correctness specification of `memberHProg`: under `SplitBoxReady O s₀ ω₀ inv` and
`O.decode ω₀ (s₀.regs regZ) = some z`, sets `regMemFound = 1 ↔ z ∈ inv.subgroup`, decodes the
exact `MonomialGroup` coordinates of `z` into `arrPSCoord[0..t-1]`, extends `O.decode`
monotonically, and preserves `SplitBoxReady` (with updated `ω'`) and all other arrays/registers. -/
theorem memberHProg_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    {regZ : ℕ} (hZ : regZ < 97 ∨ 130 ≤ regZ)
    (s₀ : RAMState) (ω₀ : O.Ω) (inv : GenPSInv O s₀ ω₀) (hSB : SplitBoxReady O s₀ ω₀ inv)
    (z : G) (hz : O.decode ω₀ (s₀.regs regZ) = some z) :
    let res := (memberHProg regZ).execDetH O s₀ ω₀
    (res.1.regs regMemFound = 0 ∨ res.1.regs regMemFound = 1) ∧
    (res.1.regs regMemFound = 1 ↔ z ∈ inv.subgroup) ∧
    (∀ (u : MonomialGroup inv.K inv.L (fun i => by have := inv.hK2 i; omega)),
      evalHom inv.K inv.L (fun i => by have := inv.hK2 i; omega) inv.a inv.hrel u = z →
      ∀ j : Fin inv.t, res.1.arrs arrPSCoord j.val = (u.exp j).val) ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
    (∀ a, a ≠ arrPSCoord → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 97 ∨ (100 ≤ r ∧ r < 110) ∨ 130 ≤ r) → res.1.regs r = s₀.regs r) := by
  let hK : ∀ i, 0 < inv.K i := fun i => by have := inv.hK2 i; omega
  have hZp : memberHPresReg regZ := hZ.elim Or.inl (fun h => Or.inr (Or.inr h))
  by_cases ht0 : inv.t = 0
  · have hT0 : s₀.regs regT = 0 := inv.hT.trans ht0
    have hId0 : O.decode ω₀ (s₀.arrs arrSLK 0) = some 1 := (hSB.hZero ht0).1
    have hsub1 : z ∈ inv.subgroup ↔ z = 1 := by
      constructor
      · rintro ⟨u, hu⟩
        rw [← hu, evalHom_apply]
        exact Finset.prod_eq_one fun i _ => absurd (by omega : i.val < 0) (Nat.not_lt_zero _)
      · rintro rfl; exact Subgroup.one_mem _
    by_cases heq : s₀.regs regZ = s₀.arrs arrSLK 0
    · have hz1 : z = 1 := Option.some.inj (hz.symm.trans (heq ▸ hId0))
      have h0 : (memberHProg regZ).execDetH O s₀ ω₀ = (s₀.setReg regMemFound 1, ω₀, 9, 0) := by
        simp only [memberHProg, memberHZeroProg, execDetH_ite, execDetH_assign,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq, hT0, heq,
          ↓reduceIte, ite_one_ne_zero]
      rw [h0]; dsimp only
      exact ⟨Or.inr (RAMState.setReg_regs_same _ _ _),
        ⟨fun _ => hsub1.mpr hz1, fun _ => RAMState.setReg_regs_same _ _ _⟩,
        fun _ _ j => absurd (by omega : j.val < 0) (Nat.not_lt_zero _),
        fun _ _ h => h, fun _ _ => by simp,
        fun r hr => RAMState.setReg_regs_ne _
          (memberHPres_ne regMemFound hr (Or.inl (by decide))) _⟩
    · have hzne1 : z ≠ 1 := fun h1 => heq (O.decode_inj ω₀ _ _ 1 (h1 ▸ hz) hId0)
      have h0 : (memberHProg regZ).execDetH O s₀ ω₀ = (s₀.setReg regMemFound 0, ω₀, 9, 0) := by
        simp only [memberHProg, memberHZeroProg, execDetH_ite, execDetH_assign,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_eq,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_eq, hT0, heq,
          ↓reduceIte, ite_one_ne_zero, ite_zero_ne_zero]
      rw [h0]; dsimp only
      exact ⟨Or.inl (RAMState.setReg_regs_same _ _ _),
        ⟨fun h => by rw [RAMState.setReg_regs_same] at h; omega,
         fun hm => absurd (hsub1.mp hm) hzne1⟩,
        fun _ _ j => absurd (by omega : j.val < 0) (Nat.not_lt_zero _),
        fun _ _ h => h, fun _ _ => by simp,
        fun r hr => RAMState.setReg_regs_ne _
          (memberHPres_ne regMemFound hr (Or.inl (by decide))) _⟩
  · have ht_pos : 0 < inv.t := by omega
    have hTpos : 0 < s₀.regs regT := by rw [inv.hT]; exact ht_pos
    have hTne : s₀.regs regT ≠ 0 := by omega
    set sIdx := s₀.regs regSplitIdx
    set d := s₀.regs regSplitD
    set Q := s₀.regs regSplitQ
    set lenL := s₀.regs regLenL
    set lenR := s₀.regs regLenR
    set bitsL := s₀.regs regBitsL
    have hs_lt : sIdx < inv.t := by simpa [inv.hT] using hSB.arith.hSplitIdx hTpos
    have hK_ext : ∀ j < inv.t, s₀.arrs arrK j = extNat inv.K j := fun j hj => by
      simpa [extNat_eq, hj] using inv.hKarr ⟨j, hj⟩
    have hPL_eq : s₀.regs regPrefL = ∏ i ∈ Finset.range sIdx, extNat inv.K i := by
      rw [hSB.arith.hPrefL hTpos]
      exact Finset.prod_congr rfl fun i hi => hK_ext i (lt_trans (Finset.mem_range.mp hi) hs_lt)
    have hPL_pos : 1 ≤ s₀.regs regPrefL := by
      rw [hPL_eq]
      exact Finset.one_le_prod fun i hi => by
        have hit : i < inv.t := lt_trans (Finset.mem_range.mp hi) hs_lt
        have := inv.hK2 ⟨i, hit⟩; simp [extNat_eq, hit]; omega
    have hd1 : 1 ≤ d := (hSB.arith.hSplitD hTpos).1
    have hdK : d ≤ inv.K ⟨sIdx, hs_lt⟩ := by
      have h1 := (hSB.arith.hSplitD hTpos).2
      rwa [inv.hKarr ⟨sIdx, hs_lt⟩] at h1
    have hQ1 : 1 ≤ Q := (hSB.arith.hSplitQ hTpos).1
    have hKdQ : inv.K ⟨sIdx, hs_lt⟩ ≤ d * Q := by
      have h1 := (hSB.arith.hSplitQ hTpos).2
      rwa [inv.hKarr ⟨sIdx, hs_lt⟩] at h1
    have hLenL_eq : lenL = (∏ i ∈ Finset.range sIdx, extNat inv.K i) * d := by
      rw [show lenL = s₀.regs regLenL from rfl, hSB.arith.hLenL_eq hTpos, hPL_eq]
    have hLenR_eq : lenR = Q * ∏ k ∈ Finset.range (inv.t - 1 - sIdx),
        extNat inv.K (sIdx + 1 + k) := by
      rw [show lenR = s₀.regs regLenR from rfl, hSB.arith.hLenR_eq hTpos, inv.hT]
      congr 1
      exact Finset.prod_congr rfl fun k hk =>
        hK_ext (sIdx + 1 + k) (by have := Finset.mem_range.mp hk; omega)
    let radL := splitRadL (extNat inv.K) sIdx d
    let genL := splitGenL (extElem inv.a)
    let radR := splitRadR (extNat inv.K) sIdx Q
    let genR := splitGenR (extElem inv.a) sIdx d
    have hGoodPair : ∀ cL cR, cL < lenL → cR < lenR →
        cL / s₀.regs regPrefL + d * (cR % Q) < inv.K ⟨sIdx, hs_lt⟩ →
        z * mixedRadixProd radR genR (inv.t - sIdx) cR =
          mixedRadixProd radL genL (sIdx + 1) cL →
        ∃ u : MonomialGroup inv.K inv.L hK,
          evalHom inv.K inv.L hK inv.a inv.hrel u = z ∧
          (∀ j : Fin inv.t, j.val < sIdx → (u.exp j).val = mixedRadixDigit radL cL j.val) ∧
          (u.exp ⟨sIdx, hs_lt⟩).val =
            mixedRadixDigit radL cL sIdx + d * mixedRadixDigit radR cR 0 ∧
          (∀ j : Fin inv.t, sIdx < j.val →
            (u.exp j).val = mixedRadixDigit radR cR (j.val - sIdx)) := by
      intro cL cR hcL hcR hes hprod
      have hdigS : mixedRadixDigit radL cL sIdx = cL / s₀.regs regPrefL := by
        simp only [mixedRadixDigit_eq]
        have hrad : radL sIdx = d := by simp [radL, splitRadL_eq]
        have hpr : ∏ i ∈ Finset.range sIdx, radL i = s₀.regs regPrefL := by
          rw [hPL_eq]; exact Finset.prod_congr rfl fun i hi => by simp [radL, splitRadL_eq,
                                                                    Finset.mem_range.mp hi]
        rw [hrad, hpr, Nat.mod_eq_of_lt]
        have hcL' : cL < s₀.regs regPrefL * d := by rw [← hSB.arith.hLenL_eq hTpos]; exact hcL
        exact (Nat.div_lt_iff_lt_mul hPL_pos).mpr (by rw [mul_comm]; exact hcL')
      have hdig0 : mixedRadixDigit radR cR 0 = cR % Q := by simp [radR, mixedRadixDigit_eq,
                                                              splitRadR_eq]
      let e : Fin inv.t → ℕ := fun j =>
        if j.val < sIdx then mixedRadixDigit radL cL j.val
        else if j.val = sIdx then mixedRadixDigit radL cL sIdx + d * mixedRadixDigit radR cR 0
        else mixedRadixDigit radR cR (j.val - sIdx)
      have he_lt : ∀ j : Fin inv.t, e j < inv.K j := by
        intro j; dsimp only [e]; split_ifs with h1 h2
        · have hlt := mixedRadixDigit_lt (rad := radL) (code := cL) (j := j.val) (by
            simp only [radL, splitRadL_eq, h1, ↓reduceIte, extNat_eq, j.isLt,
              ↓reduceDIte]; exact hK j)
          simpa [radL, splitRadL_eq, h1, extNat_eq, j.isLt] using hlt
        · have hKj : inv.K j = inv.K ⟨sIdx, hs_lt⟩ := congrArg inv.K (Fin.ext h2)
          rw [hKj, hdigS, hdig0]; exact hes
        · have hne : j.val - sIdx ≠ 0 := by omega
          have hsum : sIdx + (j.val - sIdx) = j.val := by omega
          have hlt := mixedRadixDigit_lt (rad := radR) (code := cR) (j := j.val - sIdx) (by
            simp only [radR, splitRadR_eq, hne, ↓reduceIte, hsum, extNat_eq, j.isLt, ↓reduceDIte]
            exact hK j)
          simpa [radR, splitRadR_eq, hne, hsum, extNat_eq, j.isLt] using hlt
      let u : MonomialGroup inv.K inv.L hK := ⟨fun j => ⟨e j, he_lt j⟩⟩
      have hEq := splitBox_prod_eq_evalHom (d := d) (Q := Q) inv.hK2 inv.hrel hs_lt cL cR e he_lt
        (fun j hj => by simp [e, hj, radL]) (by simp [e, radL, radR])
        (fun j hj => by
          simp [e, radR, show ¬ (j.val < sIdx) by omega, show j.val ≠ sIdx by omega])
      have hu_z : evalHom inv.K inv.L hK inv.a inv.hrel u = z :=
        mul_right_cancel (hEq.trans hprod.symm)
      refine ⟨u, hu_z, fun j hj => by simp [u, e, hj], by simp [u, e],
        fun j hj => by simp [u, e, show ¬ (j.val < sIdx) by omega, show j.val ≠ sIdx by omega]⟩
    set s1 := ((s₀.setReg regMemFound 0).setReg regMemCodeL 0).setReg regMemCodeR 0
    let Inv (k : ℕ) (u : RAMState) (ω : O.Ω) : Prop :=
      (u.regs regMemFound = 0 ∨ u.regs regMemFound = 1) ∧
      (u.regs regMemFound = 1 →
        u.regs regMemCodeL < lenL ∧ u.regs regMemCodeR < lenR ∧
        u.regs regMemCodeL / s₀.regs regPrefL + d * (u.regs regMemCodeR % Q) <
          inv.K ⟨sIdx, hs_lt⟩ ∧
        z * mixedRadixProd radR genR (inv.t - sIdx) (u.regs regMemCodeR) =
          mixedRadixProd radL genL (sIdx + 1) (u.regs regMemCodeL)) ∧
      ((∃ cL < lenL, ∃ cR < k,
          cL / s₀.regs regPrefL + d * (cR % Q) < inv.K ⟨sIdx, hs_lt⟩ ∧
          z * mixedRadixProd radR genR (inv.t - sIdx) cR =
            mixedRadixProd radL genL (sIdx + 1) cL) →
        u.regs regMemFound = 1) ∧
      (∀ h g, O.decode ω₀ h = some g → O.decode ω h = some g) ∧
      u.arrs = s₀.arrs ∧
      (∀ r, memberHPresReg r → u.regs r = s₀.regs r)
    have hLoop := forUpProg_detH_spec O (by decide : regT2_0 ≠ regT2_1) (.reg regLenR)
      (memberHSearchBody regZ) s1 ω₀ Inv (35 * bitsL + 65) 1
      ⟨Or.inl (by simp [s1]),
       fun h => by simp [s1] at h,
       by rintro ⟨_, _, _, hcR, _, _⟩; exact absurd hcR (Nat.not_lt_zero _),
       fun _ _ h => h, by simp [s1],
       fun r hr => by
         simp only [s1,
           RAMState.setReg_regs_ne _ (memberHPres_ne regT2_0 hr (Or.inr (by decide))),
           RAMState.setReg_regs_ne _ (memberHPres_ne regT2_1 hr (Or.inr (by decide))),
           RAMState.setReg_regs_ne _ (memberHPres_ne regMemCodeR hr (Or.inl (by decide))),
           RAMState.setReg_regs_ne _ (memberHPres_ne regMemCodeL hr (Or.inl (by decide))),
           RAMState.setReg_regs_ne _ (memberHPres_ne regMemFound hr (Or.inl (by decide)))]⟩
      (fun k u ω hk hI hL ⟨hu01, huSnd, huCmp, huMono, huA, huR⟩ => by
        have hs1LR : RAMExpr.eval s1 (.reg regLenR) = lenR := by
          simp [s1, lenR]
        have hkR : k < lenR := by simpa [hs1LR] using hk
        by_cases hF0 : u.regs regMemFound = 0
        · have huLenL : u.regs regLenL = lenL := huR regLenL (Or.inr (Or.inl (by decide)))
          have huBitsL : u.regs regBitsL = bitsL := huR regBitsL (Or.inr (Or.inl (by decide)))
          have huZ : u.regs regZ = s₀.regs regZ := huR regZ hZp
          have hTabRk := (hSB.hTabR ht_pos k hkR).1
          have hMul := O.mul_spec ω (u.regs regZ) (s₀.arrs arrSRK k) z
            (mixedRadixProd radR genR (inv.t - sIdx) k)
            (huZ ▸ huMono _ _ hz) (huMono _ _ hTabRk)
          set w := (O.mulStep ω (u.regs regZ) (s₀.arrs arrSRK k)).1
          set ω1 := (O.mulStep ω (u.regs regZ) (s₀.arrs arrSRK k)).2
          set u1 := u.setReg regT2_2 w
          have hu1LenL : u1.regs regLenL = lenL := by rw [← huLenL]; simp [u1]
          have hu1BitsL : u1.regs regBitsL = bitsL := by
            rw [← huBitsL]; simp [u1]
          have hBSH := RAMStmt.execDetH_pure O (p := binSearchProg arrSLK regLenL regBitsL regT2_2
            regT1_0 regT1_1 regT1_2 regT1_3 regT1_4) (binSearchProg_isPure ..) u1 ω1
          have hBS := binSearchProg_spec (arrK := arrSLK) (regLen := regLenL) (regBits := regBitsL)
            (regTarget := regT2_2) (regLo := regT1_0) (regHi := regT1_1) (regMid := regT1_2)
            (regI := regT1_3) (regILim := regT1_4) (by decide) u1
            (by rw [RAMState.setReg_arrs, huA, hu1LenL]; exact hSB.arith.hSortedL)
            (by rw [hu1LenL, hu1BitsL]; exact hSB.arith.hLenL_bits)
          set u2 := ((binSearchProg arrSLK regLenL regBitsL regT2_2 regT1_0 regT1_1 regT1_2
            regT1_3 regT1_4).execPure u1).1
          set c2 := ((binSearchProg arrSLK regLenL regBitsL regT2_2 regT1_0 regT1_1 regT1_2
            regT1_3 regT1_4).execPure u1).2
          have hu2R : ∀ r, (r < 110 ∨ 125 ≤ r) → u2.regs r = u1.regs r := fun r hr =>
            hBS.2.2.2.2.2.1 r (by have : regT1_0 = 110 := rfl; omega)
              (by have : regT1_1 = 111 := rfl; omega)
              (by have : regT1_2 = 112 := rfl; omega)
              (by have : regT1_3 = 113 := rfl; omega)
              (by have : regT1_4 = 114 := rfl; omega)
          have hu2A : u2.arrs = s₀.arrs := hBS.2.2.2.2.1.trans (by simp [u1, huA])
          have hChkH := RAMStmt.execDetH_pure O memberHHitChk_isPure u2 ω1
          have hChkP := memberHHitChk_spec u2
          set u3 := (memberHHitChk.execPure u2).1
          set c3 := (memberHHitChk.execPure u2).2
          have hbody : (memberHSearchBody regZ).execDetH O u ω =
              (u3, ω1, 3 + (4 + (c2 + c3)), 1) := by
            have huSRK : u.arrs arrSRK k = s₀.arrs arrSRK k := congrFun huA arrSRK ▸ rfl
            simp only [memberHSearchBody, ramSeq_cons_cons, ramSeq_singleton, execDetH_ite,
              execDetH_seq, execDetH_oracleMul, RAMExpr.eval_const, RAMExpr.eval_reg,
              RAMExpr.eval_load, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg,
              RAMExpr.cost_load, RAMExpr.cost_eq, hF0, ↓reduceIte, ite_one_ne_zero, hI, huSRK,
              show (O.mulStep ω (u.regs regZ) (s₀.arrs arrSRK k)).1 = w from rfl,
              show (O.mulStep ω (u.regs regZ) (s₀.arrs arrSRK k)).2 = ω1 from rfl,
              show u.setReg regT2_2 w = u1 from rfl, hBSH, hChkH, u2, c2, u3, c3, add_zero]
          rw [hbody]; dsimp only
          have hu20 : u2.regs regT2_0 = k :=
            (hu2R regT2_0 (Or.inr (by decide))).trans (by rw [← hI]; simp [u1])
          have hu22 : u2.regs regT2_2 = w :=
            (hu2R regT2_2 (Or.inr (by decide))).trans (RAMState.setReg_regs_same _ _ _)
          have hu2PL : u2.regs regPrefL = s₀.regs regPrefL :=
            (hu2R regPrefL (Or.inl (by decide))).trans
              (by rw [← huR regPrefL (Or.inr (Or.inl (by decide)))]; simp [u1])
          have hu2D : u2.regs regSplitD = d :=
            (hu2R regSplitD (Or.inl (by decide))).trans
              (by rw [show d = s₀.regs regSplitD from rfl,
                    ← huR regSplitD (Or.inr (Or.inl (by decide)))]
                  simp [u1])
          have hu2Q : u2.regs regSplitQ = Q :=
            (hu2R regSplitQ (Or.inl (by decide))).trans
              (by rw [show Q = s₀.regs regSplitQ from rfl,
                    ← huR regSplitQ (Or.inr (Or.inl (by decide)))]
                  simp [u1])
          have hu2Idx : u2.regs regSplitIdx = sIdx :=
            (hu2R regSplitIdx (Or.inl (by decide))).trans
              (by rw [show sIdx = s₀.regs regSplitIdx from rfl,
                    ← huR regSplitIdx (Or.inr (Or.inl (by decide)))]
                  simp [u1])
          have hu2LL : u2.regs regLenL = lenL := (hu2R regLenL (Or.inl (by decide))).trans hu1LenL
          have hu30 : u3.regs regT2_0 = k :=
            (hChkP.2.2.2.1 regT2_0 (Or.inr (Or.inl (by decide)))).trans hu20
          have hu31 : u3.regs regT2_1 = RAMExpr.eval s1 (.reg regLenR) :=
            (hChkP.2.2.2.1 regT2_1 (Or.inr (Or.inl (by decide)))).trans
              ((hu2R regT2_1 (Or.inr (by decide))).trans
                (by rw [← hL]; simp [u1]))
          have hMono1 : ∀ h g, O.decode ω₀ h = some g → O.decode ω1 h = some g :=
            fun h g hg => hMul.2 h g (huMono h g hg)
          have hc2 : c2 ≤ 35 * bitsL + 20 := by simpa [c2, hu1BitsL] using hBS.2.2.2.2.2.2
          have hc3 : c3 ≤ 35 := hChkP.2.2.2.2
          set lo := u2.regs regT1_0
          let hitP : Prop := lo < u2.regs regLenL ∧ u2.arrs arrSLK lo = u2.regs regT2_2 ∧
            u2.arrs arrSLV lo / u2.regs regPrefL +
              u2.regs regSplitD * (u2.regs regT2_0 % u2.regs regSplitQ) <
              u2.arrs arrK (u2.regs regSplitIdx)
          refine ⟨hu30, hu31, ⟨?_, ?_, ?_, hMono1, by rw [RAMState.setReg_arrs, hChkP.2.2.1, hu2A],
              fun r hr => by
                rw [RAMState.setReg_regs_ne _
                  (memberHPres_ne regT2_0 hr (Or.inr (by decide)))]
                have hrChk : r < 97 ∨ (100 ≤ r ∧ r < 127) ∨ 130 ≤ r := by
                  rcases hr with h | ⟨h1, h2⟩ | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl ⟨h1, by omega⟩)
                  · exact Or.inr (Or.inr h)
                have hr2 : r < 110 ∨ 125 ≤ r := by rcases hr with h | ⟨h1, h2⟩ | h <;> omega
                rw [hChkP.2.2.2.1 r hrChk, hu2R r hr2,
                  RAMState.setReg_regs_ne _
                    (memberHPres_ne regT2_2 hr (Or.inr (by decide)))]
                exact huR r hr⟩,
            by omega, le_rfl⟩
          · rw [RAMState.setReg_regs_ne _ (by decide : regMemFound ≠ regT2_0)]
            by_cases hh : hitP
            · exact Or.inr (hChkP.1 hh).1
            · left; rw [(hChkP.2.1 hh).1, hu2R regMemFound (Or.inl (by decide)),
                show u1.regs regMemFound = u.regs regMemFound from
                  RAMState.setReg_regs_ne _ (by decide) _, hF0]
          · intro h1'
            rw [RAMState.setReg_regs_ne _ (by decide : regMemFound ≠ regT2_0)] at h1'
            rw [RAMState.setReg_regs_ne _ (by decide : regMemCodeL ≠ regT2_0),
              RAMState.setReg_regs_ne _ (by decide : regMemCodeR ≠ regT2_0)]
            by_cases hh : hitP
            · obtain ⟨hF1', hCL', hCR'⟩ := hChkP.1 hh
              rw [hCL', hCR', hu2A, hu20]
              have hloLt : lo < lenL := by have h1 := hh.1; rwa [hu2LL] at h1
              obtain ⟨hVlt, hKd⟩ := hSB.hTabL ht_pos lo hloLt
              have hKeq : s₀.arrs arrSLK lo = w := by simpa [hu2A, hu22] using hh.2.1
              have hD1 : O.decode ω1 w = some (mixedRadixProd radL genL (sIdx + 1)
                  (s₀.arrs arrSLV lo)) := hKeq ▸ hMono1 _ _ hKd
              have hEqG : z * mixedRadixProd radR genR (inv.t - sIdx) k =
                  mixedRadixProd radL genL (sIdx + 1) (s₀.arrs arrSLV lo) :=
                Option.some.inj (hMul.1.symm.trans hD1)
              have hes : s₀.arrs arrSLV lo / s₀.regs regPrefL + d * (k % Q) <
                  inv.K ⟨sIdx, hs_lt⟩ := by
                have h3 := hh.2.2
                rw [hu2A, hu2PL, hu2D, hu20, hu2Q, hu2Idx, inv.hKarr ⟨sIdx, hs_lt⟩] at h3
                exact h3
              exact ⟨hVlt, hkR, hes, hEqG⟩
            · have h0' := (hChkP.2.1 hh).1
              rw [hu2R regMemFound (Or.inl (by decide)),
                show u1.regs regMemFound = u.regs regMemFound from
                  RAMState.setReg_regs_ne _ (by decide) _, hF0] at h0'
              change u3.regs regMemFound = 0 at h0'
              omega
          · rintro ⟨cL, hcL, cR, hcRk, hes, hprod⟩
            rw [RAMState.setReg_regs_ne _ (by decide : regMemFound ≠ regT2_0)]
            by_cases hcRk' : cR < k
            · exact absurd (huCmp ⟨cL, hcL, cR, hcRk', hes, hprod⟩) (by omega)
            · have hcReq : cR = k := by omega
              subst hcReq
              obtain ⟨i, hiL, hvi, hki⟩ := hSB.hHasL ht_pos cL hcL
              have hHandleEq : s₀.arrs arrSLK i = w :=
                O.decode_inj ω1 _ _ (mixedRadixProd radL genL (sIdx + 1) cL)
                  (hMono1 _ _ hki) (hprod ▸ hMul.1)
              have hBSiff := hBS.2.2.2.1
              rw [RAMState.setReg_arrs, huA, hu1LenL, RAMState.setReg_regs_same] at hBSiff
              obtain ⟨hloL, hloK⟩ := hBSiff.mpr ⟨i, hiL, hHandleEq⟩
              obtain ⟨hVlo, hKlo⟩ := hSB.hTabL ht_pos lo hloL
              have hProdEq : mixedRadixProd radL genL (sIdx + 1) (s₀.arrs arrSLV lo) =
                  mixedRadixProd radL genL (sIdx + 1) cL :=
                Option.some.inj ((hMono1 _ _ hKlo).symm.trans (hloK ▸ hprod ▸ hMul.1))
              have hCodeEq : s₀.arrs arrSLV lo = cL :=
                splitBox_left_inj inv.hK2 inv.hrel inv.hinj hs_lt hd1 hdK
                  (by rwa [← hLenL_eq]) (by rwa [← hLenL_eq]) hProdEq
              have hHit : hitP := by
                refine ⟨by rwa [hu2LL], by rw [hu2A, hu22]; exact hloK, ?_⟩
                rw [hu2A, hCodeEq, hu2PL, hu2D, hu20, hu2Q, hu2Idx, inv.hKarr ⟨sIdx, hs_lt⟩]
                exact hes
              exact (hChkP.1 hHit).1
        · have hF1 : u.regs regMemFound = 1 := by omega
          have hbody : (memberHSearchBody regZ).execDetH O u ω = (u, ω, 4, 0) := by
            simp only [memberHSearchBody, execDetH_ite, execDetH_skip, RAMExpr.eval_const,
              RAMExpr.eval_reg, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg,
              RAMExpr.cost_eq, hF1, one_ne_zero, ↓reduceIte, ite_zero_ne_zero]
          rw [hbody]; dsimp only
          refine ⟨hI, hL,
            ⟨by rw [RAMState.setReg_regs_ne _ (by decide : regMemFound ≠ regT2_0)]
                exact Or.inr hF1,
             fun _ => by
               rw [RAMState.setReg_regs_ne _ (by decide : regMemCodeL ≠ regT2_0),
                 RAMState.setReg_regs_ne _ (by decide : regMemCodeR ≠ regT2_0)]
               exact huSnd hF1,
             fun _ => by
               rw [RAMState.setReg_regs_ne _ (by decide : regMemFound ≠ regT2_0)]; exact hF1,
             huMono, by simp [huA],
             fun r hr => by
               rw [RAMState.setReg_regs_ne _
                 (memberHPres_ne regT2_0 hr (Or.inr (by decide)))]
               exact huR r hr⟩,
            by omega, Nat.zero_le 1⟩)
    have hs1LenR : RAMExpr.eval s1 (.reg regLenR) = lenR := by
      simp [s1, lenR]
    rw [hs1LenR] at hLoop
    rcases hrS : (forUpProg regT2_0 regT2_1 (.reg regLenR) (memberHSearchBody regZ)).execDetH O
        s1 ω₀ with ⟨sS, ωS, cS, qS⟩
    rw [hrS] at hLoop; dsimp only at hLoop
    obtain ⟨_, _, ⟨hS01, hSSnd, hSCmp, hSMono, hSArr, hSReg⟩, _, _⟩ := hLoop
    have hSA : SplitBoxArith sS :=
      ⟨⟨by rw [hSReg regPSB (Or.inl (by decide))]; exact hSB.arith.arith.hB1,
        by rw [hSReg regPSB (Or.inl (by decide)), hSReg regBitsB (Or.inl (by decide))]
           exact hSB.arith.arith.hBbits,
        by rw [hSReg regB2 (Or.inl (by decide)), hSReg regPSB (Or.inl (by decide))]
           exact hSB.arith.arith.hB2,
        by rw [hSReg regB2 (Or.inl (by decide)), hSReg regBitsB2 (Or.inl (by decide))]
           exact hSB.arith.arith.hB2bits,
        fun i hi => by
          rw [hSReg regT (Or.inl (by decide))] at hi; rw [hSArr]; exact hSB.arith.arith.hK2 i hi,
        by rw [hSReg regHSize (Or.inl (by decide)), hSReg regT (Or.inl (by decide)), hSArr]
           exact hSB.arith.arith.hHSize,
        by rw [hSReg regHSize (Or.inl (by decide)), hSReg regB2 (Or.inl (by decide))]
           exact hSB.arith.arith.hHle,
        by rw [hSReg regT (Or.inl (by decide)), hSReg regBitsB2 (Or.inl (by decide))]
           exact hSB.arith.arith.ht_lt⟩,
       by rw [hSReg regLenL (Or.inr (Or.inl (by decide)))]; exact hSB.arith.hLenL_pos,
       by rw [hSReg regLenL (Or.inr (Or.inl (by decide))), hSReg regPSB (Or.inl (by decide))]
          exact hSB.arith.hLenL_lt,
       by rw [hSReg regLenR (Or.inr (Or.inl (by decide)))]; exact hSB.arith.hLenR_pos,
       by rw [hSReg regLenR (Or.inr (Or.inl (by decide))), hSReg regPSB (Or.inl (by decide))]
          exact hSB.arith.hLenR_lt,
       by rw [hSReg regBitsL (Or.inr (Or.inl (by decide))), hSReg regBitsB (Or.inl (by decide))]
          exact hSB.arith.hBitsL_le,
       by rw [hSReg regLenL (Or.inr (Or.inl (by decide))),
            hSReg regBitsL (Or.inr (Or.inl (by decide)))]; exact hSB.arith.hLenL_bits,
       fun h => by rw [hSReg regT (Or.inl (by decide))] at h; omega,
       fun _ => by
         rw [hSReg regSplitIdx (Or.inr (Or.inl (by decide))), hSReg regT (Or.inl (by decide))]
         exact hSB.arith.hSplitIdx hTpos,
       fun _ => by
         rw [hSReg regPrefL (Or.inr (Or.inl (by decide))),
           hSReg regSplitIdx (Or.inr (Or.inl (by decide))), hSArr]
         exact hSB.arith.hPrefL hTpos,
       fun _ => by
         rw [hSReg regSplitD (Or.inr (Or.inl (by decide))),
           hSReg regSplitIdx (Or.inr (Or.inl (by decide))), hSArr]
         exact hSB.arith.hSplitD hTpos,
       fun _ => by
         rw [hSReg regSplitQ (Or.inr (Or.inl (by decide))),
           hSReg regSplitD (Or.inr (Or.inl (by decide))),
           hSReg regSplitIdx (Or.inr (Or.inl (by decide))), hSArr]
         exact hSB.arith.hSplitQ hTpos,
       fun _ => by
         rw [hSReg regLenL (Or.inr (Or.inl (by decide))),
           hSReg regPrefL (Or.inr (Or.inl (by decide))),
           hSReg regSplitD (Or.inr (Or.inl (by decide)))]
         exact hSB.arith.hLenL_eq hTpos,
       fun _ => by
         rw [hSReg regLenR (Or.inr (Or.inl (by decide))),
           hSReg regSplitQ (Or.inr (Or.inl (by decide))),
           hSReg regT (Or.inl (by decide)), hSReg regSplitIdx (Or.inr (Or.inl (by decide))), hSArr]
         exact hSB.arith.hLenR_eq hTpos,
       fun i j hij hj => by
         rw [hSReg regLenL (Or.inr (Or.inl (by decide)))] at hj
         rw [hSArr]; exact hSB.arith.hSortedL i j hij hj⟩
    have hDecH := RAMStmt.execDetH_pure O memberHDecodeProg_isPure sS ωS
    have hDecP := memberHDecodeProg_spec sS hSA
      (by rw [hSReg regT (Or.inl (by decide))]; exact hTpos) hS01
      (fun h1 => by rw [hSReg regLenL (Or.inr (Or.inl (by decide)))]; exact (hSSnd h1).1)
    set sF := (memberHDecodeProg.execPure sS).1
    set cD := (memberHDecodeProg.execPure sS).2
    have hfull : (memberHProg regZ).execDetH O s₀ ω₀ = (sF, ωS, 3 + (6 + cS + cD), qS) := by
      simp only [memberHProg, memberHPosProg, memberHSearchProg, ramSeq_cons_cons,
        ramSeq_singleton, execDetH_ite, execDetH_seq, execDetH_assign, RAMExpr.eval_const,
        RAMExpr.eval_reg, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq,
        hTne, ↓reduceIte, ite_zero_ne_zero,
        show ((s₀.setReg regMemFound 0).setReg regMemCodeL 0).setReg regMemCodeR 0 = s1 from rfl,
        hrS, hDecH, sF, cD, add_zero, zero_add]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
    rw [hfull]; dsimp only
    have hF_eq : sF.regs regMemFound = sS.regs regMemFound :=
      hDecP.2.2.1 regMemFound (Or.inl (by decide))
    have hIff : sS.regs regMemFound = 1 ↔ z ∈ inv.subgroup := by
      constructor
      · intro h1
        obtain ⟨hcL, hcR, hes, hprod⟩ := hSSnd h1
        obtain ⟨u, hu, _, _, _⟩ := hGoodPair _ _ hcL hcR hes hprod
        exact ⟨u, hu⟩
      · rintro ⟨u, hu⟩
        obtain ⟨cL, cR, hcL, hcR, hes, hprod⟩ :=
          splitBox_of_monomial inv.hK2 inv.hrel hs_lt hd1 hKdQ u
        rw [← hLenL_eq] at hcL
        rw [← hLenR_eq] at hcR
        rw [hu] at hprod
        have hdigS : mixedRadixDigit radL cL sIdx = cL / s₀.regs regPrefL := by
          simp only [mixedRadixDigit_eq]
          have hrad : radL sIdx = d := by simp [radL, splitRadL_eq]
          have hpr : ∏ i ∈ Finset.range sIdx, radL i = s₀.regs regPrefL := by
            rw [hPL_eq]; exact Finset.prod_congr rfl fun i hi => by
              simp [radL, splitRadL_eq, Finset.mem_range.mp hi]
          rw [hrad, hpr, Nat.mod_eq_of_lt]
          have hcL' : cL < s₀.regs regPrefL * d := by rw [← hSB.arith.hLenL_eq hTpos]; exact hcL
          exact (Nat.div_lt_iff_lt_mul hPL_pos).mpr (by rw [mul_comm]; exact hcL')
        have hdig0 : mixedRadixDigit radR cR 0 = cR % Q := by
          simp [radR, mixedRadixDigit_eq, splitRadR_eq]
        have hes' : cL / s₀.regs regPrefL + d * (cR % Q) < inv.K ⟨sIdx, hs_lt⟩ := by
          rw [← hdigS, ← hdig0, hes]; exact (u.exp ⟨sIdx, hs_lt⟩).isLt
        exact hSCmp ⟨cL, hcL, cR, hcR, hes', hprod⟩
    refine ⟨by rw [hF_eq]; exact hS01, by rw [hF_eq]; exact hIff, ?_, hSMono,
      fun a ha => (hDecP.2.1 a ha).trans (congrFun hSArr a),
      fun r hr => (hDecP.2.2.1 r (by rcases hr with h | ⟨h1, h2⟩ | h <;> omega)).trans (hSReg r hr)⟩
    intro u hu j
    have hF1 : sS.regs regMemFound = 1 := hIff.mpr ⟨u, hu⟩
    obtain ⟨hcL, hcR, hes, hprod⟩ := hSSnd hF1
    obtain ⟨u', hu', hL', hS', hR'⟩ := hGoodPair _ _ hcL hcR hes hprod
    have hu_eq : u' = u := inv.hinj (hu'.trans hu.symm)
    subst hu_eq
    obtain ⟨hDL, hDS, hDR⟩ := hDecP.1 hF1
    rw [hSReg regSplitIdx (Or.inr (Or.inl (by decide))),
      hSReg regSplitD (Or.inr (Or.inl (by decide))), hSArr] at hDL
    rw [hSReg regSplitIdx (Or.inr (Or.inl (by decide))),
      hSReg regSplitD (Or.inr (Or.inl (by decide))),
      hSReg regSplitQ (Or.inr (Or.inl (by decide))), hSArr] at hDS
    rw [hSReg regSplitIdx (Or.inr (Or.inl (by decide))),
      hSReg regSplitQ (Or.inr (Or.inl (by decide))),
      hSReg regT (Or.inl (by decide)), inv.hT, hSArr] at hDR
    have hradL_eq : ∀ i ≤ sIdx, splitRadL (s₀.arrs arrK) sIdx d i = radL i := fun i hi => by
      simp only [radL, splitRadL_eq]; split_ifs with hlt
      · exact hK_ext i (lt_trans hlt hs_lt)
      · rfl
    have hradR_eq : ∀ k < inv.t - sIdx, splitRadR (s₀.arrs arrK) sIdx Q k = radR k := fun k hk => by
      simp only [radR, splitRadR_eq]; split_ifs with h0
      · rfl
      · exact hK_ext (sIdx + k) (by omega)
    have hdigL_eq : ∀ i ≤ sIdx, mixedRadixDigit (splitRadL (s₀.arrs arrK) sIdx d)
        (sS.regs regMemCodeL) i = mixedRadixDigit radL (sS.regs regMemCodeL) i := fun i hi => by
      simp only [mixedRadixDigit_eq]
      rw [hradL_eq i hi]
      congr 2
      exact Finset.prod_congr rfl fun r hr => hradL_eq r (by have := Finset.mem_range.mp hr; omega)
    have hdigR_eq : ∀ k < inv.t - sIdx, mixedRadixDigit (splitRadR (s₀.arrs arrK) sIdx Q)
        (sS.regs regMemCodeR) k = mixedRadixDigit radR (sS.regs regMemCodeR) k := fun k hk => by
      simp only [mixedRadixDigit_eq]
      rw [hradR_eq k hk]
      congr 2
      exact Finset.prod_congr rfl fun r hr => hradR_eq r (by have := Finset.mem_range.mp hr; omega)
    by_cases h1 : j.val < sIdx
    · rw [hDL j.val h1, hdigL_eq j.val (le_of_lt h1), hL' j h1]
    · by_cases h2 : j.val = sIdx
      · have hjEq : j = ⟨sIdx, hs_lt⟩ := Fin.ext h2
        subst hjEq
        rw [hDS, hdigL_eq sIdx le_rfl, hdigR_eq 0 (by omega), hS']
      · have hgt : sIdx < j.val := by omega
        rw [hDR j.val hgt j.isLt, hdigR_eq (j.val - sIdx) (by omega), hR' j hgt]

end Papers.arxiv_2606_23162
