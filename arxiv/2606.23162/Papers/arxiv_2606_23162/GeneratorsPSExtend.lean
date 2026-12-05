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
public import Papers.arxiv_2606_23162.GeneratorsPSMember
public import Papers.arxiv_2606_23162.GeneratorsPSRadix
public import Papers.arxiv_2606_23162.GeneratorsPSSplitBoxLeft
public import Papers.arxiv_2606_23162.GeneratorsPSSplitBox
public import Papers.arxiv_2606_23162.GeneratorsPSTrialDiv
public import Papers.arxiv_2606_23162.HandleOracle
public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relative Order Computation and Subgroup Generator Extension (`bsgsOrderRelProg`)

Given a balanced split-box (`SplitBoxReady O s₀ ω₀ inv`) for `H = range (evalHom K L a)` and a
handle `regCand` decoding to `x ∉ H`, implements `bsgsOrderRelProg`:
1. Computes a positive order multiple `m ∈ [1, B²]` via `bsgsOrderMultProg`.
2. Factors `m` into primes `arrPrimes[0..regNPrimes-1]` via pure `trialDivProg`.
3. Strips redundant prime factors using `ramPowProg` + `memberHProg` to obtain the exact relative
   order `k = orderOf (QuotientGroup.mk x : G ⧸ H) ≥ 2`.
4. Decodes the `MonomialGroup` coordinates of `x ^ k ∈ H` into `arrPSCoord[0..t-1]` and appends
   `(x, k, arrPSCoord)` to `(arrGen, arrK, arrLFlat, regT, regHSize)`, preserving `GenPSArith` on
   every magma and producing the strictly larger subgroup invariant `inv' : GenPSInv` via
   `genPS_extend` whenever `|G| ≤ B²`.

## Main definitions

* `bsgsOrderRelProg`.

## Main results

* `bsgsOrderRelProg_isDetFS`, `bsgsOrderRelProg_bounds`, `bsgsOrderRelProg_spec`.
-/

public section

namespace Papers.arxiv_2606_23162

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

private theorem ne_of_out96 {r c : ℕ} (h : r < 96 ∨ (100 ≤ r ∧ r < 110))
    (hc : (96 ≤ c ∧ c < 100) ∨ 110 ≤ c) : r ≠ c := by omega

private theorem ne_of_sba {r c : ℕ} (h : r = regT ∨ (80 ≤ r ∧ r ≤ 84) ∨ (100 ≤ r ∧ r ≤ 107))
    (hc : c ≠ regT ∧ (c < 80 ∨ 85 ≤ c) ∧ (c < 100 ∨ 108 ≤ c)) : r ≠ c := by
  rcases h with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> [exact hc.1.symm; omega; omega]

/-- Outer registers preserved by `bsgsOrderRelProg` (not updated when extending `H`). -/
private def extPresReg (r : ℕ) : Prop :=
  r = regN ∨ r = regId ∨ (80 ≤ r ∧ r ≤ 94 ∧ r ≠ regHSize)

private theorem genPSArith_transport {s s' : RAMState} (hA : GenPSArith s)
    (hK : s'.arrs arrK = s.arrs arrK)
    (hR : ∀ r, r = regT ∨ (80 ≤ r ∧ r ≤ 84) → s'.regs r = s.regs r) : GenPSArith s' where
  hB1 := by rw [hR regPSB (Or.inr (by decide))]; exact hA.hB1
  hBbits := by
    rw [hR regPSB (Or.inr (by decide)), hR regBitsB (Or.inr (by decide))]; exact hA.hBbits
  hB2 := by rw [hR regB2 (Or.inr (by decide)), hR regPSB (Or.inr (by decide))]; exact hA.hB2
  hB2bits := by
    rw [hR regB2 (Or.inr (by decide)), hR regBitsB2 (Or.inr (by decide))]; exact hA.hB2bits
  hK2 i hi := by rw [hR regT (Or.inl rfl)] at hi; rw [hK]; exact hA.hK2 i hi
  hHSize := by
    rw [hR regHSize (Or.inr (by decide)), hR regT (Or.inl rfl), hK]; exact hA.hHSize
  hHle := by
    rw [hR regHSize (Or.inr (by decide)), hR regB2 (Or.inr (by decide))]; exact hA.hHle
  ht_lt := by
    rw [hR regT (Or.inl rfl), hR regBitsB2 (Or.inr (by decide))]; exact hA.ht_lt

private theorem splitBoxArith_transport {s s' : RAMState} (hA : SplitBoxArith s)
    (hArr : ∀ a, a = arrK ∨ a = arrSLK → s'.arrs a = s.arrs a)
    (hR : ∀ r, r = regT ∨ (80 ≤ r ∧ r ≤ 84) ∨ (100 ≤ r ∧ r ≤ 107) → s'.regs r = s.regs r) :
    SplitBoxArith s' where
  arith := genPSArith_transport hA.arith (hArr arrK (Or.inl rfl))
    (fun r hr => hR r (hr.imp_right Or.inl))
  hLenL_pos := by rw [hR regLenL (Or.inr (Or.inr (by decide)))]; exact hA.hLenL_pos
  hLenL_lt := by
    rw [hR regLenL (Or.inr (Or.inr (by decide))), hR regPSB (Or.inr (Or.inl (by decide)))]
    exact hA.hLenL_lt
  hLenR_pos := by rw [hR regLenR (Or.inr (Or.inr (by decide)))]; exact hA.hLenR_pos
  hLenR_lt := by
    rw [hR regLenR (Or.inr (Or.inr (by decide))), hR regPSB (Or.inr (Or.inl (by decide)))]
    exact hA.hLenR_lt
  hBitsL_le := by
    rw [hR regBitsL (Or.inr (Or.inr (by decide))), hR regBitsB (Or.inr (Or.inl (by decide)))]
    exact hA.hBitsL_le
  hLenL_bits := by
    rw [hR regLenL (Or.inr (Or.inr (by decide))), hR regBitsL (Or.inr (Or.inr (by decide)))]
    exact hA.hLenL_bits
  hZero h := by
    rw [hR regT (Or.inl rfl)] at h
    rw [hR regLenL (Or.inr (Or.inr (by decide))), hR regLenR (Or.inr (Or.inr (by decide))),
      hR regBitsL (Or.inr (Or.inr (by decide)))]
    exact hA.hZero h
  hSplitIdx h := by
    rw [hR regT (Or.inl rfl)] at h
    rw [hR regSplitIdx (Or.inr (Or.inr (by decide))), hR regT (Or.inl rfl)]
    exact hA.hSplitIdx h
  hPrefL h := by
    rw [hR regT (Or.inl rfl)] at h
    rw [hR regPrefL (Or.inr (Or.inr (by decide))), hR regSplitIdx (Or.inr (Or.inr (by decide))),
      hArr arrK (Or.inl rfl)]
    exact hA.hPrefL h
  hSplitD h := by
    rw [hR regT (Or.inl rfl)] at h
    rw [hR regSplitD (Or.inr (Or.inr (by decide))), hR regSplitIdx (Or.inr (Or.inr (by decide))),
      hArr arrK (Or.inl rfl)]
    exact hA.hSplitD h
  hSplitQ h := by
    rw [hR regT (Or.inl rfl)] at h
    rw [hR regSplitQ (Or.inr (Or.inr (by decide))), hR regSplitD (Or.inr (Or.inr (by decide))),
      hR regSplitIdx (Or.inr (Or.inr (by decide))), hArr arrK (Or.inl rfl)]
    exact hA.hSplitQ h
  hLenL_eq h := by
    rw [hR regT (Or.inl rfl)] at h
    rw [hR regLenL (Or.inr (Or.inr (by decide))), hR regPrefL (Or.inr (Or.inr (by decide))),
      hR regSplitD (Or.inr (Or.inr (by decide)))]
    exact hA.hLenL_eq h
  hLenR_eq h := by
    rw [hR regT (Or.inl rfl)] at h
    rw [hR regLenR (Or.inr (Or.inr (by decide))), hR regSplitQ (Or.inr (Or.inr (by decide))),
      hR regT (Or.inl rfl), hR regSplitIdx (Or.inr (Or.inr (by decide))),
      hArr arrK (Or.inl rfl)]
    exact hA.hLenR_eq h
  hSortedL i j hij hj := by
    rw [hR regLenL (Or.inr (Or.inr (by decide)))] at hj
    rw [hArr arrSLK (Or.inr rfl)]
    exact hA.hSortedL i j hij hj

private def genPSInv_transport {G : Type} [CommGroup G] {O : DetHandleOracle G (· * ·)}
    {s s' : RAMState} {ω ω' : O.Ω} (inv : GenPSInv O s ω)
    (hMono : ∀ h g, O.decode ω h = some g → O.decode ω' h = some g)
    (hArr : ∀ a, a = arrGen ∨ a = arrK ∨ a = arrLFlat → s'.arrs a = s.arrs a)
    (hR : ∀ r, r = regT ∨ r = regId ∨ r = regBitsB2 ∨ r = regHSize → s'.regs r = s.regs r) :
    GenPSInv O s' ω' where
  t := inv.t
  K := inv.K
  L := inv.L
  a := inv.a
  hK2 := inv.hK2
  hLlt := inv.hLlt
  hLzero := inv.hLzero
  hrel := inv.hrel
  hinj := inv.hinj
  hId := by rw [hR regId (Or.inr (Or.inl rfl))]; exact hMono _ _ inv.hId
  hT := (hR regT (Or.inl rfl)).trans inv.hT
  hHSize := (hR regHSize (Or.inr (Or.inr (Or.inr rfl)))).trans inv.hHSize
  hGen i := by rw [hArr arrGen (Or.inl rfl)]; exact hMono _ _ (inv.hGen i)
  hKarr i := by rw [hArr arrK (Or.inr (Or.inl rfl))]; exact inv.hKarr i
  hLFarr i j hij := by
    rw [hR regBitsB2 (Or.inr (Or.inr (Or.inl rfl))), hArr arrLFlat (Or.inr (Or.inr rfl))]
    exact inv.hLFarr i j hij

private theorem splitBoxReady_transport {G : Type} [CommGroup G] {O : DetHandleOracle G (· * ·)}
    {s s' : RAMState} {ω ω' : O.Ω} {inv : GenPSInv O s ω}
    (hSB : SplitBoxReady O s ω inv)
    (hMono : ∀ h g, O.decode ω h = some g → O.decode ω' h = some g)
    (hArr : ∀ a, a = arrGen ∨ a = arrK ∨ a = arrLFlat ∨ a = arrSLK ∨ a = arrSLV ∨
      a = arrSRK ∨ a = arrSRV → s'.arrs a = s.arrs a)
    (hR : ∀ r, r = regT ∨ r = regId ∨ (80 ≤ r ∧ r ≤ 84) ∨ (100 ≤ r ∧ r ≤ 107) →
      s'.regs r = s.regs r) :
    SplitBoxReady O s' ω'
      (genPSInv_transport inv hMono
        (fun a ha => hArr a (by rcases ha with rfl | rfl | rfl <;> tauto))
        (fun r hr => hR r (by
          rcases hr with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl (by decide)))
          · exact Or.inr (Or.inr (Or.inl (by decide)))))) where
  arith := splitBoxArith_transport hSB.arith
    (fun a ha => hArr a (by rcases ha with rfl | rfl <;> tauto))
    (fun r hr => hR r (by
      rcases hr with rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))))
  hZero ht0 := by
    obtain ⟨h1, h2⟩ := hSB.hZero ht0
    rw [hArr arrSLK (by tauto), hArr arrSRK (by tauto)]
    exact ⟨hMono _ _ h1, hMono _ _ h2⟩
  hSortedL ht i j hij hj := by
    rw [hR regLenL (Or.inr (Or.inr (Or.inr (by decide))))] at hj
    rw [hArr arrSLK (by tauto)]
    exact hSB.hSortedL ht i j hij hj
  hTabL ht i hi := by
    rw [hR regLenL (Or.inr (Or.inr (Or.inr (by decide))))] at hi ⊢
    rw [hArr arrSLK (by tauto), hArr arrSLV (by tauto),
      hR regSplitIdx (Or.inr (Or.inr (Or.inr (by decide)))),
      hR regSplitD (Or.inr (Or.inr (Or.inr (by decide))))]
    obtain ⟨h1, h2⟩ := hSB.hTabL ht i hi
    exact ⟨h1, hMono _ _ h2⟩
  hHasL ht codeL hc := by
    rw [hR regLenL (Or.inr (Or.inr (Or.inr (by decide))))] at hc ⊢
    rw [hArr arrSLK (by tauto), hArr arrSLV (by tauto),
      hR regSplitIdx (Or.inr (Or.inr (Or.inr (by decide)))),
      hR regSplitD (Or.inr (Or.inr (Or.inr (by decide))))]
    obtain ⟨i, hi, hvi, hki⟩ := hSB.hHasL ht codeL hc
    exact ⟨i, hi, hvi, hMono _ _ hki⟩
  hTabR ht codeR hc := by
    rw [hR regLenR (Or.inr (Or.inr (Or.inr (by decide))))] at hc
    rw [hArr arrSRK (by tauto), hArr arrSRV (by tauto),
      hR regSplitIdx (Or.inr (Or.inr (Or.inr (by decide)))),
      hR regSplitQ (Or.inr (Or.inr (Or.inr (by decide)))),
      hR regSplitD (Or.inr (Or.inr (Or.inr (by decide))))]
    obtain ⟨h1, h2⟩ := hSB.hTabR ht codeR hc
    exact ⟨hMono _ _ h1, h2⟩

/-! ### Program Definitions -/

private def stripPrimeStep : RAMStmt :=
  ramSeq
    [ .assign regT2_7 (.load arrPrimes (.reg regT2_5)),
      .ite (.eq (.mod (.reg regRelOrd) (.reg regT2_7)) (.const 0))
        (ramSeq
          [ .assign regT2_8 (.div (.reg regRelOrd) (.reg regT2_7)),
            ramPowProg regId regCand regT2_8 regBitsB2 regT2_10
              regT1_0 regT1_1 regT1_2 regT1_3,
            memberHProg regT2_10,
            .ite (.eq (.reg regMemFound) (.const 1))
              (.assign regRelOrd (.reg regT2_8))
              .skip ])
        .skip ]

private def stripPrimesProg : RAMStmt :=
  ramSeq
    [ .assign regRelOrd (.reg regBsgsM),
      forUpProg regT2_5 regT2_6 (.reg regNPrimes) stripPrimeStep ]

private def appendGenCopy : RAMStmt :=
  ramSeq
    [ .store arrGen (.reg regT) (.reg regCand),
      .store arrK (.reg regT) (.reg regRelOrd),
      forUpProg regT2_0 regT2_1 (.reg regT)
        (.store arrLFlat
          (.add (.mul (.reg regT) (.reg regBitsB2)) (.reg regT2_0))
          (.load arrPSCoord (.reg regT2_0))),
      .assign regHSize (.mul (.reg regHSize) (.reg regRelOrd)),
      .assign regT (.add (.reg regT) (.const 1)) ]

private def appendGenGuard : RAMStmt :=
  .ite (.eq (.reg regMemFound) (.const 1))
    (.ite (.lt (.const 1) (.reg regRelOrd))
      (.ite (.lt (.mul (.reg regHSize) (.reg regRelOrd)) (.add (.reg regB2) (.const 1)))
        (.ite (.lt (.add (.reg regT) (.const 1)) (.reg regBitsB2))
          appendGenCopy
          (.assign regGotId (.const 0)))
        (.assign regGotId (.const 0)))
      (.assign regGotId (.const 0)))
    (.assign regGotId (.const 0))

private def appendGenProg : RAMStmt :=
  ramSeq
    [ ramPowProg regId regCand regRelOrd regBitsB2 regT2_10
        regT1_0 regT1_1 regT1_2 regT1_3,
      memberHProg regT2_10,
      appendGenGuard ]

/-- Relative-order and generator-extension subroutine operating on the candidate handle in
`regCand` against the current split-box `(S_L, S_R⁻¹)`. Preserves `GenPSArith` on every magma
and extends `GenPSInv` by one generator `(x, k, L_t)` whenever `x ∉ H` and `|G| ≤ B²`. -/
def bsgsOrderRelProg : RAMStmt :=
  ramSeq
    [ bsgsOrderMultProg regCand regMemFound regBsgsM,
      .ite (.eq (.reg regMemFound) (.const 1))
        (ramSeq
          [ trialDivProg regBsgsM,
            stripPrimesProg,
            appendGenProg ])
        (.assign regGotId (.const 0)) ]

private theorem appendGenCopy_isPure : appendGenCopy.IsPure :=
  ⟨trivial, trivial, forUpProg_isPure trivial, trivial, trivial⟩

private theorem appendGenGuard_isPure : appendGenGuard.IsPure :=
  ⟨⟨⟨⟨appendGenCopy_isPure, trivial⟩, trivial⟩, trivial⟩, trivial⟩

/-- `bsgsOrderRelProg` is `.oracleMul`-only (`IsDetFS`). -/
theorem bsgsOrderRelProg_isDetFS : bsgsOrderRelProg.IsDetFS :=
  ⟨bsgsOrderMultProg_isDetFS ..,
   ⟨⟨(trialDivProg_isPure ..).isDetFS,
     ⟨trivial, forUpProg_isDetFS ⟨trivial,
       ⟨⟨trivial, ramPowProg_isDetFS .., memberHProg_isDetFS .., ⟨trivial, trivial⟩⟩, trivial⟩⟩⟩,
     ⟨ramPowProg_isDetFS .., memberHProg_isDetFS .., appendGenGuard_isPure.isDetFS⟩⟩,
    trivial⟩⟩

/-! ### Part 1: Magma-Independent Step, Query, and `GenPSArith` Bounds -/

private theorem appendGenCopy_spec (s₀ : RAMState) :
    let res := appendGenCopy.execPure s₀
    let t := s₀.regs regT
    let k := s₀.regs regRelOrd
    res.1.regs regT = t + 1 ∧
    res.1.regs regHSize = s₀.regs regHSize * k ∧
    res.1.arrs arrGen t = s₀.regs regCand ∧
    (∀ i < t, res.1.arrs arrGen i = s₀.arrs arrGen i) ∧
    res.1.arrs arrK t = k ∧
    (∀ i < t, res.1.arrs arrK i = s₀.arrs arrK i) ∧
    (∀ j < t, res.1.arrs arrLFlat (t * s₀.regs regBitsB2 + j) = s₀.arrs arrPSCoord j) ∧
    (∀ i j, i < t → j < s₀.regs regBitsB2 →
      res.1.arrs arrLFlat (i * s₀.regs regBitsB2 + j) =
        s₀.arrs arrLFlat (i * s₀.regs regBitsB2 + j)) ∧
    (∀ a, a ≠ arrGen → a ≠ arrK → a ≠ arrLFlat → res.1.arrs a = s₀.arrs a) ∧
    (∀ r < 110, r ≠ regT → r ≠ regHSize → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 20 * t + 35 := by
  set t := s₀.regs regT
  set k := s₀.regs regRelOrd
  set bits2 := s₀.regs regBitsB2
  set s1 := (s₀.setArr arrGen t (s₀.regs regCand)).setArr arrK t k
  let body : RAMStmt :=
    .store arrLFlat (.add (.mul (.reg regT) (.reg regBitsB2)) (.reg regT2_0))
      (.load arrPSCoord (.reg regT2_0))
  let Inv (m : ℕ) (u : RAMState) : Prop :=
    (∀ j < m, u.arrs arrLFlat (t * bits2 + j) = s₀.arrs arrPSCoord j) ∧
    (∀ i j, i < t → j < bits2 →
      u.arrs arrLFlat (i * bits2 + j) = s₀.arrs arrLFlat (i * bits2 + j)) ∧
    (∀ a, a ≠ arrLFlat → u.arrs a = s1.arrs a) ∧
    (∀ r < 110, u.regs r = s₀.regs r)
  have hLoop := forUpProg_spec (by decide : regT2_0 ≠ regT2_1) (.reg regT) body s1 Inv 12
    ⟨fun _ h => absurd h (Nat.not_lt_zero _),
     fun i j _ _ => by
       simp only [RAMState.setReg_arrs, s1,
         RAMState.setArr_arrs_ne_arr _ (by decide : arrLFlat ≠ arrK),
         RAMState.setArr_arrs_ne_arr _ (by decide : arrLFlat ≠ arrGen)],
     fun _ _ => by simp,
     fun r hr => by
       simp only [RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega : r ≠ regT2_0),
         RAMState.setReg_regs_ne _ (by have : regT2_1 = 126 := rfl; omega : r ≠ regT2_1), s1,
         RAMState.setArr_regs]⟩
    (fun m u hm hI hL ⟨hNew, hOld, hArr, hReg⟩ => by
      have huT : u.regs regT = t := hReg regT (by decide)
      have huBi : u.regs regBitsB2 = bits2 := hReg regBitsB2 (by decide)
      have huC : u.arrs arrPSCoord m = s₀.arrs arrPSCoord m := by
        rw [hArr arrPSCoord (by decide)]
        simp [s1]
      have hst : body.execPure u =
          (u.setArr arrLFlat (t * bits2 + m) (s₀.arrs arrPSCoord m), 8) := by
        simp only [body, RAMStmt.execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
          RAMExpr.eval_add, RAMExpr.eval_mul, RAMExpr.cost_reg, RAMExpr.cost_load,
          RAMExpr.cost_add, RAMExpr.cost_mul, huT, huBi, hI, huC]
      rw [hst]; dsimp only
      refine ⟨by simp [hI], by simp [hL],
        ⟨fun j hj => by
           simp only [RAMState.setReg_arrs]
           by_cases hjm : j = m
           · subst hjm; rw [RAMState.setArr_arrs_same]
           · rw [RAMState.setArr_arrs_ne_idx _ _ (by omega)]; exact hNew j (by omega),
         fun i j hit hjb => by
           simp only [RAMState.setReg_arrs]
           have hne : i * bits2 + j ≠ t * bits2 + m := by
             have h1 : i * bits2 + j < (i + 1) * bits2 := by
               have : (i + 1) * bits2 = i * bits2 + bits2 := by ring
               omega
             have h2 : (i + 1) * bits2 ≤ t * bits2 := Nat.mul_le_mul_right bits2 (by omega)
             omega
           rw [RAMState.setArr_arrs_ne_idx _ _ hne]; exact hOld i j hit hjb,
         fun a ha => by
           ext j; simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha]
           exact congrFun (hArr a ha) j,
         fun r hr => by
           rw [RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega : r ≠ regT2_0),
             RAMState.setArr_regs]
           exact hReg r hr⟩,
        by omega⟩)
  have hev : RAMExpr.eval s1 (.reg regT) = t := by simp [s1, t]
  rw [hev] at hLoop
  rcases hLres : (forUpProg regT2_0 regT2_1 (.reg regT) body).execPure s1 with ⟨s2, c2⟩
  rw [hLres] at hLoop; dsimp only at hLoop
  obtain ⟨h2New, h2Old, h2Arr, h2Reg⟩ := hLoop.2.2.1
  have hs2H : s2.regs regHSize = s₀.regs regHSize := h2Reg regHSize (by decide)
  have hs2K : s2.regs regRelOrd = k := h2Reg regRelOrd (by decide)
  have hs2T : s2.regs regT = t := h2Reg regT (by decide)
  have hLres' : (forUpProg regT2_0 regT2_1 (.reg regT)
      (.store arrLFlat (.add (.mul (.reg regT) (.reg regBitsB2)) (.reg regT2_0))
        (.load arrPSCoord (.reg regT2_0)))).execPure s1 = (s2, c2) := hLres
  have hfull : appendGenCopy.execPure s₀ =
      ((s2.setReg regHSize (s₀.regs regHSize * k)).setReg regT (t + 1), 14 + c2) := by
    have hs0T : s₀.regs regT = t := rfl
    have hs0K : s₀.regs regRelOrd = k := rfl
    simp only [appendGenCopy, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
      RAMStmt.execPure_store, RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg,
      RAMExpr.eval_add, RAMExpr.eval_mul, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add,
      RAMExpr.cost_mul, RAMState.setArr_regs, hs0T, hs0K,
      show (s₀.setArr arrGen t (s₀.regs regCand)).setArr arrK t k = s1 from rfl, hLres', hs2H,
      hs2K, RAMState.setReg_regs_ne _ (by decide : regT ≠ regHSize), hs2T]
    exact Prod.ext rfl (by omega)
  rw [hfull]; dsimp only
  have hc2 : c2 ≤ 1 + 6 + t * (12 + 7) := by simpa using hLoop.2.2.2
  have hmul : t * (12 + 7) = 19 * t := by ring
  refine ⟨RAMState.setReg_regs_same _ _ _,
    by rw [RAMState.setReg_regs_ne _ (by decide : regHSize ≠ regT), RAMState.setReg_regs_same],
    by rw [RAMState.setReg_arrs, RAMState.setReg_arrs, h2Arr arrGen (by decide)]
       simp [s1],
    fun i hi => by
      rw [RAMState.setReg_arrs, RAMState.setReg_arrs, h2Arr arrGen (by decide)]
      simp [s1, RAMState.setArr_arrs_ne_idx _ _ (by omega : i ≠ t)],
    by rw [RAMState.setReg_arrs, RAMState.setReg_arrs, h2Arr arrK (by decide)]; simp [s1],
    fun i hi => by
      rw [RAMState.setReg_arrs, RAMState.setReg_arrs, h2Arr arrK (by decide)]
      simp [s1, RAMState.setArr_arrs_ne_idx _ _ (by omega : i ≠ t)],
    fun j hj => by rw [RAMState.setReg_arrs, RAMState.setReg_arrs]; exact h2New j hj,
    fun i j hit hjb => by rw [RAMState.setReg_arrs, RAMState.setReg_arrs]; exact h2Old i j hit hjb,
    fun a h1 h2 h3 => by
      rw [RAMState.setReg_arrs, RAMState.setReg_arrs, h2Arr a h3]
      ext j; simp [s1, RAMState.setArr_arrs_ne_arr _ h2, RAMState.setArr_arrs_ne_arr _ h1],
    fun r hr hT hH => by
      rw [RAMState.setReg_regs_ne _ hT, RAMState.setReg_regs_ne _ hH]; exact h2Reg r hr,
    by dsimp only [t] at hc2 hmul ⊢; omega⟩

private theorem stripPrimesProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s₀ : RAMState) (ω₀ : O.Ω) (hA : SplitBoxArith s₀)
    (hNPr : s₀.regs regNPrimes < s₀.regs regBitsB2) :
    let res := stripPrimesProg.execDetH O s₀ ω₀
    let B := s₀.regs regPSB
    let bitsB := s₀.regs regBitsB
    let bits2 := s₀.regs regBitsB2
    SplitBoxArith res.1 ∧
    (∀ a, a ≠ arrPSCoord → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ bits2 * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 70 * bits2 + 180) + 25 ∧
    res.2.2.2 ≤ bits2 * (2 * B + 2 * bits2 + 1) := by
  set B := s₀.regs regPSB
  set bitsB := s₀.regs regBitsB
  set bits2 := s₀.regs regBitsB2
  set cnt := s₀.regs regNPrimes
  set s1 := s₀.setReg regRelOrd (s₀.regs regBsgsM)
  let cStep := (2 * B + 2) * (35 * (bitsB + 2) + 72) + 70 * bits2 + 170
  let qStep := 2 * B + 2 * bits2 + 1
  let Inv (_ : ℕ) (u : RAMState) (_ : O.Ω) : Prop :=
    SplitBoxArith u ∧
    (∀ a, a ≠ arrPSCoord → u.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) → u.regs r = s₀.regs r)
  have hs1Pres : ∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) → s1.regs r = s₀.regs r := fun r hr =>
    RAMState.setReg_regs_ne _ (ne_of_out96 hr (by decide)) _
  have hs1A : SplitBoxArith s1 :=
    splitBoxArith_transport hA (fun a _ => congrFun (RAMState.setReg_arrs _ _ _) a)
      (fun r hr => hs1Pres r
        (by rcases hr with rfl | h | h <;> [left; left; right] <;> [decide; omega; omega]))
  have hLoop := forUpProg_detH_spec O (by decide : regT2_5 ≠ regT2_6) (.reg regNPrimes)
    stripPrimeStep s1 ω₀ Inv cStep qStep
    ⟨splitBoxArith_transport hs1A (fun _ _ => by simp) (fun r hr => by
       simp [RAMState.setReg_regs_ne _ (ne_of_sba (c := regT2_5) hr (by decide)),
         RAMState.setReg_regs_ne _ (ne_of_sba (c := regT2_6) hr (by decide))]),
     fun _ _ => by simp [s1],
     fun r hr => by
       simp only [RAMState.setReg_regs_ne _ (ne_of_out96 (c := regT2_5) hr (by decide)),
         RAMState.setReg_regs_ne _ (ne_of_out96 (c := regT2_6) hr (by decide))]
       exact hs1Pres r hr⟩
    (fun i u ω _ hI hL ⟨huA, huArr, huReg⟩ => by
      set p := u.arrs arrPrimes i
      set u1 := u.setReg regT2_7 p
      by_cases hdvd : u.regs regRelOrd % p = 0
      · set cand := u.regs regRelOrd / p
        set u2 := u1.setReg regT2_8 cand
        have hu2Bi2 : u2.regs regBitsB2 = bits2 := by
          rw [show bits2 = s₀.regs regBitsB2 from rfl, ← huReg regBitsB2 (Or.inl (by decide))]
          simp [u2, u1]
        have hPow := ramPowProg_bounds O (regId := regId) (regBase := regCand) (regExp := regT2_8)
          (regBits := regBitsB2) (regRes := regT2_10) (regCur := regT1_0) (regE := regT1_1)
          (regI := regT1_2) (regILim := regT1_3) (by decide) u2 ω
        rcases hrP : (ramPowProg regId regCand regT2_8 regBitsB2 regT2_10
            regT1_0 regT1_1 regT1_2 regT1_3).execDetH O u2 ω with ⟨uP, ωP, cP, qP⟩
        rw [hrP] at hPow; dsimp only at hPow
        obtain ⟨hPArr, hPReg, hPc, hPq⟩ := hPow
        rw [hu2Bi2] at hPc hPq
        have huPA : SplitBoxArith uP :=
          splitBoxArith_transport huA
            (fun a _ => by rw [hPArr]; simp [u2, u1])
            (fun r hr => by
              rw [hPReg r (ne_of_sba hr (by decide)) (ne_of_sba hr (by decide))
                (ne_of_sba hr (by decide)) (ne_of_sba hr (by decide)) (ne_of_sba hr (by decide))]
              simp [u2, u1, RAMState.setReg_regs_ne _ (ne_of_sba (c := regT2_8) hr (by decide)),
                RAMState.setReg_regs_ne _ (ne_of_sba (c := regT2_7) hr (by decide))])
        have hMem := memberHProg_bounds O (regZ := regT2_10) (Or.inr (by decide)) uP ωP huPA
        rcases hrM : (memberHProg regT2_10).execDetH O uP ωP with ⟨uM, ωM, cM, qM⟩
        rw [hrM] at hMem; dsimp only at hMem
        obtain ⟨hM01, hMArr, hMReg, hMc, hMq⟩ := hMem
        have huPB : uP.regs regPSB = B :=
          (hPReg regPSB (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (by rw [show B = s₀.regs regPSB from rfl, ← huReg regPSB (Or.inl (by decide))]
                simp [u2, u1])
        have huPBi : uP.regs regBitsB = bitsB :=
          (hPReg regBitsB (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            (by rw [show bitsB = s₀.regs regBitsB from rfl, ← huReg regBitsB (Or.inl (by decide))]
                simp [u2, u1])
        have huPBi2 : uP.regs regBitsB2 = bits2 :=
          (hPReg regBitsB2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hu2Bi2
        rw [huPB, huPBi, huPBi2] at hMc
        rw [huPB] at hMq
        have huM5 : uM.regs regT2_5 = i :=
          (hMReg regT2_5 (Or.inr (Or.inr (by decide)))).trans
            ((hPReg regT2_5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (by rw [← hI]; simp [u2, u1]))
        have huM6 : uM.regs regT2_6 = RAMExpr.eval s1 (.reg regNPrimes) :=
          (hMReg regT2_6 (Or.inr (Or.inr (by decide)))).trans
            ((hPReg regT2_6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (by rw [← hL]; simp [u2, u1]))
        have huM8 : uM.regs regT2_8 = cand :=
          (hMReg regT2_8 (Or.inr (Or.inr (by decide)))).trans
            ((hPReg regT2_8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (by simp [u2]))
        have huMReg : ∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) → uM.regs r = s₀.regs r := fun r hr => by
          have hrM : r < 97 ∨ (100 ≤ r ∧ r < 110) ∨ 130 ≤ r := by
            rcases hr with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inl h)
          rw [hMReg r hrM,
            hPReg r (ne_of_out96 hr (by decide)) (ne_of_out96 hr (by decide))
              (ne_of_out96 hr (by decide)) (ne_of_out96 hr (by decide))
              (ne_of_out96 hr (by decide))]
          simp only [u2, u1, RAMState.setReg_regs_ne _ (ne_of_out96 (c := regT2_8) hr (by decide)),
            RAMState.setReg_regs_ne _ (ne_of_out96 (c := regT2_7) hr (by decide))]
          exact huReg r hr
        have huMArr : ∀ a, a ≠ arrPSCoord → uM.arrs a = s₀.arrs a := fun a ha => by
          rw [hMArr a ha, hPArr]; simp only [u2, u1, RAMState.setReg_arrs]; exact huArr a ha
        have hu1Rel : u1.regs regRelOrd = u.regs regRelOrd :=
          RAMState.setReg_regs_ne _ (by decide) _
        have hu17 : u1.regs regT2_7 = p := RAMState.setReg_regs_same _ _ _
        by_cases hM1 : uM.regs regMemFound = 1
        · have hstep : stripPrimeStep.execDetH O u ω =
              (uM.setReg regRelOrd cand, ωM, 17 + (cP + cM), qP + qM) := by
            simp only [stripPrimeStep, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
              execDetH_assign, execDetH_ite, RAMExpr.eval_const, RAMExpr.eval_reg,
              RAMExpr.eval_load, RAMExpr.eval_div, RAMExpr.eval_mod, RAMExpr.eval_eq,
              RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_div,
              RAMExpr.cost_mod, RAMExpr.cost_eq, hI, show u.arrs arrPrimes i = p from rfl,
              show u.setReg regT2_7 p = u1 from rfl, hu1Rel, hu17, hdvd, ↓reduceIte,
              ite_one_ne_zero, show u.regs regRelOrd / p = cand from rfl,
              show u1.setReg regT2_8 cand = u2 from rfl, hrP, hrM, hM1, huM8, zero_add, add_zero]
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
          rw [hstep]; dsimp only
          have hRfin : ∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) →
              ((uM.setReg regRelOrd cand).setReg regT2_5 (i + 1)).regs r = s₀.regs r := by
            intro r hr
            rw [RAMState.setReg_regs_ne _ (ne_of_out96 hr (by decide)),
              RAMState.setReg_regs_ne _ (ne_of_out96 hr (by decide))]
            exact huMReg r hr
          refine ⟨by rw [← huM5]; simp,
            by rw [← huM6]; simp,
            ⟨splitBoxArith_transport hA
                (fun a ha => by
                  simp only [RAMState.setReg_arrs]
                  exact huMArr a (by rcases ha with rfl | rfl <;> decide))
                (fun r hr => hRfin r
                  (by rcases hr with rfl | h | h <;> [left; left; right] <;>
                    [decide; omega; omega])),
             fun a ha => by simp only [RAMState.setReg_arrs]; exact huMArr a ha,
             hRfin⟩,
            by dsimp only [cStep] at *; omega, by dsimp only [qStep] at *; omega⟩
        · have hM0 : uM.regs regMemFound = 0 := by omega
          have hstep : stripPrimeStep.execDetH O u ω =
              (uM, ωM, 16 + (cP + cM), qP + qM) := by
            simp only [stripPrimeStep, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
              execDetH_assign, execDetH_ite, execDetH_skip, RAMExpr.eval_const, RAMExpr.eval_reg,
              RAMExpr.eval_load, RAMExpr.eval_div, RAMExpr.eval_mod, RAMExpr.eval_eq,
              RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_div,
              RAMExpr.cost_mod, RAMExpr.cost_eq, hI, show u.arrs arrPrimes i = p from rfl,
              show u.setReg regT2_7 p = u1 from rfl, hu1Rel, hu17, hdvd, ↓reduceIte,
              ite_one_ne_zero, show u.regs regRelOrd / p = cand from rfl,
              show u1.setReg regT2_8 cand = u2 from rfl, hrP, hrM, hM0, zero_ne_one,
              ite_zero_ne_zero, zero_add, add_zero]
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
          rw [hstep]; dsimp only
          have hRfin : ∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) →
              (uM.setReg regT2_5 (i + 1)).regs r = s₀.regs r := fun r hr => by
            rw [RAMState.setReg_regs_ne _
              (by have : regT2_5 = 130 := rfl; rcases hr with h | ⟨_, _⟩ <;> omega)]
            exact huMReg r hr
          refine ⟨huM5, huM6,
            ⟨splitBoxArith_transport hA
                (fun a ha => by
                  simp only [RAMState.setReg_arrs]
                  exact huMArr a (by rcases ha with rfl | rfl <;> decide))
                (fun r hr => hRfin r
                  (by rcases hr with rfl | h | h <;> [left; left; right] <;>
                    [decide; omega; omega])),
             fun a ha => by simp only [RAMState.setReg_arrs]; exact huMArr a ha,
             hRfin⟩,
            by dsimp only [cStep] at *; omega, by dsimp only [qStep] at *; omega⟩
      · have hu1Rel : u1.regs regRelOrd = u.regs regRelOrd :=
          RAMState.setReg_regs_ne _ (by decide) _
        have hu17 : u1.regs regT2_7 = p := RAMState.setReg_regs_same _ _ _
        have hstep : stripPrimeStep.execDetH O u ω = (u1, ω, 9, 0) := by
          simp only [stripPrimeStep, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
            execDetH_assign, execDetH_ite, execDetH_skip, RAMExpr.eval_const, RAMExpr.eval_reg,
            RAMExpr.eval_load, RAMExpr.eval_div, RAMExpr.eval_mod, RAMExpr.eval_eq,
            RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_div,
            RAMExpr.cost_mod, RAMExpr.cost_eq, hI, show u.arrs arrPrimes i = p from rfl,
            show u.setReg regT2_7 p = u1 from rfl, hu1Rel, hu17, hdvd, ↓reduceIte,
            ite_zero_ne_zero]
        rw [hstep]; dsimp only
        have hRfin : ∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) →
            (u1.setReg regT2_5 (i + 1)).regs r = s₀.regs r := fun r hr => by
          simp only [u1, RAMState.setReg_regs_ne _ (ne_of_out96 (c := regT2_5) hr (by decide)),
            RAMState.setReg_regs_ne _ (ne_of_out96 (c := regT2_7) hr (by decide))]
          exact huReg r hr
        refine ⟨by rw [← hI]; simp [u1],
          by rw [← hL]; simp [u1],
          ⟨splitBoxArith_transport hA
              (fun a ha => by
                simp only [u1, RAMState.setReg_arrs]
                exact huArr a (by rcases ha with rfl | rfl <;> decide))
              (fun r hr => hRfin r
                (by rcases hr with rfl | h | h <;> [left; left; right] <;>
                  [decide; omega; omega])),
           fun a ha => by simp only [u1, RAMState.setReg_arrs]; exact huArr a ha,
           hRfin⟩,
          by dsimp only [cStep]; omega, Nat.zero_le _⟩)
  have hev : RAMExpr.eval s1 (.reg regNPrimes) = cnt := by
    simp [s1, cnt]
  rw [hev] at hLoop
  have hfull : stripPrimesProg.execDetH O s₀ ω₀ =
      let r := (forUpProg regT2_5 regT2_6 (.reg regNPrimes) stripPrimeStep).execDetH O s1 ω₀
      (r.1, r.2.1, 2 + r.2.2.1, r.2.2.2) := by
    simp only [stripPrimesProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
      execDetH_assign, RAMExpr.eval_reg, RAMExpr.cost_reg,
      show s₀.setReg regRelOrd (s₀.regs regBsgsM) = s1 from rfl, zero_add]
  rw [hfull]; dsimp only
  have hc : ((forUpProg regT2_5 regT2_6 (.reg regNPrimes) stripPrimeStep).execDetH O s1 ω₀).2.2.1 ≤
      1 + 6 + cnt * (cStep + 7) := by simpa using hLoop.2.2.2.1
  have hq : ((forUpProg regT2_5 regT2_6 (.reg regNPrimes) stripPrimeStep).execDetH O s1 ω₀).2.2.2 ≤
      cnt * qStep := hLoop.2.2.2.2
  have hm1 : cnt * (cStep + 7) ≤
      bits2 * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 70 * bits2 + 180) :=
    Nat.mul_le_mul (le_of_lt hNPr) (by dsimp only [cStep]; omega)
  have hm2 : cnt * qStep ≤ bits2 * (2 * B + 2 * bits2 + 1) :=
    Nat.mul_le_mul_right qStep (le_of_lt hNPr)
  exact ⟨hLoop.2.2.1.1, hLoop.2.2.1.2.1, hLoop.2.2.1.2.2,
    by dsimp only [B, bitsB, bits2, cnt] at hc hm1 ⊢; omega,
    by dsimp only [B, bits2, cnt, qStep] at hq hm2 ⊢; omega⟩

private theorem appendGenProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s₀ : RAMState) (ω₀ : O.Ω) (hA : SplitBoxArith s₀) :
    let res := appendGenProg.execDetH O s₀ ω₀
    let B := s₀.regs regPSB
    let bitsB := s₀.regs regBitsB
    let bits2 := s₀.regs regBitsB2
    GenPSArith res.1 ∧
    (∀ a, a ≠ arrPSCoord → a ≠ arrGen → a ≠ arrK → a ≠ arrLFlat → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, extPresReg r → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤ (2 * B + 2) * (35 * (bitsB + 2) + 72) + 90 * bits2 + 220 ∧
    res.2.2.2 ≤ 2 * B + 2 * bits2 + 1 := by
  set B := s₀.regs regPSB
  set bitsB := s₀.regs regBitsB
  set bits2 := s₀.regs regBitsB2
  have hPow := ramPowProg_bounds O (regId := regId) (regBase := regCand) (regExp := regRelOrd)
    (regBits := regBitsB2) (regRes := regT2_10) (regCur := regT1_0) (regE := regT1_1)
    (regI := regT1_2) (regILim := regT1_3) (by decide) s₀ ω₀
  rcases hrP : (ramPowProg regId regCand regRelOrd regBitsB2 regT2_10
      regT1_0 regT1_1 regT1_2 regT1_3).execDetH O s₀ ω₀ with ⟨s1, ω1, c1, q1⟩
  rw [hrP] at hPow; dsimp only at hPow
  obtain ⟨h1Arr, h1Reg, hc1, hq1⟩ := hPow
  have hs1R110 : ∀ r < 110, s1.regs r = s₀.regs r := fun r hr =>
    h1Reg r (by have : regT2_10 = 135 := rfl; omega)  (by have : regT1_0 = 110 := rfl; omega)
      (by have : regT1_1 = 111 := rfl; omega)
      (by have : regT1_2 = 112 := rfl; omega) (by have : regT1_3 = 113 := rfl; omega)
  have hs1A : SplitBoxArith s1 :=
    splitBoxArith_transport hA (fun _ _ => congrFun h1Arr _)
      (fun r hr => hs1R110 r (by rcases hr with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> [decide; omega; omega]))
  have hMem := memberHProg_bounds O (regZ := regT2_10) (Or.inr (by decide)) s1 ω1 hs1A
  rcases hrM : (memberHProg regT2_10).execDetH O s1 ω1 with ⟨s2, ω2, c2, q2⟩
  rw [hrM] at hMem; dsimp only at hMem
  obtain ⟨_, h2Arr, h2Reg, hc2, hq2⟩ := hMem
  rw [hs1R110 regPSB (by decide), hs1R110 regBitsB (by decide),
    hs1R110 regBitsB2 (by decide)] at hc2
  rw [hs1R110 regPSB (by decide)] at hq2
  have hs2R97 : ∀ r < 97, s2.regs r = s₀.regs r := fun r hr =>
    (h2Reg r (Or.inl hr)).trans (hs1R110 r (by omega))
  have hs2A : GenPSArith s2 :=
    genPSArith_transport hA.arith
      ((h2Arr arrK (by decide)).trans (congrFun h1Arr arrK))
      (fun r hr => hs2R97 r (by rcases hr with rfl | ⟨_, _⟩ <;> [decide; omega]))
  have hG_H := RAMStmt.execDetH_pure O appendGenGuard_isPure s2 ω2
  have hfull : appendGenProg.execDetH O s₀ ω₀ =
      ((appendGenGuard.execPure s2).1, ω2, c1 + (c2 + (appendGenGuard.execPure s2).2), q1 + q2)
      := by
    simp only [appendGenProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq, hrP, hrM, hG_H,
      add_zero]
  rw [hfull]; dsimp only
  have hExtPres : ∀ r, extPresReg r → s2.regs r = s₀.regs r := fun r hr =>
    hs2R97 r (by rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega])
  by_cases hg : s2.regs regMemFound = 1 ∧ 1 < s2.regs regRelOrd ∧
      s2.regs regHSize * s2.regs regRelOrd < s2.regs regB2 + 1 ∧
      s2.regs regT + 1 < s2.regs regBitsB2
  · have hC := appendGenCopy_spec s2
    set s3 := (appendGenCopy.execPure s2).1
    set c3 := (appendGenCopy.execPure s2).2
    have hGe : appendGenGuard.execPure s2 = (s3, 18 + c3) := by
      simp only [appendGenGuard, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
        RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
        RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add,
        RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2,
        ↓reduceIte, ite_one_ne_zero, s3, c3]
      exact Prod.ext rfl (by dsimp only; omega)
    rw [hGe]; dsimp only
    obtain ⟨h3T, h3H, _, _, h3Kt, h3Klt, _, _, h3Arr, h3Reg, hc3⟩ := hC
    have hs3A : GenPSArith s3 :=
      { hB1 := by rw [h3Reg regPSB (by decide) (by decide) (by decide)]; exact hs2A.hB1
        hBbits := by
          rw [h3Reg regPSB (by decide) (by decide) (by decide),
            h3Reg regBitsB (by decide) (by decide) (by decide)]; exact hs2A.hBbits
        hB2 := by
          rw [h3Reg regB2 (by decide) (by decide) (by decide),
            h3Reg regPSB (by decide) (by decide) (by decide)]; exact hs2A.hB2
        hB2bits := by
          rw [h3Reg regB2 (by decide) (by decide) (by decide),
            h3Reg regBitsB2 (by decide) (by decide) (by decide)]; exact hs2A.hB2bits
        hK2 := fun i hi => by
          rw [h3T] at hi
          by_cases hit : i = s2.regs regT
          · subst hit; rw [h3Kt]; omega
          · rw [h3Klt i (by omega)]; exact hs2A.hK2 i (by omega)
        hHSize := by
          rw [h3H, h3T, Finset.prod_range_succ, h3Kt, hs2A.hHSize]
          congr 1
          exact Finset.prod_congr rfl fun i hi => (h3Klt i (Finset.mem_range.mp hi)).symm
        hHle := by rw [h3H, h3Reg regB2 (by decide) (by decide) (by decide)]; omega
        ht_lt := by rw [h3T, h3Reg regBitsB2 (by decide) (by decide) (by decide)]; exact hg.2.2.2 }
    refine ⟨hs3A,
      fun a h1 h2 h3 h4 => (h3Arr a h2 h3 h4).trans ((h2Arr a h1).trans (congrFun h1Arr a)),
      fun r hr => (h3Reg r (by rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega])
 (by have : regT = 0 := rfl; rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega])
        (by rcases hr with rfl | rfl | ⟨_, _, h⟩ <;> [decide; decide; exact h])).trans
        (hExtPres r hr),
      ?_, by dsimp only [B, bits2] at hq1 hq2 ⊢; omega⟩
    have ht_lt : s2.regs regT < bits2 := by
      rw [hs2R97 regT (by decide)]; exact hA.arith.ht_lt
    dsimp only [B, bitsB, bits2] at hc1 hc2 hc3 ht_lt ⊢; omega
  · have hGe : appendGenGuard.execPure s2 = (s2.setReg regGotId 0, (appendGenGuard.execPure s2).2) ∧
        (appendGenGuard.execPure s2).2 ≤ 25 := by
      by_cases g1 : s2.regs regMemFound = 1
      · by_cases g2 : 1 < s2.regs regRelOrd
        · by_cases g3 : s2.regs regHSize * s2.regs regRelOrd < s2.regs regB2 + 1
          · have g4 : ¬ (s2.regs regT + 1 < s2.regs regBitsB2) := fun h => hg ⟨g1, g2, g3, h⟩
            simp only [appendGenGuard, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
              RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
              RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
              RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt, g1, g2, g3,
              g4, ↓reduceIte, ite_one_ne_zero, ite_zero_ne_zero]
            exact ⟨trivial, by omega⟩
          · simp only [appendGenGuard, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
              RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
              RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
              RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt, g1, g2, g3,
              ↓reduceIte, ite_one_ne_zero, ite_zero_ne_zero]
            exact ⟨trivial, by omega⟩
        · simp only [appendGenGuard, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
            RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
            RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
            RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt, g1, g2,
            ↓reduceIte, ite_one_ne_zero, ite_zero_ne_zero]
          exact ⟨trivial, by omega⟩
      · simp only [appendGenGuard, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
          RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt, g1, ↓reduceIte,
          ite_zero_ne_zero]
        exact ⟨trivial, by omega⟩
    rw [hGe.1]; dsimp only
    refine ⟨genPSArith_transport hs2A (congrFun (RAMState.setReg_arrs _ _ _) arrK)
        (fun r hr => RAMState.setReg_regs_ne _
          (by have : regGotId = 95 := rfl; rcases hr with rfl | ⟨_, _⟩ <;> [decide; omega]) _),
      fun a h1 _ _ _ => by rw [RAMState.setReg_arrs]; exact (h2Arr a h1).trans (congrFun h1Arr a),
      fun r hr => (RAMState.setReg_regs_ne _
        (by have : regGotId = 95 := rfl
            rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega]) _).trans
        (hExtPres r hr),
      by dsimp only [B, bitsB, bits2] at hc1 hc2 hGe ⊢; omega,
      by dsimp only [B, bits2] at hq1 hq2 ⊢; omega⟩

/-- Magma-independent universal query, step, frame, and `GenPSArith` bounds for `bsgsOrderRelProg`.
-/
theorem bsgsOrderRelProg_bounds {G : Type} {op : G → G → G} (O : DetHandleOracle G op)
    (s₀ : RAMState) (ω₀ : O.Ω) (hA : SplitBoxArith s₀) :
    let res := bsgsOrderRelProg.execDetH O s₀ ω₀
    let B := s₀.regs regPSB
    let bitsB := s₀.regs regBitsB
    let bits2 := s₀.regs regBitsB2
    GenPSArith res.1 ∧
    (∀ r, (r = regN ∨ r = regId ∨ (80 ≤ r ∧ r ≤ 94 ∧ r ≠ regHSize)) → res.1.regs r = s₀.regs r) ∧
    res.2.2.1 ≤
      (bits2 + 1) * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 90 * bits2 + 220) +
      bitsB * (160 * B + 100) + 160 * B + 60 * bits2 + 200 ∧
    res.2.2.2 ≤ (bits2 + 1) * (2 * B + 2 * bits2 + 1) + 2 * B := by
  set B := s₀.regs regPSB
  set bitsB := s₀.regs regBitsB
  set bits2 := s₀.regs regBitsB2
  have hOM := bsgsOrderMultProg_bounds O (regX := regCand) (regFound := regMemFound)
    (regM := regBsgsM) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) s₀ ω₀ hA.arith.hB1 hA.arith.hBbits
  rcases hr1 : (bsgsOrderMultProg regCand regMemFound regBsgsM).execDetH O s₀ ω₀ with
    ⟨s1, ω1, c1, q1⟩
  rw [hr1] at hOM; dsimp only at hOM
  obtain ⟨h1F01, h1M, h1Arr, h1Reg, hc1, hq1⟩ := hOM
  have hs1A : SplitBoxArith s1 :=
    splitBoxArith_transport hA
      (fun a ha => h1Arr a (by rcases ha with rfl | rfl <;> decide)
        (by rcases ha with rfl | rfl <;> decide) (by rcases ha with rfl | rfl <;> decide)
        (by rcases ha with rfl | rfl <;> decide))
      (fun r hr => h1Reg r (by rcases hr with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> [decide; omega; omega])
        (ne_of_sba hr (by decide)) (ne_of_sba hr (by decide)))
  by_cases hF1 : s1.regs regMemFound = 1
  · obtain ⟨hm1, hmB2⟩ := h1M hF1
    have hs1B : s1.regs regPSB = B := h1Reg regPSB (by decide) (by decide) (by decide)
    have hs1Bi : s1.regs regBitsB = bitsB := h1Reg regBitsB (by decide) (by decide) (by decide)
    have hs1Bi2 : s1.regs regBitsB2 = bits2 := h1Reg regBitsB2 (by decide) (by decide) (by decide)
    have hTD_H := RAMStmt.execDetH_pure O (p := trialDivProg regBsgsM) (trialDivProg_isPure ..)
      s1 ω1
    have hTD_P := trialDivProg_spec (regIn := regBsgsM) s1 hm1
      (by rw [hs1B]; exact hmB2)
      (by rw [hs1Bi2]; exact lt_of_le_of_lt hmB2 (by rw [← hA.arith.hB2]; exact hA.arith.hB2bits))
    set s2 := ((trialDivProg regBsgsM).execPure s1).1
    set c2 := ((trialDivProg regBsgsM).execPure s1).2
    obtain ⟨_, _, h2NPr, h2Arr, h2Reg, hc2⟩ := hTD_P
    rw [hs1B, hs1Bi2] at hc2
    have hs2A : SplitBoxArith s2 :=
      splitBoxArith_transport hs1A
        (fun a ha => h2Arr a (by rcases ha with rfl | rfl <;> decide))
        (fun r hr => h2Reg r (by rcases hr with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> [decide; omega; omega])
          (ne_of_sba hr (by decide)))
    have hStrip := stripPrimesProg_bounds O s2 ω1 hs2A
      (by rw [h2Reg regBitsB2 (by decide) (by decide)]; exact h2NPr)
    rcases hr3 : stripPrimesProg.execDetH O s2 ω1 with ⟨s3, ω3, c3, q3⟩
    rw [hr3] at hStrip; dsimp only at hStrip
    obtain ⟨hs3A, _, h3Reg, hc3, hq3⟩ := hStrip
    have hs2B : s2.regs regPSB = B := (h2Reg regPSB (by decide) (by decide)).trans hs1B
    have hs2Bi : s2.regs regBitsB = bitsB := (h2Reg regBitsB (by decide) (by decide)).trans hs1Bi
    have hs2Bi2 : s2.regs regBitsB2 = bits2 :=
      (h2Reg regBitsB2 (by decide) (by decide)).trans hs1Bi2
    rw [hs2B, hs2Bi, hs2Bi2] at hc3
    rw [hs2B, hs2Bi2] at hq3
    have hApp := appendGenProg_bounds O s3 ω3 hs3A
    rcases hr4 : appendGenProg.execDetH O s3 ω3 with ⟨s4, ω4, c4, q4⟩
    rw [hr4] at hApp; dsimp only at hApp
    obtain ⟨hs4A, _, h4Reg, hc4, hq4⟩ := hApp
    have hs3B : s3.regs regPSB = B := (h3Reg regPSB (Or.inl (by decide))).trans hs2B
    have hs3Bi : s3.regs regBitsB = bitsB := (h3Reg regBitsB (Or.inl (by decide))).trans hs2Bi
    have hs3Bi2 : s3.regs regBitsB2 = bits2 := (h3Reg regBitsB2 (Or.inl (by decide))).trans hs2Bi2
    rw [hs3B, hs3Bi, hs3Bi2] at hc4
    rw [hs3B, hs3Bi2] at hq4
    have hfull : bsgsOrderRelProg.execDetH O s₀ ω₀ =
        (s4, ω4, c1 + (3 + (c2 + (c3 + c4))), q1 + (q3 + q4)) := by
      simp only [bsgsOrderRelProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
        execDetH_ite, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_eq, RAMExpr.cost_const,
        RAMExpr.cost_reg, RAMExpr.cost_eq, hr1, hF1, ↓reduceIte, ite_one_ne_zero, hTD_H, hr3,
        hr4, s2, c2, zero_add]
    rw [hfull]; dsimp only
    refine ⟨hs4A, fun r hr => (h4Reg r hr).trans ((h3Reg r (by
        rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [left; left; left] <;>
          [decide; decide; omega])).trans
        ((h2Reg r (by rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega])
          (by have : regNPrimes = 108 := rfl
              rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega])).trans
          (h1Reg r (by rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega])
            (by have : regMemFound = 97 := rfl
                rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega])
            (by have : regBsgsM = 109 := rfl
                rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega])))),
      ?_, ?_⟩
    · have hm1 : (bits2 + 1) * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 90 * bits2 + 220) =
          bits2 * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 90 * bits2 + 220) +
          ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 90 * bits2 + 220) := by ring
      have hm2 : bits2 * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 70 * bits2 + 180) ≤
          bits2 * ((2 * B + 2) * (35 * (bitsB + 2) + 72) + 90 * bits2 + 220) :=
        Nat.mul_le_mul_left bits2 (by omega)
      dsimp only [B, bitsB, bits2] at hc1 hc2 hc3 hc4 hm1 hm2 ⊢; omega
    · have hm : (bits2 + 1) * (2 * B + 2 * bits2 + 1) =
          bits2 * (2 * B + 2 * bits2 + 1) + (2 * B + 2 * bits2 + 1) := by ring
      dsimp only [B, bits2] at hq1 hq3 hq4 hm ⊢; omega
  · have hF0 : s1.regs regMemFound = 0 := by omega
    have hfull : bsgsOrderRelProg.execDetH O s₀ ω₀ = (s1.setReg regGotId 0, ω1, c1 + 5, q1) := by
      simp only [bsgsOrderRelProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
        execDetH_ite, execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_eq,
        RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq, hr1, hF0, zero_ne_one, ↓reduceIte,
        ite_zero_ne_zero, add_zero]
    rw [hfull]; dsimp only
    exact ⟨genPSArith_transport hs1A.arith (congrFun (RAMState.setReg_arrs _ _ _) arrK)
        (fun r hr => RAMState.setReg_regs_ne _
          (by have : regGotId = 95 := rfl; rcases hr with rfl | ⟨_, _⟩ <;> [decide; omega]) _),
      fun r hr => (RAMState.setReg_regs_ne _
        (by have : regGotId = 95 := rfl
            rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega]) _).trans
        (h1Reg r (by rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega])
          (by have : regMemFound = 97 := rfl
              rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega])
          (by have : regBsgsM = 109 := rfl
              rcases hr with rfl | rfl | ⟨_, _, _⟩ <;> [decide; decide; omega])),
      by dsimp only [B, bitsB, bits2] at hc1 ⊢; omega,
      by dsimp only [B, bits2] at hq1 ⊢; omega⟩

/-! ### Part 2: Prime-Stripping Algebra and Full Group-Correctness (`bsgsOrderRelProg_spec`) -/

private theorem prime_strip_step_dvd {k d p P : ℕ} (hk : 1 ≤ k) (hp : Nat.Prime p)
    (hkd : k ∣ d) (hd : d ∣ k * (p * P)) :
    (p ∣ d ∧ k ∣ d / p → k ∣ d / p ∧ d / p ∣ k * P) ∧
    (¬ (p ∣ d ∧ k ∣ d / p) → k ∣ d ∧ d ∣ k * P) := by
  constructor
  · rintro ⟨hpd, hkd'⟩
    refine ⟨hkd', ?_⟩
    have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
    rw [← hmul, show k * (p * P) = p * (k * P) by ring] at hd
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
  · intro hnot
    refine ⟨hkd, ?_⟩
    obtain ⟨q, hq⟩ := hkd
    have hq_dvd : q ∣ p * P := by
      rw [hq] at hd; exact (Nat.mul_dvd_mul_iff_left (by omega)).mp hd
    have hndvd_q : ¬ (p ∣ q) := by
      intro hpq
      obtain ⟨r, rfl⟩ := hpq
      have hpd : p ∣ d := ⟨k * r, by rw [hq]; ring⟩
      have hdiv : d / p = k * r := by
        rw [hq, show k * (p * r) = p * (k * r) by ring, Nat.mul_div_cancel_left _ hp.pos]
      exact hnot ⟨hpd, ⟨r, hdiv⟩⟩
    have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr hndvd_q
    have hqP : q ∣ P := hcop.symm.dvd_of_dvd_mul_left hq_dvd
    rw [hq]; exact Nat.mul_dvd_mul_left k hqP

private theorem stripPrimesProg_spec {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    (s₀ : RAMState) (ω₀ : O.Ω) (inv : GenPSInv O s₀ ω₀) (hSB : SplitBoxReady O s₀ ω₀ inv)
    (x : G) (hx : O.decode ω₀ (s₀.regs regCand) = some x)
    (hm1 : 1 ≤ s₀.regs regBsgsM) (hmB2 : s₀.regs regBsgsM ≤ s₀.regs regB2)
    (hxm : x ^ s₀.regs regBsgsM = 1)
    (hPrime : ∀ i < s₀.regs regNPrimes, Nat.Prime (s₀.arrs arrPrimes i))
    (hProd : (∏ i ∈ Finset.range (s₀.regs regNPrimes), s₀.arrs arrPrimes i) = s₀.regs regBsgsM) :
    let res := stripPrimesProg.execDetH O s₀ ω₀
    let k := orderOf (QuotientGroup.mk x : G ⧸ inv.subgroup)
    res.1.regs regRelOrd = k ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
    (∀ a, a ≠ arrPSCoord → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) → res.1.regs r = s₀.regs r) := by
  set B := s₀.regs regPSB
  set bitsB := s₀.regs regBitsB
  set bits2 := s₀.regs regBitsB2
  set cnt := s₀.regs regNPrimes
  set m := s₀.regs regBsgsM
  set qx : G ⧸ inv.subgroup := QuotientGroup.mk x
  set k := orderOf qx
  have hqx_m : qx ^ m = 1 := by
    change (QuotientGroup.mk x : G ⧸ inv.subgroup) ^ m = 1
    rw [← QuotientGroup.mk_pow, hxm]; rfl
  have hk_dvd_m : k ∣ m := orderOf_dvd_of_pow_eq_one hqx_m
  have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hk_dvd_m (by omega)
  have hmem_iff : ∀ r : ℕ, x ^ r ∈ inv.subgroup ↔ k ∣ r := fun r => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact orderOf_dvd_iff_pow_eq_one.symm
  have hm_bits : m < 2 ^ bits2 := lt_of_le_of_lt hmB2 hSB.arith.arith.hB2bits
  set s1 := s₀.setReg regRelOrd m
  let cStep := (2 * B + 2) * (35 * (bitsB + 2) + 72) + 70 * bits2 + 170
  let qStep := 2 * B + 2 * bits2 + 1
  let tailProd (i : ℕ) : ℕ := ∏ j ∈ Finset.Ico i cnt, s₀.arrs arrPrimes j
  let Inv (i : ℕ) (u : RAMState) (ω : O.Ω) : Prop :=
    k ∣ u.regs regRelOrd ∧
    u.regs regRelOrd ∣ m ∧
    u.regs regRelOrd ∣ k * tailProd i ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode ω h = some g) ∧
    (∀ a, a ≠ arrPSCoord → u.arrs a = s₀.arrs a) ∧
    (∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) → u.regs r = s₀.regs r)
  have hs1Pres : ∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) → s1.regs r = s₀.regs r := fun r hr =>
    RAMState.setReg_regs_ne _
      (by have : regRelOrd = 96 := rfl; rcases hr with h | ⟨_, _⟩ <;> omega) _
  have hLoop := forUpProg_detH_spec O (by decide : regT2_5 ≠ regT2_6) (.reg regNPrimes)
    stripPrimeStep s1 ω₀ Inv cStep qStep
    ⟨by simp [s1, hk_dvd_m],
     by simp [s1],
     by simp only [RAMState.setReg_regs_ne _ (by decide : regRelOrd ≠ regT2_5),
          RAMState.setReg_regs_ne _ (by decide : regRelOrd ≠ regT2_6), s1,
          RAMState.setReg_regs_same, tailProd, Nat.Ico_zero_eq_range, hProd]
        exact dvd_mul_left m k,
     fun _ _ h => h, fun _ _ => by simp [s1],
     fun r hr => by
       have h5 : r ≠ regT2_5 := by have : regT2_5 = 130 := rfl; rcases hr with h | ⟨_, _⟩ <;> omega
       have h6 : r ≠ regT2_6 := by have : regT2_6 = 131 := rfl; rcases hr with h | ⟨_, _⟩ <;> omega
       simp only [RAMState.setReg_regs_ne _ h5, RAMState.setReg_regs_ne _ h6]
       exact hs1Pres r hr⟩
    (fun i u ω hi_lt hI hL ⟨huKDvd, huMDvd, huTail, huMono, huArr, huReg⟩ => by
      have hi_cnt : i < cnt := by
        simpa [s1, cnt] using hi_lt
      set p := s₀.arrs arrPrimes i
      have hp : Nat.Prime p := hPrime i hi_cnt
      have huPr : u.arrs arrPrimes i = p := congrFun (huArr arrPrimes (by decide)) i
      have htail_split : tailProd i = p * tailProd (i + 1) := by
        dsimp only [tailProd]
        rw [show Finset.Ico i cnt = insert i (Finset.Ico (i + 1) cnt) from
          (Finset.insert_Ico_succ_left_eq_Ico hi_cnt).symm, Finset.prod_insert (by simp)]
      rw [htail_split] at huTail
      have huRel_le : u.regs regRelOrd ≤ m := Nat.le_of_dvd (by omega) huMDvd
      have hStepAlg := prime_strip_step_dvd hk_pos hp huKDvd huTail
      set u1 := u.setReg regT2_7 p
      by_cases hdvd : u.regs regRelOrd % p = 0
      · have hpd : p ∣ u.regs regRelOrd := Nat.dvd_of_mod_eq_zero hdvd
        set cand := u.regs regRelOrd / p
        have hcand_le : cand ≤ m := le_trans (Nat.div_le_self _ _) huRel_le
        set u2 := u1.setReg regT2_8 cand
        have hu2Id : u2.regs regId = s₀.regs regId := by
          rw [← huReg regId (Or.inl (by decide))]; simp [u2, u1]
        have hu2Cand : u2.regs regCand = s₀.regs regCand := by
          rw [← huReg regCand (Or.inl (by decide))]; simp [u2, u1]
        have hu2Bi2 : u2.regs regBitsB2 = bits2 := by
          rw [show bits2 = s₀.regs regBitsB2 from rfl, ← huReg regBitsB2 (Or.inl (by decide))]
          simp [u2, u1]
        have hPow := ramPowProg_spec O (regId := regId) (regBase := regCand) (regExp := regT2_8)
          (regBits := regBitsB2) (regRes := regT2_10) (regCur := regT1_0) (regE := regT1_1)
          (regI := regT1_2) (regILim := regT1_3) (by decide) u2 ω x
          (by rw [hu2Id]; exact huMono _ _ inv.hId)
          (by rw [hu2Cand]; exact huMono _ _ hx)
          (by rw [hu2Bi2, RAMState.setReg_regs_same]; exact lt_of_le_of_lt hcand_le hm_bits)
        rcases hrP : (ramPowProg regId regCand regT2_8 regBitsB2 regT2_10
            regT1_0 regT1_1 regT1_2 regT1_3).execDetH O u2 ω with ⟨uP, ωP, cP, qP⟩
        rw [hrP] at hPow; dsimp only at hPow
        obtain ⟨hPRes, hPMono, hPArr, hPReg, hPc, hPq⟩ := hPow
        rw [RAMState.setReg_regs_same] at hPRes
        rw [hu2Bi2] at hPc hPq
        have hMonoP : ∀ h g, O.decode ω₀ h = some g → O.decode ωP h = some g :=
          fun h g hg => hPMono h g (huMono h g hg)
        have huPR : ∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) → uP.regs r = s₀.regs r := fun r hr => by
          rw [hPReg r (ne_of_out96 hr (by decide)) (ne_of_out96 hr (by decide))
            (ne_of_out96 hr (by decide)) (ne_of_out96 hr (by decide)) (ne_of_out96 hr (by decide))]
          simp only [u2, u1, RAMState.setReg_regs_ne _ (ne_of_out96 (c := regT2_8) hr (by decide)),
            RAMState.setReg_regs_ne _ (ne_of_out96 (c := regT2_7) hr (by decide))]
          exact huReg r hr
        have huPArr : ∀ a, a ≠ arrPSCoord → uP.arrs a = s₀.arrs a := fun a ha => by
          rw [hPArr]; simp only [u2, u1, RAMState.setReg_arrs]; exact huArr a ha
        have huPSB := splitBoxReady_transport hSB hMonoP
          (fun a ha => huPArr a
            (by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
          (fun r hr => huPR r
            (by rcases hr with rfl | rfl | h | h <;> [left; left; left; right] <;>
              [decide; decide; omega; omega]))
        have hMem := memberHProg_spec O (regZ := regT2_10) (Or.inr (by decide)) uP ωP _ huPSB
          (x ^ cand) hPRes
        have hMemB := memberHProg_bounds O (regZ := regT2_10) (Or.inr (by decide)) uP ωP huPSB.arith
        rcases hrM : (memberHProg regT2_10).execDetH O uP ωP with ⟨uM, ωM, cM, qM⟩
        rw [hrM] at hMem hMemB; dsimp only at hMem hMemB
        obtain ⟨hM01, hMIff, _, hMMono, hMArr, hMReg⟩ := hMem
        have hMc := hMemB.2.2.2.1; have hMq := hMemB.2.2.2.2
        rw [huPR regPSB (Or.inl (by decide)), huPR regBitsB (Or.inl (by decide)),
          huPR regBitsB2 (Or.inl (by decide))] at hMc
        rw [huPR regPSB (Or.inl (by decide))] at hMq
        have hMonoM : ∀ h g, O.decode ω₀ h = some g → O.decode ωM h = some g :=
          fun h g hg => hMMono h g (hMonoP h g hg)
        have huM5 : uM.regs regT2_5 = i :=
          (hMReg regT2_5 (Or.inr (Or.inr (by decide)))).trans
            ((hPReg regT2_5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (by rw [← hI]; simp [u2, u1]))
        have huM6 : uM.regs regT2_6 = RAMExpr.eval s1 (.reg regNPrimes) :=
          (hMReg regT2_6 (Or.inr (Or.inr (by decide)))).trans
            ((hPReg regT2_6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (by rw [← hL]; simp [u2, u1]))
        have huM8 : uM.regs regT2_8 = cand :=
          (hMReg regT2_8 (Or.inr (Or.inr (by decide)))).trans
            ((hPReg regT2_8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
              (by simp [u2]))
        have huMReg : ∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) → uM.regs r = s₀.regs r := fun r hr =>
          (hMReg r (by
            rcases hr with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inl h))).trans (huPR r hr)
        have huMArr : ∀ a, a ≠ arrPSCoord → uM.arrs a = s₀.arrs a := fun a ha =>
          (hMArr a ha).trans (huPArr a ha)
        have hMIff' : uM.regs regMemFound = 1 ↔ k ∣ cand := by
          rw [hMIff]; exact hmem_iff cand
        have hu1Rel : u1.regs regRelOrd = u.regs regRelOrd :=
          RAMState.setReg_regs_ne _ (by decide) _
        have hu17 : u1.regs regT2_7 = p := RAMState.setReg_regs_same _ _ _
        by_cases hM1 : uM.regs regMemFound = 1
        · have hstep : stripPrimeStep.execDetH O u ω =
              (uM.setReg regRelOrd cand, ωM, 17 + (cP + cM), qP + qM) := by
            simp only [stripPrimeStep, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
              execDetH_assign, execDetH_ite, RAMExpr.eval_const, RAMExpr.eval_reg,
              RAMExpr.eval_load, RAMExpr.eval_div, RAMExpr.eval_mod, RAMExpr.eval_eq,
              RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_div,
              RAMExpr.cost_mod, RAMExpr.cost_eq, hI, huPr, show u.setReg regT2_7 p = u1 from rfl,
              hu1Rel, hu17, hdvd, ↓reduceIte, ite_one_ne_zero,
              show u.regs regRelOrd / p = cand from rfl,
              show u1.setReg regT2_8 cand = u2 from rfl, hrP, hrM, hM1, huM8, zero_add, add_zero]
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
          rw [hstep]; dsimp only
          obtain ⟨hkc, hct⟩ := hStepAlg.1 ⟨hpd, hMIff'.mp hM1⟩
          refine ⟨by rw [← huM5]; simp,
            by rw [← huM6]; simp,
            ⟨by simpa using hkc,
             by rw [RAMState.setReg_regs_ne _ (by decide : regRelOrd ≠ regT2_5),
                  RAMState.setReg_regs_same]
                exact dvd_trans (Nat.div_dvd_of_dvd hpd) huMDvd,
             by simpa using hct,
             hMonoM, fun a ha => by simp only [RAMState.setReg_arrs]; exact huMArr a ha,
             fun r hr => by
               rw [RAMState.setReg_regs_ne _
                   (by have : regT2_5 = 130 := rfl; rcases hr with h | ⟨_, _⟩ <;> omega),
                 RAMState.setReg_regs_ne _
                   (by have : regRelOrd = 96 := rfl; rcases hr with h | ⟨_, _⟩ <;> omega)]
               exact huMReg r hr⟩,
            by dsimp only [cStep, B, bitsB, bits2] at *; omega,
            by dsimp only [qStep, B, bits2] at *; omega⟩
        · have hM0 : uM.regs regMemFound = 0 := by omega
          have hnot_kd : ¬ (k ∣ cand) := fun h => hM1 (hMIff'.mpr h)
          have hstep : stripPrimeStep.execDetH O u ω = (uM, ωM, 16 + (cP + cM), qP + qM) := by
            simp only [stripPrimeStep, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
              execDetH_assign, execDetH_ite, execDetH_skip, RAMExpr.eval_const, RAMExpr.eval_reg,
              RAMExpr.eval_load, RAMExpr.eval_div, RAMExpr.eval_mod, RAMExpr.eval_eq,
              RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_div,
              RAMExpr.cost_mod, RAMExpr.cost_eq, hI, huPr, show u.setReg regT2_7 p = u1 from rfl,
              hu1Rel, hu17, hdvd, ↓reduceIte, ite_one_ne_zero,
              show u.regs regRelOrd / p = cand from rfl,
              show u1.setReg regT2_8 cand = u2 from rfl, hrP, hrM, hM0, zero_ne_one,
              ite_zero_ne_zero, zero_add, add_zero]
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl))
          rw [hstep]; dsimp only
          have huMRel : uM.regs regRelOrd = u.regs regRelOrd :=
            (hMReg regRelOrd (Or.inl (by decide))).trans
              ((hPReg regRelOrd (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                (by simp [u2, u1]))
          obtain ⟨hkd', hdt'⟩ := hStepAlg.2 (fun h => hnot_kd h.2)
          refine ⟨huM5, huM6,
            ⟨by rw [RAMState.setReg_regs_ne _ (by decide : regRelOrd ≠ regT2_5), huMRel]
                exact hkd',
             by rw [RAMState.setReg_regs_ne _ (by decide : regRelOrd ≠ regT2_5), huMRel]
                exact huMDvd,
             by rw [RAMState.setReg_regs_ne _ (by decide : regRelOrd ≠ regT2_5), huMRel]
                exact hdt',
             hMonoM, fun a ha => by simp only [RAMState.setReg_arrs]; exact huMArr a ha,
             fun r hr => by
               rw [RAMState.setReg_regs_ne _
                 (by have : regT2_5 = 130 := rfl; rcases hr with h | ⟨_, _⟩ <;> omega)]
               exact huMReg r hr⟩,
            by dsimp only [cStep, B, bitsB, bits2] at *; omega,
            by dsimp only [qStep, B, bits2] at *; omega⟩
      · have hnpd : ¬ (p ∣ u.regs regRelOrd) := fun h => hdvd (Nat.mod_eq_zero_of_dvd h)
        have hu1Rel : u1.regs regRelOrd = u.regs regRelOrd :=
          RAMState.setReg_regs_ne _ (by decide) _
        have hu17 : u1.regs regT2_7 = p := RAMState.setReg_regs_same _ _ _
        have hstep : stripPrimeStep.execDetH O u ω = (u1, ω, 9, 0) := by
          simp only [stripPrimeStep, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
            execDetH_assign, execDetH_ite, execDetH_skip, RAMExpr.eval_const, RAMExpr.eval_reg,
            RAMExpr.eval_load, RAMExpr.eval_div, RAMExpr.eval_mod, RAMExpr.eval_eq,
            RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_div,
            RAMExpr.cost_mod, RAMExpr.cost_eq, hI, huPr, show u.setReg regT2_7 p = u1 from rfl,
            hu1Rel, hu17, hdvd, ↓reduceIte, ite_zero_ne_zero]
        rw [hstep]; dsimp only
        obtain ⟨hkd', hdt'⟩ := hStepAlg.2 (fun h => hnpd h.1)
        refine ⟨by rw [← hI]; simp [u1],
          by rw [← hL]; simp [u1],
          ⟨by simpa [u1] using hkd',
           by simpa [u1] using huMDvd,
           by simpa [u1] using hdt',
           huMono, fun a ha => by simp only [u1, RAMState.setReg_arrs]; exact huArr a ha,
           fun r hr => by
             simp only [u1,
               RAMState.setReg_regs_ne _
 (by have : regT2_5 = 130 := rfl; rcases hr with h | ⟨_, _⟩ <;> omega : r ≠ regT2_5),
               RAMState.setReg_regs_ne _
 (by have : regT2_7 = 132 := rfl; rcases hr with h | ⟨_, _⟩ <;> omega : r ≠ regT2_7)]
             exact huReg r hr⟩,
          by dsimp only [cStep]; omega, Nat.zero_le _⟩)
  have hev : RAMExpr.eval s1 (.reg regNPrimes) = cnt := by
    simp [s1, cnt]
  rw [hev] at hLoop
  have hfull : stripPrimesProg.execDetH O s₀ ω₀ =
      let r := (forUpProg regT2_5 regT2_6 (.reg regNPrimes) stripPrimeStep).execDetH O s1 ω₀
      (r.1, r.2.1, 2 + r.2.2.1, r.2.2.2) := by
    simp only [stripPrimesProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
      execDetH_assign, RAMExpr.eval_reg, RAMExpr.cost_reg,
      show s₀.setReg regRelOrd (s₀.regs regBsgsM) = s1 from rfl, zero_add]
  rw [hfull]; dsimp only
  obtain ⟨hfinK, _, hfinT, hfinMono, hfinArr, hfinReg⟩ := hLoop.2.2.1
  have htail0 : tailProd cnt = 1 := by simp [tailProd]
  rw [htail0, mul_one] at hfinT
  exact ⟨Nat.dvd_antisymm hfinT hfinK, hfinMono, hfinArr, hfinReg⟩

/-- Early-phase and full-phase soundness of `bsgsOrderRelProg` (without assuming `|G| ≤ B²`):
always preserves `GenPSArith`, monotone decoding, and outer registers, and either aborts cleanly
(`regGotId = 0`) or extends `inv` to a valid `GenPSInv` with `inv'.t = inv.t + 1`. Whenever
`Fintype.card G ≤ B²`, abort cannot occur (`bsgsOrderRelProg_spec`). -/
theorem bsgsOrderRelProg_sound {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    (s₀ : RAMState) (ω₀ : O.Ω) (inv : GenPSInv O s₀ ω₀) (hSB : SplitBoxReady O s₀ ω₀ inv)
    (x : G) (hx : O.decode ω₀ (s₀.regs regCand) = some x) (hxH : x ∉ inv.subgroup) :
    let res := bsgsOrderRelProg.execDetH O s₀ ω₀
    GenPSArith res.1 ∧
    (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
    (∀ r, (r = regN ∨ r = regId ∨ (80 ≤ r ∧ r ≤ 94 ∧ r ≠ regHSize)) →
      res.1.regs r = s₀.regs r) ∧
    (res.1.regs regGotId = 0 ∨
      (res.1.regs regGotId = s₀.regs regGotId ∧
        ∃ inv' : GenPSInv O res.1 res.2.1, inv'.t = inv.t + 1)) ∧
    (∀ (_ : Fintype G), Fintype.card G ≤ s₀.regs regB2 →
      res.1.regs regGotId = s₀.regs regGotId ∧
        ∃ inv' : GenPSInv O res.1 res.2.1, inv'.t = inv.t + 1) := by
  have hOM := bsgsOrderMultProg_spec O (regX := regCand) (regFound := regMemFound)
    (regM := regBsgsM) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) s₀ ω₀ x hSB.arith.arith.hB1 hSB.arith.arith.hBbits hx
  rcases hr1 : (bsgsOrderMultProg regCand regMemFound regBsgsM).execDetH O s₀ ω₀ with
    ⟨s1, ω1, c1, q1⟩
  rw [hr1] at hOM; dsimp only at hOM
  obtain ⟨h1F01, h1Snd, h1Cmp, h1Mono, h1Arr, h1Reg, _, _⟩ := hOM
  have hBnd := bsgsOrderRelProg_bounds O s₀ ω₀ hSB.arith
  by_cases hF1 : s1.regs regMemFound = 1
  · obtain ⟨hm1, hmB2, hxm⟩ := h1Snd hF1
    have hs1B : s1.regs regPSB = s₀.regs regPSB := h1Reg regPSB (by decide) (by decide) (by decide)
    have hs1Bi2 : s1.regs regBitsB2 = s₀.regs regBitsB2 :=
      h1Reg regBitsB2 (by decide) (by decide) (by decide)
    have hTD_H := RAMStmt.execDetH_pure O (p := trialDivProg regBsgsM) (trialDivProg_isPure ..)
      s1 ω1
    have hTD_P := trialDivProg_spec (regIn := regBsgsM) s1 hm1
      (by rw [hs1B]; exact hmB2)
      (by rw [hs1Bi2]; exact lt_of_le_of_lt hmB2
            (by rw [← hSB.arith.arith.hB2]; exact hSB.arith.arith.hB2bits))
    set s2 := ((trialDivProg regBsgsM).execPure s1).1
    set c2 := ((trialDivProg regBsgsM).execPure s1).2
    obtain ⟨h2Pr, h2Prod, _, h2Arr, h2Reg, _⟩ := hTD_P
    have hs2R : ∀ r, r = regT ∨ r = regId ∨ (80 ≤ r ∧ r ≤ 84) ∨ (100 ≤ r ∧ r ≤ 107) →
        s2.regs r = s₀.regs r := fun r hr =>
      (h2Reg r (by rcases hr with rfl | rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> [decide; decide; omega; omega])
        (by have : regNPrimes = 108 := rfl
            rcases hr with rfl | rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> [decide; decide; omega; omega])).trans
        (h1Reg r (by rcases hr with rfl | rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> [decide; decide; omega; omega])
          (by have : regMemFound = 97 := rfl
              rcases hr with rfl | rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> [decide; decide; omega; omega])
          (by have : regBsgsM = 109 := rfl
              rcases hr with rfl | rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> [decide; decide; omega; omega]))
    have hs2Arr : ∀ a, a = arrGen ∨ a = arrK ∨ a = arrLFlat ∨ a = arrSLK ∨ a = arrSLV ∨
        a = arrSRK ∨ a = arrSRV → s2.arrs a = s₀.arrs a := fun a ha =>
      (h2Arr a (by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (h1Arr a (by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
          (by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    have hs2SB := splitBoxReady_transport hSB h1Mono hs2Arr hs2R
    have hs2M : s2.regs regBsgsM = s1.regs regBsgsM := h2Reg regBsgsM (by decide) (by decide)
    have hStrip := stripPrimesProg_spec O s2 ω1 _ hs2SB x
      (by rw [h2Reg regCand (by decide) (by decide),
            h1Reg regCand (by decide) (by decide) (by decide)]; exact h1Mono _ _ hx)
      (by rw [hs2M]; exact hm1)
      (by rw [hs2M, hs2R regB2 (Or.inr (Or.inr (Or.inl (by decide)))), hSB.arith.arith.hB2]
          exact hmB2)
      (by rw [hs2M]; exact hxm)
      h2Pr (by rw [hs2M]; exact h2Prod)
    rcases hr3 : stripPrimesProg.execDetH O s2 ω1 with ⟨s3, ω3, c3, q3⟩
    rw [hr3] at hStrip; dsimp only at hStrip
    obtain ⟨h3Ord, h3Mono, h3Arr, h3Reg⟩ := hStrip
    set k := orderOf (QuotientGroup.mk x : G ⧸ inv.subgroup)
    have hqx_m : (QuotientGroup.mk x : G ⧸ inv.subgroup) ^ s1.regs regBsgsM = 1 := by
      rw [← QuotientGroup.mk_pow, hxm]; rfl
    have hk_dvd_m : k ∣ s1.regs regBsgsM := orderOf_dvd_of_pow_eq_one hqx_m
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd_m (by omega)
    have hk_ge2 : 2 ≤ k := by
      have hne1 : k ≠ 1 := fun h1 => hxH ((QuotientGroup.eq_one_iff x).mp (by
        have hp := pow_orderOf_eq_one (QuotientGroup.mk x : G ⧸ inv.subgroup)
        rw [show orderOf (QuotientGroup.mk x : G ⧸ inv.subgroup) = k from rfl, h1, pow_one] at hp
        exact hp))
      omega
    have hk_bits : k < 2 ^ s₀.regs regBitsB2 :=
      lt_of_le_of_lt (le_trans (Nat.le_of_dvd (by omega) hk_dvd_m) hmB2)
        (by rw [← hSB.arith.arith.hB2]; exact hSB.arith.arith.hB2bits)
    have hxk_mem : x ^ k ∈ inv.subgroup := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact pow_orderOf_eq_one _
    let hK : ∀ i, 0 < inv.K i := fun i => by have := inv.hK2 i; omega
    obtain ⟨u_k, hu_k⟩ := hxk_mem
    have hExt := genPS_extend inv.hK2 inv.hLlt inv.hLzero inv.hrel inv.hinj hxH rfl hk_pos u_k hu_k
    obtain ⟨hK'2, hL'lt, hL'zero, hrel', hinj'⟩ := hExt
    have hMono3 : ∀ h g, O.decode ω₀ h = some g → O.decode ω3 h = some g :=
      fun h g hg => h3Mono h g (h1Mono h g hg)
    have hs3R : ∀ r, (r < 96 ∨ (100 ≤ r ∧ r < 110)) → r ≠ regNPrimes → r ≠ regBsgsM →
        s3.regs r = s₀.regs r := fun r hr hN hM =>
      (h3Reg r hr).trans ((h2Reg r (by rcases hr with h | ⟨_, _⟩ <;> omega) hN).trans
        (h1Reg r (by rcases hr with h | ⟨_, _⟩ <;> omega)
          (by have : regMemFound = 97 := rfl; rcases hr with h | ⟨_, _⟩ <;> omega) hM))
    have hs3Arr : ∀ a, a = arrGen ∨ a = arrK ∨ a = arrLFlat ∨ a = arrSLK ∨ a = arrSLV ∨
        a = arrSRK ∨ a = arrSRV → s3.arrs a = s₀.arrs a := fun a ha =>
      (h3Arr a (by rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hs2Arr a ha)
    have hPow := ramPowProg_spec O (regId := regId) (regBase := regCand) (regExp := regRelOrd)
      (regBits := regBitsB2) (regRes := regT2_10) (regCur := regT1_0) (regE := regT1_1)
      (regI := regT1_2) (regILim := regT1_3) (by decide) s3 ω3 x
      (by rw [hs3R regId (Or.inl (by decide)) (by decide) (by decide)]; exact hMono3 _ _ inv.hId)
      (by rw [hs3R regCand (Or.inl (by decide)) (by decide) (by decide)]; exact hMono3 _ _ hx)
      (by rw [h3Ord, hs3R regBitsB2 (Or.inl (by decide)) (by decide) (by decide)]; exact hk_bits)
    rcases hrP : (ramPowProg regId regCand regRelOrd regBitsB2 regT2_10
        regT1_0 regT1_1 regT1_2 regT1_3).execDetH O s3 ω3 with ⟨sP, ωP, cP, qP⟩
    rw [hrP] at hPow; dsimp only at hPow
    obtain ⟨hPRes, hPMono, hPArr, hPReg, _, _⟩ := hPow
    rw [h3Ord] at hPRes
    have hMonoP : ∀ h g, O.decode ω₀ h = some g → O.decode ωP h = some g :=
      fun h g hg => hPMono h g (hMono3 h g hg)
    have hsPR : ∀ r < 110, sP.regs r = s3.regs r := fun r hr =>
      hPReg r (by have : regT2_10 = 135 := rfl; omega)  (by have : regT1_0 = 110 := rfl; omega)
        (by have : regT1_1 = 111 := rfl; omega)
        (by have : regT1_2 = 112 := rfl; omega) (by have : regT1_3 = 113 := rfl; omega)
    have hsPSB := splitBoxReady_transport hSB hMonoP
      (fun a ha => by rw [hPArr]; exact hs3Arr a ha)
      (fun r hr =>
        (hsPR r (by rcases hr with rfl | rfl | ⟨_, _⟩ | ⟨_, _⟩ <;>
          [decide; decide; omega; omega])).trans
        (hs3R r (by rcases hr with rfl | rfl | h | h <;> [left; left; left; right] <;>
          [decide; decide; omega; omega])
          (by have : regNPrimes = 108 := rfl
              rcases hr with rfl | rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> [decide; decide; omega; omega])
          (by have : regBsgsM = 109 := rfl
              rcases hr with rfl | rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> [decide; decide; omega; omega])))
    have hMem := memberHProg_spec O (regZ := regT2_10) (Or.inr (by decide)) sP ωP _ hsPSB
      (x ^ k) hPRes
    rcases hrM : (memberHProg regT2_10).execDetH O sP ωP with ⟨sM, ωM, cM, qM⟩
    rw [hrM] at hMem; dsimp only at hMem
    obtain ⟨_, hMIff, hMCoord, hMMono, hMArr, hMReg⟩ := hMem
    have hMonoM : ∀ h g, O.decode ω₀ h = some g → O.decode ωM h = some g :=
      fun h g hg => hMMono h g (hMonoP h g hg)
    have hsM_found : sM.regs regMemFound = 1 := hMIff.mpr ⟨u_k, hu_k⟩
    have hsM_ord : sM.regs regRelOrd = k :=
      (hMReg regRelOrd (Or.inl (by decide))).trans ((hsPR regRelOrd (by decide)).trans h3Ord)
    have hsM_R96 : ∀ r < 96, sM.regs r = s₀.regs r := fun r hr =>
      (hMReg r (Or.inl (by omega))).trans ((hsPR r (by omega)).trans
        (hs3R r (Or.inl hr) (by have : regNPrimes = 108 := rfl; omega)
          (by have : regBsgsM = 109 := rfl; omega)))
    have hsM_T : sM.regs regT = inv.t := (hsM_R96 regT (by decide)).trans inv.hT
    have hsM_H : sM.regs regHSize = ∏ i : Fin inv.t, inv.K i :=
      (hsM_R96 regHSize (by decide)).trans inv.hHSize
    have hsM_B2 : sM.regs regB2 = s₀.regs regB2 := hsM_R96 regB2 (by decide)
    have hsM_Bi2 : sM.regs regBitsB2 = s₀.regs regBitsB2 := hsM_R96 regBitsB2 (by decide)
    have hG_H := RAMStmt.execDetH_pure O appendGenGuard_isPure sM ωM
    have hStepEq : bsgsOrderRelProg.execDetH O s₀ ω₀ =
        ((appendGenGuard.execPure sM).1, ωM,
          c1 + (3 + (c2 + (c3 + (cP + (cM + (appendGenGuard.execPure sM).2))))),
          q1 + (q3 + (qP + qM))) := by
      simp only [bsgsOrderRelProg, appendGenProg, ramSeq_cons_cons, ramSeq_singleton,
        execDetH_seq, execDetH_ite, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_eq,
        RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq, hr1, hF1, ↓reduceIte,
        ite_one_ne_zero, hTD_H, hr3, hrP, hrM, hG_H, s2, c2, zero_add, add_zero]
    rw [hStepEq] at hBnd ⊢; dsimp only at hBnd ⊢
    by_cases hFit : (∏ i : Fin inv.t, inv.K i) * k ≤ s₀.regs regB2 ∧
        inv.t + 1 < s₀.regs regBitsB2
    · have hC := appendGenCopy_spec sM
      set sF := (appendGenCopy.execPure sM).1
      set cF := (appendGenCopy.execPure sM).2
      have hG_P : appendGenGuard.execPure sM = (sF, 18 + cF) := by
        have hg1 : sM.regs regMemFound = 1 := hsM_found
        have hg2 : 1 < sM.regs regRelOrd := by rw [hsM_ord]; omega
        have hg3 : sM.regs regHSize * sM.regs regRelOrd < sM.regs regB2 + 1 := by
          rw [hsM_H, hsM_ord, hsM_B2]; omega
        have hg4 : sM.regs regT + 1 < sM.regs regBitsB2 := by rw [hsM_T, hsM_Bi2]; exact hFit.2
        simp only [appendGenGuard, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
          RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt, hg1, hg2, hg3,
          hg4, ↓reduceIte, ite_one_ne_zero, sF, cF]
        exact Prod.ext rfl (by dsimp only; omega)
      rw [hG_P] at hBnd ⊢; dsimp only at hBnd ⊢
      obtain ⟨hFT, hFH, hFGenT, hFGenLt, hFKt, hFKLt, hFLNew, hFLOld, _, hFReg, _⟩ := hC
      have hsMArr : ∀ a, a = arrGen ∨ a = arrK ∨ a = arrLFlat → sM.arrs a = s₀.arrs a :=
        fun a ha => (hMArr a (by rcases ha with rfl | rfl | rfl <;> decide)).trans
          (by rw [hPArr]
              exact hs3Arr a (by
                rcases ha with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))))
      let K' : Fin (inv.t + 1) → ℕ := Fin.snoc inv.K k
      let L' : Fin (inv.t + 1) → Fin (inv.t + 1) → ℕ := fun i j =>
        if hi : i.val < inv.t then
          if hj : j.val < inv.t then inv.L ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else if hj : j.val < inv.t then (u_k.exp ⟨j.val, hj⟩).val else 0
      let a' : Fin (inv.t + 1) → G := Fin.snoc inv.a x
      let inv' : GenPSInv O sF ωM :=
        { t := inv.t + 1, K := K', L := L', a := a',
          hK2 := hK'2, hLlt := hL'lt, hLzero := hL'zero, hrel := hrel', hinj := hinj',
          hId := by
            rw [hFReg regId (by decide) (by decide) (by decide), hsM_R96 regId (by decide)]
            exact hMonoM _ _ inv.hId,
          hT := hFT.trans (congrArg (· + 1) hsM_T),
          hHSize := by rw [hFH, hsM_H, hsM_ord, Fin.prod_univ_castSucc]; simp [K'],
          hGen := fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [Fin.val_last, a', Fin.snoc_last]
              rw [← hsM_T, hFGenT, hsM_R96 regCand (by decide)]; exact hMonoM _ _ hx
            · simp only [Fin.val_castSucc, a', Fin.snoc_castSucc]
              rw [hFGenLt j.val (by rw [hsM_T]; exact j.isLt), hsMArr arrGen (Or.inl rfl)]
              exact hMonoM _ _ (inv.hGen j),
          hKarr := fun i => by
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [Fin.val_last, K', Fin.snoc_last]; rw [← hsM_T, hFKt, hsM_ord]
            · simp only [Fin.val_castSucc, K', Fin.snoc_castSucc]
              rw [hFKLt j.val (by rw [hsM_T]; exact j.isLt), hsMArr arrK (Or.inr (Or.inl rfl))]
              exact inv.hKarr j,
          hLFarr := fun i j hij => by
            have hBi2F : sF.regs regBitsB2 = s₀.regs regBitsB2 :=
              (hFReg regBitsB2 (by decide) (by decide) (by decide)).trans hsM_Bi2
            rw [hBi2F]
            by_cases hit : i.val < inv.t
            · have hjt : j.val < inv.t := lt_trans hij hit
              have hjB : j.val < s₀.regs regBitsB2 := lt_trans hjt (lt_trans (by omega) hFit.2)
              rw [← hsM_Bi2,
                hFLOld i.val j.val (by rw [hsM_T]; exact hit) (by rw [hsM_Bi2]; exact hjB),
                hsM_Bi2, hsMArr arrLFlat (Or.inr (Or.inr rfl))]
              simpa [L', hit, hjt] using inv.hLFarr ⟨i.val, hit⟩ ⟨j.val, hjt⟩ hij
            · have hieq : i.val = inv.t := by omega
              have hjt : j.val < inv.t := by omega
              rw [hieq]
              rw [show inv.t * s₀.regs regBitsB2 + j.val =
                    sM.regs regT * sM.regs regBitsB2 + j.val by rw [hsM_T, hsM_Bi2],
                hFLNew j.val (by rw [hsM_T]; exact hjt)]
              simp only [L', hit, hjt, ↓reduceDIte]
              exact hMCoord u_k hu_k ⟨j.val, hjt⟩ }
      have hGot : sF.regs regGotId = s₀.regs regGotId :=
        (hFReg regGotId (by decide) (by decide) (by decide)).trans (hsM_R96 regGotId (by decide))
      exact ⟨hBnd.1, hMonoM, hBnd.2.1, Or.inr ⟨hGot, inv', rfl⟩, fun _ _ => ⟨hGot, inv', rfl⟩⟩
    · have hG_abort : (appendGenGuard.execPure sM).1 = sM.setReg regGotId 0 := by
        have hg1 : sM.regs regMemFound = 1 := hsM_found
        have hg2 : 1 < sM.regs regRelOrd := by rw [hsM_ord]; omega
        by_cases g3 : sM.regs regHSize * sM.regs regRelOrd < sM.regs regB2 + 1
        · have g4 : ¬ (sM.regs regT + 1 < sM.regs regBitsB2) := by
            rw [hsM_T, hsM_Bi2]; intro h4
            exact hFit ⟨by rw [hsM_H, hsM_ord, hsM_B2] at g3; omega, h4⟩
          simp only [appendGenGuard, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
            RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
            RAMExpr.eval_eq, RAMExpr.eval_lt, hg1, hg2, g3, g4, ↓reduceIte, ite_one_ne_zero,
            ite_zero_ne_zero]
        · simp only [appendGenGuard, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
            RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
            RAMExpr.eval_eq, RAMExpr.eval_lt, hg1, hg2, g3, ↓reduceIte, ite_one_ne_zero,
            ite_zero_ne_zero]
      refine ⟨hBnd.1, hMonoM, hBnd.2.1,
        Or.inl (by rw [hG_abort, RAMState.setReg_regs_same]), fun instFin hCard => ?_⟩
      exfalso; apply hFit
      have hH'le : (∏ i : Fin inv.t, inv.K i) * k ≤ Fintype.card G := by
        let K' : Fin (inv.t + 1) → ℕ := Fin.snoc inv.K k
        let hK' : ∀ i, 0 < K' i := fun i => by have h : 2 ≤ K' i := hK'2 i; omega
        have hcard_eq : Fintype.card (MonomialGroup K'
            (fun i j => if hi : i.val < inv.t then
              if hj : j.val < inv.t then inv.L ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
              else if hj : j.val < inv.t then (u_k.exp ⟨j.val, hj⟩).val else 0) hK') =
            (∏ i : Fin inv.t, inv.K i) * k := by
          rw [card_monomialGroup, Fin.prod_univ_castSucc]; simp [K']
        rw [← hcard_eq]; exact Fintype.card_le_of_injective _ hinj'
      have hHk_le_B2 : (∏ i : Fin inv.t, inv.K i) * k ≤ s₀.regs regB2 := le_trans hH'le hCard
      refine ⟨hHk_le_B2, ?_⟩
      have hpow2 : 2 ^ (inv.t + 1) ≤ (∏ i : Fin inv.t, inv.K i) * k := by
        have h1 : 2 ^ inv.t ≤ ∏ i : Fin inv.t, inv.K i := by
          calc 2 ^ inv.t = ∏ _ : Fin inv.t, 2 := by simp
            _ ≤ ∏ i : Fin inv.t, inv.K i := Finset.prod_le_prod fun i _ => inv.hK2 i
        calc 2 ^ (inv.t + 1) = 2 ^ inv.t * 2 := by ring
          _ ≤ (∏ i : Fin inv.t, inv.K i) * k := Nat.mul_le_mul h1 hk_ge2
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
        (lt_of_le_of_lt (le_trans hpow2 hHk_le_B2) hSB.arith.arith.hB2bits)
  · have hF0 : s1.regs regMemFound = 0 := by omega
    have hfull : bsgsOrderRelProg.execDetH O s₀ ω₀ = (s1.setReg regGotId 0, ω1, c1 + 5, q1) := by
      simp only [bsgsOrderRelProg, ramSeq_cons_cons, ramSeq_singleton, execDetH_seq,
        execDetH_ite, execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_eq,
        RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq, hr1, hF0, zero_ne_one, ↓reduceIte,
        ite_zero_ne_zero, add_zero]
    rw [hfull] at hBnd ⊢; dsimp only at hBnd ⊢
    refine ⟨hBnd.1, h1Mono, hBnd.2.1, Or.inl (RAMState.setReg_regs_same _ _ _),
      fun instFin hCard => ?_⟩
    exfalso
    have hord_pos : 1 ≤ orderOf x := orderOf_pos x
    have hord_le : orderOf x ≤ s₀.regs regPSB * s₀.regs regPSB := by
      rw [← hSB.arith.arith.hB2]; exact le_trans orderOf_le_card_univ hCard
    exact hF1 (h1Cmp ⟨hord_pos, hord_le⟩)

/-- Full group-correctness specification of `bsgsOrderRelProg`: whenever `|G| ≤ B²` and `regCand`
decodes to `x ∉ inv.subgroup`, extends `inv` by one generator `(x, k, L_t)` with
`inv'.t = inv.t + 1`, `GenPSArith res.1`, `res.1.regs regGotId = s₀.regs regGotId`, and monotone
oracle decoding. -/
theorem bsgsOrderRelProg_spec {G : Type} [CommGroup G] [Fintype G] (O : DetHandleOracle G (· * ·))
    (s₀ : RAMState) (ω₀ : O.Ω) (inv : GenPSInv O s₀ ω₀) (hSB : SplitBoxReady O s₀ ω₀ inv)
    (hCard : Fintype.card G ≤ s₀.regs regB2)
    (x : G) (hx : O.decode ω₀ (s₀.regs regCand) = some x) (hxH : x ∉ inv.subgroup) :
    let res := bsgsOrderRelProg.execDetH O s₀ ω₀
    ∃ inv' : GenPSInv O res.1 res.2.1,
      inv'.t = inv.t + 1 ∧
      GenPSArith res.1 ∧
      res.1.regs regGotId = s₀.regs regGotId ∧
      (∀ h g, O.decode ω₀ h = some g → O.decode res.2.1 h = some g) ∧
      (∀ r, (r = regN ∨ r = regId ∨ (80 ≤ r ∧ r ≤ 94 ∧ r ≠ regHSize)) →
        res.1.regs r = s₀.regs r) := by
  obtain ⟨hA, hMono, hReg, _, hFin⟩ := bsgsOrderRelProg_sound O s₀ ω₀ inv hSB x hx hxH
  obtain ⟨hGot, inv', ht⟩ := hFin ‹Fintype G› hCard
  exact ⟨inv', ht, hA, hGot, hMono, hReg⟩

end Papers.arxiv_2606_23162
