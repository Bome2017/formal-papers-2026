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
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-RAM Trial Division for Sublinear Generators

Implements `trialDivProg`, a pure-RAM (`0` oracle queries) trial division routine factoring any
positive integer `m ≤ B² < 2 ^ bitsB2` into prime factors (with multiplicity) stored in
`arrPrimes[0..regNPrimes-1]` in `O(B + bitsB2)` RAM steps.

## Main definitions

* `trialDivProg`.

## Main results

* `trialDivProg_isPure`, `trialDivProg_spec`.
-/

public section

namespace Papers.arxiv_2606_23162

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

/-! ### Pure-RAM Trial Division (`trialDivProg`) -/

private def trialDivInner (regRem regD : ℕ) : RAMStmt :=
  .whileBound (.reg regBitsB2) (.eq (.mod (.reg regRem) (.reg regD)) (.const 0))
    (ramSeq
      [ .store arrPrimes (.reg regNPrimes) (.reg regD),
        .assign regNPrimes (.add (.reg regNPrimes) (.const 1)),
        .assign regRem (.div (.reg regRem) (.reg regD)) ])

private def trialDivTail : RAMStmt :=
  .ite (.lt (.const 1) (.reg regT2_0))
    (ramSeq
      [ .store arrPrimes (.reg regNPrimes) (.reg regT2_0),
        .assign regNPrimes (.add (.reg regNPrimes) (.const 1)) ])
    .skip

private def trialDivBody : RAMStmt :=
  ramSeq
    [ .assign regT2_3 (.add (.reg regT2_1) (.const 2)),
      trialDivInner regT2_0 regT2_3 ]

/-- Pure-RAM trial division of `m = s.regs regIn` (`1 ≤ m ≤ B ^ 2 < 2 ^ bitsB2`) by `2..B+1`,
storing all prime factors (with multiplicity) in `arrPrimes[0..regNPrimes-1]` in `O(B + bitsB2)`
steps and `0` queries. -/
def trialDivProg (regIn : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regT2_0 (.reg regIn),
      .assign regNPrimes (.const 0),
      forUpProg regT2_1 regT2_2 (.reg regPSB) trialDivBody,
      trialDivTail ]

/-- `trialDivProg` is pure (`0` oracle queries). -/
theorem trialDivProg_isPure (regIn : ℕ) : (trialDivProg regIn).IsPure :=
  ⟨trivial, trivial, forUpProg_isPure ⟨trivial, ⟨trivial, trivial, trivial⟩⟩,
   ⟨⟨trivial, trivial⟩, trivial⟩⟩

private theorem trialDivInner_spec (s : RAMState)
    (hd : 2 ≤ s.regs regT2_3) (hrem : 1 ≤ s.regs regT2_0)
    (hcnt : s.regs regT2_0 < 2 ^ (s.regs regBitsB2 - s.regs regNPrimes)) :
    let r := (trialDivInner regT2_0 regT2_3).execPure s
    let d := s.regs regT2_3
    let rem₀ := s.regs regT2_0
    let cnt₀ := s.regs regNPrimes
    let cnt₁ := r.1.regs regNPrimes
    let rem₁ := r.1.regs regT2_0
    cnt₀ ≤ cnt₁ ∧ 1 ≤ rem₁ ∧ ¬ (d ∣ rem₁) ∧
    d ^ (cnt₁ - cnt₀) * rem₁ = rem₀ ∧
    rem₁ < 2 ^ (s.regs regBitsB2 - cnt₁) ∧
    (∀ j < cnt₀, r.1.arrs arrPrimes j = s.arrs arrPrimes j) ∧
    (∀ j, cnt₀ ≤ j → j < cnt₁ → r.1.arrs arrPrimes j = d) ∧
    (∀ a, a ≠ arrPrimes → r.1.arrs a = s.arrs a) ∧
    (∀ r', r' ≠ regT2_0 → r' ≠ regNPrimes → r.1.regs r' = s.regs r') ∧
    r.2 ≤ 16 * (cnt₁ - cnt₀) + 8 := by
  set d := s.regs regT2_3
  set bits := s.regs regBitsB2
  let stepBody : RAMStmt := ramSeq
    [ .store arrPrimes (.reg regNPrimes) (.reg regT2_3),
      .assign regNPrimes (.add (.reg regNPrimes) (.const 1)),
      .assign regT2_0 (.div (.reg regT2_0) (.reg regT2_3)) ]
  have hloop : ∀ (fuel : ℕ) (u : RAMState),
      u.regs regT2_3 = d → 1 ≤ u.regs regT2_0 →
      u.regs regT2_0 < 2 ^ fuel → u.regs regT2_0 < 2 ^ (bits - u.regs regNPrimes) →
      let r := RAMStmt.execPureLoop (fun st => stepBody.execPure st)
        (.eq (.mod (.reg regT2_0) (.reg regT2_3)) (.const 0)) fuel u
      u.regs regNPrimes ≤ r.1.regs regNPrimes ∧ 1 ≤ r.1.regs regT2_0 ∧
      ¬ (d ∣ r.1.regs regT2_0) ∧
      d ^ (r.1.regs regNPrimes - u.regs regNPrimes) * r.1.regs regT2_0 = u.regs regT2_0 ∧
      r.1.regs regT2_0 < 2 ^ (bits - r.1.regs regNPrimes) ∧
      (∀ j < u.regs regNPrimes, r.1.arrs arrPrimes j = u.arrs arrPrimes j) ∧
      (∀ j, u.regs regNPrimes ≤ j → j < r.1.regs regNPrimes → r.1.arrs arrPrimes j = d) ∧
      (∀ a, a ≠ arrPrimes → r.1.arrs a = u.arrs a) ∧
      (∀ r', r' ≠ regT2_0 → r' ≠ regNPrimes → r.1.regs r' = u.regs r') ∧
      r.2 ≤ 16 * (r.1.regs regNPrimes - u.regs regNPrimes) + 6 := by
    intro fuel
    induction fuel with
    | zero =>
      intro u _ hu1 huLt _
      simp at huLt; omega
    | succ fuel ih =>
      intro u huD hu1 huLt huBit
      by_cases hdvd : d ∣ u.regs regT2_0
      · have hmod0 : u.regs regT2_0 % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hcond : (RAMExpr.eq (.mod (.reg regT2_0) (.reg regT2_3)) (.const 0)).eval u ≠ 0 := by
          simp [huD, hmod0]
        set c := u.regs regNPrimes
        set m := u.regs regT2_0
        have hm_div : m / d * d = m := Nat.div_mul_cancel hdvd
        have hq1 : 1 ≤ m / d := by nlinarith
        have hq_half : 2 * (m / d) ≤ m := by nlinarith
        have hqLt : m / d < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
          omega
        have hcb_lt : c < bits := by
          by_contra hge
          have h0 : bits - c = 0 := by omega
          rw [h0, pow_zero] at huBit; omega
        have hqBit : m / d < 2 ^ (bits - (c + 1)) := by
          have hpow : 2 ^ (bits - c) = 2 * 2 ^ (bits - (c + 1)) := by
            rw [show bits - c = (bits - (c + 1)) + 1 by omega, pow_succ]; ring
          omega
        set u1 := ((u.setArr arrPrimes c d).setReg regNPrimes (c + 1)).setReg regT2_0 (m / d)
        have hst : stepBody.execPure u = (u1, 11) := by
          simp only [stepBody, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
            RAMStmt.execPure_store, RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg,
            RAMExpr.eval_add, RAMExpr.eval_div, RAMExpr.cost_const, RAMExpr.cost_reg,
            RAMExpr.cost_add, RAMExpr.cost_div, huD, c, m, RAMState.setArr_regs,
            RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regNPrimes),
            RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regNPrimes), u1]
        have hrec := ih u1
          (by simp only [u1, RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regT2_0),
              RAMState.setReg_regs_ne _ (by decide : regT2_3 ≠ regNPrimes), RAMState.setArr_regs,
              huD])
          (by simp only [u1, RAMState.setReg_regs_same]; exact hq1)
          (by simp only [u1, RAMState.setReg_regs_same]; exact hqLt)
          (by simp only [u1, RAMState.setReg_regs_same,
              RAMState.setReg_regs_ne _ (by decide : regNPrimes ≠ regT2_0),
              RAMState.setReg_regs_same]; exact hqBit)
        have hu1C : u1.regs regNPrimes = c + 1 := by
          simp only [u1, RAMState.setReg_regs_ne _ (by decide : regNPrimes ≠ regT2_0),
            RAMState.setReg_regs_same]
        have hu1M : u1.regs regT2_0 = m / d := by simp only [u1, RAMState.setReg_regs_same]
        simp only [RAMStmt.execPureLoop_succ]
        split_ifs
        rw [hst]
        rcases hr2 : RAMStmt.execPureLoop (fun st => stepBody.execPure st)
            (.eq (.mod (.reg regT2_0) (.reg regT2_3)) (.const 0)) fuel u1 with ⟨sf, cf⟩
        rw [hr2] at hrec; dsimp only at hrec ⊢
        obtain ⟨hC1, hM1, hNdvd, hPow, hBit1, hOld, hNew, hArr1, hReg1, hCf⟩ := hrec
        rw [hu1C] at hC1 hPow hOld hNew hCf
        rw [hu1M] at hPow
        refine ⟨by omega, hM1, hNdvd, ?_, hBit1,
          fun j hj => (hOld j (by omega)).trans (by
            simp only [u1, RAMState.setReg_arrs,
              RAMState.setArr_arrs_ne_idx _ _ (by omega : j ≠ c)]),
          fun j hj1 hj2 => by
            by_cases hjc : j = c
            · subst hjc
              exact (hOld c (by omega)).trans (by simp [u1])
            · exact hNew j (by omega) hj2,
          fun a ha => (hArr1 a ha).trans (by
            ext j; simp only [u1, RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ ha]),
          fun r' h1 h2 => (hReg1 r' h1 h2).trans (by
            simp only [u1, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2,
              RAMState.setArr_regs]),
          by have hc5 : (RAMExpr.eq (.mod (.reg regT2_0) (.reg regT2_3)) (.const 0)).cost = 5 :=
               rfl
             rw [hc5]; omega⟩
        have hsub : sf.regs regNPrimes - c = (sf.regs regNPrimes - (c + 1)) + 1 := by omega
        calc d ^ (sf.regs regNPrimes - c) * sf.regs regT2_0
            = d * (d ^ (sf.regs regNPrimes - (c + 1)) * sf.regs regT2_0) := by
                rw [hsub, pow_succ']; ring
          _ = d * (m / d) := by rw [hPow]
          _ = m := by linarith
      · have hmodne : u.regs regT2_0 % d ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
        have hcond : ¬ (RAMExpr.eq (.mod (.reg regT2_0) (.reg regT2_3)) (.const 0)).eval u ≠ 0 := by
          simp [huD, hmodne]
        simp only [RAMStmt.execPureLoop_succ]
        split_ifs
        dsimp only
        refine ⟨le_rfl, hu1, hdvd, by simp, huBit, fun _ _ => rfl, fun _ h1 h2 => by omega,
          fun _ _ => rfl, fun _ _ _ => rfl, by
            have hc5 : (RAMExpr.eq (.mod (.reg regT2_0) (.reg regT2_3)) (.const 0)).cost = 5 := rfl
            rw [hc5]; omega⟩
  have hfuel : s.regs regT2_0 < 2 ^ bits :=
    lt_of_lt_of_le hcnt (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))
  have hL := hloop bits s rfl hrem hfuel hcnt
  simp only [trialDivInner, RAMStmt.execPure_whileBound, RAMExpr.eval_reg, RAMExpr.cost_reg]
  rcases hr : RAMStmt.execPureLoop (fun st => stepBody.execPure st)
      (.eq (.mod (.reg regT2_0) (.reg regT2_3)) (.const 0)) bits s with ⟨sf, cf⟩
  rw [hr] at hL; dsimp only at hL ⊢
  exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2.1, hL.2.2.2.2.2.2.1,
    hL.2.2.2.2.2.2.2.1, hL.2.2.2.2.2.2.2.2.1, by omega⟩

/-- Correctness and `O(B + bitsB2)` step bound (`0` queries) of `trialDivProg`. -/
theorem trialDivProg_spec {regIn : ℕ}
    (s₀ : RAMState) (hm1 : 1 ≤ s₀.regs regIn)
    (hmB2 : s₀.regs regIn ≤ s₀.regs regPSB * s₀.regs regPSB)
    (hbits2 : s₀.regs regIn < 2 ^ (s₀.regs regBitsB2)) :
    let res := (trialDivProg regIn).execPure s₀
    let cnt := res.1.regs regNPrimes
    (∀ i < cnt, Nat.Prime (res.1.arrs arrPrimes i)) ∧
    (∏ i ∈ Finset.range cnt, res.1.arrs arrPrimes i) = s₀.regs regIn ∧
    cnt < s₀.regs regBitsB2 ∧
    (∀ a, a ≠ arrPrimes → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, r < 110 → r ≠ regNPrimes → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 35 * (s₀.regs regPSB) + 25 * (s₀.regs regBitsB2) + 40 := by
  set m := s₀.regs regIn
  set B := s₀.regs regPSB
  set bits := s₀.regs regBitsB2
  set s1 := (s₀.setReg regT2_0 m).setReg regNPrimes 0
  let Inv (k : ℕ) (u : RAMState) : Prop :=
    1 ≤ u.regs regT2_0 ∧
    u.regs regT2_0 < 2 ^ (bits - u.regs regNPrimes) ∧
    (∀ p, 2 ≤ p → p < k + 2 → ¬ (p ∣ u.regs regT2_0)) ∧
    (∀ j < u.regs regNPrimes, Nat.Prime (u.arrs arrPrimes j)) ∧
    (∏ j ∈ Finset.range (u.regs regNPrimes), u.arrs arrPrimes j) * u.regs regT2_0 = m ∧
    (∀ a, a ≠ arrPrimes → u.arrs a = s₀.arrs a) ∧
    (∀ r, r < 110 → r ≠ regNPrimes → u.regs r = s₀.regs r)
  let stepBody : RAMStmt := .seq trialDivBody (.assign regT2_1 (.add (.reg regT2_1) (.const 1)))
  have hloop : ∀ (rem k : ℕ) (u : RAMState), k + rem = B →
      u.regs regT2_1 = k → u.regs regT2_2 = B → Inv k u →
      let r := RAMStmt.execPureLoop (fun st => stepBody.execPure st)
        (.lt (.reg regT2_1) (.reg regT2_2)) rem u
      Inv B r.1 ∧ u.regs regNPrimes ≤ r.1.regs regNPrimes ∧
      r.2 ≤ 1 + rem * 22 + 16 * (r.1.regs regNPrimes - u.regs regNPrimes) := by
    intro rem
    induction rem with
    | zero =>
      intro k u hsum _ _ hinv
      have hkB : k = B := by omega
      subst hkB
      exact ⟨hinv, le_rfl, by simp [RAMStmt.execPureLoop_zero]⟩
    | succ rem ih =>
      intro k u hsum hI hL ⟨hu1, huBit, huNoDvd, huPrime, huProd, huArr, huReg⟩
      have hkB : k < B := by omega
      have hcond : (RAMExpr.lt (.reg regT2_1) (.reg regT2_2)).eval u ≠ 0 := by
        simp [hI, hL, hkB]
      set u1 := u.setReg regT2_3 (k + 2)
      have hu1Bi : u1.regs regBitsB2 = bits := by
        rw [RAMState.setReg_regs_ne _ (by decide : regBitsB2 ≠ regT2_3)]
        exact huReg regBitsB2 (by decide) (by decide)
      have hInner := trialDivInner_spec u1
        (by simp [u1])
        (by simp [u1, hu1])
        (by rw [hu1Bi]; simpa [u1] using huBit)
      rcases hrI : (trialDivInner regT2_0 regT2_3).execPure u1 with ⟨u2, cI⟩
      rw [hrI] at hInner; dsimp only at hInner
      obtain ⟨hC01, hM2, hNdvd2, hPow2, hBit2, hOld2, hNew2, hArr2, hReg2, hcI⟩ := hInner
      have hu1C : u1.regs regNPrimes = u.regs regNPrimes :=
        RAMState.setReg_regs_ne _ (by decide : regNPrimes ≠ regT2_3) _
      have hu1M : u1.regs regT2_0 = u.regs regT2_0 :=
        RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_3) _
      have hu1D : u1.regs regT2_3 = k + 2 := RAMState.setReg_regs_same _ _ _
      rw [hu1C] at hC01 hPow2 hOld2 hNew2 hcI
      rw [hu1M] at hPow2
      rw [hu1D] at hNdvd2 hPow2 hNew2
      rw [hu1Bi] at hBit2
      have hOld2' : ∀ j < u.regs regNPrimes, u2.arrs arrPrimes j = u.arrs arrPrimes j := fun j hj =>
        (hOld2 j hj).trans (by simp [u1])
      have hd_prime_if : u.regs regNPrimes < u2.regs regNPrimes → Nat.Prime (k + 2) := by
        intro hlt
        have hdvd_m : k + 2 ∣ u.regs regT2_0 := by
          rw [← hPow2]
          have hsub : u2.regs regNPrimes - u.regs regNPrimes =
              (u2.regs regNPrimes - u.regs regNPrimes - 1) + 1 := by omega
          rw [hsub, pow_succ', mul_assoc]; exact dvd_mul_right _ _
        refine Nat.prime_def_lt'.mpr ⟨by omega, fun p hp2 hplt hpd => ?_⟩
        exact huNoDvd p hp2 hplt (dvd_trans hpd hdvd_m)
      have hprod2 : (∏ j ∈ Finset.range (u2.regs regNPrimes), u2.arrs arrPrimes j) *
          u2.regs regT2_0 = m := by
        have hsplit : (∏ j ∈ Finset.range (u2.regs regNPrimes), u2.arrs arrPrimes j) =
            (∏ j ∈ Finset.range (u.regs regNPrimes), u.arrs arrPrimes j) *
            (k + 2) ^ (u2.regs regNPrimes - u.regs regNPrimes) := by
          rw [← Nat.add_sub_of_le hC01, Finset.prod_range_add]
          congr 1
          · exact Finset.prod_congr rfl fun j hj => hOld2' j (Finset.mem_range.mp hj)
          · rw [Finset.prod_congr rfl fun j hj =>
                hNew2 (u.regs regNPrimes + j) (by omega)
                  (by have := Finset.mem_range.mp hj; omega)]
            simp [Finset.prod_const]
        rw [hsplit, mul_assoc, hPow2, huProd]
      have hnoDvd2 : ∀ p, 2 ≤ p → p < k + 1 + 2 → ¬ (p ∣ u2.regs regT2_0) := by
        intro p hp2 hplt hpDvd
        by_cases hpeq : p = k + 2
        · subst hpeq; exact hNdvd2 hpDvd
        · exact huNoDvd p hp2 (by omega)
            (by rw [← hPow2]; exact dvd_mul_of_dvd_right hpDvd _)
      have hst_eq : stepBody.execPure u = (u2.setReg regT2_1 (k + 1), 4 + cI + 4) := by
        have hu2I : u2.regs regT2_1 = k :=
          (hReg2 regT2_1 (by decide) (by decide)).trans
            ((RAMState.setReg_regs_ne _ (by decide : regT2_1 ≠ regT2_3) _).trans hI)
        simp only [stepBody, trialDivBody, ramSeq_cons_cons, ramSeq_singleton,
          RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg,
          RAMExpr.eval_add, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add, hI, u1, hrI,
          hu2I]
      have hrec := ih (k + 1) (u2.setReg regT2_1 (k + 1)) (by omega)
        (RAMState.setReg_regs_same _ _ _)
        (by rw [RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_1),
            hReg2 regT2_2 (by decide) (by decide),
            RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_3), hL])
        ⟨by rw [RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_1)]; exact hM2,
         by rw [RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_1),
             RAMState.setReg_regs_ne _ (by decide : regNPrimes ≠ regT2_1)]; exact hBit2,
         by rw [RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_1)]; exact hnoDvd2,
         fun j hj => by
           rw [RAMState.setReg_regs_ne _ (by decide : regNPrimes ≠ regT2_1)] at hj
           rw [RAMState.setReg_arrs]
           by_cases hjl : j < u.regs regNPrimes
           · rw [hOld2' j hjl]; exact huPrime j hjl
           · rw [hNew2 j (by omega) hj]; exact hd_prime_if (by omega),
         by rw [RAMState.setReg_regs_ne _ (by decide : regNPrimes ≠ regT2_1),
             RAMState.setReg_regs_ne _ (by decide : regT2_0 ≠ regT2_1), RAMState.setReg_arrs]
            exact hprod2,
         fun a ha => by
           rw [RAMState.setReg_arrs]; exact (hArr2 a ha).trans (by
             simp only [u1, RAMState.setReg_arrs]; exact huArr a ha),
         fun r hr hrN => by
           rw [RAMState.setReg_regs_ne _ (by have : regT2_1 = 126 := rfl; omega : r ≠ regT2_1),
             hReg2 r (by have : regT2_0 = 125 := rfl; omega) hrN,
             RAMState.setReg_regs_ne _ (by have : regT2_3 = 128 := rfl; omega : r ≠ regT2_3)]
           exact huReg r hr hrN⟩
      simp only [RAMStmt.execPureLoop_succ]
      split_ifs
      rw [hst_eq]
      rcases hr3 : RAMStmt.execPureLoop (fun st => stepBody.execPure st)
          (.lt (.reg regT2_1) (.reg regT2_2)) rem (u2.setReg regT2_1 (k + 1)) with ⟨sf, cf⟩
      rw [hr3] at hrec; dsimp only at hrec ⊢
      have hC2 : (u2.setReg regT2_1 (k + 1)).regs regNPrimes = u2.regs regNPrimes :=
        RAMState.setReg_regs_ne _ (by decide : regNPrimes ≠ regT2_1) _
      rw [hC2] at hrec
      have hc3 : (RAMExpr.lt (.reg regT2_1) (.reg regT2_2)).cost = 3 := rfl
      rw [hc3]
      refine ⟨hrec.1, le_trans hC01 hrec.2.1, ?_⟩
      have hmul : (rem + 1) * 22 = rem * 22 + 22 := by ring
      omega
  set s1L := (s1.setReg regT2_2 B).setReg regT2_1 0
  have hs1B : RAMExpr.eval s1 (.reg regPSB) = B := by
    simp only [RAMExpr.eval_reg, s1, RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regNPrimes),
      RAMState.setReg_regs_ne _ (by decide : regPSB ≠ regT2_0), B]
  have hfor_eq : (forUpProg regT2_1 regT2_2 (.reg regPSB) trialDivBody).execPure s1 =
      let r := RAMStmt.execPureLoop (fun st => stepBody.execPure st)
        (.lt (.reg regT2_1) (.reg regT2_2)) B s1L
      (r.1, 5 + r.2) := by
    simp only [forUpProg_eq, RAMStmt.execPure_assign, RAMStmt.execPure_seq,
      RAMStmt.execPure_whileBound, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add,
      RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add]
    rw [show s1.regs regPSB = B from hs1B,
      RAMState.setReg_regs_ne _ (by decide : regT2_2 ≠ regT2_1), RAMState.setReg_regs_same,
      show (s1.setReg regT2_2 B).setReg regT2_1 0 = s1L from rfl]
    let r := RAMStmt.execPureLoop (fun st => stepBody.execPure st)
      (RAMExpr.lt (.reg regT2_1) (.reg regT2_2)) B s1L
    change (r.1, 2 + (2 + (1 + r.2))) = (r.1, 5 + r.2)
    exact Prod.ext rfl (by omega)
  have hL := hloop B 0 s1L (Nat.zero_add B) (RAMState.setReg_regs_same _ _ _)
    (by simp [s1L])
    ⟨by simp [s1L, s1, hm1],
     by simp [s1L, s1, hbits2],
     fun p h1 h2 => by omega,
     fun j hj => by
       simp [s1L, s1] at hj,
     by simp [s1L, s1],
     fun a _ => by simp [s1L, s1],
     fun r hr hrN => by
       simp only [s1L, s1,
         RAMState.setReg_regs_ne _ (by have : regT2_1 = 126 := rfl; omega : r ≠ regT2_1),
         RAMState.setReg_regs_ne _ (by have : regT2_2 = 127 := rfl; omega : r ≠ regT2_2),
         RAMState.setReg_regs_ne _ hrN,
         RAMState.setReg_regs_ne _ (by have : regT2_0 = 125 := rfl; omega : r ≠ regT2_0)]⟩
  rcases hrL : RAMStmt.execPureLoop (fun st => stepBody.execPure st)
      (.lt (.reg regT2_1) (.reg regT2_2)) B s1L with ⟨sL, cL⟩
  rw [hrL] at hL; dsimp only at hL
  obtain ⟨⟨hLM1, hLBit, hLNoDvd, hLPrime, hLProd, hLArr, hLReg⟩, _, hcL⟩ := hL
  have hs1LC : s1L.regs regNPrimes = 0 := by
    simp only [s1L, s1, RAMState.setReg_regs_ne _ (by decide : regNPrimes ≠ regT2_1),
      RAMState.setReg_regs_ne _ (by decide : regNPrimes ≠ regT2_2), RAMState.setReg_regs_same]
  rw [hs1LC, Nat.sub_zero] at hcL
  have hLC_lt : sL.regs regNPrimes < bits := by
    by_contra hge
    have h0 : bits - sL.regs regNPrimes = 0 := by omega
    rw [h0, pow_zero] at hLBit; omega
  have htail : (trialDivProg regIn).execPure s₀ =
      let rTail := trialDivTail.execPure sL
      (rTail.1, 4 + (5 + cL + rTail.2)) := by
    simp only [trialDivProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
      RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.cost_const,
      RAMExpr.cost_reg]
    rw [show (s₀.setReg regT2_0 m).setReg regNPrimes 0 = s1 from rfl, hfor_eq, hrL]
    exact Prod.ext rfl (by dsimp only; omega)
  rw [htail]; dsimp only
  by_cases hremGt : 1 < sL.regs regT2_0
  · have hrem_le : sL.regs regT2_0 ≤ m := by
      rw [← hLProd]
      have hpos : 1 ≤ ∏ j ∈ Finset.range (sL.regs regNPrimes), sL.arrs arrPrimes j :=
        Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j hj =>
          (hLPrime j (Finset.mem_range.mp hj)).ne_zero)
      nlinarith
    have hrem_prime : Nat.Prime (sL.regs regT2_0) := by
      refine Nat.prime_def_lt'.mpr ⟨hremGt, fun p hp2 hplt hpd => ?_⟩
      by_cases hpB : p < B + 2
      · exact hLNoDvd p hp2 hpB hpd
      · obtain ⟨q, hq⟩ := hpd
        have hq2 : 2 ≤ q := by nlinarith
        have hqB : q < B + 2 := by nlinarith
        exact hLNoDvd q hq2 hqB ⟨p, by linarith⟩
    have hcnt_lt2 : sL.regs regNPrimes + 1 < bits := by
      by_contra hge
      have hle : bits - sL.regs regNPrimes ≤ 1 := by omega
      have hpow : 2 ^ (bits - sL.regs regNPrimes) ≤ 2 := by
        calc 2 ^ (bits - sL.regs regNPrimes) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle
          _ = 2 := by norm_num
      omega
    simp only [trialDivTail, RAMStmt.execPure_skip, RAMStmt.execPure_assign,
      RAMStmt.execPure_store, RAMStmt.execPure_seq, RAMStmt.execPure_ite, ramSeq_cons_cons,
      ramSeq_singleton, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_lt,
      RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add, RAMExpr.cost_lt, hremGt,
      ↓reduceIte, ite_one_ne_zero, RAMState.setArr_regs, RAMState.setReg_regs_same,
      RAMState.setReg_arrs]
    refine ⟨fun i hi => by
        by_cases hie : i = sL.regs regNPrimes
        · subst hie; simp [hrem_prime]
        · rw [RAMState.setArr_arrs_ne_idx _ _ hie]; exact hLPrime i (by omega),
      by rw [Finset.prod_range_succ, RAMState.setArr_arrs_same]
         have hprodEq : ∏ j ∈ Finset.range (sL.regs regNPrimes),
             (sL.setArr arrPrimes (sL.regs regNPrimes) (sL.regs regT2_0)).arrs arrPrimes j =
             ∏ j ∈ Finset.range (sL.regs regNPrimes), sL.arrs arrPrimes j :=
           Finset.prod_congr rfl fun j hj =>
             RAMState.setArr_arrs_ne_idx _ _ (by have := Finset.mem_range.mp hj; omega) _
         rw [hprodEq]; exact hLProd,
      hcnt_lt2,
      fun a ha => by
        ext j; rw [RAMState.setArr_arrs_ne_arr _ ha]; exact congrFun (hLArr a ha) j,
      fun r hr hrN => by
        rw [RAMState.setReg_regs_ne _ hrN, RAMState.setArr_regs]; exact hLReg r hr hrN,
      by omega⟩
  · have hrem1 : sL.regs regT2_0 = 1 := by omega
    simp only [trialDivTail, RAMStmt.execPure_skip, RAMStmt.execPure_ite, RAMExpr.eval_const,
      RAMExpr.eval_reg, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt,
      hremGt, ↓reduceIte, ite_zero_ne_zero]
    rw [hrem1, mul_one] at hLProd
    exact ⟨hLPrime, hLProd, hLC_lt, hLArr, hLReg, by omega⟩

end Papers.arxiv_2606_23162
