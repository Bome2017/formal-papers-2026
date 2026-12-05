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

public import Papers.arxiv_2606_23162.BirthdayCollision
public import Papers.arxiv_2606_23162.RAMSort
public import Papers.arxiv_2606_23162.RAMSupport
public import Papers.arxiv_2606_23162.TesterEvalPsi
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sublinear Birthday Collision Detector (`Algorithm 2`, Step 5, `Lemma \ref{KscK}`)

Implements and verifies the `Õ(√n)`-time FS-RAM birthday collision detector `collisionTestProg n`
used in Algorithm 2 (`main.tex:351-353`):

1. Draws `m = birthdaySamples n = O(√n)` independent uniform codes `c_k ∈ Fin n`, evaluates
   `Ψ(c_k)` on the fly via `evalPsiProg`, and stores `(Ψ(c_k), c_k)` in `(arrColK, arrColV)`.
2. Sorts `(arrColK, arrColV)` by key via pure bottom-up `mergeSortProg` (`RAMSort.lean`) in
   `O(m log m)` RAM steps and `0` oracle queries.
3. Scans adjacent entries for `arrColK[i] = arrColK[i+1]` and `arrColV[i] ≠ arrColV[i+1]`,
   setting `regTestAcc := 0` iff a collision is found (`HasCollisionSample`).

## Main definitions

* `SublinearTrialState`: state invariant preserving `(regT, regTestId, arrK, arrL, arrGen)`.
* `collisionSampleBody`, `collisionSampleLoopProg`, `collisionSortCheckProg`, `collisionTestProg`.
* `collisionStepBound`, `collisionQueryBound`.

## Main results

* `sublinearTrialState_osValid`: `SublinearTrialState` preserves `OSValid`.
* `collisionTestProg_support_bounds`: worst-case `Õ(√n)` step and query bounds on every path.
* `collisionTestProg_eval_acc0`, `collisionTestProg_prob_inj`, `collisionTestProg_prob_nonUnique`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Shared Sublinear State Invariant and Sort Registers -/

/-- State invariant preserved across the sublinear collision test and homomorphism trials of
Algorithm 2 (`regT`, `regTestId`, `arrK`, `arrL`, `arrGen` agree with `sBase`). -/
structure SublinearTrialState (n : ℕ) (sBase s : RAMState) : Prop where
  /-- Generator count register `regT` is preserved. -/
  regT_eq : s.regs regT = sBase.regs regT
  /-- Identity handle register `regTestId` is preserved. -/
  regTestId_eq : s.regs regTestId = sBase.regs regTestId
  /-- Orders array `arrK` is preserved. -/
  arrK_eq : s.arrs arrK = sBase.arrs arrK
  /-- Relations matrix `arrL` is preserved. -/
  arrL_eq : s.arrs arrL = sBase.arrs arrL
  /-- Generator handles array `arrGen` is preserved. -/
  arrGen_eq : s.arrs arrGen = sBase.arrs arrGen

/-- `SublinearTrialState` transports `OSValid`. -/
theorem sublinearTrialState_osValid {n : ℕ} {sBase s : RAMState}
    (hOS : OSValid n sBase) (hSt : SublinearTrialState n sBase s) : OSValid n s := by
  refine ⟨by rw [hSt.regT_eq]; exact hOS.1,
    fun i hi => by rw [hSt.regT_eq] at hi; rw [hSt.arrK_eq]; exact hOS.2.1 i hi,
    by rw [hSt.regT_eq, hSt.arrK_eq]; exact hOS.2.2.1,
    fun i hi j hji => by
      rw [hSt.regT_eq] at hi ⊢; rw [hSt.arrL_eq, hSt.arrK_eq]; exact hOS.2.2.2.1 i hi j hji,
    fun i hi j hj hij => by
      rw [hSt.regT_eq] at hi hj ⊢; rw [hSt.arrL_eq]; exact hOS.2.2.2.2.1 i hi j hj hij,
    fun i hi => by rw [hSt.regT_eq] at hi; rw [hSt.arrGen_eq]; exact hOS.2.2.2.2.2 i hi⟩

/-- Dedicated disjoint scratch registers `200..212` for `mergeSortProg` in Algorithm 2. -/
private abbrev regSortLen : ℕ := 200
private abbrev regSortPasses : ℕ := 201
private abbrev regSortP : ℕ := 202
private abbrev regSortPLim : ℕ := 203
private abbrev regSortW : ℕ := 204
private abbrev regSortK : ℕ := 205
private abbrev regSortKLim : ℕ := 206
private abbrev regSortLo : ℕ := 207
private abbrev regSortMid : ℕ := 208
private abbrev regSortHi : ℕ := 209
private abbrev regSortI : ℕ := 210
private abbrev regSortJ : ℕ := 211
private abbrev regSortTake : ℕ := 212

/-! ### Birthday Collision RAM Program (`collisionTestProg`) -/

/-- One sampling iteration of Algorithm 2 step 5: draws `c ~ Unif(Fin n)`, evaluates `Ψ(c)` via
`evalPsiProg`, and stores `(Ψ(c), c)` at index `regColI` of `(arrColK, arrColV)`. -/
def collisionSampleBody (n : ℕ) : RAMStmt :=
  ramSeq
    [ .rand regColC (.const (n - 1)),
      evalPsiProg n regColC regColV,
      .store arrColK (.reg regColI) (.reg regColV),
      .store arrColV (.reg regColI) (.reg regColC) ]

/-- Loop collecting `m = birthdaySamples n` independent `(Ψ(c_k), c_k)` pairs. -/
def collisionSampleLoopProg (n : ℕ) : RAMStmt :=
  forUpProg regColI regColLim (.const (birthdaySamples n)) (collisionSampleBody n)

private def adjScanBody : RAMStmt :=
  .ite (.eq (.load arrColK (.reg regColI)) (.load arrColK (.add (.reg regColI) (.const 1))))
    (.ite (.eq (.load arrColV (.reg regColI)) (.load arrColV (.add (.reg regColI) (.const 1))))
      .skip
      (.assign regTestAcc (.const 0)))
    .skip

/-- Pure sort-and-scan collision checker: sorts `(arrColK, arrColV)[0..m-1]` via `mergeSortProg`
and sets `regTestAcc := 0` iff some adjacent pair has equal key and distinct values. -/
def collisionSortCheckProg (n : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regSortLen (.const (birthdaySamples n)),
      .assign regSortPasses (.const (Nat.log 2 (birthdaySamples n) + 1)),
      mergeSortProg arrColK arrColV arrColTK arrColTV
        regSortLen regSortPasses regSortP regSortPLim regSortW
        regSortK regSortKLim regSortLo regSortMid regSortHi regSortI regSortJ regSortTake,
      forUpProg regColI regColLim (.const (birthdaySamples n - 1)) adjScanBody ]

/-- Guarded `Õ(√n)` birthday collision detector (`Algorithm 2`, step 5, `main.tex:351-353`). -/
def collisionTestProg (n : ℕ) : RAMStmt :=
  .ite (.reg regTestAcc)
    (ramSeq [collisionSampleLoopProg n, collisionSortCheckProg n])
    .skip

/-- Worst-case RAM step bound for `collisionTestProg n` (`Õ(√n)`). -/
@[expose]
def collisionStepBound (n : ℕ) : ℕ :=
  let m := birthdaySamples n
  let L := Nat.log 2 n + 1
  let passes := Nat.log 2 m + 1
  m * (Nat.log 2 n * (35 * L + 50) + 45) + passes * (120 * m + 80) + 35 * m + 100

/-- Worst-case Cayley-table query bound for `collisionTestProg n` (`Õ(√n)`). -/
@[expose]
def collisionQueryBound (n : ℕ) : ℕ :=
  birthdaySamples n * (Nat.log 2 n * (2 * (Nat.log 2 n + 1)))

/-- Formula for `collisionQueryBound`. -/
theorem collisionQueryBound_eq (n : ℕ) :
    collisionQueryBound n = birthdaySamples n * (Nat.log 2 n * (2 * (Nat.log 2 n + 1))) := rfl

/-! ### Pure Correctness of `collisionSortCheckProg` -/

private theorem collisionSortCheckProg_isPure (n : ℕ) : (collisionSortCheckProg n).IsPure :=
  ⟨trivial, trivial,
    mergeSortProg_isPure arrColK arrColV arrColTK arrColTV
      regSortLen regSortPasses regSortP regSortPLim regSortW
      regSortK regSortKLim regSortLo regSortMid regSortHi regSortI regSortJ regSortTake,
    forUpProg_isPure ⟨⟨trivial, trivial⟩, trivial⟩⟩

private theorem sorted_adj_collision_iff {k v : ℕ → ℕ} {m : ℕ}
    (hsort : ∀ i j, i ≤ j → j < m → k i ≤ k j) :
    (∃ i < m - 1, k i = k (i + 1) ∧ v i ≠ v (i + 1)) ↔
      ∃ a < m, ∃ b < m, v a ≠ v b ∧ k a = k b := by
  constructor
  · rintro ⟨i, hi, hk, hv⟩
    exact ⟨i, by omega, i + 1, by omega, hv, hk⟩
  · rintro ⟨a, ha, b, hb, hv, hk⟩
    have hlt : ∀ x y, x < y → y < m → v x ≠ v y → k x = k y →
        ∃ i < m - 1, k i = k (i + 1) ∧ v i ≠ v (i + 1) := by
      intro x y hxy hym hvxy hkxy
      by_contra hno
      push Not at hno
      have hall : ∀ d, x + d ≤ y → v (x + d) = v x := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hle
          have hkx1 : k (x + d) = k x :=
            le_antisymm ((hsort (x + d) y (by omega) hym).trans hkxy.symm.le)
              (hsort x (x + d) (by omega) (by omega))
          have hkx2 : k (x + d + 1) = k x :=
            le_antisymm ((hsort (x + d + 1) y (by omega) hym).trans hkxy.symm.le)
              (hsort x (x + d + 1) (by omega) (by omega))
          have hvStep := hno (x + d) (by omega) (hkx1.trans hkx2.symm)
          exact hvStep.symm.trans (ih (by omega))
      have hvy := hall (y - x) (by omega)
      rw [show x + (y - x) = y by omega] at hvy
      exact hvxy hvy.symm
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlt a b hab hb hv hk
    · exact absurd rfl hv
    · exact hlt b a hba ha hv.symm hk.symm

private theorem collisionSortCheckProg_spec (n : ℕ) (s₀ : RAMState)
    (hAcc1 : s₀.regs regTestAcc = 1) :
    let m := birthdaySamples n
    let passes := Nat.log 2 m + 1
    let res := (collisionSortCheckProg n).execPure s₀
    (res.1.regs regTestAcc = 0 ∨ res.1.regs regTestAcc = 1) ∧
    (res.1.regs regTestAcc = 1 ↔
      ¬ ∃ a < m, ∃ b < m,
          s₀.arrs arrColV a ≠ s₀.arrs arrColV b ∧ s₀.arrs arrColK a = s₀.arrs arrColK b) ∧
    SublinearTrialState n s₀ res.1 ∧
    res.2 ≤ passes * (120 * m + 80) + 35 * m + 60 := by
  set m := birthdaySamples n
  set passes := Nat.log 2 m + 1
  set s1 := (s₀.setReg regSortLen m).setReg regSortPasses passes
  have hmPow : s1.regs regSortLen ≤ 2 ^ (s1.regs regSortPasses) := by
    simp only [s1, RAMState.setReg_regs_same,
      RAMState.setReg_regs_ne _ (by decide : regSortLen ≠ regSortPasses)]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)
  have hSort := mergeSortProg_spec
    (arrK := arrColK) (arrV := arrColV) (arrTK := arrColTK) (arrTV := arrColTV)
    (regLen := regSortLen) (regPasses := regSortPasses) (regP := regSortP) (regPLim := regSortPLim)
    (regW := regSortW) (regK := regSortK) (regKLim := regSortKLim) (regLo := regSortLo)
    (regMid := regSortMid) (regHi := regSortHi) (regI := regSortI) (regJ := regSortJ)
    (regTake := regSortTake) (by decide) (by decide) s1 hmPow
  set rSort := (mergeSortProg arrColK arrColV arrColTK arrColTV
    regSortLen regSortPasses regSortP regSortPLim regSortW
    regSortK regSortKLim regSortLo regSortMid regSortHi regSortI regSortJ regSortTake).execPure s1
  have hs1Len : s1.regs regSortLen = m := by
    simp [s1, regSortLen, regSortPasses]
  have hs1Pas : s1.regs regSortPasses = passes := by simp [s1]
  rw [hs1Len, hs1Pas] at hSort
  have hRegSort : ∀ r, r < 200 → rSort.1.regs r = s₀.regs r := fun r hr => by
    have h1 := hSort.2.2.2.1 r
      (by unfold regSortP; omega) (by unfold regSortPLim; omega) (by unfold regSortW; omega)
      (by unfold regSortK; omega) (by unfold regSortKLim; omega) (by unfold regSortLo; omega)
      (by unfold regSortMid; omega) (by unfold regSortHi; omega) (by unfold regSortI; omega)
      (by unfold regSortJ; omega) (by unfold regSortTake; omega)
    rw [h1]
    dsimp only [s1]
    rw [RAMState.setReg_regs_ne _ (by unfold regSortPasses; omega),
      RAMState.setReg_regs_ne _ (by unfold regSortLen; omega)]
  have hArrSort : ∀ a, a ≠ arrColK → a ≠ arrColV → a ≠ arrColTK → a ≠ arrColTV →
      rSort.1.arrs a = s₀.arrs a := fun a h1 h2 h3 h4 => by
    rw [hSort.2.2.1 a h1 h2 h3 h4]; simp [s1]
  have hPair : PairSetEq (rSort.1.arrs arrColK) (rSort.1.arrs arrColV)
      (s₀.arrs arrColK) (s₀.arrs arrColV) m := by
    have hs1K : s1.arrs arrColK = s₀.arrs arrColK := by simp [s1]
    have hs1V : s1.arrs arrColV = s₀.arrs arrColV := by simp [s1]
    simpa only [hs1K, hs1V] using hSort.2.1
  let kS := rSort.1.arrs arrColK
  let vS := rSort.1.arrs arrColV
  let Inv (j : ℕ) (u : RAMState) : Prop :=
    (u.regs regTestAcc = 0 ∨ u.regs regTestAcc = 1) ∧
    (u.regs regTestAcc = 1 ↔ ∀ i < j, kS i = kS (i + 1) → vS i = vS (i + 1)) ∧
    u.arrs = rSort.1.arrs ∧
    (∀ r, r ≠ regTestAcc → r ≠ regColI → r ≠ regColLim → u.regs r = rSort.1.regs r)
  have hScan := forUpProg_spec (by decide : regColI ≠ regColLim) (.const (m - 1)) adjScanBody
    rSort.1 Inv 22
    ⟨Or.inr (by
        rw [RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regColI),
          RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regColLim),
          hRegSort regTestAcc (by decide), hAcc1]),
     ⟨fun _ i hi => absurd hi (Nat.not_lt_zero _), fun _ => by
        rw [RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regColI),
          RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regColLim),
          hRegSort regTestAcc (by decide), hAcc1]⟩,
     by simp,
     fun r _ h2 h3 => by
       rw [RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h3]⟩
    (fun i u _ hI hLim ⟨h01, hIff, hA, hR⟩ => by
      have hk1 : u.arrs arrColK i = kS i := congrFun (congrFun hA arrColK) i
      have hk2 : u.arrs arrColK (i + 1) = kS (i + 1) := congrFun (congrFun hA arrColK) (i + 1)
      have hv1 : u.arrs arrColV i = vS i := congrFun (congrFun hA arrColV) i
      have hv2 : u.arrs arrColV (i + 1) = vS (i + 1) := congrFun (congrFun hA arrColV) (i + 1)
      by_cases hkeq : kS i = kS (i + 1)
      · by_cases hveq : vS i = vS (i + 1)
        · have hstep : adjScanBody.execPure u = (u, 15) := by
            simp only [adjScanBody, RAMStmt.execPure_skip, RAMStmt.execPure_ite,
              RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
              RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
              RAMExpr.cost_add, RAMExpr.cost_eq, hI, hk1, hk2, hv1, hv2, hkeq, hveq, ↓reduceIte,
              ne_eq, one_ne_zero, not_false_eq_true]
          rw [hstep]; dsimp only
          refine ⟨hI, hLim, ⟨by simpa using h01, ?_, by simp [hA],
            fun r h1 h2 h3 => by rw [RAMState.setReg_regs_ne _ h2]; exact hR r h1 h2 h3⟩, by omega⟩
          rw [RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regColI), hIff]
          refine ⟨fun h j hj => ?_, fun h j hj => h j (by omega)⟩
          by_cases hji : j = i
          · subst hji; exact fun _ => hveq
          · exact h j (by omega)
        · have hstep : adjScanBody.execPure u = (u.setReg regTestAcc 0, 16) := by
            simp only [adjScanBody, RAMStmt.execPure_assign, RAMStmt.execPure_ite,
              RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
              RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
              RAMExpr.cost_add, RAMExpr.cost_eq, hI, hk1, hk2, hv1, hv2, hkeq, hveq, ↓reduceIte,
              ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
          rw [hstep]; dsimp only
          refine ⟨by simp [hI], by simp [hLim],
            ⟨Or.inl (by simp), ?_, by simp [hA],
             fun r h1 h2 h3 => by
               rw [RAMState.setReg_regs_ne _ h2, RAMState.setReg_regs_ne _ h1]
               exact hR r h1 h2 h3⟩, by omega⟩
          simp only [RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regColI),
            RAMState.setReg_regs_same, zero_ne_one, false_iff, not_forall]
          exact ⟨i, Nat.lt_succ_self i, hkeq, hveq⟩
      · have hstep : adjScanBody.execPure u = (u, 8) := by
          simp only [adjScanBody, RAMStmt.execPure_skip, RAMStmt.execPure_ite,
            RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
            RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load,
            RAMExpr.cost_add, RAMExpr.cost_eq, hI, hk1, hk2, hkeq, ↓reduceIte, ne_eq,
            not_true_eq_false]
        rw [hstep]; dsimp only
        refine ⟨hI, hLim, ⟨by simpa using h01, ?_, by simp [hA],
          fun r h1 h2 h3 => by rw [RAMState.setReg_regs_ne _ h2]; exact hR r h1 h2 h3⟩, by omega⟩
        rw [RAMState.setReg_regs_ne _ (by decide : regTestAcc ≠ regColI), hIff]
        refine ⟨fun h j hj => ?_, fun h j hj => h j (by omega)⟩
        by_cases hji : j = i
        · subst hji; exact fun h => absurd h hkeq
        · exact h j (by omega))
  set rScan := (forUpProg regColI regColLim (.const (m - 1)) adjScanBody).execPure rSort.1
  have hScInv : Inv (m - 1) rScan.1 := by simpa using hScan.2.2.1
  have hScCost : rScan.2 ≤ 1 + 6 + (m - 1) * (22 + 7) := by
    simpa using hScan.2.2.2
  have hfin : (collisionSortCheckProg n).execPure s₀ = (rScan.1, 2 + (2 + (rSort.2 + rScan.2))) :=
    rfl
  dsimp only
  rw [hfin]; dsimp only
  have hColEquiv : (∀ i < m - 1, kS i = kS (i + 1) → vS i = vS (i + 1)) ↔
      ¬ ∃ a < m, ∃ b < m,
          s₀.arrs arrColV a ≠ s₀.arrs arrColV b ∧ s₀.arrs arrColK a = s₀.arrs arrColK b := by
    have h1 : (∀ i < m - 1, kS i = kS (i + 1) → vS i = vS (i + 1)) ↔
        ¬ ∃ i < m - 1, kS i = kS (i + 1) ∧ vS i ≠ vS (i + 1) := by
      push Not; rfl
    rw [h1, sorted_adj_collision_iff hSort.1]
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, hv, hk⟩
      obtain ⟨a', ha', hkA, hvA⟩ := (hPair (kS a) (vS a)).mp ⟨a, ha, rfl, rfl⟩
      obtain ⟨b', hb', hkB, hvB⟩ := (hPair (kS b) (vS b)).mp ⟨b, hb, rfl, rfl⟩
      exact ⟨a', ha', b', hb', hvA.trans_ne (hv.trans_eq hvB.symm), hkA.trans (hk.trans hkB.symm)⟩
    · rintro ⟨a, ha, b, hb, hv, hk⟩
      obtain ⟨a', ha', hkA, hvA⟩ := (hPair (s₀.arrs arrColK a) (s₀.arrs arrColV a)).mpr
        ⟨a, ha, rfl, rfl⟩
      obtain ⟨b', hb', hkB, hvB⟩ := (hPair (s₀.arrs arrColK b) (s₀.arrs arrColV b)).mpr
        ⟨b, hb, rfl, rfl⟩
      exact ⟨a', ha', b', hb', hvA.trans_ne (hv.trans_eq hvB.symm), hkA.trans (hk.trans hkB.symm)⟩
  refine ⟨hScInv.1, hScInv.2.1.trans hColEquiv,
    ⟨(hScInv.2.2.2 regT (by decide) (by decide) (by decide)).trans (hRegSort regT (by decide)),
     (hScInv.2.2.2 regTestId (by decide) (by decide) (by decide)).trans
       (hRegSort regTestId (by decide)),
     by rw [hScInv.2.2.1]; exact hArrSort arrK (by decide) (by decide) (by decide) (by decide),
     by rw [hScInv.2.2.1]; exact hArrSort arrL (by decide) (by decide) (by decide) (by decide),
     by rw [hScInv.2.2.1]; exact hArrSort arrGen (by decide) (by decide) (by decide) (by decide)⟩,
    ?_⟩
  have h1 : (m - 1) * (22 + 7) ≤ 35 * m := by omega
  have h2 : rSort.2 ≤ passes * (120 * m + 80) + 20 := hSort.2.2.2.2
  dsimp only [passes] at h2
  omega

/-! ### Worst-Case Support Bounds (`collisionTestProg_support_bounds`) -/

/-- Worst-case `Õ(√n)` RAM step and Cayley-table query bounds for `collisionTestProg n` on every
execution path in support. -/
theorem collisionTestProg_support_bounds {n : ℕ} [NeZero n] (s₀ : RAMState)
    (hAcc0 : s₀.regs regTestAcc = 0 ∨ (s₀.regs regTestAcc = 1 ∧ OSValid n s₀)) :
    ∀ res ∈ ((collisionTestProg n).compileFS n s₀).support,
      (res.1.regs regTestAcc = 0 ∨ (res.1.regs regTestAcc = 1 ∧ OSValid n res.1)) ∧
      res.2.1 ≤ collisionStepBound n ∧
      res.2.2 ≤ collisionQueryBound n := by
  intro res hres
  dsimp only [collisionTestProg] at hres
  rcases (fsSupportModel n).of_ite _ _ _ _ _ hres with
    ⟨hc, stB, cB, qB, hB, rfl⟩ | ⟨hc, stB, cB, qB, hB, rfl⟩
  · have h1OS : s₀.regs regTestAcc = 1 ∧ OSValid n s₀ := by
      rcases hAcc0 with h0 | h1
      · simp [h0] at hc
      · exact h1
    obtain ⟨hAcc1, hOS⟩ := h1OS
    simp only [ramSeq_cons_cons, ramSeq_singleton] at hB
    obtain ⟨s1, c1, q1, s2, c2, q2, hLoop, hSort, hEqB⟩ := (fsSupportModel n).of_seq _ _ _ _ hB
    simp only [Prod.mk.injEq] at hEqB; obtain ⟨rfl, rfl, rfl⟩ := hEqB
    set m := birthdaySamples n
    set L := Nat.log 2 n + 1
    let Inv (_ : ℕ) (u : RAMState) : Prop :=
      u.regs regTestAcc = 1 ∧ SublinearTrialState n s₀ u
    have hL := (fsSupportModel n).of_forUp (by decide : regColI ≠ regColLim) (.const m)
      (collisionSampleBody n) s₀ Inv (Nat.log 2 n * (35 * L + 50) + 38)
      (Nat.log 2 n * (2 * L))
      ⟨by simp [hAcc1],
       ⟨by simp, by simp,
        by simp [RAMState.setReg_arrs], by simp [RAMState.setReg_arrs],
        by simp [RAMState.setReg_arrs]⟩⟩
      (fun i u r _ hI hLim ⟨huAcc, huSt⟩ hr => by
        simp only [fsSupportModel_mem, collisionSampleBody, ramSeq_cons_cons,
          ramSeq_singleton] at hr
        obtain ⟨sr1, cr1, qr1, st1, ct1, qt1, hR1, hT1, rfl⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hr
        simp only [fsSupportModel_mem] at hR1
        rw [RAMStmt.compileFS_rand] at hR1
        simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
          OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hR1
        rcases hR1 with ⟨xC, _, rfl, rfl, rfl⟩
        obtain ⟨sp2, cp2, qp2, st2, ct2, qt2, hPsi, hT2, hE2⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hT1
        simp only [Prod.mk.injEq] at hE2; obtain ⟨rfl, rfl, rfl⟩ := hE2
        obtain ⟨tape, htape⟩ := (fsSupportModel n).of_detFS
          (evalPsiProg_isDetFS n regColC regColV) _ _ hPsi
        have hPB := evalPsiProg_detH_bounds tapeHandleOracle (n := n) (regDst := regColV)
          (by decide : regColC ≠ regPsiAcc) (u.setReg regColC xC.val) tape
        rw [htape] at hPB; dsimp only at hPB
        obtain ⟨sp3, cp3, qp3, st3, ct3, qt3, hSt1, hSt2, hE3⟩ :=
          (fsSupportModel n).of_seq _ _ _ _ hT2
        simp only [Prod.mk.injEq] at hE3; obtain ⟨rfl, rfl, rfl⟩ := hE3
        simp only [fsSupportModel_mem] at hSt1 hSt2
        rw [RAMStmt.compileFS_store] at hSt1 hSt2
        simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hSt1 hSt2
        obtain ⟨rfl, rfl, rfl⟩ := hSt1
        obtain ⟨rfl, rfl, rfl⟩ := hSt2
        have huT : (u.setReg regColC xC.val).regs regT = s₀.regs regT := by
          simp [huSt.regT_eq]
        have htLe : (u.setReg regColC xC.val).regs regT ≤ Nat.log 2 n := by
          rw [huT]; exact hOS.1
        have hsp2R : ∀ reg, reg ≠ regColV → (reg < 167 ∨ 179 ≤ reg) → reg ≠ regColC →
            sp2.regs reg = u.regs reg := fun reg hV hBnd hC =>
          (hPB.2.2.1 reg hV hBnd).trans (RAMState.setReg_regs_ne _ hC _)
        have hsp2A : sp2.arrs = u.arrs := by rw [hPB.2.1]; simp
        refine ⟨by simp [hsp2R regColI (by decide) (Or.inr (by decide)) (by decide), hI],
          by simp [hsp2R regColLim (by decide) (Or.inr (by decide)) (by decide), hLim],
          ⟨by simp [hsp2R regTestAcc (by decide) (Or.inl (by decide)) (by decide), huAcc],
           ⟨by simp [hsp2R regT (by decide) (Or.inl (by decide)) (by decide), huSt.regT_eq],
            by simp [hsp2R regTestId (by decide) (Or.inl (by decide)) (by decide),
                 huSt.regTestId_eq],
            by ext k; simp [hsp2A, huSt.arrK_eq],
            by ext k; simp [hsp2A, huSt.arrL_eq],
            by ext k; simp [hsp2A, huSt.arrGen_eq]⟩⟩,
          ?_, ?_⟩
        · have h1 : (u.setReg regColC xC.val).regs regT * (35 * L + 50) ≤
              Nat.log 2 n * (35 * L + 50) := Nat.mul_le_mul_right _ htLe
          simp only [RAMExpr.cost_const, RAMExpr.cost_reg]; dsimp only [L] at h1 ⊢; omega
        · have h1 : (u.setReg regColC xC.val).regs regT * (2 * L) ≤
              Nat.log 2 n * (2 * L) := Nat.mul_le_mul_right _ htLe
          dsimp only [L] at h1 ⊢; omega)
      hLoop
    simp only [fsSupportModel_mem] at hSort
    rw [RAMStmt.compileFS_pure (collisionSortCheckProg_isPure n)] at hSort
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hSort
    obtain ⟨rfl, rfl, rfl⟩ := hSort
    have hS := collisionSortCheckProg_spec n s1 hL.2.2.1.1
    simp only [RAMExpr.eval_const, RAMExpr.cost_const, RAMExpr.cost_reg] at hL hS ⊢
    refine ⟨?_, ?_, ?_⟩
    · rcases hS.1 with h0 | h1
      · exact Or.inl h0
      · refine Or.inr ⟨h1, sublinearTrialState_osValid hOS ?_⟩
        exact ⟨hS.2.2.1.regT_eq.trans hL.2.2.1.2.regT_eq,
          hS.2.2.1.regTestId_eq.trans hL.2.2.1.2.regTestId_eq,
          hS.2.2.1.arrK_eq.trans hL.2.2.1.2.arrK_eq,
          hS.2.2.1.arrL_eq.trans hL.2.2.1.2.arrL_eq,
          hS.2.2.1.arrGen_eq.trans hL.2.2.1.2.arrGen_eq⟩
    · have h38 : Nat.log 2 n * (35 * L + 50) + 38 + 7 = Nat.log 2 n * (35 * L + 50) + 45 := by
        omega
      have hcL : c1 ≤ 1 + 8 + m * (Nat.log 2 n * (35 * L + 50) + 45) := by
        rw [← h38]; exact hL.2.2.2.1
      have hcS : ((collisionSortCheckProg n).execPure s1).2 ≤
          (Nat.log 2 m + 1) * (120 * m + 80) + 35 * m + 60 := hS.2.2.2
      unfold collisionStepBound; dsimp only [m, L] at hcL hcS ⊢; omega
    · unfold collisionQueryBound; exact hL.2.2.2.2
  · simp only [fsSupportModel_mem] at hB
    rw [RAMStmt.compileFS_skip] at hB
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hB
    obtain ⟨hStB, hCB, hQB⟩ := hB
    have h0 : s₀.regs regTestAcc = 0 := by simpa using hc
    refine ⟨Or.inl (by rw [hStB]; exact h0), ?_, ?_⟩
    · rw [hCB]; simp only [RAMExpr.cost_reg]; unfold collisionStepBound; dsimp only; omega
    · rw [hQB]; dsimp only; omega

/-! ### Exact Probabilistic Semantics of `collisionTestProg` -/

/-- When `regTestAcc = 0`, `collisionTestProg n` is a deterministic no-op. -/
theorem collisionTestProg_eval_acc0 {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (s : RAMState) (h0 : s.regs regTestAcc = 0) :
    fsEval ((collisionTestProg n).compileFS n s) op = PMF.pure (s, 2, 0) := by
  have hc : ¬ (RAMExpr.reg regTestAcc).eval s ≠ 0 := by simp [h0]
  rw [collisionTestProg, RAMStmt.compileFS_ite]
  split_ifs
  rw [RAMStmt.compileFS_skip, fsEval_bind, fsEval_pure, PMF.pure_bind, fsEval_pure]
  rfl

private theorem unifFin_pred_map_finCongr' (n : ℕ) [NeZero n] :
    (ProbComp.eval (ProbComp.unifFin (n - 1))).map (finCongr (Nat.sub_add_cancel (NeZero.pos n))) =
      Probability.PMF.uniformOfFintype (Fin n) := by
  rw [ProbComp.eval_unifFin]
  exact Probability.PMF.uniformOfFintype_map_equiv (finCongr (Nat.sub_add_cancel (NeZero.pos n)))

private theorem uniformOfFintype_pi_succ {n k : ℕ} [NeZero n] :
    (Probability.PMF.uniformOfFintype (Fin n)).bind (fun x =>
      (Probability.PMF.uniformOfFintype (Fin k → Fin n)).map fun tail => Fin.cons x tail) =
      Probability.PMF.uniformOfFintype (Fin (k + 1) → Fin n) := by
  ext f
  rw [PMF.bind_apply, tsum_fintype, Probability.PMF.uniformOfFintype_apply,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hterm : ∀ x : Fin n,
      (Probability.PMF.uniformOfFintype (Fin n) x) *
        ((Probability.PMF.uniformOfFintype (Fin k → Fin n)).map (Fin.cons x) f) =
      if x = f 0 then ((n : ENNReal) ^ (k + 1))⁻¹ else 0 := by
    intro x
    rw [PMF.map_apply, tsum_fintype, Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    by_cases hxf : x = f 0
    · subst hxf
      have huniq : ∀ tail : Fin k → Fin n,
          (if f = Fin.cons (f 0) tail then
            Probability.PMF.uniformOfFintype (Fin k → Fin n) tail else 0) =
          if tail = Fin.tail f then ((n : ENNReal) ^ k)⁻¹ else 0 := by
        intro tail
        have heq : f = Fin.cons (f 0) tail ↔ tail = Fin.tail f := by
          constructor
          · intro h; ext j
            exact congrArg Fin.val (by simpa [Fin.tail] using (congrFun h j.succ).symm)
          · intro h; subst h; exact (Fin.cons_self_tail f).symm
        split_ifs with h1 h2 h2
        · rw [Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin]; push_cast; rfl
        · exact absurd (heq.mp h1) h2
        · exact absurd (heq.mpr h2) h1
        · rfl
      have hsum : (∑ tail : Fin k → Fin n,
          if f = Fin.cons (f 0) tail then
            Probability.PMF.uniformOfFintype (Fin k → Fin n) tail else 0) =
          ((n : ENNReal) ^ k)⁻¹ := by
        rw [Finset.sum_congr rfl fun tail _ => huniq tail,
          Finset.sum_ite_eq' Finset.univ (Fin.tail f)]
        simp only [Finset.mem_univ, ↓reduceIte]
      have hsum' : (∑ b : Fin k → Fin n,
          @ite ENNReal (f = Fin.cons (f 0) b) (Classical.propDecidable _)
            (Probability.PMF.uniformOfFintype (Fin k → Fin n) b) 0) =
          ((n : ENNReal) ^ k)⁻¹ :=
        (Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl)).trans hsum
      rw [hsum']
      simp only [↓reduceIte, pow_succ',
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne n)))
          (Or.inl (ENNReal.natCast_ne_top n))]
    · have hzero : ∀ tail : Fin k → Fin n,
          (if f = Fin.cons x tail then
            Probability.PMF.uniformOfFintype (Fin k → Fin n) tail else 0) = 0 := by
        intro tail
        have hne : f ≠ Fin.cons x tail := fun h => hxf (by simpa using (congrFun h 0).symm)
        simp only [hne, ↓reduceIte]
      have hsum : (∑ tail : Fin k → Fin n,
          if f = Fin.cons x tail then
            Probability.PMF.uniformOfFintype (Fin k → Fin n) tail else 0) = 0 := by
        rw [Finset.sum_congr rfl fun tail _ => hzero tail, Finset.sum_const_zero]
      have hsum' : (∑ b : Fin k → Fin n,
          @ite ENNReal (f = Fin.cons x b) (Classical.propDecidable _)
            (Probability.PMF.uniformOfFintype (Fin k → Fin n) b) 0) = 0 :=
        (Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl)).trans hsum
      rw [hsum', mul_zero]
      simp only [hxf, ↓reduceIte]
  have htotal : (∑ x : Fin n,
      (Probability.PMF.uniformOfFintype (Fin n) x) *
        ((Probability.PMF.uniformOfFintype (Fin k → Fin n)).map (Fin.cons x) f)) =
      ((n : ENNReal) ^ (k + 1))⁻¹ := by
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_ite_eq' Finset.univ (f 0)]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [htotal]; push_cast; rfl

private theorem collisionSampleBody_eval {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (sBase u : RAMState) (i : ℕ) (hI : u.regs regColI = i)
    (hSt : SublinearTrialState n sBase u) :
    ∃ step : Fin n → RAMState × ℕ × ℕ,
      fsEval ((collisionSampleBody n).compileFS n u) op =
        (Probability.PMF.uniformOfFintype (Fin n)).map step ∧
      ∀ c : Fin n,
        let st := (step c).1
        st.regs regColI = i ∧
        st.regs regColLim = u.regs regColLim ∧
        st.regs regTestAcc = u.regs regTestAcc ∧
        SublinearTrialState n sBase st ∧
        st.arrs arrColK i = (evalPsiFn op sBase c).val ∧
        st.arrs arrColV i = c.val ∧
        (∀ j < i, st.arrs arrColK j = u.arrs arrColK j ∧ st.arrs arrColV j = u.arrs arrColV j) := by
  let step : Fin n → RAMState × ℕ × ℕ := fun c =>
    let u1 := u.setReg regColC c.val
    let rP := (evalPsiProg n regColC regColV).execDetFS op u1
    let st := (rP.1.setArr arrColK (rP.1.regs regColI) (rP.1.regs regColV)).setArr
      arrColV (rP.1.regs regColI) (rP.1.regs regColC)
    (st, 2 + (rP.2.1 + (3 + 3)), 0 + (rP.2.2 + 0))
  refine ⟨step, ?_, ?_⟩
  · have hRest : ∀ u1 : RAMState,
        fsEval ((RAMStmt.seq (evalPsiProg n regColC regColV)
          (RAMStmt.seq (.store arrColK (.reg regColI) (.reg regColV))
            (.store arrColV (.reg regColI) (.reg regColC)))).compileFS n u1) op =
        let rP := (evalPsiProg n regColC regColV).execDetFS op u1
        let st := (rP.1.setArr arrColK (rP.1.regs regColI) (rP.1.regs regColV)).setArr
          arrColV (rP.1.regs regColI) (rP.1.regs regColC)
        PMF.pure (st, rP.2.1 + (3 + 3), rP.2.2 + 0) := by
      intro u1
      rw [RAMStmt.compileFS_seq, fsEval_bind,
        RAMStmt.fsEval_compileFS_of_isDetFS op (evalPsiProg_isDetFS n regColC regColV) u1,
        PMF.pure_bind]
      rcases hrP : (evalPsiProg n regColC regColV).execDetFS op u1 with ⟨stP, cP, qP⟩
      dsimp only
      rw [fsEval_bind, RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_store, fsEval_pure,
        PMF.pure_bind, fsEval_bind, RAMStmt.compileFS_store, fsEval_pure, PMF.pure_bind,
        fsEval_pure, PMF.pure_bind, fsEval_pure]
      simp only [RAMExpr.eval_reg, RAMExpr.cost_reg]
      simp only [RAMState.setArr_regs, add_zero]
    simp only [collisionSampleBody, ramSeq_cons_cons, ramSeq_singleton]
    rw [RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_rand,
      fsEval_bind, fsEval_sample, PMF.bind_bind]
    simp only [RAMExpr.eval_const]
    rw [← unifFin_pred_map_finCongr' n, PMF.map_comp, PMF.map]
    congr 1; funext c0
    rw [fsEval_pure, PMF.pure_bind, fsEval_bind]
    simp only
    rw [hRest, PMF.pure_bind, fsEval_pure]
    simp only [Function.comp_apply, step, RAMExpr.cost_const]
    rfl
  · intro c
    set u1 := u.setReg regColC c.val
    have hPB := evalPsiProg_bounds (regDst := regColV) op (by decide : regColC ≠ regPsiAcc) u1
    have hEqPsi := evalPsiProg_eq_evalPsiFn (regDst := regColV) op
      (by decide : regColC ≠ regPsiAcc) sBase u1 c
      (by simp [u1, hSt.regT_eq])
      (by simp [u1, hSt.regTestId_eq])
      (by simp [u1, hSt.arrK_eq]) (by simp [u1, hSt.arrGen_eq]) (by simp [u1])
    set rP := (evalPsiProg n regColC regColV).execDetFS op u1
    have hrPI : rP.1.regs regColI = i :=
      (hPB.2.2.1 regColI (by decide) (Or.inr (by decide))).trans
        (by simp [u1, hI])
    have hrPC : rP.1.regs regColC = c.val :=
      (hPB.2.2.1 regColC (by decide) (Or.inr (by decide))).trans (by simp [u1])
    have hrPA : rP.1.arrs = u.arrs := by rw [hPB.2.1]; simp [u1]
    dsimp only [step]
    rw [show (evalPsiProg n regColC regColV).execDetFS op (u.setReg regColC c.val) = rP from rfl,
      hrPI, hrPC, hEqPsi]
    refine ⟨by simp [hrPI],
      by simp [hPB.2.2.1 regColLim (by decide) (Or.inr (by decide)), u1],
      by simp [hPB.2.2.1 regTestAcc (by decide) (Or.inl (by decide)), u1],
      ⟨by simp [hPB.2.2.1 regT (by decide) (Or.inl (by decide)), u1, hSt.regT_eq],
       by simp [hPB.2.2.1 regTestId (by decide) (Or.inl (by decide)), u1, hSt.regTestId_eq],
       by ext k; simp [hrPA, hSt.arrK_eq],
       by ext k; simp [hrPA, hSt.arrL_eq],
       by ext k; simp [hrPA, hSt.arrGen_eq]⟩,
      by simp,
      by simp,
      fun j hj => by
        have hne : j ≠ i := Nat.ne_of_lt hj
        refine ⟨?_, ?_⟩
        · rw [RAMState.setArr_arrs_ne_arr _ (by decide : arrColK ≠ arrColV),
            RAMState.setArr_arrs_ne_idx _ _ hne, hrPA]
        · rw [RAMState.setArr_arrs_ne_idx _ _ hne,
            RAMState.setArr_arrs_ne_arr _ (by decide : arrColV ≠ arrColK), hrPA]⟩

/-- Exact distributional representation of `collisionTestProg n` when `regTestAcc = 1`:
the output is a deterministic function `F : (Fin m → Fin n) → RAMState × ℕ × ℕ` of `m` i.i.d.
uniform codes `xs`, with `regTestAcc = 1 ↔ ¬ HasCollisionSample (evalPsiFn op sBase) xs`. -/
theorem collisionTestProg_eval_acc1 {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (sBase s : RAMState) (hSt : SublinearTrialState n sBase s) (h1 : s.regs regTestAcc = 1) :
    let m := birthdaySamples n
    ∃ F : (Fin m → Fin n) → RAMState × ℕ × ℕ,
      fsEval ((collisionTestProg n).compileFS n s) op =
        (Probability.PMF.uniformOfFintype (Fin m → Fin n)).map F ∧
      ∀ xs : Fin m → Fin n,
        let st := (F xs).1
        (st.regs regTestAcc = 0 ∨ st.regs regTestAcc = 1) ∧
        (st.regs regTestAcc = 1 ↔ ¬ HasCollisionSample (evalPsiFn op sBase) xs) ∧
        SublinearTrialState n sBase st := by
  set m := birthdaySamples n
  let stepStmt : RAMStmt :=
    .seq (collisionSampleBody n) (.assign regColI (.add (.reg regColI) (.const 1)))
  have hloop : ∀ (rem i : ℕ) (u : RAMState),
      i + rem = m → u.regs regColI = i → u.regs regColLim = m →
      u.regs regTestAcc = 1 → SublinearTrialState n sBase u →
      ∃ G : (Fin rem → Fin n) → RAMState × ℕ × ℕ,
        fsEval (RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
          (.lt (.reg regColI) (.reg regColLim)) rem u) op =
          (Probability.PMF.uniformOfFintype (Fin rem → Fin n)).map G ∧
        ∀ tail : Fin rem → Fin n,
          let st := (G tail).1
          st.regs regTestAcc = 1 ∧
          SublinearTrialState n sBase st ∧
          (∀ j < i, st.arrs arrColK j = u.arrs arrColK j ∧ st.arrs arrColV j = u.arrs arrColV j) ∧
          (∀ k : Fin rem,
            st.arrs arrColK (i + k.val) = (evalPsiFn op sBase (tail k)).val ∧
            st.arrs arrColV (i + k.val) = (tail k).val) := by
    intro rem
    induction rem with
    | zero =>
      intro i u _ _ _ hu1 huSt
      refine ⟨fun _ => (u, 1, 0), ?_, ?_⟩
      · rw [RAMStmt.compileLoop_zero, fsEval_pure]
        ext r; rw [PMF.map_apply, tsum_fintype, PMF.pure_apply, Fintype.sum_unique]
        by_cases hr : r = (u, 1, 0)
        · simp [hr, Probability.PMF.uniformOfFintype_apply]
        · simp [hr]
      · intro _
        exact ⟨hu1, huSt, fun _ _ => ⟨rfl, rfl⟩, fun k => Fin.elim0 k⟩
    | succ rem ih =>
      intro i u hsum hI hLim hu1 huSt
      have hilt : i < m := by omega
      have hcond : (RAMExpr.lt (.reg regColI) (.reg regColLim)).eval u ≠ 0 := by
        simp [hI, hLim, hilt]
      obtain ⟨step, hStepEq, hStepSpec⟩ := collisionSampleBody_eval op sBase u i hI huSt
      have hrec : ∀ c : Fin n,
          let u' := (step c).1.setReg regColI (i + 1)
          ∃ G : (Fin rem → Fin n) → RAMState × ℕ × ℕ,
            fsEval (RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
              (.lt (.reg regColI) (.reg regColLim)) rem u') op =
              (Probability.PMF.uniformOfFintype (Fin rem → Fin n)).map G ∧
            ∀ tail : Fin rem → Fin n,
              let st := (G tail).1
              st.regs regTestAcc = 1 ∧
              SublinearTrialState n sBase st ∧
              (∀ j < i + 1,
                st.arrs arrColK j = u'.arrs arrColK j ∧ st.arrs arrColV j = u'.arrs arrColV j) ∧
              (∀ k : Fin rem,
                st.arrs arrColK (i + 1 + k.val) = (evalPsiFn op sBase (tail k)).val ∧
                st.arrs arrColV (i + 1 + k.val) = (tail k).val) := by
        intro c
        have hs := hStepSpec c
        exact ih (i + 1) ((step c).1.setReg regColI (i + 1)) (by omega)
          (by simp) (by simp [hs.2.1, hLim])
          (by simp [hs.2.2.1, hu1])
          ⟨by simp [hs.2.2.2.1.regT_eq],
           by simp [hs.2.2.2.1.regTestId_eq],
           by simp [hs.2.2.2.1.arrK_eq], by simp [hs.2.2.2.1.arrL_eq],
           by simp [hs.2.2.2.1.arrGen_eq]⟩
      choose G hGEq hGSpec using hrec
      let Gfull : (Fin (rem + 1) → Fin n) → RAMState × ℕ × ℕ := fun xs =>
        let r2 := G (xs 0) (Fin.tail xs)
        (r2.1, 3 + ((step (xs 0)).2.1 + 4) + r2.2.1, (step (xs 0)).2.2 + r2.2.2)
      refine ⟨Gfull, ?_, ?_⟩
      · have hcost3 : (RAMExpr.lt (.reg regColI) (.reg regColLim)).cost = 3 := rfl
        have hsucc : RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
            (.lt (.reg regColI) (.reg regColLim)) (rem + 1) u =
            (stepStmt.compileFS n u >>= fun (s₁, c₁, q₁) =>
              RAMStmt.compileLoop (fun st => stepStmt.compileFS n st)
                (.lt (.reg regColI) (.reg regColLim)) rem s₁ >>= fun (s₂, c₂, q₂) =>
                pure (s₂, 3 + c₁ + c₂, q₁ + q₂)) := by
          rw [RAMStmt.compileLoop_succ, hcost3]; split_ifs; rfl
        have hstStep : fsEval (stepStmt.compileFS n u) op =
            (Probability.PMF.uniformOfFintype (Fin n)).map fun c =>
              ((step c).1.setReg regColI (i + 1), (step c).2.1 + 4, (step c).2.2) := by
          dsimp only [stepStmt]
          rw [RAMStmt.compileFS_seq, fsEval_bind, hStepEq, PMF.bind_map, PMF.map]
          congr 1; funext c
          dsimp only [Function.comp_apply]
          rw [fsEval_bind, RAMStmt.compileFS_assign, fsEval_pure, PMF.pure_bind, fsEval_pure]
          simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.cost_const,
            RAMExpr.cost_reg, RAMExpr.cost_add, (hStepSpec c).1, add_zero]
        rw [hsucc, fsEval_bind, hstStep, PMF.bind_map, ← uniformOfFintype_pi_succ, PMF.map_bind]
        congr 1; funext c
        dsimp only [Function.comp_apply]
        rw [fsEval_bind, hGEq c, PMF.bind_map, PMF.map_comp, PMF.map]
        congr 1; funext tail
        dsimp only [Function.comp_apply, Gfull]
        rw [fsEval_pure]; simp only [Fin.cons_zero, Fin.tail_cons]
      · intro xs
        have hs := hStepSpec (xs 0)
        have hgs := hGSpec (xs 0) (Fin.tail xs)
        dsimp only [Gfull]
        refine ⟨hgs.1, hgs.2.1, fun j hj => ?_, fun k => ?_⟩
        · have h1 := hgs.2.2.1 j (by omega)
          simp only [RAMState.setReg_arrs] at h1
          exact ⟨h1.1.trans (hs.2.2.2.2.2.2 j hj).1, h1.2.trans (hs.2.2.2.2.2.2 j hj).2⟩
        · refine Fin.cases ?_ ?_ k
          · have h1 := hgs.2.2.1 i (Nat.lt_succ_self i)
            simp only [RAMState.setReg_arrs, Fin.val_zero, add_zero] at h1 ⊢
            exact ⟨h1.1.trans hs.2.2.2.2.1, h1.2.trans hs.2.2.2.2.2.1⟩
          · intro k'
            have h1 := hgs.2.2.2 k'
            have hidx : i + k'.succ.val = i + 1 + k'.val := by simp [Fin.val_succ]; omega
            rw [hidx]; exact h1
  set sInit := (s.setReg regColLim m).setReg regColI 0
  have hMain := hloop m 0 sInit (Nat.zero_add m) (by simp [sInit])
    (by simp [sInit])
    (by simp [sInit, h1])
    ⟨by simp [sInit, hSt.regT_eq],
     by simp [sInit, hSt.regTestId_eq],
     by simp [sInit, hSt.arrK_eq], by simp [sInit, hSt.arrL_eq], by simp [sInit, hSt.arrGen_eq]⟩
  obtain ⟨G, hGEq, hGSpec⟩ := hMain
  let F : (Fin m → Fin n) → RAMState × ℕ × ℕ := fun xs =>
    let r1 := G xs
    let r2 := (collisionSortCheckProg n).execPure r1.1
    (r2.1, 1 + (2 + (2 + (1 + r1.2.1)) + r2.2), r1.2.2)
  refine ⟨F, ?_, ?_⟩
  · have hc : (RAMExpr.reg regTestAcc).eval s ≠ 0 := by simp [h1]
    rw [collisionTestProg, RAMStmt.compileFS_ite]
    split_ifs
    simp only [ramSeq_cons_cons, ramSeq_singleton, collisionSampleLoopProg, forUpProg_eq]
    rw [fsEval_bind, RAMStmt.compileFS_seq, fsEval_bind,
      RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_assign, fsEval_pure, PMF.pure_bind,
      fsEval_bind, RAMStmt.compileFS_seq, fsEval_bind, RAMStmt.compileFS_assign, fsEval_pure,
      PMF.pure_bind, fsEval_bind, RAMStmt.compileFS_whileBound, fsEval_bind]
    have hLim : (RAMExpr.reg regColLim).eval sInit = m := by
      simp [sInit]
    simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.cost_const, RAMExpr.cost_reg] at hLim ⊢
    rw [hLim, hGEq, PMF.bind_map, PMF.bind_bind, PMF.bind_bind, PMF.bind_bind, PMF.bind_bind,
      PMF.map]
    congr 1; funext xs
    dsimp only [Function.comp_apply, F]
    rw [fsEval_pure, PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure, PMF.pure_bind,
      fsEval_bind, RAMStmt.compileFS_pure (collisionSortCheckProg_isPure n), fsEval_pure,
      PMF.pure_bind, fsEval_pure, PMF.pure_bind, fsEval_pure]
    simp only [zero_add, add_zero]
  · intro xs
    have hgs := hGSpec xs
    have hS := collisionSortCheckProg_spec n (G xs).1 hgs.1
    dsimp only [F]
    refine ⟨hS.1, hS.2.1.trans ?_,
      ⟨hS.2.2.1.regT_eq.trans hgs.2.1.regT_eq,
       hS.2.2.1.regTestId_eq.trans hgs.2.1.regTestId_eq,
       hS.2.2.1.arrK_eq.trans hgs.2.1.arrK_eq,
       hS.2.2.1.arrL_eq.trans hgs.2.1.arrL_eq,
       hS.2.2.1.arrGen_eq.trans hgs.2.1.arrGen_eq⟩⟩
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, hv, hk⟩
      have hA := hgs.2.2.2 ⟨a, ha⟩
      have hB := hgs.2.2.2 ⟨b, hb⟩
      simp only [Nat.zero_add] at hA hB
      refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_, ?_⟩
      · intro heq; exact hv (hA.2.trans ((congrArg Fin.val heq).trans hB.2.symm))
      · exact Fin.ext (hA.1.symm.trans (hk.trans hB.1))
    · rintro ⟨a, b, hne, hkeq⟩
      have hA := hgs.2.2.2 a
      have hB := hgs.2.2.2 b
      simp only [Nat.zero_add] at hA hB
      exact ⟨a.val, a.isLt, b.val, b.isLt,
        fun h => hne (Fin.ext (hA.2.symm.trans (h.trans hB.2))),
        hA.1.trans ((congrArg Fin.val hkeq).trans hB.1.symm)⟩

/-- If `evalPsiFn op sBase` is injective, `collisionTestProg n` preserves `regTestAcc = 1` and
`SublinearTrialState` with probability `1`. -/
theorem collisionTestProg_prob_inj {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (sBase s : RAMState) (hSt : SublinearTrialState n sBase s) (h1 : s.regs regTestAcc = 1)
    (hinj : Function.Injective (evalPsiFn op sBase)) :
    (fsEval ((collisionTestProg n).compileFS n s) op).toOuterMeasure
      {r | r.1.regs regTestAcc = 1 ∧ SublinearTrialState n sBase r.1} = 1 := by
  obtain ⟨F, hFEq, hFSpec⟩ := collisionTestProg_eval_acc1 op sBase s hSt h1
  rw [hFEq, PMF.toOuterMeasure_map_apply]
  have hAll : ∀ xs : Fin (birthdaySamples n) → Fin n,
      xs ∈ F ⁻¹' {r | r.1.regs regTestAcc = 1 ∧ SublinearTrialState n sBase r.1} := by
    intro xs
    have hs := hFSpec xs
    refine ⟨hs.2.1.mpr ?_, hs.2.2⟩
    rintro ⟨j, k, hne, heq⟩
    exact hne (hinj heq)
  have hUniv : F ⁻¹' {r | r.1.regs regTestAcc = 1 ∧ SublinearTrialState n sBase r.1} = Set.univ :=
    Set.eq_univ_iff_forall.mpr hAll
  rw [hUniv, PMF.toOuterMeasure_apply]
  simp only [Set.indicator_univ]
  exact PMF.tsum_coe _

/-- If `|nonUniqueImageSet (evalPsiFn op sBase)| ≥ n / 8`, `collisionTestProg n` keeps
`regTestAcc ≠ 0` with probability at most `1 / 6` (by `Lemma \ref{KscK}`,
`birthday_collision_prob_ge`). -/
theorem collisionTestProg_prob_nonUnique {n : ℕ} [NeZero n] (op : Fin n → Fin n → Fin n)
    (sBase s : RAMState) (hSt : SublinearTrialState n sBase s) (h1 : s.regs regTestAcc = 1)
    (hnonuniq : (n : ℝ) / 8 ≤ ((nonUniqueImageSet (evalPsiFn op sBase)).card : ℝ)) :
    (fsEval ((collisionTestProg n).compileFS n s) op).toOuterMeasure
      {r | r.1.regs regTestAcc ≠ 0} ≤ (1 / 6 : ENNReal) := by
  set m := birthdaySamples n
  obtain ⟨F, hFEq, hFSpec⟩ := collisionTestProg_eval_acc1 op sBase s hSt h1
  rw [hFEq, PMF.toOuterMeasure_map_apply]
  have hSub : F ⁻¹' {r | r.1.regs regTestAcc ≠ 0} ⊆
      {xs : Fin m → Fin n | ¬ HasCollisionSample (evalPsiFn op sBase) xs} := by
    intro xs hxs
    have hs := hFSpec xs
    rcases hs.1 with h0 | h1'
    · exact absurd h0 hxs
    · exact hs.2.1.mp h1'
  have hMeasLe := MeasureTheory.measure_mono
    (μ := (Probability.PMF.uniformOfFintype (Fin m → Fin n)).toOuterMeasure) hSub
  refine hMeasLe.trans ?_
  rw [PMF.toOuterMeasure_apply_fintype]
  set noCol := Finset.univ.filter fun xs : Fin m → Fin n =>
    ¬ HasCollisionSample (evalPsiFn op sBase) xs
  set hasCol := Finset.univ.filter fun xs : Fin m → Fin n =>
    HasCollisionSample (evalPsiFn op sBase) xs
  have hSum : ∑ xs : Fin m → Fin n,
      ({xs : Fin m → Fin n | ¬ HasCollisionSample (evalPsiFn op sBase) xs}).indicator
        (Probability.PMF.uniformOfFintype (Fin m → Fin n)) xs =
      (noCol.card : ENNReal) / ((n : ENNReal) ^ m) := by
    have hEq : ∀ xs : Fin m → Fin n,
        ({xs : Fin m → Fin n | ¬ HasCollisionSample (evalPsiFn op sBase) xs}).indicator
          (Probability.PMF.uniformOfFintype (Fin m → Fin n)) xs =
        if ¬ HasCollisionSample (evalPsiFn op sBase) xs then ((n : ENNReal) ^ m)⁻¹ else 0 := by
      intro xs
      by_cases h : HasCollisionSample (evalPsiFn op sBase) xs
      · simp [h]
      · rw [Set.indicator_of_mem h, Probability.PMF.uniformOfFintype_apply,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        simp only [h, not_false_eq_true, ↓reduceIte]; push_cast; rfl
    rw [Finset.sum_congr rfl fun xs _ => hEq xs, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hSum]
  have hColGe := birthday_collision_prob_ge (evalPsiFn op sBase)
    (by simpa only [Fintype.card_fin] using hnonuniq)
    (by simpa only [Fintype.card_fin] using NeZero.pos n)
  simp only [Fintype.card_fin] at hColGe
  have hColGe' : (5 / 6 : ℝ) * ((n : ℝ) ^ m) ≤ (hasCol.card : ℝ) := by
    have hM : birthdaySamples (Fintype.card (Fin n)) = m :=
      congrArg birthdaySamples (Fintype.card_fin n)
    have hCardEq : (Finset.univ.filter fun xs :
        Fin (birthdaySamples (Fintype.card (Fin n))) → Fin n =>
        HasCollisionSample (evalPsiFn op sBase) xs).card = hasCol.card := by
      let eqv : (Fin (birthdaySamples (Fintype.card (Fin n))) → Fin n) ≃ (Fin m → Fin n) :=
        Equiv.arrowCongr (finCongr hM) (Equiv.refl _)
      refine Finset.card_bij (fun xs _ => eqv xs) ?_ ?_ ?_
      · intro xs hxs
        simp only [hasCol, Finset.mem_filter, Finset.mem_univ, true_and] at hxs ⊢
        rcases hxs with ⟨j, k, hne, hk⟩
        refine ⟨finCongr hM j, finCongr hM k, ?_, ?_⟩
        · simpa only [eqv, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
            Equiv.symm_apply_apply] using hne
        · simpa only [eqv, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
            Equiv.symm_apply_apply] using hk
      · intro _ _ _ _ h; exact eqv.injective h
      · intro ys hys
        simp only [hasCol, Finset.mem_filter, Finset.mem_univ, true_and] at hys
        refine ⟨eqv.symm ys, ?_, eqv.apply_symm_apply ys⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hys with ⟨j, k, hne, hk⟩
        refine ⟨(finCongr hM).symm j, (finCongr hM).symm k, ?_, ?_⟩
        · simpa only [eqv, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Function.comp_apply,
            Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using hne
        · simpa only [eqv, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Function.comp_apply,
            Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using hk
    rw [← hCardEq]; exact hColGe
  have hPart : hasCol.card + noCol.card = n ^ m := by
    have hdisj : Disjoint hasCol noCol := by
      rw [Finset.disjoint_left]; intro xs h1' h2'
      exact (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1').2
    have hunion : hasCol ∪ noCol = Finset.univ := by
      ext xs; simp only [hasCol, noCol, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hNoCol6 : 6 * noCol.card ≤ n ^ m := by
    have hR : (6 * noCol.card : ℝ) ≤ (n ^ m : ℝ) := by
      have hPartR : (hasCol.card : ℝ) + (noCol.card : ℝ) = (n : ℝ) ^ m := by exact_mod_cast hPart
      linarith [hColGe']
    exact_mod_cast hR
  have hNmNe0 : ((n : ENNReal) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hNmTop : ((n : ENNReal) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
  rw [ENNReal.div_le_iff_le_mul (Or.inl hNmNe0) (Or.inl hNmTop)]
  have h6 : (6 : ENNReal) * (noCol.card : ENNReal) ≤ (n : ENNReal) ^ m := by exact_mod_cast hNoCol6
  have h6ne0 : (6 : ENNReal) ≠ 0 := by norm_num
  have h6top : (6 : ENNReal) ≠ ⊤ := by norm_num
  calc (noCol.card : ENNReal) = (1 / 6 : ENNReal) * ((6 : ENNReal) * (noCol.card : ENNReal)) := by
        rw [one_div, ← mul_assoc, ENNReal.inv_mul_cancel h6ne0 h6top, one_mul]
    _ ≤ (1 / 6 : ENNReal) * (n : ENNReal) ^ m := by gcongr

end Papers.arxiv_2606_23162
