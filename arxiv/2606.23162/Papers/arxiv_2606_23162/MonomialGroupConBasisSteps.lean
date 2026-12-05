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

public import Papers.arxiv_2606_23162.MonomialGroup
public import Papers.arxiv_2606_23162.MonomialGroupSNF
public import Papers.arxiv_2606_23162.MonomialGroupStruct
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.MonomialGroupConBasisOps
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure Oracle RAM Subroutines for Modular Smith Normal Form

Implements the intermediate pure `RAMStmt` building blocks used by `conBasisProg`
(`Lemma \ref{ConBasis}`, `main.tex:197-199`): diagonal GCD (`snfGcdDiagProg`), bounded row and
column Euclid loops (`snfEuclidRowProg`, `snfEuclidColProg`), and lexicographic submatrix search
(`findSubmatrixProg`), together with lightweight `SNFMatLt` entry-bound preservation lemmas.

## Main definitions

* `SNFMatLt`: entrywise `< ∏ K` bound sufficient for modular RAM arithmetic.
* `snfGcdDiagProg`, `snfEuclidRowProg`, `snfEuclidColProg`, `findSubmatrixProg`.

## Main results

* `snfGcdDiagProg_spec`, `snfEuclidRowProg_spec`, `snfEuclidColProg_spec`,
  `findSubmatrixProg_spec`.
-/

public section

namespace Papers.arxiv_2606_23162

/-! ### Private `execPure` Equation Lemmas & Register Constants -/

private theorem execPure_skip (s : RAMState) :
    RAMStmt.execPure s .skip = (s, 1) := rfl

private theorem execPure_assign (s : RAMState) (r : ℕ) (e : RAMExpr) :
    RAMStmt.execPure s (.assign r e) = (s.setReg r (e.eval s), 1 + e.cost) := rfl

private theorem execPure_store (s : RAMState) (a : ℕ) (idx val : RAMExpr) :
    RAMStmt.execPure s (.store a idx val) =
      (s.setArr a (idx.eval s) (val.eval s), 1 + idx.cost + val.cost) := rfl

private theorem execPure_seq (s : RAMState) (p q : RAMStmt) :
    RAMStmt.execPure s (.seq p q) =
      let (s₁, c₁) := p.execPure s
      let (s₂, c₂) := q.execPure s₁
      (s₂, c₁ + c₂) := rfl

private theorem execPure_ite (s : RAMState) (cond : RAMExpr) (tBranch fBranch : RAMStmt) :
    RAMStmt.execPure s (.ite cond tBranch fBranch) =
      if cond.eval s ≠ 0 then
        let (s₁, c₁) := tBranch.execPure s
        (s₁, cond.cost + c₁)
      else
        let (s₁, c₁) := fBranch.execPure s
        (s₁, cond.cost + c₁) := rfl

/-- Pivot register passed to `snfEuclidRowProg` / `snfEuclidColProg`. -/
abbrev regEP : ℕ := 25
/-- Secondary row/column register passed to `snfEuclidRowProg` / `snfEuclidColProg`. -/
abbrev regER : ℕ := 26
/-- Loop index register for `snfEuclidRowProg` / `snfEuclidColProg`. -/
abbrev regEIdx : ℕ := 27
/-- Loop limit register for `snfEuclidRowProg` / `snfEuclidColProg`. -/
abbrev regELim : ℕ := 28
/-- Outer pivot index register `p` in `conBasisProg`. -/
abbrev regP : ℕ := 30
/-- Outer pivot loop limit register in `conBasisProg`. -/
abbrev regPLim : ℕ := 31
/-- Boolean found flag register for `findSubmatrixProg`. -/
abbrev regFound : ℕ := 32
/-- Witness row register for `findSubmatrixProg`. -/
abbrev regFR : ℕ := 33
/-- Witness column register for `findSubmatrixProg`. -/
abbrev regFC : ℕ := 34
/-- Row scan index register for `findSubmatrixProg`. -/
abbrev regScanR : ℕ := 35
/-- Row scan limit register for `findSubmatrixProg`. -/
abbrev regScanRLim : ℕ := 36
/-- Column scan index register for `findSubmatrixProg`. -/
abbrev regScanC : ℕ := 37
/-- Column scan limit register for `findSubmatrixProg`. -/
abbrev regScanCLim : ℕ := 38
/-- Saved diagonal pivot value register for `snfPivotPhaseProg`. -/
abbrev regOldPP : ℕ := 39
/-- Phase loop index register in `conBasisProg`. -/
abbrev regPhaseIdx : ℕ := 40
/-- Phase loop limit register in `conBasisProg`. -/
abbrev regPhaseLim : ℕ := 41
/-- Sweep loop index register for `clearColBelowProg` / `clearRowRightProg`. -/
abbrev regSweepIdx : ℕ := 42
/-- Sweep loop limit register for `clearColBelowProg` / `clearRowRightProg`. -/
abbrev regSweepLim : ℕ := 43

/-! ### Lightweight Entrywise Matrix Bound `SNFMatLt` -/

/-- Lightweight invariant asserting all entries of `st.mat` are strictly less than `∏ K`. -/
@[expose]
def SNFMatLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (st : SNFState K L hK) : Prop :=
  ∀ r c : Fin t, st.mat r c < ∏ i : Fin t, K i

/-- `initSNF` satisfies `SNFMatLt`. -/
theorem initSNF_matLt {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ) (hK : ∀ i, 0 < K i) :
    SNFMatLt (initSNF K L hK) := (initSNF_inv K L hK).1

/-- `swapRows` preserves `SNFMatLt`. -/
theorem swapRows_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (swapRows r₁ r₂ st) := fun r c => hlt (Equiv.swap r₁ r₂ r) c

/-- `swapCols` preserves `SNFMatLt`. -/
theorem swapCols_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (c₁ c₂ : Fin t) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (swapCols c₁ c₂ st) := fun r c => hlt r (Equiv.swap c₁ c₂ c)

/-- `subRowMod` preserves `SNFMatLt`. -/
theorem subRowMod_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) (q : ℕ) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (subRowMod r₁ r₂ q st) := fun r c => by
  simp only [subRowMod_mat]; split_ifs
  · exact subMod_lt (prod_K_pos K hK) _ _
  · exact hlt r c

/-- `addRowMod` preserves `SNFMatLt`. -/
theorem addRowMod_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (r₁ r₂ : Fin t) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (addRowMod r₁ r₂ st) := fun r c => by
  simp only [addRowMod_mat]; split_ifs
  · exact Nat.mod_lt _ (prod_K_pos K hK)
  · exact hlt r c

/-- `subColMod` preserves `SNFMatLt`. -/
theorem subColMod_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (c₁ c₂ : Fin t) (q : ℕ) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (subColMod c₁ c₂ q st) := fun r c => by
  simp only [subColMod_mat]; split_ifs
  · exact subMod_lt (prod_K_pos K hK) _ _
  · exact hlt r c

/-- `gcdDiag` preserves `SNFMatLt`. -/
theorem gcdDiag_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (gcdDiag p st) := fun r c => by
  simp only [gcdDiag_mat]; split_ifs
  · exact Nat.mod_lt _ (prod_K_pos K hK)
  · exact hlt r c

/-- `euclidRowLoop` preserves `SNFMatLt`. -/
theorem euclidRowLoop_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p r : Fin t) (fuel : ℕ) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (euclidRowLoop p r fuel st) := by
  induction fuel generalizing st with
  | zero => exact hlt
  | succ fuel ih =>
    simp only [euclidRowLoop_succ]; split_ifs
    · exact hlt
    · exact swapRows_matLt p r hlt
    · exact subRowMod_matLt r p _ hlt
    · exact ih (swapRows_matLt p r (subRowMod_matLt r p _ hlt))

/-- `euclidColLoop` preserves `SNFMatLt`. -/
theorem euclidColLoop_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p c : Fin t) (fuel : ℕ) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (euclidColLoop p c fuel st) := by
  induction fuel generalizing st with
  | zero => exact hlt
  | succ fuel ih =>
    simp only [euclidColLoop_succ]; split_ifs
    · exact hlt
    · exact swapCols_matLt p c hlt
    · exact subColMod_matLt c p _ hlt
    · exact ih (swapCols_matLt p c (subColMod_matLt c p _ hlt))

/-- `clearColBelow` preserves `SNFMatLt`. -/
theorem clearColBelow_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (efuel : ℕ) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (clearColBelow p efuel st) := by
  rw [clearColBelow_eq]
  suffices ∀ (l : List (Fin t)) (acc : SNFState K L hK), SNFMatLt acc →
      SNFMatLt (l.foldl (fun a r => if p.val < r.val then euclidRowLoop p r efuel a else a) acc)
    from this (List.finRange t) st hlt
  intro l; induction l with
  | nil => intro acc ha; exact ha
  | cons r tl ih =>
    intro acc ha; dsimp only [List.foldl_cons]; split_ifs
    · exact ih _ (euclidRowLoop_matLt p r efuel ha)
    · exact ih acc ha

/-- `clearRowRight` preserves `SNFMatLt`. -/
theorem clearRowRight_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (efuel : ℕ) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (clearRowRight p efuel st) := by
  rw [clearRowRight_eq]
  suffices ∀ (l : List (Fin t)) (acc : SNFState K L hK), SNFMatLt acc →
      SNFMatLt (l.foldl (fun a c => if p.val < c.val then euclidColLoop p c efuel a else a) acc)
    from this (List.finRange t) st hlt
  intro l; induction l with
  | nil => intro acc ha; exact ha
  | cons c tl ih =>
    intro acc ha; dsimp only [List.foldl_cons]; split_ifs
    · exact ih _ (euclidColLoop_matLt p c efuel ha)
    · exact ih acc ha

/-- `snfPivotPhase` preserves `SNFMatLt`. -/
theorem snfPivotPhase_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (efuel : ℕ) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (snfPivotPhase p efuel st) := by
  rw [snfPivotPhase_eq]; dsimp only
  by_cases h0 : st.mat p p = 0
  · simp only [h0, ↓reduceIte]
    cases findSubmatrix p (fun r c => decide (st.mat r c ≠ 0)) with
    | none => exact hlt
    | some rc => exact swapCols_matLt p rc.2 (swapRows_matLt p rc.1 hlt)
  · simp only [h0, ↓reduceIte]
    have h1 := clearColBelow_matLt p efuel hlt
    have h2 := clearRowRight_matLt p efuel h1
    split_ifs
    · exact h2
    · exact gcdDiag_matLt p h2
    · have h3 := gcdDiag_matLt p h2
      cases findSubmatrix p _ with
      | none => exact h3
      | some rc => exact euclidColLoop_matLt p rc.2 efuel (addRowMod_matLt p rc.1 h3)

/-- `snfPivotLoop` preserves `SNFMatLt`. -/
theorem snfPivotLoop_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p : Fin t) (efuel fuel : ℕ) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (snfPivotLoop p efuel fuel st) := by
  induction fuel generalizing st with
  | zero => exact hlt
  | succ fuel ih => exact ih (snfPivotPhase_matLt p efuel hlt)

private theorem mat_idx_inj' {t : ℕ} (r₁ c₁ r₂ c₂ : Fin t)
    (h : r₁.val * t + c₁.val = r₂.val * t + c₂.val) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hc₁ := c₁.isLt; have hc₂ := c₂.isLt
  have hq : r₁.val = r₂.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : r₁.val * t + c₁.val < (r₁.val + 1) * t := by rw [add_mul, one_mul]; omega
      have : (r₁.val + 1) * t ≤ r₂.val * t := Nat.mul_le_mul_right t (by omega)
      omega
    · have : r₂.val * t + c₂.val < (r₂.val + 1) * t := by rw [add_mul, one_mul]; omega
      have : (r₂.val + 1) * t ≤ r₁.val * t := Nat.mul_le_mul_right t (by omega)
      omega
  exact ⟨Fin.ext hq, Fin.ext (by rw [hq] at h; omega)⟩

/-! ### Diagonal GCD Modulo `N` (`snfGcdDiagProg`) -/

private def gcdStep (ab : ℕ × ℕ) : ℕ × ℕ :=
  if 0 < ab.2 then (ab.2, ab.1 % ab.2) else ab

private theorem gcdStep_gcd (ab : ℕ × ℕ) :
    Nat.gcd (gcdStep ab).1 (gcdStep ab).2 = Nat.gcd ab.1 ab.2 := by
  unfold gcdStep; split_ifs with hb
  · dsimp only
    rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
  · rfl

private theorem gcdStep_iter_gcd (n : ℕ) (ab : ℕ × ℕ) :
    Nat.gcd (gcdStep^[n] ab).1 (gcdStep^[n] ab).2 = Nat.gcd ab.1 ab.2 := by
  induction n generalizing ab with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, gcdStep_gcd]

private theorem gcdStep_iter_zero (n a : ℕ) : gcdStep^[n] (a, 0) = (a, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, gcdStep]; simpa using ih

private theorem gcdStep_terminates :
    ∀ (m a b : ℕ), a < 2 ^ m → b < 2 ^ m → (gcdStep^[3 * m + 2] (a, b)).2 = 0 := by
  intro m
  induction m with
  | zero =>
    intro a b _ hb
    have hb0 : b = 0 := by simp at hb; omega
    rw [hb0, gcdStep_iter_zero]
  | succ m ih =>
    intro a b ha hb
    by_cases hb0 : b = 0
    · rw [hb0, gcdStep_iter_zero]
    · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
      have h1 : gcdStep (a, b) = (b, a % b) := by simp [gcdStep, hbpos]
      by_cases hr0 : a % b = 0
      · rw [show 3 * (m + 1) + 2 = (3 * m + 4) + 1 by omega, Function.iterate_succ_apply, h1, hr0,
          gcdStep_iter_zero]
      · have hrpos : 0 < a % b := Nat.pos_of_ne_zero hr0
        have hrlt : a % b < b := Nat.mod_lt a hbpos
        have h2 : gcdStep (b, a % b) = (a % b, b % (a % b)) := by simp [gcdStep, hrpos]
        have hstep3 : gcdStep^[3] (a, b) = gcdStep (a % b, b % (a % b)) := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, Function.iterate_succ_apply,
            show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply, Function.iterate_one, h1, h2]
        by_cases hlt1 : a % b < 2 ^ m
        · have hlt2 : b % (a % b) < 2 ^ m := lt_trans (Nat.mod_lt b hrpos) hlt1
          rw [show 3 * (m + 1) + 2 = (3 * m + 2) + 3 by omega,
            Function.iterate_add_apply, hstep3]
          by_cases hr2 : b % (a % b) = 0
          · rw [hr2]; simp [gcdStep, gcdStep_iter_zero]
          · have hlt3 : (a % b) % (b % (a % b)) < 2 ^ m :=
              lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hr2)) hlt2
            have h3 : gcdStep (a % b, b % (a % b)) =
                (b % (a % b), (a % b) % (b % (a % b))) := by
              simp [gcdStep, Nat.pos_of_ne_zero hr2]
            rw [h3]; exact ih _ _ hlt2 hlt3
        · have hsub : b % (a % b) < 2 ^ m := by
            have h2m : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
            have hdiv : b / (a % b) = 1 := by
              have hge1 : 1 ≤ b / (a % b) := Nat.div_pos (le_of_lt hrlt) hrpos
              have hlt2 : b / (a % b) < 2 := Nat.div_lt_of_lt_mul (by omega)
              omega
            have hdm := Nat.div_add_mod b (a % b)
            rw [hdiv, mul_one] at hdm; omega
          rw [show 3 * (m + 1) + 2 = (3 * m + 2) + 3 by omega,
            Function.iterate_add_apply, hstep3]
          by_cases hr2 : b % (a % b) = 0
          · rw [hr2]; simp [gcdStep, gcdStep_iter_zero]
          · have hlt3 : (a % b) % (b % (a % b)) < 2 ^ m :=
              lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hr2)) hsub
            have h3 : gcdStep (a % b, b % (a % b)) =
                (b % (a % b), (a % b) % (b % (a % b))) := by
              simp [gcdStep, Nat.pos_of_ne_zero hr2]
            rw [h3]; exact ih _ _ hsub hlt3

private def gcdBodyProg : RAMStmt :=
  .ite (.lt (.const 0) (.reg 13))
    (ramSeq
      [ .assign 14 (.mod (.reg 12) (.reg 13)),
        .assign 12 (.reg 13),
        .assign 13 (.reg 14) ])
    .skip

/-- Pure `RAMStmt` replacing `arrMat[p, p]` with `gcd(arrMat[p, p], N) % N` (`p = regSNFArg1`). -/
def snfGcdDiagProg : RAMStmt :=
  ramSeq
    [ .assign 12 (.load arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg regSNFArg1))),
      .assign 13 (.reg regN),
      forUpProg 10 11 (.add (.mul (.const 3) (.reg regBits)) (.const 2)) gcdBodyProg,
      .store arrMat (.add (.mul (.reg regSNFArg1) (.reg regT)) (.reg regSNFArg1))
        (.mod (.reg 12) (.reg regN)) ]

/-- `snfGcdDiagProg` is pure. -/
theorem snfGcdDiagProg_isPure : snfGcdDiagProg.IsPure := by
  unfold snfGcdDiagProg gcdBodyProg
  refine ramSeq_isPure fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · exact forUpProg_isPure ⟨ramSeq_isPure fun _ hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> trivial, trivial⟩
  · trivial

/-- Specification of `snfGcdDiagProg`: mirrors `gcdDiag p st` in at most
`70 * (Nat.log 2 N + 2)` RAM steps. -/
theorem snfGcdDiagProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (st : SNFState K L hK) (p : Fin t)
    (hplt : st.mat p p < ∏ i : Fin t, K i) (s₀ : RAMState)
    (hSNF : RAMHasSNF st s₀) (hp : s₀.regs regSNFArg1 = p.val) :
    RAMHasSNF (gcdDiag p st) (snfGcdDiagProg.execPure s₀).1 ∧
    (∀ r, (r < 10 ∨ 15 ≤ r) → (snfGcdDiagProg.execPure s₀).1.regs r = s₀.regs r) ∧
    (∀ a, a ≠ arrMat → (snfGcdDiagProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (snfGcdDiagProg.execPure s₀).2 ≤ 70 * (Nat.log 2 (∏ i : Fin t, K i) + 2) := by
  obtain ⟨⟨ht, hKa, hLa⟩, hN, hB, hmat, hbas⟩ := hSNF
  set N := ∏ i : Fin t, K i
  set k := Nat.log 2 N + 1
  have hNlt : N < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  set s1 := (s₀.setReg 12 (st.mat p p)).setReg 13 N
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    (s.regs 12, s.regs 13) = gcdStep^[m] (st.mat p p, N) ∧
    (∀ r, (r < 10 ∨ 15 ≤ r) → s.regs r = s₀.regs r) ∧
    s.arrs = s₀.arrs
  have hs1_lim :
      RAMExpr.eval s1 (.add (.mul (.const 3) (.reg regBits)) (.const 2)) = 3 * k + 2 := by
    simp [s1, hB, k]
  have hL := forUpProg_spec (by decide : 10 ≠ 11)
    (.add (.mul (.const 3) (.reg regBits)) (.const 2)) gcdBodyProg s1 Inv 13
    ⟨by simp [s1], fun r hr => by
      simp [s1, show r ≠ 10 by omega, show r ≠ 11 by omega, show r ≠ 12 by omega,
        show r ≠ 13 by omega],
     by simp [s1]⟩
    (fun i s _ h10 h11 ⟨hpair, hregs, harrs⟩ => by
      rw [gcdBodyProg, execPure_ite]
      simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
        RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_lt]
      by_cases hb : 0 < s.regs 13
      · simp only [hb, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, ramSeq_cons_cons,
          ramSeq_singleton, execPure_seq, execPure_assign, RAMExpr.eval_reg, RAMExpr.eval_mod,
          RAMExpr.cost_reg, RAMExpr.cost_mod, RAMState.setReg_regs_ne _ (by decide : 13 ≠ 14),
          RAMState.setReg_regs_ne _ (by decide : 14 ≠ 12), RAMState.setReg_regs_same]
        refine ⟨by simp [h10],
          by rw [RAMState.setReg_regs_ne _ (by decide : 11 ≠ 13),
              RAMState.setReg_regs_ne _ (by decide : 11 ≠ 12),
              RAMState.setReg_regs_ne _ (by decide : 11 ≠ 14), h11]; rfl,
          ⟨?_, fun r hr => by
            simp [show r ≠ 10 by omega, show r ≠ 12 by omega, show r ≠ 13 by omega,
              show r ≠ 14 by omega, hregs r hr],
          by simp [harrs]⟩, by omega⟩
        rw [Function.iterate_succ_apply', ← hpair]; simp [gcdStep, hb]
      · simp only [hb, ↓reduceIte, ne_eq, not_true_eq_false, execPure_skip]
        refine ⟨h10, h11, ⟨?_, fun r hr => by simp [show r ≠ 10 by omega, hregs r hr],
          by simp [harrs]⟩, by omega⟩
        rw [Function.iterate_succ_apply', ← hpair]; simp [gcdStep, hb])
  set loop := forUpProg 10 11 (.add (.mul (.const 3) (.reg regBits)) (.const 2)) gcdBodyProg
  set s2 := (loop.execPure s1).1
  have hs2_inv : Inv (3 * k + 2) s2 := by simpa [hs1_lim] using hL.2.2.1
  have hs2_c : (loop.execPure s1).2 ≤ 5 + 6 + (3 * k + 2) * (13 + 7) := by
    simpa [hs1_lim] using hL.2.2.2
  have hterm : (gcdStep^[3 * k + 2] (st.mat p p, N)).2 = 0 :=
    gcdStep_terminates k (st.mat p p) N (lt_trans hplt hNlt) hNlt
  have hs2_12 : s2.regs 12 = Nat.gcd (st.mat p p) N := by
    have hgcd := gcdStep_iter_gcd (3 * k + 2) (st.mat p p, N)
    rw [← hs2_inv.1] at hgcd hterm
    have hs2_13 : s2.regs 13 = 0 := hterm
    rw [hs2_13, Nat.gcd_zero_right] at hgcd
    exact hgcd
  have hs2_p : s2.regs regSNFArg1 = p.val := by
    rw [hs2_inv.2.1 regSNFArg1 (Or.inr (by decide)), hp]
  have hs2_t : s2.regs regT = t := by rw [hs2_inv.2.1 regT (Or.inl (by decide)), ht]
  have hs2_N : s2.regs regN = N := by rw [hs2_inv.2.1 regN (Or.inl (by decide)), hN]
  have hexec : snfGcdDiagProg.execPure s₀ =
      (s2.setArr arrMat (p.val * t + p.val) (Nat.gcd (st.mat p p) N % N),
        7 + (2 + ((loop.execPure s1).2 + 9))) := by
    simp only [snfGcdDiagProg, ramSeq_cons_cons, ramSeq_singleton, execPure_seq, execPure_assign,
      execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul,
      RAMExpr.eval_mod, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul,
      RAMExpr.cost_mod, hp, ht, hmat p p, RAMState.setReg_regs_ne _ (by decide : regN ≠ 12), hN]
    change (s2.setArr arrMat (s2.regs regSNFArg1 * s2.regs regT + s2.regs regSNFArg1)
      (s2.regs 12 % s2.regs regN), _) = _
    rw [hs2_p, hs2_t, hs2_12, hs2_N]
  rw [hexec]
  dsimp only
  refine ⟨⟨⟨by rw [RAMState.setArr_regs, hs2_t],
      fun i => by rw [RAMState.setArr_arrs_ne_arr _ (by decide), hs2_inv.2.2]; exact hKa i,
      fun i j => by rw [RAMState.setArr_arrs_ne_arr _ (by decide), hs2_inv.2.2]; exact hLa i j⟩,
      by rw [RAMState.setArr_regs, hs2_N],
      by rw [RAMState.setArr_regs, hs2_inv.2.1 regBits (Or.inl (by decide)), hB],
      fun r c => by
        by_cases hidx : r.val * t + c.val = p.val * t + p.val
        · obtain ⟨hr_eq, hc_eq⟩ := mat_idx_inj' r c p p hidx
          subst hr_eq; subst hc_eq
          rw [hidx, RAMState.setArr_arrs_same]; simp [gcdDiag_mat, N]
        · rw [RAMState.setArr_arrs_ne_idx _ _ hidx, hs2_inv.2.2, hmat r c]
          have hne : ¬ (r = p ∧ c = p) := fun ⟨hr, hc⟩ => hidx (by rw [hr, hc])
          simp [gcdDiag_mat, hne],
      fun c j => by rw [RAMState.setArr_arrs_ne_arr _ (by decide), hs2_inv.2.2]; exact hbas c j⟩,
    fun r hr => by rw [RAMState.setArr_regs]; exact hs2_inv.2.1 r hr,
    fun a ha => by ext idx; rw [RAMState.setArr_arrs_ne_arr _ ha, hs2_inv.2.2],
    by omega⟩

/-! ### Bounded Euclid Row and Column Loops (`snfEuclidRowProg`, `snfEuclidColProg`) -/

private def euclidRowStep {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p r : Fin t) (st : SNFState K L hK) : SNFState K L hK :=
  if st.mat r p = 0 then st
  else if st.mat p p = 0 then swapRows p r st
  else
    let st₁ := subRowMod r p (st.mat r p / st.mat p p) st
    if st₁.mat r p = 0 then st₁
    else swapRows p r st₁

private theorem euclidRowStep_fixed {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p r : Fin t) (st : SNFState K L hK) (h0 : st.mat r p = 0) :
    ∀ n : ℕ, (euclidRowStep p r)^[n] st = st := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; simpa [euclidRowStep, h0] using ih

private theorem euclidRowLoop_eq_iterate {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {p r : Fin t} (fuel : ℕ) (st : SNFState K L hK) :
    euclidRowLoop p r fuel st = (euclidRowStep p r)^[fuel] st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    simp only [euclidRowLoop_succ, euclidRowStep]
    by_cases hr0 : st.mat r p = 0
    · simp only [hr0, ↓reduceIte]; exact (euclidRowStep_fixed p r st hr0 fuel).symm
    · simp only [hr0, ↓reduceIte]
      by_cases hp0 : st.mat p p = 0
      · simp only [hp0, ↓reduceIte]
        have hswap0 : (swapRows p r st).mat r p = 0 := by simp [swapRows_mat, hp0]
        exact (euclidRowStep_fixed p r (swapRows p r st) hswap0 fuel).symm
      · simp only [hp0, ↓reduceIte]
        set st₁ := subRowMod r p (st.mat r p / st.mat p p) st
        by_cases h1 : st₁.mat r p = 0
        · simp only [h1, ↓reduceIte]; exact (euclidRowStep_fixed p r st₁ h1 fuel).symm
        · simp only [h1, ↓reduceIte]; exact ih (swapRows p r st₁)

private def euclidRowStepProg : RAMStmt :=
  .ite (.load arrMat (.add (.mul (.reg regER) (.reg regT)) (.reg regEP)))
    (.ite (.eq (.load arrMat (.add (.mul (.reg regEP) (.reg regT)) (.reg regEP))) (.const 0))
      (ramSeq [.assign regSNFArg1 (.reg regEP), .assign regSNFArg2 (.reg regER), snfSwapRowsProg])
      (ramSeq
        [ .assign regSNFArg1 (.reg regER),
          .assign regSNFArg2 (.reg regEP),
          .assign regSNFArgQ
            (.div (.load arrMat (.add (.mul (.reg regER) (.reg regT)) (.reg regEP)))
                  (.load arrMat (.add (.mul (.reg regEP) (.reg regT)) (.reg regEP)))),
          snfSubRowModProg,
          .ite (.load arrMat (.add (.mul (.reg regER) (.reg regT)) (.reg regEP)))
            (ramSeq
              [.assign regSNFArg1 (.reg regEP), .assign regSNFArg2 (.reg regER), snfSwapRowsProg])
            .skip ]))
    .skip

/-- Pure `RAMStmt` executing `2 * regBits + 2` row-Euclid steps on `(regEP, regER)`. -/
def snfEuclidRowProg : RAMStmt :=
  forUpProg regEIdx regELim (.add (.mul (.const 2) (.reg regBits)) (.const 2)) euclidRowStepProg

/-- `snfEuclidRowProg` is pure. -/
theorem snfEuclidRowProg_isPure : snfEuclidRowProg.IsPure := by
  unfold snfEuclidRowProg euclidRowStepProg
  refine forUpProg_isPure ⟨⟨ramSeq_isPure fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · trivial
      · trivial
      · exact snfSwapRowsProg_isPure,
    ramSeq_isPure fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · exact snfSubRowModProg_isPure
      · refine ⟨ramSeq_isPure fun _ hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · trivial
          · trivial
          · exact snfSwapRowsProg_isPure, trivial⟩⟩, trivial⟩

private theorem euclidRowStepProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (st : SNFState K L hK) {p r : Fin t} (hne : r ≠ p) (s₀ : RAMState)
    (hSNF : RAMHasSNF st s₀) (hp : s₀.regs regEP = p.val) (hr : s₀.regs regER = r.val) :
    RAMHasSNF (euclidRowStep p r st) (euclidRowStepProg.execPure s₀).1 ∧
    (∀ reg, (reg < 10 ∨ 25 ≤ reg) → (euclidRowStepProg.execPure s₀).1.regs reg = s₀.regs reg) ∧
    (∀ a, a ≠ arrMat → (euclidRowStepProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (euclidRowStepProg.execPure s₀).2 ≤ 100 * (t + 1) := by
  have ht : s₀.regs regT = t := hSNF.1.1
  have hmat := hSNF.2.2.2.1
  rw [euclidRowStepProg, execPure_ite]
  simp only [RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul,
    RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul, ht, hp, hr,
    hmat r p, euclidRowStep]
  by_cases hr0 : st.mat r p = 0
  · simp only [hr0, ne_eq, not_true_eq_false, ↓reduceIte, execPure_skip]
    exact ⟨hSNF, fun _ _ => trivial, fun _ _ => trivial, by omega⟩
  · simp only [hr0, ne_eq, not_false_eq_true, ↓reduceIte, execPure_ite, RAMExpr.eval_const,
      RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul, RAMExpr.eval_eq,
      RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
      RAMExpr.cost_mul, RAMExpr.cost_eq, ht, hp, hmat p p]
    by_cases hp0 : st.mat p p = 0
    · simp only [hp0, ↓reduceIte, one_ne_zero, not_false_eq_true, ramSeq_cons_cons,
        ramSeq_singleton, execPure_seq, execPure_assign, RAMExpr.eval_reg, RAMExpr.cost_reg, hp,
        hr, RAMState.setReg_regs_ne _ (by decide : regER ≠ regSNFArg1)]
      set s1 := (s₀.setReg regSNFArg1 p.val).setReg regSNFArg2 r.val
      have hs1_SNF : RAMHasSNF st s1 :=
        ⟨⟨by simp [s1, ht], fun i => by simp [s1, hSNF.1.2.1 i],
          fun i j => by simp [s1, hSNF.1.2.2 i j]⟩,
         by simp [s1, hSNF.2.1], by simp [s1, hSNF.2.2.1],
         fun i j => by simp [s1, hmat i j], fun i j => by simp [s1, hSNF.2.2.2.2 i j]⟩
      have hsw := snfSwapRowsProg_spec st p r s1 hs1_SNF (by simp [s1]) (by simp [s1])
      refine ⟨hsw.1, fun reg hreg => by
          rw [hsw.2.1 reg (by omega)]; simp [s1, show reg ≠ 20 by omega, show reg ≠ 21 by omega],
        fun a ha => by rw [hsw.2.2.1 a ha]; simp [s1],
        by have := hsw.2.2.2; omega⟩
    · simp only [hp0, ↓reduceIte, not_true_eq_false, ramSeq_cons_cons, ramSeq_singleton,
        execPure_seq, execPure_assign, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
        RAMExpr.eval_mul, RAMExpr.eval_div, RAMExpr.cost_reg, RAMExpr.cost_load,
        RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_div, ht, hp, hr, hmat r p, hmat p p,
        RAMState.setReg_arrs, RAMState.setReg_regs_ne _ (by decide : regEP ≠ regSNFArg1),
        RAMState.setReg_regs_ne _ (by decide : regER ≠ regSNFArg1),
        RAMState.setReg_regs_ne _ (by decide : regT ≠ regSNFArg1),
        RAMState.setReg_regs_ne _ (by decide : regEP ≠ regSNFArg2),
        RAMState.setReg_regs_ne _ (by decide : regER ≠ regSNFArg2),
        RAMState.setReg_regs_ne _ (by decide : regT ≠ regSNFArg2)]
      set q := st.mat r p / st.mat p p
      set s1 := ((s₀.setReg regSNFArg1 r.val).setReg regSNFArg2 p.val).setReg regSNFArgQ q
      have hs1_SNF : RAMHasSNF st s1 :=
        ⟨⟨by simp [s1, ht], fun i => by simp [s1, hSNF.1.2.1 i],
          fun i j => by simp [s1, hSNF.1.2.2 i j]⟩,
         by simp [s1, hSNF.2.1], by simp [s1, hSNF.2.2.1],
         fun i j => by simp [s1, hmat i j], fun i j => by simp [s1, hSNF.2.2.2.2 i j]⟩
      have hsub := snfSubRowModProg_spec st hne q s1 hs1_SNF (by simp [s1]) (by simp [s1])
        (by simp [s1])
      set s2 := (snfSubRowModProg.execPure s1).1
      set st₁ := subRowMod r p q st
      have hs2_t : s2.regs regT = t := hsub.1.1.1
      have hs2_p : s2.regs regEP = p.val := by
        rw [hsub.2.1 regEP (Or.inr (by decide))]; simp [s1, hp]
      have hs2_r : s2.regs regER = r.val := by
        rw [hsub.2.1 regER (Or.inr (by decide))]; simp [s1, hr]
      have hs2_rp : s2.arrs arrMat (r.val * t + p.val) = st₁.mat r p := hsub.1.2.2.2.1 r p
      rw [execPure_ite]
      simp only [RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul,
        RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul, hs2_t, hs2_p,
        hs2_r, hs2_rp]
      by_cases h1 : st₁.mat r p = 0
      · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, execPure_skip]
        refine ⟨hsub.1, fun reg hreg => by
            rw [hsub.2.1 reg (by omega)]; simp [s1, show reg ≠ 20 by omega, show reg ≠ 21 by omega,
              show reg ≠ 22 by omega],
          fun a ha => by rw [hsub.2.2.1 a ha]; simp [s1],
          by have := hsub.2.2.2; omega⟩
      · simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte, execPure_seq, execPure_assign,
          RAMExpr.eval_reg, RAMExpr.cost_reg, hs2_p, hs2_r,
          RAMState.setReg_regs_ne _ (by decide : regER ≠ regSNFArg1)]
        set s3 := (s2.setReg regSNFArg1 p.val).setReg regSNFArg2 r.val
        have hs3_SNF : RAMHasSNF st₁ s3 :=
          ⟨⟨by simp [s3, hs2_t], fun i => by simp [s3, hsub.1.1.2.1 i],
            fun i j => by simp [s3, hsub.1.1.2.2 i j]⟩,
           by simp [s3, hsub.1.2.1], by simp [s3, hsub.1.2.2.1],
           fun i j => by simp [s3, hsub.1.2.2.2.1 i j],
           fun i j => by simp [s3, hsub.1.2.2.2.2 i j]⟩
        have hsw := snfSwapRowsProg_spec st₁ p r s3 hs3_SNF (by simp [s3]) (by simp [s3])
        refine ⟨hsw.1, fun reg hreg => by
            rw [hsw.2.1 reg (by omega)]
            simp only [s3, RAMState.setReg_regs_ne _ (by omega : reg ≠ 21),
              RAMState.setReg_regs_ne _ (by omega : reg ≠ 20)]
            rw [hsub.2.1 reg (by omega)]
            simp [s1, show reg ≠ 20 by omega, show reg ≠ 21 by omega, show reg ≠ 22 by omega],
          fun a ha => by
            rw [hsw.2.2.1 a ha]; simp only [s3, RAMState.setReg_arrs]
            rw [hsub.2.2.1 a ha]; simp [s1],
          by have := hsub.2.2.2; have := hsw.2.2.2; omega⟩

/-- Specification of `snfEuclidRowProg`: mirrors `euclidRowLoop p r (2 * k + 2) st` in at most
`250 * (k + 2) * (t + 1)` RAM steps. -/
theorem snfEuclidRowProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (st : SNFState K L hK) {p r : Fin t} (hne : r ≠ p) (s₀ : RAMState)
    (hSNF : RAMHasSNF st s₀) (hp : s₀.regs regEP = p.val) (hr : s₀.regs regER = r.val) :
    let k := Nat.log 2 (∏ i : Fin t, K i) + 1
    RAMHasSNF (euclidRowLoop p r (2 * k + 2) st) (snfEuclidRowProg.execPure s₀).1 ∧
    (∀ reg, (reg < 10 ∨ 29 ≤ reg) → (snfEuclidRowProg.execPure s₀).1.regs reg = s₀.regs reg) ∧
    (∀ a, a ≠ arrMat → (snfEuclidRowProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (snfEuclidRowProg.execPure s₀).2 ≤ 250 * (k + 2) * (t + 1) := by
  intro k
  have hlim : RAMExpr.eval s₀ (.add (.mul (.const 2) (.reg regBits)) (.const 2)) = 2 * k + 2 := by
    simp [hSNF.2.2.1, k]
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    RAMHasSNF ((euclidRowStep p r)^[m] st) s ∧
    s.regs regEP = p.val ∧ s.regs regER = r.val ∧
    (∀ reg, (reg < 10 ∨ 29 ≤ reg) → s.regs reg = s₀.regs reg) ∧
    (∀ a, a ≠ arrMat → s.arrs a = s₀.arrs a)
  have hL := forUpProg_spec (by decide : regEIdx ≠ regELim)
    (.add (.mul (.const 2) (.reg regBits)) (.const 2)) euclidRowStepProg s₀ Inv (100 * (t + 1))
    ⟨⟨⟨by simp [hSNF.1.1], fun i => by simp [hSNF.1.2.1 i],
        fun i j => by simp [hSNF.1.2.2 i j]⟩,
      by simp [hSNF.2.1], by simp [hSNF.2.2.1],
      fun i j => by simp [hSNF.2.2.2.1 i j], fun i j => by simp [hSNF.2.2.2.2 i j]⟩,
     by simp [hp], by simp [hr],
     fun reg hreg => by simp [show reg ≠ 27 by omega, show reg ≠ 28 by omega],
     fun _ _ => by simp⟩
    (fun i s _ hi hlim' ⟨hsnf, hsp, hsr, hregs, harrs⟩ => by
      have hst := euclidRowStepProg_spec ((euclidRowStep p r)^[i] st) hne s hsnf hsp hsr
      refine ⟨by rw [hst.2.1 regEIdx (Or.inr (by decide)), hi],
        by rw [hst.2.1 regELim (Or.inr (by decide)), hlim'],
        ⟨by
          rw [Function.iterate_succ_apply']
          exact ⟨⟨by simp [hst.1.1.1], fun a => by simp [hst.1.1.2.1 a],
              fun a b => by simp [hst.1.1.2.2 a b]⟩,
            by simp [hst.1.2.1], by simp [hst.1.2.2.1],
            fun a b => by simp [hst.1.2.2.2.1 a b],
            fun a b => by simp [hst.1.2.2.2.2 a b]⟩,
         by simp [hst.2.1 regEP (Or.inr (by decide)), hsp],
         by simp [hst.2.1 regER (Or.inr (by decide)), hsr],
         fun reg hreg => by
           simp [show reg ≠ 27 by omega, hst.2.1 reg (by omega), hregs reg hreg],
         fun a ha => by simp [hst.2.2.1 a ha, harrs a ha]⟩,
        hst.2.2.2⟩)
  have hfin : Inv (2 * k + 2) (snfEuclidRowProg.execPure s₀).1 := by
    simpa [snfEuclidRowProg, hlim] using hL.2.2.1
  have hc : (snfEuclidRowProg.execPure s₀).2 ≤ 5 + 6 + (2 * k + 2) * (100 * (t + 1) + 7) := by
    simpa [snfEuclidRowProg, hlim] using hL.2.2.2
  rw [euclidRowLoop_eq_iterate (2 * k + 2) st]
  refine ⟨hfin.1, hfin.2.2.2.1, hfin.2.2.2.2, ?_⟩
  have hcost : ∀ c : ℕ, c ≤ 5 + 6 + (2 * k + 2) * (100 * (t + 1) + 7) →
      c ≤ 250 * (k + 2) * (t + 1) := fun _ hc' => by nlinarith
  exact hcost _ hc

private def euclidColStep {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (p c : Fin t) (st : SNFState K L hK) : SNFState K L hK :=
  if st.mat p c = 0 then st
  else if st.mat p p = 0 then swapCols p c st
  else
    let st₁ := subColMod c p (st.mat p c / st.mat p p) st
    if st₁.mat p c = 0 then st₁
    else swapCols p c st₁

private theorem euclidColStep_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p c : Fin t) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt (euclidColStep p c st) := by
  unfold euclidColStep; dsimp only; split_ifs
  · exact hlt
  · exact swapCols_matLt p c hlt
  · exact subColMod_matLt c p _ hlt
  · exact swapCols_matLt p c (subColMod_matLt c p _ hlt)

private theorem euclidColStep_iter_matLt {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p c : Fin t) (n : ℕ) {st : SNFState K L hK} (hlt : SNFMatLt st) :
    SNFMatLt ((euclidColStep p c)^[n] st) := by
  induction n generalizing st with
  | zero => exact hlt
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (euclidColStep_matLt p c hlt)

private theorem euclidColStep_fixed {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p c : Fin t) (st : SNFState K L hK) (h0 : st.mat p c = 0) :
    ∀ n : ℕ, (euclidColStep p c)^[n] st = st := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; simpa [euclidColStep, h0] using ih

private theorem euclidColLoop_eq_iterate {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {p c : Fin t} (fuel : ℕ) (st : SNFState K L hK) :
    euclidColLoop p c fuel st = (euclidColStep p c)^[fuel] st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    simp only [euclidColLoop_succ, euclidColStep]
    by_cases hc0 : st.mat p c = 0
    · simp only [hc0, ↓reduceIte]; exact (euclidColStep_fixed p c st hc0 fuel).symm
    · simp only [hc0, ↓reduceIte]
      by_cases hp0 : st.mat p p = 0
      · simp only [hp0, ↓reduceIte]
        have hswap0 : (swapCols p c st).mat p c = 0 := by simp [swapCols_mat, hp0]
        exact (euclidColStep_fixed p c (swapCols p c st) hswap0 fuel).symm
      · simp only [hp0, ↓reduceIte]
        set st₁ := subColMod c p (st.mat p c / st.mat p p) st
        by_cases h1 : st₁.mat p c = 0
        · simp only [h1, ↓reduceIte]; exact (euclidColStep_fixed p c st₁ h1 fuel).symm
        · simp only [h1, ↓reduceIte]; exact ih (swapCols p c st₁)

private def euclidColStepProg : RAMStmt :=
  .ite (.load arrMat (.add (.mul (.reg regEP) (.reg regT)) (.reg regER)))
    (.ite (.eq (.load arrMat (.add (.mul (.reg regEP) (.reg regT)) (.reg regEP))) (.const 0))
      (ramSeq [.assign regSNFArg1 (.reg regEP), .assign regSNFArg2 (.reg regER), snfSwapColsProg])
      (ramSeq
        [ .assign regSNFArg1 (.reg regER),
          .assign regSNFArg2 (.reg regEP),
          .assign regSNFArgQ
            (.div (.load arrMat (.add (.mul (.reg regEP) (.reg regT)) (.reg regER)))
                  (.load arrMat (.add (.mul (.reg regEP) (.reg regT)) (.reg regEP)))),
          snfSubColModProg,
          .ite (.load arrMat (.add (.mul (.reg regEP) (.reg regT)) (.reg regER)))
            (ramSeq
              [.assign regSNFArg1 (.reg regEP), .assign regSNFArg2 (.reg regER), snfSwapColsProg])
            .skip ]))
    .skip

/-- Pure `RAMStmt` executing `2 * regBits + 2` column-Euclid steps on `(regEP, regER)`. -/
def snfEuclidColProg : RAMStmt :=
  forUpProg regEIdx regELim (.add (.mul (.const 2) (.reg regBits)) (.const 2)) euclidColStepProg

/-- `snfEuclidColProg` is pure. -/
theorem snfEuclidColProg_isPure : snfEuclidColProg.IsPure := by
  unfold snfEuclidColProg euclidColStepProg
  refine forUpProg_isPure ⟨⟨ramSeq_isPure fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · trivial
      · trivial
      · exact snfSwapColsProg_isPure,
    ramSeq_isPure fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · trivial
      · exact snfSubColModProg_isPure
      · refine ⟨ramSeq_isPure fun _ hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · trivial
          · trivial
          · exact snfSwapColsProg_isPure, trivial⟩⟩, trivial⟩

private theorem euclidColStepProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (st : SNFState K L hK) (hlt : SNFMatLt st) {p c : Fin t} (hne : c ≠ p)
    (s₀ : RAMState) (hSNF : RAMHasSNF st s₀) (hp : s₀.regs regEP = p.val)
    (hc : s₀.regs regER = c.val) :
    RAMHasSNF (euclidColStep p c st) (euclidColStepProg.execPure s₀).1 ∧
    (∀ reg, reg ≠ regExp → (reg < 10 ∨ 25 ≤ reg) →
      (euclidColStepProg.execPure s₀).1.regs reg = s₀.regs reg) ∧
    (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → a ≠ arrMat → a ≠ arrBasis →
      (euclidColStepProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (euclidColStepProg.execPure s₀).2 ≤ 350 * (Nat.log 2 (∏ i : Fin t, K i) + 2) * (t + 1) ^ 2 := by
  have ht : s₀.regs regT = t := hSNF.1.1
  have hmat := hSNF.2.2.2.1
  set N := ∏ i : Fin t, K i
  have h1_le : 1 ≤ (Nat.log 2 N + 2) * (t + 1) ^ 2 :=
    Nat.mul_pos (by omega) (Nat.pow_pos (Nat.succ_pos t))
  have ht_le : t + 1 ≤ (Nat.log 2 N + 2) * (t + 1) ^ 2 := by
    have h1 : t + 1 ≤ (t + 1) ^ 2 := by simp [pow_two]
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (by omega))
  rw [euclidColStepProg, execPure_ite]
  simp only [RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul,
    RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul, ht, hp, hc,
    hmat p c, euclidColStep]
  by_cases hc0 : st.mat p c = 0
  · simp only [hc0, ne_eq, not_true_eq_false, ↓reduceIte, execPure_skip]
    refine ⟨hSNF, fun _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial, ?_⟩
    have : 7 ≤ 350 * ((Nat.log 2 N + 2) * (t + 1) ^ 2) := by omega
    rw [mul_assoc]; exact this
  · simp only [hc0, ne_eq, not_false_eq_true, ↓reduceIte, execPure_ite, RAMExpr.eval_const,
      RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul, RAMExpr.eval_eq,
      RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
      RAMExpr.cost_mul, RAMExpr.cost_eq, ht, hp, hmat p p]
    by_cases hp0 : st.mat p p = 0
    · simp only [hp0, ↓reduceIte, one_ne_zero, not_false_eq_true, ramSeq_cons_cons,
        ramSeq_singleton, execPure_seq, execPure_assign, RAMExpr.eval_reg, RAMExpr.cost_reg, hp,
        hc, RAMState.setReg_regs_ne _ (by decide : regER ≠ regSNFArg1)]
      set s1 := (s₀.setReg regSNFArg1 p.val).setReg regSNFArg2 c.val
      have hs1_SNF : RAMHasSNF st s1 :=
        ⟨⟨by simp [s1, ht], fun i => by simp [s1, hSNF.1.2.1 i],
          fun i j => by simp [s1, hSNF.1.2.2 i j]⟩,
         by simp [s1, hSNF.2.1], by simp [s1, hSNF.2.2.1],
         fun i j => by simp [s1, hmat i j], fun i j => by simp [s1, hSNF.2.2.2.2 i j]⟩
      have hsw := snfSwapColsProg_spec st p c s1 hs1_SNF (by simp [s1]) (by simp [s1])
      refine ⟨hsw.1, fun reg _ hreg => by
          rw [hsw.2.1 reg (by omega)]; simp [s1, show reg ≠ 20 by omega, show reg ≠ 21 by omega],
        fun a _ _ _ _ haM haB => by rw [hsw.2.2.1 a haM haB]; simp [s1], ?_⟩
      have hswc := hsw.2.2.2
      rw [mul_assoc]; omega
    · simp only [hp0, ↓reduceIte, not_true_eq_false, ramSeq_cons_cons, ramSeq_singleton,
        execPure_seq, execPure_assign, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
        RAMExpr.eval_mul, RAMExpr.eval_div, RAMExpr.cost_reg, RAMExpr.cost_load,
        RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_div, ht, hp, hc, hmat p c, hmat p p,
        RAMState.setReg_arrs, RAMState.setReg_regs_ne _ (by decide : regEP ≠ regSNFArg1),
        RAMState.setReg_regs_ne _ (by decide : regER ≠ regSNFArg1),
        RAMState.setReg_regs_ne _ (by decide : regT ≠ regSNFArg1),
        RAMState.setReg_regs_ne _ (by decide : regEP ≠ regSNFArg2),
        RAMState.setReg_regs_ne _ (by decide : regER ≠ regSNFArg2),
        RAMState.setReg_regs_ne _ (by decide : regT ≠ regSNFArg2)]
      set q := st.mat p c / st.mat p p
      have hqlt : q < N := lt_of_le_of_lt (Nat.div_le_self _ _) (hlt p c)
      set s1 := ((s₀.setReg regSNFArg1 c.val).setReg regSNFArg2 p.val).setReg regSNFArgQ q
      have hs1_SNF : RAMHasSNF st s1 :=
        ⟨⟨by simp [s1, ht], fun i => by simp [s1, hSNF.1.2.1 i],
          fun i j => by simp [s1, hSNF.1.2.2 i j]⟩,
         by simp [s1, hSNF.2.1], by simp [s1, hSNF.2.2.1],
         fun i j => by simp [s1, hmat i j], fun i j => by simp [s1, hSNF.2.2.2.2 i j]⟩
      have hsub := snfSubColModProg_spec st hne hqlt s1 hs1_SNF (by simp [s1]) (by simp [s1])
        (by simp [s1])
      set s2 := (snfSubColModProg.execPure s1).1
      set st₁ := subColMod c p q st
      have hs2_t : s2.regs regT = t := hsub.1.1.1
      have hs2_p : s2.regs regEP = p.val := by
        rw [hsub.2.1 regEP (by decide) (Or.inr (by decide))]; simp [s1, hp]
      have hs2_c : s2.regs regER = c.val := by
        rw [hsub.2.1 regER (by decide) (Or.inr (by decide))]; simp [s1, hc]
      have hs2_pc : s2.arrs arrMat (p.val * t + c.val) = st₁.mat p c := hsub.1.2.2.2.1 p c
      rw [execPure_ite]
      simp only [RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul,
        RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul, hs2_t, hs2_p,
        hs2_c, hs2_pc]
      by_cases h1 : st₁.mat p c = 0
      · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, execPure_skip]
        refine ⟨hsub.1, fun reg hrE hreg => by
            rw [hsub.2.1 reg hrE (by omega)]; simp [s1, show reg ≠ 20 by omega, show reg ≠
              21 by omega,
              show reg ≠ 22 by omega],
          fun a hX hY hZ hW hM hBa => by rw [hsub.2.2.1 a hX hY hZ hW hM hBa]; simp [s1], ?_⟩
        have hsubc : (snfSubColModProg.execPure s1).2 ≤ 250 * (Nat.log 2 N + 2) * (t + 1) ^ 2 :=
          hsub.2.2.2
        rw [mul_assoc] at hsubc ⊢; omega
      · simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte, execPure_seq, execPure_assign,
          RAMExpr.eval_reg, RAMExpr.cost_reg, hs2_p, hs2_c,
          RAMState.setReg_regs_ne _ (by decide : regER ≠ regSNFArg1)]
        set s3 := (s2.setReg regSNFArg1 p.val).setReg regSNFArg2 c.val
        have hs3_SNF : RAMHasSNF st₁ s3 :=
          ⟨⟨by simp [s3, hs2_t], fun i => by simp [s3, hsub.1.1.2.1 i],
            fun i j => by simp [s3, hsub.1.1.2.2 i j]⟩,
           by simp [s3, hsub.1.2.1], by simp [s3, hsub.1.2.2.1],
           fun i j => by simp [s3, hsub.1.2.2.2.1 i j],
           fun i j => by simp [s3, hsub.1.2.2.2.2 i j]⟩
        have hsw := snfSwapColsProg_spec st₁ p c s3 hs3_SNF (by simp [s3]) (by simp [s3])
        refine ⟨hsw.1, fun reg hrE hreg => by
            rw [hsw.2.1 reg (by omega)]
            simp only [s3, RAMState.setReg_regs_ne _ (by omega : reg ≠ 21),
              RAMState.setReg_regs_ne _ (by omega : reg ≠ 20)]
            rw [hsub.2.1 reg hrE (by omega)]
            simp [s1, show reg ≠ 20 by omega, show reg ≠ 21 by omega, show reg ≠ 22 by omega],
          fun a hX hY hZ hW hM hBa => by
            rw [hsw.2.2.1 a hM hBa]; simp only [s3, RAMState.setReg_arrs]
            rw [hsub.2.2.1 a hX hY hZ hW hM hBa]; simp [s1], ?_⟩
        have hsubc : (snfSubColModProg.execPure s1).2 ≤ 250 * (Nat.log 2 N + 2) * (t + 1) ^ 2 :=
          hsub.2.2.2
        have hswc := hsw.2.2.2
        rw [mul_assoc] at hsubc ⊢; omega

/-- Specification of `snfEuclidColProg`: mirrors `euclidColLoop p c (2 * k + 2) st` in at most
`800 * (k + 2)² * (t + 1)²` RAM steps under `SNFMatLt st`. -/
theorem snfEuclidColProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (st : SNFState K L hK) (hlt : SNFMatLt st) {p c : Fin t} (hne : c ≠ p)
    (s₀ : RAMState) (hSNF : RAMHasSNF st s₀) (hp : s₀.regs regEP = p.val)
    (hc : s₀.regs regER = c.val) :
    let k := Nat.log 2 (∏ i : Fin t, K i) + 1
    RAMHasSNF (euclidColLoop p c (2 * k + 2) st) (snfEuclidColProg.execPure s₀).1 ∧
    (∀ reg, reg ≠ regExp → (reg < 10 ∨ 29 ≤ reg) →
      (snfEuclidColProg.execPure s₀).1.regs reg = s₀.regs reg) ∧
    (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → a ≠ arrMat → a ≠ arrBasis →
      (snfEuclidColProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (snfEuclidColProg.execPure s₀).2 ≤ 800 * (k + 2) ^ 2 * (t + 1) ^ 2 := by
  intro k
  have hlim : RAMExpr.eval s₀ (.add (.mul (.const 2) (.reg regBits)) (.const 2)) = 2 * k + 2 := by
    simp [hSNF.2.2.1, k]
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    RAMHasSNF ((euclidColStep p c)^[m] st) s ∧
    s.regs regEP = p.val ∧ s.regs regER = c.val ∧
    (∀ reg, reg ≠ regExp → (reg < 10 ∨ 29 ≤ reg) → s.regs reg = s₀.regs reg) ∧
    (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → a ≠ arrMat → a ≠ arrBasis →
      s.arrs a = s₀.arrs a)
  have hL := forUpProg_spec (by decide : regEIdx ≠ regELim)
    (.add (.mul (.const 2) (.reg regBits)) (.const 2)) euclidColStepProg s₀ Inv
    (350 * (k + 1) * (t + 1) ^ 2)
    ⟨⟨⟨by simp [hSNF.1.1], fun i => by simp [hSNF.1.2.1 i],
        fun i j => by simp [hSNF.1.2.2 i j]⟩,
      by simp [hSNF.2.1], by simp [hSNF.2.2.1],
      fun i j => by simp [hSNF.2.2.2.1 i j], fun i j => by simp [hSNF.2.2.2.2 i j]⟩,
     by simp [hp], by simp [hc],
     fun reg _ hreg => by simp [show reg ≠ 27 by omega, show reg ≠ 28 by omega],
     fun _ _ _ _ _ _ _ => by simp⟩
    (fun i s _ hi hlim' ⟨hsnf, hsp, hsc, hregs, harrs⟩ => by
      have hst_i : SNFMatLt ((euclidColStep p c)^[i] st) := euclidColStep_iter_matLt p c i hlt
      have hstep := euclidColStepProg_spec ((euclidColStep p c)^[i] st) hst_i hne s hsnf hsp hsc
      refine ⟨by rw [hstep.2.1 regEIdx (by decide) (Or.inr (by decide)), hi],
        by rw [hstep.2.1 regELim (by decide) (Or.inr (by decide)), hlim'],
        ⟨by
          rw [Function.iterate_succ_apply']
          exact ⟨⟨by simp [hstep.1.1.1], fun a => by simp [hstep.1.1.2.1 a],
              fun a b => by simp [hstep.1.1.2.2 a b]⟩,
            by simp [hstep.1.2.1], by simp [hstep.1.2.2.1],
            fun a b => by simp [hstep.1.2.2.2.1 a b],
            fun a b => by simp [hstep.1.2.2.2.2 a b]⟩,
         by simp [hstep.2.1 regEP (by decide) (Or.inr (by decide)), hsp],
         by simp [hstep.2.1 regER (by decide) (Or.inr (by decide)), hsc],
         fun reg hrE hreg => by
           simp [show reg ≠ 27 by omega, hstep.2.1 reg hrE (by omega), hregs reg hrE hreg],
         fun a hX hY hZ hW hM hBa => by
           simp [hstep.2.2.1 a hX hY hZ hW hM hBa, harrs a hX hY hZ hW hM hBa]⟩,
        hstep.2.2.2⟩)
  have hfin : Inv (2 * k + 2) (snfEuclidColProg.execPure s₀).1 := by
    simpa [snfEuclidColProg, hlim] using hL.2.2.1
  have hc' : (snfEuclidColProg.execPure s₀).2 ≤
      5 + 6 + (2 * k + 2) * (350 * (k + 1) * (t + 1) ^ 2 + 7) := by
    simpa [snfEuclidColProg, hlim] using hL.2.2.2
  rw [euclidColLoop_eq_iterate (2 * k + 2) st]
  refine ⟨hfin.1, hfin.2.2.2.1, hfin.2.2.2.2, ?_⟩
  have hcost : ∀ c : ℕ, c ≤ 5 + 6 + (2 * k + 2) * (350 * (k + 1) * (t + 1) ^ 2 + 7) →
      c ≤ 800 * (k + 2) ^ 2 * (t + 1) ^ 2 := by
    intro c hc0
    have h7 : (2 * k + 2) * 7 + 11 ≤ 50 * (k + 2) ^ 2 * (t + 1) ^ 2 := by
      have h1 : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos t)
      have h2 : (2 * k + 2) * 7 + 11 ≤ 50 * (k + 2) ^ 2 := by nlinarith
      exact le_trans h2 (Nat.le_mul_of_pos_right _ (by omega))
    have h700 : (2 * k + 2) * (350 * (k + 1) * (t + 1) ^ 2) ≤ 750 * (k + 2) ^ 2 * (t + 1) ^ 2 := by
      have hle : (2 * k + 2) * (350 * (k + 1)) ≤ 750 * (k + 2) ^ 2 := by nlinarith
      calc (2 * k + 2) * (350 * (k + 1) * (t + 1) ^ 2)
          = ((2 * k + 2) * (350 * (k + 1))) * (t + 1) ^ 2 := by ring
        _ ≤ (750 * (k + 2) ^ 2) * (t + 1) ^ 2 := Nat.mul_le_mul_right _ hle
    have hsum : 50 * (k + 2) ^ 2 * (t + 1) ^ 2 + 750 * (k + 2) ^ 2 * (t + 1) ^ 2 =
        800 * (k + 2) ^ 2 * (t + 1) ^ 2 := by ring
    rw [mul_add] at hc0; omega
  exact hcost _ hc'

/-! ### Submatrix Search & Column/Row Sweeps -/

/-- Pure `RAMStmt` scanning `(r, c) ∈ [regP, t) × [regP, t)` in row-major order for the first
pair where `cond` evaluates nonzero, recording `(regFound, regFR, regFC)`. -/
def findSubmatrixProg (cond : RAMExpr) : RAMStmt :=
  .seq (.assign regFound (.const 0))
    (forUpProg regScanR regScanRLim (.reg regT)
      (.ite (.lt (.reg regScanR) (.reg regP))
        .skip
        (forUpProg regScanC regScanCLim (.reg regT)
          (.ite (.lt (.reg regScanC) (.reg regP))
            .skip
            (.ite (.eq (.reg regFound) (.const 0))
              (.ite cond
                (ramSeq
                  [ .assign regFound (.const 1),
                    .assign regFR (.reg regScanR),
                    .assign regFC (.reg regScanC) ])
                .skip)
              .skip)))))

/-- `findSubmatrixProg cond` is pure. -/
theorem findSubmatrixProg_isPure (cond : RAMExpr) : (findSubmatrixProg cond).IsPure := by
  unfold findSubmatrixProg
  exact ⟨trivial, forUpProg_isPure ⟨trivial,
    forUpProg_isPure ⟨trivial, ⟨⟨ramSeq_isPure fun _ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> trivial, trivial⟩, trivial⟩⟩⟩⟩

/-- Lexicographic-minimum characterization of `findSubmatrix`. -/
theorem findSubmatrix_eq_lex {t : ℕ} (p : Fin t) (P : Fin t → Fin t → Bool) :
    (∀ r c : Fin t, p.val ≤ r.val → p.val ≤ c.val → P r c = true →
      ∃ r₀ c₀ : Fin t, findSubmatrix p P = some (r₀, c₀) ∧
        (r₀.val < r.val ∨ (r₀.val = r.val ∧ c₀.val ≤ c.val))) ∧
    (∀ r₀ c₀ : Fin t, findSubmatrix p P = some (r₀, c₀) →
      p.val ≤ r₀.val ∧ p.val ≤ c₀.val ∧ P r₀ c₀ = true ∧
      ∀ r c : Fin t, p.val ≤ r.val → p.val ≤ c.val →
        (r.val < r₀.val ∨ (r.val = r₀.val ∧ c.val < c₀.val)) → P r c = false) := by
  have hmin : ∀ (l : List (Fin t)) (f : Fin t → Option (Fin t × Fin t)) (v : Fin t × Fin t),
      l.findSome? f = some v → (∃ i : Fin l.length, f l[i] = some v ∧
        ∀ j : Fin l.length, j.val < i.val → f l[j] = none) := by
    intro l f v h
    induction l with
    | nil => simp at h
    | cons a tl ih =>
      simp only [List.findSome?_cons] at h
      cases hfa : f a with
      | some w =>
        rw [hfa] at h; cases h
        exact ⟨⟨0, Nat.zero_lt_succ _⟩, hfa, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      | none =>
        rw [hfa] at h
        obtain ⟨i, hi, hprev⟩ := ih h
        refine ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi, fun j hj => ?_⟩
        rcases j with ⟨jv, hjlt⟩
        cases jv with
        | zero => exact hfa
        | succ j' =>
          dsimp only at hj
          exact hprev ⟨j', by simp at hjlt; omega⟩ (by dsimp only; omega)
  constructor
  · intro r c hr hc hP
    cases hf : findSubmatrix p P with
    | none =>
      have hnone := List.findSome?_eq_none_iff.mp hf r (List.mem_finRange r)
      simp only [hr, ↓reduceIte] at hnone
      have hnone2 := List.findSome?_eq_none_iff.mp hnone c (List.mem_finRange c)
      simp [hc, hP] at hnone2
    | some rc =>
      obtain ⟨r₀, c₀⟩ := rc
      refine ⟨r₀, c₀, rfl, ?_⟩
      obtain ⟨ir, hir, hprevr⟩ := hmin (List.finRange t) _ (r₀, c₀) hf
      have hir_eq : (List.finRange t)[ir] = r₀ := by
        split_ifs at hir with hpr
        · rw [List.findSome?_eq_some_iff] at hir
          obtain ⟨_, _, _, _, hc', _⟩ := hir
          split_ifs at hc' with hpc
          · cases hc'; rfl
      by_contra hlt
      have hgt : r.val < r₀.val ∨ (r.val = r₀.val ∧ c.val < c₀.val) := by omega
      rcases hgt with hlt_r | ⟨heq_r, hlt_c⟩
      · have hir_val : ir.val = r₀.val := by
          have := congrArg Fin.val hir_eq; simpa using this
        have hprev := hprevr ⟨r.val, by simp⟩ (by dsimp only; omega)
        have hget : (List.finRange t)[(⟨r.val, by simp⟩ : Fin (List.finRange t).length)] = r := by
          simp
        rw [hget] at hprev
        simp only [hr, ↓reduceIte] at hprev
        have h2 := List.findSome?_eq_none_iff.mp hprev c (List.mem_finRange c)
        simp [hc, hP] at h2
      · have heqr : r = r₀ := Fin.ext heq_r
        subst heqr
        rw [hir_eq] at hir
        simp only [hr, ↓reduceIte] at hir
        obtain ⟨ic, hic, hprevc⟩ := hmin (List.finRange t) _ (r, c₀) hir
        have hic_eq : (List.finRange t)[ic] = c₀ := by
          split_ifs at hic with hpc; cases hic; rfl
        have hic_val : ic.val = c₀.val := by
          have := congrArg Fin.val hic_eq; simpa using this
        have hprev := hprevc ⟨c.val, by simp⟩ (by dsimp only; omega)
        have hget : (List.finRange t)[(⟨c.val, by simp⟩ : Fin (List.finRange t).length)] = c := by
          simp
        rw [hget] at hprev
        simp [hc, hP] at hprev
  · intro r₀ c₀ hf
    obtain ⟨ir, hir, hprevr⟩ := hmin (List.finRange t) _ (r₀, c₀) hf
    have hir_ge : p.val ≤ ((List.finRange t)[ir]).val := by
      by_contra hlt; simp only [hlt, ↓reduceIte, reduceCtorEq] at hir
    simp only [hir_ge, ↓reduceIte] at hir
    obtain ⟨ic, hic, hprevc⟩ := hmin (List.finRange t) _ (r₀, c₀) hir
    split_ifs at hic with hcond
    cases hic
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    refine ⟨hir_ge, hcond.1, hcond.2, fun r c hr hc hlex => ?_⟩
    rcases hlex with hlt_r | ⟨heq_r, hlt_c⟩
    · have hprev := hprevr ⟨r.val, by simp⟩ (by simpa using hlt_r)
      have hget : (List.finRange t)[(⟨r.val, by simp⟩ : Fin (List.finRange t).length)] = r := by
        simp
      rw [hget] at hprev; simp only [hr, ↓reduceIte] at hprev
      have h2 := List.findSome?_eq_none_iff.mp hprev c (List.mem_finRange c)
      by_contra hne
      have hPt : P r c = true := by cases h : P r c <;> simp_all
      simp [hc, hPt] at h2
    · have hprev := hprevc ⟨c.val, by simp⟩ (by simpa using hlt_c)
      have hget : (List.finRange t)[(⟨c.val, by simp⟩ : Fin (List.finRange t).length)] = c := by
        simp
      rw [hget] at hprev
      have hr_eq : (List.finRange t)[ir] = r := Fin.ext (by simpa using heq_r.symm)
      rw [hr_eq] at hprev
      by_contra hne
      have hPt : P r c = true := by cases h : P r c <;> simp_all
      simp [hc, hPt] at hprev

/-- Specification of `findSubmatrixProg`: agrees identically with `findSubmatrix p P` in at most
`50 * (t + 1)²` RAM steps. -/
theorem findSubmatrixProg_spec {t : ℕ} (p : Fin t) (P : Fin t → Fin t → Bool)
    (cond : RAMExpr) (hcost : cond.cost ≤ 20) (s₀ : RAMState)
    (ht : s₀.regs regT = t) (hp : s₀.regs regP = p.val)
    (hcond : ∀ (r c : Fin t) (s : RAMState),
      s.arrs = s₀.arrs →
      (∀ reg, (reg < 32 ∨ 39 ≤ reg) → s.regs reg = s₀.regs reg) →
      s.regs regScanR = r.val → s.regs regScanC = c.val →
      (cond.eval s ≠ 0 ↔ P r c = true)) :
    (match findSubmatrix p P with
     | none => (findSubmatrixProg cond |>.execPure s₀).1.regs regFound = 0
     | some (r₀, c₀) =>
         (findSubmatrixProg cond |>.execPure s₀).1.regs regFound = 1 ∧
         (findSubmatrixProg cond |>.execPure s₀).1.regs regFR = r₀.val ∧
         (findSubmatrixProg cond |>.execPure s₀).1.regs regFC = c₀.val) ∧
    (∀ reg, (reg < 32 ∨ 39 ≤ reg) →
      (findSubmatrixProg cond |>.execPure s₀).1.regs reg = s₀.regs reg) ∧
    (findSubmatrixProg cond |>.execPure s₀).1.arrs = s₀.arrs ∧
    (findSubmatrixProg cond |>.execPure s₀).2 ≤ 50 * (t + 1) ^ 2 := by
  obtain ⟨hlex1, hlex2⟩ := findSubmatrix_eq_lex p P
  set s1 := s₀.setReg regFound 0
  let cell := RAMStmt.ite (.lt (.reg regScanC) (.reg regP)) .skip
    (.ite (.eq (.reg regFound) (.const 0))
      (.ite cond
        (ramSeq [.assign regFound (.const 1), .assign regFR (.reg regScanR),
          .assign regFC (.reg regScanC)]) .skip) .skip)
  let rowBody := RAMStmt.ite (.lt (.reg regScanR) (.reg regP)) .skip
    (forUpProg regScanC regScanCLim (.reg regT) cell)
  let MatchBefore (rm cm : ℕ) (s : RAMState) : Prop :=
    match findSubmatrix p P with
    | none => s.regs regFound = 0
    | some (r₀, c₀) =>
        if r₀.val < rm ∨ (r₀.val = rm ∧ c₀.val < cm) then
          s.regs regFound = 1 ∧ s.regs regFR = r₀.val ∧ s.regs regFC = c₀.val
        else s.regs regFound = 0
  let InvOut (rm : ℕ) (s : RAMState) : Prop :=
    MatchBefore rm 0 s ∧
    (∀ reg, (reg < 32 ∨ 39 ≤ reg) → s.regs reg = s₀.regs reg) ∧
    s.arrs = s₀.arrs
  have hs1_t : RAMExpr.eval s1 (.reg regT) = t := by simp [s1, ht]
  have hOut := forUpProg_spec (by decide : regScanR ≠ regScanRLim) (.reg regT) rowBody s1 InvOut
    (40 * t + 15)
    ⟨by unfold MatchBefore; cases findSubmatrix p P <;> simp [s1],
     fun reg hreg => by
       simp [s1, show reg ≠ 32 by omega, show reg ≠ 35 by omega, show reg ≠ 36 by omega],
     by simp [s1]⟩
    (fun r s hrlt hr hrl ⟨hmb, hregs, harrs⟩ => by
      have hrt : r < t := by rwa [hs1_t] at hrlt
      have hs_p : s.regs regP = p.val := by rw [hregs regP (Or.inl (by decide)), hp]
      have hs_t : RAMExpr.eval s (.reg regT) = t := by
        simp [hregs regT (Or.inl (by decide)), ht]
      rw [show rowBody = .ite (.lt (.reg regScanR) (.reg regP)) .skip
        (forUpProg regScanC regScanCLim (.reg regT) cell) from rfl, execPure_ite]
      simp only [RAMExpr.eval_reg, RAMExpr.eval_lt, RAMExpr.cost_reg, RAMExpr.cost_lt, hr, hs_p]
      by_cases hlt_p : r < p.val
      · simp only [hlt_p, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, execPure_skip]
        refine ⟨hr, hrl, ⟨?_, fun reg hreg => by simp [show reg ≠ 35 by omega, hregs reg hreg],
          by simp [harrs]⟩, by omega⟩
        unfold MatchBefore at hmb ⊢
        cases hf : findSubmatrix p P with
        | none => rw [hf] at hmb; dsimp only at hmb; simp [hmb]
        | some rc =>
          obtain ⟨r₀, c₀⟩ := rc
          rw [hf] at hmb; dsimp only at hmb
          have hr0_ge := (hlex2 r₀ c₀ hf).1
          have h1 : ¬ (r₀.val < r ∨ (r₀.val = r ∧ c₀.val < 0)) := by omega
          have h2 : ¬ (r₀.val < r + 1 ∨ (r₀.val = r + 1 ∧ c₀.val < 0)) := by omega
          simp only [h1, ↓reduceIte] at hmb
          simp only [h2, ↓reduceIte,
            RAMState.setReg_regs_ne _ (by decide : regFound ≠ regScanR), hmb]
      · simp only [hlt_p, ↓reduceIte, ne_eq, not_true_eq_false]
        let InvIn (cm : ℕ) (st : RAMState) : Prop :=
          st.regs regScanR = r ∧ st.regs regScanRLim = RAMExpr.eval s1 (.reg regT) ∧
          MatchBefore r cm st ∧
          (∀ reg, (reg < 32 ∨ 39 ≤ reg) → st.regs reg = s₀.regs reg) ∧
          st.arrs = s₀.arrs
        have hIn := forUpProg_spec (by decide : regScanC ≠ regScanCLim) (.reg regT) cell s InvIn 33
          ⟨by simp [hr],
           by rw [RAMState.setReg_regs_ne _ (by decide : regScanRLim ≠ regScanC),
               RAMState.setReg_regs_ne _ (by decide : regScanRLim ≠ regScanCLim), hrl],
           by
            unfold MatchBefore at hmb ⊢
            cases hf : findSubmatrix p P with
            | none => rw [hf] at hmb; dsimp only at hmb; simp [hmb]
            | some rc =>
              rw [hf] at hmb; dsimp only at hmb
              simp only [Nat.not_lt_zero, and_false, or_false] at hmb ⊢
              split_ifs at hmb ⊢ <;> simp [hmb],
           fun reg hreg => by
             simp [show reg ≠ 37 by omega, show reg ≠ 38 by omega, hregs reg hreg],
           by simp [harrs]⟩
          (fun c st hclt hc hcl ⟨hsr, hsrl, hmbi, hiregs, hiarrs⟩ => by
            have hct : c < t := by rwa [hs_t] at hclt
            have hst_p : st.regs regP = p.val := by rw [hiregs regP (Or.inl (by decide)), hp]
            rw [show cell = _ from rfl, execPure_ite]
            simp only [RAMExpr.eval_reg, RAMExpr.eval_lt, RAMExpr.cost_reg, RAMExpr.cost_lt, hc,
              hst_p]
            by_cases hcp : c < p.val
            · simp only [hcp, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, execPure_skip]
              refine ⟨hc, hcl, ⟨by simp [hsr],
                by rw [RAMState.setReg_regs_ne _ (by decide : regScanRLim ≠ regScanC), hsrl], ?_,
                fun reg hreg => by simp [show reg ≠ 37 by omega, hiregs reg hreg],
                by simp [hiarrs]⟩, by omega⟩
              unfold MatchBefore at hmbi ⊢
              cases hf : findSubmatrix p P with
              | none => rw [hf] at hmbi; dsimp only at hmbi; simp [hmbi]
              | some rc =>
                obtain ⟨r₀, c₀⟩ := rc; rw [hf] at hmbi; dsimp only at hmbi
                have hc0_ge := (hlex2 r₀ c₀ hf).2.1
                have hiff : (r₀.val < r ∨ (r₀.val = r ∧ c₀.val < c + 1)) ↔
                    (r₀.val < r ∨ (r₀.val = r ∧ c₀.val < c)) := by omega
                simp only [hiff]
                split_ifs at hmbi ⊢ <;> simp [hmbi]
            · simp only [hcp, ↓reduceIte, ne_eq, not_true_eq_false, execPure_ite,
                RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_eq, RAMExpr.cost_const,
                RAMExpr.cost_reg, RAMExpr.cost_eq]
              by_cases hf0 : st.regs regFound = 0
              · simp only [hf0, ↓reduceIte, one_ne_zero, not_false_eq_true]
                have hce := hcond ⟨r, hrt⟩ ⟨c, hct⟩ st hiarrs hiregs hsr hc
                by_cases hP : P ⟨r, hrt⟩ ⟨c, hct⟩ = true
                · have hne0 : cond.eval st ≠ 0 := hce.mpr hP
                  simp only [hne0, not_false_eq_true, ↓reduceIte, ramSeq_cons_cons,
                    ramSeq_singleton, execPure_seq, execPure_assign, RAMExpr.eval_const,
                    RAMExpr.eval_reg, RAMExpr.cost_const, RAMExpr.cost_reg, hsr, hc,
                    RAMState.setReg_regs_ne _ (by decide : regScanR ≠ regFound),
                    RAMState.setReg_regs_ne _ (by decide : regScanC ≠ regFound),
                    RAMState.setReg_regs_ne _ (by decide : regScanC ≠ regFR)]
                  refine ⟨by simp [hc],
                    by rw [RAMState.setReg_regs_ne _ (by decide : regScanCLim ≠ regFC),
                        RAMState.setReg_regs_ne _ (by decide : regScanCLim ≠ regFR),
                        RAMState.setReg_regs_ne _ (by decide : regScanCLim ≠ regFound), hcl]; rfl,
                    ⟨by simp [hsr],
                     by rw [RAMState.setReg_regs_ne _ (by decide : regScanRLim ≠ regScanC),
                         RAMState.setReg_regs_ne _ (by decide : regScanRLim ≠ regFC),
                         RAMState.setReg_regs_ne _ (by decide : regScanRLim ≠ regFR),
                         RAMState.setReg_regs_ne _ (by decide : regScanRLim ≠ regFound), hsrl], ?_,
                     fun reg hreg => by
                       simp [show reg ≠ 32 by omega, show reg ≠ 33 by omega,
                         show reg ≠ 34 by omega, show reg ≠ 37 by omega, hiregs reg hreg],
                     by simp [hiarrs]⟩, by omega⟩
                  obtain ⟨r₀, c₀, hf, hle⟩ := hlex1 ⟨r, hrt⟩ ⟨c, hct⟩ (by dsimp; omega)
                    (by dsimp; omega) hP
                  dsimp only at hle
                  unfold MatchBefore at hmbi ⊢
                  rw [hf] at hmbi ⊢; dsimp only at hmbi ⊢
                  have hnotBefore : ¬ (r₀.val < r ∨ (r₀.val = r ∧ c₀.val < c)) := by
                    intro hlt; simp only [hlt, ↓reduceIte] at hmbi; omega
                  have heq : r₀.val = r ∧ c₀.val = c := by omega
                  simp [heq.1, heq.2]
                · have heq0 : cond.eval st = 0 := by
                    by_contra hne; exact hP (hce.mp hne)
                  simp only [heq0, not_true_eq_false, ↓reduceIte, execPure_skip]
                  refine ⟨hc, hcl, ⟨by simp [hsr],
                    by rw [RAMState.setReg_regs_ne _ (by decide : regScanRLim ≠
                      regScanC), hsrl], ?_,
                    fun reg hreg => by simp [show reg ≠ 37 by omega, hiregs reg hreg],
                    by simp [hiarrs]⟩, by omega⟩
                  unfold MatchBefore at hmbi ⊢
                  cases hf : findSubmatrix p P with
                  | none => rw [hf] at hmbi; dsimp only at hmbi; simp [hmbi]
                  | some rc =>
                    obtain ⟨r₀, c₀⟩ := rc; rw [hf] at hmbi; dsimp only at hmbi
                    have hne_rc : ¬ (r₀.val = r ∧ c₀.val = c) := by
                      rintro ⟨hr0, hc0⟩
                      have h1 : r₀ = ⟨r, hrt⟩ := Fin.ext hr0
                      have h2 : c₀ = ⟨c, hct⟩ := Fin.ext hc0
                      subst h1; subst h2
                      exact hP (hlex2 ⟨r, hrt⟩ ⟨c, hct⟩ hf).2.2.1
                    have hiff : (r₀.val < r ∨ (r₀.val = r ∧ c₀.val < c + 1)) ↔
                        (r₀.val < r ∨ (r₀.val = r ∧ c₀.val < c)) := by omega
                    simp only [hiff]
                    split_ifs at hmbi ⊢ <;> simp [hmbi]
              · simp only [hf0, ↓reduceIte, not_true_eq_false, execPure_skip]
                refine ⟨hc, hcl, ⟨by simp [hsr],
                  by rw [RAMState.setReg_regs_ne _ (by decide : regScanRLim ≠ regScanC), hsrl], ?_,
                  fun reg hreg => by simp [show reg ≠ 37 by omega, hiregs reg hreg],
                  by simp [hiarrs]⟩, by omega⟩
                unfold MatchBefore at hmbi ⊢
                cases hf : findSubmatrix p P with
                | none => rw [hf] at hmbi; dsimp only at hmbi; exact absurd hmbi hf0
                | some rc =>
                  obtain ⟨r₀, c₀⟩ := rc; rw [hf] at hmbi; dsimp only at hmbi
                  have hbefore : r₀.val < r ∨ (r₀.val = r ∧ c₀.val < c) := by
                    by_contra hnot; simp only [hnot, ↓reduceIte] at hmbi; exact hf0 hmbi
                  simp only [hbefore, ↓reduceIte] at hmbi
                  have hbefore' : r₀.val < r ∨ (r₀.val = r ∧ c₀.val < c + 1) := by omega
                  simp only [hbefore', ↓reduceIte,
                    RAMState.setReg_regs_ne _ (by decide : regFound ≠ regScanC),
                    RAMState.setReg_regs_ne _ (by decide : regFR ≠ regScanC),
                    RAMState.setReg_regs_ne _ (by decide : regFC ≠ regScanC), hmbi, and_self])
        have hIn_inv :
            InvIn t ((forUpProg regScanC regScanCLim (.reg regT) cell).execPure s).1 := by
          simpa [hs_t] using hIn.2.2.1
        have hIn_c : ((forUpProg regScanC regScanCLim (.reg regT) cell).execPure s).2 ≤
            1 + 6 + t * (33 + 7) := by
          simpa [hs_t] using hIn.2.2.2
        refine ⟨hIn_inv.1, hIn_inv.2.1, ⟨?_,
            fun reg hreg => by simp [show reg ≠ 35 by omega, hIn_inv.2.2.2.1 reg hreg],
            by simp [hIn_inv.2.2.2.2]⟩, by omega⟩
        have hmb' := hIn_inv.2.2.1
        unfold MatchBefore at hmb' ⊢
        cases hf : findSubmatrix p P with
        | none => rw [hf] at hmb'; dsimp only at hmb'; simp [hmb']
        | some rc =>
          obtain ⟨r₀, c₀⟩ := rc; rw [hf] at hmb'; dsimp only at hmb'
          have hc0_lt := c₀.isLt
          have hiff : (r₀.val < r + 1 ∨ (r₀.val = r + 1 ∧ c₀.val < 0)) ↔
              (r₀.val < r ∨ (r₀.val = r ∧ c₀.val < t)) := by omega
          simp only [hiff]
          split_ifs at hmb' ⊢ <;> simp [hmb'])
  have hOut_inv :
      InvOut t ((forUpProg regScanR regScanRLim (.reg regT) rowBody).execPure s1).1 := by
    simpa [hs1_t] using hOut.2.2.1
  have hOut_c : ((forUpProg regScanR regScanRLim (.reg regT) rowBody).execPure s1).2 ≤
      1 + 6 + t * (40 * t + 15 + 7) := by
    simpa [hs1_t] using hOut.2.2.2
  have hexec : (findSubmatrixProg cond).execPure s₀ =
      (((forUpProg regScanR regScanRLim (.reg regT) rowBody).execPure s1).1,
        2 + ((forUpProg regScanR regScanRLim (.reg regT) rowBody).execPure s1).2) := by
    unfold findSubmatrixProg
    rw [execPure_seq, execPure_assign]
    rfl
  rw [hexec]
  dsimp only
  refine ⟨?_, hOut_inv.2.1, hOut_inv.2.2, ?_⟩
  · have hmb := hOut_inv.1
    unfold MatchBefore at hmb
    cases hf : findSubmatrix p P with
    | none => rw [hf] at hmb; exact hmb
    | some rc =>
      obtain ⟨r₀, c₀⟩ := rc; rw [hf] at hmb
      have hlt : r₀.val < t ∨ (r₀.val = t ∧ c₀.val < 0) := Or.inl r₀.isLt
      simpa [hlt] using hmb
  · have hcost : ∀ c : ℕ, c ≤ 1 + 6 + t * (40 * t + 15 + 7) → 2 + c ≤ 50 * (t + 1) ^ 2 :=
      fun _ hc' => by nlinarith
    exact hcost _ hOut_c

end Papers.arxiv_2606_23162
