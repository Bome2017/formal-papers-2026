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
public import Papers.arxiv_2606_23162.MonomialGroupConBasisSteps
public import Papers.arxiv_2606_23162.SubclassDeciders
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Pure Oracle RAM Canonical Basis Algorithm (`Lemma \ref{ConBasis}`)

Completes the deterministic pure `RAMStmt` implementation `conBasisProg` of modular Smith Normal
Form over `MonomialGroup K L hK` (`Lemma \ref{ConBasis}`, `main.tex:197-199`), computing the exact
invariant factors `m₀ ∣ m₁ ∣ … ∣ m_{r-1}` (`snfFactors`) into `arrFactors` (satisfying
`RAMHasFactors`) and canonical basis `y₀, …, y_{r-1}` (`snfBasis`) into `arrBasisOut` in
`O((t + 1)⁴ (log N + 3)³) = poly(t, log |G|)` RAM steps and zero oracle queries.

## Main definitions

* `RAMHasBasisOut`: state predicate asserting `RAMHasFactors` plus `arrBasisOut` encoding `y`.
* `conBasisProg`: full deterministic pure `RAMStmt` canonical-basis algorithm.

## Main results

* `conBasisProg_isPure`: `conBasisProg` is a pure (oracle-free, deterministic) `RAMStmt`.
* `conBasisProg_spec`: exact agreement with `snfRank`, `snfFactors`, `snfBasis` and certified
  `poly(t, log N)` step bound (`Lemma \ref{ConBasis}`, `main.tex:197-199`).
-/

public section

namespace Papers.arxiv_2606_23162

/-! ### Private `execPure` Equation Lemmas & Output Predicate -/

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

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

private theorem ramHasSNF_setReg {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} {st : SNFState K L hK} {s : RAMState} (h : RAMHasSNF st s)
    {reg v : ℕ} (hT : reg ≠ regT) (hN : reg ≠ regN) (hB : reg ≠ regBits) :
    RAMHasSNF st (s.setReg reg v) :=
  ⟨⟨by simp [hT.symm, h.1.1], fun i => by simpa using h.1.2.1 i,
    fun i j => by simpa using h.1.2.2 i j⟩,
   by simp [hN.symm, h.2.1], by simp [hB.symm, h.2.2.1],
   fun i j => by simpa using h.2.2.2.1 i j, fun i j => by simpa using h.2.2.2.2 i j⟩

/-- Output state predicate for `conBasisProg`: `regR, regN, arrFactors` encode `m`
(`RAMHasFactors`) and `arrBasisOut[i * t + j]` holds the `j`-th exponent of basis element `y i`. -/
@[expose]
def RAMHasBasisOut {t r : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ} {hK : ∀ i, 0 < K i}
    (m : Fin r → ℕ) (y : Fin r → MonomialGroup K L hK) (s : RAMState) : Prop :=
  RAMHasFactors m s ∧
  ∀ (i : Fin r) (j : Fin t), s.arrs arrBasisOut (i.val * t + j.val) = ((y i).exp j).val

/-! ### Column/Row Sweeps (`clearColBelowProg`, `clearRowRightProg`) -/

private def clearColBelowProg : RAMStmt :=
  forUpProg regSweepIdx regSweepLim (.reg regT)
    (.ite (.lt (.reg regP) (.reg regSweepIdx))
      (ramSeq [.assign regEP (.reg regP), .assign regER (.reg regSweepIdx), snfEuclidRowProg])
      .skip)

private theorem clearColBelowProg_isPure : clearColBelowProg.IsPure :=
  forUpProg_isPure ⟨ramSeq_isPure fun _ h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · trivial
    · trivial
    · exact snfEuclidRowProg_isPure, trivial⟩

private theorem clearColBelowProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (st : SNFState K L hK) (p : Fin t) (s₀ : RAMState)
    (hSNF : RAMHasSNF st s₀) (hp : s₀.regs regP = p.val) :
    let k := Nat.log 2 (∏ i : Fin t, K i) + 1
    RAMHasSNF (clearColBelow p (2 * k + 2) st) (clearColBelowProg.execPure s₀).1 ∧
    (∀ reg, (reg < 10 ∨ (29 ≤ reg ∧ reg < 42) ∨ 44 ≤ reg) →
      (clearColBelowProg.execPure s₀).1.regs reg = s₀.regs reg) ∧
    (∀ a, a ≠ arrMat → (clearColBelowProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (clearColBelowProg.execPure s₀).2 ≤ 300 * (k + 2) * (t + 1) ^ 2 := by
  intro k
  have ht : s₀.regs regT = t := hSNF.1.1
  let f : SNFState K L hK → Fin t → SNFState K L hK :=
    fun acc r => if p.val < r.val then euclidRowLoop p r (2 * k + 2) acc else acc
  let body := RAMStmt.ite (.lt (.reg regP) (.reg regSweepIdx))
    (ramSeq [.assign regEP (.reg regP), .assign regER (.reg regSweepIdx), snfEuclidRowProg]) .skip
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    RAMHasSNF (((List.finRange t).take m).foldl f st) s ∧
    (∀ reg, (reg < 10 ∨ (29 ≤ reg ∧ reg < 42) ∨ 44 ≤ reg) → s.regs reg = s₀.regs reg) ∧
    (∀ a, a ≠ arrMat → s.arrs a = s₀.arrs a)
  have h1_le : 1 ≤ (k + 2) * (t + 1) := Nat.mul_pos (by omega) (Nat.succ_pos t)
  have hL := forUpProg_spec (by decide : regSweepIdx ≠ regSweepLim) (.reg regT) body s₀ Inv
    (260 * (k + 2) * (t + 1))
    ⟨⟨⟨by simp [ht], fun i => by simp [hSNF.1.2.1 i], fun i j => by simp [hSNF.1.2.2 i j]⟩,
      by simp [hSNF.2.1], by simp [hSNF.2.2.1],
      fun i j => by simp [hSNF.2.2.2.1 i j], fun i j => by simp [hSNF.2.2.2.2 i j]⟩,
     fun reg hreg => by simp [show reg ≠ 42 by omega, show reg ≠ 43 by omega],
     fun _ _ => by simp⟩
    (fun r s hrlt hr hrl ⟨hsnf, hregs, harrs⟩ => by
      have hrt : r < t := by simpa [ht] using hrlt
      have hs_p : s.regs regP = p.val := by rw [hregs regP (Or.inr (Or.inl (by decide))), hp]
      have htake : (List.finRange t).take (r + 1) = (List.finRange t).take r ++ [⟨r, hrt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      dsimp only [body]
      rw [execPure_ite]
      simp only [RAMExpr.eval_reg, RAMExpr.eval_lt, RAMExpr.cost_reg, RAMExpr.cost_lt, hr, hs_p]
      by_cases hlt : p.val < r
      · simp only [hlt, ↓reduceIte, ite_one_ne_zero, ramSeq_cons_cons, ramSeq_singleton,
          execPure_seq, execPure_assign, RAMExpr.eval_reg, RAMExpr.cost_reg, hs_p, hr,
          RAMState.setReg_regs_ne _ (by decide : regSweepIdx ≠ regEP)]
        set s1 := (s.setReg regEP p.val).setReg regER r
        have hs1_SNF : RAMHasSNF (((List.finRange t).take r).foldl f st) s1 :=
          ramHasSNF_setReg (ramHasSNF_setReg hsnf (by decide) (by decide) (by decide))
            (by decide) (by decide) (by decide)
        have hne : (⟨r, hrt⟩ : Fin t) ≠ p :=
          fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
        have heuc := snfEuclidRowProg_spec (((List.finRange t).take r).foldl f st) hne s1 hs1_SNF
          (by simp [s1]) (by simp [s1])
        refine ⟨by rw [heuc.2.1 regSweepIdx (Or.inr (by decide))]; simp [s1, hr],
          by rw [heuc.2.1 regSweepLim (Or.inr (by decide)),
              RAMState.setReg_regs_ne _ (by decide : regSweepLim ≠ regER),
              RAMState.setReg_regs_ne _ (by decide : regSweepLim ≠ regEP), hrl]; rfl,
          ⟨by
            rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only [f]; simp only [hlt, ↓reduceIte]
            exact ramHasSNF_setReg heuc.1 (by decide) (by decide) (by decide),
           fun reg hreg => by
             simp only [RAMState.setReg_regs_ne _ (by omega : reg ≠ 42)]
             rw [heuc.2.1 reg (by omega)]
             simp [s1, show reg ≠ 25 by omega, show reg ≠ 26 by omega, hregs reg hreg],
           fun a ha => by
             rw [RAMState.setReg_arrs, heuc.2.2.1 a ha]; simp [s1, harrs a ha]⟩, ?_⟩
        have hec : (snfEuclidRowProg.execPure s1).2 ≤ 250 * (k + 2) * (t + 1) := heuc.2.2.2
        rw [mul_assoc] at hec ⊢; omega
      · simp only [hlt, ↓reduceIte, ite_zero_ne_zero, execPure_skip]
        refine ⟨hr, hrl, ⟨by
            rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only [f]; simp only [hlt, ↓reduceIte]
            exact ramHasSNF_setReg hsnf (by decide) (by decide) (by decide),
          fun reg hreg => by simp [show reg ≠ 42 by omega, hregs reg hreg],
          fun a ha => by simp [harrs a ha]⟩, by rw [mul_assoc]; omega⟩)
  have hfin : Inv t (clearColBelowProg.execPure s₀).1 := by
    simpa [clearColBelowProg, ht] using hL.2.2.1
  have hc : (clearColBelowProg.execPure s₀).2 ≤ 1 + 6 + t * (260 * (k + 2) * (t + 1) + 7) := by
    simpa [clearColBelowProg, ht] using hL.2.2.2
  have htake_t : (List.finRange t).take t = List.finRange t :=
    List.take_of_length_le (by simp)
  have hsnf_fin : RAMHasSNF (clearColBelow p (2 * k + 2) st) (clearColBelowProg.execPure s₀).1 := by
    have h1 := hfin.1; rw [htake_t] at h1; exact h1
  refine ⟨hsnf_fin, hfin.2.1, hfin.2.2, ?_⟩
  have hcost : ∀ c : ℕ, c ≤ 1 + 6 + t * (260 * (k + 2) * (t + 1) + 7) →
      c ≤ 300 * (k + 2) * (t + 1) ^ 2 := by
    intro c hc0
    have h1 : t * 7 + 7 ≤ 40 * (k + 2) * (t + 1) ^ 2 := by
      have : t + 1 ≤ (t + 1) ^ 2 := by simp [pow_two]
      have : 1 ≤ k + 2 := by omega
      calc t * 7 + 7 = 7 * (t + 1) := by ring
        _ ≤ 40 * (t + 1) ^ 2 := by nlinarith
        _ ≤ 40 * (k + 2) * (t + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h2 : t * (260 * (k + 2) * (t + 1)) ≤ 260 * (k + 2) * (t + 1) ^ 2 := by
      have hle : t * (t + 1) ≤ (t + 1) ^ 2 := by nlinarith
      calc t * (260 * (k + 2) * (t + 1)) = (260 * (k + 2)) * (t * (t + 1)) := by ring
        _ ≤ (260 * (k + 2)) * (t + 1) ^ 2 := Nat.mul_le_mul_left _ hle
        _ = 260 * (k + 2) * (t + 1) ^ 2 := by ring
    have hsum : 40 * (k + 2) * (t + 1) ^ 2 + 260 * (k + 2) * (t + 1) ^ 2 =
        300 * (k + 2) * (t + 1) ^ 2 := by ring
    rw [mul_add] at hc0; omega
  exact hcost _ hc

private def clearRowRightProg : RAMStmt :=
  forUpProg regSweepIdx regSweepLim (.reg regT)
    (.ite (.lt (.reg regP) (.reg regSweepIdx))
      (ramSeq [.assign regEP (.reg regP), .assign regER (.reg regSweepIdx), snfEuclidColProg])
      .skip)

private theorem clearRowRightProg_isPure : clearRowRightProg.IsPure :=
  forUpProg_isPure ⟨ramSeq_isPure fun _ h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · trivial
    · trivial
    · exact snfEuclidColProg_isPure, trivial⟩

private theorem clearRowRightProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (st : SNFState K L hK) (hlt : SNFMatLt st) (p : Fin t) (s₀ : RAMState)
    (hSNF : RAMHasSNF st s₀) (hp : s₀.regs regP = p.val) :
    let k := Nat.log 2 (∏ i : Fin t, K i) + 1
    RAMHasSNF (clearRowRight p (2 * k + 2) st) (clearRowRightProg.execPure s₀).1 ∧
    (∀ reg, reg ≠ regExp → (reg < 10 ∨ (29 ≤ reg ∧ reg < 42) ∨ 44 ≤ reg) →
      (clearRowRightProg.execPure s₀).1.regs reg = s₀.regs reg) ∧
    (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → a ≠ arrMat → a ≠ arrBasis →
      (clearRowRightProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (clearRowRightProg.execPure s₀).2 ≤ 850 * (k + 2) ^ 2 * (t + 1) ^ 3 := by
  intro k
  have ht : s₀.regs regT = t := hSNF.1.1
  let f : SNFState K L hK → Fin t → SNFState K L hK :=
    fun acc c => if p.val < c.val then euclidColLoop p c (2 * k + 2) acc else acc
  have hfold_lt : ∀ l : List (Fin t), SNFMatLt (l.foldl f st) := by
    intro l
    suffices ∀ (l : List (Fin t)) (acc : SNFState K L hK), SNFMatLt acc → SNFMatLt (l.foldl f acc)
      from this l st hlt
    intro l; induction l with
    | nil => intro acc ha; exact ha
    | cons c tl ih =>
      intro acc ha; dsimp only [List.foldl_cons, f]; split_ifs
      · exact ih _ (euclidColLoop_matLt p c _ ha)
      · exact ih acc ha
  let body := RAMStmt.ite (.lt (.reg regP) (.reg regSweepIdx))
    (ramSeq [.assign regEP (.reg regP), .assign regER (.reg regSweepIdx), snfEuclidColProg]) .skip
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    RAMHasSNF (((List.finRange t).take m).foldl f st) s ∧
    (∀ reg, reg ≠ regExp → (reg < 10 ∨ (29 ≤ reg ∧ reg < 42) ∨ 44 ≤ reg) →
      s.regs reg = s₀.regs reg) ∧
    (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → a ≠ arrMat → a ≠ arrBasis →
      s.arrs a = s₀.arrs a)
  have h1_le : 1 ≤ (k + 2) ^ 2 * (t + 1) ^ 2 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.succ_pos t))
  have hL := forUpProg_spec (by decide : regSweepIdx ≠ regSweepLim) (.reg regT) body s₀ Inv
    (820 * (k + 2) ^ 2 * (t + 1) ^ 2)
    ⟨⟨⟨by simp [ht], fun i => by simp [hSNF.1.2.1 i], fun i j => by simp [hSNF.1.2.2 i j]⟩,
      by simp [hSNF.2.1], by simp [hSNF.2.2.1],
      fun i j => by simp [hSNF.2.2.2.1 i j], fun i j => by simp [hSNF.2.2.2.2 i j]⟩,
     fun reg _ hreg => by simp [show reg ≠ 42 by omega, show reg ≠ 43 by omega],
     fun _ _ _ _ _ _ _ => by simp⟩
    (fun c s hclt hc hcl ⟨hsnf, hregs, harrs⟩ => by
      have hct : c < t := by simpa [ht] using hclt
      have hs_p : s.regs regP = p.val := by
        rw [hregs regP (by decide) (Or.inr (Or.inl (by decide))), hp]
      have htake : (List.finRange t).take (c + 1) = (List.finRange t).take c ++ [⟨c, hct⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      dsimp only [body]
      rw [execPure_ite]
      simp only [RAMExpr.eval_reg, RAMExpr.eval_lt, RAMExpr.cost_reg, RAMExpr.cost_lt, hc, hs_p]
      by_cases hlt_c : p.val < c
      · simp only [hlt_c, ↓reduceIte, ite_one_ne_zero, ramSeq_cons_cons, ramSeq_singleton,
          execPure_seq, execPure_assign, RAMExpr.eval_reg, RAMExpr.cost_reg, hs_p, hc,
          RAMState.setReg_regs_ne _ (by decide : regSweepIdx ≠ regEP)]
        set s1 := (s.setReg regEP p.val).setReg regER c
        have hs1_SNF : RAMHasSNF (((List.finRange t).take c).foldl f st) s1 :=
          ramHasSNF_setReg (ramHasSNF_setReg hsnf (by decide) (by decide) (by decide))
            (by decide) (by decide) (by decide)
        have hne : (⟨c, hct⟩ : Fin t) ≠ p :=
          fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
        have heuc := snfEuclidColProg_spec (((List.finRange t).take c).foldl f st)
          (hfold_lt _) hne s1 hs1_SNF (by simp [s1]) (by simp [s1])
        refine ⟨by rw [heuc.2.1 regSweepIdx (by decide) (Or.inr (by decide))]; simp [s1, hc],
          by rw [heuc.2.1 regSweepLim (by decide) (Or.inr (by decide)),
              RAMState.setReg_regs_ne _ (by decide : regSweepLim ≠ regER),
              RAMState.setReg_regs_ne _ (by decide : regSweepLim ≠ regEP), hcl]; rfl,
          ⟨by
            rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only [f]; simp only [hlt_c, ↓reduceIte]
            exact ramHasSNF_setReg heuc.1 (by decide) (by decide) (by decide),
           fun reg hrE hreg => by
             simp only [RAMState.setReg_regs_ne _ (by omega : reg ≠ 42)]
             rw [heuc.2.1 reg hrE (by omega)]
             simp [s1, show reg ≠ 25 by omega, show reg ≠ 26 by omega, hregs reg hrE hreg],
           fun a hX hY hZ hW hM hBa => by
             rw [RAMState.setReg_arrs, heuc.2.2.1 a hX hY hZ hW hM hBa]
             simp [s1, harrs a hX hY hZ hW hM hBa]⟩, ?_⟩
        have hec : (snfEuclidColProg.execPure s1).2 ≤ 800 * (k + 2) ^ 2 * (t + 1) ^ 2 := heuc.2.2.2
        rw [mul_assoc] at hec ⊢; omega
      · simp only [hlt_c, ↓reduceIte, ite_zero_ne_zero, execPure_skip]
        refine ⟨hc, hcl, ⟨by
            rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only [f]; simp only [hlt_c, ↓reduceIte]
            exact ramHasSNF_setReg hsnf (by decide) (by decide) (by decide),
          fun reg hrE hreg => by simp [show reg ≠ 42 by omega, hregs reg hrE hreg],
          fun a hX hY hZ hW hM hBa => by simp [harrs a hX hY hZ hW hM hBa]⟩,
          by rw [mul_assoc]; omega⟩)
  have hfin : Inv t (clearRowRightProg.execPure s₀).1 := by
    simpa [clearRowRightProg, ht] using hL.2.2.1
  have hc : (clearRowRightProg.execPure s₀).2 ≤
      1 + 6 + t * (820 * (k + 2) ^ 2 * (t + 1) ^ 2 + 7) := by
    simpa [clearRowRightProg, ht] using hL.2.2.2
  have htake_t : (List.finRange t).take t = List.finRange t :=
    List.take_of_length_le (by simp)
  have hsnf_fin : RAMHasSNF (clearRowRight p (2 * k + 2) st) (clearRowRightProg.execPure s₀).1 := by
    have h1 := hfin.1; rw [htake_t] at h1; exact h1
  refine ⟨hsnf_fin, hfin.2.1, hfin.2.2, ?_⟩
  have hcost : ∀ c : ℕ, c ≤ 1 + 6 + t * (820 * (k + 2) ^ 2 * (t + 1) ^ 2 + 7) →
      c ≤ 850 * (k + 2) ^ 2 * (t + 1) ^ 3 := by
    intro c hc0
    have h1 : t * 7 + 7 ≤ 30 * (k + 2) ^ 2 * (t + 1) ^ 3 := by
      have : t + 1 ≤ (t + 1) ^ 3 := by nlinarith [sq_nonneg t]
      have : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      calc t * 7 + 7 = 7 * (t + 1) := by ring
        _ ≤ 30 * (t + 1) ^ 3 := by nlinarith
        _ ≤ 30 * (k + 2) ^ 2 * (t + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
    have h2 : t * (820 * (k + 2) ^ 2 * (t + 1) ^ 2) ≤ 820 * (k + 2) ^ 2 * (t + 1) ^ 3 := by
      have hle : t * (t + 1) ^ 2 ≤ (t + 1) ^ 3 := by
        calc t * (t + 1) ^ 2 ≤ (t + 1) * (t + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
          _ = (t + 1) ^ 3 := by ring
      calc t * (820 * (k + 2) ^ 2 * (t + 1) ^ 2)
          = (820 * (k + 2) ^ 2) * (t * (t + 1) ^ 2) := by ring
        _ ≤ (820 * (k + 2) ^ 2) * (t + 1) ^ 3 := Nat.mul_le_mul_left _ hle
        _ = 820 * (k + 2) ^ 2 * (t + 1) ^ 3 := by ring
    have hsum : 30 * (k + 2) ^ 2 * (t + 1) ^ 3 + 820 * (k + 2) ^ 2 * (t + 1) ^ 3 =
        850 * (k + 2) ^ 2 * (t + 1) ^ 3 := by ring
    rw [mul_add] at hc0; omega
  exact hcost _ hc

/-! ### Full Pivot Phase (`snfPivotPhaseProg`) -/

private def findNonzeroCond : RAMExpr :=
  .load arrMat (.add (.mul (.reg regScanR) (.reg regT)) (.reg regScanC))

private def findNonDivCond : RAMExpr :=
  .mul (.mul (.lt (.reg regP) (.reg regScanR)) (.lt (.reg regP) (.reg regScanC)))
    (.mod (.load arrMat (.add (.mul (.reg regScanR) (.reg regT)) (.reg regScanC)))
          (.reg regOldPP))

private def snfNonDivFixProg : RAMStmt :=
  ramSeq
    [ .assign regOldPP (.load arrMat (.add (.mul (.reg regP) (.reg regT)) (.reg regP))),
      findSubmatrixProg findNonDivCond,
      .ite (.reg regFound)
        (ramSeq
          [ .assign regSNFArg1 (.reg regP),
            .assign regSNFArg2 (.reg regFR),
            snfAddRowModProg,
            .assign regEP (.reg regP),
            .assign regER (.reg regFC),
            snfEuclidColProg ])
        .skip ]

private theorem snfNonDivFixProg_isPure : snfNonDivFixProg.IsPure :=
  ramSeq_isPure fun _ hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · trivial
    · exact findSubmatrixProg_isPure _
    · refine ⟨ramSeq_isPure fun _ hw => ?_, trivial⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · exact snfAddRowModProg_isPure
      · trivial
      · trivial
      · exact snfEuclidColProg_isPure

private theorem snfNonDivFixProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (st₃ : SNFState K L hK) (hlt₃ : SNFMatLt st₃) (p : Fin t) (s₅ : RAMState)
    (hSNF : RAMHasSNF st₃ s₅) (hp : s₅.regs regP = p.val) :
    let k := Nat.log 2 (∏ i : Fin t, K i) + 1
    let Pnd : Fin t → Fin t → Bool := fun r c =>
      decide (p.val < r.val ∧ p.val < c.val ∧ st₃.mat r c % st₃.mat p p ≠ 0)
    let stOut := match findSubmatrix p Pnd with
      | none => st₃
      | some (r₀, c₀) => euclidColLoop p c₀ (2 * k + 2) (addRowMod p r₀ st₃)
    RAMHasSNF stOut (snfNonDivFixProg.execPure s₅).1 ∧
    (∀ reg, reg ≠ regExp → (reg < 10 ∨ reg = regP ∨ reg = regPLim ∨ reg = regPhaseIdx ∨
      reg = regPhaseLim) → (snfNonDivFixProg.execPure s₅).1.regs reg = s₅.regs reg) ∧
    (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → a ≠ arrMat → a ≠ arrBasis →
      (snfNonDivFixProg.execPure s₅).1.arrs a = s₅.arrs a) ∧
    (snfNonDivFixProg.execPure s₅).2 ≤ 900 * (k + 2) ^ 2 * (t + 1) ^ 2 := by
  intro k Pnd stOut
  have hs5_t : s₅.regs regT = t := hSNF.1.1
  have hs5_pp : s₅.arrs arrMat (p.val * t + p.val) = st₃.mat p p := hSNF.2.2.2.1 p p
  have h1_le : 1 ≤ (k + 2) ^ 2 * (t + 1) ^ 2 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.succ_pos t))
  have hsq_le : (t + 1) ^ 2 ≤ (k + 2) ^ 2 * (t + 1) ^ 2 :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have hlin_le : t + 1 ≤ (k + 2) ^ 2 * (t + 1) ^ 2 :=
    le_trans (by simp [pow_two]) hsq_le
  simp only [snfNonDivFixProg, ramSeq_cons_cons, ramSeq_singleton, execPure_seq, execPure_assign,
    RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul, RAMExpr.cost_reg,
    RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul, hp, hs5_t, hs5_pp]
  set s5b := s₅.setReg regOldPP (st₃.mat p p)
  have hs5b_t : s5b.regs regT = t := by simp [s5b, hs5_t]
  have hs5b_p : s5b.regs regP = p.val := by simp [s5b, hp]
  have hs5b_old : s5b.regs regOldPP = st₃.mat p p := by simp [s5b]
  have hs5b_SNF : RAMHasSNF st₃ s5b :=
    ramHasSNF_setReg hSNF (by decide) (by decide) (by decide)
  have hfind2 := findSubmatrixProg_spec p Pnd findNonDivCond (by decide) s5b hs5b_t hs5b_p
    fun r c s ha hr hsr hsc => by
      simp only [findNonDivCond, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
        RAMExpr.eval_mul, RAMExpr.eval_mod, RAMExpr.eval_lt, ha, hr regT (Or.inl (by decide)),
        hr regP (Or.inl (by decide)), hr regOldPP (Or.inr (by decide)), hsr, hsc, hs5b_t, hs5b_p,
        hs5b_old, s5b, RAMState.setReg_arrs, hSNF.2.2.2.1 r c, Pnd, decide_eq_true_eq]
      by_cases h1 : p.val < r.val <;> by_cases h2 : p.val < c.val <;> simp [h1, h2]
  set s6 := ((findSubmatrixProg findNonDivCond).execPure s5b).1
  dsimp only [stOut]
  cases hf2 : findSubmatrix p Pnd with
  | none =>
    have hf0 : s6.regs regFound = 0 := by have h := hfind2.1; rw [hf2] at h; exact h
    rw [execPure_ite]; simp only [RAMExpr.eval_reg, RAMExpr.cost_reg, hf0, ite_zero_ne_zero,
                         execPure_skip]
    have hs6_SNF : RAMHasSNF st₃ s6 :=
      ⟨⟨by rw [hfind2.2.1 regT (Or.inl (by decide)), hs5b_t],
        fun i => by rw [hfind2.2.2.1]; exact hs5b_SNF.1.2.1 i,
        fun i j => by rw [hfind2.2.2.1]; exact hs5b_SNF.1.2.2 i j⟩,
       by rw [hfind2.2.1 regN (Or.inl (by decide))]; exact hs5b_SNF.2.1,
       by rw [hfind2.2.1 regBits (Or.inl (by decide))]; exact hs5b_SNF.2.2.1,
       fun i j => by rw [hfind2.2.2.1]; exact hs5b_SNF.2.2.2.1 i j,
       fun i j => by rw [hfind2.2.2.1]; exact hs5b_SNF.2.2.2.2 i j⟩
    refine ⟨hs6_SNF, fun reg _ hreg => by
        have : regP = 30 := rfl; have : regPLim = 31 := rfl
        have : regPhaseIdx = 40 := rfl; have : regPhaseLim = 41 := rfl
        rw [hfind2.2.1 reg (by omega)]; simp [s5b, show reg ≠ 39 by omega],
      fun a _ _ _ _ _ _ => by rw [hfind2.2.2.1]; simp [s5b], ?_⟩
    have h4 := hfind2.2.2.2; rw [mul_assoc]; omega
  | some rc =>
    obtain ⟨r₀, c₀⟩ := rc
    have ⟨hf1, hfr, hfc⟩ : s6.regs regFound = 1 ∧ s6.regs regFR = r₀.val ∧
        s6.regs regFC = c₀.val := by have h := hfind2.1; rw [hf2] at h; exact h
    have hcond_rc := (findSubmatrix_eq_lex p Pnd).2 r₀ c₀ hf2
    have hpr : p.val < r₀.val ∧ p.val < c₀.val := by
      have hP := hcond_rc.2.2.1
      simp only [Pnd, decide_eq_true_eq] at hP; exact ⟨hP.1, hP.2.1⟩
    have hne_pr : p ≠ r₀ := fun h => by subst h; omega
    have hne_cp : c₀ ≠ p := fun h => by subst h; omega
    have hs6_p : s6.regs regP = p.val := by rw [hfind2.2.1 regP (Or.inl (by decide)), hs5b_p]
    have hs6_SNF : RAMHasSNF st₃ s6 :=
      ⟨⟨by rw [hfind2.2.1 regT (Or.inl (by decide)), hs5b_t],
        fun i => by rw [hfind2.2.2.1]; exact hs5b_SNF.1.2.1 i,
        fun i j => by rw [hfind2.2.2.1]; exact hs5b_SNF.1.2.2 i j⟩,
       by rw [hfind2.2.1 regN (Or.inl (by decide))]; exact hs5b_SNF.2.1,
       by rw [hfind2.2.1 regBits (Or.inl (by decide))]; exact hs5b_SNF.2.2.1,
       fun i j => by rw [hfind2.2.2.1]; exact hs5b_SNF.2.2.2.1 i j,
       fun i j => by rw [hfind2.2.2.1]; exact hs5b_SNF.2.2.2.2 i j⟩
    rw [execPure_ite]; simp only [RAMExpr.eval_reg, RAMExpr.cost_reg, hf1, ite_one_ne_zero,
                         execPure_seq, execPure_assign, hs6_p,
                         RAMState.setReg_regs_ne _ (by decide : regFR ≠ regSNFArg1), hfr]
    set s7 := (s6.setReg regSNFArg1 p.val).setReg regSNFArg2 r₀.val
    have hs7_SNF : RAMHasSNF st₃ s7 :=
      ramHasSNF_setReg (ramHasSNF_setReg hs6_SNF (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
    have hadd := snfAddRowModProg_spec st₃ hne_pr s7 hs7_SNF (by simp [s7]) (by simp [s7])
    set st₄ := addRowMod p r₀ st₃
    set s8 := (snfAddRowModProg.execPure s7).1
    have hlt₄ : SNFMatLt st₄ := addRowMod_matLt p r₀ hlt₃
    have hs8_p : s8.regs regP = p.val := by
      rw [hadd.2.1 regP (Or.inr (by decide))]; simp [s7, hs6_p]
    have hs8_fc : s8.regs regFC = c₀.val := by
      rw [hadd.2.1 regFC (Or.inr (by decide))]; simp [s7, hfc]
    rw [hs8_p, RAMState.setReg_regs_ne _ (by decide : regFC ≠ regEP), hs8_fc]
    set s9 := (s8.setReg regEP p.val).setReg regER c₀.val
    have hs9_SNF : RAMHasSNF st₄ s9 :=
      ramHasSNF_setReg (ramHasSNF_setReg hadd.1 (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
    have heuc := snfEuclidColProg_spec st₄ hlt₄ hne_cp s9 hs9_SNF (by simp [s9]) (by simp [s9])
    refine ⟨heuc.1, fun reg hrE hreg => by
        have : regP = 30 := rfl; have : regPLim = 31 := rfl
        have : regPhaseIdx = 40 := rfl; have : regPhaseLim = 41 := rfl
        rw [heuc.2.1 reg hrE (by omega)]
        simp only [s9, RAMState.setReg_regs_ne _ (by omega : reg ≠ 26),
          RAMState.setReg_regs_ne _ (by omega : reg ≠ 25)]
        rw [hadd.2.1 reg (by omega)]
        simp only [s7, RAMState.setReg_regs_ne _ (by omega : reg ≠ 21),
          RAMState.setReg_regs_ne _ (by omega : reg ≠ 20)]
        rw [hfind2.2.1 reg (by omega)]; simp [s5b, show reg ≠ 39 by omega],
      fun a hX hY hZ hW hM hBa => by
        rw [heuc.2.2.1 a hX hY hZ hW hM hBa]; simp only [s9, RAMState.setReg_arrs]
        rw [hadd.2.2.1 a hM]; simp only [s7, RAMState.setReg_arrs]
        rw [hfind2.2.2.1]; simp [s5b], ?_⟩
    have h4 := hfind2.2.2.2; have h5 := hadd.2.2.2
    have h6 : (snfEuclidColProg.execPure s9).2 ≤ 800 * (k + 2) ^ 2 * (t + 1) ^ 2 := heuc.2.2.2
    rw [mul_assoc] at h6 ⊢; omega

private def snfPivotPhaseProg : RAMStmt :=
  .seq (.assign regOldPP (.load arrMat (.add (.mul (.reg regP) (.reg regT)) (.reg regP))))
    (.ite (.eq (.reg regOldPP) (.const 0))
      (ramSeq
        [ findSubmatrixProg findNonzeroCond,
          .ite (.reg regFound)
            (ramSeq
              [ .assign regSNFArg1 (.reg regP), .assign regSNFArg2 (.reg regFR), snfSwapRowsProg,
                .assign regSNFArg1 (.reg regP), .assign regSNFArg2 (.reg regFC), snfSwapColsProg ])
            .skip ])
      (ramSeq
        [ clearColBelowProg,
          clearRowRightProg,
          .ite (.lt (.load arrMat (.add (.mul (.reg regP) (.reg regT)) (.reg regP)))
            (.reg regOldPP))
            .skip
            (ramSeq
              [ .assign regSNFArg1 (.reg regP),
                snfGcdDiagProg,
                .ite (.lt (.load arrMat (.add (.mul (.reg regP) (.reg regT)) (.reg regP)))
                          (.reg regOldPP))
                  .skip
                  snfNonDivFixProg ]) ]))

private theorem snfPivotPhaseProg_isPure : snfPivotPhaseProg.IsPure := by
  unfold snfPivotPhaseProg
  refine ⟨trivial, ⟨ramSeq_isPure fun _ h => ?_, ramSeq_isPure fun _ h => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact findSubmatrixProg_isPure _
    · refine ⟨ramSeq_isPure fun _ hu => ?_, trivial⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · trivial
      · exact snfSwapRowsProg_isPure
      · trivial
      · trivial
      · exact snfSwapColsProg_isPure
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact clearColBelowProg_isPure
    · exact clearRowRightProg_isPure
    · refine ⟨trivial, ramSeq_isPure fun _ hu => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · trivial
      · exact snfGcdDiagProg_isPure
      · exact ⟨trivial, snfNonDivFixProg_isPure⟩

private theorem snfPivotPhaseProg_spec {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (st : SNFState K L hK) (hlt : SNFMatLt st) (p : Fin t) (s₀ : RAMState)
    (hSNF : RAMHasSNF st s₀) (hp : s₀.regs regP = p.val) :
    let k := Nat.log 2 (∏ i : Fin t, K i) + 1
    RAMHasSNF (snfPivotPhase p (2 * k + 2) st) (snfPivotPhaseProg.execPure s₀).1 ∧
    (∀ reg, reg ≠ regExp → (reg < 10 ∨ reg = regP ∨ reg = regPLim ∨ reg = regPhaseIdx ∨
      reg = regPhaseLim) → (snfPivotPhaseProg.execPure s₀).1.regs reg = s₀.regs reg) ∧
    (∀ a, a ≠ arrX → a ≠ arrY → a ≠ arrZ → a ≠ arrW → a ≠ arrMat → a ≠ arrBasis →
      (snfPivotPhaseProg.execPure s₀).1.arrs a = s₀.arrs a) ∧
    (snfPivotPhaseProg.execPure s₀).2 ≤ 2200 * (k + 2) ^ 2 * (t + 1) ^ 3 := by
  intro k
  have ht : s₀.regs regT = t := hSNF.1.1
  have hmat := hSNF.2.2.2.1
  have h1_cub : 1 ≤ (k + 2) ^ 2 * (t + 1) ^ 3 :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.succ_pos t))
  have hsq_cub : (t + 1) ^ 2 ≤ (t + 1) ^ 3 := by
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hlin_cub : t + 1 ≤ (t + 1) ^ 3 := le_trans (by simp [pow_two]) hsq_cub
  have hk_sq : k + 2 ≤ (k + 2) ^ 2 := by simp [pow_two]
  have hksq_pos : 1 ≤ (k + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hcb_le : (k + 2) * (t + 1) ^ 2 ≤ (k + 2) ^ 2 * (t + 1) ^ 3 :=
    Nat.mul_le_mul hk_sq hsq_cub
  have hgcd_le : k + 1 ≤ (k + 2) ^ 2 * (t + 1) ^ 3 :=
    le_trans (le_trans (by omega : k + 1 ≤ k + 2) hk_sq)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos t)))
  have hf_le : (t + 1) ^ 2 ≤ (k + 2) ^ 2 * (t + 1) ^ 3 :=
    le_trans hsq_cub (Nat.le_mul_of_pos_left _ hksq_pos)
  have ha_le : t + 1 ≤ (k + 2) ^ 2 * (t + 1) ^ 3 :=
    le_trans hlin_cub (Nat.le_mul_of_pos_left _ hksq_pos)
  have he_le : (k + 2) ^ 2 * (t + 1) ^ 2 ≤ (k + 2) ^ 2 * (t + 1) ^ 3 :=
    Nat.mul_le_mul_left _ hsq_cub
  rw [snfPivotPhaseProg, execPure_seq, execPure_assign]
  simp only [RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul,
    RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul]
  rw [hp, ht, hmat p p]
  set s1 := s₀.setReg regOldPP (st.mat p p)
  have hs1_old : s1.regs regOldPP = st.mat p p := by simp [s1]
  have hs1_SNF : RAMHasSNF st s1 :=
    ⟨⟨by simp [s1, ht], fun i => by simp [s1, hSNF.1.2.1 i],
      fun i j => by simp [s1, hSNF.1.2.2 i j]⟩,
     by simp [s1, hSNF.2.1], by simp [s1, hSNF.2.2.1],
     fun i j => by simp [s1, hmat i j], fun i j => by simp [s1, hSNF.2.2.2.2 i j]⟩
  have hs1_p : s1.regs regP = p.val := by simp [s1, hp]
  rw [execPure_ite]
  simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_eq, RAMExpr.cost_const,
    RAMExpr.cost_reg, RAMExpr.cost_eq, hs1_old, snfPivotPhase_eq]
  by_cases hpp0 : st.mat p p = 0
  · simp only [hpp0, ↓reduceIte, ite_one_ne_zero, ramSeq_cons_cons, ramSeq_singleton,
      execPure_seq]
    have hfind := findSubmatrixProg_spec p (fun r c => decide (st.mat r c ≠ 0)) findNonzeroCond
      (by decide) s1 (by simp [s1, ht]) hs1_p fun r c s ha hr hsr hsc => by
        simp only [findNonzeroCond, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
          RAMExpr.eval_mul, ha, hr regT (Or.inl (by decide)), hsr, hsc, s1, RAMState.setReg_arrs,
          RAMState.setReg_regs_ne _ (by decide : regT ≠ regOldPP), ht, hmat r c,
          decide_eq_true_eq]
    set s2 := ((findSubmatrixProg findNonzeroCond).execPure s1).1
    cases hf : findSubmatrix p (fun r c => decide (st.mat r c ≠ 0)) with
    | none =>
      have hf0 : s2.regs regFound = 0 := by have h := hfind.1; rw [hf] at h; exact h
      rw [execPure_ite]; simp only [RAMExpr.eval_reg, RAMExpr.cost_reg, hf0, ite_zero_ne_zero,
                           execPure_skip]
      have hs2_SNF : RAMHasSNF st s2 :=
        ⟨⟨by rw [hfind.2.1 regT (Or.inl (by decide))]; simp [s1, ht],
          fun i => by rw [hfind.2.2.1]; simp [s1, hSNF.1.2.1 i],
          fun i j => by rw [hfind.2.2.1]; simp [s1, hSNF.1.2.2 i j]⟩,
         by rw [hfind.2.1 regN (Or.inl (by decide))]; simp [s1, hSNF.2.1],
         by rw [hfind.2.1 regBits (Or.inl (by decide))]; simp [s1, hSNF.2.2.1],
         fun i j => by rw [hfind.2.2.1]; simp [s1, hmat i j],
         fun i j => by rw [hfind.2.2.1]; simp [s1, hSNF.2.2.2.2 i j]⟩
      refine ⟨hs2_SNF, fun reg _ hreg => by
          have : regP = 30 := rfl; have : regPLim = 31 := rfl
          have : regPhaseIdx = 40 := rfl; have : regPhaseLim = 41 := rfl
          rw [hfind.2.1 reg (by omega)]; simp [s1, show reg ≠ 39 by omega],
        fun a _ _ _ _ _ _ => by rw [hfind.2.2.1]; simp [s1], ?_⟩
      have hfc := hfind.2.2.2; rw [mul_assoc]; omega
    | some rc =>
      obtain ⟨r₀, c₀⟩ := rc
      have ⟨hf1, hfr, hfc⟩ : s2.regs regFound = 1 ∧ s2.regs regFR = r₀.val ∧
          s2.regs regFC = c₀.val := by have h := hfind.1; rw [hf] at h; exact h
      rw [execPure_ite]; simp only [RAMExpr.eval_reg, RAMExpr.cost_reg, hf1, ite_one_ne_zero,
                           execPure_seq, execPure_assign]
      have hs2_p : s2.regs regP = p.val := by rw [hfind.2.1 regP (Or.inl (by decide)), hs1_p]
      have hs2_SNF : RAMHasSNF st s2 :=
        ⟨⟨by rw [hfind.2.1 regT (Or.inl (by decide))]; simp [s1, ht],
          fun i => by rw [hfind.2.2.1]; simp [s1, hSNF.1.2.1 i],
          fun i j => by rw [hfind.2.2.1]; simp [s1, hSNF.1.2.2 i j]⟩,
         by rw [hfind.2.1 regN (Or.inl (by decide))]; simp [s1, hSNF.2.1],
         by rw [hfind.2.1 regBits (Or.inl (by decide))]; simp [s1, hSNF.2.2.1],
         fun i j => by rw [hfind.2.2.1]; simp [s1, hmat i j],
         fun i j => by rw [hfind.2.2.1]; simp [s1, hSNF.2.2.2.2 i j]⟩
      rw [hs2_p, RAMState.setReg_regs_ne _ (by decide : regFR ≠ regSNFArg1), hfr]
      set s3 := (s2.setReg regSNFArg1 p.val).setReg regSNFArg2 r₀.val
      have hs3_SNF : RAMHasSNF st s3 :=
        ramHasSNF_setReg (ramHasSNF_setReg hs2_SNF (by decide) (by decide) (by decide))
          (by decide) (by decide) (by decide)
      have hswR := snfSwapRowsProg_spec st p r₀ s3 hs3_SNF (by simp [s3]) (by simp [s3])
      set s4 := (snfSwapRowsProg.execPure s3).1
      have hs4_p : s4.regs regP = p.val := by
        rw [hswR.2.1 regP (Or.inr (by decide))]; simp [s3, hs2_p]
      have hs4_fc : s4.regs regFC = c₀.val := by
        rw [hswR.2.1 regFC (Or.inr (by decide))]; simp [s3, hfc]
      rw [hs4_p, RAMState.setReg_regs_ne _ (by decide : regFC ≠ regSNFArg1), hs4_fc]
      set s5 := (s4.setReg regSNFArg1 p.val).setReg regSNFArg2 c₀.val
      have hs5_SNF : RAMHasSNF (swapRows p r₀ st) s5 :=
        ramHasSNF_setReg (ramHasSNF_setReg hswR.1 (by decide) (by decide) (by decide))
          (by decide) (by decide) (by decide)
      have hswC := snfSwapColsProg_spec (swapRows p r₀ st) p c₀ s5 hs5_SNF (by simp [s5])
        (by simp [s5])
      refine ⟨hswC.1, fun reg _ hreg => by
          have : regP = 30 := rfl; have : regPLim = 31 := rfl
          have : regPhaseIdx = 40 := rfl; have : regPhaseLim = 41 := rfl
          rw [hswC.2.1 reg (by omega)]
          simp only [s5, RAMState.setReg_regs_ne _ (by omega : reg ≠ 21),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 20)]
          rw [hswR.2.1 reg (by omega)]
          simp only [s3, RAMState.setReg_regs_ne _ (by omega : reg ≠ 21),
            RAMState.setReg_regs_ne _ (by omega : reg ≠ 20)]
          rw [hfind.2.1 reg (by omega)]
          simp [s1, show reg ≠ 39 by omega],
        fun a _ _ _ _ haM haB => by
          rw [hswC.2.2.1 a haM haB]; simp only [s5, RAMState.setReg_arrs]
          rw [hswR.2.2.1 a haM]; simp only [s3, RAMState.setReg_arrs]
          rw [hfind.2.2.1]; simp [s1], ?_⟩
      have h1 := hfind.2.2.2; have h2 := hswR.2.2.2; have h3 := hswC.2.2.2
      rw [mul_assoc]; omega
  · simp only [hpp0, ↓reduceIte, ite_zero_ne_zero, ramSeq_cons_cons, ramSeq_singleton,
      execPure_seq]
    have hcb := clearColBelowProg_spec st p s1 hs1_SNF hs1_p
    set st₁ := clearColBelow p (2 * k + 2) st
    set s2 := (clearColBelowProg.execPure s1).1
    have hlt₁ : SNFMatLt st₁ := clearColBelow_matLt p (2 * k + 2) hlt
    have hs2_p : s2.regs regP = p.val := by
      rw [hcb.2.1 regP (Or.inr (Or.inl (by decide))), hs1_p]
    have hcr := clearRowRightProg_spec st₁ hlt₁ p s2 hcb.1 hs2_p
    set st₂ := clearRowRight p (2 * k + 2) st₁
    set s3 := (clearRowRightProg.execPure s2).1
    have hlt₂ : SNFMatLt st₂ := clearRowRight_matLt p (2 * k + 2) hlt₁
    have hs3_p : s3.regs regP = p.val := by
      rw [hcr.2.1 regP (by decide) (Or.inr (Or.inl (by decide))), hs2_p]
    have hs3_old : s3.regs regOldPP = st.mat p p := by
      rw [hcr.2.1 regOldPP (by decide) (Or.inr (Or.inl (by decide))),
        hcb.2.1 regOldPP (Or.inr (Or.inl (by decide)))]; exact hs1_old
    have hs3_t : s3.regs regT = t := hcr.1.1.1
    have hs3_pp : s3.arrs arrMat (p.val * t + p.val) = st₂.mat p p := hcr.1.2.2.2.1 p p
    rw [execPure_ite]
    simp only [RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul,
      RAMExpr.eval_lt, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul,
      RAMExpr.cost_lt, hs3_p, hs3_t, hs3_pp, hs3_old]
    by_cases hdrop1 : st₂.mat p p < st.mat p p
    · simp only [hdrop1, ↓reduceIte, ite_one_ne_zero, execPure_skip]
      refine ⟨hcr.1, fun reg hrE hreg => by
          have : regP = 30 := rfl; have : regPLim = 31 := rfl
          have : regPhaseIdx = 40 := rfl; have : regPhaseLim = 41 := rfl
          rw [hcr.2.1 reg hrE (by omega), hcb.2.1 reg (by omega)]
          simp [s1, show reg ≠ 39 by omega],
        fun a hX hY hZ hW hM hBa => by
          rw [hcr.2.2.1 a hX hY hZ hW hM hBa, hcb.2.2.1 a hM]; simp [s1], ?_⟩
      have h1 : (clearColBelowProg.execPure s1).2 ≤ 300 * (k + 2) * (t + 1) ^ 2 := hcb.2.2.2
      have h2 : (clearRowRightProg.execPure s2).2 ≤ 850 * (k + 2) ^ 2 * (t + 1) ^ 3 := hcr.2.2.2
      rw [mul_assoc] at h1 h2 ⊢; omega
    · simp only [hdrop1, ↓reduceIte, ite_zero_ne_zero, execPure_seq, execPure_assign,
        RAMExpr.eval_reg, RAMExpr.cost_reg, hs3_p]
      set s4 := s3.setReg regSNFArg1 p.val
      have hs4_SNF : RAMHasSNF st₂ s4 :=
        ramHasSNF_setReg hcr.1 (by decide) (by decide) (by decide)
      have hgcd := snfGcdDiagProg_spec st₂ p (hlt₂ p p) s4 hs4_SNF (by simp [s4])
      set st₃ := gcdDiag p st₂
      set s5 := (snfGcdDiagProg.execPure s4).1
      have hlt₃ : SNFMatLt st₃ := gcdDiag_matLt p hlt₂
      have hs5_p : s5.regs regP = p.val := by
        rw [hgcd.2.1 regP (Or.inr (by decide))]; simp [s4, hs3_p]
      have hs5_old : s5.regs regOldPP = st.mat p p := by
        rw [hgcd.2.1 regOldPP (Or.inr (by decide))]; simp [s4, hs3_old]
      have hs5_t : s5.regs regT = t := hgcd.1.1.1
      have hs5_pp : s5.arrs arrMat (p.val * t + p.val) = st₃.mat p p := hgcd.1.2.2.2.1 p p
      rw [execPure_ite]
      simp only [RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_mul,
        RAMExpr.eval_lt, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul,
        RAMExpr.cost_lt, hs5_p, hs5_t, hs5_pp, hs5_old]
      by_cases hdrop2 : st₃.mat p p < st.mat p p
      · simp only [hdrop2, ↓reduceIte, ite_one_ne_zero, execPure_skip]
        refine ⟨hgcd.1, fun reg hrE hreg => by
            have : regP = 30 := rfl; have : regPLim = 31 := rfl
            have : regPhaseIdx = 40 := rfl; have : regPhaseLim = 41 := rfl
            rw [hgcd.2.1 reg (by omega)]
            simp only [s4, RAMState.setReg_regs_ne _ (by omega : reg ≠ 20)]
            rw [hcr.2.1 reg hrE (by omega), hcb.2.1 reg (by omega)]
            simp [s1, show reg ≠ 39 by omega],
          fun a hX hY hZ hW hM hBa => by
            rw [hgcd.2.2.1 a hM]; simp only [s4, RAMState.setReg_arrs]
            rw [hcr.2.2.1 a hX hY hZ hW hM hBa, hcb.2.2.1 a hM]; simp [s1], ?_⟩
        have h1 : (clearColBelowProg.execPure s1).2 ≤ 300 * (k + 2) * (t + 1) ^ 2 := hcb.2.2.2
        have h2 : (clearRowRightProg.execPure s2).2 ≤ 850 * (k + 2) ^ 2 * (t + 1) ^ 3 := hcr.2.2.2
        have h3 : (snfGcdDiagProg.execPure s4).2 ≤ 70 * (k + 1) := hgcd.2.2.2
        rw [mul_assoc] at h1 h2 ⊢; omega
      · simp only [hdrop2, ↓reduceIte, ite_zero_ne_zero]
        have hnd := snfNonDivFixProg_spec st₃ hlt₃ p s5 hgcd.1 hs5_p
        refine ⟨hnd.1, fun reg hrE hreg => by
            rw [hnd.2.1 reg hrE hreg]
            have : regP = 30 := rfl; have : regPLim = 31 := rfl
            have : regPhaseIdx = 40 := rfl; have : regPhaseLim = 41 := rfl
            rw [hgcd.2.1 reg (by omega)]
            simp only [s4, RAMState.setReg_regs_ne _ (by omega : reg ≠ 20)]
            rw [hcr.2.1 reg hrE (by omega), hcb.2.1 reg (by omega)]
            simp [s1, show reg ≠ 39 by omega],
          fun a hX hY hZ hW hM hBa => by
            rw [hnd.2.2.1 a hX hY hZ hW hM hBa, hgcd.2.2.1 a hM]
            simp only [s4, RAMState.setReg_arrs]
            rw [hcr.2.2.1 a hX hY hZ hW hM hBa, hcb.2.2.1 a hM]; simp [s1], ?_⟩
        have h1 : (clearColBelowProg.execPure s1).2 ≤ 300 * (k + 2) * (t + 1) ^ 2 := hcb.2.2.2
        have h2 : (clearRowRightProg.execPure s2).2 ≤ 850 * (k + 2) ^ 2 * (t + 1) ^ 3 := hcr.2.2.2
        have h3 : (snfGcdDiagProg.execPure s4).2 ≤ 70 * (k + 1) := hgcd.2.2.2
        have h4 : (snfNonDivFixProg.execPure s5).2 ≤ 900 * (k + 2) ^ 2 * (t + 1) ^ 2 := hnd.2.2.2
        rw [mul_assoc] at h1 h2 h4 ⊢; omega

/-! ### Extraction Loop & Full `conBasisProg` -/

private def extractSNFProg : RAMStmt :=
  .seq (.assign regR (.const 0))
    (forUpProg regP regPLim (.reg regT)
      (ramSeq
        [ .assign regFound (.load arrMat (.add (.mul (.reg regP) (.reg regT)) (.reg regP))),
          .ite (.eq (.reg regFound) (.const 0))
            (.assign regFound (.reg regN))
            .skip,
          .ite (.lt (.const 1) (.reg regFound))
            (ramSeq
              [ .store arrFactors (.reg regR) (.reg regFound),
                forUpProg 10 11 (.reg regT)
                  (.store arrBasisOut (.add (.mul (.reg regR) (.reg regT)) (.reg 10))
                    (.load arrBasis (.add (.mul (.reg regP) (.reg regT)) (.reg 10)))),
                .assign regR (.add (.reg regR) (.const 1)) ])
            .skip ]))

private theorem extractSNFProg_isPure : extractSNFProg.IsPure :=
  ⟨trivial, forUpProg_isPure (ramSeq_isPure fun _ h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · trivial
    · exact ⟨trivial, trivial⟩
    · exact ⟨ramSeq_isPure fun _ hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · trivial
        · exact forUpProg_isPure trivial
        · trivial, trivial⟩)⟩

/-- Pure `RAMStmt` implementing `Lemma \ref{ConBasis}` (`main.tex:197-199`): transforms a monomial
group presentation `(t, K, L)` in `(regT, arrK, arrL)` into invariant factors `m₀ ∣ … ∣ m_{r-1}`
in `(regR, regN, arrFactors)` and canonical basis `y₀, …, y_{r-1}` in `arrBasisOut` in
`poly(t, log N)` deterministic RAM steps and zero oracle queries. -/
def conBasisProg : RAMStmt :=
  ramSeq
    [ initSNFProg,
      forUpProg regP regPLim (.reg regT)
        (forUpProg regPhaseIdx regPhaseLim (.add (.reg regBits) (.const 2)) snfPivotPhaseProg),
      extractSNFProg ]

/-- `conBasisProg` is a pure (deterministic, oracle-free) `RAMStmt`. -/
theorem conBasisProg_isPure : conBasisProg.IsPure :=
  ramSeq_isPure fun _ h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact initSNFProg_isPure
    · exact forUpProg_isPure (forUpProg_isPure snfPivotPhaseProg_isPure)
    · exact extractSNFProg_isPure

private theorem extractSNFProg_spec {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK : ∀ i, 0 < K i) (s₀ : RAMState) (hSNF : RAMHasSNF (snfRun K L hK) s₀) :
    RAMHasBasisOut (snfFactors K L hK) (snfBasis K L hK) (extractSNFProg.execPure s₀).1 ∧
    (extractSNFProg.execPure s₀).2 ≤ 40 * (t + 1) ^ 2 := by
  obtain ⟨⟨ht, _, _⟩, hN, _, hmat, hbas⟩ := hSNF
  set N := ∏ i : Fin t, K i
  set st := snfRun K L hK
  let eff (i : Fin t) : ℕ := snfEffDiag K L hK i
  let activePref (m : ℕ) : List (Fin t) :=
    ((List.finRange t).take m).filter fun i => decide (2 ≤ eff i)
  set s1 := s₀.setReg regR 0
  let copyBasis := forUpProg 10 11 (.reg regT)
    (.store arrBasisOut (.add (.mul (.reg regR) (.reg regT)) (.reg 10))
      (.load arrBasis (.add (.mul (.reg regP) (.reg regT)) (.reg 10))))
  let body := ramSeq
    [ .assign regFound (.load arrMat (.add (.mul (.reg regP) (.reg regT)) (.reg regP))),
      .ite (.eq (.reg regFound) (.const 0)) (.assign regFound (.reg regN)) .skip,
      .ite (.lt (.const 1) (.reg regFound))
        (ramSeq [.store arrFactors (.reg regR) (.reg regFound), copyBasis,
          .assign regR (.add (.reg regR) (.const 1))])
        .skip ]
  let Inv (m : ℕ) (s : RAMState) : Prop :=
    s.regs regT = t ∧ s.regs regN = N ∧
    s.arrs arrMat = s₀.arrs arrMat ∧ s.arrs arrBasis = s₀.arrs arrBasis ∧
    s.regs regR = (activePref m).length ∧
    (∀ (k : ℕ) (hk : k < (activePref m).length),
      s.arrs arrFactors k = eff ((activePref m)[k]'hk)) ∧
    (∀ (k : ℕ) (hk : k < (activePref m).length) (j : Fin t),
      s.arrs arrBasisOut (k * t + j.val) = ((st.basis ((activePref m)[k]'hk)).exp j).val)
  have hs1_t : RAMExpr.eval s1 (.reg regT) = t := by simp [s1, ht]
  have hL := forUpProg_spec (by decide : regP ≠ regPLim) (.reg regT) body s1 Inv (20 * t + 30)
    ⟨by simp [s1, ht], by simp [s1, hN], by simp [s1], by simp [s1], by simp [s1, activePref],
     fun _ hk => by simp [activePref] at hk, fun _ hk => by simp [activePref] at hk⟩
    (fun i s hilt hi hil ⟨hst, hsN, hsM, hsB, hsR, hsF, hsO⟩ => by
      have hit : i < t := by rwa [hs1_t] at hilt
      have htake : (List.finRange t).take (i + 1) = (List.finRange t).take i ++ [⟨i, hit⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      have hpref : activePref (i + 1) =
          activePref i ++ (if 2 ≤ eff ⟨i, hit⟩ then [⟨i, hit⟩] else []) := by
        by_cases h2 : 2 ≤ eff ⟨i, hit⟩ <;> simp [activePref, htake, h2]
      have hmat_ii : s.arrs arrMat (i * t + i) = st.mat ⟨i, hit⟩ ⟨i, hit⟩ := by
        rw [hsM]; exact hmat ⟨i, hit⟩ ⟨i, hit⟩
      dsimp only [body]
      simp only [ramSeq_cons_cons, ramSeq_singleton, execPure_seq, execPure_assign, execPure_ite,
        execPure_skip, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
        RAMExpr.eval_mul, RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
        RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt,
        hi, hst, hmat_ii, RAMState.setReg_regs_same,
        RAMState.setReg_regs_ne _ (by decide : regN ≠ regFound), hsN]
      set p2 := if (if st.mat ⟨i, hit⟩ ⟨i, hit⟩ = 0 then 1 else 0) ≠ 0 then
          ((s.setReg regFound (st.mat ⟨i, hit⟩ ⟨i, hit⟩)).setReg regFound N, 1 + 1 + 1 + (1 + 1))
        else (s.setReg regFound (st.mat ⟨i, hit⟩ ⟨i, hit⟩), 1 + 1 + 1 + 1)
      have hs2_f : p2.1.regs regFound = eff ⟨i, hit⟩ := by
        dsimp only [p2]; by_cases h0 : st.mat ⟨i, hit⟩ ⟨i, hit⟩ = 0 <;>
          simp [eff, snfEffDiag_eq, h0, st, N]
      have hs2_reg : ∀ reg, reg ≠ regFound → p2.1.regs reg = s.regs reg := fun reg hne => by
        dsimp only [p2]; split_ifs <;> simp [hne]
      have hs2_arr : p2.1.arrs = s.arrs := by dsimp only [p2]; split_ifs <;> simp
      have hs2_c : p2.2 ≤ 5 := by dsimp only [p2]; split_ifs <;> omega
      set s2 := p2.1
      simp only [hs2_f]
      by_cases hge2 : 1 < eff ⟨i, hit⟩
      · have h2 : 2 ≤ eff ⟨i, hit⟩ := by omega
        simp only [hge2, ↓reduceIte, ite_one_ne_zero, execPure_store, RAMExpr.eval_reg,
          RAMExpr.cost_reg, hs2_f, hs2_reg regR (by decide), hsR]
        set s3 := s2.setArr arrFactors (activePref i).length (eff ⟨i, hit⟩)
        let cpBody : RAMStmt :=
          .store arrBasisOut (.add (.mul (.reg regR) (.reg regT)) (.reg 10))
            (.load arrBasis (.add (.mul (.reg regP) (.reg regT)) (.reg 10)))
        let InvCp (m : ℕ) (u : RAMState) : Prop :=
          (∀ reg, (reg < 10 ∨ 12 ≤ reg) → u.regs reg = s3.regs reg) ∧
          (∀ a, a ≠ arrBasisOut → u.arrs a = s3.arrs a) ∧
          (∀ (k : ℕ) (hk : k < (activePref i).length) (j : Fin t),
            u.arrs arrBasisOut (k * t + j.val) = ((st.basis ((activePref i)[k]'hk)).exp j).val) ∧
          (∀ j : Fin t, j.val < m →
            u.arrs arrBasisOut ((activePref i).length * t + j.val) =
              ((st.basis ⟨i, hit⟩).exp j).val)
        have hs3_t : RAMExpr.eval s3 (.reg regT) = t := by
          simp [s3, hs2_reg regT (by decide), hst]
        have hs3_R : s3.regs regR = (activePref i).length := by
          simp [s3, hs2_reg regR (by decide), hsR]
        have hs3_P : s3.regs regP = i := by simp [s3, hs2_reg regP (by decide), hi]
        have hcp := forUpProg_spec (by decide : 10 ≠ 11) (.reg regT) cpBody s3 InvCp 13
          ⟨fun reg hreg => by simp [show reg ≠ 10 by omega, show reg ≠ 11 by omega],
           fun _ _ => by simp,
           fun k hk j => by
             simp only [RAMState.setReg_arrs, s3,
               RAMState.setArr_arrs_ne_arr _ (by decide : arrBasisOut ≠ arrFactors), hs2_arr]
             exact hsO k hk j,
           fun _ h => absurd h (Nat.not_lt_zero _)⟩
          (fun j u hjlt h10 h11 ⟨hureg, huarr, huold, hunew⟩ => by
            have hjt : j < t := by rwa [hs3_t] at hjlt
            have hu_t : u.regs regT = t := by
              rw [hureg regT (Or.inl (by decide))]; simpa using hs3_t
            have hu_R : u.regs regR = (activePref i).length := by
              rw [hureg regR (Or.inl (by decide)), hs3_R]
            have hu_P : u.regs regP = i := by rw [hureg regP (Or.inr (by decide)), hs3_P]
            have hu_B : u.arrs arrBasis (i * t + j) = ((st.basis ⟨i, hit⟩).exp ⟨j, hjt⟩).val := by
              rw [huarr arrBasis (by decide)]; simp only [s3,
                RAMState.setArr_arrs_ne_arr _ (by decide : arrBasis ≠ arrFactors), hs2_arr, hsB]
              exact hbas ⟨i, hit⟩ ⟨j, hjt⟩
            refine ⟨by simpa [cpBody, execPure_store] using h10,
              by simpa [cpBody, execPure_store] using h11,
              ⟨fun reg hreg => by
                 simp [cpBody, show reg ≠ 10 by omega, hureg reg hreg],
               fun a ha => by
                 ext idx
                 simp only [cpBody, execPure_store, RAMState.setReg_arrs,
                   RAMState.setArr_arrs_ne_arr _ ha]
                 rw [huarr a ha], ?_, ?_⟩,
              by simp [cpBody]⟩
            · intro k hk j'
              simp only [cpBody, execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
                RAMExpr.eval_add, RAMExpr.eval_mul, RAMState.setReg_arrs, hu_R, hu_t, h10]
              have hne : k * t + j'.val ≠ (activePref i).length * t + j := by
                have hlt1 : k * t + j'.val < (k + 1) * t := by rw [add_mul, one_mul]; omega
                have hle2 : (k + 1) * t ≤ (activePref i).length * t :=
                  Nat.mul_le_mul_right t (by omega)
                omega
              rw [RAMState.setArr_arrs_ne_idx _ _ hne]
              exact huold k hk j'
            · intro j' hj'
              simp only [cpBody, execPure_store, RAMExpr.eval_reg, RAMExpr.eval_load,
                RAMExpr.eval_add, RAMExpr.eval_mul, RAMState.setReg_arrs, hu_R, hu_t, hu_P, h10,
                hu_B]
              by_cases hjEq : j'.val = j
              · have hj_fin : j' = ⟨j, hjt⟩ := Fin.ext hjEq
                rw [hjEq, RAMState.setArr_arrs_same, hj_fin]
              · have hne : (activePref i).length * t + j'.val ≠ (activePref i).length * t + j := by
                  omega
                rw [RAMState.setArr_arrs_ne_idx _ _ hne]
                exact hunew j' (by omega))
        set s4 := (copyBasis.execPure s3).1
        have hs4_inv : InvCp t s4 := by simpa [copyBasis, hs3_t] using hcp.2.2.1
        have hs4_c : (copyBasis.execPure s3).2 ≤ 1 + 6 + t * (13 + 7) := by
          simpa [copyBasis, hs3_t] using hcp.2.2.2
        have hs4_P : s4.regs regP = i := by rw [hs4_inv.1 regP (Or.inr (by decide)), hs3_P]
        have hs4_PL : s4.regs regPLim = RAMExpr.eval s1 (.reg regT) := by
          rw [hs4_inv.1 regPLim (Or.inr (by decide))]; simp [s3, hs2_reg regPLim (by decide), hil]
        have hs4_R : s4.regs regR = (activePref i).length := by
          rw [hs4_inv.1 regR (Or.inl (by decide)), hs3_R]
        refine ⟨by simp [hs4_P], by simp [hs4_PL],
          ⟨by simp [hs4_inv.1 regT (Or.inl (by decide)), s3, hs2_reg regT (by decide), hst],
           by simp [hs4_inv.1 regN (Or.inl (by decide)), s3, hs2_reg regN (by decide), hsN],
           by ext idx; simp [hs4_inv.2.1 arrMat (by decide), s3, hs2_arr, hsM],
           by ext idx; simp [hs4_inv.2.1 arrBasis (by decide), s3, hs2_arr, hsB],
           by simp [hs4_R, hpref, h2], ?_, ?_⟩,
          by omega⟩
        · intro k hk
          rw [RAMState.setReg_arrs, RAMState.setReg_arrs, hs4_inv.2.1 arrFactors (by decide)]
          have hlen : (activePref (i + 1)).length = (activePref i).length + 1 := by
            simp [hpref, h2]
          by_cases hkl : k < (activePref i).length
          · simp only [s3, RAMState.setArr_arrs_ne_idx _ _ (by omega : k ≠ (activePref i).length),
              hs2_arr, hsF k hkl]
            congr 1
            simp only [hpref, h2, ↓reduceIte, List.getElem_append_left hkl]
          · have hkeq : k = (activePref i).length := by omega
            subst hkeq
            simp only [s3, RAMState.setArr_arrs_same, hpref, h2, ↓reduceIte,
              List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        · intro k hk j
          rw [RAMState.setReg_arrs, RAMState.setReg_arrs]
          have hlen : (activePref (i + 1)).length = (activePref i).length + 1 := by
            simp [hpref, h2]
          by_cases hkl : k < (activePref i).length
          · rw [hs4_inv.2.2.1 k hkl j]
            simp only [hpref, h2, ↓reduceIte, List.getElem_append_left hkl]
          · have hkeq : k = (activePref i).length := by omega
            subst hkeq
            rw [hs4_inv.2.2.2 j j.isLt]
            simp only [hpref, h2, ↓reduceIte, List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_cons_zero]
      · have hnot2 : ¬ 2 ≤ eff ⟨i, hit⟩ := by omega
        simp only [hge2, ↓reduceIte, ite_zero_ne_zero]
        have hpref' : activePref (i + 1) = activePref i := by simp [hpref, hnot2]
        refine ⟨by rw [hs2_reg regP (by decide), hi],
          by rw [hs2_reg regPLim (by decide), hil]; rfl,
          ⟨by simp [hs2_reg regT (by decide), hst], by simp [hs2_reg regN (by decide), hsN],
           by simp [hs2_arr, hsM], by simp [hs2_arr, hsB],
           by simp [hs2_reg regR (by decide), hsR, hpref'],
           fun k hk => by simp only [RAMState.setReg_arrs, hs2_arr, hpref'] at hk ⊢; exact hsF k hk,
           fun k hk j => by
             simp only [RAMState.setReg_arrs, hs2_arr, hpref'] at hk ⊢; exact hsO k hk j⟩,
          by omega⟩)
  have hfin : Inv t ((forUpProg regP regPLim (.reg regT) body).execPure s1).1 := by
    simpa [hs1_t] using hL.2.2.1
  have hc : ((forUpProg regP regPLim (.reg regT) body).execPure s1).2 ≤
      1 + 6 + t * (20 * t + 30 + 7) := by
    simpa [hs1_t] using hL.2.2.2
  have hexec : extractSNFProg.execPure s₀ =
      (((forUpProg regP regPLim (.reg regT) body).execPure s1).1,
        2 + ((forUpProg regP regPLim (.reg regT) body).execPure s1).2) := by
    unfold extractSNFProg; rw [execPure_seq, execPure_assign]; rfl
  rw [hexec]
  dsimp only
  have htake_t : activePref t = snfActiveIndices K L hK := by
    simp [activePref, snfActiveIndices_eq, eff,
      List.take_of_length_le (by simp : (List.finRange t).length ≤ t)]
  have hprod_eq : ∏ i : Fin (snfRank K L hK), snfFactors K L hK i = N := by
    have : ∀ i : Fin (snfRank K L hK), NeZero (snfFactors K L hK i) := fun i =>
      ⟨by have := snfFactors_ge_two K L hK i; omega⟩
    have hcard := Fintype.card_congr (snfMulEquiv K L hK).toEquiv
    rw [card_monomialGroup, Fintype.card_pi] at hcard
    have hZ : ∀ i : Fin (snfRank K L hK),
        Fintype.card (Multiplicative (ZMod (snfFactors K L hK i))) = snfFactors K L hK i := by
      intro i
      exact (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card (snfFactors K L hK i))
    calc ∏ i : Fin (snfRank K L hK), snfFactors K L hK i
        = ∏ i : Fin (snfRank K L hK),
            Fintype.card (Multiplicative (ZMod (snfFactors K L hK i))) :=
          Finset.prod_congr rfl fun i _ => (hZ i).symm
      _ = N := hcard.symm
  have hget : ∀ (l₁ l₂ : List (Fin t)) (heq : l₁ = l₂) (k : ℕ) (hk : k < l₂.length),
      l₁[k]'(heq ▸ hk) = l₂[k]'hk := by
    intro l₁ l₂ heq k hk; subst heq; rfl
  refine ⟨⟨⟨by rw [hfin.2.2.2.2.1, htake_t]; rfl,
      by rw [hfin.2.1, hprod_eq],
      fun i => by
        have h1 := hfin.2.2.2.2.2.1 i.val (htake_t ▸ i.isLt)
        rw [h1, hget _ _ htake_t i.val i.isLt]; rfl⟩,
    fun i j => by
      have h1 := hfin.2.2.2.2.2.2 i.val (htake_t ▸ i.isLt) j
      rw [h1, hget _ _ htake_t i.val i.isLt]; rfl⟩, ?_⟩
  have hcost : ∀ c : ℕ, c ≤ 1 + 6 + t * (20 * t + 30 + 7) → 2 + c ≤ 40 * (t + 1) ^ 2 :=
    fun _ hc' => by nlinarith
  exact hcost _ hc

private theorem snfPivotLoop_eq_iterate {t : ℕ} {K : Fin t → ℕ} {L : Fin t → Fin t → ℕ}
    {hK : ∀ i, 0 < K i} (p : Fin t) (efuel fuel : ℕ) (st : SNFState K L hK) :
    snfPivotLoop p efuel fuel st = (snfPivotPhase p efuel)^[fuel] st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih => rw [Function.iterate_succ_apply]; exact ih _

/-- **Specification of `conBasisProg` (`Lemma \ref{ConBasis}`, `main.tex:197-199`)**:
given any monomial abelian group presentation `(t, K, L)` with `2 ≤ K i` in `(regT, arrK, arrL)`,
the deterministic pure `RAMStmt` `conBasisProg` computes the exact invariant factors
`snfFactors K L hK` (`m₀ ∣ … ∣ m_{r-1}`, `2 ≤ m_i`) and canonical basis `snfBasis K L hK`
satisfying `RAMHasBasisOut` in at most `3000 * (t + 1)⁴ * (Nat.log 2 (∏ K) + 3)³` RAM steps. -/
theorem conBasisProg_spec {t : ℕ} (K : Fin t → ℕ) (L : Fin t → Fin t → ℕ)
    (hK2 : ∀ i, 2 ≤ K i) (s₀ : RAMState) (hKL : RAMHasKL K L s₀) :
    let hK : ∀ i, 0 < K i := fun i => by have := hK2 i; omega
    let N := ∏ i : Fin t, K i
    RAMHasBasisOut (snfFactors K L hK) (snfBasis K L hK) (conBasisProg.execPure s₀).1 ∧
    (conBasisProg.execPure s₀).2 ≤ 3000 * (t + 1) ^ 4 * (Nat.log 2 N + 3) ^ 3 := by
  intro hK N
  set k := Nat.log 2 N + 1
  have hinit := initSNFProg_spec K L hK2 s₀ hKL
  set s1 := (initSNFProg.execPure s₀).1
  let phaseLoop := forUpProg regPhaseIdx regPhaseLim (.add (.reg regBits) (.const 2))
    snfPivotPhaseProg
  let pivotLoop := forUpProg regP regPLim (.reg regT) phaseLoop
  let stepF : SNFState K L hK → Fin t → SNFState K L hK :=
    fun st p => snfPivotLoop p (2 * k + 2) (k + 2) st
  have hfold_lt : ∀ l : List (Fin t), SNFMatLt (l.foldl stepF (initSNF K L hK)) := by
    intro l
    suffices ∀ (l : List (Fin t)) (acc : SNFState K L hK), SNFMatLt acc →
        SNFMatLt (l.foldl stepF acc) from this l (initSNF K L hK) (initSNF_matLt K L hK)
    intro l; induction l with
    | nil => intro acc ha; exact ha
    | cons p tl ih => intro acc ha; exact ih _ (snfPivotLoop_matLt p (2 * k + 2) (k + 2) ha)
  have hs1_t : RAMExpr.eval s1 (.reg regT) = t := by simp [hinit.1.1.1]
  let InvOut (m : ℕ) (s : RAMState) : Prop :=
    RAMHasSNF (((List.finRange t).take m).foldl stepF (initSNF K L hK)) s
  have hOut := forUpProg_spec (by decide : regP ≠ regPLim) (.reg regT) phaseLoop s1 InvOut
    (2250 * (k + 2) ^ 3 * (t + 1) ^ 3)
    (ramHasSNF_setReg (ramHasSNF_setReg hinit.1 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide))
    (fun p s hplt hp hpl hsnf => by
      have hpt : p < t := by rwa [hs1_t] at hplt
      dsimp only [InvOut] at hsnf
      set stP := ((List.finRange t).take p).foldl stepF (initSNF K L hK)
      have hltP : SNFMatLt stP := hfold_lt _
      have hs_lim : RAMExpr.eval s (.add (.reg regBits) (.const 2)) = k + 2 := by
        simp only [RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add]; rw [hsnf.2.2.1]
      let InvIn (j : ℕ) (u : RAMState) : Prop :=
        RAMHasSNF ((snfPivotPhase ⟨p, hpt⟩ (2 * k + 2))^[j] stP) u ∧
        u.regs regP = p ∧ u.regs regPLim = RAMExpr.eval s1 (.reg regT)
      have hIn := forUpProg_spec (by decide : regPhaseIdx ≠ regPhaseLim)
        (.add (.reg regBits) (.const 2)) snfPivotPhaseProg s InvIn
        (2200 * (k + 2) ^ 2 * (t + 1) ^ 3)
        ⟨ramHasSNF_setReg (ramHasSNF_setReg hsnf (by decide) (by decide) (by decide))
            (by decide) (by decide) (by decide),
         by simp [hp], by simp [hpl]⟩
        (fun j u _ hj hjl ⟨husnf, hup, hupl⟩ => by
          have hlt_j : SNFMatLt ((snfPivotPhase ⟨p, hpt⟩ (2 * k + 2))^[j] stP) := by
            rw [← snfPivotLoop_eq_iterate]; exact snfPivotLoop_matLt ⟨p, hpt⟩ (2 * k + 2) j hltP
          have hph := snfPivotPhaseProg_spec ((snfPivotPhase ⟨p, hpt⟩ (2 * k + 2))^[j] stP)
            hlt_j ⟨p, hpt⟩ u husnf hup
          refine ⟨by rw [hph.2.1 regPhaseIdx (by decide) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
              hj],
            by rw [hph.2.1 regPhaseLim (by decide) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hjl],
            ⟨by
              rw [Function.iterate_succ_apply']
              exact ramHasSNF_setReg hph.1 (by decide) (by decide) (by decide),
             by simp [hph.2.1 regP (by decide) (Or.inr (Or.inl rfl)), hup],
             by simp [hph.2.1 regPLim (by decide) (Or.inr (Or.inr (Or.inl rfl))), hupl]⟩,
            hph.2.2.2⟩)
      have hIn_inv : InvIn (k + 2) (phaseLoop.execPure s).1 := by
        simpa [phaseLoop, hs_lim] using hIn.2.2.1
      have hIn_c : (phaseLoop.execPure s).2 ≤
          3 + 6 + (k + 2) * (2200 * (k + 2) ^ 2 * (t + 1) ^ 3 + 7) := by
        simpa [phaseLoop, hs_lim] using hIn.2.2.2
      have htake : (List.finRange t).take (p + 1) = (List.finRange t).take p ++ [⟨p, hpt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      refine ⟨hIn_inv.2.1, hIn_inv.2.2, ?_, ?_⟩
      · dsimp only [InvOut]
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only [stepF]
        rw [snfPivotLoop_eq_iterate]
        exact ramHasSNF_setReg hIn_inv.1 (by decide) (by decide) (by decide)
      · have hcost_in : ∀ c : ℕ, c ≤ 3 + 6 + (k + 2) * (2200 * (k + 2) ^ 2 * (t + 1) ^ 3 + 7) →
            c ≤ 2250 * (k + 2) ^ 3 * (t + 1) ^ 3 := by
          intro c hc0
          have h1 : 9 + (k + 2) * 7 ≤ 50 * (k + 2) ^ 3 * (t + 1) ^ 3 := by
            have hkp : k + 2 ≤ (k + 2) ^ 3 := by nlinarith [sq_nonneg k]
            have ht1 : 1 ≤ (t + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos t)
            have h50 : 9 + (k + 2) * 7 ≤ 50 * (k + 2) ^ 3 := by nlinarith
            exact le_trans h50 (Nat.le_mul_of_pos_right _ (by omega))
          have h2 : (k + 2) * (2200 * (k + 2) ^ 2 * (t + 1) ^ 3) =
              2200 * (k + 2) ^ 3 * (t + 1) ^ 3 := by ring
          have hsum : 50 * (k + 2) ^ 3 * (t + 1) ^ 3 + 2200 * (k + 2) ^ 3 * (t + 1) ^ 3 =
              2250 * (k + 2) ^ 3 * (t + 1) ^ 3 := by ring
          rw [mul_add, h2] at hc0; omega
        exact hcost_in _ hIn_c)
  set s2 := (pivotLoop.execPure s1).1
  have hs2_inv : InvOut t s2 := by simpa [pivotLoop, hs1_t] using hOut.2.2.1
  have hs2_c : (pivotLoop.execPure s1).2 ≤
      1 + 6 + t * (2250 * (k + 2) ^ 3 * (t + 1) ^ 3 + 7) := by
    simpa [pivotLoop, hs1_t] using hOut.2.2.2
  have htake_t : (List.finRange t).take t = List.finRange t := List.take_of_length_le (by simp)
  have hs2_snf : RAMHasSNF (snfRun K L hK) s2 := by
    have h1 : InvOut t s2 := hs2_inv
    dsimp only [InvOut] at h1
    rw [htake_t] at h1
    exact h1
  have hext := extractSNFProg_spec K L hK s2 hs2_snf
  have hexec : conBasisProg.execPure s₀ =
      ((extractSNFProg.execPure s2).1,
        (initSNFProg.execPure s₀).2 +
          ((pivotLoop.execPure s1).2 + (extractSNFProg.execPure s2).2)) := by
    simp only [conBasisProg, ramSeq_cons_cons, ramSeq_singleton, execPure_seq]
    rfl
  rw [hexec]
  dsimp only
  refine ⟨hext.1, ?_⟩
  have hcost_all : ∀ c1 c2 c3 : ℕ,
      c1 ≤ 50 * (t + 1) ^ 2 + 15 * (Nat.log 2 N + 3) →
      c2 ≤ 1 + 6 + t * (2250 * (k + 2) ^ 3 * (t + 1) ^ 3 + 7) →
      c3 ≤ 40 * (t + 1) ^ 2 →
      c1 + (c2 + c3) ≤ 3000 * (t + 1) ^ 4 * (Nat.log 2 N + 3) ^ 3 := by
    intro c1 c2 c3 hc1 hc2 hc3
    have hk_eq : k + 2 = Nat.log 2 N + 3 := by omega
    rw [hk_eq] at hc2
    set L := Nat.log 2 N + 3
    have hL1 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 _ (by omega)
    have hL_le : L ≤ L ^ 3 := by nlinarith [sq_nonneg L]
    have ht1 : 1 ≤ (t + 1) ^ 4 := Nat.one_le_pow 4 _ (Nat.succ_pos t)
    have ht_le : t + 1 ≤ (t + 1) ^ 4 := by nlinarith [sq_nonneg t]
    have ht2_le : (t + 1) ^ 2 ≤ (t + 1) ^ 4 := by nlinarith [sq_nonneg t]
    have h1 : 90 * (t + 1) ^ 2 + 15 * L + 7 * (t + 1) ≤ 200 * (t + 1) ^ 4 * L ^ 3 := by
      have ha : (t + 1) ^ 2 ≤ (t + 1) ^ 4 * L ^ 3 :=
        le_trans ht2_le (Nat.le_mul_of_pos_right _ (by omega))
      have hb : L ≤ (t + 1) ^ 4 * L ^ 3 := le_trans hL_le (Nat.le_mul_of_pos_left _ (by omega))
      have hc' : t + 1 ≤ (t + 1) ^ 4 * L ^ 3 :=
        le_trans ht_le (Nat.le_mul_of_pos_right _ (by omega))
      rw [mul_assoc]; omega
    have h2 : t * (2250 * L ^ 3 * (t + 1) ^ 3) ≤ 2250 * (t + 1) ^ 4 * L ^ 3 := by
      have hle : t * (t + 1) ^ 3 ≤ (t + 1) ^ 4 := by
        calc t * (t + 1) ^ 3 ≤ (t + 1) * (t + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = (t + 1) ^ 4 := by ring
      calc t * (2250 * L ^ 3 * (t + 1) ^ 3) = (2250 * L ^ 3) * (t * (t + 1) ^ 3) := by ring
        _ ≤ (2250 * L ^ 3) * (t + 1) ^ 4 := Nat.mul_le_mul_left _ hle
        _ = 2250 * (t + 1) ^ 4 * L ^ 3 := by ring
    rw [mul_add] at hc2
    have h3 : 200 * (t + 1) ^ 4 * L ^ 3 + 2250 * (t + 1) ^ 4 * L ^ 3 ≤
        3000 * (t + 1) ^ 4 * L ^ 3 := by
      have : (200 + 2250) * ((t + 1) ^ 4 * L ^ 3) ≤ 3000 * ((t + 1) ^ 4 * L ^ 3) :=
        Nat.mul_le_mul_right _ (by decide)
      calc 200 * (t + 1) ^ 4 * L ^ 3 + 2250 * (t + 1) ^ 4 * L ^ 3
          = (200 + 2250) * ((t + 1) ^ 4 * L ^ 3) := by ring
        _ ≤ 3000 * ((t + 1) ^ 4 * L ^ 3) := this
        _ = 3000 * (t + 1) ^ 4 * L ^ 3 := by ring
    omega
  exact hcost_all _ _ _ hinit.2.2.2 hs2_c hext.2

end Papers.arxiv_2606_23162
