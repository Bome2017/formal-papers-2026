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

public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import Mathlib.Tactic.Ring

/-!
# Pure-RAM Bottom-Up Iterative Merge Sort

Implements and verifies a single-loop bottom-up merge sort `mergeSortProg` on `(key, val)`
arrays in `O(len * passes)` mechanical RAM steps (`0` oracle queries), preserving exact
`(key, val)` pair-set correspondence (`PairSetEq`).

## Main definitions

* `PairSetEq`, `mergePassProg`, `mergeSortProg`.

## Main results

* `mergePassProg_isPure`, `mergeSortProg_isPure`, `mergeSortProg_spec`.
-/

public section

namespace Papers.arxiv_2606_23162

private theorem ite_one_ne_zero {α : Sort*} (a b : α) :
    (if (1 : ℕ) ≠ 0 then a else b) = a := rfl

private theorem ite_zero_ne_zero {α : Sort*} (a b : α) :
    (if (0 : ℕ) ≠ 0 then a else b) = b := rfl

private theorem setReg_setReg_same (s : RAMState) (r v₁ v₂ : ℕ) :
    (s.setReg r v₁).setReg r v₂ = s.setReg r v₂ := by
  have hmk : ∀ a b : RAMState, a.regs = b.regs → a.arrs = b.arrs → a = b := by
    rintro ⟨r1, a1⟩ ⟨r2, a2⟩ h1 h2; congr
  apply hmk
  · funext x
    by_cases h : x = r
    · subst h; simp
    · simp only [RAMState.setReg_regs_ne _ h]
  · simp

/-- Exact `(key, val)` pair-set correspondence on indices `[0, len)`. -/
@[expose]
def PairSetEq (k₁ v₁ k₂ v₂ : ℕ → ℕ) (len : ℕ) : Prop :=
  ∀ x y, (∃ i < len, k₁ i = x ∧ v₁ i = y) ↔ (∃ i < len, k₂ i = x ∧ v₂ i = y)

private def mergeInitProg (regLen regW regLo regMid regHi regI regJ : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regLo (.const 0),
      .ite (.lt (.reg regW) (.reg regLen))
        (.assign regMid (.reg regW)) (.assign regMid (.reg regLen)),
      .ite (.lt (.mul (.const 2) (.reg regW)) (.reg regLen))
        (.assign regHi (.mul (.const 2) (.reg regW))) (.assign regHi (.reg regLen)),
      .assign regI (.const 0),
      .assign regJ (.reg regMid) ]

private def mergeAdvProg (regLen regW regK regLo regMid regHi regI regJ : ℕ) : RAMStmt :=
  .ite (.eq (.reg regK) (.reg regHi))
    (ramSeq
      [ .assign regLo (.reg regHi),
        .ite (.lt (.add (.reg regHi) (.reg regW)) (.reg regLen))
          (.assign regMid (.add (.reg regHi) (.reg regW)))
          (.assign regMid (.reg regLen)),
        .ite (.lt (.add (.reg regLo) (.mul (.const 2) (.reg regW))) (.reg regLen))
          (.assign regHi (.add (.reg regLo) (.mul (.const 2) (.reg regW))))
          (.assign regHi (.reg regLen)),
        .assign regI (.reg regLo),
        .assign regJ (.reg regMid) ])
    .skip

private def mergeTakeProg (arrK regMid regHi regI regJ regTake : ℕ) : RAMStmt :=
  ramSeq
    [ .assign regTake (.const 0),
      .ite (.lt (.reg regI) (.reg regMid))
        (.ite (.eq (.reg regJ) (.reg regHi))
          (.assign regTake (.const 1))
          (.ite (.lt (.load arrK (.reg regI)) (.add (.load arrK (.reg regJ)) (.const 1)))
            (.assign regTake (.const 1)) .skip))
        .skip ]

private def mergeWriteProg (arrK arrV arrTK arrTV regK regI regJ regTake : ℕ) : RAMStmt :=
  .ite (.reg regTake)
    (ramSeq
      [ .store arrTK (.reg regK) (.load arrK (.reg regI)),
        .store arrTV (.reg regK) (.load arrV (.reg regI)),
        .assign regI (.add (.reg regI) (.const 1)) ])
    (ramSeq
      [ .store arrTK (.reg regK) (.load arrK (.reg regJ)),
        .store arrTV (.reg regK) (.load arrV (.reg regJ)),
        .assign regJ (.add (.reg regJ) (.const 1)) ])

private def mergeCopyProg (arrK arrV arrTK arrTV regK : ℕ) : RAMStmt :=
  ramSeq
    [ .store arrK (.reg regK) (.load arrTK (.reg regK)),
      .store arrV (.reg regK) (.load arrTV (.reg regK)) ]

/-- One bottom-up merge pass of block width `s.regs regW` on `(arrK, arrV)` of length
`s.regs regLen`, using scratch arrays `(arrTK, arrTV)` and copying back in `O(len)` steps. -/
def mergePassProg (arrK arrV arrTK arrTV : ℕ)
    (regLen regW regK regKLim regLo regMid regHi regI regJ regTake : ℕ) : RAMStmt :=
  ramSeq
    [ mergeInitProg regLen regW regLo regMid regHi regI regJ,
      forUpProg regK regKLim (.reg regLen)
        (ramSeq
          [ mergeAdvProg regLen regW regK regLo regMid regHi regI regJ,
            mergeTakeProg arrK regMid regHi regI regJ regTake,
            mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake ]),
      forUpProg regK regKLim (.reg regLen) (mergeCopyProg arrK arrV arrTK arrTV regK) ]

/-- `mergePassProg` is pure. -/
theorem mergePassProg_isPure (arrK arrV arrTK arrTV : ℕ)
    (regLen regW regK regKLim regLo regMid regHi regI regJ regTake : ℕ) :
    (mergePassProg arrK arrV arrTK arrTV regLen regW regK regKLim regLo regMid regHi regI regJ
      regTake).IsPure :=
  ⟨⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩,
   forUpProg_isPure
     ⟨⟨⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial⟩, trivial⟩,
      ⟨trivial, ⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩⟩,
      ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩⟩⟩,
   forUpProg_isPure ⟨trivial, trivial⟩⟩

/-- Bottom-up iterative merge sort of `(arrK, arrV)` on indices `[0, len)` in `passes` passes
(`len ≤ 2 ^ passes`, `O(len * passes)` RAM steps, `0` queries). -/
def mergeSortProg (arrK arrV arrTK arrTV : ℕ)
    (regLen regPasses regP regPLim regW regK regKLim regLo regMid regHi regI regJ regTake : ℕ) :
    RAMStmt :=
  ramSeq
    [ .assign regW (.const 1),
      forUpProg regP regPLim (.reg regPasses)
        (ramSeq
          [ mergePassProg arrK arrV arrTK arrTV regLen regW regK regKLim regLo regMid regHi regI
              regJ regTake,
            .assign regW (.mul (.const 2) (.reg regW)) ]) ]

/-- `mergeSortProg` is pure. -/
theorem mergeSortProg_isPure (arrK arrV arrTK arrTV : ℕ)
    (regLen regPasses regP regPLim regW regK regKLim regLo regMid regHi regI regJ regTake : ℕ) :
    (mergeSortProg arrK arrV arrTK arrTV regLen regPasses regP regPLim regW regK regKLim regLo
      regMid regHi regI regJ regTake).IsPure :=
  ⟨trivial, forUpProg_isPure ⟨mergePassProg_isPure .., trivial⟩⟩

private def MergePassInv (arrTK arrTV : ℕ) (origK origV : ℕ → ℕ) (s₀ : RAMState)
    (len w regK regKLim regLo regMid regHi regI regJ regTake : ℕ) (k : ℕ) (u : RAMState) : Prop :=
  ∃ b : ℕ,
    let lo := b * (2 * w)
    let mid := min (lo + w) len
    let hi := min (lo + 2 * w) len
    u.regs regLo = lo ∧ u.regs regMid = mid ∧ u.regs regHi = hi ∧
    lo ≤ k ∧ k ≤ hi ∧
    lo ≤ u.regs regI ∧ u.regs regI ≤ mid ∧
    mid ≤ u.regs regJ ∧ u.regs regJ ≤ hi ∧
    (u.regs regI - lo) + (u.regs regJ - mid) = k - lo ∧
    (∀ b' < b, ∀ p q, b' * (2 * w) ≤ p → p ≤ q → q < min ((b' + 1) * (2 * w)) len →
      u.arrs arrTK p ≤ u.arrs arrTK q) ∧
    (∀ p q, lo ≤ p → p ≤ q → q < k → u.arrs arrTK p ≤ u.arrs arrTK q) ∧
    (∀ p, lo ≤ p → p < k →
      (u.regs regI < mid → u.arrs arrTK p ≤ origK (u.regs regI)) ∧
      (u.regs regJ < hi → u.arrs arrTK p ≤ origK (u.regs regJ))) ∧
    (∀ x y, (∃ p < lo, u.arrs arrTK p = x ∧ u.arrs arrTV p = y) ↔
      (∃ p < lo, origK p = x ∧ origV p = y)) ∧
    (∀ x y, (∃ p, lo ≤ p ∧ p < k ∧ u.arrs arrTK p = x ∧ u.arrs arrTV p = y) ↔
      ((∃ p, lo ≤ p ∧ p < u.regs regI ∧ origK p = x ∧ origV p = y) ∨
       (∃ p, mid ≤ p ∧ p < u.regs regJ ∧ origK p = x ∧ origV p = y))) ∧
    (∀ a, a ≠ arrTK → a ≠ arrTV → u.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regK → r ≠ regKLim → r ≠ regLo → r ≠ regMid → r ≠ regHi → r ≠ regI →
      r ≠ regJ → r ≠ regTake → u.regs r = s₀.regs r)

private theorem mergeInitProg_spec {regLen regW regLo regMid regHi regI regJ : ℕ}
    (hreg : List.Nodup [regLen, regW, regLo, regMid, regHi, regI, regJ]) (s₀ : RAMState) :
    let res := (mergeInitProg regLen regW regLo regMid regHi regI regJ).execPure s₀
    let len := s₀.regs regLen
    let w := s₀.regs regW
    res.1.regs regLo = 0 ∧ res.1.regs regMid = min w len ∧
    res.1.regs regHi = min (2 * w) len ∧ res.1.regs regI = 0 ∧
    res.1.regs regJ = min w len ∧ res.1.arrs = s₀.arrs ∧
    (∀ r, r ≠ regLo → r ≠ regMid → r ≠ regHi → r ≠ regI → r ≠ regJ → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 28 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hreg
  obtain ⟨⟨_, hLenLo, hLenMid, hLenHi, hLenI, hLenJ⟩,
    ⟨hWLo, hWMid, hWHi, hWI, hWJ⟩, ⟨hLoMid, hLoHi, hLoI, hLoJ⟩,
    ⟨hMidHi, hMidI, hMidJ⟩, ⟨hHiI, hHiJ⟩, hIJ, _⟩ := hreg
  set len := s₀.regs regLen
  set w := s₀.regs regW
  set s1 := s₀.setReg regLo 0
  set s2 := s1.setReg regMid (min w len)
  set s3 := s2.setReg regHi (min (2 * w) len)
  set s4 := (s3.setReg regI 0).setReg regJ (min w len)
  have hs1W : s1.regs regW = w := RAMState.setReg_regs_ne _ hWLo _
  have hs1L : s1.regs regLen = len := RAMState.setReg_regs_ne _ hLenLo _
  have hs2W : s2.regs regW = w := (RAMState.setReg_regs_ne _ hWMid _).trans hs1W
  have hs2L : s2.regs regLen = len := (RAMState.setReg_regs_ne _ hLenMid _).trans hs1L
  have hs3M : s3.regs regMid = min w len :=
    (RAMState.setReg_regs_ne _ hMidHi _).trans (RAMState.setReg_regs_same _ _ _)
  have heq : (mergeInitProg regLen regW regLo regMid regHi regI regJ).execPure s₀ =
      (s4, ((mergeInitProg regLen regW regLo regMid regHi regI regJ).execPure s₀).2) ∧
      ((mergeInitProg regLen regW regLo regMid regHi regI regJ).execPure s₀).2 ≤ 28 := by
    by_cases h1 : w < len <;> by_cases h2 : 2 * w < len
    · have hm1 : min w len = w := Nat.min_eq_left (by omega)
      have hm2 : min (2 * w) len = 2 * w := Nat.min_eq_left (by omega)
      simp only [mergeInitProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
        RAMStmt.execPure_seq, RAMStmt.execPure_ite, RAMExpr.eval_const, RAMExpr.eval_reg,
        RAMExpr.eval_mul, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
        RAMExpr.cost_mul, RAMExpr.cost_lt, show s₀.setReg regLo 0 = s1 from rfl, hs1W, hs1L, h1,
        ↓reduceIte, ite_one_ne_zero, show s1.setReg regMid w = s2 by simp [s2, hm1], hs2W, hs2L,
        h2, show s2.setReg regHi (2 * w) = s3 by simp [s3, hm2], RAMState.setReg_regs_ne _ hMidI,
        hs3M, hm1, s4]
      exact ⟨trivial, by omega⟩
    · have hm1 : min w len = w := Nat.min_eq_left (by omega)
      have hm2 : min (2 * w) len = len := Nat.min_eq_right (by omega)
      simp only [mergeInitProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
        RAMStmt.execPure_seq, RAMStmt.execPure_ite, RAMExpr.eval_const, RAMExpr.eval_reg,
        RAMExpr.eval_mul, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
        RAMExpr.cost_mul, RAMExpr.cost_lt, show s₀.setReg regLo 0 = s1 from rfl, hs1W, hs1L, h1,
        ↓reduceIte, ite_one_ne_zero, show s1.setReg regMid w = s2 by simp [s2, hm1], hs2W, hs2L,
        h2, ite_zero_ne_zero, show s2.setReg regHi len = s3 by simp [s3, hm2],
        RAMState.setReg_regs_ne _ hMidI, hs3M, hm1, s4]
      exact ⟨trivial, by omega⟩
    · omega
    · have hm1 : min w len = len := Nat.min_eq_right (by omega)
      have hm2 : min (2 * w) len = len := Nat.min_eq_right (by omega)
      simp only [mergeInitProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
        RAMStmt.execPure_seq, RAMStmt.execPure_ite, RAMExpr.eval_const, RAMExpr.eval_reg,
        RAMExpr.eval_mul, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
        RAMExpr.cost_mul, RAMExpr.cost_lt, show s₀.setReg regLo 0 = s1 from rfl, hs1W, hs1L, h1,
        ↓reduceIte, ite_zero_ne_zero, show s1.setReg regMid len = s2 by simp [s2, hm1], hs2W,
        hs2L, h2, show s2.setReg regHi len = s3 by simp [s3, hm2],
        RAMState.setReg_regs_ne _ hMidI, hs3M, hm1, s4]
      exact ⟨trivial, by omega⟩
  rw [heq.1]; dsimp only
  refine ⟨by simp [s4, s3, s2, s1, hLoJ, hLoI, hLoHi, hLoMid],
    by simp [s4, s3, s2, hMidJ, hMidI, hMidHi],
    by simp [s4, s3, hHiJ, hHiI],
    by simp [s4, hIJ],
    by simp [s4],
    by simp [s4, s3, s2, s1],
    fun r ha hb hc hd he => by
      simp only [s4, s3, s2, s1, RAMState.setReg_regs_ne _ he, RAMState.setReg_regs_ne _ hd,
        RAMState.setReg_regs_ne _ hc, RAMState.setReg_regs_ne _ hb, RAMState.setReg_regs_ne _ ha],
    heq.2⟩

private theorem mergeAdvProg_spec {arrTK arrTV : ℕ} {origK origV : ℕ → ℕ} {s₀ : RAMState}
    {len w regLen regW regK regKLim regLo regMid regHi regI regJ regTake : ℕ}
    (hreg : List.Nodup [regLen, regW, regK, regKLim, regLo, regMid, regHi, regI, regJ, regTake])
    (hw : 1 ≤ w) (k : ℕ) (u : RAMState) (hkLen : k < len)
    (hK : u.regs regK = k) (hKL : u.regs regKLim = len)
    (huLen : u.regs regLen = len) (huW : u.regs regW = w)
    (hInv : MergePassInv arrTK arrTV origK origV s₀ len w regK regKLim regLo regMid regHi regI
      regJ regTake k u) :
    let r := (mergeAdvProg regLen regW regK regLo regMid regHi regI regJ).execPure u
    let u1 := r.1
    ∃ b1 : ℕ,
      let lo1 := b1 * (2 * w)
      let mid1 := min (lo1 + w) len
      let hi1 := min (lo1 + 2 * w) len
      u1.regs regK = k ∧ u1.regs regKLim = len ∧
      u1.regs regLo = lo1 ∧ u1.regs regMid = mid1 ∧ u1.regs regHi = hi1 ∧
      lo1 ≤ k ∧ k < hi1 ∧
      lo1 ≤ u1.regs regI ∧ u1.regs regI ≤ mid1 ∧
      mid1 ≤ u1.regs regJ ∧ u1.regs regJ ≤ hi1 ∧
      (u1.regs regI - lo1) + (u1.regs regJ - mid1) = k - lo1 ∧
      (∀ b' < b1, ∀ p q, b' * (2 * w) ≤ p → p ≤ q → q < min ((b' + 1) * (2 * w)) len →
        u1.arrs arrTK p ≤ u1.arrs arrTK q) ∧
      (∀ p q, lo1 ≤ p → p ≤ q → q < k → u1.arrs arrTK p ≤ u1.arrs arrTK q) ∧
      (∀ p, lo1 ≤ p → p < k →
        (u1.regs regI < mid1 → u1.arrs arrTK p ≤ origK (u1.regs regI)) ∧
        (u1.regs regJ < hi1 → u1.arrs arrTK p ≤ origK (u1.regs regJ))) ∧
      (∀ x y, (∃ p < lo1, u1.arrs arrTK p = x ∧ u1.arrs arrTV p = y) ↔
        (∃ p < lo1, origK p = x ∧ origV p = y)) ∧
      (∀ x y, (∃ p, lo1 ≤ p ∧ p < k ∧ u1.arrs arrTK p = x ∧ u1.arrs arrTV p = y) ↔
        ((∃ p, lo1 ≤ p ∧ p < u1.regs regI ∧ origK p = x ∧ origV p = y) ∨
         (∃ p, mid1 ≤ p ∧ p < u1.regs regJ ∧ origK p = x ∧ origV p = y))) ∧
      u1.arrs = u.arrs ∧
      (∀ r', r' ≠ regK → r' ≠ regKLim → r' ≠ regLo → r' ≠ regMid → r' ≠ regHi → r' ≠ regI →
        r' ≠ regJ → r' ≠ regTake → u1.regs r' = s₀.regs r') ∧
      r.2 ≤ 40 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hreg
  obtain ⟨⟨_, _, _, hLenLo, hLenMid, hLenHi, hLenI, hLenJ, _⟩,
    ⟨_, _, hWLo, hWMid, hWHi, hWI, hWJ, _⟩,
    ⟨_, hKLo, hKMid, hKHi, hKI, hKJ, _⟩,
    ⟨hKLLo, hKLMid, hKLHi, hKLI, hKLJ, _⟩,
    ⟨hLoMid, hLoHi, hLoI, hLoJ, _⟩,
    ⟨hMidHi, hMidI, hMidJ, _⟩,
    ⟨hHiI, hHiJ, _⟩, ⟨hIJ, _⟩, _, _⟩ := hreg
  rcases hInv with ⟨b, huLo, huMid, huHi, hloK, hkHi, hloI, hiMid, hmidJ, hjHi, hsum,
    hPrevSort, hCurSort, hFrontier, hPrevSet, hCurSet, _, hReg⟩
  dsimp only
  by_cases hkeq : k = min (b * (2 * w) + 2 * w) len
  · have hk_val : k = (b + 1) * (2 * w) := by
      have : b * (2 * w) + 2 * w = (b + 1) * (2 * w) := by ring
      omega
    have hi_done : u.regs regI = min (b * (2 * w) + w) len := by omega
    have hj_done : u.regs regJ = min (b * (2 * w) + 2 * w) len := by omega
    set s1 := u.setReg regLo k
    set s2 := s1.setReg regMid (min (k + w) len)
    set s3 := s2.setReg regHi (min (k + 2 * w) len)
    set s4 := (s3.setReg regI k).setReg regJ (min (k + w) len)
    have hs1H : s1.regs regHi = k := by
      rw [RAMState.setReg_regs_ne _ hLoHi.symm, huHi, ← hkeq]
    have hs1W : s1.regs regW = w := (RAMState.setReg_regs_ne _ hWLo _).trans huW
    have hs1L : s1.regs regLen = len := (RAMState.setReg_regs_ne _ hLenLo _).trans huLen
    have hs2Lo : s2.regs regLo = k :=
      (RAMState.setReg_regs_ne _ hLoMid _).trans (RAMState.setReg_regs_same _ _ _)
    have hs2W : s2.regs regW = w := (RAMState.setReg_regs_ne _ hWMid _).trans hs1W
    have hs2L : s2.regs regLen = len := (RAMState.setReg_regs_ne _ hLenMid _).trans hs1L
    have hs3Lo : s3.regs regLo = k := (RAMState.setReg_regs_ne _ hLoHi _).trans hs2Lo
    have hs3M : s3.regs regMid = min (k + w) len :=
      (RAMState.setReg_regs_ne _ hMidHi _).trans (RAMState.setReg_regs_same _ _ _)
    have hrun : (mergeAdvProg regLen regW regK regLo regMid regHi regI regJ).execPure u =
        (s4, ((mergeAdvProg regLen regW regK regLo regMid regHi regI regJ).execPure u).2) ∧
        ((mergeAdvProg regLen regW regK regLo regMid regHi regI regJ).execPure u).2 ≤ 40 := by
      by_cases hm : k + w < len <;> by_cases hh : k + 2 * w < len
      · have hmm : min (k + w) len = k + w := Nat.min_eq_left (by omega)
        have hhh : min (k + 2 * w) len = k + 2 * w := Nat.min_eq_left (by omega)
        simp only [mergeAdvProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
          RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
          RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt, hK, huHi, ← hkeq,
          ↓reduceIte, ite_one_ne_zero, show u.setReg regLo k = s1 from rfl, hs1H, hs1W, hs1L, hm,
          show s1.setReg regMid (k + w) = s2 by simp [s2, hmm], hs2Lo, hs2W, hs2L, hh,
          show s2.setReg regHi (k + 2 * w) = s3 by simp [s3, hhh], hs3Lo,
          RAMState.setReg_regs_ne _ hMidI, hs3M, hmm, s4]
        exact ⟨trivial, by omega⟩
      · have hmm : min (k + w) len = k + w := Nat.min_eq_left (by omega)
        have hhh : min (k + 2 * w) len = len := Nat.min_eq_right (by omega)
        simp only [mergeAdvProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
          RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
          RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt, hK, huHi, ← hkeq,
          ↓reduceIte, ite_one_ne_zero, show u.setReg regLo k = s1 from rfl, hs1H, hs1W, hs1L, hm,
          show s1.setReg regMid (k + w) = s2 by simp [s2, hmm], hs2Lo, hs2W, hs2L, hh,
          ite_zero_ne_zero, show s2.setReg regHi len = s3 by simp [s3, hhh], hs3Lo,
          RAMState.setReg_regs_ne _ hMidI, hs3M, hmm, s4]
        exact ⟨trivial, by omega⟩
      · omega
      · have hmm : min (k + w) len = len := Nat.min_eq_right (by omega)
        have hhh : min (k + 2 * w) len = len := Nat.min_eq_right (by omega)
        simp only [mergeAdvProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
          RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add, RAMExpr.eval_mul,
          RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_add, RAMExpr.cost_mul, RAMExpr.cost_eq, RAMExpr.cost_lt, hK, huHi, ← hkeq,
          ↓reduceIte, ite_one_ne_zero, show u.setReg regLo k = s1 from rfl, hs1H, hs1W, hs1L, hm,
          ite_zero_ne_zero, show s1.setReg regMid len = s2 by simp [s2, hmm], hs2Lo, hs2W, hs2L,
          hh, show s2.setReg regHi len = s3 by simp [s3, hhh], hs3Lo,
          RAMState.setReg_regs_ne _ hMidI, hs3M, hmm, s4]
        exact ⟨trivial, by omega⟩
    rw [hrun.1]; dsimp only
    have hs4Arr : s4.arrs = u.arrs := by simp [s4, s3, s2, s1]
    refine ⟨b + 1,
      by simp [s4, s3, s2, s1, hKJ, hKI, hKHi, hKMid, hKLo, hK],
      by simp [s4, s3, s2, s1, hKLJ, hKLI, hKLHi, hKLMid, hKLLo, hKL],
      by simp [s4, s3, s2, s1, hLoJ, hLoI, hLoHi, hLoMid, hk_val],
      by simp [s4, s3, s2, hMidJ, hMidI, hMidHi, hk_val],
      by simp [s4, s3, hHiJ, hHiI, hk_val],
      by omega, by omega,
      by simp [s4, hIJ, hk_val],
      by simp [s4, hIJ, hk_val]; omega,
      by simp [s4, hk_val],
      by simp [s4, hk_val]; omega,
      by simp [s4, hIJ, hk_val],
      fun b' hb' p q hp hpq hq => by
        rw [hs4Arr]
        by_cases hbb : b' = b
        · subst hbb; exact hCurSort p q hp hpq (by omega)
        · exact hPrevSort b' (by omega) p q hp hpq hq,
      fun _ _ hp _ hq => by omega,
      fun _ hp hq => by omega,
      fun x y => by
        rw [hs4Arr, ← hk_val]
        constructor
        · rintro ⟨p, hp, hpk, hpv⟩
          by_cases hplo : p < b * (2 * w)
          · obtain ⟨p', hp', hk', hv'⟩ := (hPrevSet x y).mp ⟨p, hplo, hpk, hpv⟩
            exact ⟨p', by omega, hk', hv'⟩
          · rcases (hCurSet x y).mp ⟨p, by omega, hp, hpk, hpv⟩ with
              ⟨p', _, hp'i, hk', hv'⟩ | ⟨p', _, hp'j, hk', hv'⟩
            · exact ⟨p', by omega, hk', hv'⟩
            · exact ⟨p', by omega, hk', hv'⟩
        · rintro ⟨p, hp, hpk, hpv⟩
          by_cases hplo : p < b * (2 * w)
          · obtain ⟨p', hp', hk', hv'⟩ := (hPrevSet x y).mpr ⟨p, hplo, hpk, hpv⟩
            exact ⟨p', by omega, hk', hv'⟩
          · by_cases hpm : p < min (b * (2 * w) + w) len
            · obtain ⟨p', _, hp'k, hk', hv'⟩ :=
                (hCurSet x y).mpr (Or.inl ⟨p, by omega, by omega, hpk, hpv⟩)
              exact ⟨p', hp'k, hk', hv'⟩
            · obtain ⟨p', _, hp'k, hk', hv'⟩ :=
                (hCurSet x y).mpr (Or.inr ⟨p, by omega, by omega, hpk, hpv⟩)
              exact ⟨p', hp'k, hk', hv'⟩,
      fun _ _ => by
        simp only [s4, RAMState.setReg_regs_ne _ hIJ, RAMState.setReg_regs_same, hk_val]
        constructor
        · rintro ⟨p, h1, h2, _⟩; omega
        · rintro (⟨p, h1, h2, _⟩ | ⟨p, h1, h2, _⟩) <;> omega,
      hs4Arr,
      fun r' h1 h2 h3 h4 h5 h6 h7 h8 => by
        simp only [s4, s3, s2, s1, RAMState.setReg_regs_ne _ h7, RAMState.setReg_regs_ne _ h6,
          RAMState.setReg_regs_ne _ h5, RAMState.setReg_regs_ne _ h4, RAMState.setReg_regs_ne _ h3]
        exact hReg r' h1 h2 h3 h4 h5 h6 h7 h8,
      hrun.2⟩
  · have hrun : (mergeAdvProg regLen regW regK regLo regMid regHi regI regJ).execPure u =
        (u, 4) := by
      simp only [mergeAdvProg, RAMStmt.execPure_skip, RAMStmt.execPure_ite, RAMExpr.eval_reg,
        RAMExpr.eval_eq, RAMExpr.cost_reg, RAMExpr.cost_eq, hK, huHi, hkeq, ↓reduceIte,
        ite_zero_ne_zero]
    rw [hrun]; dsimp only
    exact ⟨b, hK, hKL, huLo, huMid, huHi, hloK, by omega, hloI, hiMid, hmidJ, hjHi, hsum,
      hPrevSort, hCurSort, hFrontier, hPrevSet, hCurSet, rfl, hReg, by omega⟩

private theorem mergeTakeProg_spec {arrK regMid regHi regI regJ regTake : ℕ}
    (hMT : regMid ≠ regTake) (hHT : regHi ≠ regTake)
    (hIT : regI ≠ regTake) (hJT : regJ ≠ regTake)
    (u : RAMState) :
    let r := (mergeTakeProg arrK regMid regHi regI regJ regTake).execPure u
    let take := u.regs regI < u.regs regMid ∧
      (u.regs regJ = u.regs regHi ∨ u.arrs arrK (u.regs regI) ≤ u.arrs arrK (u.regs regJ))
    r.1 = u.setReg regTake (if take then 1 else 0) ∧ r.2 ≤ 20 := by
  dsimp only
  set i := u.regs regI
  set mid := u.regs regMid
  set j := u.regs regJ
  set hi := u.regs regHi
  by_cases him : i < mid
  · by_cases hjh : j = hi
    · have ht : i < mid ∧ (j = hi ∨ u.arrs arrK i ≤ u.arrs arrK j) := ⟨him, Or.inl hjh⟩
      simp only [ht, and_self, ↓reduceIte]
      simp only [mergeTakeProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
        RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite, RAMExpr.eval_const,
        RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_eq, RAMExpr.eval_lt,
        RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add,
        RAMExpr.cost_eq, RAMExpr.cost_lt, RAMState.setReg_regs_ne _ hIT,
        RAMState.setReg_regs_ne _ hMT, RAMState.setReg_regs_ne _ hJT,
        RAMState.setReg_regs_ne _ hHT, i, mid, j, hi, him, hjh, ↓reduceIte, ite_one_ne_zero,
        setReg_setReg_same]
      exact ⟨trivial, by omega⟩
    · by_cases hle : u.arrs arrK i ≤ u.arrs arrK j
      · have hlt : u.arrs arrK i < u.arrs arrK j + 1 := by omega
        have ht : i < mid ∧ (j = hi ∨ u.arrs arrK i ≤ u.arrs arrK j) := ⟨him, Or.inr hle⟩
        simp only [ht, and_self, ↓reduceIte]
        simp only [mergeTakeProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
          RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
          RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_eq, RAMExpr.cost_lt,
          RAMState.setReg_regs_ne _ hIT, RAMState.setReg_regs_ne _ hMT,
          RAMState.setReg_regs_ne _ hJT, RAMState.setReg_regs_ne _ hHT, RAMState.setReg_arrs, i,
          mid, j, hi, him, hjh, hlt, ↓reduceIte, ite_one_ne_zero, ite_zero_ne_zero,
          setReg_setReg_same]
        exact ⟨trivial, by omega⟩
      · have hlt : ¬ u.arrs arrK i < u.arrs arrK j + 1 := by omega
        have ht : ¬ (i < mid ∧ (j = hi ∨ u.arrs arrK i ≤ u.arrs arrK j)) := by tauto
        simp only [ht, ↓reduceIte]
        simp only [mergeTakeProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
          RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite,
          RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add,
          RAMExpr.eval_eq, RAMExpr.eval_lt, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_eq, RAMExpr.cost_lt,
          RAMState.setReg_regs_ne _ hIT, RAMState.setReg_regs_ne _ hMT,
          RAMState.setReg_regs_ne _ hJT, RAMState.setReg_regs_ne _ hHT, RAMState.setReg_arrs, i,
          mid, j, hi, him, hjh, hlt, ↓reduceIte, ite_one_ne_zero, ite_zero_ne_zero]
        exact ⟨trivial, by omega⟩
  · have ht : ¬ (i < mid ∧ (j = hi ∨ u.arrs arrK i ≤ u.arrs arrK j)) := by tauto
    simp only [ht, ↓reduceIte]
    simp only [mergeTakeProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_skip,
      RAMStmt.execPure_assign, RAMStmt.execPure_seq, RAMStmt.execPure_ite, RAMExpr.eval_const,
      RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.eval_eq, RAMExpr.eval_lt,
      RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, RAMExpr.cost_eq,
      RAMExpr.cost_lt, RAMState.setReg_regs_ne _ hIT, RAMState.setReg_regs_ne _ hMT, i, mid, him,
      ↓reduceIte, ite_zero_ne_zero]
    exact ⟨trivial, by omega⟩

private theorem mergeWrite_left_spec {arrK arrV arrTK arrTV : ℕ} {s₀ : RAMState}
    {len w regLen regW regK regKLim regLo regMid regHi regI regJ regTake : ℕ}
    (harr : List.Nodup [arrK, arrV, arrTK, arrTV])
    (hreg : List.Nodup [regLen, regW, regK, regKLim, regLo, regMid, regHi, regI, regJ, regTake])
    (hblk : ∀ b i j, b * w ≤ i → i ≤ j → j < min ((b + 1) * w) len →
      s₀.arrs arrK i ≤ s₀.arrs arrK j)
    (k b1 : ℕ) (u1 : RAMState)
    (hK : u1.regs regK = k) (hKL : u1.regs regKLim = len)
    (hLo : u1.regs regLo = b1 * (2 * w))
    (hMid : u1.regs regMid = min (b1 * (2 * w) + w) len)
    (hHi : u1.regs regHi = min (b1 * (2 * w) + 2 * w) len)
    (hloK : b1 * (2 * w) ≤ k) (hkHi : k < min (b1 * (2 * w) + 2 * w) len)
    (hloI : b1 * (2 * w) ≤ u1.regs regI) (_hiMid : u1.regs regI ≤ min (b1 * (2 * w) + w) len)
    (hmidJ : min (b1 * (2 * w) + w) len ≤ u1.regs regJ)
    (hjHi : u1.regs regJ ≤ min (b1 * (2 * w) + 2 * w) len)
    (hsum : (u1.regs regI - b1 * (2 * w)) + (u1.regs regJ - min (b1 * (2 * w) + w) len) =
      k - b1 * (2 * w))
    (hPrev : ∀ b' < b1, ∀ p q, b' * (2 * w) ≤ p → p ≤ q → q < min ((b' + 1) * (2 * w)) len →
      u1.arrs arrTK p ≤ u1.arrs arrTK q)
    (hCur : ∀ p q, b1 * (2 * w) ≤ p → p ≤ q → q < k → u1.arrs arrTK p ≤ u1.arrs arrTK q)
    (hFront : ∀ p, b1 * (2 * w) ≤ p → p < k →
      (u1.regs regI < min (b1 * (2 * w) + w) len → u1.arrs arrTK p ≤ s₀.arrs arrK (u1.regs regI)) ∧
      (u1.regs regJ < min (b1 * (2 * w) + 2 * w) len →
        u1.arrs arrTK p ≤ s₀.arrs arrK (u1.regs regJ)))
    (hPrevS : ∀ x y, (∃ p < b1 * (2 * w), u1.arrs arrTK p = x ∧ u1.arrs arrTV p = y) ↔
      (∃ p < b1 * (2 * w), s₀.arrs arrK p = x ∧ s₀.arrs arrV p = y))
    (hCurS : ∀ x y, (∃ p, b1 * (2 * w) ≤ p ∧ p < k ∧ u1.arrs arrTK p = x ∧ u1.arrs arrTV p = y) ↔
      ((∃ p, b1 * (2 * w) ≤ p ∧ p < u1.regs regI ∧ s₀.arrs arrK p = x ∧ s₀.arrs arrV p = y) ∨
       (∃ p, min (b1 * (2 * w) + w) len ≤ p ∧ p < u1.regs regJ ∧
         s₀.arrs arrK p = x ∧ s₀.arrs arrV p = y)))
    (hArr : ∀ a, a ≠ arrTK → a ≠ arrTV → u1.arrs a = s₀.arrs a)
    (hReg : ∀ r, r ≠ regK → r ≠ regKLim → r ≠ regLo → r ≠ regMid → r ≠ regHi → r ≠ regI →
      r ≠ regJ → r ≠ regTake → u1.regs r = s₀.regs r)
    (htake : u1.regs regI < min (b1 * (2 * w) + w) len ∧
      (u1.regs regJ = min (b1 * (2 * w) + 2 * w) len ∨
       s₀.arrs arrK (u1.regs regI) ≤ s₀.arrs arrK (u1.regs regJ))) :
    let s2 := u1.setReg regTake 1
    let r := (mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake).execPure s2
    r.1.regs regK = k ∧ r.1.regs regKLim = len ∧
    MergePassInv arrTK arrTV (s₀.arrs arrK) (s₀.arrs arrV) s₀ len w regK regKLim regLo regMid
      regHi regI regJ regTake (k + 1) (r.1.setReg regK (k + 1)) ∧
    r.2 ≤ 20 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    ← ne_eq] at harr hreg
  obtain ⟨⟨hKV, hKTK, hKTV⟩, ⟨hVTK, hVTV⟩, hTKTV, _⟩ := harr
  obtain ⟨_, _, ⟨_, hKLo, hKMid, hKHi, hKI, hKJ, hKT⟩,
    ⟨_, _, _, hKLI, hKLJ, hKLT⟩, ⟨_, _, hLoI, hLoJ, hLoT⟩,
    ⟨_, hMidI, hMidJ, hMidT⟩, ⟨hHiI, hHiJ, hHiT⟩, ⟨hIJ, hIT⟩, hJT, _⟩ := hreg
  set origK := s₀.arrs arrK
  set origV := s₀.arrs arrV
  set lo1 := b1 * (2 * w)
  set mid1 := min (lo1 + w) len
  set hi1 := min (lo1 + 2 * w) len
  set i1 := u1.regs regI
  set j1 := u1.regs regJ
  have hu1K_arr : u1.arrs arrK = origK := hArr arrK hKTK hKTV
  have hu1V_arr : u1.arrs arrV = origV := hArr arrV hVTK hVTV
  have hleft_sorted : ∀ p q, lo1 ≤ p → p ≤ q → q < mid1 → origK p ≤ origK q := by
    intro p q hp hpq hq
    have h1 : 2 * b1 * w = lo1 := by dsimp [lo1]; ring
    have h2 : (2 * b1 + 1) * w = lo1 + w := by dsimp [lo1]; ring
    exact hblk (2 * b1) p q (by omega) hpq (by rw [h2]; exact hq)
  set s2 := u1.setReg regTake 1
  have hw_res : (mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake).execPure s2 =
      (((s2.setArr arrTK k (origK i1)).setArr arrTV k (origV i1)).setReg regI (i1 + 1),
        ((mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake).execPure s2).2) ∧
      ((mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake).execPure s2).2 ≤ 20 := by
    simp only [mergeWriteProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
      RAMStmt.execPure_store, RAMStmt.execPure_seq, RAMStmt.execPure_ite, RAMExpr.eval_const,
      RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.cost_const,
      RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, s2, RAMState.setReg_regs_same,
      ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, RAMState.setArr_regs,
      RAMState.setReg_regs_ne _ hKT, hK, RAMState.setReg_regs_ne _ hIT, RAMState.setReg_arrs,
      hu1K_arr, RAMState.setArr_arrs_ne_arr _ hVTK, hu1V_arr, i1]
    exact ⟨trivial, by omega⟩
  dsimp only
  rw [hw_res.1]; dsimp only
  set uN := (((s2.setArr arrTK k (origK i1)).setArr arrTV k (origV i1)).setReg regI
    (i1 + 1)).setReg regK (k + 1)
  have huNTK : ∀ p, uN.arrs arrTK p = if p = k then origK i1 else u1.arrs arrTK p := fun p => by
    simp only [uN, RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ hTKTV]
    by_cases hp : p = k
    · subst hp; simp
    · simp [hp, s2]
  have huNTV : ∀ p, uN.arrs arrTV p = if p = k then origV i1 else u1.arrs arrTV p := fun p => by
    simp only [uN, RAMState.setReg_arrs]
    by_cases hp : p = k
    · subst hp; simp
    · simp [hp, RAMState.setArr_arrs_ne_arr _ hTKTV.symm, s2]
  refine ⟨by simp [s2, RAMState.setReg_regs_ne _ hKI, RAMState.setArr_regs,
      RAMState.setReg_regs_ne _ hKT, hK],
    by simp [s2, RAMState.setReg_regs_ne _ hKLI, RAMState.setArr_regs,
      RAMState.setReg_regs_ne _ hKLT, hKL],
    ⟨b1, ?_⟩, hw_res.2⟩
  refine ⟨by simp only [uN, s2, RAMState.setReg_regs_ne _ hKLo.symm, RAMState.setReg_regs_ne _ hLoI,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hLoT, hLo]; rfl,
    by simp only [uN, s2, RAMState.setReg_regs_ne _ hKMid.symm, RAMState.setReg_regs_ne _ hMidI,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hMidT, hMid]; rfl,
    by simp only [uN, s2, RAMState.setReg_regs_ne _ hKHi.symm, RAMState.setReg_regs_ne _ hHiI,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hHiT, hHi]; rfl,
    by omega, by omega,
    by simp only [uN, RAMState.setReg_regs_ne _ hKI.symm, RAMState.setReg_regs_same]; omega,
    by simp only [uN, RAMState.setReg_regs_ne _ hKI.symm, RAMState.setReg_regs_same]; omega,
    by simp only [uN, s2, RAMState.setReg_regs_ne _ hKJ.symm, RAMState.setReg_regs_ne _ hIJ.symm,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hJT]; exact hmidJ,
    by simp only [uN, s2, RAMState.setReg_regs_ne _ hKJ.symm, RAMState.setReg_regs_ne _ hIJ.symm,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hJT]; exact hjHi,
    by simp only [uN, s2, RAMState.setReg_regs_ne _ hKI.symm, RAMState.setReg_regs_same,
      RAMState.setReg_regs_ne _ hKJ.symm, RAMState.setReg_regs_ne _ hIJ.symm,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hJT]; omega,
    fun b' hb' p q hp hpq hq => by
      have hpl : p < lo1 := lt_of_le_of_lt hpq (lt_of_lt_of_le hq (le_trans (min_le_left _ _)
        (Nat.mul_le_mul_right _ (by omega))))
      have hql : q < lo1 := lt_of_lt_of_le hq (le_trans (min_le_left _ _)
        (Nat.mul_le_mul_right _ (by omega)))
      rw [huNTK p, huNTK q]; simp only [show p ≠ k by omega, show q ≠ k by omega, ↓reduceIte]
      exact hPrev b' hb' p q hp hpq hq,
    fun p q hp hpq hq => by
      rw [huNTK p, huNTK q]
      by_cases hqk : q = k
      · subst hqk
        by_cases hpk : p = q
        · subst hpk; exact le_rfl
        · simp only [hpk, ↓reduceIte]
          exact (hFront p hp (by omega)).1 htake.1
      · simp only [hqk, ↓reduceIte, show p ≠ k by omega]
        exact hCur p q hp hpq (by omega),
    fun p hp hpk => by
      simp only [uN, s2, RAMState.setReg_regs_ne _ hKI.symm, RAMState.setReg_regs_same,
        RAMState.setReg_regs_ne _ hKJ.symm, RAMState.setReg_regs_ne _ hIJ.symm,
        RAMState.setReg_regs_ne _ hJT, RAMState.setArr_regs]
      rw [huNTK p]
      by_cases hpe : p = k
      · subst hpe; simp only [↓reduceIte]
        refine ⟨fun hi' => hleft_sorted i1 (i1 + 1) hloI (by omega) hi', fun hj' => ?_⟩
        rcases htake.2 with h | h
        · exact absurd h (by omega)
        · exact h
      · simp only [hpe, ↓reduceIte]
        exact ⟨fun hi' => le_trans ((hFront p hp (by omega)).1 htake.1)
            (hleft_sorted i1 (i1 + 1) hloI (by omega) hi'),
          fun hj' => (hFront p hp (by omega)).2 hj'⟩,
    fun x y => by
      have hsame : ∀ p < lo1, uN.arrs arrTK p = u1.arrs arrTK p ∧
          uN.arrs arrTV p = u1.arrs arrTV p := fun p hp => by
        rw [huNTK p, huNTV p]; simp [show p ≠ k by omega]
      constructor
      · rintro ⟨p, hp, h1, h2⟩
        exact (hPrevS x y).mp ⟨p, hp, (hsame p hp).1 ▸ h1, (hsame p hp).2 ▸ h2⟩
      · rintro ⟨p, hp, h1, h2⟩
        obtain ⟨p', hp', h1', h2'⟩ := (hPrevS x y).mpr ⟨p, hp, h1, h2⟩
        exact ⟨p', hp', (hsame p' hp').1.trans h1', (hsame p' hp').2.trans h2'⟩,
    fun x y => by
      simp only [uN, s2, RAMState.setReg_regs_ne _ hKI.symm, RAMState.setReg_regs_same,
        RAMState.setReg_regs_ne _ hKJ.symm, RAMState.setReg_regs_ne _ hIJ.symm,
        RAMState.setReg_regs_ne _ hJT, RAMState.setArr_regs]
      constructor
      · rintro ⟨p, hp1, hp2, hpk, hpv⟩
        change uN.arrs arrTK p = x at hpk; change uN.arrs arrTV p = y at hpv
        rw [huNTK p] at hpk; rw [huNTV p] at hpv
        by_cases hpe : p = k
        · simp only [hpe, ↓reduceIte] at hpk hpv
          exact Or.inl ⟨i1, hloI, by omega, hpk, hpv⟩
        · simp only [hpe, ↓reduceIte] at hpk hpv
          rcases (hCurS x y).mp ⟨p, hp1, by omega, hpk, hpv⟩ with
            ⟨p', ha, hb, hc, hd⟩ | ⟨p', ha, hb, hc, hd⟩
          · exact Or.inl ⟨p', ha, by omega, hc, hd⟩
          · exact Or.inr ⟨p', ha, hb, hc, hd⟩
      · rintro (⟨p, hp1, hp2, hpk, hpv⟩ | ⟨p, hp1, hp2, hpk, hpv⟩)
        · by_cases hpi : p = i1
          · subst hpi
            refine ⟨k, hloK, by omega, ?_, ?_⟩
            · change uN.arrs arrTK k = x; rw [huNTK k]; simp [hpk]
            · change uN.arrs arrTV k = y; rw [huNTV k]; simp [hpv]
          · obtain ⟨p', hp1', hp2', hk', hv'⟩ :=
              (hCurS x y).mpr (Or.inl ⟨p, hp1, by omega, hpk, hpv⟩)
            refine ⟨p', hp1', by omega, ?_, ?_⟩
            · change uN.arrs arrTK p' = x; rw [huNTK p']; simp [show p' ≠ k by omega, hk']
            · change uN.arrs arrTV p' = y; rw [huNTV p']; simp [show p' ≠ k by omega, hv']
        · obtain ⟨p', hp1', hp2', hk', hv'⟩ :=
            (hCurS x y).mpr (Or.inr ⟨p, hp1, hp2, hpk, hpv⟩)
          refine ⟨p', hp1', by omega, ?_, ?_⟩
          · change uN.arrs arrTK p' = x; rw [huNTK p']; simp [show p' ≠ k by omega, hk']
          · change uN.arrs arrTV p' = y; rw [huNTV p']; simp [show p' ≠ k by omega, hv'],
    fun a ha1 ha2 => by
      ext idx; simp only [uN, s2, RAMState.setReg_arrs,
        RAMState.setArr_arrs_ne_arr _ ha2, RAMState.setArr_arrs_ne_arr _ ha1]
      rw [hArr a ha1 ha2],
    fun r h1 h2 h3 h4 h5 h6 h7 h8 => by
      simp only [uN, s2, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h6,
        RAMState.setArr_regs, RAMState.setReg_regs_ne _ h8]
      exact hReg r h1 h2 h3 h4 h5 h6 h7 h8⟩

private theorem mergeWrite_right_spec {arrK arrV arrTK arrTV : ℕ} {s₀ : RAMState}
    {len w regLen regW regK regKLim regLo regMid regHi regI regJ regTake : ℕ}
    (harr : List.Nodup [arrK, arrV, arrTK, arrTV])
    (hreg : List.Nodup [regLen, regW, regK, regKLim, regLo, regMid, regHi, regI, regJ, regTake])
    (hblk : ∀ b i j, b * w ≤ i → i ≤ j → j < min ((b + 1) * w) len →
      s₀.arrs arrK i ≤ s₀.arrs arrK j)
    (k b1 : ℕ) (u1 : RAMState)
    (hK : u1.regs regK = k) (hKL : u1.regs regKLim = len)
    (hLo : u1.regs regLo = b1 * (2 * w))
    (hMid : u1.regs regMid = min (b1 * (2 * w) + w) len)
    (hHi : u1.regs regHi = min (b1 * (2 * w) + 2 * w) len)
    (hloK : b1 * (2 * w) ≤ k) (hkHi : k < min (b1 * (2 * w) + 2 * w) len)
    (hloI : b1 * (2 * w) ≤ u1.regs regI) (hiMid : u1.regs regI ≤ min (b1 * (2 * w) + w) len)
    (hmidJ : min (b1 * (2 * w) + w) len ≤ u1.regs regJ)
    (hjHi : u1.regs regJ ≤ min (b1 * (2 * w) + 2 * w) len)
    (hsum : (u1.regs regI - b1 * (2 * w)) + (u1.regs regJ - min (b1 * (2 * w) + w) len) =
      k - b1 * (2 * w))
    (hPrev : ∀ b' < b1, ∀ p q, b' * (2 * w) ≤ p → p ≤ q → q < min ((b' + 1) * (2 * w)) len →
      u1.arrs arrTK p ≤ u1.arrs arrTK q)
    (hCur : ∀ p q, b1 * (2 * w) ≤ p → p ≤ q → q < k → u1.arrs arrTK p ≤ u1.arrs arrTK q)
    (hFront : ∀ p, b1 * (2 * w) ≤ p → p < k →
      (u1.regs regI < min (b1 * (2 * w) + w) len → u1.arrs arrTK p ≤ s₀.arrs arrK (u1.regs regI)) ∧
      (u1.regs regJ < min (b1 * (2 * w) + 2 * w) len →
        u1.arrs arrTK p ≤ s₀.arrs arrK (u1.regs regJ)))
    (hPrevS : ∀ x y, (∃ p < b1 * (2 * w), u1.arrs arrTK p = x ∧ u1.arrs arrTV p = y) ↔
      (∃ p < b1 * (2 * w), s₀.arrs arrK p = x ∧ s₀.arrs arrV p = y))
    (hCurS : ∀ x y, (∃ p, b1 * (2 * w) ≤ p ∧ p < k ∧ u1.arrs arrTK p = x ∧ u1.arrs arrTV p = y) ↔
      ((∃ p, b1 * (2 * w) ≤ p ∧ p < u1.regs regI ∧ s₀.arrs arrK p = x ∧ s₀.arrs arrV p = y) ∨
       (∃ p, min (b1 * (2 * w) + w) len ≤ p ∧ p < u1.regs regJ ∧
         s₀.arrs arrK p = x ∧ s₀.arrs arrV p = y)))
    (hArr : ∀ a, a ≠ arrTK → a ≠ arrTV → u1.arrs a = s₀.arrs a)
    (hReg : ∀ r, r ≠ regK → r ≠ regKLim → r ≠ regLo → r ≠ regMid → r ≠ regHi → r ≠ regI →
      r ≠ regJ → r ≠ regTake → u1.regs r = s₀.regs r)
    (htake : ¬ (u1.regs regI < min (b1 * (2 * w) + w) len ∧
      (u1.regs regJ = min (b1 * (2 * w) + 2 * w) len ∨
       s₀.arrs arrK (u1.regs regI) ≤ s₀.arrs arrK (u1.regs regJ)))) :
    let s2 := u1.setReg regTake 0
    let r := (mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake).execPure s2
    r.1.regs regK = k ∧ r.1.regs regKLim = len ∧
    MergePassInv arrTK arrTV (s₀.arrs arrK) (s₀.arrs arrV) s₀ len w regK regKLim regLo regMid
      regHi regI regJ regTake (k + 1) (r.1.setReg regK (k + 1)) ∧
    r.2 ≤ 20 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    ← ne_eq] at harr hreg
  obtain ⟨⟨hKV, hKTK, hKTV⟩, ⟨hVTK, hVTV⟩, hTKTV, _⟩ := harr
  obtain ⟨_, _, ⟨_, hKLo, hKMid, hKHi, hKI, hKJ, hKT⟩,
    ⟨_, _, _, hKLI, hKLJ, hKLT⟩, ⟨_, _, hLoI, hLoJ, hLoT⟩,
    ⟨_, hMidI, hMidJ, hMidT⟩, ⟨hHiI, hHiJ, hHiT⟩, ⟨hIJ, hIT⟩, hJT, _⟩ := hreg
  set origK := s₀.arrs arrK
  set origV := s₀.arrs arrV
  set lo1 := b1 * (2 * w)
  set mid1 := min (lo1 + w) len
  set hi1 := min (lo1 + 2 * w) len
  set i1 := u1.regs regI
  set j1 := u1.regs regJ
  have hu1K_arr : u1.arrs arrK = origK := hArr arrK hKTK hKTV
  have hu1V_arr : u1.arrs arrV = origV := hArr arrV hVTK hVTV
  have hright_sorted : ∀ p q, mid1 ≤ p → p ≤ q → q < hi1 → origK p ≤ origK q := by
    intro p q hp hpq hq
    have h1 : (2 * b1 + 1) * w = lo1 + w := by dsimp [lo1]; ring
    have h2 : (2 * b1 + 1 + 1) * w = lo1 + 2 * w := by dsimp [lo1]; ring
    exact hblk (2 * b1 + 1) p q (by omega) hpq (by rw [h2]; exact hq)
  have hj_lt : j1 < hi1 := by omega
  have hi_or_gt : i1 = mid1 ∨ origK j1 < origK i1 := by
    by_cases him : i1 < mid1
    · right; push Not at htake; exact (htake him).2
    · left; omega
  set s2 := u1.setReg regTake 0
  have hw_res : (mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake).execPure s2 =
      (((s2.setArr arrTK k (origK j1)).setArr arrTV k (origV j1)).setReg regJ (j1 + 1),
        ((mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake).execPure s2).2) ∧
      ((mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake).execPure s2).2 ≤ 20 := by
    simp only [mergeWriteProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
      RAMStmt.execPure_store, RAMStmt.execPure_seq, RAMStmt.execPure_ite, RAMExpr.eval_const,
      RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.eval_add, RAMExpr.cost_const,
      RAMExpr.cost_reg, RAMExpr.cost_load, RAMExpr.cost_add, s2, RAMState.setReg_regs_same,
      ne_eq, not_true_eq_false, ↓reduceIte, RAMState.setArr_regs, RAMState.setReg_regs_ne _ hKT,
      hK, RAMState.setReg_regs_ne _ hJT, RAMState.setReg_arrs, hu1K_arr,
      RAMState.setArr_arrs_ne_arr _ hVTK, hu1V_arr, j1]
    exact ⟨trivial, by omega⟩
  dsimp only
  rw [hw_res.1]; dsimp only
  set uN := (((s2.setArr arrTK k (origK j1)).setArr arrTV k (origV j1)).setReg regJ
    (j1 + 1)).setReg regK (k + 1)
  have huNTK : ∀ p, uN.arrs arrTK p = if p = k then origK j1 else u1.arrs arrTK p := fun p => by
    simp only [uN, RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ hTKTV]
    by_cases hp : p = k
    · subst hp; simp
    · simp [hp, s2]
  have huNTV : ∀ p, uN.arrs arrTV p = if p = k then origV j1 else u1.arrs arrTV p := fun p => by
    simp only [uN, RAMState.setReg_arrs]
    by_cases hp : p = k
    · subst hp; simp
    · simp [hp, RAMState.setArr_arrs_ne_arr _ hTKTV.symm, s2]
  refine ⟨by simp [s2, RAMState.setReg_regs_ne _ hKJ, RAMState.setArr_regs,
      RAMState.setReg_regs_ne _ hKT, hK],
    by simp [s2, RAMState.setReg_regs_ne _ hKLJ, RAMState.setArr_regs,
      RAMState.setReg_regs_ne _ hKLT, hKL],
    ⟨b1, ?_⟩, hw_res.2⟩
  refine ⟨by simp only [uN, s2, RAMState.setReg_regs_ne _ hKLo.symm, RAMState.setReg_regs_ne _ hLoJ,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hLoT, hLo]; rfl,
    by simp only [uN, s2, RAMState.setReg_regs_ne _ hKMid.symm, RAMState.setReg_regs_ne _ hMidJ,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hMidT, hMid]; rfl,
    by simp only [uN, s2, RAMState.setReg_regs_ne _ hKHi.symm, RAMState.setReg_regs_ne _ hHiJ,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hHiT, hHi]; rfl,
    by omega, by omega,
    by simp only [uN, s2, RAMState.setReg_regs_ne _ hKI.symm, RAMState.setReg_regs_ne _ hIJ,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hIT]; exact hloI,
    by simp only [uN, s2, RAMState.setReg_regs_ne _ hKI.symm, RAMState.setReg_regs_ne _ hIJ,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hIT]; exact hiMid,
    by simp only [uN, RAMState.setReg_regs_ne _ hKJ.symm, RAMState.setReg_regs_same]; omega,
    by simp only [uN, RAMState.setReg_regs_ne _ hKJ.symm, RAMState.setReg_regs_same]; omega,
    by simp only [uN, s2, RAMState.setReg_regs_ne _ hKI.symm, RAMState.setReg_regs_ne _ hIJ,
      RAMState.setArr_regs, RAMState.setReg_regs_ne _ hIT,
      RAMState.setReg_regs_ne _ hKJ.symm, RAMState.setReg_regs_same]; omega,
    fun b' hb' p q hp hpq hq => by
      have hpl : p < lo1 := lt_of_le_of_lt hpq (lt_of_lt_of_le hq (le_trans (min_le_left _ _)
        (Nat.mul_le_mul_right _ (by omega))))
      have hql : q < lo1 := lt_of_lt_of_le hq (le_trans (min_le_left _ _)
        (Nat.mul_le_mul_right _ (by omega)))
      rw [huNTK p, huNTK q]; simp only [show p ≠ k by omega, show q ≠ k by omega, ↓reduceIte]
      exact hPrev b' hb' p q hp hpq hq,
    fun p q hp hpq hq => by
      rw [huNTK p, huNTK q]
      by_cases hqk : q = k
      · subst hqk
        by_cases hpk : p = q
        · subst hpk; exact le_rfl
        · simp only [hpk, ↓reduceIte]
          exact (hFront p hp (by omega)).2 hj_lt
      · simp only [hqk, ↓reduceIte, show p ≠ k by omega]
        exact hCur p q hp hpq (by omega),
    fun p hp hpk => by
      simp only [uN, s2, RAMState.setReg_regs_ne _ hKI.symm, RAMState.setReg_regs_ne _ hIJ,
        RAMState.setReg_regs_ne _ hIT, RAMState.setReg_regs_ne _ hKJ.symm,
        RAMState.setReg_regs_same, RAMState.setArr_regs]
      rw [huNTK p]
      by_cases hpe : p = k
      · subst hpe; simp only [↓reduceIte]
        refine ⟨fun hi' => ?_, fun hj' => hright_sorted j1 (j1 + 1) hmidJ (by omega) hj'⟩
        rcases hi_or_gt with h | h
        · omega
        · exact le_of_lt h
      · simp only [hpe, ↓reduceIte]
        exact ⟨fun hi' => (hFront p hp (by omega)).1 hi',
          fun hj' => le_trans ((hFront p hp (by omega)).2 hj_lt)
            (hright_sorted j1 (j1 + 1) hmidJ (by omega) hj')⟩,
    fun x y => by
      have hsame : ∀ p < lo1, uN.arrs arrTK p = u1.arrs arrTK p ∧
          uN.arrs arrTV p = u1.arrs arrTV p := fun p hp => by
        rw [huNTK p, huNTV p]; simp [show p ≠ k by omega]
      constructor
      · rintro ⟨p, hp, h1, h2⟩
        exact (hPrevS x y).mp ⟨p, hp, (hsame p hp).1 ▸ h1, (hsame p hp).2 ▸ h2⟩
      · rintro ⟨p, hp, h1, h2⟩
        obtain ⟨p', hp', h1', h2'⟩ := (hPrevS x y).mpr ⟨p, hp, h1, h2⟩
        exact ⟨p', hp', (hsame p' hp').1.trans h1', (hsame p' hp').2.trans h2'⟩,
    fun x y => by
      simp only [uN, s2, RAMState.setReg_regs_ne _ hKI.symm, RAMState.setReg_regs_ne _ hIJ,
        RAMState.setReg_regs_ne _ hIT, RAMState.setReg_regs_ne _ hKJ.symm,
        RAMState.setReg_regs_same, RAMState.setArr_regs]
      constructor
      · rintro ⟨p, hp1, hp2, hpk, hpv⟩
        change uN.arrs arrTK p = x at hpk; change uN.arrs arrTV p = y at hpv
        rw [huNTK p] at hpk; rw [huNTV p] at hpv
        by_cases hpe : p = k
        · simp only [hpe, ↓reduceIte] at hpk hpv
          exact Or.inr ⟨j1, hmidJ, by omega, hpk, hpv⟩
        · simp only [hpe, ↓reduceIte] at hpk hpv
          rcases (hCurS x y).mp ⟨p, hp1, by omega, hpk, hpv⟩ with
            ⟨p', ha, hb, hc, hd⟩ | ⟨p', ha, hb, hc, hd⟩
          · exact Or.inl ⟨p', ha, hb, hc, hd⟩
          · exact Or.inr ⟨p', ha, by omega, hc, hd⟩
      · rintro (⟨p, hp1, hp2, hpk, hpv⟩ | ⟨p, hp1, hp2, hpk, hpv⟩)
        · obtain ⟨p', hp1', hp2', hk', hv'⟩ :=
            (hCurS x y).mpr (Or.inl ⟨p, hp1, hp2, hpk, hpv⟩)
          refine ⟨p', hp1', by omega, ?_, ?_⟩
          · change uN.arrs arrTK p' = x; rw [huNTK p']; simp [show p' ≠ k by omega, hk']
          · change uN.arrs arrTV p' = y; rw [huNTV p']; simp [show p' ≠ k by omega, hv']
        · by_cases hpj : p = j1
          · subst hpj
            refine ⟨k, hloK, by omega, ?_, ?_⟩
            · change uN.arrs arrTK k = x; rw [huNTK k]; simp [hpk]
            · change uN.arrs arrTV k = y; rw [huNTV k]; simp [hpv]
          · obtain ⟨p', hp1', hp2', hk', hv'⟩ :=
              (hCurS x y).mpr (Or.inr ⟨p, hp1, by omega, hpk, hpv⟩)
            refine ⟨p', hp1', by omega, ?_, ?_⟩
            · change uN.arrs arrTK p' = x; rw [huNTK p']; simp [show p' ≠ k by omega, hk']
            · change uN.arrs arrTV p' = y; rw [huNTV p']; simp [show p' ≠ k by omega, hv'],
    fun a ha1 ha2 => by
      ext idx; simp only [uN, s2, RAMState.setReg_arrs,
        RAMState.setArr_arrs_ne_arr _ ha2, RAMState.setArr_arrs_ne_arr _ ha1]
      rw [hArr a ha1 ha2],
    fun r h1 h2 h3 h4 h5 h6 h7 h8 => by
      simp only [uN, s2, RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h7,
        RAMState.setArr_regs, RAMState.setReg_regs_ne _ h8]
      exact hReg r h1 h2 h3 h4 h5 h6 h7 h8⟩

private theorem mergeWrite_step_spec {arrK arrV arrTK arrTV : ℕ} {s₀ : RAMState}
    {len w regLen regW regK regKLim regLo regMid regHi regI regJ regTake : ℕ}
    (harr : List.Nodup [arrK, arrV, arrTK, arrTV])
    (hreg : List.Nodup [regLen, regW, regK, regKLim, regLo, regMid, regHi, regI, regJ, regTake])
    (hblk : ∀ b i j, b * w ≤ i → i ≤ j → j < min ((b + 1) * w) len →
      s₀.arrs arrK i ≤ s₀.arrs arrK j)
    (k b1 : ℕ) (u1 : RAMState)
    (hK : u1.regs regK = k) (hKL : u1.regs regKLim = len)
    (hLo : u1.regs regLo = b1 * (2 * w))
    (hMid : u1.regs regMid = min (b1 * (2 * w) + w) len)
    (hHi : u1.regs regHi = min (b1 * (2 * w) + 2 * w) len)
    (hloK : b1 * (2 * w) ≤ k) (hkHi : k < min (b1 * (2 * w) + 2 * w) len)
    (hloI : b1 * (2 * w) ≤ u1.regs regI) (hiMid : u1.regs regI ≤ min (b1 * (2 * w) + w) len)
    (hmidJ : min (b1 * (2 * w) + w) len ≤ u1.regs regJ)
    (hjHi : u1.regs regJ ≤ min (b1 * (2 * w) + 2 * w) len)
    (hsum : (u1.regs regI - b1 * (2 * w)) + (u1.regs regJ - min (b1 * (2 * w) + w) len) =
      k - b1 * (2 * w))
    (hPrev : ∀ b' < b1, ∀ p q, b' * (2 * w) ≤ p → p ≤ q → q < min ((b' + 1) * (2 * w)) len →
      u1.arrs arrTK p ≤ u1.arrs arrTK q)
    (hCur : ∀ p q, b1 * (2 * w) ≤ p → p ≤ q → q < k → u1.arrs arrTK p ≤ u1.arrs arrTK q)
    (hFront : ∀ p, b1 * (2 * w) ≤ p → p < k →
      (u1.regs regI < min (b1 * (2 * w) + w) len → u1.arrs arrTK p ≤ s₀.arrs arrK (u1.regs regI)) ∧
      (u1.regs regJ < min (b1 * (2 * w) + 2 * w) len →
        u1.arrs arrTK p ≤ s₀.arrs arrK (u1.regs regJ)))
    (hPrevS : ∀ x y, (∃ p < b1 * (2 * w), u1.arrs arrTK p = x ∧ u1.arrs arrTV p = y) ↔
      (∃ p < b1 * (2 * w), s₀.arrs arrK p = x ∧ s₀.arrs arrV p = y))
    (hCurS : ∀ x y, (∃ p, b1 * (2 * w) ≤ p ∧ p < k ∧ u1.arrs arrTK p = x ∧ u1.arrs arrTV p = y) ↔
      ((∃ p, b1 * (2 * w) ≤ p ∧ p < u1.regs regI ∧ s₀.arrs arrK p = x ∧ s₀.arrs arrV p = y) ∨
       (∃ p, min (b1 * (2 * w) + w) len ≤ p ∧ p < u1.regs regJ ∧
         s₀.arrs arrK p = x ∧ s₀.arrs arrV p = y)))
    (hArr : ∀ a, a ≠ arrTK → a ≠ arrTV → u1.arrs a = s₀.arrs a)
    (hReg : ∀ r, r ≠ regK → r ≠ regKLim → r ≠ regLo → r ≠ regMid → r ≠ regHi → r ≠ regI →
      r ≠ regJ → r ≠ regTake → u1.regs r = s₀.regs r) :
    let r := (ramSeq [mergeTakeProg arrK regMid regHi regI regJ regTake,
      mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake]).execPure u1
    r.1.regs regK = k ∧ r.1.regs regKLim = len ∧
    MergePassInv arrTK arrTV (s₀.arrs arrK) (s₀.arrs arrV) s₀ len w regK regKLim regLo regMid
      regHi regI regJ regTake (k + 1) (r.1.setReg regK (k + 1)) ∧
    r.2 ≤ 40 := by
  have harr' := harr; have hreg' := hreg
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    ← ne_eq] at harr' hreg'
  obtain ⟨⟨_, hKTK, hKTV⟩, _, _, _⟩ := harr'
  obtain ⟨_, _, _, _, _, ⟨_, _, _, hMidT⟩, ⟨_, _, hHiT⟩, ⟨_, hIT⟩, hJT, _⟩ := hreg'
  have hTake := mergeTakeProg_spec (arrK := arrK) hMidT hHiT hIT hJT u1
  have hu1K_arr : u1.arrs arrK = s₀.arrs arrK := hArr arrK hKTK hKTV
  simp only [ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_seq]
  rw [hTake.1]
  have htake_iff : (u1.regs regI < u1.regs regMid ∧
      (u1.regs regJ = u1.regs regHi ∨ u1.arrs arrK (u1.regs regI) ≤ u1.arrs arrK (u1.regs regJ))) ↔
      (u1.regs regI < min (b1 * (2 * w) + w) len ∧
      (u1.regs regJ = min (b1 * (2 * w) + 2 * w) len ∨
       s₀.arrs arrK (u1.regs regI) ≤ s₀.arrs arrK (u1.regs regJ))) := by
    rw [hMid, hHi, hu1K_arr]
  by_cases htake : u1.regs regI < min (b1 * (2 * w) + w) len ∧
      (u1.regs regJ = min (b1 * (2 * w) + 2 * w) len ∨
       s₀.arrs arrK (u1.regs regI) ≤ s₀.arrs arrK (u1.regs regJ))
  · have hcond : u1.regs regI < u1.regs regMid ∧
        (u1.regs regJ = u1.regs regHi ∨
         u1.arrs arrK (u1.regs regI) ≤ u1.arrs arrK (u1.regs regJ)) := htake_iff.mpr htake
    simp only [hcond, and_self, ↓reduceIte]
    have hL := mergeWrite_left_spec harr hreg hblk k b1 u1 hK hKL hLo hMid hHi hloK hkHi hloI
      hiMid hmidJ hjHi hsum hPrev hCur hFront hPrevS hCurS hArr hReg htake
    exact ⟨hL.1, hL.2.1, hL.2.2.1, by have := hTake.2; have := hL.2.2.2; omega⟩
  · have hcond : ¬ (u1.regs regI < u1.regs regMid ∧
        (u1.regs regJ = u1.regs regHi ∨
         u1.arrs arrK (u1.regs regI) ≤ u1.arrs arrK (u1.regs regJ))) := fun h =>
      htake (htake_iff.mp h)
    simp only [hcond, ↓reduceIte]
    have hR := mergeWrite_right_spec harr hreg hblk k b1 u1 hK hKL hLo hMid hHi hloK hkHi hloI
      hiMid hmidJ hjHi hsum hPrev hCur hFront hPrevS hCurS hArr hReg htake
    exact ⟨hR.1, hR.2.1, hR.2.2.1, by have := hTake.2; have := hR.2.2.2; omega⟩

private theorem mergePassProg_spec {arrK arrV arrTK arrTV : ℕ}
    {regLen regW regK regKLim regLo regMid regHi regI regJ regTake : ℕ}
    (harr : List.Nodup [arrK, arrV, arrTK, arrTV])
    (hreg : List.Nodup [regLen, regW, regK, regKLim, regLo, regMid, regHi, regI, regJ, regTake])
    (s₀ : RAMState) (hw : 1 ≤ s₀.regs regW)
    (hblk : ∀ b i j, b * s₀.regs regW ≤ i → i ≤ j →
      j < min ((b + 1) * s₀.regs regW) (s₀.regs regLen) →
      s₀.arrs arrK i ≤ s₀.arrs arrK j) :
    let res := (mergePassProg arrK arrV arrTK arrTV regLen regW regK regKLim regLo regMid regHi
      regI regJ regTake).execPure s₀
    let len := s₀.regs regLen
    let w2 := 2 * s₀.regs regW
    (∀ b i j, b * w2 ≤ i → i ≤ j → j < min ((b + 1) * w2) len →
      res.1.arrs arrK i ≤ res.1.arrs arrK j) ∧
    PairSetEq (res.1.arrs arrK) (res.1.arrs arrV) (s₀.arrs arrK) (s₀.arrs arrV) len ∧
    (∀ a, a ≠ arrK → a ≠ arrV → a ≠ arrTK → a ≠ arrTV → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regK → r ≠ regKLim → r ≠ regLo → r ≠ regMid → r ≠ regHi → r ≠ regI → r ≠ regJ →
      r ≠ regTake → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ 120 * len + 60 := by
  have hsubInit : List.Nodup [regLen, regW, regLo, regMid, regHi, regI, regJ] := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg ⊢
    tauto
  have hreg' := hreg
  have harr' := harr
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    ← ne_eq] at harr hreg
  obtain ⟨⟨hKV, hKTK, hKTV⟩, ⟨hVTK, hVTV⟩, _, _⟩ := harr
  obtain ⟨⟨_, hLenK, hLenKL, hLenLo, hLenMid, hLenHi, hLenI, hLenJ, hLenT⟩,
    ⟨hWK, hWKL, hWLo, hWMid, hWHi, hWI, hWJ, hWT⟩,
    ⟨hKKL, hKLo, hKMid, hKHi, hKI, hKJ, _⟩,
    ⟨hKLLo, hKLMid, hKLHi, hKLI, hKLJ, _⟩, _, _, _, _, _, _⟩ := hreg
  set len := s₀.regs regLen
  set w := s₀.regs regW
  set origK := s₀.arrs arrK
  set origV := s₀.arrs arrV
  have hInit := mergeInitProg_spec hsubInit s₀
  set sInit := (mergeInitProg regLen regW regLo regMid regHi regI regJ).execPure s₀
  have hsInitLen : sInit.1.regs regLen = len :=
    hInit.2.2.2.2.2.2.1 regLen hLenLo hLenMid hLenHi hLenI hLenJ
  let Inv := MergePassInv arrTK arrTV origK origV s₀ len w regK regKLim regLo regMid regHi regI
    regJ regTake
  have hPass0 : Inv 0 ((sInit.1.setReg regKLim (RAMExpr.eval sInit.1 (.reg regLen))).setReg regK 0)
      := by
    refine ⟨0, ?_⟩
    have hreg0 : ∀ r, r ≠ regK → r ≠ regKLim →
        ((sInit.1.setReg regKLim (RAMExpr.eval sInit.1 (.reg regLen))).setReg regK 0).regs r =
          sInit.1.regs r := fun r h1 h2 => by
      simp only [RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2]
    refine ⟨by rw [hreg0 regLo hKLo.symm hKLLo.symm]; simpa using hInit.1,
      by rw [hreg0 regMid hKMid.symm hKLMid.symm]; simpa [w, len] using hInit.2.1,
      by rw [hreg0 regHi hKHi.symm hKLHi.symm]; simpa [w, len] using hInit.2.2.1,
      by simp, Nat.zero_le _,
      by rw [hreg0 regI hKI.symm hKLI.symm]; simp [hInit.2.2.2.1],
      by rw [hreg0 regI hKI.symm hKLI.symm]; simp [hInit.2.2.2.1],
      by rw [hreg0 regJ hKJ.symm hKLJ.symm, hInit.2.2.2.2.1]; simp [w, len],
      by rw [hreg0 regJ hKJ.symm hKLJ.symm, hInit.2.2.2.2.1]; dsimp [w, len]; omega,
      by rw [hreg0 regI hKI.symm hKLI.symm, hreg0 regJ hKJ.symm hKLJ.symm,
          hInit.2.2.2.1, hInit.2.2.2.2.1]; simp [w, len],
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ => by simp,
      fun _ _ => by
        rw [hreg0 regI hKI.symm hKLI.symm, hreg0 regJ hKJ.symm hKLJ.symm,
          hInit.2.2.2.1, hInit.2.2.2.2.1]
        simp only [zero_mul, zero_add]
        constructor
        · rintro ⟨p, _, h2, _⟩; omega
        · rintro (⟨p, _, h2, _⟩ | ⟨p, h1, h2, _⟩) <;> dsimp [w, len] at * <;> omega,
      fun a _ _ => by simp [hInit.2.2.2.2.2.1],
      fun r h1 h2 h3 h4 h5 h6 h7 _ => by
        rw [hreg0 r h1 h2]; exact hInit.2.2.2.2.2.2.1 r h3 h4 h5 h6 h7⟩
  let mergeBody : RAMStmt := ramSeq
    [ mergeAdvProg regLen regW regK regLo regMid regHi regI regJ,
      mergeTakeProg arrK regMid regHi regI regJ regTake,
      mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake ]
  have hMergeLoop := forUpProg_spec hKKL (.reg regLen) mergeBody sInit.1 Inv 85 hPass0
    (fun k u hk hK hKL hInv => by
      have hkLen : k < len := by simpa [hsInitLen] using hk
      have hKL' : u.regs regKLim = len := by simpa [hsInitLen] using hKL
      have hRegU : ∀ r, r ≠ regK → r ≠ regKLim → r ≠ regLo → r ≠ regMid → r ≠ regHi → r ≠ regI →
          r ≠ regJ → r ≠ regTake → u.regs r = s₀.regs r :=
        hInv.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hArrU : ∀ a, a ≠ arrTK → a ≠ arrTV → u.arrs a = s₀.arrs a :=
        hInv.choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have huLen : u.regs regLen = len :=
        hRegU regLen hLenK hLenKL hLenLo hLenMid hLenHi hLenI hLenJ hLenT
      have huW : u.regs regW = w := hRegU regW hWK hWKL hWLo hWMid hWHi hWI hWJ hWT
      have hAdv := mergeAdvProg_spec hreg' hw k u hkLen hK hKL' huLen huW hInv
      rcases hAdv with ⟨b1, hu1K, hu1KL, hu1Lo, hu1Mid, hu1Hi, hlo1K, hkHi1, hlo1I, hi1Mid,
        hmid1J, hj1Hi, hsum1, hPrev1, hCur1, hFront1, hPrevS1, hCurS1, hu1Arr, hu1Reg, hcAdv⟩
      have hW := mergeWrite_step_spec harr' hreg' hblk k b1
        ((mergeAdvProg regLen regW regK regLo regMid regHi regI regJ).execPure u).1
        hu1K hu1KL hu1Lo hu1Mid hu1Hi hlo1K hkHi1 hlo1I hi1Mid hmid1J hj1Hi hsum1
        hPrev1 hCur1 hFront1 hPrevS1 hCurS1 (fun a h1 h2 => by rw [hu1Arr]; exact hArrU a h1 h2)
        hu1Reg
      have hstep_eq : mergeBody.execPure u =
          let r1 := (mergeAdvProg regLen regW regK regLo regMid regHi regI regJ).execPure u
          let r2 := (ramSeq [mergeTakeProg arrK regMid regHi regI regJ regTake,
            mergeWriteProg arrK arrV arrTK arrTV regK regI regJ regTake]).execPure r1.1
          (r2.1, r1.2 + r2.2) := rfl
      rw [hstep_eq]; dsimp only
      refine ⟨hW.1, by rw [hW.2.1]; exact hsInitLen.symm, hW.2.2.1, by omega⟩)
  set sM := ((forUpProg regK regKLim (.reg regLen) mergeBody).execPure sInit.1).1
  have hMInv : Inv len sM := by simpa [sM, hsInitLen] using hMergeLoop.2.2.1
  have hMCost : ((forUpProg regK regKLim (.reg regLen) mergeBody).execPure sInit.1).2 ≤
      1 + 6 + len * (85 + 7) := by
    simpa [hsInitLen] using hMergeLoop.2.2.2
  rcases hMInv with ⟨bF, _, _, _, hloFL, hlenHiF, hloFI, hiFMid, hmidFJ, hjFHi, hsumF,
    hPrevF, hCurF, _, hPrevSF, hCurSF, hArrF, hRegF⟩
  have hSortTK : ∀ b' p q, b' * (2 * w) ≤ p → p ≤ q → q < min ((b' + 1) * (2 * w)) len →
      sM.arrs arrTK p ≤ sM.arrs arrTK q := by
    intro b' p q hp hpq hq
    by_cases hlt : b' < bF
    · exact hPrevF b' hlt p q hp hpq hq
    · have hbe : b' = bF := by
        have h1 : bF * (2 * w) + 2 * w ≥ len := by omega
        by_contra hne
        have : (bF + 1) * (2 * w) ≤ b' * (2 * w) := Nat.mul_le_mul_right _ (by omega)
        have : (bF + 1) * (2 * w) = bF * (2 * w) + 2 * w := by ring
        omega
      subst hbe; exact hCurF p q hp hpq (by omega)
  have hSetTK : PairSetEq (sM.arrs arrTK) (sM.arrs arrTV) origK origV len := by
    have hiF_eq : sM.regs regI = min (bF * (2 * w) + w) len := by omega
    have hjF_eq : sM.regs regJ = len := by omega
    intro x y; constructor
    · rintro ⟨p, hp, h1, h2⟩
      by_cases hplo : p < bF * (2 * w)
      · obtain ⟨p', hp', hk', hv'⟩ := (hPrevSF x y).mp ⟨p, hplo, h1, h2⟩
        exact ⟨p', by omega, hk', hv'⟩
      · rcases (hCurSF x y).mp ⟨p, by omega, hp, h1, h2⟩ with
          ⟨p', _, hp', hk', hv'⟩ | ⟨p', _, hp', hk', hv'⟩
        · exact ⟨p', by omega, hk', hv'⟩
        · exact ⟨p', by omega, hk', hv'⟩
    · rintro ⟨p, hp, h1, h2⟩
      by_cases hplo : p < bF * (2 * w)
      · obtain ⟨p', hp', hk', hv'⟩ := (hPrevSF x y).mpr ⟨p, hplo, h1, h2⟩
        exact ⟨p', by omega, hk', hv'⟩
      · by_cases hpm : p < min (bF * (2 * w) + w) len
        · obtain ⟨p', _, hp', hk', hv'⟩ :=
            (hCurSF x y).mpr (Or.inl ⟨p, by omega, by omega, h1, h2⟩)
          exact ⟨p', hp', hk', hv'⟩
        · obtain ⟨p', _, hp', hk', hv'⟩ :=
            (hCurSF x y).mpr (Or.inr ⟨p, by omega, by omega, h1, h2⟩)
          exact ⟨p', hp', hk', hv'⟩
  let CopyInv (m : ℕ) (u : RAMState) : Prop :=
    (∀ p < m, u.arrs arrK p = sM.arrs arrTK p ∧ u.arrs arrV p = sM.arrs arrTV p) ∧
    u.arrs arrTK = sM.arrs arrTK ∧ u.arrs arrTV = sM.arrs arrTV ∧
    (∀ a, a ≠ arrK → a ≠ arrV → a ≠ arrTK → a ≠ arrTV → u.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regK → r ≠ regKLim → u.regs r = sM.regs r)
  have hsM_rlen : sM.regs regLen = len :=
    hRegF regLen hLenK hLenKL hLenLo hLenMid hLenHi hLenI hLenJ hLenT
  have hCopyLoop := forUpProg_spec hKKL (.reg regLen) (mergeCopyProg arrK arrV arrTK arrTV regK)
    sM CopyInv 12
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), by simp, by simp,
     fun a _ _ ha3 ha4 => by simp [hArrF a ha3 ha4],
     fun r h1 h2 => by simp [h1, h2]⟩
    (fun k u _ hK hKL ⟨hDone, hTK, hTV, hOther, hRegC⟩ => by
      simp only [mergeCopyProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_store,
        RAMStmt.execPure_seq, RAMExpr.eval_reg, RAMExpr.eval_load, RAMExpr.cost_reg,
        RAMExpr.cost_load, hK, RAMState.setArr_regs, RAMState.setArr_arrs_ne_arr _ hKTV.symm,
        hTK, hTV]
      refine ⟨trivial, hKL,
        ⟨fun p hp => by
          by_cases hpk : p = k
          · subst hpk; simp [RAMState.setArr_arrs_ne_arr _ hKV]
          · simp only [RAMState.setReg_arrs, RAMState.setArr_arrs_ne_arr _ hKV,
              RAMState.setArr_arrs_ne_idx _ _ hpk, RAMState.setArr_arrs_ne_arr _ hKV.symm]
            exact hDone p (by omega),
         by ext p; simp [RAMState.setArr_arrs_ne_arr _ hVTK.symm,
            RAMState.setArr_arrs_ne_arr _ hKTK.symm, hTK],
         by ext p; simp [RAMState.setArr_arrs_ne_arr _ hVTV.symm,
            RAMState.setArr_arrs_ne_arr _ hKTV.symm, hTV],
         fun a ha1 ha2 ha3 ha4 => by
           ext p; simp [RAMState.setArr_arrs_ne_arr _ ha2, RAMState.setArr_arrs_ne_arr _ ha1,
             hOther a ha1 ha2 ha3 ha4],
         fun r h1 h2 => by
           rw [RAMState.setReg_regs_ne _ h1, RAMState.setArr_regs, RAMState.setArr_regs]
           exact hRegC r h1 h2⟩,
        by omega⟩)
  have hCFin : CopyInv len
      ((forUpProg regK regKLim (.reg regLen) (mergeCopyProg arrK arrV arrTK arrTV regK)).execPure
        sM).1 := by
    simpa [hsM_rlen] using hCopyLoop.2.2.1
  have hCCost :
      ((forUpProg regK regKLim (.reg regLen) (mergeCopyProg arrK arrV arrTK arrTV regK)).execPure
        sM).2 ≤ 1 + 6 + len * (12 + 7) := by
    simpa [hsM_rlen] using hCopyLoop.2.2.2
  have hpass_eq : (mergePassProg arrK arrV arrTK arrTV regLen regW regK regKLim regLo regMid regHi
      regI regJ regTake).execPure s₀ =
      (((forUpProg regK regKLim (.reg regLen) (mergeCopyProg arrK arrV arrTK arrTV regK)).execPure
          sM).1,
        sInit.2 +
          (((forUpProg regK regKLim (.reg regLen) mergeBody).execPure sInit.1).2 +
           ((forUpProg regK regKLim (.reg regLen)
              (mergeCopyProg arrK arrV arrTK arrTV regK)).execPure sM).2)) := rfl
  rw [hpass_eq]; dsimp only
  obtain ⟨hDoneF, _, _, hOtherF, hRegCF⟩ := hCFin
  refine ⟨fun b' p q hp hpq hq => ?_, fun x y => ?_, hOtherF,
    fun r h1 h2 h3 h4 h5 h6 h7 h8 => (hRegCF r h1 h2).trans (hRegF r h1 h2 h3 h4 h5 h6 h7 h8),
    by have := hInit.2.2.2.2.2.2.2; omega⟩
  · have hpl : p < len := lt_of_le_of_lt hpq (lt_of_lt_of_le hq (min_le_right _ _))
    have hql : q < len := lt_of_lt_of_le hq (min_le_right _ _)
    rw [(hDoneF p hpl).1, (hDoneF q hql).1]
    exact hSortTK b' p q hp hpq hq
  · constructor
    · rintro ⟨p, hp, h1, h2⟩
      exact (hSetTK x y).mp ⟨p, hp, (hDoneF p hp).1 ▸ h1, (hDoneF p hp).2 ▸ h2⟩
    · rintro ⟨p, hp, h1, h2⟩
      obtain ⟨p', hp', h1', h2'⟩ := (hSetTK x y).mpr ⟨p, hp, h1, h2⟩
      exact ⟨p', hp', (hDoneF p' hp').1.trans h1', (hDoneF p' hp').2.trans h2'⟩

/-- Correctness and `O(len * passes)` step bound of `mergeSortProg`: when `len ≤ 2 ^ passes`,
`arrK[0..len-1]` is sorted, `(arrK, arrV)` preserves the exact `(key, val)` pair set on `[0, len)`,
arrays outside `{arrK, arrV, arrTK, arrTV}` are unchanged, and registers outside the scratch set
are preserved. -/
theorem mergeSortProg_spec {arrK arrV arrTK arrTV : ℕ}
    {regLen regPasses regP regPLim regW regK regKLim regLo regMid regHi regI regJ regTake : ℕ}
    (harr : List.Nodup [arrK, arrV, arrTK, arrTV])
    (hreg : List.Nodup [regLen, regPasses, regP, regPLim, regW, regK, regKLim, regLo, regMid,
      regHi, regI, regJ, regTake])
    (s₀ : RAMState) (hpow : s₀.regs regLen ≤ 2 ^ (s₀.regs regPasses)) :
    let res := (mergeSortProg arrK arrV arrTK arrTV regLen regPasses regP regPLim regW regK
      regKLim regLo regMid regHi regI regJ regTake).execPure s₀
    let len := s₀.regs regLen
    (∀ i j, i ≤ j → j < len → res.1.arrs arrK i ≤ res.1.arrs arrK j) ∧
    PairSetEq (res.1.arrs arrK) (res.1.arrs arrV) (s₀.arrs arrK) (s₀.arrs arrV) len ∧
    (∀ a, a ≠ arrK → a ≠ arrV → a ≠ arrTK → a ≠ arrTV → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regP → r ≠ regPLim → r ≠ regW → r ≠ regK → r ≠ regKLim → r ≠ regLo →
      r ≠ regMid → r ≠ regHi → r ≠ regI → r ≠ regJ → r ≠ regTake → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ s₀.regs regPasses * (120 * len + 80) + 20 := by
  have hsub : List.Nodup [regLen, regW, regK, regKLim, regLo, regMid, regHi, regI, regJ, regTake]
      := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg ⊢
    tauto
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hreg
  obtain ⟨⟨hLenP0, hLenP, hLenPL, hLenW, hLenK, hLenKL, hLenLo, hLenMid, hLenHi, hLenI, hLenJ,
      hLenT⟩,
    ⟨hPaP, hPaPL, hPaW, hPaK, hPaKL, hPaLo, hPaMid, hPaHi, hPaI, hPaJ, hPaT⟩,
    ⟨hPPL, hPW, hPK, hPKL, hPLo, hPMid, hPHi, hPI, hPJ, hPT⟩,
    ⟨hPLW, hPLK, hPLKL, hPLLo, hPLMid, hPLHi, hPLI, hPLJ, hPLT⟩,
    ⟨hWK, hWKL, hWLo, hWMid, hWHi, hWI, hWJ, hWT⟩, _⟩ := hreg
  set len := s₀.regs regLen
  set passes := s₀.regs regPasses
  set s1 := s₀.setReg regW 1
  let stepBody : RAMStmt := ramSeq
    [ mergePassProg arrK arrV arrTK arrTV regLen regW regK regKLim regLo regMid regHi regI regJ
        regTake,
      .assign regW (.mul (.const 2) (.reg regW)) ]
  let Inv (p : ℕ) (u : RAMState) : Prop :=
    u.regs regW = 2 ^ p ∧
    (∀ b i j, b * 2 ^ p ≤ i → i ≤ j → j < min ((b + 1) * 2 ^ p) len →
      u.arrs arrK i ≤ u.arrs arrK j) ∧
    PairSetEq (u.arrs arrK) (u.arrs arrV) (s₀.arrs arrK) (s₀.arrs arrV) len ∧
    (∀ a, a ≠ arrK → a ≠ arrV → a ≠ arrTK → a ≠ arrTV → u.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regP → r ≠ regPLim → r ≠ regW → r ≠ regK → r ≠ regKLim → r ≠ regLo →
      r ≠ regMid → r ≠ regHi → r ≠ regI → r ≠ regJ → r ≠ regTake → u.regs r = s₀.regs r)
  have hLoop := forUpProg_spec hPPL (.reg regPasses) stepBody s1 Inv (120 * len + 70)
    ⟨by simp [s1, hPW.symm, hPLW.symm],
     fun b i j h1 h2 h3 => by
       have heq : i = j := by simp at h1 h3; omega
       subst heq; exact le_rfl,
     fun _ _ => by simp [s1],
     fun _ _ _ _ _ => by simp [s1],
     fun r h1 h2 h3 _ _ _ _ _ _ _ _ => by
       simp only [RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h2, s1,
         RAMState.setReg_regs_ne _ h3]⟩
    (fun p u _ hP hPL ⟨huW, hBlk, hSet, hArr, hReg⟩ => by
      have huLen : u.regs regLen = len :=
        hReg regLen hLenP hLenPL hLenW hLenK hLenKL hLenLo hLenMid hLenHi hLenI hLenJ hLenT
      have hwpos : 1 ≤ u.regs regW := by rw [huW]; exact Nat.one_le_two_pow
      have hpass := mergePassProg_spec harr hsub u hwpos (by rw [huW, huLen]; exact hBlk)
      set mRes := (mergePassProg arrK arrV arrTK arrTV regLen regW regK regKLim regLo regMid regHi
        regI regJ regTake).execPure u
      have hmW : mRes.1.regs regW = 2 ^ p :=
        (hpass.2.2.2.1 regW hWK hWKL hWLo hWMid hWHi hWI hWJ hWT).trans huW
      have hmP : mRes.1.regs regP = p :=
        (hpass.2.2.2.1 regP hPK hPKL hPLo hPMid hPHi hPI hPJ hPT).trans hP
      have hmPL : mRes.1.regs regPLim = RAMExpr.eval s1 (.reg regPasses) :=
        (hpass.2.2.2.1 regPLim hPLK hPLKL hPLLo hPLMid hPLHi hPLI hPLJ hPLT).trans hPL
      have hstep_eq : stepBody.execPure u = (mRes.1.setReg regW (2 * 2 ^ p), mRes.2 + 4) := by
        simp only [stepBody, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
          RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_mul,
          RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_mul, hmW, mRes]
      rw [hstep_eq]; dsimp only
      refine ⟨by simp [hPW, hmP], by simp [hPLW, hmPL],
        ⟨by simp only [RAMState.setReg_regs_ne _ hPW.symm, RAMState.setReg_regs_same]; ring,
         fun b i j h1 h2 h3 => by
           simp only [RAMState.setReg_arrs]
           have h2p : 2 ^ (p + 1) = 2 * u.regs regW := by rw [huW]; ring
           rw [h2p] at h1 h3
           exact hpass.1 b i j h1 h2 (by rw [huLen]; exact h3),
         fun x y => by
           simp only [RAMState.setReg_arrs]
           have h1 := hpass.2.1 x y; rw [huLen] at h1
           exact h1.trans (hSet x y),
         fun a ha1 ha2 ha3 ha4 => by
           simp only [RAMState.setReg_arrs]
           exact (hpass.2.2.1 a ha1 ha2 ha3 ha4).trans (hArr a ha1 ha2 ha3 ha4),
         fun r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
           simp only [RAMState.setReg_regs_ne _ h1, RAMState.setReg_regs_ne _ h3]
           exact (hpass.2.2.2.1 r h4 h5 h6 h7 h8 h9 h10 h11).trans
             (hReg r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)⟩,
        by have hc := hpass.2.2.2.2; rw [huLen] at hc; omega⟩)
  have hs1_p : RAMExpr.eval s1 (.reg regPasses) = passes := by
    simp only [RAMExpr.eval_reg, s1, RAMState.setReg_regs_ne _ hPaW, passes]
  have hfin : Inv passes ((forUpProg regP regPLim (.reg regPasses) stepBody).execPure s1).1 := by
    simpa [hs1_p] using hLoop.2.2.1
  have hcost : ((forUpProg regP regPLim (.reg regPasses) stepBody).execPure s1).2 ≤
      1 + 6 + passes * (120 * len + 70 + 7) := by
    simpa [hs1_p] using hLoop.2.2.2
  simp only [mergeSortProg, ramSeq_cons_cons, ramSeq_singleton, RAMStmt.execPure_assign,
    RAMStmt.execPure_seq, RAMExpr.eval_const, RAMExpr.cost_const]
  change let res := (((forUpProg regP regPLim (.reg regPasses) stepBody).execPure s1).1,
      2 + ((forUpProg regP regPLim (.reg regPasses) stepBody).execPure s1).2)
    (∀ i j, i ≤ j → j < len → res.1.arrs arrK i ≤ res.1.arrs arrK j) ∧
    PairSetEq (res.1.arrs arrK) (res.1.arrs arrV) (s₀.arrs arrK) (s₀.arrs arrV) len ∧
    (∀ a, a ≠ arrK → a ≠ arrV → a ≠ arrTK → a ≠ arrTV → res.1.arrs a = s₀.arrs a) ∧
    (∀ r, r ≠ regP → r ≠ regPLim → r ≠ regW → r ≠ regK → r ≠ regKLim → r ≠ regLo →
      r ≠ regMid → r ≠ regHi → r ≠ regI → r ≠ regJ → r ≠ regTake → res.1.regs r = s₀.regs r) ∧
    res.2 ≤ passes * (120 * len + 80) + 20
  dsimp only
  refine ⟨fun i j hij hj => hfin.2.1 0 i j (by simp) hij (by simp [Nat.min_eq_right hpow, hj]),
    hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2, ?_⟩
  have hmul : passes * (120 * len + 70 + 7) ≤ passes * (120 * len + 80) :=
    Nat.mul_le_mul_left passes (by omega)
  omega

end Papers.arxiv_2606_23162
