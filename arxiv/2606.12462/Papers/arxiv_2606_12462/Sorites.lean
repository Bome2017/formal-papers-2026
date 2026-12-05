module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Chaitin and of the surprise incompleteness Theorem", arXiv:2606.12462,
   https://arxiv.org/abs/2606.12462. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12462.Chaitin

/-!
# The Sorites / Surprise Examination Descent and Gödel's Second Incompleteness Theorem

This module formalizes Sections 4, 6, and 8 of `arXiv:2606.12462`:
- The big day-conjunction combinator `dayConjFrom r p` (`K_r ∈ Fun_1`, representing
  `⋀_{d = r}^{NStar} defComb (p d) (x₀, d) = O`).
- The constructive stage predicate `Stage r` (`S(r)`): for every short-program assignment
  `p : Nat → Nat` with `p d < NStar` for `r ≤ d ≤ NStar`, `T ⊢ ¬ (dayConjFrom r p · x₀ = O)`.
- Hypothesis-free base case `stage_zero : Stage 0` via the finite pigeonhole principle.
- Six-step inductive block `stage_step : Deriv conFormula → r ≤ NStar → Stage r → Stage (r + 1)`
  realizing Steps 1–6 of Section 8.2 (run-monotonicity + bounded folding, Theorem 13, Carneiro-
  lifted encoded modus ponens, Theorem 12 `Σ₁`-completeness, internalised Chaitin `(C)`, and a
  single use of `\Con_T`).
- External recursion `stage_all`, final clash, constructive proof-transformer
  `second_incompleteness_deriv : Deriv conFormula → Deriv falseFormula`, headline theorem
  `second_incompleteness : Thm conFormula → Thm falseFormula`, and `not_thm_con : ¬ Thm conFormula`.
-/

namespace Papers.arxiv_2606_12462

public section

/-! ### Section 1: Day-Conjunction Combinator `K_r`, Elimination, and Run-Monotonicity -/

private theorem eval_numeral_subst (n v : Nat) (u : Term) :
    (numeral n).subst v u = numeral n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Term.succ ih

private theorem numeral_onlyVar0 (n : Nat) : (numeral n).onlyVar0 = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Big conjunction combinator over `k` consecutive days `[r, r + k)`:
`dayConjRangeComb r k p · x₀ = O` iff for every `d ∈ [r, r + k)`, `defComb (p d) ⟨x₀, d⟩ = O`. -/
public def dayConjRangeComb : (r k : Nat) → (Nat → Nat) → Fun
  | _, 0, _ => .zero
  | r, k + 1, p =>
      .comp andComb (.pair
        (.comp (defComb (p r)) (.pair idComb (constBinComb r)))
        (dayConjRangeComb (r + 1) k p))

/-- Day-conjunction combinator `K_{r-1}` over the remaining days `[r, NStar]`
(`arXiv:2606.12462`, Section 8.2): empty (`.zero`) when `r = NStar + 1`. -/
public def dayConjFrom (r : Nat) (p : Nat → Nat) : Fun :=
  dayConjRangeComb r (NStar + 1 - r) p

private theorem dayConjRangeComb_congr :
    ∀ (k r : Nat) (p q : Nat → Nat),
      (∀ d, r ≤ d → d < r + k → p d = q d) →
      dayConjRangeComb r k p = dayConjRangeComb r k q
  | 0, _, _, _, _ => rfl
  | k + 1, r, p, q, h => by
    simp only [dayConjRangeComb]
    have h0 : p r = q r := h r (Nat.le_refl r) (by omega)
    have hRest : dayConjRangeComb (r + 1) k p = dayConjRangeComb (r + 1) k q :=
      dayConjRangeComb_congr k (r + 1) p q (fun d hlo hhi ↦ h d (by omega) (by omega))
    rw [h0, hRest]

private theorem dayConjFrom_eq_cons {r : Nat} (hr : r ≤ NStar) (p : Nat → Nat) :
    dayConjFrom r p =
      .comp andComb (.pair
        (.comp (defComb (p r)) (.pair idComb (constBinComb r)))
        (dayConjFrom (r + 1) p)) := by
  simp only [dayConjFrom]
  have hsub : NStar + 1 - r = (NStar + 1 - (r + 1)) + 1 := by omega
  rw [hsub]; rfl

private theorem dayConjFrom_top (p : Nat → Nat) :
    dayConjFrom (NStar + 1) p = .zero := by
  simp only [dayConjFrom, Nat.sub_self, dayConjRangeComb]

private theorem dayConjFrom_congr {r : Nat} {p q : Nat → Nat}
    (h : ∀ d, r ≤ d → d ≤ NStar → p d = q d) :
    dayConjFrom r p = dayConjFrom r q :=
  dayConjRangeComb_congr (NStar + 1 - r) r p q (fun d hlo hhi ↦ h d hlo (by omega))

private def dDefDayUnfold (q r : Nat) (x : Term) :
    Deriv (.eq (.app (.comp (defComb q) (.pair idComb (constBinComb r))) x)
      (.app eq0Comb (.pair (.app evalUComb (.pair (numeral q) x)) (.succ (numeral r))))) :=
  dEqTrans3
    (.axComp (defComb q) (.pair idComb (constBinComb r)) x)
    (dCongApp (defComb q) (dEqTrans (.axPair idComb (constBinComb r) x)
      (dCongPair (dIdComb x) (dConstBinComb r x))))
    (dDefUnfold q x (numeral r))

private def dDayConjStepUnfold (r k : Nat) (p : Nat → Nat) (x : Term) :
    Deriv (.eq (.app (dayConjRangeComb r (k + 1) p) x)
      (.app andComb (.pair
        (.app (.comp (defComb (p r)) (.pair idComb (constBinComb r))) x)
        (.app (dayConjRangeComb (r + 1) k p) x)))) :=
  dEqTrans (.axComp andComb _ x) (dCongApp andComb (.axPair _ _ x))

/-- Extracting a single day-conjunct inside `T`:
if `dayConjRangeComb r k p · x = O` and `r ≤ d < r + k`, then
`evalUComb ⟨k_{p d}, x⟩ = s k_d`. -/
public def dDayConjElim : (k r : Nat) → (p : Nat → Nat) → {d : Nat} →
    r ≤ d → d < r + k → (x : Term) →
    Deriv (.imp (.eq (.app (dayConjRangeComb r k p) x) .zero)
      (.eq (.app evalUComb (.pair (numeral (p d)) x)) (.succ (numeral d))))
  | 0, r, _, d, hlo, hhi, _ => absurd hhi (by omega)
  | k + 1, r, p, d, hlo, hhi, x => by
    by_cases hdr : d = r
    · subst hdr
      let Γ : List Formula := [.eq (.app (dayConjRangeComb d (k + 1) p) x) .zero]
      have hAnd0 : DerivCtx Γ (.eq (.app andComb (.pair
          (.app (.comp (defComb (p d)) (.pair idComb (constBinComb d))) x)
          (.app (dayConjRangeComb (d + 1) k p) x))) .zero) :=
        DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dDayConjStepUnfold d k p x))) .hyp0
      have hDef0 : DerivCtx Γ (.eq (.app eq0Comb
          (.pair (.app evalUComb (.pair (numeral (p d)) x)) (.succ (numeral d)))) .zero) :=
        DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dDefDayUnfold (p d) d x)))
          (.mp (.ofDeriv (dAndLeft _ _)) hAnd0)
      exact (DerivCtx.mp (.ofDeriv (dEq0False _ _)) hDef0).deduct.toDeriv
    · have hRest := dDayConjElim k (r + 1) p (d := d) (by omega) (by omega) x
      let Γ : List Formula := [.eq (.app (dayConjRangeComb r (k + 1) p) x) .zero]
      have hAnd0 : DerivCtx Γ (.eq (.app andComb (.pair
          (.app (.comp (defComb (p r)) (.pair idComb (constBinComb r))) x)
          (.app (dayConjRangeComb (r + 1) k p) x))) .zero) :=
        DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dDayConjStepUnfold r k p x))) .hyp0
      exact (DerivCtx.mp (.ofDeriv hRest) (.mp (.ofDeriv (dAndRight _ _)) hAnd0)).deduct.toDeriv

/-- Run-monotonicity of the big day-conjunction in `T`:
if `l ≤ m` and `dayConjRangeComb r k p · l = O`, then `dayConjRangeComb r k p · m = O`. -/
public def dDayConjMono : (k r : Nat) → (p : Nat → Nat) → (l m : Term) →
    Deriv (.imp (.eq (.app subComb (.pair l m)) .zero)
      (.imp (.eq (.app (dayConjRangeComb r k p) l) .zero)
        (.eq (.app (dayConjRangeComb r k p) m) .zero)))
  | 0, _, _, _, m =>
    (DerivCtx.ofDeriv (.axZero m)).deduct.deduct.toDeriv
  | k + 1, r, p, l, m => by
    have hIH := dDayConjMono k (r + 1) p l m
    let Γ : List Formula :=
      [.eq (.app (dayConjRangeComb r (k + 1) p) l) .zero,
       .eq (.app subComb (.pair l m)) .zero]
    have hAnd0 : DerivCtx Γ (.eq (.app andComb (.pair
        (.app (.comp (defComb (p r)) (.pair idComb (constBinComb r))) l)
        (.app (dayConjRangeComb (r + 1) k p) l))) .zero) :=
      DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dDayConjStepUnfold r k p l))) .hyp0
    have hHeadL : DerivCtx Γ (.eq (.app evalUComb (.pair (numeral (p r)) l)) (.succ (numeral r))) :=
      .mp (.ofDeriv (dEq0False _ _))
        (DerivCtx.eqTrans (DerivCtx.eqSymm (.ofDeriv (dDefDayUnfold (p r) r l)))
          (.mp (.ofDeriv (dAndLeft _ _)) hAnd0))
    have hHeadNe : DerivCtx Γ (.neg (.eq (.app evalUComb (.pair (numeral (p r)) l)) .zero)) :=
      DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm hHeadL.shift) .hyp0) (.succNeZero _)
    have hHeadM : DerivCtx Γ (.eq (.app evalUComb (.pair (numeral (p r)) m)) (.succ (numeral r))) :=
      DerivCtx.eqTrans (.mp (.mp (.ofDeriv (dEvalUMono (numeral (p r)) l m)) hHeadNe) .hyp1) hHeadL
    have hDefM : DerivCtx Γ (.eq (.app (.comp (defComb (p r)) (.pair idComb (constBinComb r))) m)
        .zero) :=
      DerivCtx.eqTrans (.ofDeriv (dDefDayUnfold (p r) r m)) (.mp (.ofDeriv (dEq0True _ _)) hHeadM)
    have hTailM : DerivCtx Γ (.eq (.app (dayConjRangeComb (r + 1) k p) m) .zero) :=
      .mp (.mp (.ofDeriv hIH) .hyp1) (.mp (.ofDeriv (dAndRight _ _)) hAnd0)
    exact (DerivCtx.eqTrans (.ofDeriv (dDayConjStepUnfold r k p m))
      (.mp (.mp (.ofDeriv (dAndIntro _ _)) hDefM) hTailM)).deduct.deduct.toDeriv

/-! ### Section 2: Stage Predicate `S(r)` and Hypothesis-Free Base Case `S(0)` -/

/-- Constructive stage `S(r)` of the sorites descent (`arXiv:2606.12462`, Section 8.2):
for every assignment of short programs `p d < NStar` to days `d ∈ [r, NStar]`,
`T` derives `¬ (dayConjFrom r p · x₀ = O)`. -/
@[expose]
public def Stage (r : Nat) : Type :=
  (p : Nat → Nat) → (∀ d, r ≤ d → d ≤ NStar → p d < NStar) →
    Deriv (.neg (.eq (.app (dayConjFrom r p) (.var 0)) .zero))

/-- Propositional stage judgement `S(r)` (`arXiv:2606.12462`, Section 8.2). -/
@[expose]
public def StageProp (r : Nat) : Prop :=
  ∀ p : Nat → Nat, (∀ d, r ≤ d → d ≤ NStar → p d < NStar) →
    Thm (.neg (.eq (.app (dayConjFrom r p) (.var 0)) .zero))

private def findCollisionScan (N : Nat) (f : Nat → Nat) : (k : Nat) → k ≤ N + 1 →
    Option { i : Nat // i ≤ N ∧ f i = f (N + 1) }
  | 0, _ => none
  | k + 1, hk =>
    if heq : f k = f (N + 1) then some ⟨k, by omega, heq⟩
    else findCollisionScan N f k (by omega)

private theorem findCollisionScan_none (N : Nat) (f : Nat → Nat) :
    ∀ (k : Nat) (hk : k ≤ N + 1), findCollisionScan N f k hk = none →
      ∀ i, i < k → f i ≠ f (N + 1)
  | 0, _, _, _, hi => absurd hi (by omega)
  | k + 1, hk, hs, i, hi => by
    simp only [findCollisionScan] at hs
    by_cases hfk : f k = f (N + 1)
    · simp only [hfk, ↓reduceDIte] at hs; cases hs
    · simp only [hfk, ↓reduceDIte] at hs
      by_cases hik : i = k
      · subst hik; exact hfk
      · exact findCollisionScan_none N f k (by omega) hs i (by omega)

private def findCollision : (N : Nat) → (f : Nat → Nat) → (∀ d, d ≤ N → f d < N) →
    { p : Nat × Nat // p.1 ≤ N ∧ p.2 ≤ N ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2 }
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (by omega)
  | N + 1, f, hf =>
    match hScan : findCollisionScan N f (N + 1) (Nat.le_refl _) with
    | some ⟨i, hi, heq⟩ => ⟨(i, N + 1), Nat.le_succ_of_le hi, Nat.le_refl _, by omega, heq⟩
    | none =>
      have hne : ∀ i, i ≤ N → f i ≠ f (N + 1) :=
        fun i hi ↦ findCollisionScan_none N f (N + 1) (Nat.le_refl _) hScan i (by omega)
      let g : Nat → Nat := fun d ↦ if f d < f (N + 1) then f d else f d - 1
      have hg : ∀ d, d ≤ N → g d < N := by
        intro d hd
        have hfd := hf d (Nat.le_succ_of_le hd)
        have hfn := hf (N + 1) (Nat.le_refl _)
        have hne_d := hne d hd
        simp only [g]; split <;> omega
      let ⟨⟨i, j⟩, hi, hj, hij, hge⟩ := findCollision N g hg
      have hne_i := hne i hi
      have hne_j := hne j hj
      have hfeq : f i = f j := by
        simp only [g] at hge
        split at hge <;> split at hge <;> omega
      ⟨(i, j), Nat.le_succ_of_le hi, Nat.le_succ_of_le hj, hij, hfeq⟩

/-- Base case `S(0)` (`arXiv:2606.12462`, Section 4 & Section 8.2 Base case):
hypothesis-free (uses NO consistency premise!) via the finite pigeonhole principle on
`NStar + 1` days and `NStar` short programs. -/
public def stage_zero : Stage 0 := fun p hp ↦ by
  let ⟨⟨i, j⟩, hi, hj, hij, hpeq⟩ := findCollision NStar p (fun d hd ↦ hp d (Nat.zero_le d) hd)
  let Γ : List Formula := [.eq (.app (dayConjFrom 0 p) (.var 0)) .zero]
  have hEi : DerivCtx Γ (.eq (.app evalUComb (.pair (numeral (p i)) (.var 0))) (.succ (numeral i)))
    :=
    .mp (.ofDeriv (dDayConjElim (NStar + 1 - 0) 0 p (d := i) (Nat.zero_le i) (by omega) (.var 0)))
      .hyp0
  have hEj : DerivCtx Γ (.eq (.app evalUComb (.pair (numeral (p i)) (.var 0))) (.succ (numeral j)))
    := by
    rw [hpeq]
    exact .mp (.ofDeriv (dDayConjElim (NStar + 1 - 0) 0 p (d := j) (Nat.zero_le j) (by omega)
      (.var 0))) .hyp0
  have hSuccEq : DerivCtx Γ (.eq (.succ (numeral i)) (.succ (numeral j))) :=
    DerivCtx.eqTrans (DerivCtx.eqSymm hEi) hEj
  have hNumEq : DerivCtx Γ (.eq (numeral i) (numeral j)) :=
    .mp (.ofDeriv (.axSuccInj (numeral i) (numeral j))) hSuccEq
  exact (DerivCtx.negIntro hNumEq (.ofDeriv (dNumeralNe hij))).toDeriv

/-! ### Section 3: The Six-Step Inductive Block `S(r) → S(r + 1)` -/

private def dLeAddLeft0 (a b : Term) :
    Deriv (.eq (.app subComb (.pair a (.app addComb (.pair a b)))) .zero) := by
  let bV := Term.var 0
  let aV := Term.var 1
  let Q : Formula := .eq (.app subComb (.pair aV (.app addComb (.pair aV bV)))) .zero
  have hInd : Deriv Q := by
    refine dInd 0 ?_ ?_
    · exact dEqTrans (dCongApp subComb (dCongPair (.axRefl aV) (dAddZero aV))) (dSubSelf aV)
    · exact DerivCtx.eqTrans
        (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl aV) (.ofDeriv (dAddSucc aV bV))))
        (.mp (.ofDeriv (dLeSuccRight aV _)) .hyp0)
  exact hInd.subst2 b a

private def dLeAddRight0 (a b : Term) :
    Deriv (.eq (.app subComb (.pair b (.app addComb (.pair a b)))) .zero) := by
  let bV := Term.var 0
  let aV := Term.var 1
  let Q : Formula := .eq (.app subComb (.pair bV (.app addComb (.pair aV bV)))) .zero
  have hInd : Deriv Q := by
    refine dInd 0 ?_ ?_
    · exact dZeroSub _
    · exact DerivCtx.eqTrans3
        (DerivCtx.congApp subComb (DerivCtx.congPair (.eqRefl _) (.ofDeriv (dAddSucc aV bV))))
        (.ofDeriv (dSuccSubSucc bV _)) .hyp0
  exact hInd.subst2 b a

private def dCodeTermWithSubstNumeral (u : Term) : (n : Nat) →
    Deriv (.eq (codeTermWithSubst (numeral n) 0 u) (numeral (codeTerm (numeral n))))
  | 0 => by
    simp only [numeral_zero, codeTermWithSubst_zero, codeTerm_zero]
    exact dTagTermNumeral 0 0
  | n + 1 => by
    simp only [numeral_succ, codeTermWithSubst_succ, codeTerm_succ]
    exact dEqTrans (dCongSucc (dCongPair (.axRefl _) (dCodeTermWithSubstNumeral u n)))
      (dTagTermNumeral 2 _)

private def dCodeFormWithSubstKolmGt (L r : Nat) (u : Term) :
    Deriv (.eq (codeFormWithSubst (kolmGtFormula L r) 0 u)
      (numeral (codeFormula (kolmGtFormula L r)))) := by
  rw [codeFormWithSubst_kolmGtFormula, codeFormula_kolmGtFormula]
  have hL := dCodeTermWithSubstNumeral u L
  have hR := dCodeTermWithSubstNumeral u r
  have hP1 : Deriv (.eq (codeTermPairTerm (codeTermWithSubst (numeral L) 0 u)
      (codeTermWithSubst (numeral r) 0 u))
      (numeral (codeTerm (.pair (numeral L) (numeral r))))) := by
    rw [codeTerm_pair]
    exact dEqTrans3 (dCongSucc (dCongPair (.axRefl _) (dCongPair hL hR)))
      (dCongSucc (dCongPair (.axRefl _) (dPairNumeral _ _))) (dTagTermNumeral 3 _)
  have hVar1 : Deriv (.eq (codeTermVarTerm (numeral 1)) (numeral (codeTerm (.var 1)))) := by
    rw [codeTerm_var]; exact dTagTermNumeral 1 1
  have hP2 : Deriv (.eq (codeTermPairTerm
      (codeTermPairTerm (codeTermWithSubst (numeral L) 0 u) (codeTermWithSubst (numeral r) 0 u))
      (codeTermVarTerm (numeral 1)))
      (numeral (codeTerm (.pair (.pair (numeral L) (numeral r)) (.var 1))))) := by
    rw [codeTerm_pair]
    exact dEqTrans3 (dCongSucc (dCongPair (.axRefl _) (dCongPair hP1 hVar1)))
      (dCongSucc (dCongPair (.axRefl _) (dPairNumeral _ _))) (dTagTermNumeral 3 _)
  have hApp : Deriv (.eq (codeTermAppTerm (numeral (codeFun ckUnivComb))
      (codeTermPairTerm (codeTermPairTerm (codeTermWithSubst (numeral L) 0 u)
        (codeTermWithSubst (numeral r) 0 u)) (codeTermVarTerm (numeral 1))))
      (numeral (codeTerm (.app ckUnivComb (.pair (.pair (numeral L) (numeral r)) (.var 1)))))) := by
    rw [codeTerm_app]
    exact dEqTrans3 (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl _) hP2)))
      (dCongSucc (dCongPair (.axRefl _) (dPairNumeral _ _))) (dTagTermNumeral 4 _)
  have hZ : Deriv (.eq codeTermZeroTerm (numeral (codeTerm .zero))) := by
    rw [codeTerm_zero]; exact dTagTermNumeral 0 0
  have hEq : Deriv (.eq (codeFormEqTerm
      (codeTermAppTerm (numeral (codeFun ckUnivComb))
        (codeTermPairTerm (codeTermPairTerm (codeTermWithSubst (numeral L) 0 u)
          (codeTermWithSubst (numeral r) 0 u)) (codeTermVarTerm (numeral 1))))
      codeTermZeroTerm)
      (numeral (codeFormula (.eq (.app ckUnivComb (.pair (.pair (numeral L) (numeral r)) (.var 1)))
        .zero)))) := by
    rw [codeFormula_eq]
    exact dEqTrans3 (dCongSucc (dCongPair (.axRefl _) (dCongPair hApp hZ)))
      (dCongSucc (dCongPair (.axRefl _) (dPairNumeral _ _))) (dTagTermNumeral 2 _)
  exact dEqTrans (dCongSucc (dCongPair (.axRefl _) hEq)) (dTagTermNumeral 3 _)

/-- Step 1 of the six-step sorites block (`arXiv:2606.12462`, Section 8.2 Step 1):
from `S(r)`, align the fuels `x₀, x₁` by run-monotonicity and fold over `{q < NStar}` to obtain
`T ⊢ (K_r(x₀) = O) ⊃ (K(r) > LStar)`. -/
public def stage_step1 {r : Nat} (hr : r ≤ NStar) (hSr : Stage r)
    (p : Nat → Nat) (hp : ∀ d, r + 1 ≤ d → d ≤ NStar → p d < NStar) :
    Deriv (.imp (.eq (.app (dayConjFrom (r + 1) p) (.var 0)) .zero) (kolmGtFormula LStar r)) := by
  let Kr := dayConjFrom (r + 1) p
  refine foldCKUniv (.eq (.app Kr (.var 0)) .zero) LStar r (fun q hq ↦ ?_)
  let p' : Nat → Nat := fun d ↦ if d = r then q else p d
  have hp' : ∀ d, r ≤ d → d ≤ NStar → p' d < NStar := by
    intro d hlo hhi
    simp only [p']
    by_cases hdr : d = r
    · simp only [hdr, ↓reduceIte]; exact hq
    · simp only [hdr, ↓reduceIte]; exact hp d (by omega) hhi
  have hSrp' : Deriv (.neg (.eq (.app (dayConjFrom r p') (.var 0)) .zero)) := hSr p' hp'
  have hTailEq : dayConjFrom (r + 1) p' = Kr :=
    dayConjFrom_congr (fun d hlo _ ↦ by
      have hne : d ≠ r := by omega
      simp only [p', hne, ↓reduceIte])
  have hConsEq : dayConjFrom r p' =
      .comp andComb (.pair (.comp (defComb q) (.pair idComb (constBinComb r))) Kr) := by
    rw [dayConjFrom_eq_cons hr p', hTailEq]
    simp only [p', ↓reduceIte]
  let M : Term := .app addComb (.pair (.var 0) (.var 1))
  let Γ : List Formula :=
    [.eq (.app evalUComb (.pair (numeral q) (.var 1))) (.succ (numeral r)),
     .eq (.app Kr (.var 0)) .zero]
  have hKrM : DerivCtx Γ (.eq (.app Kr M) .zero) :=
    .mp (.mp (.ofDeriv (dDayConjMono (NStar + 1 - (r + 1)) (r + 1) p (.var 0) M))
      (.ofDeriv (dLeAddLeft0 (.var 0) (.var 1)))) .hyp1
  have hQNe : DerivCtx Γ (.neg (.eq (.app evalUComb (.pair (numeral q) (.var 1))) .zero)) :=
    DerivCtx.negIntro (DerivCtx.eqTrans (DerivCtx.eqSymm .hyp1) .hyp0) (.succNeZero _)
  have hEvalM : DerivCtx Γ (.eq (.app evalUComb (.pair (numeral q) M)) (.succ (numeral r))) :=
    DerivCtx.eqTrans (.mp (.mp (.ofDeriv (dEvalUMono (numeral q) (.var 1) M)) hQNe)
      (.ofDeriv (dLeAddRight0 (.var 0) (.var 1)))) .hyp0
  have hDefM : DerivCtx Γ (.eq (.app (.comp (defComb q) (.pair idComb (constBinComb r))) M) .zero)
    :=
    DerivCtx.eqTrans (.ofDeriv (dDefDayUnfold q r M)) (.mp (.ofDeriv (dEq0True _ _)) hEvalM)
  have hFullM : DerivCtx Γ (.eq (.app (dayConjFrom r p') M) .zero) := by
    rw [hConsEq]
    exact DerivCtx.eqTrans
      (.ofDeriv (dEqTrans (.axComp andComb _ M) (dCongApp andComb (.axPair _ _ M))))
      (.mp (.mp (.ofDeriv (dAndIntro _ _)) hDefM) hKrM)
  have hNotM : Deriv (.neg (.eq (.app (dayConjFrom r p') M) .zero)) := hSrp'.subst 0 M
  exact (DerivCtx.negIntro hFullM (.ofDeriv hNotM)).deduct.toDeriv

/-- The six-step inductive block `S(r) → S(r + 1)` (`arXiv:2606.12462`, Section 8.2 Steps 1–6):
consumes `hCon : Deriv conFormula` exactly once per grain removal. -/
public def stage_step (hCon : Deriv conFormula) {r : Nat} (hr : r ≤ NStar)
    (hSr : Stage r) : Stage (r + 1) := fun p hp ↦ by
  let Kr := dayConjFrom (r + 1) p
  -- Step 1: `T ⊢ (K_r(x₀) = O) ⊃ (K(r) > LStar)`
  let hStep1 := stage_step1 hr hSr p hp
  -- Step 2 (Theorem 13): `T ⊢ thComb (f · x₀) = code (K_r(num x₀) = O ⊃ K(r) > LStar)`
  let fComb := substNumProofComb hStep1 0
  let cAnt := codeFormEqTerm (codeTermAppTerm (numeral (codeFun Kr)) (.app numComb (.var 0)))
    codeTermZeroTerm
  let cKolm := numeral (codeFormula (kolmGtFormula LStar r))
  have hStep2 : Deriv (.eq (.app thComb (.app fComb (.var 0))) (codeFormImpTerm cAnt cKolm)) :=
    dEqTrans (dTheorem13 hStep1 0 (.var 0))
      (dCongSucc (dCongPair (.axRefl _) (dCongPair (.axRefl cAnt)
        (dCodeFormWithSubstKolmGt LStar r (.app numComb (.var 0))))))
  -- Step 3 (Carneiro-lifted internal MP) & Step 4 (Theorem 12 `Σ₁`-completeness for `K_r`)
  let wTerm := Term.app mkMPComb (.pair (.pair (.app (derivBuilder Kr) (.var 0))
    (.app fComb (.var 0))) (.pair cAnt cKolm))
  have hWOnly : wTerm.onlyVar0 = true := by
    simp only [wTerm, cAnt, cKolm, codeFormEqTerm_onlyVar0, codeTermAppTerm_onlyVar0,
      codeTermZeroTerm_onlyVar0, Term.onlyVar0_var, Term.onlyVar0_pair, Term.onlyVar0_app,
        numeral_onlyVar0]; rfl
  let wComb : Fun := abstract wTerm
  have hWAbs : Deriv (.eq (.app wComb (.var 0)) wTerm) := by
    have h := dAbstract wTerm hWOnly (.var 0)
    simpa only [wComb, wTerm, cAnt, cKolm, codeFormEqTerm_subst, codeTermAppTerm_subst,
      codeTermZeroTerm_subst, tagTerm_subst, Term.subst_zero, Term.subst_var, Term.subst_succ,
        Term.subst_pair, Term.subst_app, ↓reduceIte, eval_numeral_subst] using h
  let Γ : List Formula := [.eq (.app Kr (.var 0)) .zero]
  have hStep4 : DerivCtx Γ (.eq (.app thComb (.app (derivBuilder Kr) (.var 0))) cAnt) :=
    .mp (.ofDeriv (dSigma1Complete Kr (.var 0))) .hyp0
  have hStep3 : DerivCtx Γ (.eq (.app thComb (.app wComb (.var 0))) cKolm) :=
    DerivCtx.eqTrans (DerivCtx.congApp thComb (.ofDeriv hWAbs))
      (.mp (.mp (.mp (.ofDeriv (dThMkMP (.app (derivBuilder Kr) (.var 0)) (.app fComb (.var 0))
        cAnt cKolm)) (.succNeZero _)) hStep4) (.ofDeriv hStep2))
  -- Step 5 (Internalised Chaitin Theorem `(C)`)
  let hComb : Fun := .comp GComb wComb
  have hStep5 : DerivCtx Γ (.eq (.app thComb (.app hComb (.var 0)))
      (numeral (codeFormula falseFormula))) :=
    DerivCtx.eqTrans (DerivCtx.congApp thComb (.ofDeriv (.axComp GComb wComb (.var 0))))
      (.mp (.ofDeriv (chaitin_internal_numeral r (.app wComb (.var 0)))) hStep3)
  -- Step 6 (Single use of `\Con_T` + contraposition)
  have hConInst : Deriv (.neg (.eq (.app thComb (.app hComb (.var 0)))
      (numeral (codeFormula falseFormula)))) := by
    have h := hCon.subst 0 (.app hComb (.var 0))
    simpa only [conFormula_subst] using h
  exact (DerivCtx.negIntro hStep5 (.ofDeriv hConInst)).toDeriv

/-! ### Section 4: External Recursion, Final Clash, and Second Incompleteness Theorem -/

/-- External recursion climbing `S(0) → S(1) → … → S(r)` for all `r ≤ NStar + 1`
(`arXiv:2606.12462`, Section 4 & Section 8.2 Final clash). -/
public def stage_all (hCon : Deriv conFormula) : (r : Nat) → r ≤ NStar + 1 → Stage r
  | 0, _ => stage_zero
  | r + 1, hr => stage_step hCon (by omega) (stage_all hCon r (by omega))

/-- Constructive proof-transformer realizing Gödel's Second Incompleteness Theorem
(`arXiv:2606.12462`, Section 6): transforms any `T`-derivation of `\Con_T` into a `T`-derivation
of `O = s O` via the sorites descent `S(0) → … → S(NStar + 1)`. -/
public def second_incompleteness_deriv (hCon : Deriv conFormula) : Deriv falseFormula := by
  have hTop : Deriv (.neg (.eq (.app (dayConjFrom (NStar + 1) (fun _ ↦ 0)) (.var 0)) .zero)) :=
    stage_all hCon (NStar + 1) (Nat.le_refl _) (fun _ ↦ 0) (fun _ hlo hhi ↦ absurd hlo (by omega))
  rw [dayConjFrom_top] at hTop
  exact (DerivCtx.exFalso falseFormula (.ofDeriv hTop) (.ofDeriv (.axZero (.var 0)))).toDeriv

/-- **Gödel's Second Incompleteness Theorem for Basic Recursive Arithmetic `T` via Chaitin and
the Sorites / Surprise Examination Descent** (`arXiv:2606.12462`, Section 6 boxed theorem):
`Thm(Con_T) → Thm(O = s O)`. -/
public theorem second_incompleteness : Thm conFormula → Thm falseFormula :=
  fun ⟨hCon⟩ ↦ ⟨second_incompleteness_deriv hCon⟩

/-- Unprovability of consistency in `T`: since `T` is sound in `Nat` (`T_consistent`),
`T` cannot prove its own consistency formula `conFormula`. -/
public theorem not_thm_con : ¬ Thm conFormula :=
  fun hCon ↦ T_consistent (second_incompleteness hCon)

/-! ### Section 5: Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-vacuity witness 1: `T` is genuinely consistent and has nontrivial compiled theorems
verified by `thComb` (`evalFun thComb (compileDeriv (.axRefl .zero)) = codeFormula (O = O)`). -/
public theorem witness_T_sound_and_nontrivial :
    ¬ Thm falseFormula ∧
    evalFun thComb (compileDeriv (.axRefl .zero)) = codeFormula (.eq .zero .zero) :=
  ⟨T_consistent, evalFun_thComb_compileDeriv (.axRefl .zero)⟩

/-- Non-vacuity witness 2: `gStar` genuinely fits within threshold `LStar`, parses back to
`codeFun gStar` via `parseComb`, and satisfies `pStar < NStar`. -/
public theorem witness_gStar_short_and_parses :
    progLen pStar ≤ LStar ∧ pStar < NStar ∧ evalFun parseComb pStar = codeFun gStar :=
  ⟨progLen_pStar_le_LStar, pStar_lt_NStar, evalFun_parseComb_encodeProg gStar⟩

/-- Non-vacuity witness 3: `StageProp 0` holds unconditionally (without `Con_T`) for all short
program assignments `p : Nat → Nat` into `{0, ..., NStar - 1}`. -/
public theorem witness_stage_zero : StageProp 0 :=
  fun p hp ↦ ⟨stage_zero p hp⟩

/-- Non-vacuity witness 4: internalised Chaitin theorem `(C)` is realized unconditionally by the
closed object combinator `GComb : Fun` with NO consistency hypothesis. -/
public theorem witness_chaitin_unconditional :
    Thm (.imp (.eq (.app thComb (.var 0)) (kolmGtCodeTerm (numeral LStar) (.app outComb (.var 0))))
      (.eq (.app thComb (.app GComb (.var 0))) (numeral (codeFormula falseFormula)))) :=
  chaitin_internal (.var 0)

end

end Papers.arxiv_2606_12462
