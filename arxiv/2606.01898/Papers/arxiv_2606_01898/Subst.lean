module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Goedel's Second Incompleteness Theorem in Binary Recursive Arithmetic", arXiv:2606.01898,
   https://arxiv.org/abs/2606.01898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01898.Coding

/-!
# Internal Encoded Substitution (`sbt`, `sbf`, `sub`) and Numeral-Inertness (Sections 5.5 & 9)

This module constructs the single-variable encoded substitution functors `sbt`, `sbf`, and Guard's
`sub` (Exercise 24[8]) via course-of-values recursion, and proves:
- Internal closure equations (`sbt_O`, `sbt_var_eq`, `sbt_var_ne`, `sbt_ap₁`, `sbt_ap₂`,
  `sbf_eq`, `sbf_neg`, `sbf_imp`, `sub_eq`).
- Meta-level correctness (`sbt_correct`, `sbf_correct`, `eval₂_sbt_encTerm`,
  `eval₂_sbf_encFormula`).
- **Numeral-inertness** (`sbt_num_inert`, Section 9 of `arXiv:2606.01898`):
  `⊢ sbt(spec, num(X)) = num(X)` for arbitrary `X`, proved by internal induction (`ruleIndNat`),
  together with `sbt_closed_inert` and `sbf_closed_inert`.
-/

public section

namespace Papers.arxiv_2606_01898

/-! ### Term-level encoded substitution `sbt` -/

/-- Step function for term-level encoded single-variable substitution `sbt`. -/
@[expose] def sbtStep : Fun₁ :=
  let pK := comp₁ fst stParam
  let pS := comp₁ snd stParam
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  let p21 := comp₁ fst p2
  let p22 := comp₁ snd p2
  switch₁ stTag stCur
    [ (tagVar, ifEq₁ stPay pK pS stCur),
      (tagAp1, .C pair (const₁ tagAp1) (.C pair p1 (covLookup p2))),
      (tagAp2, .C pair (const₁ tagAp2)
        (.C pair p1 (.C pair (covLookup p21) (covLookup p22)))) ]

/-- Term-level single-variable encoded substitution `sbt(⟨k, S⟩, code(t)) = code(t[S/x_k])`. -/
@[expose] def sbt : Fun₂ := cov .o sbtStep

/-- Internal closure `⊢ sbt(spec, O) = O`. -/
def sbt_O (spec : Term) : Deriv (.eq (.ap₂ sbt spec .O) .O) :=
  eqTrans (cov_zero .o sbtStep spec) (.ax_o spec)

/-- Internal closure `⊢ sbt(⟨k, S⟩, ⟨tagVar, k⟩) = S`. -/
def sbt_var_eq (k S : Term) :
    Deriv (.eq (.ap₂ sbt (.ap₂ pair k S) (.ap₂ pair (numeral tagVar) k)) S) :=
  let spec := Term.ap₂ pair k S
  let j := Term.ap₂ cantorJ (numeral tagVar) k
  let st := Term.ap₂ (covState .o sbtStep) spec j
  let hUnf := cov_pair .o sbtStep spec (numeral tagVar) k
  let hTag := stTag_covState_cantorJ .o sbtStep spec (numeral tagVar) k
  let hPay := stPay_covState_cantorJ .o sbtStep spec (numeral tagVar) k
  let hParam := stParam_covState .o sbtStep spec j
  let hSw := switch₁_eq stTag stCur _ hTag rfl
  let pK := comp₁ fst stParam
  let pS := comp₁ snd stParam
  let hpK : Deriv (.eq (.ap₁ pK st) k) :=
    eqTrans (comp₁_eq fst stParam st) (eqTrans (eqCong₁ fst hParam) (fst_pair k S))
  let hpS : Deriv (.eq (.ap₁ pS st) S) :=
    eqTrans (comp₁_eq snd stParam st) (eqTrans (eqCong₁ snd hParam) (snd_pair k S))
  let hEq : Deriv (.eq (.ap₁ stPay st) (.ap₁ pK st)) := eqTrans hPay (eqSymm hpK)
  let hIf := .mp (imp_ifEq₁_eq stPay pK pS stCur (impLift (.eq .O .O) hEq)) (eqRefl .O)
  eqTrans (eqTrans (eqTrans hUnf hSw) hIf) hpS

/-- Internal closure `⊢ sbt(⟨k_k, S⟩, ⟨tagVar, k_m⟩) = ⟨tagVar, k_m⟩` when `m ≠ k`. -/
def sbt_var_ne {m k : ℕ} (hne : m ≠ k) (S : Term) :
    Deriv (.eq (.ap₂ sbt (.ap₂ pair (numeral k) S) (.ap₂ pair (numeral tagVar) (numeral m)))
      (.ap₂ pair (numeral tagVar) (numeral m))) :=
  let spec := Term.ap₂ pair (numeral k) S
  let j := Term.ap₂ cantorJ (numeral tagVar) (numeral m)
  let st := Term.ap₂ (covState .o sbtStep) spec j
  let hUnf := cov_pair .o sbtStep spec (numeral tagVar) (numeral m)
  let hTag := stTag_covState_cantorJ .o sbtStep spec (numeral tagVar) (numeral m)
  let hPay := stPay_covState_cantorJ .o sbtStep spec (numeral tagVar) (numeral m)
  let hCur := stCur_covState_cantorJ .o sbtStep spec (numeral tagVar) (numeral m)
  let hParam := stParam_covState .o sbtStep spec j
  let hSw := switch₁_eq stTag stCur _ hTag rfl
  let pK := comp₁ fst stParam
  let pS := comp₁ snd stParam
  let hpK : Deriv (.eq (.ap₁ pK st) (numeral k)) :=
    eqTrans (comp₁_eq fst stParam st) (eqTrans (eqCong₁ fst hParam) (fst_pair (numeral k) S))
  let hIf := .mp (imp_ifEq₁_ne_numeral stPay pK pS stCur hne
    (impLift (.eq .O .O) hPay) (impLift (.eq .O .O) hpK)) (eqRefl .O)
  eqTrans (eqTrans (eqTrans hUnf hSw) hIf) hCur

/-- Internal closure `⊢ sbt(spec, ⟨tagAp1, ⟨f, t⟩⟩) = ⟨tagAp1, ⟨f, sbt(spec, t)⟩⟩`. -/
def sbt_ap₁ (spec f t : Term) :
    Deriv (.eq (.ap₂ sbt spec (.ap₂ pair (numeral tagAp1) (.ap₂ pair f t)))
      (.ap₂ pair (numeral tagAp1) (.ap₂ pair f (.ap₂ sbt spec t)))) :=
  let pay := Term.ap₂ pair f t
  let j := Term.ap₂ cantorJ (numeral tagAp1) pay
  let st := Term.ap₂ (covState .o sbtStep) spec j
  let hUnf := cov_pair .o sbtStep spec (numeral tagAp1) pay
  let hTag := stTag_covState_cantorJ .o sbtStep spec (numeral tagAp1) pay
  let hPay := stPay_covState_cantorJ .o sbtStep spec (numeral tagAp1) pay
  let hSw := switch₁_eq stTag stCur _ hTag rfl
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  let hp1 : Deriv (.eq (.ap₁ p1 st) f) :=
    eqTrans (comp₁_eq fst stPay st) (eqTrans (eqCong₁ fst hPay) (fst_pair f t))
  let hp2 : Deriv (.eq (.ap₁ p2 st) t) :=
    eqTrans (comp₁_eq snd stPay st) (eqTrans (eqCong₁ snd hPay) (snd_pair f t))
  let hLe2 := le_trans_deriv (le_pair_right f t) (sub_right_cantorJ (numeral tagAp1) pay)
  let hL2 := covLookup_eq .o sbtStep p2 hp2 hLe2
  let hOut := eqTrans (.ax_C pair (const₁ tagAp1) (.C pair p1 (covLookup p2)) st)
    (eqCong₂ pair (const₁_eq tagAp1 st)
      (eqTrans (.ax_C pair p1 (covLookup p2) st) (eqCong₂ pair hp1 hL2)))
  eqTrans (eqTrans hUnf hSw) hOut

/-- Internal closure of `sbt` on `ap₂`. -/
def sbt_ap₂ (spec g t₁ t₂ : Term) :
    Deriv (.eq (.ap₂ sbt spec (.ap₂ pair (numeral tagAp2) (.ap₂ pair g (.ap₂ pair t₁ t₂))))
      (.ap₂ pair (numeral tagAp2)
        (.ap₂ pair g (.ap₂ pair (.ap₂ sbt spec t₁) (.ap₂ sbt spec t₂))))) :=
  let pay := Term.ap₂ pair g (.ap₂ pair t₁ t₂)
  let j := Term.ap₂ cantorJ (numeral tagAp2) pay
  let st := Term.ap₂ (covState .o sbtStep) spec j
  let hUnf := cov_pair .o sbtStep spec (numeral tagAp2) pay
  let hTag := stTag_covState_cantorJ .o sbtStep spec (numeral tagAp2) pay
  let hPay := stPay_covState_cantorJ .o sbtStep spec (numeral tagAp2) pay
  let hSw := switch₁_eq stTag stCur _ hTag rfl
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  let p21 := comp₁ fst p2
  let p22 := comp₁ snd p2
  let hp1 : Deriv (.eq (.ap₁ p1 st) g) :=
    eqTrans (comp₁_eq fst stPay st) (eqTrans (eqCong₁ fst hPay) (fst_pair g _))
  let hp2 : Deriv (.eq (.ap₁ p2 st) (.ap₂ pair t₁ t₂)) :=
    eqTrans (comp₁_eq snd stPay st) (eqTrans (eqCong₁ snd hPay) (snd_pair g _))
  let hp21 : Deriv (.eq (.ap₁ p21 st) t₁) :=
    eqTrans (comp₁_eq fst p2 st) (eqTrans (eqCong₁ fst hp2) (fst_pair t₁ t₂))
  let hp22 : Deriv (.eq (.ap₁ p22 st) t₂) :=
    eqTrans (comp₁_eq snd p2 st) (eqTrans (eqCong₁ snd hp2) (snd_pair t₁ t₂))
  let hLePay := sub_right_cantorJ (numeral tagAp2) pay
  let hLe2 := le_trans_deriv (le_pair_right g (.ap₂ pair t₁ t₂)) hLePay
  let hL21 := covLookup_eq .o sbtStep p21 hp21 (le_trans_deriv (le_pair_left t₁ t₂) hLe2)
  let hL22 := covLookup_eq .o sbtStep p22 hp22 (le_trans_deriv (le_pair_right t₁ t₂) hLe2)
  let hOut := eqTrans (.ax_C pair (const₁ tagAp2)
      (.C pair p1 (.C pair (covLookup p21) (covLookup p22))) st)
    (eqCong₂ pair (const₁_eq tagAp2 st)
      (eqTrans (.ax_C pair p1 (.C pair (covLookup p21) (covLookup p22)) st)
        (eqCong₂ pair hp1
          (eqTrans (.ax_C pair (covLookup p21) (covLookup p22) st) (eqCong₂ pair hL21 hL22)))))
  eqTrans (eqTrans hUnf hSw) hOut

/-- Numeral-inertness lemma (`sbt_num_inert`, Section 9): for arbitrary specification `spec` and
    arbitrary object term `x`, `⊢ sbt(spec, num(x)) = num(x)`. Proved by internal induction
    (`ruleIndNat`) on `x`. -/
def sbt_num_inert (spec x : Term) :
    Deriv (.eq (.ap₂ sbt spec (.ap₁ num x)) (.ap₁ num x)) :=
  let a := freshVarT spec
  have has : occursT a spec = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r spec = spec := substT_of_not_occursT has r
  let A : Formula := .eq (.ap₂ sbt spec (.ap₁ num (.var a))) (.ap₁ num (.var a))
  let hBase : Deriv (substF a .O A) := by
    have h1 := eqTrans (eqCongR sbt spec num_at_O) (sbt_O spec)
    simpa [A, hsub] using eqTrans h1 (eqSymm num_at_O)
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    have h1 := impCongR sbt spec (impLift A (num_at_S (.var a)))
    have h2 := impLift A (sbt_ap₁ spec (codeFun₁ .s) (.ap₁ num (.var a)))
    have h3 := impCongR pair (numeral tagAp1) (impCongR pair (codeFun₁ .s) (impRefl A))
    have h4 := impLift A (eqSymm (num_at_S (.var a)))
    simpa [A, hsub] using
      impEqTrans (impEqTrans (impEqTrans h1 h2) h3) h4
  by simpa [A, hsub] using
    Deriv.ruleInst a x (.ruleIndNat a hBase hStep)

/-- Closed-term inertness: any closed term code is fixed by `sbt`. -/
def sbt_closed_inert (spec : Term) : {t : Term} → ClosedT t →
    Deriv (.eq (.ap₂ sbt spec (codeTerm t)) (codeTerm t))
  | .O, _ => sbt_O spec
  | .var _, ht => False.elim ht
  | .ap₁ f t, ht =>
    eqTrans (sbt_ap₁ spec (codeFun₁ f) (codeTerm t))
      (eqCongR pair (numeral tagAp1) (eqCongR pair (codeFun₁ f) (sbt_closed_inert spec ht)))
  | .ap₂ g t₁ t₂, ⟨h1, h2⟩ =>
    eqTrans (sbt_ap₂ spec (codeFun₂ g) (codeTerm t₁) (codeTerm t₂))
      (eqCongR pair (numeral tagAp2) (eqCongR pair (codeFun₂ g)
        (eqCong₂ pair (sbt_closed_inert spec h1) (sbt_closed_inert spec h2))))

/-- Meta-level correctness of `sbt`: `⊢ sbt(⟨k_k, code(r)⟩, code(t)) = code(substT k r t)`. -/
def sbt_correct (k : ℕ) (r : Term) : (t : Term) →
    Deriv (.eq (.ap₂ sbt (.ap₂ pair (numeral k) (codeTerm r)) (codeTerm t))
      (codeTerm (substT k r t)))
  | .O => sbt_O (.ap₂ pair (numeral k) (codeTerm r))
  | .var m =>
    if hmk : m = k then by
      simpa [codeTerm, hmk] using sbt_var_eq (numeral k) (codeTerm r)
    else by
      simpa [codeTerm, hmk] using sbt_var_ne hmk (codeTerm r)
  | .ap₁ f t =>
    eqTrans (sbt_ap₁ (.ap₂ pair (numeral k) (codeTerm r)) (codeFun₁ f) (codeTerm t))
      (eqCongR pair (numeral tagAp1) (eqCongR pair (codeFun₁ f) (sbt_correct k r t)))
  | .ap₂ g t₁ t₂ =>
    eqTrans (sbt_ap₂ (.ap₂ pair (numeral k) (codeTerm r)) (codeFun₂ g) (codeTerm t₁) (codeTerm t₂))
      (eqCongR pair (numeral tagAp2) (eqCongR pair (codeFun₂ g)
        (eqCong₂ pair (sbt_correct k r t₁) (sbt_correct k r t₂))))

/-- Standard-model correctness of `sbt`. -/
@[simp] theorem eval₂_sbt_encTerm (k : ℕ) (r t : Term) :
    eval₂ sbt (eval₂ pair k (encTerm r)) (encTerm t) = encTerm (substT k r t) := by
  have h := bra_sound (sbt_correct k r t) (fun _ ↦ 0)
  simpa using h

/-! ### Formula-level encoded substitution `sbf` and Guard's `sub` -/

/-- Step function for formula-level encoded single-variable substitution `sbf`. -/
@[expose] def sbfStep : Fun₁ :=
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  switch₁ stTag stCur
    [ (tagEq, .C pair (const₁ tagEq) (.C pair (.C sbt stParam p1) (.C sbt stParam p2))),
      (tagNeg, .C pair (const₁ tagNeg) (covLookup stPay)),
      (tagImp, .C pair (const₁ tagImp) (.C pair (covLookup p1) (covLookup p2))) ]

/-- Formula-level single-variable encoded substitution `sbf(⟨k, S⟩, code(A)) = code(A[S/x_k])`. -/
@[expose] def sbf : Fun₂ := cov .o sbfStep

/-- Guard's substitution functor `subFun(z, e) = sbf(⟨O, num(z)⟩, e)` (Exercise 24[8], §5.5). -/
@[expose] def subFun : Fun₂ :=
  pairWith (.C sbf (.C pair (const₁ 0) (comp₁ num fst)) snd)

/-- Internal closure `⊢ sbf(spec, ⟨tagEq, ⟨t₁, t₂⟩⟩) = ⟨tagEq, ⟨sbt(spec, t₁), sbt(spec, t₂)⟩⟩`. -/
def sbf_eq (spec t₁ t₂ : Term) :
    Deriv (.eq (.ap₂ sbf spec (.ap₂ pair (numeral tagEq) (.ap₂ pair t₁ t₂)))
      (.ap₂ pair (numeral tagEq) (.ap₂ pair (.ap₂ sbt spec t₁) (.ap₂ sbt spec t₂)))) :=
  let pay := Term.ap₂ pair t₁ t₂
  let j := Term.ap₂ cantorJ (numeral tagEq) pay
  let st := Term.ap₂ (covState .o sbfStep) spec j
  let hUnf := cov_pair .o sbfStep spec (numeral tagEq) pay
  let hTag := stTag_covState_cantorJ .o sbfStep spec (numeral tagEq) pay
  let hPay := stPay_covState_cantorJ .o sbfStep spec (numeral tagEq) pay
  let hParam := stParam_covState .o sbfStep spec j
  let hSw := switch₁_eq stTag stCur _ hTag rfl
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  let hp1 : Deriv (.eq (.ap₁ p1 st) t₁) :=
    eqTrans (comp₁_eq fst stPay st) (eqTrans (eqCong₁ fst hPay) (fst_pair t₁ t₂))
  let hp2 : Deriv (.eq (.ap₁ p2 st) t₂) :=
    eqTrans (comp₁_eq snd stPay st) (eqTrans (eqCong₁ snd hPay) (snd_pair t₁ t₂))
  let hS1 := eqTrans (.ax_C sbt stParam p1 st) (eqCong₂ sbt hParam hp1)
  let hS2 := eqTrans (.ax_C sbt stParam p2 st) (eqCong₂ sbt hParam hp2)
  let hOut := eqTrans (.ax_C pair (const₁ tagEq)
      (.C pair (.C sbt stParam p1) (.C sbt stParam p2)) st)
    (eqCong₂ pair (const₁_eq tagEq st)
      (eqTrans (.ax_C pair (.C sbt stParam p1) (.C sbt stParam p2) st) (eqCong₂ pair hS1 hS2)))
  eqTrans (eqTrans hUnf hSw) hOut

/-- Internal closure `⊢ sbf(spec, ⟨tagNeg, A⟩) = ⟨tagNeg, sbf(spec, A)⟩`. -/
def sbf_neg (spec A : Term) :
    Deriv (.eq (.ap₂ sbf spec (.ap₂ pair (numeral tagNeg) A))
      (.ap₂ pair (numeral tagNeg) (.ap₂ sbf spec A))) :=
  let j := Term.ap₂ cantorJ (numeral tagNeg) A
  let st := Term.ap₂ (covState .o sbfStep) spec j
  let hUnf := cov_pair .o sbfStep spec (numeral tagNeg) A
  let hTag := stTag_covState_cantorJ .o sbfStep spec (numeral tagNeg) A
  let hPay := stPay_covState_cantorJ .o sbfStep spec (numeral tagNeg) A
  let hSw := switch₁_eq stTag stCur _ hTag rfl
  let hL := covLookup_eq .o sbfStep stPay hPay (sub_right_cantorJ (numeral tagNeg) A)
  let hOut := eqTrans (.ax_C pair (const₁ tagNeg) (covLookup stPay) st)
    (eqCong₂ pair (const₁_eq tagNeg st) hL)
  eqTrans (eqTrans hUnf hSw) hOut

/-- Internal closure `⊢ sbf(spec, ⟨tagImp, ⟨A, B⟩⟩) = ⟨tagImp, ⟨sbf(spec, A), sbf(spec, B)⟩⟩`. -/
def sbf_imp (spec A B : Term) :
    Deriv (.eq (.ap₂ sbf spec (.ap₂ pair (numeral tagImp) (.ap₂ pair A B)))
      (.ap₂ pair (numeral tagImp) (.ap₂ pair (.ap₂ sbf spec A) (.ap₂ sbf spec B)))) :=
  let pay := Term.ap₂ pair A B
  let j := Term.ap₂ cantorJ (numeral tagImp) pay
  let st := Term.ap₂ (covState .o sbfStep) spec j
  let hUnf := cov_pair .o sbfStep spec (numeral tagImp) pay
  let hTag := stTag_covState_cantorJ .o sbfStep spec (numeral tagImp) pay
  let hPay := stPay_covState_cantorJ .o sbfStep spec (numeral tagImp) pay
  let hSw := switch₁_eq stTag stCur _ hTag rfl
  let p1 := comp₁ fst stPay
  let p2 := comp₁ snd stPay
  let hp1 : Deriv (.eq (.ap₁ p1 st) A) :=
    eqTrans (comp₁_eq fst stPay st) (eqTrans (eqCong₁ fst hPay) (fst_pair A B))
  let hp2 : Deriv (.eq (.ap₁ p2 st) B) :=
    eqTrans (comp₁_eq snd stPay st) (eqTrans (eqCong₁ snd hPay) (snd_pair A B))
  let hLePay := sub_right_cantorJ (numeral tagImp) pay
  let hL1 := covLookup_eq .o sbfStep p1 hp1 (le_trans_deriv (le_pair_left A B) hLePay)
  let hL2 := covLookup_eq .o sbfStep p2 hp2 (le_trans_deriv (le_pair_right A B) hLePay)
  let hOut := eqTrans (.ax_C pair (const₁ tagImp) (.C pair (covLookup p1) (covLookup p2)) st)
    (eqCong₂ pair (const₁_eq tagImp st)
      (eqTrans (.ax_C pair (covLookup p1) (covLookup p2) st) (eqCong₂ pair hL1 hL2)))
  eqTrans (eqTrans hUnf hSw) hOut

/-- Closed-formula inertness: any closed formula code is fixed by `sbf`. -/
def sbf_closed_inert (spec : Term) : {A : Formula} → ClosedF A →
    Deriv (.eq (.ap₂ sbf spec (codeFormula A)) (codeFormula A))
  | .eq t₁ t₂, ⟨h1, h2⟩ =>
    eqTrans (sbf_eq spec (codeTerm t₁) (codeTerm t₂))
      (eqCongR pair (numeral tagEq)
        (eqCong₂ pair (sbt_closed_inert spec h1) (sbt_closed_inert spec h2)))
  | .neg A, hA =>
    eqTrans (sbf_neg spec (codeFormula A))
      (eqCongR pair (numeral tagNeg) (sbf_closed_inert spec hA))
  | .imp A B, ⟨hA, hB⟩ =>
    eqTrans (sbf_imp spec (codeFormula A) (codeFormula B))
      (eqCongR pair (numeral tagImp)
        (eqCong₂ pair (sbf_closed_inert spec hA) (sbf_closed_inert spec hB)))

/-- Meta-level correctness of `sbf`: `⊢ sbf(⟨k_k, code(r)⟩, code(A)) = code(substF k r A)`. -/
def sbf_correct (k : ℕ) (r : Term) : (A : Formula) →
    Deriv (.eq (.ap₂ sbf (.ap₂ pair (numeral k) (codeTerm r)) (codeFormula A))
      (codeFormula (substF k r A)))
  | .eq t₁ t₂ =>
    eqTrans (sbf_eq (.ap₂ pair (numeral k) (codeTerm r)) (codeTerm t₁) (codeTerm t₂))
      (eqCongR pair (numeral tagEq) (eqCong₂ pair (sbt_correct k r t₁) (sbt_correct k r t₂)))
  | .neg A =>
    eqTrans (sbf_neg (.ap₂ pair (numeral k) (codeTerm r)) (codeFormula A))
      (eqCongR pair (numeral tagNeg) (sbf_correct k r A))
  | .imp A B =>
    eqTrans (sbf_imp (.ap₂ pair (numeral k) (codeTerm r)) (codeFormula A) (codeFormula B))
      (eqCongR pair (numeral tagImp) (eqCong₂ pair (sbf_correct k r A) (sbf_correct k r B)))

/-- Standard-model correctness of `sbf`. -/
@[simp] theorem eval₂_sbf_encFormula (k : ℕ) (r : Term) (A : Formula) :
    eval₂ sbf (eval₂ pair k (encTerm r)) (encFormula A) = encFormula (substF k r A) := by
  have h := bra_sound (sbf_correct k r A) (fun _ ↦ 0)
  simpa using h

/-- Internal equation of Guard's `subFun`: `⊢ subFun(z, e) = sbf(⟨O, num(z)⟩, e)` (§5.5). -/
def subFun_eq (z e : Term) :
    Deriv (.eq (.ap₂ subFun z e) (.ap₂ sbf (.ap₂ pair .O (.ap₁ num z)) e)) :=
  let pr := Term.ap₂ pair z e
  let h1 := pairWith_eq (.C sbf (.C pair (const₁ 0) (comp₁ num fst)) snd) z e
  let h2 := Deriv.ax_C sbf (.C pair (const₁ 0) (comp₁ num fst)) snd pr
  let hSpec := eqTrans (.ax_C pair (const₁ 0) (comp₁ num fst) pr)
    (eqCong₂ pair (const₁_eq 0 pr)
      (eqTrans (comp₁_eq num fst pr) (eqCong₁ num (fst_pair z e))))
  eqTrans (eqTrans h1 h2) (eqCong₂ sbf hSpec (snd_pair z e))

end Papers.arxiv_2606_01898
