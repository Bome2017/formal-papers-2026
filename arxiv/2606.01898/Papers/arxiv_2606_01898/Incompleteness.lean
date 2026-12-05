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

public import Papers.arxiv_2606_01898.Representability
public import Papers.arxiv_2606_01898.VerifierSoundness

/-!
# Diagonal Lemma and Gödel's First and Second Incompleteness Theorems (Sections 3, 5.6, 7 & 8)

This module completes the formalization of Guard's proof of Gödel's First and Second
Incompleteness Theorems in Binary Recursive Arithmetic (Coquand, `arXiv:2606.01898`, Sections 3,
5.6, 7, 8.2, 8.8, and 9).

## Main definitions

- `seedF`, `diagH`, `diagI`, `diagG_sub`, `diagG_sbf`, `diagJ`: diagonalization seed, fixed-point
  Gödel sentence (in both the `subFun` and `sbf` formulations of Section 8.2), and its Gödel code.
- `conSchema`: Guard's open consistency schema `¬(thmT(x_0) = code(O = s O))`.
- `step3Term`, `kPartTerm`, `step5aTerm`, `bigTerm`: explicit BRA terms realizing Steps 3, 4, 5a,
  and 5b of Guard's five-step decomposition (Section 7).

## Main results

- `diag_term_eq`, `diag_term_eq_numeral`: internal diagonal identities
  `⊢ subFun(k_i, k_i) = code(G)` and `⊢ subFun(k_i, k_i) = k_j`.
- `diagG_equiv`: mutual derivability between `diagG_sub` and `diagG_sbf` (Section 8.2).
- `godelI_deriv`, `godelI`, `godelI_sbf`, `not_provable_diagG_sub`, `diagG_sub_true`:
  Gödel's First Incompleteness Theorem (`G` is true in `ℕ` and unprovable in BRA).
- `godelII_step1`, `godelII_step2`, `godelII_step3`, `godelII_step4`, `godelII_step5a`,
  `godelII_step5b`: the five steps of Guard's proof (Section 7).
- `godelII_deriv`, `godelII` (Theorem 7.1, `thm:godelII`):
  `Deriv conSchema → Deriv pFalse` and `Provable conSchema → Provable pFalse`.
- `conSchema_true`, `not_provable_conSchema`: `conSchema` holds in `ℕ` and is unprovable in BRA.
-/

public section

namespace Papers.arxiv_2606_01898

/-! ### Diagonalization and the Gödel Sentence (Sections 5.6 & 8.2) -/

/-- Diagonal seed formula `¬(thmT(x_1) = x_0)`. -/
@[expose] def seedF : Formula := .neg (.eq (.ap₁ thmT (.var 1)) (.var 0))

/-- Diagonal template `H(x_0, x_1) := ¬(thmT(x_1) = subFun(x_0, x_0))`. -/
@[expose] def diagH : Formula := substF 0 (.ap₂ subFun (.var 0) (.var 0)) seedF

/-- Gödel number `i = encFormula diagH` of the diagonal template. -/
@[expose] def diagI : ℕ := encFormula diagH

/-- Guard's `subFun`-formulated Gödel sentence `G_sub(x_1) := ¬(thmT(x_1) = subFun(k_i, k_i))`. -/
@[expose] def diagG_sub : Formula := substF 0 (numeral diagI) diagH

/-- Expanded `sbf`-formulated Gödel sentence
    `G_sbf(x_1) := ¬(thmT(x_1) = sbf(⟨O, num(k_i)⟩, k_i))` (Section 8.2). -/
@[expose] def diagG_sbf : Formula :=
  .neg (.eq (.ap₁ thmT (.var 1))
    (.ap₂ sbf (.ap₂ pair .O (.ap₁ num (numeral diagI))) (numeral diagI)))

/-- Gödel number `j = encFormula diagG_sub` of the Gödel sentence. -/
@[expose] def diagJ : ℕ := encFormula diagG_sub

/-- Internal diagonal identity: `⊢ subFun(k_i, k_i) = code(G_sub)`. -/
def diag_term_eq :
    Deriv (.eq (.ap₂ subFun (numeral diagI) (numeral diagI)) (codeFormula diagG_sub)) :=
  let h1 := subFun_eq (numeral diagI) (numeral diagI)
  let h2 := eqCong₂ sbf (eqCongR pair .O (numEq diagI)) (eqSymm (codeFormula_eq_numeral diagH))
  let h3 := sbf_correct 0 (numeral diagI) diagH
  eqTrans (eqTrans h1 h2) h3

/-- Numeral form of the internal diagonal identity: `⊢ subFun(k_i, k_i) = k_j`. -/
def diag_term_eq_numeral :
    Deriv (.eq (.ap₂ subFun (numeral diagI) (numeral diagI)) (numeral diagJ)) :=
  eqTrans diag_term_eq (codeFormula_eq_numeral diagG_sub)

/-- Mutual internal equivalence of the two formulations `diagG_sub` and `diagG_sbf` (Section 8.2),
    bridged via Predicate-Leibniz (`substF_cong`) and `subFun_eq`. -/
def diagG_equiv : Deriv (.imp diagG_sub diagG_sbf) × Deriv (.imp diagG_sbf diagG_sub) :=
  let hEq := subFun_eq (numeral diagI) (numeral diagI)
  ⟨substF_cong 0 seedF hEq, substF_cong 0 seedF (eqSymm hEq)⟩

/-! ### Gödel's First Incompleteness Theorem (Sections 3 & 8.2) -/

/-- Constructive Gödel I: any BRA derivation of `diagG_sub` yields a derivation of `O = s O`. -/
def godelI_deriv (d : Deriv diagG_sub) : Deriv pFalse :=
  let m := encDeriv d
  let hThm : Deriv (.eq (.ap₁ thmT (numeral m)) (codeFormula diagG_sub)) := thmT_complete d
  let hEq : Deriv (.eq (.ap₁ thmT (numeral m)) (.ap₂ subFun (numeral diagI) (numeral diagI))) :=
    eqTrans hThm (eqSymm diag_term_eq)
  let hNeg : Deriv (.neg (.eq (.ap₁ thmT (numeral m))
      (.ap₂ subFun (numeral diagI) (numeral diagI)))) := by
    simpa only [diagG_sub, diagH, seedF, substF_neg, substF_eq, substT_var, substT_ap₁,
      substT_ap₂, substT_numeral, Nat.one_ne_zero, ↓reduceIte] using
      Deriv.ruleInst 1 (numeral m) d
  .mp (.mp (axExFalso _ pFalse) hEq) hNeg

/-- Gödel's First Incompleteness Theorem (`subFun` formulation): `Provable diagG_sub → Provable ⊥`.
-/
theorem godelI : Provable diagG_sub → Provable pFalse :=
  fun ⟨d⟩ ↦ ⟨godelI_deriv d⟩

/-- Gödel's First Incompleteness Theorem (`sbf` formulation, Section 8.2). -/
theorem godelI_sbf : Provable diagG_sbf → Provable pFalse :=
  fun ⟨d⟩ ↦ ⟨godelI_deriv (.mp diagG_equiv.2 d)⟩

/-- Unprovability of the Gödel sentence `diagG_sub` in BRA. -/
theorem not_provable_diagG_sub : ¬ Provable diagG_sub :=
  fun h ↦ bra_consistent (godelI h)

/-- Truth of the Gödel sentence `diagG_sub` in the standard model `ℕ`. -/
theorem diagG_sub_true (ρ : ℕ → ℕ) : evalFormula ρ diagG_sub := by
  have hDiag := bra_sound diag_term_eq_numeral ρ
  simp only [evalFormula_eq, evalTerm_ap₂, evalTerm_numeral] at hDiag
  change eval₁ thmT (ρ 1) ≠ eval₂ subFun (evalTerm ρ (numeral diagI)) (evalTerm ρ (numeral diagI))
  simp only [evalTerm_numeral, hDiag]
  intro hEq
  rcases thmT_sound (ρ 1) with ⟨A, hProv, hA⟩
  have hEnc : encFormula A = encFormula diagG_sub := hA.symm.trans hEq
  exact not_provable_diagG_sub (encFormula_injective hEnc ▸ hProv)

/-! ### Guard's Five-Step Proof of Gödel's Second Incompleteness Theorem (Section 7) -/

/-- Guard's open consistency schema `Con_T ≡ ¬(thmT(x_0) = code(O = s O))` (Theorem 7.1). -/
@[expose] def conSchema : Formula := .neg (.eq (.ap₁ thmT (.var 0)) codeFalse)

/-- Encoded term `code(thmT(num(x)))` parametrized by an arbitrary object term `x`. -/
@[expose] def encThmNum (x : Term) : Term :=
  .ap₂ pair (numeral tagAp1) (.ap₂ pair (codeFun₁ thmT) (.ap₁ num x))

/-- Encoded term `code(subFun(num(k_i), num(k_i)))` using `num(k_i)` to avoid giant numerals. -/
@[expose] def encSubII : Term :=
  .ap₂ pair (numeral tagAp2)
    (.ap₂ pair (codeFun₂ subFun) (.ap₂ pair (.ap₁ num (numeral diagI)) (.ap₁ num (numeral diagI))))

private def isTerm_encThmNum (x : Term) :
    Deriv (.eq (.ap₁ isTerm (encThmNum x)) (numeral 1)) :=
  isTerm_ap₁ (isFun₁_codeFun₁ thmT) (isTerm_num x)

private def isTerm_encSubII :
    Deriv (.eq (.ap₁ isTerm encSubII) (numeral 1)) :=
  isTerm_ap₂ (isFun₂_codeFun₂ subFun) (isTerm_num (numeral diagI)) (isTerm_num (numeral diagI))

private def sbt_encSubII_inert (spec : Term) :
    Deriv (.eq (.ap₂ sbt spec encSubII) encSubII) :=
  let hInert := sbt_num_inert spec (numeral diagI)
  eqTrans (sbt_ap₂ spec (codeFun₂ subFun) (.ap₁ num (numeral diagI)) (.ap₁ num (numeral diagI)))
    (eqCongR pair (numeral tagAp2)
      (eqCongR pair (codeFun₂ subFun) (eqCong₂ pair hInert hInert)))

/-- **Step 1** (Section 7): under `thmT(x) = k_j`,
    `thmT(D_thmT(x)) = code(thmT(num(x)) = num(k_j))`. -/
def godelII_step1 (x : Term) :
    Deriv (.imp (.eq (.ap₁ thmT x) (numeral diagJ))
      (.eq (.ap₁ thmT (.ap₁ (repFun₁ thmT) x))
        (.ap₂ pair (numeral tagEq) (.ap₂ pair (encThmNum x) (.ap₁ num (numeral diagJ)))))) :=
  let P := Formula.eq (.ap₁ thmT x) (numeral diagJ)
  let hRep := impLift P (thmT_repFun₁ thmT x)
  let hRhs := impCongR pair (numeral tagEq)
    (impCongR pair (encThmNum x) (impCong₁ num (impRefl P)))
  impEqTrans hRep hRhs

/-- **Step 2** (Section 7): unconditionally,
    `thmT(D_sub(k_i, k_i)) = code(subFun(num(k_i), num(k_i)) = num(k_j))`. -/
def godelII_step2 :
    Deriv (.eq (.ap₁ thmT (.ap₂ (repFun₂ subFun) (numeral diagI) (numeral diagI)))
      (.ap₂ pair (numeral tagEq) (.ap₂ pair encSubII (.ap₁ num (numeral diagJ))))) :=
  let hRep := thmT_repFun₂ subFun (numeral diagI) (numeral diagI)
  let hRhs := eqCongR pair (numeral tagEq)
    (eqCongR pair encSubII (eqCong₁ num diag_term_eq_numeral))
  eqTrans hRep hRhs

/-- Explicit proof-code term `g(x)` for Step 3 chaining Steps 1 and 2 via encoded equality. -/
@[expose] def step3Term (x : Term) : Term :=
  encEqTransTerm (encThmNum x) (.ap₁ num (numeral diagJ)) encSubII
    (.ap₁ (repFun₁ thmT) x)
    (encEqSymmTerm encSubII (.ap₁ num (numeral diagJ))
      (.ap₂ (repFun₂ subFun) (numeral diagI) (numeral diagI)))

/-- **Step 3** (Section 7): under `thmT(x) = k_j`,
    `thmT(step3Term x) = code(thmT(num(x)) = subFun(num(k_i), num(k_i)))`. -/
def godelII_step3 (x : Term) :
    Deriv (.imp (.eq (.ap₁ thmT x) (numeral diagJ))
      (.eq (.ap₁ thmT (step3Term x))
        (.ap₂ pair (numeral tagEq) (.ap₂ pair (encThmNum x) encSubII)))) :=
  let P := Formula.eq (.ap₁ thmT x) (numeral diagJ)
  let hIt1 := impLift P (isTerm_encThmNum x)
  let hIt2 := impLift P (isTerm_num (numeral diagJ))
  let hIt3 := impLift P isTerm_encSubII
  let hStep2Symm := imp_thmT_encEqSymm hIt3 hIt2 (impLift P godelII_step2)
  imp_thmT_encEqTrans hIt1 hIt2 hIt3 (godelII_step1 x) hStep2Symm

/-- Explicit proof-code term `K_part(x) := ⟨tagSb, ⟨⟨k_1, num(x)⟩, x⟩⟩` for Step 4. -/
@[expose] def kPartTerm (x : Term) : Term :=
  .ap₂ pair (numeral tagSb) (.ap₂ pair (.ap₂ pair (numeral 1) (.ap₁ num x)) x)

/-- **Step 4** (Section 7): under `thmT(x) = k_j`,
    `thmT(kPartTerm x) = code(¬(thmT(num(x)) = subFun(num(k_i), num(k_i))))`. -/
def godelII_step4 (x : Term) :
    Deriv (.imp (.eq (.ap₁ thmT x) (numeral diagJ))
      (.eq (.ap₁ thmT (kPartTerm x))
        (.ap₂ pair (numeral tagNeg)
          (.ap₂ pair (numeral tagEq) (.ap₂ pair (encThmNum x) encSubII))))) :=
  let P := Formula.eq (.ap₁ thmT x) (numeral diagJ)
  let spec := Term.ap₂ pair (numeral 1) (.ap₁ num x)
  let hSb := imp_thmT_at_sb (P := P) (k := numeral 1) (t := .ap₁ num x) (p := x)
    (impLift P (isTerm_num x))
  let hThmG : Deriv (.imp P (.eq (.ap₁ thmT x) (codeFormula diagG_sub))) :=
    impEqTrans (impRefl P) (impLift P (eqSymm (codeFormula_eq_numeral diagG_sub)))
  let hEval : Deriv (.eq (.ap₂ sbf spec (codeFormula diagG_sub))
      (.ap₂ pair (numeral tagNeg)
        (.ap₂ pair (numeral tagEq) (.ap₂ pair (encThmNum x) encSubII)))) :=
    let hLhs : Deriv (.eq (.ap₂ sbt spec (codeTerm (.ap₁ thmT (.var 1)))) (encThmNum x)) :=
      eqTrans (sbt_ap₁ spec (codeFun₁ thmT) (.ap₂ pair (numeral tagVar) (numeral 1)))
        (eqCongR pair (numeral tagAp1) (eqCongR pair (codeFun₁ thmT)
          (sbt_var_eq (numeral 1) (.ap₁ num x))))
    let hCodeSubEq : Deriv (.eq (codeTerm (.ap₂ subFun (numeral diagI) (numeral diagI)))
        encSubII) :=
      eqCongR pair (numeral tagAp2) (eqCongR pair (codeFun₂ subFun)
        (eqCong₂ pair (eqSymm (numEq diagI)) (eqSymm (numEq diagI))))
    let hRhs : Deriv (.eq (.ap₂ sbt spec (codeTerm (.ap₂ subFun (numeral diagI) (numeral diagI))))
        encSubII) :=
      eqTrans (eqCongR sbt spec hCodeSubEq) (sbt_encSubII_inert spec)
    let hEqPart := eqTrans (sbf_eq spec (codeTerm (.ap₁ thmT (.var 1)))
        (codeTerm (.ap₂ subFun (numeral diagI) (numeral diagI))))
      (eqCongR pair (numeral tagEq) (eqCong₂ pair hLhs hRhs))
    eqTrans (sbf_neg spec (.ap₂ pair (numeral tagEq)
        (.ap₂ pair (codeTerm (.ap₁ thmT (.var 1)))
          (codeTerm (.ap₂ subFun (numeral diagI) (numeral diagI))))))
      (eqCongR pair (numeral tagNeg) hEqPart)
  impEqTrans hSb (impEqTrans (impCongR sbf spec hThmG) (impLift P hEval))

/-- Seed derivation of `(x_0 = x_1) ⊃ (¬(x_0 = x_1) ⊃ (O = s O))` for Step 5a. -/
def step5aSeed :
    Deriv (.imp (.eq (.var 0) (.var 1)) (.imp (.neg (.eq (.var 0) (.var 1))) pFalse)) :=
  axExFalso (.eq (.var 0) (.var 1)) pFalse

/-- Inner substitution wrap for Step 5a, substituting `x_1 ↦ encSubII` into `step5aSeed`. -/
@[expose] def step5aInner : Term :=
  .ap₂ pair (numeral tagSb)
    (.ap₂ pair (.ap₂ pair (numeral 1) encSubII) (numeral (encDeriv step5aSeed)))

/-- Outer substitution wrap `h(x)` for Step 5a, substituting `x_0 ↦ encThmNum x` into
    `step5aInner`. -/
@[expose] def step5aTerm (x : Term) : Term :=
  .ap₂ pair (numeral tagSb) (.ap₂ pair (.ap₂ pair .O (encThmNum x)) step5aInner)

private def sbf_codeFalse_inert (spec : Term) :
    Deriv (.eq (.ap₂ sbf spec codeFalse) codeFalse) :=
  let hRhs := eqTrans (sbt_ap₁ spec (codeFun₁ .s) .O)
    (eqCongR pair (numeral tagAp1) (eqCongR pair (codeFun₁ .s) (sbt_O spec)))
  eqTrans (sbf_eq spec .O (codeTerm (.ap₁ .s .O)))
    (eqCongR pair (numeral tagEq) (eqCong₂ pair (sbt_O spec) hRhs))

/-- **Step 5a** (Section 7): unconditionally, `thmT(step5aTerm x)` equals the code of
    `E(x) ⊃ (¬E(x) ⊃ (O = s O))` where `E(x) ≡ (thmT(num(x)) = subFun(num(k_i), num(k_i)))`. -/
def godelII_step5a (x : Term) :
    Deriv (.eq (.ap₁ thmT (step5aTerm x))
      (.ap₂ pair (numeral tagImp)
        (.ap₂ pair (.ap₂ pair (numeral tagEq) (.ap₂ pair (encThmNum x) encSubII))
          (.ap₂ pair (numeral tagImp)
            (.ap₂ pair (.ap₂ pair (numeral tagNeg)
              (.ap₂ pair (numeral tagEq) (.ap₂ pair (encThmNum x) encSubII))) codeFalse))))) :=
  let P := Formula.eq .O .O
  let spec1 := Term.ap₂ pair (numeral 1) encSubII
  let spec0 := Term.ap₂ pair .O (encThmNum x)
  let eq01 := Term.ap₂ pair (numeral tagEq)
    (.ap₂ pair (.ap₂ pair (numeral tagVar) .O) (.ap₂ pair (numeral tagVar) (numeral 1)))
  let eq0S := Term.ap₂ pair (numeral tagEq) (.ap₂ pair (.ap₂ pair (numeral tagVar) .O) encSubII)
  let eqES := Term.ap₂ pair (numeral tagEq) (.ap₂ pair (encThmNum x) encSubII)
  -- Inner substitution `x_1 ↦ encSubII`
  let hSeed := thmT_complete step5aSeed
  let hInnerSb := .mp (imp_thmT_at_sb (P := P) (k := numeral 1) (t := encSubII)
    (p := numeral (encDeriv step5aSeed)) (impLift P isTerm_encSubII)) (eqRefl .O)
  let hEq1 : Deriv (.eq (.ap₂ sbf spec1 eq01) eq0S) :=
    eqTrans (sbf_eq spec1 (.ap₂ pair (numeral tagVar) .O) (.ap₂ pair (numeral tagVar) (numeral 1)))
      (eqCongR pair (numeral tagEq)
        (eqCong₂ pair (sbt_var_ne (by decide : 0 ≠ 1) encSubII)
          (sbt_var_eq (numeral 1) encSubII)))
  let hInnerEval : Deriv (.eq (.ap₂ sbf spec1 (codeFormula
      (.imp (.eq (.var 0) (.var 1)) (.imp (.neg (.eq (.var 0) (.var 1))) pFalse))))
      (.ap₂ pair (numeral tagImp)
        (.ap₂ pair eq0S (.ap₂ pair (numeral tagImp)
          (.ap₂ pair (.ap₂ pair (numeral tagNeg) eq0S) codeFalse))))) :=
    eqTrans (sbf_imp spec1 eq01 (.ap₂ pair (numeral tagImp)
        (.ap₂ pair (.ap₂ pair (numeral tagNeg) eq01) codeFalse)))
      (eqCongR pair (numeral tagImp) (eqCong₂ pair hEq1
        (eqTrans (sbf_imp spec1 (.ap₂ pair (numeral tagNeg) eq01) codeFalse)
          (eqCongR pair (numeral tagImp) (eqCong₂ pair
            (eqTrans (sbf_neg spec1 eq01) (eqCongR pair (numeral tagNeg) hEq1))
            (sbf_codeFalse_inert spec1))))))
  let hInner := eqTrans hInnerSb (eqTrans (eqCongR sbf spec1 hSeed) hInnerEval)
  -- Outer substitution `x_0 ↦ encThmNum x` (using `sbt_encSubII_inert` via `sbt_num_inert`)
  let hOuterSb := .mp (imp_thmT_at_sb (P := P) (k := .O) (t := encThmNum x) (p := step5aInner)
    (impLift P (isTerm_encThmNum x))) (eqRefl .O)
  let hEq0 : Deriv (.eq (.ap₂ sbf spec0 eq0S) eqES) :=
    eqTrans (sbf_eq spec0 (.ap₂ pair (numeral tagVar) .O) encSubII)
      (eqCongR pair (numeral tagEq)
        (eqCong₂ pair (sbt_var_eq .O (encThmNum x)) (sbt_encSubII_inert spec0)))
  let hOuterEval : Deriv (.eq (.ap₂ sbf spec0
      (.ap₂ pair (numeral tagImp)
        (.ap₂ pair eq0S (.ap₂ pair (numeral tagImp)
          (.ap₂ pair (.ap₂ pair (numeral tagNeg) eq0S) codeFalse)))))
      (.ap₂ pair (numeral tagImp)
        (.ap₂ pair eqES (.ap₂ pair (numeral tagImp)
          (.ap₂ pair (.ap₂ pair (numeral tagNeg) eqES) codeFalse))))) :=
    eqTrans (sbf_imp spec0 eq0S (.ap₂ pair (numeral tagImp)
        (.ap₂ pair (.ap₂ pair (numeral tagNeg) eq0S) codeFalse)))
      (eqCongR pair (numeral tagImp) (eqCong₂ pair hEq0
        (eqTrans (sbf_imp spec0 (.ap₂ pair (numeral tagNeg) eq0S) codeFalse)
          (eqCongR pair (numeral tagImp) (eqCong₂ pair
            (eqTrans (sbf_neg spec0 eq0S) (eqCongR pair (numeral tagNeg) hEq0))
            (sbf_codeFalse_inert spec0))))))
  eqTrans hOuterSb (eqTrans (eqCongR sbf spec0 hInner) hOuterEval)

/-- Explicit proof-code term `bigterm(x)` for Step 5b combining Steps 3, 4, and 5a via two
    encoded applications of modus ponens. -/
@[expose] def bigTerm (x : Term) : Term :=
  .ap₂ pair (numeral tagMp)
    (.ap₂ pair (.ap₂ pair (numeral tagMp) (.ap₂ pair (step5aTerm x) (step3Term x))) (kPartTerm x))

/-- **Step 5b** (Section 7): for every term `x`, BRA proves
    `(thmT(x) = k_j) ⊃ (thmT(bigTerm x) = code(O = s O))`. -/
def godelII_step5b (x : Term) :
    Deriv (.imp (.eq (.ap₁ thmT x) (numeral diagJ))
      (.eq (.ap₁ thmT (bigTerm x)) codeFalse)) :=
  let P := Formula.eq (.ap₁ thmT x) (numeral diagJ)
  imp_thmT_at_mp (imp_thmT_at_mp (impLift P (godelII_step5a x)) (godelII_step3 x))
    (godelII_step4 x)

/-! ### Main Theorem: Gödel's Second Incompleteness Theorem (Theorem 7.1, `thm:godelII`) -/

/-- **Theorem 7.1 (`thm:godelII`, constructive meta-transformer)**: any BRA derivation of Guard's
    open consistency schema `Con_T ≡ ¬(thmT(x_0) = code(O = s O))` yields a BRA derivation of
    `O = s O`. -/
def godelII_deriv (dCon : Deriv conSchema) : Deriv pFalse :=
  let h5 : Deriv (.imp (.eq (.ap₁ thmT (.var 1)) (numeral diagJ))
      (.eq (.ap₁ thmT (bigTerm (.var 1))) codeFalse)) :=
    godelII_step5b (.var 1)
  let hNotBot : Deriv (.neg (.eq (.ap₁ thmT (bigTerm (.var 1))) codeFalse)) := by
    have hc : ClosedT codeFalse := closedT_codeFormula pFalse
    simpa only [conSchema, substF_neg, substF_eq, substT_var, substT_ap₁,
      substT_of_closedT hc, ↓reduceIte] using Deriv.ruleInst 0 (bigTerm (.var 1)) dCon
  let hNotJ : Deriv (.neg (.eq (.ap₁ thmT (.var 1)) (numeral diagJ))) :=
    .mp (impContrapos h5) hNotBot
  let hG : Deriv diagG_sub :=
    .mp (substF_cong 0 seedF (eqSymm diag_term_eq_numeral)) hNotJ
  godelI_deriv hG

/-- **Theorem 7.1 (`thm:godelII`)**: if BRA proves its own consistency schema `conSchema`, then
    BRA is inconsistent (`Provable pFalse`). -/
theorem godelII : Provable conSchema → Provable pFalse :=
  fun ⟨d⟩ ↦ ⟨godelII_deriv d⟩

/-- Truth of the consistency schema `conSchema` in the standard model `ℕ` (certifying via
    `thmT_sound` and `bra_consistent` that `conSchema` genuinely expresses consistency). -/
theorem conSchema_true (ρ : ℕ → ℕ) : evalFormula ρ conSchema := by
  simp only [conSchema, evalFormula_neg, evalFormula_eq, evalTerm_ap₁, evalTerm_var,
    evalTerm_codeFalse]
  intro hEq
  rcases thmT_sound (ρ 0) with ⟨A, hProv, hA⟩
  have hEnc : encFormula A = encFormula pFalse := hA.symm.trans hEq
  exact bra_consistent (encFormula_injective hEnc ▸ hProv)

/-- Unprovability of consistency: BRA cannot prove `conSchema`. -/
theorem not_provable_conSchema : ¬ Provable conSchema :=
  fun h ↦ bra_consistent (godelII h)

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness: `Provable` is inhabited by nontrivial arithmetic theorems such as
    `⊢ add(k_2, k_3) = k_5`. -/
theorem provable_add_two_three :
    Provable (.eq (.ap₂ add (numeral 2) (numeral 3)) (numeral 5)) :=
  ⟨by simpa only [eval₂_add] using ground_eval₂ add 2 3⟩

end Papers.arxiv_2606_01898
