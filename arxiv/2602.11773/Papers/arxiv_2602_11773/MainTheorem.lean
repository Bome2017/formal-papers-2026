module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Gutowski, Mikołaj Rams, "A Note on
   the Complexity of Directed Clique", arXiv:2602.11773 (v1), https://arxiv.org/abs/2602.11773v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11773.FinReduction
public import PaperLib.Computability.Complexity.Sigma2QBF.Completeness
public import PaperLib.Computability.Complexity.DirectedClique.UpperBounds

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Computability and $\Sigma_2^{\mathrm{P}}$-Completeness of Directed Clique

This module formalizes the deterministic polynomial-time computability of `reductionInstance` and
**Theorem 3** of Grzegorz Gutowski and Mikołaj Rams, *"A Note on the
Complexity of Directed Clique"* (`arXiv:2602.11773v1`), under standard Lean axioms:

1. **Polynomial-time slot combinators (`computableInPolyTime_reductionInstance`)**:
   composes unary arithmetic, bounded rank counting (`ComputableInPolyTime.count_lt`), bounded
   search (`ComputableInPolyTime.exists_lt`), and adjacency-matrix construction
   (`ComputableInPolyTime.build_bool_list`) over the active-slot encoding in
   `Papers.arxiv_2602_11773.SlotEncoding` and `Papers.arxiv_2602_11773.FinReduction` to prove
   `ComputableInPolyTime encodeSigma2ThreeSAT encodeDirectedClique reductionInstance`.
2. **Many-one reduction and Theorem 3
   (`polyTimeManyOneReducible_sigma2DistinctThreeSAT_directedClique`,
   `directedClique_isSigma2PComplete`, `main_theorem_nonvacuity_witnesses`)**:
   combines `computableInPolyTime_reductionInstance` and
   `mem_sigma2DistinctThreeSATLanguage_iff_reductionInstance` to establish
   `PolyTimeManyOneReducible` from `Computability.sigma2DistinctThreeSATLanguage` to
   `Computability.directedCliqueLanguage`, pairs with
   `Computability.directedCliqueLanguage_inSigma2P` and
   `Computability.IsSigma2PHard.of_sigma2DistinctThreeSAT_reducible` to obtain Theorem 3, and
   exhibits concrete yes- and no-witnesses.

## Main declarations

- `Papers.arxiv_2602_11773.computableInPolyTime_reductionInstance`
- `Papers.arxiv_2602_11773.polyTimeManyOneReducible_sigma2DistinctThreeSAT_directedClique`
- `Papers.arxiv_2602_11773.directedClique_isSigma2PComplete`
- `Papers.arxiv_2602_11773.main_theorem_nonvacuity_witnesses`

## Source correspondence

- `directed_clique.tex` (`arXiv:2602.11773v1`, Section 2,
  lines 229–232 and 347–416):
  - Theorem 3: `directedClique_isSigma2PComplete`, proved via
    `polyTimeManyOneReducible_sigma2DistinctThreeSAT_directedClique`,
    `computableInPolyTime_reductionInstance`, and
    `mem_sigma2DistinctThreeSATLanguage_iff_reductionInstance`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_11773

open Computability

section PolyTimeCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private abbrev PU (ea : α → List αΓ) (f : α → ℕ) := ComputableInPolyTime ea unaryUnit f

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : PU ea f) (hg : PU ea g) : PU ea (fun x ↦ f x + g x) :=
  (ComputableInPolyTime.prodMk hf hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : PU ea f) (hg : PU ea g) : PU ea (fun x ↦ f x - g x) :=
  (ComputableInPolyTime.prodMk hf hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : PU ea f) (hg : PU ea g) : PU ea (fun x ↦ f x * g x) :=
  (ComputableInPolyTime.prodMk hf hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : PU ea f) (hg : PU ea g) : PU ea (fun x ↦ f x / g x) :=
  (ComputableInPolyTime.prodMk hf hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : PU ea f) (hg : PU ea g) : PU ea (fun x ↦ f x % g x) :=
  (ComputableInPolyTime.prodMk hf hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : PU ea f) (hg : PU ea g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (ComputableInPolyTime.prodMk hf hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : PU ea f) (hg : PU ea g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (ComputableInPolyTime.prodMk hf hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : PU ea f) (hg : PU ea g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (ComputableInPolyTime.prodMk hf hg).comp computableInPolyTime_eq_unary

private lemma pappend_gen [Finite βΓ] {f g : α → List βΓ}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) f)
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ f x ++ g x) := by
  have hcat : ComputableInPolyTime
      (encodeProdList (id : List βΓ → List βΓ) (id : List βΓ → List βΓ))
      (id : List βΓ → List βΓ) (fun p : List βΓ × List βΓ ↦ p.1 ++ p.2) :=
    (computableInPolyTime_map (Sum.elim id id : βΓ ⊕ βΓ → βΓ)).reencode fun ⟨_, _⟩ ↦ by
      simp [encodeProdList_apply, Function.comp_def]
  exact (hf.prodMk hg).comp hcat

private lemma poly_litVarNat [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance} {fk fp : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ) (hk : PU ea fk) (hp : PU ea fp) :
    PU ea (fun x ↦ litVarNat (fΦ x) (fk x) (fp x)) := by
  have hpair := (hΦ.comp computableInPolyTime_sigma2ToThreeSAT).prodMk hk
  exact ComputableInPolyTime.ite (peq hp (pconst 0)) (hpair.comp computableInPolyTime_clauseLit1Var)
    (ComputableInPolyTime.ite (peq hp (pconst 1)) (hpair.comp computableInPolyTime_clauseLit2Var)
      (hpair.comp computableInPolyTime_clauseLit3Var))

private lemma poly_litPolBool [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance} {fk fp : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ) (hk : PU ea fk) (hp : PU ea fp) :
    ComputableInPolyTime ea encodeBool (fun x ↦ litPolBool (fΦ x) (fk x) (fp x)) := by
  have hpair := (hΦ.comp computableInPolyTime_sigma2ToThreeSAT).prodMk hk
  exact ComputableInPolyTime.ite (peq hp (pconst 0)) (hpair.comp computableInPolyTime_clauseLit1Pol)
    (ComputableInPolyTime.ite (peq hp (pconst 1)) (hpair.comp computableInPolyTime_clauseLit2Pol)
      (hpair.comp computableInPolyTime_clauseLit3Pol))

private lemma poly_isXOccNat [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance} {fk fp : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ) (hk : PU ea fk) (hp : PU ea fp) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isXOccNat (fΦ x) (fk x) (fp x)) :=
  plt (poly_litVarNat hΦ hk hp) (hΦ.comp computableInPolyTime_numX_sigma2)

private lemma poly_isCopyPairNat [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance}
    {fk₁ fp₁ fk₂ fp₂ : α → ℕ} (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ)
    (hk₁ : PU ea fk₁) (hp₁ : PU ea fp₁) (hk₂ : PU ea fk₂) (hp₂ : PU ea fp₂) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ isCopyPairNat (fΦ x) (fk₁ x) (fp₁ x) (fk₂ x) (fp₂ x)) :=
  (((plt hk₁ hk₂).and (poly_isXOccNat hΦ hk₁ hp₁)).and (poly_isXOccNat hΦ hk₂ hp₂)).and
    (peq (poly_litVarNat hΦ hk₁ hp₁) (poly_litVarNat hΦ hk₂ hp₂))

private lemma poly_validBinCode [Finite αΓ] {ft fr : α → ℕ} (ht : PU ea ft) (hr : PU ea fr) :
    ComputableInPolyTime ea encodeBool (fun x ↦ validBinCode (ft x) (fr x)) := by
  have hq := pdiv hr ht; have hi := pmod hr ht
  exact (((plt hq (pconst 4)).and (peq hi (pconst 0))).or
    ((peq hq (pconst 4)).and (plt hi (psub ht (pconst 2))))).or
    (((peq hq (pconst 5)).or (peq hq (pconst 6))).and (plt hi (psub ht (pconst 1))))

private lemma poly_validCopyCode [Finite αΓ] {ft fr : α → ℕ} (ht : PU ea ft) (hr : PU ea fr) :
    ComputableInPolyTime ea encodeBool (fun x ↦ validCopyCode (ft x) (fr x)) := by
  have hq := pdiv hr ht; have hi := pmod hr ht
  exact ((plt hq (pconst 7)).and (poly_validBinCode ht hr)).or
    (((ple (pconst 7) hq).and (plt hq (pconst 11))).and (plt hi (psub ht (pconst 3))))

private lemma poly_reductionTarget [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance}
    (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ reductionTarget (fΦ x)) :=
  psub (pmul (pconst 2) (hΦ.comp computableInPolyTime_numClauses_sigma2)) (pconst 1)

private lemma poly_xSlotLimit [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance}
    (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ) : PU ea (fun x ↦ xSlotLimit (fΦ x)) :=
  pmul (pmul (pconst 3) (hΦ.comp computableInPolyTime_numClauses_sigma2))
    (pmul (pconst 7) (poly_reductionTarget hΦ))

private lemma poly_ySlotLimit [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance}
    (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ) : PU ea (fun x ↦ ySlotLimit (fΦ x)) :=
  padd (poly_xSlotLimit hΦ) (pmul (pconst 6) (hΦ.comp computableInPolyTime_numClauses_sigma2))

private lemma poly_slotBound [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance}
    (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ) : PU ea (fun x ↦ slotBound (fΦ x)) :=
  have h3c := pmul (pconst 3) (hΦ.comp computableInPolyTime_numClauses_sigma2)
  padd (poly_ySlotLimit hΦ) (pmul (pmul h3c h3c) (pmul (pconst 11) (poly_reductionTarget hΦ)))

private lemma poly_isActiveSlot [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance} {fs : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ) (hs : PU ea fs) :
    ComputableInPolyTime ea encodeBool (fun x ↦ isActiveSlot (fΦ x) (fs x)) := by
  have h3c := pmul (pconst 3) (hΦ.comp computableInPolyTime_numClauses_sigma2)
  have ht := poly_reductionTarget hΦ
  have h7t := pmul (pconst 7) ht; have h11t := pmul (pconst 11) ht
  have hxLim := poly_xSlotLimit hΦ; have hyLim := poly_ySlotLimit hΦ
  have hkpX := pdiv hs h7t; have hkpY := pdiv (psub hs hxLim) (pconst 2)
  have hu := psub hs hyLim; have hpair := pdiv hu h11t
  have hkp1 := pdiv hpair h3c; have hkp2 := pmod hpair h3c
  exact ComputableInPolyTime.ite (plt hs hxLim)
    ((poly_isXOccNat hΦ (pdiv hkpX (pconst 3)) (pmod hkpX (pconst 3))).and
      (poly_validBinCode ht (pmod hs h7t)))
    (ComputableInPolyTime.ite (plt hs hyLim)
      (poly_isXOccNat hΦ (pdiv hkpY (pconst 3)) (pmod hkpY (pconst 3))).not
      (ComputableInPolyTime.ite (plt hs (poly_slotBound hΦ))
        ((poly_isCopyPairNat hΦ (pdiv hkp1 (pconst 3)) (pmod hkp1 (pconst 3))
            (pdiv hkp2 (pconst 3)) (pmod hkp2 (pconst 3))).and
          (poly_validCopyCode ht (pmod hu h11t)))
        (pconst false)))

private lemma poly_binCodeAdj [Finite αΓ] {ft fr₁ fr₂ : α → ℕ}
    (ht : PU ea ft) (hr₁ : PU ea fr₁) (hr₂ : PU ea fr₂) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binCodeAdj (ft x) (fr₁ x) (fr₂ x)) := by
  have hq₁ := pdiv hr₁ ht; have hi₁ := pmod hr₁ ht
  have hq₂ := pdiv hr₂ ht; have hi₂ := pmod hr₂ ht; have hne := (peq hi₁ hi₂).not
  exact (((((((((((((((peq hq₁ (pconst 0)).and (peq hq₂ (pconst 1))).or
    ((peq hq₁ (pconst 2)).and (peq hq₂ (pconst 0)))).or
    ((peq hq₁ (pconst 1)).and (peq hq₂ (pconst 3)))).or
    ((peq hq₁ (pconst 3)).and (peq hq₂ (pconst 2)))).or
    ((peq hq₁ (pconst 1)).and (peq hq₂ (pconst 2)))).or
    ((peq hq₁ (pconst 2)).and (peq hq₂ (pconst 1)))).or
    ((peq hq₁ (pconst 4)).and (plt hq₂ (pconst 3)))).or
    ((plt hq₁ (pconst 3)).and (peq hq₂ (pconst 4)))).or
    (((peq hq₁ (pconst 4)).and (peq hq₂ (pconst 4))).and hne)).or
    ((peq hq₁ (pconst 5)).and ((peq hq₂ (pconst 1)).or (peq hq₂ (pconst 3))))).or
    (((peq hq₁ (pconst 1)).or (peq hq₁ (pconst 3))).and (peq hq₂ (pconst 5)))).or
    (((peq hq₁ (pconst 5)).and (peq hq₂ (pconst 5))).and hne)).or
    ((peq hq₁ (pconst 6)).and ((peq hq₂ (pconst 2)).or (peq hq₂ (pconst 3))))).or
    (((peq hq₁ (pconst 2)).or (peq hq₁ (pconst 3))).and (peq hq₂ (pconst 6)))).or
    (((peq hq₁ (pconst 6)).and (peq hq₂ (pconst 6))).and hne)

private lemma poly_portMidCodeAdj [Finite αΓ] {ft fr₁ fr₂ : α → ℕ}
    (ht : PU ea ft) (hr₁ : PU ea fr₁) (hr₂ : PU ea fr₂) :
    ComputableInPolyTime ea encodeBool (fun x ↦ portMidCodeAdj (ft x) (fr₁ x) (fr₂ x)) := by
  have hq₁ := pdiv hr₁ ht; have hq₂ := pdiv hr₂ ht
  exact (((peq hq₁ (pconst 0)).and (plt hq₂ (pconst 3))).or
    ((peq hq₁ (pconst 1)).and ((peq hq₂ (pconst 0)).or (peq hq₂ (pconst 2))))).or
    ((peq hq₁ (pconst 2)).and ((peq hq₂ (pconst 0)).or (peq hq₂ (pconst 1))))

private lemma poly_copyLeftCodeAdj [Finite αΓ] {ft fr₁ fr₂ : α → ℕ}
    (ht : PU ea ft) (hr₁ : PU ea fr₁) (hr₂ : PU ea fr₂) :
    ComputableInPolyTime ea encodeBool (fun x ↦ copyLeftCodeAdj (ft x) (fr₁ x) (fr₂ x)) := by
  have hq₁ := pdiv hr₁ ht; have hq₂ := pdiv hr₂ ht
  exact (((plt hq₂ (pconst 7)).and (poly_portMidCodeAdj ht hr₁ hr₂)).or
    (((peq hq₁ (pconst 0)).or (peq hq₁ (pconst 1))).and (peq hq₂ (pconst 7)))).or
    (((peq hq₁ (pconst 0)).or (peq hq₁ (pconst 2))).and (peq hq₂ (pconst 8)))

private lemma poly_copyRightCodeAdj [Finite αΓ] {ft fr₁ fr₂ : α → ℕ}
    (ht : PU ea ft) (hr₁ : PU ea fr₁) (hr₂ : PU ea fr₂) :
    ComputableInPolyTime ea encodeBool (fun x ↦ copyRightCodeAdj (ft x) (fr₁ x) (fr₂ x)) := by
  have hq₁ := pdiv hr₁ ht; have hq₂ := pdiv hr₂ ht
  exact (((plt hq₂ (pconst 7)).and (poly_portMidCodeAdj ht hr₁ hr₂)).or
    (((peq hq₁ (pconst 0)).or (peq hq₁ (pconst 1))).and (peq hq₂ (pconst 9)))).or
    (((peq hq₁ (pconst 0)).or (peq hq₁ (pconst 2))).and (peq hq₂ (pconst 10)))

private lemma poly_copyIntCodeAdj [Finite αΓ] {ft fr₁ fr₂ : α → ℕ}
    (ht : PU ea ft) (hr₁ : PU ea fr₁) (hr₂ : PU ea fr₂) :
    ComputableInPolyTime ea encodeBool (fun x ↦ copyIntCodeAdj (ft x) (fr₁ x) (fr₂ x)) := by
  have hq₁ := pdiv hr₁ ht; have hi₁ := pmod hr₁ ht
  have hq₂ := pdiv hr₂ ht; have hi₂ := pmod hr₂ ht
  exact (((((((plt hq₁ (pconst 7)).and (plt hq₂ (pconst 7))).and (poly_binCodeAdj ht hr₁ hr₂)).or
    ((((ple (pconst 7) hq₁).and (plt hq₁ (pconst 11))).and (peq hq₁ hq₂)).and
      (peq hi₁ hi₂).not)).or
    (((peq hq₁ (pconst 0)).or (peq hq₁ (pconst 2))).and
      ((peq hq₂ (pconst 7)).or (peq hq₂ (pconst 9))))).or
    (((peq hq₁ (pconst 7)).or (peq hq₁ (pconst 9))).and
      ((peq hq₂ (pconst 0)).or (peq hq₂ (pconst 2))))).or
    (((peq hq₁ (pconst 0)).or (peq hq₁ (pconst 1))).and
      ((peq hq₂ (pconst 8)).or (peq hq₂ (pconst 10))))).or
    (((peq hq₁ (pconst 8)).or (peq hq₁ (pconst 10))).and
      ((peq hq₂ (pconst 0)).or (peq hq₂ (pconst 1))))

private lemma poly_slotInGroup [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance} {fs : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ) (hs : PU ea fs) :
    ComputableInPolyTime ea encodeBool (fun x ↦ slotInGroup (fΦ x) (fs x)) := by
  have ht := poly_reductionTarget hΦ; have h7t := pmul (pconst 7) ht
  have hkp := pdiv hs h7t; have hq := pdiv (pmod hs h7t) ht
  have hpol := poly_litPolBool hΦ (pdiv hkp (pconst 3)) (pmod hkp (pconst 3))
  exact ComputableInPolyTime.ite (plt hs (poly_xSlotLimit hΦ))
    (((peq hq (pconst 0)).or (hpol.and (peq hq (pconst 2)))).or (hpol.not.and (peq hq (pconst 1))))
    (plt hs (poly_ySlotLimit hΦ))

private lemma poly_slotGroupKP [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance} {fs : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ) (hs : PU ea fs) :
    PU ea (fun x ↦ slotGroupKP (fΦ x) (fs x)) :=
  ComputableInPolyTime.ite (plt hs (poly_xSlotLimit hΦ))
    (pdiv hs (pmul (pconst 7) (poly_reductionTarget hΦ)))
    (pdiv (psub hs (poly_xSlotLimit hΦ)) (pconst 2))

private lemma poly_slotAdj [Finite αΓ] {fΦ : α → Sigma2ThreeSATInstance} {fs₁ fs₂ : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeSigma2ThreeSAT fΦ) (hs₁ : PU ea fs₁) (hs₂ : PU ea fs₂) :
    ComputableInPolyTime ea encodeBool (fun x ↦ slotAdj (fΦ x) (fs₁ x) (fs₂ x)) := by
  have h3c := pmul (pconst 3) (hΦ.comp computableInPolyTime_numClauses_sigma2)
  have ht := poly_reductionTarget hΦ
  have h7t := pmul (pconst 7) ht; have h11t := pmul (pconst 11) ht
  have hxLim := poly_xSlotLimit hΦ; have hyLim := poly_ySlotLimit hΦ
  have hinX₁ := plt hs₁ hxLim; have hinX₂ := plt hs₂ hxLim
  have hinY₁ := hinX₁.not.and (plt hs₁ hyLim); have hinY₂ := hinX₂.not.and (plt hs₂ hyLim)
  have hinC₁ := (plt hs₁ hyLim).not; have hinC₂ := (plt hs₂ hyLim).not
  have hxkp₁ := pdiv hs₁ h7t; have hxr₁ := pmod hs₁ h7t
  have hxkp₂ := pdiv hs₂ h7t; have hxr₂ := pmod hs₂ h7t
  have hykp₁ := pdiv (psub hs₁ hxLim) (pconst 2); have hyb₁ := pmod (psub hs₁ hxLim) (pconst 2)
  have hykp₂ := pdiv (psub hs₂ hxLim) (pconst 2); have hyb₂ := pmod (psub hs₂ hxLim) (pconst 2)
  have hcp₁ := pdiv (psub hs₁ hyLim) h11t; have hcr₁ := pmod (psub hs₁ hyLim) h11t
  have hcp₂ := pdiv (psub hs₂ hyLim) h11t; have hcr₂ := pmod (psub hs₂ hyLim) h11t
  have hcl₁ := pdiv hcp₁ h3c; have hcrg₁ := pmod hcp₁ h3c
  have hcl₂ := pdiv hcp₂ h3c; have hcrg₂ := pmod hcp₂ h3c
  have hgad : ComputableInPolyTime ea encodeBool (fun x ↦ slotGadgetAdj (fΦ x) (fs₁ x) (fs₂ x)) :=
    (((((((hinX₁.and hinX₂).and (peq hxkp₁ hxkp₂)).and (poly_binCodeAdj ht hxr₁ hxr₂)).or
      (((hinY₁.and hinY₂).and (peq hykp₁ hykp₂)).and (peq hyb₁ hyb₂).not)).or
      ((hinX₁.and hinC₂).and
        (((peq hxkp₁ hcl₂).and (poly_copyLeftCodeAdj ht hxr₁ hcr₂)).or
          ((peq hxkp₁ hcrg₂).and (poly_copyRightCodeAdj ht hxr₁ hcr₂))))).or
      ((hinC₁.and hinX₂).and
        (((peq hxkp₂ hcl₁).and (poly_copyLeftCodeAdj ht hxr₂ hcr₁)).or
          ((peq hxkp₂ hcrg₁).and (poly_copyRightCodeAdj ht hxr₂ hcr₁))))).or
      (((hinC₁.and hinC₂).and (peq hcp₁ hcp₂)).and (poly_copyIntCodeAdj ht hcr₁ hcr₂)))
  have hkp₁ := poly_slotGroupKP hΦ hs₁; have hkp₂ := poly_slotGroupKP hΦ hs₂
  have hk₁ := pdiv hkp₁ (pconst 3); have hp₁ := pmod hkp₁ (pconst 3)
  have hk₂ := pdiv hkp₂ (pconst 3); have hp₂ := pmod hkp₂ (pconst 3)
  have hcross : ComputableInPolyTime ea encodeBool (fun x ↦ slotCrossAdj (fΦ x) (fs₁ x) (fs₂ x)) :=
    ((((poly_slotInGroup hΦ hs₁).and (poly_slotInGroup hΦ hs₂)).and (peq hk₁ hk₂).not).and
      ((peq (poly_litVarNat hΦ hk₁ hp₁) (poly_litVarNat hΦ hk₂ hp₂)).not.or
        ((poly_litPolBool hΦ hk₁ hp₁).beq_bool (poly_litPolBool hΦ hk₂ hp₂))))
  exact hgad.or hcross

end PolyTimeCombinators

private lemma encodeFinDigraph_finReductionDigraph_eq (Φ : Sigma2ThreeSATInstance) :
    Digraph.encodeFinDigraph ⟨N Φ, finReductionDigraph Φ⟩ =
      (List.range (N Φ * N Φ)).map fun e ↦
        (List.range (slotBound Φ)).any fun s₁ ↦
          isActiveSlot Φ s₁ &&
            decide (((List.range s₁).filter (isActiveSlot Φ)).length = e / N Φ) &&
            (List.range (slotBound Φ)).any fun s₂ ↦
              isActiveSlot Φ s₂ &&
                decide (((List.range s₂).filter (isActiveSlot Φ)).length = e % N Φ) &&
                slotAdj Φ s₁ s₂ := by
  have hdec : ∀ {P : Prop} {d : Decidable P}, @decide P d = true ↔ P :=
    fun {_} {d} ↦ by cases d with | isFalse h | isTrue h => simp [decide, h]
  refine List.ext_getElem (by simp) fun e he _ ↦ ?_
  rw [Digraph.length_encodeFinDigraph] at he
  have hNpos : 0 < N Φ := by by_contra h0; simp [show N Φ = 0 by omega] at he
  let i : Fin (N Φ) := ⟨e / N Φ, (Nat.div_lt_iff_lt_mul hNpos).mpr he⟩
  let j : Fin (N Φ) := ⟨e % N Φ, Nat.mod_lt e hNpos⟩
  have he_eq : i.1 * N Φ + j.1 = e := by
    dsimp only [i, j]; rw [Nat.mul_comm]; exact Nat.div_add_mod e (N Φ)
  have hget := Digraph.encodeFinDigraph_getElem ⟨N Φ, finReductionDigraph Φ⟩ i j
  simp only [he_eq] at hget
  rw [hget, List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  rw [hdec, finReductionDigraph_adj_def]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hadj
    exact ⟨(activeSlots Φ)[i.1]'i.2, activeSlots_getElem_lt Φ i,
      ⟨activeSlots_getElem_active Φ i,
        ((filter_range_getElem_iff (isActiveSlot Φ) (slotBound Φ) i.1
          ((activeSlots Φ)[i.1]'i.2) (activeSlots_getElem_lt Φ i)).mp ⟨i.2, rfl⟩).2⟩,
      (activeSlots Φ)[j.1]'j.2, activeSlots_getElem_lt Φ j,
      ⟨activeSlots_getElem_active Φ j,
        ((filter_range_getElem_iff (isActiveSlot Φ) (slotBound Φ) j.1
          ((activeSlots Φ)[j.1]'j.2) (activeSlots_getElem_lt Φ j)).mp ⟨j.2, rfl⟩).2⟩,
      hadj⟩
  · rintro ⟨s₁, hs₁, ⟨hact₁, hcnt₁⟩, s₂, hs₂, ⟨hact₂, hcnt₂⟩, hadj⟩
    have heq₁ : (activeSlots Φ)[i.1]'i.2 = s₁ :=
      ((filter_range_getElem_iff (isActiveSlot Φ) (slotBound Φ) i.1 s₁ hs₁).mpr
        ⟨hact₁, hcnt₁⟩).choose_spec
    have heq₂ : (activeSlots Φ)[j.1]'j.2 = s₂ :=
      ((filter_range_getElem_iff (isActiveSlot Φ) (slotBound Φ) j.1 s₂ hs₂).mpr
        ⟨hact₂, hcnt₂⟩).choose_spec
    exact heq₁.symm ▸ heq₂.symm ▸ hadj

/-- `reductionInstance` is computable in deterministic polynomial time under
`(encodeSigma2ThreeSAT, encodeDirectedClique)`. -/
theorem computableInPolyTime_reductionInstance :
    ComputableInPolyTime encodeSigma2ThreeSAT encodeDirectedClique reductionInstance := by
  have hB : ComputableInPolyTime encodeSigma2ThreeSAT unaryUnit slotBound :=
    poly_slotBound (computableInPolyTime_id encodeSigma2ThreeSAT)
  have hN : ComputableInPolyTime encodeSigma2ThreeSAT unaryUnit N :=
    (hB.count_lt (poly_isActiveSlot pfst psnd)).of_eq fun _ ↦ rfl
  let encE := encodeProdList encodeSigma2ThreeSAT unaryUnit
  let encS1 := encodeProdList encE unaryUnit
  let encS2 := encodeProdList encS1 unaryUnit
  have hS1_Φ : ComputableInPolyTime encS1 encodeSigma2ThreeSAT (fun p ↦ p.1.1) := pfst.comp pfst
  have hS2_Φ : ComputableInPolyTime encS2 encodeSigma2ThreeSAT (fun p ↦ p.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hS2_e : ComputableInPolyTime encS2 unaryUnit (fun p ↦ p.1.1.2) := pfst.comp (pfst.comp psnd)
  have hS2_s1 : ComputableInPolyTime encS2 unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hS2_s2 : ComputableInPolyTime encS2 unaryUnit (fun p ↦ p.2) := psnd
  have hcnt1 : ComputableInPolyTime encS1 unaryUnit
      (fun p ↦ ((List.range p.2).filter (isActiveSlot p.1.1)).length) :=
    psnd.count_lt (poly_isActiveSlot (pfst.comp (pfst.comp pfst)) psnd)
  have hcnt2 : ComputableInPolyTime encS2 unaryUnit
      (fun p ↦ ((List.range p.2).filter (isActiveSlot p.1.1.1)).length) :=
    hS2_s2.count_lt (poly_isActiveSlot (pfst.comp hS2_Φ) psnd)
  have hinner : ComputableInPolyTime encS1 encodeBool
      (fun p ↦ (List.range (slotBound p.1.1)).any fun s₂ ↦
        isActiveSlot p.1.1 s₂ &&
          decide (((List.range s₂).filter (isActiveSlot p.1.1)).length = p.1.2 % N p.1.1) &&
          slotAdj p.1.1 p.2 s₂) :=
    (hS1_Φ.comp hB).exists_lt
      (((poly_isActiveSlot hS2_Φ hS2_s2).and
        (peq hcnt2 (pmod hS2_e (hS2_Φ.comp hN)))).and
        (poly_slotAdj hS2_Φ hS2_s1 hS2_s2))
  have hbit : ComputableInPolyTime encE encodeBool
      (fun p ↦ (List.range (slotBound p.1)).any fun s₁ ↦
        isActiveSlot p.1 s₁ &&
          decide (((List.range s₁).filter (isActiveSlot p.1)).length = p.2 / N p.1) &&
          (List.range (slotBound p.1)).any fun s₂ ↦
            isActiveSlot p.1 s₂ &&
              decide (((List.range s₂).filter (isActiveSlot p.1)).length = p.2 % N p.1) &&
              slotAdj p.1 s₁ s₂) :=
    (pfst.comp hB).exists_lt
      (((poly_isActiveSlot hS1_Φ psnd).and
        (peq hcnt1 (pdiv (pfst.comp psnd) (hS1_Φ.comp hN)))).and hinner)
  have hgraph : ComputableInPolyTime encodeSigma2ThreeSAT (id : List Bool → List Bool)
      (fun Φ ↦ Digraph.encodeFinDigraph ⟨N Φ, finReductionDigraph Φ⟩) :=
    ((pmul hN hN).build_bool_list hbit).of_eq fun Φ ↦
      (encodeFinDigraph_finReductionDigraph_eq Φ).symm
  have hgraphInl : ComputableInPolyTime encodeSigma2ThreeSAT
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun Φ ↦ (Digraph.encodeFinDigraph ⟨N Φ, finReductionDigraph Φ⟩).map Sum.inl) :=
    hgraph.comp (computableInPolyTime_map Sum.inl)
  have hinr : ComputableInPolyTime unaryUnit (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun t ↦ (unaryUnit t).map Sum.inr) :=
    (computableInPolyTime_map (Sum.inr : Unit → Bool ⊕ Unit)).reencode fun _ ↦ rfl
  have htInr : ComputableInPolyTime encodeSigma2ThreeSAT
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun Φ ↦ (unaryUnit (reductionTarget Φ)).map Sum.inr) :=
    (poly_reductionTarget (computableInPolyTime_id encodeSigma2ThreeSAT)).comp hinr
  have hcond : ComputableInPolyTime encodeSigma2ThreeSAT encodeBool
      (fun Φ ↦ decide Φ.IsDistinctVar && decide (6 < Φ.clauses.length)) :=
    computableInPolyTime_isDistinctVar_sigma2.and
      (plt (pconst 6) computableInPolyTime_numClauses_sigma2)
  have hfallback : ComputableInPolyTime encodeSigma2ThreeSAT
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun _ ↦ encodeDirectedClique (Digraph.cycTournamentFinThreeInst.1, 1)) :=
    pconst (encodeDirectedClique (Digraph.cycTournamentFinThreeInst.1, 1))
  refine (ComputableInPolyTime.ite hcond (pappend_gen hgraphInl htInr) hfallback).of_encode_eq
    fun Φ ↦ ?_
  rw [reductionInstance_def]
  cases h : decide Φ.IsDistinctVar && decide (6 < Φ.clauses.length)
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte, encodeDirectedClique_apply]

/-- Polynomial-time many-one reduction from `sigma2DistinctThreeSATLanguage` to
`directedCliqueLanguage`. -/
theorem polyTimeManyOneReducible_sigma2DistinctThreeSAT_directedClique :
    PolyTimeManyOneReducible encodeSigma2ThreeSAT encodeDirectedClique
      sigma2DistinctThreeSATLanguage directedCliqueLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨reductionInstance, computableInPolyTime_reductionInstance,
      mem_sigma2DistinctThreeSATLanguage_iff_reductionInstance⟩

/-- `DirectedClique` (`Computability.directedCliqueLanguage`) is $\Sigma_2^{\mathrm{P}}$-complete
under `Computability.encodeDirectedClique`. -/
theorem directedClique_isSigma2PComplete :
    IsSigma2PComplete encodeDirectedClique directedCliqueLanguage :=
  isSigma2PComplete_iff.mpr
    ⟨directedCliqueLanguage_inSigma2P,
      IsSigma2PHard.of_sigma2DistinctThreeSAT_reducible
        polyTimeManyOneReducible_sigma2DistinctThreeSAT_directedClique⟩

/-- Concrete yes- and no-witnesses for `reductionInstance`: `satWitnessSigma2DistinctThreeSAT`
maps into `directedCliqueLanguage` and `unsatWitnessSigma2DistinctThreeSAT` maps outside
`directedCliqueLanguage`. -/
theorem main_theorem_nonvacuity_witnesses :
    ∃ Φ₁ Φ₂ : Sigma2ThreeSATInstance,
      Φ₁ ∈ sigma2DistinctThreeSATLanguage ∧
      reductionInstance Φ₁ ∈ directedCliqueLanguage ∧
      Φ₂ ∉ sigma2DistinctThreeSATLanguage ∧
      reductionInstance Φ₂ ∉ directedCliqueLanguage := by
  refine ⟨satWitnessSigma2DistinctThreeSAT, unsatWitnessSigma2DistinctThreeSAT,
    satWitnessSigma2DistinctThreeSAT_mem, ?_, ?_, ?_⟩
  · exact (mem_sigma2DistinctThreeSATLanguage_iff_reductionInstance _).mp
      satWitnessSigma2DistinctThreeSAT_mem
  · intro hmem; exact unsatWitnessSigma2DistinctThreeSAT_not_mem hmem.1
  · intro hmem
    exact unsatWitnessSigma2DistinctThreeSAT_not_mem
      ((mem_sigma2DistinctThreeSATLanguage_iff_reductionInstance _).mpr hmem).1

end Papers.arxiv_2602_11773
