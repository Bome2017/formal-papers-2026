module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Balbiani, Çigdem Gencer, "Four
   intuitionistic modal connectives", arXiv:2606.07348 (v1), https://arxiv.org/abs/2606.07348.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Lattice.Bounded
public import Papers.arxiv_2606_07348.Syntax
import Mathlib.Tactic

/-!
# Hilbert-Style Axiomatization of Intuitionistic Modal Logics with Four Modal Connectives

This module formalizes the Hilbert-style axiomatization of intuitionistic modal logics (IMLs)
over signed formulas $\mathbf{SFo}$, their soundness with respect to relational frame classes,
syntactic duality of IMLs and the minimal logic $\mathbf{L}_{\min}$, derived inference rules and
theorem schemas, logic extensions $\mathbf{L} \odot G$, and consistency characterizations, in
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.07348».ruleR1Pos`–`Papers.«arxiv-2606.07348».ruleR8Neg`,
  `Papers.«arxiv-2606.07348».imlRules`: The 16 inference rules
  $(\mathbf{R}1^\pm)$–$(\mathbf{R}8^\pm)$ and their duality invariance under $\mathtt{tr}$.
* `Papers.«arxiv-2606.07348».axiomF1Pos`–`Papers.«arxiv-2606.07348».axiomF12Neg`,
  `Papers.«arxiv-2606.07348».imlAxioms`: The signed axiom schemas
  $(\mathbf{F}1^\pm)$–$(\mathbf{F}12^\pm)$ and their duality invariance under $\mathtt{tr}$.
* `Papers.«arxiv-2606.07348».IsIML`: Predicate characterizing intuitionistic modal logics as sets of
  signed formulas containing `imlAxioms`, closed under uniform substitution, and closed under every
  rule in `imlRules`, together with polymorphic schema eliminators `IsIML.r1Pos`–`IsIML.r8Neg` and
  `IsIML.f1Pos`–`IsIML.f12Neg`.
* `Papers.«arxiv-2606.07348».isIML_trSet_iff`: Syntactic duality invariance of IMLs.
* `Papers.«arxiv-2606.07348».isIML_logicOfClass`: Soundness theorem establishing that
  $\mathtt{Log}(\mathcal{C})$ is an IML for every class $\mathcal{C}$ of relational frames.
* `Papers.«arxiv-2606.07348».L_min`, `Papers.«arxiv-2606.07348».isIML_L_min`,
  `Papers.«arxiv-2606.07348».isDualSet_L_min`: The least intuitionistic modal logic
  $\mathbf{L}_{\min}$ and its syntactic self-duality.
* `Papers.«arxiv-2606.07348».IsIML.f13Pos`–`Papers.«arxiv-2606.07348».IsIML.f24Neg`: Derived rules
  and derived theorem schemas $(\mathbf{F}13^\pm)$–$(\mathbf{F}24^\pm)$ holding in every IML.
* `Papers.«arxiv-2606.07348».extendIML`, `Papers.«arxiv-2606.07348».extendIMLSingle`,
  `Papers.«arxiv-2606.07348».isDualSet_extendIML`: The least IML extension $\mathbf{L} \odot G$
  containing $\mathbf{L} \cup G$ and preservation of duality.
* `Papers.«arxiv-2606.07348».IsConsistent`, `Papers.«arxiv-2606.07348».IsIML.isConsistent_tfae`,
  `Papers.«arxiv-2606.07348».isConsistent_L_min`: Consistency of IMLs, equivalent characterizations,
  and consistency of $\mathbf{L}_{\min}$.

## Source correspondence

* Section 7 (`\label{section:hilbert:style:axiomatization}`, lines 3198–4330):
  Table 2 (`\label{table:rules}`), Table 3 (`\label{table:axioms}`), Proposition 34
  (`\label{proposition:soundness}`), Proposition 35, Table 4
  (`\label{table:formulas:for:Proposition:for:all:formulas:and:and:1}`), Proposition 36
  (`\label{Proposition:for:all:formulas:and:and:2:axioms}`), Proposition 37
  (`\label{Proposition:about:dual:IML}`), and Proposition 38.
-/

@[expose] public section

namespace Papers.arxiv_2606_07348

/-! ### Section 7.1: Inference rules $(\mathbf{R}1^\pm)$–$(\mathbf{R}8^\pm)$ (Table 2) -/

/-- Positive modus ponens rule $(\mathbf{R}1^+)$:
$\frac{(+, p), (+, p \rightharpoonup q)}{(+, q)}$. -/
def ruleR1Pos : InferenceRule :=
  ⟨[(.pos, Formula.var 0), (.pos, (Formula.var 0).imp (Formula.var 1))], (.pos, Formula.var 1)⟩
/-- Negative co-modus ponens rule $(\mathbf{R}1^-)$:
$\frac{(-, p), (-, p \leftharpoondown q)}{(-, q)}$. -/
def ruleR1Neg : InferenceRule :=
  ⟨[(.neg, Formula.var 0), (.neg, (Formula.var 0).coimp (Formula.var 1))], (.neg, Formula.var 1)⟩
/-- Positive conversion rule $(\mathbf{R}2^+)$:
$\frac{(-, p \leftharpoondown q)}{(+, q \rightharpoonup p)}$. -/
def ruleR2Pos : InferenceRule :=
  ⟨[(.neg, (Formula.var 0).coimp (Formula.var 1))], (.pos, (Formula.var 1).imp (Formula.var 0))⟩
/-- Negative conversion rule $(\mathbf{R}2^-)$:
$\frac{(+, p \rightharpoonup q)}{(-, q \leftharpoondown p)}$. -/
def ruleR2Neg : InferenceRule :=
  ⟨[(.pos, (Formula.var 0).imp (Formula.var 1))], (.neg, (Formula.var 1).coimp (Formula.var 0))⟩
/-- Positive $\lozenge$-monotonicity rule $(\mathbf{R}3^+)$:
$\frac{(+, p \rightharpoonup q)}{(+, \lozenge p \rightharpoonup \lozenge q)}$. -/
def ruleR3Pos : InferenceRule :=
  ⟨[(.pos, (Formula.var 0).imp (Formula.var 1))],
   (.pos, (Formula.var 0).dia.imp (Formula.var 1).dia)⟩
/-- Negative $\square$-co-monotonicity rule $(\mathbf{R}3^-)$:
$\frac{(-, p \leftharpoondown q)}{(-, \square p \leftharpoondown \square q)}$. -/
def ruleR3Neg : InferenceRule :=
  ⟨[(.neg, (Formula.var 0).coimp (Formula.var 1))],
   (.neg, (Formula.var 0).box.coimp (Formula.var 1).box)⟩
/-- Positive $\square$-necessitation rule $(\mathbf{R}4^+)$:
$\frac{(+, p)}{(+, \square p)}$. -/
def ruleR4Pos : InferenceRule := ⟨[(.pos, Formula.var 0)], (.pos, (Formula.var 0).box)⟩
/-- Negative $\lozenge$-co-necessitation rule $(\mathbf{R}4^-)$:
$\frac{(-, p)}{(-, \lozenge p)}$. -/
def ruleR4Neg : InferenceRule := ⟨[(.neg, Formula.var 0)], (.neg, (Formula.var 0).dia)⟩
/-- Positive $\blacklozenge$-monotonicity rule $(\mathbf{R}5^+)$:
$\frac{(+, p \rightharpoonup q)}{(+, \blacklozenge p \rightharpoonup \blacklozenge q)}$. -/
def ruleR5Pos : InferenceRule :=
  ⟨[(.pos, (Formula.var 0).imp (Formula.var 1))],
   (.pos, (Formula.var 0).bdia.imp (Formula.var 1).bdia)⟩
/-- Negative $\blacksquare$-co-monotonicity rule $(\mathbf{R}5^-)$:
$\frac{(-, p \leftharpoondown q)}{(-, \blacksquare p \leftharpoondown \blacksquare q)}$. -/
def ruleR5Neg : InferenceRule :=
  ⟨[(.neg, (Formula.var 0).coimp (Formula.var 1))],
   (.neg, (Formula.var 0).bbox.coimp (Formula.var 1).bbox)⟩
/-- Positive $\blacksquare$-necessitation rule $(\mathbf{R}6^+)$:
$\frac{(+, p)}{(+, \blacksquare p)}$. -/
def ruleR6Pos : InferenceRule := ⟨[(.pos, Formula.var 0)], (.pos, (Formula.var 0).bbox)⟩
/-- Negative $\blacklozenge$-co-necessitation rule $(\mathbf{R}6^-)$:
$\frac{(-, p)}{(-, \blacklozenge p)}$. -/
def ruleR6Neg : InferenceRule := ⟨[(.neg, Formula.var 0)], (.neg, (Formula.var 0).bdia)⟩
/-- Positive $\blacksquare/\blacklozenge$-disjunction rule $(\mathbf{R}7^+)$:
$\frac{(+, p \vee q)}{(+, \blacksquare p \curlyvee \blacklozenge q)}$. -/
def ruleR7Pos : InferenceRule :=
  ⟨[(.pos, (Formula.var 0).or (Formula.var 1))],
   (.pos, (Formula.var 0).bbox.curlyOr (Formula.var 1).bdia)⟩
/-- Negative $\blacklozenge/\blacksquare$-conjunction rule $(\mathbf{R}7^-)$:
$\frac{(-, p \wedge q)}{(-, \blacklozenge p \curlywedge \blacksquare q)}$. -/
def ruleR7Neg : InferenceRule :=
  ⟨[(.neg, (Formula.var 0).and (Formula.var 1))],
   (.neg, (Formula.var 0).bdia.curlyAnd (Formula.var 1).bbox)⟩
/-- Positive Přenosil interaction rule $(\mathbf{R}8^+)$:
$\frac{(+, \lozenge p \rightharpoonup q \vee \square r)}{(+, \lozenge p \rightharpoonup q \vee
\lozenge(p \wedge r))}$. -/
def ruleR8Pos : InferenceRule :=
  ⟨[(.pos, (Formula.var 0).dia.imp ((Formula.var 1).or (Formula.var 2).box))],
   (.pos, (Formula.var 0).dia.imp ((Formula.var 1).or ((Formula.var 0).and (Formula.var 2)).dia))⟩
/-- Negative Přenosil interaction rule $(\mathbf{R}8^-)$:
$\frac{(-, \square p \leftharpoondown q \wedge \lozenge r)}{(-, \square p \leftharpoondown q \wedge
\square(p \vee r))}$. -/
def ruleR8Neg : InferenceRule :=
  ⟨[(.neg, (Formula.var 0).box.coimp ((Formula.var 1).and (Formula.var 2).dia))],
   (.neg, (Formula.var 0).box.coimp ((Formula.var 1).and ((Formula.var 0).or (Formula.var 2)).box))⟩

@[simp] theorem tr_ruleR1Pos : ruleR1Pos.tr = ruleR1Neg := rfl
@[simp] theorem tr_ruleR1Neg : ruleR1Neg.tr = ruleR1Pos := rfl
@[simp] theorem tr_ruleR2Pos : ruleR2Pos.tr = ruleR2Neg := rfl
@[simp] theorem tr_ruleR2Neg : ruleR2Neg.tr = ruleR2Pos := rfl
@[simp] theorem tr_ruleR3Pos : ruleR3Pos.tr = ruleR3Neg := rfl
@[simp] theorem tr_ruleR3Neg : ruleR3Neg.tr = ruleR3Pos := rfl
@[simp] theorem tr_ruleR4Pos : ruleR4Pos.tr = ruleR4Neg := rfl
@[simp] theorem tr_ruleR4Neg : ruleR4Neg.tr = ruleR4Pos := rfl
@[simp] theorem tr_ruleR5Pos : ruleR5Pos.tr = ruleR5Neg := rfl
@[simp] theorem tr_ruleR5Neg : ruleR5Neg.tr = ruleR5Pos := rfl
@[simp] theorem tr_ruleR6Pos : ruleR6Pos.tr = ruleR6Neg := rfl
@[simp] theorem tr_ruleR6Neg : ruleR6Neg.tr = ruleR6Pos := rfl
@[simp] theorem tr_ruleR7Pos : ruleR7Pos.tr = ruleR7Neg := rfl
@[simp] theorem tr_ruleR7Neg : ruleR7Neg.tr = ruleR7Pos := rfl
@[simp] theorem tr_ruleR8Pos : ruleR8Pos.tr = ruleR8Neg := rfl
@[simp] theorem tr_ruleR8Neg : ruleR8Neg.tr = ruleR8Pos := rfl

/-- The set of 16 Hilbert-style inference rules $(\mathbf{R}1^\pm)$–$(\mathbf{R}8^\pm)$ defining
intuitionistic modal logics. -/
def imlRules : Set InferenceRule :=
  {ruleR1Pos, ruleR1Neg, ruleR2Pos, ruleR2Neg, ruleR3Pos, ruleR3Neg, ruleR4Pos, ruleR4Neg,
   ruleR5Pos, ruleR5Neg, ruleR6Pos, ruleR6Neg, ruleR7Pos, ruleR7Neg, ruleR8Pos, ruleR8Neg}

/-- The set `imlRules` of inference rules is invariant under the syntactic dual translation
$\mathtt{tr}$. -/
theorem mem_imlRules_tr_iff {r : InferenceRule} : r.tr ∈ imlRules ↔ r ∈ imlRules := by
  have h : ∀ s : InferenceRule, s ∈ imlRules → s.tr ∈ imlRules := by
    rintro s (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [imlRules]
  exact ⟨fun hr ↦ by simpa using h r.tr hr, h r⟩

/-! ### Section 7.2: Axiom schemas $(\mathbf{F}1^\pm)$–$(\mathbf{F}12^\pm)$ (Table 3) -/

/-- Positive self-distribution axiom $(\mathbf{F}1^+)$. -/
def axiomF1Pos : SignedFormula :=
  (.pos, ((Formula.var 0).imp ((Formula.var 1).imp (Formula.var 2))).imp
    (((Formula.var 0).imp (Formula.var 1)).imp ((Formula.var 0).imp (Formula.var 2))))
/-- Negative dual self-distribution axiom $(\mathbf{F}1^-)$. -/
def axiomF1Neg : SignedFormula :=
  (.neg, ((Formula.var 0).coimp ((Formula.var 1).coimp (Formula.var 2))).coimp
    (((Formula.var 0).coimp (Formula.var 1)).coimp ((Formula.var 0).coimp (Formula.var 2))))
/-- Positive weakening axiom $(\mathbf{F}2^+)$: $(+, p \rightharpoonup (q \rightharpoonup p))$. -/
def axiomF2Pos : SignedFormula := (.pos, (Formula.var 0).imp ((Formula.var 1).imp (Formula.var 0)))
/-- Negative dual weakening axiom $(\mathbf{F}2^-)$:
$(-, p \leftharpoondown (q \leftharpoondown p))$. -/
def axiomF2Neg : SignedFormula :=
  (.neg, (Formula.var 0).coimp ((Formula.var 1).coimp (Formula.var 0)))
/-- Positive conjunction introduction axiom $(\mathbf{F}3^+)$ (first schema). -/
def axiomF3Pos : SignedFormula :=
  (.pos, (Formula.var 0).imp ((Formula.var 1).imp ((Formula.var 0).and (Formula.var 1))))
/-- Alias for the conjunction introduction schema of $(\mathbf{F}3^+)$. -/
abbrev axiomF3PosIntro : SignedFormula := axiomF3Pos
/-- Positive left conjunction elimination axiom $(\mathbf{F}3^+)$ (second schema). -/
def axiomF3PosLeft : SignedFormula := (.pos, ((Formula.var 0).and (Formula.var 1)).imp (.var 0))
/-- Positive right conjunction elimination axiom $(\mathbf{F}3^+)$ (third schema). -/
def axiomF3PosRight : SignedFormula := (.pos, ((Formula.var 0).and (Formula.var 1)).imp (.var 1))
/-- Negative disjunction co-introduction axiom $(\mathbf{F}3^-)$ (first schema). -/
def axiomF3Neg : SignedFormula :=
  (.neg, (Formula.var 0).coimp ((Formula.var 1).coimp ((Formula.var 0).or (Formula.var 1))))
/-- Alias for the disjunction co-introduction schema of $(\mathbf{F}3^-)$. -/
abbrev axiomF3NegIntro : SignedFormula := axiomF3Neg
/-- Negative left disjunction co-elimination axiom $(\mathbf{F}3^-)$ (second schema). -/
def axiomF3NegLeft : SignedFormula := (.neg, ((Formula.var 0).or (Formula.var 1)).coimp (.var 0))
/-- Negative right disjunction co-elimination axiom $(\mathbf{F}3^-)$ (third schema). -/
def axiomF3NegRight : SignedFormula := (.neg, ((Formula.var 0).or (Formula.var 1)).coimp (.var 1))
/-- Positive disjunction elimination axiom $(\mathbf{F}4^+)$. -/
def axiomF4Pos : SignedFormula :=
  (.pos, ((Formula.var 0).imp (Formula.var 2)).imp
    (((Formula.var 1).imp (Formula.var 2)).imp
      (((Formula.var 0).or (Formula.var 1)).imp (Formula.var 2))))
/-- Negative conjunction co-elimination axiom $(\mathbf{F}4^-)$. -/
def axiomF4Neg : SignedFormula :=
  (.neg, ((Formula.var 0).coimp (Formula.var 2)).coimp
    (((Formula.var 1).coimp (Formula.var 2)).coimp
      (((Formula.var 0).and (Formula.var 1)).coimp (Formula.var 2))))
/-- Positive verum axiom $(\mathbf{F}5^+)$: $(+, \top)$. -/
def axiomF5Pos : SignedFormula := (.pos, .top)
/-- Negative falsum axiom $(\mathbf{F}5^-)$: $(-, \bot)$. -/
def axiomF5Neg : SignedFormula := (.neg, .bot)
/-- Positive Heyting-Brouwer interaction axiom $(\mathbf{F}6^+)$. -/
def axiomF6Pos : SignedFormula :=
  (.pos, (((Formula.var 0).imp (Formula.var 1)).and (Formula.var 2)).imp
    (((Formula.var 0).coimp (Formula.var 2)).or (Formula.var 1)))
/-- Negative Heyting-Brouwer interaction axiom $(\mathbf{F}6^-)$. -/
def axiomF6Neg : SignedFormula :=
  (.neg, (((Formula.var 0).coimp (Formula.var 1)).or (Formula.var 2)).coimp
    (((Formula.var 0).imp (Formula.var 2)).and (Formula.var 1)))
/-- Positive nullary $\lozenge$-normality axiom $(\mathbf{F}7^+)$: $(+, {\rceil}\lozenge\bot)$. -/
def axiomF7Pos : SignedFormula := (.pos, Formula.bot.dia.rneg)
/-- Negative nullary $\square$-co-normality axiom $(\mathbf{F}7^-)$:
$(-, {\lfloor}\square\top)$. -/
def axiomF7Neg : SignedFormula := (.neg, Formula.top.box.lneg)
/-- Positive $\square$-distribution axiom $(\mathbf{F}8^+)$. -/
def axiomF8Pos : SignedFormula :=
  (.pos, ((Formula.var 0).imp (Formula.var 1)).box.imp
    ((Formula.var 0).box.imp (Formula.var 1).box))
/-- Negative $\lozenge$-co-distribution axiom $(\mathbf{F}8^-)$. -/
def axiomF8Neg : SignedFormula :=
  (.neg, ((Formula.var 0).coimp (Formula.var 1)).dia.coimp
    ((Formula.var 0).dia.coimp (Formula.var 1).dia))
/-- Positive $\square$-to-$\blacksquare$ inclusion axiom $(\mathbf{F}9^+)$:
$(+, \square p \rightharpoonup \blacksquare p)$. -/
def axiomF9Pos : SignedFormula := (.pos, (Formula.var 0).box.imp (Formula.var 0).bbox)
/-- Negative $\lozenge$-to-$\blacklozenge$ co-inclusion axiom $(\mathbf{F}9^-)$:
$(-, \lozenge p \leftharpoondown \blacklozenge p)$. -/
def axiomF9Neg : SignedFormula := (.neg, (Formula.var 0).dia.coimp (Formula.var 0).bdia)
/-- Positive $\square/\blacklozenge$-distribution axiom $(\mathbf{F}10^+)$. -/
def axiomF10Pos : SignedFormula :=
  (.pos, ((Formula.var 0).imp (Formula.var 1)).box.imp
    ((Formula.var 0).bdia.imp (Formula.var 1).bdia))
/-- Negative $\lozenge/\blacksquare$-co-distribution axiom $(\mathbf{F}10^-)$. -/
def axiomF10Neg : SignedFormula :=
  (.neg, ((Formula.var 0).coimp (Formula.var 1)).dia.coimp
    ((Formula.var 0).bbox.coimp (Formula.var 1).bbox))
/-- Positive $\blacklozenge$-disjunction interaction axiom $(\mathbf{F}11^+)$. -/
def axiomF11Pos : SignedFormula :=
  (.pos, ((Formula.var 0).or (Formula.var 1)).bdia.imp
    ((Formula.var 0).dia.curlyOr (Formula.var 1).bdia))
/-- Negative $\blacksquare$-conjunction interaction axiom $(\mathbf{F}11^-)$. -/
def axiomF11Neg : SignedFormula :=
  (.neg, ((Formula.var 0).and (Formula.var 1)).bbox.coimp
    ((Formula.var 0).box.curlyAnd (Formula.var 1).bbox))
/-- Positive $\square/\blacksquare/\blacklozenge$-interaction axiom $(\mathbf{F}12^+)$. -/
def axiomF12Pos : SignedFormula :=
  (.pos, (Formula.var 0).box.imp
    (((Formula.var 1).coimp (Formula.var 0)).bbox.curlyOr (Formula.var 1).bdia))
/-- Negative $\lozenge/\blacklozenge/\blacksquare$-interaction axiom $(\mathbf{F}12^-)$. -/
def axiomF12Neg : SignedFormula :=
  (.neg, (Formula.var 0).dia.coimp
    (((Formula.var 1).imp (Formula.var 0)).bdia.curlyAnd (Formula.var 1).bbox))

@[simp] theorem tr_axiomF1Pos : axiomF1Pos.tr = axiomF1Neg := rfl
@[simp] theorem tr_axiomF1Neg : axiomF1Neg.tr = axiomF1Pos := rfl
@[simp] theorem tr_axiomF2Pos : axiomF2Pos.tr = axiomF2Neg := rfl
@[simp] theorem tr_axiomF2Neg : axiomF2Neg.tr = axiomF2Pos := rfl
@[simp] theorem tr_axiomF3Pos : axiomF3Pos.tr = axiomF3Neg := rfl
@[simp] theorem tr_axiomF3Neg : axiomF3Neg.tr = axiomF3Pos := rfl
@[simp] theorem tr_axiomF3PosLeft : axiomF3PosLeft.tr = axiomF3NegLeft := rfl
@[simp] theorem tr_axiomF3NegLeft : axiomF3NegLeft.tr = axiomF3PosLeft := rfl
@[simp] theorem tr_axiomF3PosRight : axiomF3PosRight.tr = axiomF3NegRight := rfl
@[simp] theorem tr_axiomF3NegRight : axiomF3NegRight.tr = axiomF3PosRight := rfl
@[simp] theorem tr_axiomF4Pos : axiomF4Pos.tr = axiomF4Neg := rfl
@[simp] theorem tr_axiomF4Neg : axiomF4Neg.tr = axiomF4Pos := rfl
@[simp] theorem tr_axiomF5Pos : axiomF5Pos.tr = axiomF5Neg := rfl
@[simp] theorem tr_axiomF5Neg : axiomF5Neg.tr = axiomF5Pos := rfl
@[simp] theorem tr_axiomF6Pos : axiomF6Pos.tr = axiomF6Neg := rfl
@[simp] theorem tr_axiomF6Neg : axiomF6Neg.tr = axiomF6Pos := rfl
@[simp] theorem tr_axiomF7Pos : axiomF7Pos.tr = axiomF7Neg := rfl
@[simp] theorem tr_axiomF7Neg : axiomF7Neg.tr = axiomF7Pos := rfl
@[simp] theorem tr_axiomF8Pos : axiomF8Pos.tr = axiomF8Neg := rfl
@[simp] theorem tr_axiomF8Neg : axiomF8Neg.tr = axiomF8Pos := rfl
@[simp] theorem tr_axiomF9Pos : axiomF9Pos.tr = axiomF9Neg := rfl
@[simp] theorem tr_axiomF9Neg : axiomF9Neg.tr = axiomF9Pos := rfl
@[simp] theorem tr_axiomF10Pos : axiomF10Pos.tr = axiomF10Neg := rfl
@[simp] theorem tr_axiomF10Neg : axiomF10Neg.tr = axiomF10Pos := rfl
@[simp] theorem tr_axiomF11Pos : axiomF11Pos.tr = axiomF11Neg := rfl
@[simp] theorem tr_axiomF11Neg : axiomF11Neg.tr = axiomF11Pos := rfl
@[simp] theorem tr_axiomF12Pos : axiomF12Pos.tr = axiomF12Neg := rfl
@[simp] theorem tr_axiomF12Neg : axiomF12Neg.tr = axiomF12Pos := rfl

/-- The set of signed axiom schemas $(\mathbf{F}1^\pm)$–$(\mathbf{F}12^\pm)$ defining
intuitionistic modal logics. -/
def imlAxioms : Set SignedFormula :=
  {axiomF1Pos, axiomF1Neg, axiomF2Pos, axiomF2Neg,
   axiomF3Pos, axiomF3PosLeft, axiomF3PosRight,
   axiomF3Neg, axiomF3NegLeft, axiomF3NegRight,
   axiomF4Pos, axiomF4Neg, axiomF5Pos, axiomF5Neg,
   axiomF6Pos, axiomF6Neg, axiomF7Pos, axiomF7Neg,
   axiomF8Pos, axiomF8Neg, axiomF9Pos, axiomF9Neg,
   axiomF10Pos, axiomF10Neg, axiomF11Pos, axiomF11Neg,
   axiomF12Pos, axiomF12Neg}

/-- The set `imlAxioms` of signed axioms is invariant under the syntactic dual translation
$\mathtt{tr}$. -/
theorem mem_imlAxioms_tr_iff {φ : SignedFormula} : φ.tr ∈ imlAxioms ↔ φ ∈ imlAxioms := by
  have h : ∀ ψ : SignedFormula, ψ ∈ imlAxioms → ψ.tr ∈ imlAxioms := by
    rintro ψ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [imlAxioms]
  exact ⟨fun hφ ↦ by simpa using h φ.tr hφ, h φ⟩

/-- The set of axioms `imlAxioms` is a dual set of signed formulas. -/
@[simp] theorem isDualSet_imlAxioms : IsDualSet imlAxioms := by
  rw [isDualSet_iff]; intro φ; exact mem_imlAxioms_tr_iff.symm

/-! ### Section 7.3: Intuitionistic modal logics (`IsIML`) and polymorphic schema eliminators -/

/-- A set $L \subseteq \mathbf{SFo}$ of signed formulas is an intuitionistic modal logic (IML) if it
contains all axioms in `imlAxioms`, is closed under uniform substitution, and is closed under every
inference rule in `imlRules`. -/
def IsIML (L : Set SignedFormula) : Prop :=
  imlAxioms ⊆ L ∧ IsSubstClosed L ∧ ∀ r ∈ imlRules, IsClosedUnderRule L r

/-- Auxiliary 3-variable substitution mapping $0 \mapsto A$, $1 \mapsto B$, and $n+2 \mapsto C$. -/
def subst3 (A B C : Formula) : Atom → Formula
  | 0 => A
  | 1 => B
  | _ + 2 => C

@[simp] theorem subst3_zero (A B C : Formula) : subst3 A B C 0 = A := rfl
@[simp] theorem subst3_one (A B C : Formula) : subst3 A B C 1 = B := rfl
@[simp] theorem subst3_two (A B C : Formula) : subst3 A B C 2 = C := rfl

namespace IsIML

variable {L : Set SignedFormula}

theorem axioms_subset (hL : IsIML L) : imlAxioms ⊆ L := hL.1
theorem isSubstClosed (hL : IsIML L) : IsSubstClosed L := hL.2.1
theorem isClosedUnderRule (hL : IsIML L) {r : InferenceRule} (hr : r ∈ imlRules) :
    IsClosedUnderRule L r := hL.2.2 r hr

theorem applyUnaryRule (hL : IsIML L) {r : InferenceRule} (hr : r ∈ imlRules)
    (A B C : Formula) {φ : SignedFormula} (hp : r.premises = [φ])
    (h : (φ.1, φ.2.subst (subst3 A B C)) ∈ L) :
    (r.conclusion.1, r.conclusion.2.subst (subst3 A B C)) ∈ L :=
  hL.isClosedUnderRule hr (subst3 A B C)
    (by rw [hp]; intro _ hφ; rw [List.mem_singleton] at hφ; exact hφ ▸ h)

/-- Schema eliminator for rule $(\mathbf{R}1^+)$ in any IML $L$. -/
theorem r1Pos (hL : IsIML L) (A B : Formula)
    (hA : (.pos, A) ∈ L) (hAB : (.pos, A.imp B) ∈ L) : (.pos, B) ∈ L :=
  hL.isClosedUnderRule (by simp [imlRules] : ruleR1Pos ∈ imlRules) (subst3 A B .top) (by
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact hA
    · rw [List.mem_singleton.mp hφ]; exact hAB)

/-- Schema eliminator for rule $(\mathbf{R}1^-)$ in any IML $L$. -/
theorem r1Neg (hL : IsIML L) (A B : Formula)
    (hA : (.neg, A) ∈ L) (hAB : (.neg, A.coimp B) ∈ L) : (.neg, B) ∈ L :=
  hL.isClosedUnderRule (by simp [imlRules] : ruleR1Neg ∈ imlRules) (subst3 A B .top) (by
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact hA
    · rw [List.mem_singleton.mp hφ]; exact hAB)

/-- Schema eliminator for rule $(\mathbf{R}2^+)$ in any IML $L$. -/
theorem r2Pos (hL : IsIML L) (A B : Formula) (h : (.neg, A.coimp B) ∈ L) : (.pos, B.imp A) ∈ L :=
  hL.applyUnaryRule (r := ruleR2Pos) (by simp [imlRules]) A B .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}2^-)$ in any IML $L$. -/
theorem r2Neg (hL : IsIML L) (A B : Formula) (h : (.pos, A.imp B) ∈ L) : (.neg, B.coimp A) ∈ L :=
  hL.applyUnaryRule (r := ruleR2Neg) (by simp [imlRules]) A B .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}3^+)$ in any IML $L$. -/
theorem r3Pos (hL : IsIML L) (A B : Formula) (h : (.pos, A.imp B) ∈ L) :
    (.pos, A.dia.imp B.dia) ∈ L :=
  hL.applyUnaryRule (r := ruleR3Pos) (by simp [imlRules]) A B .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}3^-)$ in any IML $L$. -/
theorem r3Neg (hL : IsIML L) (A B : Formula) (h : (.neg, A.coimp B) ∈ L) :
    (.neg, A.box.coimp B.box) ∈ L :=
  hL.applyUnaryRule (r := ruleR3Neg) (by simp [imlRules]) A B .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}4^+)$ in any IML $L$. -/
theorem r4Pos (hL : IsIML L) (A : Formula) (h : (.pos, A) ∈ L) : (.pos, A.box) ∈ L :=
  hL.applyUnaryRule (r := ruleR4Pos) (by simp [imlRules]) A .top .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}4^-)$ in any IML $L$. -/
theorem r4Neg (hL : IsIML L) (A : Formula) (h : (.neg, A) ∈ L) : (.neg, A.dia) ∈ L :=
  hL.applyUnaryRule (r := ruleR4Neg) (by simp [imlRules]) A .top .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}5^+)$ in any IML $L$. -/
theorem r5Pos (hL : IsIML L) (A B : Formula) (h : (.pos, A.imp B) ∈ L) :
    (.pos, A.bdia.imp B.bdia) ∈ L :=
  hL.applyUnaryRule (r := ruleR5Pos) (by simp [imlRules]) A B .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}5^-)$ in any IML $L$. -/
theorem r5Neg (hL : IsIML L) (A B : Formula) (h : (.neg, A.coimp B) ∈ L) :
    (.neg, A.bbox.coimp B.bbox) ∈ L :=
  hL.applyUnaryRule (r := ruleR5Neg) (by simp [imlRules]) A B .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}6^+)$ in any IML $L$. -/
theorem r6Pos (hL : IsIML L) (A : Formula) (h : (.pos, A) ∈ L) : (.pos, A.bbox) ∈ L :=
  hL.applyUnaryRule (r := ruleR6Pos) (by simp [imlRules]) A .top .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}6^-)$ in any IML $L$. -/
theorem r6Neg (hL : IsIML L) (A : Formula) (h : (.neg, A) ∈ L) : (.neg, A.bdia) ∈ L :=
  hL.applyUnaryRule (r := ruleR6Neg) (by simp [imlRules]) A .top .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}7^+)$ in any IML $L$. -/
theorem r7Pos (hL : IsIML L) (A B : Formula) (h : (.pos, A.or B) ∈ L) :
    (.pos, A.bbox.curlyOr B.bdia) ∈ L :=
  hL.applyUnaryRule (r := ruleR7Pos) (by simp [imlRules]) A B .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}7^-)$ in any IML $L$. -/
theorem r7Neg (hL : IsIML L) (A B : Formula) (h : (.neg, A.and B) ∈ L) :
    (.neg, A.bdia.curlyAnd B.bbox) ∈ L :=
  hL.applyUnaryRule (r := ruleR7Neg) (by simp [imlRules]) A B .top rfl h
/-- Schema eliminator for rule $(\mathbf{R}8^+)$ in any IML $L$. -/
theorem r8Pos (hL : IsIML L) (A B C : Formula)
    (h : (.pos, A.dia.imp (B.or C.box)) ∈ L) : (.pos, A.dia.imp (B.or (A.and C).dia)) ∈ L :=
  hL.applyUnaryRule (r := ruleR8Pos) (by simp [imlRules]) A B C rfl h
/-- Schema eliminator for rule $(\mathbf{R}8^-)$ in any IML $L$. -/
theorem r8Neg (hL : IsIML L) (A B C : Formula)
    (h : (.neg, A.box.coimp (B.and C.dia)) ∈ L) : (.neg, A.box.coimp (B.and (A.or C).box)) ∈ L :=
  hL.applyUnaryRule (r := ruleR8Neg) (by simp [imlRules]) A B C rfl h

/-- Schema instance of axiom $(\mathbf{F}1^+)$ in any IML $L$. -/
theorem f1Pos (hL : IsIML L) (A B C : Formula) :
    (.pos, (A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C))) ∈ L :=
  hL.isSubstClosed axiomF1Pos (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B C)
/-- Schema instance of axiom $(\mathbf{F}1^-)$ in any IML $L$. -/
theorem f1Neg (hL : IsIML L) (A B C : Formula) :
    (.neg, (A.coimp (B.coimp C)).coimp ((A.coimp B).coimp (A.coimp C))) ∈ L :=
  hL.isSubstClosed axiomF1Neg (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B C)
/-- Schema instance of axiom $(\mathbf{F}2^+)$ in any IML $L$. -/
theorem f2Pos (hL : IsIML L) (A B : Formula) : (.pos, A.imp (B.imp A)) ∈ L :=
  hL.isSubstClosed axiomF2Pos (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of axiom $(\mathbf{F}2^-)$ in any IML $L$. -/
theorem f2Neg (hL : IsIML L) (A B : Formula) : (.neg, A.coimp (B.coimp A)) ∈ L :=
  hL.isSubstClosed axiomF2Neg (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of the conjunction introduction part of $(\mathbf{F}3^+)$ in any IML $L$. -/
theorem f3PosIntro (hL : IsIML L) (A B : Formula) : (.pos, A.imp (B.imp (A.and B))) ∈ L :=
  hL.isSubstClosed axiomF3Pos (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of the left conjunction elimination part of $(\mathbf{F}3^+)$ in any IML $L$. -/
theorem f3PosLeft (hL : IsIML L) (A B : Formula) : (.pos, (A.and B).imp A) ∈ L :=
  hL.isSubstClosed axiomF3PosLeft (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of the right conjunction elimination part of $(\mathbf{F}3^+)$ in any
IML $L$. -/
theorem f3PosRight (hL : IsIML L) (A B : Formula) : (.pos, (A.and B).imp B) ∈ L :=
  hL.isSubstClosed axiomF3PosRight (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Combined schema instance for all three parts of $(\mathbf{F}3^+)$ in any IML $L$. -/
theorem f3Pos (hL : IsIML L) (A B : Formula) :
    (.pos, A.imp (B.imp (A.and B))) ∈ L ∧
    (.pos, (A.and B).imp A) ∈ L ∧ (.pos, (A.and B).imp B) ∈ L :=
  ⟨hL.f3PosIntro A B, hL.f3PosLeft A B, hL.f3PosRight A B⟩
/-- Schema instance of the disjunction co-introduction part of $(\mathbf{F}3^-)$ in any IML $L$. -/
theorem f3NegIntro (hL : IsIML L) (A B : Formula) : (.neg, A.coimp (B.coimp (A.or B))) ∈ L :=
  hL.isSubstClosed axiomF3Neg (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of the left disjunction co-elimination part of $(\mathbf{F}3^-)$ in any
IML $L$. -/
theorem f3NegLeft (hL : IsIML L) (A B : Formula) : (.neg, (A.or B).coimp A) ∈ L :=
  hL.isSubstClosed axiomF3NegLeft (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of the right disjunction co-elimination part of $(\mathbf{F}3^-)$ in any
IML $L$. -/
theorem f3NegRight (hL : IsIML L) (A B : Formula) : (.neg, (A.or B).coimp B) ∈ L :=
  hL.isSubstClosed axiomF3NegRight (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Combined schema instance for all three parts of $(\mathbf{F}3^-)$ in any IML $L$. -/
theorem f3Neg (hL : IsIML L) (A B : Formula) :
    (.neg, A.coimp (B.coimp (A.or B))) ∈ L ∧
    (.neg, (A.or B).coimp A) ∈ L ∧ (.neg, (A.or B).coimp B) ∈ L :=
  ⟨hL.f3NegIntro A B, hL.f3NegLeft A B, hL.f3NegRight A B⟩
/-- Schema instance of axiom $(\mathbf{F}4^+)$ in any IML $L$. -/
theorem f4Pos (hL : IsIML L) (A B C : Formula) :
    (.pos, (A.imp C).imp ((B.imp C).imp ((A.or B).imp C))) ∈ L :=
  hL.isSubstClosed axiomF4Pos (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B C)
/-- Schema instance of axiom $(\mathbf{F}4^-)$ in any IML $L$. -/
theorem f4Neg (hL : IsIML L) (A B C : Formula) :
    (.neg, (A.coimp C).coimp ((B.coimp C).coimp ((A.and B).coimp C))) ∈ L :=
  hL.isSubstClosed axiomF4Neg (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B C)
/-- Schema instance of axiom $(\mathbf{F}5^+)$ in any IML $L$. -/
theorem f5Pos (hL : IsIML L) : (.pos, .top) ∈ L :=
  hL.axioms_subset (by simp [imlAxioms] : axiomF5Pos ∈ imlAxioms)
/-- Schema instance of axiom $(\mathbf{F}5^-)$ in any IML $L$. -/
theorem f5Neg (hL : IsIML L) : (.neg, .bot) ∈ L :=
  hL.axioms_subset (by simp [imlAxioms] : axiomF5Neg ∈ imlAxioms)
/-- Schema instance of axiom $(\mathbf{F}6^+)$ in any IML $L$. -/
theorem f6Pos (hL : IsIML L) (A B C : Formula) :
    (.pos, ((A.imp B).and C).imp ((A.coimp C).or B)) ∈ L :=
  hL.isSubstClosed axiomF6Pos (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B C)
/-- Schema instance of axiom $(\mathbf{F}6^-)$ in any IML $L$. -/
theorem f6Neg (hL : IsIML L) (A B C : Formula) :
    (.neg, ((A.coimp B).or C).coimp ((A.imp C).and B)) ∈ L :=
  hL.isSubstClosed axiomF6Neg (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B C)
/-- Schema instance of axiom $(\mathbf{F}7^+)$ in any IML $L$. -/
theorem f7Pos (hL : IsIML L) : (.pos, Formula.bot.dia.rneg) ∈ L :=
  hL.axioms_subset (by simp [imlAxioms] : axiomF7Pos ∈ imlAxioms)
/-- Schema instance of axiom $(\mathbf{F}7^-)$ in any IML $L$. -/
theorem f7Neg (hL : IsIML L) : (.neg, Formula.top.box.lneg) ∈ L :=
  hL.axioms_subset (by simp [imlAxioms] : axiomF7Neg ∈ imlAxioms)
/-- Schema instance of axiom $(\mathbf{F}8^+)$ in any IML $L$. -/
theorem f8Pos (hL : IsIML L) (A B : Formula) :
    (.pos, (A.imp B).box.imp (A.box.imp B.box)) ∈ L :=
  hL.isSubstClosed axiomF8Pos (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of axiom $(\mathbf{F}8^-)$ in any IML $L$. -/
theorem f8Neg (hL : IsIML L) (A B : Formula) :
    (.neg, (A.coimp B).dia.coimp (A.dia.coimp B.dia)) ∈ L :=
  hL.isSubstClosed axiomF8Neg (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of axiom $(\mathbf{F}9^+)$ in any IML $L$. -/
theorem f9Pos (hL : IsIML L) (A : Formula) : (.pos, A.box.imp A.bbox) ∈ L :=
  hL.isSubstClosed axiomF9Pos (hL.axioms_subset (by simp [imlAxioms])) (subst3 A .top .top)
/-- Schema instance of axiom $(\mathbf{F}9^-)$ in any IML $L$. -/
theorem f9Neg (hL : IsIML L) (A : Formula) : (.neg, A.dia.coimp A.bdia) ∈ L :=
  hL.isSubstClosed axiomF9Neg (hL.axioms_subset (by simp [imlAxioms])) (subst3 A .top .top)
/-- Schema instance of axiom $(\mathbf{F}10^+)$ in any IML $L$. -/
theorem f10Pos (hL : IsIML L) (A B : Formula) :
    (.pos, (A.imp B).box.imp (A.bdia.imp B.bdia)) ∈ L :=
  hL.isSubstClosed axiomF10Pos (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of axiom $(\mathbf{F}10^-)$ in any IML $L$. -/
theorem f10Neg (hL : IsIML L) (A B : Formula) :
    (.neg, (A.coimp B).dia.coimp (A.bbox.coimp B.bbox)) ∈ L :=
  hL.isSubstClosed axiomF10Neg (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of axiom $(\mathbf{F}11^+)$ in any IML $L$. -/
theorem f11Pos (hL : IsIML L) (A B : Formula) :
    (.pos, (A.or B).bdia.imp (A.dia.curlyOr B.bdia)) ∈ L :=
  hL.isSubstClosed axiomF11Pos (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of axiom $(\mathbf{F}11^-)$ in any IML $L$. -/
theorem f11Neg (hL : IsIML L) (A B : Formula) :
    (.neg, (A.and B).bbox.coimp (A.box.curlyAnd B.bbox)) ∈ L :=
  hL.isSubstClosed axiomF11Neg (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of axiom $(\mathbf{F}12^+)$ in any IML $L$. -/
theorem f12Pos (hL : IsIML L) (A B : Formula) :
    (.pos, A.box.imp ((B.coimp A).bbox.curlyOr B.bdia)) ∈ L :=
  hL.isSubstClosed axiomF12Pos (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)
/-- Schema instance of axiom $(\mathbf{F}12^-)$ in any IML $L$. -/
theorem f12Neg (hL : IsIML L) (A B : Formula) :
    (.neg, A.dia.coimp ((B.imp A).bdia.curlyAnd B.bbox)) ∈ L :=
  hL.isSubstClosed axiomF12Neg (hL.axioms_subset (by simp [imlAxioms])) (subst3 A B .top)

end IsIML

/-! ### Section 7.4: Meta-duality of IMLs, Soundness (Proposition 34), and $\mathbf{L}_{\min}$ -/

/-- Closure under uniform substitution is preserved under the dual translation $\mathtt{tr}$. -/
theorem IsSubstClosed.trSet {G : Set SignedFormula} (hG : IsSubstClosed G) :
    IsSubstClosed (trSet G) := by
  intro φ hφ σ
  rw [mem_trSet_iff] at hφ ⊢
  change (φ.1.tr, (φ.2.subst σ).tr) ∈ G
  rw [Formula.tr_subst]
  exact hG φ.tr hφ (fun p ↦ (σ p).tr)

/-- Closure under an inference rule $r$ transfers to closure of $\mathtt{tr}(G)$ under
$\mathtt{tr}(r)$. -/
theorem IsClosedUnderRule.trSet {G : Set SignedFormula} {r : InferenceRule}
    (hr : IsClosedUnderRule G r) :
    IsClosedUnderRule (Papers.arxiv_2606_07348.trSet G) r.tr := by
  intro σ hprem
  rw [mem_trSet_iff]
  change (r.conclusion.1.tr.tr, (r.conclusion.2.tr.subst σ).tr) ∈ G
  rw [Sign.tr_tr, Formula.tr_subst, Formula.tr_tr]
  apply hr (fun p ↦ (σ p).tr)
  intro φ hφ
  have hmem : (φ.tr.1, φ.tr.2.subst σ) ∈ Papers.arxiv_2606_07348.trSet G :=
    hprem φ.tr (List.mem_map.mpr ⟨φ, hφ, rfl⟩)
  rw [mem_trSet_iff] at hmem
  change (φ.1.tr.tr, (φ.2.tr.subst σ).tr) ∈ G at hmem
  rwa [Sign.tr_tr, Formula.tr_subst, Formula.tr_tr] at hmem

/-- If $L$ is an intuitionistic modal logic, then its syntactic dual $\mathtt{tr}(L)$ is also an
intuitionistic modal logic. -/
theorem IsIML.trSet {L : Set SignedFormula} (hL : IsIML L) :
    IsIML (Papers.arxiv_2606_07348.trSet L) := by
  refine ⟨?_, hL.isSubstClosed.trSet, ?_⟩
  · intro φ hφ; rw [mem_trSet_iff]; exact hL.axioms_subset (mem_imlAxioms_tr_iff.mpr hφ)
  · intro r hr; rw [← InferenceRule.tr_tr r]
    exact (hL.isClosedUnderRule (mem_imlRules_tr_iff.mpr hr)).trSet

/-- A set of signed formulas $L$ is an IML if and only if $\mathtt{tr}(L)$ is an IML. -/
@[simp] theorem isIML_trSet_iff {L : Set SignedFormula} : IsIML (trSet L) ↔ IsIML L :=
  ⟨fun h ↦ by simpa using h.trSet, IsIML.trSet⟩

/-- Pullback of a valuation $V$ on frame $F$ along a uniform substitution $\sigma$. -/
def Valuation.subst {F : Frame} (V : Valuation F) (σ : Atom → Formula) : Valuation F where
  val p := {s : F.World | Satisfies ⟨F, V⟩ s (σ p)}
  isLeClosed _ _ _ hs hst := hs.mono hst

/-- Substitution lemma for formula satisfaction: $M, s \models \sigma(A)$ iff
$\langle F, \sigma^* V \rangle, s \models A$. -/
theorem satisfies_subst_iff (F : Frame) (V : Valuation F) (σ : Atom → Formula)
    (A : Formula) (s : F.World) :
    Satisfies ⟨F, V⟩ s (A.subst σ) ↔ Satisfies ⟨F, V.subst σ⟩ s A := by
  induction A generalizing s with
  | var p | top | bot => rfl
  | imp A B ihA ihB =>
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ or_congr (not_congr (ihA t)) (ihB t)
  | coimp A B ihA ihB =>
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr (not_congr (ihA t)) (ihB t)
  | or A B ihA ihB => exact or_congr (ihA s) (ihB s)
  | and A B ihA ihB => exact and_congr (ihA s) (ihB s)
  | dia A ihA =>
    exact exists_congr fun t ↦ and_congr_right fun _ ↦
      exists_congr fun u ↦ and_congr_right fun _ ↦ ihA u
  | box A ihA =>
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦
      forall_congr' fun u ↦ imp_congr_right fun _ ↦ ihA u
  | bdia A ihA =>
    exact forall_congr' fun t ↦ imp_congr_right fun _ ↦
      exists_congr fun u ↦ and_congr_right fun _ ↦ ihA u
  | bbox A ihA =>
    exact exists_congr fun t ↦ and_congr_right fun _ ↦
      forall_congr' fun u ↦ imp_congr_right fun _ ↦ ihA u

/-- Substitution lemma for signed formula satisfaction. -/
theorem satisfiesSigned_subst_iff (F : Frame) (V : Valuation F) (σ : Atom → Formula)
    (φ : SignedFormula) (s : F.World) :
    SatisfiesSigned ⟨F, V⟩ s (φ.1, φ.2.subst σ) ↔ SatisfiesSigned ⟨F, V.subst σ⟩ s φ := by
  rcases φ with ⟨α, A⟩; cases α <;> simp [satisfies_subst_iff]

/-- If a signed formula $\varphi$ is valid in a frame $F$, then every substitution instance of
$\varphi$ is valid in $F$. -/
theorem FrameValid.subst {F : Frame} {φ : SignedFormula} (h : FrameValid F φ)
    (σ : Atom → Formula) : FrameValid F (φ.1, φ.2.subst σ) := by
  intro V s; rw [satisfiesSigned_subst_iff]; exact h (V.subst σ) s

/-- The logic $\mathtt{Log}(\mathcal{C})$ of any class of frames is closed under uniform
substitution. -/
theorem isSubstClosed_logicOfClass (C : Set Frame) : IsSubstClosed (logicOfClass C) :=
  fun _ hφ σ F hF ↦ (hφ F hF).subst σ

private theorem frameValid_axiomF1Pos (F : Frame) : FrameValid F axiomF1Pos := by
  intro V; rw [axiomF1Pos, modelValid_pos_imp_iff]; intro s h1
  rw [satisfies_imp_iff] at h1 ⊢; intro t hst h2; rw [satisfies_imp_iff] at h2 ⊢; intro u htu hu0
  have h1u := h1 u (F.le_trans hst htu) hu0; rw [satisfies_imp_iff] at h1u
  exact h1u u (F.le_refl u) (h2 u htu hu0)
private theorem frameValid_axiomF2Pos (F : Frame) : FrameValid F axiomF2Pos := by
  intro V; rw [axiomF2Pos, modelValid_pos_imp_iff]; intro s h0
  rw [satisfies_imp_iff]; intro t hst _; exact h0.mono hst
private theorem frameValid_axiomF3Pos (F : Frame) : FrameValid F axiomF3Pos := by
  intro V; rw [axiomF3Pos, modelValid_pos_imp_iff]; intro s h0
  rw [satisfies_imp_iff]; intro t hst h1; exact ⟨h0.mono hst, h1⟩
private theorem frameValid_axiomF3PosLeft (F : Frame) : FrameValid F axiomF3PosLeft := by
  intro V; rw [axiomF3PosLeft, modelValid_pos_imp_iff]; intro _ h; exact h.1
private theorem frameValid_axiomF3PosRight (F : Frame) : FrameValid F axiomF3PosRight := by
  intro V; rw [axiomF3PosRight, modelValid_pos_imp_iff]; intro _ h; exact h.2
private theorem frameValid_axiomF4Pos (F : Frame) : FrameValid F axiomF4Pos := by
  intro V; rw [axiomF4Pos, modelValid_pos_imp_iff]; intro s h02
  rw [satisfies_imp_iff] at h02 ⊢; intro t hst h12; rw [satisfies_imp_iff] at h12 ⊢
  rintro u htu (hu0 | hu1)
  · exact h02 u (F.le_trans hst htu) hu0
  · exact h12 u htu hu1
private theorem frameValid_axiomF5Pos (F : Frame) : FrameValid F axiomF5Pos := fun _ _ ↦ trivial
private theorem frameValid_axiomF6Pos (F : Frame) : FrameValid F axiomF6Pos := by
  intro V; rw [axiomF6Pos, modelValid_pos_imp_iff]; rintro s ⟨h01, h2⟩
  rw [satisfies_imp_iff] at h01
  by_cases h0 : Satisfies ⟨F, V⟩ s (.var 0)
  · exact Or.inr (h01 s (F.le_refl s) h0)
  · exact Or.inl ⟨s, F.le_refl s, h0, h2⟩
private theorem frameValid_axiomF7Pos (F : Frame) : FrameValid F axiomF7Pos :=
  fun _ _ _ _ ↦ Or.inl fun ⟨_, _, _, _, h⟩ ↦ h
private theorem frameValid_axiomF8Pos (F : Frame) : FrameValid F axiomF8Pos := by
  intro V; rw [axiomF8Pos, modelValid_pos_imp_iff]; intro s hbox01
  rw [satisfies_imp_iff]; intro t hst hbox0 u htu v hruv
  have h01 := hbox01 u (F.le_trans hst htu) v hruv; rw [satisfies_imp_iff] at h01
  exact h01 v (F.le_refl v) (hbox0 u htu v hruv)
private theorem frameValid_axiomF9Pos (F : Frame) : FrameValid F axiomF9Pos := by
  intro V; rw [axiomF9Pos, modelValid_pos_imp_iff]; intro s hbox
  exact ⟨s, F.le_refl s, fun u hrsu ↦ hbox s (F.le_refl s) u hrsu⟩
private theorem frameValid_axiomF10Pos (F : Frame) : FrameValid F axiomF10Pos := by
  intro V; rw [axiomF10Pos, modelValid_pos_imp_iff]; intro s hbox01
  rw [satisfies_imp_iff]; intro t hst hbdia0 u htu; rcases hbdia0 u htu with ⟨v, hruv, hv0⟩
  have h01 := hbox01 u (F.le_trans hst htu) v hruv; rw [satisfies_imp_iff] at h01
  exact ⟨v, hruv, h01 v (F.le_refl v) hv0⟩
private theorem frameValid_axiomF11Pos (F : Frame) : FrameValid F axiomF11Pos := by
  intro V; rw [axiomF11Pos, modelValid_pos_imp_iff]; intro s hbdia
  change Satisfies ⟨F, V⟩ s
    (((Formula.var 0).dia.imp (Formula.var 1).bdia).imp (Formula.var 1).bdia)
  rw [satisfies_imp_iff]; intro t hst himp u htu; rw [satisfies_imp_iff] at himp
  rcases hbdia u (F.le_trans hst htu) with ⟨v, hruv, hv0 | hv1⟩
  · exact himp u htu ⟨u, F.le_refl u, v, hruv, hv0⟩ u (F.le_refl u)
  · exact ⟨v, hruv, hv1⟩
private theorem frameValid_axiomF12Pos (F : Frame) : FrameValid F axiomF12Pos := by
  intro V; rw [axiomF12Pos, modelValid_pos_imp_iff]; intro s hbox0
  change Satisfies ⟨F, V⟩ s
    ((((Formula.var 1).coimp (Formula.var 0)).bbox.imp (Formula.var 1).bdia).imp
      (Formula.var 1).bdia)
  rw [satisfies_imp_iff]; intro t hst himp u htu; rw [satisfies_imp_iff] at himp
  by_contra hnu; push Not at hnu
  have hbbox : Satisfies ⟨F, V⟩ u ((Formula.var 1).coimp (.var 0)).bbox :=
    ⟨u, F.le_refl u, fun v hruv ↦
      ⟨v, F.le_refl v, hnu v hruv, hbox0 u (F.le_trans hst htu) v hruv⟩⟩
  rcases himp u htu hbbox u (F.le_refl u) with ⟨v, hruv, hv1⟩; exact hnu v hruv hv1

/-- Every signed formula in `imlAxioms` is valid in every relational frame $F$. -/
theorem frameValid_of_mem_imlAxioms (F : Frame) {φ : SignedFormula} (hφ : φ ∈ imlAxioms) :
    FrameValid F φ := by
  rcases hφ with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact frameValid_axiomF1Pos F
  · simpa using (frameValid_iff_tr F axiomF1Neg).mpr (frameValid_axiomF1Pos F.tr)
  · exact frameValid_axiomF2Pos F
  · simpa using (frameValid_iff_tr F axiomF2Neg).mpr (frameValid_axiomF2Pos F.tr)
  · exact frameValid_axiomF3Pos F
  · exact frameValid_axiomF3PosLeft F
  · exact frameValid_axiomF3PosRight F
  · simpa using (frameValid_iff_tr F axiomF3Neg).mpr (frameValid_axiomF3Pos F.tr)
  · simpa using (frameValid_iff_tr F axiomF3NegLeft).mpr (frameValid_axiomF3PosLeft F.tr)
  · simpa using (frameValid_iff_tr F axiomF3NegRight).mpr (frameValid_axiomF3PosRight F.tr)
  · exact frameValid_axiomF4Pos F
  · simpa using (frameValid_iff_tr F axiomF4Neg).mpr (frameValid_axiomF4Pos F.tr)
  · exact frameValid_axiomF5Pos F
  · simpa using (frameValid_iff_tr F axiomF5Neg).mpr (frameValid_axiomF5Pos F.tr)
  · exact frameValid_axiomF6Pos F
  · simpa using (frameValid_iff_tr F axiomF6Neg).mpr (frameValid_axiomF6Pos F.tr)
  · exact frameValid_axiomF7Pos F
  · simpa using (frameValid_iff_tr F axiomF7Neg).mpr (frameValid_axiomF7Pos F.tr)
  · exact frameValid_axiomF8Pos F
  · simpa using (frameValid_iff_tr F axiomF8Neg).mpr (frameValid_axiomF8Pos F.tr)
  · exact frameValid_axiomF9Pos F
  · simpa using (frameValid_iff_tr F axiomF9Neg).mpr (frameValid_axiomF9Pos F.tr)
  · exact frameValid_axiomF10Pos F
  · simpa using (frameValid_iff_tr F axiomF10Neg).mpr (frameValid_axiomF10Pos F.tr)
  · exact frameValid_axiomF11Pos F
  · simpa using (frameValid_iff_tr F axiomF11Neg).mpr (frameValid_axiomF11Pos F.tr)
  · exact frameValid_axiomF12Pos F
  · simpa using (frameValid_iff_tr F axiomF12Neg).mpr (frameValid_axiomF12Pos F.tr)

private theorem isClosedUnderRule_frameValid_ruleR1Pos (F : Frame) :
    IsClosedUnderRule {φ | FrameValid F φ} ruleR1Pos := by
  intro σ hprem V
  have h0 : ModelValid ⟨F, V⟩ (.pos, σ 0) :=
    hprem (Sign.pos, Formula.var 0) (by simp [ruleR1Pos]) V
  have h01 : ModelValid ⟨F, V⟩ (.pos, (σ 0).imp (σ 1)) :=
    hprem (Sign.pos, (Formula.var 0).imp (Formula.var 1)) (by simp [ruleR1Pos]) V
  rw [modelValid_pos_imp_iff] at h01
  intro s; exact h01 s (h0 s)
private theorem isClosedUnderRule_frameValid_ruleR2Pos (F : Frame) :
    IsClosedUnderRule {φ | FrameValid F φ} ruleR2Pos := by
  intro σ hprem V
  have h : ModelValid ⟨F, V⟩ (.neg, (σ 0).coimp (σ 1)) :=
    hprem (Sign.neg, (Formula.var 0).coimp (Formula.var 1)) (by simp [ruleR2Pos]) V
  exact (modelValid_neg_coimp_iff_pos_imp ⟨F, V⟩ (σ 1) (σ 0)).mp h
private theorem isClosedUnderRule_frameValid_ruleR3Pos (F : Frame) :
    IsClosedUnderRule {φ | FrameValid F φ} ruleR3Pos := by
  intro σ hprem V
  have h : ModelValid ⟨F, V⟩ (.pos, (σ 0).imp (σ 1)) :=
    hprem (Sign.pos, (Formula.var 0).imp (Formula.var 1)) (by simp [ruleR3Pos]) V
  rw [modelValid_pos_imp_iff] at h
  change ModelValid ⟨F, V⟩ (.pos, (σ 0).dia.imp (σ 1).dia); rw [modelValid_pos_imp_iff]
  rintro s ⟨t, hts, u, htu, hu0⟩; exact ⟨t, hts, u, htu, h u hu0⟩
private theorem isClosedUnderRule_frameValid_ruleR4Pos (F : Frame) :
    IsClosedUnderRule {φ | FrameValid F φ} ruleR4Pos := by
  intro σ hprem V; have h := hprem (Sign.pos, Formula.var 0) (by simp [ruleR4Pos]) V
  intro s t _ u _; exact h u
private theorem isClosedUnderRule_frameValid_ruleR5Pos (F : Frame) :
    IsClosedUnderRule {φ | FrameValid F φ} ruleR5Pos := by
  intro σ hprem V
  have h : ModelValid ⟨F, V⟩ (.pos, (σ 0).imp (σ 1)) :=
    hprem (Sign.pos, (Formula.var 0).imp (Formula.var 1)) (by simp [ruleR5Pos]) V
  rw [modelValid_pos_imp_iff] at h
  change ModelValid ⟨F, V⟩ (.pos, (σ 0).bdia.imp (σ 1).bdia); rw [modelValid_pos_imp_iff]
  intro s hbdia t hst; rcases hbdia t hst with ⟨u, htu, hu0⟩; exact ⟨u, htu, h u hu0⟩
private theorem isClosedUnderRule_frameValid_ruleR6Pos (F : Frame) :
    IsClosedUnderRule {φ | FrameValid F φ} ruleR6Pos := by
  intro σ hprem V; have h := hprem (Sign.pos, Formula.var 0) (by simp [ruleR6Pos]) V
  intro s; exact ⟨s, F.le_refl s, fun u _ ↦ h u⟩
private theorem isClosedUnderRule_frameValid_ruleR7Pos (F : Frame) :
    IsClosedUnderRule {φ | FrameValid F φ} ruleR7Pos := by
  intro σ hprem V
  have h : ModelValid ⟨F, V⟩ (.pos, (σ 0).or (σ 1)) :=
    hprem (Sign.pos, (Formula.var 0).or (Formula.var 1)) (by simp [ruleR7Pos]) V
  change ModelValid ⟨F, V⟩ (.pos, ((σ 0).bbox.imp (σ 1).bdia).imp (σ 1).bdia)
  rw [modelValid_pos_imp_iff]; intro s himp t hst; rw [satisfies_imp_iff] at himp
  by_contra hnt; push Not at hnt
  have hbbox : Satisfies ⟨F, V⟩ t (σ 0).bbox :=
    ⟨t, F.le_refl t, fun u htu ↦ (h u).resolve_right (hnt u htu)⟩
  rcases himp t hst hbbox t (F.le_refl t) with ⟨u, htu, hu1⟩; exact hnt u htu hu1
private theorem isClosedUnderRule_frameValid_ruleR8Pos (F : Frame) :
    IsClosedUnderRule {φ | FrameValid F φ} ruleR8Pos := by
  intro σ hprem V
  have h : ModelValid ⟨F, V⟩ (.pos, (σ 0).dia.imp ((σ 1).or (σ 2).box)) :=
    hprem (Sign.pos, (Formula.var 0).dia.imp ((Formula.var 1).or (Formula.var 2).box))
      (by simp [ruleR8Pos]) V
  rw [modelValid_pos_imp_iff] at h
  change ModelValid ⟨F, V⟩ (.pos, (σ 0).dia.imp ((σ 1).or ((σ 0).and (σ 2)).dia))
  rw [modelValid_pos_imp_iff]; rintro s ⟨t, hts, u, htu, hu0⟩
  rcases h t ⟨t, F.le_refl t, u, htu, hu0⟩ with ht1 | htbox2
  · exact Or.inl (ht1.mono hts)
  · exact Or.inr ⟨t, hts, u, htu, hu0, htbox2 t (F.le_refl t) u htu⟩

/-- Every frame $F$ has its set of valid signed formulas closed under all rules in `imlRules`. -/
theorem isClosedUnderRule_frameValid (F : Frame) {r : InferenceRule} (hr : r ∈ imlRules) :
    IsClosedUnderRule {φ | FrameValid F φ} r := by
  have htr : ∀ {G : Frame} {s : InferenceRule},
      IsClosedUnderRule {φ | FrameValid G.tr φ} s →
      IsClosedUnderRule {φ | FrameValid G φ} s.tr := by
    intro G s hs
    have hEq : {φ | FrameValid G φ} = trSet {φ | FrameValid G.tr φ} := by
      ext φ; rw [mem_trSet_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, frameValid_iff_tr]
    rw [hEq]; exact hs.trSet
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact isClosedUnderRule_frameValid_ruleR1Pos F
  · simpa using htr (isClosedUnderRule_frameValid_ruleR1Pos F.tr)
  · exact isClosedUnderRule_frameValid_ruleR2Pos F
  · simpa using htr (isClosedUnderRule_frameValid_ruleR2Pos F.tr)
  · exact isClosedUnderRule_frameValid_ruleR3Pos F
  · simpa using htr (isClosedUnderRule_frameValid_ruleR3Pos F.tr)
  · exact isClosedUnderRule_frameValid_ruleR4Pos F
  · simpa using htr (isClosedUnderRule_frameValid_ruleR4Pos F.tr)
  · exact isClosedUnderRule_frameValid_ruleR5Pos F
  · simpa using htr (isClosedUnderRule_frameValid_ruleR5Pos F.tr)
  · exact isClosedUnderRule_frameValid_ruleR6Pos F
  · simpa using htr (isClosedUnderRule_frameValid_ruleR6Pos F.tr)
  · exact isClosedUnderRule_frameValid_ruleR7Pos F
  · simpa using htr (isClosedUnderRule_frameValid_ruleR7Pos F.tr)
  · exact isClosedUnderRule_frameValid_ruleR8Pos F
  · simpa using htr (isClosedUnderRule_frameValid_ruleR8Pos F.tr)

/-- Soundness theorem: for every class $\mathcal{C}$ of relational frames, the logic
$\mathtt{Log}(\mathcal{C})$ is an intuitionistic modal logic. -/
theorem isIML_logicOfClass (C : Set Frame) : IsIML (logicOfClass C) :=
  ⟨fun _ hφ F _ ↦ frameValid_of_mem_imlAxioms F hφ, isSubstClosed_logicOfClass C,
   fun _ hr σ hprem F hF ↦ isClosedUnderRule_frameValid F hr σ (fun φ hφ ↦ hprem φ hφ F hF)⟩
/-- Any intersection $\bigcap \mathcal{F}$ of a family $\mathcal{F}$ of IMLs is an IML. -/
theorem isIML_sInter {ℱ : Set (Set SignedFormula)} (hℱ : ∀ L ∈ ℱ, IsIML L) :
    IsIML (⋂₀ ℱ) :=
  ⟨fun _ hφ L hL ↦ (hℱ L hL).axioms_subset hφ,
   fun φ hφ σ L hL ↦ (hℱ L hL).isSubstClosed φ (hφ L hL) σ,
   fun _ hr σ hprem L hL ↦ (hℱ L hL).isClosedUnderRule hr σ (fun φ hφ ↦ hprem φ hφ L hL)⟩
/-- The universal set $\mathbf{SFo}$ of all signed formulas is the greatest IML. -/
theorem isIML_univ : IsIML Set.univ :=
  ⟨Set.subset_univ _, fun _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
/-- The minimal intuitionistic modal logic
$\mathbf{L}_{\min} := \bigcap \{L \subseteq \mathbf{SFo} : \text{$L$ is an IML}\}$. -/
def L_min : Set SignedFormula := ⋂₀ {L : Set SignedFormula | IsIML L}
/-- $\mathbf{L}_{\min}$ is an intuitionistic modal logic. -/
theorem isIML_L_min : IsIML L_min := isIML_sInter (fun _ hL ↦ hL)
/-- $\mathbf{L}_{\min}$ is contained in every intuitionistic modal logic $L$. -/
theorem L_min_subset_of_isIML {L : Set SignedFormula} (hL : IsIML L) : L_min ⊆ L :=
  Set.sInter_subset_of_mem hL
/-- Soundness of $\mathbf{L}_{\min}$: for every class $\mathcal{C}$ of frames,
$\mathbf{L}_{\min} \subseteq \mathtt{Log}(\mathcal{C})$. -/
theorem L_min_subset_logicOfClass (C : Set Frame) : L_min ⊆ logicOfClass C :=
  L_min_subset_of_isIML (isIML_logicOfClass C)
/-- The minimal intuitionistic modal logic $\mathbf{L}_{\min}$ is a dual set of signed formulas:
$\mathtt{tr}(\mathbf{L}_{\min}) = \mathbf{L}_{\min}$. -/
theorem isDualSet_L_min : IsDualSet L_min := by
  rw [isDualSet_iff]; intro φ; refine ⟨fun hφ L hL ↦ ?_, fun hφ L hL ↦ ?_⟩
  · have h := hφ (trSet L) hL.trSet; rwa [mem_trSet_iff] at h
  · have h := hφ (trSet L) hL.trSet; rwa [mem_trSet_iff, SignedFormula.tr_tr] at h

/-! ### Section 7.5: Derived rules and Table 4 theorem schemas (Proposition 36) -/

/-- Right-associated iterated implication
$A_1 \rightharpoonup (A_2 \rightharpoonup \cdots (A_n \rightharpoonup B) \cdots)$. -/
@[simp] def Formula.impList : List Formula → Formula → Formula
  | [], B => B
  | A :: L, B => A.imp (impList L B)

/-- Right-associated iterated co-implication
$A_1 \leftharpoondown (A_2 \leftharpoondown \cdots (A_n \leftharpoondown B) \cdots)$. -/
@[simp] def Formula.coimpList : List Formula → Formula → Formula
  | [], B => B
  | A :: L, B => A.coimp (coimpList L B)

@[simp] theorem Formula.tr_impList (ts : List Formula) (B : Formula) :
    (Formula.impList ts B).tr = Formula.coimpList (ts.map Formula.tr) B.tr := by
  induction ts with
  | nil => rfl
  | cons A ts ih => simp [ih]

@[simp] theorem Formula.tr_coimpList (ts : List Formula) (B : Formula) :
    (Formula.coimpList ts B).tr = Formula.impList (ts.map Formula.tr) B.tr := by
  induction ts with
  | nil => rfl
  | cons A ts ih => simp [ih]

namespace IsIML

variable {L : Set SignedFormula}

/-- Helper lemma transporting any positive formula theorem across `trSet L` to a negative
dual theorem in $L$. -/
theorem neg_of_trSet_pos {A : Formula}
    (h : (.pos, A.tr) ∈ Papers.arxiv_2606_07348.trSet L) : (.neg, A) ∈ L := by
  rw [mem_trSet_iff] at h; simpa using h

/-- Derived Rule 1 (positive): $(+, A) \in L \iff (+, \top \rightharpoonup A) \in L$. -/
theorem pos_mem_iff_pos_top_imp_mem (hL : IsIML L) (A : Formula) :
    (.pos, A) ∈ L ↔ (.pos, Formula.top.imp A) ∈ L :=
  ⟨fun h ↦ hL.r1Pos A (Formula.top.imp A) h (hL.f2Pos A .top),
   fun h ↦ hL.r1Pos .top A hL.f5Pos h⟩
/-- Derived Rule 1 (negative): $(-, A) \in L \iff (-, \bot \leftharpoondown A) \in L$. -/
theorem neg_mem_iff_neg_coimp_bot_mem (hL : IsIML L) (A : Formula) :
    (.neg, A) ∈ L ↔ (.neg, Formula.bot.coimp A) ∈ L := by
  simpa using hL.trSet.pos_mem_iff_pos_top_imp_mem A.tr
/-- Alias for Derived Rule 1 (negative): $(-, A) \in L \iff (-, \bot \leftharpoondown A) \in L$. -/
theorem neg_mem_iff_neg_bot_coimp_mem (hL : IsIML L) (A : Formula) :
    (.neg, A) ∈ L ↔ (.neg, Formula.bot.coimp A) ∈ L :=
  hL.neg_mem_iff_neg_coimp_bot_mem A
/-- Derived Rule 2: $(+, A \rightharpoonup B) \in L \iff (-, B \leftharpoondown A) \in L$. -/
theorem pos_imp_mem_iff_neg_coimp_mem (hL : IsIML L) (A B : Formula) :
    (.pos, A.imp B) ∈ L ↔ (.neg, B.coimp A) ∈ L :=
  ⟨hL.r2Neg A B, hL.r2Pos B A⟩
/-- Derived Rule 3 (upper projection): $(\alpha, A) \in L \iff (+, A\mid^\alpha) \in L$. -/
theorem mem_iff_pos_projUpper (hL : IsIML L) (α : Sign) (A : Formula) :
    (α, A) ∈ L ↔ (.pos, A.projUpper α) ∈ L := by
  cases α with
  | pos => rfl
  | neg =>
    exact (hL.neg_mem_iff_neg_coimp_bot_mem A).trans
      (hL.pos_imp_mem_iff_neg_coimp_mem A .bot).symm
/-- Derived Rule 3 (lower projection): $(\alpha, A) \in L \iff (-, A\mid_\alpha) \in L$. -/
theorem mem_iff_neg_projLower (hL : IsIML L) (α : Sign) (A : Formula) :
    (α, A) ∈ L ↔ (.neg, A.projLower α) ∈ L := by
  cases α with
  | pos =>
    exact (hL.pos_mem_iff_pos_top_imp_mem A).trans
      (hL.pos_imp_mem_iff_neg_coimp_mem .top A)
  | neg => rfl
/-- Derived Rule 3 (TFAE): in any IML $L$, 1) $(\alpha, A) \in L$, 2) $(+, A\mid^\alpha) \in L$,
and 3) $(-, A\mid_\alpha) \in L$ are equivalent. -/
theorem mem_proj_tfae (hL : IsIML L) (α : Sign) (A : Formula) :
    [(α, A) ∈ L, (.pos, A.projUpper α) ∈ L, (.neg, A.projLower α) ∈ L].TFAE := by
  tfae_have 1 ↔ 2 := hL.mem_iff_pos_projUpper α A
  tfae_have 1 ↔ 3 := hL.mem_iff_neg_projLower α A
  tfae_finish
/-- Positive specialization of Derived Rule 3: $(+, A) \in L \iff (-, {\lfloor}A) \in L$. -/
theorem pos_mem_iff_neg_lneg_mem (hL : IsIML L) (A : Formula) :
    (.pos, A) ∈ L ↔ (.neg, A.lneg) ∈ L :=
  hL.mem_iff_neg_projLower .pos A
/-- Negative specialization of Derived Rule 3: $(-, A) \in L \iff (+, {\rceil}A) \in L$. -/
theorem neg_mem_iff_pos_rneg_mem (hL : IsIML L) (A : Formula) :
    (.neg, A) ∈ L ↔ (.pos, A.rneg) ∈ L :=
  hL.mem_iff_pos_projUpper .neg A
/-- Derived Rule 4 for $\lozenge$: if $(+, A \rightharpoonup B) \in L$, then
$(+, \lozenge A \rightharpoonup \lozenge B) \in L$. -/
theorem pos_dia_imp_dia_of_pos_imp (hL : IsIML L) {A B : Formula}
    (h : (.pos, A.imp B) ∈ L) : (.pos, A.dia.imp B.dia) ∈ L := hL.r3Pos A B h
/-- Derived Rule 4 for $\square$: if $(+, A \rightharpoonup B) \in L$, then
$(+, \square A \rightharpoonup \square B) \in L$. -/
theorem pos_box_imp_box_of_pos_imp (hL : IsIML L) {A B : Formula}
    (h : (.pos, A.imp B) ∈ L) : (.pos, A.box.imp B.box) ∈ L :=
  hL.r1Pos (A.imp B).box (A.box.imp B.box) (hL.r4Pos (A.imp B) h) (hL.f8Pos A B)
/-- Derived Rule 4 for $\blacklozenge$: if $(+, A \rightharpoonup B) \in L$, then
$(+, \blacklozenge A \rightharpoonup \blacklozenge B) \in L$. -/
theorem pos_bdia_imp_bdia_of_pos_imp (hL : IsIML L) {A B : Formula}
    (h : (.pos, A.imp B) ∈ L) : (.pos, A.bdia.imp B.bdia) ∈ L := hL.r5Pos A B h
/-- Derived Rule 4 for $\blacksquare$: if $(+, A \rightharpoonup B) \in L$, then
$(+, \blacksquare A \rightharpoonup \blacksquare B) \in L$. -/
theorem pos_bbox_imp_bbox_of_pos_imp (hL : IsIML L) {A B : Formula}
    (h : (.pos, A.imp B) ∈ L) : (.pos, A.bbox.imp B.bbox) ∈ L :=
  hL.r2Pos B.bbox A.bbox (hL.r5Neg B A (hL.r2Neg A B h))
/-- Derived Rule 5 for $\lozenge$: if $(-, A \leftharpoondown B) \in L$, then
$(-, \lozenge A \leftharpoondown \lozenge B) \in L$. -/
theorem neg_dia_coimp_dia_of_neg_coimp (hL : IsIML L) {A B : Formula}
    (h : (.neg, A.coimp B) ∈ L) : (.neg, A.dia.coimp B.dia) ∈ L :=
  hL.r2Neg B.dia A.dia (hL.r3Pos B A (hL.r2Pos A B h))
/-- Derived Rule 5 for $\square$: if $(-, A \leftharpoondown B) \in L$, then
$(-, \square A \leftharpoondown \square B) \in L$. -/
theorem neg_box_coimp_box_of_neg_coimp (hL : IsIML L) {A B : Formula}
    (h : (.neg, A.coimp B) ∈ L) : (.neg, A.box.coimp B.box) ∈ L := hL.r3Neg A B h
/-- Derived Rule 5 for $\blacklozenge$: if $(-, A \leftharpoondown B) \in L$, then
$(-, \blacklozenge A \leftharpoondown \blacklozenge B) \in L$. -/
theorem neg_bdia_coimp_bdia_of_neg_coimp (hL : IsIML L) {A B : Formula}
    (h : (.neg, A.coimp B) ∈ L) : (.neg, A.bdia.coimp B.bdia) ∈ L :=
  hL.r2Neg B.bdia A.bdia (hL.r5Pos B A (hL.r2Pos A B h))
/-- Derived Rule 5 for $\blacksquare$: if $(-, A \leftharpoondown B) \in L$, then
$(-, \blacksquare A \leftharpoondown \blacksquare B) \in L$. -/
theorem neg_bbox_coimp_bbox_of_neg_coimp (hL : IsIML L) {A B : Formula}
    (h : (.neg, A.coimp B) ∈ L) : (.neg, A.bbox.coimp B.bbox) ∈ L := hL.r5Neg A B h

/-- Left disjunction introduction $(\mathbf{F}13^+)$: $(+, A \rightharpoonup A \vee B) \in L$. -/
theorem f13PosLeft (hL : IsIML L) (A B : Formula) : (.pos, A.imp (A.or B)) ∈ L :=
  hL.r2Pos (A.or B) A (hL.f3NegLeft A B)
/-- Right disjunction introduction $(\mathbf{F}13^+)$: $(+, B \rightharpoonup A \vee B) \in L$. -/
theorem f13PosRight (hL : IsIML L) (A B : Formula) : (.pos, B.imp (A.or B)) ∈ L :=
  hL.r2Pos (A.or B) B (hL.f3NegRight A B)
/-- Combined schema $(\mathbf{F}13^+)$ in Table 4. -/
theorem f13Pos (hL : IsIML L) (A B : Formula) :
    (.pos, A.imp (A.or B)) ∈ L ∧ (.pos, B.imp (A.or B)) ∈ L :=
  ⟨hL.f13PosLeft A B, hL.f13PosRight A B⟩
/-- Left conjunction co-introduction $(\mathbf{F}13^-)$:
$(-, A \leftharpoondown A \wedge B) \in L$. -/
theorem f13NegLeft (hL : IsIML L) (A B : Formula) : (.neg, A.coimp (A.and B)) ∈ L :=
  hL.r2Neg (A.and B) A (hL.f3PosLeft A B)
/-- Right conjunction co-introduction $(\mathbf{F}13^-)$:
$(-, B \leftharpoondown A \wedge B) \in L$. -/
theorem f13NegRight (hL : IsIML L) (A B : Formula) : (.neg, B.coimp (A.and B)) ∈ L :=
  hL.r2Neg (A.and B) B (hL.f3PosRight A B)
/-- Combined schema $(\mathbf{F}13^-)$ in Table 4. -/
theorem f13Neg (hL : IsIML L) (A B : Formula) :
    (.neg, A.coimp (A.and B)) ∈ L ∧ (.neg, B.coimp (A.and B)) ∈ L :=
  ⟨hL.f13NegLeft A B, hL.f13NegRight A B⟩
/-- Ex falso quodlibet schema $(\mathbf{F}14^+)$ in Table 4: $(+, \bot \rightharpoonup A) \in L$. -/
theorem f14Pos (hL : IsIML L) (A : Formula) : (.pos, Formula.bot.imp A) ∈ L :=
  hL.r2Pos A .bot (hL.r1Neg .bot (A.coimp .bot) hL.f5Neg (hL.f2Neg .bot A))
/-- Dual ex verum schema $(\mathbf{F}14^-)$ in Table 4: $(-, \top \leftharpoondown A) \in L$. -/
theorem f14Neg (hL : IsIML L) (A : Formula) : (.neg, Formula.top.coimp A) ∈ L :=
  neg_of_trSet_pos (by simpa using hL.trSet.f14Pos A.tr)
/-- Implication reflexivity schema $(\mathbf{F}15^+)$ in Table 4:
$(+, A \rightharpoonup A) \in L$. -/
theorem f15Pos (hL : IsIML L) (A : Formula) : (.pos, A.imp A) ∈ L :=
  hL.r1Pos (A.imp (A.imp A)) (A.imp A) (hL.f2Pos A A)
    (hL.r1Pos (A.imp ((A.imp A).imp A)) ((A.imp (A.imp A)).imp (A.imp A))
      (hL.f2Pos A (A.imp A)) (hL.f1Pos A (A.imp A) A))
/-- Alias for implication reflexivity $(+, A \rightharpoonup A) \in L$. -/
theorem imp_refl (hL : IsIML L) (A : Formula) : (.pos, A.imp A) ∈ L := hL.f15Pos A
/-- Co-implication irreflexivity schema $(\mathbf{F}15^-)$ in Table 4:
$(-, A \leftharpoondown A) \in L$. -/
theorem f15Neg (hL : IsIML L) (A : Formula) : (.neg, A.coimp A) ∈ L :=
  hL.r2Neg A A (hL.f15Pos A)
/-- Left composition with an implication. -/
theorem imp_comp_left (hL : IsIML L) {A B : Formula} (C : Formula)
    (h : (.pos, A.imp B) ∈ L) : (.pos, (C.imp A).imp (C.imp B)) ∈ L :=
  hL.r1Pos (C.imp (A.imp B)) ((C.imp A).imp (C.imp B))
    (hL.r1Pos (A.imp B) (C.imp (A.imp B)) h (hL.f2Pos (A.imp B) C)) (hL.f1Pos C A B)
/-- Premise permutation in an iterated implication. -/
theorem imp_swap (hL : IsIML L) {A B C : Formula}
    (h : (.pos, A.imp (B.imp C)) ∈ L) : (.pos, B.imp (A.imp C)) ∈ L :=
  hL.r1Pos (B.imp (A.imp B)) (B.imp (A.imp C)) (hL.f2Pos B A)
    (hL.imp_comp_left B (hL.r1Pos (A.imp (B.imp C)) ((A.imp B).imp (A.imp C)) h (hL.f1Pos A B C)))
/-- Prefixing a hypothesis to an implication. -/
theorem pos_imp_trans_right (hL : IsIML L) (A B C : Formula) :
    (.pos, (B.imp C).imp ((A.imp B).imp (A.imp C))) ∈ L :=
  hL.r1Pos ((B.imp C).imp (A.imp (B.imp C))) ((B.imp C).imp ((A.imp B).imp (A.imp C)))
    (hL.f2Pos (B.imp C) A) (hL.imp_comp_left (B.imp C) (hL.f1Pos A B C))
/-- Implication transitivity schema $(\mathbf{F}16^+)$ in Table 4. -/
theorem f16Pos (hL : IsIML L) (A B C : Formula) :
    (.pos, (A.imp C).imp ((C.imp B).imp (A.imp B))) ∈ L :=
  hL.imp_swap (hL.pos_imp_trans_right A C B)
/-- Co-implication transitivity schema $(\mathbf{F}16^-)$ in Table 4. -/
theorem f16Neg (hL : IsIML L) (A B C : Formula) :
    (.neg, (A.coimp C).coimp ((C.coimp B).coimp (A.coimp B))) ∈ L :=
  neg_of_trSet_pos (by simpa using hL.trSet.f16Pos A.tr B.tr C.tr)
/-- Transitivity of positive implication in any IML $L$. -/
theorem imp_trans (hL : IsIML L) {A B C : Formula}
    (hAB : (.pos, A.imp B) ∈ L) (hBC : (.pos, B.imp C) ∈ L) : (.pos, A.imp C) ∈ L :=
  hL.r1Pos (B.imp C) (A.imp C) hBC
    (hL.r1Pos (A.imp B) ((B.imp C).imp (A.imp C)) hAB (hL.f16Pos A C B))
/-- Transitivity of negative co-implication in any IML $L$. -/
theorem coimp_trans (hL : IsIML L) {A B C : Formula}
    (hAB : (.neg, A.coimp B) ∈ L) (hBC : (.neg, B.coimp C) ∈ L) : (.neg, A.coimp C) ∈ L :=
  hL.r1Neg (B.coimp C) (A.coimp C) hBC
    (hL.r1Neg (A.coimp B) ((B.coimp C).coimp (A.coimp C)) hAB (hL.f16Neg A C B))
/-- Right composition with an implication. -/
theorem imp_comp_right (hL : IsIML L) {A B : Formula} (C : Formula)
    (h : (.pos, A.imp B) ∈ L) : (.pos, (B.imp C).imp (A.imp C)) ∈ L :=
  hL.r1Pos (A.imp B) ((B.imp C).imp (A.imp C)) h (hL.f16Pos A C B)
/-- Conjunction introduction into the consequent of an implication. -/
theorem and_intro_imp (hL : IsIML L) {A B C : Formula}
    (hA : (.pos, C.imp A) ∈ L) (hB : (.pos, C.imp B) ∈ L) : (.pos, C.imp (A.and B)) ∈ L :=
  hL.r1Pos (C.imp B) (C.imp (A.and B)) hB
    (hL.r1Pos (C.imp (B.imp (A.and B))) ((C.imp B).imp (C.imp (A.and B)))
      (hL.imp_trans hA (hL.f3PosIntro A B)) (hL.f1Pos C B (A.and B)))
/-- Conjunction introduction for positive theorems. -/
theorem pos_and_intro (hL : IsIML L) {A B : Formula}
    (hA : (.pos, A) ∈ L) (hB : (.pos, B) ∈ L) : (.pos, A.and B) ∈ L :=
  hL.r1Pos B (A.and B) hB (hL.r1Pos A (B.imp (A.and B)) hA (hL.f3PosIntro A B))
/-- Uncurrying an iterated implication. -/
theorem imp_uncurry (hL : IsIML L) {A B C : Formula}
    (h : (.pos, A.imp (B.imp C)) ∈ L) : (.pos, (A.and B).imp C) ∈ L :=
  hL.r1Pos ((A.and B).imp B) ((A.and B).imp C) (hL.f3PosRight A B)
    (hL.r1Pos ((A.and B).imp (B.imp C)) (((A.and B).imp B).imp ((A.and B).imp C))
      (hL.imp_trans (hL.f3PosLeft A B) h) (hL.f1Pos (A.and B) B C))
/-- Currying a conjunction implication. -/
theorem imp_curry (hL : IsIML L) {A B C : Formula}
    (h : (.pos, (A.and B).imp C) ∈ L) : (.pos, A.imp (B.imp C)) ∈ L :=
  hL.imp_trans (hL.f3PosIntro A B) (hL.imp_comp_left B h)
/-- Disjunction elimination for implications. -/
theorem or_elim_imp (hL : IsIML L) {A B C : Formula}
    (hA : (.pos, A.imp C) ∈ L) (hB : (.pos, B.imp C) ∈ L) : (.pos, (A.or B).imp C) ∈ L :=
  hL.r1Pos (B.imp C) ((A.or B).imp C) hB
    (hL.r1Pos (A.imp C) ((B.imp C).imp ((A.or B).imp C)) hA (hL.f4Pos A B C))
/-- Monotonicity of conjunction with respect to implication. -/
theorem and_imp_and (hL : IsIML L) {A B C D : Formula}
    (hAB : (.pos, A.imp B) ∈ L) (hCD : (.pos, C.imp D) ∈ L) :
    (.pos, (A.and C).imp (B.and D)) ∈ L :=
  hL.and_intro_imp (hL.imp_trans (hL.f3PosLeft A C) hAB) (hL.imp_trans (hL.f3PosRight A C) hCD)
/-- Monotonicity of disjunction with respect to implication. -/
theorem or_imp_or (hL : IsIML L) {A B C D : Formula}
    (hAB : (.pos, A.imp B) ∈ L) (hCD : (.pos, C.imp D) ∈ L) :
    (.pos, (A.or C).imp (B.or D)) ∈ L :=
  hL.or_elim_imp (hL.imp_trans hAB (hL.f13PosLeft B D)) (hL.imp_trans hCD (hL.f13PosRight B D))
/-- Internalized modus ponens: $(+, (A \rightharpoonup B) \wedge A \rightharpoonup B) \in L$. -/
theorem modus_ponens_and (hL : IsIML L) (A B : Formula) :
    (.pos, ((A.imp B).and A).imp B) ∈ L :=
  hL.imp_uncurry (hL.imp_refl (A.imp B))
/-- Distribution of $\lozenge$ over binary conjunction. -/
theorem pos_dia_and_imp_dia_and_dia (hL : IsIML L) (A B : Formula) :
    (.pos, (A.and B).dia.imp (A.dia.and B.dia)) ∈ L :=
  hL.and_intro_imp (hL.r3Pos (A.and B) A (hL.f3PosLeft A B))
    (hL.r3Pos (A.and B) B (hL.f3PosRight A B))
/-- Distribution of $\lozenge$ over a finite conjunction list `conjList`. -/
theorem pos_dia_conjList_imp (hL : IsIML L) (ts : List Formula) :
    (.pos, (Formula.conjList ts).dia.imp (Formula.conjList (ts.map Formula.dia))) ∈ L := by
  induction ts with
  | nil => exact hL.r1Pos .top (Formula.top.dia.imp .top) hL.f5Pos (hL.f2Pos .top Formula.top.dia)
  | cons t ts ih =>
    exact hL.imp_trans (hL.pos_dia_and_imp_dia_and_dia t (Formula.conjList ts))
      (hL.and_imp_and (hL.imp_refl t.dia) ih)
/-- Monotonicity of `conjList` under right list append. -/
theorem pos_conjList_append_imp_left (hL : IsIML L) (ts us : List Formula) :
    (.pos, (Formula.conjList (ts ++ us)).imp (Formula.conjList ts)) ∈ L := by
  induction ts with
  | nil =>
    exact hL.r1Pos .top ((Formula.conjList us).imp .top) hL.f5Pos
      (hL.f2Pos .top (Formula.conjList us))
  | cons t ts ih => exact hL.and_imp_and (hL.imp_refl t) ih
/-- Schema $(\mathbf{F}17^+)$ in Table 4 (binary conjunction tail form). -/
theorem f17Pos (hL : IsIML L) (ts : List Formula) (A : Formula) :
    (.pos, ((Formula.conjList ts).and A).dia.imp (Formula.conjList (ts.map Formula.dia))) ∈ L :=
  hL.imp_trans (hL.r3Pos _ _ (hL.f3PosLeft (Formula.conjList ts) A)) (hL.pos_dia_conjList_imp ts)
/-- Schema $(\mathbf{F}17^+)$ in Table 4 (list-append form). -/
theorem f17PosAppend (hL : IsIML L) (ts : List Formula) (A : Formula) :
    (.pos, (Formula.conjList (ts ++ [A])).dia.imp (Formula.conjList (ts.map Formula.dia))) ∈ L :=
  hL.imp_trans (hL.r3Pos _ _ (hL.pos_conjList_append_imp_left ts [A])) (hL.pos_dia_conjList_imp ts)
/-- Schema $(\mathbf{F}17^-)$ in Table 4 (binary disjunction tail form). -/
theorem f17Neg (hL : IsIML L) (ts : List Formula) (A : Formula) :
    (.neg, ((Formula.disjList ts).or A).box.coimp (Formula.disjList (ts.map Formula.box))) ∈ L := by
  have h := hL.trSet.f17Pos (ts.map Formula.tr) A.tr
  rw [mem_trSet_iff] at h; simpa [List.map_map, Function.comp_def] using h
/-- Schema $(\mathbf{F}17^-)$ in Table 4 (list-append form). -/
theorem f17NegAppend (hL : IsIML L) (ts : List Formula) (A : Formula) :
    (.neg, (Formula.disjList (ts ++ [A])).box.coimp
      (Formula.disjList (ts.map Formula.box))) ∈ L := by
  have h := hL.trSet.f17PosAppend (ts.map Formula.tr) A.tr
  rw [mem_trSet_iff] at h; simpa [List.map_map, Function.comp_def] using h
/-- Pushing an implication under `impList`. -/
theorem pos_imp_impList_and (hL : IsIML L) (A : Formula) (ts : List Formula) (B : Formula) :
    (.pos, A.imp ((Formula.impList ts B).imp (Formula.impList ts (A.and B)))) ∈ L := by
  induction ts with
  | nil => exact hL.f3PosIntro A B
  | cons t ts ih =>
    exact hL.imp_trans ih
      (hL.pos_imp_trans_right t (Formula.impList ts B) (Formula.impList ts (A.and B)))
/-- Schema $(\mathbf{F}18^+)$ in Table 4. -/
theorem f18Pos (hL : IsIML L) (ts : List Formula) :
    (.pos, Formula.impList ts (Formula.conjList ts)) ∈ L := by
  induction ts with
  | nil => exact hL.f5Pos
  | cons t ts ih =>
    exact hL.r1Pos (Formula.impList ts (Formula.conjList ts))
      (t.imp (Formula.impList ts (t.and (Formula.conjList ts))))
      ih (hL.imp_swap (hL.pos_imp_impList_and t ts (Formula.conjList ts)))
/-- Schema $(\mathbf{F}18^-)$ in Table 4. -/
theorem f18Neg (hL : IsIML L) (ts : List Formula) :
    (.neg, Formula.coimpList ts (Formula.disjList ts)) ∈ L := by
  have h := hL.trSet.f18Pos (ts.map Formula.tr)
  rw [mem_trSet_iff] at h; simpa [List.map_map, Function.comp_def] using h
/-- Schema $(\mathbf{F}19^+)$ in Table 4 (binary conjunction tail form). -/
theorem f19Pos (hL : IsIML L) (ts : List Formula) (A B : Formula) :
    (.pos, (((Formula.conjList ts).and (A.imp B)).and A).imp B) ∈ L :=
  hL.imp_trans (hL.and_imp_and (hL.f3PosRight (Formula.conjList ts) (A.imp B)) (hL.imp_refl A))
    (hL.modus_ponens_and A B)
/-- Schema $(\mathbf{F}19^+)$ in Table 4 (list-append form). -/
theorem f19PosAppend (hL : IsIML L) (ts : List Formula) (A B : Formula) :
    (.pos, (Formula.conjList (ts ++ [A.imp B, A])).imp B) ∈ L := by
  induction ts with
  | nil =>
    exact hL.imp_trans (hL.and_imp_and (hL.imp_refl (A.imp B)) (hL.f3PosLeft A .top))
      (hL.modus_ponens_and A B)
  | cons t ts ih => exact hL.imp_trans (hL.f3PosRight t (Formula.conjList (ts ++ [A.imp B, A]))) ih
/-- Schema $(\mathbf{F}19^-)$ in Table 4 (binary disjunction tail form). -/
theorem f19Neg (hL : IsIML L) (ts : List Formula) (A B : Formula) :
    (.neg, (((Formula.disjList ts).or (A.coimp B)).or A).coimp B) ∈ L := by
  have h := hL.trSet.f19Pos (ts.map Formula.tr) A.tr B.tr
  rw [mem_trSet_iff] at h; simpa [List.map_map, Function.comp_def] using h
/-- Schema $(\mathbf{F}19^-)$ in Table 4 (list-append form). -/
theorem f19NegAppend (hL : IsIML L) (ts : List Formula) (A B : Formula) :
    (.neg, (Formula.disjList (ts ++ [A.coimp B, A])).coimp B) ∈ L := by
  have h := hL.trSet.f19PosAppend (ts.map Formula.tr) A.tr B.tr
  rw [mem_trSet_iff] at h; simpa [List.map_map, Function.comp_def] using h
/-- Dual excluded middle in any IML $L$: $(+, (A \leftharpoondown \top) \vee A) \in L$. -/
theorem pos_coimp_top_or_self (hL : IsIML L) (A : Formula) : (.pos, (A.coimp .top).or A) ∈ L :=
  hL.r1Pos ((A.imp A).and .top) ((A.coimp .top).or A)
    (hL.pos_and_intro (hL.f15Pos A) hL.f5Pos) (hL.f6Pos A A .top)
/-- If $(+, A \rightharpoonup X) \in L$, then
$(+, ((A \leftharpoondown \top) \rightharpoonup X) \rightharpoonup X) \in L$. -/
theorem pos_coimp_top_imp_elim (hL : IsIML L) {A X : Formula}
    (hAX : (.pos, A.imp X) ∈ L) : (.pos, ((A.coimp .top).imp X).imp X) ∈ L :=
  hL.r1Pos ((A.coimp .top).or A) (((A.coimp .top).imp X).imp X)
    (hL.pos_coimp_top_or_self A)
    (hL.or_elim_imp (hL.imp_swap (hL.imp_refl ((A.coimp .top).imp X)))
      (hL.imp_trans hAX (hL.f2Pos X ((A.coimp .top).imp X))))
/-- Evaluation at verum: $(+, (\top \rightharpoonup A) \rightharpoonup A) \in L$. -/
theorem pos_top_imp_imp_self (hL : IsIML L) (A : Formula) :
    (.pos, (Formula.top.imp A).imp A) ∈ L :=
  hL.r1Pos .top ((Formula.top.imp A).imp A) hL.f5Pos
    (hL.imp_swap (hL.imp_refl (Formula.top.imp A)))
/-- Embedding into falsum co-implication:
$(+, A \rightharpoonup (\bot \leftharpoondown A)) \in L$. -/
theorem pos_imp_bot_coimp_self (hL : IsIML L) (A : Formula) :
    (.pos, A.imp (Formula.bot.coimp A)) ∈ L :=
  hL.r2Pos (Formula.bot.coimp A) A
    (neg_of_trSet_pos (by simpa using hL.trSet.pos_top_imp_imp_self A.tr))
/-- Contraction of repeated premise. -/
theorem pos_imp_self_imp (hL : IsIML L) (A B : Formula) :
    (.pos, (A.imp (A.imp B)).imp (A.imp B)) ∈ L :=
  hL.imp_trans (hL.f1Pos A A B)
    (hL.r1Pos (A.imp A) (((A.imp A).imp (A.imp B)).imp (A.imp B))
      (hL.f15Pos A) (hL.imp_swap (hL.imp_refl ((A.imp A).imp (A.imp B)))))
/-- Propositional core of $(\mathbf{F}22^+)$. -/
theorem pos_bot_coimp_imp_rneg_or_imp (hL : IsIML L) (A B : Formula) :
    (.pos, ((Formula.bot.coimp A).imp ((A.imp .bot).or B)).imp (A.imp B)) ∈ L := by
  let U := Formula.bot.coimp A
  let V := (A.imp .bot).or B
  have hV : (.pos, V.imp (A.imp B)) ∈ L :=
    hL.or_elim_imp (hL.imp_comp_left A (hL.f14Pos B)) (hL.f2Pos B A)
  exact hL.imp_trans
    (hL.imp_trans (hL.imp_comp_left U hV)
      (hL.imp_comp_right (A.imp B) (hL.pos_imp_bot_coimp_self A)))
    (hL.pos_imp_self_imp A B)
/-- Schema $(\mathbf{F}22^+)$ in Table 4. -/
theorem f22Pos (hL : IsIML L) (A B : Formula) :
    (.pos, ((Formula.bot.coimp A).imp ((A.imp .bot).or B)).bdia.imp (A.imp B).bdia) ∈ L :=
  hL.r5Pos _ _ (hL.pos_bot_coimp_imp_rneg_or_imp A B)
/-- Schema $(\mathbf{F}22^-)$ in Table 4. -/
theorem f22Neg (hL : IsIML L) (A B : Formula) :
    (.neg, ((Formula.top.imp A).coimp ((A.coimp .top).and B)).bbox.coimp (A.coimp B).bbox) ∈ L :=
  neg_of_trSet_pos (by simpa using hL.trSet.f22Pos A.tr B.tr)
/-- Inclusion of $\blacklozenge$ in $\lozenge$:
$(+, \blacklozenge A \rightharpoonup \lozenge A) \in L$. -/
theorem pos_bdia_imp_dia (hL : IsIML L) (A : Formula) : (.pos, A.bdia.imp A.dia) ∈ L :=
  hL.r2Pos A.dia A.bdia (hL.f9Neg A)
/-- Schema $(\mathbf{F}20^+)$ in Table 4. -/
theorem f20Pos (hL : IsIML L) (A : Formula) :
    (.pos, ((Formula.bot.coimp .top).imp ((Formula.top.imp .bot).or A)).bdia.imp A.dia) ∈ L :=
  hL.imp_trans (hL.f22Pos .top A)
    (hL.imp_trans (hL.r5Pos _ _ (hL.pos_top_imp_imp_self A)) (hL.pos_bdia_imp_dia A))
/-- Schema $(\mathbf{F}20^-)$ in Table 4. -/
theorem f20Neg (hL : IsIML L) (A : Formula) :
    (.neg, ((Formula.top.imp .bot).coimp ((Formula.bot.coimp .top).and A)).bbox.coimp A.box) ∈ L :=
  neg_of_trSet_pos (by simpa using hL.trSet.f20Pos A.tr)
/-- Schema $(\mathbf{F}21^+)$ in Table 4. -/
theorem f21Pos (hL : IsIML L) (A B : Formula) :
    (.pos, ((A.coimp .top).imp (A.or B)).bdia.imp (A.or B).bdia) ∈ L :=
  hL.r5Pos _ _ (hL.pos_coimp_top_imp_elim (hL.f13PosLeft A B))
/-- Variant of $(\mathbf{F}21^+)$ with $\top \rightharpoonup A$ and swapped disjuncts. -/
theorem f21PosTopImpSwap (hL : IsIML L) (A B : Formula) :
    (.pos, ((A.coimp .top).imp ((Formula.top.imp A).or B)).bdia.imp (B.or A).bdia) ∈ L := by
  have h1 : (.pos, ((Formula.top.imp A).or B).imp (B.or A)) ∈ L :=
    hL.or_elim_imp (hL.imp_trans (hL.pos_top_imp_imp_self A) (hL.f13PosRight B A))
      (hL.f13PosLeft B A)
  have h2 : (.pos, A.imp ((Formula.top.imp A).or B)) ∈ L :=
    hL.imp_trans (hL.f2Pos A .top) (hL.f13PosLeft (Formula.top.imp A) B)
  exact hL.r5Pos _ _ (hL.imp_trans (hL.pos_coimp_top_imp_elim h2) h1)
/-- Schema $(\mathbf{F}21^-)$ in Table 4. -/
theorem f21Neg (hL : IsIML L) (A B : Formula) :
    (.neg, ((A.imp .bot).coimp (A.and B)).bbox.coimp (A.and B).bbox) ∈ L :=
  neg_of_trSet_pos (by simpa using hL.trSet.f21Pos A.tr B.tr)
/-- Dual variant of $(\mathbf{F}21^-)$ with $\bot \leftharpoondown A$ and swapped conjuncts. -/
theorem f21NegBotCoimpSwap (hL : IsIML L) (A B : Formula) :
    (.neg, ((A.imp .bot).coimp ((Formula.bot.coimp A).and B)).bbox.coimp (B.and A).bbox) ∈ L :=
  neg_of_trSet_pos (by simpa using hL.trSet.f21PosTopImpSwap A.tr B.tr)
/-- Schema $(\mathbf{F}23^+)$ in Table 4. -/
theorem f23Pos (hL : IsIML L) (A B : Formula) : (.pos, (A.dia.or B.dia).imp (A.or B).dia) ∈ L :=
  hL.or_elim_imp (hL.r3Pos A (A.or B) (hL.f13PosLeft A B))
    (hL.r3Pos B (A.or B) (hL.f13PosRight A B))
/-- Schema $(\mathbf{F}23^-)$ in Table 4. -/
theorem f23Neg (hL : IsIML L) (A B : Formula) : (.neg, (A.box.and B.box).coimp (A.and B).box) ∈ L :=
  neg_of_trSet_pos (by simpa using hL.trSet.f23Pos A.tr B.tr)
/-- Distribution of $\square$ over binary conjunction. -/
theorem pos_box_and_box_imp_box_and (hL : IsIML L) (A B : Formula) :
    (.pos, (A.box.and B.box).imp (A.and B).box) ∈ L :=
  hL.imp_uncurry
    (hL.imp_trans (hL.pos_box_imp_box_of_pos_imp (hL.f3PosIntro A B)) (hL.f8Pos B (A.and B)))
/-- Schema $(\mathbf{F}24^-)$ in Table 4. -/
theorem f24Neg (hL : IsIML L) (A B : Formula) : (.neg, (A.and B).box.coimp (A.box.and B.box)) ∈ L :=
  hL.r2Neg (A.box.and B.box) (A.and B).box (hL.pos_box_and_box_imp_box_and A B)
/-- Schema $(\mathbf{F}24^+)$ in Table 4. -/
theorem f24Pos (hL : IsIML L) (A B : Formula) : (.pos, (A.or B).dia.imp (A.dia.or B.dia)) ∈ L := by
  have h := hL.trSet.f24Neg A.tr B.tr; rw [mem_trSet_iff] at h; simpa using h

end IsIML

/-! ### Section 7.6: Logic extensions $\mathbf{L} \odot G$ and Consistency (Propositions 37–38) -/

/-- The least intuitionistic modal logic $\mathbf{L} \odot G$ containing $L \cup G$. -/
def extendIML (L G : Set SignedFormula) : Set SignedFormula :=
  ⋂₀ {L' : Set SignedFormula | IsIML L' ∧ L ∪ G ⊆ L'}
/-- Single-formula extension $\mathbf{L} \odot (\alpha, A) := \mathbf{L} \odot \{(\alpha, A)\}$. -/
def extendIMLSingle (L : Set SignedFormula) (φ : SignedFormula) : Set SignedFormula :=
  extendIML L {φ}
/-- For any sets $L, G$ of signed formulas, $\mathbf{L} \odot G$ is an IML. -/
theorem isIML_extendIML (L G : Set SignedFormula) : IsIML (extendIML L G) :=
  isIML_sInter (fun _ h ↦ h.1)
/-- The base set $L$ is contained in $\mathbf{L} \odot G$. -/
theorem subset_extendIML_left (L G : Set SignedFormula) : L ⊆ extendIML L G :=
  fun _ hφ _ hL' ↦ hL'.2 (Or.inl hφ)
/-- The added set $G$ is contained in $\mathbf{L} \odot G$. -/
theorem subset_extendIML_right (L G : Set SignedFormula) : G ⊆ extendIML L G :=
  fun _ hφ _ hL' ↦ hL'.2 (Or.inr hφ)
/-- Minimality of $\mathbf{L} \odot G$: if $L'$ is an IML containing $L$ and $G$, then
$\mathbf{L} \odot G \subseteq L'$. -/
theorem extendIML_minimal {L G L' : Set SignedFormula} (hL' : IsIML L')
    (hL : L ⊆ L') (hG : G ⊆ L') : extendIML L G ⊆ L' :=
  Set.sInter_subset_of_mem ⟨hL', Set.union_subset hL hG⟩

/-- Commutation of syntactic duality $\mathtt{tr}$ with logic extension $\odot$:
$\mathtt{tr}(\mathbf{L} \odot G) = \mathtt{tr}(\mathbf{L}) \odot \mathtt{tr}(G)$. -/
theorem trSet_extendIML (L G : Set SignedFormula) :
    trSet (extendIML L G) = extendIML (trSet L) (trSet G) := by
  ext φ
  rw [mem_trSet_iff, extendIML, extendIML, Set.mem_sInter, Set.mem_sInter]
  constructor
  · intro h L' ⟨hL', hsub⟩
    have htr : L ∪ G ⊆ trSet L' := by
      rintro ψ (hψL | hψG) <;> rw [mem_trSet_iff]
      · exact hsub (Or.inl ⟨ψ, hψL, rfl⟩)
      · exact hsub (Or.inr ⟨ψ, hψG, rfl⟩)
    have hmem := h (trSet L') ⟨hL'.trSet, htr⟩
    rwa [mem_trSet_iff, SignedFormula.tr_tr] at hmem
  · intro h L' ⟨hL', hsub⟩
    have htr : trSet L ∪ trSet G ⊆ trSet L' := by
      rintro ψ (⟨ξ, hξ, rfl⟩ | ⟨ξ, hξ, rfl⟩)
      · exact ⟨ξ, hsub (Or.inl hξ), rfl⟩
      · exact ⟨ξ, hsub (Or.inr hξ), rfl⟩
    have hmem := h (trSet L') ⟨hL'.trSet, htr⟩
    rwa [mem_trSet_iff] at hmem

/-- If $L$ is a dual IML and $G$ is a dual set of signed formulas, then $\mathbf{L} \odot G$ is
dual. -/
theorem isDualSet_extendIML {L G : Set SignedFormula}
    (hL : IsDualSet L) (hG : IsDualSet G) : IsDualSet (extendIML L G) := by
  have hL' : trSet L = L := hL
  have hG' : trSet G = G := hG
  change trSet (extendIML L G) = extendIML L G
  rw [trSet_extendIML, hL', hG']

/-- A set of signed formulas $L$ is consistent if for every formula $A \in \mathbf{Fo}$, either
$(+, A) \notin L$ or $(-, A) \notin L$. -/
def IsConsistent (L : Set SignedFormula) : Prop :=
  ∀ A : Formula, (.pos, A) ∉ L ∨ (.neg, A) ∉ L

/-- Consistency is preserved under the syntactic duality translation $\mathtt{tr}$. -/
theorem IsConsistent.trSet {L : Set SignedFormula} (h : IsConsistent L) :
    IsConsistent (trSet L) := fun A ↦ by
  rcases h A.tr with hpos | hneg
  · exact Or.inr (by simpa using hpos)
  · exact Or.inl (by simpa using hneg)

namespace IsIML

variable {L : Set SignedFormula}

/-- If $(+, \bot) \in L$, then $(+, A) \in L$ for every formula $A$. -/
theorem pos_mem_of_pos_bot_mem (hL : IsIML L) (hbot : (.pos, .bot) ∈ L) (A : Formula) :
    (.pos, A) ∈ L :=
  hL.r1Pos .bot A hbot (hL.f14Pos A)
/-- If $(+, \bot) \in L$, then $(-, A) \in L$ for every formula $A$. -/
theorem neg_mem_of_pos_bot_mem (hL : IsIML L) (hbot : (.pos, .bot) ∈ L) (A : Formula) :
    (.neg, A) ∈ L :=
  hL.r1Neg .bot A hL.f5Neg (hL.r2Neg A .bot (hL.pos_mem_of_pos_bot_mem hbot (A.imp .bot)))
/-- In any IML $L$, $(+, \bot) \in L$ if and only if $(-, \top) \in L$. -/
theorem pos_bot_mem_iff_neg_top_mem (hL : IsIML L) : (.pos, .bot) ∈ L ↔ (.neg, .top) ∈ L :=
  ⟨fun hbot ↦ hL.neg_mem_of_pos_bot_mem hbot .top,
   fun htop ↦ hL.r1Pos .top .bot hL.f5Pos ((hL.neg_mem_iff_pos_rneg_mem .top).mp htop)⟩
/-- If both $(+, A) \in L$ and $(-, A) \in L$ for some formula $A$, then $(-, \top) \in L$. -/
theorem neg_top_mem_of_pos_and_neg_mem (hL : IsIML L) {A : Formula}
    (hpos : (.pos, A) ∈ L) (hneg : (.neg, A) ∈ L) : (.neg, .top) ∈ L :=
  hL.r1Neg A .top hneg ((hL.pos_mem_iff_neg_lneg_mem A).mp hpos)
/-- In any IML $L$, consistency is equivalent to $(+, \bot) \notin L$. -/
theorem isConsistent_iff_pos_bot_notMem (hL : IsIML L) : IsConsistent L ↔ (.pos, .bot) ∉ L := by
  refine ⟨fun h hbot ↦ (h .bot).elim (fun hp ↦ hp hbot)
      (fun hn ↦ hn (hL.neg_mem_of_pos_bot_mem hbot .bot)), fun hbot A ↦ ?_⟩
  by_contra hboth; push Not at hboth
  exact hbot (hL.pos_bot_mem_iff_neg_top_mem.mpr
    (hL.neg_top_mem_of_pos_and_neg_mem hboth.1 hboth.2))
/-- In any IML $L$, consistency is equivalent to $(-, \top) \notin L$. -/
theorem isConsistent_iff_neg_top_notMem (hL : IsIML L) : IsConsistent L ↔ (.neg, .top) ∉ L :=
  hL.isConsistent_iff_pos_bot_notMem.trans (not_congr hL.pos_bot_mem_iff_neg_top_mem)
/-- In any IML $L$, consistency is equivalent to $L \ne \mathbf{SFo}$. -/
theorem isConsistent_iff_ne_univ (hL : IsIML L) : IsConsistent L ↔ L ≠ Set.univ := by
  refine ⟨fun h huniv ↦ (h .top).elim (fun hp ↦ hp (huniv ▸ Set.mem_univ _))
      (fun hn ↦ hn (huniv ▸ Set.mem_univ _)),
    fun hne ↦ hL.isConsistent_iff_pos_bot_notMem.mpr fun hbot ↦
      hne (Set.eq_univ_iff_forall.mpr fun ⟨α, A⟩ ↦ ?_)⟩
  cases α with
  | pos => exact hL.pos_mem_of_pos_bot_mem hbot A
  | neg => exact hL.neg_mem_of_pos_bot_mem hbot A

/-- For any IML $L$, the following 7 consistency conditions are equivalent:
1) $L$ is consistent (`IsConsistent L`); 2) $L^+ \ne \mathbf{Fo}$; 3) $L^- \ne \mathbf{Fo}$;
4) $(+, \bot) \notin L$; 5) $(-, \top) \notin L$;
6) $\forall p \in \mathbf{At}, (+, p) \notin L$; 7) $\forall p \in \mathbf{At}, (-, p) \notin L$. -/
theorem isConsistent_tfae (hL : IsIML L) :
    [IsConsistent L, posPart L ≠ Set.univ, negPart L ≠ Set.univ,
     (.pos, .bot) ∉ L, (.neg, .top) ∉ L,
     ∀ p : Atom, (.pos, .var p) ∉ L, ∀ p : Atom, (.neg, .var p) ∉ L].TFAE := by
  tfae_have 1 ↔ 4 := hL.isConsistent_iff_pos_bot_notMem
  tfae_have 4 ↔ 5 := not_congr hL.pos_bot_mem_iff_neg_top_mem
  tfae_have 4 → 6 := fun hbot p hp ↦
    hbot (hL.isSubstClosed (.pos, .var p) hp (fun _ ↦ .bot))
  tfae_have 6 → 2 := by
    intro h hall; have h0 : Formula.var 0 ∈ posPart L := by rw [hall]; trivial
    exact h 0 h0
  tfae_have 2 → 1 := by
    intro h; refine hL.isConsistent_iff_ne_univ.mpr fun huniv ↦ h ?_
    ext A; change (.pos, A) ∈ L ↔ True; rw [huniv]; simp
  tfae_have 5 → 7 := fun htop p hp ↦
    htop (hL.isSubstClosed (.neg, .var p) hp (fun _ ↦ .top))
  tfae_have 7 → 3 := by
    intro h hall; have h0 : Formula.var 0 ∈ negPart L := by rw [hall]; trivial
    exact h 0 h0
  tfae_have 3 → 1 := by
    intro h; refine hL.isConsistent_iff_ne_univ.mpr fun huniv ↦ h ?_
    ext A; change (.neg, A) ∈ L ↔ True; rw [huniv]; simp
  tfae_finish

/-- Equivalence of the four consistency formulations for an IML $L$ (Proposition 38):
1) $L$ is consistent (`IsConsistent L`, i.e., $\forall A \in \mathbf{Fo}, (+, A) \notin L \vee
(-, A) \notin L$); 2) $L \ne \mathbf{SFo}$; 3) $(+, \bot) \notin L$; 4) $(-, \top) \notin L$. -/
theorem isConsistent_paper_tfae (hL : IsIML L) :
    [IsConsistent L, L ≠ Set.univ, (.pos, .bot) ∉ L, (.neg, .top) ∉ L].TFAE := by
  tfae_have 1 ↔ 2 := hL.isConsistent_iff_ne_univ
  tfae_have 1 ↔ 3 := hL.isConsistent_iff_pos_bot_notMem
  tfae_have 3 ↔ 4 := not_congr hL.pos_bot_mem_iff_neg_top_mem
  tfae_finish

end IsIML

/-- A 1-world relational frame witness used to establish the consistency of $\mathbf{L}_{\min}$. -/
def unitFrame : Frame where
  World := Unit
  nonempty := ⟨()⟩
  le _ _ := True
  rel _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial

/-- Empty valuation on `unitFrame`. -/
def unitValuation : Valuation unitFrame where
  val _ := ∅
  isLeClosed _ _ _ h _ := h

/-- The minimal intuitionistic modal logic $\mathbf{L}_{\min}$ is consistent. -/
theorem isConsistent_L_min : IsConsistent L_min := by
  refine isIML_L_min.isConsistent_iff_pos_bot_notMem.mpr fun hbot ↦ ?_
  exact L_min_subset_logicOfClass C_all hbot unitFrame (Set.mem_univ _) unitValuation ()

end Papers.arxiv_2606_07348
