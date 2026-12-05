module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
   "Axiomatic Justification in Constructive Morse Set Theory", arXiv:2606.19707 (v1),
   https://arxiv.org/abs/2606.19707. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_19707.Defs

/-!
# Justification-Theoretic Logic Translations and Axiom Realizers

Formalization of the BHK justification-theoretic translations of propositional and bounded
predicate logic (`§4.4.22–4.4.35`) and explicit closed `morseLambda` realizers for all eight
propositional axioms (`1.4.1–1.4.8`) and all six bounded predicate axioms (`Appendix 1–6`) of
Douglas S. Bridges, *Axiomatic Justification in Constructive Morse Set Theory*
(`arXiv:2606.19707v1`, built over `Papers.arxiv_2606_19707.Defs` under standard Lean axioms).

## Main declarations

* **Auxiliary pair/triple/application lemmas (`ZFClass`)**: `ZFClass.jst_morseTriple_bex_iff`,
  `ZFClass.morseApp_eq_univ_of_not_cmem_dmn`, `ZFClass.cmem_dmn_of_morseApp_cmem_univ`.
* **Propositional logic translations (`ZFClass`)**: `ZFClass.jst_imp_const`,
  `ZFClass.jst_imp_distrib`, `ZFClass.jst_crd1_of_jst_conj`, `ZFClass.jst_crd2_of_jst_conj`,
  `ZFClass.jst_imp_conj`, `ZFClass.jst_morsePair_empty_disj`, `ZFClass.jst_morsePair_one_disj`,
  `ZFClass.jst_disj_elim`.
* **Bounded predicate logic translations and refutations (`ZFClass`)**: `ZFClass.jst_ball_elim`,
  `ZFClass.jst_bex_intro`, `ZFClass.jst_imp_ball_const`, `ZFClass.jst_bex_const_elim`,
  `ZFClass.not_forall_jst_bex_const_elim_crd2`, `ZFClass.jst_ball_imp_ball`,
  `ZFClass.jst_bex_imp_bex`, `ZFClass.not_forall_jst_bex_imp_bex_literal`.
* **Closed propositional axiom realizers (`ZFClass`)**: `ZFClass.propAxiom1Realizer`–
  `ZFClass.propAxiom8Realizer` and `ZFClass.jst_propAxiom1`–`ZFClass.jst_propAxiom8`.
* **Closed bounded predicate axiom realizers (`ZFClass`)**: `ZFClass.predAxiom1Realizer`–
  `ZFClass.predAxiom6Realizer` and `ZFClass.jst_predAxiom1`–`ZFClass.jst_predAxiom6`.

## Source correspondence

* `arXiv_Axiomatic_justification_theory_180626.tex`:
  `\subsection{4.4\ Theorems}` items 22–35, and `\section{Appendix: \ Axioms for Logic}`
  (propositional axioms `1.4.1–1.4.8` and predicate axioms `1–6` in bounded form over `A ∈ U`).

## Formalization notes

* **Statement discrepancy in 4.4.33 (`crd2 T` vs `crd3 T`)**: The source statement of item 33
  (`lines 1378–1388`) writes `crd'' T` (`crd2 T`) instead of `crd''' T` (`crd3 T`) in
  `F = ⋊ T ∈ J(⋁ x ∈ A, y) crd'' T`. By Axiom 4.3.9, `crd2 T` justifies `crd1 T ∈ A` while
  `crd3 T` justifies `y`. `ZFClass.jst_bex_const_elim` proves the repaired `crd3 T` statement,
  and `ZFClass.not_forall_jst_bex_const_elim_crd2` refutes the literal `crd2 T` statement
  universally for every `IsPreJustification`.
* **Statement discrepancy in 4.4.35 (`.F(crd1 T, crd1 (crd2 T))` vs `..F(crd1 T, crd2 T) crd3 T`)**:
  The source statement of item 35 (`lines 1628–1654`) writes `.F(crd' T, crd' crd'' T)` instead of
  `..F(crd' T, crd'' T) crd''' T` (compare line 1718 of the source proof, which computes
  `..F(crd' T, crd'' T) crd''' T`). `ZFClass.jst_bex_imp_bex` proves the repaired statement, and
  `ZFClass.not_forall_jst_bex_imp_bex_literal` refutes the literal statement universally for every
  `IsPreJustification`.
* **Bounded predicate axioms**: As noted in the source footnote (`line 1099`) and Conclusions
  (`equations (1)–(2)`), unrestricted quantification over `.univ` is inconsistent with the BHK
  quantifier axioms, so the Appendix predicate axioms are formalized over set-sized domains
  `A ᶜ∈ .univ` with explicit membership witnesses `jst P (.mem a A)` for axioms 1 and 2.
-/

@[expose] public section

open scoped ZFClass

namespace Papers.arxiv_2606_19707

universe u

namespace ZFClass

open _root_.ZFClass

/-! ### Auxiliary application and triple justification lemmas -/

/-- If `x ᶜ∉ dmn f`, then `morseApp f x` defaults to `.univ`. -/
theorem morseApp_eq_univ_of_not_cmem_dmn {f x : ZFClass.{u}} (hx : x ᶜ∉ dmn f) :
    morseApp f x = .univ := by
  rw [morseApp_def]
  apply morseThe_eq_univ_of_not_existsUnique
  rintro ⟨y, hy, _⟩
  exact hx (cmem_dmn_iff.mpr ⟨y, hy⟩)

/-- If `morseApp f x ᶜ∈ .univ`, then `x ᶜ∈ dmn f`. -/
theorem cmem_dmn_of_morseApp_cmem_univ {f x : ZFClass.{u}} (hfx : morseApp f x ᶜ∈ .univ) :
    x ᶜ∈ dmn f := by
  by_contra hnot
  rw [morseApp_eq_univ_of_not_cmem_dmn hnot] at hfx
  exact univ_notCMem_univ hfx

section PreJustification

variable {jst : ZFClass.{u} → CMSTFormula.{u} → Prop} [IsPreJustification jst]

/-- Unconditional characterization of ordered-triple justifications for bounded existential
quantification over a set-sized domain. -/
theorem jst_morseTriple_bex_iff {A a P Q : ZFClass.{u}} {u : ZFClass.{u} → CMSTFormula.{u}}
    (hA : A ᶜ∈ .univ) :
    jst (morseTriple a P Q) (.bex A u) ↔ jst P (.mem a A) ∧ jst Q (u a) := by
  rw [IsPreJustification.jst_bex_iff (jst := jst) hA]
  refine ⟨?_, ?_⟩
  · rintro ⟨htri, hP, hQ⟩
    obtain ⟨ha, hPu, hQu⟩ := isOrderedTriple_morseTriple_iff.mp htri
    rw [crd1_morseTriple ha hPu hQu, crd2_morseTriple ha hPu hQu] at hP
    rw [crd1_morseTriple ha hPu hQu, crd3_morseTriple ha hPu hQu] at hQ
    exact ⟨hP, hQ⟩
  · rintro ⟨hP, hQ⟩
    have ha : a ᶜ∈ .univ := cmem_univ_of_cmem (holds_of_jst hP)
    have hPu : P ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hP
    have hQu : Q ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hQ
    refine ⟨isOrderedTriple_morseTriple_iff.mpr ⟨ha, hPu, hQu⟩, ?_, ?_⟩
    · rwa [crd1_morseTriple ha hPu hQu, crd2_morseTriple ha hPu hQu]
    · rwa [crd1_morseTriple ha hPu hQu, crd3_morseTriple ha hPu hQu]

/-! ### Propositional logic translations -/

/-- Justification translation of `q → (p → q)`. -/
theorem jst_imp_const {p q : CMSTFormula.{u}} {F : ZFClass.{u}}
    (hF : F = morseLambda (justSet jst q) (fun Q ↦ morseLambda (justSet jst p) (fun _ ↦ Q))) :
    jst F (q.imp (p.imp q)) := by
  subst hF
  rw [IsPreJustification.jst_imp_iff (jst := jst)]
  refine isOnTo_morseLambda fun Q hQ ↦ ?_
  rw [cmem_justSet_iff, IsPreJustification.jst_imp_iff (jst := jst)]
  exact isOnTo_morseLambda fun _ _ ↦ hQ

/-- Justification translation of the implication distribution schema
`(p → (q → r)) → ((p → q) → (p → r))`. -/
theorem jst_imp_distrib {p q r : CMSTFormula.{u}} {X F : ZFClass.{u}}
    (hX : jst X (p.imp (q.imp r)))
    (hF : F = morseLambda (justSet jst (p.imp q))
      (fun Y ↦ morseLambda (justSet jst p) (fun P ↦ morseApp (morseApp X P) (morseApp Y P)))) :
    jst F ((p.imp q).imp (p.imp r)) := by
  subst hF
  rw [IsPreJustification.jst_imp_iff (jst := jst)]
  refine isOnTo_morseLambda fun Y hY ↦ ?_
  rw [cmem_justSet_iff, IsPreJustification.jst_imp_iff (jst := jst)]
  refine isOnTo_morseLambda fun P hP ↦ ?_
  have honX : IsOnTo (justSet jst p) (justSet jst (q.imp r)) X :=
    (IsPreJustification.jst_imp_iff (jst := jst) X p (q.imp r)).mp hX
  have honY : IsOnTo (justSet jst p) (justSet jst q) Y :=
    (IsPreJustification.jst_imp_iff (jst := jst) Y p q).mp (cmem_justSet_iff.mp hY)
  have hXP : morseApp X P ᶜ∈ justSet jst (q.imp r) := honX.morseApp_cmem hP
  have hYP : morseApp Y P ᶜ∈ justSet jst q := honY.morseApp_cmem hP
  have honXP : IsOnTo (justSet jst q) (justSet jst r) (morseApp X P) :=
    (IsPreJustification.jst_imp_iff (jst := jst) (morseApp X P) q r).mp
      (cmem_justSet_iff.mp hXP)
  exact honXP.morseApp_cmem hYP

/-- Left conjunction elimination at the justification level. -/
theorem jst_crd1_of_jst_conj {p q : CMSTFormula.{u}} {X : ZFClass.{u}}
    (hX : jst X (p.conj q)) : jst (crd1 X) p :=
  ((IsPreJustification.jst_conj_iff (jst := jst) X p q).mp hX).2.1

/-- Right conjunction elimination at the justification level. -/
theorem jst_crd2_of_jst_conj {p q : CMSTFormula.{u}} {X : ZFClass.{u}}
    (hX : jst X (p.conj q)) : jst (crd2 X) q :=
  ((IsPreJustification.jst_conj_iff (jst := jst) X p q).mp hX).2.2

/-- Justification translation of conjunction introduction `q → (p ∧ q)` given a justification of
`p`. -/
theorem jst_imp_conj {p q : CMSTFormula.{u}} {X F : ZFClass.{u}}
    (hX : jst X p)
    (hF : F = morseLambda (justSet jst q) (fun Y ↦ morsePair X Y)) :
    jst F (q.imp (p.conj q)) := by
  subst hF
  rw [IsPreJustification.jst_imp_iff (jst := jst)]
  refine isOnTo_morseLambda fun Y hY ↦ ?_
  rw [cmem_justSet_iff, jst_morsePair_conj_iff (jst := jst)]
  exact ⟨hX, cmem_justSet_iff.mp hY⟩

/-- Left disjunction introduction at the justification level. -/
theorem jst_morsePair_empty_disj {p q : CMSTFormula.{u}} {X : ZFClass.{u}} (hX : jst X p) :
    jst (morsePair ∅ X) (p.disj q) :=
  jst_morsePair_disj_iff.mpr (Or.inl ⟨rfl, hX⟩)

/-- Right disjunction introduction at the justification level. -/
theorem jst_morsePair_one_disj {p q : CMSTFormula.{u}} {X : ZFClass.{u}} (hX : jst X q) :
    jst (morsePair one X) (p.disj q) :=
  jst_morsePair_disj_iff.mpr (Or.inr ⟨rfl, hX⟩)

/-- Justification translation of disjunction elimination `(p ∨ q) → r` from a justification of
`(p → r) ∧ (q → r)`. -/
theorem jst_disj_elim {p q r : CMSTFormula.{u}} {X F : ZFClass.{u}}
    (hX : jst X ((p.imp r).conj (q.imp r)))
    (hF : F = morseLambda (justSet jst (p.disj q))
      (fun Y ↦ (propClass (crd1 Y = ∅) ∩ morseApp (crd1 X) (crd2 Y)) ∪
        (propClass (crd1 Y = one) ∩ morseApp (crd2 X) (crd2 Y)))) :
    jst F ((p.disj q).imp r) := by
  subst hF
  rw [IsPreJustification.jst_imp_iff (jst := jst)]
  refine isOnTo_morseLambda fun Y hY ↦ ?_
  obtain ⟨_, hX1, hX2⟩ :=
    (IsPreJustification.jst_conj_iff (jst := jst) X (p.imp r) (q.imp r)).mp hX
  have hon1 : IsOnTo (justSet jst p) (justSet jst r) (crd1 X) :=
    (IsPreJustification.jst_imp_iff (jst := jst) (crd1 X) p r).mp hX1
  have hon2 : IsOnTo (justSet jst q) (justSet jst r) (crd2 X) :=
    (IsPreJustification.jst_imp_iff (jst := jst) (crd2 X) q r).mp hX2
  obtain ⟨_, hdisj⟩ :=
    (IsPreJustification.jst_disj_iff (jst := jst) Y p q).mp (cmem_justSet_iff.mp hY)
  rcases hdisj with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · rw [propClass_eq_empty_branch hc1]
    exact hon1.morseApp_cmem (cmem_justSet_iff.mpr hc2)
  · rw [propClass_eq_one_branch hc1]
    exact hon2.morseApp_cmem (cmem_justSet_iff.mpr hc2)

/-! ### Bounded predicate logic translations and statement-discrepancy refutations -/

/-- Justification translation of bounded universal instantiation `(⋀ x ∈ A, u x) → u a`. -/
theorem jst_ball_elim {A a P X : ZFClass.{u}} {u : ZFClass.{u} → CMSTFormula.{u}}
    (hA : A ᶜ∈ .univ) (hP : jst P (.mem a A))
    (hX : X = morseLambda (justSet jst (CMSTFormula.ball A u))
      (fun F ↦ morseApp F (morsePair a P))) :
    jst X ((CMSTFormula.ball A u).imp (u a)) := by
  subst hX
  rw [IsPreJustification.jst_imp_iff (jst := jst)]
  refine isOnTo_morseLambda fun F hF ↦ ?_
  have hball := (jst_ball_iff_onClass_and_forall_jst (jst := jst) hA).mp (cmem_justSet_iff.mp hF)
  exact cmem_justSet_iff.mpr (hball.2 a P hP)

/-- Justification translation of bounded existential introduction `u a → (⋁ x ∈ A, u x)`. -/
theorem jst_bex_intro {A a P F : ZFClass.{u}} {u : ZFClass.{u} → CMSTFormula.{u}}
    (hA : A ᶜ∈ .univ) (hP : jst P (.mem a A))
    (hF : F = morseLambda (justSet jst (u a)) (fun Q ↦ morseTriple a P Q)) :
    jst F ((u a).imp (.bex A u)) := by
  subst hF
  rw [IsPreJustification.jst_imp_iff (jst := jst)]
  refine isOnTo_morseLambda fun Q hQ ↦ ?_
  rw [cmem_justSet_iff, jst_morseTriple_bex_iff (jst := jst) hA]
  exact ⟨hP, cmem_justSet_iff.mp hQ⟩

/-- Justification translation of vacuous bounded universal generalization `y → (⋀ x ∈ A, y)`. -/
theorem jst_imp_ball_const {A : ZFClass.{u}} {y : CMSTFormula.{u}} {F : ZFClass.{u}}
    (hA : A ᶜ∈ .univ)
    (hF : F = morseLambda (justSet jst y)
      (fun P ↦ morseLambda (depDomain jst A) (fun _ ↦ P))) :
    jst F (y.imp (.ball A (fun _ ↦ y))) := by
  subst hF
  rw [IsPreJustification.jst_imp_iff (jst := jst)]
  refine isOnTo_morseLambda fun P hP ↦ ?_
  rw [cmem_justSet_iff, jst_ball_const_iff (jst := jst) hA, ← mapsClass_eq_onClass_inter_toClass,
    cmem_mapsClass_iff_isOnTo_of_cmem_univ (cmem_univ_iff_depDomain_cmem_univ.mp hA)]
  exact isOnTo_morseLambda fun _ _ ↦ hP

/-- Repaired justification translation of vacuous bounded existential elimination
`(⋁ x ∈ A, y) → y`, projecting the third coordinate `crd3 T`. -/
theorem jst_bex_const_elim {A : ZFClass.{u}} {y : CMSTFormula.{u}} {F : ZFClass.{u}}
    (hA : A ᶜ∈ .univ)
    (hF : F = morseLambda (justSet jst (CMSTFormula.bex A (fun _ ↦ y))) (fun T ↦ crd3 T)) :
    jst F ((CMSTFormula.bex A (fun _ ↦ y)).imp y) := by
  subst hF
  rw [IsPreJustification.jst_imp_iff (jst := jst)]
  refine isOnTo_morseLambda fun T hT ↦ ?_
  rw [cmem_justSet_iff]
  exact ((jst_bex_const_iff (jst := jst) hA).mp (cmem_justSet_iff.mp hT)).2.2

private lemma morsePair_empty_empty_ne_empty :
    morsePair (∅ : ZFClass.{u}) ∅ ≠ ∅ := by
  intro h
  have hmem : ({(∅ : ZFSet.{u})} : ZFSet.{u}) ∈ ZFSet.pair ∅ ∅ := by
    simp [ZFSet.pair]
  rw [← SetLike.mem_coe, ← coe_pair, coe_empty, h] at hmem
  exact hmem

private lemma jst_pair_empty_bot_neg_conj :
    jst (morsePair (∅ : ZFClass.{u}) ∅) (CMSTFormula.bot.neg.conj CMSTFormula.bot.neg) ∧
      ∀ Z : ZFClass.{u}, jst Z (CMSTFormula.bot.neg.conj CMSTFormula.bot.neg) →
        Z = morsePair ∅ ∅ := by
  have h0 : jst (∅ : ZFClass.{u}) CMSTFormula.bot.neg :=
    not_holds_iff_jst_empty_neg.mp (by simp)
  refine ⟨jst_morsePair_conj_iff.mpr ⟨h0, h0⟩, fun Z hZ ↦ ?_⟩
  obtain ⟨hpair, h1, h2⟩ :=
    (IsPreJustification.jst_conj_iff (jst := jst) Z CMSTFormula.bot.neg CMSTFormula.bot.neg).mp hZ
  have hneg : justSet jst CMSTFormula.bot.neg = one :=
    not_holds_iff_justSet_neg_eq_one.mp (by simp)
  have hc1 : crd1 Z = ∅ := by
    rw [← cmem_one_iff, ← hneg, cmem_justSet_iff]
    exact h1
  have hc2 : crd2 Z = ∅ := by
    rw [← cmem_one_iff, ← hneg, cmem_justSet_iff]
    exact h2
  rw [hpair.eq_morsePair, hc1, hc2]

/-- Universal disproof of the literal `crd2 T` formulation of vacuous bounded existential
elimination for every `IsPreJustification`. -/
theorem not_forall_jst_bex_const_elim_crd2 :
    ¬ ∀ (A : ZFClass.{u}) (y : CMSTFormula.{u}) (F : ZFClass.{u}),
      A ᶜ∈ .univ ∧
        F = morseLambda (justSet jst (CMSTFormula.bex A (fun _ ↦ y))) (fun T ↦ crd2 T) →
        jst F ((CMSTFormula.bex A (fun _ ↦ y)).imp y) := by
  intro hall
  obtain ⟨P₀, hP₀⟩ :=
    (IsPreJustification.holds_iff_exists_jst (jst := jst) (.mem ∅ one)).mp empty_cmem_one
  have hP₀u : P₀ ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hP₀
  have ⟨y, Q, hQ, hP₀not⟩ :
      ∃ (y : CMSTFormula.{u}) (Q : ZFClass.{u}), jst Q y ∧ ¬ jst P₀ y := by
    by_cases hPe : P₀ = ∅
    · obtain ⟨hp_conj, huniq⟩ := jst_pair_empty_bot_neg_conj (jst := jst)
      refine ⟨CMSTFormula.bot.neg.conj CMSTFormula.bot.neg, morsePair ∅ ∅, hp_conj, fun h ↦ ?_⟩
      exact morsePair_empty_empty_ne_empty ((huniq P₀ h).symm.trans hPe)
    · refine ⟨CMSTFormula.bot.neg, ∅, not_holds_iff_jst_empty_neg.mp (by simp), fun h ↦ ?_⟩
      have hneg : justSet jst CMSTFormula.bot.neg = one :=
        not_holds_iff_justSet_neg_eq_one.mp (by simp)
      have hP1 : P₀ ᶜ∈ one := by
        rw [← hneg, cmem_justSet_iff]
        exact h
      exact hPe (cmem_one_iff.mp hP1)
  have hQu : Q ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hQ
  let T : ZFClass.{u} := morseTriple ∅ P₀ Q
  let F : ZFClass.{u} :=
    morseLambda (justSet jst (CMSTFormula.bex one (fun _ ↦ y))) (fun t ↦ crd2 t)
  have hT : T ᶜ∈ justSet jst (.bex one (fun _ ↦ y)) :=
    cmem_justSet_iff.mpr ((jst_morseTriple_bex_iff one_cmem_univ).mpr ⟨hP₀, hQ⟩)
  have hF : jst F ((CMSTFormula.bex one (fun _ ↦ y)).imp y) :=
    hall one y F ⟨one_cmem_univ, rfl⟩
  have honF : IsOnTo (justSet jst (.bex one (fun _ ↦ y))) (justSet jst y) F :=
    (IsPreJustification.jst_imp_iff (jst := jst) F _ y).mp hF
  have happ : morseApp F T ᶜ∈ justSet jst y := honF.morseApp_cmem hT
  have hcrd2 : crd2 T = P₀ := crd2_morseTriple empty_cmem_univ hP₀u hQu
  have happ_eq : morseApp F T = P₀ := by
    rw [morseApp_morseLambda hT (by rw [hcrd2]; exact hP₀u), hcrd2]
  rw [happ_eq, cmem_justSet_iff] at happ
  exact hP₀not happ

/-- Justification translation of bounded universal implication distribution
`(⋀ x ∈ A, (u x → v x)) → ((⋀ x ∈ A, u x) → (⋀ x ∈ A, v x))` (uncurried in `F`). -/
theorem jst_ball_imp_ball {A F G : ZFClass.{u}} {u v : ZFClass.{u} → CMSTFormula.{u}}
    (hA : A ᶜ∈ .univ) (hF : jst F (.ball A (fun x ↦ (u x).imp (v x))))
    (hG : G = morseLambda (justSet jst (CMSTFormula.ball A u))
      (fun Φ ↦ morseLambda (depDomain jst A)
        (fun t ↦ morseApp (morseApp F t) (morseApp Φ t)))) :
    jst G ((CMSTFormula.ball A u).imp (.ball A v)) := by
  subst hG
  rw [IsPreJustification.jst_imp_iff (jst := jst)]
  refine isOnTo_morseLambda fun Φ hΦ ↦ ?_
  rw [cmem_justSet_iff, IsPreJustification.jst_ball_iff (jst := jst) hA]
  have hFall := ((IsPreJustification.jst_ball_iff (jst := jst) hA F _).mp hF).2
  have hΦall :=
    ((IsPreJustification.jst_ball_iff (jst := jst) hA Φ u).mp (cmem_justSet_iff.mp hΦ)).2
  have hstep : ∀ t : ZFClass.{u}, t ᶜ∈ depDomain jst A →
      jst (morseApp (morseApp F t) (morseApp Φ t)) (v (crd1 t)) := by
    intro t ht
    have hFt : jst (morseApp F t) ((u (crd1 t)).imp (v (crd1 t))) := hFall t ht
    have hΦt : morseApp Φ t ᶜ∈ justSet jst (u (crd1 t)) := cmem_justSet_iff.mpr (hΦall t ht)
    have honFt : IsOnTo (justSet jst (u (crd1 t))) (justSet jst (v (crd1 t))) (morseApp F t) :=
      (IsPreJustification.jst_imp_iff (jst := jst) (morseApp F t) (u (crd1 t)) (v (crd1 t))).mp hFt
    exact cmem_justSet_iff.mp (honFt.morseApp_cmem hΦt)
  refine ⟨isOn_morseLambda_of_forall_cmem_univ fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact IsPreJustification.cmem_univ_of_jst (hstep t ht)
  · rw [morseApp_morseLambda ht (IsPreJustification.cmem_univ_of_jst (hstep t ht))]
    exact hstep t ht

/-- Repaired justification translation of bounded existential monotonicity
`(⋀ x ∈ A, (u x → v x)) → ((⋁ x ∈ A, u x) → (⋁ x ∈ A, v x))` (uncurried in `F`), applying
`morseApp F (morsePair (crd1 T) (crd2 T))` to `crd3 T`. -/
theorem jst_bex_imp_bex {A F G : ZFClass.{u}} {u v : ZFClass.{u} → CMSTFormula.{u}}
    (hA : A ᶜ∈ .univ) (hF : jst F (.ball A (fun x ↦ (u x).imp (v x))))
    (hG : G = morseLambda (justSet jst (CMSTFormula.bex A u))
      (fun T ↦ morseTriple (crd1 T) (crd2 T)
        (morseApp (morseApp F (morsePair (crd1 T) (crd2 T))) (crd3 T)))) :
    jst G ((CMSTFormula.bex A u).imp (.bex A v)) := by
  subst hG
  rw [IsPreJustification.jst_imp_iff (jst := jst)]
  refine isOnTo_morseLambda fun T hT ↦ ?_
  rw [cmem_justSet_iff]
  obtain ⟨hTtri, hT2, hT3⟩ :=
    (IsPreJustification.jst_bex_iff (jst := jst) hA T u).mp (cmem_justSet_iff.mp hT)
  have hFall := ((IsPreJustification.jst_ball_iff (jst := jst) hA F _).mp hF).2
  have hxA : crd1 T ᶜ∈ A := holds_of_jst hT2
  have hpair_d : morsePair (crd1 T) (crd2 T) ᶜ∈ depDomain jst A :=
    morsePair_cmem_depDomain_iff.mpr ⟨hxA, hT2⟩
  have hFpair : jst (morseApp F (morsePair (crd1 T) (crd2 T))) ((u (crd1 T)).imp (v (crd1 T))) := by
    have hraw := hFall (morsePair (crd1 T) (crd2 T)) hpair_d
    rwa [crd1_morsePair hTtri.crd1_cmem_univ hTtri.crd2_cmem_univ] at hraw
  have honFp :
      IsOnTo (justSet jst (u (crd1 T))) (justSet jst (v (crd1 T)))
        (morseApp F (morsePair (crd1 T) (crd2 T))) :=
    (IsPreJustification.jst_imp_iff (jst := jst) _ _ _).mp hFpair
  have hval :
      jst (morseApp (morseApp F (morsePair (crd1 T) (crd2 T))) (crd3 T)) (v (crd1 T)) :=
    cmem_justSet_iff.mp (honFp.morseApp_cmem (cmem_justSet_iff.mpr hT3))
  exact (jst_morseTriple_bex_iff hA).mpr ⟨hT2, hval⟩

/-- Universal disproof of the literal `morseApp F (morsePair (crd1 T) (crd1 (crd2 T)))`
formulation of bounded existential monotonicity for every `IsPreJustification`. -/
theorem not_forall_jst_bex_imp_bex_literal :
    ¬ ∀ (A : ZFClass.{u}) (u v : ZFClass.{u} → CMSTFormula.{u}) (F G : ZFClass.{u}),
      A ᶜ∈ .univ ∧ jst F (.ball A (fun x ↦ (u x).imp (v x))) ∧
        G = morseLambda (justSet jst (CMSTFormula.bex A u))
          (fun T ↦ morseTriple (crd1 T) (crd2 T)
            (morseApp F (morsePair (crd1 T) (crd1 (crd2 T))))) →
        jst G ((CMSTFormula.bex A u).imp (.bex A v)) := by
  intro hall
  let u : ZFClass.{u} → CMSTFormula.{u} := fun _ ↦ CMSTFormula.bot.neg
  let id₁ : ZFClass.{u} := morseLambda one (fun _ ↦ (∅ : ZFClass.{u}))
  let F : ZFClass.{u} := morseLambda (depDomain jst one) (fun _ ↦ id₁)
  have hneg : justSet jst CMSTFormula.bot.neg = one :=
    not_holds_iff_justSet_neg_eq_one.mp (by simp)
  have hid₁_jst : jst id₁ (CMSTFormula.bot.neg.imp CMSTFormula.bot.neg) := by
    rw [IsPreJustification.jst_imp_iff (jst := jst), hneg]
    exact isOnTo_morseLambda fun _ _ ↦ empty_cmem_one
  have hid₁_u : id₁ ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hid₁_jst
  have hF : jst F (.ball one (fun x ↦ (u x).imp (u x))) := by
    rw [IsPreJustification.jst_ball_iff (jst := jst) one_cmem_univ]
    refine ⟨isOn_morseLambda_of_forall_cmem_univ fun _ _ ↦ hid₁_u, fun t ht ↦ ?_⟩
    rw [morseApp_morseLambda ht hid₁_u]
    exact hid₁_jst
  obtain ⟨P₀, hP₀⟩ :=
    (IsPreJustification.holds_iff_exists_jst (jst := jst) (.mem ∅ one)).mp empty_cmem_one
  have hP₀u : P₀ ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hP₀
  have h0 : jst (∅ : ZFClass.{u}) CMSTFormula.bot.neg :=
    not_holds_iff_jst_empty_neg.mp (by simp)
  let T : ZFClass.{u} := morseTriple ∅ P₀ ∅
  have hT : T ᶜ∈ justSet jst (.bex one u) :=
    cmem_justSet_iff.mpr ((jst_morseTriple_bex_iff one_cmem_univ).mpr ⟨hP₀, h0⟩)
  let G : ZFClass.{u} := morseLambda (justSet jst (CMSTFormula.bex one u))
    (fun t ↦ morseTriple (crd1 t) (crd2 t) (morseApp F (morsePair (crd1 t) (crd1 (crd2 t)))))
  have hG : jst G ((CMSTFormula.bex one u).imp (.bex one u)) :=
    hall one u u F G ⟨one_cmem_univ, hF, rfl⟩
  have honG : IsOnTo (justSet jst (.bex one u)) (justSet jst (.bex one u)) G :=
    (IsPreJustification.jst_imp_iff (jst := jst) G _ _).mp hG
  have hTd : T ᶜ∈ dmn G := honG.2.1.symm ▸ hT
  have hbody_u :
      morseTriple (crd1 T) (crd2 T) (morseApp F (morsePair (crd1 T) (crd1 (crd2 T)))) ᶜ∈ .univ :=
    (cmem_dmn_morseLambda_iff.mp hTd).2
  have hT1 : crd1 T = ∅ := crd1_morseTriple empty_cmem_univ hP₀u empty_cmem_univ
  have hT2 : crd2 T = P₀ := crd2_morseTriple empty_cmem_univ hP₀u empty_cmem_univ
  rw [hT1, hT2] at hbody_u
  have hWu : morseApp F (morsePair ∅ (crd1 P₀)) ᶜ∈ .univ :=
    (morseTriple_cmem_univ_iff.mp hbody_u).2.2
  have hpair_d : morsePair ∅ (crd1 P₀) ᶜ∈ depDomain jst one := by
    have hdF : dmn F = depDomain jst one :=
      dmn_morseLambda_eq_of_forall_cmem_univ fun _ _ ↦ hid₁_u
    rw [← hdF]
    exact cmem_dmn_of_morseApp_cmem_univ hWu
  have hW_eq : morseApp F (morsePair ∅ (crd1 P₀)) = id₁ :=
    morseApp_morseLambda hpair_d hid₁_u
  have hGT : morseApp G T = morseTriple ∅ P₀ id₁ := by
    have hlam_eq :
        morseTriple (crd1 T) (crd2 T) (morseApp F (morsePair (crd1 T) (crd1 (crd2 T)))) =
          morseTriple ∅ P₀ id₁ := by
      rw [hT1, hT2, hW_eq]
    rw [morseApp_morseLambda hT
      (by rw [hlam_eq]; exact morseTriple_cmem_univ_iff.mpr ⟨empty_cmem_univ, hP₀u, hid₁_u⟩),
      hlam_eq]
  have hGT_jst : jst (morseTriple ∅ P₀ id₁) (.bex one u) := by
    rw [← hGT, ← cmem_justSet_iff (jst := jst)]
    exact honG.morseApp_cmem hT
  have hid₁_bot : jst id₁ CMSTFormula.bot.neg :=
    ((jst_morseTriple_bex_iff one_cmem_univ).mp hGT_jst).2
  have hid₁_empty : id₁ = ∅ := by
    rw [← cmem_one_iff, ← hneg, cmem_justSet_iff]
    exact hid₁_bot
  have hpair_mem : morsePair (∅ : ZFClass.{u}) ∅ ᶜ∈ id₁ :=
    morsePair_cmem_morseLambda_iff.mpr ⟨empty_cmem_one, empty_cmem_univ, rfl⟩
  rw [hid₁_empty] at hpair_mem
  exact notCMem_empty hpair_mem

/-! ### Explicit closed realizers for propositional and bounded predicate axioms -/

/-- Closed BHK realizer for propositional weakening `q → (p → q)`. -/
def propAxiom1Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q : CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst q) (fun Q ↦ morseLambda (justSet jst p) (fun _ ↦ Q))

theorem propAxiom1Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q : CMSTFormula.{u}) :
    propAxiom1Realizer jst p q =
      morseLambda (justSet jst q) (fun Q ↦ morseLambda (justSet jst p) (fun _ ↦ Q)) := rfl

/-- Closed BHK realizer for implication distribution `(p → (q → r)) → ((p → q) → (p → r))`. -/
def propAxiom2Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q r : CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst (p.imp (q.imp r)))
    (fun X ↦ morseLambda (justSet jst (p.imp q))
      (fun Y ↦ morseLambda (justSet jst p) (fun P ↦ morseApp (morseApp X P) (morseApp Y P))))

theorem propAxiom2Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q r : CMSTFormula.{u}) :
    propAxiom2Realizer jst p q r =
      morseLambda (justSet jst (p.imp (q.imp r)))
        (fun X ↦ morseLambda (justSet jst (p.imp q))
          (fun Y ↦ morseLambda (justSet jst p)
            (fun P ↦ morseApp (morseApp X P) (morseApp Y P)))) := rfl

/-- Closed BHK realizer for left conjunction elimination `(p ∧ q) → p`. -/
def propAxiom3Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q : CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst (p.conj q)) crd1

theorem propAxiom3Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q : CMSTFormula.{u}) :
    propAxiom3Realizer jst p q = morseLambda (justSet jst (p.conj q)) crd1 := rfl

/-- Closed BHK realizer for right conjunction elimination `(p ∧ q) → q`. -/
def propAxiom4Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q : CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst (p.conj q)) crd2

theorem propAxiom4Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q : CMSTFormula.{u}) :
    propAxiom4Realizer jst p q = morseLambda (justSet jst (p.conj q)) crd2 := rfl

/-- Closed BHK realizer for conjunction introduction `p → (q → (p ∧ q))`. -/
def propAxiom5Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q : CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst p) (fun X ↦ morseLambda (justSet jst q) (fun Y ↦ morsePair X Y))

theorem propAxiom5Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q : CMSTFormula.{u}) :
    propAxiom5Realizer jst p q =
      morseLambda (justSet jst p) (fun X ↦ morseLambda (justSet jst q) (fun Y ↦ morsePair X Y)) :=
  rfl

/-- Closed BHK realizer for left disjunction introduction `p → (p ∨ q)`. -/
def propAxiom6Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p : CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst p) (fun X ↦ morsePair ∅ X)

theorem propAxiom6Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p : CMSTFormula.{u}) :
    propAxiom6Realizer jst p = morseLambda (justSet jst p) (fun X ↦ morsePair ∅ X) := rfl

/-- Closed BHK realizer for right disjunction introduction `q → (p ∨ q)`. -/
def propAxiom7Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (q : CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst q) (fun X ↦ morsePair one X)

theorem propAxiom7Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (q : CMSTFormula.{u}) :
    propAxiom7Realizer jst q = morseLambda (justSet jst q) (fun X ↦ morsePair one X) := rfl

/-- Closed BHK realizer for disjunction elimination `((p → r) ∧ (q → r)) → ((p ∨ q) → r)`. -/
def propAxiom8Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q r : CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst ((p.imp r).conj (q.imp r)))
    (fun X ↦ morseLambda (justSet jst (p.disj q))
      (fun Y ↦ (propClass (crd1 Y = ∅) ∩ morseApp (crd1 X) (crd2 Y)) ∪
        (propClass (crd1 Y = one) ∩ morseApp (crd2 X) (crd2 Y))))

theorem propAxiom8Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p q r : CMSTFormula.{u}) :
    propAxiom8Realizer jst p q r =
      morseLambda (justSet jst ((p.imp r).conj (q.imp r)))
        (fun X ↦ morseLambda (justSet jst (p.disj q))
          (fun Y ↦ (propClass (crd1 Y = ∅) ∩ morseApp (crd1 X) (crd2 Y)) ∪
            (propClass (crd1 Y = one) ∩ morseApp (crd2 X) (crd2 Y)))) := rfl

/-- `propAxiom1Realizer jst p q` justifies `q → (p → q)`. -/
theorem jst_propAxiom1 (p q : CMSTFormula.{u}) :
    jst (propAxiom1Realizer jst p q) (q.imp (p.imp q)) :=
  jst_imp_const (propAxiom1Realizer_def jst p q)

/-- `propAxiom2Realizer jst p q r` justifies `(p → (q → r)) → ((p → q) → (p → r))`. -/
theorem jst_propAxiom2 (p q r : CMSTFormula.{u}) :
    jst (propAxiom2Realizer jst p q r) ((p.imp (q.imp r)).imp ((p.imp q).imp (p.imp r))) := by
  rw [propAxiom2Realizer_def, IsPreJustification.jst_imp_iff (jst := jst)]
  exact isOnTo_morseLambda fun X hX ↦
    cmem_justSet_iff.mpr (jst_imp_distrib (cmem_justSet_iff.mp hX) rfl)

/-- `propAxiom3Realizer jst p q` justifies `(p ∧ q) → p`. -/
theorem jst_propAxiom3 (p q : CMSTFormula.{u}) :
    jst (propAxiom3Realizer jst p q) ((p.conj q).imp p) := by
  rw [propAxiom3Realizer_def, IsPreJustification.jst_imp_iff (jst := jst)]
  exact isOnTo_morseLambda fun X hX ↦
    cmem_justSet_iff.mpr (jst_crd1_of_jst_conj (cmem_justSet_iff.mp hX))

/-- `propAxiom4Realizer jst p q` justifies `(p ∧ q) → q`. -/
theorem jst_propAxiom4 (p q : CMSTFormula.{u}) :
    jst (propAxiom4Realizer jst p q) ((p.conj q).imp q) := by
  rw [propAxiom4Realizer_def, IsPreJustification.jst_imp_iff (jst := jst)]
  exact isOnTo_morseLambda fun X hX ↦
    cmem_justSet_iff.mpr (jst_crd2_of_jst_conj (cmem_justSet_iff.mp hX))

/-- `propAxiom5Realizer jst p q` justifies `p → (q → (p ∧ q))`. -/
theorem jst_propAxiom5 (p q : CMSTFormula.{u}) :
    jst (propAxiom5Realizer jst p q) (p.imp (q.imp (p.conj q))) := by
  rw [propAxiom5Realizer_def, IsPreJustification.jst_imp_iff (jst := jst)]
  exact isOnTo_morseLambda fun X hX ↦
    cmem_justSet_iff.mpr (jst_imp_conj (cmem_justSet_iff.mp hX) rfl)

/-- `propAxiom6Realizer jst p` justifies `p → (p ∨ q)`. -/
theorem jst_propAxiom6 (p q : CMSTFormula.{u}) :
    jst (propAxiom6Realizer jst p) (p.imp (p.disj q)) := by
  rw [propAxiom6Realizer_def, IsPreJustification.jst_imp_iff (jst := jst)]
  exact isOnTo_morseLambda fun X hX ↦
    cmem_justSet_iff.mpr (jst_morsePair_empty_disj (cmem_justSet_iff.mp hX))

/-- `propAxiom7Realizer jst q` justifies `q → (p ∨ q)`. -/
theorem jst_propAxiom7 (p q : CMSTFormula.{u}) :
    jst (propAxiom7Realizer jst q) (q.imp (p.disj q)) := by
  rw [propAxiom7Realizer_def, IsPreJustification.jst_imp_iff (jst := jst)]
  exact isOnTo_morseLambda fun X hX ↦
    cmem_justSet_iff.mpr (jst_morsePair_one_disj (cmem_justSet_iff.mp hX))

/-- `propAxiom8Realizer jst p q r` justifies `((p → r) ∧ (q → r)) → ((p ∨ q) → r)`. -/
theorem jst_propAxiom8 (p q r : CMSTFormula.{u}) :
    jst (propAxiom8Realizer jst p q r) (((p.imp r).conj (q.imp r)).imp ((p.disj q).imp r)) := by
  rw [propAxiom8Realizer_def, IsPreJustification.jst_imp_iff (jst := jst)]
  exact isOnTo_morseLambda fun X hX ↦
    cmem_justSet_iff.mpr (jst_disj_elim (cmem_justSet_iff.mp hX) rfl)

/-- Closed BHK realizer for bounded universal instantiation `(⋀ x ∈ A, u x) → u a`. -/
def predAxiom1Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (A a P : ZFClass.{u}) (u : ZFClass.{u} → CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst (.ball A u)) (fun F ↦ morseApp F (morsePair a P))

theorem predAxiom1Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (A a P : ZFClass.{u}) (u : ZFClass.{u} → CMSTFormula.{u}) :
    predAxiom1Realizer jst A a P u =
      morseLambda (justSet jst (.ball A u)) (fun F ↦ morseApp F (morsePair a P)) := rfl

/-- Closed BHK realizer for bounded existential introduction `u a → (⋁ x ∈ A, u x)`. -/
def predAxiom2Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (a P : ZFClass.{u}) (u : ZFClass.{u} → CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst (u a)) (fun Q ↦ morseTriple a P Q)

theorem predAxiom2Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (a P : ZFClass.{u}) (u : ZFClass.{u} → CMSTFormula.{u}) :
    predAxiom2Realizer jst a P u =
      morseLambda (justSet jst (u a)) (fun Q ↦ morseTriple a P Q) := rfl

/-- Closed BHK realizer for vacuous bounded universal generalization `y → (⋀ x ∈ A, y)`. -/
def predAxiom3Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (A : ZFClass.{u}) (y : CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst y) (fun P ↦ morseLambda (depDomain jst A) (fun _ ↦ P))

theorem predAxiom3Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (A : ZFClass.{u}) (y : CMSTFormula.{u}) :
    predAxiom3Realizer jst A y =
      morseLambda (justSet jst y) (fun P ↦ morseLambda (depDomain jst A) (fun _ ↦ P)) := rfl

/-- Closed BHK realizer for vacuous bounded existential elimination `(⋁ x ∈ A, y) → y`. -/
def predAxiom4Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (A : ZFClass.{u}) (y : CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst (.bex A (fun _ ↦ y))) crd3

theorem predAxiom4Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (A : ZFClass.{u}) (y : CMSTFormula.{u}) :
    predAxiom4Realizer jst A y = morseLambda (justSet jst (.bex A (fun _ ↦ y))) crd3 := rfl

/-- Closed BHK realizer for bounded universal distribution
`(⋀ x ∈ A, (u x → v x)) → ((⋀ x ∈ A, u x) → (⋀ x ∈ A, v x))`. -/
def predAxiom5Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (A : ZFClass.{u}) (u v : ZFClass.{u} → CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst (CMSTFormula.ball A (fun x ↦ (u x).imp (v x))))
    (fun F ↦ morseLambda (justSet jst (CMSTFormula.ball A u))
      (fun Φ ↦ morseLambda (depDomain jst A) (fun t ↦ morseApp (morseApp F t) (morseApp Φ t))))

theorem predAxiom5Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (A : ZFClass.{u}) (u v : ZFClass.{u} → CMSTFormula.{u}) :
    predAxiom5Realizer jst A u v =
      morseLambda (justSet jst (CMSTFormula.ball A (fun x ↦ (u x).imp (v x))))
        (fun F ↦ morseLambda (justSet jst (CMSTFormula.ball A u))
          (fun Φ ↦ morseLambda (depDomain jst A)
            (fun t ↦ morseApp (morseApp F t) (morseApp Φ t)))) := rfl

/-- Closed BHK realizer for bounded existential monotonicity
`(⋀ x ∈ A, (u x → v x)) → ((⋁ x ∈ A, u x) → (⋁ x ∈ A, v x))`. -/
def predAxiom6Realizer (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (A : ZFClass.{u}) (u v : ZFClass.{u} → CMSTFormula.{u}) : ZFClass.{u} :=
  morseLambda (justSet jst (CMSTFormula.ball A (fun x ↦ (u x).imp (v x))))
    (fun F ↦ morseLambda (justSet jst (CMSTFormula.bex A u))
      (fun T ↦ morseTriple (crd1 T) (crd2 T)
        (morseApp (morseApp F (morsePair (crd1 T) (crd2 T))) (crd3 T))))

theorem predAxiom6Realizer_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (A : ZFClass.{u}) (u v : ZFClass.{u} → CMSTFormula.{u}) :
    predAxiom6Realizer jst A u v =
      morseLambda (justSet jst (CMSTFormula.ball A (fun x ↦ (u x).imp (v x))))
        (fun F ↦ morseLambda (justSet jst (CMSTFormula.bex A u))
          (fun T ↦ morseTriple (crd1 T) (crd2 T)
            (morseApp (morseApp F (morsePair (crd1 T) (crd2 T))) (crd3 T)))) := rfl

/-- `predAxiom1Realizer jst A a P u` justifies `(⋀ x ∈ A, u x) → u a`. -/
theorem jst_predAxiom1 {A a P : ZFClass.{u}} {u : ZFClass.{u} → CMSTFormula.{u}}
    (hA : A ᶜ∈ .univ) (hP : jst P (.mem a A)) :
    jst (predAxiom1Realizer jst A a P u) ((CMSTFormula.ball A u).imp (u a)) :=
  jst_ball_elim hA hP (predAxiom1Realizer_def jst A a P u)

/-- `predAxiom2Realizer jst a P u` justifies `u a → (⋁ x ∈ A, u x)`. -/
theorem jst_predAxiom2 {A a P : ZFClass.{u}} {u : ZFClass.{u} → CMSTFormula.{u}}
    (hA : A ᶜ∈ .univ) (hP : jst P (.mem a A)) :
    jst (predAxiom2Realizer jst a P u) ((u a).imp (.bex A u)) :=
  jst_bex_intro hA hP (predAxiom2Realizer_def jst a P u)

/-- `predAxiom3Realizer jst A y` justifies `y → (⋀ x ∈ A, y)`. -/
theorem jst_predAxiom3 {A : ZFClass.{u}} (hA : A ᶜ∈ .univ) (y : CMSTFormula.{u}) :
    jst (predAxiom3Realizer jst A y) (y.imp (.ball A (fun _ ↦ y))) :=
  jst_imp_ball_const hA (predAxiom3Realizer_def jst A y)

/-- `predAxiom4Realizer jst A y` justifies `(⋁ x ∈ A, y) → y`. -/
theorem jst_predAxiom4 {A : ZFClass.{u}} (hA : A ᶜ∈ .univ) (y : CMSTFormula.{u}) :
    jst (predAxiom4Realizer jst A y) ((CMSTFormula.bex A (fun _ ↦ y)).imp y) :=
  jst_bex_const_elim hA (predAxiom4Realizer_def jst A y)

/-- `predAxiom5Realizer jst A u v` justifies
`(⋀ x ∈ A, (u x → v x)) → ((⋀ x ∈ A, u x) → (⋀ x ∈ A, v x))`. -/
theorem jst_predAxiom5 {A : ZFClass.{u}} (hA : A ᶜ∈ .univ) (u v : ZFClass.{u} → CMSTFormula.{u}) :
    jst (predAxiom5Realizer jst A u v)
      ((CMSTFormula.ball A (fun x ↦ (u x).imp (v x))).imp
        ((CMSTFormula.ball A u).imp (.ball A v))) := by
  rw [predAxiom5Realizer_def, IsPreJustification.jst_imp_iff (jst := jst)]
  exact isOnTo_morseLambda fun F hF ↦
    cmem_justSet_iff.mpr (jst_ball_imp_ball hA (cmem_justSet_iff.mp hF) rfl)

/-- `predAxiom6Realizer jst A u v` justifies
`(⋀ x ∈ A, (u x → v x)) → ((⋁ x ∈ A, u x) → (⋁ x ∈ A, v x))`. -/
theorem jst_predAxiom6 {A : ZFClass.{u}} (hA : A ᶜ∈ .univ) (u v : ZFClass.{u} → CMSTFormula.{u}) :
    jst (predAxiom6Realizer jst A u v)
      ((CMSTFormula.ball A (fun x ↦ (u x).imp (v x))).imp
        ((CMSTFormula.bex A u).imp (.bex A v))) := by
  rw [predAxiom6Realizer_def, IsPreJustification.jst_imp_iff (jst := jst)]
  exact isOnTo_morseLambda fun F hF ↦
    cmem_justSet_iff.mpr (jst_bex_imp_bex hA (cmem_justSet_iff.mp hF) rfl)

end PreJustification

end ZFClass

end Papers.arxiv_2606_19707
