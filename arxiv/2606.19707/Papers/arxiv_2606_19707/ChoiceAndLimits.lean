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
# Choice Principles from Justification Sets and Limits on Unrestricted Quantification

Formalization of the unique-verification consequences, choice principles from justification sets,
revisited double-negation introduction, intensionality of justification sets, and impossibility of
unrestricted quantification over the universal class in Douglas S. Bridges, *Axiomatic
Justification in Constructive Morse Set Theory* (`arXiv:2606.19707v1`, §§4.4.36–4.4.41,
post-4.4.41 revisit of `p → ¬¬ p`, and `\subsection{Conclusions}`, under standard Lean axioms).

## Main declarations

* **Unique membership witnesses (`ZFClass`)**: `ZFClass.justWitnessMap`,
  `ZFClass.isOn_justWitnessMap`, `ZFClass.isFunction_justWitnessMap`,
  `ZFClass.dmn_justWitnessMap`, `ZFClass.morseApp_justWitnessMap`,
  `ZFClass.morsePair_cmem_depDomain_justSet_iff`, `ZFClass.justWitnessMap_cmem_onClass_and_apply`,
  `ZFClass.cmem_justSet_iff_morsePair_cmem_depDomain`,
  `ZFClass.cmem_justSet_iff_morsePair_justWitnessMap`.
* **Choice from justification sets (`ZFClass`)**: `ZFClass.jst_ball_bex_choice_iff`,
  `ZFClass.explicit_choice_from_justSet_jst`, `ZFClass.explicit_choice_from_justSet`,
  `ZFClass.not_forall_explicit_choice_from_justSet_crd3`, `ZFClass.exists_choice_from_justSet`,
  `ZFClass.exists_choice_from_justSet_of_forall`.
* **Double negation revisit & intensionality (`ZFClass`)**:
  `ZFClass.exists_jst_imp_neg_neg_via_choice`,
  `ZFClass.explicit_choice_imp_neg_neg_eq_const_empty_of`,
  `ZFClass.explicit_choice_imp_neg_neg_eq_const_empty`,
  `ZFClass.explicit_choice_imp_neg_neg_eq_const_empty_mem`,
  `ZFClass.justSet_bot_neg_ne_disj_self`, `ZFClass.exists_equivalent_formulas_justSet_ne`.
* **Impossibility of unrestricted quantification (`ZFClass`)**:
  `ZFClass.false_of_unrestricted_ball_axiom`, `ZFClass.false_of_unrestricted_bex_axiom`.

## Source correspondence

* `arXiv_Axiomatic_justification_theory_180626.tex`:
  `\subsection{4.4\ Theorems}` items 36–41, the post-4.4.41 revisit of `(p → ¬¬ p)`, and
  `\subsection{Conclusions}` equations `(1)` and `(2)`.

## Formalization notes

* **Item `4.4.39` duplication & post-`4.4.41` cross-references**: Item `4.4.39` in the source
  `.tex` restates `4.4.21` verbatim, and the subsequent revisit of `p → ¬¬ p` cites `(4.4.40)`
  and `(4.4.39)` where `4.4.41` and `4.4.40` apply respectively.
* **Item `4.4.40` statement discrepancy**: The displayed statement of `4.4.40` writes
  `\mathsf{crd}'''` (`crd3`) in the definition of the choice function `f`, whereas the proof (and
  its later application to `p → ¬¬ p`) uses `\mathsf{crd}'` (`crd1`), and establishes `rng f ⊆ B`
  rather than `rng f = B`. Both the repaired `crd1` theorem (`explicit_choice_from_justSet`) and a
  universal refutation of the literal `crd3` formulation
  (`not_forall_explicit_choice_from_justSet_crd3`) are formalized.
* **Conclusions equation `(1)` step compression**: The proof after `(1)` writes
  `\mathsf{on\ U\ is\ } F` where `(1)` yields `\mathsf{on\ dd\,U\ is\ } F`; in Lean,
  `false_of_unrestricted_ball_axiom` expands the intermediate step
  `depDomain jst .univ ᶜ∈ .univ` and `.univ = dmn (depDomain jst .univ) ᶜ∈ .univ`.
-/

@[expose] public section

open scoped ZFClass

namespace Papers.arxiv_2606_19707

universe u

namespace ZFClass

open _root_.ZFClass

/-! ### Preliminary lemmas on unique membership justifications -/

/-- Canonical map sending each justification `x` of `p` to the unique justification certifying
`x ᶜ∈ justSet jst p`. -/
def justWitnessMap (jst : ZFClass.{u} → CMSTFormula.{u} → Prop) (p : CMSTFormula.{u}) :
    ZFClass.{u} :=
  morseLambda (justSet jst p) (fun x ↦ morseThe (fun P ↦ jst P (.mem x (justSet jst p))))

theorem justWitnessMap_def (jst : ZFClass.{u} → CMSTFormula.{u} → Prop)
    (p : CMSTFormula.{u}) :
    justWitnessMap jst p =
      morseLambda (justSet jst p)
        (fun x ↦ morseThe (fun P ↦ jst P (.mem x (justSet jst p)))) := rfl

section Justification

variable {jst : ZFClass.{u} → CMSTFormula.{u} → Prop} [IsJustification jst]

/-- The definite description witness for `x ᶜ∈ justSet jst p` justifies `.mem x (justSet jst p)`
whenever `x ᶜ∈ justSet jst p`. -/
theorem jst_morseThe_mem_justSet {x : ZFClass.{u}} {p : CMSTFormula.{u}}
    (hx : x ᶜ∈ justSet jst p) :
    jst (morseThe (fun P ↦ jst P (.mem x (justSet jst p)))) (.mem x (justSet jst p)) :=
  morseThe_spec (IsJustification.existsUnique_jst_mem_justSet hx)

/-- The definite description witness for `x ᶜ∈ justSet jst p` belongs to `.univ`. -/
theorem morseThe_mem_justSet_cmem_univ {x : ZFClass.{u}} {p : CMSTFormula.{u}}
    (hx : x ᶜ∈ justSet jst p) :
    morseThe (fun P ↦ jst P (.mem x (justSet jst p))) ᶜ∈ .univ :=
  IsPreJustification.cmem_univ_of_jst (jst_morseThe_mem_justSet hx)

@[simp]
theorem isOn_justWitnessMap (p : CMSTFormula.{u}) :
    IsOn (justSet jst p) (justWitnessMap jst p) := by
  rw [justWitnessMap_def]
  exact isOn_morseLambda_of_forall_cmem_univ fun _ hx ↦ morseThe_mem_justSet_cmem_univ hx

@[simp]
theorem isFunction_justWitnessMap (p : CMSTFormula.{u}) :
    IsFunction (justWitnessMap jst p) :=
  (isOn_justWitnessMap p).1

/-- `justWitnessMap jst p` belongs to `onClass (justSet jst p)`. -/
theorem justWitnessMap_cmem_onClass (p : CMSTFormula.{u}) :
    justWitnessMap jst p ᶜ∈ onClass (justSet jst p) :=
  (cmem_onClass_iff_isOn_of_cmem_univ (justSet_cmem_univ p)).mpr (isOn_justWitnessMap p)

/-- `justWitnessMap jst p` belongs to `.univ`. -/
theorem justWitnessMap_cmem_univ (p : CMSTFormula.{u}) :
    justWitnessMap jst p ᶜ∈ .univ :=
  cmem_univ_of_cmem (justWitnessMap_cmem_onClass p)

@[simp]
theorem dmn_justWitnessMap (p : CMSTFormula.{u}) :
    dmn (justWitnessMap jst p) = justSet jst p :=
  ((isOn_def _ _).mp (isOn_justWitnessMap p)).2

@[simp]
theorem morseApp_justWitnessMap {x : ZFClass.{u}} {p : CMSTFormula.{u}}
    (hx : x ᶜ∈ justSet jst p) :
    morseApp (justWitnessMap jst p) x = morseThe (fun P ↦ jst P (.mem x (justSet jst p))) := by
  rw [justWitnessMap_def]
  exact morseApp_morseLambda hx (morseThe_mem_justSet_cmem_univ hx)

/-- Characterization of ordered pairs in the dependent domain of a justification set via unique
membership witnesses. -/
theorem morsePair_cmem_depDomain_justSet_iff {x P : ZFClass.{u}} {p : CMSTFormula.{u}} :
    morsePair x P ᶜ∈ depDomain jst (justSet jst p) ↔
      x ᶜ∈ justSet jst p ∧ P = morseThe (fun Q ↦ jst Q (.mem x (justSet jst p))) := by
  rw [morsePair_cmem_depDomain_iff]
  refine ⟨fun ⟨hx, hP⟩ ↦ ?_, fun ⟨hx, hP⟩ ↦ ?_⟩
  · exact ⟨hx, (morseThe_eq_of_existsUnique
      (IsJustification.existsUnique_jst_mem_justSet hx) hP).symm⟩
  · subst hP
    exact ⟨hx, jst_morseThe_mem_justSet hx⟩

/-- Every `x ᶜ∈ justSet jst p` pairs with `morseApp (justWitnessMap jst p) x` in
`depDomain jst (justSet jst p)`. -/
theorem morsePair_justWitnessMap_cmem_depDomain {x : ZFClass.{u}} {p : CMSTFormula.{u}}
    (hx : x ᶜ∈ justSet jst p) :
    morsePair x (morseApp (justWitnessMap jst p) x) ᶜ∈ depDomain jst (justSet jst p) := by
  rw [morsePair_cmem_depDomain_justSet_iff, morseApp_justWitnessMap hx]
  exact ⟨hx, rfl⟩

/-- `justWitnessMap` defines a function on `justSet jst p` whose pointwise value is the unique
membership witness. -/
theorem justWitnessMap_cmem_onClass_and_apply {ϕ : ZFClass.{u}} {p : CMSTFormula.{u}}
    (hϕ : ϕ = morseLambda (justSet jst p)
      (fun x ↦ morseThe (fun P ↦ jst P (.mem x (justSet jst p))))) :
    ϕ ᶜ∈ onClass (justSet jst p) ∧
      ∀ x : ZFClass.{u}, x ᶜ∈ justSet jst p →
        morseApp ϕ x = morseThe (fun P ↦ jst P (.mem x (justSet jst p))) := by
  rw [hϕ, ← justWitnessMap_def]
  exact ⟨justWitnessMap_cmem_onClass p, fun _ hx ↦ morseApp_justWitnessMap hx⟩

/-- Membership in `justSet jst p` is equivalent to membership of `(x, .ϕ x)` in
`depDomain jst (justSet jst p)`. -/
theorem cmem_justSet_iff_morsePair_cmem_depDomain {x ϕ : ZFClass.{u}} {p : CMSTFormula.{u}}
    (hϕ : ϕ = morseLambda (justSet jst p)
      (fun x ↦ morseThe (fun P ↦ jst P (.mem x (justSet jst p))))) :
    x ᶜ∈ justSet jst p ↔ morsePair x (morseApp ϕ x) ᶜ∈ depDomain jst (justSet jst p) := by
  rw [hϕ, ← justWitnessMap_def, morsePair_cmem_depDomain_justSet_iff]
  refine ⟨fun hx ↦ ⟨hx, morseApp_justWitnessMap hx⟩, fun h ↦ h.1⟩

/-- Specialization of the dependent-domain membership equivalence to `justWitnessMap jst p`. -/
theorem cmem_justSet_iff_morsePair_justWitnessMap {x : ZFClass.{u}} {p : CMSTFormula.{u}} :
    x ᶜ∈ justSet jst p ↔
      morsePair x (morseApp (justWitnessMap jst p) x) ᶜ∈ depDomain jst (justSet jst p) :=
  cmem_justSet_iff_morsePair_cmem_depDomain rfl

end Justification

/-! ### Principles of choice from justification sets -/

section PreJustificationChoice

variable {jst : ZFClass.{u} → CMSTFormula.{u} → Prop} [IsPreJustification jst]

/-- Characterization of justifications for `⋀ x ∈ A, ⋁ y ∈ B, u' x y` in choice-theoretic
form. -/
theorem jst_ball_bex_choice_iff {A B F : ZFClass.{u}}
    {u' : ZFClass.{u} → ZFClass.{u} → CMSTFormula.{u}}
    (hA : A ᶜ∈ .univ) (hB : B ᶜ∈ .univ) :
    jst F (.ball A (fun x ↦ .bex B (u' x))) ↔
      F ᶜ∈ onClass (depDomain jst A) ∧
        ∀ t : ZFClass.{u}, t ᶜ∈ depDomain jst A →
          IsOrderedTriple (morseApp F t) ∧
            jst (crd2 (morseApp F t)) (.mem (crd1 (morseApp F t)) B) ∧
            jst (crd3 (morseApp F t)) (u' (crd1 t) (crd1 (morseApp F t))) :=
  jst_ball_bex_iff hA hB

end PreJustificationChoice

section JustificationChoice

variable {jst : ZFClass.{u} → CMSTFormula.{u} → Prop} [IsJustification jst]

private lemma explicit_choice_pointwise {B F ϕ : ZFClass.{u}} {p : CMSTFormula.{u}}
    {u' : ZFClass.{u} → ZFClass.{u} → CMSTFormula.{u}}
    (hB : B ᶜ∈ .univ)
    (hF : jst F (.ball (justSet jst p) (fun x ↦ .bex B (u' x))))
    (hϕ : ϕ = morseLambda (justSet jst p)
      (fun x ↦ morseThe (fun P ↦ jst P (.mem x (justSet jst p)))))
    {x : ZFClass.{u}} (hx : x ᶜ∈ justSet jst p) :
    IsOrderedTriple (morseApp F (morsePair x (morseApp ϕ x))) ∧
      crd1 (morseApp F (morsePair x (morseApp ϕ x))) ᶜ∈ B ∧
      jst (crd3 (morseApp F (morsePair x (morseApp ϕ x))))
        (u' x (crd1 (morseApp F (morsePair x (morseApp ϕ x))))) := by
  have hspec := ((jst_ball_bex_choice_iff (justSet_cmem_univ p) hB).mp hF).2
  have hmem_dd :
      morsePair x (morseApp ϕ x) ᶜ∈ depDomain jst (justSet jst p) :=
    (cmem_justSet_iff_morsePair_cmem_depDomain hϕ).mp hx
  obtain ⟨htriple, hmemB, hjst⟩ := hspec _ hmem_dd
  have hϕ_app :
      morseApp ϕ x = morseThe (fun P ↦ jst P (.mem x (justSet jst p))) :=
    (justWitnessMap_cmem_onClass_and_apply hϕ).2 x hx
  have hcrd1_pair : crd1 (morsePair x (morseApp ϕ x)) = x := by
    refine crd1_morsePair (cmem_univ_of_cmem hx) ?_
    rw [hϕ_app]
    exact morseThe_mem_justSet_cmem_univ hx
  rw [hcrd1_pair] at hjst
  exact ⟨htriple, holds_of_jst hmemB, hjst⟩

/-- Explicit choice from a justification `F` of `⋀ x ∈ justSet jst p, ⋁ y ∈ B, u' x y`: the third
coordinate of `.F (x, .ϕ x)` justifies `u' x (.f x)` for `f` defined via `crd1`. -/
theorem explicit_choice_from_justSet_jst {B F ϕ f : ZFClass.{u}} {p : CMSTFormula.{u}}
    {u' : ZFClass.{u} → ZFClass.{u} → CMSTFormula.{u}}
    (hB : B ᶜ∈ .univ)
    (hF : jst F (.ball (justSet jst p) (fun x ↦ .bex B (u' x))))
    (hϕ : ϕ = morseLambda (justSet jst p)
      (fun x ↦ morseThe (fun P ↦ jst P (.mem x (justSet jst p)))))
    (hf : f = morseLambda (justSet jst p)
      (fun x ↦ crd1 (morseApp F (morsePair x (morseApp ϕ x))))) :
    ∀ x : ZFClass.{u}, x ᶜ∈ justSet jst p →
      jst (crd3 (morseApp F (morsePair x (morseApp ϕ x)))) (u' x (morseApp f x)) := by
  intro x hx
  obtain ⟨htriple, _, hjst⟩ := explicit_choice_pointwise hB hF hϕ hx
  have hf_app :
      morseApp f x = crd1 (morseApp F (morsePair x (morseApp ϕ x))) := by
    rw [hf]
    exact morseApp_morseLambda hx htriple.crd1_cmem_univ
  rwa [hf_app]

/-- Sharp explicit choice principle from justification sets: from a justification `F` of
`⋀ x ∈ justSet jst p, ⋁ y ∈ B, u' x y`, the function `f = ⋊ x ∈ justSet jst p, crd1 (.F (x, .ϕ x))`
maps `justSet jst p` into `B` and satisfies `(u' x (morseApp f x)).Holds` everywhere on
`justSet jst p`. -/
theorem explicit_choice_from_justSet {B F ϕ f : ZFClass.{u}} {p : CMSTFormula.{u}}
    {u' : ZFClass.{u} → ZFClass.{u} → CMSTFormula.{u}}
    (hB : B ᶜ∈ .univ)
    (hF : jst F (.ball (justSet jst p) (fun x ↦ .bex B (u' x))))
    (hϕ : ϕ = morseLambda (justSet jst p)
      (fun x ↦ morseThe (fun P ↦ jst P (.mem x (justSet jst p)))))
    (hf : f = morseLambda (justSet jst p)
      (fun x ↦ crd1 (morseApp F (morsePair x (morseApp ϕ x))))) :
    f ᶜ∈ onClass (justSet jst p) ∩ toClass B ∧
      ∀ x : ZFClass.{u}, x ᶜ∈ justSet jst p → (u' x (morseApp f x)).Holds := by
  refine ⟨?_, fun x hx ↦ holds_of_jst (explicit_choice_from_justSet_jst hB hF hϕ hf x hx)⟩
  rw [← mapsClass_eq_onClass_inter_toClass, hf]
  refine morseLambda_cmem_mapsClass (justSet_cmem_univ p) fun x hx ↦ ?_
  exact (explicit_choice_pointwise hB hF hϕ hx).2.1

/-- Universal refutation of the literal `crd3` formulation of explicit choice from justification
sets: for every justification relation `jst`, choosing `crd3` instead of `crd1` fails to produce
a map into `B`. -/
theorem not_forall_explicit_choice_from_justSet_crd3 :
    ¬ ∀ (B : ZFClass.{u}) (p : CMSTFormula.{u})
        (u' : ZFClass.{u} → ZFClass.{u} → CMSTFormula.{u}) (F ϕ f : ZFClass.{u}),
      B ᶜ∈ .univ ∧
        jst F (.ball (justSet jst p) (fun x ↦ .bex B (u' x))) ∧
        ϕ = morseLambda (justSet jst p)
          (fun x ↦ morseThe (fun P ↦ jst P (.mem x (justSet jst p)))) →
      f = morseLambda (justSet jst p)
        (fun x ↦ crd3 (morseApp F (morsePair x (morseApp ϕ x)))) →
      f ᶜ∈ onClass (justSet jst p) ∩ toClass B ∧
        ∀ x : ZFClass.{u}, x ᶜ∈ justSet jst p → (u' x (morseApp f x)).Holds := by
  intro hall
  let p : CMSTFormula.{u} := CMSTFormula.bot.neg
  let B : ZFClass.{u} := (({ZFSet.one} : ZFSet.{u}) : ZFClass.{u})
  let u' : ZFClass.{u} → ZFClass.{u} → CMSTFormula.{u} := fun _ _ ↦ CMSTFormula.bot.neg
  have hp_eq : justSet jst p = one :=
    not_holds_iff_justSet_neg_eq_one.mp (by simp)
  have hBu : B ᶜ∈ .univ := cmem_univ.mpr ⟨{ZFSet.one}, rfl⟩
  have hone_B : one.{u} ᶜ∈ B := by
    refine ⟨ZFSet.one, rfl, ?_⟩
    exact ZFSet.mem_singleton.mpr rfl
  obtain ⟨P₁, hP₁⟩ :=
    (IsPreJustification.holds_iff_exists_jst (jst := jst) (.mem one B)).mp hone_B
  have hP₁u : P₁ ᶜ∈ .univ := IsPreJustification.cmem_univ_of_jst hP₁
  let T₀ : ZFClass.{u} := morseTriple one P₁ ∅
  have hT₀_triple : IsOrderedTriple T₀ :=
    isOrderedTriple_morseTriple_iff.mpr ⟨one_cmem_univ, hP₁u, empty_cmem_univ⟩
  have hT₀u : T₀ ᶜ∈ .univ := hT₀_triple.cmem_univ
  let F : ZFClass.{u} := morseLambda (depDomain jst (justSet jst p)) (fun _ ↦ T₀)
  have hF : jst F (.ball (justSet jst p) (fun x ↦ .bex B (u' x))) := by
    rw [jst_ball_bex_iff (jst := jst) (justSet_cmem_univ p) hBu]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · rw [cmem_onClass_iff_isOn_of_cmem_univ
        (cmem_univ_iff_depDomain_cmem_univ.mp (justSet_cmem_univ p))]
      exact isOn_morseLambda_of_forall_cmem_univ fun _ _ ↦ hT₀u
    · have hFt : morseApp F t = T₀ := morseApp_morseLambda ht hT₀u
      rw [hFt]
      refine ⟨hT₀_triple, ?_, ?_⟩
      · rwa [crd1_morseTriple one_cmem_univ hP₁u empty_cmem_univ,
          crd2_morseTriple one_cmem_univ hP₁u empty_cmem_univ]
      · rw [crd3_morseTriple one_cmem_univ hP₁u empty_cmem_univ]
        exact not_holds_iff_jst_empty_neg.mp (by simp)
  let ϕ : ZFClass.{u} := justWitnessMap jst p
  let f : ZFClass.{u} :=
    morseLambda (justSet jst p) (fun x ↦ crd3 (morseApp F (morsePair x (morseApp ϕ x))))
  obtain ⟨hf_mem, _⟩ := hall B p u' F ϕ f ⟨hBu, hF, rfl⟩ rfl
  rw [← mapsClass_eq_onClass_inter_toClass,
    cmem_mapsClass_iff_isOnTo_of_cmem_univ (justSet_cmem_univ p)] at hf_mem
  have hempty_mem : (∅ : ZFClass.{u}) ᶜ∈ justSet jst p := by
    rw [hp_eq]
    exact empty_cmem_one
  have hf0_B : morseApp f ∅ ᶜ∈ B := hf_mem.morseApp_cmem hempty_mem
  have ht0_dd : morsePair ∅ (morseApp ϕ ∅) ᶜ∈ depDomain jst (justSet jst p) :=
    (cmem_justSet_iff_morsePair_cmem_depDomain rfl).mp hempty_mem
  have hFt0 : morseApp F (morsePair ∅ (morseApp ϕ ∅)) = T₀ :=
    morseApp_morseLambda ht0_dd hT₀u
  have hcrd3_T0 : crd3 (morseApp F (morsePair ∅ (morseApp ϕ ∅))) = ∅ := by
    rw [hFt0]
    exact crd3_morseTriple one_cmem_univ hP₁u empty_cmem_univ
  have hf0_eq : morseApp f ∅ = ∅ := by
    have hf0_eval := morseApp_morseLambda (A := justSet jst p)
      (τ := fun x ↦ crd3 (morseApp F (morsePair x (morseApp ϕ x))))
      hempty_mem (by rw [hcrd3_T0]; exact empty_cmem_univ)
    exact hf0_eval.trans hcrd3_T0
  rw [hf0_eq] at hf0_B
  obtain ⟨z, hz_eq, hz_mem⟩ := hf0_B
  rw [SetLike.mem_coe, ZFSet.mem_singleton] at hz_mem
  rw [hz_mem, ← one_def] at hz_eq
  exact empty_ne_one hz_eq.symm

/-- Existential choice principle from justification sets: if `B ᶜ∈ .univ` and every member of
`justSet jst p` has a witness in `B` satisfying `u' x y`, then there exists a class function from
`justSet jst p` to `B` realizing `u' x (.f x)` on `justSet jst p`. -/
theorem exists_choice_from_justSet {B : ZFClass.{u}} {p : CMSTFormula.{u}}
    {u' : ZFClass.{u} → ZFClass.{u} → CMSTFormula.{u}}
    (hB : B ᶜ∈ .univ)
    (hball : (CMSTFormula.ball (justSet jst p) (fun x ↦ .bex B (u' x))).Holds) :
    ∃ f : ZFClass.{u},
      f ᶜ∈ onClass (justSet jst p) ∩ toClass B ∧
        ∀ x : ZFClass.{u}, x ᶜ∈ justSet jst p → (u' x (morseApp f x)).Holds := by
  obtain ⟨F, hF⟩ := (IsPreJustification.holds_iff_exists_jst (jst := jst) _).mp hball
  let ϕ : ZFClass.{u} := justWitnessMap jst p
  let f : ZFClass.{u} :=
    morseLambda (justSet jst p) (fun x ↦ crd1 (morseApp F (morsePair x (morseApp ϕ x))))
  exact ⟨f, explicit_choice_from_justSet hB hF rfl rfl⟩

/-- Choice from justification sets stated directly with a meta-level bounded existential
hypothesis. -/
theorem exists_choice_from_justSet_of_forall {B : ZFClass.{u}} {p : CMSTFormula.{u}}
    {u' : ZFClass.{u} → ZFClass.{u} → CMSTFormula.{u}}
    (hB : B ᶜ∈ .univ)
    (h : ∀ x : ZFClass.{u}, x ᶜ∈ justSet jst p →
      ∃ y : ZFClass.{u}, y ᶜ∈ B ∧ (u' x y).Holds) :
    ∃ f : ZFClass.{u},
      f ᶜ∈ onClass (justSet jst p) ∩ toClass B ∧
        ∀ x : ZFClass.{u}, x ᶜ∈ justSet jst p → (u' x (morseApp f x)).Holds :=
  exists_choice_from_justSet hB
    (CMSTFormula.holds_ball.mpr fun x hx ↦ CMSTFormula.holds_bex.mpr (h x hx))

end JustificationChoice

/-! ### Double-negation revisit and intensionality of justification sets -/

section RevisitAndIntensionality

section JustificationRevisit

variable {jst : ZFClass.{u} → CMSTFormula.{u} → Prop} [IsJustification jst]

/-- Derivation of a justification for double-negation introduction `p → ¬¬ p` via existential
choice from `justSet jst p`. -/
theorem exists_jst_imp_neg_neg_via_choice (p : CMSTFormula.{u}) :
    ∃ f : ZFClass.{u}, jst f (p.imp p.neg.neg) := by
  have hB : justSet jst p.neg.neg ᶜ∈ .univ := justSet_cmem_univ p.neg.neg
  have hball :
      (CMSTFormula.ball (justSet jst p)
        (fun _ ↦ .bex (justSet jst p.neg.neg) (fun y ↦ .mem y (justSet jst p.neg.neg)))).Holds := by
    rw [CMSTFormula.holds_ball]
    intro x hx
    have hp : p.Holds := holds_of_jst (cmem_justSet_iff.mp hx)
    have hjnn : justSet jst p.neg.neg = one := justSet_neg_neg_eq_one_of_holds hp
    rw [CMSTFormula.holds_bex]
    refine ⟨∅, ?_, ?_⟩ <;> rw [hjnn] <;> exact empty_cmem_one
  obtain ⟨f, hf_mem, _⟩ := exists_choice_from_justSet hB hball
  rw [← justSet_imp_eq_onClass_inter_toClass, cmem_justSet_iff] at hf_mem
  exact ⟨f, hf_mem⟩

/-- Any explicit choice function from `justSet jst p` into `justSet jst p.neg.neg` equals the
constant-`∅` function on `justSet jst p`. -/
theorem explicit_choice_imp_neg_neg_eq_const_empty_of {F ϕ f : ZFClass.{u}}
    {p : CMSTFormula.{u}} {u' : ZFClass.{u} → ZFClass.{u} → CMSTFormula.{u}}
    (hF : jst F (.ball (justSet jst p) (fun x ↦ .bex (justSet jst p.neg.neg) (u' x))))
    (hϕ : ϕ = morseLambda (justSet jst p)
      (fun x ↦ morseThe (fun P ↦ jst P (.mem x (justSet jst p)))))
    (hf : f = morseLambda (justSet jst p)
      (fun x ↦ crd1 (morseApp F (morsePair x (morseApp ϕ x))))) :
    f = morseLambda (justSet jst p) (fun _ ↦ ∅) := by
  obtain ⟨hf_mem, _⟩ := explicit_choice_from_justSet (justSet_cmem_univ p.neg.neg) hF hϕ hf
  rw [← justSet_imp_eq_onClass_inter_toClass, cmem_justSet_imp_neg_neg_iff] at hf_mem
  exact hf_mem

/-- Explicit-choice characterization of justifications of `p → ¬¬ p` using reflexivity in
`justSet jst p.neg.neg`, recovering the constant-`∅` function on `justSet jst p`. -/
theorem explicit_choice_imp_neg_neg_eq_const_empty {F ϕ f : ZFClass.{u}} {p : CMSTFormula.{u}}
    (hF : jst F (.ball (justSet jst p)
      (fun _ ↦ .bex (justSet jst p.neg.neg) (fun y ↦ .eq y y))))
    (hϕ : ϕ = morseLambda (justSet jst p)
      (fun x ↦ morseThe (fun P ↦ jst P (.mem x (justSet jst p)))))
    (hf : f = morseLambda (justSet jst p)
      (fun x ↦ crd1 (morseApp F (morsePair x (morseApp ϕ x))))) :
    f = morseLambda (justSet jst p) (fun _ ↦ ∅) :=
  explicit_choice_imp_neg_neg_eq_const_empty_of hF hϕ hf

/-- Explicit-choice characterization of justifications of `p → ¬¬ p` using membership in
`justSet jst p.neg.neg`, recovering the constant-`∅` function on `justSet jst p`. -/
theorem explicit_choice_imp_neg_neg_eq_const_empty_mem {F ϕ f : ZFClass.{u}}
    {p : CMSTFormula.{u}}
    (hF : jst F (.ball (justSet jst p)
      (fun _ ↦ .bex (justSet jst p.neg.neg) (fun y ↦ .mem y (justSet jst p.neg.neg)))))
    (hϕ : ϕ = morseLambda (justSet jst p)
      (fun x ↦ morseThe (fun P ↦ jst P (.mem x (justSet jst p)))))
    (hf : f = morseLambda (justSet jst p)
      (fun x ↦ crd1 (morseApp F (morsePair x (morseApp ϕ x))))) :
    f = morseLambda (justSet jst p) (fun _ ↦ ∅) :=
  explicit_choice_imp_neg_neg_eq_const_empty_of hF hϕ hf

end JustificationRevisit

section PreJustificationIntensionality

variable {jst : ZFClass.{u} → CMSTFormula.{u} → Prop} [IsPreJustification jst]

/-- The valid formula `¬ ⊥` and its self-disjunction `(¬ ⊥) ∨ (¬ ⊥)` both hold yet have distinct
justification sets (`one` versus a set containing `morsePair ∅ ∅` and `morsePair one ∅`). -/
theorem justSet_bot_neg_ne_disj_self :
    CMSTFormula.bot.neg.Holds ∧
      (CMSTFormula.bot.neg.disj CMSTFormula.bot.neg).Holds ∧
      justSet jst CMSTFormula.bot.neg ≠
        justSet jst (CMSTFormula.bot.neg.disj CMSTFormula.bot.neg) := by
  refine ⟨by simp, by simp, fun heq ↦ ?_⟩
  have h1 : justSet jst CMSTFormula.bot.neg = one :=
    not_holds_iff_justSet_neg_eq_one.mp (by simp)
  have hj0 : jst ∅ CMSTFormula.bot.neg :=
    not_holds_iff_jst_empty_neg.mp (by simp)
  have hmem0 :
      morsePair (∅ : ZFClass.{u}) ∅ ᶜ∈
        justSet jst (CMSTFormula.bot.neg.disj CMSTFormula.bot.neg) := by
    rw [cmem_justSet_iff, jst_morsePair_disj_iff (jst := jst)]
    exact Or.inl ⟨rfl, hj0⟩
  have hmem1 :
      morsePair one.{u} ∅ ᶜ∈
        justSet jst (CMSTFormula.bot.neg.disj CMSTFormula.bot.neg) := by
    rw [cmem_justSet_iff, jst_morsePair_disj_iff (jst := jst)]
    exact Or.inr ⟨rfl, hj0⟩
  rw [← heq, h1, cmem_one_iff] at hmem0 hmem1
  have hpair_eq : morsePair (∅ : ZFClass.{u}) ∅ = morsePair one ∅ :=
    hmem0.trans hmem1.symm
  exact empty_ne_one (morsePair_inj_of_cmem_univ empty_cmem_univ empty_cmem_univ hpair_eq).1

/-- Justification sets are intensional: there exist logically equivalent true formulas with
distinct justification sets. -/
theorem exists_equivalent_formulas_justSet_ne :
    ∃ p q : CMSTFormula.{u}, p.Holds ∧ q.Holds ∧ justSet jst p ≠ justSet jst q :=
  ⟨CMSTFormula.bot.neg, CMSTFormula.bot.neg.disj CMSTFormula.bot.neg,
    justSet_bot_neg_ne_disj_self⟩

end PreJustificationIntensionality

end RevisitAndIntensionality

/-! ### Impossibility of unrestricted quantification over `U` -/

section Conclusions

/-- Replacing the bounded universal justification axiom with unrestricted universal quantification
over `.univ` leads to a contradiction (`False`), even assuming only truth-existence soundness
and `.univ`-membership of justifications. -/
theorem false_of_unrestricted_ball_axiom
    {jst : ZFClass.{u} → CMSTFormula.{u} → Prop}
    (hholds : ∀ p : CMSTFormula.{u}, p.Holds ↔ ∃ P : ZFClass.{u}, jst P p)
    (huniv : ∀ {P : ZFClass.{u}} {p : CMSTFormula.{u}}, jst P p → P ᶜ∈ .univ)
    (hball : ∀ (F : ZFClass.{u}) (u : ZFClass.{u} → CMSTFormula.{u}),
      jst F (.ball .univ u) ↔
        IsOn (depDomain jst .univ) F ∧
          ∀ t : ZFClass.{u}, t ᶜ∈ depDomain jst .univ → jst (morseApp F t) (u (crd1 t))) :
    False := by
  have hall_eq : (CMSTFormula.ball .univ (fun x ↦ .eq x x)).Holds := fun _ _ ↦ rfl
  obtain ⟨F, hF⟩ := (hholds _).mp hall_eq
  have hFu : F ᶜ∈ .univ := huniv hF
  have hFon : IsOn (depDomain jst .univ) F := ((hball F (fun x ↦ .eq x x)).mp hF).1
  rw [isOn_def] at hFon
  have hdd_univ : depDomain jst .univ ᶜ∈ .univ := by
    rw [← hFon.2]
    exact hFon.1.dmn_cmem_univ hFu
  have hdmn_dd : dmn (depDomain jst .univ) = .univ := by
    refine eq_iff_forall_cmem.mpr fun x ↦ ?_
    rw [cmem_dmn_iff]
    refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [depDomain_def, morsePair_cmem_classify2_iff] at hP
      exact hP.1
    · obtain ⟨P, hP⟩ := (hholds (.mem x .univ)).mp hx
      refine ⟨P, ?_⟩
      rw [depDomain_def, morsePair_cmem_classify2_iff]
      exact ⟨hx, huniv hP, hx, hP⟩
  have huniv_mem : (.univ : ZFClass.{u}) ᶜ∈ .univ := by
    have hmem : dmn (depDomain jst .univ) ᶜ∈ .univ :=
      (isRelation_depDomain .univ).dmn_cmem_univ hdd_univ
    rwa [hdmn_dd] at hmem
  exact univ_notCMem_univ huniv_mem

/-- Replacing the bounded existential justification axiom with an unrestricted existential
justification axiom leads to a contradiction (`False`), assuming truth-existence soundness,
`.univ`-membership of justifications, and `.univ`-membership of justification sets. -/
theorem false_of_unrestricted_bex_axiom
    {jst : ZFClass.{u} → CMSTFormula.{u} → Prop}
    (hholds : ∀ p : CMSTFormula.{u}, p.Holds ↔ ∃ P : ZFClass.{u}, jst P p)
    (huniv : ∀ {P : ZFClass.{u}} {p : CMSTFormula.{u}}, jst P p → P ᶜ∈ .univ)
    (hjust : ∀ p : CMSTFormula.{u}, justSet jst p ᶜ∈ .univ)
    (hbex : ∀ (A T : ZFClass.{u}) (u : ZFClass.{u} → CMSTFormula.{u}),
      jst T (.bex A u) ↔
        IsOrderedTriple T ∧
          jst (crd2 T) (.mem (crd1 T) A) ∧ jst (crd3 T) (u (crd1 T))) :
    False := by
  let q : CMSTFormula.{u} := .bex .univ (fun z ↦ .eq z z)
  have hS_iff : ∀ T : ZFClass.{u}, T ᶜ∈ justSet jst q ↔ jst T q := fun T ↦ by
    rw [justSet_def, cmem_classify_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨huniv h, h⟩⟩
  let S : ZFClass.{u} := justSet jst q
  have hSu : S ᶜ∈ .univ := hjust q
  have hsurj : ∀ x : ZFClass.{u}, x ᶜ∈ .univ → ∃ T : ZFClass.{u}, T ᶜ∈ S ∧ crd1 T = x := by
    intro x hx
    obtain ⟨α, hα⟩ := (hholds (.mem x .univ)).mp hx
    obtain ⟨β, hβ⟩ := (hholds (.eq x x)).mp rfl
    have hαu : α ᶜ∈ .univ := huniv hα
    have hβu : β ᶜ∈ .univ := huniv hβ
    refine ⟨morseTriple x α β, ?_, crd1_morseTriple hx hαu hβu⟩
    rw [hS_iff, hbex]
    refine ⟨isOrderedTriple_morseTriple_iff.mpr ⟨hx, hαu, hβu⟩, ?_, ?_⟩
    · rwa [crd1_morseTriple hx hαu hβu, crd2_morseTriple hx hαu hβu]
    · rwa [crd1_morseTriple hx hαu hβu, crd3_morseTriple hx hαu hβu]
  let f : ZFClass.{u} := morseLambda S crd1
  have hf_fun : IsFunction f := isFunction_morseLambda S crd1
  have hf_dmn : dmn f = S := by
    refine dmn_morseLambda_eq_of_forall_cmem_univ fun T hTS ↦ ?_
    have hT_jst : jst T q := (hS_iff T).mp hTS
    exact ((hbex .univ T (fun z ↦ .eq z z)).mp hT_jst).1.crd1_cmem_univ
  have hf_rng_univ : rng f ᶜ∈ .univ :=
    hf_fun.rng_cmem_univ (hf_dmn.symm ▸ hSu)
  have hf_rng_eq : rng f = .univ := by
    refine eq_iff_forall_cmem.mpr fun x ↦ ?_
    refine ⟨fun hx ↦ cmem_univ_of_cmem hx, fun hx ↦ ?_⟩
    obtain ⟨T, hTS, hT_crd⟩ := hsurj x hx
    rw [cmem_rng_iff]
    refine ⟨T, ?_⟩
    rw [morsePair_cmem_morseLambda_iff]
    exact ⟨hTS, hx, hT_crd.symm⟩
  rw [hf_rng_eq] at hf_rng_univ
  exact univ_notCMem_univ hf_rng_univ

end Conclusions

end ZFClass

end Papers.arxiv_2606_19707
