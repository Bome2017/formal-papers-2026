module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Schmidt, Mohamed Maizia, Victor
   Lagerkvist, Johannes K. Fichte, "Representative Sets in Propositional Abduction",
   arXiv:2607.21183, https://arxiv.org/abs/2607.21183, DOI: https://doi.org/10.4204/EPTCS.450.1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21183.ClassicalLemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

/-!
# Classical Complexity Classifications of `RepABD(Γ)` and `RepABDsub(Γ)` (Section 4)

This module completes Section 4 of *Representative Sets in Propositional Abduction*
(`arXiv:2607.21183`), proving Lemmas 4.6 and 4.7 and both full 5-way complexity classifications
strictly under standard Lean axioms, together with concrete non-degenerate joint-hypothesis
non-vacuity witnesses:

- **Theorem 4.5 (`theorem_RepABD_classification`)**: complete 5-way classification of `RepABD(Γ)`.
- **Lemma 4.6 (`lemma_RepABDsub_inP`)**: `Γ ⊆ ⟨EP⁻⟩_≠ ∨ Γ ⊆ ⟨EN⁻⟩_≠ → RepABDsub(Γ) ∈ P`.
- **Lemma 4.7 (`lemma_RepABDsub_coNP_hard`)**: `R_= ∈ ⟨Γ⟩_≠ → RepABDsub(Γ)` is `coNP`-hard.
- **Theorem 4.9 (`theorem_RepABDsub_classification`)**: complete 5-way classification of
  `RepABDsub(Γ)`.
-/

public section

namespace Papers.arxiv_2607_21183

open Cslib.Complexity Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Bounded-Arity Finite Subtypes of `EP⁻` and `EN⁻` & Shared `P` Deciders -/

/-- Finite subtype of `EPNegRel` with arity at most `N`. -/
abbrev EPNegRelFin (N : ℕ) : Type := {r : EPNegRel // epNegArity r ≤ N}

private instance (N : ℕ) : Finite (EPNegRelFin N) := by
  refine Finite.of_injective
    (fun s : EPNegRelFin N => match hs : s.1 with
      | .negUnit => (none : Option (Fin (N + 1)))
      | .posClause k =>
        some ⟨k, Nat.lt_succ_of_le (by simpa [hs, epNegArity_posClause] using s.2)⟩) ?_
  rintro ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ heq
  apply Subtype.ext
  cases r₁ <;> cases r₂ <;> simp_all

/-- Encoding of `EPNegRelFin N` inheriting the exact bit representation of `encEPNegRel`. -/
@[expose]
def encEPNegRelFin (N : ℕ) : EPNegRelFin N ↪ List Bool :=
  Function.Embedding.trans ⟨Subtype.val, Subtype.val_injective⟩ encEPNegRel

/-- `encEPNegRelFin` agrees with `encEPNegRel` on the underlying relation symbol. -/
theorem encEPNegRelFin_apply (N : ℕ) (r : EPNegRelFin N) :
    encEPNegRelFin N r = encEPNegRel r.1 := rfl

/-- Finite subtype of `ENPosRel` with arity at most `N`. -/
abbrev ENPosRelFin (N : ℕ) : Type := {r : ENPosRel // enPosArity r ≤ N}

private instance (N : ℕ) : Finite (ENPosRelFin N) := by
  refine Finite.of_injective
    (fun s : ENPosRelFin N => match hs : s.1 with
      | .posUnit => (none : Option (Fin (N + 1)))
      | .negClause k =>
        some ⟨k, Nat.lt_succ_of_le (by simpa [hs, enPosArity_negClause] using s.2)⟩) ?_
  rintro ⟨r₁, h₁⟩ ⟨r₂, h₂⟩ heq
  apply Subtype.ext
  cases r₁ <;> cases r₂ <;> simp_all

/-- Encoding of `ENPosRelFin N` inheriting the exact bit representation of `encENPosRel`. -/
@[expose]
def encENPosRelFin (N : ℕ) : ENPosRelFin N ↪ List Bool :=
  Function.Embedding.trans ⟨Subtype.val, Subtype.val_injective⟩ encENPosRel

/-- Map a `RepABDInstance` over a relation subtype to the ambient alphabet. -/
private def mapRepRel {R₁ R₂ : Type} (f : R₁ → R₂) (x : RepABDInstance R₁) : RepABDInstance R₂ :=
  ⟨x.kb.map fun c => ⟨f c.rel, c.scope⟩, x.H, x.M, x.S, x.k⟩

private theorem computableInPolyTime_isNegUnit :
    ComputableInPolyTime
      (fun r : EPNegRel => match r with | .negUnit => true | .posClause _ => false)
      encEPNegRel encBool := by
  have hto : ComputableInPolyTime
      (fun r : EPNegRel => match r with | .negUnit => Sum.inl false | .posClause n => Sum.inr n)
      encEPNegRel (encSum encBool encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h := (sumElim (encC := encBool) (const true) (const false)).comp hto
  convert h using 1; funext r; cases r <;> rfl

private theorem computableInPolyTime_epNegArity :
    ComputableInPolyTime epNegArity encEPNegRel encUnary := by
  have hto : ComputableInPolyTime
      (fun r : EPNegRel => match r with | .negUnit => Sum.inl false | .posClause n => Sum.inr n)
      encEPNegRel (encSum encBool encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h := (sumElim (const 1) (.id' (encIn := encUnary))).comp hto
  convert h using 1; funext r; cases r <;> rfl

private theorem computableInPolyTime_isPosUnit :
    ComputableInPolyTime
      (fun r : ENPosRel => match r with | .posUnit => true | .negClause _ => false)
      encENPosRel encBool := by
  have hto : ComputableInPolyTime
      (fun r : ENPosRel => match r with | .posUnit => Sum.inl true | .negClause n => Sum.inr n)
      encENPosRel (encSum encBool encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h := (sumElim (encC := encBool) (const true) (const false)).comp hto
  convert h using 1; funext r; cases r <;> rfl

private theorem computableInPolyTime_enPosArity :
    ComputableInPolyTime enPosArity encENPosRel encUnary := by
  have hto : ComputableInPolyTime
      (fun r : ENPosRel => match r with | .posUnit => Sum.inl true | .negClause n => Sum.inr n)
      encENPosRel (encSum encBool encUnary) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h := (sumElim (const 1) (.id' (encIn := encUnary))).comp hto
  convert h using 1; funext r; cases r <;> rfl

/-- Negative unit variables of an `EP⁻` knowledge base. -/
@[expose]
def epNegUnitVars (kb : CSP EPNegRel ℕ) : List ℕ :=
  kb.flatMap fun c => match c.rel with
    | .negUnit => match c.scope with | v :: _ => [v] | [] => []
    | .posClause _ => []

/-- Explicit formula for `epNegUnitVars`. -/
theorem epNegUnitVars_eq (kb : CSP EPNegRel ℕ) :
    epNegUnitVars kb =
      kb.flatMap fun c => match c.rel with
        | .negUnit => match c.scope with | v :: _ => [v] | [] => []
        | .posClause _ => [] := rfl

/-- Compute the unique minimal explanation candidate `E_min = {m ∈ M | KB ⊭ m}` for an `EP⁻`
instance. -/
@[expose]
def epMinExpl (x : RepABDInstance EPNegRel) : List ℕ :=
  let nv := epNegUnitVars x.kb
  x.M.filter fun m =>
    x.kb.eval epNegSem (fun v => !nv.contains v && (v != m))

/-- Explicit formula for `epMinExpl`. -/
theorem epMinExpl_eq (x : RepABDInstance EPNegRel) :
    epMinExpl x =
      x.M.filter fun m =>
        x.kb.eval epNegSem (fun v => !(epNegUnitVars x.kb).contains v && (v != m)) := rfl

/-- Polynomial-time evaluation of an `EP⁻` CSP under a list-membership assignment. -/
private theorem computableInPolyTime_epEval {γ : Type} {encIn : γ ↪ List Bool}
    {f_kb : γ → CSP EPNegRel ℕ} {σ_fn : γ → ℕ → Bool}
    (hkb : ComputableInPolyTime f_kb encIn (encCSP encEPNegRel encNat))
    (hσ : ComputableInPolyTime (fun p : γ × ℕ => σ_fn p.1 p.2) (encPair encIn encNat) encBool) :
    ComputableInPolyTime (fun x : γ => (f_kb x).eval epNegSem (σ_fn x)) encIn encBool := by
  unfold CSP.eval
  let eP := encPair encIn (encConstraint encEPNegRel encNat)
  refine allWithInput hkb ?_
  have hrel := encConstraint_rel_polyTime (snd encIn (encConstraint encEPNegRel encNat))
  have hsc := encConstraint_scope_polyTime (snd encIn (encConstraint encEPNegRel encNat))
  have hisNeg : ComputableInPolyTime
      (fun p : γ × Constraint EPNegRel ℕ =>
        match p.2.rel with | .negUnit => true | .posClause _ => false) eP encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isNegUnit.comp hrel
  have hnegEval : ComputableInPolyTime
      (fun p : γ × Constraint EPNegRel ℕ =>
        match p.2.scope with | [v] => !(σ_fn p.1 v) | _ => false) eP encBool := by
    have h := (decide_eq' ((length_list encNat).comp hsc) (const 1)).ite
      (bool_not.comp (hσ.comp ((fst _ _).prod (listGetDWithInput hsc (const 0) 0))))
      (const false)
    convert h using 1; funext p; rcases p with ⟨_, ⟨_, sc⟩⟩
    rcases sc with _ | ⟨v, _ | _⟩ <;> simp
  have hposEval : ComputableInPolyTime
      (fun p : γ × Constraint EPNegRel ℕ => (p.2.scope.map (σ_fn p.1)).any id) eP encBool := by
    have hbody : ComputableInPolyTime
        (fun q : (γ × Constraint EPNegRel ℕ) × ℕ => σ_fn q.1.1 q.2)
        (encPair eP encNat) encBool := by
      simpa only [Function.comp_def] using hσ.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))
    have h := anyWithInput (test := fun p v => σ_fn p.1 v) hsc hbody
    convert h using 1; funext p; simp [List.any_map]
  have h := hisNeg.ite hnegEval hposEval
  convert h using 1; funext p; unfold Constraint.eval
  cases p.2.rel with
  | negUnit =>
    rcases p.2.scope with _ | ⟨v, _ | _⟩ <;>
      simp [epNegSem_negUnit_nil, epNegSem_negUnit_singleton, epNegSem_negUnit_cons_cons]
  | posClause n => simp [epNegSem_posClause]

/-- Polynomial-time decider for `RepABDsub` on `EP⁻`. -/
theorem mem_P_RepABDsub_epNeg :
    RepABDsub epNegArity epNegSem ∈ P (encRepABDInstance encEPNegRel) := by
  let dec : RepABDInstance EPNegRel → Bool := fun x =>
    let nv := epNegUnitVars x.kb
    let emin := epMinExpl x
    let satTop := x.kb.eval epNegSem (fun v => !nv.contains v)
    let eminExpl := satTop && emin.all (fun v => x.H.contains v && !nv.contains v)
    validRepABD epNegArity x &&
      (if eminExpl then !x.S.isEmpty && x.S.all fun E' => decide (symmDiffCardList emin E' = 0)
       else x.S.isEmpty)
  have hdec_poly : ComputableInPolyTime dec (encRepABDInstance encEPNegRel) encBool := by
    have hkb := encRepABDInstance_kb_polyTime encEPNegRel
    have hH := encRepABDInstance_H_polyTime encEPNegRel
    have hM := encRepABDInstance_M_polyTime encEPNegRel
    have hS := encRepABDInstance_S_polyTime encEPNegRel
    have hk := encRepABDInstance_k_polyTime encEPNegRel
    have hnv : ComputableInPolyTime (fun x : RepABDInstance EPNegRel => epNegUnitVars x.kb)
        (encRepABDInstance encEPNegRel) (encList encNat) := by
      unfold epNegUnitVars
      let eP := encPair (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat)
      refine flatMapWithInput hkb ?_
      have hrel := encConstraint_rel_polyTime
        (snd (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat))
      have hsc := encConstraint_scope_polyTime
        (snd (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat))
      have hisNeg : ComputableInPolyTime
          (fun p : RepABDInstance EPNegRel × Constraint EPNegRel ℕ =>
            match p.2.rel with | .negUnit => true | .posClause _ => false) eP encBool := by
        simpa only [Function.comp_def] using computableInPolyTime_isNegUnit.comp hrel
      have hcond := bool_and.comp (hisNeg.prod (bool_not.comp ((listIsEmpty' encNat).comp hsc)))
      have h := hcond.ite (cons' (listGetDWithInput hsc (const 0) 0) (const [])) (const [])
      convert h using 1; funext p; rcases p with ⟨_, ⟨r, sc⟩⟩
      cases r <;> (cases sc <;> simp)
    have hemin : ComputableInPolyTime epMinExpl (encRepABDInstance encEPNegRel) (encList encNat)
      := by
      unfold epMinExpl
      refine filterWithInput hM ?_
      have hσ : ComputableInPolyTime
          (fun t : (RepABDInstance EPNegRel × ℕ) × ℕ =>
            !(epNegUnitVars t.1.1.kb).contains t.2 && (t.2 != t.1.2))
          (encPair (encPair (encRepABDInstance encEPNegRel) encNat) encNat) encBool := by
        simpa only [Function.comp_def] using
          bool_and.comp
            ((bool_not.comp (contains (hnv.comp ((fst _ _).comp (fst _ _))) (snd _ _))).prod
              (ComputableInPolyTime.bne (snd _ _) ((snd _ _).comp (fst _ _))))
      exact computableInPolyTime_epEval (hkb.comp (fst _ _)) hσ
    have hsatTop : ComputableInPolyTime
        (fun x : RepABDInstance EPNegRel =>
          x.kb.eval epNegSem (fun v => !(epNegUnitVars x.kb).contains v))
        (encRepABDInstance encEPNegRel) encBool :=
      computableInPolyTime_epEval hkb (by
        simpa only [Function.comp_def] using
          bool_not.comp (contains (hnv.comp (fst _ _)) (snd _ _)))
    have heminExpl : ComputableInPolyTime
        (fun x : RepABDInstance EPNegRel =>
          x.kb.eval epNegSem (fun v => !(epNegUnitVars x.kb).contains v) &&
            (epMinExpl x).all (fun v => x.H.contains v && !(epNegUnitVars x.kb).contains v))
        (encRepABDInstance encEPNegRel) encBool :=
      bool_and.comp (hsatTop.prod (allWithInput hemin
        (bool_and.comp ((contains (hH.comp (fst _ _)) (snd _ _)).prod
          (bool_not.comp (contains (hnv.comp (fst _ _)) (snd _ _)))))))
    have hvalid : ComputableInPolyTime (validRepABD epNegArity)
        (encRepABDInstance encEPNegRel) encBool := by
      have hvalAr : ComputableInPolyTime (fun x : RepABDInstance EPNegRel =>
          x.kb.all fun c => decide (c.scope.length = epNegArity c.rel))
          (encRepABDInstance encEPNegRel) encBool := by
        refine allWithInput hkb ?_
        have hrel := encConstraint_rel_polyTime
          (snd (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat))
        have hsc := encConstraint_scope_polyTime
          (snd (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat))
        exact decide_eq' ((length_list encNat).comp hsc) (computableInPolyTime_epNegArity.comp hrel)
      have hvars : ComputableInPolyTime (fun x : RepABDInstance EPNegRel => x.kb.vars)
          (encRepABDInstance encEPNegRel) (encList encNat) :=
        flatMapWithInput hkb (encConstraint_scope_polyTime
          (snd (encRepABDInstance encEPNegRel) (encConstraint encEPNegRel encNat)))
      have hHsub := allWithInput (test := fun x v => x.kb.vars.contains v) hH
        (by simpa only [Function.comp_def] using contains (hvars.comp (fst _ _)) (snd _ _))
      have hMsub := allWithInput (test := fun x v => x.kb.vars.contains v) hM
        (by simpa only [Function.comp_def] using contains (hvars.comp (fst _ _)) (snd _ _))
      have hk1 := binary_le.comp ((const 1).prod hk)
      have hSsub_in : ComputableInPolyTime
          (fun q : (RepABDInstance EPNegRel × List ℕ) × ℕ => q.1.1.H.contains q.2)
          (encPair (encPair (encRepABDInstance encEPNegRel) (encList encNat)) encNat) encBool := by
        simpa only [Function.comp_def] using
          contains ((hH.comp (fst _ _)).comp (fst _ _)) (snd _ _)
      have hSsub := allWithInput (test := fun x E' => E'.all fun v => x.H.contains v) hS
        (allWithInput (snd _ _) hSsub_in)
      have h := bool_and.comp ((bool_and.comp ((bool_and.comp (hvalAr.prod hHsub)).prod hMsub)).prod
        (bool_and.comp (hk1.prod hSsub)))
      convert h using 1; funext x
      simp [validRepABD_eq, validAbduction_eq, RepABDInstance.toAbduction_kb,
        RepABDInstance.toAbduction_H, RepABDInstance.toAbduction_M, CSP.validArity,
        CSP.vars, Bool.and_assoc]
    have hrep : ComputableInPolyTime
        (fun x : RepABDInstance EPNegRel =>
          if x.kb.eval epNegSem (fun v => !(epNegUnitVars x.kb).contains v) &&
              (epMinExpl x).all (fun v => x.H.contains v && !(epNegUnitVars x.kb).contains v) then
            !x.S.isEmpty && x.S.all fun E' => decide (symmDiffCardList (epMinExpl x) E' = 0)
          else x.S.isEmpty)
        (encRepABDInstance encEPNegRel) encBool := by
      have hall0_body : ComputableInPolyTime
          (fun q : RepABDInstance EPNegRel × List ℕ =>
            decide (symmDiffCardList (epMinExpl q.1) q.2 = 0))
          (encPair (encRepABDInstance encEPNegRel) (encList encNat)) encBool := by
        simpa only [Function.comp_def] using
          decide_eq' (computableInPolyTime_symmDiffCardList (hemin.comp (fst _ _)) (snd _ _))
            (const 0)
      exact heminExpl.ite
        (bool_and.comp ((bool_not.comp ((listIsEmpty' (encList encNat)).comp hS)).prod
          (allWithInput (test := fun x E' => decide (symmDiffCardList (epMinExpl x) E' = 0))
            hS hall0_body)))
        ((listIsEmpty' (encList encNat)).comp hS)
    exact bool_and.comp (hvalid.prod hrep)
  refine ⟨dec, hdec_poly, fun x => ?_⟩
  -- Semantic correctness: `epMinExpl x` is the unique minimal explanation of `x` (if any exists)!
  have hnv_sound : ∀ (σ : ℕ → Bool), x.kb.eval epNegSem σ = true →
      ∀ v ∈ epNegUnitVars x.kb, σ v = false := by
    intro σ hσ v hv
    obtain ⟨c, hc, hsome⟩ := List.mem_flatMap.mp hv
    have hc_ev := (List.all_eq_true.mp hσ) c hc
    cases hr : c.rel with
    | negUnit =>
      rw [hr] at hsome
      rcases hsc : c.scope with _ | ⟨u, tl⟩
      · simp [hsc] at hsome
      · simp only [hsc, List.mem_singleton] at hsome
        subst hsome
        rcases tl with _ | ⟨_, _⟩
        · simpa [Constraint.eval, hr, hsc, epNegSem_negUnit_singleton] using hc_ev
        · simp [Constraint.eval, hr, hsc, epNegSem_negUnit_cons_cons] at hc_ev
    | posClause _ => simp [hr] at hsome
  have hmono : ∀ (σ τ : ℕ → Bool),
      (∀ v ∈ epNegUnitVars x.kb, τ v = false) →
      (∀ v, σ v = true → τ v = true) →
      x.kb.eval epNegSem σ = true → x.kb.eval epNegSem τ = true := by
    intro σ τ hτneg hle hσ
    rw [CSP.eval, List.all_eq_true]
    intro c hc
    have hc_ev := (List.all_eq_true.mp hσ) c hc
    cases hr : c.rel with
    | negUnit =>
      rcases hsc : c.scope with _ | ⟨u, _ | _⟩
      · simp [Constraint.eval, hr, hsc, epNegSem_negUnit_nil] at hc_ev
      · have hu : u ∈ epNegUnitVars x.kb := List.mem_flatMap.mpr ⟨c, hc, by simp [hr, hsc]⟩
        simp [Constraint.eval, hr, hsc, epNegSem_negUnit_singleton, hτneg u hu]
      · simp [Constraint.eval, hr, hsc, epNegSem_negUnit_cons_cons] at hc_ev
    | posClause _ =>
      simp only [Constraint.eval, hr, epNegSem_posClause, List.any_map, List.any_eq_true,
        Function.comp_def, id_eq] at hc_ev ⊢
      obtain ⟨v, hv, hσv⟩ := hc_ev
      exact ⟨v, hv, hle v hσv⟩
  have hemin_sub_all : ∀ E : Finset ℕ, IsExplanation epNegSem x.toAbduction E →
      (epMinExpl x).toFinset ⊆ E := by
    intro E ⟨_, ⟨σ, hσkb, hσE⟩, hent⟩ m hm
    obtain ⟨hmM, hsatm⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
    by_contra hmE
    have hτE : ∀ v ∈ E, (!(epNegUnitVars x.kb).contains v && (v != m)) = true := fun v hv => by
      have hv_not_neg : v ∉ epNegUnitVars x.kb := fun hneg => by
        have h1 := hσE v hv; have h2 :=
          hnv_sound σ hσkb v hneg; rw [h1] at h2; exact absurd h2 (by decide)
      have hv_ne_m : v ≠ m := fun he => hmE (he ▸ hv)
      simp [hv_not_neg, hv_ne_m]
    have := hent (fun v => !(epNegUnitVars x.kb).contains v && (v != m)) hsatm hτE m hmM
    simp at this
  have hemin_expl_iff :
      (x.kb.eval epNegSem (fun v => !(epNegUnitVars x.kb).contains v) &&
        (epMinExpl x).all (fun v => x.H.contains v && !(epNegUnitVars x.kb).contains v)) = true ↔
      IsExplanation epNegSem x.toAbduction (epMinExpl x).toFinset := by
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, Bool.not_eq_true',
      Bool.eq_false_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨hsat, hmem⟩
      refine ⟨fun v hv => List.mem_toFinset.mpr (hmem v (List.mem_toFinset.mp hv)).1,
        ⟨fun v => !(epNegUnitVars x.kb).contains v, hsat, fun v hv => by
          simpa using (hmem v (List.mem_toFinset.mp hv)).2⟩,
        fun τ hτkb hτE m hm => ?_⟩
      by_cases hmE : m ∈ (epMinExpl x).toFinset
      · exact hτE m hmE
      · by_contra hτm
        have hτmf : τ m = false := Bool.eq_false_iff.mpr hτm
        have hsatm : x.kb.eval epNegSem (fun v => !(epNegUnitVars x.kb).contains v && (v != m)) =
          true :=
          hmono τ _ (fun v hv => by simp [hv]) (fun v hτv => by
            have h1 : v ∉ epNegUnitVars x.kb := fun hn => by
              have := hnv_sound τ hτkb v hn; rw [hτv] at this; exact absurd this (by decide)
            have h2 : v ≠ m := fun he => by rw [he, hτmf] at hτv; exact absurd hτv (by decide)
            simp [h1, h2]) hτkb
        exact hmE (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, hsatm⟩))
    · rintro ⟨hsub, ⟨σ, hσkb, hσE⟩, _⟩
      refine ⟨hmono σ _ (fun v hv => by simp [hv]) (fun v hσv => by
        have : v ∉ epNegUnitVars x.kb := fun hn => by
          have := hnv_sound σ hσkb v hn; rw [hσv] at this; exact absurd this (by decide)
        simp [this]) hσkb,
        fun v hv => ⟨List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hv)), fun hn => by
          have h1 := hσE v (List.mem_toFinset.mpr hv)
          have h2 := hnv_sound σ hσkb v (of_decide_eq_true hn)
          rw [h1] at h2; exact absurd h2 (by decide)⟩⟩
  have hsd_zero : ∀ E₁ E₂ : List ℕ, symmDiffCardList E₁ E₂ = 0 ↔ E₁.toFinset = E₂.toFinset :=
    fun E₁ E₂ => by
    rw [symmDiffCardList_eq, symmDiffCard_eq, Finset.card_eq_zero, ← Finset.bot_eq_empty,
      symmDiff_eq_bot]
  have hemin_eq_of_min : ∀ E : Finset ℕ, IsMinExplanation epNegSem x.toAbduction E →
      E = (epMinExpl x).toFinset := fun E ⟨hE, hmin⟩ => by
    have hsub := hemin_sub_all E hE
    have hEmin : IsExplanation epNegSem x.toAbduction (epMinExpl x).toFinset :=
      ⟨hsub.trans hE.1, let ⟨σ, h1, h2⟩ := hE.2.1; ⟨σ, h1, fun v hv => h2 v (hsub hv)⟩,
        fun τ hτkb hτE m hm => by
          by_cases hmE : m ∈ (epMinExpl x).toFinset
          · exact hτE m hmE
          · by_contra hτm
            have hτmf : τ m = false := Bool.eq_false_iff.mpr hτm
            exact hmE (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm,
              hmono τ _ (fun v hv => by simp [hv]) (fun v hτv => by
                have h1 : v ∉ epNegUnitVars x.kb := fun hn => by
                  have := hnv_sound τ hτkb v hn; rw [hτv] at this; exact absurd this (by decide)
                have h2 : v ≠ m := fun he => by rw [he, hτmf] at hτv; exact absurd hτv (by decide)
                simp [h1, h2]) hτkb⟩))⟩
    by_contra hne
    exact hmin _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hne h.symm⟩) hEmin
  simp only [dec, mem_RepABDsub_iff]
  rw [Bool.and_eq_true, validRepABD_eq_true_iff]
  refine Iff.symm ?_
  constructor
  · rintro ⟨hWF, hcase⟩
    by_cases hEmin : IsExplanation epNegSem x.toAbduction (epMinExpl x).toFinset
    · have hcond : (x.kb.eval epNegSem (fun v => !(epNegUnitVars x.kb).contains v) &&
          (epMinExpl x).all (fun v => x.H.contains v && !(epNegUnitVars x.kb).contains v)) = true :=
        hemin_expl_iff.mpr hEmin
      simp only [hcond, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff_exists_mem,
        List.all_eq_true, decide_eq_true_eq] at hcase
      obtain ⟨⟨E₀, hE₀⟩, hall⟩ := hcase
      have hmin_emin : IsMinExplanation epNegSem x.toAbduction (epMinExpl x).toFinset :=
        ⟨hEmin, fun E' hss hE' => hss.ne (Finset.Subset.antisymm hss.le (hemin_sub_all E' hE'))⟩
      refine ⟨hWF, fun E' hE' => ?_, fun E hminE => ?_⟩
      · have heq := (hsd_zero (epMinExpl x) E').mp (hall E' hE')
        exact heq ▸ hmin_emin
      · refine ⟨E₀, hE₀, ?_⟩
        rw [hemin_eq_of_min E hminE, ← (hsd_zero (epMinExpl x) E₀).mp (hall E₀ hE₀),
          symmDiffCard_eq, symmDiff_self]; exact Nat.zero_le _
    · have hcond : (x.kb.eval epNegSem (fun v => !(epNegUnitVars x.kb).contains v) &&
          (epMinExpl x).all (fun v => x.H.contains v && !(epNegUnitVars x.kb).contains v)) =
            false :=
        Bool.eq_false_iff.mpr (mt hemin_expl_iff.mp hEmin)
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.isEmpty_iff] at hcase
      refine ⟨hWF, (fun E' hE' => by rw [hcase] at hE'; exact nomatch hE'), fun E hminE => ?_⟩
      exact (hEmin (hemin_eq_of_min E hminE ▸ hminE.1)).elim
  · rintro ⟨hWF, hS_ok, hrep⟩
    refine ⟨hWF, ?_⟩
    by_cases hEmin : IsExplanation epNegSem x.toAbduction (epMinExpl x).toFinset
    · have hcond := hemin_expl_iff.mpr hEmin
      simp only [hcond, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff_exists_mem,
        List.all_eq_true, decide_eq_true_eq]
      have hmin_emin : IsMinExplanation epNegSem x.toAbduction (epMinExpl x).toFinset :=
        ⟨hEmin, fun E' hss hE' => hss.ne (Finset.Subset.antisymm hss.le (hemin_sub_all E' hE'))⟩
      obtain ⟨E₀, hE₀, _⟩ := hrep _ hmin_emin
      exact ⟨⟨E₀, hE₀⟩,
        fun E' hE' => (hsd_zero (epMinExpl x) E').mpr (hemin_eq_of_min _ (hS_ok E' hE')).symm⟩
    · have hcond : _ = false := Bool.eq_false_iff.mpr (mt hemin_expl_iff.mp hEmin)
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.isEmpty_iff]
      cases hS : x.S with
      | nil => rfl
      | cons E₀ _ =>
        have h0 := hS_ok E₀ (hS ▸ List.mem_cons_self)
        exact (hEmin (hemin_eq_of_min _ h0 ▸ h0.1)).elim

/-- Positive unit variables of an `EN⁻` knowledge base. -/
@[expose]
def enPosUnitVars (kb : CSP ENPosRel ℕ) : List ℕ :=
  kb.flatMap fun c => match c.rel with
    | .posUnit => match c.scope with | v :: _ => [v] | [] => []
    | .negClause _ => []

/-- Compute the unique minimal explanation candidate `E_min = {m ∈ M | (m) ∉ KB}` for an `EN⁻`
instance. -/
@[expose]
def enMinExpl (x : RepABDInstance ENPosRel) : List ℕ :=
  let pv := enPosUnitVars x.kb
  x.M.filter fun m => !pv.contains m

/-- Polynomial-time evaluation of an `EN⁻` CSP under a list-membership assignment. -/
private theorem computableInPolyTime_enEval {γ : Type} {encIn : γ ↪ List Bool}
    {f_kb : γ → CSP ENPosRel ℕ} {σ_fn : γ → ℕ → Bool}
    (hkb : ComputableInPolyTime f_kb encIn (encCSP encENPosRel encNat))
    (hσ : ComputableInPolyTime (fun p : γ × ℕ => σ_fn p.1 p.2) (encPair encIn encNat) encBool) :
    ComputableInPolyTime (fun x : γ => (f_kb x).eval enPosSem (σ_fn x)) encIn encBool := by
  unfold CSP.eval
  let eP := encPair encIn (encConstraint encENPosRel encNat)
  refine allWithInput hkb ?_
  have hrel := encConstraint_rel_polyTime (snd encIn (encConstraint encENPosRel encNat))
  have hsc := encConstraint_scope_polyTime (snd encIn (encConstraint encENPosRel encNat))
  have hisPos : ComputableInPolyTime
      (fun p : γ × Constraint ENPosRel ℕ =>
        match p.2.rel with | .posUnit => true | .negClause _ => false) eP encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isPosUnit.comp hrel
  have hposEval : ComputableInPolyTime
      (fun p : γ × Constraint ENPosRel ℕ =>
        match p.2.scope with | [v] => σ_fn p.1 v | _ => false) eP encBool := by
    have h := (decide_eq' ((length_list encNat).comp hsc) (const 1)).ite
      (hσ.comp ((fst _ _).prod (listGetDWithInput hsc (const 0) 0)))
      (const false)
    convert h using 1; funext p; rcases p with ⟨_, ⟨_, sc⟩⟩
    rcases sc with _ | ⟨v, _ | _⟩ <;> simp
  have hnegEval : ComputableInPolyTime
      (fun p : γ × Constraint ENPosRel ℕ => (p.2.scope.map (σ_fn p.1)).any (!·)) eP encBool := by
    have hbody : ComputableInPolyTime
        (fun q : (γ × Constraint ENPosRel ℕ) × ℕ => !(σ_fn q.1.1 q.2))
        (encPair eP encNat) encBool := by
      simpa only [Function.comp_def] using
        bool_not.comp (hσ.comp (((fst _ _).comp (fst _ _)).prod (snd _ _)))
    have h := anyWithInput (test := fun p v => !(σ_fn p.1 v)) hsc hbody
    convert h using 1; funext p; simp [List.any_map, Function.comp_def]
  have h := hisPos.ite hposEval hnegEval
  convert h using 1; funext p; unfold Constraint.eval
  cases p.2.rel with
  | posUnit =>
    rcases p.2.scope with _ | ⟨v, _ | _⟩ <;>
      simp [enPosSem_posUnit_nil, enPosSem_posUnit_singleton, enPosSem_posUnit_cons_cons]
  | negClause n => simp [enPosSem_negClause]

/-- Polynomial-time decider for `RepABDsub` on `EN⁻`. -/
theorem mem_P_RepABDsub_enPos :
    RepABDsub enPosArity enPosSem ∈ P (encRepABDInstance encENPosRel) := by
  let dec : RepABDInstance ENPosRel → Bool := fun x =>
    let pv := enPosUnitVars x.kb
    let emin := enMinExpl x
    let satMin := x.kb.eval enPosSem (fun v => pv.contains v || emin.contains v)
    let eminExpl := satMin && emin.all (fun v => x.H.contains v)
    validRepABD enPosArity x &&
      (if eminExpl then !x.S.isEmpty && x.S.all fun E' => decide (symmDiffCardList emin E' = 0)
       else x.S.isEmpty)
  have hdec_poly : ComputableInPolyTime dec (encRepABDInstance encENPosRel) encBool := by
    have hkb := encRepABDInstance_kb_polyTime encENPosRel
    have hH := encRepABDInstance_H_polyTime encENPosRel
    have hM := encRepABDInstance_M_polyTime encENPosRel
    have hS := encRepABDInstance_S_polyTime encENPosRel
    have hk := encRepABDInstance_k_polyTime encENPosRel
    have hpv : ComputableInPolyTime (fun x : RepABDInstance ENPosRel => enPosUnitVars x.kb)
        (encRepABDInstance encENPosRel) (encList encNat) := by
      unfold enPosUnitVars
      let eP := encPair (encRepABDInstance encENPosRel) (encConstraint encENPosRel encNat)
      refine flatMapWithInput hkb ?_
      have hrel := encConstraint_rel_polyTime
        (snd (encRepABDInstance encENPosRel) (encConstraint encENPosRel encNat))
      have hsc := encConstraint_scope_polyTime
        (snd (encRepABDInstance encENPosRel) (encConstraint encENPosRel encNat))
      have hisPos : ComputableInPolyTime
          (fun p : RepABDInstance ENPosRel × Constraint ENPosRel ℕ =>
            match p.2.rel with | .posUnit => true | .negClause _ => false) eP encBool := by
        simpa only [Function.comp_def] using computableInPolyTime_isPosUnit.comp hrel
      have hcond := bool_and.comp (hisPos.prod (bool_not.comp ((listIsEmpty' encNat).comp hsc)))
      have h := hcond.ite (cons' (listGetDWithInput hsc (const 0) 0) (const [])) (const [])
      convert h using 1; funext p; rcases p with ⟨_, ⟨r, sc⟩⟩
      cases r <;> (cases sc <;> simp)
    have hemin : ComputableInPolyTime enMinExpl (encRepABDInstance encENPosRel) (encList encNat)
      := by
      unfold enMinExpl
      exact filterWithInput hM (bool_not.comp (contains (hpv.comp (fst _ _)) (snd _ _)))
    have hsatMin : ComputableInPolyTime
        (fun x : RepABDInstance ENPosRel =>
          x.kb.eval enPosSem (fun v => (enPosUnitVars x.kb).contains v || (enMinExpl x).contains v))
        (encRepABDInstance encENPosRel) encBool :=
      computableInPolyTime_enEval hkb (by
        simpa only [Function.comp_def] using
          bool_or.comp ((contains (hpv.comp (fst _ _)) (snd _ _)).prod
            (contains (hemin.comp (fst _ _)) (snd _ _))))
    have heminExpl : ComputableInPolyTime
        (fun x : RepABDInstance ENPosRel =>
          x.kb.eval enPosSem (fun v => (enPosUnitVars x.kb).contains v || (enMinExpl x).contains v)
            && (enMinExpl x).all (fun v => x.H.contains v))
        (encRepABDInstance encENPosRel) encBool :=
      bool_and.comp (hsatMin.prod (allWithInput hemin (contains (hH.comp (fst _ _)) (snd _ _))))
    have hvalid : ComputableInPolyTime (validRepABD enPosArity)
        (encRepABDInstance encENPosRel) encBool := by
      have hvalAr : ComputableInPolyTime (fun x : RepABDInstance ENPosRel =>
          x.kb.all fun c => decide (c.scope.length = enPosArity c.rel))
          (encRepABDInstance encENPosRel) encBool := by
        refine allWithInput hkb ?_
        have hrel := encConstraint_rel_polyTime
          (snd (encRepABDInstance encENPosRel) (encConstraint encENPosRel encNat))
        have hsc := encConstraint_scope_polyTime
          (snd (encRepABDInstance encENPosRel) (encConstraint encENPosRel encNat))
        exact decide_eq' ((length_list encNat).comp hsc) (computableInPolyTime_enPosArity.comp hrel)
      have hvars : ComputableInPolyTime (fun x : RepABDInstance ENPosRel => x.kb.vars)
          (encRepABDInstance encENPosRel) (encList encNat) :=
        flatMapWithInput hkb (encConstraint_scope_polyTime
          (snd (encRepABDInstance encENPosRel) (encConstraint encENPosRel encNat)))
      have hHsub := allWithInput (test := fun x v => x.kb.vars.contains v) hH
        (by simpa only [Function.comp_def] using contains (hvars.comp (fst _ _)) (snd _ _))
      have hMsub := allWithInput (test := fun x v => x.kb.vars.contains v) hM
        (by simpa only [Function.comp_def] using contains (hvars.comp (fst _ _)) (snd _ _))
      have hk1 := binary_le.comp ((const 1).prod hk)
      have hSsub_in : ComputableInPolyTime
          (fun q : (RepABDInstance ENPosRel × List ℕ) × ℕ => q.1.1.H.contains q.2)
          (encPair (encPair (encRepABDInstance encENPosRel) (encList encNat)) encNat) encBool := by
        simpa only [Function.comp_def] using
          contains ((hH.comp (fst _ _)).comp (fst _ _)) (snd _ _)
      have hSsub := allWithInput (test := fun x E' => E'.all fun v => x.H.contains v) hS
        (allWithInput (snd _ _) hSsub_in)
      have h := bool_and.comp ((bool_and.comp ((bool_and.comp (hvalAr.prod hHsub)).prod hMsub)).prod
        (bool_and.comp (hk1.prod hSsub)))
      convert h using 1; funext x
      simp [validRepABD_eq, validAbduction_eq, RepABDInstance.toAbduction_kb,
        RepABDInstance.toAbduction_H, RepABDInstance.toAbduction_M, CSP.validArity,
        CSP.vars, Bool.and_assoc]
    have hrep : ComputableInPolyTime
        (fun x : RepABDInstance ENPosRel =>
          if x.kb.eval enPosSem (fun v => (enPosUnitVars x.kb).contains v ||
                (enMinExpl x).contains v) &&
              (enMinExpl x).all (fun v => x.H.contains v) then
            !x.S.isEmpty && x.S.all fun E' => decide (symmDiffCardList (enMinExpl x) E' = 0)
          else x.S.isEmpty)
        (encRepABDInstance encENPosRel) encBool := by
      have hall0_body : ComputableInPolyTime
          (fun q : RepABDInstance ENPosRel × List ℕ =>
            decide (symmDiffCardList (enMinExpl q.1) q.2 = 0))
          (encPair (encRepABDInstance encENPosRel) (encList encNat)) encBool := by
        simpa only [Function.comp_def] using
          decide_eq' (computableInPolyTime_symmDiffCardList (hemin.comp (fst _ _)) (snd _ _))
            (const 0)
      exact heminExpl.ite
        (bool_and.comp ((bool_not.comp ((listIsEmpty' (encList encNat)).comp hS)).prod
          (allWithInput (test := fun x E' => decide (symmDiffCardList (enMinExpl x) E' = 0))
            hS hall0_body)))
        ((listIsEmpty' (encList encNat)).comp hS)
    exact bool_and.comp (hvalid.prod hrep)
  refine ⟨dec, hdec_poly, fun x => ?_⟩
  have hpv_sound : ∀ (σ : ℕ → Bool), x.kb.eval enPosSem σ = true →
      ∀ v ∈ enPosUnitVars x.kb, σ v = true := by
    intro σ hσ v hv
    obtain ⟨c, hc, hsome⟩ := List.mem_flatMap.mp hv
    have hc_ev := (List.all_eq_true.mp hσ) c hc
    cases hr : c.rel with
    | posUnit =>
      rw [hr] at hsome
      rcases hsc : c.scope with _ | ⟨u, tl⟩
      · simp [hsc] at hsome
      · simp only [hsc, List.mem_singleton] at hsome
        subst hsome
        rcases tl with _ | ⟨_, _⟩
        · simpa [Constraint.eval, hr, hsc, enPosSem_posUnit_singleton] using hc_ev
        · simp [Constraint.eval, hr, hsc, enPosSem_posUnit_cons_cons] at hc_ev
    | negClause _ => simp [hr] at hsome
  have hanti : ∀ (σ τ : ℕ → Bool),
      (∀ v ∈ enPosUnitVars x.kb, τ v = true) →
      (∀ v, τ v = true → σ v = true) →
      x.kb.eval enPosSem σ = true → x.kb.eval enPosSem τ = true := by
    intro σ τ hτpos hle hσ
    rw [CSP.eval, List.all_eq_true]
    intro c hc
    have hc_ev := (List.all_eq_true.mp hσ) c hc
    cases hr : c.rel with
    | posUnit =>
      rcases hsc : c.scope with _ | ⟨u, _ | _⟩
      · simp [Constraint.eval, hr, hsc, enPosSem_posUnit_nil] at hc_ev
      · have hu : u ∈ enPosUnitVars x.kb := List.mem_flatMap.mpr ⟨c, hc, by simp [hr, hsc]⟩
        simp [Constraint.eval, hr, hsc, enPosSem_posUnit_singleton, hτpos u hu]
      · simp [Constraint.eval, hr, hsc, enPosSem_posUnit_cons_cons] at hc_ev
    | negClause _ =>
      simp only [Constraint.eval, hr, enPosSem_negClause, List.any_map, List.any_eq_true,
        Function.comp_def, Bool.not_eq_true'] at hc_ev ⊢
      obtain ⟨v, hv, hσv⟩ := hc_ev
      refine ⟨v, hv, ?_⟩
      by_contra hτv
      have := hle v (Bool.eq_true_of_not_eq_false hτv)
      rw [this] at hσv; exact absurd hσv (by decide)
  have hemin_sub_all : ∀ E : Finset ℕ, IsExplanation enPosSem x.toAbduction E →
      (enMinExpl x).toFinset ⊆ E := by
    intro E ⟨_, ⟨σ, hσkb, hσE⟩, hent⟩ m hm
    obtain ⟨hmM, hm_not_pv⟩ := List.mem_filter.mp (List.mem_toFinset.mp hm)
    have hnotpv : m ∉ enPosUnitVars x.kb := by simpa using hm_not_pv
    by_contra hmE
    let τ : ℕ → Bool := fun v => (enPosUnitVars x.kb).contains v || decide (v ∈ E)
    have hτkb : x.kb.eval enPosSem τ = true :=
      hanti σ τ (fun v hv => by simp [τ, hv]) (fun v hτv => by
        simp only [τ, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hτv
        rcases hτv with hp | hE
        · exact hpv_sound σ hσkb v hp
        · exact hσE v hE) hσkb
    have hτE : ∀ v ∈ E, τ v = true := fun v hv => by simp [τ, hv]
    have := hent τ hτkb hτE m hmM
    simp [τ, hnotpv, hmE] at this
  have hemin_expl_iff :
      (x.kb.eval enPosSem (fun v => (enPosUnitVars x.kb).contains v || (enMinExpl x).contains v) &&
        (enMinExpl x).all (fun v => x.H.contains v)) = true ↔
      IsExplanation enPosSem x.toAbduction (enMinExpl x).toFinset := by
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · rintro ⟨hsat, hsub⟩
      refine ⟨fun v hv => List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv)),
        ⟨_, hsat, fun v hv => by simp [List.mem_toFinset.mp hv]⟩,
        fun τ hτkb hτE m hm => ?_⟩
      by_cases hp : m ∈ enPosUnitVars x.kb
      · exact hpv_sound τ hτkb m hp
      · exact hτE m (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, by simp [hp]⟩))
    · rintro ⟨hsub, ⟨σ, hσkb, hσE⟩, _⟩
      refine ⟨hanti σ _ (fun v hv => by simp [hv]) (fun v hτv => by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hτv
        rcases hτv with hp | hE
        · exact hpv_sound σ hσkb v hp
        · exact hσE v (List.mem_toFinset.mpr hE)) hσkb,
        fun v hv => List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr hv))⟩
  have hsd_zero : ∀ E₁ E₂ : List ℕ, symmDiffCardList E₁ E₂ = 0 ↔ E₁.toFinset = E₂.toFinset :=
    fun E₁ E₂ => by
    rw [symmDiffCardList_eq, symmDiffCard_eq, Finset.card_eq_zero, ← Finset.bot_eq_empty,
      symmDiff_eq_bot]
  have hemin_eq_of_min : ∀ E : Finset ℕ, IsMinExplanation enPosSem x.toAbduction E →
      E = (enMinExpl x).toFinset := fun E ⟨hE, hmin⟩ => by
    have hsub := hemin_sub_all E hE
    have hEmin : IsExplanation enPosSem x.toAbduction (enMinExpl x).toFinset :=
      ⟨hsub.trans hE.1, let ⟨σ, h1, h2⟩ := hE.2.1; ⟨σ, h1, fun v hv => h2 v (hsub hv)⟩,
        fun τ hτkb hτE m hm => by
          by_cases hp : m ∈ enPosUnitVars x.kb
          · exact hpv_sound τ hτkb m hp
          · exact hτE m (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, by simp [hp]⟩))⟩
    by_contra hne
    exact hmin _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hne h.symm⟩) hEmin
  simp only [dec, mem_RepABDsub_iff]
  rw [Bool.and_eq_true, validRepABD_eq_true_iff]
  refine Iff.symm ?_
  constructor
  · rintro ⟨hWF, hcase⟩
    by_cases hEmin : IsExplanation enPosSem x.toAbduction (enMinExpl x).toFinset
    · have hcond := hemin_expl_iff.mpr hEmin
      simp only [hcond, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff_exists_mem,
        List.all_eq_true, decide_eq_true_eq] at hcase
      obtain ⟨⟨E₀, hE₀⟩, hall⟩ := hcase
      have hmin_emin : IsMinExplanation enPosSem x.toAbduction (enMinExpl x).toFinset :=
        ⟨hEmin, fun E' hss hE' => hss.ne (Finset.Subset.antisymm hss.le (hemin_sub_all E' hE'))⟩
      refine ⟨hWF, fun E' hE' => ?_, fun E hminE => ?_⟩
      · exact (hsd_zero (enMinExpl x) E').mp (hall E' hE') ▸ hmin_emin
      · refine ⟨E₀, hE₀, ?_⟩
        rw [hemin_eq_of_min E hminE, ← (hsd_zero (enMinExpl x) E₀).mp (hall E₀ hE₀),
          symmDiffCard_eq, symmDiff_self]; exact Nat.zero_le _
    · have hcond : _ = false := Bool.eq_false_iff.mpr (mt hemin_expl_iff.mp hEmin)
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.isEmpty_iff] at hcase
      refine ⟨hWF, (fun E' hE' => by rw [hcase] at hE'; exact nomatch hE'), fun E hminE => ?_⟩
      exact (hEmin (hemin_eq_of_min E hminE ▸ hminE.1)).elim
  · rintro ⟨hWF, hS_ok, hrep⟩
    refine ⟨hWF, ?_⟩
    by_cases hEmin : IsExplanation enPosSem x.toAbduction (enMinExpl x).toFinset
    · have hcond := hemin_expl_iff.mpr hEmin
      simp only [hcond, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff_exists_mem,
        List.all_eq_true, decide_eq_true_eq]
      have hmin_emin : IsMinExplanation enPosSem x.toAbduction (enMinExpl x).toFinset :=
        ⟨hEmin, fun E' hss hE' => hss.ne (Finset.Subset.antisymm hss.le (hemin_sub_all E' hE'))⟩
      obtain ⟨E₀, hE₀, _⟩ := hrep _ hmin_emin
      exact ⟨⟨E₀, hE₀⟩,
        fun E' hE' => (hsd_zero (enMinExpl x) E').mpr (hemin_eq_of_min _ (hS_ok E' hE')).symm⟩
    · have hcond : _ = false := Bool.eq_false_iff.mpr (mt hemin_expl_iff.mp hEmin)
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.isEmpty_iff]
      cases hS : x.S with
      | nil => rfl
      | cons E₀ _ =>
        have h0 := hS_ok E₀ (hS ▸ List.mem_cons_self)
        exact (hEmin (hemin_eq_of_min _ h0 ▸ h0.1)).elim

private theorem encList_map_eq {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (f : α → β) (hf : ∀ a, e₂ (f a) = e₁ a) (l : List α) :
    encList e₂ (l.map f) = encList e₁ l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, encList_cons, hf, ih]

/-! ### Lemma 4.6 (`lem:RepABDsub-inP`): `Γ ⊆ ⟨EP⁻⟩_≠ ∨ Γ ⊆ ⟨EN⁻⟩_≠ → RepABDsub(Γ) ∈ P` -/

/-- **Lemma 4.6** of `arXiv:2607.21183`:
if `Γ ⊆ ⟨EP⁻⟩_≠` or `Γ ⊆ ⟨EN⁻⟩_≠`, then `RepABDsub(Γ) ∈ P`. -/
theorem lemma_RepABDsub_inP {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (h : langOf arity sem ⊆ closNeq langEPMinus ∨ langOf arity sem ⊆ closNeq langENMinus) :
    RepABDsub arity sem ∈ P (encRepABDInstance encRel) := by
  classical
  have _ : Fintype Rel := Fintype.ofFinite Rel
  rcases h with hEP | hEN
  · have hdef : ∀ r : Rel, ∃ m : ℕ, ∃ atoms : List (RelAtom (langEPMinus ∪ emptyRels)
        (Fin (arity r) ⊕ Fin m)),
        (∀ i : Fin (arity r), ∃ c ∈ atoms, ∃ j, c.scope j = Sum.inl i) ∧
        ∀ a : Fin (arity r) → Bool,
          a ∈ CSP.booleanRelation arity sem r ↔
            ∃ b : Fin m → Bool, ∀ c ∈ atoms, c.eval (Sum.elim a b) := fun r =>
      hEP ⟨r, rfl⟩
    choose m atoms hcov hev using hdef
    let N : ℕ := Finset.univ.sup fun r : Rel => ((atoms r).map fun c => c.rel.arity).foldr max 0
    have hsubN : langOf arity sem ⊆
        closNeq (langOf (fun s : EPNegRelFin N => epNegArity s.1) (fun s => epNegSem s.1)) := by
      rintro _ ⟨r, rfl⟩
      refine ⟨m r, (atoms r).attach.map fun x => ⟨x.1.rel, ?_, x.1.scope⟩,
        fun i => ?_, fun a => ?_⟩
      · rcases x.1.mem with hcEP | hce
        · left
          have hmem : x.1.rel ∈ langOf epNegArity epNegSem := by rwa [langOf_epNeg]
          obtain ⟨s, hs⟩ := hmem
          have hle : epNegArity s ≤ N := by
            have h1 : x.1.rel.arity ≤ ((atoms r).map fun b => b.rel.arity).foldr max 0 := by
              have haux : ∀ (l : List ℕ) (z : ℕ), z ∈ l → z ≤ l.foldr max 0 := by
                intro l z hz; induction l with
                | nil => exact nomatch hz
                | cons y ys ih =>
                  rcases List.mem_cons.mp hz with rfl | htl
                  · exact le_max_left _ _
                  · exact (ih htl).trans (le_max_right _ _)
              exact haux _ _ (List.mem_map.mpr ⟨x.1, x.2, rfl⟩)
            have h2 : ((atoms r).map fun b => b.rel.arity).foldr max 0 ≤ N :=
              Finset.le_sup (f := fun r : Rel => ((atoms r).map fun b => b.rel.arity).foldr max 0)
                (Finset.mem_univ r)
            have har : epNegArity s = x.1.rel.arity := by rw [← hs]
            omega
          exact ⟨⟨s, hle⟩, hs⟩
        · exact Or.inr hce
      · obtain ⟨c, hc, hi⟩ := hcov r i
        exact ⟨_, List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, hi⟩
      · rw [hev r]
        exact exists_congr fun b => by
          simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, forall_exists_index,
            RelAtom.eval_iff]
          exact ⟨fun h _ c hc hEq => hEq ▸ h c hc, fun h c hc => h _ c hc rfl⟩
    obtain ⟨g, hg_poly, _, hg_sub, _, _, _, _⟩ :=
      lemma_baseIndneq encRel (encEPNegRelFin N) arity sem
        (fun s => epNegArity s.1) (fun s => epNegSem s.1) hsubN
    obtain ⟨dec, hdec_poly, hdec_iff⟩ := mem_P_RepABDsub_epNeg
    have hmap : ComputableInPolyTime (mapRepRel (Subtype.val : EPNegRelFin N → EPNegRel))
        (encRepABDInstance (encEPNegRelFin N)) (encRepABDInstance encEPNegRel) :=
      ComputableInPolyTime.of_eq fun x => by
        have hkb_eq : encCSP encEPNegRel encNat
            (x.kb.map fun c => ⟨Subtype.val c.rel, c.scope⟩) =
            encCSP (encEPNegRelFin N) encNat x.kb := by
          unfold encCSP
          induction x.kb with
          | nil => rfl
          | cons c tl ih =>
            simp only [List.map_cons, encList_cons, ih, encConstraint_apply, encEPNegRelFin]
            rfl
        rw [encRepABDInstance_apply encEPNegRel, encRepABDInstance_apply (encEPNegRelFin N)]
        simp only [mapRepRel, encPair_apply, hkb_eq]
    refine ⟨fun x => dec (mapRepRel Subtype.val (g x)), hdec_poly.comp (hmap.comp hg_poly),
      fun x => ?_⟩
    have hmap_iff : ∀ y : RepABDInstance (EPNegRelFin N),
        mapRepRel Subtype.val y ∈ RepABDsub epNegArity epNegSem ↔
        y ∈ RepABDsub (fun s : EPNegRelFin N => epNegArity s.1) (fun s => epNegSem s.1) :=
          fun y => by
      have hwf_eq : (mapRepRel Subtype.val y).WellFormed epNegArity ↔
          y.WellFormed (fun s : EPNegRelFin N => epNegArity s.1) := by
        constructor <;> rintro ⟨⟨h1, h2, h3⟩, hk, hS⟩ <;> refine ⟨⟨?_, ?_, ?_⟩, hk, hS⟩
        · intro c hc; exact h1 ⟨c.rel.1, c.scope⟩ (List.mem_map.mpr ⟨c, hc, rfl⟩)
        · intro v hv; obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp (h2 v hv)
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact List.mem_flatMap.mpr ⟨d, hd, hvc⟩
        · intro v hv; obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp (h3 v hv)
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact List.mem_flatMap.mpr ⟨d, hd, hvc⟩
        · intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact h1 d hd
        · intro v hv; obtain ⟨d, hd, hvd⟩ := List.mem_flatMap.mp (h2 v hv)
          exact List.mem_flatMap.mpr ⟨⟨d.rel.1, d.scope⟩, List.mem_map.mpr ⟨d, hd, rfl⟩, hvd⟩
        · intro v hv; obtain ⟨d, hd, hvd⟩ := List.mem_flatMap.mp (h3 v hv)
          exact List.mem_flatMap.mpr ⟨⟨d.rel.1, d.scope⟩, List.mem_map.mpr ⟨d, hd, rfl⟩, hvd⟩
      have hev_eq : ∀ σ, (mapRepRel Subtype.val y).kb.eval epNegSem σ =
          y.kb.eval (fun s : EPNegRelFin N => epNegSem s.1) σ := fun σ => by
        simp only [mapRepRel, CSP.eval, List.all_map, Function.comp_def, Constraint.eval]; rfl
      have hex_eq : ∀ E, IsExplanation epNegSem (mapRepRel Subtype.val y).toAbduction E ↔
          IsExplanation (fun s : EPNegRelFin N => epNegSem s.1) y.toAbduction E := fun E => by
        simp only [isExplanation_iff, RepABDInstance.toAbduction_kb, RepABDInstance.toAbduction_H,
          RepABDInstance.toAbduction_M, hev_eq]; rfl
      have hmin_eq : ∀ E, IsMinExplanation epNegSem (mapRepRel Subtype.val y).toAbduction E ↔
          IsMinExplanation (fun s : EPNegRelFin N => epNegSem s.1) y.toAbduction E := fun E => by
        simp only [isMinExplanation_iff, hex_eq]
      simp only [mem_RepABDsub_iff, hwf_eq, hmin_eq]; rfl
    exact (hg_sub x).trans ((hmap_iff (g x)).symm.trans (hdec_iff (mapRepRel Subtype.val (g x))))
  · -- Symmetrically for `langENMinus` via `ENPosRelFin N` and `mem_P_RepABDsub_enPos`.
    have hdef : ∀ r : Rel, ∃ m : ℕ, ∃ atoms : List (RelAtom (langENMinus ∪ emptyRels)
        (Fin (arity r) ⊕ Fin m)),
        (∀ i : Fin (arity r), ∃ c ∈ atoms, ∃ j, c.scope j = Sum.inl i) ∧
        ∀ a : Fin (arity r) → Bool,
          a ∈ CSP.booleanRelation arity sem r ↔
            ∃ b : Fin m → Bool, ∀ c ∈ atoms, c.eval (Sum.elim a b) := fun r =>
      hEN ⟨r, rfl⟩
    choose m atoms hcov hev using hdef
    let N : ℕ := Finset.univ.sup fun r : Rel => ((atoms r).map fun c => c.rel.arity).foldr max 0
    have hsubN : langOf arity sem ⊆
        closNeq (langOf (fun s : ENPosRelFin N => enPosArity s.1) (fun s => enPosSem s.1)) := by
      rintro _ ⟨r, rfl⟩
      refine ⟨m r, (atoms r).attach.map fun x => ⟨x.1.rel, ?_, x.1.scope⟩,
        fun i => ?_, fun a => ?_⟩
      · rcases x.1.mem with hcEN | hce
        · left
          have hmem : x.1.rel ∈ langOf enPosArity enPosSem := by rwa [langOf_enPos]
          obtain ⟨s, hs⟩ := hmem
          have hle : enPosArity s ≤ N := by
            have h1 : x.1.rel.arity ≤ ((atoms r).map fun b => b.rel.arity).foldr max 0 := by
              have haux : ∀ (l : List ℕ) (z : ℕ), z ∈ l → z ≤ l.foldr max 0 := by
                intro l z hz; induction l with
                | nil => exact nomatch hz
                | cons y ys ih =>
                  rcases List.mem_cons.mp hz with rfl | htl
                  · exact le_max_left _ _
                  · exact (ih htl).trans (le_max_right _ _)
              exact haux _ _ (List.mem_map.mpr ⟨x.1, x.2, rfl⟩)
            have h2 : ((atoms r).map fun b => b.rel.arity).foldr max 0 ≤ N :=
              Finset.le_sup (f := fun r : Rel => ((atoms r).map fun b => b.rel.arity).foldr max 0)
                (Finset.mem_univ r)
            have har : enPosArity s = x.1.rel.arity := by rw [← hs]
            omega
          exact ⟨⟨s, hle⟩, hs⟩
        · exact Or.inr hce
      · obtain ⟨c, hc, hi⟩ := hcov r i
        exact ⟨_, List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, hi⟩
      · rw [hev r]
        exact exists_congr fun b => by
          simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists, forall_exists_index,
            RelAtom.eval_iff]
          exact ⟨fun h _ c hc hEq => hEq ▸ h c hc, fun h c hc => h _ c hc rfl⟩
    obtain ⟨g, hg_poly, _, hg_sub, _, _, _, _⟩ :=
      lemma_baseIndneq encRel (encENPosRelFin N) arity sem
        (fun s => enPosArity s.1) (fun s => enPosSem s.1) hsubN
    obtain ⟨dec, hdec_poly, hdec_iff⟩ := mem_P_RepABDsub_enPos
    have hmap : ComputableInPolyTime (mapRepRel (Subtype.val : ENPosRelFin N → ENPosRel))
        (encRepABDInstance (encENPosRelFin N)) (encRepABDInstance encENPosRel) :=
      ComputableInPolyTime.of_eq fun x => by
        have hkb_eq : encCSP encENPosRel encNat
            (x.kb.map fun c => ⟨Subtype.val c.rel, c.scope⟩) =
            encCSP (encENPosRelFin N) encNat x.kb := by
          unfold encCSP
          induction x.kb with
          | nil => rfl
          | cons c tl ih =>
            simp only [List.map_cons, encList_cons, ih, encConstraint_apply, encENPosRelFin]
            rfl
        rw [encRepABDInstance_apply encENPosRel, encRepABDInstance_apply (encENPosRelFin N)]
        simp only [mapRepRel, encPair_apply, hkb_eq]
    refine ⟨fun x => dec (mapRepRel Subtype.val (g x)), hdec_poly.comp (hmap.comp hg_poly),
      fun x => ?_⟩
    have hmap_iff : ∀ y : RepABDInstance (ENPosRelFin N),
        mapRepRel Subtype.val y ∈ RepABDsub enPosArity enPosSem ↔
        y ∈ RepABDsub (fun s : ENPosRelFin N => enPosArity s.1) (fun s => enPosSem s.1) :=
          fun y => by
      have hwf_eq : (mapRepRel Subtype.val y).WellFormed enPosArity ↔
          y.WellFormed (fun s : ENPosRelFin N => enPosArity s.1) := by
        constructor <;> rintro ⟨⟨h1, h2, h3⟩, hk, hS⟩ <;> refine ⟨⟨?_, ?_, ?_⟩, hk, hS⟩
        · intro c hc; exact h1 ⟨c.rel.1, c.scope⟩ (List.mem_map.mpr ⟨c, hc, rfl⟩)
        · intro v hv; obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp (h2 v hv)
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact List.mem_flatMap.mpr ⟨d, hd, hvc⟩
        · intro v hv; obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp (h3 v hv)
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact List.mem_flatMap.mpr ⟨d, hd, hvc⟩
        · intro c hc; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc; exact h1 d hd
        · intro v hv; obtain ⟨d, hd, hvd⟩ := List.mem_flatMap.mp (h2 v hv)
          exact List.mem_flatMap.mpr ⟨⟨d.rel.1, d.scope⟩, List.mem_map.mpr ⟨d, hd, rfl⟩, hvd⟩
        · intro v hv; obtain ⟨d, hd, hvd⟩ := List.mem_flatMap.mp (h3 v hv)
          exact List.mem_flatMap.mpr ⟨⟨d.rel.1, d.scope⟩, List.mem_map.mpr ⟨d, hd, rfl⟩, hvd⟩
      have hev_eq : ∀ σ, (mapRepRel Subtype.val y).kb.eval enPosSem σ =
          y.kb.eval (fun s : ENPosRelFin N => enPosSem s.1) σ := fun σ => by
        simp only [mapRepRel, CSP.eval, List.all_map, Function.comp_def, Constraint.eval]; rfl
      have hex_eq : ∀ E, IsExplanation enPosSem (mapRepRel Subtype.val y).toAbduction E ↔
          IsExplanation (fun s : ENPosRelFin N => enPosSem s.1) y.toAbduction E := fun E => by
        simp only [isExplanation_iff, RepABDInstance.toAbduction_kb, RepABDInstance.toAbduction_H,
          RepABDInstance.toAbduction_M, hev_eq]; rfl
      have hmin_eq : ∀ E, IsMinExplanation enPosSem (mapRepRel Subtype.val y).toAbduction E ↔
          IsMinExplanation (fun s : ENPosRelFin N => enPosSem s.1) y.toAbduction E := fun E => by
        simp only [isMinExplanation_iff, hex_eq]
      simp only [mem_RepABDsub_iff, hwf_eq, hmin_eq]; rfl
    exact (hg_sub x).trans ((hmap_iff (g x)).symm.trans (hdec_iff (mapRepRel Subtype.val (g x))))

end Papers.arxiv_2607_21183
