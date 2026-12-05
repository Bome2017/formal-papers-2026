module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Peng, "DEKL 2.0: Trace-Indexed
   Knowledge Evolution in Dependent Type Theory", arXiv:2604.22530,
   https://arxiv.org/abs/2604.22530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22530.Semantics

/-!
# Conceptual Consequence, Application Models, and Non-Vacuity Witnesses for DEKL 2.0

Formalizes Theorem 5.5 (`conceptual_consequence`, `thm:conceptual-nonmono`),
Proposition 8.1 (`application_index_shift`, `prop:application-index-shift`), and the three
representative application models of Chen Peng,
*DEKL 2.0: Trace-Indexed Knowledge Evolution in Dependent Type Theory* (`arXiv:2604.22530`),
Sections 5.5 and 8:

1. Runtime monitoring and violation localization (`monitoringTS`, `monitoringPresheaf`).
2. Credential revocation in security protocols (`revocationTS`, `revocationPresheaf`).
3. Defeasible defaults via trace-conditioned validity (`defeasibleTS`, `defeasiblePresheaf`).

Also provides concrete non-degenerate joint non-vacuity witnesses for the trace category,
extension-stable and non-monotone presheaves, typed backward restriction, and `trace-elim`.

## Main definitions

- `predPresheaf`: canonical knowledge presheaf induced by any prefix-closed trace predicate.
- `monitoringTS`, `monitoringPresheaf`: Section 8.1 runtime monitoring model (`Safe(τ)`).
- `revocationTS`, `revocationPresheaf`: Section 8.2 credential revocation model (`Auth(c, τ)`).
- `defeasibleTS`, `defeasiblePresheaf`: Section 8.3 defeasible defaults model
  (`CanAccess(u, r, τ)`).

## Main results

- `conceptual_consequence` (Theorem 5.5, `thm:conceptual-nonmono`): non-monotonicity of
  trace-indexed knowledge is equivalent to non-surjective contravariant restriction maps
  while weakening, substitution, subject reduction, semantic soundness, and consistency hold
  unconditionally in the DEKL 2.0 proof calculus.
- `application_index_shift` (Proposition 8.1, `prop:application-index-shift`): invalidation
  of a prefix-closed policy predicate along `τ ⟶ τ'` produces a witness typable at `K(τ)`
  that is not typable at `K(τ')` (with no closed witness at `K(τ')`), instantiated on
  runtime monitoring, credential revocation, and defeasible defaults.
-/

public section

namespace Papers.arxiv_2604_22530

open CategoryTheory Opposite

universe u

/-! ### Prefix-Closed Predicate Presheaves and Syntactic Index-Shift Lemmas -/

section GeneralIndexShift

variable {ts : TransitionSystem.{u}}

/-- Prefix-closed predicates on `FiniteTraceCat ts` induce a canonical `KnowledgePresheaf ts`
whose fiber at `τ` is `ULift (PLift (P τ))`. -/
@[expose] def predPresheaf (P : FiniteTraceCat ts → Prop)
    (hprefix : ∀ {τ₁ τ₂ : FiniteTraceCat ts}, (τ₁ ⟶ τ₂) → P τ₂ → P τ₁) :
    KnowledgePresheaf.{u, u} ts where
  obj X := ULift.{u} (PLift (P X.unop))
  map f := TypeCat.ofHom fun x ↦ ⟨⟨hprefix f.unop x.down.down⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Invalidation of a prefix-closed predicate along `ε : τ₁ ⟶ τ₂` causes non-surjectivity
of the restriction map and hence non-monotonicity of `predPresheaf P hprefix`. -/
theorem predPresheaf_nonMonotone_of_invalidation {P : FiniteTraceCat ts → Prop}
    (hprefix : ∀ {τ₁ τ₂ : FiniteTraceCat ts}, (τ₁ ⟶ τ₂) → P τ₂ → P τ₁)
    {τ₁ τ₂ : FiniteTraceCat ts} (ε : τ₁ ⟶ τ₂) (h1 : P τ₁) (h2 : ¬ P τ₂) :
    ¬ Function.Surjective (restrict (predPresheaf P hprefix) ε) ∧
    IsNonMonotone (predPresheaf P hprefix) := by
  have hns : ¬ Function.Surjective (restrict (predPresheaf P hprefix) ε) := by
    intro hsurj
    rcases hsurj ⟨⟨h1⟩⟩ with ⟨⟨⟨h2'⟩⟩, _⟩
    exact h2 h2'
  exact ⟨hns, (nonmonotonicity_characterization _).mpr ⟨τ₁, τ₂, ε, hns⟩⟩

/-- A knowledge witness constant `knowConst k` at index `τ₁` is not closed-typable at any
distinct trace index `τ₂ ≠ τ₁`. -/
theorem not_hasType_knowConst_of_ne_trace {Kf : KnowledgePresheaf.{u, u} ts}
    {τ₁ τ₂ : FiniteTraceCat ts} (hne : τ₁ ≠ τ₂) (k : Kf.obj (op τ₁)) :
    ¬ HasType [] (.knowConst k) (.knowTy (Term.quoteTrace τ₂.trace)) := by
  intro ht
  rcases deriv_sound ht (.nil Term.idSubst Term.idSubst) with ⟨_, _, hR, htv⟩
  simp only [Term.subst_id] at hR htv
  have hK : SemTy (ts := ts) (Kf := Kf) (.typeL 0)
      (.knowTy (Term.quoteTrace τ₂.trace)) (.knowTy (Term.quoteTrace τ₂.trace)) (knowPER τ₂) :=
    semTy_iff_layer.mpr (.knowTy (fun _ h ↦ by cases h) (fun h ↦ by cases h) (.refl _) (.refl _))
  rw [semTy_functional hR hK (.refl _)] at htv
  rcases htv with ⟨k₂, hk₂, _⟩
  have heq := (knowEval_functional ⟨0, .const k .refl⟩ hk₂).1
  exact hne heq

/-- If the knowledge fiber `Kf.obj (op τ)` is empty, then there is no closed DEKL 2.0 term
of type `K(τ)`. -/
theorem not_exists_closed_knowTerm_of_isEmpty {Kf : KnowledgePresheaf.{u, u} ts}
    {τ : FiniteTraceCat ts} (hempty : IsEmpty (Kf.obj (op τ))) :
    ¬ ∃ t : Term ts Kf, HasType [] t (.knowTy (Term.quoteTrace τ.trace)) := by
  rintro ⟨t, ht⟩
  rcases deriv_sound ht (.nil Term.idSubst Term.idSubst) with ⟨_, _, hR, htv⟩
  simp only [Term.subst_id] at hR htv
  have hK : SemTy (ts := ts) (Kf := Kf) (.typeL 0)
      (.knowTy (Term.quoteTrace τ.trace)) (.knowTy (Term.quoteTrace τ.trace)) (knowPER τ) :=
    semTy_iff_layer.mpr (.knowTy (fun _ h ↦ by cases h) (fun h ↦ by cases h) (.refl _) (.refl _))
  rw [semTy_functional hR hK (.refl _)] at htv
  rcases htv with ⟨k, _, _⟩
  exact hempty.false k

/-- **Theorem 5.5 (Conceptual Consequence, `thm:conceptual-nonmono`)**:
For every transition system `ts` and knowledge presheaf `Kf`:
1. Non-monotonicity of `Kf` is equivalent to the failure of some contravariant restriction
   morphism `Kf.map ε.op` to be an epimorphism (surjective);
2. Regardless of whether `Kf` is non-monotone, the DEKL 2.0 proof calculus over `(ts, Kf)`
   unconditionally satisfies weakening (Theorem 7.3), substitution (Theorem 7.4), subject
   reduction (Theorem 7.5), semantic soundness (Theorem 7.1), and consistency (Theorem 7.2). -/
theorem conceptual_consequence (Kf : KnowledgePresheaf.{u, u} ts) :
    (IsNonMonotone Kf ↔ ∃ (τ τ' : FiniteTraceCat ts) (ε : τ ⟶ τ'), ¬ Epi (Kf.map ε.op)) ∧
    (∀ {Γ : Ctx ts Kf} {t A B : Term ts Kf} {s : UniverseSort},
      HasType Γ t A → HasType Γ B (.sort s) → HasType (B :: Γ) (Term.wk t) (Term.wk A)) ∧
    (∀ {Γ : Ctx ts Kf} {A B t s : Term ts Kf},
      HasType (A :: Γ) t B → HasType Γ s A → HasType Γ (Term.subst0 t s) (Term.subst0 B s)) ∧
    (∀ {Γ : Ctx ts Kf} {t t' A : Term ts Kf},
      HasType Γ t A → Red t t' → HasType Γ t' A) ∧
    (¬ ∃ t : Term ts Kf, HasType [] t .bot) :=
  ⟨nonmonotonicity_iff_exists_not_epi Kf,
   fun ht hB ↦ weakening ht hB,
   fun ht hs ↦ substitution ht hs,
   fun ht hred ↦ subject_reduction ht hred,
   consistency⟩

/-- **Proposition 8.1 (Application-level index shift principle,
`prop:application-index-shift`)**:
For any prefix-closed knowledge family `K := predPresheaf P hprefix`, if an extension
`ε : τ ⟶ τ'` invalidates the policy predicate (`P τ` and `¬ P τ'`), then:
1. There exists a witness `k : K.obj (op τ)` with closed DEKL typing `⊢ knowConst k : K(τ)`;
2. `knowConst k` is not typable at `K(τ')` (indeed, no closed DEKL term inhabits `K(τ')`);
3. `K` is non-monotone; and
4. The DEKL calculus over `(ts, K)` remains consistent (`¬ ∃ t, ⊢ t : ⊥`) and retains
   weakening, substitution, and subject reduction. -/
theorem application_index_shift {P : FiniteTraceCat ts → Prop}
    (hprefix : ∀ {τ₁ τ₂ : FiniteTraceCat ts}, (τ₁ ⟶ τ₂) → P τ₂ → P τ₁)
    {τ τ' : FiniteTraceCat ts} (ε : τ ⟶ τ') (hvalid : P τ) (hinvalid : ¬ P τ') :
    let K := predPresheaf P hprefix
    (∃ k : K.obj (op τ),
      HasType [] (.knowConst k) (.knowTy (Term.quoteTrace τ.trace)) ∧
      ¬ HasType [] (.knowConst k) (.knowTy (Term.quoteTrace τ'.trace))) ∧
    (¬ ∃ t : Term ts K, HasType [] t (.knowTy (Term.quoteTrace τ'.trace))) ∧
    IsNonMonotone K ∧
    (¬ ∃ t : Term ts K, HasType [] t .bot) := by
  intro K
  have hne : τ ≠ τ' := fun heq ↦ hinvalid (heq ▸ hvalid)
  have hempty : IsEmpty (K.obj (op τ')) := ⟨fun x ↦ hinvalid x.down.down⟩
  let k : K.obj (op τ) := ULift.up (PLift.up hvalid)
  refine ⟨⟨k, .knowConst k .ctxNil, not_hasType_knowConst_of_ne_trace hne k⟩,
    not_exists_closed_knowTerm_of_isEmpty hempty,
    (predPresheaf_nonMonotone_of_invalidation hprefix ε hvalid hinvalid).2,
    consistency⟩

/-- Helper: forbidding an event `e_bad` from a trace's event list is always prefix-closed. -/
theorem eventNotMem_prefix_closed (e_bad : ts.Event) :
    ∀ {τ₁ τ₂ : FiniteTraceCat ts}, (τ₁ ⟶ τ₂) →
      e_bad ∉ τ₂.trace.events → e_bad ∉ τ₁.trace.events := by
  intro τ₁ τ₂ ε hnot hmem
  cases τ₁ with
  | mk s0 s1 t1 =>
      cases τ₂ with
      | mk s0' s2 t2 =>
          cases ε with
          | mk hstart suffix hconcat =>
              simp only at hstart hconcat
              cases hstart
              simp only at hconcat
              rw [← hconcat, FinTrace.events_concat] at hnot
              exact hnot (List.mem_append_left _ hmem)

end GeneralIndexShift

/-! ### Section 8.1: Runtime Monitoring and Violation Localization -/

/-- States for the Section 8.1 runtime monitoring model. -/
inductive MonitorState : Type
  | ok
  | violated
  deriving DecidableEq

/-- Events for the Section 8.1 runtime monitoring model. -/
inductive MonitorEvent : Type
  | access
  | viol
  deriving DecidableEq

/-- Transition relation for the Section 8.1 runtime monitoring model. -/
inductive MonitorStep : MonitorState → MonitorEvent → MonitorState → Type
  | doAccess : MonitorStep .ok .access .ok
  | doViol : MonitorStep .ok .viol .violated
  | stayViol : MonitorStep .violated .viol .violated

/-- Transition system for Section 8.1 runtime monitoring and violation localization. -/
@[expose] def monitoringTS : TransitionSystem.{0} where
  State := MonitorState
  Event := MonitorEvent
  Step := MonitorStep

/-- Policy predicate `Safe(τ)` (`main.tex` Section 8.1): no policy-violating event `viol`
has occurred on trace `τ`. -/
@[expose] def MonitorSafe (τ : FiniteTraceCat monitoringTS) : Prop :=
  MonitorEvent.viol ∉ τ.trace.events

/-- Knowledge presheaf `Safe : T_fᵒᵖ ⥤ Type` for Section 8.1 runtime monitoring. -/
@[expose] def monitoringPresheaf : KnowledgePresheaf.{0, 0} monitoringTS :=
  predPresheaf MonitorSafe (eventNotMem_prefix_closed (ts := monitoringTS) MonitorEvent.viol)

/-- Concrete safe prefix `τ_safe : ok --access--> ok` in `monitoringTS`. -/
@[expose] def monitorSafeTrace : FiniteTraceCat monitoringTS :=
  ⟨MonitorState.ok, MonitorState.ok, FinTrace.single MonitorEvent.access MonitorStep.doAccess⟩

/-- Violating extension `τ_viol = τ_safe · viol` in `monitoringTS`. -/
@[expose] def monitorViolTrace : FiniteTraceCat monitoringTS :=
  ⟨MonitorState.ok, MonitorState.violated,
    .step monitorSafeTrace.trace MonitorEvent.viol MonitorStep.doViol⟩

/-- Extension morphism `monitorSafeTrace ⟶ monitorViolTrace` localizing the violation step. -/
@[expose] def monitorViolExt : monitorSafeTrace ⟶ monitorViolTrace :=
  TraceExtension.ofStep monitorSafeTrace MonitorEvent.viol MonitorStep.doViol

/-- Section 8.1 violation localization theorem and index-shift instantiation:
1. `monitoringPresheaf` is non-monotone;
2. The violating extension step has a closed typed DEKL extension witness
   `⊢ stepExt ... : Extf(τ_safe, τ_viol)`;
3. There is a closed `Safe(τ_safe)` witness not typable at `Safe(τ_viol)` (and no closed
   `Safe(τ_viol)` witness exists). -/
theorem monitoring_index_shift :
    IsNonMonotone monitoringPresheaf ∧
    HasType (Kf := monitoringPresheaf) []
      (.stepExt (.stateConst MonitorState.ok) (Term.quoteTrace monitorSafeTrace.trace)
        (.eventConst MonitorEvent.viol) (.stepConst MonitorStep.doViol))
      (.extTy (Term.quoteTrace monitorSafeTrace.trace) (Term.quoteTrace monitorViolTrace.trace)) ∧
    (∃ k : monitoringPresheaf.obj (op monitorSafeTrace),
      HasType [] (.knowConst k) (.knowTy (Term.quoteTrace monitorSafeTrace.trace)) ∧
      ¬ HasType [] (.knowConst k) (.knowTy (Term.quoteTrace monitorViolTrace.trace))) ∧
    (¬ ∃ t : Term monitoringTS monitoringPresheaf,
      HasType [] t (.knowTy (Term.quoteTrace monitorViolTrace.trace))) := by
  have hvalid : MonitorSafe monitorSafeTrace := by
    simp only [MonitorSafe, monitorSafeTrace]
    intro h; cases h with | tail _ h' => cases h'
  have hinvalid : ¬ MonitorSafe monitorViolTrace := by
    simp only [MonitorSafe, monitorViolTrace, monitorSafeTrace, not_not]
    exact List.mem_append_right _ (List.Mem.head _)
  rcases application_index_shift (P := MonitorSafe)
    (eventNotMem_prefix_closed (ts := monitoringTS) MonitorEvent.viol)
    monitorViolExt hvalid hinvalid with ⟨hwit, hnone, hnm, _⟩
  have hstepExt : HasType (Kf := monitoringPresheaf) []
      (.stepExt (.stateConst MonitorState.ok) (Term.quoteTrace monitorSafeTrace.trace)
        (.eventConst MonitorEvent.viol) (.stepConst MonitorStep.doViol))
      (.extTy (Term.quoteTrace monitorSafeTrace.trace) (Term.quoteTrace monitorViolTrace.trace)) :=
    .stepExt (.stateConst (ts := monitoringTS) MonitorState.ok .ctxNil)
      (.stateConst (ts := monitoringTS) MonitorState.ok .ctxNil)
      (.stateConst (ts := monitoringTS) MonitorState.violated .ctxNil)
      (hasType_quoteTrace .ctxNil monitorSafeTrace.trace)
      (.eventConst (ts := monitoringTS) MonitorEvent.viol .ctxNil)
      (.stepConst (ts := monitoringTS) MonitorStep.doViol .ctxNil)
  exact ⟨hnm, hstepExt, hwit, hnone⟩

/-! ### Section 8.2: Credential Revocation in Security Protocols -/

/-- States for the Section 8.2 credential revocation protocol model. -/
inductive RevocState : Type
  | init
  | active
  | revoked
  deriving DecidableEq

/-- Events for the Section 8.2 credential revocation protocol model. -/
inductive RevocEvent : Type
  | issue
  | use
  | revoke
  deriving DecidableEq

/-- Transition relation for the Section 8.2 credential revocation protocol model. -/
inductive RevocStep : RevocState → RevocEvent → RevocState → Type
  | doIssue : RevocStep .init .issue .active
  | doUse : RevocStep .active .use .active
  | doRevoke : RevocStep .active .revoke .revoked
  | stayRevoked : RevocStep .revoked .revoke .revoked

/-- Transition system for Section 8.2 credential revocation. -/
@[expose] def revocationTS : TransitionSystem.{0} where
  State := RevocState
  Event := RevocEvent
  Step := RevocStep

/-- Policy predicate `Auth(c, τ)` (`main.tex` Section 8.2): no revocation event has occurred
on trace `τ`. -/
@[expose] def RevocAuth (τ : FiniteTraceCat revocationTS) : Prop :=
  RevocEvent.revoke ∉ τ.trace.events

/-- Knowledge presheaf `Auth : T_fᵒᵖ ⥤ Type` for Section 8.2 credential revocation. -/
@[expose] def revocationPresheaf : KnowledgePresheaf.{0, 0} revocationTS :=
  predPresheaf RevocAuth (eventNotMem_prefix_closed (ts := revocationTS) RevocEvent.revoke)

/-- Issuance-only prefix `τ_iss : init --issue--> active` in `revocationTS`. -/
@[expose] def revocIssuedTrace : FiniteTraceCat revocationTS :=
  ⟨RevocState.init, RevocState.active, FinTrace.single RevocEvent.issue RevocStep.doIssue⟩

/-- Revoked extension `τ_rev = τ_iss · revoke` in `revocationTS`. -/
@[expose] def revocRevokedTrace : FiniteTraceCat revocationTS :=
  ⟨RevocState.init, RevocState.revoked,
    .step revocIssuedTrace.trace RevocEvent.revoke RevocStep.doRevoke⟩

/-- Extension morphism `revocIssuedTrace ⟶ revocRevokedTrace` for credential revocation. -/
@[expose] def revocExt : revocIssuedTrace ⟶ revocRevokedTrace :=
  TraceExtension.ofStep revocIssuedTrace RevocEvent.revoke RevocStep.doRevoke

/-- Section 8.2 credential revocation theorem:
1. `revocationPresheaf` is non-monotone;
2. The backward restriction function `λ k. restrict(ρ, k) : Auth(τ_rev) → Auth(τ_iss)` is
   explicitly derivable in DEKL 2.0 (`main.tex` lines 783–789);
3. Forward transport fails: a valid witness `q : Auth(τ_iss)` is not typable at `Auth(τ_rev)`
   and no closed witness exists at `Auth(τ_rev)`. -/
theorem revocation_index_shift :
    let ρ : Term revocationTS revocationPresheaf :=
      .stepExt (.stateConst RevocState.active) (Term.quoteTrace revocIssuedTrace.trace)
        (.eventConst RevocEvent.revoke) (.stepConst RevocStep.doRevoke)
    IsNonMonotone revocationPresheaf ∧
    HasType []
      (.lam (.knowTy (Term.quoteTrace revocRevokedTrace.trace))
        (.restrict (Term.wk ρ) (.var 0)))
      (.pi (.knowTy (Term.quoteTrace revocRevokedTrace.trace))
        (Term.wk (.knowTy (Term.quoteTrace revocIssuedTrace.trace)))) ∧
    (∃ q : revocationPresheaf.obj (op revocIssuedTrace),
      HasType [] (.knowConst q) (.knowTy (Term.quoteTrace revocIssuedTrace.trace)) ∧
      ¬ HasType [] (.knowConst q) (.knowTy (Term.quoteTrace revocRevokedTrace.trace))) ∧
    (¬ ∃ t : Term revocationTS revocationPresheaf,
      HasType [] t (.knowTy (Term.quoteTrace revocRevokedTrace.trace))) := by
  intro ρ
  have hvalid : RevocAuth revocIssuedTrace := by
    simp only [RevocAuth, revocIssuedTrace]
    intro h; cases h with | tail _ h' => cases h'
  have hinvalid : ¬ RevocAuth revocRevokedTrace := by
    simp only [RevocAuth, revocRevokedTrace, revocIssuedTrace, not_not]
    exact List.mem_append_right _ (List.Mem.head _)
  rcases application_index_shift (P := RevocAuth)
    (eventNotMem_prefix_closed (ts := revocationTS) RevocEvent.revoke)
    revocExt hvalid hinvalid with ⟨hwit, hnone, hnm, _⟩
  have hA : HasType (Kf := revocationPresheaf) []
      (.knowTy (Term.quoteTrace revocRevokedTrace.trace)) (.sort (.typeL 0)) :=
    .knowTy (.stateConst RevocState.init .ctxNil) (.stateConst RevocState.revoked .ctxNil)
      (hasType_quoteTrace .ctxNil revocRevokedTrace.trace)
  have hctx : CtxWf (Kf := revocationPresheaf)
      [Term.knowTy (Term.quoteTrace revocRevokedTrace.trace)] :=
    .ctxCons .ctxNil hA
  have hB : HasType (Kf := revocationPresheaf)
      [Term.knowTy (Term.quoteTrace revocRevokedTrace.trace)]
      (Term.wk (.knowTy (Term.quoteTrace revocIssuedTrace.trace))) (.sort (.typeL 0)) :=
    weakening (.knowTy (.stateConst RevocState.init .ctxNil) (.stateConst RevocState.active .ctxNil)
      (hasType_quoteTrace .ctxNil revocIssuedTrace.trace)) hA
  have hρ0 : HasType (Kf := revocationPresheaf) [] ρ
      (.extTy (Term.quoteTrace revocIssuedTrace.trace) (Term.quoteTrace revocRevokedTrace.trace)) :=
    .stepExt (.stateConst (ts := revocationTS) RevocState.init .ctxNil)
      (.stateConst (ts := revocationTS) RevocState.active .ctxNil)
      (.stateConst (ts := revocationTS) RevocState.revoked .ctxNil)
      (hasType_quoteTrace .ctxNil revocIssuedTrace.trace)
      (.eventConst (ts := revocationTS) RevocEvent.revoke .ctxNil)
      (.stepConst (ts := revocationTS) RevocStep.doRevoke .ctxNil)
  have hρ1 : HasType (Kf := revocationPresheaf)
      [Term.knowTy (Term.quoteTrace revocRevokedTrace.trace)] (Term.wk ρ)
      (.extTy (Term.quoteTrace revocIssuedTrace.trace) (Term.quoteTrace revocRevokedTrace.trace)) :=
    by
      have hw := weakening hρ0 hA
      simpa only [Term.wk_extTy, Term.wk_quoteTrace] using hw
  have hvar : HasType (Kf := revocationPresheaf)
      [Term.knowTy (Term.quoteTrace revocRevokedTrace.trace)] (.var 0)
      (.knowTy (Term.quoteTrace revocRevokedTrace.trace)) := by
    have hv : HasType (Kf := revocationPresheaf)
        [Term.knowTy (Term.quoteTrace revocRevokedTrace.trace)] (.var 0)
        (Term.wk (.knowTy (Term.quoteTrace revocRevokedTrace.trace))) := .var hctx .zero
    simpa only [Term.wk_knowTy, Term.wk_quoteTrace] using hv
  have hbody : HasType (Kf := revocationPresheaf)
      [Term.knowTy (Term.quoteTrace revocRevokedTrace.trace)]
      (.restrict (Term.wk ρ) (.var 0))
      (Term.wk (.knowTy (Term.quoteTrace revocIssuedTrace.trace))) := by
    have hr := Deriv.restrict (.stateConst RevocState.init hctx)
      (.stateConst RevocState.active hctx) (.stateConst RevocState.revoked hctx)
      (hasType_quoteTrace hctx revocIssuedTrace.trace)
      (hasType_quoteTrace hctx revocRevokedTrace.trace) hρ1 hvar
    simpa only [Term.wk_knowTy, Term.wk_quoteTrace] using hr
  have hlam : HasType (Kf := revocationPresheaf) []
      (.lam (.knowTy (Term.quoteTrace revocRevokedTrace.trace))
        (.restrict (Term.wk ρ) (.var 0)))
      (.pi (.knowTy (Term.quoteTrace revocRevokedTrace.trace))
        (Term.wk (.knowTy (Term.quoteTrace revocIssuedTrace.trace)))) :=
    .lam hA hB (.typeL_typeL 0 0) hbody
  exact ⟨hnm, hlam, hwit, hnone⟩

/-! ### Section 8.3: Defeasible Defaults via Trace-Conditioned Validity -/

/-- States for the Section 8.3 defeasible defaults model. -/
inductive DefaultState : Type
  | normal
  | risky
  deriving DecidableEq

/-- Events for the Section 8.3 defeasible defaults model. -/
inductive DefaultEvent : Type
  | routine
  | risk
  deriving DecidableEq

/-- Transition relation for the Section 8.3 defeasible defaults model. -/
inductive DefaultStep : DefaultState → DefaultEvent → DefaultState → Type
  | doRoutine : DefaultStep .normal .routine .normal
  | doRisk : DefaultStep .normal .risk .risky
  | stayRisky : DefaultStep .risky .risk .risky

/-- Transition system for Section 8.3 defeasible defaults. -/
@[expose] def defeasibleTS : TransitionSystem.{0} where
  State := DefaultState
  Event := DefaultEvent
  Step := DefaultStep

/-- Policy predicate `CanAccess(u, r, τ)` (`main.tex` Section 8.3): no risk event has
invalidated default access on trace `τ`. -/
@[expose] def DefaultCanAccess (τ : FiniteTraceCat defeasibleTS) : Prop :=
  DefaultEvent.risk ∉ τ.trace.events

/-- Knowledge presheaf `CanAccess : T_fᵒᵖ ⥤ Type` for Section 8.3 defeasible defaults. -/
@[expose] def defeasiblePresheaf : KnowledgePresheaf.{0, 0} defeasibleTS :=
  predPresheaf DefaultCanAccess (eventNotMem_prefix_closed (ts := defeasibleTS) DefaultEvent.risk)

/-- Normal default trace `τ_def : normal --routine--> normal` in `defeasibleTS`. -/
@[expose] def defaultValidTrace : FiniteTraceCat defeasibleTS :=
  ⟨DefaultState.normal, DefaultState.normal,
    FinTrace.single DefaultEvent.routine DefaultStep.doRoutine⟩

/-- Risk-extended trace `τ_risk = τ_def · risk` in `defeasibleTS`. -/
@[expose] def defaultRiskTrace : FiniteTraceCat defeasibleTS :=
  ⟨DefaultState.normal, DefaultState.risky,
    .step defaultValidTrace.trace DefaultEvent.risk DefaultStep.doRisk⟩

/-- Extension morphism `defaultValidTrace ⟶ defaultRiskTrace` introducing the risk event. -/
@[expose] def defaultRiskExt : defaultValidTrace ⟶ defaultRiskTrace :=
  TraceExtension.ofStep defaultValidTrace DefaultEvent.risk DefaultStep.doRisk

/-- Section 8.3 defeasible defaults theorem:
`defeasiblePresheaf` is non-monotone, a default access witness at `τ_def` fails to be typable
at `τ_risk`, and no contradiction is derivable (`¬ ∃ t, ⊢ t : ⊥`). -/
theorem defeasible_index_shift :
    IsNonMonotone defeasiblePresheaf ∧
    (∃ d : defeasiblePresheaf.obj (op defaultValidTrace),
      HasType [] (.knowConst d) (.knowTy (Term.quoteTrace defaultValidTrace.trace)) ∧
      ¬ HasType [] (.knowConst d) (.knowTy (Term.quoteTrace defaultRiskTrace.trace))) ∧
    (¬ ∃ t : Term defeasibleTS defeasiblePresheaf,
      HasType [] t (.knowTy (Term.quoteTrace defaultRiskTrace.trace))) ∧
    (¬ ∃ t : Term defeasibleTS defeasiblePresheaf, HasType [] t .bot) := by
  have hvalid : DefaultCanAccess defaultValidTrace := by
    simp only [DefaultCanAccess, defaultValidTrace]
    intro h; cases h with | tail _ h' => cases h'
  have hinvalid : ¬ DefaultCanAccess defaultRiskTrace := by
    simp only [DefaultCanAccess, defaultRiskTrace, defaultValidTrace, not_not]
    exact List.mem_append_right _ (List.Mem.head _)
  rcases application_index_shift (P := DefaultCanAccess)
    (eventNotMem_prefix_closed (ts := defeasibleTS) DefaultEvent.risk)
    defaultRiskExt hvalid hinvalid with ⟨hwit, hnone, hnm, hcons⟩
  exact ⟨hnm, hwit, hnone, hcons⟩

/-! ### Joint Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Objects -/

/-- Constant two-element (`Bool`) knowledge presheaf over `revocationTS`, witnessing that the
monotone/extension-stable fragment of Proposition 5.6 is non-trivially inhabited. -/
@[expose] def constBoolPresheaf : KnowledgePresheaf.{0, 0} revocationTS where
  obj _ := Bool
  map _ := 𝟙 Bool
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Non-vacuity witness for **Proposition 5.6 (`prefix_stability_criterion`)**:
`constBoolPresheaf` is extension-stable, not non-monotone, and has a non-subsingleton fiber. -/
theorem nonvacuity_extensionStable :
    IsExtensionStable constBoolPresheaf ∧
    ¬ IsNonMonotone constBoolPresheaf ∧
    (∃ b₁ b₂ : constBoolPresheaf.obj (op revocIssuedTrace), b₁ ≠ b₂) := by
  have hstab : IsExtensionStable constBoolPresheaf :=
    prefix_stability_criterion constBoolPresheaf (fun _ ↦ Function.surjective_id)
  exact ⟨hstab, (extensionStable_iff_not_nonMonotone constBoolPresheaf).mp hstab,
    ⟨true, false, fun h ↦ by cases h⟩⟩

/-- Non-vacuity witness for **Theorem 5.5 (`conceptual_consequence`)**:
there exists a non-degenerate transition system and non-monotone knowledge presheaf whose
DEKL 2.0 calculus simultaneously satisfies weakening, substitution, subject reduction, and
consistency. -/
theorem nonvacuity_conceptual_consequence :
    ∃ (ts : TransitionSystem.{0}) (Kf : KnowledgePresheaf.{0, 0} ts),
      IsNonMonotone Kf ∧
      (¬ ∃ t : Term ts Kf, HasType [] t .bot) ∧
      (∀ {Γ : Ctx ts Kf} {t t' A : Term ts Kf}, HasType Γ t A → Red t t' → HasType Γ t' A) :=
  ⟨revocationTS, revocationPresheaf, revocation_index_shift.1, consistency,
    fun ht hred ↦ subject_reduction ht hred⟩

/-- Non-vacuity witness for **Theorems 4.1, 4.2, 6.1, 6.4, and Corollary B.4**:
a concrete 2-step trace `init --issue--> active --use--> active` in `revocationTS` with
distinct endpoints, length 2, witnessing reachability and exact round-trip trace adequacy. -/
theorem nonvacuity_trace_and_adequacy :
    let τ₂ : FinTrace revocationTS RevocState.init RevocState.active :=
      .step (FinTrace.single RevocEvent.issue RevocStep.doIssue) RevocEvent.use RevocStep.doUse
    RevocState.init ≠ RevocState.active ∧
    τ₂.length = 2 ∧
    revocationTS.Reachable RevocState.init RevocState.active ∧
    interpTrace (hasType_quoteTrace (Kf := revocationPresheaf) .ctxNil τ₂) = τ₂ := by
  intro τ₂
  exact ⟨by decide, rfl, trace_proof_correspondence τ₂, interpTrace_quoteTrace τ₂⟩

/-- Non-vacuity witness for **`trace-elim` operational reduction** in DEKL 2.0:
a closed `trace-elim` term computing trace length on the 2-step trace `init → active → active`
multi-step reduces (`MultiRed`) to `Term.quoteNat 2`. -/
theorem nonvacuity_traceElim_length :
    let τ₂ : FinTrace revocationTS RevocState.init RevocState.active :=
      .step (FinTrace.single RevocEvent.issue RevocStep.doIssue) RevocEvent.use RevocStep.doUse
    let P : Term revocationTS revocationPresheaf :=
      .lam .stateTy (.lam (.finTraceTy (.stateConst RevocState.init) (.var 0)) .natTy)
    let sc : Term revocationTS revocationPresheaf :=
      .lam .stateTy (.lam .stateTy
        (.lam (.finTraceTy (.stateConst RevocState.init) (.var 1))
          (.lam .eventTy
            (.lam (.stepTy (.var 3) (.var 0) (.var 2))
              (.lam .natTy (.succ (.var 0)))))))
    let t : Term revocationTS revocationPresheaf :=
      .traceElim (.stateConst RevocState.init) P .zero sc (.stateConst RevocState.active)
        (Term.quoteTrace τ₂)
    MultiRed t (Term.quoteNat 2) := by
  intro τ₂ P sc t
  have happ6 : ∀ (a b c d e f : Term revocationTS revocationPresheaf),
      MultiRed (Term.app6 sc a b c d e f) (.succ f) := by
    intro a b c d e f
    refine (multiRed_app (multiRed_app (multiRed_app (multiRed_app (multiRed_app
      (Relation.ReflTransGen.single (.beta _ _ _)) .refl) .refl) .refl) .refl) .refl).trans ?_
    refine (multiRed_app (multiRed_app (multiRed_app (multiRed_app
      (Relation.ReflTransGen.single (.beta _ _ _)) .refl) .refl) .refl) .refl).trans ?_
    refine (multiRed_app (multiRed_app (multiRed_app
      (Relation.ReflTransGen.single (.beta _ _ _)) .refl) .refl) .refl).trans ?_
    refine (multiRed_app (multiRed_app
      (Relation.ReflTransGen.single (.beta _ _ _)) .refl) .refl).trans ?_
    refine (multiRed_app
      (Relation.ReflTransGen.single (.beta _ _ _)) .refl).trans ?_
    exact Relation.ReflTransGen.single (.beta _ _ _)
  have h1 : Red t (Term.app6 sc (.stateConst RevocState.active) (.stateConst RevocState.active)
      (Term.quoteTrace (FinTrace.single RevocEvent.issue RevocStep.doIssue))
      (.eventConst RevocEvent.use) (.stepConst RevocStep.doUse)
      (.traceElim (.stateConst RevocState.init) P .zero sc (.stateConst RevocState.active)
        (Term.quoteTrace (FinTrace.single RevocEvent.issue RevocStep.doIssue)))) :=
    .traceElim_step _ _ _ _ _ _ _ _ _
  have h2 : MultiRed (.traceElim (.stateConst RevocState.init) P .zero sc
      (.stateConst RevocState.active)
      (Term.quoteTrace (FinTrace.single RevocEvent.issue RevocStep.doIssue))) (.succ .zero) := by
    have s1 : Red (.traceElim (.stateConst RevocState.init) P .zero sc
        (.stateConst RevocState.active)
        (Term.quoteTrace (FinTrace.single RevocEvent.issue RevocStep.doIssue)))
        (Term.app6 sc (.stateConst RevocState.init) (.stateConst RevocState.active)
          (.nil (.stateConst RevocState.init)) (.eventConst RevocEvent.issue)
          (.stepConst RevocStep.doIssue)
          (.traceElim (.stateConst RevocState.init) P .zero sc (.stateConst RevocState.init)
            (.nil (.stateConst RevocState.init)))) :=
      .traceElim_step _ _ _ _ _ _ _ _ _
    have s2 := happ6 (.stateConst RevocState.init) (.stateConst RevocState.active)
      (.nil (.stateConst RevocState.init)) (.eventConst RevocEvent.issue)
      (.stepConst RevocStep.doIssue)
      (.traceElim (.stateConst RevocState.init) P .zero sc (.stateConst RevocState.init)
        (.nil (.stateConst RevocState.init)))
    have s3 : Red (.succ (.traceElim (.stateConst RevocState.init) P .zero sc
        (.stateConst RevocState.init) (.nil (.stateConst RevocState.init)))) (.succ .zero) :=
      .succ (.traceElim_nil _ _ _ _ _ _)
    exact (Relation.ReflTransGen.single s1).trans (s2.trans (Relation.ReflTransGen.single s3))
  have h3 := (Relation.ReflTransGen.single h1).trans (happ6 _ _ _ _ _ _)
  have hsucc : ∀ {a b : Term revocationTS revocationPresheaf},
      MultiRed a b → MultiRed (.succ a) (.succ b) := fun h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (.succ hstep)
  exact h3.trans (hsucc h2)

end Papers.arxiv_2604_22530
