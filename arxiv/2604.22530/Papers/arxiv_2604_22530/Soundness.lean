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

public import Papers.arxiv_2604_22530.Eval

/-!
# Fundamental Soundness, Consistency, and Trace Adequacy for DEKL 2.0

Proves the fundamental logical-relations soundness theorem (`deriv_sound`), logical consistency
(Theorem 7.2), and full trace adequacy (Lemmas 6.2, 6.3, B.3 and Theorem 6.4) for Chen Peng,
*DEKL 2.0: Trace-Indexed Knowledge Evolution in Dependent Type Theory* (`arXiv:2604.22530`).

## Main definitions

- `EnvRel`: binary PER on semantic variable environments realizing a context `Γ`.
- `interpTrace`: semantic interpretation of closed finite-trace terms as morphisms in
  `FreeTraceCat ts`.
- `ClosedFinTraceQuot`, `traceAdequacyEquiv`: closed syntactic finite-trace terms modulo
  definitional equality and their bijection with morphisms in `FreeTraceCat ts`.

## Main results

- `deriv_sound`: fundamental soundness of all DEKL 2.0 typing derivations in the stratified
  PER semantics.
- `consistency` (Theorem 7.2, `thm:consistency`): there is no closed derivation `⊢ t : ⊥`.
- `adequacy_sound` (Lemma 6.2, `lem:adequacy-sound`), `trace_constructor_adequacy`
  (Lemma B.3, `lem:trace-constructor-adequacy`), `adequacy_complete` (Lemma 6.3,
  `lem:adequacy-complete`), and `trace_adequacy` (Theorem 6.4, `thm:adequacy`).
-/

public section

namespace Papers.arxiv_2604_22530

open CategoryTheory Opposite

universe u

section Soundness

variable {ts : TransitionSystem.{u}} {Kf : KnowledgePresheaf.{u, u} ts}

/-! ### Semantic Environment PER `EnvRel` -/

/-- Binary semantic environment PER `EnvRel Γ γ₁ γ₂`: environments `γ₁` and `γ₂` are
semantically equal substitutions realizing context `Γ`. -/
inductive EnvRel : Ctx ts Kf → (ℕ → Term ts Kf) → (ℕ → Term ts Kf) → Prop
  | nil (γ₁ γ₂ : ℕ → Term ts Kf) : EnvRel [] γ₁ γ₂
  | cons {Γ : Ctx ts Kf} {A : Term ts Kf} {γ₁ γ₂ : ℕ → Term ts Kf}
      {s : UniverseSort} {R : Term ts Kf → Term ts Kf → Prop} :
      EnvRel Γ (fun n ↦ γ₁ (n + 1)) (fun n ↦ γ₂ (n + 1)) →
      SemTy s (Term.subst (fun n ↦ γ₁ (n + 1)) A) (Term.subst (fun n ↦ γ₂ (n + 1)) A) R →
      R (γ₁ 0) (γ₂ 0) →
      EnvRel (A :: Γ) γ₁ γ₂

/-- Symmetry of `EnvRel`. -/
theorem EnvRel.symm {Γ : Ctx ts Kf} {γ₁ γ₂ : ℕ → Term ts Kf} (h : EnvRel Γ γ₁ γ₂) :
    EnvRel Γ γ₂ γ₁ := by
  induction h with
  | nil γ₁ γ₂ => exact .nil γ₂ γ₁
  | cons _ hA h0 ih => exact .cons ih hA.symm (hA.isConvPER.symm h0)

/-- Transitivity of `EnvRel`. -/
theorem EnvRel.trans {Γ : Ctx ts Kf} {γ₁ γ₂ γ₃ : ℕ → Term ts Kf}
    (h₁₂ : EnvRel Γ γ₁ γ₂) (h₂₃ : EnvRel Γ γ₂ γ₃) : EnvRel Γ γ₁ γ₃ := by
  induction h₁₂ generalizing γ₃ with
  | nil _ _ => exact .nil _ _
  | cons _ hA₁₂ h0₁₂ ih =>
      cases h₂₃ with
      | cons hΓ₂₃ hA₂₃ h0₂₃ =>
          rcases hA₁₂.trans_eq hA₂₃ (.refl _) with ⟨hReq, hA₁₃⟩
          subst hReq
          exact .cons (ih hΓ₂₃) hA₁₃ (hA₁₂.isConvPER.trans h0₁₂ h0₂₃)

/-- Left reflexivity of `EnvRel`. -/
theorem EnvRel.refl_left {Γ : Ctx ts Kf} {γ₁ γ₂ : ℕ → Term ts Kf} (h : EnvRel Γ γ₁ γ₂) :
    EnvRel Γ γ₁ γ₁ :=
  h.trans h.symm

/-- Right reflexivity of `EnvRel`. -/
theorem EnvRel.refl_right {Γ : Ctx ts Kf} {γ₁ γ₂ : ℕ → Term ts Kf} (h : EnvRel Γ γ₁ γ₂) :
    EnvRel Γ γ₂ γ₂ :=
  h.symm.trans h

/-- Semantic lookup lemma: a de Bruijn variable lookup in `Γ` yields semantically related
values under any `EnvRel Γ γ₁ γ₂`. -/
theorem envRel_lookup {Γ : Ctx ts Kf} {n : ℕ} {A : Term ts Kf}
    (hlu : Lookup Γ n A) {γ₁ γ₂ : ℕ → Term ts Kf} (hγ : EnvRel Γ γ₁ γ₂) :
    ∃ (s : UniverseSort) (R : Term ts Kf → Term ts Kf → Prop),
      SemTy s (Term.subst γ₁ A) (Term.subst γ₂ A) R ∧ R (γ₁ n) (γ₂ n) := by
  induction hlu generalizing γ₁ γ₂ with
  | zero =>
      cases hγ with
      | @cons _ _ _ _ s R _ hA h0 =>
          rw [Term.subst_wk_eq, Term.subst_wk_eq]
          exact ⟨s, R, hA, h0⟩
  | succ _ ih =>
      cases hγ with
      | cons hΓ _ _ =>
          rcases ih hΓ with ⟨s, R, hA, hval⟩
          rw [Term.subst_wk_eq, Term.subst_wk_eq]
          exact ⟨s, R, hA, hval⟩

/-! ### Helper Extraction Lemmas for `SemTy` -/

private theorem uc0_ne_prop : UniverseSort.uc 0 ≠ .prop := fun h ↦ by cases h
private theorem typeL0_ne_prop : UniverseSort.typeL 0 ≠ .prop := fun h ↦ by cases h
private theorem typeL0_ne_uc (i : ℕ) : UniverseSort.typeL 0 ≠ .uc i := fun h ↦ by cases h
private theorem prop_ne_uc (i : ℕ) : UniverseSort.prop ≠ .uc i := fun h ↦ by cases h

private theorem semTy_sort_next (s : UniverseSort) :
    SemTy (ts := ts) (Kf := Kf) s.next (.sort s) (.sort s) (univPER s) :=
  semTy_iff_layer.mpr (.sort (sortMem_next s) (.refl _) (.refl _))

private theorem piRule_uc0_self (s : UniverseSort) : PiRule (.uc 0) s s := by
  cases s with
  | uc i => simpa [Nat.zero_max] using PiRule.uc_uc 0 i
  | typeL i => simpa [Nat.zero_max] using PiRule.uc_typeL 0 i
  | prop => exact PiRule.uc0_prop

private theorem extract_semTy_of_sort {s s' : UniverseSort} {A₁ A₂ : Term ts Kf}
    {R_sort : Term ts Kf → Term ts Kf → Prop}
    (hSort : SemTy s' (.sort s) (.sort s) R_sort) (hA : R_sort A₁ A₂) :
    ∃ R, SemTy s A₁ A₂ R := by
  rw [semTy_functional hSort (semTy_sort_next s) (.refl _)] at hA
  exact hA

private theorem extract_state {s : UniverseSort} {R : Term ts Kf → Term ts Kf → Prop}
    {t₁ t₂ : Term ts Kf} (hR : SemTy s .stateTy .stateTy R) (hv : R t₁ t₂) :
    ∃ σ : ts.State, Conv t₁ (.stateConst σ) ∧ Conv t₂ (.stateConst σ) := by
  rw [semTy_functional hR
    (semTy_iff_layer.mpr (.stateTy (s := .uc 0) uc0_ne_prop (.refl _) (.refl _)))
    (.refl _)] at hv
  exact hv

private theorem extract_event {s : UniverseSort} {R : Term ts Kf → Term ts Kf → Prop}
    {t₁ t₂ : Term ts Kf} (hR : SemTy s .eventTy .eventTy R) (hv : R t₁ t₂) :
    ∃ e : ts.Event, Conv t₁ (.eventConst e) ∧ Conv t₂ (.eventConst e) := by
  rw [semTy_functional hR
    (semTy_iff_layer.mpr (.eventTy (s := .uc 0) uc0_ne_prop (.refl _) (.refl _)))
    (.refl _)] at hv
  exact hv

private theorem extract_nat {s : UniverseSort} {R : Term ts Kf → Term ts Kf → Prop}
    {t₁ t₂ : Term ts Kf} (hR : SemTy s .natTy .natTy R) (hv : R t₁ t₂) :
    ∃ n : ℕ, Conv t₁ (Term.quoteNat n) ∧ Conv t₂ (Term.quoteNat n) := by
  rw [semTy_functional hR
    (semTy_iff_layer.mpr (.natTy (s := .uc 0) uc0_ne_prop (.refl _) (.refl _)))
    (.refl _)] at hv
  exact hv

private theorem extract_step {s : UniverseSort} {R : Term ts Kf → Term ts Kf → Prop}
    {a₁ e₁ b₁ a₂ e₂ b₂ t₁ t₂ : Term ts Kf} {σ₁ σ₂ : ts.State} {ev : ts.Event}
    (hR : SemTy s (.stepTy a₁ e₁ b₁) (.stepTy a₂ e₂ b₂) R)
    (ha : Conv a₂ (.stateConst σ₁)) (he : Conv e₂ (.eventConst ev))
    (hb : Conv b₂ (.stateConst σ₂)) (hv : R t₁ t₂) :
    ∃ π : ts.Step σ₁ ev σ₂, Conv t₁ (.stepConst π) ∧ Conv t₂ (.stepConst π) := by
  rw [semTy_functional hR
    (semTy_iff_layer.mpr (.stepTy (s := .uc 0) uc0_ne_prop
      (conv_stepTy ha he hb) (conv_stepTy ha he hb))) (.refl _)] at hv
  exact hv

private theorem extract_finTrace {s : UniverseSort} {R : Term ts Kf → Term ts Kf → Prop}
    {a₁ b₁ a₂ b₂ t₁ t₂ : Term ts Kf} {σ₀ σ₁ : ts.State}
    (hR : SemTy s (.finTraceTy a₁ b₁) (.finTraceTy a₂ b₂) R)
    (ha : Conv a₂ (.stateConst σ₀)) (hb : Conv b₂ (.stateConst σ₁)) (hv : R t₁ t₂) :
    ∃ τ : FinTrace ts σ₀ σ₁, Conv t₁ (Term.quoteTrace τ) ∧ Conv t₂ (Term.quoteTrace τ) := by
  rw [semTy_functional hR
    (semTy_iff_layer.mpr (.finTraceTy (s := .uc 0) uc0_ne_prop
      (conv_finTraceTy ha hb) (conv_finTraceTy ha hb))) (.refl _)] at hv
  exact hv

private theorem extract_ext {s : UniverseSort} {R : Term ts Kf → Term ts Kf → Prop}
    {u₁ v₁ u₂ v₂ t₁ t₂ : Term ts Kf} {o₁ o₂ : FiniteTraceCat ts}
    (hR : SemTy s (.extTy u₁ v₁) (.extTy u₂ v₂) R)
    (hu : Conv u₂ (Term.quoteTrace o₁.trace)) (hv_t : Conv v₂ (Term.quoteTrace o₂.trace))
    (hv : R t₁ t₂) :
    ∃ ε : o₁ ⟶ o₂, ExtEval t₁ ε ∧ ExtEval t₂ ε := by
  rw [semTy_functional hR
    (semTy_iff_layer.mpr (.extTy (s := .uc 0) uc0_ne_prop
      (conv_extTy hu hv_t) (conv_extTy hu hv_t))) (.refl _)] at hv
  exact hv

private theorem extract_know {s : UniverseSort} {R : Term ts Kf → Term ts Kf → Prop}
    {u₁ u₂ t₁ t₂ : Term ts Kf} {o : FiniteTraceCat ts}
    (hR : SemTy s (.knowTy u₁) (.knowTy u₂) R)
    (hu : Conv u₂ (Term.quoteTrace o.trace)) (hv : R t₁ t₂) :
    ∃ k : Kf.obj (op o), KnowEval t₁ k ∧ KnowEval t₂ k := by
  rw [semTy_functional hR
    (semTy_iff_layer.mpr (.knowTy (s := .typeL 0) typeL0_ne_uc typeL0_ne_prop
      (conv_knowTy hu) (conv_knowTy hu))) (.refl _)] at hv
  exact hv

/-! ### Semantic Interpretation of `traceMotiveTy` and `traceStepCaseTy` -/

private theorem semTy_traceMotiveTy {σ₀₁ σ₀₂ : Term ts Kf} {s₀ : ts.State} (s : UniverseSort)
    (hσ1 : Conv σ₀₁ (.stateConst s₀)) (hσ2 : Conv σ₀₂ (.stateConst s₀)) :
    SemTy s.next (Term.traceMotiveTy σ₀₁ s) (Term.traceMotiveTy σ₀₂ s)
      (piPER statePER fun a ↦
        piPER (fun t₁ t₂ ↦ ∃ s₁, Conv a (.stateConst s₁) ∧ finTracePER s₀ s₁ t₁ t₂)
          (fun _ ↦ univPER s)) := by
  have hle : SortLe (.uc 0) s.next := sortLe_uc0_next s
  have hState : SemTy s.next (.stateTy : Term ts Kf) .stateTy statePER :=
    semTy_cumul hle (semTy_iff_layer.mpr (.stateTy uc0_ne_prop (.refl _) (.refl _)))
  apply semTy_iff_layer.mpr
  refine .pi (.refl _) (.refl _) (semTy_iff_layer.mp hState) ?_ ?_
  · intro a₁ a₂ ⟨s₁, ha1, ha2⟩
    rw [Term.subst0_traceMotiveTy_body, Term.subst0_traceMotiveTy_body]
    have hperEq : (fun t₁ t₂ : Term ts Kf ↦
        ∃ s₁', Conv a₁ (.stateConst s₁') ∧ finTracePER s₀ s₁' t₁ t₂) = finTracePER s₀ s₁ := by
      funext t₁ t₂; apply propext
      constructor
      · rintro ⟨s₁', ha1', hft⟩
        have hs := stateConst_conv_inj (.trans _ _ _ (.symm _ _ ha1') ha1)
        subst hs; exact hft
      · intro hft; exact ⟨s₁, ha1, hft⟩
    rw [hperEq]
    have hDom : SemTy s.next (.finTraceTy σ₀₁ a₁) (.finTraceTy σ₀₂ a₂) (finTracePER s₀ s₁) :=
      semTy_cumul hle (semTy_iff_layer.mpr (.finTraceTy uc0_ne_prop
        (conv_finTraceTy hσ1 ha1) (conv_finTraceTy hσ2 ha2)))
    refine .pi (.refl _) (.refl _) (semTy_iff_layer.mp hDom) ?_ (fun _ _ _ ↦ rfl)
    intro _ _ _
    exact semTy_iff_layer.mp (semTy_sort_next s)
  · intro a₁ a₂ ⟨s₁, ha1, ha2⟩
    congr 1; funext t₁ t₂; apply propext
    constructor
    · rintro ⟨s₁', h1', hft⟩
      have hs := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h1') ha1)
      subst hs; exact ⟨s₁', ha2, hft⟩
    · rintro ⟨s₁', h2', hft⟩
      have hs := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h2') ha2)
      subst hs; exact ⟨s₁', ha1, hft⟩

private def motiveFiber (s : UniverseSort) (P₁ : Term ts Kf) (a t : Term ts Kf) :
    Term ts Kf → Term ts Kf → Prop :=
  fun x y ↦ ∃ R, SemTy s (.app (.app P₁ a) t) (.app (.app P₁ a) t) R ∧ R x y

private theorem motiveFiber_conv {s : UniverseSort} {P₁ a₁ a₂ t₁ t₂ : Term ts Kf}
    (ha : Conv a₁ a₂) (ht : Conv t₁ t₂) :
    motiveFiber s P₁ a₁ t₁ = motiveFiber s P₁ a₂ t₂ := by
  funext x y; apply propext
  have hc := conv_app (conv_app (.refl P₁) ha) ht
  constructor
  · rintro ⟨R, hR, hxy⟩; exact ⟨R, semTy_of_conv hc hc hR, hxy⟩
  · rintro ⟨R, hR, hxy⟩; exact ⟨R, semTy_of_conv (.symm _ _ hc) (.symm _ _ hc) hR, hxy⟩

private theorem semTy_traceStepCaseTy {σ₀₁ σ₀₂ P₁ P₂ : Term ts Kf} {s₀ : ts.State}
    {s : UniverseSort}
    (hσ1 : Conv σ₀₁ (.stateConst s₀)) (hσ2 : Conv σ₀₂ (.stateConst s₀))
    (hP : ∀ {s₁ : ts.State} {a₁ a₂ t₁ t₂ : Term ts Kf},
      Conv a₁ (.stateConst s₁) → Conv a₂ (.stateConst s₁) →
      finTracePER s₀ s₁ t₁ t₂ →
      ∃ R, SemTy s (.app (.app P₁ a₁) t₁) (.app (.app P₂ a₂) t₂) R) :
    SemTy s (Term.traceStepCaseTy σ₀₁ P₁) (Term.traceStepCaseTy σ₀₂ P₂)
      (piPER statePER fun a₁ ↦
        piPER statePER fun a₂ ↦
          piPER (fun t₁ t₂ ↦ ∃ s₁, Conv a₁ (.stateConst s₁) ∧ finTracePER s₀ s₁ t₁ t₂) fun t ↦
            piPER eventPER fun e ↦
              piPER (fun p₁ p₂ ↦ ∃ s₁ ev s₂, Conv a₁ (.stateConst s₁) ∧ Conv e (.eventConst ev) ∧
                Conv a₂ (.stateConst s₂) ∧ stepPER s₁ ev s₂ p₁ p₂) fun p ↦
                piPER (motiveFiber s P₁ a₁ t) fun _ ↦
                  motiveFiber s P₁ a₂ (.step a₁ t e p)) := by
  have hP_fiber : ∀ {s₁ : ts.State} {a₁ a₂ t₁ t₂ : Term ts Kf},
      Conv a₁ (.stateConst s₁) → Conv a₂ (.stateConst s₁) →
      finTracePER s₀ s₁ t₁ t₂ →
      SemTy s (.app (.app P₁ a₁) t₁) (.app (.app P₂ a₂) t₂) (motiveFiber s P₁ a₁ t₁) := by
    intro s₁ a₁ a₂ t₁ t₂ ha1 ha2 ht
    rcases hP ha1 ha2 ht with ⟨R, hR⟩
    have heq : motiveFiber s P₁ a₁ t₁ = R := by
      funext x y; apply propext
      constructor
      · rintro ⟨R', hR', hxy⟩
        rw [semTy_functional hR' hR (.refl _)] at hxy; exact hxy
      · intro hxy; exact ⟨R, hR.refl_left, hxy⟩
    rwa [heq]
  have hState : SemTy (.uc 0) (.stateTy : Term ts Kf) .stateTy statePER :=
    semTy_iff_layer.mpr (.stateTy uc0_ne_prop (.refl _) (.refl _))
  have hEvent : SemTy (.uc 0) (.eventTy : Term ts Kf) .eventTy eventPER :=
    semTy_iff_layer.mpr (.eventTy uc0_ne_prop (.refl _) (.refl _))
  have hr := piRule_uc0_self s
  refine semTy_pi_of_piRule hr hState ?_ ?_
  · intro a₁ a₁' ⟨s₁, ha1, ha1'⟩
    rw [Term.subst0_traceStepCaseTy_body, Term.subst0_traceStepCaseTy_body]
    refine semTy_pi_of_piRule hr hState ?_ ?_
    · intro a₂ a₂' ⟨s₂, ha2, ha2'⟩
      rw [Term.subst0_stepCase1_body, Term.subst0_stepCase1_body]
      have hft_dom : (fun t₁ t₂ : Term ts Kf ↦
          ∃ s₁', Conv a₁ (.stateConst s₁') ∧ finTracePER s₀ s₁' t₁ t₂) = finTracePER s₀ s₁ := by
        funext t₁ t₂; apply propext
        constructor
        · rintro ⟨s₁', h1', hft⟩
          have hs := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h1') ha1)
          subst hs; exact hft
        · intro hft; exact ⟨s₁, ha1, hft⟩
      have hDomT : SemTy (.uc 0) (.finTraceTy σ₀₁ a₁) (.finTraceTy σ₀₂ a₁')
          (fun t₁ t₂ ↦ ∃ s₁', Conv a₁ (.stateConst s₁') ∧ finTracePER s₀ s₁' t₁ t₂) := by
        rw [hft_dom]
        exact semTy_iff_layer.mpr (.finTraceTy uc0_ne_prop
          (conv_finTraceTy hσ1 ha1) (conv_finTraceTy hσ2 ha1'))
      refine semTy_pi_of_piRule hr hDomT ?_ ?_
      · intro t₁ t₂ ⟨s₁', ha1_s, ht⟩
        have hs1eq := stateConst_conv_inj (.trans _ _ _ (.symm _ _ ha1_s) ha1)
        cases hs1eq
        rw [Term.subst0_stepCase2_body, Term.subst0_stepCase2_body]
        refine semTy_pi_of_piRule hr hEvent ?_ ?_
        · intro e₁ e₂ ⟨ev, he1, he2⟩
          rw [Term.subst0_stepCase3_body, Term.subst0_stepCase3_body]
          have hstep_dom : (fun p₁ p₂ : Term ts Kf ↦ ∃ s₁'' ev' s₂', Conv a₁ (.stateConst s₁'') ∧
              Conv e₁ (.eventConst ev') ∧ Conv a₂ (.stateConst s₂') ∧
              stepPER s₁'' ev' s₂' p₁ p₂) = stepPER s₁ ev s₂ := by
            funext p₁ p₂; apply propext
            constructor
            · rintro ⟨s₁'', ev', s₂', h1', he', h2', hp⟩
              have h1 := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h1') ha1)
              have hev := eventConst_conv_inj (.trans _ _ _ (.symm _ _ he') he1)
              have h2 := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h2') ha2)
              cases h1; cases hev; cases h2; exact hp
            · intro hp; exact ⟨s₁, ev, s₂, ha1, he1, ha2, hp⟩
          have hDomP : SemTy (.uc 0) (.stepTy a₁ e₁ a₂) (.stepTy a₁' e₂ a₂')
              (fun p₁ p₂ ↦ ∃ s₁' ev' s₂', Conv a₁ (.stateConst s₁') ∧ Conv e₁ (.eventConst ev') ∧
                Conv a₂ (.stateConst s₂') ∧ stepPER s₁' ev' s₂' p₁ p₂) := by
            rw [hstep_dom]
            exact semTy_iff_layer.mpr (.stepTy uc0_ne_prop
              (conv_stepTy ha1 he1 ha2) (conv_stepTy ha1' he2 ha2'))
          refine semTy_pi_of_piRule hr hDomP ?_ ?_
          · intro p₁ p₂ ⟨s₁', ev', s₂', h1', he', h2', ⟨π, hp1, hp2⟩⟩
            have h1 := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h1') ha1)
            have hev := eventConst_conv_inj (.trans _ _ _ (.symm _ _ he') he1)
            have h2 := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h2') ha2)
            cases h1; cases hev; cases h2
            rcases ht with ⟨τ, ht1, ht2⟩
            rw [Term.subst0_stepCase4_body, Term.subst0_stepCase4_body]
            apply semTy_iff_layer.mpr
            refine .pi (.refl _) (.refl _)
              (semTy_iff_layer.mp (hP_fiber ha1 ha1' ⟨τ, ht1, ht2⟩)) ?_ (fun _ _ _ ↦ rfl)
            intro ih1 ih2 _
            rw [Term.subst0_stepCase5_body, Term.subst0_stepCase5_body]
            exact semTy_iff_layer.mp (hP_fiber ha2 ha2'
              ⟨.step τ ev π, conv_step ha1 ht1 he1 hp1, conv_step ha1' ht2 he2 hp2⟩)
          · intro p₁ p₂ ⟨s₁', ev', s₂', h1', he', h2', ⟨π, hp1, hp2⟩⟩
            have hp12 : Conv p₁ p₂ := .trans _ _ _ hp1 (.symm _ _ hp2)
            rw [motiveFiber_conv (.refl a₂) (conv_step (.refl a₁) (.refl t₁) (.refl e₁) hp12)]
        · intro e₁ e₂ ⟨ev, he1, he2⟩
          have he12 : Conv e₁ e₂ := .trans _ _ _ he1 (.symm _ _ he2)
          congr 1
          · funext p₁ p₂; apply propext
            constructor
            · rintro ⟨s₁', ev', s₂', h1', he', h2', hp⟩
              have hev := eventConst_conv_inj (.trans _ _ _ (.symm _ _ he') he1)
              cases hev; exact ⟨s₁', ev, s₂', h1', he2, h2', hp⟩
            · rintro ⟨s₁', ev', s₂', h1', he', h2', hp⟩
              have hev := eventConst_conv_inj (.trans _ _ _ (.symm _ _ he') he2)
              cases hev; exact ⟨s₁', ev, s₂', h1', he1, h2', hp⟩
          · funext p
            rw [motiveFiber_conv (.refl a₂) (conv_step (.refl a₁) (.refl t₁) he12 (.refl p))]
      · intro t₁ t₂ ⟨s₁', ha1_s, ⟨τ, ht1, ht2⟩⟩
        have ht12 : Conv t₁ t₂ := .trans _ _ _ ht1 (.symm _ _ ht2)
        have hf1 := motiveFiber_conv (s := s) (P₁ := P₁) (.refl a₁) ht12
        have hf2 : ∀ e p, motiveFiber s P₁ a₂ (.step a₁ t₁ e p) =
            motiveFiber s P₁ a₂ (.step a₁ t₂ e p) := fun e p ↦
          motiveFiber_conv (.refl a₂) (conv_step (.refl a₁) ht12 (.refl e) (.refl p))
        simp only [hf1, hf2]
    · intro a₂ a₂' ⟨s₂, ha2, ha2'⟩
      have ha2eq : Conv a₂ a₂' := .trans _ _ _ ha2 (.symm _ _ ha2')
      have hdomEq : ∀ e : Term ts Kf,
          (fun p₁ p₂ : Term ts Kf ↦ ∃ s₁' ev' s₂', Conv a₁ (.stateConst s₁') ∧
            Conv e (.eventConst ev') ∧ Conv a₂ (.stateConst s₂') ∧ stepPER s₁' ev' s₂' p₁ p₂) =
          (fun p₁ p₂ : Term ts Kf ↦ ∃ s₁' ev' s₂', Conv a₁ (.stateConst s₁') ∧
            Conv e (.eventConst ev') ∧ Conv a₂' (.stateConst s₂') ∧ stepPER s₁' ev' s₂' p₁ p₂) := by
        intro _; funext p₁ p₂; apply propext
        constructor
        · rintro ⟨s₁', ev', s₂', h1', he', h2', hp⟩
          have h2 := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h2') ha2)
          cases h2; exact ⟨s₁', ev', s₂, h1', he', ha2', hp⟩
        · rintro ⟨s₁', ev', s₂', h1', he', h2', hp⟩
          have h2 := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h2') ha2')
          cases h2; exact ⟨s₁', ev', s₂, h1', he', ha2, hp⟩
      have hfibEq : ∀ t e p,
          motiveFiber s P₁ a₂ (.step a₁ t e p) = motiveFiber s P₁ a₂' (.step a₁ t e p) :=
        fun t e p ↦ motiveFiber_conv ha2eq (.refl _)
      simp only [hdomEq, hfibEq]
  · intro a₁ a₁' ⟨s₁, ha1, ha1'⟩
    have ha1eq : Conv a₁ a₁' := .trans _ _ _ ha1 (.symm _ _ ha1')
    have hdomT : (fun t₁ t₂ : Term ts Kf ↦
        ∃ s₁', Conv a₁ (.stateConst s₁') ∧ finTracePER s₀ s₁' t₁ t₂) =
        (fun t₁ t₂ : Term ts Kf ↦
        ∃ s₁', Conv a₁' (.stateConst s₁') ∧ finTracePER s₀ s₁' t₁ t₂) := by
      funext t₁ t₂; apply propext
      constructor
      · rintro ⟨s₁', h1', hft⟩
        have h1 := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h1') ha1)
        cases h1; exact ⟨s₁, ha1', hft⟩
      · rintro ⟨s₁', h1', hft⟩
        have h1 := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h1') ha1')
        cases h1; exact ⟨s₁, ha1, hft⟩
    have hdomP : ∀ a₂ e : Term ts Kf,
        (fun p₁ p₂ : Term ts Kf ↦ ∃ s₁' ev' s₂', Conv a₁ (.stateConst s₁') ∧
          Conv e (.eventConst ev') ∧ Conv a₂ (.stateConst s₂') ∧ stepPER s₁' ev' s₂' p₁ p₂) =
        (fun p₁ p₂ : Term ts Kf ↦ ∃ s₁' ev' s₂', Conv a₁' (.stateConst s₁') ∧
          Conv e (.eventConst ev') ∧ Conv a₂ (.stateConst s₂') ∧ stepPER s₁' ev' s₂' p₁ p₂) := by
      intro _ _; funext p₁ p₂; apply propext
      constructor
      · rintro ⟨s₁', ev', s₂', h1', he', h2', hp⟩
        have h1 := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h1') ha1)
        cases h1; exact ⟨s₁, ev', s₂', ha1', he', h2', hp⟩
      · rintro ⟨s₁', ev', s₂', h1', he', h2', hp⟩
        have h1 := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h1') ha1')
        cases h1; exact ⟨s₁, ev', s₂', ha1, he', h2', hp⟩
    have hfib1 : ∀ t, motiveFiber s P₁ a₁ t = motiveFiber s P₁ a₁' t :=
      fun t ↦ motiveFiber_conv ha1eq (.refl t)
    have hfib2 : ∀ a₂ t e p,
        motiveFiber s P₁ a₂ (.step a₁ t e p) = motiveFiber s P₁ a₂ (.step a₁' t e p) :=
      fun a₂ t e p ↦ motiveFiber_conv (.refl a₂) (conv_step ha1eq (.refl t) (.refl e) (.refl p))
    simp only [hdomT, hdomP, hfib1, hfib2]

private theorem conv_succ {n n' : Term ts Kf} (h : Conv n n') : Conv (.succ n) (.succ n') := by
  induction h with
  | rel _ _ hr => exact .rel _ _ (.succ hr)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private theorem conv_traceElim_56 {σ₀ P base sc σ₁ σ₁' τ τ' : Term ts Kf}
    (h5 : Conv σ₁ σ₁') (h6 : Conv τ τ') :
    Conv (.traceElim σ₀ P base sc σ₁ τ) (.traceElim σ₀ P base sc σ₁' τ') := by
  have ha : Conv (.traceElim σ₀ P base sc σ₁ τ) (.traceElim σ₀ P base sc σ₁' τ) := by
    induction h5 with
    | rel _ _ hr => exact .rel _ _ (.traceElim₅ hr)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  have hb : Conv (.traceElim σ₀ P base sc σ₁' τ) (.traceElim σ₀ P base sc σ₁' τ') := by
    clear ha
    induction h6 with
    | rel _ _ hr => exact .rel _ _ (.traceElim₆ hr)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  exact .trans _ _ _ ha hb

/-! ### Fundamental Soundness Theorem (`deriv_sound`) -/

/-- Fundamental logical-relations soundness lemma: every derivable DEKL 2.0 typing judgment
`Γ ⊢ t : A` maps related environments `EnvRel Γ γ₁ γ₂` to a valid semantic PER `R` for
`A[γ₁] ~ A[γ₂]` in which `t[γ₁]` and `t[γ₂]` are related. -/
theorem deriv_sound {Γ : Ctx ts Kf} {t A : Term ts Kf} (h : HasType Γ t A) :
    ∀ {γ₁ γ₂ : ℕ → Term ts Kf}, EnvRel Γ γ₁ γ₂ →
      ∃ (s : UniverseSort) (R : Term ts Kf → Term ts Kf → Prop),
        SemTy s (Term.subst γ₁ A) (Term.subst γ₂ A) R ∧
        R (Term.subst γ₁ t) (Term.subst γ₂ t) := by
  suffices hmain : ∀ {Γ : Ctx ts Kf} {J : Judgment ts Kf}, Deriv Γ J →
      match J with
      | .wf => True
      | .hasType t A =>
          ∀ {γ₁ γ₂ : ℕ → Term ts Kf}, EnvRel Γ γ₁ γ₂ →
            ∃ (s : UniverseSort) (R : Term ts Kf → Term ts Kf → Prop),
              SemTy s (Term.subst γ₁ A) (Term.subst γ₂ A) R ∧
              R (Term.subst γ₁ t) (Term.subst γ₂ t) from fun {_ _} hγ ↦ hmain h hγ
  intro Γ J hD
  induction hD with
  | ctxNil | ctxCons _ _ _ _ => trivial
  | var _ hlu _ => intro γ₁ γ₂ hγ; exact envRel_lookup hlu hγ
  | sort _ hax _ =>
      intro _ _ _
      exact ⟨_, univPER _, semTy_sort_next _,
        ⟨univPER _, semTy_iff_layer.mpr (.sort (sortMem_of_sortAxiom hax) (.refl _) (.refl _))⟩⟩
  | stateTy _ _ =>
      intro _ _ _
      exact ⟨_, univPER (.uc 0), semTy_sort_next (.uc 0),
        ⟨statePER, semTy_iff_layer.mpr (.stateTy uc0_ne_prop (.refl _) (.refl _))⟩⟩
  | eventTy _ _ =>
      intro _ _ _
      exact ⟨_, univPER (.uc 0), semTy_sort_next (.uc 0),
        ⟨eventPER, semTy_iff_layer.mpr (.eventTy uc0_ne_prop (.refl _) (.refl _))⟩⟩
  | natTy _ _ =>
      intro _ _ _
      exact ⟨_, univPER (.uc 0), semTy_sort_next (.uc 0),
        ⟨natPER, semTy_iff_layer.mpr (.natTy uc0_ne_prop (.refl _) (.refl _))⟩⟩
  | bot _ _ =>
      intro _ _ _
      exact ⟨_, univPER .prop, semTy_sort_next .prop,
        ⟨botPER, semTy_iff_layer.mpr (.bot prop_ne_uc (.refl _) (.refl _))⟩⟩
  | stepTy _ _ _ ih1 ih2 ih3 =>
      intro γ₁ γ₂ hγ
      rcases ih1 hγ with ⟨_, _, hR1, hv1⟩; rcases extract_state hR1 hv1 with ⟨σ₁, hσ1a, hσ1b⟩
      rcases ih2 hγ with ⟨_, _, hR2, hv2⟩; rcases extract_event hR2 hv2 with ⟨e, hea, heb⟩
      rcases ih3 hγ with ⟨_, _, hR3, hv3⟩; rcases extract_state hR3 hv3 with ⟨σ₂, hσ2a, hσ2b⟩
      exact ⟨_, univPER (.uc 0), semTy_sort_next (.uc 0),
        ⟨stepPER σ₁ e σ₂, semTy_iff_layer.mpr (.stepTy uc0_ne_prop
          (conv_stepTy hσ1a hea hσ2a) (conv_stepTy hσ1b heb hσ2b))⟩⟩
  | finTraceTy _ _ ih1 ih2 =>
      intro γ₁ γ₂ hγ
      rcases ih1 hγ with ⟨_, _, hR1, hv1⟩; rcases extract_state hR1 hv1 with ⟨σ₀, hσ0a, hσ0b⟩
      rcases ih2 hγ with ⟨_, _, hR2, hv2⟩; rcases extract_state hR2 hv2 with ⟨σ₁, hσ1a, hσ1b⟩
      exact ⟨_, univPER (.uc 0), semTy_sort_next (.uc 0),
        ⟨finTracePER σ₀ σ₁, semTy_iff_layer.mpr (.finTraceTy uc0_ne_prop
          (conv_finTraceTy hσ0a hσ1a) (conv_finTraceTy hσ0b hσ1b))⟩⟩
  | extTy _ _ _ _ _ ih0 ih1 ih2 iht1 iht2 =>
      intro γ₁ γ₂ hγ
      rcases ih0 hγ with ⟨_, _, hR0, hv0⟩; rcases extract_state hR0 hv0 with ⟨σ₀, _, hσ0b⟩
      rcases ih1 hγ with ⟨_, _, hR1, hv1⟩; rcases extract_state hR1 hv1 with ⟨σ₁, _, hσ1b⟩
      rcases ih2 hγ with ⟨_, _, hR2, hv2⟩; rcases extract_state hR2 hv2 with ⟨σ₂, _, hσ2b⟩
      rcases iht1 hγ with ⟨_, _, hRt1, hvt1⟩
      rcases extract_finTrace hRt1 hσ0b hσ1b hvt1 with ⟨τ₁, ht1a, ht1b⟩
      rcases iht2 hγ with ⟨_, _, hRt2, hvt2⟩
      rcases extract_finTrace hRt2 hσ0b hσ2b hvt2 with ⟨τ₂, ht2a, ht2b⟩
      exact ⟨_, univPER (.uc 0), semTy_sort_next (.uc 0),
        ⟨extPER ⟨σ₀, σ₁, τ₁⟩ ⟨σ₀, σ₂, τ₂⟩, semTy_iff_layer.mpr (.extTy uc0_ne_prop
          (conv_extTy ht1a ht2a) (conv_extTy ht1b ht2b))⟩⟩
  | knowTy _ _ _ ih0 ih1 iht =>
      intro γ₁ γ₂ hγ
      rcases ih0 hγ with ⟨_, _, hR0, hv0⟩; rcases extract_state hR0 hv0 with ⟨σ₀, _, hσ0b⟩
      rcases ih1 hγ with ⟨_, _, hR1, hv1⟩; rcases extract_state hR1 hv1 with ⟨σ₁, _, hσ1b⟩
      rcases iht hγ with ⟨_, _, hRt, hvt⟩
      rcases extract_finTrace hRt hσ0b hσ1b hvt with ⟨τ, hta, htb⟩
      exact ⟨_, univPER (.typeL 0), semTy_sort_next (.typeL 0),
        ⟨knowPER ⟨σ₀, σ₁, τ⟩, semTy_iff_layer.mpr (.knowTy typeL0_ne_uc typeL0_ne_prop
          (conv_knowTy hta) (conv_knowTy htb))⟩⟩
  | @pi Γ A B s₁ s₂ s₃ _ _ hr ihA ihB =>
      intro γ₁ γ₂ hγ
      rcases ihA hγ with ⟨_, _, hRs1, hA⟩
      rcases extract_semTy_of_sort hRs1 hA with ⟨RA, hRA⟩
      let RB : Term ts Kf → Term ts Kf → Term ts Kf → Prop := fun a x y ↦
        ∃ R, SemTy s₂ (Term.subst (Term.consSubst a γ₁) B)
          (Term.subst (Term.consSubst a γ₁) B) R ∧ R x y
      have hRB_valid : ∀ a₁ a₂, RA a₁ a₂ →
          SemTy s₂ (Term.subst0 (Term.subst (Term.liftSubst γ₁) B) a₁)
            (Term.subst0 (Term.subst (Term.liftSubst γ₂) B) a₂) (RB a₁) := by
        intro a₁ a₂ ha
        rw [Term.subst0_liftSubst, Term.subst0_liftSubst]
        rcases ihB (.cons (γ₁ := Term.consSubst a₁ γ₁) (γ₂ := Term.consSubst a₂ γ₂)
          hγ hRA ha) with ⟨_, _, hRs2, hB⟩
        rcases extract_semTy_of_sort hRs2 hB with ⟨R0, hR0⟩
        have hEq : RB a₁ = R0 := by
          funext x y; apply propext
          constructor
          · rintro ⟨R', hR', hxy⟩
            rw [semTy_functional hR' hR0 (.refl _)] at hxy; exact hxy
          · intro hxy; exact ⟨R0, hR0.refl_left, hxy⟩
        rwa [hEq]
      have hRB_eq : ∀ a₁ a₂, RA a₁ a₂ → RB a₁ = RB a₂ := by
        intro a₁ a₂ ha
        rcases ihB (.cons (γ₁ := Term.consSubst a₁ γ₁) (γ₂ := Term.consSubst a₂ γ₁)
          hγ.refl_left hRA.refl_left ha) with ⟨_, _, hRs2, hB⟩
        rcases extract_semTy_of_sort hRs2 hB with ⟨R0, hR0⟩
        funext x y; apply propext
        constructor
        · rintro ⟨R1, hR1, hxy⟩
          rw [semTy_functional hR1 hR0 (.refl _)] at hxy; exact ⟨R0, hR0.refl_right, hxy⟩
        · rintro ⟨R2, hR2, hxy⟩
          rw [semTy_functional hR2 hR0.symm (.refl _)] at hxy; exact ⟨R0, hR0.refl_left, hxy⟩
      exact ⟨_, univPER s₃, semTy_sort_next s₃,
        ⟨piPER RA RB, semTy_pi_of_piRule hr hRA hRB_valid hRB_eq⟩⟩
  | @lam Γ A B t s₁ s₂ s₃ _ _ hr _ ihA ihB iht =>
      intro γ₁ γ₂ hγ
      rcases ihA hγ with ⟨_, _, hRs1, hA⟩
      rcases extract_semTy_of_sort hRs1 hA with ⟨RA, hRA⟩
      let RB : Term ts Kf → Term ts Kf → Term ts Kf → Prop := fun a x y ↦
        ∃ R, SemTy s₂ (Term.subst (Term.consSubst a γ₁) B)
          (Term.subst (Term.consSubst a γ₁) B) R ∧ R x y
      have hRB_valid : ∀ a₁ a₂, RA a₁ a₂ →
          SemTy s₂ (Term.subst0 (Term.subst (Term.liftSubst γ₁) B) a₁)
            (Term.subst0 (Term.subst (Term.liftSubst γ₂) B) a₂) (RB a₁) := by
        intro a₁ a₂ ha
        rw [Term.subst0_liftSubst, Term.subst0_liftSubst]
        rcases ihB (.cons (γ₁ := Term.consSubst a₁ γ₁) (γ₂ := Term.consSubst a₂ γ₂)
          hγ hRA ha) with ⟨_, _, hRs2, hB⟩
        rcases extract_semTy_of_sort hRs2 hB with ⟨R0, hR0⟩
        have hEq : RB a₁ = R0 := by
          funext x y; apply propext
          constructor
          · rintro ⟨R', hR', hxy⟩
            rw [semTy_functional hR' hR0 (.refl _)] at hxy; exact hxy
          · intro hxy; exact ⟨R0, hR0.refl_left, hxy⟩
        rwa [hEq]
      have hRB_eq : ∀ a₁ a₂, RA a₁ a₂ → RB a₁ = RB a₂ := by
        intro a₁ a₂ ha
        rcases ihB (.cons (γ₁ := Term.consSubst a₁ γ₁) (γ₂ := Term.consSubst a₂ γ₁)
          hγ.refl_left hRA.refl_left ha) with ⟨_, _, hRs2, hB⟩
        rcases extract_semTy_of_sort hRs2 hB with ⟨R0, hR0⟩
        funext x y; apply propext
        constructor
        · rintro ⟨R1, hR1, hxy⟩
          rw [semTy_functional hR1 hR0 (.refl _)] at hxy; exact ⟨R0, hR0.refl_right, hxy⟩
        · rintro ⟨R2, hR2, hxy⟩
          rw [semTy_functional hR2 hR0.symm (.refl _)] at hxy; exact ⟨R0, hR0.refl_left, hxy⟩
      refine ⟨s₃, piPER RA RB, semTy_pi_of_piRule hr hRA hRB_valid hRB_eq, ?_⟩
      intro a₁ a₂ ha
      rcases iht (.cons (γ₁ := Term.consSubst a₁ γ₁) (γ₂ := Term.consSubst a₂ γ₂)
        hγ hRA ha) with ⟨_, R', hR', htv⟩
      have hB1 := hRB_valid a₁ a₂ ha
      rw [Term.subst0_liftSubst, Term.subst0_liftSubst] at hB1
      have hReq := semTy_functional hR' hB1.symm (.refl _)
      subst hReq
      have hc1 : Conv (.app (.lam (Term.subst γ₁ A) (Term.subst (Term.liftSubst γ₁) t)) a₁)
          (Term.subst (Term.consSubst a₁ γ₁) t) := by
        rw [← Term.subst0_liftSubst]; exact .rel _ _ (.beta _ _ _)
      have hc2 : Conv (.app (.lam (Term.subst γ₂ A) (Term.subst (Term.liftSubst γ₂) t)) a₂)
          (Term.subst (Term.consSubst a₂ γ₂) t) := by
        rw [← Term.subst0_liftSubst]; exact .rel _ _ (.beta _ _ _)
      exact hB1.isConvPER.conv_left (.symm _ _ hc1) (hB1.isConvPER.conv_right (.symm _ _ hc2) htv)
  | app _ _ ihf iha =>
      intro γ₁ γ₂ hγ
      rcases ihf hγ with ⟨sf, Rf, hRf, hfv⟩
      rcases semTy_pi_inv hRf with ⟨_, RA, RB, rfl, hRA, hRB, _⟩
      rcases iha hγ with ⟨_, RA', hRA', hav⟩
      have hReq := semTy_functional hRA' hRA.symm (.refl _)
      subst hReq
      refine ⟨sf, RB (Term.subst γ₁ _), ?_, hfv _ _ hav⟩
      simpa only [Term.subst_subst0] using hRB _ _ hav
  | stateConst σ _ _ =>
      intro _ _ _
      exact ⟨.uc 0, statePER,
        semTy_iff_layer.mpr (.stateTy uc0_ne_prop (.refl _) (.refl _)),
        ⟨σ, .refl _, .refl _⟩⟩
  | eventConst e _ _ =>
      intro _ _ _
      exact ⟨.uc 0, eventPER,
        semTy_iff_layer.mpr (.eventTy uc0_ne_prop (.refl _) (.refl _)),
        ⟨e, .refl _, .refl _⟩⟩
  | stepConst π _ _ =>
      intro _ _ _
      exact ⟨.uc 0, stepPER _ _ _,
        semTy_iff_layer.mpr (.stepTy uc0_ne_prop (.refl _) (.refl _)),
        ⟨π, .refl _, .refl _⟩⟩
  | zero _ _ =>
      intro _ _ _
      exact ⟨.uc 0, natPER,
        semTy_iff_layer.mpr (.natTy uc0_ne_prop (.refl _) (.refl _)),
        ⟨0, .refl _, .refl _⟩⟩
  | succ _ ihn =>
      intro γ₁ γ₂ hγ
      rcases ihn hγ with ⟨_, _, hR, hv⟩; rcases extract_nat hR hv with ⟨n, hn1, hn2⟩
      exact ⟨.uc 0, natPER,
        semTy_iff_layer.mpr (.natTy uc0_ne_prop (.refl _) (.refl _)),
        ⟨n + 1, conv_succ hn1, conv_succ hn2⟩⟩
  | nil _ ihσ =>
      intro γ₁ γ₂ hγ
      rcases ihσ hγ with ⟨_, _, hR, hv⟩; rcases extract_state hR hv with ⟨σ, hσ1, hσ2⟩
      exact ⟨.uc 0, finTracePER σ σ,
        semTy_iff_layer.mpr (.finTraceTy uc0_ne_prop
          (conv_finTraceTy hσ1 hσ1) (conv_finTraceTy hσ2 hσ2)),
        ⟨.nil, conv_nil hσ1, conv_nil hσ2⟩⟩
  | step _ _ _ _ _ _ ih0 ih1 ih2 ihτ ihe ihπ =>
      intro γ₁ γ₂ hγ
      rcases ih0 hγ with ⟨_, _, hR0, hv0⟩; rcases extract_state hR0 hv0 with ⟨σ₀, hσ0a, hσ0b⟩
      rcases ih1 hγ with ⟨_, _, hR1, hv1⟩; rcases extract_state hR1 hv1 with ⟨σ₁, hσ1a, hσ1b⟩
      rcases ih2 hγ with ⟨_, _, hR2, hv2⟩; rcases extract_state hR2 hv2 with ⟨σ₂, hσ2a, hσ2b⟩
      rcases ihτ hγ with ⟨_, _, hRτ, hvτ⟩
      rcases extract_finTrace hRτ hσ0b hσ1b hvτ with ⟨τ, hτa, hτb⟩
      rcases ihe hγ with ⟨_, _, hRe, hve⟩; rcases extract_event hRe hve with ⟨e, hea, heb⟩
      rcases ihπ hγ with ⟨_, _, hRπ, hvπ⟩
      rcases extract_step hRπ hσ1b heb hσ2b hvπ with ⟨π, hπa, hπb⟩
      exact ⟨.uc 0, finTracePER σ₀ σ₂,
        semTy_iff_layer.mpr (.finTraceTy uc0_ne_prop
          (conv_finTraceTy hσ0a hσ2a) (conv_finTraceTy hσ0b hσ2b)),
        ⟨.step τ e π, conv_step hσ1a hτa hea hπa, conv_step hσ1b hτb heb hπb⟩⟩
  | @traceElim Γ σ₀ σ₁ P base sc τ s _ _ _ _ _ _ ih0 ih1 ihP ihbase ihsc ihτ =>
      intro γ₁ γ₂ hγ
      rcases ih0 hγ with ⟨_, _, hR0, hv0⟩; rcases extract_state hR0 hv0 with ⟨s₀, hs0a, hs0b⟩
      rcases ih1 hγ with ⟨_, _, hR1, hv1⟩; rcases extract_state hR1 hv1 with ⟨s₁, hs1a, hs1b⟩
      rcases ihP hγ with ⟨_, _, hRP, hvP⟩
      rw [Term.subst_traceMotiveTy, Term.subst_traceMotiveTy] at hRP
      rw [semTy_functional hRP (semTy_traceMotiveTy s hs0a hs0b).symm (.refl _)] at hvP
      have hPvalid : ∀ {s' : ts.State} {a₁ a₂ t₁ t₂ : Term ts Kf},
          Conv a₁ (.stateConst s') → Conv a₂ (.stateConst s') →
          finTracePER s₀ s' t₁ t₂ →
          ∃ R, SemTy s (.app (.app (Term.subst γ₁ P) a₁) t₁)
            (.app (.app (Term.subst γ₂ P) a₂) t₂) R :=
        fun ha1 ha2 ht ↦ hvP _ _ ⟨_, ha1, ha2⟩ _ _ ⟨_, ha1, ht⟩
      rcases ihbase hγ with ⟨_, Rbase, hRbase, hvbase⟩
      rcases ihsc hγ with ⟨_, _, hRsc, hvsc⟩
      rw [Term.subst_traceStepCaseTy, Term.subst_traceStepCaseTy] at hRsc
      rw [semTy_functional hRsc (semTy_traceStepCaseTy hs0a hs0b hPvalid).symm (.refl _)] at hvsc
      rcases ihτ hγ with ⟨_, _, hRτ, hvτ⟩
      rcases extract_finTrace hRτ hs0b hs1b hvτ with ⟨t_sem, ht_a, ht_b⟩
      have hInd : ∀ {s' : ts.State} (tr : FinTrace ts s₀ s') {a₁ a₂ t₁ t₂ : Term ts Kf},
          Conv a₁ (.stateConst s') → Conv a₂ (.stateConst s') →
          Conv t₁ (Term.quoteTrace tr) → Conv t₂ (Term.quoteTrace tr) →
          ∃ R, SemTy s (.app (.app (Term.subst γ₁ P) a₁) t₁)
            (.app (.app (Term.subst γ₂ P) a₂) t₂) R ∧
            R (.traceElim (Term.subst γ₁ σ₀) (Term.subst γ₁ P) (Term.subst γ₁ base)
                (Term.subst γ₁ sc) a₁ t₁)
              (.traceElim (Term.subst γ₂ σ₀) (Term.subst γ₂ P) (Term.subst γ₂ base)
                (Term.subst γ₂ sc) a₂ t₂) := by
        intro s' tr
        induction tr with
        | nil =>
            intro a₁ a₂ t₁ t₂ ha1 ha2 ht1 ht2
            rcases hPvalid ha1 ha2 ⟨.nil, ht1, ht2⟩ with ⟨R, hR⟩
            have hconvB1 : Conv (.app (.app (Term.subst γ₁ P) (Term.subst γ₁ σ₀))
                (.nil (Term.subst γ₁ σ₀))) (.app (.app (Term.subst γ₁ P) a₁) t₁) :=
              conv_app (conv_app (.refl _) (.trans _ _ _ hs0a (.symm _ _ ha1)))
                (.trans _ _ _ (conv_nil hs0a) (.symm _ _ ht1))
            have hEq := semTy_functional hRbase.refl_left hR hconvB1
            subst hEq
            have hred1 : Conv (.traceElim (Term.subst γ₁ σ₀) (Term.subst γ₁ P)
                (Term.subst γ₁ base) (Term.subst γ₁ sc) a₁ t₁) (Term.subst γ₁ base) :=
              .trans _ _ _ (conv_traceElim_56 (.refl _) ht1)
                (.rel _ _ (.traceElim_nil _ _ _ _ _ _))
            have hred2 : Conv (.traceElim (Term.subst γ₂ σ₀) (Term.subst γ₂ P)
                (Term.subst γ₂ base) (Term.subst γ₂ sc) a₂ t₂) (Term.subst γ₂ base) :=
              .trans _ _ _ (conv_traceElim_56 (.refl _) ht2)
                (.rel _ _ (.traceElim_nil _ _ _ _ _ _))
            exact ⟨Rbase, hR, hR.isConvPER.conv_left (.symm _ _ hred1)
              (hR.isConvPER.conv_right (.symm _ _ hred2) hvbase)⟩
        | @step sm sd tr' ev π ih_tr =>
            intro a₁ a₂ t₁ t₂ ha1 ha2 ht1 ht2
            rcases ih_tr (.refl (Term.stateConst sm)) (.refl (Term.stateConst sm))
              (.refl (Term.quoteTrace tr')) (.refl (Term.quoteTrace tr')) with ⟨Rm, hRm, hv_rec⟩
            have hRm_eq : motiveFiber s (Term.subst γ₁ P) (.stateConst sm) (Term.quoteTrace tr') =
                Rm := by
              funext x y; apply propext
              constructor
              · rintro ⟨R', hR', hxy⟩
                rw [semTy_functional hR' hRm (.refl _)] at hxy; exact hxy
              · intro hxy; exact ⟨Rm, hRm.refl_left, hxy⟩
            have hv_rec' : motiveFiber s (Term.subst γ₁ P) (.stateConst sm) (Term.quoteTrace tr')
                (.traceElim (Term.subst γ₁ σ₀) (Term.subst γ₁ P) (Term.subst γ₁ base)
                  (Term.subst γ₁ sc) (.stateConst sm) (Term.quoteTrace tr'))
                (.traceElim (Term.subst γ₂ σ₀) (Term.subst γ₂ P) (Term.subst γ₂ base)
                  (Term.subst γ₂ sc) (.stateConst sm) (Term.quoteTrace tr')) := by
              rwa [hRm_eq]
            rcases hvsc (.stateConst sm) (.stateConst sm) ⟨sm, .refl _, .refl _⟩
              (.stateConst sd) (.stateConst sd) ⟨sd, .refl _, .refl _⟩
              (Term.quoteTrace tr') (Term.quoteTrace tr') ⟨sm, .refl _, ⟨tr', .refl _, .refl _⟩⟩
              (.eventConst ev) (.eventConst ev) ⟨ev, .refl _, .refl _⟩
              (.stepConst π) (.stepConst π)
              ⟨sm, ev, sd, .refl _, .refl _, .refl _, ⟨π, .refl _, .refl _⟩⟩
              _ _ hv_rec' with ⟨Rd, hRd, hv_app6⟩
            have hc1 : Conv (.app (.app (Term.subst γ₁ P) (.stateConst sd))
                (Term.quoteTrace (.step tr' ev π))) (.app (.app (Term.subst γ₁ P) a₁) t₁) :=
              conv_app (conv_app (.refl _) (.symm _ _ ha1)) (.symm _ _ ht1)
            have hc2 : Conv (.app (.app (Term.subst γ₂ P) (.stateConst sd))
                (Term.quoteTrace (.step tr' ev π))) (.app (.app (Term.subst γ₂ P) a₂) t₂) :=
              conv_app (conv_app (.refl _) (.symm _ _ ha2)) (.symm _ _ ht2)
            rcases hPvalid (.refl (Term.stateConst sd)) (.refl (Term.stateConst sd))
              ⟨.step tr' ev π, .refl _, .refl _⟩ with ⟨Rd', hRd'⟩
            have hRdeq := semTy_functional hRd hRd' (.refl _)
            subst hRdeq
            have hRd_tgt := semTy_of_conv hc1 hc2 hRd'
            have hred1 : Conv (.traceElim (Term.subst γ₁ σ₀) (Term.subst γ₁ P)
                (Term.subst γ₁ base) (Term.subst γ₁ sc) a₁ t₁)
                (Term.app6 (Term.subst γ₁ sc) (.stateConst sm) (.stateConst sd)
                  (Term.quoteTrace tr') (.eventConst ev) (.stepConst π)
                  (.traceElim (Term.subst γ₁ σ₀) (Term.subst γ₁ P) (Term.subst γ₁ base)
                    (Term.subst γ₁ sc) (.stateConst sm) (Term.quoteTrace tr'))) :=
              .trans _ _ _ (conv_traceElim_56 ha1 ht1)
                (.rel _ _ (.traceElim_step _ _ _ _ _ _ _ _ _))
            have hred2 : Conv (.traceElim (Term.subst γ₂ σ₀) (Term.subst γ₂ P)
                (Term.subst γ₂ base) (Term.subst γ₂ sc) a₂ t₂)
                (Term.app6 (Term.subst γ₂ sc) (.stateConst sm) (.stateConst sd)
                  (Term.quoteTrace tr') (.eventConst ev) (.stepConst π)
                  (.traceElim (Term.subst γ₂ σ₀) (Term.subst γ₂ P) (Term.subst γ₂ base)
                    (Term.subst γ₂ sc) (.stateConst sm) (Term.quoteTrace tr'))) :=
              .trans _ _ _ (conv_traceElim_56 ha2 ht2)
                (.rel _ _ (.traceElim_step _ _ _ _ _ _ _ _ _))
            exact ⟨Rd, hRd_tgt, hRd_tgt.isConvPER.conv_left (.symm _ _ hred1)
              (hRd_tgt.isConvPER.conv_right (.symm _ _ hred2) hv_app6)⟩
      rcases hInd t_sem hs1a hs1b ht_a ht_b with ⟨R, hR, hv⟩
      exact ⟨s, R, hR, hv⟩
  | idExt _ _ _ ih0 ih1 ihτ =>
      intro γ₁ γ₂ hγ
      rcases ih0 hγ with ⟨_, _, hR0, hv0⟩; rcases extract_state hR0 hv0 with ⟨σ₀, _, hσ0b⟩
      rcases ih1 hγ with ⟨_, _, hR1, hv1⟩; rcases extract_state hR1 hv1 with ⟨σ₁, _, hσ1b⟩
      rcases ihτ hγ with ⟨_, _, hRτ, hvτ⟩
      rcases extract_finTrace hRτ hσ0b hσ1b hvτ with ⟨τ, hτa, hτb⟩
      let obj : FiniteTraceCat ts := ⟨σ₀, σ₁, τ⟩
      exact ⟨.uc 0, extPER obj obj,
        semTy_iff_layer.mpr (.extTy uc0_ne_prop (conv_extTy hτa hτa) (conv_extTy hτb hτb)),
        ⟨𝟙 obj, ⟨1, .id .refl hτa⟩, ⟨1, .id .refl hτb⟩⟩⟩
  | stepExt _ _ _ _ _ _ ih0 ih1 ih2 ihτ ihe ihπ =>
      intro γ₁ γ₂ hγ
      rcases ih0 hγ with ⟨_, _, hR0, hv0⟩; rcases extract_state hR0 hv0 with ⟨σ₀, _, hσ0b⟩
      rcases ih1 hγ with ⟨_, _, hR1, hv1⟩; rcases extract_state hR1 hv1 with ⟨σ₁, hσ1a, hσ1b⟩
      rcases ih2 hγ with ⟨_, _, hR2, hv2⟩; rcases extract_state hR2 hv2 with ⟨σ₂, _, hσ2b⟩
      rcases ihτ hγ with ⟨_, _, hRτ, hvτ⟩
      rcases extract_finTrace hRτ hσ0b hσ1b hvτ with ⟨τ, hτa, hτb⟩
      rcases ihe hγ with ⟨_, _, hRe, hve⟩; rcases extract_event hRe hve with ⟨e, hea, heb⟩
      rcases ihπ hγ with ⟨_, _, hRπ, hvπ⟩
      rcases extract_step hRπ hσ1b heb hσ2b hvπ with ⟨π, hπa, hπb⟩
      let obj₁ : FiniteTraceCat ts := ⟨σ₀, σ₁, τ⟩
      let obj₂ : FiniteTraceCat ts := ⟨σ₀, σ₂, .step τ e π⟩
      exact ⟨.uc 0, extPER obj₁ obj₂,
        semTy_iff_layer.mpr (.extTy uc0_ne_prop
          (conv_extTy hτa (conv_step hσ1a hτa hea hπa))
          (conv_extTy hτb (conv_step hσ1b hτb heb hπb))),
        ⟨TraceExtension.ofStep obj₁ e π,
          ⟨1, .step .refl hσ1a hτa hea hπa⟩, ⟨1, .step .refl hσ1b hτb heb hπb⟩⟩⟩
  | compExt _ _ _ _ _ _ _ _ _ ih0 ih1 ih2 ih3 ihτ1 ihτ2 ihτ3 ihε1 ihε2 =>
      intro γ₁ γ₂ hγ
      rcases ih0 hγ with ⟨_, _, hR0, hv0⟩; rcases extract_state hR0 hv0 with ⟨σ₀, _, hσ0b⟩
      rcases ih1 hγ with ⟨_, _, hR1, hv1⟩; rcases extract_state hR1 hv1 with ⟨σ₁, _, hσ1b⟩
      rcases ih2 hγ with ⟨_, _, hR2, hv2⟩; rcases extract_state hR2 hv2 with ⟨σ₂, _, hσ2b⟩
      rcases ih3 hγ with ⟨_, _, hR3, hv3⟩; rcases extract_state hR3 hv3 with ⟨σ₃, _, hσ3b⟩
      rcases ihτ1 hγ with ⟨_, _, hRτ1, hvτ1⟩
      rcases extract_finTrace hRτ1 hσ0b hσ1b hvτ1 with ⟨τ₁, hτ1a, hτ1b⟩
      rcases ihτ2 hγ with ⟨_, _, hRτ2, hvτ2⟩
      rcases extract_finTrace hRτ2 hσ0b hσ2b hvτ2 with ⟨τ₂, _, hτ2b⟩
      rcases ihτ3 hγ with ⟨_, _, hRτ3, hvτ3⟩
      rcases extract_finTrace hRτ3 hσ0b hσ3b hvτ3 with ⟨τ₃, hτ3a, hτ3b⟩
      let obj₁ : FiniteTraceCat ts := ⟨σ₀, σ₁, τ₁⟩
      let obj₂ : FiniteTraceCat ts := ⟨σ₀, σ₂, τ₂⟩
      let obj₃ : FiniteTraceCat ts := ⟨σ₀, σ₃, τ₃⟩
      rcases ihε1 hγ with ⟨_, _, hRε1, hvε1⟩
      rcases extract_ext (o₁ := obj₁) (o₂ := obj₂) hRε1 hτ1b hτ2b hvε1 with
        ⟨ε₁, ⟨s₁, hε1a⟩, ⟨s₁', hε1b⟩⟩
      rcases ihε2 hγ with ⟨_, _, hRε2, hvε2⟩
      rcases extract_ext (o₁ := obj₂) (o₂ := obj₃) hRε2 hτ2b hτ3b hvε2 with
        ⟨ε₂, ⟨s₂, hε2a⟩, ⟨s₂', hε2b⟩⟩
      exact ⟨.uc 0, extPER obj₁ obj₃,
        semTy_iff_layer.mpr (.extTy uc0_ne_prop
          (conv_extTy hτ1a hτ3a) (conv_extTy hτ1b hτ3b)),
        ⟨ε₁ ≫ ε₂, ⟨2 + s₁ + s₂, .comp .refl hε1a hε2a⟩,
          ⟨2 + s₁' + s₂', .comp .refl hε1b hε2b⟩⟩⟩
  | knowConst k _ _ =>
      intro _ _ _
      simp only [Term.subst_knowConst, Term.subst_knowTy, Term.subst_quoteTrace]
      exact ⟨.typeL 0, knowPER _,
        semTy_iff_layer.mpr (.knowTy typeL0_ne_uc typeL0_ne_prop (.refl _) (.refl _)),
        ⟨k, ⟨0, .const k .refl⟩, ⟨0, .const k .refl⟩⟩⟩
  | restrict _ _ _ _ _ _ _ ih0 ih1 ih2 ihτ1 ihτ2 ihε ihk =>
      intro γ₁ γ₂ hγ
      rcases ih0 hγ with ⟨_, _, hR0, hv0⟩; rcases extract_state hR0 hv0 with ⟨σ₀, _, hσ0b⟩
      rcases ih1 hγ with ⟨_, _, hR1, hv1⟩; rcases extract_state hR1 hv1 with ⟨σ₁, _, hσ1b⟩
      rcases ih2 hγ with ⟨_, _, hR2, hv2⟩; rcases extract_state hR2 hv2 with ⟨σ₂, _, hσ2b⟩
      rcases ihτ1 hγ with ⟨_, _, hRτ1, hvτ1⟩
      rcases extract_finTrace hRτ1 hσ0b hσ1b hvτ1 with ⟨τ₁, hτ1a, hτ1b⟩
      rcases ihτ2 hγ with ⟨_, _, hRτ2, hvτ2⟩
      rcases extract_finTrace hRτ2 hσ0b hσ2b hvτ2 with ⟨τ₂, _, hτ2b⟩
      let obj₁ : FiniteTraceCat ts := ⟨σ₀, σ₁, τ₁⟩
      let obj₂ : FiniteTraceCat ts := ⟨σ₀, σ₂, τ₂⟩
      rcases ihε hγ with ⟨_, _, hRε, hvε⟩
      rcases extract_ext (o₁ := obj₁) (o₂ := obj₂) hRε hτ1b hτ2b hvε with
        ⟨ε, ⟨s₁, hεa⟩, ⟨s₂, hεb⟩⟩
      rcases ihk hγ with ⟨_, _, hRk, hvk⟩
      rcases extract_know (o := obj₂) hRk hτ2b hvk with ⟨k, ⟨m₁, hka⟩, ⟨m₂, hkb⟩⟩
      exact ⟨.typeL 0, knowPER obj₁,
        semTy_iff_layer.mpr (.knowTy typeL0_ne_uc typeL0_ne_prop
          (conv_knowTy hτ1a) (conv_knowTy hτ1b)),
        ⟨restrict Kf ε k, ⟨1 + s₁ + m₁, .restrict .refl hεa hka⟩,
          ⟨1 + s₂ + m₂, .restrict .refl hεb hkb⟩⟩⟩
  | conv _ _ hc iht ihB =>
      intro γ₁ γ₂ hγ
      rcases iht hγ with ⟨_, R₁, hR₁, htv⟩
      rcases ihB hγ with ⟨_, _, hRs, hB⟩
      rcases extract_semTy_of_sort hRs hB with ⟨R₂, hR₂⟩
      have hReq := semTy_functional hR₁.refl_left hR₂ (conv_subst (fun _ ↦ .refl _) hc)
      subst hReq
      exact ⟨_, R₁, hR₂, htv⟩

/-! ### Consistency (Theorem 7.2) -/

/-- **Theorem 7.2 (Consistency, `thm:consistency`)**:
There is no closed DEKL 2.0 derivation `⊢ t : ⊥`. -/
theorem consistency : ¬ ∃ t : Term ts Kf, HasType [] t .bot := by
  rintro ⟨t, ht⟩
  rcases deriv_sound ht (.nil Term.idSubst Term.idSubst) with ⟨_, _, hR, htv⟩
  have hBot : SemTy (ts := ts) (Kf := Kf) .prop .bot .bot botPER :=
    semTy_iff_layer.mpr (.bot prop_ne_uc (.refl _) (.refl _))
  rw [semTy_functional hR hBot (.refl _)] at htv
  rcases htv with ⟨e, _⟩
  exact e.elim

/-! ### Trace Adequacy (Lemmas 6.2, 6.3, B.3 and Theorem 6.4) -/

/-- **Lemma 6.2 (Adequacy, soundness direction, `lem:adequacy-sound`)**:
For any closed derivable term `t : FinTrace(σ₀, σₙ)`, there is a unique morphism
`m : ⟨σ₀⟩ ⟶ ⟨σₙ⟩` in the free trace category `FreeTraceCat ts` such that `t ≡ quoteTrace m`. -/
theorem adequacy_sound {σ₀ σₙ : ts.State} {t : Term ts Kf}
    (h : HasType [] t (.finTraceTy (.stateConst σ₀) (.stateConst σₙ))) :
    ∃! m : (⟨σ₀⟩ : FreeTraceCat ts) ⟶ ⟨σₙ⟩, Conv t (Term.quoteTrace m) := by
  rcases deriv_sound h (.nil Term.idSubst Term.idSubst) with ⟨_, _, hR, htv⟩
  simp only [Term.subst_id] at hR htv
  rcases extract_finTrace hR (.refl _) (.refl _) htv with ⟨τ, hτ, _⟩
  refine ⟨τ, hτ, fun m hm ↦ ?_⟩
  exact quoteTrace_conv_inj (.trans _ _ _ (.symm _ _ hm) hτ)

/-- Semantic interpretation `⟦t⟧ : ⟨σ₀⟩ ⟶ ⟨σₙ⟩` of a closed finite-trace term in the
free trace category `FreeTraceCat ts`. -/
noncomputable def interpTrace {σ₀ σₙ : ts.State} {t : Term ts Kf}
    (h : HasType [] t (.finTraceTy (.stateConst σ₀) (.stateConst σₙ))) :
    (⟨σ₀⟩ : FreeTraceCat ts) ⟶ ⟨σₙ⟩ :=
  Classical.choose (adequacy_sound h)

/-- Specification of `interpTrace`: `t` is convertible to `Term.quoteTrace (interpTrace h)`. -/
theorem interpTrace_spec {σ₀ σₙ : ts.State} {t : Term ts Kf}
    (h : HasType [] t (.finTraceTy (.stateConst σ₀) (.stateConst σₙ))) :
    Conv t (Term.quoteTrace (interpTrace h)) :=
  (Classical.choose_spec (adequacy_sound h)).1

/-- Uniqueness of `interpTrace`: any morphism whose quoted term converts to `t` equals
`interpTrace h`. -/
theorem interpTrace_unique {σ₀ σₙ : ts.State} {t : Term ts Kf}
    (h : HasType [] t (.finTraceTy (.stateConst σ₀) (.stateConst σₙ)))
    {m : (⟨σ₀⟩ : FreeTraceCat ts) ⟶ ⟨σₙ⟩} (hm : Conv t (Term.quoteTrace m)) :
    interpTrace h = m :=
  ((Classical.choose_spec (adequacy_sound h)).2 m hm).symm

/-- Convertible closed finite-trace terms have the exact same interpretation in
`FreeTraceCat ts`. -/
theorem interpTrace_eq_of_conv {σ₀ σₙ : ts.State} {t₁ t₂ : Term ts Kf}
    (h₁ : HasType [] t₁ (.finTraceTy (.stateConst σ₀) (.stateConst σₙ)))
    (h₂ : HasType [] t₂ (.finTraceTy (.stateConst σ₀) (.stateConst σₙ)))
    (hc : Conv t₁ t₂) : interpTrace h₁ = interpTrace h₂ :=
  interpTrace_unique h₁ (.trans _ _ _ hc (interpTrace_spec h₂))

/-- Interpreting a canonically quoted trace recovers the morphism itself. -/
theorem interpTrace_quoteTrace {σ₀ σₙ : ts.State} (m : (⟨σ₀⟩ : FreeTraceCat ts) ⟶ ⟨σₙ⟩) :
    interpTrace (hasType_quoteTrace (Kf := Kf) .ctxNil m) = m :=
  interpTrace_unique _ (.refl _)

/-- **Lemma B.3 (Trace constructor adequacy, `lem:trace-constructor-adequacy`)**:
1. `interpTrace` sends `nil(σ)` to the identity morphism `𝟙 ⟨σ⟩` in `FreeTraceCat ts`.
2. `interpTrace` sends `step(τ, e, π)` to the composition `⟦τ⟧ ≫ FinTrace.single e π` in
   `FreeTraceCat ts`. -/
theorem trace_constructor_adequacy :
    (∀ σ : ts.State,
      interpTrace (.nil (.stateConst (Kf := Kf) σ .ctxNil)) = 𝟙 (⟨σ⟩ : FreeTraceCat ts)) ∧
    (∀ {σ₀ σ₁ σ₂ : ts.State} {t : Term ts Kf} (e : ts.Event) (π : ts.Step σ₁ e σ₂)
      (hτ : HasType [] t (.finTraceTy (.stateConst σ₀) (.stateConst σ₁))),
      interpTrace (.step (.stateConst σ₀ .ctxNil) (.stateConst σ₁ .ctxNil)
        (.stateConst σ₂ .ctxNil) hτ (.eventConst e .ctxNil) (.stepConst π .ctxNil)) =
        interpTrace hτ ≫ FinTrace.single e π) := by
  constructor
  · intro σ; exact interpTrace_unique _ (.refl _)
  · intro σ₀ σ₁ σ₂ t e π hτ
    have hcomp : interpTrace hτ ≫ FinTrace.single e π = FinTrace.step (interpTrace hτ) e π := rfl
    rw [hcomp]
    exact interpTrace_unique _ (conv_step (.refl _) (interpTrace_spec hτ) (.refl _) (.refl _))

/-- **Lemma 6.3 (Adequacy, completeness direction, `lem:adequacy-complete`)**:
For every morphism `m : ⟨σ₀⟩ ⟶ ⟨σₙ⟩` in the free trace category, there exists a closed
derivable term `t : FinTrace(σ₀, σₙ)` whose interpretation equals `m`. -/
theorem adequacy_complete {σ₀ σₙ : ts.State} (m : (⟨σ₀⟩ : FreeTraceCat ts) ⟶ ⟨σₙ⟩) :
    ∃ (t : Term ts Kf) (h : HasType [] t (.finTraceTy (.stateConst σ₀) (.stateConst σₙ))),
      interpTrace h = m :=
  ⟨Term.quoteTrace m, hasType_quoteTrace .ctxNil m, interpTrace_quoteTrace m⟩

/-- Setoid of closed well-typed finite-trace terms modulo definitional equality (`Conv`). -/
def closedFinTraceSetoid (ts : TransitionSystem.{u}) (Kf : KnowledgePresheaf.{u, u} ts)
    (σ₀ σₙ : ts.State) :
    Setoid { t : Term ts Kf // HasType [] t (.finTraceTy (.stateConst σ₀) (.stateConst σₙ)) } where
  r x y := Conv x.1 y.1
  iseqv := ⟨fun _ ↦ .refl _, fun h ↦ .symm _ _ h, fun h1 h2 ↦ .trans _ _ _ h1 h2⟩

/-- Closed syntactic finite-trace terms between `σ₀` and `σₙ` modulo definitional equality. -/
def ClosedFinTraceQuot (ts : TransitionSystem.{u}) (Kf : KnowledgePresheaf.{u, u} ts)
    (σ₀ σₙ : ts.State) : Type u :=
  Quotient (closedFinTraceSetoid ts Kf σ₀ σₙ)

/-- **Theorem 6.4 (Trace Adequacy, `thm:adequacy`)**:
Explicit bijection between closed syntactic finite-trace witnesses `⊢ t : FinTrace(σ₀, σₙ)`
modulo definitional equality (`Conv`) and semantic morphisms `⟨σ₀⟩ ⟶ ⟨σₙ⟩` in the free trace
category `FreeTraceCat ts`. -/
noncomputable def traceAdequacyEquiv (σ₀ σₙ : ts.State) :
    ClosedFinTraceQuot ts Kf σ₀ σₙ ≃ ((⟨σ₀⟩ : FreeTraceCat ts) ⟶ ⟨σₙ⟩) where
  toFun := Quotient.lift (fun x ↦ interpTrace x.2) (fun _ _ hc ↦ interpTrace_eq_of_conv _ _ hc)
  invFun m := Quotient.mk (closedFinTraceSetoid ts Kf σ₀ σₙ)
    ⟨Term.quoteTrace m, hasType_quoteTrace .ctxNil m⟩
  left_inv q := Quotient.inductionOn q fun x ↦
    Quotient.sound (interpTrace_spec x.2).symm
  right_inv m := interpTrace_quoteTrace m

/-- Propositional statement of **Theorem 6.4 (Trace Adequacy, `thm:adequacy`)**:
`traceAdequacyEquiv` witnesses an exact mutual representation between syntactic trace terms
modulo conversion and free-trace-category morphisms. -/
theorem trace_adequacy (σ₀ σₙ : ts.State) :
    Nonempty (ClosedFinTraceQuot ts Kf σ₀ σₙ ≃ ((⟨σ₀⟩ : FreeTraceCat ts) ⟶ ⟨σₙ⟩)) :=
  ⟨traceAdequacyEquiv σ₀ σₙ⟩

end Soundness

end Papers.arxiv_2604_22530
