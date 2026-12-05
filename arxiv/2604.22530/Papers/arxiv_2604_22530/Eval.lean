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

public import Papers.arxiv_2604_22530.Typing

/-!
# Denotational Evaluation and Stratified PER Type Semantics for DEKL 2.0

Constructs the semantic domain underlying the PER-CwF / presheaf model of Chen Peng,
*DEKL 2.0: Trace-Indexed Knowledge Evolution in Dependent Type Theory* (`arXiv:2604.22530`),
Sections 6 and 7.

## Main definitions

- `ExtEvalN` and `ExtEval`: denotational evaluation of syntactic trace-extension terms to
  morphisms in the finite-trace category `T_f`.
- `KnowEvalN` and `KnowEval`: denotational evaluation of syntactic knowledge and restriction
  terms to elements of `K_f(τ)` respecting contravariant functoriality.
- `IsConvPER`: conversion-invariant partial equivalence relations on DEKL terms.
- Base PERs (`statePER`, `eventPER`, `natPER`, `botPER`, `stepPER`, `finTracePER`, `extPER`,
  `knowPER`, `piPER`) interpreting the computational, knowledge, and proposition layers.
- `SemTy`: stratified semantic type interpretation for all universe levels `Uc_i`, `TypeL_i`,
  and `Prop` defined by well-founded recursion on `UniverseSort.rank`.

## Main results

- `extEval_of_conv` and `extEval_functional`: conversion invariance and determinism of
  extension evaluation.
- `knowEval_of_conv` and `knowEval_functional`: conversion invariance and determinism of
  knowledge evaluation (validating `restrict` functoriality).
- `semTy_isConvPER`, `semTy_of_conv`, `semTy_functional`, and `semTy_cumul`: conversion
  invariance, cross-sort uniqueness, and layer cumulativity of `SemTy`.
-/

public section

namespace Papers.arxiv_2604_22530

open CategoryTheory Opposite

universe u

section EvalAndPER

variable {ts : TransitionSystem.{u}} {Kf : KnowledgePresheaf.{u, u} ts}

/-! ### Denotational Evaluation of Trace Extensions -/

/-- Weighted denotational evaluation of a syntactic trace extension term to a morphism
`ε : τ₁ ⟶ τ₂` in `FiniteTraceCat ts`. -/
inductive ExtEvalN :
    ℕ → Term ts Kf → ∀ {τ₁ τ₂ : FiniteTraceCat ts}, (τ₁ ⟶ τ₂) → Prop
  | id {t τ_tm : Term ts Kf} {τ : FiniteTraceCat ts} :
      MultiRed t (.idExt τ_tm) → Conv τ_tm (Term.quoteTrace τ.trace) →
      ExtEvalN 1 t (𝟙 τ)
  | step {t σ₁_tm τ_tm e_tm π_tm : Term ts Kf} {σ₀ σ₁ σ₂ : ts.State}
      {τ : FinTrace ts σ₀ σ₁} {e : ts.Event} {π : ts.Step σ₁ e σ₂} :
      MultiRed t (.stepExt σ₁_tm τ_tm e_tm π_tm) →
      Conv σ₁_tm (.stateConst σ₁) →
      Conv τ_tm (Term.quoteTrace τ) →
      Conv e_tm (.eventConst e) →
      Conv π_tm (.stepConst π) →
      ExtEvalN 1 t (TraceExtension.ofStep ⟨σ₀, σ₁, τ⟩ e π)
  | comp {s₁ s₂ : ℕ} {t ε₁_tm ε₂_tm : Term ts Kf} {τ₁ τ₂ τ₃ : FiniteTraceCat ts}
      {ε₁ : τ₁ ⟶ τ₂} {ε₂ : τ₂ ⟶ τ₃} :
      MultiRed t (.compExt ε₁_tm ε₂_tm) →
      ExtEvalN s₁ ε₁_tm ε₁ → ExtEvalN s₂ ε₂_tm ε₂ →
      ExtEvalN (2 + s₁ + s₂) t (ε₁ ≫ ε₂)

/-- Denotational evaluation of a syntactic trace extension term to a morphism in `T_f`. -/
@[expose] def ExtEval (t : Term ts Kf) {τ₁ τ₂ : FiniteTraceCat ts} (ε : τ₁ ⟶ τ₂) : Prop :=
  ∃ s : ℕ, ExtEvalN s t ε

theorem extEvalN_of_multiRed {s : ℕ} {t₁ t₂ : Term ts Kf} {τ₁ τ₂ : FiniteTraceCat ts}
    {ε : τ₁ ⟶ τ₂} (hred : MultiRed t₁ t₂) (h : ExtEvalN s t₂ ε) : ExtEvalN s t₁ ε := by
  cases h with
  | id hm hc => exact .id (hred.trans hm) hc
  | step hm h1 h2 h3 h4 => exact .step (hred.trans hm) h1 h2 h3 h4
  | comp hm h1 h2 => exact .comp (hred.trans hm) h1 h2

theorem extEvalN_forward {s : ℕ} {t₁ t₂ : Term ts Kf} {τ₁ τ₂ : FiniteTraceCat ts}
    {ε : τ₁ ⟶ τ₂} (h : ExtEvalN s t₁ ε) (hred : MultiRed t₁ t₂) : ExtEvalN s t₂ ε := by
  cases h with
  | id hm hc =>
      rcases red_confluent hred hm with ⟨w, hw1, hw2⟩
      rcases multiRed_idExt_inv hw2 with ⟨τ', rfl, hτ'⟩
      exact .id hw1 (.trans _ _ _ (.symm _ _ (multiRed_to_conv hτ')) hc)
  | step hm h1 h2 h3 h4 =>
      rcases red_confluent hred hm with ⟨w, hw1, hw2⟩
      rcases multiRed_stepExt_inv hw2 with ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩
      exact .step hw1
        (.trans _ _ _ (.symm _ _ (multiRed_to_conv ha)) h1)
        (.trans _ _ _ (.symm _ _ (multiRed_to_conv hb)) h2)
        (.trans _ _ _ (.symm _ _ (multiRed_to_conv hc)) h3)
        (.trans _ _ _ (.symm _ _ (multiRed_to_conv hd)) h4)
  | comp hm h1 h2 =>
      rcases red_confluent hred hm with ⟨w, hw1, hw2⟩
      rcases multiRed_compExt_inv hw2 with ⟨e1', e2', rfl, he1, he2⟩
      exact .comp hw1 (extEvalN_forward h1 he1) (extEvalN_forward h2 he2)

theorem extEvalN_of_conv {s : ℕ} {t₁ t₂ : Term ts Kf} {τ₁ τ₂ : FiniteTraceCat ts}
    {ε : τ₁ ⟶ τ₂} (hc : Conv t₁ t₂) (h : ExtEvalN s t₁ ε) : ExtEvalN s t₂ ε := by
  rcases conv_iff_joinable.mp hc with ⟨w, hw1, hw2⟩
  exact extEvalN_of_multiRed hw2 (extEvalN_forward h hw1)

theorem extEval_of_conv {t₁ t₂ : Term ts Kf} {τ₁ τ₂ : FiniteTraceCat ts}
    {ε : τ₁ ⟶ τ₂} (hc : Conv t₁ t₂) (h : ExtEval t₁ ε) : ExtEval t₂ ε :=
  let ⟨s, hs⟩ := h
  ⟨s, extEvalN_of_conv hc hs⟩

private theorem finiteTraceObj_eq_of_quote_conv {τ τ' : FiniteTraceCat ts}
    (h : Conv (Term.quoteTrace (Kf := Kf) τ.trace) (Term.quoteTrace τ'.trace)) :
    τ = τ' := by
  have hσ := quoteTrace_conv_inj_sigma h
  cases τ; cases τ'; cases hσ; rfl

theorem extEvalN_functional {s₁ s₂ : ℕ} {t : Term ts Kf}
    {τ₁ τ₂ τ₁' τ₂' : FiniteTraceCat ts} {ε₁ : τ₁ ⟶ τ₂} {ε₂ : τ₁' ⟶ τ₂'}
    (h₁ : ExtEvalN s₁ t ε₁) (h₂ : ExtEvalN s₂ t ε₂) :
    τ₁ = τ₁' ∧ τ₂ = τ₂' ∧ HEq ε₁ ε₂ := by
  induction h₁ generalizing s₂ τ₁' τ₂' with
  | id hm1 hc1 =>
      cases h₂ with
      | id hm2 hc2 =>
          rcases red_confluent hm1 hm2 with ⟨w, hw1, hw2⟩
          rcases multiRed_idExt_inv hw1 with ⟨a1, rfl, ha1⟩
          rcases multiRed_idExt_inv hw2 with ⟨a2, heq, ha2⟩
          injection heq with haeq
          subst haeq
          have hobj := finiteTraceObj_eq_of_quote_conv
            (.trans _ _ _ (.symm _ _ hc1)
              (.trans _ _ _ (multiRed_to_conv ha1)
                (.trans _ _ _ (.symm _ _ (multiRed_to_conv ha2)) hc2)))
          subst hobj
          exact ⟨rfl, rfl, HEq.rfl⟩
      | step hm2 _ _ _ _ =>
          rcases red_confluent hm1 hm2 with ⟨w, hw1, hw2⟩
          rcases multiRed_idExt_inv hw1 with ⟨_, rfl, _⟩
          rcases multiRed_stepExt_inv hw2 with ⟨_, _, _, _, heq, _, _, _, _⟩
          cases heq
      | comp hm2 _ _ =>
          rcases red_confluent hm1 hm2 with ⟨w, hw1, hw2⟩
          rcases multiRed_idExt_inv hw1 with ⟨_, rfl, _⟩
          rcases multiRed_compExt_inv hw2 with ⟨_, _, heq, _, _⟩
          cases heq
  | step hm1 h1a h1b h1c h1d =>
      cases h₂ with
      | id hm2 _ =>
          rcases red_confluent hm1 hm2 with ⟨w, hw1, hw2⟩
          rcases multiRed_stepExt_inv hw1 with ⟨_, _, _, _, rfl, _, _, _, _⟩
          rcases multiRed_idExt_inv hw2 with ⟨_, heq, _⟩
          cases heq
      | step hm2 h2a h2b h2c h2d =>
          rcases red_confluent hm1 hm2 with ⟨w, hw1, hw2⟩
          rcases multiRed_stepExt_inv hw1 with ⟨a1, b1, c1, d1, rfl, ha1, hb1, hc1, hd1⟩
          rcases multiRed_stepExt_inv hw2 with ⟨a2, b2, c2, d2, heq, ha2, hb2, hc2, hd2⟩
          injection heq with ha hb hc hd
          subst ha; subst hb; subst hc; subst hd
          have hτ : Conv (Term.quoteTrace (Kf := Kf) _) (Term.quoteTrace _) :=
            .trans _ _ _ (.symm _ _ h1b)
              (.trans _ _ _ (multiRed_to_conv hb1)
                (.trans _ _ _ (.symm _ _ (multiRed_to_conv hb2)) h2b))
          have hπ : Conv (Term.stepConst (Kf := Kf) _) (Term.stepConst _) :=
            .trans _ _ _ (.symm _ _ h1d)
              (.trans _ _ _ (multiRed_to_conv hd1)
                (.trans _ _ _ (.symm _ _ (multiRed_to_conv hd2)) h2d))
          have hτeq := quoteTrace_conv_inj_sigma hτ
          have hπeq := stepConst_conv_inj hπ
          rcases hπeq with ⟨hσ1, hσ2, hev, hπh⟩
          cases hτeq
          subst hσ2
          subst hev
          cases hπh
          exact ⟨rfl, rfl, HEq.rfl⟩
      | comp hm2 _ _ =>
          rcases red_confluent hm1 hm2 with ⟨w, hw1, hw2⟩
          rcases multiRed_stepExt_inv hw1 with ⟨_, _, _, _, rfl, _, _, _, _⟩
          rcases multiRed_compExt_inv hw2 with ⟨_, _, heq, _, _⟩
          cases heq
  | comp hm1 h1a h1b ih1 ih2 =>
      cases h₂ with
      | id hm2 _ =>
          rcases red_confluent hm1 hm2 with ⟨w, hw1, hw2⟩
          rcases multiRed_compExt_inv hw1 with ⟨_, _, rfl, _, _⟩
          rcases multiRed_idExt_inv hw2 with ⟨_, heq, _⟩
          cases heq
      | step hm2 _ _ _ _ =>
          rcases red_confluent hm1 hm2 with ⟨w, hw1, hw2⟩
          rcases multiRed_compExt_inv hw1 with ⟨_, _, rfl, _, _⟩
          rcases multiRed_stepExt_inv hw2 with ⟨_, _, _, _, heq, _, _, _, _⟩
          cases heq
      | comp hm2 h2a h2b =>
          rcases red_confluent hm1 hm2 with ⟨w, hw1, hw2⟩
          rcases multiRed_compExt_inv hw1 with ⟨a1, b1, rfl, ha1, hb1⟩
          rcases multiRed_compExt_inv hw2 with ⟨a2, b2, heq, ha2, hb2⟩
          injection heq with ha hb
          subst ha; subst hb
          have h2a' := extEvalN_of_conv (conv_iff_joinable.mpr ⟨_, ha2, ha1⟩) h2a
          have h2b' := extEvalN_of_conv (conv_iff_joinable.mpr ⟨_, hb2, hb1⟩) h2b
          rcases ih1 h2a' with ⟨hτ1, hτ2, _⟩
          rcases ih2 h2b' with ⟨_, hτ3, _⟩
          subst hτ1; subst hτ2; subst hτ3
          exact ⟨rfl, rfl, heq_of_eq TraceExtension.ext⟩

theorem extEval_functional {t : Term ts Kf}
    {τ₁ τ₂ τ₁' τ₂' : FiniteTraceCat ts} {ε₁ : τ₁ ⟶ τ₂} {ε₂ : τ₁' ⟶ τ₂'}
    (h₁ : ExtEval t ε₁) (h₂ : ExtEval t ε₂) :
    τ₁ = τ₁' ∧ τ₂ = τ₂' ∧ HEq ε₁ ε₂ :=
  let ⟨_, hs1⟩ := h₁
  let ⟨_, hs2⟩ := h₂
  extEvalN_functional hs1 hs2

theorem extEvalN_idExt_inv {s : ℕ} {τ_tm : Term ts Kf} {τ₁ τ₂ : FiniteTraceCat ts}
    {ε : τ₁ ⟶ τ₂} (h : ExtEvalN s (.idExt τ_tm) ε) :
    τ₁ = τ₂ ∧ Conv τ_tm (Term.quoteTrace τ₁.trace) ∧ HEq ε (𝟙 τ₁) := by
  cases h with
  | id hm hc =>
      rcases multiRed_idExt_inv hm with ⟨a, heq, ha⟩
      injection heq with haeq
      subst haeq
      exact ⟨rfl, .trans _ _ _ (multiRed_to_conv ha) hc, HEq.rfl⟩
  | step hm _ _ _ _ =>
      rcases multiRed_idExt_inv hm with ⟨_, heq, _⟩
      cases heq
  | comp hm _ _ =>
      rcases multiRed_idExt_inv hm with ⟨_, heq, _⟩
      cases heq

theorem extEvalN_compExt_inv {s : ℕ} {e₁ e₂ : Term ts Kf} {τ₁ τ₃ : FiniteTraceCat ts}
    {ε : τ₁ ⟶ τ₃} (h : ExtEvalN s (.compExt e₁ e₂) ε) :
    ∃ (s₁ s₂ : ℕ) (τ₂ : FiniteTraceCat ts) (ε₁ : τ₁ ⟶ τ₂) (ε₂ : τ₂ ⟶ τ₃),
      s = 2 + s₁ + s₂ ∧ ExtEvalN s₁ e₁ ε₁ ∧ ExtEvalN s₂ e₂ ε₂ ∧ ε = ε₁ ≫ ε₂ := by
  cases h with
  | id hm _ =>
      rcases multiRed_compExt_inv hm with ⟨_, _, heq, _, _⟩
      cases heq
  | step hm _ _ _ _ =>
      rcases multiRed_compExt_inv hm with ⟨_, _, heq, _, _⟩
      cases heq
  | comp hm h1 h2 =>
      rcases multiRed_compExt_inv hm with ⟨a, b, heq, ha, hb⟩
      injection heq with haeq hbeq
      subst haeq; subst hbeq
      exact ⟨_, _, _, _, _, rfl, extEvalN_of_multiRed ha h1, extEvalN_of_multiRed hb h2, rfl⟩

/-! ### Denotational Evaluation of Knowledge Witnesses and Restrictions -/

/-- Weighted denotational evaluation of a syntactic knowledge/restriction term to a
semantic witness `k : Kf.obj (op τ)`. -/
inductive KnowEvalN :
    ℕ → Term ts Kf → ∀ {τ : FiniteTraceCat ts}, Kf.obj (op τ) → Prop
  | const {t : Term ts Kf} {τ : FiniteTraceCat ts} (k : Kf.obj (op τ)) :
      MultiRed t (.knowConst k) → KnowEvalN 0 t k
  | restrict {s m : ℕ} {t ε_tm k_tm : Term ts Kf} {τ₁ τ₂ : FiniteTraceCat ts}
      {ε : τ₁ ⟶ τ₂} {k : Kf.obj (op τ₂)} :
      MultiRed t (.restrict ε_tm k_tm) →
      ExtEvalN s ε_tm ε → KnowEvalN m k_tm k →
      KnowEvalN (1 + s + m) t (restrict Kf ε k)

/-- Denotational evaluation of a syntactic knowledge/restriction term to `Kf.obj (op τ)`. -/
@[expose] def KnowEval (t : Term ts Kf) {τ : FiniteTraceCat ts} (k : Kf.obj (op τ)) : Prop :=
  ∃ m : ℕ, KnowEvalN m t k

theorem knowEvalN_of_multiRed {m : ℕ} {t₁ t₂ : Term ts Kf} {τ : FiniteTraceCat ts}
    {k : Kf.obj (op τ)} (hred : MultiRed t₁ t₂) (h : KnowEvalN m t₂ k) : KnowEvalN m t₁ k := by
  cases h with
  | const k hm => exact .const k (hred.trans hm)
  | restrict hm hε hk => exact .restrict (hred.trans hm) hε hk

private theorem multiRed_restrict_inv {ε_tm k_tm w : Term ts Kf}
    (h : MultiRed (.restrict ε_tm k_tm) w) :
    (∃ ε' k', w = .restrict ε' k' ∧ MultiRed ε_tm ε' ∧ MultiRed k_tm k') ∨
    (∃ τ_tm k', MultiRed ε_tm (.idExt τ_tm) ∧ MultiRed k_tm k' ∧ MultiRed k' w) ∨
    (∃ e₁ e₂ k', MultiRed ε_tm (.compExt e₁ e₂) ∧ MultiRed k_tm k' ∧
      MultiRed (.restrict e₁ (.restrict e₂ k')) w) := by
  induction h with
  | refl => exact Or.inl ⟨ε_tm, k_tm, rfl, .refl, .refl⟩
  | tail _ hstep ih =>
      rcases ih with ⟨ε', k', rfl, hε, hk⟩ | ⟨τ_tm, k', hε, hk, hkw⟩ |
        ⟨e₁, e₂, k', hε, hk, hkw⟩
      · cases hstep with
        | restrict_id => exact Or.inr (Or.inl ⟨_, _, hε, hk, .refl⟩)
        | restrict_comp => exact Or.inr (Or.inr ⟨_, _, _, hε, hk, .refl⟩)
        | restrict₁ hr => exact Or.inl ⟨_, k', rfl, hε.tail hr, hk⟩
        | restrict₂ hr => exact Or.inl ⟨ε', _, rfl, hε, hk.tail hr⟩
      · exact Or.inr (Or.inl ⟨τ_tm, k', hε, hk, hkw.tail hstep⟩)
      · exact Or.inr (Or.inr ⟨e₁, e₂, k', hε, hk, hkw.tail hstep⟩)

/-- Forward reduction preservation for `KnowEvalN` (with non-increasing weight). -/
theorem knowEvalN_forward :
    ∀ {m : ℕ} {t₁ t₂ : Term ts Kf} {τ : FiniteTraceCat ts} {k : Kf.obj (op τ)},
      KnowEvalN m t₁ k → MultiRed t₁ t₂ → ∃ m' ≤ m, KnowEvalN m' t₂ k := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro t₁ t₂ τ k h hred
      cases h with
      | const k hm =>
          rcases red_confluent hred hm with ⟨w, hw1, hw2⟩
          rw [multiRed_knowConst_inv hw2] at hw1
          exact ⟨0, Nat.le_refl 0, .const k hw1⟩
      | @restrict s m0 _ ε_tm k_tm τ₁ τ₂ ε k0 hm hε hk =>
          rcases red_confluent hred hm with ⟨w, hw1, hw2⟩
          rcases multiRed_restrict_inv hw2 with
            ⟨ε', k', rfl, hε', hk'⟩ | ⟨τ_tm, k', hε', hk', hkw⟩ |
            ⟨e₁, e₂, k', hε', hk', hkw⟩
          · rcases ih m0 (by omega) hk hk' with ⟨m0', hm0', hk0'⟩
            exact ⟨1 + s + m0', by omega,
              .restrict hw1 (extEvalN_forward hε hε') hk0'⟩
          · have hεid := extEvalN_forward hε hε'
            rcases extEvalN_idExt_inv hεid with ⟨hτeq, _, hεeq⟩
            subst hτeq
            cases hεeq
            rw [restrict_id]
            rcases ih m0 (by omega) hk (hk'.trans hkw) with ⟨m0', hm0', hkw'⟩
            exact ⟨m0', by omega, knowEvalN_of_multiRed hw1 hkw'⟩
          · have hεcomp := extEvalN_forward hε hε'
            rcases extEvalN_compExt_inv hεcomp with
              ⟨s₁, s₂, τm, ε₁, ε₂, hs, he1, he2, rfl⟩
            rcases ih m0 (by omega) hk hk' with ⟨m0', hm0', hk0'⟩
            rw [restrict_comp]
            have hinner : KnowEvalN (1 + s₁ + (1 + s₂ + m0'))
                (.restrict e₁ (.restrict e₂ k')) (restrict Kf ε₁ (restrict Kf ε₂ k0)) :=
              .restrict .refl he1 (.restrict .refl he2 hk0')
            have hlt : 1 + s₁ + (1 + s₂ + m0') < 1 + (2 + s₁ + s₂) + m0 := by omega
            rcases ih _ (hs ▸ hlt) hinner hkw with ⟨m', hm', hkw'⟩
            exact ⟨m', by omega, knowEvalN_of_multiRed hw1 hkw'⟩

theorem knowEval_of_conv {t₁ t₂ : Term ts Kf} {τ : FiniteTraceCat ts}
    {k : Kf.obj (op τ)} (hc : Conv t₁ t₂) (h : KnowEval t₁ k) : KnowEval t₂ k := by
  rcases h with ⟨m, hm⟩
  rcases conv_iff_joinable.mp hc with ⟨w, hw1, hw2⟩
  rcases knowEvalN_forward hm hw1 with ⟨m', _, hm'⟩
  exact ⟨m', knowEvalN_of_multiRed hw2 hm'⟩

/-- Strict determinism of `KnowEvalN`: a term denotes at most one knowledge witness
(at a uniquely determined trace index). -/
theorem knowEvalN_functional :
    ∀ {n : ℕ} {m₁ m₂ : ℕ} (_ : m₁ + m₂ ≤ n) {t : Term ts Kf}
      {τ₁ τ₂ : FiniteTraceCat ts} {k₁ : Kf.obj (op τ₁)} {k₂ : Kf.obj (op τ₂)},
      KnowEvalN m₁ t k₁ → KnowEvalN m₂ t k₂ → τ₁ = τ₂ ∧ HEq k₁ k₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro m₁ m₂ hle t τ₁ τ₂ k₁ k₂ h₁ h₂
      cases h₁ with
      | const k₁ hm1 =>
          cases h₂ with
          | const k₂ hm2 =>
              exact knowConst_conv_inj
                (.trans _ _ _ (.symm _ _ (multiRed_to_conv hm1)) (multiRed_to_conv hm2))
          | @restrict s2 m20 _ ε₂ k₂_tm τ₂a τ₂b ε2 k20 hm2 hε2 hk2 =>
              rcases red_confluent hm1 hm2 with ⟨w, hw1, hw2⟩
              rw [multiRed_knowConst_inv hw1] at hw2
              rcases multiRed_restrict_inv hw2 with
                ⟨_, _, heq, _, _⟩ | ⟨τ_tm, k', hε', hk', hkw⟩ |
                ⟨e₁, e₂, k', hε', hk', hkw⟩
              · cases heq
              · rcases extEvalN_idExt_inv (extEvalN_forward hε2 hε') with ⟨hτeq, _, hεeq⟩
                subst hτeq
                cases hεeq
                rw [restrict_id]
                rcases knowEvalN_forward hk2 (hk'.trans hkw) with ⟨m2', hm2', hkw'⟩
                exact ih (0 + m2') (by omega) (Nat.le_refl _) (.const k₁ .refl) hkw'
              · rcases extEvalN_compExt_inv (extEvalN_forward hε2 hε') with
                  ⟨s₁, s₂, τm, εa, εb, hs, he1, he2, rfl⟩
                rcases knowEvalN_forward hk2 hk' with ⟨m2', hm2', hk'2⟩
                rw [restrict_comp]
                have hinner : KnowEvalN (1 + s₁ + (1 + s₂ + m2'))
                    (.restrict e₁ (.restrict e₂ k')) (restrict Kf εa (restrict Kf εb k20)) :=
                  .restrict .refl he1 (.restrict .refl he2 hk'2)
                rcases knowEvalN_forward hinner hkw with ⟨m2'', hm2'', hkw'⟩
                exact ih (0 + m2'') (by omega) (Nat.le_refl _) (.const k₁ .refl) hkw'
      | @restrict s1 m10 _ ε₁ k₁_tm τ₁a τ₁b ε1 k10 hm1 hε1 hk1 =>
          cases h₂ with
          | const k₂ hm2 =>
              rcases red_confluent hm2 hm1 with ⟨w, hw2, hw1⟩
              rw [multiRed_knowConst_inv hw2] at hw1
              rcases multiRed_restrict_inv hw1 with
                ⟨_, _, heq, _, _⟩ | ⟨τ_tm, k', hε', hk', hkw⟩ |
                ⟨e₁, e₂, k', hε', hk', hkw⟩
              · cases heq
              · rcases extEvalN_idExt_inv (extEvalN_forward hε1 hε') with ⟨hτeq, _, hεeq⟩
                subst hτeq
                cases hεeq
                rw [restrict_id]
                rcases knowEvalN_forward hk1 (hk'.trans hkw) with ⟨m1', hm1', hkw'⟩
                exact ih (m1' + 0) (by omega) (Nat.le_refl _) hkw' (.const k₂ .refl)
              · rcases extEvalN_compExt_inv (extEvalN_forward hε1 hε') with
                  ⟨s₁, s₂, τm, εa, εb, hs, he1, he2, rfl⟩
                rcases knowEvalN_forward hk1 hk' with ⟨m1', hm1', hk'1⟩
                rw [restrict_comp]
                have hinner : KnowEvalN (1 + s₁ + (1 + s₂ + m1'))
                    (.restrict e₁ (.restrict e₂ k')) (restrict Kf εa (restrict Kf εb k10)) :=
                  .restrict .refl he1 (.restrict .refl he2 hk'1)
                rcases knowEvalN_forward hinner hkw with ⟨m1'', hm1'', hkw'⟩
                exact ih (m1'' + 0) (by omega) (Nat.le_refl _) hkw' (.const k₂ .refl)
          | @restrict s2 m20 _ ε₂ k₂_tm τ₂a τ₂b ε2 k20 hm2 hε2 hk2 =>
              rcases red_confluent hm1 hm2 with ⟨w, hw1, hw2⟩
              rcases multiRed_restrict_inv hw1 with
                ⟨ε₁', k₁', rfl, hε1', hk1'⟩ | ⟨τ_tm, k', hε', hk', hkw⟩ |
                ⟨e₁, e₂, k', hε', hk', hkw⟩
              · rcases multiRed_restrict_inv hw2 with
                  ⟨ε₂', k₂', heq, hε2', hk2'⟩ | ⟨τ_tm, k', hε', hk', hkw⟩ |
                  ⟨e₁, e₂, k', hε', hk', hkw⟩
                · injection heq with hεeq hkeq
                  subst hεeq; subst hkeq
                  have hε1f := extEvalN_forward hε1 hε1'
                  have hε2f := extEvalN_forward hε2 hε2'
                  rcases extEvalN_functional hε1f hε2f with ⟨hτa, hτb, hεheq⟩
                  rcases knowEvalN_forward hk1 hk1' with ⟨m1', hm1', hk1f⟩
                  rcases knowEvalN_forward hk2 hk2' with ⟨m2', hm2', hk2f⟩
                  have hlt : m1' + m2' < n := by omega
                  rcases ih (m1' + m2') hlt (Nat.le_refl _) hk1f hk2f with ⟨_, hkheq⟩
                  subst hτa; subst hτb
                  cases hεheq; cases hkheq
                  exact ⟨rfl, HEq.rfl⟩
                · rcases extEvalN_idExt_inv (extEvalN_forward hε2 hε') with ⟨hτeq, _, hεeq⟩
                  subst hτeq; cases hεeq
                  rw [restrict_id]
                  rcases knowEvalN_forward hk2 (hk'.trans hkw) with ⟨m2', hm2', hkw2⟩
                  rcases knowEvalN_forward hk1 hk1' with ⟨m1', hm1', hk1f⟩
                  have h1f : KnowEvalN (1 + s1 + m1') (.restrict ε₁' k₁')
                      (restrict Kf ε1 k10) := .restrict .refl (extEvalN_forward hε1 hε1') hk1f
                  exact ih (1 + s1 + m1' + m2') (by omega) (Nat.le_refl _) h1f hkw2
                · rcases extEvalN_compExt_inv (extEvalN_forward hε2 hε') with
                    ⟨sa, sb, τm, εa, εb, hs, hea, heb, rfl⟩
                  rcases knowEvalN_forward hk2 hk' with ⟨m2', hm2', hk'2⟩
                  rw [restrict_comp]
                  have hinner : KnowEvalN (1 + sa + (1 + sb + m2'))
                      (.restrict e₁ (.restrict e₂ k')) (restrict Kf εa (restrict Kf εb k20)) :=
                    .restrict .refl hea (.restrict .refl heb hk'2)
                  rcases knowEvalN_forward hinner hkw with ⟨m2'', hm2'', hkw2⟩
                  rcases knowEvalN_forward hk1 hk1' with ⟨m1', hm1', hk1f⟩
                  have h1f : KnowEvalN (1 + s1 + m1') (.restrict ε₁' k₁')
                      (restrict Kf ε1 k10) := .restrict .refl (extEvalN_forward hε1 hε1') hk1f
                  exact ih (1 + s1 + m1' + m2'') (by omega) (Nat.le_refl _) h1f hkw2
              · rcases extEvalN_idExt_inv (extEvalN_forward hε1 hε') with ⟨hτeq, _, hεeq⟩
                subst hτeq; cases hεeq
                rw [restrict_id]
                rcases knowEvalN_forward hk1 (hk'.trans hkw) with ⟨m1', hm1', hkw1⟩
                rcases knowEvalN_forward (.restrict .refl hε2 hk2) hw2 with ⟨m2', hm2', hkw2⟩
                exact ih (m1' + m2') (by omega) (Nat.le_refl _) hkw1 hkw2
              · rcases extEvalN_compExt_inv (extEvalN_forward hε1 hε') with
                  ⟨sa, sb, τm, εa, εb, hs, hea, heb, rfl⟩
                rcases knowEvalN_forward hk1 hk' with ⟨m1', hm1', hk'1⟩
                rw [restrict_comp]
                have hinner : KnowEvalN (1 + sa + (1 + sb + m1'))
                    (.restrict e₁ (.restrict e₂ k')) (restrict Kf εa (restrict Kf εb k10)) :=
                  .restrict .refl hea (.restrict .refl heb hk'1)
                rcases knowEvalN_forward hinner hkw with ⟨m1'', hm1'', hkw1⟩
                rcases knowEvalN_forward (.restrict .refl hε2 hk2) hw2 with ⟨m2', hm2', hkw2⟩
                exact ih (m1'' + m2') (by omega) (Nat.le_refl _) hkw1 hkw2

theorem knowEval_functional {t : Term ts Kf}
    {τ₁ τ₂ : FiniteTraceCat ts} {k₁ : Kf.obj (op τ₁)} {k₂ : Kf.obj (op τ₂)}
    (h₁ : KnowEval t k₁) (h₂ : KnowEval t k₂) : τ₁ = τ₂ ∧ HEq k₁ k₂ :=
  let ⟨m₁, hm1⟩ := h₁
  let ⟨m₂, hm2⟩ := h₂
  knowEvalN_functional (n := m₁ + m₂) (Nat.le_refl _) hm1 hm2

/-! ### Conversion-Invariant Partial Equivalence Relations (PERs) -/

/-- A partial equivalence relation on `Term ts Kf` closed under definitional conversion `Conv`. -/
structure IsConvPER (R : Term ts Kf → Term ts Kf → Prop) : Prop where
  /-- Symmetry of `R`. -/
  symm : ∀ {a b}, R a b → R b a
  /-- Transitivity of `R`. -/
  trans : ∀ {a b c}, R a b → R b c → R a c
  /-- Compatibility with `Conv` on the left (and hence on the right by symmetry). -/
  conv_left : ∀ {a a' b}, Conv a a' → R a b → R a' b

theorem IsConvPER.conv_right {R : Term ts Kf → Term ts Kf → Prop} (hR : IsConvPER R)
    {a b b' : Term ts Kf} (hc : Conv b b') (hab : R a b) : R a b' :=
  hR.symm (hR.conv_left hc (hR.symm hab))

theorem IsConvPER.refl_left {R : Term ts Kf → Term ts Kf → Prop} (hR : IsConvPER R)
    {a b : Term ts Kf} (hab : R a b) : R a a :=
  hR.trans hab (hR.symm hab)

/-- Semantic PER for `State`. -/
@[expose] def statePER (t₁ t₂ : Term ts Kf) : Prop :=
  ∃ σ : ts.State, Conv t₁ (.stateConst σ) ∧ Conv t₂ (.stateConst σ)

/-- Semantic PER for `Event`. -/
@[expose] def eventPER (t₁ t₂ : Term ts Kf) : Prop :=
  ∃ e : ts.Event, Conv t₁ (.eventConst e) ∧ Conv t₂ (.eventConst e)

/-- Semantic PER for `Nat`. -/
@[expose] def natPER (t₁ t₂ : Term ts Kf) : Prop :=
  ∃ n : ℕ, Conv t₁ (Term.quoteNat n) ∧ Conv t₂ (Term.quoteNat n)

/-- Semantic PER for the empty proposition `⊥` (initial/empty object), realized via `Empty`. -/
@[expose] def botPER (t₁ t₂ : Term ts Kf) : Prop :=
  ∃ _ : Empty, Conv t₁ t₂

/-- Semantic PER for `Step(σ₁, e, σ₂)`. -/
@[expose] def stepPER (σ₁ : ts.State) (e : ts.Event) (σ₂ : ts.State) (t₁ t₂ : Term ts Kf) : Prop :=
  ∃ π : ts.Step σ₁ e σ₂, Conv t₁ (.stepConst π) ∧ Conv t₂ (.stepConst π)

/-- Semantic PER for `FinTrace(σ₀, σ₁)` (= morphisms `σ₀ ⟶ σ₁` in `FreeTraceCat ts`). -/
@[expose] def finTracePER (σ₀ σ₁ : ts.State) (t₁ t₂ : Term ts Kf) : Prop :=
  ∃ τ : FinTrace ts σ₀ σ₁, Conv t₁ (Term.quoteTrace τ) ∧ Conv t₂ (Term.quoteTrace τ)

/-- Semantic PER for `Extf(τ₁, τ₂)` (= morphisms `τ₁ ⟶ τ₂` in `FiniteTraceCat ts`). -/
@[expose] def extPER (τ₁ τ₂ : FiniteTraceCat ts) (t₁ t₂ : Term ts Kf) : Prop :=
  ∃ ε : τ₁ ⟶ τ₂, ExtEval t₁ ε ∧ ExtEval t₂ ε

/-- Semantic PER for `Kf(τ)` (= elements of `Kf.obj (op τ)`). -/
@[expose] def knowPER (τ : FiniteTraceCat ts) (t₁ t₂ : Term ts Kf) : Prop :=
  ∃ k : Kf.obj (op τ), KnowEval t₁ k ∧ KnowEval t₂ k

/-- Semantic PER for dependent products `Π(x : A). B(x)`. -/
@[expose] def piPER (RA : Term ts Kf → Term ts Kf → Prop)
    (RB : Term ts Kf → Term ts Kf → Term ts Kf → Prop)
    (f₁ f₂ : Term ts Kf) : Prop :=
  ∀ a₁ a₂, RA a₁ a₂ → RB a₁ (.app f₁ a₁) (.app f₂ a₂)

theorem isConvPER_statePER : IsConvPER (statePER (ts := ts) (Kf := Kf)) where
  symm := fun ⟨σ, h1, h2⟩ ↦ ⟨σ, h2, h1⟩
  trans := fun ⟨σ₁, h1, h2⟩ ⟨σ₂, h2', h3⟩ ↦ by
    have hσ := stateConst_conv_inj (.trans _ _ _ (.symm _ _ h2) h2')
    subst hσ; exact ⟨σ₁, h1, h3⟩
  conv_left := fun hc ⟨σ, h1, h2⟩ ↦ ⟨σ, .trans _ _ _ (.symm _ _ hc) h1, h2⟩

theorem isConvPER_eventPER : IsConvPER (eventPER (ts := ts) (Kf := Kf)) where
  symm := fun ⟨e, h1, h2⟩ ↦ ⟨e, h2, h1⟩
  trans := fun ⟨e₁, h1, h2⟩ ⟨e₂, h2', h3⟩ ↦ by
    have he := eventConst_conv_inj (.trans _ _ _ (.symm _ _ h2) h2')
    subst he; exact ⟨e₁, h1, h3⟩
  conv_left := fun hc ⟨e, h1, h2⟩ ↦ ⟨e, .trans _ _ _ (.symm _ _ hc) h1, h2⟩

theorem isConvPER_natPER : IsConvPER (natPER (ts := ts) (Kf := Kf)) where
  symm := fun ⟨n, h1, h2⟩ ↦ ⟨n, h2, h1⟩
  trans := fun ⟨n₁, h1, h2⟩ ⟨n₂, h2', h3⟩ ↦ by
    have hn := quoteNat_conv_inj (.trans _ _ _ (.symm _ _ h2) h2')
    subst hn; exact ⟨n₁, h1, h3⟩
  conv_left := fun hc ⟨n, h1, h2⟩ ↦ ⟨n, .trans _ _ _ (.symm _ _ hc) h1, h2⟩

theorem isConvPER_botPER : IsConvPER (botPER (ts := ts) (Kf := Kf)) where
  symm := fun ⟨e, _⟩ ↦ e.elim
  trans := fun ⟨e, _⟩ _ ↦ e.elim
  conv_left := fun _ ⟨e, _⟩ ↦ e.elim

theorem isConvPER_stepPER (σ₁ : ts.State) (e : ts.Event) (σ₂ : ts.State) :
    IsConvPER (stepPER (ts := ts) (Kf := Kf) σ₁ e σ₂) where
  symm := fun ⟨π, h1, h2⟩ ↦ ⟨π, h2, h1⟩
  trans := fun ⟨π₁, h1, h2⟩ ⟨π₂, h2', h3⟩ ↦ by
    rcases stepConst_conv_inj (.trans _ _ _ (.symm _ _ h2) h2') with ⟨_, _, _, hπ⟩
    cases hπ; exact ⟨π₁, h1, h3⟩
  conv_left := fun hc ⟨π, h1, h2⟩ ↦ ⟨π, .trans _ _ _ (.symm _ _ hc) h1, h2⟩

theorem isConvPER_finTracePER (σ₀ σ₁ : ts.State) :
    IsConvPER (finTracePER (ts := ts) (Kf := Kf) σ₀ σ₁) where
  symm := fun ⟨τ, h1, h2⟩ ↦ ⟨τ, h2, h1⟩
  trans := fun ⟨τ₁, h1, h2⟩ ⟨τ₂, h2', h3⟩ ↦ by
    have hτ := quoteTrace_conv_inj (.trans _ _ _ (.symm _ _ h2) h2')
    subst hτ; exact ⟨τ₁, h1, h3⟩
  conv_left := fun hc ⟨τ, h1, h2⟩ ↦ ⟨τ, .trans _ _ _ (.symm _ _ hc) h1, h2⟩

theorem isConvPER_extPER (τ₁ τ₂ : FiniteTraceCat ts) :
    IsConvPER (extPER (ts := ts) (Kf := Kf) τ₁ τ₂) where
  symm := fun ⟨ε, h1, h2⟩ ↦ ⟨ε, h2, h1⟩
  trans := fun ⟨ε₁, h1, h2⟩ ⟨ε₂, _, h3⟩ ↦ by
    have hε : ε₁ = ε₂ := TraceExtension.ext
    subst hε; exact ⟨ε₁, h1, h3⟩
  conv_left := fun hc ⟨ε, h1, h2⟩ ↦ ⟨ε, extEval_of_conv hc h1, h2⟩

theorem isConvPER_knowPER (τ : FiniteTraceCat ts) :
    IsConvPER (knowPER (ts := ts) (Kf := Kf) τ) where
  symm := fun ⟨k, h1, h2⟩ ↦ ⟨k, h2, h1⟩
  trans := fun ⟨k₁, h1, h2⟩ ⟨k₂, h2', h3⟩ ↦ by
    rcases knowEval_functional h2 h2' with ⟨_, hk⟩
    cases hk; exact ⟨k₁, h1, h3⟩
  conv_left := fun hc ⟨k, h1, h2⟩ ↦ ⟨k, knowEval_of_conv hc h1, h2⟩

theorem isConvPER_piPER {RA : Term ts Kf → Term ts Kf → Prop}
    {RB : Term ts Kf → Term ts Kf → Term ts Kf → Prop}
    (hRA : IsConvPER RA)
    (hRB : ∀ a₁ a₂, RA a₁ a₂ → IsConvPER (RB a₁) ∧ RB a₁ = RB a₂) :
    IsConvPER (piPER RA RB) where
  symm := fun hf a₁ a₂ ha ↦ by
    rcases hRB a₁ a₂ ha with ⟨hRBa, heq⟩
    have hba := hf a₂ a₁ (hRA.symm ha)
    rw [← heq] at hba
    exact hRBa.symm hba
  trans := fun hf hg a₁ a₂ ha ↦ by
    rcases hRB a₁ a₂ ha with ⟨hRBa, _⟩
    have ha11 := hRA.refl_left ha
    exact hRBa.trans (hf a₁ a₁ ha11) (hg a₁ a₂ ha)
  conv_left := fun hc hf a₁ a₂ ha ↦ by
    rcases hRB a₁ a₂ ha with ⟨hRBa, _⟩
    exact hRBa.conv_left (conv_app hc (.refl _)) (hf a₁ a₂ ha)

/-! ### Stratified Binary PER Type Semantics `SemTy` -/

/-- Relation type of a semantic universe level: `SemTyRel` relates two convertible/equivalent
type terms `A₁`, `A₂` to their common element PER `R`. -/
abbrev SemTyRel (ts : TransitionSystem.{u}) (Kf : KnowledgePresheaf.{u, u} ts) :=
  Term ts Kf → Term ts Kf → (Term ts Kf → Term ts Kf → Prop) → Prop

/-- Permissible inclusion of a lower sort `s₀` as a type element of sort `s`. -/
@[expose] def SortMem : UniverseSort → UniverseSort → Prop
  | .uc j, .uc i => j < i
  | .uc j, .typeL i => j ≤ i
  | .prop, .typeL _ => True
  | .typeL j, .typeL i => j < i
  | _, _ => False

theorem sortMem_rank_lt {s₀ s : UniverseSort} (h : SortMem s₀ s) : s₀.rank < s.rank := by
  cases s₀ <;> cases s <;>
    simp only [SortMem, UniverseSort.rank_uc, UniverseSort.rank_prop, UniverseSort.rank_typeL]
      at h ⊢ <;>
    omega

theorem sortMem_of_sortAxiom {s₁ s₂ : UniverseSort} (h : SortAxiom s₁ s₂) : SortMem s₁ s₂ := by
  cases h <;> simp only [SortMem] <;> omega

theorem sortMem_next (s : UniverseSort) : SortMem s s.next := by
  cases s with
  | uc i => exact Nat.lt_succ_self i
  | typeL i => exact Nat.lt_succ_self i
  | prop => trivial

/-- One-level binary semantic type interpretation at sort `s`, parameterized by
interpretations `lower` of all strictly smaller ranks `r' < s.rank`. -/
inductive SemTyLayer (s : UniverseSort)
    (lower : ∀ r' : ℕ, r' < s.rank → SemTyRel ts Kf) : SemTyRel ts Kf
  | stateTy {A₁ A₂ : Term ts Kf} :
      s ≠ .prop → Conv A₁ .stateTy → Conv A₂ .stateTy →
      SemTyLayer s lower A₁ A₂ statePER
  | eventTy {A₁ A₂ : Term ts Kf} :
      s ≠ .prop → Conv A₁ .eventTy → Conv A₂ .eventTy →
      SemTyLayer s lower A₁ A₂ eventPER
  | natTy {A₁ A₂ : Term ts Kf} :
      s ≠ .prop → Conv A₁ .natTy → Conv A₂ .natTy →
      SemTyLayer s lower A₁ A₂ natPER
  | bot {A₁ A₂ : Term ts Kf} :
      (∀ i, s ≠ .uc i) → Conv A₁ .bot → Conv A₂ .bot →
      SemTyLayer s lower A₁ A₂ botPER
  | stepTy {A₁ A₂ : Term ts Kf} {σ₁ σ₂ : ts.State} {e : ts.Event} :
      s ≠ .prop →
      Conv A₁ (.stepTy (.stateConst σ₁) (.eventConst e) (.stateConst σ₂)) →
      Conv A₂ (.stepTy (.stateConst σ₁) (.eventConst e) (.stateConst σ₂)) →
      SemTyLayer s lower A₁ A₂ (stepPER σ₁ e σ₂)
  | finTraceTy {A₁ A₂ : Term ts Kf} {σ₀ σ₁ : ts.State} :
      s ≠ .prop →
      Conv A₁ (.finTraceTy (.stateConst σ₀) (.stateConst σ₁)) →
      Conv A₂ (.finTraceTy (.stateConst σ₀) (.stateConst σ₁)) →
      SemTyLayer s lower A₁ A₂ (finTracePER σ₀ σ₁)
  | extTy {A₁ A₂ : Term ts Kf} {τ₁ τ₂ : FiniteTraceCat ts} :
      s ≠ .prop →
      Conv A₁ (.extTy (Term.quoteTrace τ₁.trace) (Term.quoteTrace τ₂.trace)) →
      Conv A₂ (.extTy (Term.quoteTrace τ₁.trace) (Term.quoteTrace τ₂.trace)) →
      SemTyLayer s lower A₁ A₂ (extPER τ₁ τ₂)
  | knowTy {A₁ A₂ : Term ts Kf} {τ : FiniteTraceCat ts} :
      (∀ i, s ≠ .uc i) → s ≠ .prop →
      Conv A₁ (.knowTy (Term.quoteTrace τ.trace)) →
      Conv A₂ (.knowTy (Term.quoteTrace τ.trace)) →
      SemTyLayer s lower A₁ A₂ (knowPER τ)
  | sort {A₁ A₂ : Term ts Kf} {s₀ : UniverseSort} (hmem : SortMem s₀ s) :
      Conv A₁ (.sort s₀) → Conv A₂ (.sort s₀) →
      SemTyLayer s lower A₁ A₂
        (fun X₁ X₂ ↦ ∃ R, lower s₀.rank (sortMem_rank_lt hmem) X₁ X₂ R)
  | pi {C₁ C₂ A₁ A₂ B₁ B₂ : Term ts Kf} {RA : Term ts Kf → Term ts Kf → Prop}
      {RB : Term ts Kf → Term ts Kf → Term ts Kf → Prop} :
      Conv C₁ (.pi A₁ B₁) → Conv C₂ (.pi A₂ B₂) →
      SemTyLayer s lower A₁ A₂ RA →
      (∀ a₁ a₂, RA a₁ a₂ →
        SemTyLayer s lower (Term.subst0 B₁ a₁) (Term.subst0 B₂ a₂) (RB a₁)) →
      (∀ a₁ a₂, RA a₁ a₂ → RB a₁ = RB a₂) →
      SemTyLayer s lower C₁ C₂ (piPER RA RB)
  | pi_uc0_prop {C₁ C₂ A₁ A₂ B₁ B₂ : Term ts Kf} {RA : Term ts Kf → Term ts Kf → Prop}
      {RB : Term ts Kf → Term ts Kf → Term ts Kf → Prop}
      (hs : s = .prop) :
      Conv C₁ (.pi A₁ B₁) → Conv C₂ (.pi A₂ B₂) →
      lower 0 (by rw [hs]; decide) A₁ A₂ RA →
      (∀ a₁ a₂, RA a₁ a₂ →
        SemTyLayer s lower (Term.subst0 B₁ a₁) (Term.subst0 B₂ a₂) (RB a₁)) →
      (∀ a₁ a₂, RA a₁ a₂ → RB a₁ = RB a₂) →
      SemTyLayer s lower C₁ C₂ (piPER RA RB)

/-- Semantic type interpretation indexed by rank `r : ℕ`, defined by strong recursion. -/
def SemTyAtRank (ts : TransitionSystem.{u}) (Kf : KnowledgePresheaf.{u, u} ts) :
    ℕ → SemTyRel ts Kf :=
  WellFounded.fix Nat.lt_wfRel.wf fun r rec ↦
    SemTyLayer (UniverseSort.ofRank r)
      (fun r' hr' ↦ rec r' (by rwa [UniverseSort.rank_ofRank] at hr'))

/-- Binary semantic type interpretation `SemTy s A₁ A₂ R` at universe sort `s`:
syntactic type terms `A₁` and `A₂` are equal semantic types at sort `s` denoting PER `R`. -/
@[expose] def SemTy (s : UniverseSort) : SemTyRel ts Kf :=
  SemTyAtRank ts Kf s.rank

/-- Unfolding equation connecting `SemTyAtRank r` with `SemTyLayer` on strictly smaller ranks. -/
theorem semTyAtRank_eq_layer (r : ℕ) :
    SemTyAtRank ts Kf r =
      SemTyLayer (UniverseSort.ofRank r) (fun r' _ ↦ SemTyAtRank ts Kf r') := by
  unfold SemTyAtRank
  conv_lhs => rw [WellFounded.fix_eq]

theorem semTyAtRank_iff_layer {r : ℕ} {A₁ A₂ : Term ts Kf}
    {R : Term ts Kf → Term ts Kf → Prop} :
    SemTyAtRank ts Kf r A₁ A₂ R ↔
      SemTyLayer (UniverseSort.ofRank r) (fun r' _ ↦ SemTyAtRank ts Kf r') A₁ A₂ R := by
  rw [semTyAtRank_eq_layer]

/-- Unfolding equation connecting `SemTy s` with `SemTyLayer` on strictly smaller ranks. -/
theorem semTy_eq_layer (s : UniverseSort) :
    SemTy (ts := ts) (Kf := Kf) s =
      SemTyLayer s (fun r' _ ↦ SemTyAtRank ts Kf r') := by
  unfold SemTy
  rw [semTyAtRank_eq_layer]
  have h := UniverseSort.ofRank_rank s
  generalize UniverseSort.ofRank s.rank = s' at h ⊢
  subst h
  rfl

theorem semTy_iff_layer {s : UniverseSort} {A₁ A₂ : Term ts Kf}
    {R : Term ts Kf → Term ts Kf → Prop} :
    SemTy s A₁ A₂ R ↔ SemTyLayer s (fun r' _ ↦ SemTyAtRank ts Kf r') A₁ A₂ R := by
  rw [semTy_eq_layer]

/-- Universe PER at sort `s₀`: two type terms are equivalent iff they denote a common PER
at sort `s₀`. -/
@[expose] def univPER (s₀ : UniverseSort) (X₁ X₂ : Term ts Kf) : Prop :=
  ∃ R, SemTy (ts := ts) (Kf := Kf) s₀ X₁ X₂ R

/-! ### Conversion Invariance, PER-ness, Symmetry, Transitivity, and Functionality -/

theorem semTyLayer_of_conv {s : UniverseSort}
    {lower : ∀ r' : ℕ, r' < s.rank → SemTyRel ts Kf}
    {A₁ A₁' A₂ A₂' : Term ts Kf} {R : Term ts Kf → Term ts Kf → Prop}
    (hc₁ : Conv A₁ A₁') (hc₂ : Conv A₂ A₂') (h : SemTyLayer s lower A₁ A₂ R) :
    SemTyLayer s lower A₁' A₂' R := by
  cases h with
  | stateTy hs h1 h2 =>
      exact .stateTy hs (.trans _ _ _ (.symm _ _ hc₁) h1) (.trans _ _ _ (.symm _ _ hc₂) h2)
  | eventTy hs h1 h2 =>
      exact .eventTy hs (.trans _ _ _ (.symm _ _ hc₁) h1) (.trans _ _ _ (.symm _ _ hc₂) h2)
  | natTy hs h1 h2 =>
      exact .natTy hs (.trans _ _ _ (.symm _ _ hc₁) h1) (.trans _ _ _ (.symm _ _ hc₂) h2)
  | bot hs h1 h2 =>
      exact .bot hs (.trans _ _ _ (.symm _ _ hc₁) h1) (.trans _ _ _ (.symm _ _ hc₂) h2)
  | stepTy hs h1 h2 =>
      exact .stepTy hs (.trans _ _ _ (.symm _ _ hc₁) h1) (.trans _ _ _ (.symm _ _ hc₂) h2)
  | finTraceTy hs h1 h2 =>
      exact .finTraceTy hs (.trans _ _ _ (.symm _ _ hc₁) h1) (.trans _ _ _ (.symm _ _ hc₂) h2)
  | extTy hs h1 h2 =>
      exact .extTy hs (.trans _ _ _ (.symm _ _ hc₁) h1) (.trans _ _ _ (.symm _ _ hc₂) h2)
  | knowTy h1 h2 ha1 ha2 =>
      exact .knowTy h1 h2 (.trans _ _ _ (.symm _ _ hc₁) ha1) (.trans _ _ _ (.symm _ _ hc₂) ha2)
  | sort hmem h1 h2 =>
      exact .sort hmem (.trans _ _ _ (.symm _ _ hc₁) h1) (.trans _ _ _ (.symm _ _ hc₂) h2)
  | pi h1 h2 hdom hcod hceq =>
      exact .pi (.trans _ _ _ (.symm _ _ hc₁) h1) (.trans _ _ _ (.symm _ _ hc₂) h2) hdom hcod hceq
  | pi_uc0_prop hs h1 h2 hdom hcod hceq =>
      exact .pi_uc0_prop hs (.trans _ _ _ (.symm _ _ hc₁) h1) (.trans _ _ _ (.symm _ _ hc₂) h2)
        hdom hcod hceq

theorem semTyAtRank_of_conv {r : ℕ} {A₁ A₁' A₂ A₂' : Term ts Kf}
    {R : Term ts Kf → Term ts Kf → Prop}
    (hc₁ : Conv A₁ A₁') (hc₂ : Conv A₂ A₂') (h : SemTyAtRank ts Kf r A₁ A₂ R) :
    SemTyAtRank ts Kf r A₁' A₂' R :=
  semTyAtRank_iff_layer.mpr (semTyLayer_of_conv hc₁ hc₂ (semTyAtRank_iff_layer.mp h))

theorem semTy_of_conv {s : UniverseSort} {A₁ A₁' A₂ A₂' : Term ts Kf}
    {R : Term ts Kf → Term ts Kf → Prop}
    (hc₁ : Conv A₁ A₁') (hc₂ : Conv A₂ A₂') (h : SemTy s A₁ A₂ R) :
    SemTy s A₁' A₂' R :=
  semTyAtRank_of_conv hc₁ hc₂ h

private def multiRed_head_tag : Term ts Kf → ℕ
  | .stateTy => 1 | .eventTy => 2 | .natTy => 3 | .bot => 4
  | .stepTy _ _ _ => 5 | .finTraceTy _ _ => 6 | .extTy _ _ => 7
  | .knowTy _ => 8 | .sort _ => 9 | .pi _ _ => 10 | _ => 0

private theorem multiRed_preserve_tag {t w : Term ts Kf} (h : MultiRed t w)
    (ht : multiRed_head_tag t ≠ 0) : multiRed_head_tag w = multiRed_head_tag t := by
  induction h with
  | refl => rfl
  | @tail b c _ hstep ih =>
      have hpos : multiRed_head_tag b ≠ 0 := by rw [ih]; exact ht
      cases hstep <;> simp only [multiRed_head_tag] at hpos ⊢ <;>
        first | exact ih | contradiction

private theorem conv_tag_eq {t u : Term ts Kf} (h : Conv t u)
    (ht : multiRed_head_tag t ≠ 0) (hu : multiRed_head_tag u ≠ 0) :
    multiRed_head_tag t = multiRed_head_tag u := by
  rcases conv_iff_joinable.mp h with ⟨w, hw1, hw2⟩
  exact (multiRed_preserve_tag hw1 ht).symm.trans (multiRed_preserve_tag hw2 hu)

private theorem conv_tag_ne_absurd {A₁ A₂ B₁ B₂ : Term ts Kf}
    (hA1 : Conv A₁ B₁) (hconv : Conv A₁ A₂) (hA2 : Conv A₂ B₂)
    (h1 : multiRed_head_tag B₁ ≠ 0) (h2 : multiRed_head_tag B₂ ≠ 0)
    (hne : multiRed_head_tag B₁ ≠ multiRed_head_tag B₂) : False :=
  hne (conv_tag_eq (.trans _ _ _ (.symm _ _ hA1) (.trans _ _ _ hconv hA2)) h1 h2)

/-- Simultaneous rank-stratified proof of:
1. every `SemTyAtRank` denotes a conversion-invariant PER,
2. `SemTyAtRank` is symmetric in its two type arguments, and
3. cross-sort transitivity and functionality of `SemTyAtRank`. -/
private theorem semTy_rank_props :
    ∀ m : ℕ,
      (∀ {r : ℕ}, r ≤ m →
        ∀ {A₁ A₂ : Term ts Kf} {R : Term ts Kf → Term ts Kf → Prop},
          SemTyAtRank ts Kf r A₁ A₂ R → IsConvPER R) ∧
      (∀ {r : ℕ}, r ≤ m →
        ∀ {A₁ A₂ : Term ts Kf} {R : Term ts Kf → Term ts Kf → Prop},
          SemTyAtRank ts Kf r A₁ A₂ R → SemTyAtRank ts Kf r A₂ A₁ R) ∧
      (∀ {r₁ r₂ : ℕ}, r₁ ≤ m → r₂ ≤ m →
        ∀ {A₁ A₂ A₂' A₃ : Term ts Kf} {R₁ R₂ : Term ts Kf → Term ts Kf → Prop},
          SemTyAtRank ts Kf r₁ A₁ A₂ R₁ → SemTyAtRank ts Kf r₂ A₂' A₃ R₂ →
          Conv A₂ A₂' → R₁ = R₂ ∧ SemTyAtRank ts Kf r₁ A₁ A₃ R₁) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihM =>
      have hPER : ∀ {r : ℕ}, r ≤ m →
          ∀ {A₁ A₂ : Term ts Kf} {R : Term ts Kf → Term ts Kf → Prop},
            SemTyAtRank ts Kf r A₁ A₂ R → IsConvPER R := by
        intro r hrm A₁ A₂ R h
        by_cases hlt : r < m
        · exact (ihM r hlt).1 (Nat.le_refl r) h
        · have hreq : r = m := by omega
          subst hreq
          have hr := UniverseSort.rank_ofRank r
          have hL := semTyAtRank_iff_layer.mp h
          clear h
          induction hL with
          | stateTy _ _ _ => exact isConvPER_statePER
          | eventTy _ _ _ => exact isConvPER_eventPER
          | natTy _ _ _ => exact isConvPER_natPER
          | bot _ _ _ => exact isConvPER_botPER
          | stepTy _ _ _ => exact isConvPER_stepPER _ _ _
          | finTraceTy _ _ _ => exact isConvPER_finTracePER _ _
          | extTy _ _ _ => exact isConvPER_extPER _ _
          | knowTy _ _ _ _ => exact isConvPER_knowPER _
          | sort hmem _ _ =>
              have hs0 := sortMem_rank_lt hmem
              rw [hr] at hs0
              refine ⟨?_, ?_, ?_⟩
              · intro X₁ X₂ ⟨R', hX⟩
                exact ⟨R', (ihM _ hs0).2.1 (Nat.le_refl _) hX⟩
              · intro X₁ X₂ X₃ ⟨R₁', h1⟩ ⟨_, h2⟩
                exact ⟨R₁', ((ihM _ hs0).2.2 (Nat.le_refl _) (Nat.le_refl _) h1 h2 (.refl _)).2⟩
              · intro X₁ X₁' X₂ hc ⟨R', hX⟩
                exact ⟨R', semTyAtRank_of_conv hc (.refl _) hX⟩
          | pi _ _ _ _ hceq ihdom ihcod =>
              exact isConvPER_piPER ihdom (fun a₁ a₂ ha ↦ ⟨ihcod a₁ a₂ ha, hceq a₁ a₂ ha⟩)
          | pi_uc0_prop hs _ _ hdom _ hceq ihcod =>
              have h0lt : 0 < r := by rw [← hr, hs]; decide
              exact isConvPER_piPER ((ihM 0 h0lt).1 (Nat.le_refl 0) hdom)
                (fun a₁ a₂ ha ↦ ⟨ihcod a₁ a₂ ha, hceq a₁ a₂ ha⟩)
      have hSymm : ∀ {r : ℕ}, r ≤ m →
          ∀ {A₁ A₂ : Term ts Kf} {R : Term ts Kf → Term ts Kf → Prop},
            SemTyAtRank ts Kf r A₁ A₂ R → SemTyAtRank ts Kf r A₂ A₁ R := by
        intro r hrm A₁ A₂ R h
        have hr := UniverseSort.rank_ofRank r
        have hL := semTyAtRank_iff_layer.mp h
        clear h
        apply semTyAtRank_iff_layer.mpr
        induction hL with
        | stateTy hs h1 h2 => exact .stateTy hs h2 h1
        | eventTy hs h1 h2 => exact .eventTy hs h2 h1
        | natTy hs h1 h2 => exact .natTy hs h2 h1
        | bot hs h1 h2 => exact .bot hs h2 h1
        | stepTy hs h1 h2 => exact .stepTy hs h2 h1
        | finTraceTy hs h1 h2 => exact .finTraceTy hs h2 h1
        | extTy hs h1 h2 => exact .extTy hs h2 h1
        | knowTy h1 h2 ha1 ha2 => exact .knowTy h1 h2 ha2 ha1
        | sort hmem h1 h2 => exact .sort hmem h2 h1
        | pi h1 h2 hdom _ hceq ihdom ihcod =>
            have hRA := hPER hrm (semTyAtRank_iff_layer.mpr hdom)
            exact .pi h2 h1 ihdom
              (fun a₁ a₂ ha ↦ by
                have hba := ihcod a₂ a₁ (hRA.symm ha)
                rw [hceq a₂ a₁ (hRA.symm ha)] at hba
                exact hba)
              hceq
        | pi_uc0_prop hs h1 h2 hdom _ hceq ihcod =>
            have hr1 : r = 1 := by rw [← hr, hs]; rfl
            have h0le : 0 ≤ m := Nat.zero_le m
            have h0lt : 0 < m := by omega
            have hRA := hPER h0le hdom
            exact .pi_uc0_prop hs h2 h1 ((ihM 0 h0lt).2.1 (Nat.le_refl 0) hdom)
              (fun a₁ a₂ ha ↦ by
                have hba := ihcod a₂ a₁ (hRA.symm ha)
                rw [hceq a₂ a₁ (hRA.symm ha)] at hba
                exact hba)
              hceq
      have hTrans : ∀ s : ℕ, ∀ {r₁ r₂ : ℕ}, r₁ ≤ m → r₂ ≤ m → r₁ + r₂ ≤ s →
          ∀ {A₁ A₂ A₂' A₃ : Term ts Kf} {R₁ R₂ : Term ts Kf → Term ts Kf → Prop},
            SemTyAtRank ts Kf r₁ A₁ A₂ R₁ → SemTyAtRank ts Kf r₂ A₂' A₃ R₂ →
            Conv A₂ A₂' → R₁ = R₂ ∧ SemTyAtRank ts Kf r₁ A₁ A₃ R₁ := by
        intro s
        induction s using Nat.strong_induction_on with
        | ind s ihS =>
            intro r₁ r₂ hr1m hr2m hsum A₁ A₂ A₂' A₃ R₁ R₂ h₁ h₂ hconv
            have hr1 := UniverseSort.rank_ofRank r₁
            have hr2 := UniverseSort.rank_ofRank r₂
            have h1L := semTyAtRank_iff_layer.mp h₁
            have h2L := semTyAtRank_iff_layer.mp h₂
            clear h₁ h₂
            suffices hres : R₁ = R₂ ∧
                SemTyLayer (UniverseSort.ofRank r₁) (fun r' _ ↦ SemTyAtRank ts Kf r') A₁ A₃ R₁ from
              ⟨hres.1, semTyAtRank_iff_layer.mpr hres.2⟩
            induction h1L generalizing A₂' A₃ R₂ with
            | stateTy hs1 hA1 hA2 =>
                cases h2L with
                | stateTy _ _ hA3 => exact ⟨rfl, .stateTy hs1 hA1 hA3⟩
                | eventTy _ h2a _ | natTy _ h2a _ | bot _ h2a _ | stepTy _ h2a _
                | finTraceTy _ h2a _ | extTy _ h2a _ | knowTy _ _ h2a _
                | sort _ h2a _ | pi h2a _ _ _ _ | pi_uc0_prop _ h2a _ _ _ _ =>
                    exact (conv_tag_ne_absurd hA2 hconv h2a
                      (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
                      (by simp [multiRed_head_tag])).elim
            | eventTy hs1 hA1 hA2 =>
                cases h2L with
                | eventTy _ _ hA3 => exact ⟨rfl, .eventTy hs1 hA1 hA3⟩
                | stateTy _ h2a _ | natTy _ h2a _ | bot _ h2a _ | stepTy _ h2a _
                | finTraceTy _ h2a _ | extTy _ h2a _ | knowTy _ _ h2a _
                | sort _ h2a _ | pi h2a _ _ _ _ | pi_uc0_prop _ h2a _ _ _ _ =>
                    exact (conv_tag_ne_absurd hA2 hconv h2a
                      (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
                      (by simp [multiRed_head_tag])).elim
            | natTy hs1 hA1 hA2 =>
                cases h2L with
                | natTy _ _ hA3 => exact ⟨rfl, .natTy hs1 hA1 hA3⟩
                | stateTy _ h2a _ | eventTy _ h2a _ | bot _ h2a _ | stepTy _ h2a _
                | finTraceTy _ h2a _ | extTy _ h2a _ | knowTy _ _ h2a _
                | sort _ h2a _ | pi h2a _ _ _ _ | pi_uc0_prop _ h2a _ _ _ _ =>
                    exact (conv_tag_ne_absurd hA2 hconv h2a
                      (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
                      (by simp [multiRed_head_tag])).elim
            | bot hs1 hA1 hA2 =>
                cases h2L with
                | bot _ _ hA3 => exact ⟨rfl, .bot hs1 hA1 hA3⟩
                | stateTy _ h2a _ | eventTy _ h2a _ | natTy _ h2a _ | stepTy _ h2a _
                | finTraceTy _ h2a _ | extTy _ h2a _ | knowTy _ _ h2a _
                | sort _ h2a _ | pi h2a _ _ _ _ | pi_uc0_prop _ h2a _ _ _ _ =>
                    exact (conv_tag_ne_absurd hA2 hconv h2a
                      (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
                      (by simp [multiRed_head_tag])).elim
            | stepTy hs1 hA1 hA2 =>
                cases h2L with
                | stepTy _ h2a hA3 =>
                    have hc := stepTy_conv_inj
                      (.trans _ _ _ (.symm _ _ hA2) (.trans _ _ _ hconv h2a))
                    have hσ1 := stateConst_conv_inj hc.1
                    have he := eventConst_conv_inj hc.2.1
                    have hσ2 := stateConst_conv_inj hc.2.2
                    subst hσ1; subst he; subst hσ2
                    exact ⟨rfl, .stepTy hs1 hA1 hA3⟩
                | stateTy _ h2a _ | eventTy _ h2a _ | natTy _ h2a _ | bot _ h2a _
                | finTraceTy _ h2a _ | extTy _ h2a _ | knowTy _ _ h2a _
                | sort _ h2a _ | pi h2a _ _ _ _ | pi_uc0_prop _ h2a _ _ _ _ =>
                    exact (conv_tag_ne_absurd hA2 hconv h2a
                      (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
                      (by simp [multiRed_head_tag])).elim
            | finTraceTy hs1 hA1 hA2 =>
                cases h2L with
                | finTraceTy _ h2a hA3 =>
                    have hc := finTraceTy_conv_inj
                      (.trans _ _ _ (.symm _ _ hA2) (.trans _ _ _ hconv h2a))
                    have h0 := stateConst_conv_inj hc.1
                    have h1 := stateConst_conv_inj hc.2
                    subst h0; subst h1
                    exact ⟨rfl, .finTraceTy hs1 hA1 hA3⟩
                | stateTy _ h2a _ | eventTy _ h2a _ | natTy _ h2a _ | bot _ h2a _
                | stepTy _ h2a _ | extTy _ h2a _ | knowTy _ _ h2a _
                | sort _ h2a _ | pi h2a _ _ _ _ | pi_uc0_prop _ h2a _ _ _ _ =>
                    exact (conv_tag_ne_absurd hA2 hconv h2a
                      (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
                      (by simp [multiRed_head_tag])).elim
            | extTy hs1 hA1 hA2 =>
                cases h2L with
                | extTy _ h2a hA3 =>
                    have hc := extTy_conv_inj
                      (.trans _ _ _ (.symm _ _ hA2) (.trans _ _ _ hconv h2a))
                    have h1 := finiteTraceObj_eq_of_quote_conv hc.1
                    have h2 := finiteTraceObj_eq_of_quote_conv hc.2
                    subst h1; subst h2
                    exact ⟨rfl, .extTy hs1 hA1 hA3⟩
                | stateTy _ h2a _ | eventTy _ h2a _ | natTy _ h2a _ | bot _ h2a _
                | stepTy _ h2a _ | finTraceTy _ h2a _ | knowTy _ _ h2a _
                | sort _ h2a _ | pi h2a _ _ _ _ | pi_uc0_prop _ h2a _ _ _ _ =>
                    exact (conv_tag_ne_absurd hA2 hconv h2a
                      (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
                      (by simp [multiRed_head_tag])).elim
            | knowTy hu1 hp1 hA1 hA2 =>
                cases h2L with
                | knowTy _ _ h2a hA3 =>
                    have hc := knowTy_conv_inj
                      (.trans _ _ _ (.symm _ _ hA2) (.trans _ _ _ hconv h2a))
                    have hτ := finiteTraceObj_eq_of_quote_conv hc
                    subst hτ
                    exact ⟨rfl, .knowTy hu1 hp1 hA1 hA3⟩
                | stateTy _ h2a _ | eventTy _ h2a _ | natTy _ h2a _ | bot _ h2a _
                | stepTy _ h2a _ | finTraceTy _ h2a _ | extTy _ h2a _
                | sort _ h2a _ | pi h2a _ _ _ _ | pi_uc0_prop _ h2a _ _ _ _ =>
                    exact (conv_tag_ne_absurd hA2 hconv h2a
                      (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
                      (by simp [multiRed_head_tag])).elim
            | sort hmem1 hA1 hA2 =>
                cases h2L with
                | sort hmem2 h2a hA3 =>
                    have hs := sort_conv_inj
                      (.trans _ _ _ (.symm _ _ hA2) (.trans _ _ _ hconv h2a))
                    subst hs
                    exact ⟨rfl, .sort hmem1 hA1 hA3⟩
                | stateTy _ h2a _ | eventTy _ h2a _ | natTy _ h2a _ | bot _ h2a _
                | stepTy _ h2a _ | finTraceTy _ h2a _ | extTy _ h2a _
                | knowTy _ _ h2a _ | pi h2a _ _ _ _ | pi_uc0_prop _ h2a _ _ _ _ =>
                    exact (conv_tag_ne_absurd hA2 hconv h2a
                      (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
                      (by simp [multiRed_head_tag])).elim
            | pi hA1 hA2 hdom1 hcod1 hceq1 ihdom ihcod =>
                have hRA1 := hPER hr1m (semTyAtRank_iff_layer.mpr hdom1)
                cases h2L with
                | pi h2a hA3 hdom2 hcod2 _ =>
                    rcases pi_conv_inj
                      (.trans _ _ _ (.symm _ _ hA2) (.trans _ _ _ hconv h2a)) with ⟨hdomC, hcodC⟩
                    rcases ihdom hdomC hdom2 with ⟨hRAeq, hdom13⟩
                    subst hRAeq
                    have hstep : ∀ a₁ a₃, _ →
                        _ = _ ∧
                          SemTyLayer (UniverseSort.ofRank r₁) (fun r' _ ↦ SemTyAtRank ts Kf r')
                            (Term.subst0 _ a₁) (Term.subst0 _ a₃) _ := fun a₁ a₃ ha ↦
                      ihcod a₁ a₁ (hRA1.refl_left ha) (conv_subst0 hcodC (.refl _))
                        (hcod2 a₁ a₃ ha)
                    refine ⟨?_, .pi hA1 hA3 hdom13 (fun a₁ a₃ ha ↦ (hstep a₁ a₃ ha).2) hceq1⟩
                    funext f₁ f₂
                    apply propext
                    constructor
                    · intro hf a₁ a₂ ha
                      rw [← (hstep a₁ a₂ ha).1]
                      exact hf a₁ a₂ ha
                    · intro hf a₁ a₂ ha
                      rw [(hstep a₁ a₂ ha).1]
                      exact hf a₁ a₂ ha
                | pi_uc0_prop hs2 h2a hA3 hdom2 hcod2 _ =>
                    rcases pi_conv_inj
                      (.trans _ _ _ (.symm _ _ hA2) (.trans _ _ _ hconv h2a)) with ⟨hdomC, hcodC⟩
                    have hr2val : r₂ = 1 := by rw [← hr2, hs2]; rfl
                    have hdom1' : SemTyAtRank ts Kf r₁ _ _ _ := semTyAtRank_iff_layer.mpr hdom1
                    rcases ihS (r₁ + 0) (by omega) hr1m (Nat.zero_le m) (Nat.le_refl _)
                      hdom1' hdom2 hdomC with ⟨hRAeq, hdom13'⟩
                    subst hRAeq
                    have hstep : ∀ a₁ a₃, _ →
                        _ = _ ∧
                          SemTyLayer (UniverseSort.ofRank r₁) (fun r' _ ↦ SemTyAtRank ts Kf r')
                            (Term.subst0 _ a₁) (Term.subst0 _ a₃) _ := fun a₁ a₃ ha ↦
                      ihcod a₁ a₁ (hRA1.refl_left ha) (conv_subst0 hcodC (.refl _))
                        (hcod2 a₁ a₃ ha)
                    refine ⟨?_, .pi hA1 hA3 (semTyAtRank_iff_layer.mp hdom13')
                      (fun a₁ a₃ ha ↦ (hstep a₁ a₃ ha).2) hceq1⟩
                    funext f₁ f₂
                    apply propext
                    constructor
                    · intro hf a₁ a₂ ha
                      rw [← (hstep a₁ a₂ ha).1]
                      exact hf a₁ a₂ ha
                    · intro hf a₁ a₂ ha
                      rw [(hstep a₁ a₂ ha).1]
                      exact hf a₁ a₂ ha
                | stateTy _ h2a _ | eventTy _ h2a _ | natTy _ h2a _ | bot _ h2a _
                | stepTy _ h2a _ | finTraceTy _ h2a _ | extTy _ h2a _
                | knowTy _ _ h2a _ | sort _ h2a _ =>
                    exact (conv_tag_ne_absurd hA2 hconv h2a
                      (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
                      (by simp [multiRed_head_tag])).elim
            | pi_uc0_prop hs1 hA1 hA2 hdom1 hcod1 hceq1 ihcod =>
                have hr1val : r₁ = 1 := by rw [← hr1, hs1]; rfl
                have hRA1 := hPER (Nat.zero_le m) hdom1
                cases h2L with
                | pi h2a hA3 hdom2 hcod2 _ =>
                    rcases pi_conv_inj
                      (.trans _ _ _ (.symm _ _ hA2) (.trans _ _ _ hconv h2a)) with ⟨hdomC, hcodC⟩
                    have hdom2' : SemTyAtRank ts Kf r₂ _ _ _ := semTyAtRank_iff_layer.mpr hdom2
                    rcases ihS (0 + r₂) (by omega) (Nat.zero_le m) hr2m (Nat.le_refl _)
                      hdom1 hdom2' hdomC with ⟨hRAeq, hdom13⟩
                    subst hRAeq
                    have hstep : ∀ a₁ a₃, _ →
                        _ = _ ∧
                          SemTyLayer (UniverseSort.ofRank r₁) (fun r' _ ↦ SemTyAtRank ts Kf r')
                            (Term.subst0 _ a₁) (Term.subst0 _ a₃) _ := fun a₁ a₃ ha ↦
                      ihcod a₁ a₁ (hRA1.refl_left ha) (conv_subst0 hcodC (.refl _))
                        (hcod2 a₁ a₃ ha)
                    refine ⟨?_, .pi_uc0_prop hs1 hA1 hA3 hdom13
                      (fun a₁ a₃ ha ↦ (hstep a₁ a₃ ha).2) hceq1⟩
                    funext f₁ f₂
                    apply propext
                    constructor
                    · intro hf a₁ a₂ ha
                      rw [← (hstep a₁ a₂ ha).1]
                      exact hf a₁ a₂ ha
                    · intro hf a₁ a₂ ha
                      rw [(hstep a₁ a₂ ha).1]
                      exact hf a₁ a₂ ha
                | pi_uc0_prop hs2 h2a hA3 hdom2 hcod2 _ =>
                    rcases pi_conv_inj
                      (.trans _ _ _ (.symm _ _ hA2) (.trans _ _ _ hconv h2a)) with ⟨hdomC, hcodC⟩
                    rcases ihS 0 (by omega) (Nat.zero_le m) (Nat.zero_le m) (Nat.le_refl _)
                      hdom1 hdom2 hdomC with ⟨hRAeq, hdom13⟩
                    subst hRAeq
                    have hstep : ∀ a₁ a₃, _ →
                        _ = _ ∧
                          SemTyLayer (UniverseSort.ofRank r₁) (fun r' _ ↦ SemTyAtRank ts Kf r')
                            (Term.subst0 _ a₁) (Term.subst0 _ a₃) _ := fun a₁ a₃ ha ↦
                      ihcod a₁ a₁ (hRA1.refl_left ha) (conv_subst0 hcodC (.refl _))
                        (hcod2 a₁ a₃ ha)
                    refine ⟨?_, .pi_uc0_prop hs1 hA1 hA3 hdom13
                      (fun a₁ a₃ ha ↦ (hstep a₁ a₃ ha).2) hceq1⟩
                    funext f₁ f₂
                    apply propext
                    constructor
                    · intro hf a₁ a₂ ha
                      rw [← (hstep a₁ a₂ ha).1]
                      exact hf a₁ a₂ ha
                    · intro hf a₁ a₂ ha
                      rw [(hstep a₁ a₂ ha).1]
                      exact hf a₁ a₂ ha
                | stateTy _ h2a _ | eventTy _ h2a _ | natTy _ h2a _ | bot _ h2a _
                | stepTy _ h2a _ | finTraceTy _ h2a _ | extTy _ h2a _
                | knowTy _ _ h2a _ | sort _ h2a _ =>
                    exact (conv_tag_ne_absurd hA2 hconv h2a
                      (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
                      (by simp [multiRed_head_tag])).elim
      exact ⟨hPER, hSymm, fun {r₁ r₂} hr1m hr2m {_ _ _ _ _ _} h₁ h₂ hc ↦
        hTrans (r₁ + r₂) hr1m hr2m (Nat.le_refl _) h₁ h₂ hc⟩

/-- Every semantically valid type denotes a conversion-invariant PER. -/
theorem SemTy.isConvPER {s : UniverseSort} {A₁ A₂ : Term ts Kf}
    {R : Term ts Kf → Term ts Kf → Prop} (h : SemTy s A₁ A₂ R) : IsConvPER R :=
  (semTy_rank_props s.rank).1 (Nat.le_refl _) h

/-- Symmetry of `SemTy` in its two type arguments. -/
theorem SemTy.symm {s : UniverseSort} {A₁ A₂ : Term ts Kf}
    {R : Term ts Kf → Term ts Kf → Prop} (h : SemTy s A₁ A₂ R) : SemTy s A₂ A₁ R :=
  (semTy_rank_props s.rank).2.1 (Nat.le_refl _) h

/-- Cross-sort transitivity and functionality of `SemTy`. -/
theorem SemTy.trans_eq {s₁ s₂ : UniverseSort} {A₁ A₂ A₂' A₃ : Term ts Kf}
    {R₁ R₂ : Term ts Kf → Term ts Kf → Prop}
    (h₁ : SemTy s₁ A₁ A₂ R₁) (h₂ : SemTy s₂ A₂' A₃ R₂) (hc : Conv A₂ A₂') :
    R₁ = R₂ ∧ SemTy s₁ A₁ A₃ R₁ :=
  (semTy_rank_props (max s₁.rank s₂.rank)).2.2 (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    h₁ h₂ hc

/-- Cross-sort functionality of `SemTy`: convertible types denote the exact same PER
regardless of universe sort. -/
theorem semTy_functional {s₁ s₂ : UniverseSort} {A₁ A₂ A₂' A₃ : Term ts Kf}
    {R₁ R₂ : Term ts Kf → Term ts Kf → Prop}
    (h₁ : SemTy s₁ A₁ A₂ R₁) (h₂ : SemTy s₂ A₂' A₃ R₂) (hc : Conv A₂ A₂') : R₁ = R₂ :=
  (h₁.trans_eq h₂ hc).1

theorem SemTy.refl_left {s : UniverseSort} {A₁ A₂ : Term ts Kf}
    {R : Term ts Kf → Term ts Kf → Prop} (h : SemTy s A₁ A₂ R) : SemTy s A₁ A₁ R :=
  (h.trans_eq h.symm (.refl _)).2

theorem SemTy.refl_right {s : UniverseSort} {A₁ A₂ : Term ts Kf}
    {R : Term ts Kf → Term ts Kf → Prop} (h : SemTy s A₁ A₂ R) : SemTy s A₂ A₂ R :=
  (h.symm.trans_eq h (.refl _)).2

/-- `univPER s₀` is a conversion-invariant PER. -/
theorem isConvPER_univPER (s₀ : UniverseSort) :
    IsConvPER (univPER (ts := ts) (Kf := Kf) s₀) where
  symm := fun ⟨R, h⟩ ↦ ⟨R, h.symm⟩
  trans := fun ⟨R₁, h1⟩ ⟨_, h2⟩ ↦ ⟨R₁, (h1.trans_eq h2 (.refl _)).2⟩
  conv_left := fun hc ⟨R, h⟩ ↦ ⟨R, semTy_of_conv hc (.refl _) h⟩

/-! ### Inversion of `SemTy` on Dependent Products -/

/-- Inversion of `SemTy` on dependent product types `.pi A₁ B₁` and `.pi A₂ B₂`. -/
theorem semTy_pi_inv {s : UniverseSort} {A₁ A₂ B₁ B₂ : Term ts Kf}
    {R : Term ts Kf → Term ts Kf → Prop} (h : SemTy s (.pi A₁ B₁) (.pi A₂ B₂) R) :
    ∃ (sA : UniverseSort) (RA : Term ts Kf → Term ts Kf → Prop)
      (RB : Term ts Kf → Term ts Kf → Term ts Kf → Prop),
      R = piPER RA RB ∧ SemTy sA A₁ A₂ RA ∧
      (∀ a₁ a₂, RA a₁ a₂ → SemTy s (Term.subst0 B₁ a₁) (Term.subst0 B₂ a₂) (RB a₁)) ∧
      (∀ a₁ a₂, RA a₁ a₂ → RB a₁ = RB a₂) := by
  have hL := semTy_iff_layer.mp h
  cases hL with
  | pi h1 h2 hdom hcod hceq =>
      rcases pi_conv_inj h1 with ⟨hA1, hB1⟩
      rcases pi_conv_inj h2 with ⟨hA2, hB2⟩
      refine ⟨s, _, _, rfl, semTy_of_conv (.symm _ _ hA1) (.symm _ _ hA2)
        (semTy_iff_layer.mpr hdom), ?_, hceq⟩
      intro a₁ a₂ ha
      exact semTy_of_conv (conv_subst0 (.symm _ _ hB1) (.refl _))
        (conv_subst0 (.symm _ _ hB2) (.refl _)) (semTy_iff_layer.mpr (hcod a₁ a₂ ha))
  | pi_uc0_prop hs h1 h2 hdom hcod hceq =>
      rcases pi_conv_inj h1 with ⟨hA1, hB1⟩
      rcases pi_conv_inj h2 with ⟨hA2, hB2⟩
      refine ⟨.uc 0, _, _, rfl, semTy_of_conv (.symm _ _ hA1) (.symm _ _ hA2) hdom, ?_, hceq⟩
      intro a₁ a₂ ha
      exact semTy_of_conv (conv_subst0 (.symm _ _ hB1) (.refl _))
        (conv_subst0 (.symm _ _ hB2) (.refl _)) (semTy_iff_layer.mpr (hcod a₁ a₂ ha))
  | stateTy _ h1 _ | eventTy _ h1 _ | natTy _ h1 _ | bot _ h1 _ | stepTy _ h1 _
  | finTraceTy _ h1 _ | extTy _ h1 _ | knowTy _ _ h1 _ | sort _ h1 _ =>
      exact (conv_tag_ne_absurd (.refl _) (.refl _) h1
        (by simp [multiRed_head_tag]) (by simp [multiRed_head_tag])
        (by simp [multiRed_head_tag])).elim

/-! ### Cumulativity Across Universe Sorts -/

/-- Partial order of universe cumulativity matching `PiRule`:
`uc i ≤ uc j` (`i ≤ j`), `uc i ≤ typeL j` (`i ≤ j`), `prop ≤ typeL j`,
`typeL i ≤ typeL j` (`i ≤ j`), and reflexivity. -/
@[expose] def SortLe : UniverseSort → UniverseSort → Prop
  | .uc i, .uc j => i ≤ j
  | .uc i, .typeL j => i ≤ j
  | .prop, .prop => True
  | .prop, .typeL _ => True
  | .typeL i, .typeL j => i ≤ j
  | _, _ => False

theorem sortLe_refl (s : UniverseSort) : SortLe s s := by
  cases s <;> simp only [SortLe, Nat.le_refl]

theorem sortLe_uc0_next (s : UniverseSort) : SortLe (.uc 0) s.next := by
  cases s with
  | uc i => exact Nat.zero_le (i + 1)
  | typeL i => exact Nat.zero_le (i + 1)
  | prop => exact Nat.zero_le 0

theorem sortLe_of_sortMem {s₀ s₁ s₂ : UniverseSort} (hm : SortMem s₀ s₁) (hle : SortLe s₁ s₂) :
    SortMem s₀ s₂ := by
  cases s₀ <;> cases s₁ <;> cases s₂ <;>
    simp only [SortMem, SortLe] at hm hle ⊢ <;> omega

private theorem semTy_cumul_aux :
    ∀ r : ℕ, ∀ {s₁ s₂ : UniverseSort}, s₁.rank = r → SortLe s₁ s₂ →
      ∀ {A₁ A₂ : Term ts Kf} {R : Term ts Kf → Term ts Kf → Prop},
        SemTy s₁ A₁ A₂ R → SemTy s₂ A₁ A₂ R := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ihRank =>
      intro s₁ s₂ hr hle A₁ A₂ R h
      have hL := semTy_iff_layer.mp h
      clear h
      apply semTy_iff_layer.mpr
      induction hL with
      | stateTy hs h1 h2 =>
          have hs2 : s₂ ≠ .prop := by
            cases s₁ <;> cases s₂ <;> simp only [SortLe] at hle <;> simp_all
          exact .stateTy hs2 h1 h2
      | eventTy hs h1 h2 =>
          have hs2 : s₂ ≠ .prop := by
            cases s₁ <;> cases s₂ <;> simp only [SortLe] at hle <;> simp_all
          exact .eventTy hs2 h1 h2
      | natTy hs h1 h2 =>
          have hs2 : s₂ ≠ .prop := by
            cases s₁ <;> cases s₂ <;> simp only [SortLe] at hle <;> simp_all
          exact .natTy hs2 h1 h2
      | bot hs h1 h2 =>
          have hs2 : ∀ i, s₂ ≠ .uc i := by
            intro i; cases s₁ <;> cases s₂ <;> simp only [SortLe] at hle <;> simp_all
          exact .bot hs2 h1 h2
      | stepTy hs h1 h2 =>
          have hs2 : s₂ ≠ .prop := by
            cases s₁ <;> cases s₂ <;> simp only [SortLe] at hle <;> simp_all
          exact .stepTy hs2 h1 h2
      | finTraceTy hs h1 h2 =>
          have hs2 : s₂ ≠ .prop := by
            cases s₁ <;> cases s₂ <;> simp only [SortLe] at hle <;> simp_all
          exact .finTraceTy hs2 h1 h2
      | extTy hs h1 h2 =>
          have hs2 : s₂ ≠ .prop := by
            cases s₁ <;> cases s₂ <;> simp only [SortLe] at hle <;> simp_all
          exact .extTy hs2 h1 h2
      | knowTy h1 h2 ha1 ha2 =>
          have hu2 : ∀ i, s₂ ≠ .uc i := by
            intro i; cases s₁ <;> cases s₂ <;> simp only [SortLe] at hle <;> simp_all
          have hp2 : s₂ ≠ .prop := by
            cases s₁ <;> cases s₂ <;> simp only [SortLe] at hle <;> simp_all
          exact .knowTy hu2 hp2 ha1 ha2
      | sort hmem h1 h2 => exact .sort (sortLe_of_sortMem hmem hle) h1 h2
      | pi h1 h2 _ _ hceq ihdom ihcod =>
          exact .pi h1 h2 ihdom (fun a₁ a₂ ha ↦ ihcod a₁ a₂ ha) hceq
      | pi_uc0_prop hs h1 h2 hdom _ hceq ihcod =>
          subst hs
          cases s₂ with
          | uc _ => simp only [SortLe] at hle
          | prop =>
              exact .pi_uc0_prop rfl h1 h2 hdom (fun a₁ a₂ ha ↦ ihcod a₁ a₂ ha) hceq
          | typeL j =>
              have hr0 : (UniverseSort.uc 0).rank < r := by
                rw [← hr]; decide
              have hdom' : SemTy (.typeL j) _ _ _ :=
                ihRank (UniverseSort.uc 0).rank hr0 (s₂ := .typeL j) rfl (Nat.zero_le j) hdom
              exact .pi h1 h2 (semTy_iff_layer.mp hdom') (fun a₁ a₂ ha ↦ ihcod a₁ a₂ ha) hceq

theorem semTy_cumul {s₁ s₂ : UniverseSort} {A₁ A₂ : Term ts Kf}
    {R : Term ts Kf → Term ts Kf → Prop} (hle : SortLe s₁ s₂) (h : SemTy s₁ A₁ A₂ R) :
    SemTy s₂ A₁ A₂ R :=
  semTy_cumul_aux s₁.rank rfl hle h

theorem semTy_pi_of_piRule {s₁ s₂ s₃ : UniverseSort} {A₁ A₂ B₁ B₂ : Term ts Kf}
    {RA : Term ts Kf → Term ts Kf → Prop}
    {RB : Term ts Kf → Term ts Kf → Term ts Kf → Prop}
    (hr : PiRule s₁ s₂ s₃)
    (hA : SemTy s₁ A₁ A₂ RA)
    (hB : ∀ a₁ a₂, RA a₁ a₂ → SemTy s₂ (Term.subst0 B₁ a₁) (Term.subst0 B₂ a₂) (RB a₁))
    (hBeq : ∀ a₁ a₂, RA a₁ a₂ → RB a₁ = RB a₂) :
    SemTy s₃ (.pi A₁ B₁) (.pi A₂ B₂) (piPER RA RB) := by
  cases hr with
  | uc_uc i j =>
      have hA' := semTy_cumul (s₁ := .uc i) (s₂ := .uc (max i j)) (Nat.le_max_left i j) hA
      exact semTy_iff_layer.mpr (.pi (.refl _) (.refl _) (semTy_iff_layer.mp hA')
        (fun a₁ a₂ ha ↦ semTy_iff_layer.mp
          (semTy_cumul (s₁ := .uc j) (s₂ := .uc (max i j)) (Nat.le_max_right i j)
            (hB a₁ a₂ ha)))
        hBeq)
  | typeL_typeL i j =>
      have hA' := semTy_cumul (s₁ := .typeL i) (s₂ := .typeL (max i j)) (Nat.le_max_left i j) hA
      exact semTy_iff_layer.mpr (.pi (.refl _) (.refl _) (semTy_iff_layer.mp hA')
        (fun a₁ a₂ ha ↦ semTy_iff_layer.mp
          (semTy_cumul (s₁ := .typeL j) (s₂ := .typeL (max i j)) (Nat.le_max_right i j)
            (hB a₁ a₂ ha)))
        hBeq)
  | prop_prop =>
      exact semTy_iff_layer.mpr (.pi (.refl _) (.refl _) (semTy_iff_layer.mp hA)
        (fun a₁ a₂ ha ↦ semTy_iff_layer.mp (hB a₁ a₂ ha)) hBeq)
  | uc_typeL i j =>
      have hA' := semTy_cumul (s₁ := .uc i) (s₂ := .typeL (max i j)) (Nat.le_max_left i j) hA
      exact semTy_iff_layer.mpr (.pi (.refl _) (.refl _) (semTy_iff_layer.mp hA')
        (fun a₁ a₂ ha ↦ semTy_iff_layer.mp
          (semTy_cumul (s₁ := .typeL j) (s₂ := .typeL (max i j)) (Nat.le_max_right i j)
            (hB a₁ a₂ ha)))
        hBeq)
  | uc0_prop =>
      exact semTy_iff_layer.mpr (.pi_uc0_prop rfl (.refl _) (.refl _) hA
        (fun a₁ a₂ ha ↦ semTy_iff_layer.mp (hB a₁ a₂ ha)) hBeq)
  | prop_typeL j =>
      have hA' := semTy_cumul (s₁ := .prop) (s₂ := .typeL j) trivial hA
      exact semTy_iff_layer.mpr (.pi (.refl _) (.refl _) (semTy_iff_layer.mp hA')
        (fun a₁ a₂ ha ↦ semTy_iff_layer.mp (hB a₁ a₂ ha)) hBeq)

end EvalAndPER

end Papers.arxiv_2604_22530
