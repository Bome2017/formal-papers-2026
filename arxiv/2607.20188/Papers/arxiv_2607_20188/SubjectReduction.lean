module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Urciuoli, "A Machine-checked
   Proof of Consistency for Impredicative Pure Type Systems", arXiv:2607.20188,
   https://arxiv.org/abs/2607.20188v1, DOI: https://doi.org/10.4204/EPTCS.449.15 (EPTCS 449,
   2026, pp. 239-257). Original paper copyright (c) 2026 Sebastián Urciuoli (© S. Urciuoli),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20188.Confluence
public import Papers.arxiv_2607_20188.Typing

/-!
# Product Injectivity and Subject Reduction for Pure Type Systems

This module formalizes under standard Lean axioms product injectivity under $\beta$-conversion
and the Subject Reduction metatheorem for Pure Type Systems (PTS) presented with Stoughton's
simultaneous capture-avoiding substitutions over a denumerable variable type.

Following the McKinna–Pollack approach used in Urciuoli's development, $\beta$-reduction is made
reflexive on $\lambda$-terms (`ReflBetaStep`) and lifted pointwise to typing contexts
(`ReflBetaStepCtx`) so that single-step reductions in binder domains propagate cleanly between
subjects and contexts during simultaneous structural induction on context-validity (`ValidCtx`) and
typing (`HasType`) derivations. From the simultaneous theorem we derive single-step, parallel,
many-step, and context-many-step Subject Reduction corollaries, together with preservation of
typing under forward $\beta$-reduction in the assigned type.

## Main declarations

* `Papers.arxiv_2607_20188.product_injectivity`: Injectivity of dependent product types
  $\Pi[x_1 : A_1] B_1 \simeq_\beta \Pi[x_2 : A_2] B_2$ in the domain and freshly opened codomain.
* `Papers.arxiv_2607_20188.betaConv_unarySub_of_betaConv_pi`,
  `Papers.arxiv_2607_20188.betaConv_pi_same_iff`: Substitution compatibility of product
  injectivity for arbitrary convertible arguments and same-binder characterization.
* `Papers.arxiv_2607_20188.ReflBetaStep`, `Papers.arxiv_2607_20188.ReflBetaStepCtx`:
  Reflexive one-step $\beta$-reduction $M \rightarrow_{\beta_=} N$ on $\lambda$-terms and its
  pointwise extension $\Gamma \rightarrow\rightarrow_{\beta_=} \Delta$ to typing contexts.
* `Papers.arxiv_2607_20188.subject_reduction_ctx`,
  `Papers.arxiv_2607_20188.subject_reduction`: Preservation of context validity and typing
  derivations under reflexive one-step $\beta$-reduction of contexts and subjects.
* `Papers.arxiv_2607_20188.subject_reduction_betaStep`,
  `Papers.arxiv_2607_20188.subject_reduction_parallelRed`,
  `Papers.arxiv_2607_20188.subject_reduction_manyStep`: Single-step, parallel, and many-step
  Subject Reduction corollaries in a fixed typing context.
* `Papers.arxiv_2607_20188.ManyStepBetaCtx`,
  `Papers.arxiv_2607_20188.subject_reduction_ctx_manyStep`,
  `Papers.arxiv_2607_20188.subject_reduction_manyStep_ctx`: Pointwise many-step context
  $\beta$-reduction and preservation of context validity and typing under combined many-step
  context and subject reductions.
* `Papers.arxiv_2607_20188.hasType_type_of_betaStep`,
  `Papers.arxiv_2607_20188.hasType_type_of_manyStepBeta`: Unconditional preservation of typing
  when the assigned type reduces via one-step or many-step $\beta$-reduction.

## Source correspondence

* `main.tex`, Section 4.1 ("The Proof of Subject Reduction"):
  `ReflBetaStep` (`_→β₌_`), `ReflBetaStepCtx` (`_→→β₌_`).
* `\label{lemma:productInjectivity}` (Lemma 12): `product_injectivity`.
* `\label{theo:sr}`, `\label{theo:sr1}` (Theorem 2(i)): `subject_reduction_ctx`.
* `\label{theo:sr}`, `\label{theo:sr2}` (Theorem 2(ii)): `subject_reduction`,
  `subject_reduction_betaStep`, `subject_reduction_manyStep`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20188

/-! ### Product Injectivity under $\beta$-Conversion -/

section ProductInjectivity

variable {𝒞 𝒱 : Type*} [Denumerable 𝒱]

/-- Product Injectivity: if $\Pi[x_1 : A_1] B_1 \simeq_\beta \Pi[x_2 : A_2] B_2$, then the domains
are $\beta$-convertible ($A_1 \simeq_\beta A_2$) and for every variable `y` the opened codomains
are $\beta$-convertible ($B_1[x_1 := \mathsf{v}\ y] \simeq_\beta B_2[x_2 := \mathsf{v}\ y]$). -/
theorem product_injectivity {x₁ x₂ : 𝒱} {A₁ A₂ B₁ B₂ : Term 𝒞 𝒱}
    (h : BetaConv (.pi x₁ A₁ B₁) (.pi x₂ A₂ B₂)) :
    BetaConv A₁ A₂ ∧ ∀ y : 𝒱, BetaConv (unarySub B₁ x₁ (.var y)) (unarySub B₂ x₂ (.var y)) := by
  obtain ⟨C₁, C₂, h₁, h₂, hα⟩ := church_rosser_conv h
  obtain ⟨A₁', B₁', rfl, hA₁, hB₁⟩ := manyStepBeta_pi_inversion h₁
  obtain ⟨A₂', B₂', rfl, hA₂, hB₂⟩ := manyStepBeta_pi_inversion h₂
  rcases alphaConv_pi_iff.mp hα with ⟨x₂', A₂'', B₂'', y', hEq, hαA, hy₁, hy₂, heq⟩
  injection hEq with hx₂ hA₂'' hB₂''
  subst hx₂ hA₂'' hB₂''
  refine ⟨(BetaConv.of_manyStepBeta hA₁).trans
    ((BetaConv.of_alphaConv hαA).trans (BetaConv.of_manyStepBeta hA₂).symm), fun y ↦ ?_⟩
  have hsub_eq : unarySub B₁' x₁ (.var y) = unarySub B₂' x₂ (.var y) :=
    unarySub_eq_of_alphaConv_binder hy₁ hy₂ heq (.var y)
  exact (betaConv_unarySub (BetaConv.of_manyStepBeta hB₁) (.refl (.var y))).trans
    (hsub_eq ▸ (betaConv_unarySub (BetaConv.of_manyStepBeta hB₂) (.refl (.var y))).symm)

/-- Domain projection of product injectivity: $\Pi[x_1 : A_1] B_1 \simeq_\beta \Pi[x_2 : A_2] B_2$
implies $A_1 \simeq_\beta A_2$. -/
theorem betaConv_dom_of_betaConv_pi {x₁ x₂ : 𝒱} {A₁ A₂ B₁ B₂ : Term 𝒞 𝒱}
    (h : BetaConv (.pi x₁ A₁ B₁) (.pi x₂ A₂ B₂)) : BetaConv A₁ A₂ :=
  (product_injectivity h).1

/-- Substitution compatibility of product injectivity: if
$\Pi[x_1 : A_1] B_1 \simeq_\beta \Pi[x_2 : A_2] B_2$ and $N_1 \simeq_\beta N_2$, then
$B_1[x_1 := N_1] \simeq_\beta B_2[x_2 := N_2]$. -/
theorem betaConv_unarySub_of_betaConv_pi {x₁ x₂ : 𝒱} {A₁ A₂ B₁ B₂ N₁ N₂ : Term 𝒞 𝒱}
    (hpi : BetaConv (.pi x₁ A₁ B₁) (.pi x₂ A₂ B₂)) (hN : BetaConv N₁ N₂) :
    BetaConv (unarySub B₁ x₁ N₁) (unarySub B₂ x₂ N₂) := by
  obtain ⟨_, hcod⟩ := product_injectivity hpi
  let z := chiPrime (removeVar x₁ (fv B₁) ++ removeVar x₂ (fv B₂))
  have hnot := chiPrime_not_mem (removeVar x₁ (fv B₁) ++ removeVar x₂ (fv B₂))
  have hz₁ : z ∉ removeVar x₁ (fv B₁) := fun hm ↦ hnot (List.mem_append_left _ hm)
  have hz₂ : z ∉ removeVar x₂ (fv B₂) := fun hm ↦ hnot (List.mem_append_right _ hm)
  have hstep : BetaConv (unarySub B₁ x₁ N₁) (unarySub B₂ x₂ N₁) := by
    have hsub := betaConv_sub (σ := updateSub idSub z N₁) (hcod z)
    rwa [← expand_upd hz₁, ← expand_upd hz₂, ← unarySub_def, ← unarySub_def] at hsub
  exact hstep.trans (betaConv_unarySub (.refl B₂) hN)

/-- Two dependent products sharing the same binder name `x` are $\beta$-convertible if and only if
their domains and codomain bodies are both $\beta$-convertible. -/
theorem betaConv_pi_same_iff {x : 𝒱} {A₁ A₂ B₁ B₂ : Term 𝒞 𝒱} :
    BetaConv (.pi x A₁ B₁) (.pi x A₂ B₂) ↔ BetaConv A₁ A₂ ∧ BetaConv B₁ B₂ := by
  refine ⟨fun h ↦ ⟨betaConv_dom_of_betaConv_pi h, ?_⟩, fun ⟨hA, hB⟩ ↦ BetaConv.pi hA hB⟩
  have hsub := betaConv_unarySub_of_betaConv_pi h (.refl (.var x))
  rw [unarySub_self_var_sub, unarySub_self_var_sub] at hsub
  exact (BetaConv.of_alphaConv (alphaConv_sub_idSub B₁)).symm.trans
    (hsub.trans (BetaConv.of_alphaConv (alphaConv_sub_idSub B₂)))

end ProductInjectivity

/-! ### Reflexive One-Step $\beta$-Reduction on Terms and Contexts -/

section ReflexiveBeta

variable {𝒞 𝒱 : Type*} [Denumerable 𝒱]

/-- Reflexive one-step $\beta$-reduction $M \rightarrow_{\beta_=} N$ on PTS $\lambda$-terms,
holding when `M` and `N` are syntactically identical or `M` reduces to `N` in a single
$\beta$-step. -/
def ReflBetaStep (M N : Term 𝒞 𝒱) : Prop :=
  M = N ∨ BetaStep M N

/-- Definitional unfolding of `ReflBetaStep`. -/
lemma reflBetaStep_def (M N : Term 𝒞 𝒱) :
    ReflBetaStep M N ↔ M = N ∨ BetaStep M N := Iff.rfl

/-- Logical characterization of `ReflBetaStep` as equality or `BetaStep`. -/
@[simp, grind =]
lemma reflBetaStep_iff {M N : Term 𝒞 𝒱} :
    ReflBetaStep M N ↔ M = N ∨ BetaStep M N := Iff.rfl

/-- Reflexivity of `ReflBetaStep`. -/
theorem ReflBetaStep.refl (M : Term 𝒞 𝒱) : ReflBetaStep M M := Or.inl rfl

/-- Embedding of syntactic equality into `ReflBetaStep`. -/
theorem ReflBetaStep.of_eq {M N : Term 𝒞 𝒱} (h : M = N) : ReflBetaStep M N := Or.inl h

/-- Embedding of one-step $\beta$-reduction into `ReflBetaStep`. -/
theorem ReflBetaStep.of_betaStep {M N : Term 𝒞 𝒱} (h : BetaStep M N) : ReflBetaStep M N :=
  Or.inr h

/-- Embedding of `ReflBetaStep` into $\beta$-conversion `BetaConv`. -/
theorem BetaConv.of_reflBetaStep {M N : Term 𝒞 𝒱} (h : ReflBetaStep M N) : BetaConv M N :=
  h.elim (fun heq ↦ heq ▸ .refl M) BetaConv.of_betaStep

/-- Embedding of `ReflBetaStep` into many-step $\beta$-reduction `ManyStepBeta`. -/
theorem ManyStepBeta.of_reflBetaStep {M N : Term 𝒞 𝒱} (h : ReflBetaStep M N) : ManyStepBeta M N :=
  h.elim (fun heq ↦ heq ▸ .refl M) ManyStepBeta.single

/-- Embedding of `ReflBetaStep` into parallel $\beta$-reduction `ParallelRed`. -/
theorem ParallelRed.of_reflBetaStep {M N : Term 𝒞 𝒱} (h : ReflBetaStep M N) : ParallelRed M N :=
  h.elim (fun heq ↦ heq ▸ .refl M) parallelRed_of_betaStep

/-- Reflexive one-step $\beta$-reduction never introduces new free variables. -/
theorem fv_subset_of_reflBetaStep {M N : Term 𝒞 𝒱} (h : ReflBetaStep M N) {z : 𝒱}
    (hz : z ∈ fv N) : z ∈ fv M :=
  h.elim (fun heq ↦ heq ▸ hz) (fun hs ↦ fv_subset_of_betaStep hs hz)

/-- Congruence of `ReflBetaStep` in the function position of an application. -/
theorem ReflBetaStep.app_left {M M' : Term 𝒞 𝒱} (N : Term 𝒞 𝒱) (h : ReflBetaStep M M') :
    ReflBetaStep (.app M N) (.app M' N) :=
  h.elim (fun heq ↦ heq ▸ .refl _) (fun hs ↦ .of_betaStep (.app_left hs))

/-- Congruence of `ReflBetaStep` in the argument position of an application. -/
theorem ReflBetaStep.app_right (M : Term 𝒞 𝒱) {N N' : Term 𝒞 𝒱} (h : ReflBetaStep N N') :
    ReflBetaStep (.app M N) (.app M N') :=
  h.elim (fun heq ↦ heq ▸ .refl _) (fun hs ↦ .of_betaStep (.app_right hs))

/-- Congruence of `ReflBetaStep` in the domain of a $\lambda$-abstraction. -/
theorem ReflBetaStep.lam_dom (x : 𝒱) {A A' : Term 𝒞 𝒱} (M : Term 𝒞 𝒱) (h : ReflBetaStep A A') :
    ReflBetaStep (.lam x A M) (.lam x A' M) :=
  h.elim (fun heq ↦ heq ▸ .refl _) (fun hs ↦ .of_betaStep (.lam_dom hs))

/-- Congruence of `ReflBetaStep` in the body of a $\lambda$-abstraction. -/
theorem ReflBetaStep.lam_body (x : 𝒱) (A : Term 𝒞 𝒱) {M M' : Term 𝒞 𝒱} (h : ReflBetaStep M M') :
    ReflBetaStep (.lam x A M) (.lam x A M') :=
  h.elim (fun heq ↦ heq ▸ .refl _) (fun hs ↦ .of_betaStep (.lam_body hs))

/-- Congruence of `ReflBetaStep` in the domain of a $\Pi$-type. -/
theorem ReflBetaStep.pi_dom (x : 𝒱) {A A' : Term 𝒞 𝒱} (B : Term 𝒞 𝒱) (h : ReflBetaStep A A') :
    ReflBetaStep (.pi x A B) (.pi x A' B) :=
  h.elim (fun heq ↦ heq ▸ .refl _) (fun hs ↦ .of_betaStep (.pi_dom hs))

/-- Congruence of `ReflBetaStep` in the codomain of a $\Pi$-type. -/
theorem ReflBetaStep.pi_body (x : 𝒱) (A : Term 𝒞 𝒱) {B B' : Term 𝒞 𝒱} (h : ReflBetaStep B B') :
    ReflBetaStep (.pi x A B) (.pi x A B') :=
  h.elim (fun heq ↦ heq ▸ .refl _) (fun hs ↦ .of_betaStep (.pi_body hs))

/-- Pointwise extension $\Gamma \rightarrow\rightarrow_{\beta_=} \Delta$ of reflexive one-step
$\beta$-reduction to typing contexts, preserving declared variable names and reducing each binding
type in at most one $\beta$-step. -/
def ReflBetaStepCtx (Γ Δ : Ctx 𝒞 𝒱) : Prop :=
  List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ ReflBetaStep p.2 q.2) Γ Δ

/-- Definitional unfolding of `ReflBetaStepCtx`. -/
lemma reflBetaStepCtx_def (Γ Δ : Ctx 𝒞 𝒱) :
    ReflBetaStepCtx Γ Δ ↔ List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ ReflBetaStep p.2 q.2) Γ Δ :=
  Iff.rfl

/-- Inversion of `ReflBetaStepCtx` with the empty context on the left. -/
@[simp, grind =]
theorem reflBetaStepCtx_nil_iff {Δ : Ctx 𝒞 𝒱} :
    ReflBetaStepCtx ([] : Ctx 𝒞 𝒱) Δ ↔ Δ = [] :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil⟩

/-- Inversion of `ReflBetaStepCtx` with the empty context on the right. -/
@[simp, grind =]
theorem reflBetaStepCtx_nil_right_iff {Γ : Ctx 𝒞 𝒱} :
    ReflBetaStepCtx Γ ([] : Ctx 𝒞 𝒱) ↔ Γ = [] :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil⟩

/-- Inversion of `ReflBetaStepCtx` on two extended contexts. -/
@[simp, grind =]
theorem reflBetaStepCtx_cons_iff {x y : 𝒱} {A B : Term 𝒞 𝒱} {Γ Δ : Ctx 𝒞 𝒱} :
    ReflBetaStepCtx ((x, A) :: Γ) ((y, B) :: Δ) ↔
      x = y ∧ ReflBetaStep A B ∧ ReflBetaStepCtx Γ Δ :=
  ⟨fun h ↦ by cases h with | cons hp htl => exact ⟨hp.1, hp.2, htl⟩,
    fun ⟨hx, hAB, htl⟩ ↦ .cons ⟨hx, hAB⟩ htl⟩

/-- Left-cons inversion of `ReflBetaStepCtx` decomposing an arbitrary target context `Δ`. -/
theorem reflBetaStepCtx_cons_left_iff {x : 𝒱} {A : Term 𝒞 𝒱} {Γ Δ : Ctx 𝒞 𝒱} :
    ReflBetaStepCtx ((x, A) :: Γ) Δ ↔
      ∃ B Δ₀, Δ = (x, B) :: Δ₀ ∧ ReflBetaStep A B ∧ ReflBetaStepCtx Γ Δ₀ := by
  constructor
  · intro h
    cases h with
    | @cons _ q _ Δ₀ hp htl =>
      rcases q with ⟨y, B⟩
      rcases hp with ⟨rfl, hAB⟩
      exact ⟨B, Δ₀, rfl, hAB, htl⟩
  · rintro ⟨B, Δ₀, rfl, hAB, htl⟩
    exact .cons ⟨rfl, hAB⟩ htl

/-- Reflexivity of pointwise context reduction `ReflBetaStepCtx`. -/
theorem ReflBetaStepCtx.refl (Γ : Ctx 𝒞 𝒱) : ReflBetaStepCtx Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons hd _ ih => exact .cons ⟨rfl, .refl hd.2⟩ ih

/-- Extending `ReflBetaStepCtx` with a matching variable binding whose type steps via
`ReflBetaStep`. -/
theorem ReflBetaStepCtx.cons {x : 𝒱} {A B : Term 𝒞 𝒱} {Γ Δ : Ctx 𝒞 𝒱}
    (hAB : ReflBetaStep A B) (hΓΔ : ReflBetaStepCtx Γ Δ) :
    ReflBetaStepCtx ((x, A) :: Γ) ((x, B) :: Δ) :=
  List.Forall₂.cons ⟨rfl, hAB⟩ hΓΔ

/-- Pointwise reflexive one-step context reduction preserves the domain variable list `domCtx`. -/
theorem domCtx_eq_of_reflBetaStepCtx {Γ Δ : Ctx 𝒞 𝒱} (h : ReflBetaStepCtx Γ Δ) :
    domCtx Γ = domCtx Δ := by
  induction h with
  | nil => rfl
  | @cons p q _ _ hp _ ih =>
    rcases p with ⟨x, _⟩
    rcases q with ⟨y, _⟩
    rcases hp with ⟨rfl, _⟩
    simp only [domCtx_cons, ih]

/-- Pointwise reflexive one-step context reduction preserves context length. -/
theorem length_eq_of_reflBetaStepCtx {Γ Δ : Ctx 𝒞 𝒱} (h : ReflBetaStepCtx Γ Δ) :
    Γ.length = Δ.length :=
  h.length_eq

/-- Context lookup transfer along `ReflBetaStepCtx`: every binding `(x, A) ∈ Γ` corresponds to some
binding `(x, B) ∈ Δ` with `ReflBetaStep A B`. -/
theorem exists_mem_of_reflBetaStepCtx {Γ Δ : Ctx 𝒞 𝒱} {x : 𝒱} {A : Term 𝒞 𝒱}
    (h : ReflBetaStepCtx Γ Δ) (hmem : (x, A) ∈ Γ) :
    ∃ B, (x, B) ∈ Δ ∧ ReflBetaStep A B := by
  induction h with
  | nil => nomatch hmem
  | @cons p q _ _ hp _ ih =>
    rcases p with ⟨u, C⟩
    rcases q with ⟨v, D⟩
    rcases hp with ⟨rfl, hCD⟩
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      exact ⟨D, List.mem_cons_self, hCD⟩
    · obtain ⟨B, hmemΔ, hAB⟩ := ih htl
      exact ⟨B, List.mem_cons_of_mem _ hmemΔ, hAB⟩

/-- Reverse context lookup transfer along `ReflBetaStepCtx`: every binding `(x, B) ∈ Δ` arises from
some binding `(x, A) ∈ Γ` with `ReflBetaStep A B`. -/
theorem exists_mem_left_of_reflBetaStepCtx {Γ Δ : Ctx 𝒞 𝒱} {x : 𝒱} {B : Term 𝒞 𝒱}
    (h : ReflBetaStepCtx Γ Δ) (hmem : (x, B) ∈ Δ) :
    ∃ A, (x, A) ∈ Γ ∧ ReflBetaStep A B := by
  induction h with
  | nil => nomatch hmem
  | @cons p q _ _ hp _ ih =>
    rcases p with ⟨u, C⟩
    rcases q with ⟨v, D⟩
    rcases hp with ⟨rfl, hCD⟩
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      exact ⟨C, List.mem_cons_self, hCD⟩
    · obtain ⟨A, hmemΓ, hAB⟩ := ih htl
      exact ⟨A, List.mem_cons_of_mem _ hmemΓ, hAB⟩

end ReflexiveBeta

/-! ### Simultaneous Proof of Context and Subject Reduction -/

section SubjectReduction

variable {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}

/-- Strengthened context motive for simultaneous Subject Reduction: `Δ` is valid and every original
binding type from `Γ` remains well-sorted in `Δ`. -/
private def ValidCtxSRMotive (P : PTS 𝒮) (Γ : Ctx 𝒮 𝒱) : Prop :=
  ∀ {Δ : Ctx 𝒮 𝒱}, ReflBetaStepCtx Γ Δ →
    ValidCtx P Δ ∧ ∀ x A, (x, A) ∈ Γ → ∃ s, HasType P Δ A (.const s)

/-- Term typing motive for simultaneous Subject Reduction. -/
private def HasTypeSRMotive (P : PTS 𝒮) (Γ : Ctx 𝒮 𝒱) (M A : Term 𝒮 𝒱) : Prop :=
  ∀ {Δ : Ctx 𝒮 𝒱} {N : Term 𝒮 𝒱}, ReflBetaStepCtx Γ Δ → ReflBetaStep M N →
    HasType P Δ N A

/-- Well-sortedness of an instantiated $\Pi$-codomain: if `M` has product type $\Pi[y : B_1] B_2$
and `N` has domain type $B_1$ in `Γ`, then $B_2[y := N]$ has some sort `.const s` in `Γ`. -/
private lemma hasType_codomain_unarySub {Γ : Ctx 𝒮 𝒱} {y : 𝒱} {M B₁ B₂ N : Term 𝒮 𝒱}
    (hM : HasType P Γ M (.pi y B₁ B₂)) (hN : HasType P Γ N B₁) :
    ∃ s, HasType P Γ (unarySub B₂ y N) (.const s) := by
  obtain ⟨_, hno | hPi⟩ := syntactic_validity hM
  · nomatch hno
  · obtain ⟨_, s₂, _, z', _, _, hz', hB₂_open, _⟩ := hasType_pi_inversion hPi
    have hcut := hasType_unarySub_cut hB₂_open hN
    have hexp : unarySub (unarySub B₂ y (.var z')) z' N = unarySub B₂ y N := by
      simpa only [unarySub_def] using (expand_upd (σ := idSub) (N := N) hz').symm
    rw [unarySub_const, hexp] at hcut
    exact ⟨s₂, hcut⟩

private lemma sr_validCtx_nil : ValidCtxSRMotive P ([] : Ctx 𝒮 𝒱) := by
  intro Δ hstep
  obtain rfl := reflBetaStepCtx_nil_iff.mp hstep
  exact ⟨.nil, fun _ _ hmem ↦ nomatch hmem⟩

private lemma sr_validCtx_cons {Γ₀ : Ctx 𝒮 𝒱} {x₀ : 𝒱} {A₀ : Term 𝒮 𝒱} {s₀ : 𝒮}
    (hx₀ : x₀ ∉ domCtx Γ₀)
    (ihΓ : ValidCtxSRMotive P Γ₀) (ihA : HasTypeSRMotive P Γ₀ A₀ (.const s₀)) :
    ValidCtxSRMotive P ((x₀, A₀) :: Γ₀) := by
  intro Δ hstep
  obtain ⟨B₀, Δ₀, rfl, hAB₀, hΓΔ₀⟩ := reflBetaStepCtx_cons_left_iff.mp hstep
  obtain ⟨hΔ₀, hΔ₀_mem⟩ := ihΓ hΓΔ₀
  have hB₀ : HasType P Δ₀ B₀ (.const s₀) := ihA hΓΔ₀ hAB₀
  have hA₀ : HasType P Δ₀ A₀ (.const s₀) := ihA hΓΔ₀ (.refl A₀)
  have hx₀' : x₀ ∉ domCtx Δ₀ := domCtx_eq_of_reflBetaStepCtx hΓΔ₀ ▸ hx₀
  have hΔ : ValidCtx P ((x₀, B₀) :: Δ₀) := .cons hΔ₀ hB₀ hx₀'
  refine ⟨hΔ, fun x A hmem ↦ ?_⟩
  rcases List.mem_cons.mp hmem with heq | htl
  · cases heq
    exact ⟨s₀, hasType_of_validCtx_subset hA₀ hΔ (fun _ hp ↦ List.mem_cons_of_mem _ hp)⟩
  · obtain ⟨s, hA⟩ := hΔ₀_mem x A htl
    exact ⟨s, hasType_of_validCtx_subset hA hΔ (fun _ hp ↦ List.mem_cons_of_mem _ hp)⟩

private lemma sr_hasType_sort {Γ : Ctx 𝒮 𝒱} {s₁ s₂ : 𝒮} (hax : P.ax s₁ s₂)
    (ihΓ : ValidCtxSRMotive P Γ) :
    HasTypeSRMotive P Γ (.const s₁) (.const s₂) := by
  intro Δ N hΓΔ hMN
  rcases hMN with rfl | hstep
  · exact .sort (ihΓ hΓΔ).1 hax
  · exact absurd hstep (not_betaStep_const s₁ N)

private lemma sr_hasType_var {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {A : Term 𝒮 𝒱} (hmem : (x, A) ∈ Γ)
    (ihΓ : ValidCtxSRMotive P Γ) :
    HasTypeSRMotive P Γ (.var x) A := by
  intro Δ N hΓΔ hMN
  rcases hMN with rfl | hstep
  · obtain ⟨hΔ, hΔ_mem⟩ := ihΓ hΓΔ
    obtain ⟨B, hmemΔ, hAB⟩ := exists_mem_of_reflBetaStepCtx hΓΔ hmem
    have hxB : HasType P Δ (.var x) B := .var hΔ hmemΔ
    rcases hAB with rfl | hstepAB
    · exact hxB
    · obtain ⟨_, hA_sort⟩ := hΔ_mem x A hmem
      exact .conv hxB hA_sort (BetaConv.of_betaStep hstepAB).symm
  · exact absurd hstep (not_betaStep_var x N)

private lemma sr_hasType_prod {Γ : Ctx 𝒮 𝒱} {x y : 𝒱} {A B : Term 𝒮 𝒱} {s₁ s₂ s₃ : 𝒮}
    (hrule : P.rule s₁ s₂ s₃) (hy : y ∉ removeVar x (fv B))
    (ihA : HasTypeSRMotive P Γ A (.const s₁))
    (ihB : HasTypeSRMotive P ((y, A) :: Γ) (unarySub B x (.var y)) (.const s₂)) :
    HasTypeSRMotive P Γ (.pi x A B) (.const s₃) := by
  intro Δ N hΓΔ hMN
  rcases hMN with rfl | hstep
  · exact .prod (ihA hΓΔ (.refl A)) (ihB (.cons (.refl A) hΓΔ) (.refl _)) hrule hy
  · rcases betaStep_pi_iff.mp hstep with ⟨A', rfl, hAA'⟩ | ⟨B', rfl, hBB'⟩
    · exact .prod (ihA hΓΔ (.of_betaStep hAA'))
        (ihB (.cons (.of_betaStep hAA') hΓΔ) (.refl _)) hrule hy
    · obtain ⟨Q, hBQ, hαQB'⟩ := exists_betaStep_sub (σ := updateSub idSub x (.var y)) hBB'
      rw [← unarySub_def] at hBQ
      rw [← unarySub_def] at hαQB'
      have hB' : HasType P ((y, A) :: Δ) (unarySub B' x (.var y)) (.const s₂) :=
        hasType_of_alphaConv hαQB' (ihB (.cons (.refl A) hΓΔ) (.of_betaStep hBQ))
      have hy' : y ∉ removeVar x (fv B') := fun hm ↦ by
        obtain ⟨hmB', hne⟩ := mem_removeVar_iff.mp hm
        exact hy (mem_removeVar_iff.mpr ⟨fv_subset_of_betaStep hBB' hmB', hne⟩)
      exact .prod (ihA hΓΔ (.refl A)) hB' hrule hy'

private lemma sr_hasType_abs {Γ : Ctx 𝒮 𝒱} {x y z : 𝒱} {A M B : Term 𝒮 𝒱} {s₁ s₂ s₃ : 𝒮}
    (hrule : P.rule s₁ s₂ s₃) (hzM : z ∉ removeVar x (fv M)) (hzB : z ∉ removeVar y (fv B))
    (ihA : HasTypeSRMotive P Γ A (.const s₁))
    (ihM : HasTypeSRMotive P ((z, A) :: Γ) (unarySub M x (.var z)) (unarySub B y (.var z)))
    (ihB : HasTypeSRMotive P ((z, A) :: Γ) (unarySub B y (.var z)) (.const s₂)) :
    HasTypeSRMotive P Γ (.lam x A M) (.pi y A B) := by
  intro Δ N hΓΔ hMN
  have hA_Δ : HasType P Δ A (.const s₁) := ihA hΓΔ (.refl A)
  have hB_Δ : HasType P ((z, A) :: Δ) (unarySub B y (.var z)) (.const s₂) :=
    ihB (.cons (.refl A) hΓΔ) (.refl _)
  rcases hMN with rfl | hstep
  · exact .abs hA_Δ (ihM (.cons (.refl A) hΓΔ) (.refl _)) hB_Δ hrule hzM hzB
  · rcases betaStep_lam_iff.mp hstep with ⟨A', rfl, hAA'⟩ | ⟨M', rfl, hMM'⟩
    · have hΓΔ' : ReflBetaStepCtx ((z, A) :: Γ) ((z, A') :: Δ) := .cons (.of_betaStep hAA') hΓΔ
      have hlam_A' : HasType P Δ (.lam x A' M) (.pi y A' B) :=
        .abs (ihA hΓΔ (.of_betaStep hAA')) (ihM hΓΔ' (.refl _)) (ihB hΓΔ' (.refl _))
          hrule hzM hzB
      have hpi_A : HasType P Δ (.pi y A B) (.const s₃) := .prod hA_Δ hB_Δ hrule hzB
      exact .conv hlam_A' hpi_A (BetaConv.pi (BetaConv.of_betaStep hAA').symm (.refl B))
    · obtain ⟨Q, hMQ, hαQM'⟩ := exists_betaStep_sub (σ := updateSub idSub x (.var z)) hMM'
      rw [← unarySub_def] at hMQ
      rw [← unarySub_def] at hαQM'
      have hM'_Δ : HasType P ((z, A) :: Δ) (unarySub M' x (.var z)) (unarySub B y (.var z)) :=
        hasType_of_alphaConv hαQM' (ihM (.cons (.refl A) hΓΔ) (.of_betaStep hMQ))
      have hzM' : z ∉ removeVar x (fv M') := fun hm ↦ by
        obtain ⟨hmM', hne⟩ := mem_removeVar_iff.mp hm
        exact hzM (mem_removeVar_iff.mpr ⟨fv_subset_of_betaStep hMM' hmM', hne⟩)
      exact .abs hA_Δ hM'_Δ hB_Δ hrule hzM' hzB

private lemma sr_hasType_app_beta {Δ : Ctx 𝒮 𝒱} {x y : 𝒱} {A₁ M₁ M₂ B₁ B₂ : Term 𝒮 𝒱}
    (hlam_Δ : HasType P Δ (.lam x A₁ M₁) (.pi y B₁ B₂))
    (hM₂_Δ : HasType P Δ M₂ B₁) :
    HasType P Δ (unarySub M₁ x M₂) (unarySub B₂ y M₂) := by
  obtain ⟨_, y', z, B₂', hzM₁, hzB₂', hM₁_open, hpi_A₁, hconv_pi⟩ :=
    hasType_lam_inversion hlam_Δ
  obtain ⟨_, _, _, _, _, hA₁_Δ, _, _, _⟩ := hasType_pi_inversion hpi_A₁
  have hconv_dom : BetaConv B₁ A₁ := betaConv_dom_of_betaConv_pi hconv_pi
  have hM₂_A₁ : HasType P Δ M₂ A₁ := .conv hM₂_Δ hA₁_Δ hconv_dom
  have hcut := hasType_unarySub_cut hM₁_open hM₂_A₁
  have hexpM₁ : unarySub (unarySub M₁ x (.var z)) z M₂ = unarySub M₁ x M₂ := by
    simpa only [unarySub_def] using (expand_upd (σ := idSub) (N := M₂) hzM₁).symm
  have hexpB₂' : unarySub (unarySub B₂' y' (.var z)) z M₂ = unarySub B₂' y' M₂ := by
    simpa only [unarySub_def] using (expand_upd (σ := idSub) (N := M₂) hzB₂').symm
  rw [hexpM₁, hexpB₂'] at hcut
  obtain ⟨_, hB₂_sort⟩ := hasType_codomain_unarySub hlam_Δ hM₂_Δ
  have hconv_cod : BetaConv (unarySub B₂' y' M₂) (unarySub B₂ y M₂) :=
    (betaConv_unarySub_of_betaConv_pi hconv_pi (.refl M₂)).symm
  exact .conv hcut hB₂_sort hconv_cod

private lemma sr_hasType_app {Γ : Ctx 𝒮 𝒱} {y : 𝒱} {M M₂ B₁ B₂ : Term 𝒮 𝒱}
    (ihM : HasTypeSRMotive P Γ M (.pi y B₁ B₂))
    (ihM₂ : HasTypeSRMotive P Γ M₂ B₁) :
    HasTypeSRMotive P Γ (.app M M₂) (unarySub B₂ y M₂) := by
  intro Δ N hΓΔ hstep_app
  have hM_Δ : HasType P Δ M (.pi y B₁ B₂) := ihM hΓΔ (.refl M)
  have hM₂_Δ : HasType P Δ M₂ B₁ := ihM₂ hΓΔ (.refl M₂)
  rcases hstep_app with rfl | hs
  · exact .app hM_Δ hM₂_Δ
  · rcases betaStep_app_iff.mp hs with
      ⟨x, A₁, M₁, rfl, rfl⟩ | ⟨M', rfl, hMM'⟩ | ⟨M₂', rfl, hM₂'⟩
    · exact sr_hasType_app_beta hM_Δ hM₂_Δ
    · exact .app (ihM hΓΔ (.of_betaStep hMM')) hM₂_Δ
    · obtain ⟨_, hB₂_sort⟩ := hasType_codomain_unarySub hM_Δ hM₂_Δ
      exact .conv (.app hM_Δ (ihM₂ hΓΔ (.of_betaStep hM₂'))) hB₂_sort
        (betaConv_unarySub (.refl B₂) (BetaConv.of_betaStep hM₂').symm)

private lemma sr_hasType_conv {Γ : Ctx 𝒮 𝒱} {M A B : Term 𝒮 𝒱} {s : 𝒮}
    (hconv : BetaConv A B)
    (ihM : HasTypeSRMotive P Γ M A)
    (ihB : HasTypeSRMotive P Γ B (.const s)) :
    HasTypeSRMotive P Γ M B :=
  fun hΓΔ hMN ↦ .conv (ihM hΓΔ hMN) (ihB hΓΔ (.refl B)) hconv

/-- Context Subject Reduction: context validity $\Gamma\ \mathsf{ok}_{\mathsf{s}}$ is preserved
under pointwise reflexive one-step $\beta$-reduction $\Gamma \rightarrow\rightarrow_{\beta_=}
\Delta$. -/
theorem subject_reduction_ctx {Γ Δ : Ctx 𝒮 𝒱}
    (hΓ : ValidCtx P Γ) (hstep : ReflBetaStepCtx Γ Δ) : ValidCtx P Δ :=
  ((@ValidCtx.rec 𝒮 𝒱 _ P
    (fun Γ₀ _ ↦ ValidCtxSRMotive P Γ₀)
    (fun Γ₀ M₀ A₀ _ ↦ HasTypeSRMotive P Γ₀ M₀ A₀)
    sr_validCtx_nil
    (fun _ _ hx ihΓ ihA ↦ sr_validCtx_cons hx ihΓ ihA)
    (fun _ hax ihΓ ↦ sr_hasType_sort hax ihΓ)
    (fun _ hmem ihΓ ↦ sr_hasType_var hmem ihΓ)
    (fun _ _ hrule hy ihA ihB ↦ sr_hasType_prod hrule hy ihA ihB)
    (fun _ _ _ hrule hzM hzB ihA ihM ihB ↦ sr_hasType_abs hrule hzM hzB ihA ihM ihB)
    (fun _ _ ihM ihM₂ ↦ sr_hasType_app ihM ihM₂)
    (fun _ _ hconv ihM ihB ↦ sr_hasType_conv hconv ihM ihB)
    Γ hΓ : ValidCtxSRMotive P Γ) hstep).1

/-- Subject Reduction: every derivable typing judgment $\Gamma \vdash_{\mathsf{s}} M : A$ is
preserved under simultaneous reflexive one-step $\beta$-reduction of the context
($\Gamma \rightarrow\rightarrow_{\beta_=} \Delta$) and the subject ($M \rightarrow_{\beta_=} N$),
yielding $\Delta \vdash_{\mathsf{s}} N : A$. -/
theorem subject_reduction {Γ Δ : Ctx 𝒮 𝒱} {M N A : Term 𝒮 𝒱}
    (hM : HasType P Γ M A) (hΓ : ReflBetaStepCtx Γ Δ)
    (hMN : ReflBetaStep M N) : HasType P Δ N A :=
  (@HasType.rec 𝒮 𝒱 _ P
    (fun Γ₀ _ ↦ ValidCtxSRMotive P Γ₀)
    (fun Γ₀ M₀ A₀ _ ↦ HasTypeSRMotive P Γ₀ M₀ A₀)
    sr_validCtx_nil
    (fun _ _ hx ihΓ ihA ↦ sr_validCtx_cons hx ihΓ ihA)
    (fun _ hax ihΓ ↦ sr_hasType_sort hax ihΓ)
    (fun _ hmem ihΓ ↦ sr_hasType_var hmem ihΓ)
    (fun _ _ hrule hy ihA ihB ↦ sr_hasType_prod hrule hy ihA ihB)
    (fun _ _ _ hrule hzM hzB ihA ihM ihB ↦ sr_hasType_abs hrule hzM hzB ihA ihM ihB)
    (fun _ _ ihM ihM₂ ↦ sr_hasType_app ihM ihM₂)
    (fun _ _ hconv ihM ihB ↦ sr_hasType_conv hconv ihM ihB)
    Γ M A hM : HasTypeSRMotive P Γ M A) hΓ hMN

end SubjectReduction

/-! ### Single-Step, Parallel, Many-Step, and Type-Reduction Corollaries -/

section ManyStepCtx

variable {𝒞 𝒱 : Type*} [Denumerable 𝒱]

/-- Pointwise extension of many-step $\beta$-reduction to typing contexts, preserving declared
variable names and reducing each binding type via `ManyStepBeta`. -/
def ManyStepBetaCtx (Γ Δ : Ctx 𝒞 𝒱) : Prop :=
  List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ ManyStepBeta p.2 q.2) Γ Δ

/-- Definitional unfolding of `ManyStepBetaCtx`. -/
lemma manyStepBetaCtx_def (Γ Δ : Ctx 𝒞 𝒱) :
    ManyStepBetaCtx Γ Δ ↔ List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ ManyStepBeta p.2 q.2) Γ Δ :=
  Iff.rfl

/-- Reflexivity of `ManyStepBetaCtx`. -/
theorem ManyStepBetaCtx.refl (Γ : Ctx 𝒞 𝒱) : ManyStepBetaCtx Γ Γ := by
  induction Γ with
  | nil => exact .nil
  | cons hd _ ih => exact .cons ⟨rfl, .refl hd.2⟩ ih

/-- Embedding of `ReflBetaStepCtx` into `ManyStepBetaCtx`. -/
theorem ManyStepBetaCtx.of_reflBetaStepCtx {Γ Δ : Ctx 𝒞 𝒱} (h : ReflBetaStepCtx Γ Δ) :
    ManyStepBetaCtx Γ Δ := by
  induction h with
  | nil => exact .nil
  | @cons _ _ _ _ hp _ ih => exact .cons ⟨hp.1, ManyStepBeta.of_reflBetaStep hp.2⟩ ih

/-- Transitivity of `ManyStepBetaCtx`. -/
theorem ManyStepBetaCtx.trans {Γ Δ Ε : Ctx 𝒞 𝒱}
    (h₁ : ManyStepBetaCtx Γ Δ) (h₂ : ManyStepBetaCtx Δ Ε) : ManyStepBetaCtx Γ Ε := by
  induction h₁ generalizing Ε with
  | nil => cases h₂; exact .nil
  | @cons _ _ _ _ hp _ ih =>
    cases h₂ with
    | @cons _ _ _ _ hq htl₂ => exact .cons ⟨hp.1.trans hq.1, hp.2.trans hq.2⟩ (ih htl₂)

private lemma star_lift {α β : Type*} (f : α → β) {R : α → α → Prop} {S : β → β → Prop}
    (hf : ∀ {a b}, R a b → S (f a) (f b)) {a b : α} (h : Star R a b) :
    Star S (f a) (f b) := by
  induction h with
  | refl c => exact .refl (f c)
  | step hs _ ih => exact .step (hf hs) ih

/-- Every pointwise many-step context reduction decomposes into a finite chain of one-step
reflexive context reductions `Star ReflBetaStepCtx`. -/
theorem star_reflBetaStepCtx_of_manyStepBetaCtx {Γ Δ : Ctx 𝒞 𝒱}
    (h : ManyStepBetaCtx Γ Δ) : Star ReflBetaStepCtx Γ Δ := by
  induction h with
  | nil => exact .refl []
  | @cons p q Γ₀ _ hp _ ih =>
    rcases p with ⟨x, A⟩
    rcases q with ⟨_, B⟩
    rcases hp with ⟨rfl, hAB⟩
    dsimp only at hAB
    exact (star_lift (fun C ↦ (x, C) :: Γ₀)
        (fun hs ↦ ReflBetaStepCtx.cons (.of_betaStep hs) (.refl Γ₀)) hAB).trans
      (star_lift (fun Ε₀ ↦ (x, B) :: Ε₀) (fun htl ↦ ReflBetaStepCtx.cons (.refl B) htl) ih)

end ManyStepCtx

section Corollaries

variable {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}

/-- Single-step Subject Reduction in a fixed typing context: if $\Gamma \vdash_{\mathsf{s}} M : A$
and $M \rightarrow_\beta N$, then $\Gamma \vdash_{\mathsf{s}} N : A$. -/
theorem subject_reduction_betaStep {Γ : Ctx 𝒮 𝒱} {M N A : Term 𝒮 𝒱}
    (hM : HasType P Γ M A) (hstep : BetaStep M N) : HasType P Γ N A :=
  subject_reduction hM (.refl Γ) (.of_betaStep hstep)

/-- Pure context Subject Reduction for a fixed subject: if $\Gamma \vdash_{\mathsf{s}} M : A$ and
$\Gamma \rightarrow\rightarrow_{\beta_=} \Delta$, then $\Delta \vdash_{\mathsf{s}} M : A$. -/
theorem subject_reduction_ctx_only {Γ Δ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱}
    (hM : HasType P Γ M A) (hΓ : ReflBetaStepCtx Γ Δ) : HasType P Δ M A :=
  subject_reduction hM hΓ (.refl M)

/-- Many-step Subject Reduction in a fixed typing context: if $\Gamma \vdash_{\mathsf{s}} M : A$
and $M \rightarrow_{\beta^*_0} N$, then $\Gamma \vdash_{\mathsf{s}} N : A$. -/
theorem subject_reduction_manyStep {Γ : Ctx 𝒮 𝒱} {M N A : Term 𝒮 𝒱}
    (hM : HasType P Γ M A) (hsteps : ManyStepBeta M N) : HasType P Γ N A := by
  induction hsteps with
  | refl _ => exact hM
  | step hs _ ih => exact ih (subject_reduction_betaStep hM hs)

/-- Parallel Subject Reduction in a fixed typing context: if $\Gamma \vdash_{\mathsf{s}} M : A$
and $M \rightrightarrows N$, then $\Gamma \vdash_{\mathsf{s}} N : A$. -/
theorem subject_reduction_parallelRed {Γ : Ctx 𝒮 𝒱} {M N A : Term 𝒮 𝒱}
    (hM : HasType P Γ M A) (hpar : ParallelRed M N) : HasType P Γ N A :=
  subject_reduction_manyStep hM (manyStepBeta_of_parallelRed hpar)

/-- Preservation of typing under one-step $\beta$-reduction in the assigned type: if
$\Gamma \vdash_{\mathsf{s}} M : A$ and $A \rightarrow_\beta B$, then
$\Gamma \vdash_{\mathsf{s}} M : B$. -/
theorem hasType_type_of_betaStep {Γ : Ctx 𝒮 𝒱} {M A B : Term 𝒮 𝒱}
    (hM : HasType P Γ M A) (hAB : BetaStep A B) : HasType P Γ M B := by
  obtain ⟨s, rfl | hA_sort⟩ := syntactic_validity hM
  · exact absurd hAB (not_betaStep_const s B)
  · exact .conv hM (subject_reduction_betaStep hA_sort hAB) (BetaConv.of_betaStep hAB)

/-- Preservation of typing under many-step $\beta$-reduction in the assigned type: if
$\Gamma \vdash_{\mathsf{s}} M : A$ and $A \rightarrow_{\beta^*_0} B$, then
$\Gamma \vdash_{\mathsf{s}} M : B$. -/
theorem hasType_type_of_manyStepBeta {Γ : Ctx 𝒮 𝒱} {M A B : Term 𝒮 𝒱}
    (hM : HasType P Γ M A) (hAB : ManyStepBeta A B) : HasType P Γ M B := by
  induction hAB with
  | refl _ => exact hM
  | step hs _ ih => exact ih (hasType_type_of_betaStep hM hs)

/-- Context validity is preserved under pointwise many-step context $\beta$-reduction. -/
theorem subject_reduction_ctx_manyStep {Γ Δ : Ctx 𝒮 𝒱}
    (hΓ : ValidCtx P Γ) (hsteps : ManyStepBetaCtx Γ Δ) : ValidCtx P Δ := by
  have hstar := star_reflBetaStepCtx_of_manyStepBetaCtx hsteps
  clear hsteps
  induction hstar with
  | refl _ => exact hΓ
  | step hs _ ih => exact ih (subject_reduction_ctx hΓ hs)

/-- Combined many-step Subject Reduction: if $\Gamma \vdash_{\mathsf{s}} M : A$, `Γ` reduces
pointwise to `Δ` via `ManyStepBetaCtx`, and $M \rightarrow_{\beta^*_0} N$, then
$\Delta \vdash_{\mathsf{s}} N : A$. -/
theorem subject_reduction_manyStep_ctx {Γ Δ : Ctx 𝒮 𝒱} {M N A : Term 𝒮 𝒱}
    (hM : HasType P Γ M A) (hΓ : ManyStepBetaCtx Γ Δ) (hMN : ManyStepBeta M N) :
    HasType P Δ N A := by
  have hstar := star_reflBetaStepCtx_of_manyStepBetaCtx hΓ
  clear hΓ
  have hM_Δ : HasType P Δ M A := by
    induction hstar with
    | refl _ => exact hM
    | step hs _ ih => exact ih (subject_reduction_ctx_only hM hs)
  exact subject_reduction_manyStep hM_Δ hMN

end Corollaries

/-! ### System $F$ Redex Benchmark -/

/-- Non-vacuity benchmark in Girard–Reynolds System $F$ (`systemFPTS`) over `ℕ`: instantiating the
polymorphic identity $\lambda[0 : *]\, \lambda[1 : 0]\, 1$ at the impredicative falsehood type
$\bot = \Pi[0 : *]\, 0$ and contracting the outer $\beta$-redex preserves the instantiated product
type $\Pi[1 : \bot]\, \bot$. -/
theorem hasType_systemFPTS_polyId_inst_reduct_nat :
    let bot : Term CubeSort ℕ := .pi 0 (.const .star) (.var 0)
    HasType systemFPTS ([] : Ctx CubeSort ℕ)
      (unarySub (.lam 1 (.var 0) (.var 1)) 0 bot)
      (unarySub (.pi 1 (.var 0) (.var 0)) 0 bot) := by
  intro bot
  have h_poly := hasType_systemFPTS_polyId_nat
  have h_bot : HasType systemFPTS ([] : Ctx CubeSort ℕ) bot (.const .star) :=
    hasType_systemFPTS_falsehood 0
  have h_app : HasType systemFPTS ([] : Ctx CubeSort ℕ)
      (.app (.lam 0 (.const .star) (.lam 1 (.var 0) (.var 1))) bot)
      (unarySub (.pi 1 (.var 0) (.var 0)) 0 bot) :=
    .app h_poly h_bot
  exact subject_reduction_betaStep h_app (.beta 0 (.const .star) (.lam 1 (.var 0) (.var 1)) bot)

end Papers.arxiv_2607_20188
