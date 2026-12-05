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

public import Papers.arxiv_2607_20188.Substitution

/-!
# Pure Type Systems and Typing Metatheory

This module formalizes under standard Lean axioms Pure Type System (PTS) specifications,
typing contexts, the mutually inductive context-validity (`ValidCtx`) and typing (`HasType`)
judgments using Stoughton's substitutions over a denumerable variable type, concrete Barendregt
$\lambda$-cube systems, and the ten foundational metatheoretic lemmas for Pure Type Systems:
context validity, constructor inversions for sorts, variables, $\Pi$-types, $\lambda$-abstractions,
and applications, weakening, syntactic validity, closure under $\alpha$-conversion, and cut.

## Main declarations

* `Papers.arxiv_2607_20188.PTS`: Specification $(\mathcal{S}, \mathcal{A}, \mathcal{R})$ of a
  Pure Type System over a sort type `𝒮`.
* `Papers.arxiv_2607_20188.Ctx`, `Papers.arxiv_2607_20188.domCtx`: Typing contexts and their
  domain variable lists.
* `Papers.arxiv_2607_20188.ValidCtx`, `Papers.arxiv_2607_20188.HasType`: Mutually inductive
  context-validity (`Γ okₛ`) and typing (`Γ ⊢ₛ M : A`) judgments.
* `Papers.arxiv_2607_20188.CubeSort`, `Papers.arxiv_2607_20188.impredicativeCorePTS`,
  `Papers.arxiv_2607_20188.systemFPTS`, `Papers.arxiv_2607_20188.lambdaPPTS`,
  `Papers.arxiv_2607_20188.lambdaP2PTS`, `Papers.arxiv_2607_20188.lambdaOmegaPTS`,
  `Papers.arxiv_2607_20188.calculusOfConstructionsPTS`: Sort type `{*, □}` and concrete PTS
  specifications in Barendregt's $\lambda$-cube.
* `Papers.arxiv_2607_20188.validCtx_of_hasType`,
  `Papers.arxiv_2607_20188.fv_subset_domCtx_of_hasType`,
  `Papers.arxiv_2607_20188.eq_of_validCtx_of_mem`: Context validity, free-variable scoping,
  and uniqueness of context bindings.
* `Papers.arxiv_2607_20188.hasType_const_inversion`,
  `Papers.arxiv_2607_20188.hasType_var_inversion`,
  `Papers.arxiv_2607_20188.hasType_pi_inversion`,
  `Papers.arxiv_2607_20188.hasType_lam_inversion`,
  `Papers.arxiv_2607_20188.hasType_app_inversion`: Constructor inversion lemmas for typing
  derivations.
* `Papers.arxiv_2607_20188.hasType_weakening`,
  `Papers.arxiv_2607_20188.syntactic_validity`,
  `Papers.arxiv_2607_20188.hasType_of_alphaConv`,
  `Papers.arxiv_2607_20188.hasType_unarySub_cut`: Weakening, syntactic validity, closure under
  $\alpha$-conversion, and the substitution cut admissibility theorem.

## Source correspondence

* `main.tex`, `\label{fig:ptsInformal}`
  (Section 4.0): `PTS`, `Ctx`, `domCtx`, `ValidCtx`, `HasType`, `CubeSort`, `impredicativeCorePTS`,
  `systemFPTS`, `lambdaPPTS`, `lambdaP2PTS`, `lambdaOmegaPTS`, `calculusOfConstructionsPTS`.
* `\label{lemma:contextValidity}`: `validCtx_of_hasType`.
* `\label{lemma:inversionTypeSorts}`: `hasType_const_inversion`.
* `\label{lemma:inversionTypeVar}`: `hasType_var_inversion`.
* Section 4.0, Inversion of $\Pi$-types: `hasType_pi_inversion`.
* `\label{lemma:inversionTypeAbs}`: `hasType_lam_inversion`.
* `\label{lemma:inversionTypeApp}`: `hasType_app_inversion`.
* `\label{lemma:weakening}`: `hasType_weakening`.
* Section 4.0, Syntactic Validity: `syntactic_validity`.
* Section 4.0, Closure under $\alpha$-conversion: `hasType_of_alphaConv`.
* Section 4.0, Cut: `hasType_unarySub_cut`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20188

/-! ### PTS Specifications, Contexts, and Mutually Inductive Typing Rules -/

/-- Specification $(\mathcal{S}, \mathcal{A}, \mathcal{R})$ of a Pure Type System over a sort
type `𝒮`, consisting of sort axioms `ax` and dependent product formation rules `rule`. -/
@[ext]
structure PTS (𝒮 : Type*) where
  /-- Axiom relation $\mathcal{A} \subseteq \mathcal{S}^2$ typing sorts by sorts. -/
  ax : 𝒮 → 𝒮 → Prop
  /-- Product formation relation $\mathcal{R} \subseteq \mathcal{S}^3$ moderating dependent
  function types. -/
  rule : 𝒮 → 𝒮 → 𝒮 → Prop

/-- Typing contexts over sorts `𝒮` and variables `𝒱`, where $\Gamma, x : A$ is definitionally
`(x, A) :: Γ`. -/
abbrev Ctx (𝒮 𝒱 : Type*) : Type _ := List (𝒱 × Term 𝒮 𝒱)

/-- List of domain variables declared in a typing context `Γ`. -/
def domCtx {𝒮 𝒱 : Type*} (Γ : Ctx 𝒮 𝒱) : List 𝒱 := Γ.map Prod.fst

/-- Definitional unfolding of `domCtx`. -/
lemma domCtx_def {𝒮 𝒱 : Type*} (Γ : Ctx 𝒮 𝒱) : domCtx Γ = Γ.map Prod.fst := rfl

@[simp, grind =]
lemma domCtx_nil {𝒮 𝒱 : Type*} : domCtx ([] : Ctx 𝒮 𝒱) = [] := rfl

@[simp, grind =]
lemma domCtx_cons {𝒮 𝒱 : Type*} (x : 𝒱) (A : Term 𝒮 𝒱) (Γ : Ctx 𝒮 𝒱) :
    domCtx ((x, A) :: Γ) = x :: domCtx Γ := rfl

@[simp, grind =]
lemma domCtx_append {𝒮 𝒱 : Type*} (Γ₁ Γ₂ : Ctx 𝒮 𝒱) :
    domCtx (Γ₁ ++ Γ₂) = domCtx Γ₁ ++ domCtx Γ₂ :=
  List.map_append

/-- A variable `x` belongs to `domCtx Γ` if and only if `(x, A) ∈ Γ` for some type `A`. -/
@[simp, grind =]
lemma mem_domCtx_iff {𝒮 𝒱 : Type*} {x : 𝒱} {Γ : Ctx 𝒮 𝒱} :
    x ∈ domCtx Γ ↔ ∃ A, (x, A) ∈ Γ := by
  simp [domCtx]

section TypingJudgment

variable {𝒮 𝒱 : Type*} [Denumerable 𝒱] (P : PTS 𝒮)

mutual

/-- Context validity judgment $\Gamma\ \mathsf{ok}_{\mathsf{s}}$ for a Pure Type System `P`. -/
inductive ValidCtx : Ctx 𝒮 𝒱 → Prop
  /-- The empty context is valid. -/
  | nil : ValidCtx []
  /-- Extending a valid context `Γ` with a fresh variable `x ∉ domCtx Γ` of well-sorted type `A`. -/
  | cons {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {A : Term 𝒮 𝒱} {s : 𝒮} :
      ValidCtx Γ → HasType Γ A (.const s) → x ∉ domCtx Γ → ValidCtx ((x, A) :: Γ)

/-- Typing judgment $\Gamma \vdash_{\mathsf{s}} M : A$ for a Pure Type System `P`. -/
inductive HasType : Ctx 𝒮 𝒱 → Term 𝒮 𝒱 → Term 𝒮 𝒱 → Prop
  /-- Typing of a sort `s₁` by `s₂` in a valid context whenever `P.ax s₁ s₂`. -/
  | sort {Γ : Ctx 𝒮 𝒱} {s₁ s₂ : 𝒮} :
      ValidCtx Γ → P.ax s₁ s₂ → HasType Γ (.const s₁) (.const s₂)
  /-- Typing of a context variable `(x, A) ∈ Γ` in a valid context `Γ`. -/
  | var {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {A : Term 𝒮 𝒱} :
      ValidCtx Γ → (x, A) ∈ Γ → HasType Γ (.var x) A
  /-- Dependent product formation $\Pi[x : A] B : s_3$ via a fresh variable witness `y`. -/
  | prod {Γ : Ctx 𝒮 𝒱} {x y : 𝒱} {A B : Term 𝒮 𝒱} {s₁ s₂ s₃ : 𝒮} :
      HasType Γ A (.const s₁) →
      HasType ((y, A) :: Γ) (unarySub B x (.var y)) (.const s₂) →
      P.rule s₁ s₂ s₃ →
      y ∉ removeVar x (fv B) →
      HasType Γ (.pi x A B) (.const s₃)
  /-- Typed $\lambda$-abstraction $\lambda[x : A] M : \Pi[y : A] B$ via a common fresh variable
  witness `z`. -/
  | abs {Γ : Ctx 𝒮 𝒱} {x y z : 𝒱} {A M B : Term 𝒮 𝒱} {s₁ s₂ s₃ : 𝒮} :
      HasType Γ A (.const s₁) →
      HasType ((z, A) :: Γ) (unarySub M x (.var z)) (unarySub B y (.var z)) →
      HasType ((z, A) :: Γ) (unarySub B y (.var z)) (.const s₂) →
      P.rule s₁ s₂ s₃ →
      z ∉ removeVar x (fv M) →
      z ∉ removeVar y (fv B) →
      HasType Γ (.lam x A M) (.pi y A B)
  /-- Dependent function application $M \cdot N : B[x := N]$. -/
  | app {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {M N A B : Term 𝒮 𝒱} :
      HasType Γ M (.pi x A B) →
      HasType Γ N A →
      HasType Γ (.app M N) (unarySub B x N)
  /-- Type conversion from `A` to a well-sorted $\beta$-convertible type `B`. -/
  | conv {Γ : Ctx 𝒮 𝒱} {M A B : Term 𝒮 𝒱} {s : 𝒮} :
      HasType Γ M A →
      HasType Γ B (.const s) →
      BetaConv A B →
      HasType Γ M B

end

end TypingJudgment

/-- The empty context is unconditionally valid in every PTS. -/
@[simp, grind =]
theorem validCtx_nil_iff {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮} :
    ValidCtx P ([] : Ctx 𝒮 𝒱) ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ .nil⟩

/-- Inversion characterization of `ValidCtx` on a non-empty context `(x, A) :: Γ`. -/
theorem validCtx_cons_iff {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {x : 𝒱} {A : Term 𝒮 𝒱} {Γ : Ctx 𝒮 𝒱} :
    ValidCtx P ((x, A) :: Γ) ↔
      ValidCtx P Γ ∧ (∃ s, HasType P Γ A (.const s)) ∧ x ∉ domCtx Γ :=
  ⟨fun h ↦ by cases h with | cons hΓ hA hx => exact ⟨hΓ, ⟨_, hA⟩, hx⟩,
    fun ⟨hΓ, ⟨_, hA⟩, hx⟩ ↦ .cons hΓ hA hx⟩

/-! ### Barendregt $\lambda$-Cube Sort Type and Concrete PTS Specifications -/

/-- The two-element sort set $\{*, \square\}$ of Barendregt's $\lambda$-cube. -/
inductive CubeSort
  /-- Sort $*$ of types or propositions. -/
  | star
  /-- Sort $\square$ of kinds. -/
  | box
  deriving DecidableEq

instance : Nontrivial CubeSort := ⟨⟨.star, .box, by decide⟩⟩

/-- Minimal impredicative PTS over `CubeSort` with axiom $* : \square$ and sole product rule
$(\square, *, *)$. -/
def impredicativeCorePTS : PTS CubeSort where
  ax s₁ s₂ := s₁ = .star ∧ s₂ = .box
  rule s₁ s₂ s₃ := s₁ = .box ∧ s₂ = .star ∧ s₃ = .star

@[simp, grind =]
lemma impredicativeCorePTS_ax {s₁ s₂ : CubeSort} :
    impredicativeCorePTS.ax s₁ s₂ ↔ s₁ = .star ∧ s₂ = .box := Iff.rfl

@[simp, grind =]
lemma impredicativeCorePTS_rule {s₁ s₂ s₃ : CubeSort} :
    impredicativeCorePTS.rule s₁ s₂ s₃ ↔ s₁ = .box ∧ s₂ = .star ∧ s₃ = .star := Iff.rfl

/-- Girard–Reynolds System $F$ ($\lambda 2$) as a PTS over `CubeSort`, with axiom $* : \square$ and
product rules $(*, *, *)$ and $(\square, *, *)$. -/
def systemFPTS : PTS CubeSort where
  ax s₁ s₂ := s₁ = .star ∧ s₂ = .box
  rule s₁ s₂ s₃ :=
    (s₁ = .star ∧ s₂ = .star ∧ s₃ = .star) ∨ (s₁ = .box ∧ s₂ = .star ∧ s₃ = .star)

@[simp, grind =]
lemma systemFPTS_ax {s₁ s₂ : CubeSort} :
    systemFPTS.ax s₁ s₂ ↔ s₁ = .star ∧ s₂ = .box := Iff.rfl

@[simp, grind =]
lemma systemFPTS_rule {s₁ s₂ s₃ : CubeSort} :
    systemFPTS.rule s₁ s₂ s₃ ↔
      (s₁ = .star ∧ s₂ = .star ∧ s₃ = .star) ∨ (s₁ = .box ∧ s₂ = .star ∧ s₃ = .star) := Iff.rfl

/-- Dependent type theory $\lambda\text{P}$ (Edinburgh LF) as a PTS over `CubeSort`, with axiom
$* : \square$ and product rules $(*, *, *)$ and $(*, \square, \square)$. -/
def lambdaPPTS : PTS CubeSort where
  ax s₁ s₂ := s₁ = .star ∧ s₂ = .box
  rule s₁ s₂ s₃ :=
    (s₁ = .star ∧ s₂ = .star ∧ s₃ = .star) ∨ (s₁ = .star ∧ s₂ = .box ∧ s₃ = .box)

@[simp, grind =]
lemma lambdaPPTS_ax {s₁ s₂ : CubeSort} :
    lambdaPPTS.ax s₁ s₂ ↔ s₁ = .star ∧ s₂ = .box := Iff.rfl

@[simp, grind =]
lemma lambdaPPTS_rule {s₁ s₂ s₃ : CubeSort} :
    lambdaPPTS.rule s₁ s₂ s₃ ↔
      (s₁ = .star ∧ s₂ = .star ∧ s₃ = .star) ∨ (s₁ = .star ∧ s₂ = .box ∧ s₃ = .box) := Iff.rfl

/-- Polymorphic dependent type theory $\lambda\text{P}2$ as a PTS over `CubeSort`, with axiom
$* : \square$ and product rules $(*, *, *)$, $(*, \square, \square)$, and $(\square, *, *)$. -/
def lambdaP2PTS : PTS CubeSort where
  ax s₁ s₂ := s₁ = .star ∧ s₂ = .box
  rule s₁ s₂ s₃ :=
    (s₁ = .star ∧ s₂ = .star ∧ s₃ = .star) ∨
      (s₁ = .star ∧ s₂ = .box ∧ s₃ = .box) ∨
      (s₁ = .box ∧ s₂ = .star ∧ s₃ = .star)

@[simp, grind =]
lemma lambdaP2PTS_ax {s₁ s₂ : CubeSort} :
    lambdaP2PTS.ax s₁ s₂ ↔ s₁ = .star ∧ s₂ = .box := Iff.rfl

@[simp, grind =]
lemma lambdaP2PTS_rule {s₁ s₂ s₃ : CubeSort} :
    lambdaP2PTS.rule s₁ s₂ s₃ ↔
      (s₁ = .star ∧ s₂ = .star ∧ s₃ = .star) ∨
        (s₁ = .star ∧ s₂ = .box ∧ s₃ = .box) ∨
        (s₁ = .box ∧ s₂ = .star ∧ s₃ = .star) := Iff.rfl

/-- Girard's higher-order polymorphic calculus $\lambda\omega$ ($F_\omega$) as a PTS over
`CubeSort`, with axiom $* : \square$ and product rules $(*, *, *)$, $(\square, *, *)$, and
$(\square, \square, \square)$. -/
def lambdaOmegaPTS : PTS CubeSort where
  ax s₁ s₂ := s₁ = .star ∧ s₂ = .box
  rule s₁ s₂ s₃ :=
    (s₁ = .star ∧ s₂ = .star ∧ s₃ = .star) ∨
      (s₁ = .box ∧ s₂ = .star ∧ s₃ = .star) ∨
      (s₁ = .box ∧ s₂ = .box ∧ s₃ = .box)

@[simp, grind =]
lemma lambdaOmegaPTS_ax {s₁ s₂ : CubeSort} :
    lambdaOmegaPTS.ax s₁ s₂ ↔ s₁ = .star ∧ s₂ = .box := Iff.rfl

@[simp, grind =]
lemma lambdaOmegaPTS_rule {s₁ s₂ s₃ : CubeSort} :
    lambdaOmegaPTS.rule s₁ s₂ s₃ ↔
      (s₁ = .star ∧ s₂ = .star ∧ s₃ = .star) ∨
        (s₁ = .box ∧ s₂ = .star ∧ s₃ = .star) ∨
        (s₁ = .box ∧ s₂ = .box ∧ s₃ = .box) := Iff.rfl

/-- Coquand–Huet Calculus of Constructions ($\lambda\text{C}$) as a PTS over `CubeSort`, with axiom
$* : \square$ and all product rules $(s_1, s_2, s_2)$ for $s_1, s_2 \in \{*, \square\}$. -/
def calculusOfConstructionsPTS : PTS CubeSort where
  ax s₁ s₂ := s₁ = .star ∧ s₂ = .box
  rule _ s₂ s₃ := s₂ = s₃

@[simp, grind =]
lemma calculusOfConstructionsPTS_ax {s₁ s₂ : CubeSort} :
    calculusOfConstructionsPTS.ax s₁ s₂ ↔ s₁ = .star ∧ s₂ = .box := Iff.rfl

@[simp, grind =]
lemma calculusOfConstructionsPTS_rule {s₁ s₂ s₃ : CubeSort} :
    calculusOfConstructionsPTS.rule s₁ s₂ s₃ ↔ s₂ = s₃ := Iff.rfl

/-! ### Context Validity, Free-Variable Scoping, Uniqueness, and Constructor Inversions -/

section Metatheory

variable {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}

/-- Context Validity: every derivable typing judgment `HasType P Γ M A` has a valid context `Γ`. -/
theorem validCtx_of_hasType {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱} (h : HasType P Γ M A) :
    ValidCtx P Γ :=
  @HasType.rec 𝒮 𝒱 _ P (fun _ _ ↦ True) (fun Γ _ _ _ ↦ ValidCtx P Γ)
    trivial (fun _ _ _ _ _ ↦ trivial) (fun hΓ _ _ ↦ hΓ) (fun hΓ _ _ ↦ hΓ)
    (fun _ _ _ _ ihA _ ↦ ihA) (fun _ _ _ _ _ _ ihA _ _ ↦ ihA)
    (fun _ _ ihM _ ↦ ihM) (fun _ _ _ ihM _ ↦ ihM) Γ M A h

/-- Uniqueness of context bindings: if `Γ` is a valid context, each variable `x` is associated with
at most one type in `Γ`. -/
theorem eq_of_validCtx_of_mem {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {A B : Term 𝒮 𝒱}
    (hΓ : ValidCtx P Γ) (hA : (x, A) ∈ Γ) (hB : (x, B) ∈ Γ) : A = B := by
  induction Γ with
  | nil => nomatch hA
  | cons hd tl ih =>
    rcases hd with ⟨y, C⟩
    obtain ⟨hΓ', _, hy⟩ := validCtx_cons_iff.mp hΓ
    rcases List.mem_cons.mp hA with hA_eq | hA_tl <;>
      rcases List.mem_cons.mp hB with hB_eq | hB_tl
    · cases hA_eq; cases hB_eq; rfl
    · cases hA_eq; exact absurd (mem_domCtx_iff.mpr ⟨B, hB_tl⟩) hy
    · cases hB_eq; exact absurd (mem_domCtx_iff.mpr ⟨A, hA_tl⟩) hy
    · exact ih hΓ' hA_tl hB_tl

private lemma mem_domCtx_of_mem_removeVar_unarySub {Γ : Ctx 𝒮 𝒱} {x y : 𝒱} {A M : Term 𝒮 𝒱}
    (hy : y ∉ removeVar x (fv M))
    (ih : ∀ w ∈ fv (unarySub M x (.var y)), w ∈ domCtx ((y, A) :: Γ))
    (z : 𝒱) (hz : z ∈ removeVar x (fv M)) : z ∈ domCtx Γ := by
  have hzy : z ≠ y := fun h ↦ hy (h ▸ hz)
  have ⟨hzM, hzx⟩ := mem_removeVar_iff.mp hz
  have hz_sub : z ∈ fv (unarySub M x (.var y)) := by
    rw [unarySub_def, mem_fv_sub_iff]; exact ⟨z, hzM, by simp [hzx]⟩
  rcases List.mem_cons.mp (ih z hz_sub) with rfl | hzΓ
  · exact absurd rfl hzy
  · exact hzΓ

private lemma mem_domCtx_of_fv_unarySub {Γ : Ctx 𝒮 𝒱} {x z : 𝒱} {A B N : Term 𝒮 𝒱}
    (ihPi : ∀ w ∈ fv (.pi x A B), w ∈ domCtx Γ) (ihN : ∀ w ∈ fv N, w ∈ domCtx Γ)
    (hz : z ∈ fv (unarySub B x N)) : z ∈ domCtx Γ := by
  rw [unarySub_def, mem_fv_sub_iff] at hz
  rcases hz with ⟨u, huB, hzu⟩
  by_cases hux : u = x
  · subst hux; simp only [updateSub_self] at hzu; exact ihN z hzu
  · simp only [updateSub_of_ne _ _ hux, idSub_apply, fv_var, List.mem_singleton] at hzu
    subst hzu
    exact ihPi z (List.mem_append_right _ (mem_removeVar_iff.mpr ⟨huB, hux⟩))

/-- Free-variable scoping for well-typed judgments: every free variable of `M` or `A` in a
derivable judgment `HasType P Γ M A` belongs to `domCtx Γ`. -/
theorem fv_subset_domCtx_of_hasType {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱} (h : HasType P Γ M A) :
    (∀ z ∈ fv M, z ∈ domCtx Γ) ∧ (∀ z ∈ fv A, z ∈ domCtx Γ) :=
  @HasType.rec 𝒮 𝒱 _ P
    (fun Γ _ ↦ ∀ p ∈ Γ, ∀ z ∈ fv p.2, z ∈ domCtx Γ)
    (fun Γ M A _ ↦ (∀ z ∈ fv M, z ∈ domCtx Γ) ∧ (∀ z ∈ fv A, z ∈ domCtx Γ))
    (fun _ hp ↦ nomatch hp)
    (fun _ _ _ ihΓ ihA p hp z hz ↦ by
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact List.mem_cons_of_mem _ (ihA.1 z hz)
      · exact List.mem_cons_of_mem _ (ihΓ p hp' z hz))
    (fun _ _ _ ↦ ⟨by simp, by simp⟩)
    (fun _ hmem ihΓ ↦
      ⟨fun z hz ↦ by
        simp only [fv_var, List.mem_singleton] at hz; subst hz
        exact mem_domCtx_iff.mpr ⟨_, hmem⟩,
       fun z hz ↦ ihΓ _ hmem z hz⟩)
    (fun _ _ _ hy ihA ihB ↦
      ⟨fun z hz ↦ (List.mem_append.mp hz).elim (ihA.1 z)
        (mem_domCtx_of_mem_removeVar_unarySub hy ihB.1 z),
       by simp⟩)
    (fun _ _ _ _ hzM hzB ihA ihM ihB ↦
      ⟨fun w hw ↦ (List.mem_append.mp hw).elim (ihA.1 w)
        (mem_domCtx_of_mem_removeVar_unarySub hzM ihM.1 w),
       fun w hw ↦ (List.mem_append.mp hw).elim (ihA.1 w)
        (mem_domCtx_of_mem_removeVar_unarySub hzB ihB.1 w)⟩)
    (fun _ _ ihM ihN ↦
      ⟨fun z hz ↦ (List.mem_append.mp hz).elim (ihM.1 z) (ihN.1 z),
       fun _ hz ↦ mem_domCtx_of_fv_unarySub ihM.2 ihN.1 hz⟩)
    (fun _ _ _ ihM ihB ↦ ⟨ihM.1, ihB.1⟩)
    Γ M A h

private lemma fv_subset_domCtx_validCtx {Γ : Ctx 𝒮 𝒱} (hΓ : ValidCtx P Γ)
    {x : 𝒱} {A : Term 𝒮 𝒱} (hmem : (x, A) ∈ Γ) (z : 𝒱) (hz : z ∈ fv A) :
    z ∈ domCtx Γ := by
  induction Γ with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨y, C⟩
    obtain ⟨hΓ', ⟨_, hC⟩, _⟩ := validCtx_cons_iff.mp hΓ
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; exact List.mem_cons_of_mem _ ((fv_subset_domCtx_of_hasType hC).1 z hz)
    · exact List.mem_cons_of_mem _ (ih hΓ' htl)

/-- Inversion of Sorts: if `Term.const s` has type `A` in `Γ`, then `Γ` is valid and `A` is
$\beta$-convertible to `Term.const t` for some sort `t` with `P.ax s t`. -/
theorem hasType_const_inversion {Γ : Ctx 𝒮 𝒱} {s : 𝒮} {A : Term 𝒮 𝒱}
    (h : HasType P Γ (.const s) A) :
    ∃ t, ValidCtx P Γ ∧ P.ax s t ∧ BetaConv A (.const t) :=
  @HasType.rec 𝒮 𝒱 _ P (fun _ _ ↦ True)
    (fun Γ₀ M₀ A₀ _ ↦ M₀ = .const s → ∃ t, ValidCtx P Γ₀ ∧ P.ax s t ∧ BetaConv A₀ (.const t))
    trivial (fun _ _ _ _ _ ↦ trivial)
    (fun hΓ hax _ heq ↦ by cases heq; exact ⟨_, hΓ, hax, .refl _⟩)
    (fun _ _ _ heq ↦ by cases heq) (fun _ _ _ _ _ _ heq ↦ by cases heq)
    (fun _ _ _ _ _ _ _ _ _ heq ↦ by cases heq) (fun _ _ _ _ heq ↦ by cases heq)
    (fun _ _ hconv ihM _ heq ↦ let ⟨t, hΓ, hax, hAt⟩ := ihM heq
      ⟨t, hΓ, hax, hconv.symm.trans hAt⟩)
    Γ (.const s) A h rfl

/-- Inversion of Variables: if `Term.var x` has type `A` in `Γ`, then `Γ` is valid and `A` is
$\beta$-convertible to some type `B` with `(x, B) ∈ Γ`. -/
theorem hasType_var_inversion {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {A : Term 𝒮 𝒱}
    (h : HasType P Γ (.var x) A) :
    ∃ B, ValidCtx P Γ ∧ (x, B) ∈ Γ ∧ BetaConv A B :=
  @HasType.rec 𝒮 𝒱 _ P (fun _ _ ↦ True)
    (fun Γ₀ M₀ A₀ _ ↦ M₀ = .var x → ∃ B, ValidCtx P Γ₀ ∧ (x, B) ∈ Γ₀ ∧ BetaConv A₀ B)
    trivial (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ heq ↦ by cases heq)
    (fun hΓ hmem _ heq ↦ by cases heq; exact ⟨_, hΓ, hmem, .refl _⟩)
    (fun _ _ _ _ _ _ heq ↦ by cases heq) (fun _ _ _ _ _ _ _ _ _ heq ↦ by cases heq)
    (fun _ _ _ _ heq ↦ by cases heq)
    (fun _ _ hconv ihM _ heq ↦ let ⟨B, hΓ, hmem, hAB⟩ := ihM heq
      ⟨B, hΓ, hmem, hconv.symm.trans hAB⟩)
    Γ (.var x) A h rfl

/-- Inversion of $\Pi$-types: if `Term.pi x A B` has type `C` in `Γ`, then `A` and a freshly
opened body `unarySub B x (.var y)` are well-sorted under a PTS rule `(s₁, s₂, s₃)` with `C`
$\beta$-convertible to `Term.const s₃`. -/
theorem hasType_pi_inversion {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {A B C : Term 𝒮 𝒱}
    (h : HasType P Γ (.pi x A B) C) :
    ∃ s₁ s₂ s₃ y, P.rule s₁ s₂ s₃ ∧ HasType P Γ A (.const s₁) ∧
      y ∉ removeVar x (fv B) ∧
      HasType P ((y, A) :: Γ) (unarySub B x (.var y)) (.const s₂) ∧
      BetaConv C (.const s₃) :=
  @HasType.rec 𝒮 𝒱 _ P (fun _ _ ↦ True)
    (fun Γ₀ M₀ C₀ _ ↦ M₀ = .pi x A B →
      ∃ s₁ s₂ s₃ y, P.rule s₁ s₂ s₃ ∧ HasType P Γ₀ A (.const s₁) ∧
        y ∉ removeVar x (fv B) ∧
        HasType P ((y, A) :: Γ₀) (unarySub B x (.var y)) (.const s₂) ∧
        BetaConv C₀ (.const s₃))
    trivial (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ heq ↦ by cases heq) (fun _ _ _ heq ↦ by cases heq)
    (fun hA hB hrule hy _ _ heq ↦ by cases heq; exact ⟨_, _, _, _, hrule, hA, hy, hB, .refl _⟩)
    (fun _ _ _ _ _ _ _ _ _ heq ↦ by cases heq) (fun _ _ _ _ heq ↦ by cases heq)
    (fun _ _ hconv ihM _ heq ↦ let ⟨s₁, s₂, s₃, y, hrule, hA, hy, hB, hCs⟩ := ihM heq
      ⟨s₁, s₂, s₃, y, hrule, hA, hy, hB, hconv.symm.trans hCs⟩)
    Γ (.pi x A B) C h rfl

/-- Inversion of $\lambda$-abstractions: if `Term.lam x A M` has type `C` in `Γ`, then `C` is
$\beta$-convertible to a well-sorted dependent product `Term.pi x' A B` whose freshly opened body
types the freshly opened body of `M`. -/
theorem hasType_lam_inversion {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {A M C : Term 𝒮 𝒱}
    (h : HasType P Γ (.lam x A M) C) :
    ∃ s x' y B, y ∉ removeVar x (fv M) ∧ y ∉ removeVar x' (fv B) ∧
      HasType P ((y, A) :: Γ) (unarySub M x (.var y)) (unarySub B x' (.var y)) ∧
      HasType P Γ (.pi x' A B) (.const s) ∧
      BetaConv C (.pi x' A B) :=
  @HasType.rec 𝒮 𝒱 _ P (fun _ _ ↦ True)
    (fun Γ₀ M₀ C₀ _ ↦ M₀ = .lam x A M →
      ∃ s x' y B, y ∉ removeVar x (fv M) ∧ y ∉ removeVar x' (fv B) ∧
        HasType P ((y, A) :: Γ₀) (unarySub M x (.var y)) (unarySub B x' (.var y)) ∧
        HasType P Γ₀ (.pi x' A B) (.const s) ∧
        BetaConv C₀ (.pi x' A B))
    trivial (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ heq ↦ by cases heq) (fun _ _ _ heq ↦ by cases heq)
    (fun _ _ _ _ _ _ heq ↦ by cases heq)
    (fun hA hM hB hrule hzM hzB _ _ _ heq ↦ by
      cases heq; exact ⟨_, _, _, _, hzM, hzB, hM, .prod hA hB hrule hzB, .refl _⟩)
    (fun _ _ _ _ heq ↦ by cases heq)
    (fun _ _ hconv ihM _ heq ↦ let ⟨s, x', y, B, hyM, hyB, hbody, hpi, hCpi⟩ := ihM heq
      ⟨s, x', y, B, hyM, hyB, hbody, hpi, hconv.symm.trans hCpi⟩)
    Γ (.lam x A M) C h rfl

/-- Inversion of Applications: if `Term.app M N` has type `C` in `Γ`, then `M` has some product
type `Term.pi x A B`, `N` has type `A`, and `C` is $\beta$-convertible to `unarySub B x N`. -/
theorem hasType_app_inversion {Γ : Ctx 𝒮 𝒱} {M N C : Term 𝒮 𝒱}
    (h : HasType P Γ (.app M N) C) :
    ∃ x A B, HasType P Γ M (.pi x A B) ∧ HasType P Γ N A ∧ BetaConv C (unarySub B x N) :=
  @HasType.rec 𝒮 𝒱 _ P (fun _ _ ↦ True)
    (fun Γ₀ M₀ C₀ _ ↦ M₀ = .app M N →
      ∃ x A B, HasType P Γ₀ M (.pi x A B) ∧ HasType P Γ₀ N A ∧ BetaConv C₀ (unarySub B x N))
    trivial (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ heq ↦ by cases heq) (fun _ _ _ heq ↦ by cases heq)
    (fun _ _ _ _ _ _ heq ↦ by cases heq) (fun _ _ _ _ _ _ _ _ _ heq ↦ by cases heq)
    (fun hM hN _ _ heq ↦ by cases heq; exact ⟨_, _, _, hM, hN, .refl _⟩)
    (fun _ _ hconv ihM _ heq ↦ let ⟨x, A, B, hM, hN, hCB⟩ := ihM heq
      ⟨x, A, B, hM, hN, hconv.symm.trans hCB⟩)
    Γ (.app M N) C h rfl

end Metatheory

/-! ### Domain-Annotated Auxiliary Typing Judgment and Simultaneous Substitution Infrastructure -/

section AuxInfrastructure

variable {𝒮 𝒱 : Type*} [Denumerable 𝒱]

mutual

private inductive ValidCtxAux (P : PTS 𝒮) : Ctx 𝒮 𝒱 → Prop
  | nil : ValidCtxAux P []
  | cons {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {A : Term 𝒮 𝒱} {s : 𝒮} :
      ValidCtxAux P Γ → HasTypeAux P Γ A (.const s) → x ∉ domCtx Γ →
      ValidCtxAux P ((x, A) :: Γ)

private inductive HasTypeAux (P : PTS 𝒮) : Ctx 𝒮 𝒱 → Term 𝒮 𝒱 → Term 𝒮 𝒱 → Prop
  | sort {Γ : Ctx 𝒮 𝒱} {s₁ s₂ : 𝒮} :
      ValidCtxAux P Γ → P.ax s₁ s₂ → HasTypeAux P Γ (.const s₁) (.const s₂)
  | var {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {A : Term 𝒮 𝒱} :
      ValidCtxAux P Γ → (x, A) ∈ Γ → HasTypeAux P Γ (.var x) A
  | prod {Γ : Ctx 𝒮 𝒱} {x y : 𝒱} {A B : Term 𝒮 𝒱} {s₁ s₂ s₃ : 𝒮} :
      HasTypeAux P Γ A (.const s₁) →
      HasTypeAux P ((y, A) :: Γ) (unarySub B x (.var y)) (.const s₂) →
      P.rule s₁ s₂ s₃ →
      y ∉ removeVar x (fv B) →
      HasTypeAux P Γ (.pi x A B) (.const s₃)
  | abs {Γ : Ctx 𝒮 𝒱} {x y z : 𝒱} {A M B : Term 𝒮 𝒱} {s₁ s₂ s₃ : 𝒮} :
      HasTypeAux P Γ A (.const s₁) →
      HasTypeAux P ((z, A) :: Γ) (unarySub M x (.var z)) (unarySub B y (.var z)) →
      HasTypeAux P ((z, A) :: Γ) (unarySub B y (.var z)) (.const s₂) →
      P.rule s₁ s₂ s₃ →
      z ∉ removeVar x (fv M) →
      z ∉ removeVar y (fv B) →
      HasTypeAux P Γ (.lam x A M) (.pi y A B)
  | app {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {M N A B : Term 𝒮 𝒱} {s₁ : 𝒮} :
      HasTypeAux P Γ M (.pi x A B) →
      HasTypeAux P Γ N A →
      HasTypeAux P Γ A (.const s₁) →
      HasTypeAux P Γ (.app M N) (unarySub B x N)
  | conv {Γ : Ctx 𝒮 𝒱} {M A B : Term 𝒮 𝒱} {s : 𝒮} :
      HasTypeAux P Γ M A →
      HasTypeAux P Γ B (.const s) →
      BetaConv A B →
      HasTypeAux P Γ M B

end

section WithPTS

variable {P : PTS 𝒮}

private lemma hasTypeAux_to_hasType {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱} (h : HasTypeAux P Γ M A) :
    HasType P Γ M A :=
  @HasTypeAux.rec 𝒮 𝒱 _ P (fun Γ _ ↦ ValidCtx P Γ) (fun Γ M A _ ↦ HasType P Γ M A)
    .nil (fun _ _ hx ihΓ ihA ↦ .cons ihΓ ihA hx)
    (fun _ hax ihΓ ↦ .sort ihΓ hax) (fun _ hmem ihΓ ↦ .var ihΓ hmem)
    (fun _ _ hrule hy ihA ihB ↦ .prod ihA ihB hrule hy)
    (fun _ _ _ hrule hzM hzB ihA ihM ihB ↦ .abs ihA ihM ihB hrule hzM hzB)
    (fun _ _ _ ihM ihN _ ↦ .app ihM ihN) (fun _ _ hconv ihM ihB ↦ .conv ihM ihB hconv)
    Γ M A h

private lemma validCtxAux_to_validCtx {Γ : Ctx 𝒮 𝒱} (h : ValidCtxAux P Γ) : ValidCtx P Γ :=
  @ValidCtxAux.rec 𝒮 𝒱 _ P (fun Γ _ ↦ ValidCtx P Γ) (fun Γ M A _ ↦ HasType P Γ M A)
    .nil (fun _ _ hx ihΓ ihA ↦ .cons ihΓ ihA hx)
    (fun _ hax ihΓ ↦ .sort ihΓ hax) (fun _ hmem ihΓ ↦ .var ihΓ hmem)
    (fun _ _ hrule hy ihA ihB ↦ .prod ihA ihB hrule hy)
    (fun _ _ _ hrule hzM hzB ihA ihM ihB ↦ .abs ihA ihM ihB hrule hzM hzB)
    (fun _ _ _ ihM ihN _ ↦ .app ihM ihN) (fun _ _ hconv ihM ihB ↦ .conv ihM ihB hconv)
    Γ h

private lemma validCtxAux_cons_iff {x : 𝒱} {A : Term 𝒮 𝒱} {Γ : Ctx 𝒮 𝒱} :
    ValidCtxAux P ((x, A) :: Γ) ↔
      ValidCtxAux P Γ ∧ (∃ s, HasTypeAux P Γ A (.const s)) ∧ x ∉ domCtx Γ :=
  ⟨fun h ↦ by cases h with | cons hΓ hA hx => exact ⟨hΓ, ⟨_, hA⟩, hx⟩,
    fun ⟨hΓ, ⟨_, hA⟩, hx⟩ ↦ .cons hΓ hA hx⟩

private lemma validCtxAux_of_hasTypeAux {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱} (h : HasTypeAux P Γ M A) :
    ValidCtxAux P Γ :=
  @HasTypeAux.rec 𝒮 𝒱 _ P (fun _ _ ↦ True) (fun Γ _ _ _ ↦ ValidCtxAux P Γ)
    trivial (fun _ _ _ _ _ ↦ trivial) (fun hΓ _ _ ↦ hΓ) (fun hΓ _ _ ↦ hΓ)
    (fun _ _ _ _ ihA _ ↦ ihA) (fun _ _ _ _ _ _ ihA _ _ ↦ ihA)
    (fun _ _ _ ihM _ _ ↦ ihM) (fun _ _ _ ihM _ ↦ ihM) Γ M A h

private lemma hasTypeAux_pi_inversion {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {A B C : Term 𝒮 𝒱}
    (h : HasTypeAux P Γ (.pi x A B) C) :
    ∃ s₁ s₂ s₃ y, P.rule s₁ s₂ s₃ ∧ HasTypeAux P Γ A (.const s₁) ∧
      y ∉ removeVar x (fv B) ∧
      HasTypeAux P ((y, A) :: Γ) (unarySub B x (.var y)) (.const s₂) ∧
      BetaConv C (.const s₃) :=
  @HasTypeAux.rec 𝒮 𝒱 _ P (fun _ _ ↦ True)
    (fun Γ₀ M₀ C₀ _ ↦ M₀ = .pi x A B →
      ∃ s₁ s₂ s₃ y, P.rule s₁ s₂ s₃ ∧ HasTypeAux P Γ₀ A (.const s₁) ∧
        y ∉ removeVar x (fv B) ∧
        HasTypeAux P ((y, A) :: Γ₀) (unarySub B x (.var y)) (.const s₂) ∧
        BetaConv C₀ (.const s₃))
    trivial (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ heq ↦ by cases heq) (fun _ _ _ heq ↦ by cases heq)
    (fun hA hB hrule hy _ _ heq ↦ by cases heq; exact ⟨_, _, _, _, hrule, hA, hy, hB, .refl _⟩)
    (fun _ _ _ _ _ _ _ _ _ heq ↦ by cases heq) (fun _ _ _ _ _ _ heq ↦ by cases heq)
    (fun _ _ hconv ihM _ heq ↦ let ⟨s₁, s₂, s₃, y, hrule, hA, hy, hB, hCs⟩ := ihM heq
      ⟨s₁, s₂, s₃, y, hrule, hA, hy, hB, hconv.symm.trans hCs⟩)
    Γ (.pi x A B) C h rfl

private lemma mem_removeVar_iff_of_binder_eq {x x' w z : 𝒱} {M M' : Term 𝒮 𝒱}
    (hw : w ∉ removeVar x (fv M)) (hw' : w ∉ removeVar x' (fv M'))
    (heq : unarySub M x (.var w) = unarySub M' x' (.var w)) :
    z ∈ removeVar x (fv M) ↔ z ∈ removeVar x' (fv M') := by
  let q := chiPrime [z]
  have hzq : z ≠ q := fun h ↦ chiPrime_not_mem [z] (List.mem_singleton.mpr h.symm)
  have hα : AlphaConv (.pi x (.var q) M) (.pi x' (.var q) M') :=
    .pi w (.var q) hw hw' heq
  simpa [hzq] using mem_fv_iff_of_alphaConv hα (z := z)

private def AlphaConvCtx (Γ Γ' : Ctx 𝒮 𝒱) : Prop :=
  List.Forall₂ (fun p q ↦ p.1 = q.1 ∧ AlphaConv p.2 q.2) Γ Γ'

private lemma domCtx_eq_of_alphaConvCtx {Γ Γ' : Ctx 𝒮 𝒱} (h : AlphaConvCtx Γ Γ') :
    domCtx Γ = domCtx Γ' := by
  induction h with
  | nil => rfl
  | @cons p q _ _ hp _ ih =>
    rcases p with ⟨_, _⟩; rcases q with ⟨_, _⟩; rcases hp with ⟨rfl, _⟩; simp [ih]

private lemma exists_mem_of_alphaConvCtx {Γ Γ' : Ctx 𝒮 𝒱} {x : 𝒱} {A : Term 𝒮 𝒱}
    (h : AlphaConvCtx Γ Γ') (hmem : (x, A) ∈ Γ) :
    ∃ A', (x, A') ∈ Γ' ∧ AlphaConv A A' := by
  induction h with
  | nil => nomatch hmem
  | @cons p q _ _ hp _ ih =>
    rcases p with ⟨u, C⟩; rcases q with ⟨_, C'⟩; rcases hp with ⟨rfl, hCα⟩
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; exact ⟨C', List.mem_cons_self, hCα⟩
    · obtain ⟨A', hmem', hAα⟩ := ih htl
      exact ⟨A', List.mem_cons_of_mem _ hmem', hAα⟩

private def mapIdCtx (Γ : Ctx 𝒮 𝒱) : Ctx 𝒮 𝒱 :=
  Γ.map (fun p ↦ (p.1, sub p.2 idSub))

@[simp]
private lemma domCtx_mapIdCtx (Γ : Ctx 𝒮 𝒱) : domCtx (mapIdCtx Γ) = domCtx Γ := by
  simp [domCtx, mapIdCtx]

private lemma alphaConvCtx_mapIdCtx (Γ : Ctx 𝒮 𝒱) : AlphaConvCtx (mapIdCtx Γ) Γ := by
  induction Γ with
  | nil => exact .nil
  | cons hd _ ih => exact .cons ⟨rfl, alphaConv_sub_idSub hd.2⟩ ih

private theorem hasTypeAux_alpha_forward {Γ Γ' : Ctx 𝒮 𝒱} {M M' A : Term 𝒮 𝒱}
    (h : HasTypeAux P Γ M A) (hΓα : AlphaConvCtx Γ Γ') (hMα : AlphaConv M M') :
    ∃ A', HasTypeAux P Γ' M' A' ∧ AlphaConv A A' :=
  @HasTypeAux.rec 𝒮 𝒱 _ P
    (fun Γ _ ↦ ∀ (Γ' : Ctx 𝒮 𝒱), AlphaConvCtx Γ Γ' → ValidCtxAux P Γ')
    (fun Γ M A _ ↦ ∀ (Γ' : Ctx 𝒮 𝒱) (M' : Term 𝒮 𝒱),
      AlphaConvCtx Γ Γ' → AlphaConv M M' → ∃ A', HasTypeAux P Γ' M' A' ∧ AlphaConv A A')
    (fun _ hα ↦ by cases hα; exact .nil)
    (fun _ _ hx ihΓ ihA _ hα ↦ by
      cases hα with
      | @cons _ q tl₁ tl₂ hp htl =>
        rcases q with ⟨_, A'⟩; rcases hp with ⟨rfl, hAα⟩
        obtain ⟨S', hA', hSα⟩ := ihA tl₂ A' htl hAα
        rw [alphaConv_const_iff] at hSα; subst hSα
        exact .cons (ihΓ tl₂ htl) hA' (domCtx_eq_of_alphaConvCtx htl ▸ hx))
    (fun _ hax ihΓ Γ' M' hΓα hMα ↦ by
      rw [alphaConv_const_iff] at hMα; subst hMα
      exact ⟨_, .sort (ihΓ Γ' hΓα) hax, .const _⟩)
    (fun _ hmem ihΓ Γ' M' hΓα hMα ↦ by
      rw [alphaConv_var_iff] at hMα; subst hMα
      obtain ⟨A', hmem', hAα⟩ := exists_mem_of_alphaConvCtx hΓα hmem
      exact ⟨A', .var (ihΓ Γ' hΓα) hmem', hAα⟩)
    (fun {Γ₀ x y A₀ B₀ s₁ s₂ s₃} _ _ hrule hy ihA ihB Γ' M' hΓα hMα ↦ by
      rcases alphaConv_pi_iff.mp hMα with ⟨x', A', B', w, rfl, hAα, hw, hw', heq⟩
      obtain ⟨S₁, hA', hS₁⟩ := ihA Γ' A' hΓα hAα
      rw [alphaConv_const_iff] at hS₁; subst hS₁
      have hy' : y ∉ removeVar x' (fv B') :=
        fun hm ↦ hy ((mem_removeVar_iff_of_binder_eq hw hw' heq).mpr hm)
      have hsub_eq := unarySub_eq_of_alphaConv_binder hw hw' heq (.var y)
      obtain ⟨S₂, hB', hS₂⟩ :=
        ihB ((y, A') :: Γ') (unarySub B' x' (.var y)) (.cons ⟨rfl, hAα⟩ hΓα) (hsub_eq ▸ .refl _)
      rw [alphaConv_const_iff] at hS₂; subst hS₂
      exact ⟨_, .prod hA' hB' hrule hy', .const _⟩)
    (fun {Γ₀ x y z A₀ M₀ B₀ s₁ s₂ s₃} _ _ _ hrule hzM hzB ihA ihM ihB Γ' M₀' hΓα hMα ↦ by
      rcases alphaConv_lam_iff.mp hMα with ⟨x', A', M', w, rfl, hAα, hw, hw', heq⟩
      obtain ⟨S₁, hA', hS₁⟩ := ihA Γ' A' hΓα hAα
      rw [alphaConv_const_iff] at hS₁; subst hS₁
      have hzM' : z ∉ removeVar x' (fv M') :=
        fun hm ↦ hzM ((mem_removeVar_iff_of_binder_eq hw hw' heq).mpr hm)
      have hsub_eq := unarySub_eq_of_alphaConv_binder hw hw' heq (.var z)
      have hΓzα : AlphaConvCtx ((z, A₀) :: Γ₀) ((z, A') :: Γ') := .cons ⟨rfl, hAα⟩ hΓα
      obtain ⟨C', hM', hCα⟩ :=
        ihM ((z, A') :: Γ') (unarySub M' x' (.var z)) hΓzα (hsub_eq ▸ .refl _)
      obtain ⟨S₂, hB', hS₂⟩ :=
        ihB ((z, A') :: Γ') (unarySub B₀ y (.var z)) hΓzα (.refl _)
      rw [alphaConv_const_iff] at hS₂; subst hS₂
      have hM_conv := HasTypeAux.conv hM' hB' (BetaConv.of_alphaConv hCα.symm)
      exact ⟨_, .abs hA' hM_conv hB' hrule hzM' hzB, .pi_congr hAα (.refl _)⟩)
    (fun {Γ₀ x M₀ N₀ A₀ B₀ s₁} _ _ _ ihM ihN ihA Γ' M₀' hΓα hMα ↦ by
      rcases alphaConv_app_iff.mp hMα with ⟨M', N', rfl, hM₁α, hN₁α⟩
      obtain ⟨T', hM', hTα⟩ := ihM Γ' M' hΓα hM₁α
      rcases alphaConv_pi_iff.mp hTα with ⟨x', A', B', w, rfl, hAα, hw, hw', heq⟩
      obtain ⟨D', hN', hDα⟩ := ihN Γ' N' hΓα hN₁α
      obtain ⟨S₁, hA', hS₁⟩ := ihA Γ' A' hΓα hAα
      rw [alphaConv_const_iff] at hS₁; subst hS₁
      have hN_conv := HasTypeAux.conv hN' hA' (BetaConv.of_alphaConv (hDα.symm.trans hAα))
      have hresα : AlphaConv (unarySub B₀ x N₀) (unarySub B' x' N') :=
        unarySub_eq_of_alphaConv_binder hw hw' heq N' ▸ alphaConv_unarySub (.refl _) hN₁α
      exact ⟨_, .app hM' hN_conv hA', hresα⟩)
    (fun {Γ₀ M₀ A₀ B₀ s} _ _ hconv ihM ihB Γ' M' hΓα hMα ↦ by
      obtain ⟨A', hM', hAα⟩ := ihM Γ' M' hΓα hMα
      obtain ⟨S, hB', hSα⟩ := ihB Γ' B₀ hΓα (.refl _)
      rw [alphaConv_const_iff] at hSα; subst hSα
      exact ⟨_, .conv hM' hB' ((BetaConv.of_alphaConv hAα.symm).trans hconv), .refl _⟩)
    Γ M A h Γ' M' hΓα hMα

private def varSub (f : 𝒱 → 𝒱) : Sub 𝒮 𝒱 := fun v ↦ .var (f v)

omit [Denumerable 𝒱] in
@[simp]
private lemma varSub_apply (f : 𝒱 → 𝒱) (v : 𝒱) : varSub (𝒮 := 𝒮) f v = .var (f v) := rfl

omit [Denumerable 𝒱] in
@[simp]
private lemma varSub_id : varSub (𝒮 := 𝒮) (id : 𝒱 → 𝒱) = idSub := rfl

private lemma varSub_ite_eq_updateSub (f : 𝒱 → 𝒱) (y y' : 𝒱) :
    varSub (𝒮 := 𝒮) (fun u ↦ if Encodable.encode u == Encodable.encode y then y' else f u) =
      updateSub (varSub f) y (.var y') := by
  funext v
  by_cases hvy : v = y <;> simp [varSub, Encodable.encode_inj, hvy]

private def IsIdNorm (M : Term 𝒮 𝒱) : Prop := sub M idSub = M

private def IsIdNormCtx (Γ : Ctx 𝒮 𝒱) : Prop := ∀ p ∈ Γ, IsIdNorm p.2

private lemma isIdNorm_sub_idSub (M : Term 𝒮 𝒱) : IsIdNorm (sub M idSub) := sub_idSub_idem M

private lemma isIdNorm_var (x : 𝒱) : IsIdNorm (.var x : Term 𝒮 𝒱) := rfl

private lemma isIdNorm_sub_of_fv {M : Term 𝒮 𝒱} {σ : Sub 𝒮 𝒱}
    (hσ : ∀ u ∈ fv M, IsIdNorm (σ u)) : IsIdNorm (sub M σ) := by
  rw [IsIdNorm, sub_sub]
  exact sub_congr_fv fun u hu ↦ hσ u hu

private lemma isIdNormCtx_mapIdCtx (Γ : Ctx 𝒮 𝒱) : IsIdNormCtx (mapIdCtx Γ) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
  exact isIdNorm_sub_idSub q.2

private lemma unarySub_sub_chi_eq_sub_unarySub {D : Term 𝒮 𝒱} {σ : Sub 𝒮 𝒱} {x y y' : 𝒱}
    (hy : y ∉ removeVar x (fv D))
    (hσ : ∀ u ∈ removeVar x (fv D), sub (σ u) idSub = σ u) :
    let w := chi (σ, removeVar x (fv D))
    unarySub (sub D (updateSub σ x (.var w))) w (.var y') =
      sub (unarySub D x (.var y)) (updateSub σ y (.var y')) := by
  intro w
  rw [← expand_upd hy, unarySub_def, sub_sub]
  apply sub_congr_fv
  intro u hu
  by_cases hux : u = x
  · subst hux; simp
  · have hu_rem : u ∈ removeVar x (fv D) := mem_removeVar_iff.mpr ⟨hu, hux⟩
    have hw_not : w ∉ fv (σ u) := chi_not_mem_fv hu_rem
    simp only [updateSub_of_ne _ _ hux]
    calc
      sub (σ u) (updateSub idSub w (.var y')) = sub (σ u) idSub :=
        sub_congr_fv fun v hv ↦ by
          have hvw : v ≠ w := fun h ↦ hw_not (h ▸ hv)
          simp [hvw]
      _ = σ u := hσ u hu_rem

private lemma unarySub_sub_chi_app_eq {B N : Term 𝒮 𝒱} {σ : Sub 𝒮 𝒱} {x : 𝒱}
    (hσ : ∀ u ∈ removeVar x (fv B), sub (σ u) idSub = σ u) :
    let w := chi (σ, removeVar x (fv B))
    unarySub (sub B (updateSub σ x (.var w))) w (sub N σ) = sub (unarySub B x N) σ := by
  intro w
  rw [unarySub_def, sub_sub, sub_unarySub]
  apply sub_congr_fv
  intro u hu
  by_cases hux : u = x
  · subst hux; simp
  · have hu_rem : u ∈ removeVar x (fv B) := mem_removeVar_iff.mpr ⟨hu, hux⟩
    have hw_not : w ∉ fv (σ u) := chi_not_mem_fv hu_rem
    simp only [updateSub_of_ne _ _ hux]
    calc
      sub (σ u) (updateSub idSub w (sub N σ)) = sub (σ u) idSub :=
        sub_congr_fv fun v hv ↦ by
          have hvw : v ≠ w := fun h ↦ hw_not (h ▸ hv)
          simp [hvw]
      _ = σ u := hσ u hu_rem

private lemma extend_var_map_mem {Γ Δ : Ctx 𝒮 𝒱} {y y' : 𝒱} {A : Term 𝒮 𝒱} {f : 𝒱 → 𝒱}
    (hΓ : ValidCtx P Γ) (hyΓ : y ∉ domCtx Γ) (hfvA : ∀ z ∈ fv A, z ∈ domCtx Γ)
    (hmap : ∀ u C, (u, C) ∈ Γ → (f u, sub C (varSub f)) ∈ Δ) :
    let f' : 𝒱 → 𝒱 := fun u ↦ if Encodable.encode u == Encodable.encode y then y' else f u
    ∀ u C, (u, C) ∈ (y, A) :: Γ →
      (f' u, sub C (varSub f')) ∈ (y', sub A (varSub f)) :: Δ := by
  intro f' u C hmem
  have hρ_eq : ∀ {T : Term 𝒮 𝒱}, (∀ z ∈ fv T, z ∈ domCtx Γ) →
      sub T (varSub f') = sub T (varSub f) := fun hfvT ↦
    sub_congr_fv fun z hz ↦ by
      have hzy : z ≠ y := fun h ↦ hyΓ (h ▸ hfvT z hz)
      simp [varSub, f', Encodable.encode_inj, hzy]
  rcases List.mem_cons.mp hmem with heq | htl
  · cases heq
    simp only [f', beq_self_eq_true, ↓reduceIte, hρ_eq hfvA]
    exact List.mem_cons_self
  · have huy : u ≠ y := fun h ↦ hyΓ (h ▸ mem_domCtx_iff.mpr ⟨C, htl⟩)
    simp only [f', beq_iff_eq, Encodable.encode_inj, huy, ↓reduceIte,
      hρ_eq (fun z hz ↦ fv_subset_domCtx_validCtx hΓ htl z hz)]
    exact List.mem_cons_of_mem _ (hmap u C htl)

private theorem hasTypeAux_sub_renaming {Γ Δ : Ctx 𝒮 𝒱} {M B : Term 𝒮 𝒱} {f : 𝒱 → 𝒱}
    (h : HasTypeAux P Γ M B) (hΔ : ValidCtxAux P Δ)
    (hmap : ∀ u C, (u, C) ∈ Γ → (f u, sub C (varSub f)) ∈ Δ) :
    HasTypeAux P Δ (sub M (varSub f)) (sub B (varSub f)) :=
  @HasTypeAux.rec 𝒮 𝒱 _ P
    (fun _ _ ↦ True)
    (fun Γ M B _ ↦ ∀ (Δ : Ctx 𝒮 𝒱) (f : 𝒱 → 𝒱), ValidCtxAux P Δ →
      (∀ u C, (u, C) ∈ Γ → (f u, sub C (varSub f)) ∈ Δ) →
      HasTypeAux P Δ (sub M (varSub f)) (sub B (varSub f)))
    trivial
    (fun _ _ _ _ _ ↦ trivial)
    (fun _ hax _ Δ _ hΔ _ ↦ .sort hΔ hax)
    (fun _ hmem _ Δ f hΔ hmap ↦ .var hΔ (hmap _ _ hmem))
    (fun {Γ₀ x y A₀ B₀ s₁ s₂ s₃} hA hB hrule hy ihA ihB Δ f hΔ hmap ↦ by
      obtain ⟨hΓ₀, _, hyΓ⟩ := validCtx_cons_iff.mp
        (validCtx_of_hasType (hasTypeAux_to_hasType hB))
      have hfvA := (fv_subset_domCtx_of_hasType (hasTypeAux_to_hasType hA)).1
      have hAΔ : HasTypeAux P Δ (sub A₀ (varSub f)) (.const s₁) := ihA Δ f hΔ hmap
      let w := chi (varSub (𝒮 := 𝒮) f, removeVar x (fv B₀))
      let B_ren := sub B₀ (updateSub (varSub f) x (.var w))
      let y' := chiPrime (domCtx Δ ++ removeVar w (fv B_ren))
      have hnot := chiPrime_not_mem (domCtx Δ ++ removeVar w (fv B_ren))
      have hy'Δ : y' ∉ domCtx Δ := fun hm ↦ hnot (List.mem_append_left _ hm)
      have hy'B : y' ∉ removeVar w (fv B_ren) := fun hm ↦ hnot (List.mem_append_right _ hm)
      let f' : 𝒱 → 𝒱 := fun u ↦ if Encodable.encode u == Encodable.encode y then y' else f u
      have hρ' : varSub (𝒮 := 𝒮) f' = updateSub (varSub f) y (.var y') :=
        varSub_ite_eq_updateSub f y y'
      have hB_ih := ihB ((y', sub A₀ (varSub f)) :: Δ) f' (.cons hΔ hAΔ hy'Δ)
        (extend_var_map_mem hΓ₀ hyΓ hfvA hmap)
      rw [hρ', sub_const, ← unarySub_sub_chi_eq_sub_unarySub hy (fun _ _ ↦ rfl)] at hB_ih
      simpa only [sub_pi, sub_const] using HasTypeAux.prod hAΔ hB_ih hrule hy'B)
    (fun {Γ₀ x y z A₀ M₀ B₀ s₁ s₂ s₃} hA hM _ hrule hzM hzB ihA ihM ihB Δ f hΔ hmap ↦ by
      obtain ⟨hΓ₀, _, hzΓ⟩ := validCtx_cons_iff.mp
        (validCtx_of_hasType (hasTypeAux_to_hasType hM))
      have hfvA := (fv_subset_domCtx_of_hasType (hasTypeAux_to_hasType hA)).1
      have hAΔ : HasTypeAux P Δ (sub A₀ (varSub f)) (.const s₁) := ihA Δ f hΔ hmap
      let wM := chi (varSub (𝒮 := 𝒮) f, removeVar x (fv M₀))
      let M_ren := sub M₀ (updateSub (varSub f) x (.var wM))
      let wB := chi (varSub (𝒮 := 𝒮) f, removeVar y (fv B₀))
      let B_ren := sub B₀ (updateSub (varSub f) y (.var wB))
      let bad := domCtx Δ ++ removeVar wM (fv M_ren) ++ removeVar wB (fv B_ren)
      let z' := chiPrime bad
      have hnot := chiPrime_not_mem bad
      have hz'Δ : z' ∉ domCtx Δ :=
        fun hm ↦ hnot (List.mem_append_left _ (List.mem_append_left _ hm))
      have hz'M : z' ∉ removeVar wM (fv M_ren) :=
        fun hm ↦ hnot (List.mem_append_left _ (List.mem_append_right _ hm))
      have hz'B : z' ∉ removeVar wB (fv B_ren) :=
        fun hm ↦ hnot (List.mem_append_right _ hm)
      let f' : 𝒱 → 𝒱 := fun u ↦ if Encodable.encode u == Encodable.encode z then z' else f u
      have hρ' : varSub (𝒮 := 𝒮) f' = updateSub (varSub f) z (.var z') :=
        varSub_ite_eq_updateSub f z z'
      have hmap' := extend_var_map_mem hΓ₀ hzΓ hfvA hmap (y' := z')
      have hM_ih := ihM ((z', sub A₀ (varSub f)) :: Δ) f' (.cons hΔ hAΔ hz'Δ) hmap'
      have hB_ih := ihB ((z', sub A₀ (varSub f)) :: Δ) f' (.cons hΔ hAΔ hz'Δ) hmap'
      rw [hρ', ← unarySub_sub_chi_eq_sub_unarySub hzM (fun _ _ ↦ rfl),
        ← unarySub_sub_chi_eq_sub_unarySub hzB (fun _ _ ↦ rfl)] at hM_ih
      rw [hρ', sub_const, ← unarySub_sub_chi_eq_sub_unarySub hzB (fun _ _ ↦ rfl)] at hB_ih
      simpa only [sub_lam, sub_pi] using HasTypeAux.abs hAΔ hM_ih hB_ih hrule hz'M hz'B)
    (fun _ _ _ ihM ihN ihA Δ f hΔ hmap ↦ by
      have hM_ih := ihM Δ f hΔ hmap
      rw [sub_pi] at hM_ih
      have hres := HasTypeAux.app hM_ih (ihN Δ f hΔ hmap) (ihA Δ f hΔ hmap)
      rwa [unarySub_sub_chi_app_eq (fun _ _ ↦ rfl)] at hres)
    (fun _ _ hconv ihM ihB Δ f hΔ hmap ↦
      .conv (ihM Δ f hΔ hmap) (ihB Δ f hΔ hmap) (betaConv_sub hconv))
    Γ M B h Δ f hΔ hmap

private lemma hasTypeAux_weakening_idNorm {Γ Δ : Ctx 𝒮 𝒱} {M B : Term 𝒮 𝒱}
    (h : HasTypeAux P Γ M B) (hM : IsIdNorm M) (hB : IsIdNorm B)
    (hΔ : ValidCtxAux P Δ) (hΔ_norm : IsIdNormCtx Δ) (hsub : ∀ p ∈ Γ, p ∈ Δ) :
    HasTypeAux P Δ M B := by
  have hren := hasTypeAux_sub_renaming (f := id) h hΔ fun u C hmem ↦ by
    have hmemΔ := hsub (u, C) hmem
    have hC : sub C idSub = C := hΔ_norm (u, C) hmemΔ
    rwa [varSub_id, hC]
  rwa [varSub_id, (hM : sub M idSub = M), (hB : sub B idSub = B)] at hren

private lemma extend_sub_idNorm_step {Γ₀ Δ : Ctx 𝒮 𝒱} {y y' : 𝒱} {A₀ : Term 𝒮 𝒱} {s₁ : 𝒮}
    {σ : Sub 𝒮 𝒱}
    (hΓ₀ : ValidCtx P Γ₀) (hyΓ : y ∉ domCtx Γ₀) (hfvA : ∀ z ∈ fv A₀, z ∈ domCtx Γ₀)
    (hΔ : ValidCtxAux P Δ) (hΔ_norm : IsIdNormCtx Δ) (hy'Δ : y' ∉ domCtx Δ)
    (hAΔ : HasTypeAux P Δ (sub A₀ σ) (.const s₁))
    (hσ_norm : ∀ u ∈ domCtx Γ₀, IsIdNorm (σ u))
    (hσ_wt : ∀ u C, (u, C) ∈ Γ₀ → HasTypeAux P Δ (σ u) (sub C σ)) :
    let Δ' : Ctx 𝒮 𝒱 := (y', sub A₀ σ) :: Δ
    let σ' : Sub 𝒮 𝒱 := updateSub σ y (.var y')
    ValidCtxAux P Δ' ∧ IsIdNormCtx Δ' ∧
      (∀ u ∈ domCtx ((y, A₀) :: Γ₀), IsIdNorm (σ' u)) ∧
      (∀ u C, (u, C) ∈ (y, A₀) :: Γ₀ → HasTypeAux P Δ' (σ' u) (sub C σ')) := by
  intro Δ' σ'
  have hA_norm : IsIdNorm (sub A₀ σ) := isIdNorm_sub_of_fv fun u hu ↦ hσ_norm u (hfvA u hu)
  have hΔ' : ValidCtxAux P Δ' := .cons hΔ hAΔ hy'Δ
  have hΔ'_norm : IsIdNormCtx Δ' := fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | htl
    · exact hA_norm
    · exact hΔ_norm p htl
  refine ⟨hΔ', hΔ'_norm, fun u hu ↦ ?_, fun u C hmem ↦ ?_⟩
  · rcases List.mem_cons.mp hu with rfl | htl
    · simp [σ', isIdNorm_var]
    · have huy : u ≠ y := fun hm ↦ hyΓ (hm ▸ htl)
      simpa [σ', huy] using hσ_norm u htl
  · rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      have hA_eq : sub A₀ σ' = sub A₀ σ := sub_congr_fv fun z hz ↦ by
        have hzy : z ≠ y := fun hm ↦ hyΓ (hm ▸ hfvA z hz)
        simp [σ', hzy]
      simpa [σ', hA_eq] using HasTypeAux.var hΔ' List.mem_cons_self
    · have huy : u ≠ y := fun hm ↦ hyΓ (hm ▸ mem_domCtx_iff.mpr ⟨C, htl⟩)
      have hfvC := fun z hz ↦ fv_subset_domCtx_validCtx hΓ₀ htl z hz
      have hC_eq : sub C σ' = sub C σ := sub_congr_fv fun z hz ↦ by
        have hzy : z ≠ y := fun hm ↦ hyΓ (hm ▸ hfvC z hz)
        simp [σ', hzy]
      have hC_norm : IsIdNorm (sub C σ) := isIdNorm_sub_of_fv fun z hz ↦ hσ_norm z (hfvC z hz)
      simpa [σ', huy, hC_eq] using hasTypeAux_weakening_idNorm (hσ_wt u C htl)
        (hσ_norm u (mem_domCtx_iff.mpr ⟨C, htl⟩)) hC_norm hΔ' hΔ'_norm
        (fun _ hp ↦ List.mem_cons_of_mem _ hp)

private theorem hasTypeAux_sub_idNorm {Γ Δ : Ctx 𝒮 𝒱} {M B : Term 𝒮 𝒱} {σ : Sub 𝒮 𝒱}
    (h : HasTypeAux P Γ M B) (hΔ : ValidCtxAux P Δ) (hΔ_norm : IsIdNormCtx Δ)
    (hσ_norm : ∀ u ∈ domCtx Γ, IsIdNorm (σ u))
    (hσ_wt : ∀ u C, (u, C) ∈ Γ → HasTypeAux P Δ (σ u) (sub C σ)) :
    HasTypeAux P Δ (sub M σ) (sub B σ) :=
  @HasTypeAux.rec 𝒮 𝒱 _ P
    (fun _ _ ↦ True)
    (fun Γ M B _ ↦ ∀ (Δ : Ctx 𝒮 𝒱) (σ : Sub 𝒮 𝒱), ValidCtxAux P Δ → IsIdNormCtx Δ →
      (∀ u ∈ domCtx Γ, IsIdNorm (σ u)) →
      (∀ u C, (u, C) ∈ Γ → HasTypeAux P Δ (σ u) (sub C σ)) →
      HasTypeAux P Δ (sub M σ) (sub B σ))
    trivial
    (fun _ _ _ _ _ ↦ trivial)
    (fun _ hax _ _ _ hΔ _ _ _ ↦ .sort hΔ hax)
    (fun _ hmem _ _ _ _ _ _ hσ_wt ↦ hσ_wt _ _ hmem)
    (fun {Γ₀ x y A₀ B₀ s₁ s₂ s₃} hA hB hrule hy ihA ihB Δ σ hΔ hΔ_norm hσ_norm hσ_wt ↦ by
      obtain ⟨hΓ₀, _, hyΓ⟩ := validCtx_cons_iff.mp
        (validCtx_of_hasType (hasTypeAux_to_hasType hB))
      have hfvA := (fv_subset_domCtx_of_hasType (hasTypeAux_to_hasType hA)).1
      have hfvB : ∀ u ∈ removeVar x (fv B₀), u ∈ domCtx Γ₀ := fun u hu ↦
        mem_domCtx_of_mem_removeVar_unarySub hy
          (fv_subset_domCtx_of_hasType (hasTypeAux_to_hasType hB)).1 u hu
      have hAΔ : HasTypeAux P Δ (sub A₀ σ) (.const s₁) := ihA Δ σ hΔ hΔ_norm hσ_norm hσ_wt
      let w := chi (σ, removeVar x (fv B₀))
      let B_σ := sub B₀ (updateSub σ x (.var w))
      let y' := chiPrime (domCtx Δ ++ removeVar w (fv B_σ))
      have hnot := chiPrime_not_mem (domCtx Δ ++ removeVar w (fv B_σ))
      have hy'Δ : y' ∉ domCtx Δ := fun hm ↦ hnot (List.mem_append_left _ hm)
      have hy'B : y' ∉ removeVar w (fv B_σ) := fun hm ↦ hnot (List.mem_append_right _ hm)
      obtain ⟨hΔ', hΔ'_norm, hσ'_norm, hσ'_wt⟩ :=
        extend_sub_idNorm_step hΓ₀ hyΓ hfvA hΔ hΔ_norm hy'Δ hAΔ hσ_norm hσ_wt
      have hB_ih := ihB ((y', sub A₀ σ) :: Δ) (updateSub σ y (.var y'))
        hΔ' hΔ'_norm hσ'_norm hσ'_wt
      rw [sub_const, ← unarySub_sub_chi_eq_sub_unarySub hy (fun u hu ↦ hσ_norm u (hfvB u hu))]
        at hB_ih
      simpa only [sub_pi, sub_const] using HasTypeAux.prod hAΔ hB_ih hrule hy'B)
    (fun {Γ₀ x y z A₀ M₀ B₀ s₁ s₂ s₃} hA hM hB hrule hzM hzB ihA ihM ihB
        Δ σ hΔ hΔ_norm hσ_norm hσ_wt ↦ by
      obtain ⟨hΓ₀, _, hzΓ⟩ := validCtx_cons_iff.mp
        (validCtx_of_hasType (hasTypeAux_to_hasType hM))
      have hfvA := (fv_subset_domCtx_of_hasType (hasTypeAux_to_hasType hA)).1
      have hfvM : ∀ u ∈ removeVar x (fv M₀), u ∈ domCtx Γ₀ := fun u hu ↦
        mem_domCtx_of_mem_removeVar_unarySub hzM
          (fv_subset_domCtx_of_hasType (hasTypeAux_to_hasType hM)).1 u hu
      have hfvB : ∀ u ∈ removeVar y (fv B₀), u ∈ domCtx Γ₀ := fun u hu ↦
        mem_domCtx_of_mem_removeVar_unarySub hzB
          (fv_subset_domCtx_of_hasType (hasTypeAux_to_hasType hB)).1 u hu
      have hAΔ : HasTypeAux P Δ (sub A₀ σ) (.const s₁) := ihA Δ σ hΔ hΔ_norm hσ_norm hσ_wt
      let wM := chi (σ, removeVar x (fv M₀))
      let M_σ := sub M₀ (updateSub σ x (.var wM))
      let wB := chi (σ, removeVar y (fv B₀))
      let B_σ := sub B₀ (updateSub σ y (.var wB))
      let bad := domCtx Δ ++ removeVar wM (fv M_σ) ++ removeVar wB (fv B_σ)
      let z' := chiPrime bad
      have hnot := chiPrime_not_mem bad
      have hz'Δ : z' ∉ domCtx Δ :=
        fun hm ↦ hnot (List.mem_append_left _ (List.mem_append_left _ hm))
      have hz'M : z' ∉ removeVar wM (fv M_σ) :=
        fun hm ↦ hnot (List.mem_append_left _ (List.mem_append_right _ hm))
      have hz'B : z' ∉ removeVar wB (fv B_σ) :=
        fun hm ↦ hnot (List.mem_append_right _ hm)
      obtain ⟨hΔ', hΔ'_norm, hσ'_norm, hσ'_wt⟩ :=
        extend_sub_idNorm_step hΓ₀ hzΓ hfvA hΔ hΔ_norm hz'Δ hAΔ hσ_norm hσ_wt
      have hM_ih := ihM ((z', sub A₀ σ) :: Δ) (updateSub σ z (.var z'))
        hΔ' hΔ'_norm hσ'_norm hσ'_wt
      have hB_ih := ihB ((z', sub A₀ σ) :: Δ) (updateSub σ z (.var z'))
        hΔ' hΔ'_norm hσ'_norm hσ'_wt
      rw [← unarySub_sub_chi_eq_sub_unarySub hzM (fun u hu ↦ hσ_norm u (hfvM u hu)),
        ← unarySub_sub_chi_eq_sub_unarySub hzB (fun u hu ↦ hσ_norm u (hfvB u hu))] at hM_ih
      rw [sub_const, ← unarySub_sub_chi_eq_sub_unarySub hzB (fun u hu ↦ hσ_norm u (hfvB u hu))]
        at hB_ih
      simpa only [sub_lam, sub_pi] using HasTypeAux.abs hAΔ hM_ih hB_ih hrule hz'M hz'B)
    (fun {Γ₀ x M₀ N₀ A₀ B₀ _} hM _ _ ihM ihN ihA Δ σ hΔ hΔ_norm hσ_norm hσ_wt ↦ by
      have hfvPi := (fv_subset_domCtx_of_hasType (hasTypeAux_to_hasType hM)).2
      have hfvB : ∀ u ∈ removeVar x (fv B₀), u ∈ domCtx Γ₀ :=
        fun u hu ↦ hfvPi u (List.mem_append_right _ hu)
      have hM_ih := ihM Δ σ hΔ hΔ_norm hσ_norm hσ_wt
      rw [sub_pi] at hM_ih
      have hres := HasTypeAux.app hM_ih (ihN Δ σ hΔ hΔ_norm hσ_norm hσ_wt)
        (ihA Δ σ hΔ hΔ_norm hσ_norm hσ_wt)
      rwa [unarySub_sub_chi_app_eq (fun u hu ↦ hσ_norm u (hfvB u hu))] at hres)
    (fun _ _ hconv ihM ihB Δ σ hΔ hΔ_norm hσ_norm hσ_wt ↦
      .conv (ihM Δ σ hΔ hΔ_norm hσ_norm hσ_wt) (ihB Δ σ hΔ hΔ_norm hσ_norm hσ_wt)
        (betaConv_sub hconv))
    Γ M B h Δ σ hΔ hΔ_norm hσ_norm hσ_wt

private lemma hasTypeAux_of_mem_validCtxAux_idNorm {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {B : Term 𝒮 𝒱}
    (hΓ : ValidCtxAux P Γ) (hnorm : IsIdNormCtx Γ) (hmem : (x, B) ∈ Γ) :
    ∃ s, HasTypeAux P Γ B (.const s) := by
  induction Γ with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨y, C⟩
    obtain ⟨hΓ', ⟨sC, hC⟩, _⟩ := validCtxAux_cons_iff.mp hΓ
    have hnorm' : IsIdNormCtx tl := fun p hp ↦ hnorm p (List.mem_cons_of_mem _ hp)
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      have hB_norm : IsIdNorm B := hnorm (x, B) List.mem_cons_self
      exact ⟨sC, hasTypeAux_weakening_idNorm hC hB_norm rfl hΓ hnorm
        (fun _ hp ↦ List.mem_cons_of_mem _ hp)⟩
    · obtain ⟨s, hB_tl⟩ := ih hΓ' hnorm' htl
      have hB_norm : IsIdNorm B := hnorm (x, B) (List.mem_cons_of_mem _ htl)
      exact ⟨s, hasTypeAux_weakening_idNorm hB_tl hB_norm rfl hΓ hnorm
        (fun _ hp ↦ List.mem_cons_of_mem _ hp)⟩

private lemma hasTypeAux_idSub_of_idNormCtx {Γ : Ctx 𝒮 𝒱} {M B : Term 𝒮 𝒱}
    (h : HasTypeAux P Γ M B) (hnorm : IsIdNormCtx Γ) :
    HasTypeAux P Γ (sub M idSub) (sub B idSub) := by
  have hren := hasTypeAux_sub_renaming (f := id) h (validCtxAux_of_hasTypeAux h) fun u C hmem ↦ by
    have hC : sub C idSub = C := hnorm (u, C) hmem
    rwa [varSub_id, hC]
  simpa [varSub_id] using hren

private lemma syntactic_validity_aux_of_idNorm {Γ : Ctx 𝒮 𝒱} {M B : Term 𝒮 𝒱}
    (h : HasTypeAux P Γ M B) (hnorm : IsIdNormCtx Γ) :
    ∃ s, B = .const s ∨ HasTypeAux P Γ (sub B idSub) (.const s) :=
  @HasTypeAux.rec 𝒮 𝒱 _ P
    (fun _ _ ↦ True)
    (fun Γ _ B _ ↦ IsIdNormCtx Γ → ∃ s, B = .const s ∨ HasTypeAux P Γ (sub B idSub) (.const s))
    trivial
    (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ ⟨_, Or.inl rfl⟩)
    (fun hΓ hmem _ hnorm ↦ by
      obtain ⟨s, hB⟩ := hasTypeAux_of_mem_validCtxAux_idNorm hΓ hnorm hmem
      have hB_eq : sub _ idSub = _ := hnorm _ hmem
      exact ⟨s, Or.inr (hB_eq.symm ▸ hB)⟩)
    (fun _ _ _ _ _ _ _ ↦ ⟨_, Or.inl rfl⟩)
    (fun hA _ hB hrule _ hzB _ _ _ hnorm ↦
      ⟨_, Or.inr (hasTypeAux_idSub_of_idNormCtx (.prod hA hB hrule hzB) hnorm)⟩)
    (fun {Γ₀ x _ N₀ A₀ D₀ _} _ hN _ ihM _ _ hnorm ↦ by
      obtain ⟨s, hno | hPi⟩ := ihM hnorm
      · nomatch hno
      · rw [sub_pi] at hPi
        let w := chi (idSub (𝒞 := 𝒮), removeVar x (fv D₀))
        let D_id := sub D₀ (updateSub idSub x (.var w))
        obtain ⟨_, s₂, _, y, _, _, hy, hD_open, _⟩ := hasTypeAux_pi_inversion hPi
        obtain ⟨hΓ₀, _, hyΓ⟩ := validCtxAux_cons_iff.mp (validCtxAux_of_hasTypeAux hD_open)
        have hN_id : HasTypeAux P Γ₀ (sub N₀ idSub) (sub A₀ idSub) :=
          hasTypeAux_idSub_of_idNormCtx hN hnorm
        have hfvA_id := (fv_subset_domCtx_of_hasType (hasTypeAux_to_hasType hN_id)).2
        let σ : Sub 𝒮 𝒱 := updateSub idSub y (sub N₀ idSub)
        have hσ_norm : ∀ u ∈ domCtx ((y, sub A₀ idSub) :: Γ₀), IsIdNorm (σ u) := fun u _ ↦ by
          by_cases huy : u = y
          · subst huy; simp [σ, isIdNorm_sub_idSub]
          · simp [σ, huy, isIdNorm_var]
        have hσ_wt : ∀ u C, (u, C) ∈ (y, sub A₀ idSub) :: Γ₀ →
            HasTypeAux P Γ₀ (σ u) (sub C σ) := by
          intro u C hmem
          rcases List.mem_cons.mp hmem with heq | htl
          · cases heq
            have hA_eq : sub (sub A₀ idSub) σ = sub A₀ idSub := calc
              sub (sub A₀ idSub) σ = sub (sub A₀ idSub) idSub :=
                sub_congr_fv fun v hv ↦ by
                  have hvy : v ≠ y := fun hm ↦ hyΓ (hm ▸ hfvA_id v hv)
                  simp [σ, hvy]
              _ = sub A₀ idSub := sub_idSub_idem A₀
            simpa [σ, hA_eq] using hN_id
          · have huy : u ≠ y := fun hm ↦ hyΓ (hm ▸ mem_domCtx_iff.mpr ⟨C, htl⟩)
            have hfvC := fun v hv ↦
              fv_subset_domCtx_validCtx (validCtxAux_to_validCtx hΓ₀) htl v hv
            have hC_eq : sub C σ = C := calc
              sub C σ = sub C idSub :=
                sub_congr_fv fun v hv ↦ by
                  have hvy : v ≠ y := fun hm ↦ hyΓ (hm ▸ hfvC v hv)
                  simp [σ, hvy]
              _ = C := hnorm (u, C) htl
            simpa [σ, huy, hC_eq] using HasTypeAux.var hΓ₀ htl
        have hsub := hasTypeAux_sub_idNorm hD_open hΓ₀ hnorm hσ_norm hσ_wt
        have heq₁ : sub (unarySub D_id w (.var y)) σ = unarySub D_id w (sub N₀ idSub) :=
          (expand_upd hy).symm
        have heq₂ : unarySub D_id w (sub N₀ idSub) = sub (unarySub D₀ x N₀) idSub :=
          sub_unarySub_of_isRenaming isRenaming_idSub fun _ hu ↦ chi_not_mem_fv hu
        rw [sub_const, heq₁, heq₂] at hsub
        exact ⟨s₂, Or.inr hsub⟩)
    (fun _ hB _ _ _ hnorm ↦ ⟨_, Or.inr (hasTypeAux_idSub_of_idNormCtx hB hnorm)⟩)
    Γ M B h hnorm

private lemma extend_mapIdCtx_renaming_mem {Γ₀ : Ctx 𝒮 𝒱} {y y' : 𝒱} {A₀ : Term 𝒮 𝒱}
    (hΓ₀ : ValidCtx P Γ₀) (hyΓ : y ∉ domCtx Γ₀) (hfvA : ∀ z ∈ fv A₀, z ∈ domCtx Γ₀) :
    let f' : 𝒱 → 𝒱 := fun u ↦ if Encodable.encode u == Encodable.encode y then y' else u
    ∀ u C, (u, C) ∈ (y, sub A₀ idSub) :: mapIdCtx Γ₀ →
      (f' u, sub C (varSub f')) ∈ (y', sub A₀ idSub) :: mapIdCtx Γ₀ := by
  intro f' u C hmem
  have hρ' : varSub (𝒮 := 𝒮) f' = updateSub idSub y (.var y') :=
    varSub_ite_eq_updateSub id y y'
  rcases List.mem_cons.mp hmem with heq | htl
  · cases heq
    have hA_eq : sub (sub A₀ idSub) (updateSub idSub y (.var y')) = sub A₀ idSub := by
      rw [sub_sub]
      exact sub_congr_fv fun z hz ↦ by
        have hzy : z ≠ y := fun hm ↦ hyΓ (hm ▸ hfvA z hz)
        simp [hzy]
    simp [f', hρ', hA_eq]
  · rcases List.mem_map.mp htl with ⟨⟨v, D⟩, hvD, hveq⟩
    cases hveq
    have hvy : v ≠ y := fun hm ↦ hyΓ (hm ▸ mem_domCtx_iff.mpr ⟨D, hvD⟩)
    have hfvD := fun z hz ↦ fv_subset_domCtx_validCtx hΓ₀ hvD z hz
    have hD_eq : sub (sub D idSub) (updateSub idSub y (.var y')) = sub D idSub := by
      rw [sub_sub]
      exact sub_congr_fv fun z hz ↦ by
        have hzy : z ≠ y := fun hm ↦ hyΓ (hm ▸ hfvD z hz)
        simp [hzy]
    simp only [f', beq_iff_eq, Encodable.encode_inj, hvy, ↓reduceIte, hρ', hD_eq]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun p ↦ (p.1, sub p.2 idSub)) hvD)

private lemma sub_idSub_updateSub_open_eq {D : Term 𝒮 𝒱} {x y y' : 𝒱}
    (hy : y ∉ removeVar x (fv D)) :
    let w := chi (idSub (𝒞 := 𝒮), removeVar x (fv D))
    sub (sub (unarySub D x (.var y)) idSub) (updateSub idSub y (.var y')) =
      unarySub (sub D (updateSub idSub x (.var w))) w (.var y') := by
  intro w
  calc
    sub (sub (unarySub D x (.var y)) idSub) (updateSub idSub y (.var y'))
      = sub (unarySub D x (.var y)) (updateSub idSub y (.var y')) := by rw [sub_sub]; rfl
    _ = unarySub (sub D (updateSub idSub x (.var w))) w (.var y') :=
      (unarySub_sub_chi_eq_sub_unarySub hy (fun _ _ ↦ rfl)).symm

private theorem toHasTypeAux_mapIdCtx {Γ : Ctx 𝒮 𝒱} {M B : Term 𝒮 𝒱} (h : HasType P Γ M B) :
    HasTypeAux P (mapIdCtx Γ) (sub M idSub) (sub B idSub) :=
  @HasType.rec 𝒮 𝒱 _ P
    (fun Γ _ ↦ ValidCtxAux P (mapIdCtx Γ))
    (fun Γ M B _ ↦ HasTypeAux P (mapIdCtx Γ) (sub M idSub) (sub B idSub))
    .nil
    (fun _ _ hx ihΓ ihA ↦ .cons ihΓ ihA (by simpa using hx))
    (fun _ hax ihΓ ↦ .sort ihΓ hax)
    (fun _ hmem ihΓ ↦
      .var ihΓ (List.mem_map_of_mem (f := fun p ↦ (p.1, sub p.2 idSub)) hmem))
    (fun {Γ₀ x y A₀ B₀ s₁ s₂ s₃} hA hB hrule hy ihA ihB ↦ by
      obtain ⟨hΓ₀, _, hyΓ⟩ := validCtx_cons_iff.mp (validCtx_of_hasType hB)
      have hfvA := (fv_subset_domCtx_of_hasType hA).1
      have hΓ_id : ValidCtxAux P (mapIdCtx Γ₀) := validCtxAux_of_hasTypeAux ihA
      let w := chi (idSub (𝒞 := 𝒮), removeVar x (fv B₀))
      let B_id := sub B₀ (updateSub idSub x (.var w))
      let y' := chiPrime (domCtx (mapIdCtx Γ₀) ++ removeVar w (fv B_id))
      have hnot := chiPrime_not_mem (domCtx (mapIdCtx Γ₀) ++ removeVar w (fv B_id))
      have hy'Γ : y' ∉ domCtx (mapIdCtx Γ₀) := fun hm ↦ hnot (List.mem_append_left _ hm)
      have hy'B : y' ∉ removeVar w (fv B_id) := fun hm ↦ hnot (List.mem_append_right _ hm)
      let f' : 𝒱 → 𝒱 := fun u ↦ if Encodable.encode u == Encodable.encode y then y' else u
      have hρ' : varSub (𝒮 := 𝒮) f' = updateSub idSub y (.var y') :=
        varSub_ite_eq_updateSub id y y'
      have hB_ren := hasTypeAux_sub_renaming (f := f') ihB (.cons hΓ_id ihA hy'Γ)
        (extend_mapIdCtx_renaming_mem hΓ₀ hyΓ hfvA)
      rw [hρ', sub_const, sub_idSub_updateSub_open_eq hy] at hB_ren
      simpa only [sub_pi, sub_const] using HasTypeAux.prod ihA hB_ren hrule hy'B)
    (fun {Γ₀ x y z A₀ M₀ B₀ s₁ s₂ s₃} hA hM _ hrule hzM hzB ihA ihM ihB ↦ by
      obtain ⟨hΓ₀, _, hzΓ⟩ := validCtx_cons_iff.mp (validCtx_of_hasType hM)
      have hfvA := (fv_subset_domCtx_of_hasType hA).1
      have hΓ_id : ValidCtxAux P (mapIdCtx Γ₀) := validCtxAux_of_hasTypeAux ihA
      let wM := chi (idSub (𝒞 := 𝒮), removeVar x (fv M₀))
      let M_id := sub M₀ (updateSub idSub x (.var wM))
      let wB := chi (idSub (𝒞 := 𝒮), removeVar y (fv B₀))
      let B_id := sub B₀ (updateSub idSub y (.var wB))
      let bad := domCtx (mapIdCtx Γ₀) ++ removeVar wM (fv M_id) ++ removeVar wB (fv B_id)
      let z' := chiPrime bad
      have hnot := chiPrime_not_mem bad
      have hz'Γ : z' ∉ domCtx (mapIdCtx Γ₀) :=
        fun hm ↦ hnot (List.mem_append_left _ (List.mem_append_left _ hm))
      have hz'M : z' ∉ removeVar wM (fv M_id) :=
        fun hm ↦ hnot (List.mem_append_left _ (List.mem_append_right _ hm))
      have hz'B : z' ∉ removeVar wB (fv B_id) :=
        fun hm ↦ hnot (List.mem_append_right _ hm)
      let f' : 𝒱 → 𝒱 := fun u ↦ if Encodable.encode u == Encodable.encode z then z' else u
      have hρ' : varSub (𝒮 := 𝒮) f' = updateSub idSub z (.var z') :=
        varSub_ite_eq_updateSub id z z'
      have hmap' := extend_mapIdCtx_renaming_mem hΓ₀ hzΓ hfvA (y' := z')
      have hM_ren := hasTypeAux_sub_renaming (f := f') ihM (.cons hΓ_id ihA hz'Γ) hmap'
      have hB_ren := hasTypeAux_sub_renaming (f := f') ihB (.cons hΓ_id ihA hz'Γ) hmap'
      rw [hρ', sub_idSub_updateSub_open_eq hzM, sub_idSub_updateSub_open_eq hzB] at hM_ren
      rw [hρ', sub_const, sub_idSub_updateSub_open_eq hzB] at hB_ren
      simpa only [sub_lam, sub_pi] using HasTypeAux.abs ihA hM_ren hB_ren hrule hz'M hz'B)
    (fun {Γ₀ x _ N₀ A₀ B₀} _ _ ihM ihN ↦ by
      obtain ⟨_, hno | hPi_sort⟩ := syntactic_validity_aux_of_idNorm ihM (isIdNormCtx_mapIdCtx Γ₀)
      · rw [sub_pi] at hno; nomatch hno
      · rw [sub_idSub_idem, sub_pi] at hPi_sort
        obtain ⟨_, _, _, _, _, hA_aux, _, _, _⟩ := hasTypeAux_pi_inversion hPi_sort
        have ihM' := ihM
        rw [sub_pi] at ihM'
        have hres := HasTypeAux.app ihM' ihN hA_aux
        rwa [unarySub_sub_chi_app_eq (fun _ _ ↦ rfl)] at hres)
    (fun _ _ hconv ihM ihB ↦ .conv ihM ihB (betaConv_sub hconv))
    Γ M B h

private theorem toValidCtxAux_mapIdCtx {Γ : Ctx 𝒮 𝒱} (hΓ : ValidCtx P Γ) :
    ValidCtxAux P (mapIdCtx Γ) := by
  induction Γ with
  | nil => exact .nil
  | cons hd tl ih =>
    rcases hd with ⟨x, A⟩
    obtain ⟨hΓ', ⟨_, hA⟩, hx⟩ := validCtx_cons_iff.mp hΓ
    exact .cons (ih hΓ') (toHasTypeAux_mapIdCtx hA) (by simpa using hx)

end WithPTS

end AuxInfrastructure

/-! ### Weakening, Syntactic Validity, Closure under $\alpha$-Conversion, and Cut -/

section CoreMetatheorems

variable {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}

/-- Syntactic Validity: for every derivable judgment `HasType P Γ M A`, the type `A` is either
syntactically a sort `Term.const s` or itself well-sorted in `Γ`. -/
theorem syntactic_validity {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱} (h : HasType P Γ M A) :
    ∃ s, A = .const s ∨ HasType P Γ A (.const s) := by
  have h_aux := toHasTypeAux_mapIdCtx h
  obtain ⟨s, hconst | hA_id⟩ := syntactic_validity_aux_of_idNorm h_aux (isIdNormCtx_mapIdCtx Γ)
  · have hα : AlphaConv (.const s) A := hconst ▸ alphaConv_sub_idSub A
    exact ⟨s, Or.inl (alphaConv_const_iff.mp hα)⟩
  · rw [sub_idSub_idem] at hA_id
    obtain ⟨S', hA', hSα⟩ :=
      hasTypeAux_alpha_forward hA_id (alphaConvCtx_mapIdCtx Γ) (alphaConv_sub_idSub A)
    rw [alphaConv_const_iff] at hSα; subst hSα
    exact ⟨s, Or.inr (hasTypeAux_to_hasType hA')⟩

/-- General context-inclusion weakening: any derivable judgment in `Γ` remains derivable in every
valid context `Δ` containing all bindings of `Γ`. -/
theorem hasType_of_validCtx_subset {Γ Δ : Ctx 𝒮 𝒱} {M B : Term 𝒮 𝒱}
    (hM : HasType P Γ M B) (hΔ : ValidCtx P Δ) (hsub : ∀ p ∈ Γ, p ∈ Δ) :
    HasType P Δ M B := by
  have liftSort : ∀ {T : Term 𝒮 𝒱} {s : 𝒮},
      HasType P Γ T (.const s) → HasType P Δ T (.const s) := by
    intro T s hT
    have hT_id := toHasTypeAux_mapIdCtx hT
    have hT_wk := hasTypeAux_weakening_idNorm hT_id (isIdNorm_sub_idSub T) rfl
      (toValidCtxAux_mapIdCtx hΔ) (isIdNormCtx_mapIdCtx Δ)
      (fun p hp ↦ by
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact List.mem_map_of_mem (f := fun r ↦ (r.1, sub r.2 idSub)) (hsub q hq))
    obtain ⟨S', hT', hSα⟩ :=
      hasTypeAux_alpha_forward hT_wk (alphaConvCtx_mapIdCtx Δ) (alphaConv_sub_idSub T)
    simp only [sub_const, alphaConv_const_iff] at hSα; subst hSα
    exact hasTypeAux_to_hasType hT'
  have hM_id := toHasTypeAux_mapIdCtx hM
  have hM_wk := hasTypeAux_weakening_idNorm hM_id (isIdNorm_sub_idSub M) (isIdNorm_sub_idSub B)
    (toValidCtxAux_mapIdCtx hΔ) (isIdNormCtx_mapIdCtx Δ)
    (fun p hp ↦ by
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact List.mem_map_of_mem (f := fun r ↦ (r.1, sub r.2 idSub)) (hsub q hq))
  obtain ⟨B', hM', hBα⟩ :=
    hasTypeAux_alpha_forward hM_wk (alphaConvCtx_mapIdCtx Δ) (alphaConv_sub_idSub M)
  have hBB' : AlphaConv B B' := (alphaConv_sub_idSub B).symm.trans hBα
  obtain ⟨s, rfl | hB_sort⟩ := syntactic_validity hM
  · rw [alphaConv_const_iff] at hBB'; subst hBB'
    exact hasTypeAux_to_hasType hM'
  · exact .conv (hasTypeAux_to_hasType hM') (liftSort hB_sort) (BetaConv.of_alphaConv hBB'.symm)

/-- Weakening: extending a context `Γ` with a fresh variable `x ∉ domCtx Γ` of well-sorted type `A`
preserves every derivable typing judgment `HasType P Γ M B`. -/
theorem hasType_weakening {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {s : 𝒮} {M A B : Term 𝒮 𝒱}
    (hM : HasType P Γ M B) (hx : x ∉ domCtx Γ) (hA : HasType P Γ A (.const s)) :
    HasType P ((x, A) :: Γ) M B :=
  hasType_of_validCtx_subset hM (.cons (validCtx_of_hasType hM) hA hx)
    (fun _ hp ↦ List.mem_cons_of_mem _ hp)

/-- Closure under $\alpha$-conversion: if `M` is $\alpha$-convertible to `N` and `HasType P Γ M A`,
then `HasType P Γ N A`. -/
theorem hasType_of_alphaConv {Γ : Ctx 𝒮 𝒱} {M N A : Term 𝒮 𝒱}
    (hα : AlphaConv M N) (hM : HasType P Γ M A) : HasType P Γ N A := by
  have hM_id := toHasTypeAux_mapIdCtx hM
  have hMN_id : AlphaConv (sub M idSub) N := (alphaConv_sub_idSub M).trans hα
  obtain ⟨A', hN', hAα⟩ :=
    hasTypeAux_alpha_forward hM_id (alphaConvCtx_mapIdCtx Γ) hMN_id
  have hAA' : AlphaConv A A' := (alphaConv_sub_idSub A).symm.trans hAα
  obtain ⟨s, rfl | hA_sort⟩ := syntactic_validity hM
  · rw [alphaConv_const_iff] at hAA'; subst hAA'
    exact hasTypeAux_to_hasType hN'
  · exact .conv (hasTypeAux_to_hasType hN') hA_sort (BetaConv.of_alphaConv hAA'.symm)

/-- Closure of typing under $\alpha$-conversion in the assigned type: if `AlphaConv A B` and
`HasType P Γ M A`, then `HasType P Γ M B`. -/
theorem hasType_type_of_alphaConv {Γ : Ctx 𝒮 𝒱} {M A B : Term 𝒮 𝒱}
    (hα : AlphaConv A B) (hM : HasType P Γ M A) : HasType P Γ M B := by
  obtain ⟨s, rfl | hA_sort⟩ := syntactic_validity hM
  · rw [alphaConv_const_iff] at hα; subst hα; exact hM
  · exact .conv hM (hasType_of_alphaConv hα hA_sort) (BetaConv.of_alphaConv hα)

private lemma cut_aux_exists_alpha {Γ : Ctx 𝒮 𝒱} {M N A B : Term 𝒮 𝒱} {x : 𝒱}
    (hM : HasType P ((x, A) :: Γ) M B) (hN : HasType P Γ N A) :
    ∃ B', HasType P Γ (unarySub M x N) B' ∧ AlphaConv (unarySub B x N) B' := by
  obtain ⟨hΓ, _, hxΓ⟩ := validCtx_cons_iff.mp (validCtx_of_hasType hM)
  have hfvA := (fv_subset_domCtx_of_hasType hN).2
  have hM_id := toHasTypeAux_mapIdCtx hM
  have hN_id := toHasTypeAux_mapIdCtx hN
  have hΓ_id := toValidCtxAux_mapIdCtx hΓ
  let σ : Sub 𝒮 𝒱 := updateSub idSub x (sub N idSub)
  have hσ_norm : ∀ u ∈ domCtx ((x, sub A idSub) :: mapIdCtx Γ), IsIdNorm (σ u) := fun u _ ↦ by
    by_cases hux : u = x
    · subst hux; simp [σ, isIdNorm_sub_idSub]
    · simp [σ, hux, isIdNorm_var]
  have hσ_wt : ∀ u C, (u, C) ∈ (x, sub A idSub) :: mapIdCtx Γ →
      HasTypeAux P (mapIdCtx Γ) (σ u) (sub C σ) := by
    intro u C hmem
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      have hA_eq : sub (sub A idSub) σ = sub A idSub := by
        rw [sub_sub]
        exact sub_congr_fv fun v hv ↦ by
          have hvx : v ≠ x := fun hm ↦ hxΓ (hm ▸ hfvA v hv)
          simp [σ, hvx]
      simpa [σ, hA_eq] using hN_id
    · rcases List.mem_map.mp htl with ⟨⟨v, D⟩, hvD, hveq⟩
      cases hveq
      have hvx : v ≠ x := fun hm ↦ hxΓ (hm ▸ mem_domCtx_iff.mpr ⟨D, hvD⟩)
      have hfvD := fun z hz ↦ fv_subset_domCtx_validCtx hΓ hvD z hz
      have hD_eq : sub (sub D idSub) σ = sub D idSub := by
        rw [sub_sub]
        exact sub_congr_fv fun z hz ↦ by
          have hzx : z ≠ x := fun hm ↦ hxΓ (hm ▸ hfvD z hz)
          simp [σ, hzx]
      simp only [σ, updateSub_of_ne _ _ hvx, idSub_apply, hD_eq]
      exact .var hΓ_id (List.mem_map_of_mem (f := fun p ↦ (p.1, sub p.2 idSub)) hvD)
  have hsub := hasTypeAux_sub_idNorm hM_id hΓ_id (isIdNormCtx_mapIdCtx Γ) hσ_norm hσ_wt
  have hcollapse : ∀ (T : Term 𝒮 𝒱), sub (sub T idSub) σ = sub (unarySub T x N) idSub := by
    intro T; rw [sub_sub, sub_unarySub]; rfl
  rw [hcollapse M, hcollapse B] at hsub
  obtain ⟨B', hB', hBα⟩ :=
    hasTypeAux_alpha_forward hsub (alphaConvCtx_mapIdCtx Γ) (alphaConv_sub_idSub (unarySub M x N))
  exact ⟨B', hasTypeAux_to_hasType hB', (alphaConv_sub_idSub (unarySub B x N)).symm.trans hBα⟩

/-- Cut (Unary Substitution Lemma): if `HasType P ((x, A) :: Γ) M B` and `HasType P Γ N A`, then
`HasType P Γ (unarySub M x N) (unarySub B x N)`. -/
theorem hasType_unarySub_cut {Γ : Ctx 𝒮 𝒱} {M N A B : Term 𝒮 𝒱} {x : 𝒱}
    (hM : HasType P ((x, A) :: Γ) M B) (hN : HasType P Γ N A) :
    HasType P Γ (unarySub M x N) (unarySub B x N) := by
  obtain ⟨B', hMN, hBα⟩ := cut_aux_exists_alpha hM hN
  obtain ⟨s, rfl | hB_sort⟩ := syntactic_validity hM
  · simp only [unarySub_const, alphaConv_const_iff] at hBα
    subst hBα; exact hMN
  · obtain ⟨S', hBS, hSα⟩ := cut_aux_exists_alpha hB_sort hN
    simp only [unarySub_const, alphaConv_const_iff] at hSα
    subst hSα
    exact .conv hMN hBS (BetaConv.of_alphaConv hBα.symm)

end CoreMetatheorems

/-! ### Impredicative Falsehood Formation and $\lambda$-Cube Typing Benchmarks -/

/-- In any PTS containing a sort `u` with `P.ax s u` and `P.rule u s t`, the uninhabited falsehood
type $\Pi[x : s] x$ has sort `t` in the empty context. -/
theorem hasType_falsehood_of_ax_rule {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {x : 𝒱} {s t u : 𝒮} (hax : P.ax s u) (hrule : P.rule u s t) :
    HasType P ([] : Ctx 𝒮 𝒱) (.pi x (.const s) (.var x)) (.const t) := by
  have h_s : HasType P ([] : Ctx 𝒮 𝒱) (.const s) (.const u) := .sort .nil hax
  have h_ctx : ValidCtx P [(x, .const s)] := .cons .nil h_s (by simp)
  have h_var : HasType P [(x, .const s)] (unarySub (.var x) x (.var x)) (.const s) := by
    simpa using HasType.var h_ctx List.mem_cons_self
  exact .prod h_s h_var hrule (by simp)

/-- Monotonicity of context validity and typing with respect to inclusion of PTS axioms and
product rules. -/
theorem hasType_mono {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P Q : PTS 𝒮}
    (hax : ∀ {s₁ s₂}, P.ax s₁ s₂ → Q.ax s₁ s₂)
    (hrule : ∀ {s₁ s₂ s₃}, P.rule s₁ s₂ s₃ → Q.rule s₁ s₂ s₃)
    {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱} (h : HasType P Γ M A) : HasType Q Γ M A :=
  @HasType.rec 𝒮 𝒱 _ P
    (fun Γ _ ↦ ValidCtx Q Γ) (fun Γ M A _ ↦ HasType Q Γ M A)
    .nil (fun _ _ hx ihΓ ihA ↦ .cons ihΓ ihA hx)
    (fun _ ha ihΓ ↦ .sort ihΓ (hax ha)) (fun _ hmem ihΓ ↦ .var ihΓ hmem)
    (fun _ _ hr hy ihA ihB ↦ .prod ihA ihB (hrule hr) hy)
    (fun _ _ _ hr hzM hzB ihA ihM ihB ↦ .abs ihA ihM ihB (hrule hr) hzM hzB)
    (fun _ _ ihM ihN ↦ .app ihM ihN) (fun _ _ hconv ihM ihB ↦ .conv ihM ihB hconv)
    Γ M A h

/-- In `impredicativeCorePTS`, $\Pi[x : *] x : *$ is derivable in the empty context. -/
theorem hasType_impredicativeCorePTS_falsehood {𝒱 : Type*} [Denumerable 𝒱] (x : 𝒱) :
    HasType impredicativeCorePTS [] (.pi x (.const .star) (.var x)) (.const .star) :=
  hasType_falsehood_of_ax_rule (u := .box) ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-- In System $F$ (`systemFPTS`), $\Pi[x : *] x : *$ is derivable in the empty context. -/
theorem hasType_systemFPTS_falsehood {𝒱 : Type*} [Denumerable 𝒱] (x : 𝒱) :
    HasType systemFPTS [] (.pi x (.const .star) (.var x)) (.const .star) :=
  hasType_falsehood_of_ax_rule (u := .box) ⟨rfl, rfl⟩ (Or.inr ⟨rfl, rfl, rfl⟩)

/-- In $\lambda\text{P}2$ (`lambdaP2PTS`), $\Pi[x : *] x : *$ is derivable in the empty context. -/
theorem hasType_lambdaP2PTS_falsehood {𝒱 : Type*} [Denumerable 𝒱] (x : 𝒱) :
    HasType lambdaP2PTS [] (.pi x (.const .star) (.var x)) (.const .star) :=
  hasType_falsehood_of_ax_rule (u := .box) ⟨rfl, rfl⟩ (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

/-- In $\lambda\omega$ (`lambdaOmegaPTS`), $\Pi[x : *] x : *$ is derivable in the empty context. -/
theorem hasType_lambdaOmegaPTS_falsehood {𝒱 : Type*} [Denumerable 𝒱] (x : 𝒱) :
    HasType lambdaOmegaPTS [] (.pi x (.const .star) (.var x)) (.const .star) :=
  hasType_falsehood_of_ax_rule (u := .box) ⟨rfl, rfl⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

/-- In the Calculus of Constructions (`calculusOfConstructionsPTS`), $\Pi[x : *] x : *$ is
derivable in the empty context. -/
theorem hasType_calculusOfConstructionsPTS_falsehood {𝒱 : Type*} [Denumerable 𝒱] (x : 𝒱) :
    HasType calculusOfConstructionsPTS [] (.pi x (.const .star) (.var x)) (.const .star) :=
  hasType_falsehood_of_ax_rule (u := .box) ⟨rfl, rfl⟩ rfl

/-- Polymorphic identity $\lambda[0 : *]\, \lambda[1 : 0]\, 1 : \Pi[0 : *]\, \Pi[1 : 0]\, 0$ in
System $F$ (`systemFPTS`) over `ℕ`-indexed variables. -/
theorem hasType_systemFPTS_polyId_nat :
    HasType systemFPTS ([] : Ctx CubeSort ℕ)
      (.lam 0 (.const .star) (.lam 1 (.var 0) (.var 1)))
      (.pi 0 (.const .star) (.pi 1 (.var 0) (.var 0))) := by
  have h_star : HasType systemFPTS ([] : Ctx CubeSort ℕ) (.const .star) (.const .box) :=
    .sort .nil ⟨rfl, rfl⟩
  have h_ctx0 : ValidCtx systemFPTS [(0, Term.const CubeSort.star)] :=
    .cons .nil h_star (by simp)
  have h_v0 : HasType systemFPTS [(0, Term.const CubeSort.star)] (.var 0) (.const .star) :=
    .var h_ctx0 List.mem_cons_self
  have h_ctx1 : ValidCtx systemFPTS [(1, Term.var 0), (0, Term.const CubeSort.star)] :=
    .cons h_ctx0 h_v0 (by simp)
  have h_v1 : HasType systemFPTS [(1, Term.var 0), (0, Term.const CubeSort.star)]
      (unarySub (.var 1) 1 (.var 1)) (unarySub (.var 0) 1 (.var 1)) := by
    simpa using HasType.var h_ctx1 List.mem_cons_self
  have h_v0_wk : HasType systemFPTS [(1, Term.var 0), (0, Term.const CubeSort.star)]
      (unarySub (.var 0) 1 (.var 1)) (.const .star) := by
    simpa using hasType_weakening h_v0 (by simp) h_v0
  have h_inner_lam : HasType systemFPTS [(0, Term.const CubeSort.star)]
      (.lam 1 (.var 0) (.var 1)) (.pi 1 (.var 0) (.var 0)) :=
    .abs h_v0 h_v1 h_v0_wk (Or.inl ⟨rfl, rfl, rfl⟩) (by simp) (by simp)
  have h_inner_pi : HasType systemFPTS [(0, Term.const CubeSort.star)]
      (.pi 1 (.var 0) (.var 0)) (.const .star) :=
    .prod h_v0 h_v0_wk (Or.inl ⟨rfl, rfl, rfl⟩) (by simp)
  have h_lam_open : HasType systemFPTS [(0, Term.const CubeSort.star)]
      (unarySub (.lam 1 (.var 0) (.var 1)) 0 (.var 0))
      (unarySub (.pi 1 (.var 0) (.var 0)) 0 (.var 0)) := by
    have h₁ := hasType_of_alphaConv
      (unarySub_self_var_sub (.lam 1 (.var 0 : Term CubeSort ℕ) (.var 1)) 0 ▸
        (alphaConv_sub_idSub _).symm) h_inner_lam
    exact hasType_type_of_alphaConv
      (unarySub_self_var_sub (.pi 1 (.var 0 : Term CubeSort ℕ) (.var 0)) 0 ▸
        (alphaConv_sub_idSub _).symm) h₁
  have h_pi_open : HasType systemFPTS [(0, Term.const CubeSort.star)]
      (unarySub (.pi 1 (.var 0) (.var 0)) 0 (.var 0)) (.const .star) :=
    hasType_of_alphaConv
      (unarySub_self_var_sub (.pi 1 (.var 0 : Term CubeSort ℕ) (.var 0)) 0 ▸
        (alphaConv_sub_idSub _).symm) h_inner_pi
  exact .abs h_star h_lam_open h_pi_open (Or.inr ⟨rfl, rfl, rfl⟩) (by simp) (by simp)

end Papers.arxiv_2607_20188
