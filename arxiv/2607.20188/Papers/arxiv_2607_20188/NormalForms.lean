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
# Operational and Inductive Normal and Neutral Forms, Soundness, and Completeness

This module formalizes under standard Lean axioms the operational and mutually inductive
characterizations of normal and neutral $\lambda$-terms for Pure Type Systems (PTS) with
Stoughton's simultaneous substitutions, weak normalization and normalizing PTS specifications,
soundness of the inductive predicates with respect to operational irreducibility, stability and
antirenaming under variable renamings, and completeness of the inductive characterization on
well-typed terms.

## Main declarations

* `Papers.arxiv_2607_20188.IsNormal`, `Papers.arxiv_2607_20188.IsNeutral`: Operational
  normal-form ($\mathsf{nf}\ M$) and neutral-form ($\mathsf{ne}\ M$) predicates on untyped PTS
  $\lambda$-terms, together with `Papers.arxiv_2607_20188.isNormal_of_isNeutral` and
  `Papers.arxiv_2607_20188.eq_of_isNormal_of_manyStepBeta`.
* `Papers.arxiv_2607_20188.isNormal_app_inversion`,
  `Papers.arxiv_2607_20188.isNormal_lam_inversion`,
  `Papers.arxiv_2607_20188.isNormal_pi_inversion`: Structural inversion lemmas for `IsNormal`.
* `Papers.arxiv_2607_20188.WeaklyNormalizing`, `Papers.arxiv_2607_20188.Normalizing`: Weak
  normalization of $\lambda$-terms ($\mathsf{wn}\ M$) and weakly normalizing Pure Type Systems.
* `Papers.arxiv_2607_20188.Nf`, `Papers.arxiv_2607_20188.Ne`: Mutually inductive normal-form
  ($\mathsf{Nf}\ M$) and head-indexed neutral-form ($\mathsf{Ne}_x\ M$) predicates and their
  constructor inversion equivalences.
* `Papers.arxiv_2607_20188.isNormal_of_nf`, `Papers.arxiv_2607_20188.isNeutral_of_ne`,
  `Papers.arxiv_2607_20188.isNormal_of_ne`: Soundness of `Nf` and `Ne` with respect to
  `IsNormal` and `IsNeutral`.
* `Papers.arxiv_2607_20188.isNormal_sub_of_isRenaming`,
  `Papers.arxiv_2607_20188.nf_sub_of_isRenaming`,
  `Papers.arxiv_2607_20188.exists_ne_sub_of_isRenaming`,
  `Papers.arxiv_2607_20188.nf_of_nf_sub_isRenaming`,
  `Papers.arxiv_2607_20188.exists_ne_of_ne_sub_isRenaming`: Equivariance and antirenaming of
  `IsNormal`, `Nf`, and `Ne` under variable renamings.
* `Papers.arxiv_2607_20188.nf_of_hasType_of_isNormal`,
  `Papers.arxiv_2607_20188.exists_ne_of_hasType_of_isNeutral`: Completeness of `Nf` and `Ne`
  with respect to `IsNormal` and `IsNeutral` on well-typed PTS terms.

## Source correspondence

* `main.tex`, `\label{sec:normalforms}` (Section 5.1): `IsNormal`,
  `IsNeutral`, `WeaklyNormalizing`, `Normalizing`, `Nf`, `Ne`.
* `\label{lemma:inversionnf}`, `\label{lemma:inversionAppNf}` (Section 5.1, Inversion Lemmas for
  `nf`, item (i)): `isNormal_app_inversion`.
* `\label{lemma:inversionAbsNf}` (Section 5.1, Inversion Lemmas for `nf`, item (ii)):
  `isNormal_lam_inversion`, `isNormal_lam_iff`.
* Section 5.1, Inversion Lemmas for `nf`, item (iii): `isNormal_pi_inversion`, `isNormal_pi_iff`.
* `\label{sec:soundnessnf}`, `\label{lemma:soundnessNf}` (Section 5.2, Soundness of `Nf`/`Ne`,
  items (i)–(ii)): `isNormal_of_nf`, `isNormal_of_ne`, `isNeutral_of_ne`.
* Section 5.2, Renaming compatibility, item (i): `isNormal_sub_of_isRenaming`.
* `\label{lemma:stabilityNfUnderRenaming}` (Section 5.2, item (ii)): `nf_sub_of_isRenaming`.
* Section 5.2, Renaming compatibility, item (iii): `exists_ne_sub_of_isRenaming`.
* `\label{lemma:antirenamingNf}` (Section 5.2, item (iv)): `nf_of_nf_sub_isRenaming`.
* Section 5.2, Renaming compatibility, item (v): `exists_ne_of_ne_sub_isRenaming`.
* `\label{lemma:completenessNf}` (Section 5.2, Completeness of `Nf`/`Ne`, items (i)–(ii)):
  `nf_of_hasType_of_isNormal`, `exists_ne_of_hasType_of_isNeutral`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20188

/-! ### Operational Normal Forms, Neutral Forms, and Weak Normalization -/

section OperationalNormalForms

variable {𝒞 𝒱 : Type*} [Denumerable 𝒱]

/-- Operational normal-form predicate $\mathsf{nf}\ M$, holding when `M` admits no one-step
$\beta$-reduction. -/
def IsNormal (M : Term 𝒞 𝒱) : Prop :=
  ∀ {N}, ¬ BetaStep M N

/-- Definitional unfolding of `IsNormal`. -/
lemma isNormal_def (M : Term 𝒞 𝒱) : IsNormal M ↔ ∀ {N}, ¬ BetaStep M N := Iff.rfl

/-- Unfolding characterization of `IsNormal` for proof automation. -/
@[grind =]
theorem isNormal_iff {M : Term 𝒞 𝒱} : IsNormal M ↔ ∀ {N}, ¬ BetaStep M N := Iff.rfl

/-- Every sort constant $\mathsf{c}\ s$ is in operational normal form. -/
@[simp]
theorem isNormal_const (s : 𝒞) : IsNormal (.const s : Term 𝒞 𝒱) :=
  fun h ↦ not_betaStep_const s _ h

/-- Every variable $\mathsf{v}\ x$ is in operational normal form. -/
@[simp]
theorem isNormal_var (x : 𝒱) : IsNormal (.var x : Term 𝒞 𝒱) :=
  fun h ↦ not_betaStep_var x _ h

/-- A $\beta$-redex $(\lambda[x : A] M) \cdot N$ is never in operational normal form. -/
@[simp]
theorem not_isNormal_app_lam (x : 𝒱) (A M N : Term 𝒞 𝒱) :
    ¬ IsNormal (.app (.lam x A M) N) :=
  fun h ↦ h (.beta x A M N)

/-- An operational normal form reduces in finitely many $\beta$-steps only to itself. -/
theorem eq_of_isNormal_of_manyStepBeta {M N : Term 𝒞 𝒱}
    (hM : IsNormal M) (hred : ManyStepBeta M N) : M = N := by
  rw [manyStepBeta_def] at hred
  cases hred with
  | refl _ => rfl
  | step hs _ => exact absurd hs hM

/-- Operational neutral-form predicate $\mathsf{ne}\ M$, holding when `M` is an iterated
application headed by a variable whose arguments are operational normal forms. -/
def IsNeutral : Term 𝒞 𝒱 → Prop
  | .var _ => True
  | .app M N => IsNeutral M ∧ IsNormal N
  | .const _ => False
  | .lam _ _ _ => False
  | .pi _ _ _ => False

/-- Every variable is an operational neutral form. -/
@[simp]
theorem isNeutral_var (x : 𝒱) : IsNeutral (.var x : Term 𝒞 𝒱) := trivial

/-- An application is operationally neutral if and only if its function is neutral and its argument
is in operational normal form. -/
@[simp, grind =]
theorem isNeutral_app {M N : Term 𝒞 𝒱} :
    IsNeutral (.app M N) ↔ IsNeutral M ∧ IsNormal N := Iff.rfl

/-- A sort constant is never an operational neutral form. -/
@[simp]
theorem not_isNeutral_const (s : 𝒞) : ¬ IsNeutral (.const s : Term 𝒞 𝒱) := id

/-- A $\lambda$-abstraction is never an operational neutral form. -/
@[simp]
theorem not_isNeutral_lam (x : 𝒱) (A M : Term 𝒞 𝒱) : ¬ IsNeutral (.lam x A M) := id

/-- A $\Pi$-type is never an operational neutral form. -/
@[simp]
theorem not_isNeutral_pi (x : 𝒱) (A B : Term 𝒞 𝒱) : ¬ IsNeutral (.pi x A B) := id

/-- Every operational neutral form is in operational normal form. -/
theorem isNormal_of_isNeutral {M : Term 𝒞 𝒱} (h : IsNeutral M) : IsNormal M := by
  induction M with
  | const s => exact absurd h (not_isNeutral_const s)
  | var x => exact isNormal_var x
  | lam x A M _ _ => exact absurd h (not_isNeutral_lam x A M)
  | pi x A B _ _ => exact absurd h (not_isNeutral_pi x A B)
  | app M₁ M₂ ih₁ _ =>
    obtain ⟨h₁, h₂⟩ := isNeutral_app.mp h
    intro P hstep
    rcases betaStep_app_iff.mp hstep with ⟨x, A, D, rfl, _⟩ | ⟨_, _, hs₁⟩ | ⟨_, _, hs₂⟩
    · exact not_isNeutral_lam x A D h₁
    · exact ih₁ h₁ hs₁
    · exact h₂ hs₂

/-- Structural inversion of `IsNormal` on an application: if $M \cdot N$ is in normal form, then
both `M` and `N` are in normal form. -/
theorem isNormal_app_inversion {M N : Term 𝒞 𝒱} (h : IsNormal (.app M N)) :
    IsNormal M ∧ IsNormal N :=
  ⟨fun hs ↦ h (betaStep_app_iff.mpr (Or.inr (Or.inl ⟨_, rfl, hs⟩))),
   fun hs ↦ h (betaStep_app_iff.mpr (Or.inr (Or.inr ⟨_, rfl, hs⟩)))⟩

/-- Structural inversion of `IsNormal` on a $\lambda$-abstraction: if $\lambda[x : A] M$ is in
normal form, then both `A` and `M` are in normal form. -/
theorem isNormal_lam_inversion {x : 𝒱} {A M : Term 𝒞 𝒱} (h : IsNormal (.lam x A M)) :
    IsNormal A ∧ IsNormal M :=
  ⟨fun hs ↦ h (betaStep_lam_iff.mpr (Or.inl ⟨_, rfl, hs⟩)),
   fun hs ↦ h (betaStep_lam_iff.mpr (Or.inr ⟨_, rfl, hs⟩))⟩

/-- Structural inversion of `IsNormal` on a $\Pi$-type: if $\Pi[x : A] B$ is in normal form, then
both `A` and `B` are in normal form. -/
theorem isNormal_pi_inversion {x : 𝒱} {A B : Term 𝒞 𝒱} (h : IsNormal (.pi x A B)) :
    IsNormal A ∧ IsNormal B :=
  ⟨fun hs ↦ h (betaStep_pi_iff.mpr (Or.inl ⟨_, rfl, hs⟩)),
   fun hs ↦ h (betaStep_pi_iff.mpr (Or.inr ⟨_, rfl, hs⟩))⟩

/-- A $\lambda$-abstraction is in operational normal form if and only if its domain and body are in
operational normal form. -/
@[simp, grind =]
theorem isNormal_lam_iff {x : 𝒱} {A M : Term 𝒞 𝒱} :
    IsNormal (.lam x A M) ↔ IsNormal A ∧ IsNormal M :=
  ⟨isNormal_lam_inversion, fun ⟨hA, hM⟩ _ hs ↦ by
    rcases betaStep_lam_iff.mp hs with ⟨_, _, hsA⟩ | ⟨_, _, hsM⟩
    · exact hA hsA
    · exact hM hsM⟩

/-- A $\Pi$-type is in operational normal form if and only if its domain and codomain are in
operational normal form. -/
@[simp, grind =]
theorem isNormal_pi_iff {x : 𝒱} {A B : Term 𝒞 𝒱} :
    IsNormal (.pi x A B) ↔ IsNormal A ∧ IsNormal B :=
  ⟨isNormal_pi_inversion, fun ⟨hA, hB⟩ _ hs ↦ by
    rcases betaStep_pi_iff.mp hs with ⟨_, _, hsA⟩ | ⟨_, _, hsB⟩
    · exact hA hsA
    · exact hB hsB⟩

/-- An application $M \cdot N$ is in operational normal form if and only if `M` is not a
$\lambda$-abstraction and both `M` and `N` are in operational normal form. -/
theorem isNormal_app_iff {M N : Term 𝒞 𝒱} :
    IsNormal (.app M N) ↔ (∀ x A D, M ≠ .lam x A D) ∧ IsNormal M ∧ IsNormal N := by
  refine ⟨fun h ↦ ⟨fun x A D hEq ↦ not_isNormal_app_lam x A D N (hEq ▸ h),
    isNormal_app_inversion h⟩, fun ⟨hnot, hM, hN⟩ _ hs ↦ ?_⟩
  rcases betaStep_app_iff.mp hs with ⟨x, A, D, hEq, _⟩ | ⟨_, _, hsM⟩ | ⟨_, _, hsN⟩
  · exact hnot x A D hEq
  · exact hM hsM
  · exact hN hsN

/-- Takahashi's complete development leaves every operational normal form syntactically fixed. -/
theorem takahashiStar_eq_self_of_isNormal {M : Term 𝒞 𝒱} (h : IsNormal M) :
    takahashiStar M = M := by
  induction M with
  | const _ => rfl
  | var _ => rfl
  | lam _ _ _ ihA ihM =>
    obtain ⟨hA, hM⟩ := isNormal_lam_inversion h
    simp only [takahashiStar_lam, ihA hA, ihM hM]
  | pi _ _ _ ihA ihB =>
    obtain ⟨hA, hB⟩ := isNormal_pi_inversion h
    simp only [takahashiStar_pi, ihA hA, ihB hB]
  | app M₁ M₂ ih₁ ih₂ =>
    obtain ⟨hnot, h₁, h₂⟩ := isNormal_app_iff.mp h
    rw [takahashiStar_app_of_not_lam hnot, ih₁ h₁, ih₂ h₂]

/-- Uniqueness of operational normal forms up to $\alpha$-conversion: any two $\beta$-convertible
operational normal forms are $\alpha$-convertible. -/
theorem alphaConv_of_isNormal_of_betaConv {M N : Term 𝒞 𝒱}
    (hM : IsNormal M) (hN : IsNormal N) (hconv : BetaConv M N) : AlphaConv M N := by
  obtain ⟨P₁, P₂, h₁, h₂, hα⟩ := church_rosser_conv hconv
  rw [eq_of_isNormal_of_manyStepBeta hM h₁, eq_of_isNormal_of_manyStepBeta hN h₂]
  exact hα

/-- Weak normalization predicate $\mathsf{wn}\ M$, asserting that `M` reduces in finitely many
$\beta$-steps to some operational normal form `N`. -/
def WeaklyNormalizing (M : Term 𝒞 𝒱) : Prop :=
  ∃ N, IsNormal N ∧ ManyStepBeta M N

/-- Definitional unfolding of `WeaklyNormalizing`. -/
lemma weaklyNormalizing_def (M : Term 𝒞 𝒱) :
    WeaklyNormalizing M ↔ ∃ N, IsNormal N ∧ ManyStepBeta M N := Iff.rfl

/-- Unfolding equivalence for `WeaklyNormalizing`. -/
@[simp, grind =]
theorem weaklyNormalizing_iff {M : Term 𝒞 𝒱} :
    WeaklyNormalizing M ↔ ∃ N, IsNormal N ∧ ManyStepBeta M N := Iff.rfl

/-- Every operational normal form is weakly normalizing in zero steps. -/
theorem WeaklyNormalizing.of_isNormal {M : Term 𝒞 𝒱} (h : IsNormal M) :
    WeaklyNormalizing M :=
  ⟨M, h, .refl M⟩

/-- Backward closure of weak normalization along many-step $\beta$-reduction. -/
theorem WeaklyNormalizing.of_manyStepBeta {M N : Term 𝒞 𝒱}
    (hred : ManyStepBeta M N) (hN : WeaklyNormalizing N) : WeaklyNormalizing M := by
  obtain ⟨P, hP, hNP⟩ := hN
  exact ⟨P, hP, hred.trans hNP⟩

end OperationalNormalForms

/-! ### Weakly Normalizing Pure Type Systems -/

/-- Predicate asserting that a Pure Type System `P` is weakly normalizing: in every derivable
typing judgment $\Gamma \vdash_{\mathsf{s}} M : A$, both the subject `M` and the predicate `A` are
weakly normalizing. -/
def Normalizing {𝒮 𝒱 : Type*} [Denumerable 𝒱] (P : PTS 𝒮) : Prop :=
  ∀ {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱}, HasType P Γ M A →
    WeaklyNormalizing M ∧ WeaklyNormalizing A

/-- Definitional unfolding of `Normalizing`. -/
lemma normalizing_def {𝒮 𝒱 : Type*} [Denumerable 𝒱] (P : PTS 𝒮) :
    Normalizing (𝒱 := 𝒱) P ↔
      ∀ {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱}, HasType P Γ M A →
        WeaklyNormalizing M ∧ WeaklyNormalizing A :=
  Iff.rfl

/-- Unfolding equivalence for `Normalizing`. -/
@[simp, grind =]
theorem normalizing_iff {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮} :
    Normalizing (𝒱 := 𝒱) P ↔
      ∀ {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱}, HasType P Γ M A →
        WeaklyNormalizing M ∧ WeaklyNormalizing A :=
  Iff.rfl

/-! ### Mutually Inductive `Nf` and `Ne` Characterizations -/

section InductiveNormalForms

variable {𝒞 𝒱 : Type*}

mutual

/-- Inductive normal-form predicate $\mathsf{Nf}\ M$ on PTS $\lambda$-terms, excluding ill-typed
stuck applications headed by sorts or $\Pi$-types. -/
inductive Nf : Term 𝒞 𝒱 → Prop
  /-- Every sort constant $\mathsf{c}\ s$ is an inductive normal form. -/
  | sort (s : 𝒞) : Nf (.const s)
  /-- A $\lambda$-abstraction is an inductive normal form when its domain and body are. -/
  | lam {x : 𝒱} {A M : Term 𝒞 𝒱} : Nf A → Nf M → Nf (.lam x A M)
  /-- A $\Pi$-type is an inductive normal form when its domain and codomain are. -/
  | pi {x : 𝒱} {A B : Term 𝒞 𝒱} : Nf A → Nf B → Nf (.pi x A B)
  /-- Every inductive neutral form with head variable `x` is an inductive normal form. -/
  | neu {x : 𝒱} {M : Term 𝒞 𝒱} : Ne x M → Nf M

/-- Inductive neutral-form predicate $\mathsf{Ne}_x\ M$, indexing an iterated variable-headed
application by its head variable `x`. -/
inductive Ne : 𝒱 → Term 𝒞 𝒱 → Prop
  /-- Variable `x` is an inductive neutral form with head variable `x`. -/
  | var (x : 𝒱) : Ne x (.var x)
  /-- Applying an inductive neutral form with head `x` to an inductive normal form preserves head
  variable `x`. -/
  | app {x : 𝒱} {M N : Term 𝒞 𝒱} : Ne x M → Nf N → Ne x (.app M N)

end

/-- Every sort constant satisfies `Nf`. -/
@[simp]
theorem nf_const (s : 𝒞) : Nf (.const s : Term 𝒞 𝒱) := .sort s

/-- Every variable satisfies `Nf` via `Nf.neu` and `Ne.var`. -/
@[simp]
theorem nf_var (x : 𝒱) : Nf (.var x : Term 𝒞 𝒱) := .neu (.var x)

/-- Inversion of `Ne` on a sort constant. -/
@[simp, grind =]
theorem ne_const_iff {x : 𝒱} {s : 𝒞} : Ne x (.const s : Term 𝒞 𝒱) ↔ False :=
  ⟨fun h ↦ (nomatch h), False.elim⟩

/-- Inversion of `Ne` on a variable term. -/
@[simp, grind =]
theorem ne_var_iff {x y : 𝒱} : Ne x (.var y : Term 𝒞 𝒱) ↔ x = y :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .var x⟩

/-- Inversion of `Ne` on a $\lambda$-abstraction. -/
@[simp, grind =]
theorem ne_lam_iff {x y : 𝒱} {A M : Term 𝒞 𝒱} : Ne x (.lam y A M) ↔ False :=
  ⟨fun h ↦ (nomatch h), False.elim⟩

/-- Inversion of `Ne` on a $\Pi$-type. -/
@[simp, grind =]
theorem ne_pi_iff {x y : 𝒱} {A B : Term 𝒞 𝒱} : Ne x (.pi y A B) ↔ False :=
  ⟨fun h ↦ (nomatch h), False.elim⟩

/-- Inversion of `Ne` on an application. -/
@[simp, grind =]
theorem ne_app_iff {x : 𝒱} {M N : Term 𝒞 𝒱} : Ne x (.app M N) ↔ Ne x M ∧ Nf N :=
  ⟨fun h ↦ by cases h with | app hM hN => exact ⟨hM, hN⟩, fun ⟨hM, hN⟩ ↦ .app hM hN⟩

/-- Inversion of `Nf` on a $\lambda$-abstraction. -/
@[simp, grind =]
theorem nf_lam_iff {x : 𝒱} {A M : Term 𝒞 𝒱} : Nf (.lam x A M) ↔ Nf A ∧ Nf M := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hM⟩ ↦ .lam hA hM⟩
  cases h with
  | lam hA hM => exact ⟨hA, hM⟩
  | neu hne => nomatch hne

/-- Inversion of `Nf` on a $\Pi$-type. -/
@[simp, grind =]
theorem nf_pi_iff {x : 𝒱} {A B : Term 𝒞 𝒱} : Nf (.pi x A B) ↔ Nf A ∧ Nf B := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ .pi hA hB⟩
  cases h with
  | pi hA hB => exact ⟨hA, hB⟩
  | neu hne => nomatch hne

/-- Inversion of `Nf` on an application: an application is an inductive normal form if and only if
its function is an inductive neutral form for some head variable `x` and its argument is an
inductive normal form. -/
@[simp, grind =]
theorem nf_app_iff {M N : Term 𝒞 𝒱} : Nf (.app M N) ↔ ∃ x, Ne x M ∧ Nf N := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hM, hN⟩ ↦ .neu (.app hM hN)⟩
  cases h with
  | neu hne =>
    cases hne with
    | app hM hN => exact ⟨_, hM, hN⟩

/-- Uniqueness of the head variable of an inductive neutral form. -/
theorem ne_head_unique {x y : 𝒱} {M : Term 𝒞 𝒱} : Ne x M → Ne y M → x = y
  | .var _, hy => (ne_var_iff.mp hy).symm
  | .app hx _, hy => ne_head_unique hx (ne_app_iff.mp hy).1

/-- The head variable `x` of any inductive neutral form `Ne x M` occurs free in `M`. -/
theorem mem_fv_of_ne [Encodable 𝒱] {x : 𝒱} {M : Term 𝒞 𝒱} : Ne x M → x ∈ fv M
  | .var _ => by simp
  | .app hM _ => List.mem_append_left _ (mem_fv_of_ne hM)

/-- Stuck applications $(\mathsf{c}\ s) \cdot M$ headed by a sort constant are excluded from
`Nf`. -/
theorem not_nf_app_const (s : 𝒞) (M : Term 𝒞 𝒱) : ¬ Nf (.app (.const s) M) := by simp

/-- Stuck applications $(\Pi[x : A] B) \cdot M$ headed by a $\Pi$-type are excluded from `Nf`. -/
theorem not_nf_app_pi (x : 𝒱) (A B M : Term 𝒞 𝒱) : ¬ Nf (.app (.pi x A B) M) := by simp

/-- Untyped stuck applications $(\mathsf{c}\ s) \cdot M$ are operationally normal whenever `M` is
operationally normal, witnessing that `Nf` is strictly stronger than `IsNormal` on ill-typed
terms. -/
theorem isNormal_app_const [Denumerable 𝒱] {s : 𝒞} {M : Term 𝒞 𝒱} (hM : IsNormal M) :
    IsNormal (.app (.const s) M) :=
  isNormal_app_iff.mpr ⟨(by rintro _ _ _ ⟨⟩), isNormal_const s, hM⟩

/-- Untyped stuck applications $(\Pi[x : A] B) \cdot M$ are operationally normal whenever `A`, `B`,
and `M` are operationally normal. -/
theorem isNormal_app_pi [Denumerable 𝒱] {x : 𝒱} {A B M : Term 𝒞 𝒱}
    (hA : IsNormal A) (hB : IsNormal B) (hM : IsNormal M) :
    IsNormal (.app (.pi x A B) M) :=
  isNormal_app_iff.mpr ⟨(by rintro _ _ _ ⟨⟩), isNormal_pi_iff.mpr ⟨hA, hB⟩, hM⟩

end InductiveNormalForms

/-! ### Soundness of `Nf` and `Ne` -/

section Soundness

variable {𝒞 𝒱 : Type*} [Denumerable 𝒱]

/-- Soundness of `Nf`: every inductive normal form is in operational normal form. -/
theorem isNormal_of_nf {M : Term 𝒞 𝒱} (h : Nf M) : IsNormal M :=
  @Nf.rec 𝒞 𝒱 (fun M _ ↦ IsNormal M) (fun _ M _ ↦ IsNeutral M)
    (fun s ↦ isNormal_const s)
    (fun _ _ ihA ihM ↦ isNormal_lam_iff.mpr ⟨ihA, ihM⟩)
    (fun _ _ ihA ihB ↦ isNormal_pi_iff.mpr ⟨ihA, ihB⟩)
    (fun _ ihne ↦ isNormal_of_isNeutral ihne)
    (fun x ↦ isNeutral_var x)
    (fun _ _ ihM ihN ↦ isNeutral_app.mpr ⟨ihM, ihN⟩)
    M h

/-- Soundness of `Ne` with respect to `IsNeutral`: every inductive neutral form is an operational
neutral form. -/
theorem isNeutral_of_ne {x : 𝒱} {M : Term 𝒞 𝒱} (h : Ne x M) : IsNeutral M :=
  @Ne.rec 𝒞 𝒱 (fun M _ ↦ IsNormal M) (fun _ M _ ↦ IsNeutral M)
    (fun s ↦ isNormal_const s)
    (fun _ _ ihA ihM ↦ isNormal_lam_iff.mpr ⟨ihA, ihM⟩)
    (fun _ _ ihA ihB ↦ isNormal_pi_iff.mpr ⟨ihA, ihB⟩)
    (fun _ ihne ↦ isNormal_of_isNeutral ihne)
    (fun y ↦ isNeutral_var y)
    (fun _ _ ihM ihN ↦ isNeutral_app.mpr ⟨ihM, ihN⟩)
    x M h

/-- Soundness of `Ne` with respect to `IsNormal`: every inductive neutral form is in operational
normal form. -/
theorem isNormal_of_ne {x : 𝒱} {M : Term 𝒞 𝒱} (h : Ne x M) : IsNormal M :=
  isNormal_of_isNeutral (isNeutral_of_ne h)

/-- Any inductive normal form that is operationally neutral is an inductive neutral form for some
head variable `x`. -/
theorem exists_ne_of_nf_of_isNeutral {M : Term 𝒞 𝒱} (hNf : Nf M) (hne : IsNeutral M) :
    ∃ x, Ne x M := by
  cases hNf with
  | sort s => exact absurd hne (not_isNeutral_const s)
  | lam _ _ => exact absurd hne (not_isNeutral_lam _ _ _)
  | pi _ _ => exact absurd hne (not_isNeutral_pi _ _ _)
  | neu hNe => exact ⟨_, hNe⟩

end Soundness

/-! ### Renaming Equivariance and Antirenaming for `IsNormal`, `Nf`, and `Ne` -/

section Renamings

variable {𝒞 𝒱 : Type*} [Denumerable 𝒱]

/-- Operational normal forms are preserved under variable renamings: if `ρ` is a renaming and `M`
is in operational normal form, then $M \bullet \rho$ is in operational normal form. -/
theorem isNormal_sub_of_isRenaming {M : Term 𝒞 𝒱} {ρ : Sub 𝒞 𝒱}
    (hρ : IsRenaming ρ) (hM : IsNormal M) : IsNormal (sub M ρ) := fun hstep ↦ by
  obtain ⟨_, hMN⟩ := exists_betaStep_of_sub_isRenaming hρ hstep
  exact hM hMN

/-- Antirenaming (and general anti-substitution) for `IsNormal`: if $M \bullet \sigma$ is in
operational normal form for any simultaneous substitution $\sigma$, then `M` is in operational
normal form. -/
theorem isNormal_of_isNormal_sub {M : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱}
    (h : IsNormal (sub M σ)) : IsNormal M := fun hstep ↦ by
  obtain ⟨_, hQ, _⟩ := exists_betaStep_sub (σ := σ) hstep
  exact h hQ

/-- Equivalence of operational normality before and after applying a variable renaming. -/
theorem isNormal_sub_iff_of_isRenaming {M : Term 𝒞 𝒱} {ρ : Sub 𝒞 𝒱} (hρ : IsRenaming ρ) :
    IsNormal (sub M ρ) ↔ IsNormal M :=
  ⟨isNormal_of_isNormal_sub, isNormal_sub_of_isRenaming hρ⟩

/-- Equivalence of operational neutrality before and after applying a variable renaming. -/
theorem isNeutral_sub_iff_of_isRenaming {M : Term 𝒞 𝒱} {ρ : Sub 𝒞 𝒱} (hρ : IsRenaming ρ) :
    IsNeutral (sub M ρ) ↔ IsNeutral M := by
  induction M generalizing ρ with
  | const _ => simp
  | var x =>
    obtain ⟨y, hy⟩ := isRenaming_iff_exists_var.mp hρ x
    simp only [sub_var, hy, isNeutral_var]
  | lam _ _ _ _ _ => simp only [sub_lam, not_isNeutral_lam]
  | pi _ _ _ _ _ => simp only [sub_pi, not_isNeutral_pi]
  | app _ _ ih₁ _ =>
    simp only [sub_app, isNeutral_app, ih₁ hρ, isNormal_sub_iff_of_isRenaming hρ]

/-- Unary variable renaming preserves `IsNormal`. -/
theorem isNormal_unarySub_var {M : Term 𝒞 𝒱} (x y : 𝒱) (hM : IsNormal M) :
    IsNormal (unarySub M x (.var y)) := by
  rw [unarySub_def]
  exact isNormal_sub_of_isRenaming isRenaming_updateSub_idSub hM

/-- Stability of inductive normal forms `Nf` under variable renamings: if `ρ` is a renaming and
`Nf M`, then `Nf (sub M ρ)`. -/
theorem nf_sub_of_isRenaming {M : Term 𝒞 𝒱} {ρ : Sub 𝒞 𝒱}
    (hρ : IsRenaming ρ) (hM : Nf M) : Nf (sub M ρ) :=
  @Nf.rec 𝒞 𝒱
    (fun M _ ↦ ∀ (ρ : Sub 𝒞 𝒱), IsRenaming ρ → Nf (sub M ρ))
    (fun _ M _ ↦ ∀ (ρ : Sub 𝒞 𝒱), IsRenaming ρ → ∃ y, Ne y (sub M ρ))
    (fun s _ _ ↦ by rw [sub_const]; exact .sort s)
    (fun _ _ ihA ihM ρ hρ ↦ by
      rw [sub_lam]; exact .lam (ihA ρ hρ) (ihM _ (isRenaming_updateSub_var hρ _ _)))
    (fun _ _ ihA ihB ρ hρ ↦ by
      rw [sub_pi]; exact .pi (ihA ρ hρ) (ihB _ (isRenaming_updateSub_var hρ _ _)))
    (fun _ ihne ρ hρ ↦ let ⟨_, hy⟩ := ihne ρ hρ; .neu hy)
    (fun x ρ hρ ↦ by
      obtain ⟨y, hy⟩ := isRenaming_iff_exists_var.mp hρ x
      rw [sub_var, hy]; exact ⟨y, .var y⟩)
    (fun _ _ ihM ihN ρ hρ ↦ by
      obtain ⟨y, hy⟩ := ihM ρ hρ
      rw [sub_app]; exact ⟨y, .app hy (ihN ρ hρ)⟩)
    M hM ρ hρ

/-- Explicit head-variable form of renaming equivariance for `Ne`: if `ρ` is a renaming mapping
`x` to `.var y` and `Ne x M`, then `Ne y (sub M ρ)`. -/
theorem ne_sub_of_isRenaming_eq_var {x y : 𝒱} {ρ : Sub 𝒞 𝒱} {M : Term 𝒞 𝒱}
    (hρ : IsRenaming ρ) (hx : ρ x = .var y) : Ne x M → Ne y (sub M ρ)
  | .var _ => by rw [sub_var, hx]; exact .var y
  | .app hM hN => .app (ne_sub_of_isRenaming_eq_var hρ hx hM) (nf_sub_of_isRenaming hρ hN)

/-- Equivariance of inductive neutral forms `Ne` under variable renamings: if `ρ` is a renaming and
`Ne x M`, then `Ne y (sub M ρ)` for some head variable `y`. -/
theorem exists_ne_sub_of_isRenaming {x : 𝒱} {ρ : Sub 𝒞 𝒱} {M : Term 𝒞 𝒱}
    (hρ : IsRenaming ρ) (hM : Ne x M) : ∃ y, Ne y (sub M ρ) := by
  obtain ⟨y, hy⟩ := isRenaming_iff_exists_var.mp hρ x
  exact ⟨y, ne_sub_of_isRenaming_eq_var hρ hy hM⟩

private theorem antirenaming_nf_ne_aux (M : Term 𝒞 𝒱) :
    (∀ {ρ : Sub 𝒞 𝒱}, IsRenaming ρ → Nf (sub M ρ) → Nf M) ∧
      (∀ {x : 𝒱} {ρ : Sub 𝒞 𝒱}, IsRenaming ρ → Ne x (sub M ρ) → ∃ y, Ne y M) := by
  induction M with
  | const s => exact ⟨fun _ _ ↦ .sort s, fun _ h ↦ nomatch h⟩
  | var z => exact ⟨fun _ _ ↦ .neu (.var z), fun _ _ ↦ ⟨z, .var z⟩⟩
  | lam z _ _ ihA ihD =>
    refine ⟨fun hρ h ↦ ?_, fun _ h ↦ by rw [sub_lam] at h; nomatch h⟩
    rw [sub_lam, nf_lam_iff] at h
    exact .lam (ihA.1 hρ h.1) (ihD.1 (isRenaming_updateSub_var hρ z _) h.2)
  | pi z _ _ ihA ihB =>
    refine ⟨fun hρ h ↦ ?_, fun _ h ↦ by rw [sub_pi] at h; nomatch h⟩
    rw [sub_pi, nf_pi_iff] at h
    exact .pi (ihA.1 hρ h.1) (ihB.1 (isRenaming_updateSub_var hρ z _) h.2)
  | app _ _ ih₁ ih₂ =>
    refine ⟨fun hρ h ↦ ?_, fun hρ h ↦ ?_⟩
    · rw [sub_app, nf_app_iff] at h
      obtain ⟨_, hne₁, hnf₂⟩ := h
      obtain ⟨y, hy₁⟩ := ih₁.2 hρ hne₁
      exact .neu (.app hy₁ (ih₂.1 hρ hnf₂))
    · rw [sub_app, ne_app_iff] at h
      obtain ⟨y, hy₁⟩ := ih₁.2 hρ h.1
      exact ⟨y, .app hy₁ (ih₂.1 hρ h.2)⟩

/-- Antirenaming for `Nf`: if `ρ` is a renaming and `Nf (sub M ρ)`, then `Nf M`. -/
theorem nf_of_nf_sub_isRenaming {M : Term 𝒞 𝒱} {ρ : Sub 𝒞 𝒱}
    (hρ : IsRenaming ρ) (hM : Nf (sub M ρ)) : Nf M :=
  (antirenaming_nf_ne_aux M).1 hρ hM

/-- Antirenaming for `Ne`: if `ρ` is a renaming and `Ne x (sub M ρ)`, then `Ne y M` for some head
variable `y`. -/
theorem exists_ne_of_ne_sub_isRenaming {x : 𝒱} {ρ : Sub 𝒞 𝒱} {M : Term 𝒞 𝒱}
    (hρ : IsRenaming ρ) (hM : Ne x (sub M ρ)) : ∃ y, Ne y M :=
  (antirenaming_nf_ne_aux M).2 hρ hM

/-- Equivalence of `Nf` before and after applying a variable renaming. -/
theorem nf_sub_iff_of_isRenaming {M : Term 𝒞 𝒱} {ρ : Sub 𝒞 𝒱} (hρ : IsRenaming ρ) :
    Nf (sub M ρ) ↔ Nf M :=
  ⟨nf_of_nf_sub_isRenaming hρ, nf_sub_of_isRenaming hρ⟩

/-- Unary variable renaming preserves `Nf`. -/
theorem nf_unarySub_var {M : Term 𝒞 𝒱} (x y : 𝒱) (hM : Nf M) :
    Nf (unarySub M x (.var y)) := by
  rw [unarySub_def]
  exact nf_sub_of_isRenaming isRenaming_updateSub_idSub hM

/-- Antirenaming of `Nf` along a unary variable substitution `unarySub M x (.var y)`. -/
theorem nf_of_nf_unarySub_var {M : Term 𝒞 𝒱} {x y : 𝒱} (hM : Nf (unarySub M x (.var y))) :
    Nf M := by
  rw [unarySub_def] at hM
  exact nf_of_nf_sub_isRenaming isRenaming_updateSub_idSub hM

/-- Equivalence of `Nf` under unary variable renaming `unarySub M x (.var y)`. -/
theorem nf_unarySub_var_iff {M : Term 𝒞 𝒱} (x y : 𝒱) :
    Nf (unarySub M x (.var y)) ↔ Nf M :=
  ⟨nf_of_nf_unarySub_var, nf_unarySub_var x y⟩

/-- Invariance of operational normality `IsNormal` under $\alpha$-conversion. -/
theorem isNormal_iff_of_alphaConv {M N : Term 𝒞 𝒱} (hα : AlphaConv M N) :
    IsNormal M ↔ IsNormal N := by
  rw [← isNormal_sub_iff_of_isRenaming (M := M) isRenaming_idSub,
    ← isNormal_sub_iff_of_isRenaming (M := N) isRenaming_idSub,
    sub_eq_of_alphaConv hα idSub]

/-- Invariance of inductive normality `Nf` under $\alpha$-conversion. -/
theorem nf_iff_of_alphaConv {M N : Term 𝒞 𝒱} (hα : AlphaConv M N) : Nf M ↔ Nf N := by
  rw [← nf_sub_iff_of_isRenaming (M := M) isRenaming_idSub,
    ← nf_sub_iff_of_isRenaming (M := N) isRenaming_idSub,
    sub_eq_of_alphaConv hα idSub]

/-- Invariance of inductive neutrality `Ne x` under $\alpha$-conversion, preserving the head
variable `x`. -/
theorem ne_iff_of_alphaConv {x : 𝒱} {M N : Term 𝒞 𝒱} (hα : AlphaConv M N) :
    Ne x M ↔ Ne x N := by
  have hid : ∀ {T : Term 𝒞 𝒱}, Ne x (sub T idSub) ↔ Ne x T := fun {T} ↦
    ⟨fun h ↦ by
      obtain ⟨y, hy⟩ := exists_ne_of_ne_sub_isRenaming isRenaming_idSub h
      have hy_sub := ne_sub_of_isRenaming_eq_var isRenaming_idSub (idSub_apply y) hy
      exact ne_head_unique hy_sub h ▸ hy,
     ne_sub_of_isRenaming_eq_var isRenaming_idSub (idSub_apply x)⟩
  rw [← hid (T := M), ← hid (T := N), sub_eq_of_alphaConv hα idSub]

end Renamings

/-! ### Completeness of `Nf` and `Ne` on Well-Typed Terms -/

section Completeness

variable {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}

private theorem completeness_nf_ne_aux {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱} (hT : HasType P Γ M A) :
    (IsNormal M → Nf M) ∧ (IsNeutral M → ∃ x, Ne x M) :=
  @HasType.rec 𝒮 𝒱 _ P
    (fun _ _ ↦ True)
    (fun _ M _ _ ↦ (IsNormal M → Nf M) ∧ (IsNeutral M → ∃ x, Ne x M))
    trivial
    (fun _ _ _ _ _ ↦ trivial)
    (fun _ _ _ ↦ ⟨fun _ ↦ .sort _, fun hne ↦ absurd hne (not_isNeutral_const _)⟩)
    (fun _ _ _ ↦ ⟨fun _ ↦ .neu (.var _), fun _ ↦ ⟨_, .var _⟩⟩)
    (fun _ _ _ _ ihA ihB ↦
      ⟨fun hnf ↦
        let ⟨hnfA, hnfB⟩ := isNormal_pi_inversion hnf
        .pi (ihA.1 hnfA) (nf_of_nf_unarySub_var (ihB.1 (isNormal_unarySub_var _ _ hnfB))),
       fun hne ↦ absurd hne (not_isNeutral_pi _ _ _)⟩)
    (fun _ _ _ _ _ _ ihA ihM _ ↦
      ⟨fun hnf ↦
        let ⟨hnfA, hnfM⟩ := isNormal_lam_inversion hnf
        .lam (ihA.1 hnfA) (nf_of_nf_unarySub_var (ihM.1 (isNormal_unarySub_var _ _ hnfM))),
       fun hne ↦ absurd hne (not_isNeutral_lam _ _ _)⟩)
    (fun hM₁ _ ihM₁ ihM₂ ↦
      ⟨fun hnf ↦ by
        obtain ⟨hnf₁, hnf₂⟩ := isNormal_app_inversion hnf
        have hNf₁ := ihM₁.1 hnf₁
        have hNf₂ := ihM₂.1 hnf₂
        cases hNf₁ with
        | sort _ =>
          obtain ⟨_, _, _, hconv⟩ := hasType_const_inversion hM₁
          exact absurd hconv not_betaConv_pi_const
        | lam _ _ =>
          exact False.elim (not_isNormal_app_lam _ _ _ _ hnf)
        | pi _ _ =>
          obtain ⟨_, _, _, _, _, _, _, _, hconv⟩ := hasType_pi_inversion hM₁
          exact absurd hconv not_betaConv_pi_const
        | neu hNe₁ =>
          exact .neu (.app hNe₁ hNf₂),
       fun hne ↦ by
        obtain ⟨hne₁, hnf₂⟩ := isNeutral_app.mp hne
        obtain ⟨x, hNe₁⟩ := ihM₁.2 hne₁
        exact ⟨x, .app hNe₁ (ihM₂.1 hnf₂)⟩⟩)
    (fun _ _ _ ihM _ ↦ ihM)
    Γ M A hT

/-- Completeness of `Nf`: every well-typed PTS $\lambda$-term in operational normal form satisfies
the inductive normal-form predicate `Nf`. -/
theorem nf_of_hasType_of_isNormal {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱}
    (hT : HasType P Γ M A) (hnf : IsNormal M) : Nf M :=
  (completeness_nf_ne_aux hT).1 hnf

/-- Completeness of `Ne`: every well-typed PTS $\lambda$-term in operational neutral form satisfies
the inductive neutral-form predicate `Ne x` for some head variable `x`. -/
theorem exists_ne_of_hasType_of_isNeutral {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱}
    (hT : HasType P Γ M A) (hne : IsNeutral M) : ∃ x, Ne x M :=
  (completeness_nf_ne_aux hT).2 hne

/-- Equivalence between inductive and operational normal forms on well-typed PTS terms. -/
theorem nf_iff_isNormal_of_hasType {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱} (hT : HasType P Γ M A) :
    Nf M ↔ IsNormal M :=
  ⟨isNormal_of_nf, nf_of_hasType_of_isNormal hT⟩

/-- Equivalence between inductive and operational neutral forms on well-typed PTS terms. -/
theorem exists_ne_iff_isNeutral_of_hasType {Γ : Ctx 𝒮 𝒱} {M A : Term 𝒮 𝒱}
    (hT : HasType P Γ M A) : (∃ x, Ne x M) ↔ IsNeutral M :=
  ⟨fun ⟨_, h⟩ ↦ isNeutral_of_ne h, exists_ne_of_hasType_of_isNeutral hT⟩

end Completeness

/-! ### Concrete $\lambda$-Cube Normal and Neutral Form Benchmarks -/

/-- The impredicative falsehood type $\Pi[x : *] x$ is in both inductive and operational normal
form. -/
theorem nf_and_isNormal_falsehood {𝒱 : Type*} [Denumerable 𝒱] (x : 𝒱) :
    Nf (.pi x (.const .star) (.var x) : Term CubeSort 𝒱) ∧
      IsNormal (.pi x (.const .star) (.var x) : Term CubeSort 𝒱) := by
  have hNf : Nf (.pi x (.const .star) (.var x) : Term CubeSort 𝒱) :=
    .pi (.sort CubeSort.star) (nf_var x)
  exact ⟨hNf, isNormal_of_nf hNf⟩

/-- The System $F$ polymorphic identity $\lambda[0 : *]\, \lambda[1 : 0]\, 1$ is in operational
normal form and satisfies `Nf` via well-typed completeness. -/
theorem nf_systemFPTS_polyId_nat :
    Nf (.lam 0 (.const .star) (.lam 1 (.var 0) (.var 1)) : Term CubeSort ℕ) :=
  nf_of_hasType_of_isNormal hasType_systemFPTS_polyId_nat (by simp)

/-- In System $F$ (`systemFPTS`), applying a polymorphic variable $0 : \Pi[1 : *]\, 1$ to a type
variable $2 : *$ yields a well-typed operational neutral form whose completeness witness has head
variable `0`. -/
theorem ne_systemFPTS_polyVar_app_nat :
    HasType systemFPTS [(0, .pi 1 (.const .star) (.var 1)), (2, .const .star)]
      (.app (.var 0) (.var 2) : Term CubeSort ℕ) (.var 2) ∧
    Ne 0 (.app (.var 0) (.var 2) : Term CubeSort ℕ) := by
  have h_star : HasType systemFPTS ([] : Ctx CubeSort ℕ) (.const .star) (.const .box) :=
    .sort .nil ⟨rfl, rfl⟩
  have h_ctx2 : ValidCtx systemFPTS [(2, Term.const CubeSort.star)] :=
    .cons .nil h_star (by simp)
  have h_falsehood_wk : HasType systemFPTS [(2, Term.const CubeSort.star)]
      (.pi 1 (.const .star) (.var 1)) (.const .star) :=
    hasType_weakening (hasType_systemFPTS_falsehood 1) (by simp) h_star
  have h_ctx0 : ValidCtx systemFPTS [(0, .pi 1 (.const .star) (.var 1)), (2, .const .star)] :=
    .cons h_ctx2 h_falsehood_wk (by simp)
  have h_v0 : HasType systemFPTS [(0, .pi 1 (.const .star) (.var 1)), (2, .const .star)]
      (.var 0) (.pi 1 (.const .star) (.var 1)) :=
    .var h_ctx0 List.mem_cons_self
  have h_v2 : HasType systemFPTS [(0, .pi 1 (.const .star) (.var 1)), (2, .const .star)]
      (.var 2) (.const .star) :=
    .var h_ctx0 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h_app : HasType systemFPTS [(0, .pi 1 (.const .star) (.var 1)), (2, .const .star)]
      (.app (.var 0) (.var 2)) (.var 2) := by
    simpa using HasType.app h_v0 h_v2
  obtain ⟨x, hx⟩ := exists_ne_of_hasType_of_isNeutral h_app (by simp)
  have hx0 : x = 0 := ne_var_iff.mp (ne_app_iff.mp hx).1
  exact ⟨h_app, hx0 ▸ hx⟩

end Papers.arxiv_2607_20188
