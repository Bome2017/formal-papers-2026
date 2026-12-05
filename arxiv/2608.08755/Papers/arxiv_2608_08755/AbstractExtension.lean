module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litan Kumar Das, "A Lindström Theorem for
   Fitting's Modal Logic over a Finite Heyting Algebra", arXiv:2608.08755,
   https://arxiv.org/abs/2608.08755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08755.BaseLogic

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Basic

/-!
# Abstract Extensions, Exact-Value Recovery, and the Hennessy–Milner Property

This module formalizes Section 3 (`sec:abstract`) and the saturation note (`main.tex:1170-1176`)
of Litan Kumar Das, *"A Lindström Theorem for Fitting's Modal Logic over a Finite Heyting
Algebra"* (`arXiv:2608.08755`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_08755.AbstractExtension`: an abstract extension `L_ext` of `FML_L`
  satisfying conditions (i)–(vi) of Definition 1 (`main.tex:624-670`).
* `Papers.arxiv_2608_08755.fmlExtension`: the base logic `FML_L` packaged as an
  `AbstractExtension`.
* `Papers.arxiv_2608_08755.OneEquiv`, `OneExpressiveLe`, `OneExpressiveEquiv`: `1`-equivalence
  and `1`-expressive power comparison (`≤₁`, `≡₁`).
* `Papers.arxiv_2608_08755.AbstractExtension.IsSuccessorType`,
  `AbstractExtension.IsSaturated`: successor types and saturation
  (Definition 2, `main.tex:739-766`).

## Main results

* `Papers.arxiv_2608_08755.exact_value_recovery` (`lem:recovery`): equality of `1`-theories
  iff agreement on exact truth values of all formulas.
* `Papers.arxiv_2608_08755.isSuccessorType_iff_diamond1_bigAnd` (`main.tex:767-771`):
  characterization of successor types via `◊₁ (⋀ Γ₀)`.
* `Papers.arxiv_2608_08755.AbstractExtension.IsSaturated.toFML` (`main.tex:1170-1176`): every
  `L_ext`-saturated model is `FML_L`-saturated.
* `Papers.arxiv_2608_08755.hennessy_milner_property` (`prop:hm`): `FML_L`-saturated models
  agreeing on all `FML_L`-formulas are bisimilar.
-/

public section

namespace Papers.arxiv_2608_08755

universe u

/-! ### Definition 1: Abstract extensions of `FML_L` -/

/-- **Definition 1 (`main.tex:624-670`)**: An abstract extension `L_ext` of `FML_L` over a fixed
finite Heyting algebra `L`, satisfying conditions (i)–(vi). -/
structure AbstractExtension (L : Type u) [HeytingAlgebra L] [Finite L] : Type (u + 1) where
  /-- The type of `L_ext`-formulas over each propositional signature `τ`. -/
  Form : Type u → Type u
  /-- (i) Signature expansion along an injection `ι : τ ↪ τ'`. -/
  map : ∀ {τ τ' : Type u}, (τ ↪ τ') → Form τ → Form τ'
  /-- (ii) Finite occurrence signature: every `φ ∈ Form τ` comes from a finite `s ⊆ τ`. -/
  finite_occurrence : ∀ {τ : Type u} (φ : Form τ),
    ∃ (s : Finset τ) (φ₀ : Form { p : τ // p ∈ s }),
      map (Function.Embedding.subtype (· ∈ s)) φ₀ = φ
  /-- (iii) Inclusion of base `FML_L(τ)` formulas. -/
  ofFML : ∀ {τ : Type u}, Formula L τ → Form τ
  /-- (iii) Falsum constant `0`. -/
  bot : ∀ {τ : Type u}, Form τ
  /-- (iii) Verum constant `1`. -/
  top : ∀ {τ : Type u}, Form τ
  /-- (iii) Closure under conjunction `∧`. -/
  and : ∀ {τ : Type u}, Form τ → Form τ → Form τ
  /-- (iii) Closure under disjunction `∨`. -/
  or : ∀ {τ : Type u}, Form τ → Form τ → Form τ
  /-- (iii) Closure under Heyting implication `→`. -/
  imp : ∀ {τ : Type u}, Form τ → Form τ → Form τ
  /-- (iii) Closure under exact truth tests `T_ℓ` (`ℓ ∈ L`). -/
  test : ∀ {τ : Type u}, L → Form τ → Form τ
  /-- (iii) Closure under necessity `□`. -/
  box : ∀ {τ : Type u}, Form τ → Form τ
  /-- (iv) Semantic evaluation `⟦φ⟧_M(x) ∈ L` at every pointed `τ`-model `(M, x)`. -/
  eval : ∀ {τ : Type u} (M : KripkeModel.{u, u, u} L τ), Form τ → M.W → L
  /-- (iv) `FML_L` formulas retain their standard semantics. -/
  eval_ofFML : ∀ {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (φ : Formula L τ) (x : M.W),
    eval M (ofFML φ) x = φ.eval M x
  /-- (iv) Semantics of `0`. -/
  eval_bot : ∀ {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (x : M.W),
    eval M bot x = ⊥
  /-- (iv) Semantics of `1`. -/
  eval_top : ∀ {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (x : M.W),
    eval M top x = ⊤
  /-- (iv) Semantics of `∧`. -/
  eval_and : ∀ {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (φ ψ : Form τ) (x : M.W),
    eval M (and φ ψ) x = eval M φ x ⊓ eval M ψ x
  /-- (iv) Semantics of `∨`. -/
  eval_or : ∀ {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (φ ψ : Form τ) (x : M.W),
    eval M (or φ ψ) x = eval M φ x ⊔ eval M ψ x
  /-- (iv) Semantics of `→`. -/
  eval_imp : ∀ {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (φ ψ : Form τ) (x : M.W),
    eval M (imp φ ψ) x = eval M φ x ⇨ eval M ψ x
  /-- (iv) Semantics of exact truth tests `T_ℓ`. -/
  eval_test : ∀ {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (ℓ : L) (φ : Form τ) (x : M.W),
    eval M (test ℓ φ) x = exactTest ℓ (eval M φ x)
  /-- (iv) Semantics of necessity `□`. -/
  eval_box : ∀ {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (φ : Form τ) (x : M.W),
    eval M (box φ) x = boxVal M (eval M φ) x
  /-- (v) Invariance under isomorphisms of pointed models. -/
  eval_iso : ∀ {τ : Type u} {M K : KripkeModel.{u, u, u} L τ} (e : KripkeIso M K)
    (φ : Form τ) (x : M.W), eval M φ x = eval K φ (e x)
  /-- (vi) Invariance under expansion and reduct of signatures. -/
  eval_map : ∀ {τ τ' : Type u} (ι : τ ↪ τ') (M' : KripkeModel.{u, u, u} L τ')
    (φ : Form τ) (x : M'.W), eval M' (map ι φ) x = eval (M'.reduct ι) φ x

namespace AbstractExtension

section BasicAPI

variable {L : Type u} [HeytingAlgebra L] [Finite L] (L_ext : AbstractExtension.{u} L)

/-- Designated satisfaction `M, x ⊨_{L_ext} φ`, meaning `⟦φ⟧_M(x) = 1`. -/
def Models {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (φ : L_ext.Form τ) (x : M.W) : Prop :=
  L_ext.eval M φ x = ⊤

/-- Characterization of `L_ext.Models`. -/
theorem models_iff {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (φ : L_ext.Form τ) (x : M.W) :
    L_ext.Models M φ x ↔ L_ext.eval M φ x = ⊤ := by
  rfl

/-- Set satisfaction `M, x ⊨_{L_ext} Γ`. -/
def ModelsSet {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (Γ : Set (L_ext.Form τ)) (x : M.W) : Prop :=
  ∀ γ ∈ Γ, L_ext.Models M γ x

/-- Characterization of `L_ext.ModelsSet`. -/
theorem modelsSet_iff {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (Γ : Set (L_ext.Form τ)) (x : M.W) :
    L_ext.ModelsSet M Γ x ↔ ∀ γ ∈ Γ, L_ext.Models M γ x := by
  rfl

/-- The `1`-theory `Th_{L_ext}(M, x) = { φ ∈ L_ext(τ) | M, x ⊨_{L_ext} φ }`. -/
def theory {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (x : M.W) : Set (L_ext.Form τ) :=
  { φ | L_ext.Models M φ x }

/-- Membership in `L_ext.theory M x`. -/
theorem mem_theory_iff {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (x : M.W)
    (φ : L_ext.Form τ) : φ ∈ L_ext.theory M x ↔ L_ext.Models M φ x := by
  rfl

/-- An `L_ext`-elementary Kripke-model embedding `f : M → K`. -/
def IsElementaryEmbedding {τ : Type u} {M K : KripkeModel.{u, u, u} L τ}
    (f : KripkeEmbedding M K) : Prop :=
  ∀ x : M.W, L_ext.theory M x = L_ext.theory K (f x)

/-- Characterization of `L_ext.IsElementaryEmbedding`. -/
theorem isElementaryEmbedding_iff {τ : Type u} {M K : KripkeModel.{u, u, u} L τ}
    (f : KripkeEmbedding M K) :
    L_ext.IsElementaryEmbedding f ↔ ∀ x : M.W, L_ext.theory M x = L_ext.theory K (f x) := by
  rfl

/-- An induced submodel `M.submodel S hS` is `L_ext`-elementary in `M` (`M|_S ≼_{L_ext} M`). -/
def IsElementarySubmodel {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (S : Set M.W) (hS : S.Nonempty) : Prop :=
  L_ext.IsElementaryEmbedding (KripkeEmbedding.ofSubmodel M S hS)

/-- Characterization of `L_ext.IsElementarySubmodel`. -/
theorem isElementarySubmodel_iff {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (S : Set M.W) (hS : S.Nonempty) :
    L_ext.IsElementarySubmodel M S hS ↔
      L_ext.IsElementaryEmbedding (KripkeEmbedding.ofSubmodel M S hS) := by
  rfl

/-- Nested submodel `L_ext`-elementarity `M|_S ≼_{L_ext} M|_T` for `S ⊆ T`. -/
def IsElementaryInclusion {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    {S T : Set M.W} (hST : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) : Prop :=
  L_ext.IsElementaryEmbedding (KripkeEmbedding.ofSubmodelInclusion M hST hS hT)

/-- Characterization of `L_ext.IsElementaryInclusion`. -/
theorem isElementaryInclusion_iff {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    {S T : Set M.W} (hST : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) :
    L_ext.IsElementaryInclusion M hST hS hT ↔
      L_ext.IsElementaryEmbedding (KripkeEmbedding.ofSubmodelInclusion M hST hS hT) := by
  rfl

/-- Compactness of an abstract extension `L_ext`: every finitely satisfiable set of formulas is
satisfiable at value `1`. -/
def IsCompact : Prop :=
  ∀ {τ : Type u} (Γ : Set (L_ext.Form τ)),
    (∀ Γ₀ : Finset (L_ext.Form τ), (Γ₀ : Set (L_ext.Form τ)) ⊆ Γ →
      ∃ (M : KripkeModel.{u, u, u} L τ) (x : M.W),
        L_ext.ModelsSet M (Γ₀ : Set (L_ext.Form τ)) x) →
    ∃ (M : KripkeModel.{u, u, u} L τ) (x : M.W), L_ext.ModelsSet M Γ x

/-- Apply compactness of `L_ext` to a finitely satisfiable set of formulas `Γ`. -/
theorem IsCompact.satisfiable {L_ext : AbstractExtension.{u} L} (hComp : L_ext.IsCompact)
    {τ : Type u} (Γ : Set (L_ext.Form τ))
    (hfin : ∀ Γ₀ : Finset (L_ext.Form τ), (Γ₀ : Set (L_ext.Form τ)) ⊆ Γ →
      ∃ (M : KripkeModel.{u, u, u} L τ) (x : M.W),
        L_ext.ModelsSet M (Γ₀ : Set (L_ext.Form τ)) x) :
    ∃ (M : KripkeModel.{u, u, u} L τ) (x : M.W), L_ext.ModelsSet M Γ x :=
  hComp Γ hfin

/-- The Tarski Union Property for an abstract extension `L_ext`: if `M` is the union of a
countable increasing `L_ext`-elementary chain of submodels, then each stage is an
`L_ext`-elementary submodel of `M`. -/
def HasTarskiUnionProperty : Prop :=
  ∀ {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (W : ℕ → Set M.W) (hmono : Monotone W)
    (hne : ∀ n, (W n).Nonempty),
    (⋃ n, W n = Set.univ) →
    (∀ n, L_ext.IsElementaryInclusion M (hmono (Nat.le_succ n)) (hne n) (hne (n + 1))) →
    ∀ n, L_ext.IsElementarySubmodel M (W n) (hne n)

/-- Apply the Tarski Union Property to a covering monotone chain of elementary submodels. -/
theorem HasTarskiUnionProperty.elementarySubmodel {L_ext : AbstractExtension.{u} L}
    (hTUP : L_ext.HasTarskiUnionProperty) {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (W : ℕ → Set M.W) (hmono : Monotone W) (hne : ∀ n, (W n).Nonempty)
    (hcover : ⋃ n, W n = Set.univ)
    (helem : ∀ n, L_ext.IsElementaryInclusion M (hmono (Nat.le_succ n)) (hne n) (hne (n + 1))) :
    ∀ n, L_ext.IsElementarySubmodel M (W n) (hne n) :=
  hTUP M W hmono hne hcover helem

/-- Strong invariance of `L_ext` under bisimulation: bisimilar pointed models assign identical
exact truth values to every `L_ext`-formula. -/
def IsStronglyBisimInvariant : Prop :=
  ∀ {τ : Type u} {M K : KripkeModel.{u, u, u} L τ} {x : M.W} {y : K.W},
    Bisimilar M x K y → ∀ φ : L_ext.Form τ, L_ext.eval M φ x = L_ext.eval K φ y

/-- Apply strong bisimulation invariance of `L_ext` to a bisimilar pair of pointed models. -/
theorem IsStronglyBisimInvariant.eval_eq {L_ext : AbstractExtension.{u} L}
    (hBisim : L_ext.IsStronglyBisimInvariant) {τ : Type u}
    {M K : KripkeModel.{u, u, u} L τ} {x : M.W} {y : K.W}
    (h : Bisimilar M x K y) (φ : L_ext.Form τ) :
    L_ext.eval M φ x = L_ext.eval K φ y :=
  hBisim h φ

/-! ### Derived connectives on an abstract extension `L_ext` -/

/-- The Boolean designation test `D φ := T_1 φ` in `L_ext`. -/
def boolD {τ : Type u} (φ : L_ext.Form τ) : L_ext.Form τ :=
  L_ext.test ⊤ φ

/-- The Boolean non-designation test `N φ := T_0 (T_1 φ)` in `L_ext`. -/
def boolN {τ : Type u} (φ : L_ext.Form τ) : L_ext.Form τ :=
  L_ext.test ⊥ (L_ext.test ⊤ φ)

/-- The derived existential modality `◊₁ φ := T_0 (□ N φ)` in `L_ext`. -/
def diamond1 {τ : Type u} (φ : L_ext.Form τ) : L_ext.Form τ :=
  L_ext.test ⊥ (L_ext.box (L_ext.boolN φ))

/-- Iterated necessity `□^n φ`. -/
def boxIter {τ : Type u} : ℕ → L_ext.Form τ → L_ext.Form τ
  | 0, φ => φ
  | n + 1, φ => L_ext.box (boxIter n φ)

/-- Iterated derived existential modality `◊₁^n φ`. -/
def diamond1Iter {τ : Type u} : ℕ → L_ext.Form τ → L_ext.Form τ
  | 0, φ => φ
  | n + 1, φ => L_ext.diamond1 (diamond1Iter n φ)

/-- Finite conjunction `⋀ l` of a list of `L_ext`-formulas, with empty conjunction `1`. -/
def bigAnd {τ : Type u} : List (L_ext.Form τ) → L_ext.Form τ
  | [] => L_ext.top
  | φ :: l => L_ext.and φ (bigAnd l)

@[simp]
theorem boxIter_zero {τ : Type u} (φ : L_ext.Form τ) : L_ext.boxIter 0 φ = φ := by
  rfl

@[simp]
theorem boxIter_succ {τ : Type u} (n : ℕ) (φ : L_ext.Form τ) :
    L_ext.boxIter (n + 1) φ = L_ext.box (L_ext.boxIter n φ) := by
  rfl

@[simp]
theorem diamond1Iter_zero {τ : Type u} (φ : L_ext.Form τ) : L_ext.diamond1Iter 0 φ = φ := by
  rfl

@[simp]
theorem diamond1Iter_succ {τ : Type u} (n : ℕ) (φ : L_ext.Form τ) :
    L_ext.diamond1Iter (n + 1) φ = L_ext.diamond1 (L_ext.diamond1Iter n φ) := by
  rfl

/-- Evaluation of `L_ext.boolD` (`lem:boolean` for `L_ext`). -/
theorem eval_boolD {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (φ : L_ext.Form τ) (x : M.W)
    [Decidable (L_ext.eval M φ x = ⊤)] :
    L_ext.eval M (L_ext.boolD φ) x = if L_ext.eval M φ x = ⊤ then ⊤ else ⊥ := by
  simp only [boolD, L_ext.eval_test, exactTest_eq_ite]

/-- Evaluation of `L_ext.boolN` (`lem:boolean` for `L_ext`). -/
theorem eval_boolN {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (φ : L_ext.Form τ) (x : M.W)
    [Decidable (L_ext.eval M φ x = ⊤)] :
    L_ext.eval M (L_ext.boolN φ) x = if L_ext.eval M φ x = ⊤ then ⊥ else ⊤ := by
  simp only [boolN, L_ext.eval_test]
  by_cases h : L_ext.eval M φ x = ⊤
  · simp only [h, exactTest_self, ↓reduceIte]
    by_cases hbt : (⊤ : L) = ⊥
    · rw [hbt, exactTest_self, hbt]
    · exact exactTest_of_ne hbt
  · simp only [h, ↓reduceIte]
    rw [exactTest_of_ne h, exactTest_self]

/-- `L_ext.boolD φ` is `{0, 1}`-valued. -/
theorem eval_boolD_eq_bot_or_top {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (φ : L_ext.Form τ) (x : M.W) :
    L_ext.eval M (L_ext.boolD φ) x = ⊥ ∨ L_ext.eval M (L_ext.boolD φ) x = ⊤ := by
  rw [boolD, L_ext.eval_test]
  exact exactTest_eq_bot_or_top ⊤ (L_ext.eval M φ x)

/-- `L_ext.boolN φ` is `{0, 1}`-valued. -/
theorem eval_boolN_eq_bot_or_top {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (φ : L_ext.Form τ) (x : M.W) :
    L_ext.eval M (L_ext.boolN φ) x = ⊥ ∨ L_ext.eval M (L_ext.boolN φ) x = ⊤ := by
  rw [boolN, L_ext.eval_test, L_ext.eval_test]
  exact exactTest_eq_bot_or_top ⊥ (exactTest ⊤ (L_ext.eval M φ x))

/-- Satisfaction of `L_ext.boolD φ` agrees with satisfaction of `φ`. -/
theorem models_boolD_iff [Nontrivial L] {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (φ : L_ext.Form τ) (x : M.W) :
    L_ext.Models M (L_ext.boolD φ) x ↔ L_ext.Models M φ x := by
  simp only [models_iff, boolD, L_ext.eval_test, exactTest_eq_top_iff]

/-- Satisfaction of `L_ext.boolN φ` is the negation of satisfaction of `φ`. -/
theorem models_boolN_iff [Nontrivial L] {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (φ : L_ext.Form τ) (x : M.W) :
    L_ext.Models M (L_ext.boolN φ) x ↔ ¬ L_ext.Models M φ x := by
  classical
  simp only [models_iff, eval_boolN]
  by_cases h : L_ext.eval M φ x = ⊤
  · simp [h, bot_ne_top]
  · simp [h]

/-- **Lemma 2 for abstract extensions (`main.tex:695-698`)**: `M, x ⊨ ◊₁ φ` iff some `R`-successor
of `x` satisfies `φ`. -/
theorem models_diamond1_iff [Nontrivial L] {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (φ : L_ext.Form τ) (x : M.W) :
    L_ext.Models M (L_ext.diamond1 φ) x ↔ ∃ y : M.W, M.R x y ∧ L_ext.Models M φ y := by
  classical
  simp only [models_iff, diamond1, L_ext.eval_test, L_ext.eval_box, exactTest_eq_top_iff]
  have hbool : ∀ y : M.W,
      L_ext.eval M (L_ext.boolN φ) y = ⊥ ∨ L_ext.eval M (L_ext.boolN φ) y = ⊤ :=
    fun y ↦ L_ext.eval_boolN_eq_bot_or_top M φ y
  rw [boxVal_eq_bot_iff_of_bool hbool]
  constructor
  · rintro ⟨y, hxy, hy⟩
    refine ⟨y, hxy, ?_⟩
    rw [eval_boolN] at hy
    by_contra hne
    simp [hne, top_ne_bot] at hy
  · rintro ⟨y, hxy, hy⟩
    exact ⟨y, hxy, by simp [eval_boolN, hy]⟩

/-- Satisfaction of a finite conjunction `bigAnd l`. -/
theorem models_bigAnd_iff {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (l : List (L_ext.Form τ)) (x : M.W) :
    L_ext.Models M (L_ext.bigAnd l) x ↔ ∀ φ ∈ l, L_ext.Models M φ x := by
  induction l with
  | nil =>
    simp [models_iff, bigAnd, L_ext.eval_top]
  | cons a t ih =>
    simp only [models_iff, bigAnd, L_ext.eval_and, inf_eq_top_iff, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr Iff.rfl ih

/-! ### Definition 2: Successor types and saturation -/

/-- **Definition 2 (`main.tex:739-766`)**: A set `Γ ⊆ L_ext(τ)` is an `L_ext`-successor type at
`(M, x)` if every finite subset `Γ₀ ⊆ Γ` is jointly satisfied at value `1` by some `R`-successor
of `x`. -/
def IsSuccessorType {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (x : M.W)
    (Γ : Set (L_ext.Form τ)) : Prop :=
  ∀ Γ₀ : Finset (L_ext.Form τ), (Γ₀ : Set (L_ext.Form τ)) ⊆ Γ →
    ∃ y : M.W, M.R x y ∧ L_ext.ModelsSet M (Γ₀ : Set (L_ext.Form τ)) y

/-- Characterization of `L_ext.IsSuccessorType`. -/
theorem isSuccessorType_iff {τ : Type u} (M : KripkeModel.{u, u, u} L τ) (x : M.W)
    (Γ : Set (L_ext.Form τ)) :
    L_ext.IsSuccessorType M x Γ ↔
      ∀ Γ₀ : Finset (L_ext.Form τ), (Γ₀ : Set (L_ext.Form τ)) ⊆ Γ →
        ∃ y : M.W, M.R x y ∧ L_ext.ModelsSet M (Γ₀ : Set (L_ext.Form τ)) y := by
  rfl

/-- **Definition 2 (`main.tex:739-766`)**: A model `M` is `L_ext`-saturated if every
`L_ext`-successor type at every state `x ∈ M.W` is realized by some `R`-successor of `x`. -/
def IsSaturated {τ : Type u} (M : KripkeModel.{u, u, u} L τ) : Prop :=
  ∀ (x : M.W) (Γ : Set (L_ext.Form τ)),
    L_ext.IsSuccessorType M x Γ → ∃ y : M.W, M.R x y ∧ L_ext.ModelsSet M Γ y

/-- Characterization of `L_ext.IsSaturated`. -/
theorem isSaturated_iff {τ : Type u} (M : KripkeModel.{u, u, u} L τ) :
    L_ext.IsSaturated M ↔
      ∀ (x : M.W) (Γ : Set (L_ext.Form τ)),
        L_ext.IsSuccessorType M x Γ → ∃ y : M.W, M.R x y ∧ L_ext.ModelsSet M Γ y := by
  rfl

end BasicAPI

end AbstractExtension

/-! ### `1`-Equivalence and `1`-expressive power (`main.tex:699-705`) -/

section ExpressivePower

variable {L : Type u} [HeytingAlgebra L] [Finite L]

/-- Two formulas `φ ∈ L₁(τ)` and `ψ ∈ L₂(τ)` are `1`-equivalent (`φ ≡₁ ψ`) if they have value `1`
at exactly the same pointed `τ`-models. -/
def OneEquiv (L₁ L₂ : AbstractExtension.{u} L) {τ : Type u}
    (φ : L₁.Form τ) (ψ : L₂.Form τ) : Prop :=
  ∀ (M : KripkeModel.{u, u, u} L τ) (x : M.W), L₁.Models M φ x ↔ L₂.Models M ψ x

/-- Characterization of `OneEquiv`. -/
theorem oneEquiv_iff (L₁ L₂ : AbstractExtension.{u} L) {τ : Type u}
    (φ : L₁.Form τ) (ψ : L₂.Form τ) :
    OneEquiv L₁ L₂ φ ψ ↔
      ∀ (M : KripkeModel.{u, u, u} L τ) (x : M.W), L₁.Models M φ x ↔ L₂.Models M ψ x := by
  rfl

/-- `1`-expressive inclusion `L₁ ≤₁ L₂`: every `L₁(τ)`-formula is `1`-equivalent to some
`L₂(τ)`-formula. -/
def OneExpressiveLe (L₁ L₂ : AbstractExtension.{u} L) : Prop :=
  ∀ {τ : Type u} (φ : L₁.Form τ), ∃ ψ : L₂.Form τ, OneEquiv L₁ L₂ φ ψ

/-- Characterization of `OneExpressiveLe`. -/
theorem oneExpressiveLe_iff (L₁ L₂ : AbstractExtension.{u} L) :
    OneExpressiveLe L₁ L₂ ↔
      ∀ {τ : Type u} (φ : L₁.Form τ), ∃ ψ : L₂.Form τ, OneEquiv L₁ L₂ φ ψ := by
  rfl

/-- `1`-expressive equivalence `L₁ ≡₁ L₂`. -/
def OneExpressiveEquiv (L₁ L₂ : AbstractExtension.{u} L) : Prop :=
  OneExpressiveLe L₁ L₂ ∧ OneExpressiveLe L₂ L₁

/-- Characterization of `OneExpressiveEquiv`. -/
theorem oneExpressiveEquiv_iff (L₁ L₂ : AbstractExtension.{u} L) :
    OneExpressiveEquiv L₁ L₂ ↔ OneExpressiveLe L₁ L₂ ∧ OneExpressiveLe L₂ L₁ := by
  rfl

end ExpressivePower

/-! ### Lemma 3: Exact-value recovery (`lem:recovery`, `main.tex:718-735`) -/

section ExactValueRecovery

variable {L : Type u} [HeytingAlgebra L] [Finite L]

/-- **Lemma 3 (`lem:recovery`, `main.tex:718-735`)**: Exact-value recovery. Two pointed models
have the same `L_ext` `1`-theory iff they assign identical exact truth values to every
`L_ext(τ)`-formula. -/
theorem exact_value_recovery
    (L_ext : AbstractExtension.{u} L) {τ : Type u}
    (M K : KripkeModel.{u, u, u} L τ) (x : M.W) (y : K.W) :
    L_ext.theory M x = L_ext.theory K y ↔
      ∀ φ : L_ext.Form τ, L_ext.eval M φ x = L_ext.eval K φ y := by
  constructor
  · intro hth φ
    by_cases hL : Nontrivial L
    · have hmem : L_ext.test (L_ext.eval M φ x) φ ∈ L_ext.theory M x := by
        rw [AbstractExtension.mem_theory_iff, AbstractExtension.models_iff, L_ext.eval_test,
          exactTest_self]
      rw [hth, AbstractExtension.mem_theory_iff, AbstractExtension.models_iff, L_ext.eval_test,
        exactTest_eq_top_iff] at hmem
      exact hmem.symm
    · have _ : Subsingleton L := not_nontrivial_iff_subsingleton.mp hL
      exact Subsingleton.elim _ _
  · intro heval
    ext φ
    simp only [AbstractExtension.mem_theory_iff, AbstractExtension.models_iff, heval φ]

end ExactValueRecovery

/-! ### The base logic `FML_L` as an abstract extension -/

section BaseExtension

variable (L : Type u) [HeytingAlgebra L] [Finite L]

/-- Maruyama's version of Fitting's modal logic `FML_L` packaged as an `AbstractExtension L`. -/
@[expose]
noncomputable def fmlExtension : AbstractExtension.{u} L where
  Form τ := Formula L τ
  map ι φ := φ.map ι
  finite_occurrence φ := Formula.exists_finite_occurrence φ
  ofFML φ := φ
  bot := .bot
  top := .top
  and := .and
  or := .or
  imp := .imp
  test := .test
  box := .box
  eval M φ x := φ.eval M x
  eval_ofFML _ _ _ := rfl
  eval_bot M x := Formula.eval_bot M x
  eval_top M x := Formula.eval_top M x
  eval_and M φ ψ x := Formula.eval_and M φ ψ x
  eval_or M φ ψ x := Formula.eval_or M φ ψ x
  eval_imp M φ ψ x := Formula.eval_imp M φ ψ x
  eval_test M ℓ φ x := Formula.eval_test M ℓ φ x
  eval_box M φ x := Formula.eval_box M φ x
  eval_iso e φ x := fml_bisimulation_invariant (e.bisimilar x) φ
  eval_map ι M' φ x := Formula.eval_map ι M' φ x

/-- Evaluation in `fmlExtension L` coincides with `Formula.eval`. -/
@[simp]
theorem fmlExtension_eval {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (φ : Formula L τ) (x : M.W) :
    (fmlExtension L).eval M φ x = φ.eval M x := by
  rfl

/-- Satisfaction in `fmlExtension L` coincides with `KripkeModel.Models`. -/
theorem fmlExtension_models_iff {τ : Type u} (M : KripkeModel.{u, u, u} L τ)
    (φ : Formula L τ) (x : M.W) :
    (fmlExtension L).Models M φ x ↔ M.Models φ x :=
  (AbstractExtension.models_iff (fmlExtension L) M φ x).trans (KripkeModel.models_iff M φ x).symm

/-- `FML_L` is strongly invariant under bisimulation (`prop:base-bisim`). -/
theorem fmlExtension_isStronglyBisimInvariant :
    (fmlExtension L).IsStronglyBisimInvariant :=
  fun h φ ↦ fml_bisimulation_invariant h φ

/-- `FML_L` is compact (`prop:base-compact`). -/
theorem fmlExtension_isCompact : (fmlExtension L).IsCompact := by
  intro τ Γ hfin
  have hfin' : ∀ Γ₀ : Finset (Formula L τ), (Γ₀ : Set (Formula L τ)) ⊆ Γ →
      ∃ (M : KripkeModel.{u, u, u} L τ) (x : M.W), ∀ φ ∈ Γ₀, M.Models φ x := by
    intro Γ₀ hΓ₀
    rcases hfin Γ₀ hΓ₀ with ⟨M, x, hx⟩
    exact ⟨M, x, fun φ hφ ↦ (fmlExtension_models_iff L M φ x).mp (hx φ hφ)⟩
  rcases fml_compact Γ hfin' with ⟨M, x, hx⟩
  exact ⟨M, x, fun φ hφ ↦ (fmlExtension_models_iff L M φ x).mpr (hx φ hφ)⟩

/-- `FML_L` has the Tarski Union Property (`prop:base-tup`). -/
theorem fmlExtension_hasTarskiUnionProperty :
    (fmlExtension L).HasTarskiUnionProperty := by
  intro τ M W hmono hne hcover helem n x
  rw [exact_value_recovery (fmlExtension L)]
  intro (φ : Formula L τ)
  rw [KripkeEmbedding.ofSubmodel_apply]
  change φ.eval (M.submodel (W n) (hne n)) x = φ.eval M x.1
  refine fml_tarski_union_property M W hmono hne hcover ?_ n x φ
  intro k y ψ
  have h := (exact_value_recovery (fmlExtension L) _ _ y _).mp (helem k y) ψ
  have hinc : KripkeEmbedding.ofSubmodelInclusion M (hmono (Nat.le_succ k)) (hne k)
      (hne (k + 1)) y = ⟨y.1, hmono (Nat.le_succ k) y.2⟩ :=
    Subtype.ext (KripkeEmbedding.ofSubmodelInclusion_apply M _ _ _ y)
  rw [hinc] at h
  exact h

end BaseExtension

/-! ### Successor-type characterization, saturation transfer, and Hennessy–Milner (`prop:hm`) -/

section HennessyMilner

variable {L : Type u} [HeytingAlgebra L] [Finite L]

/-- **Observation (`main.tex:767-771`)**: Over a nontrivial finite Heyting algebra, `Γ` is an
`L_ext`-successor type at `(M, x)` iff `M, x ⊨_{L_ext} ◊₁ (⋀ l)` for every finite list `l` of
elements of `Γ`. -/
theorem isSuccessorType_iff_diamond1_bigAnd [Nontrivial L]
    (L_ext : AbstractExtension.{u} L) {τ : Type u}
    (M : KripkeModel.{u, u, u} L τ) (x : M.W) (Γ : Set (L_ext.Form τ)) :
    L_ext.IsSuccessorType M x Γ ↔
      ∀ l : List (L_ext.Form τ), (∀ φ ∈ l, φ ∈ Γ) →
        L_ext.Models M (L_ext.diamond1 (L_ext.bigAnd l)) x := by
  classical
  constructor
  · intro hst l hl
    rw [L_ext.models_diamond1_iff]
    have hsub : (l.toFinset : Set (L_ext.Form τ)) ⊆ Γ := by
      intro φ hφ
      exact hl φ (List.mem_toFinset.mp hφ)
    rcases hst l.toFinset hsub with ⟨y, hxy, hy⟩
    refine ⟨y, hxy, ?_⟩
    rw [L_ext.models_bigAnd_iff]
    intro φ hφ
    exact hy φ (List.mem_toFinset.mpr hφ)
  · intro hdia Γ₀ hΓ₀
    obtain ⟨l, hl⟩ := Quotient.exists_rep Γ₀.1
    have hmem : ∀ φ, φ ∈ l ↔ φ ∈ Γ₀ := fun φ ↦ by
      change φ ∈ l ↔ φ ∈ Γ₀.1
      rw [← hl]
      rfl
    have hlΓ : ∀ φ ∈ l, φ ∈ Γ := fun φ hφ ↦ hΓ₀ ((hmem φ).mp hφ)
    have h := hdia l hlΓ
    rw [L_ext.models_diamond1_iff] at h
    rcases h with ⟨y, hxy, hy⟩
    rw [L_ext.models_bigAnd_iff] at hy
    exact ⟨y, hxy, fun φ hφ ↦ hy φ ((hmem φ).mpr hφ)⟩

/-- **Note (`main.tex:1170-1176`)**: Every `L_ext`-saturated model is `FML_L`-saturated. -/
theorem AbstractExtension.IsSaturated.toFML {L_ext : AbstractExtension.{u} L} {τ : Type u}
    {M : KripkeModel.{u, u, u} L τ} (hsat : L_ext.IsSaturated M) :
    (fmlExtension L).IsSaturated M := by
  classical
  intro x Γ hΓ
  let Γ' : Set (L_ext.Form τ) := L_ext.ofFML '' Γ
  have hΓ' : L_ext.IsSuccessorType M x Γ' := by
    intro Δ₀ hΔ₀
    have hpre : ∀ φ : { ψ // ψ ∈ Δ₀ }, ∃ θ : Formula L τ, θ ∈ Γ ∧ L_ext.ofFML θ = φ.1 :=
      fun φ ↦ hΔ₀ φ.2
    let Γ₀ : Finset (Formula L τ) := Δ₀.attach.image fun φ ↦ (hpre φ).choose
    have hΓ₀ : (Γ₀ : Set (Formula L τ)) ⊆ Γ := by
      intro θ hθ
      rw [Finset.mem_coe] at hθ
      rcases Finset.mem_image.mp hθ with ⟨φ, _, rfl⟩
      exact (hpre φ).choose_spec.1
    rcases hΓ Γ₀ hΓ₀ with ⟨y, hxy, hy⟩
    refine ⟨y, hxy, ?_⟩
    intro ψ hψ
    have hθmem : (hpre ⟨ψ, hψ⟩).choose ∈ Γ₀ :=
      Finset.mem_image.mpr ⟨⟨ψ, hψ⟩, Finset.mem_attach _ _, rfl⟩
    have hθsat : (fmlExtension L).Models M (hpre ⟨ψ, hψ⟩).choose y := hy _ hθmem
    have heq : L_ext.ofFML (hpre ⟨ψ, hψ⟩).choose = ψ := (hpre ⟨ψ, hψ⟩).choose_spec.2
    rw [← heq, AbstractExtension.models_iff, L_ext.eval_ofFML]
    exact (AbstractExtension.models_iff _ _ _ _).mp hθsat
  rcases hsat x Γ' hΓ' with ⟨y, hxy, hy⟩
  refine ⟨y, hxy, ?_⟩
  intro (θ : Formula L τ) hθ
  have hsatθ := hy (L_ext.ofFML θ) ⟨θ, hθ, rfl⟩
  rw [AbstractExtension.models_iff, L_ext.eval_ofFML] at hsatθ
  exact (AbstractExtension.models_iff _ _ _ _).mpr hsatθ

/-- **Proposition 4 (`prop:hm`, `main.tex:772-832`)**: Hennessy–Milner property. Over a nontrivial
finite Heyting algebra `L`, if `M` and `K` are `FML_L`-saturated models and `(M, x)` and `(K, y)`
agree on the exact truth value of every `FML_L(τ)`-formula, then `(M, x) ~ (K, y)`. -/
theorem hennessy_milner_property [Nontrivial L] {τ : Type u}
    (M K : KripkeModel.{u, u, u} L τ)
    (hM : (fmlExtension L).IsSaturated M) (hK : (fmlExtension L).IsSaturated K)
    (x : M.W) (y : K.W)
    (heq : ∀ φ : Formula L τ, φ.eval M x = φ.eval K y) :
    Bisimilar M x K y := by
  let Z : M.W → K.W → Prop := fun u v ↦
    (fmlExtension L).theory M u = (fmlExtension L).theory K v
  have hZ : IsBisimulation M K Z := by
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv p
      have h := (exact_value_recovery (fmlExtension L) M K u v).mp huv (Formula.var p)
      simpa only [fmlExtension_eval, Formula.eval_var] using h
    · -- Forth condition
      intro u u' v huv huu'
      let Γ := (fmlExtension L).theory M u'
      have hΓ : (fmlExtension L).IsSuccessorType K v Γ := by
        rw [isSuccessorType_iff_diamond1_bigAnd]
        intro l hl
        have hMdia : (fmlExtension L).Models M
            ((fmlExtension L).diamond1 ((fmlExtension L).bigAnd l)) u := by
          rw [(fmlExtension L).models_diamond1_iff]
          exact ⟨u', huu', ((fmlExtension L).models_bigAnd_iff M l u').mpr hl⟩
        have hmem : (fmlExtension L).diamond1 ((fmlExtension L).bigAnd l) ∈
            (fmlExtension L).theory M u := hMdia
        rw [huv] at hmem
        exact hmem
      rcases hK v Γ hΓ with ⟨v', hvv', hv'⟩
      refine ⟨v', hvv', ?_⟩
      ext ψ
      constructor
      · intro hψ
        exact hv' ψ hψ
      · intro hψ
        by_contra hnot
        have hN : (fmlExtension L).boolN ψ ∈ Γ :=
          ((fmlExtension L).models_boolN_iff M ψ u').mpr hnot
        have hNv' := hv' _ hN
        exact (((fmlExtension L).models_boolN_iff K ψ v').mp hNv') hψ
    · -- Back condition (symmetric)
      intro u v v' huv hvv'
      let Γ := (fmlExtension L).theory K v'
      have hΓ : (fmlExtension L).IsSuccessorType M u Γ := by
        rw [isSuccessorType_iff_diamond1_bigAnd]
        intro l hl
        have hKdia : (fmlExtension L).Models K
            ((fmlExtension L).diamond1 ((fmlExtension L).bigAnd l)) v := by
          rw [(fmlExtension L).models_diamond1_iff]
          exact ⟨v', hvv', ((fmlExtension L).models_bigAnd_iff K l v').mpr hl⟩
        have hmem : (fmlExtension L).diamond1 ((fmlExtension L).bigAnd l) ∈
            (fmlExtension L).theory K v := hKdia
        rw [← huv] at hmem
        exact hmem
      rcases hM u Γ hΓ with ⟨u', huu', hu'⟩
      refine ⟨u', huu', ?_⟩
      ext ψ
      constructor
      · intro hψ
        by_contra hnot
        have hN : (fmlExtension L).boolN ψ ∈ Γ :=
          ((fmlExtension L).models_boolN_iff K ψ v').mpr hnot
        have hNu' := hu' _ hN
        exact (((fmlExtension L).models_boolN_iff M ψ u').mp hNu') hψ
      · intro hψ
        exact hu' ψ hψ
  exact Bisimilar.of_isBisimulation hZ ((exact_value_recovery (fmlExtension L) M K x y).mpr heq)

end HennessyMilner

end Papers.arxiv_2608_08755
