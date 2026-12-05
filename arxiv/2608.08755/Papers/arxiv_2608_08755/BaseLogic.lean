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

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.SetNotation

import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Maruyama's Version of Fitting's Modal Logic over a Finite Heyting Algebra

This module formalizes Section 2 (`sec:base`) of Litan Kumar Das, *"A Lindström Theorem for
Fitting's Modal Logic over a Finite Heyting Algebra"* (`arXiv:2608.08755`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2608_08755.exactTest`: the exact truth test `T_ℓ` on a Heyting algebra `L`.
* `Papers.arxiv_2608_08755.KripkeModel`: crisp `L`-valued Kripke models `(W, R, V)` with
  nonempty domain `W`.
* `Papers.arxiv_2608_08755.boxVal`: modal box evaluation `⋀ { g y | x R y }` in a finite
  Heyting algebra.
* `Papers.arxiv_2608_08755.Formula`: syntax of Maruyama's exact-truth-test presentation of
  Fitting's modal logic `FML_L(τ)`.
* `Papers.arxiv_2608_08755.Formula.boolD`, `Formula.boolN`, `Formula.diamond1`: derived
  Boolean tests `D φ`, `N φ` and existential modality `◊₁ φ`.
* `Papers.arxiv_2608_08755.IsBisimulation`, `Bisimilar`, `KripkeIso`, `KripkeEmbedding`.

## Main results

* `Papers.arxiv_2608_08755.boolean_tests` (`lem:boolean`): evaluation and Boolean properties of
  `D φ` and `N φ`.
* `Papers.arxiv_2608_08755.models_diamond1_iff` (`lem:diamond`): `M, x ⊨ ◊₁ φ` iff some
  `R`-successor of `x` satisfies `φ`.
* `Papers.arxiv_2608_08755.fml_bisimulation_invariant` (`prop:base-bisim`): strong invariance
  of `FML_L` under bisimulation.
* `Papers.arxiv_2608_08755.fml_compact` (`prop:base-compact`): compactness of `FML_L` via
  ultraproducts of finite-Heyting-valued Kripke models.
* `Papers.arxiv_2608_08755.fml_tarski_union_property` (`prop:base-tup`): Tarski Union Property
  for countable elementary chains in `FML_L`.
-/

public section

namespace Papers.arxiv_2608_08755

universe u v w w'

/-! ### Exact truth tests -/

section ExactTest

variable {L : Type u} [HeytingAlgebra L]

/-- The exact truth test `T_ℓ(a)` on a Heyting algebra `L`, returning `⊤` when `a = ℓ` and `⊥`
otherwise. -/
noncomputable def exactTest (ℓ a : L) : L := by
  classical
  exact if a = ℓ then ⊤ else ⊥

@[simp]
theorem exactTest_self (ℓ : L) : exactTest ℓ ℓ = ⊤ := by
  classical
  simp [exactTest]

theorem exactTest_of_ne {ℓ a : L} (h : a ≠ ℓ) : exactTest ℓ a = ⊥ := by
  classical
  simp [exactTest, h]

theorem exactTest_eq_ite (ℓ a : L) [Decidable (a = ℓ)] :
    exactTest ℓ a = if a = ℓ then ⊤ else ⊥ := by
  classical
  unfold exactTest
  congr

theorem exactTest_eq_bot_or_top (ℓ a : L) : exactTest ℓ a = ⊥ ∨ exactTest ℓ a = ⊤ := by
  classical
  by_cases h : a = ℓ
  · exact Or.inr (by simp [exactTest, h])
  · exact Or.inl (by simp [exactTest, h])

theorem exactTest_eq_top_iff [Nontrivial L] {ℓ a : L} : exactTest ℓ a = ⊤ ↔ a = ℓ := by
  classical
  by_cases h : a = ℓ
  · simp [exactTest, h]
  · simp [exactTest, h, bot_ne_top]

theorem exactTest_eq_bot_iff [Nontrivial L] {ℓ a : L} : exactTest ℓ a = ⊥ ↔ a ≠ ℓ := by
  classical
  by_cases h : a = ℓ
  · simp [exactTest, h, top_ne_bot]
  · simp [exactTest, h]

end ExactTest

/-! ### Kripke models, morphisms, and modal box evaluation -/

/-- A crisp `L`-valued Kripke model over signature `τ`, consisting of a nonempty set of worlds `W`,
a crisp accessibility relation `R`, and an `L`-valued valuation `V : τ → W → L`. -/
structure KripkeModel (L : Type u) (τ : Type v) : Type (max u v (w + 1)) where
  /-- The set of worlds (states). -/
  W : Type w
  /-- The domain of worlds is nonempty (`W ≠ ∅`). -/
  nonempty : Nonempty W
  /-- The crisp accessibility relation `R ⊆ W × W`. -/
  R : W → W → Prop
  /-- The `L`-valued valuation assigning each propositional variable a map `W → L`. -/
  V : τ → W → L

attribute [instance] KripkeModel.nonempty

namespace KripkeModel

/-- The reduct of a `τ'`-model along a signature map `ι : τ → τ'`. -/
@[expose]
def reduct {L : Type u} {τ : Type v} {τ' : Type v}
    (M : KripkeModel.{u, v, w} L τ') (ι : τ → τ') : KripkeModel.{u, v, w} L τ where
  W := M.W
  nonempty := M.nonempty
  R := M.R
  V p x := M.V (ι p) x

@[simp]
theorem reduct_W {L : Type u} {τ τ' : Type v} (M : KripkeModel.{u, v, w} L τ') (ι : τ → τ') :
    (M.reduct ι).W = M.W := rfl

@[simp]
theorem reduct_R {L : Type u} {τ τ' : Type v} (M : KripkeModel.{u, v, w} L τ') (ι : τ → τ')
    (x y : M.W) : (M.reduct ι).R x y ↔ M.R x y := Iff.rfl

@[simp]
theorem reduct_V {L : Type u} {τ τ' : Type v} (M : KripkeModel.{u, v, w} L τ') (ι : τ → τ')
    (p : τ) (x : M.W) : (M.reduct ι).V p x = M.V (ι p) x := rfl

/-- The induced submodel of `M` on a nonempty subset `S ⊆ M.W`. -/
@[expose]
def submodel {L : Type u} {τ : Type v} (M : KripkeModel.{u, v, w} L τ)
    (S : Set M.W) (hS : S.Nonempty) : KripkeModel.{u, v, w} L τ where
  W := S
  nonempty := hS.to_subtype
  R x y := M.R x.1 y.1
  V p x := M.V p x.1

end KripkeModel

/-- A Kripke-model embedding `f : M → K`: an injective map preserving and reflecting the
accessibility relation and preserving all atomic valuations. -/
@[ext]
structure KripkeEmbedding {L : Type u} {τ : Type v}
    (M : KripkeModel.{u, v, w} L τ) (K : KripkeModel.{u, v, w'} L τ) : Type (max w w') where
  /-- The underlying map on worlds. -/
  toFun : M.W → K.W
  /-- Injectivity of the embedding. -/
  inj' : Function.Injective toFun
  /-- Preservation and reflection of accessibility (`x R_M y ↔ f x R_K f y`). -/
  map_rel_iff' : ∀ {x y : M.W}, K.R (toFun x) (toFun y) ↔ M.R x y
  /-- Preservation of atomic valuations. -/
  map_val' : ∀ (p : τ) (x : M.W), K.V p (toFun x) = M.V p x

namespace KripkeEmbedding

instance {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ} :
    FunLike (KripkeEmbedding M K) M.W K.W where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

theorem injective {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ}
    (f : KripkeEmbedding M K) : Function.Injective f := f.inj'

theorem map_rel_iff {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ}
    (f : KripkeEmbedding M K) {x y : M.W} : K.R (f x) (f y) ↔ M.R x y := f.map_rel_iff'

theorem map_val {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ}
    (f : KripkeEmbedding M K) (p : τ) (x : M.W) : K.V p (f x) = M.V p x := f.map_val' p x

/-- The identity embedding on a Kripke model. -/
def refl {L : Type u} {τ : Type v} (M : KripkeModel.{u, v, w} L τ) : KripkeEmbedding M M where
  toFun := id
  inj' := Function.injective_id
  map_rel_iff' := Iff.rfl
  map_val' _ _ := rfl

@[simp]
theorem refl_apply {L : Type u} {τ : Type v} (M : KripkeModel.{u, v, w} L τ) (x : M.W) :
    refl M x = x := by
  rfl

/-- Composition of Kripke-model embeddings. -/
def comp {L : Type u} {τ : Type v}
    {M₁ : KripkeModel.{u, v, w} L τ} {M₂ : KripkeModel.{u, v, w'} L τ}
    {M₃ : KripkeModel.{u, v, w'} L τ}
    (g : KripkeEmbedding M₂ M₃) (f : KripkeEmbedding M₁ M₂) : KripkeEmbedding M₁ M₃ where
  toFun x := g (f x)
  inj' := g.injective.comp f.injective
  map_rel_iff' := by
    intro x y
    rw [g.map_rel_iff, f.map_rel_iff]
  map_val' p x := by
    rw [g.map_val, f.map_val]

@[simp]
theorem comp_apply {L : Type u} {τ : Type v}
    {M₁ : KripkeModel.{u, v, w} L τ} {M₂ : KripkeModel.{u, v, w'} L τ}
    {M₃ : KripkeModel.{u, v, w'} L τ}
    (g : KripkeEmbedding M₂ M₃) (f : KripkeEmbedding M₁ M₂) (x : M₁.W) :
    (g.comp f) x = g (f x) := by
  rfl

/-- The canonical inclusion embedding of an induced submodel into its ambient model. -/
def ofSubmodel {L : Type u} {τ : Type v} (M : KripkeModel.{u, v, w} L τ)
    (S : Set M.W) (hS : S.Nonempty) : KripkeEmbedding (M.submodel S hS) M where
  toFun x := x.1
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl
  map_val' _ _ := rfl

@[simp]
theorem ofSubmodel_apply {L : Type u} {τ : Type v} (M : KripkeModel.{u, v, w} L τ)
    (S : Set M.W) (hS : S.Nonempty) (x : (M.submodel S hS).W) :
    ofSubmodel M S hS x = x.1 := by
  rfl

/-- The inclusion embedding between two nested induced submodels `S ⊆ T` of `M`. -/
def ofSubmodelInclusion {L : Type u} {τ : Type v} (M : KripkeModel.{u, v, w} L τ)
    {S T : Set M.W} (hST : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) :
    KripkeEmbedding (M.submodel S hS) (M.submodel T hT) where
  toFun x := ⟨x.1, hST x.2⟩
  inj' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (congrArg (Subtype.val : T → M.W) h)
  map_rel_iff' := Iff.rfl
  map_val' _ _ := rfl

@[simp]
theorem ofSubmodelInclusion_apply {L : Type u} {τ : Type v} (M : KripkeModel.{u, v, w} L τ)
    {S T : Set M.W} (hST : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    (x : (M.submodel S hS).W) :
    (ofSubmodelInclusion M hST hS hT x).1 = x.1 := by
  rfl

end KripkeEmbedding

/-- An isomorphism of crisp `L`-valued Kripke models over signature `τ`. -/
@[ext]
structure KripkeIso {L : Type u} {τ : Type v}
    (M : KripkeModel.{u, v, w} L τ) (K : KripkeModel.{u, v, w'} L τ) : Type (max w w') where
  /-- The underlying bijection on worlds. -/
  toEquiv : M.W ≃ K.W
  /-- Preservation and reflection of accessibility. -/
  map_rel_iff' : ∀ {x y : M.W}, K.R (toEquiv x) (toEquiv y) ↔ M.R x y
  /-- Preservation of atomic valuations. -/
  map_val' : ∀ (p : τ) (x : M.W), K.V p (toEquiv x) = M.V p x

namespace KripkeIso

instance {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ} :
    FunLike (KripkeIso M K) M.W K.W where
  coe e := e.toEquiv
  coe_injective e₁ e₂ h := by
    cases e₁
    cases e₂
    congr
    exact Equiv.coe_fn_injective h

theorem map_rel_iff {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ}
    (e : KripkeIso M K) {x y : M.W} : K.R (e x) (e y) ↔ M.R x y := e.map_rel_iff'

theorem map_val {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ}
    (e : KripkeIso M K) (p : τ) (x : M.W) : K.V p (e x) = M.V p x := e.map_val' p x

/-- The inverse of a Kripke-model isomorphism. -/
def symm {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ}
    (e : KripkeIso M K) : KripkeIso K M where
  toEquiv := e.toEquiv.symm
  map_rel_iff' := by
    intro x y
    have h := e.map_rel_iff' (x := e.toEquiv.symm x) (y := e.toEquiv.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm
  map_val' p x := by
    have h := e.map_val' p (e.toEquiv.symm x)
    simpa only [Equiv.apply_symm_apply] using h.symm

@[simp]
theorem symm_apply_apply {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ}
    (e : KripkeIso M K) (x : M.W) : e.symm (e x) = x := by
  exact e.toEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply {L : Type u} {τ : Type v}
    {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ}
    (e : KripkeIso M K) (y : K.W) : e (e.symm y) = y := by
  exact e.toEquiv.apply_symm_apply y

/-- The identity isomorphism of a Kripke model. -/
def refl {L : Type u} {τ : Type v} (M : KripkeModel.{u, v, w} L τ) : KripkeIso M M where
  toEquiv := Equiv.refl M.W
  map_rel_iff' := Iff.rfl
  map_val' _ _ := rfl

/-- Composition of Kripke-model isomorphisms. -/
def trans {L : Type u} {τ : Type v}
    {M₁ : KripkeModel.{u, v, w} L τ} {M₂ : KripkeModel.{u, v, w'} L τ}
    {M₃ : KripkeModel.{u, v, w'} L τ}
    (e₁ : KripkeIso M₁ M₂) (e₂ : KripkeIso M₂ M₃) : KripkeIso M₁ M₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_rel_iff' := by
    intro x y
    change M₃.R (e₂ (e₁ x)) (e₂ (e₁ y)) ↔ M₁.R x y
    rw [e₂.map_rel_iff, e₁.map_rel_iff]
  map_val' p x := by
    change M₃.V p (e₂ (e₁ x)) = M₁.V p x
    rw [e₂.map_val, e₁.map_val]

end KripkeIso

/-! ### Modal box meet in a finite Heyting algebra -/

section BoxVal

variable {L : Type u} [HeytingAlgebra L] [Finite L] {τ : Type v}

/-- The modal box evaluation `⋀ { g y | M.R x y }` in a finite Heyting algebra `L`, with the empty
meet equal to `⊤`. -/
noncomputable def boxVal (M : KripkeModel.{u, v, w} L τ) (g : M.W → L) (x : M.W) : L :=
  (Set.toFinite { a : L | ∃ y : M.W, M.R x y ∧ g y = a }).toFinset.inf id

theorem le_boxVal_iff {M : KripkeModel.{u, v, w} L τ} {g : M.W → L} {x : M.W} {a : L} :
    a ≤ boxVal M g x ↔ ∀ y : M.W, M.R x y → a ≤ g y := by
  unfold boxVal
  rw [Finset.le_inf_iff]
  constructor
  · intro h y hxy
    exact h (g y) ((Set.Finite.mem_toFinset _).mpr ⟨y, hxy, rfl⟩)
  · intro h b hb
    rcases (Set.Finite.mem_toFinset _).mp hb with ⟨y, hxy, rfl⟩
    exact h y hxy

theorem boxVal_le {M : KripkeModel.{u, v, w} L τ} {g : M.W → L} {x y : M.W} (hxy : M.R x y) :
    boxVal M g x ≤ g y :=
  le_boxVal_iff.mp le_rfl y hxy

theorem boxVal_eq_top_iff {M : KripkeModel.{u, v, w} L τ} {g : M.W → L} {x : M.W} :
    boxVal M g x = ⊤ ↔ ∀ y : M.W, M.R x y → g y = ⊤ := by
  rw [← top_le_iff, le_boxVal_iff]
  simp only [top_le_iff]

theorem boxVal_congr_set {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ}
    {g : M.W → L} {h : K.W → L} {x : M.W} {y : K.W}
    (heq : { a : L | ∃ x', M.R x x' ∧ g x' = a } = { a : L | ∃ y', K.R y y' ∧ h y' = a }) :
    boxVal M g x = boxVal K h y := by
  apply le_antisymm
  · rw [le_boxVal_iff]
    intro y' hy'
    have hmem : h y' ∈ { a : L | ∃ x', M.R x x' ∧ g x' = a } := heq.symm ▸ ⟨y', hy', rfl⟩
    rcases hmem with ⟨x', hx', hgx'⟩
    rw [← hgx']
    exact boxVal_le hx'
  · rw [le_boxVal_iff]
    intro x' hx'
    have hmem : g x' ∈ { a : L | ∃ y', K.R y y' ∧ h y' = a } := heq ▸ ⟨x', hx', rfl⟩
    rcases hmem with ⟨y', hy', hhy'⟩
    rw [← hhy']
    exact boxVal_le hy'

theorem boxVal_eq_bot_iff_of_bool [Nontrivial L] {M : KripkeModel.{u, v, w} L τ}
    {g : M.W → L} {x : M.W} (hbool : ∀ y, g y = ⊥ ∨ g y = ⊤) :
    boxVal M g x = ⊥ ↔ ∃ y : M.W, M.R x y ∧ g y = ⊥ := by
  constructor
  · intro hbot
    by_contra hno
    push Not at hno
    have htop : boxVal M g x = ⊤ := by
      rw [boxVal_eq_top_iff]
      intro y hxy
      rcases hbool y with hb | ht
      · exact absurd hb (hno y hxy)
      · exact ht
    exact bot_ne_top (hbot.symm.trans htop)
  · rintro ⟨y, hxy, hy⟩
    exact le_bot_iff.mp (hy ▸ boxVal_le hxy)

end BoxVal

/-! ### Formulas and semantics of `FML_L` -/

/-- Formulas of Maruyama's exact-truth-test presentation of Fitting's `L`-valued modal logic
`FML_L(τ)` over propositional signature `τ`. -/
inductive Formula (L : Type u) (τ : Type v) : Type (max u v) where
  /-- Propositional variable `p ∈ τ`. -/
  | var : τ → Formula L τ
  /-- Falsum `0`. -/
  | bot : Formula L τ
  /-- Verum `1`. -/
  | top : Formula L τ
  /-- Conjunction `φ ∧ ψ`. -/
  | and : Formula L τ → Formula L τ → Formula L τ
  /-- Disjunction `φ ∨ ψ`. -/
  | or : Formula L τ → Formula L τ → Formula L τ
  /-- Heyting implication `φ → ψ`. -/
  | imp : Formula L τ → Formula L τ → Formula L τ
  /-- Unary exact truth test `T_ℓ φ` for `ℓ ∈ L`. -/
  | test : L → Formula L τ → Formula L τ
  /-- Necessity modality `□ φ`. -/
  | box : Formula L τ → Formula L τ

namespace Formula

/-- Semantic evaluation `⟦φ⟧_M(x) ∈ L` of an `FML_L(τ)`-formula `φ` at state `x` of `M`. -/
noncomputable def eval {L : Type u} [HeytingAlgebra L] [Finite L] {τ : Type v}
    (M : KripkeModel.{u, v, w} L τ) : Formula L τ → M.W → L
  | .var p, x => M.V p x
  | .bot, _ => ⊥
  | .top, _ => ⊤
  | .and φ ψ, x => eval M φ x ⊓ eval M ψ x
  | .or φ ψ, x => eval M φ x ⊔ eval M ψ x
  | .imp φ ψ, x => eval M φ x ⇨ eval M ψ x
  | .test ℓ φ, x => exactTest ℓ (eval M φ x)
  | .box φ, x => boxVal M (eval M φ) x

section EvalSimp

variable {L : Type u} [HeytingAlgebra L] [Finite L] {τ : Type v}
  (M : KripkeModel.{u, v, w} L τ)

@[simp]
theorem eval_var (p : τ) (x : M.W) : (Formula.var p).eval M x = M.V p x := by
  rfl

@[simp]
theorem eval_bot (x : M.W) : (Formula.bot : Formula L τ).eval M x = ⊥ := by
  rfl

@[simp]
theorem eval_top (x : M.W) : (Formula.top : Formula L τ).eval M x = ⊤ := by
  rfl

@[simp]
theorem eval_and (φ ψ : Formula L τ) (x : M.W) :
    (φ.and ψ).eval M x = φ.eval M x ⊓ ψ.eval M x := by
  rfl

@[simp]
theorem eval_or (φ ψ : Formula L τ) (x : M.W) :
    (φ.or ψ).eval M x = φ.eval M x ⊔ ψ.eval M x := by
  rfl

@[simp]
theorem eval_imp (φ ψ : Formula L τ) (x : M.W) :
    (φ.imp ψ).eval M x = φ.eval M x ⇨ ψ.eval M x := by
  rfl

@[simp]
theorem eval_test (ℓ : L) (φ : Formula L τ) (x : M.W) :
    (Formula.test ℓ φ).eval M x = exactTest ℓ (φ.eval M x) := by
  rfl

@[simp]
theorem eval_box (φ : Formula L τ) (x : M.W) :
    φ.box.eval M x = boxVal M (φ.eval M) x := by
  rfl

end EvalSimp

/-- Rename propositional variables along a signature map `ι : τ → τ'`. -/
def map {L : Type u} {τ : Type v} {τ' : Type v} (ι : τ → τ') : Formula L τ → Formula L τ'
  | .var p => .var (ι p)
  | .bot => .bot
  | .top => .top
  | .and φ ψ => .and (map ι φ) (map ι ψ)
  | .or φ ψ => .or (map ι φ) (map ι ψ)
  | .imp φ ψ => .imp (map ι φ) (map ι ψ)
  | .test ℓ φ => .test ℓ (map ι φ)
  | .box φ => .box (map ι φ)

@[simp]
theorem map_id {L : Type u} {τ : Type v} (φ : Formula L τ) : φ.map id = φ := by
  induction φ with
  | var _ | bot | top => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | test _ _ ih | box _ ih => simp [map, ih]

theorem map_comp {L : Type u} {τ₁ τ₂ τ₃ : Type v} (g : τ₂ → τ₃) (f : τ₁ → τ₂)
    (φ : Formula L τ₁) : (φ.map f).map g = φ.map (g ∘ f) := by
  induction φ with
  | var _ | bot | top => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [map, ih₁, ih₂]
  | test _ _ ih | box _ ih => simp [map, ih]

theorem eval_map {L : Type u} [HeytingAlgebra L] [Finite L] {τ τ' : Type v}
    (ι : τ → τ') (M' : KripkeModel.{u, v, w} L τ') (φ : Formula L τ) (x : M'.W) :
    (φ.map ι).eval M' x = φ.eval (M'.reduct ι) x := by
  induction φ generalizing x with
  | var _ | bot | top => rfl
  | and _ _ ih₁ ih₂ =>
    change _ ⊓ _ = _ ⊓ _
    rw [ih₁, ih₂]
  | or _ _ ih₁ ih₂ =>
    change _ ⊔ _ = _ ⊔ _
    rw [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    change (_ ⇨ _) = (_ ⇨ _)
    rw [ih₁, ih₂]
  | test _ _ ih =>
    change exactTest _ _ = exactTest _ _
    rw [ih]
  | box _ ih =>
    change boxVal M' _ x = boxVal (M'.reduct ι) _ x
    apply boxVal_congr_set
    ext a
    simp only [Set.mem_ofPred_eq, ih]

/-- Finite set of propositional variables occurring in an `FML_L(τ)`-formula. -/
noncomputable def vars {L : Type u} {τ : Type v} : Formula L τ → Finset τ
  | .var p => {p}
  | .bot => ∅
  | .top => ∅
  | .and φ ψ => by classical exact vars φ ∪ vars ψ
  | .or φ ψ => by classical exact vars φ ∪ vars ψ
  | .imp φ ψ => by classical exact vars φ ∪ vars ψ
  | .test _ φ => vars φ
  | .box φ => vars φ

/-- Restrict a formula to any finite sub-signature `s : Finset τ` containing all its occurring
variables. -/
noncomputable def restrictVars {L : Type u} {τ : Type v} :
    (φ : Formula L τ) → ∀ (s : Finset τ), φ.vars ⊆ s → Formula L { p : τ // p ∈ s }
  | .var p, s, h => .var ⟨p, h (by simp [vars])⟩
  | .bot, _, _ => .bot
  | .top, _, _ => .top
  | .and φ ψ, s, h =>
    have h₁ : φ.vars ⊆ s := by
      classical
      exact Finset.Subset.trans Finset.subset_union_left h
    have h₂ : ψ.vars ⊆ s := by
      classical
      exact Finset.Subset.trans Finset.subset_union_right h
    .and (restrictVars φ s h₁) (restrictVars ψ s h₂)
  | .or φ ψ, s, h =>
    have h₁ : φ.vars ⊆ s := by
      classical
      exact Finset.Subset.trans Finset.subset_union_left h
    have h₂ : ψ.vars ⊆ s := by
      classical
      exact Finset.Subset.trans Finset.subset_union_right h
    .or (restrictVars φ s h₁) (restrictVars ψ s h₂)
  | .imp φ ψ, s, h =>
    have h₁ : φ.vars ⊆ s := by
      classical
      exact Finset.Subset.trans Finset.subset_union_left h
    have h₂ : ψ.vars ⊆ s := by
      classical
      exact Finset.Subset.trans Finset.subset_union_right h
    .imp (restrictVars φ s h₁) (restrictVars ψ s h₂)
  | .test ℓ φ, s, h => .test ℓ (restrictVars φ s h)
  | .box φ, s, h => .box (restrictVars φ s h)

theorem map_restrictVars {L : Type u} {τ : Type v} (φ : Formula L τ) (s : Finset τ)
    (h : φ.vars ⊆ s) : (φ.restrictVars s h).map Subtype.val = φ := by
  induction φ with
  | var _ | bot | top => rfl
  | and _ _ ih₁ ih₂ =>
    simp only [restrictVars, map]
    rw [ih₁, ih₂]
  | or _ _ ih₁ ih₂ =>
    simp only [restrictVars, map]
    rw [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [restrictVars, map]
    rw [ih₁, ih₂]
  | test _ _ ih =>
    exact congrArg (Formula.test _) (ih h)
  | box _ ih =>
    exact congrArg Formula.box (ih h)

/-- Every `FML_L(τ)`-formula has a finite occurrence signature. -/
theorem exists_finite_occurrence {L : Type u} {τ : Type v} (φ : Formula L τ) :
    ∃ (s : Finset τ) (φ₀ : Formula L { p : τ // p ∈ s }), φ₀.map Subtype.val = φ :=
  ⟨φ.vars, φ.restrictVars φ.vars Finset.Subset.rfl, map_restrictVars φ φ.vars Finset.Subset.rfl⟩

/-- Syntactic depth of an `FML_L(τ)`-formula, used to establish countability over countable `L`
and `τ`. -/
def depth {L : Type u} {τ : Type v} : Formula L τ → ℕ
  | .var _ => 0
  | .bot => 0
  | .top => 0
  | .and φ ψ => max φ.depth ψ.depth + 1
  | .or φ ψ => max φ.depth ψ.depth + 1
  | .imp φ ψ => max φ.depth ψ.depth + 1
  | .test _ φ => φ.depth + 1
  | .box φ => φ.depth + 1

private theorem countable_depth_le {L : Type u} {τ : Type v} [Countable L] [Countable τ] :
    ∀ n : ℕ, Countable { φ : Formula L τ // φ.depth ≤ n }
  | 0 => by
    let f : { φ : Formula L τ // φ.depth ≤ 0 } → Option (Option τ) := fun ⟨φ, hφ⟩ ↦
      match φ with
      | .var p => some (some p)
      | .bot => some none
      | .top => none
      | .and _ _ | .or _ _ | .imp _ _ | .test _ _ | .box _ => by simp [depth] at hφ
    let g : Option (Option τ) → Formula L τ
      | some (some p) => .var p
      | some none => .bot
      | none => .top
    have hgf : ∀ x : { φ : Formula L τ // φ.depth ≤ 0 }, g (f x) = x.1 := by
      rintro ⟨φ, hφ⟩
      cases φ with
      | var _ | bot | top => rfl
      | and _ _ | or _ _ | imp _ _ | test _ _ | box _ => simp [depth] at hφ
    exact Function.Injective.countable (f := f) fun x y h ↦
      Subtype.ext (by rw [← hgf x, ← hgf y, h])
  | n + 1 => by
    have _ := countable_depth_le (L := L) (τ := τ) n
    let T := { φ : Formula L τ // φ.depth ≤ n }
    let S := Option (Option τ) ⊕ (T × T) ⊕ (T × T) ⊕ (T × T) ⊕ (L × T) ⊕ T
    let f : { φ : Formula L τ // φ.depth ≤ n + 1 } → S := fun ⟨φ, hφ⟩ ↦
      match φ with
      | .var p => Sum.inl (some (some p))
      | .bot => Sum.inl (some none)
      | .top => Sum.inl none
      | .and a b =>
        have h' : max a.depth b.depth ≤ n := Nat.le_of_succ_le_succ hφ
        Sum.inr (Sum.inl (⟨a, le_trans (le_max_left _ _) h'⟩,
          ⟨b, le_trans (le_max_right _ _) h'⟩))
      | .or a b =>
        have h' : max a.depth b.depth ≤ n := Nat.le_of_succ_le_succ hφ
        Sum.inr (Sum.inr (Sum.inl (⟨a, le_trans (le_max_left _ _) h'⟩,
          ⟨b, le_trans (le_max_right _ _) h'⟩)))
      | .imp a b =>
        have h' : max a.depth b.depth ≤ n := Nat.le_of_succ_le_succ hφ
        Sum.inr (Sum.inr (Sum.inr (Sum.inl (⟨a, le_trans (le_max_left _ _) h'⟩,
          ⟨b, le_trans (le_max_right _ _) h'⟩))))
      | .test ℓ a =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, ⟨a, Nat.le_of_succ_le_succ hφ⟩)))))
      | .box a =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨a, Nat.le_of_succ_le_succ hφ⟩))))
    let g : S → Formula L τ
      | .inl (some (some p)) => .var p
      | .inl (some none) => .bot
      | .inl none => .top
      | .inr (.inl (a, b)) => .and a.1 b.1
      | .inr (.inr (.inl (a, b))) => .or a.1 b.1
      | .inr (.inr (.inr (.inl (a, b)))) => .imp a.1 b.1
      | .inr (.inr (.inr (.inr (.inl (ℓ, a))))) => .test ℓ a.1
      | .inr (.inr (.inr (.inr (.inr a)))) => .box a.1
    have hgf : ∀ x : { φ : Formula L τ // φ.depth ≤ n + 1 }, g (f x) = x.1 := by
      rintro ⟨φ, _⟩
      cases φ <;> rfl
    have hinj : Function.Injective f := fun x y h ↦
      Subtype.ext (by rw [← hgf x, ← hgf y, h])
    exact hinj.countable

instance instCountable {L : Type u} {τ : Type v} [Countable L] [Countable τ] :
    Countable (Formula L τ) := by
  have _ : ∀ n : ℕ, Countable { φ : Formula L τ // φ.depth ≤ n } := countable_depth_le
  refine Function.Injective.countable
    (f := fun φ : Formula L τ ↦
      (⟨φ.depth, ⟨φ, le_rfl⟩⟩ : Σ n : ℕ, { ψ : Formula L τ // ψ.depth ≤ n }))
    ?_
  intro φ₁ φ₂ h
  exact congrArg (fun x ↦ x.2.1) h

/-! ### Boolean tests `D φ`, `N φ` and derived existential modality `◊₁ φ` -/

/-- The Boolean designation test `D φ := T_1 φ`. -/
def boolD {L : Type u} [HeytingAlgebra L] {τ : Type v} (φ : Formula L τ) : Formula L τ :=
  .test ⊤ φ

/-- The Boolean non-designation test `N φ := T_0 (T_1 φ)`. -/
def boolN {L : Type u} [HeytingAlgebra L] {τ : Type v} (φ : Formula L τ) : Formula L τ :=
  .test ⊥ (.test ⊤ φ)

/-- The derived existential modality `◊₁ φ := T_0 (□ T_0 (T_1 φ))`. -/
def diamond1 {L : Type u} [HeytingAlgebra L] {τ : Type v} (φ : Formula L τ) : Formula L τ :=
  .test ⊥ (.box (boolN φ))

end Formula

/-- Designated satisfaction `M, x ⊨ φ`, meaning `⟦φ⟧_M(x) = 1`. -/
def KripkeModel.Models {L : Type u} [HeytingAlgebra L] [Finite L] {τ : Type v}
    (M : KripkeModel.{u, v, w} L τ) (φ : Formula L τ) (x : M.W) : Prop :=
  φ.eval M x = ⊤

theorem KripkeModel.models_iff {L : Type u} [HeytingAlgebra L] [Finite L] {τ : Type v}
    (M : KripkeModel.{u, v, w} L τ) (φ : Formula L τ) (x : M.W) :
    M.Models φ x ↔ φ.eval M x = ⊤ := by
  rfl

/-! ### Section 2.1: Boolean tests (`lem:boolean`) and existential modality (`lem:diamond`) -/

section BooleanAndDiamond

variable {L : Type u} [HeytingAlgebra L] [Finite L] {τ : Type v}

theorem eval_boolD (M : KripkeModel.{u, v, w} L τ) (φ : Formula L τ) (x : M.W)
    [Decidable (φ.eval M x = ⊤)] :
    φ.boolD.eval M x = if φ.eval M x = ⊤ then ⊤ else ⊥ := by
  simp only [Formula.boolD, Formula.eval_test, exactTest_eq_ite]

theorem eval_boolN (M : KripkeModel.{u, v, w} L τ) (φ : Formula L τ) (x : M.W)
    [Decidable (φ.eval M x = ⊤)] :
    φ.boolN.eval M x = if φ.eval M x = ⊤ then ⊥ else ⊤ := by
  simp only [Formula.boolN, Formula.eval_test]
  by_cases h : φ.eval M x = ⊤
  · simp only [h, exactTest_self, ↓reduceIte]
    by_cases hbt : (⊤ : L) = ⊥
    · rw [hbt, exactTest_self, hbt]
    · exact exactTest_of_ne hbt
  · simp only [h, ↓reduceIte]
    rw [exactTest_of_ne h, exactTest_self]

/-- **Lemma 1 (`lem:boolean`, `main.tex:449-475`)**: Evaluation and Boolean properties of the
derived tests `D φ = T_1 φ` and `N φ = T_0 (T_1 φ)` at every pointed model `(M, x)`. -/
theorem boolean_tests (M : KripkeModel.{u, v, w} L τ) (φ : Formula L τ) (x : M.W) :
    (φ.eval M x = ⊤ → φ.boolD.eval M x = ⊤) ∧
    (φ.eval M x ≠ ⊤ → φ.boolD.eval M x = ⊥) ∧
    (φ.eval M x = ⊤ → φ.boolN.eval M x = ⊥) ∧
    (φ.eval M x ≠ ⊤ → φ.boolN.eval M x = ⊤) ∧
    (φ.boolD.eval M x = ⊥ ∨ φ.boolD.eval M x = ⊤) ∧
    (φ.boolN.eval M x = ⊥ ∨ φ.boolN.eval M x = ⊤) ∧
    ((φ.boolD.or φ.boolN).eval M x = ⊤) ∧
    ((φ.boolD.and φ.boolN).eval M x = ⊥) := by
  classical
  have hD := eval_boolD M φ x
  have hN := eval_boolN M φ x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [hD, h]
  · intro h; simp [hD, h]
  · intro h; simp [hN, h]
  · intro h; simp [hN, h]
  · by_cases h : φ.eval M x = ⊤
    · exact Or.inr (by simp [hD, h])
    · exact Or.inl (by simp [hD, h])
  · by_cases h : φ.eval M x = ⊤
    · exact Or.inl (by simp [hN, h])
    · exact Or.inr (by simp [hN, h])
  · simp only [Formula.eval_or, hD, hN]
    by_cases h : φ.eval M x = ⊤ <;> simp [h]
  · simp only [Formula.eval_and, hD, hN]
    by_cases h : φ.eval M x = ⊤ <;> simp [h]

/-- **Lemma 2 (`lem:diamond`, `main.tex:481-492`)**: For every model `M` and state `x` over a
nontrivial finite Heyting algebra `L`, `M, x ⊨ ◊₁ φ` iff there exists an `R`-successor `y` of `x`
with `M, y ⊨ φ`. -/
theorem models_diamond1_iff [Nontrivial L] (M : KripkeModel.{u, v, w} L τ)
    (φ : Formula L τ) (x : M.W) :
    M.Models φ.diamond1 x ↔ ∃ y : M.W, M.R x y ∧ M.Models φ y := by
  classical
  simp only [KripkeModel.models_iff, Formula.diamond1, Formula.eval_test, Formula.eval_box,
    exactTest_eq_top_iff]
  have hbool : ∀ y : M.W, φ.boolN.eval M y = ⊥ ∨ φ.boolN.eval M y = ⊤ := fun y ↦
    (boolean_tests M φ y).2.2.2.2.2.1
  rw [boxVal_eq_bot_iff_of_bool hbool]
  constructor
  · rintro ⟨y, hxy, hy⟩
    refine ⟨y, hxy, ?_⟩
    rw [eval_boolN] at hy
    by_contra hne
    simp [hne, top_ne_bot] at hy
  · rintro ⟨y, hxy, hy⟩
    exact ⟨y, hxy, by simp [eval_boolN, hy]⟩

end BooleanAndDiamond

/-! ### Section 2.2: Bisimulation (`prop:base-bisim`) -/

section Bisimulation

variable {L : Type u} {τ : Type v}

/-- A bisimulation between `L`-valued crisp Kripke models `M` and `K`. -/
structure IsBisimulation (M : KripkeModel.{u, v, w} L τ) (K : KripkeModel.{u, v, w'} L τ)
    (Z : M.W → K.W → Prop) : Prop where
  /-- Atomic agreement across `Z`-related states. -/
  atom : ∀ {x : M.W} {y : K.W}, Z x y → ∀ p : τ, M.V p x = K.V p y
  /-- Forth condition. -/
  forth : ∀ {x x' : M.W} {y : K.W}, Z x y → M.R x x' → ∃ y' : K.W, K.R y y' ∧ Z x' y'
  /-- Back condition. -/
  back : ∀ {x : M.W} {y y' : K.W}, Z x y → K.R y y' → ∃ x' : M.W, M.R x x' ∧ Z x' y'

/-- Two pointed `L`-valued Kripke models `(M, x)` and `(K, y)` are bisimilar (`(M, x) ~ (K, y)`)
if some bisimulation relates `x` and `y`. -/
def Bisimilar (M : KripkeModel.{u, v, w} L τ) (x : M.W)
    (K : KripkeModel.{u, v, w'} L τ) (y : K.W) : Prop :=
  ∃ Z : M.W → K.W → Prop, IsBisimulation M K Z ∧ Z x y

/-- Construct a `Bisimilar` witness from a concrete bisimulation relation `Z`. -/
theorem Bisimilar.of_isBisimulation {M : KripkeModel.{u, v, w} L τ} {x : M.W}
    {K : KripkeModel.{u, v, w'} L τ} {y : K.W} {Z : M.W → K.W → Prop}
    (hZ : IsBisimulation M K Z) (hxy : Z x y) : Bisimilar M x K y :=
  ⟨Z, hZ, hxy⟩

/-- Characterization of bisimilarity in terms of an witnessing bisimulation relation. -/
theorem bisimilar_iff {M : KripkeModel.{u, v, w} L τ} {x : M.W}
    {K : KripkeModel.{u, v, w'} L τ} {y : K.W} :
    Bisimilar M x K y ↔ ∃ Z : M.W → K.W → Prop, IsBisimulation M K Z ∧ Z x y := by
  rfl

theorem Bisimilar.refl (M : KripkeModel.{u, v, w} L τ) (x : M.W) : Bisimilar M x M x :=
  ⟨Eq, ⟨fun h _ ↦ h ▸ rfl, fun h hR ↦ ⟨_, h ▸ hR, rfl⟩, fun h hR ↦ ⟨_, h.symm ▸ hR, rfl⟩⟩, rfl⟩

theorem Bisimilar.symm {M : KripkeModel.{u, v, w} L τ} {x : M.W}
    {K : KripkeModel.{u, v, w'} L τ} {y : K.W} (h : Bisimilar M x K y) :
    Bisimilar K y M x := by
  rcases h with ⟨Z, hZ, hxy⟩
  exact ⟨fun b a ↦ Z a b,
    ⟨fun hba p ↦ (hZ.atom hba p).symm, fun hba hR ↦ hZ.back hba hR, fun hba hR ↦ hZ.forth hba hR⟩,
    hxy⟩

theorem Bisimilar.trans {M₁ : KripkeModel.{u, v, w} L τ} {x₁ : M₁.W}
    {M₂ : KripkeModel.{u, v, w'} L τ} {x₂ : M₂.W}
    {M₃ : KripkeModel.{u, v, w'} L τ} {x₃ : M₃.W}
    (h₁₂ : Bisimilar M₁ x₁ M₂ x₂) (h₂₃ : Bisimilar M₂ x₂ M₃ x₃) :
    Bisimilar M₁ x₁ M₃ x₃ := by
  rcases h₁₂ with ⟨Z₁, hZ₁, h₁⟩
  rcases h₂₃ with ⟨Z₂, hZ₂, h₂⟩
  refine ⟨fun a c ↦ ∃ b, Z₁ a b ∧ Z₂ b c, ⟨?_, ?_, ?_⟩, ⟨x₂, h₁, h₂⟩⟩
  · rintro a c ⟨b, hab, hbc⟩ p
    exact (hZ₁.atom hab p).trans (hZ₂.atom hbc p)
  · rintro a a' c ⟨b, hab, hbc⟩ hR
    rcases hZ₁.forth hab hR with ⟨b', hb', ha'b'⟩
    rcases hZ₂.forth hbc hb' with ⟨c', hc', hb'c'⟩
    exact ⟨c', hc', b', ha'b', hb'c'⟩
  · rintro a c c' ⟨b, hab, hbc⟩ hR
    rcases hZ₂.back hbc hR with ⟨b', hb', hb'c'⟩
    rcases hZ₁.back hab hb' with ⟨a', ha', ha'b'⟩
    exact ⟨a', ha', b', ha'b', hb'c'⟩

theorem KripkeIso.bisimilar {M : KripkeModel.{u, v, w} L τ} {K : KripkeModel.{u, v, w'} L τ}
    (e : KripkeIso M K) (x : M.W) : Bisimilar M x K (e x) := by
  refine ⟨fun a b ↦ e a = b, ⟨?_, ?_, ?_⟩, rfl⟩
  · rintro a b rfl p
    exact (e.map_val p a).symm
  · rintro a a' b rfl hR
    exact ⟨e a', e.map_rel_iff.mpr hR, rfl⟩
  · rintro a b b' rfl hR
    refine ⟨e.symm b', ?_, e.apply_symm_apply b'⟩
    rw [← e.map_rel_iff, e.apply_symm_apply]
    exact hR

/-- **Proposition 1 (`prop:base-bisim`, `main.tex:514-531`)**: `FML_L` is strongly invariant under
bisimulation: bisimilar pointed models assign identical exact truth values to every
`FML_L(τ)`-formula. -/
theorem fml_bisimulation_invariant [HeytingAlgebra L] [Finite L]
    {M : KripkeModel.{u, v, w} L τ} {x : M.W}
    {K : KripkeModel.{u, v, w'} L τ} {y : K.W}
    (h : Bisimilar M x K y) (φ : Formula L τ) :
    φ.eval M x = φ.eval K y := by
  rcases h with ⟨Z, hZ, hxy⟩
  induction φ generalizing x y with
  | var p => exact hZ.atom hxy p
  | bot => rfl
  | top => rfl
  | and _ _ ih₁ ih₂ => simp only [Formula.eval_and, ih₁ hxy, ih₂ hxy]
  | or _ _ ih₁ ih₂ => simp only [Formula.eval_or, ih₁ hxy, ih₂ hxy]
  | imp _ _ ih₁ ih₂ => simp only [Formula.eval_imp, ih₁ hxy, ih₂ hxy]
  | test _ _ ih => simp only [Formula.eval_test, ih hxy]
  | box ψ ih =>
    simp only [Formula.eval_box]
    apply boxVal_congr_set
    ext a
    constructor
    · rintro ⟨x', hx', rfl⟩
      rcases hZ.forth hxy hx' with ⟨y', hy', h'⟩
      exact ⟨y', hy', (ih h').symm⟩
    · rintro ⟨y', hy', rfl⟩
      rcases hZ.back hxy hy' with ⟨x', hx', h'⟩
      exact ⟨x', hx', ih h'⟩

end Bisimulation

/-! ### Section 2.2: Compactness of `FML_L` via ultraproducts (`prop:base-compact`) -/

section Compactness

variable {L : Type u} [HeytingAlgebra L] [Finite L] {τ : Type v}

/-- Every function `c : I → L` into a finite type `L` is almost-everywhere constant along any
ultrafilter `𝒰` on `I`. -/
private theorem exists_ultrafilter_const {I : Type*} {α : Type*} [Finite α]
    (𝒰 : Ultrafilter I) (c : I → α) :
    ∃ a : α, ∀ᶠ i in 𝒰, c i = a :=
  Ultrafilter.eventually_exists_iff.mp (Filter.Eventually.of_forall fun i ↦ ⟨c i, rfl⟩)

private noncomputable def ultraVal {I : Type*} {α : Type*} [Finite α]
    (𝒰 : Ultrafilter I) (c : I → α) : α :=
  (exists_ultrafilter_const 𝒰 c).choose

private theorem ultraVal_spec {I : Type*} {α : Type*} [Finite α]
    (𝒰 : Ultrafilter I) (c : I → α) :
    ∀ᶠ i in 𝒰, c i = ultraVal 𝒰 c :=
  (exists_ultrafilter_const 𝒰 c).choose_spec

private theorem ultraVal_eq_iff {I : Type*} {α : Type*} [Finite α]
    (𝒰 : Ultrafilter I) (c : I → α) (a : α) :
    ultraVal 𝒰 c = a ↔ ∀ᶠ i in 𝒰, c i = a := by
  constructor
  · rintro rfl
    exact ultraVal_spec 𝒰 c
  · intro h
    have hboth := (ultraVal_spec 𝒰 c).and h
    rcases Filter.Eventually.exists hboth with ⟨i, hi₁, hi₂⟩
    exact hi₁.symm.trans hi₂

/-- The unquotiented ultraproduct of a family of `L`-valued crisp Kripke models over a finite
Heyting algebra `L`. -/
private noncomputable def ultraproductModel {I : Type*}
    (M : I → KripkeModel.{u, v, w} L τ) (𝒰 : Ultrafilter I) :
    KripkeModel.{u, v, _} L τ where
  W := ∀ i : I, (M i).W
  nonempty := ⟨fun i ↦ Classical.arbitrary (M i).W⟩
  R f g := ∀ᶠ i in 𝒰, (M i).R (f i) (g i)
  V p f := ultraVal 𝒰 (fun i ↦ (M i).V p (f i))

/-- Łoś's theorem for `FML_L` on the ultraproduct of `L`-valued Kripke models. -/
private theorem eval_ultraproduct {I : Type*}
    (M : I → KripkeModel.{u, v, w} L τ) (𝒰 : Ultrafilter I)
    (φ : Formula L τ) (f : (ultraproductModel M 𝒰).W) :
    φ.eval (ultraproductModel M 𝒰) f = ultraVal 𝒰 (fun i ↦ φ.eval (M i) (f i)) := by
  induction φ generalizing f with
  | var p => rfl
  | bot =>
    symm
    rw [ultraVal_eq_iff]
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  | top =>
    symm
    rw [ultraVal_eq_iff]
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    symm
    rw [ultraVal_eq_iff]
    filter_upwards [ultraVal_spec 𝒰 (fun i ↦ φ₁.eval (M i) (f i)),
      ultraVal_spec 𝒰 (fun i ↦ φ₂.eval (M i) (f i))] with i h₁ h₂
    simp only [Formula.eval_and, ih₁, ih₂, h₁, h₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    symm
    rw [ultraVal_eq_iff]
    filter_upwards [ultraVal_spec 𝒰 (fun i ↦ φ₁.eval (M i) (f i)),
      ultraVal_spec 𝒰 (fun i ↦ φ₂.eval (M i) (f i))] with i h₁ h₂
    simp only [Formula.eval_or, ih₁, ih₂, h₁, h₂]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    symm
    rw [ultraVal_eq_iff]
    filter_upwards [ultraVal_spec 𝒰 (fun i ↦ φ₁.eval (M i) (f i)),
      ultraVal_spec 𝒰 (fun i ↦ φ₂.eval (M i) (f i))] with i h₁ h₂
    simp only [Formula.eval_imp, ih₁, ih₂, h₁, h₂]
  | test ℓ φ₁ ih =>
    symm
    rw [ultraVal_eq_iff]
    filter_upwards [ultraVal_spec 𝒰 (fun i ↦ φ₁.eval (M i) (f i))] with i h₁
    simp only [Formula.eval_test, ih, h₁]
  | box ψ ih =>
    classical
    simp only [Formula.eval_box]
    set a₀ := ultraVal 𝒰 (fun i ↦ boxVal (M i) (ψ.eval (M i)) (f i))
    have ha₀ : ∀ᶠ i in 𝒰, boxVal (M i) (ψ.eval (M i)) (f i) = a₀ :=
      ultraVal_spec 𝒰 (fun i ↦ boxVal (M i) (ψ.eval (M i)) (f i))
    apply le_antisymm
    · -- `boxVal M_𝒰 ≤ a₀`: stabilize the finite set of successor values along `𝒰`.
      let S : I → Finset L := fun i ↦
        (Set.toFinite { a : L | ∃ y : (M i).W, (M i).R (f i) y ∧ ψ.eval (M i) y = a }).toFinset
      have _ : Fintype L := Fintype.ofFinite L
      have _ : Finite (Finset L) := inferInstance
      obtain ⟨S₀, hS₀⟩ := exists_ultrafilter_const 𝒰 S
      have hS₀_inf : S₀.inf id = a₀ := by
        rcases Filter.Eventually.exists (hS₀.and ha₀) with ⟨i₀, hiS, hia⟩
        rw [← hiS, ← hia]
        rfl
      rw [← hS₀_inf, Finset.le_inf_iff]
      intro ℓ hℓ
      have hex : ∀ i : I, S i = S₀ →
          ∃ y : (M i).W, (M i).R (f i) y ∧ ψ.eval (M i) y = ℓ := by
        intro i hi
        have hmem : ℓ ∈ S i := hi ▸ hℓ
        exact (Set.Finite.mem_toFinset _).mp hmem
      let g : (ultraproductModel M 𝒰).W := fun i ↦
        if hi : S i = S₀ then (hex i hi).choose else Classical.arbitrary (M i).W
      have hgR : (ultraproductModel M 𝒰).R f g := by
        filter_upwards [hS₀] with i hi
        simp only [g, hi, ↓reduceDIte]
        exact (hex i hi).choose_spec.1
      have hgVal : ψ.eval (ultraproductModel M 𝒰) g = ℓ := by
        rw [ih g, ultraVal_eq_iff]
        filter_upwards [hS₀] with i hi
        simp only [g, hi, ↓reduceDIte]
        exact (hex i hi).choose_spec.2
      rw [← hgVal]
      exact boxVal_le hgR
    · -- `a₀ ≤ boxVal M_𝒰`: every `R_𝒰`-successor `g` satisfies `a₀ ≤ ⟦ψ⟧(g)`.
      rw [le_boxVal_iff]
      intro g hgR
      have hgVal : ∀ᶠ i in 𝒰, ψ.eval (M i) (g i) = ψ.eval (ultraproductModel M 𝒰) g := by
        rw [ih g]
        exact ultraVal_spec 𝒰 (fun i ↦ ψ.eval (M i) (g i))
      rcases Filter.Eventually.exists ((ha₀.and hgR).and hgVal) with ⟨i, ⟨hia, hiR⟩, hiv⟩
      rw [← hia, ← hiv]
      exact boxVal_le hiR

/-- **Proposition 2 (`prop:base-compact`, `main.tex:535-538`)**: Compactness of `FML_L`. If every
finite subset of `Γ ⊆ FML_L(τ)` is satisfiable at value `1`, then `Γ` is satisfiable at value `1`
(by an ultraproduct model). -/
theorem fml_compact (Γ : Set (Formula L τ))
    (hfin : ∀ Γ₀ : Finset (Formula L τ), (Γ₀ : Set (Formula L τ)) ⊆ Γ →
      ∃ (M : KripkeModel.{u, v, w} L τ) (x : M.W), ∀ φ ∈ Γ₀, M.Models φ x) :
    ∃ (M : KripkeModel.{u, v, max u v w} L τ) (x : M.W), ∀ φ ∈ Γ, M.Models φ x := by
  classical
  let I := { Γ₀ : Finset (Formula L τ) // (Γ₀ : Set (Formula L τ)) ⊆ Γ }
  let S : Set (Set I) := (fun φ ↦ { i : I | φ ∈ i.1 }) '' Γ
  have hFIP : ∀ T : Finset (Set I), (T : Set (Set I)) ⊆ S → (⋂₀ (T : Set (Set I))).Nonempty := by
    intro T hTS
    have hchoose : ∀ t : { s // s ∈ T }, ∃ φ ∈ Γ, { i : I | φ ∈ i.1 } = t.1 := by
      intro t
      exact hTS t.2
    let Γ₀ : Finset (Formula L τ) := T.attach.image fun t ↦ (hchoose t).choose
    have hΓ₀ : (Γ₀ : Set (Formula L τ)) ⊆ Γ := by
      intro φ hφ
      rw [Finset.mem_coe, Finset.mem_image] at hφ
      rcases hφ with ⟨t, _, rfl⟩
      exact (hchoose t).choose_spec.1
    refine ⟨⟨Γ₀, hΓ₀⟩, ?_⟩
    intro s hs
    have hmem : (hchoose ⟨s, hs⟩).choose ∈ Γ₀ :=
      Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩
    have heq : { i : I | (hchoose ⟨s, hs⟩).choose ∈ i.1 } = s := (hchoose ⟨s, hs⟩).choose_spec.2
    rw [← heq]
    exact hmem
  obtain ⟨𝒰, h𝒰⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hFIP
  let M : I → KripkeModel.{u, v, w} L τ := fun i ↦ (hfin i.1 i.2).choose
  let x : ∀ i : I, (M i).W := fun i ↦ (hfin i.1 i.2).choose_spec.choose
  have hx : ∀ (i : I) (φ : Formula L τ), φ ∈ i.1 → (M i).Models φ (x i) :=
    fun i ↦ (hfin i.1 i.2).choose_spec.choose_spec
  let x₀ : (ultraproductModel M 𝒰).W := x
  refine ⟨ultraproductModel M 𝒰, x₀, ?_⟩
  intro φ hφ
  rw [KripkeModel.models_iff, eval_ultraproduct, ultraVal_eq_iff]
  have hmem : { i : I | φ ∈ i.1 } ∈ 𝒰 := h𝒰 ⟨φ, hφ, rfl⟩
  filter_upwards [hmem] with i hi
  exact hx i φ hi

end Compactness

/-! ### Section 2.2: Tarski Union Property for `FML_L` (`prop:base-tup`) -/

section TarskiUnion

variable {L : Type u} [HeytingAlgebra L] [Finite L] {τ : Type v}

/-- **Proposition 3 (`prop:base-tup`, `main.tex:550-608`)**: Tarski Union Property for `FML_L`.
If `M` is the union of a countable increasing `FML_L`-elementary chain of submodels
`M_0 ≼_L M_1 ≼_L ⋯`, then `M_n ≼_L M` for every `n < ω`. -/
theorem fml_tarski_union_property (M : KripkeModel.{u, v, w} L τ)
    (W : ℕ → Set M.W) (hmono : Monotone W) (hne : ∀ n, (W n).Nonempty)
    (hcover : ⋃ n, W n = Set.univ)
    (helem : ∀ (n : ℕ) (x : (M.submodel (W n) (hne n)).W) (φ : Formula L τ),
      φ.eval (M.submodel (W n) (hne n)) x =
      φ.eval (M.submodel (W (n + 1)) (hne (n + 1))) ⟨x.1, hmono (Nat.le_succ n) x.2⟩) :
    ∀ (n : ℕ) (x : (M.submodel (W n) (hne n)).W) (φ : Formula L τ),
      φ.eval (M.submodel (W n) (hne n)) x = φ.eval M x.1 := by
  have helem_le : ∀ {i j : ℕ} (hij : i ≤ j) (x : (M.submodel (W i) (hne i)).W) (φ : Formula L τ),
      φ.eval (M.submodel (W i) (hne i)) x =
      φ.eval (M.submodel (W j) (hne j)) ⟨x.1, hmono hij x.2⟩ := by
    intro i j hij
    induction hij with
    | refl => intro _ _; rfl
    | @step k hik ih =>
      intro x φ
      rw [ih x φ, helem k ⟨x.1, hmono hik x.2⟩ φ]
  intro n x φ
  induction φ generalizing n x with
  | var _ | bot | top => rfl
  | and _ _ ih₁ ih₂ => simp only [Formula.eval_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [Formula.eval_or, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp only [Formula.eval_imp, ih₁, ih₂]
  | test _ _ ih => simp only [Formula.eval_test, ih]
  | box ψ ih =>
    simp only [Formula.eval_box]
    apply le_antisymm
    · -- `⟦□ψ⟧_{M_n}(x) ≤ ⟦□ψ⟧_M(x)`
      rw [le_boxVal_iff]
      intro y hxy
      have hyU : y ∈ ⋃ k, W k := hcover ▸ Set.mem_univ y
      rcases Set.mem_iUnion.mp hyU with ⟨k, hyk⟩
      let j := max n k
      have hnj : n ≤ j := le_max_left n k
      have hkj : k ≤ j := le_max_right n k
      have hx_eq := helem_le hnj x ψ.box
      simp only [Formula.eval_box] at hx_eq
      rw [hx_eq]
      have hle : boxVal (M.submodel (W j) (hne j)) (ψ.eval (M.submodel (W j) (hne j)))
          ⟨x.1, hmono hnj x.2⟩ ≤ ψ.eval (M.submodel (W j) (hne j)) ⟨y, hmono hkj hyk⟩ :=
        boxVal_le hxy
      rwa [ih j ⟨y, hmono hkj hyk⟩] at hle
    · -- `⟦□ψ⟧_M(x) ≤ ⟦□ψ⟧_{M_n}(x)`
      rw [le_boxVal_iff]
      intro y hxy
      rw [ih n y]
      exact boxVal_le hxy

end TarskiUnion

end Papers.arxiv_2608_08755
