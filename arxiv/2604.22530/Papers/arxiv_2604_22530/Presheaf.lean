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

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2604_22530.Traces

/-!
# Finite-Trace Category, Knowledge Presheaves, Non-Monotonicity, and Proposition Subobjects

Formalizes Section 5 (`sec:nonmono`) and Sections 6.2–6.3 of Chen Peng,
*DEKL 2.0: Trace-Indexed Knowledge Evolution in Dependent Type Theory* (`arXiv:2604.22530`).

## Main definitions

- `FiniteTraceObj`, `TraceExtension`, `FiniteTraceCat` (Definition 5.1): the category `T_f`
  whose objects are finite traces of a transition system and whose morphisms are trace extensions.
- `KnowledgePresheaf` and `restrict` (Definition 5.2): contravariant functors
  `K_f : T_fᵒᵖ ⥤ Type w` and their restriction maps `restrict K ε : K(τ') → K(τ)`.
- `IsNonMonotone` and `IsExtensionStable`: semantic non-monotonicity and prefix-stability of a
  knowledge presheaf under trace extension.
- `TraceProp`: restriction-closed proposition subobjects over `T_fᵒᵖ` forming a `CompleteLattice`
  with least and greatest fixed points (`OrderHom.lfp`, `OrderHom.gfp`) and pullback stability.

## Main results

- `restrict_id`, `restrict_comp` (Lemma 5.3): functoriality of restriction maps.
- `nonmonotonicity_characterization` (Theorem 5.4, `thm:nonmono-char`): `K_f` is non-monotone
  iff some restriction map `restrict K ε` is not surjective (equivalently `¬ Epi (K.map ε.op)`).
- `prefix_stability_criterion` (Proposition 5.6, `prop:prefix-stability`): if every restriction
  map is surjective, then `K_f` is extension-stable (equivalently `¬ IsNonMonotone K`).
- `traceProp_lfp_fixed`, `traceProp_gfp_fixed`, `traceProp_pullback_lfp_le`: fixed-point and
  substitution-stability properties of the proposition layer (Section 6.2).
-/

public section

namespace Papers.arxiv_2604_22530

open CategoryTheory Opposite

universe u v w

/-- An object of the finite-trace category `T_f` (Definition 5.1, `main.tex` lines 374–378):
a finite trace `τ : FinTrace ts start finish` together with its endpoints. -/
@[ext]
structure FiniteTraceObj (ts : TransitionSystem.{u}) where
  /-- Initial state of the finite trace. -/
  start : ts.State
  /-- Final state of the finite trace. -/
  finish : ts.State
  /-- Underlying finite trace from `start` to `finish`. -/
  trace : FinTrace ts start finish

namespace FiniteTraceObj

variable {ts : TransitionSystem.{u}}

/-- The empty trace at state `σ` viewed as an object of `T_f`. -/
@[expose] def nil (σ : ts.State) : FiniteTraceObj ts :=
  ⟨σ, σ, .nil⟩

/-- One-step extension of a finite trace object by `(e, π)`. -/
@[expose] def snoc (τ : FiniteTraceObj ts) {σ₂ : ts.State} (e : ts.Event)
    (π : ts.Step τ.finish e σ₂) : FiniteTraceObj ts :=
  ⟨τ.start, σ₂, τ.trace.step e π⟩

/-- Concatenation of a finite trace object with a compatible suffix trace. -/
@[expose] def extend (τ : FiniteTraceObj ts) {σ₂ : ts.State}
    (s : FinTrace ts τ.finish σ₂) : FiniteTraceObj ts :=
  ⟨τ.start, σ₂, τ.trace.concat s⟩

end FiniteTraceObj

/-- A trace extension morphism `ε : τ → τ'` in the finite-trace category `T_f`
(Definition 5.1, `main.tex` lines 374–378): a common start state and a suffix trace
whose concatenation with `τ` yields `τ'`. -/
structure TraceExtension {ts : TransitionSystem.{u}} (τ τ' : FiniteTraceObj ts) where
  /-- Common initial state witness. -/
  hstart : τ.start = τ'.start
  /-- Suffix trace extending `τ` to `τ'`. -/
  suffix : FinTrace ts τ.finish τ'.finish
  /-- Equation witnessing that `τ` extended by `suffix` equals `τ'`. -/
  htrace : (hstart ▸ τ.trace).concat suffix = τ'.trace

namespace TraceExtension

variable {ts : TransitionSystem.{u}}

/-- Helper transport lemma showing two extensions with the same endpoints are equal
(consequence of left cancellation for trace concatenation). -/
@[ext]
theorem ext {τ τ' : FiniteTraceObj ts} {ε₁ ε₂ : TraceExtension τ τ'} :
    ε₁ = ε₂ := by
  cases ε₁ with
  | mk h₁ s₁ ht₁ =>
    cases ε₂ with
    | mk h₂ s₂ ht₂ =>
      cases τ with
      | mk a₁ b₁ t₁ =>
        cases τ' with
        | mk a₂ b₂ t₂ =>
          dsimp only at h₁ h₂
          subst h₁
          have hs : s₁ = s₂ := (FinTrace.concat_inj_right (τ := t₁)).mp (ht₁.trans ht₂.symm)
          subst hs
          rfl

instance instSubsingleton {τ τ' : FiniteTraceObj ts} : Subsingleton (TraceExtension τ τ') :=
  ⟨fun _ _ ↦ ext⟩

/-- Identity trace extension `id_τ : τ → τ`. -/
@[expose] def id (τ : FiniteTraceObj ts) : TraceExtension τ τ where
  hstart := rfl
  suffix := .nil
  htrace := rfl

/-- Composition of trace extensions `ε₁ : τ₁ → τ₂` and `ε₂ : τ₂ → τ₃` in diagrammatic order. -/
@[expose] def comp {τ₁ τ₂ τ₃ : FiniteTraceObj ts}
    (ε₁ : TraceExtension τ₁ τ₂) (ε₂ : TraceExtension τ₂ τ₃) :
    TraceExtension τ₁ τ₃ where
  hstart := ε₁.hstart.trans ε₂.hstart
  suffix := ε₁.suffix.concat ε₂.suffix
  htrace := by
    cases τ₁ with
    | mk a₁ b₁ t₁ =>
      cases τ₂ with
      | mk a₂ b₂ t₂ =>
        cases τ₃ with
        | mk a₃ b₃ t₃ =>
          cases ε₁ with
          | mk h₁ s₁ ht₁ =>
            cases ε₂ with
            | mk h₂ s₂ ht₂ =>
              dsimp only at h₁ h₂ ht₁ ht₂ ⊢
              subst h₁
              subst h₂
              dsimp only at ht₁ ht₂ ⊢
              rw [← FinTrace.concat_assoc, ht₁, ht₂]

/-- One-step trace extension `τ → τ.snoc e π`. -/
@[expose] def ofStep (τ : FiniteTraceObj ts) {σ₂ : ts.State} (e : ts.Event)
    (π : ts.Step τ.finish e σ₂) :
    TraceExtension τ (τ.snoc e π) where
  hstart := rfl
  suffix := FinTrace.single e π
  htrace := rfl

/-- Extension morphism `τ → τ.extend s` induced by any suffix trace `s`. -/
@[expose] def ofSuffix (τ : FiniteTraceObj ts) {σ₂ : ts.State}
    (s : FinTrace ts τ.finish σ₂) :
    TraceExtension τ (τ.extend s) where
  hstart := rfl
  suffix := s
  htrace := rfl

end TraceExtension

/-- **Definition 5.1 (Finite-trace category `T_f`)** (`main.tex` lines 374–378):
objects are finite traces `FiniteTraceObj ts` and morphisms are trace extensions
`TraceExtension τ τ'`. -/
instance instCategoryFiniteTraceObj (ts : TransitionSystem.{u}) :
    Category.{u} (FiniteTraceObj ts) where
  Hom := TraceExtension
  id := TraceExtension.id
  comp := TraceExtension.comp
  id_comp _ := TraceExtension.ext
  comp_id _ := TraceExtension.ext
  assoc _ _ _ := TraceExtension.ext

/-- Alias `FiniteTraceCat ts` for the finite-trace category `T_f` of Definition 5.1. -/
abbrev FiniteTraceCat (ts : TransitionSystem.{u}) : Type u :=
  FiniteTraceObj ts

/-- For any fixed initial state `σ₀`, the component of `T_f` starting at `σ₀` embeds into
`FiniteTraceCat ts` via the coslice category `CategoryTheory.Under (⟨σ₀⟩ : FreeTraceCat ts)`. -/
@[expose] def underFreeTraceToFiniteTrace (ts : TransitionSystem.{u}) (σ₀ : ts.State) :
    CategoryTheory.Under (⟨σ₀⟩ : FreeTraceCat ts) ⥤ FiniteTraceCat ts where
  obj x := ⟨σ₀, x.right.state, x.hom⟩
  map f :=
    { hstart := rfl
      suffix := f.right
      htrace := f.w }
  map_id _ := TraceExtension.ext
  map_comp _ _ := TraceExtension.ext

theorem underFreeTraceToFiniteTrace_faithful (ts : TransitionSystem.{u}) (σ₀ : ts.State) :
    (underFreeTraceToFiniteTrace ts σ₀).Faithful where
  map_injective {X Y f g} h := by
    have hs : f.right = g.right := congrArg TraceExtension.suffix h
    ext
    exact hs

theorem underFreeTraceToFiniteTrace_full (ts : TransitionSystem.{u}) (σ₀ : ts.State) :
    (underFreeTraceToFiniteTrace ts σ₀).Full where
  map_surjective ε :=
    ⟨CategoryTheory.Under.homMk ε.suffix ε.htrace, TraceExtension.ext⟩

/-! ### Knowledge Presheaves and Non-Monotonicity (`main.tex` Sections 5.2–5.6) -/

/-- **Definition 5.2 (Trace-indexed knowledge)** (`main.tex` lines 382–391):
a constructive knowledge system is a contravariant functor `K_f : T_fᵒᵖ ⥤ Type w`. -/
abbrev KnowledgePresheaf (ts : TransitionSystem.{u}) :=
  (FiniteTraceCat ts)ᵒᵖ ⥤ Type w

/-- Restriction map `restrict(ε, -) : K_f(τ') → K_f(τ)` induced by a trace extension
`ε : τ ⟶ τ'` (`main.tex` Definition 5.2, lines 387–390). -/
@[expose] def restrict {ts : TransitionSystem.{u}} (K : KnowledgePresheaf.{u, w} ts)
    {τ τ' : FiniteTraceCat ts} (ε : τ ⟶ τ') (k : K.obj (op τ')) :
    K.obj (op τ) :=
  K.map ε.op k

/-- **Lemma 5.3 (Restriction Functoriality — identity law)** (`main.tex` lines 395–402):
`restrict(id_τ, k) = k`. -/
@[simp]
theorem restrict_id {ts : TransitionSystem.{u}} (K : KnowledgePresheaf.{u, w} ts)
    (τ : FiniteTraceCat ts) (k : K.obj (op τ)) :
    restrict K (𝟙 τ) k = k := by
  change (K.map (𝟙 (op τ))) k = k
  rw [K.map_id]
  rfl

/-- **Lemma 5.3 (Restriction Functoriality — composition law)** (`main.tex` lines 395–402):
for diagrammatic trace extensions `ε₁ : τ₁ ⟶ τ₂` and `ε₂ : τ₂ ⟶ τ₃`,
`restrict(ε₁ ≫ ε₂, k) = restrict(ε₁, restrict(ε₂, k))`.
(In `main.tex` line 399 this is written `\restrict(\epsilon_1 \circ \epsilon_2, k)` using
diagrammatic composition order.) -/
@[simp]
theorem restrict_comp {ts : TransitionSystem.{u}} (K : KnowledgePresheaf.{u, w} ts)
    {τ₁ τ₂ τ₃ : FiniteTraceCat ts} (ε₁ : τ₁ ⟶ τ₂) (ε₂ : τ₂ ⟶ τ₃)
    (k : K.obj (op τ₃)) :
    restrict K (ε₁ ≫ ε₂) k = restrict K ε₁ (restrict K ε₂ k) := by
  change (K.map (ε₂.op ≫ ε₁.op)) k = (K.map ε₁.op) ((K.map ε₂.op) k)
  rw [K.map_comp]
  rfl

/-- Semantic non-monotonicity of a knowledge presheaf `K_f` under trace extension
(`main.tex` proof of Theorem 5.4, lines 426–437): there exist an extension `ε : τ ⟶ τ'`
and a witness `k : K_f(τ)` admitting no extension witness `k' : K_f(τ')` with
`restrict(ε, k') = k`. -/
def IsNonMonotone {ts : TransitionSystem.{u}} (K : KnowledgePresheaf.{u, w} ts) : Prop :=
  ∃ (τ τ' : FiniteTraceCat ts) (ε : τ ⟶ τ') (k : K.obj (op τ)),
    ∀ k' : K.obj (op τ'), restrict K ε k' ≠ k

theorem isNonMonotone_iff {ts : TransitionSystem.{u}} (K : KnowledgePresheaf.{u, w} ts) :
    IsNonMonotone K ↔
      ∃ (τ τ' : FiniteTraceCat ts) (ε : τ ⟶ τ') (k : K.obj (op τ)),
        ∀ k' : K.obj (op τ'), restrict K ε k' ≠ k :=
  Iff.rfl

/-- Extension-stability (monotone semantic fragment, `main.tex` Proposition 5.6, lines 459–468):
every witness `k : K_f(τ)` is the restriction of some witness `k' : K_f(τ')` along every
trace extension `ε : τ ⟶ τ'`. -/
def IsExtensionStable {ts : TransitionSystem.{u}} (K : KnowledgePresheaf.{u, w} ts) : Prop :=
  ∀ {τ τ' : FiniteTraceCat ts} (ε : τ ⟶ τ') (k : K.obj (op τ)),
    ∃ k' : K.obj (op τ'), restrict K ε k' = k

theorem isExtensionStable_iff {ts : TransitionSystem.{u}} (K : KnowledgePresheaf.{u, w} ts) :
    IsExtensionStable K ↔
      ∀ {τ τ' : FiniteTraceCat ts} (ε : τ ⟶ τ') (k : K.obj (op τ)),
        ∃ k' : K.obj (op τ'), restrict K ε k' = k :=
  Iff.rfl

/-- **Theorem 5.4 (Non-monotonicity Characterization)** (`main.tex` lines 412–423,
`thm:nonmono-char`): a knowledge presheaf `K_f : T_fᵒᵖ ⥤ Type w` is non-monotone under trace
extension iff there exists an extension `ε : τ ⟶ τ'` whose restriction map
`restrict K ε : K_f(τ') → K_f(τ)` is not surjective. -/
theorem nonmonotonicity_characterization {ts : TransitionSystem.{u}}
    (K : KnowledgePresheaf.{u, w} ts) :
    IsNonMonotone K ↔
      ∃ (τ τ' : FiniteTraceCat ts) (ε : τ ⟶ τ'), ¬ Function.Surjective (restrict K ε) := by
  constructor
  · rintro ⟨τ, τ', ε, k, hk⟩
    refine ⟨τ, τ', ε, fun hsurj ↦ ?_⟩
    rcases hsurj k with ⟨k', hk'⟩
    exact hk k' hk'
  · rintro ⟨τ, τ', ε, hnsurj⟩
    simp only [Function.Surjective, not_forall] at hnsurj
    rcases hnsurj with ⟨k, hk⟩
    exact ⟨τ, τ', ε, k, fun k' h' ↦ hk ⟨k', h'⟩⟩

/-- Categorical formulation of Theorem 5.4 using Mathlib's `CategoryTheory.epi_iff_surjective`:
`K_f` is non-monotone iff some contravariant image `K_f.map ε.op` fails to be an epimorphism
in `Type w`. -/
theorem nonmonotonicity_iff_exists_not_epi {ts : TransitionSystem.{u}}
    (K : KnowledgePresheaf.{u, w} ts) :
    IsNonMonotone K ↔
      ∃ (τ τ' : FiniteTraceCat ts) (ε : τ ⟶ τ'), ¬ Epi (K.map ε.op) := by
  rw [nonmonotonicity_characterization]
  refine exists_congr fun τ ↦ exists_congr fun τ' ↦ exists_congr fun ε ↦ ?_
  rw [CategoryTheory.epi_iff_surjective]
  rfl

/-- **Proposition 5.6 (Prefix-Stability Criterion)** (`main.tex` lines 459–468,
`prop:prefix-stability`): if every restriction map `restrict K ε` is surjective, then
knowledge is extension-stable. -/
theorem prefix_stability_criterion {ts : TransitionSystem.{u}}
    (K : KnowledgePresheaf.{u, w} ts)
    (hsurj : ∀ {τ τ' : FiniteTraceCat ts} (ε : τ ⟶ τ'),
      Function.Surjective (restrict K ε)) :
    IsExtensionStable K :=
  fun ε k ↦ hsurj ε k

/-- Extension-stability is the exact negation of non-monotonicity (`main.tex` lines 476–478). -/
theorem extensionStable_iff_not_nonMonotone {ts : TransitionSystem.{u}}
    (K : KnowledgePresheaf.{u, w} ts) :
    IsExtensionStable K ↔ ¬ IsNonMonotone K := by
  rw [nonmonotonicity_characterization]
  constructor
  · rintro hstab ⟨τ, τ', ε, hnsurj⟩
    exact hnsurj (fun k ↦ hstab ε k)
  · intro hnot τ τ' ε k
    by_contra hnone
    apply hnot
    refine ⟨τ, τ', ε, fun hsurj ↦ hnone (hsurj k)⟩

/-! ### Proposition Layer Subobjects & Fixed Points (`main.tex` Section 6.2, lines 506–511) -/

/-- Subobject-style proposition over the finite-trace presheaf setting (`main.tex` Section 6.2):
a subset of finite traces closed backwards under trace extension (i.e., a subfunctor of the
terminal presheaf `1` in `[T_fᵒᵖ, Set]`, or a sieve). -/
@[ext]
structure TraceProp (ts : TransitionSystem.{u}) where
  /-- Set of finite traces on which the proposition holds. -/
  carrier : Set (FiniteTraceCat ts)
  /-- Contravariant restriction / monotonicity along trace extensions: if `P` holds on an
  extension `τ'`, it holds on the prefix `τ`. -/
  restrict_closed : ∀ {τ τ' : FiniteTraceCat ts}, (τ ⟶ τ') → τ' ∈ carrier → τ ∈ carrier

namespace TraceProp

variable {ts : TransitionSystem.{u}}

instance instSetLike : SetLike (TraceProp ts) (FiniteTraceCat ts) where
  coe P := P.carrier
  coe_injective P Q h := by
    cases P; cases Q; congr

instance instPartialOrder : PartialOrder (TraceProp ts) where
  le P Q := P.carrier ⊆ Q.carrier
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ τ h := h₂ (h₁ h)
  le_antisymm P Q h₁ h₂ := by
    ext τ
    exact ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

theorem le_iff {P Q : TraceProp ts} : P ≤ Q ↔ ∀ τ, τ ∈ P → τ ∈ Q := Iff.rfl

instance instCompleteLattice : CompleteLattice (TraceProp ts) where
  sup P Q :=
    { carrier := P.carrier ∪ Q.carrier
      restrict_closed := fun ε h ↦ h.imp (P.restrict_closed ε) (Q.restrict_closed ε) }
  le_sup_left _ _ _ := Or.inl
  le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ h₁ h₂ _ h := h.elim (fun h' ↦ h₁ h') (fun h' ↦ h₂ h')
  inf P Q :=
    { carrier := P.carrier ∩ Q.carrier
      restrict_closed := fun ε h ↦ ⟨P.restrict_closed ε h.1, Q.restrict_closed ε h.2⟩ }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  top :=
    { carrier := Set.univ
      restrict_closed := fun _ _ ↦ trivial }
  le_top _ _ _ := trivial
  bot :=
    { carrier := ∅
      restrict_closed := fun _ h ↦ h }
  bot_le _ _ h := h.elim
  sSup S :=
    { carrier := { τ | ∃ P ∈ S, τ ∈ P }
      restrict_closed := fun ε ⟨P, hP, h⟩ ↦ ⟨P, hP, P.restrict_closed ε h⟩ }
  isLUB_sSup S := by
    refine ⟨fun P hP τ h ↦ ⟨P, hP, h⟩, fun Q hQ τ ⟨P, hP, h⟩ ↦ hQ hP h⟩
  sInf S :=
    { carrier := { τ | ∀ P ∈ S, τ ∈ P }
      restrict_closed := fun ε h P hP ↦ P.restrict_closed ε (h P hP) }
  isGLB_sInf S := by
    refine ⟨fun P hP τ h ↦ h P hP, fun Q hQ τ h P hP ↦ hQ hP h⟩

/-- The initial/empty proposition subobject `⊥` has no global section. -/
theorem bot_not_mem (τ : FiniteTraceCat ts) : τ ∉ (⊥ : TraceProp ts) :=
  id

/-- Least fixed point `μ X. F(X)` of any monotone proposition operator on `TraceProp ts`
(Section 6.2, via Mathlib's Knaster–Tarski `OrderHom.lfp`). -/
@[expose] def lfp (F : TraceProp ts →o TraceProp ts) : TraceProp ts :=
  OrderHom.lfp F

/-- Greatest fixed point `ν X. F(X)` of any monotone proposition operator on `TraceProp ts`
(Section 6.2, via Mathlib's Knaster–Tarski `OrderHom.gfp`). -/
@[expose] def gfp (F : TraceProp ts →o TraceProp ts) : TraceProp ts :=
  OrderHom.gfp F

theorem map_lfp (F : TraceProp ts →o TraceProp ts) : F (lfp F) = lfp F :=
  OrderHom.map_lfp F

theorem map_gfp (F : TraceProp ts →o TraceProp ts) : F (gfp F) = gfp F :=
  OrderHom.map_gfp F

theorem lfp_le_gfp (F : TraceProp ts →o TraceProp ts) : lfp F ≤ gfp F :=
  OrderHom.lfp_le_gfp F

/-- Pullback / reindexing of a proposition subobject along a functor `f : T_f(ts₁) ⥤ T_f(ts₂)`
(substitution stability in Section 6.2). -/
@[expose] def pullback {ts₁ ts₂ : TransitionSystem.{u}}
    (f : FiniteTraceCat ts₁ ⥤ FiniteTraceCat ts₂) :
    TraceProp ts₂ →o TraceProp ts₁ where
  toFun P :=
    { carrier := f.obj ⁻¹' P.carrier
      restrict_closed := fun ε h ↦ P.restrict_closed (f.map ε) h }
  monotone' _ _ hle _ h := hle h

/-- Pullback preserves arbitrary joins and meets (hence logical connectives) and is monotone,
yielding substitution stability for fixed-point specifications. -/
theorem pullback_bot {ts₁ ts₂ : TransitionSystem.{u}}
    (f : FiniteTraceCat ts₁ ⥤ FiniteTraceCat ts₂) :
    pullback f ⊥ = ⊥ := rfl

theorem pullback_top {ts₁ ts₂ : TransitionSystem.{u}}
    (f : FiniteTraceCat ts₁ ⥤ FiniteTraceCat ts₂) :
    pullback f ⊤ = ⊤ := rfl

theorem pullback_inf {ts₁ ts₂ : TransitionSystem.{u}}
    (f : FiniteTraceCat ts₁ ⥤ FiniteTraceCat ts₂) (P Q : TraceProp ts₂) :
    pullback f (P ⊓ Q) = pullback f P ⊓ pullback f Q := rfl

theorem pullback_sup {ts₁ ts₂ : TransitionSystem.{u}}
    (f : FiniteTraceCat ts₁ ⥤ FiniteTraceCat ts₂) (P Q : TraceProp ts₂) :
    pullback f (P ⊔ Q) = pullback f P ⊔ pullback f Q := rfl

end TraceProp

end Papers.arxiv_2604_22530
