module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Tay, Harsh Beohar, Charles Grellois,
   "A coalgebraic higher-order modal fixed-point logic", arXiv:2607.19160,
   https://arxiv.org/abs/2607.19160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19160.Typing
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Order.Hom.Order
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.UpperLower.Basic

/-!
# Coalgebraic Semantics of Higher-Order Modal Fixed-Point Logic

This module formalizes the coalgebraic semantics of $\mathsf{HFL}_{\mathrm{Mod}}^{\mathbb{B}}$
from Section 2 of Tay, Beohar, and Grellois, *A coalgebraic higher-order modal fixed-point logic*
(`arXiv:2607.19160`, `main.tex:322-369`, `430-451`).

## Main definitions

- `PointedCoalgebra`: pointed $F$-coalgebra `((S, σ), s₀)` on
  `CategoryTheory.Endofunctor.Coalgebra`.
- `contraHomPowFunctor`, `contraHomCoalgFunctor`, `PredicateLifting`, `MonotonePredicateLifting`:
  `n`-ary monotone predicate liftings as natural transformations
  $(\hom_{\mathbf{Set}}(-, \mathbb{B}))^n \Rightarrow \hom_{\mathbf{Set}}(F(-), \mathbb{B})$
  (`main.tex:324`).
- `SemDomain`: complete lattice semantic domains $S_{\tau}^{\mathbb{B}}$ (`main.tex:328-338`).
- `Env`, `denote`, `denoteClosed`, `Satisfies`: environments, denotational semantics
  $\llbracket \Gamma \vdash \varphi : \tau \rrbracket_{\mathbb{S}}^{\mathbb{B}}$, and
  satisfaction $\mathbb{S}, s \Vdash^{\mathbb{B}} \varphi$ (`defn_semantics`, `main.tex:340-369`).
- `upperSetOperator`, `upperSetPredicateLifting`: extension with upwards-closed modalities
  $[\varphi]_J$ for $J \in \mathbb{B}\!\uparrow$ (`main.tex:430-451`).

## Main results

- `denote_top`, `denote_bot`, `denote_var`, `denote_and`, `denote_or`, `denote_modal`,
  `denote_abs`, `denote_app`, `denote_mu`, `denote_nu`: exact semantic equations matching
  `defn_semantics` (`main.tex:343-367`).
- `denote_bigOr`: finite disjunction evaluates to the finite supremum in $S_{\bullet}^{\mathbb{B}}$.
- `upperSetOperator_apply`: exact semantics of $[\varphi]_J$ (`main.tex:445-449`).
-/

public section

namespace Papers.arxiv_2607_19160

open CategoryTheory

universe u v w

/-! ### Pointed Coalgebras and Monotone Predicate Liftings (`main.tex:322-326`) -/

/-- A pointed `F`-coalgebra consists of an `F`-coalgebra `(S, σ)` together with a designated
state `s₀ ∈ S` (`main.tex:322`). -/
@[ext]
structure PointedCoalgebra (F : Type u ⥤ Type u) where
  /-- The underlying `F`-coalgebra `(S, σ)`. -/
  coalg : Endofunctor.Coalgebra F
  /-- The designated initial state `s₀ ∈ S`. -/
  init : coalg.V

/-- The `n`-th Cartesian power of the contravariant representable functor `hom(-, B)` on `Type u`,
sending `S` to `Fin n → (S → B)` (`main.tex:324`). -/
@[expose]
def contraHomPowFunctor (B : Type v) (n : ℕ) : (Type u)ᵒᵖ ⥤ Type max u v where
  obj S := Fin n → (S.unop → B)
  map f := TypeCat.ofHom fun hs i s ↦ hs i (f.unop s)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The contravariant functor `hom(F(-), B)` on `Type u`, sending `S` to `F.obj S → B`
(`main.tex:324`). -/
@[expose]
def contraHomCoalgFunctor (F : Type u ⥤ Type u) (B : Type v) : (Type u)ᵒᵖ ⥤ Type max u v where
  obj S := F.obj S.unop → B
  map f := TypeCat.ofHom fun g t ↦ g (F.map f.unop t)
  map_id _ := by
    ext g t
    change g (F.map (𝟙 _) t) = g t
    rw [F.map_id]
    rfl
  map_comp f g := by
    ext h t
    change h (F.map (g.unop ≫ f.unop) t) = h (F.map f.unop (F.map g.unop t))
    rw [F.map_comp]
    rfl

/-- An `n`-ary predicate lifting for `F : Type u ⥤ Type u` with respect to `B` is a natural
transformation `(hom(-, B))^n ⟹ hom(F(-), B)` (`main.tex:324`). -/
abbrev PredicateLifting (F : Type u ⥤ Type u) (B : Type v) (n : ℕ) :=
  contraHomPowFunctor.{u, v} B n ⟶ contraHomCoalgFunctor F B

/-- Evaluate a predicate lifting at a carrier set `S`, tuple of predicates `hs`, and `t ∈ F S`. -/
@[expose]
def PredicateLifting.apply {F : Type u ⥤ Type u} {B : Type v} {n : ℕ}
    (ℓ : PredicateLifting F B n) (S : Type u) (hs : Fin n → (S → B)) (t : F.obj S) : B :=
  ℓ.app (Opposite.op S) hs t

/-- Construct a predicate lifting from its family of components and naturality equation. -/
@[expose]
def PredicateLifting.mk' {F : Type u ⥤ Type u} {B : Type v} {n : ℕ}
    (app : ∀ (S : Type u), (Fin n → (S → B)) → F.obj S → B)
    (nat : ∀ {S S' : Type u} (f : S → S') (hs : Fin n → (S' → B)) (t : F.obj S),
      app S (fun i s ↦ hs i (f s)) t = app S' hs (F.map (TypeCat.ofHom f) t)) :
    PredicateLifting F B n where
  app S := TypeCat.ofHom (app S.unop)
  naturality _ _ f := by
    ext hs
    funext t
    have hf : TypeCat.ofHom (fun s ↦ f.unop s) = f.unop := by ext; rfl
    change app _ (fun i s ↦ hs i (f.unop s)) t = app _ hs (F.map f.unop t)
    simpa [hf] using nat (fun s ↦ f.unop s) hs t

/-- Pointwise evaluation of a predicate lifting built with `PredicateLifting.mk'`. -/
theorem PredicateLifting.apply_mk' {F : Type u ⥤ Type u} {B : Type v} {n : ℕ}
    (app : ∀ (S : Type u), (Fin n → (S → B)) → F.obj S → B)
    (nat : ∀ {S S' : Type u} (f : S → S') (hs : Fin n → (S' → B)) (t : F.obj S),
      app S (fun i s ↦ hs i (f s)) t = app S' hs (F.map (TypeCat.ofHom f) t))
    (S : Type u) (hs : Fin n → (S → B)) (t : F.obj S) :
    (PredicateLifting.mk' app nat).apply S hs t = app S hs t := by
  rfl

/-- Naturality of a predicate lifting in pointwise form (`main.tex:324`). -/
theorem PredicateLifting.naturality_apply {F : Type u ⥤ Type u} {B : Type v} {n : ℕ}
    (ℓ : PredicateLifting F B n) {S S' : Type u} (f : S → S') (hs : Fin n → (S' → B))
    (t : F.obj S) :
    ℓ.apply S (fun i s ↦ hs i (f s)) t = ℓ.apply S' hs (F.map (TypeCat.ofHom f) t) := by
  have h := congrFun (congrArg (fun φ : _ ⟶ _ ↦ (φ : _ → _))
    (ℓ.naturality (TypeCat.ofHom f).op)) hs
  exact congrFun h t

/-- A monotone `n`-ary predicate lifting for `F` with respect to a preordered lattice `B`
(`main.tex:324`). -/
@[ext]
structure MonotonePredicateLifting (F : Type u ⥤ Type u) (B : Type v) [Preorder B] (n : ℕ) where
  /-- The underlying natural transformation `(hom(-, B))^n ⟹ hom(F(-), B)`. -/
  toPredicateLifting : PredicateLifting F B n
  /-- Pointwise monotonicity in all `n` predicate arguments. -/
  mono : ∀ (S : Type u) (f g : Fin n → (S → B)), (∀ i s, f i s ≤ g i s) →
    ∀ t : F.obj S, toPredicateLifting.apply S f t ≤ toPredicateLifting.apply S g t

/-- Evaluate a monotone predicate lifting at `(S, hs, t)`. -/
@[expose]
def MonotonePredicateLifting.apply {F : Type u ⥤ Type u} {B : Type v} [Preorder B] {n : ℕ}
    (ℓ : MonotonePredicateLifting F B n) (S : Type u) (hs : Fin n → (S → B)) (t : F.obj S) : B :=
  ℓ.toPredicateLifting.apply S hs t

theorem MonotonePredicateLifting.naturality_apply {F : Type u ⥤ Type u} {B : Type v} [Preorder B]
    {n : ℕ} (ℓ : MonotonePredicateLifting F B n) {S S' : Type u} (f : S → S')
    (hs : Fin n → (S' → B)) (t : F.obj S) :
    ℓ.apply S (fun i s ↦ hs i (f s)) t = ℓ.apply S' hs (F.map (TypeCat.ofHom f) t) :=
  ℓ.toPredicateLifting.naturality_apply f hs t

/-! ### Semantic Domains `S_τ^B` (`main.tex:328-338`) -/

/-- Recursive construction bundling each semantic domain `S_τ^B` together with its canonical
`CompleteLattice` structure (`main.tex:328-338`). -/
abbrev semDomainBundle (S : Type u) (B : Type v) [CompleteLattice B] :
    Ty → Σ α : Type max u v, CompleteLattice α
  | .base => ⟨S → B, inferInstance⟩
  | .arrow τ₁ τ₂ =>
    let d₁ := semDomainBundle S B τ₁
    let d₂ := semDomainBundle S B τ₂
    ⟨@OrderHom d₁.1 d₂.1 d₁.2.toPreorder d₂.2.toPreorder,
      @OrderHom.instCompleteLattice d₁.1 d₂.1 d₁.2.toPreorder d₂.2⟩

/-- The semantic domain `S_τ^B` of a type `τ`: `S_•^B = (S → B)` and
`S_{τ₁ → τ₂}^B = (S_{τ₁}^B →o S_{τ₂}^B)` (`main.tex:328-338`). -/
abbrev SemDomain (S : Type u) (B : Type v) [CompleteLattice B] (τ : Ty) : Type max u v :=
  (semDomainBundle S B τ).1

instance instCompleteLatticeSemDomain (S : Type u) (B : Type v) [CompleteLattice B] (τ : Ty) :
    CompleteLattice (SemDomain S B τ) :=
  (semDomainBundle S B τ).2

/-- Least fixed point `LFP_{S_τ^B}(f) = inf { u | f u ≤ u }` (`main.tex:335`). -/
def semLfp {S : Type u} {B : Type v} [CompleteLattice B] {τ : Ty} :
    (SemDomain S B τ →o SemDomain S B τ) →o SemDomain S B τ :=
  OrderHom.lfp

/-- Greatest fixed point `GFP_{S_τ^B}(f) = sup { u | u ≤ f u }` (`main.tex:335`). -/
def semGfp {S : Type u} {B : Type v} [CompleteLattice B] {τ : Ty} :
    (SemDomain S B τ →o SemDomain S B τ) →o SemDomain S B τ :=
  OrderHom.gfp

/-! ### Environments and Coalgebraic Semantics (`defn_semantics`, `main.tex:340-369`) -/

/-- Variable environments `⟦Γ⟧_S^B`: dependent assignments sending each `(X : τ) ∈ Γ` to an
element of `S_τ^B`, ordered pointwise (`defn_semantics`, `main.tex:341`). -/
@[expose]
def Env (S : Type u) (B : Type v) [CompleteLattice B] {Var : Type w} (Γ : Ctx Var) :
    Type max u v w :=
  ∀ (X : Var) (τ : Ty), Γ X = some τ → SemDomain S B τ

instance instPartialOrderEnv (S : Type u) (B : Type v) [CompleteLattice B]
    {Var : Type w} (Γ : Ctx Var) : PartialOrder (Env S B Γ) where
  le η₁ η₂ := ∀ X τ h, η₁ X τ h ≤ η₂ X τ h
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ X τ h := le_trans (h₁₂ X τ h) (h₂₃ X τ h)
  le_antisymm _ _ h₁₂ h₂₁ := by
    funext X τ h
    exact le_antisymm (h₁₂ X τ h) (h₂₁ X τ h)

/-- The unique empty environment `η_∅ ∈ ⟦∅⟧_S^B` (`main.tex:368`). -/
def Env.empty {S : Type u} {B : Type v} [CompleteLattice B] {Var : Type w} :
    Env S B (∅ : Ctx Var) :=
  fun _ _ h ↦ by simp at h

/-- Environment update `η[X ↦ v] ∈ ⟦Γ, X : τ⟧_S^B` (`main.tex:359-360`). -/
def Env.update {S : Type u} {B : Type v} [CompleteLattice B] {Var : Type w} [DecidableEq Var]
    {Γ : Ctx Var} (η : Env S B Γ) (X : Var) (τ : Ty) (v : SemDomain S B τ) :
    Env S B (Γ.extend X τ) :=
  fun Y τ' hY ↦
    if hYX : Y = X then
      have hτ : τ = τ' := by
        subst hYX
        rw [Ctx.extend_apply_self] at hY
        exact Option.some.inj hY
      hτ ▸ v
    else
      η Y τ' (by rwa [Ctx.extend_apply_of_ne _ _ hYX] at hY)

@[simp]
theorem Env.update_self {S : Type u} {B : Type v} [CompleteLattice B] {Var : Type w}
    [DecidableEq Var] {Γ : Ctx Var} (η : Env S B Γ) (X : Var) (τ : Ty) (v : SemDomain S B τ)
    (h : (Γ.extend X τ) X = some τ) :
    η.update X τ v X τ h = v := by
  simp [Env.update]

@[simp]
theorem Env.update_of_ne {S : Type u} {B : Type v} [CompleteLattice B] {Var : Type w}
    [DecidableEq Var] {Γ : Ctx Var} (η : Env S B Γ) {X Y : Var} (hYX : Y ≠ X)
    (τ τ' : Ty) (v : SemDomain S B τ) (h : (Γ.extend X τ) Y = some τ') :
    η.update X τ v Y τ' h = η Y τ' (by rwa [Ctx.extend_apply_of_ne _ _ hYX] at h) := by
  simp [Env.update, hYX]

theorem Env.update_mono {S : Type u} {B : Type v} [CompleteLattice B] {Var : Type w}
    [DecidableEq Var] {Γ : Ctx Var} {η₁ η₂ : Env S B Γ} {X : Var} {τ : Ty}
    {v₁ v₂ : SemDomain S B τ} (hη : η₁ ≤ η₂) (hv : v₁ ≤ v₂) :
    η₁.update X τ v₁ ≤ η₂.update X τ v₂ := by
  intro Y τ' hY
  by_cases hYX : Y = X
  · subst hYX
    have hτ : τ = τ' := by
      rw [Ctx.extend_apply_self] at hY
      exact Option.some.inj hY
    subst hτ
    simpa [Env.update] using hv
  · simp only [Env.update, hYX, ↓reduceDIte]
    exact hη Y τ' _

/-- Bound-variable valuation stacks for canonical locally nameless derivations. -/
@[expose]
def BEnv (S : Type u) (B : Type v) [CompleteLattice B] (Δ : List Ty) : Type max u v :=
  ∀ (i : ℕ) (τ : Ty), Δ[i]? = some τ → SemDomain S B τ

instance instPartialOrderBEnv (S : Type u) (B : Type v) [CompleteLattice B] (Δ : List Ty) :
    PartialOrder (BEnv S B Δ) where
  le ρ₁ ρ₂ := ∀ i τ h, ρ₁ i τ h ≤ ρ₂ i τ h
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ i τ h := le_trans (h₁₂ i τ h) (h₂₃ i τ h)
  le_antisymm _ _ h₁₂ h₂₁ := by
    funext i τ h
    exact le_antisymm (h₁₂ i τ h) (h₂₁ i τ h)

/-- Empty bound-variable stack. -/
def BEnv.nil {S : Type u} {B : Type v} [CompleteLattice B] : BEnv S B [] :=
  fun _ _ h ↦ by simp at h

/-- Push a new innermost bound variable value onto the stack. -/
def BEnv.cons {S : Type u} {B : Type v} [CompleteLattice B] {Δ : List Ty} {τ : Ty}
    (v : SemDomain S B τ) (ρ : BEnv S B Δ) : BEnv S B (τ :: Δ) :=
  fun i τ' hI ↦
    match i, hI with
    | 0, h0 =>
      have hτ : τ = τ' := Option.some.inj (by simpa using h0)
      hτ ▸ v
    | j + 1, hj => ρ j τ' (by simpa using hj)

theorem BEnv.cons_mono {S : Type u} {B : Type v} [CompleteLattice B] {Δ : List Ty} {τ : Ty}
    {v₁ v₂ : SemDomain S B τ} {ρ₁ ρ₂ : BEnv S B Δ} (hv : v₁ ≤ v₂) (hρ : ρ₁ ≤ ρ₂) :
    BEnv.cons v₁ ρ₁ ≤ BEnv.cons v₂ ρ₂ := by
  intro i τ' hI
  cases i with
  | zero =>
    have hτ : τ = τ' := Option.some.inj (by simpa using hI)
    subst hτ
    exact hv
  | succ j =>
    exact hρ j τ' (by simpa using hI)

/-- Append a bound variable value at the outermost tail of the stack. -/
def BEnv.snoc {S : Type u} {B : Type v} [CompleteLattice B] {Δ : List Ty} {τ : Ty}
    (ρ : BEnv S B Δ) (v : SemDomain S B τ) : BEnv S B (Δ ++ [τ]) :=
  fun i τ' hI ↦
    if hlt : i < Δ.length then
      ρ i τ' (by rwa [List.getElem?_append_left hlt] at hI)
    else
      have heq : i = Δ.length := by
        have hlt' : i < (Δ ++ [τ]).length := (List.getElem?_eq_some_iff.mp hI).1
        simp only [List.length_append, List.length_singleton] at hlt'
        omega
      have hτ : τ = τ' := by
        subst heq
        simpa using hI
      hτ ▸ v

theorem BEnv.snoc_nil {S : Type u} {B : Type v} [CompleteLattice B] {τ : Ty}
    (v : SemDomain S B τ) :
    BEnv.snoc (BEnv.nil : BEnv S B []) v = BEnv.cons v BEnv.nil := by
  funext i τ' hI
  cases i with
  | zero =>
    have hτ : τ = τ' := Option.some.inj (by simpa using hI)
    subst hτ
    rfl
  | succ j => simp at hI

theorem BEnv.cons_snoc {S : Type u} {B : Type v} [CompleteLattice B] {Δ : List Ty}
    {τ₁ τ₂ : Ty} (v₁ : SemDomain S B τ₁) (ρ : BEnv S B Δ) (v₂ : SemDomain S B τ₂) :
    BEnv.cons v₁ (BEnv.snoc ρ v₂) = BEnv.snoc (BEnv.cons v₁ ρ) v₂ := by
  funext i τ' hI
  cases i with
  | zero =>
    have hτ : τ₁ = τ' := Option.some.inj (by simpa using hI)
    subst hτ
    simp [BEnv.cons, BEnv.snoc]
  | succ j =>
    by_cases hj : j < Δ.length
    · simp [BEnv.cons, BEnv.snoc, hj]
    · simp [BEnv.cons, BEnv.snoc, hj]

/-- Denotational semantics of a canonical derivation tree, packaged directly as a monotone map
(`OrderHom`) from environments `(Env S B Γ × BEnv S B Δ)` to `SemDomain S B τ`. -/
def denoteCanonDeriv {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    {Var : Type w} {Mod : Type*} {arity : Mod → ℕ}
    (coalg : Endofunctor.Coalgebra F)
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    {Γ : Ctx Var} {Δ : List Ty} {c : CanonFormula Var Mod arity} {τ : Ty} :
    CanonDeriv Γ Δ c τ → (Env coalg.V B Γ × BEnv coalg.V B Δ →o SemDomain coalg.V B τ)
  | .top _ => OrderHom.const _ ⊤
  | .bot _ => OrderHom.const _ ⊥
  | .fvar _ hX =>
    ⟨fun p ↦ p.1 _ _ hX, fun _ _ hp ↦ hp.1 _ _ hX⟩
  | .bvar hI =>
    ⟨fun p ↦ p.2 _ _ hI, fun _ _ hp ↦ hp.2 _ _ hI⟩
  | .and d₁ d₂ =>
    denoteCanonDeriv coalg interp d₁ ⊓ denoteCanonDeriv coalg interp d₂
  | .or d₁ d₂ =>
    denoteCanonDeriv coalg interp d₁ ⊔ denoteCanonDeriv coalg interp d₂
  | .modal (m := m) ds =>
    { toFun := fun p s ↦
        (interp m).apply coalg.V (fun i ↦ denoteCanonDeriv coalg interp (ds i) p) (coalg.str s)
      monotone' := fun _ _ hp s ↦
        (interp m).mono coalg.V _ _
          (fun i s' ↦ (denoteCanonDeriv coalg interp (ds i)).monotone hp s')
          (coalg.str s) }
  | .abs d =>
    { toFun := fun p ↦
        { toFun := fun v ↦ denoteCanonDeriv coalg interp d (p.1, BEnv.cons v p.2)
          monotone' := fun _ _ hv ↦
            (denoteCanonDeriv coalg interp d).monotone ⟨le_rfl, BEnv.cons_mono hv le_rfl⟩ }
      monotone' := fun _ _ hp _ ↦
        (denoteCanonDeriv coalg interp d).monotone ⟨hp.1, BEnv.cons_mono le_rfl hp.2⟩ }
  | .app d₁ d₂ =>
    { toFun := fun p ↦
        (denoteCanonDeriv coalg interp d₁ p) (denoteCanonDeriv coalg interp d₂ p)
      monotone' := fun p₁ p₂ hp ↦
        le_trans
          ((denoteCanonDeriv coalg interp d₁ p₁).monotone
            ((denoteCanonDeriv coalg interp d₂).monotone hp))
          ((denoteCanonDeriv coalg interp d₁).monotone hp (denoteCanonDeriv coalg interp d₂ p₂)) }
  | .mu d =>
    { toFun := fun p ↦ OrderHom.lfp
        { toFun := fun v ↦ denoteCanonDeriv coalg interp d (p.1, BEnv.cons v p.2)
          monotone' := fun _ _ hv ↦
            (denoteCanonDeriv coalg interp d).monotone ⟨le_rfl, BEnv.cons_mono hv le_rfl⟩ }
      monotone' := fun _ _ hp ↦ OrderHom.lfp.monotone fun _ ↦
        (denoteCanonDeriv coalg interp d).monotone ⟨hp.1, BEnv.cons_mono le_rfl hp.2⟩ }
  | .nu d =>
    { toFun := fun p ↦ OrderHom.gfp
        { toFun := fun v ↦ denoteCanonDeriv coalg interp d (p.1, BEnv.cons v p.2)
          monotone' := fun _ _ hv ↦
            (denoteCanonDeriv coalg interp d).monotone ⟨le_rfl, BEnv.cons_mono hv le_rfl⟩ }
      monotone' := fun _ _ hp ↦ OrderHom.gfp.monotone fun _ ↦
        (denoteCanonDeriv coalg interp d).monotone ⟨hp.1, BEnv.cons_mono le_rfl hp.2⟩ }

private theorem denoteCanonDeriv_cast {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    {Var : Type w} {Mod : Type*} {arity : Mod → ℕ}
    (coalg : Endofunctor.Coalgebra F)
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    {Γ : Ctx Var} {Δ : List Ty} {c₁ c₂ : CanonFormula Var Mod arity} {τ : Ty}
    (hc : c₁ = c₂) (d₁ : CanonDeriv Γ Δ c₁ τ) (d₂ : CanonDeriv Γ Δ c₂ τ)
    (p : Env coalg.V B Γ × BEnv coalg.V B Δ) :
    denoteCanonDeriv coalg interp d₁ p = denoteCanonDeriv coalg interp d₂ p := by
  subst hc
  rw [Subsingleton.elim d₁ d₂]

theorem denoteCanonDeriv_closeVar {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    {Var : Type w} [DecidableEq Var] {Mod : Type*} {arity : Mod → ℕ}
    (coalg : Endofunctor.Coalgebra F)
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    {Γ : Ctx Var} {X : Var} {τX : Ty} (hX : X ∉ Γ.dom)
    {Δ : List Ty} {c : CanonFormula Var Mod arity} {τ : Ty}
    (d : CanonDeriv (Γ.extend X τX) Δ c τ)
    (η : Env coalg.V B Γ) (ρ : BEnv coalg.V B Δ) (v : SemDomain coalg.V B τX) :
    denoteCanonDeriv coalg interp (d.closeVar hX) (η, BEnv.snoc ρ v) =
      denoteCanonDeriv coalg interp d (η.update X τX v, ρ) := by
  induction d with
  | top =>
    exact denoteCanonDeriv_cast coalg interp (CanonFormula.closeVar_top _ _)
      ((CanonDeriv.top _).closeVar hX) (CanonDeriv.top _) (η, BEnv.snoc ρ v)
  | bot =>
    exact denoteCanonDeriv_cast coalg interp (CanonFormula.closeVar_bot _ _)
      ((CanonDeriv.bot _).closeVar hX) (CanonDeriv.bot _) (η, BEnv.snoc ρ v)
  | fvar Δ' hY =>
    rename_i Y τY
    by_cases hYX : Y = X
    · subst hYX
      have hτ : τX = τY := by
        rw [Ctx.extend_apply_self] at hY
        exact Option.some.inj hY
      subst hτ
      have hc : (CanonFormula.fvar Y : CanonFormula Var Mod arity).closeVar Δ'.length Y =
          .bvar Δ'.length := by simp
      rw [denoteCanonDeriv_cast coalg interp hc _ (CanonDeriv.bvar (by simp)) (η, BEnv.snoc ρ v)]
      change (BEnv.snoc ρ v) Δ'.length τX (by simp) = (η.update Y τX v) Y τX hY
      simp [BEnv.snoc]
    · have hc : (CanonFormula.fvar Y : CanonFormula Var Mod arity).closeVar Δ'.length X =
          .fvar Y := by simp [hYX]
      have hY' : Γ Y = some τY := by rwa [Ctx.extend_apply_of_ne _ _ hYX] at hY
      rw [denoteCanonDeriv_cast coalg interp hc _ (CanonDeriv.fvar _ hY') (η, BEnv.snoc ρ v)]
      change η Y τY hY' = (η.update X τX v) Y τY hY
      simp [hYX]
  | bvar hI =>
    rename_i Δ' i τ'
    have hlt : i < Δ'.length := (List.getElem?_eq_some_iff.mp hI).1
    have hI' : (Δ' ++ [τX])[i]? = some τ' := by rwa [List.getElem?_append_left hlt]
    rw [denoteCanonDeriv_cast coalg interp (CanonFormula.closeVar_bvar _ _ _) _
      (CanonDeriv.bvar hI') (η, BEnv.snoc ρ v)]
    change (BEnv.snoc ρ v) i τ' hI' = ρ i τ' hI
    simp [BEnv.snoc, hlt]
  | and d₁ d₂ ih₁ ih₂ =>
    rw [denoteCanonDeriv_cast coalg interp (CanonFormula.closeVar_and _ _ _ _) _
      (CanonDeriv.and (d₁.closeVar hX) (d₂.closeVar hX)) (η, BEnv.snoc ρ v)]
    change denoteCanonDeriv coalg interp (d₁.closeVar hX) (η, BEnv.snoc ρ v) ⊓
        denoteCanonDeriv coalg interp (d₂.closeVar hX) (η, BEnv.snoc ρ v) =
      denoteCanonDeriv coalg interp d₁ (η.update X τX v, ρ) ⊓
        denoteCanonDeriv coalg interp d₂ (η.update X τX v, ρ)
    rw [ih₁, ih₂]
  | or d₁ d₂ ih₁ ih₂ =>
    rw [denoteCanonDeriv_cast coalg interp (CanonFormula.closeVar_or _ _ _ _) _
      (CanonDeriv.or (d₁.closeVar hX) (d₂.closeVar hX)) (η, BEnv.snoc ρ v)]
    change denoteCanonDeriv coalg interp (d₁.closeVar hX) (η, BEnv.snoc ρ v) ⊔
        denoteCanonDeriv coalg interp (d₂.closeVar hX) (η, BEnv.snoc ρ v) =
      denoteCanonDeriv coalg interp d₁ (η.update X τX v, ρ) ⊔
        denoteCanonDeriv coalg interp d₂ (η.update X τX v, ρ)
    rw [ih₁, ih₂]
  | modal ds ih =>
    rw [denoteCanonDeriv_cast coalg interp (CanonFormula.closeVar_modal _ _ _ _) _
      (CanonDeriv.modal fun i ↦ (ds i).closeVar hX) (η, BEnv.snoc ρ v)]
    funext s
    change (interp _).apply coalg.V
        (fun i ↦ denoteCanonDeriv coalg interp ((ds i).closeVar hX) (η, BEnv.snoc ρ v))
        (coalg.str s) =
      (interp _).apply coalg.V
        (fun i ↦ denoteCanonDeriv coalg interp (ds i) (η.update X τX v, ρ)) (coalg.str s)
    congr 1; funext i; exact ih i ρ
  | abs d' ih =>
    rw [denoteCanonDeriv_cast coalg interp (CanonFormula.closeVar_abs _ _ _ _) _
      (CanonDeriv.abs (d'.closeVar hX)) (η, BEnv.snoc ρ v)]
    ext u
    change denoteCanonDeriv coalg interp (d'.closeVar hX) (η, BEnv.cons u (BEnv.snoc ρ v)) =
      denoteCanonDeriv coalg interp d' (η.update X τX v, BEnv.cons u ρ)
    rw [BEnv.cons_snoc]
    exact ih (BEnv.cons u ρ)
  | app d₁ d₂ ih₁ ih₂ =>
    rw [denoteCanonDeriv_cast coalg interp (CanonFormula.closeVar_app _ _ _ _) _
      (CanonDeriv.app (d₁.closeVar hX) (d₂.closeVar hX)) (η, BEnv.snoc ρ v)]
    change (denoteCanonDeriv coalg interp (d₁.closeVar hX) (η, BEnv.snoc ρ v))
        (denoteCanonDeriv coalg interp (d₂.closeVar hX) (η, BEnv.snoc ρ v)) =
      (denoteCanonDeriv coalg interp d₁ (η.update X τX v, ρ))
        (denoteCanonDeriv coalg interp d₂ (η.update X τX v, ρ))
    rw [ih₁, ih₂]
  | mu d' ih =>
    rw [denoteCanonDeriv_cast coalg interp (CanonFormula.closeVar_mu _ _ _ _) _
      (CanonDeriv.mu (d'.closeVar hX)) (η, BEnv.snoc ρ v)]
    change OrderHom.lfp (denoteCanonDeriv coalg interp (.abs (d'.closeVar hX)) (η, BEnv.snoc ρ v)) =
      OrderHom.lfp (denoteCanonDeriv coalg interp (.abs d') (η.update X τX v, ρ))
    congr 1
    ext u
    change denoteCanonDeriv coalg interp (d'.closeVar hX) (η, BEnv.cons u (BEnv.snoc ρ v)) =
      denoteCanonDeriv coalg interp d' (η.update X τX v, BEnv.cons u ρ)
    rw [BEnv.cons_snoc]
    exact ih (BEnv.cons u ρ)
  | nu d' ih =>
    rw [denoteCanonDeriv_cast coalg interp (CanonFormula.closeVar_nu _ _ _ _) _
      (CanonDeriv.nu (d'.closeVar hX)) (η, BEnv.snoc ρ v)]
    change OrderHom.gfp (denoteCanonDeriv coalg interp (.abs (d'.closeVar hX)) (η, BEnv.snoc ρ v)) =
      OrderHom.gfp (denoteCanonDeriv coalg interp (.abs d') (η.update X τX v, ρ))
    congr 1
    ext u
    change denoteCanonDeriv coalg interp (d'.closeVar hX) (η, BEnv.cons u (BEnv.snoc ρ v)) =
      denoteCanonDeriv coalg interp d' (η.update X τX v, BEnv.cons u ρ)
    rw [BEnv.cons_snoc]
    exact ih (BEnv.cons u ρ)

/-- Denotational semantics `⟦Γ ⊢ φ : τ⟧_S^B : ⟦Γ⟧_S^B →o S_τ^B` of a typed HFL formula on an
`F`-coalgebra (`defn_semantics`, `main.tex:340-369`). -/
noncomputable def denote {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    {Var : Type w} [DecidableEq Var] [Infinite Var] {Mod : Type*} {arity : Mod → ℕ}
    (coalg : Endofunctor.Coalgebra F)
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    {Γ : Ctx Var} {φ : Formula Var Mod arity} {τ : Ty}
    (h : HasType Γ φ τ) :
    Env coalg.V B Γ →o SemDomain coalg.V B τ :=
  let d : CanonDeriv Γ [] φ.toCanon τ := Classical.choice (hasType_iff_nonempty_canonDeriv.mp h)
  { toFun := fun η ↦ denoteCanonDeriv coalg interp d (η, BEnv.nil)
    monotone' := fun _ _ hη ↦ (denoteCanonDeriv coalg interp d).monotone ⟨hη, le_rfl⟩ }

theorem denote_eq_denoteCanonDeriv {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    {Var : Type w} [DecidableEq Var] [Infinite Var] {Mod : Type*} {arity : Mod → ℕ}
    (coalg : Endofunctor.Coalgebra F)
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    {Γ : Ctx Var} {φ : Formula Var Mod arity} {τ : Ty}
    (h : HasType Γ φ τ) (d : CanonDeriv Γ [] φ.toCanon τ) (η : Env coalg.V B Γ) :
    denote coalg interp h η = denoteCanonDeriv coalg interp d (η, BEnv.nil) := by
  change denoteCanonDeriv coalg interp (Classical.choice (hasType_iff_nonempty_canonDeriv.mp h))
    (η, BEnv.nil) = denoteCanonDeriv coalg interp d (η, BEnv.nil)
  rw [Subsingleton.elim (Classical.choice (hasType_iff_nonempty_canonDeriv.mp h)) d]

theorem denote_congr {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    {Var : Type w} [DecidableEq Var] [Infinite Var] {Mod : Type*} {arity : Mod → ℕ}
    (coalg : Endofunctor.Coalgebra F)
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    {Γ : Ctx Var} {φ ψ : Formula Var Mod arity} {τ : Ty}
    (heq : φ = ψ) (hφ : HasType Γ φ τ) (hψ : HasType Γ ψ τ) (η : Env coalg.V B Γ) :
    denote coalg interp hφ η = denote coalg interp hψ η := by
  subst heq
  rfl

/-- Denotational semantics `⟦φ⟧_S^B = ⟦∅ ⊢ φ : τ⟧_S^B(η_∅)` of a closed formula (`main.tex:368`). -/
@[expose]
noncomputable def denoteClosed {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    {Var : Type w} [DecidableEq Var] [Infinite Var] {Mod : Type*} {arity : Mod → ℕ}
    (coalg : Endofunctor.Coalgebra F)
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    {φ : Formula Var Mod arity} {τ : Ty} (h : HasType ∅ φ τ) :
    SemDomain coalg.V B τ :=
  denote coalg interp h Env.empty

/-- Closed-formula denotation equals `denote` in the empty environment `Env.empty`. -/
theorem denoteClosed_eq {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    {Var : Type w} [DecidableEq Var] [Infinite Var] {Mod : Type*} {arity : Mod → ℕ}
    (coalg : Endofunctor.Coalgebra F)
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    {φ : Formula Var Mod arity} {τ : Ty} (h : HasType ∅ φ τ) :
    denoteClosed coalg interp h = denote coalg interp h Env.empty := by rfl

/-- Satisfaction relation `S, s ⊩^B φ ↔ ⟦φ⟧_S^B(s) = ⊤_B` (`main.tex:368`). -/
@[expose]
def Satisfies {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    {Var : Type w} [DecidableEq Var] [Infinite Var] {Mod : Type*} {arity : Mod → ℕ}
    (coalg : Endofunctor.Coalgebra F)
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    (s : coalg.V) {φ : Formula Var Mod arity} (h : HasType ∅ φ .base) : Prop :=
  denoteClosed coalg interp h s = ⊤

/-- Satisfaction `S, s ⊩^B φ` holds iff the closed denotation evaluates to `⊤_B` at `s`. -/
theorem satisfies_iff {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    {Var : Type w} [DecidableEq Var] [Infinite Var] {Mod : Type*} {arity : Mod → ℕ}
    (coalg : Endofunctor.Coalgebra F)
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    (s : coalg.V) {φ : Formula Var Mod arity} (h : HasType ∅ φ .base) :
    Satisfies coalg interp s h ↔ denoteClosed coalg interp h s = ⊤ := by rfl

/-! ### Semantic Equations (`defn_semantics`, `main.tex:343-367`) -/

section SemanticEquations

variable {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
variable {Var : Type w} [DecidableEq Var] [Infinite Var] {Mod : Type*} {arity : Mod → ℕ}
variable (coalg : Endofunctor.Coalgebra F)
variable (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))

theorem denote_top {Γ : Ctx Var} (h : HasType Γ (Formula.top : Formula Var Mod arity) .base)
    (η : Env coalg.V B Γ) :
    denote coalg interp h η = ⊤ := by
  rw [denote_eq_denoteCanonDeriv coalg interp h (by simpa using CanonDeriv.top (Γ := Γ) []) η,
    denoteCanonDeriv_cast coalg interp Formula.toCanon_top _ (CanonDeriv.top []) (η, BEnv.nil)]
  rfl

theorem denote_bot {Γ : Ctx Var} (h : HasType Γ (Formula.bot : Formula Var Mod arity) .base)
    (η : Env coalg.V B Γ) :
    denote coalg interp h η = ⊥ := by
  rw [denote_eq_denoteCanonDeriv coalg interp h (by simpa using CanonDeriv.bot (Γ := Γ) []) η,
    denoteCanonDeriv_cast coalg interp Formula.toCanon_bot _ (CanonDeriv.bot []) (η, BEnv.nil)]
  rfl

theorem denote_var {Γ : Ctx Var} {X : Var} {τ : Ty} (hX : Γ X = some τ)
    (h : HasType Γ (Formula.var X : Formula Var Mod arity) τ) (η : Env coalg.V B Γ) :
    denote coalg interp h η = η X τ hX := by
  rw [denote_eq_denoteCanonDeriv coalg interp h (by simpa using CanonDeriv.fvar [] hX) η,
    denoteCanonDeriv_cast coalg interp (Formula.toCanon_var X) _
      (CanonDeriv.fvar [] hX) (η, BEnv.nil)]
  rfl

theorem denote_and {Γ : Ctx Var} {φ ψ : Formula Var Mod arity}
    (hφ : HasType Γ φ .base) (hψ : HasType Γ ψ .base) (h : HasType Γ (φ.and ψ) .base)
    (η : Env coalg.V B Γ) :
    denote coalg interp h η = denote coalg interp hφ η ⊓ denote coalg interp hψ η := by
  obtain ⟨d₁⟩ := hasType_iff_nonempty_canonDeriv.mp hφ
  obtain ⟨d₂⟩ := hasType_iff_nonempty_canonDeriv.mp hψ
  rw [denote_eq_denoteCanonDeriv coalg interp h (by simpa using CanonDeriv.and d₁ d₂) η,
    denote_eq_denoteCanonDeriv coalg interp hφ d₁ η,
    denote_eq_denoteCanonDeriv coalg interp hψ d₂ η,
    denoteCanonDeriv_cast coalg interp (Formula.toCanon_and φ ψ) _
      (CanonDeriv.and d₁ d₂) (η, BEnv.nil)]
  rfl

theorem denote_or {Γ : Ctx Var} {φ ψ : Formula Var Mod arity}
    (hφ : HasType Γ φ .base) (hψ : HasType Γ ψ .base) (h : HasType Γ (φ.or ψ) .base)
    (η : Env coalg.V B Γ) :
    denote coalg interp h η = denote coalg interp hφ η ⊔ denote coalg interp hψ η := by
  obtain ⟨d₁⟩ := hasType_iff_nonempty_canonDeriv.mp hφ
  obtain ⟨d₂⟩ := hasType_iff_nonempty_canonDeriv.mp hψ
  rw [denote_eq_denoteCanonDeriv coalg interp h (by simpa using CanonDeriv.or d₁ d₂) η,
    denote_eq_denoteCanonDeriv coalg interp hφ d₁ η,
    denote_eq_denoteCanonDeriv coalg interp hψ d₂ η,
    denoteCanonDeriv_cast coalg interp (Formula.toCanon_or φ ψ) _
      (CanonDeriv.or d₁ d₂) (η, BEnv.nil)]
  rfl

theorem denote_modal {Γ : Ctx Var} {m : Mod} {args : Fin (arity m) → Formula Var Mod arity}
    (hargs : ∀ i, HasType Γ (args i) .base) (h : HasType Γ (Formula.modal m args) .base)
    (η : Env coalg.V B Γ) (s : coalg.V) :
    denote coalg interp h η s =
      (interp m).apply coalg.V (fun i ↦ denote coalg interp (hargs i) η) (coalg.str s) := by
  let ds : ∀ i, CanonDeriv Γ [] (args i).toCanon .base :=
    fun i ↦ Classical.choice (hasType_iff_nonempty_canonDeriv.mp (hargs i))
  rw [denote_eq_denoteCanonDeriv coalg interp h (by simpa using CanonDeriv.modal ds) η,
    denoteCanonDeriv_cast coalg interp (Formula.toCanon_modal m args) _
      (CanonDeriv.modal ds) (η, BEnv.nil)]
  rfl

theorem denote_abs {Γ : Ctx Var} {X : Var} {τ₁ τ₂ : Ty} {φ : Formula Var Mod arity}
    (hX : X ∉ Γ.dom) (hφ : HasType (Γ.extend X τ₁) φ τ₂)
    (h : HasType Γ (Formula.abs X τ₁ φ) (.arrow τ₁ τ₂))
    (η : Env coalg.V B Γ) (v : SemDomain coalg.V B τ₁) :
    (denote coalg interp h η) v =
      denote coalg interp hφ (η.update X τ₁ v) := by
  obtain ⟨d⟩ := hasType_iff_nonempty_canonDeriv.mp hφ
  have dAbs : CanonDeriv Γ [] (Formula.abs X τ₁ φ).toCanon (.arrow τ₁ τ₂) := by
    simpa using CanonDeriv.abs (d.closeVar (Δ := []) hX)
  rw [denote_eq_denoteCanonDeriv coalg interp h dAbs η,
    denoteCanonDeriv_cast coalg interp (Formula.toCanon_abs X τ₁ φ) dAbs
      (CanonDeriv.abs (d.closeVar (Δ := []) hX)) (η, BEnv.nil),
    denote_eq_denoteCanonDeriv coalg interp hφ d (η.update X τ₁ v)]
  change denoteCanonDeriv coalg interp (d.closeVar (Δ := []) hX) (η, BEnv.cons v BEnv.nil) = _
  rw [← BEnv.snoc_nil v]
  exact denoteCanonDeriv_closeVar coalg interp hX d η BEnv.nil v

theorem denote_app {Γ : Ctx Var} {φ ψ : Formula Var Mod arity} {τ₁ τ₂ : Ty}
    (hφ : HasType Γ φ (.arrow τ₁ τ₂)) (hψ : HasType Γ ψ τ₁)
    (h : HasType Γ (φ.app ψ) τ₂) (η : Env coalg.V B Γ) :
    denote coalg interp h η =
      (denote coalg interp hφ η) (denote coalg interp hψ η) := by
  obtain ⟨d₁⟩ := hasType_iff_nonempty_canonDeriv.mp hφ
  obtain ⟨d₂⟩ := hasType_iff_nonempty_canonDeriv.mp hψ
  rw [denote_eq_denoteCanonDeriv coalg interp h (by simpa using CanonDeriv.app d₁ d₂) η,
    denoteCanonDeriv_cast coalg interp (Formula.toCanon_app φ ψ) _
      (CanonDeriv.app d₁ d₂) (η, BEnv.nil),
    denote_eq_denoteCanonDeriv coalg interp hφ d₁ η,
    denote_eq_denoteCanonDeriv coalg interp hψ d₂ η]
  rfl

theorem denote_mu {Γ : Ctx Var} {X : Var} {τ : Ty} {φ : Formula Var Mod arity}
    (hX : X ∉ Γ.dom) (hφ : HasType (Γ.extend X τ) φ τ)
    (h : HasType Γ (Formula.mu X τ φ) τ) (η : Env coalg.V B Γ) :
    denote coalg interp h η =
      OrderHom.lfp (denote coalg interp (HasType.abs hX hφ) η) := by
  obtain ⟨d⟩ := hasType_iff_nonempty_canonDeriv.mp hφ
  have dMu : CanonDeriv Γ [] (Formula.mu X τ φ).toCanon τ := by
    simpa using CanonDeriv.mu (d.closeVar (Δ := []) hX)
  have dAbs : CanonDeriv Γ [] (Formula.abs X τ φ).toCanon (.arrow τ τ) := by
    simpa using CanonDeriv.abs (d.closeVar (Δ := []) hX)
  rw [denote_eq_denoteCanonDeriv coalg interp h dMu η,
    denoteCanonDeriv_cast coalg interp (Formula.toCanon_mu X τ φ) dMu
      (CanonDeriv.mu (d.closeVar (Δ := []) hX)) (η, BEnv.nil),
    denote_eq_denoteCanonDeriv coalg interp (HasType.abs hX hφ) dAbs η,
    denoteCanonDeriv_cast coalg interp (Formula.toCanon_abs X τ φ) dAbs
      (CanonDeriv.abs (d.closeVar (Δ := []) hX)) (η, BEnv.nil)]
  rfl

theorem denote_nu {Γ : Ctx Var} {X : Var} {τ : Ty} {φ : Formula Var Mod arity}
    (hX : X ∉ Γ.dom) (hφ : HasType (Γ.extend X τ) φ τ)
    (h : HasType Γ (Formula.nu X τ φ) τ) (η : Env coalg.V B Γ) :
    denote coalg interp h η =
      OrderHom.gfp (denote coalg interp (HasType.abs hX hφ) η) := by
  obtain ⟨d⟩ := hasType_iff_nonempty_canonDeriv.mp hφ
  have dNu : CanonDeriv Γ [] (Formula.nu X τ φ).toCanon τ := by
    simpa using CanonDeriv.nu (d.closeVar (Δ := []) hX)
  have dAbs : CanonDeriv Γ [] (Formula.abs X τ φ).toCanon (.arrow τ τ) := by
    simpa using CanonDeriv.abs (d.closeVar (Δ := []) hX)
  rw [denote_eq_denoteCanonDeriv coalg interp h dNu η,
    denoteCanonDeriv_cast coalg interp (Formula.toCanon_nu X τ φ) dNu
      (CanonDeriv.nu (d.closeVar (Δ := []) hX)) (η, BEnv.nil),
    denote_eq_denoteCanonDeriv coalg interp (HasType.abs hX hφ) dAbs η,
    denoteCanonDeriv_cast coalg interp (Formula.toCanon_abs X τ φ) dAbs
      (CanonDeriv.abs (d.closeVar (Δ := []) hX)) (η, BEnv.nil)]
  rfl

/-- Denotational semantics of a finite list disjunction `Formula.bigOr`. -/
theorem denote_bigOr {Γ : Ctx Var} {l : List (Formula Var Mod arity)}
    (hl : ∀ φ ∈ l, HasType Γ φ .base) (η : Env coalg.V B Γ) (s : coalg.V) :
    denote coalg interp (HasType.bigOr hl) η s =
      ⨆ (φ : {χ // χ ∈ l}), denote coalg interp (hl φ.1 φ.2) η s := by
  induction l with
  | nil =>
    have hbot : HasType Γ (Formula.bot : Formula Var Mod arity) .base := HasType.bot Γ
    have hEq := congrFun (denote_congr coalg interp Formula.bigOr_nil (HasType.bigOr hl) hbot η) s
    rw [hEq, denote_bot coalg interp hbot η]
    symm
    exact iSup_eq_bot.mpr fun ⟨_, hmem⟩ ↦ nomatch hmem
  | cons φ rest ih =>
    cases rest with
    | nil =>
      have hEq := congrFun
        (denote_congr coalg interp (Formula.bigOr_singleton φ)
          (HasType.bigOr hl) (hl φ (by simp)) η) s
      rw [hEq]
      apply le_antisymm
      · exact le_iSup (fun x : {χ // χ ∈ [φ]} ↦ denote coalg interp (hl x.1 x.2) η s)
          ⟨φ, by simp⟩
      · refine iSup_le fun ⟨χ, hχ⟩ ↦ ?_
        simp only [List.mem_singleton] at hχ
        subst hχ
        exact le_rfl
    | cons ψ tail =>
      have htail : ∀ χ ∈ ψ :: tail, HasType Γ χ .base :=
        fun χ hχ ↦ hl χ (List.mem_cons_of_mem _ hχ)
      have hor : HasType Γ (φ.or (Formula.bigOr (ψ :: tail))) .base :=
        HasType.or (hl φ (by simp)) (HasType.bigOr htail)
      have hEq := congrFun
        (denote_congr coalg interp (Formula.bigOr_cons_cons φ ψ tail)
          (HasType.bigOr hl) hor η) s
      rw [hEq, denote_or coalg interp (hl φ (by simp)) (HasType.bigOr htail) hor η]
      change denote coalg interp (hl φ (by simp)) η s ⊔
          denote coalg interp (HasType.bigOr htail) η s = _
      rw [ih htail]
      apply le_antisymm
      · refine sup_le ?_ (iSup_le fun ⟨χ, hχ⟩ ↦ ?_)
        · exact le_iSup (fun x : {χ // χ ∈ φ :: ψ :: tail} ↦ denote coalg interp (hl x.1 x.2) η s)
            ⟨φ, by simp⟩
        · exact le_iSup (fun x : {χ // χ ∈ φ :: ψ :: tail} ↦ denote coalg interp (hl x.1 x.2) η s)
            ⟨χ, List.mem_cons_of_mem _ hχ⟩
      · refine iSup_le fun ⟨χ, hχ⟩ ↦ ?_
        rcases List.mem_cons.mp hχ with rfl | hχ'
        · exact le_sup_left
        · exact le_sup_of_le_right
            (le_iSup (fun x : {χ // χ ∈ ψ :: tail} ↦ denote coalg interp (htail x.1 x.2) η s)
              ⟨χ, hχ'⟩)

end SemanticEquations

/-! ### PHFL Upwards-Closed Modality Extension Remark (`main.tex:430-451`) -/

/-- The monotone operator on `S → B` induced by an upwards-closed subset `J ∈ B↑`
(`main.tex:445-449`), sending `h` to `s ↦ if h s ∈ J then ⊤ else ⊥`. -/
noncomputable def upperSetOperator {S : Type u} {B : Type v} [CompleteLattice B]
    (J : Set B) (hJ : IsUpperSet J) : (S → B) →o (S → B) where
  toFun h s := @ite B (h s ∈ J) (Classical.propDecidable _) ⊤ ⊥
  monotone' h₁ h₂ hle s := by
    by_cases h1 : h₁ s ∈ J
    · have h2 : h₂ s ∈ J := hJ (hle s) h1
      simp [h1, h2]
    · simp [h1]

/-- Evaluation formula for the upwards-closed operator `[φ]_J` (`main.tex:445-449`). -/
theorem upperSetOperator_apply {S : Type u} {B : Type v} [CompleteLattice B]
    (J : Set B) (hJ : IsUpperSet J) (h : S → B) (s : S) [Decidable (h s ∈ J)] :
    upperSetOperator J hJ h s = if h s ∈ J then ⊤ else ⊥ := by
  change (@ite B (h s ∈ J) (Classical.propDecidable _) ⊤ ⊥) = if h s ∈ J then ⊤ else ⊥
  by_cases hmem : h s ∈ J <;> simp [hmem]

/-- Unary monotone predicate lifting for the identity functor corresponding to the upwards-closed
modality `[φ]_J` (`main.tex:430-451`). -/
noncomputable def upperSetPredicateLifting (B : Type v) [CompleteLattice B]
    (J : Set B) (hJ : IsUpperSet J) :
    MonotonePredicateLifting (𝟭 (Type u)) B 1 where
  toPredicateLifting := PredicateLifting.mk'
    (fun _ hs s ↦ upperSetOperator J hJ (hs 0) s)
    (fun _ _ _ ↦ rfl)
  mono _ _ _ hle s := (upperSetOperator J hJ).monotone (hle 0) s

end Papers.arxiv_2607_19160
