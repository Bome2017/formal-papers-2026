module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rabinovich, "Decidability of MSO
   Reparameterization over Countable Chains", arXiv:2605.18248,
   https://arxiv.org/abs/2605.18248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.PiLex
public import Mathlib.Order.Sigma
public import Mathlib.Order.Sum.Order
import Mathlib.Basic.Countable.Small
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Labelled Chains, MSO Logic, and Reparameterizations

Core definitions for the formalization of Alexander Rabinovich,
"Decidability of MSO Reparameterization over Countable Chains" (`arXiv:2605.18248`).

## Main definitions

- `Papers.arxiv_2605_18248.Chain`: `k`-labelled linear orders `(M, <, P_1, ..., P_k)`.
- `Papers.arxiv_2605_18248.CountableChain`: countable `k`-labelled chains.
- `Papers.arxiv_2605_18248.Chain.restrict`, `Chain.sum`, `Chain.sigmaSum`: subchains,
  concatenation, and generalized linear-order sums.
- `Papers.arxiv_2605_18248.ChainMSOFormula`: syntax and semantics of monadic second-order
  logic over `{<, P_1, ..., P_k}`, quantifier rank, reindexing, interval relativization,
  counting quantifiers, and lexicographic order formulas.
- `Papers.arxiv_2605_18248.definedRelation`, `MSODefinable`: MSO definability
  (Definition 2.1).
- `Papers.arxiv_2605_18248.IsReparameterization`, `IsBoundedPreimageReparam`:
  functional and non-functional `d`-dimensional reparameterizations (Definition 1.1).

## References

- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

universe u v w

/-! ### Labelled Chains -/

/-- A `k`-labelled chain `M = (carrier, <, P_1, ..., P_k)` consisting of a linear order
equipped with `k` unary predicates. -/
structure Chain (k : ℕ) where
  /-- The underlying domain of the chain. -/
  carrier : Type u
  /-- The linear order on `carrier`. -/
  linearOrder : LinearOrder carrier
  /-- The `k` unary (monadic) predicates labelling elements of the chain. -/
  pred : Fin k → carrier → Prop

/-- The linear order instance on the carrier of a `k`-chain. -/
instance instLinearOrderChainCarrier {k : ℕ} (M : Chain.{u} k) : LinearOrder M.carrier :=
  M.linearOrder

/-- A countable `k`-labelled chain. -/
structure CountableChain (k : ℕ) extends Chain.{0} k where
  /-- Countability of the underlying linear order. -/
  countable : Countable carrier

/-- Countability instance on the carrier of a countable `k`-chain. -/
instance instCountableCountableChainCarrier {k : ℕ} (M : CountableChain k) :
    Countable M.carrier :=
  M.countable

/-- An isomorphism of `k`-labelled chains: an order isomorphism preserving all `k` unary
predicates. -/
structure ChainEquiv {k : ℕ} (A : Chain.{u} k) (B : Chain.{v} k) where
  /-- The underlying order isomorphism. -/
  toOrderIso : A.carrier ≃o B.carrier
  /-- Preservation of every unary predicate `P_p`. -/
  map_pred : ∀ (p : Fin k) (x : A.carrier), B.pred p (toOrderIso x) ↔ A.pred p x

namespace ChainEquiv

/-- Reflexivity of chain isomorphism. -/
def refl {k : ℕ} (A : Chain.{u} k) : ChainEquiv A A where
  toOrderIso := OrderIso.refl A.carrier
  map_pred _ _ := Iff.rfl

/-- Symmetry of chain isomorphism. -/
def symm {k : ℕ} {A : Chain.{u} k} {B : Chain.{v} k} (e : ChainEquiv A B) : ChainEquiv B A where
  toOrderIso := e.toOrderIso.symm
  map_pred p y := by
    have h := e.map_pred p (e.toOrderIso.symm y)
    simpa using h.symm

/-- Transitivity of chain isomorphism. -/
def trans {k : ℕ} {A : Chain.{u} k} {B : Chain.{v} k} {C : Chain.{w} k}
    (e₁ : ChainEquiv A B) (e₂ : ChainEquiv B C) : ChainEquiv A C where
  toOrderIso := e₁.toOrderIso.trans e₂.toOrderIso
  map_pred p x := (e₂.map_pred p (e₁.toOrderIso x)).trans (e₁.map_pred p x)

end ChainEquiv

namespace Chain

/-- The induced subchain `M ↾ I` on a subset `I` of `M.carrier`. -/
@[expose]
def restrict {k : ℕ} (M : Chain.{u} k) (I : Set M.carrier) : Chain.{u} k where
  carrier := I
  linearOrder := inferInstance
  pred p x := M.pred p x.1

/-- The empty `k`-chain. -/
@[expose]
def empty (k : ℕ) : Chain.{0} k where
  carrier := Empty
  linearOrder := inferInstance
  pred _ x := x.elim

/-- A singleton `k`-chain whose unique element satisfies predicate `p` iff `label p = true`. -/
@[expose]
def singleton {k : ℕ} (label : Fin k → Bool) : Chain.{0} k where
  carrier := Unit
  linearOrder := inferInstance
  pred p _ := label p = true

/-- Binary concatenation `A + B` placing every element of `A` before every element of `B`. -/
@[expose]
def sum {k : ℕ} (A B : Chain.{u} k) : Chain.{u} k where
  carrier := A.carrier ⊕ₗ B.carrier
  linearOrder := inferInstance
  pred p x := Sum.elim (A.pred p) (B.pred p) (ofLex x)

@[simp]
theorem sum_pred_inl {k : ℕ} (A B : Chain.{u} k) (p : Fin k) (a : A.carrier) :
    (A.sum B).pred p (Sum.inlₗ a) ↔ A.pred p a :=
  Iff.rfl

@[simp]
theorem sum_pred_inr {k : ℕ} (A B : Chain.{u} k) (p : Fin k) (b : B.carrier) :
    (A.sum B).pred p (Sum.inrₗ b) ↔ B.pred p b :=
  Iff.rfl

/-- Generalized linear-order sum `∑_{i ∈ ι} F i`. -/
@[expose]
def sigmaSum {k : ℕ} {ι : Type u} [LinearOrder ι] (F : ι → Chain.{u} k) : Chain.{u} k where
  carrier := Σₗ i : ι, (F i).carrier
  linearOrder := inferInstance
  pred p x := (F (ofLex x).1).pred p (ofLex x).2

/-- The `ω`-power `A · ω = ∑_{n : ℕ} A`. -/
@[expose]
def omegaPow {k : ℕ} (A : Chain.{0} k) : Chain.{0} k :=
  sigmaSum (fun _ : ℕ => A)

/-- The `ω*`-power `A · ω* = ∑_{n : ℕᵒᵈ} A`. -/
@[expose]
def omegaStarPow {k : ℕ} (A : Chain.{0} k) : Chain.{0} k :=
  sigmaSum (fun _ : ℕᵒᵈ => A)

/-- Finite repetition `A × m = ∑_{i : Fin m} A`. -/
@[expose]
def finPow {k : ℕ} (A : Chain.{0} k) (m : ℕ) : Chain.{0} k :=
  sigmaSum (fun _ : Fin m => A)

/-- Lift a `Chain.{u} k` to universe `max u v`. -/
@[expose]
def ulift {k : ℕ} (A : Chain.{u} k) : Chain.{max u v} k where
  carrier := ULift.{v} A.carrier
  linearOrder := LinearOrder.lift' ULift.down ULift.down_injective
  pred p x := A.pred p x.down

/-- A chain is isomorphic to its universe lift. -/
def uliftEquiv {k : ℕ} (A : Chain.{u} k) : ChainEquiv A (A.ulift.{u, v}) where
  toOrderIso :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  map_pred _ _ := Iff.rfl

/-- Every countable `Chain.{u} k` is isomorphic to a `CountableChain k` at universe `0`. -/
theorem exists_countableChain_equiv {k : ℕ} (A : Chain.{u} k) [Countable A.carrier] :
    ∃ B : CountableChain k, Nonempty (ChainEquiv A B.toChain) := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat A.carrier
  let e : A.carrier ≃ Set.range f := Equiv.ofInjective f hf
  let instLO : LinearOrder (Set.range f) := LinearOrder.lift' e.symm e.symm.injective
  let B : CountableChain k :=
    { carrier := Set.range f
      linearOrder := instLO
      pred := fun p y => A.pred p (e.symm y)
      countable := inferInstance }
  refine ⟨B, ⟨{ toOrderIso := ?_, map_pred := ?_ }⟩⟩
  · exact
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          change e.symm (e x) ≤ e.symm (e y) ↔ x ≤ y
          simp }
  · intro p x
    change A.pred p (e.symm (e x)) ↔ A.pred p x
    simp

/-- A chain isomorphism induces an isomorphism on corresponding restricted subchains. -/
def restrictEquiv {k : ℕ} {A : Chain.{u} k} {B : Chain.{v} k} (e : ChainEquiv A B)
    (I : Set A.carrier) : ChainEquiv (A.restrict I) (B.restrict (e.toOrderIso '' I)) where
  toOrderIso :=
    { toFun := fun x => ⟨e.toOrderIso x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨e.toOrderIso.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        simpa [← hxy] using hx⟩
      left_inv := fun x => Subtype.ext (e.toOrderIso.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.toOrderIso.apply_symm_apply y.1)
      map_rel_iff' := by
        intro x y
        exact e.toOrderIso.map_rel_iff }
  map_pred p x := e.map_pred p x.1

/-- Binary sum is functorial under chain isomorphisms. -/
def sumCongr {k : ℕ} {A₁ A₂ : Chain.{u} k} {B₁ B₂ : Chain.{v} k}
    (e₁ : ChainEquiv A₁ B₁) (e₂ : ChainEquiv A₂ B₂) :
    ChainEquiv (A₁.sum A₂) (B₁.sum B₂) where
  toOrderIso := e₁.toOrderIso.sumLexCongr e₂.toOrderIso
  map_pred p x := by
    cases x with
    | inl a => exact e₁.map_pred p a
    | inr b => exact e₂.map_pred p b

/-- Generalized linear-order sum is functorial under order isomorphism of indices and
componentwise chain isomorphisms. -/
def sigmaSumCongr {k : ℕ} {ι : Type u} {κ : Type v} [LinearOrder ι] [LinearOrder κ]
    {F : ι → Chain.{u} k} {G : κ → Chain.{v} k}
    (eIdx : ι ≃o κ) (eComp : ∀ i, ChainEquiv (F i) (G (eIdx i))) :
    ChainEquiv (sigmaSum F) (sigmaSum G) where
  toOrderIso :=
    { toEquiv :=
        toLex.symm.trans <|
          (Equiv.sigmaCongr eIdx.toEquiv fun i => (eComp i).toOrderIso.toEquiv).trans toLex
      map_rel_iff' := by
        rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
        change toLex (⟨eIdx i₁, (eComp i₁).toOrderIso a₁⟩ : Σ j, (G j).carrier) ≤
          toLex ⟨eIdx i₂, (eComp i₂).toOrderIso a₂⟩ ↔
          toLex (⟨i₁, a₁⟩ : Σ i, (F i).carrier) ≤ toLex ⟨i₂, a₂⟩
        rw [Sigma.Lex.le_def, Sigma.Lex.le_def]
        by_cases hlt : i₁ < i₂
        · have hlt' : eIdx i₁ < eIdx i₂ := eIdx.lt_iff_lt.mpr hlt
          exact ⟨fun _ => Or.inl hlt, fun _ => Or.inl hlt'⟩
        · by_cases heq : i₁ = i₂
          · subst heq
            constructor
            · rintro (h | ⟨_, hle⟩)
              · exact (lt_irrefl _ h).elim
              · exact Or.inr ⟨rfl, (eComp i₁).toOrderIso.map_rel_iff.mp hle⟩
            · rintro (h | ⟨_, hle⟩)
              · exact (lt_irrefl _ h).elim
              · exact Or.inr ⟨rfl, (eComp i₁).toOrderIso.map_rel_iff.mpr hle⟩
          · have hgt : i₂ < i₁ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            have hlt' : ¬ eIdx i₁ < eIdx i₂ := not_lt.mpr (le_of_lt (eIdx.lt_iff_lt.mpr hgt))
            have hne' : eIdx i₁ ≠ eIdx i₂ := fun h => heq (eIdx.injective h)
            constructor
            · rintro (h | ⟨h, _⟩)
              · exact (hlt' h).elim
              · exact (hne' h).elim
            · rintro (h | ⟨h, _⟩)
              · exact (hlt h).elim
              · exact (heq h).elim }
  map_pred p x := by
    rcases x with ⟨i, a⟩
    exact (eComp i).map_pred p a

/-- Associativity of binary chain sum. -/
def sumAssoc {k : ℕ} (A B C : Chain.{u} k) :
    ChainEquiv ((A.sum B).sum C) (A.sum (B.sum C)) where
  toOrderIso := OrderIso.sumLexAssoc A.carrier B.carrier C.carrier
  map_pred p x := by
    cases x with
    | inl y =>
      cases y with
      | inl a => rfl
      | inr b => rfl
    | inr c => rfl

/-- Left unit law for chain sum with the empty chain. -/
def emptySumEquiv {k : ℕ} (A : Chain.{0} k) : ChainEquiv ((Chain.empty k).sum A) A where
  toOrderIso := @OrderIso.emptySumLex A.carrier (Chain.empty k).carrier _ _
    (inferInstanceAs (IsEmpty Empty))
  map_pred p x := by
    cases x with
    | inl e => exact e.elim
    | inr a => rfl

/-- Right unit law for chain sum with the empty chain. -/
def sumEmptyEquiv {k : ℕ} (A : Chain.{0} k) : ChainEquiv (A.sum (Chain.empty k)) A where
  toOrderIso := @OrderIso.sumLexEmpty A.carrier (Chain.empty k).carrier _ _
    (inferInstanceAs (IsEmpty Empty))
  map_pred p x := by
    cases x with
    | inl a => rfl
    | inr e => exact e.elim

/-- Splitting a chain `M` at a downward-closed subset `I` into `M ↾ I + M ↾ Iᶜ`. -/
noncomputable def splitCutEquiv {k : ℕ} (M : Chain.{u} k) (I : Set M.carrier)
    (hdown : ∀ {x y : M.carrier}, x ∈ I → y < x → y ∈ I) :
    ChainEquiv ((M.restrict I).sum (M.restrict Iᶜ)) M := by
  classical
  exact
    { toOrderIso :=
        { toFun := fun x => Sum.elim Subtype.val Subtype.val (ofLex x)
          invFun := fun a =>
            if ha : a ∈ I then Sum.inlₗ ⟨a, ha⟩ else Sum.inrₗ ⟨a, ha⟩
          left_inv := by
            intro x
            cases x with
            | inl a => exact dite_eq_left_of_eq_true (eq_true a.2)
            | inr b => exact dite_eq_right_of_eq_false (eq_false b.2)
          right_inv := by
            intro a
            by_cases ha : a ∈ I
            · simp [ha, Sum.inlₗ]
              rfl
            · simp [ha, Sum.inrₗ]
              rfl
          map_rel_iff' := by
            intro x y
            cases x with
            | inl a =>
              cases y with
              | inl a' =>
                change a ≤ a' ↔ toLex (Sum.inl a) ≤ toLex (Sum.inl a')
                exact Sum.Lex.inl_le_inl_iff.symm
              | inr b' =>
                change a.1 ≤ b'.1 ↔ toLex (Sum.inl a) ≤ toLex (Sum.inr b')
                rw [iff_true_intro (Sum.Lex.inl_le_inr a b'), iff_true]
                by_contra h
                exact b'.2 (hdown a.2 (lt_of_not_ge h))
            | inr b =>
              cases y with
              | inl a' =>
                change b.1 ≤ a'.1 ↔ toLex (Sum.inr b) ≤ toLex (Sum.inl a')
                rw [iff_false_intro Sum.Lex.not_inr_le_inl, iff_false]
                intro h
                rcases lt_or_eq_of_le h with hlt | heq
                · exact b.2 (hdown a'.2 hlt)
                · exact b.2 (heq ▸ a'.2)
              | inr b' =>
                change b ≤ b' ↔ toLex (Sum.inr b) ≤ toLex (Sum.inr b')
                exact Sum.Lex.inr_le_inr_iff.symm }
      map_pred := fun p x => by
        cases x with
        | inl a => rfl
        | inr b => rfl }

end Chain

/-! ### Monadic Second-Order Logic over Chains -/

/-- Monadic second-order (MSO) formulas over the chain signature `{<, P_1, ..., P_k}` with `m`
free first-order variables and `n` free monadic second-order variables. -/
inductive ChainMSOFormula (k : ℕ) : ℕ → ℕ → Type
  /-- Atomic order relation `x < y`. -/
  | lt {m n : ℕ} : Fin m → Fin m → ChainMSOFormula k m n
  /-- Atomic equality `x = y`. -/
  | eq {m n : ℕ} : Fin m → Fin m → ChainMSOFormula k m n
  /-- Atomic unary predicate `P_p(x)`. -/
  | pred {m n : ℕ} : Fin k → Fin m → ChainMSOFormula k m n
  /-- Atomic set membership `X(x)`. -/
  | mem {m n : ℕ} : Fin m → Fin n → ChainMSOFormula k m n
  /-- Logical falsehood `⊥`. -/
  | falsum {m n : ℕ} : ChainMSOFormula k m n
  /-- Implication `φ → ψ`. -/
  | imp {m n : ℕ} : ChainMSOFormula k m n → ChainMSOFormula k m n → ChainMSOFormula k m n
  /-- First-order existential quantification `∃ x, φ`. -/
  | ex {m n : ℕ} : ChainMSOFormula k (m + 1) n → ChainMSOFormula k m n
  /-- Second-order monadic existential quantification `∃ X, φ`. -/
  | exSet {m n : ℕ} : ChainMSOFormula k m (n + 1) → ChainMSOFormula k m n
  deriving DecidableEq

/-- An MSO sentence over `{<, P_1, ..., P_k}` (zero free first-order and set variables). -/
public abbrev ChainMSOSentence (k : ℕ) := ChainMSOFormula k 0 0

namespace ChainMSOFormula

/-- Satisfaction `M ⊨ φ[v, V]` of an MSO formula in a `k`-chain `M`. -/
@[expose]
def Realize {k : ℕ} (M : Chain.{u} k) :
    {m n : ℕ} → ChainMSOFormula k m n → (Fin m → M.carrier) → (Fin n → Set M.carrier) → Prop
  | _, _, lt x y, v, _ => v x < v y
  | _, _, eq x y, v, _ => v x = v y
  | _, _, pred p x, v, _ => M.pred p (v x)
  | _, _, mem x X, v, V => v x ∈ V X
  | _, _, falsum, _, _ => False
  | _, _, imp φ ψ, v, V => φ.Realize M v V → ψ.Realize M v V
  | _, _, ex φ, v, V => ∃ a : M.carrier, φ.Realize M (Fin.snoc v a) V
  | _, _, exSet φ, v, V => ∃ S : Set M.carrier, φ.Realize M v (Fin.snoc V S)

/-- Quantifier rank `qr(φ)` of an MSO formula: maximal nesting depth of quantifiers. -/
def qr {k : ℕ} : {m n : ℕ} → ChainMSOFormula k m n → ℕ
  | _, _, lt _ _ => 0
  | _, _, eq _ _ => 0
  | _, _, pred _ _ => 0
  | _, _, mem _ _ => 0
  | _, _, falsum => 0
  | _, _, imp φ ψ => max φ.qr ψ.qr
  | _, _, ex φ => φ.qr + 1
  | _, _, exSet φ => φ.qr + 1

/-- Logical negation `¬ φ`. -/
def not {k m n : ℕ} (φ : ChainMSOFormula k m n) : ChainMSOFormula k m n :=
  imp φ falsum

/-- Logical truth `⊤`. -/
def top {k m n : ℕ} : ChainMSOFormula k m n :=
  not falsum

/-- Logical conjunction `φ ∧ ψ`. -/
def and {k m n : ℕ} (φ ψ : ChainMSOFormula k m n) : ChainMSOFormula k m n :=
  not (imp φ (not ψ))

/-- Logical disjunction `φ ∨ ψ`. -/
def or {k m n : ℕ} (φ ψ : ChainMSOFormula k m n) : ChainMSOFormula k m n :=
  imp (not φ) ψ

/-- Logical biconditional `φ ↔ ψ`. -/
def iff {k m n : ℕ} (φ ψ : ChainMSOFormula k m n) : ChainMSOFormula k m n :=
  and (imp φ ψ) (imp ψ φ)

/-- Non-strict order `x ≤ y`. -/
def le {k m n : ℕ} (x y : Fin m) : ChainMSOFormula k m n :=
  or (lt x y) (eq x y)

/-- First-order universal quantification `∀ x, φ`. -/
def all {k m n : ℕ} (φ : ChainMSOFormula k (m + 1) n) : ChainMSOFormula k m n :=
  not (ex (not φ))

/-- Second-order monadic universal quantification `∀ X, φ`. -/
def allSet {k m n : ℕ} (φ : ChainMSOFormula k m (n + 1)) : ChainMSOFormula k m n :=
  not (exSet (not φ))

/-- Finite conjunction over a list of formulas. -/
def bigAnd {k m n : ℕ} : List (ChainMSOFormula k m n) → ChainMSOFormula k m n
  | [] => top
  | φ :: l => and φ (bigAnd l)

/-- Finite disjunction over a list of formulas. -/
def bigOr {k m n : ℕ} : List (ChainMSOFormula k m n) → ChainMSOFormula k m n
  | [] => falsum
  | φ :: l => or φ (bigOr l)

/-- Simultaneous reindexing of free first-order and second-order variables. -/
def reindex {k : ℕ} :
    {m m' n n' : ℕ} → (Fin m → Fin m') → (Fin n → Fin n') →
      ChainMSOFormula k m n → ChainMSOFormula k m' n'
  | _, _, _, _, f, _, lt x y => lt (f x) (f y)
  | _, _, _, _, f, _, eq x y => eq (f x) (f y)
  | _, _, _, _, f, _, pred p x => pred p (f x)
  | _, _, _, _, f, g, mem x X => mem (f x) (g X)
  | _, _, _, _, _, _, falsum => falsum
  | _, _, _, _, f, g, imp φ ψ => imp (reindex f g φ) (reindex f g ψ)
  | _, _, _, _, f, g, ex φ =>
      ex (reindex (Fin.snoc (Fin.castSucc ∘ f) (Fin.last _)) g φ)
  | _, _, _, _, f, g, exSet φ =>
      exSet (reindex f (Fin.snoc (Fin.castSucc ∘ g) (Fin.last _)) φ)

/-- Existentially quantify the last `d` first-order variables. -/
def exBlock {k : ℕ} : {m : ℕ} → (d : ℕ) → {n : ℕ} →
    ChainMSOFormula k (m + d) n → ChainMSOFormula k m n
  | _, 0, _, φ => φ
  | _, d + 1, _, φ => exBlock d (ex φ)

/-- Universally quantify the last `d` first-order variables. -/
def allBlock {k : ℕ} : {m : ℕ} → (d : ℕ) → {n : ℕ} →
    ChainMSOFormula k (m + d) n → ChainMSOFormula k m n
  | _, 0, _, φ => φ
  | _, d + 1, _, φ => allBlock d (all φ)

/-- Strict lexicographic order on two `m`-tuples `(x_0, ..., x_{m-1}) <ₗₑₓ (y_0, ..., y_{m-1})`
stored as `Fin (m + m)` via `Fin.append x y`. -/
def lexLt {k : ℕ} (m : ℕ) {n : ℕ} : ChainMSOFormula k (m + m) n :=
  bigOr ((List.finRange m).map fun i =>
    and
      (bigAnd (((List.finRange m).filter (· < i)).map fun j =>
        eq (Fin.castAdd m j) (Fin.natAdd m j)))
      (lt (Fin.castAdd m i) (Fin.natAdd m i)))

/-- Non-strict lexicographic order on two `m`-tuples. -/
def lexLe {k : ℕ} (m : ℕ) {n : ℕ} : ChainMSOFormula k (m + m) n :=
  or (lexLt m) (bigAnd ((List.finRange m).map fun i => eq (Fin.castAdd m i) (Fin.natAdd m i)))

/-- Counting quantifier `∃^{≥ N} x, φ(x̄, x)`: there exist at least `N` distinct elements
satisfying `φ`. -/
def existsAtLeast {k m n : ℕ} (N : ℕ) (φ : ChainMSOFormula k (m + 1) n) :
    ChainMSOFormula k m n :=
  exBlock N (and
    (bigAnd ((List.finRange N).map fun i =>
      reindex (Fin.snoc (Fin.castAdd N) (Fin.natAdd m i)) id φ))
    (bigAnd ((List.finRange N).flatMap fun i =>
      ((List.finRange N).filter (i < ·)).map fun j =>
        lt (Fin.natAdd m i) (Fin.natAdd m j))))

/-- Relativize an MSO formula `φ` with `r` free FO vars and `s` free SO vars to the subchain
defined by a guard formula `guard(x_0, ..., x_{m-1}, z)` with `m` parameters. -/
def relativize {k m : ℕ} (guard : ChainMSOFormula k (m + 1) 0) :
    {r s : ℕ} → ChainMSOFormula k r s → ChainMSOFormula k (m + r) s
  | _, _, lt x y => lt (Fin.natAdd m x) (Fin.natAdd m y)
  | _, _, eq x y => eq (Fin.natAdd m x) (Fin.natAdd m y)
  | _, _, pred p x => pred p (Fin.natAdd m x)
  | _, _, mem x X => mem (Fin.natAdd m x) X
  | _, _, falsum => falsum
  | _, _, imp φ ψ => imp (relativize guard φ) (relativize guard ψ)
  | r, _, ex φ =>
      ex (and
        (reindex (Fin.snoc (Fin.castAdd (r + 1)) (Fin.last (m + r))) Fin.elim0 guard)
        (relativize guard φ))
  | _, _, exSet φ => exSet (relativize guard φ)

/-- Relativize a sentence `φ` to the subchain defined by `guard(x_0, ..., x_{m-1}, z)`. -/
def relativizeSentence {k m : ℕ} (guard : ChainMSOFormula k (m + 1) 0)
    (φ : ChainMSOSentence k) : ChainMSOFormula k m 0 :=
  relativize guard φ

/-! #### Semantics and Quantifier Rank Lemmas -/

@[simp]
theorem realize_lt {k m n : ℕ} {M : Chain.{u} k} {x y : Fin m}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (lt x y : ChainMSOFormula k m n).Realize M v V ↔ v x < v y :=
  Iff.rfl

@[simp]
theorem realize_eq {k m n : ℕ} {M : Chain.{u} k} {x y : Fin m}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (eq x y : ChainMSOFormula k m n).Realize M v V ↔ v x = v y :=
  Iff.rfl

@[simp]
theorem realize_pred {k m n : ℕ} {M : Chain.{u} k} {p : Fin k} {x : Fin m}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (pred p x : ChainMSOFormula k m n).Realize M v V ↔ M.pred p (v x) :=
  Iff.rfl

@[simp]
theorem realize_mem {k m n : ℕ} {M : Chain.{u} k} {x : Fin m} {X : Fin n}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (mem x X : ChainMSOFormula k m n).Realize M v V ↔ v x ∈ V X :=
  Iff.rfl

@[simp]
theorem realize_falsum {k m n : ℕ} {M : Chain.{u} k}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (falsum : ChainMSOFormula k m n).Realize M v V ↔ False :=
  Iff.rfl

@[simp]
theorem realize_imp {k m n : ℕ} {M : Chain.{u} k} {φ ψ : ChainMSOFormula k m n}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (imp φ ψ).Realize M v V ↔ (φ.Realize M v V → ψ.Realize M v V) :=
  Iff.rfl

@[simp]
theorem realize_ex {k m n : ℕ} {M : Chain.{u} k} {φ : ChainMSOFormula k (m + 1) n}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (ex φ).Realize M v V ↔ ∃ a : M.carrier, φ.Realize M (Fin.snoc v a) V :=
  Iff.rfl

@[simp]
theorem realize_exSet {k m n : ℕ} {M : Chain.{u} k} {φ : ChainMSOFormula k m (n + 1)}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (exSet φ).Realize M v V ↔ ∃ S : Set M.carrier, φ.Realize M v (Fin.snoc V S) :=
  Iff.rfl

@[simp]
theorem qr_lt {k m n : ℕ} (x y : Fin m) : (lt x y : ChainMSOFormula k m n).qr = 0 := by rfl

@[simp]
theorem qr_eq {k m n : ℕ} (x y : Fin m) : (eq x y : ChainMSOFormula k m n).qr = 0 := by rfl

@[simp]
theorem qr_pred {k m n : ℕ} (p : Fin k) (x : Fin m) :
    (pred p x : ChainMSOFormula k m n).qr = 0 := by rfl

@[simp]
theorem qr_mem {k m n : ℕ} (x : Fin m) (X : Fin n) :
    (mem x X : ChainMSOFormula k m n).qr = 0 := by rfl

@[simp]
theorem qr_falsum {k m n : ℕ} : (falsum : ChainMSOFormula k m n).qr = 0 := by rfl

@[simp]
theorem qr_imp {k m n : ℕ} (φ ψ : ChainMSOFormula k m n) :
    (imp φ ψ).qr = max φ.qr ψ.qr := by rfl

@[simp]
theorem qr_ex {k m n : ℕ} (φ : ChainMSOFormula k (m + 1) n) :
    (ex φ).qr = φ.qr + 1 := by rfl

@[simp]
theorem qr_exSet {k m n : ℕ} (φ : ChainMSOFormula k m (n + 1)) :
    (exSet φ).qr = φ.qr + 1 := by rfl

@[simp]
theorem realize_not {k m n : ℕ} {M : Chain.{u} k} {φ : ChainMSOFormula k m n}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    φ.not.Realize M v V ↔ ¬ φ.Realize M v V :=
  Iff.rfl

@[simp]
theorem realize_top {k m n : ℕ} {M : Chain.{u} k}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (top : ChainMSOFormula k m n).Realize M v V :=
  id

@[simp]
theorem realize_and {k m n : ℕ} {M : Chain.{u} k} {φ ψ : ChainMSOFormula k m n}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (φ.and ψ).Realize M v V ↔ φ.Realize M v V ∧ ψ.Realize M v V := by
  simp only [and, Realize, realize_not]
  tauto

@[simp]
theorem realize_or {k m n : ℕ} {M : Chain.{u} k} {φ ψ : ChainMSOFormula k m n}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (φ.or ψ).Realize M v V ↔ φ.Realize M v V ∨ ψ.Realize M v V := by
  simp only [or, Realize, realize_not]
  tauto

@[simp]
theorem realize_iff {k m n : ℕ} {M : Chain.{u} k} {φ ψ : ChainMSOFormula k m n}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (φ.iff ψ).Realize M v V ↔ (φ.Realize M v V ↔ ψ.Realize M v V) := by
  simp only [iff, realize_and, Realize]
  tauto

@[simp]
theorem realize_le {k m n : ℕ} {M : Chain.{u} k} {x y : Fin m}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    (le x y : ChainMSOFormula k m n).Realize M v V ↔ v x ≤ v y := by
  simp [le, Realize, le_iff_lt_or_eq]

@[simp]
theorem realize_all {k m n : ℕ} {M : Chain.{u} k} {φ : ChainMSOFormula k (m + 1) n}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    φ.all.Realize M v V ↔ ∀ a : M.carrier, φ.Realize M (Fin.snoc v a) V := by
  simp [all, Realize]

@[simp]
theorem realize_allSet {k m n : ℕ} {M : Chain.{u} k} {φ : ChainMSOFormula k m (n + 1)}
    {v : Fin m → M.carrier} {V : Fin n → Set M.carrier} :
    φ.allSet.Realize M v V ↔ ∀ S : Set M.carrier, φ.Realize M v (Fin.snoc V S) := by
  simp [allSet, Realize]

theorem realize_bigAnd {k m n : ℕ} {M : Chain.{u} k} (l : List (ChainMSOFormula k m n))
    (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) :
    (bigAnd l).Realize M v V ↔ ∀ φ ∈ l, φ.Realize M v V := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ l ih => simp [bigAnd, ih]

theorem realize_bigOr {k m n : ℕ} {M : Chain.{u} k} (l : List (ChainMSOFormula k m n))
    (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) :
    (bigOr l).Realize M v V ↔ ∃ φ ∈ l, φ.Realize M v V := by
  induction l with
  | nil => simp [bigOr]
  | cons φ l ih => simp [bigOr, ih]

@[simp]
theorem qr_not {k m n : ℕ} (φ : ChainMSOFormula k m n) : φ.not.qr = φ.qr := by
  simp [not]

@[simp]
theorem qr_top {k m n : ℕ} : (top : ChainMSOFormula k m n).qr = 0 := by
  simp [top]

@[simp]
theorem qr_and {k m n : ℕ} (φ ψ : ChainMSOFormula k m n) :
    (φ.and ψ).qr = max φ.qr ψ.qr := by
  simp [and]

@[simp]
theorem qr_or {k m n : ℕ} (φ ψ : ChainMSOFormula k m n) :
    (φ.or ψ).qr = max φ.qr ψ.qr := by
  simp [or]

@[simp]
theorem qr_all {k m n : ℕ} (φ : ChainMSOFormula k (m + 1) n) :
    φ.all.qr = φ.qr + 1 := by
  simp [all]

@[simp]
theorem qr_allSet {k m n : ℕ} (φ : ChainMSOFormula k m (n + 1)) :
    φ.allSet.qr = φ.qr + 1 := by
  simp [allSet]

theorem qr_bigAnd_le {k m n : ℕ} (l : List (ChainMSOFormula k m n)) (r : ℕ)
    (h : ∀ φ ∈ l, φ.qr ≤ r) : (bigAnd l).qr ≤ r := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ l ih =>
    simp only [bigAnd, qr_and, max_le_iff]
    exact ⟨h φ List.mem_cons_self, ih (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))⟩

theorem qr_bigOr_le {k m n : ℕ} (l : List (ChainMSOFormula k m n)) (r : ℕ)
    (h : ∀ φ ∈ l, φ.qr ≤ r) : (bigOr l).qr ≤ r := by
  induction l with
  | nil => simp [bigOr]
  | cons φ l ih =>
    simp only [bigOr, qr_or, max_le_iff]
    exact ⟨h φ List.mem_cons_self, ih (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))⟩

theorem qr_reindex {k : ℕ} {m m' n n' : ℕ} (f : Fin m → Fin m') (g : Fin n → Fin n')
    (φ : ChainMSOFormula k m n) : (reindex f g φ).qr = φ.qr := by
  induction φ generalizing m' n' with
  | lt _ _ | eq _ _ | pred _ _ | mem _ _ | falsum => rfl
  | imp φ ψ ih₁ ih₂ => simp [reindex, qr, ih₁, ih₂]
  | ex φ ih => simp [reindex, qr, ih]
  | exSet φ ih => simp [reindex, qr, ih]

theorem realize_reindex {k : ℕ} {M : Chain.{u} k} :
    ∀ {m m' n n' : ℕ} (f : Fin m → Fin m') (g : Fin n → Fin n')
      (φ : ChainMSOFormula k m n) (v : Fin m' → M.carrier) (V : Fin n' → Set M.carrier),
      (reindex f g φ).Realize M v V ↔ φ.Realize M (v ∘ f) (V ∘ g)
  | _, _, _, _, _, _, lt _ _, _, _ => Iff.rfl
  | _, _, _, _, _, _, eq _ _, _, _ => Iff.rfl
  | _, _, _, _, _, _, pred _ _, _, _ => Iff.rfl
  | _, _, _, _, _, _, mem _ _, _, _ => Iff.rfl
  | _, _, _, _, _, _, falsum, _, _ => Iff.rfl
  | _, _, _, _, f, g, imp φ ψ, v, V => by
      simp [reindex, Realize, realize_reindex f g φ, realize_reindex f g ψ]
  | _, _, _, _, f, g, ex φ, v, V => by
      simp only [reindex, Realize]
      apply exists_congr
      intro a
      rw [realize_reindex]
      have hsnoc : Fin.snoc v a ∘ Fin.snoc (Fin.castSucc ∘ f) (Fin.last _) =
          Fin.snoc (v ∘ f) a := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp
      rw [hsnoc]
  | _, _, _, _, f, g, exSet φ, v, V => by
      simp only [reindex, Realize]
      apply exists_congr
      intro S
      rw [realize_reindex]
      have hsnoc : Fin.snoc V S ∘ Fin.snoc (Fin.castSucc ∘ g) (Fin.last _) =
          Fin.snoc (V ∘ g) S := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          simp
      rw [hsnoc]

private theorem append_snoc_eq {α : Type*} {m d : ℕ} (v : Fin m → α) (w : Fin d → α) (a : α) :
    Fin.append v (Fin.snoc w a) = Fin.snoc (Fin.append v w) a := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    have hlast : (Fin.last (m + d) : Fin (m + (d + 1))) = Fin.natAdd m (Fin.last d) := by
      ext; simp
    change Fin.append v (Fin.snoc w a) (Fin.last (m + d)) = a
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro i₀
      have h1 : (Fin.castAdd d i₀).castSucc = Fin.castAdd (d + 1) i₀ := rfl
      rw [Fin.snoc_castSucc, h1, Fin.append_left, Fin.append_left]
    · intro j₀
      have h1 : (Fin.natAdd m j₀).castSucc = Fin.natAdd m j₀.castSucc := by ext; simp
      rw [Fin.snoc_castSucc, h1, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private theorem append_zero_eq {α : Type*} {m : ℕ} (v : Fin m → α) (w : Fin 0 → α) :
    Fin.append v w = v := by
  funext i
  have h := Fin.append_left v w i
  simpa using h

theorem realize_exBlock {k : ℕ} {M : Chain.{u} k} :
    ∀ {m d n : ℕ} (φ : ChainMSOFormula k (m + d) n)
      (v : Fin m → M.carrier) (V : Fin n → Set M.carrier),
      (exBlock d φ).Realize M v V ↔
        ∃ w : Fin d → M.carrier, φ.Realize M (Fin.append v w) V
  | _, 0, _, φ, v, V => by
      simp only [exBlock]
      constructor
      · intro h
        refine ⟨Fin.elim0, ?_⟩
        rwa [append_zero_eq]
      · rintro ⟨w, h⟩
        rwa [append_zero_eq] at h
  | _, d + 1, _, φ, v, V => by
      rw [exBlock, realize_exBlock]
      simp only [Realize]
      constructor
      · rintro ⟨w, a, h⟩
        exact ⟨Fin.snoc w a, by rwa [append_snoc_eq]⟩
      · rintro ⟨w, h⟩
        refine ⟨Fin.init w, w (Fin.last d), ?_⟩
        rw [← append_snoc_eq, Fin.snoc_init_self]
        exact h

theorem realize_allBlock {k : ℕ} {M : Chain.{u} k} :
    ∀ {m d n : ℕ} (φ : ChainMSOFormula k (m + d) n)
      (v : Fin m → M.carrier) (V : Fin n → Set M.carrier),
      (allBlock d φ).Realize M v V ↔
        ∀ w : Fin d → M.carrier, φ.Realize M (Fin.append v w) V
  | _, 0, _, φ, v, V => by
      simp only [allBlock]
      constructor
      · intro h w
        rwa [append_zero_eq]
      · intro h
        have h0 := h Fin.elim0
        rwa [append_zero_eq] at h0
  | _, d + 1, _, φ, v, V => by
      rw [allBlock, realize_allBlock]
      simp only [realize_all]
      constructor
      · intro h w
        have h' := h (Fin.init w) (w (Fin.last d))
        rw [← append_snoc_eq, Fin.snoc_init_self] at h'
        exact h'
      · intro h w a
        have h' := h (Fin.snoc w a)
        rwa [append_snoc_eq] at h'

theorem realize_lexLt {k m n : ℕ} {M : Chain.{u} k}
    (a b : Fin m → M.carrier) (V : Fin n → Set M.carrier) :
    (lexLt m : ChainMSOFormula k (m + m) n).Realize M (Fin.append a b) V ↔
      toLex a < toLex b := by
  simp only [lexLt, realize_bigOr, List.mem_map, List.mem_finRange, true_and,
    exists_exists_eq_and, realize_and, realize_bigAnd, List.mem_filter, Realize,
    Fin.append_left, Fin.append_right]
  constructor
  · rintro ⟨i, hEq, hLt⟩
    refine ⟨i, fun j hj => ?_, hLt⟩
    have h := hEq _ ⟨j, decide_eq_true hj, rfl⟩
    simp only [Realize, Fin.append_left, Fin.append_right] at h
    exact h
  · rintro ⟨i, hEq, hLt⟩
    refine ⟨i, ?_, hLt⟩
    rintro _ ⟨j, hj, rfl⟩
    have h := hEq j (of_decide_eq_true hj)
    simp only [Realize, Fin.append_left, Fin.append_right]
    exact h

theorem realize_lexLe {k m n : ℕ} {M : Chain.{u} k}
    (a b : Fin m → M.carrier) (V : Fin n → Set M.carrier) :
    (lexLe m : ChainMSOFormula k (m + m) n).Realize M (Fin.append a b) V ↔
      toLex a ≤ toLex b := by
  simp only [lexLe, realize_or, realize_lexLt, realize_bigAnd, List.mem_map,
    List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    Realize, Fin.append_left, Fin.append_right, le_iff_lt_or_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by funext i; exact h i)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (fun i => congrFun h i)

theorem realize_existsAtLeast {k m n : ℕ} {M : Chain.{u} k} (N : ℕ)
    (φ : ChainMSOFormula k (m + 1) n) (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) :
    (existsAtLeast N φ).Realize M v V ↔
      ∃ w : Fin N → M.carrier, StrictMono w ∧ ∀ i, φ.Realize M (Fin.snoc v (w i)) V := by
  rw [existsAtLeast, realize_exBlock]
  apply exists_congr
  intro w
  rw [realize_and, realize_bigAnd, realize_bigAnd]
  constructor
  · rintro ⟨hφ, hlt⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hmem : (lt (Fin.natAdd m i) (Fin.natAdd m j) : ChainMSOFormula k (m + N) n) ∈
          (List.finRange N).flatMap fun i =>
            ((List.finRange N).filter (i < ·)).map fun j =>
              lt (Fin.natAdd m i) (Fin.natAdd m j) := by
        rw [List.mem_flatMap]
        refine ⟨i, List.mem_finRange i, ?_⟩
        rw [List.mem_map]
        exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩, rfl⟩
      simpa [Realize] using hlt _ hmem
    · intro i
      have hmem : reindex (Fin.snoc (Fin.castAdd N) (Fin.natAdd m i)) id φ ∈
          (List.finRange N).map fun i =>
            reindex (Fin.snoc (Fin.castAdd N) (Fin.natAdd m i)) id φ :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have h := hφ _ hmem
      rw [realize_reindex] at h
      have hv : Fin.append v w ∘ Fin.snoc (Fin.castAdd N) (Fin.natAdd m i) =
          Fin.snoc v (w i) := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro j₀
          simp
      simpa [hv] using h
  · rintro ⟨hmono, hφ⟩
    refine ⟨?_, ?_⟩
    · intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩
      rw [realize_reindex]
      have hv : Fin.append v w ∘ Fin.snoc (Fin.castAdd N) (Fin.natAdd m i) =
          Fin.snoc v (w i) := by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro j₀
          simp
      simpa [hv] using hφ i
    · intro ψ hψ
      rw [List.mem_flatMap] at hψ
      rcases hψ with ⟨i, _, hψ⟩
      rcases List.mem_map.mp hψ with ⟨j, hj, rfl⟩
      have hij : i < j := of_decide_eq_true (List.mem_filter.mp hj).2
      simpa [Realize] using hmono hij

/-- Equivalent cardinality characterization of `existsAtLeast` via `Set.encard`. -/
theorem realize_existsAtLeast_iff_encard {k m n : ℕ} {M : Chain.{u} k} (N : ℕ)
    (φ : ChainMSOFormula k (m + 1) n) (v : Fin m → M.carrier) (V : Fin n → Set M.carrier) :
    (existsAtLeast N φ).Realize M v V ↔
      (N : ℕ∞) ≤ { a : M.carrier | φ.Realize M (Fin.snoc v a) V }.encard := by
  classical
  rw [realize_existsAtLeast, Set.le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨w, hmono, hφ⟩
    exact ⟨w, hφ, hmono.injective⟩
  · rintro ⟨f, hf, hinj⟩
    let s : Finset M.carrier := Finset.univ.image f
    have hcard : s.card = N := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let e : Fin N ≃o s := s.orderIsoOfFin hcard
    refine ⟨fun i => (e i).1, fun i j hij => e.strictMono hij, fun i => ?_⟩
    have hmem : (e i).1 ∈ s := (e i).2
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    simpa [← hj] using hf j

private theorem realize_relativize_congr_sets {k m : ℕ} {M : Chain.{u} k}
    (guard : ChainMSOFormula k (m + 1) 0) (v : Fin m → M.carrier) :
    ∀ {r s : ℕ} (ψ : ChainMSOFormula k r s)
      (w : Fin (m + r) → M.carrier) (W₁ W₂ : Fin s → Set M.carrier),
      (∀ j : Fin m, w (Fin.castAdd r j) = v j) →
      (∀ j a, guard.Realize M (Fin.snoc v a) Fin.elim0 → (a ∈ W₁ j ↔ a ∈ W₂ j)) →
      (∀ i : Fin r, guard.Realize M (Fin.snoc v (w (Fin.natAdd m i))) Fin.elim0) →
      ((relativize guard ψ).Realize M w W₁ ↔ (relativize guard ψ).Realize M w W₂)
  | _, _, lt _ _, _, _, _, _, _, _ => Iff.rfl
  | _, _, eq _ _, _, _, _, _, _, _ => Iff.rfl
  | _, _, pred _ _, _, _, _, _, _, _ => Iff.rfl
  | _, _, mem x X, w, _, _, _, hW, hw => hW X (w (Fin.natAdd m x)) (hw x)
  | _, _, falsum, _, _, _, _, _, _ => Iff.rfl
  | _, _, imp ψ₁ ψ₂, w, W₁, W₂, hbase, hW, hw => by
      simp only [relativize, Realize]
      rw [realize_relativize_congr_sets guard v ψ₁ w W₁ W₂ hbase hW hw,
        realize_relativize_congr_sets guard v ψ₂ w W₁ W₂ hbase hW hw]
  | r₁, s₁, ex ψ₁, w, W₁, W₂, hbase, hW, hw => by
      simp only [relativize, Realize, realize_and]
      apply exists_congr
      intro a
      have hv : Fin.snoc w a ∘
          Fin.snoc (Fin.castAdd (r₁ + 1)) (Fin.last (m + r₁)) = Fin.snoc v a := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp
        · intro j
          have hc : Fin.castAdd (r₁ + 1) j = (Fin.castAdd r₁ j).castSucc := by ext; simp
          simp [hc, hbase j]
      have hV₁ : W₁ ∘ (Fin.elim0 : Fin 0 → Fin s₁) = Fin.elim0 := by
        funext i; exact i.elim0
      have hV₂ : W₂ ∘ (Fin.elim0 : Fin 0 → Fin s₁) = Fin.elim0 := by
        funext i; exact i.elim0
      simp only [realize_reindex, hv, hV₁, hV₂]
      apply and_congr_right
      intro ha
      refine realize_relativize_congr_sets guard v ψ₁ (Fin.snoc w a) W₁ W₂ ?_ hW ?_
      · intro j
        have hc : Fin.castAdd (r₁ + 1) j = (Fin.castAdd r₁ j).castSucc := by ext; simp
        simp [hc, hbase j]
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · have hl : Fin.natAdd m (Fin.last r₁) = Fin.last (m + r₁) := by ext; simp
          simpa [hl] using ha
        · intro j
          have hc : Fin.natAdd m j.castSucc = (Fin.natAdd m j).castSucc := by ext; simp
          rw [hc, Fin.snoc_castSucc]
          exact hw j
  | _, _, exSet ψ₁, w, W₁, W₂, hbase, hW, hw => by
      simp only [relativize, Realize]
      apply exists_congr
      intro T
      exact realize_relativize_congr_sets guard v ψ₁ w (Fin.snoc W₁ T) (Fin.snoc W₂ T) hbase (by
        intro j a ha
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro j₀
          simpa using hW j₀ a ha) hw

theorem realize_relativize {k m : ℕ} {M : Chain.{u} k}
    (guard : ChainMSOFormula k (m + 1) 0) (v : Fin m → M.carrier) :
    let I : Set M.carrier := { z | guard.Realize M (Fin.snoc v z) Fin.elim0 }
    ∀ {r s : ℕ} (φ : ChainMSOFormula k r s)
      (u : Fin r → (M.restrict I).carrier) (U : Fin s → Set (M.restrict I).carrier),
      (relativize guard φ).Realize M (Fin.append v (fun i => (u i).1))
          (fun j => Subtype.val '' U j) ↔
        φ.Realize (M.restrict I) u U
  | _, _, lt x y, u, U => by
      simp only [relativize, Realize, Fin.append_right]
      rfl
  | _, _, eq x y, u, U => by
      simp only [relativize, Realize, Fin.append_right]
      exact Subtype.ext_iff.symm
  | _, _, pred p x, u, U => by
      simp only [relativize, Realize, Fin.append_right]
      rfl
  | _, _, mem x X, u, U => by
      simp only [relativize, Realize, Fin.append_right]
      exact Subtype.val_injective.mem_set_image
  | _, _, falsum, _, _ => Iff.rfl
  | _, _, imp φ ψ, u, U => by
      simp only [relativize, Realize]
      rw [realize_relativize guard v φ u U, realize_relativize guard v ψ u U]
  | r, s, ex φ, u, U => by
      dsimp only [relativize, Realize]
      constructor
      · rintro ⟨a, h⟩
        rw [realize_and, realize_reindex] at h
        rcases h with ⟨ha, hφ⟩
        have hmem : guard.Realize M (Fin.snoc v a) Fin.elim0 := by
          have hv : Fin.snoc (Fin.append v fun i => (u i).1) a ∘
              Fin.snoc (Fin.castAdd (r + 1)) (Fin.last (m + r)) = Fin.snoc v a := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j
              have hc : Fin.castAdd (r + 1) j = (Fin.castAdd r j).castSucc := by ext; simp
              simp [hc]
          have hV : (fun j => Subtype.val '' U j) ∘ (Fin.elim0 : Fin 0 → Fin s) = Fin.elim0 := by
            funext i; exact i.elim0
          rw [hv, hV] at ha
          exact ha
        let a' : (M.restrict { z | guard.Realize M (Fin.snoc v z) Fin.elim0 }).carrier :=
          ⟨a, hmem⟩
        refine ⟨a', ?_⟩
        rw [← realize_relativize guard v φ (Fin.snoc u a') U]
        have harg : Fin.append v
            (fun i => (Fin.snoc (α := fun _ =>
              (M.restrict { z | guard.Realize M (Fin.snoc v z) Fin.elim0 }).carrier) u a' i).1) =
            Fin.snoc (Fin.append v fun i => (u i).1) a := by
          rw [← append_snoc_eq]
          congr 1
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last]; rfl
          · intro j
            simp only [Fin.snoc_castSucc]
        rwa [harg]
      · rintro ⟨a', hφ⟩
        refine ⟨a'.1, ?_⟩
        rw [realize_and, realize_reindex]
        refine ⟨?_, ?_⟩
        · have hv : Fin.snoc (Fin.append v fun i => (u i).1) a'.1 ∘
              Fin.snoc (Fin.castAdd (r + 1)) (Fin.last (m + r)) = Fin.snoc v a'.1 := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j
              have hc : Fin.castAdd (r + 1) j = (Fin.castAdd r j).castSucc := by ext; simp
              simp [hc]
          have hV : (fun j => Subtype.val '' U j) ∘ (Fin.elim0 : Fin 0 → Fin s) = Fin.elim0 := by
            funext i; exact i.elim0
          rw [hv, hV]
          exact a'.2
        · rw [← realize_relativize guard v φ (Fin.snoc u a') U] at hφ
          have harg : Fin.append v
              (fun i => (Fin.snoc (α := fun _ =>
                (M.restrict { z | guard.Realize M (Fin.snoc v z) Fin.elim0 }).carrier)
                u a' i).1) =
              Fin.snoc (Fin.append v fun i => (u i).1) a'.1 := by
            rw [← append_snoc_eq]
            congr 1
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j
              simp [Fin.snoc_castSucc]
          rwa [← harg]
  | r, s, exSet φ, u, U => by
      dsimp only [relativize, Realize]
      constructor
      · rintro ⟨S, hφ⟩
        let S' : Set (M.restrict { z | guard.Realize M (Fin.snoc v z) Fin.elim0 }).carrier :=
          Subtype.val ⁻¹' S
        refine ⟨S', ?_⟩
        rw [← realize_relativize guard v φ u (Fin.snoc U S')]
        exact (realize_relativize_congr_sets guard v φ (Fin.append v fun i => (u i).1)
          (Fin.snoc (fun j => Subtype.val '' U j) S)
          (fun j => Subtype.val '' Fin.snoc (α := fun _ =>
            Set (M.restrict { z | guard.Realize M (Fin.snoc v z) Fin.elim0 }).carrier) U S' j)
          (fun j => Fin.append_left v _ j)
          (by
            intro j a ha
            refine Fin.lastCases ?_ ?_ j
            · simp only [Fin.snoc_last]
              exact ⟨fun h => ⟨⟨a, ha⟩, h, rfl⟩, fun ⟨_, h, hx⟩ => hx ▸ h⟩
            · intro j₀
              simp only [Fin.snoc_castSucc])
          (by
            intro i
            simpa using (u i).2)).mp hφ
      · rintro ⟨S', hφ⟩
        refine ⟨Subtype.val '' S', ?_⟩
        rw [← realize_relativize guard v φ u (Fin.snoc U S')] at hφ
        have hU : (fun j => Subtype.val '' Fin.snoc (α := fun _ =>
            Set (M.restrict { z | guard.Realize M (Fin.snoc v z) Fin.elim0 }).carrier) U S' j) =
            Fin.snoc (fun j => Subtype.val '' U j) (Subtype.val '' S') := by
          funext j
          refine Fin.lastCases ?_ ?_ j <;> simp
        rwa [← hU]

theorem realize_relativizeSentence {k m : ℕ} {M : Chain.{u} k}
    (guard : ChainMSOFormula k (m + 1) 0) (φ : ChainMSOSentence k) (v : Fin m → M.carrier) :
    (relativizeSentence guard φ).Realize M v Fin.elim0 ↔
      φ.Realize (M.restrict { z | guard.Realize M (Fin.snoc v z) Fin.elim0 })
        Fin.elim0 Fin.elim0 := by
  let I : Set M.carrier := { z | guard.Realize M (Fin.snoc v z) Fin.elim0 }
  have h := realize_relativize guard v φ (Fin.elim0 : Fin 0 → (M.restrict I).carrier)
    (Fin.elim0 : Fin 0 → Set (M.restrict I).carrier)
  have hv : Fin.append v (fun i : Fin 0 => ((Fin.elim0 : Fin 0 → (M.restrict I).carrier) i).1) =
      v := append_zero_eq v _
  have hV : (fun j : Fin 0 => Subtype.val ''
      ((Fin.elim0 : Fin 0 → Set (M.restrict I).carrier) j)) = Fin.elim0 := by
    funext j; exact j.elim0
  rw [hv, hV] at h
  exact h

/-- Chain isomorphisms preserve satisfaction of every MSO formula. -/
theorem realize_congr {k : ℕ} {A : Chain.{u} k} {B : Chain.{v} k} (e : ChainEquiv A B) :
    ∀ {m n : ℕ} (φ : ChainMSOFormula k m n) (v : Fin m → A.carrier) (V : Fin n → Set A.carrier),
      φ.Realize B (e.toOrderIso ∘ v) (fun j => e.toOrderIso '' V j) ↔ φ.Realize A v V
  | _, _, lt x y, v, _ => e.toOrderIso.lt_iff_lt
  | _, _, eq x y, v, _ => e.toOrderIso.injective.eq_iff
  | _, _, pred p x, v, _ => e.map_pred p (v x)
  | _, _, mem x X, v, V => e.toOrderIso.injective.mem_set_image
  | _, _, falsum, _, _ => Iff.rfl
  | _, _, imp φ ψ, v, V => by
      simp only [Realize]
      rw [realize_congr e φ v V, realize_congr e ψ v V]
  | _, _, ex φ, v, V => by
      simp only [Realize]
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨e.toOrderIso.symm b, ?_⟩
        rw [← realize_congr e φ]
        have hv : e.toOrderIso ∘ Fin.snoc v (e.toOrderIso.symm b) =
            Fin.snoc (e.toOrderIso ∘ v) b := by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        rwa [hv]
      · rintro ⟨a, ha⟩
        refine ⟨e.toOrderIso a, ?_⟩
        rw [← realize_congr e φ] at ha
        have hv : e.toOrderIso ∘ Fin.snoc v a =
            Fin.snoc (e.toOrderIso ∘ v) (e.toOrderIso a) := by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        rwa [← hv]
  | _, _, exSet φ, v, V => by
      simp only [Realize]
      constructor
      · rintro ⟨T, hT⟩
        refine ⟨e.toOrderIso ⁻¹' T, ?_⟩
        rw [← realize_congr e φ]
        have hV : (fun j => e.toOrderIso ''
            Fin.snoc (α := fun _ => Set A.carrier) V (e.toOrderIso ⁻¹' T) j) =
            Fin.snoc (fun j => e.toOrderIso '' V j) T := by
          funext j; refine Fin.lastCases ?_ ?_ j <;> simp
        rwa [hV]
      · rintro ⟨S, hS⟩
        refine ⟨e.toOrderIso '' S, ?_⟩
        rw [← realize_congr e φ] at hS
        have hV : (fun j => e.toOrderIso '' Fin.snoc (α := fun _ => Set A.carrier) V S j) =
            Fin.snoc (fun j => e.toOrderIso '' V j) (e.toOrderIso '' S) := by
          funext j; refine Fin.lastCases ?_ ?_ j <;> simp
        rwa [← hV]

theorem realize_congr_sentence {k : ℕ} {A : Chain.{u} k} {B : Chain.{v} k}
    (e : ChainEquiv A B) (φ : ChainMSOSentence k) :
    φ.Realize B Fin.elim0 Fin.elim0 ↔ φ.Realize A Fin.elim0 Fin.elim0 := by
  have h := realize_congr e φ Fin.elim0 Fin.elim0
  have hv : e.toOrderIso ∘ (Fin.elim0 : Fin 0 → A.carrier) = Fin.elim0 := by
    funext i; exact i.elim0
  have hV : (fun j : Fin 0 => e.toOrderIso '' (Fin.elim0 j)) = Fin.elim0 := by
    funext j; exact j.elim0
  simpa [hv, hV] using h

end ChainMSOFormula

/-! ### Definability and Reparameterization -/

/-- The `m`-ary relation `ψ^M` defined by an MSO formula `ψ(z_1, ..., z_m)` in a chain `M`
(Definition 2.1 / `def:definability`). -/
@[expose]
def definedRelation {k m : ℕ} (ψ : ChainMSOFormula k m 0) (M : Chain.{u} k) :
    Set (Fin m → M.carrier) :=
  { a | ψ.Realize M a Fin.elim0 }

/-- A relation `R ⊆ M^m` is MSO-definable in `M` if `R = ψ^M` for some MSO formula `ψ`
(Definition 2.1 / `def:definability`). -/
@[expose]
def MSODefinable {k m : ℕ} (M : Chain.{u} k) (R : Set (Fin m → M.carrier)) : Prop :=
  ∃ ψ : ChainMSOFormula k m 0, definedRelation ψ M = R

/-- The class of countable `k`-chains satisfying an MSO sentence `ψ`. -/
@[expose]
def chainClassOf {k : ℕ} (ψ : ChainMSOSentence k) : Set (CountableChain k) :=
  { M | ψ.Realize M.toChain Fin.elim0 Fin.elim0 }

/-- A class `C` of countable `k`-chains is MSO-definable if `C = chainClassOf ψ` for some
MSO sentence `ψ`. -/
@[expose]
def MSODefinableClass {k : ℕ} (C : Set (CountableChain k)) : Prop :=
  ∃ ψ : ChainMSOSentence k, C = chainClassOf ψ

/-- A (possibly non-functional) `d`-dimensional bounded-preimage reparameterization `G(x̄, ȳ)`
of `φ(x̄)` over a class `C` of countable chains (as in Theorem 4.1 / `thm:m-dim-reparam`). -/
structure IsBoundedPreimageReparam {k m : ℕ} (C : Set (CountableChain k))
    (φ : ChainMSOFormula k m 0) (d : ℕ) (G : ChainMSOFormula k (m + d) 0) : Prop where
  /-- Same domain: over `C`, `φ(x̄) ↔ ∃ ȳ, G(x̄, ȳ)`. -/
  same_domain : ∀ M ∈ C, ∀ a : Fin m → M.carrier,
    φ.Realize M.toChain a Fin.elim0 ↔
      ∃ b : Fin d → M.carrier, G.Realize M.toChain (Fin.append a b) Fin.elim0
  /-- Bounded preimage: there is a uniform `N ∈ ℕ` bounding `|{ x̄ | M ⊨ G(x̄, ȳ) }|` for all
  `M ∈ C` and `ȳ`. -/
  bounded_preimage : ∃ N : ℕ, ∀ M ∈ C, ∀ b : Fin d → M.carrier,
    { a : Fin m → M.carrier | G.Realize M.toChain (Fin.append a b) Fin.elim0 }.encard ≤ N

/-- A functional `d`-dimensional reparameterization `G(x̄, ȳ)` of `φ(x̄)` over a class `C` of
countable chains (Definition 1.1 / `def:reparam`). -/
structure IsReparameterization {k m : ℕ} (C : Set (CountableChain k))
    (φ : ChainMSOFormula k m 0) (d : ℕ) (G : ChainMSOFormula k (m + d) 0) : Prop
    extends IsBoundedPreimageReparam C φ d G where
  /-- Functionality: for every `M ∈ C` and `x̄`, there is at most one `ȳ` with `G(x̄, ȳ)`. -/
  functional : ∀ M ∈ C, ∀ a : Fin m → M.carrier, ∀ b₁ b₂ : Fin d → M.carrier,
    G.Realize M.toChain (Fin.append a b₁) Fin.elim0 →
    G.Realize M.toChain (Fin.append a b₂) Fin.elim0 →
    b₁ = b₂

/-- A reparameterization in which every image variable is always equal to one of the domain
variables (Remark 4.9 / `rem:canonical-reparameterization`). -/
@[expose]
def IsCoordReparameterization {k m : ℕ} (C : Set (CountableChain k))
    (φ : ChainMSOFormula k m 0) (d : ℕ) (G : ChainMSOFormula k (m + d) 0) : Prop :=
  IsReparameterization C φ d G ∧
    ∀ M ∈ C, ∀ (a : Fin m → M.carrier) (b : Fin d → M.carrier),
      G.Realize M.toChain (Fin.append a b) Fin.elim0 → ∀ j : Fin d, ∃ i : Fin m, b j = a i

/-- Reduction of reparameterization over an MSO-definable class `chainClassOf ψ` to the class
of all countable chains via `φ ∧ ψ` (`main.tex:726-729`). -/
theorem isReparam_classOf_iff {k m d : ℕ} (ψ : ChainMSOSentence k)
    (φ : ChainMSOFormula k m 0) (G : ChainMSOFormula k (m + d) 0) :
    IsReparameterization (chainClassOf ψ) φ d G ↔
      IsReparameterization Set.univ
        (φ.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)) d
        (G.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)) := by
  have hψ : ∀ (M : CountableChain k) {r : ℕ} (v : Fin r → M.carrier),
      (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ).Realize M.toChain v Fin.elim0 ↔
        M ∈ chainClassOf ψ := by
    intro M r v
    rw [ChainMSOFormula.realize_reindex]
    change ψ.Realize M.toChain (v ∘ Fin.elim0) (Fin.elim0 ∘ Fin.elim0) ↔
      ψ.Realize M.toChain Fin.elim0 Fin.elim0
    have h1 : v ∘ Fin.elim0 = Fin.elim0 := by funext i; exact i.elim0
    have h2 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
      funext i; exact i.elim0
    rw [h1, h2]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro M _ a
      simp only [ChainMSOFormula.realize_and, hψ]
      constructor
      · rintro ⟨hφ, hM⟩
        obtain ⟨b, hb⟩ := (h.same_domain M hM a).mp hφ
        exact ⟨b, hb, hM⟩
      · rintro ⟨b, hb, hM⟩
        exact ⟨(h.same_domain M hM a).mpr ⟨b, hb⟩, hM⟩
    · obtain ⟨N, hN⟩ := h.bounded_preimage
      refine ⟨N, fun M _ b => ?_⟩
      by_cases hM : M ∈ chainClassOf ψ
      · have hset : { a : Fin m → M.carrier |
            (G.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)).Realize
              M.toChain (Fin.append a b) Fin.elim0 } =
            { a : Fin m → M.carrier | G.Realize M.toChain (Fin.append a b) Fin.elim0 } := by
          ext a
          simp [ChainMSOFormula.realize_and, hψ, hM]
        rw [hset]
        exact hN M hM b
      · have hset : { a : Fin m → M.carrier |
            (G.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)).Realize
              M.toChain (Fin.append a b) Fin.elim0 } = ∅ := by
          ext a
          simp [ChainMSOFormula.realize_and, hψ, hM]
        rw [hset]
        simp
    · intro M _ a b₁ b₂ h₁ h₂
      rw [ChainMSOFormula.realize_and, hψ] at h₁ h₂
      exact h.functional M h₁.2 a b₁ b₂ h₁.1 h₂.1
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro M hM a
      have hs := h.same_domain M (Set.mem_univ M) a
      simp only [ChainMSOFormula.realize_and, hψ, hM, and_true] at hs
      exact hs
    · obtain ⟨N, hN⟩ := h.bounded_preimage
      refine ⟨N, fun M hM b => ?_⟩
      have hb := hN M (Set.mem_univ M) b
      have hset : { a : Fin m → M.carrier |
          (G.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)).Realize
            M.toChain (Fin.append a b) Fin.elim0 } =
          { a : Fin m → M.carrier | G.Realize M.toChain (Fin.append a b) Fin.elim0 } := by
        ext a
        simp [ChainMSOFormula.realize_and, hψ, hM]
      rwa [hset] at hb
    · intro M hM a b₁ b₂ h₁ h₂
      exact h.functional M (Set.mem_univ M) a b₁ b₂
        ((ChainMSOFormula.realize_and).mpr ⟨h₁, (hψ M _).mpr hM⟩)
        ((ChainMSOFormula.realize_and).mpr ⟨h₂, (hψ M _).mpr hM⟩)

end Papers.arxiv_2605_18248

end
