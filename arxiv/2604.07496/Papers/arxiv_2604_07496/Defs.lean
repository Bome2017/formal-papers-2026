module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Huvar, Martin Jonáš, Samuel Pastva,
   "SMT with Uninterpreted Functions and Monotonicity Constraints in Systems Biology",
   arXiv:2604.07496, https://arxiv.org/abs/2604.07496. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.ModelTheory.Order

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Basic

/-!
# Preliminaries and Monotonicity Specifications (`arXiv:2604.07496`, Sections 2–3)

This module formalizes the logical preliminaries and monotonicity constraints from Sections 2 and 3
of Ondřej Huvar, Martin Jonáš, and Samuel Pastva,
*"SMT with Uninterpreted Functions and Monotonicity Constraints in Systems Biology"*
(`arXiv:2604.07496`).

## Main definitions

- `MonotoneInArg` / `AntitoneInArg`: coordinatewise monotonicity and anti-monotonicity of an
  `n`-ary function `f : (Fin n → A) → A` in its `i`-th argument (Section 2, `sec:preliminaries`).
- `ArgMonoSpec n`: a monotonicity specification `(f_m, f_a)` for an `n`-ary function symbol
  (Definition 1, `def:monotonicity`).
- `MonoSpec L`: a monotonicity specification assigning an `ArgMonoSpec n` to each `n`-ary function
  symbol of a first-order language `L`, together with `MonoSpec.IsDisjoint` and `MonoSpec.support`.
- `SemTheory L`: a non-empty class of `L`-structures on non-empty domains (Section 2), together
  with `IsTotallyOrderedTheory`, `IsUninterpreted`, `IsJointlyUninterpreted`, and the bridge
  `SemTheory.ofSyntactic` from Mathlib's syntactic `FirstOrder.Language.Theory`.
- `SatisfiesArgSpec` / `SatisfiesMonoSpec`: satisfaction of monotonicity specifications by a
  structure (`A ⊨ (f_m, f_a)` and `A ⊨ M`, Definition 1).
- `IsTSatisfiable` / `IsTMSatisfiable`: satisfiability modulo `T` and `(T, M)`-satisfiability
  (Section 2 and Section 3 Definition 2).

## Main results

- `isJointlyUninterpreted_of_finite`: on a finite set of function symbols, per-symbol
  uninterpretedness implies joint uninterpretedness.
- `isTMSatisfiable_imp_isTSatisfiable`: every `(T, M)`-satisfiable formula is `T`-satisfiable.
-/

public section

namespace Papers.arxiv_2604_07496

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Coordinatewise Monotonicity (Section 2) -/

/-- A function `f : (Fin n → A) → A` is monotone in its `i`-th argument if increasing the `i`-th
coordinate never decreases the output (Section 2, `sec:preliminaries`). -/
def MonotoneInArg {A : Type*} [LE A] {n : ℕ} (f : (Fin n → A) → A) (i : Fin n) : Prop :=
  ∀ (a : Fin n → A) (b : A), a i ≤ b → f a ≤ f (Function.update a i b)

/-- A function `f : (Fin n → A) → A` is anti-monotone in its `i`-th argument if increasing the
`i`-th coordinate never increases the output (Section 2, `sec:preliminaries`). -/
def AntitoneInArg {A : Type*} [LE A] {n : ℕ} (f : (Fin n → A) → A) (i : Fin n) : Prop :=
  ∀ (a : Fin n → A) (b : A), a i ≤ b → f (Function.update a i b) ≤ f a

theorem monotoneInArg_iff {A : Type*} [LE A] {n : ℕ} {f : (Fin n → A) → A} {i : Fin n} :
    MonotoneInArg f i ↔ ∀ (a : Fin n → A) (b : A), a i ≤ b → f a ≤ f (Function.update a i b) :=
  Iff.rfl

theorem antitoneInArg_iff {A : Type*} [LE A] {n : ℕ} {f : (Fin n → A) → A} {i : Fin n} :
    AntitoneInArg f i ↔ ∀ (a : Fin n → A) (b : A), a i ≤ b → f (Function.update a i b) ≤ f a :=
  Iff.rfl

theorem monotoneInArg_const {A : Type*} [Preorder A] {n : ℕ} (c : A) (i : Fin n) :
    MonotoneInArg (fun _ : Fin n → A ↦ c) i :=
  fun _ _ _ ↦ le_refl c

theorem antitoneInArg_const {A : Type*} [Preorder A] {n : ℕ} (c : A) (i : Fin n) :
    AntitoneInArg (fun _ : Fin n → A ↦ c) i :=
  fun _ _ _ ↦ le_refl c

/-- Equivalent reverse-update form of `AntitoneInArg`: replacing coordinate `i` with a smaller
element `b ≤ a i` increases the value of `f`. -/
theorem antitoneInArg_iff_le_update_of_le {A : Type*} [LE A] {n : ℕ}
    {f : (Fin n → A) → A} {i : Fin n} :
    AntitoneInArg f i ↔
      ∀ (a : Fin n → A) (b : A), b ≤ a i → f a ≤ f (Function.update a i b) := by
  constructor
  · intro h a b hba
    have h' := h (Function.update a i b) (a i) (by simpa [Function.update_self] using hba)
    simpa [Function.update_idem, Function.update_eq_self] using h'
  · intro h a b hab
    have h' := h (Function.update a i b) (a i) (by simpa [Function.update_self] using hab)
    simpa [Function.update_idem, Function.update_eq_self] using h'

/-! ### Monotonicity Specifications (Section 3, Definition 1) -/

/-- A monotonicity specification `(f_m, f_a)` for a function symbol of arity `n`, specifying
subsets `mono` and `anti` of `{0, ..., n - 1}` for monotone and anti-monotone arguments
(Definition 1, `def:monotonicity`). -/
@[ext]
structure ArgMonoSpec (n : ℕ) where
  /-- Indices of monotone arguments (`f_m`). -/
  mono : Finset (Fin n)
  /-- Indices of anti-monotone arguments (`f_a`). -/
  anti : Finset (Fin n)

namespace ArgMonoSpec

/-- The empty monotonicity specification `(∅, ∅)`, imposing no monotonicity constraints. -/
def empty (n : ℕ) : ArgMonoSpec n := ⟨∅, ∅⟩

@[simp]
theorem mono_empty (n : ℕ) : (empty n).mono = ∅ := by rfl

@[simp]
theorem anti_empty (n : ℕ) : (empty n).anti = ∅ := by rfl

instance (n : ℕ) : Inhabited (ArgMonoSpec n) := ⟨empty n⟩

/-- A monotonicity specification `(f_m, f_a)` is disjoint if no argument is declared both monotone
and anti-monotone. -/
def IsDisjoint {n : ℕ} (s : ArgMonoSpec n) : Prop :=
  Disjoint s.mono s.anti

theorem isDisjoint_iff {n : ℕ} {s : ArgMonoSpec n} :
    s.IsDisjoint ↔ Disjoint s.mono s.anti := Iff.rfl

@[simp]
theorem isDisjoint_empty (n : ℕ) : (empty n).IsDisjoint :=
  Finset.disjoint_empty_left _

/-- Whether a specification constrains at least one argument. -/
def IsConstrained {n : ℕ} (s : ArgMonoSpec n) : Prop :=
  s.mono.Nonempty ∨ s.anti.Nonempty

theorem isConstrained_iff {n : ℕ} {s : ArgMonoSpec n} :
    s.IsConstrained ↔ s.mono.Nonempty ∨ s.anti.Nonempty := Iff.rfl

@[simp]
theorem not_isConstrained_empty (n : ℕ) : ¬ (empty n).IsConstrained := by
  simp [IsConstrained]

theorem eq_empty_of_not_isConstrained {n : ℕ} {s : ArgMonoSpec n} (h : ¬ s.IsConstrained) :
    s = empty n := by
  rw [IsConstrained, not_or, Finset.not_nonempty_iff_eq_empty,
    Finset.not_nonempty_iff_eq_empty] at h
  ext i <;> simp [h.1, h.2]

end ArgMonoSpec

/-- A function `f : (Fin n → A) → A` satisfies an argument monotonicity specification `(f_m, f_a)`
if it is monotone in every `i ∈ f_m` and anti-monotone in every `i ∈ f_a`
(Definition 1, `def:monotonicity`). -/
def SatisfiesArgSpec {A : Type*} [LE A] {n : ℕ} (s : ArgMonoSpec n)
    (f : (Fin n → A) → A) : Prop :=
  (∀ i ∈ s.mono, MonotoneInArg f i) ∧ (∀ i ∈ s.anti, AntitoneInArg f i)

theorem satisfiesArgSpec_iff {A : Type*} [LE A] {n : ℕ} {s : ArgMonoSpec n}
    {f : (Fin n → A) → A} :
    SatisfiesArgSpec s f ↔
      (∀ i ∈ s.mono, MonotoneInArg f i) ∧ (∀ i ∈ s.anti, AntitoneInArg f i) :=
  Iff.rfl

@[simp]
theorem satisfiesArgSpec_empty {A : Type*} [LE A] {n : ℕ} (f : (Fin n → A) → A) :
    SatisfiesArgSpec (ArgMonoSpec.empty n) f := by
  simp [SatisfiesArgSpec]

theorem satisfiesArgSpec_const {A : Type*} [Preorder A] {n : ℕ}
    (s : ArgMonoSpec n) (c : A) :
    SatisfiesArgSpec s (fun _ : Fin n → A ↦ c) :=
  ⟨fun i _ ↦ monotoneInArg_const c i, fun i _ ↦ antitoneInArg_const c i⟩

/-- A monotonicity specification `M` for a first-order signature `L`, assigning an argument
monotonicity specification to each function symbol `f ∈ L.Functions n`
(Definition 1, `def:monotonicity`). Interpreted or unconstrained symbols receive `(∅, ∅)`. -/
@[ext]
structure MonoSpec (L : Language.{u, v}) where
  /-- The argument monotonicity specification for each function symbol. -/
  spec : ∀ {n : ℕ}, L.Functions n → ArgMonoSpec n

namespace MonoSpec

/-- The trivial monotonicity specification placing no constraints on any function symbol. -/
def empty (L : Language.{u, v}) : MonoSpec L where
  spec _ := ArgMonoSpec.empty _

@[simp]
theorem spec_empty (L : Language.{u, v}) {n : ℕ} (f : L.Functions n) :
    (empty L).spec f = ArgMonoSpec.empty n := by rfl

instance (L : Language.{u, v}) : Inhabited (MonoSpec L) := ⟨empty L⟩

/-- The set of function symbols actively constrained by `M`. -/
def support {L : Language.{u, v}} (M : MonoSpec L) : Set (Σ n, L.Functions n) :=
  { p | (M.spec p.2).IsConstrained }

theorem mem_support_iff {L : Language.{u, v}} {M : MonoSpec L} {p : Σ n, L.Functions n} :
    p ∈ M.support ↔ (M.spec p.2).IsConstrained := Iff.rfl

@[simp]
theorem support_empty (L : Language.{u, v}) : (empty L).support = ∅ := by
  ext ⟨n, f⟩
  simp [support]

/-- A monotonicity specification `M` is disjoint if for every function symbol `f`, its monotone
and anti-monotone argument index sets are disjoint. -/
def IsDisjoint {L : Language.{u, v}} (M : MonoSpec L) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n), (M.spec f).IsDisjoint

theorem isDisjoint_iff {L : Language.{u, v}} {M : MonoSpec L} :
    M.IsDisjoint ↔ ∀ {n : ℕ} (f : L.Functions n), (M.spec f).IsDisjoint := Iff.rfl

@[simp]
theorem isDisjoint_empty (L : Language.{u, v}) : (empty L).IsDisjoint :=
  fun _ ↦ ArgMonoSpec.isDisjoint_empty _

end MonoSpec

/-- An `L`-structure `S` on `A` (for an ordered language `L`) satisfies a monotonicity
specification `M`, written `A ⊨ M`, if for every function symbol `f`, its interpretation satisfies
`M.spec f` with respect to the structure's ordering relation `≤^A`
(Definition 1, `def:monotonicity`). -/
def SatisfiesMonoSpec {L : Language.{u, v}} [L.IsOrdered] (M : MonoSpec L)
    {A : Type w} (S : L.Structure A) : Prop :=
  let _ : LE A := @Language.leOfStructure L A _ S
  ∀ {n : ℕ} (f : L.Functions n), SatisfiesArgSpec (M.spec f) (@Structure.funMap L A S n f)

theorem satisfiesMonoSpec_iff {L : Language.{u, v}} [L.IsOrdered] {M : MonoSpec L}
    {A : Type w} {S : L.Structure A} :
    SatisfiesMonoSpec M S ↔
      let _ : LE A := @Language.leOfStructure L A _ S
      ∀ {n : ℕ} (f : L.Functions n), SatisfiesArgSpec (M.spec f) (@Structure.funMap L A S n f) :=
  Iff.rfl

theorem satisfiesMonoSpec_iff_of_orderedStructure {L : Language.{u, v}} [L.IsOrdered]
    {M : MonoSpec L} {A : Type w} [LE A] (S : L.Structure A)
    [hOrd : @Language.OrderedStructure L A _ _ S] :
    SatisfiesMonoSpec M S ↔
      ∀ {n : ℕ} (f : L.Functions n), SatisfiesArgSpec (M.spec f) (@Structure.funMap L A S n f) := by
  have hle : ∀ a b : A, (@Language.leOfStructure L A _ S).le a b ↔ a ≤ b := by
    intro a b
    exact @Language.relMap_leSymb L A _ _ S hOrd ![a, b]
  simp only [SatisfiesMonoSpec, SatisfiesArgSpec, MonotoneInArg, AntitoneInArg]
  constructor
  · intro h n f
    refine ⟨fun i hi a b hab ↦ ?_, fun i hi a b hab ↦ ?_⟩
    · exact (hle _ _).mp ((h f).1 i hi a b ((hle _ _).mpr hab))
    · exact (hle _ _).mp ((h f).2 i hi a b ((hle _ _).mpr hab))
  · intro h n f
    refine ⟨fun i hi a b hab ↦ ?_, fun i hi a b hab ↦ ?_⟩
    · exact (hle _ _).mpr ((h f).1 i hi a b ((hle _ _).mp hab))
    · exact (hle _ _).mpr ((h f).2 i hi a b ((hle _ _).mp hab))

/-! ### Semantic Theories and Uninterpreted Function Symbols (Sections 2–3) -/

/-- Two `L`-structures on the same carrier `A` agree outside a set `U` of function symbols if they
have identical relation interpretations and agree on all function symbols outside `U`. -/
def AgreeOutside {L : Language.{u, v}} (U : Set (Σ n, L.Functions n))
    {A : Type w} (S S' : L.Structure A) : Prop :=
  (∀ {n : ℕ} (R : L.Relations n) (xs : Fin n → A),
    @Structure.RelMap L A S n R xs ↔ @Structure.RelMap L A S' n R xs) ∧
  (∀ {n : ℕ} (f : L.Functions n), ⟨n, f⟩ ∉ U →
    ∀ xs : Fin n → A, @Structure.funMap L A S n f xs = @Structure.funMap L A S' n f xs)

theorem agreeOutside_iff {L : Language.{u, v}} {U : Set (Σ n, L.Functions n)}
    {A : Type w} {S S' : L.Structure A} :
    AgreeOutside U S S' ↔
      (∀ {n : ℕ} (R : L.Relations n) (xs : Fin n → A),
        @Structure.RelMap L A S n R xs ↔ @Structure.RelMap L A S' n R xs) ∧
      (∀ {n : ℕ} (f : L.Functions n), ⟨n, f⟩ ∉ U →
        ∀ xs : Fin n → A, @Structure.funMap L A S n f xs = @Structure.funMap L A S' n f xs) :=
  Iff.rfl

theorem agreeOutside_refl {L : Language.{u, v}} (U : Set (Σ n, L.Functions n))
    {A : Type w} (S : L.Structure A) : AgreeOutside U S S :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ _ _ ↦ rfl⟩

theorem agreeOutside_symm {L : Language.{u, v}} {U : Set (Σ n, L.Functions n)}
    {A : Type w} {S S' : L.Structure A} (h : AgreeOutside U S S') :
    AgreeOutside U S' S :=
  ⟨fun R xs ↦ (h.1 R xs).symm, fun f hf xs ↦ (h.2 f hf xs).symm⟩

theorem agreeOutside_mono {L : Language.{u, v}} {U V : Set (Σ n, L.Functions n)}
    (hUV : U ⊆ V) {A : Type w} {S S' : L.Structure A} (h : AgreeOutside U S S') :
    AgreeOutside V S S' :=
  ⟨h.1, fun f hf ↦ h.2 f (fun hU ↦ hf (hUV hU))⟩

/-- A semantic `L`-theory is a non-empty class of `L`-structures on non-empty domains
(Section 2, `sec:preliminaries`). -/
structure SemTheory (L : Language.{u, v}) : Type (max u v (w + 1)) where
  /-- Membership predicate classifying structures `(A, S)` belonging to the theory. -/
  mem : ∀ (A : Type w) [Nonempty A], L.Structure A → Prop
  /-- The theory is non-empty. -/
  nonempty : ∃ (A : Type w) (_ : Nonempty A) (S : L.Structure A), mem A S

namespace SemTheory

/-- The semantic theory consisting of all models (in universe `w`) of a satisfiable syntactic
first-order theory `T : L.Theory`. -/
def ofSyntactic {L : Language.{u, v}} (T : L.Theory)
    (hSat : ∃ (A : Type w) (_ : Nonempty A) (S : L.Structure A),
      @Theory.Model L A S T) : SemTheory.{u, v, w} L where
  mem A _ S := @Theory.Model L A S T
  nonempty := hSat

theorem mem_ofSyntactic_iff {L : Language.{u, v}} {T : L.Theory}
    {hSat : ∃ (A : Type w) (_ : Nonempty A) (S : L.Structure A), @Theory.Model L A S T}
    {A : Type w} [Nonempty A] {S : L.Structure A} :
    (ofSyntactic T hSat).mem A S ↔ @Theory.Model L A S T :=
  Iff.rfl

end SemTheory

/-- A semantic theory `T` over an ordered language `L` is totally ordered if in every structure
`A ∈ T`, the interpretation of `≤` is a total (linear) ordering on `A`
(Section 3, `sec:monotonicity`). -/
def IsTotallyOrderedTheory {L : Language.{u, v}} [L.IsOrdered]
    (T : SemTheory.{u, v, w} L) : Prop :=
  ∀ (A : Type w) [Nonempty A] (S : L.Structure A),
    T.mem A S → @Theory.Model L A S L.linearOrderTheory

theorem isTotallyOrderedTheory_iff {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} :
    IsTotallyOrderedTheory T ↔
      ∀ (A : Type w) [Nonempty A] (S : L.Structure A),
        T.mem A S → @Theory.Model L A S L.linearOrderTheory :=
  Iff.rfl

/-- A function symbol `f` of arity `n` is uninterpreted in `T` if modifying only the
interpretation of `f` preserves membership in `T` (Section 2, `sec:preliminaries`). -/
def IsUninterpreted {L : Language.{u, v}} (T : SemTheory.{u, v, w} L)
    {n : ℕ} (f : L.Functions n) : Prop :=
  ∀ (A : Type w) [Nonempty A] (S S' : L.Structure A),
    AgreeOutside {⟨n, f⟩} S S' → (T.mem A S ↔ T.mem A S')

theorem isUninterpreted_iff {L : Language.{u, v}} {T : SemTheory.{u, v, w} L}
    {n : ℕ} {f : L.Functions n} :
    IsUninterpreted T f ↔
      ∀ (A : Type w) [Nonempty A] (S S' : L.Structure A),
        AgreeOutside {⟨n, f⟩} S S' → (T.mem A S ↔ T.mem A S') :=
  Iff.rfl

/-- A set `U` of function symbols is jointly uninterpreted in `T` if simultaneously replacing the
interpretations of any symbols in `U` preserves membership in `T`. -/
def IsJointlyUninterpreted {L : Language.{u, v}} (T : SemTheory.{u, v, w} L)
    (U : Set (Σ n, L.Functions n)) : Prop :=
  ∀ (A : Type w) [Nonempty A] (S S' : L.Structure A),
    AgreeOutside U S S' → (T.mem A S ↔ T.mem A S')

theorem isJointlyUninterpreted_iff {L : Language.{u, v}} {T : SemTheory.{u, v, w} L}
    {U : Set (Σ n, L.Functions n)} :
    IsJointlyUninterpreted T U ↔
      ∀ (A : Type w) [Nonempty A] (S S' : L.Structure A),
        AgreeOutside U S S' → (T.mem A S ↔ T.mem A S') :=
  Iff.rfl

/-- Replacing a single function symbol's interpretation in a structure `S`. -/
@[instance_reducible]
private noncomputable def replaceFun {L : Language.{u, v}} {A : Type w} (S : L.Structure A)
    {m : ℕ} (g : L.Functions m) (val : (Fin m → A) → A) : L.Structure A where
  funMap {n} f xs := by
    classical
    exact if h : (⟨n, f⟩ : Σ k, L.Functions k) = ⟨m, g⟩ then
      val (fun i ↦ xs (Fin.cast (congrArg Sigma.fst h).symm i))
    else
      @Structure.funMap L A S n f xs
  RelMap {n} R xs := @Structure.RelMap L A S n R xs

private theorem agreeOutside_replaceFun {L : Language.{u, v}} {A : Type w} (S : L.Structure A)
    {m : ℕ} (g : L.Functions m) (val : (Fin m → A) → A) :
    AgreeOutside {⟨m, g⟩} S (replaceFun S g val) := by
  classical
  refine ⟨fun _ _ ↦ Iff.rfl, fun {n} f hf xs ↦ ?_⟩
  have hne : (⟨n, f⟩ : Σ k, L.Functions k) ≠ ⟨m, g⟩ := by
    simpa [Set.mem_singleton_iff] using hf
  change @Structure.funMap L A S n f xs =
    dite ((⟨n, f⟩ : Σ k, L.Functions k) = ⟨m, g⟩) _ _
  split_ifs with h
  · exact (hne h).elim
  · rfl

private theorem replaceFun_funMap_self {L : Language.{u, v}} {A : Type w} (S : L.Structure A)
    {m : ℕ} (g : L.Functions m) (val : (Fin m → A) → A) (xs : Fin m → A) :
    @Structure.funMap L A (replaceFun S g val) m g xs = val xs := by
  classical
  change dite ((⟨m, g⟩ : Σ k, L.Functions k) = ⟨m, g⟩) _ _ = val xs
  split_ifs with h
  · rfl
  · exact (h rfl).elim

/-- For a finite set `U` of function symbols, per-symbol uninterpretedness implies joint
uninterpretedness. -/
theorem isJointlyUninterpreted_of_finite {L : Language.{u, v}} {T : SemTheory.{u, v, w} L}
    {U : Set (Σ n, L.Functions n)} (hFin : U.Finite)
    (hU : ∀ p ∈ U, IsUninterpreted T p.2) :
    IsJointlyUninterpreted T U := by
  classical
  have hFinset : ∀ (F : Finset (Σ n, L.Functions n)),
      (∀ p ∈ F, IsUninterpreted T p.2) →
      IsJointlyUninterpreted T (F : Set (Σ n, L.Functions n)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ A _ S S' hAg
      have hEq : S = S' := by
        cases S
        cases S'
        congr 1
        · funext n f xs
          exact hAg.2 f (by simp) xs
        · funext n R xs
          exact propext (hAg.1 R xs)
      rw [hEq]
    | @insert p F hp ih =>
      intro hF A _ S S' hAg
      rcases p with ⟨m, g⟩
      let S₁ : L.Structure A := replaceFun S g (@Structure.funMap L A S' m g)
      have hStep1 : T.mem A S ↔ T.mem A S₁ :=
        hF ⟨m, g⟩ (Finset.mem_insert_self _ _) A S S₁ (agreeOutside_replaceFun S g _)
      have hAg1 : AgreeOutside (F : Set (Σ n, L.Functions n)) S₁ S' := by
        refine ⟨fun R xs ↦ hAg.1 R xs, fun {n} f hf xs ↦ ?_⟩
        by_cases hEq : (⟨n, f⟩ : Σ k, L.Functions k) = ⟨m, g⟩
        · cases hEq
          exact replaceFun_funMap_self S g (@Structure.funMap L A S' m g) xs
        · have hNotMem : (⟨n, f⟩ : Σ k, L.Functions k) ∉
              ((insert ⟨m, g⟩ F : Finset _) : Set _) := by
            simp only [Finset.coe_insert, Set.mem_insert_iff, not_or]
            exact ⟨hEq, hf⟩
          have hS1 : @Structure.funMap L A S₁ n f xs = @Structure.funMap L A S n f xs :=
            (agreeOutside_replaceFun S g _).2 f (by simpa using hEq) xs |>.symm
          rw [hS1]
          exact hAg.2 f hNotMem xs
      have hStep2 : T.mem A S₁ ↔ T.mem A S' :=
        ih (fun q hq ↦ hF q (Finset.mem_insert_of_mem hq)) A S₁ S' hAg1
      exact hStep1.trans hStep2
  have := hFinset hFin.toFinset (fun p hp ↦ hU p (hFin.mem_toFinset.mp hp))
  simpa [Set.Finite.coe_toFinset] using this

theorem isUninterpreted_of_isJointlyUninterpreted {L : Language.{u, v}}
    {T : SemTheory.{u, v, w} L} {U : Set (Σ n, L.Functions n)}
    (hU : IsJointlyUninterpreted T U) {n : ℕ} {f : L.Functions n} (hf : ⟨n, f⟩ ∈ U) :
    IsUninterpreted T f :=
  fun A _ S S' hAg ↦ hU A S S' (agreeOutside_mono (Set.singleton_subset_iff.mpr hf) hAg)

/-! ### Satisfiability Modulo `T` and `(T, M)`-Satisfiability (Sections 2–3) -/

/-- A formula `φ` is `T`-satisfiable (satisfiable modulo `T`) if there is a structure `(A, S) ∈ T`
and a variable assignment `v : α → A` satisfying `φ` (Section 2, `sec:preliminaries`). -/
def IsTSatisfiable {L : Language.{u, v}} (T : SemTheory.{u, v, w} L)
    {α : Type w'} (φ : L.Formula α) : Prop :=
  ∃ (A : Type w) (_ : Nonempty A) (S : L.Structure A) (v : α → A),
    T.mem A S ∧ @Formula.Realize L A S α φ v

theorem isTSatisfiable_iff {L : Language.{u, v}} {T : SemTheory.{u, v, w} L}
    {α : Type w'} {φ : L.Formula α} :
    IsTSatisfiable T φ ↔
      ∃ (A : Type w) (_ : Nonempty A) (S : L.Structure A) (v : α → A),
        T.mem A S ∧ @Formula.Realize L A S α φ v :=
  Iff.rfl

/-- A formula `φ` is `(T, M)`-satisfiable (satisfiable modulo `T` with monotonicity specification
`M`) if there is a structure `(A, S) ∈ T` and assignment `v : α → A` satisfying both `φ` and `M`
(Section 3, Definition 2). -/
def IsTMSatisfiable {L : Language.{u, v}} [L.IsOrdered] (T : SemTheory.{u, v, w} L)
    (M : MonoSpec L) {α : Type w'} (φ : L.Formula α) : Prop :=
  ∃ (A : Type w) (_ : Nonempty A) (S : L.Structure A) (v : α → A),
    T.mem A S ∧ SatisfiesMonoSpec M S ∧ @Formula.Realize L A S α φ v

theorem isTMSatisfiable_iff {L : Language.{u, v}} [L.IsOrdered] {T : SemTheory.{u, v, w} L}
    {M : MonoSpec L} {α : Type w'} {φ : L.Formula α} :
    IsTMSatisfiable T M φ ↔
      ∃ (A : Type w) (_ : Nonempty A) (S : L.Structure A) (v : α → A),
        T.mem A S ∧ SatisfiesMonoSpec M S ∧ @Formula.Realize L A S α φ v :=
  Iff.rfl

/-- Every `(T, M)`-satisfiable formula is `T`-satisfiable. -/
theorem isTMSatisfiable_imp_isTSatisfiable {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} {M : MonoSpec L} {α : Type w'} {φ : L.Formula α}
    (h : IsTMSatisfiable T M φ) : IsTSatisfiable T φ := by
  rcases h with ⟨A, hne, S, v, hT, _, hφ⟩
  exact ⟨A, hne, S, v, hT, hφ⟩

/-- For the empty monotonicity specification, `(T, M)`-satisfiability coincides with
`T`-satisfiability. -/
theorem isTMSatisfiable_empty_iff {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} {α : Type w'} {φ : L.Formula α} :
    IsTMSatisfiable T (MonoSpec.empty L) φ ↔ IsTSatisfiable T φ := by
  constructor
  · exact isTMSatisfiable_imp_isTSatisfiable
  · rintro ⟨A, hne, S, v, hT, hφ⟩
    refine ⟨A, hne, S, v, hT, ?_, hφ⟩
    let _ : LE A := @Language.leOfStructure L A _ S
    exact fun {_} _ ↦ satisfiesArgSpec_empty _

end Papers.arxiv_2604_07496

end
