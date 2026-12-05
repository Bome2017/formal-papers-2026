module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Torstensson, "Weighted Alternating
   Tree Automata", arXiv:2608.24262, https://arxiv.org/abs/2608.24262, DOI:
   https://doi.org/10.4204/EPTCS.451.20. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Core Definitions for Weighted Alternating Tree Automata

This module defines the foundational objects of Olle Torstensson, *Weighted Alternating Tree
Automata* (`arXiv:2608.24262`, Sections 2–5):

## Main definitions

- `RankedAlphabet`, `Tree`, `TreeWithVars`: ranked alphabets, finite ordered trees `T_Σ`,
  and variable-indexed trees `T_Σ(A)` with substitution and linearity/non-deletion predicates.
- `IsLocallyFinite`: locally finite commutative semirings via `Subsemiring.closure`.
- `BoolSemiring`: the two-element Boolean semiring `(Bool, ∨, ∧, false, true)`.
- `WTA`, `WATA`, `TwoModeWATA`: weighted tree automata, weighted alternating tree automata
  (`def:wata`), and two-mode weighted alternating tree automata (Section 3.2), together with
  their recognized weighted tree languages `lang`.
- `WATA.IsInitialNormalized`, `WATA.IsDegreeAtMostOne`, `WATA.IsNormalized`, `WATA.IsPolWTA`:
  normal forms (Section 3.1) and polynomially weighted tree automata (Section 4).
- `WeightedTreeLang`, `Rec`, `RecAlt`, `RecPol`: classes of weighted tree languages.
- `TreeHom`, `invHomImage`, `applyHom`: tree homomorphisms, inverse-homomorphism closure
  `HOM ; C`, and forward homomorphism image `χ(h)(L)`.
- `langAdd`, `langHadamard`, `langSMul`, `topConcat`: basic operations on weighted tree
  languages (Section 5.1).

## Main results

- `WTA.isRec_lang`, `WATA.isRecAlt_lang`, `WATA.isRecPol_lang`: universe-polymorphic
  membership lemmas via state reindexing.
- `rec_subset_recPol`, `recPol_subset_recAlt`, `rec_subset_recAlt`: basic class inclusions.
- `TreeHom.IsDetRelabeling.finite_preimage`: deterministically relabeling tree homomorphisms
  have finite fibers, making `applyHom` well-defined on arbitrary commutative semirings.
-/

public section

namespace Papers.arxiv_2608_24262

universe u v w q q₁ q₂

/-! ### Ranked alphabets and trees -/

/-- A ranked alphabet: a finite nonempty set of symbols equipped with a rank function
having at least one nullary symbol (Section 2 of `arXiv:2608.24262`). -/
structure RankedAlphabet where
  /-- The finite type of symbols. -/
  Symbol : Type u
  /-- Finiteness of the symbol set. -/
  [fintype : Fintype Symbol]
  /-- The rank (arity) assigned to each symbol. -/
  rank : Symbol → ℕ
  /-- At least one symbol has rank `0`, ensuring the set of trees is nonempty. -/
  exists_rank_zero : ∃ σ : Symbol, rank σ = 0

instance instFintypeRankedAlphabetSymbol (S : RankedAlphabet.{u}) : Fintype S.Symbol :=
  S.fintype

instance instNonemptyRankedAlphabetSymbol (S : RankedAlphabet.{u}) : Nonempty S.Symbol :=
  let ⟨σ, _⟩ := S.exists_rank_zero
  ⟨σ⟩

/-- The maximal rank `mxrk(S)` of a ranked alphabet `S` (Section 2). -/
def RankedAlphabet.maxRank (S : RankedAlphabet.{u}) : ℕ :=
  Finset.univ.sup S.rank

/-- Every symbol's rank is bounded by `maxRank`. -/
theorem RankedAlphabet.rank_le_maxRank (S : RankedAlphabet.{u}) (σ : S.Symbol) :
    S.rank σ ≤ S.maxRank :=
  Finset.le_sup (f := S.rank) (Finset.mem_univ σ)

/-- `maxRank` is bounded by `n` iff every symbol has rank at most `n`. -/
theorem RankedAlphabet.maxRank_le_iff (S : RankedAlphabet.{u}) (n : ℕ) :
    S.maxRank ≤ n ↔ ∀ σ : S.Symbol, S.rank σ ≤ n := by
  simp only [RankedAlphabet.maxRank, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

/-- A ranked alphabet is a string alphabet if `mxrk(S) = 1` and `|S^{(0)}| = 1` (Section 2). -/
def RankedAlphabet.IsStringAlphabet (S : RankedAlphabet.{u}) : Prop :=
  S.maxRank = 1 ∧ Nat.card { σ : S.Symbol // S.rank σ = 0 } = 1

/-- Characterization of `RankedAlphabet.IsStringAlphabet`. -/
theorem RankedAlphabet.isStringAlphabet_iff (S : RankedAlphabet.{u}) :
    S.IsStringAlphabet ↔ S.maxRank = 1 ∧ Nat.card { σ : S.Symbol // S.rank σ = 0 } = 1 :=
  Iff.rfl

/-- Finite ordered labeled trees `T_S` over a ranked alphabet `S` (Section 2). -/
inductive Tree (S : RankedAlphabet.{u}) : Type u
  /-- A tree node labeled by `σ` with `rk(σ)` ordered direct subtrees. -/
  | node (σ : S.Symbol) (children : Fin (S.rank σ) → Tree S) : Tree S

instance instNonemptyTree (S : RankedAlphabet.{u}) : Nonempty (Tree S) :=
  let ⟨σ, hσ⟩ := S.exists_rank_zero
  ⟨.node σ (fun i ↦ Fin.elim0 (hσ ▸ i))⟩

/-- The number of nodes (size) of a tree `t ∈ T_S`. -/
def Tree.size {S : RankedAlphabet.{u}} : Tree S → ℕ
  | .node _ ts => 1 + ∑ i, (ts i).size

@[simp]
theorem Tree.size_node {S : RankedAlphabet.{u}} (σ : S.Symbol)
    (ts : Fin (S.rank σ) → Tree S) :
    (Tree.node σ ts).size = 1 + ∑ i, (ts i).size := by
  rfl

/-- Every tree has positive size. -/
theorem Tree.size_pos {S : RankedAlphabet.{u}} (t : Tree S) : 0 < t.size := by
  cases t with
  | node σ ts =>
    simp only [Tree.size_node]
    omega

/-- There are only finitely many trees of size at most `n` over any ranked alphabet. -/
theorem Tree.finite_size_le (S : RankedAlphabet.{u}) (n : ℕ) :
    { t : Tree S | t.size ≤ n }.Finite := by
  induction n with
  | zero =>
    have hempty : { t : Tree S | t.size ≤ 0 } = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact t.size_pos
    rw [hempty]
    exact Set.finite_empty
  | succ n ih =>
    have hsub : { t : Tree S | t.size ≤ n + 1 } ⊆
        ⋃ (σ : S.Symbol),
          Set.range (fun f : Fin (S.rank σ) → { s : Tree S | s.size ≤ n } ↦
            Tree.node σ (fun i ↦ (f i).1)) := by
      intro t ht
      cases t with
      | node σ ts =>
        simp only [Set.mem_iUnion, Set.mem_range]
        refine ⟨σ, fun i ↦ ⟨ts i, ?_⟩, rfl⟩
        have hle : (ts i).size ≤ ∑ j, (ts j).size :=
          Finset.single_le_sum (f := fun j ↦ (ts j).size)
            (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [Set.mem_ofPred_eq, Tree.size_node] at ht ⊢
        omega
    refine (Set.finite_iUnion fun σ ↦ ?_).subset hsub
    have : Finite { s : Tree S | s.size ≤ n } := ih.to_subtype
    exact Set.finite_range _

/-- Trees `T_S(A)` over a ranked alphabet `S` indexed by a variable set `A` (Section 2). -/
inductive TreeWithVars (S : RankedAlphabet.{u}) (A : Type w) : Type (max u w)
  /-- A leaf variable `a ∈ A`. -/
  | var (a : A) : TreeWithVars S A
  /-- An internal or nullary symbol node labeled by `σ`. -/
  | node (σ : S.Symbol) (children : Fin (S.rank σ) → TreeWithVars S A) : TreeWithVars S A

/-- Embed a ground tree `t ∈ T_S` into `T_S(A)`. -/
def Tree.toTreeWithVars {S : RankedAlphabet.{u}} {A : Type w} : Tree S → TreeWithVars S A
  | .node σ ts => .node σ (fun i ↦ (ts i).toTreeWithVars)

@[simp]
theorem Tree.toTreeWithVars_node {S : RankedAlphabet.{u}} {A : Type w} (σ : S.Symbol)
    (ts : Fin (S.rank σ) → Tree S) :
    (Tree.node σ ts).toTreeWithVars (A := A) =
      .node σ (fun i ↦ (ts i).toTreeWithVars) := by
  rfl

/-- Simultaneously substitute ground trees `f a ∈ T_S` for all variables `a ∈ A`. -/
def TreeWithVars.eval {S : RankedAlphabet.{u}} {A : Type w}
    (f : A → Tree S) : TreeWithVars S A → Tree S
  | .var a => f a
  | .node σ ts => .node σ (fun i ↦ (ts i).eval f)

@[simp]
theorem TreeWithVars.eval_var {S : RankedAlphabet.{u}} {A : Type w}
    (f : A → Tree S) (a : A) :
    (TreeWithVars.var (S := S) a).eval f = f a := by
  rfl

@[simp]
theorem TreeWithVars.eval_node {S : RankedAlphabet.{u}} {A : Type w}
    (f : A → Tree S) (σ : S.Symbol) (ts : Fin (S.rank σ) → TreeWithVars S A) :
    (TreeWithVars.node σ ts).eval f = .node σ (fun i ↦ (ts i).eval f) := by
  rfl

/-- Evaluating an embedded ground tree ignores the variable assignment. -/
@[simp]
theorem TreeWithVars.eval_toTreeWithVars {S : RankedAlphabet.{u}} {A : Type w}
    (f : A → Tree S) (t : Tree S) :
    t.toTreeWithVars.eval f = t := by
  induction t with
  | node σ ts ih =>
    simp only [Tree.toTreeWithVars_node, TreeWithVars.eval_node]
    congr 1
    funext i
    exact ih i

/-- Simultaneously substitute variable-indexed trees `f a ∈ T_S(B)` for variables `a ∈ A`. -/
def TreeWithVars.subst {S : RankedAlphabet.{u}} {A : Type w} {B : Type q}
    (f : A → TreeWithVars S B) : TreeWithVars S A → TreeWithVars S B
  | .var a => f a
  | .node σ ts => .node σ (fun i ↦ (ts i).subst f)

@[simp]
theorem TreeWithVars.subst_var {S : RankedAlphabet.{u}} {A : Type w} {B : Type q}
    (f : A → TreeWithVars S B) (a : A) :
    (TreeWithVars.var (S := S) a).subst f = f a := by
  rfl

@[simp]
theorem TreeWithVars.subst_node {S : RankedAlphabet.{u}} {A : Type w} {B : Type q}
    (f : A → TreeWithVars S B) (σ : S.Symbol) (ts : Fin (S.rank σ) → TreeWithVars S A) :
    (TreeWithVars.node σ ts).subst f = .node σ (fun i ↦ (ts i).subst f) := by
  rfl

/-- Number of occurrences of a variable `a` in a tree `t ∈ T_S(A)`. -/
noncomputable def TreeWithVars.countVar {S : RankedAlphabet.{u}} {A : Type w}
    (a : A) : TreeWithVars S A → ℕ
  | .var b => by
    classical
    exact if b = a then 1 else 0
  | .node _ ts => ∑ i, (ts i).countVar a

/-- A tree `t ∈ T_S(A)` is linear with respect to `U ⊆ A` if every `a ∈ U` occurs at most
once in `t` (Section 2). -/
def TreeWithVars.IsLinearOn {S : RankedAlphabet.{u}} {A : Type w}
    (U : Set A) (t : TreeWithVars S A) : Prop :=
  ∀ a ∈ U, t.countVar a ≤ 1

/-- Characterization of `TreeWithVars.IsLinearOn`. -/
theorem TreeWithVars.isLinearOn_iff {S : RankedAlphabet.{u}} {A : Type w}
    (U : Set A) (t : TreeWithVars S A) :
    t.IsLinearOn U ↔ ∀ a ∈ U, t.countVar a ≤ 1 :=
  Iff.rfl

/-- A tree `t ∈ T_S(A)` is non-deleting with respect to `U ⊆ A` if every `a ∈ U` occurs at
least once in `t` (Section 2). -/
def TreeWithVars.IsNonDeletingOn {S : RankedAlphabet.{u}} {A : Type w}
    (U : Set A) (t : TreeWithVars S A) : Prop :=
  ∀ a ∈ U, 1 ≤ t.countVar a

/-- Characterization of `TreeWithVars.IsNonDeletingOn`. -/
theorem TreeWithVars.isNonDeletingOn_iff {S : RankedAlphabet.{u}} {A : Type w}
    (U : Set A) (t : TreeWithVars S A) :
    t.IsNonDeletingOn U ↔ ∀ a ∈ U, 1 ≤ t.countVar a :=
  Iff.rfl

/-! ### Locally finite commutative semirings and the Boolean semiring -/

/-- A commutative semiring `K` is locally finite if every finite subset generates a finite
subsemiring `⟨A⟩` (Section 2). -/
def IsLocallyFinite (K : Type v) [CommSemiring K] : Prop :=
  ∀ s : Set K, s.Finite → (Subsemiring.closure s : Set K).Finite

/-- Characterization of `IsLocallyFinite`. -/
theorem isLocallyFinite_iff (K : Type v) [CommSemiring K] :
    IsLocallyFinite K ↔ ∀ s : Set K, s.Finite → (Subsemiring.closure s : Set K).Finite :=
  Iff.rfl

/-- The Boolean semiring `𝔹 = ({0, 1}, ∨, ∧, 0, 1)` (Section 2), represented as a dedicated
wrapper around `Bool` to avoid orphan instances on `Bool`. -/
@[ext]
structure BoolSemiring where
  /-- The underlying Boolean value (`false` is `0`, `true` is `1`). -/
  val : Bool
deriving DecidableEq

/-- The `CommSemiring` structure on `BoolSemiring` with `+ = (||)` and `* = (&&)`. -/
instance instCommSemiringBoolSemiring : CommSemiring BoolSemiring where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.val || b.val⟩
  mul a b := ⟨a.val && b.val⟩
  add_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      exact BoolSemiring.ext (Bool.or_assoc a b c)
  zero_add a := by
    cases a with | mk a => exact BoolSemiring.ext (Bool.false_or a)
  add_zero a := by
    cases a with | mk a => exact BoolSemiring.ext (Bool.or_false a)
  nsmul n a := if n = 0 then ⟨false⟩ else a
  nsmul_zero a := rfl
  nsmul_succ n a := by
    cases n with
    | zero =>
      cases a with | mk a => exact BoolSemiring.ext (Bool.false_or a).symm
    | succ m =>
      cases a with | mk a =>
        cases a <;> rfl
  add_comm a b := by
    cases a with | mk a => cases b with | mk b => exact BoolSemiring.ext (Bool.or_comm a b)
  mul_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      exact BoolSemiring.ext (Bool.and_assoc a b c)
  zero_mul a := by
    cases a with | mk a => exact BoolSemiring.ext (Bool.false_and a)
  mul_zero a := by
    cases a with | mk a => exact BoolSemiring.ext (Bool.and_false a)
  one_mul a := by
    cases a with | mk a => exact BoolSemiring.ext (Bool.true_and a)
  mul_one a := by
    cases a with | mk a => exact BoolSemiring.ext (Bool.and_true a)
  left_distrib a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      exact BoolSemiring.ext (Bool.and_or_distrib_left a b c)
  right_distrib a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      exact BoolSemiring.ext (Bool.and_or_distrib_right a b c)
  mul_comm a b := by
    cases a with | mk a => cases b with | mk b => exact BoolSemiring.ext (Bool.and_comm a b)

instance instFintypeBoolSemiring : Fintype BoolSemiring where
  elems := {⟨false⟩, ⟨true⟩}
  complete x := by
    cases x with
    | mk b => cases b <;> simp

instance instNontrivialBoolSemiring : Nontrivial BoolSemiring :=
  ⟨⟨0, 1, by intro h; have := congrArg BoolSemiring.val h; exact Bool.false_ne_true this⟩⟩

/-- Addition in `BoolSemiring` is idempotent (`a + a = a`). -/
@[simp]
theorem BoolSemiring.add_self (a : BoolSemiring) : a + a = a := by
  cases a with
  | mk b => cases b <;> exact BoolSemiring.ext rfl

/-- `BoolSemiring` has only two elements: `0` and `1`. -/
theorem BoolSemiring.eq_zero_or_eq_one (a : BoolSemiring) : a = 0 ∨ a = 1 := by
  cases a with
  | mk b =>
    cases b
    · left; exact BoolSemiring.ext rfl
    · right; exact BoolSemiring.ext rfl

/-- `BoolSemiring` is locally finite. -/
theorem isLocallyFinite_boolSemiring : IsLocallyFinite BoolSemiring :=
  fun _ _ ↦ Set.toFinite _

/-! ### Weighted tree languages, WTA, WATA, and two-mode WATA -/

/-- A weighted tree language `(S, L : T_S → K)` over some ranked alphabet `S` and commutative
semiring `K` (Section 2). -/
structure WeightedTreeLang (K : Type v) where
  /-- The ranked alphabet over which trees are formed. -/
  alphabet : RankedAlphabet.{u}
  /-- The weight assigned to each tree `t ∈ T_S`. -/
  weight : Tree alphabet → K

/-- A weighted tree automaton `(S, Q, Q_d, R, K, wt)` (Section 2). -/
structure WTA (S : RankedAlphabet.{u}) (Q : Type q) [Fintype Q] [Nonempty Q]
    (K : Type v) [CommSemiring K] where
  /-- The set `Q_d ⊆ Q` of designated states. -/
  designated : Finset Q
  /-- Transition rules `R_{q; σ} ⊆ Q^{rk(σ)}` for each state `q` and symbol `σ`. -/
  rules : Q → (σ : S.Symbol) → Finset (Fin (S.rank σ) → Q)
  /-- Weight mapping `wt` on transition rules. -/
  wt : Q → (σ : S.Symbol) → (Fin (S.rank σ) → Q) → K

/-- The weighted tree language `L_{A; q}` induced by state `q` of a WTA `A` (Section 2). -/
def WTA.evalState {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WTA S Q K) (q : Q) : Tree S → K
  | .node σ ts =>
    ∑ qs ∈ A.rules q σ, A.wt q σ qs * ∏ i : Fin (S.rank σ), A.evalState (qs i) (ts i)

@[simp]
theorem WTA.evalState_node {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WTA S Q K) (q : Q) (σ : S.Symbol)
    (ts : Fin (S.rank σ) → Tree S) :
    A.evalState q (.node σ ts) =
      ∑ qs ∈ A.rules q σ, A.wt q σ qs * ∏ i : Fin (S.rank σ), A.evalState (qs i) (ts i) := by
  rfl

/-- The weighted tree language `L_A` recognized by a WTA `A` (Section 2). -/
def WTA.lang {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WTA S Q K) (t : Tree S) : K :=
  ∑ q ∈ A.designated, A.evalState q t

/-- Evaluation formula for `WTA.lang`. -/
theorem WTA.lang_eq {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WTA S Q K) (t : Tree S) :
    A.lang t = ∑ q ∈ A.designated, A.evalState q t := by
  rfl

/-- Reindex the state space of a WTA along an equivalence `e : Q ≃ Q'`. -/
noncomputable def WTA.reindex {S : RankedAlphabet.{u}} {Q : Type q} {Q' : Type q₁}
    [Fintype Q] [Nonempty Q] [Fintype Q'] [Nonempty Q'] {K : Type v} [CommSemiring K]
    (A : WTA S Q K) (e : Q ≃ Q') : WTA S Q' K where
  designated := A.designated.map e.toEmbedding
  rules q' σ := by
    classical
    exact (A.rules (e.symm q') σ).image (fun qs i ↦ e (qs i))
  wt q' σ qs' := A.wt (e.symm q') σ (fun i ↦ e.symm (qs' i))

/-- Reindexing preserves state evaluation of a WTA. -/
theorem WTA.evalState_reindex {S : RankedAlphabet.{u}} {Q : Type q} {Q' : Type q₁}
    [Fintype Q] [Nonempty Q] [Fintype Q'] [Nonempty Q'] {K : Type v} [CommSemiring K]
    (A : WTA S Q K) (e : Q ≃ Q') (q : Q) (t : Tree S) :
    (A.reindex e).evalState (e q) t = A.evalState q t := by
  classical
  induction t generalizing q with
  | node σ ts ih =>
    simp only [WTA.evalState_node, WTA.reindex, Equiv.symm_apply_apply]
    have hinj : Function.Injective (fun (qs : Fin (S.rank σ) → Q) (i : Fin (S.rank σ)) ↦
        e (qs i)) := by
      intro f g hfg
      funext i
      exact e.injective (congrFun hfg i)
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun qs _ ↦ ?_
    have hwt : (fun i ↦ e.symm (e (qs i))) = qs := by
      funext i
      exact e.symm_apply_apply (qs i)
    rw [hwt]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ih i (qs i)

/-- Reindexing preserves the recognized language of a WTA. -/
theorem WTA.lang_reindex {S : RankedAlphabet.{u}} {Q : Type q} {Q' : Type q₁}
    [Fintype Q] [Nonempty Q] [Fintype Q'] [Nonempty Q'] {K : Type v} [CommSemiring K]
    (A : WTA S Q K) (e : Q ≃ Q') :
    (A.reindex e).lang = A.lang := by
  funext t
  simp only [WTA.lang_eq, WTA.reindex, Finset.sum_map, Equiv.coe_toEmbedding]
  exact Finset.sum_congr rfl fun q _ ↦ A.evalState_reindex e q t

/-- A weighted alternating tree automaton `(S, Q, K, π, δ)` (Definition 3.1 / `def:wata`). -/
structure WATA (S : RankedAlphabet.{u}) (Q : Type q) [Fintype Q] [Nonempty Q]
    (K : Type v) [CommSemiring K] where
  /-- The initial polynomial `π ∈ Pol(K, X_Q)`. -/
  init : MvPolynomial Q K
  /-- The transition mapping `δ(q, σ) ∈ Pol(K, X_{Q × [rk(σ)]})`. -/
  delta : Q → (σ : S.Symbol) → MvPolynomial (Q × Fin (S.rank σ)) K

/-- The weighted tree language `L_{A; q}` induced by state `q` of a WATA `A`
(Equation `eq:wata-sem`). -/
noncomputable def WATA.evalState {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) (q : Q) : Tree S → K
  | .node σ ts =>
    MvPolynomial.eval (fun p : Q × Fin (S.rank σ) ↦ A.evalState p.1 (ts p.2)) (A.delta q σ)

@[simp]
theorem WATA.evalState_node {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) (q : Q) (σ : S.Symbol)
    (ts : Fin (S.rank σ) → Tree S) :
    A.evalState q (.node σ ts) =
      MvPolynomial.eval (fun p : Q × Fin (S.rank σ) ↦ A.evalState p.1 (ts p.2)) (A.delta q σ) := by
  rfl

/-- The weighted tree language `L_A` recognized by a WATA `A` (Section 3). -/
noncomputable def WATA.lang {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) (t : Tree S) : K :=
  MvPolynomial.eval (fun q ↦ A.evalState q t) A.init

/-- Evaluation formula for `WATA.lang`. -/
theorem WATA.lang_eq {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) (t : Tree S) :
    A.lang t = MvPolynomial.eval (fun q ↦ A.evalState q t) A.init := by
  rfl

/-- Reindex the state space of a WATA along an equivalence `e : Q ≃ Q'`. -/
noncomputable def WATA.reindex {S : RankedAlphabet.{u}} {Q : Type q} {Q' : Type q₁}
    [Fintype Q] [Nonempty Q] [Fintype Q'] [Nonempty Q'] {K : Type v} [CommSemiring K]
    (A : WATA S Q K) (e : Q ≃ Q') : WATA S Q' K where
  init := MvPolynomial.rename e A.init
  delta q' σ := MvPolynomial.rename (fun p ↦ (e p.1, p.2)) (A.delta (e.symm q') σ)

/-- Reindexing preserves state evaluation of a WATA. -/
theorem WATA.evalState_reindex {S : RankedAlphabet.{u}} {Q : Type q} {Q' : Type q₁}
    [Fintype Q] [Nonempty Q] [Fintype Q'] [Nonempty Q'] {K : Type v} [CommSemiring K]
    (A : WATA S Q K) (e : Q ≃ Q') (q : Q) (t : Tree S) :
    (A.reindex e).evalState (e q) t = A.evalState q t := by
  induction t generalizing q with
  | node σ ts ih =>
    rw [WATA.evalState_node, WATA.evalState_node]
    change MvPolynomial.eval (fun p : Q' × Fin (S.rank σ) ↦ (A.reindex e).evalState p.1 (ts p.2))
      (MvPolynomial.rename (fun p ↦ (e p.1, p.2)) (A.delta (e.symm (e q)) σ)) = _
    rw [Equiv.symm_apply_apply, MvPolynomial.eval_rename]
    have hfun : (fun p : Q' × Fin (S.rank σ) ↦ (A.reindex e).evalState p.1 (ts p.2)) ∘
        (fun p : Q × Fin (S.rank σ) ↦ (e p.1, p.2)) =
        (fun p : Q × Fin (S.rank σ) ↦ A.evalState p.1 (ts p.2)) := by
      funext p
      exact ih p.2 p.1
    rw [hfun]

/-- Reindexing preserves the recognized language of a WATA. -/
theorem WATA.lang_reindex {S : RankedAlphabet.{u}} {Q : Type q} {Q' : Type q₁}
    [Fintype Q] [Nonempty Q] [Fintype Q'] [Nonempty Q'] {K : Type v} [CommSemiring K]
    (A : WATA S Q K) (e : Q ≃ Q') :
    (A.reindex e).lang = A.lang := by
  funext t
  rw [WATA.lang_eq, WATA.lang_eq]
  change MvPolynomial.eval (fun q' : Q' ↦ (A.reindex e).evalState q' t)
    (MvPolynomial.rename e A.init) = _
  rw [MvPolynomial.eval_rename]
  have hfun : (fun q' : Q' ↦ (A.reindex e).evalState q' t) ∘ e =
      (fun q : Q ↦ A.evalState q t) := by
    funext q
    exact A.evalState_reindex e q t
  rw [hfun]

/-- A WATA is initial-polynomial normalized if `π = ∑_{q ∈ Q'} x_q` for some `Q' ⊆ Q`
(Section 3.1). -/
def WATA.IsInitialNormalized {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) : Prop :=
  ∃ Q' : Finset Q, A.init = ∑ q ∈ Q', MvPolynomial.X q

/-- Characterization of `WATA.IsInitialNormalized`. -/
theorem WATA.isInitialNormalized_iff {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) :
    A.IsInitialNormalized ↔ ∃ Q' : Finset Q, A.init = ∑ q ∈ Q', MvPolynomial.X q :=
  Iff.rfl

/-- A WATA has transition degree at most `1` if every variable occurs with exponent at most `1`
in every monomial of every `δ(q, σ)` (Section 2 & Lemma 3.5 / `lem:degree1`). -/
def WATA.IsDegreeAtMostOne {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) : Prop :=
  ∀ (q : Q) (σ : S.Symbol) (v : Q × Fin (S.rank σ)), (A.delta q σ).degreeOf v ≤ 1

/-- Characterization of `WATA.IsDegreeAtMostOne`. -/
theorem WATA.isDegreeAtMostOne_iff {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) :
    A.IsDegreeAtMostOne ↔
      ∀ (q : Q) (σ : S.Symbol) (v : Q × Fin (S.rank σ)), (A.delta q σ).degreeOf v ≤ 1 :=
  Iff.rfl

/-- A WATA is normalized if it is initial-polynomial normalized and has transition degree
at most `1` (Section 3.1). -/
def WATA.IsNormalized {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) : Prop :=
  A.IsInitialNormalized ∧ A.IsDegreeAtMostOne

/-- Characterization of `WATA.IsNormalized`. -/
theorem WATA.isNormalized_iff {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) :
    A.IsNormalized ↔ A.IsInitialNormalized ∧ A.IsDegreeAtMostOne :=
  Iff.rfl

/-- A WATA is a polynomially weighted tree automaton (`pol-wta`) if it is initial-polynomial
normalized and every monomial of `δ(q, σ)` uses at most one state per child index
(Section 4). -/
def WATA.IsPolWTA {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) : Prop :=
  A.IsInitialNormalized ∧
    ∀ (q : Q) (σ : S.Symbol), ∀ m ∈ (A.delta q σ).support,
      ∀ (i : Fin (S.rank σ)) (q₁ q₂ : Q), m (q₁, i) ≠ 0 → m (q₂, i) ≠ 0 → q₁ = q₂

/-- Characterization of `WATA.IsPolWTA`. -/
theorem WATA.isPolWTA_iff {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) :
    A.IsPolWTA ↔
      A.IsInitialNormalized ∧
        ∀ (q : Q) (σ : S.Symbol), ∀ m ∈ (A.delta q σ).support,
          ∀ (i : Fin (S.rank σ)) (q₁ q₂ : Q), m (q₁, i) ≠ 0 → m (q₂, i) ≠ 0 → q₁ = q₂ :=
  Iff.rfl

/-- Reindexing preserves the `pol-wta` property. -/
theorem WATA.IsPolWTA.reindex {S : RankedAlphabet.{u}} {Q : Type q} {Q' : Type q₁}
    [Fintype Q] [Nonempty Q] [Fintype Q'] [Nonempty Q'] {K : Type v} [CommSemiring K]
    {A : WATA S Q K} (hA : A.IsPolWTA) (e : Q ≃ Q') :
    (A.reindex e).IsPolWTA := by
  classical
  refine ⟨?_, ?_⟩
  · rcases hA.1 with ⟨Q₀, hinit⟩
    refine ⟨Q₀.map e.toEmbedding, ?_⟩
    simp only [WATA.reindex, hinit, map_sum, MvPolynomial.rename_X, Finset.sum_map,
      Equiv.coe_toEmbedding]
  · intro q' σ m hm i q₁' q₂' h₁ h₂
    have hm' : m ∈ (MvPolynomial.rename (fun p : Q × Fin (S.rank σ) ↦ (e p.1, p.2))
        (A.delta (e.symm q') σ)).support := hm
    have hcoeff : (MvPolynomial.rename (fun p : Q × Fin (S.rank σ) ↦ (e p.1, p.2))
        (A.delta (e.symm q') σ)).coeff m ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hm'
    let eProd : Q × Fin (S.rank σ) ≃ Q' × Fin (S.rank σ) :=
      Equiv.prodCongr e (Equiv.refl _)
    have heq : (fun p : Q × Fin (S.rank σ) ↦ (e p.1, p.2)) = eProd := rfl
    rw [heq] at hcoeff
    let m₀ : Q × Fin (S.rank σ) →₀ ℕ := m.comapDomain eProd eProd.injective.injOn
    have hm₀_map : m₀.mapDomain eProd = m := by
      ext v
      rw [Finsupp.mapDomain_equiv_apply]
      simp [m₀, Finsupp.comapDomain_apply]
    have hcoeff₀ : (A.delta (e.symm q') σ).coeff m₀ ≠ 0 := by
      rw [← hm₀_map, MvPolynomial.coeff_rename_mapDomain _ eProd.injective] at hcoeff
      exact hcoeff
    have hm₀_mem : m₀ ∈ (A.delta (e.symm q') σ).support :=
      MvPolynomial.mem_support_iff.mpr hcoeff₀
    have h1' : m₀ (e.symm q₁', i) ≠ 0 := by
      simpa [m₀, eProd, Finsupp.comapDomain_apply] using h₁
    have h2' : m₀ (e.symm q₂', i) ≠ 0 := by
      simpa [m₀, eProd, Finsupp.comapDomain_apply] using h₂
    have heq' := hA.2 (e.symm q') σ m₀ hm₀_mem i (e.symm q₁') (e.symm q₂') h1' h2'
    exact e.symm.injective heq'

/-- View a WTA as an equivalent `pol-wta` (and hence WATA) (Section 4). -/
noncomputable def WTA.toWATA {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WTA S Q K) : WATA S Q K where
  init := ∑ q ∈ A.designated, MvPolynomial.X q
  delta q σ :=
    ∑ qs ∈ A.rules q σ,
      MvPolynomial.C (A.wt q σ qs) * ∏ i : Fin (S.rank σ), MvPolynomial.X (qs i, i)

/-- `WTA.toWATA` preserves state evaluation. -/
theorem WTA.evalState_toWATA {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WTA S Q K) (q : Q) (t : Tree S) :
    A.toWATA.evalState q t = A.evalState q t := by
  induction t generalizing q with
  | node σ ts ih =>
    simp only [WATA.evalState_node, WTA.toWATA, WTA.evalState_node, map_sum, map_mul,
      MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun qs _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ih i (qs i)

/-- `WTA.toWATA` recognizes the same weighted tree language. -/
theorem WTA.lang_toWATA {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WTA S Q K) :
    A.toWATA.lang = A.lang := by
  funext t
  simp only [WATA.lang_eq, WTA.toWATA, WTA.lang_eq, map_sum, MvPolynomial.eval_X]
  exact Finset.sum_congr rfl fun q _ ↦ A.evalState_toWATA q t

private lemma prod_X_eq_monomial {ι α : Type*} {K : Type v} [CommSemiring K]
    (s : Finset ι) (f : ι → α) :
    (∏ j ∈ s, (MvPolynomial.X (f j) : MvPolynomial α K)) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (f j) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ j ∈ s, f j) a = ∑ j ∈ s, f j a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

/-- Every WTA viewed as a WATA is a `pol-wta`. -/
theorem WTA.isPolWTA_toWATA {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WTA S Q K) :
    A.toWATA.IsPolWTA := by
  classical
  refine ⟨⟨A.designated, rfl⟩, ?_⟩
  intro q σ m hm i q₁ q₂ h₁ h₂
  have hmem := MvPolynomial.support_sum hm
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨qs, _, hqs⟩
  have hterm : MvPolynomial.C (A.wt q σ qs) *
      ∏ j : Fin (S.rank σ), MvPolynomial.X (qs j, j) =
      MvPolynomial.monomial (∑ j : Fin (S.rank σ), Finsupp.single (qs j, j) 1)
        (A.wt q σ qs) := by
    rw [prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hterm] at hqs
  have hmeq : m = ∑ j : Fin (S.rank σ), Finsupp.single (qs j, j) 1 := by
    have hsub := MvPolynomial.support_monomial_subset hqs
    exact Finset.mem_singleton.mp hsub
  have hval : ∀ r : Q, m (r, i) ≠ 0 → r = qs i := by
    intro r hr
    rw [hmeq, finsupp_finset_sum_apply] at hr
    have hex : ∃ j ∈ (Finset.univ : Finset (Fin (S.rank σ))),
        Finsupp.single (qs j, j) 1 (r, i) ≠ 0 := by
      by_contra h
      push Not at h
      exact hr (Finset.sum_eq_zero h)
    rcases hex with ⟨j, _, hj⟩
    rw [Finsupp.single_apply] at hj
    split_ifs at hj with heq
    · have hji : j = i := congrArg Prod.snd heq
      have hqr : qs j = r := congrArg Prod.fst heq
      rw [← hqr, hji]
    · exact absurd rfl hj
  exact (hval q₁ h₁).trans (hval q₂ h₂).symm

/-- A two-mode weighted alternating tree automaton `(S, Q_⊕, Q_⊗, R, K, ι, wt)`
(Section 3.2 of `arXiv:2608.24262`). -/
structure TwoModeWATA (S : RankedAlphabet.{u}) (QSum : Type q₁) (QProd : Type q₂)
    [Fintype QSum] [Fintype QProd] (K : Type v) [CommSemiring K] where
  /-- Transition rules `R_{q; σ} ⊆ (Q_⊕ ⊕ Q_⊗)^{rk(σ)}`. -/
  rules : (QSum ⊕ QProd) → (σ : S.Symbol) → Finset (Fin (S.rank σ) → QSum ⊕ QProd)
  /-- Initial weight mapping `ι : Q_⊕ ⊕ Q_⊗ → K`. -/
  initWeight : (QSum ⊕ QProd) → K
  /-- Rule weight mapping `wt` on transition rules. -/
  wt : (QSum ⊕ QProd) → (σ : S.Symbol) → (Fin (S.rank σ) → QSum ⊕ QProd) → K

/-- The weighted tree language `L_{A; q}` induced by state `q` of a two-mode WATA `A`
(Equation `eq:2mode-sem`). -/
noncomputable def TwoModeWATA.evalState {S : RankedAlphabet.{u}} {QSum : Type q₁}
    {QProd : Type q₂} [Fintype QSum] [Fintype QProd] {K : Type v} [CommSemiring K]
    (A : TwoModeWATA S QSum QProd K) (q : QSum ⊕ QProd) : Tree S → K
  | .node σ ts =>
    match q with
    | .inl _ =>
      ∑ qs ∈ A.rules q σ, A.wt q σ qs * ∏ i : Fin (S.rank σ), A.evalState (qs i) (ts i)
    | .inr _ =>
      if (A.rules q σ).Nonempty then
        ∏ qs ∈ A.rules q σ, A.wt q σ qs * ∏ i : Fin (S.rank σ), A.evalState (qs i) (ts i)
      else
        0

@[simp]
theorem TwoModeWATA.evalState_inl_node {S : RankedAlphabet.{u}} {QSum : Type q₁}
    {QProd : Type q₂} [Fintype QSum] [Fintype QProd] {K : Type v} [CommSemiring K]
    (A : TwoModeWATA S QSum QProd K) (q : QSum) (σ : S.Symbol)
    (ts : Fin (S.rank σ) → Tree S) :
    A.evalState (.inl q) (.node σ ts) =
      ∑ qs ∈ A.rules (.inl q) σ,
        A.wt (.inl q) σ qs * ∏ i : Fin (S.rank σ), A.evalState (qs i) (ts i) := by
  rfl

@[simp]
theorem TwoModeWATA.evalState_inr_node {S : RankedAlphabet.{u}} {QSum : Type q₁}
    {QProd : Type q₂} [Fintype QSum] [Fintype QProd] {K : Type v} [CommSemiring K]
    (A : TwoModeWATA S QSum QProd K) (q : QProd) (σ : S.Symbol)
    (ts : Fin (S.rank σ) → Tree S) :
    A.evalState (.inr q) (.node σ ts) =
      if (A.rules (.inr q) σ).Nonempty then
        ∏ qs ∈ A.rules (.inr q) σ,
          A.wt (.inr q) σ qs * ∏ i : Fin (S.rank σ), A.evalState (qs i) (ts i)
      else
        0 := by
  rfl

/-- The weighted tree language `L_A` recognized by a two-mode WATA `A` (Section 3.2). -/
noncomputable def TwoModeWATA.lang {S : RankedAlphabet.{u}} {QSum : Type q₁}
    {QProd : Type q₂} [Fintype QSum] [Fintype QProd] {K : Type v} [CommSemiring K]
    (A : TwoModeWATA S QSum QProd K) (t : Tree S) : K :=
  ∑ q : QSum ⊕ QProd, A.initWeight q * A.evalState q t

/-- Evaluation formula for `TwoModeWATA.lang`. -/
theorem TwoModeWATA.lang_eq {S : RankedAlphabet.{u}} {QSum : Type q₁} {QProd : Type q₂}
    [Fintype QSum] [Fintype QProd] {K : Type v} [CommSemiring K]
    (A : TwoModeWATA S QSum QProd K) (t : Tree S) :
    A.lang t = ∑ q : QSum ⊕ QProd, A.initWeight q * A.evalState q t := by
  rfl

/-! ### Recognizable weighted tree language classes -/

/-- A weighted tree language `L : T_S → K` is recognizable by a WTA (`L ∈ Rec(S, K)`). -/
def IsRec (S : RankedAlphabet.{u}) {K : Type v} [CommSemiring K]
    (L : Tree S → K) : Prop :=
  ∃ (Q : Type u) (_ : Fintype Q) (_ : Nonempty Q) (A : WTA S Q K), A.lang = L

/-- Characterization of `IsRec`. -/
theorem isRec_iff (S : RankedAlphabet.{u}) {K : Type v} [CommSemiring K] (L : Tree S → K) :
    IsRec S L ↔ ∃ (Q : Type u) (_ : Fintype Q) (_ : Nonempty Q) (A : WTA S Q K), A.lang = L :=
  Iff.rfl

/-- A weighted tree language `L : T_S → K` is recognized by a WATA (`L ∈ Rec_alt(S, K)`). -/
def IsRecAlt (S : RankedAlphabet.{u}) {K : Type v} [CommSemiring K]
    (L : Tree S → K) : Prop :=
  ∃ (Q : Type u) (_ : Fintype Q) (_ : Nonempty Q) (A : WATA S Q K), A.lang = L

/-- Characterization of `IsRecAlt`. -/
theorem isRecAlt_iff (S : RankedAlphabet.{u}) {K : Type v} [CommSemiring K] (L : Tree S → K) :
    IsRecAlt S L ↔ ∃ (Q : Type u) (_ : Fintype Q) (_ : Nonempty Q) (A : WATA S Q K), A.lang = L :=
  Iff.rfl

/-- A weighted tree language `L : T_S → K` is recognized by a `pol-wta`
(`L ∈ Rec_pol(S, K)`). -/
def IsRecPol (S : RankedAlphabet.{u}) {K : Type v} [CommSemiring K]
    (L : Tree S → K) : Prop :=
  ∃ (Q : Type u) (_ : Fintype Q) (_ : Nonempty Q) (A : WATA S Q K), A.IsPolWTA ∧ A.lang = L

/-- Characterization of `IsRecPol`. -/
theorem isRecPol_iff (S : RankedAlphabet.{u}) {K : Type v} [CommSemiring K] (L : Tree S → K) :
    IsRecPol S L ↔
      ∃ (Q : Type u) (_ : Fintype Q) (_ : Nonempty Q) (A : WATA S Q K),
        A.IsPolWTA ∧ A.lang = L :=
  Iff.rfl

/-- Any WTA (with states in any universe) recognizes a language in `IsRec`. -/
theorem WTA.isRec_lang {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WTA S Q K) :
    IsRec S A.lang := by
  let e : Q ≃ ULift.{u} (Fin (Fintype.card Q)) :=
    (Fintype.equivFin Q).trans Equiv.ulift.symm
  have : Nonempty (ULift.{u} (Fin (Fintype.card Q))) := e.symm.nonempty
  exact ⟨ULift.{u} (Fin (Fintype.card Q)), inferInstance, inferInstance,
    A.reindex e, A.lang_reindex e⟩

/-- Any WATA (with states in any universe) recognizes a language in `IsRecAlt`. -/
theorem WATA.isRecAlt_lang {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) :
    IsRecAlt S A.lang := by
  let e : Q ≃ ULift.{u} (Fin (Fintype.card Q)) :=
    (Fintype.equivFin Q).trans Equiv.ulift.symm
  have : Nonempty (ULift.{u} (Fin (Fintype.card Q))) := e.symm.nonempty
  exact ⟨ULift.{u} (Fin (Fintype.card Q)), inferInstance, inferInstance,
    A.reindex e, A.lang_reindex e⟩

/-- Any `pol-wta` (with states in any universe) recognizes a language in `IsRecPol`. -/
theorem WATA.isRecPol_lang {S : RankedAlphabet.{u}} {Q : Type q} [Fintype Q] [Nonempty Q]
    {K : Type v} [CommSemiring K] (A : WATA S Q K) (hA : A.IsPolWTA) :
    IsRecPol S A.lang := by
  let e : Q ≃ ULift.{u} (Fin (Fintype.card Q)) :=
    (Fintype.equivFin Q).trans Equiv.ulift.symm
  have : Nonempty (ULift.{u} (Fin (Fintype.card Q))) := e.symm.nonempty
  exact ⟨ULift.{u} (Fin (Fintype.card Q)), inferInstance, inferInstance,
    A.reindex e, hA.reindex e, A.lang_reindex e⟩

/-- The class `Rec(K)` of WTA-recognizable weighted tree languages over `K` (Section 2). -/
def Rec (K : Type v) [CommSemiring K] : Set (WeightedTreeLang.{u, v} K) :=
  { L | IsRec L.alphabet L.weight }

/-- Membership characterization for `Rec`. -/
theorem mem_rec_iff {K : Type v} [CommSemiring K] {L : WeightedTreeLang.{u, v} K} :
    L ∈ Rec.{u, v} K ↔ IsRec L.alphabet L.weight :=
  Iff.rfl

/-- The class `Rec_alt(K)` of WATA-recognizable weighted tree languages over `K` (Section 3). -/
def RecAlt (K : Type v) [CommSemiring K] : Set (WeightedTreeLang.{u, v} K) :=
  { L | IsRecAlt L.alphabet L.weight }

/-- Membership characterization for `RecAlt`. -/
theorem mem_recAlt_iff {K : Type v} [CommSemiring K] {L : WeightedTreeLang.{u, v} K} :
    L ∈ RecAlt.{u, v} K ↔ IsRecAlt L.alphabet L.weight :=
  Iff.rfl

/-- The class `Rec_pol(K)` of `pol-wta`-recognizable weighted tree languages over `K`
(Section 4). -/
def RecPol (K : Type v) [CommSemiring K] : Set (WeightedTreeLang.{u, v} K) :=
  { L | IsRecPol L.alphabet L.weight }

/-- Membership characterization for `RecPol`. -/
theorem mem_recPol_iff {K : Type v} [CommSemiring K] {L : WeightedTreeLang.{u, v} K} :
    L ∈ RecPol.{u, v} K ↔ IsRecPol L.alphabet L.weight :=
  Iff.rfl

/-- Every WTA-recognizable language is `pol-wta`-recognizable (`Rec(S, K) ⊆ Rec_pol(S, K)`). -/
theorem isRec_imp_isRecPol {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    {L : Tree S → K} (h : IsRec S L) : IsRecPol S L := by
  rcases h with ⟨Q, hF, hN, A, rfl⟩
  rw [← A.lang_toWATA]
  exact A.toWATA.isRecPol_lang A.isPolWTA_toWATA

/-- Every `pol-wta`-recognizable language is WATA-recognizable
(`Rec_pol(S, K) ⊆ Rec_alt(S, K)`). -/
theorem isRecPol_imp_isRecAlt {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    {L : Tree S → K} (h : IsRecPol S L) : IsRecAlt S L := by
  rcases h with ⟨Q, hF, hN, A, _, rfl⟩
  exact A.isRecAlt_lang

/-- `Rec(K) ⊆ Rec_pol(K)` (Section 4). -/
theorem rec_subset_recPol (K : Type v) [CommSemiring K] :
    Rec.{u, v} K ⊆ RecPol.{u, v} K :=
  fun _ h ↦ isRec_imp_isRecPol h

/-- `Rec_pol(K) ⊆ Rec_alt(K)` (Section 4). -/
theorem recPol_subset_recAlt (K : Type v) [CommSemiring K] :
    RecPol.{u, v} K ⊆ RecAlt.{u, v} K :=
  fun _ h ↦ isRecPol_imp_isRecAlt h

/-- `Rec(K) ⊆ Rec_alt(K)` (Section 4). -/
theorem rec_subset_recAlt (K : Type v) [CommSemiring K] :
    Rec.{u, v} K ⊆ RecAlt.{u, v} K :=
  (rec_subset_recPol K).trans (recPol_subset_recAlt K)

/-! ### Basic operations on weighted tree languages (Section 5.1) -/

/-- Pointwise sum `(L₁ + L₂)(t) = L₁(t) + L₂(t)` (Section 5.1). -/
def langAdd {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (L₁ L₂ : Tree S → K) (t : Tree S) : K :=
  L₁ t + L₂ t

/-- Evaluation formula for `langAdd`. -/
theorem langAdd_eq {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (L₁ L₂ : Tree S → K) (t : Tree S) :
    langAdd L₁ L₂ t = L₁ t + L₂ t := by
  rfl

/-- Pointwise Hadamard product `(L₁ · L₂)(t) = L₁(t) · L₂(t)` (Section 5.1). -/
def langHadamard {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (L₁ L₂ : Tree S → K) (t : Tree S) : K :=
  L₁ t * L₂ t

/-- Evaluation formula for `langHadamard`. -/
theorem langHadamard_eq {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (L₁ L₂ : Tree S → K) (t : Tree S) :
    langHadamard L₁ L₂ t = L₁ t * L₂ t := by
  rfl

/-- Scalar multiplication `(a · L)(t) = a · L(t)` (Section 5.1). -/
def langSMul {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (a : K) (L : Tree S → K) (t : Tree S) : K :=
  a * L t

/-- Evaluation formula for `langSMul`. -/
theorem langSMul_eq {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (a : K) (L : Tree S → K) (t : Tree S) :
    langSMul a L t = a * L t := by
  rfl

/-- Top-concatenation `top_σ(L₁, …, L_k)` (Section 5.1). -/
noncomputable def topConcat {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (σ : S.Symbol) (Ls : Fin (S.rank σ) → Tree S → K) : Tree S → K
  | .node γ ts => by
    classical
    exact if h : γ = σ then ∏ i : Fin (S.rank σ), Ls i (ts (i.cast (congrArg S.rank h.symm)))
    else 0

/-- Evaluation of `topConcat` at a matching root symbol. -/
theorem topConcat_node_self {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (σ : S.Symbol) (Ls : Fin (S.rank σ) → Tree S → K) (ts : Fin (S.rank σ) → Tree S) :
    topConcat σ Ls (.node σ ts) = ∏ i : Fin (S.rank σ), Ls i (ts i) := by
  classical
  simp only [topConcat, ↓reduceDIte, Fin.cast_refl, id_eq]

/-- Evaluation of `topConcat` at a non-matching root symbol. -/
theorem topConcat_node_ne {S : RankedAlphabet.{u}} {K : Type v} [CommSemiring K]
    (σ γ : S.Symbol) (h : γ ≠ σ) (Ls : Fin (S.rank σ) → Tree S → K)
    (ts : Fin (S.rank γ) → Tree S) :
    topConcat σ Ls (.node γ ts) = 0 := by
  classical
  simp only [topConcat, h, ↓reduceDIte]

/-! ### Tree homomorphisms (Sections 5.2 and 5.3) -/

/-- A `(S, Δ)`-tree homomorphism `h = (h_k | k ∈ ℕ)` with `h_k : S^{(k)} → T_Δ(Z_{[k]})`
(Section 5.2). -/
structure TreeHom (S : RankedAlphabet.{u}) (Δ : RankedAlphabet.{w}) where
  /-- The image template `h_k(σ) ∈ T_Δ(Z_{[rk(σ)]})` for each symbol `σ`. -/
  map : (σ : S.Symbol) → TreeWithVars Δ (Fin (S.rank σ))

/-- Recursive extension `h : T_S → T_Δ` of a tree homomorphism (Section 5.2). -/
def TreeHom.eval {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    (h : TreeHom S Δ) : Tree S → Tree Δ
  | .node σ ts => (h.map σ).eval (fun i ↦ h.eval (ts i))

@[simp]
theorem TreeHom.eval_node {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    (h : TreeHom S Δ) (σ : S.Symbol) (ts : Fin (S.rank σ) → Tree S) :
    h.eval (.node σ ts) = (h.map σ).eval (fun i ↦ h.eval (ts i)) := by
  rfl

/-- A tree homomorphism `h` is linear if every `h_k(σ)` is linear in `Z_{[k]}` (Section 5.2). -/
def TreeHom.IsLinear {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    (h : TreeHom S Δ) : Prop :=
  ∀ σ : S.Symbol, (h.map σ).IsLinearOn Set.univ

/-- Characterization of `TreeHom.IsLinear`. -/
theorem TreeHom.isLinear_iff {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    (h : TreeHom S Δ) :
    h.IsLinear ↔ ∀ σ : S.Symbol, (h.map σ).IsLinearOn Set.univ :=
  Iff.rfl

/-- A tree homomorphism `h` is non-deleting if every `h_k(σ)` is non-deleting in `Z_{[k]}`
(Section 5.2). -/
def TreeHom.IsNonDeleting {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    (h : TreeHom S Δ) : Prop :=
  ∀ σ : S.Symbol, (h.map σ).IsNonDeletingOn Set.univ

/-- Characterization of `TreeHom.IsNonDeleting`. -/
theorem TreeHom.isNonDeleting_iff {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    (h : TreeHom S Δ) :
    h.IsNonDeleting ↔ ∀ σ : S.Symbol, (h.map σ).IsNonDeletingOn Set.univ :=
  Iff.rfl

/-- A tree homomorphism `h` is productive if `h_k(σ) ∉ Z_{[k]}` for every `σ` (Section 5.2). -/
def TreeHom.IsProductive {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    (h : TreeHom S Δ) : Prop :=
  ∀ (σ : S.Symbol) (i : Fin (S.rank σ)), h.map σ ≠ .var i

/-- Characterization of `TreeHom.IsProductive`. -/
theorem TreeHom.isProductive_iff {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    (h : TreeHom S Δ) :
    h.IsProductive ↔ ∀ (σ : S.Symbol) (i : Fin (S.rank σ)), h.map σ ≠ .var i :=
  Iff.rfl

/-- A tree homomorphism `h` is deterministically relabeling if every `h_k(σ)` has the form
`γ[z₁, …, z_k]` for some `γ ∈ Δ^{(k)}` (Section 5.2). -/
def TreeHom.IsDetRelabeling {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    (h : TreeHom S Δ) : Prop :=
  ∀ σ : S.Symbol, ∃ (γ : Δ.Symbol) (heq : Δ.rank γ = S.rank σ),
    h.map σ = .node γ (fun i ↦ .var (i.cast heq))

/-- Characterization of `TreeHom.IsDetRelabeling`. -/
theorem TreeHom.isDetRelabeling_iff {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    (h : TreeHom S Δ) :
    h.IsDetRelabeling ↔
      ∀ σ : S.Symbol, ∃ (γ : Δ.Symbol) (heq : Δ.rank γ = S.rank σ),
        h.map σ = .node γ (fun i ↦ .var (i.cast heq)) :=
  Iff.rfl

/-- A deterministically relabeling tree homomorphism preserves tree size. -/
theorem TreeHom.IsDetRelabeling.size_eval {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    {h : TreeHom S Δ} (hd : h.IsDetRelabeling) (t : Tree S) :
    (h.eval t).size = t.size := by
  induction t with
  | node σ ts ih =>
    rcases hd σ with ⟨γ, heq, hmap⟩
    simp only [TreeHom.eval_node, hmap, TreeWithVars.eval_node, TreeWithVars.eval_var,
      Tree.size_node]
    congr 1
    refine Finset.sum_equiv (finCongr heq) (by simp) fun i _ ↦ ?_
    exact ih (i.cast heq)

/-- Every deterministically relabeling tree homomorphism has finite fibers `h⁻¹(s)`. -/
theorem TreeHom.IsDetRelabeling.finite_preimage {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    {h : TreeHom S Δ} (hd : h.IsDetRelabeling) (s : Tree Δ) :
    (h.eval ⁻¹' {s}).Finite := by
  refine (Tree.finite_size_le S s.size).subset fun t ht ↦ ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at ht
  simp only [Set.mem_ofPred_eq, ← hd.size_eval t, ht, le_refl]

/-- Every deterministically relabeling tree homomorphism is productive. -/
theorem TreeHom.IsDetRelabeling.isProductive {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    {h : TreeHom S Δ} (hd : h.IsDetRelabeling) : h.IsProductive := by
  intro σ i hvar
  rcases hd σ with ⟨γ, heq, hmap⟩
  rw [hmap] at hvar
  cases hvar

/-- Every deterministically relabeling tree homomorphism is linear and non-deleting. -/
theorem TreeHom.IsDetRelabeling.isLinear_and_isNonDeleting {S : RankedAlphabet.{u}}
    {Δ : RankedAlphabet.{w}} {h : TreeHom S Δ} (hd : h.IsDetRelabeling) :
    h.IsLinear ∧ h.IsNonDeleting := by
  classical
  have hcount : ∀ (σ : S.Symbol) (i : Fin (S.rank σ)), (h.map σ).countVar i = 1 := by
    intro σ i
    rcases hd σ with ⟨γ, heq, hmap⟩
    rw [hmap]
    simp only [TreeWithVars.countVar]
    trans (∑ k : Fin (S.rank σ), if k = i then (1 : ℕ) else 0)
    · refine Finset.sum_equiv (finCongr heq) (by simp) fun j _ ↦ ?_
      by_cases hji : Fin.cast heq j = i <;> simp [hji]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact ⟨fun σ i _ ↦ by rw [hcount σ i], fun σ i _ ↦ by rw [hcount σ i]⟩

/-- The forward application `χ(h)(L)(s) = ∑_{t ∈ h⁻¹(s)} L(t)` of a tree homomorphism `h`
with finite fibers to a weighted tree language `L` (Section 5.2). -/
noncomputable def applyHom {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    {K : Type v} [CommSemiring K]
    (h : TreeHom S Δ) (hfin : ∀ s : Tree Δ, (h.eval ⁻¹' {s}).Finite)
    (L : Tree S → K) (s : Tree Δ) : K :=
  ∑ t ∈ (hfin s).toFinset, L t

/-- Evaluation formula for `applyHom`. -/
theorem applyHom_eq {S : RankedAlphabet.{u}} {Δ : RankedAlphabet.{w}}
    {K : Type v} [CommSemiring K]
    (h : TreeHom S Δ) (hfin : ∀ s : Tree Δ, (h.eval ⁻¹' {s}).Finite)
    (L : Tree S → K) (s : Tree Δ) :
    applyHom h hfin L s = ∑ t ∈ (hfin s).toFinset, L t := by
  rfl

/-- The inverse-homomorphism image `HOM ; C` of a class `C` of weighted tree languages
(Sections 2 and 5.3). -/
def invHomImage {K : Type v}
    (C : Set (WeightedTreeLang.{u, v} K)) : Set (WeightedTreeLang.{u, v} K) :=
  { L | ∃ L' ∈ C, ∃ h : TreeHom L.alphabet L'.alphabet, L.weight = L'.weight ∘ h.eval }

/-- Membership characterization for `invHomImage`. -/
theorem mem_invHomImage_iff {K : Type v}
    {C : Set (WeightedTreeLang.{u, v} K)} {L : WeightedTreeLang.{u, v} K} :
    L ∈ invHomImage.{u, v} C ↔
      ∃ L' ∈ C, ∃ h : TreeHom L.alphabet L'.alphabet, L.weight = L'.weight ∘ h.eval :=
  Iff.rfl

end Papers.arxiv_2608_24262
