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

public import Papers.arxiv_2607_19160.Support
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Basic.Real.Basic
public import Cslib.Probability.PMF

import Mathlib.Data.Fintype.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# `(F, B)`-Automata and Reduction of the Top-Value Problem to Coalgebraic HFL

This module formalizes $(F, \mathbb{B})$-automata (`FBautomaton`), the extended modalities
$\widetilde{\mathrm{Mod}}$ for $(F(-) \times \mathcal{P}(\Sigma + \{\checkmark\}))$-coalgebras,
Theorem `TopValueProblem_to_HFL` reducing the top-value problem of a finite
$(F, \mathbb{B})$-automaton to the coalgebraic HFL model-checking problem (`main.tex:518-633`),
non-degenerate specializations for NFAs and probabilistic automata (`main.tex:546`), and the
Section 4 language non-emptiness remark (`main.tex:806-817`) from Tay, Beohar, and Grellois
(`arXiv:2607.19160`).

## Main definitions

- `automatonEndofunctor`, `FBAutomaton`, `FBAutomaton.IsFinite`, `FBAutomaton.runValue`,
  `FBAutomaton.val`, `FBAutomaton.language`: $(F, \mathbb{B})$-automata and their run values,
  value $\mathrm{val}(\mathbb{A})$, and accepted language (`FBautomaton`, `main.tex:518-542`,
  `806-809`).
- `powersetLabelledEndofunctor`, `liftModality`, `propModality`, `ExtendedMod`, `extendedArity`,
  `extendedInterp`: extended functor $F(-) \times \mathcal{P}(\Sigma + \{\checkmark\})$ and
  extended modalities $\widetilde{\mathrm{Mod}}$ (`main.tex:548-566`).
- `topValueCoalgebra`, `topValueFormula`: constructed coalgebra $\mathbb{S} = (S, \sigma)$ and
  HFL formula reducing the top-value problem (`main.tex:570-585`).

## Main results

- `topValueProblem_to_HFL`: main identity equating the coalgebraic HFL denotation of
  $(\mu G^{\bullet \to \bullet}. \lambda X^\bullet.
    (X \lor \bigvee_{c \in \Sigma} G(\widetilde{\Diamond}(c \land \widetilde{\heartsuit} X))))
    \checkmark$
  at $q_0$ to $\mathrm{val}(\mathbb{A})$ (`TopValueProblem_to_HFL`, `main.tex:569-633`), proved
  under the more general hypothesis `PreservesWeakPullbacksAndIntersections F` (covering both
  $\mathcal{P}$ and `PMF`), with direct corollary `topValueProblem_to_HFL_of_widePullbacks` under
  `PreservesWeakWidePullbacks F`.
- `topValueProblem_iff_satisfies`:
  $\mathrm{val}(\mathbb{A}) = \top_{\mathbb{B}} \iff
    \mathbb{S}, q_0 \Vdash^{\mathbb{B}} \varphi_{\mathbb{A}}$ (`main.tex:584`).
- `FBAutomaton.language_nonempty_iff_val_eq_top`: Section 4 sufficient condition
  (`main.tex:813-816`).
- `nfa_topValue_witness_accept`, `nfa_topValue_witness_empty`, `probAutomaton_topValue_witness`:
  unconditional non-degenerate intended-domain witnesses for NFAs and probabilistic automata.
-/

public section

namespace Papers.arxiv_2607_19160

open CategoryTheory

universe u v w

/-! ### `(F, B)`-Automata and Run Values (`FBautomaton`, `main.tex:518-546`) -/

/-- The automaton endofunctor `(F(-))^Σ × 2` on `Type u` (`main.tex:523`). -/
@[expose]
def automatonEndofunctor (F : Type u ⥤ Type u) (Alph : Type u) : Type u ⥤ Type u where
  obj Q := (Alph → F.obj Q) × Bool
  map f := TypeCat.ofHom fun p ↦ (fun c ↦ F.map f (p.1 c), p.2)
  map_id _ := by
    ext p c
    · change F.map (𝟙 _) (p.1 c) = p.1 c
      rw [F.map_id]; rfl
    · rfl
  map_comp f g := by
    ext p c
    · change F.map (f ≫ g) (p.1 c) = F.map g (F.map f (p.1 c))
      rw [F.map_comp]; rfl
    · rfl

/-- An `(F, B)`-automaton `A = (Q, Σ, Δ, q₀, ♡)` (`FBautomaton`, `main.tex:518-527`). -/
structure FBAutomaton (F : Type u ⥤ Type u) (B : Type v) [CompleteLattice B] where
  /-- Input alphabet `Σ`. -/
  Sigma : Type u
  /-- The underlying `((F(-))^Σ × 2)`-coalgebra `(Q, Δ)` with state space `Q = coalg.V`. -/
  coalg : Endofunctor.Coalgebra (automatonEndofunctor F Sigma)
  /-- The state space `Q` is non-empty. -/
  nonempty_Q : Nonempty coalg.V
  /-- The input alphabet `Σ` is non-empty. -/
  nonempty_Sigma : Nonempty Sigma
  /-- Initial state `q₀ ∈ Q`. -/
  init : coalg.V
  /-- Unary monotone predicate lifting `♡` for `F` with respect to `B`. -/
  modality : MonotonePredicateLifting F B 1

/-- An `(F, B)`-automaton is finite when both its state space `Q` and alphabet `Σ` are finite
(`main.tex:527`). -/
@[expose]
def FBAutomaton.IsFinite {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    (A : FBAutomaton F B) : Prop :=
  Finite A.coalg.V ∧ Finite A.Sigma

/-- The value `A(q, w) ∈ B` of the run of a finite word `w ∈ Σ*` on `A` starting from `q ∈ Q`
(`main.tex:529-538`). -/
def FBAutomaton.runValue {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    (A : FBAutomaton F B) (q : A.coalg.V) : List A.Sigma → B
  | [] => if (A.coalg.str q).2 then ⊤ else ⊥
  | c :: w => A.modality.apply A.coalg.V (fun _ ↦ fun q' ↦ A.runValue q' w) ((A.coalg.str q).1 c)

@[simp]
theorem FBAutomaton.runValue_nil {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    (A : FBAutomaton F B) (q : A.coalg.V) :
    A.runValue q [] = if (A.coalg.str q).2 then ⊤ else ⊥ := by rfl

@[simp]
theorem FBAutomaton.runValue_cons {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    (A : FBAutomaton F B) (q : A.coalg.V) (c : A.Sigma) (w : List A.Sigma) :
    A.runValue q (c :: w) =
      A.modality.apply A.coalg.V (fun _ q' ↦ A.runValue q' w) ((A.coalg.str q).1 c) := by rfl

/-- The value `val(A) := sup_{w ∈ Σ*} A(q₀, w)` of an `(F, B)`-automaton (`main.tex:539-541`). -/
@[expose]
def FBAutomaton.val {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    (A : FBAutomaton F B) : B :=
  ⨆ w : List A.Sigma, A.runValue A.init w

/-- The language `L(A) := { w ∈ Σ* | A(q₀, w) = ⊤_B }` of an `(F, B)`-automaton
(`main.tex:806-809`). -/
@[expose]
def FBAutomaton.language {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    (A : FBAutomaton F B) : Set (List A.Sigma) :=
  {w : List A.Sigma | A.runValue A.init w = ⊤}

/-- Section 4 remark (`main.tex:813-816`): if `⊤_B` is inaccessible by joins of subsets not
containing `⊤_B`, then non-emptiness of `L(A)` coincides with the top-value problem
`val(A) = ⊤_B`. -/
theorem FBAutomaton.language_nonempty_iff_val_eq_top {F : Type u ⥤ Type u} {B : Type v}
    [CompleteLattice B] (A : FBAutomaton F B)
    (hTop : ∀ S : Set B, sSup S = ⊤ → ⊤ ∈ S) :
    A.language.Nonempty ↔ A.val = ⊤ := by
  constructor
  · rintro ⟨w, hw⟩
    apply le_antisymm le_top
    rw [← hw]
    exact le_iSup (fun u ↦ A.runValue A.init u) w
  · intro hval
    have hs : sSup (Set.range fun w : List A.Sigma ↦ A.runValue A.init w) = ⊤ := by
      simpa [FBAutomaton.val, sSup_range] using hval
    obtain ⟨w, hw⟩ := hTop _ hs
    exact ⟨w, hw⟩

/-! ### Extended Coalgebra Functor and Modalities `Mod̃` (`main.tex:548-566`) -/

/-- The endofunctor `F(-) × P(Σ + {✓})` on `Type u`, representing `Σ + {✓}` as `Option Alph`
with `none` standing for `✓` and `some c` for `c ∈ Σ` (`main.tex:548`). -/
@[expose]
def powersetLabelledEndofunctor (F : Type u ⥤ Type u) (Alph : Type u) : Type u ⥤ Type u where
  obj S := F.obj S × Set (Option Alph)
  map f := TypeCat.ofHom fun p ↦ (F.map f p.1, p.2)
  map_id _ := by
    ext p
    · change F.map (𝟙 _) p.1 = p.1; rw [F.map_id]; rfl
    · rfl
  map_comp f g := by
    ext p
    · change F.map (f ≫ g) p.1 = F.map g (F.map f p.1); rw [F.map_comp]; rfl
    · rfl

/-- Lift an `n`-ary monotone predicate lifting `♡` for `F` to `F(-) × P(Σ + {✓})` by ignoring
the propositional label component (`main.tex:550-554`). -/
def liftModality {F : Type u ⥤ Type u} {B : Type v} [Preorder B] {n : ℕ} (Alph : Type u)
    (ℓ : MonotonePredicateLifting F B n) :
    MonotonePredicateLifting (powersetLabelledEndofunctor F Alph) B n where
  toPredicateLifting := PredicateLifting.mk'
    (fun S hs p ↦ ℓ.apply S hs p.1)
    (fun f hs p ↦ ℓ.naturality_apply f hs p.1)
  mono S f g hle p := ℓ.mono S f g hle p.1

@[simp]
theorem liftModality_apply {F : Type u ⥤ Type u} {B : Type v} [Preorder B] {n : ℕ} (Alph : Type u)
    (ℓ : MonotonePredicateLifting F B n) (S : Type u) (hs : Fin n → (S → B))
    (p : F.obj S × Set (Option Alph)) :
    (liftModality Alph ℓ).apply S hs p = ℓ.apply S hs p.1 := by rfl

/-- Nullary propositional modality `c ∈ Σ + {✓}` for `F(-) × P(Σ + {✓})` (`main.tex:555-563`):
returns `⊤_B` if `c ∈ U` and `⊥_B` otherwise. -/
noncomputable def propModality (F : Type u ⥤ Type u) (B : Type v) [CompleteLattice B]
    (Alph : Type u) (c : Option Alph) :
    MonotonePredicateLifting (powersetLabelledEndofunctor F Alph) B 0 where
  toPredicateLifting := PredicateLifting.mk'
    (fun _ _ p ↦ @ite B (c ∈ p.2) (Classical.propDecidable _) ⊤ ⊥)
    (fun _ _ _ ↦ rfl)
  mono _ _ _ _ _ := le_rfl

theorem propModality_apply (F : Type u ⥤ Type u) (B : Type v) [CompleteLattice B] (Alph : Type u)
    (c : Option Alph) (S : Type u) (hs : Fin 0 → (S → B)) (p : F.obj S × Set (Option Alph))
    [Decidable (c ∈ p.2)] :
    (propModality F B Alph c).apply S hs p = if c ∈ p.2 then ⊤ else ⊥ := by
  change (@ite B (c ∈ p.2) (Classical.propDecidable _) ⊤ ⊥) = if c ∈ p.2 then ⊤ else ⊥
  by_cases hmem : c ∈ p.2 <;> simp [hmem]

/-- The extended modality signature `Mod̃ := { ♡̃ | ♡ ∈ Mod } ∪ (Σ + {✓})` (`main.tex:564`). -/
abbrev ExtendedMod (Mod : Type w) (Alph : Type u) : Type max u w :=
  Mod ⊕ Option Alph

/-- Arity function on `Mod̃`: lifted modalities keep their arity, propositional constants are
nullary (`main.tex:550-564`). -/
@[expose]
def extendedArity {Mod : Type w} {Alph : Type u} (arity : Mod → ℕ) : ExtendedMod Mod Alph → ℕ
  | .inl m => arity m
  | .inr _ => 0

/-- Interpretation of every modality in `Mod̃` as a monotone predicate lifting for
`F(-) × P(Σ + {✓})` (`main.tex:550-565`). -/
noncomputable def extendedInterp {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    {Mod : Type w} {arity : Mod → ℕ} (Alph : Type u)
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m)) :
    ∀ m : ExtendedMod Mod Alph, MonotonePredicateLifting (powersetLabelledEndofunctor F Alph) B
      (extendedArity arity m)
  | .inl m => liftModality Alph (interp m)
  | .inr c => propModality F B Alph c

/-! ### Theorem `TopValueProblem_to_HFL` (`main.tex:569-633`) -/

/-- The `(F(-) × P(Σ + {✓}))`-coalgebra `S = (Q + (Q × Σ), σ)` constructed from an
`(F, B)`-automaton `A` and full-support elements `A_q ∈ F(Q × Σ)` (`main.tex:570-580`). -/
@[expose]
def topValueCoalgebra {F : Type u ⥤ Type u} {B : Type v} [CompleteLattice B]
    (A : FBAutomaton F B) (Aq : A.coalg.V → F.obj (A.coalg.V × A.Sigma)) :
    Endofunctor.Coalgebra (powersetLabelledEndofunctor F A.Sigma) where
  V := A.coalg.V ⊕ (A.coalg.V × A.Sigma)
  str := TypeCat.ofHom fun
    | .inl q =>
      (F.map (TypeCat.ofHom Sum.inr) (Aq q),
        if (A.coalg.str q).2 then {none} else ∅)
    | .inr (q, c) =>
      (F.map (TypeCat.ofHom Sum.inl) ((A.coalg.str q).1 c), {some c})

/-- One-letter step formula `◇̃(c ∧ ♡̃ X)` with free variable `X = 1` (`main.tex:582`). -/
@[expose]
noncomputable def topValueStepFormula {Mod : Type w} {arity : Mod → ℕ} {Alph : Type u}
    (mDiamond mHeart : Mod) (c : Alph) : Formula ℕ (ExtendedMod Mod Alph) (extendedArity arity) :=
  Formula.modal (.inl mDiamond) fun _ ↦
    (Formula.modal (.inr (some c)) Fin.elim0).and
      (Formula.modal (.inl mHeart) fun _ ↦ Formula.var 1)

/-- The recursive operator formula
`μ G^{•→•}. λ X^•. (X ∨ ⋁_{c ∈ enum} G(◇̃(c ∧ ♡̃ X)))` (`main.tex:582`). -/
@[expose]
noncomputable def topValueRecFormula {Mod : Type w} {arity : Mod → ℕ} {Alph : Type u}
    (mDiamond mHeart : Mod) (enum : List Alph) :
    Formula ℕ (ExtendedMod Mod Alph) (extendedArity arity) :=
  Formula.mu 0 (.arrow .base .base) <|
    Formula.abs 1 .base <|
      (Formula.var 1).or <|
        Formula.bigOr (enum.map fun c ↦
          (Formula.var 0).app (topValueStepFormula (arity := arity) mDiamond mHeart c))

/-- The closed base-typed coalgebraic HFL formula
`(μ G^{•→•}. λ X^•. (X ∨ ⋁_{c ∈ enum} G(◇̃(c ∧ ♡̃ X)))) ✓` (`main.tex:582`). -/
@[expose]
noncomputable def topValueFormula {Mod : Type w} {arity : Mod → ℕ} {Alph : Type u}
    (mDiamond mHeart : Mod) (enum : List Alph) :
    Formula ℕ (ExtendedMod Mod Alph) (extendedArity arity) :=
  (topValueRecFormula (arity := arity) mDiamond mHeart enum).app
    (Formula.modal (.inr none) Fin.elim0)

/-- Typing derivation proving `∅ ⊢ topValueFormula : •`. -/
theorem topValueFormula_hasType {Mod : Type w} {arity : Mod → ℕ} {Alph : Type u}
    (mDiamond mHeart : Mod) (enum : List Alph) :
    HasType ∅ (topValueFormula (arity := arity) mDiamond mHeart enum) .base := by
  have hrec : HasType ∅ (topValueRecFormula (arity := arity) mDiamond mHeart enum)
      (.arrow .base .base) := by
    refine HasType.mu (by simp) (HasType.abs (by simp [Ctx.dom_extend]) ?_)
    refine HasType.or (HasType.var_of_eq (by simp)) (HasType.bigOr ?_)
    intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨c, _, rfl⟩ := hφ
    refine HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) ?_
    refine HasType.modal fun _ ↦ HasType.and (HasType.modal fun i ↦ Fin.elim0 i) ?_
    exact HasType.modal fun _ ↦ HasType.var_of_eq (by simp)
  exact HasType.app hrec (HasType.modal fun i ↦ Fin.elim0 i)

/-- Word-indexed composition of a family of monotone predicate transformers
`step : Alph → (S → B) →o (S → B)`. -/
def iterStepOp {S : Type u} {B : Type v} [CompleteLattice B] {Alph : Type u}
    (step : Alph → (S → B) →o (S → B)) : List Alph → (S → B) →o (S → B)
  | [] => OrderHom.id
  | c :: w => (step c).comp (iterStepOp step w)

private theorem iterStepOp_append_singleton {S : Type u} {B : Type v} [CompleteLattice B]
    {Alph : Type u} (step : Alph → (S → B) →o (S → B)) (w : List Alph) (c : Alph) (h : S → B) :
    iterStepOp step (w ++ [c]) h = iterStepOp step w (step c h) := by
  induction w with
  | nil => rfl
  | cons a w' ih =>
    change step a (iterStepOp step (w' ++ [c]) h) = step a (iterStepOp step w' (step c h))
    rw [ih]

/-- Unconditional Knaster–Tarski characterization of the least fixed point of
`G ↦ (X ↦ X ⊔ ⨆ c, G (step c X))`, requiring no Scott-continuity assumptions. -/
theorem lfp_wordRecursor {S : Type u} {B : Type v} [CompleteLattice B] {Alph : Type u}
    (step : Alph → (S → B) →o (S → B)) :
    let T : ((S → B) →o (S → B)) →o ((S → B) →o (S → B)) :=
      { toFun := fun G ↦
          { toFun := fun X ↦ X ⊔ ⨆ c : Alph, G (step c X)
            monotone' := fun _ _ hX ↦
              sup_le_sup hX (iSup_mono fun c ↦ G.monotone ((step c).monotone hX)) }
        monotone' := fun _ _ hG X ↦ sup_le_sup_left (iSup_mono fun c ↦ hG (step c X)) X }
    ∀ (X : S → B) (s : S), OrderHom.lfp T X s = ⨆ w : List Alph, iterStepOp step w X s := by
  intro T X s
  let H : (S → B) →o (S → B) :=
    { toFun := fun Y t ↦ ⨆ w : List Alph, iterStepOp step w Y t
      monotone' := fun Y₁ Y₂ hY t ↦ iSup_mono fun w ↦ (iterStepOp step w).monotone hY t }
  have hle : OrderHom.lfp T ≤ H := by
    refine OrderHom.lfp_le T ?_
    intro Y t
    change Y t ⊔ (⨆ c : Alph, H (step c Y)) t ≤ H Y t
    rw [iSup_apply]
    refine sup_le ?_ (iSup_le fun c ↦ ?_)
    · exact le_iSup (fun w : List Alph ↦ iterStepOp step w Y t) []
    · change (⨆ w : List Alph, iterStepOp step w (step c Y) t) ≤ H Y t
      refine iSup_le fun w ↦ ?_
      rw [← iterStepOp_append_singleton]
      exact le_iSup (fun u : List Alph ↦ iterStepOp step u Y t) (w ++ [c])
  have hge : H ≤ OrderHom.lfp T := by
    let G := OrderHom.lfp T
    have hfix : T G ≤ G := (OrderHom.isFixedPt_lfp T).le
    have hbase : ∀ Y : S → B, Y ≤ G Y := fun Y ↦ le_trans le_sup_left (hfix Y)
    have hstep : ∀ (c : Alph) (Y : S → B), G (step c Y) ≤ G Y := fun c Y ↦
      le_trans (le_trans (le_iSup (fun c' ↦ G (step c' Y)) c) le_sup_right) (hfix Y)
    have hword : ∀ (w : List Alph) (Y : S → B), iterStepOp step w Y ≤ G Y := by
      intro w
      refine List.reverseRecOn w (fun Y ↦ hbase Y) (fun w' c ih Y ↦ ?_)
      intro t
      rw [iterStepOp_append_singleton]
      exact le_trans (ih (step c Y) t) (hstep c Y t)
    intro Y t
    exact iSup_le fun w ↦ hword w Y t
  exact le_antisymm (hle X s) (hge X s)

/-- Canonical finite list enumerating every symbol of a finite alphabet `Σ`. -/
noncomputable def finiteAlphabetList {α : Type u} (hfin : Finite α) : List α :=
  let : Fintype α := Fintype.ofFinite α
  (Finset.univ : Finset α).toList

theorem mem_finiteAlphabetList {α : Type u} (hfin : Finite α) (c : α) :
    c ∈ finiteAlphabetList hfin := by
  let : Fintype α := Fintype.ofFinite α
  simp [finiteAlphabetList]

/-- Theorem `TopValueProblem_to_HFL` (`main.tex:569-633`): for any finite `(F, B)`-automaton `A`
on a functor `F` preserving weak binary pullbacks and arbitrary intersections, given full-support
objects `A_q ∈ F(Q × Σ)` with `suppt(A_q) = {q} × Σ`, the constructed coalgebra
`topValueCoalgebra A Aq` has finite state space and the HFL formula `topValueFormula` evaluated
on it at the initial state `Sum.inl A.init` equals `val(A)`. -/
theorem topValueProblem_to_HFL {F : Type u ⥤ Type u} [PreservesWeakPullbacksAndIntersections F]
    {B : Type v} [CompleteLattice B]
    {Mod : Type w} {arity : Mod → ℕ}
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    (A : FBAutomaton F B) (hfin : A.IsFinite)
    (mDiamond mHeart : Mod)
    (hDiamondArity : arity mDiamond = 1) (hHeartArity : arity mHeart = 1)
    (hDiamond : ∀ (S : Type u) (hs : Fin (arity mDiamond) → (S → B)) (t : F.obj S),
      (interp mDiamond).apply S hs t =
        (diamondLifting F B).apply S (fun i ↦ hs (i.cast hDiamondArity.symm)) t)
    (hHeart : ∀ (S : Type u) (hs : Fin (arity mHeart) → (S → B)) (t : F.obj S),
      (interp mHeart).apply S hs t =
        A.modality.apply S (fun i ↦ hs (i.cast hHeartArity.symm)) t)
    (Aq : A.coalg.V → F.obj (A.coalg.V × A.Sigma))
    (hAq : ∀ q : A.coalg.V, suppt (Aq q) = {p : A.coalg.V × A.Sigma | p.1 = q}) :
    Finite (topValueCoalgebra A Aq).V ∧
      denoteClosed (topValueCoalgebra A Aq) (extendedInterp A.Sigma interp)
        (topValueFormula_hasType (arity := arity) mDiamond mHeart (finiteAlphabetList hfin.2))
        (Sum.inl A.init) = A.val := by
  have : Finite A.coalg.V := hfin.1
  have : Finite A.Sigma := hfin.2
  refine ⟨show Finite (A.coalg.V ⊕ (A.coalg.V × A.Sigma)) from inferInstance, ?_⟩
  let enum := finiteAlphabetList hfin.2
  have henum : ∀ c : A.Sigma, c ∈ enum := mem_finiteAlphabetList hfin.2
  let coalg := topValueCoalgebra A Aq
  let interp' := extendedInterp A.Sigma interp
  let S := coalg.V
  -- Step 1: define the one-letter semantic operator `step c : (S → B) →o (S → B)`.
  let step (c : A.Sigma) : (S → B) →o (S → B) :=
    { toFun := fun h s ↦
        (interp mDiamond).apply S
          (fun _ s' ↦
            (propModality F B A.Sigma (some c)).apply S Fin.elim0 (coalg.str s') ⊓
              (interp mHeart).apply S (fun _ ↦ h) (coalg.str s').1)
          (coalg.str s).1
      monotone' := fun h₁ h₂ hle s ↦
        (interp mDiamond).mono S _ _
          (fun _ s' ↦ inf_le_inf_left _
            ((interp mHeart).mono S _ _ (fun _ s'' ↦ hle s'') (coalg.str s').1))
          (coalg.str s).1 }
  let cmarkSem : S → B := fun s ↦
    (propModality F B A.Sigma none).apply S Fin.elim0 (coalg.str s)
  -- Step 2: identify the semantics of the recursive formula with `OrderHom.lfp T`.
  let T : ((S → B) →o (S → B)) →o ((S → B) →o (S → B)) :=
    { toFun := fun G ↦
        { toFun := fun X ↦ X ⊔ ⨆ c : A.Sigma, G (step c X)
          monotone' := fun X₁ X₂ hX ↦
            sup_le_sup hX (iSup_mono fun c ↦ G.monotone ((step c).monotone hX)) }
      monotone' := fun G₁ G₂ hG X ↦ sup_le_sup_left (iSup_mono fun c ↦ hG (step c X)) X }
  have hrecTy : HasType ∅ (topValueRecFormula (arity := arity) mDiamond mHeart enum)
      (.arrow .base .base) := by
    refine HasType.mu (by simp) (HasType.abs (by simp [Ctx.dom_extend]) ?_)
    refine HasType.or (HasType.var_of_eq (by simp)) (HasType.bigOr ?_)
    intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨c, _, rfl⟩ := hφ
    refine HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) ?_
    refine HasType.modal fun _ ↦ HasType.and (HasType.modal fun i ↦ Fin.elim0 i) ?_
    exact HasType.modal fun _ ↦ HasType.var_of_eq (by simp)
  have hcmarkTy : HasType ∅
      (Formula.modal (.inr none) Fin.elim0 :
        Formula ℕ (ExtendedMod Mod A.Sigma) (extendedArity arity)) .base :=
    HasType.modal fun i ↦ Fin.elim0 i
  have hdenoteApp :
      denoteClosed coalg interp' (topValueFormula_hasType (arity := arity) mDiamond mHeart enum) =
        (denoteClosed coalg interp' hrecTy) cmarkSem := by
    rw [denoteClosed_eq, denoteClosed_eq]
    refine (denote_app coalg interp' hrecTy hcmarkTy
      (topValueFormula_hasType (arity := arity) mDiamond mHeart enum) Env.empty).trans ?_
    congr 1
    funext s
    rw [denote_modal coalg interp' (m := .inr none) (fun i ↦ Fin.elim0 i) hcmarkTy Env.empty s]
    rfl
  have hrecEq : denoteClosed coalg interp' hrecTy = OrderHom.lfp T := by
    have hbodyTy : HasType ((∅ : Ctx ℕ).extend 0 (.arrow .base .base))
        (Formula.abs 1 .base <|
          (Formula.var 1).or <|
            Formula.bigOr (enum.map fun c ↦
              (Formula.var 0).app (topValueStepFormula (arity := arity) mDiamond mHeart c)))
        (.arrow .base .base) := by
      refine HasType.abs (by simp [Ctx.dom_extend]) ?_
      refine HasType.or (HasType.var_of_eq (by simp)) (HasType.bigOr ?_)
      intro φ hφ
      rw [List.mem_map] at hφ
      obtain ⟨c, _, rfl⟩ := hφ
      refine HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) ?_
      refine HasType.modal fun _ ↦ HasType.and (HasType.modal fun i ↦ Fin.elim0 i) ?_
      exact HasType.modal fun _ ↦ HasType.var_of_eq (by simp)
    rw [denoteClosed_eq]
    refine (denote_mu coalg interp' (by simp) hbodyTy hrecTy Env.empty).trans ?_
    congr 1
    ext G X s
    rw [denote_abs coalg interp' (by simp) hbodyTy (HasType.abs (by simp) hbodyTy)]
    have hinnerTy : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
        ((Formula.var 1).or <|
          Formula.bigOr (enum.map fun c ↦
            (Formula.var 0).app (topValueStepFormula (arity := arity) mDiamond mHeart c)))
        .base := by
      refine HasType.or (HasType.var_of_eq (by simp)) (HasType.bigOr ?_)
      intro φ hφ
      rw [List.mem_map] at hφ
      obtain ⟨c, _, rfl⟩ := hφ
      refine HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) ?_
      refine HasType.modal fun _ ↦ HasType.and (HasType.modal fun i ↦ Fin.elim0 i) ?_
      exact HasType.modal fun _ ↦ HasType.var_of_eq (by simp)
    rw [denote_abs coalg interp' (by simp [Ctx.dom_extend]) hinnerTy hbodyTy]
    have hvar1 : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
        (Formula.var 1 : Formula ℕ (ExtendedMod Mod A.Sigma) (extendedArity arity)) .base :=
      HasType.var_of_eq (by simp)
    have hlistTy : ∀ φ ∈ (enum.map fun c ↦
        (Formula.var 0).app (topValueStepFormula (arity := arity) mDiamond mHeart c)),
        HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base) φ .base := by
      intro φ hφ
      rw [List.mem_map] at hφ
      obtain ⟨c, _, rfl⟩ := hφ
      refine HasType.app (τ₁ := .base) (HasType.var_of_eq (by simp)) ?_
      refine HasType.modal fun _ ↦ HasType.and (HasType.modal fun i ↦ Fin.elim0 i) ?_
      exact HasType.modal fun _ ↦ HasType.var_of_eq (by simp)
    rw [denote_or coalg interp' hvar1 (HasType.bigOr hlistTy)]
    change denote coalg interp' hvar1 _ s ⊔
        denote coalg interp' (HasType.bigOr hlistTy) _ s =
      X s ⊔ (⨆ c : A.Sigma, G (step c X)) s
    rw [denote_var coalg interp' (by simp) hvar1, Env.update_self,
      denote_bigOr coalg interp' hlistTy, iSup_apply]
    congr 1
    have hterm : ∀ (c : A.Sigma)
        (hc : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
          ((Formula.var 0).app (topValueStepFormula (arity := arity) mDiamond mHeart c)) .base),
        denote coalg interp' hc ((Env.empty.update 0 (.arrow .base .base) G).update 1 .base X) s =
          G (step c X) s := fun c hc ↦ by
      have hGty : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
          (Formula.var 0 : Formula ℕ (ExtendedMod Mod A.Sigma) (extendedArity arity))
          (.arrow .base .base) := HasType.var_of_eq (by simp)
      have hsty : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
          (topValueStepFormula (arity := arity) mDiamond mHeart c) .base := by
        refine HasType.modal fun _ ↦ HasType.and (HasType.modal fun i ↦ Fin.elim0 i) ?_
        exact HasType.modal fun _ ↦ HasType.var_of_eq (by simp)
      rw [denote_app coalg interp' hGty hsty hc]
      rw [denote_var coalg interp' (by simp) hGty, Env.update_of_ne _ (by decide), Env.update_self]
      refine congrFun (congrArg G ?_) s
      funext s'
      have hconj : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
          ((Formula.modal (Sum.inr (some c)) Fin.elim0).and
            (Formula.modal (Sum.inl mHeart) fun _ ↦ Formula.var 1) :
              Formula ℕ (ExtendedMod Mod A.Sigma) (extendedArity arity)) .base :=
        HasType.and (HasType.modal fun i ↦ Fin.elim0 i)
          (HasType.modal fun _ ↦ HasType.var_of_eq (by simp))
      refine (denote_modal coalg interp' (m := .inl mDiamond) (fun _ ↦ hconj) hsty _ s').trans ?_
      change (interp mDiamond).apply S
          (fun _ ↦ denote coalg interp' hconj
            ((Env.empty.update 0 (.arrow .base .base) G).update 1 .base X))
          (coalg.str s').1 =
        (interp mDiamond).apply S
          (fun _ s'' ↦
            (propModality F B A.Sigma (some c)).apply S Fin.elim0 (coalg.str s'') ⊓
              (interp mHeart).apply S (fun _ ↦ X) (coalg.str s'').1)
          (coalg.str s').1
      congr 1; funext _ s''
      have hcty : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
          (Formula.modal (.inr (some c)) Fin.elim0 :
            Formula ℕ (ExtendedMod Mod A.Sigma) (extendedArity arity)) .base :=
        HasType.modal fun i ↦ Fin.elim0 i
      have hhty : HasType (((∅ : Ctx ℕ).extend 0 (.arrow .base .base)).extend 1 .base)
          (Formula.modal (.inl mHeart) fun _ ↦ Formula.var 1 :
            Formula ℕ (ExtendedMod Mod A.Sigma) (extendedArity arity)) .base :=
        HasType.modal fun _ ↦ HasType.var_of_eq (by simp)
      rw [denote_and coalg interp' hcty hhty hconj]
      change denote coalg interp' hcty _ s'' ⊓ denote coalg interp' hhty _ s'' = _
      congr 1
      · rw [denote_modal coalg interp' (m := .inr (some c)) (fun i ↦ Fin.elim0 i) hcty]
        rfl
      · rw [denote_modal coalg interp' (m := .inl mHeart) (fun _ ↦ hvar1) hhty]
        change (interp mHeart).apply S (fun _ ↦ denote coalg interp' hvar1 _) (coalg.str s'').1 =
          (interp mHeart).apply S (fun _ ↦ X) (coalg.str s'').1
        congr 1; funext _ s'''
        rw [denote_var coalg interp' (by simp) hvar1, Env.update_self]
    apply le_antisymm
    · refine iSup_le fun ⟨φ, hφ⟩ ↦ ?_
      have hφ' := hφ
      rw [List.mem_map] at hφ'
      obtain ⟨c, _, rfl⟩ := hφ'
      rw [hterm c]
      exact le_iSup (fun c' ↦ G (step c' X) s) c
    · refine iSup_le fun c ↦ ?_
      have hmem : (Formula.var 0).app (topValueStepFormula (arity := arity) mDiamond mHeart c) ∈
          enum.map fun c' ↦
            (Formula.var 0).app (topValueStepFormula (arity := arity) mDiamond mHeart c') :=
        List.mem_map_of_mem (henum c)
      rw [← hterm c (hlistTy _ hmem)]
      exact le_iSup (fun x : {χ // χ ∈ enum.map _} ↦ denote coalg interp' (hlistTy x.1 x.2) _ s)
        ⟨_, hmem⟩
  -- Step 3: induction on `w : List A.Sigma` proving `iterStepOp step w cmarkSem (inl q) = A(q, w)`.
  have hind : ∀ (w : List A.Sigma) (q : A.coalg.V),
      iterStepOp step w cmarkSem (Sum.inl q) = A.runValue q w := by
    intro w
    induction w with
    | nil =>
      intro q
      classical
      change (@ite B (none ∈ if (A.coalg.str q).2 then ({none} : Set (Option A.Sigma)) else ∅)
          (Classical.propDecidable _) ⊤ ⊥) =
        if (A.coalg.str q).2 then ⊤ else ⊥
      cases (A.coalg.str q).2 <;> simp
    | cons c w' ih =>
      intro q
      classical
      change (interp mDiamond).apply S
          (fun _ s' ↦
            (propModality F B A.Sigma (some c)).apply S Fin.elim0 (coalg.str s') ⊓
              (interp mHeart).apply S (fun _ ↦ iterStepOp step w' cmarkSem) (coalg.str s').1)
          (coalg.str (Sum.inl q)).1 =
        A.modality.apply A.coalg.V (fun _ q' ↦ A.runValue q' w') ((A.coalg.str q).1 c)
      rw [hDiamond, diamondLifting_apply]
      change (⨆ s' ∈ suppt (F.map (TypeCat.ofHom Sum.inr) (Aq q)),
          (propModality F B A.Sigma (some c)).apply S Fin.elim0 (coalg.str s') ⊓
            (interp mHeart).apply S (fun _ ↦ iterStepOp step w' cmarkSem) (coalg.str s').1) = _
      rw [suppt_map (F := F) Sum.inr (Aq q), hAq q, iSup_image]
      have hsupEq :
          (⨆ p ∈ {p : A.coalg.V × A.Sigma | p.1 = q},
            (propModality F B A.Sigma (some c)).apply S Fin.elim0 (coalg.str (Sum.inr p)) ⊓
              (interp mHeart).apply S (fun _ ↦ iterStepOp step w' cmarkSem)
                (coalg.str (Sum.inr p)).1) =
          (interp mHeart).apply S (fun _ ↦ iterStepOp step w' cmarkSem)
            (coalg.str (Sum.inr (q, c))).1 := by
        apply le_antisymm
        · refine iSup₂_le fun ⟨q', c'⟩ hq' ↦ ?_
          change q' = q at hq'
          subst hq'
          change (@ite B (some c ∈ ({some c'} : Set (Option A.Sigma)))
              (Classical.propDecidable _) ⊤ ⊥) ⊓ _ ≤ _
          by_cases hcc' : c = c'
          · subst hcc'; simp
          · simp [hcc']
        · refine le_trans ?_
            (le_iSup₂ (f := fun (p : A.coalg.V × A.Sigma) (_ : p ∈ {p | p.1 = q}) ↦
              (propModality F B A.Sigma (some c)).apply S Fin.elim0 (coalg.str (Sum.inr p)) ⊓
                (interp mHeart).apply S (fun _ ↦ iterStepOp step w' cmarkSem)
                  (coalg.str (Sum.inr p)).1) (q, c) rfl)
          change _ ≤ (@ite B (some c ∈ ({some c} : Set (Option A.Sigma)))
              (Classical.propDecidable _) ⊤ ⊥) ⊓ _
          simp
      rw [hsupEq, hHeart]
      let t : F.obj A.coalg.V := (A.coalg.str q).1 c
      change A.modality.apply (A.coalg.V ⊕ (A.coalg.V × A.Sigma))
          (fun _ ↦ iterStepOp step w' cmarkSem) (F.map (TypeCat.ofHom Sum.inl) t) =
        A.modality.apply A.coalg.V (fun _ q' ↦ A.runValue q' w') t
      rw [← A.modality.naturality_apply Sum.inl (fun _ ↦ iterStepOp step w' cmarkSem) t]
      congr 1; funext _ q'
      exact ih q'
  -- Step 4: combine Steps 2 and 3.
  rw [hdenoteApp, hrecEq, lfp_wordRecursor step cmarkSem (Sum.inl A.init)]
  exact iSup_congr fun w ↦ hind w A.init

/-- Direct specialization of Theorem `TopValueProblem_to_HFL` under the literal standing hypothesis
`PreservesWeakWidePullbacks F` of Section 3 (`main.tex:496`, `569-585`). -/
theorem topValueProblem_to_HFL_of_widePullbacks {F : Type u ⥤ Type u}
    (hWide : PreservesWeakWidePullbacks F)
    {B : Type v} [CompleteLattice B]
    {Mod : Type w} {arity : Mod → ℕ}
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    (A : FBAutomaton F B) (hfin : A.IsFinite)
    (mDiamond mHeart : Mod)
    (hDiamondArity : arity mDiamond = 1) (hHeartArity : arity mHeart = 1)
    (hDiamond : ∀ (S : Type u) (hs : Fin (arity mDiamond) → (S → B)) (t : F.obj S),
      have := preservesWeakPullbacksAndIntersections_of_widePullbacks hWide
      (interp mDiamond).apply S hs t =
        (diamondLifting F B).apply S (fun i ↦ hs (i.cast hDiamondArity.symm)) t)
    (hHeart : ∀ (S : Type u) (hs : Fin (arity mHeart) → (S → B)) (t : F.obj S),
      (interp mHeart).apply S hs t =
        A.modality.apply S (fun i ↦ hs (i.cast hHeartArity.symm)) t)
    (Aq : A.coalg.V → F.obj (A.coalg.V × A.Sigma))
    (hAq : ∀ q : A.coalg.V, suppt (Aq q) = {p : A.coalg.V × A.Sigma | p.1 = q}) :
    Finite (topValueCoalgebra A Aq).V ∧
      denoteClosed (topValueCoalgebra A Aq) (extendedInterp A.Sigma interp)
        (topValueFormula_hasType (arity := arity) mDiamond mHeart (finiteAlphabetList hfin.2))
        (Sum.inl A.init) = A.val := by
  have := preservesWeakPullbacksAndIntersections_of_widePullbacks hWide
  exact topValueProblem_to_HFL interp A hfin mDiamond mHeart hDiamondArity hHeartArity
    hDiamond hHeart Aq hAq

/-- Corollary (`main.tex:584`): `val(A) = ⊤_B` if and only if the pointed coalgebra `(S, q₀)`
satisfies `topValueFormula`. -/
theorem topValueProblem_iff_satisfies {F : Type u ⥤ Type u}
    [PreservesWeakPullbacksAndIntersections F]
    {B : Type v} [CompleteLattice B]
    {Mod : Type w} {arity : Mod → ℕ}
    (interp : ∀ m : Mod, MonotonePredicateLifting F B (arity m))
    (A : FBAutomaton F B) (hfin : A.IsFinite)
    (mDiamond mHeart : Mod)
    (hDiamondArity : arity mDiamond = 1) (hHeartArity : arity mHeart = 1)
    (hDiamond : ∀ (S : Type u) (hs : Fin (arity mDiamond) → (S → B)) (t : F.obj S),
      (interp mDiamond).apply S hs t =
        (diamondLifting F B).apply S (fun i ↦ hs (i.cast hDiamondArity.symm)) t)
    (hHeart : ∀ (S : Type u) (hs : Fin (arity mHeart) → (S → B)) (t : F.obj S),
      (interp mHeart).apply S hs t =
        A.modality.apply S (fun i ↦ hs (i.cast hHeartArity.symm)) t)
    (Aq : A.coalg.V → F.obj (A.coalg.V × A.Sigma))
    (hAq : ∀ q : A.coalg.V, suppt (Aq q) = {p : A.coalg.V × A.Sigma | p.1 = q}) :
    A.val = ⊤ ↔
      Satisfies (topValueCoalgebra A Aq) (extendedInterp A.Sigma interp) (Sum.inl A.init)
        (topValueFormula_hasType (arity := arity) mDiamond mHeart (finiteAlphabetList hfin.2)) := by
  change A.val = ⊤ ↔
    denoteClosed (topValueCoalgebra A Aq) (extendedInterp A.Sigma interp)
      (topValueFormula_hasType (arity := arity) mDiamond mHeart (finiteAlphabetList hfin.2))
      (Sum.inl A.init) = ⊤
  rw [(topValueProblem_to_HFL interp A hfin mDiamond mHeart hDiamondArity hHeartArity
    hDiamond hHeart Aq hAq).2]

/-! ### Non-Degenerate Intended-Domain Witnesses (NFA & Probabilistic Automaton) -/

/-- Unconditional joint-hypothesis witness for Theorem `TopValueProblem_to_HFL` on a non-trivial
2-state NFA over `{false, true}` accepting words containing `true` (`F = P`, `B = Bool`,
`♡ = ◇`, `main.tex:546`), demonstrating both acceptance (`val = true`) and satisfiability of all
hypotheses including `PreservesWeakWidePullbacks`. -/
theorem nfa_topValue_witness_accept :
    let A : FBAutomaton powersetFunctor.{0} Bool :=
      { Sigma := Bool
        coalg :=
          { V := Bool
            str := TypeCat.ofHom fun q ↦
              (fun c ↦ if q || c then ({true} : Set Bool) else ({false} : Set Bool), q) }
        nonempty_Q := ⟨false⟩
        nonempty_Sigma := ⟨false⟩
        init := false
        modality := diamondLifting powersetFunctor.{0} Bool }
    let Aq : Bool → Set (Bool × Bool) := fun q ↦ {p | p.1 = q}
    let interp : ∀ _ : Unit, MonotonePredicateLifting powersetFunctor.{0} Bool 1 :=
      fun _ ↦ diamondLifting powersetFunctor.{0} Bool
    A.val = true ∧
      Satisfies (topValueCoalgebra A Aq) (extendedInterp Bool interp) (Sum.inl A.init)
        (topValueFormula_hasType (arity := fun _ : Unit ↦ 1) () ()
          (finiteAlphabetList (inferInstance : Finite Bool))) := by
  intro A Aq interp
  have hval : A.val = true := by
    apply le_antisymm le_top
    have hrun : A.runValue false [true] = true := by
      rw [FBAutomaton.runValue_cons, diamondLifting_apply]
      change (⨆ s ∈ suppt (F := powersetFunctor.{0}) ({true} : Set Bool),
        if s then (⊤ : Bool) else ⊥) = true
      rw [suppt_powerset]
      simp
    change true ≤ A.val
    rw [← hrun]
    exact le_iSup (fun w : List Bool ↦ A.runValue A.init w) [true]
  refine ⟨hval, ?_⟩
  rw [← topValueProblem_iff_satisfies (F := powersetFunctor.{0}) interp A
    ⟨inferInstance, inferInstance⟩ () () rfl rfl (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) Aq
    (fun q ↦ suppt_powerset (Aq q))]
  exact hval

/-- Unconditional negative witness on a 2-state NFA with empty language (`val = false`),
showing the formula is non-trivial and refutes empty automata. -/
theorem nfa_topValue_witness_empty :
    let A : FBAutomaton powersetFunctor.{0} Bool :=
      { Sigma := Bool
        coalg :=
          { V := Bool
            str := TypeCat.ofHom fun q ↦
              (fun c ↦ if c then ({q} : Set Bool) else ({false} : Set Bool), false) }
        nonempty_Q := ⟨false⟩
        nonempty_Sigma := ⟨false⟩
        init := false
        modality := diamondLifting powersetFunctor.{0} Bool }
    let Aq : Bool → Set (Bool × Bool) := fun q ↦ {p | p.1 = q}
    let interp : ∀ _ : Unit, MonotonePredicateLifting powersetFunctor.{0} Bool 1 :=
      fun _ ↦ diamondLifting powersetFunctor.{0} Bool
    A.val = false ∧
      ¬ Satisfies (topValueCoalgebra A Aq) (extendedInterp Bool interp) (Sum.inl A.init)
        (topValueFormula_hasType (arity := fun _ : Unit ↦ 1) () ()
          (finiteAlphabetList (inferInstance : Finite Bool))) := by
  intro A Aq interp
  have hrun : ∀ (w : List Bool) (q : Bool), A.runValue q w = false := by
    intro w
    induction w with
    | nil => intro q; rfl
    | cons c w' ih =>
      intro q
      rw [FBAutomaton.runValue_cons]
      change (diamondLifting powersetFunctor.{0} Bool).apply Bool (fun _ q' ↦ A.runValue q' w')
        ((A.coalg.str q).1 c) = false
      rw [diamondLifting_apply]
      simp only [ih]
      exact le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) bot_le
  have hval : A.val = false := by
    change (⨆ w : List Bool, A.runValue A.init w) = false
    simp [hrun]
  refine ⟨hval, ?_⟩
  rw [← topValueProblem_iff_satisfies (F := powersetFunctor.{0}) interp A
    ⟨inferInstance, inferInstance⟩ () () rfl rfl (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) Aq
    (fun q ↦ suppt_powerset (Aq q)), hval]
  decide

/-- The unit interval `[0, 1] ⊆ ℝ` with its canonical `CompleteLattice` instance from
`Mathlib.Order.CompleteLatticeIntervals` (`main.tex:396`, `546`). -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- Local `CompleteLattice` instance on `UnitInterval` via `Set.Icc.completeLattice`. -/
@[expose, instance_reducible]
noncomputable def unitIntervalCompleteLattice : CompleteLattice UnitInterval :=
  have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  Set.Icc.completeLattice

/-- The expectation modality `◯_S(f)(P) = ∑_{s ∈ S} f(s) P(s)` for the discrete probability
distribution functor `PMF` with values in `[0, 1]` (`main.tex:416`, `546`). -/
noncomputable def pmfExpectationLifting :
    MonotonePredicateLifting pmfFunctor.{0} UnitInterval 1 := by
  let : CompleteLattice UnitInterval := unitIntervalCompleteLattice
  have hmem : ∀ (S : Type 0) (f : S → UnitInterval) (p : PMF S),
      (∑' s : S, (f s : ℝ) * (p s).toReal) ∈ Set.Icc (0 : ℝ) 1 := by
    intro S f p
    have hsum_p : Summable (fun s : S ↦ (p s).toReal) :=
      ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
    have hle_p : ∀ s : S, (f s : ℝ) * (p s).toReal ≤ (p s).toReal := fun s ↦
      mul_le_of_le_one_left ENNReal.toReal_nonneg (f s).2.2
    have hsum_fp : Summable (fun s : S ↦ (f s : ℝ) * (p s).toReal) :=
      Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (f s).2.1 ENNReal.toReal_nonneg) hle_p hsum_p
    refine ⟨tsum_nonneg fun s ↦ mul_nonneg (f s).2.1 ENNReal.toReal_nonneg, ?_⟩
    calc
      (∑' s : S, (f s : ℝ) * (p s).toReal) ≤ ∑' s : S, (p s).toReal :=
        hsum_fp.tsum_mono hsum_p hle_p
      _ = (∑' s : S, p s).toReal :=
        (ENNReal.tsum_toReal_eq fun s ↦ PMF.apply_ne_top p s).symm
      _ = 1 := by rw [p.tsum_coe]; simp
  refine
    { toPredicateLifting := PredicateLifting.mk'
        (fun S hs p ↦
          let p' : PMF S := p
          ⟨∑' s : S, (hs 0 s : ℝ) * (p' s).toReal, hmem S (hs 0) p'⟩)
        (fun {S S'} g hs p ↦ by
          classical
          let p' : PMF S := p
          apply Subtype.ext
          change (∑' s : S, (hs 0 (g s) : ℝ) * (p' s).toReal) =
            ∑' s' : S', (hs 0 s' : ℝ) * ((p'.map g) s').toReal
          have hsum_p : Summable (fun s : S ↦ (p' s).toReal) :=
            ENNReal.summable_toReal (by rw [p'.tsum_coe]; exact ENNReal.one_ne_top)
          have hsum_fp : Summable (fun s : S ↦ (hs 0 (g s) : ℝ) * (p' s).toReal) :=
            Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (hs 0 (g s)).2.1 ENNReal.toReal_nonneg)
              (fun s ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (hs 0 (g s)).2.2) hsum_p
          rw [← (hsum_fp.hasSum.tsum_fiberwise g).tsum_eq]
          refine tsum_congr fun s' ↦ ?_
          rw [PMF.map_apply]
          have htsum_eq : ((∑' s : S, if s' = g s then p' s else 0)).toReal =
              ∑' x : (g ⁻¹' {s'}), (p' x.1).toReal := by
            have h1 : (∑' s : S, if s' = g s then p' s else 0) =
                ∑' x : (g ⁻¹' {s'}), p' x.1 := by
              rw [tsum_subtype (s := g ⁻¹' {s'})]
              refine tsum_congr fun s ↦ ?_
              by_cases hgs : g s = s'
              · simp [Set.indicator, hgs]
              · simp [Set.indicator, hgs, Ne.symm hgs]
            rw [h1]
            exact ENNReal.tsum_toReal_eq (f := fun x : g ⁻¹' {s'} ↦ p' x.1)
              fun x ↦ PMF.apply_ne_top p' x.1
          rw [htsum_eq, ← tsum_mul_left]
          refine tsum_congr fun x ↦ ?_
          have hx : g x.1 = s' := x.2
          rw [hx])
      mono := fun S f g hle p ↦ by
        let p' : PMF S := p
        change (∑' s : S, (f 0 s : ℝ) * (p' s).toReal) ≤ ∑' s : S, (g 0 s : ℝ) * (p' s).toReal
        have hsum_p : Summable (fun s : S ↦ (p' s).toReal) :=
          ENNReal.summable_toReal (by rw [p'.tsum_coe]; exact ENNReal.one_ne_top)
        have hsum_f : Summable (fun s : S ↦ (f 0 s : ℝ) * (p' s).toReal) :=
          Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (f 0 s).2.1 ENNReal.toReal_nonneg)
            (fun s ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (f 0 s).2.2) hsum_p
        have hsum_g : Summable (fun s : S ↦ (g 0 s : ℝ) * (p' s).toReal) :=
          Summable.of_nonneg_of_le (fun s ↦ mul_nonneg (g 0 s).2.1 ENNReal.toReal_nonneg)
            (fun s ↦ mul_le_of_le_one_left ENNReal.toReal_nonneg (g 0 s).2.2) hsum_p
        exact hsum_f.tsum_mono hsum_g
          (fun s ↦ mul_le_mul_of_nonneg_right (hle 0 s) ENNReal.toReal_nonneg) }

theorem pmfExpectationLifting_apply (S : Type 0) (hs : Fin 1 → (S → UnitInterval)) (p : PMF S) :
    ((pmfExpectationLifting.apply S hs p : UnitInterval) : ℝ) =
      ∑' s : S, (hs 0 s : ℝ) * (p s).toReal := by rfl

/-- Unconditional joint-hypothesis witness for Theorem `TopValueProblem_to_HFL` on a non-trivial
2-state probabilistic automaton (`F = PMF`, `B = [0, 1]`, `♡ = ◯`, `main.tex:546`), with
non-degenerate `1/2`-transition probabilities on input `true`. -/
theorem probAutomaton_topValue_witness :
    let : CompleteLattice UnitInterval := unitIntervalCompleteLattice
    let fairCoin : PMF Bool := Cslib.Probability.PMF.uniformOfFintype Bool
    let A : FBAutomaton pmfFunctor.{0} UnitInterval :=
      { Sigma := Bool
        coalg :=
          { V := Bool
            str := TypeCat.ofHom fun q ↦
              (fun c ↦ if q || c then (if q then PMF.pure true else fairCoin) else PMF.pure false,
                q) }
        nonempty_Q := ⟨false⟩
        nonempty_Sigma := ⟨false⟩
        init := false
        modality := pmfExpectationLifting }
    let Aq : Bool → PMF (Bool × Bool) := fun q ↦
      pmfUniformOnNonemptyFinite ⟨{p : Bool × Bool | p.1 = q}, Set.toFinite _, ⟨(q, false), rfl⟩⟩
    let interp : ∀ _ : Bool, MonotonePredicateLifting pmfFunctor.{0} UnitInterval 1 :=
      fun m ↦ if m then pmfExpectationLifting else diamondLifting pmfFunctor.{0} UnitInterval
    denoteClosed (topValueCoalgebra A Aq) (extendedInterp Bool interp)
        (topValueFormula_hasType (arity := fun _ : Bool ↦ 1) false true
          (finiteAlphabetList (inferInstance : Finite Bool)))
        (Sum.inl A.init) = A.val ∧
      (1 / 2 : ℝ) ≤ (A.val : ℝ) := by
  intro _ fairCoin A Aq interp
  refine ⟨(topValueProblem_to_HFL interp A ⟨inferInstance, inferInstance⟩ false true rfl rfl
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) Aq
    (fun q ↦ suppt_pmfUniformOnNonemptyFinite _)).2, ?_⟩
  have hcoin : (fairCoin true).toReal = 1 / 2 := by
    simp [fairCoin, Cslib.Probability.PMF.uniformOfFintype_apply]
  have h1 : (A.runValue false [true] : ℝ) = 1 / 2 := by
    rw [FBAutomaton.runValue_cons]
    change ((pmfExpectationLifting.apply Bool (fun _ q' ↦ A.runValue q' []) fairCoin :
      UnitInterval) : ℝ) = 1 / 2
    rw [pmfExpectationLifting_apply, tsum_fintype, Fintype.sum_bool]
    have htop : ((A.runValue true [] : UnitInterval) : ℝ) = 1 := rfl
    have hbot : ((A.runValue false [] : UnitInterval) : ℝ) = 0 := rfl
    rw [htop, hbot, one_mul, zero_mul, add_zero, hcoin]
  have hle : A.runValue false [true] ≤ A.val :=
    le_iSup (fun w : List Bool ↦ A.runValue A.init w) [true]
  exact h1 ▸ hle

end Papers.arxiv_2607_19160
