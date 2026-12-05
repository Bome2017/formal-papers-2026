module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Shao, Mengya Yue, "The unique limit
   subvariety of the max-plus variety and finite basis properties", arXiv:2609.25843,
   https://arxiv.org/abs/2609.25843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.AddIdempotent
public import PaperLib.Algebra.Semiring.AddIdempotentWord
public import PaperLib.Algebra.Semiring.AdditivelyIdempotent
public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Varieties, Subvariety Lattices, and Commutative AI-Semiring Axioms

This module develops the lattice of varieties of constant-free additively idempotent semirings
(ai-semirings), hereditary finite basedness, limit varieties, positive-exponent powers, the
commutative ai-semiring axioms `commAiAxioms`, and the defining equations `eqA`, `eqB`, `eqP`,
`powerStabEq`, `greatestPowEq`, and `prodSquaresGreatestEq` cutting out `varA` and `varK`, proved
in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.AiClass`, `Papers.arxiv_2609_25843.AiVariety`,
  `Papers.arxiv_2609_25843.SubvarietyLattice`, `Papers.arxiv_2609_25843.mkAiVariety`,
  `Papers.arxiv_2609_25843.aiVarietyOf`, `Papers.arxiv_2609_25843.aiVarietyModels`,
  `Papers.arxiv_2609_25843.trivialAiVariety`.
- `Papers.arxiv_2609_25843.IsHereditarilyFinitelyBased`,
  `Papers.arxiv_2609_25843.IsLimitVariety`.
- `Papers.arxiv_2609_25843.powPos`, `Papers.arxiv_2609_25843.powPosTerm`,
  `Papers.arxiv_2609_25843.IsCommMul`, `Papers.arxiv_2609_25843.commAiAxioms`,
  `Papers.arxiv_2609_25843.models_commAiAxioms_iff`.
- `Papers.arxiv_2609_25843.eqA`, `Papers.arxiv_2609_25843.eqB`,
  `Papers.arxiv_2609_25843.eqP`, `Papers.arxiv_2609_25843.powerStabEq`,
  `Papers.arxiv_2609_25843.greatestPowEq`,
  `Papers.arxiv_2609_25843.prodSquaresGreatestEq`, `Papers.arxiv_2609_25843.varA`,
  `Papers.arxiv_2609_25843.varK`.

## Source correspondence

- Source file: `SY.tex` (Section 1, `\eqref{A}`, `\eqref{B}`,
  `\eqref{P}`, lines 1–89; plus shared equation definitions from Sections 5–10).

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Varieties, Subvariety Lattice, and Finite-Basis Predicates -/

section Varieties

/-- Class of bundled constant-free `addIdempSemiring`-structures in universe `0`. -/
abbrev AiClass : Type 1 :=
  Set (Bundled.{0} addIdempSemiring.Structure)

/-- Variety of constant-free `addIdempSemiring`-structures, as an `HSP`-closed element. -/
def AiVariety : Type 1 :=
  (hspClosureOperator.{0, 0, 0} addIdempSemiring).Closeds

/-- Coercion from an `AiVariety` to its underlying `AiClass`. -/
instance instCoeOutAiVarietyAiClass : CoeOut AiVariety AiClass := ⟨Subtype.val⟩

/-- Membership of a bundled structure in an `AiVariety`. -/
instance instMembershipBundledAiVariety :
    Membership (Bundled.{0} addIdempSemiring.Structure) AiVariety :=
  ⟨fun V B ↦ B ∈ (V : AiClass)⟩

/-- Complete lattice structure on `AiVariety`, lifted along `hspClosureOperator`. -/
instance instCompleteLatticeAiVariety : CompleteLattice AiVariety :=
  (hspClosureOperator.{0, 0, 0} addIdempSemiring).gi.liftCompleteLattice

/-- Extensionality for `AiVariety`. -/
@[ext] theorem AiVariety.ext {U V : AiVariety} (h : (U : AiClass) = (V : AiClass)) : U = V :=
  Subtype.ext h

/-- Membership in `V : AiVariety` coincides with membership in `(V : AiClass)`. -/
@[simp, grind =] theorem AiVariety.mem_iff {B : Bundled.{0} addIdempSemiring.Structure}
    {V : AiVariety} : B ∈ V ↔ B ∈ (V : AiClass) := Iff.rfl

/-- Order on `AiVariety` is inclusion of underlying classes. -/
@[simp, grind =] theorem AiVariety.le_iff {U V : AiVariety} :
    U ≤ V ↔ (U : AiClass) ⊆ (V : AiClass) := Iff.rfl

/-- Strict order on `AiVariety` is strict inclusion of underlying classes. -/
@[simp, grind =] theorem AiVariety.lt_iff {U V : AiVariety} :
    U < V ↔ (U : AiClass) ⊂ (V : AiClass) := Iff.rfl

/-- Underlying class of any `AiVariety` is closed under `hspClosureOperator`. -/
theorem AiVariety.isClosed (V : AiVariety) :
    (hspClosureOperator.{0, 0, 0} addIdempSemiring).IsClosed (V : AiClass) :=
  Subtype.property V

/-- Underlying class of any `AiVariety` is an equational variety. -/
theorem AiVariety.isEquationalVariety (V : AiVariety) : IsEquationalVariety (V : AiClass) :=
  isEquationalVariety_iff_eq_classHSP.mpr (hspClosureOperator_isClosed_iff.mp V.isClosed).symm

/-- Binary infimum in `AiVariety` has underlying class equal to intersection. -/
@[simp, grind =] theorem AiVariety.coe_inf (U V : AiVariety) :
    ((U ⊓ V : AiVariety) : AiClass) = (U : AiClass) ∩ (V : AiClass) := rfl

/-- Lattice of subvarieties of `U : AiVariety`, inheriting `CompleteLattice` from `Set.Iic U`. -/
abbrev SubvarietyLattice (U : AiVariety) : Type 1 := Set.Iic U

/-- Construct an `AiVariety` from an `AiClass` proved to be an equational variety. -/
def mkAiVariety (K : AiClass) (hK : IsEquationalVariety K) : AiVariety :=
  ⟨K, hspClosureOperator_isClosed_iff.mpr (isEquationalVariety_iff_eq_classHSP.mp hK).symm⟩

/-- Underlying class of `mkAiVariety K hK`. -/
@[simp, grind =] theorem coe_mkAiVariety (K : AiClass) (hK : IsEquationalVariety K) :
    (mkAiVariety K hK : AiClass) = K := rfl

/-- Equational variety generated by an `AddIdempSemiring S`. -/
def aiVarietyOf (S : Type) [AddIdempSemiring S] : AiVariety :=
  mkAiVariety (AddIdempSemiring.variety S) (AddIdempSemiring.isEquationalVariety_variety S)

/-- Underlying class of `aiVarietyOf S`. -/
@[simp, grind =] theorem coe_aiVarietyOf (S : Type) [AddIdempSemiring S] :
    (aiVarietyOf S : AiClass) = AddIdempSemiring.variety S := rfl

/-- Membership in `aiVarietyOf S` holds iff every identity of `S` holds in the structure. -/
theorem mem_aiVarietyOf_iff {S : Type} [AddIdempSemiring S]
    {B : Bundled.{0} addIdempSemiring.Structure} :
    B ∈ aiVarietyOf S ↔ ∀ e : addIdempSemiring.FinEquation,
      SatisfiesEquation S e.2.1 e.2.2 → SatisfiesEquation B e.2.1 e.2.2 :=
  AddIdempSemiring.mem_variety_iff

/-- Every `AddIdempSemiring S` belongs to `aiVarietyOf S`. -/
theorem bundled_mem_aiVarietyOf (S : Type) [AddIdempSemiring S] :
    AddIdempSemiring.bundled S ∈ aiVarietyOf S :=
  mem_aiVarietyOf_iff.mpr fun _ h ↦ h

/-- Equational variety defined by a set `E` of finitary `addIdempSemiring`-equations. -/
def aiVarietyModels (E : Set addIdempSemiring.FinEquation) : AiVariety :=
  mkAiVariety (modelsFinEquations.{0, 0, 0} E) (isEquationalVariety_modelsFinEquations E)

/-- Underlying class of `aiVarietyModels E`. -/
@[simp, grind =] theorem coe_aiVarietyModels (E : Set addIdempSemiring.FinEquation) :
    (aiVarietyModels E : AiClass) = modelsFinEquations.{0, 0, 0} E := rfl

/-- Membership in `aiVarietyModels E` holds iff every equation in `E` holds. -/
theorem mem_aiVarietyModels_iff {E : Set addIdempSemiring.FinEquation}
    {B : Bundled.{0} addIdempSemiring.Structure} :
    B ∈ aiVarietyModels E ↔ ∀ e ∈ E, SatisfiesEquation B e.2.1 e.2.2 :=
  mem_modelsFinEquations_iff

/-- The trivial ai-semiring variety `⊥` in `AiVariety`. -/
def trivialAiVariety : AiVariety := ⊥

/-- Definitional equality for `trivialAiVariety`. -/
theorem trivialAiVariety_def : trivialAiVariety = ⊥ := rfl

/-- Underlying class of `trivialAiVariety` is the model class of `Set.univ`. -/
theorem coe_trivialAiVariety :
    (trivialAiVariety : AiClass) = modelsFinEquations.{0, 0, 0} Set.univ := by
  change (hspClosureOperator.{0, 0, 0} addIdempSemiring ∅ : AiClass) = _
  rw [hspClosureOperator_apply, ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    finEquationalTheory_empty]

/-- A bundled structure lies in `trivialAiVariety` iff its carrier is subsingleton. -/
theorem mem_trivialAiVariety_iff {B : Bundled.{0} addIdempSemiring.Structure} :
    B ∈ trivialAiVariety ↔ Subsingleton B := by
  rw [AiVariety.mem_iff, coe_trivialAiVariety, mem_modelsFinEquations_iff]
  refine ⟨fun h ↦ ⟨fun x y ↦ h ⟨2, .var 0, .var 1⟩ (Set.mem_univ _) ![x, y]⟩,
    fun _ _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Scoped `AddIdempSemiring` instance on `PUnit`. -/
scoped instance instAddIdempSemiringPUnit : AddIdempSemiring PUnit where
  add _ _ := .unit
  mul _ _ := .unit
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  add_self _ := rfl
  mul_assoc _ _ _ := rfl
  left_distrib _ _ _ := rfl
  right_distrib _ _ _ := rfl

/-- The trivial variety `trivialAiVariety` equals `aiVarietyOf PUnit`. -/
theorem trivialAiVariety_eq_aiVarietyOf_punit : trivialAiVariety = aiVarietyOf PUnit := by
  apply AiVariety.ext
  rw [coe_trivialAiVariety, coe_aiVarietyOf]
  ext B
  rw [mem_modelsFinEquations_iff, AddIdempSemiring.mem_variety_iff]
  exact ⟨fun h e _ ↦ h e (Set.mem_univ _),
    fun h e _ ↦ h e (@SatisfiesEquation.punit addIdempSemiring _ e.2.1 e.2.2)⟩

/-- An `AiClass` `V` is hereditarily finitely based if `V` is an equational variety and every
subvariety `W ⊆ V` is finitely based. -/
def IsHereditarilyFinitelyBased (V : AiClass) : Prop :=
  IsEquationalVariety V ∧
    ∀ W : AiClass, IsEquationalVariety W → W ⊆ V → IsFinitelyBasedClass W

/-- Definitional equality for `IsHereditarilyFinitelyBased`. -/
theorem isHereditarilyFinitelyBased_def (V : AiClass) :
    IsHereditarilyFinitelyBased V =
      (IsEquationalVariety V ∧
        ∀ W : AiClass, IsEquationalVariety W → W ⊆ V → IsFinitelyBasedClass W) := rfl

/-- Equivalence characterization for `IsHereditarilyFinitelyBased`. -/
@[simp, grind =] theorem isHereditarilyFinitelyBased_iff {V : AiClass} :
    IsHereditarilyFinitelyBased V ↔
      IsEquationalVariety V ∧
        ∀ W : AiClass, IsEquationalVariety W → W ⊆ V → IsFinitelyBasedClass W := Iff.rfl

/-- Every hereditarily finitely based class is an equational variety. -/
theorem IsHereditarilyFinitelyBased.isEquationalVariety {V : AiClass}
    (h : IsHereditarilyFinitelyBased V) : IsEquationalVariety V := h.1

/-- Every hereditarily finitely based variety is finitely based. -/
theorem IsHereditarilyFinitelyBased.isFinitelyBasedClass {V : AiClass}
    (h : IsHereditarilyFinitelyBased V) : IsFinitelyBasedClass V :=
  h.2 V h.1 Set.Subset.rfl

/-- An `AiClass` `V` is a limit variety if it is a nonfinitely based equational variety all of
whose proper subvarieties are finitely based. -/
def IsLimitVariety (V : AiClass) : Prop :=
  IsEquationalVariety V ∧ ¬ IsFinitelyBasedClass V ∧
    ∀ W : AiClass, IsEquationalVariety W → W ⊂ V → IsFinitelyBasedClass W

/-- Definitional equality for `IsLimitVariety`. -/
theorem isLimitVariety_def (V : AiClass) :
    IsLimitVariety V =
      (IsEquationalVariety V ∧ ¬ IsFinitelyBasedClass V ∧
        ∀ W : AiClass, IsEquationalVariety W → W ⊂ V → IsFinitelyBasedClass W) := rfl

/-- Equivalence characterization for `IsLimitVariety`. -/
@[simp, grind =] theorem isLimitVariety_iff {V : AiClass} :
    IsLimitVariety V ↔
      IsEquationalVariety V ∧ ¬ IsFinitelyBasedClass V ∧
        ∀ W : AiClass, IsEquationalVariety W → W ⊂ V → IsFinitelyBasedClass W := Iff.rfl

end Varieties

/-! ### Positive Powers, Commutative Axioms, and Defining Equations -/

section AxiomsAndEquations

/-- Positive power `x^k` (`k ≥ 1`) in a multiplicative magma via `powSucc x (k - 1)`. -/
def powPos {M : Type*} [Mul M] (x : M) (k : ℕ) : M :=
  AddIdempSemiring.powSucc x (k - 1)

/-- Definitional equality for `powPos`. -/
theorem powPos_def {M : Type*} [Mul M] (x : M) (k : ℕ) :
    powPos x k = AddIdempSemiring.powSucc x (k - 1) := rfl

/-- Base case `k = 1` for `powPos`. -/
@[simp, grind =] theorem powPos_one {M : Type*} [Mul M] (x : M) : powPos x 1 = x := rfl

/-- Square case `k = 2` for `powPos`. -/
@[simp, grind =] theorem powPos_two {M : Type*} [Mul M] (x : M) : powPos x 2 = x * x := rfl

/-- Step law `powPos x (k + 1) = powPos x k * x` for `k ≥ 1`. -/
theorem powPos_succ {M : Type*} [Mul M] (x : M) {k : ℕ} (hk : 1 ≤ k) :
    powPos x (k + 1) = powPos x k * x := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨m, rfl⟩
  rfl

/-- Positive power term `t^k` (`k ≥ 1`) in `addIdempSemiring`. -/
def powPosTerm {α : Type*} (t : addIdempSemiring.Term α) (k : ℕ) : addIdempSemiring.Term α :=
  AddIdempSemiring.powSuccTerm t (k - 1)

/-- Definitional equality for `powPosTerm`. -/
theorem powPosTerm_def {α : Type*} (t : addIdempSemiring.Term α) (k : ℕ) :
    powPosTerm t k = AddIdempSemiring.powSuccTerm t (k - 1) := rfl

/-- Base case `k = 1` for `powPosTerm`. -/
@[simp, grind =] theorem powPosTerm_one {α : Type*} (t : addIdempSemiring.Term α) :
    powPosTerm t 1 = t := rfl

/-- Step law for `powPosTerm t (k + 1)` when `k ≥ 1`. -/
theorem powPosTerm_succ {α : Type*} (t : addIdempSemiring.Term α) {k : ℕ} (hk : 1 ≤ k) :
    powPosTerm t (k + 1) = AddIdempSemiring.mulTerm (powPosTerm t k) t := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨m, rfl⟩
  rfl

/-- Realization of `powPosTerm t k` evaluates to `powPos (t.realize v) k`. -/
@[simp, grind =] theorem realize_powPosTerm {S α : Type*} [Add S] [Mul S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (t : addIdempSemiring.Term α) (k : ℕ) (v : α → S) :
    (powPosTerm t k).realize v = powPos (t.realize v) k :=
  AddIdempSemiring.realize_powSuccTerm t (k - 1) v

/-- Substitution distributes into `powPosTerm`. -/
@[simp, grind =] theorem subst_powPosTerm {α β : Type*} (t : addIdempSemiring.Term α) (k : ℕ)
    (σ : α → addIdempSemiring.Term β) :
    (powPosTerm t k).subst σ = powPosTerm (t.subst σ) k :=
  AddIdempSemiring.subst_powSuccTerm t (k - 1) σ

/-- Variable set of `powPosTerm t k` equals `t.varFinset`. -/
@[simp, grind =] theorem varFinset_powPosTerm {α : Type*} [DecidableEq α]
    (t : addIdempSemiring.Term α) (k : ℕ) : (powPosTerm t k).varFinset = t.varFinset :=
  AddIdempSemiring.varFinset_powSuccTerm t (k - 1)

/-- Prop-valued mixin asserting multiplicative commutativity on a magma `(S, *)`. -/
class IsCommMul (S : Type*) [Mul S] : Prop where
  /-- Multiplication is commutative. -/
  mul_comm : ∀ a b : S, a * b = b * a

/-- Every `CommSemigroup` satisfies `IsCommMul`. -/
instance instIsCommMulOfCommSemigroup {S : Type*} [CommSemigroup S] : IsCommMul S :=
  ⟨_root_.mul_comm⟩

/-- Multiplicative commutativity equation `x₀ * x₁ ≈ x₁ * x₀`. -/
def mulCommEq : addIdempSemiring.FinEquation :=
  ⟨2, AddIdempSemiring.mulTerm (.var 0) (.var 1), AddIdempSemiring.mulTerm (.var 1) (.var 0)⟩

/-- Definitional equality for `mulCommEq`. -/
theorem mulCommEq_def :
    mulCommEq = ⟨2, AddIdempSemiring.mulTerm (.var 0) (.var 1),
      AddIdempSemiring.mulTerm (.var 1) (.var 0)⟩ := rfl

/-- Finite equational basis for commutative constant-free ai-semirings. -/
def commAiAxioms : Finset addIdempSemiring.FinEquation :=
  insert mulCommEq AddIdempSemiring.aiAxioms

/-- Definitional equality for `commAiAxioms`. -/
theorem commAiAxioms_def :
    commAiAxioms = insert mulCommEq AddIdempSemiring.aiAxioms := rfl

/-- Every axiom in `commAiAxioms` uses at most `3` variables. -/
theorem arity_le_of_mem_commAiAxioms : ∀ e ∈ commAiAxioms, e.1 ≤ 3 := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl | heai
  · decide
  · rw [AddIdempSemiring.aiAxioms_def, Finset.mem_image] at heai
    rcases heai with ⟨ax, _, rfl⟩
    cases ax <;> decide

/-- Every compatible commutative `AddIdempSemiring` satisfies all axioms in `commAiAxioms`. -/
theorem satisfies_commAiAxioms {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S] :
    ∀ e ∈ commAiAxioms, SatisfiesEquation S e.2.1 e.2.2 := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl | heai
  · rw [mulCommEq_def, satisfiesEquation_iff]
    intro v
    simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var]
    exact IsCommMul.mul_comm _ _
  · exact AddIdempSemiring.satisfies_aiAxioms e heai

/-- Every axiom in `commAiAxioms` belongs to `finEqTheory` of any compatible commutative
ai-semiring. -/
theorem commAiAxioms_subset_finEqTheory {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S] :
    (commAiAxioms : Set addIdempSemiring.FinEquation) ⊆ finEqTheory addIdempSemiring S :=
  fun e he ↦ mem_finEqTheory_iff.mpr (satisfies_commAiAxioms e (Finset.mem_coe.mp he))

/-- Construct a `CommSemigroup` on `S` from an `addIdempSemiring.Structure` modeling
`commAiAxioms`. -/
@[instance_reducible] def commSemigroupOfModels (S : Type*) [addIdempSemiring.Structure S]
    (h : ∀ e ∈ commAiAxioms, SatisfiesEquation S e.2.1 e.2.2) : CommSemigroup S :=
  let inst1 := AddIdempSemiring.addIdempSemiringOfModels S
    (fun e he ↦ h e (Finset.mem_insert_of_mem he))
  { toSemigroup := inst1.toSemigroup
    mul_comm a b := by
      have hm := h mulCommEq (Finset.mem_insert_self _ _) (![a, b] : Fin 2 → S)
      change Term.realize (![a, b] : Fin 2 → S) (AddIdempSemiring.mulTerm (.var 0) (.var 1)) =
        Term.realize (![a, b] : Fin 2 → S) (AddIdempSemiring.mulTerm (.var 1) (.var 0)) at hm
      change Structure.funMap addIdempMulFunc ![a, b] = Structure.funMap addIdempMulFunc ![b, a]
      have hl : Term.realize (![a, b] : Fin 2 → S) (AddIdempSemiring.mulTerm (.var 0) (.var 1)) =
          Structure.funMap addIdempMulFunc ![a, b] := by
        rw [AddIdempSemiring.mulTerm_def, Term.realize_func]
        congr 1; funext i; fin_cases i <;> rfl
      have hr : Term.realize (![a, b] : Fin 2 → S) (AddIdempSemiring.mulTerm (.var 1) (.var 0)) =
          Structure.funMap addIdempMulFunc ![b, a] := by
        rw [AddIdempSemiring.mulTerm_def, Term.realize_func]
        congr 1; funext i; fin_cases i <;> rfl
      rw [← hl, ← hr]
      exact hm }

private lemma eq_of_structure_fields {M : Type*} {s₁ s₂ : addIdempSemiring.Structure M}
    (hf : ∀ {n} (f : addIdempSemiring.Functions n) (x : Fin n → M),
      @Structure.funMap _ _ s₁ n f x = @Structure.funMap _ _ s₂ n f x) : s₁ = s₂ := by
  rcases s₁ with ⟨_, _⟩; rcases s₂ with ⟨_, _⟩
  congr <;> [funext _ f x; funext _ r] <;> [exact hf f x; exact r.elim]

/-- Derive `IsCommMul` from `AddIdempSemiring` and `CommSemigroup` sharing `toSemigroup`. -/
theorem isCommMul_of_toSemigroup_eq {β : Type*} (inst1 : AddIdempSemiring β)
    (inst2 : CommSemigroup β) (hsemi : inst1.toSemigroup = inst2.toSemigroup) :
    @IsCommMul β inst1.toMul :=
  ⟨fun a b ↦ by
    change inst1.mul a b = inst1.mul b a
    have hmul : inst1.mul = inst2.mul := congrArg (fun (s : Semigroup β) ↦ s.mul) hsemi
    rw [hmul]; exact inst2.mul_comm a b⟩

/-- A bundled `addIdempSemiring`-structure models `commAiAxioms` iff it arises from compatible
`AddIdempSemiring` and `CommSemigroup` instances sharing multiplication. -/
theorem models_commAiAxioms_iff {B : Bundled.{0} addIdempSemiring.Structure} :
    B ∈ modelsFinEquations.{0, 0, 0} (commAiAxioms : Set addIdempSemiring.FinEquation) ↔
      ∃ (inst1 : AddIdempSemiring B) (inst2 : CommSemigroup B),
        @AddIdempSemiring.toStructure B inst1 = B.str ∧
          inst1.toSemigroup = inst2.toSemigroup := by
  rw [mem_modelsFinEquations_iff]
  constructor
  · intro h
    have hfin : ∀ e ∈ commAiAxioms, SatisfiesEquation B e.2.1 e.2.2 :=
      fun e he ↦ h e (Finset.mem_coe.mpr he)
    let inst1 := AddIdempSemiring.addIdempSemiringOfModels B
      (fun e he ↦ hfin e (Finset.mem_insert_of_mem he))
    let inst2 := commSemigroupOfModels B hfin
    refine ⟨inst1, inst2, ?_, rfl⟩
    apply eq_of_structure_fields
    intro n f x
    cases f <;>
      exact congrArg (B.str.funMap _) (funext fun i ↦ by fin_cases i <;> rfl)
  · rintro ⟨inst1, inst2, hstr, hsemi⟩
    rcases B with ⟨β, str⟩
    dsimp only at inst1 inst2 hstr hsemi
    subst hstr
    let hcm := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
    intro e he
    exact @satisfies_commAiAxioms β inst1 hcm (@AddIdempSemiring.toStructure β inst1)
      (@AddIdempSemiring.instCompatibleToStructure β inst1) e (Finset.mem_coe.mp he)

/-- Defining identity `xy + x ≈ xy` of the max-plus ambient variety. -/
def eqA : addIdempSemiring.FinEquation :=
  ⟨2, AddIdempSemiring.addTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0),
    AddIdempSemiring.mulTerm (.var 0) (.var 1)⟩

/-- Definitional equality for `eqA`. -/
theorem eqA_def :
    eqA = ⟨2, AddIdempSemiring.addTerm (AddIdempSemiring.mulTerm (.var 0) (.var 1)) (.var 0),
      AddIdempSemiring.mulTerm (.var 0) (.var 1)⟩ := rfl

/-- Semantic characterization of `eqA`. -/
theorem satisfiesEquation_eqA_iff {S : Type*} [AddIdempSemiring S] :
    SatisfiesEquation S eqA.2.1 eqA.2.2 ↔ ∀ x y : S, x * y + x = x * y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · simpa [eqA_def] using h (![x, y] : Fin 2 → S)
  · rw [satisfiesEquation_iff]; change ∀ v : Fin 2 → S, _
    intro v; simp [eqA_def, h (v 0) (v 1)]

/-- Defining identity `x^2 + y^2 + xy ≈ x^2 + y^2` of the max-plus ambient variety. -/
def eqB : addIdempSemiring.FinEquation :=
  ⟨2, AddIdempSemiring.addTerm
      (AddIdempSemiring.addTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2))
      (AddIdempSemiring.mulTerm (.var 0) (.var 1)),
    AddIdempSemiring.addTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2)⟩

/-- Definitional equality for `eqB`. -/
theorem eqB_def :
    eqB = ⟨2, AddIdempSemiring.addTerm
        (AddIdempSemiring.addTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2))
        (AddIdempSemiring.mulTerm (.var 0) (.var 1)),
      AddIdempSemiring.addTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2)⟩ := rfl

/-- Semantic characterization of `eqB`. -/
theorem satisfiesEquation_eqB_iff {S : Type*} [AddIdempSemiring S] :
    SatisfiesEquation S eqB.2.1 eqB.2.2 ↔
      ∀ x y : S, x * x + y * y + x * y = x * x + y * y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · simpa [eqB_def] using h (![x, y] : Fin 2 → S)
  · rw [satisfiesEquation_iff]; change ∀ v : Fin 2 → S, _
    intro v; simpa [eqB_def] using h (v 0) (v 1)

/-- Four-variable exclusion identity `x₁ x₂ + x₂ x₃ + x₃ x₄ ≈ x₁ x₂ + x₂ x₃ + x₃ x₄ + x₁ x₄`. -/
def eqP : addIdempSemiring.FinEquation :=
  ⟨4, AddIdempSemiring.addTerm
      (AddIdempSemiring.addTerm
        (AddIdempSemiring.mulTerm (.var 0) (.var 1))
        (AddIdempSemiring.mulTerm (.var 1) (.var 2)))
      (AddIdempSemiring.mulTerm (.var 2) (.var 3)),
    AddIdempSemiring.addTerm
      (AddIdempSemiring.addTerm
        (AddIdempSemiring.addTerm
          (AddIdempSemiring.mulTerm (.var 0) (.var 1))
          (AddIdempSemiring.mulTerm (.var 1) (.var 2)))
        (AddIdempSemiring.mulTerm (.var 2) (.var 3)))
      (AddIdempSemiring.mulTerm (.var 0) (.var 3))⟩

/-- Definitional equality for `eqP`. -/
theorem eqP_def :
    eqP = ⟨4, AddIdempSemiring.addTerm
        (AddIdempSemiring.addTerm
          (AddIdempSemiring.mulTerm (.var 0) (.var 1))
          (AddIdempSemiring.mulTerm (.var 1) (.var 2)))
        (AddIdempSemiring.mulTerm (.var 2) (.var 3)),
      AddIdempSemiring.addTerm
        (AddIdempSemiring.addTerm
          (AddIdempSemiring.addTerm
            (AddIdempSemiring.mulTerm (.var 0) (.var 1))
            (AddIdempSemiring.mulTerm (.var 1) (.var 2)))
          (AddIdempSemiring.mulTerm (.var 2) (.var 3)))
        (AddIdempSemiring.mulTerm (.var 0) (.var 3))⟩ := rfl

/-- Semantic characterization of `eqP`. -/
theorem satisfiesEquation_eqP_iff {S : Type*} [AddIdempSemiring S] :
    SatisfiesEquation S eqP.2.1 eqP.2.2 ↔
      ∀ x₁ x₂ x₃ x₄ : S,
        x₁ * x₂ + x₂ * x₃ + x₃ * x₄ = x₁ * x₂ + x₂ * x₃ + x₃ * x₄ + x₁ * x₄ := by
  refine ⟨fun h x₁ x₂ x₃ x₄ ↦ ?_, fun h ↦ ?_⟩
  · simpa only [eqP_def, AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_mulTerm,
      Term.realize_var, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using h (![x₁, x₂, x₃, x₄] : Fin 4 → S)
  · rw [satisfiesEquation_iff]; change ∀ v : Fin 4 → S, _
    intro v
    simp only [eqP_def, AddIdempSemiring.realize_addTerm, AddIdempSemiring.realize_mulTerm,
      Term.realize_var]
    exact h (v 0) (v 1) (v 2) (v 3)

/-- Power-stabilization equation `x^k ≈ x^(k + 1)` in arity `1`. -/
def powerStabEq (k : ℕ) : addIdempSemiring.FinEquation :=
  ⟨1, powPosTerm (.var 0) k, powPosTerm (.var 0) (k + 1)⟩

/-- Definitional equality for `powerStabEq`. -/
theorem powerStabEq_def (k : ℕ) :
    powerStabEq k = ⟨1, powPosTerm (.var 0) k, powPosTerm (.var 0) (k + 1)⟩ := rfl

/-- Semantic characterization of `powerStabEq k`. -/
theorem satisfiesEquation_powerStabEq_iff {S : Type*} [AddIdempSemiring S] (k : ℕ) :
    SatisfiesEquation S (powerStabEq k).2.1 (powerStabEq k).2.2 ↔
      ∀ x : S, powPos x k = powPos x (k + 1) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · simpa [powerStabEq_def] using h (![x] : Fin 1 → S)
  · rw [satisfiesEquation_iff]; change ∀ v : Fin 1 → S, _
    intro v; simp [powerStabEq_def, h (v 0)]

/-- Greatest-power equation `x^k + z ≈ x^k` in arity `2`. -/
def greatestPowEq (k : ℕ) : addIdempSemiring.FinEquation :=
  ⟨2, AddIdempSemiring.addTerm (powPosTerm (.var 0) k) (.var 1), powPosTerm (.var 0) k⟩

/-- Definitional equality for `greatestPowEq`. -/
theorem greatestPowEq_def (k : ℕ) :
    greatestPowEq k =
      ⟨2, AddIdempSemiring.addTerm (powPosTerm (.var 0) k) (.var 1), powPosTerm (.var 0) k⟩ := rfl

/-- Semantic characterization of `greatestPowEq k`. -/
theorem satisfiesEquation_greatestPowEq_iff {S : Type*} [AddIdempSemiring S] (k : ℕ) :
    SatisfiesEquation S (greatestPowEq k).2.1 (greatestPowEq k).2.2 ↔
      ∀ x z : S, powPos x k + z = powPos x k := by
  refine ⟨fun h x z ↦ ?_, fun h ↦ ?_⟩
  · simpa [greatestPowEq_def] using h (![x, z] : Fin 2 → S)
  · rw [satisfiesEquation_iff]; change ∀ v : Fin 2 → S, _
    intro v; simp [greatestPowEq_def, h (v 0) (v 1)]

/-- Product-of-squares greatest equation `x^2 y^2 + z ≈ x^2 y^2` in arity `3`. -/
def prodSquaresGreatestEq : addIdempSemiring.FinEquation :=
  ⟨3, AddIdempSemiring.addTerm
      (AddIdempSemiring.mulTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2)) (.var 2),
    AddIdempSemiring.mulTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2)⟩

/-- Definitional equality for `prodSquaresGreatestEq`. -/
theorem prodSquaresGreatestEq_def :
    prodSquaresGreatestEq =
      ⟨3, AddIdempSemiring.addTerm
          (AddIdempSemiring.mulTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2)) (.var 2),
        AddIdempSemiring.mulTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2)⟩ := rfl

/-- Semantic characterization of `prodSquaresGreatestEq`. -/
theorem satisfiesEquation_prodSquaresGreatestEq_iff {S : Type*} [AddIdempSemiring S] :
    SatisfiesEquation S prodSquaresGreatestEq.2.1 prodSquaresGreatestEq.2.2 ↔
      ∀ x y z : S, (x * x) * (y * y) + z = (x * x) * (y * y) := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · simpa [prodSquaresGreatestEq_def] using
      h (![x, y, z] : Fin 3 → S)
  · rw [satisfiesEquation_iff]; change ∀ v : Fin 3 → S, _
    intro v; simpa [prodSquaresGreatestEq_def] using
      h (v 0) (v 1) (v 2)

/-- Finite basis `sigmaA` for `varA`. -/
def sigmaA : Finset addIdempSemiring.FinEquation :=
  insert eqA (insert eqB commAiAxioms)

/-- Definitional equality for `sigmaA`. -/
theorem sigmaA_def : sigmaA = insert eqA (insert eqB commAiAxioms) := rfl

/-- Finite basis `sigmaK` for `varK`. -/
def sigmaK : Finset addIdempSemiring.FinEquation :=
  insert eqP sigmaA

/-- Definitional equality for `sigmaK`. -/
theorem sigmaK_def : sigmaK = insert eqP sigmaA := rfl

/-- Ambient variety `varA` of commutative ai-semirings satisfying `eqA` and `eqB`. -/
def varA : AiVariety := aiVarietyModels (sigmaA : Set addIdempSemiring.FinEquation)

/-- Definitional equality for `varA`. -/
theorem varA_def : varA = aiVarietyModels (sigmaA : Set addIdempSemiring.FinEquation) := rfl

/-- Subvariety `varK` of `varA` defined by `eqP`. -/
def varK : AiVariety := aiVarietyModels (sigmaK : Set addIdempSemiring.FinEquation)

/-- Definitional equality for `varK`. -/
theorem varK_def : varK = aiVarietyModels (sigmaK : Set addIdempSemiring.FinEquation) := rfl

/-- `varK` is a subvariety of `varA`. -/
theorem varK_le_varA : varK ≤ varA :=
  modelsFinEquations_anti (Finset.coe_subset.mpr (Finset.subset_insert _ _))

/-- Underlying class of `varK` is the intersection of `varA` with models of `eqP`. -/
theorem coe_varK :
    (varK : AiClass) = (varA : AiClass) ∩ modelsFinEquations.{0, 0, 0} {eqP} := by
  rw [varK_def, varA_def, coe_aiVarietyModels, coe_aiVarietyModels, sigmaK_def, Finset.coe_insert,
    Set.insert_eq, modelsFinEquations_union, Set.inter_comm]

/-- Lattice identity `varK = varA ⊓ aiVarietyModels {eqP}`. -/
theorem varK_eq_varA_inf : varK = varA ⊓ aiVarietyModels {eqP} :=
  AiVariety.ext (coe_varK.trans rfl)

end AxiomsAndEquations

end Papers.arxiv_2609_25843
