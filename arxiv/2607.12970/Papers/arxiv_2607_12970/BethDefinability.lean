module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Ding, "Preservation and definability
   for the fluted fragment", arXiv:2607.12970, https://arxiv.org/abs/2607.12970. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12970.Defs
public import Mathlib.ModelTheory.LanguageMap

/-!
# Failure of Weak and Ordinary Beth Definability for the Fluted Fragment

This module formalizes the refutation of both weak and ordinary Beth definability for the
equality-free fluted fragment, over all structures and over finite structures.

## Main declarations

- `singleRelLang`, `singleRelSym`, `expandStructure`, `expandStructure_isExpansionOn`:
  single-relation signatures and structure expansions along `LHom.sumInl`.
- `FlutedTheory`, `RealizeTheory`: fluted theories and satisfaction.
- `IsWeakImplicitDef`, `IsStrongImplicitDef`, `IsExplicitFlutedDef` and finite counterparts
  `IsFinWeakImplicitDef`, `IsFinStrongImplicitDef`, `IsFinExplicitFlutedDef`: implicit and
  explicit fluted definability.
- `HasOrdinaryBethProperty`, `HasWeakBethProperty`, `HasFinOrdinaryBethProperty`,
  `HasFinWeakBethProperty`: universal Beth definability properties for the fluted fragment.
- `UnaryLang`, `UnaryBinLang`, `pSym`, `pSymExt`, `rSymExt`, `sigmaSentence`:
  the witness signature `{P, R}` and fluted sentence `Σ(P, R)`.
- `sigma_quantifierRank`, `sigma_maxVar`: syntactic parameters of `Σ(P, R)`.
- `realize_sigma_iff`, `unique_expansion`, `sigma_strongImplicitDef`, `sigma_finStrongImplicitDef`:
  existence and uniqueness of the expansion `R* = P^A × P^A`.
- `IsUnarySignature`, `last_coordinate_invariance`: fluted formulas over unary signatures depend
  only on their final coordinate, proved via a rank-bounded self-bisimulation.
- `TwoElem`, `wbdp_no_explicit_def`, `wbdp_no_fin_explicit_def`: non-existence of an explicit
  fluted definition of `R`.
- `not_hasWeakBethProperty`, `not_hasOrdinaryBethProperty`, `not_hasFinWeakBethProperty`,
  `not_hasFinOrdinaryBethProperty`, `beth_definability_failures`: failure of weak and ordinary
  Beth definability over all structures and over finite structures.

## Source correspondence

- `main.tex` (`arXiv:2607.12970`):
  - Section 5 (`sec:wbdp`):
    - Definition `def:wbdp`: implicit and explicit fluted definitions, Beth properties.
    - Equation `eq:sigma-beth`, Lemma `lem:sigma-fluted`: `Σ(P, R)` in `FL[0]({P, R})`.
    - Proposition `prop:unique-expansion`: existence and uniqueness of `R* = P^A × P^A`.
    - Lemma `lem:last-coordinate`: last-coordinate invariance over unary signatures.
    - Theorem `thm:wbdp-proof`, Corollary `cor:wbdp-finite`: failure of weak and ordinary Beth
      definability over all structures and over finite structures.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_12970

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Single-Relation Signatures and Structure Expansions -/

/-- The relational signature consisting of a single `r`-ary relation symbol. -/
@[expose]
def singleRelLang (r : ℕ) : Language.{u, v} where
  Functions _ := PEmpty.{u + 1}
  Relations n := if n = r then PUnit.{v + 1} else PEmpty.{v + 1}

/-- The unique `r`-ary relation symbol in `singleRelLang r`. -/
def singleRelSym (r : ℕ) : (singleRelLang.{u, v} r).Relations r :=
  (show (if r = r then PUnit.{v + 1} else PEmpty.{v + 1}) = PUnit.{v + 1} by simp).mpr PUnit.unit

instance instIsRelationalSingleRelLang (r : ℕ) : (singleRelLang.{u, v} r).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty.{u + 1})

instance instIsEmptyZeroSingleRelLang (r : ℕ) [NeZero r] :
    IsEmpty ((singleRelLang.{u, v} r).Relations 0) := by
  have h : (0 : ℕ) ≠ r := NeZero.ne' r
  have heq : (singleRelLang.{u, v} r).Relations 0 = PEmpty.{v + 1} := by
    simp [singleRelLang, h]
  exact heq.symm ▸ (inferInstance : IsEmpty PEmpty.{v + 1})

theorem singleRelLang_relations_empty {r n : ℕ} (hn : n ≠ r) :
    IsEmpty ((singleRelLang.{u, v} r).Relations n) := by
  have heq : (singleRelLang.{u, v} r).Relations n = PEmpty.{v + 1} := by
    simp [singleRelLang, hn]
  exact heq.symm ▸ (inferInstance : IsEmpty PEmpty.{v + 1})

theorem singleRelLang_relations_eq {r : ℕ} (R : (singleRelLang.{u, v} r).Relations r) :
    R = singleRelSym.{u, v} r := by
  have heq : (singleRelLang.{u, v} r).Relations r = PUnit.{v + 1} := by
    simp [singleRelLang]
  exact (Equiv.cast heq).injective (Subsingleton.elim _ _)

instance instSubsingletonSigmaSingleRelLang (r : ℕ) :
    Subsingleton (Σ n, (singleRelLang.{u, v} r).Relations n) := by
  refine ⟨fun ⟨n₁, R₁⟩ ⟨n₂, R₂⟩ ↦ ?_⟩
  have hn₁ : n₁ = r := by
    by_contra hne
    exact (singleRelLang_relations_empty.{u, v} hne).false R₁
  have hn₂ : n₂ = r := by
    by_contra hne
    exact (singleRelLang_relations_empty.{u, v} hne).false R₂
  subst hn₁
  subst hn₂
  congr 1
  exact (singleRelLang_relations_eq.{u, v} R₁).trans (singleRelLang_relations_eq.{u, v} R₂).symm

instance instFiniteSigmaSingleRelLang (r : ℕ) :
    Finite (Σ n, (singleRelLang.{u, v} r).Relations n) :=
  Finite.of_subsingleton

/-- Interpretation of `singleRelLang r` on a carrier `A` by an `r`-ary relation `S`. -/
@[instance_reducible]
def singleRelStructure {r : ℕ} (A : Type w) (S : (Fin r → A) → Prop) :
    (singleRelLang.{u, v} r).Structure A where
  funMap f := PEmpty.elim f
  RelMap {n} _R a :=
    if h : n = r then S (fun i ↦ a (Fin.cast h.symm i)) else False

@[simp]
theorem singleRelStructure_relMap {r : ℕ} (A : Type w) (S : (Fin r → A) → Prop)
    (a : Fin r → A) :
    @Structure.RelMap (singleRelLang.{u, v} r) A (singleRelStructure.{u, v} A S) r
      (singleRelSym.{u, v} r) a ↔ S a := by
  change (if h : r = r then S (fun i ↦ a (Fin.cast h.symm i)) else False) ↔ S a
  simp

/-- Expansion of a `τ`-structure `A` by interpreting the fresh `r`-ary relation symbol as `S`. -/
@[instance_reducible]
def expandStructure {τ : Language.{u, v}} {r : ℕ} (A : Type w) [τ.Structure A]
    (S : (Fin r → A) → Prop) : (τ.sum (singleRelLang.{u, v} r)).Structure A :=
  @Language.sumStructure τ (singleRelLang.{u, v} r) A _ (singleRelStructure.{u, v} A S)

theorem expandStructure_isExpansionOn {τ : Language.{u, v}} {r : ℕ} (A : Type w)
    [τ.Structure A] (S : (Fin r → A) → Prop) :
    @LHom.IsExpansionOn τ (τ.sum (singleRelLang.{u, v} r)) LHom.sumInl A _
      (expandStructure A S) :=
  @LHom.sumInl_isExpansionOn τ (singleRelLang.{u, v} r) A _ (singleRelStructure.{u, v} A S)

@[simp]
theorem expandStructure_relMap_inl {τ : Language.{u, v}} {r n : ℕ} (A : Type w)
    [τ.Structure A] (S : (Fin r → A) → Prop) (R : τ.Relations n) (a : Fin n → A) :
    @Structure.RelMap (τ.sum (singleRelLang.{u, v} r)) A (expandStructure A S) n
      (Sum.inl R) a ↔ Structure.RelMap R a := by
  rfl

@[simp]
theorem expandStructure_relMap_inr {τ : Language.{u, v}} {r : ℕ} (A : Type w)
    [τ.Structure A] (S : (Fin r → A) → Prop) (a : Fin r → A) :
    @Structure.RelMap (τ.sum (singleRelLang.{u, v} r)) A (expandStructure A S) r
      (Sum.inr (singleRelSym.{u, v} r)) a ↔ S a :=
  singleRelStructure_relMap.{u, v, w} A S a

/-! ### Fluted Theories and Implicit / Explicit Beth Definability -/

/-- A theory of fluted sentences over a language `L`. -/
abbrev FlutedTheory (L : Language.{u, v}) : Type v := Set (FlutedSentence L)

/-- Satisfaction of a fluted theory `T` in an `L`-structure `A`. -/
def RealizeTheory {L : Language.{u, v}} (T : FlutedTheory L) (A : Type w)
    [L.Structure A] : Prop :=
  ∀ φ ∈ T, φ.RealizeStruct A

theorem realizeTheory_iff {L : Language.{u, v}} {T : FlutedTheory L} {A : Type w}
    [L.Structure A] :
    RealizeTheory T A ↔ ∀ φ ∈ T, φ.RealizeStruct A := by rfl

@[simp]
theorem realizeTheory_empty {L : Language.{u, v}} (A : Type w) [L.Structure A] :
    RealizeTheory (∅ : FlutedTheory L) A ↔ True := by
  simp [RealizeTheory]

@[simp]
theorem realizeTheory_singleton {L : Language.{u, v}} (φ : FlutedSentence L)
    (A : Type w) [L.Structure A] :
    RealizeTheory ({φ} : FlutedTheory L) A ↔ φ.RealizeStruct A := by
  simp [RealizeTheory]

/-- `Γ` is a weak implicit definition of the fresh `r`-ary relation symbol relative to `T`
over all non-empty `τ`-structures in `Type w`: every model of `T` admits at most one expansion
satisfying `Γ`. -/
def IsWeakImplicitDef (τ : Language.{u, v}) (r : ℕ) (T : FlutedTheory τ)
    (Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))) : Prop :=
  ∀ (A : Type w) [τ.Structure A] [Nonempty A], RealizeTheory T A →
    ∀ (S₁ S₂ : (Fin r → A) → Prop),
      @RealizeTheory _ Γ A (expandStructure A S₁) →
      @RealizeTheory _ Γ A (expandStructure A S₂) → S₁ = S₂

theorem isWeakImplicitDef_iff {τ : Language.{u, v}} {r : ℕ} {T : FlutedTheory τ}
    {Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))} :
    IsWeakImplicitDef.{u, v, w} τ r T Γ ↔
      ∀ (A : Type w) [τ.Structure A] [Nonempty A], RealizeTheory T A →
        ∀ (S₁ S₂ : (Fin r → A) → Prop),
          @RealizeTheory _ Γ A (expandStructure A S₁) →
          @RealizeTheory _ Γ A (expandStructure A S₂) → S₁ = S₂ := by rfl

/-- `Γ` is a strong implicit definition of the fresh `r`-ary relation symbol relative to `T`
over all non-empty `τ`-structures in `Type w`: every model of `T` admits a unique expansion
satisfying `Γ`. -/
def IsStrongImplicitDef (τ : Language.{u, v}) (r : ℕ) (T : FlutedTheory τ)
    (Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))) : Prop :=
  ∀ (A : Type w) [τ.Structure A] [Nonempty A], RealizeTheory T A →
    ∃! S : (Fin r → A) → Prop, @RealizeTheory _ Γ A (expandStructure A S)

theorem isStrongImplicitDef_iff {τ : Language.{u, v}} {r : ℕ} {T : FlutedTheory τ}
    {Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))} :
    IsStrongImplicitDef.{u, v, w} τ r T Γ ↔
      ∀ (A : Type w) [τ.Structure A] [Nonempty A], RealizeTheory T A →
        ∃! S : (Fin r → A) → Prop, @RealizeTheory _ Γ A (expandStructure A S) := by rfl

/-- Explicit fluted definability of the fresh `r`-ary relation symbol relative to `T ∪ Γ`
over all non-empty structures in `Type w`. -/
def IsExplicitFlutedDef (τ : Language.{u, v}) (r : ℕ) (T : FlutedTheory τ)
    (Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))) : Prop :=
  ∃ δ : FlutedFormula τ r,
    ∀ (A : Type w) [τ.Structure A] [Nonempty A] (S : (Fin r → A) → Prop),
      RealizeTheory T A →
      @RealizeTheory _ Γ A (expandStructure A S) →
      ∀ a : Fin r → A, S a ↔ δ.Realize a

theorem isExplicitFlutedDef_iff {τ : Language.{u, v}} {r : ℕ} {T : FlutedTheory τ}
    {Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))} :
    IsExplicitFlutedDef.{u, v, w} τ r T Γ ↔
      ∃ δ : FlutedFormula τ r,
        ∀ (A : Type w) [τ.Structure A] [Nonempty A] (S : (Fin r → A) → Prop),
          RealizeTheory T A →
          @RealizeTheory _ Γ A (expandStructure A S) →
          ∀ a : Fin r → A, S a ↔ δ.Realize a := by rfl

/-- Weak implicit definability restricted to finite non-empty structures in `Type w`. -/
def IsFinWeakImplicitDef (τ : Language.{u, v}) (r : ℕ) (T : FlutedTheory τ)
    (Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))) : Prop :=
  ∀ (A : Type w) [τ.Structure A] [Nonempty A] [Finite A], RealizeTheory T A →
    ∀ (S₁ S₂ : (Fin r → A) → Prop),
      @RealizeTheory _ Γ A (expandStructure A S₁) →
      @RealizeTheory _ Γ A (expandStructure A S₂) → S₁ = S₂

theorem isFinWeakImplicitDef_iff {τ : Language.{u, v}} {r : ℕ} {T : FlutedTheory τ}
    {Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))} :
    IsFinWeakImplicitDef.{u, v, w} τ r T Γ ↔
      ∀ (A : Type w) [τ.Structure A] [Nonempty A] [Finite A], RealizeTheory T A →
        ∀ (S₁ S₂ : (Fin r → A) → Prop),
          @RealizeTheory _ Γ A (expandStructure A S₁) →
          @RealizeTheory _ Γ A (expandStructure A S₂) → S₁ = S₂ := by rfl

/-- Strong implicit definability restricted to finite non-empty structures in `Type w`. -/
def IsFinStrongImplicitDef (τ : Language.{u, v}) (r : ℕ) (T : FlutedTheory τ)
    (Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))) : Prop :=
  ∀ (A : Type w) [τ.Structure A] [Nonempty A] [Finite A], RealizeTheory T A →
    ∃! S : (Fin r → A) → Prop, @RealizeTheory _ Γ A (expandStructure A S)

theorem isFinStrongImplicitDef_iff {τ : Language.{u, v}} {r : ℕ} {T : FlutedTheory τ}
    {Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))} :
    IsFinStrongImplicitDef.{u, v, w} τ r T Γ ↔
      ∀ (A : Type w) [τ.Structure A] [Nonempty A] [Finite A], RealizeTheory T A →
        ∃! S : (Fin r → A) → Prop, @RealizeTheory _ Γ A (expandStructure A S) := by rfl

/-- Explicit fluted definability restricted to finite non-empty structures in `Type w`. -/
def IsFinExplicitFlutedDef (τ : Language.{u, v}) (r : ℕ) (T : FlutedTheory τ)
    (Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))) : Prop :=
  ∃ δ : FlutedFormula τ r,
    ∀ (A : Type w) [τ.Structure A] [Nonempty A] [Finite A] (S : (Fin r → A) → Prop),
      RealizeTheory T A →
      @RealizeTheory _ Γ A (expandStructure A S) →
      ∀ a : Fin r → A, S a ↔ δ.Realize a

theorem isFinExplicitFlutedDef_iff {τ : Language.{u, v}} {r : ℕ} {T : FlutedTheory τ}
    {Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))} :
    IsFinExplicitFlutedDef.{u, v, w} τ r T Γ ↔
      ∃ δ : FlutedFormula τ r,
        ∀ (A : Type w) [τ.Structure A] [Nonempty A] [Finite A] (S : (Fin r → A) → Prop),
          RealizeTheory T A →
          @RealizeTheory _ Γ A (expandStructure A S) →
          ∀ a : Fin r → A, S a ↔ δ.Realize a := by rfl

theorem IsStrongImplicitDef.isWeakImplicitDef {τ : Language.{u, v}} {r : ℕ}
    {T : FlutedTheory τ} {Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))}
    (h : IsStrongImplicitDef.{u, v, w} τ r T Γ) :
    IsWeakImplicitDef.{u, v, w} τ r T Γ := by
  intro A _ _ hT S₁ S₂ h₁ h₂
  obtain ⟨S, _, huniq⟩ := h A hT
  exact (huniq S₁ h₁).trans (huniq S₂ h₂).symm

theorem IsFinStrongImplicitDef.isFinWeakImplicitDef {τ : Language.{u, v}} {r : ℕ}
    {T : FlutedTheory τ} {Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))}
    (h : IsFinStrongImplicitDef.{u, v, w} τ r T Γ) :
    IsFinWeakImplicitDef.{u, v, w} τ r T Γ := by
  intro A _ _ _ hT S₁ S₂ h₁ h₂
  obtain ⟨S, _, huniq⟩ := h A hT
  exact (huniq S₁ h₁).trans (huniq S₂ h₂).symm

theorem IsStrongImplicitDef.isFinStrongImplicitDef {τ : Language.{u, v}} {r : ℕ}
    {T : FlutedTheory τ} {Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))}
    (h : IsStrongImplicitDef.{u, v, w} τ r T Γ) :
    IsFinStrongImplicitDef.{u, v, w} τ r T Γ :=
  fun A _ _ _ hT ↦ h A hT

theorem IsExplicitFlutedDef.isFinExplicitFlutedDef {τ : Language.{u, v}} {r : ℕ}
    {T : FlutedTheory τ} {Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))}
    (h : IsExplicitFlutedDef.{u, v, w} τ r T Γ) :
    IsFinExplicitFlutedDef.{u, v, w} τ r T Γ := by
  obtain ⟨δ, hδ⟩ := h
  exact ⟨δ, fun A _ _ _ S hT hΓ ↦ hδ A S hT hΓ⟩

/-- The ordinary (strong) Beth definability property for the fluted fragment over all
non-empty structures: every weak implicit definition has an explicit fluted definition. -/
def HasOrdinaryBethProperty.{u', v', w'} : Prop :=
  ∀ (τ : Language.{u', v'}) [τ.IsRelational] [IsEmpty (τ.Relations 0)]
    [Finite (Σ n, τ.Relations n)] (r : ℕ), 1 ≤ r →
    ∀ (T : FlutedTheory τ) (Γ : FlutedTheory (τ.sum (singleRelLang.{u', v'} r))),
      IsWeakImplicitDef.{u', v', w'} τ r T Γ → IsExplicitFlutedDef.{u', v', w'} τ r T Γ

theorem hasOrdinaryBethProperty_iff :
    HasOrdinaryBethProperty.{u, v, w} ↔
      ∀ (τ : Language.{u, v}) [τ.IsRelational] [IsEmpty (τ.Relations 0)]
        [Finite (Σ n, τ.Relations n)] (r : ℕ), 1 ≤ r →
        ∀ (T : FlutedTheory τ) (Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))),
          IsWeakImplicitDef.{u, v, w} τ r T Γ → IsExplicitFlutedDef.{u, v, w} τ r T Γ := by rfl

/-- The weak Beth definability property for the fluted fragment over all non-empty structures:
every strong implicit definition has an explicit fluted definition. -/
def HasWeakBethProperty.{u', v', w'} : Prop :=
  ∀ (τ : Language.{u', v'}) [τ.IsRelational] [IsEmpty (τ.Relations 0)]
    [Finite (Σ n, τ.Relations n)] (r : ℕ), 1 ≤ r →
    ∀ (T : FlutedTheory τ) (Γ : FlutedTheory (τ.sum (singleRelLang.{u', v'} r))),
      IsStrongImplicitDef.{u', v', w'} τ r T Γ → IsExplicitFlutedDef.{u', v', w'} τ r T Γ

theorem hasWeakBethProperty_iff :
    HasWeakBethProperty.{u, v, w} ↔
      ∀ (τ : Language.{u, v}) [τ.IsRelational] [IsEmpty (τ.Relations 0)]
        [Finite (Σ n, τ.Relations n)] (r : ℕ), 1 ≤ r →
        ∀ (T : FlutedTheory τ) (Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))),
          IsStrongImplicitDef.{u, v, w} τ r T Γ → IsExplicitFlutedDef.{u, v, w} τ r T Γ := by rfl

/-- The finite ordinary Beth definability property for the fluted fragment over finite
non-empty structures. -/
def HasFinOrdinaryBethProperty.{u', v', w'} : Prop :=
  ∀ (τ : Language.{u', v'}) [τ.IsRelational] [IsEmpty (τ.Relations 0)]
    [Finite (Σ n, τ.Relations n)] (r : ℕ), 1 ≤ r →
    ∀ (T : FlutedTheory τ) (Γ : FlutedTheory (τ.sum (singleRelLang.{u', v'} r))),
      IsFinWeakImplicitDef.{u', v', w'} τ r T Γ → IsFinExplicitFlutedDef.{u', v', w'} τ r T Γ

theorem hasFinOrdinaryBethProperty_iff :
    HasFinOrdinaryBethProperty.{u, v, w} ↔
      ∀ (τ : Language.{u, v}) [τ.IsRelational] [IsEmpty (τ.Relations 0)]
        [Finite (Σ n, τ.Relations n)] (r : ℕ), 1 ≤ r →
        ∀ (T : FlutedTheory τ) (Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))),
          IsFinWeakImplicitDef.{u, v, w} τ r T Γ →
          IsFinExplicitFlutedDef.{u, v, w} τ r T Γ := by rfl

/-- The finite weak Beth definability property for the fluted fragment over finite
non-empty structures. -/
def HasFinWeakBethProperty.{u', v', w'} : Prop :=
  ∀ (τ : Language.{u', v'}) [τ.IsRelational] [IsEmpty (τ.Relations 0)]
    [Finite (Σ n, τ.Relations n)] (r : ℕ), 1 ≤ r →
    ∀ (T : FlutedTheory τ) (Γ : FlutedTheory (τ.sum (singleRelLang.{u', v'} r))),
      IsFinStrongImplicitDef.{u', v', w'} τ r T Γ → IsFinExplicitFlutedDef.{u', v', w'} τ r T Γ

theorem hasFinWeakBethProperty_iff :
    HasFinWeakBethProperty.{u, v, w} ↔
      ∀ (τ : Language.{u, v}) [τ.IsRelational] [IsEmpty (τ.Relations 0)]
        [Finite (Σ n, τ.Relations n)] (r : ℕ), 1 ≤ r →
        ∀ (T : FlutedTheory τ) (Γ : FlutedTheory (τ.sum (singleRelLang.{u, v} r))),
          IsFinStrongImplicitDef.{u, v, w} τ r T Γ →
          IsFinExplicitFlutedDef.{u, v, w} τ r T Γ := by rfl

/-- The ordinary Beth definability property implies the weak Beth definability property. -/
theorem HasOrdinaryBethProperty.hasWeakBethProperty
    (h : HasOrdinaryBethProperty.{u, v, w}) : HasWeakBethProperty.{u, v, w} :=
  fun τ _ _ _ r hr T Γ hStrong ↦ h τ r hr T Γ hStrong.isWeakImplicitDef

/-- The finite ordinary Beth definability property implies the finite weak Beth definability
property. -/
theorem HasFinOrdinaryBethProperty.hasFinWeakBethProperty
    (h : HasFinOrdinaryBethProperty.{u, v, w}) : HasFinWeakBethProperty.{u, v, w} :=
  fun τ _ _ _ r hr T Γ hStrong ↦ h τ r hr T Γ hStrong.isFinWeakImplicitDef

/-! ### The Witness Signature `{P, R}` and Sentence `Σ(P, R)` -/

/-- The unary base signature `{P}` with a single unary relation symbol. -/
abbrev UnaryLang : Language.{u, v} := singleRelLang.{u, v} 1

/-- The expanded signature `{P, R}` adding a fresh binary relation symbol `R` to `{P}`. -/
abbrev UnaryBinLang : Language.{u, v} := UnaryLang.{u, v}.sum (singleRelLang.{u, v} 2)

/-- The unary relation symbol `P` in `{P}`. -/
def pSym : UnaryLang.{u, v}.Relations 1 := singleRelSym.{u, v} 1

/-- The unary relation symbol `P` embedded into `{P, R}`. -/
def pSymExt : UnaryBinLang.{u, v}.Relations 1 := Sum.inl pSym.{u, v}

/-- The binary relation symbol `R` embedded into `{P, R}`. -/
def rSymExt : UnaryBinLang.{u, v}.Relations 2 := Sum.inr (singleRelSym.{u, v} 2)

/-- The fluted sentence `Σ(P, R)`:
`∀ x₁, ((P(x₁) → ∀ x₂, (R(x₁, x₂) ↔ P(x₂))) ∧ (¬ P(x₁) → ∀ x₂, ¬ R(x₁, x₂)))`. -/
def sigmaSentence : FlutedSentence UnaryBinLang.{u, v} :=
  .all
    (.and
      (.imp (.rel (by decide : 1 ≤ 1) pSymExt.{u, v})
        (.all (.iff (.rel (by decide : 2 ≤ 2) rSymExt.{u, v})
          (.rel (by decide : 1 ≤ 2) pSymExt.{u, v}))))
      (.imp (.not (.rel (by decide : 1 ≤ 1) pSymExt.{u, v}))
        (.all (.not (.rel (by decide : 2 ≤ 2) rSymExt.{u, v})))))

/-- The sentence `Σ(P, R)` has quantifier rank `2`. -/
theorem sigma_quantifierRank : sigmaSentence.{u, v}.quantifierRank = 2 := by
  simp [sigmaSentence]

/-- The sentence `Σ(P, R)` uses variables up to index `2`. -/
theorem sigma_maxVar : sigmaSentence.{u, v}.maxVar = 2 := by
  simp [sigmaSentence]

/-! ### Existence and Uniqueness of the Expansion `R* = P^A × P^A` -/

private lemma pair_eta {A : Type w} (x : Fin 2 → A) : ![x 0, x 1] = x := by
  ext ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl

private lemma suffixTuple_pair_one {A : Type w} (h : 1 ≤ 2) (a b : A) :
    suffixTuple h ![a, b] = ![b] := by
  ext ⟨i, hi⟩
  have hi0 : i = 0 := by omega
  subst hi0
  simp [suffixTuple_apply]

/-- Over any `{P}`-structure `A`, an expansion `(A, R*)` satisfies `Σ(P, R)` if and only if
`R*` is the Cartesian product `P^A × P^A`. -/
theorem realize_sigma_iff {A : Type w} [UnaryLang.{u, v}.Structure A]
    (Rstar : (Fin 2 → A) → Prop) :
    @FlutedFormula.RealizeStruct UnaryBinLang.{u, v} sigmaSentence.{u, v} A
      (expandStructure A Rstar) ↔
      Rstar = fun x ↦ Structure.RelMap pSym.{u, v} ![x 0] ∧
        Structure.RelMap pSym.{u, v} ![x 1] := by
  have hreal :
      @FlutedFormula.RealizeStruct UnaryBinLang.{u, v} sigmaSentence.{u, v} A
        (expandStructure A Rstar) ↔
        ∀ a : A,
          (Structure.RelMap pSym.{u, v} ![a] →
            ∀ b : A, Rstar ![a, b] ↔ Structure.RelMap pSym.{u, v} ![b]) ∧
          (¬ Structure.RelMap pSym.{u, v} ![a] →
            ∀ b : A, ¬ Rstar ![a, b]) := by
    simp only [sigmaSentence, FlutedFormula.realizeStruct_all, FlutedFormula.realize_and,
      FlutedFormula.realize_imp, FlutedFormula.realize_not, FlutedFormula.realize_all,
      FlutedFormula.realize_iff, FlutedFormula.realize_rel]
    simp [pSymExt, rSymExt, suffixTuple_self, suffixTuple_pair_one]
  rw [hreal]
  constructor
  · intro h
    funext x
    apply propext
    have hx := pair_eta x
    obtain ⟨hpos, hneg⟩ := h (x 0)
    by_cases ha : Structure.RelMap pSym.{u, v} ![x 0]
    · have hb := hpos ha (x 1)
      rw [hx] at hb
      simp [ha, hb]
    · have hb := hneg ha (x 1)
      rw [hx] at hb
      simp [ha, hb]
  · intro hR a
    subst hR
    constructor
    · intro ha b
      simp [ha]
    · intro hna b
      simp [hna]

/-- Over any `{P}`-structure `A`, there is a unique binary relation `R*` on `A` such that
`(A, R*) ⊨ Σ(P, R)`, namely `R* = P^A × P^A`. -/
theorem unique_expansion (A : Type w) [UnaryLang.{u, v}.Structure A] :
    ∃! Rstar : (Fin 2 → A) → Prop,
      @FlutedFormula.RealizeStruct UnaryBinLang.{u, v} sigmaSentence.{u, v} A
        (expandStructure A Rstar) := by
  refine ⟨fun x ↦ Structure.RelMap pSym.{u, v} ![x 0] ∧ Structure.RelMap pSym.{u, v} ![x 1],
    ?_, ?_⟩
  · exact (realize_sigma_iff _).mpr rfl
  · intro Rstar hR
    exact (realize_sigma_iff Rstar).mp hR

/-- The singleton theory `{Σ(P, R)}` is a strong implicit definition of `R` relative to the empty
base theory over all non-empty structures. -/
theorem sigma_strongImplicitDef :
    IsStrongImplicitDef.{u, v, w} UnaryLang 2 ∅ {sigmaSentence.{u, v}} := by
  intro A _ _ _
  simpa [realizeTheory_singleton] using unique_expansion.{u, v, w} A

/-- The singleton theory `{Σ(P, R)}` is a strong implicit definition of `R` relative to the empty
base theory over finite non-empty structures. -/
theorem sigma_finStrongImplicitDef :
    IsFinStrongImplicitDef.{u, v, w} UnaryLang 2 ∅ {sigmaSentence.{u, v}} :=
  sigma_strongImplicitDef.isFinStrongImplicitDef

/-! ### Last-Coordinate Invariance over Unary Signatures -/

/-- A relational signature is unary if every relation symbol has arity `1`. -/
def IsUnarySignature (τ : Language.{u, v}) : Prop :=
  τ.IsRelational ∧ ∀ n, n ≠ 1 → IsEmpty (τ.Relations n)

theorem isUnarySignature_iff {τ : Language.{u, v}} :
    IsUnarySignature τ ↔ τ.IsRelational ∧ ∀ n, n ≠ 1 → IsEmpty (τ.Relations n) := by rfl

theorem isUnarySignature_unaryLang : IsUnarySignature UnaryLang.{u, v} :=
  ⟨inferInstance, fun _ hn ↦ singleRelLang_relations_empty.{u, v} hn⟩

/-- Rank-`k` self-bisimulation on a unary `τ`-structure relating tuples with the same final
coordinate (and relating the empty tuple to itself). -/
private def lastCoordBisim {τ : Language.{u, v}} (hτ : IsUnarySignature τ)
    (A : Type w) [τ.Structure A] (k : ℕ) : RankBisimulation τ A A k where
  rel _ m c d := ∀ hm : 1 ≤ m, c ⟨m - 1, by omega⟩ = d ⟨m - 1, by omega⟩
  nonempty_top := ⟨0, Fin.elim0, Fin.elim0, fun h ↦ by omega⟩
  atomic_harmony _ m c d hcd {r} hr R := by
    have hr1 : r = 1 := by
      by_contra hne
      exact (hτ.2 r hne).false R
    subst hr1
    have hsuf : suffixTuple hr c = suffixTuple hr d := by
      ext ⟨i, hi⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [suffixTuple_apply] using hcd hr
    rw [hsuf]
  forth _ _ m _ _ _ e := by
    refine ⟨e, fun _ ↦ ?_⟩
    have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rw [hidx, Fin.snoc_last, Fin.snoc_last]
  back _ _ m _ _ _ e := by
    refine ⟨e, fun _ ↦ ?_⟩
    have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rw [hidx, Fin.snoc_last, Fin.snoc_last]

/-- Last-coordinate invariance: over a unary relational signature, the truth of a level-`m`
fluted formula (`m ≥ 1`) depends only on the final coordinate of the assignment tuple. -/
theorem last_coordinate_invariance {τ : Language.{u, v}} (hτ : IsUnarySignature τ)
    {m : ℕ} (hm : 1 ≤ m) (θ : FlutedFormula τ m)
    {A : Type w} [τ.Structure A] (a b : Fin m → A)
    (hab : a ⟨m - 1, by omega⟩ = b ⟨m - 1, by omega⟩) :
    θ.Realize a ↔ θ.Realize b := by
  have hBisim : FlutedBisimilar (L := τ) θ.quantifierRank a b :=
    flutedBisimilar_iff.mpr ⟨lastCoordBisim hτ A θ.quantifierRank, fun _ ↦ hab⟩
  exact bisimulation_invariance hBisim θ (le_refl _)

/-! ### Failure of Explicit Definability and Beth Definability Properties -/

/-- Two-element base domain `{0, 1}` placed in universe `w`. -/
@[ext]
structure TwoElem : Type w where
  /-- Element value in `Fin 2`. -/
  val : Fin 2

/-- The element `0` of `TwoElem`. -/
def TwoElem.zero : TwoElem.{w} := ⟨0⟩

/-- The element `1` of `TwoElem`. -/
def TwoElem.one : TwoElem.{w} := ⟨1⟩

instance instFiniteTwoElem : Finite TwoElem.{w} :=
  Finite.of_equiv (Fin 2)
    { toFun := fun x ↦ ⟨x⟩
      invFun := fun x ↦ x.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instNonemptyTwoElem : Nonempty TwoElem.{w} := ⟨TwoElem.zero⟩

instance instStructureTwoElem : UnaryLang.{u, v}.Structure TwoElem.{w} :=
  singleRelStructure.{u, v} TwoElem.{w} (fun x ↦ (x 0).val = 1)

@[simp]
theorem twoElem_relMap_pSym (x : Fin 1 → TwoElem.{w}) :
    Structure.RelMap pSym.{u, v} x ↔ (x 0).val = 1 :=
  singleRelStructure_relMap.{u, v, w} TwoElem.{w} (fun y ↦ (y 0).val = 1) x

/-- The relation symbol `R` has no explicit fluted definition relative to `{Σ(P, R)}` even over
finite structures. -/
theorem wbdp_no_fin_explicit_def :
    ¬ IsFinExplicitFlutedDef.{u, v, w} UnaryLang 2 ∅ {sigmaSentence} := by
  rintro ⟨δ, hδ⟩
  let Rstar : (Fin 2 → TwoElem.{w}) → Prop :=
    fun x ↦ Structure.RelMap pSym.{u, v} ![x 0] ∧ Structure.RelMap pSym.{u, v} ![x 1]
  have hΓ : @RealizeTheory UnaryBinLang.{u, v} {sigmaSentence} TwoElem.{w}
      (expandStructure TwoElem.{w} Rstar) := by
    rw [realizeTheory_singleton]
    exact (realize_sigma_iff Rstar).mpr rfl
  have hT : RealizeTheory (∅ : FlutedTheory UnaryLang.{u, v}) TwoElem.{w} := by simp
  let t01 : Fin 2 → TwoElem.{w} := ![TwoElem.zero, TwoElem.one]
  let t11 : Fin 2 → TwoElem.{w} := ![TwoElem.one, TwoElem.one]
  have h01 : ¬ δ.Realize t01 := by
    rw [← hδ TwoElem.{w} Rstar hT hΓ t01]
    simp [Rstar, t01, TwoElem.zero]
  have h11 : δ.Realize t11 := by
    rw [← hδ TwoElem.{w} Rstar hT hΓ t11]
    simp [Rstar, t11, TwoElem.one]
  have hlast : t01 ⟨2 - 1, by omega⟩ = t11 ⟨2 - 1, by omega⟩ := rfl
  exact h01 ((last_coordinate_invariance isUnarySignature_unaryLang (by omega) δ t01 t11 hlast).mpr
    h11)

/-- The relation symbol `R` has no explicit fluted definition relative to `{Σ(P, R)}` over all
structures. -/
theorem wbdp_no_explicit_def :
    ¬ IsExplicitFlutedDef.{u, v, w} UnaryLang 2 ∅ {sigmaSentence} :=
  fun h ↦ wbdp_no_fin_explicit_def.{u, v, w} h.isFinExplicitFlutedDef

/-- The weak Beth definability property fails for the fluted fragment over all structures. -/
theorem not_hasWeakBethProperty : ¬ HasWeakBethProperty.{u, v, w} :=
  fun h ↦ wbdp_no_explicit_def.{u, v, w}
    (h UnaryLang 2 (by omega) ∅ {sigmaSentence} sigma_strongImplicitDef)

/-- The ordinary Beth definability property fails for the fluted fragment over all structures. -/
theorem not_hasOrdinaryBethProperty : ¬ HasOrdinaryBethProperty.{u, v, w} :=
  fun h ↦ not_hasWeakBethProperty.{u, v, w} h.hasWeakBethProperty

/-- The finite weak Beth definability property fails for the fluted fragment over finite
structures. -/
theorem not_hasFinWeakBethProperty : ¬ HasFinWeakBethProperty.{u, v, w} :=
  fun h ↦ wbdp_no_fin_explicit_def.{u, v, w}
    (h UnaryLang 2 (by omega) ∅ {sigmaSentence} sigma_finStrongImplicitDef)

/-- The finite ordinary Beth definability property fails for the fluted fragment over finite
structures. -/
theorem not_hasFinOrdinaryBethProperty : ¬ HasFinOrdinaryBethProperty.{u, v, w} :=
  fun h ↦ not_hasFinWeakBethProperty.{u, v, w} h.hasFinWeakBethProperty

/-- Both weak and ordinary Beth definability fail for the fluted fragment over all structures
and over finite structures. -/
theorem beth_definability_failures :
    ¬ HasWeakBethProperty.{u, v, w} ∧
    ¬ HasOrdinaryBethProperty.{u, v, w} ∧
    ¬ HasFinWeakBethProperty.{u, v, w} ∧
    ¬ HasFinOrdinaryBethProperty.{u, v, w} :=
  ⟨not_hasWeakBethProperty, not_hasOrdinaryBethProperty,
   not_hasFinWeakBethProperty, not_hasFinOrdinaryBethProperty⟩

end Papers.arxiv_2607_12970
