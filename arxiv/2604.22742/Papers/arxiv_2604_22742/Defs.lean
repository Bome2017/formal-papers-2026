module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Logics.Polymorphism
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.Data.BitString.Flip
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Preliminaries for Boolean PCSPs through Fourier Analysis

This module formalizes the foundational definitions and Section 2 results of
Demian Banakh and Katzper Michno, *Boolean PCSPs through the lens of Fourier Analysis*
(`arXiv:2604.22742`):

* Relational structures, homomorphisms, Promise CSPs (`PCSP`), polymorphisms (`Pol`), minions,
  minors, 2-to-1 maps, the multiple-choice and random 2-to-1 hardness conditions, and the
  tractable Boolean minions (`const 0`, `MAX`, `MIN`, `XOR`, `AT`, `THR_t`, and their negations).
* `p`-biased Fourier analysis on `{0, 1}^n` (`biasedChi`, `biasedFourierCoeff`,
  Parseval–Plancherel), generalized coordinate influence and total influence (`influence`,
  `totalInfluence`), Proposition 2.4 (`biasedInfluence_eq_sum_fourierCoeff_sq`), and
  Corollary 2.5 (`biasedTotalInfluence_eq_sum_card_fourierCoeff_sq`).
* The Shapley distribution (`shapleyWeight`), Shapley influence, and Owen's integral identity
  (Proposition 2.6, `shapleyInfluence_eq_integral_biasedInfluence`).
* The `p`-biased noise operator and noise sensitivity (`biasedNoiseOp`, `biasedNoiseSensitivity`),
  Proposition 2.7 (`biasedNoiseOp_eq_sum_fourier`), and Claim 2.8 (`biasedInner_biasedNoiseOp_eq`).
* Polynomial threshold (`IsPTFPCSP`), ordered (`IsOrderedPCSP`), and unate (`IsUnatePCSP`) PCSPs,
  bridged to `Cslib.BitString.IsPTF` and `Cslib.BitString.IsUnate`.
-/

public section

open scoped BigOperators
open Finset MeasureTheory Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

namespace Papers.arxiv_2604_22742

/-! ### Relational structures, PCSPs, polymorphisms, and minions -/

/-- A relational structure over universe `A` with signature `sig` listing relation arities. -/
@[ext]
structure RelStruct (A : Type*) (sig : List ℕ) where
  /-- The `i`-th relation as a set of `sig[i]`-tuples over `A`. -/
  rels : (i : Fin sig.length) → Set (Fin (sig.get i) → A)

/-- A homomorphism between similar relational structures preserves every relation. -/
@[expose] def IsHom {A B : Type*} {sig : List ℕ}
    (𝒜 : RelStruct A sig) (ℬ : RelStruct B sig) (h : A → B) : Prop :=
  ∀ (i : Fin sig.length) (t : Fin (sig.get i) → A), t ∈ 𝒜.rels i → (h ∘ t) ∈ ℬ.rels i

/-- Existence of a homomorphism `𝒜 → ℬ`. -/
@[expose] def HasHom {A B : Type*} {sig : List ℕ}
    (𝒜 : RelStruct A sig) (ℬ : RelStruct B sig) : Prop :=
  ∃ h : A → B, IsHom 𝒜 ℬ h

theorem IsHom.comp {A B C : Type*} {sig : List ℕ}
    {𝒜 : RelStruct A sig} {ℬ : RelStruct B sig} {𝒞 : RelStruct C sig}
    {f : A → B} {g : B → C} (hg : IsHom ℬ 𝒞 g) (hf : IsHom 𝒜 ℬ f) :
    IsHom 𝒜 𝒞 (g ∘ f) :=
  fun i t ht => hg i (f ∘ t) (hf i t ht)

theorem HasHom.trans {A B C : Type*} {sig : List ℕ}
    {𝒜 : RelStruct A sig} {ℬ : RelStruct B sig} {𝒞 : RelStruct C sig}
    (h1 : HasHom 𝒜 ℬ) (h2 : HasHom ℬ 𝒞) : HasHom 𝒜 𝒞 :=
  let ⟨f, hf⟩ := h1
  let ⟨g, hg⟩ := h2
  ⟨g ∘ f, hg.comp hf⟩

/-- The `n`-th direct power `𝒜^n` of a relational structure. -/
@[expose] def RelStruct.pow {A : Type*} {sig : List ℕ} (𝒜 : RelStruct A sig) (n : ℕ) :
    RelStruct (Fin n → A) sig where
  rels i := {t | ∀ j : Fin n, (fun r => t r j) ∈ 𝒜.rels i}

/-- A polymorphism of a PCSP template `(𝒜, ℬ)` is a homomorphism `𝒜^n → ℬ`. -/
@[expose] def IsPolymorphism {A B : Type*} {sig : List ℕ}
    (𝒜 : RelStruct A sig) (ℬ : RelStruct B sig) {n : ℕ} (f : (Fin n → A) → B) : Prop :=
  IsHom (𝒜.pow n) ℬ f

theorem isPolymorphism_self_iff_cslib {A : Type*} {sig : List ℕ}
    (𝒜 : RelStruct A sig) {n : ℕ} (f : (Fin n → A) → A) :
    IsPolymorphism 𝒜 𝒜 f ↔ ∀ i : Fin sig.length, Cslib.Logic.IsPolymorphism f (𝒜.rels i) :=
  ⟨fun hf i a ha => hf i (fun r j => a j r) ha, fun hf i t ht => hf i (fun j r => t r j) ht⟩

/-- The minor `f^π` of `f : A^n → B` given by a minor map `π : Fin n → Fin m`. -/
@[expose] def minor {A B : Type*} {n m : ℕ}
    (f : (Fin n → A) → B) (π : Fin n → Fin m) : (Fin m → A) → B :=
  fun a => f (fun i => a (π i))

theorem minor_comp {A B : Type*} {n m k : ℕ} (f : (Fin n → A) → B)
    (π : Fin n → Fin m) (σ : Fin m → Fin k) : minor (minor f π) σ = minor f (σ ∘ π) := rfl

theorem minor_id {A B : Type*} {n : ℕ} (f : (Fin n → A) → B) : minor f id = f := rfl

theorem IsPolymorphism.minor {A B : Type*} {sig : List ℕ}
    {𝒜 : RelStruct A sig} {ℬ : RelStruct B sig} {n m : ℕ}
    {f : (Fin n → A) → B} (hf : IsPolymorphism 𝒜 ℬ f) (π : Fin n → Fin m) :
    IsPolymorphism 𝒜 ℬ (minor f π) :=
  fun i t ht => hf i (fun r j => t r (π j)) (fun j => ht (π j))

/-- A minion on `(A, B)` is a collection of positive-arity operations closed under taking minors. -/
@[ext]
structure Minion (A B : Type*) where
  /-- Membership of an `n`-ary operation (`n ≥ 1`). -/
  mem : ∀ {n : ℕ}, 0 < n → ((Fin n → A) → B) → Prop
  /-- Closure under taking minors of positive arity. -/
  minor_closed : ∀ {n m : ℕ} {f : (Fin n → A) → B} (hn : 0 < n) (hm : 0 < m)
    (π : Fin n → Fin m), mem hn f → mem hm (minor f π)

/-- Subminion inclusion `M₁ ⊆ M₂`. -/
@[expose] def Minion.Sub {A B : Type*} (M₁ M₂ : Minion A B) : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → A) → B), M₁.mem hn f → M₂.mem hn f

/-- The polymorphism minion `Pol(𝒜, ℬ)` of a PCSP template. -/
@[expose] def Pol {A B : Type*} {sig : List ℕ}
    (𝒜 : RelStruct A sig) (ℬ : RelStruct B sig) : Minion A B where
  mem _ f := IsPolymorphism 𝒜 ℬ f
  minor_closed _ _ π hf := hf.minor π

/-- An operation `f : A^n → A` is idempotent if `f(a, ..., a) = a` for all `a`. -/
@[expose] def IsIdempotent {A : Type*} {n : ℕ} (f : (Fin n → A) → A) : Prop :=
  ∀ a : A, f (fun _ => a) = a

/-- A minion on `(A, A)` is idempotent if all its members are idempotent. -/
@[expose] def IsIdempotentMinion {A : Type*} (M : Minion A A) : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → A) → A), M.mem hn f → IsIdempotent f

/-- A projection (dictator) operation `f(a) = a_i`. -/
@[expose] def IsProjection {A : Type*} {n : ℕ} (f : (Fin n → A) → A) : Prop :=
  ∃ i : Fin n, ∀ a : Fin n → A, f a = a i

/-- Coordinate `i` of `f` is essential if changing it can change the output. -/
@[expose] def IsEssential {A B : Type*} {n : ℕ} (f : (Fin n → A) → B) (i : Fin n) : Prop :=
  ∃ (a : Fin n → A) (b : A), f a ≠ f (Function.update a i b)

theorem isEssential_iff {A B : Type*} {n : ℕ} (f : (Fin n → A) → B) (i : Fin n) :
    IsEssential f i ↔ ∃ (a : Fin n → A) (b : A), f a ≠ f (Function.update a i b) := Iff.rfl

/-- A map `π : Fin (2 * n) → Fin n` is 2-to-1 if every fiber has cardinality 2. -/
@[expose] def IsTwoToOne {n : ℕ} (π : Fin (2 * n) → Fin n) : Prop :=
  ∀ i : Fin n, (univ.filter fun j : Fin (2 * n) => π j = i).card = 2

/-- The finite set of all 2-to-1 maps `Fin (2 * n) → Fin n`. -/
noncomputable def twoToOneMaps (n : ℕ) : Finset (Fin (2 * n) → Fin n) := by
  classical exact univ.filter IsTwoToOne

theorem mem_twoToOneMaps_iff {n : ℕ} {π : Fin (2 * n) → Fin n} :
    π ∈ twoToOneMaps n ↔ IsTwoToOne π := by
  classical simp [twoToOneMaps]

/-- The canonical 2-to-1 map `j ↦ j / 2` shows `twoToOneMaps n` is nonempty. -/
theorem twoToOneMaps_nonempty (n : ℕ) : (twoToOneMaps n).Nonempty := by
  refine ⟨fun j => ⟨j.1 / 2, by omega⟩, mem_twoToOneMaps_iff.2 fun i => ?_⟩
  have hEq : (univ.filter fun j : Fin (2 * n) => (⟨j.1 / 2, by omega⟩ : Fin n) = i) =
      ({⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩} : Finset (Fin (2 * n))) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    omega
  rw [hEq, card_pair]
  intro h
  have hval : 2 * i.1 = 2 * i.1 + 1 := congrArg Fin.val h
  omega

/-- The multiple choice hardness condition (Introduction). -/
@[expose] def MultipleChoiceCondition {A B : Type*} (M : Minion A B) : Prop :=
  ∃ (C : ℕ) (Sel : ∀ {n : ℕ}, 0 < n → ((Fin n → A) → B) → Finset (Fin n)),
    (∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → A) → B), M.mem hn f → (Sel hn f).card ≤ C) ∧
    ∀ {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f : (Fin n → A) → B) (π : Fin n → Fin m),
      M.mem hn f → ((Sel hn f).image π ∩ Sel hm (minor f π)).Nonempty

/-- The random 2-to-1 hardness condition (Preliminaries, Section 2.1). -/
@[expose] def RandomTwoToOneCondition {A B : Type*} (M : Minion A B) : Prop :=
  ∃ (C : ℕ) (τ : ℝ) (Sel : ∀ {n : ℕ}, 0 < n → ((Fin n → A) → B) → Finset (Fin n)),
    0 < τ ∧
    (∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → A) → B), M.mem hn f → (Sel hn f).card ≤ C) ∧
    ∀ {n : ℕ} (hn : 0 < n) (f : (Fin (2 * n) → A) → B),
      M.mem (by omega) f →
      τ ≤ ((twoToOneMaps n).filter fun π =>
          ((Sel (by omega) f).image π ∩ Sel hn (minor f π)).Nonempty).card /
        ((twoToOneMaps n).card : ℝ)

/-! ### Executable finite relational instances and `PCSP` as a `PromiseProblem` -/

/-- An executable finite relational structure instance of signature `sig`. -/
@[ext]
structure FinRelInstance (sig : List ℕ) where
  /-- Number of vertices `0, ..., vertices - 1`. -/
  vertices : ℕ
  /-- Listed constraint tuples for each relation symbol. -/
  tuples : (i : Fin sig.length) → List (Fin (sig.get i) → ℕ)
  deriving DecidableEq

/-- All vertex indices occurring in `I` are strictly less than `I.vertices`. -/
@[expose] def FinRelInstance.WellFormed {sig : List ℕ} (I : FinRelInstance sig) : Prop :=
  ∀ (i : Fin sig.length) (t : Fin (sig.get i) → ℕ), t ∈ I.tuples i → ∀ r, t r < I.vertices

/-- Interpret a finite relational instance on `ℕ` (unlisted vertices are isolated). -/
@[expose] def FinRelInstance.toRelStructNat {sig : List ℕ} (I : FinRelInstance sig) :
    RelStruct ℕ sig where
  rels i := {t | t ∈ I.tuples i}

theorem FinRelInstance.toRelStructNat_rels {sig : List ℕ} (I : FinRelInstance sig)
    (i : Fin sig.length) : I.toRelStructNat.rels i = {t | t ∈ I.tuples i} := rfl

/-- Interpret a finite relational instance on `Fin I.vertices`. -/
@[expose] def FinRelInstance.toRelStruct {sig : List ℕ} (I : FinRelInstance sig) :
    RelStruct (Fin I.vertices) sig where
  rels i := {t | (fun r => (t r).1) ∈ I.tuples i}

theorem FinRelInstance.hasHom_toRelStruct_iff {A : Type*} [Nonempty A] {sig : List ℕ}
    (I : FinRelInstance sig) (hI : I.WellFormed) (𝒜 : RelStruct A sig) :
    HasHom I.toRelStruct 𝒜 ↔ HasHom I.toRelStructNat 𝒜 := by
  constructor
  · rintro ⟨h, hh⟩
    inhabit A
    refine ⟨fun v => if hv : v < I.vertices then h ⟨v, hv⟩ else default, fun i t ht => ?_⟩
    have hfin : (fun r => (⟨t r, hI i t ht r⟩ : Fin I.vertices)) ∈ I.toRelStruct.rels i := ht
    have hres := hh i _ hfin
    convert hres using 1
    funext r
    simp [hI i t ht r]
  · rintro ⟨h, hh⟩
    refine ⟨fun v => h v.1, fun i t ht => ?_⟩
    exact hh i (fun r => (t r).1) ht

/-- Bit-string encoding of `FinRelInstance sig` via unary vertex count and framed tuple lists. -/
noncomputable def FinRelInstance.encoding (sig : List ℕ) : FinRelInstance sig ↪ List Bool :=
  ⟨fun I => encPair encUnary
      (encPi (Index := Fin sig.length) (encList (encList encUnary)))
      (I.vertices, fun i => (I.tuples i).map fun t => List.ofFn t),
    fun I J h => by
      have h' := (encPair encUnary
        (encPi (Index := Fin sig.length) (encList (encList encUnary)))).injective h
      apply FinRelInstance.ext
      · exact congrArg Prod.fst h'
      · funext i
        have hi := congrFun (congrArg Prod.snd h') i
        exact List.map_injective_iff.2 List.ofFn_injective hi⟩

theorem FinRelInstance.encoding_apply (sig : List ℕ) (I : FinRelInstance sig) :
    FinRelInstance.encoding sig I =
      encPair encUnary (encPi (Index := Fin sig.length) (encList (encList encUnary)))
        (I.vertices, fun i => (I.tuples i).map fun t => List.ofFn t) := by
  rfl

/-- The decision Promise CSP `PCSP(𝒜, ℬ)` on finite relational instances. -/
@[expose] def PCSP {A B : Type} {sig : List ℕ}
    (𝒜 : RelStruct A sig) (ℬ : RelStruct B sig) (hAB : HasHom 𝒜 ℬ) :
    PromiseProblem (FinRelInstance sig) where
  yes := {I | I.WellFormed ∧ HasHom I.toRelStructNat 𝒜}
  no := {I | I.WellFormed ∧ ¬ HasHom I.toRelStructNat ℬ}
  disjoint := Set.disjoint_left.2 fun _ hY hN => hN.2 (hY.2.trans hAB)

/-! ### Tractable Boolean minions and negation -/

/-- Pointwise Boolean negation of an operation `f`. -/
@[expose] def negFun {n : ℕ} (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool :=
  fun x => !f x

theorem negFun_apply {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    negFun f x = !f x := rfl

/-- The negation of a Boolean minion consists of negations of all its members. -/
@[expose] def negMinion (M : Minion Bool Bool) : Minion Bool Bool where
  mem hn f := M.mem hn (negFun f)
  minor_closed {n m f} hn hm π hf := by
    have hEq : negFun (minor f π) = minor (negFun f) π := rfl
    rw [hEq]
    exact M.minor_closed hn hm π hf

/-- A Boolean minion contains a constant function (`0` or `1`). -/
@[expose] def ContainsConstant (M : Minion Bool Bool) : Prop :=
  ∃ (b : Bool) (n : ℕ) (hn : 0 < n), M.mem hn (fun _ => b)

/-- The minion of all constant-false (`0`) functions. -/
@[expose] def constZeroMinion : Minion Bool Bool where
  mem _ f := f = fun _ => false
  minor_closed _ _ _ hf := by subst hf; rfl

/-- The `m`-ary `max` (`OR`) function. -/
@[expose] def maxFun (m : ℕ) : (Fin m → Bool) → Bool :=
  fun x => decide (∃ i : Fin m, x i = true)

theorem maxFun_apply (m : ℕ) (x : Fin m → Bool) :
    maxFun m x = decide (∃ i : Fin m, x i = true) := rfl

/-- The minion `MAX` generated by all `max` functions (equivalently, all non-empty ORs). -/
@[expose] def maxMinion : Minion Bool Bool where
  mem _ f := ∃ (m : ℕ) (π : Fin m → Fin _), 0 < m ∧ f = minor (maxFun m) π
  minor_closed _ _ σ := by
    rintro ⟨m, π, hm, rfl⟩
    exact ⟨m, σ ∘ π, hm, rfl⟩

/-- The `m`-ary `min` (`AND`) function. -/
@[expose] def minFun (m : ℕ) : (Fin m → Bool) → Bool :=
  fun x => decide (∀ i : Fin m, x i = true)

theorem minFun_apply (m : ℕ) (x : Fin m → Bool) :
    minFun m x = decide (∀ i : Fin m, x i = true) := rfl

/-- The minion `MIN` generated by all `min` functions. -/
@[expose] def minMinion : Minion Bool Bool where
  mem _ f := ∃ (m : ℕ) (π : Fin m → Fin _), 0 < m ∧ f = minor (minFun m) π
  minor_closed _ _ σ := by
    rintro ⟨m, π, hm, rfl⟩
    exact ⟨m, σ ∘ π, hm, rfl⟩

/-- The `(2m+1)`-ary odd parity (`XOR`) function. -/
@[expose] def xorFun (m : ℕ) : (Fin (2 * m + 1) → Bool) → Bool :=
  fun x => decide (Odd (weight x))

/-- The minion `XOR` generated by all odd-arity parity functions. -/
@[expose] def xorMinion : Minion Bool Bool where
  mem _ f := ∃ (m : ℕ) (π : Fin (2 * m + 1) → Fin _), f = minor (xorFun m) π
  minor_closed _ _ σ := by
    rintro ⟨m, π, rfl⟩
    exact ⟨m, σ ∘ π, rfl⟩

/-- The `(2m+1)`-ary alternating threshold function `at^(m)` with `m+1` positive and `m` negative
variables. -/
@[expose] def atFun (m : ℕ) : (Fin (m + 1 + m) → Bool) → Bool :=
  fun x => decide (
    (univ.filter fun i : Fin (m + 1) => x (Fin.castAdd m i) = true).card >
    (univ.filter fun j : Fin m => x (Fin.natAdd (m + 1) j) = true).card)

theorem atFun_apply (m : ℕ) (x : Fin (m + 1 + m) → Bool) :
    atFun m x = decide (
      (univ.filter fun i : Fin (m + 1) => x (Fin.castAdd m i) = true).card >
      (univ.filter fun j : Fin m => x (Fin.natAdd (m + 1) j) = true).card) := rfl

/-- The minion `AT` generated by all alternating threshold functions. -/
@[expose] def atMinion : Minion Bool Bool where
  mem _ f := ∃ (m : ℕ) (π : Fin (m + 1 + m) → Fin _), f = minor (atFun m) π
  minor_closed _ _ σ := by
    rintro ⟨m, π, rfl⟩
    exact ⟨m, σ ∘ π, rfl⟩

/-- The `m`-ary `t`-threshold function `thr_t^(m)(x) = 1 ↔ |x| > t * m`. -/
@[expose] noncomputable def thrFun (t : ℝ) (m : ℕ) : (Fin m → Bool) → Bool :=
  fun x => by classical exact decide (t * (m : ℝ) < (weight x : ℝ))

theorem thrFun_eq_true_iff (t : ℝ) (m : ℕ) (x : Fin m → Bool) :
    thrFun t m x = true ↔ t * (m : ℝ) < (weight x : ℝ) := by classical simp [thrFun]

theorem thrFun_eq_false_iff (t : ℝ) (m : ℕ) (x : Fin m → Bool) :
    thrFun t m x = false ↔ (weight x : ℝ) ≤ t * (m : ℝ) := by classical simp [thrFun]

/-- The minion `THR_t` generated by all `thr_t^(m)` with `t * m ∉ ℕ`. -/
@[expose] def thrMinion (t : ℝ) : Minion Bool Bool where
  mem _ f := ∃ (m : ℕ) (π : Fin m → Fin _),
    0 < m ∧ (∀ k : ℕ, t * (m : ℝ) ≠ (k : ℝ)) ∧ f = minor (thrFun t m) π
  minor_closed _ _ σ := by
    rintro ⟨m, π, hm, hnt, rfl⟩
    exact ⟨m, σ ∘ π, hm, hnt, rfl⟩

theorem maxMinion_sub_iff {M : Minion Bool Bool} :
    maxMinion.Sub M ↔ ∀ (m : ℕ) (hm : 0 < m), M.mem hm (maxFun m) := by
  constructor
  · intro h m hm
    exact h hm (maxFun m) ⟨m, id, hm, rfl⟩
  · rintro h n hn f ⟨m, π, hm, rfl⟩
    exact M.minor_closed hm hn π (h m hm)

theorem minMinion_sub_iff {M : Minion Bool Bool} :
    minMinion.Sub M ↔ ∀ (m : ℕ) (hm : 0 < m), M.mem hm (minFun m) := by
  constructor
  · intro h m hm
    exact h hm (minFun m) ⟨m, id, hm, rfl⟩
  · rintro h n hn f ⟨m, π, hm, rfl⟩
    exact M.minor_closed hm hn π (h m hm)

theorem atMinion_sub_iff {M : Minion Bool Bool} :
    atMinion.Sub M ↔ ∀ m : ℕ, M.mem (by omega) (atFun m) := by
  constructor
  · intro h m
    exact h (by omega) (atFun m) ⟨m, id, rfl⟩
  · rintro h n hn f ⟨m, π, rfl⟩
    exact M.minor_closed (by omega) hn π (h m)

theorem thrMinion_sub_iff {M : Minion Bool Bool} {t : ℝ} :
    (thrMinion t).Sub M ↔
      ∀ (m : ℕ) (hm : 0 < m), (∀ k : ℕ, t * (m : ℝ) ≠ (k : ℝ)) → M.mem hm (thrFun t m) := by
  constructor
  · intro h m hm hnt
    exact h hm (thrFun t m) ⟨m, id, hm, hnt, rfl⟩
  · rintro h n hn f ⟨m, π, hm, hnt, rfl⟩
    exact M.minor_closed hm hn π (h m hm hnt)

/-! ### General product distributions and `p`-biased Fourier analysis -/

/-- Coordinatewise product distribution weight `μ_r(x) = ∏_i (if x_i then r_i else 1 - r_i)`. -/
@[expose] def prodWeight {ι : Type*} [Fintype ι] (r : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i = true then r i else 1 - r i

theorem prodWeight_eq_prod {ι : Type*} [Fintype ι] (r : ι → ℝ) (x : ι → Bool) :
    prodWeight r x = ∏ i : ι, if x i = true then r i else 1 - r i := rfl

/-- Expectation under the product distribution `μ_r`. -/
@[expose] def prodAverage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, prodWeight r x * f x

theorem prodAverage_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (f : (ι → Bool) → ℝ) : prodAverage r f = ∑ x, prodWeight r x * f x := rfl

/-- `μ_p`-probability of a predicate `P` on `{0, 1}^ι`. -/
@[expose] noncomputable def bernoulliProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (P : (ι → Bool) → Prop) : ℝ := by
  classical exact ∑ x with P x, bernoulliWeight p x

theorem bernoulliProb_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (P : (ι → Bool) → Prop) [DecidablePred P] :
    bernoulliProb p P = ∑ x with P x, bernoulliWeight p x := by
  classical
  simp only [bernoulliProb]
  exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl

theorem prodWeight_const {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → Bool) :
    prodWeight (fun _ : ι => p) x = bernoulliWeight p x := rfl

theorem prodAverage_const {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (f : (ι → Bool) → ℝ) :
    prodAverage (fun _ : ι => p) f = bernoulliAverage p f := rfl

theorem prodWeight_nonneg {ι : Type*} [Fintype ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (x : ι → Bool) : 0 ≤ prodWeight r x :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [hr0 i, hr1 i]

theorem bernoulliWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ι → Bool) : 0 ≤ bernoulliWeight p x :=
  prodWeight_nonneg (fun _ => hp0) (fun _ => hp1) x

theorem prodAverage_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (g : ι → Bool → ℝ) :
    prodAverage r (fun x => ∏ i, g i (x i)) = ∏ i, ((1 - r i) * g i false + r i * g i true) := by
  let h : ι → Bool → ℝ := fun i b => (if b = true then r i else 1 - r i) * g i b
  have hEq : prodAverage r (fun x => ∏ i, g i (x i)) = ∑ x : ι → Bool, ∏ i, h i (x i) := by
    simp only [prodAverage, prodWeight, ← Finset.prod_mul_distrib, h]
  rw [hEq, ← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun i _ => by simp [h, add_comm]

theorem sum_prodWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (r : ι → ℝ) :
    ∑ x : ι → Bool, prodWeight r x = 1 := by
  simpa only [prodAverage, Finset.prod_const_one, mul_one, sub_add_cancel] using
    prodAverage_prod r (fun _ _ => (1 : ℝ))

/-- Flip the `i`-th coordinate of a bitstring. -/
@[expose] def flipBit {ι : Type*} [DecidableEq ι] (x : ι → Bool) (i : ι) : ι → Bool :=
  Function.update x i (!x i)

theorem flipBit_eq_update {ι : Type*} [DecidableEq ι] (x : ι → Bool) (i : ι) :
    flipBit x i = Function.update x i (!x i) := rfl

@[simp] theorem flipBit_self {ι : Type*} [DecidableEq ι] (x : ι → Bool) (i : ι) :
    flipBit x i i = !x i := by simp [flipBit]

@[simp] theorem flipBit_ne {ι : Type*} [DecidableEq ι] (x : ι → Bool) {i j : ι} (h : j ≠ i) :
    flipBit x i j = x j := by simp [flipBit, h]

@[simp] theorem flipBit_flipBit {ι : Type*} [DecidableEq ι] (x : ι → Bool) (i : ι) :
    flipBit (flipBit x i) i = x := funext fun j => by
  by_cases h : j = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

theorem flipBit_involutive {ι : Type*} [DecidableEq ι] (i : ι) :
    Function.Involutive (fun x : ι → Bool => flipBit x i) := fun x => flipBit_flipBit x i

theorem flipBit_bijective {ι : Type*} [DecidableEq ι] (i : ι) :
    Function.Bijective (fun x : ι → Bool => flipBit x i) := (flipBit_involutive i).bijective

/-- Real-valued Boolean indicator `0`/`1` (`bitVal ℝ ∘ f`). -/
@[expose] def boolReal {ι : Type*} (f : (ι → Bool) → Bool) : (ι → Bool) → ℝ :=
  fun x => bitVal ℝ (f x)

theorem boolReal_eq_bitVal {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) :
    boolReal f x = bitVal ℝ (f x) := rfl

@[simp] theorem boolReal_apply {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) :
    boolReal f x = if f x = true then 1 else 0 := by simp [boolReal, bitVal]

theorem boolReal_sq {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) :
    boolReal f x ^ 2 = boolReal f x := by cases h : f x <;> simp [boolReal, bitVal]

theorem boolReal_sub_sq {ι : Type*} (f g : (ι → Bool) → Bool) (x : ι → Bool) :
    (boolReal f x - boolReal g x) ^ 2 = if f x ≠ g x then 1 else 0 := by
  cases hf : f x <;> cases hg : g x <;> simp only [boolReal, bitVal, hf, hg] <;> norm_num

/-- The `p`-biased singleton Fourier character `χ_i^{(p)}(x) = (x_i - p) / √(p(1-p))`. -/
@[expose] noncomputable def biasedChiSingle (p : ℝ) (b : Bool) : ℝ :=
  (bitVal ℝ b - p) / Real.sqrt (p * (1 - p))

theorem biasedChiSingle_eq (p : ℝ) (b : Bool) :
    biasedChiSingle p b = (bitVal ℝ b - p) / Real.sqrt (p * (1 - p)) := rfl

/-- The `p`-biased Fourier character `χ_S^{(p)}(x) = ∏_{i ∈ S} χ_i^{(p)}(x_i)`. -/
@[expose] noncomputable def biasedChi {ι : Type*} (p : ℝ) (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, biasedChiSingle p (x i)

theorem biasedChi_eq_prod {ι : Type*} (p : ℝ) (S : Finset ι) (x : ι → Bool) :
    biasedChi p S x = ∏ i ∈ S, biasedChiSingle p (x i) := rfl

@[simp] theorem biasedChi_empty {ι : Type*} (p : ℝ) (x : ι → Bool) :
    biasedChi p (∅ : Finset ι) x = 1 := by simp [biasedChi]

theorem biasedChi_singleton {ι : Type*} (p : ℝ) (i : ι) (x : ι → Bool) :
    biasedChi p ({i} : Finset ι) x = biasedChiSingle p (x i) := by simp [biasedChi]

theorem biasedChiSingle_expect {p : ℝ} :
    (1 - p) * biasedChiSingle p false + p * biasedChiSingle p true = 0 := by
  simp only [biasedChiSingle, bitVal_false, bitVal_true]; ring

theorem biasedChiSingle_sq_expect {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * biasedChiSingle p false ^ 2 + p * biasedChiSingle p true ^ 2 = 1 := by
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hpos.le
  simp only [biasedChiSingle, bitVal_false, bitVal_true, div_pow, hsq]
  have hne : p * (1 - p) ≠ 0 := hpos.ne'
  field_simp [hne]
  ring

/-- The inner product on `L²({0, 1}^ι, μ_p)`. -/
@[expose] def biasedInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f g : (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage p fun x => f x * g x

theorem biasedInner_eq_bernoulliAverage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f g : (ι → Bool) → ℝ) :
    biasedInner p f g = bernoulliAverage p (fun x => f x * g x) := rfl

/-- The `p`-biased Fourier coefficient `f̂^{(p)}(S) = ⟨f, χ_S^{(p)}⟩`. -/
@[expose] noncomputable def biasedFourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  biasedInner p f (biasedChi p S)

theorem biasedFourierCoeff_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff p f S = biasedInner p f (biasedChi p S) := rfl

theorem bernoulliAverage_biasedChi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (S : Finset ι) :
    bernoulliAverage p (biasedChi p S) = if S = ∅ then 1 else 0 := by
  let g : ι → Bool → ℝ := fun i b => if i ∈ S then biasedChiSingle p b else 1
  have h : biasedChi p S = fun x => ∏ i : ι, g i (x i) := by
    funext x
    simp [biasedChi, g, Finset.prod_ite_mem]
  rw [h, bernoulliAverage_prod p g]
  by_cases hS : S = ∅
  · subst hS; simp [g]
  · simp only [hS, ↓reduceIte]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
    refine Finset.prod_eq_zero (mem_univ i) ?_
    simp [g, hi, biasedChiSingle_expect]

theorem biasedFourierCoeff_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) : biasedFourierCoeff p f ∅ = bernoulliAverage p f := by
  simp [biasedFourierCoeff, biasedInner]

/-- Orthonormality of `p`-biased Fourier characters. -/
theorem biasedInner_biasedChi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S T : Finset ι) :
    biasedInner p (biasedChi p S) (biasedChi p T) = if S = T then 1 else 0 := by
  let g : ι → Bool → ℝ := fun i b =>
    (if i ∈ S then biasedChiSingle p b else 1) * (if i ∈ T then biasedChiSingle p b else 1)
  have h : (fun x => biasedChi p S x * biasedChi p T x) = fun x => ∏ i : ι, g i (x i) := by
    funext x
    rw [Finset.prod_mul_distrib]
    simp [biasedChi, Finset.prod_ite_mem]
  rw [biasedInner, h, bernoulliAverage_prod p g]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [g, hi, ↓reduceIte, ← sq]
      exact biasedChiSingle_sq_expect hp0 hp1
    · simp [g, hi]
  · simp only [hST, ↓reduceIte]
    have hne : (symmDiff S T).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact hST (symmDiff_eq_bot.1 h0)
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (mem_univ i) ?_
    rw [Finset.mem_symmDiff] at hi
    rcases hi with ⟨hiS, hiT⟩ | ⟨hiT, hiS⟩
    · simp [g, hiS, hiT, biasedChiSingle_expect]
    · simp [g, hiS, hiT, biasedChiSingle_expect]

/-- Pointwise completeness of the `p`-biased Fourier basis:
`∑_S χ_S^{(p)}(x) χ_S^{(p)}(y) = (μ_p(x))⁻¹` if `x = y` and `0` otherwise. -/
theorem sum_biasedChi_mul_biasedChi {ι : Type*} [Fintype ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : ι → Bool) :
    ∑ S : Finset ι, biasedChi p S x * biasedChi p S y =
      if x = y then (bernoulliWeight p x)⁻¹ else 0 := by
  classical
  have hprod : ∑ S : Finset ι, biasedChi p S x * biasedChi p S y =
      ∏ i : ι, (biasedChiSingle p (x i) * biasedChiSingle p (y i) + 1) := by
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [biasedChi, Finset.prod_mul_distrib]
  rw [hprod]
  have hpos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  have hsq : Real.sqrt (p * (1 - p)) * Real.sqrt (p * (1 - p)) = p * (1 - p) :=
    Real.mul_self_sqrt hpos.le
  have hsingle (a b : Bool) :
      biasedChiSingle p a * biasedChiSingle p b + 1 =
        if a = b then (if a = true then p else 1 - p)⁻¹ else 0 := by
    simp only [biasedChiSingle, div_mul_div_comm, hsq]
    have hp0' : p ≠ 0 := hp0.ne'
    have hp1' : 1 - p ≠ 0 := (sub_pos.2 hp1).ne'
    cases a <;> cases b <;> simp [bitVal] <;> field_simp [hp0', hp1'] <;> ring
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, bernoulliWeight]
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hsingle]
  · simp only [hxy, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    refine Finset.prod_eq_zero (mem_univ i) ?_
    simp [hsingle, hi]

/-- The `p`-biased Fourier decomposition `f(x) = ∑_S f̂^{(p)}(S) χ_S^{(p)}(x)`. -/
theorem eq_sum_biasedFourierCoeff_mul_biasedChi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    f x = ∑ S : Finset ι, biasedFourierCoeff p f S * biasedChi p S x := by
  simp only [biasedFourierCoeff, biasedInner, bernoulliAverage, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (y : ι → Bool) :
      ∑ S : Finset ι, bernoulliWeight p y * (f y * biasedChi p S y) * biasedChi p S x =
        bernoulliWeight p y * f y * ∑ S : Finset ι, biasedChi p S y * biasedChi p S x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  simp_rw [hterm, sum_biasedChi_mul_biasedChi hp0 hp1]
  rw [Finset.sum_eq_single x]
  · have hpos := (bernoulliWeight_pos (ι := ι) hp0 hp1 x).ne'
    simp [mul_assoc, mul_left_comm, hpos]
  · intro y _ hyx
    simp [hyx]
  · intro hx; exact (hx (mem_univ x)).elim

/-- Linearity of `biasedFourierCoeff`. -/
theorem biasedFourierCoeff_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff p (fun x => f x + g x) S =
      biasedFourierCoeff p f S + biasedFourierCoeff p g S := by
  simp only [biasedFourierCoeff, biasedInner, add_mul, bernoulliAverage_add]

theorem biasedFourierCoeff_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff p (fun x => f x - g x) S =
      biasedFourierCoeff p f S - biasedFourierCoeff p g S := by
  simp only [biasedFourierCoeff, biasedInner, sub_mul, bernoulliAverage_sub]

theorem biasedFourierCoeff_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p c : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff p (fun x => c * f x) S = c * biasedFourierCoeff p f S := by
  simp only [biasedFourierCoeff, biasedInner, mul_assoc, bernoulliAverage_const_mul]

/-- The `p`-biased Plancherel identity `⟨f, g⟩ = ∑_S f̂^{(p)}(S) ĝ^{(p)}(S)`. -/
theorem biased_plancherel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f g : (ι → Bool) → ℝ) :
    biasedInner p f g = ∑ S : Finset ι, biasedFourierCoeff p f S * biasedFourierCoeff p g S := by
  have h : (fun x => f x * g x) =
      fun x => ∑ S : Finset ι, biasedFourierCoeff p f S * (g x * biasedChi p S x) := by
    funext x
    conv_lhs => rw [eq_sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f x]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun S _ => by ring
  rw [biasedInner, h, bernoulliAverage_sum]
  exact Finset.sum_congr rfl fun S _ => by rw [bernoulliAverage_const_mul]; rfl

/-- The `p`-biased Parseval identity `E_p[f^2] = ∑_S f̂^{(p)}(S)^2`. -/
theorem biased_parseval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => f x ^ 2) = ∑ S : Finset ι, biasedFourierCoeff p f S ^ 2 := by
  simpa only [biasedInner, sq] using biased_plancherel hp0 hp1 f f

theorem biasedFourierCoeff_biasedChi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S T : Finset ι) :
    biasedFourierCoeff p (biasedChi p S) T = if S = T then 1 else 0 :=
  biasedInner_biasedChi hp0 hp1 S T

theorem biasedFourierCoeff_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (s : Finset α) (f : α → (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff p (fun x => ∑ a ∈ s, f a x) S = ∑ a ∈ s, biasedFourierCoeff p (f a) S := by
  simp only [biasedFourierCoeff, biasedInner, Finset.sum_mul, bernoulliAverage_sum]

/-! ### Influence, total influence, and Propositions 2.4 & Corollary 2.5 -/

/-- Expectation of `f` under a probability mass function `Ω : (ι → Bool) → ℝ`. -/
@[expose] def distExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : (ι → Bool) → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, Ω x * f x

theorem distExpect_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : (ι → Bool) → ℝ) (f : (ι → Bool) → ℝ) : distExpect Ω f = ∑ x, Ω x * f x := rfl

/-- Measure of a subset `A` under a probability mass function `Ω`. -/
@[expose] def distMeasure {ι : Type*}
    (Ω : (ι → Bool) → ℝ) (A : Finset (ι → Bool)) : ℝ :=
  ∑ x ∈ A, Ω x

/-- Coordinate influence `Inf_i^Ω[f] = E_{x ~ Ω}[(f(x) - f(x ⊕ i))²]`. -/
@[expose] def influence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : (ι → Bool) → ℝ) (f : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  distExpect Ω fun x => (f x - f (flipBit x i)) ^ 2

theorem influence_eq_distExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : (ι → Bool) → ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    influence Ω f i = distExpect Ω (fun x => (f x - f (flipBit x i)) ^ 2) := rfl

/-- Total influence `I^Ω[f] = ∑_i Inf_i^Ω[f]`. -/
@[expose] def totalInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : (ι → Bool) → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ i : ι, influence Ω f i

theorem totalInfluence_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : (ι → Bool) → ℝ) (f : (ι → Bool) → ℝ) :
    totalInfluence Ω f = ∑ i : ι, influence Ω f i := rfl

/-- `p`-biased coordinate influence `Inf_i^{(p)}[f]`. -/
abbrev biasedInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  influence (bernoulliWeight p) f i

theorem biasedInfluence_eq_distExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    biasedInfluence p f i = distExpect (bernoulliWeight p) (fun x => (f x - f (flipBit x i)) ^ 2) :=
  rfl

/-- `p`-biased total influence `I^{(p)}[f]`. -/
abbrev biasedTotalInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  totalInfluence (bernoulliWeight p) f

theorem biasedTotalInfluence_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) :
    biasedTotalInfluence p f = ∑ i : ι, biasedInfluence p f i := rfl

theorem influence_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : (ι → Bool) → ℝ} (hΩ : ∀ x, 0 ≤ Ω x) (f : (ι → Bool) → ℝ) (i : ι) : 0 ≤ influence Ω f i :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hΩ x) (sq_nonneg _)

theorem totalInfluence_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : (ι → Bool) → ℝ} (hΩ : ∀ x, 0 ≤ Ω x) (f : (ι → Bool) → ℝ) : 0 ≤ totalInfluence Ω f :=
  Finset.sum_nonneg fun i _ => influence_nonneg hΩ f i

theorem influence_boolReal_eq_distMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : (ι → Bool) → ℝ) (f : (ι → Bool) → Bool) (i : ι) :
    influence Ω (boolReal f) i =
      distMeasure Ω (univ.filter fun x => f x ≠ f (flipBit x i)) := by
  classical
  simp only [influence, distExpect, distMeasure, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsq : (boolReal f x - boolReal f (flipBit x i)) ^ 2 =
      if f x ≠ f (flipBit x i) then 1 else 0 := by
    cases h1 : f x <;> cases h2 : f (flipBit x i) <;>
      simp only [boolReal, bitVal, h1, h2] <;> norm_num
  rw [hsq]
  split_ifs <;> ring

theorem influence_boolReal_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : (ι → Bool) → ℝ} (hΩ0 : ∀ x, 0 ≤ Ω x) (hΩ1 : ∑ x, Ω x = 1)
    (f : (ι → Bool) → Bool) (i : ι) :
    influence Ω (boolReal f) i ≤ 1 := by
  rw [influence_boolReal_eq_distMeasure, distMeasure]
  calc ∑ x ∈ univ.filter _, Ω x ≤ ∑ x : ι → Bool, Ω x :=
        Finset.sum_le_univ_sum_of_nonneg hΩ0
    _ = 1 := hΩ1

theorem totalInfluence_boolReal_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : (ι → Bool) → ℝ} (hΩ0 : ∀ x, 0 ≤ Ω x) (hΩ1 : ∑ x, Ω x = 1)
    (f : (ι → Bool) → Bool) :
    totalInfluence Ω (boolReal f) ≤ (Fintype.card ι : ℝ) := by
  calc totalInfluence Ω (boolReal f) ≤ ∑ _ : ι, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => influence_boolReal_le_one hΩ0 hΩ1 f i
    _ = (Fintype.card ι : ℝ) := by simp

theorem biasedInfluence_eq_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) (i : ι) :
    biasedInfluence p f i =
      bernoulliAverage p fun x =>
        (f (Function.update x i true) - f (Function.update x i false)) ^ 2 := by
  simp only [biasedInfluence, influence, distExpect, bernoulliAverage]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  cases hxi : x i
  · have h1 : Function.update x i false = x := Function.update_eq_self_iff.2 hxi.symm
    have h2 : flipBit x i = Function.update x i true := by simp [flipBit, hxi]
    rw [h1, h2]; ring
  · have h1 : Function.update x i true = x := Function.update_eq_self_iff.2 hxi.symm
    have h2 : flipBit x i = Function.update x i false := by simp [flipBit, hxi]
    rw [h1, h2]

/-- **Proposition 2.4** (`Prelims.tex:194-199`): `p`-biased coordinate influence equals
`(p(1-p))⁻¹ ∑_{S ∋ i} f̂^{(p)}(S)²`. -/
theorem biasedInfluence_eq_sum_fourierCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) (i : ι) :
    biasedInfluence p f i =
      (p * (1 - p))⁻¹ * ∑ S with i ∈ S, biasedFourierCoeff p f S ^ 2 := by
  set Δ : (ι → Bool) → ℝ := fun x =>
    f (Function.update x i true) - f (Function.update x i false)
  set g : (ι → Bool) → ℝ := fun x =>
    f x - ((1 - p) * f (Function.update x i false) + p * f (Function.update x i true))
  have hg_cases (x : ι → Bool) :
      g x = if x i = true then (1 - p) * Δ x else -p * Δ x := by
    simp only [g, Δ]
    cases hxi : x i
    · have h0 : Function.update x i false = x := Function.update_eq_self_iff.2 hxi.symm
      simp [h0]; ring
    · have h1 : Function.update x i true = x := Function.update_eq_self_iff.2 hxi.symm
      simp [h1]; ring
  have hg_fourier (x : ι → Bool) :
      g x = ∑ S with i ∈ S, biasedFourierCoeff p f S * biasedChi p S x := by
    have havg : (1 - p) * f (Function.update x i false) + p * f (Function.update x i true) =
        ∑ S with i ∉ S, biasedFourierCoeff p f S * biasedChi p S x := by
      conv_lhs =>
        rw [eq_sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f (Function.update x i false),
          eq_sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f (Function.update x i true)]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hi : i ∈ S
      · simp only [hi, not_true_eq_false, ↓reduceIte]
        have hch (b : Bool) : biasedChi p S (Function.update x i b) =
            biasedChiSingle p b * biasedChi p (S.erase i) x := by
          rw [biasedChi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hch false, hch true]
        have h0 := biasedChiSingle_expect (p := p)
        linear_combination biasedFourierCoeff p f S * biasedChi p (S.erase i) x * h0
      · simp only [hi, not_false_eq_true, ↓reduceIte]
        have hch (b : Bool) : biasedChi p S (Function.update x i b) = biasedChi p S x := by
          refine Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
        rw [hch false, hch true]
        ring
    have hsplit : f x =
        (∑ S with i ∈ S, biasedFourierCoeff p f S * biasedChi p S x) +
        (∑ S with i ∉ S, biasedFourierCoeff p f S * biasedChi p S x) := by
      rw [Finset.sum_filter_add_sum_filter_not]
      exact eq_sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f x
    dsimp only [g]
    linarith
  have hg_coeff (S : Finset ι) :
      biasedFourierCoeff p g S = if i ∈ S then biasedFourierCoeff p f S else 0 := by
    have h1 : g = fun x => ∑ T with i ∈ T, biasedFourierCoeff p f T * biasedChi p T x :=
      funext hg_fourier
    rw [h1, biasedFourierCoeff_sum]
    simp_rw [biasedFourierCoeff_const_mul, biasedFourierCoeff_biasedChi hp0 hp1]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single S]
      · simp [hi]
      · intro T _ hTS; simp [hTS]
      · intro h; exact (h (mem_filter.2 ⟨mem_univ S, hi⟩)).elim
    · simp only [hi, ↓reduceIte]
      refine Finset.sum_eq_zero fun T hT => ?_
      have hTS : T ≠ S := fun h => hi (h ▸ (mem_filter.1 hT).2)
      simp [hTS]
  have hnorm : bernoulliAverage p (fun x => g x ^ 2) =
      ∑ S with i ∈ S, biasedFourierCoeff p f S ^ 2 := by
    rw [biased_parseval hp0 hp1 g, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hg_coeff S]
    split_ifs <;> simp
  have hnorm2 : bernoulliAverage p (fun x => g x ^ 2) =
      p * (1 - p) * biasedInfluence p f i := by
    rw [biasedInfluence_eq_update, ← bernoulliAverage_const_mul]
    simp only [bernoulliAverage]
    have e1 := sum_update_false_add_update_true i
      (fun x => bernoulliWeight p x * g x ^ 2)
    have e2 := sum_update_false_add_update_true i
      (fun x => bernoulliWeight p x * (p * (1 - p) * Δ x ^ 2))
    have hpt (x : ι → Bool) :
        bernoulliWeight p (Function.update x i false) * g (Function.update x i false) ^ 2 +
          bernoulliWeight p (Function.update x i true) * g (Function.update x i true) ^ 2 =
        bernoulliWeight p (Function.update x i false) *
            (p * (1 - p) * Δ (Function.update x i false) ^ 2) +
          bernoulliWeight p (Function.update x i true) *
            (p * (1 - p) * Δ (Function.update x i true) ^ 2) := by
      have hw : (1 - p) * bernoulliWeight p (Function.update x i true) =
          p * bernoulliWeight p (Function.update x i false) := by
        have hR (b : Bool) :
            ∏ j ∈ univ.erase i, (if Function.update x i b j = true then p else 1 - p) =
            ∏ j ∈ univ.erase i, (if x j = true then p else 1 - p) :=
          prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
        rw [bernoulliWeight, bernoulliWeight, ← mul_prod_erase univ _ (mem_univ i),
          ← mul_prod_erase univ _ (mem_univ i), hR, hR]
        simp only [Function.update_self, ite_true, Bool.false_eq_true, ite_false]
        ring
      have hΔ0 : Δ (Function.update x i false) = Δ x := by
        simp only [Δ, Function.update_idem]
      have hΔ1 : Δ (Function.update x i true) = Δ x := by
        simp only [Δ, Function.update_idem]
      rw [hg_cases, hg_cases, Function.update_self, Function.update_self, hΔ0, hΔ1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linear_combination (1 - 2 * p) * Δ x ^ 2 * hw
    have hsum : ∑ x, (bernoulliWeight p (Function.update x i false) *
          g (Function.update x i false) ^ 2 +
        bernoulliWeight p (Function.update x i true) * g (Function.update x i true) ^ 2) =
      ∑ x, (bernoulliWeight p (Function.update x i false) *
          (p * (1 - p) * Δ (Function.update x i false) ^ 2) +
        bernoulliWeight p (Function.update x i true) *
          (p * (1 - p) * Δ (Function.update x i true) ^ 2)) :=
      Finset.sum_congr rfl fun x _ => hpt x
    linarith
  have hpos : p * (1 - p) ≠ 0 := (mul_pos hp0 (sub_pos.2 hp1)).ne'
  rw [← hnorm, hnorm2]
  field_simp [hpos]

/-- **Corollary 2.5** (`Prelims.tex:223-228`): `p`-biased total influence equals
`(p(1-p))⁻¹ ∑_S |S| f̂^{(p)}(S)²`. -/
theorem biasedTotalInfluence_eq_sum_card_fourierCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (f : (ι → Bool) → ℝ) :
    biasedTotalInfluence p f =
      (p * (1 - p))⁻¹ * ∑ S : Finset ι, (S.card : ℝ) * biasedFourierCoeff p f S ^ 2 := by
  simp only [biasedTotalInfluence, totalInfluence,
    biasedInfluence_eq_sum_fourierCoeff_sq hp0 hp1, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-! ### The Shapley distribution and Owen's integral identity (Proposition 2.6) -/

/-- The Shapley distribution `Φ_n(x) = ((n + 1) * C(n, |x|))⁻¹` on `{0, 1}^ι`. -/
@[expose] noncomputable def shapleyWeight {ι : Type*} [Fintype ι] (x : ι → Bool) : ℝ :=
  (((Fintype.card ι + 1) * (Fintype.card ι).choose (weight x) : ℕ) : ℝ)⁻¹

theorem shapleyWeight_eq {ι : Type*} [Fintype ι] (x : ι → Bool) :
    shapleyWeight x = (((Fintype.card ι + 1) * (Fintype.card ι).choose (weight x) : ℕ) : ℝ)⁻¹ :=
  rfl

/-- Shapley influence (Shapley value) `Inf_i^Φ[f]`. -/
noncomputable abbrev shapleyInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  influence shapleyWeight f i

theorem shapleyInfluence_eq_influence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (i : ι) : shapleyInfluence f i = influence shapleyWeight f i := rfl

/-- Total Shapley influence `I^Φ[f]`. -/
noncomputable abbrev shapleyTotalInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : ℝ :=
  totalInfluence shapleyWeight f

theorem shapleyTotalInfluence_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : shapleyTotalInfluence f = ∑ i : ι, shapleyInfluence f i := rfl

theorem shapleyWeight_pos {ι : Type*} [Fintype ι] (x : ι → Bool) : 0 < shapleyWeight x := by
  rw [shapleyWeight, inv_pos]
  exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (Nat.choose_pos (weight_le x))

theorem shapleyWeight_nonneg {ι : Type*} [Fintype ι] (x : ι → Bool) : 0 ≤ shapleyWeight x :=
  (shapleyWeight_pos x).le

/-- Helper: finite-sum linearity of interval integrals. -/
private theorem intervalIntegral_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ p in a..b, ∑ i ∈ s, f i p = ∑ i ∈ s, ∫ p in a..b, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    have hxf : IntervalIntegrable (f x) volume a b := hf x (mem_insert_self x t)
    have htf : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun p => ∑ i ∈ t, f i p) volume a b := by
      have h1 := IntervalIntegrable.sum t htf
      have hfun : (∑ i ∈ t, f i) = fun p => ∑ i ∈ t, f i p := by
        funext p; exact Finset.sum_apply p t f
      rwa [hfun] at h1
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add hxf hsum, ih htf]

/-- The exact Beta integral `∫_0^1 p^k (1 - p)^(n - k) dp = ((n + 1) * C(n, k))⁻¹`. -/
theorem integral_pow_mul_one_sub_pow {n k : ℕ} (hk : k ≤ n) :
    ∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ (n - k) =
      (((n + 1) * n.choose k : ℕ) : ℝ)⁻¹ := by
  have hC : ∫ p in (0 : ℝ)..1, ((p : ℂ) ^ (((k : ℂ) + 1) - 1) *
      (1 - (p : ℂ)) ^ ((((n - k : ℕ) : ℂ) + 1) - 1)) =
      Complex.betaIntegral ((k : ℂ) + 1) (((n - k : ℕ) : ℂ) + 1) := rfl
  have hB := Complex.betaIntegral_eq_Gamma_mul_div ((k : ℂ) + 1) (((n - k : ℕ) : ℂ) + 1)
    (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity)
    (by simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; positivity)
  have hGamma : Complex.Gamma ((k : ℂ) + 1) * Complex.Gamma (((n - k : ℕ) : ℂ) + 1) /
      Complex.Gamma (((k : ℂ) + 1) + (((n - k : ℕ) : ℂ) + 1)) =
      ((k.factorial * (n - k).factorial : ℕ) : ℂ) / ((n + 1).factorial : ℂ) := by
    have hsum : ((k : ℂ) + 1) + (((n - k : ℕ) : ℂ) + 1) = (((n + 1 : ℕ) : ℂ) + 1) := by
      have hnat : k + (n - k) = n := Nat.add_sub_of_le hk
      have hcast : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast hnat
      push_cast
      linear_combination hcast
    rw [hsum, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
      Complex.Gamma_nat_eq_factorial]
    push_cast; ring
  have hIntEq : (((∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ (n - k)) : ℝ) : ℂ) =
      ∫ p in (0 : ℝ)..1, ((p : ℂ) ^ (((k : ℂ) + 1) - 1) *
        (1 - (p : ℂ)) ^ ((((n - k : ℕ) : ℂ) + 1) - 1)) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun p _ => ?_
    simp only [add_sub_cancel_right, Complex.cpow_natCast]
    push_cast; rfl
  have hEqC : (((∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ (n - k)) : ℝ) : ℂ) =
      ((((((n + 1) * n.choose k : ℕ) : ℝ)⁻¹ : ℝ)) : ℂ) := by
    rw [hIntEq, hC, hB, hGamma]
    have hch : n.choose k * (k.factorial * (n - k).factorial) = n.factorial := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using Nat.choose_mul_factorial_mul_factorial hk
    have hfac : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hkf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    have hnkf : ((n - k).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n - k)).ne'
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_pos n).ne'
    have hchne : (n.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    rw [hfac, ← hch]
    push_cast
    field_simp [hkf, hnkf, hn1, hchne]
  exact Complex.ofReal_injective hEqC

theorem sum_shapleyWeight {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ x : ι → Bool, shapleyWeight x = 1 := by
  have hint : ∀ x : ι → Bool,
      IntervalIntegrable (fun p : ℝ => bernoulliWeight p x) volume 0 1 := fun x => by
    have hcont : Continuous (fun p : ℝ => bernoulliWeight p x) := by
      simp only [bernoulliWeight_eq_pow_mul_pow]
      fun_prop
    exact hcont.intervalIntegrable 0 1
  have h1 : ∑ x : ι → Bool, ∫ p in (0 : ℝ)..1, bernoulliWeight p x =
      ∫ p in (0 : ℝ)..1, ∑ x : ι → Bool, bernoulliWeight p x :=
    (intervalIntegral_finset_sum univ (fun x p => bernoulliWeight p x) 0 1 fun x _ => hint x).symm
  have h2 : ∑ x : ι → Bool, ∫ p in (0 : ℝ)..1, bernoulliWeight p x =
      ∑ x : ι → Bool, shapleyWeight x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [bernoulliWeight_eq_pow_mul_pow]
    exact integral_pow_mul_one_sub_pow (weight_le x)
  rw [← h2, h1]
  have hsum : ∀ p : ℝ, ∑ x : ι → Bool, bernoulliWeight p x = 1 := fun p => by
    simpa [prodWeight_const] using sum_prodWeight (ι := ι) (fun _ => p)
  simp [hsum]

/-- **Proposition 2.6** (`Prelims.tex:246-251`, based on Owen 1972): for every function `f`
(in particular Boolean `f`), `Inf_i^Φ[f] = ∫_0^1 Inf_i^{(p)}[f] dp`. -/
theorem shapleyInfluence_eq_integral_biasedInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (i : ι) :
    shapleyInfluence f i = ∫ p in (0 : ℝ)..1, biasedInfluence p f i := by
  simp only [shapleyInfluence, biasedInfluence, influence, distExpect]
  rw [intervalIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_mul_const]
    congr 1
    simp_rw [bernoulliWeight_eq_pow_mul_pow]
    exact (integral_pow_mul_one_sub_pow (weight_le x)).symm
  · intro x _
    have hcont : Continuous (fun p : ℝ =>
        bernoulliWeight p x * (f x - f (flipBit x i)) ^ 2) := by
      simp only [bernoulliWeight_eq_pow_mul_pow]
      fun_prop
    exact hcont.intervalIntegrable 0 1

/-- Integrated version of Proposition 2.6 for total influence:
`I^Φ[f] = ∫_0^1 I^{(p)}[f] dp`. -/
theorem shapleyTotalInfluence_eq_integral_biasedTotalInfluence
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    shapleyTotalInfluence f = ∫ p in (0 : ℝ)..1, biasedTotalInfluence p f := by
  simp only [shapleyTotalInfluence, biasedTotalInfluence, totalInfluence]
  rw [intervalIntegral_finset_sum]
  · exact Finset.sum_congr rfl fun i _ => shapleyInfluence_eq_integral_biasedInfluence f i
  · intro i _
    have hcont : Continuous (fun p : ℝ => biasedInfluence p f i) := by
      simp only [biasedInfluence, influence, distExpect, bernoulliWeight_eq_pow_mul_pow]
      fun_prop
    exact hcont.intervalIntegrable 0 1

/-! ### Noise operator, noise sensitivity, Proposition 2.7, and Claim 2.8 -/

/-- The `(p, 1 - δ)`-noisy transition kernel `N_{1-δ}^{(p)}(x)(y)` on a single bit. -/
@[expose] def noisyBitWeight (p δ : ℝ) (a b : Bool) : ℝ :=
  (if b = a then 1 - δ else 0) + δ * (if b = true then p else 1 - p)

theorem noisyBitWeight_eq (p δ : ℝ) (a b : Bool) :
    noisyBitWeight p δ a b = (if b = a then 1 - δ else 0) + δ * (if b = true then p else 1 - p) :=
  rfl

/-- The `(p, 1 - δ)`-noisy distribution weight `N_{1-δ}^{(p)}(x)(y)` on `{0, 1}^ι`. -/
@[expose] def noisyWeight {ι : Type*} [Fintype ι] (p δ : ℝ) (x y : ι → Bool) : ℝ :=
  ∏ i : ι, noisyBitWeight p δ (x i) (y i)

theorem noisyWeight_eq_prod {ι : Type*} [Fintype ι] (p δ : ℝ) (x y : ι → Bool) :
    noisyWeight p δ x y = ∏ i : ι, noisyBitWeight p δ (x i) (y i) := rfl

/-- The `p`-biased noise operator `T_{1-δ}^{(p)} f(x) = E_{y ~ N_{1-δ}^{(p)}(x)}[f(y)]`. -/
@[expose] def biasedNoiseOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p δ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ y : ι → Bool, noisyWeight p δ x y * f y

theorem biasedNoiseOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p δ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp p δ f x = ∑ y : ι → Bool, noisyWeight p δ x y * f y := rfl

/-- The `p`-biased noise sensitivity `NS_{1-δ}^{(p)}[f] = Pr[f(x) ≠ f(y)]`. -/
@[expose] def biasedNoiseSensitivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p δ : ℝ) (f : (ι → Bool) → Bool) : ℝ :=
  ∑ x : ι → Bool, bernoulliWeight p x *
    ∑ y : ι → Bool, noisyWeight p δ x y * (if f x ≠ f y then (1 : ℝ) else 0)

theorem biasedNoiseSensitivity_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p δ : ℝ) (f : (ι → Bool) → Bool) :
    biasedNoiseSensitivity p δ f = ∑ x : ι → Bool, bernoulliWeight p x *
      ∑ y : ι → Bool, noisyWeight p δ x y * (if f x ≠ f y then (1 : ℝ) else 0) := rfl

theorem noisyBitWeight_nonneg {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (a b : Bool) : 0 ≤ noisyBitWeight p δ a b := by
  simp only [noisyBitWeight]
  cases a <;> cases b <;> simp <;> nlinarith

theorem noisyWeight_nonneg {ι : Type*} [Fintype ι] {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (x y : ι → Bool) :
    0 ≤ noisyWeight p δ x y :=
  Finset.prod_nonneg fun i _ => noisyBitWeight_nonneg hp0 hp1 hδ0 hδ1 (x i) (y i)

theorem sum_noisyBitWeight_right (p δ : ℝ) (a : Bool) :
    ∑ b : Bool, noisyBitWeight p δ a b = 1 := by
  cases a <;> simp [noisyBitWeight] <;> ring

theorem sum_noisyWeight_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p δ : ℝ) (x : ι → Bool) :
    ∑ y : ι → Bool, noisyWeight p δ x y = 1 := by
  simp only [noisyWeight, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => sum_noisyBitWeight_right p δ (x i)

/-- Reversibility of the `(p, 1 - δ)`-noisy kernel with respect to `μ_p`. -/
theorem bernoulliWeight_mul_noisyWeight_comm {ι : Type*} [Fintype ι]
    (p δ : ℝ) (x y : ι → Bool) :
    bernoulliWeight p x * noisyWeight p δ x y =
      bernoulliWeight p y * noisyWeight p δ y x := by
  simp only [bernoulliWeight, noisyWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp [noisyBitWeight] <;> ring

/-- Marginal distribution of `y ~ N_{1-δ}^{(p)}(x)` for `x ~ μ_p` is `μ_p`. -/
theorem sum_bernoulliWeight_mul_noisyWeight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p δ : ℝ) (y : ι → Bool) :
    ∑ x : ι → Bool, bernoulliWeight p x * noisyWeight p δ x y = bernoulliWeight p y := by
  simp_rw [bernoulliWeight_mul_noisyWeight_comm]
  rw [← Finset.mul_sum, sum_noisyWeight_right, mul_one]

theorem biasedNoiseOp_biasedChi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p δ : ℝ) (S : Finset ι) (x : ι → Bool) :
    biasedNoiseOp p δ (biasedChi p S) x = (1 - δ) ^ S.card * biasedChi p S x := by
  let g : ι → Bool → ℝ := fun i b =>
    noisyBitWeight p δ (x i) b * (if i ∈ S then biasedChiSingle p b else 1)
  have h : (fun y => noisyWeight p δ x y * biasedChi p S y) =
      fun y => ∏ i : ι, g i (y i) := by
    funext y
    rw [Finset.prod_mul_distrib]
    simp [noisyWeight, biasedChi, Finset.prod_ite_mem]
  rw [biasedNoiseOp, h, ← Fintype.prod_sum]
  have hfac (i : ι) :
      ∑ b : Bool, g i b = if i ∈ S then (1 - δ) * biasedChiSingle p (x i) else 1 := by
    by_cases hi : i ∈ S
    · simp only [g, hi, ↓reduceIte, Fintype.sum_bool, noisyBitWeight]
      have h0 := biasedChiSingle_expect (p := p)
      cases x i <;> simp <;> linear_combination δ * h0
    · simp only [g, hi, ↓reduceIte, mul_one]
      exact sum_noisyBitWeight_right p δ (x i)
  simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib,
    Finset.prod_const, biasedChi]

theorem biasedNoiseOp_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (p δ : ℝ) (s : Finset α) (f : α → (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp p δ (fun y => ∑ a ∈ s, f a y) x = ∑ a ∈ s, biasedNoiseOp p δ (f a) x := by
  simp only [biasedNoiseOp, Finset.mul_sum]; exact Finset.sum_comm

theorem biasedNoiseOp_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p δ c : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp p δ (fun y => c * f y) x = c * biasedNoiseOp p δ f x := by
  simp only [biasedNoiseOp, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring

/-- **Proposition 2.7** (`Prelims.tex:289-294`):
`T_{1-δ}^{(p)} f = ∑_S (1 - δ)^{|S|} f̂^{(p)}(S) χ_S^{(p)}`. -/
theorem biasedNoiseOp_eq_sum_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (δ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp p δ f x =
      ∑ S : Finset ι, (1 - δ) ^ S.card * biasedFourierCoeff p f S * biasedChi p S x := by
  have hf : f = fun y => ∑ S : Finset ι, biasedFourierCoeff p f S * biasedChi p S y :=
    funext (eq_sum_biasedFourierCoeff_mul_biasedChi hp0 hp1 f)
  conv_lhs => rw [hf]
  rw [biasedNoiseOp_sum]
  exact Finset.sum_congr rfl fun S _ => by
    rw [biasedNoiseOp_const_mul, biasedNoiseOp_biasedChi]; ring

theorem biasedFourierCoeff_biasedNoiseOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (δ : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff p (biasedNoiseOp p δ f) S =
      (1 - δ) ^ S.card * biasedFourierCoeff p f S := by
  have h1 : biasedNoiseOp p δ f =
      fun x => ∑ T : Finset ι, ((1 - δ) ^ T.card * biasedFourierCoeff p f T) *
        biasedChi p T x := funext (biasedNoiseOp_eq_sum_fourier hp0 hp1 δ f)
  rw [h1, biasedFourierCoeff_sum]
  simp_rw [biasedFourierCoeff_const_mul, biasedFourierCoeff_biasedChi hp0 hp1]
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hTS; simp [hTS]
  · intro h; exact (h (mem_univ S)).elim

/-- **Claim 2.8** (`Prelims.tex:314-319`):
`⟨f, T_{1-δ}^{(p)} f⟩ = E_p[f] - (1/2) NS_{1-δ}^{(p)}[f]`. -/
theorem biasedInner_biasedNoiseOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p δ : ℝ) (f : (ι → Bool) → Bool) :
    biasedInner p (boolReal f) (biasedNoiseOp p δ (boolReal f)) =
      bernoulliAverage p (boolReal f) - (1 / 2 : ℝ) * biasedNoiseSensitivity p δ f := by
  have hEx : bernoulliAverage p (boolReal f) =
      ∑ x : ι → Bool, bernoulliWeight p x * ∑ y : ι → Bool, noisyWeight p δ x y * boolReal f x := by
    simp only [bernoulliAverage]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, sum_noisyWeight_right, one_mul]
  have hEy : bernoulliAverage p (boolReal f) =
      ∑ x : ι → Bool, bernoulliWeight p x * ∑ y : ι → Bool, noisyWeight p δ x y * boolReal f y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [bernoulliAverage]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ∑ x : ι → Bool, bernoulliWeight p x * (noisyWeight p δ x y * boolReal f y) =
        (∑ x : ι → Bool, bernoulliWeight p x * noisyWeight p δ x y) * boolReal f y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [this, sum_bernoulliWeight_mul_noisyWeight]
  have hpt (a b : Bool) :
      bitVal ℝ a * bitVal ℝ b =
        (1 / 2 : ℝ) * (bitVal ℝ a + bitVal ℝ b - if a ≠ b then 1 else 0) := by
    cases a <;> cases b <;> norm_num [bitVal]
  have hL : biasedInner p (boolReal f) (biasedNoiseOp p δ (boolReal f)) =
      ∑ x : ι → Bool, bernoulliWeight p x *
        ∑ y : ι → Bool, noisyWeight p δ x y * (boolReal f x * boolReal f y) := by
    simp only [biasedInner, bernoulliAverage, biasedNoiseOp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hL]
  have hstep : ∑ x : ι → Bool, bernoulliWeight p x *
        ∑ y : ι → Bool, noisyWeight p δ x y * (boolReal f x * boolReal f y) =
      (1 / 2 : ℝ) * ((∑ x : ι → Bool, bernoulliWeight p x *
          ∑ y : ι → Bool, noisyWeight p δ x y * boolReal f x) +
        (∑ x : ι → Bool, bernoulliWeight p x *
          ∑ y : ι → Bool, noisyWeight p δ x y * boolReal f y) -
        biasedNoiseSensitivity p δ f) := by
    simp only [biasedNoiseSensitivity, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    have hxy := hpt (f x) (f y)
    simp only [boolReal]
    linear_combination bernoulliWeight p x * noisyWeight p δ x y * hxy
  rw [hstep, ← hEx, ← hEy]
  ring

/-- Spectral formula for `p`-biased noise sensitivity:
`NS_{1-δ}^{(p)}[f] = 2 ∑_S (1 - (1 - δ)^{|S|}) f̂^{(p)}(S)²`. -/
theorem biasedNoiseSensitivity_eq_two_mul_sum_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (δ : ℝ) (f : (ι → Bool) → Bool) :
    biasedNoiseSensitivity p δ f =
      2 * ∑ S : Finset ι, (1 - (1 - δ) ^ S.card) * biasedFourierCoeff p (boolReal f) S ^ 2 := by
  have h1 := biasedInner_biasedNoiseOp_eq p δ f
  have h2 : biasedInner p (boolReal f) (biasedNoiseOp p δ (boolReal f)) =
      ∑ S : Finset ι, (1 - δ) ^ S.card * biasedFourierCoeff p (boolReal f) S ^ 2 := by
    rw [biased_plancherel hp0 hp1]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [biasedFourierCoeff_biasedNoiseOp hp0 hp1]
    ring
  have h3 : bernoulliAverage p (boolReal f) =
      ∑ S : Finset ι, biasedFourierCoeff p (boolReal f) S ^ 2 := by
    rw [← biased_parseval hp0 hp1]
    congr 1; funext x; exact (boolReal_sq f x).symm
  rw [h2, h3] at h1
  have hsub : ∑ S : Finset ι, (1 - (1 - δ) ^ S.card) * biasedFourierCoeff p (boolReal f) S ^ 2 =
      (∑ S : Finset ι, biasedFourierCoeff p (boolReal f) S ^ 2) -
        ∑ S : Finset ι, (1 - δ) ^ S.card * biasedFourierCoeff p (boolReal f) S ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  linarith

/-- Monotonicity of `p`-biased noise sensitivity in `δ ∈ [0, 1]`. -/
theorem biasedNoiseSensitivity_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂)
    (hδ2 : δ₂ ≤ 1) (f : (ι → Bool) → Bool) :
    biasedNoiseSensitivity p δ₁ f ≤ biasedNoiseSensitivity p δ₂ f := by
  rw [biasedNoiseSensitivity_eq_two_mul_sum_fourier hp0 hp1 δ₁,
    biasedNoiseSensitivity_eq_two_mul_sum_fourier hp0 hp1 δ₂]
  gcongr with S

theorem biasedNoiseSensitivity_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (f : (ι → Bool) → Bool) : 0 ≤ biasedNoiseSensitivity p δ f := by
  refine Finset.sum_nonneg fun x _ => mul_nonneg (bernoulliWeight_nonneg hp0 hp1 x) ?_
  refine Finset.sum_nonneg fun y _ => mul_nonneg (noisyWeight_nonneg hp0 hp1 hδ0 hδ1 x y) ?_
  split_ifs <;> norm_num

theorem biasedNoiseSensitivity_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (f : (ι → Bool) → Bool) : biasedNoiseSensitivity p δ f ≤ 1 := by
  calc biasedNoiseSensitivity p δ f
      ≤ ∑ x : ι → Bool, bernoulliWeight p x * ∑ y : ι → Bool, noisyWeight p δ x y := by
        refine Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
            (bernoulliWeight_nonneg hp0 hp1 x)
        have hnn := noisyWeight_nonneg hp0 hp1 hδ0 hδ1 x y
        split_ifs <;> linarith
    _ = ∑ x : ι → Bool, bernoulliWeight p x := by
        refine Finset.sum_congr rfl fun x _ => by rw [sum_noisyWeight_right, mul_one]
    _ = 1 := by simpa [prodWeight_const] using sum_prodWeight (ι := ι) (fun _ => p)

/-! ### Polynomial Threshold, Ordered, and Unate PCSPs -/

/-- Equivalence between `Cslib.BitString.IsPTF k f` and strict positivity of a degree-`≤ k`
multilinear polynomial on `{0, 1}^ι`. -/
theorem isPTF_iff_exists_multilinear_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {f : (ι → Bool) → Bool} :
    IsPTF k f ↔
      ∃ c : Finset ι → ℝ, (∀ S : Finset ι, k < S.card → c S = 0) ∧
        ∀ x : ι → Bool, f x = true ↔ 0 < ∑ S : Finset ι, c S * ∏ i ∈ S, bitVal ℝ (x i) := by
  constructor
  · intro hf
    obtain ⟨p, hpdeg, hp⟩ := isPTF_iff.1 hf
    let q : (ι → Bool) → ℝ := fun x => -p x
    have hq_exp (x : ι → Bool) :
        q x = ∑ T : Finset ι,
          (∑ S : Finset ι, if T ⊆ S then fourierCoeff q S * (-2 : ℝ) ^ T.card else 0) *
            ∏ i ∈ T, bitVal ℝ (x i) := by
      have hchi (S : Finset ι) :
          chi ℝ S x = ∑ T ∈ S.powerset, (-2 : ℝ) ^ T.card * ∏ i ∈ T, bitVal ℝ (x i) := by
        rw [chi_eq_prod_signVal]
        have hbit (i : ι) : signVal (x i) = (-2 : ℝ) * bitVal ℝ (x i) + 1 := by
          cases x i <;> norm_num [signVal, bitVal]
        simp_rw [hbit]
        rw [Finset.prod_add]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
      conv_lhs => rw [← sum_fourierCoeff_mul_chi q x]
      simp_rw [hchi, Finset.mul_sum]
      calc ∑ S : Finset ι, ∑ T ∈ S.powerset,
              fourierCoeff q S * ((-2 : ℝ) ^ T.card * ∏ i ∈ T, bitVal ℝ (x i))
          = ∑ S : Finset ι, ∑ T : Finset ι,
              if T ⊆ S then fourierCoeff q S * (-2 : ℝ) ^ T.card * ∏ i ∈ T, bitVal ℝ (x i)
              else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun T _ => by ring
            ext T; simp
        _ = ∑ T : Finset ι, ∑ S : Finset ι,
              if T ⊆ S then fourierCoeff q S * (-2 : ℝ) ^ T.card * ∏ i ∈ T, bitVal ℝ (x i)
              else 0 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    refine ⟨fun T => ∑ S : Finset ι, if T ⊆ S then fourierCoeff q S * (-2 : ℝ) ^ T.card else 0,
      fun T hT => ?_, fun x => ?_⟩
    · refine Finset.sum_eq_zero fun S _ => ?_
      split_ifs with hTS
      · have hS : k < S.card := lt_of_lt_of_le hT (Finset.card_le_card hTS)
        have hfq : fourierCoeff q S = 0 := by
          simpa [q, fourierCoeff, neg_mul, expect_neg_distrib] using hpdeg S hS
        simp [hfq]
      · rfl
    · rw [← hq_exp x]
      have hpx := hp x
      cases hfx : f x
      · simp only [hfx, signVal_false, one_mul] at hpx
        simp [q, not_lt.2 (neg_nonpos.2 hpx.le)]
      · simp only [hfx, signVal_true, neg_one_mul, Left.neg_pos_iff] at hpx
        simp [q, hpx]
  · rintro ⟨c, hcdeg, hc⟩
    let Q : (ι → Bool) → ℝ := fun x => ∑ S : Finset ι, c S * ∏ i ∈ S, bitVal ℝ (x i)
    let posVals : Finset ℝ := (univ.filter fun x => 0 < Q x).image Q
    let ε : ℝ := if h : posVals.Nonempty then posVals.min' h / 2 else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with h
      · have hmem := Finset.min'_mem posVals h
        rcases Finset.mem_image.1 hmem with ⟨x, hx, hQx⟩
        have hxpos : 0 < Q x := (Finset.mem_filter.1 hx).2
        linarith
      · norm_num
    have hε_lt : ∀ x, 0 < Q x → ε < Q x := by
      intro x hx
      have hmem : Q x ∈ posVals :=
        Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨mem_univ x, hx⟩, rfl⟩
      have hne : posVals.Nonempty := ⟨Q x, hmem⟩
      have hmin : posVals.min' hne ≤ Q x := Finset.min'_le posVals (Q x) hmem
      dsimp only [ε]
      rw [dite_eq_left hne]
      linarith
    let p : (ι → Bool) → ℝ := fun x => ε - Q x
    have hp_mem : p ∈ lowDegree ℝ ι k := by
      have hconst : (fun _ : ι → Bool => ε) ∈ lowDegree ℝ ι k :=
        const_mem_lowDegree k ε
      have hQ : Q ∈ lowDegree ℝ ι k := by
        have hQeq : Q = ∑ S : Finset ι, c S • monomial ℝ S := by
          funext x
          simp only [Q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial_apply]
          refine Finset.sum_congr rfl fun S _ => ?_
          congr 1
          by_cases h : ∀ i ∈ S, x i = true
          · rw [ite_eq_left h]
            exact Finset.prod_eq_one fun i hi => by simp [h i hi]
          · rw [ite_eq_right h]
            push Not at h
            rcases h with ⟨i, hi, hxi⟩
            refine Finset.prod_eq_zero hi ?_
            cases h' : x i <;> simp_all [bitVal]
        rw [hQeq]
        refine Submodule.sum_mem _ fun S _ => ?_
        by_cases hS : S.card ≤ k
        · exact Submodule.smul_mem _ (c S) (monomial_mem_lowDegree hS)
        · rw [hcdeg S (not_le.1 hS), zero_smul]
          exact Submodule.zero_mem _
      exact Submodule.sub_mem _ hconst hQ
    refine isPTF_iff.2 ⟨p, fun S hS => fourierCoeff_eq_zero_of_mem_lowDegree hp_mem hS,
      fun x => ?_⟩
    cases hfx : f x
    · have hQle : Q x ≤ 0 := by
        by_contra hlt
        have ht : f x = true := (hc x).2 (not_le.1 hlt)
        rw [hfx] at ht
        exact Bool.false_ne_true ht
      simp only [signVal_false, one_mul, p]
      linarith
    · have hQpos : 0 < Q x := (hc x).1 hfx
      have hlt := hε_lt x hQpos
      simp only [signVal_true, neg_one_mul, p]
      linarith

/-- A minion of increasing (monotone) Boolean functions. -/
@[expose] def IsOrderedMinion (M : Minion Bool Bool) : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool), M.mem hn f → Monotone f

/-- A minion of unate Boolean functions. -/
@[expose] def IsUnateMinion (M : Minion Bool Bool) : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool), M.mem hn f → IsUnate f

/-- A minion of degree-`≤ k` polynomial threshold functions. -/
@[expose] def IsPTFMinion (k : ℕ) (M : Minion Bool Bool) : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → Bool), M.mem hn f → IsPTF k f

/-- A Boolean PCSP template `(𝒜, ℬ)` is Ordered if all its polymorphisms are increasing. -/
@[expose] def IsOrderedPCSP {sig : List ℕ} (𝒜 ℬ : RelStruct Bool sig) : Prop :=
  IsOrderedMinion (Pol 𝒜 ℬ)

/-- A Boolean PCSP template `(𝒜, ℬ)` is Unate if all its polymorphisms are unate. -/
@[expose] def IsUnatePCSP {sig : List ℕ} (𝒜 ℬ : RelStruct Bool sig) : Prop :=
  IsUnateMinion (Pol 𝒜 ℬ)

/-- A Boolean PCSP template `(𝒜, ℬ)` is a Polynomial Threshold PCSP if `Pol(𝒜, ℬ) ⊆ PTF_k`
for some `k ≥ 1`. -/
@[expose] def IsPTFPCSP {sig : List ℕ} (𝒜 ℬ : RelStruct Bool sig) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ IsPTFMinion k (Pol 𝒜 ℬ)

/-- A Boolean PCSP template `(𝒜, ℬ)` is a Linear Threshold PCSP if `Pol(𝒜, ℬ) ⊆ PTF_1`. -/
@[expose] def IsLTFPCSP {sig : List ℕ} (𝒜 ℬ : RelStruct Bool sig) : Prop :=
  IsPTFMinion 1 (Pol 𝒜 ℬ)

end Papers.arxiv_2604_22742
