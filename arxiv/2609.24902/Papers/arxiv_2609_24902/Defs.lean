module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiting Jiang, "Finite Spectra of
   Syllogistic Logic with Cardinality Comparisons", arXiv:2609.24902,
   https://arxiv.org/abs/2609.24902v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Semantics

import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Definitions, Semantics, and Basic Spectra for $S^\dagger(\mathrm{card})$

This module sets up the syntax, semantics, and finite spectra of the syllogistic logic with
cardinality comparisons $S^\dagger(\mathrm{card})$, together with first-order finite spectra and the
tail / even-tail spectrum families $T_k$ and $E_k$.

## Main declarations

- `Papers.arxiv_2609_24902.folFiniteSpectrum`: finite spectrum of a first-order sentence.
- `Papers.arxiv_2609_24902.tailSpectrum`, `Papers.arxiv_2609_24902.evenTailSpectrum`: the
  spectrum families $T_k$ and $E_k$ for $k \in \mathbb{N}^+$.
- `Papers.arxiv_2609_24902.Noun`, `Papers.arxiv_2609_24902.Sentence`,
  `Papers.arxiv_2609_24902.Theory`: syntax of $S^\dagger(\mathrm{card})$.
- `Papers.arxiv_2609_24902.Interpretation`, `Papers.arxiv_2609_24902.Sentence.Satisfies`,
  `Papers.arxiv_2609_24902.Sentence.semNeg`: models, satisfaction, and semantic negation.
- `Papers.arxiv_2609_24902.spectrum`, `Papers.arxiv_2609_24902.IsSpectrum`: theory spectra
  and basic examples ($\varnothing$, $E_2$, $T_k$, $E_k$).

## Source correspondence

Formalizes `Jiang_Finite_Spectra.tex` (`arXiv:2609.24902v1`): Definitions 1.1 and 1.2, Section 2
(Definitions 2.2, 2.4, 2.5, 2.7, 2.8, 2.9; Remark 2.3 `\label{bar_involution}`; Lemma 2.6
`\label{sem_neg}`), and Section 3.1 (Definitions 3.1 and 3.2; Lemma 3.3 `\label{card_essence}`;
Corollary 3.4; Example 3.5).
-/

public section

namespace Papers.arxiv_2609_24902

open FirstOrder Language

/-! ### First-Order Spectra and Spectrum Families -/

/-- The finite spectrum of a first-order sentence $\phi$ is the set of positive integers $n$ for
which $\phi$ has a model of cardinality $n$. -/
def folFiniteSpectrum {L : FirstOrder.Language} (φ : L.Sentence) : Set ℕ+ :=
  {n : ℕ+ | ∃ (M : Type) (_ : L.Structure M) (_ : Finite M), Nat.card M = n ∧ M ⊨ φ}

/-- Definitional equation for `folFiniteSpectrum`. -/
theorem folFiniteSpectrum_def {L : FirstOrder.Language} (φ : L.Sentence) :
    folFiniteSpectrum φ =
      {n : ℕ+ | ∃ (M : Type) (_ : L.Structure M) (_ : Finite M), Nat.card M = n ∧ M ⊨ φ} := by
  ext n
  exact Iff.rfl

/-- Membership characterization for `folFiniteSpectrum`. -/
theorem mem_folFiniteSpectrum {L : FirstOrder.Language} (φ : L.Sentence) (n : ℕ+) :
    n ∈ folFiniteSpectrum φ ↔
      ∃ (M : Type) (_ : L.Structure M) (_ : Finite M), Nat.card M = n ∧ M ⊨ φ :=
  Iff.rfl

@[instance_reducible]
private def transferStructure {L : FirstOrder.Language} {M N : Type*}
    [L.Structure M] (e : N ≃ M) : L.Structure N where
  funMap f x := e.symm (Structure.funMap f (e ∘ x))
  RelMap r x := Structure.RelMap r (e ∘ x)

private def structureEquivOfEquiv {L : FirstOrder.Language} {M N : Type*}
    [L.Structure M] (e : N ≃ M) :
    let _ : L.Structure N := transferStructure e
    N ≃[L] M :=
  let _ : L.Structure N := transferStructure e
  { toEquiv := e
    map_fun' := fun f x => by
      change e (e.symm (Structure.funMap f (e ∘ x))) = Structure.funMap f (e ∘ x)
      exact e.apply_symm_apply _
    map_rel' := fun _ _ => Iff.rfl }

/-- Membership in `folFiniteSpectrum φ` is independent of the universe carrying the model. -/
theorem mem_folFiniteSpectrum_iff_exists_type.{u, v, w} {L : FirstOrder.Language.{u, v}}
    (φ : L.Sentence) (n : ℕ+) :
    n ∈ folFiniteSpectrum φ ↔
      ∃ (M : Type w) (_ : L.Structure M) (_ : Finite M), Nat.card M = n ∧ M ⊨ φ := by
  constructor
  · rintro ⟨M, instS, instF, hcard, hsat⟩
    let e : ULift.{w} M ≃ M := Equiv.ulift
    let _ : L.Structure (ULift.{w} M) := transferStructure e
    refine ⟨ULift.{w} M, inferInstance, inferInstance, ?_, ?_⟩
    · rw [Nat.card_congr e, hcard]
    · exact ((structureEquivOfEquiv e).toElementaryEmbedding.map_sentence φ).mpr hsat
  · rintro ⟨M, instS, instF, hcard, hsat⟩
    have hcard_fin : Nat.card (Fin n) = Nat.card M := by simp [hcard]
    obtain ⟨e⟩ := Finite.card_eq.mp hcard_fin
    let _ : L.Structure (Fin n) := transferStructure e
    refine ⟨Fin n, inferInstance, inferInstance, by simp, ?_⟩
    exact ((structureEquivOfEquiv e).toElementaryEmbedding.map_sentence φ).mpr hsat

/-- A positive integer $n$ lies in `folFiniteSpectrum φ` iff `Fin n` admits a model of `φ`. -/
theorem mem_folFiniteSpectrum_iff_fin {L : FirstOrder.Language} (φ : L.Sentence) (n : ℕ+) :
    n ∈ folFiniteSpectrum φ ↔ ∃ (_ : L.Structure (Fin n)), (Fin n) ⊨ φ := by
  constructor
  · rintro ⟨M, _, _, hcard, hsat⟩
    have hcard_fin : Nat.card (Fin n) = Nat.card M := by simp [hcard]
    obtain ⟨e⟩ := Finite.card_eq.mp hcard_fin
    let _ : L.Structure (Fin n) := transferStructure e
    exact ⟨inferInstance, ((structureEquivOfEquiv e).toElementaryEmbedding.map_sentence φ).mpr hsat⟩
  · rintro ⟨instS, hsat⟩
    exact ⟨Fin n, instS, inferInstance, by simp, hsat⟩

/-- The eventual tail $T_k = \{n \in \mathbb{N}^+ \mid n \ge k\}$. -/
def tailSpectrum (k : ℕ+) : Set ℕ+ :=
  {n : ℕ+ | k ≤ n}

/-- Definitional equation for `tailSpectrum`. -/
theorem tailSpectrum_def (k : ℕ+) : tailSpectrum k = {n : ℕ+ | k ≤ n} := by
  ext n
  exact Iff.rfl

/-- The eventual even tail $E_k = \{n \in \mathbb{N}^+ \mid n \ge k \land \mathrm{Even}\ n\}$. -/
def evenTailSpectrum (k : ℕ+) : Set ℕ+ :=
  {n : ℕ+ | k ≤ n ∧ Even (n : ℕ)}

/-- Definitional equation for `evenTailSpectrum`. -/
theorem evenTailSpectrum_def (k : ℕ+) :
    evenTailSpectrum k = {n : ℕ+ | k ≤ n ∧ Even (n : ℕ)} := by
  ext n
  exact Iff.rfl

@[simp]
theorem mem_tailSpectrum {k n : ℕ+} : n ∈ tailSpectrum k ↔ k ≤ n :=
  Iff.rfl

@[simp]
theorem mem_evenTailSpectrum {k n : ℕ+} :
    n ∈ evenTailSpectrum k ↔ k ≤ n ∧ Even (n : ℕ) :=
  Iff.rfl

/-- Every eventual even tail is contained in the corresponding eventual tail. -/
theorem evenTailSpectrum_subset_tailSpectrum (k : ℕ+) :
    evenTailSpectrum k ⊆ tailSpectrum k :=
  fun _ hn => hn.1

/-- For odd $k \in \mathbb{N}^+$, $E_k = E_{k + 1}$. -/
theorem evenTailSpectrum_odd_eq {k : ℕ+} (hk : Odd (k : ℕ)) :
    evenTailSpectrum k = evenTailSpectrum (k + 1) := by
  ext n
  simp only [mem_evenTailSpectrum]
  constructor
  · rintro ⟨hkn, hn⟩
    refine ⟨?_, hn⟩
    have hne : (n : ℕ) ≠ (k : ℕ) := fun heq =>
      Nat.not_even_iff_odd.mpr hk (heq ▸ hn)
    have hkn' : (k : ℕ) ≤ (n : ℕ) := (PNat.coe_le_coe k n).mpr hkn
    rw [← PNat.coe_le_coe, PNat.add_coe, PNat.val_ofNat]
    omega
  · rintro ⟨hk1n, hn⟩
    refine ⟨?_, hn⟩
    have hk1n' : (k + 1 : ℕ+) ≤ n := hk1n
    rw [← PNat.coe_le_coe] at hk1n' ⊢
    rw [PNat.add_coe, PNat.val_ofNat] at hk1n'
    omega

/-- `T_1` is all of `ℕ+`. -/
@[simp]
theorem tailSpectrum_one : tailSpectrum 1 = Set.univ := by
  ext n
  simp

/-- The intersection of two eventual tails is the tail at their maximum. -/
theorem tailSpectrum_inter (a b : ℕ+) :
    tailSpectrum a ∩ tailSpectrum b = tailSpectrum (max a b) := by
  ext n
  simp [max_le_iff]

/-- Intersecting $E_2$ with $T_k$ yields $E_k$. -/
theorem evenTailSpectrum_two_inter_tailSpectrum (k : ℕ+) :
    evenTailSpectrum 2 ∩ tailSpectrum k = evenTailSpectrum k := by
  ext n
  simp only [Set.mem_inter_iff, mem_evenTailSpectrum, mem_tailSpectrum]
  constructor
  · rintro ⟨⟨_, hn⟩, hkn⟩
    exact ⟨hkn, hn⟩
  · rintro ⟨hkn, hn⟩
    refine ⟨⟨?_, hn⟩, hkn⟩
    obtain ⟨m, hm⟩ := hn
    have hpos : 0 < (n : ℕ) := n.pos
    rw [← PNat.coe_le_coe, PNat.val_ofNat]
    omega

/-- `tailSpectrum k` is nonempty (witnessed by `k`). -/
theorem tailSpectrum_nonempty (k : ℕ+) : (tailSpectrum k).Nonempty :=
  ⟨k, mem_tailSpectrum.mpr le_rfl⟩

/-- `evenTailSpectrum k` is nonempty (witnessed by `2 * k`). -/
theorem evenTailSpectrum_nonempty (k : ℕ+) : (evenTailSpectrum k).Nonempty := by
  refine ⟨2 * k, ?_, ⟨(k : ℕ), ?_⟩⟩
  · rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.val_ofNat]
    omega
  · rw [PNat.mul_coe, PNat.val_ofNat, two_mul]

/-! ### Syntax and Semantics of $S^\dagger(\mathrm{card})$ -/

/-- Nouns of $S^\dagger(\mathrm{card})$ over a type `V` of raw variables: either raw variables
$p \in P_0$ or complemented variables $\bar{p} \in \overline{P_0}$. -/
inductive Noun (V : Type*) where
  | raw (v : V) : Noun V
  | compl (v : V) : Noun V
  deriving DecidableEq

/-- Bar involution on nouns, extending $\bar{p}$ to all nouns via $\bar{\bar{p}} = p$. -/
@[expose] def Noun.bar {V : Type*} : Noun V → Noun V
  | .raw v => .compl v
  | .compl v => .raw v

@[simp]
theorem Noun.bar_raw {V : Type*} (v : V) : (Noun.raw v).bar = Noun.compl v :=
  rfl

@[simp]
theorem Noun.bar_compl {V : Type*} (v : V) : (Noun.compl v).bar = Noun.raw v :=
  rfl

/-- Complementing a noun twice returns the original noun (Remark 2.3). -/
@[simp]
theorem Noun.bar_bar {V : Type*} (x : Noun V) : x.bar.bar = x := by
  cases x <;> rfl

/-- `Noun.bar` is injective. -/
theorem Noun.bar_injective {V : Type*} : Function.Injective (Noun.bar : Noun V → Noun V) :=
  fun x y h => by simpa using congrArg Noun.bar h

/-- `Noun.bar` is surjective. -/
theorem Noun.bar_surjective {V : Type*} : Function.Surjective (Noun.bar : Noun V → Noun V) :=
  fun x => ⟨x.bar, x.bar_bar⟩

/-- Sentences of $S^\dagger(\mathrm{card})$ over raw variables `V`. -/
inductive Sentence (V : Type*) where
  | all (x y : Noun V) : Sentence V
  | some (x y : Noun V) : Sentence V
  | cardGe (x y : Noun V) : Sentence V
  | cardGt (x y : Noun V) : Sentence V
  deriving DecidableEq

/-- A theory in $S^\dagger(\mathrm{card})$ is an arbitrary set of sentences. -/
abbrev Theory (V : Type*) := Set (Sentence V)

/-- A model interpretation $\mathfrak{M} = \langle M, I \rangle$ over raw variables `V` on a
finite universe `M`, satisfying $I(\bar{v}) = M \setminus I(v)$ for all raw variables $v \in V$. -/
@[ext]
structure Interpretation (V : Type*) (M : Type*) where
  /-- Assignment of subsets of `M` to nouns. -/
  toFun : Noun V → Set M
  /-- The underlying universe `M` is finite. -/
  finite : Finite M := by infer_instance
  /-- Raw variables and their complements denote complementary subsets of `M`. -/
  compl_raw : ∀ v : V, toFun (.compl v) = (toFun (.raw v))ᶜ

instance {V M : Type*} : CoeFun (Interpretation V M) (fun _ => Noun V → Set M) where
  coe := Interpretation.toFun

/-- Build an interpretation on a finite universe directly from an assignment on raw variables. -/
@[expose] def Interpretation.ofRaw {V M : Type*} [Finite M] (f : V → Set M) :
    Interpretation V M where
  toFun
    | .raw v => f v
    | .compl v => (f v)ᶜ
  finite := ‹_›
  compl_raw _ := rfl

@[simp]
theorem Interpretation.ofRaw_raw {V M : Type*} [Finite M] (f : V → Set M) (v : V) :
    Interpretation.ofRaw f (.raw v) = f v :=
  rfl

@[simp]
theorem Interpretation.ofRaw_compl {V M : Type*} [Finite M] (f : V → Set M) (v : V) :
    Interpretation.ofRaw f (.compl v) = (f v)ᶜ :=
  rfl

@[simp]
theorem Interpretation.apply_compl_raw {V M : Type*} (I : Interpretation V M) (v : V) :
    I (.compl v) = (I (.raw v))ᶜ :=
  I.compl_raw v

/-- For every noun $x$, $I(\bar{x}) = M \setminus I(x)$ (Remark 2.3). -/
@[simp]
theorem Interpretation.apply_bar {V M : Type*} (I : Interpretation V M) (x : Noun V) :
    I x.bar = (I x)ᶜ := by
  cases x with
  | raw v => exact I.compl_raw v
  | compl v => simp [I.compl_raw v]

/-- In a finite model `I`, the cardinalities of `I x.bar` and `I x` sum to `Nat.card M`. -/
theorem Interpretation.ncard_bar_add_ncard {V M : Type*} (I : Interpretation V M) (x : Noun V) :
    (I x.bar).ncard + (I x).ncard = Nat.card M := by
  have _ := I.finite
  rw [I.apply_bar]
  exact Set.ncard_compl_add_ncard (I x)

/-- Satisfaction of an $S^\dagger(\mathrm{card})$-sentence in a finite model `(M, I)`. -/
def Sentence.Satisfies {V M : Type*} (I : Interpretation V M) : Sentence V → Prop
  | .all x y => I x ⊆ I y
  | .some x y => (I x ∩ I y).Nonempty
  | .cardGe x y => (I y).ncard ≤ (I x).ncard
  | .cardGt x y => (I y).ncard < (I x).ncard

@[simp]
theorem Sentence.satisfies_all {V M : Type*} (I : Interpretation V M) (x y : Noun V) :
    (Sentence.all x y).Satisfies I ↔ I x ⊆ I y :=
  Iff.rfl

@[simp]
theorem Sentence.satisfies_some {V M : Type*} (I : Interpretation V M) (x y : Noun V) :
    (Sentence.some x y).Satisfies I ↔ (I x ∩ I y).Nonempty :=
  Iff.rfl

@[simp]
theorem Sentence.satisfies_cardGe {V M : Type*} (I : Interpretation V M) (x y : Noun V) :
    (Sentence.cardGe x y).Satisfies I ↔ (I y).ncard ≤ (I x).ncard :=
  Iff.rfl

@[simp]
theorem Sentence.satisfies_cardGt {V M : Type*} (I : Interpretation V M) (x y : Noun V) :
    (Sentence.cardGt x y).Satisfies I ↔ (I y).ncard < (I x).ncard :=
  Iff.rfl

/-- Semantic negation of a sentence in $S^\dagger(\mathrm{card})$ (Definition 2.5). -/
@[expose] def Sentence.semNeg {V : Type*} : Sentence V → Sentence V
  | .all x y => .some x y.bar
  | .some x y => .all x y.bar
  | .cardGe x y => .cardGt y x
  | .cardGt x y => .cardGe y x

@[simp]
theorem Sentence.semNeg_all {V : Type*} (x y : Noun V) :
    (Sentence.all x y).semNeg = Sentence.some x y.bar :=
  rfl

@[simp]
theorem Sentence.semNeg_some {V : Type*} (x y : Noun V) :
    (Sentence.some x y).semNeg = Sentence.all x y.bar :=
  rfl

@[simp]
theorem Sentence.semNeg_cardGe {V : Type*} (x y : Noun V) :
    (Sentence.cardGe x y).semNeg = Sentence.cardGt y x :=
  rfl

@[simp]
theorem Sentence.semNeg_cardGt {V : Type*} (x y : Noun V) :
    (Sentence.cardGt x y).semNeg = Sentence.cardGe y x :=
  rfl

/-- Semantic negation is an involution: $\bar{\bar{\phi}} = \phi$ (Lemma 2.6). -/
@[simp]
theorem Sentence.semNeg_semNeg {V : Type*} (φ : Sentence V) : φ.semNeg.semNeg = φ := by
  cases φ <;> simp

/-- Satisfaction of semantic negation characterizes nonsatisfaction:
$\mathfrak{M} \models \bar{\phi} \iff \mathfrak{M} \not\models \phi$ (Lemma 2.6). -/
theorem Sentence.satisfies_semNeg_iff {V M : Type*} (I : Interpretation V M) (φ : Sentence V) :
    φ.semNeg.Satisfies I ↔ ¬ φ.Satisfies I := by
  cases φ with
  | all x y =>
    simp only [semNeg_all, satisfies_some, satisfies_all, Interpretation.apply_bar,
      Set.nonempty_def, Set.mem_inter_iff, Set.mem_compl_iff, Set.subset_def, not_forall,
      exists_prop]
  | some x y =>
    simp only [semNeg_some, satisfies_all, satisfies_some, Interpretation.apply_bar,
      Set.subset_def, Set.mem_compl_iff, Set.nonempty_def, Set.mem_inter_iff, not_exists, not_and]
  | cardGe x y =>
    simp only [semNeg_cardGe, satisfies_cardGt, satisfies_cardGe, not_le]
  | cardGt x y =>
    simp only [semNeg_cardGt, satisfies_cardGe, satisfies_cardGt, not_lt]

/-- A model `(M, I)` satisfies a theory $\Gamma$ if it satisfies every sentence in $\Gamma$. -/
def Theory.Satisfies {V M : Type*} (I : Interpretation V M) (Γ : Theory V) : Prop :=
  ∀ φ ∈ Γ, φ.Satisfies I

@[simp]
theorem Theory.satisfies_iff {V M : Type*} (I : Interpretation V M) (Γ : Theory V) :
    Γ.Satisfies I ↔ ∀ φ ∈ Γ, φ.Satisfies I :=
  Iff.rfl

/-- Semantic consequence $\Gamma \models \phi$ over all finite models. -/
def Theory.Entails {V : Type*} (Γ : Theory V) (φ : Sentence V) : Prop :=
  ∀ (M : Type) (I : Interpretation V M), Γ.Satisfies I → φ.Satisfies I

/-- Characterization of `Theory.Entails`. -/
theorem Theory.entails_iff {V : Type*} {Γ : Theory V} {φ : Sentence V} :
    Γ.Entails φ ↔ ∀ (M : Type) (I : Interpretation V M), Γ.Satisfies I → φ.Satisfies I :=
  Iff.rfl

/-- Single-sentence semantic consequence $\psi \models \phi$. -/
def Sentence.Entails {V : Type*} (ψ φ : Sentence V) : Prop :=
  Theory.Entails {ψ} φ

/-- Definitional relation between `Sentence.Entails` and `Theory.Entails`. -/
theorem Sentence.entails_def {V : Type*} (ψ φ : Sentence V) :
    ψ.Entails φ ↔ Theory.Entails {ψ} φ :=
  Iff.rfl

/-- Characterization of `Sentence.Entails`. -/
theorem Sentence.entails_iff {V : Type*} {ψ φ : Sentence V} :
    ψ.Entails φ ↔ ∀ (M : Type) (I : Interpretation V M), ψ.Satisfies I → φ.Satisfies I := by
  simp [entails_def, Theory.entails_iff]

/-- A theory $\Gamma$ is satisfiable on a set `M` if some finite-universe interpretation on `M`
satisfies all sentences of $\Gamma$. -/
def Theory.SatisfiableOn (M : Type*) {V : Type*} (Γ : Theory V) : Prop :=
  ∃ I : Interpretation V M, Γ.Satisfies I

/-- Characterization of `Theory.SatisfiableOn`. -/
theorem Theory.satisfiableOn_iff {M V : Type*} {Γ : Theory V} :
    Γ.SatisfiableOn M ↔ ∃ I : Interpretation V M, Γ.Satisfies I :=
  Iff.rfl

/-- A theory $\Gamma$ is satisfiable if there exists a finite model satisfying it. -/
def Theory.Satisfiable {V : Type*} (Γ : Theory V) : Prop :=
  ∃ M : Type, Γ.SatisfiableOn M

/-- Characterization of `Theory.Satisfiable`. -/
theorem Theory.satisfiable_iff {V : Type*} {Γ : Theory V} :
    Γ.Satisfiable ↔ ∃ M : Type, Γ.SatisfiableOn M :=
  Iff.rfl

/-! ### Theory Spectra, Cardinality Invariance, and Canonical Examples -/

/-- The spectrum of an $S^\dagger(\mathrm{card})$-theory $\Gamma$ is the set of positive integers
$n$ for which $\Gamma$ has a model of cardinality $n$. -/
def spectrum {V : Type*} (Γ : Theory V) : Set ℕ+ :=
  {n : ℕ+ | ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M}

/-- Definitional equation for `spectrum`. -/
theorem spectrum_def {V : Type*} (Γ : Theory V) :
    spectrum Γ = {n : ℕ+ | ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M} := by
  ext n
  exact Iff.rfl

/-- Membership characterization for `spectrum`. -/
theorem mem_spectrum_iff {V : Type*} {Γ : Theory V} {n : ℕ+} :
    n ∈ spectrum Γ ↔ ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M :=
  Iff.rfl

/-- A subset $U \subseteq \mathbb{N}^+$ is an $S^\dagger(\mathrm{card})$-spectrum if it equals
$Spec(\Gamma)$ for some $S^\dagger(\mathrm{card})$-theory $\Gamma$ (over raw variables `ℕ`). -/
def IsSpectrum (U : Set ℕ+) : Prop :=
  ∃ Γ : Theory ℕ, spectrum Γ = U

/-- Characterization of `IsSpectrum` as an existential over theories on `ℕ`. -/
theorem isSpectrum_iff_exists {U : Set ℕ+} :
    IsSpectrum U ↔ ∃ Γ : Theory ℕ, spectrum Γ = U :=
  Iff.rfl

/-- Pull back an interpretation along a function `f : M → M₁` onto a finite universe `M`. -/
@[expose] def Interpretation.comap {V M M₁ : Type*} [Finite M] (f : M → M₁)
    (I₁ : Interpretation V M₁) : Interpretation V M where
  toFun x := f ⁻¹' (I₁ x)
  finite := ‹_›
  compl_raw v := by simp [I₁.compl_raw v, Set.preimage_compl]

@[simp]
theorem Interpretation.comap_apply {V M M₁ : Type*} [Finite M] (f : M → M₁)
    (I₁ : Interpretation V M₁) (x : Noun V) :
    I₁.comap f x = f ⁻¹' (I₁ x) :=
  rfl

/-- Pulling back along a bijection preserves satisfaction of every sentence. -/
theorem Sentence.satisfies_comap_equiv {V M M₁ : Type*} [Finite M]
    (e : M ≃ M₁) (I₁ : Interpretation V M₁) (φ : Sentence V) :
    φ.Satisfies (I₁.comap e) ↔ φ.Satisfies I₁ := by
  have _ := I₁.finite
  have hncard : ∀ x : Noun V, (I₁.comap e x).ncard = (I₁ x).ncard := by
    intro x
    simp only [Interpretation.comap_apply]
    rw [← e.image_symm_eq_preimage]
    exact Set.ncard_image_of_injective _ e.symm.injective
  cases φ with
  | all x y =>
    simp only [satisfies_all, Interpretation.comap_apply]
    exact e.surjective.preimage_subset_preimage_iff
  | some x y =>
    simp only [satisfies_some, Interpretation.comap_apply, ← Set.preimage_inter]
    exact e.surjective.nonempty_preimage
  | cardGe x y =>
    simp only [satisfies_cardGe, hncard]
  | cardGt x y =>
    simp only [satisfies_cardGt, hncard]

/-- Satisfaction depends only on cardinality: if $\Gamma$ is satisfiable on $M_1$ and
$|M| = |M_1|$, then $\Gamma$ is satisfiable on a finite set $M$ (Lemma 3.3). -/
theorem Theory.card_essence {V M₁ M : Type*} [Finite M] {Γ : Theory V}
    (hsat : Γ.SatisfiableOn M₁) (hcard : Nat.card M = Nat.card M₁) :
    Γ.SatisfiableOn M := by
  obtain ⟨I₁, hI₁⟩ := hsat
  have _ := I₁.finite
  obtain ⟨e⟩ := Finite.card_eq.mp hcard
  refine ⟨I₁.comap e, fun φ hφ => ?_⟩
  exact (Sentence.satisfies_comap_equiv e I₁ φ).mpr (hI₁ φ hφ)

/-- Satisfiability of $\Gamma$ in any universe is equivalent to satisfiability in `Type 0`. -/
theorem Theory.satisfiable_iff_exists_type.{u, w} {V : Type u} (Γ : Theory V) :
    Γ.Satisfiable ↔ ∃ M : Type w, Γ.SatisfiableOn M := by
  constructor
  · rintro ⟨M, hsat⟩
    obtain ⟨I₁, _⟩ := hsat
    have _ := I₁.finite
    let e : ULift.{w} M ≃ M := Equiv.ulift
    exact ⟨ULift.{w} M, Theory.card_essence ⟨I₁, ‹_›⟩ (Nat.card_congr e)⟩
  · rintro ⟨M, hsat⟩
    obtain ⟨I₁, _⟩ := hsat
    have _ := I₁.finite
    have hcard : Nat.card (Fin (Nat.card M)) = Nat.card M := by simp
    exact ⟨Fin (Nat.card M), Theory.card_essence ⟨I₁, ‹_›⟩ hcard⟩

/-- Semantic consequence over `Type 0` extends to finite models in any universe. -/
theorem Theory.entails_iff_forall_type.{u, w} {V : Type u} (Γ : Theory V) (φ : Sentence V) :
    Γ.Entails φ ↔
      ∀ (M : Type w) (I : Interpretation V M), Γ.Satisfies I → φ.Satisfies I := by
  constructor
  · intro hent M I hI
    have _ := I.finite
    have hcard : Nat.card (Fin (Nat.card M)) = Nat.card M := by simp
    obtain ⟨e⟩ := Finite.card_eq.mp hcard
    have hI' : Γ.Satisfies (I.comap e) := fun ψ hψ =>
      (Sentence.satisfies_comap_equiv e I ψ).mpr (hI ψ hψ)
    exact (Sentence.satisfies_comap_equiv e I φ).mp (hent (Fin (Nat.card M)) (I.comap e) hI')
  · intro hent M I hI
    have _ := I.finite
    have hcard : Nat.card (ULift.{w} M) = Nat.card M := Nat.card_congr Equiv.ulift
    obtain ⟨e⟩ := Finite.card_eq.mp hcard
    have hI' : Γ.Satisfies (I.comap e) := fun ψ hψ =>
      (Sentence.satisfies_comap_equiv e I ψ).mpr (hI ψ hψ)
    exact (Sentence.satisfies_comap_equiv e I φ).mp (hent (ULift.{w} M) (I.comap e) hI')

/-- $n \in Spec(\Gamma)$ iff $\Gamma$ is satisfiable on the canonical set `Fin n`
(Corollary 3.4). -/
theorem mem_spectrum_iff_satisfiableOn_fin {V : Type*} (Γ : Theory V) (n : ℕ+) :
    n ∈ spectrum Γ ↔ Γ.SatisfiableOn (Fin n) := by
  constructor
  · rintro ⟨M, hcard, hsat⟩
    exact Theory.card_essence hsat (by simp [hcard])
  · intro hsat
    exact ⟨Fin n, by simp, hsat⟩

/-- $n \in Spec(\Gamma)$ iff $\Gamma$ is satisfiable on some finite type of cardinality `n`. -/
theorem mem_spectrum_iff_exists_type.{u, w} {V : Type u} (Γ : Theory V) (n : ℕ+) :
    n ∈ spectrum Γ ↔
      ∃ M : Type w, Nat.card M = n ∧ Γ.SatisfiableOn M := by
  rw [mem_spectrum_iff_satisfiableOn_fin]
  constructor
  · intro hsat
    let e : ULift.{w} (Fin n) ≃ Fin n := Equiv.ulift
    have hcard : Nat.card (ULift.{w} (Fin n)) = n := by rw [Nat.card_congr e]; simp
    exact ⟨ULift.{w} (Fin n), hcard, Theory.card_essence hsat (Nat.card_congr e)⟩
  · rintro ⟨M, hcard, hsat⟩
    exact Theory.card_essence hsat (by simp [hcard])

/-- The theory $\{\exists^\ge(x, \bar{x}), \exists^\ge(\bar{x}, x)\}$ enforcing even cardinality. -/
def evenTheory {V : Type*} (x : V) : Theory V :=
  {.cardGe (.raw x) (.compl x), .cardGe (.compl x) (.raw x)}

/-- Definitional equation for `evenTheory`. -/
theorem evenTheory_def {V : Type*} (x : V) :
    evenTheory x = {.cardGe (.raw x) (.compl x), .cardGe (.compl x) (.raw x)} := by
  ext φ
  exact Iff.rfl

/-- Membership characterization for `evenTheory`. -/
theorem mem_evenTheory_iff {V : Type*} {x : V} {φ : Sentence V} :
    φ ∈ evenTheory x ↔
      φ = .cardGe (.raw x) (.compl x) ∨ φ = .cardGe (.compl x) (.raw x) :=
  Iff.rfl

/-- `evenTheory x` is finite. -/
theorem evenTheory_finite {V : Type*} (x : V) : (evenTheory x).Finite :=
  (Set.finite_singleton _).insert _

private theorem fin_lt_ncard {n : ℕ+} {r : ℕ} (hr : r ≤ (n : ℕ)) :
    ({x : Fin n | (x : ℕ) < r} : Set (Fin n)).ncard = r := by
  classical
  have hc : ({x : Fin n | (x : ℕ) < r} : Set (Fin n)).ncard =
      Fintype.card {x : Fin n // (x : ℕ) < r} := by
    rw [Set.ncard_eq_toFinset_card']
    exact Set.toFinset_card _
  let e : Fin r ≃ {x : Fin n // (x : ℕ) < r} :=
    { toFun := fun a => ⟨⟨a.1, lt_of_lt_of_le a.2 hr⟩, a.2⟩
      invFun := fun a => ⟨a.1.1, a.2⟩
      left_inv := fun a => Fin.ext rfl
      right_inv := fun a => Subtype.ext (Fin.ext rfl) }
  rw [hc, ← Fintype.card_congr e, Fintype.card_fin]

/-- In any model of `evenTheory x`, `2 * (I (.raw x)).ncard = Nat.card M` (Section 3.1). -/
theorem ncard_eq_of_satisfies_evenTheory {V M : Type*} {x : V}
    {I : Interpretation V M} (hI : (evenTheory x).Satisfies I) :
    2 * (I (.raw x)).ncard = Nat.card M := by
  have _ := I.finite
  have h1 : (I (.compl x)).ncard ≤ (I (.raw x)).ncard :=
    hI _ (Set.mem_insert _ _)
  have h2 : (I (.raw x)).ncard ≤ (I (.compl x)).ncard :=
    hI _ (Set.mem_insert_of_mem _ rfl)
  have hsum : (I (.compl x)).ncard + (I (.raw x)).ncard = Nat.card M := by
    rw [I.apply_compl_raw]
    exact Set.ncard_compl_add_ncard (I (.raw x))
  omega

/-- The spectrum of `evenTheory x` is $E_2$, the positive even integers (Example 3.5(1)). -/
theorem spectrum_evenTheory {V : Type*} (x : V) :
    spectrum (evenTheory x) = evenTailSpectrum 2 := by
  ext n
  rw [mem_spectrum_iff_satisfiableOn_fin, mem_evenTailSpectrum]
  constructor
  · rintro ⟨I, hI⟩
    have hmul := ncard_eq_of_satisfies_evenTheory hI
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hmul
    refine ⟨?_, ⟨(I (.raw x)).ncard, by omega⟩⟩
    have hpos : 0 < (n : ℕ) := n.pos
    rw [← PNat.coe_le_coe, PNat.val_ofNat]
    omega
  · rintro ⟨_, k, hk⟩
    let S : Set (Fin n) := {i : Fin n | (i : ℕ) < k}
    refine ⟨Interpretation.ofRaw (fun _ => S), fun φ hφ => ?_⟩
    have hkn : k ≤ (n : ℕ) := by omega
    have hSn : S.ncard = k := fin_lt_ncard hkn
    have hSc : Sᶜ.ncard = k := by
      have hsum := Set.ncard_compl_add_ncard S
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, hSn] at hsum
      omega
    rcases hφ with rfl | rfl <;> simp [hSn, hSc]

/-- The contradictory theory $\{\exists^>(x, x)\}$ (Example 3.5(2)). -/
def contradictoryTheory {V : Type*} (x : V) : Theory V :=
  {.cardGt (.raw x) (.raw x)}

/-- Definitional equation for `contradictoryTheory`. -/
theorem contradictoryTheory_def {V : Type*} (x : V) :
    contradictoryTheory x = {.cardGt (.raw x) (.raw x)} := by
  ext φ
  exact Iff.rfl

/-- Membership characterization for `contradictoryTheory`. -/
theorem mem_contradictoryTheory_iff {V : Type*} {x : V} {φ : Sentence V} :
    φ ∈ contradictoryTheory x ↔ φ = .cardGt (.raw x) (.raw x) :=
  Iff.rfl

/-- `contradictoryTheory x` is finite. -/
theorem contradictoryTheory_finite {V : Type*} (x : V) : (contradictoryTheory x).Finite :=
  Set.finite_singleton _

/-- The spectrum of `contradictoryTheory x` is empty (Example 3.5(2)). -/
theorem spectrum_contradictoryTheory {V : Type*} (x : V) :
    spectrum (contradictoryTheory x) = ∅ := by
  ext n
  rw [mem_spectrum_iff_satisfiableOn_fin]
  simp only [Set.mem_empty_iff_false, iff_false, Theory.SatisfiableOn, not_exists]
  intro I hI
  have h := hI (.cardGt (.raw x) (.raw x)) rfl
  simp at h

/-- Any theory whose spectrum contains some positive integer is satisfiable. -/
theorem Theory.satisfiable_of_mem_spectrum {V : Type*} {Γ : Theory V} {n : ℕ+}
    (hn : n ∈ spectrum Γ) :
    Γ.Satisfiable :=
  let ⟨M, _, hsat⟩ := hn
  ⟨M, hsat⟩

/-- Any unsatisfiable theory has empty spectrum (Example 3.5(2)). -/
theorem spectrum_eq_empty_of_not_satisfiable {V : Type*} {Γ : Theory V}
    (hunsat : ¬ Γ.Satisfiable) :
    spectrum Γ = ∅ := by
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hn
  exact hunsat (Theory.satisfiable_of_mem_spectrum hn)

/-- The finite theory $\{\exists^>(x_1, x_0), \dots, \exists^>(x_k, x_{k-1})\}$ characterizing
$T_k$ (Example 3.5(3)). -/
def tailTheory (k : ℕ+) : Theory ℕ :=
  {φ | ∃ i : ℕ, i < (k : ℕ) ∧ φ = .cardGt (.raw (i + 1)) (.raw i)}

/-- Definitional equation for `tailTheory`. -/
theorem tailTheory_def (k : ℕ+) :
    tailTheory k = {φ | ∃ i : ℕ, i < (k : ℕ) ∧ φ = .cardGt (.raw (i + 1)) (.raw i)} := by
  ext φ
  exact Iff.rfl

/-- Membership characterization for `tailTheory`. -/
theorem mem_tailTheory_iff {k : ℕ+} {φ : Sentence ℕ} :
    φ ∈ tailTheory k ↔ ∃ i : ℕ, i < (k : ℕ) ∧ φ = .cardGt (.raw (i + 1)) (.raw i) :=
  Iff.rfl

/-- `tailTheory k` is finite. -/
theorem tailTheory_finite (k : ℕ+) : (tailTheory k).Finite :=
  (Set.finite_lt_nat k).image (fun i => Sentence.cardGt (.raw (i + 1)) (.raw i)) |>.subset
    (fun _ ⟨i, hi, heq⟩ => ⟨i, hi, heq.symm⟩)

private theorem chain_ncard_ge {M : Type*} (I : Interpretation ℕ M) :
    ∀ m : ℕ, (∀ i < m, (I (.raw i)).ncard < (I (.raw (i + 1))).ncard) →
      m ≤ (I (.raw m)).ncard
  | 0, _ => Nat.zero_le _
  | m + 1, h => by
    have hm := chain_ncard_ge I m (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hlt := h m (Nat.lt_succ_self m)
    omega

/-- The spectrum of `tailTheory k` is $T_k = \{n \in \mathbb{N}^+ \mid n \ge k\}$
(Example 3.5(3)). -/
theorem spectrum_tailTheory (k : ℕ+) :
    spectrum (tailTheory k) = tailSpectrum k := by
  ext n
  rw [mem_spectrum_iff_satisfiableOn_fin, mem_tailSpectrum]
  constructor
  · rintro ⟨I, hI⟩
    have hchain : ∀ i < (k : ℕ), (I (.raw i)).ncard < (I (.raw (i + 1))).ncard :=
      fun i hi => hI _ ⟨i, hi, rfl⟩
    have hk : (k : ℕ) ≤ (I (.raw k)).ncard := chain_ncard_ge I k hchain
    have hle : (I (.raw k)).ncard ≤ Nat.card (Fin n) := by
      have hfin : (Set.univ : Set (Fin n)).Finite := Set.toFinite _
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) hfin
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    exact (PNat.coe_le_coe k n).mp (le_trans hk hle)
  · intro hkn
    let I : Interpretation ℕ (Fin n) :=
      Interpretation.ofRaw (fun j => {x : Fin n | (x : ℕ) < j})
    refine ⟨I, ?_⟩
    rintro φ ⟨i, hi, rfl⟩
    simp only [Sentence.satisfies_cardGt, I, Interpretation.ofRaw_raw]
    have hi1 : i + 1 ≤ (n : ℕ) := le_trans hi ((PNat.coe_le_coe k n).mpr hkn)
    rw [fin_lt_ncard (le_trans (Nat.le_succ i) hi1), fin_lt_ncard hi1]
    exact Nat.lt_succ_self i

/-- The finite theory combining `tailTheory k` and `evenTheory (k + 1)` characterizing $E_k$
(Theorem 3.16 case 3). -/
def evenTailTheory (k : ℕ+) : Theory ℕ :=
  tailTheory k ∪ evenTheory ((k : ℕ) + 1)

/-- Definitional equation for `evenTailTheory`. -/
theorem evenTailTheory_def (k : ℕ+) :
    evenTailTheory k = tailTheory k ∪ evenTheory ((k : ℕ) + 1) := by
  ext φ
  exact Iff.rfl

/-- Membership characterization for `evenTailTheory`. -/
theorem mem_evenTailTheory_iff {k : ℕ+} {φ : Sentence ℕ} :
    φ ∈ evenTailTheory k ↔ φ ∈ tailTheory k ∨ φ ∈ evenTheory ((k : ℕ) + 1) :=
  Iff.rfl

/-- `evenTailTheory k` is finite. -/
theorem evenTailTheory_finite (k : ℕ+) : (evenTailTheory k).Finite :=
  (tailTheory_finite k).union (evenTheory_finite _)

/-- The spectrum of `evenTailTheory k` is $E_k$ (Theorem 3.16 case 3). -/
theorem spectrum_evenTailTheory (k : ℕ+) :
    spectrum (evenTailTheory k) = evenTailSpectrum k := by
  ext n
  rw [mem_spectrum_iff_satisfiableOn_fin, mem_evenTailSpectrum]
  constructor
  · rintro ⟨I, hI⟩
    have htail : (tailTheory k).Satisfies I := fun φ hφ => hI φ (Or.inl hφ)
    have heven : (evenTheory ((k : ℕ) + 1)).Satisfies I := fun φ hφ => hI φ (Or.inr hφ)
    have hkn : n ∈ tailSpectrum k := by
      rw [← spectrum_tailTheory, mem_spectrum_iff_satisfiableOn_fin]
      exact ⟨I, htail⟩
    have hneven : n ∈ evenTailSpectrum 2 := by
      rw [← spectrum_evenTheory ((k : ℕ) + 1), mem_spectrum_iff_satisfiableOn_fin]
      exact ⟨I, heven⟩
    exact ⟨hkn, hneven.2⟩
  · rintro ⟨hkn, m, hm⟩
    let I : Interpretation ℕ (Fin n) :=
      Interpretation.ofRaw (fun j =>
        if j = (k : ℕ) + 1 then {x : Fin n | (x : ℕ) < m} else {x : Fin n | (x : ℕ) < j})
    refine ⟨I, fun φ hφ => ?_⟩
    rcases hφ with ⟨i, hi, rfl⟩ | hφ
    · simp only [Sentence.satisfies_cardGt, I, Interpretation.ofRaw_raw]
      have hne1 : i + 1 ≠ (k : ℕ) + 1 := by omega
      have hne2 : i ≠ (k : ℕ) + 1 := by omega
      have hi1 : i + 1 ≤ (n : ℕ) := le_trans hi ((PNat.coe_le_coe k n).mpr hkn)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne1),
        ite_eq_right_iff.mpr (fun h => absurd h hne2),
        fin_lt_ncard (le_trans (Nat.le_succ i) hi1), fin_lt_ncard hi1]
      exact Nat.lt_succ_self i
    · have hm_le : m ≤ (n : ℕ) := by omega
      have hSc : ({x : Fin n | (x : ℕ) < m} : Set (Fin n))ᶜ.ncard = m := by
        have hsum := Set.ncard_compl_add_ncard ({x : Fin n | (x : ℕ) < m} : Set (Fin n))
        rw [Nat.card_eq_fintype_card, Fintype.card_fin, fin_lt_ncard hm_le] at hsum
        omega
      rcases hφ with rfl | rfl <;> simp [I, fin_lt_ncard hm_le, hSc]

end Papers.arxiv_2609_24902
