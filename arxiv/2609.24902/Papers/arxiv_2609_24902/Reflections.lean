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

public import Papers.arxiv_2609_24902.Classification
public import Mathlib.ModelTheory.ElementaryMaps
public import PaperLib.ModelTheory.Semantics.Diagram.Basic

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Reflections, Extensions, Pure Syllogistic Fragment, and Complete Diagrams

Formalizes Section 5 ("Reflections and Further Implications") of `Jiang_Finite_Spectra.tex`
(`arXiv:2609.24902`):

1. **Section 5.1 ($\vee$-nouns and $\Lambda_3$)**: `OrNoun`, `orSpectrum`, `lambdaThree` realizing
   $\{3k \mid k \in \mathbb{N}^+\}$, and contrast with `not_isSpectrum_threeMul`.
2. **Section 5.1 ($\wedge$-nouns, $\Lambda_3'$, and interdefinability)**: `AndNoun`, `andSpectrum`,
   `lambdaThreePrime`, and footnote 3 De Morgan interdefinability.
3. **Section 5.2 ($\{\forall, \exists\}$-fragment)**: `Sentence.IsPureSyllogistic` theories
   realize precisely $\varnothing$ and eventual tails $T_k$.
4. **Section 5.4 (Model theory)**: `completeDiagram` (Def. 5.1) and Thm. 5.2.

## Main declarations

- `OrNoun`, `OrSentence`, `OrTheory`, `orSpectrum`, `IsOrSpectrum`, `lambdaThree`,
  `spectrum_lambdaThree`, `isOrSpectrum_threeMul`, `isOrSpectrum_threeMul_and_not_isSpectrum`.
- `AndNoun`, `AndSentence`, `AndTheory`, `andSpectrum`, `IsAndSpectrum`, `lambdaThreePrime`,
  `spectrum_lambdaThreePrime`, `isAndSpectrum_threeMul`, `OrNoun.toAndNoun`, `AndNoun.toOrNoun`,
  `isOrSpectrum_iff_isAndSpectrum`.
- `Sentence.IsPureSyllogistic`, `Theory.IsPureSyllogistic`, `Interpretation.extendOne`,
  `spectrum_add_one_of_isPureSyllogistic`, `spectrum_eq_empty_or_tail_of_isPureSyllogistic`,
  `exists_isPureSyllogistic_spectrum_eq_empty`, `exists_isPureSyllogistic_spectrum_eq_tailSpectrum`.
- `completeDiagram`, `nonempty_elementaryEmbedding_iff_exists_map_models_completeDiagram`,
  `nonempty_elementaryEmbedding_iff_exists_expansion_models_completeDiagram`.

## Source correspondence

`Jiang_Finite_Spectra.tex` (`arXiv:2609.24902v1`): Section 5.1 (`811-865`, fn. 3), Section 5.2
(`868-880`), and Section 5.4 (`892-922`, Definition 5.1 and Theorem 5.2).
-/

public section

namespace Papers.arxiv_2609_24902

section SyllogisticExtensions

variable {V M : Type*}

/-! ### Shared Three-Partition Helper on `Fin n` -/

private def seg (n a b : ℕ) : Set (Fin n) := {i | a ≤ (i : ℕ) ∧ (i : ℕ) < b}

private theorem seg_ncard (n a b : ℕ) (hbn : b ≤ n) : (seg n a b).ncard = b - a := by
  classical
  let e : Fin (b - a) ≃ seg n a b :=
    { toFun := fun j => ⟨⟨a + j.1, by omega⟩, by simp only [seg, Set.mem_ofPred_eq]; omega⟩
      invFun := fun i => ⟨i.1.1 - a, by
        have hi := i.2; simp only [seg, Set.mem_ofPred_eq] at hi; omega⟩
      left_inv := fun j => Fin.ext (by dsimp; omega)
      right_inv := fun i => Subtype.ext (Fin.ext (by
        have hi := i.2; simp only [seg, Set.mem_ofPred_eq] at hi; dsimp; omega)) }
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← Fintype.card_congr e, Fintype.card_fin]

private theorem threePart_props {n k : ℕ} (hk : 3 * k = n) :
    (seg n 0 k).ncard = k ∧ (seg n k (2 * k)).ncard = k ∧ (seg n (2 * k) (3 * k)).ncard = k ∧
      (seg n 0 k ⊆ (seg n k (2 * k))ᶜ ∧ seg n 0 k ⊆ (seg n (2 * k) (3 * k))ᶜ ∧
        seg n k (2 * k) ⊆ (seg n (2 * k) (3 * k))ᶜ) ∧
      seg n k (2 * k) ∪ seg n (2 * k) (3 * k) = (seg n 0 k)ᶜ ∧
      seg n k (2 * k) = (seg n 0 k)ᶜ ∩ (seg n (2 * k) (3 * k))ᶜ := by
  have hdisj (a b c d : ℕ) (hbc : b ≤ c) : seg n a b ⊆ (seg n c d)ᶜ := fun i h1 h2 => by
    simp only [seg, Set.mem_ofPred_eq] at h1 h2; omega
  refine ⟨?_, ?_, ?_, ⟨hdisj 0 k k (2 * k) le_rfl, hdisj 0 k (2 * k) (3 * k) (by omega),
    hdisj k (2 * k) (2 * k) (3 * k) le_rfl⟩, ?_, ?_⟩
  · simpa using seg_ncard n 0 k (by omega)
  · simpa [show 2 * k - k = k by omega] using seg_ncard n k (2 * k) (by omega)
  · simpa [show 3 * k - 2 * k = k by omega] using seg_ncard n (2 * k) (3 * k) (by omega)
  · ext i; simp only [seg, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    have := i.isLt; omega
  · ext i; simp only [seg, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    have := i.isLt; omega

private theorem ncard_preimage_of_equiv {M₁ M₂ : Type*} (e : M₁ ≃ M₂) (s : Set M₂) :
    (e ⁻¹' s).ncard = s.ncard := by
  rw [← e.image_symm_eq_preimage]; exact Set.ncard_image_of_injective _ e.symm.injective

/-! ### Section 5.1: $\vee$-Nouns and $\Lambda_3$ -/

/-- Nouns closed under binary disjunction `or` and complementation `compl` ($\vee$-nouns). -/
inductive OrNoun (V : Type*) where
  | raw (v : V) : OrNoun V
  | compl (x : OrNoun V) : OrNoun V
  | or (x y : OrNoun V) : OrNoun V
  deriving DecidableEq

/-- Embed a base noun of $S^\dagger(\mathrm{card})$ into $\vee$-nouns. -/
@[expose] def OrNoun.ofNoun : Noun V → OrNoun V
  | .raw v => .raw v
  | .compl v => .compl (.raw v)
@[simp] theorem OrNoun.ofNoun_raw (v : V) : OrNoun.ofNoun (.raw v) = OrNoun.raw v := rfl
@[simp] theorem OrNoun.ofNoun_compl (v : V) :
    OrNoun.ofNoun (.compl v) = OrNoun.compl (.raw v) := rfl

/-- Evaluate an $\vee$-noun under a raw-variable assignment `f : V → Set M`. -/
@[expose] def OrNoun.eval (f : V → Set M) : OrNoun V → Set M
  | .raw v => f v
  | .compl x => (eval f x)ᶜ
  | .or x y => eval f x ∪ eval f y
@[simp] theorem OrNoun.eval_raw (f : V → Set M) (v : V) : OrNoun.eval f (.raw v) = f v := rfl
@[simp] theorem OrNoun.eval_compl (f : V → Set M) (x : OrNoun V) :
    OrNoun.eval f (.compl x) = (OrNoun.eval f x)ᶜ := rfl
@[simp] theorem OrNoun.eval_or (f : V → Set M) (x y : OrNoun V) :
    OrNoun.eval f (.or x y) = OrNoun.eval f x ∪ OrNoun.eval f y := rfl

/-- Evaluating an embedded base noun agrees with the underlying `Interpretation`. -/
theorem OrNoun.eval_ofNoun_interp (I : Interpretation V M) (x : Noun V) :
    OrNoun.eval (fun v => I (.raw v)) (OrNoun.ofNoun x) = I x := by
  cases x <;> simp [I.apply_compl_raw]

/-- Sentences over $\vee$-nouns. -/
inductive OrSentence (V : Type*) where
  | all (x y : OrNoun V) : OrSentence V
  | some (x y : OrNoun V) : OrSentence V
  | cardGe (x y : OrNoun V) : OrSentence V
  | cardGt (x y : OrNoun V) : OrSentence V
  deriving DecidableEq

/-- A theory in the $\vee$-noun extension is a set of $\vee$-sentences. -/
abbrev OrTheory (V : Type*) := Set (OrSentence V)

/-- Satisfaction of an $\vee$-sentence under `f : V → Set M`. -/
def OrSentence.Satisfies (f : V → Set M) : OrSentence V → Prop
  | .all x y => OrNoun.eval f x ⊆ OrNoun.eval f y
  | .some x y => (OrNoun.eval f x ∩ OrNoun.eval f y).Nonempty
  | .cardGe x y => (OrNoun.eval f y).ncard ≤ (OrNoun.eval f x).ncard
  | .cardGt x y => (OrNoun.eval f y).ncard < (OrNoun.eval f x).ncard
@[simp] theorem OrSentence.satisfies_all (f : V → Set M) (x y : OrNoun V) :
    (OrSentence.all x y).Satisfies f ↔ x.eval f ⊆ y.eval f := Iff.rfl
@[simp] theorem OrSentence.satisfies_some (f : V → Set M) (x y : OrNoun V) :
    (OrSentence.some x y).Satisfies f ↔ (x.eval f ∩ y.eval f).Nonempty := Iff.rfl
@[simp] theorem OrSentence.satisfies_cardGe (f : V → Set M) (x y : OrNoun V) :
    (OrSentence.cardGe x y).Satisfies f ↔ (y.eval f).ncard ≤ (x.eval f).ncard := Iff.rfl
@[simp] theorem OrSentence.satisfies_cardGt (f : V → Set M) (x y : OrNoun V) :
    (OrSentence.cardGt x y).Satisfies f ↔ (y.eval f).ncard < (x.eval f).ncard := Iff.rfl

/-- Satisfaction of an $\vee$-theory under `f : V → Set M`. -/
def OrTheory.Satisfies (f : V → Set M) (Γ : OrTheory V) : Prop := ∀ φ ∈ Γ, φ.Satisfies f
@[simp] theorem OrTheory.satisfies_iff (f : V → Set M) (Γ : OrTheory V) :
    Γ.Satisfies f ↔ ∀ φ ∈ Γ, φ.Satisfies f := Iff.rfl

/-- An $\vee$-theory `Γ` is satisfiable on `M` if `M` is finite and some `f` satisfies `Γ`. -/
def OrTheory.SatisfiableOn (M : Type*) {V : Type*} (Γ : OrTheory V) : Prop :=
  ∃ (_ : Finite M) (f : V → Set M), Γ.Satisfies f
theorem OrTheory.satisfiableOn_iff {M V : Type*} {Γ : OrTheory V} :
    Γ.SatisfiableOn M ↔ ∃ (_ : Finite M) (f : V → Set M), Γ.Satisfies f := Iff.rfl

/-- The finite spectrum of an $\vee$-theory `Γ`. -/
def orSpectrum (Γ : OrTheory V) : Set ℕ+ :=
  {n : ℕ+ | ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M}
theorem orSpectrum_def (Γ : OrTheory V) :
    orSpectrum Γ = {n : ℕ+ | ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M} := by
  ext n; exact Iff.rfl
theorem mem_orSpectrum_iff {Γ : OrTheory V} {n : ℕ+} :
    n ∈ orSpectrum Γ ↔ ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M := Iff.rfl

/-- A subset `U ⊆ ℕ+` is an $\vee$-noun spectrum if it equals `orSpectrum Γ` for some `Γ`. -/
def IsOrSpectrum (U : Set ℕ+) : Prop := ∃ Γ : OrTheory ℕ, orSpectrum Γ = U
theorem isOrSpectrum_iff_exists {U : Set ℕ+} :
    IsOrSpectrum U ↔ ∃ Γ : OrTheory ℕ, orSpectrum Γ = U := Iff.rfl

private theorem eval_preimage {M₁ M₂ : Type*} (e : M₁ → M₂) (f : V → Set M₂) (x : OrNoun V) :
    OrNoun.eval (fun v => e ⁻¹' f v) x = e ⁻¹' OrNoun.eval f x := by
  induction x <;> simp [*, Set.preimage_compl, Set.preimage_union]

/-- `n ∈ orSpectrum Γ` iff `Γ` is satisfiable on `Fin n`. -/
theorem mem_orSpectrum_iff_satisfiableOn_fin (Γ : OrTheory V) (n : ℕ+) :
    n ∈ orSpectrum Γ ↔ Γ.SatisfiableOn (Fin n) := by
  refine ⟨?_, fun hsat => ⟨Fin n, by simp, hsat⟩⟩
  rintro ⟨M₀, hcard, _, f, hf⟩
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card (Fin n) = Nat.card M₀ by simp [hcard])
  refine ⟨inferInstance, fun v => e ⁻¹' f v, (OrTheory.satisfies_iff _ _).mpr fun φ hφ => ?_⟩
  cases φ <;> have h := (OrTheory.satisfies_iff f Γ).mp hf _ hφ <;>
    simpa [eval_preimage, e.surjective.preimage_subset_preimage_iff, ← Set.preimage_inter,
      e.surjective.nonempty_preimage, ncard_preimage_of_equiv] using h

/-- The $\vee$-theory $\Lambda_3$ enforcing divisibility by $3$ (Section 5.1). -/
def lambdaThree (x y z : V) : OrTheory V :=
  { .all (.raw x) (.compl (.raw y)), .all (.raw x) (.compl (.raw z)),
    .all (.raw y) (.compl (.raw z)), .cardGe (.raw x) (.raw y), .cardGe (.raw y) (.raw x),
    .cardGe (.raw y) (.raw z), .cardGe (.raw z) (.raw y),
    .cardGe (.or (.raw y) (.raw z)) (.compl (.raw x)) }
theorem lambdaThree_def (x y z : V) :
    lambdaThree x y z = { .all (.raw x) (.compl (.raw y)), .all (.raw x) (.compl (.raw z)),
      .all (.raw y) (.compl (.raw z)), .cardGe (.raw x) (.raw y), .cardGe (.raw y) (.raw x),
      .cardGe (.raw y) (.raw z), .cardGe (.raw z) (.raw y),
      .cardGe (.or (.raw y) (.raw z)) (.compl (.raw x)) } := by ext φ; exact Iff.rfl
theorem mem_lambdaThree_iff {x y z : V} {φ : OrSentence V} :
    φ ∈ lambdaThree x y z ↔ φ = .all (.raw x) (.compl (.raw y)) ∨
      φ = .all (.raw x) (.compl (.raw z)) ∨ φ = .all (.raw y) (.compl (.raw z)) ∨
      φ = .cardGe (.raw x) (.raw y) ∨ φ = .cardGe (.raw y) (.raw x) ∨
      φ = .cardGe (.raw y) (.raw z) ∨ φ = .cardGe (.raw z) (.raw y) ∨
      φ = .cardGe (.or (.raw y) (.raw z)) (.compl (.raw x)) := Iff.rfl

/-- In any model of `lambdaThree x y z`, `f x`, `f y`, `f z` are pairwise disjoint. -/
theorem disjoint_of_satisfies_lambdaThree {x y z : V} {f : V → Set M}
    (h : (lambdaThree x y z).Satisfies f) :
    Disjoint (f x) (f y) ∧ Disjoint (f x) (f z) ∧ Disjoint (f y) (f z) := by
  rw [OrTheory.satisfies_iff] at h
  have hd (a b : V) (hm : OrSentence.all (.raw a) (.compl (.raw b)) ∈ lambdaThree x y z) :=
    Set.subset_compl_iff_disjoint_right.mp (by simpa using h _ hm)
  exact ⟨hd x y (by simp [mem_lambdaThree_iff]), hd x z (by simp [mem_lambdaThree_iff]),
    hd y z (by simp [mem_lambdaThree_iff])⟩

/-- In any finite model of `lambdaThree x y z`, `f y ∪ f z = (f x)ᶜ`. -/
theorem union_eq_compl_of_satisfies_lambdaThree [Finite M] {x y z : V} {f : V → Set M}
    (h : (lambdaThree x y z).Satisfies f) : f y ∪ f z = (f x)ᶜ := by
  obtain ⟨hxy, hxz, _⟩ := disjoint_of_satisfies_lambdaThree h
  have hsub := Set.union_subset hxy.symm.subset_compl_right hxz.symm.subset_compl_right
  have hcard : (f x)ᶜ.ncard ≤ (f y ∪ f z).ncard := by
    simpa using (OrTheory.satisfies_iff f _).mp h
      (.cardGe (.or (.raw y) (.raw z)) (.compl (.raw x))) (by simp [mem_lambdaThree_iff])
  exact Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)

/-- In any finite model of `lambdaThree x y z`, `Nat.card M = 3 * (f x).ncard`. -/
theorem ncard_univ_eq_three_mul_of_satisfies_lambdaThree [Finite M] {x y z : V} {f : V → Set M}
    (h : (lambdaThree x y z).Satisfies f) : Nat.card M = 3 * (f x).ncard := by
  obtain ⟨_, _, hyz⟩ := disjoint_of_satisfies_lambdaThree h
  have hunion := union_eq_compl_of_satisfies_lambdaThree h
  rw [OrTheory.satisfies_iff] at h
  have hle (a b : V) (hm : OrSentence.cardGe (.raw a) (.raw b) ∈ lambdaThree x y z) :
      (f b).ncard ≤ (f a).ncard := by simpa using h _ hm
  have hmem := @mem_lambdaThree_iff V x y z
  have h1 := hle x y (by simp [hmem]); have h2 := hle y x (by simp [hmem])
  have h3 := hle y z (by simp [hmem]); have h4 := hle z y (by simp [hmem])
  have hsum := Set.ncard_compl_add_ncard (f x)
  rw [← hunion, Set.ncard_union_eq hyz (Set.toFinite _) (Set.toFinite _)] at hsum; omega

/-- For pairwise distinct `x`, `y`, `z`, `orSpectrum (lambdaThree x y z)` is `{3k | k ∈ ℕ+}`. -/
theorem spectrum_lambdaThree {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    orSpectrum (lambdaThree x y z) = {n : ℕ+ | 3 ∣ (n : ℕ)} := by
  classical
  ext n; rw [mem_orSpectrum_iff_satisfiableOn_fin, OrTheory.satisfiableOn_iff]
  refine ⟨fun ⟨_, f, hf⟩ => ⟨(f x).ncard, by
    simpa using ncard_univ_eq_three_mul_of_satisfies_lambdaThree hf⟩, fun ⟨k, hk⟩ => ?_⟩
  obtain ⟨hp0, hp1, hp2, ⟨h01, h02, h12⟩, hun, _⟩ := threePart_props hk.symm
  let f : V → Set (Fin n) := fun v =>
    if v = x then seg n 0 k else if v = y then seg n k (2 * k)
    else if v = z then seg n (2 * k) (3 * k) else ∅
  refine ⟨inferInstance, f, (OrTheory.satisfies_iff _ _).mpr fun φ hφ => ?_⟩
  rcases mem_lambdaThree_iff.mp hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [f, hxy.symm, hxz.symm, hyz.symm, h01, h02, h12, hp0, hp1, hp2, hun]

/-- The positive multiples of `3` form an $\vee$-noun spectrum. -/
theorem isOrSpectrum_threeMul : IsOrSpectrum {n : ℕ+ | 3 ∣ (n : ℕ)} :=
  ⟨lambdaThree 0 1 2, spectrum_lambdaThree (by decide) (by decide) (by decide)⟩

/-- Contrast with `not_isSpectrum_threeMul`: `{3k | k ∈ ℕ+}` is an $\vee$-noun spectrum, though
not an $S^\dagger(\mathrm{card})$-spectrum. -/
theorem isOrSpectrum_threeMul_and_not_isSpectrum :
    IsOrSpectrum {n : ℕ+ | 3 ∣ (n : ℕ)} ∧ ¬ IsSpectrum {n : ℕ+ | 3 ∣ (n : ℕ)} :=
  ⟨isOrSpectrum_threeMul, not_isSpectrum_threeMul⟩

/-! ### Section 5.1: $\wedge$-Nouns, $\Lambda_3'$, and Interdefinability -/

/-- Nouns closed under binary conjunction `and` and complementation `compl` ($\wedge$-nouns). -/
inductive AndNoun (V : Type*) where
  | raw (v : V) : AndNoun V
  | compl (x : AndNoun V) : AndNoun V
  | and (x y : AndNoun V) : AndNoun V
  deriving DecidableEq

/-- Embed a base noun of $S^\dagger(\mathrm{card})$ into $\wedge$-nouns. -/
@[expose] def AndNoun.ofNoun : Noun V → AndNoun V
  | .raw v => .raw v
  | .compl v => .compl (.raw v)
@[simp] theorem AndNoun.ofNoun_raw (v : V) : AndNoun.ofNoun (.raw v) = AndNoun.raw v := rfl
@[simp] theorem AndNoun.ofNoun_compl (v : V) :
    AndNoun.ofNoun (.compl v) = AndNoun.compl (.raw v) := rfl

/-- Evaluate an $\wedge$-noun under a raw-variable assignment `f : V → Set M`. -/
@[expose] def AndNoun.eval (f : V → Set M) : AndNoun V → Set M
  | .raw v => f v
  | .compl x => (eval f x)ᶜ
  | .and x y => eval f x ∩ eval f y
@[simp] theorem AndNoun.eval_raw (f : V → Set M) (v : V) : AndNoun.eval f (.raw v) = f v := rfl
@[simp] theorem AndNoun.eval_compl (f : V → Set M) (x : AndNoun V) :
    AndNoun.eval f (.compl x) = (AndNoun.eval f x)ᶜ := rfl
@[simp] theorem AndNoun.eval_and (f : V → Set M) (x y : AndNoun V) :
    AndNoun.eval f (.and x y) = AndNoun.eval f x ∩ AndNoun.eval f y := rfl

/-- Evaluating an embedded base noun agrees with the underlying `Interpretation`. -/
theorem AndNoun.eval_ofNoun_interp (I : Interpretation V M) (x : Noun V) :
    AndNoun.eval (fun v => I (.raw v)) (AndNoun.ofNoun x) = I x := by
  cases x <;> simp [I.apply_compl_raw]

/-- Sentences over $\wedge$-nouns. -/
inductive AndSentence (V : Type*) where
  | all (x y : AndNoun V) : AndSentence V
  | some (x y : AndNoun V) : AndSentence V
  | cardGe (x y : AndNoun V) : AndSentence V
  | cardGt (x y : AndNoun V) : AndSentence V
  deriving DecidableEq

/-- A theory in the $\wedge$-noun extension is a set of $\wedge$-sentences. -/
abbrev AndTheory (V : Type*) := Set (AndSentence V)

/-- Satisfaction of an $\wedge$-sentence under `f : V → Set M`. -/
def AndSentence.Satisfies (f : V → Set M) : AndSentence V → Prop
  | .all x y => AndNoun.eval f x ⊆ AndNoun.eval f y
  | .some x y => (AndNoun.eval f x ∩ AndNoun.eval f y).Nonempty
  | .cardGe x y => (AndNoun.eval f y).ncard ≤ (AndNoun.eval f x).ncard
  | .cardGt x y => (AndNoun.eval f y).ncard < (AndNoun.eval f x).ncard
@[simp] theorem AndSentence.satisfies_all (f : V → Set M) (x y : AndNoun V) :
    (AndSentence.all x y).Satisfies f ↔ x.eval f ⊆ y.eval f := Iff.rfl
@[simp] theorem AndSentence.satisfies_some (f : V → Set M) (x y : AndNoun V) :
    (AndSentence.some x y).Satisfies f ↔ (x.eval f ∩ y.eval f).Nonempty := Iff.rfl
@[simp] theorem AndSentence.satisfies_cardGe (f : V → Set M) (x y : AndNoun V) :
    (AndSentence.cardGe x y).Satisfies f ↔ (y.eval f).ncard ≤ (x.eval f).ncard := Iff.rfl
@[simp] theorem AndSentence.satisfies_cardGt (f : V → Set M) (x y : AndNoun V) :
    (AndSentence.cardGt x y).Satisfies f ↔ (y.eval f).ncard < (x.eval f).ncard := Iff.rfl

/-- Satisfaction of an $\wedge$-theory under `f : V → Set M`. -/
def AndTheory.Satisfies (f : V → Set M) (Γ : AndTheory V) : Prop := ∀ φ ∈ Γ, φ.Satisfies f
@[simp] theorem AndTheory.satisfies_iff (f : V → Set M) (Γ : AndTheory V) :
    Γ.Satisfies f ↔ ∀ φ ∈ Γ, φ.Satisfies f := Iff.rfl

/-- An $\wedge$-theory `Γ` is satisfiable on `M` if `M` is finite and some `f` satisfies `Γ`. -/
def AndTheory.SatisfiableOn (M : Type*) {V : Type*} (Γ : AndTheory V) : Prop :=
  ∃ (_ : Finite M) (f : V → Set M), Γ.Satisfies f
theorem AndTheory.satisfiableOn_iff {M V : Type*} {Γ : AndTheory V} :
    Γ.SatisfiableOn M ↔ ∃ (_ : Finite M) (f : V → Set M), Γ.Satisfies f := Iff.rfl

/-- The finite spectrum of an $\wedge$-theory `Γ`. -/
def andSpectrum (Γ : AndTheory V) : Set ℕ+ :=
  {n : ℕ+ | ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M}
theorem andSpectrum_def (Γ : AndTheory V) :
    andSpectrum Γ = {n : ℕ+ | ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M} := by
  ext n; exact Iff.rfl
theorem mem_andSpectrum_iff {Γ : AndTheory V} {n : ℕ+} :
    n ∈ andSpectrum Γ ↔ ∃ M : Type, Nat.card M = n ∧ Γ.SatisfiableOn M := Iff.rfl

/-- A subset `U ⊆ ℕ+` is an $\wedge$-noun spectrum if it equals `andSpectrum Γ` for some `Γ`. -/
def IsAndSpectrum (U : Set ℕ+) : Prop := ∃ Γ : AndTheory ℕ, andSpectrum Γ = U
theorem isAndSpectrum_iff_exists {U : Set ℕ+} :
    IsAndSpectrum U ↔ ∃ Γ : AndTheory ℕ, andSpectrum Γ = U := Iff.rfl

private theorem andEval_preimage {M₁ M₂ : Type*} (e : M₁ → M₂) (f : V → Set M₂) (x : AndNoun V) :
    AndNoun.eval (fun v => e ⁻¹' f v) x = e ⁻¹' AndNoun.eval f x := by
  induction x <;> simp [*, Set.preimage_compl, Set.preimage_inter]

/-- `n ∈ andSpectrum Γ` iff `Γ` is satisfiable on `Fin n`. -/
theorem mem_andSpectrum_iff_satisfiableOn_fin (Γ : AndTheory V) (n : ℕ+) :
    n ∈ andSpectrum Γ ↔ Γ.SatisfiableOn (Fin n) := by
  refine ⟨?_, fun hsat => ⟨Fin n, by simp, hsat⟩⟩
  rintro ⟨M₀, hcard, _, f, hf⟩
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card (Fin n) = Nat.card M₀ by simp [hcard])
  refine ⟨inferInstance, fun v => e ⁻¹' f v, (AndTheory.satisfies_iff _ _).mpr fun φ hφ => ?_⟩
  cases φ <;> have h := (AndTheory.satisfies_iff f Γ).mp hf _ hφ <;>
    simpa [andEval_preimage, e.surjective.preimage_subset_preimage_iff, ← Set.preimage_inter,
      e.surjective.nonempty_preimage, ncard_preimage_of_equiv] using h

/-- The $\wedge$-theory $\Lambda_3'$ enforcing divisibility by $3$ (Section 5.1). -/
def lambdaThreePrime (x y z : V) : AndTheory V :=
  { .all (.raw x) (.compl (.raw y)), .all (.raw x) (.compl (.raw z)),
    .all (.raw y) (.compl (.raw z)), .cardGe (.raw x) (.raw y), .cardGe (.raw y) (.raw x),
    .cardGe (.raw y) (.raw z), .cardGe (.raw z) (.raw y),
    .cardGe (.raw y) (.and (.compl (.raw x)) (.compl (.raw z))) }
theorem lambdaThreePrime_def (x y z : V) :
    lambdaThreePrime x y z = { .all (.raw x) (.compl (.raw y)), .all (.raw x) (.compl (.raw z)),
      .all (.raw y) (.compl (.raw z)), .cardGe (.raw x) (.raw y), .cardGe (.raw y) (.raw x),
      .cardGe (.raw y) (.raw z), .cardGe (.raw z) (.raw y),
      .cardGe (.raw y) (.and (.compl (.raw x)) (.compl (.raw z))) } := by ext φ; exact Iff.rfl
theorem mem_lambdaThreePrime_iff {x y z : V} {φ : AndSentence V} :
    φ ∈ lambdaThreePrime x y z ↔ φ = .all (.raw x) (.compl (.raw y)) ∨
      φ = .all (.raw x) (.compl (.raw z)) ∨ φ = .all (.raw y) (.compl (.raw z)) ∨
      φ = .cardGe (.raw x) (.raw y) ∨ φ = .cardGe (.raw y) (.raw x) ∨
      φ = .cardGe (.raw y) (.raw z) ∨ φ = .cardGe (.raw z) (.raw y) ∨
      φ = .cardGe (.raw y) (.and (.compl (.raw x)) (.compl (.raw z))) := Iff.rfl

/-- In any model of `lambdaThreePrime x y z`, `f x`, `f y`, `f z` are pairwise disjoint. -/
theorem disjoint_of_satisfies_lambdaThreePrime {x y z : V} {f : V → Set M}
    (h : (lambdaThreePrime x y z).Satisfies f) :
    Disjoint (f x) (f y) ∧ Disjoint (f x) (f z) ∧ Disjoint (f y) (f z) := by
  rw [AndTheory.satisfies_iff] at h
  have hd (a b : V) (hm : AndSentence.all (.raw a) (.compl (.raw b)) ∈ lambdaThreePrime x y z) :=
    Set.subset_compl_iff_disjoint_right.mp (by simpa using h _ hm)
  exact ⟨hd x y (by simp [mem_lambdaThreePrime_iff]), hd x z (by simp [mem_lambdaThreePrime_iff]),
    hd y z (by simp [mem_lambdaThreePrime_iff])⟩

/-- In any finite model of `lambdaThreePrime x y z`, `f y = (f x)ᶜ ∩ (f z)ᶜ`. -/
theorem eq_compl_inter_compl_of_satisfies_lambdaThreePrime [Finite M] {x y z : V} {f : V → Set M}
    (h : (lambdaThreePrime x y z).Satisfies f) : f y = (f x)ᶜ ∩ (f z)ᶜ := by
  obtain ⟨hxy, _, hyz⟩ := disjoint_of_satisfies_lambdaThreePrime h
  have hsub := Set.subset_inter hxy.symm.subset_compl_right hyz.subset_compl_right
  have hcard : ((f x)ᶜ ∩ (f z)ᶜ).ncard ≤ (f y).ncard := by
    simpa using (AndTheory.satisfies_iff f _).mp h
      (.cardGe (.raw y) (.and (.compl (.raw x)) (.compl (.raw z))))
      (by simp [mem_lambdaThreePrime_iff])
  exact Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)

/-- In any finite model of `lambdaThreePrime x y z`, `Nat.card M = 3 * (f y).ncard`. -/
theorem ncard_univ_eq_three_mul_of_satisfies_lambdaThreePrime [Finite M] {x y z : V}
    {f : V → Set M} (h : (lambdaThreePrime x y z).Satisfies f) : Nat.card M = 3 * (f y).ncard := by
  obtain ⟨hxy, hxz, hyz⟩ := disjoint_of_satisfies_lambdaThreePrime h
  have heq := eq_compl_inter_compl_of_satisfies_lambdaThreePrime h
  rw [AndTheory.satisfies_iff] at h
  have hle (a b : V) (hm : AndSentence.cardGe (.raw a) (.raw b) ∈ lambdaThreePrime x y z) :
      (f b).ncard ≤ (f a).ncard := by simpa using h _ hm
  have hmem := @mem_lambdaThreePrime_iff V x y z
  have h1 := hle x y (by simp [hmem]); have h2 := hle y x (by simp [hmem])
  have h3 := hle y z (by simp [hmem]); have h4 := hle z y (by simp [hmem])
  have huniv : (f x ∪ f z) ∪ f y = Set.univ := by
    rw [heq, ← Set.compl_union, Set.union_compl_self]
  have hcard_univ : Nat.card M = ((f x ∪ f z) ∪ f y).ncard := by rw [huniv, Set.ncard_univ]
  rw [Set.ncard_union_eq (Disjoint.union_left hxy hyz.symm) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hxz (Set.toFinite _) (Set.toFinite _)] at hcard_univ; omega

/-- For pairwise distinct `x`, `y`, `z`, `andSpectrum (lambdaThreePrime x y z)` is
`{3k | k ∈ ℕ+}`. -/
theorem spectrum_lambdaThreePrime {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    andSpectrum (lambdaThreePrime x y z) = {n : ℕ+ | 3 ∣ (n : ℕ)} := by
  classical
  ext n; rw [mem_andSpectrum_iff_satisfiableOn_fin, AndTheory.satisfiableOn_iff]
  refine ⟨fun ⟨_, f, hf⟩ => ⟨(f y).ncard, by
    simpa using ncard_univ_eq_three_mul_of_satisfies_lambdaThreePrime hf⟩, fun ⟨k, hk⟩ => ?_⟩
  obtain ⟨hp0, hp1, hp2, ⟨h01, h02, h12⟩, _, hinter⟩ := threePart_props hk.symm
  let f : V → Set (Fin n) := fun v =>
    if v = x then seg n 0 k else if v = y then seg n k (2 * k)
    else if v = z then seg n (2 * k) (3 * k) else ∅
  refine ⟨inferInstance, f, (AndTheory.satisfies_iff _ _).mpr fun φ hφ => ?_⟩
  rcases mem_lambdaThreePrime_iff.mp hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [f, hxy.symm, hxz.symm, hyz.symm, h01, h02, h12, hp0, hp1, hp2, ← hinter]

/-- The positive multiples of `3` form an $\wedge$-noun spectrum. -/
theorem isAndSpectrum_threeMul : IsAndSpectrum {n : ℕ+ | 3 ∣ (n : ℕ)} :=
  ⟨lambdaThreePrime 0 1 2, spectrum_lambdaThreePrime (by decide) (by decide) (by decide)⟩

/-- Translate an $\vee$-noun into an $\wedge$-noun via $x \vee y \mapsto \overline{\bar x \wedge
\bar y}$ (Section 5.1, footnote 3). -/
@[expose] def OrNoun.toAndNoun : OrNoun V → AndNoun V
  | .raw v => .raw v
  | .compl x => .compl x.toAndNoun
  | .or x y => .compl (.and (.compl x.toAndNoun) (.compl y.toAndNoun))
@[simp] theorem OrNoun.toAndNoun_raw (v : V) : (OrNoun.raw v).toAndNoun = AndNoun.raw v := rfl
@[simp] theorem OrNoun.toAndNoun_compl (x : OrNoun V) :
    (OrNoun.compl x).toAndNoun = AndNoun.compl x.toAndNoun := rfl
@[simp] theorem OrNoun.toAndNoun_or (x y : OrNoun V) :
    (OrNoun.or x y).toAndNoun = .compl (.and (.compl x.toAndNoun) (.compl y.toAndNoun)) := rfl

/-- Translate an $\wedge$-noun into an $\vee$-noun via $x \wedge y \mapsto \overline{\bar x \vee
\bar y}$ (Section 5.1, footnote 3). -/
@[expose] def AndNoun.toOrNoun : AndNoun V → OrNoun V
  | .raw v => .raw v
  | .compl x => .compl x.toOrNoun
  | .and x y => .compl (.or (.compl x.toOrNoun) (.compl y.toOrNoun))
@[simp] theorem AndNoun.toOrNoun_raw (v : V) : (AndNoun.raw v).toOrNoun = OrNoun.raw v := rfl
@[simp] theorem AndNoun.toOrNoun_compl (x : AndNoun V) :
    (AndNoun.compl x).toOrNoun = OrNoun.compl x.toOrNoun := rfl
@[simp] theorem AndNoun.toOrNoun_and (x y : AndNoun V) :
    (AndNoun.and x y).toOrNoun = .compl (.or (.compl x.toOrNoun) (.compl y.toOrNoun)) := rfl

/-- Translation from $\vee$-nouns to $\wedge$-nouns preserves evaluation (footnote 3). -/
@[simp] theorem OrNoun.eval_toAndNoun (f : V → Set M) (x : OrNoun V) :
    AndNoun.eval f x.toAndNoun = OrNoun.eval f x := by
  induction x with
  | raw _ => rfl
  | compl _ ih => simp [ih]
  | or _ _ ih1 ih2 =>
    simp only [toAndNoun_or, AndNoun.eval_compl, AndNoun.eval_and, ih1, ih2, eval_or]
    rw [← Set.compl_union, compl_compl]

/-- Translation from $\wedge$-nouns to $\vee$-nouns preserves evaluation (footnote 3). -/
@[simp] theorem AndNoun.eval_toOrNoun (f : V → Set M) (x : AndNoun V) :
    OrNoun.eval f x.toOrNoun = AndNoun.eval f x := by
  induction x with
  | raw _ => rfl
  | compl _ ih => simp [ih]
  | and _ _ ih1 ih2 =>
    simp only [toOrNoun_and, OrNoun.eval_compl, OrNoun.eval_or, ih1, ih2, eval_and]
    rw [← Set.compl_inter, compl_compl]

/-- Footnote 3 semantic equivalence: $I(x \vee y) = I(\overline{\bar x \wedge \bar y})$. -/
theorem OrNoun.eval_or_eq_compl_and_compl (f : V → Set M) (x y : OrNoun V) :
    OrNoun.eval f (.or x y) =
      AndNoun.eval f (.compl (.and (.compl x.toAndNoun) (.compl y.toAndNoun))) :=
  (OrNoun.eval_toAndNoun f (.or x y)).symm

/-- Dual semantic equivalence: $I(x \wedge y) = I(\overline{\bar x \vee \bar y})$. -/
theorem AndNoun.eval_and_eq_compl_or_compl (f : V → Set M) (x y : AndNoun V) :
    AndNoun.eval f (.and x y) =
      OrNoun.eval f (.compl (.or (.compl x.toOrNoun) (.compl y.toOrNoun))) :=
  (AndNoun.eval_toOrNoun f (.and x y)).symm

/-- Translate an $\vee$-sentence to an $\wedge$-sentence. -/
@[expose] def OrSentence.toAndSentence : OrSentence V → AndSentence V
  | .all x y => .all x.toAndNoun y.toAndNoun
  | .some x y => .some x.toAndNoun y.toAndNoun
  | .cardGe x y => .cardGe x.toAndNoun y.toAndNoun
  | .cardGt x y => .cardGt x.toAndNoun y.toAndNoun
@[simp] theorem OrSentence.satisfies_toAndSentence (f : V → Set M) (φ : OrSentence V) :
    φ.toAndSentence.Satisfies f ↔ φ.Satisfies f := by cases φ <;> simp [toAndSentence]

/-- Translate an $\wedge$-sentence to an $\vee$-sentence. -/
@[expose] def AndSentence.toOrSentence : AndSentence V → OrSentence V
  | .all x y => .all x.toOrNoun y.toOrNoun
  | .some x y => .some x.toOrNoun y.toOrNoun
  | .cardGe x y => .cardGe x.toOrNoun y.toOrNoun
  | .cardGt x y => .cardGt x.toOrNoun y.toOrNoun
@[simp] theorem AndSentence.satisfies_toOrSentence (f : V → Set M) (φ : AndSentence V) :
    φ.toOrSentence.Satisfies f ↔ φ.Satisfies f := by cases φ <;> simp [toOrSentence]

/-- Translate an $\vee$-theory into an $\wedge$-theory. -/
def OrTheory.toAndTheory (Γ : OrTheory V) : AndTheory V := OrSentence.toAndSentence '' Γ
theorem OrTheory.toAndTheory_def (Γ : OrTheory V) :
    Γ.toAndTheory = OrSentence.toAndSentence '' Γ := by ext ψ; exact Iff.rfl
@[simp] theorem mem_toAndTheory_iff {Γ : OrTheory V} {ψ : AndSentence V} :
    ψ ∈ Γ.toAndTheory ↔ ∃ φ ∈ Γ, φ.toAndSentence = ψ := Iff.rfl

/-- Translate an $\wedge$-theory into an $\vee$-theory. -/
def AndTheory.toOrTheory (Γ : AndTheory V) : OrTheory V := AndSentence.toOrSentence '' Γ
theorem AndTheory.toOrTheory_def (Γ : AndTheory V) :
    Γ.toOrTheory = AndSentence.toOrSentence '' Γ := by ext ψ; exact Iff.rfl
@[simp] theorem mem_toOrTheory_iff {Γ : AndTheory V} {ψ : OrSentence V} :
    ψ ∈ Γ.toOrTheory ↔ ∃ φ ∈ Γ, φ.toOrSentence = ψ := Iff.rfl

/-- Translation from $\vee$-theories to $\wedge$-theories preserves satisfaction. -/
theorem OrTheory.satisfies_toAndTheory (f : V → Set M) (Γ : OrTheory V) :
    Γ.toAndTheory.Satisfies f ↔ Γ.Satisfies f := by
  simp only [AndTheory.satisfies_iff, OrTheory.satisfies_iff, mem_toAndTheory_iff]
  exact ⟨fun h φ hφ => (OrSentence.satisfies_toAndSentence f φ).mp (h _ ⟨φ, hφ, rfl⟩),
    fun h _ ⟨φ, hφ, hEq⟩ => hEq ▸ (OrSentence.satisfies_toAndSentence f φ).mpr (h φ hφ)⟩

/-- Translation from $\wedge$-theories to $\vee$-theories preserves satisfaction. -/
theorem AndTheory.satisfies_toOrTheory (f : V → Set M) (Γ : AndTheory V) :
    Γ.toOrTheory.Satisfies f ↔ Γ.Satisfies f := by
  simp only [OrTheory.satisfies_iff, AndTheory.satisfies_iff, mem_toOrTheory_iff]
  exact ⟨fun h φ hφ => (AndSentence.satisfies_toOrSentence f φ).mp (h _ ⟨φ, hφ, rfl⟩),
    fun h _ ⟨φ, hφ, hEq⟩ => hEq ▸ (AndSentence.satisfies_toOrSentence f φ).mpr (h φ hφ)⟩

/-- `OrTheory.toAndTheory` preserves spectra. -/
theorem andSpectrum_toAndTheory (Γ : OrTheory V) : andSpectrum Γ.toAndTheory = orSpectrum Γ := by
  ext n; simp only [mem_andSpectrum_iff, mem_orSpectrum_iff, AndTheory.satisfiableOn_iff,
    OrTheory.satisfiableOn_iff, OrTheory.satisfies_toAndTheory]

/-- `AndTheory.toOrTheory` preserves spectra. -/
theorem orSpectrum_toOrTheory (Γ : AndTheory V) : orSpectrum Γ.toOrTheory = andSpectrum Γ := by
  ext n; simp only [mem_orSpectrum_iff, mem_andSpectrum_iff, OrTheory.satisfiableOn_iff,
    AndTheory.satisfiableOn_iff, AndTheory.satisfies_toOrTheory]

/-- The $\vee$-noun and $\wedge$-noun extensions realize the exact same spectra (footnote 3). -/
theorem isOrSpectrum_iff_isAndSpectrum (U : Set ℕ+) : IsOrSpectrum U ↔ IsAndSpectrum U :=
  ⟨fun ⟨Γ, h⟩ => ⟨Γ.toAndTheory, by rw [andSpectrum_toAndTheory, h]⟩,
   fun ⟨Γ, h⟩ => ⟨Γ.toOrTheory, by rw [orSpectrum_toOrTheory, h]⟩⟩

/-! ### Section 5.2: The $\{\forall, \exists\}$-Fragment -/

/-- A sentence belongs to the $\{\forall, \exists\}$-fragment (`IsPureSyllogistic`) iff it uses
only `all` or `some` (omitting cardinality comparisons). -/
def Sentence.IsPureSyllogistic : Sentence V → Prop
  | .all _ _ => True
  | .some _ _ => True
  | .cardGe _ _ => False
  | .cardGt _ _ => False
@[simp] theorem Sentence.isPureSyllogistic_all (x y : Noun V) :
    (Sentence.all x y).IsPureSyllogistic := trivial
@[simp] theorem Sentence.isPureSyllogistic_some (x y : Noun V) :
    (Sentence.some x y).IsPureSyllogistic := trivial
@[simp] theorem Sentence.not_isPureSyllogistic_cardGe (x y : Noun V) :
    ¬ (Sentence.cardGe x y).IsPureSyllogistic := id
@[simp] theorem Sentence.not_isPureSyllogistic_cardGt (x y : Noun V) :
    ¬ (Sentence.cardGt x y).IsPureSyllogistic := id
theorem Sentence.isPureSyllogistic_iff (φ : Sentence V) :
    φ.IsPureSyllogistic ↔ (∃ x y, φ = .all x y) ∨ (∃ x y, φ = .some x y) := by
  cases φ <;> simp

/-- A theory belongs to the $\{\forall, \exists\}$-fragment iff all its sentences do. -/
def Theory.IsPureSyllogistic (Γ : Theory V) : Prop := ∀ φ ∈ Γ, φ.IsPureSyllogistic
theorem Theory.isPureSyllogistic_iff {Γ : Theory V} :
    Γ.IsPureSyllogistic ↔ ∀ φ ∈ Γ, φ.IsPureSyllogistic := Iff.rfl

/-- Extend an interpretation `I` on `M` to `M ⊕ Unit` by letting `Sum.inr ()` mimic `a : M`:
`I'(x) = I(x) ∪ {a'}` when `a ∈ I(x)` and `I'(x) = I(x)` otherwise (Section 5.2). -/
@[expose] def Interpretation.extendOne (I : Interpretation V M) (a : M) :
    Interpretation V (M ⊕ Unit) where
  toFun x := Sum.inl '' I x ∪ {z | a ∈ I x ∧ z = Sum.inr ()}
  finite := by have _ := I.finite; infer_instance
  compl_raw v := by ext z; rcases z with b | ⟨⟩ <;> simp [I.apply_compl_raw]
theorem Interpretation.extendOne_apply (I : Interpretation V M) (a : M) (x : Noun V) :
    I.extendOne a x = Sum.inl '' I x ∪ {z | a ∈ I x ∧ z = Sum.inr ()} := rfl
@[simp] theorem Interpretation.extendOne_apply_of_mem {I : Interpretation V M} {a : M}
    {x : Noun V} (ha : a ∈ I x) : I.extendOne a x = Sum.inl '' I x ∪ {Sum.inr ()} := by
  ext z; simp [Interpretation.extendOne_apply, ha]
@[simp] theorem Interpretation.extendOne_apply_of_notMem {I : Interpretation V M} {a : M}
    {x : Noun V} (ha : a ∉ I x) : I.extendOne a x = Sum.inl '' I x := by
  ext z; simp [Interpretation.extendOne_apply, ha]

/-- Extending a model by one mimicking element preserves every pure syllogistic sentence. -/
theorem Sentence.satisfies_extendOne_of_isPureSyllogistic (I : Interpretation V M) (a : M)
    {φ : Sentence V} (hφ : φ.IsPureSyllogistic) :
    φ.Satisfies I → φ.Satisfies (I.extendOne a) := by
  cases φ with
  | all x y =>
    simp only [Sentence.satisfies_all, Interpretation.extendOne_apply]
    rintro hsub z (⟨b, hb, rfl⟩ | ⟨ha, rfl⟩)
    exacts [Or.inl ⟨b, hsub hb, rfl⟩, Or.inr ⟨hsub ha, rfl⟩]
  | some x y =>
    simp only [Sentence.satisfies_some, Interpretation.extendOne_apply]
    rintro ⟨b, hbx, hby⟩; exact ⟨Sum.inl b, Or.inl ⟨b, hbx, rfl⟩, Or.inl ⟨b, hby, rfl⟩⟩
  | cardGe _ _ | cardGt _ _ => exact False.elim hφ

/-- Extending a model by one mimicking element preserves any pure syllogistic theory. -/
theorem Theory.satisfies_extendOne_of_isPureSyllogistic {I : Interpretation V M} (a : M)
    {Γ : Theory V} (hΓ : Γ.IsPureSyllogistic) (hI : Γ.Satisfies I) :
    Γ.Satisfies (I.extendOne a) := by
  rw [Theory.satisfies_iff] at hI ⊢
  exact fun φ hφ => Sentence.satisfies_extendOne_of_isPureSyllogistic I a (hΓ φ hφ) (hI φ hφ)

/-- The spectrum of any $\{\forall, \exists\}$-theory is closed under `+ 1` (Section 5.2). -/
theorem spectrum_add_one_of_isPureSyllogistic {Γ : Theory V} (hΓ : Γ.IsPureSyllogistic)
    {n : ℕ+} (hn : n ∈ spectrum Γ) : n + 1 ∈ spectrum Γ := by
  rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff] at hn
  obtain ⟨I, hI⟩ := hn
  have hsat := Theory.satisfies_extendOne_of_isPureSyllogistic ⟨0, n.pos⟩ hΓ hI
  exact (mem_spectrum_iff_exists_type Γ (n + 1)).mpr
    ⟨Fin n ⊕ Unit, by simp, Theory.satisfiableOn_iff.mpr ⟨I.extendOne ⟨0, n.pos⟩, hsat⟩⟩

/-- The spectrum of any $\{\forall, \exists\}$-theory is upward closed. -/
theorem spectrum_mono_of_isPureSyllogistic {Γ : Theory V} (hΓ : Γ.IsPureSyllogistic)
    {n m : ℕ+} (hn : n ∈ spectrum Γ) (hnm : n ≤ m) : m ∈ spectrum Γ := by
  have hnat : ∀ k : ℕ, (n : ℕ) ≤ k → ∀ hk : 0 < k, (⟨k, hk⟩ : ℕ+) ∈ spectrum Γ := by
    intro k hle; induction hle with
    | refl => intro hk; rw [show (⟨(n : ℕ), hk⟩ : ℕ+) = n from rfl]; exact hn
    | step hle ih =>
      intro hk
      have hpos : 0 < _ := Nat.lt_of_lt_of_le n.pos hle
      rw [show (⟨_ + 1, hk⟩ : ℕ+) = ⟨_, hpos⟩ + 1 from rfl]
      exact spectrum_add_one_of_isPureSyllogistic hΓ (ih hpos)
  exact hnat m ((PNat.coe_le_coe n m).mpr hnm) m.pos

/-- Every spectrum of a $\{\forall, \exists\}$-theory is either `∅` or a tail `T_k` (Section 5.2).
-/
theorem spectrum_eq_empty_or_tail_of_isPureSyllogistic {Γ : Theory V}
    (hΓ : Γ.IsPureSyllogistic) :
    spectrum Γ = ∅ ∨ ∃ k : ℕ+, spectrum Γ = tailSpectrum k := by
  classical
  by_cases hne : (spectrum Γ).Nonempty
  · right
    let S : Set ℕ := {k : ℕ | ∃ p ∈ spectrum Γ, (p : ℕ) = k}
    have hS : ∃ k, k ∈ S := by obtain ⟨p, hp⟩ := hne; exact ⟨(p : ℕ), p, hp, rfl⟩
    obtain ⟨k, hk_mem, hk_eq⟩ := Nat.find_spec hS
    refine ⟨k, ?_⟩; ext m; rw [mem_tailSpectrum]
    refine ⟨fun hm => ?_, fun hkm => spectrum_mono_of_isPureSyllogistic hΓ hk_mem hkm⟩
    have hle : Nat.find hS ≤ (m : ℕ) := Nat.find_min' hS ⟨m, hm, rfl⟩
    rw [← hk_eq] at hle; exact (PNat.coe_le_coe k m).mp hle
  · left; exact Set.not_nonempty_iff_eq_empty.mp hne

/-- The empty spectrum is realized by the pure syllogistic theory `{\exists(0, \bar 0)}`. -/
theorem exists_isPureSyllogistic_spectrum_eq_empty :
    ∃ Γ : Theory ℕ, Γ.IsPureSyllogistic ∧ Γ.Finite ∧ spectrum Γ = ∅ := by
  refine ⟨{.some (.raw 0) (.compl 0)}, ?_, Set.finite_singleton _, ?_⟩
  · intro φ hφ; rw [Set.mem_singleton_iff] at hφ; subst hφ; simp
  · ext n; rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff]
    simp only [Set.mem_empty_iff_false, iff_false, not_exists]
    intro I hI; have h := (Theory.satisfies_iff I _).mp hI _ (Set.mem_singleton _); simp at h

/-- A pure syllogistic finite theory enforcing cardinality at least `k`. -/
def pureTailTheory (k : ℕ+) : Theory ℕ :=
  {φ | ∃ i < (k : ℕ), φ = .some (.raw i) (.raw i)} ∪
    {φ | ∃ i < (k : ℕ), ∃ j < (k : ℕ), i < j ∧ φ = .all (.raw i) (.compl j)}
theorem pureTailTheory_isPureSyllogistic (k : ℕ+) : (pureTailTheory k).IsPureSyllogistic := by
  rintro φ (⟨i, _, rfl⟩ | ⟨i, _, j, _, _, rfl⟩) <;> simp
theorem pureTailTheory_finite (k : ℕ+) : (pureTailTheory k).Finite := by
  refine Set.Finite.union ?_ ?_
  · exact ((Set.finite_lt_nat k).image fun i => Sentence.some (.raw i) (.raw i)).subset
      fun _ ⟨i, hi, heq⟩ => ⟨i, hi, heq.symm⟩
  · exact (((Set.finite_lt_nat k).prod (Set.finite_lt_nat k)).image
      fun p => Sentence.all (.raw p.1) (.compl p.2)).subset
      fun _ ⟨i, hi, j, hj, _, heq⟩ => ⟨(i, j), ⟨hi, hj⟩, heq.symm⟩

/-- The spectrum of `pureTailTheory k` is `tailSpectrum k`. -/
theorem spectrum_pureTailTheory (k : ℕ+) :
    spectrum (pureTailTheory k) = tailSpectrum k := by
  classical
  ext n; rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff, mem_tailSpectrum]
  constructor
  · rintro ⟨I, hI⟩; rw [Theory.satisfies_iff] at hI
    have hne (i : Fin k) : (I (.raw i.1)).Nonempty := by simpa using hI _ (Or.inl ⟨i.1, i.2, rfl⟩)
    have hdisj {i j : Fin k} (hij : i < j) : Disjoint (I (.raw i.1)) (I (.raw j.1)) := by
      have hall : I (.raw i.1) ⊆ I (.compl j.1) := by
        simpa using hI _ (Or.inr ⟨i.1, i.2, j.1, j.2, hij, rfl⟩)
      rw [I.apply_compl_raw] at hall; exact Set.subset_compl_iff_disjoint_right.mp hall
    let g : Fin k → Fin n := fun i => (hne i).some
    have hg_inj : Function.Injective g := fun i j hij => by
      by_contra hne_ij; rcases lt_or_gt_of_ne hne_ij with h | h
      · exact Set.disjoint_left.mp (hdisj h) (by simpa [g, hij] using (hne i).some_mem)
          (hne j).some_mem
      · exact Set.disjoint_left.mp (hdisj h) (by simpa [g, ← hij] using (hne j).some_mem)
          (hne i).some_mem
    simpa [Fintype.card_fin, PNat.coe_le_coe] using Fintype.card_le_of_injective g hg_inj
  · intro hkn
    have hkn' : (k : ℕ) ≤ (n : ℕ) := (PNat.coe_le_coe k n).mpr hkn
    let I : Interpretation ℕ (Fin n) := Interpretation.ofRaw fun v =>
      if h : v < (k : ℕ) then {⟨v, lt_of_lt_of_le h hkn'⟩} else ∅
    refine ⟨I, (Theory.satisfies_iff _ _).mpr ?_⟩
    rintro φ (⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, hij, rfl⟩)
    · simp [I, hi]
    · rw [Sentence.satisfies_all, I.apply_compl_raw]; intro z hzi hzj
      simp only [I, Interpretation.ofRaw_raw, hi, hj, ↓reduceDIte, Set.mem_singleton_iff]
        at hzi hzj
      exact absurd (Fin.mk.inj (hzi.symm.trans hzj)) (Nat.ne_of_lt hij)

/-- Every eventual tail `tailSpectrum k` is realized by a pure syllogistic theory (Section 5.2).
-/
theorem exists_isPureSyllogistic_spectrum_eq_tailSpectrum (k : ℕ+) :
    ∃ Γ : Theory ℕ, Γ.IsPureSyllogistic ∧ Γ.Finite ∧ spectrum Γ = tailSpectrum k :=
  ⟨pureTailTheory k, pureTailTheory_isPureSyllogistic k, pureTailTheory_finite k,
    spectrum_pureTailTheory k⟩

end SyllogisticExtensions

/-! ### Section 5.4: Complete Diagrams and Elementary Embeddings -/

section CompleteDiagrams

universe u v w w'

open FirstOrder Language

/-- The complete diagram $CDiag(\mathfrak{M})$ of a first-order $\mathcal{L}$-structure
$\mathfrak{M}$ is the set of all $\mathcal{L}_M$-sentences satisfied by the canonical expansion
$\mathfrak{M}_M$ (Definition 5.1). -/
def completeDiagram (L : FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M] :
    L[[M]].Theory := L.elementaryDiagram M
theorem completeDiagram_def (L : FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M] :
    completeDiagram L M = L.elementaryDiagram M := by rw [completeDiagram]

/-- Membership characterization of `completeDiagram` (Definition 5.1). -/
@[simp] theorem mem_completeDiagram_iff {L : FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {φ : L[[M]].Sentence} : φ ∈ completeDiagram L M ↔ M ⊨ φ := by
  rw [completeDiagram_def, elementaryDiagram, mem_completeTheory]

/-- Theorem 5.2 (map form): $\mathfrak{M}$ admits an elementary embedding into $\mathfrak{N}$ iff
there is an interpretation `c : M → N` of the constants `M` under which `N` models
`completeDiagram L M`. -/
theorem nonempty_elementaryEmbedding_iff_exists_map_models_completeDiagram
    (L : FirstOrder.Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    Nonempty (M ↪ₑ[L] N) ↔
      ∃ c : M → N,
        @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
          (completeDiagram L M) := by
  simp only [completeDiagram_def]
  exact (Equiv.nonempty_congr (ElementaryEmbedding.equivModelsElementaryDiagram L M N)).trans
    nonempty_subtype

/-- Theorem 5.2 (expansion form): $\mathfrak{M}$ admits an elementary embedding into $\mathfrak{N}$
iff there is an $\mathcal{L}_M$-expansion of $\mathfrak{N}$ modeling `completeDiagram L M`. -/
theorem nonempty_elementaryEmbedding_iff_exists_expansion_models_completeDiagram
    (L : FirstOrder.Language.{u, v}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    Nonempty (M ↪ₑ[L] N) ↔
      ∃ (inst : L[[M]].Structure N),
        @LHom.IsExpansionOn L L[[M]] (L.lhomWithConstants M) N _ inst ∧
        @Theory.Model L[[M]] N inst (completeDiagram L M) := by
  refine ⟨fun h => ?_, fun ⟨inst, hexp, hmod⟩ => ?_⟩
  · obtain ⟨c, hc⟩ :=
      (nonempty_elementaryEmbedding_iff_exists_map_models_completeDiagram L M N).mp h
    let _ : (constantsOn M).Structure N := constantsOn.structure c
    exact ⟨withConstantsStructure L M, L.withConstants_expansion M, hc⟩
  · let _ : L[[M]].Structure N := inst; have _ : (lhomWithConstants L M).IsExpansionOn N := hexp
    have _ : N ⊨ L.elementaryDiagram M := by rw [← completeDiagram_def L M]; exact hmod
    exact ⟨ElementaryEmbedding.ofModelsElementaryDiagram L M N⟩

end CompleteDiagrams

end Papers.arxiv_2609_24902
