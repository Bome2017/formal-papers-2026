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

public import Papers.arxiv_2609_24902.Defs

import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Properties of $S^\dagger(\mathrm{card})$-Spectra

This module develops closure properties and counterexamples for
$S^\dagger(\mathrm{card})$-spectra: closure under intersection via variable renaming, disjoint union
of finite models and closure under addition, non-representability of the positive odd integers, and
examples showing that syntactic negation of theories does not complement spectra.

## Main declarations

- `Papers.arxiv_2609_24902.Noun.map`, `Papers.arxiv_2609_24902.Sentence.map`,
  `Papers.arxiv_2609_24902.Theory.map`, `Papers.arxiv_2609_24902.Interpretation.precomp`:
  variable renaming and pullback of interpretations.
- `Papers.arxiv_2609_24902.spectrum_map_of_injective`,
  `Papers.arxiv_2609_24902.spectrum_union_of_disjoint_range`,
  `Papers.arxiv_2609_24902.IsSpectrum.inter`: invariance under injective renaming and closure
  of spectra under intersection.
- `Papers.arxiv_2609_24902.Interpretation.sum`,
  `Papers.arxiv_2609_24902.Theory.Satisfies.sum`: disjoint union of interpretations.
- `Papers.arxiv_2609_24902.spectrum_add_closed`, `Papers.arxiv_2609_24902.IsSpectrum.add`,
  `Papers.arxiv_2609_24902.not_isSpectrum_odd`: closure of spectra under addition and failure of
  the odd positive integers to form a spectrum.
- `Papers.arxiv_2609_24902.theorySemNeg`, `Papers.arxiv_2609_24902.notMem_spectrum_iff`,
  `Papers.arxiv_2609_24902.mem_spectrum_theorySemNeg_iff`,
  `Papers.arxiv_2609_24902.exists_isSpectrum_not_isSpectrum_compl`: theory-level semantic
  negation, quantifier-order comparison, concrete examples, and failure of complement closure.

## Source correspondence

Formalizes `Jiang_Finite_Spectra.tex` (`arXiv:2609.24902v1`), Section 3.2 (Lemmas 3.6–3.8,
Corollary 3.9, and Remark 3.10).
-/

public section

namespace Papers.arxiv_2609_24902

/-! ### Variable Renaming and Intersection of Spectra -/

/-- Rename raw variables in a noun along `f : V → W`. -/
@[expose] def Noun.map {V W : Type*} (f : V → W) : Noun V → Noun W
  | .raw v => .raw (f v)
  | .compl v => .compl (f v)

@[simp]
theorem Noun.map_raw {V W : Type*} (f : V → W) (v : V) :
    (Noun.raw v).map f = Noun.raw (f v) :=
  rfl

@[simp]
theorem Noun.map_compl {V W : Type*} (f : V → W) (v : V) :
    (Noun.compl v).map f = Noun.compl (f v) :=
  rfl

@[simp]
theorem Noun.map_bar {V W : Type*} (f : V → W) (x : Noun V) :
    (x.map f).bar = x.bar.map f := by
  cases x <;> rfl

@[simp]
theorem Noun.map_id {V : Type*} (x : Noun V) : x.map id = x := by
  cases x <;> rfl

theorem Noun.map_comp {U V W : Type*} (g : V → W) (f : U → V) (x : Noun U) :
    (x.map f).map g = x.map (g ∘ f) := by
  cases x <;> rfl

theorem Noun.map_injective {V W : Type*} {f : V → W} (hf : Function.Injective f) :
    Function.Injective (Noun.map f) := by
  rintro (a | a) (b | b) h
  · exact congrArg Noun.raw (hf (Noun.raw.inj h))
  · cases h
  · cases h
  · exact congrArg Noun.compl (hf (Noun.compl.inj h))

/-- Rename raw variables in a sentence along `f : V → W`. -/
@[expose] def Sentence.map {V W : Type*} (f : V → W) : Sentence V → Sentence W
  | .all x y => .all (x.map f) (y.map f)
  | .some x y => .some (x.map f) (y.map f)
  | .cardGe x y => .cardGe (x.map f) (y.map f)
  | .cardGt x y => .cardGt (x.map f) (y.map f)

@[simp]
theorem Sentence.map_all {V W : Type*} (f : V → W) (x y : Noun V) :
    (Sentence.all x y).map f = Sentence.all (x.map f) (y.map f) :=
  rfl

@[simp]
theorem Sentence.map_some {V W : Type*} (f : V → W) (x y : Noun V) :
    (Sentence.some x y).map f = Sentence.some (x.map f) (y.map f) :=
  rfl

@[simp]
theorem Sentence.map_cardGe {V W : Type*} (f : V → W) (x y : Noun V) :
    (Sentence.cardGe x y).map f = Sentence.cardGe (x.map f) (y.map f) :=
  rfl

@[simp]
theorem Sentence.map_cardGt {V W : Type*} (f : V → W) (x y : Noun V) :
    (Sentence.cardGt x y).map f = Sentence.cardGt (x.map f) (y.map f) :=
  rfl

@[simp]
theorem Sentence.map_semNeg {V W : Type*} (f : V → W) (φ : Sentence V) :
    φ.semNeg.map f = (φ.map f).semNeg := by
  cases φ <;> simp

@[simp]
theorem Sentence.map_id {V : Type*} (φ : Sentence V) : φ.map id = φ := by
  cases φ <;> simp

theorem Sentence.map_comp {U V W : Type*} (g : V → W) (f : U → V) (φ : Sentence U) :
    (φ.map f).map g = φ.map (g ∘ f) := by
  cases φ <;> simp [Noun.map_comp]

theorem Sentence.map_injective {V W : Type*} {f : V → W} (hf : Function.Injective f) :
    Function.Injective (Sentence.map f) := by
  have hinj := Noun.map_injective hf
  intro φ ψ h
  cases φ <;> cases ψ <;> first
    | cases h
    | (injection h with h₁ h₂; exact congrArg₂ _ (hinj h₁) (hinj h₂))

/-- Rename raw variables throughout a theory along `f : V → W`. -/
def Theory.map {V W : Type*} (f : V → W) (Γ : Theory V) : Theory W :=
  Sentence.map f '' Γ

theorem Theory.map_def {V W : Type*} (f : V → W) (Γ : Theory V) :
    Theory.map f Γ = Sentence.map f '' Γ := by
  ext ψ
  exact Iff.rfl

@[simp]
theorem mem_theoryMap_iff {V W : Type*} (f : V → W) (Γ : Theory V) (ψ : Sentence W) :
    ψ ∈ Theory.map f Γ ↔ ∃ φ ∈ Γ, φ.map f = ψ :=
  Iff.rfl

theorem Theory.mem_map_of_injective {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (Γ : Theory V) (φ : Sentence V) :
    φ.map f ∈ Theory.map f Γ ↔ φ ∈ Γ :=
  (Sentence.map_injective hf).mem_set_image

/-- Pull back an interpretation on `W` along a variable-renaming map `f : V → W`. -/
@[expose] def Interpretation.precomp {V W M : Type*} (f : V → W) (I : Interpretation W M) :
    Interpretation V M where
  toFun x := I (x.map f)
  finite := I.finite
  compl_raw v := I.compl_raw (f v)

@[simp]
theorem Interpretation.precomp_apply {V W M : Type*} (f : V → W) (I : Interpretation W M)
    (x : Noun V) :
    I.precomp f x = I (x.map f) :=
  rfl

/-- Satisfaction of a renamed sentence reduces to satisfaction in the pulled-back
interpretation. -/
theorem Sentence.satisfies_map_iff {V W M : Type*} (f : V → W) (I : Interpretation W M)
    (φ : Sentence V) :
    (φ.map f).Satisfies I ↔ φ.Satisfies (I.precomp f) := by
  cases φ <;> simp

/-- Satisfaction of a renamed theory reduces to satisfaction in the pulled-back interpretation. -/
theorem Theory.satisfies_map_iff {V W M : Type*} (f : V → W) (I : Interpretation W M)
    (Γ : Theory V) :
    (Theory.map f Γ).Satisfies I ↔ Γ.Satisfies (I.precomp f) := by
  simp only [Theory.satisfies_iff, mem_theoryMap_iff]
  constructor
  · intro h φ hφ
    exact (Sentence.satisfies_map_iff f I φ).mp (h (φ.map f) ⟨φ, hφ, rfl⟩)
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact (Sentence.satisfies_map_iff f I φ).mpr (h φ hφ)

/-- Satisfaction of a union of theories is the conjunction of satisfaction of the two parts. -/
theorem Theory.satisfies_union_iff {V M : Type*} (I : Interpretation V M) (Γ₁ Γ₂ : Theory V) :
    (Γ₁ ∪ Γ₂).Satisfies I ↔ Γ₁.Satisfies I ∧ Γ₂.Satisfies I := by
  simp only [Theory.satisfies_iff, Set.mem_union]
  exact ⟨fun h => ⟨fun φ hφ => h φ (Or.inl hφ), fun φ hφ => h φ (Or.inr hφ)⟩,
    fun ⟨h₁, h₂⟩ φ hφ => hφ.elim (h₁ φ) (h₂ φ)⟩

/-- Uniform injective variable renaming preserves the spectrum of a theory (Lemma 3.6). -/
theorem spectrum_map_of_injective {V W : Type*} {f : V → W} (hf : Function.Injective f)
    (Γ : Theory V) :
    spectrum (Theory.map f Γ) = spectrum Γ := by
  classical
  ext n
  simp only [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff]
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨I.precomp f, (Theory.satisfies_map_iff f I Γ).mp hI⟩
  · rintro ⟨I, hI⟩
    let g : W → Set (Fin n) :=
      fun w => if h : ∃ v, f v = w then I (.raw (Classical.choose h)) else ∅
    let J : Interpretation W (Fin n) := Interpretation.ofRaw g
    have hpre : J.precomp f = I := by
      ext x
      cases x with
      | raw v =>
        have hv : ∃ v', f v' = f v := ⟨v, rfl⟩
        have hch : Classical.choose hv = v := hf (Classical.choose_spec hv)
        simp [J, g, hv, hch]
      | compl v =>
        have hv : ∃ v', f v' = f v := ⟨v, rfl⟩
        have hch : Classical.choose hv = v := hf (Classical.choose_spec hv)
        simp [J, g, hv, hch, I.apply_compl_raw]
    refine ⟨J, (Theory.satisfies_map_iff f J Γ).mpr ?_⟩
    simpa [hpre] using hI

/-- Combining two theories along injective renamings with disjoint ranges yields the intersection
of their spectra (Lemma 3.6). -/
theorem spectrum_union_of_disjoint_range {V₁ V₂ W : Type*} {f₁ : V₁ → W} {f₂ : V₂ → W}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (Γ₁ : Theory V₁) (Γ₂ : Theory V₂) :
    spectrum (Theory.map f₁ Γ₁ ∪ Theory.map f₂ Γ₂) = spectrum Γ₁ ∩ spectrum Γ₂ := by
  classical
  ext n
  simp only [Set.mem_inter_iff, mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff]
  constructor
  · rintro ⟨I, hI⟩
    rw [Theory.satisfies_union_iff, Theory.satisfies_map_iff, Theory.satisfies_map_iff] at hI
    exact ⟨⟨I.precomp f₁, hI.1⟩, ⟨I.precomp f₂, hI.2⟩⟩
  · rintro ⟨⟨I₁, h₁⟩, ⟨I₂, h₂⟩⟩
    let g : W → Set (Fin n) := fun w =>
      if h : ∃ v₁, f₁ v₁ = w then I₁ (.raw (Classical.choose h))
      else if h' : ∃ v₂, f₂ v₂ = w then I₂ (.raw (Classical.choose h'))
      else ∅
    let J : Interpretation W (Fin n) := Interpretation.ofRaw g
    have hpre₁ : J.precomp f₁ = I₁ := by
      ext x
      cases x with
      | raw v =>
        have hv : ∃ v₁, f₁ v₁ = f₁ v := ⟨v, rfl⟩
        have hch : Classical.choose hv = v := hf₁ (Classical.choose_spec hv)
        simp [J, g, hv, hch]
      | compl v =>
        have hv : ∃ v₁, f₁ v₁ = f₁ v := ⟨v, rfl⟩
        have hch : Classical.choose hv = v := hf₁ (Classical.choose_spec hv)
        simp [J, g, hv, hch, I₁.apply_compl_raw]
    have hpre₂ : J.precomp f₂ = I₂ := by
      ext x
      have hnot : ∀ v, ¬ ∃ v₁, f₁ v₁ = f₂ v := by
        rintro v ⟨v₁, hv₁⟩
        exact Set.disjoint_left.mp hdisj ⟨v₁, hv₁⟩ ⟨v, rfl⟩
      cases x with
      | raw v =>
        have hnot' : ¬ ∃ v₁, f₁ v₁ = f₂ v := hnot v
        have hv : ∃ v₂, f₂ v₂ = f₂ v := ⟨v, rfl⟩
        have hch : Classical.choose hv = v := hf₂ (Classical.choose_spec hv)
        simp [J, g, hnot', hv, hch]
      | compl v =>
        have hnot' : ¬ ∃ v₁, f₁ v₁ = f₂ v := hnot v
        have hv : ∃ v₂, f₂ v₂ = f₂ v := ⟨v, rfl⟩
        have hch : Classical.choose hv = v := hf₂ (Classical.choose_spec hv)
        simp [J, g, hnot', hv, hch, I₂.apply_compl_raw]
    refine ⟨J, (Theory.satisfies_union_iff J _ _).mpr ⟨?_, ?_⟩⟩
    · rw [Theory.satisfies_map_iff, hpre₁]
      exact h₁
    · rw [Theory.satisfies_map_iff, hpre₂]
      exact h₂

/-- The intersection of two $S^\dagger(\mathrm{card})$-spectra is a spectrum (Lemma 3.6). -/
theorem IsSpectrum.inter {U₁ U₂ : Set ℕ+} (hU₁ : IsSpectrum U₁) (hU₂ : IsSpectrum U₂) :
    IsSpectrum (U₁ ∩ U₂) := by
  obtain ⟨Γ₁, rfl⟩ := isSpectrum_iff_exists.mp hU₁
  obtain ⟨Γ₂, rfl⟩ := isSpectrum_iff_exists.mp hU₂
  let f₁ : ℕ → ℕ := fun n => 2 * n
  let f₂ : ℕ → ℕ := fun n => 2 * n + 1
  have hf₁ : Function.Injective f₁ := fun a b h => by dsimp [f₁] at h; omega
  have hf₂ : Function.Injective f₂ := fun a b h => by dsimp [f₂] at h; omega
  have hdisj : Disjoint (Set.range f₁) (Set.range f₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    dsimp [f₁, f₂] at h
    omega
  refine isSpectrum_iff_exists.mpr ⟨Theory.map f₁ Γ₁ ∪ Theory.map f₂ Γ₂, ?_⟩
  exact spectrum_union_of_disjoint_range hf₁ hf₂ hdisj Γ₁ Γ₂

/-! ### Disjoint Union of Models and Addition Closure -/

/-- Disjoint union of two finite interpretations `I₁` on `M₁` and `I₂` on `M₂`, carried on
`M₁ ⊕ M₂` via `x ↦ Sum.inl '' I₁ x ∪ Sum.inr '' I₂ x`. -/
@[expose] def Interpretation.sum {V M₁ M₂ : Type*}
    (I₁ : Interpretation V M₁) (I₂ : Interpretation V M₂) :
    Interpretation V (M₁ ⊕ M₂) where
  toFun x := Sum.inl '' I₁ x ∪ Sum.inr '' I₂ x
  finite := by
    have _ := I₁.finite
    have _ := I₂.finite
    exact inferInstance
  compl_raw v := by
    ext z
    cases z with
    | inl a => simp [I₁.apply_compl_raw]
    | inr b => simp [I₂.apply_compl_raw]

@[simp]
theorem Interpretation.sum_apply {V M₁ M₂ : Type*}
    (I₁ : Interpretation V M₁) (I₂ : Interpretation V M₂) (x : Noun V) :
    I₁.sum I₂ x = Sum.inl '' I₁ x ∪ Sum.inr '' I₂ x :=
  rfl

/-- Cardinality of the disjoint union interpretation on any noun is the sum of cardinalities. -/
theorem Interpretation.ncard_sum {V M₁ M₂ : Type*}
    (I₁ : Interpretation V M₁) (I₂ : Interpretation V M₂) (x : Noun V) :
    (I₁.sum I₂ x).ncard = (I₁ x).ncard + (I₂ x).ncard := by
  have _ := I₁.finite
  have _ := I₂.finite
  have hdisj : Disjoint (Sum.inl '' I₁ x) (Sum.inr '' I₂ x) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    cases h
  rw [Interpretation.sum_apply, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- If both `I₁` and `I₂` satisfy a sentence `φ`, then so does `I₁.sum I₂`. -/
theorem Sentence.Satisfies.sum {V M₁ M₂ : Type*} {I₁ : Interpretation V M₁}
    {I₂ : Interpretation V M₂} {φ : Sentence V}
    (h₁ : φ.Satisfies I₁) (h₂ : φ.Satisfies I₂) :
    φ.Satisfies (I₁.sum I₂) := by
  cases φ with
  | all x y =>
    simp only [Sentence.satisfies_all] at h₁ h₂ ⊢
    rw [Interpretation.sum_apply, Interpretation.sum_apply]
    exact Set.union_subset_union (Set.image_mono h₁) (Set.image_mono h₂)
  | some x y =>
    simp only [Sentence.satisfies_some] at h₁ h₂ ⊢
    obtain ⟨a, ha⟩ := h₁
    exact ⟨Sum.inl a, Or.inl ⟨a, ha.1, rfl⟩, Or.inl ⟨a, ha.2, rfl⟩⟩
  | cardGe x y =>
    simp only [Sentence.satisfies_cardGe] at h₁ h₂ ⊢
    rw [Interpretation.ncard_sum, Interpretation.ncard_sum]
    exact Nat.add_le_add h₁ h₂
  | cardGt x y =>
    simp only [Sentence.satisfies_cardGt] at h₁ h₂ ⊢
    rw [Interpretation.ncard_sum, Interpretation.ncard_sum]
    exact Nat.add_lt_add h₁ h₂

/-- If both `I₁` and `I₂` satisfy a theory `Γ`, then their disjoint union `I₁.sum I₂` satisfies
`Γ` (Lemma 3.8). -/
theorem Theory.Satisfies.sum {V M₁ M₂ : Type*} {I₁ : Interpretation V M₁}
    {I₂ : Interpretation V M₂} {Γ : Theory V}
    (h₁ : Γ.Satisfies I₁) (h₂ : Γ.Satisfies I₂) :
    Γ.Satisfies (I₁.sum I₂) := by
  rw [Theory.satisfies_iff] at h₁ h₂ ⊢
  intro φ hφ
  exact (h₁ φ hφ).sum (h₂ φ hφ)

/-- The spectrum of any theory is closed under addition (Lemma 3.7). -/
theorem spectrum_add_closed {V : Type*} (Γ : Theory V) {m n : ℕ+}
    (hm : m ∈ spectrum Γ) (hn : n ∈ spectrum Γ) :
    m + n ∈ spectrum Γ := by
  rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff] at hm hn
  obtain ⟨I₁, h₁⟩ := hm
  obtain ⟨I₂, h₂⟩ := hn
  have hsum : Γ.SatisfiableOn (Fin m ⊕ Fin n) :=
    Theory.satisfiableOn_iff.mpr ⟨I₁.sum I₂, h₁.sum h₂⟩
  have hcard : Nat.card (Fin (m + n : ℕ+)) = Nat.card (Fin m ⊕ Fin n) := by
    rw [Nat.card_sum]
    simp [PNat.add_coe]
  exact (mem_spectrum_iff_satisfiableOn_fin Γ (m + n)).mpr (Theory.card_essence hsum hcard)

/-- Any spectrum is closed under addition (Lemma 3.7). -/
theorem IsSpectrum.add {U : Set ℕ+} (hU : IsSpectrum U) {m n : ℕ+}
    (hm : m ∈ U) (hn : n ∈ U) :
    m + n ∈ U := by
  obtain ⟨Γ, rfl⟩ := isSpectrum_iff_exists.mp hU
  exact spectrum_add_closed Γ hm hn

/-- The positive odd integers do not form an $S^\dagger(\mathrm{card})$-spectrum
(Corollary 3.9). -/
theorem not_isSpectrum_odd : ¬ IsSpectrum {n : ℕ+ | Odd (n : ℕ)} := by
  intro h
  have h1 : (1 : ℕ+) ∈ {n : ℕ+ | Odd (n : ℕ)} := by decide
  have h3 : (3 : ℕ+) ∈ {n : ℕ+ | Odd (n : ℕ)} := by decide
  have h4 : (1 : ℕ+) + 3 ∈ {n : ℕ+ | Odd (n : ℕ)} := h.add h1 h3
  have hne : ¬ Odd (((1 + 3 : ℕ+) : ℕ)) := by decide
  exact hne h4

/-! ### Theory-Level Semantic Negation and Remark 3.10 -/

/-- The theory obtained by replacing every sentence of `Γ` with its semantic negation. -/
def theorySemNeg {V : Type*} (Γ : Theory V) : Theory V :=
  Sentence.semNeg '' Γ

theorem theorySemNeg_def {V : Type*} (Γ : Theory V) :
    theorySemNeg Γ = Sentence.semNeg '' Γ := by
  ext ψ
  exact Iff.rfl

@[simp]
theorem mem_theorySemNeg_iff {V : Type*} {Γ : Theory V} {ψ : Sentence V} :
    ψ ∈ theorySemNeg Γ ↔ ψ.semNeg ∈ Γ := by
  rw [theorySemNeg_def]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    simpa using hφ
  · intro hψ
    exact ⟨ψ.semNeg, hψ, ψ.semNeg_semNeg⟩

@[simp]
theorem theorySemNeg_semNeg {V : Type*} (Γ : Theory V) :
    theorySemNeg (theorySemNeg Γ) = Γ := by
  ext φ
  simp

/-- Non-membership in `Spec(Γ)` corresponds to `∀ I, ∃ φ ∈ Γ, ⟨n, I⟩ ⊨ φ̄` (Remark 3.10). -/
theorem notMem_spectrum_iff {V : Type*} (Γ : Theory V) (n : ℕ+) :
    n ∉ spectrum Γ ↔ ∀ I : Interpretation V (Fin n), ∃ φ ∈ Γ, φ.semNeg.Satisfies I := by
  rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff]
  simp only [not_exists, Theory.satisfies_iff, not_forall, Sentence.satisfies_semNeg_iff,
    exists_prop]

/-- Membership in `Spec(Γ̄)` corresponds to `∃ I, ∀ φ ∈ Γ, ⟨n, I⟩ ⊨ φ̄` (Remark 3.10). -/
theorem mem_spectrum_theorySemNeg_iff {V : Type*} (Γ : Theory V) (n : ℕ+) :
    n ∈ spectrum (theorySemNeg Γ) ↔
      ∃ I : Interpretation V (Fin n), ∀ φ ∈ Γ, φ.semNeg.Satisfies I := by
  rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff]
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨I, fun φ hφ => ?_⟩
    exact (Theory.satisfies_iff I (theorySemNeg Γ)).mp hI φ.semNeg (by simp [hφ])
  · rintro ⟨I, hI⟩
    refine ⟨I, (Theory.satisfies_iff I (theorySemNeg Γ)).mpr ?_⟩
    intro ψ hψ
    have hmem : ψ.semNeg ∈ Γ := mem_theorySemNeg_iff.mp hψ
    simpa using hI ψ.semNeg hmem

/-- `evenTailSpectrum 2` coincides with the set of all positive even integers. -/
theorem evenTailSpectrum_two_eq : evenTailSpectrum 2 = {n : ℕ+ | Even (n : ℕ)} := by
  ext n
  simp only [mem_evenTailSpectrum, Set.mem_ofPred_eq]
  constructor
  · exact And.right
  · rintro ⟨k, hk⟩
    have hpos : 0 < (n : ℕ) := n.pos
    refine ⟨?_, ⟨k, hk⟩⟩
    rw [← PNat.coe_le_coe, PNat.val_ofNat]
    omega

/-- Semantic negation of `evenTheory x` is `{∃^>(x̄, x), ∃^>(x, x̄)}` (Remark 3.10(1)). -/
theorem theorySemNeg_evenTheory {V : Type*} (x : V) :
    theorySemNeg (evenTheory x) =
      {.cardGt (.compl x) (.raw x), .cardGt (.raw x) (.compl x)} := by
  ext φ
  rw [mem_theorySemNeg_iff, mem_evenTheory_iff]
  cases φ <;> simp; tauto

/-- `spectrum (evenTheory x)` is the set of positive even integers (Remark 3.10(1)). -/
theorem spectrum_evenTheory_eq_even {V : Type*} (x : V) :
    spectrum (evenTheory x) = {n : ℕ+ | Even (n : ℕ)} :=
  (spectrum_evenTheory x).trans evenTailSpectrum_two_eq

/-- The semantic negation of `evenTheory x` has empty spectrum (Remark 3.10(1)). -/
theorem spectrum_theorySemNeg_evenTheory {V : Type*} (x : V) :
    spectrum (theorySemNeg (evenTheory x)) = ∅ := by
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hn
  rw [mem_spectrum_theorySemNeg_iff] at hn
  obtain ⟨I, hI⟩ := hn
  have h1 : (Sentence.cardGt (.compl x) (.raw x)).Satisfies I := by
    have := hI _ (mem_evenTheory_iff.mpr (Or.inl rfl))
    simpa using this
  have h2 : (Sentence.cardGt (.raw x) (.compl x)).Satisfies I := by
    have := hI _ (mem_evenTheory_iff.mpr (Or.inr rfl))
    simpa using this
  simp only [Sentence.satisfies_cardGt] at h1 h2
  omega

/-- Semantic negation of `{∃^>(x, y)}` is `{∃^≥(y, x)}` (Remark 3.10(2)). -/
theorem theorySemNeg_cardGt_singleton {V : Type*} (x y : V) :
    theorySemNeg ({.cardGt (.raw x) (.raw y)} : Theory V) = {.cardGe (.raw y) (.raw x)} := by
  ext φ
  rw [mem_theorySemNeg_iff]
  cases φ <;> simp [and_comm]

/-- For distinct `x ≠ y`, the spectrum of `{∃^>(x, y)}` is `T₁ = {n ∈ ℕ+ | n ≥ 1}`
(Remark 3.10(2)). -/
theorem spectrum_cardGt_singleton {V : Type*} {x y : V} (hxy : x ≠ y) :
    spectrum ({.cardGt (.raw x) (.raw y)} : Theory V) = tailSpectrum 1 := by
  classical
  ext n
  rw [tailSpectrum_one, mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff]
  simp only [Set.mem_univ, iff_true]
  let I : Interpretation V (Fin n) :=
    Interpretation.ofRaw (fun v => if v = x then Set.univ else ∅)
  refine ⟨I, (Theory.satisfies_iff I _).mpr ?_⟩
  rintro φ rfl
  simp only [Sentence.satisfies_cardGt, I, Interpretation.ofRaw_raw, ite_true]
  rw [ite_eq_right_iff.mpr (fun h => absurd h hxy.symm), Set.ncard_empty, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  exact n.pos

/-- The semantic negation of `{∃^>(x, y)}` has spectrum `ℕ+` (Remark 3.10(2)). -/
theorem spectrum_theorySemNeg_cardGt_singleton {V : Type*} (x y : V) :
    spectrum (theorySemNeg ({.cardGt (.raw x) (.raw y)} : Theory V)) = Set.univ := by
  ext n
  rw [mem_spectrum_theorySemNeg_iff]
  simp only [Set.mem_univ, iff_true]
  refine ⟨Interpretation.ofRaw (fun _ => ∅), ?_⟩
  rintro φ rfl; simp

/-- Semantic negation of `{∃^>(x, y), ∃^>(y, z)}` is `{∃^≥(y, x), ∃^≥(z, y)}`
(Remark 3.10(3)). -/
theorem theorySemNeg_cardGt_pair {V : Type*} (x y z : V) :
    theorySemNeg ({.cardGt (.raw x) (.raw y), .cardGt (.raw y) (.raw z)} : Theory V) =
      {.cardGe (.raw y) (.raw x), .cardGe (.raw z) (.raw y)} := by
  ext φ
  rw [mem_theorySemNeg_iff]
  cases φ <;> simp; tauto

/-- For pairwise distinct `x, y, z`, the spectrum of `{∃^>(x, y), ∃^>(y, z)}` is
`T₂ = {n ∈ ℕ+ | n ≥ 2}` (Remark 3.10(3)). -/
theorem spectrum_cardGt_pair {V : Type*} {x y z : V}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    spectrum ({.cardGt (.raw x) (.raw y), .cardGt (.raw y) (.raw z)} : Theory V) =
      tailSpectrum 2 := by
  classical
  ext n
  rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff, mem_tailSpectrum]
  constructor
  · rintro ⟨I, hI⟩
    have h1 : (Sentence.cardGt (.raw x) (.raw y)).Satisfies I :=
      (Theory.satisfies_iff I _).mp hI _ (Set.mem_insert _ _)
    have h2 : (Sentence.cardGt (.raw y) (.raw z)).Satisfies I :=
      (Theory.satisfies_iff I _).mp hI _ (Set.mem_insert_of_mem _ rfl)
    rw [Sentence.satisfies_cardGt] at h1 h2
    have hle : (I (.raw x)).ncard ≤ Nat.card (Fin n) := by
      have hfin : (Set.univ : Set (Fin n)).Finite := Set.toFinite _
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) hfin
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    rw [← PNat.coe_le_coe, PNat.val_ofNat]
    omega
  · intro hn
    have hn2 : 2 ≤ (n : ℕ) := by
      rw [← PNat.coe_le_coe, PNat.val_ofNat] at hn
      exact hn
    let a0 : Fin n := ⟨0, by omega⟩
    let a1 : Fin n := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := by
      intro h
      have : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    let Sx : Set (Fin n) := {a0, a1}
    let Sy : Set (Fin n) := {a0}
    let I : Interpretation V (Fin n) :=
      Interpretation.ofRaw (fun v => if v = x then Sx else if v = y then Sy else ∅)
    have hSx : Sx.ncard = 2 := Set.ncard_pair ha01
    have hSy : Sy.ncard = 1 := Set.ncard_singleton a0
    refine ⟨I, (Theory.satisfies_iff I _).mpr ?_⟩
    rintro φ (rfl | rfl)
    · simp only [Sentence.satisfies_cardGt, I, Interpretation.ofRaw_raw, ite_true]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hxy.symm), hSx, hSy]
      omega
    · simp only [Sentence.satisfies_cardGt, I, Interpretation.ofRaw_raw]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hxy.symm), ite_true,
        ite_eq_right_iff.mpr (fun h => absurd h hxz.symm),
        ite_eq_right_iff.mpr (fun h => absurd h hyz.symm),
        hSy, Set.ncard_empty]
      omega

/-- The semantic negation of `{∃^>(x, y), ∃^>(y, z)}` has spectrum `ℕ+` (Remark 3.10(3)). -/
theorem spectrum_theorySemNeg_cardGt_pair {V : Type*} (x y z : V) :
    spectrum (theorySemNeg
      ({.cardGt (.raw x) (.raw y), .cardGt (.raw y) (.raw z)} : Theory V)) = Set.univ := by
  ext n
  simp only [Set.mem_univ, iff_true, mem_spectrum_theorySemNeg_iff]
  refine ⟨Interpretation.ofRaw (fun _ => ∅), ?_⟩
  rintro φ (rfl | rfl) <;> simp

/-- The set of positive even integers is an $S^\dagger(\mathrm{card})$-spectrum (Remark 3.10). -/
theorem isSpectrum_even : IsSpectrum {n : ℕ+ | Even (n : ℕ)} :=
  isSpectrum_iff_exists.mpr ⟨evenTheory 0, spectrum_evenTheory_eq_even 0⟩

/-- The complement of the positive even integers (the positive odd integers) is not a spectrum
(Remark 3.10). -/
theorem not_isSpectrum_compl_even : ¬ IsSpectrum ({n : ℕ+ | Even (n : ℕ)}ᶜ) := by
  have hcompl : ({n : ℕ+ | Even (n : ℕ)}ᶜ) = {n : ℕ+ | Odd (n : ℕ)} := by
    ext n
    simp [Nat.not_even_iff_odd]
  rw [hcompl]
  exact not_isSpectrum_odd

/-- The analogue of Asser's complement question fails for $S^\dagger(\mathrm{card})$: the even
positive integers form a spectrum while their complement in `ℕ+` does not (Remark 3.10). -/
theorem exists_isSpectrum_not_isSpectrum_compl :
    ∃ U : Set ℕ+, IsSpectrum U ∧ ¬ IsSpectrum Uᶜ :=
  ⟨{n : ℕ+ | Even (n : ℕ)}, isSpectrum_even, not_isSpectrum_compl_even⟩

end Papers.arxiv_2609_24902
