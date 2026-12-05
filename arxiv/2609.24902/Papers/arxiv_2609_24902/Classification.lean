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

import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Characteristic Theories and Spectrum Classification for $S^\dagger(\mathrm{card})$

This module constructs characteristic theories $\Gamma_n$, proves the cardinality
indistinguishability lemmas for odd, even, and intermediate cardinalities, and establishes the full
classification of $S^\dagger(\mathrm{card})$-spectra together with its finite-axiomatizability
corollary and the non-spectrum example $\{3n \mid n \in \mathbb{N}^+\}$.

## Main declarations

- `Papers.arxiv_2609_24902.IsHalfTransversal`,
  `Papers.arxiv_2609_24902.canonicalHalfTransversal`: half-transversals of middle-layer
  subsets and the canonical choice containing `0`.
- `Papers.arxiv_2609_24902.CharRawVarWith`, `Papers.arxiv_2609_24902.CharRawVar`,
  `Papers.arxiv_2609_24902.charInterp`, `Papers.arxiv_2609_24902.charInterpEquiv`,
  `Papers.arxiv_2609_24902.charTheory`: characteristic theories $\Gamma_n$.
- `Papers.arxiv_2609_24902.spectrum_charTheory_subset`: $\Gamma_n$ has the smallest spectrum
  among theories satisfied at cardinality $n$.
- `Papers.arxiv_2609_24902.tailSpectrum_subset_spectrum_charTheory`,
  `Papers.arxiv_2609_24902.evenTailSpectrum_subset_spectrum_charTheory`,
  `Papers.arxiv_2609_24902.Ici_subset_spectrum_of_even_of_odd`: indistinguishability lemmas.
- `Papers.arxiv_2609_24902.isSpectrum_iff`,
  `Papers.arxiv_2609_24902.setOf_isSpectrum_eq`: classification of $S^\dagger(\mathrm{card})$-
  spectra as $\varnothing$, $T_k$, and $E_k$.
- `Papers.arxiv_2609_24902.IsSpectrum.exists_finite_theory`,
  `Papers.arxiv_2609_24902.exists_finite_theory_spectrum_eq`: every spectrum is realized by a
  finite theory over `ℕ`.
- `Papers.arxiv_2609_24902.not_isSpectrum_threeMul`: positive multiples of $3$ do not form a
  spectrum.

## Source correspondence

Formalizes `Jiang_Finite_Spectra.tex` (`arXiv:2609.24902v1`), Sections 3.3–3.4: motivating
example of $\{3n \mid n \in \mathbb{N}^+\}$, Definition 3.11 `\label{char_theory}`, Lemma 3.12
`\label{smallest}`, Lemma 3.13 `\label{o_indiscernible}`, Lemma 3.14 `\label{e_indiscernible}`,
Lemma 3.15 `\label{eo_indiscernible}`, Theorem 1.3 / Theorem 3.16 `\label{main}`, and
Corollary 3.17 `\label{finite}`.
-/

public section

namespace Papers.arxiv_2609_24902

/-! ### Characteristic Theories -/

/-- A collection `F` of subsets of `Fin n` is a half-transversal of the middle layer if every
member has cardinality `n / 2` (equivalently `2 * A.card = n`) and for every `A` with
`2 * A.card = n`, exactly one of `A` and `Aᶜ` lies in `F`. -/
def IsHalfTransversal (n : ℕ+) (F : Set (Finset (Fin n))) : Prop :=
  (∀ A ∈ F, 2 * A.card = n) ∧
    (∀ A : Finset (Fin n), 2 * A.card = n → (A ∈ F ↔ Aᶜ ∉ F))

/-- Every member of a half-transversal has doubled cardinality `n`. -/
theorem IsHalfTransversal.card_eq {n : ℕ+} {F : Set (Finset (Fin n))}
    (hF : IsHalfTransversal n F) {A : Finset (Fin n)} (hA : A ∈ F) :
    2 * A.card = n :=
  hF.1 A hA

/-- For any middle-layer subset `A`, `A ∈ F ↔ Aᶜ ∉ F` when `F` is a half-transversal. -/
theorem IsHalfTransversal.compl_iff {n : ℕ+} {F : Set (Finset (Fin n))}
    (hF : IsHalfTransversal n F) {A : Finset (Fin n)} (hA : 2 * A.card = n) :
    A ∈ F ↔ Aᶜ ∉ F :=
  hF.2 A hA

/-- The canonical half-transversal of `Fin n`, selecting those middle-layer subsets containing
element `0`. -/
def canonicalHalfTransversal (n : ℕ+) : Set (Finset (Fin n)) :=
  {A | 2 * A.card = n ∧ ⟨0, n.pos⟩ ∈ A}

@[simp]
theorem mem_canonicalHalfTransversal {n : ℕ+} {A : Finset (Fin n)} :
    A ∈ canonicalHalfTransversal n ↔ 2 * A.card = n ∧ ⟨0, n.pos⟩ ∈ A :=
  Iff.rfl

/-- `canonicalHalfTransversal n` is a half-transversal for every `n : ℕ+`. -/
theorem isHalfTransversal_canonicalHalfTransversal (n : ℕ+) :
    IsHalfTransversal n (canonicalHalfTransversal n) := by
  refine ⟨fun _ hA => hA.1, fun A hA => ?_⟩
  have hAc : 2 * Aᶜ.card = n := by
    have hcard := Finset.card_compl A
    rw [Fintype.card_fin] at hcard
    have hle : A.card ≤ (n : ℕ) := by
      simpa [Fintype.card_fin] using A.card_le_univ
    omega
  simp [hA, hAc]

/-- Raw variables for the characteristic theory of `n` relative to a family `F` of middle-layer
subsets: subsets of `Fin n` with `2 * S.card < n`, together with members of `F` when `n` is
even. -/
@[expose] def CharRawVarWith (n : ℕ+) (F : Set (Finset (Fin n))) : Type :=
  {S : Finset (Fin n) // 2 * S.card < n ∨ (Even (n : ℕ) ∧ S ∈ F)}

/-- Canonical raw variables for the characteristic theory of `n`. -/
abbrev CharRawVar (n : ℕ+) :=
  CharRawVarWith n (canonicalHalfTransversal n)

/-- The canonical interpretation on `Fin n` sending each raw variable `S` to `(S : Set (Fin n))`
and each complemented variable to its set complement. -/
def charInterp (n : ℕ+) (F : Set (Finset (Fin n))) :
    Interpretation (CharRawVarWith n F) (Fin n) :=
  Interpretation.ofRaw (fun S => (S.1 : Set (Fin n)))

@[simp]
theorem charInterp_raw (n : ℕ+) (F : Set (Finset (Fin n))) (S : CharRawVarWith n F) :
    charInterp n F (.raw S) = (S.1 : Set (Fin n)) := by
  rw [charInterp, Interpretation.ofRaw_raw]

/-- Evaluation of `charInterp n F` on a complemented variable. -/
theorem charInterp_compl (n : ℕ+) (F : Set (Finset (Fin n))) (S : CharRawVarWith n F) :
    charInterp n F (.compl S) = (S.1 : Set (Fin n))ᶜ := by
  rw [charInterp, Interpretation.ofRaw_compl]

private theorem two_mul_card_le_of_charRawVar {n : ℕ+} {F : Set (Finset (Fin n))}
    (hF : IsHalfTransversal n F) (S : CharRawVarWith n F) :
    2 * S.1.card ≤ n := by
  rcases S.2 with hlt | ⟨_, hmem⟩
  · omega
  · exact le_of_eq (hF.card_eq hmem)

private theorem mem_of_two_mul_card_eq {n : ℕ+} {F : Set (Finset (Fin n))}
    (S : CharRawVarWith n F) (heq : 2 * S.1.card = n) :
    S.1 ∈ F := by
  rcases S.2 with hlt | ⟨_, hmem⟩
  · omega
  · exact hmem

private theorem raw_ne_compl_charInterp {n : ℕ+} {F : Set (Finset (Fin n))}
    (hF : IsHalfTransversal n F) (S T : CharRawVarWith n F) :
    (S.1 : Set (Fin n)) ≠ (T.1 : Set (Fin n))ᶜ := by
  intro heq
  rw [← Finset.coe_compl, Finset.coe_inj] at heq
  have hS_le := two_mul_card_le_of_charRawVar hF S
  have hT_le := two_mul_card_le_of_charRawVar hF T
  have hcard : S.1.card = (n : ℕ) - T.1.card := by
    rw [heq]
    simpa [Fintype.card_fin] using Finset.card_compl T.1
  have hS_eq : 2 * S.1.card = n := by omega
  have hT_eq : 2 * T.1.card = n := by omega
  have hS_mem : S.1 ∈ F := mem_of_two_mul_card_eq S hS_eq
  have hT_mem : T.1 ∈ F := mem_of_two_mul_card_eq T hT_eq
  rw [heq] at hS_mem
  exact ((hF.compl_iff hT_eq).mp hT_mem) hS_mem

/-- Whenever `F` is a half-transversal, `charInterp n F` is a bijection from nouns to subsets of
`Fin n`. -/
theorem charInterp_bijective {n : ℕ+} {F : Set (Finset (Fin n))}
    (hF : IsHalfTransversal n F) : Function.Bijective (charInterp n F) := by
  classical
  constructor
  · intro x y hxy
    cases x with
    | raw S =>
      cases y with
      | raw T =>
        simp only [charInterp_raw, Finset.coe_inj] at hxy
        exact congrArg Noun.raw (Subtype.ext hxy)
      | compl T =>
        simp only [charInterp_raw, charInterp_compl] at hxy
        exact absurd hxy (raw_ne_compl_charInterp hF S T)
    | compl S =>
      cases y with
      | raw T =>
        simp only [charInterp_compl, charInterp_raw] at hxy
        exact absurd hxy.symm (raw_ne_compl_charInterp hF T S)
      | compl T =>
        simp only [charInterp_compl, compl_inj_iff, Finset.coe_inj] at hxy
        exact congrArg Noun.compl (Subtype.ext hxy)
  · intro A
    let S : Finset (Fin n) := A.toFinset
    have hS_coe : (S : Set (Fin n)) = A := Set.coe_toFinset A
    rcases lt_trichotomy (2 * S.card) (n : ℕ) with hlt | heq | hgt
    · let v : CharRawVarWith n F := ⟨S, Or.inl hlt⟩
      refine ⟨.raw v, ?_⟩
      rw [charInterp_raw, hS_coe]
    · have heven : Even (n : ℕ) := ⟨S.card, by omega⟩
      by_cases hSF : S ∈ F
      · let v : CharRawVarWith n F := ⟨S, Or.inr ⟨heven, hSF⟩⟩
        refine ⟨.raw v, ?_⟩
        rw [charInterp_raw, hS_coe]
      · have hScF : Sᶜ ∈ F := not_not.mp ((hF.compl_iff heq).not.mp hSF)
        let v : CharRawVarWith n F := ⟨Sᶜ, Or.inr ⟨heven, hScF⟩⟩
        refine ⟨.compl v, ?_⟩
        rw [charInterp_compl, Finset.coe_compl, hS_coe, compl_compl]
    · have hSc_lt : 2 * Sᶜ.card < (n : ℕ) := by
        have hcard := Finset.card_compl S
        rw [Fintype.card_fin] at hcard
        have hle : S.card ≤ (n : ℕ) := by
          simpa [Fintype.card_fin] using S.card_le_univ
        omega
      let v : CharRawVarWith n F := ⟨Sᶜ, Or.inl hSc_lt⟩
      refine ⟨.compl v, ?_⟩
      rw [charInterp_compl, Finset.coe_compl, hS_coe, compl_compl]

/-- The bijection between nouns of the characteristic theory and subsets of `Fin n`, induced by
`charInterp n F` for a half-transversal `F`. -/
noncomputable def charInterpEquiv {n : ℕ+} {F : Set (Finset (Fin n))}
    (hF : IsHalfTransversal n F) : Noun (CharRawVarWith n F) ≃ Set (Fin n) :=
  Equiv.ofBijective (charInterp n F) (charInterp_bijective hF)

@[simp]
theorem charInterpEquiv_apply {n : ℕ+} {F : Set (Finset (Fin n))}
    (hF : IsHalfTransversal n F) (x : Noun (CharRawVarWith n F)) :
    charInterpEquiv hF x = charInterp n F x := by
  rfl

/-- Inverting `charInterp n F` commutes with set complement and `Noun.bar`. -/
theorem charInterpEquiv_symm_compl {n : ℕ+} {F : Set (Finset (Fin n))}
    (hF : IsHalfTransversal n F) (A : Set (Fin n)) :
    (charInterpEquiv hF).symm Aᶜ = ((charInterpEquiv hF).symm A).bar := by
  apply (charInterpEquiv hF).injective
  rw [(charInterpEquiv hF).apply_symm_apply Aᶜ, charInterpEquiv_apply,
    Interpretation.apply_bar, ← charInterpEquiv_apply hF,
    (charInterpEquiv hF).apply_symm_apply A]

/-- The characteristic theory $\Gamma_n$ of cardinality `n` relative to `F`: the set of all
sentences satisfied by the canonical interpretation `charInterp n F`. -/
def charTheory (n : ℕ+) (F : Set (Finset (Fin n))) : Theory (CharRawVarWith n F) :=
  {φ | φ.Satisfies (charInterp n F)}

@[simp]
theorem mem_charTheory {n : ℕ+} {F : Set (Finset (Fin n))}
    {φ : Sentence (CharRawVarWith n F)} :
    φ ∈ charTheory n F ↔ φ.Satisfies (charInterp n F) :=
  Iff.rfl

/-! ### Smallest Spectrum Property -/

/-- If `n ∈ spectrum Γ` and `F` is a half-transversal on `Fin n`, then
`spectrum (charTheory n F) ⊆ spectrum Γ`. -/
theorem spectrum_charTheory_subset {V : Type*} {Γ : Theory V} {n : ℕ+}
    {F : Set (Finset (Fin n))} (hn : n ∈ spectrum Γ) (hF : IsHalfTransversal n F) :
    spectrum (charTheory n F) ⊆ spectrum Γ := by
  intro m hm
  rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff] at hn hm ⊢
  obtain ⟨I₁, hI₁⟩ := hn
  obtain ⟨I₀, hI₀⟩ := hm
  rw [Theory.satisfies_iff] at hI₁ hI₀
  let e := charInterpEquiv hF
  let I₂ : Interpretation V (Fin m) :=
    Interpretation.ofRaw (fun v => I₀ (e.symm (I₁ (.raw v))))
  have hI₂ : ∀ x : Noun V, I₂ x = I₀ (e.symm (I₁ x)) := by
    intro x
    cases x with
    | raw v => rfl
    | compl v =>
      rw [Interpretation.apply_compl_raw, Interpretation.apply_compl_raw]
      simp only [I₂, Interpretation.ofRaw_raw]
      rw [← Interpretation.apply_bar]
      dsimp only [e]
      rw [charInterpEquiv_symm_compl]
  refine ⟨I₂, (Theory.satisfies_iff _ _).mpr fun φ hφ => ?_⟩
  have hsat₁ := hI₁ φ hφ
  cases φ with
  | all x y =>
    simp only [Sentence.satisfies_all] at hsat₁ ⊢
    rw [hI₂ x, hI₂ y]
    have hmem : Sentence.all (e.symm (I₁ x)) (e.symm (I₁ y)) ∈ charTheory n F := by
      simp only [mem_charTheory, Sentence.satisfies_all]
      rw [← charInterpEquiv_apply hF, ← charInterpEquiv_apply hF,
        e.apply_symm_apply, e.apply_symm_apply]
      exact hsat₁
    exact (Sentence.satisfies_all _ _ _).mp (hI₀ _ hmem)
  | some x y =>
    simp only [Sentence.satisfies_some] at hsat₁ ⊢
    rw [hI₂ x, hI₂ y]
    have hmem : Sentence.some (e.symm (I₁ x)) (e.symm (I₁ y)) ∈ charTheory n F := by
      simp only [mem_charTheory, Sentence.satisfies_some]
      rw [← charInterpEquiv_apply hF, ← charInterpEquiv_apply hF,
        e.apply_symm_apply, e.apply_symm_apply]
      exact hsat₁
    exact (Sentence.satisfies_some _ _ _).mp (hI₀ _ hmem)
  | cardGe x y =>
    simp only [Sentence.satisfies_cardGe] at hsat₁ ⊢
    rw [hI₂ x, hI₂ y]
    have hmem : Sentence.cardGe (e.symm (I₁ x)) (e.symm (I₁ y)) ∈ charTheory n F := by
      simp only [mem_charTheory, Sentence.satisfies_cardGe]
      rw [← charInterpEquiv_apply hF, ← charInterpEquiv_apply hF,
        e.apply_symm_apply, e.apply_symm_apply]
      exact hsat₁
    exact (Sentence.satisfies_cardGe _ _ _).mp (hI₀ _ hmem)
  | cardGt x y =>
    simp only [Sentence.satisfies_cardGt] at hsat₁ ⊢
    rw [hI₂ x, hI₂ y]
    have hmem : Sentence.cardGt (e.symm (I₁ x)) (e.symm (I₁ y)) ∈ charTheory n F := by
      simp only [mem_charTheory, Sentence.satisfies_cardGt]
      rw [← charInterpEquiv_apply hF, ← charInterpEquiv_apply hF,
        e.apply_symm_apply, e.apply_symm_apply]
      exact hsat₁
    exact (Sentence.satisfies_cardGt _ _ _).mp (hI₀ _ hmem)

/-! ### Indistinguishability of Cardinalities -/

/-- For odd `n : ℕ+`, the characteristic theory `charTheory n F` is satisfied at every
cardinality `m ≥ n`. -/
theorem tailSpectrum_subset_spectrum_charTheory {n : ℕ+} (hn : Odd (n : ℕ))
    (F : Set (Finset (Fin n))) :
    tailSpectrum n ⊆ spectrum (charTheory n F) := by
  intro m hm
  rw [mem_tailSpectrum] at hm
  rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff]
  have hnm : (n : ℕ) ≤ (m : ℕ) := (PNat.coe_le_coe n m).mpr hm
  let emb : Fin n → Fin m := Fin.castLE hnm
  have hemb : Function.Injective emb := Fin.castLE_injective hnm
  let I : Interpretation (CharRawVarWith n F) (Fin m) :=
    Interpretation.ofRaw (fun S => emb '' (S.1 : Set (Fin n)))
  have hodd_lt : ∀ S : CharRawVarWith n F, 2 * S.1.card < (n : ℕ) := by
    intro S
    rcases S.2 with hlt | ⟨heven, _⟩
    · exact hlt
    · exact absurd heven (Nat.not_even_iff_odd.mpr hn)
  have hsub : ∀ x : Noun (CharRawVarWith n F), emb '' charInterp n F x ⊆ I x := by
    intro x
    cases x with
    | raw S => simp [I]
    | compl S =>
      simp only [charInterp_compl, I, Interpretation.ofRaw_compl]
      rintro b ⟨a, ha, rfl⟩ hc
      obtain ⟨a', ha', heq⟩ := hc
      exact ha (hemb heq ▸ ha')
  have hcard_raw_I : ∀ S : CharRawVarWith n F, (I (.raw S)).ncard = S.1.card := by
    intro S
    simp only [I, Interpretation.ofRaw_raw]
    rw [Set.ncard_image_of_injective _ hemb, Set.ncard_coe_finset]
  have hcard_raw_n : ∀ S : CharRawVarWith n F,
      (charInterp n F (.raw S)).ncard = S.1.card := by
    intro S
    simp only [charInterp_raw, Set.ncard_coe_finset]
  have hcard_compl_I : ∀ S : CharRawVarWith n F,
      (I (.compl S)).ncard = (m : ℕ) - S.1.card := by
    intro S
    have hsum := I.ncard_bar_add_ncard (.raw S)
    rw [Noun.bar_raw, hcard_raw_I, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    omega
  have hcard_compl_n : ∀ S : CharRawVarWith n F,
      (charInterp n F (.compl S)).ncard = (n : ℕ) - S.1.card := by
    intro S
    have hsum := (charInterp n F).ncard_bar_add_ncard (.raw S)
    rw [Noun.bar_raw, hcard_raw_n, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    omega
  refine ⟨I, (Theory.satisfies_iff _ _).mpr fun φ hφ => ?_⟩
  rw [mem_charTheory] at hφ
  cases φ with
  | all x y =>
    simp only [Sentence.satisfies_all] at hφ ⊢
    cases x with
    | raw S =>
      cases y with
      | raw T =>
        simp only [I, Interpretation.ofRaw_raw, charInterp_raw] at hφ ⊢
        exact Set.image_mono hφ
      | compl T =>
        simp only [I, Interpretation.ofRaw_raw, Interpretation.ofRaw_compl,
          charInterp_raw, charInterp_compl] at hφ ⊢
        rintro b ⟨a, ha, rfl⟩ ⟨a', ha', heq⟩
        exact hφ ha (hemb heq ▸ ha')
    | compl S =>
      cases y with
      | raw T =>
        have hle := Set.ncard_le_ncard hφ (Set.toFinite _)
        rw [hcard_compl_n, hcard_raw_n] at hle
        have hS := hodd_lt S
        have hT := hodd_lt T
        omega
      | compl T =>
        simp only [I, Interpretation.ofRaw_compl, charInterp_compl,
          Set.compl_subset_compl] at hφ ⊢
        exact Set.image_mono hφ
  | some x y =>
    simp only [Sentence.satisfies_some] at hφ ⊢
    obtain ⟨a, ha₁, ha₂⟩ := hφ
    exact ⟨emb a, hsub x ⟨a, ha₁, rfl⟩, hsub y ⟨a, ha₂, rfl⟩⟩
  | cardGe x y =>
    simp only [Sentence.satisfies_cardGe] at hφ ⊢
    cases x <;> cases y
    · simp only [hcard_raw_n] at hφ
      simp only [hcard_raw_I, hφ]
    · rename_i S T
      rw [hcard_raw_n, hcard_compl_n] at hφ
      have hS := hodd_lt S
      have hT := hodd_lt T
      omega
    · rename_i S T
      rw [hcard_compl_n, hcard_raw_n] at hφ
      rw [hcard_compl_I, hcard_raw_I]
      omega
    · rename_i S T
      simp only [hcard_compl_n] at hφ
      simp only [hcard_compl_I]
      have hS := hodd_lt S
      have hT := hodd_lt T
      omega
  | cardGt x y =>
    simp only [Sentence.satisfies_cardGt] at hφ ⊢
    cases x <;> cases y
    · simp only [hcard_raw_n] at hφ
      simp only [hcard_raw_I, hφ]
    · rename_i S T
      rw [hcard_raw_n, hcard_compl_n] at hφ
      have hS := hodd_lt S
      have hT := hodd_lt T
      omega
    · rename_i S T
      rw [hcard_compl_n, hcard_raw_n] at hφ
      rw [hcard_compl_I, hcard_raw_I]
      omega
    · rename_i S T
      simp only [hcard_compl_n] at hφ
      simp only [hcard_compl_I]
      have hS := hodd_lt S
      have hT := hodd_lt T
      omega

private theorem compl_sum_image_union {α β : Type*} (A : Set α) (B : Set β) :
    (Sum.inl '' A ∪ Sum.inr '' B)ᶜ = Sum.inl '' Aᶜ ∪ Sum.inr '' Bᶜ := by
  ext z
  cases z <;> simp

private theorem ncard_sum_image_union {α β : Type*} [Finite α] [Finite β]
    (A : Set α) (B : Set β) :
    (Sum.inl '' A ∪ Sum.inr '' B).ncard = A.ncard + B.ncard := by
  have hdisj : Disjoint (Sum.inl '' A) (Sum.inr '' B) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext z
    cases z <;> simp
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective A Sum.inl_injective,
    Set.ncard_image_of_injective B Sum.inr_injective]

private theorem subset_sum_image_union_iff {α β : Type*} {A₁ A₂ : Set α} {B₁ B₂ : Set β} :
    Sum.inl '' A₁ ∪ Sum.inr '' B₁ ⊆ Sum.inl '' A₂ ∪ Sum.inr '' B₂ ↔
      A₁ ⊆ A₂ ∧ B₁ ⊆ B₂ := by
  constructor
  · intro h
    constructor <;> intro z hz
    · simpa using h (Or.inl ⟨z, hz, rfl⟩)
    · simpa using h (Or.inr ⟨z, hz, rfl⟩)
  · rintro ⟨hA, hB⟩ z (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, hA ha, rfl⟩
    · exact Or.inr ⟨b, hB hb, rfl⟩

private theorem add_two_mem_spectrum_charTheory {n : ℕ+} {F : Set (Finset (Fin n))}
    (hF : IsHalfTransversal n F) {m : ℕ+} (hm : m ∈ spectrum (charTheory n F)) :
    m + 2 ∈ spectrum (charTheory n F) := by
  classical
  rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff] at hm
  obtain ⟨I, hI⟩ := hm
  rw [Theory.satisfies_iff] at hI
  let extra : Noun (CharRawVarWith n F) → Set Bool
    | .raw S => if S.1 ∈ F then {false} else ∅
    | .compl S => (if S.1 ∈ F then {false} else ∅)ᶜ
  let I' : Interpretation (CharRawVarWith n F) (Fin m ⊕ Bool) :=
    Interpretation.ofRaw (fun S => Sum.inl '' I (.raw S) ∪ Sum.inr '' extra (.raw S))
  have hI' : ∀ x : Noun (CharRawVarWith n F),
      I' x = Sum.inl '' I x ∪ Sum.inr '' extra x := by
    intro x
    cases x with
    | raw S => rfl
    | compl S =>
      rw [Interpretation.apply_compl_raw]
      simp only [I', Interpretation.ofRaw_raw, Interpretation.apply_compl_raw,
        compl_sum_image_union, extra]
  have hI'_ncard : ∀ x : Noun (CharRawVarWith n F),
      (I' x).ncard = (I x).ncard + (extra x).ncard := by
    intro x
    rw [hI' x, ncard_sum_image_union]
  have hchar_raw : ∀ S : CharRawVarWith n F,
      (charInterp n F (.raw S)).ncard = S.1.card := by
    intro S
    simp only [charInterp_raw, Set.ncard_coe_finset]
  have hchar_compl : ∀ S : CharRawVarWith n F,
      (charInterp n F (.compl S)).ncard = (n : ℕ) - S.1.card := by
    intro S
    have hsum := (charInterp n F).ncard_bar_add_ncard (.raw S)
    rw [Noun.bar_raw, hchar_raw, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    omega
  have hlt_extra : ∀ x : Noun (CharRawVarWith n F),
      2 * (charInterp n F x).ncard < (n : ℕ) → extra x = ∅ := by
    intro x hx
    cases x with
    | raw S =>
      rw [hchar_raw] at hx
      have hnot : S.1 ∉ F := fun hmem => by
        have := hF.card_eq hmem
        omega
      simp [extra, hnot]
    | compl S =>
      rw [hchar_compl] at hx
      have hle := two_mul_card_le_of_charRawVar hF S
      have hScard : S.1.card ≤ (n : ℕ) := by
        simpa [Fintype.card_fin] using S.1.card_le_univ
      omega
  have heq_ncard : ∀ x : Noun (CharRawVarWith n F),
      2 * (charInterp n F x).ncard = (n : ℕ) → (extra x).ncard = 1 := by
    intro x hx
    cases x with
    | raw S =>
      rw [hchar_raw] at hx
      have hmem := mem_of_two_mul_card_eq S hx
      simp [extra, hmem]
    | compl S =>
      rw [hchar_compl] at hx
      have hScard : S.1.card ≤ (n : ℕ) := by
        simpa [Fintype.card_fin] using S.1.card_le_univ
      have hSeq : 2 * S.1.card = (n : ℕ) := by omega
      have hmem := mem_of_two_mul_card_eq S hSeq
      have hcompl : ({false} : Set Bool)ᶜ = {true} := by
        ext b
        cases b <;> simp
      simp [extra, hmem, hcompl]
  have hgt_extra : ∀ x : Noun (CharRawVarWith n F),
      (n : ℕ) < 2 * (charInterp n F x).ncard → extra x = Set.univ := by
    intro x hx
    cases x with
    | raw S =>
      rw [hchar_raw] at hx
      have hle := two_mul_card_le_of_charRawVar hF S
      omega
    | compl S =>
      rw [hchar_compl] at hx
      have hnot : S.1 ∉ F := fun hmem => by
        have := hF.card_eq hmem
        omega
      simp [extra, hnot]
  have hextra_ncard_lt : ∀ x, 2 * (charInterp n F x).ncard < (n : ℕ) →
      (extra x).ncard = 0 := by
    intro x hx
    rw [hlt_extra x hx, Set.ncard_empty]
  have hextra_ncard_gt : ∀ x, (n : ℕ) < 2 * (charInterp n F x).ncard →
      (extra x).ncard = 2 := by
    intro x hx
    rw [hgt_extra x hx, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hextra_mono : ∀ {x y},
      (charInterp n F y).ncard ≤ (charInterp n F x).ncard →
      (extra y).ncard ≤ (extra x).ncard := by
    intro x y hle
    rcases lt_trichotomy (2 * (charInterp n F y).ncard) (n : ℕ) with hy | hy | hy <;>
      rcases lt_trichotomy (2 * (charInterp n F x).ncard) (n : ℕ) with hx | hx | hx
    · rw [hextra_ncard_lt y hy, hextra_ncard_lt x hx]
    · rw [hextra_ncard_lt y hy, heq_ncard x hx]
      omega
    · rw [hextra_ncard_lt y hy, hextra_ncard_gt x hx]
      omega
    · omega
    · rw [heq_ncard y hy, heq_ncard x hx]
    · rw [heq_ncard y hy, hextra_ncard_gt x hx]
      omega
    · omega
    · omega
    · rw [hextra_ncard_gt y hy, hextra_ncard_gt x hx]
  have hsat : (charTheory n F).Satisfies I' := by
    rw [Theory.satisfies_iff]
    intro φ hφ
    have hm_sat := hI φ hφ
    rw [mem_charTheory] at hφ
    cases φ with
    | all x y =>
      simp only [Sentence.satisfies_all] at hφ hm_sat ⊢
      rw [hI' x, hI' y, subset_sum_image_union_iff]
      refine ⟨hm_sat, ?_⟩
      rcases lt_trichotomy (2 * (charInterp n F x).ncard) (n : ℕ) with hx | hx | hx
      · rw [hlt_extra x hx]
        exact Set.empty_subset _
      · have hle : (charInterp n F x).ncard ≤ (charInterp n F y).ncard :=
          Set.ncard_le_ncard hφ (Set.toFinite _)
        rcases eq_or_lt_of_le (le_trans (le_of_eq hx.symm) (Nat.mul_le_mul_left 2 hle)) with
          hy | hy
        · have heq_set : charInterp n F x = charInterp n F y :=
            Set.eq_of_subset_of_ncard_le hφ (by omega) (Set.toFinite _)
          rw [(charInterp_bijective hF).injective heq_set]
        · rw [hgt_extra y hy]
          exact Set.subset_univ _
      · have hle : (charInterp n F x).ncard ≤ (charInterp n F y).ncard :=
          Set.ncard_le_ncard hφ (Set.toFinite _)
        rw [hgt_extra y (by omega)]
        exact Set.subset_univ _
    | some x y =>
      simp only [Sentence.satisfies_some] at hm_sat ⊢
      obtain ⟨a, ha₁, ha₂⟩ := hm_sat
      refine ⟨Sum.inl a, ?_, ?_⟩
      · rw [hI' x]
        exact Or.inl ⟨a, ha₁, rfl⟩
      · rw [hI' y]
        exact Or.inl ⟨a, ha₂, rfl⟩
    | cardGe x y =>
      simp only [Sentence.satisfies_cardGe] at hφ hm_sat ⊢
      rw [hI'_ncard x, hI'_ncard y]
      have := hextra_mono hφ
      omega
    | cardGt x y =>
      simp only [Sentence.satisfies_cardGt] at hφ hm_sat ⊢
      rw [hI'_ncard x, hI'_ncard y]
      have := hextra_mono (le_of_lt hφ)
      omega
  have hcard : Nat.card (Fin m ⊕ Bool) = ((m + 2 : ℕ+) : ℕ) := by
    simp
  exact (mem_spectrum_iff_exists_type (charTheory n F) (m + 2)).mpr
    ⟨Fin m ⊕ Bool, hcard, Theory.satisfiableOn_iff.mpr ⟨I', hsat⟩⟩

private def addEven (n : ℕ+) : ℕ → ℕ+
  | 0 => n
  | k + 1 => addEven n k + 2

private theorem addEven_coe (n : ℕ+) (k : ℕ) :
    ((addEven n k : ℕ+) : ℕ) = (n : ℕ) + 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((addEven n k + 2 : ℕ+) : ℕ) = (n : ℕ) + 2 * (k + 1)
    rw [PNat.add_coe, PNat.val_ofNat, ih]
    omega

/-- For even `n : ℕ+` and any half-transversal `F`, the characteristic theory `charTheory n F`
is satisfied at every even cardinality `m ≥ n`. -/
theorem evenTailSpectrum_subset_spectrum_charTheory {n : ℕ+} {F : Set (Finset (Fin n))}
    (hn : Even (n : ℕ)) (hF : IsHalfTransversal n F) :
    evenTailSpectrum n ⊆ spectrum (charTheory n F) := by
  have hstep : ∀ k : ℕ, addEven n k ∈ spectrum (charTheory n F) := by
    intro k
    induction k with
    | zero =>
      change n ∈ spectrum (charTheory n F)
      rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff]
      exact ⟨charInterp n F, (Theory.satisfies_iff _ _).mpr (fun _ h => h)⟩
    | succ k ih =>
      exact add_two_mem_spectrum_charTheory hF ih
  intro m hm
  rw [mem_evenTailSpectrum] at hm
  obtain ⟨hnm, hm_even⟩ := hm
  obtain ⟨k, hk⟩ := hm_even
  obtain ⟨r, hr⟩ := hn
  have hnm' : (n : ℕ) ≤ (m : ℕ) := (PNat.coe_le_coe n m).mpr hnm
  have heq : m = addEven n (k - r) := by
    apply PNat.coe_inj.mp
    rw [addEven_coe]
    omega
  rw [heq]
  exact hstep (k - r)

private theorem succ_mem_spectrum_of_odd {V : Type*} {Γ : Theory V} {m n : ℕ+}
    (hm_mem : m ∈ spectrum Γ) (hn_mem : n ∈ spectrum Γ) (hn_odd : Odd (n : ℕ)) :
    m + 1 ∈ spectrum Γ := by
  classical
  rw [mem_spectrum_iff_satisfiableOn_fin, Theory.satisfiableOn_iff] at hm_mem hn_mem
  obtain ⟨I₀, hI₀⟩ := hm_mem
  obtain ⟨I₁, hI₁⟩ := hn_mem
  rw [Theory.satisfies_iff] at hI₀ hI₁
  let inQ1 : Noun V → Prop := fun x => (n : ℕ) < 2 * (I₁ x).ncard
  have hinQ1_bar : ∀ x : Noun V, inQ1 x.bar ↔ ¬ inQ1 x := by
    intro x
    have hsum := I₁.ncard_bar_add_ncard x
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    rcases hn_odd with ⟨r, hr⟩
    simp only [inQ1]
    omega
  let extra : Noun V → Set Unit := fun x => if inQ1 x then Set.univ else ∅
  let I : Interpretation V (Fin m ⊕ Unit) :=
    Interpretation.ofRaw (fun v => Sum.inl '' I₀ (.raw v) ∪ Sum.inr '' extra (.raw v))
  have hI : ∀ x : Noun V, I x = Sum.inl '' I₀ x ∪ Sum.inr '' extra x := by
    intro x
    cases x with
    | raw v => rfl
    | compl v =>
      rw [Interpretation.apply_compl_raw]
      simp only [I, Interpretation.ofRaw_raw, Interpretation.apply_compl_raw,
        compl_sum_image_union, extra]
      have hbar := hinQ1_bar (.raw v)
      rw [Noun.bar_raw] at hbar
      by_cases hq : inQ1 (.raw v)
      · have hnc : ¬ inQ1 (.compl v) := fun hc => (hbar.mp hc) hq
        have h1 : (if inQ1 (.raw v) then (Set.univ : Set Unit) else ∅)ᶜ = ∅ := by
          simp [hq]
        have h2 : (if inQ1 (.compl v) then (Set.univ : Set Unit) else ∅) = ∅ := by
          simp [hnc]
        rw [h1, h2]
      · have hc : inQ1 (.compl v) := hbar.mpr hq
        have h1 : (if inQ1 (.raw v) then (Set.univ : Set Unit) else ∅)ᶜ = Set.univ := by
          simp [hq]
        have h2 : (if inQ1 (.compl v) then (Set.univ : Set Unit) else ∅) = Set.univ := by
          simp [hc]
        rw [h1, h2]
  have hI_ncard : ∀ x : Noun V, (I x).ncard = (I₀ x).ncard + (extra x).ncard := by
    intro x
    rw [hI x, ncard_sum_image_union]
  have hinQ1_mono : ∀ {x y : Noun V},
      (I₁ x).ncard ≤ (I₁ y).ncard → (extra x).ncard ≤ (extra y).ncard := by
    intro x y hle
    by_cases hx : inQ1 x
    · have hy : inQ1 y := lt_of_lt_of_le hx (Nat.mul_le_mul_left 2 hle)
      simp [extra, hx, hy]
    · simp [extra, hx]
  have hinQ1_sub : ∀ {x y : Noun V},
      (I₁ x).ncard ≤ (I₁ y).ncard → extra x ⊆ extra y := by
    intro x y hle
    by_cases hx : inQ1 x
    · have hy : inQ1 y := lt_of_lt_of_le hx (Nat.mul_le_mul_left 2 hle)
      simp [extra, hx, hy]
    · simp [extra, hx]
  have hsat : Γ.Satisfies I := by
    rw [Theory.satisfies_iff]
    intro φ hφ
    have h₀ := hI₀ φ hφ
    have h₁ := hI₁ φ hφ
    cases φ with
    | all x y =>
      simp only [Sentence.satisfies_all] at h₀ h₁ ⊢
      rw [hI x, hI y, subset_sum_image_union_iff]
      exact ⟨h₀, hinQ1_sub (Set.ncard_le_ncard h₁ (Set.toFinite _))⟩
    | some x y =>
      simp only [Sentence.satisfies_some] at h₀ ⊢
      obtain ⟨a, ha₁, ha₂⟩ := h₀
      refine ⟨Sum.inl a, ?_, ?_⟩
      · rw [hI x]; exact Or.inl ⟨a, ha₁, rfl⟩
      · rw [hI y]; exact Or.inl ⟨a, ha₂, rfl⟩
    | cardGe x y =>
      simp only [Sentence.satisfies_cardGe] at h₀ h₁ ⊢
      rw [hI_ncard x, hI_ncard y]
      have := hinQ1_mono h₁
      omega
    | cardGt x y =>
      simp only [Sentence.satisfies_cardGt] at h₀ h₁ ⊢
      rw [hI_ncard x, hI_ncard y]
      have := hinQ1_mono (le_of_lt h₁)
      omega
  have hcard : Nat.card (Fin m ⊕ Unit) = ((m + 1 : ℕ+) : ℕ) := by
    simp
  exact (mem_spectrum_iff_exists_type Γ (m + 1)).mpr
    ⟨Fin m ⊕ Unit, hcard, Theory.satisfiableOn_iff.mpr ⟨I, hsat⟩⟩

/-- If an even `m` and any odd `n` both belong to `spectrum Γ`, then every integer `i ≥ m`
belongs to `spectrum Γ` (strengthening Lemma 3.15 `\label{eo_indiscernible}`). -/
theorem Ici_subset_spectrum_of_even_of_odd {V : Type*} {Γ : Theory V} {m n : ℕ+}
    (hm_mem : m ∈ spectrum Γ) (hm_even : Even (m : ℕ))
    (hn_mem : n ∈ spectrum Γ) (hn_odd : Odd (n : ℕ)) :
    ∀ i : ℕ+, m ≤ i → i ∈ spectrum Γ := by
  intro i hmi
  rcases Nat.even_or_odd (i : ℕ) with hi_even | hi_odd
  · exact spectrum_charTheory_subset hm_mem (isHalfTransversal_canonicalHalfTransversal m)
      (evenTailSpectrum_subset_spectrum_charTheory hm_even
        (isHalfTransversal_canonicalHalfTransversal m) (mem_evenTailSpectrum.mpr ⟨hmi, hi_even⟩))
  · have hm1_mem := succ_mem_spectrum_of_odd hm_mem hn_mem hn_odd
    have hm1_odd : Odd ((m + 1 : ℕ+) : ℕ) := by
      rcases hm_even with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [PNat.add_coe, PNat.val_ofNat]
      omega
    have hm1_le : m + 1 ≤ i := by
      have hne : (m : ℕ) ≠ (i : ℕ) := fun heq =>
        Nat.not_even_iff_odd.mpr hi_odd (heq ▸ hm_even)
      have hmi' : (m : ℕ) ≤ (i : ℕ) := (PNat.coe_le_coe m i).mpr hmi
      rw [← PNat.coe_le_coe, PNat.add_coe, PNat.val_ofNat]
      omega
    exact spectrum_charTheory_subset hm1_mem (isHalfTransversal_canonicalHalfTransversal (m + 1))
      (tailSpectrum_subset_spectrum_charTheory hm1_odd _ (mem_tailSpectrum.mpr hm1_le))

/-- If an even `m` and any odd `n` both belong to a spectrum `U`, then every integer `i ≥ m`
belongs to `U` (strengthening Lemma 3.15 `\label{eo_indiscernible}`). -/
theorem IsSpectrum.Ici_subset_of_even_of_odd {U : Set ℕ+} (hU : IsSpectrum U) {m n : ℕ+}
    (hm_mem : m ∈ U) (hm_even : Even (m : ℕ))
    (hn_mem : n ∈ U) (hn_odd : Odd (n : ℕ)) :
    ∀ i : ℕ+, m ≤ i → i ∈ U := by
  obtain ⟨Γ, rfl⟩ := isSpectrum_iff_exists.mp hU
  exact Ici_subset_spectrum_of_even_of_odd hm_mem hm_even hn_mem hn_odd

/-! ### Classification of $S^\dagger(\mathrm{card})$-Spectra and Finite Axiomatizability -/

/-- The spectrum of any $S^\dagger(\mathrm{card})$-theory equals `∅`, `tailSpectrum k`, or
`evenTailSpectrum k` for some `k : ℕ+`. -/
theorem spectrum_eq_empty_or_tail_or_evenTail {V : Type*} (Γ : Theory V) :
    spectrum Γ = ∅ ∨
      (∃ k : ℕ+, spectrum Γ = tailSpectrum k) ∨
      (∃ k : ℕ+, spectrum Γ = evenTailSpectrum k) := by
  classical
  by_cases hne : (spectrum Γ).Nonempty
  · right
    let S : Set ℕ := {k : ℕ | ∃ p ∈ spectrum Γ, (p : ℕ) = k}
    have hS : ∃ k, k ∈ S := by
      obtain ⟨p, hp⟩ := hne
      exact ⟨(p : ℕ), p, hp, rfl⟩
    have hm_ex : ∃ p ∈ spectrum Γ, (p : ℕ) = Nat.find hS := Nat.find_spec hS
    obtain ⟨m, hm_mem, hm_eq⟩ := hm_ex
    have hm_min : ∀ p ∈ spectrum Γ, m ≤ p := by
      intro p hp
      have hle : Nat.find hS ≤ (p : ℕ) := Nat.find_min' hS ⟨p, hp, rfl⟩
      rw [← hm_eq] at hle
      exact (PNat.coe_le_coe m p).mp hle
    rcases Nat.even_or_odd (m : ℕ) with hm_even | hm_odd
    · by_cases hodd : ∃ n ∈ spectrum Γ, Odd (n : ℕ)
      · left
        refine ⟨m, ?_⟩
        obtain ⟨n, hn_mem, hn_odd⟩ := hodd
        ext i
        rw [mem_tailSpectrum]
        constructor
        · exact fun hi => hm_min i hi
        · intro hmi
          exact Ici_subset_spectrum_of_even_of_odd hm_mem hm_even hn_mem hn_odd i hmi
      · right
        refine ⟨m, ?_⟩
        ext i
        rw [mem_evenTailSpectrum]
        constructor
        · intro hi
          refine ⟨hm_min i hi, ?_⟩
          exact Nat.not_odd_iff_even.mp (fun hodd_i => hodd ⟨i, hi, hodd_i⟩)
        · rintro ⟨hmi, hi_even⟩
          exact spectrum_charTheory_subset hm_mem
            (isHalfTransversal_canonicalHalfTransversal m)
            (evenTailSpectrum_subset_spectrum_charTheory hm_even
              (isHalfTransversal_canonicalHalfTransversal m)
              (mem_evenTailSpectrum.mpr ⟨hmi, hi_even⟩))
    · left
      refine ⟨m, ?_⟩
      ext i
      rw [mem_tailSpectrum]
      constructor
      · exact fun hi => hm_min i hi
      · intro hmi
        exact spectrum_charTheory_subset hm_mem
          (isHalfTransversal_canonicalHalfTransversal m)
          (tailSpectrum_subset_spectrum_charTheory hm_odd _ (mem_tailSpectrum.mpr hmi))
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-- A subset `U ⊆ ℕ+` is an $S^\dagger(\mathrm{card})$-spectrum iff it is `∅`, `tailSpectrum k`,
or `evenTailSpectrum k` for some `k : ℕ+`. -/
theorem isSpectrum_iff (U : Set ℕ+) :
    IsSpectrum U ↔
      U = ∅ ∨ (∃ k : ℕ+, U = tailSpectrum k) ∨ (∃ k : ℕ+, U = evenTailSpectrum k) := by
  rw [isSpectrum_iff_exists]
  constructor
  · rintro ⟨Γ, rfl⟩
    exact spectrum_eq_empty_or_tail_or_evenTail Γ
  · rintro (rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨contradictoryTheory 0, spectrum_contradictoryTheory 0⟩
    · exact ⟨tailTheory k, spectrum_tailTheory k⟩
    · exact ⟨evenTailTheory k, spectrum_evenTailTheory k⟩

/-- The spectrum of any theory over an arbitrary raw-variable type `V` is a spectrum in the
canonical `IsSpectrum` sense (realizable over `ℕ`). -/
theorem isSpectrum_spectrum {V : Type*} (Γ : Theory V) : IsSpectrum (spectrum Γ) :=
  (isSpectrum_iff (spectrum Γ)).mpr (spectrum_eq_empty_or_tail_or_evenTail Γ)

private def mapNoun {V W : Type*} (f : V → W) : Noun V → Noun W
  | .raw v => .raw (f v)
  | .compl v => .compl (f v)

private def mapSentence {V W : Type*} (f : V → W) : Sentence V → Sentence W
  | .all x y => .all (mapNoun f x) (mapNoun f y)
  | .some x y => .some (mapNoun f x) (mapNoun f y)
  | .cardGe x y => .cardGe (mapNoun f x) (mapNoun f y)
  | .cardGt x y => .cardGt (mapNoun f x) (mapNoun f y)

private theorem satisfies_mapSentence {V W M : Type*} [Finite M] (f : V → W)
    (I : Interpretation W M) (φ : Sentence V) :
    (mapSentence f φ).Satisfies I ↔
      φ.Satisfies (Interpretation.ofRaw (fun v => I (.raw (f v)))) := by
  have hmap : ∀ x : Noun V,
      I (mapNoun f x) = Interpretation.ofRaw (fun v => I (.raw (f v))) x := by
    intro x
    cases x <;> simp [mapNoun]
  cases φ <;> simp [mapSentence, hmap]

private theorem spectrum_map_equiv {V W : Type*} (e : V ≃ W) (Γ : Theory V) :
    spectrum (mapSentence e '' Γ) = spectrum Γ := by
  ext n
  rw [mem_spectrum_iff_satisfiableOn_fin, mem_spectrum_iff_satisfiableOn_fin,
    Theory.satisfiableOn_iff, Theory.satisfiableOn_iff]
  constructor
  · rintro ⟨I, hI⟩
    rw [Theory.satisfies_iff] at hI
    refine ⟨Interpretation.ofRaw (fun v => I (.raw (e v))),
      (Theory.satisfies_iff _ _).mpr fun φ hφ => ?_⟩
    exact (satisfies_mapSentence e I φ).mp (hI _ ⟨φ, hφ, rfl⟩)
  · rintro ⟨I, hI⟩
    rw [Theory.satisfies_iff] at hI
    refine ⟨Interpretation.ofRaw (fun w => I (.raw (e.symm w))),
      (Theory.satisfies_iff _ _).mpr ?_⟩
    rintro ψ ⟨φ, hφ, rfl⟩
    have hsat := (satisfies_mapSentence e
      (Interpretation.ofRaw (fun w => I (.raw (e.symm w)))) φ).mpr
    have hIeq : Interpretation.ofRaw (fun v =>
        Interpretation.ofRaw (fun w => I (.raw (e.symm w))) (.raw (e v))) = I := by
      ext x
      cases x <;> simp
    rw [hIeq] at hsat
    exact hsat (hI φ hφ)

/-- `IsSpectrum U` holds iff `U` is the spectrum of a theory over raw variables in any fixed
universe `Type u`. -/
theorem isSpectrum_iff_exists_type.{u} (U : Set ℕ+) :
    IsSpectrum U ↔ ∃ (V : Type u) (Γ : Theory V), spectrum Γ = U := by
  constructor
  · intro hU
    obtain ⟨Γ, rfl⟩ := isSpectrum_iff_exists.mp hU
    let e : ℕ ≃ ULift.{u} ℕ := Equiv.ulift.symm
    exact ⟨ULift.{u} ℕ, mapSentence e '' Γ, spectrum_map_equiv e Γ⟩
  · rintro ⟨V, Γ, rfl⟩
    exact isSpectrum_spectrum Γ

/-- Set-level characterization of the collection of all $S^\dagger(\mathrm{card})$-spectra. -/
theorem setOf_isSpectrum_eq :
    {U : Set ℕ+ | IsSpectrum U} =
      {∅} ∪ Set.range tailSpectrum ∪ Set.range evenTailSpectrum := by
  ext U
  simp only [Set.mem_ofPred_eq, isSpectrum_iff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_range, eq_comm]
  tauto

/-- Every spectrum is the spectrum of a finite theory over `ℕ`. -/
theorem IsSpectrum.exists_finite_theory {U : Set ℕ+} (hU : IsSpectrum U) :
    ∃ Γ : Theory ℕ, Γ.Finite ∧ spectrum Γ = U := by
  rcases (isSpectrum_iff U).mp hU with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨contradictoryTheory 0, contradictoryTheory_finite 0, spectrum_contradictoryTheory 0⟩
  · exact ⟨tailTheory k, tailTheory_finite k, spectrum_tailTheory k⟩
  · exact ⟨evenTailTheory k, evenTailTheory_finite k, spectrum_evenTailTheory k⟩

/-- Every $S^\dagger(\mathrm{card})$-theory over any variable type `V` is spectrally equivalent
to a finite theory over `ℕ`. -/
theorem exists_finite_theory_spectrum_eq {V : Type*} (Γ : Theory V) :
    ∃ Γ₀ : Theory ℕ, Γ₀.Finite ∧ spectrum Γ₀ = spectrum Γ :=
  (isSpectrum_spectrum Γ).exists_finite_theory

/-- The positive multiples of `3` do not form an $S^\dagger(\mathrm{card})$-spectrum. -/
theorem not_isSpectrum_threeMul : ¬ IsSpectrum {n : ℕ+ | 3 ∣ (n : ℕ)} := by
  intro h
  obtain ⟨Γ, hΓ⟩ := isSpectrum_iff_exists.mp h
  have h3 : (3 : ℕ+) ∈ spectrum Γ := by
    rw [hΓ]
    simp
  have h4 : (4 : ℕ+) ∈ spectrum Γ :=
    spectrum_charTheory_subset h3 (isHalfTransversal_canonicalHalfTransversal 3)
      (tailSpectrum_subset_spectrum_charTheory (by decide) _ (mem_tailSpectrum.mpr (by decide)))
  rw [hΓ] at h4
  simp only [Set.mem_ofPred_eq, PNat.val_ofNat] at h4
  omega

end Papers.arxiv_2609_24902
