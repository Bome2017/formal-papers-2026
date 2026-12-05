module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Shin Huang, Chao Tian, Krishna
   Narayanan, "Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm
   Constraints", arXiv:2604.08759 (v1), https://arxiv.org/abs/2604.08759. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Probability.ProbabilityMassFunction.Marginal

/-!
# Generative Watermarking System Model, Converse Bound, and Reduced Key Patterns

Formalization of Sections 2–4 of Yu-Shin Huang, Chao Tian, and Krishna Narayanan, "Optimal
Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm Constraints"
(`arXiv:2604.08759v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ProbDist`, `xMarginal`, `zMarginal`, `prodDist`: simplex $\Delta(\alpha)$, marginals, products.
- `WatermarkingEncoder`, `samplerLaw`, `WatermarkingDecoder`, `IsValidEncoder`,
  `IsDistortionlessEncoder`, `IsValidScheme`: encoder, sampler law, decoder, and validity.
- `missDetectionError`, `worstCaseMissDetection`, `worstCaseFalseAlarm`,
  `achievableMissDetection`, `optimalMissDetection`: error rates and minimax objective.
- `AlphaBoundedTotalSum`, `CappedColSum`, `worstCaseFalseAlarm_le_of_alphaBoundedTotalSum`,
  `worstCaseMissDetection_le_of_cappedColSum`, `converse_bound`,
  `converse_bound_optimalMissDetection`: structural conditions and general converse bound.
- `UniversalKey`, `universalKeyDecoder`, `card_universalKey`, `scheme_pushforward_universalKey`,
  `canonicalKeyVec`, `IsReducedKey`, `ReducedKey`, `reducedKeyDecoder`,
  `isReducedKey_iff_unique_pos`, `card_reducedKey`, `decoderPreimage`, `decoderPreimageX`,
  `decoderPreimageKey`: universal keys, $\mathcal{Z}_T^N$, cardinality, and preimage slices.

## Source correspondence (`opt_multibit_WM.tex`, `v1`)

- Section 2.1 (Defs. 1–5): `ProbDist`, `WatermarkingEncoder`, `samplerLaw`, `WatermarkingDecoder`,
  `xMarginal`, `zMarginal`, `prodDist`, `IsValidEncoder`, `IsDistortionlessEncoder`.
- Section 2.2 (Eq. (1)): `missDetectionError`, `toMeasure_real_missDetectionError`,
  `worstCaseMissDetection`, `worstCaseFalseAlarm`.
- Section 3 (Eqs. (1)–(6), Props. 1–2, Thm. 2): `IsValidScheme`, `achievableMissDetection`,
  `achievableMissDetection_eq_encoder`, `optimalMissDetection`, `AlphaBoundedTotalSum`,
  `CappedColSum`, `worstCaseFalseAlarm_le_iff_alphaBoundedTotalSum`, `converse_bound`,
  `converse_bound_optimalMissDetection`.
- Section 4 (Defs. 6–7): `UniversalKey`, `universalKeyDecoder`, `card_universalKey`,
  `scheme_pushforward_universalKey`, `canonicalKeyVec`, `IsReducedKey`, `ReducedKey`,
  `reducedKeyDecoder`, `zeroReducedKey`, `isReducedKey_iff_unique_pos`,
  `reducedKeyEquivOptionEmbedding`, `card_reducedKey`, `card_reducedKey_eq_factorial_div`,
  `decoderPreimage`, `decoderPreimageX`, `decoderPreimageKey`,
  `pairwiseDisjoint_decoderPreimageX_reducedKey`, `not_card_universalKey_le_pow` (see
  `README.md#formalization-notes`).
-/

@[expose] public section

open scoped BigOperators ENNReal
open ProbabilityTheory MeasureTheory

namespace Papers.arxiv_2604_08759

universe u

section SystemModel

variable {𝒳 : Type*} {𝒵 : Type*}

/-- The probability simplex $\Delta(\alpha)$ on a finite type $\alpha$. -/
abbrev ProbDist (α : Type*) [Fintype α] : Type _ := {p : α → ℝ // IsProbDist p}

/-- The $\mathcal{X}$-marginal $\sum_{\zeta \in \mathcal{Z}} P(x, \zeta)$. -/
def xMarginal [Fintype 𝒵] (P : 𝒳 × 𝒵 → ℝ) (x : 𝒳) : ℝ := ∑ ζ : 𝒵, P (x, ζ)
/-- Unfolding formula for `xMarginal`. -/
lemma xMarginal_def [Fintype 𝒵] (P : 𝒳 × 𝒵 → ℝ) : xMarginal P = fun x ↦ ∑ ζ, P (x, ζ) := rfl
/-- Pointwise evaluation of `xMarginal`. -/
@[simp, grind =]
lemma xMarginal_apply [Fintype 𝒵] (P : 𝒳 × 𝒵 → ℝ) (x : 𝒳) : xMarginal P x = ∑ ζ, P (x, ζ) := rfl

/-- The $\mathcal{Z}$-marginal $\sum_{x \in \mathcal{X}} P(x, \zeta)$. -/
def zMarginal [Fintype 𝒳] (P : 𝒳 × 𝒵 → ℝ) (ζ : 𝒵) : ℝ := ∑ x : 𝒳, P (x, ζ)
/-- Unfolding formula for `zMarginal`. -/
lemma zMarginal_def [Fintype 𝒳] (P : 𝒳 × 𝒵 → ℝ) : zMarginal P = fun ζ ↦ ∑ x, P (x, ζ) := rfl
/-- Pointwise evaluation of `zMarginal`. -/
@[simp, grind =]
lemma zMarginal_apply [Fintype 𝒳] (P : 𝒳 × 𝒵 → ℝ) (ζ : 𝒵) : zMarginal P ζ = ∑ x, P (x, ζ) := rfl

/-- The independent product $(Q_X \otimes P_Z)(x, \zeta) = Q_X(x) \, P_Z(\zeta)$. -/
def prodDist (Q_X : 𝒳 → ℝ) (P_Z : 𝒵 → ℝ) (p : 𝒳 × 𝒵) : ℝ := Q_X p.1 * P_Z p.2
/-- Unfolding formula for `prodDist`. -/
lemma prodDist_def (Q_X : 𝒳 → ℝ) (P_Z : 𝒵 → ℝ) : prodDist Q_X P_Z = fun p ↦ Q_X p.1 * P_Z p.2 :=
  rfl
/-- Pointwise evaluation of `prodDist`. -/
@[simp, grind =]
lemma prodDist_apply (Q_X : 𝒳 → ℝ) (P_Z : 𝒵 → ℝ) (x : 𝒳) (ζ : 𝒵) :
    prodDist Q_X P_Z (x, ζ) = Q_X x * P_Z ζ := rfl

/-- The $\mathcal{X}$-marginal of a joint probability distribution is a probability distribution. -/
lemma isProbDist_xMarginal [Fintype 𝒳] [Fintype 𝒵] {P : 𝒳 × 𝒵 → ℝ} (hP : IsProbDist P) :
    IsProbDist (xMarginal P) := isProbDist_iff.mpr ⟨fun x ↦ Finset.sum_nonneg fun ζ _ ↦
  hP.nonneg (x, ζ), by simp only [xMarginal_apply, ← Fintype.sum_prod_type]; exact hP.sum_eq_one⟩

/-- The $\mathcal{Z}$-marginal of a joint probability distribution is a probability distribution. -/
lemma isProbDist_zMarginal [Fintype 𝒳] [Fintype 𝒵] {P : 𝒳 × 𝒵 → ℝ} (hP : IsProbDist P) :
    IsProbDist (zMarginal P) := isProbDist_iff.mpr ⟨fun ζ ↦ Finset.sum_nonneg fun x _ ↦
  hP.nonneg (x, ζ), by
    simp only [zMarginal_apply, ← Fintype.sum_prod_type_right]; exact hP.sum_eq_one⟩

/-- The product of two probability distributions is a joint probability distribution. -/
lemma isProbDist_prodDist [Fintype 𝒳] [Fintype 𝒵] {Q_X : 𝒳 → ℝ} {P_Z : 𝒵 → ℝ}
    (hQ : IsProbDist Q_X) (hZ : IsProbDist P_Z) : IsProbDist (prodDist Q_X P_Z) :=
  isProbDist_iff.mpr ⟨fun p ↦ mul_nonneg (hQ.nonneg p.1) (hZ.nonneg p.2), by
    rw [Fintype.sum_prod_type]
    simp only [prodDist_apply, ← Finset.mul_sum, hZ.sum_eq_one, mul_one, hQ.sum_eq_one]⟩

/-- Summing `prodDist Q_X P_Z` over $\mathcal{Z}$ recovers `Q_X` when `IsProbDist P_Z`. -/
lemma xMarginal_prodDist [Fintype 𝒵] (Q_X : 𝒳 → ℝ) {P_Z : 𝒵 → ℝ} (hZ : IsProbDist P_Z) :
    xMarginal (prodDist Q_X P_Z) = Q_X := by
  ext x; simp only [xMarginal_apply, prodDist_apply, ← Finset.mul_sum, hZ.sum_eq_one, mul_one]

/-- Summing `prodDist Q_X P_Z` over $\mathcal{X}$ recovers `P_Z` when `IsProbDist Q_X`. -/
lemma zMarginal_prodDist [Fintype 𝒳] {Q_X : 𝒳 → ℝ} (hQ : IsProbDist Q_X) (P_Z : 𝒵 → ℝ) :
    zMarginal (prodDist Q_X P_Z) = P_Z := by
  ext ζ; simp only [zMarginal_apply, prodDist_apply, ← Finset.sum_mul, hQ.sum_eq_one, one_mul]

/-- A watermarking encoder mapping $m \in [0:T]$ and $P_X : \mathcal{X} \to \mathbb{R}$ to a
joint distribution on $\mathcal{X} \times \mathcal{Z}$. -/
abbrev WatermarkingEncoder (𝒳 𝒵 : Type*) (T : ℕ) : Type _ :=
  Fin (T + 1) → (𝒳 → ℝ) → (𝒳 × 𝒵 → ℝ)

/-- The sampling probability measure on $\mathcal{X} \times \mathcal{Z}$ induced by $p$. -/
noncomputable def samplerLaw [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (p : ProbDist (𝒳 × 𝒵)) : Measure (𝒳 × 𝒵) := p.2.toPMF.toMeasure
/-- Unfolding formula for `samplerLaw`. -/
lemma samplerLaw_def [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    (p : ProbDist (𝒳 × 𝒵)) : samplerLaw p = p.2.toPMF.toMeasure := rfl
/-- Every `samplerLaw p` is a probability measure. -/
lemma isProbabilityMeasure_samplerLaw [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] (p : ProbDist (𝒳 × 𝒵)) : IsProbabilityMeasure (samplerLaw p) :=
  PMF.toMeasure.isProbabilityMeasure p.2.toPMF

/-- A deterministic watermarking decoder $\gamma : \mathcal{X} \times \mathcal{Z} \to [0:T]$. -/
abbrev WatermarkingDecoder (𝒳 𝒵 : Type*) (T : ℕ) : Type _ := 𝒳 → 𝒵 → Fin (T + 1)

section FiniteModel
variable [Fintype 𝒳] [Fintype 𝒵] {T : ℕ}

/-- Validity predicate for a watermarking encoder: for every $P_X \in \Delta(\mathcal{X})$, each
$f(m, P_X)$ lies in $\Delta(\mathcal{X} \times \mathcal{Z})$, the $\mathcal{X}$-marginals agree
across $m \in [1:T]$, and a common key marginal $P_Z \in \Delta(\mathcal{Z})$ satisfies
$f(0, P_X) = P_X \otimes P_Z$. -/
def IsValidEncoder (f : WatermarkingEncoder 𝒳 𝒵 T) : Prop :=
  ∀ P_X : 𝒳 → ℝ, IsProbDist P_X →
    (∀ m : Fin (T + 1), IsProbDist (f m P_X)) ∧
    (∀ m₁ m₂ : Fin T, xMarginal (f m₁.succ P_X) = xMarginal (f m₂.succ P_X)) ∧
    ∃ P_Z : 𝒵 → ℝ, IsProbDist P_Z ∧
      (∀ m : Fin T, zMarginal (f m.succ P_X) = P_Z) ∧ f 0 P_X = prodDist P_X P_Z
/-- Unfolding formula for `IsValidEncoder`. -/
lemma isValidEncoder_def (f : WatermarkingEncoder 𝒳 𝒵 T) :
    IsValidEncoder f = (∀ P_X : 𝒳 → ℝ, IsProbDist P_X →
      (∀ m : Fin (T + 1), IsProbDist (f m P_X)) ∧
      (∀ m₁ m₂ : Fin T, xMarginal (f m₁.succ P_X) = xMarginal (f m₂.succ P_X)) ∧
      ∃ P_Z : 𝒵 → ℝ, IsProbDist P_Z ∧
        (∀ m : Fin T, zMarginal (f m.succ P_X) = P_Z) ∧ f 0 P_X = prodDist P_X P_Z) := rfl

/-- Characterization of `IsValidEncoder` for $0 < T$ via pairwise marginal invariance. -/
lemma isValidEncoder_iff_of_pos (hT : 0 < T) (f : WatermarkingEncoder 𝒳 𝒵 T) :
    IsValidEncoder f ↔ ∀ P_X : 𝒳 → ℝ, IsProbDist P_X →
      (∀ m : Fin (T + 1), IsProbDist (f m P_X)) ∧
      (∀ m₁ m₂ : Fin T, xMarginal (f m₁.succ P_X) = xMarginal (f m₂.succ P_X)) ∧
      (∀ m₁ m₂ : Fin T, zMarginal (f m₁.succ P_X) = zMarginal (f m₂.succ P_X)) ∧
      f 0 P_X = prodDist P_X (zMarginal (f (⟨0, hT⟩ : Fin T).succ P_X)) :=
  ⟨fun hf P_X hPX ↦ let ⟨hp, hx, _, _, hz, hf0⟩ := hf P_X hPX
    ⟨hp, hx, fun m₁ m₂ ↦ by rw [hz m₁, hz m₂], by rw [hz ⟨0, hT⟩, hf0]⟩,
   fun hf P_X hPX ↦ let ⟨hp, hx, hz, hf0⟩ := hf P_X hPX
    ⟨hp, hx, _, isProbDist_zMarginal (hp _), fun m ↦ hz m ⟨0, hT⟩, hf0⟩⟩

/-- A valid encoder $f$ is distortionless if `xMarginal (f m.succ P_X) = P_X` for all
$P_X \in \Delta(\mathcal{X})$ and $m \in \mathrm{Fin}\,T$. -/
def IsDistortionlessEncoder (f : WatermarkingEncoder 𝒳 𝒵 T) : Prop :=
  IsValidEncoder f ∧ ∀ P_X : 𝒳 → ℝ, IsProbDist P_X → ∀ m : Fin T, xMarginal (f m.succ P_X) = P_X
/-- Unfolding formula for `IsDistortionlessEncoder`. -/
lemma isDistortionlessEncoder_def (f : WatermarkingEncoder 𝒳 𝒵 T) :
    IsDistortionlessEncoder f = (IsValidEncoder f ∧
      ∀ P_X : 𝒳 → ℝ, IsProbDist P_X → ∀ m : Fin T, xMarginal (f m.succ P_X) = P_X) := rfl

/-- Fixed-$P_X$ scheme validity: $P_Z \in \Delta(\mathcal{Z})$ and each $P_m \in
\Delta(\mathcal{X} \times \mathcal{Z})$ has marginals $P_X$ and $P_Z$. -/
def IsValidScheme (P_X : 𝒳 → ℝ) (P_Z : 𝒵 → ℝ) (P_m : Fin T → 𝒳 × 𝒵 → ℝ) : Prop :=
  IsProbDist P_Z ∧ ∀ m : Fin T,
    IsProbDist (P_m m) ∧ xMarginal (P_m m) = P_X ∧ zMarginal (P_m m) = P_Z
/-- Unfolding formula for `IsValidScheme`. -/
lemma isValidScheme_def (P_X : 𝒳 → ℝ) (P_Z : 𝒵 → ℝ) (P_m : Fin T → 𝒳 × 𝒵 → ℝ) :
    IsValidScheme P_X P_Z P_m = (IsProbDist P_Z ∧ ∀ m : Fin T,
      IsProbDist (P_m m) ∧ xMarginal (P_m m) = P_X ∧ zMarginal (P_m m) = P_Z) := rfl

section ValidSchemeProj
variable {P_X : 𝒳 → ℝ} {P_Z : 𝒵 → ℝ} {P_m : Fin T → 𝒳 × 𝒵 → ℝ}
/-- Key distribution component of `IsValidScheme`. -/
lemma IsValidScheme.isProbDist_P_Z (h : IsValidScheme P_X P_Z P_m) : IsProbDist P_Z := h.1
/-- Joint distribution component of `IsValidScheme`. -/
lemma IsValidScheme.isProbDist_P_m (h : IsValidScheme P_X P_Z P_m) (m : Fin T) :
    IsProbDist (P_m m) := (h.2 m).1
/-- Token marginal invariance in `IsValidScheme`. -/
lemma IsValidScheme.xMarginal_eq (h : IsValidScheme P_X P_Z P_m) (m : Fin T) :
    xMarginal (P_m m) = P_X := (h.2 m).2.1
/-- Key marginal invariance in `IsValidScheme`. -/
lemma IsValidScheme.zMarginal_eq (h : IsValidScheme P_X P_Z P_m) (m : Fin T) :
    zMarginal (P_m m) = P_Z := (h.2 m).2.2
/-- When $0 < T$, any valid scheme for $P_X$ forces `IsProbDist P_X`. -/
lemma IsValidScheme.isProbDist_P_X (hT : 0 < T) (h : IsValidScheme P_X P_Z P_m) :
    IsProbDist P_X := by
  rw [← h.xMarginal_eq ⟨0, hT⟩]; exact isProbDist_xMarginal (h.isProbDist_P_m ⟨0, hT⟩)
end ValidSchemeProj

/-- Evaluating a distortionless encoder at $P_X \in \Delta(\mathcal{X})$ yields a valid scheme. -/
lemma exists_isValidScheme_of_isDistortionlessEncoder {f : WatermarkingEncoder 𝒳 𝒵 T}
    (hf : IsDistortionlessEncoder f) {P_X : 𝒳 → ℝ} (hPX : IsProbDist P_X) :
    ∃ P_Z : 𝒵 → ℝ, IsValidScheme P_X P_Z (fun m ↦ f m.succ P_X) ∧
      f 0 P_X = prodDist P_X P_Z := by
  rcases hf.1 P_X hPX with ⟨hp, _, P_Z, hPZ, hz, hf0⟩
  exact ⟨P_Z, ⟨hPZ, fun m ↦ ⟨hp m.succ, hf.2 P_X hPX m, hz m⟩⟩, hf0⟩

/-- Any valid scheme `(P_Z, P_m)` at $P_X$ extends to a distortionless encoder matching `P_m`. -/
lemma exists_isDistortionlessEncoder_of_isValidScheme (P_X : 𝒳 → ℝ) {P_Z : 𝒵 → ℝ}
    {P_m : Fin T → 𝒳 × 𝒵 → ℝ} (hScheme : IsValidScheme P_X P_Z P_m) :
    ∃ f : WatermarkingEncoder 𝒳 𝒵 T, IsDistortionlessEncoder f ∧
      f 0 P_X = prodDist P_X P_Z ∧ (∀ m : Fin T, zMarginal (f m.succ P_X) = P_Z) ∧
      (fun m : Fin T ↦ f m.succ P_X) = P_m := by
  classical
  let f : WatermarkingEncoder 𝒳 𝒵 T := fun m Q_X ↦
    Fin.cases (prodDist Q_X P_Z) (fun k ↦ if Q_X = P_X then P_m k else prodDist Q_X P_Z) m
  have hf_valid : IsValidEncoder f := fun Q_X hQX ↦ by
    refine ⟨fun m ↦ ?_, fun m₁ m₂ ↦ ?_, P_Z, hScheme.1, fun m ↦ ?_, rfl⟩
    · refine Fin.cases (isProbDist_prodDist hQX hScheme.1) (fun k ↦ ?_) m
      by_cases hq : Q_X = P_X
      · simpa [f, hq] using hScheme.isProbDist_P_m k
      · simpa [f, hq] using isProbDist_prodDist hQX hScheme.1
    · by_cases hq : Q_X = P_X <;>
        [simp [f, hq, hScheme.xMarginal_eq]; simp [f, hq, xMarginal_prodDist Q_X hScheme.1]]
    · by_cases hq : Q_X = P_X <;>
        [simp [f, hq, hScheme.zMarginal_eq]; simp [f, hq, zMarginal_prodDist hQX P_Z]]
  refine ⟨f, ⟨hf_valid, fun Q_X hQX m ↦ ?_⟩,
    rfl, fun m ↦ by simp [f, hScheme.zMarginal_eq m], by ext m p; simp [f]⟩
  by_cases hq : Q_X = P_X <;>
    [simp [f, hq, hScheme.xMarginal_eq]; simp [f, hq, xMarginal_prodDist Q_X hScheme.1]]

/-- Hypothesis-testing error probability $\beta_m(P, \gamma) = \sum_{x, \zeta}
P(x, \zeta)\,\mathbf{1}\{\gamma(x, \zeta) \ne m\}$ for $m \in [0:T]$. -/
def missDetectionError (P : 𝒳 × 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒳 𝒵 T) (m : Fin (T + 1)) : ℝ :=
  ∑ x : 𝒳, ∑ ζ : 𝒵, if γ x ζ ≠ m then P (x, ζ) else 0
/-- Unfolding formula for `missDetectionError`. -/
lemma missDetectionError_def (P : 𝒳 × 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒳 𝒵 T) (m : Fin (T + 1)) :
    missDetectionError P γ m = ∑ x : 𝒳, ∑ ζ : 𝒵, if γ x ζ ≠ m then P (x, ζ) else 0 := rfl

/-- Nonnegativity of `missDetectionError` for nonnegative functions $P$. -/
lemma missDetectionError_nonneg {P : 𝒳 × 𝒵 → ℝ} (hP : ∀ q, 0 ≤ P q)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) (m : Fin (T + 1)) : 0 ≤ missDetectionError P γ m :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> [exact hP _; exact le_rfl]

/-- Complement formula $\beta_m(P, \gamma) = 1 - \sum_{x, \zeta} P(x, \zeta)\,
\mathbf{1}\{\gamma(x, \zeta) = m\}$ when `IsProbDist P`. -/
lemma missDetectionError_eq_one_sub {P : 𝒳 × 𝒵 → ℝ} (hP : IsProbDist P)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) (m : Fin (T + 1)) :
    missDetectionError P γ m = 1 - ∑ x : 𝒳, ∑ ζ : 𝒵, if γ x ζ = m then P (x, ζ) else 0 := by
  have hsum : (∑ x : 𝒳, ∑ ζ : 𝒵, if γ x ζ ≠ m then P (x, ζ) else 0) +
      (∑ x : 𝒳, ∑ ζ : 𝒵, if γ x ζ = m then P (x, ζ) else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hinner : (∑ x : 𝒳, ((∑ ζ : 𝒵, if γ x ζ ≠ m then P (x, ζ) else 0) +
        ∑ ζ : 𝒵, if γ x ζ = m then P (x, ζ) else 0)) = ∑ x : 𝒳, ∑ ζ : 𝒵, P (x, ζ) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ζ _ ↦ by split_ifs <;> simp_all
    rw [hinner, ← Fintype.sum_prod_type]; exact hP.sum_eq_one
  linarith [missDetectionError_def P γ m]

/-- Upper bound $\beta_m(P, \gamma) \le 1$ when `IsProbDist P`. -/
lemma missDetectionError_le_one {P : 𝒳 × 𝒵 → ℝ} (hP : IsProbDist P)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) (m : Fin (T + 1)) : missDetectionError P γ m ≤ 1 := by
  rw [missDetectionError_eq_one_sub hP γ m]
  have hnn : 0 ≤ ∑ x : 𝒳, ∑ ζ : 𝒵, if γ x ζ = m then P (x, ζ) else 0 := Finset.sum_nonneg
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hP.nonneg _; exact le_rfl]
  linarith

/-- Measure-theoretic identification: `missDetectionError P γ m` equals the real mass of
$\{(x, \zeta) \mid \gamma(x, \zeta) \ne m\}$ under `hP.toPMF.toMeasure`. -/
theorem toMeasure_real_missDetectionError [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵] {P : 𝒳 × 𝒵 → ℝ} (hP : IsProbDist P)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) (m : Fin (T + 1)) :
    hP.toPMF.toMeasure.real {q : 𝒳 × 𝒵 | γ q.1 q.2 ≠ m} = missDetectionError P γ m := by
  classical
  rw [Measure.real, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun q _ ↦ by by_cases hq : γ q.1 q.2 ≠ m <;> simp [hq],
    missDetectionError_def, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ζ _ ↦ by
    by_cases hq : γ x ζ ≠ m <;> simp [hq, hP.nonneg (x, ζ)]

/-- Specialization of `toMeasure_real_missDetectionError` to `samplerLaw p`. -/
theorem samplerLaw_real_missDetectionError [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵] (p : ProbDist (𝒳 × 𝒵))
    (γ : WatermarkingDecoder 𝒳 𝒵 T) (m : Fin T) :
    (samplerLaw p).real {q : 𝒳 × 𝒵 | γ q.1 q.2 ≠ m.succ} = missDetectionError p.1 γ m.succ :=
  toMeasure_real_missDetectionError p.2 γ m.succ

/-- Measure-theoretic identification for $H_0$: the false-alarm event under the product measure
of `Q_X` and `P_Z` has real mass `missDetectionError (prodDist Q_X P_Z) γ 0`. -/
theorem prod_toMeasure_real_falseAlarm [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵] {Q_X : 𝒳 → ℝ} (hQX : IsProbDist Q_X)
    {P_Z : 𝒵 → ℝ} (hPZ : IsProbDist P_Z) (γ : WatermarkingDecoder 𝒳 𝒵 T) :
    (hQX.toPMF.toMeasure.prod hPZ.toPMF.toMeasure).real {q : 𝒳 × 𝒵 | γ q.1 q.2 ≠ 0} =
      missDetectionError (prodDist Q_X P_Z) γ 0 := by
  classical
  let s : Finset (𝒳 × 𝒵) := Finset.univ.filter fun q ↦ γ q.1 q.2 ≠ 0
  have hs : {q : 𝒳 × 𝒵 | γ q.1 q.2 ≠ 0} = ⋃ q ∈ s, ({q} : Set (𝒳 × 𝒵)) := by ext q; simp [s]
  rw [hs, measureReal_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
    (fun q _ ↦ measurableSet_singleton q)]
  have hterm : ∑ q ∈ s, (hQX.toPMF.toMeasure.prod hPZ.toPMF.toMeasure).real {q} =
      ∑ q ∈ s, Q_X q.1 * P_Z q.2 := Finset.sum_congr rfl fun ⟨x, ζ⟩ _ ↦ by
    rw [PMF.real_prod_toMeasure_singleton, hQX.toReal_toPMF_apply, hPZ.toReal_toPMF_apply]
    · exact measurableSet_singleton x
    · exact measurableSet_singleton ζ
  rw [hterm, Finset.sum_filter, missDetectionError_def, Fintype.sum_prod_type]; rfl

/-- Expanding `missDetectionError (prodDist Q_X P_Z) γ 0` over $x \in \mathcal{X}$ and
$m \in \mathrm{Fin}\,T$. -/
lemma missDetectionError_prodDist_zero (Q_X : 𝒳 → ℝ) (P_Z : 𝒵 → ℝ)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) :
    missDetectionError (prodDist Q_X P_Z) γ 0 =
      ∑ x : 𝒳, Q_X x * ∑ m : Fin T, ∑ ζ : 𝒵, if γ x ζ = m.succ then P_Z ζ else 0 := by
  rw [missDetectionError_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsplit : (∑ ζ : 𝒵, if γ x ζ ≠ 0 then prodDist Q_X P_Z (x, ζ) else 0) =
      ∑ ζ : 𝒵, ∑ m : Fin T, if γ x ζ = m.succ then Q_X x * P_Z ζ else 0 := by
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rcases Fin.eq_zero_or_eq_succ (γ x ζ) with h0 | ⟨m₀, hm₀⟩
    · simp [h0, eq_comm, Fin.succ_ne_zero]
    · simp only [hm₀, Fin.succ_ne_zero, ne_eq, not_false_eq_true, ↓reduceIte, prodDist_apply]
      rw [Finset.sum_eq_single m₀]; exacts [by simp, fun m _ hm ↦ by simp [hm.symm],
        fun hm ↦ False.elim (hm (Finset.mem_univ _))]
  rw [hsplit, Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ζ _ ↦ by split_ifs <;> ring

/-- The worst-case miss-detection error $\max_{m \in [1:T]} \beta_m(P_m, \gamma)$. -/
noncomputable def worstCaseMissDetection (P_m : Fin T → 𝒳 × 𝒵 → ℝ)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) : ℝ :=
  ⨆ m : Fin T, missDetectionError (P_m m) γ m.succ
/-- Unfolding formula for `worstCaseMissDetection`. -/
lemma worstCaseMissDetection_def (P_m : Fin T → 𝒳 × 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒳 𝒵 T) :
    worstCaseMissDetection P_m γ = ⨆ m : Fin T, missDetectionError (P_m m) γ m.succ := rfl

/-- Each message's miss-detection error is at most `worstCaseMissDetection`. -/
lemma missDetectionError_le_worstCaseMissDetection (P_m : Fin T → 𝒳 × 𝒵 → ℝ)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) (m : Fin T) :
    missDetectionError (P_m m) γ m.succ ≤ worstCaseMissDetection P_m γ := by
  rw [worstCaseMissDetection_def]
  exact le_ciSup
    (Set.Finite.bddAbove (Set.finite_range fun k : Fin T ↦ missDetectionError (P_m k) γ k.succ)) m

/-- Characterization of `worstCaseMissDetection P_m γ ≤ r` when $0 < T$. -/
lemma worstCaseMissDetection_le_iff (hT : 0 < T) (P_m : Fin T → 𝒳 × 𝒵 → ℝ)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) (r : ℝ) :
    worstCaseMissDetection P_m γ ≤ r ↔ ∀ m : Fin T, missDetectionError (P_m m) γ m.succ ≤ r :=
  ⟨fun h m ↦ (missDetectionError_le_worstCaseMissDetection P_m γ m).trans h,
   fun h ↦ let : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩; ciSup_le h⟩

/-- Nonnegativity of `worstCaseMissDetection` when every $P_m$ is nonnegative. -/
lemma worstCaseMissDetection_nonneg {P_m : Fin T → 𝒳 × 𝒵 → ℝ} (hP : ∀ m q, 0 ≤ P_m m q)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) : 0 ≤ worstCaseMissDetection P_m γ := by
  by_cases hT : 0 < T
  · exact (missDetectionError_nonneg (hP ⟨0, hT⟩) γ _).trans
      (missDetectionError_le_worstCaseMissDetection P_m γ ⟨0, hT⟩)
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT; subst hT0; simp [worstCaseMissDetection_def]

/-- The worst-case false-alarm probability $\sup_{Q_X \in \Delta(\mathcal{X})}
\beta_0(Q_X \otimes P_Z, \gamma)$. -/
noncomputable def worstCaseFalseAlarm (P_Z : 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒳 𝒵 T) : ℝ :=
  sSup {r : ℝ | ∃ Q_X : 𝒳 → ℝ, IsProbDist Q_X ∧ r = missDetectionError (prodDist Q_X P_Z) γ 0}
/-- Unfolding formula for `worstCaseFalseAlarm`. -/
lemma worstCaseFalseAlarm_def (P_Z : 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒳 𝒵 T) :
    worstCaseFalseAlarm P_Z γ = sSup {r : ℝ | ∃ Q_X : 𝒳 → ℝ, IsProbDist Q_X ∧
      r = missDetectionError (prodDist Q_X P_Z) γ 0} := rfl

/-- Boundedness above of the false-alarm values over $Q_X \in \Delta(\mathcal{X})$. -/
lemma bddAbove_falseAlarmSet (P_Z : 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒳 𝒵 T) :
    BddAbove {r : ℝ | ∃ Q_X : 𝒳 → ℝ, IsProbDist Q_X ∧
      r = missDetectionError (prodDist Q_X P_Z) γ 0} := by
  refine ⟨∑ _x : 𝒳, ∑ ζ : 𝒵, |P_Z ζ|, fun r ⟨Q_X, hQ, hr⟩ ↦ ?_⟩
  rw [hr, missDetectionError_def]; refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun ζ _ ↦ ?_
  split_ifs
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hQ.1 x)).trans
      ((mul_le_mul_of_nonneg_right (hQ.le_one x) (abs_nonneg _)).trans (one_mul _).le)
  · exact abs_nonneg _

/-- Any $Q_X \in \Delta(\mathcal{X})$ has false-alarm error at most `worstCaseFalseAlarm P_Z γ`.
-/
lemma missDetectionError_prodDist_le_worstCaseFalseAlarm {Q_X : 𝒳 → ℝ} (hQ : IsProbDist Q_X)
    (P_Z : 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒳 𝒵 T) :
    missDetectionError (prodDist Q_X P_Z) γ 0 ≤ worstCaseFalseAlarm P_Z γ :=
  le_csSup (bddAbove_falseAlarmSet P_Z γ) ⟨Q_X, hQ, rfl⟩

/-- Exact supremum formula for `worstCaseFalseAlarm`:
$\sup_{x \in \mathcal{X}} \sum_{m \in [1:T]} \sum_{\zeta : \gamma(x, \zeta) = m} P_Z(\zeta)$. -/
theorem worstCaseFalseAlarm_eq_iSup (P_Z : 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒳 𝒵 T) :
    worstCaseFalseAlarm P_Z γ =
      ⨆ x : 𝒳, ∑ m : Fin T, ∑ ζ : 𝒵, if γ x ζ = m.succ then P_Z ζ else 0 := by
  classical
  let c : 𝒳 → ℝ := fun x ↦ ∑ m : Fin T, ∑ ζ : 𝒵, if γ x ζ = m.succ then P_Z ζ else 0
  change worstCaseFalseAlarm P_Z γ = ⨆ x : 𝒳, c x
  by_cases hX : Nonempty 𝒳
  · refine le_antisymm ?_ ?_
    · refine csSup_le (let ⟨x₀⟩ := hX; ⟨_, _, isProbDist_ite_eq x₀, rfl⟩) ?_
      rintro r ⟨Q_X, hQ, rfl⟩; rw [missDetectionError_prodDist_zero]
      calc ∑ x : 𝒳, Q_X x * c x ≤ ∑ x : 𝒳, Q_X x * (⨆ y : 𝒳, c y) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (le_ciSup (Set.Finite.bddAbove (Set.finite_range c)) x) (hQ.nonneg x)
        _ = ⨆ y : 𝒳, c y := by rw [← Finset.sum_mul, hQ.sum_eq_one, one_mul]
    · refine ciSup_le fun x₀ ↦ ?_
      have hdirac := missDetectionError_prodDist_le_worstCaseFalseAlarm (isProbDist_ite_eq x₀) P_Z γ
      rw [missDetectionError_prodDist_zero] at hdirac; simpa [c] using hdirac
  · have : IsEmpty 𝒳 := not_nonempty_iff.mp hX
    have hempty : {r : ℝ | ∃ Q_X : 𝒳 → ℝ, IsProbDist Q_X ∧
        r = missDetectionError (prodDist Q_X P_Z) γ 0} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      exact fun _ hQ ↦ False.elim (not_nonempty_iff.mpr ‹IsEmpty 𝒳› hQ.nonempty)
    rw [worstCaseFalseAlarm_def, hempty, Real.sSup_empty]; simp [iSup_of_empty']

/-- Nonnegativity of `worstCaseFalseAlarm` when $P_Z$ is nonnegative. -/
lemma worstCaseFalseAlarm_nonneg {P_Z : 𝒵 → ℝ} (hPZ : ∀ ζ, 0 ≤ P_Z ζ)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) : 0 ≤ worstCaseFalseAlarm P_Z γ := by
  rw [worstCaseFalseAlarm_eq_iSup]
  by_cases hX : Nonempty 𝒳
  · obtain ⟨x₀⟩ := hX
    refine le_trans ?_ (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) x₀)
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun ζ _ ↦ by
      split_ifs <;> [exact hPZ ζ; exact le_rfl]
  · have : IsEmpty 𝒳 := not_nonempty_iff.mp hX; simp [iSup_of_empty']

end FiniteModel

/-- The set of worst-case miss-detection errors achievable by valid schemes on $\mathcal{X}$ with
key space in the same universe and worst-case false-alarm probability at most $\alpha$. -/
def achievableMissDetection (𝒳 : Type u) [Fintype 𝒳] (T : ℕ) (α : ℝ) (P_X : 𝒳 → ℝ) : Set ℝ :=
  {r : ℝ | ∃ (𝒵 : Type u) (_ : Fintype 𝒵) (P_Z : 𝒵 → ℝ) (P_m : Fin T → 𝒳 × 𝒵 → ℝ)
    (γ : WatermarkingDecoder 𝒳 𝒵 T), IsValidScheme P_X P_Z P_m ∧
    worstCaseFalseAlarm P_Z γ ≤ α ∧ r = worstCaseMissDetection P_m γ}
/-- Unfolding formula for `achievableMissDetection`. -/
lemma achievableMissDetection_def (𝒳 : Type u) [Fintype 𝒳] (T : ℕ) (α : ℝ) (P_X : 𝒳 → ℝ) :
    achievableMissDetection 𝒳 T α P_X =
      {r : ℝ | ∃ (𝒵 : Type u) (_ : Fintype 𝒵) (P_Z : 𝒵 → ℝ) (P_m : Fin T → 𝒳 × 𝒵 → ℝ)
        (γ : WatermarkingDecoder 𝒳 𝒵 T), IsValidScheme P_X P_Z P_m ∧
        worstCaseFalseAlarm P_Z γ ≤ α ∧ r = worstCaseMissDetection P_m γ} := rfl

/-- Equivalence between `achievableMissDetection` and the distortionless-encoder formulation. -/
lemma achievableMissDetection_eq_encoder (𝒳 : Type u) [Fintype 𝒳] (T : ℕ) (α : ℝ)
    {P_X : 𝒳 → ℝ} (hPX : IsProbDist P_X) :
    achievableMissDetection 𝒳 T α P_X =
      {r : ℝ | ∃ (𝒵 : Type u) (_ : Fintype 𝒵) (f : WatermarkingEncoder 𝒳 𝒵 T)
        (γ : WatermarkingDecoder 𝒳 𝒵 T) (P_Z : 𝒵 → ℝ),
        IsDistortionlessEncoder f ∧ IsProbDist P_Z ∧
        (∀ m : Fin T, zMarginal (f m.succ P_X) = P_Z) ∧ worstCaseFalseAlarm P_Z γ ≤ α ∧
        r = worstCaseMissDetection (fun m ↦ f m.succ P_X) γ} := by
  ext r; constructor
  · rintro ⟨𝒵, _, P_Z, P_m, γ, hScheme, hFA, rfl⟩
    obtain ⟨f, hf_dist, _, hf_z, hf_m⟩ :=
      exists_isDistortionlessEncoder_of_isValidScheme P_X hScheme
    exact ⟨𝒵, inferInstance, f, γ, P_Z, hf_dist, hScheme.1, hf_z, hFA, by rw [hf_m]⟩
  · rintro ⟨𝒵, _, f, γ, P_Z, hf_dist, hPZ, hf_z, hFA, rfl⟩
    exact ⟨𝒵, inferInstance, P_Z, fun m ↦ f m.succ P_X, γ,
      ⟨hPZ, fun m ↦ ⟨(hf_dist.1 P_X hPX).1 m.succ, hf_dist.2 P_X hPX m, hf_z m⟩⟩, hFA, rfl⟩

/-- Nonemptiness of `achievableMissDetection` when $0 \le \alpha$ and `IsProbDist P_X`. -/
lemma nonempty_achievableMissDetection (𝒳 : Type u) [Fintype 𝒳] (T : ℕ) {α : ℝ} (hα : 0 ≤ α)
    {P_X : 𝒳 → ℝ} (hPX : IsProbDist P_X) : (achievableMissDetection 𝒳 T α P_X).Nonempty := by
  let P_Z : PUnit.{u + 1} → ℝ := fun _ ↦ 1
  let P_m : Fin T → 𝒳 × PUnit.{u + 1} → ℝ := fun _ p ↦ P_X p.1
  let γ : WatermarkingDecoder 𝒳 PUnit.{u + 1} T := fun _ _ ↦ 0
  have hScheme : IsValidScheme P_X P_Z P_m := ⟨isProbDist_const_one, fun _ ↦ ⟨isProbDist_iff.mpr
    ⟨fun p ↦ hPX.nonneg p.1, by rw [Fintype.sum_prod_type]; simp [P_m, hPX.sum_eq_one]⟩,
    by ext x; simp [P_m], by ext ⟨⟩; simp [P_m, P_Z, hPX.sum_eq_one]⟩⟩
  have hFA : worstCaseFalseAlarm P_Z γ ≤ α := by
    rw [worstCaseFalseAlarm_eq_iSup]; simpa [γ, eq_comm, Fin.succ_ne_zero] using hα
  exact ⟨worstCaseMissDetection P_m γ, PUnit.{u + 1}, inferInstance, P_Z, P_m, γ,
    hScheme, hFA, rfl⟩

/-- Boundedness below of `achievableMissDetection` by $0$. -/
lemma bddBelow_achievableMissDetection (𝒳 : Type u) [Fintype 𝒳] (T : ℕ) (α : ℝ) (P_X : 𝒳 → ℝ) :
    BddBelow (achievableMissDetection 𝒳 T α P_X) :=
  ⟨0, fun _ ⟨_, _, _, _, γ, hScheme, _, hr⟩ ↦
    hr ▸ worstCaseMissDetection_nonneg (fun m q ↦ (hScheme.isProbDist_P_m m).nonneg q) γ⟩

/-- The optimal worst-case miss-detection probability $\beta^*[\alpha, P_X]$. -/
noncomputable def optimalMissDetection (𝒳 : Type u) [Fintype 𝒳] (T : ℕ) (α : ℝ) (P_X : 𝒳 → ℝ) :
    ℝ := sInf (achievableMissDetection 𝒳 T α P_X)
/-- Unfolding formula for `optimalMissDetection`. -/
lemma optimalMissDetection_def (𝒳 : Type u) [Fintype 𝒳] (T : ℕ) (α : ℝ) (P_X : 𝒳 → ℝ) :
    optimalMissDetection 𝒳 T α P_X = sInf (achievableMissDetection 𝒳 T α P_X) := rfl
/-- Any achievable miss-detection error upper-bounds `optimalMissDetection`. -/
lemma optimalMissDetection_le_of_mem {𝒳 : Type u} [Fintype 𝒳] {T : ℕ} {α : ℝ} {P_X : 𝒳 → ℝ}
    {r : ℝ} (hr : r ∈ achievableMissDetection 𝒳 T α P_X) :
    optimalMissDetection 𝒳 T α P_X ≤ r :=
  csInf_le (bddBelow_achievableMissDetection 𝒳 T α P_X) hr

end SystemModel

section ConverseAndStructural

variable {𝒳 : Type*} {𝒵 : Type*} [Fintype 𝒵] {T : ℕ}

/-- The $\alpha$-bounded total sum condition:
$\forall x \in \mathcal{X},\; \sum_{m \in [1:T]} \sum_{\zeta : \gamma(x, \zeta) = m} P_Z(\zeta)
\le \alpha$. -/
def AlphaBoundedTotalSum (P_Z : 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒳 𝒵 T) (α : ℝ) : Prop :=
  ∀ x : 𝒳, ∑ m : Fin T, ∑ ζ : 𝒵, (if γ x ζ = m.succ then P_Z ζ else 0) ≤ α
/-- Unfolding formula for `AlphaBoundedTotalSum`. -/
lemma alphaBoundedTotalSum_def (P_Z : 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒳 𝒵 T) (α : ℝ) :
    AlphaBoundedTotalSum P_Z γ α =
      ∀ x : 𝒳, ∑ m : Fin T, ∑ ζ : 𝒵, (if γ x ζ = m.succ then P_Z ζ else 0) ≤ α := rfl

/-- The $\frac{\alpha}{T}$-capped column sum condition:
$\forall m \in [1:T],\, \forall x \in \mathcal{X},\; \min(\alpha / T, P_X(x)) \le
\sum_{\zeta : \gamma(x, \zeta) = m} P_m(x, \zeta)$. -/
def CappedColSum (P_X : 𝒳 → ℝ) (P_m : Fin T → 𝒳 × 𝒵 → ℝ)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) (α : ℝ) : Prop :=
  ∀ m : Fin T, ∀ x : 𝒳,
    min (α / T) (P_X x) ≤ ∑ ζ : 𝒵, if γ x ζ = m.succ then P_m m (x, ζ) else 0
/-- Unfolding formula for `CappedColSum`. -/
lemma cappedColSum_def (P_X : 𝒳 → ℝ) (P_m : Fin T → 𝒳 × 𝒵 → ℝ)
    (γ : WatermarkingDecoder 𝒳 𝒵 T) (α : ℝ) :
    CappedColSum P_X P_m γ α = ∀ m : Fin T, ∀ x : 𝒳,
      min (α / T) (P_X x) ≤ ∑ ζ : 𝒵, if γ x ζ = m.succ then P_m m (x, ζ) else 0 := rfl

/-- Exact equivalence between $\beta_0^* \le \alpha$ and `AlphaBoundedTotalSum` on any nonempty
finite vocabulary. -/
theorem worstCaseFalseAlarm_le_iff_alphaBoundedTotalSum [Fintype 𝒳] [Nonempty 𝒳]
    (P_Z : 𝒵 → ℝ) (γ : WatermarkingDecoder 𝒳 𝒵 T) (α : ℝ) :
    worstCaseFalseAlarm P_Z γ ≤ α ↔ AlphaBoundedTotalSum P_Z γ α := by
  rw [worstCaseFalseAlarm_eq_iSup, ciSup_le_iff (Set.Finite.bddAbove (Set.finite_range _))]; rfl

/-- Sufficient condition for $\beta_0^* \le \alpha$: `AlphaBoundedTotalSum`. -/
theorem worstCaseFalseAlarm_le_of_alphaBoundedTotalSum [Fintype 𝒳] [Nonempty 𝒳]
    {P_Z : 𝒵 → ℝ} {γ : WatermarkingDecoder 𝒳 𝒵 T} {α : ℝ}
    (h : AlphaBoundedTotalSum P_Z γ α) : worstCaseFalseAlarm P_Z γ ≤ α :=
  (worstCaseFalseAlarm_le_iff_alphaBoundedTotalSum P_Z γ α).mpr h

/-- Sufficient condition for optimal miss-detection error when $0 < T$: `CappedColSum` implies
$\max_{m \in [1:T]} \beta_m(P_m, \gamma) \le 1 - \sum_{x \in \mathcal{X}} \min(\alpha / T,
P_X(x))$. -/
theorem worstCaseMissDetection_le_of_cappedColSum [Fintype 𝒳] (hT : 0 < T)
    {P_X : 𝒳 → ℝ} {P_m : Fin T → 𝒳 × 𝒵 → ℝ} {γ : WatermarkingDecoder 𝒳 𝒵 T} {α : ℝ}
    (hProb : ∀ m : Fin T, IsProbDist (P_m m)) (hCap : CappedColSum P_X P_m γ α) :
    worstCaseMissDetection P_m γ ≤ 1 - ∑ x : 𝒳, min (α / T) (P_X x) := by
  rw [worstCaseMissDetection_le_iff hT]; intro m
  rw [missDetectionError_eq_one_sub (hProb m) γ m.succ]
  linarith [Finset.sum_le_sum (s := (Finset.univ : Finset 𝒳)) fun x _ ↦ hCap m x]

/-- General converse lower bound holding for any finite vocabulary $\mathcal{X}$ and any finite
key space $\mathcal{Z}$ in any universe level, provided $0 < T$ and $P_X \in
\Delta(\mathcal{X})$. -/
theorem converse_bound [Fintype 𝒳] (hT : 0 < T) {α : ℝ}
    {P_X : 𝒳 → ℝ} (hPX : IsProbDist P_X) {P_Z : 𝒵 → ℝ} {P_m : Fin T → 𝒳 × 𝒵 → ℝ}
    (hScheme : IsValidScheme P_X P_Z P_m) (γ : WatermarkingDecoder 𝒳 𝒵 T)
    (hFA : worstCaseFalseAlarm P_Z γ ≤ α) :
    1 - ∑ x : 𝒳, min (α / T) (P_X x) ≤ worstCaseMissDetection P_m γ := by
  have : Nonempty 𝒳 := hPX.nonempty
  have hAlpha := (worstCaseFalseAlarm_le_iff_alphaBoundedTotalSum P_Z γ α).mp hFA
  let c : Fin T → 𝒳 → ℝ := fun m x ↦ ∑ ζ : 𝒵, if γ x ζ = m.succ then P_m m (x, ζ) else 0
  have hcol : ∀ m x, c m x ≤ P_X x := fun m x ↦ (Finset.sum_le_sum fun ζ _ ↦ by
    split_ifs <;> [exact le_rfl; exact (hScheme.isProbDist_P_m m).nonneg (x, ζ)]).trans_eq
    (congr_fun (hScheme.xMarginal_eq m) x)
  have hrow : ∀ x, ∑ m : Fin T, c m x ≤ α := fun x ↦
    (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun ζ _ ↦ by
      split_ifs
      · exact (Finset.single_le_sum (fun x' _ ↦ (hScheme.isProbDist_P_m m).nonneg (x', ζ))
          (Finset.mem_univ x)).trans_eq (congr_fun (hScheme.zMarginal_eq m) ζ)
      · exact le_rfl).trans (hAlpha x)
  have hcap : ∀ x, ∑ m : Fin T, c m x ≤ (T : ℝ) * min (α / T) (P_X x) := fun x ↦ by
    by_cases hle : α / T ≤ P_X x
    · rw [min_eq_left hle]; have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
      exact (hrow x).trans_eq (by field_simp [hT_ne])
    · rw [min_eq_right (le_of_not_ge hle)]
      exact (Finset.sum_le_sum fun m _ ↦ hcol m x).trans (by simp [nsmul_eq_mul])
  have hsum_c : ∑ m : Fin T, (1 - missDetectionError (P_m m) γ m.succ) ≤
      (T : ℝ) * ∑ x : 𝒳, min (α / T) (P_X x) := by
    have h1 : ∀ m, 1 - missDetectionError (P_m m) γ m.succ = ∑ x : 𝒳, c m x := fun m ↦ by
      rw [missDetectionError_eq_one_sub (hScheme.isProbDist_P_m m) γ m.succ]; ring_nf; rfl
    simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_le_sum fun x _ ↦ hcap x
  have hsum_err : ∑ m : Fin T, missDetectionError (P_m m) γ m.succ ≤
      (T : ℝ) * worstCaseMissDetection P_m γ :=
    (Finset.sum_le_sum fun m _ ↦ missDetectionError_le_worstCaseMissDetection P_m γ m).trans
      (by simp [nsmul_eq_mul])
  have hsplit : ∑ m : Fin T, (1 - missDetectionError (P_m m) γ m.succ) =
      (T : ℝ) - ∑ m : Fin T, missDetectionError (P_m m) γ m.succ := by
    simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr hT)

end ConverseAndStructural

/-- Converse lower bound for `optimalMissDetection 𝒳 T α P_X`. -/
theorem converse_bound_optimalMissDetection (𝒳 : Type u) [Fintype 𝒳]
    {T : ℕ} (hT : 0 < T) {α : ℝ} (hα : 0 ≤ α) {P_X : 𝒳 → ℝ} (hPX : IsProbDist P_X) :
    1 - ∑ x : 𝒳, min (α / T) (P_X x) ≤ optimalMissDetection 𝒳 T α P_X :=
  le_csInf (nonempty_achievableMissDetection 𝒳 T hα hPX) fun _ ⟨_, _, _, _, γ, hS, hFA, hr⟩ ↦
    hr ▸ converse_bound hT hPX hS γ hFA

section KeyPatterns

variable {𝒳 : Type*} {𝒵 : Type*}

/-- The universal key space $\mathcal{X} \to [0:T]$. -/
abbrev UniversalKey (𝒳 : Type*) (T : ℕ) : Type _ := 𝒳 → Fin (T + 1)

/-- The canonical evaluation decoder on `UniversalKey 𝒳 T`. -/
def universalKeyDecoder (𝒳 : Type*) (T : ℕ) : WatermarkingDecoder 𝒳 (UniversalKey 𝒳 T) T :=
  fun x ζ ↦ ζ x
/-- Unfolding formula for `universalKeyDecoder`. -/
lemma universalKeyDecoder_def (𝒳 : Type*) (T : ℕ) :
    universalKeyDecoder 𝒳 T = fun x ζ ↦ ζ x := rfl
/-- Pointwise evaluation of `universalKeyDecoder`. -/
@[simp, grind =]
lemma universalKeyDecoder_apply (𝒳 : Type*) (T : ℕ) (x : 𝒳) (ζ : UniversalKey 𝒳 T) :
    universalKeyDecoder 𝒳 T x ζ = ζ x := rfl

/-- Cardinality of `UniversalKey 𝒳 T`: $(T + 1)^{|\mathcal{X}|}$. -/
theorem card_universalKey (𝒳 : Type*) [Fintype 𝒳] [DecidableEq 𝒳] (T : ℕ) :
    Fintype.card (UniversalKey 𝒳 T) = (T + 1) ^ Fintype.card 𝒳 := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-- Counterexample witnessing that $|\mathrm{UniversalKey}\;(\mathrm{Fin}\,N)\;T|$ can exceed
$N^{T+1}$ (for $N = 5, T = 2$, $3^5 = 243 > 125 = 5^3$). -/
lemma not_card_universalKey_le_pow : ¬ Fintype.card (UniversalKey (Fin 5) 2) ≤ 5 ^ (2 + 1) := by
  rw [card_universalKey, Fintype.card_fin]; norm_num

private lemma sum_pushforward_ite [Fintype 𝒵] {K : Type*} [Fintype K] [DecidableEq K]
    (κ : 𝒵 → K) (f : 𝒵 → ℝ) (P : K → Prop) [DecidablePred P] :
    (∑ k : K, if P k then ∑ ζ : 𝒵, (if κ ζ = k then f ζ else 0) else 0) =
      ∑ ζ : 𝒵, if P (κ ζ) then f ζ else 0 := by
  have hinner : (∑ k : K, if P k then ∑ ζ : 𝒵, (if κ ζ = k then f ζ else 0) else 0) =
      ∑ k : K, ∑ ζ : 𝒵, if κ ζ = k ∧ P k then f ζ else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by by_cases hk : P k <;> simp [hk]
  rw [hinner, Finset.sum_comm]; refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [Finset.sum_eq_single (κ ζ)]
  · by_cases hk : P (κ ζ) <;> simp [hk]
  · intro k _ hk; simp [hk.symm]
  · exact fun hk ↦ False.elim (hk (Finset.mem_univ _))

/-- Pushforward of any valid scheme on $\mathcal{Z}$ in any universe to `UniversalKey 𝒳 T`
preserving worst-case false-alarm and miss-detection errors. -/
theorem scheme_pushforward_universalKey [Fintype 𝒳] [DecidableEq 𝒳] [Fintype 𝒵] {T : ℕ}
    {P_X : 𝒳 → ℝ} {P_Z : 𝒵 → ℝ} {P_m : Fin T → 𝒳 × 𝒵 → ℝ}
    (hScheme : IsValidScheme P_X P_Z P_m) (γ : WatermarkingDecoder 𝒳 𝒵 T) :
    ∃ (P_Z' : UniversalKey 𝒳 T → ℝ) (P_m' : Fin T → 𝒳 × UniversalKey 𝒳 T → ℝ),
      IsValidScheme P_X P_Z' P_m' ∧
      worstCaseFalseAlarm P_Z' (universalKeyDecoder 𝒳 T) = worstCaseFalseAlarm P_Z γ ∧
      worstCaseMissDetection P_m' (universalKeyDecoder 𝒳 T) = worstCaseMissDetection P_m γ := by
  classical
  let κ : 𝒵 → UniversalKey 𝒳 T := fun ζ x ↦ γ x ζ
  let P_Z' : UniversalKey 𝒳 T → ℝ := fun k ↦ ∑ ζ : 𝒵, if κ ζ = k then P_Z ζ else 0
  let P_m' : Fin T → 𝒳 × UniversalKey 𝒳 T → ℝ := fun m p ↦
    ∑ ζ : 𝒵, if κ ζ = p.2 then P_m m (p.1, ζ) else 0
  have hPZ' : IsProbDist P_Z' := isProbDist_iff.mpr ⟨fun _ ↦ Finset.sum_nonneg fun ζ _ ↦ by
      split_ifs <;> [exact hScheme.1.nonneg ζ; exact le_rfl],
    by simpa only [↓reduceIte] using
      (sum_pushforward_ite κ P_Z (fun _ ↦ True)).trans hScheme.1.sum_eq_one⟩
  have hScheme' : IsValidScheme P_X P_Z' P_m' := ⟨hPZ', fun m ↦ ⟨isProbDist_iff.mpr ⟨fun p ↦
    Finset.sum_nonneg fun ζ _ ↦ by
      split_ifs <;> [exact (hScheme.isProbDist_P_m m).nonneg (p.1, ζ); exact le_rfl], by
    rw [Fintype.sum_prod_type]
    have hx : ∀ x, (∑ k : UniversalKey 𝒳 T, ∑ ζ : 𝒵, if κ ζ = k then P_m m (x, ζ) else 0) =
        ∑ ζ : 𝒵, P_m m (x, ζ) := fun x ↦ by
      simpa only [↓reduceIte] using sum_pushforward_ite κ (fun ζ ↦ P_m m (x, ζ)) (fun _ ↦ True)
    simp_rw [P_m', hx, ← Fintype.sum_prod_type]; exact (hScheme.isProbDist_P_m m).sum_eq_one⟩,
    by ext x; simp only [xMarginal_apply, P_m']
       simpa only [↓reduceIte] using (sum_pushforward_ite κ (fun ζ ↦ P_m m (x, ζ))
         (fun _ ↦ True)).trans (congr_fun (hScheme.xMarginal_eq m) x),
    by ext k; simp only [zMarginal_apply, P_m', P_Z']; rw [Finset.sum_comm]
       exact Finset.sum_congr rfl fun ζ _ ↦ by
         split_ifs <;> [exact congr_fun (hScheme.zMarginal_eq m) ζ; simp]⟩⟩
  refine ⟨P_Z', P_m', hScheme', ?_, ?_⟩
  · rw [worstCaseFalseAlarm_eq_iSup, worstCaseFalseAlarm_eq_iSup]; congr 1; ext x
    exact Finset.sum_congr rfl fun m _ ↦ sum_pushforward_ite κ P_Z (fun k ↦ k x = m.succ)
  · rw [worstCaseMissDetection_def, worstCaseMissDetection_def]; congr 1; ext m
    rw [missDetectionError_def, missDetectionError_def]
    exact Finset.sum_congr rfl fun x _ ↦
      sum_pushforward_ite κ (fun ζ ↦ P_m m (x, ζ)) (fun k ↦ k x ≠ m.succ)

/-- Universe-independent achievability: any valid scheme `(P_Z, P_m, γ)` on $\mathcal{Z}$ in any
universe with false-alarm error at most $\alpha$ lies in `achievableMissDetection`. -/
lemma mem_achievableMissDetection_of_scheme {𝒳 : Type u} {𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒵]
    {T : ℕ} {α : ℝ} {P_X : 𝒳 → ℝ} {P_Z : 𝒵 → ℝ} {P_m : Fin T → 𝒳 × 𝒵 → ℝ}
    (hScheme : IsValidScheme P_X P_Z P_m) (γ : WatermarkingDecoder 𝒳 𝒵 T)
    (hFA : worstCaseFalseAlarm P_Z γ ≤ α) :
    worstCaseMissDetection P_m γ ∈ achievableMissDetection 𝒳 T α P_X := by
  classical
  obtain ⟨P_Z', P_m', hScheme', hFA', hMD'⟩ := scheme_pushforward_universalKey hScheme γ
  exact ⟨UniversalKey 𝒳 T, inferInstance, P_Z', P_m', universalKeyDecoder 𝒳 T,
    hScheme', hFA' ▸ hFA, hMD'.symm⟩

/-- Characterization of `achievableMissDetection` solely over `UniversalKey 𝒳 T`. -/
theorem achievableMissDetection_eq_universalKey (𝒳 : Type u) [Fintype 𝒳] [DecidableEq 𝒳]
    (T : ℕ) (α : ℝ) (P_X : 𝒳 → ℝ) :
    achievableMissDetection 𝒳 T α P_X =
      {r : ℝ | ∃ (P_Z : UniversalKey 𝒳 T → ℝ) (P_m : Fin T → 𝒳 × UniversalKey 𝒳 T → ℝ),
        IsValidScheme P_X P_Z P_m ∧
        worstCaseFalseAlarm P_Z (universalKeyDecoder 𝒳 T) ≤ α ∧
        r = worstCaseMissDetection P_m (universalKeyDecoder 𝒳 T)} := by
  ext r; constructor
  · rintro ⟨𝒵, _, P_Z, P_m, γ, hScheme, hFA, rfl⟩
    obtain ⟨P_Z', P_m', hScheme', hFA', hMD'⟩ := scheme_pushforward_universalKey hScheme γ
    exact ⟨P_Z', P_m', hScheme', hFA' ▸ hFA, hMD'.symm⟩
  · rintro ⟨P_Z, P_m, hScheme, hFA, rfl⟩
    exact ⟨UniversalKey 𝒳 T, inferInstance, P_Z, P_m, universalKeyDecoder 𝒳 T, hScheme, hFA, rfl⟩

/-- The canonical key vector $b_T^N = (1, 2, \dots, T, 0, \dots, 0) \in [0:T]^N$. -/
def canonicalKeyVec (N T : ℕ) : Fin N → Fin (T + 1) :=
  fun i ↦ if h : i.val < T then ⟨i.val + 1, Nat.succ_lt_succ h⟩ else 0
/-- Unfolding formula for `canonicalKeyVec`. -/
lemma canonicalKeyVec_def (N T : ℕ) :
    canonicalKeyVec N T = fun i ↦ if h : i.val < T then ⟨i.val + 1, Nat.succ_lt_succ h⟩ else 0 :=
  rfl
/-- Evaluation of `canonicalKeyVec` at $i < T$. -/
@[simp]
lemma canonicalKeyVec_of_lt {N T : ℕ} {i : Fin N} (hi : i.val < T) :
    canonicalKeyVec N T i = (⟨i.val, hi⟩ : Fin T).succ := by simp [canonicalKeyVec, hi, Fin.succ]
/-- Evaluation of `canonicalKeyVec` at $T \le i$. -/
@[simp]
lemma canonicalKeyVec_of_le {N T : ℕ} {i : Fin N} (hi : T ≤ i.val) :
    canonicalKeyVec N T i = 0 := by simp [canonicalKeyVec, Nat.not_lt.mpr hi]

/-- Predicate characterizing elements of the reduced key set $\mathcal{Z}_T^N$. -/
def IsReducedKey (N T : ℕ) (ζ : Fin N → Fin (T + 1)) : Prop :=
  ζ = 0 ∨ ∃ π : Equiv.Perm (Fin N), ζ = canonicalKeyVec N T ∘ π
/-- Unfolding formula for `IsReducedKey`. -/
lemma isReducedKey_def (N T : ℕ) (ζ : Fin N → Fin (T + 1)) :
    IsReducedKey N T ζ = (ζ = 0 ∨ ∃ π : Equiv.Perm (Fin N), ζ = canonicalKeyVec N T ∘ π) := rfl
instance instDecidablePredIsReducedKey (N T : ℕ) : DecidablePred (IsReducedKey N T) :=
  fun ζ ↦ decidable_of_iff (ζ = 0 ∨ ∃ π : Equiv.Perm (Fin N), ζ = canonicalKeyVec N T ∘ π)
    (Iff.of_eq (isReducedKey_def N T ζ).symm)
/-- The all-zero vector belongs to the reduced key set. -/
lemma isReducedKey_zero (N T : ℕ) : IsReducedKey N T 0 := Or.inl rfl
/-- Any coordinate permutation of `canonicalKeyVec N T` belongs to the reduced key set. -/
lemma isReducedKey_canonicalKeyVec_comp (N T : ℕ) (π : Equiv.Perm (Fin N)) :
    IsReducedKey N T (canonicalKeyVec N T ∘ π) := Or.inr ⟨π, rfl⟩

/-- The $(N, T)$ reduced key set $\mathcal{Z}_T^N \subseteq [0:T]^N$. -/
abbrev ReducedKey (N T : ℕ) : Type := {ζ : Fin N → Fin (T + 1) // IsReducedKey N T ζ}

/-- The all-zero reduced key $\mathbf{0}_N \in \mathcal{Z}_T^N$. -/
def zeroReducedKey (N T : ℕ) : ReducedKey N T := ⟨0, isReducedKey_zero N T⟩
/-- Unfolding formula for `zeroReducedKey`. -/
lemma zeroReducedKey_def (N T : ℕ) : zeroReducedKey N T = ⟨0, isReducedKey_zero N T⟩ := rfl
/-- Underlying function value of `zeroReducedKey`. -/
@[simp, grind =]
lemma zeroReducedKey_coe (N T : ℕ) : (zeroReducedKey N T).1 = 0 := rfl

/-- The canonical evaluation decoder on `ReducedKey N T`. -/
def reducedKeyDecoder (N T : ℕ) : WatermarkingDecoder (Fin N) (ReducedKey N T) T :=
  fun x ζ ↦ ζ.1 x
/-- Unfolding formula for `reducedKeyDecoder`. -/
lemma reducedKeyDecoder_def (N T : ℕ) : reducedKeyDecoder N T = fun x ζ ↦ ζ.1 x := rfl
/-- Pointwise evaluation of `reducedKeyDecoder`. -/
@[simp, grind =]
lemma reducedKeyDecoder_apply (N T : ℕ) (x : Fin N) (ζ : ReducedKey N T) :
    reducedKeyDecoder N T x ζ = ζ.1 x := rfl

private lemma canonicalKeyVec_eq_succ_iff {N T : ℕ} {i : Fin N} {m : Fin T} :
    canonicalKeyVec N T i = m.succ ↔ i.val = m.val := by
  refine ⟨fun hi ↦ ?_, fun hval ↦ ?_⟩
  · have hlt : i.val < T := by
      by_contra hge; rw [canonicalKeyVec_of_le (Nat.le_of_not_lt hge)] at hi
      exact Fin.succ_ne_zero m hi.symm
    rw [canonicalKeyVec_of_lt hlt, Fin.succ_inj] at hi; exact congrArg (Fin.val : Fin T → ℕ) hi
  · rw [canonicalKeyVec_of_lt (hval ▸ m.isLt), Fin.succ_inj]; exact Fin.ext hval

/-- Characterization of `IsReducedKey N T ζ` for $T \le N$: $\zeta \in \mathcal{Z}_T^N$ iff
$\zeta = 0$ or every watermark message $m \in \mathrm{Fin}\,T$ occurs at a unique position. -/
theorem isReducedKey_iff_unique_pos {N T : ℕ} (hTN : T ≤ N)
    (ζ : Fin N → Fin (T + 1)) :
    IsReducedKey N T ζ ↔ ζ = 0 ∨ ∀ m : Fin T, ∃! i : Fin N, ζ i = m.succ := by
  classical
  constructor
  · rintro (rfl | ⟨π, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr fun m ↦ ⟨π.symm ⟨m.val, lt_of_lt_of_le m.isLt hTN⟩, by simp, fun j hj ↦ ?_⟩
      dsimp only [Function.comp_apply] at hj
      have hv : (π j).val = m.val := canonicalKeyVec_eq_succ_iff.mp hj
      exact π.injective ((Fin.ext hv).trans (π.apply_symm_apply _).symm)
  · rintro (rfl | huniq)
    · exact Or.inl rfl
    · refine Or.inr ?_
      let f : Fin T → Fin N := fun m ↦ (huniq m).exists.choose
      have hf_spec : ∀ m, ζ (f m) = m.succ := fun m ↦ (huniq m).exists.choose_spec
      have hf_inj : Function.Injective f := fun m₁ m₂ hm ↦
        Fin.succ_inj.mp (by rw [← hf_spec m₁, ← hf_spec m₂, hm])
      let A : Set (Fin N) := {i : Fin N | i.val < T}
      let B : Set (Fin N) := Set.range f
      let eA : Fin T ≃ A := ⟨fun m ↦ ⟨⟨m.val, lt_of_lt_of_le m.isLt hTN⟩, m.isLt⟩,
        fun i ↦ ⟨i.1.val, i.2⟩, fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
      let e₁ : A ≃ B := eA.symm.trans (Equiv.ofInjective f hf_inj)
      let e₂ : ↥Aᶜ ≃ ↥Bᶜ := Fintype.equivOfCardEq <| by
        rw [Fintype.card_compl_set, Fintype.card_compl_set,
          ← Fintype.card_congr eA, Fintype.card_congr (Equiv.ofInjective f hf_inj)]
      let σ : Equiv.Perm (Fin N) :=
        (Equiv.Set.sumCompl A).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl B))
      refine ⟨σ.symm, funext fun i ↦ ?_⟩
      by_cases hiB : i ∈ B
      · obtain ⟨m, rfl⟩ := hiB
        have hσ : σ ⟨m.val, lt_of_lt_of_le m.isLt hTN⟩ = f m := by
          simp only [σ, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem
            (show (⟨m.val, lt_of_lt_of_le m.isLt hTN⟩ : Fin N) ∈ A from m.isLt),
            Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl]; rfl
        simp [σ.symm_apply_eq.mpr hσ.symm, hf_spec m]
      · have hge : T ≤ (σ.symm i).val := by
          have hc : σ.symm i = (e₂.symm ⟨i, hiB⟩ : Fin N) := by
            simp [σ, Equiv.Set.sumCompl_symm_apply_of_notMem hiB]
          rw [hc]; exact Nat.le_of_not_lt (e₂.symm ⟨i, hiB⟩).2
        have hζ0 : ζ i = 0 := by
          by_contra hne
          rcases Fin.eq_zero_or_eq_succ (ζ i) with h0 | ⟨m, hm⟩
          · exact hne h0
          · exact hiB ⟨m, ((huniq m).unique hm (hf_spec m)).symm⟩
        simp only [Function.comp_apply, canonicalKeyVec_of_le hge, hζ0]

/-- Encode an injection `e : Fin T ↪ Fin N` as a key vector in `Fin N → Fin (T + 1)`. -/
def keyOfEmbedding {N T : ℕ} (e : Fin T ↪ Fin N) (i : Fin N) : Fin (T + 1) :=
  ⟨∑ m : Fin T, if e m = i then m.val + 1 else 0, by
    by_cases h : ∃ m₀ : Fin T, e m₀ = i
    · obtain ⟨m₀, hm₀⟩ := h; rw [Finset.sum_eq_single m₀]
      exacts [by simp [hm₀], fun m _ hm ↦ by simp [show e m ≠ i from fun he ↦
        hm (e.injective (he.trans hm₀.symm))], fun hm ↦ False.elim (hm (Finset.mem_univ _))]
    · rw [Finset.sum_eq_zero]; exacts [Nat.zero_lt_succ T, fun m _ ↦ by
        simp [show e m ≠ i from fun hm ↦ h ⟨m, hm⟩]]⟩

/-- Evaluating `keyOfEmbedding e` at `e m` yields `m.succ`. -/
@[simp]
lemma keyOfEmbedding_apply_self {N T : ℕ} (e : Fin T ↪ Fin N) (m : Fin T) :
    keyOfEmbedding e (e m) = m.succ := by
  ext; simp only [keyOfEmbedding]; rw [Finset.sum_eq_single m]
  exacts [by simp, fun m' _ hm' ↦ by simp [show e m' ≠ e m from fun h ↦ hm' (e.injective h)],
    fun hm ↦ False.elim (hm (Finset.mem_univ _))]

/-- Evaluating `keyOfEmbedding e` outside the range of `e` yields `0`. -/
lemma keyOfEmbedding_apply_of_notMem {N T : ℕ} (e : Fin T ↪ Fin N) {i : Fin N}
    (hi : i ∉ Set.range e) : keyOfEmbedding e i = 0 := by
  ext; simp only [keyOfEmbedding, Fin.val_zero]
  exact Finset.sum_eq_zero fun m _ ↦ by simp [show e m ≠ i from fun hm ↦ hi ⟨m, hm⟩]

/-- Uniqueness of the preimage of `m.succ` under `keyOfEmbedding e`. -/
lemma keyOfEmbedding_unique {N T : ℕ} (e : Fin T ↪ Fin N) (m : Fin T) :
    ∃! i : Fin N, keyOfEmbedding e i = m.succ := by
  refine ⟨e m, keyOfEmbedding_apply_self e m, fun i hi ↦ ?_⟩; dsimp only at hi
  by_cases him : i ∈ Set.range e
  · obtain ⟨m', rfl⟩ := him; rw [keyOfEmbedding_apply_self, Fin.succ_inj] at hi; rw [hi]
  · rw [keyOfEmbedding_apply_of_notMem e him] at hi; exact False.elim (Fin.succ_ne_zero m hi.symm)

/-- Whenever $1 \le T \le N$, `ReducedKey N T` is equivalent to `Option (Fin T ↪ Fin N)`. -/
noncomputable def reducedKeyEquivOptionEmbedding {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) :
    ReducedKey N T ≃ Option (Fin T ↪ Fin N) := by
  classical
  let extract : ∀ ζ : ReducedKey N T, ζ.1 ≠ 0 → Fin T ↪ Fin N := fun ζ h0 ↦
    have huniq := ((isReducedKey_iff_unique_pos hTN ζ.1).mp ζ.2).resolve_left h0
    ⟨fun m ↦ (huniq m).exists.choose, fun m₁ m₂ hm ↦ by
      have h1 := (huniq m₁).exists.choose_spec; have h2 := (huniq m₂).exists.choose_spec
      dsimp only at hm; rw [hm] at h1; exact Fin.succ_inj.mp (h1.symm.trans h2)⟩
  refine
    { toFun := fun ζ ↦ if h0 : ζ.1 = 0 then none else some (extract ζ h0)
      invFun := fun o ↦ match o with
        | none => zeroReducedKey N T
        | some e => ⟨keyOfEmbedding e, (isReducedKey_iff_unique_pos hTN _).mpr <|
            Or.inr (keyOfEmbedding_unique e)⟩
      left_inv := fun ζ ↦ ?_, right_inv := fun o ↦ ?_ }
  · dsimp only; split_ifs with h0
    · exact Subtype.ext h0.symm
    · apply Subtype.ext; funext i; dsimp only
      have huniq := ((isReducedKey_iff_unique_pos hTN ζ.1).mp ζ.2).resolve_left h0
      by_cases hi : i ∈ Set.range (extract ζ h0)
      · obtain ⟨m, rfl⟩ := hi
        rw [keyOfEmbedding_apply_self]; exact (huniq m).exists.choose_spec.symm
      · rw [keyOfEmbedding_apply_of_notMem _ hi]; symm; by_contra hne
        rcases Fin.eq_zero_or_eq_succ (ζ.1 i) with hzi0 | ⟨m, hm⟩
        · exact hne hzi0
        · exact hi ⟨m, (huniq m).unique (huniq m).exists.choose_spec hm⟩
  · rcases o with _ | e
    · simp [zeroReducedKey]
    · have hne0 : keyOfEmbedding e ≠ 0 := fun h0 ↦ by
        have hval := congr_fun h0 (e ⟨0, hT⟩)
        rw [keyOfEmbedding_apply_self] at hval; exact Fin.succ_ne_zero ⟨0, hT⟩ hval
      dsimp only; split_ifs with h0
      · exact False.elim (hne0 h0)
      · congr 1
        refine DFunLike.ext _ _ fun m ↦ (keyOfEmbedding_unique e m).unique ?_
          (keyOfEmbedding_apply_self e m)
        have hpos : IsReducedKey N T (keyOfEmbedding e) :=
          (isReducedKey_iff_unique_pos hTN _).mpr (Or.inr (keyOfEmbedding_unique e))
        exact (((isReducedKey_iff_unique_pos hTN _).mp hpos).resolve_left
          h0 m).exists.choose_spec

/-- Cardinality of the reduced key set: $|\mathcal{Z}_T^N| = \binom{N}{T} \cdot T! + 1$ for
$1 \le T \le N$. -/
theorem card_reducedKey {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) :
    Fintype.card (ReducedKey N T) = N.choose T * T.factorial + 1 := by
  rw [Fintype.card_congr (reducedKeyEquivOptionEmbedding hT hTN), Fintype.card_option,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-- Factorial-division form: $|\mathcal{Z}_T^N| = \frac{N!}{(N - T)!} + 1$ for
$1 \le T \le N$. -/
theorem card_reducedKey_eq_factorial_div {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) :
    Fintype.card (ReducedKey N T) = N.factorial / (N - T).factorial + 1 := by
  rw [Fintype.card_congr (reducedKeyEquivOptionEmbedding hT hTN), Fintype.card_option,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_div hTN]

/-- Benchmark sanity check for $N = 3, T = 2$: `Fintype.card (ReducedKey 3 2) = 7`. -/
lemma card_reducedKey_three_two : Fintype.card (ReducedKey 3 2) = 7 := by
  rw [card_reducedKey (by omega) (by omega)]; decide

/-- The decoder preimage $\gamma^{-1}(m) = \{(x, \zeta) \mid \gamma(x, \zeta) = m\}$. -/
def decoderPreimage [Fintype 𝒳] [Fintype 𝒵] {T : ℕ}
    (γ : WatermarkingDecoder 𝒳 𝒵 T) (m : Fin (T + 1)) : Finset (𝒳 × 𝒵) :=
  Finset.univ.filter fun p ↦ γ p.1 p.2 = m
/-- Unfolding formula for `decoderPreimage`. -/
lemma decoderPreimage_def [Fintype 𝒳] [Fintype 𝒵] {T : ℕ} (γ : WatermarkingDecoder 𝒳 𝒵 T)
    (m : Fin (T + 1)) : decoderPreimage γ m = Finset.univ.filter fun p ↦ γ p.1 p.2 = m := rfl
/-- Membership characterization for `decoderPreimage`. -/
@[simp, grind =] lemma mem_decoderPreimage [Fintype 𝒳] [Fintype 𝒵] {T : ℕ}
    {γ : WatermarkingDecoder 𝒳 𝒵 T} {m : Fin (T + 1)} {p : 𝒳 × 𝒵} :
    p ∈ decoderPreimage γ m ↔ γ p.1 p.2 = m := by simp [decoderPreimage]

/-- The decoder preimage slice at $x$: $\gamma_x^{-1}(m) = \{\zeta \mid \gamma(x, \zeta) = m\}$.
-/
def decoderPreimageX [Fintype 𝒵] {T : ℕ} (γ : WatermarkingDecoder 𝒳 𝒵 T) (x : 𝒳)
    (m : Fin (T + 1)) : Finset 𝒵 := Finset.univ.filter fun ζ ↦ γ x ζ = m
/-- Unfolding formula for `decoderPreimageX`. -/
lemma decoderPreimageX_def [Fintype 𝒵] {T : ℕ} (γ : WatermarkingDecoder 𝒳 𝒵 T) (x : 𝒳)
    (m : Fin (T + 1)) : decoderPreimageX γ x m = Finset.univ.filter fun ζ ↦ γ x ζ = m := rfl
/-- Membership characterization for `decoderPreimageX`. -/
@[simp, grind =] lemma mem_decoderPreimageX [Fintype 𝒵] {T : ℕ}
    {γ : WatermarkingDecoder 𝒳 𝒵 T} {x : 𝒳} {m : Fin (T + 1)} {ζ : 𝒵} :
    ζ ∈ decoderPreimageX γ x m ↔ γ x ζ = m := by simp [decoderPreimageX]

/-- The decoder preimage slice at $\zeta$: $\gamma_\zeta^{-1}(m) = \{x \mid \gamma(x, \zeta) = m\}$.
-/
def decoderPreimageKey [Fintype 𝒳] {T : ℕ} (γ : WatermarkingDecoder 𝒳 𝒵 T) (ζ : 𝒵)
    (m : Fin (T + 1)) : Finset 𝒳 := Finset.univ.filter fun x ↦ γ x ζ = m
/-- Unfolding formula for `decoderPreimageKey`. -/
lemma decoderPreimageKey_def [Fintype 𝒳] {T : ℕ} (γ : WatermarkingDecoder 𝒳 𝒵 T) (ζ : 𝒵)
    (m : Fin (T + 1)) : decoderPreimageKey γ ζ m = Finset.univ.filter fun x ↦ γ x ζ = m := rfl
/-- Membership characterization for `decoderPreimageKey`. -/
@[simp, grind =] lemma mem_decoderPreimageKey [Fintype 𝒳] {T : ℕ}
    {γ : WatermarkingDecoder 𝒳 𝒵 T} {ζ : 𝒵} {m : Fin (T + 1)} {x : 𝒳} :
    x ∈ decoderPreimageKey γ ζ m ↔ γ x ζ = m := by simp [decoderPreimageKey]

/-- For distinct $x_1 \ne x_2$ and $m \in \mathrm{Fin}\,T$, the reduced-key preimage slices
$\gamma_{x_1}^{-1}(m)$ and $\gamma_{x_2}^{-1}(m)$ are disjoint. -/
lemma disjoint_decoderPreimageX_reducedKey {N T : ℕ} {x₁ x₂ : Fin N} (hx : x₁ ≠ x₂) (m : Fin T) :
    Disjoint (decoderPreimageX (reducedKeyDecoder N T) x₁ m.succ)
      (decoderPreimageX (reducedKeyDecoder N T) x₂ m.succ) := by
  rw [Finset.disjoint_left]; intro ζ h₁ h₂
  simp only [mem_decoderPreimageX, reducedKeyDecoder_apply] at h₁ h₂
  rcases ζ.2 with h0 | ⟨π, hπ⟩
  · rw [h0, Pi.zero_apply] at h₁; exact Fin.succ_ne_zero m h₁.symm
  · exact hx (π.injective (Fin.ext ((canonicalKeyVec_eq_succ_iff.mp (by simpa [hπ] using h₁)).trans
      (canonicalKeyVec_eq_succ_iff.mp (by simpa [hπ] using h₂)).symm)))

/-- Pairwise disjointness across $x \in \mathrm{Fin}\,N$ of the reduced-key preimage slices
$\gamma_x^{-1}(m)$ for every $m \in \mathrm{Fin}\,T$. -/
theorem pairwiseDisjoint_decoderPreimageX_reducedKey (N T : ℕ) (m : Fin T) :
    Pairwise fun x₁ x₂ : Fin N ↦ Disjoint (decoderPreimageX (reducedKeyDecoder N T) x₁ m.succ)
      (decoderPreimageX (reducedKeyDecoder N T) x₂ m.succ) :=
  fun _ _ hx ↦ disjoint_decoderPreimageX_reducedKey hx m

/-- For every nonzero key $\zeta \in \mathcal{Z}_T^N$ and $m \in \mathrm{Fin}\,T$ when $T \le N$,
the key preimage slice $\gamma_\zeta^{-1}(m)$ is a singleton. -/
theorem card_decoderPreimageKey_reducedKey {N T : ℕ} (hTN : T ≤ N)
    {ζ : ReducedKey N T} (hζ : ζ ≠ zeroReducedKey N T) (m : Fin T) :
    (decoderPreimageKey (reducedKeyDecoder N T) ζ m.succ).card = 1 := by
  rcases ζ.2 with h0 | ⟨π, hπ⟩
  · exact False.elim (hζ (Subtype.ext h0))
  · let x₀ : Fin N := π.symm ⟨m.val, lt_of_lt_of_le m.isLt hTN⟩
    have hslice : decoderPreimageKey (reducedKeyDecoder N T) ζ m.succ = {x₀} := by
      ext x; simp only [mem_decoderPreimageKey, reducedKeyDecoder_apply, Finset.mem_singleton]
      refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; simp [hπ, x₀]⟩
      have hx' : canonicalKeyVec N T (π x) = m.succ := by simpa [hπ] using hx
      have hv : (π x).val = m.val := canonicalKeyVec_eq_succ_iff.mp hx'
      exact π.injective ((Fin.ext hv).trans (π.apply_symm_apply _).symm)
    rw [hslice, Finset.card_singleton]

end KeyPatterns

end Papers.arxiv_2604_08759
