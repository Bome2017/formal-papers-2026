module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicheng Liu, Liuquan Yao, Guiying Yan,
   Zhiming Ma, Zechun Hu, "Reliability-Dependent Scaling Laws of Deterministic Identification
   over Binary Symmetric Channels", arXiv:2608.03282 (v1), https://arxiv.org/abs/2608.03282.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Coding.JohnsonElias
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.InformationTheory.Coding.SpherePacking
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Deterministic Identification Codes and Binary Symmetric Channel Shells

Core definitions for deterministic identification (DID) codes over discrete memoryless channels,
type-I and type-II identification errors, maximum identifiable message counts, optimal DID rates,
first-order DID capacity, Hamming-shell decoding regions, and the binomial law bridge for the
binary symmetric channel $\mathrm{BSC}(\delta)$.

## Main declarations

- `Papers.arxiv_2608_03282.DIDCode`: `(n, N)` deterministic identification code.
- `Papers.arxiv_2608_03282.didTypeIError`, `Papers.arxiv_2608_03282.didTypeIIError`,
  `Papers.arxiv_2608_03282.IsAchievableDID`.
- `Papers.arxiv_2608_03282.maxDIDCard`, `Papers.arxiv_2608_03282.optimalDIDRate`,
  `Papers.arxiv_2608_03282.firstOrderDIDCapacity`,
  `Papers.arxiv_2608_03282.reliabilityParam`.
- `Papers.arxiv_2608_03282.bscHammingShell`, `Papers.arxiv_2608_03282.bscOutputPMF`,
  `Papers.arxiv_2608_03282.bscUnitInterval`,
  `Papers.arxiv_2608_03282.didTypeIError_bscHammingShell_eq_binomial`.

## Source correspondence

In `arXiv:2608.03282v1`:
- Section II-A, Definition (DID Code): `DIDCode`, `didTypeIError`, `didTypeIIError`,
  `IsAchievableDID`, `maxDIDCard`, `optimalDIDRate`.
- Section II-A, Definition (First-Order DID Capacity): `firstOrderDIDCapacity`.
- Section II-B, Definition (Second-Order DID Asymptotics): `reliabilityParam`,
  `optimalDIDRate`.
- Section III, Geometric preparation: `bscHammingShell`, `bscOutputPMF`,
  `didTypeIError_bscHammingShell_eq_binomial`, `didTypeIIError_bscHammingShell_eq_shift`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03282

open InformationTheory MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators unitInterval

section DIDCodeDefs

variable {X Y : Type*}

/-- An `(n, N)` deterministic identification (DID) code for a discrete channel `X → PMF Y`,
consisting of `N` input codewords in `Fin n → X` paired with decoding regions in `Fin n → Y`. -/
@[ext]
structure DIDCode (X Y : Type*) (n N : ℕ) where
  /-- Codeword associated with message `i : Fin N`. -/
  codewords : Fin N → (Fin n → X)
  /-- Decoding region in `Fin n → Y` associated with message `i : Fin N`. -/
  regions : Fin N → Set (Fin n → Y)

/-- Type-I identification error probability `W^n (D_iᶜ | u_i)` for message `i : Fin N`. -/
noncomputable def didTypeIError [Fintype Y] {n N : ℕ} (W : DiscreteChannel X Y)
    (C : DIDCode X Y n N) (i : Fin N) : ℝ :=
  @Finset.sum (Fin n → Y) ℝ _ Finset.univ fun y ↦
    @ite ℝ (y ∉ C.regions i) (Classical.propDecidable _)
      (dmcExtend n W (C.codewords i) y).toReal 0

/-- Definitional expansion of `didTypeIError`. -/
lemma didTypeIError_def [Fintype Y] {n N : ℕ} (W : DiscreteChannel X Y) (C : DIDCode X Y n N)
    (i : Fin N) :
    didTypeIError W C i =
      @Finset.sum (Fin n → Y) ℝ _ Finset.univ fun y ↦
        @ite ℝ (y ∉ C.regions i) (Classical.propDecidable _)
          (dmcExtend n W (C.codewords i) y).toReal 0 := rfl

/-- Acceptance probability `1 - didTypeIError W C i` equals `∑ y ∈ D_i, W^n(y | u_i)`. -/
theorem one_sub_didTypeIError [Fintype Y] {n N : ℕ} (W : DiscreteChannel X Y)
    (C : DIDCode X Y n N) (i : Fin N) :
    1 - didTypeIError W C i =
      @Finset.sum (Fin n → Y) ℝ _ Finset.univ fun y ↦
        @ite ℝ (y ∈ C.regions i) (Classical.propDecidable _)
          (dmcExtend n W (C.codewords i) y).toReal 0 := by
  classical
  have hsum := (dmcExtend n W (C.codewords i)).sum_toReal_eq_one
  have hsplit : (∑ y : Fin n → Y, (dmcExtend n W (C.codewords i) y).toReal) =
      (@Finset.sum (Fin n → Y) ℝ _ Finset.univ fun y ↦
        @ite ℝ (y ∈ C.regions i) (Classical.propDecidable _)
          (dmcExtend n W (C.codewords i) y).toReal 0) +
        @Finset.sum (Fin n → Y) ℝ _ Finset.univ fun y ↦
          @ite ℝ (y ∉ C.regions i) (Classical.propDecidable _)
            (dmcExtend n W (C.codewords i) y).toReal 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ C.regions i <;> simp [hy]
  rw [didTypeIError_def]
  linarith

/-- Type-I identification error is nonnegative. -/
theorem didTypeIError_nonneg [Fintype Y] {n N : ℕ} (W : DiscreteChannel X Y)
    (C : DIDCode X Y n N) (i : Fin N) : 0 ≤ didTypeIError W C i := by
  rw [didTypeIError_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hy : y ∉ C.regions i
  · simp only [hy]; exact ENNReal.toReal_nonneg
  · simp [hy]

/-- Type-I identification error is at most `1`. -/
theorem didTypeIError_le_one [Fintype Y] {n N : ℕ} (W : DiscreteChannel X Y)
    (C : DIDCode X Y n N) (i : Fin N) : didTypeIError W C i ≤ 1 := by
  rw [didTypeIError_def]
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (dmcExtend n W (C.codewords i)).sum_toReal_eq_one
  by_cases hy : y ∉ C.regions i
  · simp [hy]
  · simp only [hy, ↓reduceIte]; exact ENNReal.toReal_nonneg

/-- Type-II identification error probability `W^n (D_i | u_j)` for messages `i, j : Fin N`. -/
noncomputable def didTypeIIError [Fintype Y] {n N : ℕ} (W : DiscreteChannel X Y)
    (C : DIDCode X Y n N) (i j : Fin N) : ℝ :=
  @Finset.sum (Fin n → Y) ℝ _ Finset.univ fun y ↦
    @ite ℝ (y ∈ C.regions i) (Classical.propDecidable _)
      (dmcExtend n W (C.codewords j) y).toReal 0

/-- Definitional expansion of `didTypeIIError`. -/
lemma didTypeIIError_def [Fintype Y] {n N : ℕ} (W : DiscreteChannel X Y) (C : DIDCode X Y n N)
    (i j : Fin N) :
    didTypeIIError W C i j =
      @Finset.sum (Fin n → Y) ℝ _ Finset.univ fun y ↦
        @ite ℝ (y ∈ C.regions i) (Classical.propDecidable _)
          (dmcExtend n W (C.codewords j) y).toReal 0 := rfl

/-- Type-II identification error is nonnegative. -/
theorem didTypeIIError_nonneg [Fintype Y] {n N : ℕ} (W : DiscreteChannel X Y)
    (C : DIDCode X Y n N) (i j : Fin N) : 0 ≤ didTypeIIError W C i j := by
  rw [didTypeIIError_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hy : y ∈ C.regions i
  · simp only [hy, ↓reduceIte]; exact ENNReal.toReal_nonneg
  · simp [hy]

/-- Type-II identification error is at most `1`. -/
theorem didTypeIIError_le_one [Fintype Y] {n N : ℕ} (W : DiscreteChannel X Y)
    (C : DIDCode X Y n N) (i j : Fin N) : didTypeIIError W C i j ≤ 1 := by
  rw [didTypeIIError_def]
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (dmcExtend n W (C.codewords j)).sum_toReal_eq_one
  by_cases hy : y ∈ C.regions i
  · simp [hy]
  · simp only [hy, ↓reduceIte]; exact ENNReal.toReal_nonneg

/-- An `(n, N)` DID code is `(λ₁, λ₂)`-achievable for `W` if every type-I error is at most `λ₁`
and every off-diagonal type-II error (`i ≠ j`) is at most `λ₂`. -/
def IsAchievableDID [Fintype Y] {n N : ℕ} (W : DiscreteChannel X Y)
    (C : DIDCode X Y n N) (lam1 lam2 : ℝ) : Prop :=
  (∀ i : Fin N, didTypeIError W C i ≤ lam1) ∧
    (∀ i j : Fin N, i ≠ j → didTypeIIError W C i j ≤ lam2)

/-- Definitional expansion of `IsAchievableDID`. -/
lemma isAchievableDID_def [Fintype Y] {n N : ℕ} (W : DiscreteChannel X Y)
    (C : DIDCode X Y n N) (lam1 lam2 : ℝ) :
    IsAchievableDID W C lam1 lam2 =
      ((∀ i : Fin N, didTypeIError W C i ≤ lam1) ∧
        (∀ i j : Fin N, i ≠ j → didTypeIIError W C i j ≤ lam2)) := rfl

/-- Equivalence characterization of `IsAchievableDID`. -/
@[simp]
theorem isAchievableDID_iff [Fintype Y] {n N : ℕ} {W : DiscreteChannel X Y}
    {C : DIDCode X Y n N} {lam1 lam2 : ℝ} :
    IsAchievableDID W C lam1 lam2 ↔
      (∀ i : Fin N, didTypeIError W C i ≤ lam1) ∧
        (∀ i j : Fin N, i ≠ j → didTypeIIError W C i j ≤ lam2) := Iff.rfl

/-- Monotonicity of `IsAchievableDID` in the error bounds `lam1, lam2`. -/
theorem IsAchievableDID.mono [Fintype Y] {n N : ℕ} {W : DiscreteChannel X Y}
    {C : DIDCode X Y n N} {lam1 lam2 lam1' lam2' : ℝ}
    (h : IsAchievableDID W C lam1 lam2) (h1 : lam1 ≤ lam1') (h2 : lam2 ≤ lam2') :
    IsAchievableDID W C lam1' lam2' :=
  ⟨fun i ↦ (h.1 i).trans h1, fun i j hij ↦ (h.2 i j hij).trans h2⟩

/-- Whenever `lam1 + lam2 < 1`, any `(lam1, lam2)`-achievable DID code has injective codewords. -/
theorem injective_codewords_of_isAchievableDID [Fintype Y] {n N : ℕ}
    {W : DiscreteChannel X Y} {C : DIDCode X Y n N} {lam1 lam2 : ℝ}
    (hsum : lam1 + lam2 < 1) (hC : IsAchievableDID W C lam1 lam2) :
    Function.Injective C.codewords := by
  intro i j hcw
  by_contra hij
  have h1 := hC.1 i
  have h2 := hC.2 i j hij
  have heq : 1 - didTypeIError W C i = didTypeIIError W C i j := by
    rw [one_sub_didTypeIError, didTypeIIError_def, hcw]
  linarith

/-- Maximum number `N*(W, n, λ₁, λ₂)` of identifiable messages with distinct codewords achievable
at blocklength `n` under error bounds `(λ₁, λ₂)`. When `λ₁ + λ₂ < 1`, distinctness of codewords
is automatic for all achievable DID codes. -/
noncomputable def maxDIDCard [Fintype Y] (W : DiscreteChannel X Y)
    (n : ℕ) (lam1 lam2 : ℝ) : ℕ :=
  sSup {N : ℕ | ∃ C : DIDCode X Y n N,
    Function.Injective C.codewords ∧ IsAchievableDID W C lam1 lam2}

/-- Definitional expansion of `maxDIDCard`. -/
lemma maxDIDCard_def [Fintype Y] (W : DiscreteChannel X Y)
    (n : ℕ) (lam1 lam2 : ℝ) :
    maxDIDCard W n lam1 lam2 =
      sSup {N : ℕ | ∃ C : DIDCode X Y n N,
        Function.Injective C.codewords ∧ IsAchievableDID W C lam1 lam2} := rfl

private lemma bddAbove_achievable_did_card [Finite X] [Fintype Y]
    (W : DiscreteChannel X Y) (n : ℕ) (lam1 lam2 : ℝ) :
    BddAbove {N : ℕ | ∃ C : DIDCode X Y n N,
      Function.Injective C.codewords ∧ IsAchievableDID W C lam1 lam2} := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  refine ⟨Fintype.card (Fin n → X), ?_⟩
  rintro N ⟨C, hinj, -⟩
  simpa using Fintype.card_le_of_injective C.codewords hinj

/-- Any `(λ₁, λ₂)`-achievable DID code with injective codewords (which is automatic when
`λ₁ + λ₂ < 1`) satisfies `N ≤ maxDIDCard W n λ₁ λ₂`. -/
theorem card_le_maxDIDCard [Finite X] [Fintype Y] {W : DiscreteChannel X Y}
    {n N : ℕ} {lam1 lam2 : ℝ} (C : DIDCode X Y n N) (hinj : Function.Injective C.codewords)
    (hC : IsAchievableDID W C lam1 lam2) : N ≤ maxDIDCard W n lam1 lam2 :=
  le_csSup (bddAbove_achievable_did_card W n lam1 lam2) ⟨C, hinj, hC⟩

/-- If `λ₁ + λ₂ < 1`, any `(λ₁, λ₂)`-achievable DID code satisfies `N ≤ maxDIDCard W n λ₁ λ₂`. -/
theorem card_le_maxDIDCard_of_add_lt_one [Finite X] [Fintype Y] {W : DiscreteChannel X Y}
    {n N : ℕ} {lam1 lam2 : ℝ} (hsum : lam1 + lam2 < 1) (C : DIDCode X Y n N)
    (hC : IsAchievableDID W C lam1 lam2) : N ≤ maxDIDCard W n lam1 lam2 :=
  card_le_maxDIDCard C (injective_codewords_of_isAchievableDID hsum hC) hC

/-- Universal upper bound `maxDIDCard W n λ₁ λ₂ ≤ |X| ^ n`. -/
theorem maxDIDCard_le_card_pow [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (n : ℕ) (lam1 lam2 : ℝ) :
    maxDIDCard W n lam1 lam2 ≤ Fintype.card X ^ n := by
  rw [maxDIDCard_def]
  rcases Set.eq_empty_or_nonempty {N : ℕ | ∃ C : DIDCode X Y n N,
      Function.Injective C.codewords ∧ IsAchievableDID W C lam1 lam2} with he | hne
  · rw [he, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne ?_
    rintro N ⟨C, hinj, -⟩
    simpa [Fintype.card_pi] using Fintype.card_le_of_injective C.codewords hinj

/-- Monotonicity of `maxDIDCard` in `lam1` and `lam2`. -/
theorem maxDIDCard_mono [Finite X] [Fintype Y] (W : DiscreteChannel X Y) (n : ℕ)
    {lam1 lam2 lam1' lam2' : ℝ} (h1 : lam1 ≤ lam1') (h2 : lam2 ≤ lam2') :
    maxDIDCard W n lam1 lam2 ≤ maxDIDCard W n lam1' lam2' := by
  rw [maxDIDCard_def, maxDIDCard_def]
  rcases Set.eq_empty_or_nonempty {N : ℕ | ∃ C : DIDCode X Y n N,
      Function.Injective C.codewords ∧ IsAchievableDID W C lam1 lam2} with he | hne
  · rw [he, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne ?_
    rintro N ⟨C, hinj, hC⟩
    exact le_csSup (bddAbove_achievable_did_card W n lam1' lam2') ⟨C, hinj, hC.mono h1 h2⟩

/-- When `0 ≤ lam1` and `X` is nonempty, `1 ≤ maxDIDCard W n lam1 lam2`. -/
theorem one_le_maxDIDCard [Finite X] [Nonempty X] [Fintype Y] (W : DiscreteChannel X Y)
    (n : ℕ) {lam1 : ℝ} (h1 : 0 ≤ lam1) (lam2 : ℝ) :
    1 ≤ maxDIDCard W n lam1 lam2 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let C : DIDCode X Y n 1 :=
    { codewords := fun _ _ ↦ x₀
      regions := fun _ ↦ Set.univ }
  refine card_le_maxDIDCard C (fun a b _ ↦ Subsingleton.elim a b) ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hzero : didTypeIError W C i = 0 := by
      rw [didTypeIError_def]; exact Finset.sum_eq_zero fun y _ ↦ by simp [C]
    linarith
  · exact False.elim (hij (Subsingleton.elim i j))

/-- On a nonempty finite alphabet `X`, `maxDIDCard W n λ₁ λ₂` is attained by an achievable DID
code with injective codewords whenever `0 ≤ λ₁`. -/
theorem exists_didCode_card_eq_maxDIDCard [Finite X] [Nonempty X] [Fintype Y]
    (W : DiscreteChannel X Y) (n : ℕ) {lam1 : ℝ} (h1 : 0 ≤ lam1) (lam2 : ℝ) :
    ∃ C : DIDCode X Y n (maxDIDCard W n lam1 lam2),
      Function.Injective C.codewords ∧ IsAchievableDID W C lam1 lam2 := by
  have hmem : maxDIDCard W n lam1 lam2 ∈ {N : ℕ | ∃ C : DIDCode X Y n N,
      Function.Injective C.codewords ∧ IsAchievableDID W C lam1 lam2} := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let C₀ : DIDCode X Y n 1 := { codewords := fun _ _ ↦ x₀, regions := fun _ ↦ Set.univ }
    have h0 : ∀ i : Fin 1, didTypeIError W C₀ i ≤ lam1 := fun i ↦ by
      have hz : didTypeIError W C₀ i = 0 := by
        rw [didTypeIError_def]; exact Finset.sum_eq_zero fun y _ ↦ by simp [C₀]
      linarith
    have hne : {N : ℕ | ∃ C : DIDCode X Y n N,
        Function.Injective C.codewords ∧ IsAchievableDID W C lam1 lam2}.Nonempty :=
      ⟨1, C₀, fun a b _ ↦ Subsingleton.elim a b,
        ⟨h0, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩⟩
    exact Nat.sSup_mem hne (bddAbove_achievable_did_card W n lam1 lam2)
  exact hmem

/-- Optimal base-2 DID rate `R*(W, n, λ₁, λ₂) = (log₂ N*(W, n, λ₁, λ₂)) / n`. -/
noncomputable def optimalDIDRate [Fintype Y] (W : DiscreteChannel X Y)
    (n : ℕ) (lam1 lam2 : ℝ) : ℝ :=
  Real.logb 2 (maxDIDCard W n lam1 lam2 : ℝ) / (n : ℝ)

/-- Definitional expansion of `optimalDIDRate`. -/
lemma optimalDIDRate_def [Fintype Y] (W : DiscreteChannel X Y)
    (n : ℕ) (lam1 lam2 : ℝ) :
    optimalDIDRate W n lam1 lam2 =
      Real.logb 2 (maxDIDCard W n lam1 lam2 : ℝ) / (n : ℝ) := rfl

/-- Universal upper bound `optimalDIDRate W n λ₁ λ₂ ≤ log₂ |X|`. -/
theorem optimalDIDRate_le_logb_card [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    {n : ℕ} (hn : 1 ≤ n) {lam1 : ℝ} (h1 : 0 ≤ lam1) (lam2 : ℝ)
    [Nonempty X] :
    optimalDIDRate W n lam1 lam2 ≤ Real.logb 2 (Fintype.card X : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard_pos : (0 : ℝ) < maxDIDCard W n lam1 lam2 :=
    Nat.cast_pos.mpr (one_le_maxDIDCard W n h1 lam2)
  rw [optimalDIDRate_def, div_le_iff₀ hn_pos]
  calc Real.logb 2 (maxDIDCard W n lam1 lam2 : ℝ)
      ≤ Real.logb 2 ((Fintype.card X ^ n : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two hcard_pos
          (Nat.cast_le.mpr (maxDIDCard_le_card_pow W n lam1 lam2))
    _ = Real.logb 2 (Fintype.card X : ℝ) * (n : ℝ) := by
        rw [Nat.cast_pow, Real.logb_pow, mul_comm]

/-- First-order DID capacity `C_DID(W, λ₁, λ₂) = liminf_{n → ∞} R*(W, n, λ₁, λ₂)`. -/
noncomputable def firstOrderDIDCapacity [Fintype Y] (W : DiscreteChannel X Y)
    (lam1 lam2 : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ optimalDIDRate W n lam1 lam2) Filter.atTop

/-- Definitional expansion of `firstOrderDIDCapacity`. -/
lemma firstOrderDIDCapacity_def [Fintype Y] (W : DiscreteChannel X Y)
    (lam1 lam2 : ℝ) :
    firstOrderDIDCapacity W lam1 lam2 =
      Filter.liminf (fun n : ℕ ↦ optimalDIDRate W n lam1 lam2) Filter.atTop := rfl

/-- Reliability parameter `η_n = min λ_{1,n} λ_{2,n}`. -/
def reliabilityParam (lam1 lam2 : ℕ → ℝ) (n : ℕ) : ℝ := min (lam1 n) (lam2 n)

/-- Definitional expansion of `reliabilityParam`. -/
lemma reliabilityParam_def (lam1 lam2 : ℕ → ℝ) (n : ℕ) :
    reliabilityParam lam1 lam2 n = min (lam1 n) (lam2 n) := rfl

/-- Pointwise evaluation of `reliabilityParam`. -/
@[simp]
theorem reliabilityParam_apply (lam1 lam2 : ℕ → ℝ) (n : ℕ) :
    reliabilityParam lam1 lam2 n = min (lam1 n) (lam2 n) := rfl

end DIDCodeDefs

section BSCShells

/-- Binary symmetric channel `BSC(δ)` on `Bool` for `0 < δ < 1 / 2`. -/
noncomputable abbrev bsc (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    DiscreteChannel Bool Bool :=
  binarySymmetricChannel δ hδ0.le (by linarith)

/-- `unitInterval` crossover probability `δ` for `0 < δ < 1 / 2`. -/
def bscUnitInterval (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) : unitInterval :=
  ⟨δ, hδ0.le, by linarith⟩

/-- Coercion of `bscUnitInterval` to `ℝ`. -/
@[simp]
lemma coe_bscUnitInterval (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ((bscUnitInterval δ hδ0 hδ1 : unitInterval) : ℝ) = δ := rfl

/-- Output distribution `B_u = W^n(· | u)` on `Fin n → Bool` induced by `BSC(δ)` at codeword `u`. -/
noncomputable def bscOutputPMF (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {n : ℕ}
    (u : Fin n → Bool) : PMF (Fin n → Bool) :=
  dmcExtend n (bsc δ hδ0 hδ1) u

/-- Definitional expansion of `bscOutputPMF`. -/
lemma bscOutputPMF_def (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {n : ℕ}
    (u : Fin n → Bool) :
    bscOutputPMF δ hδ0 hδ1 u = dmcExtend n (bsc δ hδ0 hδ1) u := rfl

/-- Pointwise probability formula `B_u(y) = δ^{d_H(u, y)} (1 - δ)^{n - d_H(u, y)}`. -/
theorem toReal_bscOutputPMF_apply (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {n : ℕ}
    (u y : Fin n → Bool) :
    (bscOutputPMF δ hδ0 hδ1 u y).toReal =
      δ ^ hammingDist u y * (1 - δ) ^ (n - hammingDist u y) := by
  classical
  rw [bscOutputPMF_def, dmcExtend_apply, PMF.pi_apply]
  have hprod : (∏ i : Fin n, binarySymmetricChannel δ hδ0.le (by linarith) (u i) (y i)).toReal =
      ∏ i : Fin n, (binarySymmetricChannel δ hδ0.le (by linarith) (u i) (y i)).toReal :=
    ENNReal.toReal_prod Finset.univ
      (fun i : Fin n ↦ binarySymmetricChannel δ hδ0.le (by linarith) (u i) (y i))
  rw [hprod]
  simp_rw [toReal_binarySymmetricChannel_apply]
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ u i ≠ y i
  have hcard : S.card = hammingDist u y := by simp [S, hammingDist]
  have hcompl : Sᶜ.card = n - hammingDist u y := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  have hsplit : (∏ i : Fin n, if y i = u i then 1 - δ else δ) =
      (∏ i ∈ S, if y i = u i then 1 - δ else δ) *
        ∏ i ∈ Sᶜ, if y i = u i then 1 - δ else δ := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ u i ≠ y i)]
    congr 1
    congr 1
    ext i
    simp [S]
  rw [hsplit]
  have hp1 : (∏ i ∈ S, if y i = u i then 1 - δ else δ) = δ ^ S.card := by
    rw [Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const]
    have hne : u i ≠ y i := (Finset.mem_filter.mp hi).2
    simp [hne.symm]
  have hp2 : (∏ i ∈ Sᶜ, if y i = u i then 1 - δ else δ) = (1 - δ) ^ Sᶜ.card := by
    rw [Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const]
    have heq : u i = y i := by
      have hi' := Finset.mem_compl.mp hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi'
      exact hi'
    simp [heq]
  rw [hp1, hp2, hcard, hcompl]

/-- Hamming shell decoding region `D_u(r) = {y : Fin n → Bool | |d_H(u, y) - n δ| ≤ r}`
around `u` of mean weight `n * δ` and fluctuation radius `r`. -/
def bscHammingShell {n : ℕ} (δ r : ℝ) (u : Fin n → Bool) : Set (Fin n → Bool) :=
  {y : Fin n → Bool | |(hammingDist u y : ℝ) - (n : ℝ) * δ| ≤ r}

/-- Definitional expansion of `bscHammingShell`. -/
lemma bscHammingShell_def {n : ℕ} (δ r : ℝ) (u : Fin n → Bool) :
    bscHammingShell δ r u =
      {y : Fin n → Bool | |(hammingDist u y : ℝ) - (n : ℝ) * δ| ≤ r} := rfl

/-- Membership characterization for `bscHammingShell`. -/
@[simp]
theorem mem_bscHammingShell_iff {n : ℕ} {δ r : ℝ} {u y : Fin n → Bool} :
    y ∈ bscHammingShell δ r u ↔ |(hammingDist u y : ℝ) - (n : ℝ) * δ| ≤ r := Iff.rfl

/-- Translation map `x ↦ (fun i ↦ xor (u i) (x i))` on `Fin n → Bool` is an involution. -/
def boolWordXor {n : ℕ} (u v : Fin n → Bool) : Fin n → Bool := fun i ↦ xor (u i) (v i)

/-- Pointwise evaluation of `boolWordXor`. -/
@[simp]
lemma boolWordXor_apply {n : ℕ} (u v : Fin n → Bool) (i : Fin n) :
    boolWordXor u v i = xor (u i) (v i) := rfl

/-- `boolWordXor u` is an involution preserving Hamming distance. -/
@[simp]
lemma boolWordXor_self_left {n : ℕ} (u v : Fin n → Bool) :
    boolWordXor u (boolWordXor u v) = v := by
  ext i; simp

/-- `boolWordXor` preserves Hamming distance under translation. -/
lemma hammingDist_boolWordXor_left {n : ℕ} (u x y : Fin n → Bool) :
    hammingDist (boolWordXor u x) (boolWordXor u y) = hammingDist x y := by
  simp only [hammingDist, boolWordXor_apply]
  congr 1; ext i; cases u i <;> cases x i <;> cases y i <;> simp

/-- Equivariance of `bscOutputPMF` under binary translation `boolWordXor`. -/
theorem bscOutputPMF_boolWordXor (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {n : ℕ}
    (u w y : Fin n → Bool) :
    (bscOutputPMF δ hδ0 hδ1 (boolWordXor u w) (boolWordXor u y)).toReal =
      (bscOutputPMF δ hδ0 hδ1 w y).toReal := by
  rw [toReal_bscOutputPMF_apply, toReal_bscOutputPMF_apply, hammingDist_boolWordXor_left]

/-- Exact binomial distribution of `hammingDist u y` under `bscOutputPMF δ hδ0 hδ1 u`. -/
theorem sum_bscOutputPMF_hammingSphere (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {n : ℕ}
    (u : Fin n → Bool) (k : ℕ) :
    ∑ y ∈ TauCeti.hammingSphere u k, (bscOutputPMF δ hδ0 hδ1 u y).toReal =
      Bin(n, bscUnitInterval δ hδ0 hδ1).real {k} := by
  have hconst : ∀ y ∈ TauCeti.hammingSphere u k,
      (bscOutputPMF δ hδ0 hδ1 u y).toReal = δ ^ k * (1 - δ) ^ (n - k) := fun y hy ↦ by
    rw [toReal_bscOutputPMF_apply, TauCeti.mem_hammingSphere.mp hy]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, TauCeti.card_hammingSphere,
    TauCeti.hammingSphereVolume_def, Fintype.card_bool, Fintype.card_fin]
  simp only [Nat.add_one_sub_one, one_pow, mul_one, binomial_real_singleton, coe_bscUnitInterval]
  ring

/-- General sum of a function of `hammingDist u y` under `bscOutputPMF δ hδ0 hδ1 u` equals the
corresponding `Bin(n, δ)` expectation. -/
theorem sum_bscOutputPMF_pred (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {n : ℕ}
    (u : Fin n → Bool) (p : ℕ → Prop) [DecidablePred p] :
    (∑ y : Fin n → Bool, if p (hammingDist u y) then (bscOutputPMF δ hδ0 hδ1 u y).toReal else 0) =
      Bin(n, bscUnitInterval δ hδ0 hδ1).real {k : ℕ | p k} := by
  classical
  have hpart : (∑ y : Fin n → Bool,
      if p (hammingDist u y) then (bscOutputPMF δ hδ0 hδ1 u y).toReal else 0) =
      ∑ k ∈ Finset.range (n + 1),
        if p k then ∑ y ∈ TauCeti.hammingSphere u k, (bscOutputPMF δ hδ0 hδ1 u y).toReal
        else 0 := by
    have huniv : (Finset.univ : Finset (Fin n → Bool)) =
        (Finset.range (n + 1)).biUnion (TauCeti.hammingSphere u) := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, TauCeti.mem_hammingSphere,
        true_iff]
      refine ⟨hammingDist u y, Nat.lt_succ_of_le ?_, rfl⟩
      simpa [Fintype.card_fin] using hammingDist_le_card_fintype (x := u) (y := y)
    have hdisj : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (TauCeti.hammingSphere u) :=
      TauCeti.pairwiseDisjoint_hammingSphere u _
    rw [huniv, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : p k
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [TauCeti.mem_hammingSphere.mp hy]; simp [hk]
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      rw [TauCeti.mem_hammingSphere.mp hy]; simp [hk]
  rw [hpart]
  simp_rw [sum_bscOutputPMF_hammingSphere]
  have hmeas : Bin(n, bscUnitInterval δ hδ0 hδ1).real {k : ℕ | p k} =
      ∑ k ∈ Finset.range (n + 1),
        if p k then Bin(n, bscUnitInterval δ hδ0 hδ1).real {k} else 0 := by
    have hae : ∀ k : ℕ, n < k → Bin(n, bscUnitInterval δ hδ0 hδ1).real {k} = 0 := fun k hk ↦ by
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hk]; simp
    have hsplit : {k : ℕ | p k} ∩ ↑(Finset.range (n + 1)) =
        ↑((Finset.range (n + 1)).filter p) := by
      ext k; simp [and_comm]
    let tailSet : Set ℕ := {k : ℕ | n < k}
    have hzero_union :
        Bin(n, bscUnitInterval δ hδ0 hδ1) (⋃ k ∈ tailSet, ({k} : Set ℕ)) = 0 :=
      (measure_biUnion_null_iff (Set.to_countable tailSet)).mpr fun k hk ↦
        (measureReal_eq_zero_iff (μ := Bin(n, bscUnitInterval δ hδ0 hδ1)) (s := {k})).mp
          (hae k hk)
    have hnull : Bin(n, bscUnitInterval δ hδ0 hδ1).real
        ({k : ℕ | p k} \ ↑(Finset.range (n + 1))) = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun k hk ↦ ?_) hzero_union
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, not_lt] at hk
      exact Set.mem_iUnion₂.mpr ⟨k, Nat.succ_le_iff.mp hk.2, Set.mem_singleton k⟩
    have huni : {k : ℕ | p k} = ({k : ℕ | p k} ∩ ↑(Finset.range (n + 1))) ∪
        ({k : ℕ | p k} \ ↑(Finset.range (n + 1))) := by
      ext k; by_cases hk : k ∈ Finset.range (n + 1) <;> simp
    have hdisj2 : Disjoint ({k : ℕ | p k} ∩ ↑(Finset.range (n + 1)))
        ({k : ℕ | p k} \ ↑(Finset.range (n + 1))) := by
      rw [Set.disjoint_left]
      intro k hk1 hk2
      exact hk2.2 hk1.2
    rw [huni, measureReal_union hdisj2 .of_discrete, hnull, add_zero, hsplit,
      ← @Finset.biUnion_singleton_eq_self ℕ ((Finset.range (n + 1)).filter p),
      Finset.coe_biUnion]
    simp only [Finset.coe_singleton, Finset.mem_coe]
    rw [measureReal_biUnion_finset (s := (Finset.range (n + 1)).filter p)
        (f := fun k : ℕ ↦ ({k} : Set ℕ))
        (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab) (fun _ _ ↦ .of_discrete),
      Finset.sum_filter]
  exact hmeas.symm

/-- Type-I error of any `bscHammingShell` DID code at radius `r` equals the two-sided binomial
tail `Bin(n, δ).real {k | |(k : ℝ) - n * δ| > r}`. -/
theorem didTypeIError_bscHammingShell_eq_binomial (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n N : ℕ} (codewords : Fin N → (Fin n → Bool)) (r : ℝ) (i : Fin N) :
    didTypeIError (bsc δ hδ0 hδ1)
        ⟨codewords, fun j ↦ bscHammingShell δ r (codewords j)⟩ i =
      Bin(n, bscUnitInterval δ hδ0 hδ1).real {k : ℕ | r < |(k : ℝ) - (n : ℝ) * δ|} := by
  classical
  rw [didTypeIError_def]
  simpa [bscOutputPMF_def, bscHammingShell_def] using
    sum_bscOutputPMF_pred δ hδ0 hδ1 (codewords i) (fun k ↦ r < |(k : ℝ) - (n : ℝ) * δ|)

/-- Translation-invariance of type-II error for `bscHammingShell` codes:
`P_II(i, j) = B_0(D_{u_i ⊕ u_j}(r))`. -/
theorem didTypeIIError_bscHammingShell_eq_shift (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n N : ℕ} (codewords : Fin N → (Fin n → Bool)) (r : ℝ) (i j : Fin N) :
    didTypeIIError (bsc δ hδ0 hδ1)
        ⟨codewords, fun k ↦ bscHammingShell δ r (codewords k)⟩ i j =
      ∑ y : Fin n → Bool,
        if |(hammingDist (boolWordXor (codewords i) (codewords j)) y : ℝ) - (n : ℝ) * δ| ≤ r
        then (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) y).toReal else 0 := by
  classical
  rw [didTypeIIError_def]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := boolWordXor (codewords j)
      invFun := boolWordXor (codewords j)
      left_inv := boolWordXor_self_left (codewords j)
      right_inv := boolWordXor_self_left (codewords j) }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hzero : boolWordXor (codewords j) (fun _ ↦ false) = codewords j := by
    ext k; simp [boolWordXor]
  have hprob : (dmcExtend n (bsc δ hδ0 hδ1) (codewords j) (e y)).toReal =
      (bscOutputPMF δ hδ0 hδ1 (boolWordXor (codewords j) (fun _ ↦ false))
        (boolWordXor (codewords j) y)).toReal := by
    rw [bscOutputPMF_def, hzero]; rfl
  have hprob2 : (dmcExtend n (bsc δ hδ0 hδ1) (codewords j) (e y)).toReal =
      (bscOutputPMF δ hδ0 hδ1 (fun _ ↦ false) y).toReal :=
    hprob.trans (bscOutputPMF_boolWordXor δ hδ0 hδ1 _ _ _)
  have hdist : hammingDist (codewords i) (e y) =
      hammingDist (boolWordXor (codewords i) (codewords j)) y := by
    have h1 : boolWordXor (codewords j) (codewords i) =
        boolWordXor (codewords i) (codewords j) := by
      ext k; simp [boolWordXor, Bool.xor_comm]
    calc hammingDist (codewords i) (boolWordXor (codewords j) y)
        = hammingDist (boolWordXor (codewords j) (codewords i))
            (boolWordXor (codewords j) (boolWordXor (codewords j) y)) :=
          (hammingDist_boolWordXor_left (codewords j)
            (codewords i) (boolWordXor (codewords j) y)).symm
      _ = hammingDist (boolWordXor (codewords i) (codewords j)) y := by
          rw [boolWordXor_self_left, h1]
  simp only [bscHammingShell_def, Set.mem_ofPred_eq, hdist, hprob2]

end BSCShells

end Papers.arxiv_2608_03282
