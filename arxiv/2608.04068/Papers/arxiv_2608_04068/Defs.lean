module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Razeghi, "Tail-Calibrated
   Soft-Output GRAND for Finite-Memory Noise-Effect Posteriors", arXiv:2608.04068 (v1),
   https://arxiv.org/abs/2608.04068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tail-Calibrated Soft-Output GRAND: System Model and Core Definitions

Core mathematical definitions and foundational identities for Tail-Calibrated Soft-Output Guessing
Random Additive Noise Decoding (SOGRAND) over binary additive channels with finite-memory
noise-effect posteriors.

## Main declarations

* `Papers.arxiv_2608_04068.hardDecisionVec`, `Papers.arxiv_2608_04068.thresholdHardDecision`,
  `Papers.arxiv_2608_04068.bpskSymbol`, `Papers.arxiv_2608_04068.noiseEffect`: hard-decision
  mapping, BPSK symbol convention, and additive binary noise-effect correspondence.
* `Papers.arxiv_2608_04068.ambientPartition`, `Papers.arxiv_2608_04068.ambientPosterior`,
  `Papers.arxiv_2608_04068.codebookDenominator`, `Papers.arxiv_2608_04068.codebookAPP`:
  ambient full-space posterior distribution and codebook-conditioned a posteriori probabilities.
* `Papers.arxiv_2608_04068.firstOrderEnergy`, `Papers.arxiv_2608_04068.energyPartition`,
  `Papers.arxiv_2608_04068.gibbsPosterior`, `Papers.arxiv_2608_04068.forwardMass`,
  `Papers.arxiv_2608_04068.intervalVec`, `Papers.arxiv_2608_04068.excessEnergy`,
  `Papers.arxiv_2608_04068.burstAtomExcess`, `Papers.arxiv_2608_04068.IsBurstFavoring`:
  first-order finite-memory posterior energy model, partition function, Gibbs weights, forward
  recursion, and burst-favoring excess energy.
* `Papers.arxiv_2608_04068.IsEnergyOrdered`, `Papers.arxiv_2608_04068.queriedSet`,
  `Papers.arxiv_2608_04068.hitIndices`, `Papers.arxiv_2608_04068.codewordList`,
  `Papers.arxiv_2608_04068.queriedCodebookMass`, `Papers.arxiv_2608_04068.ambientTailMass`,
  `Papers.arxiv_2608_04068.unqueriedCodebookMass`,
  `Papers.arxiv_2608_04068.codebookDenominator_eq_add`: query prefix decomposition of the
  codebook-restricted denominator into queried mass and unqueried tail contribution.
* `Papers.arxiv_2608_04068.occupancyProb`, `Papers.arxiv_2608_04068.estUnqueriedMass`,
  `Papers.arxiv_2608_04068.estDenominator`, `Papers.arxiv_2608_04068.estCodebookAPP`,
  `Papers.arxiv_2608_04068.estMissingListProb`,
  `Papers.arxiv_2608_04068.trueMissingListProb`: random-codebook occupancy estimator and
  plug-in missing-list probability.

## Source correspondence

From `main.tex` (`arXiv:2608.04068v1`):

* Section 2 (`System Model`):
  `hardDecisionVec`, `noiseEffect`, `ambientPartition`, `ambientPosterior`,
  `codebookDenominator`, `codebookAPP`, `codebookAPP_eq_ambientPosterior_div`.
* Section 2.1 (`Finite-memory ambient posterior energy`): `firstOrderEnergy`, `energyPartition`,
  `gibbsPosterior`,
  `gibbsPosterior_memoryless`, `intervalVec`, `excessEnergy`, `burstAtomExcess`,
  `IsBurstFavoring`.
* Section 3 & Section 3.1 (`\label{eq:energy_ordering}`–`\label{eq:missing_list_estimate}`):
  `IsEnergyOrdered`, `forwardMass`, `queriedSet`, `hitIndices`,
  `codewordList`, `card_codewordList_eq_card_hitIndices`, `queriedCodebookMass`,
  `ambientTailMass`, `ambientTailMass_eq_one_sub`, `codebookDenominator_eq_add`, `occupancyProb`,
  `estUnqueriedMass`, `estDenominator`, `estCodebookAPP`, `estMissingListProb`,
  `trueMissingListProb`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_04068

open Finset Real

/-! ### Binary vectors, hard decisions, and additive noise effect -/

section BinaryVectors

/-- Hard-decision binary vector `y^n = (h(r_1), ..., h(r_n))` induced by a coordinatewise
hard-decision map `h : ℝ → ZMod 2` and a received real vector `r : Fin n → ℝ`. -/
def hardDecisionVec {n : ℕ} (h : ℝ → ZMod 2) (r : Fin n → ℝ) : Fin n → ZMod 2 :=
  fun i ↦ h (r i)

/-- Definitional unfolding of `hardDecisionVec`. -/
lemma hardDecisionVec_def {n : ℕ} (h : ℝ → ZMod 2) (r : Fin n → ℝ) :
    hardDecisionVec h r = fun i ↦ h (r i) := by rfl

@[simp]
lemma hardDecisionVec_apply {n : ℕ} (h : ℝ → ZMod 2) (r : Fin n → ℝ) (i : Fin n) :
    hardDecisionVec h r i = h (r i) := by rfl

/-- Zero-threshold BPSK hard-decision map sending negative samples to `1` and nonnegative
samples to `0`. -/
def thresholdHardDecision (r : ℝ) : ZMod 2 :=
  if r < 0 then 1 else 0

/-- Definitional unfolding of `thresholdHardDecision`. -/
lemma thresholdHardDecision_def (r : ℝ) :
    thresholdHardDecision r = if r < 0 then 1 else 0 := by rfl

/-- BPSK real constellation symbol `1 - 2 * b` mapping `0 ↦ +1` and `1 ↦ -1`. -/
def bpskSymbol (b : ZMod 2) : ℝ :=
  1 - 2 * (b.val : ℝ)

/-- Definitional unfolding of `bpskSymbol`. -/
lemma bpskSymbol_def (b : ZMod 2) :
    bpskSymbol b = 1 - 2 * (b.val : ℝ) := by rfl

@[simp]
lemma bpskSymbol_zero : bpskSymbol 0 = 1 := by
  simp [bpskSymbol]

@[simp]
lemma bpskSymbol_one : bpskSymbol 1 = -1 := by
  rw [bpskSymbol_def]
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [h1]
  norm_num

/-- Candidate hard-decision noise effect `z^n(c^n) = y^n ⊕ c^n` associated with hard-decision
vector `y` and candidate binary word `c`. -/
def noiseEffect {n : ℕ} (y c : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  y + c

/-- Definitional unfolding of `noiseEffect`. -/
lemma noiseEffect_def {n : ℕ} (y c : Fin n → ZMod 2) :
    noiseEffect y c = y + c := by rfl

@[simp]
lemma noiseEffect_apply {n : ℕ} (y c : Fin n → ZMod 2) (i : Fin n) :
    noiseEffect y c i = y i + c i := by rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

@[simp]
lemma noiseEffect_involutive {n : ℕ} (y c : Fin n → ZMod 2) :
    noiseEffect y (noiseEffect y c) = c := by
  ext i
  simp [← add_assoc, zmod2_add_self]

lemma noiseEffect_injective {n : ℕ} (y : Fin n → ZMod 2) :
    Function.Injective (noiseEffect y) :=
  fun c₁ c₂ h ↦ by simpa using congrArg (noiseEffect y) h

@[simp]
lemma noiseEffect_inj {n : ℕ} (y c₁ c₂ : Fin n → ZMod 2) :
    noiseEffect y c₁ = noiseEffect y c₂ ↔ c₁ = c₂ :=
  (noiseEffect_injective y).eq_iff

lemma noiseEffect_eq_iff {n : ℕ} (y c z : Fin n → ZMod 2) :
    noiseEffect y c = z ↔ c = noiseEffect y z := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

/-- Equivalence `z ↦ y + z` on binary words of length `n`. -/
def noiseEffectEquiv (n : ℕ) (y : Fin n → ZMod 2) :
    (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) where
  toFun := noiseEffect y
  invFun := noiseEffect y
  left_inv := noiseEffect_involutive y
  right_inv := noiseEffect_involutive y

@[simp]
lemma noiseEffectEquiv_apply (n : ℕ) (y z : Fin n → ZMod 2) :
    noiseEffectEquiv n y z = noiseEffect y z := by rfl

@[simp]
lemma noiseEffectEquiv_symm_apply (n : ℕ) (y z : Fin n → ZMod 2) :
    (noiseEffectEquiv n y).symm z = noiseEffect y z := by rfl

end BinaryVectors

/-! ### Ambient full-space posterior and codebook APP -/

section AmbientAndCodebookAPP

/-- Full-space likelihood normalizing sum `∑ u, Λ_{r^n}(u)` over `{0, 1}^n`. -/
def ambientPartition {n : ℕ} (lam : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ u : Fin n → ZMod 2, lam u

/-- Definitional unfolding of `ambientPartition`. -/
lemma ambientPartition_def {n : ℕ} (lam : (Fin n → ZMod 2) → ℝ) :
    ambientPartition lam = ∑ u : Fin n → ZMod 2, lam u := by rfl

lemma ambientPartition_nonneg {n : ℕ} {lam : (Fin n → ZMod 2) → ℝ}
    (hlam : ∀ z, 0 ≤ lam z) : 0 ≤ ambientPartition lam :=
  Finset.sum_nonneg fun z _ ↦ hlam z

lemma ambientPartition_pos {n : ℕ} {lam : (Fin n → ZMod 2) → ℝ}
    (hlam : ∀ z, 0 < lam z) : 0 < ambientPartition lam :=
  Finset.sum_pos (fun z _ ↦ hlam z) Finset.univ_nonempty

/-- Ambient full-space normalized posterior distribution
`π_{r^n}(z^n) = Λ_{r^n}(z^n) / ∑ u, Λ_{r^n}(u)`. -/
def ambientPosterior {n : ℕ} (lam : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) : ℝ :=
  lam z / ambientPartition lam

/-- Definitional unfolding of `ambientPosterior`. -/
lemma ambientPosterior_def {n : ℕ} (lam : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    ambientPosterior lam z = lam z / ambientPartition lam := by rfl

lemma ambientPosterior_apply {n : ℕ} (lam : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    ambientPosterior lam z = lam z / ambientPartition lam := by rfl

lemma ambientPosterior_nonneg {n : ℕ} {lam : (Fin n → ZMod 2) → ℝ}
    (hlam : ∀ z, 0 ≤ lam z) (z : Fin n → ZMod 2) :
    0 ≤ ambientPosterior lam z :=
  div_nonneg (hlam z) (ambientPartition_nonneg hlam)

lemma ambientPosterior_pos {n : ℕ} {lam : (Fin n → ZMod 2) → ℝ}
    (hlam : ∀ z, 0 < lam z) (z : Fin n → ZMod 2) :
    0 < ambientPosterior lam z :=
  div_pos (hlam z) (ambientPartition_pos hlam)

/-- The ambient full-space posterior weights sum to `1` whenever the normalizing sum is nonzero. -/
theorem sum_ambientPosterior_eq_one {n : ℕ} {lam : (Fin n → ZMod 2) → ℝ}
    (hZ : ambientPartition lam ≠ 0) :
    ∑ z : Fin n → ZMod 2, ambientPosterior lam z = 1 := by
  simp only [ambientPosterior_def]
  rw [← Finset.sum_div, ← ambientPartition_def]
  exact div_self hZ

/-- Codebook-restricted normalizing denominator
`D(C_n, r^n) = ∑ c ∈ C_n, π_{r^n}(y^n ⊕ c^n)`. -/
def codebookDenominator {n : ℕ} (C : Finset (Fin n → ZMod 2)) (y : Fin n → ZMod 2)
    (pi : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ c ∈ C, pi (noiseEffect y c)

/-- Definitional unfolding of `codebookDenominator`. -/
lemma codebookDenominator_def {n : ℕ} (C : Finset (Fin n → ZMod 2)) (y : Fin n → ZMod 2)
    (pi : (Fin n → ZMod 2) → ℝ) :
    codebookDenominator C y pi = ∑ c ∈ C, pi (noiseEffect y c) := by rfl

lemma codebookDenominator_nonneg {n : ℕ} (C : Finset (Fin n → ZMod 2)) (y : Fin n → ZMod 2)
    {pi : (Fin n → ZMod 2) → ℝ} (hpi : ∀ z, 0 ≤ pi z) :
    0 ≤ codebookDenominator C y pi :=
  Finset.sum_nonneg fun c _ ↦ hpi (noiseEffect y c)

lemma codebookDenominator_pos {n : ℕ} {C : Finset (Fin n → ZMod 2)} (hC : C.Nonempty)
    (y : Fin n → ZMod 2) {pi : (Fin n → ZMod 2) → ℝ} (hpi : ∀ z, 0 < pi z) :
    0 < codebookDenominator C y pi :=
  Finset.sum_pos (fun c _ ↦ hpi (noiseEffect y c)) hC

/-- Codebook-conditioned a posteriori probability
`Pr{X^n = c^n | R^n = r^n, C_n} = Λ_{r^n}(y^n ⊕ c^n) / ∑ c' ∈ C_n, Λ_{r^n}(y^n ⊕ c')`. -/
def codebookAPP {n : ℕ} (C : Finset (Fin n → ZMod 2)) (y : Fin n → ZMod 2)
    (lam : (Fin n → ZMod 2) → ℝ) (c : Fin n → ZMod 2) : ℝ :=
  lam (noiseEffect y c) / ∑ c' ∈ C, lam (noiseEffect y c')

/-- Definitional unfolding of `codebookAPP`. -/
lemma codebookAPP_def {n : ℕ} (C : Finset (Fin n → ZMod 2)) (y : Fin n → ZMod 2)
    (lam : (Fin n → ZMod 2) → ℝ) (c : Fin n → ZMod 2) :
    codebookAPP C y lam c = lam (noiseEffect y c) / ∑ c' ∈ C, lam (noiseEffect y c') := by rfl

/-- Multiplying all likelihoods by the same nonzero constant leaves `codebookAPP` unchanged. -/
theorem codebookAPP_mul_const {n : ℕ} (C : Finset (Fin n → ZMod 2)) (y : Fin n → ZMod 2)
    (lam : (Fin n → ZMod 2) → ℝ) {α : ℝ} (hα : α ≠ 0) (c : Fin n → ZMod 2) :
    codebookAPP C y (fun z ↦ α * lam z) c = codebookAPP C y lam c := by
  rw [codebookAPP_def, codebookAPP_def, ← Finset.mul_sum, mul_div_mul_left _ _ hα]

/-- Equivalence between the unnormalized likelihood ratio in `codebookAPP` and the ambient
posterior ratio `π_{r^n}(y^n ⊕ c^n) / D(C_n, r^n)`. -/
theorem codebookAPP_eq_ambientPosterior_div {n : ℕ} (C : Finset (Fin n → ZMod 2))
    (y : Fin n → ZMod 2) {lam : (Fin n → ZMod 2) → ℝ} (hZ : ambientPartition lam ≠ 0)
    (c : Fin n → ZMod 2) :
    codebookAPP C y lam c =
      ambientPosterior lam (noiseEffect y c) /
        codebookDenominator C y (ambientPosterior lam) := by
  rw [codebookAPP_def, codebookDenominator_def]
  simp only [ambientPosterior_def]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hZ]

end AmbientAndCodebookAPP

/-! ### First-order finite-memory posterior energy and burst atoms -/

section FirstOrderEnergy

/-- First-order finite-memory posterior energy
`E_{r^n}(z^n) = ∑_{i=1}^n α_i(z_i; r^n) + ∑_{i=2}^n β_i(z_{i-1}, z_i; r^n)`. -/
def firstOrderEnergy {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (z : Fin n → ZMod 2) : ℝ :=
  (∑ i : Fin n, alpha i (z i)) +
    ∑ i : Fin (n - 1), beta i (z ⟨i.1, by omega⟩) (z ⟨i.1 + 1, by omega⟩)

/-- Definitional unfolding of `firstOrderEnergy`. -/
lemma firstOrderEnergy_def {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (z : Fin n → ZMod 2) :
    firstOrderEnergy alpha beta z =
      (∑ i : Fin n, alpha i (z i)) +
        ∑ i : Fin (n - 1), beta i (z ⟨i.1, by omega⟩) (z ⟨i.1 + 1, by omega⟩) := by rfl

/-- Partition function `Z(r^n) = ∑_{u^n ∈ {0, 1}^n} exp(-E_{r^n}(u^n))` of an energy `E`. -/
def energyPartition {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ u : Fin n → ZMod 2, Real.exp (-E u)

/-- Definitional unfolding of `energyPartition`. -/
lemma energyPartition_def {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) :
    energyPartition E = ∑ u : Fin n → ZMod 2, Real.exp (-E u) := by rfl

lemma energyPartition_pos {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) :
    0 < energyPartition E :=
  Finset.sum_pos (fun u _ ↦ Real.exp_pos (-E u)) Finset.univ_nonempty

lemma energyPartition_ne_zero {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) :
    energyPartition E ≠ 0 :=
  (energyPartition_pos E).ne'

/-- Gibbs / Boltzmann ambient full-space posterior
`π_{r^n}(z^n) = exp(-E_{r^n}(z^n)) / Z(r^n)`. -/
def gibbsPosterior {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) : ℝ :=
  Real.exp (-E z) / energyPartition E

/-- Definitional unfolding of `gibbsPosterior`. -/
lemma gibbsPosterior_def {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    gibbsPosterior E z = Real.exp (-E z) / energyPartition E := by rfl

lemma gibbsPosterior_apply {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    gibbsPosterior E z = Real.exp (-E z) / energyPartition E := by rfl

lemma gibbsPosterior_pos {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    0 < gibbsPosterior E z :=
  div_pos (Real.exp_pos (-E z)) (energyPartition_pos E)

lemma gibbsPosterior_nonneg {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    0 ≤ gibbsPosterior E z :=
  (gibbsPosterior_pos E z).le

lemma gibbsPosterior_eq_ambientPosterior {n : ℕ} (E : (Fin n → ZMod 2) → ℝ)
    (z : Fin n → ZMod 2) :
    gibbsPosterior E z = ambientPosterior (fun u ↦ Real.exp (-E u)) z := by rfl

/-- The Gibbs posterior weights sum to `1` over all binary noise effects of length `n`. -/
theorem sum_gibbsPosterior_eq_one {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) :
    ∑ z : Fin n → ZMod 2, gibbsPosterior E z = 1 :=
  sum_ambientPosterior_eq_one (energyPartition_ne_zero E)

/-- When the transition potentials `β_i` vanish identically, `gibbsPosterior` factorizes
across coordinates as a memoryless product posterior. -/
theorem gibbsPosterior_memoryless {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (z : Fin n → ZMod 2) :
    gibbsPosterior (firstOrderEnergy alpha 0) z =
      (∏ i : Fin n, Real.exp (-alpha i (z i))) /
        energyPartition (firstOrderEnergy alpha 0) := by
  rw [gibbsPosterior_def]
  congr 1
  rw [firstOrderEnergy_def]
  simp [← Finset.sum_neg_distrib, Real.exp_sum]

/-- Finite-state forward recursion `F_i(b)` for the first-order posterior energy model,
initialized by `F_0(b) = exp(-α_0(b))` and updated by
`F_{k+1}(b) = exp(-α_{k+1}(b)) * ∑ a : ZMod 2, F_k(a) * exp(-β_k(a, b))`. -/
def forwardMass {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) : Fin n → ZMod 2 → ℝ
  | ⟨0, h0⟩, b => Real.exp (-alpha ⟨0, h0⟩ b)
  | ⟨k + 1, hk⟩, b =>
      Real.exp (-alpha ⟨k + 1, hk⟩ b) *
        ∑ a : ZMod 2, forwardMass alpha beta ⟨k, by omega⟩ a *
          Real.exp (-beta ⟨k, by omega⟩ a b)

@[simp]
lemma forwardMass_zero {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) (h0 : 0 < n) (b : ZMod 2) :
    forwardMass alpha beta ⟨0, h0⟩ b = Real.exp (-alpha ⟨0, h0⟩ b) := by
  simp [forwardMass]

@[simp]
lemma forwardMass_succ {n : ℕ} (alpha : Fin n → ZMod 2 → ℝ)
    (beta : Fin (n - 1) → ZMod 2 → ZMod 2 → ℝ) {k : ℕ} (hk : k + 1 < n) (b : ZMod 2) :
    forwardMass alpha beta ⟨k + 1, hk⟩ b =
      Real.exp (-alpha ⟨k + 1, hk⟩ b) *
        ∑ a : ZMod 2, forwardMass alpha beta ⟨k, by omega⟩ a *
          Real.exp (-beta ⟨k, by omega⟩ a b) := by
  simp [forwardMass]

/-- Binary interval indicator vector `1_{[ℓ, r]}` taking value `1` on coordinates `ℓ ≤ i ≤ r`
and `0` elsewhere. -/
def intervalVec (n ℓ r : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ if ℓ ≤ i.1 ∧ i.1 ≤ r then 1 else 0

/-- Definitional unfolding of `intervalVec`. -/
lemma intervalVec_def (n ℓ r : ℕ) :
    intervalVec n ℓ r = fun i ↦ if ℓ ≤ i.1 ∧ i.1 ≤ r then 1 else 0 := by rfl

@[simp]
lemma intervalVec_apply (n ℓ r : ℕ) (i : Fin n) :
    intervalVec n ℓ r i = if ℓ ≤ i.1 ∧ i.1 ≤ r then 1 else 0 := by rfl

/-- Excess energy `E_{r^n}(z^n) - E_{r^n}(0^n)` relative to the all-zero noise effect. -/
def excessEnergy {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) : ℝ :=
  E z - E 0

/-- Definitional unfolding of `excessEnergy`. -/
lemma excessEnergy_def {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    excessEnergy E z = E z - E 0 := by rfl

@[simp]
lemma excessEnergy_zero {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) :
    excessEnergy E 0 = 0 :=
  sub_self (E 0)

/-- Excess energy is invariant under adding a constant shift to the energy function. -/
theorem excessEnergy_add_const {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (c : ℝ)
    (z : Fin n → ZMod 2) :
    excessEnergy (fun u ↦ E u + c) z = excessEnergy E z := by
  simp [excessEnergy_def]

/-- Interval-atom excess energy `Γ_{r^n}([ℓ, r]) = E_{r^n}(1_{[ℓ, r]}) - E_{r^n}(0^n)`. -/
def burstAtomExcess {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (ℓ r : ℕ) : ℝ :=
  excessEnergy E (intervalVec n ℓ r)

/-- Definitional unfolding of `burstAtomExcess`. -/
lemma burstAtomExcess_def {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (ℓ r : ℕ) :
    burstAtomExcess E ℓ r = excessEnergy E (intervalVec n ℓ r) := by rfl

/-- A posterior energy `E` is burst-favoring on interval `[ℓ, r]` (`ℓ < r < n`) if the
contiguous run `1_{[ℓ, r]}` has strictly lower excess energy than the sum of isolated single-bit
excess energies over `[ℓ, r]`. -/
def IsBurstFavoring {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (ℓ r : ℕ) : Prop :=
  ℓ < r ∧ r < n ∧ burstAtomExcess E ℓ r < ∑ i ∈ Finset.Icc ℓ r, burstAtomExcess E i i

/-- Definitional unfolding of `IsBurstFavoring`. -/
lemma isBurstFavoring_def {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (ℓ r : ℕ) :
    IsBurstFavoring E ℓ r =
      (ℓ < r ∧ r < n ∧
        burstAtomExcess E ℓ r < ∑ i ∈ Finset.Icc ℓ r, burstAtomExcess E i i) := by rfl

@[simp]
theorem isBurstFavoring_iff {n : ℕ} {E : (Fin n → ZMod 2) → ℝ} {ℓ r : ℕ} :
    IsBurstFavoring E ℓ r ↔
      ℓ < r ∧ r < n ∧
        burstAtomExcess E ℓ r < ∑ i ∈ Finset.Icc ℓ r, burstAtomExcess E i i := by rfl

/-- The burst-favoring property is invariant under adding a constant shift to `E`. -/
theorem isBurstFavoring_add_const {n : ℕ} (E : (Fin n → ZMod 2) → ℝ) (c : ℝ) (ℓ r : ℕ) :
    IsBurstFavoring (fun u ↦ E u + c) ℓ r ↔ IsBurstFavoring E ℓ r := by
  simp [isBurstFavoring_iff, burstAtomExcess_def, excessEnergy_add_const]

end FirstOrderEnergy

/-! ### Energy-ordered query prefix and denominator decompositions -/

section QueryPrefixAndEstimators

/-- Predicate asserting that an enumeration `zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)` orders
all binary noise effects in nondecreasing posterior energy `E(z^{(0)}) ≤ ⋯ ≤ E(z^{(2^n - 1)})`. -/
def IsEnergyOrdered {n : ℕ} (E : (Fin n → ZMod 2) → ℝ)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) : Prop :=
  Monotone (E ∘ zOrd)

/-- Definitional unfolding of `IsEnergyOrdered`. -/
lemma isEnergyOrdered_def {n : ℕ} (E : (Fin n → ZMod 2) → ℝ)
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) :
    IsEnergyOrdered E zOrd = Monotone (E ∘ zOrd) := by rfl

@[simp]
theorem isEnergyOrdered_iff {n : ℕ} {E : (Fin n → ZMod 2) → ℝ}
    {zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)} :
    IsEnergyOrdered E zOrd ↔ ∀ i j : Fin (2 ^ n), i ≤ j → E (zOrd i) ≤ E (zOrd j) := by rfl

/-- Queried noise-effect prefix `A_q = {z^{(0)}, ..., z^{(q - 1)}}` after `q` queries. -/
def queriedSet {n : ℕ} (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    Finset (Fin n → ZMod 2) :=
  (Finset.univ.filter fun j : Fin (2 ^ n) ↦ j.1 < q).image zOrd

/-- Definitional unfolding of `queriedSet`. -/
lemma queriedSet_def {n : ℕ} (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    queriedSet zOrd q =
      (Finset.univ.filter fun j : Fin (2 ^ n) ↦ j.1 < q).image zOrd := by rfl

@[simp]
lemma mem_queriedSet_iff {n : ℕ} (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    (z : Fin n → ZMod 2) :
    z ∈ queriedSet zOrd q ↔ (zOrd.symm z).1 < q := by
  rw [queriedSet_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using (Finset.mem_filter.mp hj).2
  · intro h
    exact ⟨zOrd.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, by simp⟩

/-- Cardinality `|A_q| = min(q, 2^n)` of the queried prefix. -/
theorem card_queriedSet {n : ℕ} (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    (queriedSet zOrd q).card = min q (2 ^ n) := by
  rw [queriedSet_def, Finset.card_image_of_injective _ zOrd.injective]
  have hbij : (Finset.univ.filter fun j : Fin (2 ^ n) ↦ j.1 < q).card =
      (Finset.range (min q (2 ^ n))).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      have hjq : j.1 < q := (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (lt_min hjq j.2)
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      refine ⟨⟨k, lt_of_lt_of_le hk' (min_le_right _ _)⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hk' (min_le_left _ _)⟩
  simpa using hbij

/-- When `q ≤ 2^n`, the queried prefix `queriedSet zOrd q` has exact cardinality `q`. -/
theorem card_queriedSet_of_le {n : ℕ} (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2))
    {q : ℕ} (hq : q ≤ 2 ^ n) :
    (queriedSet zOrd q).card = q := by
  rw [card_queriedSet, min_eq_left hq]

/-- Set of successful query indices `J_q = {j < q : y^n ⊕ z^{(j)} ∈ C_n}` in the first `q`
queries. -/
def hitIndices {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun j : Fin (2 ^ n) ↦ j.1 < q ∧ noiseEffect y (zOrd j) ∈ C

/-- Definitional unfolding of `hitIndices`. -/
lemma hitIndices_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    hitIndices y C zOrd q =
      Finset.univ.filter fun j : Fin (2 ^ n) ↦ j.1 < q ∧ noiseEffect y (zOrd j) ∈ C := by rfl

@[simp]
lemma mem_hitIndices_iff {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (j : Fin (2 ^ n)) :
    j ∈ hitIndices y C zOrd q ↔ j.1 < q ∧ noiseEffect y (zOrd j) ∈ C := by
  simp [hitIndices_def]

/-- Codeword list `L_q = {y^n ⊕ z^{(j)} : j ∈ J_q}` found during the first `q` queries. -/
def codewordList {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) : Finset (Fin n → ZMod 2) :=
  (hitIndices y C zOrd q).image (fun j ↦ noiseEffect y (zOrd j))

/-- Definitional unfolding of `codewordList`. -/
lemma codewordList_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    codewordList y C zOrd q =
       (hitIndices y C zOrd q).image (fun j ↦ noiseEffect y (zOrd j)) := by rfl

@[simp]
lemma mem_codewordList_iff {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (c : Fin n → ZMod 2) :
    c ∈ codewordList y C zOrd q ↔ (zOrd.symm (noiseEffect y c)).1 < q ∧ c ∈ C := by
  rw [codewordList_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hjq, hjC⟩ := (mem_hitIndices_iff y C zOrd q j).mp hj
    simpa using ⟨hjq, hjC⟩
  · rintro ⟨hcq, hcC⟩
    refine ⟨zOrd.symm (noiseEffect y c), ?_, by simp⟩
    exact (mem_hitIndices_iff y C zOrd q _).mpr ⟨hcq, by simpa using hcC⟩

lemma codewordList_subset {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    codewordList y C zOrd q ⊆ C := by
  intro c hc
  exact ((mem_codewordList_iff y C zOrd q c).mp hc).2

/-- Bijection between listed codewords and hit query indices: `|L_q| = |J_q|`. -/
theorem card_codewordList_eq_card_hitIndices {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) :
    (codewordList y C zOrd q).card = (hitIndices y C zOrd q).card := by
  rw [codewordList_def]
  exact Finset.card_image_of_injective _ ((noiseEffect_injective y).comp zOrd.injective)

/-- Queried codebook-restricted ambient mass `S_q = ∑_{j ∈ J_q} π_{r^n}(z^{(j)})`. -/
def queriedCodebookMass {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ j ∈ hitIndices y C zOrd q, pi (zOrd j)

/-- Definitional unfolding of `queriedCodebookMass`. -/
lemma queriedCodebookMass_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) :
    queriedCodebookMass y C zOrd q pi = ∑ j ∈ hitIndices y C zOrd q, pi (zOrd j) := by rfl

lemma queriedCodebookMass_nonneg {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) {pi : (Fin n → ZMod 2) → ℝ}
    (hpi : ∀ z, 0 ≤ pi z) :
    0 ≤ queriedCodebookMass y C zOrd q pi :=
  Finset.sum_nonneg fun j _ ↦ hpi (zOrd j)

lemma queriedCodebookMass_eq_sum_codewordList {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    (pi : (Fin n → ZMod 2) → ℝ) :
    queriedCodebookMass y C zOrd q pi =
      ∑ c ∈ codewordList y C zOrd q, pi (noiseEffect y c) := by
  rw [queriedCodebookMass_def, codewordList_def, Finset.sum_image]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · intro j₁ _ j₂ _ h
    exact zOrd.injective (noiseEffect_injective y h)

/-- Ambient posterior tail mass `T_q = ∑_{z ∉ A_q} π_{r^n}(z)` outside the queried prefix. -/
def ambientTailMass {n : ℕ} (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    (pi : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ z ∈ Finset.univ \ queriedSet zOrd q, pi z

/-- Definitional unfolding of `ambientTailMass`. -/
lemma ambientTailMass_def {n : ℕ} (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    (pi : (Fin n → ZMod 2) → ℝ) :
    ambientTailMass zOrd q pi = ∑ z ∈ Finset.univ \ queriedSet zOrd q, pi z := by rfl

lemma ambientTailMass_nonneg {n : ℕ} (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    {pi : (Fin n → ZMod 2) → ℝ} (hpi : ∀ z, 0 ≤ pi z) :
    0 ≤ ambientTailMass zOrd q pi :=
  Finset.sum_nonneg fun z _ ↦ hpi z

/-- Prefix-subtraction formula `T_q = 1 - ∑_{j < q} π_{r^n}(z^{(j)})` for any normalized
ambient posterior `π`. -/
theorem ambientTailMass_eq_one_sub {n : ℕ} (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    {pi : (Fin n → ZMod 2) → ℝ} (hsum : ∑ z : Fin n → ZMod 2, pi z = 1) :
    ambientTailMass zOrd q pi =
      1 - ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.1 < q), pi (zOrd j) := by
  rw [ambientTailMass_def]
  have hpart := Finset.sum_sdiff (Finset.subset_univ (queriedSet zOrd q)) (f := pi)
  rw [hsum] at hpart
  have hpref : ∑ x ∈ queriedSet zOrd q, pi x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) ↦ j.1 < q), pi (zOrd j) := by
    rw [queriedSet_def, Finset.sum_image zOrd.injective.injOn]
  linarith

/-- Unqueried codebook-restricted denominator contribution
`U_q = ∑_{z ∉ A_q} π_{r^n}(z) · 1{y^n ⊕ z ∈ C_n}`. -/
def unqueriedCodebookMass {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) : ℝ :=
  ∑ z ∈ Finset.univ \ queriedSet zOrd q, if noiseEffect y z ∈ C then pi z else 0

/-- Definitional unfolding of `unqueriedCodebookMass`. -/
lemma unqueriedCodebookMass_def {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) :
    unqueriedCodebookMass y C zOrd q pi =
      ∑ z ∈ Finset.univ \ queriedSet zOrd q, if noiseEffect y z ∈ C then pi z else 0 := by rfl

lemma unqueriedCodebookMass_nonneg {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) {pi : (Fin n → ZMod 2) → ℝ}
    (hpi : ∀ z, 0 ≤ pi z) :
    0 ≤ unqueriedCodebookMass y C zOrd q pi := by
  refine Finset.sum_nonneg fun z _ ↦ ?_
  split_ifs
  · exact hpi z
  · exact le_rfl

lemma unqueriedCodebookMass_le_ambientTailMass {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    {pi : (Fin n → ZMod 2) → ℝ} (hpi : ∀ z, 0 ≤ pi z) :
    unqueriedCodebookMass y C zOrd q pi ≤ ambientTailMass zOrd q pi := by
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hpi z

/-- Exact additive decomposition `D(C_n, r^n) = S_q + U_q` of the codebook-restricted
normalizing denominator after `q` queries. -/
theorem codebookDenominator_eq_add {n : ℕ} (y : Fin n → ZMod 2) (C : Finset (Fin n → ZMod 2))
    (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ) (pi : (Fin n → ZMod 2) → ℝ) :
    codebookDenominator C y pi =
      queriedCodebookMass y C zOrd q pi + unqueriedCodebookMass y C zOrd q pi := by
  rw [codebookDenominator_def, queriedCodebookMass_eq_sum_codewordList, unqueriedCodebookMass_def]
  have hbij : ∑ c ∈ C, pi (noiseEffect y c) =
      ∑ z : Fin n → ZMod 2, if noiseEffect y z ∈ C then pi z else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun c _ ↦ noiseEffect y c) ?_ ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hc⟩
    · intro c₁ _ c₂ _ h
      exact noiseEffect_injective y h
    · intro z hz
      exact ⟨noiseEffect y z, (Finset.mem_filter.mp hz).2, by simp⟩
    · intro c _
      simp
  rw [hbij, ← Finset.sum_sdiff (Finset.subset_univ (queriedSet zOrd q))]
  have hprefix : ∑ z ∈ queriedSet zOrd q, (if noiseEffect y z ∈ C then pi z else 0) =
      ∑ c ∈ codewordList y C zOrd q, pi (noiseEffect y c) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun z _ ↦ noiseEffect y z) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzA, hzC⟩ := Finset.mem_filter.mp hz
      rw [mem_queriedSet_iff] at hzA
      exact (mem_codewordList_iff y C zOrd q _).mpr ⟨by simpa using hzA, hzC⟩
    · intro z₁ _ z₂ _ h
      exact noiseEffect_injective y h
    · intro c hc
      obtain ⟨hcq, hcC⟩ := (mem_codewordList_iff y C zOrd q c).mp hc
      refine ⟨noiseEffect y c, ?_, by simp⟩
      exact Finset.mem_filter.mpr ⟨(mem_queriedSet_iff zOrd q _).mpr (by simpa using hcq),
        by simpa using hcC⟩
    · intro z _
      simp
  rw [hprefix, add_comm]

/-- Conditional occupancy probability `p_q = (M - |L_q|) / (2^n - q)` under fixed-size random
coding after `q` queries. -/
def occupancyProb (n M listCard q : ℕ) : ℝ :=
  ((M : ℝ) - (listCard : ℝ)) / ((2 ^ n : ℝ) - (q : ℝ))

/-- Definitional unfolding of `occupancyProb`. -/
lemma occupancyProb_def (n M listCard q : ℕ) :
    occupancyProb n M listCard q = ((M : ℝ) - (listCard : ℝ)) / ((2 ^ n : ℝ) - (q : ℝ)) := by rfl

lemma occupancyProb_nonneg {n M listCard q : ℕ} (hM : listCard ≤ M) (hq : q < 2 ^ n) :
    0 ≤ occupancyProb n M listCard q := by
  rw [occupancyProb_def]
  have hnum : (0 : ℝ) ≤ (M : ℝ) - (listCard : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hM)
  have hden : (0 : ℝ) < (2 ^ n : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast hq
    linarith
  exact div_nonneg hnum hden.le

lemma occupancyProb_le_one {n M listCard q : ℕ} (hKM : M - listCard ≤ 2 ^ n - q)
    (hq : q < 2 ^ n) :
    occupancyProb n M listCard q ≤ 1 := by
  rw [occupancyProb_def]
  have hden : (0 : ℝ) < (2 ^ n : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast hq
    linarith
  rw [div_le_one hden]
  have h1 : (M : ℝ) - (listCard : ℝ) ≤ ((M - listCard : ℕ) : ℝ) := by
    rcases le_total listCard M with hle | hlt
    · rw [Nat.cast_sub hle]
    · rw [Nat.sub_eq_zero_of_le hlt, Nat.cast_zero]
      have : (M : ℝ) ≤ (listCard : ℝ) := Nat.cast_le.mpr hlt
      linarith
  have h2 : ((M - listCard : ℕ) : ℝ) ≤ ((2 ^ n - q : ℕ) : ℝ) := Nat.cast_le.mpr hKM
  have h3 : ((2 ^ n - q : ℕ) : ℝ) = (2 ^ n : ℝ) - (q : ℝ) := by
    rw [Nat.cast_sub hq.le]
    push_cast
    rfl
  linarith

/-- Plug-in estimator `Uhat_q = p_q · T_q` of the unqueried codebook-restricted denominator. -/
def estUnqueriedMass (p T : ℝ) : ℝ :=
  p * T

/-- Definitional unfolding of `estUnqueriedMass`. -/
lemma estUnqueriedMass_def (p T : ℝ) : estUnqueriedMass p T = p * T := by rfl

/-- Estimated normalizing denominator `Dhat_q = S_q + Uhat_q`. -/
def estDenominator (S Uhat : ℝ) : ℝ :=
  S + Uhat

/-- Definitional unfolding of `estDenominator`. -/
lemma estDenominator_def (S Uhat : ℝ) : estDenominator S Uhat = S + Uhat := by rfl

/-- Estimated listed-codeword APP `Phat_q{X^n = c | R^n = r^n, C_n} = π_{r^n}(y^n ⊕ c) / Dhat_q`. -/
def estCodebookAPP {n : ℕ} (y : Fin n → ZMod 2) (pi : (Fin n → ZMod 2) → ℝ)
    (Dhat : ℝ) (c : Fin n → ZMod 2) : ℝ :=
  pi (noiseEffect y c) / Dhat

/-- Definitional unfolding of `estCodebookAPP`. -/
lemma estCodebookAPP_def {n : ℕ} (y : Fin n → ZMod 2) (pi : (Fin n → ZMod 2) → ℝ)
    (Dhat : ℝ) (c : Fin n → ZMod 2) :
    estCodebookAPP y pi Dhat c = pi (noiseEffect y c) / Dhat := by rfl

/-- Plug-in missing-list probability estimate `Phat_miss(q) = Uhat_q / (S_q + Uhat_q)`. -/
def estMissingListProb (S Uhat : ℝ) : ℝ :=
  Uhat / (S + Uhat)

/-- Definitional unfolding of `estMissingListProb`. -/
lemma estMissingListProb_def (S Uhat : ℝ) :
    estMissingListProb S Uhat = Uhat / (S + Uhat) := by rfl

/-- True codebook-restricted missing-list probability `P_miss(q) = U_q / (S_q + U_q)`. -/
def trueMissingListProb (S U : ℝ) : ℝ :=
  U / (S + U)

/-- Definitional unfolding of `trueMissingListProb`. -/
lemma trueMissingListProb_def (S U : ℝ) :
    trueMissingListProb S U = U / (S + U) := by rfl

/-- The estimated listed-codeword APPs and plug-in missing-list estimate sum to `1` whenever
the estimated denominator `Dhat_q = S_q + Uhat_q` is nonzero. -/
theorem sum_estCodebookAPP_add_estMissingListProb {n : ℕ} (y : Fin n → ZMod 2)
    (C : Finset (Fin n → ZMod 2)) (zOrd : Fin (2 ^ n) ≃ (Fin n → ZMod 2)) (q : ℕ)
    (pi : (Fin n → ZMod 2) → ℝ) {Uhat : ℝ}
    (hD : queriedCodebookMass y C zOrd q pi + Uhat ≠ 0) :
    (∑ c ∈ codewordList y C zOrd q,
        estCodebookAPP y pi (estDenominator (queriedCodebookMass y C zOrd q pi) Uhat) c) +
      estMissingListProb (queriedCodebookMass y C zOrd q pi) Uhat = 1 := by
  simp only [estCodebookAPP_def, estDenominator_def, estMissingListProb_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← queriedCodebookMass_eq_sum_codewordList, ← add_mul]
  exact mul_inv_cancel₀ hD

end QueryPrefixAndEstimators

end Papers.arxiv_2608_04068
