module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Jury Radkovski, Suriyah
   Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model", arXiv:2610.12653 (v1),
   https://arxiv.org/abs/2610.12653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Resonance Denominators, Recursion Coefficients, and Catalan Majorant Bounds

Formalization of Sections 3.8 and 3.9 setup (ansatz eigenvectors, resonance denominators
`B_{k,j}(g)`, recursive coefficients `c_{k,j}(g)`, odd-`k` resonance cancellation, uniqueness,
order-2 explicit formulas, and Catalan majorization bounds) of Borinsky, Radkovski, and
Rajalingam Kannagi, "Tropical QFT and the sine-Gordon model" (`arXiv:2610.12653v1`), under
standard Lean axioms.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2610_12653

private def kroneckerPair (j₁ j₂ j : ℕ) : ℝ :=
  (if j₁ + j₂ = j then 1 else 0) + (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0)

/-! ### Section 1: Ansatz Eigenvectors, Resonance Denominators, and Recursion -/

/-- Resonance denominator `B_{k,j}(g) = (2 - g^2) * k - 2 + j^2 * g^2`. -/
def renModeB (g : ℝ) (k j : ℕ) : ℝ := (2 - g ^ 2) * (k : ℝ) - 2 + (j : ℝ) ^ 2 * g ^ 2

/-- Unfolding equality for `renModeB`. -/
theorem renModeB_def :
    renModeB = fun (g : ℝ) (k j : ℕ) ↦ (2 - g ^ 2) * (k : ℝ) - 2 + (j : ℝ) ^ 2 * g ^ 2 := by
  unfold renModeB; rfl

/-- Pointwise evaluation formula for `renModeB`. -/
@[simp, grind =] theorem renModeB_apply (g : ℝ) (k j : ℕ) :
    renModeB g k j = (2 - g ^ 2) * (k : ℝ) - 2 + (j : ℝ) ^ 2 * g ^ 2 := by unfold renModeB; rfl

/-- Each mode `α^k * cos(j * g * φ)` is an eigenvector of `P^ren = -2 + (2 - g^2) α ∂_α`. -/
theorem ansatzMode_pren_eigenvector (g φ : ℝ) (k j : ℕ) (α : ℝ) :
    HasDerivAt (fun a ↦ a ^ k * Real.cos ((j : ℝ) * g * φ))
        ((k : ℝ) * α ^ (k - 1) * Real.cos ((j : ℝ) * g * φ)) α ∧
      -2 * (α ^ k * Real.cos ((j : ℝ) * g * φ)) +
        (2 - g ^ 2) * α * ((k : ℝ) * α ^ (k - 1) * Real.cos ((j : ℝ) * g * φ)) =
        ((2 - g ^ 2) * (k : ℝ) - 2) * (α ^ k * Real.cos ((j : ℝ) * g * φ)) := by
  refine ⟨(hasDerivAt_pow k α).mul_const _, ?_⟩
  rcases k with _ | k <;> [simp; (simp [pow_succ]; ring)]

/-- Each mode `α^k * cos(j * g * φ)` is an eigenvector of `∂_φ^2` with eigenvalue `-j^2 g^2`. -/
theorem ansatzMode_dphi2_eigenvector (g α : ℝ) (k j : ℕ) (φ : ℝ) :
    HasDerivAt (fun t ↦ α ^ k * Real.cos ((j : ℝ) * g * t))
        (-((j : ℝ) * g) * α ^ k * Real.sin ((j : ℝ) * g * φ)) φ ∧
      HasDerivAt (fun t ↦ -((j : ℝ) * g) * α ^ k * Real.sin ((j : ℝ) * g * t))
        (-((j : ℝ) ^ 2 * g ^ 2) * (α ^ k * Real.cos ((j : ℝ) * g * φ))) φ := by
  have hd : HasDerivAt (fun s : ℝ ↦ (j : ℝ) * g * s) ((j : ℝ) * g) φ := by
    simpa using (hasDerivAt_id φ).const_mul ((j : ℝ) * g)
  refine ⟨?_, ?_⟩
  · simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((Real.hasDerivAt_cos ((j : ℝ) * g * φ)).comp φ hd).const_mul (α ^ k)
  · simpa [sq, mul_assoc, mul_comm, mul_left_comm] using
      ((Real.hasDerivAt_sin ((j : ℝ) * g * φ)).comp φ hd).const_mul (-((j : ℝ) * g) * α ^ k)

/-- Non-resonant coupling condition `0 < g^2 < 2` and `g^2 ≠ 2 - 2 / k` for all `k ≥ 1`. -/
def IsNonResonantCoupling (g : ℝ) : Prop :=
  0 < g ^ 2 ∧ g ^ 2 < 2 ∧ ∀ k : ℕ, 1 ≤ k → g ^ 2 ≠ 2 - 2 / (k : ℝ)

/-- Unfolding characterization of `IsNonResonantCoupling`. -/
theorem IsNonResonantCoupling_def (g : ℝ) :
    IsNonResonantCoupling g ↔
      0 < g ^ 2 ∧ g ^ 2 < 2 ∧ ∀ k : ℕ, 1 ≤ k → g ^ 2 ≠ 2 - 2 / (k : ℝ) := Iff.rfl

/-- `@[simp]` characterization of `IsNonResonantCoupling`. -/
@[simp, grind =] theorem IsNonResonantCoupling_iff (g : ℝ) :
    IsNonResonantCoupling g ↔
      0 < g ^ 2 ∧ g ^ 2 < 2 ∧ ∀ k : ℕ, 1 ≤ k → g ^ 2 ≠ 2 - 2 / (k : ℝ) := Iff.rfl

/-- Positivity of `g^2` from `IsNonResonantCoupling g`. -/
theorem IsNonResonantCoupling.g_sq_pos {g : ℝ} (hg : IsNonResonantCoupling g) : 0 < g ^ 2 := hg.1

/-- Upper bound `g^2 < 2` from `IsNonResonantCoupling g`. -/
theorem IsNonResonantCoupling.g_sq_lt_two {g : ℝ} (hg : IsNonResonantCoupling g) : g ^ 2 < 2 :=
  hg.2.1

/-- Non-resonance condition at `k ≥ 1` from `IsNonResonantCoupling g`. -/
theorem IsNonResonantCoupling.nonResonant {g : ℝ} (hg : IsNonResonantCoupling g) {k : ℕ}
    (hk : 1 ≤ k) : g ^ 2 ≠ 2 - 2 / (k : ℝ) := hg.2.2 k hk

/-- Weakened non-resonant condition requiring `g^2 ≠ 2 - 2 / k` only for even `k ≥ 1`. -/
def IsEvenNonResonantCoupling (g : ℝ) : Prop :=
  0 < g ^ 2 ∧ g ^ 2 < 2 ∧ ∀ k : ℕ, 1 ≤ k → Even k → g ^ 2 ≠ 2 - 2 / (k : ℝ)

/-- Unfolding characterization of `IsEvenNonResonantCoupling`. -/
theorem IsEvenNonResonantCoupling_def (g : ℝ) :
    IsEvenNonResonantCoupling g ↔
      0 < g ^ 2 ∧ g ^ 2 < 2 ∧ ∀ k : ℕ, 1 ≤ k → Even k → g ^ 2 ≠ 2 - 2 / (k : ℝ) := Iff.rfl

/-- `@[simp]` characterization of `IsEvenNonResonantCoupling`. -/
@[simp, grind =] theorem IsEvenNonResonantCoupling_iff (g : ℝ) :
    IsEvenNonResonantCoupling g ↔
      0 < g ^ 2 ∧ g ^ 2 < 2 ∧ ∀ k : ℕ, 1 ≤ k → Even k → g ^ 2 ≠ 2 - 2 / (k : ℝ) := Iff.rfl

/-- Positivity of `g^2` from `IsEvenNonResonantCoupling g`. -/
theorem IsEvenNonResonantCoupling.g_sq_pos {g : ℝ} (hg : IsEvenNonResonantCoupling g) :
    0 < g ^ 2 := hg.1

/-- Upper bound `g^2 < 2` from `IsEvenNonResonantCoupling g`. -/
theorem IsEvenNonResonantCoupling.g_sq_lt_two {g : ℝ} (hg : IsEvenNonResonantCoupling g) :
    g ^ 2 < 2 := hg.2.1

/-- Non-resonance condition at even `k ≥ 1` from `IsEvenNonResonantCoupling g`. -/
theorem IsEvenNonResonantCoupling.nonResonant {g : ℝ} (hg : IsEvenNonResonantCoupling g) {k : ℕ}
    (hk : 1 ≤ k) (he : Even k) : g ^ 2 ≠ 2 - 2 / (k : ℝ) := hg.2.2 k hk he

/-- Every `IsNonResonantCoupling` satisfies `IsEvenNonResonantCoupling`. -/
theorem IsNonResonantCoupling.to_even {g : ℝ} (hg : IsNonResonantCoupling g) :
    IsEvenNonResonantCoupling g := ⟨hg.1, hg.2.1, fun k hk _ ↦ hg.2.2 k hk⟩

/-- For `0 < g^2 < 2`, `k ≥ 2`, and `j ≥ 1`, `B_{k,j}(g) ≥ 2 - g^2 > 0`. -/
theorem renModeB_pos_of_pos_mode {g : ℝ} (_hg0 : 0 < g ^ 2) (hg2 : g ^ 2 < 2)
    {k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j) :
    2 - g ^ 2 ≤ renModeB g k j ∧ 0 < renModeB g k j := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hB : 2 - g ^ 2 ≤ renModeB g k j := by
    rw [renModeB_apply]; nlinarith [sq_nonneg ((j : ℝ) - 1), sq_nonneg g]
  exact ⟨hB, lt_of_lt_of_le (sub_pos.mpr hg2) hB⟩

/-- Under `0 < g^2 < 2`, `B_{k,j}(g) = 0` for `k ≥ 2` holds iff `j = 0` and `g^2 = 2 - 2 / k`. -/
theorem renModeB_eq_zero_iff {g : ℝ} (hg0 : 0 < g ^ 2) (hg2 : g ^ 2 < 2)
    {k j : ℕ} (hk : 2 ≤ k) :
    renModeB g k j = 0 ↔ j = 0 ∧ g ^ 2 = 2 - 2 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by positivity
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [renModeB_apply]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero, true_and]
    exact ⟨fun h ↦ by field_simp [hkpos.ne']; linarith,
      fun h ↦ by rw [h]; field_simp [hkpos.ne']; ring⟩
  · exact ⟨fun h ↦ False.elim ((renModeB_pos_of_pos_mode hg0 hg2 hk hj).2.ne' h),
      fun ⟨h0, _⟩ ↦ False.elim (hj.ne' h0)⟩

/-- Under `IsEvenNonResonantCoupling g`, `B_{k,j}(g) ≠ 0` whenever `k ≥ 2` and `Even k`. -/
theorem renModeB_ne_zero_of_even_nonResonant {g : ℝ} (hg : IsEvenNonResonantCoupling g)
    {k j : ℕ} (hk : 2 ≤ k) (he : Even k) : renModeB g k j ≠ 0 := fun h0 ↦ by
  obtain ⟨rfl, heq⟩ := (renModeB_eq_zero_iff hg.1 hg.2.1 hk).mp h0
  exact hg.2.2 k (by omega) he heq

/-- Under `IsNonResonantCoupling g`, `B_{k,j}(g) ≠ 0` for all `k ≥ 2` and `j : ℕ`. -/
theorem renModeB_ne_zero_of_nonResonant {g : ℝ} (hg : IsNonResonantCoupling g)
    {k j : ℕ} (hk : 2 ≤ k) : renModeB g k j ≠ 0 := fun h0 ↦ by
  obtain ⟨rfl, heq⟩ := (renModeB_eq_zero_iff hg.1 hg.2.1 hk).mp h0
  exact hg.2.2 k (by omega) heq

/-- Right-hand side of the recursive relation `\eqref{eq:recursion}` at `(k, j)`. -/
noncomputable def renRecursionRHS (g : ℝ) (c : ℕ → ℕ → ℝ) (k j : ℕ) : ℝ :=
  -(g ^ 2) / 2 * ∑ k₁ ∈ Finset.Ico 1 k, ((2 - g ^ 2) * (k₁ : ℝ) - 2) *
    ∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k - k₁ + 1),
      (j₂ : ℝ) ^ 2 * c k₁ j₁ * c (k - k₁) j₂ *
        ((if j₁ + j₂ = j then 1 else 0) +
          (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0))

/-- Unfolding equality for `renRecursionRHS`. -/
theorem renRecursionRHS_def :
    renRecursionRHS = fun (g : ℝ) (c : ℕ → ℕ → ℝ) (k j : ℕ) ↦
      -(g ^ 2) / 2 * ∑ k₁ ∈ Finset.Ico 1 k, ((2 - g ^ 2) * (k₁ : ℝ) - 2) *
        ∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k - k₁ + 1),
          (j₂ : ℝ) ^ 2 * c k₁ j₁ * c (k - k₁) j₂ *
            ((if j₁ + j₂ = j then 1 else 0) +
              (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0)) := by
  unfold renRecursionRHS; rfl

/-- Pointwise evaluation formula for `renRecursionRHS`. -/
@[simp, grind =] theorem renRecursionRHS_apply (g : ℝ) (c : ℕ → ℕ → ℝ) (k j : ℕ) :
    renRecursionRHS g c k j =
      -(g ^ 2) / 2 * ∑ k₁ ∈ Finset.Ico 1 k, ((2 - g ^ 2) * (k₁ : ℝ) - 2) *
        ∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k - k₁ + 1),
          (j₂ : ℝ) ^ 2 * c k₁ j₁ * c (k - k₁) j₂ *
            ((if j₁ + j₂ = j then 1 else 0) +
              (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0)) := by
  unfold renRecursionRHS; rfl

/-- Recursive Ansatz coefficients `c_{k,j}(g)` defined by strong recursion on `k`. -/
noncomputable def renAnsatzCoeff (g : ℝ) (k j : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | 1 => if j = 1 then (g ^ 2)⁻¹ else 0
  | k' + 2 =>
    if j ≤ k' + 2 then
      (-(g ^ 2) / 2 * ∑ k₁ ∈ Finset.Ico 1 (k' + 2),
        if _ : 1 ≤ k₁ ∧ k₁ < k' + 2 then
          ((2 - g ^ 2) * (k₁ : ℝ) - 2) *
            ∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k' + 2 - k₁ + 1),
              (j₂ : ℝ) ^ 2 * renAnsatzCoeff g k₁ j₁ * renAnsatzCoeff g (k' + 2 - k₁) j₂ *
                ((if j₁ + j₂ = j then 1 else 0) +
                  (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0))
        else 0) / renModeB g (k' + 2) j
    else 0
termination_by k
decreasing_by all_goals omega

/-- Base value `c_{0,j} = 0`. -/
@[simp, grind =] theorem renAnsatzCoeff_zero (g : ℝ) (j : ℕ) : renAnsatzCoeff g 0 j = 0 := by
  rw [renAnsatzCoeff]

/-- Initial condition `c_{1,1} = 1 / g^2`, `c_{1,j} = 0` for `j ≠ 1`. -/
@[simp, grind =] theorem renAnsatzCoeff_one (g : ℝ) (j : ℕ) :
    renAnsatzCoeff g 1 j = if j = 1 then (g ^ 2)⁻¹ else 0 := by rw [renAnsatzCoeff]

/-- Recursive formula for `renAnsatzCoeff` at order `k ≥ 2`. -/
theorem renAnsatzCoeff_of_two_le (g : ℝ) {k j : ℕ} (hk : 2 ≤ k) :
    renAnsatzCoeff g k j =
      if j ≤ k then renRecursionRHS g (renAnsatzCoeff g) k j / renModeB g k j else 0 := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨k', rfl⟩
  rw [renAnsatzCoeff, renRecursionRHS_apply]; congr 2; congr 1
  exact Finset.sum_congr rfl fun k₁ hk₁ ↦
    dite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_Ico.mp hk₁))

/-- The Ansatz closes: `c_{k,j} = 0` whenever `k < j`. -/
theorem renAnsatzCoeff_eq_zero_of_lt (g : ℝ) {k j : ℕ} (hkj : k < j) :
    renAnsatzCoeff g k j = 0 := by
  rcases lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    simp
  · rw [renAnsatzCoeff_one]; split_ifs <;> [omega; rfl]
  · rw [renAnsatzCoeff_of_two_le g (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Parity vanishing: `c_{k,j} = 0` whenever `k + j` is odd. -/
theorem renAnsatzCoeff_eq_zero_of_odd_add (g : ℝ) :
    ∀ k j : ℕ, ¬ Even (k + j) → renAnsatzCoeff g k j = 0 := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j hodd; rcases lt_trichotomy k 1 with hk0 | rfl | hk2
    · obtain rfl : k = 0 := by omega
      simp
    · rw [renAnsatzCoeff_one]; split_ifs with hj <;> [exact absurd (by decide) (hj ▸ hodd); rfl]
    · rw [renAnsatzCoeff_of_two_le g (by omega)]; split_ifs with hjk
      · rw [renRecursionRHS_apply, Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_, mul_zero, zero_div]
        have hk₁m := Finset.mem_Ico.mp hk₁
        rw [Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_, mul_zero]
        by_cases h1 : Even (k₁ + j₁)
        · by_cases h2 : Even (k - k₁ + j₂)
          · have he_sum : Even (k + (j₁ + j₂)) := by
              rw [show k + (j₁ + j₂) = (k₁ + j₁) + (k - k₁ + j₂) by omega]; exact h1.add h2
            have hne1 : j₁ + j₂ ≠ j := fun heq ↦ hodd (heq ▸ he_sum)
            have hne2 : Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) ≠ j := fun heq ↦ by
              have hd : j₁ + j₂ = Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) + 2 * min j₁ j₂ := by omega
              have he2 : Even (k + Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) + 2 * min j₁ j₂) := by
                simpa [hd, add_assoc] using he_sum
              exact hodd (heq ▸ (Nat.even_add.mp he2).mpr ⟨min j₁ j₂, by ring⟩)
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hne2)]; ring
          · rw [ih (k - k₁) (by omega) j₂ h2]; ring
        · rw [ih k₁ hk₁m.2 j₁ h1]; ring
      · rfl

/-- Odd-`k` resonance cancellation: for odd `k`, the recursion numerator at `j = 0` vanishes
identically for every `g : ℝ`, canceling the potential pole `B_{k,0} = 0`. -/
theorem renRecursionRHS_odd_zero (g : ℝ) {k : ℕ} (hk : Odd k) :
    renRecursionRHS g (renAnsatzCoeff g) k 0 = 0 := by
  have hodd : ¬ Even (k + 0) := by simpa using Nat.not_even_iff_odd.mpr hk
  rw [renRecursionRHS_apply, Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_, mul_zero]
  have hk₁m := Finset.mem_Ico.mp hk₁
  rw [Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_, mul_zero]
  by_cases hj : j₁ = j₂
  · subst hj; by_cases h1 : Even (k₁ + j₁)
    · have h2 : ¬ Even (k - k₁ + j₁) := fun h2 ↦ by
        have he2 : Even (k + 2 * j₁) := by
          rw [show k + 2 * j₁ = (k₁ + j₁) + (k - k₁ + j₁) by omega]; exact h1.add h2
        exact hodd (by simpa using (Nat.even_add.mp he2).mpr ⟨j₁, by ring⟩)
      rw [renAnsatzCoeff_eq_zero_of_odd_add g (k - k₁) j₁ h2]; ring
    · rw [renAnsatzCoeff_eq_zero_of_odd_add g k₁ j₁ h1]; ring
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring

/-- Under `IsEvenNonResonantCoupling g`, `renAnsatzCoeff g` solves `\eqref{eq:recursion}`. -/
theorem renAnsatzCoeff_solves_recursion {g : ℝ} (hg : IsEvenNonResonantCoupling g)
    {k j : ℕ} (hk : 2 ≤ k) (hj : j ≤ k) :
    renModeB g k j * renAnsatzCoeff g k j = renRecursionRHS g (renAnsatzCoeff g) k j := by
  rw [renAnsatzCoeff_of_two_le g hk, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hj))]
  by_cases hB : renModeB g k j = 0
  · obtain ⟨rfl, _⟩ := (renModeB_eq_zero_iff hg.1 hg.2.1 hk).mp hB
    have hodd : Odd k := Nat.not_even_iff_odd.mp fun he ↦
      renModeB_ne_zero_of_even_nonResonant hg hk he hB
    rw [hB, zero_mul, (renRecursionRHS_odd_zero g hodd).symm]
  · exact mul_div_cancel₀ _ hB

private lemma renAnsatzCoeff_unique_aux {g : ℝ} (hg : IsEvenNonResonantCoupling g)
    {c : ℕ → ℕ → ℝ} (hc10 : c 1 0 = 0) (hc11 : c 1 1 = (g ^ 2)⁻¹)
    (hzero : ∀ k j, 2 ≤ k → j ≤ k → renModeB g k j = 0 → c k j = renAnsatzCoeff g k j)
    (hc_rec : ∀ k j, 2 ≤ k → j ≤ k → renModeB g k j * c k j = renRecursionRHS g c k j)
    {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) : c k j = renAnsatzCoeff g k j := by
  induction k using Nat.strong_induction_on generalizing j with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [hc10, hc11]
    · by_cases hB : renModeB g k j = 0
      · exact hzero k j hk2 hj hB
      · have hrhs : renRecursionRHS g c k j = renRecursionRHS g (renAnsatzCoeff g) k j := by
          rw [renRecursionRHS_apply, renRecursionRHS_apply]; congr 1
          refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_; congr 1
          have hk₁m := Finset.mem_Ico.mp hk₁
          refine Finset.sum_congr rfl fun j₁ hj₁ ↦ Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
          rw [ih k₁ hk₁m.2 hk₁m.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)),
            ih (k - k₁) (by omega) (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂))]
        have heq := hc_rec k j hk2 hj
        rw [hrhs, ← renAnsatzCoeff_solves_recursion hg hk2 hj] at heq
        exact mul_left_cancel₀ hB heq

/-- Uniqueness of solutions to `\eqref{eq:recursion}` under `IsNonResonantCoupling g`. -/
theorem renAnsatzCoeff_unique_of_nonResonant {g : ℝ} (hg : IsNonResonantCoupling g)
    {c : ℕ → ℕ → ℝ} (hc10 : c 1 0 = 0) (hc11 : c 1 1 = (g ^ 2)⁻¹)
    (hc_rec : ∀ k j, 2 ≤ k → j ≤ k → renModeB g k j * c k j = renRecursionRHS g c k j)
    {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) : c k j = renAnsatzCoeff g k j :=
  renAnsatzCoeff_unique_aux hg.to_even hc10 hc11
    (fun _ _ hk2 _ hB ↦ absurd hB (renModeB_ne_zero_of_nonResonant hg hk2)) hc_rec hk hj

/-- Uniqueness of parity-respecting solutions under `IsEvenNonResonantCoupling g`. -/
theorem renAnsatzCoeff_unique_of_even_nonResonant {g : ℝ} (hg : IsEvenNonResonantCoupling g)
    {c : ℕ → ℕ → ℝ} (hc10 : c 1 0 = 0) (hc11 : c 1 1 = (g ^ 2)⁻¹)
    (hc_odd : ∀ k, 2 ≤ k → Odd k → c k 0 = 0)
    (hc_rec : ∀ k j, 2 ≤ k → j ≤ k → renModeB g k j * c k j = renRecursionRHS g c k j)
    {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) : c k j = renAnsatzCoeff g k j :=
  renAnsatzCoeff_unique_aux hg hc10 hc11 (fun k _ hk2 _ hB ↦ by
    obtain ⟨rfl, _⟩ := (renModeB_eq_zero_iff hg.1 hg.2.1 hk2).mp hB
    have hodd : Odd k := Nat.not_even_iff_odd.mp fun he ↦
      renModeB_ne_zero_of_even_nonResonant hg hk2 he hB
    rw [hc_odd k hk2 hodd, renAnsatzCoeff_eq_zero_of_odd_add g k 0
      (by simpa using Nat.not_even_iff_odd.mpr hodd)]) hc_rec hk hj

private lemma renRecursionRHS_two {g : ℝ} (hg : g ^ 2 ≠ 0) (j : ℕ) :
    renRecursionRHS g (renAnsatzCoeff g) 2 j =
      1 / 2 * ((if 2 = j then (1 : ℝ) else 0) + (if 0 = j then 1 else 0)) := by
  have hg0 : g ≠ 0 := fun h ↦ by simp [h] at hg
  rw [renRecursionRHS_apply, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
    zero_pow (by decide : 2 ≠ 0), zero_mul, renAnsatzCoeff_one, zero_ne_one, ↓reduceIte,
    mul_zero, Nat.cast_one, mul_one, add_zero]
  norm_num; field_simp [hg0]

/-- Explicit second-order coefficient `c_{2,0} = (4 * (1 - g^2))⁻¹`. -/
theorem renAnsatzCoeff_two_zero {g : ℝ} (hg : g ^ 2 ≠ 0) :
    renAnsatzCoeff g 2 0 = (4 * (1 - g ^ 2))⁻¹ := by
  rw [renAnsatzCoeff_of_two_le g (le_refl 2),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le 2) h),
    renRecursionRHS_two hg 0, renModeB_apply,
    show (2 - g ^ 2) * ((2 : ℕ) : ℝ) - 2 + ((0 : ℕ) : ℝ) ^ 2 * g ^ 2 = 2 * (1 - g ^ 2) by
      norm_num; ring]
  by_cases hg1 : 1 - g ^ 2 = 0
  · simp [hg1]
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add]; field_simp [hg1]; norm_num

/-- Explicit second-order coefficient `c_{2,1} = 0`. -/
theorem renAnsatzCoeff_two_one (g : ℝ) : renAnsatzCoeff g 2 1 = 0 :=
  renAnsatzCoeff_eq_zero_of_odd_add g 2 1 (by decide)

/-- Explicit second-order coefficient `c_{2,2} = (4 * (1 + g^2))⁻¹`. -/
theorem renAnsatzCoeff_two_two {g : ℝ} (hg : g ^ 2 ≠ 0) :
    renAnsatzCoeff g 2 2 = (4 * (1 + g ^ 2))⁻¹ := by
  have hg1 : 1 + g ^ 2 ≠ 0 := by positivity
  rw [renAnsatzCoeff_of_two_le g (le_refl 2), ite_eq_left_iff.mpr (fun h ↦ absurd (le_refl 2) h),
    renRecursionRHS_two hg 2, renModeB_apply,
    show (2 - g ^ 2) * ((2 : ℕ) : ℝ) - 2 + ((2 : ℕ) : ℝ) ^ 2 * g ^ 2 = 2 * (1 + g ^ 2) by
      norm_num; ring]
  simp only [↓reduceIte, OfNat.zero_ne_ofNat, add_zero]; field_simp [hg1]; norm_num

/-- Exact verification of `\eqref{eq:alpha2_ren}` at order `α^2`. -/
theorem alpha2_ren_identity {g : ℝ} (hg : g ^ 2 ≠ 0) (hg1 : 1 - g ^ 2 ≠ 0) (φ : ℝ) :
    renAnsatzCoeff g 2 0 * Real.cos (0 * g * φ) +
        renAnsatzCoeff g 2 1 * Real.cos (1 * g * φ) +
        renAnsatzCoeff g 2 2 * Real.cos (2 * g * φ) =
      (2 * (1 + g ^ 2))⁻¹ * (g ^ 2 / (1 - g ^ 2) + (Real.cos (g * φ)) ^ 2) := by
  have hg1' : 1 + g ^ 2 ≠ 0 := by positivity
  rw [renAnsatzCoeff_two_zero hg, renAnsatzCoeff_two_one, renAnsatzCoeff_two_two hg,
    show 2 * g * φ = 2 * (g * φ) by ring, Real.cos_two_mul]
  simp only [zero_mul, Real.cos_zero, mul_one, add_zero]; field_simp [hg1, hg1']; ring

/-! ### Section 2: Catalan Majorization and Weight Estimates -/

/-- Auxiliary constant `D(g) = max (1 / (2 - g^2)) (4 / (3 * g^2))` from Theorem 1. -/
noncomputable def convergenceBoundD (g : ℝ) : ℝ := max (1 / (2 - g ^ 2)) (4 / (3 * g ^ 2))

/-- Unfolding equality for `convergenceBoundD`. -/
theorem convergenceBoundD_def :
    convergenceBoundD = fun g ↦ max (1 / (2 - g ^ 2)) (4 / (3 * g ^ 2)) := by
  unfold convergenceBoundD; rfl

/-- Pointwise evaluation formula for `convergenceBoundD`. -/
@[simp, grind =] theorem convergenceBoundD_apply (g : ℝ) :
    convergenceBoundD g = max (1 / (2 - g ^ 2)) (4 / (3 * g ^ 2)) := by
  unfold convergenceBoundD; rfl

/-- Quadratic recurrence multiplier `κ(g) = g^2 * D(g) * (1 + g^2 * D(g))`. -/
noncomputable def convergenceKappa (g : ℝ) : ℝ :=
  g ^ 2 * convergenceBoundD g * (1 + g ^ 2 * convergenceBoundD g)

/-- Unfolding equality for `convergenceKappa`. -/
theorem convergenceKappa_def :
    convergenceKappa =
      fun g ↦ g ^ 2 * convergenceBoundD g * (1 + g ^ 2 * convergenceBoundD g) := by
  unfold convergenceKappa; rfl

/-- Pointwise evaluation formula for `convergenceKappa`. -/
@[simp, grind =] theorem convergenceKappa_apply (g : ℝ) :
    convergenceKappa g = g ^ 2 * convergenceBoundD g * (1 + g ^ 2 * convergenceBoundD g) := by
  unfold convergenceKappa; rfl

/-- Radius of convergence `(4 * D(g) * (1 + g^2 * D(g)))⁻¹` from Theorem 1. -/
noncomputable def convergenceRadius (g : ℝ) : ℝ :=
  (4 * convergenceBoundD g * (1 + g ^ 2 * convergenceBoundD g))⁻¹

/-- Unfolding equality for `convergenceRadius`. -/
theorem convergenceRadius_def :
    convergenceRadius =
      fun g ↦ (4 * convergenceBoundD g * (1 + g ^ 2 * convergenceBoundD g))⁻¹ := by
  unfold convergenceRadius; rfl

/-- Pointwise evaluation formula for `convergenceRadius`. -/
@[simp, grind =] theorem convergenceRadius_apply (g : ℝ) :
    convergenceRadius g = (4 * convergenceBoundD g * (1 + g ^ 2 * convergenceBoundD g))⁻¹ := by
  unfold convergenceRadius; rfl

/-- Catalan majorant `H_k = g^{-2k} * κ(g)^{k-1} * C_{k-1}` for `k ≥ 1` (`0` at `k = 0`). -/
noncomputable def catalanMajorant (g : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (g ^ 2)⁻¹ ^ k * convergenceKappa g ^ (k - 1) * (catalan (k - 1) : ℝ)

/-- Unfolding equality for `catalanMajorant`. -/
theorem catalanMajorant_def :
    catalanMajorant = fun g k ↦
      if k = 0 then 0
      else (g ^ 2)⁻¹ ^ k * convergenceKappa g ^ (k - 1) * (catalan (k - 1) : ℝ) := by
  unfold catalanMajorant; rfl

/-- Pointwise evaluation formula for `catalanMajorant`. -/
@[simp, grind =] theorem catalanMajorant_apply (g : ℝ) (k : ℕ) :
    catalanMajorant g k =
      if k = 0 then 0
      else (g ^ 2)⁻¹ ^ k * convergenceKappa g ^ (k - 1) * (catalan (k - 1) : ℝ) := by
  unfold catalanMajorant; rfl

/-- Weight sequence `h_1 = 1 / g^2`, `h_k = ∑_{j=0}^k |B_{k,j} c_{k,j}|` for `k ≥ 2`. -/
noncomputable def renModeWeight (g : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => 0
  | 1 => (g ^ 2)⁻¹
  | k' + 2 => ∑ j ∈ Finset.range (k' + 3), |renModeB g (k' + 2) j * renAnsatzCoeff g (k' + 2) j|

/-- Value `h_0 = 0`. -/
@[simp, grind =] theorem renModeWeight_zero (g : ℝ) :
    renModeWeight g 0 = 0 := by rw [renModeWeight]

/-- Value `h_1 = 1 / g^2`. -/
@[simp, grind =] theorem renModeWeight_one (g : ℝ) : renModeWeight g 1 = (g ^ 2)⁻¹ := by
  rw [renModeWeight]

/-- Formula for `renModeWeight` at `k ≥ 2`. -/
theorem renModeWeight_of_two_le (g : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    renModeWeight g k = ∑ j ∈ Finset.range (k + 1), |renModeB g k j * renAnsatzCoeff g k j| := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨k', rfl⟩; rw [renModeWeight]

/-- Non-negativity of `renModeWeight`. -/
theorem renModeWeight_nonneg (g : ℝ) (k : ℕ) : 0 ≤ renModeWeight g k := by
  rcases lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    simp
  · rw [renModeWeight_one]; positivity
  · rw [renModeWeight_of_two_le g (by omega)]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Lower bound `1 ≤ D(g)` for `0 < g^2 < 2`. -/
theorem one_le_convergenceBoundD {g : ℝ} (hg0 : 0 < g ^ 2) (hg2 : g ^ 2 < 2) :
    1 ≤ convergenceBoundD g := by
  rw [convergenceBoundD_apply]; rcases le_or_gt 1 (g ^ 2) with h1 | h1
  · exact le_trans (one_le_one_div (sub_pos.mpr hg2) (by linarith)) (le_max_left _ _)
  · exact le_trans ((le_div_iff₀ (by positivity)).mpr (by linarith)) (le_max_right _ _)

/-- Positivity of `convergenceRadius g` for `0 < g^2 < 2`. -/
theorem convergenceRadius_pos {g : ℝ} (hg0 : 0 < g ^ 2) (hg2 : g ^ 2 < 2) :
    0 < convergenceRadius g := by
  have hD := one_le_convergenceBoundD hg0 hg2; rw [convergenceRadius_apply]; positivity

/-- Uniform upper bound `convergenceRadius g < 1 / 8` for `0 < g^2 < 2`. -/
theorem convergenceRadius_lt_one_eighth {g : ℝ} (hg0 : 0 < g ^ 2) (hg2 : g ^ 2 < 2) :
    convergenceRadius g < 1 / 8 := by
  rw [convergenceRadius_apply, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num]
  refine inv_strictAnti₀ (by norm_num) ?_
  have hg_ne : g ≠ 0 := fun h ↦ by simp [h] at hg0
  have hD : 2 < convergenceBoundD g * (1 + g ^ 2 * convergenceBoundD g) := by
    rw [convergenceBoundD_apply]; rcases le_or_gt (g ^ 2) (4 / 3) with hle | hgt
    · have hD1 : 1 ≤ max (1 / (2 - g ^ 2)) (4 / (3 * g ^ 2)) :=
        le_trans (by rw [one_le_div (by positivity)]; linarith) (le_max_right _ _)
      have hD2 : 4 / 3 ≤ g ^ 2 * max (1 / (2 - g ^ 2)) (4 / (3 * g ^ 2)) :=
        (by field_simp [hg_ne] : g ^ 2 * (4 / (3 * g ^ 2)) = 4 / 3) ▸
          mul_le_mul_of_nonneg_left (le_max_right _ _) hg0.le
      nlinarith
    · have hD1 : 3 / 2 < max (1 / (2 - g ^ 2)) (4 / (3 * g ^ 2)) :=
        lt_of_lt_of_le (by rw [lt_div_iff₀ (sub_pos.mpr hg2)]; linarith) (le_max_left _ _)
      have hD2 : 2 < g ^ 2 * max (1 / (2 - g ^ 2)) (4 / (3 * g ^ 2)) := by nlinarith
      nlinarith
  linarith

/-- Uniform lower bound `1 ≤ B_{k,j}(g)` for `k ≥ 3 / (2 - g^2)`. -/
theorem renModeB_ge_one_of_large {g : ℝ} (_hg0 : 0 < g ^ 2) (hg2 : g ^ 2 < 2)
    {k : ℕ} (j : ℕ) (hk : 3 / (2 - g ^ 2) ≤ (k : ℝ)) : 1 ≤ renModeB g k j := by
  have hmul : 3 ≤ (2 - g ^ 2) * (k : ℝ) := (div_le_iff₀' (sub_pos.mpr hg2)).mp hk
  rw [renModeB_apply]; nlinarith [sq_nonneg (j : ℝ), sq_nonneg g]

/-- Fundamental mode ratio bound `j^2 / B_{k,j}(g) ≤ D(g)` for `k ≥ 2`, `1 ≤ j ≤ k`. -/
theorem sq_div_renModeB_le {g : ℝ} (hg0 : 0 < g ^ 2) (hg2 : g ^ 2 < 2)
    {k j : ℕ} (hk : 2 ≤ k) (hj1 : 1 ≤ j) (_hjk : j ≤ k) :
    (j : ℝ) ^ 2 / renModeB g k j ≤ convergenceBoundD g := by
  have hBpos := (renModeB_pos_of_pos_mode hg0 hg2 hk hj1).2; rw [convergenceBoundD_apply]
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · refine le_trans ?_ (le_max_left _ _)
    simpa using one_div_le_one_div_of_le (sub_pos.mpr hg2)
      (renModeB_pos_of_pos_mode hg0 hg2 hk (le_refl 1)).1
  · refine le_trans ?_ (le_max_right _ _)
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    have hB : 3 * (j : ℝ) ^ 2 * g ^ 2 ≤ 4 * renModeB g k j := by
      rw [renModeB_apply]
      nlinarith [sub_pos.mpr hg2, mul_nonneg (by nlinarith : (0 : ℝ) ≤ (j : ℝ) ^ 2 - 4) hg0.le]
    rw [div_le_div_iff₀ hBpos (by positivity)]; linarith

/-- Inequality `\eqref{eq:ineq1}`: `∑_{j=0}^k j^2 |c_{k,j}| ≤ D(g) * h_k` for all `k ≥ 1`. -/
theorem sum_sq_mul_abs_renAnsatzCoeff_le {g : ℝ} (hg0 : 0 < g ^ 2) (hg2 : g ^ 2 < 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ 2 * |renAnsatzCoeff g k j| ≤
      convergenceBoundD g * renModeWeight g k := by
  have hD := one_le_convergenceBoundD hg0 hg2
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      Nat.cast_one, one_pow, one_mul, renAnsatzCoeff_one, ↓reduceIte, renModeWeight_one,
      abs_of_pos (inv_pos.mpr hg0)]
    exact le_mul_of_one_le_left (inv_nonneg.mpr hg0.le) hD
  · rw [renModeWeight_of_two_le g (by omega), Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul]
      positivity
    · have hBpos := (renModeB_pos_of_pos_mode hg0 hg2 (by omega : 2 ≤ k) hj1).2
      rw [show (j : ℝ) ^ 2 * |renAnsatzCoeff g k j| =
          ((j : ℝ) ^ 2 / renModeB g k j) * |renModeB g k j * renAnsatzCoeff g k j| by
        rw [abs_mul, abs_of_pos hBpos]; field_simp [hBpos.ne']]
      exact mul_le_mul_of_nonneg_right (sq_div_renModeB_le hg0 hg2 (by omega) hj1 hjk)
        (abs_nonneg _)

/-- Triangle-inequality bound separating the `P^ren` eigenvalue into `B_{m,j}` and `j^2` parts. -/
theorem abs_prenEig_mul_le {u : ℝ} (hu0 : 0 < u ^ 2) (m j : ℕ) :
    |((2 - u ^ 2) * (m : ℝ) - 2) * renAnsatzCoeff u m j| ≤
      |renModeB u m j * renAnsatzCoeff u m j| +
        u ^ 2 * ((j : ℝ) ^ 2 * |renAnsatzCoeff u m j|) := by
  rw [show ((2 - u ^ 2) * (m : ℝ) - 2) * renAnsatzCoeff u m j =
      renModeB u m j * renAnsatzCoeff u m j - u ^ 2 * (j : ℝ) ^ 2 * renAnsatzCoeff u m j by
    rw [renModeB_apply]; ring]
  exact (abs_sub _ _).trans_eq (by
    rw [mul_assoc, abs_mul (u ^ 2), abs_of_pos hu0, abs_mul ((j : ℝ) ^ 2),
      abs_of_nonneg (sq_nonneg (j : ℝ))])

/-- Inequality `\eqref{eq:ineq2}`:
`∑_{j=0}^k |((2 - g^2) * k - 2) * c_{k,j}| ≤ (1 + g^2 * D(g)) * h_k` for all `k ≥ 1`. -/
theorem sum_prenEig_mul_abs_renAnsatzCoeff_le {g : ℝ} (hg0 : 0 < g ^ 2) (hg2 : g ^ 2 < 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1), |((2 - g ^ 2) * (k : ℝ) - 2) * renAnsatzCoeff g k j| ≤
      (1 + g ^ 2 * convergenceBoundD g) * renModeWeight g k := by
  have hD := one_le_convergenceBoundD hg0 hg2
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_one,
      mul_one, renAnsatzCoeff_one, zero_ne_one, ↓reduceIte, mul_zero, abs_zero, renModeWeight_one]
    rw [show 2 - g ^ 2 - 2 = -(g ^ 2) by ring, abs_mul, abs_neg, abs_of_pos hg0,
      abs_of_pos (inv_pos.mpr hg0), mul_inv_cancel₀ hg0.ne']
    nlinarith [mul_inv_cancel₀ hg0.ne', inv_nonneg.mpr hg0.le]
  · have hineq1 := sum_sq_mul_abs_renAnsatzCoeff_le hg0 hg2 hk
    have hsum :
        ∑ j ∈ Finset.range (k + 1), |((2 - g ^ 2) * (k : ℝ) - 2) * renAnsatzCoeff g k j| ≤
          renModeWeight g k +
            g ^ 2 * ∑ j ∈ Finset.range (k + 1), (j : ℝ) ^ 2 * |renAnsatzCoeff g k j| := by
      rw [renModeWeight_of_two_le g (by omega), Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ abs_prenEig_mul_le hg0 k j
    linarith [mul_le_mul_of_nonneg_left hineq1 hg0.le]

private lemma sum_kroneckerPair_le_two {k j₁ j₂ : ℕ} :
    ∑ j ∈ Finset.range (k + 1), kroneckerPair j₁ j₂ j ≤ 2 := by
  have hle : ∀ m : ℕ, ∑ j ∈ Finset.range (k + 1), (if m = j then (1 : ℝ) else 0) ≤ 1 :=
    fun m ↦ by rw [Finset.sum_ite_eq]; split_ifs <;> norm_num
  simp only [kroneckerPair, Finset.sum_add_distrib]
  linarith [hle (j₁ + j₂), hle (Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)))]

private lemma kroneckerPair_nonneg (j₁ j₂ j : ℕ) : 0 ≤ kroneckerPair j₁ j₂ j := by
  dsimp only [kroneckerPair]; split_ifs <;> norm_num

/-- Weighted quadratic recursion bound for `∑_{j=0}^k |B_{k,j}(u) c_{k,j}(u)|` at `k ≥ 2`. -/
theorem abs_sum_recursion_bound {u : ℝ} (hg : IsEvenNonResonantCoupling u)
    {w : ℕ → ℝ} {C1 C2 : ℝ} (hC2 : 0 ≤ C2) (hw_nn : ∀ m, 0 ≤ w m)
    (h1 : ∀ m, 1 ≤ m →
      ∑ j ∈ Finset.range (m + 1), (j : ℝ) ^ 2 * |renAnsatzCoeff u m j| ≤ C1 * w m)
    (h2 : ∀ m, 1 ≤ m → ∑ j ∈ Finset.range (m + 1),
      |((2 - u ^ 2) * (m : ℝ) - 2) * renAnsatzCoeff u m j| ≤ C2 * w m)
    {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.range (k + 1), |renModeB u k j * renAnsatzCoeff u k j| ≤
      (u ^ 2 * C1 * C2) * ∑ k₁ ∈ Finset.Ico 1 k, w k₁ * w (k - k₁) := by
  have hstep : ∀ j ∈ Finset.range (k + 1), |renModeB u k j * renAnsatzCoeff u k j| ≤
      u ^ 2 / 2 * ∑ k₁ ∈ Finset.Ico 1 k, ∑ j₁ ∈ Finset.range (k₁ + 1),
        ∑ j₂ ∈ Finset.range (k - k₁ + 1),
          |((2 - u ^ 2) * (k₁ : ℝ) - 2) * renAnsatzCoeff u k₁ j₁| *
            ((j₂ : ℝ) ^ 2 * |renAnsatzCoeff u (k - k₁) j₂|) *
            kroneckerPair j₁ j₂ j := fun j hj ↦ by
    rw [renAnsatzCoeff_solves_recursion hg hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
      renRecursionRHS_apply, abs_mul, abs_div, abs_neg, abs_of_pos hg.1,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply le_trans (Finset.abs_sum_le_sum_abs _ _); refine Finset.sum_le_sum fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _); refine Finset.sum_le_sum fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _); refine Finset.sum_le_sum fun j₂ _ ↦ ?_
    rw [show ((2 - u ^ 2) * (k₁ : ℝ) - 2) * ((j₂ : ℝ) ^ 2 * renAnsatzCoeff u k₁ j₁ *
          renAnsatzCoeff u (k - k₁) j₂ * ((if j₁ + j₂ = j then (1 : ℝ) else 0) +
            (if Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) = j then 1 else 0))) =
        (((2 - u ^ 2) * (k₁ : ℝ) - 2) * renAnsatzCoeff u k₁ j₁) *
          ((j₂ : ℝ) ^ 2 * renAnsatzCoeff u (k - k₁) j₂) * kroneckerPair j₁ j₂ j by
        dsimp only [kroneckerPair]; ring,
      abs_mul, abs_mul, abs_of_nonneg (kroneckerPair_nonneg j₁ j₂ j),
      abs_mul ((j₂ : ℝ) ^ 2) (renAnsatzCoeff u (k - k₁) j₂),
      abs_of_nonneg (sq_nonneg (j₂ : ℝ))]
  refine (Finset.sum_le_sum hstep).trans ?_; rw [← Finset.mul_sum, Finset.sum_comm]
  have hk_sum : ∑ k₁ ∈ Finset.Ico 1 k, ∑ j ∈ Finset.range (k + 1),
      ∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k - k₁ + 1),
        |((2 - u ^ 2) * (k₁ : ℝ) - 2) * renAnsatzCoeff u k₁ j₁| *
          ((j₂ : ℝ) ^ 2 * |renAnsatzCoeff u (k - k₁) j₂|) * kroneckerPair j₁ j₂ j ≤
      2 * C1 * C2 * ∑ k₁ ∈ Finset.Ico 1 k, w k₁ * w (k - k₁) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k₁ hk₁ ↦ ?_
    have hk₁m := Finset.mem_Ico.mp hk₁; rw [Finset.sum_comm]
    have hswap : ∀ j₁, ∑ j ∈ Finset.range (k + 1), ∑ j₂ ∈ Finset.range (k - k₁ + 1),
        |((2 - u ^ 2) * (k₁ : ℝ) - 2) * renAnsatzCoeff u k₁ j₁| *
          ((j₂ : ℝ) ^ 2 * |renAnsatzCoeff u (k - k₁) j₂|) * kroneckerPair j₁ j₂ j ≤
        2 * |((2 - u ^ 2) * (k₁ : ℝ) - 2) * renAnsatzCoeff u k₁ j₁| *
          ∑ j₂ ∈ Finset.range (k - k₁ + 1), (j₂ : ℝ) ^ 2 * |renAnsatzCoeff u (k - k₁) j₂| := by
      intro j₁; rw [Finset.sum_comm, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j₂ _ ↦ ?_; rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left sum_kroneckerPair_le_two
        (by positivity)).trans_eq (by ring)
    refine (Finset.sum_le_sum fun j₁ _ ↦ hswap j₁).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (h2 k₁ hk₁m.1) (by norm_num : (0 : ℝ) ≤ 2))
      (h1 (k - k₁) (by omega)) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (by norm_num) (mul_nonneg hC2 (hw_nn k₁)))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hk_sum (by positivity)).trans_eq (by ring)

/-- Quadratic recurrence inequality `h_k ≤ κ(g) * ∑_{k₁ + k₂ = k} h_{k₁} * h_{k₂}` for `k ≥ 2`. -/
theorem renModeWeight_le_kappa_sum {g : ℝ} (hg : IsEvenNonResonantCoupling g)
    {k : ℕ} (hk : 2 ≤ k) :
    renModeWeight g k ≤
      convergenceKappa g *
        ∑ k₁ ∈ Finset.Ico 1 k, renModeWeight g k₁ * renModeWeight g (k - k₁) := by
  rw [renModeWeight_of_two_le g hk, convergenceKappa_apply]
  exact (abs_sum_recursion_bound hg (by have := one_le_convergenceBoundD hg.1 hg.2.1; positivity)
    (renModeWeight_nonneg g) (fun _ hm ↦ sum_sq_mul_abs_renAnsatzCoeff_le hg.1 hg.2.1 hm)
    (fun _ hm ↦ sum_prenEig_mul_abs_renAnsatzCoeff_le hg.1 hg.2.1 hm) hk).trans_eq (by ring)

private lemma catalan_prod_sum (A κ : ℝ) (m : ℕ) :
    ∑ k₁ ∈ Finset.Ico 1 (m + 2),
      (A ^ k₁ * κ ^ (k₁ - 1) * (catalan (k₁ - 1) : ℝ)) *
        (A ^ (m + 2 - k₁) * κ ^ (m + 2 - k₁ - 1) * (catalan (m + 2 - k₁ - 1) : ℝ)) =
      A ^ (m + 2) * κ ^ m * (catalan (m + 1) : ℝ) := by
  have hsucc : (catalan (m + 1) : ℝ) = ∑ k₁ ∈ Finset.Ico 1 (m + 2),
      (catalan (k₁ - 1) : ℝ) * (catalan (m + 2 - k₁ - 1) : ℝ) := by
    have hnat : catalan (m + 1) = ∑ i ∈ Finset.range (m + 1), catalan i * catalan (m - i) := by
      rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i ↦ catalan i * catalan (m - i))]
    have hsh : ∑ k₁ ∈ Finset.Ico 1 (m + 2), catalan (k₁ - 1) * catalan (m + 2 - k₁ - 1) =
        ∑ i ∈ Finset.range (m + 1), catalan i * catalan (m - i) := by
      rw [Finset.sum_Ico_eq_sum_range, show m + 2 - 1 = m + 1 by omega]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show 1 + i - 1 = i by omega, show m + 2 - (1 + i) - 1 = m - i by omega]
    exact_mod_cast (hsh.trans hnat.symm).symm
  rw [hsucc, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  have hk₁m := Finset.mem_Ico.mp hk₁
  rw [show (A ^ k₁ * κ ^ (k₁ - 1) * (catalan (k₁ - 1) : ℝ)) *
        (A ^ (m + 2 - k₁) * κ ^ (m + 2 - k₁ - 1) * (catalan (m + 2 - k₁ - 1) : ℝ)) =
      (A ^ k₁ * A ^ (m + 2 - k₁)) * (κ ^ (k₁ - 1) * κ ^ (m + 2 - k₁ - 1)) *
        ((catalan (k₁ - 1) : ℝ) * (catalan (m + 2 - k₁ - 1) : ℝ)) by ring,
    ← pow_add, show k₁ + (m + 2 - k₁) = m + 2 by omega,
    ← pow_add, show k₁ - 1 + (m + 2 - k₁ - 1) = m by omega]

/-- Catalan majorization induction for nonnegative sequences satisfying a quadratic recurrence. -/
theorem catalan_induction_bound {w : ℕ → ℝ} {A κ : ℝ} (hA : 0 ≤ A) (hκ : 0 ≤ κ)
    (hw_nn : ∀ m, 0 ≤ w m) (hw1 : w 1 ≤ A)
    (hrec : ∀ m, 2 ≤ m → w m ≤ κ * ∑ k₁ ∈ Finset.Ico 1 m, w k₁ * w (m - k₁)) :
    ∀ k : ℕ, 1 ≤ k → w k ≤ A ^ k * κ ^ (k - 1) * (catalan (k - 1) : ℝ) := by
  intro k hk; induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simpa using hw1
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
      have hsum : κ * ∑ k₁ ∈ Finset.Ico 1 (m + 2),
          (A ^ k₁ * κ ^ (k₁ - 1) * (catalan (k₁ - 1) : ℝ)) *
            (A ^ (m + 2 - k₁) * κ ^ (m + 2 - k₁ - 1) * (catalan (m + 2 - k₁ - 1) : ℝ)) =
          A ^ (m + 2) * κ ^ (m + 2 - 1) * (catalan (m + 2 - 1) : ℝ) := by
        rw [catalan_prod_sum A κ m, show m + 2 - 1 = m + 1 by omega, pow_succ']; ring
      refine (hrec (m + 2) hk2).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k₁ hk₁ ↦
        ?_) hκ).trans_eq hsum)
      have hk₁m := Finset.mem_Ico.mp hk₁
      exact mul_le_mul (ih k₁ hk₁m.2 hk₁m.1) (ih (m + 2 - k₁) (by omega) (by omega))
        (hw_nn (m + 2 - k₁)) (by positivity)

/-- Catalan majorant satisfies `H_k = κ(g) * ∑_{k₁ + k₂ = k} H_{k₁} * H_{k₂}` for `k ≥ 2`. -/
theorem catalanMajorant_recurrence (g : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    catalanMajorant g k =
      convergenceKappa g *
        ∑ k₁ ∈ Finset.Ico 1 k, catalanMajorant g k₁ * catalanMajorant g (k - k₁) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsum : ∑ k₁ ∈ Finset.Ico 1 (m + 2), catalanMajorant g k₁ * catalanMajorant g (m + 2 - k₁) =
      (g ^ 2)⁻¹ ^ (m + 2) * convergenceKappa g ^ m * (catalan (m + 1) : ℝ) := by
    refine (Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_).trans
      (catalan_prod_sum (g ^ 2)⁻¹ (convergenceKappa g) m)
    have hk₁m := Finset.mem_Ico.mp hk₁
    rw [catalanMajorant_apply, ite_eq_right_iff.mpr (by omega),
      catalanMajorant_apply, ite_eq_right_iff.mpr (by omega)]
  rw [hsum, catalanMajorant_apply, ite_eq_right_iff.mpr (by omega),
    show m + 2 - 1 = m + 1 by omega, pow_succ']; ring

/-- Catalan majorization `h_k ≤ H_k` for all `k ≥ 1`. -/
theorem renModeWeight_le_catalanMajorant {g : ℝ} (hg : IsEvenNonResonantCoupling g)
    {k : ℕ} (hk : 1 ≤ k) : renModeWeight g k ≤ catalanMajorant g k := by
  have hD := one_le_convergenceBoundD hg.1 hg.2.1
  have hκ : 0 ≤ convergenceKappa g := by rw [convergenceKappa_apply]; have := hg.1; positivity
  refine (catalan_induction_bound (inv_nonneg.mpr hg.1.le) hκ (renModeWeight_nonneg g)
    (by simp [renModeWeight_one]) (fun m hm ↦ renModeWeight_le_kappa_sum hg hm) k hk).trans_eq ?_
  rw [catalanMajorant_apply, ite_eq_right_iff.mpr (by omega)]

/-- Upper bound `catalan n ≤ 4 ^ n` for all `n : ℕ`. -/
theorem catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  have h1 : catalan n ≤ Nat.centralBinom n := by
    rw [catalan_eq_centralBinom_div]; exact Nat.div_le_self _ _
  have h2 : Nat.centralBinom n ≤ 2 ^ (2 * n) := by
    rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.sum_range_choose (2 * n)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  simpa [show 2 ^ (2 * n) = (2 ^ 2) ^ n from pow_mul 2 2 n] using h1.trans h2

/-- Geometric growth bound `h_k ≤ (g^2)⁻¹ * (convergenceRadius g)⁻¹ ^ (k - 1)` for `k ≥ 1`. -/
theorem renModeWeight_le_pow {g : ℝ} (hg : IsEvenNonResonantCoupling g) {k : ℕ} (hk : 1 ≤ k) :
    renModeWeight g k ≤ (g ^ 2)⁻¹ * (convergenceRadius g)⁻¹ ^ (k - 1) := by
  refine (renModeWeight_le_catalanMajorant hg hk).trans ?_
  rw [catalanMajorant_apply, ite_eq_right_iff.mpr (by omega), convergenceKappa_apply,
    convergenceRadius_apply, inv_inv]
  have hD := one_le_convergenceBoundD hg.1 hg.2.1
  have hg_ne : g ≠ 0 := fun h ↦ by have h0 := hg.1; simp [h] at h0
  have hcat : (catalan (k - 1) : ℝ) ≤ 4 ^ (k - 1) := by exact_mod_cast catalan_le_four_pow (k - 1)
  have hfac : (g ^ 2)⁻¹ ^ k * (g ^ 2 * convergenceBoundD g * (1 + g ^ 2 * convergenceBoundD g)) ^
      (k - 1) =
      (g ^ 2)⁻¹ * (convergenceBoundD g * (1 + g ^ 2 * convergenceBoundD g)) ^ (k - 1) := by
    conv_lhs => arg 1; rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    rw [mul_assoc, ← mul_pow]; congr 1; field_simp [hg_ne]
  rw [hfac, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hg.1.le)
  exact (mul_le_mul_of_nonneg_left hcat (by have := hg.1; positivity)).trans_eq
    (by rw [← mul_pow]; congr 1; ring)

end Papers.arxiv_2610_12653
