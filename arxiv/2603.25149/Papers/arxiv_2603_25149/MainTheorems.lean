/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Liang, Jianfeng Huang, "Bifurcation
   of limit cycles in a class of piecewise smooth generalized Abel equations with two asymmetric
   zones", arXiv:2603.25149, https://arxiv.org/abs/2603.25149. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25149.LimitCycleBridge
public import Papers.arxiv_2603_25149.MelnikovSecondPi
public import Papers.arxiv_2603_25149.MelnikovSecondDict

import PaperLib.Analysis.Approximation.DiscreteWronskian
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems on the Reduced Period Annulus (`thm1-1` / Table 1)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
`Theorem \ref{thm1-1}` (Table 1) for `arXiv:2603.25149` on each connected component `C` of
`reducedAnnulus p`, paired with lifting to isolated periodic limit cycles of `(equa1)` inside
`namespace Papers.arxiv_2603_25149`.

## Main declarations

* First-order (`M₁`) sharp upper bounds and simple-zero / limit-cycle realizations:
  `thm1_1_M1_upper_split`, `thm1_1_M1_upper_pi`, `thm1_1_M1_upper_two_pi`,
  `thm1_1_M1_lower_split`, `thm1_1_M1_lower_pi`, `thm1_1_M1_lower_two_pi`.
* Second-order (`M₂`) upper bounds:
  `thm1_1_M2_upper_split`, `thm1_1_M2_upper_pi`, `thm1_1_M2_upper_two_pi`.
  (Second-order lower bounds and limit-cycle realizations live in `MainTheoremsM2Lower.lean`.)

## Source correspondence

* `LiangHuang-PiecewiseAbelEqu-ANS-accept.tex` (`arXiv:2603.25149`),
  lines 299–316 and 1590–1659 (`\label{thm1-1}`, Table 1).

## Formalization Notes

* In Table 1 (`thm1-1`), `M₂` at `θ₁ = 2π` is stated as `Z₂(m) = 2m - 1`, whereas on a single
  connected component of `Ihat` the sharp Chebyshev bound is `2m` (`thm1_1_M2_upper_two_pi`).
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2603_25149

/-! ### 1. Component Geometry, Multiplicity Upper Bounds, and Coefficient Helpers -/

section ComponentHelpers

/-- Dichotomy `C = (-∞, -2)` or `C = (0, +∞)` for any connected component of `reducedAnnulus p`. -/
theorem component_cases {p : ℤ} {C : Set ℝ} (hC : IsReducedComponent p C) :
    C = reducedNegComponent ∨ C = reducedPosComponent :=
  (isReducedComponent_iff.mp hC).2

/-- Every connected component of `reducedAnnulus p` is contained in `(-∞, -2) ∪ (0, +∞)`. -/
theorem component_subset_union {p : ℤ} {C : Set ℝ} (hC : IsReducedComponent p C) :
    C ⊆ reducedNegComponent ∪ reducedPosComponent := by
  rcases component_cases hC with rfl | rfl
  · exact subset_union_left
  · exact subset_union_right

/-- Any connected component `C` of `reducedAnnulus p` contains a nonempty open interval `(a, b)`. -/
theorem component_exists_Ioo {p : ℤ} {C : Set ℝ} (hC : IsReducedComponent p C) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ C := by
  rcases component_cases hC with rfl | rfl
  · exact ⟨-4, -3, by norm_num, fun x hx ↦ by
      rw [reducedNegComponent_def, mem_Iio]; linarith [hx.2]⟩
  · exact ⟨1, 2, by norm_num, fun x hx ↦ by
      rw [reducedPosComponent_def, mem_Ioi]; linarith [hx.1]⟩

/-- Any finite subset `Z ⊆ C` is contained in a nonempty open subinterval `(a, b) ⊆ C`. -/
theorem component_exists_Ioo_superset {p : ℤ} {C : Set ℝ} (hC : IsReducedComponent p C)
    (Z : Finset ℝ) (hZ : (↑Z : Set ℝ) ⊆ C) :
    ∃ a b : ℝ, a < b ∧ (↑Z : Set ℝ) ⊆ Ioo a b ∧ Ioo a b ⊆ C := by
  by_cases hne : Z.Nonempty
  · let zMin := Z.min' hne
    let zMax := Z.max' hne
    have hmin_mem : zMin ∈ C := hZ (Z.min'_mem hne)
    have hmax_mem : zMax ∈ C := hZ (Z.max'_mem hne)
    have hminmax : zMin ≤ zMax := Z.min'_le zMax (Z.max'_mem hne)
    rcases component_cases hC with rfl | rfl
    · rw [reducedNegComponent_def, mem_Iio] at hmax_mem
      refine ⟨zMin - 1, (zMax - 2) / 2, by linarith, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · exact ⟨by linarith [Z.min'_le x hx], by linarith [Z.le_max' x hx]⟩
      · rw [reducedNegComponent_def, mem_Iio]; linarith [hy.2]
    · rw [reducedPosComponent_def, mem_Ioi] at hmin_mem
      refine ⟨zMin / 2, zMax + 1, by linarith, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · exact ⟨by linarith [Z.min'_le x hx], by linarith [Z.le_max' x hx]⟩
      · rw [reducedPosComponent_def, mem_Ioi]; linarith [hy.1]
  · obtain ⟨a, b, hab, hsub⟩ := component_exists_Ioo hC
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨a, b, hab, by simp, hsub⟩

/-- Linear independence on a connected component `C` from nonvanishing leading Wronskians. -/
theorem linearIndependent_on_component_int {p : ℤ} {N : ℕ} {C : Set ℝ}
    (hC : IsReducedComponent p C) {u : Fin N → ℝ → ℝ}
    (hu : Real.HasNonvanishingWronskiansOn u C) {c : Fin N → ℝ}
    (hsum : ∀ ρ ∈ C, ∑ i, c i * u i ρ = 0) : ∀ i, c i = 0 := by
  obtain ⟨a, b, hab, hsub⟩ := component_exists_Ioo hC
  have hli := (hu.mono hsub).linearIndependent_on_Ioo hab
  rw [Fintype.linearIndependent_iff] at hli
  exact hli c (funext fun x ↦ by simpa [smul_eq_mul] using hsum x.1 (hsub x.2))

/-- Zero-multiplicity upper bound on `C` for any nontrivial function agreeing with a Wronskian-span
sum on `C`. -/
theorem upper_bound_of_span_on_component {p : ℤ} {N : ℕ} {C : Set ℝ}
    (hC : IsReducedComponent p C) {u : Fin N → ℝ → ℝ}
    (hu : Real.HasNonvanishingWronskiansOn u C) (c : Fin N → ℝ) {f : ℝ → ℝ}
    (hfeq : ∀ ρ ∈ C, f ρ = ∑ i : Fin N, c i * u i ρ) (hne : ∃ ρ₀ ∈ C, f ρ₀ ≠ 0)
    (Z : Finset ℝ) (hZ : (↑Z : Set ℝ) ⊆ C) (mult : ℝ → ℕ)
    (hmult : ∀ x ∈ Z, ∀ j < mult x, iteratedDeriv j f x = 0) :
    ∑ x ∈ Z, mult x ≤ N - 1 := by
  have hc0 : c ≠ 0 := by
    intro h0
    obtain ⟨ρ₀, hρ₀, hne0⟩ := hne
    apply hne0
    rw [hfeq ρ₀ hρ₀, h0]
    simp
  obtain ⟨a, b, -, hZ_oo, hab_sub⟩ := component_exists_Ioo_superset hC Z hZ
  refine (hu.mono hab_sub).sum_zero_multiplicity_le hc0 hZ_oo mult fun x hx j hj ↦ ?_
  have hxC : x ∈ C := hZ hx
  have hev : (fun t ↦ ∑ i : Fin N, c i * u i t) =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem (hC.isOpen.mem_nhds hxC) fun t ht ↦ (hfeq t ht).symm
  rw [hev.iteratedDeriv_eq j]
  exact hmult x hx j hj

/-- Transfer simple zeros from a finite Chebyshev sum on `C` to an equal function `f` on `C`. -/
theorem zeros_transfer_on_component {p : ℤ} {N : ℕ} {C : Set ℝ}
    (hC : IsReducedComponent p C) {u : Fin N → ℝ → ℝ} (c : Fin N → ℝ) {f : ℝ → ℝ}
    (hfeq : ∀ ρ ∈ C, f ρ = ∑ i : Fin N, c i * u i ρ)
    {k : ℕ} {z : Fin k → ℝ} (hz_mem : ∀ i, z i ∈ C)
    (hz0 : ∀ i, ∑ j, c j * u j (z i) = 0)
    (hzd : ∀ i, deriv (fun t ↦ ∑ j, c j * u j t) (z i) ≠ 0) :
    (∀ i, f (z i) = 0) ∧ (∀ i, deriv f (z i) ≠ 0) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hfeq (z i) (hz_mem i), hz0 i]
  · have hev : f =ᶠ[𝓝 (z i)] fun t ↦ ∑ j, c j * u j t :=
      Filter.eventually_of_mem (hC.isOpen.mem_nhds (hz_mem i)) fun t ht ↦ hfeq t ht
    rw [hev.deriv_eq]
    exact hzd i

/-- `TwoZoneTrigCoeffs.withZeroA0` preserves `ZonesAgree`. -/
theorem twoZoneTrigCoeffs_zonesAgree_withZeroA0 {m : ℕ} {c : TwoZoneTrigCoeffs}
    (hc : c.ZonesAgree m) : c.withZeroA0.ZonesAgree m := by
  rw [TwoZoneTrigCoeffs.zonesAgree_iff] at hc ⊢
  intro k hk
  simp only [TwoZoneTrigCoeffs.withZeroA0_aP, TwoZoneTrigCoeffs.withZeroA0_aM,
    TwoZoneTrigCoeffs.withZeroA0_bP, TwoZoneTrigCoeffs.withZeroA0_bM]
  split_ifs
  · exact ⟨rfl, (hc k hk).2⟩
  · exact hc k hk

/-- Folded switching angle `ϑ ∈ (0, π)` associated to `θ₁ ∈ (0, π) ∪ (π, 2π)`. -/
def foldedSplitAngle (θ₁ : ℝ) : ℝ :=
  if θ₁ < π then θ₁ else 2 * π - θ₁

theorem foldedSplitAngle_def (θ₁ : ℝ) :
    foldedSplitAngle θ₁ = if θ₁ < π then θ₁ else 2 * π - θ₁ := by rfl

@[simp] theorem foldedSplitAngle_of_lt {θ₁ : ℝ} (h : θ₁ < π) :
    foldedSplitAngle θ₁ = θ₁ := by
  rw [foldedSplitAngle_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

@[simp] theorem foldedSplitAngle_of_not_lt {θ₁ : ℝ} (h : ¬ θ₁ < π) :
    foldedSplitAngle θ₁ = 2 * π - θ₁ := by
  rw [foldedSplitAngle_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]

/-- Any `θ₁ ∈ (0, π) ∪ (π, 2π)` yields `0 < foldedSplitAngle θ₁ < π`. -/
theorem foldedSplitAngle_pos_lt_pi {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π)) :
    0 < foldedSplitAngle θ₁ ∧ foldedSplitAngle θ₁ < π := by
  rcases hθ₁ with h | h
  · rw [foldedSplitAngle_of_lt h.2]; exact h
  · rw [foldedSplitAngle_of_not_lt (not_lt.mpr h.1.le)]
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Any `θ₁ ∈ (0, π) ∪ (π, 2π)` satisfies `θ₁ ∈ Ioc 0 (2 * π)`. -/
theorem splitAngle_mem_Ioc {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π)) :
    θ₁ ∈ Ioc 0 (2 * π) := by
  rcases hθ₁ with h | h <;> exact ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩

end ComponentHelpers

/-! ### 2. First-Order Melnikov Bounds and Realizations (`thm1-1`, Table 1 Row `Z₁`) -/

section Theorem11FirstOrder

/-- First-order Melnikov upper bound for `θ₁ ∈ (0, π) ∪ (π, 2π)`: on any connected component
`C` of `reducedAnnulus p`, a nontrivial `abelM1` has at most `3 * m + 2` zeros counting
multiplicity. -/
theorem thm1_1_M1_upper_split {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π)) (m : ℕ)
    (P₁ Qtilde₁ : TwoZoneTrigCoeffs)
    (hne : ∃ ρ₀ ∈ C, abelM1 θ₁ m P₁ Qtilde₁ (alpha p q) ρ₀ ≠ 0)
    (Z : Finset ℝ) (hZ : (↑Z : Set ℝ) ⊆ C) (mult : ℝ → ℕ)
    (hmult : ∀ x ∈ Z, ∀ j < mult x,
      iteratedDeriv j (abelM1 θ₁ m P₁ Qtilde₁ (alpha p q)) x = 0) :
    ∑ x ∈ Z, mult x ≤ 3 * m + 2 := by
  let ϑ : ℝ := foldedSplitAngle θ₁
  obtain ⟨hϑ0, hϑπ⟩ := foldedSplitAngle_pos_lt_pi hθ₁
  let cb : ℕ → ℝ := fun k ↦ Qtilde₁.bP k + Qtilde₁.bM k
  let cs : ℕ → ℝ := fun k ↦ Qtilde₁.aP k - Qtilde₁.aM k
  let cb2 : ℕ → ℝ := fun k ↦ if θ₁ < π then 2 * Qtilde₁.bM k else 2 * Qtilde₁.bP k
  let coeff : Fin (3 * m + 3) → ℝ := fun i ↦
    if i.1 = 0 then zoneMeanDrift θ₁ m P₁
    else if i.1 ≤ m + 1 then cb (i.1 - 1)
    else if i.1 ≤ 2 * m + 1 then cs (2 * m + 2 - i.1)
    else cb2 (i.1 - (2 * m + 2))
  have hfeq : ∀ ρ ∈ C, abelM1 θ₁ m P₁ Qtilde₁ (alpha p q) ρ =
      ∑ i : Fin (3 * m + 3),
        coeff i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1) (prop35TupleI ϑ m (alpha p q)) i ρ := by
    intro ρ hρ
    have hρu := component_subset_union hC hρ
    have hsp := sum_cons_prop35TupleI ϑ m (alpha p q) ρ (zoneMeanDrift θ₁ m P₁) cb cs cb2
    have hsum2 : (∑ k ∈ Finset.range (m + 1), cb2 k * integCos k ϑ π ρ (alpha p q)) =
        2 * ∑ k ∈ Finset.range (m + 1),
          (if θ₁ < π then Qtilde₁.bM k else Qtilde₁.bP k) * integCos k ϑ π ρ (alpha p q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [cb2]
      split_ifs <;> ring
    rw [hsp, hsum2]
    rcases hθ₁ with hlt | hgt
    · have hϑ : ϑ = θ₁ := foldedSplitAngle_of_lt hlt.2
      rw [hϑ, prop1_case1 θ₁ m P₁ Qtilde₁ (alpha p q) hρu]
      simp [cb, cs, hlt.2]
    · have hnlt : ¬ θ₁ < π := not_lt.mpr hgt.1.le
      have hϑ : ϑ = 2 * π - θ₁ := foldedSplitAngle_of_not_lt hnlt
      rw [hϑ, prop1_case2 θ₁ m P₁ Qtilde₁ (alpha p q) hρu]
      simp [cb, cs, hnlt]
  have hnw := prop3_5_i_cons_one hϑ0 hϑπ m hval.alpha_ne_nat (component_cases hC)
  have hbd := upper_bound_of_span_on_component hC hnw coeff hfeq hne Z hZ mult hmult
  omega

/-- First-order Melnikov upper bound for `θ₁ = π`: at most `2 * m + 1` zeros on `C` counting
multiplicity. -/
theorem thm1_1_M1_upper_pi {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs)
    (hne : ∃ ρ₀ ∈ C, abelM1 π m P₁ Qtilde₁ (alpha p q) ρ₀ ≠ 0)
    (Z : Finset ℝ) (hZ : (↑Z : Set ℝ) ⊆ C) (mult : ℝ → ℕ)
    (hmult : ∀ x ∈ Z, ∀ j < mult x,
      iteratedDeriv j (abelM1 π m P₁ Qtilde₁ (alpha p q)) x = 0) :
    ∑ x ∈ Z, mult x ≤ 2 * m + 1 := by
  let cb : ℕ → ℝ := fun k ↦ Qtilde₁.bP k + Qtilde₁.bM k
  let cs : ℕ → ℝ := fun k ↦ Qtilde₁.aP k - Qtilde₁.aM k
  let coeff : Fin (2 * m + 2) → ℝ := fun i ↦
    if i.1 = 0 then zoneMeanDrift π m P₁
    else if i.1 ≤ m + 1 then cb (i.1 - 1)
    else cs (2 * m + 2 - i.1)
  have hfeq : ∀ ρ ∈ C, abelM1 π m P₁ Qtilde₁ (alpha p q) ρ =
      ∑ i : Fin (2 * m + 2),
        coeff i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1) (prop35TuplePi m (alpha p q)) i ρ := by
    intro ρ hρ
    rw [sum_cons_prop35TuplePi m (alpha p q) ρ (zoneMeanDrift π m P₁) cb cs,
      prop1_case3_pi m P₁ Qtilde₁ (alpha p q) (component_subset_union hC hρ)]
  have hnw := prop3_5_i_pi_cons_one m hval.alpha_ne_nat (component_cases hC)
  have hbd := upper_bound_of_span_on_component hC hnw coeff hfeq hne Z hZ mult hmult
  omega

/-- First-order Melnikov upper bound for `θ₁ = 2π`: at most `m + 1` zeros on `C` counting
multiplicity. -/
theorem thm1_1_M1_upper_two_pi {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) (m : ℕ) (P₁ Qtilde₁ : TwoZoneTrigCoeffs)
    (hne : ∃ ρ₀ ∈ C, abelM1 (2 * π) m P₁ Qtilde₁ (alpha p q) ρ₀ ≠ 0)
    (Z : Finset ℝ) (hZ : (↑Z : Set ℝ) ⊆ C) (mult : ℝ → ℕ)
    (hmult : ∀ x ∈ Z, ∀ j < mult x,
      iteratedDeriv j (abelM1 (2 * π) m P₁ Qtilde₁ (alpha p q)) x = 0) :
    ∑ x ∈ Z, mult x ≤ m + 1 := by
  let coeff : Fin (m + 2) → ℝ := fun i ↦
    if i.1 = 0 then zoneMeanDrift (2 * π) m P₁ else 2 * Qtilde₁.bP (i.1 - 1)
  have hfeq : ∀ ρ ∈ C, abelM1 (2 * π) m P₁ Qtilde₁ (alpha p q) ρ =
      ∑ i : Fin (m + 2),
        coeff i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1) (prop35TupleCos m (alpha p q)) i ρ := by
    intro ρ hρ
    rw [sum_cons_prop35TupleCos m (alpha p q) ρ (zoneMeanDrift (2 * π) m P₁)
        (fun k ↦ 2 * Qtilde₁.bP k),
      prop1_case3_two_pi m P₁ Qtilde₁ (alpha p q) (component_subset_union hC hρ),
      Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hnw := prop3_5_i_cos_cons_one m hval.alpha_ne_nat (component_cases hC)
  have hbd := upper_bound_of_span_on_component hC hnw coeff hfeq hne Z hZ mult hmult
  omega

/-- First-order sharp lower bound and `(equa1)` limit-cycle realization for
`θ₁ ∈ (0, π) ∪ (π, 2π)`: realizes `3 * m + 2` simple zeros on `C` and `3 * m + 2` pairwise distinct
continuous branches of isolated limit cycles of `(equa1)`. -/
theorem thm1_1_M1_lower_split {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π)) (m : ℕ) :
    ∃ (σ : ℝ) (P₁ Q₁ : TwoZoneTrigCoeffs) (z : Fin (3 * m + 2) → ℝ),
      (σ = 1 ∨ σ = -1) ∧ reducedComponentOfBranch p σ = C ∧
      StrictMono z ∧ (∀ i, z i ∈ C) ∧
      (∀ i, abelM1 θ₁ m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) (z i) = 0) ∧
      (∀ i, deriv (abelM1 θ₁ m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q)) (z i) ≠ 0) ∧
      ∀ P₂ Q₂ : TwoZoneTrigCoeffs,
        ∃ (δ : ℝ) (x₀ : Fin (3 * m + 2) → ℝ → ℝ), 0 < δ ∧
          (∀ i, x₀ i 0 = reducedToAbel p σ (z i) ∧ x₀ i 0 ∈ abelAnnulus p ∧
            0 < σ * x₀ i 0 ∧ ContinuousAt (x₀ i) 0) ∧
          ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
            Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
            ∀ i, x₀ i ε ∈ abelAnnulus p ∧ 0 < σ * x₀ i ε ∧
              ODE.IsPiecewiseIsolatedLimitCycle θ₁ (2 * π)
                (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
                (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
              ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit θ₁ (2 * π)
                (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
                (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧
                x 0 = x₀ i ε ∧ ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨σ, hσ, hCσ⟩ := exists_sigma_of_isReducedComponent hp1 hC
  let ϑ : ℝ := foldedSplitAngle θ₁
  obtain ⟨hϑ0, hϑπ⟩ := foldedSplitAngle_pos_lt_pi hθ₁
  obtain ⟨a, b, hab, hsub⟩ := component_exists_Ioo hC
  have hnw := (prop3_5_i_cons_one hϑ0 hϑπ m hval.alpha_ne_nat (component_cases hC)).mono hsub
  obtain ⟨c0, δ0, hδ0, hball⟩ := Real.exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn
    (n := 3 * m + 3) (by omega) hab hnw
  obtain ⟨-, z, hz_mono, hz_oo, hz0, hzd, -⟩ := hball c0 (Metric.mem_ball_self hδ0)
  obtain ⟨P₁, Qtilde₁, hM1_eq⟩ := prop1_surjective_split hθ₁ m c0
  let Q₁ : TwoZoneTrigCoeffs := Qtilde₁.scale (branchScale p q σ)⁻¹
  have hQ1_eq : Q₁.scale (branchScale p q σ) = Qtilde₁ :=
    TwoZoneTrigCoeffs.scale_scale_inv (branchScale_ne_zero hp1 hσ) Qtilde₁
  have hz_C : ∀ i, z i ∈ C := fun i ↦ hsub (hz_oo i)
  have hfeq : ∀ ρ ∈ C, abelM1 θ₁ m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) ρ =
      ∑ i : Fin (3 * m + 3),
        c0 i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1) (prop35TupleI ϑ m (alpha p q)) i ρ := by
    intro ρ hρ
    rw [hQ1_eq]
    exact hM1_eq (alpha p q) ρ (component_subset_union hC hρ)
  obtain ⟨hM1_z, hM1_d⟩ := zeros_transfer_on_component hC c0 hfeq hz_C hz0 hzd
  refine ⟨σ, P₁, Q₁, z, hσ, hCσ, hz_mono, hz_C, hM1_z, hM1_d, fun P₂ Q₂ ↦ ?_⟩
  exact abel_limit_cycles_of_simple_M1_zeros hp1 hσ (splitAngle_mem_Ioc hθ₁) m P₁ P₂ Q₁ Q₂
    hz_mono.injective (fun i ↦ hCσ.symm ▸ hz_C i) hM1_z hM1_d

/-- First-order sharp lower bound and `(equa1)` limit-cycle realization for `θ₁ = π`: realizes
`2 * m + 1` simple zeros on `C` and `2 * m + 1` isolated limit cycles of `(equa1)`. -/
theorem thm1_1_M1_lower_pi {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) (m : ℕ) :
    ∃ (σ : ℝ) (P₁ Q₁ : TwoZoneTrigCoeffs) (z : Fin (2 * m + 1) → ℝ),
      (σ = 1 ∨ σ = -1) ∧ reducedComponentOfBranch p σ = C ∧
      StrictMono z ∧ (∀ i, z i ∈ C) ∧
      (∀ i, abelM1 π m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) (z i) = 0) ∧
      (∀ i, deriv (abelM1 π m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q)) (z i) ≠ 0) ∧
      ∀ P₂ Q₂ : TwoZoneTrigCoeffs,
        ∃ (δ : ℝ) (x₀ : Fin (2 * m + 1) → ℝ → ℝ), 0 < δ ∧
          (∀ i, x₀ i 0 = reducedToAbel p σ (z i) ∧ x₀ i 0 ∈ abelAnnulus p ∧
            0 < σ * x₀ i 0 ∧ ContinuousAt (x₀ i) 0) ∧
          ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
            Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
            ∀ i, x₀ i ε ∈ abelAnnulus p ∧ 0 < σ * x₀ i ε ∧
              ODE.IsPiecewiseIsolatedLimitCycle π (2 * π)
                (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
                (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
              ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit π (2 * π)
                (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
                (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧
                x 0 = x₀ i ε ∧ ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨σ, hσ, hCσ⟩ := exists_sigma_of_isReducedComponent hp1 hC
  obtain ⟨a, b, hab, hsub⟩ := component_exists_Ioo hC
  have hnw := (prop3_5_i_pi_cons_one m hval.alpha_ne_nat (component_cases hC)).mono hsub
  obtain ⟨c0, δ0, hδ0, hball⟩ := Real.exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn
    (n := 2 * m + 2) (by omega) hab hnw
  obtain ⟨-, z, hz_mono, hz_oo, hz0, hzd, -⟩ := hball c0 (Metric.mem_ball_self hδ0)
  obtain ⟨P₁, Qtilde₁, hM1_eq⟩ := prop1_surjective_pi m c0
  let Q₁ : TwoZoneTrigCoeffs := Qtilde₁.scale (branchScale p q σ)⁻¹
  have hQ1_eq : Q₁.scale (branchScale p q σ) = Qtilde₁ :=
    TwoZoneTrigCoeffs.scale_scale_inv (branchScale_ne_zero hp1 hσ) Qtilde₁
  have hz_C : ∀ i, z i ∈ C := fun i ↦ hsub (hz_oo i)
  have hfeq : ∀ ρ ∈ C, abelM1 π m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) ρ =
      ∑ i : Fin (2 * m + 2),
        c0 i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1) (prop35TuplePi m (alpha p q)) i ρ := by
    intro ρ hρ
    rw [hQ1_eq]
    exact hM1_eq (alpha p q) ρ (component_subset_union hC hρ)
  obtain ⟨hM1_z, hM1_d⟩ := zeros_transfer_on_component hC c0 hfeq hz_C hz0 hzd
  refine ⟨σ, P₁, Q₁, z, hσ, hCσ, hz_mono, hz_C, hM1_z, hM1_d, fun P₂ Q₂ ↦ ?_⟩
  exact abel_limit_cycles_of_simple_M1_zeros hp1 hσ ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ m
    P₁ P₂ Q₁ Q₂ hz_mono.injective (fun i ↦ hCσ.symm ▸ hz_C i) hM1_z hM1_d

/-- First-order sharp lower bound and `(equa1)` limit-cycle realization for `θ₁ = 2π` with smooth
matching `P₁.ZonesAgree m` and `Q₁.ZonesAgree m`: realizes `m + 1` simple zeros on `C` and `m + 1`
isolated limit cycles of `(equa1)`. -/
theorem thm1_1_M1_lower_two_pi {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) (m : ℕ) :
    ∃ (σ : ℝ) (P₁ Q₁ : TwoZoneTrigCoeffs) (z : Fin (m + 1) → ℝ),
      (σ = 1 ∨ σ = -1) ∧ reducedComponentOfBranch p σ = C ∧
      P₁.ZonesAgree m ∧ Q₁.ZonesAgree m ∧
      StrictMono z ∧ (∀ i, z i ∈ C) ∧
      (∀ i, abelM1 (2 * π) m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) (z i) = 0) ∧
      (∀ i, deriv (abelM1 (2 * π) m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q)) (z i) ≠ 0) ∧
      ∀ P₂ Q₂ : TwoZoneTrigCoeffs,
        ∃ (δ : ℝ) (x₀ : Fin (m + 1) → ℝ → ℝ), 0 < δ ∧
          (∀ i, x₀ i 0 = reducedToAbel p σ (z i) ∧ x₀ i 0 ∈ abelAnnulus p ∧
            0 < σ * x₀ i 0 ∧ ContinuousAt (x₀ i) 0) ∧
          ∀ ε ∈ Ioo (-δ) δ, ε ≠ 0 →
            Pairwise (fun i j ↦ x₀ i ε ≠ x₀ j ε) ∧
            ∀ i, x₀ i ε ∈ abelAnnulus p ∧ 0 < σ * x₀ i ε ∧
              ODE.IsPiecewiseIsolatedLimitCycle (2 * π) (2 * π)
                (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
                (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) (x₀ i ε) ∧
              ∃ x : ℝ → ℝ, ODE.IsPiecewisePeriodicClosedOrbit (2 * π) (2 * π)
                (abelZonePlus m p q P₁ P₂ Q₁ Q₂ ε)
                (abelZoneMinus m p q P₁ P₂ Q₁ Q₂ ε) x ∧
                x 0 = x₀ i ε ∧ ∀ θ ∈ Icc 0 (2 * π), 0 < σ * x θ := by
  have hp1 : p ≠ 1 := (validExponents_iff.mp hval).2.1
  obtain ⟨σ, hσ, hCσ⟩ := exists_sigma_of_isReducedComponent hp1 hC
  obtain ⟨a, b, hab, hsub⟩ := component_exists_Ioo hC
  have hnw := (prop3_5_i_cos_cons_one m hval.alpha_ne_nat (component_cases hC)).mono hsub
  obtain ⟨c0, δ0, hδ0, hball⟩ := Real.exists_simple_zeros_ball_of_hasNonvanishingWronskiansOn
    (n := m + 2) (by omega) hab hnw
  obtain ⟨-, z, hz_mono, hz_oo, hz0, hzd, -⟩ := hball c0 (Metric.mem_ball_self hδ0)
  obtain ⟨P₁, Qtilde₁, hP1_ag, hQtilde_ag, hM1_eq⟩ := prop1_surjective_two_pi m c0
  let Q₁ : TwoZoneTrigCoeffs := Qtilde₁.scale (branchScale p q σ)⁻¹
  have hQ1_ag : Q₁.ZonesAgree m := hQtilde_ag.scale (branchScale p q σ)⁻¹
  have hQ1_eq : Q₁.scale (branchScale p q σ) = Qtilde₁ :=
    TwoZoneTrigCoeffs.scale_scale_inv (branchScale_ne_zero hp1 hσ) Qtilde₁
  have hz_C : ∀ i, z i ∈ C := fun i ↦ hsub (hz_oo i)
  have hfeq : ∀ ρ ∈ C, abelM1 (2 * π) m P₁ (Q₁.scale (branchScale p q σ)) (alpha p q) ρ =
      ∑ i : Fin (m + 2),
        c0 i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1) (prop35TupleCos m (alpha p q)) i ρ := by
    intro ρ hρ
    rw [hQ1_eq]
    exact hM1_eq (alpha p q) ρ (component_subset_union hC hρ)
  obtain ⟨hM1_z, hM1_d⟩ := zeros_transfer_on_component hC c0 hfeq hz_C hz0 hzd
  refine ⟨σ, P₁, Q₁, z, hσ, hCσ, hP1_ag, hQ1_ag, hz_mono, hz_C, hM1_z, hM1_d, fun P₂ Q₂ ↦ ?_⟩
  exact abel_limit_cycles_of_simple_M1_zeros hp1 hσ ⟨by positivity, le_rfl⟩ m P₁ P₂ Q₁ Q₂
    hz_mono.injective (fun i ↦ hCσ.symm ▸ hz_C i) hM1_z hM1_d

end Theorem11FirstOrder

/-! ### 3. Second-Order Melnikov Bounds and Realizations (`thm1-1`, Table 1 Row `Z₂`) -/

section Theorem11SecondOrder

/-- Second-order Melnikov upper bound for `θ₁ ∈ (0, π) ∪ (π, 2π)`: when `1 ≤ m`, `M₁ ≡ 0` on
`C`, and `M₂` is nontrivial on `C`, `M₂` has at most `9 * m - 4` zeros on `C` counting
multiplicity. -/
theorem thm1_1_M2_upper_split {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo 0 π ∪ Ioo π (2 * π)) {m : ℕ}
    (hm : 1 ≤ m) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs)
    (hM1 : ∀ ρ ∈ C, abelM1 θ₁ m P₁ Qtilde₁ (alpha p q) ρ = 0)
    (hne : ∃ ρ₀ ∈ C, abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ₀ ≠ 0)
    (Z : Finset ℝ) (hZ : (↑Z : Set ℝ) ⊆ C) (mult : ℝ → ℕ)
    (hmult : ∀ x ∈ Z, ∀ j < mult x,
      iteratedDeriv j (abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q)) x = 0) :
    ∑ x ∈ Z, mult x ≤ 9 * m - 4 := by
  let ϑ : ℝ := foldedSplitAngle θ₁
  obtain ⟨hϑ0, hϑπ⟩ := foldedSplitAngle_pos_lt_pi hθ₁
  let csec : ℕ → ℝ := fun k ↦ prop3C m Qtilde₁.aP (k + 1)
  let aP' : ℕ → ℝ := fun k ↦
    if k ≤ m then Qtilde₂.aP k - rQuotLowA m Qtilde₁.aP (f1PlusConst m P₁) P₁.aP P₁.bP k
    else -highCrossCoeff m Qtilde₁.aP P₁.aP k
  let bP' : ℕ → ℝ := fun k ↦
    if k ≤ m then Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k
    else -highCrossCoeff m Qtilde₁.aP P₁.bP k
  let aM' : ℕ → ℝ := fun k ↦
    if k ≤ m then Qtilde₂.aM k - rQuotLowA m Qtilde₁.aP (f1MinusConst θ₁ m P₁) P₁.aM P₁.bM k
    else -highCrossCoeff m Qtilde₁.aP P₁.aM k
  let bM' : ℕ → ℝ := fun k ↦
    if k ≤ m then Qtilde₂.bM k - rQuotLowB m Qtilde₁.aP P₁.aM P₁.bM k
    else -highCrossCoeff m Qtilde₁.aP P₁.bM k
  let β₁ : ℝ := 2 * P₁.bP 0 + 2 * P₁.bM 0
  let β₂ : ℝ := if θ₁ < π then 4 * P₁.bM 0 else 4 * P₁.bP 0
  let lam : ℕ → ℝ := fun k ↦
    if k ≤ m - 1 then aP' k - aM' k - 2 * π * (2 * P₁.bM 0) * csec k else aP' k - aM' k
  let μ₁ : ℕ → ℝ := fun k ↦ bP' k + bM' k
  let μ₂ : ℕ → ℝ := fun k ↦ if θ₁ < π then 2 * bM' k else 2 * bP' k
  obtain ⟨c, hc⟩ := prop5TupleEval_eq_sum_tupleIII ϑ hm (alpha p q)
    (zoneMeanDrift θ₁ m P₂) β₁ β₂ csec lam μ₁ μ₂
  have hfeq : ∀ ρ ∈ C, abelM2 θ₁ m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ =
      ∑ i : Fin ((3 * m + 3 * (2 * m - 1) - 1) + 1), c i *
        Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1)
          (prop35TupleIII ϑ m (2 * m - 1) (alpha p q)) i ρ := by
    intro ρ hρ
    have hϑ : (if θ₁ < π then θ₁ else 2 * π - θ₁) = ϑ := (foldedSplitAngle_def θ₁).symm
    rw [prop5_formula (component_cases hC) hθ₁ hm P₁ P₂ hval.alpha_ne_nat hM1
      (component_subset_union hC hρ), hϑ, hc ρ]
  have hnw := prop3_5_iii_cons_one hϑ0 hϑπ hm (by omega : m ≤ 2 * m - 1)
    hval.alpha_ne_nat (component_cases hC)
  have hbd := upper_bound_of_span_on_component hC hnw c hfeq hne Z hZ mult hmult
  omega

/-- Second-order Melnikov upper bound for `θ₁ = π` under Assumption `(H)`: when `1 ≤ m`, `M₁ ≡ 0`
on `C`, and `M₂` is nontrivial on `C`, `M₂` has at most `4 * m + 1` zeros on `C` counting
multiplicity. -/
theorem thm1_1_M2_upper_pi {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) {m : ℕ} (hm : 1 ≤ m) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs)
    (hH : AssumptionH m P₁) (hM1 : ∀ ρ ∈ C, abelM1 π m P₁ Qtilde₁ (alpha p q) ρ = 0)
    (hne : ∃ ρ₀ ∈ C, abelM2 π m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ₀ ≠ 0)
    (Z : Finset ℝ) (hZ : (↑Z : Set ℝ) ⊆ C) (mult : ℝ → ℕ)
    (hmult : ∀ x ∈ Z, ∀ j < mult x,
      iteratedDeriv j (abelM2 π m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q)) x = 0) :
    ∑ x ∈ Z, mult x ≤ 4 * m + 1 := by
  obtain ⟨coeff, hcoeff⟩ := cor1_eq_sum_prop37 (component_cases hC) hm P₁ P₂
    (Qtilde₁ := Qtilde₁) (Qtilde₂ := Qtilde₂) hval.alpha_ne_nat hM1 hH
  have hfeq : ∀ ρ ∈ C, abelM2 π m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ =
      ∑ i : Fin (4 * m + 2), coeff i * prop37Tuple m (alpha p q) i ρ := fun ρ hρ ↦
    hcoeff ρ (component_subset_union hC hρ)
  have hnw := prop3_7_hasNonvanishingWronskiansOn hm hval.alpha_ne_nat (component_cases hC)
  have hbd := upper_bound_of_span_on_component hC hnw coeff hfeq hne Z hZ mult hmult
  omega

/-- Sharp second-order Melnikov upper bound for `θ₁ = 2π` when `1 ≤ m`, `Qtilde₁.ZonesAgree m`,
and `M₁ ≡ 0` on `C`: `M₂` has at most `2 * m` zeros on `C` counting multiplicity (sharpening Table
1's `2m - 1`, which can be exceeded as shown by `errata_case2_two_m_zeros_witness`). -/
theorem thm1_1_M2_upper_two_pi {p q : ℤ} (hval : ValidExponents p q) {C : Set ℝ}
    (hC : IsReducedComponent p C) {m : ℕ} (hm : 1 ≤ m) (P₁ P₂ Qtilde₁ Qtilde₂ : TwoZoneTrigCoeffs)
    (hagQ : Qtilde₁.ZonesAgree m)
    (hM1 : ∀ ρ ∈ C, abelM1 (2 * π) m P₁ Qtilde₁ (alpha p q) ρ = 0)
    (hne : ∃ ρ₀ ∈ C, abelM2 (2 * π) m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ₀ ≠ 0)
    (Z : Finset ℝ) (hZ : (↑Z : Set ℝ) ⊆ C) (mult : ℝ → ℕ)
    (hmult : ∀ x ∈ Z, ∀ j < mult x,
      iteratedDeriv j (abelM2 (2 * π) m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q)) x = 0) :
    ∑ x ∈ Z, mult x ≤ 2 * m := by
  let μ : ℕ → ℝ := fun k ↦
    if k ≤ m then 2 * (Qtilde₂.bP k - rQuotLowB m Qtilde₁.aP P₁.aP P₁.bP k)
    else 2 * (-highCrossCoeff m Qtilde₁.aP P₁.bP k)
  let coeff : Fin ((2 * m - 1) + 2) → ℝ := fun i ↦
    if i.1 = 0 then 2 * π * P₂.bP 0 else μ (i.1 - 1)
  have hfeq : ∀ ρ ∈ C, abelM2 (2 * π) m P₁ P₂ Qtilde₁ Qtilde₂ (alpha p q) ρ =
      ∑ i : Fin ((2 * m - 1) + 2), coeff i * Fin.cons (α := fun _ ↦ ℝ → ℝ) (fun _ ↦ 1)
        (prop35TupleCos (2 * m - 1) (alpha p q)) i ρ := by
    intro ρ hρ
    rw [pro5cor_formula (component_cases hC) hm P₁ P₂ hagQ hval.alpha_ne_nat hM1
      (component_subset_union hC hρ)]
    have hsum := sum_cons_prop35TupleCos (2 * m - 1) (alpha p q) ρ (2 * π * P₂.bP 0) μ
    have hrng : Finset.range (2 * m) = Finset.range ((2 * m - 1) + 1) :=
      congrArg Finset.range (by omega)
    rw [hrng]
    exact hsum.symm
  have hnw := prop3_5_i_cos_cons_one (2 * m - 1) hval.alpha_ne_nat (component_cases hC)
  have hbd := upper_bound_of_span_on_component hC hnw coeff hfeq hne Z hZ mult hmult
  omega

end Theorem11SecondOrder

end Papers.arxiv_2603_25149
