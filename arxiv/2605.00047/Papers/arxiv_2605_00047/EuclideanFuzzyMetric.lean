module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Jiménez-Fernández, Jesús
   Rodríguez-López, Aurora Sánchez-Martín-Orozco, Enrique A. Sánchez-Pérez, "A revised and
   extended version of McShane-Whitney extensions for fuzzy Lipschitz maps", arXiv:2605.00047
   (v1), https://arxiv.org/abs/2605.00047, DOI: https://doi.org/10.1016/j.fss.2025.109731.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.FuzzyMetricSpace.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.GaloisConnection.Basic

import Mathlib.Tactic

/-!
# Euclidean Fuzzy Metric Spaces, Right Adjoints, and Fuzzy Lipschitz Maps

This module formalizes the foundational definitions and remarks from
`arXiv:2605.00047v1` (*A revised and extended version of McShane-Whitney extensions for fuzzy
Lipschitz maps*, *Fuzzy Sets and Systems* 529 (2026) 109731):

1. **Euclidean and left-continuous Euclidean fuzzy metric spaces**:
   `IsEuclideanFuzzyMetricSpace` and `IsLeftContEuclideanFuzzyMetricSpace` on `ℝ`, together with
   kernel characterization $\phi^{-1}(\{0\}) = \{0\}$, boundedness of $\phi$, and upper bounds on
   $g(t)$ (Remark 2).
2. **Restriction and left-continuous regularization**: restriction from $[0, \infty]$ to
   $[0, \infty)$ and the left-continuous regularization
   $\bar{\phi}(x) = \sup \{\phi(y) : y < x\}$ (Remark 4).
3. **Right-adjoint pseudo-inverse**: $\phi^*(y) = \sup \{x \in [0, \infty] : \phi(x) \le y\}$,
   establishing $\mathrm{id} \le \phi^* \circ \phi$, $\phi \circ \phi^* \le \mathrm{id}$, the
   Galois connection $\phi \dashv \phi^*$, and characterization of the locus where
   $\phi^*(y) = \infty$ (Remark 3).
4. **Fuzzy Lipschitz maps**: `IsFuzzyLipschitzAt`, `IsFuzzyLipschitzWith`, `IsFuzzyLipschitz`,
   and the fundamental metric-bound lemma into left-continuous Euclidean fuzzy metric spaces.

## Main declarations

- `Papers.arxiv_2605_00047.IsEuclideanFuzzyMetricSpace`
- `Papers.arxiv_2605_00047.IsLeftContEuclideanFuzzyMetricSpace`
- `Papers.arxiv_2605_00047.leftContReg`
- `Papers.arxiv_2605_00047.rightAdjoint`
- `Papers.arxiv_2605_00047.IsFuzzyLipschitzAt`
- `Papers.arxiv_2605_00047.IsFuzzyLipschitzWith`
- `Papers.arxiv_2605_00047.IsFuzzyLipschitz`

## Source correspondence

- `arXiv:2605.00047`
  `A_revised_and_extended_version_of_McShane-Whitney_extensions_for_fuzzy_Lipschitz_maps.tex`
  (`arXiv:2605.00047v1`):
  - Definition 1 (lines 97–107): `IsEuclideanFuzzyMetricSpace`,
    `IsLeftContEuclideanFuzzyMetricSpace`.
  - Remark 2 (lines 109–132): `IsEuclideanFuzzyMetricSpace.phi_zero`,
    `IsEuclideanFuzzyMetricSpace.phi_eq_zero_iff`, `IsEuclideanFuzzyMetricSpace.phi_bddAbove`,
    `IsEuclideanFuzzyMetricSpace.g_le_inv_sSup`.
  - Remark 3 (lines 135–147): `rightAdjoint`, `le_rightAdjoint_comp`, `monotone_rightAdjoint`,
    `comp_rightAdjoint_le`, `galoisConnection_rightAdjoint`, `rightAdjoint_eq_top_iff`.
  - Remark 4 (lines 155–161): `IsLeftContEuclideanFuzzyMetricSpace.restrictToNNReal`,
    `IsLeftContEuclideanFuzzyMetricSpace.isEuclideanFuzzyMetricSpace_restrictToNNReal`,
    `leftContReg`, `monotone_leftContReg`, `leftContReg_leftCont`.
  - Theorem 5 (lines 176–197): `IsFuzzyLipschitzAt`, `IsFuzzyLipschitzWith`,
    `IsFuzzyLipschitz`, `IsLeftContEuclideanFuzzyMetricSpace.edist_le_rightAdjoint`.
-/

@[expose] public section

namespace Papers.arxiv_2605_00047

open scoped ENNReal NNReal
open PaperLib FuzzyMetric

/-! ### Euclidean and Left-Continuous Euclidean Fuzzy Metric Spaces -/

section EuclideanDefinition

/-- A fuzzy metric space `(ℝ, N, *)` is a *Euclidean fuzzy metric space* with respect to
`φ : ℝ≥0 → ℝ≥0` and `g : ℝ → ℝ` if `φ` is monotone, `g(t) > 0` for `t > 0`, and
`N(x, y, t) = 1 - φ(|x - y|) * g(t)` for all `x, y ∈ ℝ` and `t > 0`. -/
def IsEuclideanFuzzyMetricSpace (N : FuzzyMetricSpace ℝ) (φ : ℝ≥0 → ℝ≥0) (g : ℝ → ℝ) : Prop :=
  Monotone φ ∧
    (∀ t : ℝ, 0 < t → 0 < g t) ∧
    (∀ x y : ℝ, ∀ t : ℝ, 0 < t →
      (N x y t : ℝ) = 1 - (φ ⟨|x - y|, abs_nonneg _⟩ : ℝ) * g t)

/-- Definitional unfolding of `IsEuclideanFuzzyMetricSpace`. -/
lemma isEuclideanFuzzyMetricSpace_def (N : FuzzyMetricSpace ℝ) (φ : ℝ≥0 → ℝ≥0) (g : ℝ → ℝ) :
    IsEuclideanFuzzyMetricSpace N φ g =
      (Monotone φ ∧
        (∀ t : ℝ, 0 < t → 0 < g t) ∧
        (∀ x y : ℝ, ∀ t : ℝ, 0 < t →
          (N x y t : ℝ) = 1 - (φ ⟨|x - y|, abs_nonneg _⟩ : ℝ) * g t)) := rfl

/-- Unfolding characterization of `IsEuclideanFuzzyMetricSpace`. -/
@[simp, grind =]
lemma isEuclideanFuzzyMetricSpace_iff {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0 → ℝ≥0} {g : ℝ → ℝ} :
    IsEuclideanFuzzyMetricSpace N φ g ↔
      Monotone φ ∧
        (∀ t : ℝ, 0 < t → 0 < g t) ∧
        (∀ x y : ℝ, ∀ t : ℝ, 0 < t →
          (N x y t : ℝ) = 1 - (φ ⟨|x - y|, abs_nonneg _⟩ : ℝ) * g t) := Iff.rfl

/-- A fuzzy metric space `(ℝ, N, *)` is a *left-continuous Euclidean fuzzy metric space* with
respect to `φ : ℝ≥0∞ → ℝ≥0∞` and `g : ℝ → ℝ` if `φ` is monotone, left-continuous on `(0, ∞]`
(`sSup (φ '' Set.Iio x) = φ x` for `x > 0`), finite on `[0, ∞)`, `g(t) > 0` for `t > 0`, and
`N(x, y, t) = 1 - φ(|x - y|) * g(t)` for all `x, y ∈ ℝ` and `t > 0`. -/
def IsLeftContEuclideanFuzzyMetricSpace (N : FuzzyMetricSpace ℝ)
    (φ : ℝ≥0∞ → ℝ≥0∞) (g : ℝ → ℝ) : Prop :=
  Monotone φ ∧
    (∀ x : ℝ≥0∞, 0 < x → sSup (φ '' Set.Iio x) = φ x) ∧
    (∀ r : ℝ≥0, φ r ≠ ⊤) ∧
    (∀ t : ℝ, 0 < t → 0 < g t) ∧
    (∀ x y : ℝ, ∀ t : ℝ, 0 < t →
      (N x y t : ℝ) = 1 - (φ (ENNReal.ofReal |x - y|)).toReal * g t)

/-- Definitional unfolding of `IsLeftContEuclideanFuzzyMetricSpace`. -/
lemma isLeftContEuclideanFuzzyMetricSpace_def (N : FuzzyMetricSpace ℝ)
    (φ : ℝ≥0∞ → ℝ≥0∞) (g : ℝ → ℝ) :
    IsLeftContEuclideanFuzzyMetricSpace N φ g =
      (Monotone φ ∧
        (∀ x : ℝ≥0∞, 0 < x → sSup (φ '' Set.Iio x) = φ x) ∧
        (∀ r : ℝ≥0, φ r ≠ ⊤) ∧
        (∀ t : ℝ, 0 < t → 0 < g t) ∧
        (∀ x y : ℝ, ∀ t : ℝ, 0 < t →
          (N x y t : ℝ) = 1 - (φ (ENNReal.ofReal |x - y|)).toReal * g t)) := rfl

/-- Unfolding characterization of `IsLeftContEuclideanFuzzyMetricSpace`. -/
@[simp, grind =]
lemma isLeftContEuclideanFuzzyMetricSpace_iff {N : FuzzyMetricSpace ℝ}
    {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ} :
    IsLeftContEuclideanFuzzyMetricSpace N φ g ↔
      Monotone φ ∧
        (∀ x : ℝ≥0∞, 0 < x → sSup (φ '' Set.Iio x) = φ x) ∧
        (∀ r : ℝ≥0, φ r ≠ ⊤) ∧
        (∀ t : ℝ, 0 < t → 0 < g t) ∧
        (∀ x y : ℝ, ∀ t : ℝ, 0 < t →
          (N x y t : ℝ) = 1 - (φ (ENNReal.ofReal |x - y|)).toReal * g t) := Iff.rfl

end EuclideanDefinition

/-! ### Properties of Euclidean Fuzzy Metrics (Remark 2) -/

section Remark1

variable {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0 → ℝ≥0} {g : ℝ → ℝ}

/-- Monotonicity of `φ` in a Euclidean fuzzy metric space. -/
lemma IsEuclideanFuzzyMetricSpace.monotone_phi (hN : IsEuclideanFuzzyMetricSpace N φ g) :
    Monotone φ := hN.1

/-- Positivity of `g(t)` for `t > 0` in a Euclidean fuzzy metric space. -/
lemma IsEuclideanFuzzyMetricSpace.g_pos (hN : IsEuclideanFuzzyMetricSpace N φ g)
    {t : ℝ} (ht : 0 < t) : 0 < g t := hN.2.1 t ht

/-- Evaluation formula for `N(x, y, t)` in a Euclidean fuzzy metric space. -/
lemma IsEuclideanFuzzyMetricSpace.apply_eq (hN : IsEuclideanFuzzyMetricSpace N φ g)
    (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    (N x y t : ℝ) = 1 - (φ ⟨|x - y|, abs_nonneg _⟩ : ℝ) * g t := hN.2.2 x y t ht

/-- In a Euclidean fuzzy metric space, `φ(0) = 0` (Remark 2(1)). -/
theorem IsEuclideanFuzzyMetricSpace.phi_zero (hN : IsEuclideanFuzzyMetricSpace N φ g) :
    φ 0 = 0 := by
  have h1 : (N 0 0 1 : ℝ) = 1 := by simp
  rw [hN.apply_eq 0 0 zero_lt_one] at h1
  have h0 : (⟨|(0 : ℝ) - 0|, abs_nonneg _⟩ : ℝ≥0) = 0 := by ext; simp
  rw [h0] at h1
  have hmul : (φ 0 : ℝ) * g 1 = 0 := sub_eq_self.mp h1
  rcases mul_eq_zero.mp hmul with hφ | hg
  · exact NNReal.coe_eq_zero.mp hφ
  · exact absurd hg (hN.g_pos zero_lt_one).ne'

/-- In a Euclidean fuzzy metric space, `φ(r) = 0` if and only if `r = 0` (Remark 2(1)). -/
theorem IsEuclideanFuzzyMetricSpace.phi_eq_zero_iff (hN : IsEuclideanFuzzyMetricSpace N φ g)
    (r : ℝ≥0) : φ r = 0 ↔ r = 0 := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ hr ▸ hN.phi_zero⟩
  have heq : (r : ℝ) = 0 := N.eq_one_iff.mp fun t ht ↦ by
    apply Subtype.ext
    have happly := hN.apply_eq (r : ℝ) 0 ht
    have hnn : (⟨|(r : ℝ) - 0|, abs_nonneg _⟩ : ℝ≥0) = r := by ext; simp
    rw [hnn, hr] at happly
    simpa using happly
  exact NNReal.coe_eq_zero.mp heq

/-- In a Euclidean fuzzy metric space, `φ(r) ≤ (g(t))⁻¹` for all `r : ℝ≥0` and `t > 0`. -/
theorem IsEuclideanFuzzyMetricSpace.phi_le_inv_g (hN : IsEuclideanFuzzyMetricSpace N φ g)
    (r : ℝ≥0) {t : ℝ} (ht : 0 < t) : (φ r : ℝ) ≤ (g t)⁻¹ := by
  have hnonneg : 0 ≤ (N (r : ℝ) 0 t : ℝ) := unitInterval.nonneg _
  rw [hN.apply_eq (r : ℝ) 0 ht] at hnonneg
  have hnn : (⟨|(r : ℝ) - 0|, abs_nonneg _⟩ : ℝ≥0) = r := by ext; simp
  rw [hnn] at hnonneg
  have hmul : (φ r : ℝ) * g t ≤ 1 := sub_nonneg.mp hnonneg
  rw [← one_div]
  exact (le_div_iff₀ (hN.g_pos ht)).mpr hmul

/-- In a Euclidean fuzzy metric space, `φ` is bounded above (Remark 2(2)). -/
theorem IsEuclideanFuzzyMetricSpace.phi_bddAbove (hN : IsEuclideanFuzzyMetricSpace N φ g) :
    BddAbove (Set.range (fun r : ℝ≥0 ↦ (φ r : ℝ))) := by
  refine ⟨(g 1)⁻¹, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact hN.phi_le_inv_g r zero_lt_one

/-- In a Euclidean fuzzy metric space, `g(t) ≤ (sup {φ(r) : r > 0})⁻¹` for all `t > 0`
(Remark 2(3)). -/
theorem IsEuclideanFuzzyMetricSpace.g_le_inv_sSup (hN : IsEuclideanFuzzyMetricSpace N φ g)
    {t : ℝ} (ht : 0 < t) :
    g t ≤ (sSup ((fun r : ℝ≥0 ↦ (φ r : ℝ)) '' Set.Ioi 0))⁻¹ := by
  set S : Set ℝ := (fun r : ℝ≥0 ↦ (φ r : ℝ)) '' Set.Ioi 0
  have hS_ne : S.Nonempty := ⟨(φ 1 : ℝ), 1, zero_lt_one, rfl⟩
  have hS_bdd : BddAbove S := hN.phi_bddAbove.mono (Set.image_subset_range _ _)
  have hS_pos : 0 < sSup S := by
    have h1_ne : φ 1 ≠ 0 := by
      intro h0
      exact one_ne_zero ((hN.phi_eq_zero_iff 1).mp h0)
    have h1_pos : (0 : ℝ) < φ 1 := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h1_ne)
    exact h1_pos.trans_le (le_csSup hS_bdd ⟨1, zero_lt_one, rfl⟩)
  have hS_le : sSup S ≤ (g t)⁻¹ := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨r, -, rfl⟩
    exact hN.phi_le_inv_g r ht
  exact (le_inv_comm₀ hS_pos (hN.g_pos ht)).mp hS_le

end Remark1

/-! ### Restriction and Left-Continuous Regularization (Remark 4) -/

section Remark3

/-- Restricting the profile `φ : ℝ≥0∞ → ℝ≥0∞` of a left-continuous Euclidean fuzzy metric space
to `ℝ≥0` (Remark 4, first part). -/
noncomputable def IsLeftContEuclideanFuzzyMetricSpace.restrictToNNReal
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (_hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) (r : ℝ≥0) : ℝ≥0 :=
  (φ r).toNNReal

/-- Restricting `φ` to `[0, ∞)` in a left-continuous Euclidean fuzzy metric space yields a
Euclidean fuzzy metric space (Remark 4, first part). -/
theorem IsLeftContEuclideanFuzzyMetricSpace.isEuclideanFuzzyMetricSpace_restrictToNNReal
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) :
    IsEuclideanFuzzyMetricSpace N hN.restrictToNNReal g := by
  refine ⟨fun r₁ r₂ hr ↦ ?_, hN.2.2.2.1, fun x y t ht ↦ ?_⟩
  · exact ENNReal.toNNReal_mono (hN.2.2.1 r₂) (hN.1 (ENNReal.coe_le_coe.mpr hr))
  · have happly := hN.2.2.2.2 x y t ht
    let r : ℝ≥0 := ⟨|x - y|, abs_nonneg _⟩
    have hofReal : ENNReal.ofReal |x - y| = (r : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)
    rw [hofReal] at happly
    exact happly

/-- Left-continuous regularization `φ̄(x) = sup {φ(y) : y < x}` on `[0, ∞]` for a function
`φ : ℝ≥0 → ℝ≥0` (Remark 4, second part). -/
noncomputable def leftContReg (φ : ℝ≥0 → ℝ≥0) (x : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (y : ℝ≥0) (_ : (y : ℝ≥0∞) < x), (φ y : ℝ≥0∞)

/-- At `x = 0`, `leftContReg φ 0 = 0`. -/
@[simp]
lemma leftContReg_zero (φ : ℝ≥0 → ℝ≥0) : leftContReg φ 0 = 0 := by
  simp [leftContReg]

/-- `leftContReg φ` is monotone on `[0, ∞]`. -/
theorem monotone_leftContReg (φ : ℝ≥0 → ℝ≥0) : Monotone (leftContReg φ) := by
  intro x₁ x₂ hx
  refine iSup₂_le fun y hy ↦ ?_
  exact le_iSup₂ (f := fun (y : ℝ≥0) (_ : (y : ℝ≥0∞) < x₂) ↦ (φ y : ℝ≥0∞)) y (hy.trans_le hx)

/-- `leftContReg φ` is left-continuous at every `x > 0` in `[0, ∞]` (Remark 4, second part). -/
theorem leftContReg_leftCont (φ : ℝ≥0 → ℝ≥0) {x : ℝ≥0∞} (_hx : 0 < x) :
    sSup (leftContReg φ '' Set.Iio x) = leftContReg φ x := by
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨w, hw, rfl⟩
    exact monotone_leftContReg φ (le_of_lt hw)
  · refine iSup₂_le fun y hy ↦ ?_
    obtain ⟨w, hyw, hwx⟩ := exists_between hy
    have hy_le : (φ y : ℝ≥0∞) ≤ leftContReg φ w :=
      le_iSup₂ (f := fun (z : ℝ≥0) (_ : (z : ℝ≥0∞) < w) ↦ (φ z : ℝ≥0∞)) y hyw
    exact hy_le.trans (le_sSup ⟨w, hwx, rfl⟩)

/-- If `φ` is bounded above on `ℝ≥0`, then `leftContReg φ` is everywhere finite on `[0, ∞]`. -/
theorem leftContReg_ne_top_of_bddAbove {φ : ℝ≥0 → ℝ≥0}
    (hbdd : BddAbove (Set.range (fun r : ℝ≥0 ↦ (φ r : ℝ)))) (x : ℝ≥0∞) :
    leftContReg φ x ≠ ⊤ := by
  rcases hbdd with ⟨B, hB⟩
  have hle : leftContReg φ x ≤ ENNReal.ofReal (max B 0) := by
    refine iSup₂_le fun y _ ↦ ?_
    have hy : (φ y : ℝ) ≤ max B 0 := (hB ⟨y, rfl⟩).trans (le_max_left B 0)
    exact (ENNReal.ofReal_coe_nnreal).symm ▸ ENNReal.ofReal_le_ofReal hy
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

end Remark3

/-! ### Right-Adjoint Pseudo-Inverse (Remark 3) -/

section RightAdjoint

/-- The right-adjoint pseudo-inverse `φ*(y) = sup {x ∈ [0, ∞] : φ(x) ≤ y}` on `[0, ∞]`
(Remark 3). -/
noncomputable def rightAdjoint (φ : ℝ≥0∞ → ℝ≥0∞) (y : ℝ≥0∞) : ℝ≥0∞ :=
  sSup {x : ℝ≥0∞ | φ x ≤ y}

/-- Definitional unfolding of `rightAdjoint`. -/
lemma rightAdjoint_def (φ : ℝ≥0∞ → ℝ≥0∞) (y : ℝ≥0∞) :
    rightAdjoint φ y = sSup {x : ℝ≥0∞ | φ x ≤ y} := rfl

/-- `id ≤ φ* ∘ φ` for every `φ : [0, ∞] → [0, ∞]` (Remark 3). -/
theorem le_rightAdjoint_comp (φ : ℝ≥0∞ → ℝ≥0∞) (x : ℝ≥0∞) :
    x ≤ rightAdjoint φ (φ x) :=
  le_sSup (α := ℝ≥0∞) (show φ x ≤ φ x from le_rfl)

/-- `rightAdjoint φ` is monotone on `[0, ∞]`. -/
theorem monotone_rightAdjoint (φ : ℝ≥0∞ → ℝ≥0∞) :
    Monotone (rightAdjoint φ) := by
  intro y₁ y₂ hy
  refine sSup_le fun x hx ↦ ?_
  exact le_sSup (α := ℝ≥0∞) (hx.trans hy)

/-- A monotone, left-continuous function `φ : [0, ∞] → [0, ∞]` preserves suprema of nonempty
sets. -/
theorem phi_sSup_eq {φ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone φ)
    (hlc : ∀ x : ℝ≥0∞, 0 < x → sSup (φ '' Set.Iio x) = φ x)
    {S : Set ℝ≥0∞} (hS : S.Nonempty) :
    φ (sSup S) = sSup (φ '' S) := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ hmono (le_sSup hx))
  set s := sSup S
  by_cases hs : s ∈ S
  · exact le_sSup ⟨s, hs, rfl⟩
  · have hs_pos : 0 < s := by
      rw [pos_iff_ne_zero]
      intro hs0
      rcases hS with ⟨y, hy⟩
      have hy0 : y = 0 := nonpos_iff_eq_zero.mp (hs0 ▸ le_sSup hy)
      exact hs (hs0 ▸ hy0 ▸ hy)
    rw [← hlc s hs_pos]
    refine sSup_le ?_
    rintro _ ⟨z, hz, rfl⟩
    have hex : ∃ y ∈ S, z < y := by
      by_contra! hall
      exact not_lt_of_ge (sSup_le hall) hz
    rcases hex with ⟨y, hyS, hzy⟩
    exact (hmono hzy.le).trans (le_sSup ⟨y, hyS, rfl⟩)

/-- If `φ` is monotone, left-continuous, and `φ(0) = 0`, then `φ ∘ φ* ≤ id` (Remark 3). -/
theorem comp_rightAdjoint_le {φ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone φ)
    (hlc : ∀ x : ℝ≥0∞, 0 < x → sSup (φ '' Set.Iio x) = φ x) (h0 : φ 0 = 0)
    (y : ℝ≥0∞) :
    φ (rightAdjoint φ y) ≤ y := by
  have hne : {x : ℝ≥0∞ | φ x ≤ y}.Nonempty := ⟨0, by simp [h0]⟩
  rw [rightAdjoint_def, phi_sSup_eq hmono hlc hne]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- If `φ` is monotone, left-continuous, and `φ(0) = 0`, then `(φ, φ*)` forms a Galois
connection on `[0, ∞]` (Remark 3). -/
theorem galoisConnection_rightAdjoint {φ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone φ)
    (hlc : ∀ x : ℝ≥0∞, 0 < x → sSup (φ '' Set.Iio x) = φ x) (h0 : φ 0 = 0) :
    GaloisConnection φ (rightAdjoint φ) := by
  intro x y
  refine ⟨fun hxy ↦ le_sSup (α := ℝ≥0∞) hxy, fun hxy ↦ ?_⟩
  exact (hmono hxy).trans (comp_rightAdjoint_le hmono hlc h0 y)

/-- Characterization of the locus where `φ*(y) = ∞`: `φ*(y) = ∞ ↔ φ(∞) ≤ y`. -/
theorem rightAdjoint_eq_top_iff {φ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone φ)
    (hlc : ∀ x : ℝ≥0∞, 0 < x → sSup (φ '' Set.Iio x) = φ x) (h0 : φ 0 = 0)
    (y : ℝ≥0∞) :
    rightAdjoint φ y = ⊤ ↔ φ ⊤ ≤ y := by
  rw [eq_top_iff, ← galoisConnection_rightAdjoint hmono hlc h0 ⊤ y]

/-- Whenever `y < φ(∞)`, the right-adjoint value `φ*(y)` is finite (`< ∞`). -/
theorem rightAdjoint_lt_top_of_lt_phi_top {φ : ℝ≥0∞ → ℝ≥0∞} (hmono : Monotone φ)
    (hlc : ∀ x : ℝ≥0∞, 0 < x → sSup (φ '' Set.Iio x) = φ x) (h0 : φ 0 = 0)
    {y : ℝ≥0∞} (hy : y < φ ⊤) :
    rightAdjoint φ y < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  exact not_le_of_gt hy ((rightAdjoint_eq_top_iff hmono hlc h0 y).mp htop)

end RightAdjoint

/-! ### Left-Continuous Euclidean Space API & Fuzzy Lipschitz Maps -/

section LeftContAPI

variable {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}

/-- Monotonicity of `φ` in a left-continuous Euclidean fuzzy metric space. -/
lemma IsLeftContEuclideanFuzzyMetricSpace.monotone_phi
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) : Monotone φ := hN.1

/-- Left-continuity of `φ` on `(0, ∞]` in a left-continuous Euclidean fuzzy metric space. -/
lemma IsLeftContEuclideanFuzzyMetricSpace.leftCont_phi
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) :
    ∀ x : ℝ≥0∞, 0 < x → sSup (φ '' Set.Iio x) = φ x := hN.2.1

/-- Finiteness of `φ` on `[0, ∞)` in a left-continuous Euclidean fuzzy metric space. -/
lemma IsLeftContEuclideanFuzzyMetricSpace.phi_ne_top
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) (r : ℝ≥0) : φ r ≠ ⊤ := hN.2.2.1 r

/-- Positivity of `g(t)` for `t > 0` in a left-continuous Euclidean fuzzy metric space. -/
lemma IsLeftContEuclideanFuzzyMetricSpace.g_pos
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) {t : ℝ} (ht : 0 < t) : 0 < g t :=
  hN.2.2.2.1 t ht

/-- Evaluation formula for `N(x, y, t)` in a left-continuous Euclidean fuzzy metric space. -/
lemma IsLeftContEuclideanFuzzyMetricSpace.apply_eq
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    (N x y t : ℝ) = 1 - (φ (ENNReal.ofReal |x - y|)).toReal * g t := hN.2.2.2.2 x y t ht

/-- In a left-continuous Euclidean fuzzy metric space, `φ(0) = 0`. -/
theorem IsLeftContEuclideanFuzzyMetricSpace.phi_zero
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) : φ 0 = 0 := by
  have h0 : hN.restrictToNNReal 0 = 0 := hN.isEuclideanFuzzyMetricSpace_restrictToNNReal.phi_zero
  have hfin : φ 0 ≠ ⊤ := hN.phi_ne_top 0
  rw [← ENNReal.coe_toNNReal hfin]
  exact ENNReal.coe_eq_zero.mpr h0

/-- In a left-continuous Euclidean fuzzy metric space, `φ(r) = 0 ↔ r = 0` for `r : ℝ≥0`. -/
theorem IsLeftContEuclideanFuzzyMetricSpace.phi_eq_zero_iff
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) (r : ℝ≥0) :
    φ r = 0 ↔ r = 0 := by
  have hiff := hN.isEuclideanFuzzyMetricSpace_restrictToNNReal.phi_eq_zero_iff r
  rw [← hiff, IsLeftContEuclideanFuzzyMetricSpace.restrictToNNReal, ENNReal.toNNReal_eq_zero_iff]
  exact (or_iff_left (hN.phi_ne_top r)).symm

/-- In a left-continuous Euclidean fuzzy metric space, `φ(∞)` is strictly positive. -/
theorem IsLeftContEuclideanFuzzyMetricSpace.phi_top_pos
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) : 0 < φ ⊤ := by
  have h1 : φ 1 ≠ 0 := by
    intro h0
    exact one_ne_zero ((hN.phi_eq_zero_iff 1).mp h0)
  exact (pos_iff_ne_zero.mpr h1).trans_le (hN.monotone_phi le_top)

/-- In a left-continuous Euclidean fuzzy metric space, `φ(∞) = sup_{r : ℝ≥0} φ(r)`. -/
theorem IsLeftContEuclideanFuzzyMetricSpace.phi_top_eq_iSup
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) :
    φ ⊤ = ⨆ r : ℝ≥0, φ r := by
  rw [← hN.leftCont_phi ⊤ ENNReal.zero_lt_top]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨x, hx, rfl⟩
    lift x to ℝ≥0 using hx.ne_top
    exact le_iSup (fun r : ℝ≥0 ↦ φ r) x
  · refine iSup_le fun r ↦ ?_
    exact le_sSup ⟨(r : ℝ≥0∞), ENNReal.coe_lt_top, rfl⟩

/-- In a left-continuous Euclidean fuzzy metric space, `φ(∞)` is finite (`≠ ⊤`). -/
theorem IsLeftContEuclideanFuzzyMetricSpace.phi_top_ne_top
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) : φ ⊤ ≠ ⊤ := by
  rw [hN.phi_top_eq_iSup]
  rcases hN.isEuclideanFuzzyMetricSpace_restrictToNNReal.phi_bddAbove with ⟨B, hB⟩
  have hle : (⨆ r : ℝ≥0, φ r) ≤ ENNReal.ofReal (max B 0) := by
    refine iSup_le fun r ↦ ?_
    have hr_fin : φ r ≠ ⊤ := hN.phi_ne_top r
    rw [← ENNReal.ofReal_toReal hr_fin]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrB : (hN.restrictToNNReal r : ℝ) ≤ B := hB ⟨r, rfl⟩
    have hcoe : (φ r).toReal = (hN.restrictToNNReal r : ℝ) := rfl
    exact (hcoe ▸ hrB).trans (le_max_left B 0)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Galois connection `(φ, φ*)` for a left-continuous Euclidean fuzzy metric space. -/
theorem IsLeftContEuclideanFuzzyMetricSpace.galoisConnection
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) :
    GaloisConnection φ (rightAdjoint φ) :=
  galoisConnection_rightAdjoint hN.monotone_phi hN.leftCont_phi hN.phi_zero

end LeftContAPI

section FuzzyLipschitz

variable {X : Type*}

/-- Fuzzy Lipschitz condition at time `t > 0` with dilation constant `K`:
`1 - N(f(x, t), f(y, t), t) ≤ K * (1 - M(x, y, t))` for all `x, y ∈ S`. -/
def IsFuzzyLipschitzAt (M : FuzzyMetricSpace X) (N : FuzzyMetricSpace ℝ)
    (S : Set X) (f : S → ℝ → ℝ) (t K : ℝ) : Prop :=
  ∀ x y : S, 1 - (N (f x t) (f y t) t : ℝ) ≤ K * (1 - (M x.1 y.1 t : ℝ))

/-- Definitional unfolding of `IsFuzzyLipschitzAt`. -/
lemma isFuzzyLipschitzAt_def (M : FuzzyMetricSpace X) (N : FuzzyMetricSpace ℝ)
    (S : Set X) (f : S → ℝ → ℝ) (t K : ℝ) :
    IsFuzzyLipschitzAt M N S f t K =
      (∀ x y : S, 1 - (N (f x t) (f y t) t : ℝ) ≤ K * (1 - (M x.1 y.1 t : ℝ))) := rfl

/-- Unfolding characterization of `IsFuzzyLipschitzAt`. -/
@[simp, grind =]
lemma isFuzzyLipschitzAt_iff {M : FuzzyMetricSpace X} {N : FuzzyMetricSpace ℝ}
    {S : Set X} {f : S → ℝ → ℝ} {t K : ℝ} :
    IsFuzzyLipschitzAt M N S f t K ↔
      ∀ x y : S, 1 - (N (f x t) (f y t) t : ℝ) ≤ K * (1 - (M x.1 y.1 t : ℝ)) := Iff.rfl

/-- Fuzzy Lipschitz map on `S × (0, ∞)` with prescribed positive dilation function
`K : ℝ → ℝ`. -/
def IsFuzzyLipschitzWith (M : FuzzyMetricSpace X) (N : FuzzyMetricSpace ℝ)
    (S : Set X) (f : S → ℝ → ℝ) (K : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → 0 < K t ∧ IsFuzzyLipschitzAt M N S f t (K t)

/-- Definitional unfolding of `IsFuzzyLipschitzWith`. -/
lemma isFuzzyLipschitzWith_def (M : FuzzyMetricSpace X) (N : FuzzyMetricSpace ℝ)
    (S : Set X) (f : S → ℝ → ℝ) (K : ℝ → ℝ) :
    IsFuzzyLipschitzWith M N S f K =
      (∀ t : ℝ, 0 < t → 0 < K t ∧ IsFuzzyLipschitzAt M N S f t (K t)) := rfl

/-- Unfolding characterization of `IsFuzzyLipschitzWith`. -/
@[simp, grind =]
lemma isFuzzyLipschitzWith_iff {M : FuzzyMetricSpace X} {N : FuzzyMetricSpace ℝ}
    {S : Set X} {f : S → ℝ → ℝ} {K : ℝ → ℝ} :
    IsFuzzyLipschitzWith M N S f K ↔
      ∀ t : ℝ, 0 < t → 0 < K t ∧ IsFuzzyLipschitzAt M N S f t (K t) := Iff.rfl

/-- Fuzzy Lipschitz map on `S × (0, ∞)`: for each `t > 0`, there exists a dilation `K(t) > 0`
satisfying the fuzzy Lipschitz inequality. -/
def IsFuzzyLipschitz (M : FuzzyMetricSpace X) (N : FuzzyMetricSpace ℝ)
    (S : Set X) (f : S → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ K : ℝ, 0 < K ∧ IsFuzzyLipschitzAt M N S f t K

/-- Definitional unfolding of `IsFuzzyLipschitz`. -/
lemma isFuzzyLipschitz_def (M : FuzzyMetricSpace X) (N : FuzzyMetricSpace ℝ)
    (S : Set X) (f : S → ℝ → ℝ) :
    IsFuzzyLipschitz M N S f =
      (∀ t : ℝ, 0 < t → ∃ K : ℝ, 0 < K ∧ IsFuzzyLipschitzAt M N S f t K) := rfl

/-- Unfolding characterization of `IsFuzzyLipschitz`. -/
@[simp, grind =]
lemma isFuzzyLipschitz_iff {M : FuzzyMetricSpace X} {N : FuzzyMetricSpace ℝ}
    {S : Set X} {f : S → ℝ → ℝ} :
    IsFuzzyLipschitz M N S f ↔
      ∀ t : ℝ, 0 < t → ∃ K : ℝ, 0 < K ∧ IsFuzzyLipschitzAt M N S f t K := Iff.rfl

/-- Any `IsFuzzyLipschitzWith M N S f K` map is `IsFuzzyLipschitz M N S f`. -/
lemma IsFuzzyLipschitzWith.isFuzzyLipschitz {M : FuzzyMetricSpace X} {N : FuzzyMetricSpace ℝ}
    {S : Set X} {f : S → ℝ → ℝ} {K : ℝ → ℝ} (hf : IsFuzzyLipschitzWith M N S f K) :
    IsFuzzyLipschitz M N S f := fun t ht ↦ ⟨K t, hf t ht⟩

/-- Key bound (equation (1) of the paper): for a fuzzy Lipschitz map into a left-continuous
Euclidean fuzzy metric space `(ℝ, N_{φ, g}, *)`,
`|f(x, t) - f(y, t)| ≤ φ*((K / g(t)) * (1 - M(x, y, t)))` for all `x, y ∈ S`. -/
theorem IsLeftContEuclideanFuzzyMetricSpace.edist_le_rightAdjoint
    {M : FuzzyMetricSpace X} {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g) {S : Set X} {f : S → ℝ → ℝ}
    {t K : ℝ} (ht : 0 < t) (hf : IsFuzzyLipschitzAt M N S f t K) (x y : S) :
    ENNReal.ofReal |f x t - f y t| ≤
      rightAdjoint φ (ENNReal.ofReal (K / g t * (1 - (M x.1 y.1 t : ℝ)))) := by
  have hlip := hf x y
  rw [hN.apply_eq (f x t) (f y t) ht] at hlip
  have hg : 0 < g t := hN.g_pos ht
  have hφ_le : (φ (ENNReal.ofReal |f x t - f y t|)).toReal ≤
      K / g t * (1 - (M x.1 y.1 t : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    linarith
  have hfin : φ (ENNReal.ofReal |f x t - f y t|) ≠ ⊤ := by
    let r : ℝ≥0 := ⟨|f x t - f y t|, abs_nonneg _⟩
    have hcoe : ENNReal.ofReal |f x t - f y t| = (r : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal (abs_nonneg _)
    rw [hcoe]
    exact hN.phi_ne_top r
  have hφ_enn : φ (ENNReal.ofReal |f x t - f y t|) ≤
      ENNReal.ofReal (K / g t * (1 - (M x.1 y.1 t : ℝ))) := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hφ_le
  exact (le_rightAdjoint_comp φ _).trans (monotone_rightAdjoint φ hφ_enn)

/-- Converse fuzzy Lipschitz bound: if `|u - v| ≤ (φ*(y)).toReal` where `φ*(y) < ∞`, then
`1 - N(u, v, t) ≤ y.toReal * g(t)`. -/
theorem IsLeftContEuclideanFuzzyMetricSpace.one_sub_le_of_abs_le_rightAdjoint
    {N : FuzzyMetricSpace ℝ} {φ : ℝ≥0∞ → ℝ≥0∞} {g : ℝ → ℝ}
    (hN : IsLeftContEuclideanFuzzyMetricSpace N φ g)
    {t : ℝ} (ht : 0 < t) {y : ℝ≥0∞} (hy_fin : y ≠ ⊤) (hy_adj : rightAdjoint φ y ≠ ⊤)
    {u v : ℝ} (huv : |u - v| ≤ (rightAdjoint φ y).toReal) :
    1 - (N u v t : ℝ) ≤ y.toReal * g t := by
  have huv_enn : ENNReal.ofReal |u - v| ≤ rightAdjoint φ y := by
    rw [← ENNReal.ofReal_toReal hy_adj]
    exact ENNReal.ofReal_le_ofReal huv
  have hφ_le : φ (ENNReal.ofReal |u - v|) ≤ y :=
    (hN.galoisConnection _ _).mpr huv_enn
  have hφ_real : (φ (ENNReal.ofReal |u - v|)).toReal ≤ y.toReal :=
    ENNReal.toReal_mono hy_fin hφ_le
  rw [hN.apply_eq u v ht]
  have hg : 0 < g t := hN.g_pos ht
  nlinarith

end FuzzyLipschitz

end Papers.arxiv_2605_00047
