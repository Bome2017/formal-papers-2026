module

/- Source paper attribution (adapted work):
Title: The Singer--Zauner gap for equiangular tight frames
Authors: Matthew Fickus, John Jasper, Dustin G. Mixon
Source: arXiv:2605.28738 (v1), https://arxiv.org/abs/2605.28738v1
Copyright: Copyright (c) 2026 Matthew Fickus, John Jasper, Dustin G. Mixon
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.EquiangularTightFrame.Switching

/-!
# Complex Equiangular Tight Frames and Unit Norm Tight Frames

Formalization of the definitions, Welch trace-cycling parameter formulas, unit-norm tight frame
property, switching invariance, Gerzon bound, and Naimark-complement bound from Section 1 of
`arXiv:2605.28738v1` (`singer_zauner_arxiv.tex`), bridged directly
to `PaperLib.Analysis.EquiangularTightFrame.Basic` and `.Switching`.

## Main declarations

* `IsComplexETF`, `isComplexETF_def`, `isComplexETF_iff`,
  `isComplexETF_iff_exists_isETF`, `isComplexETF_of_isSwitchingEquivalent`.
* `IsComplexUNTF`, `isComplexUNTF_def`, `isComplexUNTF_iff`,
  `IsComplexUNTF.isTightFrameMatrix`.
* `isComplexETF_tightBound_eq`, `isComplexETF_coherence_sq_eq`,
  `isComplexETF_coherence_lt_one`, `IsComplexETF.isComplexUNTF`,
  `IsComplexETF.card_le_sq`, `IsComplexETF.card_le_naimark_sq`.

## Source correspondence

Anchored to `singer_zauner_arxiv.tex`, Section 1:
* Lines 39–45: `IsComplexETF`, `isComplexETF_iff_exists_isETF`.
* Lines 46–51: `isComplexETF_tightBound_eq`, `isComplexETF_coherence_sq_eq`,
  `isComplexETF_coherence_lt_one`.
* Lines 52–53: `IsComplexUNTF`, `IsComplexETF.isComplexUNTF`.
* Lines 58–59: `IsComplexETF.card_le_sq`, `IsComplexETF.card_le_naimark_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_28738

open scoped Matrix

/-! ### Complex Equiangular Tight Frames and Bridge to `Matrix.IsETF` -/

section ComplexETF

/-- A complex `d × n` matrix `X` is a complex equiangular tight frame if there exist `α, β > 0`
such that `‖(Xᴴ * X) i j‖ = if i = j then 1 else α` for all `i, j` and
`X * Xᴴ = (β : ℂ) • 1`. -/
def IsComplexETF {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℂ) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
    (∀ i j : Fin n, ‖(Xᴴ * X) i j‖ = if i = j then 1 else α) ∧
    X * Xᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Definitional expansion of `IsComplexETF`. -/
theorem isComplexETF_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℂ) :
    IsComplexETF X = (∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      (∀ i j : Fin n, ‖(Xᴴ * X) i j‖ = if i = j then 1 else α) ∧
      X * Xᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := rfl

/-- Characterization of `IsComplexETF`. -/
@[simp, grind =]
theorem isComplexETF_iff {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℂ} :
    IsComplexETF X ↔ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      (∀ i j : Fin n, ‖(Xᴴ * X) i j‖ = if i = j then 1 else α) ∧
      X * Xᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := Iff.rfl

/-- Bridge connecting the paper's `IsComplexETF` predicate to `Matrix.IsETF` from
`PaperLib.Analysis.EquiangularTightFrame.Basic`. -/
theorem isComplexETF_iff_exists_isETF {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℂ) :
    IsComplexETF X ↔ ∃ α β : ℝ, 0 < α ∧ Matrix.IsETF X β 1 α := by
  refine ⟨fun ⟨α, β, hα, hβ, hgram, htight⟩ ↦ ?_, fun ⟨α, β, hα, hETF⟩ ↦ ?_⟩
  · refine ⟨α, β, hα, ⟨hβ, htight⟩, ?_⟩
    rw [Matrix.isEquiangular_iff_norm_inner_eq_ite]
    refine ⟨zero_lt_one, hα.le, fun j k ↦ ?_⟩
    rw [Matrix.inner_frameCol_eq_conjTranspose_mul]
    exact hgram j k
  · refine ⟨α, β, hα, hETF.isTightFrameMatrix.1, fun j k ↦ ?_, hETF.isTightFrameMatrix.2⟩
    have hite := (Matrix.isEquiangular_iff_norm_inner_eq_ite.mp hETF.isEquiangular).2.2 j k
    rwa [Matrix.inner_frameCol_eq_conjTranspose_mul] at hite

/-- Switching equivalence preserves `IsComplexETF`. -/
theorem isComplexETF_of_isSwitchingEquivalent {d n : ℕ} {X Y : Matrix (Fin d) (Fin n) ℂ}
    (h : Matrix.IsSwitchingEquivalent X Y) (hX : IsComplexETF X) : IsComplexETF Y := by
  rw [isComplexETF_iff_exists_isETF] at hX ⊢
  obtain ⟨α, β, hα, hETF⟩ := hX
  exact ⟨α, β, hα, h.isETF hETF⟩

end ComplexETF

/-! ### Complex Unit Norm Tight Frames and Trace-Cycling Parameter Identities -/

section TraceCycling

/-- A complex `d × n` matrix `X` is a complex unit norm tight frame if every column has unit
Euclidean norm and `X * Xᴴ = ((n / d : ℝ) : ℂ) • 1`. -/
def IsComplexUNTF {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℂ) : Prop :=
  (∀ j : Fin n, ‖Matrix.frameCol X j‖ = 1) ∧
    X * Xᴴ = (((n : ℝ) / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Definitional expansion of `IsComplexUNTF`. -/
theorem isComplexUNTF_def {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℂ) :
    IsComplexUNTF X = ((∀ j : Fin n, ‖Matrix.frameCol X j‖ = 1) ∧
      X * Xᴴ = (((n : ℝ) / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := rfl

/-- Characterization of `IsComplexUNTF`. -/
@[simp, grind =]
theorem isComplexUNTF_iff {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℂ} :
    IsComplexUNTF X ↔ (∀ j : Fin n, ‖Matrix.frameCol X j‖ = 1) ∧
      X * Xᴴ = (((n : ℝ) / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := Iff.rfl

/-- A `d × n` complex UNTF with `0 < d` and `0 < n` is a tight frame matrix with bound
`(n : ℝ) / d`. -/
theorem IsComplexUNTF.isTightFrameMatrix {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℂ}
    (hX : IsComplexUNTF X) (hd : 0 < d) (hn : 0 < n) :
    Matrix.IsTightFrameMatrix X ((n : ℝ) / d) :=
  ⟨div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd), hX.2⟩

/-- Trace-cycling tight-frame constant for a complex ETF with `0 < d`: `β = n / d`, forcing
`0 < n` and `d ≤ n`. -/
theorem isComplexETF_tightBound_eq {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ}
    (hd : 0 < d) (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(Xᴴ * X) i j‖ = if i = j then 1 else α)
    (htight : X * Xᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    β = (n : ℝ) / d ∧ 0 < n ∧ d ≤ n := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hETF : Matrix.IsETF X β 1 α := by
    refine ⟨⟨hβ, htight⟩, Matrix.isEquiangular_iff_norm_inner_eq_ite.mpr ⟨zero_lt_one, hα.le, ?_⟩⟩
    intro j k
    rw [Matrix.inner_frameCol_eq_conjTranspose_mul]
    exact hgram j k
  have htr := hETF.card_mul_bound_eq_card_mul_sq_norm
  simp only [Fintype.card_fin, mul_one] at htr
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hβ_eq : β = (n : ℝ) / d := eq_div_of_mul_eq hd_pos.ne' (by linarith)
  have hle : d ≤ n := by simpa using hETF.card_le_card
  exact ⟨hβ_eq, lt_of_lt_of_le hd hle, hle⟩

/-- Welch coherence identity for a complex ETF with `0 < d` and `1 < n`:
`α ^ 2 = (n - d) / (d * (n - 1))`, `α = √((n - d) / (d * (n - 1)))`, and `d < n`. -/
theorem isComplexETF_coherence_sq_eq {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ}
    (hd : 0 < d) (hn : 1 < n) (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(Xᴴ * X) i j‖ = if i = j then 1 else α)
    (htight : X * Xᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    α ^ 2 = ((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1)) ∧
      α = Real.sqrt (((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1))) ∧ d < n := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hETF : Matrix.IsETF X β 1 α := by
    refine ⟨⟨hβ, htight⟩, Matrix.isEquiangular_iff_norm_inner_eq_ite.mpr ⟨zero_lt_one, hα.le, ?_⟩⟩
    intro j k
    rw [Matrix.inner_frameCol_eq_conjTranspose_mul]
    exact hgram j k
  have hsq := hETF.coherence_sq_eq (by simpa using hn)
  simp only [Fintype.card_fin, one_pow, one_mul] at hsq
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hnum_pos : (0 : ℝ) < (n : ℝ) - d := by
    have hmul : α ^ 2 * ((d : ℝ) * ((n : ℝ) - 1)) = (n : ℝ) - d := by
      exact (eq_div_iff (mul_pos hd_pos hn1_pos).ne').mp hsq
    nlinarith [sq_pos_of_pos hα, mul_pos hd_pos hn1_pos]
  have hd_lt : d < n := by exact_mod_cast (sub_pos.mp hnum_pos)
  have hsqrt : α = Real.sqrt (((n : ℝ) - d) / ((d : ℝ) * ((n : ℝ) - 1))) := by
    rw [← hsq, Real.sqrt_sq hα.le]
  exact ⟨hsq, hsqrt, hd_lt⟩

/-- When `1 < d` and `1 < n`, a complex ETF has `α < 1` and
`1 - α ^ 2 = (d - 1) * n / (d * (n - 1)) > 0`. -/
theorem isComplexETF_coherence_lt_one {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℂ} {α β : ℝ}
    (hd : 1 < d) (hn : 1 < n) (hα : 0 < α) (hβ : 0 < β)
    (hgram : ∀ i j : Fin n, ‖(Xᴴ * X) i j‖ = if i = j then 1 else α)
    (htight : X * Xᴴ = (β : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    α < 1 ∧ 1 - α ^ 2 = ((d : ℝ) - 1) * n / ((d : ℝ) * ((n : ℝ) - 1)) ∧ 0 < 1 - α ^ 2 := by
  obtain ⟨hsq, _, _⟩ := isComplexETF_coherence_sq_eq (lt_trans zero_lt_one hd) hn hα hβ hgram htight
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_trans zero_lt_one hd)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hden : (d : ℝ) * ((n : ℝ) - 1) ≠ 0 := (mul_pos hd_pos hn1_pos).ne'
  have hsub : 1 - α ^ 2 = ((d : ℝ) - 1) * n / ((d : ℝ) * ((n : ℝ) - 1)) := by
    rw [hsq]
    field_simp [hden]
    ring
  have hsub_pos : 0 < 1 - α ^ 2 := by
    rw [hsub]
    exact div_pos (mul_pos hd1_pos hn_pos) (mul_pos hd_pos hn1_pos)
  have hα_lt : α < 1 := by
    nlinarith [hα]
  exact ⟨hα_lt, hsub, hsub_pos⟩

/-- Every `d × n` complex ETF with `0 < d` is a complex unit norm tight frame. -/
theorem IsComplexETF.isComplexUNTF {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℂ}
    (hX : IsComplexETF X) (hd : 0 < d) : IsComplexUNTF X := by
  obtain ⟨α, β, hα, hβ, hgram, htight⟩ := hX
  obtain ⟨hβ_eq, _, _⟩ := isComplexETF_tightBound_eq hd hα hβ hgram htight
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hjj := hgram j j
    simp only [↓reduceIte, ← Matrix.inner_frameCol_eq_conjTranspose_mul,
      inner_self_eq_norm_sq_to_K] at hjj
    have hsq : ‖Matrix.frameCol X j‖ ^ 2 = 1 := by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using hjj
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (Matrix.frameCol X j)])
  · rwa [← hβ_eq]

/-- **Gerzon bound for complex ETFs**: if `1 < d` and `X` is a `d × n` complex ETF, then
`n ≤ d ^ 2`. -/
theorem IsComplexETF.card_le_sq {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℂ}
    (hX : IsComplexETF X) (hd : 1 < d) : n ≤ d ^ 2 := by
  obtain ⟨α, β, _, hETF⟩ := (isComplexETF_iff_exists_isETF X).mp hX
  simpa using hETF.card_le_sq (by simpa using hd)

/-- **Naimark complement Gerzon bound**: if `d + 1 < n` and `X` is a `d × n` complex ETF,
then `n ≤ (n - d) ^ 2`. -/
theorem IsComplexETF.card_le_naimark_sq {d n : ℕ} {X : Matrix (Fin d) (Fin n) ℂ}
    (hX : IsComplexETF X) (hnd : d + 1 < n) : n ≤ (n - d) ^ 2 := by
  obtain ⟨α, β, _, hETF⟩ := (isComplexETF_iff_exists_isETF X).mp hX
  obtain ⟨Ψ, _, hΨ⟩ := hETF.exists_isNaimarkComplement (by simpa using (by omega : d < n))
  simpa using hΨ.card_le_sq (by simpa using (by omega : 1 < n - d))

end TraceCycling

end Papers.arxiv_2605_28738
