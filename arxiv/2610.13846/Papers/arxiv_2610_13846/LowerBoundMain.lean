module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Drnovšek, Damjana Kokol Bukovšek,
   Nik Stopar, "On diagonal sections of Markov products of copulas", arXiv:2610.13846,
   https://arxiv.org/abs/2610.13846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13846.LowerBound

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases

/-!
# Diagonal Lower Bound for Copulas in the Range of $\Psi$ (Part 2)

This module formalizes the second part of Section 5 (`\label{sec:lower}`,
`Diagonal_sections_of_Markov_products.tex:649-747`) of `arXiv:2610.13846` (*On diagonal sections
of Markov products of copulas* by Roman Drnovšek, Damjana Kokol Bukovšek, and Nik Stopar):

1. Proposition `\ref{prop:real_spodnja2}` (`exists_checkerboard_psi_lower_left_of_lt`,
   `exists_checkerboard_psi_lower_left_eq`, and `exists_checkerboard_psi_lower_left`),
   constructing a checkerboard copula `A = Ψ(A₁)` attaining the lower bound on `[0, a]` via
   survival duality (`psi_survival`).
2. Theorem `\ref{thm:main_lower}` (`diagSection_ge_sq_attained_indep`,
   `diagSection_ge_lowerDiagBound`, `exists_checkerboard_psi_attains_lowerDiagBound`, and
   `main_lower_bound`), establishing the global constrained lower bound for `C = Ψ(C₁)` and its
   pointwise attainment by checkerboard copulas in the range of `Ψ` (cleanly correcting the
   typo `A(a,a)=a^2` to `C(a,a)=a^2`).
3. Geometric tangency and uniqueness of the quadratic branches `lowerRightQuad` and
   `lowerLeftQuad` (Remark at `Diagonal_sections_of_Markov_products.tex:712-718`).
4. Simultaneous attainment on `[a, 1]` and `[0, a]`, global attainment for `d = a²` and `d = a`,
   and global non-existence for `a² < d < a` via a Bhatia–Davis variance bound on `∂₁ C₁(·, a)`
   (Remark at `Diagonal_sections_of_Markov_products.tex:720-723`).
5. Example `\ref{ex:lower}` (`example_lower_bound`, `example_lower_copula_right`, and
   `example_lower_copula_left`) for `a = 2 / 5` and `d = 8 / 25`, matching Figure `\ref{fig:lower}`.

## Main declarations

* `Papers.arxiv_2610_13846.exists_checkerboard_psi_lower_left_of_lt`,
  `Papers.arxiv_2610_13846.exists_checkerboard_psi_lower_left_eq`,
  `Papers.arxiv_2610_13846.exists_checkerboard_psi_lower_left`: Proposition
  `\ref{prop:real_spodnja2}`.
* `Papers.arxiv_2610_13846.lowerDiagBound_of_eq_sq`,
  `Papers.arxiv_2610_13846.diagSection_ge_sq_attained_indep`,
  `Papers.arxiv_2610_13846.diagSection_ge_lowerDiagBound`,
  `Papers.arxiv_2610_13846.exists_checkerboard_psi_attains_lowerDiagBound`,
  `Papers.arxiv_2610_13846.main_lower_bound`: Theorem `\ref{thm:main_lower}`.
* `Papers.arxiv_2610_13846.lowerRightQuad`,
  `Papers.arxiv_2610_13846.lowerRightQuad_unique_tangent`,
  `Papers.arxiv_2610_13846.lowerLeftQuad`,
  `Papers.arxiv_2610_13846.lowerLeftQuad_unique_tangent`:
  tangency and quadratic uniqueness remark (`L712-718`).
* `Papers.arxiv_2610_13846.exists_psi_eqOn_lowerDiagBound_Ici`,
  `Papers.arxiv_2610_13846.exists_psi_eqOn_lowerDiagBound_Iic`,
  `Papers.arxiv_2610_13846.exists_psi_eq_lowerDiagBound_of_eq_sq`,
  `Papers.arxiv_2610_13846.exists_psi_eq_lowerDiagBound_of_eq`,
  `Papers.arxiv_2610_13846.not_exists_psi_eq_lowerDiagBound`,
  `Papers.arxiv_2610_13846.exists_psi_eq_lowerDiagBound_iff`: simultaneous attainment and
  impossibility remark (`L720-723`).
* `Papers.arxiv_2610_13846.example_lower_bound`,
  `Papers.arxiv_2610_13846.example_lower_copula_right`,
  `Papers.arxiv_2610_13846.example_lower_copula_left`: Example `\ref{ex:lower}`.

## Source correspondence

* Proposition `\ref{prop:real_spodnja2}` (`Diagonal_sections_of_Markov_products.tex:649-690`):
  `exists_checkerboard_psi_lower_left_of_lt`, `exists_checkerboard_psi_lower_left_eq`,
  `exists_checkerboard_psi_lower_left`.
* Theorem `\ref{thm:main_lower}` (`Diagonal_sections_of_Markov_products.tex:694-709`):
  `diagSection_ge_sq_attained_indep`, `diagSection_ge_lowerDiagBound`,
  `exists_checkerboard_psi_attains_lowerDiagBound`, `main_lower_bound`.
* Quadratic tangency remark (`Diagonal_sections_of_Markov_products.tex:712-718`):
  `lowerRightQuad`, `lowerRightQuad_unique_tangent`, `lowerLeftQuad`,
  `lowerLeftQuad_unique_tangent`.
* Simultaneous and global attainment remark (`Diagonal_sections_of_Markov_products.tex:720-723`):
  `exists_psi_eqOn_lowerDiagBound_Ici`, `exists_psi_eqOn_lowerDiagBound_Iic`,
  `exists_psi_eq_lowerDiagBound_of_eq_sq`, `exists_psi_eq_lowerDiagBound_of_eq`,
  `not_exists_psi_eq_lowerDiagBound`, `exists_psi_eq_lowerDiagBound_iff`.
* Example `\ref{ex:lower}` (`Diagonal_sections_of_Markov_products.tex:727-747`) and Figure
  `\ref{fig:lower}` (`749-829`): `example_lower_bound`, `example_lower_copula_right`,
  `example_lower_copula_left`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2610_13846

/-! ### 1. Sharpness on `[0, a]` (`\ref{prop:real_spodnja2}`) -/

section RealizabilityLeft

/-- **Proposition `\ref{prop:real_spodnja2}` (`d < a` case)**: for `a ∈ (0, 1)` and
`a² < d < a`, with `a** = (a - d) / (1 - a) ∈ (0, a)`, there exist a `3`-piece symmetric
checkerboard copula `A` on `Q × Q` with grid points `{0, a**, a, 1}` and a checkerboard copula
`A₁` on `P × Q` such that `A = Ψ(A₁)` and `A(u, u)` attains the `3`-piece lower-left formula on
`[0, a**]`, `[a**, a]`, and `[a, 1]`. -/
theorem exists_checkerboard_psi_lower_left_of_lt {a : unitInterval} (_ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) {d : ℝ} (hd_gt : (a : ℝ) ^ 2 < d) (hd_lt : d < a) :
    ∃ (Q : StrictUnitPartition 3) (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      (Q.pts 1 : ℝ) = ((a : ℝ) - d) / (1 - a) ∧ (Q.pts 2 : ℝ) = a ∧
      IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
        (∀ u : unitInterval, (u : ℝ) ≤ ((a : ℝ) - d) / (1 - a) → A u u = (u : ℝ) ^ 2) ∧
        (∀ u : unitInterval, ((a : ℝ) - d) / (1 - a) ≤ (u : ℝ) → (u : ℝ) ≤ a →
          A u u = (d + 1 - 2 * (a : ℝ)) / (d - (a : ℝ) ^ 2) * ((u : ℝ) - a) ^ 2 +
            2 * ((u : ℝ) - a) + d) ∧
        (∀ u : unitInterval, (a : ℝ) ≤ u →
          A u u = (d + 1 - 2 * (a : ℝ)) / (1 - (a : ℝ)) ^ 2 * ((u : ℝ) - a) ^ 2 +
            2 * ((a : ℝ) - d) / (1 - (a : ℝ)) * ((u : ℝ) - a) + d) := by
  let aHat : unitInterval := unitInterval.symm a
  have haHat0 : 0 < (aHat : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    exact sub_pos.mpr ha1
  let dHat : ℝ := 1 - 2 * (a : ℝ) + d
  have hdHat_gt : (aHat : ℝ) ^ 2 < dHat := by
    rw [unitInterval.coe_symm_eq]
    have hsq : (1 - (a : ℝ)) ^ 2 = 1 - 2 * a + a ^ 2 := by ring
    linarith
  have hdHat_lt : dHat < aHat := by
    rw [unitInterval.coe_symm_eq]
    linarith
  obtain ⟨QHat, m, PHat, B, B₁, hQ1, hQ2, hB, hB₁, hB_psi, hB0, hB1, hB2⟩ :=
    exists_checkerboard_psi_lower_right_of_lt haHat0 hdHat_gt hdHat_lt
  have h1a : 1 - (a : ℝ) ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have hda : d - (a : ℝ) ^ 2 ≠ 0 := sub_ne_zero.mpr hd_gt.ne'
  have hQ1_val : (QHat.pts 1 : ℝ) = 1 - a := by
    rw [hQ1, unitInterval.coe_symm_eq]
  have hQ2_val : (QHat.pts 2 : ℝ) = (1 - 2 * (a : ℝ) + d) / (1 - a) := by
    rw [hQ2, unitInterval.coe_symm_eq]
  refine ⟨QHat.rev, m, PHat.rev, B.survival, B₁.survival, ?_, ?_, hB.survival, hB₁.survival,
    by rw [hB_psi, psi_survival], fun u hu ↦ ?_, fun u hu1 hu2 ↦ ?_, fun u hu ↦ ?_⟩
  · have hrev1 : (1 : Fin 4).rev = 2 := rfl
    rw [QHat.pts_rev, hrev1, unitInterval.coe_symm_eq, hQ2_val]
    field_simp [h1a]
    ring
  · have hrev2 : (2 : Fin 4).rev = 1 := rfl
    rw [QHat.pts_rev, hrev2, unitInterval.coe_symm_eq, hQ1_val]
    ring
  · let v : unitInterval := unitInterval.symm u
    have hv : dHat / (aHat : ℝ) ≤ v := by
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      dsimp only [dHat]
      have hsub : (1 - 2 * (a : ℝ) + d) / (1 - a) = 1 - (a - d) / (1 - a) := by
        field_simp [h1a]; ring
      rw [hsub]
      linarith
    rw [Copula.survival_apply]
    change (u : ℝ) + u - 1 + B v v = (u : ℝ) ^ 2
    rw [hB2 v hv, unitInterval.coe_symm_eq]
    ring
  · let v : unitInterval := unitInterval.symm u
    have hv1 : (aHat : ℝ) ≤ v := by
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      linarith
    have hv2 : (v : ℝ) ≤ dHat / (aHat : ℝ) := by
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      dsimp only [dHat]
      have hsub : (1 - 2 * (a : ℝ) + d) / (1 - a) = 1 - (a - d) / (1 - a) := by
        field_simp [h1a]; ring
      rw [hsub]
      linarith
    rw [Copula.survival_apply]
    change (u : ℝ) + u - 1 + B v v = _
    rw [hB1 v hv1 hv2, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    have hden : dHat - (1 - (a : ℝ)) ^ 2 = d - (a : ℝ) ^ 2 := by
      dsimp only [dHat]; ring
    have hdiff : 1 - (u : ℝ) - (1 - (a : ℝ)) = -((u : ℝ) - a) := by ring
    rw [hden, hdiff, neg_sq]
    dsimp only [dHat]
    ring
  · let v : unitInterval := unitInterval.symm u
    have hv : (v : ℝ) ≤ aHat := by
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      linarith
    rw [Copula.survival_apply]
    change (u : ℝ) + u - 1 + B v v = _
    rw [hB0 v hv, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    dsimp only [dHat]
    field_simp [h1a]
    ring

/-- **Proposition `\ref{prop:real_spodnja2}` (`d = a` case)**: for `a ∈ (0, 1)`, with `2`-piece
partition `Q = StrictUnitPartition.two a ha0 ha1` (`{0, a, 1}`), there exist a symmetric
checkerboard copula `A` on `Q × Q` and a checkerboard copula `A₁` on `P × Q` such that
`A = Ψ(A₁)` and `A(u, u)` equals `(1 / a)(u - a)² + 2u - a` on `[0, a]` and
`(1 / (1 - a))(u - a)² + a` on `[a, 1]`. -/
theorem exists_checkerboard_psi_lower_left_eq {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) :
    ∃ (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      IsCheckerboardOn A (StrictUnitPartition.two a ha0 ha1)
        (StrictUnitPartition.two a ha0 ha1) ∧
        IsCheckerboardOn A₁ P (StrictUnitPartition.two a ha0 ha1) ∧ A = A₁.psi ∧
        (∀ u : unitInterval, (u : ℝ) ≤ a →
          A u u = 1 / (a : ℝ) * ((u : ℝ) - a) ^ 2 + 2 * (u : ℝ) - a) ∧
        (∀ u : unitInterval, (a : ℝ) ≤ u →
          A u u = 1 / (1 - (a : ℝ)) * ((u : ℝ) - a) ^ 2 + a) := by
  let aHat : unitInterval := unitInterval.symm a
  have haHat0 : 0 < (aHat : ℝ) := by
    rw [unitInterval.coe_symm_eq]
    exact sub_pos.mpr ha1
  have haHat1 : (aHat : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]
    linarith
  obtain ⟨m, PHat, B, B₁, hB, hB₁, hB_psi, hB0, hB1⟩ :=
    exists_checkerboard_psi_lower_right_eq haHat0 haHat1
  have hQ_rev : (StrictUnitPartition.two aHat haHat0 haHat1).rev =
      StrictUnitPartition.two a ha0 ha1 := by
    apply StrictUnitPartition.toUnitPartition_injective
    rw [StrictUnitPartition.toUnitPartition_rev, StrictUnitPartition.toUnitPartition_two,
      StrictUnitPartition.toUnitPartition_two, UnitPartition.rev_two, unitInterval.symm_symm]
  have hA : IsCheckerboardOn B.survival (StrictUnitPartition.two a ha0 ha1)
      (StrictUnitPartition.two a ha0 ha1) := by
    rw [← hQ_rev]
    exact hB.survival
  have hA₁ : IsCheckerboardOn B₁.survival PHat.rev (StrictUnitPartition.two a ha0 ha1) := by
    rw [← hQ_rev]
    exact hB₁.survival
  have h1a : 1 - (a : ℝ) ≠ 0 := sub_ne_zero.mpr ha1.ne'
  refine ⟨m, PHat.rev, B.survival, B₁.survival, hA, hA₁, by rw [hB_psi, psi_survival],
    fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · let v : unitInterval := unitInterval.symm u
    have hv : (aHat : ℝ) ≤ v := by
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      linarith
    rw [Copula.survival_apply]
    change (u : ℝ) + u - 1 + B v v = _
    rw [hB1 v hv, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    have hsub : 1 - (1 - (a : ℝ)) = a := by ring
    have hdiff : 1 - (u : ℝ) - (1 - (a : ℝ)) = -((u : ℝ) - a) := by ring
    rw [hsub, hdiff, neg_sq]
    ring
  · let v : unitInterval := unitInterval.symm u
    have hv : (v : ℝ) ≤ aHat := by
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      linarith
    rw [Copula.survival_apply]
    change (u : ℝ) + u - 1 + B v v = _
    rw [hB0 v hv, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
    field_simp [h1a]
    ring

/-- **Proposition `\ref{prop:real_spodnja2}`**: for any `a ∈ (0, 1)` and `d ∈ (a², a]`, there
exist a checkerboard copula `A` on a symmetric mesh `Q × Q` and a checkerboard copula `A₁` on
`P × Q` such that `A = Ψ(A₁)` and `A(u, u)` attains `lowerDiagBound a d u` on `[0, a]`. -/
theorem exists_checkerboard_psi_lower_left {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) {d : ℝ} (hd_gt : (a : ℝ) ^ 2 < d) (hd_le : d ≤ a) :
    ∃ (n : ℕ) (Q : StrictUnitPartition n) (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
        (∀ u : unitInterval, (u : ℝ) ≤ a → A u u = lowerDiagBound (a : ℝ) d u) ∧
        (∀ u : unitInterval, (a : ℝ) ≤ u →
          A u u = (d + 1 - 2 * (a : ℝ)) / (1 - (a : ℝ)) ^ 2 * ((u : ℝ) - a) ^ 2 +
            2 * ((a : ℝ) - d) / (1 - (a : ℝ)) * ((u : ℝ) - a) + d) := by
  rcases lt_or_eq_of_le hd_le with hd_lt | rfl
  · obtain ⟨Q, m, P, A, A₁, _, _, hA, hA₁, hA_psi, h0, h1, h2⟩ :=
      exists_checkerboard_psi_lower_left_of_lt ha0 ha1 hd_gt hd_lt
    refine ⟨3, Q, m, P, A, A₁, hA, hA₁, hA_psi, fun u hu ↦ ?_, h2⟩
    rcases lt_or_ge (u : ℝ) (((a : ℝ) - d) / (1 - a)) with hu_ss | hu_ss
    · rw [lowerDiagBound_of_le_left ha1 hd_gt.le hu_ss]
      exact h0 u hu_ss.le
    · rw [lowerDiagBound_of_mem_left hu_ss hu]
      exact h1 u hu_ss hu
  · obtain ⟨m, P, A, A₁, hA, hA₁, hA_psi, h0, h1⟩ :=
      exists_checkerboard_psi_lower_left_eq ha0 ha1
    have h1a : 1 - (a : ℝ) ≠ 0 := sub_ne_zero.mpr ha1.ne'
    have hsub : (a : ℝ) - (a : ℝ) ^ 2 ≠ 0 := by
      rw [show (a : ℝ) - (a : ℝ) ^ 2 = (a : ℝ) * (1 - a) by ring]
      exact mul_ne_zero ha0.ne' h1a
    refine ⟨2, StrictUnitPartition.two a ha0 ha1, m, P, A, A₁, hA, hA₁, hA_psi,
      fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · have hu_ss : ((a : ℝ) - a) / (1 - a) ≤ u := by
        rw [sub_self, zero_div]
        exact unitInterval.nonneg u
      rw [lowerDiagBound_of_mem_left hu_ss hu, h0 u hu]
      field_simp [ha0.ne', hsub]
      ring
    · rw [h1 u hu]
      field_simp [h1a]
      ring

end RealizabilityLeft

/-! ### 2. Main Lower Bound Theorem (`\ref{thm:main_lower}`) -/

section MainLowerBound

/-- When `d = a²` and `a ∉ {0, 1}`, `lowerDiagBound a (a²) u` collapses to `u²` everywhere. -/
theorem lowerDiagBound_of_eq_sq {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (u : ℝ) :
    lowerDiagBound a (a ^ 2) u = u ^ 2 := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hss : (a - a ^ 2) / (1 - a) = a := by
    field_simp [h1a]
  have hst : a ^ 2 / a = a := by
    field_simp [ha0]
  rw [lowerDiagBound_apply, hss, hst]
  split_ifs with h1
  · have hua : u = a := le_antisymm h1.2 h1.1
    subst hua
    ring
  · rfl

/-- **Theorem `\ref{thm:main_lower}` (`d = a²` case)**: if `C = Ψ(C₁)` and `C(a, a) = a²`, then
`C(u, u) ≥ u²` for all `u ∈ [0, 1]`, `lowerDiagBound a (C a a)` equals `u ↦ u²`, and the bound
is attained everywhere by the checkerboard copula `Copula.indep = Ψ(Copula.indep)`. -/
theorem diagSection_ge_sq_attained_indep {C C₁ : Copula} (hC : C = C₁.psi)
    {a : unitInterval} (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1)
    (ha : C a a = (a : ℝ) ^ 2) :
    (∀ u : unitInterval, (u : ℝ) ^ 2 ≤ C u u) ∧
      (∀ u : ℝ, lowerDiagBound (a : ℝ) (C a a) u = u ^ 2) ∧
      (∃ (n : ℕ) (Q : StrictUnitPartition n) (m : ℕ) (P : StrictUnitPartition m)
        (A A₁ : Copula),
        IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
          A a a = (a : ℝ) ^ 2 ∧ ∀ u : unitInterval, A u u = (u : ℝ) ^ 2) := by
  let Q : StrictUnitPartition 2 := StrictUnitPartition.two a ha0 ha1
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, 2, Q, 2, Q, Copula.indep, Copula.indep,
    isCheckerboardOn_indep Q Q, isCheckerboardOn_indep Q Q, Copula.psi_indep.symm,
    by simp [Copula.indep_apply, sq], fun u ↦ by simp [Copula.indep_apply, sq]⟩
  · simpa only [hC, Copula.diagSection_apply] using C₁.sq_le_diagSection_psi u
  · rw [ha]
    exact lowerDiagBound_of_eq_sq ha0.ne' ha1.ne u

/-- **Theorem `\ref{thm:main_lower}` (global lower inequality)**: if `C = Ψ(C₁)`, `a ∈ (0, 1)`,
and `a² < C(a, a)`, then `lowerDiagBound a (C a a) u ≤ C(u, u)` for every `u ∈ [0, 1]`. -/
theorem diagSection_ge_lowerDiagBound {C C₁ : Copula} (hC : C = C₁.psi)
    {a : unitInterval} (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1)
    (hd : (a : ℝ) ^ 2 < C a a) (u : unitInterval) :
    lowerDiagBound (a : ℝ) (C a a) (u : ℝ) ≤ C u u := by
  set d : ℝ := C a a
  rcases lt_or_ge (u : ℝ) (((a : ℝ) - d) / (1 - a)) with hu_ss | hu_ss
  · rw [lowerDiagBound_of_le_left ha1 hd.le hu_ss]
    simpa only [hC, Copula.diagSection_apply] using C₁.sq_le_diagSection_psi u
  · rcases le_or_gt (u : ℝ) a with hua | hau
    · rw [lowerDiagBound_of_mem_left hu_ss hua]
      exact diagSection_ge_of_mem_left hC ha0 ha1 hd hu_ss hua
    · rcases le_or_gt (u : ℝ) (d / a) with hu_st | hu_st
      · rw [lowerDiagBound_of_mem_right hau.le hu_st]
        exact diagSection_ge_of_mem_right hC ha0 ha1 hd hau.le hu_st
      · rw [lowerDiagBound_of_ge_right ha0 hd.le hu_st]
        simpa only [hC, Copula.diagSection_apply] using C₁.sq_le_diagSection_psi u

/-- For any `a ∈ (0, 1)`, `d ∈ (a², a]`, and `u ∈ [0, 1]`, there exists a checkerboard copula
`A = Ψ(A₁)` (with `A₁` checkerboard) satisfying `A(a, a) = d` and `A(u, u) = lowerDiagBound a d u`.
-/
theorem exists_checkerboard_psi_attains_lowerDiagBound {a : unitInterval}
    (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1) {d : ℝ} (hd_gt : (a : ℝ) ^ 2 < d)
    (hd_le : d ≤ a) (u : unitInterval) :
    ∃ (n : ℕ) (Q : StrictUnitPartition n) (m : ℕ) (P : StrictUnitPartition m)
      (A A₁ : Copula),
      IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
        A a a = d ∧ A u u = lowerDiagBound (a : ℝ) d u := by
  rcases le_total (u : ℝ) a with hua | hau
  · obtain ⟨n, Q, m, P, A, A₁, hA, hA₁, hA_psi, hleft, _⟩ :=
      exists_checkerboard_psi_lower_left ha0 ha1 hd_gt hd_le
    refine ⟨n, Q, m, P, A, A₁, hA, hA₁, hA_psi, ?_, hleft u hua⟩
    rw [hleft a le_rfl, lowerDiagBound_self ha1 hd_gt.le]
  · obtain ⟨n, Q, m, P, A, A₁, hA, hA₁, hA_psi, _, hright⟩ :=
      exists_checkerboard_psi_lower_right ha0 ha1 hd_gt hd_le
    refine ⟨n, Q, m, P, A, A₁, hA, hA₁, hA_psi, ?_, hright u hau⟩
    rw [hright a le_rfl, lowerDiagBound_self ha1 hd_gt.le]

/-- **Theorem `\ref{thm:main_lower}` (`a² < C(a, a)` case)**: for any copula `C = Ψ(C₁)` with
`a ∈ (0, 1)` and `d = C(a, a) > a²`, `C(u, u) ≥ lowerDiagBound a d u` for all `u ∈ [0, 1]`, and
every point on the lower bound is attained by a checkerboard copula `A = Ψ(A₁)` (with `A₁`
checkerboard) satisfying `A(a, a) = d`. -/
theorem main_lower_bound {C C₁ : Copula} (hC : C = C₁.psi) {a : unitInterval}
    (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1) (hd : (a : ℝ) ^ 2 < C a a) :
    (∀ u : unitInterval, lowerDiagBound (a : ℝ) (C a a) (u : ℝ) ≤ C u u) ∧
      (∀ u : unitInterval,
        ∃ (n : ℕ) (Q : StrictUnitPartition n) (m : ℕ) (P : StrictUnitPartition m)
          (A A₁ : Copula),
          IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
            A a a = C a a ∧ A u u = lowerDiagBound (a : ℝ) (C a a) u) :=
  ⟨diagSection_ge_lowerDiagBound hC ha0 ha1 hd, fun u ↦
    exists_checkerboard_psi_attains_lowerDiagBound ha0 ha1 hd (C.le_left a a) u⟩

/-- Unconditional form of Theorem `\ref{thm:main_lower}` valid for every copula `C₁` and every
`a ∈ (0, 1)`. -/
theorem psi_ge_lowerDiagBound (C₁ : Copula) {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) (u : unitInterval) :
    lowerDiagBound (a : ℝ) (C₁.psi a a) (u : ℝ) ≤ C₁.psi u u := by
  have hsq : (a : ℝ) ^ 2 ≤ C₁.psi a a := by
    simpa only [Copula.diagSection_apply] using C₁.sq_le_diagSection_psi a
  rcases eq_or_lt_of_le hsq with heq | hlt
  · rw [← heq, lowerDiagBound_of_eq_sq ha0.ne' ha1.ne]
    simpa only [Copula.diagSection_apply] using C₁.sq_le_diagSection_psi u
  · exact diagSection_ge_lowerDiagBound rfl ha0 ha1 hlt u

end MainLowerBound

/-! ### 3. Quadratic Tangency and Uniqueness (`Diagonal_sections_of_Markov_products.tex:712-718`)
-/

section QuadraticTangency

/-- The right quadratic branch `r(u) = d / (d - a²) * (u - a)² + d` of `lowerDiagBound`. -/
def lowerRightQuad (a d u : ℝ) : ℝ :=
  d / (d - a ^ 2) * (u - a) ^ 2 + d

/-- Unapplied definitional unfolding of `lowerRightQuad`. -/
theorem lowerRightQuad_def :
    lowerRightQuad = fun a d u ↦ d / (d - a ^ 2) * (u - a) ^ 2 + d := (rfl)

/-- Pointwise evaluation of `lowerRightQuad`. -/
@[simp, grind =]
theorem lowerRightQuad_apply (a d u : ℝ) :
    lowerRightQuad a d u = d / (d - a ^ 2) * (u - a) ^ 2 + d := (rfl)

/-- Value of `lowerRightQuad` at `u = a`. -/
theorem lowerRightQuad_at_self (a d : ℝ) : lowerRightQuad a d a = d := by
  simp

private lemma hasDerivAt_centeredQuad (a c₂ c₁ c₀ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₂ * (t - a) ^ 2 + c₁ * (t - a) + c₀)
      (2 * c₂ * (x - a) + c₁) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2) (2 * (x - a)) x := by
    have hpow := (hasDerivAt_pow 2 (x - a)).comp x hsub
    simpa [Function.comp_def, pow_one, mul_one] using hpow
  have ht1 : HasDerivAt (fun t : ℝ ↦ c₂ * (t - a) ^ 2) (2 * c₂ * (x - a)) x := by
    simpa [mul_assoc, mul_left_comm] using hsq.const_mul c₂
  have ht2 : HasDerivAt (fun t : ℝ ↦ c₁ * (t - a)) c₁ x := by
    simpa [mul_one] using hsub.const_mul c₁
  exact (ht1.fun_add ht2).add_const c₀

/-- Derivative of `lowerRightQuad a d` at any `x : ℝ`. -/
theorem hasDerivAt_lowerRightQuad (a d x : ℝ) :
    HasDerivAt (lowerRightQuad a d) (2 * (d / (d - a ^ 2)) * (x - a)) x := by
  have heq : lowerRightQuad a d =
      fun t : ℝ ↦ d / (d - a ^ 2) * (t - a) ^ 2 + 0 * (t - a) + d := by
    ext t
    simp [lowerRightQuad_apply]
  rw [heq]
  simpa [add_zero] using hasDerivAt_centeredQuad a (d / (d - a ^ 2)) 0 d x

/-- At `u = a`, `lowerRightQuad a d` has derivative `0`. -/
theorem hasDerivAt_lowerRightQuad_self (a d : ℝ) :
    HasDerivAt (lowerRightQuad a d) 0 a := by
  simpa using hasDerivAt_lowerRightQuad a d a

/-- At `a* = d / a`, `lowerRightQuad a d` equals `(a*)²`. -/
theorem lowerRightQuad_at_star {a d : ℝ} (ha0 : a ≠ 0) (hd : d ≠ a ^ 2) :
    lowerRightQuad a d (d / a) = (d / a) ^ 2 := by
  have hda : d - a ^ 2 ≠ 0 := sub_ne_zero.mpr hd
  rw [lowerRightQuad_apply]
  field_simp [ha0, hda]
  ring

/-- At `a* = d / a`, `lowerRightQuad a d` has derivative `2 * a*` matching `u ↦ u²`. -/
theorem hasDerivAt_lowerRightQuad_star {a d : ℝ} (ha0 : a ≠ 0) (hd : d ≠ a ^ 2) :
    HasDerivAt (lowerRightQuad a d) (2 * (d / a)) (d / a) := by
  have hda : d - a ^ 2 ≠ 0 := sub_ne_zero.mpr hd
  have hval : 2 * (d / (d - a ^ 2)) * (d / a - a) = 2 * (d / a) := by
    field_simp [ha0, hda]
  rw [← hval]
  exact hasDerivAt_lowerRightQuad a d (d / a)

/-- When `0 < a` and `a² ≤ d ≤ a`, the right transition point `d / a` lies in `[a, 1]`. -/
theorem star_mem_Icc {a d : ℝ} (ha0 : 0 < a) (hd_ge : a ^ 2 ≤ d) (hd_le : d ≤ a) :
    d / a ∈ Set.Icc a 1 :=
  ⟨(le_div_iff₀ ha0).mpr (by nlinarith), (div_le_one ha0).mpr hd_le⟩

/-- **Quadratic uniqueness for `lowerRightQuad`** (Remark `L712-715`): any quadratic
`q x = c₂ * (x - a)² + c₁ * (x - a) + c₀` satisfying `q a = d`, `q' a = 0`, `q b = b²`, and
`q' b = 2b` (for `a ≠ 0` and `d ≠ a²`) forces `b = d / a` and `q = lowerRightQuad a d`. -/
theorem lowerRightQuad_unique_tangent {a d c₂ c₁ c₀ b : ℝ} (ha0 : a ≠ 0) (hd : d ≠ a ^ 2)
    (q : ℝ → ℝ) (hq : ∀ x, q x = c₂ * (x - a) ^ 2 + c₁ * (x - a) + c₀)
    (hqa : q a = d) (hq'a : HasDerivAt q 0 a)
    (hqb : q b = b ^ 2) (hq'b : HasDerivAt q (2 * b) b) :
    b = d / a ∧ ∀ x, q x = lowerRightQuad a d x := by
  have hq_fun : q = fun x ↦ c₂ * (x - a) ^ 2 + c₁ * (x - a) + c₀ := funext hq
  have hc0 : c₀ = d := by
    have h := hqa
    rw [hq a] at h
    simpa using h
  have hc1 : c₁ = 0 := by
    have hd_a := hq'a
    have hda' : HasDerivAt q (2 * c₂ * (a - a) + c₁) a := by
      rw [hq_fun]
      exact hasDerivAt_centeredQuad a c₂ c₁ c₀ a
    have heq := hd_a.unique hda'
    linarith
  have hdb : 2 * c₂ * (b - a) = 2 * b := by
    have hdb' : HasDerivAt q (2 * c₂ * (b - a) + c₁) b := by
      rw [hq_fun]
      exact hasDerivAt_centeredQuad a c₂ c₁ c₀ b
    have heq := hq'b.unique hdb'
    linarith [hc1]
  have hmul : c₂ * (b - a) = b := by linarith
  have hqb_eq : c₂ * (b - a) ^ 2 + d = b ^ 2 := by
    rw [hq b, hc0, hc1] at hqb
    linarith
  have hab : a * b = d := by
    have hsq : c₂ * (b - a) ^ 2 = (c₂ * (b - a)) * (b - a) := by ring
    rw [hsq, hmul] at hqb_eq
    linarith
  have hb_val : b = d / a := (eq_div_iff ha0).mpr (by linarith)
  have hda : d - a ^ 2 ≠ 0 := sub_ne_zero.mpr hd
  have hba_ne : b - a ≠ 0 := by
    rw [hb_val, div_sub' ha0, ← sq]
    exact div_ne_zero hda ha0
  have hc2 : c₂ = d / (d - a ^ 2) := by
    have h1 : c₂ * (b - a) = d / a := by rw [hmul, hb_val]
    have h2 : c₂ = (d / a) / (b - a) := (eq_div_iff hba_ne).mpr h1
    rw [h2, hb_val]
    field_simp [ha0, hda]
  refine ⟨hb_val, fun x ↦ ?_⟩
  rw [hq x, hc2, hc1, hc0, lowerRightQuad_apply]
  ring

/-- Standard-basis form of `lowerRightQuad_unique_tangent` for `q x = A * x² + B * x + C`. -/
theorem lowerRightQuad_unique_tangent_poly {a d A B C b : ℝ} (ha0 : a ≠ 0) (hd : d ≠ a ^ 2)
    (q : ℝ → ℝ) (hq : ∀ x, q x = A * x ^ 2 + B * x + C)
    (hqa : q a = d) (hq'a : HasDerivAt q 0 a)
    (hqb : q b = b ^ 2) (hq'b : HasDerivAt q (2 * b) b) :
    b = d / a ∧ ∀ x, q x = lowerRightQuad a d x := by
  refine lowerRightQuad_unique_tangent ha0 hd q (c₂ := A) (c₁ := 2 * A * a + B)
    (c₀ := A * a ^ 2 + B * a + C) (fun x ↦ ?_) hqa hq'a hqb hq'b
  rw [hq x]
  ring

/-- The left quadratic branch `s(u) = (d + 1 - 2a) / (d - a²) * (u - a)² + 2(u - a) + d` of
`lowerDiagBound`. -/
def lowerLeftQuad (a d u : ℝ) : ℝ :=
  (d + 1 - 2 * a) / (d - a ^ 2) * (u - a) ^ 2 + 2 * (u - a) + d

/-- Unapplied definitional unfolding of `lowerLeftQuad`. -/
theorem lowerLeftQuad_def :
    lowerLeftQuad = fun a d u ↦
      (d + 1 - 2 * a) / (d - a ^ 2) * (u - a) ^ 2 + 2 * (u - a) + d := (rfl)

/-- Pointwise evaluation of `lowerLeftQuad`. -/
@[simp, grind =]
theorem lowerLeftQuad_apply (a d u : ℝ) :
    lowerLeftQuad a d u = (d + 1 - 2 * a) / (d - a ^ 2) * (u - a) ^ 2 + 2 * (u - a) + d := (rfl)

/-- Value of `lowerLeftQuad` at `u = a`. -/
theorem lowerLeftQuad_at_self (a d : ℝ) : lowerLeftQuad a d a = d := by
  simp

/-- Derivative of `lowerLeftQuad a d` at any `x : ℝ`. -/
theorem hasDerivAt_lowerLeftQuad (a d x : ℝ) :
    HasDerivAt (lowerLeftQuad a d) (2 * ((d + 1 - 2 * a) / (d - a ^ 2)) * (x - a) + 2) x := by
  have heq : lowerLeftQuad a d =
      fun t : ℝ ↦ (d + 1 - 2 * a) / (d - a ^ 2) * (t - a) ^ 2 + 2 * (t - a) + d := by
    ext t
    simp [lowerLeftQuad_apply]
  rw [heq]
  exact hasDerivAt_centeredQuad a ((d + 1 - 2 * a) / (d - a ^ 2)) 2 d x

/-- At `u = a`, `lowerLeftQuad a d` has derivative `2`. -/
theorem hasDerivAt_lowerLeftQuad_self (a d : ℝ) :
    HasDerivAt (lowerLeftQuad a d) 2 a := by
  simpa using hasDerivAt_lowerLeftQuad a d a

/-- At `a** = (a - d) / (1 - a)`, `lowerLeftQuad a d` equals `(a**)²`. -/
theorem lowerLeftQuad_at_starStar {a d : ℝ} (ha1 : a ≠ 1) (hd : d ≠ a ^ 2) :
    lowerLeftQuad a d ((a - d) / (1 - a)) = ((a - d) / (1 - a)) ^ 2 := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hda : d - a ^ 2 ≠ 0 := sub_ne_zero.mpr hd
  rw [lowerLeftQuad_apply]
  field_simp [h1a, hda]
  ring

/-- At `a** = (a - d) / (1 - a)`, `lowerLeftQuad a d` has derivative `2 * a**` matching `u ↦ u²`.
-/
theorem hasDerivAt_lowerLeftQuad_starStar {a d : ℝ} (ha1 : a ≠ 1) (hd : d ≠ a ^ 2) :
    HasDerivAt (lowerLeftQuad a d) (2 * ((a - d) / (1 - a))) ((a - d) / (1 - a)) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hda : d - a ^ 2 ≠ 0 := sub_ne_zero.mpr hd
  have hval : 2 * ((d + 1 - 2 * a) / (d - a ^ 2)) * ((a - d) / (1 - a) - a) + 2 =
      2 * ((a - d) / (1 - a)) := by
    field_simp [h1a, hda]
    ring
  rw [← hval]
  exact hasDerivAt_lowerLeftQuad a d ((a - d) / (1 - a))

/-- When `a < 1` and `a² ≤ d ≤ a`, the left transition point `(a - d) / (1 - a)` lies in
`[0, a]`. -/
theorem starStar_mem_Icc {a d : ℝ} (ha1 : a < 1) (hd_ge : a ^ 2 ≤ d) (hd_le : d ≤ a) :
    (a - d) / (1 - a) ∈ Set.Icc 0 a := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  exact ⟨div_nonneg (sub_nonneg.mpr hd_le) h1a.le, (div_le_iff₀ h1a).mpr (by nlinarith)⟩

/-- **Quadratic uniqueness for `lowerLeftQuad`** (Remark `L715-718`): any quadratic
`q x = c₂ * (x - a)² + c₁ * (x - a) + c₀` satisfying `q a = d`, `q' a = 2`, `q b = b²`, and
`q' b = 2b` (for `a ≠ 1` and `d ≠ a²`) forces `b = (a - d) / (1 - a)` and
`q = lowerLeftQuad a d`. -/
theorem lowerLeftQuad_unique_tangent {a d c₂ c₁ c₀ b : ℝ} (ha1 : a ≠ 1) (hd : d ≠ a ^ 2)
    (q : ℝ → ℝ) (hq : ∀ x, q x = c₂ * (x - a) ^ 2 + c₁ * (x - a) + c₀)
    (hqa : q a = d) (hq'a : HasDerivAt q 2 a)
    (hqb : q b = b ^ 2) (hq'b : HasDerivAt q (2 * b) b) :
    b = (a - d) / (1 - a) ∧ ∀ x, q x = lowerLeftQuad a d x := by
  have hq_fun : q = fun x ↦ c₂ * (x - a) ^ 2 + c₁ * (x - a) + c₀ := funext hq
  have hc0 : c₀ = d := by
    have h := hqa
    rw [hq a] at h
    simpa using h
  have hc1 : c₁ = 2 := by
    have hda' : HasDerivAt q (2 * c₂ * (a - a) + c₁) a := by
      rw [hq_fun]
      exact hasDerivAt_centeredQuad a c₂ c₁ c₀ a
    have heq := hq'a.unique hda'
    linarith
  have hdb : 2 * c₂ * (b - a) + 2 = 2 * b := by
    have hdb' : HasDerivAt q (2 * c₂ * (b - a) + c₁) b := by
      rw [hq_fun]
      exact hasDerivAt_centeredQuad a c₂ c₁ c₀ b
    have heq := hq'b.unique hdb'
    linarith [hc1]
  have hmul : c₂ * (b - a) = b - 1 := by linarith
  have hqb_eq : c₂ * (b - a) ^ 2 + 2 * (b - a) + d = b ^ 2 := by
    rw [hq b, hc0, hc1] at hqb
    exact hqb
  have hab : (1 - a) * b = a - d := by
    have hsq : c₂ * (b - a) ^ 2 = (c₂ * (b - a)) * (b - a) := by ring
    rw [hsq, hmul] at hqb_eq
    linarith
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hb_val : b = (a - d) / (1 - a) := (eq_div_iff h1a).mpr (by linarith)
  have hda : d - a ^ 2 ≠ 0 := sub_ne_zero.mpr hd
  have hba_ne : b - a ≠ 0 := by
    rw [hb_val]
    have hsub : (a - d) / (1 - a) - a = -(d - a ^ 2) / (1 - a) := by
      field_simp [h1a]
      ring
    rw [hsub]
    exact div_ne_zero (neg_ne_zero.mpr hda) h1a
  have hc2 : c₂ = (d + 1 - 2 * a) / (d - a ^ 2) := by
    have h2 : c₂ = (b - 1) / (b - a) := (eq_div_iff hba_ne).mpr hmul
    have hnum : b - 1 = -((d + 1 - 2 * a) / (1 - a)) := by
      rw [hb_val]
      field_simp [h1a]
      ring
    have hden : b - a = -((d - a ^ 2) / (1 - a)) := by
      rw [hb_val]
      field_simp [h1a]
      ring
    rw [h2, hnum, hden]
    field_simp [h1a, hda]
  refine ⟨hb_val, fun x ↦ ?_⟩
  rw [hq x, hc2, hc1, hc0, lowerLeftQuad_apply]

/-- Standard-basis form of `lowerLeftQuad_unique_tangent` for `q x = A * x² + B * x + C`. -/
theorem lowerLeftQuad_unique_tangent_poly {a d A B C b : ℝ} (ha1 : a ≠ 1) (hd : d ≠ a ^ 2)
    (q : ℝ → ℝ) (hq : ∀ x, q x = A * x ^ 2 + B * x + C)
    (hqa : q a = d) (hq'a : HasDerivAt q 2 a)
    (hqb : q b = b ^ 2) (hq'b : HasDerivAt q (2 * b) b) :
    b = (a - d) / (1 - a) ∧ ∀ x, q x = lowerLeftQuad a d x := by
  refine lowerLeftQuad_unique_tangent ha1 hd q (c₂ := A) (c₁ := 2 * A * a + B)
    (c₀ := A * a ^ 2 + B * a + C) (fun x ↦ ?_) hqa hq'a hqb hq'b
  rw [hq x]
  ring

end QuadraticTangency

/-! ### 4. Simultaneous Attainment and Global Non-Existence
(`Diagonal_sections_of_Markov_products.tex:720-723`) -/

section GlobalAttainment

/-- For `a ∈ (0, 1)` and `d ∈ (a², a]`, the lower bound is attained simultaneously on `[a, 1]`
by a single checkerboard copula `A = Ψ(A₁)`. -/
theorem exists_psi_eqOn_lowerDiagBound_Ici {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) {d : ℝ} (hd_gt : (a : ℝ) ^ 2 < d) (hd_le : d ≤ a) :
    ∃ (n : ℕ) (Q : StrictUnitPartition n) (m : ℕ) (P : StrictUnitPartition m)
      (A A₁ : Copula),
      IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
        A a a = d ∧ ∀ u : unitInterval, (a : ℝ) ≤ u → A u u = lowerDiagBound (a : ℝ) d u := by
  obtain ⟨n, Q, m, P, A, A₁, hA, hA₁, hA_psi, _, hright⟩ :=
    exists_checkerboard_psi_lower_right ha0 ha1 hd_gt hd_le
  refine ⟨n, Q, m, P, A, A₁, hA, hA₁, hA_psi, ?_, hright⟩
  rw [hright a le_rfl, lowerDiagBound_self ha1 hd_gt.le]

/-- For `a ∈ (0, 1)` and `d ∈ (a², a]`, the lower bound is attained simultaneously on `[0, a]`
by a single checkerboard copula `A = Ψ(A₁)`. -/
theorem exists_psi_eqOn_lowerDiagBound_Iic {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) {d : ℝ} (hd_gt : (a : ℝ) ^ 2 < d) (hd_le : d ≤ a) :
    ∃ (n : ℕ) (Q : StrictUnitPartition n) (m : ℕ) (P : StrictUnitPartition m)
      (A A₁ : Copula),
      IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
        A a a = d ∧ ∀ u : unitInterval, (u : ℝ) ≤ a → A u u = lowerDiagBound (a : ℝ) d u := by
  obtain ⟨n, Q, m, P, A, A₁, hA, hA₁, hA_psi, hleft, _⟩ :=
    exists_checkerboard_psi_lower_left ha0 ha1 hd_gt hd_le
  refine ⟨n, Q, m, P, A, A₁, hA, hA₁, hA_psi, ?_, hleft⟩
  rw [hleft a le_rfl, lowerDiagBound_self ha1 hd_gt.le]

/-- Global attainment when `d = a²` via the product copula `Copula.indep`. -/
theorem exists_psi_eq_lowerDiagBound_of_eq_sq {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) :
    ∃ C₁ : Copula, ∀ u : unitInterval, C₁.psi u u = lowerDiagBound (a : ℝ) ((a : ℝ) ^ 2) u := by
  refine ⟨Copula.indep, fun u ↦ ?_⟩
  rw [Copula.psi_indep, Copula.indep_apply, ← sq, lowerDiagBound_of_eq_sq ha0.ne' ha1.ne]

/-- Global attainment when `d = a` via the binary ordinal sum `ordinalSumTwo a Π Π`. -/
theorem exists_psi_eq_lowerDiagBound_of_eq {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) :
    ∃ C₁ : Copula, ∀ u : unitInterval, C₁.psi u u = lowerDiagBound (a : ℝ) (a : ℝ) u := by
  refine ⟨Copula.ordinalSumTwo a Copula.indep Copula.indep, fun u ↦ ?_⟩
  rw [psi_ordinalSumTwo, Copula.psi_indep]
  have h1a : 1 - (a : ℝ) ≠ 0 := sub_ne_zero.mpr ha1.ne'
  have hsub : (a : ℝ) - (a : ℝ) ^ 2 ≠ 0 := by
    rw [show (a : ℝ) - (a : ℝ) ^ 2 = (a : ℝ) * (1 - a) by ring]
    exact mul_ne_zero ha0.ne' h1a
  rcases le_total u a with hua | hau
  · have hu_ss : ((a : ℝ) - a) / (1 - a) ≤ u := by
      rw [sub_self, zero_div]
      exact unitInterval.nonneg u
    rw [lowerDiagBound_of_mem_left hu_ss hua,
      Copula.ordinalSumTwo_apply_of_le a Copula.indep Copula.indep hua hua ha0]
    simp only [Copula.indep_apply]
    field_simp [ha0.ne', hsub]
    ring
  · have hu_st : (u : ℝ) ≤ (a : ℝ) / a := by
      rw [div_self ha0.ne']
      exact unitInterval.le_one u
    rw [lowerDiagBound_of_mem_right hau hu_st,
      Copula.ordinalSumTwo_apply_of_ge a Copula.indep Copula.indep hau hau ha1]
    simp only [Copula.indep_apply]
    field_simp [h1a, hsub]
    ring

private lemma integral_sq_firstPartial_sub (C₁ : Copula) (u : unitInterval) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (C₁.firstPartial t u - (u : ℝ)) ^ 2) =
      C₁.psi u u - (u : ℝ) ^ 2 := by
  rw [Copula.psi_apply, intervalIntegral.integral_of_le zero_le_one]
  have h1 : IntegrableOn (fun t : ℝ ↦ (C₁.firstPartial t u) ^ 2) (Set.Ioc 0 1) volume := by
    simpa only [sq] using (C₁.intervalIntegrable_firstPartial_mul C₁ 0 1 u u).1
  have h2 : IntegrableOn (fun t : ℝ ↦ 2 * (u : ℝ) * C₁.firstPartial t u) (Set.Ioc 0 1) volume :=
    (C₁.intervalIntegrable_firstPartial 0 1 u).1.const_mul (2 * (u : ℝ))
  have hle : volume (Set.Ioc (0 : ℝ) 1) < ∞ := by simp [Real.volume_Ioc]
  have h3 : IntegrableOn (fun _ : ℝ ↦ (u : ℝ) ^ 2) (Set.Ioc 0 1) volume :=
    integrableOn_const (hs := hle.ne)
  have hexp : (fun t : ℝ ↦ (C₁.firstPartial t u - (u : ℝ)) ^ 2) =
      fun t ↦ ((C₁.firstPartial t u) ^ 2 - 2 * (u : ℝ) * C₁.firstPartial t u) + (u : ℝ) ^ 2 :=
    funext fun _ ↦ by ring
  have hint_sub : Integrable (fun t : ℝ ↦ (C₁.firstPartial t u) ^ 2 -
      2 * (u : ℝ) * C₁.firstPartial t u) (volume.restrict (Set.Ioc 0 1)) := h1.sub h2
  have h_lin : (∫ t in Set.Ioc (0 : ℝ) 1, 2 * (u : ℝ) * C₁.firstPartial t u) = 2 * (u : ℝ) ^ 2 := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      C₁.intervalIntegral_firstPartial_eq_sub 0 1 u, C₁.cdf_of_one_le_left le_rfl u,
      C₁.cdf_of_nonpos_left le_rfl u, sub_zero, Set.projIcc_val]
    ring
  have h_const : (∫ _ in Set.Ioc (0 : ℝ) 1, (u : ℝ) ^ 2) = (u : ℝ) ^ 2 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_smul]
  have hsq : (fun t : ℝ ↦ C₁.firstPartial t u * C₁.firstPartial t u) =
      fun t ↦ (C₁.firstPartial t u) ^ 2 := funext fun _ ↦ (sq _).symm
  rw [hexp, integral_add hint_sub h3, integral_sub h1 h2, h_lin, h_const, hsq]
  ring

private lemma firstPartial_ae_eq_of_psi_eq_sq {C₁ : Copula} {u : unitInterval}
    (hu : C₁.psi u u = (u : ℝ) ^ 2) :
    ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), C₁.firstPartial t u = (u : ℝ) := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ (C₁.firstPartial t u) ^ 2) (Set.Ioc 0 1) volume := by
    simpa only [sq] using (C₁.intervalIntegrable_firstPartial_mul C₁ 0 1 u u).1
  have hint2 : IntegrableOn (fun t : ℝ ↦ 2 * (u : ℝ) * C₁.firstPartial t u) (Set.Ioc 0 1) volume :=
    (C₁.intervalIntegrable_firstPartial 0 1 u).1.const_mul (2 * (u : ℝ))
  have hle : volume (Set.Ioc (0 : ℝ) 1) < ∞ := by simp [Real.volume_Ioc]
  have hint3 : IntegrableOn (fun _ : ℝ ↦ (u : ℝ) ^ 2) (Set.Ioc 0 1) volume :=
    integrableOn_const (hs := hle.ne)
  have hint_sq : Integrable (fun t : ℝ ↦ (C₁.firstPartial t u - (u : ℝ)) ^ 2)
      (volume.restrict (Set.Ioc 0 1)) := by
    have hexp : (fun t : ℝ ↦ (C₁.firstPartial t u - (u : ℝ)) ^ 2) =
        fun t ↦ ((C₁.firstPartial t u) ^ 2 - 2 * (u : ℝ) * C₁.firstPartial t u) + (u : ℝ) ^ 2 :=
      funext fun _ ↦ by ring
    rw [hexp]
    exact (hint1.sub hint2).add hint3
  have hzero : (∫ t in Set.Ioc (0 : ℝ) 1, (C₁.firstPartial t u - (u : ℝ)) ^ 2) = 0 := by
    rw [integral_sq_firstPartial_sub, hu, sub_self]
  have hae :
      (fun t : ℝ ↦ (C₁.firstPartial t u - (u : ℝ)) ^ 2) =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp hzero
  filter_upwards [hae] with t ht
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht)

/-- **Impossibility of global attainment for `a² < d < a`** (Remark `L720-723`): when
`a ∈ (0, 1)` and `a² < d < a`, no copula `C₁` has `Ψ(C₁)(u, u) = lowerDiagBound a d u` for all
`u ∈ [0, 1]`. -/
theorem not_exists_psi_eq_lowerDiagBound {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) {d : ℝ} (hd1 : (a : ℝ) ^ 2 < d) (hd2 : d < a) :
    ¬ ∃ C₁ : Copula, ∀ u : unitInterval, C₁.psi u u = lowerDiagBound (a : ℝ) d u := by
  rintro ⟨C₁, hdiag⟩
  have h1a : 0 < 1 - (a : ℝ) := sub_pos.mpr ha1
  have ha_lt_star : (a : ℝ) < d / a := (lt_div_iff₀ ha0).mpr (by nlinarith)
  have hstar_lt_one : d / (a : ℝ) < 1 := (div_lt_one ha0).mpr hd2
  let aStar : unitInterval := ⟨d / a, (ha0.trans ha_lt_star).le, hstar_lt_one.le⟩
  have h0_lt_ss : 0 < ((a : ℝ) - d) / (1 - a) := div_pos (sub_pos.mpr hd2) h1a
  have hss_lt_a : ((a : ℝ) - d) / (1 - a) < a := (div_lt_iff₀ h1a).mpr (by nlinarith)
  let aStarStar : unitInterval :=
    ⟨((a : ℝ) - d) / (1 - a), h0_lt_ss.le, hss_lt_a.le.trans (unitInterval.le_one a)⟩
  have ha_le_star : a ≤ aStar := Subtype.coe_le_coe.mp ha_lt_star.le
  have hss_le_a : aStarStar ≤ a := Subtype.coe_le_coe.mp hss_lt_a.le
  have hC_a : C₁.psi a a = d := by
    rw [hdiag a, lowerDiagBound_self ha1 hd1.le]
  have hC_star : C₁.psi aStar aStar = (aStar : ℝ) ^ 2 := by
    rw [hdiag aStar]
    exact lowerDiagBound_right_at_star ha0 hd1
  have hC_ss : C₁.psi aStarStar aStarStar = (aStarStar : ℝ) ^ 2 := by
    rw [hdiag aStarStar]
    exact lowerDiagBound_left_at_starStar ha1 hd1
  have hae_star : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      C₁.firstPartial t aStar = (aStar : ℝ) := firstPartial_ae_eq_of_psi_eq_sq hC_star
  have hae_ss : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      C₁.firstPartial t aStarStar = (aStarStar : ℝ) := firstPartial_ae_eq_of_psi_eq_sq hC_ss
  have hmono_left : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      C₁.firstPartial t aStarStar ≤ C₁.firstPartial t a :=
    ae_restrict_of_ae (C₁.firstPartial_le_firstPartial_of_le hss_le_a)
  have hmono_right : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      C₁.firstPartial t a ≤ C₁.firstPartial t aStar :=
    ae_restrict_of_ae (C₁.firstPartial_le_firstPartial_of_le ha_le_star)
  have hae_bhatia : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      0 ≤ ((aStar : ℝ) - C₁.firstPartial t a) * (C₁.firstPartial t a - (aStarStar : ℝ)) := by
    filter_upwards [hae_star, hae_ss, hmono_left, hmono_right] with t hst hss hl hr
    have hlow : (aStarStar : ℝ) ≤ C₁.firstPartial t a := hss ▸ hl
    have hup : C₁.firstPartial t a ≤ (aStar : ℝ) := hst ▸ hr
    exact mul_nonneg (sub_nonneg.mpr hup) (sub_nonneg.mpr hlow)
  have hint_prod : 0 ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
      ((aStar : ℝ) - C₁.firstPartial t a) * (C₁.firstPartial t a - (aStarStar : ℝ)) :=
    integral_nonneg_of_ae hae_bhatia
  have hI1 : IntegrableOn (fun t : ℝ ↦ ((aStar : ℝ) + aStarStar) * C₁.firstPartial t a)
      (Set.Ioc 0 1) volume :=
    (C₁.intervalIntegrable_firstPartial 0 1 a).1.const_mul _
  have hI2 : IntegrableOn (fun t : ℝ ↦ (C₁.firstPartial t a) ^ 2) (Set.Ioc 0 1) volume := by
    simpa only [sq] using (C₁.intervalIntegrable_firstPartial_mul C₁ 0 1 a a).1
  have hle : volume (Set.Ioc (0 : ℝ) 1) < ∞ := by simp [Real.volume_Ioc]
  have hI3 : IntegrableOn (fun _ : ℝ ↦ (aStar : ℝ) * aStarStar) (Set.Ioc 0 1) volume :=
    integrableOn_const (hs := hle.ne)
  have hexp : (fun t : ℝ ↦
        ((aStar : ℝ) - C₁.firstPartial t a) * (C₁.firstPartial t a - (aStarStar : ℝ))) =
      fun t ↦ (((aStar : ℝ) + aStarStar) * C₁.firstPartial t a - (C₁.firstPartial t a) ^ 2) -
        (aStar : ℝ) * aStarStar :=
    funext fun _ ↦ by ring
  have hv1 : (∫ t in Set.Ioc (0 : ℝ) 1, ((aStar : ℝ) + aStarStar) * C₁.firstPartial t a) =
      ((aStar : ℝ) + aStarStar) * (a : ℝ) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      C₁.intervalIntegral_firstPartial_eq_sub 0 1 a, C₁.cdf_of_one_le_left le_rfl a,
      C₁.cdf_of_nonpos_left le_rfl a, sub_zero, Set.projIcc_val]
  have hv2 : (∫ t in Set.Ioc (0 : ℝ) 1, (C₁.firstPartial t a) ^ 2) = d := by
    have hsq : (fun t : ℝ ↦ (C₁.firstPartial t a) ^ 2) =
        fun t ↦ C₁.firstPartial t a * C₁.firstPartial t a := funext fun _ ↦ sq _
    rw [hsq, ← intervalIntegral.integral_of_le zero_le_one, ← C₁.psi_apply a a, hC_a]
  have hv3 : (∫ _ in Set.Ioc (0 : ℝ) 1, (aStar : ℝ) * aStarStar) = (aStar : ℝ) * aStarStar := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_smul]
  have hint_sub : Integrable (fun t : ℝ ↦
      ((aStar : ℝ) + aStarStar) * C₁.firstPartial t a - (C₁.firstPartial t a) ^ 2)
      (volume.restrict (Set.Ioc 0 1)) := hI1.sub hI2
  rw [hexp, integral_sub hint_sub hI3, integral_sub hI1 hI2, hv1, hv2, hv3] at hint_prod
  have hvar : d - (a : ℝ) ^ 2 ≤ ((aStar : ℝ) - a) * ((a : ℝ) - aStarStar) := by linarith
  have hprod_eq : ((aStar : ℝ) - a) * ((a : ℝ) - aStarStar) =
      (d - (a : ℝ) ^ 2) ^ 2 / ((a : ℝ) * (1 - a)) := by
    change (d / (a : ℝ) - a) * ((a : ℝ) - ((a : ℝ) - d) / (1 - a)) = _
    field_simp [ha0.ne', h1a.ne']
    ring
  rw [hprod_eq] at hvar
  have hden_pos : 0 < (a : ℝ) * (1 - a) := mul_pos ha0 h1a
  have hmul_le : (d - (a : ℝ) ^ 2) * ((a : ℝ) * (1 - a)) ≤ (d - (a : ℝ) ^ 2) ^ 2 :=
    (le_div_iff₀ hden_pos).mp hvar
  have hda_pos : 0 < d - (a : ℝ) ^ 2 := sub_pos.mpr hd1
  have hle_da : (a : ℝ) * (1 - a) ≤ d - (a : ℝ) ^ 2 := by
    nlinarith [hda_pos]
  linarith

/-- Exact characterization of global attainment in Remark `L720-723`: for `a ∈ (0, 1)` and
`d ∈ [a², a]`, there exists `C₁` with `Ψ(C₁)(u, u) = lowerDiagBound a d u` for all `u ∈ [0, 1]`
if and only if `d = a²` or `d = a`. -/
theorem exists_psi_eq_lowerDiagBound_iff {a : unitInterval} (ha0 : 0 < (a : ℝ))
    (ha1 : (a : ℝ) < 1) {d : ℝ} (hd_ge : (a : ℝ) ^ 2 ≤ d) (hd_le : d ≤ a) :
    (∃ C₁ : Copula, ∀ u : unitInterval, C₁.psi u u = lowerDiagBound (a : ℝ) d u) ↔
      d = (a : ℝ) ^ 2 ∨ d = a := by
  refine ⟨fun hex ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hd1 : (a : ℝ) ^ 2 < d := lt_of_le_of_ne hd_ge (Ne.symm hnot.1)
    have hd2 : d < a := lt_of_le_of_ne hd_le hnot.2
    exact not_exists_psi_eq_lowerDiagBound ha0 ha1 hd1 hd2 hex
  · rcases h with rfl | rfl
    · exact exists_psi_eq_lowerDiagBound_of_eq_sq ha0 ha1
    · exact exists_psi_eq_lowerDiagBound_of_eq ha0 ha1

end GlobalAttainment

/-! ### 5. Example (`\ref{ex:lower}` and Figure `\ref{fig:lower}`) -/

section ExampleLower

private lemma checkerboard_diag_eq_sum_density {n : ℕ} {A : Copula} {Q : StrictUnitPartition n}
    (hA : IsCheckerboardOn A Q Q) (u : unitInterval) :
    A u u = ∑ i : Fin n, ∑ j : Fin n,
      densityMatrix A Q Q i j *
        (Q.pieceLen i * (Q.cellCov i u : ℝ)) * (Q.pieceLen j * (Q.cellCov j u : ℝ)) := by
  rw [hA.apply_eq_sum u u]
  have hM := massMatrix_eq_diagPieceMat_mul_densityMatrix_mul_diagPieceMat hA
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij := congrFun₂ hM i j
  rw [massMatrix_apply, diagPieceMat_def, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  rw [hij]
  ring

/-- **Example `\ref{ex:lower}` (explicit bound formula)**: at `a = 2 / 5` and `d = 8 / 25`,
we have `a* = 4 / 5`, `a** = 2 / 15`, `lowerDiagBound (2 / 5) (8 / 25)` simplifies to the
explicit 3-piece quadratic spline, and any `C = Ψ(C₁)` with `C(2/5, 2/5) = 8/25` satisfies this
lower bound. -/
theorem example_lower_bound (u : unitInterval) :
    lowerDiagBound (2 / 5 : ℝ) (8 / 25) (u : ℝ) =
      (if (2 / 15 : ℝ) ≤ u ∧ (u : ℝ) ≤ 2 / 5 then
        13 / 4 * (u : ℝ) ^ 2 - 3 / 5 * u + 1 / 25
      else if (2 / 5 : ℝ) ≤ u ∧ (u : ℝ) ≤ 4 / 5 then
        2 * (u : ℝ) ^ 2 - 8 / 5 * u + 16 / 25
      else (u : ℝ) ^ 2) ∧
      (∀ C C₁ : Copula, C = C₁.psi →
        C ⟨2 / 5, by norm_num, by norm_num⟩ ⟨2 / 5, by norm_num, by norm_num⟩ = 8 / 25 →
        lowerDiagBound (2 / 5 : ℝ) (8 / 25) (u : ℝ) ≤ C u u) := by
  have hformula : lowerDiagBound (2 / 5 : ℝ) (8 / 25) (u : ℝ) =
      if (2 / 15 : ℝ) ≤ u ∧ (u : ℝ) ≤ 2 / 5 then
        13 / 4 * (u : ℝ) ^ 2 - 3 / 5 * u + 1 / 25
      else if (2 / 5 : ℝ) ≤ u ∧ (u : ℝ) ≤ 4 / 5 then
        2 * (u : ℝ) ^ 2 - 8 / 5 * u + 16 / 25
      else (u : ℝ) ^ 2 := by
    rw [lowerDiagBound_apply]
    have hss : ((2 / 5 : ℝ) - 8 / 25) / (1 - 2 / 5) = 2 / 15 := by norm_num
    have hst : (8 / 25 : ℝ) / (2 / 5) = 4 / 5 := by norm_num
    rw [hss, hst]
    split_ifs <;> ring
  refine ⟨hformula, fun C C₁ hC hCa ↦ ?_⟩
  let a : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
  have ha0 : 0 < (a : ℝ) := by norm_num [a]
  have ha1 : (a : ℝ) < 1 := by norm_num [a]
  have hd : (a : ℝ) ^ 2 < C a a := by
    rw [hCa]
    norm_num [a]
  have hle := diagSection_ge_lowerDiagBound hC ha0 ha1 hd u
  simpa only [a, hCa] using hle

/-- **Example `\ref{ex:lower}` and Figure `\ref{fig:lower}` (copula `A` attaining the bound on
`[2 / 5, 1]`)**: checkerboard copula `A = Ψ(A₁)` on `Q × Q` with splitting points
`{0, 2 / 5, 4 / 5, 1}` and density matrix `!![2, 0, 1; 0, 2, 1; 1, 1, 1]`. -/
theorem example_lower_copula_right :
    let a : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
    let aStar : unitInterval := ⟨4 / 5, by norm_num, by norm_num⟩
    let Q : StrictUnitPartition 3 :=
      StrictUnitPartition.three a aStar (by norm_num [a]) (by norm_num [a, aStar])
        (by norm_num [aStar])
    ∃ (m : ℕ) (P : StrictUnitPartition m) (A A₁ : Copula),
      IsCheckerboardOn A Q Q ∧ IsCheckerboardOn A₁ P Q ∧ A = A₁.psi ∧
        densityMatrix A Q Q = !![(2 : ℝ), 0, 1; 0, 2, 1; 1, 1, 1] ∧
        (∀ u : unitInterval, (u : ℝ) ≤ 2 / 5 → A u u = 2 * (u : ℝ) ^ 2) ∧
        (∀ u : unitInterval, 2 / 5 ≤ (u : ℝ) →
          A u u = lowerDiagBound (2 / 5 : ℝ) (8 / 25) u) := by
  intro a aStar Q
  have hpts1 : Q.pts 1 = a := by simp [Q]
  have hpts2 : Q.pts 2 = aStar := by simp [Q]
  have hlen0 : Q.pieceLen 0 = 2 / 5 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts 1 : ℝ) - Q.pts 0 = 2 / 5
    rw [hpts1, Q.pts_zero_eq, Icc.coe_zero, sub_zero]
  have hlen1 : Q.pieceLen 1 = 2 / 5 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts 2 : ℝ) - Q.pts 1 = 2 / 5
    rw [hpts1, hpts2]
    norm_num [a, aStar]
  have hlen2 : Q.pieceLen 2 = 1 / 5 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q.pts (Fin.last 3) : ℝ) - Q.pts 2 = 1 / 5
    rw [Q.pts_last_eq, hpts2, Icc.coe_one]
    norm_num [aStar]
  let G : Matrix (Fin 3) (Fin 3) ℝ := !![(2 : ℝ), 0, 1; 0, 2, 1; 1, 1, 1]
  have hG_nn (i j : Fin 3) : 0 ≤ G i j := by
    fin_cases i <;> fin_cases j <;> norm_num [G]
  have hG_row : G *ᵥ pieceVec Q = onesVec 3 := by
    ext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, onesVec_apply]
    simp only [pieceVec_apply, hlen0, hlen1, hlen2]
    fin_cases i <;> norm_num [G]
  have hG_symm : Gᵀ = G := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [G]
  have hG_col : Gᵀ *ᵥ pieceVec Q = onesVec 3 := by
    rw [hG_symm, hG_row]
  obtain ⟨A, hA, hGA⟩ := (isDensityMatrix_iff Q Q G).mpr ⟨hG_nn, hG_row, hG_col⟩
  let V : Matrix (Fin 3) (Fin 2) ℝ :=
    !![Real.sqrt 2, 0; 0, Real.sqrt 2; 1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have hV_nn (i : Fin 3) (k : Fin 2) : 0 ≤ V i k := by
    fin_cases i <;> fin_cases k
    · exact Real.sqrt_nonneg _
    · exact le_rfl
    · exact le_rfl
    · exact Real.sqrt_nonneg _
    · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
    · exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hG_eq_V : G = V * Vᵀ := by
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 + 0 * 0
      rw [mul_zero, add_zero, hs2]
    · change (0 : ℝ) = Real.sqrt 2 * 0 + 0 * Real.sqrt 2
      ring
    · change (1 : ℝ) = Real.sqrt 2 * (1 / Real.sqrt 2) + 0 * (1 / Real.sqrt 2)
      field_simp [hs2_ne]; ring
    · change (0 : ℝ) = 0 * Real.sqrt 2 + Real.sqrt 2 * 0
      ring
    · change (2 : ℝ) = 0 * 0 + Real.sqrt 2 * Real.sqrt 2
      rw [mul_zero, zero_add, hs2]
    · change (1 : ℝ) = 0 * (1 / Real.sqrt 2) + Real.sqrt 2 * (1 / Real.sqrt 2)
      field_simp [hs2_ne]; ring
    · change (1 : ℝ) = (1 / Real.sqrt 2) * Real.sqrt 2 + (1 / Real.sqrt 2) * 0
      field_simp [hs2_ne]; ring
    · change (1 : ℝ) = (1 / Real.sqrt 2) * 0 + (1 / Real.sqrt 2) * Real.sqrt 2
      field_simp [hs2_ne]; ring
    · change (1 : ℝ) =
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2) + (1 / Real.sqrt 2) * (1 / Real.sqrt 2)
      rw [div_mul_div_comm, one_mul, hs2]
      norm_num
  have hG_cp : (densityMatrix A Q Q).IsCompletelyPositiveMatrix := by
    rw [hGA, Matrix.isCompletelyPositiveMatrix_iff]
    exact ⟨2, V, hV_nn, hG_eq_V⟩
  obtain ⟨m, P, A₁, hA₁, hA_psi⟩ :=
    exists_checkerboard_psi_of_isCompletelyPositiveMatrix hA hG_cp
  refine ⟨m, P, A, A₁, hA, hA₁, hA_psi, hGA, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hu_le1 : u ≤ Q.pts 1 := by rw [hpts1]; exact hu
    have hc0 : Q.pieceLen 0 * (Q.cellCov 0 u : ℝ) = (u : ℝ) := by
      have h0 : Q.pts (0 : Fin 3).castSucc ≤ u := by
        change Q.pts 0 ≤ u; rw [Q.pts_zero_eq]; exact unitInterval.nonneg'
      rw [Q.coe_cellCov_of_mem_Icc 0 h0 hu_le1, mul_div_cancel₀ _ (Q.pieceLen_ne_zero 0)]
      change (u : ℝ) - (Q.pts 0 : ℝ) = u
      rw [Q.pts_zero_eq, Icc.coe_zero, sub_zero]
    have hc1 : Q.pieceLen 1 * (Q.cellCov 1 u : ℝ) = 0 := by
      rw [Q.cellCov_of_le 1 hu_le1, Icc.coe_zero, mul_zero]
    have hc2 : Q.pieceLen 2 * (Q.cellCov 2 u : ℝ) = 0 := by
      rw [Q.cellCov_of_le 2 (hu_le1.trans (Q.mono (by decide : (1 : Fin 4) ≤ 2))),
        Icc.coe_zero, mul_zero]
    rw [checkerboard_diag_eq_sum_density hA u, hGA]
    simp_rw [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    simp [G]
    ring
  · rcases le_or_gt (u : ℝ) (4 / 5) with hu_le | hu_gt
    · have hu_ge1 : Q.pts 1 ≤ u := by rw [hpts1]; exact hu
      have hu_le2 : u ≤ Q.pts 2 := by rw [hpts2]; exact hu_le
      have hc0 : Q.pieceLen 0 * (Q.cellCov 0 u : ℝ) = 2 / 5 := by
        rw [Q.cellCov_of_ge 0 hu_ge1, Icc.coe_one, mul_one, hlen0]
      have hc1 : Q.pieceLen 1 * (Q.cellCov 1 u : ℝ) = (u : ℝ) - 2 / 5 := by
        rw [Q.coe_cellCov_of_mem_Icc 1 hu_ge1 hu_le2, mul_div_cancel₀ _ (Q.pieceLen_ne_zero 1)]
        change (u : ℝ) - (Q.pts 1 : ℝ) = u - 2 / 5
        rw [hpts1]
      have hc2 : Q.pieceLen 2 * (Q.cellCov 2 u : ℝ) = 0 := by
        rw [Q.cellCov_of_le 2 hu_le2, Icc.coe_zero, mul_zero]
      have hst : (8 / 25 : ℝ) / (2 / 5) = 4 / 5 := by norm_num
      rw [checkerboard_diag_eq_sum_density hA u, hGA, lowerDiagBound_of_mem_right hu (by linarith)]
      simp_rw [Fin.sum_univ_three]
      rw [hc0, hc1, hc2]
      simp [G]
      ring
    · have hu_ge2 : Q.pts 2 ≤ u := by rw [hpts2]; exact hu_gt.le
      have hc0 : Q.pieceLen 0 * (Q.cellCov 0 u : ℝ) = 2 / 5 := by
        rw [Q.cellCov_of_ge 0 ((Q.mono (by decide : (1 : Fin 4) ≤ 2)).trans hu_ge2),
          Icc.coe_one, mul_one, hlen0]
      have hc1 : Q.pieceLen 1 * (Q.cellCov 1 u : ℝ) = 2 / 5 := by
        rw [Q.cellCov_of_ge 1 hu_ge2, Icc.coe_one, mul_one, hlen1]
      have hc2 : Q.pieceLen 2 * (Q.cellCov 2 u : ℝ) = (u : ℝ) - 4 / 5 := by
        have h3 : u ≤ Q.pts (2 : Fin 3).succ := by
          change u ≤ Q.pts (Fin.last 3); rw [Q.pts_last_eq]; exact unitInterval.le_one'
        rw [Q.coe_cellCov_of_mem_Icc 2 hu_ge2 h3, mul_div_cancel₀ _ (Q.pieceLen_ne_zero 2)]
        change (u : ℝ) - (Q.pts 2 : ℝ) = u - 4 / 5
        rw [hpts2]
      have hst : (8 / 25 : ℝ) / (2 / 5) < u := by linarith
      rw [checkerboard_diag_eq_sum_density hA u, hGA,
        lowerDiagBound_of_ge_right (by norm_num) (by norm_num) hst]
      simp_rw [Fin.sum_univ_three]
      rw [hc0, hc1, hc2]
      simp [G]
      ring

/-- **Example `\ref{ex:lower}` and Figure `\ref{fig:lower}` (copula `B` attaining the bound on
`[0, 2 / 5]`)**: checkerboard copula `B = Ψ(B₁)` on `Q' × Q'` with splitting points
`{0, 2 / 15, 2 / 5, 1}` and density matrix `!![1, 1, 1; 1, 13 / 4, 0; 1, 0, 13 / 9]`. -/
theorem example_lower_copula_left :
    let aStarStar : unitInterval := ⟨2 / 15, by norm_num, by norm_num⟩
    let a : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
    let Q' : StrictUnitPartition 3 :=
      StrictUnitPartition.three aStarStar a (by norm_num [aStarStar])
        (by norm_num [aStarStar, a]) (by norm_num [a])
    ∃ (m : ℕ) (P : StrictUnitPartition m) (B B₁ : Copula),
      IsCheckerboardOn B Q' Q' ∧ IsCheckerboardOn B₁ P Q' ∧ B = B₁.psi ∧
        densityMatrix B Q' Q' = !![(1 : ℝ), 1, 1; 1, 13 / 4, 0; 1, 0, 13 / 9] ∧
        (∀ u : unitInterval, (u : ℝ) ≤ 2 / 5 →
          B u u = lowerDiagBound (2 / 5 : ℝ) (8 / 25) u) ∧
        (∀ u : unitInterval, 2 / 5 ≤ (u : ℝ) →
          B u u = 13 / 9 * (u : ℝ) ^ 2 - 8 / 9 * u + 4 / 9) := by
  intro aStarStar a Q'
  have hpts1 : Q'.pts 1 = aStarStar := by simp [Q']
  have hpts2 : Q'.pts 2 = a := by simp [Q']
  have hlen0 : Q'.pieceLen 0 = 2 / 15 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q'.pts 1 : ℝ) - Q'.pts 0 = 2 / 15
    rw [hpts1, Q'.pts_zero_eq, Icc.coe_zero, sub_zero]
  have hlen1 : Q'.pieceLen 1 = 4 / 15 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q'.pts 2 : ℝ) - Q'.pts 1 = 4 / 15
    rw [hpts1, hpts2]
    norm_num [aStarStar, a]
  have hlen2 : Q'.pieceLen 2 = 3 / 5 := by
    rw [UnitPartition.pieceLen_apply]
    change (Q'.pts (Fin.last 3) : ℝ) - Q'.pts 2 = 3 / 5
    rw [Q'.pts_last_eq, hpts2, Icc.coe_one]
    norm_num [a]
  let G : Matrix (Fin 3) (Fin 3) ℝ := !![(1 : ℝ), 1, 1; 1, 13 / 4, 0; 1, 0, 13 / 9]
  have hG_nn (i j : Fin 3) : 0 ≤ G i j := by
    fin_cases i <;> fin_cases j <;> norm_num [G]
  have hG_row : G *ᵥ pieceVec Q' = onesVec 3 := by
    ext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three, onesVec_apply]
    simp only [pieceVec_apply, hlen0, hlen1, hlen2]
    fin_cases i <;> norm_num [G]
  have hG_symm : Gᵀ = G := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [G]
  have hG_col : Gᵀ *ᵥ pieceVec Q' = onesVec 3 := by
    rw [hG_symm, hG_row]
  obtain ⟨B, hB, hGB⟩ := (isDensityMatrix_iff Q' Q' G).mpr ⟨hG_nn, hG_row, hG_col⟩
  let V : Matrix (Fin 3) (Fin 2) ℝ :=
    !![3 / Real.sqrt 13, 2 / Real.sqrt 13; 0, Real.sqrt 13 / 2; Real.sqrt 13 / 3, 0]
  have hV_nn (i : Fin 3) (k : Fin 2) : 0 ≤ V i k := by
    fin_cases i <;> fin_cases k
    · exact div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · exact div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · exact le_rfl
    · exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
    · exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
    · exact le_rfl
  have hG_eq_V : G = V * Vᵀ := by
    have hs13 : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
    have hs13_ne : Real.sqrt 13 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change (1 : ℝ) =
        (3 / Real.sqrt 13) * (3 / Real.sqrt 13) + (2 / Real.sqrt 13) * (2 / Real.sqrt 13)
      rw [div_mul_div_comm, div_mul_div_comm, hs13]
      norm_num
    · change (1 : ℝ) = (3 / Real.sqrt 13) * 0 + (2 / Real.sqrt 13) * (Real.sqrt 13 / 2)
      field_simp [hs13_ne]; ring
    · change (1 : ℝ) = (3 / Real.sqrt 13) * (Real.sqrt 13 / 3) + (2 / Real.sqrt 13) * 0
      field_simp [hs13_ne]; ring
    · change (1 : ℝ) = 0 * (3 / Real.sqrt 13) + (Real.sqrt 13 / 2) * (2 / Real.sqrt 13)
      field_simp [hs13_ne]; ring
    · change (13 / 4 : ℝ) = 0 * 0 + (Real.sqrt 13 / 2) * (Real.sqrt 13 / 2)
      rw [mul_zero, zero_add, div_mul_div_comm, hs13]
      norm_num
    · change (0 : ℝ) = 0 * (Real.sqrt 13 / 3) + (Real.sqrt 13 / 2) * 0
      ring
    · change (1 : ℝ) = (Real.sqrt 13 / 3) * (3 / Real.sqrt 13) + 0 * (2 / Real.sqrt 13)
      field_simp [hs13_ne]; ring
    · change (0 : ℝ) = (Real.sqrt 13 / 3) * 0 + 0 * (Real.sqrt 13 / 2)
      ring
    · change (13 / 9 : ℝ) = (Real.sqrt 13 / 3) * (Real.sqrt 13 / 3) + 0 * 0
      rw [mul_zero, add_zero, div_mul_div_comm, hs13]
      norm_num
  have hG_cp : (densityMatrix B Q' Q').IsCompletelyPositiveMatrix := by
    rw [hGB, Matrix.isCompletelyPositiveMatrix_iff]
    exact ⟨2, V, hV_nn, hG_eq_V⟩
  obtain ⟨m, P, B₁, hB₁, hB_psi⟩ :=
    exists_checkerboard_psi_of_isCompletelyPositiveMatrix hB hG_cp
  refine ⟨m, P, B, B₁, hB, hB₁, hB_psi, hGB, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases lt_or_ge (u : ℝ) (2 / 15) with hu_lt | hu_ge
    · have hu_le1 : u ≤ Q'.pts 1 := by rw [hpts1]; exact hu_lt.le
      have hc0 : Q'.pieceLen 0 * (Q'.cellCov 0 u : ℝ) = (u : ℝ) := by
        have h0 : Q'.pts (0 : Fin 3).castSucc ≤ u := by
          change Q'.pts 0 ≤ u; rw [Q'.pts_zero_eq]; exact unitInterval.nonneg'
        rw [Q'.coe_cellCov_of_mem_Icc 0 h0 hu_le1, mul_div_cancel₀ _ (Q'.pieceLen_ne_zero 0)]
        change (u : ℝ) - (Q'.pts 0 : ℝ) = u
        rw [Q'.pts_zero_eq, Icc.coe_zero, sub_zero]
      have hc1 : Q'.pieceLen 1 * (Q'.cellCov 1 u : ℝ) = 0 := by
        rw [Q'.cellCov_of_le 1 hu_le1, Icc.coe_zero, mul_zero]
      have hc2 : Q'.pieceLen 2 * (Q'.cellCov 2 u : ℝ) = 0 := by
        rw [Q'.cellCov_of_le 2 (hu_le1.trans (Q'.mono (by decide : (1 : Fin 4) ≤ 2))),
          Icc.coe_zero, mul_zero]
      have hss : (u : ℝ) < ((2 / 5 : ℝ) - 8 / 25) / (1 - 2 / 5) := by linarith
      rw [checkerboard_diag_eq_sum_density hB u, hGB,
        lowerDiagBound_of_le_left (by norm_num) (by norm_num) hss]
      simp_rw [Fin.sum_univ_three]
      rw [hc0, hc1, hc2]
      simp [G]
      ring
    · have hu_ge1 : Q'.pts 1 ≤ u := by rw [hpts1]; exact hu_ge
      have hu_le2 : u ≤ Q'.pts 2 := by rw [hpts2]; exact hu
      have hc0 : Q'.pieceLen 0 * (Q'.cellCov 0 u : ℝ) = 2 / 15 := by
        rw [Q'.cellCov_of_ge 0 hu_ge1, Icc.coe_one, mul_one, hlen0]
      have hc1 : Q'.pieceLen 1 * (Q'.cellCov 1 u : ℝ) = (u : ℝ) - 2 / 15 := by
        rw [Q'.coe_cellCov_of_mem_Icc 1 hu_ge1 hu_le2, mul_div_cancel₀ _ (Q'.pieceLen_ne_zero 1)]
        change (u : ℝ) - (Q'.pts 1 : ℝ) = u - 2 / 15
        rw [hpts1]
      have hc2 : Q'.pieceLen 2 * (Q'.cellCov 2 u : ℝ) = 0 := by
        rw [Q'.cellCov_of_le 2 hu_le2, Icc.coe_zero, mul_zero]
      have hss : ((2 / 5 : ℝ) - 8 / 25) / (1 - 2 / 5) ≤ u := by linarith
      rw [checkerboard_diag_eq_sum_density hB u, hGB, lowerDiagBound_of_mem_left hss hu]
      simp_rw [Fin.sum_univ_three]
      rw [hc0, hc1, hc2]
      simp [G]
      ring
  · have hu_ge2 : Q'.pts 2 ≤ u := by rw [hpts2]; exact hu
    have hc0 : Q'.pieceLen 0 * (Q'.cellCov 0 u : ℝ) = 2 / 15 := by
      rw [Q'.cellCov_of_ge 0 ((Q'.mono (by decide : (1 : Fin 4) ≤ 2)).trans hu_ge2),
        Icc.coe_one, mul_one, hlen0]
    have hc1 : Q'.pieceLen 1 * (Q'.cellCov 1 u : ℝ) = 4 / 15 := by
      rw [Q'.cellCov_of_ge 1 hu_ge2, Icc.coe_one, mul_one, hlen1]
    have hc2 : Q'.pieceLen 2 * (Q'.cellCov 2 u : ℝ) = (u : ℝ) - 2 / 5 := by
      have h3 : u ≤ Q'.pts (2 : Fin 3).succ := by
        change u ≤ Q'.pts (Fin.last 3); rw [Q'.pts_last_eq]; exact unitInterval.le_one'
      rw [Q'.coe_cellCov_of_mem_Icc 2 hu_ge2 h3, mul_div_cancel₀ _ (Q'.pieceLen_ne_zero 2)]
      change (u : ℝ) - (Q'.pts 2 : ℝ) = u - 2 / 5
      rw [hpts2]
    rw [checkerboard_diag_eq_sum_density hB u, hGB]
    simp_rw [Fin.sum_univ_three]
    rw [hc0, hc1, hc2]
    simp [G]
    ring

end ExampleLower

end Papers.arxiv_2610_13846
