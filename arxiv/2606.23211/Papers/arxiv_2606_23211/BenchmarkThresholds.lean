module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angela Monti, Fasma Diele, Carmela Marangi,
   "Turing-region preservation in matrix-oriented splitting methods for reaction-diffusion
   systems", arXiv:2606.23211, https://arxiv.org/abs/2606.23211. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_23211.ContinuousTuring
public import Papers.arxiv_2606_23211.HomogeneousThresholds
public import Papers.arxiv_2606_23211.JuryCriteria
public import Papers.arxiv_2606_23211.SchemeAnalysis
public import Papers.arxiv_2606_23211.SplittingSchemes

/-!
# Gierer–Meinhardt Benchmark Invariants and Homogeneous Stability Thresholds

Exact benchmark invariants (`τ*`, `δ*`, `m`, `β`, continuous Turing interval) and Table
`\ref{tab:hom_thresholds_section7}` verifications for Examples 1 and 2 (`arXiv:2606.23211`,
Section `\ref{subsec:benchmarks_homogeneous}`).

## Main declarations

* `exampleOne_benchmark_summary`, `exampleTwo_benchmark_summary`.
* `tab_hom_thresholds_exampleOne`, `tab_hom_thresholds_exampleTwo`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{subsec:benchmarks_homogeneous}` and Table `\ref{tab:hom_thresholds_section7}`.

## Formalization Notes

- Table `\ref{tab:hom_thresholds_section7}` reports `4.05e-1` (`-2 / τ* = 172 / 425`) for the
  `EV` family in Example 1 (`β = 186 / 43 > 0`), whereas the true first loss of homogeneous
  stability occurs at `r_- ≈ 0.5256` (so `EV` schemes remain stable at `h_t = 0.45 > 0.405`; see
  `errata_exampleOne_ev_threshold_witness` and `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Matrix

/-- Exact benchmark invariants and continuous stability verification for Example 1 (`exampleOneGM`).
-/
theorem exampleOne_benchmark_summary :
    let p := exampleOneGM
    let J := gmReactionJacobian p
    let τ := J.trace
    let δ := J.det
    let m := gmTuringCoeff p
    τ = -425 / 86 ∧ |τ - (-49419 / 10000)| < 1 / 10000 ∧
      δ = 6 ∧
      m = -3681 / 86 ∧ |m - (-428023 / 10000)| < 1 / 10000 ∧
      J 0 0 * J 1 1 + J 0 1 * J 1 0 = 186 / 43 ∧
      ∀ μ ≥ 0, (6 : ℝ) ≤ turingPoly p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleOneGM_jacobian_entries
  have htr : (gmReactionJacobian exampleOneGM).trace = -425 / 86 := by
    rw [Matrix.trace_fin_two, h00, h11]; norm_num
  have hdet : (gmReactionJacobian exampleOneGM).det = 6 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]; norm_num
  have hm : gmTuringCoeff exampleOneGM = -3681 / 86 := by
    rw [gmTuringCoeff_def, h00, h11, exampleOneGM_Du, exampleOneGM_Dv]; norm_num
  have hβ : gmReactionJacobian exampleOneGM 0 0 * gmReactionJacobian exampleOneGM 1 1 +
      gmReactionJacobian exampleOneGM 0 1 * gmReactionJacobian exampleOneGM 1 0 = 186 / 43 := by
    rw [h00, h01, h10, h11]; norm_num
  refine ⟨htr, by rw [htr]; norm_num, hdet, hm, by rw [hm]; norm_num, hβ, ?_⟩
  exact exampleOne_continuous_turing_stable_witness.2.2.2.1

/-- Exact benchmark invariants and continuous Turing interval `(μlo, μhi) ≈ (0.1406, 2.2227)` for
Example 2 (`exampleTwoGM`). -/
theorem exampleTwo_benchmark_summary :
    let p := exampleTwoGM
    let J := gmReactionJacobian p
    let τ := J.trace
    let δ := J.det
    let m := gmTuringCoeff p
    τ = -203995 / 26933 ∧ |τ - (-75742 / 10000)| < 1 / 10000 ∧
      δ = 50 ∧
      m = 10184270 / 26933 ∧ |m - 3781335 / 10000| < 1 / 10000 ∧
      J 0 0 * J 1 1 + J 0 1 * J 1 0 = -2653350 / 26933 ∧
      ∃ μlo μhi : ℝ, 0 < μlo ∧ μlo < μhi ∧
        |μlo - 1406 / 10000| < 1 / 10000 ∧ |μhi - 22227 / 10000| < 1 / 10000 ∧
        ∀ μ : ℝ, (0 < μ ∧ turingPoly p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ < 0) ↔
          μ ∈ Set.Ioo μlo μhi := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleTwoGM_jacobian_entries
  have htr : (gmReactionJacobian exampleTwoGM).trace = -203995 / 26933 := by
    rw [Matrix.trace_fin_two, h00, h11]; norm_num
  have hdet : (gmReactionJacobian exampleTwoGM).det = 50 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]; norm_num
  have hm : gmTuringCoeff exampleTwoGM = 10184270 / 26933 := by
    rw [gmTuringCoeff_def, h00, h11, exampleTwoGM_Du, exampleTwoGM_Dv]; norm_num
  have hβ : gmReactionJacobian exampleTwoGM 0 0 * gmReactionJacobian exampleTwoGM 1 1 +
      gmReactionJacobian exampleTwoGM 0 1 * gmReactionJacobian exampleTwoGM 1 0 =
        -2653350 / 26933 := by
    rw [h00, h01, h10, h11]; norm_num
  refine ⟨htr, by rw [htr]; norm_num, hdet, hm, by rw [hm]; norm_num, hβ, ?_⟩
  set fᵤ := gmReactionJacobian exampleTwoGM 0 0
  set fᵥ := gmReactionJacobian exampleTwoGM 0 1
  set gᵤ := gmReactionJacobian exampleTwoGM 1 0
  set gᵥ := gmReactionJacobian exampleTwoGM 1 1
  have hfugv : fᵤ * gᵥ - fᵥ * gᵤ = 50 := by
    rw [Matrix.det_fin_two] at hdet; exact hdet
  have hm' : exampleTwoGM.Du * gᵥ + exampleTwoGM.Dv * fᵤ = 10184270 / 26933 := by
    rw [← gmTuringCoeff_def]; exact hm
  set A : ℝ := exampleTwoGM.Du * exampleTwoGM.Dv
  set B : ℝ := -(exampleTwoGM.Du * gᵥ + exampleTwoGM.Dv * fᵤ)
  set C : ℝ := fᵤ * gᵥ - fᵥ * gᵤ
  have hA : A = 160 := by dsimp [A]; norm_num
  have hB : B = -10184270 / 26933 := by
    change -(exampleTwoGM.Du * gᵥ + exampleTwoGM.Dv * fᵤ) = -10184270 / 26933
    rw [hm']; ring
  have hC : C = 50 := hfugv
  have hΔ : 0 < B ^ 2 - 4 * A * C := by rw [hA, hB, hC]; norm_num
  set S := Real.sqrt (B ^ 2 - 4 * A * C)
  have hSlo : 333144 / 1000 < S := by
    rw [Real.lt_sqrt (by norm_num), hA, hB, hC]; norm_num
  have hShi : S < 333145 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num), hA, hB, hC]; norm_num
  have hpoly : ∀ μ : ℝ,
      turingPoly exampleTwoGM.Du exampleTwoGM.Dv fᵤ fᵥ gᵤ gᵥ μ = A * μ ^ 2 + B * μ + C :=
    fun μ ↦ by rw [turingPoly_def]; dsimp [A, B, C]; ring
  refine ⟨(-B - S) / (2 * A), (-B + S) / (2 * A), ?_, ?_, ?_, ?_, fun μ ↦ ?_⟩
  · rw [hA, hB]; linarith
  · rw [hA]; linarith [Real.sqrt_pos.mpr hΔ]
  · rw [hA, hB, abs_lt]; constructor <;> linarith
  · rw [hA, hB, abs_lt]; constructor <;> linarith
  · rw [hpoly μ]
    exact quad_lt_zero_Ioo_roots (by rw [hA]; norm_num) (by rw [hC]; norm_num)
      (by rw [hB]; norm_num) hΔ μ

/-- Table `\ref{tab:hom_thresholds_section7}` verification for Example 1 (`exampleOneGM`), together
with admissibility of `EE` and `SE/PE` and inadmissibility of `ASE/APE` and `EV` at `h_t = 0.67`.
Note that the `4.05e-1` table entry for `EV` reflects `-2 / τ* = 172 / 425` (`homThresholdEVPaper`),
whereas `EV` remains stable up to `r_- ∈ (0.525, 0.526)` (`errata_exampleOne_ev_threshold_witness`).
-/
theorem tab_hom_thresholds_exampleOne :
    let J := gmReactionJacobian exampleOneGM
    let fᵤ := J 0 0; let fᵥ := J 0 1; let gᵤ := J 1 0; let gᵥ := J 1 1
    let τ := fᵤ + gᵥ; let δ := fᵤ * gᵥ - fᵥ * gᵤ; let β := fᵤ * gᵥ + fᵥ * gᵤ
    |homThresholdEE τ δ - 715 / 1000| < 1 / 1000 ∧
      |homThresholdSE fᵤ fᵥ gᵤ gᵥ - 1202 / 1000| < 1 / 1000 ∧
      |homThresholdASE fᵤ fᵥ gᵤ gᵥ - 555 / 1000| < 1 / 1000 ∧
      |homThresholdEVPaper fᵤ fᵥ gᵤ gᵥ - 405 / 1000| < 1 / 1000 ∧
      |((-τ - Real.sqrt (τ ^ 2 - 4 * β)) / β) - 526 / 1000| < 1 / 1000 ∧
      IsStableOnMode (reactionJacobian .ee (67 / 100) fᵤ fᵥ gᵤ gᵥ) ∧
      IsStableOnMode (reactionJacobian .se (67 / 100) fᵤ fᵥ gᵤ gᵥ) ∧
      IsStableOnMode (reactionJacobian .pe (67 / 100) fᵤ fᵥ gᵤ gᵥ) ∧
      ¬ IsStableOnMode (reactionJacobian .ase (67 / 100) fᵤ fᵥ gᵤ gᵥ) ∧
      ¬ IsStableOnMode (reactionJacobian .ape (67 / 100) fᵤ fᵥ gᵤ gᵥ) ∧
      ¬ IsStableOnMode (reactionJacobian .evse (67 / 100) fᵤ fᵥ gᵤ gᵥ) ∧
      ¬ IsStableOnMode (reactionJacobian .evpe (67 / 100) fᵤ fᵥ gᵤ gᵥ) ∧
      ¬ IsStableOnMode (reactionJacobian .evase (67 / 100) fᵤ fᵥ gᵤ gᵥ) ∧
      ¬ IsStableOnMode (reactionJacobian .evape (67 / 100) fᵤ fᵥ gᵤ gᵥ) := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleOneGM_jacobian_entries
  rw [h00, h01, h10, h11]
  have hkin : IsKineticStable (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2) := by
    rw [isKineticStable_iff]; norm_num
  have hτ : (-148 / 43 : ℝ) + (-3 / 2) = -425 / 86 := by norm_num
  have hδ : (-148 / 43 : ℝ) * (-3 / 2) - (-72 / 9245) * (215 / 2) = 6 := by norm_num
  have hβ : (-148 / 43 : ℝ) * (-3 / 2) + (-72 / 9245) * (215 / 2) = 186 / 43 := by norm_num
  have hee_bd : |homThresholdEE (-148 / 43 + -3 / 2)
      (-148 / 43 * (-3 / 2) - -72 / 9245 * (215 / 2)) - 715 / 1000| < 1 / 1000 := by
    rw [hτ, hδ, homThresholdEE_def]
    simp only [show (4 * (6 : ℝ) ≤ (-425 / 86) ^ 2) by norm_num, ↓reduceIte]
    have hs1 : (6496 / 10000 : ℝ) < Real.sqrt ((-425 / 86) ^ 2 - 4 * 6) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt ((-425 / 86 : ℝ) ^ 2 - 4 * 6) < 6497 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]; constructor <;> linarith
  have hse_bd : |homThresholdSE (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2) - 1202 / 1000| <
      1 / 1000 := by
    rw [homThresholdSE_def]; dsimp only
    simp only [show ¬ ((0 : ℝ) < -148 / 43) by norm_num, ↓reduceIte, hδ]
    have hs1 : (52698 / 10000 : ℝ) < Real.sqrt ((-3 / 2 - -148 / 43) ^ 2 + 4 * 6) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt ((-3 / 2 - -148 / 43 : ℝ) ^ 2 + 4 * 6) < 52699 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]; constructor <;> linarith
  have hase_bd : |homThresholdASE (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2) - 555 / 1000| <
      1 / 1000 := by
    rw [homThresholdASE_def]; dsimp only
    simp only [show ¬ ((0 : ℝ) < -3 / 2) by norm_num, ↓reduceIte, hδ]
    have hs1 : (52698 / 10000 : ℝ) < Real.sqrt ((-148 / 43 - -3 / 2) ^ 2 + 4 * 6) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt ((-148 / 43 - -3 / 2 : ℝ) ^ 2 + 4 * 6) < 52699 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]; constructor <;> linarith
  have hevp_bd : |homThresholdEVPaper (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2) - 405 / 1000| <
      1 / 1000 := by
    rw [homThresholdEVPaper_def]; dsimp only
    simp only [show ¬ ((-148 / 43 : ℝ) * (-3 / 2) + -72 / 9245 * (215 / 2) < 0) by norm_num,
      ↓reduceIte]
    norm_num
  have hevr_bd : |((-(-148 / 43 + -3 / 2) - Real.sqrt ((-148 / 43 + -3 / 2) ^ 2 -
      4 * (-148 / 43 * (-3 / 2) + -72 / 9245 * (215 / 2)))) /
      (-148 / 43 * (-3 / 2) + -72 / 9245 * (215 / 2))) - 526 / 1000| < 1 / 1000 := by
    rw [hτ, hβ]
    have hs1 : (26682 / 10000 : ℝ) < Real.sqrt ((-425 / 86) ^ 2 - 4 * (186 / 43)) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt ((-425 / 86 : ℝ) ^ 2 - 4 * (186 / 43)) < 26683 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]; constructor <;> linarith
  have hstab_ee : IsStableOnMode (reactionJacobian .ee (67 / 100)
      (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)) := by
    rw [homThresholdEE_iff hkin (by norm_num)]
    rw [abs_lt] at hee_bd; linarith
  have hstab_se : IsStableOnMode (reactionJacobian .se (67 / 100)
      (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)) := by
    rw [homThresholdSE_iff .se (Or.inl rfl) hkin (by norm_num) (by norm_num)]
    rw [abs_lt] at hse_bd; linarith
  have hstab_pe : IsStableOnMode (reactionJacobian .pe (67 / 100)
      (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)) := by
    rw [reactionJacobian_pe_eq]; exact hstab_se
  have hnstab_ase : ¬ IsStableOnMode (reactionJacobian .ase (67 / 100)
      (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)) := by
    rw [homThresholdASE_iff .ase (Or.inl rfl) hkin (by norm_num) (by norm_num)]
    rw [abs_lt] at hase_bd; linarith
  have hnstab_ape : ¬ IsStableOnMode (reactionJacobian .ape (67 / 100)
      (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)) := by
    rw [reactionJacobian_ape_eq]; exact hnstab_ase
  have hnstab_evse : ¬ IsStableOnMode (reactionJacobian .evse (67 / 100)
      (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)) := by
    rw [ev_homogeneous_jury_iff_general .evse (Or.inl rfl) hkin (by norm_num)]
    norm_num
  have hnstab_evpe : ¬ IsStableOnMode (reactionJacobian .evpe (67 / 100)
      (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)) := by
    rw [reactionJacobian_evpe_eq]; exact hnstab_evse
  have hnstab_evase : ¬ IsStableOnMode (reactionJacobian .evase (67 / 100)
      (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)) := by
    rw [ev_homogeneous_jury_iff_general .evase (Or.inr (Or.inr (Or.inl rfl))) hkin (by norm_num)]
    norm_num
  have hnstab_evape : ¬ IsStableOnMode (reactionJacobian .evape (67 / 100)
      (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)) := by
    rw [reactionJacobian_evape_eq]; exact hnstab_evase
  exact ⟨hee_bd, hse_bd, hase_bd, hevp_bd, hevr_bd, hstab_ee, hstab_se, hstab_pe, hnstab_ase,
    hnstab_ape, hnstab_evse, hnstab_evpe, hnstab_evase, hnstab_evape⟩

/-- Table `\ref{tab:hom_thresholds_section7}` verification for Example 2 (`exampleTwoGM`), together
with homogeneous-mode admissibility of all nine schemes at `h_t = 1/20`. -/
theorem tab_hom_thresholds_exampleTwo :
    let J := gmReactionJacobian exampleTwoGM
    let fᵤ := J 0 0; let fᵥ := J 0 1; let gᵤ := J 1 0; let gᵥ := J 1 1
    let τ := fᵤ + gᵥ; let δ := fᵤ * gᵥ - fᵥ * gᵤ
    |homThresholdEE τ δ - 151 / 1000| < 1 / 1000 ∧
      |homThresholdSE fᵤ fᵥ gᵤ gᵥ - 128 / 1000| < 1 / 1000 ∧
      |homThresholdASE fᵤ fᵥ gᵤ gᵥ - 625 / 1000| < 1 / 1000 ∧
      |homThresholdEVPaper fᵤ fᵥ gᵤ gᵥ - 139 / 1000| < 1 / 1000 ∧
      ∀ s : ReactionScheme, IsStableOnMode (reactionJacobian s (1 / 20) fᵤ fᵥ gᵤ gᵥ) := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleTwoGM_jacobian_entries
  rw [h00, h01, h10, h11]
  have hkin : IsKineticStable (65335 / 26933) (-2000000000 / 725386489) (26933 / 1000) (-10) := by
    rw [isKineticStable_iff]; norm_num
  have hτ : (65335 / 26933 : ℝ) + (-10) = -203995 / 26933 := by norm_num
  have hδ : (65335 / 26933 : ℝ) * (-10) - (-2000000000 / 725386489) * (26933 / 1000) = 50 := by
    norm_num
  have hβ : (65335 / 26933 : ℝ) * (-10) + (-2000000000 / 725386489) * (26933 / 1000) =
      -2653350 / 26933 := by norm_num
  have hee_bd : |homThresholdEE (65335 / 26933 + -10)
      (65335 / 26933 * (-10) - -2000000000 / 725386489 * (26933 / 1000)) - 151 / 1000| <
      1 / 1000 := by
    rw [hτ, hδ, homThresholdEE_def]
    simp only [show ¬ (4 * (50 : ℝ) ≤ (-203995 / 26933) ^ 2) by norm_num, ↓reduceIte]
    norm_num
  have hse_bd : |homThresholdSE (65335 / 26933) (-2000000000 / 725386489) (26933 / 1000) (-10) -
      128 / 1000| < 1 / 1000 := by
    rw [homThresholdSE_def]; dsimp only
    simp only [show ((0 : ℝ) < 65335 / 26933) by norm_num, ↓reduceIte, hδ]
    have hs1 : (18825 / 1000 : ℝ) < Real.sqrt ((-10 - 65335 / 26933) ^ 2 + 4 * 50) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt ((-10 - 65335 / 26933 : ℝ) ^ 2 + 4 * 50) < 18826 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlt_min : (1 : ℝ) / (65335 / 26933) >
        ((-10 - 65335 / 26933) + Real.sqrt ((-10 - 65335 / 26933) ^ 2 + 4 * 50)) / 50 := by
      linarith
    rw [min_eq_right hlt_min.le, abs_lt]; constructor <;> linarith
  have hase_bd : |homThresholdASE (65335 / 26933) (-2000000000 / 725386489) (26933 / 1000) (-10) -
      625 / 1000| < 1 / 1000 := by
    rw [homThresholdASE_def]; dsimp only
    simp only [show ¬ ((0 : ℝ) < -10) by norm_num, ↓reduceIte, hδ]
    have hs1 : (18825 / 1000 : ℝ) < Real.sqrt ((65335 / 26933 - -10) ^ 2 + 4 * 50) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt ((65335 / 26933 - -10 : ℝ) ^ 2 + 4 * 50) < 18826 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]; constructor <;> linarith
  have hev_bd : |homThresholdEVPaper (65335 / 26933) (-2000000000 / 725386489)
      (26933 / 1000) (-10) - 139 / 1000| < 1 / 1000 := by
    rw [homThresholdEVPaper_def]; dsimp only
    rw [hτ, hβ]
    simp only [show (-2653350 / 26933 : ℝ) < 0 by norm_num, ↓reduceIte]
    have hs1 : (21246 / 1000 : ℝ) < Real.sqrt ((-203995 / 26933) ^ 2 - 4 * (-2653350 / 26933)) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt ((-203995 / 26933 : ℝ) ^ 2 - 4 * (-2653350 / 26933)) < 21247 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]; constructor <;> linarith
  refine ⟨hee_bd, hse_bd, hase_bd, hev_bd, fun s ↦ ?_⟩
  have h1 : (1 / 20 : ℝ) < homThresholdEE (65335 / 26933 + -10)
      (65335 / 26933 * (-10) - -2000000000 / 725386489 * (26933 / 1000)) := by
    rw [abs_lt] at hee_bd; linarith
  have h2 : (1 / 20 : ℝ) < homThresholdSE (65335 / 26933)
      (-2000000000 / 725386489) (26933 / 1000) (-10) := by
    rw [abs_lt] at hse_bd; linarith
  have h3 : (1 / 20 : ℝ) < homThresholdASE (65335 / 26933)
      (-2000000000 / 725386489) (26933 / 1000) (-10) := by
    rw [abs_lt] at hase_bd; linarith
  have h4 : (1 / 20 : ℝ) < homThresholdEVPaper (65335 / 26933)
      (-2000000000 / 725386489) (26933 / 1000) (-10) := by
    rw [abs_lt] at hev_bd; linarith
  cases s with
  | ee => exact (homThresholdEE_iff hkin (by norm_num)).mpr h1
  | se => exact (homThresholdSE_iff .se (Or.inl rfl) hkin (by norm_num) (by norm_num)).mpr h2
  | pe => exact (homThresholdSE_iff .pe (Or.inr rfl) hkin (by norm_num) (by norm_num)).mpr h2
  | ase => exact (homThresholdASE_iff .ase (Or.inl rfl) hkin (by norm_num) (by norm_num)).mpr h3
  | ape => exact (homThresholdASE_iff .ape (Or.inr rfl) hkin (by norm_num) (by norm_num)).mpr h3
  | evse =>
    exact (homThresholdEVPaper_iff .evse (Or.inl rfl) hkin (by norm_num) (by norm_num)).mpr h4
  | evpe =>
    exact (homThresholdEVPaper_iff .evpe (Or.inr (Or.inl rfl)) hkin (by norm_num)
      (by norm_num)).mpr h4
  | evase =>
    exact (homThresholdEVPaper_iff .evase (Or.inr (Or.inr (Or.inl rfl))) hkin (by norm_num)
      (by norm_num)).mpr h4
  | evape =>
    exact (homThresholdEVPaper_iff .evape (Or.inr (Or.inr (Or.inr rfl))) hkin (by norm_num)
      (by norm_num)).mpr h4

end Papers.arxiv_2606_23211
