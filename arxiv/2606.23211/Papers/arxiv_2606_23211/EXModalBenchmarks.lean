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
public import Papers.arxiv_2606_23211.EXModalDiagnostics
public import Papers.arxiv_2606_23211.IEAlgebraicDiagnostics
public import Papers.arxiv_2606_23211.JuryCriteria
public import Papers.arxiv_2606_23211.SchemeAnalysis
public import Papers.arxiv_2606_23211.SplittingSchemes
public import Papers.arxiv_2606_23211.TensorDiscretization

import Papers.arxiv_2606_23211.BenchmarkThresholds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Benchmark Modal Bounds and Box Classifications (`EX-S` and `IE-S`)

Rigorous `[0, 10]^2` (`h = 0.1`, `M = 500`, `N ∈ {99, 100}`) modal localization bounds,
mesh-parametric and `[0, 10]^2` `EX-S` margin/region verifications for Examples 1 and 2, and
uniform `[0.69, 0.70] × [1.99, 2.01]` parameter-box classifications for both `EX-S` and `IE-S`
at `h_t = 1/20` (`arXiv:2606.23211`, Sections `\ref{subsubsec:IE_region_maps}` and
`\ref{subsubsec:EX_margins_benchmarks}`–`\ref{subsubsec:EX_summary}`).

## Main declarations

* `squareMode_one_one_bounds`, `squareMode_two_zero_bounds`.
* `exampleOne_ex_ee_negative_of_mode_mem`, `exampleOne_ex_se_pe_positive_all_modes`,
  `exampleOne_ex_diagnostics_unitTen`.
* `gmBox_invariants`, `gmBox_kinetic_and_hom_stable`, `gmBox_subset_contTuringRegion`.
* `exampleTwo_ex_turing_detect_of_mode_mem`, `exampleTwo_ex_ase_evase_positive_all_modes`,
  `exampleTwo_ex_diagnostics_unitTen`.
* `exampleTwoBox_ex_uniform_classification`, `exampleTwoBox_ie_uniform_classification`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2606.23211`):
  `\label{subsubsec:EX_margins_benchmarks}` (`\eqref{eq:EX_margins_example1}`–
  `\eqref{eq:EX_margins_example2}`, `h = 0.1`, `M = 500`),
  `\label{subsubsec:EX_region_maps}`–`\label{subsubsec:EX_summary}`, and the Example 2
  parameter neighbourhood of `\label{subsubsec:IE_region_maps}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_23211

open Matrix

/-! ### 1. `[0, 10]^2` (`h = 0.1`) Square-Grid Modal Localization Bounds -/

/-- Explicit localization `μ_{1,1} ∈ [0.18, 0.21]` on an `N × N` ECDF grid (`99 ≤ N ≤ 100`,
`h = 0.1`). -/
theorem squareMode_one_one_bounds {N : ℕ} (hNlo : 99 ≤ N) (hNhi : N ≤ 100) :
    ecdfNeumannModeEig N N (1 / 10) (1 / 10) ⟨1, by omega⟩ ⟨1, by omega⟩ ∈
      Set.Icc (18 / 100 : ℝ) (21 / 100) := by
  set t : ℝ := Real.pi / (2 * (N : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge : (99 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNlo
  have hNle : (N : ℝ) ≤ (100 : ℝ) := by exact_mod_cast hNhi
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hsin_hi : Real.sin t ≤ 31416 / (20000 * (N : ℝ)) := by
    refine le_trans (Real.sin_le ht_pos.le) ?_
    dsimp [t]
    have hpi := Real.pi_lt_d4
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsin_lo : 31415 / (20000 * (N : ℝ)) - (31416 / (20000 * (N : ℝ))) ^ 3 / 6 <
      Real.sin t := by
    have h1 := Real.sin_gt_sub_cube ht_pos
    have ht_lo : 31415 / (20000 * (N : ℝ)) < t := by
      dsimp [t]; have hpi := Real.pi_gt_d4
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have ht_hi : t < 31416 / (20000 * (N : ℝ)) := by
      dsimp [t]; have hpi := Real.pi_lt_d4
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hcube : t ^ 3 < (31416 / (20000 * (N : ℝ))) ^ 3 := by gcongr
    linarith
  have heig_eq : ecdfNeumannModeEig N N (1 / 10) (1 / 10) ⟨1, by omega⟩ ⟨1, by omega⟩ =
      800 * Real.sin t ^ 2 := by
    rw [ecdfNeumannModeEig_def, Matrix.neumannLaplacian1DEig_def]
    simp only [Nat.cast_one, one_mul]
    have ht_eq : Real.pi / (2 * (N : ℝ)) = t := rfl
    rw [ht_eq]; norm_num; ring
  rw [heig_eq, Set.mem_Icc]
  have h100_le : (31415 : ℝ) / (20000 * 100) - (31416 / (20000 * 99)) ^ 3 / 6 ≤ Real.sin t := by
    have h_a : (31415 : ℝ) / (20000 * 100) ≤ 31415 / (20000 * (N : ℝ)) := by gcongr
    have h_b : (31416 / (20000 * (N : ℝ))) ^ 3 ≤ (31416 / (20000 * 99)) ^ 3 := by gcongr
    linarith
  have h100_pos : (0 : ℝ) ≤ 31415 / (20000 * 100) - (31416 / (20000 * 99)) ^ 3 / 6 := by
    norm_num
  have h99_hi : Real.sin t ≤ 31416 / (20000 * 99) := le_trans hsin_hi (by gcongr)
  have hsq_lo : (31415 / (20000 * 100) - (31416 / (20000 * 99)) ^ 3 / 6) ^ 2 ≤ Real.sin t ^ 2 :=
    sq_le_sq' (by linarith) h100_le
  have hsq_hi : Real.sin t ^ 2 ≤ (31416 / (20000 * 99)) ^ 2 :=
    sq_le_sq' (by linarith) h99_hi
  constructor <;> nlinarith

/-- Explicit localization `μ_{2,0} ∈ [0.35, 0.45]` on an `N × N` ECDF grid (`99 ≤ N ≤ 100`,
`h = 0.1`). -/
theorem squareMode_two_zero_bounds {N : ℕ} (hNlo : 99 ≤ N) (hNhi : N ≤ 100) :
    ecdfNeumannModeEig N N (1 / 10) (1 / 10) ⟨2, by omega⟩ ⟨0, by omega⟩ ∈
      Set.Icc (35 / 100 : ℝ) (45 / 100) := by
  set t : ℝ := (2 : ℝ) * Real.pi / (2 * (N : ℝ))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge : (99 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNlo
  have hNle : (N : ℝ) ≤ (100 : ℝ) := by exact_mod_cast hNhi
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hsin_hi : Real.sin t ≤ 31416 / (10000 * (N : ℝ)) := by
    refine le_trans (Real.sin_le ht_pos.le) ?_
    dsimp [t]
    have hpi := Real.pi_lt_d4
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsin_lo : 31415 / (10000 * (N : ℝ)) - (31416 / (10000 * (N : ℝ))) ^ 3 / 6 <
      Real.sin t := by
    have h1 := Real.sin_gt_sub_cube ht_pos
    have ht_lo : 31415 / (10000 * (N : ℝ)) < t := by
      dsimp [t]; have hpi := Real.pi_gt_d4
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have ht_hi : t < 31416 / (10000 * (N : ℝ)) := by
      dsimp [t]; have hpi := Real.pi_lt_d4
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hcube : t ^ 3 < (31416 / (10000 * (N : ℝ))) ^ 3 := by gcongr
    linarith
  have heig_eq : ecdfNeumannModeEig N N (1 / 10) (1 / 10) ⟨2, by omega⟩ ⟨0, by omega⟩ =
      400 * Real.sin t ^ 2 := by
    have : NeZero N := ⟨by omega⟩
    rw [show (⟨0, by omega⟩ : Fin N) = 0 from Fin.ext rfl, ecdfNeumannModeEig_def,
      Matrix.neumannLaplacian1DEig_zero, mul_zero, add_zero, Matrix.neumannLaplacian1DEig_def]
    simp only
    have ht_eq : ((2 : ℕ) : ℝ) * Real.pi / (2 * (N : ℝ)) = t := by dsimp [t]
    rw [ht_eq]; norm_num; ring
  rw [heig_eq, Set.mem_Icc]
  have h100_le : (31415 : ℝ) / (10000 * 100) - (31416 / (10000 * 99)) ^ 3 / 6 ≤ Real.sin t := by
    have h_a : (31415 : ℝ) / (10000 * 100) ≤ 31415 / (10000 * (N : ℝ)) := by gcongr
    have h_b : (31416 / (10000 * (N : ℝ))) ^ 3 ≤ (31416 / (10000 * 99)) ^ 3 := by gcongr
    linarith
  have h100_pos : (0 : ℝ) ≤ 31415 / (10000 * 100) - (31416 / (10000 * 99)) ^ 3 / 6 := by
    norm_num
  have h99_hi : Real.sin t ≤ 31416 / (10000 * 99) := le_trans hsin_hi (by gcongr)
  have hsq_lo : (31415 / (10000 * 100) - (31416 / (10000 * 99)) ^ 3 / 6) ^ 2 ≤ Real.sin t ^ 2 :=
    sq_le_sq' (by linarith) h100_le
  have hsq_hi : Real.sin t ^ 2 ≤ (31416 / (10000 * 99)) ^ 2 :=
    sq_le_sq' (by linarith) h99_hi
  constructor <;> nlinarith

/-! ### 2. Example 1 (`EX-S`) Modal Diagnostics -/

private lemma exp_neg_bounds_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    1 - t ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ 1 / (1 + t) := by
  refine ⟨?_, ?_⟩
  · linarith [Real.add_one_le_exp (-t)]
  · have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) h1

private lemma neg_abs_le_mul_unit {σ c y : ℝ} (hσ : σ = -1 ∨ σ = 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : -|c| ≤ σ * c * y := by
  have h1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have habs : |σ * c * y| ≤ |c| := by
    rw [abs_mul, abs_mul, h1, one_mul, abs_of_nonneg hy0]
    exact mul_le_of_le_one_right (abs_nonneg c) hy1
  exact (abs_le.mp habs).1

private lemma exampleOne_ex_ee_neg_at_mu {μ : ℝ} (hμ : μ ∈ Set.Icc (18 / 100 : ℝ) (21 / 100)) :
    let p := exampleOneGM
    let J := gmReactionJacobian p
    exGenPoly .ee 1 (67 / 100) (J 0 0) (J 0 1) (J 1 0) (J 1 1) (p.Dv / p.Du)
      (Real.exp (-(67 / 100) * p.Du * μ)) < 0 := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleOneGM_jacobian_entries
  rw [h00, h01, h10, h11, exampleOneGM_Du, exampleOneGM_Dv]
  have h12 : (12 : ℝ) / 1 = ((12 : ℕ) : ℝ) := by norm_num
  rw [exGenPoly_def, h12, Real.rpow_natCast,
    show (1 : ℝ) + (12 : ℕ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [reactionJacobian_ee_zero_zero, reactionJacobian_ee_one_one, reactionJacobian_ee_det]
  set x : ℝ := Real.exp (-(67 / 100) * 1 * μ)
  have hx_bd := exp_neg_bounds_of_nonneg (t := (67 / 100) * μ) (by linarith [hμ.1])
  have hx_eq : x = Real.exp (-((67 / 100) * μ)) := by dsimp [x]; congr 1; ring
  have hx_lo : (8593 / 10000 : ℝ) ≤ x := by rw [hx_eq]; linarith [hx_bd.1, hμ.2]
  have hx_hi : x ≤ 8924 / 10000 := by
    rw [hx_eq]
    refine le_trans hx_bd.2 ?_
    have hden : (1 : ℝ) + 67 / 100 * (18 / 100) ≤ 1 + 67 / 100 * μ := by linarith [hμ.1]
    have hdiv : 1 / (1 + 67 / 100 * μ) ≤ 1 / (1 + 67 / 100 * (18 / 100)) :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith [show (1 : ℝ) / (1 + 67 / 100 * (18 / 100)) ≤ 8924 / 10000 by norm_num]
  have hx_nn : 0 ≤ x := (Real.exp_pos _).le
  have hx12_nn : 0 ≤ x ^ 12 := pow_nonneg hx_nn 12
  have hx13_le : x ^ 13 ≤ (8924 / 10000 : ℝ) ^ 13 := pow_le_pow_left₀ hx_nn hx_hi 13
  norm_num
  have h_a22 : (-1 / 200 : ℝ) * x ^ 12 ≤ 0 := by nlinarith
  have h_det : (673706847 / 1762165000 : ℝ) * x ^ 13 ≤
      (673706847 / 1762165000 : ℝ) * (8924 / 10000) ^ 13 := by nlinarith
  have h_a11 : (-1683 / 1075 : ℝ) * x ≤ (-1683 / 1075 : ℝ) * (8593 / 10000) := by linarith
  linarith [show (1 : ℝ) + 1 * (-1683 / 1075 * (8593 / 10000)) +
      (673706847 / 1762165000) * (8924 / 10000) ^ 13 < 0 by norm_num]

/-- For Example 1 at `h_t = 67/100`, any spatial mesh `(Nx, Ny, M, hₓ, hᵧ)` containing a retained
mode `μ ∈ [0.18, 0.21]` makes `exMarginTwo` strictly negative for `EX-EE` and yields `.orange`. -/
theorem exampleOne_ex_ee_negative_of_mode_mem {Nx Ny M : ℕ} {hₓ hᵧ μ : ℝ}
    (hmem : μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ)
    (hμ : μ ∈ Set.Icc (18 / 100 : ℝ) (21 / 100)) :
    let p := exampleOneGM
    let J := gmReactionJacobian p
    exMarginTwo Nx Ny M hₓ hᵧ .ee (67 / 100) p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1) < 0 ∧
      HasDiscreteTuringInstabilityOn (ecdfRetainedModes Nx Ny M hₓ hᵧ)
        (modalAmpMatrix .ex .ee (67 / 100) p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1)) ∧
      gmEXRegionColour Nx Ny M hₓ hᵧ .ee p.Du p.Dv p.gamma p.c (67 / 100) (p.a, p.b) =
        .orange := by
  dsimp only
  have hneg := exampleOne_ex_ee_neg_at_mu hμ
  have hstab := tab_hom_thresholds_exampleOne.2.2.2.2.2.1
  have hkin := exampleOne_continuous_turing_stable_witness.1
  have hncont := exampleOne_continuous_turing_stable_witness.2.2.2.2.1
  have hcrit : exModalCriterion Nx Ny M hₓ hᵧ .ee (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) := by
    rw [exModalCriterion_iff_exists_exGenPoly_neg (hDu := by simp)]
    exact ⟨⟨by norm_num, hkin, by simp, by simp, hstab⟩, μ, hmem, Or.inr hneg⟩
  have hdisc : HasDiscreteTuringInstabilityOn (ecdfRetainedModes Nx Ny M hₓ hᵧ)
      (modalAmpMatrix .ex .ee (67 / 100) exampleOneGM.Du exampleOneGM.Dv
        (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
        (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1)) :=
    (exModalCriterion_iff_hasDiscreteTuringInstabilityOn Nx Ny M hₓ hᵧ .ee
      (by norm_num) (by simp) (by simp) hkin (by simp) (by simp)).mp hcrit
  have hcol : gmEXRegionColour Nx Ny M hₓ hᵧ .ee exampleOneGM.Du exampleOneGM.Dv
      exampleOneGM.gamma exampleOneGM.c (67 / 100) (exampleOneGM.a, exampleOneGM.b) = .orange := by
    rw [gmEXRegionColour_def, classifyRegionColour_eq_orange_iff, mem_gmContTuringRegion_iff,
      mem_gmEXModalTuringRegion_iff]
    exact ⟨⟨by norm_num, hkin, by simp, by simp, hstab⟩, hncont, hcrit⟩
  have hm2 : exMarginTwo Nx Ny M hₓ hᵧ .ee (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) < 0 :=
    (exModalMargin_lt_zero_iff ⟨μ, hmem⟩ _).mpr ⟨μ, hmem, hneg⟩
  exact ⟨hm2, hdisc, hcol⟩

/-- For Example 1 at `h_t = 67/100`, `EX-SE` and `EX-PE` keep both `F₁` and `F₂` strictly positive
for every `x ∈ (0, 1)`, hence preserve stability across every spatial mesh
(`gmEXRegionColour = .grey`). -/
theorem exampleOne_ex_se_pe_positive_all_modes (Nx Ny M : ℕ) (hₓ hᵧ : ℝ)
    {s : ReactionScheme} (hs : s = .se ∨ s = .pe) :
    let p := exampleOneGM
    let J := gmReactionJacobian p
    (∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 < exGenPoly s σ (67 / 100) (J 0 0) (J 0 1) (J 1 0) (J 1 1) (p.Dv / p.Du) x) ∧
    ((ecdfRetainedModesFinset Nx Ny M hₓ hᵧ).Nonempty →
      0 < exMarginOneAll Nx Ny M hₓ hᵧ s (67 / 100) p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
      0 < exMarginTwo Nx Ny M hₓ hᵧ s (67 / 100) p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1)) ∧
    ¬ HasDiscreteTuringInstabilityOn (ecdfRetainedModes Nx Ny M hₓ hᵧ)
        (modalAmpMatrix .ex s (67 / 100) p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1)) ∧
    gmEXRegionColour Nx Ny M hₓ hᵧ s p.Du p.Dv p.gamma p.c (67 / 100) (p.a, p.b) = .grey := by
  dsimp only
  obtain ⟨h00, h01, h10, h11⟩ := exampleOneGM_jacobian_entries
  have hpoly : ∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 < exGenPoly s σ (67 / 100) (gmReactionJacobian exampleOneGM 0 0)
        (gmReactionJacobian exampleOneGM 0 1) (gmReactionJacobian exampleOneGM 1 0)
        (gmReactionJacobian exampleOneGM 1 1) (exampleOneGM.Dv / exampleOneGM.Du) x := by
    intro σ hσ x hx
    have hse_eq : ∀ y, exGenPoly s σ (67 / 100) (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)
        (12 / 1) y = exGenPoly .se σ (67 / 100) (-148 / 43) (-72 / 9245) (215 / 2) (-3 / 2)
        (12 / 1) y := by
      rcases hs with rfl | rfl <;> intro y <;> simp [exGenPoly_pe_eq]
    rw [h00, h01, h10, h11, exampleOneGM_Du, exampleOneGM_Dv, hse_eq]
    have h12 : (12 : ℝ) / 1 = ((12 : ℕ) : ℝ) := by norm_num
    rw [exGenPoly_def, h12, Real.rpow_natCast,
      show (1 : ℝ) + (12 : ℕ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsf : (1 : ℝ) - 67 / 100 * (-148 / 43) ≠ 0 := by norm_num
    simp only [reactionJacobian_se_zero_zero, reactionJacobian_se_one_one,
      reactionJacobian_se_det hsf]
    set a11 : ℝ := 1 / (1 - 67 / 100 * (-148 / 43))
    set a22 : ℝ := 1 + 67 / 100 * (-3 / 2) + (67 / 100) ^ 2 * (215 / 2) * (-72 / 9245) /
      (1 - 67 / 100 * (-148 / 43))
    set detA : ℝ := (1 + 67 / 100 * (-3 / 2)) / (1 - 67 / 100 * (-148 / 43))
    have ha_sum : |a11| + |a22| + |detA| < 1 := by dsimp [a11, a22, detA]; norm_num
    have hterm1 := neg_abs_le_mul_unit (c := a11) hσ hx.1.le hx.2.le
    have hterm2 := neg_abs_le_mul_unit (c := a22) hσ (pow_nonneg hx.1.le 12)
      (pow_le_one₀ hx.1.le hx.2.le)
    have hterm3 := neg_abs_le_mul_unit (c := detA) (Or.inr rfl) (pow_nonneg hx.1.le 13)
      (pow_le_one₀ hx.1.le hx.2.le)
    linarith
  have hmarg : (ecdfRetainedModesFinset Nx Ny M hₓ hᵧ).Nonempty →
      0 < exMarginOneAll Nx Ny M hₓ hᵧ s (67 / 100) exampleOneGM.Du exampleOneGM.Dv
        (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
        (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) ∧
      0 < exMarginTwo Nx Ny M hₓ hᵧ s (67 / 100) exampleOneGM.Du exampleOneGM.Dv
        (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
        (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) := by
    intro hne
    have hfor : ∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ,
        0 < exGenPoly s σ (67 / 100) (gmReactionJacobian exampleOneGM 0 0)
          (gmReactionJacobian exampleOneGM 0 1) (gmReactionJacobian exampleOneGM 1 0)
          (gmReactionJacobian exampleOneGM 1 1) (exampleOneGM.Dv / exampleOneGM.Du)
          (Real.exp (-(67 / 100) * exampleOneGM.Du * μ)) := by
      intro σ hσ μ hμ
      exact hpoly σ hσ _ ((exp_mode_mem_Ioo_iff (h_t := 67 / 100) (Dᵤ := exampleOneGM.Du)
        (by norm_num) (by simp)).mp (pos_of_mem_ecdfRetainedModesFinset hμ))
    exact ⟨(zero_lt_exModalMargin_iff hne _).mpr (hfor (-1) (Or.inl rfl)),
      (zero_lt_exModalMargin_iff hne _).mpr (hfor 1 (Or.inr rfl))⟩
  have hncrit : ¬ exModalCriterion Nx Ny M hₓ hᵧ s (67 / 100) exampleOneGM.Du exampleOneGM.Dv
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1) := by
    rw [exModalCriterion_iff_exists_exGenPoly_neg (hDu := by simp)]
    rintro ⟨_, μ, hμ, hbad | hbad⟩
    · have hpos := hpoly (-1) (Or.inl rfl) _ ((exp_mode_mem_Ioo_iff (h_t := 67 / 100)
        (Dᵤ := exampleOneGM.Du) (by norm_num) (by simp)).mp
        (pos_of_mem_ecdfRetainedModesFinset hμ))
      linarith
    · have hpos := hpoly 1 (Or.inr rfl) _ ((exp_mode_mem_Ioo_iff (h_t := 67 / 100)
        (Dᵤ := exampleOneGM.Du) (by norm_num) (by simp)).mp
        (pos_of_mem_ecdfRetainedModesFinset hμ))
      linarith
  have hkin := exampleOne_continuous_turing_stable_witness.1
  have hsf : 1 - (67 / 100 : ℝ) * gmReactionJacobian exampleOneGM 0 0 ≠ 0 := by
    rw [h00]; norm_num
  have hns_ase : s.reactionClass ≠ .ase := by rcases hs with rfl | rfl <;> simp
  have hndisc : ¬ HasDiscreteTuringInstabilityOn (ecdfRetainedModes Nx Ny M hₓ hᵧ)
      (modalAmpMatrix .ex s (67 / 100) exampleOneGM.Du exampleOneGM.Dv
        (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
        (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1)) := by
    rwa [← exModalCriterion_iff_hasDiscreteTuringInstabilityOn Nx Ny M hₓ hᵧ s
      (by norm_num) (by simp) (by simp) hkin (fun _ ↦ hsf) (fun h ↦ absurd h hns_ase)]
  have hstab : IsStableOnMode (reactionJacobian s (67 / 100)
      (gmReactionJacobian exampleOneGM 0 0) (gmReactionJacobian exampleOneGM 0 1)
      (gmReactionJacobian exampleOneGM 1 0) (gmReactionJacobian exampleOneGM 1 1)) := by
    rcases hs with rfl | rfl
    · exact tab_hom_thresholds_exampleOne.2.2.2.2.2.2.1
    · exact tab_hom_thresholds_exampleOne.2.2.2.2.2.2.2.1
  have hcol : gmEXRegionColour Nx Ny M hₓ hᵧ s exampleOneGM.Du exampleOneGM.Dv
      exampleOneGM.gamma exampleOneGM.c (67 / 100) (exampleOneGM.a, exampleOneGM.b) = .grey := by
    rw [gmEXRegionColour_def, classifyRegionColour_eq_grey_iff, mem_gmContTuringRegion_iff,
      mem_gmEXModalTuringRegion_iff]
    exact ⟨⟨by norm_num, hkin, fun _ ↦ hsf, fun h ↦ absurd h hns_ase, hstab⟩,
      exampleOne_continuous_turing_stable_witness.2.2.2.2.1, hncrit⟩
  exact ⟨hpoly, hmarg, hndisc, hcol⟩

/-- Concrete `[0, 10]^2` (`h = 0.1`, `M = 500`, `N = 99` or `N = 100`) modal diagnostic witness for
Example 1 at `h_t = 0.67`: `EX-EE` produces a spurious `F₂`-driven instability (`.orange`), while
`EX-SE` and `EX-PE` keep both margins positive (`.grey`). -/
theorem exampleOne_ex_diagnostics_unitTen {N : ℕ} (hNlo : 99 ≤ N) (hNhi : N ≤ 100) :
    let p := exampleOneGM
    let J := gmReactionJacobian p
    exMarginTwo N N 500 (1 / 10) (1 / 10) .ee (67 / 100) p.Du p.Dv
        (J 0 0) (J 0 1) (J 1 0) (J 1 1) < 0 ∧
      gmEXRegionColour N N 500 (1 / 10) (1 / 10) .ee p.Du p.Dv p.gamma p.c
        (67 / 100) (p.a, p.b) = .orange ∧
      0 < exMarginOneAll N N 500 (1 / 10) (1 / 10) .se (67 / 100) p.Du p.Dv
        (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
      0 < exMarginTwo N N 500 (1 / 10) (1 / 10) .se (67 / 100) p.Du p.Dv
        (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
      gmEXRegionColour N N 500 (1 / 10) (1 / 10) .se p.Du p.Dv p.gamma p.c
        (67 / 100) (p.a, p.b) = .grey ∧
      gmEXRegionColour N N 500 (1 / 10) (1 / 10) .pe p.Du p.Dv p.gamma p.c
        (67 / 100) (p.a, p.b) = .grey := by
  dsimp only
  have hmem := ecdfNeumannModeEig_sq_one_one_mem_retained (N := N) (M := 500) (h := 1 / 10)
    (by omega) (by norm_num) (by omega)
  have hbd := squareMode_one_one_bounds hNlo hNhi
  have hee := exampleOne_ex_ee_negative_of_mode_mem hmem hbd
  have hse := exampleOne_ex_se_pe_positive_all_modes N N 500 (1 / 10) (1 / 10) (Or.inl rfl)
  have hpe := exampleOne_ex_se_pe_positive_all_modes N N 500 (1 / 10) (1 / 10) (Or.inr rfl)
  have hse_m := hse.2.1 ⟨_, hmem⟩
  exact ⟨hee.1, hee.2.2, hse_m.1, hse_m.2, hse.2.2.2, hpe.2.2.2⟩

/-! ### 3. Example 2 Neighborhood Box Invariants (`[0.69, 0.70] × [1.99, 2.01]`) -/

/-- Uniform Jacobian identities and clean rational bounds across the Example 2 Gierer–Meinhardt
neighborhood box `[0.69, 0.70] × [1.99, 2.01]`. -/
theorem gmBox_invariants {a b : ℝ}
    (ha : a ∈ Set.Icc (69 / 100 : ℝ) (70 / 100))
    (hb : b ∈ Set.Icc (199 / 100 : ℝ) (201 / 100)) :
    let J := gmReactionJacobian (gmModel 1 160 5 1 (a, b))
    let fᵤ := J 0 0; let fᵥ := J 0 1; let gᵤ := J 1 0; let gᵥ := J 1 1
    fᵤ = 5 * (b - a) / (a + b) ∧ gᵥ = -(5 * b) ∧
      fᵤ * gᵥ - fᵥ * gᵤ = 25 * b ∧ fᵥ * gᵤ = -50 * b ^ 2 / (a + b) ∧
      ((238 / 100 : ℝ) ≤ fᵤ ∧ fᵤ ≤ 247 / 100) ∧
      (-(1005 / 100 : ℝ) ≤ gᵥ ∧ gᵥ ≤ -(995 / 100)) ∧
      ((4975 / 100 : ℝ) ≤ fᵤ * gᵥ - fᵥ * gᵤ ∧ fᵤ * gᵥ - fᵥ * gᵤ ≤ 5025 / 100) ∧
      ((-76 : ℝ) ≤ fᵥ * gᵤ ∧ fᵥ * gᵤ ≤ -73) := by
  dsimp only
  set p := gmModel 1 160 5 1 (a, b)
  set fᵤ : ℝ := gmReactionJacobian p 0 0
  set fᵥ : ℝ := gmReactionJacobian p 0 1
  set gᵤ : ℝ := gmReactionJacobian p 1 0
  set gᵥ : ℝ := gmReactionJacobian p 1 1
  have hab_lo : (268 / 100 : ℝ) ≤ a + b := by linarith [ha.1, hb.1]
  have hab_hi : a + b ≤ 271 / 100 := by linarith [ha.2, hb.2]
  have hab_pos : 0 < a + b := by linarith
  have hba_lo : (129 / 100 : ℝ) ≤ b - a := by linarith [ha.2, hb.1]
  have hba_hi : b - a ≤ 132 / 100 := by linarith [ha.1, hb.2]
  have hfu_eq : fᵤ = 5 * (b - a) / (a + b) := by
    change gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 0 0 = 5 * (b - a) / (a + b)
    rw [gmReactionJacobian_zero_zero, gmModel_def]; ring
  have hgv_eq : gᵥ = -(5 * b) := by
    change gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 1 1 = -(5 * b)
    rw [gmReactionJacobian_one_one, gmModel_def]; ring
  have hdet_eq : fᵤ * gᵥ - fᵥ * gᵤ = 25 * b := by
    change gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 0 0 *
        gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 1 1 -
        gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 0 1 *
        gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 1 0 = 25 * b
    rw [gmReactionJacobian_zero_zero, gmReactionJacobian_zero_one,
      gmReactionJacobian_one_zero, gmReactionJacobian_one_one, gmModel_def]
    field_simp [hab_pos.ne']; ring
  have hfvgu_eq : fᵥ * gᵤ = -50 * b ^ 2 / (a + b) := by
    change gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 0 1 *
        gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 1 0 = -50 * b ^ 2 / (a + b)
    rw [gmReactionJacobian_zero_one, gmReactionJacobian_one_zero, gmModel_def]
    field_simp [hab_pos.ne']; ring
  have hfu_lo : (238 / 100 : ℝ) ≤ fᵤ := by
    rw [hfu_eq, le_div_iff₀ hab_pos]; nlinarith
  have hfu_hi : fᵤ ≤ 247 / 100 := by
    rw [hfu_eq, div_le_iff₀ hab_pos]; nlinarith
  have hgv_lo : -(1005 / 100 : ℝ) ≤ gᵥ := by rw [hgv_eq]; linarith [hb.2]
  have hgv_hi : gᵥ ≤ -(995 / 100 : ℝ) := by rw [hgv_eq]; linarith [hb.1]
  have hdet_lo : (4975 / 100 : ℝ) ≤ fᵤ * gᵥ - fᵥ * gᵤ := by rw [hdet_eq]; linarith [hb.1]
  have hdet_hi : fᵤ * gᵥ - fᵥ * gᵤ ≤ 5025 / 100 := by rw [hdet_eq]; linarith [hb.2]
  have hfvgu_lo : (-76 : ℝ) ≤ fᵥ * gᵤ := by
    rw [hfvgu_eq, le_div_iff₀ hab_pos]
    have hb2 : b ^ 2 ≤ (201 / 100 : ℝ) ^ 2 := by nlinarith [hb.1, hb.2]
    nlinarith
  have hfvgu_hi : fᵥ * gᵤ ≤ -73 := by
    rw [hfvgu_eq, div_le_iff₀ hab_pos]
    have hb2 : (199 / 100 : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith [hb.1, hb.2]
    nlinarith
  exact ⟨hfu_eq, hgv_eq, hdet_eq, hfvgu_eq, ⟨hfu_lo, hfu_hi⟩, ⟨hgv_lo, hgv_hi⟩,
    ⟨hdet_lo, hdet_hi⟩, ⟨hfvgu_lo, hfvgu_hi⟩⟩

private lemma isStableOnMode_gmBox_all {fᵤ fᵥ gᵤ gᵥ : ℝ}
    (hfu : (238 / 100 : ℝ) ≤ fᵤ ∧ fᵤ ≤ 247 / 100)
    (hgv : -(1005 / 100 : ℝ) ≤ gᵥ ∧ gᵥ ≤ -(995 / 100))
    (hdet : (4975 / 100 : ℝ) ≤ fᵤ * gᵥ - fᵥ * gᵤ ∧ fᵤ * gᵥ - fᵥ * gᵤ ≤ 5025 / 100)
    (hfvgu : (-76 : ℝ) ≤ fᵥ * gᵤ ∧ fᵥ * gᵤ ≤ -73) :
    IsKineticStable fᵤ fᵥ gᵤ gᵥ ∧
      ∀ s : ReactionScheme, IsStableOnMode (reactionJacobian s (1 / 20) fᵤ fᵥ gᵤ gᵥ) := by
  have hkin : IsKineticStable fᵤ fᵥ gᵤ gᵥ := ⟨by linarith, by linarith⟩
  refine ⟨hkin, fun s ↦ ?_⟩
  rw [isStableOnMode_iff_jury, juryOne_def, juryTwo_def, juryThree_def]
  have hsf : (0 : ℝ) < 1 - 1 / 20 * fᵤ := by linarith
  have hsg : (0 : ℝ) < 1 - 1 / 20 * gᵥ := by linarith
  have h_se : ∀ s' : ReactionScheme, s' = .se ∨ s' = .pe →
      let A := reactionJacobian s' (1 / 20) fᵤ fᵥ gᵤ gᵥ
      0 < 1 - A.trace + A.det ∧ 0 < 1 + A.trace + A.det ∧ 0 < 1 - A.det := by
    intro s' hs'
    rcases hs' with rfl | rfl <;> [skip; rw [reactionJacobian_pe_eq]]
    all_goals
    · dsimp only
      rw [reactionJacobian_se_trace hsf.ne', reactionJacobian_se_det hsf.ne']
      have hsf20 : (20 : ℝ) - fᵤ ≠ 0 := by linarith
      have e1 : 1 - (2 + 1 / 20 * (gᵥ - fᵤ) - (1 / 20) ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ)) /
          (1 - 1 / 20 * fᵤ) + (1 + 1 / 20 * gᵥ) / (1 - 1 / 20 * fᵤ) =
          (1 / 20) ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) / (1 - 1 / 20 * fᵤ) := by
        field_simp [hsf20]; ring
      have e2 : 1 + (2 + 1 / 20 * (gᵥ - fᵤ) - (1 / 20) ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ)) /
          (1 - 1 / 20 * fᵤ) + (1 + 1 / 20 * gᵥ) / (1 - 1 / 20 * fᵤ) =
          (4 - 2 * (1 / 20) * fᵤ + 2 * (1 / 20) * gᵥ -
            (1 / 20) ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ)) / (1 - 1 / 20 * fᵤ) := by
        field_simp [hsf20]; ring
      have e3 : 1 - (1 + 1 / 20 * gᵥ) / (1 - 1 / 20 * fᵤ) =
          (-(1 / 20) * (fᵤ + gᵥ)) / (1 - 1 / 20 * fᵤ) := by
        field_simp [hsf20]; ring
      rw [e1, e2, e3]
      exact ⟨div_pos (by nlinarith) hsf, div_pos (by nlinarith) hsf, div_pos (by nlinarith) hsf⟩
  have h_ase : ∀ s' : ReactionScheme, s' = .ase ∨ s' = .ape →
      let A := reactionJacobian s' (1 / 20) fᵤ fᵥ gᵤ gᵥ
      0 < 1 - A.trace + A.det ∧ 0 < 1 + A.trace + A.det ∧ 0 < 1 - A.det := by
    intro s' hs'
    rcases hs' with rfl | rfl <;> [skip; rw [reactionJacobian_ape_eq]]
    all_goals
    · dsimp only
      rw [reactionJacobian_ase_trace hsg.ne', reactionJacobian_ase_det hsg.ne']
      have hsg20 : (20 : ℝ) - gᵥ ≠ 0 := by linarith
      have e1 : 1 - (2 + 1 / 20 * (fᵤ - gᵥ) - (1 / 20) ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ)) /
          (1 - 1 / 20 * gᵥ) + (1 + 1 / 20 * fᵤ) / (1 - 1 / 20 * gᵥ) =
          (1 / 20) ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) / (1 - 1 / 20 * gᵥ) := by
        field_simp [hsg20]; ring
      have e2 : 1 + (2 + 1 / 20 * (fᵤ - gᵥ) - (1 / 20) ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ)) /
          (1 - 1 / 20 * gᵥ) + (1 + 1 / 20 * fᵤ) / (1 - 1 / 20 * gᵥ) =
          (4 + 2 * (1 / 20) * fᵤ - 2 * (1 / 20) * gᵥ -
            (1 / 20) ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ)) / (1 - 1 / 20 * gᵥ) := by
        field_simp [hsg20]; ring
      have e3 : 1 - (1 + 1 / 20 * fᵤ) / (1 - 1 / 20 * gᵥ) =
          (-(1 / 20) * (fᵤ + gᵥ)) / (1 - 1 / 20 * gᵥ) := by
        field_simp [hsg20]; ring
      rw [e1, e2, e3]
      exact ⟨div_pos (by nlinarith) hsg, div_pos (by nlinarith) hsg, div_pos (by nlinarith) hsg⟩
  have h_ev : ∀ s' : ReactionScheme,
      s' = .evse ∨ s' = .evpe ∨ s' = .evase ∨ s' = .evape →
      let A := reactionJacobian s' (1 / 20) fᵤ fᵥ gᵤ gᵥ
      0 < 1 - A.trace + A.det ∧ 0 < 1 + A.trace + A.det ∧ 0 < 1 - A.det := by
    intro s' hs'
    dsimp only
    have hrew : (reactionJacobian s' (1 / 20) fᵤ fᵥ gᵤ gᵥ).trace =
          2 + 1 / 20 * (fᵤ + gᵥ) + (1 / 20) ^ 2 * fᵥ * gᵤ ∧
        (reactionJacobian s' (1 / 20) fᵤ fᵥ gᵤ gᵥ).det =
          (1 + 1 / 20 * fᵤ) * (1 + 1 / 20 * gᵥ) := by
      rcases hs' with rfl | rfl | rfl | rfl
      · exact ⟨reactionJacobian_evse_trace .., reactionJacobian_evse_det ..⟩
      · rw [reactionJacobian_evpe_eq]
        exact ⟨reactionJacobian_evse_trace .., reactionJacobian_evse_det ..⟩
      · exact ⟨reactionJacobian_evase_trace .., reactionJacobian_evase_det ..⟩
      · rw [reactionJacobian_evape_eq]
        exact ⟨reactionJacobian_evase_trace .., reactionJacobian_evase_det ..⟩
    rw [hrew.1, hrew.2]
    have hid1 : 1 - (2 + 1 / 20 * (fᵤ + gᵥ) + (1 / 20) ^ 2 * fᵥ * gᵤ) +
        (1 + 1 / 20 * fᵤ) * (1 + 1 / 20 * gᵥ) = (1 / 20) ^ 2 * (fᵤ * gᵥ - fᵥ * gᵤ) := by ring
    have hid2 : 1 + (2 + 1 / 20 * (fᵤ + gᵥ) + (1 / 20) ^ 2 * fᵥ * gᵤ) +
        (1 + 1 / 20 * fᵤ) * (1 + 1 / 20 * gᵥ) =
        4 + 2 / 20 * (fᵤ + gᵥ) + (1 / 20) ^ 2 * ((fᵤ * gᵥ - fᵥ * gᵤ) + 2 * (fᵥ * gᵤ)) := by
      ring
    have hid3 : 1 - (1 + 1 / 20 * fᵤ) * (1 + 1 / 20 * gᵥ) =
        -(1 / 20) * (fᵤ + gᵥ) - (1 / 20) ^ 2 * ((fᵤ * gᵥ - fᵥ * gᵤ) + fᵥ * gᵤ) := by ring
    rw [hid1, hid2, hid3]
    exact ⟨by linarith, by linarith, by linarith⟩
  cases s with
  | ee =>
    rw [reactionJacobian_ee_trace, reactionJacobian_ee_det]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  | se => exact h_se .se (Or.inl rfl)
  | pe => exact h_se .pe (Or.inr rfl)
  | ase => exact h_ase .ase (Or.inl rfl)
  | ape => exact h_ase .ape (Or.inr rfl)
  | evse => exact h_ev .evse (Or.inl rfl)
  | evpe => exact h_ev .evpe (Or.inr (Or.inl rfl))
  | evase => exact h_ev .evase (Or.inr (Or.inr (Or.inl rfl)))
  | evape => exact h_ev .evape (Or.inr (Or.inr (Or.inr rfl)))

/-- Every `(a, b) ∈ [0.69, 0.70] × [1.99, 2.01]` is kinetically stable and homogeneously
admissible across all nine splitting reaction schemes at `h_t = 1/20`. -/
theorem gmBox_kinetic_and_hom_stable {a b : ℝ}
    (ha : a ∈ Set.Icc (69 / 100 : ℝ) (70 / 100))
    (hb : b ∈ Set.Icc (199 / 100 : ℝ) (201 / 100)) :
    let J := gmReactionJacobian (gmModel 1 160 5 1 (a, b))
    IsKineticStable (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
      ∀ s : ReactionScheme, IsStableOnMode (reactionJacobian s (1 / 20) (J 0 0) (J 0 1)
        (J 1 0) (J 1 1)) := by
  obtain ⟨_, _, _, _, hfu, hgv, hdet, hfvgu⟩ := gmBox_invariants ha hb
  exact isStableOnMode_gmBox_all hfu hgv hdet hfvgu

/-! ### 4. Example 2 (`EX-S` and `IE-S`) Box Estimates and Classifications -/

private lemma exGenPoly_detect_neg_of_bounds
    {a11 a22 detA x x160 : ℝ} (a11_lb a22_lb a22_ub det_lb det_ub : ℝ)
    (hx_lo : 9775 / 10000 ≤ x) (hx_hi : x ≤ 1) (hx160_nn : 0 ≤ x160) (hx160_hi : x160 ≤ 5 / 19)
    (ha11_nn : 0 ≤ a11_lb) (ha11 : a11_lb ≤ a11) (ha22_l : a22_lb ≤ a22) (ha22_u : a22 ≤ a22_ub)
    (hdet_nn : 0 ≤ det_lb) (hdet_l : det_lb ≤ detA) (hdet_u : detA ≤ det_ub)
    (hdiff_nn : 0 ≤ det_lb * (9775 / 10000) - a22_ub)
    (hval : 1 - a11_lb * (9775 / 10000) + (det_ub - a22_lb) * (5 / 19) < 0) :
    1 - a11 * x + (detA * x - a22) * x160 < 0 := by
  have h1 : a11_lb * (9775 / 10000) ≤ a11 * x :=
    mul_le_mul ha11 hx_lo (by norm_num) (le_trans ha11_nn ha11)
  have h2 : det_lb * (9775 / 10000) ≤ detA * x :=
    mul_le_mul hdet_l hx_lo (by norm_num) (le_trans hdet_nn hdet_l)
  have h3 : 0 ≤ detA * x - a22 := by linarith
  have h4 : detA * x ≤ detA := mul_le_of_le_one_right (le_trans hdet_nn hdet_l) hx_hi
  have h5 : detA * x - a22 ≤ det_ub - a22_lb := by linarith
  have h6 : (detA * x - a22) * x160 ≤ (det_ub - a22_lb) * (5 / 19) :=
    mul_le_mul h5 hx160_hi hx160_nn (by linarith)
  linarith

private lemma exGenPoly_gmBox_detect_neg_se {fᵤ fᵥ gᵤ gᵥ μ x : ℝ}
    (hfu_lo : 238 / 100 ≤ fᵤ) (hfu_hi : fᵤ ≤ 247 / 100)
    (hgv_lo : -(1005 / 100) ≤ gᵥ) (hgv_hi : gᵥ ≤ -(995 / 100))
    (hfvgu_lo : -76 ≤ fᵥ * gᵤ) (hfvgu_hi : fᵥ * gᵤ ≤ -73)
    (hx_lo : 9775 / 10000 ≤ x) (hx_le_one : x ≤ 1)
    (hx160_nn : 0 ≤ x ^ (160 : ℝ)) (hx160_hi : x ^ (160 : ℝ) ≤ 5 / 19)
    (hx_eq_def : x = Real.exp (-(1 / 20) * 1 * μ)) :
    exGenPoly .se (-1) (1 / 20) fᵤ fᵥ gᵤ gᵥ 160 (Real.exp (-(1 / 20) * 1 * μ)) < 0 := by
  have hx_pos : 0 < x := hx_eq_def ▸ Real.exp_pos _
  have hx161_eq : x ^ ((1 : ℝ) + 160) = x * x ^ (160 : ℝ) := by
    rw [Real.rpow_add hx_pos, Real.rpow_one]
  rw [← hx_eq_def, exGenPoly_def, hx161_eq]
  have hid : ∀ a11 a22 detA : ℝ,
      1 + (-1) * a11 * x + (-1) * a22 * x ^ (160 : ℝ) + detA * (x * x ^ (160 : ℝ)) =
        1 - a11 * x + (detA * x - a22) * x ^ (160 : ℝ) := fun _ _ _ ↦ by ring
  rw [hid]
  have hsf_pos : 0 < 1 - 1 / 20 * fᵤ := by linarith
  simp only [reactionJacobian_se_zero_zero, reactionJacobian_se_one_one,
    reactionJacobian_se_det hsf_pos.ne']
  set invf : ℝ := (1 - 1 / 20 * fᵤ)⁻¹
  have hinv_lo : (1135 / 1000 : ℝ) ≤ invf := by
    dsimp [invf]; rw [inv_eq_one_div, le_div_iff₀ hsf_pos]; nlinarith
  have hinv_hi : invf ≤ 1141 / 1000 := by
    dsimp [invf]; rw [inv_eq_one_div, div_le_iff₀ hsf_pos]; nlinarith
  have ha11_eq : 1 / (1 - 1 / 20 * fᵤ) = invf := one_div _
  have ha22_eq : 1 + 1 / 20 * gᵥ + (1 / 20) ^ 2 * gᵤ * fᵥ / (1 - 1 / 20 * fᵤ) =
      1 + 1 / 20 * gᵥ + (1 / 20) ^ 2 * ((fᵥ * gᵤ) * invf) := by
    dsimp [invf]; rw [div_eq_mul_inv]; ring
  have hdet_eq : (1 + 1 / 20 * gᵥ) / (1 - 1 / 20 * fᵤ) = (1 + 1 / 20 * gᵥ) * invf := by
    dsimp [invf]; rw [div_eq_mul_inv]
  rw [ha11_eq, ha22_eq, hdet_eq]
  have hprod_lo : (-76 : ℝ) * (1141 / 1000) ≤ (fᵥ * gᵤ) * invf := by nlinarith
  have hprod_hi : (fᵥ * gᵤ) * invf ≤ -73 * (1135 / 1000) := by nlinarith
  have hdet_l : (1 + 1 / 20 * (-(1005 / 100 : ℝ))) * (1135 / 1000) ≤
      (1 + 1 / 20 * gᵥ) * invf := by nlinarith
  have hdet_u : (1 + 1 / 20 * gᵥ) * invf ≤
      (1 + 1 / 20 * (-(995 / 100 : ℝ))) * (1141 / 1000) := by nlinarith
  exact exGenPoly_detect_neg_of_bounds (1135 / 1000) (2807 / 10000) (2955 / 10000)
    (564 / 1000) (574 / 1000) hx_lo hx_le_one hx160_nn hx160_hi (by norm_num) hinv_lo
    (by linarith) (by linarith) (by norm_num) (by linarith [hdet_l]) (by linarith [hdet_u])
    (by norm_num) (by norm_num)

private lemma exGenPoly_gmBox_detect_neg_core {s : ReactionScheme}
    (hs : s = .ee ∨ s = .se ∨ s = .pe ∨ s = .evse ∨ s = .evpe) {fᵤ fᵥ gᵤ gᵥ μ : ℝ}
    (hfu : (238 / 100 : ℝ) ≤ fᵤ ∧ fᵤ ≤ 247 / 100)
    (hgv : -(1005 / 100 : ℝ) ≤ gᵥ ∧ gᵥ ≤ -(995 / 100))
    (hdet : (4975 / 100 : ℝ) ≤ fᵤ * gᵥ - fᵥ * gᵤ ∧ fᵤ * gᵥ - fᵥ * gᵤ ≤ 5025 / 100)
    (hfvgu : (-76 : ℝ) ≤ fᵥ * gᵤ ∧ fᵥ * gᵤ ≤ -73)
    (hμ : μ ∈ Set.Icc (35 / 100 : ℝ) (45 / 100)) :
    turingPoly 1 160 fᵤ fᵥ gᵤ gᵥ μ < 0 ∧
      exGenPoly s (-1) (1 / 20) fᵤ fᵥ gᵤ gᵥ 160 (Real.exp (-(1 / 20) * 1 * μ)) < 0 := by
  obtain ⟨hfu_lo, hfu_hi⟩ := hfu
  obtain ⟨hgv_lo, hgv_hi⟩ := hgv
  obtain ⟨hdet_lo, hdet_hi⟩ := hdet
  obtain ⟨hfvgu_lo, hfvgu_hi⟩ := hfvgu
  have htur : turingPoly 1 160 fᵤ fᵥ gᵤ gᵥ μ < 0 := by
    rw [turingPoly_def]
    have hμsq : μ ^ 2 ≤ (45 / 100 : ℝ) ^ 2 := by nlinarith [hμ.1, hμ.2]
    have hm_lo : (37075 / 100 : ℝ) ≤ 1 * gᵥ + 160 * fᵤ := by linarith
    have hm_mul : (37075 / 100 : ℝ) * (35 / 100) ≤ (1 * gᵥ + 160 * fᵤ) * μ :=
      mul_le_mul hm_lo hμ.1 (by norm_num) (by linarith)
    linarith [show (1 : ℝ) * 160 * (45 / 100) ^ 2 - (37075 / 100) * (35 / 100) + 5025 / 100 < 0
      by norm_num]
  refine ⟨htur, ?_⟩
  set x : ℝ := Real.exp (-(1 / 20) * 1 * μ)
  have hx_bd := exp_neg_bounds_of_nonneg (t := (1 / 20) * μ) (by linarith [hμ.1])
  have hx_eq : x = Real.exp (-((1 / 20) * μ)) := by dsimp [x]; congr 1; ring
  have hx_lo : (9775 / 10000 : ℝ) ≤ x := by rw [hx_eq]; linarith [hx_bd.1, hμ.2]
  have hx_le_one : x ≤ 1 := by rw [hx_eq, Real.exp_le_one_iff]; linarith [hμ.1]
  have hx160_eq : x ^ (160 : ℝ) = Real.exp (-(8 * μ)) := by
    dsimp [x]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; congr 1; ring
  have hx160_hi : x ^ (160 : ℝ) ≤ 5 / 19 := by
    rw [hx160_eq]
    have hx8 := (exp_neg_bounds_of_nonneg (t := 8 * μ) (by linarith [hμ.1])).2
    have hden : (19 / 5 : ℝ) ≤ 1 + 8 * μ := by linarith [hμ.1]
    have hdiv : 1 / (1 + 8 * μ) ≤ 1 / (19 / 5 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith
  have hx160_nn : 0 ≤ x ^ (160 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
  have hx161_eq : x ^ ((1 : ℝ) + 160) = x * x ^ (160 : ℝ) := by
    rw [Real.rpow_add (Real.exp_pos _), Real.rpow_one]
  have hid : ∀ a11 a22 detA : ℝ,
      1 + (-1) * a11 * x + (-1) * a22 * x ^ (160 : ℝ) + detA * (x * x ^ (160 : ℝ)) =
        1 - a11 * x + (detA * x - a22) * x ^ (160 : ℝ) := fun _ _ _ ↦ by ring
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · rw [exGenPoly_def, hx161_eq, hid]
    simp only [reactionJacobian_ee_zero_zero, reactionJacobian_ee_one_one, reactionJacobian_ee_det]
    exact exGenPoly_detect_neg_of_bounds (1119 / 1000) (4975 / 10000) (5025 / 10000)
      (74 / 100) (76 / 100) hx_lo hx_le_one hx160_nn hx160_hi (by norm_num) (by linarith)
      (by linarith) (by linarith) (by norm_num) (by linarith) (by linarith) (by norm_num)
      (by norm_num)
  · exact exGenPoly_gmBox_detect_neg_se hfu_lo hfu_hi hgv_lo hgv_hi hfvgu_lo hfvgu_hi
      hx_lo hx_le_one hx160_nn hx160_hi rfl
  · rw [exGenPoly_pe_eq]
    exact exGenPoly_gmBox_detect_neg_se hfu_lo hfu_hi hgv_lo hgv_hi hfvgu_lo hfvgu_hi
      hx_lo hx_le_one hx160_nn hx160_hi rfl
  · rw [exGenPoly_def, hx161_eq, hid]
    simp only [reactionJacobian_evse_zero_zero, reactionJacobian_evse_one_one,
      reactionJacobian_evse_det]
    exact exGenPoly_detect_neg_of_bounds (1119 / 1000) (3075 / 10000) (3200 / 10000)
      (556 / 1000) (565 / 1000) hx_lo hx_le_one hx160_nn hx160_hi (by norm_num) (by linarith)
      (by linarith) (by linarith) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
      (by norm_num)
  · rw [exGenPoly_evpe_eq, exGenPoly_def, hx161_eq, hid]
    simp only [reactionJacobian_evse_zero_zero, reactionJacobian_evse_one_one,
      reactionJacobian_evse_det]
    exact exGenPoly_detect_neg_of_bounds (1119 / 1000) (3075 / 10000) (3200 / 10000)
      (556 / 1000) (565 / 1000) hx_lo hx_le_one hx160_nn hx160_hi (by norm_num) (by linarith)
      (by linarith) (by linarith) (by norm_num) (by nlinarith) (by nlinarith) (by norm_num)
      (by norm_num)

private lemma exGenPoly_gmBox_detect_neg {s : ReactionScheme}
    (hs : s = .ee ∨ s = .se ∨ s = .pe ∨ s = .evse ∨ s = .evpe) {a b μ : ℝ}
    (ha : a ∈ Set.Icc (69 / 100 : ℝ) (70 / 100))
    (hb : b ∈ Set.Icc (199 / 100 : ℝ) (201 / 100))
    (hμ : μ ∈ Set.Icc (35 / 100 : ℝ) (45 / 100)) :
    let J := gmReactionJacobian (gmModel 1 160 5 1 (a, b))
    turingPoly 1 160 (J 0 0) (J 0 1) (J 1 0) (J 1 1) μ < 0 ∧
      exGenPoly s (-1) (1 / 20) (J 0 0) (J 0 1) (J 1 0) (J 1 1) 160
        (Real.exp (-(1 / 20) * 1 * μ)) < 0 := by
  obtain ⟨_, _, _, _, hfu, hgv, hdet, hfvgu⟩ := gmBox_invariants ha hb
  exact exGenPoly_gmBox_detect_neg_core hs hfu hgv hdet hfvgu hμ

private lemma exGenPoly_suppress_pos_of_bounds {σ x a11 a22 detA : ℝ}
    (hσ : σ = -1 ∨ σ = 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (ha11_pos : 0 < a11) (ha11_lt : a11 < 1) (ha22_nn : 0 ≤ a22) (ha22_le : a22 ≤ 7 / 10)
    (hdet_gap : 0 ≤ (97 / 100 : ℝ) * detA - a22) :
    0 < 1 + σ * a11 * x + σ * a22 * x ^ (160 : ℕ) + detA * x ^ (1 + 160) := by
  have hx160_nn : 0 ≤ x ^ (160 : ℕ) := pow_nonneg hx.1.le 160
  have hx161_nn : 0 ≤ x ^ (1 + 160) := pow_nonneg hx.1.le 161
  have hdet_nn : 0 ≤ detA := by nlinarith
  rcases hσ with rfl | rfl
  · by_cases hle : x ≤ 97 / 100
    · have hx160_le : x ^ 160 ≤ (97 / 100 : ℝ) ^ 160 := pow_le_pow_left₀ hx.1.le hle 160
      have h1 : (0 : ℝ) < 1 - 1 * (97 / 100) - (7 / 10) * (97 / 100) ^ 160 := by norm_num
      nlinarith [mul_nonneg hdet_nn hx161_nn]
    · push Not at hle
      have hx161_eq : x ^ (1 + 160) = x * x ^ 160 := by ring
      rw [hx161_eq]
      have hsum : 1 + (-1) * a11 * x + (-1) * a22 * x ^ 160 + detA * (x * x ^ 160) =
          (1 - a11 * x) + (detA * x - a22) * x ^ 160 := by ring
      rw [hsum]
      have h1 : 0 < 1 - a11 * x := by nlinarith [hx.2]
      have h2 : 0 ≤ (detA * x - a22) * x ^ 160 := mul_nonneg (by nlinarith) hx160_nn
      linarith
  · nlinarith [mul_nonneg ha11_pos.le hx.1.le, mul_nonneg ha22_nn hx160_nn,
      mul_nonneg hdet_nn hx161_nn]

private lemma exGenPoly_gmBox_suppress_pos {s : ReactionScheme}
    (hs : s = .ase ∨ s = .ape ∨ s = .evase ∨ s = .evape) {a b : ℝ}
    (ha : a ∈ Set.Icc (69 / 100 : ℝ) (70 / 100))
    (hb : b ∈ Set.Icc (199 / 100 : ℝ) (201 / 100))
    {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let J := gmReactionJacobian (gmModel 1 160 5 1 (a, b))
    0 < exGenPoly s σ (1 / 20) (J 0 0) (J 0 1) (J 1 0) (J 1 1) 160 x := by
  dsimp only
  obtain ⟨hfu_eq, hgv_eq, _, hfvgu_eq, ⟨hfu_lo, hfu_hi⟩, ⟨hgv_lo, hgv_hi⟩, _,
    ⟨hfvgu_lo, hfvgu_hi⟩⟩ := gmBox_invariants ha hb
  set fᵤ : ℝ := gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 0 0
  set fᵥ : ℝ := gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 0 1
  set gᵤ : ℝ := gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 1 0
  set gᵥ : ℝ := gmReactionJacobian (gmModel 1 160 5 1 (a, b)) 1 1
  have hab_pos : 0 < a + b := by linarith [ha.1, hb.1]
  have h160 : (160 : ℝ) = ((160 : ℕ) : ℝ) := by norm_num
  have have_ase : ∀ s' : ReactionScheme, s' = .ase ∨ s' = .ape →
      0 < exGenPoly s' σ (1 / 20) fᵤ fᵥ gᵤ gᵥ 160 x := by
    intro s' hs'
    rcases hs' with rfl | rfl <;> [skip; rw [exGenPoly_ape_eq]]
    all_goals
    · rw [h160, exGenPoly_nat_eq_poly]
      have hsg_lo : 1 + 1 / 4 * (199 / 100 : ℝ) ≤ 1 - 1 / 20 * gᵥ := by linarith
      have hsg_pos : 0 < 1 - 1 / 20 * gᵥ := by linarith
      simp only [reactionJacobian_ase_zero_zero, reactionJacobian_ase_one_one,
        reactionJacobian_ase_det hsg_pos.ne']
      set a11 := 1 + 1 / 20 * fᵤ + (1 / 20) ^ 2 * fᵥ * gᵤ / (1 - 1 / 20 * gᵥ)
      set a22 := 1 / (1 - 1 / 20 * gᵥ)
      set detA := (1 + 1 / 20 * fᵤ) / (1 - 1 / 20 * gᵥ)
      have ha11_lt : a11 < 1 := by
        have hid : a11 = 1 + (1 / 4) * ((b - b ^ 2 / 4) - a * (1 + b / 4)) /
            ((a + b) * (1 - 1 / 20 * gᵥ)) := by
          have hden_eq : (1 - 1 / 20 * -(5 * b)) = (4 + b) / 4 := by ring
          have h4b : (4 : ℝ) + b ≠ 0 := by linarith [hb.1]
          dsimp [a11]; rw [hfu_eq, mul_assoc ((1 / 20 : ℝ) ^ 2), hfvgu_eq, hgv_eq, hden_eq]
          field_simp [hab_pos.ne', h4b]; ring
        have hnum : (b - b ^ 2 / 4) - a * (1 + b / 4) < 0 := by
          have hb2 : b - b ^ 2 / 4 ≤ 1 := by nlinarith [sq_nonneg (b - 2)]
          have ha2 : 69 / 100 * (1 + (199 / 100) / 4) ≤ a * (1 + b / 4) := by
            nlinarith [ha.1, hb.1]
          linarith
        rw [hid]
        linarith [div_neg_of_neg_of_pos (by linarith : (1 / 4 : ℝ) * ((b - b ^ 2 / 4) -
          a * (1 + b / 4)) < 0) (mul_pos hab_pos hsg_pos)]
      have ha11_pos : 0 < a11 := by
        have hdiv : (-76 : ℝ) / (1 + 1 / 4 * (199 / 100)) ≤ fᵥ * gᵤ / (1 - 1 / 20 * gᵥ) := by
          rw [div_le_div_iff₀ (by norm_num) hsg_pos]; nlinarith
        dsimp [a11]; rw [mul_assoc ((1 / 20 : ℝ) ^ 2), mul_div_assoc]; linarith
      have ha22_nn : 0 ≤ a22 := by dsimp [a22]; positivity
      have ha22_le : a22 ≤ 7 / 10 := by dsimp [a22]; rw [div_le_iff₀ hsg_pos]; linarith
      have hdet_gap : 0 ≤ (97 / 100 : ℝ) * detA - a22 := by
        dsimp [detA, a22]
        have hfac : (97 / 100 : ℝ) * ((1 + 1 / 20 * fᵤ) / (1 - 1 / 20 * gᵥ)) -
            1 / (1 - 1 / 20 * gᵥ) =
            ((97 / 100) * (1 + 1 / 20 * fᵤ) - 1) / (1 - 1 / 20 * gᵥ) := by
          field_simp [hsg_pos.ne']
        rw [hfac]
        exact div_nonneg (by linarith) hsg_pos.le
      exact exGenPoly_suppress_pos_of_bounds hσ hx ha11_pos ha11_lt ha22_nn ha22_le hdet_gap
  have have_evase : ∀ s' : ReactionScheme, s' = .evase ∨ s' = .evape →
      0 < exGenPoly s' σ (1 / 20) fᵤ fᵥ gᵤ gᵥ 160 x := by
    intro s' hs'
    rcases hs' with rfl | rfl <;> [skip; rw [exGenPoly_evape_eq]]
    all_goals
    · rw [h160, exGenPoly_nat_eq_poly]
      simp only [reactionJacobian_evase_zero_zero, reactionJacobian_evase_one_one,
        reactionJacobian_evase_det]
      set a11 := 1 + 1 / 20 * fᵤ + (1 / 20) ^ 2 * fᵥ * gᵤ
      set a22 := 1 + 1 / 20 * gᵥ
      set detA := (1 + 1 / 20 * fᵤ) * (1 + 1 / 20 * gᵥ)
      have ha11_lt : a11 < 1 := by
        have hid : a11 = 1 + (1 / 4) * (b - b ^ 2 / 2 - a) / (a + b) := by
          dsimp [a11]; rw [hfu_eq, mul_assoc ((1 / 20 : ℝ) ^ 2), hfvgu_eq]
          field_simp [hab_pos.ne']; ring
        have hnum : b - b ^ 2 / 2 - a < 0 := by nlinarith [sq_nonneg (b - 1), ha.1]
        rw [hid]
        linarith [div_neg_of_neg_of_pos (by linarith : (1 / 4 : ℝ) * (b - b ^ 2 / 2 - a) < 0)
          hab_pos]
      have ha11_pos : 0 < a11 := by dsimp [a11]; linarith
      have ha22_nn : 0 ≤ a22 := by dsimp [a22]; linarith
      have ha22_le : a22 ≤ 7 / 10 := by dsimp [a22]; linarith
      have hdet_gap : 0 ≤ (97 / 100 : ℝ) * detA - a22 := by
        dsimp [detA, a22]
        have hfac : (97 / 100 : ℝ) * ((1 + 1 / 20 * fᵤ) * (1 + 1 / 20 * gᵥ)) -
            (1 + 1 / 20 * gᵥ) = ((97 / 100) * (1 + 1 / 20 * fᵤ) - 1) * (1 + 1 / 20 * gᵥ) := by
          ring
        rw [hfac]; exact mul_nonneg (by linarith) ha22_nn
      exact exGenPoly_suppress_pos_of_bounds hσ hx ha11_pos ha11_lt ha22_nn ha22_le hdet_gap
  rcases hs with rfl | rfl | rfl | rfl
  · exact have_ase .ase (Or.inl rfl)
  · exact have_ase .ape (Or.inr rfl)
  · exact have_evase .evase (Or.inl rfl)
  · exact have_evase .evape (Or.inr rfl)

/-- Every `(a, b) ∈ [0.69, 0.70] × [1.99, 2.01]` lies inside the continuous Gierer–Meinhardt
Turing region `gmContTuringRegion 1 160 5 1`. -/
theorem gmBox_subset_contTuringRegion {a b : ℝ}
    (ha : a ∈ Set.Icc (69 / 100 : ℝ) (70 / 100))
    (hb : b ∈ Set.Icc (199 / 100 : ℝ) (201 / 100)) :
    (a, b) ∈ gmContTuringRegion 1 160 5 1 := by
  rw [mem_gmContTuringRegion_iff]
  have hkin := (gmBox_kinetic_and_hom_stable ha hb).1
  have htur := (exGenPoly_gmBox_detect_neg (s := .ee) (Or.inl rfl) ha hb
    (μ := 2 / 5) (by norm_num)).1
  exact ⟨hkin, 2 / 5, by norm_num, htur⟩

/-- For Example 2 at `h_t = 1/20`, any spatial mesh `(Nx, Ny, M, hₓ, hᵧ)` containing a retained
mode `μ ∈ [0.35, 0.45]` guarantees `μ ∈ \mathcal T_h^M`, negative Turing-band margin `m_{1,T} < 0`,
and `.green` classification for `EX-EE`, `EX-SE/PE`, and `EX-EVSE/EVPE`. -/
theorem exampleTwo_ex_turing_detect_of_mode_mem {Nx Ny M : ℕ} {hₓ hᵧ μ : ℝ}
    (hmem : μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ)
    (hμ : μ ∈ Set.Icc (35 / 100 : ℝ) (45 / 100))
    {s : ReactionScheme} (hs : s = .ee ∨ s = .se ∨ s = .pe ∨ s = .evse ∨ s = .evpe) :
    let p := exampleTwoGM
    let J := gmReactionJacobian p
    μ ∈ ecdfRetainedTuringFinset Nx Ny M hₓ hᵧ p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
      exMarginOneTuring Nx Ny M hₓ hᵧ s (1 / 20) p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1) < 0 ∧
      HasDiscreteTuringInstabilityOn (ecdfRetainedModes Nx Ny M hₓ hᵧ)
        (modalAmpMatrix .ex s (1 / 20) p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1)) ∧
      gmEXRegionColour Nx Ny M hₓ hᵧ s p.Du p.Dv p.gamma p.c (1 / 20) (p.a, p.b) = .green := by
  dsimp only
  have hmod : gmModel 1 160 5 1 (6933 / 10000, 2) = exampleTwoGM := rfl
  have hres := exGenPoly_gmBox_detect_neg hs (a := 6933 / 10000) (b := 2)
    (by norm_num) (by norm_num) hμ
  rw [hmod] at hres
  have htur_mem : μ ∈ ecdfRetainedTuringFinset Nx Ny M hₓ hᵧ exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) :=
    mem_ecdfRetainedTuringFinset_iff.mpr ⟨hmem, hres.1⟩
  have hm1 : exMarginOneTuring Nx Ny M hₓ hᵧ s (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) < 0 :=
    (exModalMargin_lt_zero_iff ⟨μ, htur_mem⟩ _).mpr ⟨μ, htur_mem, by simpa using hres.2⟩
  have hstab := tab_hom_thresholds_exampleTwo.2.2.2.2 s
  have hkin := exampleTwo_continuous_turing_unstable_witness.1
  have hcont := exampleTwo_continuous_turing_unstable_witness.2.2.1
  have hsf : 1 - (1 / 20 : ℝ) * gmReactionJacobian exampleTwoGM 0 0 ≠ 0 := by
    rw [exampleTwoGM_jacobian_entries.1]; norm_num
  have hsg : 1 - (1 / 20 : ℝ) * gmReactionJacobian exampleTwoGM 1 1 ≠ 0 := by
    rw [exampleTwoGM_jacobian_entries.2.2.2]; norm_num
  have hcrit : exModalCriterion Nx Ny M hₓ hᵧ s (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) := by
    rw [exModalCriterion_iff_exists_exGenPoly_neg (hDu := by simp)]
    exact ⟨⟨by norm_num, hkin, fun _ ↦ hsf, fun _ ↦ hsg, hstab⟩, μ, hmem,
      Or.inl (by simpa using hres.2)⟩
  have hdisc := (exModalCriterion_iff_hasDiscreteTuringInstabilityOn Nx Ny M hₓ hᵧ s
    (by norm_num) (by simp) (by simp) hkin (fun _ ↦ hsf) (fun _ ↦ hsg)).mp hcrit
  have hcol : gmEXRegionColour Nx Ny M hₓ hᵧ s exampleTwoGM.Du exampleTwoGM.Dv
      exampleTwoGM.gamma exampleTwoGM.c (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .green := by
    rw [gmEXRegionColour_def, classifyRegionColour_eq_green_iff, mem_gmContTuringRegion_iff,
      mem_gmEXModalTuringRegion_iff]
    exact ⟨⟨by norm_num, hkin, fun _ ↦ hsf, fun _ ↦ hsg, hstab⟩, hcont, hcrit⟩
  exact ⟨htur_mem, hm1, hdisc, hcol⟩

/-- For Example 2 at `h_t = 1/20`, `EX-ASE/APE` and `EX-EVASE/EVAPE` keep both `F₁` and `F₂`
strictly positive across every `x ∈ (0, 1)`, hence suppress all retained Turing modes across every
spatial mesh (`gmEXRegionColour = .blue`). -/
theorem exampleTwo_ex_ase_evase_positive_all_modes (Nx Ny M : ℕ) (hₓ hᵧ : ℝ)
    {s : ReactionScheme} (hs : s = .ase ∨ s = .ape ∨ s = .evase ∨ s = .evape) :
    let p := exampleTwoGM
    let J := gmReactionJacobian p
    (∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 < exGenPoly s σ (1 / 20) (J 0 0) (J 0 1) (J 1 0) (J 1 1) (p.Dv / p.Du) x) ∧
    ((ecdfRetainedTuringFinset Nx Ny M hₓ hᵧ p.Du p.Dv
        (J 0 0) (J 0 1) (J 1 0) (J 1 1)).Nonempty →
      0 < exMarginOneTuring Nx Ny M hₓ hᵧ s (1 / 20) p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1)) ∧
    ((ecdfRetainedModesFinset Nx Ny M hₓ hᵧ).Nonempty →
      0 < exMarginTwo Nx Ny M hₓ hᵧ s (1 / 20) p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1)) ∧
    ¬ HasDiscreteTuringInstabilityOn (ecdfRetainedModes Nx Ny M hₓ hᵧ)
        (modalAmpMatrix .ex s (1 / 20) p.Du p.Dv (J 0 0) (J 0 1) (J 1 0) (J 1 1)) ∧
    gmEXRegionColour Nx Ny M hₓ hᵧ s p.Du p.Dv p.gamma p.c (1 / 20) (p.a, p.b) = .blue := by
  dsimp only
  have hmod : gmModel 1 160 5 1 (6933 / 10000, 2) = exampleTwoGM := rfl
  have hpoly : ∀ σ : ℝ, σ = -1 ∨ σ = 1 → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 < exGenPoly s σ (1 / 20) (gmReactionJacobian exampleTwoGM 0 0)
        (gmReactionJacobian exampleTwoGM 0 1) (gmReactionJacobian exampleTwoGM 1 0)
        (gmReactionJacobian exampleTwoGM 1 1) (exampleTwoGM.Dv / exampleTwoGM.Du) x := by
    intro σ hσ x hx
    have h := exGenPoly_gmBox_suppress_pos hs (a := 6933 / 10000) (b := 2)
      (by norm_num) (by norm_num) hσ hx
    simpa [hmod] using h
  have hmarg1 : (ecdfRetainedTuringFinset Nx Ny M hₓ hᵧ exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1)).Nonempty →
      0 < exMarginOneTuring Nx Ny M hₓ hᵧ s (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
        (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
        (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) := by
    intro hne
    refine (zero_lt_exModalMargin_iff hne _).mpr fun μ hμ ↦ ?_
    have hpos_μ := pos_of_mem_ecdfRetainedModesFinset (mem_ecdfRetainedTuringFinset_iff.mp hμ).1
    exact hpoly (-1) (Or.inl rfl) _ ((exp_mode_mem_Ioo_iff (h_t := 1 / 20) (Dᵤ := exampleTwoGM.Du)
      (by norm_num) (by simp)).mp hpos_μ)
  have hmarg2 : (ecdfRetainedModesFinset Nx Ny M hₓ hᵧ).Nonempty →
      0 < exMarginTwo Nx Ny M hₓ hᵧ s (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
        (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
        (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) := by
    intro hne
    refine (zero_lt_exModalMargin_iff hne _).mpr fun μ hμ ↦ ?_
    have hpos_μ := pos_of_mem_ecdfRetainedModesFinset hμ
    exact hpoly 1 (Or.inr rfl) _ ((exp_mode_mem_Ioo_iff (h_t := 1 / 20) (Dᵤ := exampleTwoGM.Du)
      (by norm_num) (by simp)).mp hpos_μ)
  have hncrit : ¬ exModalCriterion Nx Ny M hₓ hᵧ s (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
      (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
      (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1) := by
    rw [exModalCriterion_iff_exists_exGenPoly_neg (hDu := by simp)]
    rintro ⟨_, μ, hμ, hbad | hbad⟩
    · have hpos := hpoly (-1) (Or.inl rfl) _ ((exp_mode_mem_Ioo_iff (h_t := 1 / 20)
        (Dᵤ := exampleTwoGM.Du) (by norm_num) (by simp)).mp
        (pos_of_mem_ecdfRetainedModesFinset hμ))
      linarith
    · have hpos := hpoly 1 (Or.inr rfl) _ ((exp_mode_mem_Ioo_iff (h_t := 1 / 20)
        (Dᵤ := exampleTwoGM.Du) (by norm_num) (by simp)).mp
        (pos_of_mem_ecdfRetainedModesFinset hμ))
      linarith
  have hstab := tab_hom_thresholds_exampleTwo.2.2.2.2 s
  have hkin := exampleTwo_continuous_turing_unstable_witness.1
  have hcont := exampleTwo_continuous_turing_unstable_witness.2.2.1
  have hsf : 1 - (1 / 20 : ℝ) * gmReactionJacobian exampleTwoGM 0 0 ≠ 0 := by
    rw [exampleTwoGM_jacobian_entries.1]; norm_num
  have hsg : 1 - (1 / 20 : ℝ) * gmReactionJacobian exampleTwoGM 1 1 ≠ 0 := by
    rw [exampleTwoGM_jacobian_entries.2.2.2]; norm_num
  have hndisc : ¬ HasDiscreteTuringInstabilityOn (ecdfRetainedModes Nx Ny M hₓ hᵧ)
      (modalAmpMatrix .ex s (1 / 20) exampleTwoGM.Du exampleTwoGM.Dv
        (gmReactionJacobian exampleTwoGM 0 0) (gmReactionJacobian exampleTwoGM 0 1)
        (gmReactionJacobian exampleTwoGM 1 0) (gmReactionJacobian exampleTwoGM 1 1)) := by
    rwa [← exModalCriterion_iff_hasDiscreteTuringInstabilityOn Nx Ny M hₓ hᵧ s
      (by norm_num) (by simp) (by simp) hkin (fun _ ↦ hsf) (fun _ ↦ hsg)]
  have hcol : gmEXRegionColour Nx Ny M hₓ hᵧ s exampleTwoGM.Du exampleTwoGM.Dv
      exampleTwoGM.gamma exampleTwoGM.c (1 / 20) (exampleTwoGM.a, exampleTwoGM.b) = .blue := by
    rw [gmEXRegionColour_def, classifyRegionColour_eq_blue_iff, mem_gmContTuringRegion_iff,
      mem_gmEXModalTuringRegion_iff]
    exact ⟨⟨by norm_num, hkin, fun _ ↦ hsf, fun _ ↦ hsg, hstab⟩, hcont, hncrit⟩
  exact ⟨hpoly, hmarg1, hmarg2, hndisc, hcol⟩

/-- Concrete `[0, 10]^2` (`h = 0.1`, `M = 500`, `N = 99` or `N = 100`) modal diagnostic witness for
Example 2 at `h_t = 1/20`: `EX-EE`, `EX-SE/PE`, and `EX-EVSE/EVPE` detect the Turing band
(`m_{1,T} < 0`, `.green`), whereas `EX-ASE/APE` and `EX-EVASE/EVAPE` suppress it (`0 < m_{1,T}`,
`0 < m_2`, `.blue`). -/
theorem exampleTwo_ex_diagnostics_unitTen {N : ℕ} (hNlo : 99 ≤ N) (hNhi : N ≤ 100) :
    let p := exampleTwoGM
    let J := gmReactionJacobian p
    (∀ s : ReactionScheme, s = .ee ∨ s = .se ∨ s = .pe ∨ s = .evse ∨ s = .evpe →
      exMarginOneTuring N N 500 (1 / 10) (1 / 10) s (1 / 20) p.Du p.Dv
          (J 0 0) (J 0 1) (J 1 0) (J 1 1) < 0 ∧
        gmEXRegionColour N N 500 (1 / 10) (1 / 10) s p.Du p.Dv p.gamma p.c
          (1 / 20) (p.a, p.b) = .green) ∧
    (∀ s : ReactionScheme, s = .ase ∨ s = .ape ∨ s = .evase ∨ s = .evape →
      0 < exMarginOneTuring N N 500 (1 / 10) (1 / 10) s (1 / 20) p.Du p.Dv
          (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
        0 < exMarginTwo N N 500 (1 / 10) (1 / 10) s (1 / 20) p.Du p.Dv
          (J 0 0) (J 0 1) (J 1 0) (J 1 1) ∧
        gmEXRegionColour N N 500 (1 / 10) (1 / 10) s p.Du p.Dv p.gamma p.c
          (1 / 20) (p.a, p.b) = .blue) := by
  dsimp only
  have hmem := ecdfNeumannModeEig_sq_zero_mem_retained (N := N) (M := 500) (h := 1 / 10)
    (k := ⟨2, by omega⟩) (by norm_num) (by simp) (by norm_num)
  have hbd := squareMode_two_zero_bounds hNlo hNhi
  constructor
  · intro s hs
    have h := exampleTwo_ex_turing_detect_of_mode_mem hmem hbd hs
    exact ⟨h.2.1, h.2.2.2⟩
  · intro s hs
    have h := exampleTwo_ex_ase_evase_positive_all_modes N N 500 (1 / 10) (1 / 10) hs
    have htur_mem := (exampleTwo_ex_turing_detect_of_mode_mem hmem hbd (Or.inl rfl)).1
    exact ⟨h.2.1 ⟨_, htur_mem⟩, h.2.2.1 ⟨_, hmem⟩, h.2.2.2.2⟩

/-- Uniform `EX-S` parameter-plane classification over the Gierer–Meinhardt neighborhood box
`[0.69, 0.70] × [1.99, 2.01]` at `h_t = 1/20`: for any spatial mesh retaining some mode in
`[0.35, 0.45]`, `EX-EE`, `EX-SE/PE`, and `EX-EVSE/EVPE` classify the entire box inside
`gmEXModalTuringRegion`, while for every mesh `EX-ASE/APE` and `EX-EVASE/EVAPE` omit the entire
box from `gmEXModalTuringRegion`. -/
theorem exampleTwoBox_ex_uniform_classification {a b : ℝ}
    (ha : a ∈ Set.Icc (69 / 100 : ℝ) (70 / 100))
    (hb : b ∈ Set.Icc (199 / 100 : ℝ) (201 / 100)) :
    (∀ s : ReactionScheme, s = .ee ∨ s = .se ∨ s = .pe ∨ s = .evse ∨ s = .evpe →
      ∀ (Nx Ny M : ℕ) (hₓ hᵧ μ : ℝ),
        μ ∈ ecdfRetainedModesFinset Nx Ny M hₓ hᵧ →
        μ ∈ Set.Icc (35 / 100 : ℝ) (45 / 100) →
        (a, b) ∈ gmEXModalTuringRegion Nx Ny M hₓ hᵧ s 1 160 5 1 (1 / 20)) ∧
    (∀ s : ReactionScheme, s = .ase ∨ s = .ape ∨ s = .evase ∨ s = .evape →
      ∀ (Nx Ny M : ℕ) (hₓ hᵧ : ℝ),
        (a, b) ∉ gmEXModalTuringRegion Nx Ny M hₓ hᵧ s 1 160 5 1 (1 / 20)) := by
  have hinv := gmBox_invariants ha hb
  have hsf : let J := gmReactionJacobian (gmModel 1 160 5 1 (a, b))
      1 - (1 / 20 : ℝ) * J 0 0 ≠ 0 := by linarith [hinv.2.2.2.2.1.2]
  have hsg : let J := gmReactionJacobian (gmModel 1 160 5 1 (a, b))
      1 - (1 / 20 : ℝ) * J 1 1 ≠ 0 := by linarith [hinv.2.2.2.2.2.1.2]
  have hbox_stab := gmBox_kinetic_and_hom_stable ha hb
  have hkin := hbox_stab.1
  have hhom := hbox_stab.2
  refine ⟨fun s hs Nx Ny M hₓ hᵧ μ hmem hμ ↦ ?_, fun s hs Nx Ny M hₓ hᵧ hcrit ↦ ?_⟩
  · have hneg := (exGenPoly_gmBox_detect_neg hs ha hb hμ).2
    rw [mem_gmEXModalTuringRegion_iff,
      exModalCriterion_iff_exists_exGenPoly_neg (hDu := one_ne_zero)]
    rw [show (160 : ℝ) / 1 = 160 by norm_num]
    exact ⟨⟨by norm_num, hkin, fun _ ↦ hsf, fun _ ↦ hsg, hhom s⟩, μ, hmem, Or.inl hneg⟩
  · rw [mem_gmEXModalTuringRegion_iff,
      exModalCriterion_iff_exists_exGenPoly_neg (hDu := one_ne_zero)] at hcrit
    rcases hcrit with ⟨_, μ, hmem, hbad | hbad⟩
    · have hpos := exGenPoly_gmBox_suppress_pos hs ha hb (Or.inl rfl)
        ((exp_mode_mem_Ioo_iff (h_t := 1 / 20) (Dᵤ := 1) (by norm_num) zero_lt_one).mp
          (pos_of_mem_ecdfRetainedModesFinset hmem))
      rw [show (160 : ℝ) / 1 = 160 by norm_num] at hbad
      linarith
    · have hpos := exGenPoly_gmBox_suppress_pos hs ha hb (Or.inr rfl)
        ((exp_mode_mem_Ioo_iff (h_t := 1 / 20) (Dᵤ := 1) (by norm_num) zero_lt_one).mp
          (pos_of_mem_ecdfRetainedModesFinset hmem))
      rw [show (160 : ℝ) / 1 = 160 by norm_num] at hbad
      linarith

private lemma ieAlgCriterion_gmBox_core {fᵤ fᵥ gᵤ gᵥ : ℝ}
    (hfu : (238 / 100 : ℝ) ≤ fᵤ ∧ fᵤ ≤ 247 / 100)
    (hgv : -(1005 / 100 : ℝ) ≤ gᵥ ∧ gᵥ ≤ -(995 / 100))
    (hdet : (4975 / 100 : ℝ) ≤ fᵤ * gᵥ - fᵥ * gᵤ ∧ fᵤ * gᵥ - fᵥ * gᵤ ≤ 5025 / 100)
    (hfvgu : (-76 : ℝ) ≤ fᵥ * gᵤ ∧ fᵥ * gᵤ ≤ -73) :
    (∀ s : ReactionScheme, s = .ee ∨ s = .se ∨ s = .pe ∨ s = .evse ∨ s = .evpe →
      ieAlgCriterion s (1 / 20) 1 160 fᵤ fᵥ gᵤ gᵥ) ∧
    (∀ s : ReactionScheme, s = .ase ∨ s = .ape ∨ s = .evase ∨ s = .evape →
      ¬ ieAlgCriterion s (1 / 20) 1 160 fᵤ fᵥ gᵤ gᵥ) := by
  obtain ⟨hfu_lo, hfu_hi⟩ := hfu
  obtain ⟨hgv_lo, hgv_hi⟩ := hgv
  obtain ⟨hdet_lo, hdet_hi⟩ := hdet
  obtain ⟨hfvgu_lo, hfvgu_hi⟩ := hfvgu
  have hbox_stab := isStableOnMode_gmBox_all ⟨hfu_lo, hfu_hi⟩ ⟨hgv_lo, hgv_hi⟩ ⟨hdet_lo, hdet_hi⟩
    ⟨hfvgu_lo, hfvgu_hi⟩
  have hkin := hbox_stab.1
  have hhom := hbox_stab.2
  have hsf_pos : (0 : ℝ) < 1 - 1 / 20 * fᵤ := by linarith
  have hsg_pos : (0 : ℝ) < 1 - 1 / 20 * gᵥ := by linarith
  have hm_lo : (37075 / 100 : ℝ) ≤ 1 * gᵥ + 160 * fᵤ := by linarith
  have hm_hi : 1 * gᵥ + 160 * fᵤ ≤ 38525 / 100 := by linarith
  have hdisc_base : 640 * (fᵤ * gᵥ - fᵥ * gᵤ) + 30000 < (1 * gᵥ + 160 * fᵤ) ^ 2 := by nlinarith
  constructor
  · intro s hs
    rw [ieAlgCriterion_iff]
    refine ⟨⟨by norm_num, hkin, fun _ ↦ hsf_pos.ne', fun _ ↦ hsg_pos.ne', hhom s⟩, Or.inl ?_⟩
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · rw [iePolyB_ee_neg, iePolyDelta_ee_neg]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [iePolyB_se_neg .se (Or.inl rfl) hsf_pos.ne',
        iePolyDelta_se_neg .se (Or.inl rfl) hsf_pos.ne']
      refine ⟨mul_neg_of_pos_of_neg (by positivity) (by linarith),
        mul_pos (by positivity) ?_⟩
      have hterm : -3000 ≤ 2 * (1 / 20 : ℝ) * 1 * (fᵤ * gᵥ - fᵥ * gᵤ) * (1 * gᵥ - 160 * fᵤ) := by
        nlinarith
      nlinarith [sq_nonneg (fᵤ * gᵥ - fᵥ * gᵤ)]
    · rw [iePolyB_se_neg .pe (Or.inr rfl) hsf_pos.ne',
        iePolyDelta_se_neg .pe (Or.inr rfl) hsf_pos.ne']
      refine ⟨mul_neg_of_pos_of_neg (by positivity) (by linarith),
        mul_pos (by positivity) ?_⟩
      have hterm : -3000 ≤ 2 * (1 / 20 : ℝ) * 1 * (fᵤ * gᵥ - fᵥ * gᵤ) * (1 * gᵥ - 160 * fᵤ) := by
        nlinarith
      nlinarith [sq_nonneg (fᵤ * gᵥ - fᵥ * gᵤ)]
    · rw [iePolyB_evse_neg .evse (Or.inl rfl), iePolyDelta_evse_neg .evse (Or.inl rfl)]
      refine ⟨by nlinarith, mul_pos (by norm_num) ?_⟩
      have hterm : -3000 ≤ 2 * (1 / 20 : ℝ) * 1 * (1 * gᵥ + 160 * fᵤ) * (fᵥ * gᵤ) := by nlinarith
      nlinarith [sq_nonneg (fᵥ * gᵤ)]
    · rw [iePolyB_evse_neg .evpe (Or.inr rfl), iePolyDelta_evse_neg .evpe (Or.inr rfl)]
      refine ⟨by nlinarith, mul_pos (by norm_num) ?_⟩
      have hterm : -3000 ≤ 2 * (1 / 20 : ℝ) * 1 * (1 * gᵥ + 160 * fᵤ) * (fᵥ * gᵤ) := by nlinarith
      nlinarith [sq_nonneg (fᵥ * gᵤ)]
  · intro s hs hcrit
    rw [ieAlgCriterion_iff] at hcrit
    rcases hcrit with ⟨_, ⟨hb1, _⟩ | ⟨hb2, _⟩⟩
    · rcases hs with rfl | rfl | rfl | rfl
      · rw [iePolyB_ase_neg .ase (Or.inl rfl) hsg_pos.ne'] at hb1
        have : 0 < (1 / 20 : ℝ) ^ 2 / (1 - 1 / 20 * gᵥ) *
            (1 / 20 * 160 * (fᵤ * gᵥ - fᵥ * gᵤ) - (1 * gᵥ + 160 * fᵤ)) :=
          mul_pos (by positivity) (by linarith)
        linarith
      · rw [iePolyB_ase_neg .ape (Or.inr rfl) hsg_pos.ne'] at hb1
        have : 0 < (1 / 20 : ℝ) ^ 2 / (1 - 1 / 20 * gᵥ) *
            (1 / 20 * 160 * (fᵤ * gᵥ - fᵥ * gᵤ) - (1 * gᵥ + 160 * fᵤ)) :=
          mul_pos (by positivity) (by linarith)
        linarith
      · rw [iePolyB_evase_neg .evase (Or.inl rfl)] at hb1; nlinarith
      · rw [iePolyB_evase_neg .evape (Or.inr rfl)] at hb1; nlinarith
    · rcases hs with rfl | rfl | rfl | rfl
      · rw [iePolyB_ase_pos .ase (Or.inl rfl) hsg_pos.ne'] at hb2
        have hinner : 0 < -(1 / 20 : ℝ) ^ 2 * 160 * (fᵤ * gᵥ - fᵥ * gᵤ) +
            1 / 20 * (160 * (fᵤ - 2 * gᵥ) - 1 * gᵥ) + 2 * (1 + 160) := by linarith
        have := mul_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 20) hsg_pos) hinner
        linarith
      · rw [iePolyB_ase_pos .ape (Or.inr rfl) hsg_pos.ne'] at hb2
        have hinner : 0 < -(1 / 20 : ℝ) ^ 2 * 160 * (fᵤ * gᵥ - fᵥ * gᵤ) +
            1 / 20 * (160 * (fᵤ - 2 * gᵥ) - 1 * gᵥ) + 2 * (1 + 160) := by linarith
        have := mul_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 20) hsg_pos) hinner
        linarith
      · rw [iePolyB_evase_pos .evase (Or.inl rfl)] at hb2; nlinarith
      · rw [iePolyB_evase_pos .evape (Or.inr rfl)] at hb2; nlinarith

/-- Uniform `IE-S` parameter-plane classification over `[0.69, 0.70] × [1.99, 2.01]` at
`h_t = 1/20`: `IE-EE`, `IE-SE/PE`, and `IE-EVSE/EVPE` classify the entire box inside
`gmIEAlgTuringRegion`, while `IE-ASE/APE` and `IE-EVASE/EVAPE` omit the entire box from
`gmIEAlgTuringRegion`. -/
theorem exampleTwoBox_ie_uniform_classification {a b : ℝ}
    (ha : a ∈ Set.Icc (69 / 100 : ℝ) (70 / 100))
    (hb : b ∈ Set.Icc (199 / 100 : ℝ) (201 / 100)) :
    (∀ s : ReactionScheme, s = .ee ∨ s = .se ∨ s = .pe ∨ s = .evse ∨ s = .evpe →
      (a, b) ∈ gmIEAlgTuringRegion s 1 160 5 1 (1 / 20)) ∧
    (∀ s : ReactionScheme, s = .ase ∨ s = .ape ∨ s = .evase ∨ s = .evape →
      (a, b) ∉ gmIEAlgTuringRegion s 1 160 5 1 (1 / 20)) := by
  obtain ⟨_, _, _, _, hfu, hgv, hdet, hfvgu⟩ := gmBox_invariants ha hb
  have hcore := ieAlgCriterion_gmBox_core hfu hgv hdet hfvgu
  exact ⟨fun s hs ↦ hcore.1 s hs, fun s hs ↦ hcore.2 s hs⟩

end Papers.arxiv_2606_23211
