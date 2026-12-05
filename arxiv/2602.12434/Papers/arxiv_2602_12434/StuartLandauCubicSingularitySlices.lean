module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Ahmed, Maria Cameron, Antonio
   Palacios, Hengyuan Qi, Samir Sahoo, "Effects of Heterogeneity in Two-Cell Feedforward
   Networks", arXiv:2602.12434 (v1), https://arxiv.org/abs/2602.12434. Original paper copyright
   (c) 2026 Abdullah Ahmed, Maria Cameron, Antonio Palacios, Hengyuan Qi, Samir Sahoo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12434.StuartLandauCubicSingularity
public import Papers.arxiv_2602_12434.StuartLandauFrequencyBifurcations

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Singularity Slices, Asymptotics, and Reduced Phase Diagram Reconciliation

Continuation of `Papers.arxiv_2602_12434.StuartLandauCubicSingularity` formalizing `(ε, lam)`
slice geometry, `γ → √3` asymptotics, the `γ > √3` slice erratum (`Figures/TikzFigures/BH.tex`),
and Section 4.4.1 reduced-diagram reconciliation from Abdullah Ahmed, Maria Cameron, Antonio
Palacios, Hengyuan Qi, and Samir Sahoo, *Effects of Heterogeneity in Two-Cell Feedforward
Networks* (`arXiv:2602.12434v1`, 2026-02-12) under standard Lean axioms.

## Main declarations

* **Slice observations, `γ → √3` limits, and `γ > √3` erratum**:
  `stuartLandauCubic_hysteresis_symm`, `stuartLandauCubic_bifurcation_symm`,
  `stuartLandauHysteresis_branch_symm`,
  `stuartLandauCubic_bifurcation_slice_iff`,
  `stuartLandauHysteresis_at_zero_gamma`,
  `stuartLandauHysteresisSlicePlus`, `stuartLandauHysteresisSliceMinus`,
  `stuartLandauHysteresisPlus_fst_eq_iff`, `stuartLandauHysteresisMinus_fst_eq_iff`,
  `tendsto_stuartLandauHysteresisSlicePlus_sqrt_three`,
  `stuartLandauCubic_bifurcation_lam_iff`,
  `tendsto_stuartLandauHysteresisMinus_fst_sqrt_three`,
  `tendsto_stuartLandauHysteresisSliceMinus_nhdsLT_sqrt_three`,
  `stuartLandauCubic_hysteresis_nonneg_sum_of_gt_sqrt_three_iff`,
  `stuartLandauCubic_hysteresis_gt_sqrt3_counterexample`.
* **Reconciliation with the reduced phase diagrams (Section 4.4.1)**:
  `stuartLandauReducedHysteresisPlus`, `stuartLandauReducedHysteresisMinus`,
  `stuartLandauCubic_reduced_hysteresis_plus`,
  `stuartLandauCubic_reduced_hysteresis_minus`,
  `stuartLandauReducedHysteresis_at_zero_gamma`,
  `stuartLandauCubic_reduced_bifurcation_muTilde_iff`,
  `stuartLandauCubic_reduced_bifurcation_locus`,
  `stuartLandauReducedHysteresis_muTilde_lt_bifurcation`.

## Source correspondence & errata

- `main.tex`: Section 4.4 lines 1078--1133 (including Section 4.4.1,
  `\eqref{eq:Hreduced}`--`\eqref{eq:prop1_singularity}`) and
  `Figures/TikzFigures/BH.tex`.
- Source erratum verified with a compiling counterexample (`arXiv:2602.12434v1`):
  Line 1096 states that at `γ > √3`, the hysteresis slices with the `"-"` sign in front of
  `γ / √3` disappear. In fact, `stuartLandauHysteresisMinus` only leaves the restricted plotting
  half-space `0 ≤ μ + ε` (`domain=-0.2:1.5` at `μ = 0.2` in `BH.tex`), while remaining a valid
  real hysteresis branch with `0 < |u|^2` and `ε < -μ` on unrestricted `ε ∈ ℝ`
  (counterexample `stuartLandauCubic_hysteresis_gt_sqrt3_counterexample` at `μ = 1/5`, `γ = 10`,
  `lam = 1`).
-/

@[expose] public section

open Filter Matrix Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2602_12434

open ODE

/-! ### 1. `(ε, lam)` Slice Geometry, `γ → √3` Asymptotics, and `γ > √3` Erratum -/

section SliceGeometryAndErratum

private lemma complex_norm_sq_re_im (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma rpow_one_third_cubed {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy, show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num,
    Real.rpow_one]

private lemma eq_of_cubed_eq {a b : ℝ} (h : a ^ 3 = b ^ 3) : a = b :=
  (Odd.strictMono_pow (by decide : Odd 3)).injective h

/-- Symmetry of the hysteresis singularity system under `(σ, γ) ↦ (-σ, -γ)` and `lam ↦ -lam`. -/
theorem stuartLandauCubic_hysteresis_symm (x μ σ ε lam γ : ℝ) :
    ((stuartLandauCubicSingularityG x μ (-σ) ε lam (-γ) = 0 ∧
      stuartLandauCubicSingularityGx x μ (-σ) ε (-γ) = 0 ∧
      stuartLandauCubicSingularityGxx x μ (-σ) ε (-γ) = 0) ↔
      (stuartLandauCubicSingularityG x μ σ ε lam γ = 0 ∧
        stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
        stuartLandauCubicSingularityGxx x μ σ ε γ = 0)) ∧
    ((stuartLandauCubicSingularityG x μ σ ε (-lam) γ = 0 ∧
      stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
      stuartLandauCubicSingularityGxx x μ σ ε γ = 0) ↔
      (stuartLandauCubicSingularityG x μ σ ε lam γ = 0 ∧
        stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
        stuartLandauCubicSingularityGxx x μ σ ε γ = 0)) := by
  have hG1 : stuartLandauCubicSingularityG x μ (-σ) ε lam (-γ) =
      stuartLandauCubicSingularityG x μ σ ε lam γ := by
    rw [stuartLandauCubicSingularityG_apply, stuartLandauCubicSingularityG_apply]; ring
  have hGx1 : stuartLandauCubicSingularityGx x μ (-σ) ε (-γ) =
      stuartLandauCubicSingularityGx x μ σ ε γ := by
    rw [stuartLandauCubicSingularityGx_apply, stuartLandauCubicSingularityGx_apply]; ring
  have hGxx1 : stuartLandauCubicSingularityGxx x μ (-σ) ε (-γ) =
      stuartLandauCubicSingularityGxx x μ σ ε γ := by
    rw [stuartLandauCubicSingularityGxx_apply, stuartLandauCubicSingularityGxx_apply]; ring
  have hG2 : stuartLandauCubicSingularityG x μ σ ε (-lam) γ =
      stuartLandauCubicSingularityG x μ σ ε lam γ := by
    rw [stuartLandauCubicSingularityG_apply, stuartLandauCubicSingularityG_apply]; ring
  rw [hG1, hGx1, hGxx1, hG2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Symmetry of the bifurcation singularity system under `(σ, γ) ↦ (-σ, -γ)` and `lam ↦ -lam`. -/
theorem stuartLandauCubic_bifurcation_symm (x μ σ ε lam γ : ℝ) :
    ((stuartLandauCubicSingularityG x μ (-σ) ε lam (-γ) = 0 ∧
      stuartLandauCubicSingularityGx x μ (-σ) ε (-γ) = 0 ∧
      stuartLandauCubicSingularityGsigma x (-σ) (-γ) = 0) ↔
      (stuartLandauCubicSingularityG x μ σ ε lam γ = 0 ∧
        stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
        stuartLandauCubicSingularityGsigma x σ γ = 0)) ∧
    ((stuartLandauCubicSingularityG x μ σ ε (-lam) γ = 0 ∧
      stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
      stuartLandauCubicSingularityGsigma x σ γ = 0) ↔
      (stuartLandauCubicSingularityG x μ σ ε lam γ = 0 ∧
        stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
        stuartLandauCubicSingularityGsigma x σ γ = 0)) := by
  have hG1 : stuartLandauCubicSingularityG x μ (-σ) ε lam (-γ) =
      stuartLandauCubicSingularityG x μ σ ε lam γ := by
    rw [stuartLandauCubicSingularityG_apply, stuartLandauCubicSingularityG_apply]; ring
  have hGx1 : stuartLandauCubicSingularityGx x μ (-σ) ε (-γ) =
      stuartLandauCubicSingularityGx x μ σ ε γ := by
    rw [stuartLandauCubicSingularityGx_apply, stuartLandauCubicSingularityGx_apply]; ring
  have hGs1 : stuartLandauCubicSingularityGsigma x (-σ) (-γ) =
      -stuartLandauCubicSingularityGsigma x σ γ := by
    rw [stuartLandauCubicSingularityGsigma_apply, stuartLandauCubicSingularityGsigma_apply]; ring
  have hG2 : stuartLandauCubicSingularityG x μ σ ε (-lam) γ =
      stuartLandauCubicSingularityG x μ σ ε lam γ := by
    rw [stuartLandauCubicSingularityG_apply, stuartLandauCubicSingularityG_apply]; ring
  rw [hG1, hGx1, hGs1, neg_eq_zero, hG2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Explicit action of `γ ↦ -γ` and `lam ↦ -lam` on `stuartLandauHysteresisPlus` and
`stuartLandauHysteresisMinus`. -/
theorem stuartLandauHysteresis_branch_symm (μ lam γ : ℝ) :
    stuartLandauHysteresisPlus μ (-lam) γ = stuartLandauHysteresisPlus μ lam γ ∧
      stuartLandauHysteresisMinus μ (-lam) γ = stuartLandauHysteresisMinus μ lam γ ∧
      stuartLandauHysteresisPlus μ lam (-γ) =
        ((stuartLandauHysteresisMinus μ lam γ).1,
         -(stuartLandauHysteresisMinus μ lam γ).2.1,
         (stuartLandauHysteresisMinus μ lam γ).2.2) := by
  simp only [stuartLandauHysteresisPlus_apply, stuartLandauHysteresisMinus_apply, neg_sq]
  refine ⟨trivial, trivial, Prod.ext ?_ (Prod.ext ?_ rfl)⟩ <;> ring

/-- The `(ε, lam)` slice of the bifurcation locus (for `0 < μ` and `0 ≤ x`) is completely
independent of `γ`. -/
theorem stuartLandauCubic_bifurcation_slice_iff {μ : ℝ} (hμ : 0 < μ) (ε lam γ : ℝ) :
    (∃ x σ : ℝ, 0 ≤ x ∧ stuartLandauCubicSingularityG x μ σ ε lam γ = 0 ∧
      stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
      stuartLandauCubicSingularityGsigma x σ γ = 0) ↔
      ((0 ≤ μ + ε ∧ lam = 0) ∨ (4 / 27) * (μ + ε) ^ 3 = lam ^ 2 * μ) := by
  simp_rw [stuartLandauCubic_bifurcation_nonneg_iff hμ]
  constructor
  · rintro ⟨x, σ, hX, ⟨hlam, _, _⟩ | ⟨hlam, _, _⟩⟩
    · exact Or.inl ⟨hX, hlam⟩
    · exact Or.inr hlam
  · rintro (⟨hX, rfl⟩ | hlam)
    · exact ⟨μ + ε, γ * (μ + ε), hX, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · have hX3 : 0 ≤ (μ + ε) ^ 3 := by
        have hnn : 0 ≤ lam ^ 2 * μ := by positivity
        linarith
      have hX : 0 ≤ μ + ε := by
        by_contra hlt; push Not at hlt
        have : (μ + ε) ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hlt
        linarith
      exact ⟨(μ + ε) / 3, γ * (μ + ε) / 3, hX, Or.inr ⟨hlam, rfl, rfl⟩⟩

/-- At `γ = 0`, the plus and minus hysteresis branches have identical `ε` and `x` components
(hence coinciding `(ε, lam)` slices) and opposite `σ` components. -/
theorem stuartLandauHysteresis_at_zero_gamma (μ lam : ℝ) :
    (stuartLandauHysteresisPlus μ lam 0).1 = (stuartLandauHysteresisMinus μ lam 0).1 ∧
      (stuartLandauHysteresisPlus μ lam 0).2.1 = -(stuartLandauHysteresisMinus μ lam 0).2.1 ∧
      (stuartLandauHysteresisPlus μ lam 0).2.2 = (stuartLandauHysteresisMinus μ lam 0).2.2 := by
  simp only [stuartLandauHysteresisPlus_apply, stuartLandauHysteresisMinus_apply]
  exact ⟨by ring, by ring, trivial⟩

/-- Explicit upper `(ε, lam)` hysteresis slice function for the `+` branch. -/
noncomputable def stuartLandauHysteresisSlicePlus (μ ε γ : ℝ) : ℝ :=
  ((2 * (μ + ε)) / (3 * (1 + γ / Real.sqrt 3))) ^ (3 / 2 : ℝ) * ((1 + γ ^ 2) / μ) ^ (1 / 2 : ℝ)

theorem stuartLandauHysteresisSlicePlus_def :
    stuartLandauHysteresisSlicePlus = fun μ ε γ ↦
      ((2 * (μ + ε)) / (3 * (1 + γ / Real.sqrt 3))) ^ (3 / 2 : ℝ) *
        ((1 + γ ^ 2) / μ) ^ (1 / 2 : ℝ) := rfl

@[simp, grind =]
theorem stuartLandauHysteresisSlicePlus_apply (μ ε γ : ℝ) :
    stuartLandauHysteresisSlicePlus μ ε γ =
      ((2 * (μ + ε)) / (3 * (1 + γ / Real.sqrt 3))) ^ (3 / 2 : ℝ) *
        ((1 + γ ^ 2) / μ) ^ (1 / 2 : ℝ) := rfl

/-- Explicit upper `(ε, lam)` hysteresis slice function for the `-` branch. -/
noncomputable def stuartLandauHysteresisSliceMinus (μ ε γ : ℝ) : ℝ :=
  ((2 * (μ + ε)) / (3 * (1 - γ / Real.sqrt 3))) ^ (3 / 2 : ℝ) * ((1 + γ ^ 2) / μ) ^ (1 / 2 : ℝ)

theorem stuartLandauHysteresisSliceMinus_def :
    stuartLandauHysteresisSliceMinus = fun μ ε γ ↦
      ((2 * (μ + ε)) / (3 * (1 - γ / Real.sqrt 3))) ^ (3 / 2 : ℝ) *
        ((1 + γ ^ 2) / μ) ^ (1 / 2 : ℝ) := rfl

@[simp, grind =]
theorem stuartLandauHysteresisSliceMinus_apply (μ ε γ : ℝ) :
    stuartLandauHysteresisSliceMinus μ ε γ =
      ((2 * (μ + ε)) / (3 * (1 - γ / Real.sqrt 3))) ^ (3 / 2 : ℝ) *
        ((1 + γ ^ 2) / μ) ^ (1 / 2 : ℝ) := rfl

private lemma rpow_three_halves_sq {y : ℝ} (hy : 0 ≤ y) : (y ^ (3 / 2 : ℝ)) ^ 2 = y ^ 3 := by
  rw [← Real.rpow_natCast (y ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hy,
    show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]

private lemma rpow_one_half_sq {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
  rw [← Real.rpow_natCast (y ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hy,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- When `0 < μ`, `0 ≤ μ + ε`, and `-Real.sqrt 3 < γ`, the `+` hysteresis slice equation
`(stuartLandauHysteresisPlus μ lam γ).1 = ε` holds iff `lam = ± stuartLandauHysteresisSlicePlus`. -/
theorem stuartLandauHysteresisPlus_fst_eq_iff {μ ε γ : ℝ} (hμ : 0 < μ) (hX : 0 ≤ μ + ε)
    (hγ : -Real.sqrt 3 < γ) (lam : ℝ) :
    (stuartLandauHysteresisPlus μ lam γ).1 = ε ↔
      (lam = stuartLandauHysteresisSlicePlus μ ε γ ∨
        lam = -stuartLandauHysteresisSlicePlus μ ε γ) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_pos : 0 < 1 + γ / Real.sqrt 3 := by
    have : -1 < γ / Real.sqrt 3 := (lt_div_iff₀ hs3_pos).mpr (by linarith)
    linarith
  have hs3_sum_pos : 0 < Real.sqrt 3 + γ := by
    have : -Real.sqrt 3 < γ := hγ
    linarith
  have hD_pos : 0 < 1 + γ ^ 2 := by positivity
  have hd_pos : 0 < (1 + γ ^ 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hD_pos _
  have hm_pos : 0 < μ ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hμ _
  rw [stuartLandauHysteresisPlus_apply, ← sq_eq_sq_iff_eq_or_eq_neg,
    stuartLandauHysteresisSlicePlus_apply]
  dsimp only
  have hslice_sq : (((2 * (μ + ε)) / (3 * (1 + γ / Real.sqrt 3))) ^ (3 / 2 : ℝ) *
      ((1 + γ ^ 2) / μ) ^ (1 / 2 : ℝ)) ^ 2 =
      ((2 * (μ + ε)) / (3 * (1 + γ / Real.sqrt 3))) ^ 3 * ((1 + γ ^ 2) / μ) := by
    rw [mul_pow, rpow_three_halves_sq (by positivity), rpow_one_half_sq (by positivity)]
  rw [hslice_sq]
  constructor
  · intro h
    have h1 : (lam ^ 2) ^ (1 / 3 : ℝ) =
        ((2 * (μ + ε)) / (3 * (1 + γ / Real.sqrt 3))) * (1 + γ ^ 2) ^ (1 / 3 : ℝ) /
          μ ^ (1 / 3 : ℝ) := by
      field_simp [hs_pos.ne', hs3_sum_pos.ne', hd_pos.ne', hm_pos.ne'] at h ⊢; linarith
    have hcub := congrArg (· ^ 3) h1
    rw [rpow_one_third_cubed (sq_nonneg lam), div_pow, mul_pow,
      rpow_one_third_cubed hD_pos.le, rpow_one_third_cubed hμ.le, mul_div_assoc] at hcub
    exact hcub
  · intro h
    have h1 : ((lam ^ 2) ^ (1 / 3 : ℝ)) ^ 3 =
        (((2 * (μ + ε)) / (3 * (1 + γ / Real.sqrt 3))) * (1 + γ ^ 2) ^ (1 / 3 : ℝ) /
          μ ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [rpow_one_third_cubed (sq_nonneg lam), div_pow, mul_pow,
        rpow_one_third_cubed hD_pos.le, rpow_one_third_cubed hμ.le, h]
      ring
    have h2 := eq_of_cubed_eq h1
    field_simp [hs_pos.ne', hs3_sum_pos.ne', hd_pos.ne', hm_pos.ne'] at h2 ⊢; linarith

/-- When `0 < μ`, `0 ≤ μ + ε`, and `γ < Real.sqrt 3`, the `-` hysteresis slice equation
`(stuartLandauHysteresisMinus μ lam γ).1 = ε` holds iff
`lam = ± stuartLandauHysteresisSliceMinus`. -/
theorem stuartLandauHysteresisMinus_fst_eq_iff {μ ε γ : ℝ} (hμ : 0 < μ) (hX : 0 ≤ μ + ε)
    (hγ : γ < Real.sqrt 3) (lam : ℝ) :
    (stuartLandauHysteresisMinus μ lam γ).1 = ε ↔
      (lam = stuartLandauHysteresisSliceMinus μ ε γ ∨
        lam = -stuartLandauHysteresisSliceMinus μ ε γ) := by
  have hneg : -Real.sqrt 3 < -γ := by linarith
  have hsym := (stuartLandauHysteresis_branch_symm μ lam γ).2.2
  have hfst := congrArg Prod.fst hsym
  dsimp only at hfst
  rw [← hfst, stuartLandauHysteresisPlus_fst_eq_iff hμ hX hneg]
  have hslice : stuartLandauHysteresisSlicePlus μ ε (-γ) =
      stuartLandauHysteresisSliceMinus μ ε γ := by
    rw [stuartLandauHysteresisSlicePlus_apply, stuartLandauHysteresisSliceMinus_apply]
    congr 2 <;> ring
  rw [hslice]

/-- Explicit `±` representation of the curved bifurcation slice `(4/27) * (μ + ε)^3 = lam^2 * μ`
for `0 < μ` and `0 ≤ μ + ε`. -/
theorem stuartLandauCubic_bifurcation_lam_iff {μ ε : ℝ} (hμ : 0 < μ) (hX : 0 ≤ μ + ε)
    (lam : ℝ) :
    (4 / 27) * (μ + ε) ^ 3 = lam ^ 2 * μ ↔
      (lam = 2 * (μ + ε) ^ (3 / 2 : ℝ) / (27 * μ) ^ (1 / 2 : ℝ) ∨
        lam = -(2 * (μ + ε) ^ (3 / 2 : ℝ) / (27 * μ) ^ (1 / 2 : ℝ))) := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, div_pow, mul_pow, rpow_three_halves_sq hX,
    rpow_one_half_sq (by positivity)]
  field_simp [hμ.ne']
  constructor <;> intro h <;> linarith

/-- As `γ → √3`, the `+` hysteresis slice `stuartLandauHysteresisSlicePlus μ ε γ` converges to the
bifurcation slice `2 * (μ + ε) ^ (3 / 2 : ℝ) / (27 * μ) ^ (1 / 2 : ℝ)`. -/
theorem tendsto_stuartLandauHysteresisSlicePlus_sqrt_three {μ ε : ℝ} (hμ : 0 < μ)
    (hX : 0 ≤ μ + ε) :
    Tendsto (stuartLandauHysteresisSlicePlus μ ε) (𝓝 (Real.sqrt 3))
      (𝓝 (2 * (μ + ε) ^ (3 / 2 : ℝ) / (27 * μ) ^ (1 / 2 : ℝ))) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval : stuartLandauHysteresisSlicePlus μ ε (Real.sqrt 3) =
      2 * (μ + ε) ^ (3 / 2 : ℝ) / (27 * μ) ^ (1 / 2 : ℝ) := by
    rw [stuartLandauHysteresisSlicePlus_apply]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, mul_pow, rpow_three_halves_sq (by positivity),
      rpow_one_half_sq (by positivity), rpow_three_halves_sq hX,
      rpow_one_half_sq (by positivity), div_self hs3_pos.ne', hs3_sq]
    field_simp [hμ.ne']; ring
  rw [← hval]
  have hcont : ContinuousAt (stuartLandauHysteresisSlicePlus μ ε) (Real.sqrt 3) := by
    rw [stuartLandauHysteresisSlicePlus_def]
    have hden : 3 * (1 + Real.sqrt 3 / Real.sqrt 3) ≠ 0 := by
      rw [div_self hs3_pos.ne']; norm_num
    refine ContinuousAt.mul ?_ ?_
    · exact (ContinuousAt.div continuousAt_const
        (continuousAt_const.mul (continuousAt_const.add
          (continuousAt_id.div_const (Real.sqrt 3)))) hden).rpow_const (Or.inr (by norm_num))
    · exact (ContinuousAt.div
        (continuousAt_const.add (continuousAt_id.pow 2))
        continuousAt_const hμ.ne').rpow_const (Or.inr (by norm_num))
  exact hcont.tendsto

/-- As `γ → √3` from below (`γ < √3`) at fixed `0 < μ` and `lam ≠ 0`, the `ε`-coordinate of
`stuartLandauHysteresisMinus μ lam γ` approaches `-μ` from the right. -/
theorem tendsto_stuartLandauHysteresisMinus_fst_sqrt_three {μ lam : ℝ} (hμ : 0 < μ)
    (hlam : lam ≠ 0) :
    Tendsto (fun γ : ℝ ↦ (stuartLandauHysteresisMinus μ lam γ).1)
      (𝓝[<] (Real.sqrt 3)) (𝓝[>] (-μ)) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun γ : ℝ ↦ (stuartLandauHysteresisMinus μ lam γ).1) := by
      simp only [stuartLandauHysteresisMinus_apply]
      refine Continuous.sub (Continuous.mul (Continuous.mul ?_ continuous_const) continuous_const)
        continuous_const
      refine Continuous.mul continuous_const (Continuous.div (by fun_prop) ?_ (fun γ ↦ ?_))
      · exact (continuous_const.add (continuous_id.pow 2)).rpow_const (fun _ ↦ Or.inr (by norm_num))
      · exact (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hval : (stuartLandauHysteresisMinus μ lam (Real.sqrt 3)).1 = -μ := by
      simp [stuartLandauHysteresisMinus_apply]
    conv_rhs => rw [← hval]
    exact (hcont.tendsto (Real.sqrt 3)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ < Real.sqrt 3)
    simp only [mem_Ioi, stuartLandauHysteresisMinus_apply]
    have h1 : 0 < 1 - γ / Real.sqrt 3 := by
      have : γ / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr hγ
      linarith
    have hpos : 0 < (3 / 2) * ((1 - γ / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
        (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) :=
      mul_pos (mul_pos (mul_pos (by norm_num)
        (div_pos h1 (Real.rpow_pos_of_pos (by positivity) _)))
        (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hlam) _)) (Real.rpow_pos_of_pos hμ _)
    linarith

/-- As `γ → √3` from below (`γ < √3`) at fixed `0 < μ` and `0 < μ + ε`, the `-` hysteresis slice
`stuartLandauHysteresisSliceMinus μ ε γ` diverges to `+∞` (approaching the vertical asymptote
`ε = -μ`). -/
theorem tendsto_stuartLandauHysteresisSliceMinus_nhdsLT_sqrt_three {μ ε : ℝ} (hμ : 0 < μ)
    (hX : 0 < μ + ε) :
    Tendsto (stuartLandauHysteresisSliceMinus μ ε) (𝓝[<] (Real.sqrt 3)) atTop := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let den : ℝ → ℝ := fun γ ↦ 3 * (1 - γ / Real.sqrt 3)
  have hden : Tendsto den (𝓝[<] (Real.sqrt 3)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous den := by dsimp [den]; fun_prop
      have hv : den (Real.sqrt 3) = 0 := by dsimp [den]; rw [div_self hs3_pos.ne']; ring
      conv_rhs => rw [← hv]
      exact (hc.tendsto (Real.sqrt 3)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : γ < Real.sqrt 3)
      simp only [mem_Ioi, den]
      have : γ / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr hγ
      linarith
  have hquot : Tendsto (fun γ ↦ (2 * (μ + ε)) / den γ) (𝓝[<] (Real.sqrt 3)) atTop := by
    simpa only [div_eq_mul_inv, Pi.inv_apply] using
      Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * (μ + ε))
        hden.inv_tendsto_nhdsGT_zero
  have hrpow : Tendsto (fun γ ↦ ((2 * (μ + ε)) / den γ) ^ (3 / 2 : ℝ))
      (𝓝[<] (Real.sqrt 3)) atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hquot
  have hfac : Tendsto (fun γ : ℝ ↦ ((1 + γ ^ 2) / μ) ^ (1 / 2 : ℝ))
      (𝓝[<] (Real.sqrt 3)) (𝓝 (((1 + Real.sqrt 3 ^ 2) / μ) ^ (1 / 2 : ℝ))) := by
    have hc : Continuous (fun γ : ℝ ↦ ((1 + γ ^ 2) / μ) ^ (1 / 2 : ℝ)) :=
      ((continuous_const.add (continuous_id.pow 2)).div_const μ).rpow_const
        (fun _ ↦ Or.inr (by norm_num))
    exact (hc.tendsto (Real.sqrt 3)).mono_left nhdsWithin_le_nhds
  have hlim_pos : 0 < ((1 + Real.sqrt 3 ^ 2) / μ) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hfun : stuartLandauHysteresisSliceMinus μ ε =
      fun γ ↦ ((2 * (μ + ε)) / den γ) ^ (3 / 2 : ℝ) * ((1 + γ ^ 2) / μ) ^ (1 / 2 : ℝ) := rfl
  rw [hfun]
  exact hrpow.atTop_mul_pos hlim_pos hfac

/-- For `γ > √3` (`0 < μ`, `lam ≠ 0`), `stuartLandauHysteresisMinus` has `μ + ε < 0` while
`stuartLandauHysteresisPlus` has `0 < μ + ε`; hence in the restricted half-space `0 ≤ μ + ε` only
the `+` branch remains. -/
theorem stuartLandauCubic_hysteresis_nonneg_sum_of_gt_sqrt_three_iff {μ lam γ : ℝ} (hμ : 0 < μ)
    (hlam : lam ≠ 0) (hγ : Real.sqrt 3 < γ) (x σ ε : ℝ) :
    0 < μ + (stuartLandauHysteresisPlus μ lam γ).1 ∧
      μ + (stuartLandauHysteresisMinus μ lam γ).1 < 0 ∧
      ((0 ≤ μ + ε ∧
          stuartLandauCubicSingularityG x μ σ ε lam γ = 0 ∧
          stuartLandauCubicSingularityGx x μ σ ε γ = 0 ∧
          stuartLandauCubicSingularityGxx x μ σ ε γ = 0) ↔
        (ε, σ, x) = stuartLandauHysteresisPlus μ lam γ) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hgt1 : 1 < γ / Real.sqrt 3 := (one_lt_div hs3_pos).mpr hγ
  have hrad : 0 < (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) / (1 + γ ^ 2) ^ (1 / 3 : ℝ) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hlam) _)
      (Real.rpow_pos_of_pos hμ _)) (Real.rpow_pos_of_pos (by positivity) _)
  have hplus_pos : 0 < μ + (stuartLandauHysteresisPlus μ lam γ).1 := by
    simp only [stuartLandauHysteresisPlus_apply]
    have hlin : μ + ((3 / 2) * ((1 + γ / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
        (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) - μ) =
        (3 / 2) * (1 + γ / Real.sqrt 3) *
          ((lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) := by ring
    rw [hlin]
    exact mul_pos (mul_pos (by norm_num) (by linarith)) hrad
  have hminus_neg : μ + (stuartLandauHysteresisMinus μ lam γ).1 < 0 := by
    simp only [stuartLandauHysteresisMinus_apply]
    have hlin : μ + ((3 / 2) * ((1 - γ / Real.sqrt 3) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) *
        (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) - μ) =
        (3 / 2) * (1 - γ / Real.sqrt 3) *
          ((lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)) := by ring
    rw [hlin]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by linarith)) hrad
  refine ⟨hplus_pos, hminus_neg, ?_⟩
  rw [stuartLandauCubic_hysteresis_iff hμ.le]
  constructor
  · rintro ⟨hX, hEq | hEq⟩
    · exact hEq
    · have hfst := congrArg Prod.fst hEq
      dsimp only at hfst
      linarith
  · intro hEq
    have hfst := congrArg Prod.fst hEq
    dsimp only at hfst
    exact ⟨by linarith, Or.inl hEq⟩

/-- Concrete counterexample on unrestricted `ε ∈ ℝ` at `(μ, γ, lam) = (1/5, 10, 1)`: although
`10 > √3`, the `-` hysteresis branch `stuartLandauHysteresisMinus (1/5) 1 10` does not disappear
on `ℝ`; it satisfies `ε_- < -1/5`, `0 < x_-`, `G = G_x = G_{xx} = 0`, is distinct from the `+`
branch, and corresponds to a genuine nonzero co-rotating equilibrium `u : ℂ` with singular
Jacobian. -/
theorem stuartLandauCubic_hysteresis_gt_sqrt3_counterexample :
    let h := stuartLandauHysteresisMinus (1 / 5) 1 10
    Real.sqrt 3 < 10 ∧
      h ≠ stuartLandauHysteresisPlus (1 / 5) 1 10 ∧
      h.1 < -(1 / 5 : ℝ) ∧
      0 < h.2.2 ∧
      stuartLandauCubicSingularityG h.2.2 (1 / 5) h.2.1 h.1 1 10 = 0 ∧
      stuartLandauCubicSingularityGx h.2.2 (1 / 5) h.2.1 h.1 10 = 0 ∧
      stuartLandauCubicSingularityGxx h.2.2 (1 / 5) h.2.1 h.1 10 = 0 ∧
      (∃ u : ℂ, stuartLandauCubicCoRotField (1 / 5) h.2.1 h.1 1 10 u = 0 ∧
        ‖u‖ ^ 2 = h.2.2 ∧
        (stuartLandauCubicCoRotJacobian (1 / 5) h.2.1 h.1 10 u.re u.im).det = 0) := by
  intro h
  have hgt : Real.sqrt 3 < 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  obtain ⟨hplus_pos, hminus_neg, _⟩ :=
    stuartLandauCubic_hysteresis_nonneg_sum_of_gt_sqrt_three_iff (μ := 1 / 5) (lam := 1) (γ := 10)
      (by norm_num) one_ne_zero hgt h.2.2 h.2.1 h.1
  have hh_eq : (h.1, h.2.1, h.2.2) = stuartLandauHysteresisMinus (1 / 5) 1 10 := rfl
  obtain ⟨hG, hGx, hGxx⟩ :=
    (stuartLandauCubic_hysteresis_iff (by norm_num : (0 : ℝ) ≤ 1 / 5)
      h.2.2 h.2.1 h.1 1 10).mpr (Or.inr hh_eq)
  have hx_pos : 0 < h.2.2 := by
    dsimp only [h]; rw [stuartLandauHysteresisMinus_apply]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by norm_num) _)) (Real.rpow_pos_of_pos (by norm_num) _)
  have hne : h ≠ stuartLandauHysteresisPlus (1 / 5) 1 10 := by
    intro heq
    have hf : (stuartLandauHysteresisMinus (1 / 5) 1 10).1 =
        (stuartLandauHysteresisPlus (1 / 5) 1 10).1 := congrArg Prod.fst heq
    linarith [hplus_pos, hminus_neg]
  have hres : ((1 / 5 + h.1 - h.2.2) ^ 2 + (h.2.1 - 10 * h.2.2) ^ 2) * h.2.2 = 1 ^ 2 * (1 / 5) := by
    have hf := stuartLandauCubicSingularityG_factored h.2.2 (1 / 5) h.2.1 h.1 1 10
    linarith
  obtain ⟨u, hu0, hunorm⟩ := (exists_stuartLandauCubicCoRotField_eq_zero_iff
    (by norm_num : (0 : ℝ) ≤ 1 / 5) hx_pos.le h.2.1 h.1 1 10).mpr hres
  have hdet : (stuartLandauCubicCoRotJacobian (1 / 5) h.2.1 h.1 10 u.re u.im).det = 0 := by
    rw [← stuartLandauCubicSingularityGx_eq_coRotJacobian_det, ← complex_norm_sq_re_im, hunorm,
      hGx]
  exact ⟨hgt, hne, by dsimp [h] at hminus_neg ⊢; linarith, hx_pos, hG, hGx, hGxx,
    ⟨u, hu0, hunorm, hdet⟩⟩

end SliceGeometryAndErratum

/-! ### 2. Reconciliation with the Reduced System Phase Diagrams -/

section ReducedReconciliation

/-- Reduced hysteresis cusp coordinates `(muTilde, sigmaTilde, vSq)` for the `+` branch. -/
noncomputable def stuartLandauReducedHysteresisPlus (γ : ℝ) : ℝ × ℝ × ℝ :=
  ((3 * Real.sqrt 3 / (2 * Real.sqrt 2)) *
      (1 + γ / Real.sqrt 3) ^ (3 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
   (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) * (γ - 1 / Real.sqrt 3) *
      (1 + γ / Real.sqrt 3) ^ (1 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
   (2 / 3) * (1 + γ / Real.sqrt 3)⁻¹)

theorem stuartLandauReducedHysteresisPlus_def :
    stuartLandauReducedHysteresisPlus = fun γ ↦
      ((3 * Real.sqrt 3 / (2 * Real.sqrt 2)) *
          (1 + γ / Real.sqrt 3) ^ (3 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
       (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) * (γ - 1 / Real.sqrt 3) *
          (1 + γ / Real.sqrt 3) ^ (1 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
       (2 / 3) * (1 + γ / Real.sqrt 3)⁻¹) := rfl

@[simp, grind =]
theorem stuartLandauReducedHysteresisPlus_apply (γ : ℝ) :
    stuartLandauReducedHysteresisPlus γ =
      ((3 * Real.sqrt 3 / (2 * Real.sqrt 2)) *
          (1 + γ / Real.sqrt 3) ^ (3 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
       (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) * (γ - 1 / Real.sqrt 3) *
          (1 + γ / Real.sqrt 3) ^ (1 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
       (2 / 3) * (1 + γ / Real.sqrt 3)⁻¹) := rfl

/-- Reduced hysteresis cusp coordinates `(muTilde, sigmaTilde, vSq)` for the `-` branch. -/
noncomputable def stuartLandauReducedHysteresisMinus (γ : ℝ) : ℝ × ℝ × ℝ :=
  ((3 * Real.sqrt 3 / (2 * Real.sqrt 2)) *
      (1 - γ / Real.sqrt 3) ^ (3 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
   (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) * (γ + 1 / Real.sqrt 3) *
      (1 - γ / Real.sqrt 3) ^ (1 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
   (2 / 3) * (1 - γ / Real.sqrt 3)⁻¹)

theorem stuartLandauReducedHysteresisMinus_def :
    stuartLandauReducedHysteresisMinus = fun γ ↦
      ((3 * Real.sqrt 3 / (2 * Real.sqrt 2)) *
          (1 - γ / Real.sqrt 3) ^ (3 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
       (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) * (γ + 1 / Real.sqrt 3) *
          (1 - γ / Real.sqrt 3) ^ (1 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
       (2 / 3) * (1 - γ / Real.sqrt 3)⁻¹) := rfl

@[simp, grind =]
theorem stuartLandauReducedHysteresisMinus_apply (γ : ℝ) :
    stuartLandauReducedHysteresisMinus γ =
      ((3 * Real.sqrt 3 / (2 * Real.sqrt 2)) *
          (1 - γ / Real.sqrt 3) ^ (3 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
       (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) * (γ + 1 / Real.sqrt 3) *
          (1 - γ / Real.sqrt 3) ^ (1 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ),
       (2 / 3) * (1 - γ / Real.sqrt 3)⁻¹) := rfl

private lemma reduced_eq_and_det_zero_of_singularity {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : 0 < μ + ε)
    (hlam : 0 < lam) (x σ γ : ℝ)
    (hG : stuartLandauCubicSingularityG x μ σ ε lam γ = 0)
    (hGx : stuartLandauCubicSingularityGx x μ σ ε γ = 0) :
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    let vSq : ℝ := x / (μ + ε)
    let p : ℝ × ℝ := stuartLandauCubicEqParam muTilde sigmaTilde γ vSq
    stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
      p.1 ^ 2 + p.2 ^ 2 = vSq ∧
      (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).det = 0 := by
  intro muTilde sigmaTilde vSq p
  have hmuT_sq : muTilde ^ 2 = (μ + ε) ^ 3 / (lam ^ 2 * μ) := by
    dsimp [muTilde]
    rw [mul_pow, div_pow, Real.sq_sqrt (div_nonneg hsum.le hμ.le)]
    field_simp [hlam.ne', hμ.ne']
  have hsigT : sigmaTilde = σ * muTilde / (μ + ε) := by
    dsimp [sigmaTilde, muTilde]; field_simp [hsum.ne', hlam.ne']
  have hv_ell : vSq * (muTilde ^ 2 * (1 - vSq) ^ 2 + (sigmaTilde - muTilde * γ * vSq) ^ 2) = 1 := by
    have hfac : vSq * (muTilde ^ 2 * (1 - vSq) ^ 2 + (sigmaTilde - muTilde * γ * vSq) ^ 2) =
        (((μ + ε - x) ^ 2 + (σ - γ * x) ^ 2) * x) / (lam ^ 2 * μ) := by
      dsimp [vSq]
      rw [hsigT]
      calc (x / (μ + ε)) * (muTilde ^ 2 * (1 - x / (μ + ε)) ^ 2 +
            (σ * muTilde / (μ + ε) - muTilde * γ * (x / (μ + ε))) ^ 2)
          = muTilde ^ 2 * (((μ + ε - x) ^ 2 + (σ - γ * x) ^ 2) * x / (μ + ε) ^ 3) := by
            field_simp [hsum.ne']
        _ = (((μ + ε - x) ^ 2 + (σ - γ * x) ^ 2) * x) / (lam ^ 2 * μ) := by
            rw [hmuT_sq]; field_simp [hsum.ne', hlam.ne', hμ.ne']
    rw [hfac, div_eq_one_iff_eq (by positivity)]
    linarith [stuartLandauCubicSingularityG_factored x μ σ ε lam γ]
  obtain ⟨hp_eq, hp_norm⟩ := stuartLandauCubicEqParam_is_eq_of_ellipse hv_ell
  refine ⟨hp_eq, hp_norm, ?_⟩
  rw [stuartLandauCubicJacobian_det, hp_norm]
  have hdet_scale : muTilde ^ 2 * (1 - vSq) * (1 - 3 * vSq) +
      (sigmaTilde - muTilde * γ * vSq) * (sigmaTilde - 3 * muTilde * γ * vSq) =
      (muTilde ^ 2 / (μ + ε) ^ 2) * stuartLandauCubicSingularityGx x μ σ ε γ := by
    dsimp only [vSq]; rw [hsigT, stuartLandauCubicSingularityGx_apply]
    field_simp [hsum.ne']; ring
  rw [hdet_scale, hGx, mul_zero]

/-- For `0 < μ`, `0 < lam`, and `|γ| < √3`, mapping `stuartLandauHysteresisPlus μ lam γ` into
reduced coordinates `(muTilde, sigmaTilde, vSq)` yields `stuartLandauReducedHysteresisPlus γ` and
a singular equilibrium (`det J = 0`) of `stuartLandauCubicPlanarField`. -/
theorem stuartLandauCubic_reduced_hysteresis_plus {μ lam γ : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hγ : |γ| < Real.sqrt 3) :
    let h := stuartLandauHysteresisPlus μ lam γ
    let muTilde : ℝ := ((μ + h.1) / lam) * Real.sqrt ((μ + h.1) / μ)
    let sigmaTilde : ℝ := (h.2.1 / lam) * Real.sqrt ((μ + h.1) / μ)
    let vSq : ℝ := h.2.2 / (μ + h.1)
    let p : ℝ × ℝ := stuartLandauCubicEqParam muTilde sigmaTilde γ vSq
    0 < μ + h.1 ∧
      (muTilde, sigmaTilde, vSq) = stuartLandauReducedHysteresisPlus γ ∧
      stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
      p.1 ^ 2 + p.2 ^ 2 = vSq ∧
      (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).det = 0 := by
  intro h muTilde sigmaTilde vSq p
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hγ_bounds := abs_lt.mp hγ
  have hs_pos : 0 < 1 + γ / Real.sqrt 3 := by
    have : -1 < γ / Real.sqrt 3 := (lt_div_iff₀ hs3_pos).mpr (by linarith [hγ_bounds.1])
    linarith
  have hD_pos : 0 < 1 + γ ^ 2 := by positivity
  set q := (lam ^ 2) ^ (1 / 3 : ℝ) * μ ^ (1 / 3 : ℝ) / (1 + γ ^ 2) ^ (1 / 3 : ℝ)
  have hq_pos : 0 < q := div_pos (mul_pos (Real.rpow_pos_of_pos (sq_pos_of_pos hlam) _)
    (Real.rpow_pos_of_pos hμ _)) (Real.rpow_pos_of_pos hD_pos _)
  have hq3 : q ^ 3 = lam ^ 2 * μ / (1 + γ ^ 2) := by
    dsimp [q]
    rw [div_pow, mul_pow, rpow_one_third_cubed (sq_nonneg lam), rpow_one_third_cubed hμ.le,
      rpow_one_third_cubed hD_pos.le]
  have hX_eq : μ + h.1 = (3 / 2) * (1 + γ / Real.sqrt 3) * q := by
    dsimp only [h, q]; rw [stuartLandauHysteresisPlus_apply]; ring
  have hS_eq : h.2.1 = (3 / 2) * (γ - 1 / Real.sqrt 3) * q := by
    dsimp only [h, q]; rw [stuartLandauHysteresisPlus_apply]; ring
  have hx_eq : h.2.2 = q := rfl
  have hsum : 0 < μ + h.1 := by rw [hX_eq]; positivity
  have hvSq : vSq = (2 / 3) * (1 + γ / Real.sqrt 3)⁻¹ := by
    dsimp [vSq]; rw [hx_eq, hX_eq]; field_simp [hq_pos.ne', hs_pos.ne']
  have hmuT : muTilde = (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) *
      (1 + γ / Real.sqrt 3) ^ (3 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ) := by
    refine (sq_eq_sq₀ (by dsimp [muTilde]; positivity) (by positivity)).mp ?_
    have hL : muTilde ^ 2 = (27 / 8) * (1 + γ / Real.sqrt 3) ^ 3 / (1 + γ ^ 2) := by
      dsimp [muTilde]
      rw [mul_pow, div_pow, Real.sq_sqrt (div_nonneg hsum.le hμ.le), hX_eq]
      calc ((3 / 2) * (1 + γ / Real.sqrt 3) * q) ^ 2 / lam ^ 2 *
            ((3 / 2) * (1 + γ / Real.sqrt 3) * q / μ)
          = (27 / 8) * (1 + γ / Real.sqrt 3) ^ 3 * q ^ 3 / (lam ^ 2 * μ) := by
            field_simp [hlam.ne', hμ.ne']; ring
        _ = (27 / 8) * (1 + γ / Real.sqrt 3) ^ 3 / (1 + γ ^ 2) := by
            rw [hq3]; field_simp [hD_pos.ne', hlam.ne', hμ.ne']
    have hR : ((3 * Real.sqrt 3 / (2 * Real.sqrt 2)) *
        (1 + γ / Real.sqrt 3) ^ (3 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
        (27 / 8) * (1 + γ / Real.sqrt 3) ^ 3 / (1 + γ ^ 2) := by
      rw [div_pow, mul_pow, div_pow, mul_pow, mul_pow, hs3_sq, hs2_sq,
        rpow_three_halves_sq hs_pos.le, rpow_one_half_sq hD_pos.le]
      ring
    rw [hL, hR]
  have hsigT : sigmaTilde = (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) * (γ - 1 / Real.sqrt 3) *
      (1 + γ / Real.sqrt 3) ^ (1 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ) := by
    have hcoeff : h.2.1 / lam = ((γ - 1 / Real.sqrt 3) / (1 + γ / Real.sqrt 3)) *
        ((μ + h.1) / lam) := by
      rw [hS_eq, hX_eq]
      calc (3 / 2 * (γ - 1 / Real.sqrt 3) * q) / lam
          = ((γ - 1 / Real.sqrt 3) / (1 + γ / Real.sqrt 3) * (1 + γ / Real.sqrt 3)) *
              ((3 / 2) * q / lam) := by rw [div_mul_cancel₀ _ hs_pos.ne']; ring
        _ = (γ - 1 / Real.sqrt 3) / (1 + γ / Real.sqrt 3) *
              (3 / 2 * (1 + γ / Real.sqrt 3) * q / lam) := by ring
    have hrel : sigmaTilde = ((γ - 1 / Real.sqrt 3) / (1 + γ / Real.sqrt 3)) * muTilde := by
      calc sigmaTilde = (h.2.1 / lam) * Real.sqrt ((μ + h.1) / μ) := rfl
        _ = (((γ - 1 / Real.sqrt 3) / (1 + γ / Real.sqrt 3)) * ((μ + h.1) / lam)) *
              Real.sqrt ((μ + h.1) / μ) := by rw [hcoeff]
        _ = ((γ - 1 / Real.sqrt 3) / (1 + γ / Real.sqrt 3)) * muTilde := by
              dsimp only [muTilde]; ring
    have hrpow_split : (1 + γ / Real.sqrt 3) ^ (3 / 2 : ℝ) =
        (1 + γ / Real.sqrt 3) * (1 + γ / Real.sqrt 3) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one]
    rw [hrel, hmuT, hrpow_split]
    calc ((γ - 1 / Real.sqrt 3) / (1 + γ / Real.sqrt 3)) *
          ((3 * Real.sqrt 3 / (2 * Real.sqrt 2)) *
            ((1 + γ / Real.sqrt 3) * (1 + γ / Real.sqrt 3) ^ (1 / 2 : ℝ)) /
            (1 + γ ^ 2) ^ (1 / 2 : ℝ))
        = ((γ - 1 / Real.sqrt 3) / (1 + γ / Real.sqrt 3) * (1 + γ / Real.sqrt 3)) *
            ((3 * Real.sqrt 3 / (2 * Real.sqrt 2)) * (1 + γ / Real.sqrt 3) ^ (1 / 2 : ℝ) /
              (1 + γ ^ 2) ^ (1 / 2 : ℝ)) := by ring
      _ = (3 * Real.sqrt 3 / (2 * Real.sqrt 2)) * (γ - 1 / Real.sqrt 3) *
            (1 + γ / Real.sqrt 3) ^ (1 / 2 : ℝ) / (1 + γ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [div_mul_cancel₀ _ hs_pos.ne']; ring
  obtain ⟨hG, hGx, _⟩ := (stuartLandauCubic_hysteresis_iff hμ.le h.2.2 h.2.1 h.1 lam γ).mpr
    (Or.inl rfl)
  obtain ⟨hp_eq, hp_norm, hp_det⟩ :=
    reduced_eq_and_det_zero_of_singularity hμ hsum hlam h.2.2 h.2.1 γ hG hGx
  exact ⟨hsum, by rw [stuartLandauReducedHysteresisPlus_apply, hmuT, hsigT, hvSq],
    hp_eq, hp_norm, hp_det⟩

/-- For `0 < μ`, `0 < lam`, and `|γ| < √3`, mapping `stuartLandauHysteresisMinus μ lam γ` into
reduced coordinates `(muTilde, sigmaTilde, vSq)` yields `stuartLandauReducedHysteresisMinus γ` and
a singular equilibrium (`det J = 0`) of `stuartLandauCubicPlanarField`. -/
theorem stuartLandauCubic_reduced_hysteresis_minus {μ lam γ : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hγ : |γ| < Real.sqrt 3) :
    let h := stuartLandauHysteresisMinus μ lam γ
    let muTilde : ℝ := ((μ + h.1) / lam) * Real.sqrt ((μ + h.1) / μ)
    let sigmaTilde : ℝ := (h.2.1 / lam) * Real.sqrt ((μ + h.1) / μ)
    let vSq : ℝ := h.2.2 / (μ + h.1)
    let p : ℝ × ℝ := stuartLandauCubicEqParam muTilde sigmaTilde γ vSq
    0 < μ + h.1 ∧
      (muTilde, sigmaTilde, vSq) = stuartLandauReducedHysteresisMinus γ ∧
      stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
      p.1 ^ 2 + p.2 ^ 2 = vSq ∧
      (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).det = 0 := by
  intro h muTilde sigmaTilde vSq p
  have hneg : |-γ| < Real.sqrt 3 := by rwa [abs_neg]
  obtain ⟨hsum_p, hred_p, _⟩ := stuartLandauCubic_reduced_hysteresis_plus hμ hlam hneg
  have hsym := (stuartLandauHysteresis_branch_symm μ lam γ).2.2
  have h1 : (stuartLandauHysteresisPlus μ lam (-γ)).1 = h.1 := by rw [hsym]
  have h2 : (stuartLandauHysteresisPlus μ lam (-γ)).2.1 = -h.2.1 := by rw [hsym]
  have h3 : (stuartLandauHysteresisPlus μ lam (-γ)).2.2 = h.2.2 := by rw [hsym]
  have hsum : 0 < μ + h.1 := by rwa [h1] at hsum_p
  rw [h1, h2, h3, stuartLandauReducedHysteresisPlus_apply, Prod.mk.injEq, Prod.mk.injEq] at hred_p
  rcases hred_p with ⟨hm, hs, hv⟩
  have hred : (muTilde, sigmaTilde, vSq) = stuartLandauReducedHysteresisMinus γ := by
    rw [stuartLandauReducedHysteresisMinus_apply, Prod.mk.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [muTilde]
      rw [hm]; congr 2 <;> ring
    · have hs' : sigmaTilde = -((-h.2.1 / lam) * Real.sqrt ((μ + h.1) / μ)) := by
        dsimp [sigmaTilde]; ring
      rw [hs', hs]
      have harg : 1 + -γ / Real.sqrt 3 = 1 - γ / Real.sqrt 3 := by ring
      have hsqg : (-γ) ^ 2 = γ ^ 2 := by ring
      rw [harg, hsqg]
      have hsub : -(-γ - 1 / Real.sqrt 3) = γ + 1 / Real.sqrt 3 := by ring
      ring
    · dsimp [vSq]
      rw [hv]; congr 2; ring
  obtain ⟨hG, hGx, _⟩ := (stuartLandauCubic_hysteresis_iff hμ.le h.2.2 h.2.1 h.1 lam γ).mpr
    (Or.inr rfl)
  obtain ⟨hp_eq, hp_norm, hp_det⟩ :=
    reduced_eq_and_det_zero_of_singularity hμ hsum hlam h.2.2 h.2.1 γ hG hGx
  exact ⟨hsum, hred, hp_eq, hp_norm, hp_det⟩

/-- At `γ = 0`, the reduced hysteresis cusps match `(3√3 / (2√2), ∓ 3 / (2√2), 2/3)` and the
frequency-inhomogeneity fold-curve cusp `(stuartLandauFreqCritMu (2/3),
∓ stuartLandauFreqCritSigma (2/3))`. -/
theorem stuartLandauReducedHysteresis_at_zero_gamma :
    stuartLandauReducedHysteresisPlus 0 =
      (3 * Real.sqrt 3 / (2 * Real.sqrt 2), -(3 / (2 * Real.sqrt 2)), 2 / 3) ∧
    stuartLandauReducedHysteresisMinus 0 =
      (3 * Real.sqrt 3 / (2 * Real.sqrt 2), 3 / (2 * Real.sqrt 2), 2 / 3) ∧
    (stuartLandauReducedHysteresisPlus 0).1 = stuartLandauFreqCritMu (2 / 3) ∧
    (stuartLandauReducedHysteresisMinus 0).2.1 = stuartLandauFreqCritSigma (2 / 3) := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨hcrit_sig, hcrit_mu⟩ := stuartLandauFreqCritCurve_at_two_thirds
  have hp : stuartLandauReducedHysteresisPlus 0 =
      (3 * Real.sqrt 3 / (2 * Real.sqrt 2), -(3 / (2 * Real.sqrt 2)), 2 / 3) := by
    rw [stuartLandauReducedHysteresisPlus_apply]
    simp only [zero_div, add_zero, zero_sub, zero_pow two_ne_zero, Real.one_rpow, div_one,
      mul_one, inv_one]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    field_simp [hs2_pos.ne', hs3_pos.ne']
  have hm : stuartLandauReducedHysteresisMinus 0 =
      (3 * Real.sqrt 3 / (2 * Real.sqrt 2), 3 / (2 * Real.sqrt 2), 2 / 3) := by
    rw [stuartLandauReducedHysteresisMinus_apply]
    simp only [zero_div, sub_zero, zero_add, add_zero, zero_pow two_ne_zero, Real.one_rpow,
      div_one, mul_one, inv_one]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    field_simp [hs2_pos.ne', hs3_pos.ne']
  exact ⟨hp, hm, by rw [hp, hcrit_mu], by rw [hm, hcrit_sig]⟩

/-- For `0 < μ`, `0 < lam`, and `0 < μ + ε`, the curved bifurcation condition
`(4 / 27) * (μ + ε) ^ 3 = lam ^ 2 * μ` holds if and only if `muTilde = 3 * Real.sqrt 3 / 2`. -/
theorem stuartLandauCubic_reduced_bifurcation_muTilde_iff {μ ε lam : ℝ} (hμ : 0 < μ)
    (hsum : 0 < μ + ε) (hlam : 0 < lam) :
    (4 / 27) * (μ + ε) ^ 3 = lam ^ 2 * μ ↔
      ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ) = 3 * Real.sqrt 3 / 2 := by
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  conv_rhs => rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, div_pow,
    Real.sq_sqrt (div_nonneg hsum.le hμ.le), div_pow, mul_pow, hs3_sq]
  field_simp [hlam.ne', hμ.ne']
  constructor <;> intro h <;> linarith

/-- Reduced coordinates and singular equilibrium property along the curved bifurcation locus
`(4 / 27) * (μ + ε) ^ 3 = lam ^ 2 * μ`, `σ = γ * (μ + ε) / 3`, `x = (μ + ε) / 3`. -/
theorem stuartLandauCubic_reduced_bifurcation_locus {μ ε lam : ℝ} (hμ : 0 < μ) (hsum : 0 < μ + ε)
    (hlam : 0 < lam) (γ : ℝ) (hbif : (4 / 27) * (μ + ε) ^ 3 = lam ^ 2 * μ) :
    let σ : ℝ := γ * (μ + ε) / 3
    let x : ℝ := (μ + ε) / 3
    let muTilde : ℝ := ((μ + ε) / lam) * Real.sqrt ((μ + ε) / μ)
    let sigmaTilde : ℝ := (σ / lam) * Real.sqrt ((μ + ε) / μ)
    let vSq : ℝ := x / (μ + ε)
    let p : ℝ × ℝ := stuartLandauCubicEqParam muTilde sigmaTilde γ vSq
    muTilde = 3 * Real.sqrt 3 / 2 ∧
      vSq = 1 / 3 ∧
      sigmaTilde = (1 / 3) * γ * muTilde ∧
      sigmaTilde = γ * Real.sqrt 3 / 2 ∧
      stuartLandauCubicPlanarField muTilde sigmaTilde γ p = 0 ∧
      p.1 ^ 2 + p.2 ^ 2 = 1 / 3 ∧
      (stuartLandauCubicJacobian muTilde sigmaTilde γ p.1 p.2).det = 0 := by
  intro σ x muTilde sigmaTilde vSq p
  have hmuT : muTilde = 3 * Real.sqrt 3 / 2 :=
    (stuartLandauCubic_reduced_bifurcation_muTilde_iff hμ hsum hlam).mp hbif
  have hvSq : vSq = 1 / 3 := by dsimp [vSq, x]; field_simp [hsum.ne']
  have hsig1 : sigmaTilde = (1 / 3) * γ * muTilde := by
    dsimp [sigmaTilde, muTilde, σ]; ring
  have hsig2 : sigmaTilde = γ * Real.sqrt 3 / 2 := by rw [hsig1, hmuT]; ring
  obtain ⟨hG, hGx, _⟩ := (stuartLandauCubic_bifurcation_iff hμ x σ ε lam γ).mpr
    (Or.inr ⟨hbif, rfl, rfl⟩)
  obtain ⟨hp_eq, hp_norm, hp_det⟩ :=
    reduced_eq_and_det_zero_of_singularity hμ hsum hlam x σ γ hG hGx
  exact ⟨hmuT, hvSq, hsig1, hsig2, hp_eq, hp_norm.trans hvSq, hp_det⟩

/-- For all `|γ| < √3`, the reduced bifurcation height `3√3 / 2` lies strictly above both reduced
hysteresis cusp heights `(stuartLandauReducedHysteresisPlus γ).1` and
`(stuartLandauReducedHysteresisMinus γ).1`. -/
theorem stuartLandauReducedHysteresis_muTilde_lt_bifurcation {γ : ℝ} (hγ : |γ| < Real.sqrt 3) :
    (3 * Real.sqrt 3 / 2) ^ 2 - (stuartLandauReducedHysteresisPlus γ).1 ^ 2 =
        (27 / 8) * (1 - γ / Real.sqrt 3) ^ 3 / (1 + γ ^ 2) ∧
      (3 * Real.sqrt 3 / 2) ^ 2 - (stuartLandauReducedHysteresisMinus γ).1 ^ 2 =
        (27 / 8) * (1 + γ / Real.sqrt 3) ^ 3 / (1 + γ ^ 2) ∧
      (stuartLandauReducedHysteresisPlus γ).1 < 3 * Real.sqrt 3 / 2 ∧
      (stuartLandauReducedHysteresisMinus γ).1 < 3 * Real.sqrt 3 / 2 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hγ_bounds := abs_lt.mp hγ
  have hs_plus : 0 < 1 + γ / Real.sqrt 3 := by
    have : -1 < γ / Real.sqrt 3 := (lt_div_iff₀ hs3_pos).mpr (by linarith [hγ_bounds.1])
    linarith
  have hs_minus : 0 < 1 - γ / Real.sqrt 3 := by
    have : γ / Real.sqrt 3 < 1 := (div_lt_one hs3_pos).mpr hγ_bounds.2
    linarith
  have hD_pos : 0 < 1 + γ ^ 2 := by positivity
  have hsum_cubes : (1 + γ / Real.sqrt 3) ^ 3 + (1 - γ / Real.sqrt 3) ^ 3 = 2 * (1 + γ ^ 2) := by
    have hsq : (γ / Real.sqrt 3) ^ 2 = γ ^ 2 / 3 := by rw [div_pow, hs3_sq]
    calc (1 + γ / Real.sqrt 3) ^ 3 + (1 - γ / Real.sqrt 3) ^ 3
        = 2 + 6 * (γ / Real.sqrt 3) ^ 2 := by ring
      _ = 2 * (1 + γ ^ 2) := by rw [hsq]; ring
  have hplus_sq : (stuartLandauReducedHysteresisPlus γ).1 ^ 2 =
      (27 / 8) * (1 + γ / Real.sqrt 3) ^ 3 / (1 + γ ^ 2) := by
    rw [stuartLandauReducedHysteresisPlus_apply]
    dsimp only
    rw [div_pow, mul_pow, div_pow, mul_pow, mul_pow, hs3_sq, hs2_sq,
      rpow_three_halves_sq hs_plus.le, rpow_one_half_sq hD_pos.le]
    ring
  have hminus_sq : (stuartLandauReducedHysteresisMinus γ).1 ^ 2 =
      (27 / 8) * (1 - γ / Real.sqrt 3) ^ 3 / (1 + γ ^ 2) := by
    rw [stuartLandauReducedHysteresisMinus_apply]
    dsimp only
    rw [div_pow, mul_pow, div_pow, mul_pow, mul_pow, hs3_sq, hs2_sq,
      rpow_three_halves_sq hs_minus.le, rpow_one_half_sq hD_pos.le]
    ring
  have hbif_sq : (3 * Real.sqrt 3 / 2) ^ 2 = 27 / 4 := by
    rw [div_pow, mul_pow, hs3_sq]; norm_num
  have hscaled := congrArg (fun t ↦ (27 / 8 : ℝ) * t / (1 + γ ^ 2)) hsum_cubes
  rw [mul_add, add_div] at hscaled
  have hdiff_plus : (3 * Real.sqrt 3 / 2) ^ 2 - (stuartLandauReducedHysteresisPlus γ).1 ^ 2 =
      (27 / 8) * (1 - γ / Real.sqrt 3) ^ 3 / (1 + γ ^ 2) := by
    rw [hbif_sq, hplus_sq]
    have hsplit : (27 / 8 : ℝ) * (2 * (1 + γ ^ 2)) / (1 + γ ^ 2) = 27 / 4 := by
      field_simp [hD_pos.ne']; ring
    linarith
  have hdiff_minus : (3 * Real.sqrt 3 / 2) ^ 2 - (stuartLandauReducedHysteresisMinus γ).1 ^ 2 =
      (27 / 8) * (1 + γ / Real.sqrt 3) ^ 3 / (1 + γ ^ 2) := by
    rw [hbif_sq, hminus_sq]
    have hsplit : (27 / 8 : ℝ) * (2 * (1 + γ ^ 2)) / (1 + γ ^ 2) = 27 / 4 := by
      field_simp [hD_pos.ne']; ring
    linarith
  have hlt_plus : (stuartLandauReducedHysteresisPlus γ).1 < 3 * Real.sqrt 3 / 2 := by
    have hpos : 0 < (3 * Real.sqrt 3 / 2) ^ 2 - (stuartLandauReducedHysteresisPlus γ).1 ^ 2 := by
      rw [hdiff_plus]; positivity
    have hnn : 0 ≤ (stuartLandauReducedHysteresisPlus γ).1 := by
      rw [stuartLandauReducedHysteresisPlus_apply]; dsimp only; positivity
    exact (sq_lt_sq₀ hnn (by positivity)).mp (by linarith)
  have hlt_minus : (stuartLandauReducedHysteresisMinus γ).1 < 3 * Real.sqrt 3 / 2 := by
    have hpos : 0 < (3 * Real.sqrt 3 / 2) ^ 2 - (stuartLandauReducedHysteresisMinus γ).1 ^ 2 := by
      rw [hdiff_minus]; positivity
    have hnn : 0 ≤ (stuartLandauReducedHysteresisMinus γ).1 := by
      rw [stuartLandauReducedHysteresisMinus_apply]; dsimp only; positivity
    exact (sq_lt_sq₀ hnn (by positivity)).mp (by linarith)
  exact ⟨hdiff_plus, hdiff_minus, hlt_plus, hlt_minus⟩

end ReducedReconciliation

end Papers.arxiv_2602_12434

end
