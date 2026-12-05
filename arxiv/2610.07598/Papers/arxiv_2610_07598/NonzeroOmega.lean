module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.NonzeroOmegaConvective
public import Papers.arxiv_2610_07598.NonzeroTheta

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Full Nonzero-Mode Vorticity Energy Estimate (`\eqref{2.16}`)

Combination of the nonzero-mode vorticity linear balance (`NonzeroOmegaLinear`), buoyancy forcing
estimate `J₁`–`J₆`, streamfunction convective estimate `J₁₂` (`NonzeroOmegaConvective`), and the
generic mode-advection bounds `advect_term1_bound`..`advect_term5_bound` (`J₇`–`J₁₁`) into the
complete differential energy inequality `\eqref{2.16}` for Nangao Zhang, *Stability threshold of the
Poiseuille flow in 2D Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`,
`arXiv:2610.07598v1`), Sections 2 and 4, under standard Lean axioms.

## Main declarations

* `omegaConvectiveConst`: explicit `m`-dependent constant in `\eqref{2.16}`.
* `nonzeroOmegaEnergy_2_16`: full nonzero-mode vorticity energy estimate `\eqref{2.16}` for any
  `IsPoiseuilleNSBSolution` across all three vertical domains `D ∈ {ℝ, [0, ∞), [-1, 1]}`.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Proposition 2.2 / Proposition 2.4 (`\eqref{2.16}`) and
Section 4 (`\eqref{4.65}`–`\eqref{j12}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter

/-- Explicit `m`-dependent constant in `nonzeroOmegaEnergy_2_16` (`\eqref{2.16}`). -/
noncomputable def omegaConvectiveConst (m : ℝ) : ℝ :=
  omegaBuoyancyConst + 3 * advTerm1Const m + 3 * advTerm2Const m +
    20 * advTerm3Const m + (15 / 2 : ℝ) * advTerm4Const m +
    300 * advTerm5Const m + omegaStreamAdvectConst m

theorem omegaConvectiveConst_def (m : ℝ) :
    omegaConvectiveConst m =
      omegaBuoyancyConst + 3 * advTerm1Const m + 3 * advTerm2Const m +
        20 * advTerm3Const m + (15 / 2 : ℝ) * advTerm4Const m +
        300 * advTerm5Const m + omegaStreamAdvectConst m := by rfl

theorem omegaConvectiveConst_pos (m : ℝ) : 0 < omegaConvectiveConst m := by
  rw [omegaConvectiveConst_def]
  have h1 := omegaBuoyancyConst_pos
  have h2 := advTerm1Const_pos m
  have h3 := advTerm2Const_pos m
  have h4 := advTerm3Const_pos m
  have h5 := advTerm4Const_pos m
  have h6 := advTerm5Const_pos m
  have h7 := omegaStreamAdvectConst_pos m
  linarith

private theorem expModeBound_le_const {ν μ p δ₀ t B₁ B₂ : ℝ} {u : ℤ → ℝ}
    (hB : B₁ ≤ B₂) (h : ExpModeBound ν μ p δ₀ t u B₁) :
    ExpModeBound ν μ p δ₀ t u B₂ :=
  ⟨h.1, h.2.trans hB⟩

private theorem omega_advect_hEf_bounds {D : VerticalDomain} {ν μ m δ₀ t : ℝ} (hν : 0 < ν)
    {ωk φk : ℤ → ℝ → ℂ} (hreg : ∀ k ≠ 0, ModeProfileRegular D (ωk k))
    (hsumE : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) *
      modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1)) :
    ExpModeBound ν μ (2 * m) δ₀ t (fun k ↦ yNormSq D (ωk k))
        (2 * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
      ExpModeBound ν μ (2 * m - 1 / 2) δ₀ t (fun k ↦ yNormSq D (dyFun (ωk k)))
        (2 ^ 9 * ν ^ (-(1 / 2 : ℝ)) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) ∧
      ExpModeBound ν μ (2 * m + 1 / 2) δ₀ t (fun k ↦ yNormSq D fun y ↦ (y : ℂ) * ωk k y)
        (2 ^ 11 * ν ^ (1 / 2 : ℝ) * nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk) := by
  let E_ω := nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk
  have hEω_nn : 0 ≤ E_ω := nonzeroOmegaEnergy_nonneg hν hreg
  obtain ⟨h0, hdy, hy, _⟩ := exp_tsum_nonzeroOmegaEnergy_bounds (μ := μ) (δ₀ := δ₀) (t := t)
    hν hreg hsumE
  refine ⟨h0, ?_, ?_⟩
  · refine expModeBound_le_const ?_ hdy
    have h1 : (4 : ℝ) ≤ 2 ^ 9 := by norm_num
    have hnn : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * E_ω := mul_nonneg (by positivity) hEω_nn
    calc 4 * ν ^ (-(1 / 2 : ℝ)) * E_ω = 4 * (ν ^ (-(1 / 2 : ℝ)) * E_ω) := by ring
      _ ≤ 2 ^ 9 * (ν ^ (-(1 / 2 : ℝ)) * E_ω) := mul_le_mul_of_nonneg_right h1 hnn
      _ = 2 ^ 9 * ν ^ (-(1 / 2 : ℝ)) * E_ω := by ring
  · refine expModeBound_le_const ?_ hy
    have h1 : (1 : ℝ) ≤ 2 ^ 11 := by norm_num
    have hnn : 0 ≤ ν ^ (1 / 2 : ℝ) * E_ω := mul_nonneg (by positivity) hEω_nn
    calc ν ^ (1 / 2 : ℝ) * E_ω = 1 * (ν ^ (1 / 2 : ℝ) * E_ω) := by ring
      _ ≤ 2 ^ 11 * (ν ^ (1 / 2 : ℝ) * E_ω) := mul_le_mul_of_nonneg_right h1 hnn
      _ = 2 ^ 11 * ν ^ (1 / 2 : ℝ) * E_ω := by ring

private theorem summable_of_abs_rpow_mul {m : ℝ} {f : {k : ℤ // k ≠ 0} → ℝ}
    (hf : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * |f k|) :
    Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * f k := by
  have heq : (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * |f k|) =
      fun k : {k : ℤ // k ≠ 0} ↦ abs (|(k.1 : ℝ)| ^ (2 * m) * f k) := funext fun k ↦ by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [heq] at hf
  exact hf.of_abs

private theorem exp_tsum_mono_of_abs {ν μ m δ₀ t B : ℝ} {f : {k : ℤ // k ≠ 0} → ℝ}
    (hf : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * |f k|)
    (hB : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * |f k| ≤ B) :
    Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * f k ≤ B := by
  have hsum := summable_of_abs_rpow_mul hf
  refine le_trans ?_ hB
  refine mul_le_mul_of_nonneg_left (hsum.tsum_mono hf fun k ↦ ?_) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (le_abs_self (f k)) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem omegaConvective_combine_abstract
    {ν μ D_ω D_θ u_sup rtE_ω rtD_ω rtE_ω0 rtD_ω0 C0 C1 C2 C3 C4 C5 C12
      S_ω rhs hb h1 h2 h3 h4 h5 h12 : ℝ}
    (hν : 0 < ν) (hμ : 0 ≤ μ) (hν1 : ν ≤ 1)
    (hD_ω : 0 ≤ D_ω) (hD_θ : 0 ≤ D_θ) (hu_sup : 0 ≤ u_sup)
    (hrtE_ω : 0 ≤ rtE_ω) (hrtD_ω : 0 ≤ rtD_ω) (hrtE_ω0 : 0 ≤ rtE_ω0) (hrtD_ω0 : 0 ≤ rtD_ω0)
    (hsq_Dω : rtD_ω * rtD_ω = D_ω)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4) (hC5 : 0 ≤ C5)
    (hC12 : 0 ≤ C12)
    (hlin : S_ω + (7 / 16 : ℝ) * D_ω ≤ rhs)
    (hrhs : rhs ≤ hb + h1 + h2 + 5 * h3 + (5 / 2 : ℝ) * h4 + 100 * h5 + h12)
    (hhb : hb ≤ (1 / 8 : ℝ) * D_ω +
      C0 * (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * D_θ)
    (hh1 : h1 ≤ C1 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * rtD_ω * rtD_ω0 +
      (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω +
      ν ^ (1 / 8 : ℝ) * ν ^ (-(2 / 3 : ℝ)) * rtE_ω * D_ω))
    (hh2 : h2 ≤ C2 * (ν ^ (-(1 / 8 : ℝ)) * ν ^ (-(1 / 3 : ℝ)) * rtE_ω0 * D_ω +
      ν ^ (-(1 / 2 : ℝ)) * rtE_ω0 * rtD_ω * rtD_ω +
      (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω +
      ν ^ (1 / 8 : ℝ) * ν ^ (-(2 / 3 : ℝ)) * rtE_ω * D_ω))
    (hh3 : h3 ≤ C3 * (ν ^ (-(2 / 3 : ℝ)) * u_sup * D_ω +
      ν ^ (1 / 4 : ℝ) * ν ^ (-(3 / 4 : ℝ)) * rtE_ω * rtD_ω * rtD_ω0 +
      (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) +
        ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω +
      ν ^ (1 / 4 : ℝ) * ν ^ (-(3 / 4 : ℝ)) * rtE_ω * D_ω))
    (hh4 : h4 ≤ C4 * (ν ^ (-(2 / 3 : ℝ)) * u_sup * D_ω +
      ν ^ (-(1 / 2 : ℝ)) * rtE_ω0 * rtD_ω * rtD_ω +
      (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) +
        ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω))
    (hh5 : h5 ≤ C5 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω0 * rtD_ω * rtD_ω +
      (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω +
      ν ^ (1 / 4 : ℝ) * ν⁻¹ * rtE_ω * D_ω))
    (hh12 : h12 ≤ C12 * (ν ^ (-(3 / 4 : ℝ)) * u_sup * D_ω + ν ^ (-(3 / 4 : ℝ)) * rtE_ω * D_ω)) :
    S_ω + (1 / 4 : ℝ) * D_ω ≤
      (C0 + 3 * C1 + 3 * C2 + 20 * C3 + (15 / 2 : ℝ) * C4 + 300 * C5 + C12) *
        (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * rtD_ω * rtD_ω0 +
          ν ^ (-(3 / 4 : ℝ)) * rtE_ω * D_ω +
          ν ^ (-(1 / 2 : ℝ)) * rtE_ω0 * D_ω +
          ν ^ (-(3 / 4 : ℝ)) * u_sup * D_ω +
          (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * D_θ) := by
  have h14_14 : ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ)) = ν ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hν]; congr 1; norm_num
  have h14_12 : ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) = ν ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hν]; congr 1; norm_num
  have h14_34 : ν ^ (1 / 4 : ℝ) * ν ^ (-(3 / 4 : ℝ)) = ν ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hν]; congr 1; norm_num
  have h14_m1 : ν ^ (1 / 4 : ℝ) * ν⁻¹ = ν ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one ν, ← Real.rpow_add hν]; congr 1; norm_num
  have hν_12_34 : ν ^ (-(1 / 2 : ℝ)) ≤ ν ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num)
  have hν_23_34 : ν ^ (-(2 / 3 : ℝ)) ≤ ν ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num)
  have hν_1324_34 : ν ^ (1 / 8 : ℝ) * ν ^ (-(2 / 3 : ℝ)) ≤ ν ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hν]
    exact Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num)
  have hν_1124_12 : ν ^ (-(1 / 8 : ℝ)) * ν ^ (-(1 / 3 : ℝ)) ≤ ν ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hν]
    exact Real.rpow_le_rpow_of_exponent_ge hν hν1 (by norm_num)
  set X1 := ν ^ (-(1 / 2 : ℝ)) * rtE_ω * rtD_ω * rtD_ω0
  set X2 := ν ^ (-(3 / 4 : ℝ)) * rtE_ω * D_ω
  set X3 := ν ^ (-(1 / 2 : ℝ)) * rtE_ω0 * D_ω
  set X4 := ν ^ (-(3 / 4 : ℝ)) * u_sup * D_ω
  set X5 := (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) * D_θ
  have hX1 : 0 ≤ X1 := by positivity
  have hX2 : 0 ≤ X2 := by positivity
  have hX3 : 0 ≤ X3 := by positivity
  have hX4 : 0 ≤ X4 := by positivity
  have hX5 : 0 ≤ X5 := by
    have hμ0 : 0 ≤ ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ)) :=
      add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hμ _))
        (mul_nonneg (by positivity) (Real.rpow_nonneg hμ _))
    exact mul_nonneg hμ0 hD_θ
  have hm12 : ν ^ (-(1 / 2 : ℝ)) * rtE_ω * D_ω ≤ X2 := by
    dsimp [X2]; rw [mul_assoc _ rtE_ω D_ω, mul_assoc _ rtE_ω D_ω]
    exact mul_le_mul_of_nonneg_right hν_12_34 (mul_nonneg hrtE_ω hD_ω)
  have hm1324 : ν ^ (1 / 8 : ℝ) * ν ^ (-(2 / 3 : ℝ)) * rtE_ω * D_ω ≤ X2 := by
    dsimp [X2]; rw [mul_assoc _ rtE_ω D_ω, mul_assoc _ rtE_ω D_ω]
    exact mul_le_mul_of_nonneg_right hν_1324_34 (mul_nonneg hrtE_ω hD_ω)
  have hm1124 : ν ^ (-(1 / 8 : ℝ)) * ν ^ (-(1 / 3 : ℝ)) * rtE_ω0 * D_ω ≤ X3 := by
    dsimp [X3]; rw [mul_assoc _ rtE_ω0 D_ω, mul_assoc _ rtE_ω0 D_ω]
    exact mul_le_mul_of_nonneg_right hν_1124_12 (mul_nonneg hrtE_ω0 hD_ω)
  have hm23_u : ν ^ (-(2 / 3 : ℝ)) * u_sup * D_ω ≤ X4 := by
    dsimp [X4]; rw [mul_assoc _ u_sup D_ω, mul_assoc _ u_sup D_ω]
    exact mul_le_mul_of_nonneg_right hν_23_34 (mul_nonneg hu_sup hD_ω)
  have h1' : h1 ≤ 3 * C1 * (X1 + X2) := by
    have hsub : ν ^ (-(1 / 2 : ℝ)) * rtE_ω * rtD_ω * rtD_ω0 +
        (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω +
        ν ^ (1 / 8 : ℝ) * ν ^ (-(2 / 3 : ℝ)) * rtE_ω * D_ω ≤ 3 * (X1 + X2) := by
      have hsq1 : (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) *
          rtE_ω * rtD_ω * rtD_ω = 2 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * D_ω) := by
        rw [h14_14]; calc _ = 2 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * (rtD_ω * rtD_ω)) := by ring
          _ = _ := by rw [hsq_Dω]
      rw [hsq1]; linarith [hm12, hm1324, hX1]
    exact hh1.trans ((mul_le_mul_of_nonneg_left hsub hC1).trans_eq (by ring))
  have h2' : h2 ≤ 3 * C2 * (X2 + X3) := by
    have hsub : ν ^ (-(1 / 8 : ℝ)) * ν ^ (-(1 / 3 : ℝ)) * rtE_ω0 * D_ω +
        ν ^ (-(1 / 2 : ℝ)) * rtE_ω0 * rtD_ω * rtD_ω +
        (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω +
        ν ^ (1 / 8 : ℝ) * ν ^ (-(2 / 3 : ℝ)) * rtE_ω * D_ω ≤ 3 * (X2 + X3) := by
      have hsq2a : ν ^ (-(1 / 2 : ℝ)) * rtE_ω0 * rtD_ω * rtD_ω = X3 := by
        dsimp [X3]; rw [mul_assoc, mul_assoc, hsq_Dω]; ring
      have hsq2b : (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) *
          rtE_ω * rtD_ω * rtD_ω = 2 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * D_ω) := by
        rw [h14_14]; calc _ = 2 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * (rtD_ω * rtD_ω)) := by ring
          _ = _ := by rw [hsq_Dω]
      rw [hsq2a, hsq2b]; linarith [hm1124, hm12, hm1324, hX3]
    exact hh2.trans ((mul_le_mul_of_nonneg_left hsub hC2).trans_eq (by ring))
  have h3' : 5 * h3 ≤ 20 * C3 * (X1 + X2 + X4) := by
    have hsub : ν ^ (-(2 / 3 : ℝ)) * u_sup * D_ω +
        ν ^ (1 / 4 : ℝ) * ν ^ (-(3 / 4 : ℝ)) * rtE_ω * rtD_ω * rtD_ω0 +
        (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) +
          ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω +
        ν ^ (1 / 4 : ℝ) * ν ^ (-(3 / 4 : ℝ)) * rtE_ω * D_ω ≤ 4 * (X1 + X2 + X4) := by
      have hsq3 : (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) +
          ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω =
          2 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * D_ω) + X2 := by
        rw [h14_12, h14_14]
        calc _ = 2 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * (rtD_ω * rtD_ω)) +
              ν ^ (-(3 / 4 : ℝ)) * rtE_ω * (rtD_ω * rtD_ω) := by ring
          _ = _ := by rw [hsq_Dω]
      have hx1 : ν ^ (1 / 4 : ℝ) * ν ^ (-(3 / 4 : ℝ)) * rtE_ω * rtD_ω * rtD_ω0 = X1 := by
        rw [h14_34]
      have hx2 : ν ^ (1 / 4 : ℝ) * ν ^ (-(3 / 4 : ℝ)) * rtE_ω * D_ω =
          ν ^ (-(1 / 2 : ℝ)) * rtE_ω * D_ω := by rw [h14_34]
      rw [hsq3, hx1, hx2]; linarith [hm23_u, hm12, hX1, hX2, hX4]
    have h3a := hh3.trans (mul_le_mul_of_nonneg_left hsub hC3)
    exact (mul_le_mul_of_nonneg_left h3a (by norm_num : (0 : ℝ) ≤ 5)).trans_eq (by ring)
  have h4' : (5 / 2 : ℝ) * h4 ≤ (15 / 2 : ℝ) * C4 * (X2 + X3 + X4) := by
    have hsub : ν ^ (-(2 / 3 : ℝ)) * u_sup * D_ω +
        ν ^ (-(1 / 2 : ℝ)) * rtE_ω0 * rtD_ω * rtD_ω +
        (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) +
          ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω ≤
        3 * (X2 + X3 + X4) := by
      have hsq4a : ν ^ (-(1 / 2 : ℝ)) * rtE_ω0 * rtD_ω * rtD_ω = X3 := by
        dsimp [X3]; rw [mul_assoc, mul_assoc, hsq_Dω]; ring
      have hsq4b : (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 2 : ℝ)) +
          ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω =
          2 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * D_ω) + X2 := by
        rw [h14_12, h14_14]
        calc _ = 2 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * (rtD_ω * rtD_ω)) +
              ν ^ (-(3 / 4 : ℝ)) * rtE_ω * (rtD_ω * rtD_ω) := by ring
          _ = _ := by rw [hsq_Dω]
      rw [hsq4a, hsq4b]; linarith [hm23_u, hm12, hX2, hX3, hX4]
    have h4a := hh4.trans (mul_le_mul_of_nonneg_left hsub hC4)
    exact (mul_le_mul_of_nonneg_left h4a (by norm_num : (0 : ℝ) ≤ 5 / 2)).trans_eq (by ring)
  have h5' : 100 * h5 ≤ 300 * C5 * (X2 + X3) := by
    have hsub : ν ^ (-(1 / 2 : ℝ)) * rtE_ω0 * rtD_ω * rtD_ω +
        (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) * rtE_ω * rtD_ω * rtD_ω +
        ν ^ (1 / 4 : ℝ) * ν⁻¹ * rtE_ω * D_ω ≤ 3 * (X2 + X3) := by
      have hsq5a : ν ^ (-(1 / 2 : ℝ)) * rtE_ω0 * rtD_ω * rtD_ω = X3 := by
        dsimp [X3]; rw [mul_assoc, mul_assoc, hsq_Dω]; ring
      have hsq5b : (ν ^ (-(1 / 2 : ℝ)) + ν ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 4 : ℝ))) *
          rtE_ω * rtD_ω * rtD_ω = 2 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * D_ω) := by
        rw [h14_14]; calc _ = 2 * (ν ^ (-(1 / 2 : ℝ)) * rtE_ω * (rtD_ω * rtD_ω)) := by ring
          _ = _ := by rw [hsq_Dω]
      have hx5 : ν ^ (1 / 4 : ℝ) * ν⁻¹ * rtE_ω * D_ω = X2 := by rw [h14_m1]
      rw [hsq5a, hsq5b, hx5]; linarith [hm12, hX2, hX3]
    have h5a := hh5.trans (mul_le_mul_of_nonneg_left hsub hC5)
    exact (mul_le_mul_of_nonneg_left h5a (by norm_num : (0 : ℝ) ≤ 100)).trans_eq (by ring)
  have hhb' : hb ≤ (1 / 8 : ℝ) * D_ω + C0 * X5 := hhb.trans_eq (by dsimp [X5]; ring)
  have h12' : h12 ≤ C12 * (X2 + X4) := hh12.trans (le_of_eq (by dsimp [X2, X4]; ring))
  have hsum_all : rhs ≤ (1 / 8 : ℝ) * D_ω +
      (C0 + 3 * C1 + 3 * C2 + 20 * C3 + (15 / 2 : ℝ) * C4 + 300 * C5 + C12) *
        (X1 + X2 + X3 + X4 + X5) := by
    have hp0 : 0 ≤ C0 * (X1 + X2 + X3 + X4) := by positivity
    have hp1 : 0 ≤ 3 * C1 * (X3 + X4 + X5) := by positivity
    have hp2 : 0 ≤ 3 * C2 * (X1 + X4 + X5) := by positivity
    have hp3 : 0 ≤ 20 * C3 * (X3 + X5) := by positivity
    have hp4 : 0 ≤ (15 / 2 : ℝ) * C4 * (X1 + X5) := by positivity
    have hp5 : 0 ≤ 300 * C5 * (X1 + X4 + X5) := by positivity
    have hp12 : 0 ≤ C12 * (X1 + X3 + X5) := by positivity
    have hs : C0 * X5 + 3 * C1 * (X1 + X2) + 3 * C2 * (X2 + X3) +
        20 * C3 * (X1 + X2 + X4) + (15 / 2 : ℝ) * C4 * (X2 + X3 + X4) +
        300 * C5 * (X2 + X3) + C12 * (X2 + X4) ≤
        (C0 + 3 * C1 + 3 * C2 + 20 * C3 + (15 / 2 : ℝ) * C4 + 300 * C5 + C12) *
          (X1 + X2 + X3 + X4 + X5) := by
      have hdiff : (C0 + 3 * C1 + 3 * C2 + 20 * C3 + (15 / 2 : ℝ) * C4 + 300 * C5 + C12) *
          (X1 + X2 + X3 + X4 + X5) -
          (C0 * X5 + 3 * C1 * (X1 + X2) + 3 * C2 * (X2 + X3) +
            20 * C3 * (X1 + X2 + X4) + (15 / 2 : ℝ) * C4 * (X2 + X3 + X4) +
            300 * C5 * (X2 + X3) + C12 * (X2 + X4)) =
          C0 * (X1 + X2 + X3 + X4) + 3 * C1 * (X3 + X4 + X5) + 3 * C2 * (X1 + X4 + X5) +
            20 * C3 * (X3 + X5) + (15 / 2 : ℝ) * C4 * (X1 + X5) +
            300 * C5 * (X1 + X4 + X5) + C12 * (X1 + X3 + X5) := by ring
      linarith
    linarith [hrhs, hhb', h1', h2', h3', h4', h5', h12', hs]
  have hmain : S_ω + (1 / 4 : ℝ) * D_ω ≤
      (C0 + 3 * C1 + 3 * C2 + 20 * C3 + (15 / 2 : ℝ) * C4 + 300 * C5 + C12) *
        (X1 + X2 + X3 + X4 + X5) := by linarith
  exact hmain

/-- Full nonzero-mode vorticity energy estimate `\eqref{2.16}` (Propositions 2.2 and 2.4).
Applies uniformly across `D ∈ {ℝ, [0, ∞), [-1, 1]}`. -/
theorem nonzeroOmegaEnergy_2_16 {D : VerticalDomain} {ν μ m δ₀ : ℝ}
    {u : ℝ → Torus2Pi → ℝ → ℝ × ℝ} {ω φ θ : ℝ → Torus2Pi → ℝ → ℝ}
    (hsol : IsPoiseuilleNSBSolution D ν μ m u ω φ θ)
    (hν : 0 < ν) (hμ : 0 < μ) (hν1 : ν ≤ 1) (hμ1 : μ ≤ 1)
    (hm : 1 / 2 < m) (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ (2 : ℝ) ^ (-16 : ℤ))
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ S_ω,
      HasDerivWithinAt
          (fun s ↦ nonzeroOmegaEnergy D ν μ m δ₀ s (xMode (ω s)) (xMode (φ s)))
          S_ω (Ici 0) t ∧
        S_ω + (1 / 4 : ℝ) *
            nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) ≤
          omegaConvectiveConst m *
            (ν ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt (nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                Real.sqrt (zeroOmegaDissipation D ν (zeroModeReal (ω t))) +
              ν ^ (-(3 / 4 : ℝ)) *
                Real.sqrt (nonzeroOmegaEnergy D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t))) *
                nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) +
              ν ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (zeroOmegaEnergy D ν (zeroModeReal (ω t))) *
                nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) +
              ν ^ (-(3 / 4 : ℝ)) *
                ySupNorm D (zeroModeReal fun x y ↦ (u t x y).1) *
                nonzeroOmegaDissipation D ν μ m δ₀ t (xMode (ω t)) (xMode (φ t)) +
              (ν ^ (-(1 / 2 : ℝ)) * μ ^ (-(5 / 6 : ℝ)) + ν⁻¹ * μ ^ (-(1 / 2 : ℝ))) *
                nonzeroThetaDissipation D ν μ m δ₀ t (xMode (θ t))) := by
  let u₀₁ : ℝ → ℝ := zeroModeReal (fun x y ↦ (u t x y).1)
  let ω₀ : ℝ → ℝ := zeroModeReal (ω t)
  let ωk : ℤ → ℝ → ℂ := xMode (ω t)
  let φk : ℤ → ℝ → ℂ := xMode (φ t)
  let θk : ℤ → ℝ → ℂ := xMode (θ t)
  let E_ω : ℝ := nonzeroOmegaEnergy D ν μ m δ₀ t ωk φk
  let D_ω : ℝ := nonzeroOmegaDissipation D ν μ m δ₀ t ωk φk
  let E_ω0 : ℝ := zeroOmegaEnergy D ν ω₀
  let D_ω0 : ℝ := zeroOmegaDissipation D ν ω₀
  let D_θ : ℝ := nonzeroThetaDissipation D ν μ m δ₀ t θk
  have hreg_ω : ∀ k ≠ 0, ModeProfileRegular D (ωk k) := fun k hk ↦
    (hsol.isSingleModeEvolution hk).reg_ω t ht
  have hreg_φ : ∀ k ≠ 0, ModeProfileRegular D (φk k) := fun k hk ↦
    (hsol.isSingleModeEvolution hk).reg_φ t ht
  have hreg_θ : ∀ k ≠ 0, ModeProfileRegular D (θk k) := fun k hk ↦
    (hsol.isSingleModeEvolution hk).reg_θ t ht
  have hlap : ∀ k ≠ 0, ∀ y ∈ D.domainSet, modeLap k (φk k) y = ωk k y := fun k hk y hy ↦
    (hsol.isSingleModeEvolution hk).poisson_eq t ht y hy
  have hdy_φ0 : ∀ y ∈ D.domainSet, dyFun (φk 0) y = (-u₀₁ y : ℂ) := fun y hy ↦
    hsol.dy_xMode_zero_φ ht hy
  have hφ0_dy_diff : Differentiable ℝ (dyFun (φk 0)) :=
    hsol.smooth_φ.differentiable_dyFun_xMode ht 0
  have hu₀₁_diff : Differentiable ℝ u₀₁ := hsol.diff_u01 ht
  have hreg_ω0 : ZeroModeRegular D ω₀ := hsol.reg_ω0 hν.ne' ht
  have hu₀₁_top : MemLp (fun y : ℝ ↦ (u₀₁ y : ℂ)) ⊤ D.measure :=
    memLp_top_of_eq_neg hu₀₁_diff (hsol.memLp_u01 t ht) hreg_ω0.memLp_g
      fun _ hy ↦ hsol.dy_u01_eq_neg_ω0 ht hy
  have hdy_u₀₁ : ∀ y ∈ D.domainSet, dyFun u₀₁ y = -ω₀ y :=
    fun _ hy ↦ hsol.dy_u01_eq_neg_ω0 ht hy
  have hω0_top : MemLp (fun y : ℝ ↦ (ω₀ y : ℂ)) ⊤ D.measure := memLp_top_of_zeroReg hreg_ω0
  have hωk0 : ωk 0 = fun y ↦ (ω₀ y : ℂ) := funext fun _ ↦ xMode_zero_eq_zeroModeReal _ _
  have hadv : ∀ k ≠ 0, ∀ ψ : ℝ → ℂ, MemLp ψ 2 D.measure →
      Summable (fun l : ℤ ↦ |yInnerRe D ψ (modeAdvectTerm φk ωk k l)|) ∧
      yInnerRe D ψ (modeAdvect φk ωk k) = ∑' l : ℤ, yInnerRe D ψ (modeAdvectTerm φk ωk k l) :=
    fun k hk ψ hψ ↦ hsol.yInnerRe_modeAdvect_ω t ht k hk ψ hψ
  have hadv_dy := hsol.yInnerRe_dy_modeAdvect_ω t ht
  have hsum_Dω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaDissipation D ν k.1 (ωk k.1) (φk k.1) :=
    hsol.summable_modeOmegaDissipation t ht
  have hsum_Dθ : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D μ k.1 (θk k.1) :=
    hsol.summable_modeThetaDissipation t ht
  have hsum_Eω : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaEnergy D ν k.1 (ωk k.1) (φk k.1) :=
    summable_modeOmegaEnergy_of_modeDissipation hν hμ hreg_ω hsum_Dω
  have hκν : kappaMin ν μ ≤ ν := by rw [kappaMin_apply]; exact min_le_left _ _
  have hEf_bounds := omega_advect_hEf_bounds (μ := μ) (δ₀ := δ₀) (t := t) hν hreg_ω hsum_Eω
  obtain ⟨hsum_Dω_th, hDω_th_le⟩ := nonzeroThetaDissipation_swap_le_nonzeroOmegaDissipation
    (μ := μ) (m := m) (δ₀ := δ₀) (t := t) hν.le hsum_Dω
  have hDf_le : Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t) *
      ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * modeThetaDissipation D ν k.1 (ωk k.1) ≤
      D_ω := by
    simpa [nonzeroThetaDissipation_def, kappaMin_apply, min_comm] using hDω_th_le
  have hDω0_dy : yNorm D (dyFun ω₀) ≤ ν ^ (-(1 / 2 : ℝ)) * Real.sqrt D_ω0 := by
    simpa [D_ω0, zeroThetaDissipation_def, zeroOmegaDissipation_def] using
      zeroDissipation_dy_le hν ω₀
  have hEω0_dy : yNorm D (dyFun ω₀) ≤ Real.sqrt 2 * ν ^ (-(1 / 4 : ℝ)) * Real.sqrt E_ω0 := by
    simpa [E_ω0, zeroThetaEnergy_def, zeroOmegaEnergy_def] using zeroEnergy_dy_le hν ω₀
  have hEω0_ydy : yNorm D (fun y ↦ y * dyFun ω₀ y) ≤ 2 * Real.sqrt E_ω0 := by
    simpa [E_ω0, zeroThetaEnergy_def, zeroOmegaEnergy_def] using zeroEnergy_ydy_le hν.le ω₀
  have hω0_sup : ySupNorm D ω₀ ≤ Real.sqrt 2 * ν ^ (-(1 / 8 : ℝ)) * Real.sqrt E_ω0 :=
    zeroOmegaDissipation_sup_le hν hreg_ω0
  have hb := omegaBuoyancy_bound (δ₀ := δ₀) (t := t) hν hμ hμ1 hreg_ω hreg_φ hreg_θ
    hsum_Dω hsum_Dθ
  have h1 := advect_term1_bound (E_ω := E_ω) (D_ω := D_ω) (E_f := E_ω) (D_f := D_ω) (D_f0 := D_ω0)
    hν hμ hm hδ₀ ht hν hκν hreg_ω hreg_φ hreg_ω hlap hdy_φ0 hωk0 hreg_ω0 hadv
    hsum_Dω le_rfl le_rfl hEf_bounds hsum_Dω_th hDf_le hDω0_dy
  have h2 := advect_term2_bound (E_ω := E_ω) (D_ω := D_ω) (E_f := E_ω) (D_f := D_ω)
    (E_ω0 := E_ω0) (E_f0 := E_ω0)
    hν hμ hm hδ₀ ht hν hκν hreg_ω hreg_φ hreg_ω hlap hdy_φ0 hφ0_dy_diff hu₀₁_diff hu₀₁_top
    hdy_u₀₁ hω0_top hωk0 hreg_ω0 hadv_dy hsum_Dω le_rfl le_rfl hEf_bounds hsum_Dω_th hDf_le
    hω0_sup hEω0_dy
  have h3 := advect_term3_bound (E_ω := E_ω) (D_ω := D_ω) (E_f := E_ω) (D_f := D_ω) (D_f0 := D_ω0)
    hν hμ hm hδ₀ ht hν hκν hreg_ω hreg_φ hreg_ω hlap hdy_φ0 hu₀₁_top hωk0 hreg_ω0 hadv
    hsum_Dω le_rfl le_rfl hEf_bounds hsum_Dω_th hDf_le hDω0_dy
  have h4 := advect_term4_bound (E_ω := E_ω) (D_ω := D_ω) (E_f := E_ω) (D_f := D_ω) (E_f0 := E_ω0)
    hν hμ hm hδ₀ ht hν hκν hreg_ω hreg_φ hreg_ω hlap hdy_φ0 hu₀₁_top hωk0 hreg_ω0 hadv
    hsum_Dω le_rfl le_rfl hEf_bounds.1 hsum_Dω_th hDf_le hEω0_dy
  have h5 := advect_term5_bound (E_ω := E_ω) (D_ω := D_ω) (E_f := E_ω) (D_f := D_ω) (E_f0 := E_ω0)
    hν hμ hm hδ₀ ht hν hκν hreg_ω hreg_φ hreg_ω hlap hdy_φ0 hωk0 hreg_ω0 hadv
    hsum_Dω le_rfl le_rfl hEf_bounds hsum_Dω_th hDf_le hEω0_ydy
  have h12 := omegaStreamAdvect_bound hν hμ hν1 hm hδ₀ ht hreg_ω hreg_φ hlap hdy_φ0 hu₀₁_top
    hωk0 hadv hsum_Dω
  have hsum_1 := summable_of_abs_rpow_mul h1.1
  have hsum_2 := summable_of_abs_rpow_mul h2.1
  have hsum_3 := summable_of_abs_rpow_mul h3.1
  have hsum_4 := summable_of_abs_rpow_mul h4.1
  have hsum_5 := summable_of_abs_rpow_mul h5.1
  have hsum_12 := summable_of_abs_rpow_mul h12.1
  have hsum_conv : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) * modeOmegaConvectiveTerm D ν k.1 (ωk k.1) (φk k.1)
        (modeAdvect φk ωk k.1) := by
    have hsum_lc := (((((hsum_1.add hsum_2).add (hsum_3.mul_left 5)).add
      (hsum_4.mul_left (5 / 2 : ℝ))).add (hsum_5.mul_left 100)).add hsum_12)
    refine hsum_lc.congr fun k ↦ ?_
    rw [modeOmegaConvectiveTerm_eq]
    ring
  have hsum_rhs : Summable fun k : {k : ℤ // k ≠ 0} ↦
      |(k.1 : ℝ)| ^ (2 * m) *
        (modeOmegaBuoyancyTerm D ν k.1 (ωk k.1) (φk k.1) (θk k.1) +
          modeOmegaConvectiveTerm D ν k.1 (ωk k.1) (φk k.1) (modeAdvect φk ωk k.1)) := by
    refine (hb.1.add hsum_conv).congr fun k ↦ ?_
    ring
  obtain ⟨S_ω, hderiv, hbal⟩ := nonzeroOmegaEnergy_linear_balance hsol hν hμ hδ_le ht hsum_rhs
  refine ⟨S_ω, hderiv, ?_⟩
  let ew := Real.exp (2 * δ₀ * (kappaMin ν μ) ^ (1 / 2 : ℝ) * t)
  have htsum_eq : ew * ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
        (modeOmegaBuoyancyTerm D ν k.1 (ωk k.1) (φk k.1) (θk k.1) +
          modeOmegaConvectiveTerm D ν k.1 (ωk k.1) (φk k.1) (modeAdvect φk ωk k.1)) =
      ew * (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeOmegaBuoyancyTerm D ν k.1 (ωk k.1) (φk k.1) (θk k.1)) +
        ew * (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeAdvectInnerTerm1 D (ωk k.1) (modeAdvect φk ωk k.1)) +
        ew * (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeAdvectInnerTerm2 D ν k.1 (ωk k.1) (modeAdvect φk ωk k.1)) +
        5 * (ew * (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeAdvectInnerTerm3 D k.1 (ωk k.1) (modeAdvect φk ωk k.1))) +
        (5 / 2 : ℝ) * (ew * (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeAdvectInnerTerm4 D k.1 (ωk k.1) (modeAdvect φk ωk k.1))) +
        100 * (ew * (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeAdvectInnerTerm5 D ν k.1 (ωk k.1) (modeAdvect φk ωk k.1))) +
        ew * (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeOmegaStreamAdvectTerm D ν k.1 (φk k.1) (modeAdvect φk ωk k.1)) := by
    have heq_fn : (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) *
        (modeOmegaBuoyancyTerm D ν k.1 (ωk k.1) (φk k.1) (θk k.1) +
          modeOmegaConvectiveTerm D ν k.1 (ωk k.1) (φk k.1) (modeAdvect φk ωk k.1))) =
        fun k : {k : ℤ // k ≠ 0} ↦
          |(k.1 : ℝ)| ^ (2 * m) * modeOmegaBuoyancyTerm D ν k.1 (ωk k.1) (φk k.1) (θk k.1) +
          |(k.1 : ℝ)| ^ (2 * m) * modeAdvectInnerTerm1 D (ωk k.1) (modeAdvect φk ωk k.1) +
          |(k.1 : ℝ)| ^ (2 * m) * modeAdvectInnerTerm2 D ν k.1 (ωk k.1) (modeAdvect φk ωk k.1) +
          5 * (|(k.1 : ℝ)| ^ (2 * m) *
            modeAdvectInnerTerm3 D k.1 (ωk k.1) (modeAdvect φk ωk k.1)) +
          (5 / 2 : ℝ) * (|(k.1 : ℝ)| ^ (2 * m) *
            modeAdvectInnerTerm4 D k.1 (ωk k.1) (modeAdvect φk ωk k.1)) +
          100 * (|(k.1 : ℝ)| ^ (2 * m) *
            modeAdvectInnerTerm5 D ν k.1 (ωk k.1) (modeAdvect φk ωk k.1)) +
          |(k.1 : ℝ)| ^ (2 * m) *
            modeOmegaStreamAdvectTerm D ν k.1 (φk k.1) (modeAdvect φk ωk k.1) := funext fun k ↦ by
      rw [modeOmegaConvectiveTerm_eq]; ring
    have hsplit : (∑' k : {k : ℤ // k ≠ 0}, (|(k.1 : ℝ)| ^ (2 * m) *
          modeOmegaBuoyancyTerm D ν k.1 (ωk k.1) (φk k.1) (θk k.1) +
          |(k.1 : ℝ)| ^ (2 * m) * modeAdvectInnerTerm1 D (ωk k.1) (modeAdvect φk ωk k.1) +
          |(k.1 : ℝ)| ^ (2 * m) * modeAdvectInnerTerm2 D ν k.1 (ωk k.1) (modeAdvect φk ωk k.1) +
          5 * (|(k.1 : ℝ)| ^ (2 * m) *
            modeAdvectInnerTerm3 D k.1 (ωk k.1) (modeAdvect φk ωk k.1)) +
          (5 / 2 : ℝ) * (|(k.1 : ℝ)| ^ (2 * m) *
            modeAdvectInnerTerm4 D k.1 (ωk k.1) (modeAdvect φk ωk k.1)) +
          100 * (|(k.1 : ℝ)| ^ (2 * m) *
            modeAdvectInnerTerm5 D ν k.1 (ωk k.1) (modeAdvect φk ωk k.1)) +
          |(k.1 : ℝ)| ^ (2 * m) *
            modeOmegaStreamAdvectTerm D ν k.1 (φk k.1) (modeAdvect φk ωk k.1))) =
        (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeOmegaBuoyancyTerm D ν k.1 (ωk k.1) (φk k.1) (θk k.1)) +
        (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeAdvectInnerTerm1 D (ωk k.1) (modeAdvect φk ωk k.1)) +
        (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeAdvectInnerTerm2 D ν k.1 (ωk k.1) (modeAdvect φk ωk k.1)) +
        5 * (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeAdvectInnerTerm3 D k.1 (ωk k.1) (modeAdvect φk ωk k.1)) +
        (5 / 2 : ℝ) * (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeAdvectInnerTerm4 D k.1 (ωk k.1) (modeAdvect φk ωk k.1)) +
        100 * (∑' k : {k : ℤ // k ≠ 0},
          |(k.1 : ℝ)| ^ (2 * m) * modeAdvectInnerTerm5 D ν k.1 (ωk k.1) (modeAdvect φk ωk k.1)) +
        (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) *
          modeOmegaStreamAdvectTerm D ν k.1 (φk k.1) (modeAdvect φk ωk k.1)) := by
      have hA := (hb.1.add hsum_1).add hsum_2
      have hB := hA.add (hsum_3.mul_left 5)
      have hC := hB.add (hsum_4.mul_left (5 / 2 : ℝ))
      have hD := hC.add (hsum_5.mul_left 100)
      rw [hD.tsum_add hsum_12, hC.tsum_add (hsum_5.mul_left 100),
        hB.tsum_add (hsum_4.mul_left (5 / 2 : ℝ)), hA.tsum_add (hsum_3.mul_left 5),
        (hb.1.add hsum_1).tsum_add hsum_2, hb.1.tsum_add hsum_1,
        hsum_3.tsum_mul_left, hsum_4.tsum_mul_left, hsum_5.tsum_mul_left]
    rw [heq_fn, hsplit]
    ring
  exact omegaConvective_combine_abstract hν hμ.le hν1
    (nonzeroOmegaDissipation_nonneg hν.le ωk φk)
    (nonzeroThetaDissipation_nonneg hμ.le θk)
    (ySupNorm_nonneg D u₀₁)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.mul_self_sqrt (nonzeroOmegaDissipation_nonneg hν.le ωk φk))
    omegaBuoyancyConst_pos.le (advTerm1Const_pos m).le (advTerm2Const_pos m).le
    (advTerm3Const_pos m).le (advTerm4Const_pos m).le (advTerm5Const_pos m).le
    (omegaStreamAdvectConst_pos m).le
    hbal htsum_eq.le
    hb.2
    (exp_tsum_mono_of_abs h1.1 h1.2)
    (exp_tsum_mono_of_abs h2.1 h2.2)
    (exp_tsum_mono_of_abs h3.1 h3.2)
    (exp_tsum_mono_of_abs h4.1 h4.2)
    (exp_tsum_mono_of_abs h5.1 h5.2)
    (exp_tsum_mono_of_abs h12.1 h12.2)

end Papers.arxiv_2610_07598
