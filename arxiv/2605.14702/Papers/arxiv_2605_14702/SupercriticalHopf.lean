module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.BenchmarkCerts
public import Papers.arxiv_2605_14702.BenchmarkShooting
public import Papers.arxiv_2605_14702.CubicClosure
public import Papers.arxiv_2605_14702.Eigenbranch

import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Benchmark Supercritical Hopf Certification and Joint Non-Vacuity

This module certifies the supercritical Stuart-Landau signs ($\mathrm{Re}\,\alpha < 0$,
$\mathrm{Re}\,\beta > 0$), adjoint nondegeneracy ($\Psi_Y(1) \neq 0$, $\mathcal{N} \neq 0$), and
shooting conditions ($S_{1,0}(i\omega_c) \neq 0$, $\det S(3i\omega_c) \neq 0$) for the Brouwer
benchmark Hopf eigenpair at $\kappa = 20$, $\tilde{\gamma}_3 = 1/20$ (for both
$\tilde{\gamma}_1 = 1$ and $\tilde{\gamma}_1 = 1/2$) as well as a shear-stretch anisotropic
rescaling ($\tilde{k}_1 \neq \tilde{k}_2$), proving joint non-vacuity of
`supercritical_hopf_of_shooting` and instantiating the smooth Appendix C eigenbranch consistency
identity `exists_eigenbranch_deriv_eq_landauBeta` in both regimes under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.exists_benchmark_hopf_certified_iso`: certified benchmark isotropic
  Hopf eigenpair at $\kappa = 20$, $\tilde{\gamma}_3 = 1/20$, $\tilde{\gamma}_1 \in \{1, 1/2\}$ with
  $\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta > 0$, $S_{1,0}(i\omega_c) \neq 0$, and
  $\det S(3i\omega_c) \neq 0$.
* `Papers.arxiv_2605_14702.exists_benchmark_hopf_certified_aniso`: certified shear-stretch
  anisotropic ($\tilde{k}_1 \neq \tilde{k}_2$) Hopf eigenpair at $c = 2$.
* `Papers.arxiv_2605_14702.supercritical_hopf_benchmark_iso`: end-to-end joint non-vacuity of
  `supercritical_hopf_of_shooting` including convergent Bernoulli trajectories and threshold
  square-root tip scaling.
* `Papers.arxiv_2605_14702.supercritical_hopf_benchmark_aniso`: end-to-end joint non-vacuity of
  `supercritical_hopf_of_shooting` in the shear-stretch anisotropic regime ($\tilde{k}_1 \neq
  \tilde{k}_2$).
* `Papers.arxiv_2605_14702.benchmark_eigenbranch_iso`: unconditional Appendix C eigenbranch
  existence and derivative identity
  $\beta = \mathrm{d}\lambda / \mathrm{d}\tilde{\mathcal{F}}|_{\tilde{\mathcal{F}}_c}$ in the
  certified isotropic benchmark regime ($\kappa = 20$, $\tilde{\gamma}_3 = 1/20$,
  $\tilde{\gamma}_1 \in \{1, 1/2\}$).
* `Papers.arxiv_2605_14702.benchmark_eigenbranch_aniso`: unconditional Appendix C eigenbranch
  existence and derivative identity in the certified shear-stretch anisotropic benchmark regime
  ($c = 2$, $\tilde{k}_1 \neq \tilde{k}_2$, $\tilde{\gamma}_1 = 1$).

## Source correspondence

* Sections III–VI (`eq:alphabetaformulas`, `eq:stuart_landau`,
  `eq:saturated_amplitude`–`eq:tipfrequency`), Appendix B.3–B.4 (`sec:weaklynonlinear`), and
  Appendix C (`sec:consistency`) of `manuscript.tex` (`v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Certified Isotropic and Anisotropic Benchmark Hopf Regimes -/

/-- Certified existence of the Brouwer benchmark critical Hopf eigenpair at $\kappa = 20$,
$\tilde{\gamma}_3 = 1/20$, $\tilde{\gamma}_1 \in \{1, 1/2\}$, together with adjoint
nondegeneracy ($\Psi_Y(1) \neq 0$, $\mathcal{N} \neq 0$), origin derivative nondegeneracy,
shooting invertibility ($S_{1,0}(i\omega_c) \neq 0$, $\det S(3i\omega_c) \neq 0$), and
supercritical Landau signs ($\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta > 0$) under standard
Lean axioms. -/
theorem exists_benchmark_hopf_certified_iso :
    ∃ Fc ωc : ℝ,
      let nu := 1 - Fc / 20
      let r1 := hopfRootR1 Fc ωc
      let r2 := hopfRootR2 Fc ωc
      let Yraw := primalYRaw 20 (1 / 20) nu Fc ωc r1 r2
      let Θraw := primalThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
      let Y : ℝ → ℂ := fun u ↦ Yraw u / Yraw 1
      let Θ : ℝ → ℂ := fun u ↦ Θraw u / Yraw 1
      let ΨY := adjointPsiYRaw 20 (1 / 20) nu Fc ωc r1 r2
      let ΨΘ := adjointPsiThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
      0 < Fc ∧ Fc < 20 ∧ 0 < ωc ∧
      |Fc - hopfFcCenter| < hopfBallRho ∧ |ωc - hopfWcCenter| < hopfBallRho ∧
      ContDiff ℝ (⊤ : ℕ∞) Y ∧ ContDiff ℝ (⊤ : ℕ∞) Θ ∧
      ContDiff ℝ (⊤ : ℕ∞) ΨY ∧ ContDiff ℝ (⊤ : ℕ∞) ΨΘ ∧
      (∀ gt1 : ℝ, IsGlobalPrimalEigenmode 20 20 gt1 (1 / 20) nu Fc ωc Y Θ) ∧
      (∀ gt1 : ℝ, IsAdjointEigenmode 20 20 gt1 (1 / 20) nu Fc ωc ΨY ΨΘ) ∧
      Y 1 = 1 ∧ Θ 1 ≠ 0 ∧ ΨY 1 ≠ 0 ∧
      adjointNorm 1 (1 / 20) ΨY ΨΘ Y Θ ≠ 0 ∧
      ((star (deriv Θ 0)) ^ 2 * deriv Y 0).im ≠ 0 ∧
      shootingMatrix 20 (1 / 20) nu Fc (Complex.I * (ωc : ℂ)) 1 0 ≠ 0 ∧
      (shootingMatrix 20 (1 / 20) nu Fc (3 * Complex.I * (ωc : ℂ))).det ≠ 0 ∧
      (∀ gt1 : ℝ, gt1 = 1 ∨ gt1 = 1 / 2 →
        let X0 := quadModeX0 20 20 gt1 ωc nu Y Θ
        let X2 := quadModeX2 20 20 gt1 ωc nu Y Θ
        let P0 := quadStressP0 20 nu Y Θ X0
        let P2 := quadStressP2 20 nu Y Θ X2
        (landauAlpha 20 20 gt1 (1 / 20) ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2).re < 0 ∧
          0 < (landauBeta 20 20 (1 / 20) ωc nu Fc ΨY ΨΘ Y Θ).re) := by
  obtain ⟨Fc, ωc, hFc_pos, hFc_lt, hωc_pos, hFcB, hωcB, _, _, _, _, _, _, hY_sm, hΘ_sm,
      hΨY_sm, hΨΘ_sm, hprim, hadj, hY1, hΘ1, hN_ne, hOrigin, _⟩ :=
    exists_benchmark_hopf_eigenpair
  refine ⟨Fc, ωc, ?_⟩
  intro nu r1 r2 Yraw Θraw Y Θ ΨY ΨΘ
  have hΨY1 : ΨY 1 ≠ 0 := benchmark_balls_psiY1_ne hFcB hωcB
  obtain ⟨hS10, hdet3⟩ := benchmark_shooting_certified hFcB hωcB
  refine ⟨hFc_pos, hFc_lt, hωc_pos, hFcB, hωcB, hY_sm, hΘ_sm, hΨY_sm, hΨΘ_sm, hprim, hadj,
    hY1, hΘ1, hΨY1, hN_ne, hOrigin, hS10, hdet3, fun gt1 hgt1 ↦
      benchmark_iso_landau_certified hFcB hωcB hgt1⟩

/-- Certified existence of a shear-stretch anisotropic ($\tilde{k}_1 \neq \tilde{k}_2$) critical
Hopf eigenpair obtained by rescaling the Brouwer benchmark at $c = 2$, together with shooting
invertibility and supercritical Landau signs at $\tilde{\gamma}_1 = 1$. -/
theorem exists_benchmark_hopf_certified_aniso :
    ∃ kt1 kt2 gt3 nu Fc ωc : ℝ, ∃ Y Θ ΨY ΨΘ : ℝ → ℂ,
      0 < kt1 ∧ 0 < kt2 ∧ kt1 ≠ kt2 ∧ 0 < gt3 ∧ 0 < Fc ∧ Fc < kt1 ∧ 0 < ωc ∧
      kt1 * (nu - 1) = -Fc ∧
      ContDiff ℝ (⊤ : ℕ∞) Y ∧ ContDiff ℝ (⊤ : ℕ∞) Θ ∧
      ContDiff ℝ (⊤ : ℕ∞) ΨY ∧ ContDiff ℝ (⊤ : ℕ∞) ΨΘ ∧
      IsGlobalPrimalEigenmode kt1 kt2 1 gt3 nu Fc ωc Y Θ ∧
      IsAdjointEigenmode kt1 kt2 1 gt3 nu Fc ωc ΨY ΨΘ ∧
      Y 1 = 1 ∧ Θ 1 ≠ 0 ∧ ΨY 1 ≠ 0 ∧
      adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0 ∧
      ((star (deriv Θ 0)) ^ 2 * deriv Y 0).im ≠ 0 ∧
      shootingMatrix kt2 gt3 nu Fc (Complex.I * (ωc : ℂ)) 1 0 ≠ 0 ∧
      (shootingMatrix kt2 gt3 nu Fc (3 * Complex.I * (ωc : ℂ))).det ≠ 0 ∧
      (let X0 := quadModeX0 kt1 kt2 1 ωc nu Y Θ
       let X2 := quadModeX2 kt1 kt2 1 ωc nu Y Θ
       let P0 := quadStressP0 kt1 nu Y Θ X0
       let P2 := quadStressP2 kt1 nu Y Θ X2
       (landauAlpha kt1 kt2 1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2).re < 0 ∧
         0 < (landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ).re) := by
  obtain ⟨Fc, ωc, hFc_pos, hFc_lt, hωc_pos, hFcB, hωcB, hY_sm, hΘ_sm, hΨY_sm, hΨΘ_sm, hprim,
      hadj, hY1, hΘ1, hΨY1, hN_ne, hOrigin, hS10, hdet3, _⟩ :=
    exists_benchmark_hopf_certified_iso
  set nu := 1 - Fc / 20
  set r1 := hopfRootR1 Fc ωc
  set r2 := hopfRootR2 Fc ωc
  set Yraw := primalYRaw 20 (1 / 20) nu Fc ωc r1 r2
  set Θraw := primalThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
  set Y : ℝ → ℂ := fun u ↦ Yraw u / Yraw 1
  set Θ : ℝ → ℂ := fun u ↦ Θraw u / Yraw 1
  set ΨY := adjointPsiYRaw 20 (1 / 20) nu Fc ωc r1 r2
  set ΨΘ := adjointPsiThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
  have hc_gt : 1 - Fc / 20 < (2 : ℝ) := by linarith
  obtain ⟨hkt1'_pos, hkt2'_pos, hkt_ne, hgt3'_pos, hFc'_pos, hFc'_lt, hωc'_pos, hnu'_eq, hmu',
      hY'_sm, hΘ'_sm, hΨY'_sm, hΨΘ'_sm, hprim', hadj', hY'1, hΘ'1, hOrigin', _, hN'_ne⟩ :=
    anisotropic_hopf_scaling (by norm_num) (by norm_num) hFc_pos hFc_lt hωc_pos hc_gt
      (by norm_num) hY_sm hΘ_sm hΨY_sm hΨΘ_sm hprim hadj hY1 hΘ1 hOrigin hN_ne
  set ωc' := (2 : ℝ) ^ 2 * ωc
  set kt2' := (2 : ℝ) ^ 2 * 20
  set gt3' := (1 / 20 : ℝ) / (2 : ℝ) ^ 2
  set nu' := nu / 2
  set Fc' := 2 * Fc
  set kt1' := Fc' / (1 - nu')
  set Y' := Y
  set Θ' := fun u ↦ ((2 : ℝ) : ℂ) * Θ u
  set ΨY' := ΨY
  set ΨΘ' := fun u ↦ ((2 : ℝ) : ℂ) * ΨΘ u
  have hFc'_rel : kt1' * (nu' - 1) = -Fc' := by
    have hkt1_ne : kt1' ≠ 0 := hkt1'_pos.ne'
    rw [hnu'_eq]; field_simp [hkt1_ne]; ring
  have hmu_iso : anisoMu 20 nu Fc = 20 := anisoMu_iso (by norm_num) rfl rfl
  obtain ⟨hS10'_eq, _⟩ := shootingMatrix_anisoScaling (κ := 20) (gt3 := 1 / 20) (nu := nu)
    (Fc := Fc) (ωc := ωc) (kt2' := kt2') (gt3' := gt3') (nu' := nu') (Fc' := Fc')
    (ωc' := ωc') (c := 2) (by norm_num) rfl rfl rfl hmu_iso hmu' Complex.I rfl
  obtain ⟨_, hdet3'_eq⟩ := shootingMatrix_anisoScaling (κ := 20) (gt3 := 1 / 20) (nu := nu)
    (Fc := Fc) (ωc := ωc) (kt2' := kt2') (gt3' := gt3') (nu' := nu') (Fc' := Fc')
    (ωc' := ωc') (c := 2) (by norm_num) rfl rfl rfl hmu_iso hmu' (3 * Complex.I) rfl
  have hS10' : shootingMatrix kt2' gt3' nu' Fc' (Complex.I * (ωc' : ℂ)) 1 0 ≠ 0 := by
    rw [hS10'_eq]
    exact mul_ne_zero (by norm_num) hS10
  have hdet3' : (shootingMatrix kt2' gt3' nu' Fc' (3 * Complex.I * (ωc' : ℂ))).det ≠ 0 := by
    rw [hdet3'_eq]
    exact hdet3
  obtain ⟨hα', hβ'⟩ := benchmark_aniso_landau_certified hFcB hωcB
  refine ⟨kt1', kt2', gt3', nu', Fc', ωc', Y', Θ', ΨY', ΨΘ', hkt1'_pos, hkt2'_pos, hkt_ne,
    hgt3'_pos, hFc'_pos, hFc'_lt, hωc'_pos, hFc'_rel, hY'_sm, hΘ'_sm, hΨY'_sm, hΨΘ'_sm,
    hprim' 1, hadj' 1, hY'1, hΘ'1, hΨY1, hN'_ne, hOrigin', hS10', hdet3', ⟨hα', hβ'⟩⟩

/-! ### Section 2: Joint Non-Vacuity of Supercritical Hopf and Eigenbranch Consistency -/

private theorem exists_nonzero_explicit_stuartLandau {α β : ℂ} {χ : ℝ}
    (hα : α.re < 0) (hβ : 0 < β.re) (hχ : 0 < χ) :
    ∃ A : ℝ → ℂ, SolvesStuartLandau α β χ A ∧ A 0 ≠ 0 := by
  have hSpos : 0 < saturatedAmplitude α β χ := saturatedAmplitude_pos hα hβ hχ
  let A0 : ℂ := ((saturatedAmplitude α β χ / 2 : ℝ) : ℂ)
  let A : ℝ → ℂ := explicitStuartLandauSol α β χ A0
  have hA0_ne : A 0 ≠ 0 := by
    dsimp only [A]
    rw [explicitStuartLandauSol_zero_time]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hA0_norm : ‖A0‖ ≤ saturatedAmplitude α β χ := by
    rw [Complex.norm_of_nonneg (by linarith)]
    linarith
  exact ⟨A, solvesStuartLandau_explicitStuartLandauSol_of_norm_le A0 hα hβ hχ hA0_norm, hA0_ne⟩

/-- End-to-end joint non-vacuity of `supercritical_hopf_of_shooting` in the certified isotropic
benchmark regime ($\kappa = 20$, $\tilde{\gamma}_3 = 1/20$, $\tilde{\gamma}_1 \in \{1, 1/2\}$)
for any positive detuning $\chi > 0$, constructed with an explicit nonzero Bernoulli Stuart-Landau
trajectory $A(T)$ under standard Lean axioms. -/
theorem supercritical_hopf_benchmark_iso {gt1 χ : ℝ} (hgt1 : gt1 = 1 ∨ gt1 = 1 / 2)
    (hχ : 0 < χ) :
    ∃ Fc ωc : ℝ, ∃ Y Θ ΨY ΨΘ A : ℝ → ℂ, ∃ x3 y3 θ3 : TwoScaleField,
      let nu := 1 - Fc / 20
      let X0 := quadModeX0 20 20 gt1 ωc nu Y Θ
      let X2 := quadModeX2 20 20 gt1 ωc nu Y Θ
      let P0 := quadStressP0 20 nu Y Θ X0
      let P2 := quadStressP2 20 nu Y Θ X2
      let α := landauAlpha 20 20 gt1 (1 / 20) ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2
      let β := landauBeta 20 20 (1 / 20) ωc nu Fc ΨY ΨΘ Y Θ
      let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      let x2 := quadDispX2 20 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
      0 < Fc ∧ Fc < 20 ∧ 0 < ωc ∧
      IsGlobalPrimalEigenmode 20 20 gt1 (1 / 20) nu Fc ωc Y Θ ∧
      IsAdjointEigenmode 20 20 gt1 (1 / 20) nu Fc ωc ΨY ΨΘ ∧
      Y 1 = 1 ∧ α.re < 0 ∧ 0 < β.re ∧
      SolvesStuartLandau α β χ A ∧ A 0 ≠ 0 ∧
      (∀ τ T, x1 0 τ T = 0 ∧ y1 0 τ T = 0 ∧ θ1 0 τ T = 0) ∧
      (∀ τ T, x2 0 τ T = 0 ∧ y2 0 τ T = 0 ∧ θ2 0 τ T = 0) ∧
      (∀ τ T, x3 0 τ T = 0 ∧ y3 0 τ T = 0 ∧ θ3 0 τ T = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
        jet1 (fun ε ↦ twoScaleBalance1 20 20 gt1 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet1 (fun ε ↦ twoScaleBalance2 20 20 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet1 (fun ε ↦ twoScaleBalance3 20 20 (1 / 20) ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
        jet2 (fun ε ↦ twoScaleBalance1 20 20 gt1 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet2 (fun ε ↦ twoScaleBalance2 20 20 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet2 (fun ε ↦ twoScaleBalance3 20 20 (1 / 20) ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
        jet3 (fun ε ↦ twoScaleBalance1 20 20 gt1 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleBalance2 20 20 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleBalance3 20 20 (1 / 20) ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) ∧
      (∀ τ T,
        jet3 (fun ε ↦ twoScaleFollowerResidual1 20 (Fc + ε ^ 2 * χ)
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleFollowerResidual2 20
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0) ∧
      Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds (saturatedAmplitude α β χ)) ∧
      (∀ (φ : ℝ) {F : ℝ}, Fc < F →
        let ρ : ℂ := (saturatedAmplitude α β 1 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
        SolvesStuartLandau α β 1 (periodicAnsatz ρ (slowFreqShift α β 1)) ∧
        (∀ t : ℝ, modulatedTransverseY (Real.sqrt (F - Fc)) ωc Y
          (periodicAnsatz ρ (slowFreqShift α β 1)) 1 t =
            predictedTipDisplacement α β Fc F ωc φ t) ∧
        (ωc + (F - Fc) * slowFreqShift α β 1 ≠ 0 →
          sSup (Set.range fun t : ℝ ↦ |predictedTipDisplacement α β Fc F ωc φ t|) =
            2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc) ∧
          0 < 2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc))) := by
  obtain ⟨Fc, ωc, hFc_pos, hFc_lt, hωc_pos, _, _, _, _, _, _, hprim, hadj,
      hY1, _, hΨY1, hN_ne, _, hS10, hdet3, hlandau⟩ := exists_benchmark_hopf_certified_iso
  set nu := 1 - Fc / 20
  set r1 := hopfRootR1 Fc ωc
  set r2 := hopfRootR2 Fc ωc
  set Yraw := primalYRaw 20 (1 / 20) nu Fc ωc r1 r2
  set Θraw := primalThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
  set Y : ℝ → ℂ := fun u ↦ Yraw u / Yraw 1
  set Θ : ℝ → ℂ := fun u ↦ Θraw u / Yraw 1
  set ΨY := adjointPsiYRaw 20 (1 / 20) nu Fc ωc r1 r2
  set ΨΘ := adjointPsiThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
  have hgt1_ne : gt1 ≠ 0 := by rcases hgt1 with rfl | rfl <;> norm_num
  have hFc_rel : (20 : ℝ) * (nu - 1) = -Fc := by simp only [nu]; ring
  obtain ⟨hY_sm, hΘ_sm, _, _, _, _, _⟩ :=
    (isGlobalPrimalEigenmode_iff (by norm_num) Y Θ).mp (hprim gt1)
  have hX0 := quadModeX0_isQuadModeX0 (kt1 := 20) (kt2 := 20) (gt1 := gt1) (ωc := ωc) (nu := nu)
    (by norm_num) hY_sm (hΘ_sm.of_le (by decide))
  have hX2 := quadModeX2_isQuadModeX2 (kt1 := 20) (kt2 := 20) (nu := nu)
    (by norm_num) hgt1_ne hωc_pos.ne' hY_sm (hΘ_sm.of_le (by decide))
  obtain ⟨hα, hβ⟩ := hlandau gt1 hgt1
  set X0 := quadModeX0 20 20 gt1 ωc nu Y Θ
  set X2 := quadModeX2 20 20 gt1 ωc nu Y Θ
  set P0 := quadStressP0 20 nu Y Θ X0
  set P2 := quadStressP2 20 nu Y Θ X2
  set α := landauAlpha 20 20 gt1 (1 / 20) ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2
  set β := landauBeta 20 20 (1 / 20) ωc nu Fc ΨY ΨΘ Y Θ
  obtain ⟨A, hSL, hA0_ne⟩ := exists_nonzero_explicit_stuartLandau hα hβ hχ
  obtain ⟨x3, y3, θ3, hx1_0, hx2_0, hx3_0, hbal1, hbal2, hbal3, hbc3, hlim, hper⟩ :=
    supercritical_hopf_of_shooting (by norm_num) (by norm_num) hgt1_ne (by norm_num) hωc_pos.ne'
      hFc_rel (hprim gt1).isPrimalEigenmode (hadj gt1) hY1 hN_ne hΨY1 hX0 hX2 hS10 hdet3
      hα hβ hχ hSL
  exact ⟨Fc, ωc, Y, Θ, ΨY, ΨΘ, A, x3, y3, θ3, hFc_pos, hFc_lt, hωc_pos, hprim gt1, hadj gt1,
    hY1, hα, hβ, hSL, hA0_ne, hx1_0, hx2_0, hx3_0, hbal1, hbal2, hbal3, hbc3, hlim hA0_ne, hper⟩

/-- End-to-end joint non-vacuity of `supercritical_hopf_of_shooting` in the certified shear-stretch
anisotropic regime ($\tilde{k}_1 \neq \tilde{k}_2$, $\tilde{\gamma}_1 = 1$) for any positive
detuning $\chi > 0$ under standard Lean axioms. -/
theorem supercritical_hopf_benchmark_aniso {χ : ℝ} (hχ : 0 < χ) :
    ∃ kt1 kt2 gt3 nu Fc ωc : ℝ, ∃ Y Θ ΨY ΨΘ A : ℝ → ℂ, ∃ x3 y3 θ3 : TwoScaleField,
      let X0 := quadModeX0 kt1 kt2 1 ωc nu Y Θ
      let X2 := quadModeX2 kt1 kt2 1 ωc nu Y Θ
      let P0 := quadStressP0 kt1 nu Y Θ X0
      let P2 := quadStressP2 kt1 nu Y Θ X2
      let α := landauAlpha kt1 kt2 1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2
      let β := landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ
      let x1 := ansatzX1; let y1 := ansatzY1 A ωc Y; let θ1 := ansatzTheta1 A ωc Θ
      let x2 := quadDispX2 kt1 ωc χ A X0 X2; let y2 := ansatzY2; let θ2 := ansatzTheta2
      0 < kt1 ∧ 0 < kt2 ∧ kt1 ≠ kt2 ∧ 0 < gt3 ∧ 0 < Fc ∧ Fc < kt1 ∧ 0 < ωc ∧
      kt1 * (nu - 1) = -Fc ∧
      IsGlobalPrimalEigenmode kt1 kt2 1 gt3 nu Fc ωc Y Θ ∧
      IsAdjointEigenmode kt1 kt2 1 gt3 nu Fc ωc ΨY ΨΘ ∧
      Y 1 = 1 ∧ α.re < 0 ∧ 0 < β.re ∧
      SolvesStuartLandau α β χ A ∧ A 0 ≠ 0 ∧
      (∀ τ T, x1 0 τ T = 0 ∧ y1 0 τ T = 0 ∧ θ1 0 τ T = 0) ∧
      (∀ τ T, x2 0 τ T = 0 ∧ y2 0 τ T = 0 ∧ θ2 0 τ T = 0) ∧
      (∀ τ T, x3 0 τ T = 0 ∧ y3 0 τ T = 0 ∧ θ3 0 τ T = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
        jet1 (fun ε ↦ twoScaleBalance1 kt1 kt2 1 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet1 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet1 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
        jet2 (fun ε ↦ twoScaleBalance1 kt1 kt2 1 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet2 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet2 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ τ T,
        jet3 (fun ε ↦ twoScaleBalance1 kt1 kt2 1 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleBalance2 kt1 kt2 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleBalance3 kt1 kt2 gt3 ε
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) u τ T) = 0) ∧
      (∀ τ T,
        jet3 (fun ε ↦ twoScaleFollowerResidual1 kt1 (Fc + ε ^ 2 * χ)
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleFollowerResidual2 kt2
          (pertX nu x1 x2 x3 ε) (pertY y1 y2 y3 ε) (pertTheta θ1 θ2 θ3 ε) τ T) = 0 ∧
        jet3 (fun ε ↦ twoScaleFollowerResidual3 (pertTheta θ1 θ2 θ3 ε) τ T) = 0) ∧
      Filter.Tendsto (fun T ↦ ‖A T‖) Filter.atTop (nhds (saturatedAmplitude α β χ)) ∧
      (∀ (φ : ℝ) {F : ℝ}, Fc < F →
        let ρ : ℂ := (saturatedAmplitude α β 1 : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
        SolvesStuartLandau α β 1 (periodicAnsatz ρ (slowFreqShift α β 1)) ∧
        (∀ t : ℝ, modulatedTransverseY (Real.sqrt (F - Fc)) ωc Y
          (periodicAnsatz ρ (slowFreqShift α β 1)) 1 t =
            predictedTipDisplacement α β Fc F ωc φ t) ∧
        (ωc + (F - Fc) * slowFreqShift α β 1 ≠ 0 →
          sSup (Set.range fun t : ℝ ↦ |predictedTipDisplacement α β Fc F ωc φ t|) =
            2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc) ∧
          0 < 2 * saturatedAmplitude α β 1 * Real.sqrt (F - Fc))) := by
  obtain ⟨kt1, kt2, gt3, nu, Fc, ωc, Y, Θ, ΨY, ΨΘ, hkt1_pos, hkt2_pos, hkt_ne, hgt3_pos,
      hFc_pos, hFc_lt, hωc_pos, hFc_rel, _, _, _, _, hprim, hadj, hY1, _, hΨY1, hN_ne, _,
      hS10, hdet3, hα, hβ⟩ := exists_benchmark_hopf_certified_aniso
  obtain ⟨hY_sm, hΘ_sm, _, _, _, _, _⟩ :=
    (isGlobalPrimalEigenmode_iff hgt3_pos.ne' Y Θ).mp hprim
  have hX0 := quadModeX0_isQuadModeX0 (kt1 := kt1) (kt2 := kt2) (gt1 := 1) (ωc := ωc) (nu := nu)
    hkt1_pos.ne' hY_sm (hΘ_sm.of_le (by decide))
  have hX2 := quadModeX2_isQuadModeX2 (kt1 := kt1) (kt2 := kt2) (nu := nu)
    hkt1_pos.ne' one_ne_zero hωc_pos.ne' hY_sm (hΘ_sm.of_le (by decide))
  set X0 := quadModeX0 kt1 kt2 1 ωc nu Y Θ
  set X2 := quadModeX2 kt1 kt2 1 ωc nu Y Θ
  set P0 := quadStressP0 kt1 nu Y Θ X0
  set P2 := quadStressP2 kt1 nu Y Θ X2
  set α := landauAlpha kt1 kt2 1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2
  set β := landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ
  obtain ⟨A, hSL, hA0_ne⟩ := exists_nonzero_explicit_stuartLandau hα hβ hχ
  obtain ⟨x3, y3, θ3, hx1_0, hx2_0, hx3_0, hbal1, hbal2, hbal3, hbc3, hlim, hper⟩ :=
    supercritical_hopf_of_shooting hkt1_pos.ne' hkt2_pos.ne' one_ne_zero hgt3_pos.ne' hωc_pos.ne'
      hFc_rel hprim.isPrimalEigenmode hadj hY1 hN_ne hΨY1 hX0 hX2 hS10 hdet3 hα hβ hχ hSL
  exact ⟨kt1, kt2, gt3, nu, Fc, ωc, Y, Θ, ΨY, ΨΘ, A, x3, y3, θ3, hkt1_pos, hkt2_pos, hkt_ne,
    hgt3_pos, hFc_pos, hFc_lt, hωc_pos, hFc_rel, hprim, hadj, hY1, hα, hβ, hSL, hA0_ne,
    hx1_0, hx2_0, hx3_0, hbal1, hbal2, hbal3, hbc3, hlim hA0_ne, hper⟩

/-- Unconditional Appendix C eigenbranch existence and eigenvalue sensitivity
$\beta = \mathrm{d}\lambda / \mathrm{d}\tilde{\mathcal{F}}|_{\tilde{\mathcal{F}}_c}$
($\mathrm{Re}\,\beta > 0$) in the certified isotropic benchmark regime ($\kappa = 20$,
$\tilde{\gamma}_3 = 1/20$, $\tilde{\gamma}_1 \in \{1, 1/2\}$) under standard Lean axioms. -/
theorem benchmark_eigenbranch_iso {gt1 : ℝ} (hgt1 : gt1 = 1 ∨ gt1 = 1 / 2) :
    ∃ Fc ωc : ℝ, ∃ Y Θ ΨY ΨΘ : ℝ → ℂ,
      ∃ (lam : ℝ → ℂ) (Y_fam Θ_fam : ℝ → ℝ → ℂ) (dY dΘ : ℝ → ℂ),
        0 < Fc ∧ Fc < 20 ∧ 0 < ωc ∧
        IsGlobalPrimalEigenmode 20 20 gt1 (1 / 20) (1 - Fc / 20) Fc ωc Y Θ ∧
        IsAdjointEigenmode 20 20 gt1 (1 / 20) (1 - Fc / 20) Fc ωc ΨY ΨΘ ∧
        Y 1 = 1 ∧ 0 < (landauBeta 20 20 (1 / 20) ωc (1 - Fc / 20) Fc ΨY ΨΘ Y Θ).re ∧
        lam Fc = Complex.I * (ωc : ℂ) ∧ Y_fam Fc = Y ∧ Θ_fam Fc = Θ ∧
        HasDerivAt lam (landauBeta 20 20 (1 / 20) ωc (1 - Fc / 20) Fc ΨY ΨΘ Y Θ) Fc ∧
        (∀ᶠ F in nhds Fc,
          SatisfiesPrimalBC (1 - F / 20) (mkProfile 0 (Y_fam F) (Θ_fam F))) ∧
        (∀ᶠ F in nhds Fc, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
          linearOpL 20 20 gt1 (1 / 20) (1 - F / 20) F
            (mkProfile 0 (Y_fam F) (Θ_fam F)) u i =
            lam F * mkProfile 0 (Y_fam F) (Θ_fam F) u i) ∧
        ContDiff ℝ 2 dY ∧ ContDiff ℝ 2 dΘ ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun F ↦ Y_fam F u) (dY u) Fc ∧
            HasDerivAt (fun F ↦ Θ_fam F u) (dΘ u) Fc) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun F ↦ deriv (Y_fam F) u) (deriv dY u) Fc ∧
            HasDerivAt (fun F ↦ deriv (Θ_fam F) u) (deriv dΘ u) Fc) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun F ↦ iteratedDeriv 2 (Y_fam F) u) (iteratedDeriv 2 dY u) Fc ∧
            HasDerivAt (fun F ↦ iteratedDeriv 2 (Θ_fam F) u) (iteratedDeriv 2 dΘ u) Fc) := by
  obtain ⟨Fc, ωc, hFc_pos, hFc_lt, hωc_pos, _, _, _, _, _, _, hprim, hadj,
      hY1, _, _, hN_ne, _, hS10, _, hlandau⟩ := exists_benchmark_hopf_certified_iso
  obtain ⟨_, hβ⟩ := hlandau gt1 hgt1
  obtain ⟨lam, Y_fam, Θ_fam, dY, dΘ, hlam_Fc, hY_Fc, hΘ_Fc, hlam_deriv, hbc_near, hode_near,
      hdY_c2, hdΘ_c2, hderiv0, hderiv1, hderiv2⟩ :=
    exists_eigenbranch_deriv_eq_landauBeta (by norm_num) (by norm_num) (by norm_num)
      (hprim gt1).isPrimalEigenmode (hadj gt1) hN_ne hS10
  exact ⟨Fc, ωc, _, _, _, _, lam, Y_fam, Θ_fam, dY, dΘ, hFc_pos, hFc_lt, hωc_pos,
    hprim gt1, hadj gt1, hY1, hβ, hlam_Fc, hY_Fc, hΘ_Fc, hlam_deriv, hbc_near, hode_near,
    hdY_c2, hdΘ_c2, hderiv0, hderiv1, hderiv2⟩

/-- Unconditional Appendix C eigenbranch existence and eigenvalue sensitivity
$\beta = \mathrm{d}\lambda / \mathrm{d}\tilde{\mathcal{F}}|_{\tilde{\mathcal{F}}_c}$
($\mathrm{Re}\,\beta > 0$) in the certified shear-stretch anisotropic benchmark regime ($c = 2$,
$\tilde{k}_1 \neq \tilde{k}_2$, $\tilde{\gamma}_1 = 1$) under standard Lean axioms. -/
theorem benchmark_eigenbranch_aniso :
    ∃ kt1 kt2 gt3 nu Fc ωc : ℝ, ∃ Y Θ ΨY ΨΘ : ℝ → ℂ,
      ∃ (lam : ℝ → ℂ) (Y_fam Θ_fam : ℝ → ℝ → ℂ) (dY dΘ : ℝ → ℂ),
        0 < kt1 ∧ 0 < kt2 ∧ kt1 ≠ kt2 ∧ 0 < gt3 ∧ 0 < Fc ∧ Fc < kt1 ∧ 0 < ωc ∧
        kt1 * (nu - 1) = -Fc ∧
        IsGlobalPrimalEigenmode kt1 kt2 1 gt3 nu Fc ωc Y Θ ∧
        IsAdjointEigenmode kt1 kt2 1 gt3 nu Fc ωc ΨY ΨΘ ∧
        Y 1 = 1 ∧ 0 < (landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ).re ∧
        lam Fc = Complex.I * (ωc : ℂ) ∧ Y_fam Fc = Y ∧ Θ_fam Fc = Θ ∧
        HasDerivAt lam (landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ) Fc ∧
        (∀ᶠ F in nhds Fc,
          SatisfiesPrimalBC (1 - F / kt1) (mkProfile 0 (Y_fam F) (Θ_fam F))) ∧
        (∀ᶠ F in nhds Fc, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
          linearOpL kt1 kt2 1 gt3 (1 - F / kt1) F
            (mkProfile 0 (Y_fam F) (Θ_fam F)) u i =
            lam F * mkProfile 0 (Y_fam F) (Θ_fam F) u i) ∧
        ContDiff ℝ 2 dY ∧ ContDiff ℝ 2 dΘ ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun F ↦ Y_fam F u) (dY u) Fc ∧
            HasDerivAt (fun F ↦ Θ_fam F u) (dΘ u) Fc) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun F ↦ deriv (Y_fam F) u) (deriv dY u) Fc ∧
            HasDerivAt (fun F ↦ deriv (Θ_fam F) u) (deriv dΘ u) Fc) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun F ↦ iteratedDeriv 2 (Y_fam F) u) (iteratedDeriv 2 dY u) Fc ∧
            HasDerivAt (fun F ↦ iteratedDeriv 2 (Θ_fam F) u)
              (iteratedDeriv 2 dΘ u) Fc) := by
  obtain ⟨kt1, kt2, gt3, nu, Fc, ωc, Y, Θ, ΨY, ΨΘ, hkt1_pos, hkt2_pos, hkt_ne, hgt3_pos,
      hFc_pos, hFc_lt, hωc_pos, hFc_rel, _, _, _, _, hprim, hadj, hY1, _, _, hN_ne, _,
      hS10, _, _, hβ⟩ := exists_benchmark_hopf_certified_aniso
  have hnu_eq : nu = 1 - Fc / kt1 := by field_simp [hkt1_pos.ne']; linarith
  have hprim' : IsGlobalPrimalEigenmode kt1 kt2 1 gt3 (1 - Fc / kt1) Fc ωc Y Θ := by
    rwa [← hnu_eq]
  have hadj' : IsAdjointEigenmode kt1 kt2 1 gt3 (1 - Fc / kt1) Fc ωc ΨY ΨΘ := by
    rwa [← hnu_eq]
  have hS10' : shootingMatrix kt2 gt3 (1 - Fc / kt1) Fc (Complex.I * (ωc : ℂ)) 1 0 ≠ 0 := by
    rwa [← hnu_eq]
  obtain ⟨lam, Y_fam, Θ_fam, dY, dΘ, hlam_Fc, hY_Fc, hΘ_Fc, hlam_deriv, hbc_near, hode_near,
      hdY_c2, hdΘ_c2, hderiv0, hderiv1, hderiv2⟩ :=
    exists_eigenbranch_deriv_eq_landauBeta hkt1_pos.ne' hkt2_pos.ne' hgt3_pos.ne'
      hprim'.isPrimalEigenmode hadj' hN_ne hS10'
  rw [← hnu_eq] at hlam_deriv
  exact ⟨kt1, kt2, gt3, nu, Fc, ωc, Y, Θ, ΨY, ΨΘ, lam, Y_fam, Θ_fam, dY, dΘ,
    hkt1_pos, hkt2_pos, hkt_ne, hgt3_pos, hFc_pos, hFc_lt, hωc_pos, hFc_rel, hprim, hadj,
    hY1, hβ, hlam_Fc, hY_Fc, hΘ_Fc, hlam_deriv, hbc_near, hode_near, hdY_c2, hdΘ_c2,
    hderiv0, hderiv1, hderiv2⟩

end Papers.arxiv_2605_14702
