module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sharma, "Switching Hamiltonian Monte
   Carlo for sampling from mixture distributions", arXiv:2606.13234 (v1),
   https://arxiv.org/abs/2606.13234v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import Papers.arxiv_2606_13234.Defs
public import Papers.arxiv_2606_13234.DiscretePoisson
public import Papers.arxiv_2606_13234.FokkerPlanckAdjoints
public import Papers.arxiv_2606_13234.FokkerPlanckOps
public import Papers.arxiv_2606_13234.GeometricErgodicity
public import Papers.arxiv_2606_13234.Integrators
public import Papers.arxiv_2606_13234.LyapunovParams
public import Papers.arxiv_2606_13234.SebesTaylorStar
public import Papers.arxiv_2606_13234.SplittingSchemes
public import Papers.arxiv_2606_13234.SwitchingIntegrators
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2606_13234.EKernelRegularity
import Papers.arxiv_2606_13234.ErrorExpansionE
import Papers.arxiv_2606_13234.ErrorExpansionSB
import Papers.arxiv_2606_13234.GibbsDecay
import Papers.arxiv_2606_13234.RegularityClasses
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Second-Order Weak Error Expansion and Convergence for `[SEBES]`

Main weak error representation (`sebes_error_expansion_thrm`, Theorem 4.4, `main.tex:593-610`)
and convergence rates in weighted total variation, total variation, bounded-Lipschitz, and
`1`-Wasserstein metrics (`cor_sebes_convergence`, Corollary 4.5, `main.tex:636-655`) for A. Sharma,
*Switching Hamiltonian Monte Carlo for sampling from mixture distributions* (`arXiv:2606.13234v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_13234.statePairing_sebesKernel_sub_sebesTaylorStar_le`: five-stage adjoint
  Taylor stripping estimate `|⟨P_h g, ρ⟩ - ⟨g, T^*_SEBES(h) ρ⟩| ≤ C * M * h^4`.
* `Papers.arxiv_2606_13234.sebes_error_expansion_thrm`: paper Theorem 4.4 weak error expansion
  `|μ(φ) - μ_h(φ) - h^2 ⟨Ψ, S^*_cal ρ⟩| ≤ C * ‖φ‖_{L^∞_V} * h^3`.
* `Papers.arxiv_2606_13234.cor_sebes_convergence`: paper Corollary 4.5 convergence bounds
  `‖μ - μ_h‖_V ≤ C h^2`, `‖μ - μ_h‖_TV ≤ C h^2`, `d_BL(μ, μ_h) ≤ C h^2`, and
  `W_1(μ, μ_h) ≤ C h^2`.

## Source correspondence

`main.tex` (`arXiv:2606.13234v1`):
* Section 4 (lines 593–656): Theorem~\ref{sebes_error_expansion_thrm} and
  Corollary~\ref{cor_sebes_convergence}.
* Section 5.2 (lines 1181–1384): discrete Poisson duality, five-stage adjoint stripping, and
  `O(h^3)` weak error expansion.

## Formalization notes

See `Papers/arxiv_2606_13234/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2606_13234/Witnesses.lean` for the `main.tex:1264` splitting coefficient correction
(`1 / 12` vs `1 / 2` on `[B, [B, E]]`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2606_13234

section ErrorExpansion

variable {d m : ℕ}

/-- Five-stage `[SEBES]` adjoint Taylor stripping estimate on the stationary Gibbs density
`ρ = boltzmannDensity U α`: there exists `C ≥ 0` (independent of `h, M, g`) such that for all
`0 ≤ h ≤ 1`, measurable `g` with `|g z| ≤ M * lyapunovW a b c z.1` (`M ≥ 0`),
`|statePairing (markovStepOp (sebesKernel U Q hQm lam φ h) g) ρ -
    statePairing g (sebesTaylorStar U Q φ lam h ρ)| ≤ C * M * h ^ 4`. -/
theorem statePairing_sebesKernel_sub_sebesTaylorStar_le
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hQm : ∀ i j, Measurable (fun x ↦ Q x i j))
    {α : Fin m → ℝ} {L Lq qBound a b c φ lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdisc : c ^ 2 / 4 < a * b)
    (h1 : IsAssumption1 U Q L Lq qBound) (h3 : IsAssumption3 U Q a b c)
    (hlam : 0 ≤ lam) (hφ0 : 0 < φ) (hφpi : φ ≤ Real.pi / 2) :
    let ρ := boltzmannDensity U α
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ M : ℝ, 0 ≤ M →
      ∀ g : RegimeState d m → ℝ, Measurable g →
        (∀ z, |g z| ≤ M * lyapunovW a b c z.1) →
        |statePairing (markovStepOp (sebesKernel U Q hQm lam φ h) g) ρ -
            statePairing g (sebesTaylorStar U Q φ lam h ρ)| ≤
          C * M * h ^ 4 := by
  intro ρ
  obtain ⟨C_E, hCE0, hCE_step⟩ :=
    abs_markovStepOp_eKernel_le (d := d) (m := m) ha hb hdisc hlam φ
  obtain ⟨C_B, hCB0, hCB_step⟩ :=
    abs_markovStepOp_bKernel_le (d := d) (m := m) ha hb hdisc h1
  let hKS_strip := fun (s : ℝ) (hs0 : 0 ≤ s) (M₀ : ℝ) (hM₀ : 0 ≤ M₀)
      (g₀ η₀ : RegimeState d m → ℝ) (hg₀m : Measurable g₀)
      (hg₀bd : ∀ z, |g₀ z| ≤ M₀ * lyapunovW a b c z.1) (hη₀ : IsGibbsPolySmooth U Q 0 η₀) ↦
    statePairing_sKernel_sub_taylorSStar_le (d := d) (m := m) (U := U) (Q := Q)
      ha hb hdisc h1.isMarkovSwitchingMatrix hQm h3 hs0 hM₀ hg₀m hg₀bd hη₀
  obtain ⟨K_E, hKE0, hKE_strip⟩ := statePairing_eKernel_sub_taylorEStar_le
    (d := d) (m := m) ha hb hdisc h3 hlam hφ0 hφpi
  obtain ⟨K_B, hKB0, hKB_strip⟩ := statePairing_bKernel_sub_taylorBStar_le
    (d := d) (m := m) ha hb hdisc h1 h3
  obtain ⟨B₁, B₂, B₃, B₄, hB₁0, hB₂0, hB₃0, hB₄0, hB_unif⟩ :=
    exists_uniform_normL1V_sebes_stage_derivs (d := d) (m := m) (α := α) (lam := lam)
      h3 ha hb hdisc hφ0 hφpi
  let C_tot : ℝ :=
    (1 / 24 : ℝ) * (C_E * (C_B * (C_E * 1))) * normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] ρ) +
    (1 / 24 : ℝ) * K_E * (C_B * (C_E * 1)) * B₁ +
    (1 / 24 : ℝ) * K_B * (C_E * 1) * B₂ +
    (1 / 24 : ℝ) * K_E * 1 * B₃ +
    (1 / 24 : ℝ) * B₄
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  have hCtot0 : 0 ≤ C_tot := by
    have hL10 := normL1V_nonneg hV0 ((opSStar Q)^[4] ρ)
    dsimp only [C_tot]; positivity
  refine ⟨C_tot, hCtot0, fun h hh0 hh1 M hM g hg_meas hg_bd ↦ ?_⟩
  have hh2_icc : h / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hh_icc : h ∈ Icc (0 : ℝ) 1 := ⟨hh0, hh1⟩
  let S_op := markovStepOp (sKernel Q hQm (h / 2))
  let E_op := markovStepOp (eKernel (d := d) (m := m) lam φ (h / 2))
  let B_op := markovStepOp (bKernel U h)
  let g₁ := S_op g
  let g₂ := E_op g₁
  let g₃ := B_op g₂
  let g₄ := E_op g₃
  have hg₁_meas : Measurable g₁ := hg_meas.stronglyMeasurable.integral_kernel.measurable
  have hg₂_meas : Measurable g₂ := hg₁_meas.stronglyMeasurable.integral_kernel.measurable
  have hg₃_meas : Measurable g₃ := hg₂_meas.stronglyMeasurable.integral_kernel.measurable
  have hg₄_meas : Measurable g₄ := hg₃_meas.stronglyMeasurable.integral_kernel.measurable
  have h1M : 0 ≤ 1 * M := by positivity
  have hg₁_bd : ∀ z, |g₁ z| ≤ (1 * M) * lyapunovW a b c z.1 := fun z ↦
    by simpa only [one_mul] using abs_markovStepOp_sKernel_le hQm (h / 2) M hg_bd z
  have hg₂_bd : ∀ z, |g₂ z| ≤ (C_E * (1 * M)) * lyapunovW a b c z.1 :=
    hCE_step (h / 2) hh2_icc (1 * M) h1M g₁ hg₁_meas hg₁_bd
  have hg₃_bd : ∀ z, |g₃ z| ≤ (C_B * (C_E * (1 * M))) * lyapunovW a b c z.1 :=
    hCB_step h hh_icc (C_E * (1 * M)) (mul_nonneg hCE0 h1M) g₂ hg₂_bd
  have hg₄_bd : ∀ z, |g₄ z| ≤ (C_E * (C_B * (C_E * (1 * M)))) * lyapunovW a b c z.1 :=
    hCE_step (h / 2) hh2_icc (C_B * (C_E * (1 * M)))
      (mul_nonneg hCB0 (mul_nonneg hCE0 h1M)) g₃ hg₃_meas hg₃_bd
  let η₁ := taylorSStar Q (h / 2) ρ
  let η₂ := taylorEStar φ lam (h / 2) η₁
  let η₃ := taylorBStar U h η₂
  let η₄ := taylorEStar φ lam (h / 2) η₃
  have hρ7 : IsGibbsPolySmooth U Q 7 ρ := isGibbsPolySmooth_boltzmannDensity U Q α 7
  have hη₁_sm : IsGibbsPolySmooth U Q 7 η₁ := hρ7.taylorSStar le_rfl h3.contDiff_Q (h / 2)
  have hη₂_sm : IsGibbsPolySmooth U Q 4 η₂ :=
    hη₁_sm.taylorEStar (by omega) h3.contDiff_U hφ0 hφpi lam (h / 2)
  have hη₃_sm : IsGibbsPolySmooth U Q 4 η₃ := hη₂_sm.taylorBStar (by omega) h3.contDiff_U h
  have hη₄_sm : IsGibbsPolySmooth U Q 1 η₄ :=
    hη₃_sm.taylorEStar (by omega) h3.contDiff_U hφ0 hφpi lam (h / 2)
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hB_unif h hh0 hh1
  have hcomp_eq : markovStepOp (sebesKernel U Q hQm lam φ h) g = S_op g₄ := by
    ext z
    have h_int_sebes : Integrable g (sebesKernel U Q hQm lam φ h z) := by
      obtain ⟨_, _, c_hi, _, hcoer⟩ := lyapunovQuad_coercive (d := d) ha hb hdisc
      have hgrad_bd : ∀ k x, ‖gradient (U k) x‖ ^ 2 ≤
          2 * L ^ 2 * ‖x‖ ^ 2 + 2 * ∑ j : Fin m, ‖gradient (U j) 0‖ ^ 2 := fun k x ↦ by
        have hg_lip := norm_gradient_sq_le_of_isAssumption1 h1 k x
        have hsum := Finset.single_le_sum (f := fun j : Fin m ↦ ‖gradient (U j) 0‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
        linarith
      have hsin : 0 ≤ Real.sin φ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hφ0.le (hφpi.trans (by linarith [Real.pi_pos]))
      refine integrable_sebesKernel_of_quadratic hQm h1.isMarkovSwitchingMatrix hlam hh0
        (by linarith) hsin (by positivity)
        (by positivity) hgrad_bd z hg_meas
        (C := M * max 1 c_hi) fun z' ↦ ?_
      refine (hg_bd z').trans ?_
      rw [lyapunovW_apply]
      have hW_le : 1 + lyapunovQuad a b c z'.1 ≤
          max 1 c_hi * (1 + ‖z'.1.1‖ ^ 2 + ‖z'.1.2‖ ^ 2) := by
        have h1_le : 1 ≤ max 1 c_hi := le_max_left 1 c_hi
        have hchi_le : c_hi ≤ max 1 c_hi := le_max_right 1 c_hi
        have hq := (hcoer z'.1).2
        have hnn : 0 ≤ ‖z'.1.1‖ ^ 2 + ‖z'.1.2‖ ^ 2 := by positivity
        nlinarith
      exact (mul_le_mul_of_nonneg_left hW_le hM).trans_eq (by ring)
    exact markovStepOp_sebesKernel_of_integrable U Q hQm lam φ h h_int_sebes
  have d₁ : |statePairing (S_op g₄) ρ - statePairing g₄ η₁| ≤
      ((h / 2) ^ 4 / 24) * (C_E * (C_B * (C_E * (1 * M)))) *
        normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] ρ) :=
    hKS_strip (h / 2) hh2_icc.1 (C_E * (C_B * (C_E * (1 * M))))
      (mul_nonneg hCE0 (mul_nonneg hCB0 (mul_nonneg hCE0 h1M)))
      g₄ ρ hg₄_meas hg₄_bd (hρ7.mono (by omega))
  have d₂ : |statePairing (E_op g₃) η₁ - statePairing g₃ η₂| ≤
      ((h / 2) ^ 4 / 24) * K_E * (C_B * (C_E * (1 * M))) *
        normL1V (lyapunovQuad a b c) ((opEStar φ lam)^[4] η₁) :=
    hKE_strip (h / 2) hh2_icc (C_B * (C_E * (1 * M)))
      (mul_nonneg hCB0 (mul_nonneg hCE0 h1M)) g₃ η₁ hg₃_meas hg₃_bd
      (hη₁_sm.mono (by omega))
  have d₃ : |statePairing (B_op g₂) η₂ - statePairing g₂ η₃| ≤
      (h ^ 4 / 24) * K_B * (C_E * (1 * M)) *
        normL1V (lyapunovQuad a b c) ((opBStar U)^[4] η₂) :=
    hKB_strip h hh_icc (C_E * (1 * M)) (mul_nonneg hCE0 h1M) g₂ η₂
      hg₂_meas hg₂_bd (hη₂_sm.mono (by omega))
  have d₄ : |statePairing (E_op g₁) η₃ - statePairing g₁ η₄| ≤
      ((h / 2) ^ 4 / 24) * K_E * (1 * M) *
        normL1V (lyapunovQuad a b c) ((opEStar φ lam)^[4] η₃) :=
    hKE_strip (h / 2) hh2_icc (1 * M) h1M g₁ η₃ hg₁_meas hg₁_bd
      (hη₃_sm.mono (by omega))
  have d₅ : |statePairing (S_op g) η₄ - statePairing g (taylorSStar Q (h / 2) η₄)| ≤
      ((h / 2) ^ 4 / 24) * M * normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] η₄) :=
    hKS_strip (h / 2) hh2_icc.1 M hM g η₄ hg_meas hg_bd (hη₄_sm.mono (by omega))
  have hh2_pow4 : (h / 2) ^ 4 ≤ h ^ 4 :=
    pow_le_pow_left₀ hh2_icc.1 (by linarith) 4
  have hd1' : |statePairing (S_op g₄) ρ - statePairing g₄ η₁| ≤
      ((1 / 24 : ℝ) * (C_E * (C_B * (C_E * 1))) *
        normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] ρ)) * M * h ^ 4 := by
    refine d₁.trans ?_
    have hcoeff_nn : 0 ≤ (C_E * (C_B * (C_E * (1 * M)))) *
        normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] ρ) :=
      mul_nonneg (mul_nonneg hCE0 (mul_nonneg hCB0 (mul_nonneg hCE0 h1M)))
        (normL1V_nonneg hV0 _)
    calc ((h / 2) ^ 4 / 24) * (C_E * (C_B * (C_E * (1 * M)))) *
          normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] ρ)
        = ((h / 2) ^ 4 / 24) * ((C_E * (C_B * (C_E * (1 * M)))) *
            normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] ρ)) := by ring
      _ ≤ (h ^ 4 / 24) * ((C_E * (C_B * (C_E * (1 * M)))) *
            normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] ρ)) := by gcongr
      _ = ((1 / 24 : ℝ) * (C_E * (C_B * (C_E * 1))) *
            normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] ρ)) * M * h ^ 4 := by ring
  have hd2' : |statePairing g₄ η₁ - statePairing g₃ η₂| ≤
      ((1 / 24 : ℝ) * K_E * (C_B * (C_E * 1)) * B₁) * M * h ^ 4 := by
    change |statePairing (E_op g₃) η₁ - statePairing g₃ η₂| ≤ _
    refine d₂.trans ?_
    have hnn1 : 0 ≤ ((h / 2) ^ 4 / 24) * K_E * (C_B * (C_E * (1 * M))) := by positivity
    calc ((h / 2) ^ 4 / 24) * K_E * (C_B * (C_E * (1 * M))) *
          normL1V (lyapunovQuad a b c) ((opEStar φ lam)^[4] η₁)
        ≤ ((h / 2) ^ 4 / 24) * K_E * (C_B * (C_E * (1 * M))) * B₁ :=
          mul_le_mul_of_nonneg_left hb1 hnn1
      _ = ((1 / 24 : ℝ) * K_E * (C_B * (C_E * 1)) * B₁) * M * (h / 2) ^ 4 := by ring
      _ ≤ ((1 / 24 : ℝ) * K_E * (C_B * (C_E * 1)) * B₁) * M * h ^ 4 := by
          gcongr
  have hd3' : |statePairing g₃ η₂ - statePairing g₂ η₃| ≤
      ((1 / 24 : ℝ) * K_B * (C_E * 1) * B₂) * M * h ^ 4 := by
    change |statePairing (B_op g₂) η₂ - statePairing g₂ η₃| ≤ _
    refine d₃.trans ?_
    have hnn1 : 0 ≤ (h ^ 4 / 24) * K_B * (C_E * (1 * M)) := by positivity
    calc (h ^ 4 / 24) * K_B * (C_E * (1 * M)) *
          normL1V (lyapunovQuad a b c) ((opBStar U)^[4] η₂)
        ≤ (h ^ 4 / 24) * K_B * (C_E * (1 * M)) * B₂ :=
          mul_le_mul_of_nonneg_left hb2 hnn1
      _ = ((1 / 24 : ℝ) * K_B * (C_E * 1) * B₂) * M * h ^ 4 := by ring
  have hd4' : |statePairing g₂ η₃ - statePairing g₁ η₄| ≤
      ((1 / 24 : ℝ) * K_E * 1 * B₃) * M * h ^ 4 := by
    change |statePairing (E_op g₁) η₃ - statePairing g₁ η₄| ≤ _
    refine d₄.trans ?_
    have hnn1 : 0 ≤ ((h / 2) ^ 4 / 24) * K_E * (1 * M) := by positivity
    calc ((h / 2) ^ 4 / 24) * K_E * (1 * M) *
          normL1V (lyapunovQuad a b c) ((opEStar φ lam)^[4] η₃)
        ≤ ((h / 2) ^ 4 / 24) * K_E * (1 * M) * B₃ :=
          mul_le_mul_of_nonneg_left hb3 hnn1
      _ = ((1 / 24 : ℝ) * K_E * 1 * B₃) * M * (h / 2) ^ 4 := by ring
      _ ≤ ((1 / 24 : ℝ) * K_E * 1 * B₃) * M * h ^ 4 := by
          gcongr
  have hd5' : |statePairing g₁ η₄ - statePairing g (sebesTaylorStar U Q φ lam h ρ)| ≤
      ((1 / 24 : ℝ) * B₄) * M * h ^ 4 := by
    rw [sebesTaylorStar_def]
    change |statePairing (S_op g) η₄ - statePairing g (taylorSStar Q (h / 2) η₄)| ≤ _
    refine d₅.trans ?_
    have hnn1 : 0 ≤ ((h / 2) ^ 4 / 24) * M := by positivity
    calc ((h / 2) ^ 4 / 24) * M * normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] η₄)
        ≤ ((h / 2) ^ 4 / 24) * M * B₄ := mul_le_mul_of_nonneg_left hb4 hnn1
      _ = ((1 / 24 : ℝ) * B₄) * M * (h / 2) ^ 4 := by ring
      _ ≤ ((1 / 24 : ℝ) * B₄) * M * h ^ 4 := by gcongr
  rw [hcomp_eq]
  have htri : |statePairing (S_op g₄) ρ - statePairing g (sebesTaylorStar U Q φ lam h ρ)| ≤
      |statePairing (S_op g₄) ρ - statePairing g₄ η₁| +
      |statePairing g₄ η₁ - statePairing g₃ η₂| +
      |statePairing g₃ η₂ - statePairing g₂ η₃| +
      |statePairing g₂ η₃ - statePairing g₁ η₄| +
      |statePairing g₁ η₄ - statePairing g (sebesTaylorStar U Q φ lam h ρ)| := by
    have h12 := abs_sub_le (statePairing (S_op g₄) ρ) (statePairing g₄ η₁)
      (statePairing g (sebesTaylorStar U Q φ lam h ρ))
    have h23 := abs_sub_le (statePairing g₄ η₁) (statePairing g₃ η₂)
      (statePairing g (sebesTaylorStar U Q φ lam h ρ))
    have h34 := abs_sub_le (statePairing g₃ η₂) (statePairing g₂ η₃)
      (statePairing g (sebesTaylorStar U Q φ lam h ρ))
    have h45 := abs_sub_le (statePairing g₂ η₃) (statePairing g₁ η₄)
      (statePairing g (sebesTaylorStar U Q φ lam h ρ))
    linarith
  refine htri.trans ?_
  calc |statePairing (S_op g₄) ρ - statePairing g₄ η₁| +
        |statePairing g₄ η₁ - statePairing g₃ η₂| +
        |statePairing g₃ η₂ - statePairing g₂ η₃| +
        |statePairing g₂ η₃ - statePairing g₁ η₄| +
        |statePairing g₁ η₄ - statePairing g (sebesTaylorStar U Q φ lam h ρ)|
      ≤ ((1 / 24 : ℝ) * (C_E * (C_B * (C_E * 1))) *
            normL1V (lyapunovQuad a b c) ((opSStar Q)^[4] ρ)) * M * h ^ 4 +
        ((1 / 24 : ℝ) * K_E * (C_B * (C_E * 1)) * B₁) * M * h ^ 4 +
        ((1 / 24 : ℝ) * K_B * (C_E * 1) * B₂) * M * h ^ 4 +
        ((1 / 24 : ℝ) * K_E * 1 * B₃) * M * h ^ 4 +
        ((1 / 24 : ℝ) * B₄) * M * h ^ 4 := by linarith
    _ = C_tot * M * h ^ 4 := by dsimp only [C_tot]; ring

/-- **Weak error representation for `[SEBES]`** (Theorem 4.4, `sebes_error_expansion_thrm`,
`main.tex:593-610`): let Assumptions 1–3 and condition \eqref{condi_swi_hmc_lambda} hold, with
stationary switching `IsStationarySwitching U α Q` and positive weights `α`. Then there exist
Lyapunov weights `a, b > 0` (`c^2 / 4 < a * b`), threshold `h₀ ∈ (0, 1)`, and `h`-independent
constant `C > 0` such that for every `0 < h ≤ h₀` (with invariant probability measure `μ_h` of
`sebesKernel`) and every measurable observable `φ ∈ L^∞_V`,
`|(∫ z, φ z ∂(targetMeasure U α) - ∫ z, φ z ∂μ_h) -
    h ^ 2 * statePairing (discretePoissonSol κ_h μ_h h φ) (opSStar_cal U Q φ_rot lam ρ)| ≤
  C * normLInfV (lyapunovQuad a b c) φ * h ^ 3`,
where `Ψ = discretePoissonSol κ_h μ_h h φ` satisfies the discrete Poisson equation and the
`h`-uniform bound `|Ψ z| ≤ (h * K / (1 - exp (-γ * h))) * ‖φ‖_{L^∞_V} * W z.1`
(`main.tex` eq. `swi_hmc_poiss_bound`, with `K, γ > 0` independent of `h` and `φ`). -/
theorem sebes_error_expansion_thrm [NeZero m]
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {L Lq qBound κ ℓ φ_rot lam : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    (hstat : IsStationarySwitching U α Q) (hα : ∀ i, 0 < α i)
    (hlam : LambdaCondition L κ φ_rot lam)
    (h3 : IsAssumption3 U Q (lyapA L κ φ_rot lam) lyapB (lyapC L κ φ_rot lam)) :
    let a : ℝ := lyapA L κ φ_rot lam
    let b : ℝ := lyapB
    let c : ℝ := lyapC L κ φ_rot lam
    let ρ := boltzmannDensity U α
    let hQm : ∀ i j, Measurable (fun x ↦ Q x i j) := fun i j ↦ (h1.continuous_Q i j).measurable
    ∃ h₀ C K γ : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ 0 < C ∧ 0 < K ∧ 0 < γ ∧
      ∀ {h : ℝ}, 0 < h → h ≤ h₀ →
        let κ_h := sebesKernel U Q hQm lam φ_rot h
        ∃ μ_h : Measure (RegimeState d m),
          IsProbabilityMeasure μ_h ∧ κ_h.Invariant μ_h ∧
          (∀ π' : Measure (RegimeState d m),
            IsProbabilityMeasure π' → κ_h.Invariant π' → π' = μ_h) ∧
          Integrable (fun z ↦ lyapunovW a b c z.1) μ_h ∧
          ∀ {φ : RegimeState d m → ℝ}, InLInfV (lyapunovQuad a b c) φ →
            let Ψ := discretePoissonSol κ_h μ_h h φ
            (∀ z, (markovStepOp κ_h Ψ z - Ψ z) / h = φ z - ∫ z', φ z' ∂μ_h) ∧
            (∀ z, |Ψ z| ≤ (h * K / (1 - Real.exp (-γ * h))) *
              normLInfV (lyapunovQuad a b c) φ * lyapunovW a b c z.1) ∧
            |(∫ z, φ z ∂(targetMeasure U α) - ∫ z, φ z ∂μ_h) -
                h ^ 2 * statePairing Ψ (opSStar_cal U Q φ_rot lam ρ)| ≤
              C * normLInfV (lyapunovQuad a b c) φ * h ^ 3 := by
  intro a b c ρ hQm
  have ha : 0 < a := lyapA_pos h1.L_pos h2.kappa_pos hlam
  have hb : 0 < b := lyapB_pos
  have hdisc : c ^ 2 / 4 < a * b := lyapC_sq_div_four_lt h1.L_pos h2.kappa_pos hlam
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  have hlam_pos : 0 < lam := hlam.lam_pos h1.L_pos.le h2.kappa_pos
  have hZ_pos : 0 < partitionZ U α := partitionZ_pos h1 h2 hα
  obtain ⟨h₀_erg, K, γ, hh₀_erg, _, hK_pos, hγ_pos, herg_all⟩ :=
    sebes_geom_erg_uniform (d := d) (m := m) h1 h2 hlam
  let h₀ : ℝ := min (1 / 2) h₀_erg
  have hh₀_pos : 0 < h₀ := lt_min (by norm_num) hh₀_erg
  have hh₀_lt_one : h₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨⟨hAρ, hA2ρ, hA3ρ⟩, ⟨hScal_sm, hScal_in⟩, ⟨C₁, hC₁0, hC₁_bd⟩⟩ :=
    sebesTaylorStar_expansion_boltzmannDensity (d := d) (m := m)
      h3 ha hb hdisc hstat hlam.phi_pos hlam.phi_le_pi_div_two
  obtain ⟨C_strip, hCstrip0, hstrip_bd⟩ := statePairing_sebesKernel_sub_sebesTaylorStar_le
    (d := d) (m := m) (α := α) hQm ha hb hdisc h1 h3 hlam_pos.le hlam.phi_pos hlam.phi_le_pi_div_two
  let C_poiss : ℝ := K * (1 + 1 / γ)
  have hCpoiss_pos : 0 < C_poiss := by positivity
  let C : ℝ := C_poiss * (C₁ + C_strip) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨h₀, C, K, γ, hh₀_pos, hh₀_lt_one, hC_pos, hK_pos, hγ_pos, fun {h} hh_pos hh_le ↦ ?_⟩
  have hh_erg : h ≤ h₀_erg := hh_le.trans (min_le_right _ _)
  have hh_le1 : h ≤ 1 := hh_le.trans hh₀_lt_one.le
  obtain ⟨μ_h, hμ_prob, hμ_inv, hμ_uniq, hWμ, _, herg⟩ := herg_all hh_pos hh_erg
  refine ⟨μ_h, hμ_prob, hμ_inv, hμ_uniq, hWμ, fun {φ} hφ ↦ ?_⟩
  let κ_h := sebesKernel U Q hQm lam φ_rot h
  let Ψ := discretePoissonSol κ_h μ_h h φ
  have hPoiss_eq : ∀ z, (markovStepOp κ_h Ψ z - Ψ z) / h = φ z - ∫ z', φ z' ∂μ_h :=
    discretePoissonSol_equation ha hb hdisc hh_pos hK_pos hγ_pos hWμ herg hφ
  have hΨ_in : InLInfV (lyapunovQuad a b c) Ψ :=
    inLInfV_discretePoissonSol ha hb hdisc hh_pos hK_pos hγ_pos herg hφ
  have hPoiss_unif : normLInfV (lyapunovQuad a b c) Ψ ≤
      C_poiss * normLInfV (lyapunovQuad a b c) φ :=
    (normLInfV_discretePoissonSol_le_uniform
      ha hb hdisc hh_pos hh_le1 hK_pos hγ_pos herg hφ).trans_eq
      (by dsimp only [C_poiss]; field_simp [hγ_pos.ne']; ring)
  have hPoiss_bd : ∀ z, |Ψ z| ≤ C_poiss * normLInfV (lyapunovQuad a b c) φ * lyapunovW a b c z.1 :=
    fun z ↦ (abs_apply_le_normLInfV_mul hV0 hΨ_in z).trans (by
      rw [← lyapunovW_apply]
      exact mul_le_mul_of_nonneg_right hPoiss_unif (lyapunovW_pos ha hb hdisc z.1).le)
  have hPoiss_eq570 : ∀ z, |Ψ z| ≤ (h * K / (1 - Real.exp (-γ * h))) *
      normLInfV (lyapunovQuad a b c) φ * lyapunovW a b c z.1 :=
    abs_discretePoissonSol_le ha hb hdisc hh_pos hγ_pos herg hφ
  refine ⟨hPoiss_eq, hPoiss_eq570, ?_⟩
  have hΨ_meas : Measurable Ψ := measurable_discretePoissonSol ha hb hdisc hh_pos hγ_pos herg hφ
  have hM_nn : 0 ≤ C_poiss * normLInfV (lyapunovQuad a b c) φ :=
    mul_nonneg hCpoiss_pos.le (normLInfV_nonneg hV0 φ)
  have hsplit := statePairing_discretePoisson_split_eq_sub
    ha hb hdisc hh_pos hK_pos hγ_pos h3 hZ_pos hα hWμ herg hφ
  have hstrip := hstrip_bd h hh_pos.le hh_le1 (C_poiss * normLInfV (lyapunovQuad a b c) φ)
    hM_nn Ψ hΨ_meas hPoiss_bd
  obtain ⟨hR1_in, hR1_norm⟩ := hC₁_bd h hh_pos.le hh_le1
  have hR1_sm : IsGibbsPolySmooth U Q 0 (sebesRem1Star U Q φ_rot lam h ρ) := by
    have hρ7 : IsGibbsPolySmooth U Q 7 ρ := isGibbsPolySmooth_boltzmannDensity U Q α 7
    have hT_sm : IsGibbsPolySmooth U Q 1 (sebesTaylorStar U Q φ_rot lam h ρ) := by
      rw [sebesTaylorStar_def]
      exact ((((hρ7.taylorSStar le_rfl h3.contDiff_Q (h / 2)).taylorEStar (by omega)
        h3.contDiff_U hlam.phi_pos hlam.phi_le_pi_div_two lam (h / 2)).taylorBStar
        (by omega) h3.contDiff_U h).taylorEStar (by omega) h3.contDiff_U hlam.phi_pos
        hlam.phi_le_pi_div_two lam (h / 2)).taylorSStar (by omega) h3.contDiff_Q (h / 2)
    rw [sebesRem1Star_def]
    dsimp only [ρ]
    rw [hAρ, hA2ρ, hA3ρ]
    simp only [smul_zero, add_zero, zero_add]
    exact (hT_sm.mono (Nat.zero_le 1)).sub
      ((hρ7.mono (Nat.zero_le 7)).add ((hScal_sm.mono (Nat.zero_le 2)).smul _))
  have hR1_meas : ∀ i : Fin m,
      AEStronglyMeasurable (fun p : PhaseSpace d ↦ sebesRem1Star U Q φ_rot lam h ρ (p, i)) volume :=
    fun i ↦ (hR1_sm.contDiff_slice (by omega) h3.contDiff_U i).continuous.aestronglyMeasurable
  have hR1_pair : |statePairing Ψ (sebesRem1Star U Q φ_rot lam h ρ)| ≤
      (C_poiss * normLInfV (lyapunovQuad a b c) φ) * (C₁ * h ^ 4) := by
    have h1 := abs_statePairing_le_of_le_lyapunovW ha hb hdisc hM_nn hΨ_meas hPoiss_bd
      hR1_in hR1_meas
    exact h1.trans (mul_le_mul_of_nonneg_left hR1_norm hM_nn)
  have hScal_meas : ∀ i : Fin m,
      AEStronglyMeasurable (fun p : PhaseSpace d ↦ opSStar_cal U Q φ_rot lam ρ (p, i)) volume :=
    fun i ↦ (hScal_sm.contDiff_slice (by omega) h3.contDiff_U i).continuous.aestronglyMeasurable
  have hT_eq : statePairing Ψ (sebesTaylorStar U Q φ_rot lam h ρ) =
      statePairing Ψ ρ + h ^ 3 * statePairing Ψ (opSStar_cal U Q φ_rot lam ρ) +
        statePairing Ψ (sebesRem1Star U Q φ_rot lam h ρ) := by
    have hfn_eq : sebesTaylorStar U Q φ_rot lam h ρ =
        ρ + (h ^ 3 • opSStar_cal U Q φ_rot lam ρ + sebesRem1Star U Q φ_rot lam h ρ) := by
      ext z
      dsimp only [ρ]
      simp only [sebesRem1Star_apply, hAρ, hA2ρ, hA3ρ, Pi.zero_apply, mul_zero, add_zero, zero_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hρ_in : InL1V (lyapunovQuad a b c) ρ :=
      (isGibbsPolySmooth_boltzmannDensity U Q α 0).inL1V h3 ha hb hdisc
    have hρ_meas : ∀ i : Fin m, AEStronglyMeasurable (fun p : PhaseSpace d ↦ ρ (p, i)) volume :=
      fun i ↦ ((isGibbsPolySmooth_boltzmannDensity U Q α 0).contDiff_slice (by omega)
        h3.contDiff_U i).continuous.aestronglyMeasurable
    have hInt_ρ : ∀ i, Integrable (fun p : PhaseSpace d ↦ Ψ (p, i) * ρ (p, i)) volume :=
      integrable_mul_of_le_lyapunovW ha hb hdisc hM_nn hΨ_meas hPoiss_bd hρ_in hρ_meas
    have hInt_S : ∀ i, Integrable (fun p : PhaseSpace d ↦
        Ψ (p, i) * opSStar_cal U Q φ_rot lam ρ (p, i)) volume :=
      integrable_mul_of_le_lyapunovW ha hb hdisc hM_nn hΨ_meas hPoiss_bd hScal_in hScal_meas
    have hInt_h3S : ∀ i, Integrable (fun p : PhaseSpace d ↦
        Ψ (p, i) * (h ^ 3 • opSStar_cal U Q φ_rot lam ρ) (p, i)) volume := fun i ↦
      ((hInt_S i).const_mul (h ^ 3)).congr (ae_of_all _ fun p ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; ring)
    have hInt_R1 : ∀ i, Integrable (fun p : PhaseSpace d ↦
        Ψ (p, i) * sebesRem1Star U Q φ_rot lam h ρ (p, i)) volume :=
      integrable_mul_of_le_lyapunovW ha hb hdisc hM_nn hΨ_meas hPoiss_bd hR1_in hR1_meas
    have hInt_sum : ∀ i, Integrable (fun p : PhaseSpace d ↦
        Ψ (p, i) * (h ^ 3 • opSStar_cal U Q φ_rot lam ρ +
          sebesRem1Star U Q φ_rot lam h ρ) (p, i)) volume := fun i ↦
      ((hInt_h3S i).add (hInt_R1 i)).congr (ae_of_all _ fun p ↦ by
        simp only [Pi.add_apply]; ring)
    rw [hfn_eq, statePairing_add_right hInt_ρ hInt_sum,
      statePairing_add_right hInt_h3S hInt_R1, statePairing_smul_right, add_assoc]
  have hnum_bound : |statePairing (markovStepOp κ_h Ψ) ρ - statePairing Ψ ρ -
      h ^ 3 * statePairing Ψ (opSStar_cal U Q φ_rot lam ρ)| ≤
      (C_poiss * (C₁ + C_strip)) * normLInfV (lyapunovQuad a b c) φ * h ^ 4 := by
    have hdiff_id : statePairing (markovStepOp κ_h Ψ) ρ - statePairing Ψ ρ -
        h ^ 3 * statePairing Ψ (opSStar_cal U Q φ_rot lam ρ) =
        (statePairing (markovStepOp κ_h Ψ) ρ - statePairing Ψ (sebesTaylorStar U Q φ_rot lam h ρ)) +
          statePairing Ψ (sebesRem1Star U Q φ_rot lam h ρ) := by
      rw [hT_eq]; ring
    rw [hdiff_id]
    calc |(statePairing (markovStepOp κ_h Ψ) ρ -
            statePairing Ψ (sebesTaylorStar U Q φ_rot lam h ρ)) +
            statePairing Ψ (sebesRem1Star U Q φ_rot lam h ρ)|
        ≤ |statePairing (markovStepOp κ_h Ψ) ρ -
            statePairing Ψ (sebesTaylorStar U Q φ_rot lam h ρ)| +
            |statePairing Ψ (sebesRem1Star U Q φ_rot lam h ρ)| := abs_add_le _ _
      _ ≤ C_strip * (C_poiss * normLInfV (lyapunovQuad a b c) φ) * h ^ 4 +
            (C_poiss * normLInfV (lyapunovQuad a b c) φ) * (C₁ * h ^ 4) :=
          add_le_add hstrip hR1_pair
      _ = (C_poiss * (C₁ + C_strip)) * normLInfV (lyapunovQuad a b c) φ * h ^ 4 := by ring
  have hexp_eq : (∫ z, φ z ∂(targetMeasure U α) - ∫ z, φ z ∂μ_h) -
      h ^ 2 * statePairing Ψ (opSStar_cal U Q φ_rot lam ρ) =
      (statePairing (markovStepOp κ_h Ψ) ρ - statePairing Ψ ρ -
        h ^ 3 * statePairing Ψ (opSStar_cal U Q φ_rot lam ρ)) / h := by
    rw [← hsplit]
    field_simp [hh_pos.ne']
    ring
  rw [hexp_eq, abs_div, abs_of_pos hh_pos]
  calc |statePairing (markovStepOp κ_h Ψ) ρ - statePairing Ψ ρ -
          h ^ 3 * statePairing Ψ (opSStar_cal U Q φ_rot lam ρ)| / h
      ≤ ((C_poiss * (C₁ + C_strip)) * normLInfV (lyapunovQuad a b c) φ * h ^ 4) / h :=
        div_le_div_of_nonneg_right hnum_bound hh_pos.le
    _ = (C_poiss * (C₁ + C_strip)) * normLInfV (lyapunovQuad a b c) φ * h ^ 3 := by
        field_simp [hh_pos.ne']
    _ ≤ C * normLInfV (lyapunovQuad a b c) φ * h ^ 3 := by
        have hnn : 0 ≤ normLInfV (lyapunovQuad a b c) φ * h ^ 3 :=
          mul_nonneg (normLInfV_nonneg hV0 φ) (by positivity)
        have hCle : C_poiss * (C₁ + C_strip) ≤ C := by dsimp only [C]; linarith
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCle hnn

/-- **Second-order convergence of `[SEBES]`** (Corollary 4.5, `cor_sebes_convergence`,
`main.tex:636-655`): under the hypotheses of Theorem 4.4 (`sebes_error_expansion_thrm`), for any
`PseudoMetricSpace (Fin m)`, there exist `0 < h₀ < 1` and `C > 0` (independent of `h`) such that
for all `0 < h ≤ h₀`:
1. Weighted total variation:
   `weightedTVDistV (lyapunovQuad a b c) (targetMeasure U α) μ_h ≤ C * h ^ 2`
2. Total variation: `tvDistNorm (targetMeasure U α) μ_h ≤ C * h ^ 2`
3. Bounded-Lipschitz: `boundedLipschitzDist (targetMeasure U α) μ_h ≤ C * h ^ 2`
4. `1`-Wasserstein via Kantorovich–Rubinstein duality:
   `TauCeti.wassersteinEDist 1 (targetMeasure U α) μ_h ≤ ENNReal.ofReal (C * h ^ 2)`. -/
theorem cor_sebes_convergence [NeZero m] [PseudoMetricSpace (Fin m)]
    {U : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin m → ℝ} {L Lq qBound κ ℓ φ_rot lam : ℝ}
    (h1 : IsAssumption1 U Q L Lq qBound) (h2 : IsAssumption2 U Q κ ℓ)
    (hstat : IsStationarySwitching U α Q) (hα : ∀ i, 0 < α i)
    (hlam : LambdaCondition L κ φ_rot lam)
    (h3 : IsAssumption3 U Q (lyapA L κ φ_rot lam) lyapB (lyapC L κ φ_rot lam)) :
    let a : ℝ := lyapA L κ φ_rot lam
    let b : ℝ := lyapB
    let c : ℝ := lyapC L κ φ_rot lam
    let hQm : ∀ i j, Measurable (fun x ↦ Q x i j) := fun i j ↦ (h1.continuous_Q i j).measurable
    ∃ h₀ C : ℝ, 0 < h₀ ∧ h₀ < 1 ∧ 0 < C ∧
      ∀ {h : ℝ}, 0 < h → h ≤ h₀ →
        let κ_h := sebesKernel U Q hQm lam φ_rot h
        ∃ μ_h : Measure (RegimeState d m),
          IsProbabilityMeasure μ_h ∧ κ_h.Invariant μ_h ∧
          weightedTVDistV (lyapunovQuad a b c) (targetMeasure U α) μ_h ≤ C * h ^ 2 ∧
          tvDistNorm (targetMeasure U α) μ_h ≤ C * h ^ 2 ∧
          boundedLipschitzDist (targetMeasure U α) μ_h ≤ C * h ^ 2 ∧
          TauCeti.wassersteinEDist 1 (targetMeasure U α) μ_h ≤ ENNReal.ofReal (C * h ^ 2) := by
  intro a b c hQm
  have ha : 0 < a := lyapA_pos h1.L_pos h2.kappa_pos hlam
  have hb : 0 < b := lyapB_pos
  have hdisc : c ^ 2 / 4 < a * b := lyapC_sq_div_four_lt h1.L_pos h2.kappa_pos hlam
  have hV0 := lyapunovQuad_nonneg (d := d) ha hb hdisc
  have hZ_pos : 0 < partitionZ U α := partitionZ_pos h1 h2 hα
  have : IsProbabilityMeasure (targetMeasure U α) :=
    isProbabilityMeasure_targetMeasure h1 h2 hα
  obtain ⟨h₀, C_exp, _, _, hh₀_pos, hh₀_lt1, hCexp_pos, _, _, hexp⟩ :=
    sebes_error_expansion_thrm h1 h2 hstat hα hlam h3
  obtain ⟨h₀_erg, K_erg, γ_erg, hh₀_erg, _, hKerg_pos, hγerg_pos, herg_all⟩ :=
    sebes_geom_erg_uniform (d := d) (m := m) h1 h2 hlam
  let h₀' : ℝ := min h₀ h₀_erg
  have hh₀'_pos : 0 < h₀' := lt_min hh₀_pos hh₀_erg
  have hh₀'_lt1 : h₀' < 1 := lt_of_le_of_lt (min_le_left _ _) hh₀_lt1
  let K_P : ℝ := K_erg * (1 + 1 / γ_erg)
  have hKP_pos : 0 < K_P := by positivity
  let C_scal : ℝ := normL1V (lyapunovQuad a b c) (opSStar_cal U Q φ_rot lam (boltzmannDensity U α))
  have hCScal0 : 0 ≤ C_scal := normL1V_nonneg hV0 _
  let C_base : ℝ := K_P * C_scal + C_exp
  have hCbase_pos : 0 < C_base := by positivity
  let z₀ : RegimeState d m := ((0 : PhaseSpace d), ⟨0, NeZero.pos m⟩)
  obtain ⟨K_W, hKW_pos, hKW⟩ := norm_phase_le_mul_lyapunovW (d := d) ha hb hdisc
  let D_fin : ℝ := Finset.univ.sup' ⟨z₀.2, Finset.mem_univ z₀.2⟩ (fun i : Fin m ↦ dist z₀.2 i)
  have hD_le : ∀ i : Fin m, dist z₀.2 i ≤ D_fin := fun i ↦
    Finset.le_sup' (fun j : Fin m ↦ dist z₀.2 j) (Finset.mem_univ i)
  let M_lip : ℝ := max K_W D_fin
  have hMlip_pos : 0 < M_lip := lt_of_lt_of_le hKW_pos (le_max_left K_W D_fin)
  let C : ℝ := max 1 M_lip * C_base
  have hC_pos : 0 < C := by positivity
  have hCbase_le_C : C_base ≤ C :=
    (one_mul C_base).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left 1 M_lip) hCbase_pos.le)
  have hScal_sm : IsGibbsPolySmooth U Q 2
      (opSStar_cal U Q φ_rot lam (boltzmannDensity U α)) :=
    (isGibbsPolySmooth_boltzmannDensity U Q α 4).opSStar_cal (by omega)
      h3.contDiff_U h3.contDiff_Q hlam.phi_pos hlam.phi_le_pi_div_two
  have hScal_in : InL1V (lyapunovQuad a b c)
      (opSStar_cal U Q φ_rot lam (boltzmannDensity U α)) :=
    hScal_sm.inL1V h3 ha hb hdisc
  have hScal_meas : ∀ i : Fin m, AEStronglyMeasurable (fun p : PhaseSpace d ↦
      opSStar_cal U Q φ_rot lam (boltzmannDensity U α) (p, i)) volume :=
    fun i ↦ (hScal_sm.contDiff_slice (by omega) h3.contDiff_U i).continuous.aestronglyMeasurable
  have hW_targ : Integrable (fun z : RegimeState d m ↦ 1 + lyapunovQuad a b c z.1)
      (targetMeasure U α) := by
    simpa only [← lyapunovW_apply] using integrable_lyapunovW_targetMeasure h3 hZ_pos hα
  refine ⟨h₀', C, hh₀'_pos, hh₀'_lt1, hC_pos, fun {h} hh_pos hh_le' ↦ ?_⟩
  have hh_le : h ≤ h₀ := hh_le'.trans (min_le_left _ _)
  have hh_erg : h ≤ h₀_erg := hh_le'.trans (min_le_right _ _)
  have hh_le1 : h ≤ 1 := hh_le'.trans hh₀'_lt1.le
  obtain ⟨μ_h, hμ_prob, hμ_inv, hμ_uniq, hWμ, hφ_exp⟩ := hexp hh_pos hh_le
  obtain ⟨μ_h', hμ'_prob, hμ'_inv, _, _, _, herg⟩ := herg_all hh_pos hh_erg
  have hμ_eq : μ_h' = μ_h := hμ_uniq μ_h' hμ'_prob hμ'_inv
  rw [hμ_eq] at herg
  have hW_muh : Integrable (fun z : RegimeState d m ↦ 1 + lyapunovQuad a b c z.1) μ_h := by
    simpa only [← lyapunovW_apply] using hWμ
  have hobs_unif : ∀ {φ : RegimeState d m → ℝ},
      InLInfV (lyapunovQuad a b c) φ → normLInfV (lyapunovQuad a b c) φ ≤ 1 →
      |∫ z, φ z ∂(targetMeasure U α) - ∫ z, φ z ∂μ_h| ≤ C_base * h ^ 2 := by
    intro φ hφ hφ_norm
    obtain ⟨_, _, hexp_bd⟩ := hφ_exp hφ
    let Ψ := discretePoissonSol (sebesKernel U Q hQm lam φ_rot h) μ_h h φ
    have hΨ_m : Measurable Ψ :=
      measurable_discretePoissonSol ha hb hdisc hh_pos hγerg_pos herg hφ
    have hΨ_in : InLInfV (lyapunovQuad a b c) Ψ :=
      inLInfV_discretePoissonSol ha hb hdisc hh_pos hKerg_pos hγerg_pos herg hφ
    have hΨ_unif : normLInfV (lyapunovQuad a b c) Ψ ≤ K_P * normLInfV (lyapunovQuad a b c) φ :=
      (normLInfV_discretePoissonSol_le_uniform
        ha hb hdisc hh_pos hh_le1 hKerg_pos hγerg_pos herg hφ).trans_eq
        (by dsimp only [K_P]; field_simp [hγerg_pos.ne']; ring)
    have hΨ_bd : ∀ z, |Ψ z| ≤ K_P * lyapunovW a b c z.1 := fun z ↦ by
      have h1 := abs_apply_le_normLInfV_mul hV0 hΨ_in z
      have h2 : normLInfV (lyapunovQuad a b c) Ψ ≤ K_P :=
        hΨ_unif.trans (mul_le_of_le_one_right hKP_pos.le hφ_norm)
      have hWpos := (lyapunovW_pos ha hb hdisc z.1).le
      rw [← lyapunovW_apply] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hWpos)
    have hpair_bd : |statePairing Ψ (opSStar_cal U Q φ_rot lam (boltzmannDensity U α))| ≤
        K_P * C_scal :=
      abs_statePairing_le_of_le_lyapunovW ha hb hdisc hKP_pos.le hΨ_m hΨ_bd hScal_in hScal_meas
    have hexp_bd1 : |(∫ z, φ z ∂(targetMeasure U α) - ∫ z, φ z ∂μ_h) -
        h ^ 2 * statePairing Ψ (opSStar_cal U Q φ_rot lam (boltzmannDensity U α))| ≤
        C_exp * h ^ 3 :=
      hexp_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hCexp_pos.le hφ_norm) (by positivity))
    have hh3_le_h2 : h ^ 3 ≤ h ^ 2 := by
      have hh2_nn : 0 ≤ h ^ 2 := sq_nonneg h
      nlinarith
    calc |∫ z, φ z ∂(targetMeasure U α) - ∫ z, φ z ∂μ_h|
        ≤ |(∫ z, φ z ∂(targetMeasure U α) - ∫ z, φ z ∂μ_h) -
              h ^ 2 * statePairing Ψ (opSStar_cal U Q φ_rot lam (boltzmannDensity U α))| +
            |h ^ 2 * statePairing Ψ (opSStar_cal U Q φ_rot lam (boltzmannDensity U α))| := by
          have htri := abs_add_le
            ((∫ z, φ z ∂(targetMeasure U α) - ∫ z, φ z ∂μ_h) -
              h ^ 2 * statePairing Ψ (opSStar_cal U Q φ_rot lam (boltzmannDensity U α)))
            (h ^ 2 * statePairing Ψ (opSStar_cal U Q φ_rot lam (boltzmannDensity U α)))
          rwa [sub_add_cancel] at htri
      _ ≤ C_exp * h ^ 3 + h ^ 2 * (K_P * C_scal) := by
          refine add_le_add hexp_bd1 ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
          exact mul_le_mul_of_nonneg_left hpair_bd (sq_nonneg h)
      _ ≤ C_exp * h ^ 2 + h ^ 2 * (K_P * C_scal) :=
          add_le_add (mul_le_mul_of_nonneg_left hh3_le_h2 hCexp_pos.le) le_rfl
      _ = C_base * h ^ 2 := by dsimp only [C_base]; ring
  have hwTV_base :
      weightedTVDistV (lyapunovQuad a b c) (targetMeasure U α) μ_h ≤ C_base * h ^ 2 := by
    rw [weightedTVDistV_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨φ, hφ, hφ_norm, rfl⟩
    exact hobs_unif hφ hφ_norm
  have hwTV : weightedTVDistV (lyapunovQuad a b c) (targetMeasure U α) μ_h ≤ C * h ^ 2 :=
    hwTV_base.trans (mul_le_mul_of_nonneg_right hCbase_le_C (sq_nonneg h))
  have hTV : tvDistNorm (targetMeasure U α) μ_h ≤ C * h ^ 2 :=
    (tvDistNorm_le_weightedTVDistV hV0 hW_targ hW_muh).trans hwTV
  have hBL : boundedLipschitzDist (targetMeasure U α) μ_h ≤ C * h ^ 2 :=
    (boundedLipschitzDist_le_weightedTVDistV hV0 hW_targ hW_muh).trans hwTV
  refine ⟨μ_h, hμ_prob, hμ_inv, hwTV, hTV, hBL, ?_⟩
  have hOpensReg : @OpensMeasurableSpace (RegimeState d m)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
    @OpensMeasurableSpace.mk (RegimeState d m) PseudoMetricSpace.toUniformSpace.toTopologicalSpace _
      (MeasurableSpace.generateFrom_le fun s hs ↦ by
        have hdecomp : s = ⋃ i : Fin m, ((fun p : PhaseSpace d ↦ (p, i)) ⁻¹' s) ×ˢ {i} := by
          ext ⟨p, j⟩; simp
        rw [hdecomp]
        refine MeasurableSet.iUnion fun i ↦ ?_
        have hslice_open : IsOpen ((fun p : PhaseSpace d ↦ (p, i)) ⁻¹' s) :=
          Metric.isOpen_iff.mpr fun p hp ↦ by
            obtain ⟨ε, hε, hball⟩ := (@Metric.isOpen_iff (RegimeState d m) _ _).mp hs (p, i) hp
            refine ⟨ε, hε, fun q hq ↦ hball ?_⟩
            rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact Metric.mem_ball.mp hq
        exact hslice_open.measurableSet.prod (MeasurableSet.singleton i))
  have hmom_targ : TauCeti.HasFiniteMoment 1 (targetMeasure U α) :=
    hasFiniteMoment_one_of_integrable_lyapunovW ha hb hdisc
      (integrable_lyapunovW_targetMeasure h3 hZ_pos hα)
  have hmom_muh : TauCeti.HasFiniteMoment 1 μ_h :=
    hasFiniteMoment_one_of_integrable_lyapunovW ha hb hdisc hWμ
  rw [@TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero (RegimeState d m)
    _ _ _ _ hOpensReg _ _ _ _ hmom_targ hmom_muh z₀]
  refine iSup₂_le fun f hf ↦ iSup_le fun hfz₀ ↦ ENNReal.ofReal_le_ofReal ?_
  have hf_meas : Measurable f := measurable_of_lipschitzWith_regimeState hf
  have hf_bd : ∀ z : RegimeState d m, |f z| ≤ M_lip * (1 + lyapunovQuad a b c z.1) := by
    intro z
    rw [← sub_zero (f z), ← hfz₀, ← Real.dist_eq]
    have hdist_le : dist (f z) (f z₀) ≤ dist z z₀ := by
      simpa only [NNReal.coe_one, one_mul] using hf.dist_le_mul z z₀
    have hz_dist : dist z z₀ ≤ M_lip * (1 + lyapunovQuad a b c z.1) := by
      rw [Prod.dist_eq, max_le_iff]
      refine ⟨?_, ?_⟩
      · rw [dist_zero_right]
        exact (hKW z.1).trans (mul_le_mul_of_nonneg_right (le_max_left K_W D_fin)
          (lyapunovW_pos ha hb hdisc z.1).le)
      · rw [dist_comm]
        exact (hD_le z.2).trans (by
          have hW1 : 1 ≤ lyapunovW a b c z.1 := one_le_lyapunovW ha hb hdisc z.1
          calc D_fin ≤ M_lip := le_max_right K_W D_fin
            _ = M_lip * 1 := (mul_one M_lip).symm
            _ ≤ M_lip * lyapunovW a b c z.1 :=
              mul_le_mul_of_nonneg_left hW1 hMlip_pos.le)
    exact hdist_le.trans hz_dist
  have hMlip_ne : M_lip ≠ 0 := hMlip_pos.ne'
  let g : RegimeState d m → ℝ := M_lip⁻¹ • f
  have hg_meas : Measurable g := hf_meas.const_smul M_lip⁻¹
  have hg_bd : ∀ z : RegimeState d m, |g z| ≤ 1 * (1 + lyapunovQuad a b c z.1) := by
    intro z
    simp only [g, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hMlip_pos),
      one_mul]
    rw [inv_mul_le_iff₀ hMlip_pos]
    exact hf_bd z
  obtain ⟨hg_in, hg_norm⟩ := inLInfV_and_normLInfV_le_of_forall hV0 hg_meas zero_le_one hg_bd
  have hg_exp : |∫ z, g z ∂(targetMeasure U α) - ∫ z, g z ∂μ_h| ≤ C_base * h ^ 2 :=
    hobs_unif hg_in hg_norm
  have hint_g : ∫ z, f z ∂(targetMeasure U α) - ∫ z, f z ∂μ_h =
      M_lip * (∫ z, g z ∂(targetMeasure U α) - ∫ z, g z ∂μ_h) := by
    simp only [g, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hMlip_ne, one_mul]
  rw [hint_g]
  calc M_lip * (∫ z, g z ∂(targetMeasure U α) - ∫ z, g z ∂μ_h)
      ≤ M_lip * |∫ z, g z ∂(targetMeasure U α) - ∫ z, g z ∂μ_h| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hMlip_pos.le
    _ ≤ M_lip * (C_base * h ^ 2) := mul_le_mul_of_nonneg_left hg_exp hMlip_pos.le
    _ ≤ max 1 M_lip * (C_base * h ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right 1 M_lip) (by positivity)
    _ = C * h ^ 2 := by dsimp only [C]; ring

end ErrorExpansion

end Papers.arxiv_2606_13234
