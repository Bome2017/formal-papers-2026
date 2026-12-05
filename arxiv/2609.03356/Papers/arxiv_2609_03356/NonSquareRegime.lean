module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Robert W. Heath,
   "Finite-SNR Closed Form for the Square Marčenko-Pastur MIMO Capacity", arXiv:2609.03356 (v1),
   https://arxiv.org/abs/2609.03356v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03356.WaterfillingModel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# Solvability of the Non-Square Marčenko–Pastur MIMO Capacity Regime

This module formalizes Subsection III-C of `arXiv:2609.03356v1`:
reciprocity of the Marčenko–Pastur edges, density, waterfilling cutoff, power-constraint integral,
and capacity integrals under transmitter–receiver swap $\beta \mapsto 1/\beta$; exact evaluation
of the zeroth, inverse, and logarithmic moments of the Marčenko–Pastur law on
$[a(\beta), b(\beta)]$ for $0 < \beta < 1$; and the high-SNR closed form of the full-CSIT capacity
for every non-square aspect ratio $\beta \ne 1$, together with existence of a finite full-support
SNR threshold.

All results are proved from first principles under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_03356.mpLowerEdge_reciprocity`,
  `Papers.arxiv_2609_03356.mpUpperEdge_reciprocity`,
  `Papers.arxiv_2609_03356.mpDensity_reciprocity`,
  `Papers.arxiv_2609_03356.waterfillCutoff_reciprocity`: scaling identities under
  $\beta \mapsto 1/\beta$.
* `Papers.arxiv_2609_03356.mpPowerConstraintIntegral_reciprocity`,
  `Papers.arxiv_2609_03356.mpWaterfillCapacityIntegral_reciprocity`,
  `Papers.arxiv_2609_03356.mpWaterfillCapacityPosPart_reciprocity`: general finite-SNR
  transmitter–receiver reciprocity $\mathcal{C}(\beta, \mathsf{SNR}) =
  \beta\,\mathcal{C}(1/\beta, \mathsf{SNR})$.
* `Papers.arxiv_2609_03356.integral_mpDensity_Icc_of_lt_one`,
  `Papers.arxiv_2609_03356.integral_inv_mul_mpDensity_Icc_of_lt_one`,
  `Papers.arxiv_2609_03356.integral_log_mul_mpDensity_Icc_of_lt_one`: total mass, inverse first
  moment $(1 - \beta)^{-1}$, and logarithmic moment
  $\frac{1 - \beta}{\beta}\log\frac{1}{1 - \beta} - 1$ on $[a(\beta), b(\beta)]$ for
  $0 < \beta < 1$.
* `Papers.arxiv_2609_03356.nonSquareHighSNRCapacity`,
  `Papers.arxiv_2609_03356.nonSquareHighSNRCapacity_reciprocity`,
  `Papers.arxiv_2609_03356.mpPowerConstraintIntegral_fullSupport_of_lt_one`,
  `Papers.arxiv_2609_03356.mpWaterfillCapacityIntegral_fullSupport_of_lt_one`,
  `Papers.arxiv_2609_03356.mpWaterfillCapacityPosPart_fullSupport_of_lt_one`,
  `Papers.arxiv_2609_03356.mpPowerConstraintIntegral_fullSupport_of_one_lt`,
  `Papers.arxiv_2609_03356.mpWaterfillCapacityIntegral_fullSupport_of_one_lt`,
  `Papers.arxiv_2609_03356.mpWaterfillCapacityPosPart_fullSupport_of_one_lt`,
  `Papers.arxiv_2609_03356.exists_snr_fullSupport_of_ne_one`: closed-form high-SNR capacity for
  $\beta < 1$ and $\beta > 1$ (deduced by reciprocity) and finite full-support SNR threshold.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.03356v1`):
  - Section III-C, Equation `\label{eq:recip}`:
    `mpLowerEdge_reciprocity`, `mpUpperEdge_reciprocity`, `mpDensity_reciprocity`,
    `waterfillCutoff_reciprocity`, `mpPowerConstraintIntegral_reciprocity`,
    `mpWaterfillCapacityIntegral_reciprocity`, `mpWaterfillCapacityPosPart_reciprocity`.
  - Section III-C, Equation `\label{eq:thm35}`:
    `integral_mpDensity_Icc_of_lt_one`, `integral_inv_mul_mpDensity_Icc_of_lt_one`,
    `integral_log_mul_mpDensity_Icc_of_lt_one`, `nonSquareHighSNRCapacity`,
    `nonSquareHighSNRCapacity_def`, `nonSquareHighSNRCapacity_of_lt_one`,
    `nonSquareHighSNRCapacity_of_one_lt`, `nonSquareHighSNRCapacity_reciprocity`,
    `mpPowerConstraintIntegral_fullSupport_of_lt_one`,
    `mpWaterfillCapacityIntegral_fullSupport_of_lt_one`,
    `mpWaterfillCapacityPosPart_fullSupport_of_lt_one`,
    `mpPowerConstraintIntegral_fullSupport_of_one_lt`,
    `mpWaterfillCapacityIntegral_fullSupport_of_one_lt`,
    `mpWaterfillCapacityPosPart_fullSupport_of_one_lt`, `exists_snr_fullSupport_of_ne_one`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_03356

/-! ### Finite-SNR Reciprocity under Transmitter–Receiver Swap -/

section Reciprocity

/-- Scaling reciprocity of the Marčenko–Pastur lower support edge:
$a(\beta) = \beta\,a(1/\beta)$ for $\beta > 0$. -/
theorem mpLowerEdge_reciprocity {β : ℝ} (hβ : 0 < β) :
    mpLowerEdge β = β * mpLowerEdge (1 / β) := by
  rw [mpLowerEdge_def, mpLowerEdge_def, one_div, Real.sqrt_inv]
  have hsqrt : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hsq : √β ^ 2 = β := Real.sq_sqrt hβ.le
  field_simp [hsqrt]
  rw [hsq]
  ring

/-- Scaling reciprocity of the Marčenko–Pastur upper support edge:
$b(\beta) = \beta\,b(1/\beta)$ for $\beta > 0$. -/
theorem mpUpperEdge_reciprocity {β : ℝ} (hβ : 0 < β) :
    mpUpperEdge β = β * mpUpperEdge (1 / β) := by
  rw [mpUpperEdge_def, mpUpperEdge_def, one_div, Real.sqrt_inv]
  have hsqrt : √β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hsq : √β ^ 2 = β := Real.sq_sqrt hβ.le
  field_simp [hsqrt]
  rw [hsq]
  ring

/-- Scaling reciprocity of the Marčenko–Pastur spectral density:
$f_\beta(\beta \lambda)\,\beta = \beta^{-1} f_{1/\beta}(\lambda)$ for $\beta > 0$ and
$\lambda \in \mathbb{R}$. -/
theorem mpDensity_reciprocity {β : ℝ} (hβ : 0 < β) (l : ℝ) :
    mpDensity β (β * l) * β = (1 / β) * mpDensity (1 / β) l := by
  have hβ_inv : 0 < 1 / β := one_div_pos.mpr hβ
  rw [mpDensity_def hβ, mpDensity_def hβ_inv, mpLowerEdge_reciprocity hβ,
    mpUpperEdge_reciprocity hβ]
  have hrad : (β * l - β * mpLowerEdge (1 / β)) * (β * mpUpperEdge (1 / β) - β * l) =
      β ^ 2 * ((l - mpLowerEdge (1 / β)) * (mpUpperEdge (1 / β) - l)) := by
    ring
  rw [hrad, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
  by_cases hl : l = 0
  · subst hl
    simp
  · field_simp [hβ.ne', Real.pi_ne_zero, hl]

/-- Scaling reciprocity of the waterfilling cutoff eigenvalue:
$\lambda_{\mathrm{cut}}(\beta, \mathsf{SNR}, \nu) =
  \beta\,\lambda_{\mathrm{cut}}(1/\beta, \mathsf{SNR}, \nu / \beta)$ for $\beta > 0$. -/
theorem waterfillCutoff_reciprocity {β : ℝ} (hβ : 0 < β) (snr ν : ℝ) :
    waterfillCutoff β snr ν = β * waterfillCutoff (1 / β) snr (ν / β) := by
  rw [waterfillCutoff_def, waterfillCutoff_def]
  by_cases hsnr : snr = 0
  · simp [hsnr]
  · by_cases hν : ν = 0
    · simp [hν]
    · field_simp [hβ.ne', hsnr, hν]

/-- Finite-SNR reciprocity of the Marčenko–Pastur total-power constraint functional under
transmitter–receiver swap $(\beta, \nu) \mapsto (1/\beta, \nu/\beta)$. -/
theorem mpPowerConstraintIntegral_reciprocity {β snr ν : ℝ} (hβ : 0 < β) (hsnr : 0 < snr)
    (hν : 0 < ν) :
    mpPowerConstraintIntegral β snr ν = mpPowerConstraintIntegral (1 / β) snr (ν / β) := by
  rw [mpPowerConstraintIntegral_def, mpPowerConstraintIntegral_def, mpLowerEdge_reciprocity hβ,
    mpUpperEdge_reciprocity hβ, waterfillCutoff_reciprocity hβ snr ν,
    ← mul_max_of_nonneg _ _ hβ.le, ← intervalIntegral.mul_integral_comp_mul_left,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun l hl ↦ ?_
  have hcut_pos : 0 < waterfillCutoff (1 / β) snr (ν / β) :=
    waterfillCutoff_pos (one_div_pos.mpr hβ) hsnr (div_pos hν hβ)
  have hl_pos : 0 < l := by
    have hmin_pos :
        0 < min (max (mpLowerEdge (1 / β)) (waterfillCutoff (1 / β) snr (ν / β)))
          (mpUpperEdge (1 / β)) :=
      lt_min (lt_of_lt_of_le hcut_pos (le_max_right _ _)) (marchenkoPasturUpperEdge_pos (1 / β))
    exact hmin_pos.trans_le hl.1
  have hdens := mpDensity_reciprocity hβ l
  have h1 : β * ((ν - β / (snr * (β * l))) * mpDensity β (β * l)) =
      (ν - β / (snr * (β * l))) * (mpDensity β (β * l) * β) := by
    ring
  rw [h1, hdens]
  field_simp [hβ.ne', hsnr.ne', hl_pos.ne']

/-- Finite-SNR reciprocity of the truncated-support full-CSIT capacity functional:
$\mathcal{C}(\beta, \mathsf{SNR}, \nu) = \beta\,\mathcal{C}(1/\beta, \mathsf{SNR}, \nu/\beta)$
for all $\beta > 0$, $\mathsf{SNR} > 0$, and $\nu > 0$. -/
theorem mpWaterfillCapacityIntegral_reciprocity {β snr ν : ℝ} (hβ : 0 < β) (hsnr : 0 < snr)
    (hν : 0 < ν) :
    mpWaterfillCapacityIntegral β snr ν =
      β * mpWaterfillCapacityIntegral (1 / β) snr (ν / β) := by
  rw [mpWaterfillCapacityIntegral_def, mpWaterfillCapacityIntegral_def,
    mpLowerEdge_reciprocity hβ, mpUpperEdge_reciprocity hβ, waterfillCutoff_reciprocity hβ snr ν,
    ← mul_max_of_nonneg _ _ hβ.le, ← intervalIntegral.mul_integral_comp_mul_left,
    ← intervalIntegral.integral_const_mul]
  have hcoeff : ∀ l : ℝ, (ν * snr / β) * (β * l) = ((ν / β) * snr / (1 / β)) * l := fun l ↦ by
    field_simp [hβ.ne', hsnr.ne', hν.ne']
  have hinner :
      ∫ l in max (mpLowerEdge (1 / β)) (waterfillCutoff (1 / β) snr (ν / β))..mpUpperEdge (1 / β),
        β * (Real.log ((ν * snr / β) * (β * l)) * mpDensity β (β * l)) =
      ∫ l in max (mpLowerEdge (1 / β)) (waterfillCutoff (1 / β) snr (ν / β))..mpUpperEdge (1 / β),
        (1 / β) * (Real.log (((ν / β) * snr / (1 / β)) * l) * mpDensity (1 / β) l) := by
    refine intervalIntegral.integral_congr fun l _ ↦ ?_
    rw [hcoeff l]
    calc β * (Real.log (((ν / β) * snr / (1 / β)) * l) * mpDensity β (β * l))
        = Real.log (((ν / β) * snr / (1 / β)) * l) * (mpDensity β (β * l) * β) := by ring
      _ = (1 / β) * (Real.log (((ν / β) * snr / (1 / β)) * l) * mpDensity (1 / β) l) := by
          rw [mpDensity_reciprocity hβ l]; ring
  rw [hinner, intervalIntegral.integral_const_mul]

/-- Finite-SNR reciprocity of the positive-part full-CSIT capacity functional:
$\mathcal{C}^+(\beta, \mathsf{SNR}, \nu) =
  \beta\,\mathcal{C}^+(1/\beta, \mathsf{SNR}, \nu/\beta)$
for all $\beta > 0$, $\mathsf{SNR} > 0$, and $\nu > 0$. -/
theorem mpWaterfillCapacityPosPart_reciprocity {β snr ν : ℝ} (hβ : 0 < β) (hsnr : 0 < snr)
    (hν : 0 < ν) :
    mpWaterfillCapacityPosPart β snr ν = β * mpWaterfillCapacityPosPart (1 / β) snr (ν / β) := by
  rw [mpWaterfillCapacityPosPart_def, mpWaterfillCapacityPosPart_def, mpLowerEdge_reciprocity hβ,
    mpUpperEdge_reciprocity hβ, ← intervalIntegral.mul_integral_comp_mul_left,
    ← intervalIntegral.integral_const_mul]
  have hcoeff : ∀ l : ℝ, (ν * snr / β) * (β * l) = ((ν / β) * snr / (1 / β)) * l := fun l ↦ by
    field_simp [hβ.ne', hsnr.ne', hν.ne']
  have hinner :
      ∫ l in mpLowerEdge (1 / β)..mpUpperEdge (1 / β),
        β * (max (Real.log ((ν * snr / β) * (β * l))) 0 * mpDensity β (β * l)) =
      ∫ l in mpLowerEdge (1 / β)..mpUpperEdge (1 / β),
        (1 / β) * (max (Real.log (((ν / β) * snr / (1 / β)) * l)) 0 * mpDensity (1 / β) l) := by
    refine intervalIntegral.integral_congr fun l _ ↦ ?_
    rw [hcoeff l]
    calc β * (max (Real.log (((ν / β) * snr / (1 / β)) * l)) 0 * mpDensity β (β * l))
        = max (Real.log (((ν / β) * snr / (1 / β)) * l)) 0 * (mpDensity β (β * l) * β) := by ring
      _ = (1 / β) *
            (max (Real.log (((ν / β) * snr / (1 / β)) * l)) 0 * mpDensity (1 / β) l) := by
          rw [mpDensity_reciprocity hβ l]; ring
  rw [hinner, intervalIntegral.integral_const_mul]

end Reciprocity

/-! ### Marčenko–Pastur Moments on $[a(\beta), b(\beta)]$ for $0 < \beta < 1$ -/

section Moments

private lemma continuousOn_mpDensity_Icc {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    ContinuousOn (mpDensity β) (Icc (mpLowerEdge β) (mpUpperEdge β)) := by
  have ha : 0 < mpLowerEdge β := (mpLowerEdge_pos_iff hβ0).mpr hβ1
  have heq : EqOn (mpDensity β)
      (fun l ↦ √((l - mpLowerEdge β) * (mpUpperEdge β - l)) / (2 * π * β * l))
      (Icc (mpLowerEdge β) (mpUpperEdge β)) := fun l _ ↦ mpDensity_def hβ0 l
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.div ?_ ?_ ?_
  · exact (((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub continuousOn_id)).sqrt)
  · exact continuousOn_const.mul continuousOn_id
  · intro l hl
    have hl0 : 0 < l := ha.trans_le hl.1
    positivity

private lemma integral_marchenkoPasturMeasure_eq_intervalIntegral_of_lt_one {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (g : ℝ → ℝ) :
    ∫ x, g x ∂marchenkoPasturMeasure β =
      ∫ l in mpLowerEdge β..mpUpperEdge β, g l * mpDensity β l := by
  let y : ℝ≥0 := ⟨β, hβ0.le⟩
  have hy0 : 0 < y := by exact_mod_cast hβ0
  have hy1 : y ≤ 1 := by exact_mod_cast hβ1.le
  rw [marchenkoPasturMeasure_eq_marchenkoPastur hβ0.le,
    marchenkoPastur_eq_withDensity_mpDensity_of_le_one hy0 hy1]
  have hy_eq : (y : ℝ) = β := rfl
  rw [hy_eq]
  have hmeas : Measurable (fun x ↦ ENNReal.ofReal (mpDensity β x)) :=
    (measurable_mpDensity β).ennreal_ofReal
  have hlt : ∀ᵐ x ∂volume, ENNReal.ofReal (mpDensity β x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hmul : (fun x ↦ (ENNReal.ofReal (mpDensity β x)).toReal • g x) =
      fun x ↦ g x * mpDensity β x := by
    ext x
    rw [ENNReal.toReal_ofReal (mpDensity_nonneg β x), smul_eq_mul, mul_comm]
  rw [hmul, intervalIntegral.integral_of_le (mpLowerEdge_le_mpUpperEdge β)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hnotIoo : x ∉ Ioo (mpLowerEdge β) (mpUpperEdge β) := fun hmem ↦ hx ⟨hmem.1, hmem.2.le⟩
  have hzero : mpDensity β x = 0 := marchenkoPasturDensity_of_notMem_Ioo hnotIoo
  rw [hzero, mul_zero]

private lemma ae_mem_Icc_marchenkoPasturMeasure_of_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᵐ x ∂marchenkoPasturMeasure β, x ∈ Icc (mpLowerEdge β) (mpUpperEdge β) := by
  let y : ℝ≥0 := ⟨β, hβ0.le⟩
  have hy0 : 0 < y := by exact_mod_cast hβ0
  have hy1 : y ≤ 1 := by exact_mod_cast hβ1.le
  rw [marchenkoPasturMeasure_eq_marchenkoPastur hβ0.le,
    marchenkoPastur_eq_withDensity_mpDensity_of_le_one hy0 hy1, ae_iff]
  change (volume.withDensity fun x ↦ ENNReal.ofReal (mpDensity β x))
    (Icc (mpLowerEdge β) (mpUpperEdge β))ᶜ = 0
  rw [withDensity_apply _ measurableSet_Icc.compl]
  have hzero : ∀ x ∈ (Icc (mpLowerEdge β) (mpUpperEdge β))ᶜ,
      ENNReal.ofReal (mpDensity β x) = 0 := fun x hx ↦ by
    rw [mpDensity_eq_zero_of_notMem_Icc hx, ENNReal.ofReal_zero]
  rw [setLIntegral_eq_zero measurableSet_Icc.compl hzero]

/-- For $0 < \beta < 1$, the Marčenko–Pastur density has unit total mass on
$[a(\beta), b(\beta)]$: $\int_{a(\beta)}^{b(\beta)} f_\beta(\lambda)\,d\lambda = 1$. -/
theorem integral_mpDensity_Icc_of_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫ l in mpLowerEdge β..mpUpperEdge β, mpDensity β l = 1 := by
  rw [intervalIntegral.integral_of_le (mpLowerEdge_le_mpUpperEdge β)]
  have hset : ∫ l in Ioc (mpLowerEdge β) (mpUpperEdge β), mpDensity β l =
      ∫ l, mpDensity β l := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnotIoo : x ∉ Ioo (mpLowerEdge β) (mpUpperEdge β) := fun hmem ↦ hx ⟨hmem.1, hmem.2.le⟩
    exact marchenkoPasturDensity_of_notMem_Ioo hnotIoo
  rw [hset, integral_marchenkoPasturDensity hβ0, min_eq_left]
  exact one_le_inv₀ hβ0 |>.mpr hβ1.le

/-- For $0 < \beta < 1$, the inverse first moment of the Marčenko–Pastur density on
$[a(\beta), b(\beta)]$ equals $(1 - \beta)^{-1}$:
$\int_{a(\beta)}^{b(\beta)} \lambda^{-1} f_\beta(\lambda)\,d\lambda = (1 - \beta)^{-1}$. -/
theorem integral_inv_mul_mpDensity_Icc_of_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫ l in mpLowerEdge β..mpUpperEdge β, l⁻¹ * mpDensity β l = (1 - β)⁻¹ := by
  rw [← integral_marchenkoPasturMeasure_eq_intervalIntegral_of_lt_one hβ0 hβ1 (fun l ↦ l⁻¹),
    marchenkoPasturMeasure_eq_marchenkoPastur hβ0.le]
  let y : ℝ≥0 := ⟨β, hβ0.le⟩
  have hy1 : y < 1 := by exact_mod_cast hβ1
  exact integral_inv_marchenkoPastur hy1

private lemma tendsto_sqrt_mul_sq_add_one_div_sqrt (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun x : ℝ ↦ √(x * c ^ 2 + 1) / √x) atTop (𝓝 c) := by
  have h1 : Tendsto (fun x : ℝ ↦ √(c ^ 2 + x⁻¹)) atTop (𝓝 √(c ^ 2 + 0)) :=
    (tendsto_const_nhds.add tendsto_inv_atTop_zero).sqrt
  rw [add_zero, Real.sqrt_sq hc] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.sqrt_div (by positivity), add_div, mul_div_cancel_left₀ _ hx.ne', one_div]

private lemma tendsto_tulinoVerduAux_div_four_mul {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun x : ℝ ↦ tulinoVerduAux x γ / (4 * x)) atTop (𝓝 1) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hsqrtγ : 1 < √γ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hγ
  have hA : Tendsto (fun x : ℝ ↦ √(x * (1 + √γ) ^ 2 + 1) / √x) atTop (𝓝 (1 + √γ)) :=
    tendsto_sqrt_mul_sq_add_one_div_sqrt (1 + √γ) (by positivity)
  have hB : Tendsto (fun x : ℝ ↦ √(x * (1 - √γ) ^ 2 + 1) / √x) atTop (𝓝 (√γ - 1)) := by
    have hsq : (1 - √γ) ^ 2 = (√γ - 1) ^ 2 := by ring
    simpa only [hsq] using
      tendsto_sqrt_mul_sq_add_one_div_sqrt (√γ - 1) (sub_nonneg.mpr hsqrtγ.le)
  have hdiff : Tendsto (fun x : ℝ ↦
      (√(x * (1 + √γ) ^ 2 + 1) / √x - √(x * (1 - √γ) ^ 2 + 1) / √x) ^ 2 / 4)
      atTop (𝓝 (((1 + √γ) - (√γ - 1)) ^ 2 / 4)) :=
    ((hA.sub hB).pow 2).div_const 4
  have hlim : ((1 + √γ) - (√γ - 1)) ^ 2 / 4 = 1 := by ring
  rw [hlim] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [tulinoVerduAux_def, ← sub_div, div_pow, Real.sq_sqrt hx.le, div_div, mul_comm x 4]

private lemma tendsto_sub_tulinoVerduAux_div_four {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun x : ℝ ↦ x - tulinoVerduAux x γ / 4) atTop (𝓝 ((γ - 1)⁻¹)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hsqrtγ : 1 < √γ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hγ
  have hsqγ : √γ ^ 2 = γ := Real.sq_sqrt hγ0.le
  have hA : Tendsto (fun x : ℝ ↦ √(x * (1 + √γ) ^ 2 + 1) / √x) atTop (𝓝 (1 + √γ)) :=
    tendsto_sqrt_mul_sq_add_one_div_sqrt (1 + √γ) (by positivity)
  have hB : Tendsto (fun x : ℝ ↦ √(x * (1 - √γ) ^ 2 + 1) / √x) atTop (𝓝 (√γ - 1)) := by
    have hsq : (1 - √γ) ^ 2 = (√γ - 1) ^ 2 := by ring
    simpa only [hsq] using
      tendsto_sqrt_mul_sq_add_one_div_sqrt (√γ - 1) (sub_nonneg.mpr hsqrtγ.le)
  have hnum : Tendsto (fun x : ℝ ↦ 2 * (γ + 1) + x⁻¹) atTop (𝓝 (2 * (γ + 1) + 0)) :=
    tendsto_const_nhds.add tendsto_inv_atTop_zero
  rw [add_zero] at hnum
  have hden : Tendsto (fun x : ℝ ↦
      (√(x * (1 + √γ) ^ 2 + 1) / √x) * (√(x * (1 - √γ) ^ 2 + 1) / √x) + (γ - 1))
      atTop (𝓝 ((1 + √γ) * (√γ - 1) + (γ - 1))) :=
    (hA.mul hB).add tendsto_const_nhds
  have hden_val : (1 + √γ) * (√γ - 1) + (γ - 1) = 2 * (γ - 1) := by
    nlinarith [hsqγ]
  rw [hden_val] at hden
  have hden_ne : 2 * (γ - 1) ≠ 0 := by linarith
  have hquot : Tendsto (fun x : ℝ ↦
      ((2 * (γ + 1) + x⁻¹) /
        ((√(x * (1 + √γ) ^ 2 + 1) / √x) * (√(x * (1 - √γ) ^ 2 + 1) / √x) + (γ - 1)) - 1) / 2)
      atTop (𝓝 (((2 * (γ + 1)) / (2 * (γ - 1)) - 1) / 2)) :=
    ((hnum.div hden hden_ne).sub tendsto_const_nhds).div_const 2
  have hlim : ((2 * (γ + 1)) / (2 * (γ - 1)) - 1) / 2 = (γ - 1)⁻¹ := by
    have hne : γ - 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  set A := √(x * (1 + √γ) ^ 2 + 1)
  set B := √(x * (1 - √γ) ^ 2 + 1)
  have hApos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hBpos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hA2 : A ^ 2 = x * (1 + √γ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hB2 : B ^ 2 = x * (1 - √γ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hsum_sq : (1 + √γ) ^ 2 + (1 - √γ) ^ 2 = 2 * (γ + 1) := by
    nlinarith [hsqγ]
  have hprod_sq : (1 + √γ) ^ 2 * (1 - √γ) ^ 2 = (γ - 1) ^ 2 := by
    have h1 : (1 + √γ) * (1 - √γ) = 1 - γ := by nlinarith [hsqγ]
    calc (1 + √γ) ^ 2 * (1 - √γ) ^ 2
        = ((1 + √γ) * (1 - √γ)) ^ 2 := by ring
      _ = (1 - γ) ^ 2 := by rw [h1]
      _ = (γ - 1) ^ 2 := by ring
  have hAB_diff : (A * B) ^ 2 - (x * (γ - 1)) ^ 2 = 2 * x * (γ + 1) + 1 := by
    calc (A * B) ^ 2 - (x * (γ - 1)) ^ 2
        = A ^ 2 * B ^ 2 - x ^ 2 * (γ - 1) ^ 2 := by ring
      _ = (x * (1 + √γ) ^ 2 + 1) * (x * (1 - √γ) ^ 2 + 1) - x ^ 2 * (γ - 1) ^ 2 := by
          rw [hA2, hB2]
      _ = x ^ 2 * ((1 + √γ) ^ 2 * (1 - √γ) ^ 2) +
            x * ((1 + √γ) ^ 2 + (1 - √γ) ^ 2) + 1 - x ^ 2 * (γ - 1) ^ 2 := by ring
      _ = 2 * x * (γ + 1) + 1 := by rw [hprod_sq, hsum_sq]; ring
  have hden_pos : 0 < A * B + x * (γ - 1) := by
    have : 0 < γ - 1 := sub_pos.mpr hγ
    positivity
  have hAB_sub : A * B - x * (γ - 1) = (2 * x * (γ + 1) + 1) / (A * B + x * (γ - 1)) := by
    rw [eq_div_iff hden_pos.ne']
    linarith [hAB_diff]
  have hAB_div : (2 * (γ + 1) + x⁻¹) / ((A / √x) * (B / √x) + (γ - 1)) =
      (2 * x * (γ + 1) + 1) / (A * B + x * (γ - 1)) := by
    have hsqrt_x : √x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hsqx : √x ^ 2 = x := Real.sq_sqrt hx.le
    have hmul : (A / √x) * (B / √x) = (A * B) / x := by
      rw [div_mul_div_comm, ← sq, hsqx]
    rw [hmul]
    field_simp [hx.ne', hden_pos.ne']
  rw [tulinoVerduAux_def, hAB_div, ← hAB_sub]
  have hsub_eq : x - (A - B) ^ 2 / 4 = (A * B - x * (γ - 1) - 1) / 2 := by
    have hAB_expand : (A - B) ^ 2 = A ^ 2 + B ^ 2 - 2 * (A * B) := by ring
    rw [hAB_expand, hA2, hB2]
    nlinarith [hsum_sq]
  exact hsub_eq.symm

private lemma tendsto_tulinoVerduShannonRHS_sub_log {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun η : ℝ ↦
        γ * Real.log (1 + η / γ - tulinoVerduAux (η / γ) γ / 4) +
          Real.log (1 + η - tulinoVerduAux (η / γ) γ / 4) -
          (γ / (4 * η)) * tulinoVerduAux (η / γ) γ - Real.log η)
      atTop (𝓝 (γ * Real.log (γ / (γ - 1)) + Real.log (1 - γ⁻¹) - 1)) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hdiv : Tendsto (fun η : ℝ ↦ η / γ) atTop atTop :=
    tendsto_id.atTop_div_const hγ0
  have h1_arg : Tendsto (fun η : ℝ ↦ 1 + η / γ - tulinoVerduAux (η / γ) γ / 4)
      atTop (𝓝 (1 + (γ - 1)⁻¹)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_sub_tulinoVerduAux_div_four hγ).comp hdiv)
    refine h.congr fun η ↦ ?_
    simp only [Function.comp_apply]
    ring
  have h1_val : 1 + (γ - 1)⁻¹ = γ / (γ - 1) := by
    have hne : γ - 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [h1_val] at h1_arg
  have h1_pos : 0 < γ / (γ - 1) := div_pos hγ0 (sub_pos.mpr hγ)
  have hterm1 : Tendsto (fun η : ℝ ↦ γ * Real.log (1 + η / γ - tulinoVerduAux (η / γ) γ / 4))
      atTop (𝓝 (γ * Real.log (γ / (γ - 1)))) :=
    tendsto_const_nhds.mul ((Real.continuousAt_log h1_pos.ne').tendsto.comp h1_arg)
  have h3_base : Tendsto (fun η : ℝ ↦ (γ / (4 * η)) * tulinoVerduAux (η / γ) γ)
      atTop (𝓝 1) := by
    refine ((tendsto_tulinoVerduAux_div_four_mul hγ).comp hdiv).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    simp only [Function.comp_apply]
    field_simp [hγ0.ne', hη.ne']
  have h2_arg : Tendsto (fun η : ℝ ↦ (1 + η - tulinoVerduAux (η / γ) γ / 4) / η)
      atTop (𝓝 (1 - γ⁻¹)) := by
    have h := (tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 : ℝ)))).sub
      ((tendsto_const_nhds (x := γ⁻¹)).mul h3_base)
    have hval : (0 : ℝ) + 1 - γ⁻¹ * 1 = 1 - γ⁻¹ := by ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    field_simp [hγ0.ne', hη.ne']
  have h2_pos : 0 < 1 - γ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hγ)
  have hterm2 : Tendsto (fun η : ℝ ↦
      Real.log (1 + η - tulinoVerduAux (η / γ) γ / 4) - Real.log η)
      atTop (𝓝 (Real.log (1 - γ⁻¹))) := by
    refine ((Real.continuousAt_log h2_pos.ne').tendsto.comp h2_arg).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), h2_arg.eventually (Ioi_mem_nhds h2_pos)]
      with η hη hpos
    have hnum_pos : 0 < 1 + η - tulinoVerduAux (η / γ) γ / 4 :=
      (div_pos_iff_of_pos_right hη).mp hpos
    exact Real.log_div hnum_pos.ne' hη.ne'
  have hcomb := (hterm1.add hterm2).sub h3_base
  refine hcomb.congr fun η ↦ ?_
  ring

/-- For $0 < \beta < 1$, the logarithmic moment of the Marčenko–Pastur density on
$[a(\beta), b(\beta)]$ equals $\frac{1 - \beta}{\beta}\log\frac{1}{1 - \beta} - 1$:
$\int_{a(\beta)}^{b(\beta)} \log(\lambda)\,f_\beta(\lambda)\,d\lambda =
  \frac{1 - \beta}{\beta}\log\frac{1}{1 - \beta} - 1$. -/
theorem integral_log_mul_mpDensity_Icc_of_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫ l in mpLowerEdge β..mpUpperEdge β, Real.log l * mpDensity β l =
      ((1 - β) / β) * Real.log (1 / (1 - β)) - 1 := by
  rw [← integral_marchenkoPasturMeasure_eq_intervalIntegral_of_lt_one hβ0 hβ1 Real.log]
  let μ := marchenkoPasturMeasure β
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_marchenkoPasturMeasure hβ0.le
  have h_ae : ∀ᵐ x ∂μ, x ∈ Icc (mpLowerEdge β) (mpUpperEdge β) :=
    ae_mem_Icc_marchenkoPasturMeasure_of_lt_one hβ0 hβ1
  have ha : 0 < mpLowerEdge β := (mpLowerEdge_pos_iff hβ0).mpr hβ1.ne
  let η : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hη_ge : ∀ n : ℕ, 1 ≤ η n := fun n ↦ by
    dsimp [η]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n ↦ lt_of_lt_of_le zero_lt_one (hη_ge n)
  have hη_top : Tendsto η atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let F : ℕ → ℝ → ℝ := fun n x ↦ Real.log (1 + η n * x) - Real.log (η n)
  let C : ℝ := max |Real.log (mpLowerEdge β)| |Real.log (1 + mpUpperEdge β)|
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦
    ((Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id))).sub
      measurable_const).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ C := fun n ↦ by
    filter_upwards [h_ae] with x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have hηn : 0 < η n := hη_pos n
    have h1x : 0 < 1 + η n * x := by positivity
    have hdiv : (1 + η n * x) / η n = (η n)⁻¹ + x := by
      field_simp [hηn.ne']
    have hFx : F n x = Real.log ((η n)⁻¹ + x) := by
      dsimp [F]
      rw [← Real.log_div h1x.ne' hηn.ne', hdiv]
    have hinv_le : (η n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hη_ge n)
    have hinv_pos : 0 < (η n)⁻¹ := inv_pos.mpr hηn
    have hlo : mpLowerEdge β ≤ (η n)⁻¹ + x := by linarith [hx.1]
    have hhi : (η n)⁻¹ + x ≤ 1 + mpUpperEdge β := by linarith [hx.2]
    have hlog_lo : Real.log (mpLowerEdge β) ≤ Real.log ((η n)⁻¹ + x) :=
      Real.log_le_log ha hlo
    have hlog_hi : Real.log ((η n)⁻¹ + x) ≤ Real.log (1 + mpUpperEdge β) :=
      Real.log_le_log (ha.trans_le hlo) hhi
    rw [hFx, Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -|Real.log (mpLowerEdge β)| ≤ Real.log (mpLowerEdge β) := neg_abs_le _
      have h2 : |Real.log (mpLowerEdge β)| ≤ C := le_max_left _ _
      linarith
    · have h1 : Real.log (1 + mpUpperEdge β) ≤ |Real.log (1 + mpUpperEdge β)| := le_abs_self _
      have h2 : |Real.log (1 + mpUpperEdge β)| ≤ C := le_max_right _ _
      linarith
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (Real.log x)) := by
    filter_upwards [h_ae] with x hx
    have hx0 : 0 < x := ha.trans_le hx.1
    have harg : Tendsto (fun n ↦ (η n)⁻¹ + x) atTop (𝓝 (0 + x)) :=
      (tendsto_inv_atTop_zero.comp hη_top).add tendsto_const_nhds
    rw [zero_add] at harg
    have hlog := (Real.continuousAt_log hx0.ne').tendsto.comp harg
    refine hlog.congr fun n ↦ ?_
    simp only [Function.comp_apply, F]
    have hηn : 0 < η n := hη_pos n
    have h1x : 0 < 1 + η n * x := by positivity
    rw [← Real.log_div h1x.ne' hηn.ne']
    congr 1
    field_simp [hηn.ne']
  have hLHS : Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, Real.log x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C) hF_meas (integrable_const C)
      hF_bound hF_lim
  let γ : ℝ := β⁻¹
  have hγ : 1 < γ := one_lt_inv₀ hβ0 |>.mpr hβ1
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hRHS : Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop
      (𝓝 (γ * Real.log (γ / (γ - 1)) + Real.log (1 - γ⁻¹) - 1)) := by
    refine ((tendsto_tulinoVerduShannonRHS_sub_log hγ).comp hη_top).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    have hηn : 0 < η n := hη_pos n
    have hint1 : Integrable (fun x ↦ Real.log (1 + η n * x)) μ :=
      integrable_log_one_add_mul_marchenkoPasturMeasure hβ0.le hηn.le
    have hsub : ∫ x, F n x ∂μ =
        (∫ x, Real.log (1 + η n * x) ∂μ) - Real.log (η n) := by
      dsimp [F]
      rw [integral_sub hint1 (integrable_const _), integral_const, smul_eq_mul,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    rw [hsub]
    have hshan : ∫ x, Real.log (1 + η n * x) ∂μ = marchenkoPasturShannonTransform γ⁻¹ (η n) := by
      rw [marchenkoPasturShannonTransform_def]
      simp [γ, μ]
    rw [hshan, marchenkoPasturShannonTransform_inv_eq hγ0 hηn]
  have heq : ∫ x, Real.log x ∂μ =
      γ * Real.log (γ / (γ - 1)) + Real.log (1 - γ⁻¹) - 1 :=
    tendsto_nhds_unique hLHS hRHS
  rw [heq]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hγ_div : γ / (γ - 1) = 1 / (1 - β) := by
    dsimp [γ]
    field_simp [hβ0.ne', h1β.ne']
  have hγ_sub : 1 - γ⁻¹ = (1 / (1 - β))⁻¹ := by
    dsimp [γ]
    rw [inv_inv, one_div, inv_inv]
  rw [hγ_div, hγ_sub, Real.log_inv]
  dsimp [γ]
  field_simp [hβ0.ne']
  ring

end Moments

/-! ### Non-Square High-SNR Closed Form (Equation `\label{eq:thm35}`) -/

section NonSquareClosedForm

/-- High-SNR full-CSIT capacity closed form for non-square aspect ratios $\beta \ne 1$:
$\beta \log(\frac{\mathsf{SNR}}{\beta} + \frac{1}{1-\beta}) + (1-\beta)\log\frac{1}{1-\beta}
  - \beta$ for $\beta < 1$, and
$\log(\beta\,\mathsf{SNR} + \frac{\beta}{\beta-1}) + (\beta-1)\log\frac{\beta}{\beta-1} - 1$
for $\beta > 1$. -/
noncomputable def nonSquareHighSNRCapacity (β snr : ℝ) : ℝ :=
  if β < 1 then
    β * Real.log (snr / β + 1 / (1 - β)) + (1 - β) * Real.log (1 / (1 - β)) - β
  else
    Real.log (β * snr + β / (β - 1)) + (β - 1) * Real.log (β / (β - 1)) - 1

/-- Definitional unfolding of `nonSquareHighSNRCapacity`. -/
theorem nonSquareHighSNRCapacity_def (β snr : ℝ) :
    nonSquareHighSNRCapacity β snr =
      if β < 1 then
        β * Real.log (snr / β + 1 / (1 - β)) + (1 - β) * Real.log (1 / (1 - β)) - β
      else
        Real.log (β * snr + β / (β - 1)) + (β - 1) * Real.log (β / (β - 1)) - 1 := by
  rfl

/-- Evaluation of `nonSquareHighSNRCapacity` on the $\beta < 1$ branch. -/
theorem nonSquareHighSNRCapacity_of_lt_one {β : ℝ} (hβ : β < 1) (snr : ℝ) :
    nonSquareHighSNRCapacity β snr =
      β * Real.log (snr / β + 1 / (1 - β)) + (1 - β) * Real.log (1 / (1 - β)) - β := by
  simp [nonSquareHighSNRCapacity_def, hβ]

/-- Evaluation of `nonSquareHighSNRCapacity` on the $\beta > 1$ branch. -/
theorem nonSquareHighSNRCapacity_of_one_lt {β : ℝ} (hβ : 1 < β) (snr : ℝ) :
    nonSquareHighSNRCapacity β snr =
      Real.log (β * snr + β / (β - 1)) + (β - 1) * Real.log (β / (β - 1)) - 1 := by
  simp [nonSquareHighSNRCapacity_def, not_lt.mpr hβ.le]

/-- Reciprocity of the closed-form non-square high-SNR capacity under $\beta \mapsto 1/\beta$:
$\mathcal{C}_{\mathrm{hi}}(\beta, \mathsf{SNR}) =
  \beta\,\mathcal{C}_{\mathrm{hi}}(1/\beta, \mathsf{SNR})$ for every $\beta > 0$ with
$\beta \ne 1$. -/
theorem nonSquareHighSNRCapacity_reciprocity {β : ℝ} (hβ : 0 < β) (hβ1 : β ≠ 1) (snr : ℝ) :
    nonSquareHighSNRCapacity β snr = β * nonSquareHighSNRCapacity (1 / β) snr := by
  rcases hβ1.lt_or_gt with hlt | hgt
  · have hinv : 1 < 1 / β := one_lt_one_div hβ hlt
    rw [nonSquareHighSNRCapacity_of_lt_one hlt, nonSquareHighSNRCapacity_of_one_lt hinv]
    have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hinv_sub : 1 / β - 1 ≠ 0 := sub_ne_zero.mpr hinv.ne'
    have harg1 : (1 / β) * snr + (1 / β) / (1 / β - 1) = snr / β + 1 / (1 - β) := by
      field_simp [hβ.ne', h1β, hinv_sub]
    have harg2 : (1 / β) / (1 / β - 1) = 1 / (1 - β) := by
      field_simp [hβ.ne', h1β, hinv_sub]
    rw [harg1, harg2]
    field_simp [hβ.ne']
  · have hinv : 1 / β < 1 := div_lt_one hβ |>.mpr hgt
    rw [nonSquareHighSNRCapacity_of_one_lt hgt, nonSquareHighSNRCapacity_of_lt_one hinv]
    have hβ1' : β - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hinv_sub : 1 - 1 / β ≠ 0 := sub_ne_zero.mpr hinv.ne'
    have harg1 : snr / (1 / β) + 1 / (1 - 1 / β) = β * snr + β / (β - 1) := by
      field_simp [hβ.ne', hβ1', hinv_sub]
    have harg2 : 1 / (1 - 1 / β) = β / (β - 1) := by
      field_simp [hβ.ne', hβ1', hinv_sub]
    rw [harg1, harg2]
    field_simp [hβ.ne']

/-- Full-support power constraint for $0 < \beta < 1$: when
$\nu = 1 + \frac{\beta}{\mathsf{SNR}(1 - \beta)}$ and
$\lambda_{\mathrm{cut}}(\beta, \mathsf{SNR}, \nu) \le a(\beta)$, the total-power constraint
integral equals $1$. -/
theorem mpPowerConstraintIntegral_fullSupport_of_lt_one {β snr ν : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hsnr : 0 < snr) (hν : ν = 1 + β / (snr * (1 - β)))
    (hcut : waterfillCutoff β snr ν ≤ mpLowerEdge β) :
    mpPowerConstraintIntegral β snr ν = 1 := by
  have ha : 0 < mpLowerEdge β := (mpLowerEdge_pos_iff hβ0).mpr hβ1.ne
  have hcont_f : ContinuousOn (mpDensity β) (Icc (mpLowerEdge β) (mpUpperEdge β)) :=
    continuousOn_mpDensity_Icc hβ0 hβ1.ne
  have hcont_inv : ContinuousOn (fun l : ℝ ↦ l⁻¹ * mpDensity β l)
      (Icc (mpLowerEdge β) (mpUpperEdge β)) :=
    (continuousOn_id.inv₀ fun l (hl : l ∈ Icc (mpLowerEdge β) (mpUpperEdge β)) ↦
      (ha.trans_le hl.1).ne').mul hcont_f
  have hint_f : IntervalIntegrable (mpDensity β) volume (mpLowerEdge β) (mpUpperEdge β) :=
    hcont_f.intervalIntegrable_of_Icc (mpLowerEdge_le_mpUpperEdge β)
  have hint_inv : IntervalIntegrable (fun l : ℝ ↦ l⁻¹ * mpDensity β l) volume
      (mpLowerEdge β) (mpUpperEdge β) :=
    hcont_inv.intervalIntegrable_of_Icc (mpLowerEdge_le_mpUpperEdge β)
  rw [mpPowerConstraintIntegral_def, max_eq_left hcut]
  have hcongr :
      ∫ l in mpLowerEdge β..mpUpperEdge β, (ν - β / (snr * l)) * mpDensity β l =
      ∫ l in mpLowerEdge β..mpUpperEdge β,
        (ν * mpDensity β l - (β / snr) * (l⁻¹ * mpDensity β l)) := by
    refine intervalIntegral.integral_congr fun l _ ↦ ?_
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [hcongr, intervalIntegral.integral_sub (hint_f.const_mul ν) (hint_inv.const_mul (β / snr)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_mpDensity_Icc_of_lt_one hβ0 hβ1, integral_inv_mul_mpDensity_Icc_of_lt_one hβ0 hβ1,
    hν]
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  field_simp [hsnr.ne', h1β]
  ring

/-- Full-support capacity integral for $0 < \beta < 1$: when
$\nu = 1 + \frac{\beta}{\mathsf{SNR}(1 - \beta)}$ and
$\lambda_{\mathrm{cut}}(\beta, \mathsf{SNR}, \nu) \le a(\beta)$, the truncated-support capacity
integral equals `nonSquareHighSNRCapacity β snr`. -/
theorem mpWaterfillCapacityIntegral_fullSupport_of_lt_one {β snr ν : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hsnr : 0 < snr) (hν : ν = 1 + β / (snr * (1 - β)))
    (hcut : waterfillCutoff β snr ν ≤ mpLowerEdge β) :
    mpWaterfillCapacityIntegral β snr ν = nonSquareHighSNRCapacity β snr := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hν_pos : 0 < ν := by
    rw [hν]
    positivity
  have hα_pos : 0 < ν * snr / β := by positivity
  have ha : 0 < mpLowerEdge β := (mpLowerEdge_pos_iff hβ0).mpr hβ1.ne
  have hcont_f : ContinuousOn (mpDensity β) (Icc (mpLowerEdge β) (mpUpperEdge β)) :=
    continuousOn_mpDensity_Icc hβ0 hβ1.ne
  have hcont_log : ContinuousOn (fun l : ℝ ↦ Real.log l * mpDensity β l)
      (Icc (mpLowerEdge β) (mpUpperEdge β)) :=
    (continuousOn_id.log fun l (hl : l ∈ Icc (mpLowerEdge β) (mpUpperEdge β)) ↦
      (ha.trans_le hl.1).ne').mul hcont_f
  have hint_f : IntervalIntegrable (mpDensity β) volume (mpLowerEdge β) (mpUpperEdge β) :=
    hcont_f.intervalIntegrable_of_Icc (mpLowerEdge_le_mpUpperEdge β)
  have hint_log : IntervalIntegrable (fun l : ℝ ↦ Real.log l * mpDensity β l) volume
      (mpLowerEdge β) (mpUpperEdge β) :=
    hcont_log.intervalIntegrable_of_Icc (mpLowerEdge_le_mpUpperEdge β)
  rw [mpWaterfillCapacityIntegral_def, max_eq_left hcut]
  have hcongr :
      ∫ l in mpLowerEdge β..mpUpperEdge β, Real.log ((ν * snr / β) * l) * mpDensity β l =
      ∫ l in mpLowerEdge β..mpUpperEdge β,
        (Real.log (ν * snr / β) * mpDensity β l + Real.log l * mpDensity β l) := by
    refine intervalIntegral.integral_congr fun l hl ↦ ?_
    rw [uIcc_of_le (mpLowerEdge_le_mpUpperEdge β)] at hl
    have hl0 : 0 < l := ha.trans_le hl.1
    rw [Real.log_mul hα_pos.ne' hl0.ne', add_mul]
  rw [hcongr, intervalIntegral.integral_add (hint_f.const_mul _) hint_log,
    intervalIntegral.integral_const_mul, integral_mpDensity_Icc_of_lt_one hβ0 hβ1,
    integral_log_mul_mpDensity_Icc_of_lt_one hβ0 hβ1, nonSquareHighSNRCapacity_of_lt_one hβ1]
  have harg : ν * snr / β = snr / β + 1 / (1 - β) := by
    rw [hν]
    field_simp [hβ0.ne', hsnr.ne', h1β.ne']
  rw [harg]
  field_simp [hβ0.ne']
  ring

/-- Full-support positive-part capacity integral for $0 < \beta < 1$: when
$\nu = 1 + \frac{\beta}{\mathsf{SNR}(1 - \beta)}$ and
$\lambda_{\mathrm{cut}}(\beta, \mathsf{SNR}, \nu) \le a(\beta)$, `mpWaterfillCapacityPosPart`
equals `nonSquareHighSNRCapacity β snr`. -/
theorem mpWaterfillCapacityPosPart_fullSupport_of_lt_one {β snr ν : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hsnr : 0 < snr) (hν : ν = 1 + β / (snr * (1 - β)))
    (hcut : waterfillCutoff β snr ν ≤ mpLowerEdge β) :
    mpWaterfillCapacityPosPart β snr ν = nonSquareHighSNRCapacity β snr := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hν_pos : 0 < ν := by
    rw [hν]
    positivity
  rw [mpWaterfillCapacityPosPart_eq_integral hβ0 hsnr hν_pos
    (hcut.trans (mpLowerEdge_le_mpUpperEdge β))]
  exact mpWaterfillCapacityIntegral_fullSupport_of_lt_one hβ0 hβ1 hsnr hν hcut

private lemma reciprocal_fullSupport_params {β snr ν : ℝ} (hβ1 : 1 < β) (hsnr : 0 < snr)
    (hν : ν = β + β / (snr * (β - 1))) (hcut : waterfillCutoff β snr ν ≤ mpLowerEdge β) :
    0 < 1 / β ∧ 1 / β < 1 ∧ 0 < ν ∧
      ν / β = 1 + (1 / β) / (snr * (1 - 1 / β)) ∧
      waterfillCutoff (1 / β) snr (ν / β) ≤ mpLowerEdge (1 / β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hβ_sub : 0 < β - 1 := sub_pos.mpr hβ1
  have hinv0 : 0 < 1 / β := one_div_pos.mpr hβ0
  have hinv1 : 1 / β < 1 := (div_lt_one hβ0).mpr hβ1
  have hν_pos : 0 < ν := by
    rw [hν]
    positivity
  have hν_inv : ν / β = 1 + (1 / β) / (snr * (1 - 1 / β)) := by
    rw [hν]
    have h1inv : 1 - 1 / β ≠ 0 := sub_ne_zero.mpr hinv1.ne'
    field_simp [hβ0.ne', hsnr.ne', hβ_sub.ne', h1inv]
  have hcut_inv : waterfillCutoff (1 / β) snr (ν / β) ≤ mpLowerEdge (1 / β) := by
    rw [waterfillCutoff_reciprocity hβ0 snr ν, mpLowerEdge_reciprocity hβ0] at hcut
    exact le_of_mul_le_mul_left hcut hβ0
  exact ⟨hinv0, hinv1, hν_pos, hν_inv, hcut_inv⟩

/-- Full-support power constraint for $\beta > 1$ (deduced by reciprocity from the $\beta < 1$
branch): when $\nu = \beta + \frac{\beta}{\mathsf{SNR}(\beta - 1)}$ and
$\lambda_{\mathrm{cut}}(\beta, \mathsf{SNR}, \nu) \le a(\beta)$, the total-power constraint
integral equals $1$. -/
theorem mpPowerConstraintIntegral_fullSupport_of_one_lt {β snr ν : ℝ} (hβ1 : 1 < β)
    (hsnr : 0 < snr) (hν : ν = β + β / (snr * (β - 1)))
    (hcut : waterfillCutoff β snr ν ≤ mpLowerEdge β) :
    mpPowerConstraintIntegral β snr ν = 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  obtain ⟨hinv0, hinv1, hν_pos, hν_inv, hcut_inv⟩ :=
    reciprocal_fullSupport_params hβ1 hsnr hν hcut
  rw [mpPowerConstraintIntegral_reciprocity hβ0 hsnr hν_pos]
  exact mpPowerConstraintIntegral_fullSupport_of_lt_one hinv0 hinv1 hsnr hν_inv hcut_inv

/-- Full-support capacity integral for $\beta > 1$ (deduced by reciprocity from $\beta < 1$): when
$\nu = \beta + \frac{\beta}{\mathsf{SNR}(\beta - 1)}$ and
$\lambda_{\mathrm{cut}}(\beta, \mathsf{SNR}, \nu) \le a(\beta)$, the truncated-support capacity
integral equals `nonSquareHighSNRCapacity β snr`. -/
theorem mpWaterfillCapacityIntegral_fullSupport_of_one_lt {β snr ν : ℝ} (hβ1 : 1 < β)
    (hsnr : 0 < snr) (hν : ν = β + β / (snr * (β - 1)))
    (hcut : waterfillCutoff β snr ν ≤ mpLowerEdge β) :
    mpWaterfillCapacityIntegral β snr ν = nonSquareHighSNRCapacity β snr := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  obtain ⟨hinv0, hinv1, hν_pos, hν_inv, hcut_inv⟩ :=
    reciprocal_fullSupport_params hβ1 hsnr hν hcut
  rw [mpWaterfillCapacityIntegral_reciprocity hβ0 hsnr hν_pos,
    mpWaterfillCapacityIntegral_fullSupport_of_lt_one hinv0 hinv1 hsnr hν_inv hcut_inv,
    ← nonSquareHighSNRCapacity_reciprocity hβ0 hβ1.ne' snr]

/-- Full-support positive-part capacity integral for $\beta > 1$ (deduced by reciprocity from
$\beta < 1$): when $\nu = \beta + \frac{\beta}{\mathsf{SNR}(\beta - 1)}$ and
$\lambda_{\mathrm{cut}}(\beta, \mathsf{SNR}, \nu) \le a(\beta)$, `mpWaterfillCapacityPosPart`
equals `nonSquareHighSNRCapacity β snr`. -/
theorem mpWaterfillCapacityPosPart_fullSupport_of_one_lt {β snr ν : ℝ} (hβ1 : 1 < β)
    (hsnr : 0 < snr) (hν : ν = β + β / (snr * (β - 1)))
    (hcut : waterfillCutoff β snr ν ≤ mpLowerEdge β) :
    mpWaterfillCapacityPosPart β snr ν = nonSquareHighSNRCapacity β snr := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  obtain ⟨hinv0, hinv1, hν_pos, hν_inv, hcut_inv⟩ :=
    reciprocal_fullSupport_params hβ1 hsnr hν hcut
  rw [mpWaterfillCapacityPosPart_reciprocity hβ0 hsnr hν_pos,
    mpWaterfillCapacityPosPart_fullSupport_of_lt_one hinv0 hinv1 hsnr hν_inv hcut_inv,
    ← nonSquareHighSNRCapacity_reciprocity hβ0 hβ1.ne' snr]

/-- Existence of a finite full-support SNR threshold for every non-square aspect ratio
$\beta \ne 1$: since the soft edge satisfies $a(\beta) > 0$, for all sufficiently large
$\mathsf{SNR}$ there exists a water level $\nu > 0$ whose cutoff satisfies
$\lambda_{\mathrm{cut}} \le a(\beta)$, solving the unit-power constraint and achieving
`nonSquareHighSNRCapacity β snr`. -/
theorem exists_snr_fullSupport_of_ne_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    ∃ snr₀ : ℝ, 0 < snr₀ ∧ ∀ snr : ℝ, snr₀ ≤ snr →
      ∃ ν : ℝ, 0 < ν ∧
        waterfillCutoff β snr ν ≤ mpLowerEdge β ∧
        mpPowerConstraintIntegral β snr ν = 1 ∧
        mpWaterfillCapacityIntegral β snr ν = nonSquareHighSNRCapacity β snr := by
  have ha : 0 < mpLowerEdge β := (mpLowerEdge_pos_iff hβ0).mpr hβ1
  refine ⟨β / mpLowerEdge β, div_pos hβ0 ha, fun snr hsnr_ge ↦ ?_⟩
  have hsnr : 0 < snr := lt_of_lt_of_le (div_pos hβ0 ha) hsnr_ge
  have hcut_of_one_le : ∀ {ν : ℝ}, 1 ≤ ν → waterfillCutoff β snr ν ≤ mpLowerEdge β := by
    intro ν hν_ge
    have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν_ge
    rw [waterfillCutoff_def, div_le_iff₀ (mul_pos hsnr hν_pos)]
    have h1 : β ≤ snr * mpLowerEdge β := (div_le_iff₀ ha).mp hsnr_ge
    have h2 : snr * mpLowerEdge β ≤ snr * ν * mpLowerEdge β := by
      have := mul_le_mul_of_nonneg_left hν_ge hsnr.le
      rw [mul_one] at this
      exact mul_le_mul_of_nonneg_right this ha.le
    linarith
  rcases hβ1.lt_or_gt with hlt | hgt
  · have h1β : 0 < 1 - β := sub_pos.mpr hlt
    let ν : ℝ := 1 + β / (snr * (1 - β))
    have hν_ge : 1 ≤ ν := by
      dsimp [ν]
      linarith [div_pos hβ0 (mul_pos hsnr h1β)]
    have hcut := hcut_of_one_le hν_ge
    exact ⟨ν, lt_of_lt_of_le zero_lt_one hν_ge, hcut,
      mpPowerConstraintIntegral_fullSupport_of_lt_one hβ0 hlt hsnr rfl hcut,
      mpWaterfillCapacityIntegral_fullSupport_of_lt_one hβ0 hlt hsnr rfl hcut⟩
  · have hβ_sub : 0 < β - 1 := sub_pos.mpr hgt
    let ν : ℝ := β + β / (snr * (β - 1))
    have hν_ge : 1 ≤ ν := by
      dsimp [ν]
      linarith [div_pos hβ0 (mul_pos hsnr hβ_sub)]
    have hcut := hcut_of_one_le hν_ge
    exact ⟨ν, lt_of_lt_of_le zero_lt_one hν_ge, hcut,
      mpPowerConstraintIntegral_fullSupport_of_one_lt hgt hsnr rfl hcut,
      mpWaterfillCapacityIntegral_fullSupport_of_one_lt hgt hsnr rfl hcut⟩

end NonSquareClosedForm

end Papers.arxiv_2609_03356
