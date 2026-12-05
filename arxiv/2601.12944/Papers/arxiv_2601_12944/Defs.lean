module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, "Concavity of Tsallis Entropy
   and Tsallis Entropy Power along Heat Flow", arXiv:2601.12944 (v3),
   https://arxiv.org/abs/2601.12944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.DifferentialTsallis
public import PaperLib.InformationTheory.Entropy.Euclidean
public import PaperLib.InformationTheory.Entropy.HeatFlow
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Definitions and Basic Properties for Tsallis Entropy along Heat Flow

Core definitions and elementary bounds for Lukang Sun's paper
*Concavity of Tsallis Entropy and Tsallis Entropy Power along Heat Flow* (`arXiv:2601.12944v3`):
- Euclidean heat flow $\phi_t = \phi_0 * p_t$ built on `TauCeti.heatKernel` and
  `InformationTheory.densityConv`, plus `measureHeatFlow` for arbitrary probability measures;
- Differential Tsallis entropy $S_q(\rho)$ (`tsallisEntropyReal`), bridged to
  `InformationTheory.diffTsallisEntropy`, Shannon limit $\lim_{q \to 1} S_q(\rho) = H(\rho)$,
  and Tsallis entropy power $N_{q,\mu}(\rho) = \exp(\frac{\mu}{d} S_q(\rho))$
  (`tsallisEntropyPower`);
- Nonlinear transformed density $u_t = (u_\delta)_t = \phi_t^{1/(1+\delta)}$;
- Hessian / outer-product matrices (`hessianMatrix`, `gradOuterMatrix`) and squared Frobenius norm
  $\|\nabla^2 f(x)\|^2 = \sum_{i,j} (\partial_{ij} f(x))^2$ (`hessianFrobNormSq`);
- Polynomial prefactor bound $Q_t(z)$ controlling derivatives of $p_t(z)$ relative to $p_t(z)$,
  heat-kernel $L^q$ constant $K_{d,q}$, and asymptotic threshold $T_{d,q,\mu}$.

## Main declarations

- `heatFlow`, `measureHeatFlow`, `heatFlow_def`, `heatFlow_eq_densityConv`,
  `heatFlow_eq_densityConv_comm`, `heatFlow_apply`, `heatFlow_pos`, `heatFlow_nonneg`,
  `heatFlow_le`, `integrable_heatFlow`, `integral_heatFlow`, `isProbabilityDensity_heatFlow`,
  `integrable_heatFlow_rpow`.
- `tsallisEntropyReal`, `tsallisEntropyReal_def`, `tsallisEntropyReal_one`,
  `tsallisEntropyReal_of_ne_one`, `tsallisEntropyReal_eq_diffTsallisEntropy`,
  `tendsto_tsallisEntropyReal_nhdsNE_one`, `tendsto_tsallisEntropyReal_nhdsGT_one`.
- `tsallisEntropyPower`, `tsallisEntropyPower_def`, `tsallisEntropyPower_of_finrank_pos`,
  `tsallisEntropyPower_pos`, `tsallisEntropyPower_nonneg`, `tsallisEntropyPower_one_two`,
  `tsallisEntropyPower_one`, `tsallisEntropyPower_of_ne_one`,
  `tendsto_tsallisEntropyPower_nhdsNE_one`, `tendsto_tsallisEntropyPower_nhdsGT_one`.
- `transformedDensity`, `transformedDensity_def`, `transformedDensity_apply`,
  `transformedDensity_pos`, `transformedDensity_nonneg`.
- `hessianMatrix`, `gradOuterMatrix`, `matrixFrobNormSq`, `hessianFrobNormSq`,
  `hessianFrobNormSq_def`, `hessianFrobNormSq_nonneg`, `hessianFrobNormSq_finrank_one`.
- `heatKernelDerivRatioBound`, `heatKernelDerivRatioBound_def`,
  `heatKernelDerivRatioBound_nonneg`.
- `heatKernelLqConst`, `asymptoticEntropyPowerThreshold`.

## Source correspondence

- `mm.tex`:
  - Section 2: heat flow $\phi_t = \phi_0 * p_t$ (`heatFlow`,
    `measureHeatFlow`), Definition 1 (`\label{def:ieee1}`, `tsallisEntropyReal`),
    Shannon limit (`tendsto_tsallisEntropyReal_nhdsNE_one`,
    `tendsto_tsallisEntropyReal_nhdsGT_one`),
    Definition 2 (`\label{deff:ieee1}`, `tsallisEntropyPower`), and transformation
    $u_t = \phi_t^{1/(1+\delta)}$ (`transformedDensity`).
  - Section 3: polynomial bound $Q_t$ (`heatKernelDerivRatioBound`).
  - Section 5: `heatKernelLqConst`, `asymptoticEntropyPowerThreshold`.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Module Real Set TauCeti
open scoped Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2601_12944

section MeasureDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- The Euclidean heat flow $\phi_t := p_t * \phi_0 = \phi_0 * p_t$ at time $t > 0$ starting from
an initial function $\phi_0 : E \to \mathbb{R}$, using `TauCeti.heatKernel` and
`InformationTheory.densityConv`. -/
@[expose] def heatFlow (φ₀ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  InformationTheory.densityConv (heatKernel t) φ₀ x

/-- Definitional unfolding of `heatFlow` as a convolution with `heatKernel t`. -/
theorem heatFlow_def (φ₀ : E → ℝ) (t : ℝ) :
    heatFlow φ₀ t = heatKernel t ⋆ φ₀ := rfl

/-- Definitional equality between `heatFlow φ₀ t` and `InformationTheory.densityConv`. -/
theorem heatFlow_eq_densityConv (φ₀ : E → ℝ) (t : ℝ) :
    heatFlow φ₀ t = InformationTheory.densityConv (heatKernel t) φ₀ := rfl

/-- Commuted `densityConv` expression `heatFlow φ₀ t = densityConv φ₀ (heatKernel t)`. -/
theorem heatFlow_eq_densityConv_comm (φ₀ : E → ℝ) (t : ℝ) :
    heatFlow φ₀ t = InformationTheory.densityConv φ₀ (heatKernel t) := by
  ext x
  simp only [heatFlow_eq_densityConv, InformationTheory.densityConv_apply]
  rw [← integral_sub_left_eq_self (fun y : E ↦ φ₀ y * heatKernel t (x - y)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp [sub_sub_cancel, mul_comm]

/-- Pointwise integral representation of `heatFlow φ₀ t x`. -/
@[simp]
theorem heatFlow_apply (φ₀ : E → ℝ) (t : ℝ) (x : E) :
    heatFlow φ₀ t x = ∫ y : E, heatKernel t (x - y) * φ₀ y := by
  simp only [heatFlow, InformationTheory.densityConv_apply]
  rw [← integral_sub_left_eq_self (fun y : E ↦ heatKernel t (x - y) * φ₀ y) volume x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp [sub_sub_cancel, mul_comm]

/-- Differential Tsallis entropy $S_q(\rho)$ of a density $\rho : E \to \mathbb{R}$ with entropic
index $q \in \mathbb{R}$: equals $(1 - \int \rho^q\,dx) / (q - 1)$ for $q \ne 1$ and the Shannon
differential entropy $H(\rho) = -\int \rho \log \rho\,dx$ at $q = 1$. -/
@[expose] def tsallisEntropyReal (q : ℝ) (ρ : E → ℝ) : ℝ :=
  if q = 1 then InformationTheory.shannonDiffEntropy ρ
  else (1 - ∫ x : E, (ρ x) ^ q) / (q - 1)

/-- Definitional unfolding of `tsallisEntropyReal`. -/
theorem tsallisEntropyReal_def (q : ℝ) (ρ : E → ℝ) :
    tsallisEntropyReal q ρ =
      if q = 1 then InformationTheory.shannonDiffEntropy ρ
      else (1 - ∫ x : E, (ρ x) ^ q) / (q - 1) := rfl

/-- At $q = 1$, `tsallisEntropyReal 1 ρ` reduces to Shannon differential entropy. -/
@[simp]
theorem tsallisEntropyReal_one (ρ : E → ℝ) :
    tsallisEntropyReal 1 ρ = InformationTheory.shannonDiffEntropy ρ := by
  simp [tsallisEntropyReal]

/-- For $q \ne 1$, `tsallisEntropyReal q ρ` equals $(1 - \int \rho^q\,dx) / (q - 1)$. -/
theorem tsallisEntropyReal_of_ne_one {q : ℝ} (hq : q ≠ 1) (ρ : E → ℝ) :
    tsallisEntropyReal q ρ = (1 - ∫ x : E, (ρ x) ^ q) / (q - 1) := by
  simp [tsallisEntropyReal, hq]

/-- Bridge between `tsallisEntropyReal` and `InformationTheory.diffTsallisEntropy` for $q > 0$,
$q \ne 1$, and nonnegative $\rho$ with $\rho^q \in L^1(E)$. -/
theorem tsallisEntropyReal_eq_diffTsallisEntropy {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    {ρ : E → ℝ} (hρ0 : ∀ x : E, 0 ≤ ρ x) (hint : Integrable (fun x : E ↦ (ρ x) ^ q) volume) :
    (tsallisEntropyReal q ρ : EReal) =
      InformationTheory.diffTsallisEntropy (ENNReal.ofReal q) ρ := by
  rw [tsallisEntropyReal_of_ne_one hq1,
    InformationTheory.diffTsallisEntropy_ofReal_eq hq0 hq1 hρ0 hint, EReal.coe_eq_coe_iff]
  have hq_sub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h1_sub : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  field_simp [hq_sub, h1_sub]
  ring

/-- Helper bound: for $r \ge 0$ and $0 < q_0 \le q \le q_1$, $r^q \le r^{q_0} + r^{q_1}$. -/
private lemma rpow_le_rpow_add_rpow {r q₀ q q₁ : ℝ} (hr : 0 ≤ r) (hq₀0 : 0 < q₀)
    (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) : r ^ q ≤ r ^ q₀ + r ^ q₁ := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hq_pos : 0 < q := lt_of_lt_of_le hq₀0 hq₀
    rw [Real.zero_rpow hq_pos.ne']
    exact add_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
  · rcases le_total r 1 with hr1 | hr1
    · exact (Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hq₀).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hr _))
    · exact (Real.rpow_le_rpow_of_exponent_le hr1 hq₁).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hr _))

/-- Helper secant monotonicity bound for $0 < q_0 \le q \le q_1$ with $q, q_0, q_1 \ne 1$. -/
private lemma abs_rpow_sub_div_le_of_mem_Icc {r q₀ q q₁ : ℝ} (hr : 0 ≤ r) (hq₀0 : 0 < q₀)
    (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) (hq : q ≠ 1) (hq₀1 : q₀ ≠ 1) (hq₁1 : q₁ ≠ 1) :
    |(r ^ q - r) / (q - 1)| ≤ |(r ^ q₀ - r) / (q₀ - 1)| + |(r ^ q₁ - r) / (q₁ - 1)| := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hq_pos : 0 < q := lt_of_lt_of_le hq₀0 hq₀
    rw [Real.zero_rpow hq_pos.ne', zero_sub, neg_zero, zero_div, abs_zero]
    positivity
  · have hconv := convexOn_rpow_left hr_pos
    have hlo : (r ^ q₀ - r) / (q₀ - 1) ≤ (r ^ q - r) / (q - 1) := by
      simpa [Real.rpow_one] using
        hconv.secant_mono (Set.mem_univ (1 : ℝ)) (Set.mem_univ q₀) (Set.mem_univ q)
          hq₀1 hq hq₀
    have hhi : (r ^ q - r) / (q - 1) ≤ (r ^ q₁ - r) / (q₁ - 1) := by
      simpa [Real.rpow_one] using
        hconv.secant_mono (Set.mem_univ (1 : ℝ)) (Set.mem_univ q) (Set.mem_univ q₁)
          hq hq₁1 hq₁
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le ((r ^ q₀ - r) / (q₀ - 1)), abs_nonneg ((r ^ q₁ - r) / (q₁ - 1))]
    · linarith [le_abs_self ((r ^ q₁ - r) / (q₁ - 1)), abs_nonneg ((r ^ q₀ - r) / (q₀ - 1))]

/-- Helper one-sided secant bound for $1 < q \le q_1$. -/
private lemma abs_rpow_sub_div_le_of_one_lt {r q q₁ : ℝ} (hr : 0 ≤ r) (hq : 1 < q)
    (hq₁ : q ≤ q₁) :
    |(r ^ q - r) / (q - 1)| ≤ |r * Real.log r| + |(r ^ q₁ - r) / (q₁ - 1)| := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hq_pos : 0 < q := by linarith
    rw [Real.zero_rpow hq_pos.ne', zero_sub, neg_zero, zero_div, abs_zero]
    positivity
  · have hmvt : ∃ c ∈ Set.Ioo (1 : ℝ) q,
        r ^ c * Real.log r = (r ^ q - r ^ (1 : ℝ)) / (q - 1) := by
      refine exists_hasDerivAt_eq_slope (fun t : ℝ ↦ r ^ t)
        (fun t : ℝ ↦ r ^ t * Real.log r) hq ?_ ?_
      · exact (Real.continuous_const_rpow hr_pos.ne').continuousOn
      · intro t _
        have hd := ((hasDerivAt_id t).mul_const (Real.log r)).exp
        refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
        · dsimp only [id_eq]
          rw [Real.rpow_def_of_pos hr_pos, mul_comm]
        · rw [Real.rpow_def_of_pos hr_pos, id_eq, mul_comm (Real.log r) t, one_mul]
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hlo : r * Real.log r ≤ (r ^ q - r) / (q - 1) := by
      rw [Real.rpow_one] at hslope
      rw [← hslope]
      rcases le_total r 1 with hr1 | hr1
      · have hlog : Real.log r ≤ 0 := Real.log_nonpos hr_pos.le hr1
        have hrc : r ^ c ≤ r := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hc.1.le
        exact mul_le_mul_of_nonpos_right hrc hlog
      · have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
        have hrc : r ≤ r ^ c := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr1 hc.1.le
        exact mul_le_mul_of_nonneg_right hrc hlog
    have hhi : (r ^ q - r) / (q - 1) ≤ (r ^ q₁ - r) / (q₁ - 1) := by
      simpa [Real.rpow_one] using
        (convexOn_rpow_left hr_pos).secant_mono (Set.mem_univ (1 : ℝ)) (Set.mem_univ q)
          (Set.mem_univ q₁) hq.ne' (by linarith) hq₁
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (r * Real.log r), abs_nonneg ((r ^ q₁ - r) / (q₁ - 1))]
    · linarith [le_abs_self ((r ^ q₁ - r) / (q₁ - 1)), abs_nonneg (r * Real.log r)]

/-- Helper pointwise limit: $\lim_{q \to 1, q \ne 1} (r^q - r) / (q - 1) = r \log r$ for
$r \ge 0$. -/
private lemma tendsto_rpow_sub_div_sub_one {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun q : ℝ ↦ (r ^ q - r) / (q - 1)) (𝓝[≠] 1) (𝓝 (r * Real.log r)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [zero_mul]
    have hev : (fun q : ℝ ↦ ((0 : ℝ) ^ q - 0) / (q - 1)) =ᶠ[𝓝[≠] 1] fun _ ↦ (0 : ℝ) := by
      have hpos : ∀ᶠ q in 𝓝[≠] (1 : ℝ), 0 < q :=
        nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
      filter_upwards [hpos] with q hq
      rw [Real.zero_rpow hq.ne', zero_sub, neg_zero, zero_div]
    exact tendsto_const_nhds.congr' hev.symm
  · have hd : HasDerivAt (fun q : ℝ ↦ r ^ q) (r * Real.log r) 1 := by
      have h := ((hasDerivAt_id (1 : ℝ)).mul_const (Real.log r)).exp
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · dsimp only [id_eq]
        rw [Real.rpow_def_of_pos hr_pos, mul_comm]
      · simp [Real.exp_log hr_pos]
    exact (hd.tendsto_slope).congr' (Eventually.of_forall fun q ↦ by
      simp [slope_def_field, Real.rpow_one, div_eq_inv_mul])

/-- **Shannon limit of Tsallis entropy (`\lim_{q \to 1} S_q(\rho) = H(\rho)`)**: for any
probability density $\rho$ with $\rho^{q_0}, \rho^{q_1} \in L^1(E)$ ($0 < q_0 < 1 < q_1$),
$\lim_{q \to 1} S_q(\rho) = H(\rho)$. -/
theorem tendsto_tsallisEntropyReal_nhdsNE_one {ρ : E → ℝ}
    (hρ : InformationTheory.IsProbabilityDensity ρ)
    {q₀ q₁ : ℝ} (hq₀0 : 0 < q₀) (hq₀1 : q₀ < 1) (hq₁ : 1 < q₁)
    (hint₀ : Integrable (fun x : E ↦ (ρ x) ^ q₀) volume)
    (hint₁ : Integrable (fun x : E ↦ (ρ x) ^ q₁) volume) :
    Tendsto (fun q : ℝ ↦ tsallisEntropyReal q ρ) (𝓝[≠] 1)
      (𝓝 (InformationTheory.shannonDiffEntropy ρ)) := by
  let bound : E → ℝ := fun x ↦
    |((ρ x) ^ q₀ - ρ x) / (q₀ - 1)| + |((ρ x) ^ q₁ - ρ x) / (q₁ - 1)|
  have hbound_int : Integrable bound volume :=
    ((hint₀.sub hρ.integrable).div_const (q₀ - 1)).abs.add
      ((hint₁.sub hρ.integrable).div_const (q₁ - 1)).abs
  have hq_mem : ∀ᶠ q in 𝓝[≠] (1 : ℝ), q ∈ Set.Icc q₀ q₁ ∧ q ≠ 1 := by
    have hIoo : Set.Ioo q₀ q₁ ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds hq₀1 hq₁
    filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with q hqIoo hqne
    exact ⟨Set.Ioo_subset_Icc_self hqIoo, hqne⟩
  have hF_meas : ∀ᶠ q in 𝓝[≠] (1 : ℝ),
      AEStronglyMeasurable (fun x : E ↦ ((ρ x) ^ q - ρ x) / (q - 1)) volume := by
    filter_upwards [hq_mem] with q ⟨⟨hq_lo, _⟩, _⟩
    have hq_nonneg : 0 ≤ q := le_trans hq₀0.le hq_lo
    have hsub : AEStronglyMeasurable (fun x : E ↦ (ρ x) ^ q - ρ x) volume :=
      ((Real.continuous_rpow_const hq_nonneg).comp_aestronglyMeasurable
        hρ.integrable.aestronglyMeasurable).sub hρ.integrable.aestronglyMeasurable
    simpa only [div_eq_mul_inv] using hsub.mul_const (q - 1)⁻¹
  have h_bound : ∀ᶠ q in 𝓝[≠] (1 : ℝ),
      ∀ᵐ x ∂volume, ‖((ρ x) ^ q - ρ x) / (q - 1)‖ ≤ bound x := by
    filter_upwards [hq_mem] with q ⟨⟨hq_lo, hq_hi⟩, hqne⟩
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_rpow_sub_div_le_of_mem_Icc (hρ.nonneg x) hq₀0 hq_lo hq_hi hqne hq₀1.ne hq₁.ne'
  have h_lim : ∀ᵐ x ∂volume, Tendsto (fun q : ℝ ↦ ((ρ x) ^ q - ρ x) / (q - 1))
      (𝓝[≠] 1) (𝓝 (ρ x * Real.log (ρ x))) :=
    Eventually.of_forall fun x ↦ tendsto_rpow_sub_div_sub_one (hρ.nonneg x)
  have htend := tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound hbound_int
    h_lim
  have htend_neg := htend.neg
  have hshannon : -(∫ x : E, ρ x * Real.log (ρ x)) = InformationTheory.shannonDiffEntropy ρ := by
    rw [InformationTheory.shannonDiffEntropy_def, ← integral_neg]
  rw [hshannon] at htend_neg
  refine htend_neg.congr' ?_
  filter_upwards [hq_mem] with q ⟨⟨hq_lo, hq_hi⟩, hqne⟩
  have hq_int : Integrable (fun x : E ↦ (ρ x) ^ q) volume := by
    have hdom := hint₀.add hint₁
    have hmeas : AEStronglyMeasurable (fun x : E ↦ (ρ x) ^ q) volume :=
      (Real.continuous_rpow_const (le_trans hq₀0.le hq_lo)).comp_aestronglyMeasurable
        hρ.integrable.aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hρ.nonneg x) q)]
    exact rpow_le_rpow_add_rpow (hρ.nonneg x) hq₀0 hq_lo hq_hi
  rw [tsallisEntropyReal_of_ne_one hqne, integral_div, integral_sub hq_int hρ.integrable,
    hρ.integral_eq_one]
  ring

/-- **One-sided Shannon limit of Tsallis entropy ($\lim_{q \to 1^+} S_q(\rho) = H(\rho)$)**:
assuming $\rho^{q_1} \in L^1(E)$ for some $q_1 > 1$ and $\rho \log \rho \in L^1(E)$,
$\lim_{q \to 1^+} S_q(\rho) = H(\rho)$. -/
theorem tendsto_tsallisEntropyReal_nhdsGT_one {ρ : E → ℝ}
    (hρ : InformationTheory.IsProbabilityDensity ρ)
    {q₁ : ℝ} (hq₁ : 1 < q₁)
    (hint₁ : Integrable (fun x : E ↦ (ρ x) ^ q₁) volume)
    (hint_log : Integrable (fun x : E ↦ ρ x * Real.log (ρ x)) volume) :
    Tendsto (fun q : ℝ ↦ tsallisEntropyReal q ρ) (𝓝[>] 1)
      (𝓝 (InformationTheory.shannonDiffEntropy ρ)) := by
  let bound : E → ℝ := fun x ↦ |ρ x * Real.log (ρ x)| + |((ρ x) ^ q₁ - ρ x) / (q₁ - 1)|
  have hbound_int : Integrable bound volume :=
    hint_log.abs.add ((hint₁.sub hρ.integrable).div_const (q₁ - 1)).abs
  have hq_mem : ∀ᶠ q in 𝓝[>] (1 : ℝ), q ∈ Set.Ioc (1 : ℝ) q₁ := by
    have hIio : Set.Iio q₁ ∈ 𝓝 (1 : ℝ) := Iio_mem_nhds hq₁
    filter_upwards [nhdsWithin_le_nhds hIio, self_mem_nhdsWithin] with q hq_hi hq_lo
    exact ⟨hq_lo, hq_hi.le⟩
  have hF_meas : ∀ᶠ q in 𝓝[>] (1 : ℝ),
      AEStronglyMeasurable (fun x : E ↦ ((ρ x) ^ q - ρ x) / (q - 1)) volume := by
    filter_upwards [hq_mem] with q ⟨hq_lo, _⟩
    have hsub : AEStronglyMeasurable (fun x : E ↦ (ρ x) ^ q - ρ x) volume :=
      ((Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
        hρ.integrable.aestronglyMeasurable).sub hρ.integrable.aestronglyMeasurable
    simpa only [div_eq_mul_inv] using hsub.mul_const (q - 1)⁻¹
  have h_bound : ∀ᶠ q in 𝓝[>] (1 : ℝ),
      ∀ᵐ x ∂volume, ‖((ρ x) ^ q - ρ x) / (q - 1)‖ ≤ bound x := by
    filter_upwards [hq_mem] with q ⟨hq_lo, hq_hi⟩
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_rpow_sub_div_le_of_one_lt (hρ.nonneg x) hq_lo hq_hi
  have h_lim : ∀ᵐ x ∂volume, Tendsto (fun q : ℝ ↦ ((ρ x) ^ q - ρ x) / (q - 1))
      (𝓝[>] 1) (𝓝 (ρ x * Real.log (ρ x))) :=
    Eventually.of_forall fun x ↦
      (tendsto_rpow_sub_div_sub_one (hρ.nonneg x)).mono_left
        (nhdsWithin_mono 1 fun _ h ↦ ne_of_gt h)
  have htend := tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound hbound_int
    h_lim
  have htend_neg := htend.neg
  have hshannon : -(∫ x : E, ρ x * Real.log (ρ x)) = InformationTheory.shannonDiffEntropy ρ := by
    rw [InformationTheory.shannonDiffEntropy_def, ← integral_neg]
  rw [hshannon] at htend_neg
  refine htend_neg.congr' ?_
  filter_upwards [hq_mem] with q ⟨hq_lo, hq_hi⟩
  have hq_int : Integrable (fun x : E ↦ (ρ x) ^ q) volume := by
    have hdom := hρ.integrable.add hint₁
    have hmeas : AEStronglyMeasurable (fun x : E ↦ (ρ x) ^ q) volume :=
      (Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
        hρ.integrable.aestronglyMeasurable
    refine hdom.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hρ.nonneg x) q)]
    simpa [Real.rpow_one] using
      rpow_le_rpow_add_rpow (hρ.nonneg x) zero_lt_one hq_lo.le hq_hi
  rw [tsallisEntropyReal_of_ne_one hq_lo.ne', integral_div, integral_sub hq_int hρ.integrable,
    hρ.integral_eq_one]
  ring

/-- The nonlinear power-transformed density $u_t := (u_\delta)_t := \phi_t^{1/(1+\delta)}$. -/
@[expose] def transformedDensity (δ : ℝ) (φ₀ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (heatFlow φ₀ t x) ^ ((1 : ℝ) / (1 + δ))

/-- Definitional unfolding of `transformedDensity`. -/
theorem transformedDensity_def (δ : ℝ) (φ₀ : E → ℝ) (t : ℝ) (x : E) :
    transformedDensity δ φ₀ t x = (heatFlow φ₀ t x) ^ ((1 : ℝ) / (1 + δ)) := rfl

/-- Pointwise formula for `transformedDensity`. -/
@[simp]
theorem transformedDensity_apply (δ : ℝ) (φ₀ : E → ℝ) (t : ℝ) (x : E) :
    transformedDensity δ φ₀ t x = (heatFlow φ₀ t x) ^ ((1 : ℝ) / (1 + δ)) := rfl

end MeasureDefs

section PureEuclideanDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Squared Frobenius norm $\|\nabla^2 f(x)\|^2 = \sum_{i,j} (\partial_{ij} f(x))^2$ of the
second Fréchet derivative of $f : E \to \mathbb{R}$ in the standard orthonormal basis of $E$. -/
@[expose] def hessianFrobNormSq (f : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
    (iteratedFDeriv ℝ 2 f x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j]) ^ 2

/-- Definitional unfolding of `hessianFrobNormSq`. -/
theorem hessianFrobNormSq_def (f : E → ℝ) (x : E) :
    hessianFrobNormSq f x = ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
      (iteratedFDeriv ℝ 2 f x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j]) ^ 2 := rfl

/-- `hessianFrobNormSq` is always nonnegative. -/
theorem hessianFrobNormSq_nonneg (f : E → ℝ) (x : E) :
    0 ≤ hessianFrobNormSq f x := by
  rw [hessianFrobNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- In dimension $1$, the squared Frobenius norm of the Hessian equals the square of the
Laplacian: $\|\nabla^2 f(x)\|^2 = (\Delta f(x))^2$. -/
theorem hessianFrobNormSq_finrank_one (hdim : finrank ℝ E = 1) (f : E → ℝ) (x : E) :
    hessianFrobNormSq f x = (Δ f x) ^ 2 := by
  rw [hessianFrobNormSq_def, laplacian_eq_traceL_iteratedFDeriv]
  simp only [sum_apply, ContinuousMultilinearMap.apply_apply]
  have hcard : Fintype.card (Fin (finrank ℝ E)) = 1 := by simp [hdim]
  have hsub : Subsingleton (Fin (finrank ℝ E)) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  obtain ⟨i₀⟩ : Nonempty (Fin (finrank ℝ E)) := Fintype.card_pos_iff.mp (by omega)
  have huniv : (Finset.univ : Finset (Fin (finrank ℝ E))) = {i₀} := by
    ext i
    simp [Subsingleton.elim i i₀]
  simp [huniv]

end PureEuclideanDefs

section HeatKernelRatioDef

/-- Polynomial ratio bound $Q_t(z)$ controlling first, second, and third spatial derivatives of
the heat kernel $p_t(z)$ relative to $p_t(z)$ itself:
$Q_t(z) := \sum_{m=1}^3 \|\mathrm{D}^m p_t(z)\| / p_t(z)$ (set to `0` for $t \le 0$). -/
@[expose] def heatKernelDerivRatioBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (z : E) : ℝ :=
  if 0 < t then
    (‖iteratedFDeriv ℝ 1 (heatKernel t : E → ℝ) z‖ +
      ‖iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z‖ +
      ‖iteratedFDeriv ℝ 3 (heatKernel t : E → ℝ) z‖) / heatKernel t z
  else 0

/-- Definitional unfolding of `heatKernelDerivRatioBound`. -/
theorem heatKernelDerivRatioBound_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (z : E) :
    heatKernelDerivRatioBound E t z =
      if 0 < t then
        (‖iteratedFDeriv ℝ 1 (heatKernel t : E → ℝ) z‖ +
          ‖iteratedFDeriv ℝ 2 (heatKernel t : E → ℝ) z‖ +
          ‖iteratedFDeriv ℝ 3 (heatKernel t : E → ℝ) z‖) / heatKernel t z
      else 0 := rfl

/-- `heatKernelDerivRatioBound` is always nonnegative. -/
theorem heatKernelDerivRatioBound_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (t : ℝ) (z : E) :
    0 ≤ heatKernelDerivRatioBound E t z := by
  rw [heatKernelDerivRatioBound_def]
  split_ifs with ht
  · exact div_nonneg (by positivity) (heatKernel_pos ht z).le
  · exact le_rfl

end HeatKernelRatioDef

section BasicHeatFlowProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- For $t > 0$ and any probability density $\phi_0$, the heat flow $\phi_t(x)$ is strictly
positive everywhere on $E$. -/
theorem heatFlow_pos {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    {t : ℝ} (ht : 0 < t) (x : E) : 0 < heatFlow φ₀ t x := by
  rw [heatFlow_apply]
  have hint : Integrable (fun y : E ↦ heatKernel t (x - y) * φ₀ y) volume := by
    have hbd : ∀ y : E, ‖heatKernel t (x - y) * φ₀ y‖ ≤
        (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) * φ₀ y := fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht _), abs_of_nonneg (hφ.nonneg y)]
      exact mul_le_mul_of_nonneg_right (heatKernel_le ht _) (hφ.nonneg y)
    refine Integrable.mono' (hφ.integrable.const_mul _) ?_ (Eventually.of_forall hbd)
    exact ((contDiff_heatKernel t (k := 0)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      hφ.integrable.aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[volume] fun y : E ↦ heatKernel t (x - y) * φ₀ y :=
    Eventually.of_forall fun y ↦ mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y)
  by_contra hle
  push Not at hle
  have heq0 : ∫ y : E, heatKernel t (x - y) * φ₀ y = 0 :=
    le_antisymm hle (integral_nonneg_of_ae hnonneg)
  have hae0 : (fun y : E ↦ heatKernel t (x - y) * φ₀ y) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp heq0
  have hφ0_ae : φ₀ =ᵐ[volume] 0 := hae0.mono fun y hy ↦ by
    dsimp only [Pi.zero_apply] at hy
    exact (mul_eq_zero.mp hy).resolve_left (heatKernel_pos ht _).ne'
  have hint1 : ∫ y : E, φ₀ y = 0 := by
    rw [integral_congr_ae hφ0_ae]
    simp
  linarith [hφ.integral_eq_one]

/-- Nonnegativity of `heatFlow φ₀ t x` for a probability density $\phi_0$ and $t > 0$. -/
theorem heatFlow_nonneg {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    {t : ℝ} (ht : 0 < t) (x : E) : 0 ≤ heatFlow φ₀ t x :=
  (heatFlow_pos hφ ht x).le

/-- Uniform $L^\infty$ upper bound on `heatFlow φ₀ t` for $t > 0$:
$\phi_t(x) \le (4\pi t)^{-d/2}$. -/
theorem heatFlow_le {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    {t : ℝ} (ht : 0 < t) (x : E) :
    heatFlow φ₀ t x ≤ (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) := by
  rw [heatFlow_apply]
  have hbd : ∀ y : E, heatKernel t (x - y) * φ₀ y ≤
      (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) * φ₀ y := fun y ↦
    mul_le_mul_of_nonneg_right (heatKernel_le ht _) (hφ.nonneg y)
  calc ∫ y : E, heatKernel t (x - y) * φ₀ y
      ≤ ∫ y : E, (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) * φ₀ y := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦
          mul_nonneg (heatKernel_pos ht _).le (hφ.nonneg y))
          (hφ.integrable.const_mul _) (Eventually.of_forall hbd)
    _ = (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) * ∫ y : E, φ₀ y := integral_const_mul _ _
    _ = (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2) := by rw [hφ.integral_eq_one, mul_one]

private lemma isProbabilityDensity_heatKernel {t : ℝ} (ht : 0 < t) :
    InformationTheory.IsProbabilityDensity (heatKernel t : E → ℝ) :=
  ⟨fun z ↦ (heatKernel_pos ht z).le, integrable_heatKernel ht, integral_heatKernel ht⟩

/-- Integrability of `heatFlow φ₀ t` on $E$ for any probability density $\phi_0$ and $t > 0$. -/
theorem integrable_heatFlow {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    {t : ℝ} (ht : 0 < t) : Integrable (heatFlow φ₀ t) volume := by
  rw [heatFlow_eq_densityConv]
  exact InformationTheory.integrable_densityConv (integrable_heatKernel ht) hφ.integrable

/-- Conservation of total mass along the heat flow: $\int_E \phi_t(x)\,dx = 1$ for $t > 0$. -/
theorem integral_heatFlow {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    {t : ℝ} (ht : 0 < t) : ∫ x : E, heatFlow φ₀ t x = 1 := by
  rw [heatFlow_eq_densityConv,
    InformationTheory.integral_densityConv (integrable_heatKernel ht) hφ.integrable,
    integral_heatKernel ht, hφ.integral_eq_one, mul_one]

/-- At every time $t > 0$, `heatFlow φ₀ t` is a probability density on $E$. -/
theorem isProbabilityDensity_heatFlow {φ₀ : E → ℝ}
    (hφ : InformationTheory.IsProbabilityDensity φ₀) {t : ℝ} (ht : 0 < t) :
    InformationTheory.IsProbabilityDensity (heatFlow φ₀ t) := by
  rw [heatFlow_eq_densityConv]
  exact InformationTheory.isProbabilityDensity_densityConv (isProbabilityDensity_heatKernel ht) hφ

/-- For every exponent $r \ge 1$ and $t > 0$, $(\phi_t)^r$ is Lebesgue-integrable on $E$
because $\phi_t \in L^1(E) \cap L^\infty(E)$. -/
theorem integrable_heatFlow_rpow {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : 1 ≤ r) :
    Integrable (fun x : E ↦ (heatFlow φ₀ t x) ^ r) volume := by
  set M := (4 * π * t) ^ (-(finrank ℝ E : ℝ) / 2)
  have hdom : ∀ x : E, ‖(heatFlow φ₀ t x) ^ r‖ ≤ M ^ (r - 1) * heatFlow φ₀ t x := fun x ↦ by
    have hnn := heatFlow_nonneg hφ ht x
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hnn r)]
    calc (heatFlow φ₀ t x) ^ r
        = (heatFlow φ₀ t x) ^ ((r - 1) + 1) := by ring_nf
      _ = (heatFlow φ₀ t x) ^ (r - 1) * (heatFlow φ₀ t x) ^ (1 : ℝ) :=
          rpow_add' hnn (by linarith)
      _ = (heatFlow φ₀ t x) ^ (r - 1) * heatFlow φ₀ t x := by rw [rpow_one]
      _ ≤ M ^ (r - 1) * heatFlow φ₀ t x :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow hnn (heatFlow_le hφ ht x) (by linarith)) hnn
  refine Integrable.mono' ((integrable_heatFlow hφ ht).const_mul _) ?_ (Eventually.of_forall hdom)
  exact (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ r)).comp_aestronglyMeasurable
    (integrable_heatFlow hφ ht).aestronglyMeasurable

/-- Positivity of `transformedDensity δ φ₀ t x` for $t > 0$. -/
theorem transformedDensity_pos {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    (δ : ℝ) {t : ℝ} (ht : 0 < t) (x : E) : 0 < transformedDensity δ φ₀ t x :=
  rpow_pos_of_pos (heatFlow_pos hφ ht x) _

/-- Nonnegativity of `transformedDensity δ φ₀ t x` for $t > 0$. -/
theorem transformedDensity_nonneg {φ₀ : E → ℝ} (hφ : InformationTheory.IsProbabilityDensity φ₀)
    (δ : ℝ) {t : ℝ} (ht : 0 < t) (x : E) : 0 ≤ transformedDensity δ φ₀ t x :=
  (transformedDensity_pos hφ δ ht x).le

end BasicHeatFlowProps

section EntropyPowerAndMatrixDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Heat flow $\phi_t = \nu * p_t$ starting from an arbitrary measure $\nu$ on $E$:
$(\nu * p_t)(x) = \int_E p_t(x - y)\,d\nu(y)$. -/
@[expose] def measureHeatFlow (ν : Measure E) (t : ℝ) (x : E) : ℝ :=
  ∫ y : E, heatKernel t (x - y) ∂ν

omit [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `measureHeatFlow`. -/
theorem measureHeatFlow_def (ν : Measure E) (t : ℝ) (x : E) :
    measureHeatFlow ν t x = ∫ y : E, heatKernel t (x - y) ∂ν := rfl

/-- When $\nu = \phi_0\,\mathrm{d}x$ for an integrable nonnegative density $\phi_0$,
`measureHeatFlow ν t` agrees with `heatFlow φ₀ t`. -/
theorem measureHeatFlow_withDensity_ofReal {φ₀ : E → ℝ}
    (hφ_nn : ∀ x : E, 0 ≤ φ₀ x) (hφ_int : Integrable φ₀ volume) (t : ℝ) (x : E) :
    measureHeatFlow (volume.withDensity fun y : E ↦ ENNReal.ofReal (φ₀ y)) t x =
      heatFlow φ₀ t x := by
  rw [measureHeatFlow_def, heatFlow_apply,
    integral_withDensity_eq_integral_toReal_smul₀ hφ_int.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hφ_nn y), mul_comm]

/-- For the Dirac point mass $\delta_0$, `measureHeatFlow (Measure.dirac 0) t = heatKernel t`. -/
@[simp]
theorem measureHeatFlow_dirac_zero (t : ℝ) (x : E) :
    measureHeatFlow (Measure.dirac (0 : E)) t x = heatKernel t x := by
  simp [measureHeatFlow_def]

/-- **Definition 2 — Tsallis Entropy Power**:
for $q \in (0, 1) \cup (1, \infty)$ and $\mu > 0$, $N_{q,\mu}(\rho) = \exp(\frac{\mu}{d}
S_q(\rho))$;
at $q = 1$, $N_{1,\mu}(\rho) = \exp(\frac{\mu}{d} H(\rho))$ (`0` if `finrank ℝ E = 0`). -/
@[expose] def tsallisEntropyPower (q μ : ℝ) (ρ : E → ℝ) : ℝ :=
  if finrank ℝ E = 0 then 0
  else Real.exp ((μ / (finrank ℝ E : ℝ)) * tsallisEntropyReal q ρ)

/-- Definitional unfolding of `tsallisEntropyPower`. -/
theorem tsallisEntropyPower_def (q μ : ℝ) (ρ : E → ℝ) :
    tsallisEntropyPower q μ ρ =
      if finrank ℝ E = 0 then 0
      else Real.exp ((μ / (finrank ℝ E : ℝ)) * tsallisEntropyReal q ρ) := rfl

/-- Formula for `tsallisEntropyPower` in positive dimension `0 < finrank ℝ E`. -/
theorem tsallisEntropyPower_of_finrank_pos (hdim : 0 < finrank ℝ E)
    (q μ : ℝ) (ρ : E → ℝ) :
    tsallisEntropyPower q μ ρ =
      Real.exp ((μ / (finrank ℝ E : ℝ)) * tsallisEntropyReal q ρ) := by
  simp [tsallisEntropyPower_def, hdim.ne']

/-- Strict positivity of `tsallisEntropyPower` in positive dimension. -/
theorem tsallisEntropyPower_pos (hdim : 0 < finrank ℝ E) (q μ : ℝ) (ρ : E → ℝ) :
    0 < tsallisEntropyPower q μ ρ := by
  rw [tsallisEntropyPower_of_finrank_pos hdim]
  exact Real.exp_pos _

/-- Nonnegativity of `tsallisEntropyPower`. -/
theorem tsallisEntropyPower_nonneg (q μ : ℝ) (ρ : E → ℝ) :
    0 ≤ tsallisEntropyPower q μ ρ := by
  rw [tsallisEntropyPower_def]
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- At $q = 1$ and $\mu = 2$, `tsallisEntropyPower 1 2 ρ` coincides identically with
`InformationTheory.shannonEntropyPower ρ`. -/
@[simp]
theorem tsallisEntropyPower_one_two (ρ : E → ℝ) :
    tsallisEntropyPower 1 2 ρ = InformationTheory.shannonEntropyPower ρ := by
  rw [tsallisEntropyPower_def, InformationTheory.shannonEntropyPower_def, tsallisEntropyReal_one]

/-- At $q = 1$, `tsallisEntropyPower 1 μ ρ` uses the Shannon differential entropy $H(\rho)$. -/
@[simp]
theorem tsallisEntropyPower_one (hdim : 0 < finrank ℝ E) (μ : ℝ) (ρ : E → ℝ) :
    tsallisEntropyPower 1 μ ρ =
      Real.exp ((μ / (finrank ℝ E : ℝ)) * InformationTheory.shannonDiffEntropy ρ) := by
  rw [tsallisEntropyPower_of_finrank_pos hdim, tsallisEntropyReal_one]

/-- For $q \ne 1$, `tsallisEntropyPower q μ ρ = exp((μ/d) (1 - ∫ ρ^q) / (q - 1))`. -/
theorem tsallisEntropyPower_of_ne_one (hdim : 0 < finrank ℝ E) {q : ℝ} (hq : q ≠ 1)
    (μ : ℝ) (ρ : E → ℝ) :
    tsallisEntropyPower q μ ρ =
      Real.exp ((μ / (finrank ℝ E : ℝ)) * ((1 - ∫ x : E, (ρ x) ^ q) / (q - 1))) := by
  rw [tsallisEntropyPower_of_finrank_pos hdim, tsallisEntropyReal_of_ne_one hq]

/-- Two-sided Shannon limit of Tsallis entropy power:
$\lim_{q \to 1} N_{q,\mu}(\rho) = N_{1,\mu}(\rho)$. -/
theorem tendsto_tsallisEntropyPower_nhdsNE_one (hdim : 0 < finrank ℝ E) {ρ : E → ℝ}
    (hρ : InformationTheory.IsProbabilityDensity ρ) (μ : ℝ)
    {q₀ q₁ : ℝ} (hq₀0 : 0 < q₀) (hq₀1 : q₀ < 1) (hq₁ : 1 < q₁)
    (hint₀ : Integrable (fun x : E ↦ (ρ x) ^ q₀) volume)
    (hint₁ : Integrable (fun x : E ↦ (ρ x) ^ q₁) volume) :
    Tendsto (fun q : ℝ ↦ tsallisEntropyPower q μ ρ) (𝓝[≠] 1)
      (𝓝 (tsallisEntropyPower 1 μ ρ)) := by
  have hS := tendsto_tsallisEntropyReal_nhdsNE_one hρ hq₀0 hq₀1 hq₁ hint₀ hint₁
  have hcont : Continuous (fun s : ℝ ↦ Real.exp ((μ / (finrank ℝ E : ℝ)) * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcomp := hcont.continuousAt.tendsto.comp hS
  rw [tsallisEntropyPower_one hdim]
  refine hcomp.congr' (Eventually.of_forall fun q ↦ ?_)
  simp [tsallisEntropyPower_of_finrank_pos hdim]

/-- One-sided Shannon limit of Tsallis entropy power:
$\lim_{q \to 1^+} N_{q,\mu}(\rho) = N_{1,\mu}(\rho)$. -/
theorem tendsto_tsallisEntropyPower_nhdsGT_one (hdim : 0 < finrank ℝ E) {ρ : E → ℝ}
    (hρ : InformationTheory.IsProbabilityDensity ρ) (μ : ℝ)
    {q₁ : ℝ} (hq₁ : 1 < q₁)
    (hint₁ : Integrable (fun x : E ↦ (ρ x) ^ q₁) volume)
    (hint_log : Integrable (fun x : E ↦ ρ x * Real.log (ρ x)) volume) :
    Tendsto (fun q : ℝ ↦ tsallisEntropyPower q μ ρ) (𝓝[>] 1)
      (𝓝 (tsallisEntropyPower 1 μ ρ)) := by
  have hS := tendsto_tsallisEntropyReal_nhdsGT_one hρ hq₁ hint₁ hint_log
  have hcont : Continuous (fun s : ℝ ↦ Real.exp ((μ / (finrank ℝ E : ℝ)) * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcomp := hcont.continuousAt.tendsto.comp hS
  rw [tsallisEntropyPower_one hdim]
  refine hcomp.congr' (Eventually.of_forall fun q ↦ ?_)
  simp [tsallisEntropyPower_of_finrank_pos hdim]

/-- Squared Frobenius norm of an $n \times n$ real matrix: $\|M\|_F^2 = \sum_{i,j} M_{ij}^2$. -/
@[expose] def matrixFrobNormSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2

/-- Definitional unfolding of `matrixFrobNormSq`. -/
theorem matrixFrobNormSq_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobNormSq M = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := rfl

/-- `matrixFrobNormSq` is always nonnegative. -/
theorem matrixFrobNormSq_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ matrixFrobNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expansion of $\|P - c Q\|_F^2$:
$\|P - c Q\|_F^2 = \|P\|_F^2 - 2 c \sum_{i,j} P_{ij} Q_{ij} + c^2 \|Q\|_F^2$. -/
theorem matrixFrobNormSq_sub_smul {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    matrixFrobNormSq (P - c • Q) =
      matrixFrobNormSq P - 2 * c * (∑ i : Fin n, ∑ j : Fin n, P i j * Q i j) +
        c ^ 2 * matrixFrobNormSq Q := by
  simp only [matrixFrobNormSq_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Hessian matrix $P_{ij}(x) := \partial_{ij} f(x)$ in `stdOrthonormalBasis ℝ E`. -/
@[expose] def hessianMatrix (f : E → ℝ) (x : E) :
    Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  Matrix.of fun i j ↦
    iteratedFDeriv ℝ 2 f x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j]

/-- Rank-one gradient outer product matrix
$(\nabla f \otimes \nabla f)_{ij}(x) := \partial_i f(x) \partial_j f(x)$ in
`stdOrthonormalBasis ℝ E`. -/
@[expose] def gradOuterMatrix (f : E → ℝ) (x : E) :
    Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ f x (stdOrthonormalBasis ℝ E i) * fderiv ℝ f x (stdOrthonormalBasis ℝ E j)

omit [MeasurableSpace E] [BorelSpace E] in
/-- `matrixFrobNormSq (hessianMatrix f x) = hessianFrobNormSq f x`. -/
theorem matrixFrobNormSq_hessianMatrix (f : E → ℝ) (x : E) :
    matrixFrobNormSq (hessianMatrix f x) = hessianFrobNormSq f x := rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- Trace of `hessianMatrix f x` equals `Δ f x`. -/
theorem trace_hessianMatrix (f : E → ℝ) (x : E) :
    (hessianMatrix f x).trace = Δ f x := by
  rw [laplacian_eq_traceL_iteratedFDeriv]
  simp [Matrix.trace, hessianMatrix]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Trace of `gradOuterMatrix f x` equals `‖∇ f x‖ ^ 2`. -/
theorem trace_gradOuterMatrix (f : E → ℝ) (x : E) :
    (gradOuterMatrix f x).trace = ‖∇ f x‖ ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  have hnorm : ‖∇ f x‖ ^ 2 = ∑ i : Fin (finrank ℝ E), (fderiv ℝ f x (b i)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (∇ f x) (∇ f x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [gradient, real_inner_comm _ (b i), InnerProductSpace.toDual_symm_apply]
    ring
  rw [hnorm]
  simp [Matrix.trace, gradOuterMatrix, b, sq]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Squared Frobenius norm of `gradOuterMatrix f x` equals `‖∇ f x‖ ^ 4`. -/
theorem matrixFrobNormSq_gradOuterMatrix (f : E → ℝ) (x : E) :
    matrixFrobNormSq (gradOuterMatrix f x) = ‖∇ f x‖ ^ 4 := by
  rw [matrixFrobNormSq_def]
  have htr : (gradOuterMatrix f x).trace = ‖∇ f x‖ ^ 2 := trace_gradOuterMatrix f x
  have hsum : (∑ i : Fin (finrank ℝ E),
      (fderiv ℝ f x (stdOrthonormalBasis ℝ E i)) ^ 2) = ‖∇ f x‖ ^ 2 := by
    simpa [Matrix.trace, gradOuterMatrix, sq] using htr
  calc ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E), (gradOuterMatrix f x i j) ^ 2
      = ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
          (fderiv ℝ f x (stdOrthonormalBasis ℝ E i)) ^ 2 *
            (fderiv ℝ f x (stdOrthonormalBasis ℝ E j)) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [gradOuterMatrix, mul_pow]
    _ = (∑ i : Fin (finrank ℝ E), (fderiv ℝ f x (stdOrthonormalBasis ℝ E i)) ^ 2) *
          (∑ j : Fin (finrank ℝ E), (fderiv ℝ f x (stdOrthonormalBasis ℝ E j)) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ‖∇ f x‖ ^ 2 * ‖∇ f x‖ ^ 2 := by rw [hsum]
    _ = ‖∇ f x‖ ^ 4 := by ring

/-- **Tsallis--Fisher ($q$-Fisher) information** from Corollary 2 (`mm.tex:251`):
$$I_q(\rho) := \frac{4}{q} \int_E \|\nabla \rho^{q/2}\|^2\,dx.$$ -/
@[expose] def qFisherInfo (q : ℝ) (ρ : E → ℝ) : ℝ :=
  (4 / q) * ∫ x : E, ‖∇ (fun y : E ↦ (ρ y) ^ (q / 2)) x‖ ^ 2

/-- Definitional unfolding of `qFisherInfo`. -/
theorem qFisherInfo_def (q : ℝ) (ρ : E → ℝ) :
    qFisherInfo q ρ = (4 / q) * ∫ x : E, ‖∇ (fun y : E ↦ (ρ y) ^ (q / 2)) x‖ ^ 2 := rfl

/-- Nonnegativity of `qFisherInfo` for `0 ≤ q`. -/
theorem qFisherInfo_nonneg {q : ℝ} (hq : 0 ≤ q) (ρ : E → ℝ) :
    0 ≤ qFisherInfo q ρ := by
  rw [qFisherInfo_def]
  exact mul_nonneg (div_nonneg (by norm_num) hq) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Heat-kernel $L^q$ constant $K_{d,q} := q^{-d/2} (4\pi)^{-d(q-1)/2}$. -/
@[expose] def heatKernelLqConst (d : ℕ) (q : ℝ) : ℝ :=
  q ^ (-(d : ℝ) / 2) * (4 * π) ^ (-(d : ℝ) * (q - 1) / 2)

/-- Strict positivity of `heatKernelLqConst d q` for `0 < q`. -/
theorem heatKernelLqConst_pos (d : ℕ) {q : ℝ} (hq : 0 < q) :
    0 < heatKernelLqConst d q := by
  rw [heatKernelLqConst]
  positivity

/-- Explicit asymptotic entropy-power threshold $T_{d,q,\mu}$ from Section 5. -/
@[expose] def asymptoticEntropyPowerThreshold (d : ℕ) (q μ : ℝ) : ℝ :=
  if q ≤ 2 then
    (μ * heatKernelLqConst d q / ((d : ℝ) * (q - 1) + 2 * (2 - q))) ^
      (2 / ((d : ℝ) * (q - 1)))
  else
    (μ * heatKernelLqConst d q / ((d : ℝ) * (3 - q))) ^
      (2 / ((d : ℝ) * (q - 1)))

/-- Strict positivity of `asymptoticEntropyPowerThreshold d q μ` for `0 < d`, `1 < q < 3`,
`0 < μ`. -/
theorem asymptoticEntropyPowerThreshold_pos {d : ℕ} (hd : 0 < d) {q : ℝ}
    (hq1 : 1 < q) (hq3 : q < 3) {μ : ℝ} (hμ : 0 < μ) :
    0 < asymptoticEntropyPowerThreshold d q μ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hK : 0 < heatKernelLqConst d q := heatKernelLqConst_pos d (by linarith)
  rw [asymptoticEntropyPowerThreshold]
  split_ifs with hq2
  · have hden : 0 < (d : ℝ) * (q - 1) + 2 * (2 - q) := by
      have h1 : 0 < (d : ℝ) * (q - 1) := mul_pos hd_pos (by linarith)
      linarith
    exact Real.rpow_pos_of_pos (div_pos (mul_pos hμ hK) hden) _
  · have hden : 0 < (d : ℝ) * (3 - q) := mul_pos hd_pos (by linarith)
    exact Real.rpow_pos_of_pos (div_pos (mul_pos hμ hK) hden) _

/-- At $q = 2$, the two piecewise branches of `asymptoticEntropyPowerThreshold` coincide. -/
theorem asymptoticEntropyPowerThreshold_two (d : ℕ) (μ : ℝ) :
    asymptoticEntropyPowerThreshold d 2 μ =
      (μ * heatKernelLqConst d 2 / (d : ℝ)) ^ (2 / (d : ℝ)) := by
  simp [asymptoticEntropyPowerThreshold]
  norm_num

end EntropyPowerAndMatrixDefs

end Papers.arxiv_2601_12944
