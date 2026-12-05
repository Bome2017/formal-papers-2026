module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import Mathlib.Probability.Kernel.Condexp
public import Papers.arxiv_2610_11388.ApproxEProcess
public import Papers.arxiv_2610_11388.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Double Robustness and Type-I Error Inflation for Coin-Betting E-Processes

This module formalizes the null analysis under estimated model-X conditional kernels for Angel
Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, *"Sequential Conditional
Independence Testing with Machine Learning Models"* (`arXiv:2610.11388v1`), under standard Lean
axioms:

- **Excess risk and reference-loss cancellation**: `excessRisk` measuring the loss discrepancy
  relative to an $X$-independent reference predictor $m_0(Z)$, together with exact fiberwise and
  joint composition-product reference-loss cancellation lemmas.
- **Double robustness**: product error bounds on the excess-risk discrepancy between an estimated
  kernel $K_n$ and the true conditional kernel $K$ under Lipschitz convergence ($1$-Wasserstein),
  uniform convergence (canonical normalized total variation `probTvDist`), and $L^2$ convergence
  (expected Pearson $\chi^2$ divergence), including a conditional-on-$\mathcal{F}_{n-1}$ $L^2$
  version.
- **Type-I error inflation and triple robustness**: one-step conditional expectation inflation
  bounds for both derandomized (`cbRBEVal`) and randomized (`cbEVal`) coin-betting ML e-variables,
  and end-to-end finite-horizon type-I error inflation theorems wiring all three scenarios of
  `Proposition \ref{prop:double_robust}` (Lipschitz $1$-Wasserstein, uniform `probTvDist` with
  factor $2$, and $L^2$ $\chi^2$-divergence) into adaptive (`c n`) and fixed-$\lambda$ sequential
  coin-betting e-processes, plus the small-sum linearized bound.

## Main declarations

- `excessRisk`, `excessRisk_def`, `excessRisk_apply`, `measurable_excessRisk`,
  `measurable_excessRisk_left`, `integral_loss_sub_eq_excessRisk`,
  `integral_compProd_loss_sub_eq_excessRisk`.
- `prop_double_robust_lipschitz_of_integrable`, `prop_double_robust_lipschitz`,
  `prop_double_robust_uniform`, `prop_double_robust_l2`, `prop_double_robust_l2_condExp`,
  `abs_integral_compProd_excessRisk_sub_le_lipschitz`,
  `abs_integral_compProd_excessRisk_sub_le_uniform`.
- `condExp_cbRBEVal_indicator_le`, `condExp_cbEVal_indicator_le`,
  `isMarginalApproxEProcess_coinBetting`, `isApproxEProcess_coinBetting`.
- `thm_antisymmetric_type_I_lipschitz_cbRBEVal`, `thm_antisymmetric_type_I_lipschitz_cbEVal`,
  `thm_antisymmetric_type_I_lipschitz`, `thm_antisymmetric_type_I_uniform_cbRBEVal`,
  `thm_antisymmetric_type_I_uniform_cbEVal`, `thm_antisymmetric_type_I_uniform`,
  `thm_antisymmetric_type_I_l2_cbRBEVal`, `thm_antisymmetric_type_I_l2_cbEVal`,
  `thm_antisymmetric_type_I_l2`, `thm_antisymmetric_type_I_l2_linear`.

## Source correspondence

- Section 4: `excessRisk`, `integral_loss_sub_eq_excessRisk`,
  `integral_compProd_loss_sub_eq_excessRisk`.
- Section 4.1 and Appendix C.6.2:
  `prop_double_robust_lipschitz_of_integrable`, `prop_double_robust_lipschitz`,
  `prop_double_robust_uniform`, `prop_double_robust_l2`, `prop_double_robust_l2_condExp`,
  `abs_integral_compProd_excessRisk_sub_le_lipschitz`,
  `abs_integral_compProd_excessRisk_sub_le_uniform`.
- Section 4.2 and Appendix C.6.3:
  `condExp_cbRBEVal_indicator_le`, `condExp_cbEVal_indicator_le`,
  `thm_antisymmetric_type_I_lipschitz_cbRBEVal`, `thm_antisymmetric_type_I_lipschitz_cbEVal`,
  `thm_antisymmetric_type_I_lipschitz`, `thm_antisymmetric_type_I_uniform_cbRBEVal`,
  `thm_antisymmetric_type_I_uniform_cbEVal`, `thm_antisymmetric_type_I_uniform`,
  `thm_antisymmetric_type_I_l2_cbRBEVal`, `thm_antisymmetric_type_I_l2_cbEVal`,
  `thm_antisymmetric_type_I_l2`, `thm_antisymmetric_type_I_l2_linear`.

## Formalization Notes

None.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

/-! ### 1. Excess risk and reference-loss cancellation -/

section ExcessRisk

/-- **Excess risk** `r(x, y, z) = l (mhat (x, z), y) - l (m0 z, y)` measuring the loss discrepancy
between a fitted predictor `mhat` and an `X`-independent reference predictor `m0`. -/
@[expose] def excessRisk {𝓧 𝓨 𝓨' 𝓩 : Type*} (mhat : 𝓧 × 𝓩 → 𝓨') (m0 : 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) (p : 𝓧 × 𝓨 × 𝓩) : ℝ :=
  l (mhat (p.1, p.2.2), p.2.1) - l (m0 p.2.2, p.2.1)

/-- Definitional expansion of `excessRisk`. -/
lemma excessRisk_def {𝓧 𝓨 𝓨' 𝓩 : Type*} (mhat : 𝓧 × 𝓩 → 𝓨') (m0 : 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) (p : 𝓧 × 𝓨 × 𝓩) :
    excessRisk mhat m0 l p = l (mhat (p.1, p.2.2), p.2.1) - l (m0 p.2.2, p.2.1) := rfl

/-- Pointwise evaluation of `excessRisk`. -/
@[simp, grind =]
lemma excessRisk_apply {𝓧 𝓨 𝓨' 𝓩 : Type*} (mhat : 𝓧 × 𝓩 → 𝓨') (m0 : 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) (x : 𝓧) (y : 𝓨) (z : 𝓩) :
    excessRisk mhat m0 l (x, y, z) = l (mhat (x, z), y) - l (m0 z, y) := rfl

/-- Joint measurability of `excessRisk`. -/
theorem measurable_excessRisk {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓨'] [MeasurableSpace 𝓩] {mhat : 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'}
    {l : 𝓨' × 𝓨 → ℝ} (hmhat : Measurable mhat) (hm0 : Measurable m0) (hl : Measurable l) :
    Measurable (excessRisk mhat m0 l) := by
  have h1 : Measurable fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (mhat (p.1, p.2.2), p.2.1) :=
    hl.comp ((hmhat.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
      (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m0 p.2.2, p.2.1) :=
    hl.comp ((hm0.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd))
  exact h1.sub h2

/-- Fiberwise measurability of `x ↦ excessRisk mhat m0 l (x, y, z)`. -/
theorem measurable_excessRisk_left {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧]
    {mhat : 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {y : 𝓨} {z : 𝓩}
    (h : Measurable fun x ↦ l (mhat (x, z), y)) :
    Measurable fun x ↦ excessRisk mhat m0 l (x, y, z) := by
  simpa only [excessRisk_apply] using h.sub_const (l (m0 z, y))

/-- **Fiberwise reference-loss cancellation**: for Markov kernels `Kn` and `K`, subtracting the
`X`-independent reference loss `l (m0 z, y)` leaves the difference of conditional expected losses
unchanged. -/
theorem integral_loss_sub_eq_excessRisk {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓩] (Kn K : Kernel 𝓩 𝓧) [IsMarkovKernel Kn] [IsMarkovKernel K]
    (mhat : 𝓧 × 𝓩 → 𝓨') (m0 : 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (y : 𝓨) (z : 𝓩)
    (hKn : Integrable (fun x' ↦ l (mhat (x', z), y)) (Kn z))
    (hK : Integrable (fun x ↦ l (mhat (x, z), y)) (K z)) :
    (∫ x', l (mhat (x', z), y) ∂Kn z) - (∫ x, l (mhat (x, z), y) ∂K z) =
      (∫ x', excessRisk mhat m0 l (x', y, z) ∂Kn z) -
        (∫ x, excessRisk mhat m0 l (x, y, z) ∂K z) := by
  simp only [excessRisk_apply]
  rw [integral_sub hKn (integrable_const _), integral_sub hK (integrable_const _)]
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
  ring

private lemma integrable_comp_fst_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] (κ : Kernel α β) [IsMarkovKernel κ] {f : α → ℝ}
    (hf : Integrable f μ) : Integrable (fun q : α × β ↦ f q.1) (μ ⊗ₘ κ) :=
  ((Measure.fst_compProd μ κ).symm ▸ hf).comp_measurable measurable_fst

private lemma integral_comp_fst_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] (κ : Kernel α β) [IsMarkovKernel κ] {f : α → ℝ}
    (hf : Integrable f μ) : ∫ q : α × β, f q.1 ∂(μ ⊗ₘ κ) = ∫ a, f a ∂μ := by
  have hmap : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  calc ∫ q : α × β, f q.1 ∂(μ ⊗ₘ κ)
      = ∫ a, f a ∂((μ ⊗ₘ κ).map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable (hmap.symm ▸ hf).aestronglyMeasurable).symm
    _ = ∫ a, f a ∂μ := by rw [hmap]

/-- **Joint composition-product reference-loss cancellation**: for a finite `(Y, Z)`-marginal
`P_YZ` and Markov kernels `Kn, K : Kernel 𝓩 𝓧`, subtracting `l (m0 z, y)` cancels between
`P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn` and `P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K`. -/
theorem integral_compProd_loss_sub_eq_excessRisk {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {P_YZ : Measure (𝓨 × 𝓩)} [IsFiniteMeasure P_YZ]
    (Kn K : Kernel 𝓩 𝓧) [IsMarkovKernel Kn] [IsMarkovKernel K]
    (mhat : 𝓧 × 𝓩 → 𝓨') (m0 : 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (hKn : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat (q.2, q.1.2), q.1.1))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn))
    (hK : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat (q.2, q.1.2), q.1.1))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))
    (hm0 : Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ) :
    (∫ q, l (mhat (q.2, q.1.2), q.1.1) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn)) -
        (∫ q, l (mhat (q.2, q.1.2), q.1.1) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K)) =
      (∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn)) -
        (∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K)) := by
  simp only [excessRisk_apply]
  have hm0_Kn := integrable_comp_fst_compProd (Kernel.prodMkLeft 𝓨 Kn) hm0
  have hm0_K := integrable_comp_fst_compProd (Kernel.prodMkLeft 𝓨 K) hm0
  rw [integral_sub hKn hm0_Kn, integral_sub hK hm0_K,
    integral_comp_fst_compProd (Kernel.prodMkLeft 𝓨 Kn) hm0,
    integral_comp_fst_compProd (Kernel.prodMkLeft 𝓨 K) hm0]
  ring

end ExcessRisk

/-! ### 2. Double robustness under Lipschitz, uniform, and `L²` convergence -/

section DoubleRobustness

/-- **Double robustness under Lipschitz convergence (integrable form)**: when
`x ↦ excessRisk mhat m0 l (x, y, z)` is `b (z, y)`-Lipschitz (`0 ≤ b (z, y)`) and integrable under
`Kn z` and `K z` with finite `1`-Wasserstein distance, the fiberwise excess-risk expectation gap is
at most `(wassersteinEDist 1 (Kn z) (K z)).toReal * b (z, y)`. -/
theorem prop_double_robust_lipschitz_of_integrable {𝓧 𝓨 𝓨' 𝓩 : Type*} [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] {Kn K : Kernel 𝓩 𝓧}
    {mhat : 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {b : 𝓩 × 𝓨 → ℝ} {z : 𝓩} {y : 𝓨}
    (hKn : Integrable (fun x' ↦ excessRisk mhat m0 l (x', y, z)) (Kn z))
    (hK : Integrable (fun x ↦ excessRisk mhat m0 l (x, y, z)) (K z))
    (hW : TauCeti.wassersteinEDist 1 (Kn z) (K z) ≠ ⊤) (hb : 0 ≤ b (z, y))
    (hlip : ∀ x x',
      |excessRisk mhat m0 l (x, y, z) - excessRisk mhat m0 l (x', y, z)| ≤ b (z, y) * dist x x') :
    |(∫ x', excessRisk mhat m0 l (x', y, z) ∂Kn z) -
        (∫ x, excessRisk mhat m0 l (x, y, z) ∂K z)| ≤
      (TauCeti.wassersteinEDist 1 (Kn z) (K z)).toReal * b (z, y) :=
  abs_integral_sub_integral_le_wasserstein_one_mul_of_integrable hKn hK hW hb hlip

/-- **Double robustness under Lipschitz convergence**: for Markov kernels `Kn, K` with finite first
moments at `z` and `b (z, y)`-Lipschitz `x ↦ excessRisk mhat m0 l (x, y, z)` (`0 ≤ b (z, y)`), the
fiberwise excess-risk expectation gap is at most
`(wassersteinEDist 1 (Kn z) (K z)).toReal * b (z, y)`. -/
theorem prop_double_robust_lipschitz {𝓧 𝓨 𝓨' 𝓩 : Type*} [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓧] [OpensMeasurableSpace 𝓧] [SecondCountableTopology 𝓧] [MeasurableSpace 𝓩]
    {Kn K : Kernel 𝓩 𝓧} [IsMarkovKernel Kn] [IsMarkovKernel K]
    {mhat : 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {b : 𝓩 × 𝓨 → ℝ} {z : 𝓩} {y : 𝓨}
    (hKn : TauCeti.HasFiniteMoment 1 (Kn z)) (hK : TauCeti.HasFiniteMoment 1 (K z))
    (hb : 0 ≤ b (z, y))
    (hlip : ∀ x x',
      |excessRisk mhat m0 l (x, y, z) - excessRisk mhat m0 l (x', y, z)| ≤ b (z, y) * dist x x') :
    |(∫ x', excessRisk mhat m0 l (x', y, z) ∂Kn z) -
        (∫ x, excessRisk mhat m0 l (x, y, z) ∂K z)| ≤
      (TauCeti.wassersteinEDist 1 (Kn z) (K z)).toReal * b (z, y) :=
  abs_integral_sub_integral_le_wasserstein_one_mul hKn hK hb hlip

/-- **Double robustness under uniform convergence**: for Markov kernels `Kn, K`, when
`x ↦ excessRisk mhat m0 l (x, y, z)` is measurable and bounded in absolute value by `b (z, y)`, the
fiberwise excess-risk expectation gap is at most `2 * probTvDist (Kn z) (K z) * b (z, y)`. -/
theorem prop_double_robust_uniform {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]
    {Kn K : Kernel 𝓩 𝓧} [IsMarkovKernel Kn] [IsMarkovKernel K]
    {mhat : 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {b : 𝓩 × 𝓨 → ℝ} {z : 𝓩} {y : 𝓨}
    (hmeas : Measurable fun x ↦ excessRisk mhat m0 l (x, y, z))
    (hb : ∀ x, |excessRisk mhat m0 l (x, y, z)| ≤ b (z, y)) :
    |(∫ x', excessRisk mhat m0 l (x', y, z) ∂Kn z) -
        (∫ x, excessRisk mhat m0 l (x, y, z) ∂K z)| ≤
      2 * probTvDist (Kn z) (K z) * b (z, y) := by
  obtain ⟨x0⟩ : Nonempty 𝓧 := Measure.nonempty_of_neZero (K z)
  have hB : 0 ≤ b (z, y) := (abs_nonneg _).trans (hb x0)
  exact (abs_integral_sub_integral_le_two_mul_probTvDist (Kn z) (K z) hmeas hB
    (Eventually.of_forall hb) (Eventually.of_forall hb)).trans_eq (by ring)

private lemma abs_integral_compProd_sub_le_integral_ae {𝓧 𝓨 𝓩 : Type*}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {P_YZ : Measure (𝓨 × 𝓩)}
    [IsFiniteMeasure P_YZ] {Kn K : Kernel 𝓩 𝓧} [IsMarkovKernel Kn] [IsMarkovKernel K]
    {r : 𝓧 × 𝓨 × 𝓩 → ℝ} {bound : 𝓨 × 𝓩 → ℝ}
    (hKn_int : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ r (q.2, q.1.1, q.1.2))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn))
    (hK_int : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ r (q.2, q.1.1, q.1.2))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))
    (hbound_int : Integrable bound P_YZ)
    (hae : ∀ᵐ yz ∂P_YZ, |(∫ x', r (x', yz.1, yz.2) ∂Kn yz.2) -
        (∫ x, r (x, yz.1, yz.2) ∂K yz.2)| ≤ bound yz) :
    |(∫ q, r (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn)) -
        (∫ q, r (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))| ≤
      ∫ yz, bound yz ∂P_YZ := by
  have h1 : Integrable (fun yz : 𝓨 × 𝓩 ↦ ∫ x', r (x', yz.1, yz.2) ∂Kn yz.2) P_YZ :=
    hKn_int.integral_compProd
  have h2 : Integrable (fun yz : 𝓨 × 𝓩 ↦ ∫ x, r (x, yz.1, yz.2) ∂K yz.2) P_YZ :=
    hK_int.integral_compProd
  rw [Measure.integral_compProd hKn_int, Measure.integral_compProd hK_int]
  simp only [Kernel.prodMkLeft_apply]
  rw [← integral_sub h1 h2]
  have habs_le : |∫ yz, ((∫ x', r (x', yz.1, yz.2) ∂Kn yz.2) -
      ∫ x, r (x, yz.1, yz.2) ∂K yz.2) ∂P_YZ| ≤
      ∫ yz, |(∫ x', r (x', yz.1, yz.2) ∂Kn yz.2) -
        ∫ x, r (x, yz.1, yz.2) ∂K yz.2| ∂P_YZ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun yz : 𝓨 × 𝓩 ↦ (∫ x', r (x', yz.1, yz.2) ∂Kn yz.2) -
        ∫ x, r (x, yz.1, yz.2) ∂K yz.2)
  exact habs_le.trans (integral_mono_ae (h1.sub h2).abs hbound_int hae)

/-- **Integrated Lipschitz double robustness**: integrating the fiberwise `1`-Wasserstein bound
over a `(Y, Z)`-marginal `P_YZ` bounds the joint composition-product excess-risk discrepancy by the
expected product `(wassersteinEDist 1 (Kn yz.2) (K yz.2)).toReal * b (yz.2, yz.1)`. -/
theorem abs_integral_compProd_excessRisk_sub_le_lipschitz {𝓧 𝓨 𝓨' 𝓩 : Type*} [PseudoMetricSpace 𝓧]
    [MeasurableSpace 𝓧] [OpensMeasurableSpace 𝓧] [SecondCountableTopology 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {P_YZ : Measure (𝓨 × 𝓩)} [IsFiniteMeasure P_YZ]
    {Kn K : Kernel 𝓩 𝓧} [IsMarkovKernel Kn] [IsMarkovKernel K]
    {mhat : 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {b : 𝓩 × 𝓨 → ℝ}
    (hKn_int : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk mhat m0 l (q.2, q.1.1, q.1.2))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn))
    (hK_int : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk mhat m0 l (q.2, q.1.1, q.1.2))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))
    (hKn_mom : ∀ᵐ yz ∂P_YZ, TauCeti.HasFiniteMoment 1 (Kn yz.2))
    (hK_mom : ∀ᵐ yz ∂P_YZ, TauCeti.HasFiniteMoment 1 (K yz.2))
    (hb_nn : ∀ᵐ yz ∂P_YZ, 0 ≤ b (yz.2, yz.1))
    (hlip : ∀ᵐ yz ∂P_YZ, ∀ x x',
      |excessRisk mhat m0 l (x, yz.1, yz.2) - excessRisk mhat m0 l (x', yz.1, yz.2)| ≤
        b (yz.2, yz.1) * dist x x')
    (hprod_int : Integrable
      (fun yz : 𝓨 × 𝓩 ↦ (TauCeti.wassersteinEDist 1 (Kn yz.2) (K yz.2)).toReal * b (yz.2, yz.1))
      P_YZ) :
    |(∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn)) -
        (∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))| ≤
      ∫ yz, (TauCeti.wassersteinEDist 1 (Kn yz.2) (K yz.2)).toReal * b (yz.2, yz.1) ∂P_YZ := by
  refine abs_integral_compProd_sub_le_integral_ae hKn_int hK_int hprod_int ?_
  filter_upwards [hKn_mom, hK_mom, hb_nn, hlip] with yz hm1 hm2 hnn hl using
    prop_double_robust_lipschitz hm1 hm2 hnn hl

/-- **Integrated uniform double robustness**: integrating the fiberwise total-variation bound over
a `(Y, Z)`-marginal `P_YZ` bounds the joint composition-product excess-risk discrepancy by the
expected product `2 * probTvDist (Kn yz.2) (K yz.2) * b (yz.2, yz.1)`. -/
theorem abs_integral_compProd_excessRisk_sub_le_uniform {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {P_YZ : Measure (𝓨 × 𝓩)} [IsFiniteMeasure P_YZ]
    {Kn K : Kernel 𝓩 𝓧} [IsMarkovKernel Kn] [IsMarkovKernel K]
    {mhat : 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {b : 𝓩 × 𝓨 → ℝ}
    (hKn_int : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk mhat m0 l (q.2, q.1.1, q.1.2))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn))
    (hK_int : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk mhat m0 l (q.2, q.1.1, q.1.2))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))
    (hmeas : ∀ᵐ yz ∂P_YZ, Measurable fun x ↦ excessRisk mhat m0 l (x, yz.1, yz.2))
    (hb : ∀ᵐ yz ∂P_YZ, ∀ x, |excessRisk mhat m0 l (x, yz.1, yz.2)| ≤ b (yz.2, yz.1))
    (hprod_int : Integrable
      (fun yz : 𝓨 × 𝓩 ↦ 2 * probTvDist (Kn yz.2) (K yz.2) * b (yz.2, yz.1)) P_YZ) :
    |(∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn)) -
        (∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))| ≤
      ∫ yz, 2 * probTvDist (Kn yz.2) (K yz.2) * b (yz.2, yz.1) ∂P_YZ := by
  refine abs_integral_compProd_sub_le_integral_ae hKn_int hK_int hprod_int ?_
  filter_upwards [hmeas, hb] with yz hm hbyz using prop_double_robust_uniform hm hbyz

/-- **Double robustness under `L²` convergence**: for a probability measure `P_YZ` on `𝓨 × 𝓩` and
Markov kernels `Kn, K : Kernel 𝓩 𝓧` with expected Pearson `χ²` divergence at most `a ^ 2` (`0 ≤ a`)
and `excessRisk` having `L²` norm squared at most `b ^ 2` (`0 ≤ b`) under
`P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K`, the joint excess-risk expectation gap is at most `a * b`. -/
theorem prop_double_robust_l2 {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] {P_YZ : Measure (𝓨 × 𝓩)} [IsProbabilityMeasure P_YZ]
    {Kn K : Kernel 𝓩 𝓧} [IsMarkovKernel Kn] [IsMarkovKernel K]
    {mhat : 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    (hχ_fin : ∀ᵐ yz ∂P_YZ, chiSqDiv (Kn yz.2) (K yz.2) ≠ ⊤)
    (hχ_int : Integrable (fun yz ↦ (chiSqDiv (Kn yz.2) (K yz.2)).toReal) P_YZ)
    (hr : MemLp (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk mhat m0 l (q.2, q.1.1, q.1.2)) 2
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_le : ∫ yz, (chiSqDiv (Kn yz.2) (K yz.2)).toReal ∂P_YZ ≤ a ^ 2)
    (hb_le : ∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ^ 2
      ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ≤ b ^ 2) :
    |(∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn)) -
        (∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))| ≤
      a * b := by
  have hcs := abs_integral_compProd_sub_le_sqrt_chiSqDiv_mul
    (P_W := P_YZ) (K₁ := Kernel.prodMkLeft 𝓨 Kn) (K₂ := Kernel.prodMkLeft 𝓨 K)
    (by simpa only [Kernel.prodMkLeft_apply] using hχ_fin)
    (by simpa only [Kernel.prodMkLeft_apply] using hχ_int) hr
  simp only [Kernel.prodMkLeft_apply] at hcs
  have h1 : Real.sqrt (∫ yz, (chiSqDiv (Kn yz.2) (K yz.2)).toReal ∂P_YZ) ≤ a :=
    (Real.sqrt_le_sqrt ha_le).trans_eq (Real.sqrt_sq ha)
  have h2 : Real.sqrt (∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ^ 2
      ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K)) ≤ b :=
    (Real.sqrt_le_sqrt hb_le).trans_eq (Real.sqrt_sq hb)
  exact hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) ha)

end DoubleRobustness

/-! ### 3. Conditional freezing, one-step coin-betting inflation, and type-I error bounds -/

section SequentialInflation

private lemma sm_comp_m {α β γ : Type*} [TopologicalSpace β]
    {mα : MeasurableSpace α} {mγ : MeasurableSpace γ} {f : α → β} {g : γ → α}
    (hf : @StronglyMeasurable α β _ mα f) (hg : @Measurable γ α mγ mα g) :
    @StronglyMeasurable γ β _ mγ (f ∘ g) :=
  hf.comp_measurable hg

private lemma sm_of_uncurry_left_m {α γ β : Type*} [TopologicalSpace β]
    {mα : MeasurableSpace α} [mγ : MeasurableSpace γ] {f : α → γ → β}
    (hf : @StronglyMeasurable (α × γ) β _ (mα.prod mγ) (Function.uncurry f)) (x : α) :
    StronglyMeasurable (f x) :=
  @StronglyMeasurable.of_uncurry_left α β γ _ mα mγ f hf x

private lemma prodMap_id_m {Ω 𝓣₁ 𝓣₂ : Type*} {m : MeasurableSpace Ω}
    [m₁ : MeasurableSpace 𝓣₁] [m₂ : MeasurableSpace 𝓣₂] {g : 𝓣₁ → 𝓣₂} (hg : Measurable g) :
    @Measurable (Ω × 𝓣₁) (Ω × 𝓣₂) (m.prod m₁) (m.prod m₂) (Prod.map id g) :=
  @Measurable.prodMap Ω Ω 𝓣₁ 𝓣₂ m m m₁ m₂ id g (@measurable_id Ω m) hg

private lemma condExp_uncurry_ae_eq_integral_map {Ω 𝓣 : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [m𝓣 : MeasurableSpace 𝓣]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {T : Ω → 𝓣} (hT : Measurable T) {F : Ω → 𝓣 → ℝ}
    (hF : @StronglyMeasurable (Ω × 𝓣) ℝ _ (m.prod m𝓣) (Function.uncurry F))
    (hint : Integrable (fun ω ↦ F ω (T ω)) P) :
    P[fun ω ↦ F ω (T ω) | m] =ᵐ[P]
      fun ω ↦ ∫ t, F ω t ∂((condExpKernel P m ω).map T) := by
  let mP : MeasurableSpace (Ω × Ω) := m.prod mΩ
  let G : Ω × Ω → ℝ := fun p ↦ F p.1 (T p.2)
  have hdiag : @Measurable Ω (Ω × Ω) mΩ mP Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have hG_sm : @StronglyMeasurable (Ω × Ω) ℝ _ mP G := sm_comp_m hF (prodMap_id_m hT)
  have hG_int_map : @Integrable ℝ _ _ (Ω × Ω) mP G
      (@Measure.map Ω (Ω × Ω) mΩ mP Function.diag P) :=
    (@integrable_map_measure Ω ℝ mΩ P _ _ (Ω × Ω) mP Function.diag G
      hG_sm.aestronglyMeasurable hdiag.aemeasurable).mpr hint
  have hG_int : @Integrable ℝ _ _ (Ω × Ω) mP G ((P.trim hm) ⊗ₘ condExpKernel P m) := by
    rwa [compProd_trim_condExpKernel hm]
  let g : Ω → ℝ := fun ω ↦ ∫ ω', G (ω, ω') ∂(condExpKernel P m ω)
  have hg_sm : StronglyMeasurable[m] g := hG_sm.integral_kernel_prod_right
  have hg_int_trim : @Integrable ℝ _ _ Ω m g (P.trim hm) := by
    simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply] using
      (@Integrable.integral_compProd Unit Ω Ω ℝ _ m mΩ _ () (Kernel.const Unit (P.trim hm)) _
        (Kernel.prodMkLeft Unit (condExpKernel P m)) _ _ G hG_int)
  have hg_int : Integrable g P :=
    memLp_one_iff_integrable.mp
      (memLp_of_memLp_trim hm (memLp_one_iff_integrable.mpr hg_int_trim))
  have hce_eq : g =ᵐ[P] P[fun ω ↦ F ω (T ω) | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hint
      (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable
    rw [setIntegral_trim hm hg_sm hs]
    have h1 := (@Measure.setIntegral_compProd Ω Ω m mΩ (condExpKernel P m) (P.trim hm) _ _ ℝ _ _
      s hs Set.univ MeasurableSet.univ G hG_int.integrableOn).symm
    simp only [setIntegral_univ] at h1
    change ∫ ω in s, g ω ∂(P.trim hm) =
      ∫ p in s ×ˢ Set.univ, G p ∂((P.trim hm) ⊗ₘ condExpKernel P m) at h1
    rw [h1, compProd_trim_condExpKernel hm,
      @setIntegral_map Ω ℝ mΩ _ _ P (Ω × Ω) mP Function.diag G (s ×ˢ Set.univ)
        (hs.prod MeasurableSet.univ) hG_sm.aestronglyMeasurable hdiag.aemeasurable]
    have hpre : Function.diag ⁻¹' (s ×ˢ Set.univ) = s := by ext ω; simp
    rw [hpre]; rfl
  refine hce_eq.symm.trans (Eventually.of_forall fun ω ↦ ?_)
  exact (integral_map hT.aemeasurable (sm_of_uncurry_left_m hF ω).aestronglyMeasurable).symm

private lemma map_prod_eq_compProd_of_mem_modelXNull {Ω 𝓧 𝓨 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    {μ : Measure Ω} {κ : Kernel 𝓩 𝓧} [IsMarkovKernel κ]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {Z : Ω → 𝓩}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hnull : μ.map (fun ω ↦ (X ω, Y ω, Z ω)) ∈ modelXNull κ) :
    μ.map (fun ω ↦ ((Y ω, Z ω), X ω)) =
      (μ.map (fun ω ↦ (Y ω, Z ω))) ⊗ₘ Kernel.prodMkLeft 𝓨 κ := by
  have hcomp := (mem_modelXNull_iff_compProd.mp hnull).2
  have hYZ : (μ.map (fun ω ↦ (X ω, Y ω, Z ω))).map (fun p : 𝓧 × 𝓨 × 𝓩 ↦ (p.2.1, p.2.2)) =
      μ.map (fun ω ↦ (Y ω, Z ω)) := by
    rw [Measure.map_map (by fun_prop) (hX.prodMk (hY.prodMk hZ))]; rfl
  rw [hYZ] at hcomp
  rw [← hcomp, Measure.map_map (by fun_prop) (hX.prodMk (hY.prodMk hZ))]; rfl

private lemma integral_map_eq_compProd_of_mem_modelXNull {Ω 𝓧 𝓨 𝓩 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    {μ : Measure Ω} {κ : Kernel 𝓩 𝓧} [IsMarkovKernel κ]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {Z : Ω → 𝓩}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hnull : μ.map (fun ω ↦ (X ω, Y ω, Z ω)) ∈ modelXNull κ)
    {g : 𝓧 × 𝓨 × 𝓩 → ℝ} (hg : StronglyMeasurable g) :
    ∫ ω, g (X ω, Y ω, Z ω) ∂μ =
      ∫ q, g (q.2, q.1.1, q.1.2)
        ∂((μ.map (fun ω ↦ (Y ω, Z ω))) ⊗ₘ Kernel.prodMkLeft 𝓨 κ) := by
  have hinv : Measurable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ (q.2, q.1.1, q.1.2)) := by fun_prop
  rw [← map_prod_eq_compProd_of_mem_modelXNull hX hY hZ hnull]
  exact (integral_map ((hY.prodMk hZ).prodMk hX).aemeasurable
    (hg.comp_measurable hinv).aestronglyMeasurable).symm

/-- **Conditional-on-`ℱ (n - 1)` `L²` double robustness**: under a sequential model-X null where
the conditional laws of `(X, Y, Z)` and `(Xtilde, Y, Z)` given `ℱ (n - 1)` lie `P`-a.e. in
`modelXNull K` and `modelXNull (Kn ω)`, and the conditional `χ²` divergence and `L²` excess-risk
bounds `a ^ 2` and `b ^ 2` hold `P`-a.e., `|P[r(Xtilde, Y, Z) - r(X, Y, Z) | ℱ (n - 1)] ω|` is
`P`-a.e. at most `a * b`. -/
theorem prop_double_robust_l2_condExp {Ω 𝓧 𝓨 𝓨' 𝓩 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {Kn : Ω → Kernel 𝓩 𝓧} [∀ ω, IsMarkovKernel (Kn ω)]
    {mhat : Ω → 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {Xtilde X : Ω → 𝓧} {Y : Ω → 𝓨} {Z : Ω → 𝓩}
    (hXt : Measurable Xtilde) (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hF : @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ excessRisk (mhat ω) m0 l p))
    (hint_Xt : Integrable (fun ω ↦ excessRisk (mhat ω) m0 l (Xtilde ω, Y ω, Z ω)) P)
    (hint_X : Integrable (fun ω ↦ excessRisk (mhat ω) m0 l (X ω, Y ω, Z ω)) P)
    (hnull_X : ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X ω', Y ω', Z ω')) ∈ modelXNull K)
    (hnull_Xt : ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Xtilde ω', Y ω', Z ω')) ∈ modelXNull (Kn ω))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbounds : ∀ᵐ ω ∂P,
      let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y ω', Z ω'))
      (∀ᵐ yz ∂P_YZ, chiSqDiv (Kn ω yz.2) (K yz.2) ≠ ⊤) ∧
      Integrable (fun yz ↦ (chiSqDiv (Kn ω yz.2) (K yz.2)).toReal) P_YZ ∧
      MemLp (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk (mhat ω) m0 l (q.2, q.1.1, q.1.2)) 2
        (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
      (∫ yz, (chiSqDiv (Kn ω yz.2) (K yz.2)).toReal ∂P_YZ ≤ a ^ 2) ∧
      (∫ q, excessRisk (mhat ω) m0 l (q.2, q.1.1, q.1.2) ^ 2
        ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ≤ b ^ 2)) :
    ∀ᵐ ω ∂P, |P[fun ω' ↦ excessRisk (mhat ω') m0 l (Xtilde ω', Y ω', Z ω') -
        excessRisk (mhat ω') m0 l (X ω', Y ω', Z ω') | ℱ (n - 1)] ω| ≤ a * b := by
  have hm := ℱ.le (n - 1)
  have hce_sub := condExp_sub hint_Xt hint_X (ℱ (n - 1))
  have hce_Xt := condExp_uncurry_ae_eq_integral_map hm (hXt.prodMk (hY.prodMk hZ)) hF hint_Xt
  have hce_X := condExp_uncurry_ae_eq_integral_map hm (hX.prodMk (hY.prodMk hZ)) hF hint_X
  filter_upwards [hce_sub, hce_Xt, hce_X, hnull_X, hnull_Xt, hbounds] with
    ω hsub hXt_eq hX_eq hnX hnXt ⟨hχf, hχi, hr2, ha_le, hb_le⟩
  change P[(fun ω' ↦ excessRisk (mhat ω') m0 l (Xtilde ω', Y ω', Z ω')) -
      (fun ω' ↦ excessRisk (mhat ω') m0 l (X ω', Y ω', Z ω')) | ℱ (n - 1)] ω = _ at hsub
  change |P[(fun ω' ↦ excessRisk (mhat ω') m0 l (Xtilde ω', Y ω', Z ω')) -
      (fun ω' ↦ excessRisk (mhat ω') m0 l (X ω', Y ω', Z ω')) | ℱ (n - 1)] ω| ≤ a * b
  rw [hsub, Pi.sub_apply, hXt_eq, hX_eq]
  have hF_slice := sm_of_uncurry_left_m hF ω
  rw [integral_map (hXt.prodMk (hY.prodMk hZ)).aemeasurable hF_slice.aestronglyMeasurable,
    integral_map (hX.prodMk (hY.prodMk hZ)).aemeasurable hF_slice.aestronglyMeasurable,
    integral_map_eq_compProd_of_mem_modelXNull hXt hY hZ hnXt hF_slice,
    integral_map_eq_compProd_of_mem_modelXNull hX hY hZ hnX hF_slice]
  exact prop_double_robust_l2 hχf hχi hr2 ha hb ha_le hb_le

private lemma condExp_indicator_cb_bound {Ω 𝓣 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [m𝓣 : MeasurableSpace 𝓣]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {T : Ω → 𝓣} {F : Ω → 𝓣 → ℝ} {A B : Set Ω} {c rate : ℝ}
    (hT : Measurable T) (hA : MeasurableSet[ℱ n] A) (hB : MeasurableSet[ℱ (n - 1)] B)
    (hAB : A ⊆ B) (hc : 0 ≤ c) (hrate : 0 ≤ rate)
    (hF : @StronglyMeasurable (Ω × 𝓣) ℝ _ ((ℱ (n - 1)).prod m𝓣) (Function.uncurry F))
    (hnn : 0 ≤ᵐ[P] fun ω ↦ F ω (T ω)) (hint : Integrable (B.indicator fun ω ↦ F ω (T ω)) P)
    (hstep : ∀ᵐ ω ∂P, ω ∈ B →
      (∫ t, F ω t ∂((condExpKernel P (ℱ (n - 1)) ω).map T)) ≤ 1 + c * rate) :
    P[A.indicator (fun ω ↦ F ω (T ω)) | ℱ (n - 1)] ≤ᵐ[P] fun _ ↦ 1 + c * rate := by
  classical
  have hle_ind : A.indicator (fun ω ↦ F ω (T ω)) ≤ᵐ[P] B.indicator (fun ω ↦ F ω (T ω)) := by
    filter_upwards [hnn] with ω hω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem (hAB hωA)]
    · rw [Set.indicator_of_notMem hωA]; exact Set.indicator_nonneg (fun _ _ ↦ hω) ω
  have hint_A : Integrable (A.indicator fun ω ↦ F ω (T ω)) P := by
    have hEq : (A.indicator fun ω ↦ F ω (T ω)) = A.indicator (B.indicator fun ω ↦ F ω (T ω)) := by
      ext ω; by_cases hωA : ω ∈ A <;> simp [hωA, fun h ↦ hAB h]
    rw [hEq]; exact hint.indicator (ℱ.le n A hA)
  let F_B : Ω → 𝓣 → ℝ := fun ω t ↦ if ω ∈ B then F ω t else 0
  have hFB_sm : @StronglyMeasurable (Ω × 𝓣) ℝ _ ((ℱ (n - 1)).prod m𝓣)
      (Function.uncurry F_B) := by
    have heq : Function.uncurry F_B = (B ×ˢ Set.univ).indicator (Function.uncurry F) := by
      ext ⟨ω, t⟩; by_cases hω : ω ∈ B <;> simp [F_B, hω]
    rw [heq]
    exact @StronglyMeasurable.indicator (Ω × 𝓣) ℝ
      (Function.uncurry F) ((ℱ (n - 1)).prod m𝓣) _ _
      hF (B ×ˢ Set.univ) (hB.prod MeasurableSet.univ)
  have hFB_eq : (fun ω ↦ F_B ω (T ω)) = B.indicator fun ω ↦ F ω (T ω) := by
    ext ω; by_cases hω : ω ∈ B <;> simp [F_B, hω]
  have hce_B := condExp_uncurry_ae_eq_integral_map (ℱ.le (n - 1)) hT hFB_sm (hFB_eq ▸ hint)
  rw [hFB_eq] at hce_B
  refine (condExp_mono hint_A hint hle_ind).trans ?_
  filter_upwards [hce_B, hstep] with ω hB_eq hgd
  refine hB_eq.trans_le ?_
  by_cases hωB : ω ∈ B
  · simpa only [F_B, hωB, ↓reduceIte] using hgd hωB
  · simp only [F_B, hωB, ↓reduceIte, integral_zero]; linarith [mul_nonneg hc hrate]

private lemma bet_excessRisk_le {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    [MeasurableSpace 𝓩] {P_YZ : Measure (𝓨 × 𝓩)} [IsFiniteMeasure P_YZ]
    {Kn K : Kernel 𝓩 𝓧} [IsMarkovKernel Kn] [IsMarkovKernel K]
    {mhat : 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lam c rate : ℝ}
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ c) (hc : 0 ≤ c)
    (hKn : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat (q.2, q.1.2), q.1.1))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn))
    (hK : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat (q.2, q.1.2), q.1.1))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))
    (hm0 : Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ)
    (hdisc : |(∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn)) -
        (∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))| ≤
      rate) :
    1 + lam * ((∫ q, l (mhat (q.2, q.1.2), q.1.1) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn)) -
      (∫ q, l (mhat (q.2, q.1.2), q.1.1) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))) ≤ 1 + c * rate := by
  rw [integral_compProd_loss_sub_eq_excessRisk Kn K mhat m0 l hKn hK hm0]
  have hle : lam * ((∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2)
        ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 Kn)) -
      (∫ q, excessRisk mhat m0 l (q.2, q.1.1, q.1.2)
        ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))) ≤ c * rate :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hlam_nn).trans
      (mul_le_mul hlam_le hdisc (abs_nonneg _) hc)
  linarith

private lemma sm_cbEVal_m {Ω 𝓧 𝓨 𝓨' 𝓩 : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {mhat : Ω → 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lamhat : Ω → ℝ}
    (hlam_sm : StronglyMeasurable[m] lamhat)
    (hL_sm : @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ (m.prod inferInstance)
      (Function.uncurry fun ω p ↦ l (mhat ω (p.1, p.2.2), p.2.1))) :
    @StronglyMeasurable (Ω × (𝓧 × 𝓧 × 𝓨 × 𝓩)) ℝ _ (m.prod inferInstance)
      (Function.uncurry fun ω q ↦ cbEVal (mhat ω) l (lamhat ω) q) := by
  let m0p : MeasurableSpace (Ω × (𝓧 × 𝓧 × 𝓨 × 𝓩)) := m.prod inferInstance
  have hlam' : @StronglyMeasurable _ ℝ _ m0p (fun p ↦ lamhat p.1) :=
    sm_comp_m hlam_sm (@measurable_fst Ω (𝓧 × 𝓧 × 𝓨 × 𝓩) m inferInstance)
  have h1 := sm_comp_m hL_sm (prodMap_id_m (m := m) (g := fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦
    (q.1, q.2.2.1, q.2.2.2)) (by fun_prop))
  have h2 := sm_comp_m hL_sm (prodMap_id_m (m := m) (g := fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦
    (q.2.1, q.2.2.1, q.2.2.2)) (by fun_prop))
  have hadd : @StronglyMeasurable _ ℝ _ m0p
      (fun p ↦ 1 + lamhat p.1 * (l (mhat p.1 (p.2.1, p.2.2.2.2), p.2.2.2.1) -
        l (mhat p.1 (p.2.2.1, p.2.2.2.2), p.2.2.2.1))) :=
    (@stronglyMeasurable_const _ ℝ m0p _ 1).add (hlam'.mul (h1.sub h2))
  convert hadd using 1; ext ⟨ω, x', x, y, z⟩; simp [cbEVal_apply]

/-- **One-step conditional expectation inflation bound for derandomized coin-betting (`cbRBEVal`)**:
under a sequential model-X null at step `n`, on an `ℱ (n - 1)`-measurable good event `B` containing
an `ℱ n`-measurable event `A` where `0 ≤ lamhat ω ≤ c` and the excess-risk discrepancy between
`Kn ω` and `K` is at most `rate` (`0 ≤ c`, `0 ≤ rate`), `P[A.indicator E_step | ℱ (n - 1)] ≤ᵐ[P]
1 + c * rate`. -/
theorem condExp_cbRBEVal_indicator_le {Ω 𝓧 𝓨 𝓨' 𝓩 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {Kn : Ω → Kernel 𝓩 𝓧} [∀ ω, IsMarkovKernel (Kn ω)]
    {mhat : Ω → 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lamhat : Ω → ℝ}
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {Z : Ω → 𝓩} {A B : Set Ω} {c rate : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hA : MeasurableSet[ℱ n] A) (hB : MeasurableSet[ℱ (n - 1)] B) (hAB : A ⊆ B)
    (hc : 0 ≤ c) (hrate : 0 ≤ rate)
    (hF : @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ cbRBEVal (Kn ω) (mhat ω) l (lamhat ω) p))
    (hnn : 0 ≤ᵐ[P] fun ω ↦ cbRBEVal (Kn ω) (mhat ω) l (lamhat ω) (X ω, Y ω, Z ω))
    (hint : Integrable
      (B.indicator fun ω ↦ cbRBEVal (Kn ω) (mhat ω) l (lamhat ω) (X ω, Y ω, Z ω)) P)
    (hnull : ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X ω', Y ω', Z ω')) ∈ modelXNull K)
    (hgood : ∀ᵐ ω ∂P, ω ∈ B →
      let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y ω', Z ω'))
      0 ≤ lamhat ω ∧ lamhat ω ≤ c ∧
      Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat ω (q.2, q.1.2), q.1.1))
        (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn ω)) ∧
      Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat ω (q.2, q.1.2), q.1.1))
        (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
      Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
      |(∫ q, excessRisk (mhat ω) m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn ω))) -
        (∫ q, excessRisk (mhat ω) m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))| ≤
          rate) :
    P[A.indicator (fun ω ↦ cbRBEVal (Kn ω) (mhat ω) l (lamhat ω) (X ω, Y ω, Z ω)) | ℱ (n - 1)] ≤ᵐ[P]
      fun _ ↦ 1 + c * rate := by
  refine condExp_indicator_cb_bound (hX.prodMk (hY.prodMk hZ)) hA hB hAB hc hrate hF hnn hint ?_
  filter_upwards [hnull, hgood] with ω hn hgd hωB
  obtain ⟨hlam_nn, hlam_le, hKn_i, hK_i, hm0_i, hdisc⟩ := hgd hωB
  set P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y ω', Z ω'))
  have hF_slice := sm_of_uncurry_left_m hF ω
  rw [integral_map (hX.prodMk (hY.prodMk hZ)).aemeasurable hF_slice.aestronglyMeasurable,
    integral_map_eq_compProd_of_mem_modelXNull hX hY hZ hn hF_slice]
  simp only [cbRBEVal_def]
  have hslice_Kn : Integrable
      (fun yz : 𝓨 × 𝓩 ↦ ∫ x', l (mhat ω (x', yz.2), yz.1) ∂Kn ω yz.2) P_YZ := by
    have h := hKn_i.integral_compProd
    simpa only [Kernel.prodMkLeft_apply, Kernel.const_apply] using h
  have hslice_K_q : Integrable
      (fun q : (𝓨 × 𝓩) × 𝓧 ↦ ∫ x', l (mhat ω (x', q.1.2), q.1.1) ∂Kn ω q.1.2)
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) :=
    integrable_comp_fst_compProd (Kernel.prodMkLeft 𝓨 K) hslice_Kn
  have hmul : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦
      lamhat ω * ((∫ x', l (mhat ω (x', q.1.2), q.1.1) ∂Kn ω q.1.2) -
        l (mhat ω (q.2, q.1.2), q.1.1))) (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) :=
    (hslice_K_q.sub hK_i).const_mul (lamhat ω)
  have h_eq : ∫ q : (𝓨 × 𝓩) × 𝓧,
      (1 + lamhat ω * ((∫ x', l (mhat ω (x', q.1.2), q.1.1) ∂Kn ω q.1.2) -
        l (mhat ω (q.2, q.1.2), q.1.1))) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) =
      1 + lamhat ω * ((∫ q, l (mhat ω (q.2, q.1.2), q.1.1) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn ω))) -
        (∫ q, l (mhat ω (q.2, q.1.2), q.1.1) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))) := by
    rw [integral_add (integrable_const (1 : ℝ)) hmul, integral_const, smul_eq_mul, probReal_univ,
      one_mul, integral_const_mul, integral_sub hslice_K_q hK_i,
      integral_comp_fst_compProd (Kernel.prodMkLeft 𝓨 K) hslice_Kn, Measure.integral_compProd hKn_i]
    simp only [Kernel.prodMkLeft_apply]
  exact h_eq.trans_le (bet_excessRisk_le hlam_nn hlam_le hc hKn_i hK_i hm0_i hdisc)

/-- **One-step conditional expectation inflation bound for randomized coin-betting (`cbEVal`)**:
under a sequential model-X null where `(X, Y, Z) | ℱ (n - 1) ∈ modelXNull K` and
`(Xtilde, Y, Z) | ℱ (n - 1) ∈ modelXNull (Kn ω)`, on an `ℱ (n - 1)`-measurable good event `B`
containing an `ℱ n`-measurable event `A` where `0 ≤ lamhat ω ≤ c` and the excess-risk discrepancy
between `Kn ω` and `K` is at most `rate`, `P[A.indicator E_step | ℱ (n - 1)] ≤ᵐ[P] 1 + c * rate`. -/
theorem condExp_cbEVal_indicator_le {Ω 𝓧 𝓨 𝓨' 𝓩 : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {Kn : Ω → Kernel 𝓩 𝓧} [∀ ω, IsMarkovKernel (Kn ω)]
    {mhat : Ω → 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lamhat : Ω → ℝ}
    {Xtilde X : Ω → 𝓧} {Y : Ω → 𝓨} {Z : Ω → 𝓩} {A B : Set Ω} {c rate : ℝ}
    (hXt : Measurable Xtilde) (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hA : MeasurableSet[ℱ n] A) (hB : MeasurableSet[ℱ (n - 1)] B) (hAB : A ⊆ B)
    (hc : 0 ≤ c) (hrate : 0 ≤ rate)
    (hlam_sm : StronglyMeasurable[ℱ (n - 1)] lamhat)
    (hL_sm : @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ l (mhat ω (p.1, p.2.2), p.2.1)))
    (hnn : 0 ≤ᵐ[P] fun ω ↦ cbEVal (mhat ω) l (lamhat ω) (Xtilde ω, X ω, Y ω, Z ω))
    (hint : Integrable
      (B.indicator fun ω ↦ cbEVal (mhat ω) l (lamhat ω) (Xtilde ω, X ω, Y ω, Z ω)) P)
    (hnull_X : ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X ω', Y ω', Z ω')) ∈ modelXNull K)
    (hnull_Xt : ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Xtilde ω', Y ω', Z ω')) ∈ modelXNull (Kn ω))
    (hgood : ∀ᵐ ω ∂P, ω ∈ B →
      let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y ω', Z ω'))
      0 ≤ lamhat ω ∧ lamhat ω ≤ c ∧
      Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat ω (q.2, q.1.2), q.1.1))
        (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn ω)) ∧
      Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat ω (q.2, q.1.2), q.1.1))
        (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
      Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
      |(∫ q, excessRisk (mhat ω) m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn ω))) -
        (∫ q, excessRisk (mhat ω) m0 l (q.2, q.1.1, q.1.2) ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))| ≤
          rate) :
    P[A.indicator (fun ω ↦ cbEVal (mhat ω) l (lamhat ω) (Xtilde ω, X ω, Y ω, Z ω)) | ℱ (n - 1)]
      ≤ᵐ[P] fun _ ↦ 1 + c * rate := by
  have hF_cb := sm_cbEVal_m hlam_sm hL_sm
  have hT_meas : Measurable (fun ω ↦ (Xtilde ω, X ω, Y ω, Z ω)) :=
    hXt.prodMk (hX.prodMk (hY.prodMk hZ))
  refine condExp_indicator_cb_bound hT_meas hA hB hAB hc hrate hF_cb hnn hint ?_
  filter_upwards [hnull_X, hnull_Xt, hgood] with ω hnX hnXt hgd hωB
  obtain ⟨hlam_nn, hlam_le, hKn_i, hK_i, hm0_i, hdisc⟩ := hgd hωB
  set μ_ω := condExpKernel P (ℱ (n - 1)) ω
  have hL_slice := sm_of_uncurry_left_m hL_sm ω
  have hL_cb_slice := sm_of_uncurry_left_m hF_cb ω
  rw [integral_map hT_meas.aemeasurable hL_cb_slice.aestronglyMeasurable]
  simp only [cbEVal_apply]
  have hinv_m : Measurable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ (q.2, q.1.1, q.1.2)) := by fun_prop
  have hL_q_sm : StronglyMeasurable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat ω (q.2, q.1.2), q.1.1)) :=
    hL_slice.comp_measurable hinv_m
  have hmap_X := map_prod_eq_compProd_of_mem_modelXNull hX hY hZ hnX
  have hmap_Xt := map_prod_eq_compProd_of_mem_modelXNull hXt hY hZ hnXt
  have hInt_X : Integrable (fun ω' ↦ l (mhat ω (X ω', Z ω'), Y ω')) μ_ω :=
    (hmap_X.symm ▸ hK_i).comp_measurable ((hY.prodMk hZ).prodMk hX)
  have hInt_Xt : Integrable (fun ω' ↦ l (mhat ω (Xtilde ω', Z ω'), Y ω')) μ_ω :=
    (hmap_Xt.symm ▸ hKn_i).comp_measurable ((hY.prodMk hZ).prodMk hXt)
  have hmul : Integrable (fun ω' ↦
      lamhat ω * (l (mhat ω (Xtilde ω', Z ω'), Y ω') - l (mhat ω (X ω', Z ω'), Y ω'))) μ_ω :=
    (hInt_Xt.sub hInt_X).const_mul (lamhat ω)
  have hEq_Xt : ∫ ω', l (mhat ω (Xtilde ω', Z ω'), Y ω') ∂μ_ω =
      ∫ q, l (mhat ω (q.2, q.1.2), q.1.1)
        ∂((μ_ω.map (fun ω' ↦ (Y ω', Z ω'))) ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn ω)) := by
    rw [← hmap_Xt]; exact (integral_map ((hY.prodMk hZ).prodMk hXt).aemeasurable
      hL_q_sm.aestronglyMeasurable).symm
  have hEq_X : ∫ ω', l (mhat ω (X ω', Z ω'), Y ω') ∂μ_ω =
      ∫ q, l (mhat ω (q.2, q.1.2), q.1.1)
        ∂((μ_ω.map (fun ω' ↦ (Y ω', Z ω'))) ⊗ₘ Kernel.prodMkLeft 𝓨 K) := by
    rw [← hmap_X]; exact (integral_map ((hY.prodMk hZ).prodMk hX).aemeasurable
      hL_q_sm.aestronglyMeasurable).symm
  rw [integral_add (integrable_const (1 : ℝ)) hmul, integral_const, smul_eq_mul, probReal_univ,
    one_mul, integral_const_mul, integral_sub hInt_Xt hInt_X, hEq_Xt, hEq_X]
  exact bet_excessRisk_le hlam_nn hlam_le hc hKn_i hK_i hm0_i hdisc

/-- **Marginal approximate e-process builder for sequential coin-betting factors**: if each step
factor `E n` (`n ≥ 1`) is strongly `ℱ`-adapted, `P`-a.e. nonnegative, `P`-a.e. bounded above, and
satisfies `P[(A n).indicator (E n) | ℱ (n - 1)] ≤ᵐ[P] 1 + ε n` on an `ℱ n`-measurable event `A n`
with `1 - δ n ≤ P.real (A n)`, then `cumProdProcess E` is a marginal `(ε, δ)`-approximate
e-process for `{P}`. -/
theorem isMarginalApproxEProcess_coinBetting {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {E : ℕ → Ω → ℝ} {ε δ : ℕ → ℝ}
    (hE_adp : StronglyAdapted ℱ E) (hE_nn : ∀ n ≥ 1, 0 ≤ᵐ[P] E n)
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P, E n ω ≤ C)
    (hstep : ∀ n ≥ 1, ∃ A : Set Ω, MeasurableSet[ℱ n] A ∧
      (P[A.indicator (E n) | ℱ (n - 1)] ≤ᵐ[P] fun _ ↦ 1 + ε n) ∧ 1 - δ n ≤ P.real A) :
    IsMarginalApproxEProcess (cumProdProcess E) ℱ {P} ε δ :=
  isMarginalApproxEProcess_cumProdProcess (by rintro Q rfl; infer_instance) hE_adp
    (by rintro Q rfl; exact hE_nn) (by rintro Q rfl; exact hE_bdd) (by rintro Q rfl; exact hstep)

/-- **Approximate e-process builder for sequential coin-betting factors** with conditional event
probability control `1 - δ n ≤ᵐ[P] P[A.indicator 1 | ℱ (n - 1)]`. -/
theorem isApproxEProcess_coinBetting {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {E : ℕ → Ω → ℝ} {ε δ : ℕ → ℝ}
    (hE_adp : StronglyAdapted ℱ E) (hE_nn : ∀ n ≥ 1, 0 ≤ᵐ[P] E n)
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P, E n ω ≤ C)
    (hstep : ∀ n ≥ 1, ∃ A : Set Ω, MeasurableSet[ℱ n] A ∧
      (P[A.indicator (E n) | ℱ (n - 1)] ≤ᵐ[P] fun _ ↦ 1 + ε n) ∧
      ((fun _ : Ω ↦ 1 - δ n) ≤ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℱ (n - 1)])) :
    IsApproxEProcess (cumProdProcess E) ℱ {P} ε δ :=
  isApproxEProcess_cumProdProcess (by rintro Q rfl; infer_instance) hE_adp
    (by rintro Q rfl; exact hE_nn) (by rintro Q rfl; exact hE_bdd) (by rintro Q rfl; exact hstep)

private lemma integrable_of_adapted_nonneg_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {E : ℕ → Ω → ℝ}
    (hE_adp : StronglyAdapted ℱ E) {n : ℕ} (hnn : 0 ≤ᵐ[P] E n)
    (hbdd : ∃ C : ℝ, ∀ᵐ ω ∂P, E n ω ≤ C) : Integrable (E n) P := by
  obtain ⟨C, hC⟩ := hbdd
  refine Integrable.of_bound ((hE_adp n).mono (ℱ.le n)).aestronglyMeasurable (max C 0) ?_
  filter_upwards [hnn, hC] with ω h1 h2 using
    (Real.norm_eq_abs _).trans_le ((abs_of_nonneg h1).trans_le (h2.trans (le_max_left C 0)))

private lemma integrable_excessRisk_of_loss {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {P_YZ : Measure (𝓨 × 𝓩)} [IsFiniteMeasure P_YZ]
    {κ : Kernel 𝓩 𝓧} [IsMarkovKernel κ] {mhat : 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    (hκ : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat (q.2, q.1.2), q.1.1))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 κ))
    (hm0 : Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ) :
    Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk mhat m0 l (q.2, q.1.1, q.1.2))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 κ) :=
  hκ.sub (integrable_comp_fst_compProd (Kernel.prodMkLeft 𝓨 κ) hm0)

private lemma integrable_loss_of_excessRisk {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] {P_YZ : Measure (𝓨 × 𝓩)} [IsFiniteMeasure P_YZ]
    {κ : Kernel 𝓩 𝓧} [IsMarkovKernel κ] {mhat : 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    (hr : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk mhat m0 l (q.2, q.1.1, q.1.2))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 κ))
    (hm0 : Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ) :
    Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat (q.2, q.1.2), q.1.1))
      (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 κ) := by
  convert hr.add (integrable_comp_fst_compProd (Kernel.prodMkLeft 𝓨 κ) hm0) using 1
  ext ⟨⟨y, z⟩, x⟩; simp

private lemma isProbMap {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → α} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

section ScenarioTypeI

variable {Ω 𝓧 𝓨 𝓨' 𝓩 : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
  [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
  [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
  {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {Kn : ℕ → Ω → Kernel 𝓩 𝓧}
  [∀ n ω, IsMarkovKernel (Kn n ω)] {mhat : ℕ → Ω → 𝓧 × 𝓩 → 𝓨'} {m0 : 𝓩 → 𝓨'}
  {l : 𝓨' × 𝓨 → ℝ} {Y : ℕ → Ω → 𝓨} {Z : ℕ → Ω → 𝓩} {δ : ℕ → ℝ}

private lemma type_I_cbRBEVal_of_rate {lamhat : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧}
    {c rate : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hc : ∀ n ≥ 1, 0 ≤ c n) (hrate : ∀ n ≥ 1, 0 ≤ rate n)
    (hX : ∀ n ≥ 1, Measurable (X n)) (hY : ∀ n ≥ 1, Measurable (Y n))
    (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hF : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) p))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω) ≤ C)
    (hnull : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        0 ≤ lamhat n ω ∧ lamhat n ω ≤ c n ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn n ω)) ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        |(∫ q, excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2)
            ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn n ω))) -
          (∫ q, excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2)
            ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))| ≤ rate n) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbRBEVal (Kn k ω') (mhat k ω') l (lamhat k ω') (X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * (Real.exp (∑ n ∈ Finset.Icc 1 N, c n * rate n) - 1) := by
  refine (isMarginalApproxEProcess_coinBetting hE_adp hE_nn hE_bdd
      fun n hn1 ↦ ?_).measureReal_exists_Icc_one_div_sub_le rfl N hα fun n hn ↦
    mul_nonneg (hc n (Finset.mem_Icc.mp hn).1) (hrate n (Finset.mem_Icc.mp hn).1)
  obtain ⟨B, hB, hPB, hB_good⟩ := hgood n hn1
  have hint_E := integrable_of_adapted_nonneg_bdd hE_adp (hE_nn n hn1) (hE_bdd n hn1)
  have hB_n : MeasurableSet[ℱ n] B := ℱ.mono (Nat.sub_le n 1) B hB
  exact ⟨B, hB_n, condExp_cbRBEVal_indicator_le (hX n hn1) (hY n hn1) (hZ n hn1)
    hB_n hB subset_rfl (hc n hn1) (hrate n hn1) (hF n hn1) (hE_nn n hn1)
    (hint_E.indicator (ℱ.le (n - 1) B hB)) (hnull n hn1) hB_good, hPB⟩

private lemma type_I_cbEVal_of_rate {lamhat : ℕ → Ω → ℝ} {Xtilde X : ℕ → Ω → 𝓧}
    {c rate : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hc : ∀ n ≥ 1, 0 ≤ c n) (hrate : ∀ n ≥ 1, 0 ≤ rate n)
    (hXt : ∀ n ≥ 1, Measurable (Xtilde n)) (hX : ∀ n ≥ 1, Measurable (X n))
    (hY : ∀ n ≥ 1, Measurable (Y n)) (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hlam_sm : ∀ n ≥ 1, StronglyMeasurable[ℱ (n - 1)] (lamhat n))
    (hL_sm : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ l (mhat n ω (p.1, p.2.2), p.2.1)))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω) ≤ C)
    (hnull_X : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hnull_Xt : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Xtilde n ω', Y n ω', Z n ω')) ∈
        modelXNull (Kn n ω))
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        0 ≤ lamhat n ω ∧ lamhat n ω ≤ c n ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn n ω)) ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        |(∫ q, excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2)
            ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn n ω))) -
          (∫ q, excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2)
            ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K))| ≤ rate n) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbEVal (mhat k ω') l (lamhat k ω') (Xtilde k ω', X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * (Real.exp (∑ n ∈ Finset.Icc 1 N, c n * rate n) - 1) := by
  refine (isMarginalApproxEProcess_coinBetting hE_adp hE_nn hE_bdd
      fun n hn1 ↦ ?_).measureReal_exists_Icc_one_div_sub_le rfl N hα fun n hn ↦
    mul_nonneg (hc n (Finset.mem_Icc.mp hn).1) (hrate n (Finset.mem_Icc.mp hn).1)
  obtain ⟨B, hB, hPB, hB_good⟩ := hgood n hn1
  have hint_E := integrable_of_adapted_nonneg_bdd hE_adp (hE_nn n hn1) (hE_bdd n hn1)
  have hB_n : MeasurableSet[ℱ n] B := ℱ.mono (Nat.sub_le n 1) B hB
  exact ⟨B, hB_n, condExp_cbEVal_indicator_le (hXt n hn1) (hX n hn1) (hY n hn1) (hZ n hn1)
    hB_n hB subset_rfl (hc n hn1) (hrate n hn1) (hlam_sm n hn1) (hL_sm n hn1) (hE_nn n hn1)
    (hint_E.indicator (ℱ.le (n - 1) B hB)) (hnull_X n hn1) (hnull_Xt n hn1) hB_good, hPB⟩

/-! #### Scenario (i): Lipschitz (`1`-Wasserstein) type-I error inflation -/

/-- **End-to-end Lipschitz type-I error inflation for derandomized coin-betting (`cbRBEVal`)**:
wires the integrated `1`-Wasserstein double-robustness bound into adaptive sequential coin-betting
(`0 ≤ lamhat n ω ≤ c n` on `B n`) under the sequential model-X null. -/
theorem thm_antisymmetric_type_I_lipschitz_cbRBEVal [PseudoMetricSpace 𝓧]
    [OpensMeasurableSpace 𝓧] [SecondCountableTopology 𝓧]
    {lamhat : ℕ → Ω → ℝ} {b_fn : ℕ → Ω → 𝓩 × 𝓨 → ℝ} {X : ℕ → Ω → 𝓧}
    {c a b : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hc : ∀ n ≥ 1, 0 ≤ c n) (ha : ∀ n ≥ 1, 0 ≤ a n) (hb : ∀ n ≥ 1, 0 ≤ b n)
    (hX : ∀ n ≥ 1, Measurable (X n)) (hY : ∀ n ≥ 1, Measurable (Y n))
    (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hF : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) p))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω) ≤ C)
    (hnull : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        0 ≤ lamhat n ω ∧ lamhat n ω ≤ c n ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn n ω)) ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        (∀ᵐ yz ∂P_YZ, TauCeti.HasFiniteMoment 1 (Kn n ω yz.2)) ∧
        (∀ᵐ yz ∂P_YZ, TauCeti.HasFiniteMoment 1 (K yz.2)) ∧
        (∀ᵐ yz ∂P_YZ, 0 ≤ b_fn n ω (yz.2, yz.1)) ∧
        (∀ᵐ yz ∂P_YZ, ∀ x x',
          |excessRisk (mhat n ω) m0 l (x, yz.1, yz.2) -
            excessRisk (mhat n ω) m0 l (x', yz.1, yz.2)| ≤
              b_fn n ω (yz.2, yz.1) * dist x x') ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦
          (TauCeti.wassersteinEDist 1 (Kn n ω yz.2) (K yz.2)).toReal *
            b_fn n ω (yz.2, yz.1)) P_YZ ∧
        (∫ yz, (TauCeti.wassersteinEDist 1 (Kn n ω yz.2) (K yz.2)).toReal *
          b_fn n ω (yz.2, yz.1) ∂P_YZ ≤ a n * b n)) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbRBEVal (Kn k ω') (mhat k ω') l (lamhat k ω') (X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * (Real.exp (∑ n ∈ Finset.Icc 1 N, c n * a n * b n) - 1) := by
  simpa only [mul_assoc] using type_I_cbRBEVal_of_rate (rate := fun n ↦ a n * b n) N hα hc
    (fun n hn ↦ mul_nonneg (ha n hn) (hb n hn)) hX hY hZ hF hE_adp hE_nn hE_bdd hnull
    fun n hn1 ↦ by
      obtain ⟨B, hB, hPB, hB_good⟩ := hgood n hn1
      refine ⟨B, hB, hPB, hB_good.mono fun ω hgd hωB ↦ ?_⟩
      obtain ⟨hl1, hl2, hKni, hKi, hm0i, hm1, hm2, hnn, hlip, hpi, hple⟩ := hgd hωB
      have := isProbMap (μ := condExpKernel P (ℱ (n - 1)) ω) ((hY n hn1).prodMk (hZ n hn1))
      exact ⟨hl1, hl2, hKni, hKi, hm0i, (abs_integral_compProd_excessRisk_sub_le_lipschitz
        (integrable_excessRisk_of_loss hKni hm0i) (integrable_excessRisk_of_loss hKi hm0i)
        hm1 hm2 hnn hlip hpi).trans hple⟩

/-- **End-to-end Lipschitz type-I error inflation for randomized coin-betting (`cbEVal`)**:
wires the integrated `1`-Wasserstein double-robustness bound into adaptive sequential coin-betting
(`0 ≤ lamhat n ω ≤ c n` on `B n`) under the sequential model-X null. -/
theorem thm_antisymmetric_type_I_lipschitz_cbEVal [PseudoMetricSpace 𝓧]
    [OpensMeasurableSpace 𝓧] [SecondCountableTopology 𝓧]
    {lamhat : ℕ → Ω → ℝ} {b_fn : ℕ → Ω → 𝓩 × 𝓨 → ℝ} {Xtilde X : ℕ → Ω → 𝓧}
    {c a b : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hc : ∀ n ≥ 1, 0 ≤ c n) (ha : ∀ n ≥ 1, 0 ≤ a n) (hb : ∀ n ≥ 1, 0 ≤ b n)
    (hXt : ∀ n ≥ 1, Measurable (Xtilde n)) (hX : ∀ n ≥ 1, Measurable (X n))
    (hY : ∀ n ≥ 1, Measurable (Y n)) (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hlam_sm : ∀ n ≥ 1, StronglyMeasurable[ℱ (n - 1)] (lamhat n))
    (hL_sm : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ l (mhat n ω (p.1, p.2.2), p.2.1)))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω) ≤ C)
    (hnull_X : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hnull_Xt : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Xtilde n ω', Y n ω', Z n ω')) ∈
        modelXNull (Kn n ω))
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        0 ≤ lamhat n ω ∧ lamhat n ω ≤ c n ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn n ω)) ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        (∀ᵐ yz ∂P_YZ, TauCeti.HasFiniteMoment 1 (Kn n ω yz.2)) ∧
        (∀ᵐ yz ∂P_YZ, TauCeti.HasFiniteMoment 1 (K yz.2)) ∧
        (∀ᵐ yz ∂P_YZ, 0 ≤ b_fn n ω (yz.2, yz.1)) ∧
        (∀ᵐ yz ∂P_YZ, ∀ x x',
          |excessRisk (mhat n ω) m0 l (x, yz.1, yz.2) -
            excessRisk (mhat n ω) m0 l (x', yz.1, yz.2)| ≤
              b_fn n ω (yz.2, yz.1) * dist x x') ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦
          (TauCeti.wassersteinEDist 1 (Kn n ω yz.2) (K yz.2)).toReal *
            b_fn n ω (yz.2, yz.1)) P_YZ ∧
        (∫ yz, (TauCeti.wassersteinEDist 1 (Kn n ω yz.2) (K yz.2)).toReal *
          b_fn n ω (yz.2, yz.1) ∂P_YZ ≤ a n * b n)) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbEVal (mhat k ω') l (lamhat k ω') (Xtilde k ω', X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * (Real.exp (∑ n ∈ Finset.Icc 1 N, c n * a n * b n) - 1) := by
  simpa only [mul_assoc] using type_I_cbEVal_of_rate (rate := fun n ↦ a n * b n) N hα hc
    (fun n hn ↦ mul_nonneg (ha n hn) (hb n hn)) hXt hX hY hZ hlam_sm hL_sm hE_adp hE_nn hE_bdd
    hnull_X hnull_Xt fun n hn1 ↦ by
      obtain ⟨B, hB, hPB, hB_good⟩ := hgood n hn1
      refine ⟨B, hB, hPB, hB_good.mono fun ω hgd hωB ↦ ?_⟩
      obtain ⟨hl1, hl2, hKni, hKi, hm0i, hm1, hm2, hnn, hlip, hpi, hple⟩ := hgd hωB
      have := isProbMap (μ := condExpKernel P (ℱ (n - 1)) ω) ((hY n hn1).prodMk (hZ n hn1))
      exact ⟨hl1, hl2, hKni, hKi, hm0i, (abs_integral_compProd_excessRisk_sub_le_lipschitz
        (integrable_excessRisk_of_loss hKni hm0i) (integrable_excessRisk_of_loss hKi hm0i)
        hm1 hm2 hnn hlip hpi).trans hple⟩

/-- **Fixed-betting Lipschitz type-I error inflation (`cbEVal`)**: specializing
`thm_antisymmetric_type_I_lipschitz_cbEVal` to a constant betting fraction `0 ≤ lam` gives excess
type-I error at most `(∑ n ∈ Finset.Icc 1 N, δ n) + α * (Real.exp (lam * ∑ n ∈ Finset.Icc 1 N,
a n * b n) - 1)`. -/
theorem thm_antisymmetric_type_I_lipschitz [PseudoMetricSpace 𝓧]
    [OpensMeasurableSpace 𝓧] [SecondCountableTopology 𝓧]
    {lam : ℝ} {b_fn : ℕ → Ω → 𝓩 × 𝓨 → ℝ} {Xtilde X : ℕ → Ω → 𝓧}
    {a b : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (ha : ∀ n ≥ 1, 0 ≤ a n) (hb : ∀ n ≥ 1, 0 ≤ b n)
    (hXt : ∀ n ≥ 1, Measurable (Xtilde n)) (hX : ∀ n ≥ 1, Measurable (X n))
    (hY : ∀ n ≥ 1, Measurable (Y n)) (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hL_sm : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ l (mhat n ω (p.1, p.2.2), p.2.1)))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω) ≤ C)
    (hnull_X : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hnull_Xt : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Xtilde n ω', Y n ω', Z n ω')) ∈
        modelXNull (Kn n ω))
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn n ω)) ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        (∀ᵐ yz ∂P_YZ, TauCeti.HasFiniteMoment 1 (Kn n ω yz.2)) ∧
        (∀ᵐ yz ∂P_YZ, TauCeti.HasFiniteMoment 1 (K yz.2)) ∧
        (∀ᵐ yz ∂P_YZ, 0 ≤ b_fn n ω (yz.2, yz.1)) ∧
        (∀ᵐ yz ∂P_YZ, ∀ x x',
          |excessRisk (mhat n ω) m0 l (x, yz.1, yz.2) -
            excessRisk (mhat n ω) m0 l (x', yz.1, yz.2)| ≤
              b_fn n ω (yz.2, yz.1) * dist x x') ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦
          (TauCeti.wassersteinEDist 1 (Kn n ω yz.2) (K yz.2)).toReal *
            b_fn n ω (yz.2, yz.1)) P_YZ ∧
        (∫ yz, (TauCeti.wassersteinEDist 1 (Kn n ω yz.2) (K yz.2)).toReal *
          b_fn n ω (yz.2, yz.1) ∂P_YZ ≤ a n * b n)) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbEVal (mhat k ω') l lam (Xtilde k ω', X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * (Real.exp (lam * ∑ n ∈ Finset.Icc 1 N, a n * b n) - 1) := by
  have h := thm_antisymmetric_type_I_lipschitz_cbEVal (lamhat := fun _ _ ↦ lam) (c := fun _ ↦ lam)
    N hα (fun _ _ ↦ hlam) ha hb hXt hX hY hZ (fun _ _ ↦ stronglyMeasurable_const) hL_sm
    hE_adp hE_nn hE_bdd hnull_X hnull_Xt fun n hn1 ↦ by
      obtain ⟨B, hB, hPB, hB_good⟩ := hgood n hn1
      exact ⟨B, hB, hPB, hB_good.mono fun ω hgd hωB ↦ ⟨hlam, le_rfl, hgd hωB⟩⟩
  simpa only [mul_assoc, ← Finset.mul_sum] using h

/-! #### Scenario (ii): Uniform (`probTvDist`) type-I error inflation -/

/-- **End-to-end uniform type-I error inflation for derandomized coin-betting (`cbRBEVal`)**:
wires the integrated total-variation (`probTvDist`) double-robustness bound (including the exact
factor `2`) into adaptive sequential coin-betting (`0 ≤ lamhat n ω ≤ c n` on `B n`) under the
sequential model-X null. -/
theorem thm_antisymmetric_type_I_uniform_cbRBEVal
    {lamhat : ℕ → Ω → ℝ} {b_fn : ℕ → Ω → 𝓩 × 𝓨 → ℝ} {X : ℕ → Ω → 𝓧}
    {c a b : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hc : ∀ n ≥ 1, 0 ≤ c n) (ha : ∀ n ≥ 1, 0 ≤ a n) (hb : ∀ n ≥ 1, 0 ≤ b n)
    (hX : ∀ n ≥ 1, Measurable (X n)) (hY : ∀ n ≥ 1, Measurable (Y n))
    (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hF : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) p))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω) ≤ C)
    (hnull : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        0 ≤ lamhat n ω ∧ lamhat n ω ≤ c n ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn n ω)) ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        (∀ᵐ yz ∂P_YZ, Measurable fun x ↦ excessRisk (mhat n ω) m0 l (x, yz.1, yz.2)) ∧
        (∀ᵐ yz ∂P_YZ, ∀ x,
          |excessRisk (mhat n ω) m0 l (x, yz.1, yz.2)| ≤ b_fn n ω (yz.2, yz.1)) ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦
          2 * probTvDist (Kn n ω yz.2) (K yz.2) * b_fn n ω (yz.2, yz.1)) P_YZ ∧
        (∫ yz, 2 * probTvDist (Kn n ω yz.2) (K yz.2) *
          b_fn n ω (yz.2, yz.1) ∂P_YZ ≤ 2 * a n * b n)) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbRBEVal (Kn k ω') (mhat k ω') l (lamhat k ω') (X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * (Real.exp (∑ n ∈ Finset.Icc 1 N, c n * (2 * a n * b n)) - 1) :=
  type_I_cbRBEVal_of_rate (rate := fun n ↦ 2 * a n * b n) N hα hc
    (fun n hn ↦ mul_nonneg (mul_nonneg (by norm_num) (ha n hn)) (hb n hn))
    hX hY hZ hF hE_adp hE_nn hE_bdd hnull fun n hn1 ↦ by
      obtain ⟨B, hB, hPB, hB_good⟩ := hgood n hn1
      refine ⟨B, hB, hPB, hB_good.mono fun ω hgd hωB ↦ ?_⟩
      obtain ⟨hl1, hl2, hKni, hKi, hm0i, hmeas, hbdd, hpi, hple⟩ := hgd hωB
      have := isProbMap (μ := condExpKernel P (ℱ (n - 1)) ω) ((hY n hn1).prodMk (hZ n hn1))
      exact ⟨hl1, hl2, hKni, hKi, hm0i, (abs_integral_compProd_excessRisk_sub_le_uniform
        (integrable_excessRisk_of_loss hKni hm0i) (integrable_excessRisk_of_loss hKi hm0i)
        hmeas hbdd hpi).trans hple⟩

/-- **End-to-end uniform type-I error inflation for randomized coin-betting (`cbEVal`)**:
wires the integrated total-variation (`probTvDist`) double-robustness bound (including the exact
factor `2`) into adaptive sequential coin-betting (`0 ≤ lamhat n ω ≤ c n` on `B n`) under the
sequential model-X null. -/
theorem thm_antisymmetric_type_I_uniform_cbEVal
    {lamhat : ℕ → Ω → ℝ} {b_fn : ℕ → Ω → 𝓩 × 𝓨 → ℝ} {Xtilde X : ℕ → Ω → 𝓧}
    {c a b : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hc : ∀ n ≥ 1, 0 ≤ c n) (ha : ∀ n ≥ 1, 0 ≤ a n) (hb : ∀ n ≥ 1, 0 ≤ b n)
    (hXt : ∀ n ≥ 1, Measurable (Xtilde n)) (hX : ∀ n ≥ 1, Measurable (X n))
    (hY : ∀ n ≥ 1, Measurable (Y n)) (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hlam_sm : ∀ n ≥ 1, StronglyMeasurable[ℱ (n - 1)] (lamhat n))
    (hL_sm : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ l (mhat n ω (p.1, p.2.2), p.2.1)))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω) ≤ C)
    (hnull_X : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hnull_Xt : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Xtilde n ω', Y n ω', Z n ω')) ∈
        modelXNull (Kn n ω))
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        0 ≤ lamhat n ω ∧ lamhat n ω ≤ c n ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn n ω)) ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        (∀ᵐ yz ∂P_YZ, Measurable fun x ↦ excessRisk (mhat n ω) m0 l (x, yz.1, yz.2)) ∧
        (∀ᵐ yz ∂P_YZ, ∀ x,
          |excessRisk (mhat n ω) m0 l (x, yz.1, yz.2)| ≤ b_fn n ω (yz.2, yz.1)) ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦
          2 * probTvDist (Kn n ω yz.2) (K yz.2) * b_fn n ω (yz.2, yz.1)) P_YZ ∧
        (∫ yz, 2 * probTvDist (Kn n ω yz.2) (K yz.2) *
          b_fn n ω (yz.2, yz.1) ∂P_YZ ≤ 2 * a n * b n)) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbEVal (mhat k ω') l (lamhat k ω') (Xtilde k ω', X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * (Real.exp (∑ n ∈ Finset.Icc 1 N, c n * (2 * a n * b n)) - 1) :=
  type_I_cbEVal_of_rate (rate := fun n ↦ 2 * a n * b n) N hα hc
    (fun n hn ↦ mul_nonneg (mul_nonneg (by norm_num) (ha n hn)) (hb n hn))
    hXt hX hY hZ hlam_sm hL_sm hE_adp hE_nn hE_bdd hnull_X hnull_Xt fun n hn1 ↦ by
      obtain ⟨B, hB, hPB, hB_good⟩ := hgood n hn1
      refine ⟨B, hB, hPB, hB_good.mono fun ω hgd hωB ↦ ?_⟩
      obtain ⟨hl1, hl2, hKni, hKi, hm0i, hmeas, hbdd, hpi, hple⟩ := hgd hωB
      have := isProbMap (μ := condExpKernel P (ℱ (n - 1)) ω) ((hY n hn1).prodMk (hZ n hn1))
      exact ⟨hl1, hl2, hKni, hKi, hm0i, (abs_integral_compProd_excessRisk_sub_le_uniform
        (integrable_excessRisk_of_loss hKni hm0i) (integrable_excessRisk_of_loss hKi hm0i)
        hmeas hbdd hpi).trans hple⟩

/-- **Fixed-betting uniform type-I error inflation (`cbEVal`)**: specializing
`thm_antisymmetric_type_I_uniform_cbEVal` to a constant betting fraction `0 ≤ lam` gives excess
type-I error at most `(∑ n ∈ Finset.Icc 1 N, δ n) + α * (Real.exp (2 * lam * ∑ n ∈ Finset.Icc 1 N,
a n * b n) - 1)`. -/
theorem thm_antisymmetric_type_I_uniform
    {lam : ℝ} {b_fn : ℕ → Ω → 𝓩 × 𝓨 → ℝ} {Xtilde X : ℕ → Ω → 𝓧}
    {a b : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (ha : ∀ n ≥ 1, 0 ≤ a n) (hb : ∀ n ≥ 1, 0 ≤ b n)
    (hXt : ∀ n ≥ 1, Measurable (Xtilde n)) (hX : ∀ n ≥ 1, Measurable (X n))
    (hY : ∀ n ≥ 1, Measurable (Y n)) (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hL_sm : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ l (mhat n ω (p.1, p.2.2), p.2.1)))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω) ≤ C)
    (hnull_X : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hnull_Xt : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Xtilde n ω', Y n ω', Z n ω')) ∈
        modelXNull (Kn n ω))
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 (Kn n ω)) ∧
        Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (mhat n ω (q.2, q.1.2), q.1.1))
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        (∀ᵐ yz ∂P_YZ, Measurable fun x ↦ excessRisk (mhat n ω) m0 l (x, yz.1, yz.2)) ∧
        (∀ᵐ yz ∂P_YZ, ∀ x,
          |excessRisk (mhat n ω) m0 l (x, yz.1, yz.2)| ≤ b_fn n ω (yz.2, yz.1)) ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦
          2 * probTvDist (Kn n ω yz.2) (K yz.2) * b_fn n ω (yz.2, yz.1)) P_YZ ∧
        (∫ yz, 2 * probTvDist (Kn n ω yz.2) (K yz.2) *
          b_fn n ω (yz.2, yz.1) ∂P_YZ ≤ 2 * a n * b n)) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbEVal (mhat k ω') l lam (Xtilde k ω', X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * (Real.exp (2 * lam * ∑ n ∈ Finset.Icc 1 N, a n * b n) - 1) := by
  have h := thm_antisymmetric_type_I_uniform_cbEVal (lamhat := fun _ _ ↦ lam) (c := fun _ ↦ lam)
    N hα (fun _ _ ↦ hlam) ha hb hXt hX hY hZ (fun _ _ ↦ stronglyMeasurable_const) hL_sm
    hE_adp hE_nn hE_bdd hnull_X hnull_Xt fun n hn1 ↦ by
      obtain ⟨B, hB, hPB, hB_good⟩ := hgood n hn1
      exact ⟨B, hB, hPB, hB_good.mono fun ω hgd hωB ↦ ⟨hlam, le_rfl, hgd hωB⟩⟩
  have hsum : (∑ n ∈ Finset.Icc 1 N, lam * (2 * a n * b n)) =
      2 * lam * ∑ n ∈ Finset.Icc 1 N, a n * b n := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rwa [hsum] at h

/-! #### Scenario (iii): `L²` (`chiSqDiv`) type-I error inflation -/

/-- **End-to-end `L²` type-I error inflation for derandomized coin-betting (`cbRBEVal`)**:
wires the Pearson `χ²`-divergence `L²` double-robustness bound `prop_double_robust_l2` directly
into adaptive sequential coin-betting (`0 ≤ lamhat n ω ≤ c n` on `B n`) under the sequential
model-X null. -/
theorem thm_antisymmetric_type_I_l2_cbRBEVal
    {lamhat : ℕ → Ω → ℝ} {X : ℕ → Ω → 𝓧} {c a b : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hc : ∀ n ≥ 1, 0 ≤ c n) (ha : ∀ n ≥ 1, 0 ≤ a n) (hb : ∀ n ≥ 1, 0 ≤ b n)
    (hX : ∀ n ≥ 1, Measurable (X n)) (hY : ∀ n ≥ 1, Measurable (Y n))
    (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hF : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) p))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbRBEVal (Kn n ω) (mhat n ω) l (lamhat n ω) (X n ω, Y n ω, Z n ω) ≤ C)
    (hnull : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        0 ≤ lamhat n ω ∧ lamhat n ω ≤ c n ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        (∀ᵐ yz ∂P_YZ, chiSqDiv (Kn n ω yz.2) (K yz.2) ≠ ⊤) ∧
        Integrable (fun yz ↦ (chiSqDiv (Kn n ω yz.2) (K yz.2)).toReal) P_YZ ∧
        MemLp (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2)) 2
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        (∫ yz, (chiSqDiv (Kn n ω yz.2) (K yz.2)).toReal ∂P_YZ ≤ (a n) ^ 2) ∧
        (∫ q, excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2) ^ 2
          ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ≤ (b n) ^ 2)) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbRBEVal (Kn k ω') (mhat k ω') l (lamhat k ω') (X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * (Real.exp (∑ n ∈ Finset.Icc 1 N, c n * a n * b n) - 1) := by
  simpa only [mul_assoc] using type_I_cbRBEVal_of_rate (rate := fun n ↦ a n * b n) N hα hc
    (fun n hn ↦ mul_nonneg (ha n hn) (hb n hn)) hX hY hZ hF hE_adp hE_nn hE_bdd hnull
    fun n hn1 ↦ by
      obtain ⟨B, hB, hPB, hB_good⟩ := hgood n hn1
      refine ⟨B, hB, hPB, hB_good.mono fun ω hgd hωB ↦ ?_⟩
      obtain ⟨hl1, hl2, hm0i, hχf, hχi, hr2, ha_le, hb_le⟩ := hgd hωB
      have := isProbMap (μ := condExpKernel P (ℱ (n - 1)) ω) ((hY n hn1).prodMk (hZ n hn1))
      have hKni := integrable_loss_of_excessRisk (integrable_compProd_of_memLp_two_of_chiSqDiv
        (K₁ := Kernel.prodMkLeft 𝓨 (Kn n ω)) (K₂ := Kernel.prodMkLeft 𝓨 K)
        (by simpa only [Kernel.prodMkLeft_apply] using hχf)
        (by simpa only [Kernel.prodMkLeft_apply] using hχi) hr2) hm0i
      exact ⟨hl1, hl2, hKni, integrable_loss_of_excessRisk (hr2.integrable one_le_two) hm0i, hm0i,
        prop_double_robust_l2 hχf hχi hr2 (ha n hn1) (hb n hn1) ha_le hb_le⟩

/-- **End-to-end `L²` type-I error inflation for randomized coin-betting (`cbEVal`)**:
wires the Pearson `χ²`-divergence `L²` double-robustness bound `prop_double_robust_l2` directly
into adaptive sequential coin-betting (`0 ≤ lamhat n ω ≤ c n` on `B n`) under the sequential
model-X null. -/
theorem thm_antisymmetric_type_I_l2_cbEVal
    {lamhat : ℕ → Ω → ℝ} {Xtilde X : ℕ → Ω → 𝓧} {c a b : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α)
    (hc : ∀ n ≥ 1, 0 ≤ c n) (ha : ∀ n ≥ 1, 0 ≤ a n) (hb : ∀ n ≥ 1, 0 ≤ b n)
    (hXt : ∀ n ≥ 1, Measurable (Xtilde n)) (hX : ∀ n ≥ 1, Measurable (X n))
    (hY : ∀ n ≥ 1, Measurable (Y n)) (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hlam_sm : ∀ n ≥ 1, StronglyMeasurable[ℱ (n - 1)] (lamhat n))
    (hL_sm : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ l (mhat n ω (p.1, p.2.2), p.2.1)))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbEVal (mhat n ω) l (lamhat n ω) (Xtilde n ω, X n ω, Y n ω, Z n ω) ≤ C)
    (hnull_X : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hnull_Xt : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Xtilde n ω', Y n ω', Z n ω')) ∈
        modelXNull (Kn n ω))
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        0 ≤ lamhat n ω ∧ lamhat n ω ≤ c n ∧
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        (∀ᵐ yz ∂P_YZ, chiSqDiv (Kn n ω yz.2) (K yz.2) ≠ ⊤) ∧
        Integrable (fun yz ↦ (chiSqDiv (Kn n ω yz.2) (K yz.2)).toReal) P_YZ ∧
        MemLp (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2)) 2
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        (∫ yz, (chiSqDiv (Kn n ω yz.2) (K yz.2)).toReal ∂P_YZ ≤ (a n) ^ 2) ∧
        (∫ q, excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2) ^ 2
          ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ≤ (b n) ^ 2)) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbEVal (mhat k ω') l (lamhat k ω') (Xtilde k ω', X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * (Real.exp (∑ n ∈ Finset.Icc 1 N, c n * a n * b n) - 1) := by
  simpa only [mul_assoc] using type_I_cbEVal_of_rate (rate := fun n ↦ a n * b n) N hα hc
    (fun n hn ↦ mul_nonneg (ha n hn) (hb n hn)) hXt hX hY hZ hlam_sm hL_sm hE_adp hE_nn hE_bdd
    hnull_X hnull_Xt fun n hn1 ↦ by
      obtain ⟨B, hB, hPB, hB_good⟩ := hgood n hn1
      refine ⟨B, hB, hPB, hB_good.mono fun ω hgd hωB ↦ ?_⟩
      obtain ⟨hl1, hl2, hm0i, hχf, hχi, hr2, ha_le, hb_le⟩ := hgd hωB
      have := isProbMap (μ := condExpKernel P (ℱ (n - 1)) ω) ((hY n hn1).prodMk (hZ n hn1))
      have hKni := integrable_loss_of_excessRisk (integrable_compProd_of_memLp_two_of_chiSqDiv
        (K₁ := Kernel.prodMkLeft 𝓨 (Kn n ω)) (K₂ := Kernel.prodMkLeft 𝓨 K)
        (by simpa only [Kernel.prodMkLeft_apply] using hχf)
        (by simpa only [Kernel.prodMkLeft_apply] using hχi) hr2) hm0i
      exact ⟨hl1, hl2, hKni, integrable_loss_of_excessRisk (hr2.integrable one_le_two) hm0i, hm0i,
        prop_double_robust_l2 hχf hχi hr2 (ha n hn1) (hb n hn1) ha_le hb_le⟩

/-- **Fixed-betting `L²` type-I error inflation (`cbEVal`)**: specializing
`thm_antisymmetric_type_I_l2_cbEVal` to a constant betting fraction `0 ≤ lam` gives excess type-I
error at most `(∑ n ∈ Finset.Icc 1 N, δ n) + α * (Real.exp (lam * ∑ n ∈ Finset.Icc 1 N,
a n * b n) - 1)`. -/
theorem thm_antisymmetric_type_I_l2
    {lam : ℝ} {Xtilde X : ℕ → Ω → 𝓧} {a b : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (ha : ∀ n ≥ 1, 0 ≤ a n) (hb : ∀ n ≥ 1, 0 ≤ b n)
    (hXt : ∀ n ≥ 1, Measurable (Xtilde n)) (hX : ∀ n ≥ 1, Measurable (X n))
    (hY : ∀ n ≥ 1, Measurable (Y n)) (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hL_sm : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ l (mhat n ω (p.1, p.2.2), p.2.1)))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω) ≤ C)
    (hnull_X : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hnull_Xt : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Xtilde n ω', Y n ω', Z n ω')) ∈
        modelXNull (Kn n ω))
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        (∀ᵐ yz ∂P_YZ, chiSqDiv (Kn n ω yz.2) (K yz.2) ≠ ⊤) ∧
        Integrable (fun yz ↦ (chiSqDiv (Kn n ω yz.2) (K yz.2)).toReal) P_YZ ∧
        MemLp (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2)) 2
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        (∫ yz, (chiSqDiv (Kn n ω yz.2) (K yz.2)).toReal ∂P_YZ ≤ (a n) ^ 2) ∧
        (∫ q, excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2) ^ 2
          ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ≤ (b n) ^ 2)) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbEVal (mhat k ω') l lam (Xtilde k ω', X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * (Real.exp (lam * ∑ n ∈ Finset.Icc 1 N, a n * b n) - 1) := by
  have h := thm_antisymmetric_type_I_l2_cbEVal (lamhat := fun _ _ ↦ lam) (c := fun _ ↦ lam)
    N hα (fun _ _ ↦ hlam) ha hb hXt hX hY hZ (fun _ _ ↦ stronglyMeasurable_const) hL_sm
    hE_adp hE_nn hE_bdd hnull_X hnull_Xt fun n hn1 ↦ by
      obtain ⟨B, hB, hPB, hB_good⟩ := hgood n hn1
      exact ⟨B, hB, hPB, hB_good.mono fun ω hgd hωB ↦ ⟨hlam, le_rfl, hgd hωB⟩⟩
  simpa only [mul_assoc, ← Finset.mul_sum] using h

/-- **Linearized small-sum `L²` type-I error inflation (`cbEVal`)**: when
`lam * ∑ n ∈ Finset.Icc 1 N, a n * b n ≤ 1`, the exponential factor in
`thm_antisymmetric_type_I_l2` linearizes to
`(Real.exp 1 - 1) * (lam * ∑ n ∈ Finset.Icc 1 N, a n * b n)`. -/
theorem thm_antisymmetric_type_I_l2_linear
    {lam : ℝ} {Xtilde X : ℕ → Ω → 𝓧} {a b : ℕ → ℝ} (N : ℕ) {α : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (ha : ∀ n ≥ 1, 0 ≤ a n) (hb : ∀ n ≥ 1, 0 ≤ b n)
    (hsum : lam * ∑ n ∈ Finset.Icc 1 N, a n * b n ≤ 1)
    (hXt : ∀ n ≥ 1, Measurable (Xtilde n)) (hX : ∀ n ≥ 1, Measurable (X n))
    (hY : ∀ n ≥ 1, Measurable (Y n)) (hZ : ∀ n ≥ 1, Measurable (Z n))
    (hL_sm : ∀ n ≥ 1, @StronglyMeasurable (Ω × (𝓧 × 𝓨 × 𝓩)) ℝ _ ((ℱ (n - 1)).prod inferInstance)
      (Function.uncurry fun ω p ↦ l (mhat n ω (p.1, p.2.2), p.2.1)))
    (hE_adp : StronglyAdapted ℱ
      (fun n ω ↦ cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω)))
    (hE_nn : ∀ n ≥ 1,
      0 ≤ᵐ[P] fun ω ↦ cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω))
    (hE_bdd : ∀ n ≥ 1, ∃ C : ℝ, ∀ᵐ ω ∂P,
      cbEVal (mhat n ω) l lam (Xtilde n ω, X n ω, Y n ω, Z n ω) ≤ C)
    (hnull_X : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (X n ω', Y n ω', Z n ω')) ∈ modelXNull K)
    (hnull_Xt : ∀ n ≥ 1, ∀ᵐ ω ∂P,
      (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Xtilde n ω', Y n ω', Z n ω')) ∈
        modelXNull (Kn n ω))
    (hgood : ∀ n ≥ 1, ∃ B : Set Ω, MeasurableSet[ℱ (n - 1)] B ∧ 1 - δ n ≤ P.real B ∧
      ∀ᵐ ω ∂P, ω ∈ B →
        let P_YZ := (condExpKernel P (ℱ (n - 1)) ω).map (fun ω' ↦ (Y n ω', Z n ω'))
        Integrable (fun yz : 𝓨 × 𝓩 ↦ l (m0 yz.2, yz.1)) P_YZ ∧
        (∀ᵐ yz ∂P_YZ, chiSqDiv (Kn n ω yz.2) (K yz.2) ≠ ⊤) ∧
        Integrable (fun yz ↦ (chiSqDiv (Kn n ω yz.2) (K yz.2)).toReal) P_YZ ∧
        MemLp (fun q : (𝓨 × 𝓩) × 𝓧 ↦ excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2)) 2
          (P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ∧
        (∫ yz, (chiSqDiv (Kn n ω yz.2) (K yz.2)).toReal ∂P_YZ ≤ (a n) ^ 2) ∧
        (∫ q, excessRisk (mhat n ω) m0 l (q.2, q.1.1, q.1.2) ^ 2
          ∂(P_YZ ⊗ₘ Kernel.prodMkLeft 𝓨 K) ≤ (b n) ^ 2)) :
    P.real {ω | ∃ n ∈ Finset.Icc 1 N, 1 / α ≤ cumProdProcess
        (fun k ω' ↦ cbEVal (mhat k ω') l lam (Xtilde k ω', X k ω', Y k ω', Z k ω'))
        n ω} - α ≤ (∑ n ∈ Finset.Icc 1 N, δ n) +
        α * ((Real.exp 1 - 1) * (lam * ∑ n ∈ Finset.Icc 1 N, a n * b n)) := by
  have hexp := thm_antisymmetric_type_I_l2 N hα hlam ha hb hXt hX hY hZ hL_sm
    hE_adp hE_nn hE_bdd hnull_X hnull_Xt hgood
  have hlin := exp_sum_sub_one_le_mul_sum (Finset.Icc 1 N) (ε := fun n ↦ lam * (a n * b n))
    (fun n hn ↦ mul_nonneg hlam (mul_nonneg (ha n (Finset.mem_Icc.mp hn).1)
      (hb n (Finset.mem_Icc.mp hn).1)))
    (by rwa [← Finset.mul_sum])
  rw [← Finset.mul_sum] at hlin
  linarith [mul_le_mul_of_nonneg_left hlin hα.le]

end ScenarioTypeI

end SequentialInflation

end Papers.arxiv_2610_11388
