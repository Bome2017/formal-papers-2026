module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916 (v1), https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2610_13916.IntegralProbabilityMetric
public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic

import PaperLib.MeasureTheory.Constructions.CantorMeasure

/-!
# Sufficient Conditions for Uniform MMD Relaxation via Metric Comparison

This module formalizes Section 3.2 (`sufficient_conditions.tex`) of Kachaiev, Brogat-Motte, Villa,
and Rosasco (`arXiv:2610.13916v1`), establishing verifiable metric-comparison criteria for uniform
geometric MMD relaxation (`IsUniformMMDRelaxed`) together with two dynamical-system
benchmarks separating MMD relaxation from total-variation ergodicity:

1. **Control by total variation**: invariance of `tvTestClass` under Markov operators,
   non-expansiveness of Markov transitions in `probTvDist`, the comparison inequality
   $\mathrm{MMD}_\phi(\mu, \nu) \le 2\kappa\,\|\mu - \nu\|_{\mathrm{TV}}$ for $\kappa$-bounded
   strongly measurable feature maps, and transfer of uniform total-variation ergodicity to
   `IsUniformMMDRelaxed P π ϕ (2 * κ * C_TV) θ`.
2. **Deterministic contraction on $[0, 1]$**: for $T_q(x) = q x$ with $q \in (0, 1)$, the
   deterministic Markov kernel `detContractKernel` has unique invariant probability
   measure $\pi = \delta_0$ (`detContractInvMeasure`), fails to converge in total
   variation ($\|P_q^n(x, \cdot) - \delta_0\|_{\mathrm{TV}} = 1$ for all $x \in (0, 1]$ and
   $n \in \mathbb{N}$), and satisfies `IsUniformMMDRelaxed` with constants $(L, q^\beta)$ for every
   $\beta \in (0, 1]$ and $\beta$-Hölder feature map $\phi$.
3. **Control by $W_1$ contraction and synchronous coupling**: Lipschitz comparison
   $\mathrm{MMD}_\phi(\mu, \nu) \le L_\phi W_1(\mu, \nu)$, uniform $W_1$ and MMD relaxation under
   Dobrushin's pointwise $W_1$-contraction condition with scale $L_\phi\,\mathrm{diam}(X)$, and the
   synchronous coupling bound for iterated random functions $X_{n+1} = F(X_n, \xi_{n+1})$.
4. **Cantor autoregressive stochastic dynamical system on $[0, 1]$**: for
   $X_{n+1} = \frac{1}{3} X_n + \xi_{n+1}$ with $\xi_{n+1} \in \{0, 2/3\}$ equally likely
   (`cantorKernel`), the Cantor distribution on $[0, 1]$
   (`cantorUnitMeasure`) is the unique invariant probability measure, `cantorKernel`
   satisfies Dobrushin's $W_1$-contraction with factor $\Lambda = 1/3$ and hence
   `IsUniformMMDRelaxed cantorKernel cantorUnitMeasure ϕ L_ϕ (1 / 3)` for every $L_\phi$-Lipschitz
   feature map $\phi$, while $\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} = 1$ for **every**
   $x \in [0, 1]$ and **every** $n \in \mathbb{N}$.

## Main declarations

- `markovOp_mem_tvTestClass`, `probTvDist_comp_le`,
  `mmd_le_two_mul_probTvDist`, `isUniformMMDRelaxed_of_tv_ergodic`:
  total-variation control of MMD and uniform TV ergodicity transfer.
- `detContractMap`, `detContractKernel`,
  `detContractInvMeasure`, `invariant_detContractInvMeasure`,
  `eq_detContractInvMeasure_of_invariant`,
  `probTvDist_detContractKernel_pow`,
  `isUniformMMDRelaxed_detContractKernel_holder`,
  `isUniformMMDRelaxed_detContractKernel_lipschitz`: deterministic contraction map on
  $[0, 1]$, unique Dirac invariant law, TV non-convergence, and $\beta$-Hölder MMD relaxation.
- `mmd_le_mul_wassersteinEDist_toReal_of_hasFiniteMoment`,
  `mmd_le_mul_wassersteinEDist_toReal`,
  `wassersteinEDist_pow_le_diam_mul_pow`,
  `isUniformMMDRelaxed_of_dobrushin`, `iteratedRandomKernel`,
  `wassersteinEDist_iteratedRandomKernel_le`: $W_1$ control of MMD, Dobrushin
  relaxation, and synchronous coupling for iterated random functions.
- `cantorStepMap`, `bernoulliHalfMeasure`,
  `cantorKernel`, `cantorUnitMeasure`,
  `invariant_cantorUnitMeasure`,
  `wassersteinEDist_cantorKernel_le`,
  `eq_cantorUnitMeasure_of_invariant`,
  `isUniformMMDRelaxed_cantorKernel`,
  `probTvDist_cantorKernel_pow`: Cantor autoregressive Markov chain, unique Cantor
  invariant distribution, $1/3$-Lipschitz MMD relaxation, and universal total-variation separation.

## Source correspondence

- `sufficient_conditions.tex`:
  - `\label{sec:comparison}`, `\label{par:tv-discussion}` (`sufficient_conditions.tex:6-21`):
    `markovOp_mem_tvTestClass`, `probTvDist_comp_le`,
    `mmdEDist_le_two_mul_probTvDist`, `mmd_le_two_mul_probTvDist`,
    `isUniformMMDRelaxed_of_tv_ergodic`.
  - Deterministic map example (`sufficient_conditions.tex:25-42`):
    `detContractMap`, `detContractKernel`,
    `detContractInvMeasure`, `invariant_detContractInvMeasure`,
    `eq_detContractInvMeasure_of_invariant`,
    `probTvDist_detContractKernel_pow`,
    `isUniformMMDRelaxed_detContractKernel_holder`,
    `isUniformMMDRelaxed_detContractKernel_lipschitz`.
  - `\label{eq:mmd-controlled-by-w1}`, `\label{eq:w1-pointwise-contraction}`,
    `\label{eq:w1-uniform-relaxation}`, `\label{eq:w1-control}` (`sufficient_conditions.tex:44-87`):
    `mmdEDist_le_mul_wassersteinEDist_of_hasFiniteMoment`,
    `mmd_le_mul_wassersteinEDist_toReal_of_hasFiniteMoment`,
    `mmd_le_mul_wassersteinEDist_toReal`,
    `wassersteinEDist_pow_le_diam_mul_pow`,
    `isUniformMMDRelaxed_of_dobrushin`.
  - `\label{eq:w1-coupling}` (`sufficient_conditions.tex:89-103`):
    `iteratedRandomKernel`, `wassersteinEDist_map_le_of_ae_dist_le`,
    `wassersteinEDist_iteratedRandomKernel_le`.
  - Cantor stochastic dynamical system example (`sufficient_conditions.tex:108-141`):
    `cantorStepMap`, `bernoulliHalfMeasure`,
    `cantorKernel`, `cantorUnitMeasure`,
    `invariant_cantorUnitMeasure`,
    `wassersteinEDist_cantorKernel_le`,
    `eq_cantorUnitMeasure_of_invariant`,
    `diam_univ_unitInterval`,
    `isUniformMMDRelaxed_cantorKernel`,
    `probTvDist_cantorKernel_pow`.

-/

@[expose] public section

open Filter ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Control by total variation -/

section TotalVariationControl

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every Markov kernel preserves `[0, 1]`-valued measurable test functions: if
$f \in \mathcal{F}_{\mathrm{TV}}(Y)$, then $x \mapsto \int f(y)\,P(x, \mathrm{d}y)$ belongs to
$\mathcal{F}_{\mathrm{TV}}(X)$. -/
theorem markovOp_mem_tvTestClass (P : Kernel X Y) [IsMarkovKernel P] {f : Y → ℝ}
    (hf : f ∈ tvTestClass Y) :
    (fun x ↦ ∫ y, f y ∂P x) ∈ tvTestClass X := by
  rw [mem_tvTestClass_iff] at hf ⊢
  refine ⟨hf.1.stronglyMeasurable.integral_kernel.measurable, fun x ↦ ⟨?_, ?_⟩⟩
  · exact integral_nonneg fun y ↦ (hf.2 y).1
  · have hint : Integrable f (P x) :=
      Integrable.of_bound hf.1.aestronglyMeasurable 1 (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf.2 y).1]
        exact (hf.2 y).2)
    exact (integral_mono hint (integrable_const 1) fun y ↦ (hf.2 y).2).trans_eq (by simp)

/-- Markov kernels are non-expansive in probability-normalized total variation distance:
$\|\mu P - \nu P\|_{\mathrm{TV}} \le \|\mu - \nu\|_{\mathrm{TV}}$. -/
theorem probTvDist_comp_le (P : Kernel X Y) [IsMarkovKernel P] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (P ∘ₘ μ) (P ∘ₘ ν) ≤ probTvDist μ ν := by
  have hle : ipmEDist (tvTestClass Y) (P ∘ₘ μ) (P ∘ₘ ν) ≤ ipmEDist (tvTestClass X) μ ν := by
    refine ipmEDist_le fun f hf ↦ ?_
    have hf_int (σ : Measure X) [IsProbabilityMeasure σ] : Integrable f (P ∘ₘ σ) :=
      isBoundedMeasurableClass_tvTestClass.integrable hf (P ∘ₘ σ)
    have hf_comp (σ : Measure X) [IsProbabilityMeasure σ] :
        ∫ y, f y ∂(P ∘ₘ σ) = ∫ x, (∫ y, f y ∂P x) ∂σ := by
      have hint : Integrable f ((P ∘ₖ Kernel.const Unit σ) ()) := by
        rw [← Measure.comp_eq_comp_const_apply]
        exact hf_int σ
      rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hint, Kernel.const_apply]
    have hmem : (fun x ↦ ∫ y, f y ∂P x) ∈ tvTestClass X := markovOp_mem_tvTestClass P hf
    refine ⟨hf_int μ, hf_int ν, ?_⟩
    rw [hf_comp μ, hf_comp ν]
    exact le_ipmEDist hmem
      (isBoundedMeasurableClass_tvTestClass.integrable hmem μ)
      (isBoundedMeasurableClass_tvTestClass.integrable hmem ν)
  rw [ipmEDist_tvTestClass_eq_ofReal_probTvDist,
    ipmEDist_tvTestClass_eq_ofReal_probTvDist] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (probTvDist_nonneg μ ν)).mp hle

/-- Extended-valued total-variation control of MMD for a uniformly $\kappa$-bounded strongly
measurable feature map:
$\mathrm{mmdEDist}\,\phi\,\mu\,\nu \le \mathrm{ofReal}(2\kappa\,\|\mu - \nu\|_{\mathrm{TV}})$. -/
theorem mmdEDist_le_two_mul_probTvDist {ϕ : X → H} {κ : ℝ} (hκ : 0 ≤ κ)
    (hϕ_meas : StronglyMeasurable ϕ) (hϕ_bdd : ∀ x, ‖ϕ x‖ ≤ κ)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mmdEDist ϕ μ ν ≤ ENNReal.ofReal (2 * κ * probTvDist μ ν) := by
  rw [mmdEDist_def]
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · simp only [mul_zero, zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    refine le_antisymm (ipmEDist_le fun f hf ↦ ?_) zero_le
    rw [mem_featureTestClass_iff] at hf
    obtain ⟨h, -, rfl⟩ := hf
    have hzero (x : X) : featureEval ϕ h x = 0 := by
      rw [featureEval_apply, norm_le_zero_iff.mp (hϕ_bdd x), inner_zero_right]
    have hfn : featureEval ϕ h = 0 := funext hzero
    rw [hfn]
    exact ⟨integrable_zero _ _ _, integrable_zero _ _ _, by simp⟩
  · have h2κ : 0 < 2 * κ := by positivity
    have hsub : ∀ f ∈ featureTestClass ϕ, ∃ g ∈ tvTestClass X, ∃ c : ℝ,
        f = fun x ↦ (2 * κ) * g x + c := by
      intro f hf
      rw [mem_featureTestClass_iff] at hf
      obtain ⟨h, hh, rfl⟩ := hf
      have hf_meas : Measurable (featureEval ϕ h) :=
        ((innerSL ℝ h).continuous.comp_stronglyMeasurable hϕ_meas).measurable
      have hf_abs (x : X) : |featureEval ϕ h x| ≤ κ :=
        (abs_featureEval_le ϕ h x).trans
          ((mul_le_mul hh (hϕ_bdd x) (norm_nonneg _) zero_le_one).trans_eq (one_mul κ))
      refine ⟨fun x ↦ (featureEval ϕ h x + κ) / (2 * κ), ?_, -κ, ?_⟩
      · rw [mem_tvTestClass_iff]
        refine ⟨(hf_meas.add measurable_const).div_const (2 * κ), fun x ↦ ?_⟩
        have hx := abs_le.mp (hf_abs x)
        exact ⟨div_nonneg (by linarith) h2κ.le, (div_le_one h2κ).mpr (by linarith)⟩
      · ext x
        field_simp [h2κ.ne']
        ring
    calc ipmEDist (featureTestClass ϕ) μ ν
        ≤ ENNReal.ofReal (2 * κ) * ipmEDist (tvTestClass X) μ ν :=
          ipmEDist_le_mul_of_isBoundedMeasurableClass
            isBoundedMeasurableClass_tvTestClass h2κ hsub μ ν
      _ = ENNReal.ofReal (2 * κ * probTvDist μ ν) := by
          rw [ipmEDist_tvTestClass_eq_ofReal_probTvDist, ← ENNReal.ofReal_mul h2κ.le]

/-- **Total-variation upper bound on MMD**: if $\phi : X \to \mathcal{H}$ is strongly measurable
and satisfies $\|\phi(x)\|_{\mathcal{H}} \le \kappa$ ($\kappa \ge 0$), then
$\mathrm{MMD}_\phi(\mu, \nu) \le 2\kappa\,\|\mu - \nu\|_{\mathrm{TV}}$ for all probability
measures $\mu$ and $\nu$. -/
theorem mmd_le_two_mul_probTvDist {ϕ : X → H} {κ : ℝ} (hκ : 0 ≤ κ)
    (hϕ_meas : StronglyMeasurable ϕ) (hϕ_bdd : ∀ x, ‖ϕ x‖ ≤ κ)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mmd ϕ μ ν ≤ 2 * κ * probTvDist μ ν := by
  rw [mmd_def]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by positivity) (probTvDist_nonneg μ ν))
    (mmdEDist_le_two_mul_probTvDist hκ hϕ_meas hϕ_bdd μ ν)

/-- **Uniform total-variation ergodicity implies uniform MMD relaxation**: if
$\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \le C_{\mathrm{TV}}\,\theta^n$ for all $n \in \mathbb{N}$
and $x \in X$ ($C_{\mathrm{TV}} \ge 0$, $\theta \in [0, 1)$) and $\phi$ is strongly measurable with
$\|\phi(x)\|_{\mathcal{H}} \le \kappa$ ($\kappa \ge 0$), then
`IsUniformMMDRelaxed P π ϕ (2 * κ * C_TV) θ` holds. -/
theorem isUniformMMDRelaxed_of_tv_ergodic {P : Kernel X X} [IsMarkovKernel P]
    {π : Measure X} [IsProbabilityMeasure π] {ϕ : X → H} {κ C_TV θ : ℝ}
    (hκ : 0 ≤ κ) (hϕ_meas : StronglyMeasurable ϕ) (hϕ_bdd : ∀ x, ‖ϕ x‖ ≤ κ)
    (hCTV : 0 ≤ C_TV) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (htv : ∀ (n : ℕ) (x : X), probTvDist ((P ^ n) x) π ≤ C_TV * θ ^ n) :
    IsUniformMMDRelaxed P π ϕ (2 * κ * C_TV) θ :=
  IsUniformMMDRelaxed.of_norm_le hϕ_meas hϕ_bdd (by positivity) hθ₀ hθ₁ fun n x ↦ by
    calc mmd ϕ ((P ^ n) x) π
        ≤ 2 * κ * probTvDist ((P ^ n) x) π :=
          mmd_le_two_mul_probTvDist hκ hϕ_meas hϕ_bdd ((P ^ n) x) π
      _ ≤ 2 * κ * (C_TV * θ ^ n) :=
          mul_le_mul_of_nonneg_left (htv n x) (by positivity)
      _ = 2 * κ * C_TV * θ ^ n := by ring

end TotalVariationControl

/-! ### 2. Deterministic contracting map on $[0, 1]$ (Example 3.9) -/

section DeterministicMapExample

/-- Deterministic linear contraction $T_q(x) = q x$ on $[0, 1]$ for $q \in [0, 1]$. -/
def detContractMap {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (x : Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨q * x.1, mul_nonneg hq₀ x.2.1, by nlinarith [x.2.1, x.2.2]⟩

/-- Definitional unfolding of `detContractMap`. -/
theorem detContractMap_def {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (x : Set.Icc (0 : ℝ) 1) :
    detContractMap hq₀ hq₁ x =
      ⟨q * x.1, mul_nonneg hq₀ x.2.1, by nlinarith [x.2.1, x.2.2]⟩ :=
  rfl

@[simp, grind =]
theorem coe_detContractMap {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (x : Set.Icc (0 : ℝ) 1) :
    (detContractMap hq₀ hq₁ x : ℝ) = q * x.1 :=
  rfl

theorem continuous_detContractMap {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    Continuous (detContractMap hq₀ hq₁) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem measurable_detContractMap {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    Measurable (detContractMap hq₀ hq₁) :=
  (continuous_detContractMap hq₀ hq₁).measurable

/-- Explicit formula for the $n$-th iterate of `detContractMap`: $T_q^n(x) = q^n x$. -/
@[simp, grind =]
theorem coe_iterate_detContractMap {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ)
    (x : Set.Icc (0 : ℝ) 1) :
    (((detContractMap hq₀ hq₁)^[n] x : Set.Icc (0 : ℝ) 1) : ℝ) = q ^ n * x.1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, coe_detContractMap, pow_succ]
    ring

/-- Deterministic Markov transition kernel $P_q(x, \cdot) = \delta_{q x}$ on $[0, 1]$. -/
noncomputable def detContractKernel {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  Kernel.deterministic (detContractMap hq₀ hq₁) (measurable_detContractMap hq₀ hq₁)

/-- Definitional unfolding of `detContractKernel`. -/
theorem detContractKernel_def {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    detContractKernel hq₀ hq₁ =
      Kernel.deterministic (detContractMap hq₀ hq₁) (measurable_detContractMap hq₀ hq₁) :=
  rfl

/-- `detContractKernel` is a Markov kernel on `[0, 1]`. -/
instance instIsMarkovKernelDetContractKernel {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    IsMarkovKernel (detContractKernel hq₀ hq₁) := by
  rw [detContractKernel_def]
  infer_instance

@[simp, grind =]
theorem detContractKernel_apply {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (x : Set.Icc (0 : ℝ) 1) :
    detContractKernel hq₀ hq₁ x = Measure.dirac (detContractMap hq₀ hq₁ x) :=
  Kernel.deterministic_apply _ x

/-- The $n$-step transition law of `detContractKernel` from $x$ is the Dirac point mass at
$T_q^n(x) = q^n x$. -/
@[simp, grind =]
theorem detContractKernel_pow_apply {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (n : ℕ)
    (x : Set.Icc (0 : ℝ) 1) :
    (detContractKernel hq₀ hq₁ ^ n) x = Measure.dirac ((detContractMap hq₀ hq₁)^[n] x) := by
  rw [detContractKernel_def, Kernel.deterministic_pow, Kernel.deterministic_apply]

/-- Dirac point-mass invariant measure $\pi_0 = \delta_0$ on $[0, 1]$. -/
noncomputable def detContractInvMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.dirac ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- Definitional unfolding of `detContractInvMeasure`. -/
theorem detContractInvMeasure_def :
    detContractInvMeasure = Measure.dirac ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ :=
  rfl

/-- `detContractInvMeasure` is a probability measure on `[0, 1]`. -/
instance instIsProbabilityMeasureDetContractInvMeasure :
    IsProbabilityMeasure detContractInvMeasure := by
  rw [detContractInvMeasure_def]
  infer_instance

/-- $\pi_0 = \delta_0$ is invariant under `detContractKernel`. -/
theorem invariant_detContractInvMeasure {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    (detContractKernel hq₀ hq₁).Invariant detContractInvMeasure := by
  rw [Kernel.Invariant, detContractInvMeasure_def, Measure.dirac_bind (Kernel.measurable _),
    detContractKernel_apply]
  congr 1
  ext
  simp

/-- **Uniqueness of the invariant probability measure $\delta_0$**: for $q \in [0, 1)$, $\delta_0$
is the unique invariant probability measure of `detContractKernel`. -/
theorem eq_detContractInvMeasure_of_invariant {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    {μ : Measure (Set.Icc (0 : ℝ) 1)} [IsProbabilityMeasure μ]
    (hμ : (detContractKernel hq₀ hq₁.le).Invariant μ) :
    μ = detContractInvMeasure := by
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have htail (n : ℕ) : μ {y : Set.Icc (0 : ℝ) 1 | q ^ n < (y : ℝ)} = 0 := by
    have hpow : ((detContractKernel hq₀ hq₁.le ^ n : Kernel _ _) ∘ₘ μ) = μ := hμ.pow_comp n
    have hmap : μ.map ((detContractMap hq₀ hq₁.le)^[n]) = μ := by
      rwa [detContractKernel_def, Kernel.deterministic_pow,
        Measure.deterministic_comp_eq_map] at hpow
    have hmeas : MeasurableSet {y : Set.Icc (0 : ℝ) 1 | q ^ n < (y : ℝ)} :=
      isOpen_lt continuous_const continuous_subtype_val |>.measurableSet
    rw [← hmap, Measure.map_apply ((measurable_detContractMap hq₀ hq₁.le).iterate n) hmeas]
    have hempty :
        (detContractMap hq₀ hq₁.le)^[n] ⁻¹' {y : Set.Icc (0 : ℝ) 1 | q ^ n < (y : ℝ)} = ∅ := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, coe_iterate_detContractMap, mem_empty_iff_false,
        iff_false, not_lt]
      exact mul_le_of_le_one_right (pow_nonneg hq₀ n) x.2.2
    rw [hempty, measure_empty]
  have hcompl_sub : ({z₀} : Set (Set.Icc (0 : ℝ) 1))ᶜ ⊆
      ⋃ n : ℕ, {y : Set.Icc (0 : ℝ) 1 | q ^ n < (y : ℝ)} := by
    intro y hy
    have hy_pos : 0 < (y : ℝ) := by
      rcases eq_or_lt_of_le y.2.1 with hy0 | hy_pos
      · exact False.elim (hy (Subtype.ext hy0.symm))
      · exact hy_pos
    obtain ⟨n, hn⟩ := ((tendsto_order.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁)).2 (y : ℝ) hy_pos).exists
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hcompl_zero : μ ({z₀} : Set (Set.Icc (0 : ℝ) 1))ᶜ = 0 :=
    le_antisymm ((measure_mono hcompl_sub).trans
      ((measure_iUnion_le _).trans (by simp [htail]))) zero_le
  have hz₀_one : μ {z₀} = 1 := by
    have h := measure_add_measure_compl (s := ({z₀} : Set (Set.Icc (0 : ℝ) 1)))
      (measurableSet_singleton z₀) (μ := μ)
    rw [hcompl_zero, add_zero, measure_univ] at h
    exact h
  rw [detContractInvMeasure_def]
  ext A hA
  by_cases hz : z₀ ∈ A
  · have hsub : Aᶜ ⊆ ({z₀} : Set (Set.Icc (0 : ℝ) 1))ᶜ :=
      compl_subset_compl.mpr (singleton_subset_iff.mpr hz)
    have hAc : μ Aᶜ = 0 := measure_mono_null hsub hcompl_zero
    have h := measure_add_measure_compl hA (μ := μ)
    rw [hAc, add_zero, measure_univ] at h
    rw [h, Measure.dirac_apply_of_mem hz]
  · have hsub : A ⊆ ({z₀} : Set (Set.Icc (0 : ℝ) 1))ᶜ :=
      fun x hx hxz ↦ hz (hxz ▸ hx)
    rw [measure_mono_null hsub hcompl_zero, Measure.dirac_apply' _ hA, indicator_of_notMem hz]

/-- **Failure of total-variation convergence**: for every $q \in (0, 1]$, every initial state
$x \in (0, 1]$, and every step $n \in \mathbb{N}$,
$\|P_q^n(x, \cdot) - \delta_0\|_{\mathrm{TV}} = 1$. -/
theorem probTvDist_detContractKernel_pow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    {x : Set.Icc (0 : ℝ) 1} (hx : 0 < (x : ℝ)) (n : ℕ) :
    probTvDist ((detContractKernel hq₀.le hq₁ ^ n) x) detContractInvMeasure = 1 := by
  rw [detContractKernel_pow_apply, probTvDist_dirac_left, detContractInvMeasure_def]
  have hne : (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ≠
      (detContractMap hq₀.le hq₁)^[n] x := by
    intro heq
    have hval := congrArg Subtype.val heq
    simp only [coe_iterate_detContractMap] at hval
    linarith [mul_pos (pow_pos hq₀ n) hx]
  rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_of_notMem (by simpa [mem_singleton_iff] using hne)]
  simp

/-- **Uniform geometric MMD relaxation for $\beta$-Hölder feature maps**: for $q \in (0, 1)$,
$\beta > 0$ (in particular $\beta \in (0, 1]$), and any $\beta$-Hölder map
$\phi : [0, 1] \to \mathcal{H}$ with constant $L \ge 0$,
`IsUniformMMDRelaxed (detContractKernel hq₀.le hq₁.le) detContractInvMeasure ϕ L (q ^ β)` holds. -/
theorem isUniformMMDRelaxed_detContractKernel_holder {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {q β L : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hβ₀ : 0 < β) (hL : 0 ≤ L)
    {ϕ : Set.Icc (0 : ℝ) 1 → H}
    (hϕ : ∀ x y : Set.Icc (0 : ℝ) 1, ‖ϕ x - ϕ y‖ ≤ L * |(x : ℝ) - (y : ℝ)| ^ β) :
    IsUniformMMDRelaxed (detContractKernel hq₀.le hq₁.le) detContractInvMeasure ϕ L (q ^ β) := by
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hcont : Continuous ϕ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    rcases eq_or_lt_of_le hL with rfl | hL_pos
    · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
      have h0 : ‖ϕ y - ϕ x‖ ≤ 0 := by simpa using hϕ y x
      rw [dist_eq_norm]
      exact h0.trans_lt hε
    · set δ : ℝ := (ε / (L + 1)) ^ β⁻¹
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
      refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
      have hd_lt : |(y : ℝ) - (x : ℝ)| < δ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hy
      have hrpow : |(y : ℝ) - (x : ℝ)| ^ β ≤ ε / (L + 1) := by
        calc |(y : ℝ) - (x : ℝ)| ^ β ≤ δ ^ β :=
              Real.rpow_le_rpow (abs_nonneg _) hd_lt.le hβ₀.le
          _ = ε / (L + 1) := by
              rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hβ₀.ne', Real.rpow_one]
      rw [dist_eq_norm]
      calc ‖ϕ y - ϕ x‖ ≤ L * |(y : ℝ) - (x : ℝ)| ^ β := hϕ y x
        _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hrpow hL
        _ < (L + 1) * (ε / (L + 1)) :=
            mul_lt_mul_of_pos_right (lt_add_one L) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  have hbdd (x : Set.Icc (0 : ℝ) 1) : ‖ϕ x‖ ≤ ‖ϕ z₀‖ + L := by
    have hx_le : |(x : ℝ) - (z₀ : ℝ)| ≤ 1 := by
      simp only [z₀, sub_zero, abs_of_nonneg x.2.1]
      exact x.2.2
    have hrpow : |(x : ℝ) - (z₀ : ℝ)| ^ β ≤ 1 :=
      (Real.rpow_le_rpow (abs_nonneg _) hx_le hβ₀.le).trans_eq (Real.one_rpow β)
    calc ‖ϕ x‖ = ‖(ϕ x - ϕ z₀) + ϕ z₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖ϕ x - ϕ z₀‖ + ‖ϕ z₀‖ := norm_add_le _ _
      _ ≤ L * |(x : ℝ) - (z₀ : ℝ)| ^ β + ‖ϕ z₀‖ := add_le_add (hϕ x z₀) le_rfl
      _ ≤ L * 1 + ‖ϕ z₀‖ := add_le_add (mul_le_mul_of_nonneg_left hrpow hL) le_rfl
      _ = ‖ϕ z₀‖ + L := by ring
  have hqβ₀ : 0 ≤ q ^ β := Real.rpow_nonneg hq₀.le β
  have hqβ₁ : q ^ β < 1 := Real.rpow_lt_one hq₀.le hq₁ hβ₀
  refine IsUniformMMDRelaxed.of_norm_le hcont.stronglyMeasurable hbdd hL hqβ₀ hqβ₁ fun n x ↦ ?_
  have hint_x : Integrable ϕ (Measure.dirac ((detContractMap hq₀.le hq₁.le)^[n] x)) :=
    Integrable.of_bound hcont.stronglyMeasurable.aestronglyMeasurable (‖ϕ z₀‖ + L) (.of_forall hbdd)
  have hint_0 : Integrable ϕ (Measure.dirac z₀) :=
    Integrable.of_bound hcont.stronglyMeasurable.aestronglyMeasurable (‖ϕ z₀‖ + L) (.of_forall hbdd)
  rw [detContractKernel_pow_apply, detContractInvMeasure_def,
    mmd_eq_norm_meanEmbedding_sub hint_x hint_0, meanEmbedding_dirac, meanEmbedding_dirac]
  have hx_pow : |(q ^ n * (x : ℝ))| ^ β ≤ (q ^ β) ^ n := by
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg hq₀.le n) x.2.1),
      Real.mul_rpow (pow_nonneg hq₀.le n) x.2.1]
    have hxβ : (x : ℝ) ^ β ≤ 1 :=
      (Real.rpow_le_rpow x.2.1 x.2.2 hβ₀.le).trans_eq (Real.one_rpow β)
    have hq_comm : (q ^ n) ^ β = (q ^ β) ^ n := by
      rw [← Real.rpow_natCast q n, ← Real.rpow_mul hq₀.le, mul_comm, Real.rpow_mul hq₀.le,
        Real.rpow_natCast]
    calc (q ^ n) ^ β * (x : ℝ) ^ β ≤ (q ^ n) ^ β * 1 :=
          mul_le_mul_of_nonneg_left hxβ (by positivity)
      _ = (q ^ β) ^ n := by rw [mul_one, hq_comm]
  have hbound := hϕ ((detContractMap hq₀.le hq₁.le)^[n] x) z₀
  simp only [coe_iterate_detContractMap, z₀, sub_zero] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left hx_pow hL)

/-- Specialization of `isUniformMMDRelaxed_detContractKernel_holder` to $L$-Lipschitz feature maps
($\beta = 1$), giving rate $\theta = q$ and constant $C = L$. -/
theorem isUniformMMDRelaxed_detContractKernel_lipschitz {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {L : ℝ≥0} {ϕ : Set.Icc (0 : ℝ) 1 → H} (hϕ : LipschitzWith L ϕ) :
    IsUniformMMDRelaxed (detContractKernel hq₀.le hq₁.le) detContractInvMeasure ϕ L q := by
  simpa only [Real.rpow_one] using
    isUniformMMDRelaxed_detContractKernel_holder hq₀ hq₁ zero_lt_one L.coe_nonneg
      fun x y ↦ by
        simpa only [Real.rpow_one, ← dist_eq_norm, Subtype.dist_eq, Real.dist_eq] using
          hϕ.dist_le_mul x y

end DeterministicMapExample

/-! ### 3. Control by $W_1$ contraction and synchronous coupling -/

section WassersteinControl

/-- Extended-valued $W_1$ control of MMD for $L_\phi$-Lipschitz feature maps on probability
measures with finite first moments:
$\mathrm{mmdEDist}\,\phi\,\mu\,\nu \le L_\phi\,W_1(\mu, \nu)$. -/
theorem mmdEDist_le_mul_wassersteinEDist_of_hasFiniteMoment {X H : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L_ϕ : ℝ≥0} {ϕ : X → H}
    (hϕ : LipschitzWith L_ϕ ϕ) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    mmdEDist ϕ μ ν ≤ (L_ϕ : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν := by
  rw [mmdEDist_def]
  refine ipmEDist_le fun f hf ↦ ?_
  rw [mem_featureTestClass_iff] at hf
  obtain ⟨h, hh, rfl⟩ := hf
  have hf_lip : LipschitzWith L_ϕ (featureEval ϕ h) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.dist_eq, featureEval_apply, featureEval_apply, ← inner_sub_right]
    calc |⟪h, ϕ x - ϕ y⟫_ℝ| ≤ ‖h‖ * ‖ϕ x - ϕ y‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * (L_ϕ * dist x y) :=
          mul_le_mul hh (dist_eq_norm (ϕ x) (ϕ y) ▸ hϕ.dist_le_mul x y) (norm_nonneg _) zero_le_one
      _ = L_ϕ * dist x y := one_mul _
  refine ⟨hμ.integrable_of_lipschitzWith hf_lip, hν.integrable_of_lipschitzWith hf_lip, ?_⟩
  rcases eq_or_ne L_ϕ 0 with rfl | hL_ne
  · obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
    have hconst : ∀ x, featureEval ϕ h x = featureEval ϕ h x₀ := fun x ↦ by
      have hd := hf_lip.dist_le_mul x x₀
      simpa [Real.dist_eq, sub_eq_zero] using hd
    simp only [hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero,
      ENNReal.ofReal_zero, zero_le]
  · have hL_pos : 0 < (L_ϕ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL_ne)
    set g : X → ℝ := fun x ↦ (L_ϕ : ℝ)⁻¹ * featureEval ϕ h x
    have hg_lip : LipschitzWith 1 g := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [Real.dist_eq]
      dsimp only [g]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
      calc (L_ϕ : ℝ)⁻¹ * |featureEval ϕ h x - featureEval ϕ h y|
          ≤ (L_ϕ : ℝ)⁻¹ * ((L_ϕ : ℝ) * dist x y) :=
            mul_le_mul_of_nonneg_left (Real.dist_eq _ _ ▸ hf_lip.dist_le_mul x y)
              (inv_nonneg.mpr hL_pos.le)
        _ = (1 : ℝ≥0) * dist x y := by simp [inv_mul_cancel_left₀ hL_pos.ne']
    have hg_abs : ENNReal.ofReal |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ TauCeti.wassersteinEDist 1 μ ν := by
      rcases le_total 0 (∫ x, g x ∂μ - ∫ x, g x ∂ν) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip
          (hμ.integrable_of_lipschitzWith hg_lip) (hν.integrable_of_lipschitzWith hg_lip)
      · have hneg_eq : -(∫ x, g x ∂μ - ∫ x, g x ∂ν) = ∫ x, (-g) x ∂μ - ∫ x, (-g) x ∂ν := by
          simp only [Pi.neg_apply, integral_neg]
          ring
        rw [abs_of_nonpos hneg, hneg_eq]
        exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip.neg
          (hμ.integrable_of_lipschitzWith hg_lip.neg) (hν.integrable_of_lipschitzWith hg_lip.neg)
    have hscale : ∫ x, featureEval ϕ h x ∂μ - ∫ x, featureEval ϕ h x ∂ν =
        (L_ϕ : ℝ) * (∫ x, g x ∂μ - ∫ x, g x ∂ν) := by
      have hfg (x : X) : featureEval ϕ h x = (L_ϕ : ℝ) * g x := by
        dsimp only [g]; rw [mul_inv_cancel_left₀ hL_pos.ne']
      simp_rw [hfg, integral_const_mul, ← mul_sub]
    rw [hscale, abs_mul, abs_of_pos hL_pos, ENNReal.ofReal_mul hL_pos.le, ENNReal.ofReal_coe_nnreal]
    exact mul_le_mul_right hg_abs _

/-- **$W_1$ upper bound on MMD for finite-first-moment laws**: for any $L_\phi$-Lipschitz feature
map $\phi : X \to \mathcal{H}$ and probability measures $\mu, \nu \in \mathcal{P}_1(X)$,
$\mathrm{MMD}_\phi(\mu, \nu) \le L_\phi\,W_1(\mu, \nu)$. -/
theorem mmd_le_mul_wassersteinEDist_toReal_of_hasFiniteMoment {X H : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L_ϕ : ℝ≥0} {ϕ : X → H}
    (hϕ : LipschitzWith L_ϕ ϕ) {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) :
    mmd ϕ μ ν ≤ (L_ϕ : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hw_fin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hμ).mp
      hν
  have htop : (L_ϕ : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hw_fin
  rw [mmd_def]
  have hr := ENNReal.toReal_mono htop (mmdEDist_le_mul_wassersteinEDist_of_hasFiniteMoment hϕ hμ hν)
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at hr

/-- **$W_1$ upper bound on MMD on bounded metric spaces**: for any $L_\phi$-Lipschitz feature map
$\phi : X \to \mathcal{H}$ and probability measures $\mu$ and $\nu$,
$\mathrm{MMD}_\phi(\mu, \nu) \le L_\phi\,W_1(\mu, \nu)$. -/
theorem mmd_le_mul_wassersteinEDist_toReal {X H : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L_ϕ : ℝ≥0} {ϕ : X → H} (hϕ : LipschitzWith L_ϕ ϕ)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    mmd ϕ μ ν ≤ (L_ϕ : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  exact mmd_le_mul_wassersteinEDist_toReal_of_hasFiniteMoment hϕ
    (TauCeti.hasFiniteMoment_of_boundedSpace μ) (TauCeti.hasFiniteMoment_of_boundedSpace ν)

/-- **Uniform $n$-step $W_1$ relaxation under Dobrushin's pointwise contraction condition**: on a
bounded Polish Borel space, if $W_1(P(x, \cdot), P(y, \cdot)) \le \theta\,d(x, y)$ ($\theta \ge 0$)
and $\pi$ is an invariant probability measure of $P$, then
$W_1(P^n(x, \cdot), \pi) \le \mathrm{diam}(X)\,\theta^n$ for all $n \in \mathbb{N}$ and $x \in X$.
-/
theorem wassersteinEDist_pow_le_diam_mul_pow {X : Type*}
    [MetricSpace X] [PolishSpace X] [BoundedSpace X] [MeasurableSpace X] [BorelSpace X]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {θ : ℝ} (hθ : 0 ≤ θ)
    (hdob : ∀ x y : X, TauCeti.wassersteinEDist 1 (P x) (P y) ≤ ENNReal.ofReal θ * edist x y)
    (n : ℕ) (x : X) :
    TauCeti.wassersteinEDist 1 ((P ^ n) x) π ≤
      ENNReal.ofReal (Metric.diam (Set.univ : Set X) * θ ^ n) := by
  have : Nonempty X := ⟨x⟩
  set θ_nn : ℝ≥0 := Real.toNNReal θ
  have hθ_coe : (θ_nn : ℝ≥0∞) = ENNReal.ofReal θ := rfl
  have hdob' (u v : X) : TauCeti.wassersteinEDist 1 (P u) (P v) ≤ θ_nn * edist u v := by
    simpa only [hθ_coe] using hdob u v
  have hstep (μ : Measure X) [IsProbabilityMeasure μ] :
      TauCeti.wassersteinEDist 1 (P ∘ₘ μ) π ≤
        ENNReal.ofReal θ * TauCeti.wassersteinEDist 1 μ π := by
    have hcomp := TauCeti.wassersteinEDist_comp_le_mul (κ := P) (μ := μ) (ν := π) le_rfl
      ENNReal.one_ne_top (TauCeti.hasFiniteMoment_of_boundedSpace (P ∘ₘ μ))
      (TauCeti.hasFiniteMoment_of_boundedSpace (P ∘ₘ π)) hdob'
    rwa [hπ.def, hθ_coe] at hcomp
  have hiter : TauCeti.wassersteinEDist 1 ((P ^ n) x) π ≤
      ENNReal.ofReal (θ ^ n) * TauCeti.wassersteinEDist 1 (Measure.dirac x) π := by
    induction n with
    | zero =>
      simp [Kernel.one_def, Kernel.id_apply]
    | succ k ih =>
      have hsucc : (P ^ (k + 1)) x = P ∘ₘ ((P ^ k) x) := by
        rw [Nat.add_comm k 1, pow_add, pow_one]
        rfl
      calc TauCeti.wassersteinEDist 1 ((P ^ (k + 1)) x) π
          = TauCeti.wassersteinEDist 1 (P ∘ₘ ((P ^ k) x)) π := by rw [hsucc]
        _ ≤ ENNReal.ofReal θ * TauCeti.wassersteinEDist 1 ((P ^ k) x) π := hstep ((P ^ k) x)
        _ ≤ ENNReal.ofReal θ *
              (ENNReal.ofReal (θ ^ k) * TauCeti.wassersteinEDist 1 (Measure.dirac x) π) :=
            mul_le_mul_right ih _
        _ = ENNReal.ofReal (θ ^ (k + 1)) * TauCeti.wassersteinEDist 1 (Measure.dirac x) π := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hθ, pow_succ']
  have hdirac : TauCeti.wassersteinEDist 1 (Measure.dirac x) π ≤
      ENNReal.ofReal (Metric.diam (Set.univ : Set X)) := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm (hf := measurable_edist_right.aestronglyMeasurable)]
    calc ∫⁻ y, ‖edist x y‖ₑ ∂π
        ≤ ∫⁻ _, ENNReal.ofReal (Metric.diam (Set.univ : Set X)) ∂π := by
          refine lintegral_mono fun y ↦ ?_
          rw [eNorm_eq_self, edist_dist]
          exact ENNReal.ofReal_le_ofReal
            (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ x) (mem_univ y))
      _ = ENNReal.ofReal (Metric.diam (Set.univ : Set X)) := by simp
  calc TauCeti.wassersteinEDist 1 ((P ^ n) x) π
      ≤ ENNReal.ofReal (θ ^ n) * TauCeti.wassersteinEDist 1 (Measure.dirac x) π := hiter
    _ ≤ ENNReal.ofReal (θ ^ n) * ENNReal.ofReal (Metric.diam (Set.univ : Set X)) :=
        mul_le_mul_right hdirac _
    _ = ENNReal.ofReal (Metric.diam (Set.univ : Set X) * θ ^ n) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hθ n), mul_comm]

/-- **Dobrushin $W_1$-contraction implies uniform MMD relaxation**: on a bounded Polish Borel space,
if $P$ satisfies Dobrushin's condition $W_1(P(x, \cdot), P(y, \cdot)) \le \theta\,d(x, y)$ with
$\theta \in [0, 1)$ and admits an invariant probability measure $\pi$, then every
$L_\phi$-Lipschitz feature map $\phi : X \to \mathcal{H}$ satisfies
`IsUniformMMDRelaxed P π ϕ (L_ϕ * Metric.diam (Set.univ : Set X)) θ`. -/
theorem isUniformMMDRelaxed_of_dobrushin {X H : Type*}
    [MetricSpace X] [PolishSpace X] [BoundedSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Kernel X X} [IsMarkovKernel P] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : P.Invariant π) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hdob : ∀ x y : X, TauCeti.wassersteinEDist 1 (P x) (P y) ≤ ENNReal.ofReal θ * edist x y)
    {L_ϕ : ℝ≥0} {ϕ : X → H} (hϕ : LipschitzWith L_ϕ ϕ) :
    IsUniformMMDRelaxed P π ϕ ((L_ϕ : ℝ) * Metric.diam (Set.univ : Set X)) θ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure π
  have hϕ_meas : StronglyMeasurable ϕ := hϕ.continuous.stronglyMeasurable
  have hϕ_bdd (x : X) : ‖ϕ x‖ ≤ ‖ϕ x₀‖ + (L_ϕ : ℝ) * Metric.diam (Set.univ : Set X) := by
    calc ‖ϕ x‖ = ‖(ϕ x - ϕ x₀) + ϕ x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖ϕ x - ϕ x₀‖ + ‖ϕ x₀‖ := norm_add_le _ _
      _ = dist (ϕ x) (ϕ x₀) + ‖ϕ x₀‖ := by rw [dist_eq_norm]
      _ ≤ (L_ϕ : ℝ) * dist x x₀ + ‖ϕ x₀‖ := add_le_add (hϕ.dist_le_mul x x₀) le_rfl
      _ ≤ (L_ϕ : ℝ) * Metric.diam (Set.univ : Set X) + ‖ϕ x₀‖ :=
          add_le_add (mul_le_mul_of_nonneg_left
            (Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ x) (mem_univ x₀))
            L_ϕ.coe_nonneg) le_rfl
      _ = ‖ϕ x₀‖ + (L_ϕ : ℝ) * Metric.diam (Set.univ : Set X) := add_comm _ _
  have hC : 0 ≤ (L_ϕ : ℝ) * Metric.diam (Set.univ : Set X) :=
    mul_nonneg L_ϕ.coe_nonneg Metric.diam_nonneg
  refine IsUniformMMDRelaxed.of_norm_le hϕ_meas hϕ_bdd hC hθ₀ hθ₁ fun n x ↦ ?_
  have hw := wassersteinEDist_pow_le_diam_mul_pow hπ hθ₀ hdob n x
  have hw_real : (TauCeti.wassersteinEDist 1 ((P ^ n) x) π).toReal ≤
      Metric.diam (Set.univ : Set X) * θ ^ n :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg Metric.diam_nonneg (pow_nonneg hθ₀ n)) hw
  calc mmd ϕ ((P ^ n) x) π
      ≤ (L_ϕ : ℝ) * (TauCeti.wassersteinEDist 1 ((P ^ n) x) π).toReal :=
        mmd_le_mul_wassersteinEDist_toReal hϕ ((P ^ n) x) π
    _ ≤ (L_ϕ : ℝ) * (Metric.diam (Set.univ : Set X) * θ ^ n) :=
        mul_le_mul_of_nonneg_left hw_real L_ϕ.coe_nonneg
    _ = (L_ϕ : ℝ) * Metric.diam (Set.univ : Set X) * θ ^ n := by ring

/-! #### Synchronous coupling for iterated random functions (Remark 3.7) -/

/-- Markov transition kernel $x \mapsto (\mu_\xi)_*(F(x, \cdot))$ of an iterated random function
system $X_{n+1} = F(X_n, \xi_{n+1})$ driven by innovation law $\mu_\xi$. -/
noncomputable def iteratedRandomKernel {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    (F : X → Ξ → X) (μ_ξ : Measure Ξ) : Kernel X X :=
  Kernel.map (Kernel.id ×ₖ Kernel.const X μ_ξ) (Function.uncurry F)

/-- Definitional unfolding of `iteratedRandomKernel`. -/
theorem iteratedRandomKernel_def {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    (F : X → Ξ → X) (μ_ξ : Measure Ξ) :
    iteratedRandomKernel F μ_ξ =
      Kernel.map (Kernel.id ×ₖ Kernel.const X μ_ξ) (Function.uncurry F) :=
  rfl

/-- Pointwise evaluation of `iteratedRandomKernel` at $x$ equals the pushforward
$\mu_\xi.\mathrm{map}(F\,x)$. -/
@[simp, grind =]
theorem iteratedRandomKernel_apply {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {F : X → Ξ → X} (hF : Measurable (Function.uncurry F)) (μ_ξ : Measure Ξ)
    [SFinite μ_ξ] (x : X) :
    iteratedRandomKernel F μ_ξ x = μ_ξ.map (F x) := by
  rw [iteratedRandomKernel_def, Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left]
  rfl

/-- `iteratedRandomKernel` is a Markov kernel whenever $F$ is jointly measurable and the innovation
law $\mu_\xi$ is a probability measure. -/
theorem isMarkovKernel_iteratedRandomKernel {X Ξ : Type*} [MeasurableSpace X]
    [MeasurableSpace Ξ] {F : X → Ξ → X} (hF : Measurable (Function.uncurry F))
    (μ_ξ : Measure Ξ) [IsProbabilityMeasure μ_ξ] :
    IsMarkovKernel (iteratedRandomKernel F μ_ξ) where
  isProbabilityMeasure x := by
    rw [iteratedRandomKernel_apply hF]
    exact ⟨by rw [Measure.map_apply hF.of_uncurry_left MeasurableSet.univ, preimage_univ,
      measure_univ]⟩

/-- **Synchronous coupling bound for pushforwards under a shared innovation law**: if
$d(f(\xi), g(\xi)) \le c$ for $\mu_\xi$-almost every $\xi$, then
$W_1(\mu_\xi.\mathrm{map}\,f, \mu_\xi.\mathrm{map}\,g) \le c$. -/
theorem wassersteinEDist_map_le_of_ae_dist_le {X Ξ : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Ξ] {μ_ξ : Measure Ξ} [IsProbabilityMeasure μ_ξ]
    {f g : Ξ → X} (hf : Measurable f) (hg : Measurable g) {c : ℝ}
    (hfg : ∀ᵐ ξ ∂μ_ξ, dist (f ξ) (g ξ) ≤ c) :
    TauCeti.wassersteinEDist 1 (μ_ξ.map f) (μ_ξ.map g) ≤ ENNReal.ofReal c := by
  have hpair : Measurable (fun ξ : Ξ ↦ (f ξ, g ξ)) := hf.prodMk hg
  have hcoup : TauCeti.IsCoupling (μ_ξ.map (fun ξ ↦ (f ξ, g ξ))) (μ_ξ.map f) (μ_ξ.map g) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hpair]; rfl,
     by rw [Measure.snd, Measure.map_map measurable_snd hpair]; rfl⟩
  refine (TauCeti.wassersteinEDist_le hcoup 1).trans ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable hpair.aemeasurable,
    eLpNorm_one_eq_lintegral_eNorm (hf := (measurable_edist.comp hpair).aestronglyMeasurable)]
  calc ∫⁻ ξ, ‖edist (f ξ) (g ξ)‖ₑ ∂μ_ξ
      ≤ ∫⁻ _, ENNReal.ofReal c ∂μ_ξ := by
        refine lintegral_mono_ae (hfg.mono fun ξ hξ ↦ ?_)
        rw [eNorm_eq_self, edist_dist]
        exact ENNReal.ofReal_le_ofReal hξ
    _ = ENNReal.ofReal c := by simp

/-- **Synchronous coupling implies Dobrushin $W_1$-contraction for iterated random functions**: if
$d(F(x, \xi), F(y, \xi)) \le \theta\,d(x, y)$ $\mu_\xi$-almost surely ($\theta \ge 0$), then
`iteratedRandomKernel F μ_ξ` satisfies
$W_1(P(x, \cdot), P(y, \cdot)) \le \theta\,d(x, y)$. -/
theorem wassersteinEDist_iteratedRandomKernel_le {X Ξ : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Ξ] {F : X → Ξ → X} (hF : Measurable (Function.uncurry F))
    (μ_ξ : Measure Ξ) [IsProbabilityMeasure μ_ξ] {θ : ℝ} (hθ : 0 ≤ θ)
    (hcoup : ∀ x y : X, ∀ᵐ ξ ∂μ_ξ, dist (F x ξ) (F y ξ) ≤ θ * dist x y) (x y : X) :
    TauCeti.wassersteinEDist 1 (iteratedRandomKernel F μ_ξ x)
      (iteratedRandomKernel F μ_ξ y) ≤ ENNReal.ofReal θ * edist x y := by
  rw [iteratedRandomKernel_apply hF, iteratedRandomKernel_apply hF, edist_dist,
    ← ENNReal.ofReal_mul hθ]
  exact wassersteinEDist_map_le_of_ae_dist_le hF.of_uncurry_left hF.of_uncurry_left (hcoup x y)

end WassersteinControl

/-! ### 4. Stochastic dynamical system and Cantor distribution on $[0, 1]$ (Example 3.8) -/

section CantorAutoregressiveExample

/-- Diameter of the unit interval $[0, 1]$ equals $1$. -/
@[simp, grind =]
theorem diam_univ_unitInterval : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith [x.2.2, y.2.1], by linarith [y.2.2, x.2.1]⟩
  · let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let z₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    have h := Metric.dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ z₀) (mem_univ z₁)
    have hd : dist z₀ z₁ = 1 := by simp [z₀, z₁, Subtype.dist_eq, Real.dist_eq]
    linarith

/-- One-step affine Cantor contractions on $[0, 1]$:
$x \mapsto \frac{1}{3} x$ for $b = \mathrm{false}$ and $x \mapsto \frac{1}{3} x + \frac{2}{3}$
for $b = \mathrm{true}$. -/
noncomputable def cantorStepMap (b : Bool) (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 / 3 : ℝ) * x.1 + (if b then (2 / 3 : ℝ) else 0),
    by cases b <;> simp <;> linarith [x.2.1],
    by cases b <;> simp <;> linarith [x.2.2]⟩

/-- Definitional unfolding of `cantorStepMap`. -/
theorem cantorStepMap_def (b : Bool) (x : Set.Icc (0 : ℝ) 1) :
    cantorStepMap b x = ⟨(1 / 3 : ℝ) * x.1 + (if b then (2 / 3 : ℝ) else 0),
      by cases b <;> simp <;> linarith [x.2.1],
      by cases b <;> simp <;> linarith [x.2.2]⟩ :=
  rfl

@[simp, grind =]
theorem coe_cantorStepMap (b : Bool) (x : Set.Icc (0 : ℝ) 1) :
    (cantorStepMap b x : ℝ) = (1 / 3 : ℝ) * x.1 + (if b then (2 / 3 : ℝ) else 0) :=
  rfl

theorem dist_cantorStepMap (b : Bool) (x y : Set.Icc (0 : ℝ) 1) :
    dist (cantorStepMap b x) (cantorStepMap b y) = (1 / 3 : ℝ) * dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, coe_cantorStepMap,
    coe_cantorStepMap]
  have hsub : ((1 / 3 : ℝ) * x.1 + (if b then (2 / 3 : ℝ) else 0)) -
      ((1 / 3 : ℝ) * y.1 + (if b then (2 / 3 : ℝ) else 0)) = (1 / 3 : ℝ) * (x.1 - y.1) := by
    ring
  rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 3)]

theorem measurable_cantorStepMap (b : Bool) : Measurable (cantorStepMap b) :=
  ((continuous_const.mul continuous_subtype_val).add continuous_const).subtype_mk _ |>.measurable

theorem measurable_uncurry_cantorStepMap :
    Measurable (Function.uncurry fun (x : Set.Icc (0 : ℝ) 1) (b : Bool) ↦ cantorStepMap b x) := by
  have hcont : Continuous
      (Function.uncurry fun (x : Set.Icc (0 : ℝ) 1) (b : Bool) ↦ cantorStepMap b x) := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).add ?_
    exact (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then (2 / 3 : ℝ) else 0)).comp continuous_snd
  exact hcont.measurable

/-- Symmetric $\mathrm{Bernoulli}(1/2)$ probability measure on `Bool`. -/
noncomputable def bernoulliHalfMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- Definitional unfolding of `bernoulliHalfMeasure`. -/
theorem bernoulliHalfMeasure_def :
    bernoulliHalfMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true :=
  rfl

/-- `bernoulliHalfMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernoulliHalfMeasure :
    IsProbabilityMeasure bernoulliHalfMeasure where
  measure_univ := by
    rw [bernoulliHalfMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one, ← two_mul, ENNReal.mul_div_cancel (by simp) (by simp)]

/-- Markov transition kernel of the Cantor autoregressive process
$X_{n+1} = \frac{1}{3} X_n + \xi_{n+1}$ on $[0, 1]$, where $\xi_{n+1} \in \{0, 2/3\}$ with
probability $1/2$ each. -/
noncomputable def cantorKernel : Kernel (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
  iteratedRandomKernel (fun x b ↦ cantorStepMap b x) bernoulliHalfMeasure

/-- Definitional unfolding of `cantorKernel`. -/
theorem cantorKernel_def :
    cantorKernel = iteratedRandomKernel (fun x b ↦ cantorStepMap b x) bernoulliHalfMeasure :=
  rfl

/-- `cantorKernel` is a Markov kernel on `[0, 1]`. -/
instance instIsMarkovKernelCantorKernel : IsMarkovKernel cantorKernel := by
  rw [cantorKernel_def]
  exact isMarkovKernel_iteratedRandomKernel measurable_uncurry_cantorStepMap bernoulliHalfMeasure

/-- Explicit two-branch decomposition of `cantorKernel`:
$P(x, \cdot) = \frac{1}{2}\delta_{x/3} + \frac{1}{2}\delta_{x/3 + 2/3}$. -/
theorem cantorKernel_apply_eq_add_dirac (x : Set.Icc (0 : ℝ) 1) :
    cantorKernel x = (1 / 2 : ℝ≥0∞) • Measure.dirac (cantorStepMap false x) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (cantorStepMap true x) := by
  have hm : Measurable (fun b : Bool ↦ cantorStepMap b x) :=
    measurable_uncurry_cantorStepMap.of_uncurry_left
  ext A hA
  rw [cantorKernel_def, iteratedRandomKernel_apply measurable_uncurry_cantorStepMap,
    bernoulliHalfMeasure_def, Measure.map_apply hm hA]
  simp only [add_apply, smul_apply, Measure.dirac_apply' false (hA.preimage hm),
    Measure.dirac_apply' true (hA.preimage hm), Measure.dirac_apply' _ hA]
  rfl

/-- Canonical Cantor probability distribution on $[0, 1]$, defined as the pullback of the
Cantor--Lebesgue Stieltjes measure `TauCeti.cantorStieltjesFunction.measure` to $[0, 1]$. -/
noncomputable def cantorUnitMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  TauCeti.cantorStieltjesFunction.measure.comap Subtype.val

/-- Definitional unfolding of `cantorUnitMeasure`. -/
theorem cantorUnitMeasure_def :
    cantorUnitMeasure = TauCeti.cantorStieltjesFunction.measure.comap Subtype.val :=
  rfl

/-- Evaluation of `cantorUnitMeasure` on any subset $A \subseteq [0, 1]$. -/
theorem cantorUnitMeasure_apply (A : Set (Set.Icc (0 : ℝ) 1)) :
    cantorUnitMeasure A = TauCeti.cantorStieltjesFunction.measure (Subtype.val '' A) := by
  rw [cantorUnitMeasure_def]
  exact unitInterval.measurableEmbedding_coe.comap_apply _ _

/-- `cantorUnitMeasure` is a probability measure on `[0, 1]`. -/
instance instIsProbabilityMeasureCantorUnitMeasure : IsProbabilityMeasure cantorUnitMeasure where
  measure_univ := by
    rw [cantorUnitMeasure_apply, Subtype.coe_image_univ]
    refine le_antisymm prob_le_one ?_
    rw [← cantorMeasure_cantorSet]
    exact measure_mono cantorSet_subset_unitInterval

/-- `cantorUnitMeasure` is atomless (`NullSingletonClass`), inheriting atomlessness from
`TauCeti.cantorStieltjesFunction.measure`. -/
instance instNullSingletonClassCantorUnitMeasure : NullSingletonClass cantorUnitMeasure where
  measure_singleton x := by
    rw [cantorUnitMeasure_apply, image_singleton, measure_singleton]

/-- Pushing `cantorUnitMeasure` forward along `[0, 1] ↪ ℝ` recovers
`TauCeti.cantorStieltjesFunction.measure`. -/
@[simp, grind =]
theorem map_coe_cantorUnitMeasure :
    cantorUnitMeasure.map Subtype.val = TauCeti.cantorStieltjesFunction.measure := by
  rw [cantorUnitMeasure_def, unitInterval.measurableEmbedding_coe.map_comap]
  have hcompl :
      TauCeti.cantorStieltjesFunction.measure
        (range (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))ᶜ = 0 := by
    rw [Subtype.range_coe]
    exact measure_mono_null (compl_subset_compl.mpr cantorSet_subset_unitInterval)
      TauCeti.cantorStieltjesFunction_measure_compl_cantorSet
  ext A hA
  rw [Measure.restrict_apply hA, Subtype.range_coe]
  have h := measure_inter_add_sdiff A (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
    (μ := TauCeti.cantorStieltjesFunction.measure)
  have hdiff : TauCeti.cantorStieltjesFunction.measure (A \ Set.Icc (0 : ℝ) 1) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) hcompl
    rw [Subtype.range_coe]
    exact hy.2
  rw [hdiff, add_zero] at h
  exact h

private def consBool (b : Bool) (s : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => s n

private lemma ternary_consBool (b : Bool) (s : ℕ → Bool) :
    (cantorSetEquivNatToBool.symm (consBool b s) : ℝ) =
      (if b then (2 / 3 : ℝ) else 0) + (1 / 3 : ℝ) * (cantorSetEquivNatToBool.symm s : ℝ) := by
  change Real.ofDigits (fun i ↦ cond (consBool b s i) (2 : Fin 3) 0) =
    (if b then (2 / 3 : ℝ) else 0) +
      (1 / 3 : ℝ) * Real.ofDigits (fun i ↦ cond (s i) (2 : Fin 3) 0)
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, pow_one, Nat.cast_ofNat, consBool]
  cases b <;> simp [div_eq_mul_inv]

private lemma dyadic_consBool (b : Bool) (s : ℕ → Bool) :
    Real.ofDigits (fun i ↦ cond (consBool b s i) (1 : Fin 2) 0) =
      (if b then (1 / 2 : ℝ) else 0) +
        (1 / 2 : ℝ) * Real.ofDigits (fun i ↦ cond (s i) (1 : Fin 2) 0) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, pow_one, Nat.cast_ofNat, consBool]
  cases b <;> simp [div_eq_mul_inv]

private lemma consBool_head_tail (u : ℕ → Bool) : consBool (u 0) (fun i ↦ u (i + 1)) = u := by
  funext k; cases k <;> rfl

/-- Self-similarity functional equation of the Cantor--Lebesgue function on $\mathbb{R}$:
$C(t) = \frac{1}{2} C(3t) + \frac{1}{2} C(3t - 2)$ for all $t \in \mathbb{R}$. -/
private theorem cantorFunction_self_similar (t : ℝ) :
    TauCeti.cantorFunction t =
      (1 / 2 : ℝ) * TauCeti.cantorFunction (3 * t) +
        (1 / 2 : ℝ) * TauCeti.cantorFunction (3 * t - 2) := by
  let dyad (s : ℕ → Bool) : ℝ := Real.ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0
  let tern (s : ℕ → Bool) : ℝ := (cantorSetEquivNatToBool.symm s : ℝ)
  have htern_false (s : ℕ → Bool) : tern (consBool false s) = (1 / 3 : ℝ) * tern s := by
    have hc := ternary_consBool false s
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hc
    exact hc
  have htern_true (s : ℕ → Bool) : tern (consBool true s) = 2 / 3 + (1 / 3 : ℝ) * tern s := by
    have hc := ternary_consBool true s
    simp only [↓reduceIte] at hc
    exact hc
  have hdyad_false (s : ℕ → Bool) : dyad (consBool false s) = (1 / 2 : ℝ) * dyad s := by
    have hc := dyadic_consBool false s
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hc
    exact hc
  have hdyad_true (s : ℕ → Bool) : dyad (consBool true s) = 1 / 2 + (1 / 2 : ℝ) * dyad s := by
    have hc := dyadic_consBool true s
    simp only [↓reduceIte] at hc
    exact hc
  have hbdd (S : Set (ℕ → Bool)) : BddAbove (dyad '' S) :=
    ⟨1, forall_mem_image.mpr fun _ _ ↦ Real.ofDigits_le_one _⟩
  by_cases ht : t < 2 / 3
  · rw [TauCeti.cantorFunction_of_nonpos (by linarith : 3 * t - 2 ≤ 0), mul_zero, add_zero]
    rw [TauCeti.cantorFunction_eq_sSup t, TauCeti.cantorFunction_eq_sSup (3 * t)]
    change sSup (dyad '' {u | tern u ≤ t}) = (1 / 2 : ℝ) * sSup (dyad '' {s | tern s ≤ 3 * t})
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le (forall_mem_image.mpr fun u hu ↦ ?_)
        (mul_nonneg (by positivity) (Real.sSup_nonneg (forall_mem_image.mpr fun _ _ ↦
          Real.ofDigits_nonneg _)))
      have hu0 : u 0 = false := by
        cases h0 : u 0
        · rfl
        · exfalso
          have hu_eq : u = consBool true (fun i ↦ u (i + 1)) := by
            rw [← h0, consBool_head_tail]
          have htern : tern u = 2 / 3 + (1 / 3 : ℝ) * tern (fun i ↦ u (i + 1)) := by
            conv_lhs => rw [hu_eq]
            exact htern_true _
          have hge : (0 : ℝ) ≤ tern (fun i ↦ u (i + 1)) := Real.ofDigits_nonneg _
          linarith [show tern u ≤ t from hu]
      have hu_eq : u = consBool false (fun i ↦ u (i + 1)) := by
        rw [← hu0, consBool_head_tail]
      have htern : tern u = (1 / 3 : ℝ) * tern (fun i ↦ u (i + 1)) := by
        conv_lhs => rw [hu_eq]
        exact htern_false _
      have hdyad : dyad u = (1 / 2 : ℝ) * dyad (fun i ↦ u (i + 1)) := by
        conv_lhs => rw [hu_eq]
        exact hdyad_false _
      have htail : (fun i ↦ u (i + 1)) ∈ {s : ℕ → Bool | tern s ≤ 3 * t} := by
        rw [mem_ofPred_eq]
        have : tern u ≤ t := hu
        linarith
      rw [hdyad]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (hbdd _) (mem_image_of_mem dyad htail)) (by positivity)
    · by_cases hne : ({s : ℕ → Bool | tern s ≤ 3 * t}).Nonempty
      · have himg : (dyad '' {s | tern s ≤ 3 * t}).Nonempty := hne.image dyad
        suffices sSup (dyad '' {s | tern s ≤ 3 * t}) ≤ 2 * sSup (dyad '' {u | tern u ≤ t}) by
          linarith
        refine csSup_le himg (forall_mem_image.mpr fun s hs ↦ ?_)
        have hcons_mem : consBool false s ∈ {u : ℕ → Bool | tern u ≤ t} := by
          rw [mem_ofPred_eq, htern_false]
          have hs' : tern s ≤ 3 * t := hs
          linarith
        have hle := le_csSup (hbdd _) (mem_image_of_mem dyad hcons_mem)
        rw [hdyad_false] at hle
        linarith
      · rw [not_nonempty_iff_eq_empty.mp hne, image_empty, Real.sSup_empty, mul_zero]
        exact Real.sSup_nonneg (forall_mem_image.mpr fun _ _ ↦ Real.ofDigits_nonneg _)
  · push Not at ht
    rw [TauCeti.cantorFunction_of_one_le (by linarith : 1 ≤ 3 * t), mul_one]
    rw [TauCeti.cantorFunction_eq_sSup t, TauCeti.cantorFunction_eq_sSup (3 * t - 2)]
    change sSup (dyad '' {u | tern u ≤ t}) =
      1 / 2 + (1 / 2 : ℝ) * sSup (dyad '' {s | tern s ≤ 3 * t - 2})
    have hzero_mem : (fun _ : ℕ ↦ false) ∈ {s : ℕ → Bool | tern s ≤ 3 * t - 2} := by
      change Real.ofDigits (fun _ ↦ (0 : Fin 3)) ≤ 3 * t - 2
      rw [Real.ofDigits_const_zero]
      linarith
    have hsup_nonneg : 0 ≤ sSup (dyad '' {s | tern s ≤ 3 * t - 2}) :=
      Real.sSup_nonneg (forall_mem_image.mpr fun _ _ ↦ Real.ofDigits_nonneg _)
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le (forall_mem_image.mpr fun u hu ↦ ?_) (by positivity)
      cases h0 : u 0
      · have hu_eq : u = consBool false (fun i ↦ u (i + 1)) := by
          rw [← h0, consBool_head_tail]
        have hdyad : dyad u = (1 / 2 : ℝ) * dyad (fun i ↦ u (i + 1)) := by
          conv_lhs => rw [hu_eq]
          exact hdyad_false _
        have hle1 : dyad (fun i ↦ u (i + 1)) ≤ 1 := Real.ofDigits_le_one _
        linarith [hsup_nonneg]
      · have hu_eq : u = consBool true (fun i ↦ u (i + 1)) := by
          rw [← h0, consBool_head_tail]
        have htern : tern u = 2 / 3 + (1 / 3 : ℝ) * tern (fun i ↦ u (i + 1)) := by
          conv_lhs => rw [hu_eq]
          exact htern_true _
        have hdyad : dyad u = 1 / 2 + (1 / 2 : ℝ) * dyad (fun i ↦ u (i + 1)) := by
          conv_lhs => rw [hu_eq]
          exact hdyad_true _
        have htail : (fun i ↦ u (i + 1)) ∈ {s : ℕ → Bool | tern s ≤ 3 * t - 2} := by
          rw [mem_ofPred_eq]
          have : tern u ≤ t := hu
          linarith
        rw [hdyad]
        linarith [le_csSup (hbdd _) (mem_image_of_mem dyad htail)]
    · have himg : (dyad '' {s | tern s ≤ 3 * t - 2}).Nonempty :=
        ⟨_, mem_image_of_mem dyad hzero_mem⟩
      suffices sSup (dyad '' {s | tern s ≤ 3 * t - 2}) ≤
          2 * sSup (dyad '' {u | tern u ≤ t}) - 1 by linarith
      refine csSup_le himg (forall_mem_image.mpr fun s hs ↦ ?_)
      have hcons_mem : consBool true s ∈ {u : ℕ → Bool | tern u ≤ t} := by
        rw [mem_ofPred_eq, htern_true]
        have hs' : tern s ≤ 3 * t - 2 := hs
        linarith
      have hle := le_csSup (hbdd _) (mem_image_of_mem dyad hcons_mem)
      rw [hdyad_true] at hle
      linarith

/-- **Stationarity of the Cantor distribution**: `cantorUnitMeasure` is invariant under
`cantorKernel`. -/
theorem invariant_cantorUnitMeasure : cantorKernel.Invariant cantorUnitMeasure := by
  rw [Kernel.Invariant]
  apply unitInterval.measurableEmbedding_coe.map_injective
  rw [map_coe_cantorUnitMeasure]
  have hcomp_eq : cantorKernel ∘ₘ cantorUnitMeasure =
      (1 / 2 : ℝ≥0∞) • cantorUnitMeasure.map (cantorStepMap false) +
        (1 / 2 : ℝ≥0∞) • cantorUnitMeasure.map (cantorStepMap true) := by
    ext B hB
    rw [Measure.bind_apply hB cantorKernel.aemeasurable, add_apply, smul_apply, smul_apply,
      Measure.map_apply (measurable_cantorStepMap false) hB,
      Measure.map_apply (measurable_cantorStepMap true) hB, smul_eq_mul, smul_eq_mul]
    have hintegrand (x : Set.Icc (0 : ℝ) 1) :
        cantorKernel x B =
          (1 / 2 : ℝ≥0∞) * (cantorStepMap false ⁻¹' B).indicator (fun _ ↦ 1) x +
            (1 / 2 : ℝ≥0∞) * (cantorStepMap true ⁻¹' B).indicator (fun _ ↦ 1) x := by
      rw [cantorKernel_apply_eq_add_dirac, add_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hB, smul_eq_mul, smul_eq_mul]
      rfl
    simp_rw [hintegrand]
    have hc1 : Measurable (fun _ : Set.Icc (0 : ℝ) 1 ↦ (1 : ℝ≥0∞)) := measurable_const
    have hm0 := hc1.indicator ((measurable_cantorStepMap false) hB)
    have hm1 := hc1.indicator ((measurable_cantorStepMap true) hB)
    rw [lintegral_add_left (hm0.const_mul _), lintegral_const_mul _ hm0, lintegral_const_mul _ hm1]
    change (1 / 2 : ℝ≥0∞) * ∫⁻ x, (cantorStepMap false ⁻¹' B).indicator 1 x ∂cantorUnitMeasure +
        (1 / 2 : ℝ≥0∞) * ∫⁻ x, (cantorStepMap true ⁻¹' B).indicator 1 x ∂cantorUnitMeasure = _
    rw [lintegral_indicator_one ((measurable_cantorStepMap false) hB),
      lintegral_indicator_one ((measurable_cantorStepMap true) hB)]
  have hpush : (cantorKernel ∘ₘ cantorUnitMeasure).map Subtype.val =
      (1 / 2 : ℝ≥0∞) • TauCeti.cantorStieltjesFunction.measure.map (fun x : ℝ ↦ (1 / 3 : ℝ) * x) +
        (1 / 2 : ℝ≥0∞) • TauCeti.cantorStieltjesFunction.measure.map
          (fun x : ℝ ↦ (1 / 3 : ℝ) * x + (2 / 3 : ℝ)) := by
    ext A hA
    have hf0 : Subtype.val ∘ cantorStepMap false =
        (fun x : ℝ ↦ (1 / 3 : ℝ) * x) ∘ (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := by
      funext x; simp
    have hf1 : Subtype.val ∘ cantorStepMap true =
        (fun x : ℝ ↦ (1 / 3 : ℝ) * x + (2 / 3 : ℝ)) ∘ (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) := by
      funext x; simp
    rw [hcomp_eq, Measure.map_apply measurable_subtype_coe hA, add_apply, smul_apply, smul_apply,
      Measure.map_apply (measurable_cantorStepMap false) (hA.preimage measurable_subtype_coe),
      Measure.map_apply (measurable_cantorStepMap true) (hA.preimage measurable_subtype_coe),
      ← preimage_comp, ← preimage_comp, hf0, hf1, preimage_comp, preimage_comp,
      ← Measure.map_apply measurable_subtype_coe (hA.preimage (by fun_prop)),
      ← Measure.map_apply measurable_subtype_coe (hA.preimage (by fun_prop)),
      map_coe_cantorUnitMeasure, add_apply, smul_apply, smul_apply,
      Measure.map_apply (by fun_prop) hA, Measure.map_apply (by fun_prop) hA]
  have hprob_lhs : IsProbabilityMeasure ((cantorKernel ∘ₘ cantorUnitMeasure).map Subtype.val) :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hbot : Tendsto TauCeti.cantorStieltjesFunction atBot (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot (0 : ℝ)).mono fun x hx ↦ by
      rw [TauCeti.coe_cantorStieltjesFunction, TauCeti.cantorFunction_of_nonpos hx])
  have hIic (u : ℝ) :
      TauCeti.cantorStieltjesFunction.measure (Set.Iic u) =
        ENNReal.ofReal (TauCeti.cantorFunction u) := by
    rw [StieltjesFunction.measure_Iic _ hbot u, TauCeti.coe_cantorStieltjesFunction, sub_zero]
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  have hpre0 : (fun x : ℝ ↦ (1 / 3 : ℝ) * x) ⁻¹' Set.Iic t = Set.Iic (3 * t) := by
    ext x; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith
  have hpre1 :
      (fun x : ℝ ↦ (1 / 3 : ℝ) * x + (2 / 3 : ℝ)) ⁻¹' Set.Iic t = Set.Iic (3 * t - 2) := by
    ext x; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith
  rw [hpush, add_apply, smul_apply, smul_apply,
    Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.map_apply (by fun_prop) measurableSet_Iic,
    hpre0, hpre1, hIic (3 * t), hIic (3 * t - 2), hIic t, smul_eq_mul, smul_eq_mul]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [hhalf, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add
      (mul_nonneg (by positivity) (TauCeti.cantorFunction_nonneg _))
      (mul_nonneg (by positivity) (TauCeti.cantorFunction_nonneg _)),
    ← cantorFunction_self_similar t]

/-- **Dobrushin $W_1$-contraction for `cantorKernel` with rate $\Lambda = 1/3$**:
$W_1(P(x, \cdot), P(y, \cdot)) \le \frac{1}{3}\,d(x, y)$ for all $x, y \in [0, 1]$. -/
theorem wassersteinEDist_cantorKernel_le (x y : Set.Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist 1 (cantorKernel x) (cantorKernel y) ≤
      ENNReal.ofReal (1 / 3) * edist x y := by
  rw [cantorKernel_def]
  exact wassersteinEDist_iteratedRandomKernel_le measurable_uncurry_cantorStepMap _ (by positivity)
    (fun u v ↦ .of_forall fun b ↦ (dist_cantorStepMap b u v).le) x y

/-- **Uniqueness of the Cantor distribution**: `cantorUnitMeasure` is the unique invariant
probability measure of `cantorKernel` on $[0, 1]$. -/
theorem eq_cantorUnitMeasure_of_invariant {μ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsProbabilityMeasure μ] (hμ : cantorKernel.Invariant μ) :
    μ = cantorUnitMeasure := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
  set L : ℝ≥0 := ⟨1 / 3, by positivity⟩
  have hL_coe : (L : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    change (L : ℝ≥0∞) = ENNReal.ofReal (L : ℝ)
    exact ENNReal.ofReal_coe_nnreal.symm
  have hdob (x y : Set.Icc (0 : ℝ) 1) :
      TauCeti.wassersteinEDist 1 (cantorKernel x) (cantorKernel y) ≤ L * edist x y := by
    simpa only [hL_coe] using wassersteinEDist_cantorKernel_le x y
  have hcomp := TauCeti.wassersteinEDist_comp_le_mul (κ := cantorKernel) (μ := μ)
    (ν := cantorUnitMeasure) le_rfl ENNReal.one_ne_top
    (TauCeti.hasFiniteMoment_of_boundedSpace _) (TauCeti.hasFiniteMoment_of_boundedSpace _) hdob
  rw [hμ.def, invariant_cantorUnitMeasure.def] at hcomp
  have hw_fin : TauCeti.wassersteinEDist 1 μ cantorUnitMeasure ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (TauCeti.hasFiniteMoment_of_boundedSpace μ)).mp
      (TauCeti.hasFiniteMoment_of_boundedSpace cantorUnitMeasure)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hw_fin) hcomp
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hr
  change (TauCeti.wassersteinEDist 1 μ cantorUnitMeasure).toReal ≤
    (1 / 3 : ℝ) * (TauCeti.wassersteinEDist 1 μ cantorUnitMeasure).toReal at hr
  have hr0 : (TauCeti.wassersteinEDist 1 μ cantorUnitMeasure).toReal = 0 := by
    linarith [ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 μ cantorUnitMeasure)]
  have hw0 : TauCeti.wassersteinEDist 1 μ cantorUnitMeasure = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hr0 |>.resolve_right hw_fin
  exact (TauCeti.wassersteinEDist_eq_zero_iff one_ne_zero ENNReal.one_ne_top μ cantorUnitMeasure).mp
    hw0

/-- **Uniform geometric MMD relaxation for `cantorKernel`**: every $L_\phi$-Lipschitz feature map
$\phi : [0, 1] \to \mathcal{H}$ satisfies
`IsUniformMMDRelaxed cantorKernel cantorUnitMeasure ϕ L_ϕ (1 / 3)`. -/
theorem isUniformMMDRelaxed_cantorKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L_ϕ : ℝ≥0} {ϕ : Set.Icc (0 : ℝ) 1 → H} (hϕ : LipschitzWith L_ϕ ϕ) :
    IsUniformMMDRelaxed cantorKernel cantorUnitMeasure ϕ L_ϕ (1 / 3) := by
  have h := isUniformMMDRelaxed_of_dobrushin invariant_cantorUnitMeasure
    (by positivity : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
    wassersteinEDist_cantorKernel_le hϕ
  rwa [diam_univ_unitInterval, mul_one] at h

private lemma exists_finset_cantorKernel_pow_eq_one (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    ∃ S : Finset (Set.Icc (0 : ℝ) 1),
      ((cantorKernel ^ n) x) (S : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
  induction n generalizing x with
  | zero =>
    refine ⟨{x}, ?_⟩
    simp [Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    classical
    obtain ⟨S₀, hS₀⟩ := ih (cantorStepMap false x)
    obtain ⟨S₁, hS₁⟩ := ih (cantorStepMap true x)
    refine ⟨S₀ ∪ S₁, ?_⟩
    have hpow : (cantorKernel ^ (n + 1)) x =
        (1 / 2 : ℝ≥0∞) • ((cantorKernel ^ n) (cantorStepMap false x)) +
          (1 / 2 : ℝ≥0∞) • ((cantorKernel ^ n) (cantorStepMap true x)) := by
      have hcomp : (cantorKernel ^ (n + 1)) x = (cantorKernel ^ n) ∘ₘ (cantorKernel x) := by
        rw [pow_add, pow_one]
        rfl
      rw [hcomp, cantorKernel_apply_eq_add_dirac, Measure.comp_add, Measure.comp_smul,
        Measure.comp_smul, Measure.dirac_bind (Kernel.measurable _),
        Measure.dirac_bind (Kernel.measurable _)]
    have h0 : ((cantorKernel ^ n) (cantorStepMap false x)) ((S₀ ∪ S₁ : Finset _) : Set _) = 1 :=
      le_antisymm prob_le_one (hS₀ ▸ measure_mono (Finset.coe_subset.mpr Finset.subset_union_left))
    have h1 : ((cantorKernel ^ n) (cantorStepMap true x)) ((S₀ ∪ S₁ : Finset _) : Set _) = 1 :=
      le_antisymm prob_le_one (hS₁ ▸ measure_mono (Finset.coe_subset.mpr Finset.subset_union_right))
    rw [hpow, add_apply, smul_apply, smul_apply, h0, h1,
      smul_eq_mul, mul_one, ← two_mul, ENNReal.mul_div_cancel (by simp) (by simp)]

/-- **Universal failure of total-variation convergence for `cantorKernel`**: for **every**
$x \in [0, 1]$ and **every** $n \in \mathbb{N}$,
$\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} = 1$. -/
theorem probTvDist_cantorKernel_pow (n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    probTvDist ((cantorKernel ^ n) x) cantorUnitMeasure = 1 := by
  refine le_antisymm (probTvDist_le_one _ _) ?_
  obtain ⟨S, hS⟩ := exists_finset_cantorKernel_pow_eq_one n x
  have hSm : MeasurableSet (S : Set (Set.Icc (0 : ℝ) 1)) := S.finite_toSet.measurableSet
  have hcantor_zero : cantorUnitMeasure (S : Set (Set.Icc (0 : ℝ) 1)) = 0 :=
    S.countable_toSet.measure_zero cantorUnitMeasure
  have hle := abs_measureReal_sub_le_probTvDist ((cantorKernel ^ n) x) cantorUnitMeasure hSm
  rw [measureReal_def, hS, ENNReal.toReal_one, measureReal_def, hcantor_zero,
    ENNReal.toReal_zero, sub_zero, abs_one] at hle
  exact hle

end CantorAutoregressiveExample

end Papers.arxiv_2610_13916
