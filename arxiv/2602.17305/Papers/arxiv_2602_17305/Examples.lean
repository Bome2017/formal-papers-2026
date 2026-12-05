module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Hyper-contractivity and
   entropy decay in discrete time", arXiv:2602.17305 (v1), https://arxiv.org/abs/2602.17305.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.Hypercontractivity
public import PaperLib.Probability.LogSobolev.Hypercontractivity
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2602_17305.EntropyContraction

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Kernel.Invariance

/-!
# Benchmark Instantiations of Static Hyper-Contractivity and Entropy Contraction

This module instantiates the general static implication from one-step $(p \to q)$-hyper-
contractivity to one-step Kullback–Leibler entropy contraction
(`Papers.«arxiv-2602.17305».hasEntropyContraction_of_isHypercontractive`) on three concrete Markov
transition kernel families under standard Lean axioms, following Justin Salez,
*"Hyper-contractivity and entropy decay in discrete time"* (`arXiv:2602.17305v1`):

1. **Bonami–Beckner noise kernel on the discrete Boolean hypercube**
   (`Papers.«arxiv-2602.17305».cubeNoiseKernel` with respect to
   `Papers.«arxiv-2602.17305».cubeUniformMeasure` on $\iota \to \mathrm{Bool}$), bridging
   `BooleanFunction.cubeLpNorm_noiseOp_bonami_beckner` and its sharpness threshold
   $|\rho| \le \sqrt{(p - 1) / (q - 1)}$ to `Papers.«arxiv-2602.17305».IsHypercontractive` and
   `Papers.«arxiv-2602.17305».HasEntropyContraction`, including the $(2, 1 + \rho^{-2})$ rate
   $2 \rho^2 / (1 + \rho^2)$ and continuous-time parameterization $2 / (1 + e^{2 t})$.
2. **Nelson's Ornstein–Uhlenbeck / Mehler kernel on finite-dimensional real inner product spaces**
   (`Papers.«arxiv-2602.17305».ornsteinUhlenbeckKernel` with respect to
   `ProbabilityTheory.stdGaussian E`), extending Gaussian hypercontractivity from continuous
   observables to all of $L^p(\mathrm{stdGaussian}\,E)$ and deriving both the single-time static
   rate $2 / (1 + e^{2 t})$ and the sharp Gaussian entropy contraction rate $e^{-2 t}$ via the
   $p \to \infty$ limit along $q(p) = 1 + (p - 1) e^{2 t}$.
3. **Non-reversible hyper-contractive noisy directed cycle on $\mathrm{Fin}\,3$**
   (`Papers.«arxiv-2602.17305».noisyDirectedCycleFinThree` with respect to
   `Papers.«arxiv-2602.17305».uniformFinThreeMeasure`), providing a concrete non-reversible
   measure-preserving Markov kernel satisfying $(2 \to 4)$-hyper-contractivity and
   $(1 / 2)$-entropy contraction simultaneously.

All declarations live inside `namespace Papers.«arxiv-2602.17305»`.

## Main declarations

* **Boolean hypercube Bonami–Beckner noise kernel**:
  `Papers.«arxiv-2602.17305».cubeUniformMeasure`,
  `Papers.«arxiv-2602.17305».cubeUniformMeasure_def`,
  `Papers.«arxiv-2602.17305».cubeUniformMeasure_apply_singleton`,
  `Papers.«arxiv-2602.17305».instIsProbabilityMeasureCubeUniformMeasure`,
  `Papers.«arxiv-2602.17305».integral_cubeUniformMeasure`,
  `Papers.«arxiv-2602.17305».eLpNorm_cubeUniformMeasure`,
  `Papers.«arxiv-2602.17305».cubeNoiseKernel`,
  `Papers.«arxiv-2602.17305».cubeNoiseKernel_def`,
  `Papers.«arxiv-2602.17305».cubeNoiseKernel_apply`,
  `Papers.«arxiv-2602.17305».cubeNoiseKernel_apply_singleton`,
  `Papers.«arxiv-2602.17305».isMarkovKernel_cubeNoiseKernel`,
  `Papers.«arxiv-2602.17305».isReversible_cubeNoiseKernel`,
  `Papers.«arxiv-2602.17305».invariant_cubeNoiseKernel`,
  `Papers.«arxiv-2602.17305».markovStepOp_cubeNoiseKernel`,
  `Papers.«arxiv-2602.17305».isHypercontractive_cubeNoiseKernel`,
  `Papers.«arxiv-2602.17305».not_isHypercontractive_cubeNoiseKernel_of_gt_sqrt`,
  `Papers.«arxiv-2602.17305».isHypercontractive_cubeNoiseKernel_iff_of_nonempty`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_cubeNoiseKernel`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_cubeNoiseKernel_two_mul_sq`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_cubeNoiseKernel_of_abs_lt_one`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_cubeNoiseKernel_exp_neg`.
* **Gaussian Ornstein–Uhlenbeck / Mehler kernel**:
  `Papers.«arxiv-2602.17305».ornsteinUhlenbeckKernel`,
  `Papers.«arxiv-2602.17305».ornsteinUhlenbeckKernel_def`,
  `Papers.«arxiv-2602.17305».ornsteinUhlenbeckKernel_apply`,
  `Papers.«arxiv-2602.17305».instIsMarkovKernelOrnsteinUhlenbeckKernel`,
  `Papers.«arxiv-2602.17305».invariant_ornsteinUhlenbeckKernel`,
  `Papers.«arxiv-2602.17305».markovStepOp_ornsteinUhlenbeckKernel`,
  `Papers.«arxiv-2602.17305».isHypercontractive_ornsteinUhlenbeckKernel`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_ornsteinUhlenbeckKernel`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_ornsteinUhlenbeckKernel_two_div`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_ornsteinUhlenbeckKernel_exp_neg_two_mul`.
* **Non-reversible hyper-contractive chain on $\mathrm{Fin}\,3$**:
  `Papers.«arxiv-2602.17305».uniformFinThreeMeasure`,
  `Papers.«arxiv-2602.17305».uniformFinThreeMeasure_def`,
  `Papers.«arxiv-2602.17305».uniformFinThreeMeasure_apply_singleton`,
  `Papers.«arxiv-2602.17305».instIsProbabilityMeasureUniformFinThreeMeasure`,
  `Papers.«arxiv-2602.17305».integral_uniformFinThreeMeasure`,
  `Papers.«arxiv-2602.17305».noisyDirectedCycleFinThree`,
  `Papers.«arxiv-2602.17305».noisyDirectedCycleFinThree_def`,
  `Papers.«arxiv-2602.17305».noisyDirectedCycleFinThree_apply`,
  `Papers.«arxiv-2602.17305».instIsMarkovKernelNoisyDirectedCycleFinThree`,
  `Papers.«arxiv-2602.17305».invariant_noisyDirectedCycleFinThree`,
  `Papers.«arxiv-2602.17305».not_isReversible_noisyDirectedCycleFinThree`,
  `Papers.«arxiv-2602.17305».markovStepOp_noisyDirectedCycleFinThree`,
  `Papers.«arxiv-2602.17305».isHypercontractive_noisyDirectedCycleFinThree`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_noisyDirectedCycleFinThree`,
  `Papers.«arxiv-2602.17305».exists_nonreversible_isHypercontractive_hasEntropyContraction`.

## Source correspondence

* Classical hyper-contractivity benchmarks on the discrete hypercube and Ornstein–Uhlenbeck
  semigroup (`draft.tex`, Section 1, line 54, `\label{def:hyper-contractivity}`):
  `Papers.«arxiv-2602.17305».cubeNoiseKernel`,
  `Papers.«arxiv-2602.17305».isHypercontractive_cubeNoiseKernel`,
  `Papers.«arxiv-2602.17305».not_isHypercontractive_cubeNoiseKernel_of_gt_sqrt`,
  `Papers.«arxiv-2602.17305».ornsteinUhlenbeckKernel`,
  `Papers.«arxiv-2602.17305».isHypercontractive_ornsteinUhlenbeckKernel`.
* Static single-time entropy contraction from hyper-contractivity (`draft.tex`, Section 2,
  lines 78–83 and 109–121, `\label{th:main}`):
  `Papers.«arxiv-2602.17305».hasEntropyContraction_cubeNoiseKernel`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_cubeNoiseKernel_two_mul_sq`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_cubeNoiseKernel_exp_neg`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_ornsteinUhlenbeckKernel`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_ornsteinUhlenbeckKernel_two_div`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_ornsteinUhlenbeckKernel_exp_neg_two_mul`.
* Applicability without reversibility (`draft.tex`, Abstract and Section 2, line 82):
  `Papers.«arxiv-2602.17305».noisyDirectedCycleFinThree`,
  `Papers.«arxiv-2602.17305».not_isReversible_noisyDirectedCycleFinThree`,
  `Papers.«arxiv-2602.17305».isHypercontractive_noisyDirectedCycleFinThree`,
  `Papers.«arxiv-2602.17305».hasEntropyContraction_noisyDirectedCycleFinThree`,
  `Papers.«arxiv-2602.17305».exists_nonreversible_isHypercontractive_hasEntropyContraction`.
-/

@[expose] public section

namespace Papers.arxiv_2602_17305

open Complex Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators BooleanFunction ENNReal NNReal ProbabilityTheory RealInnerProductSpace
  Topology

/-! ### 1. Bonami–Beckner noise kernel on the discrete Boolean hypercube -/

section CubeKernel

private lemma card_boolCube_eq (ι : Type*) [Fintype ι] :
    Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
  classical
  rw [Subsingleton.elim BooleanFunction.instFintypeBoolCube Pi.instFintype, Fintype.card_fun,
    Fintype.card_bool]

/-- **Uniform probability measure on the Boolean hypercube** $\iota \to \mathrm{Bool}$, assigning
equal mass $2^{-|\iota|}$ to each vertex under the product measurable space. -/
noncomputable def cubeUniformMeasure (ι : Type*) [Fintype ι] : Measure (ι → Bool) :=
  Measure.uniformOfFinset (Finset.univ : Finset (ι → Bool))

/-- Definitional unfolding of `cubeUniformMeasure`. -/
theorem cubeUniformMeasure_def (ι : Type*) [Fintype ι] :
    cubeUniformMeasure ι = Measure.uniformOfFinset (Finset.univ : Finset (ι → Bool)) := rfl

/-- Singleton evaluation of `cubeUniformMeasure`: every vertex of $\iota \to \mathrm{Bool}$ has
mass $((2 : \mathbb{R}_{\ge 0}^\infty)^{|\iota|})^{-1}$. -/
@[simp, grind =]
theorem cubeUniformMeasure_apply_singleton (ι : Type*) [Fintype ι] (x : ι → Bool) :
    cubeUniformMeasure ι {x} = ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
  rw [cubeUniformMeasure_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x),
    Finset.card_univ, card_boolCube_eq ι, Nat.cast_pow, Nat.cast_ofNat]

/-- `cubeUniformMeasure` is a probability measure on $\iota \to \mathrm{Bool}$ for every finite
index type $\iota$. -/
instance instIsProbabilityMeasureCubeUniformMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (cubeUniformMeasure ι) := by
  have : Nonempty (ι → Bool) := ⟨fun _ ↦ false⟩
  rw [cubeUniformMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ

/-- Bochner integration against `cubeUniformMeasure` coincides with the normalized hypercube
expectation `BooleanFunction.cubeExpect`. -/
theorem integral_cubeUniformMeasure (ι : Type*) [Fintype ι] (f : (ι → Bool) → ℝ) :
    ∫ x, f x ∂cubeUniformMeasure ι = BooleanFunction.cubeExpect f := by
  rw [cubeUniformMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, Finset.card_univ, card_boolCube_eq ι,
    Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul, inv_mul_eq_div, BooleanFunction.cubeExpect_def]

/-- Every real observable on the finite discrete hypercube $\iota \to \mathrm{Bool}$ belongs to
$L^r(\mathrm{cubeUniformMeasure}\,\iota)$ for every $r \in \mathbb{R}_{\ge 0}^\infty$. -/
private lemma memLp_cubeUniformMeasure {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) (r : ℝ≥0∞) :
    MemLp f r (cubeUniformMeasure ι) := by
  have hbm : IsBoundedMeasurable f := isBoundedMeasurable_of_discrete f
  rcases (isBoundedMeasurable_iff f).mp hbm with ⟨hfm, M, hM⟩
  refine MemLp.of_bound hfm.aestronglyMeasurable M (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hM x

/-- For every real exponent $p > 0$, the extended $L^p$ seminorm with respect to
`cubeUniformMeasure` equals `ENNReal.ofReal (BooleanFunction.cubeLpNorm p f)`. -/
theorem eLpNorm_cubeUniformMeasure (ι : Type*) [Fintype ι] {p : ℝ} (hp : 0 < p)
    (f : (ι → Bool) → ℝ) :
    eLpNorm f (ENNReal.ofReal p) (cubeUniformMeasure ι) =
      ENNReal.ofReal (BooleanFunction.cubeLpNorm p f) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hf : MemLp f (ENNReal.ofReal p) (cubeUniformMeasure ι) := memLp_cubeUniformMeasure f _
  rw [← ofReal_lpNorm hf,
    lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← one_div, integral_cubeUniformMeasure,
    BooleanFunction.cubeLpNorm_def]
  simp only [Real.norm_eq_abs]

/-- **Bonami–Beckner noise transition kernel** on the discrete Boolean hypercube
$\iota \to \mathrm{Bool}$ at correlation parameter $\rho \in \mathbb{R}$, sending each state $x$ to
$\sum_y \mathrm{ofReal}(K_\rho(x, y))\,\delta_y$. -/
noncomputable def cubeNoiseKernel (ι : Type*) [Fintype ι] (ρ : ℝ) :
    Kernel (ι → Bool) (ι → Bool) where
  toFun x :=
    ∑ y : ι → Bool, ENNReal.ofReal (BooleanFunction.noiseKernel ρ x y) • Measure.dirac y
  measurable' := Measurable.of_discrete

/-- Function-coercion unfolding of `cubeNoiseKernel`. -/
theorem cubeNoiseKernel_def (ι : Type*) [Fintype ι] (ρ : ℝ) :
    ⇑(cubeNoiseKernel ι ρ) = fun x ↦
      ∑ y : ι → Bool, ENNReal.ofReal (BooleanFunction.noiseKernel ρ x y) • Measure.dirac y := rfl

/-- Pointwise row evaluation of `cubeNoiseKernel`. -/
@[simp, grind =]
theorem cubeNoiseKernel_apply (ι : Type*) [Fintype ι] (ρ : ℝ) (x : ι → Bool) :
    cubeNoiseKernel ι ρ x =
      ∑ y : ι → Bool, ENNReal.ofReal (BooleanFunction.noiseKernel ρ x y) • Measure.dirac y := rfl

/-- Singleton transition mass of `cubeNoiseKernel`:
$T_\rho(x, \{y\}) = \mathrm{ofReal}(K_\rho(x, y))$. -/
theorem cubeNoiseKernel_apply_singleton (ι : Type*) [Fintype ι] (ρ : ℝ) (x y : ι → Bool) :
    cubeNoiseKernel ι ρ x {y} = ENNReal.ofReal (BooleanFunction.noiseKernel ρ x y) := by
  rw [cubeNoiseKernel_apply, _root_.sum_apply, Finset.sum_eq_single y]
  · simp
  · intro z _ hzy; simp [Ne.symm hzy]
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- When $|\rho| \le 1$, `cubeNoiseKernel ι ρ` is a Markov transition kernel. -/
theorem isMarkovKernel_cubeNoiseKernel {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    IsMarkovKernel (cubeNoiseKernel ι ρ) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [cubeNoiseKernel_apply, _root_.sum_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ BooleanFunction.noiseKernel_nonneg hρ x y,
    BooleanFunction.sum_noiseKernel_right ρ x, ENNReal.ofReal_one]

/-- `cubeNoiseKernel ι ρ` satisfies detailed balance with respect to `cubeUniformMeasure ι`. -/
theorem isReversible_cubeNoiseKernel (ι : Type*) [Fintype ι] (ρ : ℝ) :
    (cubeNoiseKernel ι ρ).IsReversible (cubeUniformMeasure ι) := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  rw [cubeUniformMeasure_apply_singleton, cubeUniformMeasure_apply_singleton,
    cubeNoiseKernel_apply_singleton, cubeNoiseKernel_apply_singleton,
    BooleanFunction.noiseKernel_symm ρ x y]

/-- When $|\rho| \le 1$, `cubeUniformMeasure ι` is invariant under `cubeNoiseKernel ι ρ`. -/
theorem invariant_cubeNoiseKernel {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (cubeNoiseKernel ι ρ).Invariant (cubeUniformMeasure ι) := by
  have : IsMarkovKernel (cubeNoiseKernel ι ρ) := isMarkovKernel_cubeNoiseKernel hρ
  exact (isReversible_cubeNoiseKernel ι ρ).invariant

/-- When $|\rho| \le 1$, the single-step transition expectation operator
`markovStepOp (cubeNoiseKernel ι ρ)` coincides identically with `BooleanFunction.noiseOp ρ`. -/
theorem markovStepOp_cubeNoiseKernel {ι : Type*} [Fintype ι] {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (f : (ι → Bool) → ℝ) :
    markovStepOp (cubeNoiseKernel ι ρ) f = BooleanFunction.noiseOp ρ f := by
  ext x
  rw [markovStepOp_apply, cubeNoiseKernel_apply, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    rw [BooleanFunction.noiseOp_eq_sum_noiseKernel]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.toReal_ofReal (BooleanFunction.noiseKernel_nonneg hρ x y)]
  · intro y _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma abs_le_one_of_le_sqrt_div {p q ρ : ℝ} (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (hρ : |ρ| ≤ Real.sqrt ((p - 1) / (q - 1))) : |ρ| ≤ 1 := by
  have hdiv : (p - 1) / (q - 1) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  exact hρ.trans ((Real.sqrt_le_sqrt hdiv).trans_eq Real.sqrt_one)

/-- **Bonami–Beckner hyper-contractivity in transition-kernel form.** For any finite index type
$\iota$, exponents $1 < p \le 2 \le q$, and correlation $|\rho| \le \sqrt{(p - 1) / (q - 1)}$,
`cubeNoiseKernel ι ρ` is $(p \to q)$-hyper-contractive with respect to `cubeUniformMeasure ι`. -/
theorem isHypercontractive_cubeNoiseKernel {ι : Type*} [Fintype ι] {p q ρ : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q) (hρ : |ρ| ≤ Real.sqrt ((p - 1) / (q - 1))) :
    IsHypercontractive (cubeNoiseKernel ι ρ) (cubeUniformMeasure ι) p q := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := by linarith
  have hρ1 : |ρ| ≤ 1 := abs_le_one_of_le_sqrt_div hp2 hq hρ
  rw [isHypercontractive_iff]
  intro f _
  rw [markovStepOp_cubeNoiseKernel hρ1 f, eLpNorm_cubeUniformMeasure ι hq0,
    eLpNorm_cubeUniformMeasure ι hp0]
  exact ENNReal.ofReal_le_ofReal
    (BooleanFunction.cubeLpNorm_noiseOp_bonami_beckner hp1 hp2 hq hρ f)

/-- **Sharpness of Bonami–Beckner hyper-contractivity for `cubeNoiseKernel`.** On any nonempty
finite index type $\iota$, if $1 < p \le 2 \le q$ and $\sqrt{(p - 1) / (q - 1)} < |\rho| \le 1$,
then `cubeNoiseKernel ι ρ` is not $(p \to q)$-hyper-contractive with respect to
`cubeUniformMeasure ι`. -/
theorem not_isHypercontractive_cubeNoiseKernel_of_gt_sqrt {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q)
    (hρ_gt : Real.sqrt ((p - 1) / (q - 1)) < |ρ|) (hρ1 : |ρ| ≤ 1) :
    ¬ IsHypercontractive (cubeNoiseKernel ι ρ) (cubeUniformMeasure ι) p q := by
  intro h_hc
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := by linarith
  obtain ⟨f, hf_lt⟩ :=
    BooleanFunction.exists_cubeLpNorm_lt_noiseOp_of_gt_sqrt (ι := ι) hp1 hp2 hq hρ_gt
  have hle := (isHypercontractive_iff (cubeNoiseKernel ι ρ) (cubeUniformMeasure ι) p q).mp h_hc
    f (memLp_cubeUniformMeasure f _)
  rw [markovStepOp_cubeNoiseKernel hρ1 f, eLpNorm_cubeUniformMeasure ι hq0,
    eLpNorm_cubeUniformMeasure ι hp0] at hle
  have hreal : BooleanFunction.cubeLpNorm q (BooleanFunction.noiseOp ρ f) ≤
      BooleanFunction.cubeLpNorm p f :=
    (ENNReal.ofReal_le_ofReal_iff (BooleanFunction.cubeLpNorm_nonneg p f)).mp hle
  exact hreal.not_gt hf_lt

/-- **Exact hyper-contractivity threshold for `cubeNoiseKernel` on a nonempty hypercube.** When
$\iota$ is nonempty, $1 < p \le 2 \le q$, and $|\rho| \le 1$, `cubeNoiseKernel ι ρ` is $(p \to q)$-
hyper-contractive with respect to `cubeUniformMeasure ι` if and only if
$|\rho| \le \sqrt{(p - 1) / (q - 1)}$. -/
theorem isHypercontractive_cubeNoiseKernel_iff_of_nonempty {ι : Type*} [Fintype ι] [Nonempty ι]
    {p q ρ : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q) (hρ1 : |ρ| ≤ 1) :
    IsHypercontractive (cubeNoiseKernel ι ρ) (cubeUniformMeasure ι) p q ↔
      |ρ| ≤ Real.sqrt ((p - 1) / (q - 1)) := by
  refine ⟨fun h ↦ ?_, isHypercontractive_cubeNoiseKernel hp1 hp2 hq⟩
  by_contra hnot
  exact not_isHypercontractive_cubeNoiseKernel_of_gt_sqrt hp1 hp2 hq (lt_of_not_ge hnot) hρ1 h

/-- **One-step relative-entropy contraction of `cubeNoiseKernel` across the Bonami–Beckner
regime.** For $1 < p \le 2 \le q$ and $|\rho| \le \sqrt{(p - 1) / (q - 1)}$, `cubeNoiseKernel ι ρ`
contracts Kullback–Leibler divergence to `cubeUniformMeasure ι` with rate $p / q$. -/
theorem hasEntropyContraction_cubeNoiseKernel {ι : Type*} [Fintype ι] {p q ρ : ℝ}
    (hp1 : 1 < p) (hp2 : p ≤ 2) (hq : 2 ≤ q) (hρ : |ρ| ≤ Real.sqrt ((p - 1) / (q - 1))) :
    HasEntropyContraction (cubeNoiseKernel ι ρ) (cubeUniformMeasure ι) (p / q) := by
  have hρ1 : |ρ| ≤ 1 := abs_le_one_of_le_sqrt_div hp2 hq hρ
  have : IsMarkovKernel (cubeNoiseKernel ι ρ) := isMarkovKernel_cubeNoiseKernel hρ1
  exact hasEntropyContraction_of_isHypercontractive (invariant_cubeNoiseKernel hρ1)
    hp1.le (hp2.trans hq) (isHypercontractive_cubeNoiseKernel hp1 hp2 hq hρ)

/-- **Optimal $(2, 1 + \rho^{-2})$ entropy contraction for `cubeNoiseKernel`.** For every
correlation $\rho$ with $0 < |\rho| \le 1$, `cubeNoiseKernel ι ρ` contracts Kullback–Leibler
divergence to `cubeUniformMeasure ι` at rate $2 \rho^2 / (1 + \rho^2)$. -/
theorem hasEntropyContraction_cubeNoiseKernel_two_mul_sq {ι : Type*} [Fintype ι] {ρ : ℝ}
    (hρ0 : 0 < |ρ|) (hρ1 : |ρ| ≤ 1) :
    HasEntropyContraction (cubeNoiseKernel ι ρ) (cubeUniformMeasure ι)
      (2 * ρ ^ 2 / (1 + ρ ^ 2)) := by
  have hρ_ne : ρ ≠ 0 := abs_pos.mp hρ0
  have hsq_pos : 0 < ρ ^ 2 := sq_pos_of_ne_zero hρ_ne
  have hsq_le : ρ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith
  let q : ℝ := 1 + 1 / ρ ^ 2
  have hq : 2 ≤ q := by
    have h1 : 1 ≤ 1 / ρ ^ 2 := (one_le_div hsq_pos).mpr hsq_le
    dsimp only [q]
    linarith
  have hcond : |ρ| ≤ Real.sqrt ((2 - 1) / (q - 1)) := by
    have hdiv : (2 - 1) / (q - 1) = ρ ^ 2 := by
      dsimp only [q]
      have hsub : 1 + 1 / ρ ^ 2 - 1 = (ρ ^ 2)⁻¹ := by ring
      rw [hsub, show (2 : ℝ) - 1 = 1 by norm_num, div_inv_eq_mul, one_mul]
    rw [hdiv, Real.sqrt_sq_eq_abs]
  have hrate : 2 / q = 2 * ρ ^ 2 / (1 + ρ ^ 2) := by
    dsimp only [q]
    have hpos1 : 0 < 1 + 1 / ρ ^ 2 := by positivity
    have hpos2 : 0 < 1 + ρ ^ 2 := by positivity
    rw [div_eq_div_iff hpos1.ne' hpos2.ne']
    field_simp [hsq_pos.ne']
    ring
  rw [← hrate]
  exact hasEntropyContraction_cubeNoiseKernel one_lt_two le_rfl hq hcond

/-- For $0 < |\rho| < 1$, the one-step hypercube entropy contraction rate
$2 \rho^2 / (1 + \rho^2)$ is strictly less than $1$. -/
theorem hasEntropyContraction_cubeNoiseKernel_of_abs_lt_one {ι : Type*} [Fintype ι] {ρ : ℝ}
    (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) :
    2 * ρ ^ 2 / (1 + ρ ^ 2) < 1 ∧
      HasEntropyContraction (cubeNoiseKernel ι ρ) (cubeUniformMeasure ι)
        (2 * ρ ^ 2 / (1 + ρ ^ 2)) := by
  have hsq_lt : ρ ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  refine ⟨(div_lt_one (by positivity)).mpr (by linarith),
    hasEntropyContraction_cubeNoiseKernel_two_mul_sq hρ0 hρ1.le⟩

/-- **Continuous-time static entropy contraction on the Boolean hypercube.** At correlation
$\rho = e^{-t}$ with $t \ge 0$, `cubeNoiseKernel ι (Real.exp (-t))` contracts relative entropy to
`cubeUniformMeasure ι` with constant $2 / (1 + e^{2 t})$. -/
theorem hasEntropyContraction_cubeNoiseKernel_exp_neg {ι : Type*} [Fintype ι] {t : ℝ}
    (ht : 0 ≤ t) :
    HasEntropyContraction (cubeNoiseKernel ι (Real.exp (-t))) (cubeUniformMeasure ι)
      (2 / (1 + Real.exp (2 * t))) := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have habs_pos : 0 < |Real.exp (-t)| := abs_pos.mpr hexp_pos.ne'
  have habs_le : |Real.exp (-t)| ≤ 1 := by
    rw [abs_of_pos hexp_pos]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hrate :
      2 * Real.exp (-t) ^ 2 / (1 + Real.exp (-t) ^ 2) = 2 / (1 + Real.exp (2 * t)) := by
    have hmul : Real.exp (-t) ^ 2 * Real.exp (2 * t) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      have h0 : -t + -t + 2 * t = 0 := by ring
      rw [h0, Real.exp_zero]
    have hden1 : 0 < 1 + Real.exp (-t) ^ 2 := by positivity
    have hden2 : 0 < 1 + Real.exp (2 * t) := by positivity
    rw [div_eq_div_iff hden1.ne' hden2.ne']
    linear_combination 2 * hmul
  rw [← hrate]
  exact hasEntropyContraction_cubeNoiseKernel_two_mul_sq habs_pos habs_le

end CubeKernel

/-! ### 2. Nelson's Ornstein–Uhlenbeck / Mehler kernel on finite-dimensional Gaussian spaces -/

section OrnsteinUhlenbeck

/-- **Ornstein–Uhlenbeck / Mehler transition kernel** on a finite-dimensional real inner product
space $E$, sending $x \in E$ to the law of $e^{-t} x + \sqrt{1 - e^{-2 t}}\,Y$ with
$Y \sim \mathrm{stdGaussian}\,E$. -/
noncomputable def ornsteinUhlenbeckKernel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (t : ℝ) : Kernel E E where
  toFun x := (stdGaussian E).map
    (fun y ↦ Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y)
  measurable' := by
    rw [Measure.measurable_measure]
    intro s hs
    have hmap :
        (fun x : E ↦
          (stdGaussian E).map
            (fun y ↦ Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) s) =
          fun x : E ↦
            stdGaussian E
              (Prod.mk x ⁻¹'
                {p : E × E | Real.exp (-t) • p.1 + Real.sqrt (1 - Real.exp (-2 * t)) • p.2 ∈ s}) :=
      funext fun x ↦ Measure.map_apply (by fun_prop) hs
    rw [hmap]
    exact measurable_measure_prodMk_left (hs.preimage (by fun_prop))

/-- Function-coercion unfolding of `ornsteinUhlenbeckKernel`. -/
theorem ornsteinUhlenbeckKernel_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (t : ℝ) :
    ⇑(ornsteinUhlenbeckKernel E t) = fun x ↦ (stdGaussian E).map
      (fun y ↦ Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) := rfl

/-- Pointwise row evaluation of `ornsteinUhlenbeckKernel`. -/
@[simp, grind =]
theorem ornsteinUhlenbeckKernel_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (t : ℝ) (x : E) :
    ornsteinUhlenbeckKernel E t x = (stdGaussian E).map
      (fun y ↦ Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-2 * t)) • y) := rfl

/-- `ornsteinUhlenbeckKernel E t` is a Markov transition kernel for every $t \in \mathbb{R}$. -/
instance instIsMarkovKernelOrnsteinUhlenbeckKernel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (t : ℝ) : IsMarkovKernel (ornsteinUhlenbeckKernel E t) :=
  ⟨fun x ↦ by rw [ornsteinUhlenbeckKernel_apply]; infer_instance⟩

/-- **Gaussian stationarity of `ornsteinUhlenbeckKernel`.** For every $t \ge 0$, the standard
Gaussian measure `stdGaussian E` is invariant under `ornsteinUhlenbeckKernel E t`. -/
theorem invariant_ornsteinUhlenbeckKernel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t : ℝ} (ht : 0 ≤ t) :
    (ornsteinUhlenbeckKernel E t).Invariant (stdGaussian E) := by
  rw [Kernel.Invariant]
  refine Measure.ext_of_charFun <| funext fun ξ ↦ ?_
  set a : ℝ := Real.exp (-t)
  set b : ℝ := Real.sqrt (1 - Real.exp (-2 * t))
  have hb_nn : 0 ≤ 1 - Real.exp (-2 * t) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [a, b]
    rw [Real.sq_sqrt hb_nn, sq, ← Real.exp_add]
    have h2 : -t + -t = -2 * t := by ring
    rw [h2]
    ring
  have hchar_int : Integrable (fun z : E ↦ cexp (↑⟪z, ξ⟫ * I))
      (((ornsteinUhlenbeckKernel E t) ∘ₖ Kernel.const Unit (stdGaussian E)) ()) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hcomp := Kernel.integral_comp hchar_int
  rw [← Measure.comp_eq_comp_const_apply, Kernel.const_apply] at hcomp
  rw [charFun_apply, hcomp]
  have hslice : ∀ x : E,
      ∫ z, cexp (↑⟪z, ξ⟫ * I) ∂ornsteinUhlenbeckKernel E t x =
        charFun (stdGaussian E) (b • ξ) * cexp (↑⟪x, a • ξ⟫ * I) := by
    intro x
    change charFun (ornsteinUhlenbeckKernel E t x) ξ = _
    have hdecomp : ornsteinUhlenbeckKernel E t x =
        ((stdGaussian E).map (b • ·)).map (a • x + ·) := by
      rw [ornsteinUhlenbeckKernel_apply, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hdecomp, charFun_map_const_add, charFun_map_smul, inner_smul_left, RCLike.conj_to_real,
      ← inner_smul_right]
  simp_rw [hslice]
  rw [integral_const_mul, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian,
    charFun_stdGaussian, ← Complex.exp_add]
  have hreal_eq : -‖b • ξ‖ ^ 2 / 2 + -‖a • ξ‖ ^ 2 / 2 = -‖ξ‖ ^ 2 / 2 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs]
    linear_combination -‖ξ‖ ^ 2 / 2 * hab
  congr 1
  exact_mod_cast hreal_eq

/-- For any measurable observable $f : E \to \mathbb{R}$, `markovStepOp (ornsteinUhlenbeckKernel E
t) f` coincides pointwise with `stdGaussianMehler t f`. -/
theorem markovStepOp_ornsteinUhlenbeckKernel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (t : ℝ) {f : E → ℝ} (hf : Measurable f) (x : E) :
    markovStepOp (ornsteinUhlenbeckKernel E t) f x = stdGaussianMehler t f x := by
  rw [markovStepOp_apply, ornsteinUhlenbeckKernel_apply, stdGaussianMehler_def,
    integral_map (Measurable.aemeasurable (by fun_prop)) hf.aestronglyMeasurable]

/-- Hypercontractivity of `ornsteinUhlenbeckKernel` on bounded continuous observables in
`eLpNorm` form. -/
private lemma eLpNorm_ornsteinUhlenbeckKernel_le_of_boundedContinuous
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) (ht : 0 ≤ t)
    (hcond : Real.exp (-t) ≤ Real.sqrt ((p - 1) / (q - 1)))
    (g : BoundedContinuousFunction E ℝ) :
    eLpNorm (markovStepOp (ornsteinUhlenbeckKernel E t) g) (ENNReal.ofReal q) (stdGaussian E) ≤
      eLpNorm g (ENNReal.ofReal p) (stdGaussian E) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hg_bm : IsBoundedMeasurable g := ⟨g.continuous.measurable, ‖g‖, fun x ↦ by
    simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x⟩
  have hg_lp : MemLp g (ENNReal.ofReal p) (stdGaussian E) :=
    MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖
      (ae_of_all _ fun x ↦ g.norm_coe_le_norm x)
  have hKg_bm : IsBoundedMeasurable (markovStepOp (ornsteinUhlenbeckKernel E t) g) :=
    isBoundedMeasurable_markovStepOp (ornsteinUhlenbeckKernel E t) hg_bm
  have hKg_lp : MemLp (markovStepOp (ornsteinUhlenbeckKernel E t) g)
      (ENNReal.ofReal q) (stdGaussian E) := by
    rcases (isBoundedMeasurable_iff _).mp hKg_bm with ⟨hm, M, hM⟩
    exact MemLp.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
  have hgp_int : Integrable (fun x ↦ |g x| ^ p) (stdGaussian E) := by
    refine Integrable.of_bound
      ((g.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable) (‖g‖ ^ p)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact Real.rpow_le_rpow (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x) hp0.le
  have hstep_eq : markovStepOp (ornsteinUhlenbeckKernel E t) g = stdGaussianMehler t g :=
    funext (markovStepOp_ornsteinUhlenbeckKernel E t g.continuous.measurable)
  have hhc := hypercontractivity_stdGaussian hp hpq ht hcond g.continuous hgp_int
  rw [← hstep_eq] at hhc
  rw [← ofReal_lpNorm hKg_lp, ← ofReal_lpNorm hg_lp,
    lpNorm_eq_integral_norm_rpow_toReal hq_ne ENNReal.ofReal_ne_top hKg_lp.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hp_ne ENNReal.ofReal_ne_top hg_lp.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le, ← one_div, ← one_div]
  simpa only [Real.norm_eq_abs] using ENNReal.ofReal_le_ofReal hhc

/-- **Nelson's Gaussian hyper-contractivity on $L^p(\mathrm{stdGaussian}\,E)$.** For every
finite-dimensional real inner product space $E$, exponents $1 < p \le q$, time $t \ge 0$, and
$e^{-t} \le \sqrt{(p - 1) / (q - 1)}$, `ornsteinUhlenbeckKernel E t` is $(p \to q)$-hyper-
contractive with respect to `stdGaussian E`. -/
theorem isHypercontractive_ornsteinUhlenbeckKernel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) (ht : 0 ≤ t)
    (hcond : Real.exp (-t) ≤ Real.sqrt ((p - 1) / (q - 1))) :
    IsHypercontractive (ornsteinUhlenbeckKernel E t) (stdGaussian E) p q := by
  set K : Kernel E E := ornsteinUhlenbeckKernel E t
  set γ : Measure E := stdGaussian E
  have hT : K.Invariant γ := invariant_ornsteinUhlenbeckKernel E ht
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have hp1_enn : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  rw [isHypercontractive_iff]
  intro f hf
  have hex : ∀ n : ℕ, ∃ g : BoundedContinuousFunction E ℝ,
      eLpNorm (f - (g : E → ℝ)) (ENNReal.ofReal p) γ ≤ (1 / 2 : ℝ≥0∞) ^ n ∧
        MemLp g (ENNReal.ofReal p) γ := fun n ↦
    hf.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofReal_ne_top
      (pow_ne_zero n (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0))
  choose g hg_err hg_mem using hex
  have hf_int : Integrable f γ := memLp_one_iff_integrable.mp (hf.mono_exponent hp1_enn)
  have hg_int : ∀ n : ℕ, Integrable (g n) γ := fun n ↦
    memLp_one_iff_integrable.mp ((hg_mem n).mono_exponent hp1_enn)
  have hKf_meas : AEStronglyMeasurable (markovStepOp K f) γ :=
    aestronglyMeasurable_markovStepOp hT hf.aestronglyMeasurable
  let f₀ : E → ℝ := hKf_meas.mk (markovStepOp K f)
  have hf₀_meas : Measurable f₀ := hKf_meas.stronglyMeasurable_mk.measurable
  have hf₀_ae : markovStepOp K f =ᵐ[γ] f₀ := hKf_meas.ae_eq_mk
  have hgK_meas : ∀ n : ℕ, Measurable (markovStepOp K (g n)) := fun n ↦ by
    have hbm : IsBoundedMeasurable (g n) := ⟨(g n).continuous.measurable, ‖g n‖, fun x ↦ by
      simpa only [Real.norm_eq_abs] using (g n).norm_coe_le_norm x⟩
    exact (isBoundedMeasurable_markovStepOp K hbm).measurable
  have hl1_bound : ∀ n : ℕ,
      ∫⁻ x, ‖f₀ x - markovStepOp K (g n) x‖ₑ ∂γ ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    have hsub_ae : (fun x ↦ f₀ x - markovStepOp K (g n) x) =ᵐ[γ]
        markovStepOp K (f - (g n : E → ℝ)) := by
      filter_upwards [hf₀_ae, ae_integrable_of_integrable hT hf_int,
        ae_integrable_of_integrable hT (hg_int n)] with x hx0 hfx hgx
      rw [← hx0, ← markovStepOp_sub K hfx hgx]
    have hsub_lp : MemLp (f - (g n : E → ℝ)) (ENNReal.ofReal p) γ := hf.sub (hg_mem n)
    have hsub_l1 : MemLp (f - (g n : E → ℝ)) 1 γ := hsub_lp.mono_exponent hp1_enn
    calc
      ∫⁻ x, ‖f₀ x - markovStepOp K (g n) x‖ₑ ∂γ
          = eLpNorm (fun x ↦ f₀ x - markovStepOp K (g n) x) 1 γ :=
            (eLpNorm_one_eq_lintegral_eNorm
              (hf₀_meas.sub (hgK_meas n)).aestronglyMeasurable).symm
      _ = eLpNorm (markovStepOp K (f - (g n : E → ℝ))) 1 γ := eLpNorm_congr_ae hsub_ae
      _ ≤ eLpNorm (f - (g n : E → ℝ)) 1 γ := eLpNorm_markovStepOp_le hT le_rfl hsub_l1
      _ ≤ eLpNorm (f - (g n : E → ℝ)) (ENNReal.ofReal p) γ :=
            eLpNorm_le_eLpNorm_of_exponent_le hp1_enn
      _ ≤ (1 / 2 : ℝ≥0∞) ^ n := hg_err n
  have hdiff_meas : ∀ n : ℕ, Measurable (fun x ↦ ‖f₀ x - markovStepOp K (g n) x‖ₑ) := fun n ↦
    (hf₀_meas.sub (hgK_meas n)).eNorm
  have htsum_lt : (∫⁻ x, (∑' n : ℕ, ‖f₀ x - markovStepOp K (g n) x‖ₑ) ∂γ) < ∞ := by
    rw [lintegral_tsum fun n ↦ (hdiff_meas n).aemeasurable]
    refine lt_of_le_of_lt (tsum_le_tsum hl1_bound) ?_
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 :=
      ENNReal.sub_eq_of_eq_add (by norm_num) (ENNReal.add_halves 1).symm
    rw [hsub]; norm_num
  have hae_fin : ∀ᵐ x ∂γ, (∑' n : ℕ, ‖f₀ x - markovStepOp K (g n) x‖ₑ) < ∞ :=
    ae_lt_top (Measurable.tsum hdiff_meas) htsum_lt.ne
  have hae_tendsto : ∀ᵐ x ∂γ,
      Tendsto (fun n : ℕ ↦ ‖markovStepOp K (g n) x‖ₑ ^ q) atTop (𝓝 (‖f₀ x‖ₑ ^ q)) := by
    filter_upwards [hae_fin] with x hx
    have hzero : Tendsto (fun n : ℕ ↦ ‖f₀ x - markovStepOp K (g n) x‖ₑ) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    have hreal_zero : Tendsto (fun n : ℕ ↦ ‖f₀ x - markovStepOp K (g n) x‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero, toReal_eNorm] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero
    have hval : Tendsto (fun n : ℕ ↦ markovStepOp K (g n) x) atTop (𝓝 (f₀ x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa only [norm_sub_rev] using hreal_zero
    have henorm : Tendsto (fun n : ℕ ↦ ‖markovStepOp K (g n) x‖ₑ) atTop (𝓝 ‖f₀ x‖ₑ) :=
      (Continuous.tendsto continuous_eNorm (f₀ x)).comp hval
    exact (ENNReal.continuous_rpow_const.tendsto ‖f₀ x‖ₑ).comp henorm
  have hgn_q_bound : ∀ n : ℕ,
      ∫⁻ x, ‖markovStepOp K (g n) x‖ₑ ^ q ∂γ ≤
        (eLpNorm f (ENNReal.ofReal p) γ + (1 / 2 : ℝ≥0∞) ^ n) ^ q := by
    intro n
    have h1 := eLpNorm_ornsteinUhlenbeckKernel_le_of_boundedContinuous hp hpq ht hcond (g n)
    have hgn_eq : (g n : E → ℝ) = f - (f - (g n : E → ℝ)) := by
      ext x
      simp only [Pi.sub_apply]
      ring
    have htri : eLpNorm (g n : E → ℝ) (ENNReal.ofReal p) γ ≤
        eLpNorm f (ENNReal.ofReal p) γ + (1 / 2 : ℝ≥0∞) ^ n := by
      calc
        eLpNorm (g n : E → ℝ) (ENNReal.ofReal p) γ
            = eLpNorm (f + -(f - (g n : E → ℝ))) (ENNReal.ofReal p) γ := by
              rw [← sub_eq_add_neg, ← hgn_eq]
        _ ≤ eLpNorm f (ENNReal.ofReal p) γ +
              eLpNorm (-(f - (g n : E → ℝ))) (ENNReal.ofReal p) γ :=
              eLpNorm_add_le hp1_enn
        _ = eLpNorm f (ENNReal.ofReal p) γ + eLpNorm (f - (g n : E → ℝ)) (ENNReal.ofReal p) γ := by
              rw [eLpNorm_neg]
        _ ≤ eLpNorm f (ENNReal.ofReal p) γ + (1 / 2 : ℝ≥0∞) ^ n :=
              add_le_add_right (hg_err n) _
    have hle := h1.trans htri
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.ofReal_ne_top
        (hgK_meas n).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le] at hle
    calc
      ∫⁻ x, ‖markovStepOp K (g n) x‖ₑ ^ q ∂γ
          = ((∫⁻ x, ‖markovStepOp K (g n) x‖ₑ ^ q ∂γ) ^ (1 / q)) ^ q := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ (eLpNorm f (ENNReal.ofReal p) γ + (1 / 2 : ℝ≥0∞) ^ n) ^ q :=
            ENNReal.rpow_le_rpow hle hq0.le
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦ (eLpNorm f (ENNReal.ofReal p) γ + (1 / 2 : ℝ≥0∞) ^ n) ^ q)
        atTop (𝓝 (eLpNorm f (ENNReal.ofReal p) γ ^ q)) := by
    have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hadd :
        Tendsto (fun n : ℕ ↦ eLpNorm f (ENNReal.ofReal p) γ + (1 / 2 : ℝ≥0∞) ^ n)
          atTop (𝓝 (eLpNorm f (ENNReal.ofReal p) γ)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hpow0
    exact (ENNReal.continuous_rpow_const.tendsto _).comp hadd
  have hfatou : ∫⁻ x, ‖f₀ x‖ₑ ^ q ∂γ ≤ eLpNorm f (ENNReal.ofReal p) γ ^ q := by
    calc
      ∫⁻ x, ‖f₀ x‖ₑ ^ q ∂γ
          = ∫⁻ x, liminf (fun n : ℕ ↦ ‖markovStepOp K (g n) x‖ₑ ^ q) atTop ∂γ :=
            lintegral_congr_ae (hae_tendsto.mono fun _ hx ↦ hx.liminf_eq.symm)
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x, ‖markovStepOp K (g n) x‖ₑ ^ q ∂γ) atTop :=
            lintegral_liminf_le fun n ↦ ((hgK_meas n).eNorm.pow_const q)
      _ ≤ liminf (fun n : ℕ ↦ (eLpNorm f (ENNReal.ofReal p) γ + (1 / 2 : ℝ≥0∞) ^ n) ^ q) atTop :=
            liminf_le_liminf (Eventually.of_forall hgn_q_bound)
      _ = eLpNorm f (ENNReal.ofReal p) γ ^ q := hrhs_tendsto.liminf_eq
  rw [eLpNorm_congr_ae hf₀_ae,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.ofReal_ne_top
      hf₀_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  calc
    (∫⁻ x, ‖f₀ x‖ₑ ^ q ∂γ) ^ (1 / q)
        ≤ (eLpNorm f (ENNReal.ofReal p) γ ^ q) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hfatou (one_div_nonneg.mpr hq0.le)
    _ = eLpNorm f (ENNReal.ofReal p) γ := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-- **Gaussian relative-entropy contraction across Nelson's hypercontractive regime.** For
$1 < p \le q$, $t \ge 0$, and $e^{-t} \le \sqrt{(p - 1) / (q - 1)}$, `ornsteinUhlenbeckKernel E t`
contracts Kullback–Leibler divergence to `stdGaussian E` with rate $p / q$. -/
theorem hasEntropyContraction_ornsteinUhlenbeckKernel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p q t : ℝ} (hp : 1 < p) (hpq : p ≤ q) (ht : 0 ≤ t)
    (hcond : Real.exp (-t) ≤ Real.sqrt ((p - 1) / (q - 1))) :
    HasEntropyContraction (ornsteinUhlenbeckKernel E t) (stdGaussian E) (p / q) :=
  hasEntropyContraction_of_isHypercontractive (invariant_ornsteinUhlenbeckKernel E ht)
    hp.le hpq (isHypercontractive_ornsteinUhlenbeckKernel E hp hpq ht hcond)

/-- **$(2, 1 + e^{2 t})$ static Gaussian entropy contraction.** For every $t \ge 0$,
`ornsteinUhlenbeckKernel E t` contracts relative entropy to `stdGaussian E` with constant
$2 / (1 + e^{2 t})$. -/
theorem hasEntropyContraction_ornsteinUhlenbeckKernel_two_div (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t : ℝ} (ht : 0 ≤ t) :
    HasEntropyContraction (ornsteinUhlenbeckKernel E t) (stdGaussian E)
      (2 / (1 + Real.exp (2 * t))) := by
  have h1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hq : 2 ≤ 1 + Real.exp (2 * t) := by linarith
  have hcond : Real.exp (-t) ≤ Real.sqrt ((2 - 1) / ((1 + Real.exp (2 * t)) - 1)) := by
    have hdiv : (2 - 1) / ((1 + Real.exp (2 * t)) - 1) = Real.exp (-t) ^ 2 := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, add_sub_cancel_left, one_div, ← Real.exp_neg, sq,
        ← Real.exp_add]
      congr 1
      ring
    rw [hdiv, Real.sqrt_sq (Real.exp_pos (-t)).le]
  exact hasEntropyContraction_ornsteinUhlenbeckKernel E one_lt_two hq ht hcond

/-- **Sharp Gaussian $e^{-2 t}$ entropy contraction via the $p \to \infty$ static limit.** For
every $t \ge 0$, applying static $(p \to q)$-hyper-contractive entropy contraction along
$p_n = n + 2$ and $q_n = 1 + (n + 1) e^{2 t}$ and letting $n \to \infty$ yields
`HasEntropyContraction` for `ornsteinUhlenbeckKernel E t` at the sharp exponential rate
$e^{-2 t}$. -/
theorem hasEntropyContraction_ornsteinUhlenbeckKernel_exp_neg_two_mul (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {t : ℝ} (ht : 0 ≤ t) :
    HasEntropyContraction (ornsteinUhlenbeckKernel E t) (stdGaussian E) (Real.exp (-2 * t)) := by
  rw [hasEntropyContraction_iff_toReal (ornsteinUhlenbeckKernel E t) (stdGaussian E)
    (Real.exp_pos (-2 * t))]
  intro μ _ hfin
  have h1 := (hasEntropyContraction_iff_toReal (ornsteinUhlenbeckKernel E t) (stdGaussian E)
    zero_lt_one).mp (hasEntropyContraction_one (invariant_ornsteinUhlenbeckKernel E ht)) μ hfin
  refine ⟨h1.1, ?_⟩
  have hexp_ge : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have hexp_pos : 0 < Real.exp (2 * t) := Real.exp_pos (2 * t)
  have hbound : ∀ n : ℕ,
      (InformationTheory.klDiv (μ.bind (ornsteinUhlenbeckKernel E t)) (stdGaussian E)).toReal ≤
        (((n : ℝ) + 2) / (1 + ((n : ℝ) + 1) * Real.exp (2 * t))) *
          (InformationTheory.klDiv μ (stdGaussian E)).toReal := by
    intro n
    let p : ℝ := (n : ℝ) + 2
    let q : ℝ := 1 + ((n : ℝ) + 1) * Real.exp (2 * t)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hp : 1 < p := by dsimp only [p]; linarith
    have hpq : p ≤ q := by
      dsimp only [p, q]
      nlinarith
    have hcond : Real.exp (-t) ≤ Real.sqrt ((p - 1) / (q - 1)) := by
      have hdiv : (p - 1) / (q - 1) = Real.exp (-t) ^ 2 := by
        dsimp only [p, q]
        have hsub_p : (n : ℝ) + 2 - 1 = (n : ℝ) + 1 := by ring
        have hsub_q : 1 + ((n : ℝ) + 1) * Real.exp (2 * t) - 1 =
            ((n : ℝ) + 1) * Real.exp (2 * t) := by ring
        rw [hsub_p, hsub_q, div_mul_eq_div_div, div_self hn1_pos.ne', one_div, ← Real.exp_neg, sq,
          ← Real.exp_add]
        congr 1
        ring
      rw [hdiv, Real.sqrt_sq (Real.exp_pos (-t)).le]
    have hpq_pos : 0 < p / q := div_pos (zero_lt_one.trans hp) ((zero_lt_one.trans hp).trans_le hpq)
    exact ((hasEntropyContraction_iff_toReal (ornsteinUhlenbeckKernel E t) (stdGaussian E)
      hpq_pos).mp (hasEntropyContraction_ornsteinUhlenbeckKernel E hp hpq ht hcond) μ hfin).2
  have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio_tendsto :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / (1 + ((n : ℝ) + 1) * Real.exp (2 * t)))
        atTop (𝓝 (Real.exp (-2 * t))) := by
    have hrew : (fun n : ℕ ↦ ((n : ℝ) + 2) / (1 + ((n : ℝ) + 1) * Real.exp (2 * t))) =
        fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) / (((n : ℝ) + 1)⁻¹ + Real.exp (2 * t)) := by
      ext n
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hn1_pos.ne']
      ring
    rw [hrew]
    have hnum : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv_zero
    have hden : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ + Real.exp (2 * t))
        atTop (𝓝 (0 + Real.exp (2 * t))) :=
      hinv_zero.add tendsto_const_nhds
    have hdiv : Tendsto (fun n : ℕ ↦ (1 + ((n : ℝ) + 1)⁻¹) / (((n : ℝ) + 1)⁻¹ + Real.exp (2 * t)))
        atTop (𝓝 ((1 + 0) / (0 + Real.exp (2 * t)))) :=
      hnum.div hden (by positivity)
    have hlim_eq : (1 + 0) / (0 + Real.exp (2 * t)) = Real.exp (-2 * t) := by
      rw [add_zero, zero_add, one_div, ← Real.exp_neg, show -(2 * t) = -2 * t by ring]
    rwa [hlim_eq] at hdiv
  exact ge_of_tendsto' (hratio_tendsto.mul_const _) hbound

end OrnsteinUhlenbeck

/-! ### 3. Concrete non-reversible hyper-contractive witness on `Fin 3` -/

section NonReversibleFinThree

/-- **Uniform probability measure on $\mathrm{Fin}\,3$**, assigning mass $1 / 3$ to each of the
three states $0, 1, 2$. -/
noncomputable def uniformFinThreeMeasure : Measure (Fin 3) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 3))

/-- Definitional unfolding of `uniformFinThreeMeasure`. -/
theorem uniformFinThreeMeasure_def :
    uniformFinThreeMeasure = Measure.uniformOfFinset (Finset.univ : Finset (Fin 3)) := rfl

/-- Singleton mass of `uniformFinThreeMeasure`: every state in $\mathrm{Fin}\,3$ has probability
$1 / 3$. -/
@[simp, grind =]
theorem uniformFinThreeMeasure_apply_singleton (i : Fin 3) :
    uniformFinThreeMeasure {i} = 1 / 3 := by
  rw [uniformFinThreeMeasure_def,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_div]

/-- `uniformFinThreeMeasure` is a probability measure on $\mathrm{Fin}\,3$. -/
instance instIsProbabilityMeasureUniformFinThreeMeasure :
    IsProbabilityMeasure uniformFinThreeMeasure := by
  rw [uniformFinThreeMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ

/-- Bochner integration against `uniformFinThreeMeasure` evaluates to the three-point average
$(f(0) + f(1) + f(2)) / 3$. -/
theorem integral_uniformFinThreeMeasure (f : Fin 3 → ℝ) :
    ∫ i, f i ∂uniformFinThreeMeasure = (f 0 + f 1 + f 2) / 3 := by
  rw [uniformFinThreeMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    Fin.sum_univ_three, smul_eq_mul]
  ring

/-- **Noisy directed $3$-cycle transition kernel** $T = \frac{1}{4} C_3 + \frac{3}{4} U$ on
$\mathrm{Fin}\,3$: from state $i$, steps deterministically to $i + 1 \pmod 3$ with weight $1 / 4$
and resamples uniformly from `uniformFinThreeMeasure` with weight $3 / 4$. -/
noncomputable def noisyDirectedCycleFinThree : Kernel (Fin 3) (Fin 3) where
  toFun i := (1 / 4 : ℝ≥0∞) • Measure.dirac (i + 1) + (3 / 4 : ℝ≥0∞) • uniformFinThreeMeasure
  measurable' := Measurable.of_discrete

/-- Function-coercion unfolding of `noisyDirectedCycleFinThree`. -/
theorem noisyDirectedCycleFinThree_def :
    ⇑noisyDirectedCycleFinThree = fun i ↦
      (1 / 4 : ℝ≥0∞) • Measure.dirac (i + 1) + (3 / 4 : ℝ≥0∞) • uniformFinThreeMeasure := rfl

/-- Pointwise row evaluation of `noisyDirectedCycleFinThree`. -/
@[simp, grind =]
theorem noisyDirectedCycleFinThree_apply (i : Fin 3) :
    noisyDirectedCycleFinThree i =
      (1 / 4 : ℝ≥0∞) • Measure.dirac (i + 1) + (3 / 4 : ℝ≥0∞) • uniformFinThreeMeasure := rfl

/-- `noisyDirectedCycleFinThree` is a Markov transition kernel on $\mathrm{Fin}\,3$. -/
instance instIsMarkovKernelNoisyDirectedCycleFinThree :
    IsMarkovKernel noisyDirectedCycleFinThree := by
  have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_inv (by norm_num)).symm
  have h34 : (3 / 4 : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_div (by norm_num)).symm
  refine ⟨fun i ↦ ⟨?_⟩⟩
  rw [noisyDirectedCycleFinThree_apply, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, one_div, h4, h34]
  norm_cast
  norm_num

/-- `uniformFinThreeMeasure` is stationary under `noisyDirectedCycleFinThree`. -/
theorem invariant_noisyDirectedCycleFinThree :
    noisyDirectedCycleFinThree.Invariant uniformFinThreeMeasure := by
  have h3 : (3 : ℝ≥0∞)⁻¹ = ((3⁻¹ : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_inv (by norm_num)).symm
  have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_inv (by norm_num)).symm
  have h34 : (3 / 4 : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_div (by norm_num)).symm
  rw [Kernel.invariant_iff_singleton]
  intro j
  rw [tsum_fintype, Fin.sum_univ_three]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, uniformFinThreeMeasure_apply_singleton,
      noisyDirectedCycleFinThree_apply, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, one_div, h3, h4, h34] <;>
    norm_cast <;>
    norm_num

/-- `noisyDirectedCycleFinThree` is **not** reversible with respect to its uniform invariant law
`uniformFinThreeMeasure`: $T(0, \{1\}) = 1 / 2 \ne 1 / 4 = T(1, \{0\})$. -/
theorem not_isReversible_noisyDirectedCycleFinThree :
    ¬ noisyDirectedCycleFinThree.IsReversible uniformFinThreeMeasure := by
  have h3 : (3 : ℝ≥0∞)⁻¹ = ((3⁻¹ : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_inv (by norm_num)).symm
  have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_inv (by norm_num)).symm
  have h34 : (3 / 4 : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_div (by norm_num)).symm
  rw [Kernel.isReversible_iff_singleton]
  intro hrev
  have h01 := hrev 0 1
  simp only [uniformFinThreeMeasure_apply_singleton, noisyDirectedCycleFinThree_apply,
    add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, one_div, h3, h4, h34] at h01
  norm_cast at h01
  norm_num at h01

/-- Pointwise action of `markovStepOp noisyDirectedCycleFinThree` on any observable
$f : \mathrm{Fin}\,3 \to \mathbb{R}$. -/
theorem markovStepOp_noisyDirectedCycleFinThree (f : Fin 3 → ℝ) (i : Fin 3) :
    markovStepOp noisyDirectedCycleFinThree f i =
      (1 / 4 : ℝ) * f (i + 1) + (3 / 4 : ℝ) * ((f 0 + f 1 + f 2) / 3) := by
  have h14_ne : (1 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h34_ne : (3 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  rw [markovStepOp_apply, noisyDirectedCycleFinThree_apply,
    integral_add_measure
      ((integrable_dirac (by simp)).smul_measure h14_ne)
      ((IsBoundedMeasurable.integrable_finite (isBoundedMeasurable_of_discrete f)).smul_measure
        h34_ne),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_uniformFinThreeMeasure,
    smul_eq_mul, smul_eq_mul]
  norm_num

/-- **One-step $(2 \to 4)$-hyper-contractivity of `noisyDirectedCycleFinThree`.** Despite being
non-reversible, `noisyDirectedCycleFinThree` satisfies $\|T f\|_{L^4(\pi)} \le \|f\|_{L^2(\pi)}$
for every $f : \mathrm{Fin}\,3 \to \mathbb{R}$ under `uniformFinThreeMeasure`. -/
theorem isHypercontractive_noisyDirectedCycleFinThree :
    IsHypercontractive noisyDirectedCycleFinThree uniformFinThreeMeasure 2 4 := by
  rw [isHypercontractive_iff_rpow_integral invariant_noisyDirectedCycleFinThree
    (by norm_num) (by norm_num)]
  intro f _
  have hTf_lp : MemLp (markovStepOp noisyDirectedCycleFinThree f) (ENNReal.ofReal 4)
      uniformFinThreeMeasure := by
    rcases (isBoundedMeasurable_iff _).mp
        (isBoundedMeasurable_of_discrete (markovStepOp noisyDirectedCycleFinThree f)) with
      ⟨hm, M, hM⟩
    exact MemLp.of_bound hm.aestronglyMeasurable M
      (ae_of_all _ fun i ↦ by rw [Real.norm_eq_abs]; exact hM i)
  refine ⟨hTf_lp, ?_⟩
  have habs4 : (fun i : Fin 3 ↦ |markovStepOp noisyDirectedCycleFinThree f i| ^ (4 : ℝ)) =
      fun i ↦ (markovStepOp noisyDirectedCycleFinThree f i) ^ 4 := by
    ext i; rw [Real.rpow_ofNat]
    calc
      |markovStepOp noisyDirectedCycleFinThree f i| ^ 4
          = (|markovStepOp noisyDirectedCycleFinThree f i| ^ 2) ^ 2 := by ring
      _ = ((markovStepOp noisyDirectedCycleFinThree f i) ^ 2) ^ 2 := by rw [sq_abs]
      _ = (markovStepOp noisyDirectedCycleFinThree f i) ^ 4 := by ring
  have habs2 : (fun i : Fin 3 ↦ |f i| ^ (2 : ℝ)) = fun i ↦ f i ^ 2 := by
    ext i; rw [Real.rpow_two, sq_abs]
  rw [habs4, habs2, integral_uniformFinThreeMeasure, integral_uniformFinThreeMeasure]
  let m : ℝ := (f 0 + f 1 + f 2) / 3
  let a : ℝ := f 0 - m
  let b : ℝ := f 1 - m
  let u : ℝ := a + b / 2
  let v : ℝ := b / 2
  have ht0 : markovStepOp noisyDirectedCycleFinThree f 0 = m + v / 2 := by
    rw [markovStepOp_noisyDirectedCycleFinThree, show (0 : Fin 3) + 1 = 1 by decide]
    dsimp only [m, v, b]; ring
  have ht1 : markovStepOp noisyDirectedCycleFinThree f 1 = m + (-u - v) / 4 := by
    rw [markovStepOp_noisyDirectedCycleFinThree, show (1 : Fin 3) + 1 = 2 by decide]
    dsimp only [m, u, v, a, b]; ring
  have ht2 : markovStepOp noisyDirectedCycleFinThree f 2 = m + (u - v) / 4 := by
    rw [markovStepOp_noisyDirectedCycleFinThree, show (2 : Fin 3) + 1 = 0 by decide]
    dsimp only [m, u, v, a, b]; ring
  have hr2 : (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) / 3 = m ^ 2 + 2 * (u ^ 2 + 3 * v ^ 2) / 3 := by
    dsimp only [m, u, v, a, b]; ring
  let L4 : ℝ :=
    ((markovStepOp noisyDirectedCycleFinThree f 0) ^ 4 +
      (markovStepOp noisyDirectedCycleFinThree f 1) ^ 4 +
      (markovStepOp noisyDirectedCycleFinThree f 2) ^ 4) / 3
  let R2 : ℝ := (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) / 3
  have hL4_nn : 0 ≤ L4 := by dsimp only [L4]; positivity
  have hR2_nn : 0 ≤ R2 := by dsimp only [R2]; positivity
  have hpoly : L4 ≤ R2 ^ 2 := by
    dsimp only [L4, R2]; rw [ht0, ht1, ht2, hr2]
    nlinarith [sq_nonneg (m * u), sq_nonneg (m * v),
      sq_nonneg (m * v + (u ^ 2 - v ^ 2) / 16),
      sq_nonneg (u ^ 2), sq_nonneg (u * v), sq_nonneg (v ^ 2)]
  calc
    L4 ^ (1 / (4 : ℝ)) ≤ (R2 ^ 2) ^ (1 / (4 : ℝ)) :=
      Real.rpow_le_rpow hL4_nn hpoly (by positivity)
    _ = R2 ^ (1 / (2 : ℝ)) := by
      rw [← Real.rpow_natCast R2 2, ← Real.rpow_mul hR2_nn]; norm_num

/-- **One-step $(1 / 2)$-entropy contraction of the non-reversible chain
`noisyDirectedCycleFinThree`.** Applying the static hyper-contractivity theorem at $(p, q) = (2, 4)$
yields $\mathrm{H}(\mu T \mid \pi) \le \frac{1}{2}\,\mathrm{H}(\mu \mid \pi)$ for every probability
measure $\mu$ on $\mathrm{Fin}\,3$. -/
theorem hasEntropyContraction_noisyDirectedCycleFinThree :
    HasEntropyContraction noisyDirectedCycleFinThree uniformFinThreeMeasure (1 / 2) := by
  simpa only [show (2 : ℝ) / 4 = 1 / 2 by norm_num] using
    hasEntropyContraction_of_isHypercontractive invariant_noisyDirectedCycleFinThree
      (by norm_num) (by norm_num) isHypercontractive_noisyDirectedCycleFinThree

/-- **Joint intended-domain witness of non-reversible hyper-contractivity and entropy
contraction.** On $\mathrm{Fin}\,3$, there exist a probability measure $\pi$ and a $\pi$-invariant
Markov kernel $T$ that is not $\pi$-reversible yet satisfies both $(2 \to 4)$-hyper-contractivity
and $(1 / 2)$-relative-entropy contraction simultaneously. -/
theorem exists_nonreversible_isHypercontractive_hasEntropyContraction :
    ∃ (π : Measure (Fin 3)) (_ : IsProbabilityMeasure π)
      (T : Kernel (Fin 3) (Fin 3)) (_ : IsMarkovKernel T),
      T.Invariant π ∧ ¬ T.IsReversible π ∧
        IsHypercontractive T π 2 4 ∧ HasEntropyContraction T π (1 / 2) :=
  ⟨uniformFinThreeMeasure, inferInstance, noisyDirectedCycleFinThree, inferInstance,
    invariant_noisyDirectedCycleFinThree, not_isReversible_noisyDirectedCycleFinThree,
    isHypercontractive_noisyDirectedCycleFinThree,
    hasEntropyContraction_noisyDirectedCycleFinThree⟩

end NonReversibleFinThree

end Papers.arxiv_2602_17305
