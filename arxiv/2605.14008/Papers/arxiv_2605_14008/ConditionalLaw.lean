module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_14008.WeakConvergence

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalExpectation

/-!
# Gaussian KDE Density, Conditional Predictive Laws, and Canonical Theorem 2

This module completes three structural equivalences from Sections 1 and 2 of T. Hilbert,
*Predictive Inference via Kernel Density Estimates* (`arXiv:2605.14008v1`), under standard Lean
axioms:

## Main declarations

- **Gaussian KDE density equivalence**:
  - `Papers.arxiv_2605_14008.kdeKernelComponent_gaussianReal`: shifting and scaling the standard
    normal distribution $N(0, 1)$ by $x$ and $h$ produces $N(x, h^2)$.
  - `Papers.arxiv_2605_14008.kdePredMeasure_gaussianReal_eq_withDensity`: for $K = N(0, 1)$ on
    $\mathbb{R}$ and $h_n > 0$, the KDE predictive measure $P_n$ has Lebesgue density
    `gaussianKdeDensity h X n ω`.
  - `Papers.arxiv_2605_14008.gaussianKdeDensity_integral_eq_one`: the one-dimensional Gaussian
    KDE density integrates to $1$.
- **Conditional probability laws (`\label{eq-kernel}` and `\label{eq-recursive}`)**:
  - `Papers.arxiv_2605_14008.dataHistorySigma`: the data-history σ-algebra
    $\sigma(X_1, \ldots, X_n)$.
  - `Papers.arxiv_2605_14008.condExp_indicator_kdeProcess_succ_processSigma`,
    `Papers.arxiv_2605_14008.condExp_indicator_kdeProcess_succ_dataHistorySigma`:
    exact conditional probability equivalence
    $\mathbb{P}(X_{n+1} \in B \mid \mathcal{F}_n) = \mathbb{P}(X_{n+1} \in B \mid X_{1:n})
    = P_n(B)$ almost surely.
  - `Papers.arxiv_2605_14008.condExp_indicator_recursiveProcess_succ_processSigma`,
    `Papers.arxiv_2605_14008.condExp_indicator_recursiveProcess_succ_dataHistorySigma`:
    exact conditional probability equivalence
    $\mathbb{P}(\tilde{X}_{n+1} \in B \mid \mathcal{F}_n)
    = \mathbb{P}(\tilde{X}_{n+1} \in B \mid \tilde{X}_{1:n}) = \tilde{P}_n(B)$ almost surely.
- **Canonical realization of Theorem 2**:
  - `Papers.arxiv_2605_14008.thm_recursive_conv_canonical`: canonical infinite-product
    probability-space realization of almost-sure weak convergence for the recursive kernel
    predictive process.

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 1 (`\label{eq-kernel}`, lines 108–118):
    `kdeKernelComponent_gaussianReal`, `kdePredMeasure_gaussianReal_eq_withDensity`,
    `gaussianKdeDensity_integral_eq_one`, `dataHistorySigma`,
    `condExp_indicator_kdeProcess_succ_dataHistorySigma`.
  - Section 2 (`\label{eq-recursive}`, lines 127–143 and `\label{thm-recursive-conv}`,
    lines 150–152):
    `condExp_indicator_recursiveProcess_succ_dataHistorySigma`, `thm_recursive_conv_canonical`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2605_14008

/-! ### Section 1: One-Dimensional Gaussian KDE Density Equivalence -/

section GaussianKde

/-- Shifting and rescaling the standard normal distribution $N(0, 1)$ by location $x$ and
bandwidth $h$ yields the normal distribution $N(x, h^2)$. -/
theorem kdeKernelComponent_gaussianReal (x h : ℝ) :
    kdeKernelComponent (gaussianReal 0 1) x h =
      gaussianReal x (NNReal.mk (h ^ 2) (sq_nonneg h)) := by
  have hcomp : (fun y : ℝ ↦ x + h • y) = (x + ·) ∘ (h * ·) := by
    funext y
    simp [smul_eq_mul]
  rw [kdeKernelComponent_def, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  simp only [mul_zero, zero_add, mul_one]

/-- Pointwise identity matching each summand of the one-dimensional Gaussian KDE density to
`gaussianPDFReal`. -/
private theorem gaussianPDFReal_eq_kdeTerm {h : ℝ} (hh : 0 < h) (μ x : ℝ) :
    gaussianPDFReal μ (NNReal.mk (h ^ 2) (sq_nonneg h)) x =
      h⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2⁻¹ * ((x - μ) / h) ^ 2)) := by
  rw [gaussianPDFReal_def]
  have hsqrt : Real.sqrt (2 * Real.pi * h ^ 2) = Real.sqrt (2 * Real.pi) * h := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]
  have hexp : -(x - μ) ^ 2 / (2 * h ^ 2) = -(2⁻¹ * ((x - μ) / h) ^ 2) := by
    have hh_ne : h ≠ 0 := hh.ne'
    field_simp [hh_ne]
  change (Real.sqrt (2 * Real.pi * h ^ 2))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * h ^ 2)) = _
  rw [hsqrt, mul_inv, hexp]
  ring

/-- Expressing `gaussianKdeDensity` as the uniform average of `gaussianPDFReal` components. -/
private theorem gaussianKdeDensity_eq_average_gaussianPDFReal {Ω : Type*}
    (h : ℕ → ℝ) (X : ℕ → Ω → ℝ) {n : ℕ} (hh : 0 < h n) (ω : Ω) (x : ℝ) :
    gaussianKdeDensity h X n ω x =
      (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n,
        gaussianPDFReal (X i ω) (NNReal.mk ((h n) ^ 2) (sq_nonneg (h n))) x := by
  rw [gaussianKdeDensity_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ (gaussianPDFReal_eq_kdeTerm hh (X i ω) x).symm

/-- `withDensity` distributes over finite sums of measurable `ℝ≥0∞`-valued densities. -/
private theorem withDensity_finset_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    μ.withDensity (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.withDensity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      funext x
      simp [sum_insert ha]
    rw [hfun, withDensity_add_left hfa, sum_insert ha, ih hfs]

/-- For the standard normal kernel $K = N(0, 1)$ on $\mathbb{R}$ and positive bandwidth $h_n > 0$,
the KDE predictive measure coincides with Lebesgue measure weighted by `gaussianKdeDensity`. -/
theorem kdePredMeasure_gaussianReal_eq_withDensity {Ω : Type*}
    (h : ℕ → ℝ) (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (hh : 0 < h n) (ω : Ω) :
    kdePredMeasure (gaussianReal 0 1) h X n ω =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianKdeDensity h X n ω x)) := by
  set v : ℝ≥0 := NNReal.mk ((h n) ^ 2) (sq_nonneg (h n))
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hsq : (h n) ^ 2 = 0 := congrArg NNReal.toReal hv0
    exact (pow_pos hh 2).ne' hsq
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdens_eq :
      (fun x ↦ ENNReal.ofReal (gaussianKdeDensity h X n ω x)) =
        ((n : ℝ≥0∞)⁻¹) • fun x ↦ ∑ i ∈ Icc 1 n, gaussianPDF (X i ω) v x := by
    funext x
    rw [gaussianKdeDensity_eq_average_gaussianPDFReal h X hh ω x,
      ENNReal.ofReal_mul (inv_nonneg.mpr hnpos.le),
      ENNReal.ofReal_inv_of_pos hnpos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg (X i ω) v x)]
    simp only [Pi.smul_apply, smul_eq_mul, gaussianPDF_def]
  have hmeas_comp : ∀ i ∈ Icc 1 n, Measurable (gaussianPDF (X i ω) v) := fun i _ ↦
    measurable_gaussianPDF (X i ω) v
  have hmeas_sum : Measurable (fun x ↦ ∑ i ∈ Icc 1 n, gaussianPDF (X i ω) v x) :=
    Finset.measurable_sum (Icc 1 n) hmeas_comp
  rw [hdens_eq, withDensity_smul ((n : ℝ≥0∞)⁻¹) hmeas_sum,
    withDensity_finset_sum volume (Icc 1 n) (fun i ↦ gaussianPDF (X i ω) v) hmeas_comp,
    kdePredMeasure_of_one_le (gaussianReal 0 1) h X hn ω]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kdeKernelComponent_gaussianReal (X i ω) (h n), gaussianReal_of_var_ne_zero (X i ω) hv_ne]

/-- For $n \ge 1$ and positive bandwidth $h_n > 0$, the one-dimensional Gaussian KDE density
integrates to $1$ with respect to Lebesgue measure. -/
theorem gaussianKdeDensity_integral_eq_one {Ω : Type*}
    (h : ℕ → ℝ) (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (hh : 0 < h n) (ω : Ω) :
    ∫ x, gaussianKdeDensity h X n ω x = 1 := by
  set v : ℝ≥0 := NNReal.mk ((h n) ^ 2) (sq_nonneg (h n))
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hsq : (h n) ^ 2 = 0 := congrArg NNReal.toReal hv0
    exact (pow_pos hh 2).ne' hsq
  have hfun : gaussianKdeDensity h X n ω =
      fun x ↦ (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, gaussianPDFReal (X i ω) v x := by
    funext x
    exact gaussianKdeDensity_eq_average_gaussianPDFReal h X hh ω x
  rw [hfun, integral_const_mul,
    integral_finsetSum (Icc 1 n) (fun i _ ↦ integrable_gaussianPDFReal (X i ω) v)]
  have hsum : ∑ i ∈ Icc 1 n, ∫ x, gaussianPDFReal (X i ω) v x = (n : ℝ) := by
    simp only [integral_gaussianPDFReal_eq_one _ hv_ne, sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

end GaussianKde

/-! ### Section 2: Data-History σ-Algebra and Conditional Probability Equivalence -/

section DataHistorySigma

/-- The data-history σ-algebra $\sigma(X_1, \ldots, X_n)$ generated by the first $n$ observations
of a process $X : \mathbb{N} \to \Omega \to E$. -/
@[expose, implicit_reducible]
def dataHistorySigma {Ω E : Type*} [MeasurableSpace E] (X : ℕ → Ω → E) (n : ℕ) :
    MeasurableSpace Ω :=
  ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance

theorem dataHistorySigma_def {Ω E : Type*} [MeasurableSpace E] (X : ℕ → Ω → E) (n : ℕ) :
    dataHistorySigma X n = ⨆ k ∈ Finset.Icc 1 n, MeasurableSpace.comap (X k) inferInstance :=
  rfl

/-- The data-history σ-algebra is monotone in the sample size $n$. -/
theorem dataHistorySigma_mono {Ω E : Type*} [MeasurableSpace E] (X : ℕ → Ω → E)
    {m n : ℕ} (hmn : m ≤ n) :
    dataHistorySigma X m ≤ dataHistorySigma X n := by
  rw [dataHistorySigma_def, dataHistorySigma_def]
  exact biSup_mono fun k hk ↦ mem_Icc.mpr ⟨(mem_Icc.mp hk).1, (mem_Icc.mp hk).2.trans hmn⟩

/-- Every observation $X_k$ with $k \in \{1, \ldots, n\}$ is measurable with respect to
`dataHistorySigma X n`. -/
theorem measurable_of_mem_dataHistorySigma {Ω E : Type*} [MeasurableSpace E] (X : ℕ → Ω → E)
    {k n : ℕ} (hk : k ∈ Icc 1 n) :
    Measurable[dataHistorySigma X n] (X k) := by
  have hle : MeasurableSpace.comap (X k) inferInstance ≤ dataHistorySigma X n := by
    rw [dataHistorySigma_def]
    exact le_biSup (fun i ↦ MeasurableSpace.comap (X i) inferInstance) hk
  exact (comap_measurable (X k)).mono hle le_rfl

/-- If each $X_k$ ($1 \le k \le n$) is measurable on $\Omega$, then `dataHistorySigma X n` is a
sub-σ-algebra of the ambient measurable space. -/
theorem dataHistorySigma_le {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {n : ℕ} (hX : ∀ k ∈ Icc 1 n, Measurable (X k)) :
    dataHistorySigma X n ≤ mΩ := by
  rw [dataHistorySigma_def]
  exact iSup₂_le fun k hk ↦ (hX k hk).comap_le

/-- The data-history σ-algebra of any `treeProcess` up to time $n$ is contained in the noise
filtration σ-algebra `processSigma Y M n`. -/
private theorem dataHistorySigma_treeProcess_le_processSigma {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (b : ℕ → ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    dataHistorySigma (treeProcess b Y M) n ≤ processSigma Y M n := by
  rw [dataHistorySigma_def]
  exact iSup₂_le fun k hk ↦
    (stronglyMeasurable_treeProcess_processSigma b Y M (mem_Icc.mp hk).2).measurable.comap_le

/-- The data-history σ-algebra $\sigma(X_1, \ldots, X_n)$ of the KDE process is contained in
`processSigma Y M n`. -/
theorem dataHistorySigma_kdeProcess_le_processSigma {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    dataHistorySigma (kdeProcess h Y M) n ≤ processSigma Y M n := by
  have heq : kdeProcess h Y M = treeProcess (fun m _ ↦ h m) Y M := by
    funext k ω
    exact kdeProcess_def h Y M k ω
  rw [heq]
  exact dataHistorySigma_treeProcess_le_processSigma (fun m _ ↦ h m) Y M n

/-- The data-history σ-algebra $\sigma(\tilde{X}_1, \ldots, \tilde{X}_n)$ of the recursive kernel
process is contained in `processSigma Y M n`. -/
theorem dataHistorySigma_recursiveProcess_le_processSigma {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    dataHistorySigma (recursiveProcess h Y M) n ≤ processSigma Y M n := by
  have heq : recursiveProcess h Y M = treeProcess (fun _ p ↦ h p) Y M := by
    funext k ω
    exact recursiveProcess_def h Y M k ω
  rw [heq]
  exact dataHistorySigma_treeProcess_le_processSigma (fun _ p ↦ h p) Y M n

end DataHistorySigma

section PredMeasureMeasurability

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- For any measurable set $B \subseteq E$, bandwidth $b \in \mathbb{R}$, and $s$-finite kernel
measure $K$, the real-valued kernel mass $x \mapsto \mathrm{kdeKernelComponent}\ K\ x\ b\ B$ is
measurable in $x$. -/
theorem measurable_kdeKernelComponent_real (K : Measure E) [SFinite K]
    (b : ℝ) {B : Set E} (hB : MeasurableSet B) :
    Measurable (fun x : E ↦ (kdeKernelComponent K x b).real B) := by
  have hfun : (fun x : E ↦ kdeKernelComponent K x b B) =
      fun x : E ↦ ∫⁻ y : E, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + b • y) ∂K := by
    funext x
    have hshift : Measurable (fun y : E ↦ x + b • y) := by fun_prop
    have hpre : MeasurableSet ((fun y : E ↦ x + b • y) ⁻¹' B) := hshift hB
    rw [kdeKernelComponent_def, Measure.map_apply hshift hB, ← lintegral_indicator_one hpre]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : x + b • y ∈ B
    · simp [Set.indicator_of_mem, hy]
    · simp [Set.indicator_of_notMem, hy]
  have hpair : Measurable (fun p : E × E ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + b • p.2)) := by
    have haff : Measurable (fun p : E × E ↦ p.1 + b • p.2) :=
      (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
    exact (measurable_const.indicator hB).comp haff
  have hmeas_enn : Measurable (fun x : E ↦ kdeKernelComponent K x b B) := by
    rw [hfun]
    exact hpair.lintegral_prod_right
  exact ENNReal.measurable_toReal.comp hmeas_enn

/-- Strong measurability with respect to `dataHistorySigma X n` of a uniform average of shifted
kernel component evaluations over $i \in \{1, \ldots, n\}$. -/
private theorem stronglyMeasurable_average_kdeKernelComponent_real_dataHistorySigma
    (K : Measure E) [SFinite K] (b : ℕ → ℕ → ℝ) (X : ℕ → Ω → E)
    {n : ℕ} {B : Set E} (hB : MeasurableSet B) :
    StronglyMeasurable[dataHistorySigma X n]
      (fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, (kdeKernelComponent K (X i ω) (b n i)).real B) := by
  let _ : MeasurableSpace Ω := dataHistorySigma X n
  have hsum : Measurable
      (fun ω ↦ ∑ i ∈ Icc 1 n, (kdeKernelComponent K (X i ω) (b n i)).real B) :=
    Finset.measurable_sum (Icc 1 n) fun i hi ↦
      (measurable_kdeKernelComponent_real K (b n i) hB).comp
        (measurable_of_mem_dataHistorySigma X hi)
  exact (measurable_const.mul hsum).stronglyMeasurable

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Expansion of `(kdePredMeasure K h X n ω).real B` as a real average for $n \ge 1$. -/
private theorem kdePredMeasure_real_of_one_le (K : Measure E) [IsFiniteMeasure K]
    (h : ℕ → ℝ) (X : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (B : Set E) :
    (kdePredMeasure K h X n ω).real B =
      (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, (kdeKernelComponent K (X i ω) (h n)).real B := by
  have hfin : ∀ i ∈ Icc 1 n, kdeKernelComponent K (X i ω) (h n) B ≠ ∞ := fun i _ ↦ by
    rw [kdeKernelComponent_def]
    exact measure_ne_top _ _
  rw [measureReal_def, kdePredMeasure_of_one_le K h X hn ω, smul_apply, sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum hfin]
  rfl

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Expansion of `(recursivePredMeasure K h Xtilde n ω).real B` as a real average for $n \ge 1$. -/
private theorem recursivePredMeasure_real_of_one_le (K : Measure E) [IsFiniteMeasure K]
    (h : ℕ → ℝ) (Xtilde : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (B : Set E) :
    (recursivePredMeasure K h Xtilde n ω).real B =
      (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, (kdeKernelComponent K (Xtilde i ω) (h i)).real B := by
  have hfin : ∀ i ∈ Icc 1 n, kdeKernelComponent K (Xtilde i ω) (h i) B ≠ ∞ := fun i _ ↦ by
    rw [kdeKernelComponent_def]
    exact measure_ne_top _ _
  rw [measureReal_def, recursivePredMeasure_of_one_le K h Xtilde hn ω, smul_apply, sum_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum hfin]
  rfl

/-- For $n \ge 1$ and any measurable set $B \subseteq E$, the KDE predictive probability
$\omega \mapsto P_n(\omega)(B)$ is strongly measurable with respect to
`dataHistorySigma X n`. -/
theorem stronglyMeasurable_kdePredMeasure_real_dataHistorySigma
    (K : Measure E) [IsFiniteMeasure K] (h : ℕ → ℝ) (X : ℕ → Ω → E)
    {n : ℕ} (hn : 1 ≤ n) {B : Set E} (hB : MeasurableSet B) :
    StronglyMeasurable[dataHistorySigma X n]
      (fun ω ↦ (kdePredMeasure K h X n ω).real B) := by
  have hfun : (fun ω ↦ (kdePredMeasure K h X n ω).real B) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, (kdeKernelComponent K (X i ω) (h n)).real B := by
    funext ω
    exact kdePredMeasure_real_of_one_le K h X hn ω B
  rw [hfun]
  exact stronglyMeasurable_average_kdeKernelComponent_real_dataHistorySigma
    K (fun m _ ↦ h m) X hB

/-- For $n \ge 1$ and any measurable set $B \subseteq E$, the recursive predictive probability
$\omega \mapsto \tilde{P}_n(\omega)(B)$ is strongly measurable with respect to
`dataHistorySigma Xtilde n`. -/
theorem stronglyMeasurable_recursivePredMeasure_real_dataHistorySigma
    (K : Measure E) [IsFiniteMeasure K] (h : ℕ → ℝ) (Xtilde : ℕ → Ω → E)
    {n : ℕ} (hn : 1 ≤ n) {B : Set E} (hB : MeasurableSet B) :
    StronglyMeasurable[dataHistorySigma Xtilde n]
      (fun ω ↦ (recursivePredMeasure K h Xtilde n ω).real B) := by
  have hfun : (fun ω ↦ (recursivePredMeasure K h Xtilde n ω).real B) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Icc 1 n, (kdeKernelComponent K (Xtilde i ω) (h i)).real B := by
    funext ω
    exact recursivePredMeasure_real_of_one_le K h Xtilde hn ω B
  rw [hfun]
  exact stronglyMeasurable_average_kdeKernelComponent_real_dataHistorySigma
    K (fun _ p ↦ h p) Xtilde hB

end PredMeasureMeasurability

section ConditionalProbability

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit mΩ [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Pointwise decomposition of the step-$(n+1)$ event indicator over candidate parent indices
$j \in \{1, \ldots, n\}$. -/
private theorem indicator_treeProcess_succ_eq_sum (b : ℕ → ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (B : Set E) (ω : Ω) :
    B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M (n + 1) ω) =
      ∑ j ∈ Icc 1 n,
        {m : ℕ | parentIdx n m = j}.indicator (fun _ ↦ (1 : ℝ)) (M n ω) *
          B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω) := by
  rw [treeProcess_succ b Y M hn ω]
  have hmem : parentIdx n (M n ω) ∈ Icc 1 n := parentIdx_mem_Icc hn (M n ω)
  have hterm : ∀ j ∈ Icc 1 n,
      {m : ℕ | parentIdx n m = j}.indicator (fun _ ↦ (1 : ℝ)) (M n ω) *
        B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω) =
      if parentIdx n (M n ω) = j then
        B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω)
      else 0 := by
    intro j _
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq (Icc 1 n) (parentIdx n (M n ω)),
    ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]

/-- Norm bound by $1$ for any real indicator of value $1$. -/
private theorem norm_indicator_one_le {α : Type*} (s : Set α) (x : α) :
    ‖s.indicator (fun _ ↦ (1 : ℝ)) x‖ ≤ 1 := by
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Real measure of any set under a probability measure is at most $1$. -/
private theorem probMeasureReal_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) :
    μ.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))

/-- Single-parent contribution to the set integral of the step-$(n+1)$ event indicator over an
$\mathcal{F}_n$-measurable event $s$. -/
private theorem setIntegral_parent_term
    (K : Measure E) [IsProbabilityMeasure K]
    (b : ℕ → ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n j : ℕ} (hn : 1 ≤ n) (hj : j ∈ Icc 1 n) {B : Set E} (hB : MeasurableSet B)
    {s : Set Ω} (hs : MeasurableSet[processSigma Y M n] s) :
    ∫ ω in s,
        {m : ℕ | parentIdx n m = j}.indicator (fun _ ↦ (1 : ℝ)) (M n ω) *
          B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω) ∂P =
      ∫ ω in s,
        (n : ℝ)⁻¹ * (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B ∂P := by
  have hm : processSigma Y M n ≤ mΩ := processSigma_le hY_meas hM_meas n
  have hsΩ : MeasurableSet s := hm s hs
  have hj_le : j ≤ n := (mem_Icc.mp hj).2
  set U : Ω → ℝ × E := fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω, treeProcess b Y M j ω)
  set V : Ω → E × ℕ := fun ω ↦ (Y n ω, M n ω)
  set fM : ℕ → ℝ := {m : ℕ | parentIdx n m = j}.indicator (fun _ ↦ (1 : ℝ))
  set Φ : (ℝ × E) × (E × ℕ) → ℝ :=
    fun p ↦ p.1.1 * (fM p.2.2 * B.indicator (fun _ ↦ (1 : ℝ)) (p.1.2 + b n j • p.2.1))
  have hU_meas_Fn : Measurable[processSigma Y M n] U := by
    let _ : MeasurableSpace Ω := processSigma Y M n
    exact (measurable_const.indicator hs).prodMk
      (stronglyMeasurable_treeProcess_processSigma b Y M hj_le).measurable
  have hU_meas : Measurable U := hU_meas_Fn.mono hm le_rfl
  have hV_meas : Measurable V := (hY_meas n).prodMk (hM_meas n)
  have hUV_indep : IndepFun U V P := by
    have hind := indep_pair_processSigma hY_meas hM_meas hY_indep hM_indep hYM_indep n
    exact (indep_of_indep_of_le_right hind hU_meas_Fn.comap_le).symm
  have hUV_map : P.map (fun ω ↦ (U ω, V ω)) = (P.map U).prod (P.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU_meas.aemeasurable hV_meas.aemeasurable).mp hUV_indep
  have hV_map : P.map V = K.prod (P.map (M n)) := by
    have hYM_n : IndepFun (Y n) (M n) P := indepFun_Y_M_at hYM_indep n
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hY_meas n).aemeasurable
      (hM_meas n).aemeasurable).mp hYM_n, (hY_law n hn).map_eq]
  have hΦ_meas : Measurable Φ := by
    have h1 : Measurable (fun p : (ℝ × E) × (E × ℕ) ↦ p.1.1) :=
      measurable_fst.comp measurable_fst
    have h2 : Measurable (fun p : (ℝ × E) × (E × ℕ) ↦ fM p.2.2) :=
      (measurable_of_countable fM).comp (measurable_snd.comp measurable_snd)
    have haff : Measurable (fun p : (ℝ × E) × (E × ℕ) ↦ p.1.2 + b n j • p.2.1) :=
      ((continuous_snd.comp continuous_fst).add
        (continuous_const.smul (continuous_fst.comp continuous_snd))).measurable
    have h3 : Measurable
        (fun p : (ℝ × E) × (E × ℕ) ↦ B.indicator (fun _ ↦ (1 : ℝ)) (p.1.2 + b n j • p.2.1)) :=
      (measurable_const.indicator hB).comp haff
    exact h1.mul (h2.mul h3)
  have hΦ_comp_int : Integrable (fun ω ↦ Φ (U ω, V ω)) P := by
    refine Integrable.of_bound (hΦ_meas.comp (hU_meas.prodMk hV_meas)).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ ?_)
    change ‖s.indicator (fun _ ↦ (1 : ℝ)) ω *
      (fM (M n ω) * B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω))‖ ≤ 1
    rw [norm_mul, norm_mul]
    calc ‖s.indicator (fun _ ↦ (1 : ℝ)) ω‖ *
          (‖fM (M n ω)‖ *
            ‖B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω)‖)
        ≤ 1 * (1 * 1) := by
          gcongr
          · exact norm_indicator_one_le s ω
          · exact norm_indicator_one_le _ _
          · exact norm_indicator_one_le B _
      _ = 1 := by norm_num
  have hΦ_int : Integrable Φ ((P.map U).prod (P.map V)) := by
    rw [← hUV_map]
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable
      (hU_meas.prodMk hV_meas).aemeasurable).mpr hΦ_comp_int
  have : IsProbabilityMeasure (P.map (M n)) :=
    (Measure.isProbabilityMeasure_map_iff (hM_meas n).aemeasurable).mpr inferInstance
  have h_inner : ∀ a : ℝ × E,
      ∫ q, Φ (a, q) ∂(P.map V) =
        a.1 * ((n : ℝ)⁻¹ * (kdeKernelComponent K a.2 (b n j)).real B) := by
    intro a
    rw [hV_map]
    have hpull : (fun q : E × ℕ ↦ Φ (a, q)) =
        fun q ↦ a.1 * (B.indicator (fun _ ↦ (1 : ℝ)) (a.2 + b n j • q.1) * fM q.2) := by
      funext q
      simp [Φ, mul_comm]
    rw [hpull, integral_const_mul,
      integral_prod_mul (fun y : E ↦ B.indicator (fun _ ↦ (1 : ℝ)) (a.2 + b n j • y)) fM]
    have hfac1 : ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) (a.2 + b n j • y) ∂K =
        (kdeKernelComponent K a.2 (b n j)).real B := by
      have hshift : Measurable (fun y : E ↦ a.2 + b n j • y) := by fun_prop
      have hpre : MeasurableSet ((fun y : E ↦ a.2 + b n j • y) ⁻¹' B) := hshift hB
      have hind : (fun y : E ↦ B.indicator (fun _ ↦ (1 : ℝ)) (a.2 + b n j • y)) =
          ((fun y : E ↦ a.2 + b n j • y) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
        funext y
        by_cases hy : a.2 + b n j • y ∈ B
        · simp [Set.indicator_of_mem, hy]
        · simp [Set.indicator_of_notMem, hy]
      rw [hind, integral_indicator_const (1 : ℝ) hpre, smul_eq_mul, mul_one,
        measureReal_def, measureReal_def, kdeKernelComponent_def, Measure.map_apply hshift hB]
    have hfac2 : ∫ m, fM m ∂(P.map (M n)) = (n : ℝ)⁻¹ := by
      rw [integral_map (hM_meas n).aemeasurable (measurable_of_countable fM).aestronglyMeasurable]
      have hind : (fun ω ↦ fM (M n ω)) =
          {ω' : Ω | parentIdx n (M n ω') = j}.indicator (fun _ ↦ (1 : ℝ)) := by
        funext ω
        simp [fM, Set.indicator_apply]
      rw [hind]
      exact integral_indicator_parentIdx_eq (hM_meas n) hj (hM_law n hn)
    rw [hfac1, hfac2]
    ring
  have houter_meas : Measurable
      (fun a : ℝ × E ↦ a.1 * ((n : ℝ)⁻¹ * (kdeKernelComponent K a.2 (b n j)).real B)) :=
    measurable_fst.mul
      (measurable_const.mul
        ((measurable_kdeKernelComponent_real K (b n j) hB).comp measurable_snd))
  have hlhs : ∫ ω in s,
      fM (M n ω) * B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω) ∂P =
      ∫ ω, Φ (U ω, V ω) ∂P := by
    rw [← integral_indicator hsΩ]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    by_cases hω : ω ∈ s
    · simp [Φ, U, V, Set.indicator_of_mem hω]
    · simp [Φ, U, V, Set.indicator_of_notMem hω]
  have hrhs : ∫ ω in s,
      (n : ℝ)⁻¹ * (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B ∂P =
      ∫ ω, (U ω).1 * ((n : ℝ)⁻¹ * (kdeKernelComponent K (U ω).2 (b n j)).real B) ∂P := by
    rw [← integral_indicator hsΩ]
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    by_cases hω : ω ∈ s
    · simp [U, Set.indicator_of_mem hω]
    · simp [U, Set.indicator_of_notMem hω]
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map V) :=
    (Measure.isProbabilityMeasure_map_iff hV_meas.aemeasurable).mpr inferInstance
  calc ∫ ω in s,
        fM (M n ω) * B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω) ∂P
      = ∫ ω, Φ (U ω, V ω) ∂P := hlhs
    _ = ∫ p, Φ p ∂(P.map (fun ω ↦ (U ω, V ω))) :=
        (integral_map (hU_meas.prodMk hV_meas).aemeasurable hΦ_meas.aestronglyMeasurable).symm
    _ = ∫ p, Φ p ∂((P.map U).prod (P.map V)) := by rw [hUV_map]
    _ = ∫ a, (∫ q, Φ (a, q) ∂(P.map V)) ∂(P.map U) := integral_prod Φ hΦ_int
    _ = ∫ a, a.1 * ((n : ℝ)⁻¹ * (kdeKernelComponent K a.2 (b n j)).real B) ∂(P.map U) :=
        integral_congr_ae (ae_of_all _ h_inner)
    _ = ∫ ω, (U ω).1 * ((n : ℝ)⁻¹ * (kdeKernelComponent K (U ω).2 (b n j)).real B) ∂P :=
        integral_map hU_meas.aemeasurable houter_meas.aestronglyMeasurable
    _ = ∫ ω in s,
        (n : ℝ)⁻¹ * (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B ∂P := hrhs.symm

/-- General conditional probability formula for a generative `treeProcess b Y M`:
conditioning the step-$(n+1)$ event indicator $1_B(Z_{n+1})$ on `processSigma Y M n` yields the
uniform mixture of shifted-rescaled kernel components
$\frac{1}{n} \sum_{j=1}^n K((B - Z_j) / b(n, j))$ almost surely. -/
theorem condExp_indicator_treeProcess_succ_processSigma
    (K : Measure E) [IsProbabilityMeasure K]
    (b : ℕ → ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n : ℕ} (hn : 1 ≤ n) {B : Set E} (hB : MeasurableSet B) :
    P[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M (n + 1) ω) |
        processSigma Y M n] =ᵐ[P]
      fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Icc 1 n,
        (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B := by
  have hm : processSigma Y M n ≤ mΩ := processSigma_le hY_meas hM_meas n
  have hZ_succ_meas : Measurable (treeProcess b Y M (n + 1)) :=
    (stronglyMeasurable_treeProcess_processSigma b Y M le_rfl).measurable.mono
      (processSigma_le hY_meas hM_meas (n + 1)) le_rfl
  have hf_int : Integrable
      (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M (n + 1) ω)) P :=
    Integrable.of_bound ((measurable_const.indicator hB).comp hZ_succ_meas).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ norm_indicator_one_le B _)
  have hg_smeas : StronglyMeasurable[processSigma Y M n]
      (fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Icc 1 n,
        (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B) :=
    (stronglyMeasurable_average_kdeKernelComponent_real_dataHistorySigma
      K b (treeProcess b Y M) hB).mono
      (dataHistorySigma_treeProcess_le_processSigma b Y M n)
  have hg_int : Integrable
      (fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Icc 1 n,
        (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B) P := by
    refine Integrable.of_bound (hg_smeas.mono hm).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    have hnonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ j ∈ Icc 1 n,
        (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    rw [Real.norm_of_nonneg hnonneg]
    have hsum_le : ∑ j ∈ Icc 1 n,
        (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B ≤ (n : ℝ) := by
      calc ∑ j ∈ Icc 1 n, (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B
          ≤ ∑ _j ∈ Icc 1 n, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ probMeasureReal_le_one _ B
        _ = (n : ℝ) := by simp [Nat.card_Icc]
    calc (n : ℝ)⁻¹ * ∑ j ∈ Icc 1 n,
          (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B
        ≤ (n : ℝ)⁻¹ * (n : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun s _ _ ↦ hg_int.integrableOn) ?_ hg_smeas.aestronglyMeasurable).symm
  intro s hs _
  have hterm_int_rhs : ∀ j ∈ Icc 1 n,
      IntegrableOn
        (fun ω ↦ (n : ℝ)⁻¹ * (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B)
        s P := by
    intro j hj
    have hj_le : j ≤ n := (mem_Icc.mp hj).2
    have hmeas_j : Measurable
        (fun ω ↦ (n : ℝ)⁻¹ * (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B) :=
      measurable_const.mul
        ((measurable_kdeKernelComponent_real K (b n j) hB).comp
          ((stronglyMeasurable_treeProcess_processSigma b Y M hj_le).measurable.mono hm le_rfl))
    refine (Integrable.of_bound hmeas_j.aestronglyMeasurable ((n : ℝ)⁻¹)
      (ae_of_all P fun ω ↦ ?_)).integrableOn
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
    calc (n : ℝ)⁻¹ * (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B
        ≤ (n : ℝ)⁻¹ * 1 := by gcongr; exact probMeasureReal_le_one _ B
      _ = (n : ℝ)⁻¹ := mul_one _
  have hterm_int_lhs : ∀ j ∈ Icc 1 n,
      IntegrableOn
        (fun ω ↦ {m : ℕ | parentIdx n m = j}.indicator (fun _ ↦ (1 : ℝ)) (M n ω) *
          B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω))
        s P := by
    intro j hj
    have hj_le : j ≤ n := (mem_Icc.mp hj).2
    have hZ_j : Measurable (treeProcess b Y M j) :=
      (stronglyMeasurable_treeProcess_processSigma b Y M hj_le).measurable.mono hm le_rfl
    have h1 : Measurable
        (fun ω ↦ {m : ℕ | parentIdx n m = j}.indicator (fun _ ↦ (1 : ℝ)) (M n ω)) :=
      (measurable_of_countable
        (fun m : ℕ ↦ {m' : ℕ | parentIdx n m' = j}.indicator (fun _ ↦ (1 : ℝ)) m)).comp
        (hM_meas n)
    have h2 : Measurable
        (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω)) :=
      (measurable_const.indicator hB).comp (hZ_j.add ((hY_meas n).const_smul (b n j)))
    refine (Integrable.of_bound (h1.mul h2).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ ?_)).integrableOn
    rw [Pi.mul_apply, norm_mul]
    calc ‖{m : ℕ | parentIdx n m = j}.indicator (fun _ ↦ (1 : ℝ)) (M n ω)‖ *
          ‖B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω)‖
        ≤ 1 * 1 := by
          gcongr
          · exact norm_indicator_one_le _ _
          · exact norm_indicator_one_le _ _
      _ = 1 := one_mul 1
  have hfun_rhs :
      (fun ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ Icc 1 n,
        (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B) =
      fun ω ↦ ∑ j ∈ Icc 1 n,
        (n : ℝ)⁻¹ * (kdeKernelComponent K (treeProcess b Y M j ω) (b n j)).real B := by
    funext ω
    exact Finset.mul_sum (Icc 1 n) _ _
  have hfun_lhs :
      (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M (n + 1) ω)) =
      fun ω ↦ ∑ j ∈ Icc 1 n,
        {m : ℕ | parentIdx n m = j}.indicator (fun _ ↦ (1 : ℝ)) (M n ω) *
          B.indicator (fun _ ↦ (1 : ℝ)) (treeProcess b Y M j ω + b n j • Y n ω) := by
    funext ω
    exact indicator_treeProcess_succ_eq_sum b Y M hn B ω
  rw [hfun_rhs, hfun_lhs, integral_finsetSum (Icc 1 n) hterm_int_rhs,
    integral_finsetSum (Icc 1 n) hterm_int_lhs]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact (setIntegral_parent_term K b hY_meas hM_meas hY_indep hM_indep hYM_indep
    hY_law hM_law hn hj hB hs).symm

/-- Conditional probability identity for the KDE process with respect to the noise filtration
$\mathcal{F}_n$: $\mathbb{P}(X_{n+1} \in B \mid \mathcal{F}_n) = P_n(B)$ almost surely. -/
theorem condExp_indicator_kdeProcess_succ_processSigma
    (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n : ℕ} (hn : 1 ≤ n) {B : Set E} (hB : MeasurableSet B) :
    P[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (kdeProcess h Y M (n + 1) ω) |
        processSigma Y M n] =ᵐ[P]
      fun ω ↦ (kdePredMeasure K h (kdeProcess h Y M) n ω).real B := by
  filter_upwards [condExp_indicator_treeProcess_succ_processSigma K (fun m _ ↦ h m)
    hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law hn hB] with ω hω
  rw [kdePredMeasure_real_of_one_le K h (kdeProcess h Y M) hn ω B]
  simp_rw [kdeProcess_def] at hω ⊢
  exact hω

/-- Conditional probability identity for the KDE process with respect to the data-history
σ-algebra $\sigma(X_1, \ldots, X_n)$:
$\mathbb{P}(X_{n+1} \in B \mid X_{1:n}) = P_n(B)$ almost surely. -/
theorem condExp_indicator_kdeProcess_succ_dataHistorySigma
    (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n : ℕ} (hn : 1 ≤ n) {B : Set E} (hB : MeasurableSet B) :
    P[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (kdeProcess h Y M (n + 1) ω) |
        dataHistorySigma (kdeProcess h Y M) n] =ᵐ[P]
      fun ω ↦ (kdePredMeasure K h (kdeProcess h Y M) n ω).real B := by
  have hm₁₂ : dataHistorySigma (kdeProcess h Y M) n ≤ processSigma Y M n :=
    dataHistorySigma_kdeProcess_le_processSigma h Y M n
  have hm₂ : processSigma Y M n ≤ mΩ := processSigma_le hY_meas hM_meas n
  have hm₁ : dataHistorySigma (kdeProcess h Y M) n ≤ mΩ := hm₁₂.trans hm₂
  have hg_smeas : StronglyMeasurable[dataHistorySigma (kdeProcess h Y M) n]
      (fun ω ↦ (kdePredMeasure K h (kdeProcess h Y M) n ω).real B) :=
    stronglyMeasurable_kdePredMeasure_real_dataHistorySigma K h (kdeProcess h Y M) hn hB
  have hg_int : Integrable (fun ω ↦ (kdePredMeasure K h (kdeProcess h Y M) n ω).real B) P :=
    Integrable.of_bound (hg_smeas.mono hm₁).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact probMeasureReal_le_one _ B)
  have hstep1 := condExp_condExp_of_le hm₁₂ hm₂
    (μ := P) (f := fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (kdeProcess h Y M (n + 1) ω))
  have hstep2 := condExp_congr_ae
    (condExp_indicator_kdeProcess_succ_processSigma K h
      hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law hn hB)
    (m := dataHistorySigma (kdeProcess h Y M) n)
  have hstep3 : P[fun ω ↦ (kdePredMeasure K h (kdeProcess h Y M) n ω).real B |
      dataHistorySigma (kdeProcess h Y M) n] =
      fun ω ↦ (kdePredMeasure K h (kdeProcess h Y M) n ω).real B :=
    condExp_of_stronglyMeasurable hm₁ hg_smeas hg_int
  exact hstep1.symm.trans (hstep2.trans (EventuallyEq.of_eq hstep3))

/-- Conditional probability identity for the recursive kernel process with respect to the noise
filtration $\mathcal{F}_n$:
$\mathbb{P}(\tilde{X}_{n+1} \in B \mid \mathcal{F}_n) = \tilde{P}_n(B)$ almost surely. -/
theorem condExp_indicator_recursiveProcess_succ_processSigma
    (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n : ℕ} (hn : 1 ≤ n) {B : Set E} (hB : MeasurableSet B) :
    P[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (recursiveProcess h Y M (n + 1) ω) |
        processSigma Y M n] =ᵐ[P]
      fun ω ↦ (recursivePredMeasure K h (recursiveProcess h Y M) n ω).real B := by
  filter_upwards [condExp_indicator_treeProcess_succ_processSigma K (fun _ p ↦ h p)
    hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law hn hB] with ω hω
  rw [recursivePredMeasure_real_of_one_le K h (recursiveProcess h Y M) hn ω B]
  simp_rw [recursiveProcess_def] at hω ⊢
  exact hω

/-- Conditional probability identity for the recursive kernel process with respect to the
data-history σ-algebra $\sigma(\tilde{X}_1, \ldots, \tilde{X}_n)$:
$\mathbb{P}(\tilde{X}_{n+1} \in B \mid \tilde{X}_{1:n}) = \tilde{P}_n(B)$ almost surely. -/
theorem condExp_indicator_recursiveProcess_succ_dataHistorySigma
    (K : Measure E) [IsProbabilityMeasure K]
    (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n : ℕ} (hn : 1 ≤ n) {B : Set E} (hB : MeasurableSet B) :
    P[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (recursiveProcess h Y M (n + 1) ω) |
        dataHistorySigma (recursiveProcess h Y M) n] =ᵐ[P]
      fun ω ↦ (recursivePredMeasure K h (recursiveProcess h Y M) n ω).real B := by
  have hm₁₂ : dataHistorySigma (recursiveProcess h Y M) n ≤ processSigma Y M n :=
    dataHistorySigma_recursiveProcess_le_processSigma h Y M n
  have hm₂ : processSigma Y M n ≤ mΩ := processSigma_le hY_meas hM_meas n
  have hm₁ : dataHistorySigma (recursiveProcess h Y M) n ≤ mΩ := hm₁₂.trans hm₂
  have hg_smeas : StronglyMeasurable[dataHistorySigma (recursiveProcess h Y M) n]
      (fun ω ↦ (recursivePredMeasure K h (recursiveProcess h Y M) n ω).real B) :=
    stronglyMeasurable_recursivePredMeasure_real_dataHistorySigma
      K h (recursiveProcess h Y M) hn hB
  have hg_int : Integrable
      (fun ω ↦ (recursivePredMeasure K h (recursiveProcess h Y M) n ω).real B) P :=
    Integrable.of_bound (hg_smeas.mono hm₁).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact probMeasureReal_le_one _ B)
  have hstep1 := condExp_condExp_of_le hm₁₂ hm₂
    (μ := P) (f := fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (recursiveProcess h Y M (n + 1) ω))
  have hstep2 := condExp_congr_ae
    (condExp_indicator_recursiveProcess_succ_processSigma K h
      hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law hn hB)
    (m := dataHistorySigma (recursiveProcess h Y M) n)
  have hstep3 : P[fun ω ↦ (recursivePredMeasure K h (recursiveProcess h Y M) n ω).real B |
      dataHistorySigma (recursiveProcess h Y M) n] =
      fun ω ↦ (recursivePredMeasure K h (recursiveProcess h Y M) n ω).real B :=
    condExp_of_stronglyMeasurable hm₁ hg_smeas hg_int
  exact hstep1.symm.trans (hstep2.trans (EventuallyEq.of_eq hstep3))

end ConditionalProbability

/-! ### Section 3: Canonical Probability-Space Realization of Theorem 2 -/

section CanonicalRecursive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Canonical probability-space realization of almost-sure weak convergence for the recursive
kernel predictive process: on the canonical infinite-product probability space, every kernel
probability measure $K$ with finite first moment and bandwidth sequence $0 < h_n \le C n^{-\delta}$
($\delta > 0$, which automatically implies $0 < C$ via $n = 1$) produces recursive predictive
probability measures converging weakly almost surely to a measurable random limiting probability
measure. -/
theorem thm_recursive_conv_canonical
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ)) :
    ∃ P_tilde : CanonicalSpace E → ProbabilityMeasure E,
      Measurable P_tilde ∧
      (∀ᵐ ω ∂(canonicalMeasure K),
        Tendsto (fun n : ℕ ↦
          recursivePredProbMeasure K h (recursiveProcess h canonicalY canonicalM) n ω)
          atTop (𝓝 (P_tilde ω))) ∧
      canonicalMeasure K {ω : CanonicalSpace E |
        Tendsto (fun n : ℕ ↦
          recursivePredProbMeasure K h (recursiveProcess h canonicalY canonicalM) n ω)
          atTop (𝓝 (P_tilde ω))} = 1 :=
  thm_recursive_conv K hδ hh_pos hh_le hK_int
    measurable_canonicalY measurable_canonicalM
    (iIndepFun_canonicalY K) (iIndepFun_canonicalM K) (indepFun_canonicalY_canonicalM K)
    (fun k _ ↦ hasLaw_canonicalY K k)
    (fun _ hk ↦ hasLaw_canonicalM K hk)

end CanonicalRecursive

end Papers.arxiv_2605_14008
