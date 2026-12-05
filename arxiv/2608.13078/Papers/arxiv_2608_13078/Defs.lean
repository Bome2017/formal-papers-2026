module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Dey, I. Cherkaoui, "Deterministic
   Johnson--Lindenstrauss Projections from Pisot $β$-Transformations for Zero-Knowledge Private
   Routing", arXiv:2608.13078 (v1), https://arxiv.org/abs/2608.13078v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.NumberTheory.Pisot.Basic
public import PaperLib.Dynamics.IntervalMap.BetaTransformation
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Construction of Deterministic Pisot $\beta$-Transformation Projections

This module formalizes Section 2 ("Construction") and the core definitions of Section 3
("Theory") of I. Dey and I. Cherkaoui, *Deterministic Johnson--Lindenstrauss Projections from
Pisot $\beta$-Transformations for Zero-Knowledge Private Routing* (`arXiv:2608.13078v1`).

## Main definitions

* `Papers.arxiv_2608_13078.coordMean`: the mean $\bar\mu = \int x \, d\mu(x)$ of the identity
  coordinate observable under a measure $\mu$ on $\mathbb{R}$.
* `Papers.arxiv_2608_13078.coordStdDev`: the standard deviation
  $s_\mu = \sqrt{\mathrm{Var}_\mu(\mathrm{id})}$ of the identity coordinate observable.
* `Papers.arxiv_2608_13078.coordObservable`: the centered, normalized coordinate observable
  $\psi(x) = (x - \bar\mu)/s_\mu$, together with its Parry-measure integrability, positivity of
  variance, zero mean, unit second moment, uniform bound, and bounded variation on $[0, 1)$.
* `Papers.arxiv_2608_13078.autocorrelation`: the lag-$k$ autocorrelation
  $r_k = \int \psi(x)\psi(T^k x)\,d\mu(x)$ from Equation (1).
* `Papers.arxiv_2608_13078.HasSpectralGapDecay`: the spectral-gap correlation decay condition
  $r_0 = 1$ and $|r_k| \le C \theta^k$ from Equation (1).
* `Papers.arxiv_2608_13078.biasBound`: the dimension-free bias bound
  $b(g) = 2 C \theta^g / (1 - \theta^g)$ from Lemma 1.
* `Papers.arxiv_2608_13078.orbitSample`: the gap-$g$ subsampled orbit values
  $z_p(x_0) = \psi(T^{p g} x_0)$.
* `Papers.arxiv_2608_13078.pisotMatrix`: the $m \times d$ deterministic sensing matrix $A(x_0)$
  filled row by row from `orbitSample`.
* `Papers.arxiv_2608_13078.pisotRow`: the $i$-th row $a_i(x_0) \in \mathbb{R}^d$ of $A(x_0)$.
* `Papers.arxiv_2608_13078.rowEnergy`: the single-row squared inner product
  $\langle a_i(x_0), u\rangle^2$.
* `Papers.arxiv_2608_13078.pisotProjectionLinearMap` and
  `Papers.arxiv_2608_13078.pisotProjectionCLM`: the normalized projection
  $\Phi(x_0)(v) = A(x_0)v / \sqrt{m}$ as a linear map and continuous linear map
  $\mathbb{R}^d \toL[\mathbb{R}] \mathbb{R}^m$.
* `Papers.arxiv_2608_13078.sqNormEstimator`: the squared-norm estimator
  $S(u)(x_0) = \frac{1}{m}\sum_{i=1}^m \langle a_i(x_0), u\rangle^2 = \|\Phi(x_0)(u)\|_2^2$
  from Equation (2).
* `Papers.arxiv_2608_13078.HasPairwiseDistortion`: the $(1 \pm \varepsilon)$ squared-distance
  preservation predicate on a finite family of centroids $C = \{c_1, \dots, c_N\}$.
* `Papers.arxiv_2608_13078.minInterCentroidGap` and
  `Papers.arxiv_2608_13078.robustnessRadius`: the minimum inter-centroid distance and
  certifiable robustness radius
  $\rho = \min_{i \ne j}\|\Phi(c_i - c_j)\|_2 / (2\|\Phi\|_{\mathrm{op}})$
  from Proposition 1.
* `Papers.arxiv_2608_13078.fourthCumulant`,
  `Papers.arxiv_2608_13078.HasSummableFourthCumulants`, and
  `Papers.arxiv_2608_13078.HasFourPointDecay`: fourth-order joint cumulant, Wick-plus-cumulant
  covariance identity, and four-point correlation decay hypotheses used in the variance analysis of
  Lemma 2.
-/

public section

namespace Papers.arxiv_2608_13078

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 2: Centered, Normalized Coordinate Observable -/

/-- Mean $\bar\mu = \int x \, d\mu(x)$ of the identity coordinate on $\mathbb{R}$.
Source: Section 2, line 47 of `arXiv:2608.13078v1`. -/
noncomputable def coordMean (μ : Measure ℝ) : ℝ :=
  ∫ x, x ∂μ

lemma coordMean_def (μ : Measure ℝ) : coordMean μ = ∫ x, x ∂μ := by rfl

/-- Standard deviation $s_\mu = \sqrt{\mathrm{Var}_\mu(\mathrm{id})}$ of the identity coordinate
on $\mathbb{R}$.
Source: Section 2, line 47 of `arXiv:2608.13078v1`. -/
noncomputable def coordStdDev (μ : Measure ℝ) : ℝ :=
  Real.sqrt (variance id μ)

lemma coordStdDev_def (μ : Measure ℝ) : coordStdDev μ = Real.sqrt (variance id μ) := by rfl

@[simp]
lemma coordStdDev_nonneg (μ : Measure ℝ) : 0 ≤ coordStdDev μ :=
  Real.sqrt_nonneg _

@[simp]
lemma coordStdDev_sq (μ : Measure ℝ) : coordStdDev μ ^ 2 = variance id μ :=
  Real.sq_sqrt (variance_nonneg id μ)

lemma coordStdDev_pos_iff {μ : Measure ℝ} : 0 < coordStdDev μ ↔ 0 < variance id μ :=
  Real.sqrt_pos

/-- Centered, normalized coordinate observable $\psi(x) = (x - \bar\mu)/s_\mu$.
Source: Section 2, line 47 of `arXiv:2608.13078v1`. -/
noncomputable def coordObservable (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (x - coordMean μ) / coordStdDev μ

lemma coordObservable_def (μ : Measure ℝ) :
    coordObservable μ = fun x ↦ (x - coordMean μ) / coordStdDev μ := by rfl

@[simp]
lemma coordObservable_apply (μ : Measure ℝ) (x : ℝ) :
    coordObservable μ x = (x - coordMean μ) / coordStdDev μ := by rfl

@[fun_prop]
lemma measurable_coordObservable (μ : Measure ℝ) : Measurable (coordObservable μ) := by
  unfold coordObservable
  fun_prop

/-- The centered, normalized coordinate observable $\psi(x) = (x - \bar\mu)/s_\mu$ has mean $0$
under any probability measure $\mu$ with integrable identity coordinate. -/
theorem integral_coordObservable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hid : Integrable (fun x : ℝ ↦ x) μ) :
    ∫ x, coordObservable μ x ∂μ = 0 := by
  have hfun :
      (fun x : ℝ ↦ coordObservable μ x) =
        fun x : ℝ ↦ ((fun y : ℝ ↦ y) x - (fun _ : ℝ ↦ coordMean μ) x) * (coordStdDev μ)⁻¹ := by
    ext x
    rw [coordObservable_apply, div_eq_mul_inv]
  rw [hfun, integral_mul_const, integral_sub hid (integrable_const (coordMean μ)),
    integral_const, probReal_univ, one_smul, show (∫ x, x ∂μ) = coordMean μ by rfl,
    sub_self, zero_mul]

/-- The centered, normalized coordinate observable $\psi(x) = (x - \bar\mu)/s_\mu$ has unit
second moment $\int \psi(x)^2\,d\mu(x) = 1$ whenever $\mathrm{Var}_\mu(\mathrm{id}) > 0$. -/
theorem integral_coordObservable_sq (μ : Measure ℝ)
    (hvar : 0 < variance id μ) :
    ∫ x, coordObservable μ x ^ 2 ∂μ = 1 := by
  have hdiv : (fun x : ℝ ↦ coordObservable μ x ^ 2) =
      fun x : ℝ ↦ (x - coordMean μ) ^ 2 * (variance id μ)⁻¹ := by
    ext x
    rw [coordObservable_apply, div_pow, coordStdDev_sq, div_eq_mul_inv]
  rw [hdiv, integral_mul_const]
  have hint : (∫ x : ℝ, (x - coordMean μ) ^ 2 ∂μ) = variance id μ := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    rfl
  rw [hint, mul_inv_cancel₀ (ne_of_gt hvar)]

/-! ### Section 2: Autocorrelation and Spectral-Gap Decay (Equation 1) -/

/-- Lag-$k$ autocorrelation $r_k := \int \psi(x)\psi(T^k x)\,d\mu(x)$ of an observable
$\psi : \mathbb{R} \to \mathbb{R}$ under a map $T : \mathbb{R} \to \mathbb{R}$ and measure $\mu$.
Source: Equation (1), lines 48--50 of `arXiv:2608.13078v1`. -/
noncomputable def autocorrelation (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x, ψ x * ψ ((T^[k]) x) ∂μ

lemma autocorrelation_def (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    autocorrelation T μ ψ k = ∫ x, ψ x * ψ ((T^[k]) x) ∂μ := by rfl

@[simp]
lemma autocorrelation_zero (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ) :
    autocorrelation T μ ψ 0 = ∫ x, ψ x ^ 2 ∂μ := by
  simp [autocorrelation, sq]

private lemma measurePreserving_integral_comp {T : ℝ → ℝ} {μ : Measure ℝ}
    (hT : MeasurePreserving T μ μ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f (T x) ∂μ) = ∫ y, f y ∂μ := by
  have hmap := hT.map_eq
  have hint := integral_map hT.measurable.aemeasurable
    (by rw [hmap]; exact hf.aestronglyMeasurable : AEStronglyMeasurable f (μ.map T))
  simpa [hmap] using hint.symm

/-- By stationarity (`MeasurePreserving T μ μ`), the two-point correlation at orbit steps $a$ and
$b$ depends only on the lag $|a - b|$.
Source: Section 3, proof of Lemma 1, line 64 of `arXiv:2608.13078v1`. -/
theorem integral_iterate_mul_eq_autocorrelation {T : ℝ → ℝ} {μ : Measure ℝ}
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ) (a b : ℕ) :
    (∫ x, ψ ((T^[a]) x) * ψ ((T^[b]) x) ∂μ) =
      autocorrelation T μ ψ (Int.natAbs ((a : ℤ) - (b : ℤ))) := by
  rcases le_total a b with hab | hba
  · have hdiff : Int.natAbs ((a : ℤ) - (b : ℤ)) = b - a := by omega
    rw [hdiff, autocorrelation_def]
    let f : ℝ → ℝ := fun y ↦ ψ y * ψ ((T^[b - a]) y)
    have hf : Measurable f := hψ.mul (hψ.comp (hT.iterate (b - a)).measurable)
    have hfun :
        (fun x ↦ ψ ((T^[a]) x) * ψ ((T^[b]) x)) = fun x ↦ f ((T^[a]) x) := by
      ext x
      dsimp [f]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
    rw [hfun]
    exact measurePreserving_integral_comp (hT.iterate a) hf
  · have hdiff : Int.natAbs ((a : ℤ) - (b : ℤ)) = a - b := by omega
    rw [hdiff, autocorrelation_def]
    let f : ℝ → ℝ := fun y ↦ ψ y * ψ ((T^[a - b]) y)
    have hf : Measurable f := hψ.mul (hψ.comp (hT.iterate (a - b)).measurable)
    have hfun :
        (fun x ↦ ψ ((T^[a]) x) * ψ ((T^[b]) x)) = fun x ↦ f ((T^[b]) x) := by
      ext x
      dsimp [f]
      rw [mul_comm, ← Function.iterate_add_apply, Nat.sub_add_cancel hba]
    rw [hfun]
    exact measurePreserving_integral_comp (hT.iterate b) hf

/-- Spectral-gap geometric autocorrelation decay from Equation (1):
$r_0 = 1$ and $|r_k| \le C \theta^k$ for all $k \in \mathbb{N}$, with $C \ge 0$ and
$\theta \in [0, 1)$.
Source: Equation (1), lines 48--50 of `arXiv:2608.13078v1`. -/
structure HasSpectralGapDecay (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ)
    (C θ : ℝ) : Prop where
  nonneg_C : 0 ≤ C
  nonneg_θ : 0 ≤ θ
  θ_lt_one : θ < 1
  autocorrelation_zero_eq_one : autocorrelation T μ ψ 0 = 1
  abs_autocorrelation_le : ∀ k : ℕ, |autocorrelation T μ ψ k| ≤ C * θ ^ k

/-- Dimension-free bias bound $b(g) := 2 C \theta^g / (1 - \theta^g)$ from Lemma 1.
Source: Lemma 1, line 61 of `arXiv:2608.13078v1`. -/
noncomputable def biasBound (C θ : ℝ) (g : ℕ) : ℝ :=
  2 * C * θ ^ g / (1 - θ ^ g)

lemma biasBound_def (C θ : ℝ) (g : ℕ) :
    biasBound C θ g = 2 * C * θ ^ g / (1 - θ ^ g) := by rfl

lemma biasBound_nonneg {C θ : ℝ} {g : ℕ} (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hg : 1 ≤ g) :
    0 ≤ biasBound C θ g := by
  unfold biasBound
  have hpow : θ ^ g < 1 := pow_lt_one₀ hθ0 hθ1 (by omega)
  positivity

/-! ### Section 2: Orbit Samples, Pisot Matrix, Embedding, and Squared-Norm Estimator -/

/-- Gap-$g$ subsampled orbit values $z_p(x_0) = \psi(T^{p g} x_0)$.
Source: Section 2, line 51 of `arXiv:2608.13078v1`. -/
def orbitSample (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g p : ℕ) (x₀ : ℝ) : ℝ :=
  ψ ((T^[p * g]) x₀)

lemma orbitSample_def (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g p : ℕ) (x₀ : ℝ) :
    orbitSample T ψ g p x₀ = ψ ((T^[p * g]) x₀) := by rfl

@[simp]
lemma orbitSample_apply (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g p : ℕ) (x₀ : ℝ) :
    orbitSample T ψ g p x₀ = ψ ((T^[p * g]) x₀) := by rfl

lemma orbitSample_zero (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g : ℕ) (x₀ : ℝ) :
    orbitSample T ψ g 0 x₀ = ψ x₀ := by
  simp [orbitSample]

lemma orbitSample_add (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g p q : ℕ) (x₀ : ℝ) :
    orbitSample T ψ g (p + q) x₀ = orbitSample T ψ g p ((T^[q * g]) x₀) := by
  simp [orbitSample, add_mul, Function.iterate_add_apply]

/-- The deterministic $m \times d$ sensing matrix $A(x_0)$ filled row by row from the gap-$g$
orbit samples $z_{(i \cdot d + j)}(x_0) = \psi(T^{(i d + j)g} x_0)$.
Source: Section 2, line 51 of `arXiv:2608.13078v1`. -/
def pisotMatrix (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ) :
    Matrix (Fin m) (Fin d) ℝ :=
  fun i j ↦ orbitSample T ψ g (i.1 * d + j.1) x₀

lemma pisotMatrix_def (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ) :
    pisotMatrix T ψ g m d x₀ = fun i j ↦ orbitSample T ψ g (i.1 * d + j.1) x₀ := by rfl

@[simp]
lemma pisotMatrix_apply (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ)
    (i : Fin m) (j : Fin d) :
    pisotMatrix T ψ g m d x₀ i j = ψ ((T^[(i.1 * d + j.1) * g]) x₀) := by rfl

/-- The $i$-th row vector $a_i(x_0) \in \mathbb{R}^d$ of $A(x_0)$ viewed in
`EuclideanSpace ℝ (Fin d)`.
Source: Section 2, Equation (2), line 53 of `arXiv:2608.13078v1`. -/
def pisotRow (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (pisotMatrix T ψ g m d x₀ i)

lemma pisotRow_def (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ) (i : Fin m) :
    pisotRow T ψ g m d x₀ i = WithLp.toLp 2 (pisotMatrix T ψ g m d x₀ i) := by rfl

@[simp]
lemma pisotRow_apply (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ)
    (i : Fin m) (j : Fin d) :
    pisotRow T ψ g m d x₀ i j = pisotMatrix T ψ g m d x₀ i j := by rfl

lemma inner_pisotRow (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ)
    (i : Fin m) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪pisotRow T ψ g m d x₀ i, u⟫ = ∑ j : Fin d, pisotMatrix T ψ g m d x₀ i j * u j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Single-row squared inner product $Y_i(x_0) := \langle a_i(x_0), u\rangle^2$.
Source: Section 2, Equation (2) and Section 3, Lemma 2, lines 53 and 72
of `arXiv:2608.13078v1`. -/
noncomputable def rowEnergy (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin m) (x₀ : ℝ) : ℝ :=
  ⟪pisotRow T ψ g m d x₀ i, u⟫ ^ 2

lemma rowEnergy_def (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin m) (x₀ : ℝ) :
    rowEnergy T ψ g m d u i x₀ = ⟪pisotRow T ψ g m d x₀ i, u⟫ ^ 2 := by rfl

@[simp]
lemma rowEnergy_apply (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin m) (x₀ : ℝ) :
    rowEnergy T ψ g m d u i x₀ =
      (∑ j : Fin d, pisotMatrix T ψ g m d x₀ i j * u j) ^ 2 := by
  rw [rowEnergy, inner_pisotRow]

lemma rowEnergy_nonneg (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin m) (x₀ : ℝ) :
    0 ≤ rowEnergy T ψ g m d u i x₀ :=
  sq_nonneg _

/-- Row $i$ of `pisotMatrix` is obtained from row $0$ by advancing the seed along $T^{i d g}$. -/
lemma pisotMatrix_eq_shift (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ)
    (i : Fin m) (j : Fin d) :
    pisotMatrix T ψ g m d x₀ i j =
      ψ ((T^[j.1 * g]) ((T^[i.1 * d * g]) x₀)) := by
  simp only [pisotMatrix_apply, ← Function.iterate_add_apply]
  congr 2
  ring

/-- The row energy $\langle a_i(x_0), u\rangle^2$ is the $(i \cdot d \cdot g)$-step iterate of
the initial row energy along $T$. -/
lemma rowEnergy_eq_comp_iterate (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin m) (x₀ : ℝ) :
    rowEnergy T ψ g m d u i x₀ =
      (∑ j : Fin d, ψ ((T^[j.1 * g]) ((T^[i.1 * d * g]) x₀)) * u j) ^ 2 := by
  rw [rowEnergy_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pisotMatrix_eq_shift]

/-- The normalized Pisot Johnson--Lindenstrauss projection
$\Phi(x_0)(v) = A(x_0)v / \sqrt{m}$ as a linear map
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d) \toₗ[\mathbb{R}]
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,m)$.
Source: Section 2, line 51 of `arXiv:2608.13078v1`. -/
noncomputable def pisotProjectionLinearMap (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun v := WithLp.toLp 2 fun i : Fin m ↦
    (1 / Real.sqrt (m : ℝ)) * ∑ j : Fin d, pisotMatrix T ψ g m d x₀ i j * v j
  map_add' v w := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : (∑ j : Fin d, pisotMatrix T ψ g m d x₀ i j * (c * v j)) =
        c * ∑ j : Fin d, pisotMatrix T ψ g m d x₀ i j * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    ring

@[simp]
lemma pisotProjectionLinearMap_apply (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    pisotProjectionLinearMap T ψ g m d x₀ v i =
      (1 / Real.sqrt (m : ℝ)) * ∑ j : Fin d, pisotMatrix T ψ g m d x₀ i j * v j := by rfl

/-- The normalized Pisot Johnson--Lindenstrauss projection
$\Phi(x_0)(v) = A(x_0)v / \sqrt{m}$ as a continuous linear map
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d) \toL[\mathbb{R}]
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,m)$.
Source: Section 2, line 51 and Section 3, Proposition 1, line 98 of
`arXiv:2608.13078v1`. -/
noncomputable def pisotProjectionCLM (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (pisotProjectionLinearMap T ψ g m d x₀).toContinuousLinearMap

lemma pisotProjectionCLM_def (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ) :
    pisotProjectionCLM T ψ g m d x₀ =
      (pisotProjectionLinearMap T ψ g m d x₀).toContinuousLinearMap := by rfl

@[simp]
lemma pisotProjectionCLM_apply (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ) (x₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    pisotProjectionCLM T ψ g m d x₀ v i =
      (1 / Real.sqrt (m : ℝ)) * ∑ j : Fin d, pisotMatrix T ψ g m d x₀ i j * v j := by rfl

/-- The squared-norm estimator
$S(u)(x_0) = \frac{1}{m}\sum_{i=1}^m \langle a_i(x_0), u\rangle^2$ from Equation (2).
Source: Section 2, Equation (2), line 53 of `arXiv:2608.13078v1`. -/
noncomputable def sqNormEstimator (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (x₀ : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, rowEnergy T ψ g m d u i x₀

lemma sqNormEstimator_def (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (x₀ : ℝ) :
    sqNormEstimator T ψ g m d u x₀ =
      (1 / (m : ℝ)) * ∑ i : Fin m, rowEnergy T ψ g m d u i x₀ := by rfl

@[simp]
lemma sqNormEstimator_apply (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (x₀ : ℝ) :
    sqNormEstimator T ψ g m d u x₀ =
      (1 / (m : ℝ)) * ∑ i : Fin m, (∑ j : Fin d, pisotMatrix T ψ g m d x₀ i j * u j) ^ 2 := by
  simp [sqNormEstimator]

lemma sqNormEstimator_nonneg (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (x₀ : ℝ) :
    0 ≤ sqNormEstimator T ψ g m d u x₀ := by
  unfold sqNormEstimator
  refine mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ rowEnergy_nonneg _ _ _ _ _ _ _ _)

/-- Equation (2): the squared Euclidean norm $\|\Phi(x_0)(u)\|_2^2$ of the
projected vector equals the squared-norm estimator
$S(u)(x_0) = \frac{1}{m}\sum_{i=1}^m \langle a_i(x_0), u\rangle^2$.
Source: Section 2, Equation (2), line 53 of `arXiv:2608.13078v1`. -/
theorem norm_sq_pisotProjectionCLM_eq_sqNormEstimator (T : ℝ → ℝ) (ψ : ℝ → ℝ)
    (g m d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (x₀ : ℝ) :
    ‖pisotProjectionCLM T ψ g m d x₀ u‖ ^ 2 = sqNormEstimator T ψ g m d u x₀ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [EuclideanSpace.norm_sq_eq, sqNormEstimator]
  · rw [EuclideanSpace.norm_sq_eq, sqNormEstimator_apply]
    have hsqrt : (1 / Real.sqrt (m : ℝ)) ^ 2 = 1 / (m : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pisotProjectionCLM_apply, Real.norm_eq_abs, sq_abs, mul_pow, hsqrt]

lemma sqNormEstimator_neg (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (x₀ : ℝ) :
    sqNormEstimator T ψ g m d (-u) x₀ = sqNormEstimator T ψ g m d u x₀ := by
  rw [← norm_sq_pisotProjectionCLM_eq_sqNormEstimator,
    ← norm_sq_pisotProjectionCLM_eq_sqNormEstimator, map_neg, norm_neg]

lemma sqNormEstimator_smul (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) (x₀ : ℝ) :
    sqNormEstimator T ψ g m d (c • u) x₀ = c ^ 2 * sqNormEstimator T ψ g m d u x₀ := by
  rw [← norm_sq_pisotProjectionCLM_eq_sqNormEstimator,
    ← norm_sq_pisotProjectionCLM_eq_sqNormEstimator, map_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]

/-! ### Section 3: Pairwise Centroid Distortion and Certifiable Robustness Radius -/

/-- The projection $\Phi$ satisfies $(1 \pm \varepsilon)$ squared-distance distortion on all
centroid pairs from $C = \{c_1, \dots, c_N\} \subset \mathbb{R}^d$.
Source: Section 3, Theorem 1 and Proposition 1,
lines 78 and 98 of `arXiv:2608.13078v1`. -/
def HasPairwiseDistortion {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Prop :=
  ∀ i j : Fin N,
    (1 - ε) * ‖c i - c j‖ ^ 2 ≤ ‖Φ (c i - c j)‖ ^ 2 ∧
      ‖Φ (c i - c j)‖ ^ 2 ≤ (1 + ε) * ‖c i - c j‖ ^ 2

lemma hasPairwiseDistortion_def {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    HasPairwiseDistortion Φ c ε =
      ∀ i j : Fin N,
        (1 - ε) * ‖c i - c j‖ ^ 2 ≤ ‖Φ (c i - c j)‖ ^ 2 ∧
          ‖Φ (c i - c j)‖ ^ 2 ≤ (1 + ε) * ‖c i - c j‖ ^ 2 := by rfl

@[simp]
lemma hasPairwiseDistortion_iff {d m N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {c : Fin N → EuclideanSpace ℝ (Fin d)} {ε : ℝ} :
    HasPairwiseDistortion Φ c ε ↔
      ∀ i j : Fin N,
        (1 - ε) * ‖c i - c j‖ ^ 2 ≤ ‖Φ (c i - c j)‖ ^ 2 ∧
          ‖Φ (c i - c j)‖ ^ 2 ≤ (1 + ε) * ‖c i - c j‖ ^ 2 := by rfl

/-- Normalized unit difference vector $(c_i - c_j) / \|c_i - c_j\|_2$ between two centroids. -/
noncomputable def unitDiff {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖u - v‖⁻¹ • (u - v)

lemma unitDiff_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    unitDiff u v = ‖u - v‖⁻¹ • (u - v) := by rfl

lemma norm_unitDiff {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)} (huv : u ≠ v) :
    ‖unitDiff u v‖ = 1 := by
  have hnorm : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv)
  rw [unitDiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]

/-- Off-diagonal index pairs
$\{(i, j) \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N \mid i \ne j\}$. -/
def offDiagCentroidPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≠ p.2

@[simp]
lemma mem_offDiagCentroidPairs {N : ℕ} {p : Fin N × Fin N} :
    p ∈ offDiagCentroidPairs N ↔ p.1 ≠ p.2 := by
  simp [offDiagCentroidPairs]

lemma offDiagCentroidPairs_nonempty {N : ℕ} (hN : 2 ≤ N) :
    (offDiagCentroidPairs N).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [offDiagCentroidPairs]

/-- Strictly ordered centroid index pairs
$\{(i, j) \in \mathrm{Fin}\,N \times \mathrm{Fin}\,N \mid i < j\}$,
of cardinality $\binom{N}{2}$. -/
def upperCentroidPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2

@[simp]
lemma mem_upperCentroidPairs {N : ℕ} {p : Fin N × Fin N} :
    p ∈ upperCentroidPairs N ↔ p.1 < p.2 := by
  simp [upperCentroidPairs]

/-- The number of strictly ordered centroid pairs $(i, j)$ with $i < j$ is at most $N^2 / 2$.
Source: Section 3, proof of Theorem 1, line 82 of `arXiv:2608.13078v1`. -/
lemma two_mul_card_upperCentroidPairs_le (N : ℕ) :
    2 * (upperCentroidPairs N).card ≤ N ^ 2 := by
  let swapPair : Fin N × Fin N ↪ Fin N × Fin N :=
    ⟨Prod.swap, Prod.swap_injective⟩
  have hdisj : Disjoint (upperCentroidPairs N) ((upperCentroidPairs N).map swapPair) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [mem_upperCentroidPairs] at hp1
    rw [Finset.mem_map] at hp2
    rcases hp2 with ⟨q, hq, hqp⟩
    rw [mem_upperCentroidPairs] at hq
    have h1 : q.2 = p.1 := congrArg Prod.fst hqp
    have h2 : q.1 = p.2 := congrArg Prod.snd hqp
    exact lt_asymm hp1 (by simpa [h1, h2] using hq)
  have hsub : upperCentroidPairs N ∪ (upperCentroidPairs N).map swapPair ⊆ Finset.univ :=
    Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin] at hcard
  linarith

/-- Minimum pairwise distance $\min_{i \ne j}\|c_i - c_j\|_2$ among a finite family of points
$c : \mathrm{Fin}\,N \to E$ (returning $0$ when $N < 2$).
Source: Section 3, Proposition 1, lines 99--100 of `arXiv:2608.13078v1`. -/
noncomputable def minInterCentroidGap {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (c : Fin N → E) : ℝ :=
  if h : (offDiagCentroidPairs N).Nonempty then
    (offDiagCentroidPairs N).inf' h fun p ↦ ‖c p.1 - c p.2‖
  else 0

lemma minInterCentroidGap_def {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (c : Fin N → E) :
    minInterCentroidGap c =
      if h : (offDiagCentroidPairs N).Nonempty then
        (offDiagCentroidPairs N).inf' h fun p ↦ ‖c p.1 - c p.2‖
      else 0 := by rfl

lemma minInterCentroidGap_of_nonempty {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (c : Fin N → E) (h : (offDiagCentroidPairs N).Nonempty) :
    minInterCentroidGap c = (offDiagCentroidPairs N).inf' h fun p ↦ ‖c p.1 - c p.2‖ := by
  simp [minInterCentroidGap, h]

lemma minInterCentroidGap_le_of_ne {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (c : Fin N → E) {i j : Fin N} (hij : i ≠ j) :
    minInterCentroidGap c ≤ ‖c i - c j‖ := by
  have hmem : (i, j) ∈ offDiagCentroidPairs N := mem_offDiagCentroidPairs.mpr hij
  have hne : (offDiagCentroidPairs N).Nonempty := ⟨(i, j), hmem⟩
  rw [minInterCentroidGap_of_nonempty c hne]
  exact Finset.inf'_le (fun p : Fin N × Fin N ↦ ‖c p.1 - c p.2‖) hmem

lemma exists_eq_minInterCentroidGap {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (c : Fin N → E) (hN : 2 ≤ N) :
    ∃ i j : Fin N, i ≠ j ∧ minInterCentroidGap c = ‖c i - c j‖ := by
  have hne := offDiagCentroidPairs_nonempty hN
  rw [minInterCentroidGap_of_nonempty c hne]
  rcases Finset.exists_mem_eq_inf' hne (fun p : Fin N × Fin N ↦ ‖c p.1 - c p.2‖) with
    ⟨⟨i, j⟩, hmem, heq⟩
  exact ⟨i, j, mem_offDiagCentroidPairs.mp hmem, heq⟩

@[simp]
lemma minInterCentroidGap_nonneg {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    (c : Fin N → E) :
    0 ≤ minInterCentroidGap c := by
  unfold minInterCentroidGap
  split_ifs with h
  · exact Finset.le_inf' h _ fun p _ ↦ norm_nonneg _
  · exact le_rfl

lemma minInterCentroidGap_pos {E : Type*} [NormedAddCommGroup E] {N : ℕ}
    {c : Fin N → E} (hN : 2 ≤ N) (hinj : Function.Injective c) :
    0 < minInterCentroidGap c := by
  rcases exists_eq_minInterCentroidGap c hN with ⟨i, j, hij, heq⟩
  rw [heq]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hij))

/-- Certifiable robustness radius
$\rho(\Phi, c) := \min_{i \ne j}\|\Phi(c_i - c_j)\|_2 / (2\|\Phi\|_{\mathrm{op}})$
from Proposition 1.
Source: Section 3, Proposition 1, line 99 of `arXiv:2608.13078v1`. -/
noncomputable def robustnessRadius {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  minInterCentroidGap (Φ ∘ c) / (2 * ‖Φ‖)

lemma robustnessRadius_def {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d)) :
    robustnessRadius Φ c = minInterCentroidGap (Φ ∘ c) / (2 * ‖Φ‖) := by rfl

lemma robustnessRadius_nonneg {d m N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (c : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ robustnessRadius Φ c :=
  div_nonneg (minInterCentroidGap_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))

/-! ### Parry-Measure Properties of the Coordinate Observable -/

/-- The Parry invariant measure for $\beta > 1$ is supported almost everywhere on $[0, 1)$. -/
theorem parryMeasure_ae_mem_Ico {β : ℝ} (hβ : 1 < β) :
    ∀ᵐ x ∂(Dynamics.parryMeasure β), x ∈ Set.Ico (0 : ℝ) 1 := by
  rw [Dynamics.parryMeasure_def,
    ae_withDensity_iff ((Dynamics.antitone_parryDensity hβ).measurable.ennreal_ofReal)]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx _
  exact hx

private lemma integral_parryMeasure_eq {β : ℝ} (hβ : 1 < β) (g : ℝ → ℝ) :
    ∫ x, g x ∂(Dynamics.parryMeasure β) =
      ∫ x in Ico (0 : ℝ) 1, Dynamics.parryDensity β x * g x := by
  rw [Dynamics.parryMeasure_def, integral_withDensity_eq_integral_toReal_smul
    ((Dynamics.antitone_parryDensity hβ).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Dynamics.parryDensity_pos_of_mem_Ico hβ hx).le]

/-- The identity coordinate $x \mapsto x$ is integrable under `Dynamics.parryMeasure β` for every
$\beta > 1$. -/
theorem integrable_id_parryMeasure {β : ℝ} (hβ : 1 < β) :
    Integrable (fun x : ℝ ↦ x) (Dynamics.parryMeasure β) := by
  have : IsProbabilityMeasure (Dynamics.parryMeasure β) :=
    Dynamics.isProbabilityMeasure_parryMeasure hβ
  refine (integrable_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [parryMeasure_ae_mem_Ico hβ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2.le

/-- The mean of the identity coordinate under `Dynamics.parryMeasure β` lies in $[0, 1]$. -/
theorem coordMean_parryMeasure_mem_Icc {β : ℝ} (hβ : 1 < β) :
    coordMean (Dynamics.parryMeasure β) ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (Dynamics.parryMeasure β) :=
    Dynamics.isProbabilityMeasure_parryMeasure hβ
  rw [coordMean_def]
  refine ⟨integral_nonneg_of_ae ((parryMeasure_ae_mem_Ico hβ).mono fun _ hx ↦ hx.1), ?_⟩
  have hle := integral_mono_ae (integrable_id_parryMeasure hβ) (integrable_const (1 : ℝ))
    ((parryMeasure_ae_mem_Ico hβ).mono fun _ hx ↦ hx.2.le)
  simpa [integral_const, probReal_univ] using hle

/-- The identity coordinate has strictly positive variance under `Dynamics.parryMeasure β` for
every $\beta > 1$. -/
theorem variance_id_parryMeasure_pos {β : ℝ} (hβ : 1 < β) :
    0 < variance id (Dynamics.parryMeasure β) := by
  let m : ℝ := coordMean (Dynamics.parryMeasure β)
  have hm : m ∈ Icc (0 : ℝ) 1 := coordMean_parryMeasure_mem_Icc hβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsub : 0 < β - 1 := sub_pos.mpr hβ
  rw [variance_eq_integral measurable_id.aemeasurable]
  have heq : (∫ x, (id x - ∫ y, id y ∂(Dynamics.parryMeasure β)) ^ 2 ∂(Dynamics.parryMeasure β)) =
      ∫ x in Ico (0 : ℝ) 1, Dynamics.parryDensity β x * (x - m) ^ 2 := by
    simpa [m, coordMean_def] using integral_parryMeasure_eq hβ (fun x : ℝ ↦ (x - m) ^ 2)
  rw [heq]
  have hmeas : Measurable (fun x : ℝ ↦ Dynamics.parryDensity β x * (x - m) ^ 2) :=
    (Dynamics.antitone_parryDensity hβ).measurable.mul
      ((measurable_id.sub measurable_const).pow_const 2)
  have hint : IntegrableOn (fun x : ℝ ↦ Dynamics.parryDensity β x * (x - m) ^ 2)
      (Ico (0 : ℝ) 1) volume := by
    refine (integrableOn_const (C := β / (β - 1)) (hs := by simp) (hC := by simp)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    have hpd : 0 ≤ Dynamics.parryDensity β x := (Dynamics.parryDensity_pos_of_mem_Ico hβ hx).le
    have hsq : (x - m) ^ 2 ≤ 1 := by
      have h1 : -1 ≤ x - m := by linarith [hx.1, hm.2]
      have h2 : x - m ≤ 1 := by linarith [hx.2, hm.1]
      nlinarith
    rw [Real.norm_of_nonneg (mul_nonneg hpd (sq_nonneg _))]
    calc Dynamics.parryDensity β x * (x - m) ^ 2
        ≤ Dynamics.parryDensity β x * 1 := mul_le_mul_of_nonneg_left hsq hpd
      _ = Dynamics.parryDensity β x := mul_one _
      _ ≤ β / (β - 1) := Dynamics.parryDensity_le hβ hx.1
  have hnn : 0 ≤ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      fun x : ℝ ↦ Dynamics.parryDensity β x * (x - m) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    exact mul_nonneg (Dynamics.parryDensity_pos_of_mem_Ico hβ hx).le (sq_nonneg _)
  let c : ℝ := (β - 1) / β * (1 / 16)
  have hc_pos : 0 < c := by positivity
  let S : Set ℝ := if m ≤ 1 / 2 then Ico (3 / 4 : ℝ) 1 else Ico (0 : ℝ) (1 / 4)
  have hS_meas : MeasurableSet S := by
    dsimp [S]; split_ifs <;> exact measurableSet_Ico
  have hS_sub : S ⊆ Ico (0 : ℝ) 1 := by
    dsimp [S]; split_ifs <;> intro x hx <;> constructor <;> linarith [hx.1, hx.2]
  have hS_vol : volume.real S = 1 / 4 := by
    dsimp [S]; split_ifs <;> (rw [Real.volume_real_Ico]; norm_num)
  have hS_lb : ∀ x ∈ S, c ≤ Dynamics.parryDensity β x * (x - m) ^ 2 := by
    intro x hx
    have hxI : x ∈ Ico (0 : ℝ) 1 := hS_sub hx
    have hdens : (β - 1) / β ≤ Dynamics.parryDensity β x :=
      Dynamics.le_parryDensity_of_mem_Ico hβ hxI
    have hsq : (1 / 16 : ℝ) ≤ (x - m) ^ 2 := by
      dsimp [S] at hx
      split_ifs at hx with hmhalf
      · have hdiff : (1 / 4 : ℝ) ≤ x - m := by linarith [hx.1]
        nlinarith
      · have hdiff : (1 / 4 : ℝ) ≤ m - x := by linarith [hx.2]
        nlinarith
    exact mul_le_mul hdens hsq (by norm_num) (Dynamics.parryDensity_pos_of_mem_Ico hβ hxI).le
  have hS_fin : volume S < ⊤ := by
    dsimp [S]; split_ifs <;> simp
  have hbound : (1 / 4 : ℝ) * c ≤ ∫ x in Ico (0 : ℝ) 1, Dynamics.parryDensity β x * (x - m) ^ 2 :=
    calc (1 / 4 : ℝ) * c
        = ∫ _ in S, c := by rw [setIntegral_const, hS_vol, smul_eq_mul]
      _ ≤ ∫ x in S, Dynamics.parryDensity β x * (x - m) ^ 2 :=
          setIntegral_mono_on (integrableOn_const hS_fin.ne) (hint.mono_set hS_sub) hS_meas hS_lb
      _ ≤ ∫ x in Ico (0 : ℝ) 1, Dynamics.parryDensity β x * (x - m) ^ 2 :=
          setIntegral_mono_set hint hnn hS_sub.eventuallySubset
  linarith [mul_pos (show (0 : ℝ) < 1 / 4 by norm_num) hc_pos]

/-- The standard deviation of the identity coordinate under `Dynamics.parryMeasure β` is strictly
positive for every $\beta > 1$. -/
theorem coordStdDev_parryMeasure_pos {β : ℝ} (hβ : 1 < β) :
    0 < coordStdDev (Dynamics.parryMeasure β) :=
  coordStdDev_pos_iff.mpr (variance_id_parryMeasure_pos hβ)

/-- The centered, normalized coordinate observable has mean $0$ under `Dynamics.parryMeasure β`
for every $\beta > 1$. -/
theorem integral_coordObservable_parryMeasure {β : ℝ} (hβ : 1 < β) :
    ∫ x, coordObservable (Dynamics.parryMeasure β) x ∂(Dynamics.parryMeasure β) = 0 := by
  have : IsProbabilityMeasure (Dynamics.parryMeasure β) :=
    Dynamics.isProbabilityMeasure_parryMeasure hβ
  exact integral_coordObservable (Dynamics.parryMeasure β) (integrable_id_parryMeasure hβ)

/-- The centered, normalized coordinate observable has unit second moment under
`Dynamics.parryMeasure β` for every $\beta > 1$. -/
theorem integral_coordObservable_sq_parryMeasure {β : ℝ} (hβ : 1 < β) :
    ∫ x, coordObservable (Dynamics.parryMeasure β) x ^ 2 ∂(Dynamics.parryMeasure β) = 1 :=
  integral_coordObservable_sq (Dynamics.parryMeasure β) (variance_id_parryMeasure_pos hβ)

/-- Pointwise bound on `[0, 1)` for `coordObservable (Dynamics.parryMeasure β)`. -/
theorem abs_coordObservable_parryMeasure_le {β : ℝ} (hβ : 1 < β) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    |coordObservable (Dynamics.parryMeasure β) x| ≤ 1 / coordStdDev (Dynamics.parryMeasure β) := by
  have hm := coordMean_parryMeasure_mem_Icc hβ
  have hs : 0 < coordStdDev (Dynamics.parryMeasure β) := coordStdDev_parryMeasure_pos hβ
  rw [coordObservable_apply, abs_div, abs_of_pos hs]
  refine div_le_div_of_nonneg_right ?_ hs.le
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hm.1, hm.2]

/-- Almost-everywhere uniform bound for `coordObservable (Dynamics.parryMeasure β)`. -/
theorem ae_abs_coordObservable_parryMeasure_le {β : ℝ} (hβ : 1 < β) :
    ∀ᵐ x ∂(Dynamics.parryMeasure β),
      |coordObservable (Dynamics.parryMeasure β) x| ≤
        1 / coordStdDev (Dynamics.parryMeasure β) :=
  (parryMeasure_ae_mem_Ico hβ).mono fun _ hx ↦ abs_coordObservable_parryMeasure_le hβ hx

/-- For every $\beta > 1$, `coordObservable (Dynamics.parryMeasure β)` has bounded variation on
$[0, 1)$. -/
theorem boundedVariationOn_coordObservable_parryMeasure {β : ℝ} (hβ : 1 < β) :
    BoundedVariationOn (coordObservable (Dynamics.parryMeasure β)) (Set.Ico (0 : ℝ) 1) := by
  have hs : 0 < coordStdDev (Dynamics.parryMeasure β) := coordStdDev_parryMeasure_pos hβ
  have hmono : MonotoneOn (coordObservable (Dynamics.parryMeasure β)) (Ico (0 : ℝ) 1) := by
    intro x _ y _ hxy
    rw [coordObservable_apply, coordObservable_apply]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hxy _) hs.le
  exact hmono.boundedVariationOn fun _ hx ↦ abs_coordObservable_parryMeasure_le hβ hx

/-! ### Section 3: Fourth-Order Joint Cumulant and Four-Point Correlation Decay -/

/-- Fourth-order joint cumulant $\kappa_4(t_1, t_2, t_3, t_4)$ of the orbit process
$t \mapsto \psi(T^t x)$ for a centered observable $\psi$. -/
noncomputable def fourthCumulant (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ)
    (t₁ t₂ t₃ t₄ : ℕ) : ℝ :=
  (∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x) * ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x) ∂μ) -
    (∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x) ∂μ) * (∫ x, ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x) ∂μ) -
    (∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₃]) x) ∂μ) * (∫ x, ψ ((T^[t₂]) x) * ψ ((T^[t₄]) x) ∂μ) -
    (∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₄]) x) ∂μ) * (∫ x, ψ ((T^[t₂]) x) * ψ ((T^[t₃]) x) ∂μ)

lemma fourthCumulant_def (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ) (t₁ t₂ t₃ t₄ : ℕ) :
    fourthCumulant T μ ψ t₁ t₂ t₃ t₄ =
      (∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x) * ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x) ∂μ) -
        (∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x) ∂μ) * (∫ x, ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x) ∂μ) -
        (∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₃]) x) ∂μ) * (∫ x, ψ ((T^[t₂]) x) * ψ ((T^[t₄]) x) ∂μ) -
        (∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₄]) x) ∂μ) *
          (∫ x, ψ ((T^[t₂]) x) * ψ ((T^[t₃]) x) ∂μ) := by rfl

lemma fourthCumulant_swap_12 (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ) (t₁ t₂ t₃ t₄ : ℕ) :
    fourthCumulant T μ ψ t₂ t₁ t₃ t₄ = fourthCumulant T μ ψ t₁ t₂ t₃ t₄ := by
  simp only [fourthCumulant_def]
  have h4 : (∫ x, ψ ((T^[t₂]) x) * ψ ((T^[t₁]) x) * ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x) ∂μ) =
      ∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x) * ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have h12 : (∫ x, ψ ((T^[t₂]) x) * ψ ((T^[t₁]) x) ∂μ) =
      ∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [h4, h12]
  ring

lemma fourthCumulant_swap_23 (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ) (t₁ t₂ t₃ t₄ : ℕ) :
    fourthCumulant T μ ψ t₁ t₃ t₂ t₄ = fourthCumulant T μ ψ t₁ t₂ t₃ t₄ := by
  simp only [fourthCumulant_def]
  have h4 : (∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₃]) x) * ψ ((T^[t₂]) x) * ψ ((T^[t₄]) x) ∂μ) =
      ∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x) * ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have h23 : (∫ x, ψ ((T^[t₃]) x) * ψ ((T^[t₂]) x) ∂μ) =
      ∫ x, ψ ((T^[t₂]) x) * ψ ((T^[t₃]) x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [h4, h23]
  ring

lemma fourthCumulant_swap_34 (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ) (t₁ t₂ t₃ t₄ : ℕ) :
    fourthCumulant T μ ψ t₁ t₂ t₄ t₃ = fourthCumulant T μ ψ t₁ t₂ t₃ t₄ := by
  simp only [fourthCumulant_def]
  have h4 : (∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x) * ψ ((T^[t₄]) x) * ψ ((T^[t₃]) x) ∂μ) =
      ∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x) * ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have h34 : (∫ x, ψ ((T^[t₄]) x) * ψ ((T^[t₃]) x) ∂μ) =
      ∫ x, ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [h4, h34]
  ring

lemma fourthCumulant_swap_13 (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ) (t₁ t₂ t₃ t₄ : ℕ) :
    fourthCumulant T μ ψ t₃ t₂ t₁ t₄ = fourthCumulant T μ ψ t₁ t₂ t₃ t₄ := by
  rw [← fourthCumulant_swap_12, ← fourthCumulant_swap_23, fourthCumulant_swap_12]

lemma fourthCumulant_swap_14 (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ) (t₁ t₂ t₃ t₄ : ℕ) :
    fourthCumulant T μ ψ t₄ t₂ t₃ t₁ = fourthCumulant T μ ψ t₁ t₂ t₃ t₄ := by
  rw [← fourthCumulant_swap_34, ← fourthCumulant_swap_13, fourthCumulant_swap_34]

/-- Stationarity of the fourth-order joint cumulant under a measure-preserving map `T`. -/
theorem fourthCumulant_add_shift {T : ℝ → ℝ} {μ : Measure ℝ}
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (t₁ t₂ t₃ t₄ s : ℕ) :
    fourthCumulant T μ ψ (t₁ + s) (t₂ + s) (t₃ + s) (t₄ + s) =
      fourthCumulant T μ ψ t₁ t₂ t₃ t₄ := by
  simp only [fourthCumulant_def]
  have hpair (a b : ℕ) :
      (∫ x, ψ ((T^[a + s]) x) * ψ ((T^[b + s]) x) ∂μ) =
        ∫ x, ψ ((T^[a]) x) * ψ ((T^[b]) x) ∂μ := by
    let f : ℝ → ℝ := fun y ↦ ψ ((T^[a]) y) * ψ ((T^[b]) y)
    have hf : Measurable f :=
      (hψ.comp (hT.iterate a).measurable).mul (hψ.comp (hT.iterate b).measurable)
    have hfun : (fun x ↦ ψ ((T^[a + s]) x) * ψ ((T^[b + s]) x)) = fun x ↦ f ((T^[s]) x) := by
      ext x
      simp only [f, Function.iterate_add_apply]
    rw [hfun]
    exact measurePreserving_integral_comp (hT.iterate s) hf
  have h4 :
      (∫ x, ψ ((T^[t₁ + s]) x) * ψ ((T^[t₂ + s]) x) * ψ ((T^[t₃ + s]) x) *
          ψ ((T^[t₄ + s]) x) ∂μ) =
        ∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x) * ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x) ∂μ := by
    let f : ℝ → ℝ :=
      fun y ↦ ψ ((T^[t₁]) y) * ψ ((T^[t₂]) y) * ψ ((T^[t₃]) y) * ψ ((T^[t₄]) y)
    have hf : Measurable f :=
      (((hψ.comp (hT.iterate t₁).measurable).mul (hψ.comp (hT.iterate t₂).measurable)).mul
        (hψ.comp (hT.iterate t₃).measurable)).mul (hψ.comp (hT.iterate t₄).measurable)
    have hfun :
        (fun x ↦ ψ ((T^[t₁ + s]) x) * ψ ((T^[t₂ + s]) x) * ψ ((T^[t₃ + s]) x) *
            ψ ((T^[t₄ + s]) x)) =
          fun x ↦ f ((T^[s]) x) := by
      ext x
      simp only [f, Function.iterate_add_apply]
    rw [hfun]
    exact measurePreserving_integral_comp (hT.iterate s) hf
  rw [h4, hpair t₁ t₂, hpair t₃ t₄, hpair t₁ t₃, hpair t₂ t₄, hpair t₁ t₄, hpair t₂ t₃]

/-- Wick-plus-cumulant identity decomposing the covariance of two quadratic orbit products into
the two Gaussian pairings plus the fourth-order joint cumulant. -/
theorem covariance_mul_eq_wick_add_fourthCumulant {T : ℝ → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (t₁ t₂ t₃ t₄ : ℕ) :
    covariance (fun x ↦ ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x))
        (fun x ↦ ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x)) μ =
      autocorrelation T μ ψ (Int.natAbs ((t₁ : ℤ) - (t₃ : ℤ))) *
        autocorrelation T μ ψ (Int.natAbs ((t₂ : ℤ) - (t₄ : ℤ))) +
      autocorrelation T μ ψ (Int.natAbs ((t₁ : ℤ) - (t₄ : ℤ))) *
        autocorrelation T μ ψ (Int.natAbs ((t₂ : ℤ) - (t₃ : ℤ))) +
      fourthCumulant T μ ψ t₁ t₂ t₃ t₄ := by
  have hmem (a b : ℕ) : MemLp (fun x ↦ ψ ((T^[a]) x) * ψ ((T^[b]) x)) 2 μ := by
    have hmeas : Measurable fun x ↦ ψ ((T^[a]) x) * ψ ((T^[b]) x) :=
      (hψ.comp (hT.iterate a).measurable).mul (hψ.comp (hT.iterate b).measurable)
    refine MemLp.of_bound hmeas.aestronglyMeasurable (B * B) ?_
    filter_upwards [(hT.iterate a).quasiMeasurePreserving.ae hB,
      (hT.iterate b).quasiMeasurePreserving.ae hB] with x ha hb
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  rw [covariance_eq_sub (hmem t₁ t₂) (hmem t₃ t₄), fourthCumulant_def]
  have hprod :
      (∫ x, ((fun y ↦ ψ ((T^[t₁]) y) * ψ ((T^[t₂]) y)) *
          fun y ↦ ψ ((T^[t₃]) y) * ψ ((T^[t₄]) y)) x ∂μ) =
        ∫ x, ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x) * ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)
  rw [hprod, ← integral_iterate_mul_eq_autocorrelation hT hψ t₁ t₃,
    ← integral_iterate_mul_eq_autocorrelation hT hψ t₂ t₄,
    ← integral_iterate_mul_eq_autocorrelation hT hψ t₁ t₄,
    ← integral_iterate_mul_eq_autocorrelation hT hψ t₂ t₃]
  ring

/-- Uniform $\ell^1$ summability of the fourth-order joint cumulants of `ψ` along orbits of `T`. -/
structure HasSummableFourthCumulants (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ)
    (K₄ : ℝ) : Prop where
  nonneg_K₄ : 0 ≤ K₄
  sum_abs_fourthCumulant_le : ∀ (t₁ : ℕ) (S : Finset ℕ),
    (∑ t₂ ∈ S, ∑ t₃ ∈ S, ∑ t₄ ∈ S, |fourthCumulant T μ ψ t₁ t₂ t₃ t₄|) ≤ K₄

/-- Geometric four-point correlation decay between separated quadratic pairs along orbits of `T`. -/
structure HasFourPointDecay (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ)
    (C₄ θ : ℝ) : Prop where
  nonneg_C₄ : 0 ≤ C₄
  nonneg_θ : 0 ≤ θ
  θ_lt_one : θ < 1
  abs_cov_pair_le : ∀ a b c : ℕ, a ≤ b → b ≤ c →
    |covariance (fun x ↦ ψ x * ψ ((T^[a]) x))
      (fun x ↦ ψ ((T^[b]) x) * ψ ((T^[c]) x)) μ| ≤ C₄ * θ ^ (b - a)

end Papers.arxiv_2608_13078
