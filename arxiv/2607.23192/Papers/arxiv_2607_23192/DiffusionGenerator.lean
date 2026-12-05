module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_23192.DifferentialArrayL2
public import Papers.arxiv_2607_23192.MatrixOperator

import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Continuous and Discrete Diffusion Generators and Optimal Bandwidth Scaling

This module formalizes the integral diffusion operator `P_t`, normalization `d_t`, infinitesimal
generator `L_t` (`def:infinitesimal_generator`), discrete generator `L_t^{dis}` (`discreteinfgen`),
and optimal bandwidth scaling `t = N^{-2/(d+6)}` (`parametroinfinite`, `eq:bandwidth_scaling`,
`algoHCLMatrix`) from Sections 3, 4, and 5 of Alvaro Almeida Gomez and Jorge Duque Franco,
*Data-Driven Diffusion Processes on Differential Forms via the Projected Ambient Connection
Laplacian* (`arXiv:2607.23192`).

## Main declarations

* `Papers.«arxiv-2607.23192».AmbientDiffusion.continuousNormalization`,
  `Papers.«arxiv-2607.23192».AmbientDiffusion.continuousNormalization_pos`,
  `Papers.«arxiv-2607.23192».AmbientDiffusion.continuousDiffusionOp`,
  `Papers.«arxiv-2607.23192».AmbientDiffusion.infinitesimalGenerator`,
  `Papers.«arxiv-2607.23192».AmbientDiffusion.infinitesimalGenerator_const`:
  continuous Gaussian diffusion semigroup `P_t` and infinitesimal generator
  `L_t f(x) = (f(x) - P_t f(x)) / t²`.
* `Papers.«arxiv-2607.23192».AmbientDiffusion.discreteDiffusionOp`,
  `Papers.«arxiv-2607.23192».AmbientDiffusion.discreteInfinitesimalGen`,
  `Papers.«arxiv-2607.23192».AmbientDiffusion.discreteInfinitesimalGen_eq_sum_sub`,
  `Papers.«arxiv-2607.23192».AmbientDiffusion.projectedDiscreteGen_eq_starProjection`:
  discrete diffusion operator `P_t^{dis}`, discrete infinitesimal generator `L_t^{dis}`, and its
  projected form `P_{Λ^k T_{x_i} M} (L_t^{dis} W(x_i))`.
* `Papers.«arxiv-2607.23192».AmbientDiffusion.optimalBandwidth`,
  `Papers.«arxiv-2607.23192».AmbientDiffusion.optimalBandwidth_pos`,
  `Papers.«arxiv-2607.23192».AmbientDiffusion.variance_rate_eq_bias_rate`,
  `Papers.«arxiv-2607.23192».AmbientDiffusion.optimalConnectionLaplacian`:
  asymptotically optimal kernel bandwidth `t = N^{-2/(d+6)}`, exact balance of variance and bias
  error rates `(√N t^{(d+2)/4})^{-1} = t`, and the resulting Algorithm 1 matrix `CL`.

## Source correspondence

* `eq:normalization_function` (`main.tex` lines 531–534): `continuousNormalization`.
* `operadorP` (`main.tex` lines 537–540): `continuousDiffusionOp`.
* `def:infinitesimal_generator` (`main.tex` lines 542–546): `infinitesimalGenerator`.
* `discreteinfgen` (`main.tex` lines 552–561, 846–874): `discreteDiffusionOp`,
  `discreteInfinitesimalGen`, `projectedDiscreteGen_eq_starProjection`.
* `convergencerate`, `parametroinfinite`, `algoHCLMatrix`, `eq:bandwidth_scaling`
  (`main.tex` lines 565–576, 1160–1196, 1354–1362): `optimalBandwidth`,
  `variance_rate_eq_bias_rate`, `optimalConnectionLaplacian`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Module Real Set Topology
open scoped ContDiff ENNReal Manifold RealInnerProductSpace
open Papers.arxiv_2607_23192.DifferentialArray

namespace Papers.arxiv_2607_23192.AmbientDiffusion

/-! ### 1. Continuous diffusion operator `P_t` and infinitesimal generator `L_t` -/

section ContinuousGenerator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The continuous normalization function
`d_t(x) = ∫_M G_t(ι(x), ι(y)) q(y) dVol(y)` (`eq:normalization_function`, `main.tex`
lines 531–534). -/
def continuousNormalization {n : ℕ} (ι : M → EuclideanSpace ℝ (Fin n))
    (q : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  ∫ y, gaussianKernel t (ι x) (ι y) * q y ∂TauCeti.riemannianVolume I M

variable (I) in
/-- Definitional formula for `continuousNormalization`. -/
theorem continuousNormalization_def {n : ℕ} (ι : M → EuclideanSpace ℝ (Fin n))
    (q : M → ℝ) (t : ℝ) (x : M) :
    continuousNormalization I ι q t x =
      ∫ y, gaussianKernel t (ι x) (ι y) * q y ∂TauCeti.riemannianVolume I M :=
  rfl

variable (I) in
/-- On a compact Riemannian manifold with continuous immersion `ι` and strictly positive
continuous density `q`, the normalization `d_t(x)` is strictly positive everywhere. -/
theorem continuousNormalization_pos [CompactSpace M] {n : ℕ}
    {ι : M → EuclideanSpace ℝ (Fin n)} (hι : Continuous ι)
    {q : M → ℝ} (hq_cont : Continuous q) (hq_pos : ∀ y, 0 < q y)
    (t : ℝ) (x : M) :
    0 < continuousNormalization I ι q t x := by
  let g : M → ℝ := fun y ↦ gaussianKernel t (ι x) (ι y) * q y
  have hg_cont : Continuous g := by
    have hker : Continuous (fun y ↦ gaussianKernel t (ι x) (ι y)) := by
      simp_rw [gaussianKernel_def]
      fun_prop
    exact hker.mul hq_cont
  have hg_pos : ∀ y, 0 < g y := fun y ↦ mul_pos (gaussianKernel_pos t (ι x) (ι y)) (hq_pos y)
  have hg_int : Integrable g (TauCeti.riemannianVolume I M) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnonneg : 0 ≤ continuousNormalization I ι q t x :=
    integral_nonneg fun y ↦ (hg_pos y).le
  refine lt_of_le_of_ne hnonneg (Ne.symm fun h0 ↦ ?_)
  rw [continuousNormalization_def,
    integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun y ↦ (hg_pos y).le) hg_int]
    at h0
  have hU_open : IsOpen {y : M | g y ≠ 0} := isOpen_ne_fun hg_cont continuous_const
  have hU_pos : 0 < TauCeti.riemannianVolume I M {y : M | g y ≠ 0} :=
    hU_open.measure_pos (TauCeti.riemannianVolume I M) ⟨x, (hg_pos x).ne'⟩
  have hU_zero : TauCeti.riemannianVolume I M {y : M | g y ≠ 0} = 0 := by
    rwa [Filter.EventuallyEq, ae_iff] at h0
  exact hU_pos.ne' hU_zero

variable (I) in
/-- The diffusion integral operator `P_t f(x) = (1 / d_t(x)) ∫_M G_t(ι(x), ι(y)) f(y) q(y) dVol(y)`
acting on vector-valued maps `f : M → KArray n k` (`operadorP`, `main.tex` lines 537–540). -/
def continuousDiffusionOp {n k : ℕ} (ι : M → EuclideanSpace ℝ (Fin n))
    (q : M → ℝ) (t : ℝ) (f : M → KArray n k) (x : M) : KArray n k :=
  (continuousNormalization I ι q t x)⁻¹ •
    ∫ y, (gaussianKernel t (ι x) (ι y) * q y) • f y ∂TauCeti.riemannianVolume I M

variable (I) in
/-- Definitional formula for `continuousDiffusionOp`. -/
theorem continuousDiffusionOp_def {n k : ℕ} (ι : M → EuclideanSpace ℝ (Fin n))
    (q : M → ℝ) (t : ℝ) (f : M → KArray n k) (x : M) :
    continuousDiffusionOp I ι q t f x =
      (continuousNormalization I ι q t x)⁻¹ •
        ∫ y, (gaussianKernel t (ι x) (ι y) * q y) • f y ∂TauCeti.riemannianVolume I M :=
  rfl

variable (I) in
/-- `continuousDiffusionOp` preserves constant array fields whenever `d_t(x) ≠ 0`. -/
theorem continuousDiffusionOp_const [CompactSpace M] {n k : ℕ}
    {ι : M → EuclideanSpace ℝ (Fin n)} (hι : Continuous ι)
    {q : M → ℝ} (hq_cont : Continuous q) {t : ℝ} {x : M}
    (hd : continuousNormalization I ι q t x ≠ 0) (c : KArray n k) :
    continuousDiffusionOp I ι q t (fun _ ↦ c) x = c := by
  have hg_cont : Continuous (fun y ↦ gaussianKernel t (ι x) (ι y) * q y) := by
    have hker : Continuous (fun y ↦ gaussianKernel t (ι x) (ι y)) := by
      simp_rw [gaussianKernel_def]
      fun_prop
    exact hker.mul hq_cont
  have hg_int : Integrable (fun y ↦ gaussianKernel t (ι x) (ι y) * q y)
      (TauCeti.riemannianVolume I M) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [continuousDiffusionOp_def, integral_smul_const, ← continuousNormalization_def,
    inv_smul_smul₀ hd]

variable (I) in
/-- The **infinitesimal generator** `L_t f(x) := (f(x) - P_t f(x)) / t²`
(`def:infinitesimal_generator`, `main.tex` lines 542–546). -/
def infinitesimalGenerator {n k : ℕ} (ι : M → EuclideanSpace ℝ (Fin n))
    (q : M → ℝ) (t : ℝ) (f : M → KArray n k) (x : M) : KArray n k :=
  (t ^ 2)⁻¹ • (f x - continuousDiffusionOp I ι q t f x)

variable (I) in
/-- Definitional formula for `infinitesimalGenerator`. -/
theorem infinitesimalGenerator_def {n k : ℕ} (ι : M → EuclideanSpace ℝ (Fin n))
    (q : M → ℝ) (t : ℝ) (f : M → KArray n k) (x : M) :
    infinitesimalGenerator I ι q t f x =
      (t ^ 2)⁻¹ • (f x - continuousDiffusionOp I ι q t f x) :=
  rfl

variable (I) in
/-- `infinitesimalGenerator` annihilates constant array fields whenever `d_t(x) ≠ 0`. -/
theorem infinitesimalGenerator_const [CompactSpace M] {n k : ℕ}
    {ι : M → EuclideanSpace ℝ (Fin n)} (hι : Continuous ι)
    {q : M → ℝ} (hq_cont : Continuous q) {t : ℝ} {x : M}
    (hd : continuousNormalization I ι q t x ≠ 0) (c : KArray n k) :
    infinitesimalGenerator I ι q t (fun _ ↦ c) x = 0 := by
  rw [infinitesimalGenerator_def, continuousDiffusionOp_const I hι hq_cont hd c, sub_self,
    smul_zero]

end ContinuousGenerator

/-! ### 2. Discrete diffusion operator `P_t^{dis}` and discrete generator `L_t^{dis}` -/

section DiscreteGenerator

variable {n d k N : ℕ}

/-- The discrete diffusion operator
`P_t^{dis} f(x_i) = (1 / d_t^{dis}(x_i)) ∑_j G_t(x_i, x_j) f(x_j)` (`main.tex` lines 552–556). -/
def discreteDiffusionOp (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (f : Fin N → KArray n k) (i : Fin N) : KArray n k :=
  (discreteDegree x t i)⁻¹ • ∑ j : Fin N, gaussianKernel t (x i) (x j) • f j

/-- Definitional formula for `discreteDiffusionOp`. -/
theorem discreteDiffusionOp_def (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (f : Fin N → KArray n k) (i : Fin N) :
    discreteDiffusionOp x t f i =
      (discreteDegree x t i)⁻¹ • ∑ j : Fin N, gaussianKernel t (x i) (x j) • f j :=
  rfl

/-- The discrete infinitesimal generator
`L_t^{dis} f(x_i) = (f(x_i) - P_t^{dis} f(x_i)) / t²` (`discreteinfgen`, `main.tex`
lines 557–561). -/
def discreteInfinitesimalGen (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (f : Fin N → KArray n k) (i : Fin N) : KArray n k :=
  (t ^ 2)⁻¹ • (f i - discreteDiffusionOp x t f i)

/-- Definitional formula for `discreteInfinitesimalGen`. -/
theorem discreteInfinitesimalGen_def (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (f : Fin N → KArray n k) (i : Fin N) :
    discreteInfinitesimalGen x t f i =
      (t ^ 2)⁻¹ • (f i - discreteDiffusionOp x t f i) :=
  rfl

/-- Difference-sum expansion of the discrete infinitesimal generator (`main.tex` lines 846–853):
`L_t^{dis} W(x_i) = (t² d_t^{dis}(x_i))⁻¹ ∑_j G_t(x_i, x_j) (W(x_i) - W(x_j))`. -/
theorem discreteInfinitesimalGen_eq_sum_sub (x : Fin N → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (W : Fin N → KArray n k) (i : Fin N) :
    discreteInfinitesimalGen x t W i =
      (t ^ 2 * discreteDegree x t i)⁻¹ •
        ∑ j : Fin N, gaussianKernel t (x i) (x j) • (W i - W j) := by
  have hd : discreteDegree x t i ≠ 0 := (discreteDegree_pos x t i).ne'
  rw [discreteInfinitesimalGen_def, discreteDiffusionOp_def, mul_inv, ← smul_smul]
  congr 1
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← discreteDegree_def]
  rw [smul_sub, inv_smul_smul₀ hd]

/-- The projected discrete generator `projectedDiscreteGen x O t W i` equals the orthogonal
projection onto `span ℝ (range (localWedgeBasis O i))` of `discreteInfinitesimalGen x t W i`
(`eqproye1`, `main.tex` lines 864–874). -/
theorem projectedDiscreteGen_eq_starProjection (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (W : Fin N → KArray n k) (i : Fin N) :
    projectedDiscreteGen x O t W i =
      (Submodule.span ℝ (Set.range (localWedgeBasis (k := k) O i))).starProjection
        (discreteInfinitesimalGen x t W i) := by
  rw [projectedDiscreteGen_def, discreteInfinitesimalGen_eq_sum_sub, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (map_smul _ _ _).symm

end DiscreteGenerator

/-! ### 3. Optimal bandwidth scaling `t = N^{-2/(d+6)}` and Algorithm 1 -/

/-- The asymptotically optimal kernel bandwidth parameter `t = N^{-2 / (d + 6)}`
(`parametroinfinite`, `algoHCLMatrix`, `eq:bandwidth_scaling`, `main.tex` lines 571–575,
1174–1177, 1354–1362). -/
def optimalBandwidth (N d : ℕ) : ℝ :=
  (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) + 6))

/-- Definitional formula for `optimalBandwidth`. -/
theorem optimalBandwidth_def (N d : ℕ) :
    optimalBandwidth N d = (N : ℝ) ^ (-(2 : ℝ) / ((d : ℝ) + 6)) :=
  rfl

/-- For every positive sample count `1 ≤ N`, `optimalBandwidth N d` is strictly positive. -/
theorem optimalBandwidth_pos {N : ℕ} (hN : 1 ≤ N) (d : ℕ) :
    0 < optimalBandwidth N d :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

/-- **Variance-bias scaling balance** (`convergencerate` and `parametroinfinite`, `main.tex`
lines 566–575): for `1 ≤ N` and `t = N^{-2/(d+6)}`, the variance rate
`(√N t^{(d+2)/4})^{-1}` matches the bias rate `t`. -/
theorem variance_rate_eq_bias_rate {N : ℕ} (hN : 1 ≤ N) (d : ℕ) :
    (Real.sqrt (N : ℝ) * (optimalBandwidth N d) ^ (((d : ℝ) + 2) / 4))⁻¹ =
      optimalBandwidth N d := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd_ne : (d : ℝ) + 6 ≠ 0 := by positivity
  rw [optimalBandwidth_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le,
    ← Real.rpow_add hN_pos, ← Real.rpow_neg hN_pos.le]
  congr 1
  field_simp [hd_ne]
  ring

/-- Output matrix `CL` of Algorithm 1 (`algoHCLMatrix`, `main.tex` lines 1160–1196) evaluated at
the optimal bandwidth `t = N^{-2/(d+6)}`. -/
def optimalConnectionLaplacian {n d k N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin N × MultiIndex d k) (Fin N × MultiIndex d k) ℝ :=
  connectionLaplacianBlockMatrix x O (optimalBandwidth N d)

/-- Definitional formula for `optimalConnectionLaplacian`. -/
theorem optimalConnectionLaplacian_def {n d k N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin n))
    (O : Fin N → Fin d → EuclideanSpace ℝ (Fin n)) :
    optimalConnectionLaplacian (k := k) x O =
      connectionLaplacianBlockMatrix x O (optimalBandwidth N d) :=
  rfl

end Papers.arxiv_2607_23192.AmbientDiffusion

end
