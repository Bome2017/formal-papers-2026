module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Verma, Riley Chen, Matthias
   Chung, "Latent Twin Operator", arXiv:2609.35531 (v1), https://arxiv.org/abs/2609.35531.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import PaperLib.NumericalAnalysis.Approximation.Kernel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Monoid

/-!
# Core Definitions for the Latent Twin Operator

This module formalizes the geometric domain, kernel-smoothing (SetConv) channels, Latent Twin
Operator surrogate, regularity assumptions, and continuous kernel-smoothing analogues from
Section 2 of Verma, Chen, and Chung, *Latent Twin Operator* (`arXiv:2609.35531v1`).

## Main declarations

* `PeriodicTorus`: the flat $D$-dimensional periodic torus
  $\Omega = \prod_{i=1}^D (\mathbb{R} / L_i \mathbb{Z})$ with Euclidean product metric.
* `torusQuot`, `torusVolume`, `torusTotalVolume`: the canonical covering map from
  $\mathbb{R}^D$, the translation-invariant Lebesgue product measure, and its total volume
  $|\Omega| = \prod_{i=1}^D L_i$.
* `gaussianKernel`, `densityChannel`, `rawSignalChannel`, `normalizedSignalChannel`: the
  Gaussian SetConv kernel $\kappa_\ell$, density channel $\rho_{c_{\mathrm{ctx}}}$, raw signal
  channel $\nu_{c_{\mathrm{ctx}}}$, and normalized signal channel $\hat{u}_{c_{\mathrm{ctx}}}$.
* `samplingOp`, `liftingOp`, `setConvRecon`, `discretizationError`: the context sampling
  operator $P_N$, SetConv reconstruction operator $R_N$, and discretization error
  $\epsilon_{\mathrm{disc}}(N)$.
* `kernelIntegral`, `continuousSmooth`: the continuous kernel integral $\bar{\kappa}(x)$ and
  continuous kernel-smoothed field $\bar{u}_\ell(x)$.
* `latentTwinOperator`, `liftedLatentTwinOperator`: Definition 2.1 (`def:lto`) and lifted LTO.
* `IsC2WithHessianBound`, `HasEqualVolumePartition`: Assumption 2.2 (`assum:reg`).
-/

public section

open MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace Papers.arxiv_2609_35531

/-! ### Periodic torus domain -/

/-- The flat $D$-dimensional periodic torus $\Omega = \prod_{i=1}^D (\mathbb{R} / L_i \mathbb{Z})$
equipped with the Euclidean $L^2$ product distance
$d_\Omega(x, y) = \left(\sum_{i=1}^D d_{\mathbb{R}/L_i\mathbb{Z}}(x_i, y_i)^2\right)^{1/2}$. -/
abbrev PeriodicTorus (D : ℕ) (L : Fin D → ℝ) : Type :=
  PiLp 2 (fun i : Fin D ↦ AddCircle (L i))

/-- The canonical covering projection $\pi : \mathbb{R}^D \to \Omega$ sending Euclidean
coordinates to their equivalence classes on `PeriodicTorus D L`. -/
def torusQuot (D : ℕ) (L : Fin D → ℝ) (x : EuclideanSpace ℝ (Fin D)) : PeriodicTorus D L :=
  WithLp.toLp 2 (fun i : Fin D ↦ (x i : AddCircle (L i)))

/-- Definitional unfolding of `torusQuot`. -/
theorem torusQuot_def (D : ℕ) (L : Fin D → ℝ) :
    torusQuot D L = fun x ↦ WithLp.toLp 2 (fun i : Fin D ↦ (x i : AddCircle (L i))) := by
  rfl

/-- Coordinate evaluation of `torusQuot`. -/
@[simp]
theorem torusQuot_apply (D : ℕ) (L : Fin D → ℝ) (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    torusQuot D L x i = (x i : AddCircle (L i)) := by
  rfl

/-- `torusQuot` is additive. -/
@[simp]
theorem torusQuot_add (D : ℕ) (L : Fin D → ℝ) (x y : EuclideanSpace ℝ (Fin D)) :
    torusQuot D L (x + y) = torusQuot D L x + torusQuot D L y := by
  ext i
  simp

/-- `torusQuot` maps zero to zero. -/
@[simp]
theorem torusQuot_zero (D : ℕ) (L : Fin D → ℝ) :
    torusQuot D L 0 = 0 := by
  ext i
  simp

/-- `torusQuot` commutes with negation. -/
@[simp]
theorem torusQuot_neg (D : ℕ) (L : Fin D → ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    torusQuot D L (-x) = -torusQuot D L x := by
  ext i
  simp

/-- `torusQuot` is continuous. -/
theorem continuous_torusQuot (D : ℕ) (L : Fin D → ℝ) :
    Continuous (torusQuot D L) := by
  rw [torusQuot_def]
  exact (PiLp.continuous_toLp 2 (fun i : Fin D ↦ AddCircle (L i))).comp
    (continuous_pi fun i ↦ (AddCircle.continuous_mk' (L i)).comp
      (PiLp.continuous_apply 2 (fun _ : Fin D ↦ ℝ) i))

/-- Total Lebesgue volume $|\Omega| = \prod_{i=1}^D L_i$ of `PeriodicTorus D L`. -/
def torusTotalVolume (D : ℕ) (L : Fin D → ℝ) : ℝ :=
  ∏ i : Fin D, L i

/-- Definitional unfolding of `torusTotalVolume`. -/
theorem torusTotalVolume_def (D : ℕ) (L : Fin D → ℝ) :
    torusTotalVolume D L = ∏ i : Fin D, L i := by
  rfl

/-- Positivity of `torusTotalVolume` when all periods are positive. -/
theorem torusTotalVolume_pos (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)] :
    0 < torusTotalVolume D L :=
  Finset.prod_pos fun i _ ↦ (Fact.out : 0 < L i)

/-- The canonical translation-invariant Lebesgue product measure on `PeriodicTorus D L`, obtained
by pushing forward the product of Lebesgue measures on each `AddCircle (L i)`. -/
noncomputable def torusVolume (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)] :
    Measure (PeriodicTorus D L) :=
  Measure.map (WithLp.toLp 2 (V := ∀ i : Fin D, AddCircle (L i)))
    (Measure.pi fun i : Fin D ↦ (volume : Measure (AddCircle (L i))))

/-- Definitional unfolding of `torusVolume`. -/
theorem torusVolume_def (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)] :
    torusVolume D L = Measure.map (WithLp.toLp 2 (V := ∀ i : Fin D, AddCircle (L i)))
      (Measure.pi fun i : Fin D ↦ (volume : Measure (AddCircle (L i)))) := by
  rfl

/-! ### Gaussian SetConv kernel and channels -/

section MetricSpace

variable {Ω : Type*} [PseudoMetricSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The isotropic Gaussian kernel $\kappa_\ell(x, y) = \exp(-d_\Omega(x, y)^2 / (2 \ell^2))$
from Section 2 (`main.tex:150`). -/
noncomputable def gaussianKernel (ℓ : ℝ) (x y : Ω) : ℝ :=
  Real.exp (-(dist x y) ^ 2 / (2 * ℓ ^ 2))

/-- Definitional unfolding of `gaussianKernel`. -/
theorem gaussianKernel_def (ℓ : ℝ) :
    gaussianKernel (Ω := Ω) ℓ = fun x y ↦ Real.exp (-(dist x y) ^ 2 / (2 * ℓ ^ 2)) := by
  rfl

/-- Evaluation of `gaussianKernel`. -/
@[simp]
theorem gaussianKernel_apply (ℓ : ℝ) (x y : Ω) :
    gaussianKernel ℓ x y = Real.exp (-(dist x y) ^ 2 / (2 * ℓ ^ 2)) := by
  rfl

/-- The Gaussian kernel is strictly positive everywhere. -/
theorem gaussianKernel_pos (ℓ : ℝ) (x y : Ω) : 0 < gaussianKernel ℓ x y :=
  Real.exp_pos _

/-- The Gaussian kernel is nonnegative everywhere. -/
theorem gaussianKernel_nonneg (ℓ : ℝ) (x y : Ω) : 0 ≤ gaussianKernel ℓ x y :=
  (gaussianKernel_pos ℓ x y).le

/-- The Gaussian kernel is bounded above by $1$. -/
theorem gaussianKernel_le_one (ℓ : ℝ) (x y : Ω) : gaussianKernel ℓ x y ≤ 1 := by
  rw [gaussianKernel_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- The Gaussian kernel is symmetric in its spatial arguments. -/
theorem gaussianKernel_symm (ℓ : ℝ) (x y : Ω) : gaussianKernel ℓ x y = gaussianKernel ℓ y x := by
  simp [gaussianKernel_apply, dist_comm]

/-- The Gaussian kernel equals $1$ on the diagonal. -/
theorem gaussianKernel_self (ℓ : ℝ) (x : Ω) : gaussianKernel ℓ x x = 1 := by
  simp [gaussianKernel_apply]

/-- Continuity of `gaussianKernel` in the first argument. -/
theorem continuous_gaussianKernel_left (ℓ : ℝ) (y : Ω) :
    Continuous (fun x ↦ gaussianKernel ℓ x y) := by
  unfold gaussianKernel
  fun_prop

/-- Continuity of `gaussianKernel` in the second argument. -/
theorem continuous_gaussianKernel_right (ℓ : ℝ) (x : Ω) :
    Continuous (fun y ↦ gaussianKernel ℓ x y) := by
  unfold gaussianKernel
  fun_prop

/-- The SetConv density channel $\rho_{c_{\mathrm{ctx}}}(x) = \sum_{j=1}^N \kappa_\ell(x, c_j)$
from `eq:density-signal-channel` (`main.tex:156`). -/
noncomputable def densityChannel {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) (x : Ω) : ℝ :=
  ∑ j : Fin N, gaussianKernel ℓ x (c j)

/-- Definitional unfolding of `densityChannel`. -/
theorem densityChannel_def {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) :
    densityChannel ℓ c = fun x ↦ ∑ j : Fin N, gaussianKernel ℓ x (c j) := by
  rfl

/-- Pointwise evaluation of `densityChannel`. -/
@[simp]
theorem densityChannel_apply {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) (x : Ω) :
    densityChannel ℓ c x = ∑ j : Fin N, gaussianKernel ℓ x (c j) := by
  rfl

/-- The density channel is nonnegative everywhere. -/
theorem densityChannel_nonneg {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) (x : Ω) :
    0 ≤ densityChannel ℓ c x :=
  Finset.sum_nonneg fun j _ ↦ gaussianKernel_nonneg ℓ x (c j)

/-- The density channel is strictly positive whenever the context set is nonempty ($N > 0$). -/
theorem densityChannel_pos {N : ℕ} (hN : 0 < N) (ℓ : ℝ) (c : Fin N → Ω) (x : Ω) :
    0 < densityChannel ℓ c x := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finset.sum_pos (fun j _ ↦ gaussianKernel_pos ℓ x (c j)) Finset.univ_nonempty

/-- The density channel is continuous in $x$. -/
theorem continuous_densityChannel {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) :
    Continuous (densityChannel ℓ c) := by
  rw [densityChannel_def]
  have h : ∀ j : Fin N, Continuous (fun x ↦ gaussianKernel ℓ x (c j)) :=
    fun j ↦ continuous_gaussianKernel_left ℓ (c j)
  fun_prop

/-- The raw SetConv signal channel
$\nu_{c_{\mathrm{ctx}}}(x; u) = \sum_{j=1}^N \kappa_\ell(x, c_j) \, u(c_j)$
from `eq:density-signal-channel` (`main.tex:158`). -/
noncomputable def rawSignalChannel {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) (u : Ω → E) (x : Ω) : E :=
  ∑ j : Fin N, gaussianKernel ℓ x (c j) • u (c j)

/-- Definitional unfolding of `rawSignalChannel`. -/
theorem rawSignalChannel_def {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) (u : Ω → E) :
    rawSignalChannel ℓ c u = fun x ↦ ∑ j : Fin N, gaussianKernel ℓ x (c j) • u (c j) := by
  rfl

/-- Pointwise evaluation of `rawSignalChannel`. -/
@[simp]
theorem rawSignalChannel_apply {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) (u : Ω → E) (x : Ω) :
    rawSignalChannel ℓ c u x = ∑ j : Fin N, gaussianKernel ℓ x (c j) • u (c j) := by
  rfl

/-- The raw signal channel is continuous in $x$. -/
theorem continuous_rawSignalChannel {N : ℕ} (ℓ : ℝ) (c : Fin N → Ω) (u : Ω → E) :
    Continuous (rawSignalChannel ℓ c u) := by
  rw [rawSignalChannel_def]
  have h : ∀ j : Fin N, Continuous (fun x ↦ gaussianKernel ℓ x (c j)) :=
    fun j ↦ continuous_gaussianKernel_left ℓ (c j)
  fun_prop

/-- The normalized SetConv signal channel
$\hat{u}_{c_{\mathrm{ctx}}, \varepsilon}(x; u) =
  \nu_{c_{\mathrm{ctx}}}(x; u) / (\rho_{c_{\mathrm{ctx}}}(x) + \varepsilon)$
from `eq:normalized-signal-channel` (`main.tex:152`) with optional numerical regularization
$\varepsilon \ge 0$ (`main.tex:531, 605`). Setting $\varepsilon = 0$ recovers the exact
Nadaraya–Watson kernel estimate of Section 2. -/
noncomputable def normalizedSignalChannel {N : ℕ} (ℓ ε : ℝ) (c : Fin N → Ω) (u : Ω → E) (x : Ω) :
    E :=
  (densityChannel ℓ c x + ε)⁻¹ • rawSignalChannel ℓ c u x

/-- Definitional unfolding of `normalizedSignalChannel`. -/
theorem normalizedSignalChannel_def {N : ℕ} (ℓ ε : ℝ) (c : Fin N → Ω) (u : Ω → E) :
    normalizedSignalChannel ℓ ε c u =
      fun x ↦ (densityChannel ℓ c x + ε)⁻¹ • rawSignalChannel ℓ c u x := by
  rfl

/-- Pointwise evaluation of `normalizedSignalChannel`. -/
@[simp]
theorem normalizedSignalChannel_apply {N : ℕ} (ℓ ε : ℝ) (c : Fin N → Ω) (u : Ω → E) (x : Ω) :
    normalizedSignalChannel ℓ ε c u x =
      (densityChannel ℓ c x + ε)⁻¹ • rawSignalChannel ℓ c u x := by
  rfl

/-- Continuity of `normalizedSignalChannel` when the denominator is everywhere positive. -/
theorem continuous_normalizedSignalChannel {N : ℕ} (ℓ ε : ℝ) (c : Fin N → Ω) (u : Ω → E)
    (hpos : ∀ x, densityChannel ℓ c x + ε ≠ 0) :
    Continuous (normalizedSignalChannel ℓ ε c u) := by
  rw [normalizedSignalChannel_def]
  exact (((continuous_densityChannel ℓ c).add continuous_const).inv₀ hpos).smul
    (continuous_rawSignalChannel ℓ c u)

end MetricSpace

/-! ### Sampling, reconstruction, discretization error, and Latent Twin Operator -/

/-- Context sampling operator $P_N : C_b(\Omega, \mathbb{R}^p) \to (\mathrm{Fin}\, N \to
\mathbb{R}^p)$ defined by $(P_N u)_j = u(c_j)$ (`main.tex:188`). -/
def samplingOp {D p N : ℕ} {L : Fin D → ℝ} (c : Fin N → PeriodicTorus D L)
    (u : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) :
    Fin N → EuclideanSpace ℝ (Fin p) :=
  fun j ↦ u (c j)

/-- Pointwise evaluation of `samplingOp`. -/
@[simp]
theorem samplingOp_apply {D p N : ℕ} {L : Fin D → ℝ} (c : Fin N → PeriodicTorus D L)
    (u : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) (j : Fin N) :
    samplingOp c u j = u (c j) := by
  rfl

/-- The normalized SetConv lifting/reconstruction operator
$R_N : (\mathrm{Fin}\, N \to \mathbb{R}^p) \to C_b(\Omega, \mathbb{R}^p)$ (`main.tex:213`). -/
noncomputable def liftingOp {D p N : ℕ} {L : Fin D → ℝ} (hN : 0 < N) (ℓ : ℝ)
    (c : Fin N → PeriodicTorus D L) (y : Fin N → EuclideanSpace ℝ (Fin p)) :
    PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ (densityChannel ℓ c x)⁻¹ • ∑ j : Fin N, gaussianKernel ℓ x (c j) • y j)
    (by
      have hk : ∀ j : Fin N, Continuous (fun x ↦ gaussianKernel ℓ x (c j)) :=
        fun j ↦ continuous_gaussianKernel_left ℓ (c j)
      refine ((continuous_densityChannel ℓ c).inv₀ fun x ↦ (densityChannel_pos hN ℓ c x).ne').smul
        ?_
      fun_prop)
    (∑ j : Fin N, ‖y j‖)
    (by
      intro x
      have hρ : 0 < densityChannel ℓ c x := densityChannel_pos hN ℓ c x
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
      have hsum : ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • y j‖ ≤
          densityChannel ℓ c x * ∑ j : Fin N, ‖y j‖ := by
        calc
          ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • y j‖
              ≤ ∑ j : Fin N, ‖gaussianKernel ℓ x (c j) • y j‖ := norm_sum_le _ _
          _ = ∑ j : Fin N, gaussianKernel ℓ x (c j) * ‖y j‖ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg ℓ x (c j))]
          _ ≤ ∑ j : Fin N, gaussianKernel ℓ x (c j) * ∑ k : Fin N, ‖y k‖ := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
                (gaussianKernel_nonneg ℓ x (c j))
              exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (y k)) (Finset.mem_univ j)
          _ = densityChannel ℓ c x * ∑ j : Fin N, ‖y j‖ := by
              rw [← Finset.sum_mul, densityChannel_apply]
      calc
        (densityChannel ℓ c x)⁻¹ * ‖∑ j : Fin N, gaussianKernel ℓ x (c j) • y j‖
            ≤ (densityChannel ℓ c x)⁻¹ * (densityChannel ℓ c x * ∑ j : Fin N, ‖y j‖) :=
              mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hρ.le)
        _ = ∑ j : Fin N, ‖y j‖ := by field_simp [hρ.ne'])

/-- Pointwise evaluation of `liftingOp`. -/
@[simp]
theorem liftingOp_apply {D p N : ℕ} {L : Fin D → ℝ} (hN : 0 < N) (ℓ : ℝ)
    (c : Fin N → PeriodicTorus D L) (y : Fin N → EuclideanSpace ℝ (Fin p))
    (x : PeriodicTorus D L) :
    liftingOp hN ℓ c y x =
      (densityChannel ℓ c x)⁻¹ • ∑ j : Fin N, gaussianKernel ℓ x (c j) • y j := by
  rfl

/-- The exact SetConv reconstruction map $R_N \circ P_N$ as a bounded continuous function on the
torus. -/
noncomputable def setConvRecon {D p N : ℕ} {L : Fin D → ℝ} (hN : 0 < N) (ℓ : ℝ)
    (c : Fin N → PeriodicTorus D L) (u : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) :
    PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p) :=
  liftingOp hN ℓ c (samplingOp c u)

/-- `setConvRecon` agrees pointwise with `normalizedSignalChannel` at $\varepsilon = 0$. -/
@[simp]
theorem setConvRecon_apply {D p N : ℕ} {L : Fin D → ℝ} (hN : 0 < N) (ℓ : ℝ)
    (c : Fin N → PeriodicTorus D L) (u : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p))
    (x : PeriodicTorus D L) :
    setConvRecon hN ℓ c u x = normalizedSignalChannel ℓ 0 c u x := by
  simp [setConvRecon, normalizedSignalChannel]

/-- The context discretization error
$\epsilon_{\mathrm{disc}}(N) = \sup_{u \in \mathcal{K}} \|R_N(P_N u) - u\|_\infty$
from Section 2 (`main.tex:191, 225`). -/
noncomputable def discretizationError {D p N : ℕ} {L : Fin D → ℝ}
    (hN : 0 < N) (ℓ : ℝ) (c : Fin N → PeriodicTorus D L)
    (K : Set (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p))) : ℝ :=
  sSup ((fun u ↦ ‖setConvRecon hN ℓ c u - u‖) '' K)

/-- Definitional unfolding of `discretizationError`. -/
theorem discretizationError_def {D p N : ℕ} {L : Fin D → ℝ}
    (hN : 0 < N) (ℓ : ℝ) (c : Fin N → PeriodicTorus D L)
    (K : Set (PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p))) :
    discretizationError hN ℓ c K = sSup ((fun u ↦ ‖setConvRecon hN ℓ c u - u‖) '' K) := by
  rfl

/-- **Definition 2.1 (Latent Twin Operator, `def:lto`, `main.tex:135-143`)**:
Given an encoder $e$, a latent evolution family $m_{s \to t} : \mathcal{Z} \to \mathcal{Z}$, and a
decoder $d$, the Latent Twin Operator surrogate maps context observations $(u_s(c_{\mathrm{ctx}}),
c_{\mathrm{ctx}})$ at time $s$ to query predictions at time $t$ and query locations
$c_{\mathrm{q}}$ via
$$\Psi^{s, c_{\mathrm{ctx}}, u_s}(t, c_{\mathrm{q}})
  := d(m_{s \to t}(e(u_s(c_{\mathrm{ctx}}), c_{\mathrm{ctx}})), c_{\mathrm{q}}).$$ -/
def latentTwinOperator {Ω E Z : Type*} {N M : ℕ}
    (enc : (Fin N → E) → (Fin N → Ω) → Z)
    (evol : ℝ → ℝ → Z → Z)
    (dec : Z → (Fin M → Ω) → (Fin M → E))
    (s : ℝ) (c_ctx : Fin N → Ω) (u_s : Ω → E) (t : ℝ) (c_q : Fin M → Ω) :
    Fin M → E :=
  dec (evol s t (enc (fun j ↦ u_s (c_ctx j)) c_ctx)) c_q

/-- Definitional unfolding of `latentTwinOperator`. -/
theorem latentTwinOperator_def {Ω E Z : Type*} {N M : ℕ}
    (enc : (Fin N → E) → (Fin N → Ω) → Z)
    (evol : ℝ → ℝ → Z → Z)
    (dec : Z → (Fin M → Ω) → (Fin M → E))
    (s : ℝ) (c_ctx : Fin N → Ω) (u_s : Ω → E) (t : ℝ) (c_q : Fin M → Ω) :
    latentTwinOperator enc evol dec s c_ctx u_s t c_q =
      dec (evol s t (enc (fun j ↦ u_s (c_ctx j)) c_ctx)) c_q := by
  rfl

/-- The lifted Latent Twin Operator
$\widetilde{\Psi}_{\theta, N}(t; s, u_s) :=
  R_N(\Psi^{s, c_{\mathrm{ctx}}, u_s}(t, c_{\mathrm{ctx}}))$
from `eq:lifted-lto` (`main.tex:196-198`). -/
noncomputable def liftedLatentTwinOperator {D p N : ℕ} {L : Fin D → ℝ} {Z : Type*}
    (hN : 0 < N) (ℓ : ℝ)
    (enc : (Fin N → EuclideanSpace ℝ (Fin p)) → (Fin N → PeriodicTorus D L) → Z)
    (evol : ℝ → ℝ → Z → Z)
    (dec : Z → (Fin N → PeriodicTorus D L) → (Fin N → EuclideanSpace ℝ (Fin p)))
    (c_ctx : Fin N → PeriodicTorus D L)
    (t s : ℝ) (u_s : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) :
    PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p) :=
  liftingOp hN ℓ c_ctx (latentTwinOperator enc evol dec s c_ctx u_s t c_ctx)

/-- Definitional unfolding of `liftedLatentTwinOperator`. -/
theorem liftedLatentTwinOperator_def {D p N : ℕ} {L : Fin D → ℝ} {Z : Type*}
    (hN : 0 < N) (ℓ : ℝ)
    (enc : (Fin N → EuclideanSpace ℝ (Fin p)) → (Fin N → PeriodicTorus D L) → Z)
    (evol : ℝ → ℝ → Z → Z)
    (dec : Z → (Fin N → PeriodicTorus D L) → (Fin N → EuclideanSpace ℝ (Fin p)))
    (c_ctx : Fin N → PeriodicTorus D L)
    (t s : ℝ) (u_s : PeriodicTorus D L →ᵇ EuclideanSpace ℝ (Fin p)) :
    liftedLatentTwinOperator hN ℓ enc evol dec c_ctx t s u_s =
      liftingOp hN ℓ c_ctx (latentTwinOperator enc evol dec s c_ctx u_s t c_ctx) := by
  rfl

/-! ### Continuous kernel smoothing analogue -/

/-- The continuous kernel normalization integral
$\bar{\kappa}(x) = \int_\Omega \kappa_\ell(x, y) \, \mathrm{d}y$ (`main.tex:255, 554`). -/
noncomputable def kernelIntegral (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (ℓ : ℝ) (x : PeriodicTorus D L) : ℝ :=
  ∫ y, gaussianKernel ℓ x y ∂(torusVolume D L)

/-- Definitional unfolding of `kernelIntegral`. -/
theorem kernelIntegral_def (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)] (ℓ : ℝ) :
    kernelIntegral D L ℓ = fun x ↦ ∫ y, gaussianKernel ℓ x y ∂(torusVolume D L) := by
  rfl

/-- Pointwise evaluation of `kernelIntegral`. -/
@[simp]
theorem kernelIntegral_apply (D : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (ℓ : ℝ) (x : PeriodicTorus D L) :
    kernelIntegral D L ℓ x = ∫ y, gaussianKernel ℓ x y ∂(torusVolume D L) := by
  rfl

/-- The continuous kernel-smoothed analogue
$\bar{u}_\ell(x) = \bar{\kappa}(x)^{-1} \int_\Omega u(y) \kappa_\ell(x, y) \, \mathrm{d}y$
(`main.tex:253`). -/
noncomputable def continuousSmooth (D p : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (ℓ : ℝ) (u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)) (x : PeriodicTorus D L) :
    EuclideanSpace ℝ (Fin p) :=
  (kernelIntegral D L ℓ x)⁻¹ • ∫ y, gaussianKernel ℓ x y • u y ∂(torusVolume D L)

/-- Definitional unfolding of `continuousSmooth`. -/
theorem continuousSmooth_def (D p : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (ℓ : ℝ) (u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)) :
    continuousSmooth D p L ℓ u =
      fun x ↦ (kernelIntegral D L ℓ x)⁻¹ • ∫ y, gaussianKernel ℓ x y • u y ∂(torusVolume D L) := by
  rfl

/-- Pointwise evaluation of `continuousSmooth`. -/
@[simp]
theorem continuousSmooth_apply (D p : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (ℓ : ℝ) (u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)) (x : PeriodicTorus D L) :
    continuousSmooth D p L ℓ u x =
      (kernelIntegral D L ℓ x)⁻¹ • ∫ y, gaussianKernel ℓ x y • u y ∂(torusVolume D L) := by
  rfl

/-! ### Assumption 2.2 (Regularity) -/

/-- **Assumption 2.2(a) (`assum:reg`, `main.tex:231`)**: $u \in C^2(\Omega; \mathbb{R}^p)$ on the
periodic torus $\Omega$ with Hessian operator norm uniformly bounded by $M$. -/
def IsC2WithHessianBound (D p : ℕ) (L : Fin D → ℝ) (M : ℝ)
    (u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)) : Prop :=
  ContDiff ℝ 2 (u ∘ torusQuot D L) ∧
    ∀ x : EuclideanSpace ℝ (Fin D), ‖iteratedFDeriv ℝ 2 (u ∘ torusQuot D L) x‖ ≤ M

/-- Definitional unfolding of `IsC2WithHessianBound`. -/
theorem isC2WithHessianBound_def (D p : ℕ) (L : Fin D → ℝ) (M : ℝ)
    (u : PeriodicTorus D L → EuclideanSpace ℝ (Fin p)) :
    IsC2WithHessianBound D p L M u ↔
      ContDiff ℝ 2 (u ∘ torusQuot D L) ∧
        ∀ x : EuclideanSpace ℝ (Fin D), ‖iteratedFDeriv ℝ 2 (u ∘ torusQuot D L) x‖ ≤ M := by
  rfl

/-- **Assumption 2.2(c) (`assum:reg`, `main.tex:231-245`)**: a context set
$c_{\mathrm{ctx}} = \{c_1, \dots, c_N\} \subset \Omega$ admits a measurable partition
$V_1, \dots, V_N$ of $\Omega$ with $c_j \in V_j$,
$\mathrm{diam}(V_j) \le 2 \delta(c_{\mathrm{ctx}})$, and $|V_j| = |\Omega| / N$, where
$\delta(c_{\mathrm{ctx}}) = \mathrm{Metric.fillDistance}(\mathrm{range}\, c_{\mathrm{ctx}},
\Omega)$ is the fill distance. -/
def HasEqualVolumePartition (D N : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (c : Fin N → PeriodicTorus D L) (V : Fin N → Set (PeriodicTorus D L)) : Prop :=
  (∀ j, MeasurableSet (V j)) ∧
    Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
    (⋃ j, V j) = Set.univ ∧
    (∀ j, c j ∈ V j) ∧
    (∀ j, Metric.diam (V j) ≤ 2 * Metric.fillDistance (Set.range c) Set.univ) ∧
    (∀ j, (torusVolume D L).real (V j) = torusTotalVolume D L / (N : ℝ))

/-- Definitional unfolding of `HasEqualVolumePartition`. -/
theorem hasEqualVolumePartition_def (D N : ℕ) (L : Fin D → ℝ) [∀ i, Fact (0 < L i)]
    (c : Fin N → PeriodicTorus D L) (V : Fin N → Set (PeriodicTorus D L)) :
    HasEqualVolumePartition D N L c V ↔
      (∀ j, MeasurableSet (V j)) ∧
        Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
        (⋃ j, V j) = Set.univ ∧
        (∀ j, c j ∈ V j) ∧
        (∀ j, Metric.diam (V j) ≤ 2 * Metric.fillDistance (Set.range c) Set.univ) ∧
        (∀ j, (torusVolume D L).real (V j) = torusTotalVolume D L / (N : ℝ)) := by
  rfl

end Papers.arxiv_2609_35531
