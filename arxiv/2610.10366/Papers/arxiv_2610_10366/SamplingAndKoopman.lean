module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanru Bai, Yuanchao Xu, Fengyi Li, "Koopman
   Observers for Diffusion Acceleration: Correcting Feature Forecasts with Shallow
   Measurements", arXiv:2610.10366 (v1), https://arxiv.org/abs/2610.10366. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Matrix.Mul

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diffusion Sampling, Partial Feature Evaluation, and Koopman Operators

Formalizes the deterministic diffusion sampling recursion, shallow/deep denoiser decomposition,
causal feature estimation, time-dependent Koopman operator linearity, finite-dimensional affine
Koopman approximation, deterministic DDIM time grid, image quantization operator, and paired
feature mean squared error.

## Main declarations

- `Papers.«arxiv-2610.10366».fullStep` / `Papers.«arxiv-2610.10366».fullTrajectory`: full
  deterministic diffusion sampling update and rollout.
- `Papers.«arxiv-2610.10366».DenoiserDecomposition` /
  `Papers.«arxiv-2610.10366».causalFeatureEstimate` /
  `Papers.«arxiv-2610.10366».acceleratedStep` /
  `Papers.«arxiv-2610.10366».acceleratedTrajectory`: shallow/deep network split, causal deep
  feature estimator, and accelerated sampling trajectory.
- `Papers.«arxiv-2610.10366».koopmanOperator` /
  `Papers.«arxiv-2610.10366».koopmanOperatorLinearMap` /
  `Papers.«arxiv-2610.10366».koopmanResidual`: time-dependent Koopman composition operator, its
  linearity in observables, and the finite-dimensional affine Koopman residual.
- `Papers.«arxiv-2610.10366».ddimTimeGrid` / `Papers.«arxiv-2610.10366».quantizeClip` /
  `Papers.«arxiv-2610.10366».quantizeUint8` / `Papers.«arxiv-2610.10366».pairedFeatureMSE`:
  50-step DDIM grid, uint8 quantization map, and paired feature mean squared error.

## Source correspondence

- `arXiv:2610.10366v1`, Section 3 (`\label{sec:preliminaries}`): Equations
  `\eqref{eq:full_sampling}`, `\eqref{eq:feature_definitions}`, `\eqref{eq:feature_estimation}`,
  `\eqref{eq:accelerated_sampling}`, `\eqref{eq:koopman_operator}`, `\eqref{eq:finite_koopman}`.
- `arXiv:2610.10366v1`, Appendix B (`\label{app:data}`), Appendix C (`\label{app:refresh}`), and
  Appendix F (`\label{app:paired_metrics}`): Equation `\eqref{eq:image_quantization}`,
  deterministic sampling grid, and Equation `\eqref{eq:paired_feature_error}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10366

section DiffusionSampling

variable {X E T C S D : Type*}

/-- One step of deterministic diffusion sampling, updating state `x` via sampler transition
`Φ k` and frozen denoiser `ε k x (t k) c`. -/
def fullStep (Φ : ℕ → X → E → X) (ε : ℕ → X → T → C → E)
    (t : ℕ → T) (c : C) (k : ℕ) (x : X) : X :=
  Φ k x (ε k x (t k) c)

/-- Unfolding lemma for `fullStep`. -/
theorem fullStep_def (Φ : ℕ → X → E → X) (ε : ℕ → X → T → C → E)
    (t : ℕ → T) (c : C) (k : ℕ) (x : X) :
    fullStep Φ ε t c k x = Φ k x (ε k x (t k) c) :=
  rfl

/-- Full-evaluation deterministic diffusion sampling trajectory starting from `x₀`. -/
def fullTrajectory (Φ : ℕ → X → E → X) (ε : ℕ → X → T → C → E)
    (t : ℕ → T) (c : C) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => fullStep Φ ε t c k (fullTrajectory Φ ε t c x₀ k)

/-- Initial condition of `fullTrajectory`. -/
@[simp]
theorem fullTrajectory_zero (Φ : ℕ → X → E → X) (ε : ℕ → X → T → C → E)
    (t : ℕ → T) (c : C) (x₀ : X) :
    fullTrajectory Φ ε t c x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `fullTrajectory`. -/
@[simp]
theorem fullTrajectory_succ (Φ : ℕ → X → E → X) (ε : ℕ → X → T → C → E)
    (t : ℕ → T) (c : C) (x₀ : X) (k : ℕ) :
    fullTrajectory Φ ε t c x₀ (k + 1) =
      fullStep Φ ε t c k (fullTrajectory Φ ε t c x₀ k) :=
  rfl

/-- Decomposition of a frozen denoising network into shallow feature extraction `shallow`,
expensive deep feature computation `deep`, and final readout `readout` agreeing with the full
network output on every input. -/
structure DenoiserDecomposition (X E T C S D : Type*) where
  /-- Shallow skip-connection feature extractor `S_θ(x, t, c)`. -/
  shallow : X → T → C → S
  /-- Deep representation extractor `D_θ(x, t, c)`. -/
  deep : X → T → C → D
  /-- Final decoder readout `R_θ(d, s, t, c)`. -/
  readout : D → S → T → C → E
  /-- Full denoiser evaluation `ε_θ(x, t, c)`. -/
  full : X → T → C → E
  /-- Exact factorization `ε_θ(x, t, c) = R_θ(D_θ(x, t, c), S_θ(x, t, c), t, c)`. -/
  readout_spec : ∀ x t c, readout (deep x t c) (shallow x t c) t c = full x t c

/-- Causal deep feature estimate `d̂_k`: returns the exact deep feature `d k` at full-evaluation
steps `k ∈ fullSteps` and invokes the causal estimator `G k (history k) (sFeat k)` otherwise. -/
noncomputable def causalFeatureEstimate {H : Type*}
    (fullSteps : Set ℕ) [DecidablePred (· ∈ fullSteps)]
    (G : ℕ → H → S → D) (history : ℕ → H)
    (d : ℕ → D) (sFeat : ℕ → S) (k : ℕ) : D :=
  if k ∈ fullSteps then d k else G k (history k) (sFeat k)

/-- At a full-evaluation index `k ∈ fullSteps`, `causalFeatureEstimate` equals `d k`. -/
@[simp]
theorem causalFeatureEstimate_of_mem {H : Type*}
    {fullSteps : Set ℕ} [DecidablePred (· ∈ fullSteps)]
    (G : ℕ → H → S → D) (history : ℕ → H)
    (d : ℕ → D) (sFeat : ℕ → S) {k : ℕ} (hk : k ∈ fullSteps) :
    causalFeatureEstimate fullSteps G history d sFeat k = d k := by
  simp [causalFeatureEstimate, hk]

/-- At a skipped index `k ∉ fullSteps`, `causalFeatureEstimate` uses `G k (history k) (sFeat k)`. -/
@[simp]
theorem causalFeatureEstimate_of_notMem {H : Type*}
    {fullSteps : Set ℕ} [DecidablePred (· ∈ fullSteps)]
    (G : ℕ → H → S → D) (history : ℕ → H)
    (d : ℕ → D) (sFeat : ℕ → S) {k : ℕ} (hk : k ∉ fullSteps) :
    causalFeatureEstimate fullSteps G history d sFeat k = G k (history k) (sFeat k) := by
  simp [causalFeatureEstimate, hk]

/-- One step of accelerated diffusion sampling using shallow features `s_k = S_θ(x̃_k, t_k, c)`,
estimated deep features `d̂_k`, and readout `R_θ(d̂_k, s_k, t_k, c)`. -/
def acceleratedStep (Φ : ℕ → X → E → X) (net : DenoiserDecomposition X E T C S D)
    (t : ℕ → T) (c : C) (dHat : ℕ → D) (k : ℕ) (xTilde : X) : X :=
  Φ k xTilde (net.readout (dHat k) (net.shallow xTilde (t k) c) (t k) c)

/-- Accelerated sampling trajectory starting from `x₀` with estimated deep features `dHat`. -/
def acceleratedTrajectory (Φ : ℕ → X → E → X) (net : DenoiserDecomposition X E T C S D)
    (t : ℕ → T) (c : C) (dHat : ℕ → D) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => acceleratedStep Φ net t c dHat k (acceleratedTrajectory Φ net t c dHat x₀ k)

/-- Initial condition of `acceleratedTrajectory`. -/
@[simp]
theorem acceleratedTrajectory_zero (Φ : ℕ → X → E → X)
    (net : DenoiserDecomposition X E T C S D)
    (t : ℕ → T) (c : C) (dHat : ℕ → D) (x₀ : X) :
    acceleratedTrajectory Φ net t c dHat x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `acceleratedTrajectory`. -/
@[simp]
theorem acceleratedTrajectory_succ (Φ : ℕ → X → E → X)
    (net : DenoiserDecomposition X E T C S D)
    (t : ℕ → T) (c : C) (dHat : ℕ → D) (x₀ : X) (k : ℕ) :
    acceleratedTrajectory Φ net t c dHat x₀ (k + 1) =
      acceleratedStep Φ net t c dHat k (acceleratedTrajectory Φ net t c dHat x₀ k) :=
  rfl

/-- When `dHat k` agrees with the exact deep feature `net.deep x̃_k (t k) c` at every step,
the accelerated sampling trajectory coincides identically with the full-evaluation trajectory. -/
theorem acceleratedTrajectory_eq_fullTrajectory_of_exact
    (Φ : ℕ → X → E → X) (net : DenoiserDecomposition X E T C S D)
    (t : ℕ → T) (c : C) (dHat : ℕ → D) (x₀ : X)
    (hexact : ∀ k, dHat k = net.deep (acceleratedTrajectory Φ net t c dHat x₀ k) (t k) c)
    (k : ℕ) :
    acceleratedTrajectory Φ net t c dHat x₀ k =
      fullTrajectory Φ (fun _ ↦ net.full) t c x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [acceleratedTrajectory_succ, fullTrajectory_succ, acceleratedStep, fullStep]
    rw [hexact k, net.readout_spec, ih]

end DiffusionSampling

section KoopmanOperator

open Matrix

variable {Q : Type*}

/-- Time-dependent Koopman operator `(𝒦_k g)(q) = g(F_k(q))` induced by discrete-time dynamics
`F : ℕ → Q → Q` on real-valued observables `g : Q → ℝ`. -/
def koopmanOperator (F : ℕ → Q → Q) (k : ℕ) (g : Q → ℝ) (q : Q) : ℝ :=
  g (F k q)

/-- Evaluation lemma for `koopmanOperator`. -/
@[simp]
theorem koopmanOperator_apply (F : ℕ → Q → Q) (k : ℕ) (g : Q → ℝ) (q : Q) :
    koopmanOperator F k g q = g (F k q) :=
  rfl

/-- Additivity of the time-dependent Koopman operator on observables. -/
@[simp]
theorem koopmanOperator_add (F : ℕ → Q → Q) (k : ℕ) (g₁ g₂ : Q → ℝ) :
    koopmanOperator F k (g₁ + g₂) = koopmanOperator F k g₁ + koopmanOperator F k g₂ :=
  rfl

/-- Scalar homogeneity of the time-dependent Koopman operator on observables. -/
@[simp]
theorem koopmanOperator_smul (F : ℕ → Q → Q) (k : ℕ) (a : ℝ) (g : Q → ℝ) :
    koopmanOperator F k (a • g) = a • koopmanOperator F k g :=
  rfl

/-- The time-dependent Koopman operator bundled as an `ℝ`-linear endomorphism on `(Q → ℝ)`,
holding regardless of whether the underlying dynamics `F k` are nonlinear. -/
def koopmanOperatorLinearMap (F : ℕ → Q → Q) (k : ℕ) : (Q → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun := koopmanOperator F k
  map_add' := koopmanOperator_add F k
  map_smul' := koopmanOperator_smul F k

/-- Evaluation lemma for `koopmanOperatorLinearMap`. -/
@[simp]
theorem koopmanOperatorLinearMap_apply (F : ℕ → Q → Q) (k : ℕ) (g : Q → ℝ) :
    koopmanOperatorLinearMap F k g = koopmanOperator F k g :=
  rfl

/-- Contravariant composition law `(𝒦_k (𝒦_{k+1} g))(q) = g(F_{k+1}(F_k(q)))`. -/
theorem koopmanOperator_comp (F : ℕ → Q → Q) (k : ℕ) (g : Q → ℝ) (q : Q) :
    koopmanOperator F k (koopmanOperator F (k + 1) g) q = g (F (k + 1) (F k q)) :=
  rfl

/-- Finite-dimensional affine Koopman approximation residual
`r_k = v_{k+1} - (A_k v_k + b_k)` for observable vectors `v : ℕ → m → ℝ`. -/
def koopmanResidual {m : Type*} [Fintype m]
    (A : ℕ → Matrix m m ℝ) (b : ℕ → m → ℝ) (v : ℕ → m → ℝ) (k : ℕ) : m → ℝ :=
  v (k + 1) - (A k *ᵥ v k + b k)

/-- Exact finite-dimensional Koopman decomposition `v_{k+1} = A_k v_k + b_k + r_k`. -/
theorem finiteKoopman_eq {m : Type*} [Fintype m]
    (A : ℕ → Matrix m m ℝ) (b : ℕ → m → ℝ) (v : ℕ → m → ℝ) (k : ℕ) :
    v (k + 1) = A k *ᵥ v k + b k + koopmanResidual A b v k := by
  simp [koopmanResidual]

end KoopmanOperator

section ScheduleAndMetrics

/-- Deterministic 50-step DDIM integer timestep grid `t_k = ⌊999 (1 - k / 49)⌋`. -/
noncomputable def ddimTimeGrid (k : ℕ) : ℤ :=
  ⌊(999 : ℝ) * (1 - (k : ℝ) / 49)⌋

/-- At `k = 0`, the DDIM grid starts at `t_0 = 999`. -/
theorem ddimTimeGrid_zero : ddimTimeGrid 0 = 999 := by
  unfold ddimTimeGrid
  norm_num

/-- At `k = 49`, the DDIM grid ends at `t_49 = 0`. -/
theorem ddimTimeGrid_fortyNine : ddimTimeGrid 49 = 0 := by
  unfold ddimTimeGrid
  norm_num

/-- The deterministic DDIM time grid `t_k` is antitone (nonincreasing) in the sampling index `k`. -/
theorem ddimTimeGrid_antitone : Antitone ddimTimeGrid := by
  intro i j hij
  apply Int.floor_mono
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith

/-- Continuous clipping `clip(127.5 (x + 1) + 0.5, 0, 255)` prior to integer quantization. -/
def quantizeClip (x : ℝ) : ℝ :=
  max 0 (min 255 ((127.5 : ℝ) * (x + 1) + 0.5))

/-- Image quantization operator `Q(x) = uint8(clip(127.5 (x + 1) + 0.5, 0, 255))` mapping
floating-point pixel values to `{0, …, 255}`. -/
noncomputable def quantizeUint8 (x : ℝ) : ℕ :=
  Int.toNat ⌊quantizeClip x⌋

/-- Every quantized pixel value lies in `[0, 255]`. -/
theorem quantizeUint8_le_255 (x : ℝ) : quantizeUint8 x ≤ 255 := by
  have hnonneg : 0 ≤ quantizeClip x := le_max_left 0 _
  have hle : quantizeClip x ≤ 255 := max_le (by norm_num) (min_le_left 255 _)
  have hfl_nonneg : (0 : ℤ) ≤ ⌊quantizeClip x⌋ := Int.floor_nonneg.mpr hnonneg
  have hfl_le : ⌊quantizeClip x⌋ ≤ (255 : ℤ) := Int.floor_le_iff.mpr (by norm_num; linarith)
  unfold quantizeUint8
  omega

/-- Paired feature mean squared error `E_φ = (1 / (N D)) ∑_{i ∈ s} ‖φ_hat_i - φ_full_i‖₂²`. -/
noncomputable def pairedFeatureMSE {ι DIdx : Type*} [Fintype DIdx]
    (s : Finset ι) (N D : ℕ) (featHat featFull : ι → DIdx → ℝ) : ℝ :=
  ((N * D : ℕ) : ℝ)⁻¹ * ∑ i ∈ s, ∑ d : DIdx, (featHat i d - featFull i d) ^ 2

/-- Paired feature mean squared error is always nonnegative. -/
theorem pairedFeatureMSE_nonneg {ι DIdx : Type*} [Fintype DIdx]
    (s : Finset ι) (N D : ℕ) (featHat featFull : ι → DIdx → ℝ) :
    0 ≤ pairedFeatureMSE s N D featHat featFull := by
  unfold pairedFeatureMSE
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For positive `N` and `D`, `pairedFeatureMSE` vanishes if and only if the extracted feature
vectors agree identically across all indices in `s`. -/
theorem pairedFeatureMSE_eq_zero_iff {ι DIdx : Type*} [Fintype DIdx]
    {s : Finset ι} {N D : ℕ} (hN : 0 < N) (hD : 0 < D)
    (featHat featFull : ι → DIdx → ℝ) :
    pairedFeatureMSE s N D featHat featFull = 0 ↔
      ∀ i ∈ s, featHat i = featFull i := by
  have hND : (((N * D : ℕ) : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hN.ne' hD.ne'))
  unfold pairedFeatureMSE
  rw [mul_eq_zero, or_iff_right hND, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i hi ↦ funext fun d ↦ ?_, fun h i hi ↦ ?_⟩
  · have hd := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp (h i hi) d
      (Finset.mem_univ d)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
  · exact Finset.sum_eq_zero fun d _ ↦ by simp [h i hi]

end ScheduleAndMetrics

end Papers.arxiv_2610_10366
