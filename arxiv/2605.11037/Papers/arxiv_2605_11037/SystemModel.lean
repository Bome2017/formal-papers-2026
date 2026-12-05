module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Xing, Mengru Wu, Yi Zhang, Guanghui
   Zhang, Jun Gao, Weibing Zhao, Xuhui Zhang, Jinke Ren, Shuguang Cui, "Annotation-Free Indoor
   Radio Mapping via Physics-Informed Trajectory Inference", arXiv:2605.11037 (v1),
   https://arxiv.org/abs/2605.11037. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11037.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# MIMO-OFDM Propagation and Graph Mobility Formulations

This module formalizes Section II of `arXiv:2605.11037v1`, covering the general array steering
vector in three- or two-dimensional Euclidean geometry (`eq:general_steering`), its two-dimensional
azimuth rotation and Uniform Linear Array (ULA) specializations, the multi-path MIMO-OFDM
subcarrier channel vector and stacked CSI matrix (`eq:channel`), and the floor-plan-constrained
first-order Markov mobility kernel over a finite walkable spatial graph (`eq:transition_probability`
included).

## Main declarations

- `Papers.«arxiv-2605.11037».steeringPhase` / `steeringVector`: spatial phase delay and general
  array steering vector `a_q(ϑ)` (`eq:general_steering`).
- `Papers.«arxiv-2605.11037».azimuthDirection` / `rotationMatrix2D` / `rotationLinearMap2D` /
  `absoluteAzimuthAngle` / `ulaSteeringVector`: 2D unit propagation vector `u(θ)`, planar AP
  frame rotation `R_q(ϕ_q)`, wrapped absolute azimuth `θ = (φ + ϕ_q) mod 2π`, and ULA reduction
  `steeringVector_rotated_eq_ulaSteeringVector`.
- `Papers.«arxiv-2605.11037».subcarrierChannel` / `channelMatrix`: array-domain channel vector
  `h_{t,q}^{(m)}` (`eq:channel`) and stacked CSI matrix `H_{t,q} ∈ ℂ^{N_ant × N_sub}`.
- `Papers.«arxiv-2605.11037».IsFeasibleEdge` / `IsFeasibleTrajectory`: floor-plan and
  speed-constrained edge relation `ℰ` and feasible discrete trajectories.
- `Papers.«arxiv-2605.11037».mobilityPartition` / `transitionProb`: row normalization `Z_i`,
  truncated Gaussian Markov kernel `P_{ij}` (`eq:transition_probability`), and row-stochasticity
  `sum_transitionProb_eq_one`.

## Source correspondence

- Section II-A (`sec:propog-model`, `main.tex:296-332`):
  - Equation (1) (`eq:general_steering`, lines 304-316) -> `steeringVector`, `azimuthDirection`,
    `rotationMatrix2D`, `rotationLinearMap2D`, `absoluteAzimuthAngle`, `ulaSteeringVector`,
    `steeringVector_eq_ulaSteeringVector`, `steeringVector_rotated_eq_ulaSteeringVector`.
  - Equation (2) (`eq:channel`, lines 318-332) -> `subcarrierChannel`,
    `noiselessSubcarrierChannel`, `channelMatrix`, `noiselessChannelMatrix`,
    `channelMatrix_eq_add_noise`.
- Section II-B (`main.tex:333-368`):
  - Walkable graph edges `ℰ` (lines 337-347) -> `maxDisplacement`, `IsFeasibleEdge`,
    `IsFeasibleTrajectory`, `isFeasibleEdge_comm`, `isFeasibleEdge_refl`,
    `isFeasibleEdge_of_convex`.
  - Equation (3) (`eq:transition_probability`, lines 350-367) -> `mobilityKernelWeight`,
    `mobilityPartition`, `transitionProb`, `transitionProb_nonneg`, `transitionProb_pos_iff`,
    `transitionProb_pos_of_isFeasibleTrajectory`, `sum_transitionProb_eq_one`.
-/

public section

namespace Papers.arxiv_2605_11037

open Complex Matrix
open scoped Real InnerProductSpace ComplexOrder

/-! ### Section II-A: MIMO-OFDM Array Steering and Multipath Channel -/

/-- Spatial phase exponent `-(2π / λ) ⟨u, R_q r_{q,n}⟩` for an antenna element at local
coordinate `r_n ∈ ℝ^d` transformed to global coordinates by `R_q : ℝ^d →ₗ[ℝ] ℝ^d` under
unit propagation direction `u ∈ ℝ^d` and carrier wavelength `λ`. -/
@[expose] noncomputable def steeringPhase {d : ℕ} (wavelength : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (rn : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(2 * Real.pi / wavelength) * ⟪u, Rq rn⟫_ℝ

lemma steeringPhase_def {d : ℕ} (wavelength : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (rn : EuclideanSpace ℝ (Fin d)) :
    steeringPhase wavelength u Rq rn = -(2 * Real.pi / wavelength) * ⟪u, Rq rn⟫_ℝ :=
  rfl

/-- General array steering vector `a_q(ϑ) ∈ ℂ^{N_ant}` from Equation (1) (`eq:general_steering`),
whose `n`-th component is `exp(-j (2π / λ) u(ϑ)^T R_q r_{q,n})`. -/
@[expose] noncomputable def steeringVector {d N_ant : ℕ} (wavelength : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d)) : Fin N_ant → ℂ :=
  fun n ↦ Complex.exp (↑(steeringPhase wavelength u Rq (r n)) * Complex.I)

lemma steeringVector_def {d N_ant : ℕ} (wavelength : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d)) :
    steeringVector wavelength u Rq r =
      fun n ↦ Complex.exp (↑(steeringPhase wavelength u Rq (r n)) * Complex.I) :=
  rfl

@[simp]
lemma steeringVector_apply {d N_ant : ℕ} (wavelength : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d)) (n : Fin N_ant) :
    steeringVector wavelength u Rq r n =
      Complex.exp (↑(steeringPhase wavelength u Rq (r n)) * Complex.I) :=
  rfl

/-- Every entry of the general array steering vector has unit complex modulus. -/
theorem norm_steeringVector_apply {d N_ant : ℕ} (wavelength : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d)) (n : Fin N_ant) :
    ‖steeringVector wavelength u Rq r n‖ = 1 := by
  rw [steeringVector_apply, Complex.norm_exp_ofReal_mul_I]

/-- The squared Euclidean norm of the general steering vector equals the number of antenna
elements `N_ant`. -/
theorem sum_norm_sq_steeringVector {d N_ant : ℕ} (wavelength : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d)) :
    ∑ n : Fin N_ant, ‖steeringVector wavelength u Rq r n‖ ^ 2 = (N_ant : ℝ) := by
  simp

/-- Elementary chord-arc inequality `‖exp(i α) - exp(i β)‖ ≤ |α - β|` for real phases `α, β`. -/
theorem norm_exp_ofReal_mul_I_sub_le (α β : ℝ) :
    ‖Complex.exp (↑α * Complex.I) - Complex.exp (↑β * Complex.I)‖ ≤ |α - β| := by
  have hfactor :
      Complex.exp (↑α * Complex.I) - Complex.exp (↑β * Complex.I) =
        Complex.exp (↑((α + β) / 2) * Complex.I) *
          (Complex.exp (↑((α - β) / 2) * Complex.I) -
            Complex.exp (↑(-((α - β) / 2)) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;>
      · congr 1
        push_cast
        ring
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsin :
      Complex.exp (↑((α - β) / 2) * Complex.I) -
          Complex.exp (↑(-((α - β) / 2)) * Complex.I) =
        2 * ↑(Real.sin ((α - β) / 2)) * Complex.I := by
    have h1 : Complex.exp (↑((α - β) / 2) * Complex.I) =
        ↑(Real.cos ((α - β) / 2)) + ↑(Real.sin ((α - β) / 2)) * Complex.I := by
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.exp_mul_I ((α - β) / 2 : ℂ)
    have h2 : Complex.exp (↑(-((α - β) / 2)) * Complex.I) =
        ↑(Real.cos (-((α - β) / 2))) + ↑(Real.sin (-((α - β) / 2))) * Complex.I := by
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.exp_mul_I (-((α - β) / 2) : ℂ)
    rw [h1, h2, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hsin, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_eq_abs]
  have habs : |Real.sin ((α - β) / 2)| ≤ |(α - β) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at habs
  linarith

/-- Each component of the array steering vector is Lipschitz continuous with respect to the
propagation direction vector `u`. -/
theorem norm_steeringVector_sub_le {d N_ant : ℕ} {wavelength : ℝ} (hw : 0 < wavelength)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d))
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d)) (n : Fin N_ant) :
    ‖steeringVector wavelength u₁ Rq r n - steeringVector wavelength u₂ Rq r n‖ ≤
      (2 * Real.pi / wavelength) * ‖Rq (r n)‖ * ‖u₁ - u₂‖ := by
  refine (norm_exp_ofReal_mul_I_sub_le _ _).trans ?_
  have hsub : steeringPhase wavelength u₁ Rq (r n) - steeringPhase wavelength u₂ Rq (r n) =
      -(2 * Real.pi / wavelength) * ⟪u₁ - u₂, Rq (r n)⟫_ℝ := by
    simp only [steeringPhase, inner_sub_left]
    ring
  rw [hsub, abs_mul, abs_neg]
  have hpos : 0 < 2 * Real.pi / wavelength := div_pos (by positivity) hw
  rw [abs_of_pos hpos, mul_assoc]
  gcongr
  exact (abs_real_inner_le_norm (u₁ - u₂) (Rq (r n))).trans (by rw [mul_comm])

/-- Two-dimensional azimuth unit direction vector `u(θ) = [cos θ, sin θ]^T ∈ ℝ^2` from
Section II-A (`main.tex:314`). -/
@[expose] noncomputable def azimuthDirection (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

lemma azimuthDirection_def (θ : ℝ) :
    azimuthDirection θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] :=
  rfl

@[simp]
lemma azimuthDirection_zero (θ : ℝ) : azimuthDirection θ 0 = Real.cos θ := rfl

@[simp]
lemma azimuthDirection_one (θ : ℝ) : azimuthDirection θ 1 = Real.sin θ := rfl

/-- The two-dimensional azimuth direction vector `u(θ) = [cos θ, sin θ]^T` has unit Euclidean
norm for every angle `θ ∈ ℝ`. -/
@[simp]
theorem norm_azimuthDirection (θ : ℝ) : ‖azimuthDirection θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 2, ‖azimuthDirection θ i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  rw [hsum, Real.sqrt_one]

/-- The 2D azimuth direction map `θ ↦ u(θ)` has chord length equal to `‖exp(i θ₁) - exp(i θ₂)‖`
and is therefore `1`-Lipschitz on `ℝ`. -/
theorem norm_azimuthDirection_sub_le (θ₁ θ₂ : ℝ) :
    ‖azimuthDirection θ₁ - azimuthDirection θ₂‖ ≤ |θ₁ - θ₂| := by
  have heq :
      ‖azimuthDirection θ₁ - azimuthDirection θ₂‖ =
        ‖Complex.exp (↑θ₁ * Complex.I) - Complex.exp (↑θ₂ * Complex.I)‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (azimuthDirection θ₁ - azimuthDirection θ₂) 0 = Real.cos θ₁ - Real.cos θ₂ := rfl
    have h1' : (azimuthDirection θ₁ - azimuthDirection θ₂) 1 = Real.sin θ₁ - Real.sin θ₂ := rfl
    rw [h0, h1']
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : Complex.exp (↑θ₁ * Complex.I) = ↑(Real.cos θ₁) + ↑(Real.sin θ₁) * Complex.I := by
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (θ₁ : ℂ)
    have h2 : Complex.exp (↑θ₂ * Complex.I) = ↑(Real.cos θ₂) + ↑(Real.sin θ₂) * Complex.I := by
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using Complex.exp_mul_I (θ₂ : ℂ)
    rw [h1, h2]
    have hsub :
        (↑(Real.cos θ₁) + ↑(Real.sin θ₁) * Complex.I) -
            (↑(Real.cos θ₂) + ↑(Real.sin θ₂) * Complex.I) =
          ↑(Real.cos θ₁ - Real.cos θ₂) + ↑(Real.sin θ₁ - Real.sin θ₂) * Complex.I := by
      push_cast
      ring
    rw [hsub, Complex.norm_add_mul_I]
  rw [heq]
  exact norm_exp_ofReal_mul_I_sub_le θ₁ θ₂

/-- Planar AP orientation matrix `R(ϕ_q) ∈ SO(2)` mapping local array coordinates into the global
2D floor frame (`main.tex:303, 316`). -/
@[expose] noncomputable def rotationMatrix2D (ϕq : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos ϕq, -Real.sin ϕq; Real.sin ϕq, Real.cos ϕq]

lemma rotationMatrix2D_def (ϕq : ℝ) :
    rotationMatrix2D ϕq = !![Real.cos ϕq, -Real.sin ϕq; Real.sin ϕq, Real.cos ϕq] :=
  rfl

/-- Linear transformation `R_q : ℝ^2 →ₗ[ℝ] ℝ^2` associated with AP orientation `ϕ_q` via
`Matrix.toEuclideanLin`. -/
@[expose] noncomputable def rotationLinearMap2D (ϕq : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin (rotationMatrix2D ϕq)

lemma rotationLinearMap2D_def (ϕq : ℝ) :
    rotationLinearMap2D ϕq = Matrix.toEuclideanLin (rotationMatrix2D ϕq) :=
  rfl

@[simp]
lemma rotationLinearMap2D_zero_coord (ϕq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotationLinearMap2D ϕq v 0 = Real.cos ϕq * v 0 - Real.sin ϕq * v 1 := by
  simp [rotationLinearMap2D, rotationMatrix2D, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct, Fin.sum_univ_two, sub_eq_add_neg, neg_mul]

@[simp]
lemma rotationLinearMap2D_one_coord (ϕq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotationLinearMap2D ϕq v 1 = Real.sin ϕq * v 0 + Real.cos ϕq * v 1 := by
  simp [rotationLinearMap2D, rotationMatrix2D, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    dotProduct, Fin.sum_univ_two]

/-- The 2D planar array rotation `R_q(ϕ_q)` preserves Euclidean norm. -/
theorem norm_rotationLinearMap2D (ϕq : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖rotationLinearMap2D ϕq v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs, rotationLinearMap2D_zero_coord,
    rotationLinearMap2D_one_coord]
  have htrig :
      (Real.cos ϕq * v 0 - Real.sin ϕq * v 1) ^ 2 +
          (Real.sin ϕq * v 0 + Real.cos ϕq * v 1) ^ 2 =
        (Real.cos ϕq ^ 2 + Real.sin ϕq ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    ring
  rw [htrig, Real.cos_sq_add_sin_sq, one_mul]

/-- At zero AP orientation `ϕ_q = 0`, `rotationLinearMap2D 0` is the identity map. -/
@[simp]
theorem rotationLinearMap2D_zero : rotationLinearMap2D 0 = LinearMap.id := by
  ext v i
  fin_cases i <;> simp

/-- Absolute azimuth angle `θ = (φ + ϕ_q) mod 2π ∈ [0, 2π)` relating the relative broadside
angle `φ` and known AP orientation `ϕ_q` (`main.tex:316`), defined via Mathlib's `toIcoMod`. -/
@[expose] noncomputable def absoluteAzimuthAngle (φ ϕq : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (φ + ϕq)

lemma absoluteAzimuthAngle_def (φ ϕq : ℝ) :
    absoluteAzimuthAngle φ ϕq = toIcoMod Real.two_pi_pos 0 (φ + ϕq) :=
  rfl

/-- The wrapped absolute azimuth angle lies in `[0, 2π)`. -/
theorem absoluteAzimuthAngle_mem_Ico (φ ϕq : ℝ) :
    absoluteAzimuthAngle φ ϕq ∈ Set.Ico 0 (2 * Real.pi) := by
  simpa [absoluteAzimuthAngle_def] using toIcoMod_mem_Ico' Real.two_pi_pos (φ + ϕq)

/-- In `Real.Angle`, `absoluteAzimuthAngle φ ϕ_q` agrees identically with `φ + ϕ_q`. -/
theorem absoluteAzimuthAngle_coe_angle (φ ϕq : ℝ) :
    (absoluteAzimuthAngle φ ϕq : Real.Angle) = ((φ + ϕq : ℝ) : Real.Angle) :=
  Real.Angle.coe_toIcoMod (φ + ϕq) 0

/-- Because `azimuthDirection` is `2π`-periodic, evaluating it at `absoluteAzimuthAngle φ ϕ_q`
equals evaluating it directly at `φ + ϕ_q`. -/
theorem azimuthDirection_absoluteAzimuthAngle (φ ϕq : ℝ) :
    azimuthDirection (absoluteAzimuthAngle φ ϕq) = azimuthDirection (φ + ϕq) := by
  ext i
  have hcoe := absoluteAzimuthAngle_coe_angle φ ϕq
  fin_cases i
  · calc
      azimuthDirection (absoluteAzimuthAngle φ ϕq) 0 =
          Real.cos (absoluteAzimuthAngle φ ϕq) := rfl
      _ = Real.Angle.cos (absoluteAzimuthAngle φ ϕq : Real.Angle) :=
          (Real.Angle.cos_coe _).symm
      _ = Real.Angle.cos ((φ + ϕq : ℝ) : Real.Angle) := by rw [hcoe]
      _ = Real.cos (φ + ϕq) := Real.Angle.cos_coe _
  · calc
      azimuthDirection (absoluteAzimuthAngle φ ϕq) 1 =
          Real.sin (absoluteAzimuthAngle φ ϕq) := rfl
      _ = Real.Angle.sin (absoluteAzimuthAngle φ ϕq : Real.Angle) :=
          (Real.Angle.sin_coe _).symm
      _ = Real.Angle.sin ((φ + ϕq : ℝ) : Real.Angle) := by rw [hcoe]
      _ = Real.sin (φ + ϕq) := Real.Angle.sin_coe _

/-- Uniform Linear Array (ULA) steering vector `a_q(φ)` with element spacing `Δ`, wavelength `λ`,
and relative broadside angle `φ` (`main.tex:314-315`):
`a_q(φ) = [1, exp(-j (2π/λ) Δ sin φ), ..., exp(-j (2π/λ) (N_ant - 1) Δ sin φ)]^T`. -/
@[expose] noncomputable def ulaSteeringVector {N_ant : ℕ} (wavelength spacing φ : ℝ) :
    Fin N_ant → ℂ :=
  fun n ↦ Complex.exp (↑(-(2 * Real.pi / wavelength) * ((n : ℕ) : ℝ) * spacing * Real.sin φ) *
    Complex.I)

lemma ulaSteeringVector_def {N_ant : ℕ} (wavelength spacing φ : ℝ) :
    ulaSteeringVector (N_ant := N_ant) wavelength spacing φ =
      fun n : Fin N_ant ↦ Complex.exp
        (↑(-(2 * Real.pi / wavelength) * ((n : ℕ) : ℝ) * spacing * Real.sin φ) * Complex.I) :=
  rfl

@[simp]
lemma ulaSteeringVector_apply {N_ant : ℕ} (wavelength spacing φ : ℝ) (n : Fin N_ant) :
    ulaSteeringVector (N_ant := N_ant) wavelength spacing φ n =
      Complex.exp (↑(-(2 * Real.pi / wavelength) * ((n : ℕ) : ℝ) * spacing * Real.sin φ) *
        Complex.I) :=
  rfl

/-- The first element (`n = 0`) of the ULA steering vector is `1`. -/
theorem ulaSteeringVector_zero {N_ant : ℕ} [NeZero N_ant] (wavelength spacing φ : ℝ) :
    ulaSteeringVector (N_ant := N_ant) wavelength spacing φ 0 = 1 := by
  simp [ulaSteeringVector]

/-- Local antenna element coordinates `(0, n Δ)` for a Uniform Linear Array with spacing `Δ`
along the second coordinate axis in 2D. -/
@[expose] noncomputable def ulaElementCoord {N_ant : ℕ} (spacing : ℝ) (n : Fin N_ant) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, ((n : ℕ) : ℝ) * spacing]

lemma ulaElementCoord_def {N_ant : ℕ} (spacing : ℝ) (n : Fin N_ant) :
    ulaElementCoord spacing n = WithLp.toLp 2 ![0, ((n : ℕ) : ℝ) * spacing] :=
  rfl

@[simp]
lemma ulaElementCoord_zero {N_ant : ℕ} (spacing : ℝ) (n : Fin N_ant) :
    ulaElementCoord spacing n 0 = 0 := rfl

@[simp]
lemma ulaElementCoord_one {N_ant : ℕ} (spacing : ℝ) (n : Fin N_ant) :
    ulaElementCoord spacing n 1 = ((n : ℕ) : ℝ) * spacing := rfl

/-- For a rotated Uniform Linear Array at orientation `ϕ_q` with local element positions
`(0, n Δ)` and absolute azimuth `θ = (φ + ϕ_q) mod 2π`, the general steering vector from
Equation (1) reduces identically to the relative ULA steering vector `ulaSteeringVector`
(`main.tex:314-316`). -/
theorem steeringVector_rotated_eq_ulaSteeringVector {N_ant : ℕ}
    (wavelength spacing φ ϕq : ℝ) :
    steeringVector wavelength (azimuthDirection (absoluteAzimuthAngle φ ϕq))
        (rotationLinearMap2D ϕq) (ulaElementCoord spacing) =
      ulaSteeringVector (N_ant := N_ant) wavelength spacing φ := by
  ext n
  rw [azimuthDirection_absoluteAzimuthAngle]
  simp only [steeringVector_apply, steeringPhase, ulaSteeringVector_apply]
  have hinner :
      ⟪azimuthDirection (φ + ϕq),
          rotationLinearMap2D ϕq (ulaElementCoord spacing n)⟫_ℝ =
        ((n : ℕ) : ℝ) * spacing * Real.sin φ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, azimuthDirection_zero, azimuthDirection_one,
      rotationLinearMap2D_zero_coord, rotationLinearMap2D_one_coord, ulaElementCoord_zero,
      ulaElementCoord_one, mul_zero, zero_sub, zero_add]
    have hsin : Real.sin φ = Real.sin ((φ + ϕq) - ϕq) := by ring_nf
    rw [hsin, Real.sin_sub]
    ring
  rw [hinner]
  ring_nf

/-- For a Uniform Linear Array with local element positions `(0, n Δ)` and identity array frame
(`ϕ_q = 0`), the general steering vector from Equation (1) reduces identically to the ULA
steering vector `ulaSteeringVector` (`main.tex:314-315`). -/
theorem steeringVector_eq_ulaSteeringVector {N_ant : ℕ} (wavelength spacing φ : ℝ) :
    steeringVector wavelength (azimuthDirection φ) LinearMap.id (ulaElementCoord spacing) =
      ulaSteeringVector (N_ant := N_ant) wavelength spacing φ := by
  have h := steeringVector_rotated_eq_ulaSteeringVector (N_ant := N_ant) wavelength spacing φ 0
  have hdir : azimuthDirection (absoluteAzimuthAngle φ 0) = azimuthDirection φ := by
    simpa [add_zero] using azimuthDirection_absoluteAzimuthAngle φ 0
  rwa [hdir, rotationLinearMap2D_zero] at h

/-- Noiseless dominant multipath channel vector on subcarrier `m` for AP `q` at time `t`,
summing `L` resolvable paths with complex gains `κ_ℓ`, delays `τ_ℓ`, direction vectors `u_ℓ`,
and subcarrier spacing `Δf` (`eq:channel`, `main.tex:319-329`). -/
@[expose] noncomputable def noiselessSubcarrierChannel {d N_ant L : ℕ} (wavelength Δf : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (κ : Fin L → ℂ) (τ : Fin L → ℝ) (u : Fin L → EuclideanSpace ℝ (Fin d))
    (m : ℕ) : Fin N_ant → ℂ :=
  fun n ↦ ∑ ℓ : Fin L,
    κ ℓ * Complex.exp (↑(-2 * Real.pi * (m : ℝ) * Δf * τ ℓ) * Complex.I) *
      steeringVector wavelength (u ℓ) Rq r n

lemma noiselessSubcarrierChannel_def {d N_ant L : ℕ} (wavelength Δf : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (κ : Fin L → ℂ) (τ : Fin L → ℝ) (u : Fin L → EuclideanSpace ℝ (Fin d))
    (m : ℕ) :
    noiselessSubcarrierChannel wavelength Δf Rq r κ τ u m =
      fun n ↦ ∑ ℓ : Fin L,
        κ ℓ * Complex.exp (↑(-2 * Real.pi * (m : ℝ) * Δf * τ ℓ) * Complex.I) *
          steeringVector wavelength (u ℓ) Rq r n :=
  rfl

@[simp]
lemma noiselessSubcarrierChannel_apply {d N_ant L : ℕ} (wavelength Δf : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (κ : Fin L → ℂ) (τ : Fin L → ℝ) (u : Fin L → EuclideanSpace ℝ (Fin d))
    (m : ℕ) (n : Fin N_ant) :
    noiselessSubcarrierChannel wavelength Δf Rq r κ τ u m n =
      ∑ ℓ : Fin L,
        κ ℓ * Complex.exp (↑(-2 * Real.pi * (m : ℝ) * Δf * τ ℓ) * Complex.I) *
          steeringVector wavelength (u ℓ) Rq r n :=
  rfl

/-- Array-domain channel vector `h_{t,q}^{(m)} ∈ ℂ^{N_ant}` on subcarrier `m` from Equation (2)
(`eq:channel`), combining the `L` multipath components and additive noise `noise`. -/
@[expose] noncomputable def subcarrierChannel {d N_ant L : ℕ} (wavelength Δf : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (κ : Fin L → ℂ) (τ : Fin L → ℝ) (u : Fin L → EuclideanSpace ℝ (Fin d))
    (noise : Fin N_ant → ℂ) (m : ℕ) : Fin N_ant → ℂ :=
  fun n ↦ noiselessSubcarrierChannel wavelength Δf Rq r κ τ u m n + noise n

@[simp]
lemma subcarrierChannel_apply {d N_ant L : ℕ} (wavelength Δf : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (κ : Fin L → ℂ) (τ : Fin L → ℝ) (u : Fin L → EuclideanSpace ℝ (Fin d))
    (noise : Fin N_ant → ℂ) (m : ℕ) (n : Fin N_ant) :
    subcarrierChannel wavelength Δf Rq r κ τ u noise m n =
      noiselessSubcarrierChannel wavelength Δf Rq r κ τ u m n + noise n :=
  rfl

/-- Noiseless stacked MIMO-OFDM channel matrix `H_{t,q}^{\mathrm{dom}} ∈ ℂ^{N_ant × N_sub}`
whose `m`-th column is `noiselessSubcarrierChannel ... m.val`. -/
@[expose] noncomputable def noiselessChannelMatrix {d N_ant N_sub L : ℕ} (wavelength Δf : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (κ : Fin L → ℂ) (τ : Fin L → ℝ) (u : Fin L → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N_ant) (Fin N_sub) ℂ :=
  Matrix.of fun n m ↦ noiselessSubcarrierChannel wavelength Δf Rq r κ τ u (m : ℕ) n

@[simp]
lemma noiselessChannelMatrix_apply {d N_ant N_sub L : ℕ} (wavelength Δf : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (κ : Fin L → ℂ) (τ : Fin L → ℝ) (u : Fin L → EuclideanSpace ℝ (Fin d))
    (n : Fin N_ant) (m : Fin N_sub) :
    noiselessChannelMatrix wavelength Δf Rq r κ τ u n m =
      noiselessSubcarrierChannel wavelength Δf Rq r κ τ u (m : ℕ) n :=
  rfl

/-- Stacked MIMO-OFDM CSI matrix `H_{t,q} = [h_{t,q}^{(0)}, ..., h_{t,q}^{(N_sub - 1)}]` in
`ℂ^{N_ant × N_sub}` (`main.tex:332`). -/
@[expose] noncomputable def channelMatrix {d N_ant N_sub L : ℕ} (wavelength Δf : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (κ : Fin L → ℂ) (τ : Fin L → ℝ) (u : Fin L → EuclideanSpace ℝ (Fin d))
    (noise : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    Matrix (Fin N_ant) (Fin N_sub) ℂ :=
  Matrix.of fun n m ↦ subcarrierChannel wavelength Δf Rq r κ τ u (fun k ↦ noise k m) (m : ℕ) n

/-- The stacked CSI matrix decomposes additively into the noiseless multipath channel matrix plus
the measurement-noise matrix (`eq:channel`, `main.tex:319-332`). -/
theorem channelMatrix_eq_add_noise {d N_ant N_sub L : ℕ} (wavelength Δf : ℝ)
    (Rq : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : Fin N_ant → EuclideanSpace ℝ (Fin d))
    (κ : Fin L → ℂ) (τ : Fin L → ℝ) (u : Fin L → EuclideanSpace ℝ (Fin d))
    (noise : Matrix (Fin N_ant) (Fin N_sub) ℂ) :
    channelMatrix wavelength Δf Rq r κ τ u noise =
      noiselessChannelMatrix wavelength Δf Rq r κ τ u + noise := by
  ext n m
  rfl

/-! ### Section II-B: Floor-Plan-Constrained Spatial Graph and Markov Mobility Kernel -/

/-- Maximum single-step physical displacement `D_m = v_max * δ` within one CSI sampling interval
`δ` under maximum walking speed `v_max` (`main.tex:337`). -/
@[expose] def maxDisplacement (vMax δ : ℝ) : ℝ := vMax * δ

@[simp]
lemma maxDisplacement_def (vMax δ : ℝ) : maxDisplacement vMax δ = vMax * δ := rfl

/-- Feasible spatial transition edge relation `(p_i, p_j) ∈ ℰ` from Section II-B
(`main.tex:338-347`), requiring Euclidean displacement `‖p_i - p_j‖_2 ≤ D_m` and line-of-sight
walkability `segment ℝ p_i p_j ⊆ ℛ` inside the walkable region `ℛ ⊆ ℝ^2`. -/
@[expose] def IsFeasibleEdge {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm : ℝ) (i j : Fin N) : Prop :=
  ‖p i - p j‖ ≤ Dm ∧ segment ℝ (p i) (p j) ⊆ walkableRegion

lemma isFeasibleEdge_def {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm : ℝ) (i j : Fin N) :
    IsFeasibleEdge p walkableRegion Dm i j =
      (‖p i - p j‖ ≤ Dm ∧ segment ℝ (p i) (p j) ⊆ walkableRegion) :=
  rfl

@[simp]
lemma isFeasibleEdge_iff {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm : ℝ) (i j : Fin N) :
    IsFeasibleEdge p walkableRegion Dm i j ↔
      ‖p i - p j‖ ≤ Dm ∧ segment ℝ (p i) (p j) ⊆ walkableRegion :=
  Iff.rfl

/-- Feasibility predicate for a discrete trajectory `x : Fin (m + 1) → Fin N` requiring every
consecutive transition `(x_t, x_{t+1})` to belong to the walkable spatial graph edge set `ℰ`. -/
@[expose] def IsFeasibleTrajectory {N m : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm : ℝ)
    (x : Fin (m + 1) → Fin N) : Prop :=
  ∀ t : Fin m, IsFeasibleEdge p walkableRegion Dm (x t.castSucc) (x t.succ)

@[simp]
lemma isFeasibleTrajectory_iff {N m : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm : ℝ)
    (x : Fin (m + 1) → Fin N) :
    IsFeasibleTrajectory p walkableRegion Dm x ↔
      ∀ t : Fin m, IsFeasibleEdge p walkableRegion Dm (x t.castSucc) (x t.succ) :=
  Iff.rfl

/-- The feasible spatial edge relation `ℰ` is symmetric. -/
theorem isFeasibleEdge_comm {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm : ℝ) (i j : Fin N) :
    IsFeasibleEdge p walkableRegion Dm i j ↔ IsFeasibleEdge p walkableRegion Dm j i := by
  simp only [isFeasibleEdge_iff, norm_sub_rev, segment_symm]

/-- Every valid spatial node `p_i ∈ ℛ` admits a feasible self-transition `(p_i, p_i) ∈ ℰ`
whenever `D_m ≥ 0`. -/
theorem isFeasibleEdge_refl {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) {Dm : ℝ} (hDm : 0 ≤ Dm)
    {i : Fin N} (hi : p i ∈ walkableRegion) :
    IsFeasibleEdge p walkableRegion Dm i i := by
  refine ⟨by simpa using hDm, ?_⟩
  rw [segment_same]
  exact Set.singleton_subset_iff.mpr hi

/-- In a convex walkable region `ℛ` containing all spatial nodes `p_i`, edge feasibility
reduces purely to the speed-bound condition `‖p_i - p_j‖_2 ≤ D_m`. -/
theorem isFeasibleEdge_of_convex {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    {walkableRegion : Set (EuclideanSpace ℝ (Fin 2))} (hconv : Convex ℝ walkableRegion)
    (hp : ∀ i, p i ∈ walkableRegion) (Dm : ℝ) (i j : Fin N) :
    IsFeasibleEdge p walkableRegion Dm i j ↔ ‖p i - p j‖ ≤ Dm :=
  ⟨And.left, fun hnorm ↦ ⟨hnorm, hconv.segment_subset (hp i) (hp j)⟩⟩

/-- Unnormalized Gaussian distance kernel `exp(-‖p_i - p_j‖_2^2 / (2 σ_m^2))` for the mobility
prior (`eq:transition_probability`, `main.tex:355-358`). -/
@[expose] noncomputable def mobilityKernelWeight {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (σm : ℝ) (i j : Fin N) : ℝ :=
  Real.exp (-‖p i - p j‖ ^ 2 / (2 * σm ^ 2))

lemma mobilityKernelWeight_def {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (σm : ℝ) (i j : Fin N) :
    mobilityKernelWeight p σm i j = Real.exp (-‖p i - p j‖ ^ 2 / (2 * σm ^ 2)) :=
  rfl

/-- The unnormalized Gaussian mobility weight is strictly positive for all node pairs `(i, j)`. -/
theorem mobilityKernelWeight_pos {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (σm : ℝ) (i j : Fin N) :
    0 < mobilityKernelWeight p σm i j :=
  Real.exp_pos _

/-- Row partition function `Z_i = ∑_{k : (p_i, p_k) ∈ ℰ} exp(-‖p_i - p_k‖_2^2 / (2 σ_m^2))`
from Section II-B (`main.tex:367`). -/
@[expose] noncomputable def mobilityPartition {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm σm : ℝ) (i : Fin N) : ℝ :=
  by
    classical
    exact ∑ k : Fin N, if IsFeasibleEdge p walkableRegion Dm i k then
      mobilityKernelWeight p σm i k else 0

/-- The row partition function `Z_i` is strictly positive whenever node `i` has at least one
feasible outgoing edge `(p_i, p_k) ∈ ℰ`. -/
theorem mobilityPartition_pos {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm σm : ℝ) (i : Fin N)
    (hfe : ∃ k : Fin N, IsFeasibleEdge p walkableRegion Dm i k) :
    0 < mobilityPartition p walkableRegion Dm σm i := by
  classical
  rcases hfe with ⟨k₀, hk₀⟩
  unfold mobilityPartition
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · split_ifs
    · exact le_of_lt (mobilityKernelWeight_pos p σm i k)
    · exact le_rfl
  · simp only [hk₀, ↓reduceIte]
    exact mobilityKernelWeight_pos p σm i k₀

/-- First-order Markov transition probability `P_{ij} = ℙ(x_t = p_j | x_{t-1} = p_i)` from
Equation (3) (`eq:transition_probability`, `main.tex:350-366`). -/
@[expose] noncomputable def transitionProb {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm σm : ℝ) (i j : Fin N) : ℝ :=
  by
    classical
    exact if IsFeasibleEdge p walkableRegion Dm i j then
      mobilityKernelWeight p σm i j / mobilityPartition p walkableRegion Dm σm i
    else 0

/-- All entries of the transition probability matrix `P_{ij}` are non-negative. -/
theorem transitionProb_nonneg {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm σm : ℝ) (i j : Fin N) :
    0 ≤ transitionProb p walkableRegion Dm σm i j := by
  classical
  unfold transitionProb
  split_ifs with hij
  · exact div_nonneg (le_of_lt (mobilityKernelWeight_pos p σm i j))
      (le_of_lt (mobilityPartition_pos p walkableRegion Dm σm i ⟨j, hij⟩))
  · exact le_rfl

/-- A transition probability `P_{ij}` is strictly positive if and only if `(p_i, p_j) ∈ ℰ`. -/
theorem transitionProb_pos_iff {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm σm : ℝ) (i j : Fin N) :
    0 < transitionProb p walkableRegion Dm σm i j ↔
      IsFeasibleEdge p walkableRegion Dm i j := by
  classical
  unfold transitionProb
  split_ifs with hij
  · refine ⟨fun _ ↦ hij, fun _ ↦ ?_⟩
    exact div_pos (mobilityKernelWeight_pos p σm i j)
      (mobilityPartition_pos p walkableRegion Dm σm i ⟨j, hij⟩)
  · refine ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ (hij h).elim⟩

/-- Infeasible transitions `(p_i, p_j) ∉ ℰ` receive zero Markov transition probability. -/
theorem transitionProb_eq_zero_of_not_feasible {N : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm σm : ℝ) {i j : Fin N}
    (hnfe : ¬ IsFeasibleEdge p walkableRegion Dm i j) :
    transitionProb p walkableRegion Dm σm i j = 0 := by
  classical
  unfold transitionProb
  simp only [hnfe, ↓reduceIte]

/-- Every transition along a feasible trajectory has strictly positive Markov probability
(so `Real.log (P_{x_{t-1}, x_t})` is evaluated only on strictly positive arguments). -/
theorem transitionProb_pos_of_isFeasibleTrajectory {N m : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm σm : ℝ)
    {x : Fin (m + 1) → Fin N} (hx : IsFeasibleTrajectory p walkableRegion Dm x) (t : Fin m) :
    0 < transitionProb p walkableRegion Dm σm (x t.castSucc) (x t.succ) :=
  (transitionProb_pos_iff p walkableRegion Dm σm (x t.castSucc) (x t.succ)).2 (hx t)

/-- Row-stochasticity of the mobility transition kernel (`main.tex:367`): for any node `i` with
at least one feasible edge in `ℰ`, the outgoing transition probabilities sum to `1`:
`∑_{j=1}^N P_{ij} = 1`. -/
theorem sum_transitionProb_eq_one {N : ℕ} (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) (Dm σm : ℝ) (i : Fin N)
    (hfe : ∃ k : Fin N, IsFeasibleEdge p walkableRegion Dm i k) :
    ∑ j : Fin N, transitionProb p walkableRegion Dm σm i j = 1 := by
  classical
  have hZ : 0 < mobilityPartition p walkableRegion Dm σm i :=
    mobilityPartition_pos p walkableRegion Dm σm i hfe
  have hsum :
      (∑ j : Fin N, transitionProb p walkableRegion Dm σm i j) =
        (∑ j : Fin N, if IsFeasibleEdge p walkableRegion Dm i j then
          mobilityKernelWeight p σm i j else 0) /
          mobilityPartition p walkableRegion Dm σm i := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold transitionProb
    split_ifs <;> simp
  rw [hsum]
  exact div_self (ne_of_gt hZ)

/-- Corollary of `sum_transitionProb_eq_one`: whenever all spatial nodes lie in the walkable
region `ℛ` and `D_m ≥ 0`, every row of the transition matrix `P` sums to `1` without any extra
degree assumption. -/
theorem sum_transitionProb_eq_one_of_mem_walkable {N : ℕ}
    (p : Fin N → EuclideanSpace ℝ (Fin 2))
    (walkableRegion : Set (EuclideanSpace ℝ (Fin 2))) {Dm : ℝ} (hDm : 0 ≤ Dm) (σm : ℝ)
    {i : Fin N} (hi : p i ∈ walkableRegion) :
    ∑ j : Fin N, transitionProb p walkableRegion Dm σm i j = 1 :=
  sum_transitionProb_eq_one p walkableRegion Dm σm i
    ⟨i, isFeasibleEdge_refl p walkableRegion hDm hi⟩

end Papers.arxiv_2605_11037
