module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Kun Xu, "Wave-Particle
   Decomposition for Kinetic Equations I: Theory and Numerics", arXiv:2606.26915 (v1),
   https://arxiv.org/abs/2606.26915v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.KineticFlux
public import PaperLib.NumericalAnalysis.FiniteVolume.VanLeerLimiter
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2606_26915.MomentHydrodynamics
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Wave-Particle Finite-Volume Scheme and Macro-Micro Discretization

This module formalizes Section 3 and the Section 5.2 discrete 2D grid identities of Liu and Xu
(`arXiv:2606.26915v1`, `wpd.tex`), covering:
- Cell-local acoustic evolution time scale and local kinetic horizon
  $\mathcal{T}_i^n = \mathrm{CFL}_l \Delta t_{i,\mathrm{loc}}^n$ (`eq:algorithm_local_horizon`)
  together with its specialization to a uniform two-dimensional rectangular grid (`wpd.tex`,
  Section 5.2).
- Conservative finite-volume update (`eq:fv_update_total`), discrete global conservation across
  antisymmetric interior interfaces, and discrete total mass $M_h = \sum_{i,j} \rho_{ij}
  \Delta x \Delta y$ (`wpd.tex`, Section 5.2).
- Gas-kinetic $(d+2)\times(d+2)$ moment-matrix spatial slope matching and conservation
  compatibility (`eq:gks_A_definition`–`eq:gks_derivative_coefficients`), exact finite-horizon
  derivation and step time-averaging of the wave interface distribution
  (`eq:wave_interface_distribution`–`eq:wave_combined_coeffs`), power-law viscosity closure
  (`eq:viscosity_law`), and Remark 1 on single counting of viscosity
  (`eq:effective_wave_transport`).
- Second-order van Leer slope reconstruction (`eq:vanleer_limiter`) and TVD bounds.
- Positive particle injection source (`eq:positive_particle_source`, `eq:particle_source_state`),
  deterministic $S_N$ upwind transport, exponential relaxation-source convex update, and quadrature
  moment closure (`eq:sn_particle_flux`–`eq:sn_particle_moments`), Monte Carlo free streaming,
  survival/absorption probabilities, and expected source moments (`eq:mc_streaming`–
  `eq:mc_source_moment`), moving-horizon chasing survival integral and frozen reduction
  (`eq:chasing_root`–`eq:frozen_chasing_probability`), and conservative macro-micro residual
  reconstruction (`eq:wave_residual_reconstruction`).
-/

public section

namespace Papers.arxiv_2606_26915

open MeasureTheory NumericalAnalysis.FiniteVolume intervalIntegral

section LocalHorizonAndConservativeUpdate

/-- Cell-local acoustic evolution time scale (`wpd.tex`, Eq. `(eq:algorithm_local_horizon)`):
$$\Delta t_{i,\mathrm{loc}}^n
= \left[\frac{1}{|\Omega_i|} \sum_{j \in N(i)} |\Gamma_{ij}|
  \left(|\boldsymbol{u}_i^n \cdot \boldsymbol{n}_{ij}| + a_i^n\right)\right]^{-1}.$$ -/
noncomputable def localEvolutionTime {ι : Type*} (s : Finset ι) (vol : ℝ)
    (area normalSpeed : ι → ℝ) (acousticSpeed : ℝ) : ℝ :=
  ((1 / vol) * ∑ j ∈ s, area j * (|normalSpeed j| + acousticSpeed))⁻¹

theorem localEvolutionTime_def {ι : Type*} (s : Finset ι) (vol : ℝ)
    (area normalSpeed : ι → ℝ) (acousticSpeed : ℝ) :
    localEvolutionTime s vol area normalSpeed acousticSpeed =
      ((1 / vol) * ∑ j ∈ s, area j * (|normalSpeed j| + acousticSpeed))⁻¹ := by
  unfold localEvolutionTime; rfl

/-- Strict positivity of `localEvolutionTime` on a positive-volume cell with positive outward
characteristic speed sum (`wpd.tex`, Eq. `(eq:algorithm_local_horizon)`). -/
theorem localEvolutionTime_pos {ι : Type*} {s : Finset ι} {vol : ℝ}
    {area normalSpeed : ι → ℝ} {acousticSpeed : ℝ}
    (hvol : 0 < vol)
    (hflux : 0 < ∑ j ∈ s, area j * (|normalSpeed j| + acousticSpeed)) :
    0 < localEvolutionTime s vol area normalSpeed acousticSpeed := by
  unfold localEvolutionTime
  exact inv_pos.mpr (mul_pos (one_div_pos.mpr hvol) hflux)

/-- Cell-local kinetic horizon $\mathcal{T}_i^n = \mathrm{CFL}_l\,\Delta t_{i,\mathrm{loc}}^n$
(`wpd.tex`, Eq. `(eq:algorithm_local_horizon)`). -/
def cellLocalHorizon (cflL dtLoc : ℝ) : ℝ :=
  cflL * dtLoc

/-- Reference horizon on a uniform two-dimensional rectangular grid (`wpd.tex`, Section 5.2):
$$\mathcal{T} = \frac{\mathrm{CFL}_l\,\Delta x\Delta y}
{\Delta y\,|\xi|_{\max} + \Delta x\,|\eta|_{\max}}.$$ -/
noncomputable def uniformRect2DHorizon (cflL dx dy xiMax etaMax : ℝ) : ℝ :=
  cflL * dx * dy / (dy * |xiMax| + dx * |etaMax|)

/-- Equivalence of `cellLocalHorizon` on a two-direction rectangular cell of area $\Delta x\Delta y$
with directional face lengths $(\Delta y, \Delta x)$ and reference speeds
$(|\xi|_{\max}, |\eta|_{\max})$ to `uniformRect2DHorizon` (`wpd.tex`, Section 5.2). -/
theorem cellLocalHorizon_uniformRect2D (cflL dx dy xiMax etaMax : ℝ) :
    cellLocalHorizon cflL
      (localEvolutionTime (Finset.univ : Finset (Fin 2)) (dx * dy)
        (fun dir ↦ if dir = 0 then dy else dx)
        (fun dir ↦ if dir = 0 then xiMax else etaMax) 0) =
      uniformRect2DHorizon cflL dx dy xiMax etaMax := by
  unfold cellLocalHorizon localEvolutionTime uniformRect2DHorizon
  rw [Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.reduceEq, add_zero]
  field_simp

/-- Strict positivity of the uniform 2D rectangular cell horizon for positive mesh spacings
$\Delta x, \Delta y > 0$, $\mathrm{CFL}_l > 0$, and non-degenerate reference speed
$\Delta y\,|\xi|_{\max} + \Delta x\,|\eta|_{\max} > 0$ (`wpd.tex`, Section 5.2). -/
theorem uniformRect2DHorizon_pos {cflL dx dy xiMax etaMax : ℝ}
    (hcfl : 0 < cflL) (hdx : 0 < dx) (hdy : 0 < dy)
    (hspeed : 0 < dy * |xiMax| + dx * |etaMax|) :
    0 < uniformRect2DHorizon cflL dx dy xiMax etaMax := by
  unfold uniformRect2DHorizon
  exact div_pos (mul_pos (mul_pos hcfl hdx) hdy) hspeed

/-- Conservative finite-volume update for total cell-averaged variables
(`wpd.tex`, Eq. `(eq:fv_update_total)`):
$$\mathbf{U}_i^{n+1} = \mathbf{U}_i^n - \frac{\Delta t}{|\Omega_i|}
  \sum_{j \in N(i)} \left(\mathbf{F}_{\mathcal{W},ij} + \mathbf{F}_{\mathcal{P},ij}\right)
  |\Gamma_{ij}|.$$ -/
noncomputable def fvConservativeUpdate {ι : Type*} (neighbors : Finset ι)
    (U dt vol : ℝ) (waveFlux particleFlux area : ι → ℝ) : ℝ :=
  U - (dt / vol) * ∑ j ∈ neighbors, (waveFlux j + particleFlux j) * area j

theorem fvConservativeUpdate_def {ι : Type*} (neighbors : Finset ι)
    (U dt vol : ℝ) (waveFlux particleFlux area : ι → ℝ) :
    fvConservativeUpdate neighbors U dt vol waveFlux particleFlux area =
      U - (dt / vol) * ∑ j ∈ neighbors, (waveFlux j + particleFlux j) * area j := by
  unfold fvConservativeUpdate; rfl

/-- Discrete total mass on a uniform two-dimensional rectangular grid
(`wpd.tex`, Section 5.2): $M_h = \sum_{i,j} \rho_{ij} \Delta x \Delta y$. -/
def discreteTotalMass2D {ι : Type*} (cells : Finset ι) (ρ : ι → ℝ) (dx dy : ℝ) : ℝ :=
  ∑ idx ∈ cells, ρ idx * dx * dy

/-- On a unit-area domain $(|I|\Delta x\Delta y = 1)$ with uniform density $\rho_0$, the discrete
total mass equals $\rho_0$ (`wpd.tex`, Section 5.2, $M_0 = 1$ for $\rho_0 = 1$). -/
theorem discreteTotalMass2D_uniform {ι : Type*} (cells : Finset ι) (ρ0 dx dy : ℝ)
    (harea : (cells.card : ℝ) * dx * dy = 1) :
    discreteTotalMass2D cells (fun _ ↦ ρ0) dx dy = ρ0 := by
  unfold discreteTotalMass2D
  rw [Finset.sum_const, nsmul_eq_mul]
  calc
    (cells.card : ℝ) * (ρ0 * dx * dy) = ρ0 * ((cells.card : ℝ) * dx * dy) := by ring
    _ = ρ0 * 1 := by rw [harea]
    _ = ρ0 := mul_one ρ0

/-- Discrete global conservation (`wpd.tex`, Section 3.1): if interface fluxes satisfy
antisymmetry $F_{ij} = -F_{ji}$ and face areas satisfy symmetry $|\Gamma_{ij}| = |\Gamma_{ji}|$
across all pairs in a closed finite mesh with non-zero cell volumes, then the volume-weighted
sum of conservative updates equals the initial total integral. -/
theorem discrete_global_conservation {ι : Type*} (cells : Finset ι)
    (U vol : ι → ℝ) (waveFlux particleFlux area : ι → ι → ℝ) (dt : ℝ)
    (hvol : ∀ i ∈ cells, vol i ≠ 0)
    (harea_symm : ∀ i ∈ cells, ∀ j ∈ cells, area i j = area j i)
    (hW_anti : ∀ i ∈ cells, ∀ j ∈ cells, waveFlux i j = -waveFlux j i)
    (hP_anti : ∀ i ∈ cells, ∀ j ∈ cells, particleFlux i j = -particleFlux j i) :
    (∑ i ∈ cells, vol i *
      fvConservativeUpdate cells (U i) dt (vol i) (waveFlux i) (particleFlux i) (area i)) =
      ∑ i ∈ cells, vol i * U i := by
  unfold fvConservativeUpdate
  have hterm : ∀ i ∈ cells,
      vol i * (U i - (dt / vol i) *
        ∑ j ∈ cells, (waveFlux i j + particleFlux i j) * area i j) =
      vol i * U i -
        dt * ∑ j ∈ cells, (waveFlux i j + particleFlux i j) * area i j := by
    intro i hi
    have hvi : vol i ≠ 0 := hvol i hi
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hflux_zero :
      (∑ i ∈ cells, ∑ j ∈ cells, (waveFlux i j + particleFlux i j) * area i j) = 0 := by
    have hdouble :
        (∑ i ∈ cells, ∑ j ∈ cells, (waveFlux i j + particleFlux i j) * area i j) +
        (∑ i ∈ cells, ∑ j ∈ cells, (waveFlux i j + particleFlux i j) * area i j) = 0 := by
      conv_lhs =>
        rhs
        rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hW_anti i hi j hj, hP_anti i hi j hj, harea_symm i hi j hj]
      ring
    linarith
  rw [hflux_zero, mul_zero, sub_zero]

end LocalHorizonAndConservativeUpdate

section GKSWaveFluxAndViscosityCounting

/-- Vector of conservative collision invariants
$\boldsymbol{\psi}(\boldsymbol{\xi}) = \bigl(1, \xi_1, \dots, \xi_d,
\frac{1}{2}\lVert\boldsymbol{\xi}\rVert^2\bigr)^T \in \mathbb{R}^{d+2}$
(`wpd.tex`, Section 2.1 & Section 3.1). -/
noncomputable def collisionInvariantVec {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    Fin (d + 2) → ℝ :=
  Fin.cases (collisionInvariantMass ξ)
    (Fin.lastCases (collisionInvariantEnergy ξ) fun m ↦ collisionInvariantMomentum m ξ)

@[simp]
theorem collisionInvariantVec_zero {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    collisionInvariantVec ξ 0 = 1 := by
  unfold collisionInvariantVec
  simp [collisionInvariantMass_def]

@[simp]
theorem collisionInvariantVec_succ_castSucc {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    collisionInvariantVec ξ m.castSucc.succ = ξ.ofLp m := by
  unfold collisionInvariantVec
  simp [collisionInvariantMomentum_def]

@[simp]
theorem collisionInvariantVec_last {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    collisionInvariantVec ξ (Fin.last (d + 1)) = (1 / 2 : ℝ) * ‖ξ‖ ^ 2 := by
  unfold collisionInvariantVec
  rw [← Fin.succ_last, Fin.cases_succ, Fin.lastCases_last, collisionInvariantEnergy_def]

/-- Microscopic GKS polynomial derivative expansion $a(\boldsymbol{\xi}) =
\boldsymbol{\lambda} \cdot \boldsymbol{\psi}(\boldsymbol{\xi})$
(`wpd.tex`, Eq. `(eq:gks_derivative_basis)`). -/
noncomputable def gksExpansionSlope {d : ℕ} (lam : Fin (d + 2) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ q : Fin (d + 2), lam q * collisionInvariantVec ξ q

/-- Symmetric $(d+2)\times(d+2)$ GKS conservative moment matrix
$\mathbf{M}_{ij} = \langle \boldsymbol{\psi}\boldsymbol{\psi}^T \mathcal{G}_{ij}^0 \rangle$
(`wpd.tex`, Section 3.1, line 612). -/
noncomputable def gksMomentMatrix {d : ℕ} (G0 : EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  Matrix.of fun p q ↦
    velocityMoment (fun ξ ↦ collisionInvariantVec ξ p * collisionInvariantVec ξ q * G0 ξ)

/-- Symmetry of the GKS moment matrix $\mathbf{M}_{ij}^T = \mathbf{M}_{ij}$. -/
theorem gksMomentMatrix_isSymm {d : ℕ} (G0 : EuclideanSpace ℝ (Fin d) → ℝ) :
    (gksMomentMatrix G0).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]
  intro p q
  unfold gksMomentMatrix
  simp only [Matrix.of_apply]
  congr 1
  ext ξ
  ring

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs_int, hfs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]; exact hfa.add hfs_int
    · simp_rw [Finset.sum_insert ha]; rw [MeasureTheory.integral_add hfa hfs_int, hfs_eq]

/-- Action of `gksMomentMatrix` on a slope vector $\boldsymbol{\lambda}$ equals the velocity moment
$\langle \boldsymbol{\psi} (\boldsymbol{\lambda}\cdot\boldsymbol{\psi})\mathcal{G}_{ij}^0 \rangle$
(`wpd.tex`, Eqs. `(eq:gks_derivative_basis)`–`(eq:gks_spatial_derivative_coefficients)`). -/
theorem gksMomentMatrix_mulVec {d : ℕ} {G0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ p q : Fin (d + 2),
      Integrable (fun ξ ↦ collisionInvariantVec ξ p * collisionInvariantVec ξ q * G0 ξ) volume)
    (lam : Fin (d + 2) → ℝ) (p : Fin (d + 2)) :
    (gksMomentMatrix G0).mulVec lam p =
      velocityMoment (fun ξ ↦ collisionInvariantVec ξ p * (gksExpansionSlope lam ξ * G0 ξ)) := by
  unfold gksMomentMatrix gksExpansionSlope
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, velocityMoment_def]
  have hterm : ∀ q : Fin (d + 2),
      (∫ ξ, collisionInvariantVec ξ p * collisionInvariantVec ξ q * G0 ξ) * lam q =
        ∫ ξ, lam q * (collisionInvariantVec ξ p * collisionInvariantVec ξ q * G0 ξ) := by
    intro q
    rw [mul_comm, ← MeasureTheory.integral_const_mul]
  simp_rw [hterm]
  obtain ⟨_, hsum_eq⟩ :=
    integrable_finset_sum_real Finset.univ fun q _ ↦ (hint p q).const_mul (lam q)
  rw [← hsum_eq]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- GKS spatial derivative moment-matching characterization
(`wpd.tex`, Eq. `(eq:gks_spatial_derivative_coefficients)`):
$\mathbf{M}_{ij}\boldsymbol{\lambda}_{m,ij} = \partial_{x_m}\mathbf{U}_{ij}^0$ holds if and only
if the microscopic slope $a_{m,ij} = \boldsymbol{\lambda}_{m,ij}\cdot\boldsymbol{\psi}$ reproduces
every conservative spatial derivative moment $\langle \psi_p a_{m,ij} \mathcal{G}_{ij}^0 \rangle
= \partial_{x_m} U_{ij,p}^0$. -/
theorem gks_spatial_moment_matching {d : ℕ} {G0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ p q : Fin (d + 2),
      Integrable (fun ξ ↦ collisionInvariantVec ξ p * collisionInvariantVec ξ q * G0 ξ) volume)
    (lamM dUm : Fin (d + 2) → ℝ) :
    (gksMomentMatrix G0).mulVec lamM = dUm ↔
      ∀ p : Fin (d + 2),
        velocityMoment (fun ξ ↦ collisionInvariantVec ξ p * (gksExpansionSlope lamM ξ * G0 ξ)) =
          dUm p := by
  rw [funext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [gksMomentMatrix_mulVec hint lamM p]

/-- GKS temporal derivative compatibility characterization
(`wpd.tex`, Eq. `(eq:gks_derivative_coefficients)`): the conservation compatibility condition
$\bigl\langle \boldsymbol{\psi}\bigl(a_{t,ij}\mathcal{G}_{ij}^0 +
(\sum_{m=1}^d \xi_m a_{m,ij})\mathcal{G}_{ij}^0\bigr)\bigr\rangle = \mathbf{0}$ is equivalent to
the linear system
$$\mathbf{M}_{ij}\boldsymbol{\lambda}_{t,ij}
= -\left\langle \boldsymbol{\psi}\left(\sum_{m=1}^d \xi_m a_{m,ij}\right)
  \mathcal{G}_{ij}^0 \right\rangle.$$ -/
theorem gks_temporal_compatibility_iff {d : ℕ} {G0 : EuclideanSpace ℝ (Fin d) → ℝ}
    (hintM : ∀ p q : Fin (d + 2),
      Integrable (fun ξ ↦ collisionInvariantVec ξ p * collisionInvariantVec ξ q * G0 ξ) volume)
    (lamX : Fin d → Fin (d + 2) → ℝ)
    (hintX : ∀ p : Fin (d + 2),
      Integrable (fun ξ ↦ collisionInvariantVec ξ p *
        ((∑ m : Fin d, ξ.ofLp m * gksExpansionSlope (lamX m) ξ) * G0 ξ)) volume)
    (lamT : Fin (d + 2) → ℝ) :
    (∀ p : Fin (d + 2),
      velocityMoment (fun ξ ↦ collisionInvariantVec ξ p *
        ((gksExpansionSlope lamT ξ +
          ∑ m : Fin d, ξ.ofLp m * gksExpansionSlope (lamX m) ξ) * G0 ξ)) = 0) ↔
    (gksMomentMatrix G0).mulVec lamT = fun p ↦
      -velocityMoment (fun ξ ↦ collisionInvariantVec ξ p *
        ((∑ m : Fin d, ξ.ofLp m * gksExpansionSlope (lamX m) ξ) * G0 ξ)) := by
  rw [funext_iff]
  refine forall_congr' fun p ↦ ?_
  have hintT_p : Integrable
      (fun ξ ↦ collisionInvariantVec ξ p * (gksExpansionSlope lamT ξ * G0 ξ)) volume := by
    obtain ⟨hsum, _⟩ :=
      integrable_finset_sum_real Finset.univ fun q _ ↦ (hintM p q).const_mul (lamT q)
    refine hsum.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [gksExpansionSlope]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hsplit : velocityMoment (fun ξ ↦ collisionInvariantVec ξ p *
      ((gksExpansionSlope lamT ξ +
        ∑ m : Fin d, ξ.ofLp m * gksExpansionSlope (lamX m) ξ) * G0 ξ)) =
      velocityMoment (fun ξ ↦ collisionInvariantVec ξ p * (gksExpansionSlope lamT ξ * G0 ξ)) +
      velocityMoment (fun ξ ↦ collisionInvariantVec ξ p *
        ((∑ m : Fin d, ξ.ofLp m * gksExpansionSlope (lamX m) ξ) * G0 ξ)) := by
    simp only [velocityMoment_def]
    have hpt : (fun ξ ↦ collisionInvariantVec ξ p *
        ((gksExpansionSlope lamT ξ +
          ∑ m : Fin d, ξ.ofLp m * gksExpansionSlope (lamX m) ξ) * G0 ξ)) =
        fun ξ ↦ collisionInvariantVec ξ p * (gksExpansionSlope lamT ξ * G0 ξ) +
          collisionInvariantVec ξ p *
            ((∑ m : Fin d, ξ.ofLp m * gksExpansionSlope (lamX m) ξ) * G0 ξ) := by
      ext ξ; ring
    rw [hpt, MeasureTheory.integral_add hintT_p (hintX p)]
  rw [hsplit, gksMomentMatrix_mulVec hintM lamT p]
  constructor <;> intro h <;> linarith

/-- Gas-kinetic step time-integration weight $\theta_0 = \frac{1}{\Delta t}\int_0^{\Delta t}
\mathrm{d}t$ (`wpd.tex`, Eq. `(eq:gks_time_coeffs)`). -/
noncomputable def gksStepTimeCoeff0 (dt : ℝ) : ℝ :=
  (1 / dt) * ∫ _ in (0 : ℝ)..dt, (1 : ℝ)

/-- Gas-kinetic step time-integration weight $\theta_1 = \frac{1}{\Delta t}\int_0^{\Delta t}
t\,\mathrm{d}t$ (`wpd.tex`, Eq. `(eq:gks_time_coeffs)`). -/
noncomputable def gksStepTimeCoeff1 (dt : ℝ) : ℝ :=
  (1 / dt) * ∫ t in (0 : ℝ)..dt, t

/-- Evaluation $\theta_0 = 1$ for $\Delta t \ne 0$ (`wpd.tex`, Eq. `(eq:gks_time_coeffs)`). -/
theorem gksStepTimeCoeff0_eq_one {dt : ℝ} (hdt : dt ≠ 0) :
    gksStepTimeCoeff0 dt = 1 := by
  unfold gksStepTimeCoeff0
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, one_div_mul_cancel hdt]

private lemma integral_id_zero_to (b : ℝ) : (∫ t in (0 : ℝ)..b, t) = b ^ 2 / 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
    intro t _
    convert (((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const (2 : ℝ)) using 1
    · ext u; simp only [Pi.mul_apply, id_eq]; ring
    · simp only [id_eq]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 b :=
    continuous_id.intervalIntegrable 0 b
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Evaluation $\theta_1 = \Delta t / 2$ for $\Delta t \ne 0$
(`wpd.tex`, Eq. `(eq:gks_time_coeffs)`). -/
theorem gksStepTimeCoeff1_eq_half {dt : ℝ} (hdt : dt ≠ 0) :
    gksStepTimeCoeff1 dt = dt / 2 := by
  unfold gksStepTimeCoeff1
  rw [integral_id_zero_to]
  field_simp

/-- Combined wave flux equilibrium coefficient $b_{0,ij} = \mathcal{A}_{0,ij}$
(`wpd.tex`, Eq. `(eq:wave_combined_coeffs)`). -/
noncomputable def waveCombinedCoeffB0 (η : ℝ) : ℝ :=
  horizonWeightA0 η

/-- Combined wave flux spatial-derivative coefficient $b_{a,ij} = -\mathcal{A}_{1,ij}\tau_{ij}$
(`wpd.tex`, Eq. `(eq:wave_combined_coeffs)`). -/
noncomputable def waveCombinedCoeffBa (η τ : ℝ) : ℝ :=
  -(horizonWeightA1 η * τ)

/-- Combined wave flux temporal-derivative coefficient
$b_{t,ij} = \frac{1}{2}\Delta t\,\mathcal{A}_{0,ij} - \mathcal{A}_{1,ij}\tau_{ij}$
(`wpd.tex`, Eq. `(eq:wave_combined_coeffs)`). -/
noncomputable def waveCombinedCoeffBt (dt η τ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dt * horizonWeightA0 η - horizonWeightA1 η * τ

/-- Exact derivation of $(b_{0,ij}, b_{a,ij}, b_{t,ij})$ from the step time-integration weights
$(\theta_0, \theta_1)$ (`wpd.tex`, Eq. `(eq:wave_combined_coeffs)`). -/
theorem waveCombinedCoeffs_eq_theta {dt : ℝ} (hdt : dt ≠ 0) (η τ : ℝ) :
    waveCombinedCoeffB0 η = gksStepTimeCoeff0 dt * horizonWeightA0 η ∧
      waveCombinedCoeffBa η τ = -(gksStepTimeCoeff0 dt * horizonWeightA1 η * τ) ∧
      waveCombinedCoeffBt dt η τ =
        gksStepTimeCoeff1 dt * horizonWeightA0 η -
          gksStepTimeCoeff0 dt * horizonWeightA1 η * τ := by
  rw [gksStepTimeCoeff0_eq_one hdt, gksStepTimeCoeff1_eq_half hdt]
  unfold waveCombinedCoeffB0 waveCombinedCoeffBa waveCombinedCoeffBt
  exact ⟨by ring, by ring, by ring⟩

/-- Closed-form wave interface distribution (`wpd.tex`, Eq. `(eq:wave_interface_distribution)`):
$$f_{\mathcal{W},ij}(t, \boldsymbol{\xi})
= \mathcal{G}_{ij}^0 \left[\mathcal{A}_{0,ij} - \mathcal{A}_{1,ij}\tau_{ij} a_{ij}
  + (\mathcal{A}_{0,ij} t - \mathcal{A}_{1,ij}\tau_{ij}) a_{t,ij}\right].$$ -/
noncomputable def waveInterfaceDistribution (G0 η τ aij atij t : ℝ) : ℝ :=
  G0 * (horizonWeightA0 η - horizonWeightA1 η * τ * aij +
    (horizonWeightA0 η * t - horizonWeightA1 η * τ) * atij)

/-- Exact finite-horizon integral derivation of `waveInterfaceDistribution`
(`wpd.tex`, Eq. `(eq:wave_interface_distribution)`): integrating the first-order local GKS target
expansion $\mathcal{G}_{ij}^0 [1 + a_{t,ij} t - \sigma(a_{ij} + a_{t,ij})]$ against the frozen
relaxation kernel $\frac{1}{\tau_{ij}} e^{-\sigma/\tau_{ij}}$ over $[0, \mathcal{T}_{ij}]$ yields
`waveInterfaceDistribution` with $\eta_{ij} = \mathcal{T}_{ij}/\tau_{ij}$. -/
theorem integral_gks_horizon_waveInterfaceDistribution {τ : ℝ} (hτ : τ ≠ 0)
    (T G0 aij atij t : ℝ) :
    (∫ σ in (0 : ℝ)..T,
        (1 / τ) * Real.exp (-σ / τ) * (G0 * (1 + atij * t - σ * (aij + atij)))) =
      waveInterfaceDistribution G0 (T / τ) τ aij atij t := by
  have hrew : (fun σ : ℝ ↦
      (1 / τ) * Real.exp (-σ / τ) * (G0 * (1 + atij * t - σ * (aij + atij)))) =
      fun σ ↦ (1 / τ) * Real.exp (-σ / τ) *
        ((G0 * (1 + atij * t)) - σ * (G0 * (aij + atij))) := by
    ext σ; ring
  rw [hrew, frozen_wave_first_order_expansion hτ T (G0 * (1 + atij * t)) (G0 * (aij + atij))]
  unfold waveInterfaceDistribution
  ring

/-- Exact time-averaging identity over $[0, \Delta t]$ (`wpd.tex`, Eqs. `(eq:wave_flux_algorithm)`
and `(eq:wave_combined_coeffs)`):
$$\frac{1}{\Delta t} \int_0^{\Delta t} f_{\mathcal{W},ij}(t, \boldsymbol{\xi})\,\mathrm{d}t
= \mathcal{G}_{ij}^0 \left(b_{0,ij} + b_{a,ij}\,a_{ij} + b_{t,ij}\,a_{t,ij}\right).$$ -/
theorem time_average_waveInterfaceDistribution {dt : ℝ} (hdt : dt ≠ 0)
    (G0 η τ aij atij : ℝ) :
    (1 / dt) * ∫ t in (0 : ℝ)..dt, waveInterfaceDistribution G0 η τ aij atij t =
      G0 * (waveCombinedCoeffB0 η + waveCombinedCoeffBa η τ * aij +
        waveCombinedCoeffBt dt η τ * atij) := by
  let c0 : ℝ := G0 * (horizonWeightA0 η - horizonWeightA1 η * τ * aij -
    horizonWeightA1 η * τ * atij)
  let c1 : ℝ := G0 * horizonWeightA0 η * atij
  have hsplit : (fun t : ℝ ↦ waveInterfaceDistribution G0 η τ aij atij t) =
      fun t : ℝ ↦ c0 + c1 * t := by
    ext t
    unfold waveInterfaceDistribution
    dsimp only [c0, c1]
    ring
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ c0) volume 0 dt :=
    intervalIntegrable_const
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ c1 * t) volume 0 dt :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 dt
  rw [hsplit, intervalIntegral.integral_add hint0 hint1,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, integral_id_zero_to]
  unfold waveCombinedCoeffB0 waveCombinedCoeffBa waveCombinedCoeffBt
  dsimp only [c0, c1]
  field_simp
  ring

/-- Second-order GKS inviscid (Euler) interface flux moment
$\mathbf{F}_{\mathrm{E},ij}^{\mathrm{GKS}} = \langle (\boldsymbol{\xi}\cdot\boldsymbol{n}_{ij})
\psi(\boldsymbol{\xi})\,\mathcal{G}_{ij}^0(\boldsymbol{\xi})
\bigl(1 + \frac{1}{2}\Delta t\,a_{t,ij}(\boldsymbol{\xi})\bigr)\rangle$
(`wpd.tex`, Eq. `(eq:wave_flux_algorithm)` and Theorem 1). -/
noncomputable def gksEulerFlux {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ψ G0 atij : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) : ℝ :=
  velocityMoment (fun ξ ↦
    @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * (1 + (1 / 2 : ℝ) * dt * atij ξ)))

theorem gksEulerFlux_def {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ψ G0 atij : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) :
    gksEulerFlux n ψ G0 atij dt =
      velocityMoment (fun ξ ↦
        @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * (1 + (1 / 2 : ℝ) * dt * atij ξ))) := by
  unfold gksEulerFlux; rfl

/-- Chapman–Enskog GKS viscous and heat-conducting interface flux moment
$\mathbf{F}_{\mathrm{vis},ij}^{\mathrm{GKS}} = \langle (\boldsymbol{\xi}\cdot\boldsymbol{n}_{ij})
\psi(\boldsymbol{\xi})\,\mathcal{G}_{ij}^0(\boldsymbol{\xi})
\bigl(-\tau_{ij}(a_{ij}(\boldsymbol{\xi}) + a_{t,ij}(\boldsymbol{\xi}))\bigr)\rangle$
(`wpd.tex`, Eq. `(eq:wave_flux_algorithm)` and Theorem 1). -/
noncomputable def gksViscousFlux {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ψ G0 aij atij : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) : ℝ :=
  velocityMoment (fun ξ ↦
    @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * (-(τ * (aij ξ + atij ξ)))))

theorem gksViscousFlux_def {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ψ G0 aij atij : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) :
    gksViscousFlux n ψ G0 aij atij τ =
      velocityMoment (fun ξ ↦
        @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * (-(τ * (aij ξ + atij ξ))))) := by
  unfold gksViscousFlux; rfl

/-- Horizon-weighted gas-kinetic wave interface flux moment
$\mathbf{F}_{\mathcal{W},ij} = \langle (\boldsymbol{\xi}\cdot\boldsymbol{n}_{ij})
\psi(\boldsymbol{\xi})\,\mathcal{G}_{ij}^0(\boldsymbol{\xi})
(b_{0,ij} + b_{a,ij}\,a_{ij}(\boldsymbol{\xi}) + b_{t,ij}\,a_{t,ij}(\boldsymbol{\xi}))\rangle$
(`wpd.tex`, Eq. `(eq:wave_flux_algorithm)`). -/
noncomputable def gksWaveFlux {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ψ G0 aij atij : EuclideanSpace ℝ (Fin d) → ℝ) (dt η τ : ℝ) : ℝ :=
  velocityMoment (fun ξ ↦
    @inner ℝ _ _ ξ n * ψ ξ *
      (G0 ξ * (waveCombinedCoeffB0 η + waveCombinedCoeffBa η τ * aij ξ +
        waveCombinedCoeffBt dt η τ * atij ξ)))

theorem gksWaveFlux_def {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
    (ψ G0 aij atij : EuclideanSpace ℝ (Fin d) → ℝ) (dt η τ : ℝ) :
    gksWaveFlux n ψ G0 aij atij dt η τ =
      velocityMoment (fun ξ ↦
        @inner ℝ _ _ ξ n * ψ ξ *
          (G0 ξ * (waveCombinedCoeffB0 η + waveCombinedCoeffBa η τ * aij ξ +
            waveCombinedCoeffBt dt η τ * atij ξ))) := by
  unfold gksWaveFlux; rfl

private lemma integral_linear3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (a b c : ℝ) :
    (∫ x, a * f x + b * g x + c * h x ∂μ) =
      a * (∫ x, f x ∂μ) + b * (∫ x, g x ∂μ) + c * (∫ x, h x ∂μ) := by
  have hab : Integrable (fun x ↦ a * f x + b * g x) μ :=
    (hf.const_mul a).add (hg.const_mul b)
  rw [MeasureTheory.integral_add hab (hh.const_mul c),
    MeasureTheory.integral_add (hf.const_mul a) (hg.const_mul b),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]

/-- Velocity-moment time-averaging derivation of Eq. `(eq:wave_flux_algorithm)` (`wpd.tex`,
lines 651–661): for $\Delta t \ne 0$, the step time average of the normal velocity moment of
`waveInterfaceDistribution` equals `gksWaveFlux`. -/
theorem time_average_velocityMoment_waveInterfaceDistribution {d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (ψ G0 aij atij : EuclideanSpace ℝ (Fin d) → ℝ)
    {dt : ℝ} (hdt : dt ≠ 0) (η τ : ℝ)
    (hG0 : Integrable (fun ξ ↦ @inner ℝ _ _ ξ n * ψ ξ * G0 ξ) volume)
    (haij : Integrable (fun ξ ↦ @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * aij ξ)) volume)
    (hatij : Integrable (fun ξ ↦ @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * atij ξ)) volume) :
    (1 / dt) * ∫ t in (0 : ℝ)..dt,
        velocityMoment (fun ξ ↦
          @inner ℝ _ _ ξ n * ψ ξ *
            waveInterfaceDistribution (G0 ξ) η τ (aij ξ) (atij ξ) t) =
      gksWaveFlux n ψ G0 aij atij dt η τ := by
  let I0 : ℝ := ∫ ξ, @inner ℝ _ _ ξ n * ψ ξ * G0 ξ
  let Ia : ℝ := ∫ ξ, @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * aij ξ)
  let It : ℝ := ∫ ξ, @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * atij ξ)
  have hmom_t : ∀ t : ℝ,
      velocityMoment (fun ξ ↦
        @inner ℝ _ _ ξ n * ψ ξ *
          waveInterfaceDistribution (G0 ξ) η τ (aij ξ) (atij ξ) t) =
      (horizonWeightA0 η * I0 - horizonWeightA1 η * τ * Ia -
        horizonWeightA1 η * τ * It) + (horizonWeightA0 η * It) * t := by
    intro t
    rw [velocityMoment_def]
    have hpt : (fun ξ ↦
        @inner ℝ _ _ ξ n * ψ ξ *
          waveInterfaceDistribution (G0 ξ) η τ (aij ξ) (atij ξ) t) =
        fun ξ ↦ horizonWeightA0 η * (@inner ℝ _ _ ξ n * ψ ξ * G0 ξ) +
          (-(horizonWeightA1 η * τ)) * (@inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * aij ξ)) +
          (horizonWeightA0 η * t - horizonWeightA1 η * τ) *
            (@inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * atij ξ)) := by
      ext ξ
      unfold waveInterfaceDistribution
      ring
    rw [hpt, integral_linear3 hG0 haij hatij]
    dsimp only [I0, Ia, It]
    ring
  have hrhs : gksWaveFlux n ψ G0 aij atij dt η τ =
      waveCombinedCoeffB0 η * I0 + waveCombinedCoeffBa η τ * Ia +
        waveCombinedCoeffBt dt η τ * It := by
    rw [gksWaveFlux_def, velocityMoment_def]
    have hpt : (fun ξ ↦
        @inner ℝ _ _ ξ n * ψ ξ *
          (G0 ξ * (waveCombinedCoeffB0 η + waveCombinedCoeffBa η τ * aij ξ +
            waveCombinedCoeffBt dt η τ * atij ξ))) =
        fun ξ ↦ waveCombinedCoeffB0 η * (@inner ℝ _ _ ξ n * ψ ξ * G0 ξ) +
          waveCombinedCoeffBa η τ * (@inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * aij ξ)) +
          waveCombinedCoeffBt dt η τ * (@inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * atij ξ)) := by
      ext ξ; ring
    rw [hpt, integral_linear3 hG0 haij hatij]
  let c0 : ℝ := horizonWeightA0 η * I0 - horizonWeightA1 η * τ * Ia -
    horizonWeightA1 η * τ * It
  let c1 : ℝ := horizonWeightA0 η * It
  have hfun : (fun t : ℝ ↦ velocityMoment (fun ξ ↦
      @inner ℝ _ _ ξ n * ψ ξ *
        waveInterfaceDistribution (G0 ξ) η τ (aij ξ) (atij ξ) t)) =
      fun t : ℝ ↦ c0 + c1 * t := funext hmom_t
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ c0) volume 0 dt :=
    intervalIntegrable_const
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ c1 * t) volume 0 dt :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 dt
  rw [hfun, intervalIntegral.integral_add hint0 hint1,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, integral_id_zero_to, hrhs]
  unfold waveCombinedCoeffB0 waveCombinedCoeffBa waveCombinedCoeffBt
  dsimp only [c0, c1]
  field_simp
  ring

/-- Exact horizon-weighted Euler + viscous decomposition of `gksWaveFlux`
(`wpd.tex`, Eq. `(eq:wave_flux_algorithm)` lines 679 and Theorem 1 lines 956–963):
$$\mathbf{F}_{\mathcal{W},ij} = \mathcal{A}_{0,ij}\mathbf{F}_{\mathrm{E},ij}^{\mathrm{GKS}}
  + \mathcal{A}_{1,ij}\mathbf{F}_{\mathrm{vis},ij}^{\mathrm{GKS}}.$$ -/
theorem gksWaveFlux_eq_euler_add_viscous {d : ℕ}
    (n : EuclideanSpace ℝ (Fin d)) (ψ G0 aij atij : EuclideanSpace ℝ (Fin d) → ℝ)
    (dt η τ : ℝ)
    (hG0 : Integrable (fun ξ ↦ @inner ℝ _ _ ξ n * ψ ξ * G0 ξ) volume)
    (haij : Integrable (fun ξ ↦ @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * aij ξ)) volume)
    (hatij : Integrable (fun ξ ↦ @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * atij ξ)) volume) :
    gksWaveFlux n ψ G0 aij atij dt η τ =
      horizonWeightA0 η * gksEulerFlux n ψ G0 atij dt +
        horizonWeightA1 η * gksViscousFlux n ψ G0 aij atij τ := by
  let I0 : ℝ := ∫ ξ, @inner ℝ _ _ ξ n * ψ ξ * G0 ξ
  let Ia : ℝ := ∫ ξ, @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * aij ξ)
  let It : ℝ := ∫ ξ, @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * atij ξ)
  have hW : gksWaveFlux n ψ G0 aij atij dt η τ =
      waveCombinedCoeffB0 η * I0 + waveCombinedCoeffBa η τ * Ia +
        waveCombinedCoeffBt dt η τ * It := by
    rw [gksWaveFlux_def, velocityMoment_def]
    have hpt : (fun ξ ↦
        @inner ℝ _ _ ξ n * ψ ξ *
          (G0 ξ * (waveCombinedCoeffB0 η + waveCombinedCoeffBa η τ * aij ξ +
            waveCombinedCoeffBt dt η τ * atij ξ))) =
        fun ξ ↦ waveCombinedCoeffB0 η * (@inner ℝ _ _ ξ n * ψ ξ * G0 ξ) +
          waveCombinedCoeffBa η τ * (@inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * aij ξ)) +
          waveCombinedCoeffBt dt η τ * (@inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * atij ξ)) := by
      ext ξ; ring
    rw [hpt, integral_linear3 hG0 haij hatij]
  have hE : gksEulerFlux n ψ G0 atij dt = I0 + ((1 / 2 : ℝ) * dt) * It := by
    rw [gksEulerFlux_def, velocityMoment_def]
    have hpt : (fun ξ ↦
        @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * (1 + (1 / 2 : ℝ) * dt * atij ξ))) =
        fun ξ ↦ (@inner ℝ _ _ ξ n * ψ ξ * G0 ξ) +
          ((1 / 2 : ℝ) * dt) * (@inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * atij ξ)) := by
      ext ξ; ring
    rw [hpt, MeasureTheory.integral_add hG0 (hatij.const_mul _), MeasureTheory.integral_const_mul]
  have hV : gksViscousFlux n ψ G0 aij atij τ = (-τ) * Ia + (-τ) * It := by
    rw [gksViscousFlux_def, velocityMoment_def]
    have hpt : (fun ξ ↦
        @inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * (-(τ * (aij ξ + atij ξ))))) =
        fun ξ ↦ (-τ) * (@inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * aij ξ)) +
          (-τ) * (@inner ℝ _ _ ξ n * ψ ξ * (G0 ξ * atij ξ)) := by
      ext ξ; ring
    rw [hpt, MeasureTheory.integral_add (haij.const_mul _) (hatij.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hW, hE, hV]
  unfold waveCombinedCoeffB0 waveCombinedCoeffBa waveCombinedCoeffBt
  ring

/-- Power-law dynamic viscosity $\mu(T) = \mu_{\mathrm{ref}}(T / T_{\mathrm{ref}})^\omega$
(`wpd.tex`, Eq. `(eq:viscosity_law)`). -/
noncomputable def powerLawViscosity (μRef TRef ω T : ℝ) : ℝ :=
  μRef * (T / TRef) ^ ω

/-- Setting $\tau = \mu / p$ recovers the prescribed viscosity $\mu = p \tau$
(`wpd.tex`, Eqs. `(eq:algorithm_transport_coeff)` and `(eq:viscosity_law)`). -/
theorem nsViscosity_div_pressure {p : ℝ} (hp : p ≠ 0) (μ : ℝ) :
    nsViscosity p (μ / p) = μ := by
  rw [nsViscosity_def]
  field_simp

/-- Effective wave dynamic viscosity $\mu_{\mathcal{W},ij} = \mathcal{A}_{1,ij}\mu_{ij}$
(`wpd.tex`, Eq. `(eq:effective_wave_transport)`). -/
noncomputable def effectiveWaveViscosity (η μ : ℝ) : ℝ :=
  horizonWeightA1 η * μ

/-- Effective wave thermal conductivity $\kappa_{\mathcal{W},ij} = \mathcal{A}_{1,ij}\kappa_{ij}$
(`wpd.tex`, Eq. `(eq:effective_wave_transport)`). -/
noncomputable def effectiveWaveConductivity (η κ : ℝ) : ℝ :=
  horizonWeightA1 η * κ

/-- **Remark 1** (`wpd.tex`, lines 704–706, single counting of viscosity): weighting the GKS
viscous flux (with $\mu = p \tau$) by $\mathcal{A}_{1,ij}$ is algebraically identical to
evaluating the viscous flux with the effective wave viscosity $\mu_{\mathcal{W},ij} =
\mathcal{A}_{1,ij}\mu_{ij}$ once (whereas applying $\mathcal{A}_{1,ij}$ in both places would
erroneously produce $\mathcal{A}_{1,ij}^2 \mu_{ij}$). -/
theorem single_viscosity_counting (η p τ stressGrad : ℝ) :
    -(horizonWeightA1 η * τ) * (p * stressGrad) =
      -(effectiveWaveViscosity η (nsViscosity p τ) * stressGrad) := by
  unfold effectiveWaveViscosity
  rw [nsViscosity_def]
  ring

end GKSWaveFluxAndViscosityCounting

section SlopeReconstructionAndParticleUpdate

/-- Second-order van Leer cell slope (`wpd.tex`, Eq. `(eq:vanleer_limiter)`):
$$\delta\phi_i = \mathrm{VL}(\phi_i - \phi_{i-1}, \phi_{i+1} - \phi_i).$$ -/
noncomputable def vanLeerCellSlope (εLim φPrev φCurr φNext : ℝ) : ℝ :=
  vanLeerLimiter εLim (φCurr - φPrev) (φNext - φCurr)

/-- Local extremum clipping of `vanLeerCellSlope`: at a discrete local extremum
$(\phi_i - \phi_{i-1})(\phi_{i+1} - \phi_i) \le 0$, the reconstructed slope vanishes. -/
theorem vanLeerCellSlope_extremum_zero (εLim φPrev φCurr φNext : ℝ)
    (hext : (φCurr - φPrev) * (φNext - φCurr) ≤ 0) :
    vanLeerCellSlope εLim φPrev φCurr φNext = 0 := by
  unfold vanLeerCellSlope
  exact vanLeerLimiter_eq_zero_of_mul_nonpos εLim hext

/-- TVD slope bound (`wpd.tex`, Eq. `(eq:vanleer_limiter)`): for $\epsilon_{\mathrm{lim}} \ge 0$,
$|\delta\phi_i| \le 2 \min(|\phi_i - \phi_{i-1}|, |\phi_{i+1} - \phi_i|)$. -/
theorem abs_vanLeerCellSlope_le_two_min {εLim : ℝ} (hε : 0 ≤ εLim)
    (φPrev φCurr φNext : ℝ) :
    |vanLeerCellSlope εLim φPrev φCurr φNext| ≤
      2 * min |φCurr - φPrev| |φNext - φCurr| := by
  unfold vanLeerCellSlope
  exact abs_vanLeerLimiter_le_two_min hε (φCurr - φPrev) (φNext - φCurr)

/-- Positive moving-horizon injection factor $\alpha_{i,k} = \max(0, 1 - D_t \mathcal{T}_i)$
(`wpd.tex`, Eq. `(eq:positive_particle_source)`). -/
def positiveHorizonFactor (DtT : ℝ) : ℝ :=
  max 0 (1 - DtT)

/-- Positive particle injection source $\mathcal{B}_{\mathcal{T},i,k}^+
= (\mathcal{G}_{\mathcal{T},i,k} / \tau_i) \exp(-\Phi_{i,k}(\mathcal{T}_i)) \alpha_{i,k}$
(`wpd.tex`, Eq. `(eq:positive_particle_source)`). -/
noncomputable def positiveParticleSource (GT τ PhiT DtT : ℝ) : ℝ :=
  (GT / τ) * Real.exp (-PhiT) * positiveHorizonFactor DtT

/-- Particle sampling source state $\mathcal{P}_{\mathrm{src},i,k}^+
= \mathcal{G}_{\mathcal{T},i,k} \exp(-\Phi_{i,k}(\mathcal{T}_i)) \alpha_{i,k}$
(`wpd.tex`, Eq. `(eq:particle_source_state)`). -/
noncomputable def particleSourceState (GT PhiT DtT : ℝ) : ℝ :=
  GT * Real.exp (-PhiT) * positiveHorizonFactor DtT

/-- Cancellation of $1/\tau_i$ under frozen exponential source integration
(`wpd.tex`, Eq. `(eq:particle_source_state)`):
$\tau_i \mathcal{B}_{\mathcal{T},i,k}^+ = \mathcal{P}_{\mathrm{src},i,k}^+$. -/
theorem tau_mul_positiveParticleSource {τ : ℝ} (hτ : τ ≠ 0) (GT PhiT DtT : ℝ) :
    τ * positiveParticleSource GT τ PhiT DtT = particleSourceState GT PhiT DtT := by
  unfold positiveParticleSource particleSourceState
  field_simp

/-- Non-negativity of the particle sampling source state $\mathcal{P}_{\mathrm{src},i,k}^+ \ge 0$
whenever $\mathcal{G}_{\mathcal{T},i,k} \ge 0$ (`wpd.tex`, Section 3.2). -/
theorem particleSourceState_nonneg {GT : ℝ} (hGT : 0 ≤ GT) (PhiT DtT : ℝ) :
    0 ≤ particleSourceState GT PhiT DtT := by
  unfold particleSourceState positiveHorizonFactor
  have h1 : 0 ≤ Real.exp (-PhiT) := Real.exp_nonneg _
  have h2 : 0 ≤ max 0 (1 - DtT) := le_max_left 0 (1 - DtT)
  positivity

/-- Deterministic $S_N$ upwind interfacial particle flux (`wpd.tex`, Eq. `(eq:sn_particle_flux)`):
$$\mathbf{F}_{\mathcal{P},ij}^{S_N}
= \sum_{k=1}^{N_v} \omega_k (\boldsymbol{\xi}_k \cdot \boldsymbol{n}_{ij})
  \psi_k \mathcal{P}_{ij,k}^{\mathrm{up}},$$
where `upwindInterfacialFlux (normalVel k) (PL k) (PR k)` evaluates
$(\boldsymbol{\xi}_k \cdot \boldsymbol{n}_{ij})\mathcal{P}_{ij,k}^{\mathrm{up}}$. -/
noncomputable def snParticleFlux {κ : Type*} (quadNodes : Finset κ)
    (ω normalVel ψ PL PR : κ → ℝ) : ℝ :=
  ∑ k ∈ quadNodes, ω k * ψ k * upwindInterfacialFlux (normalVel k) (PL k) (PR k)

theorem snParticleFlux_def {κ : Type*} (quadNodes : Finset κ)
    (ω normalVel ψ PL PR : κ → ℝ) :
    snParticleFlux quadNodes ω normalVel ψ PL PR =
      ∑ k ∈ quadNodes, ω k * ψ k * upwindInterfacialFlux (normalVel k) (PL k) (PR k) := by
  unfold snParticleFlux; rfl

/-- Interior-face antisymmetry of `snParticleFlux` under normal reversal
$\boldsymbol{n}_{ji} = -\boldsymbol{n}_{ij}$ and left/right state swap, matching hypothesis
`hP_anti` of `discrete_global_conservation` (`wpd.tex`, Eqs. `(eq:fv_update_total)` and
`(eq:sn_particle_flux)`). -/
theorem snParticleFlux_antisymm {κ : Type*} (quadNodes : Finset κ)
    (ω normalVel ψ PL PR : κ → ℝ) :
    snParticleFlux quadNodes ω (fun k ↦ -normalVel k) ψ PR PL =
      -snParticleFlux quadNodes ω normalVel ψ PL PR := by
  unfold snParticleFlux
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [upwindInterfacialFlux_neg_flux]
  ring

/-- Deterministic $S_N$ one-step upwind transport update
(`wpd.tex`, Eq. `(eq:sn_transport_update)`):
$$\mathcal{P}_{i,k}^{\ast,n+1} = \mathcal{P}_{i,k}^n - \frac{\Delta t}{|\Omega_i|}
  \sum_{j \in N(i)} (\boldsymbol{\xi}_k \cdot \boldsymbol{n}_{ij})
  \mathcal{P}_{ij,k}^{\mathrm{up}} |\Gamma_{ij}|.$$ -/
noncomputable def snTransportUpdate {ι : Type*} (neighbors : Finset ι)
    (P dt vol : ℝ) (normalVel PL PR area : ι → ℝ) : ℝ :=
  P - (dt / vol) * ∑ j ∈ neighbors,
    upwindInterfacialFlux (normalVel j) (PL j) (PR j) * area j

/-- Deterministic $S_N$ exponential relaxation-source convex update
(`wpd.tex`, Eq. `(eq:sn_relax_source_update)`):
$$\mathcal{P}_{i,k}^{n+1} = r_i \mathcal{P}_{i,k}^{\ast,n+1}
  + (1 - r_i)\mathcal{P}_{\mathrm{src},i,k}^+,
  \qquad r_i = \exp(-\Delta t / \tau_i).$$ -/
noncomputable def snRelaxSourceUpdate (dt τ PStar PSrc : ℝ) : ℝ :=
  Real.exp (-dt / τ) * PStar + (1 - Real.exp (-dt / τ)) * PSrc

/-- Non-negativity preservation of the $S_N$ exponential relaxation-source update when
$\Delta t \ge 0$, $\tau > 0$, $\mathcal{P}^{\ast,n+1} \ge 0$, and
$\mathcal{P}_{\mathrm{src}}^+ \ge 0$ (`wpd.tex`, Eq. `(eq:sn_relax_source_update)`). -/
theorem snRelaxSourceUpdate_nonneg {dt τ PStar PSrc : ℝ}
    (hdt : 0 ≤ dt) (hτ : 0 < τ) (hPStar : 0 ≤ PStar) (hPSrc : 0 ≤ PSrc) :
    0 ≤ snRelaxSourceUpdate dt τ PStar PSrc := by
  unfold snRelaxSourceUpdate
  have hexp_nonneg : 0 ≤ Real.exp (-dt / τ) := Real.exp_nonneg _
  have hexp_le_one : Real.exp (-dt / τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hdt) (le_of_lt hτ)
  have h1r : 0 ≤ 1 - Real.exp (-dt / τ) := by linarith
  positivity

/-- Deterministic $S_N$ velocity-quadrature particle moment
$\mathbf{U}_{\mathcal{P},i} = \sum_{k=1}^{N_v} \omega_k \psi_k \mathcal{P}_{i,k}$
(`wpd.tex`, Eq. `(eq:sn_particle_moments)`). -/
def snParticleMoments {κ : Type*} (quadNodes : Finset κ) (ω ψ P : κ → ℝ) : ℝ :=
  ∑ k ∈ quadNodes, ω k * ψ k * P k

/-- Quadrature moment of the $S_N$ transport update (`eq:sn_transport_update`) matches the
finite-volume transport divergence of `snParticleFlux` (`eq:sn_particle_flux`). -/
theorem snParticleMoments_snTransportUpdate {ι κ : Type*}
    (neighbors : Finset ι) (quadNodes : Finset κ)
    (dt vol : ℝ) (ω ψ P : κ → ℝ) (normalVel PL PR : ι → κ → ℝ) (area : ι → ℝ) :
    snParticleMoments quadNodes ω ψ
      (fun k ↦ snTransportUpdate neighbors (P k) dt vol
        (fun j ↦ normalVel j k) (fun j ↦ PL j k) (fun j ↦ PR j k) area) =
      fvConservativeUpdate neighbors (snParticleMoments quadNodes ω ψ P) dt vol
        (fun _ ↦ 0)
        (fun j ↦ snParticleFlux quadNodes ω (normalVel j) ψ (PL j) (PR j)) area := by
  unfold snParticleMoments snTransportUpdate fvConservativeUpdate snParticleFlux
  have hterm : ∀ k ∈ quadNodes,
      ω k * ψ k * (P k - (dt / vol) * ∑ j ∈ neighbors,
        upwindInterfacialFlux (normalVel j k) (PL j k) (PR j k) * area j) =
      ω k * ψ k * P k - (dt / vol) * ∑ j ∈ neighbors,
        (ω k * ψ k *
          upwindInterfacialFlux (normalVel j k) (PL j k) (PR j k)) * area j := by
    intro k _
    rw [mul_sub]
    congr 1
    have hpull : ω k * ψ k * ((dt / vol) * ∑ j ∈ neighbors,
        upwindInterfacialFlux (normalVel j k) (PL j k) (PR j k) * area j) =
        (dt / vol) * ((ω k * ψ k) * ∑ j ∈ neighbors,
          upwindInterfacialFlux (normalVel j k) (PL j k) (PR j k) * area j) := by
      ring
    rw [hpull, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zero_add, Finset.sum_mul]

/-- Monte Carlo free-streaming characteristic update
$\boldsymbol{x}_p^{n+1} = \boldsymbol{x}_p^n + \boldsymbol{\xi}_p \Delta t$
(`wpd.tex`, Eq. `(eq:mc_streaming)`). -/
noncomputable def mcParticleStream {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) (dt : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x + dt • ξ

@[simp]
theorem mcParticleStream_zero {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) :
    mcParticleStream x ξ 0 = x := by
  simp [mcParticleStream]

theorem mcParticleStream_add {d : ℕ} (x ξ : EuclideanSpace ℝ (Fin d)) (dt1 dt2 : ℝ) :
    mcParticleStream (mcParticleStream x ξ dt1) ξ dt2 =
      mcParticleStream x ξ (dt1 + dt2) := by
  unfold mcParticleStream
  module

/-- Monte Carlo particle survival probability $P_{\mathrm{surv},i} = \exp(-\Delta t / \tau_i)$
(`wpd.tex`, Eq. `(eq:mc_survival)`). -/
noncomputable def mcSurvivalProb (dt τ : ℝ) : ℝ :=
  Real.exp (-dt / τ)

/-- Monte Carlo particle absorption probability $P_{\mathrm{abs},i} = 1 - \exp(-\Delta t / \tau_i)$
(`wpd.tex`, Eq. `(eq:mc_survival)`). -/
noncomputable def mcAbsorptionProb (dt τ : ℝ) : ℝ :=
  1 - Real.exp (-dt / τ)

/-- Partition of unity $P_{\mathrm{surv},i} + P_{\mathrm{abs},i} = 1$
(`wpd.tex`, Eq. `(eq:mc_survival)`). -/
theorem mcSurvivalProb_add_mcAbsorptionProb (dt τ : ℝ) :
    mcSurvivalProb dt τ + mcAbsorptionProb dt τ = 1 := by
  unfold mcSurvivalProb mcAbsorptionProb
  ring

/-- Expected Monte Carlo source moment increment
$\Delta\mathbf{U}_{\mathcal{P},i}^+ = P_{\mathrm{abs},i} \langle \boldsymbol{\psi}
\mathcal{P}_{\mathrm{src}}^+ \rangle_i$ (`wpd.tex`, Eq. `(eq:mc_source_moment)`). -/
noncomputable def mcSourceMomentIncrement (dt τ srcMoment : ℝ) : ℝ :=
  mcAbsorptionProb dt τ * srcMoment

/-- Exact macroscopic exchange equivalence between the deterministic $S_N$ relaxation-source
update (`eq:sn_relax_source_update`) and the Monte Carlo survival/source-moment law
(`eq:mc_survival`–`eq:mc_source_moment`, `wpd.tex`, Section 3.2, line 819). -/
theorem snParticleMoments_snRelaxSourceUpdate {κ : Type*} (quadNodes : Finset κ)
    (dt τ : ℝ) (ω ψ PStar PSrc : κ → ℝ) :
    snParticleMoments quadNodes ω ψ (fun k ↦ snRelaxSourceUpdate dt τ (PStar k) (PSrc k)) =
      mcSurvivalProb dt τ * snParticleMoments quadNodes ω ψ PStar +
        mcSourceMomentIncrement dt τ (snParticleMoments quadNodes ω ψ PSrc) := by
  unfold snParticleMoments snRelaxSourceUpdate mcSurvivalProb mcSourceMomentIncrement
    mcAbsorptionProb
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Moving-horizon particle-chasing survival factor (`wpd.tex`, Eq. `(eq:chasing_survival)`):
$$P_{\mathrm{chase}} = \exp\left[-\int_0^{s_\ast}
  \frac{\mathrm{d}\nu}{\tau(\boldsymbol{x} + \nu\boldsymbol{\xi}, t + \nu)}\right].$$ -/
noncomputable def chasingSurvivalProb {d : ℕ}
    (τ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t sStar : ℝ) : ℝ :=
  Real.exp (-(∫ ν in (0 : ℝ)..sStar, (τ (x + ν • ξ) (t + ν))⁻¹))

/-- Frozen moving-horizon crossing time $s_* = \mathcal{T} / (1 - D_t\mathcal{T})$
(`wpd.tex`, Eq. `(eq:frozen_chasing_probability)`). -/
noncomputable def frozenChasingRoot (T DtT : ℝ) : ℝ :=
  T / (1 - DtT)

/-- Frozen moving-horizon survival probability
$P_{\mathrm{chase}} = \exp\bigl(-\mathcal{T} / (\tau(1 - D_t\mathcal{T}))\bigr)$
(`wpd.tex`, Eq. `(eq:frozen_chasing_probability)`). -/
noncomputable def frozenChasingProb (T τ DtT : ℝ) : ℝ :=
  Real.exp (-T / (τ * (1 - DtT)))

/-- Exact root property of `frozenChasingRoot` for the linearized horizon trajectory
$H_{\mathrm{lin}}(s) = s - (\mathcal{T} + (D_t\mathcal{T}) s)$ (`wpd.tex`, Eqs.
`(eq:chasing_root)` and `(eq:frozen_chasing_probability)`). -/
theorem frozenChasingRoot_is_root {DtT : ℝ} (hrel : 1 - DtT ≠ 0) (T : ℝ) :
    frozenChasingRoot T DtT - (T + DtT * frozenChasingRoot T DtT) = 0 := by
  unfold frozenChasingRoot
  field_simp
  ring

/-- Positivity of the frozen crossing time $s_* > 0$ when $\mathcal{T} > 0$ and
$1 - D_t\mathcal{T} > 0$ (`wpd.tex`, Eq. `(eq:frozen_chasing_probability)`). -/
theorem frozenChasingRoot_pos {T DtT : ℝ} (hT : 0 < T) (hrel : 0 < 1 - DtT) :
    0 < frozenChasingRoot T DtT := by
  unfold frozenChasingRoot
  exact div_pos hT hrel

/-- Reduction of `chasingSurvivalProb` to `frozenChasingProb` under locally frozen relaxation
time $\tau \equiv \tau_0$ at crossing time $s_\ast = \mathcal{T} / (1 - D_t\mathcal{T})$
(`wpd.tex`, Eqs. `(eq:chasing_survival)` and `(eq:frozen_chasing_probability)`). -/
theorem chasingSurvivalProb_frozen {d : ℕ} (τ0 : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) (t T DtT : ℝ) :
    chasingSurvivalProb (fun _ _ ↦ τ0) x ξ t (frozenChasingRoot T DtT) =
      frozenChasingProb T τ0 DtT := by
  unfold chasingSurvivalProb frozenChasingRoot frozenChasingProb
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Conservative residual reconstruction of wave moments (`wpd.tex`,
Eq. `(eq:wave_residual_reconstruction)`):
$$\mathbf{U}_{\mathcal{W},i}^{n+1} = \mathbf{U}_i^{n+1} - \mathbf{U}_{\mathcal{P},i}^{n+1}.$$ -/
def waveResidualReconstruction (UNext UPNext : ℝ) : ℝ :=
  UNext - UPNext

/-- Exact preservation of the macro-micro decomposition
$\mathbf{U}_i^{n+1} = \mathbf{U}_{\mathcal{W},i}^{n+1} + \mathbf{U}_{\mathcal{P},i}^{n+1}$
(`wpd.tex`, Eqs. `(eq:algorithm_macro_micro_split)` and
`(eq:wave_residual_reconstruction)`). -/
theorem waveResidualReconstruction_preserves_split (UNext UPNext : ℝ) :
    waveResidualReconstruction UNext UPNext + UPNext = UNext := by
  unfold waveResidualReconstruction
  ring

end SlopeReconstructionAndParticleUpdate

end Papers.arxiv_2606_26915
