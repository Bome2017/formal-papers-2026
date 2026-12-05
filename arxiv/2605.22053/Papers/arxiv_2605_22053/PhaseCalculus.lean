module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Stacked
   Intelligent Metasurface-Assisted Fluid Antenna Systems: Outage Probability", arXiv:2605.22053
   (v1), https://arxiv.org/abs/2605.22053. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22053.SystemModel
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# SIM Phase-Shift Constraint Manifold, Projection, and Wave-Domain Phase Derivatives

Formalizes the feasible phase-shift constraint set and unit-modulus manifold for problem
$(\mathcal{P})$, the modulo-$2\pi$ projection operator and projected gradient update step, and the
partial derivatives of the SIM wave-domain precoding vector $\mathbf{g}_{\mathrm{SIM}}$, its squared
Euclidean norm $\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$, the effective NLoS variance $\tilde{\sigma}^2$,
and the line-of-sight magnitude $|\delta|$ with respect to each meta-atom phase shift
$\theta_{\ell,m}$:

1. **Phase-shift constraint manifold and modulo-$2\pi$ projection**:
   feasible phase hypercube $[0, 2\pi)^M$ (`phaseAngleSet`), unit-modulus manifold
   $\Theta_\ell = \{ z \in \mathbb{C}^M \mid \forall m, |z_m| = 1 \}$ (`unitModulusSet`),
   modulo-$2\pi$ projection `projectPhaseAngle` with range, identity-on-feasible, idempotence, and
   phase-invariance properties, and the projected gradient update step `projectedGradientStep`.
2. **SIM wave-domain phase derivatives**:
   coordinatewise partial derivative of $\mathbf{g}_{\mathrm{SIM}}$ with respect to
   $\theta_{\ell,m}$, partial derivatives of $\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$ and
   $\tilde{\sigma}^2 = \frac{\alpha}{K+1}\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$ via the conjugated
   variance-gradient vector
   $\mathbf{g}_\ell = \overline{\mathbf{D}_\ell^{\mathsf{H}}\mathbf{g}_{\mathrm{SIM}}} \odot
   \mathbf{u}_\ell$, a counterexample disproving the unconjugated expression at $L = 0, M = 1$, and
   the partial derivatives of $\delta$ and $|\delta|$ via the phase-normalized LoS gradient vector
   $\tilde{\mathbf{g}}_\ell^{(\delta)} = \frac{\bar{\delta}}{|\delta|}(\mathbf{u}_\ell \odot
   \mathbf{D}_\ell^{\mathsf{T}}\bar{\mathbf{h}})$.

## Main declarations

* `Papers.«arxiv-2605.22053».phaseAngleSet`, `Papers.«arxiv-2605.22053».unitModulusSet`,
  `Papers.«arxiv-2605.22053».metaAtomPhase_mem_unitModulusSet`,
  `Papers.«arxiv-2605.22053».projectPhaseAngle`,
  `Papers.«arxiv-2605.22053».projectPhaseAngle_mem_phaseAngleSet`,
  `Papers.«arxiv-2605.22053».projectPhaseAngle_eq_self`,
  `Papers.«arxiv-2605.22053».metaAtomPhase_projectPhaseAngle`,
  `Papers.«arxiv-2605.22053».simLayerDiag_projectPhaseAngle`,
  `Papers.«arxiv-2605.22053».projectedGradientStep`,
  `Papers.«arxiv-2605.22053».projectedGradientStep_mem_phaseAngleSet`.
* `Papers.«arxiv-2605.22053».updateLayerPhase`,
  `Papers.«arxiv-2605.22053».hasDerivAt_simPrecodingVec_phase`,
  `Papers.«arxiv-2605.22053».simVarianceGradVec`,
  `Papers.«arxiv-2605.22053».hasDerivAt_norm_sq_simPrecodingVec_phase`,
  `Papers.«arxiv-2605.22053».hasDerivAt_effectiveVariance_phase`,
  `Papers.«arxiv-2605.22053».unconjugated_simVarianceGradVec_counterexample`,
  `Papers.«arxiv-2605.22053».simLosPostVec`, `Papers.«arxiv-2605.22053».simLosGradVec`,
  `Papers.«arxiv-2605.22053».simNormalizedLosGradVec`,
  `Papers.«arxiv-2605.22053».hasDerivAt_losComponent_phase`,
  `Papers.«arxiv-2605.22053».hasDerivAt_norm_losComponent_phase`,
  `Papers.«arxiv-2605.22053».unnormalized_simLosGradVec_counterexample`.

## Source correspondence

* `FAS_SIM_SPL.tex` (`arXiv:2605.22053v1`, Section IV & Appendix A):
  - `\label{eq:subeqns}`, `\label{Maximization1}`, `\label{Maximization4}`,
    `\label{Maximization3}`, `\label{Maximization8}`, `\label{Algoa1}`:
    `phaseAngleSet`, `unitModulusSet`, `metaAtomPhase_mem_unitModulusSet`, `projectPhaseAngle`,
    `projectPhaseAngle_mem_phaseAngleSet`, `projectPhaseAngle_eq_self`,
    `metaAtomPhase_projectPhaseAngle`, `simLayerDiag_projectPhaseAngle`, `projectedGradientStep`,
    `projectedGradientStep_mem_phaseAngleSet`.
  - `\label{der1}` (Eq. (24)), `\label{eq1}` (Eq. (25)), `\label{eq2}` (Eq. (28)),
    `\label{der2}` (Eq. (29)), `\label{eq:dsigma_dtheta}` (Eq. (30)):
    `hasDerivAt_simPrecodingVec_phase`, `simVarianceGradVec`,
    `hasDerivAt_norm_sq_simPrecodingVec_phase`, `hasDerivAt_effectiveVariance_phase`,
    `unconjugated_simVarianceGradVec_counterexample`.
  - `\label{eq:dabsdelta_dtheta}` (Eq. (33)): `simLosPostVec`, `simLosGradVec`,
    `simNormalizedLosGradVec`, `hasDerivAt_losComponent_phase`,
    `hasDerivAt_norm_losComponent_phase`, `unnormalized_simLosGradVec_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_22053

open MeasureTheory Filter Set Complex Matrix
open scoped BigOperators Matrix ComplexOrder Real Topology

/-! ### 1. Phase-shift constraint manifold and modulo-$2\pi$ projection -/

section PhaseConstraintAndProjection

variable {M : ℕ}

/-- Feasible phase-angle hypercube $[0, 2\pi)^M$ for a single $M$-atom SIM metasurface layer. -/
def phaseAngleSet (M : ℕ) : Set (Fin M → ℝ) :=
  {θ | ∀ m, θ m ∈ Ico 0 (2 * Real.pi)}

/-- Unfolds `phaseAngleSet` to $\{ \theta \in \mathbb{R}^M \mid \forall m, \theta_m \in [0, 2\pi)
\}$. -/
theorem phaseAngleSet_def (M : ℕ) :
    phaseAngleSet M = {θ | ∀ m, θ m ∈ Ico 0 (2 * Real.pi)} := by rfl

@[simp, grind =]
theorem mem_phaseAngleSet_iff (θ : Fin M → ℝ) :
    θ ∈ phaseAngleSet M ↔ ∀ m, 0 ≤ θ m ∧ θ m < 2 * Real.pi := by
  simp [phaseAngleSet_def]

/-- Unit-modulus complex constraint manifold
$\Theta_\ell = \{ z \in \mathbb{C}^M \mid \forall m, |z_m| = 1 \}$ associated with the diagonal
entries of a SIM layer phase-shift matrix $\boldsymbol{\Theta}_\ell$. -/
def unitModulusSet (M : ℕ) : Set (Fin M → ℂ) :=
  {z | ∀ m, ‖z m‖ = 1}

/-- Unfolds `unitModulusSet` to $\{ z \in \mathbb{C}^M \mid \forall m, \|z_m\| = 1 \}$. -/
theorem unitModulusSet_def (M : ℕ) :
    unitModulusSet M = {z | ∀ m, ‖z m‖ = 1} := by rfl

@[simp, grind =]
theorem mem_unitModulusSet_iff (z : Fin M → ℂ) :
    z ∈ unitModulusSet M ↔ ∀ m, ‖z m‖ = 1 := by
  simp [unitModulusSet_def]

/-- Every real phase vector $\theta \in \mathbb{R}^M$ maps to a complex vector of unit-modulus
meta-atom phase shifts $\mathrm{e}^{\mathrm{i}\theta_m} \in \Theta_\ell$. -/
theorem metaAtomPhase_mem_unitModulusSet (θ : Fin M → ℝ) :
    (fun m ↦ metaAtomPhase (θ m)) ∈ unitModulusSet M := by
  rw [mem_unitModulusSet_iff]
  intro m
  exact norm_metaAtomPhase (θ m)

/-- Modulo-$2\pi$ phase-angle projection operator $P_{\Theta_\ell} : \mathbb{R}^M \to [0, 2\pi)^M$
mapping each phase coordinate $\theta_m$ to $\theta_m - 2\pi \lfloor \theta_m / (2\pi) \rfloor \in
[0, 2\pi)$ while preserving $\mathrm{e}^{\mathrm{i}\theta_m}$. -/
def projectPhaseAngle (θ : Fin M → ℝ) : Fin M → ℝ :=
  fun m ↦ θ m - 2 * Real.pi * ⌊θ m / (2 * Real.pi)⌋

/-- Unfolds `projectPhaseAngle` to its coordinatewise modulo-$2\pi$ reduction. -/
theorem projectPhaseAngle_def (θ : Fin M → ℝ) :
    projectPhaseAngle θ = fun m ↦ θ m - 2 * Real.pi * ⌊θ m / (2 * Real.pi)⌋ := by rfl

theorem projectPhaseAngle_apply (θ : Fin M → ℝ) (m : Fin M) :
    projectPhaseAngle θ m = θ m - 2 * Real.pi * ⌊θ m / (2 * Real.pi)⌋ := by rfl

/-- The modulo-$2\pi$ projection $P_{\Theta_\ell}(\theta)$ always lies in $[0, 2\pi)^M$. -/
theorem projectPhaseAngle_mem_phaseAngleSet (θ : Fin M → ℝ) :
    projectPhaseAngle θ ∈ phaseAngleSet M := by
  rw [mem_phaseAngleSet_iff]
  intro m
  rw [projectPhaseAngle_apply]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hle : 2 * Real.pi * (⌊θ m / (2 * Real.pi)⌋ : ℝ) ≤ θ m :=
    (le_div_iff₀' h2pi).mp (Int.floor_le (θ m / (2 * Real.pi)))
  have hlt : θ m < 2 * Real.pi * ((⌊θ m / (2 * Real.pi)⌋ : ℝ) + 1) :=
    (div_lt_iff₀' h2pi).mp (Int.lt_floor_add_one (θ m / (2 * Real.pi)))
  constructor <;> linarith

/-- The projection operator $P_{\Theta_\ell}$ is the identity on feasible phase vectors
$\theta \in [0, 2\pi)^M$. -/
theorem projectPhaseAngle_eq_self {θ : Fin M → ℝ} (hθ : θ ∈ phaseAngleSet M) :
    projectPhaseAngle θ = θ := by
  ext m
  rw [projectPhaseAngle_apply]
  obtain ⟨h0, h2pi⟩ := (mem_phaseAngleSet_iff θ).mp hθ m
  have hpos : 0 < 2 * Real.pi := by positivity
  have hfloor : ⌊θ m / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    simpa using ⟨div_nonneg h0 hpos.le, (div_lt_one hpos).mpr h2pi⟩
  simp [hfloor]

/-- The projection operator $P_{\Theta_\ell}$ is idempotent. -/
@[simp, grind =]
theorem projectPhaseAngle_idem (θ : Fin M → ℝ) :
    projectPhaseAngle (projectPhaseAngle θ) = projectPhaseAngle θ :=
  projectPhaseAngle_eq_self (projectPhaseAngle_mem_phaseAngleSet θ)

/-- Modulo-$2\pi$ phase projection preserves the complex unit-modulus phase shift
$\mathrm{e}^{\mathrm{i}\theta_m}$. -/
@[simp, grind =]
theorem metaAtomPhase_projectPhaseAngle (θ : Fin M → ℝ) (m : Fin M) :
    metaAtomPhase (projectPhaseAngle θ m) = metaAtomPhase (θ m) := by
  rw [projectPhaseAngle_apply, metaAtomPhase_def, metaAtomPhase_def]
  have hexp :
      Complex.I * ((θ m - 2 * Real.pi * (⌊θ m / (2 * Real.pi)⌋ : ℝ) : ℝ) : ℂ) =
        Complex.I * (θ m : ℂ) + (-⌊θ m / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
    mul_one]

/-- Modulo-$2\pi$ phase projection preserves the diagonal SIM layer matrix
$\boldsymbol{\Theta}_\ell$. -/
@[simp, grind =]
theorem simLayerDiag_projectPhaseAngle (θ : Fin M → ℝ) :
    simLayerDiag (projectPhaseAngle θ) = simLayerDiag θ := by
  rw [simLayerDiag_def, simLayerDiag_def]
  congr 1
  ext m
  exact metaAtomPhase_projectPhaseAngle θ m

/-- Single iteration update $\theta_{\ell}^{i+1} = P_{\Theta_\ell}(\theta_\ell^i + \bar{\mu}_i g)$
of the projected gradient method for layer $\ell$ with step size $\bar{\mu}_i$ and gradient
direction $g \in \mathbb{R}^M$. -/
def projectedGradientStep (μBar : ℝ) (θ grad : Fin M → ℝ) : Fin M → ℝ :=
  projectPhaseAngle (fun m ↦ θ m + μBar * grad m)

/-- Unfolds `projectedGradientStep` to `projectPhaseAngle` applied to the gradient step. -/
theorem projectedGradientStep_def (μBar : ℝ) (θ grad : Fin M → ℝ) :
    projectedGradientStep μBar θ grad = projectPhaseAngle (fun m ↦ θ m + μBar * grad m) := by rfl

/-- Every projected gradient iterate lands in the feasible phase set $[0, 2\pi)^M$. -/
theorem projectedGradientStep_mem_phaseAngleSet (μBar : ℝ) (θ grad : Fin M → ℝ) :
    projectedGradientStep μBar θ grad ∈ phaseAngleSet M :=
  projectPhaseAngle_mem_phaseAngleSet _

/-- Every projected gradient iterate induces a complex phase-shift vector on the unit-modulus
manifold $\Theta_\ell$. -/
theorem metaAtomPhase_projectedGradientStep_mem_unitModulusSet (μBar : ℝ) (θ grad : Fin M → ℝ) :
    (fun m ↦ metaAtomPhase (projectedGradientStep μBar θ grad m)) ∈ unitModulusSet M :=
  metaAtomPhase_mem_unitModulusSet _

/-- The SIM diagonal phase-shift matrix at the projected iterate coincides with that of the
unprojected gradient step $\theta_\ell + \bar{\mu}_i g$. -/
@[simp, grind =]
theorem simLayerDiag_projectedGradientStep (μBar : ℝ) (θ grad : Fin M → ℝ) :
    simLayerDiag (projectedGradientStep μBar θ grad) =
      simLayerDiag (fun m ↦ θ m + μBar * grad m) :=
  simLayerDiag_projectPhaseAngle _

end PhaseConstraintAndProjection

/-! ### 2. Derivatives of $\mathbf{g}_{\mathrm{SIM}}$, $\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$,
$\tilde{\sigma}^2$, and $|\delta|$ with respect to $\theta_{\ell,m}$ -/

section SIMPhaseDerivatives

variable {L M : ℕ}

/-- Replaces the $(ℓ, m)$-th meta-atom phase angle $\theta_{\ell,m}$ in a multi-layer SIM phase
configuration $\theta$ by $\vartheta \in \mathbb{R}$, keeping all other meta-atoms fixed. -/
def updateLayerPhase (θ : Fin (L + 1) → Fin M → ℝ) (ℓ : Fin (L + 1)) (m : Fin M) (ϑ : ℝ) :
    Fin (L + 1) → Fin M → ℝ :=
  Function.update θ ℓ (Function.update (θ ℓ) m ϑ)

/-- Unfolds `updateLayerPhase` to nested `Function.update`. -/
theorem updateLayerPhase_def (θ : Fin (L + 1) → Fin M → ℝ) (ℓ : Fin (L + 1))
    (m : Fin M) (ϑ : ℝ) :
    updateLayerPhase θ ℓ m ϑ = Function.update θ ℓ (Function.update (θ ℓ) m ϑ) := by rfl

@[simp, grind =]
theorem updateLayerPhase_self (θ : Fin (L + 1) → Fin M → ℝ) (ℓ : Fin (L + 1)) (m : Fin M) :
    updateLayerPhase θ ℓ m (θ ℓ m) = θ := by
  simp [updateLayerPhase_def]

@[simp, grind =]
theorem updateLayerPhase_same (θ : Fin (L + 1) → Fin M → ℝ) (ℓ : Fin (L + 1))
    (m : Fin M) (ϑ : ℝ) :
    updateLayerPhase θ ℓ m ϑ ℓ = Function.update (θ ℓ) m ϑ := by
  simp [updateLayerPhase_def]

theorem updateLayerPhase_of_ne (θ : Fin (L + 1) → Fin M → ℝ) {ℓ ℓ' : Fin (L + 1)}
    (h : ℓ' ≠ ℓ) (m : Fin M) (ϑ : ℝ) :
    updateLayerPhase θ ℓ m ϑ ℓ' = θ ℓ' := by
  simp [updateLayerPhase_def, h]

private theorem updateLayerPhase_castSucc {K : ℕ} (θ : Fin (K + 2) → Fin M → ℝ)
    {ℓ : Fin (K + 2)} (h : ℓ ≠ Fin.last (K + 1)) (m : Fin M) (ϑ : ℝ) :
    (fun i : Fin (K + 1) ↦ updateLayerPhase θ ℓ m ϑ i.castSucc) =
      updateLayerPhase (fun i : Fin (K + 1) ↦ θ i.castSucc) (ℓ.castPred h) m ϑ := by
  ext i n
  by_cases hi : i = ℓ.castPred h
  · subst hi
    simp
  · have hi' : i.castSucc ≠ ℓ := by
      intro hEq
      apply hi
      exact (Fin.castSucc_inj.mp (hEq.trans (Fin.castSucc_castPred ℓ h).symm))
    simp [updateLayerPhase_def, hi, hi']

/-- The post-layer propagation matrix $\mathbf{D}_\ell$ depends only on layers strictly after layer
$\ell$ and is invariant under phase updates within layer $\ell$. -/
@[simp, grind =]
theorem simPostMatrix_updateLayerPhase :
    ∀ {L : ℕ} (θ : Fin (L + 1) → Fin M → ℝ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
      (ℓ : Fin (L + 1)) (m : Fin M) (ϑ : ℝ),
      simPostMatrix (updateLayerPhase θ ℓ m ϑ) W ℓ = simPostMatrix θ W ℓ
  | 0, θ, W, ℓ, m, ϑ => by
      rw [simPostMatrix_zero, simPostMatrix_zero]
  | K + 1, θ, W, ℓ, m, ϑ => by
      rw [simPostMatrix_succ, simPostMatrix_succ]
      split_ifs with h
      · rfl
      · have hlast : Fin.last (K + 1) ≠ ℓ := Ne.symm h
        rw [updateLayerPhase_of_ne θ hlast m ϑ, updateLayerPhase_castSucc θ h m ϑ,
          simPostMatrix_updateLayerPhase (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc)
            (ℓ.castPred h) m ϑ]

/-- The pre-layer excitation vector $\mathbf{u}_\ell$ depends only on layers strictly before layer
$\ell$ and is invariant under phase updates within layer $\ell$. -/
@[simp, grind =]
theorem simPreVec_updateLayerPhase :
    ∀ {L : ℕ} (θ : Fin (L + 1) → Fin M → ℝ) (W : Fin L → Matrix (Fin M) (Fin M) ℂ)
      (w₁ : Fin M → ℂ) (ℓ : Fin (L + 1)) (m : Fin M) (ϑ : ℝ),
      simPreVec (updateLayerPhase θ ℓ m ϑ) W w₁ ℓ = simPreVec θ W w₁ ℓ
  | 0, θ, W, w₁, ℓ, m, ϑ => by
      rw [simPreVec_zero, simPreVec_zero]
  | K + 1, θ, W, w₁, ℓ, m, ϑ => by
      rw [simPreVec_succ, simPreVec_succ]
      split_ifs with h
      · subst h
        have hcast :
            (fun i : Fin (K + 1) ↦ updateLayerPhase θ (Fin.last (K + 1)) m ϑ i.castSucc) =
              fun i : Fin (K + 1) ↦ θ i.castSucc := by
          ext i n
          rw [updateLayerPhase_of_ne θ (Fin.castSucc_ne_last i) m ϑ]
        rw [hcast]
      · rw [updateLayerPhase_castSucc θ h m ϑ,
          simPreVec_updateLayerPhase (fun i ↦ θ i.castSucc) (fun i ↦ W i.castSucc) w₁
            (ℓ.castPred h) m ϑ]

/-- Derivative of a single meta-atom unit-modulus phase shift:
$\frac{\mathrm{d}}{\mathrm{d}\vartheta}\mathrm{e}^{\mathrm{i}\vartheta} =
\mathrm{i}\,\mathrm{e}^{\mathrm{i}\vartheta}$. -/
theorem hasDerivAt_metaAtomPhase (ϑ : ℝ) :
    HasDerivAt metaAtomPhase (Complex.I * metaAtomPhase ϑ) ϑ := by
  have hfun : metaAtomPhase = fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) :=
    funext metaAtomPhase_def
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I ϑ := by
    simpa using ((hasDerivAt_id ϑ).ofReal_comp).const_mul Complex.I
  simpa [mul_comm] using hlin.cexp

/-- Coordinatewise partial derivative of the SIM wave-domain precoding vector
$\mathbf{g}_{\mathrm{SIM}}$ with respect to $\theta_{\ell,m}$:
$$\frac{\partial (\mathbf{g}_{\mathrm{SIM}})_i}{\partial \theta_{\ell,m}} =
\mathrm{i}\,\mathrm{e}^{\mathrm{i}\theta_{\ell,m}}\,u_{\ell,m}\,(\mathbf{D}_\ell)_{i,m}.$$ -/
theorem hasDerivAt_simPrecodingVec_phase (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ)
    (ℓ : Fin (L + 1)) (m i : Fin M) :
    HasDerivAt (fun ϑ : ℝ ↦ simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁ i)
      (Complex.I * metaAtomPhase (θ ℓ m) * simPreVec θ W w₁ ℓ m * simPostMatrix θ W ℓ i m)
      (θ ℓ m) := by
  have hfun :
      (fun ϑ : ℝ ↦ simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁ i) =
        fun ϑ : ℝ ↦ ∑ j : Fin M,
          simPostMatrix θ W ℓ i j *
            (metaAtomPhase (Function.update (θ ℓ) m ϑ j) * simPreVec θ W w₁ ℓ j) := by
    ext ϑ
    rw [simPrecodingVec_eq_post_mul_diag_mul_pre L (updateLayerPhase θ ℓ m ϑ) W w₁ ℓ,
      simPostMatrix_updateLayerPhase, simPreVec_updateLayerPhase, updateLayerPhase_same,
      ← Matrix.mulVec_mulVec]
    change ∑ j : Fin M, simPostMatrix θ W ℓ i j *
      (simLayerDiag (Function.update (θ ℓ) m ϑ) *ᵥ simPreVec θ W w₁ ℓ) j = _
    simp only [simLayerDiag_mulVec]
  rw [hfun]
  have hsum :
      HasDerivAt
        (fun ϑ : ℝ ↦ ∑ j : Fin M,
          simPostMatrix θ W ℓ i j *
            (metaAtomPhase (Function.update (θ ℓ) m ϑ j) * simPreVec θ W w₁ ℓ j))
        (∑ j : Fin M,
          if j = m then
            Complex.I * metaAtomPhase (θ ℓ m) * simPreVec θ W w₁ ℓ m * simPostMatrix θ W ℓ i m
          else 0)
        (θ ℓ m) := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    by_cases hj : j = m
    · subst hj
      simp only [Function.update_self, ↓reduceIte]
      refine (((hasDerivAt_metaAtomPhase (θ ℓ j)).mul_const
        (simPreVec θ W w₁ ℓ j)).const_mul (simPostMatrix θ W ℓ i j)).congr_deriv ?_
      ring
    · simp only [Function.update_of_ne hj, hj, ↓reduceIte]
      exact hasDerivAt_const (θ ℓ m) _
  simpa using hsum

private theorem hasDerivAt_norm_sq_of_hasDerivAt {z : ℝ → ℂ} {z' : ℂ} {ϑ₀ : ℝ}
    (hz : HasDerivAt z z' ϑ₀) :
    HasDerivAt (fun ϑ : ℝ ↦ ‖z ϑ‖ ^ 2) (2 * (star (z ϑ₀) * z').re) ϑ₀ := by
  have hre : HasDerivAt (fun ϑ : ℝ ↦ (z ϑ).re) z'.re ϑ₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt ϑ₀ hz
  have him : HasDerivAt (fun ϑ : ℝ ↦ (z ϑ).im) z'.im ϑ₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt ϑ₀ hz
  have hsq : (fun ϑ : ℝ ↦ ‖z ϑ‖ ^ 2) = fun ϑ : ℝ ↦ (z ϑ).re ^ 2 + (z ϑ).im ^ 2 := by
    ext ϑ
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq]
  refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Auxiliary variance-gradient vector
$\mathbf{g}_\ell = \overline{\mathbf{D}_\ell^{\mathsf{H}}\mathbf{g}_{\mathrm{SIM}}} \odot
\mathbf{u}_\ell \in \mathbb{C}^M$ for layer $\ell$, with $m$-th component
$(\mathbf{g}_\ell)_m = u_{\ell,m}\,\mathbf{g}_{\mathrm{SIM}}^{\mathsf{H}}\mathbf{d}_{\ell,m}$. -/
def simVarianceGradVec (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ)
    (ℓ : Fin (L + 1)) : Fin M → ℂ :=
  fun m ↦ star ((simPostMatrix θ W ℓ)ᴴ *ᵥ simPrecodingVec L θ W w₁) m * simPreVec θ W w₁ ℓ m

/-- Unfolds `simVarianceGradVec` to the Hadamard product of
$\overline{\mathbf{D}_\ell^{\mathsf{H}}\mathbf{g}_{\mathrm{SIM}}}$ and $\mathbf{u}_\ell$. -/
theorem simVarianceGradVec_def (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ) (ℓ : Fin (L + 1)) :
    simVarianceGradVec θ W w₁ ℓ =
      fun m ↦ star ((simPostMatrix θ W ℓ)ᴴ *ᵥ simPrecodingVec L θ W w₁) m *
        simPreVec θ W w₁ ℓ m := by rfl

/-- Componentwise expansion
$(\mathbf{g}_\ell)_m = \bigl(\sum_i \overline{(\mathbf{g}_{\mathrm{SIM}})_i}
\,(\mathbf{D}_\ell)_{i,m}\bigr) u_{\ell,m}$. -/
theorem simVarianceGradVec_apply (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ)
    (ℓ : Fin (L + 1)) (m : Fin M) :
    simVarianceGradVec θ W w₁ ℓ m =
      (∑ i : Fin M, star (simPrecodingVec L θ W w₁ i) * simPostMatrix θ W ℓ i m) *
        simPreVec θ W w₁ ℓ m := by
  simp [simVarianceGradVec_def, Matrix.mulVec, dotProduct, mul_comm]

/-- Partial derivative of the squared Euclidean norm $\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$ with
respect to $\theta_{\ell,m}$:
$$\frac{\partial \|\mathbf{g}_{\mathrm{SIM}}\|_2^2}{\partial \theta_{\ell,m}} =
-2\,\mathrm{Im}\!\left\{\mathrm{e}^{\mathrm{i}\theta_{\ell,m}} (\mathbf{g}_\ell)_m\right\}.$$ -/
theorem hasDerivAt_norm_sq_simPrecodingVec_phase (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ)
    (ℓ : Fin (L + 1)) (m : Fin M) :
    HasDerivAt
      (fun ϑ : ℝ ↦ ∑ i : Fin M, ‖simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁ i‖ ^ 2)
      (-2 * (metaAtomPhase (θ ℓ m) * simVarianceGradVec θ W w₁ ℓ m).im)
      (θ ℓ m) := by
  have hsum :
      HasDerivAt
        (fun ϑ : ℝ ↦ ∑ i : Fin M, ‖simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁ i‖ ^ 2)
        (∑ i : Fin M,
          2 * (star (simPrecodingVec L θ W w₁ i) *
            (Complex.I * metaAtomPhase (θ ℓ m) * simPreVec θ W w₁ ℓ m *
              simPostMatrix θ W ℓ i m)).re)
        (θ ℓ m) := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hi := hasDerivAt_norm_sq_of_hasDerivAt (hasDerivAt_simPrecodingVec_phase θ W w₁ ℓ m i)
    simpa only [updateLayerPhase_self] using hi
  refine hsum.congr_deriv ?_
  rw [simVarianceGradVec_apply, Finset.sum_mul, Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul :
      star (simPrecodingVec L θ W w₁ i) *
          (Complex.I * metaAtomPhase (θ ℓ m) * simPreVec θ W w₁ ℓ m * simPostMatrix θ W ℓ i m) =
        Complex.I *
          (metaAtomPhase (θ ℓ m) *
            (star (simPrecodingVec L θ W w₁ i) * simPostMatrix θ W ℓ i m *
              simPreVec θ W w₁ ℓ m)) := by
    ring
  rw [hmul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  ring

/-- Partial derivative of the effective NLoS variance
$\tilde{\sigma}^2 = \frac{\alpha}{K + 1}\|\mathbf{g}_{\mathrm{SIM}}\|_2^2$ with respect to
$\theta_{\ell,m}$:
$$\frac{\partial \tilde{\sigma}^2}{\partial \theta_{\ell,m}} =
-\frac{2\alpha}{K + 1}\,\mathrm{Im}\!\left\{\mathrm{e}^{\mathrm{i}\theta_{\ell,m}}
(\mathbf{g}_\ell)_m\right\}.$$ -/
theorem hasDerivAt_effectiveVariance_phase (α K : ℝ) (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ : Fin M → ℂ)
    (ℓ : Fin (L + 1)) (m : Fin M) :
    HasDerivAt
      (fun ϑ : ℝ ↦ effectiveVariance α K (simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁))
      (-(2 * α / (K + 1)) * (metaAtomPhase (θ ℓ m) * simVarianceGradVec θ W w₁ ℓ m).im)
      (θ ℓ m) := by
  have heq :
      (fun ϑ : ℝ ↦ effectiveVariance α K (simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁)) =
        fun ϑ : ℝ ↦
          α / (K + 1) * ∑ i : Fin M, ‖simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁ i‖ ^ 2 := by
    ext ϑ
    rw [effectiveVariance_def]
  rw [heq]
  refine ((hasDerivAt_norm_sq_simPrecodingVec_phase θ W w₁ ℓ m).const_mul
    (α / (K + 1))).congr_deriv ?_
  ring

/-- Counterexample demonstrating that omitting the complex conjugation on
$\mathbf{D}_\ell^{\mathsf{H}}\mathbf{g}_{\mathrm{SIM}}$ in the definition of $\mathbf{g}_\ell$
(Appendix A, Eq. (30), line 539) yields a nonzero quantity $-\frac{2\alpha}{K + 1} \ne 0$ on a
two-layer, two-atom SIM ($L = 1, M = 2, \mathbf{W}_2 = \mathbf{I}_2, \mathbf{w}_1 =
(1, 1)^{\mathsf{T}}, \theta_{0,m} = \pi / 4, \theta_{1,m} = 0$), whereas the effective variance
$\tilde{\sigma}^2 =
  \frac{2\alpha}{K + 1}$ is constant in $\theta_{0,0}$ with true derivative $0$. -/
theorem unconjugated_simVarianceGradVec_counterexample {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K) :
    let θ : Fin 2 → Fin 2 → ℝ := fun ℓ _ ↦ if ℓ = 0 then Real.pi / 4 else 0
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let w₁ : Fin 2 → ℂ := fun _ ↦ 1
    let unconjGrad : ℂ :=
      (((simPostMatrix θ W 0)ᴴ *ᵥ simPrecodingVec 1 θ W w₁) 0) * simPreVec θ W w₁ 0 0
    HasDerivAt
      (fun ϑ : ℝ ↦ effectiveVariance α K (simPrecodingVec 1 (updateLayerPhase θ 0 0 ϑ) W w₁))
      0 (θ 0 0) ∧
    -(2 * α / (K + 1)) * (metaAtomPhase (θ 0 0) * unconjGrad).im = -(2 * α / (K + 1)) ∧
    -(2 * α / (K + 1)) * (metaAtomPhase (θ 0 0) * unconjGrad).im ≠ 0 := by
  intro θ W w₁ unconjGrad
  have hdiag1 : simLayerDiag (θ 1) = 1 := by
    ext r c
    by_cases h : r = c
    · subst h
      simp [θ, metaAtomPhase_def]
    · simp [simLayerDiag_def, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hconst :
      (fun ϑ : ℝ ↦ effectiveVariance α K (simPrecodingVec 1 (updateLayerPhase θ 0 0 ϑ) W w₁)) =
        fun _ ↦ 2 * (α / (K + 1)) := by
    ext ϑ
    rw [effectiveVariance_def, Fin.sum_univ_two]
    have hvec : ∀ i : Fin 2,
        simPrecodingVec 1 (updateLayerPhase θ 0 0 ϑ) W w₁ i =
          metaAtomPhase (Function.update (θ 0) 0 ϑ i) := by
      intro i
      rw [simPrecodingVec_succ, simPrecodingVec_zero]
      have h1 : updateLayerPhase θ 0 0 ϑ (Fin.last 1) = θ 1 :=
        updateLayerPhase_of_ne θ (by decide : (Fin.last 1 : Fin 2) ≠ 0) 0 ϑ
      have h0 : updateLayerPhase θ 0 0 ϑ (0 : Fin 1).castSucc = Function.update (θ 0) 0 ϑ := by
        simp
      change ((simLayerDiag (updateLayerPhase θ 0 0 ϑ (Fin.last 1)) * W (Fin.last 0)) *ᵥ
        (simLayerDiag (updateLayerPhase θ 0 0 ϑ (0 : Fin 1).castSucc) *ᵥ w₁)) i = _
      rw [h1, h0, hdiag1]
      simp [W, w₁]
    rw [hvec 0, hvec 1, norm_metaAtomPhase, norm_metaAtomPhase]
    ring
  have hunconj : (metaAtomPhase (θ 0 0) * unconjGrad).im = 1 := by
    have hpost : simPostMatrix θ W 0 = 1 := by
      rw [simPostMatrix_succ]
      simp [W, hdiag1]
    have hpre : simPreVec θ W w₁ 0 = w₁ := by
      rw [simPreVec_succ]
      simp
    have hg : simPrecodingVec 1 θ W w₁ 0 = metaAtomPhase (Real.pi / 4) := by
      rw [simPrecodingVec_succ, simPrecodingVec_zero]
      change ((simLayerDiag (θ 1) * W 0) *ᵥ (simLayerDiag (θ 0) *ᵥ w₁)) 0 = _
      rw [hdiag1]
      simp [W, w₁, θ]
    have hu : unconjGrad = metaAtomPhase (Real.pi / 4) := by
      dsimp only [unconjGrad]
      rw [hpost, hpre, Matrix.conjTranspose_one, Matrix.one_mulVec, hg]
      simp [w₁]
    rw [hu]
    change (metaAtomPhase (Real.pi / 4) * metaAtomPhase (Real.pi / 4)).im = 1
    rw [metaAtomPhase_def, ← Complex.exp_add]
    have harg :
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [hconst]
    exact hasDerivAt_const (θ 0 0) (2 * (α / (K + 1)))
  · rw [hunconj, mul_one]
  · rw [hunconj, mul_one]
    have hpos : 0 < 2 * α / (K + 1) := by positivity
    linarith

/-- Post-layer LoS projection vector $\mathbf{s}_\ell \triangleq \mathbf{D}_\ell^{\mathsf{T}}
\bar{\mathbf{h}} \in \mathbb{C}^M$. -/
def simLosPostVec (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (hBar : Fin M → ℂ)
    (ℓ : Fin (L + 1)) : Fin M → ℂ :=
  (simPostMatrix θ W ℓ)ᵀ *ᵥ hBar

/-- Unfolds `simLosPostVec` to $\mathbf{D}_\ell^{\mathsf{T}} \bar{\mathbf{h}}$. -/
theorem simLosPostVec_def (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (hBar : Fin M → ℂ) (ℓ : Fin (L + 1)) :
    simLosPostVec θ W hBar ℓ = (simPostMatrix θ W ℓ)ᵀ *ᵥ hBar := by rfl

/-- Unnormalized LoS gradient vector $\mathbf{g}_\ell^{(\delta)} \triangleq \mathbf{u}_\ell \odot
\mathbf{s}_\ell \in \mathbb{C}^M$. -/
def simLosGradVec (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (ℓ : Fin (L + 1)) : Fin M → ℂ :=
  fun m ↦ simPreVec θ W w₁ ℓ m * simLosPostVec θ W hBar ℓ m

/-- Unfolds `simLosGradVec` to the Hadamard product $\mathbf{u}_\ell \odot \mathbf{s}_\ell$. -/
theorem simLosGradVec_def (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ) (ℓ : Fin (L + 1)) :
    simLosGradVec θ W w₁ hBar ℓ =
      fun m ↦ simPreVec θ W w₁ ℓ m * simLosPostVec θ W hBar ℓ m := by rfl

/-- Phase-normalized LoS gradient vector
$\tilde{\mathbf{g}}_\ell^{(\delta)} = \frac{\bar{\delta}}{|\delta|}\,\mathbf{g}_\ell^{(\delta)}
\in \mathbb{C}^M$ appearing in the partial derivative of $|\delta|$ with respect to
$\theta_{\ell,m}$. -/
def simNormalizedLosGradVec (α K : ℝ) (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (ℓ : Fin (L + 1)) : Fin M → ℂ :=
  fun m ↦
    (star (losComponent α K hBar (simPrecodingVec L θ W w₁)) /
      (‖losComponent α K hBar (simPrecodingVec L θ W w₁)‖ : ℂ)) *
      simLosGradVec θ W w₁ hBar ℓ m

/-- Unfolds `simNormalizedLosGradVec` to $\frac{\bar{\delta}}{\|\delta\|}\,
\mathbf{g}_\ell^{(\delta)}$. -/
theorem simNormalizedLosGradVec_def (α K : ℝ) (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ) (ℓ : Fin (L + 1)) :
    simNormalizedLosGradVec α K θ W w₁ hBar ℓ =
      fun m ↦
        (star (losComponent α K hBar (simPrecodingVec L θ W w₁)) /
          (‖losComponent α K hBar (simPrecodingVec L θ W w₁)‖ : ℂ)) *
          simLosGradVec θ W w₁ hBar ℓ m := by rfl

/-- Partial derivative of the complex LoS projection
$\delta = \sqrt{\frac{\alpha K}{K + 1}}\,\bar{\mathbf{h}}^{\mathsf{T}}\mathbf{g}_{\mathrm{SIM}}$
with respect to $\theta_{\ell,m}$:
$$\frac{\partial \delta}{\partial \theta_{\ell,m}} =
\mathrm{i}\sqrt{\frac{\alpha K}{K + 1}}\,\mathrm{e}^{\mathrm{i}\theta_{\ell,m}}
(\mathbf{g}_\ell^{(\delta)})_m.$$ -/
theorem hasDerivAt_losComponent_phase (α K : ℝ) (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (ℓ : Fin (L + 1)) (m : Fin M) :
    HasDerivAt
      (fun ϑ : ℝ ↦ losComponent α K hBar (simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁))
      ((Real.sqrt (α * K / (K + 1)) : ℂ) *
        (Complex.I * metaAtomPhase (θ ℓ m) * simLosGradVec θ W w₁ hBar ℓ m))
      (θ ℓ m) := by
  have heq :
      (fun ϑ : ℝ ↦ losComponent α K hBar (simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁)) =
        fun ϑ : ℝ ↦
          (Real.sqrt (α * K / (K + 1)) : ℂ) *
            ∑ i : Fin M, hBar i * simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁ i := by
    ext ϑ
    rw [losComponent_def]
    rfl
  rw [heq]
  have hsum :
      HasDerivAt
        (fun ϑ : ℝ ↦ ∑ i : Fin M, hBar i * simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁ i)
        (∑ i : Fin M,
          hBar i *
            (Complex.I * metaAtomPhase (θ ℓ m) * simPreVec θ W w₁ ℓ m *
              simPostMatrix θ W ℓ i m))
        (θ ℓ m) :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_simPrecodingVec_phase θ W w₁ ℓ m i).const_mul (hBar i)
  refine (hsum.const_mul (Real.sqrt (α * K / (K + 1)) : ℂ)).congr_deriv ?_
  rw [simLosGradVec_def, simLosPostVec_def]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Partial derivative of the LoS magnitude $|\delta|$ with respect to $\theta_{\ell,m}$ for
$\delta \ne 0$:
$$\frac{\partial |\delta|}{\partial \theta_{\ell,m}} =
-\sqrt{\frac{\alpha K}{K + 1}}\,\mathrm{Im}\!\left\{\mathrm{e}^{\mathrm{i}\theta_{\ell,m}}
(\tilde{\mathbf{g}}_\ell^{(\delta)})_m\right\}.$$ -/
theorem hasDerivAt_norm_losComponent_phase (α K : ℝ) (θ : Fin (L + 1) → Fin M → ℝ)
    (W : Fin L → Matrix (Fin M) (Fin M) ℂ) (w₁ hBar : Fin M → ℂ)
    (ℓ : Fin (L + 1)) (m : Fin M)
    (hδ : losComponent α K hBar (simPrecodingVec L θ W w₁) ≠ 0) :
    HasDerivAt
      (fun ϑ : ℝ ↦ ‖losComponent α K hBar (simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁)‖)
      (-Real.sqrt (α * K / (K + 1)) *
        (metaAtomPhase (θ ℓ m) * simNormalizedLosGradVec α K θ W w₁ hBar ℓ m).im)
      (θ ℓ m) := by
  let δ : ℝ → ℂ :=
    fun ϑ ↦ losComponent α K hBar (simPrecodingVec L (updateLayerPhase θ ℓ m ϑ) W w₁)
  have hδ0 : δ (θ ℓ m) = losComponent α K hBar (simPrecodingVec L θ W w₁) := by
    simp [δ]
  have hsq : HasDerivAt (fun ϑ : ℝ ↦ ‖δ ϑ‖ ^ 2)
      (2 * (star (δ (θ ℓ m)) *
        ((Real.sqrt (α * K / (K + 1)) : ℂ) *
          (Complex.I * metaAtomPhase (θ ℓ m) * simLosGradVec θ W w₁ hBar ℓ m))).re)
      (θ ℓ m) :=
    hasDerivAt_norm_sq_of_hasDerivAt (hasDerivAt_losComponent_phase α K θ W w₁ hBar ℓ m)
  have hnorm_ne : ‖δ (θ ℓ m)‖ ^ 2 ≠ 0 := by
    rw [hδ0]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hδ)
  have hsqrt := (Real.hasDerivAt_sqrt hnorm_ne).comp (θ ℓ m) hsq
  have hfun : ((Real.sqrt) ∘ fun ϑ : ℝ ↦ ‖δ ϑ‖ ^ 2) = fun ϑ : ℝ ↦ ‖δ ϑ‖ := by
    ext ϑ
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun, hδ0] at hsqrt
  refine hsqrt.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _), simNormalizedLosGradVec_def]
  set δc : ℂ := losComponent α K hBar (simPrecodingVec L θ W w₁)
  set c : ℝ := Real.sqrt (α * K / (K + 1))
  set z : ℂ := metaAtomPhase (θ ℓ m) * simLosGradVec θ W w₁ hBar ℓ m
  have hprod :
      star δc * ((c : ℂ) * (Complex.I * metaAtomPhase (θ ℓ m) * simLosGradVec θ W w₁ hBar ℓ m)) =
        (c : ℂ) * (Complex.I * (star δc * z)) := by
    dsimp only [z]
    ring
  have hdiv :
      metaAtomPhase (θ ℓ m) * ((star δc / (‖δc‖ : ℂ)) * simLosGradVec θ W w₁ hBar ℓ m) =
        (star δc * z) / (‖δc‖ : ℂ) := by
    dsimp only [z]
    ring
  rw [hprod, hdiv, Complex.re_ofReal_mul, Complex.div_ofReal_im, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  have hnorm0 : ‖δc‖ ≠ 0 := norm_ne_zero_iff.mpr hδ
  field_simp [hnorm0]

/-- Counterexample demonstrating that omitting the unit-phase factor $\bar{\delta}/|\delta|$ when
passing from $\mathbf{g}_\ell^{(\delta)} = \mathbf{u}_\ell \odot \mathbf{s}_\ell$ to
$\tilde{\mathbf{g}}_\ell^{(\delta)}$ in Equation (33) (`\label{eq:dabsdelta_dtheta}`) yields a
nonzero quantity $-\sqrt{\frac{\alpha K}{K + 1}} \ne 0$ on a two-layer, two-atom SIM
($L = 1$, $M = 2$, $\mathbf{W}_2 = \mathbf{I}_2$, $\mathbf{w}_1 = \bar{\mathbf{h}} =
(1, 1)^{\mathsf{T}}$, $\theta_{0,m} = \pi / 2$, $\theta_{1,m} = 0$) with $\alpha > 0, K > 0$,
whereas $\frac{\partial |\delta|}{\partial \theta_{0,0}} = 0$ at $\theta_{0,0} = \pi / 2$. -/
theorem unnormalized_simLosGradVec_counterexample {α K : ℝ} (hα : 0 < α) (hK : 0 < K) :
    let θ : Fin 2 → Fin 2 → ℝ := fun ℓ _ ↦ if ℓ = 0 then Real.pi / 2 else 0
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let w₁ : Fin 2 → ℂ := fun _ ↦ 1
    let hBar : Fin 2 → ℂ := fun _ ↦ 1
    losComponent α K hBar (simPrecodingVec 1 θ W w₁) ≠ 0 ∧
    HasDerivAt
      (fun ϑ : ℝ ↦ ‖losComponent α K hBar (simPrecodingVec 1 (updateLayerPhase θ 0 0 ϑ) W w₁)‖)
      0 (θ 0 0) ∧
    -Real.sqrt (α * K / (K + 1)) *
      (metaAtomPhase (θ 0 0) * simLosGradVec θ W w₁ hBar 0 0).im =
        -Real.sqrt (α * K / (K + 1)) ∧
    -Real.sqrt (α * K / (K + 1)) *
      (metaAtomPhase (θ 0 0) * simLosGradVec θ W w₁ hBar 0 0).im ≠ 0 := by
  intro θ W w₁ hBar
  have hAK : 0 < α * K / (K + 1) := by positivity
  have hdiag1 : simLayerDiag (θ 1) = 1 := by
    ext r c
    by_cases h : r = c
    · subst h
      simp [θ, metaAtomPhase_def]
    · simp [simLayerDiag_def, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hpost : simPostMatrix θ W 0 = 1 := by
    rw [simPostMatrix_succ]
    simp [W, hdiag1]
  have hpre : simPreVec θ W w₁ 0 = w₁ := by
    rw [simPreVec_succ]
    simp
  have hpi2 : metaAtomPhase (Real.pi / 2) = Complex.I := by
    rw [metaAtomPhase_def, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
    simp
  have hg : simPrecodingVec 1 θ W w₁ = fun _ ↦ Complex.I := by
    ext i
    rw [simPrecodingVec_succ, simPrecodingVec_zero]
    change ((simLayerDiag (θ 1) * W 0) *ᵥ (simLayerDiag (θ 0) *ᵥ w₁)) i = Complex.I
    rw [hdiag1]
    simp [W, w₁, θ, hpi2]
  have hδ_eq : losComponent α K hBar (simPrecodingVec 1 θ W w₁) =
      (Real.sqrt (α * K / (K + 1)) : ℂ) * (2 * Complex.I) := by
    rw [losComponent_def, hg, dotProduct, Fin.sum_univ_two]
    simp only [hBar, one_mul]
    ring
  have hδ_ne : losComponent α K hBar (simPrecodingVec 1 θ W w₁) ≠ 0 := by
    rw [hδ_eq]
    have hc : (Real.sqrt (α * K / (K + 1)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hAK).ne'
    exact mul_ne_zero hc (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hgrad : simLosGradVec θ W w₁ hBar 0 0 = 1 := by
    rw [simLosGradVec_def, simLosPostVec_def, hpost, hpre, Matrix.transpose_one,
      Matrix.one_mulVec]
    simp [w₁, hBar]
  have htrue :
      HasDerivAt
        (fun ϑ : ℝ ↦ ‖losComponent α K hBar (simPrecodingVec 1 (updateLayerPhase θ 0 0 ϑ) W w₁)‖)
        0 (θ 0 0) := by
    refine (hasDerivAt_norm_losComponent_phase α K θ W w₁ hBar 0 0 hδ_ne).congr_deriv ?_
    rw [simNormalizedLosGradVec_def]
    dsimp only
    rw [hgrad, mul_one, hδ_eq]
    have hnorm : ‖(Real.sqrt (α * K / (K + 1)) : ℂ) * (2 * Complex.I)‖ =
        2 * Real.sqrt (α * K / (K + 1)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_ofNat, Complex.norm_I, mul_one, mul_comm]
    have hc : (Real.sqrt (α * K / (K + 1)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hAK).ne'
    have hunit :
        star ((Real.sqrt (α * K / (K + 1)) : ℂ) * (2 * Complex.I)) /
          (‖(Real.sqrt (α * K / (K + 1)) : ℂ) * (2 * Complex.I)‖ : ℂ) = -Complex.I := by
      rw [hnorm]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofNat,
        Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hc]
    have hθ0 : metaAtomPhase (θ 0 0) = Complex.I := by
      simpa [θ] using hpi2
    rw [hunit, hθ0]
    simp
  have hunnorm : (metaAtomPhase (θ 0 0) * simLosGradVec θ W w₁ hBar 0 0).im = 1 := by
    rw [hgrad, mul_one]
    have hθ0 : metaAtomPhase (θ 0 0) = Complex.I := by simpa [θ] using hpi2
    rw [hθ0, Complex.I_im]
  refine ⟨hδ_ne, htrue, ?_, ?_⟩
  · rw [hunnorm, mul_one]
  · rw [hunnorm, mul_one]
    exact neg_ne_zero.mpr (Real.sqrt_pos.mpr hAK).ne'

end SIMPhaseDerivatives

end Papers.arxiv_2605_22053
