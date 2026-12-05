module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Dehghani, "Autonomous Physical
   Computation: A Categorical Closure Criterion for Physical and Neuromorphic Reservoirs",
   arXiv:2607.23902 (v1), https://arxiv.org/abs/2607.23902v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23902.ClosureAutonomy
public import Papers.arxiv_2607_23902.CoarseGrainingSymbolization
public import Papers.arxiv_2607_23902.WaveMemoryErasure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Real

/-!
# Closed-Loop Extended Walker and Constructive Architectures I--V

Constructs closed-loop physical reservoirs extending the stroboscopic wave--particle walker with
an internal physical readout subsystem $X_Y$: generic closed-loop walker dynamics $\tilde{x}_{n+1}
= F_{C(y_n)}(\tilde{x}_n)$, Architecture I (quartic tilted bistable readout potential, barrier
$\Delta U = \beta^2 / (4\alpha)$, and spinodal switching), Architecture II (hysteretic thresholded
$L^2(\Omega)$ wave detector and three-stage failure union bound), Architecture III
(boundary-controlled Faraday bath regimes switching memory depth and forcing phase), Architecture IV
(coupled two-walker readout/actuator controller), and Architecture V (autonomous finite-state wave
machine).

## Main declarations

- `Papers.arxiv_2607_23902.DropletProbe`,
  `Papers.arxiv_2607_23902.closedWalkerControlledOp`,
  `Papers.arxiv_2607_23902.closedWalkerStep`,
  `Papers.arxiv_2607_23902.closedWalkerStep_const_toWalkerPoint`.
- `Papers.arxiv_2607_23902.slopeScalar`, `Papers.arxiv_2607_23902.detectorScalar`,
  `Papers.arxiv_2607_23902.bistablePotential`,
  `Papers.arxiv_2607_23902.deriv_bistablePotential`,
  `Papers.arxiv_2607_23902.bistablePotential_minima_and_barrier`,
  `Papers.arxiv_2607_23902.bistablePotential_spinodal_switch`,
  `Papers.arxiv_2607_23902.bistableSelector`.
- `Papers.arxiv_2607_23902.hystereticUpdate`, `Papers.arxiv_2607_23902.thresholdSelector`,
  `Papers.arxiv_2607_23902.detectorClosedStep`,
  `Papers.arxiv_2607_23902.detectorClosedStep_triggers_phaseShift`,
  `Papers.arxiv_2607_23902.threeStage_reliability_union_bound`.
- `Papers.arxiv_2607_23902.FaradayBathRegime`,
  `Papers.arxiv_2607_23902.boundaryControlledWaveUpdate`,
  `Papers.arxiv_2607_23902.boundaryControlledWalkerStep`,
  `Papers.arxiv_2607_23902.boundaryControlledClosedStep`,
  `Papers.arxiv_2607_23902.memoryDecay_strictMonoOn_Ioi`,
  `Papers.arxiv_2607_23902.boundaryControlledClosedStep_switches_regime_and_memory`.
- `Papers.arxiv_2607_23902.coupledWriteWave`,
  `Papers.arxiv_2607_23902.coupledControlledOp`,
  `Papers.arxiv_2607_23902.coupledControllerStep`,
  `Papers.arxiv_2607_23902.coupledControllerStep_bessel_spatial_basins`,
  `Papers.arxiv_2607_23902.finiteStateWaveMachine_implementsClosedControlledOn`.

## Source correspondence

Formalizes `arXiv:2607.23902v1`, `waveComp.tex` §X.A--E (`\label{sec:construct}`, Eqs. (45)--(53))
and `s8_extension.tex` (`\label{sec:S8}`, Extended state space,
Generic closed-loop architecture, Physical requirements, and Architectures I--V).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2607_23902

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Gradient Real
universe u v w

/-! ### Generic Closed-Loop Extended Walker and Architecture I (Multistable Readout) -/

/-- Localized droplet probe tuple $z = (\mathbf{r}, \mathbf{v}, \sigma)$. -/
abbrev DropletProbe : Type := EuclideanPlane × EuclideanPlane × ℤˣ

/-- Probe tuple $z = (\mathbf{r}, \mathbf{v}, \sigma)$ extracted from `WalkerPoint`. -/
def WalkerPoint.probe {𝓗 : Type u} (x : WalkerPoint 𝓗) : DropletProbe := (x.pos, x.vel, x.phase)

lemma WalkerPoint.probe_def {𝓗 : Type u} (x : WalkerPoint 𝓗) :
    x.probe = (x.pos, x.vel, x.phase) := rfl

@[simp, grind =] lemma WalkerPoint.probe_mk {𝓗 : Type u} (r v : EuclideanPlane) (σ : ℤˣ) (H : 𝓗) :
    (WalkerPoint.mk r v σ H).probe = (r, v, σ) := rfl

/-- Probe tuple $z = (\mathbf{r}, \mathbf{v}, \sigma)$ extracted from `ClosedWalkerPoint`. -/
def ClosedWalkerPoint.probe {𝓗 : Type u} {X_Y : Type v}
    (x : ClosedWalkerPoint 𝓗 X_Y) : DropletProbe := (x.pos, x.vel, x.phase)

lemma ClosedWalkerPoint.probe_def {𝓗 : Type u} {X_Y : Type v}
    (x : ClosedWalkerPoint 𝓗 X_Y) : x.probe = (x.pos, x.vel, x.phase) := rfl

@[simp, grind =] lemma ClosedWalkerPoint.probe_mk {𝓗 : Type u} {X_Y : Type v}
    (r v : EuclideanPlane) (σ : ℤˣ) (H : 𝓗) (y : X_Y) :
    (ClosedWalkerPoint.mk r v σ H y).probe = (r, v, σ) := rfl

section ClosedWalkerLoop
variable {𝓗 : Type u} {X_Y : Type v} {𝓞 : Type w}
  (F_base : 𝓞 → WalkerPoint 𝓗 → WalkerPoint 𝓗) (R : X_Y → 𝓗 → DropletProbe → X_Y)

/-- Controlled extended-state operation updating $(H, z)$ via `F_base o` and $y$ via $R$. -/
def closedWalkerControlledOp (o : 𝓞) (x : ClosedWalkerPoint 𝓗 X_Y) : ClosedWalkerPoint 𝓗 X_Y :=
  let x' := F_base o x.toWalkerPoint
  { pos := x'.pos, vel := x'.vel, phase := x'.phase, field := x'.field,
    readout := R x.readout x.field x.probe }

lemma closedWalkerControlledOp_def (o : 𝓞) (x : ClosedWalkerPoint 𝓗 X_Y) :
    closedWalkerControlledOp F_base R o x =
      { pos := (F_base o x.toWalkerPoint).pos, vel := (F_base o x.toWalkerPoint).vel,
        phase := (F_base o x.toWalkerPoint).phase, field := (F_base o x.toWalkerPoint).field,
        readout := R x.readout x.field x.probe } := rfl

@[simp, grind =] lemma closedWalkerControlledOp_toWalkerPoint (o : 𝓞)
    (x : ClosedWalkerPoint 𝓗 X_Y) :
    (closedWalkerControlledOp F_base R o x).toWalkerPoint = F_base o x.toWalkerPoint := rfl

@[simp, grind =] lemma closedWalkerControlledOp_readout (o : 𝓞) (x : ClosedWalkerPoint 𝓗 X_Y) :
    (closedWalkerControlledOp F_base R o x).readout = R x.readout x.field x.probe := rfl

/-- Closed-loop extended walker evolution $\tilde{x}_{n+1} = F_{C(y_n)}(\tilde{x}_n)$. -/
def closedWalkerStep (C : X_Y → 𝓞) : ClosedWalkerPoint 𝓗 X_Y → ClosedWalkerPoint 𝓗 X_Y :=
  closedLoopMap (closedWalkerControlledOp F_base R) ClosedWalkerPoint.readoutProj C

lemma closedWalkerStep_def (C : X_Y → 𝓞) (x : ClosedWalkerPoint 𝓗 X_Y) :
    closedWalkerStep F_base R C x =
      closedLoopMap (closedWalkerControlledOp F_base R) ClosedWalkerPoint.readoutProj C x := rfl

/-- Closed-loop extended walker evolution evaluates `closedWalkerControlledOp` at $C(y_n)$. -/
theorem closedWalkerStep_eq (C : X_Y → 𝓞) (x : ClosedWalkerPoint 𝓗 X_Y) :
    closedWalkerStep F_base R C x = closedWalkerControlledOp F_base R (C x.readout) x := by
  rw [closedWalkerStep_def, closedLoopMap_def, ClosedWalkerPoint.readoutProj_def]

/-- Constant operation selection ($C \equiv o_0$) recovers unmodified $F_{o_0}$ on `.toWalkerPoint`
across all iterates. -/
theorem closedWalkerStep_const_toWalkerPoint (o₀ : 𝓞) :
    PreservesTransitionsOn (closedWalkerStep F_base R (fun _ ↦ o₀)) (F_base o₀)
      ClosedWalkerPoint.toWalkerPoint Set.univ ∧
      ∀ (n : ℕ) (x : ClosedWalkerPoint 𝓗 X_Y),
        ((closedWalkerStep F_base R (fun _ ↦ o₀))^[n] x).toWalkerPoint =
          (F_base o₀)^[n] x.toWalkerPoint := by
  refine ⟨(preservesTransitionsOn_iff _ _ _ _).mpr fun x _ ↦ by
    rw [closedWalkerStep_eq, closedWalkerControlledOp_toWalkerPoint], fun n x ↦ ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', closedWalkerStep_eq,
      closedWalkerControlledOp_toWalkerPoint, ih]

end ClosedWalkerLoop

/-- Directional wave-slope scalar $q = \langle \nabla H(\mathbf{r}), \hat{\mathbf{e}} \rangle$. -/
def slopeScalar (e_hat : EuclideanPlane) (H : EuclideanPlane → ℝ) (r : EuclideanPlane) : ℝ :=
  @inner ℝ EuclideanPlane _ (readSlope H r) e_hat

lemma slopeScalar_def (e_hat : EuclideanPlane) (H : EuclideanPlane → ℝ) (r : EuclideanPlane) :
    slopeScalar e_hat H r = @inner ℝ EuclideanPlane _ (readSlope H r) e_hat := rfl

@[simp, grind =] lemma slopeScalar_zero (e_hat : EuclideanPlane) (r : EuclideanPlane) :
    slopeScalar e_hat (fun _ ↦ 0) r = 0 := by simp [slopeScalar]

@[simp, grind =] lemma slopeScalar_besselSource_self
    (e_hat : EuclideanPlane) (h₀ k_F : ℝ) (r : EuclideanPlane) :
    slopeScalar e_hat (besselSource h₀ k_F r) r = 0 := by simp [slopeScalar]

/-- Spatially integrated wave-detector scalar $q = \int_\Omega \chi(\rho) H(\rho)\,d\rho$. -/
def detectorScalar (Ω : Set EuclideanPlane) (χ H : EuclideanPlane → ℝ) : ℝ :=
  ∫ ρ in Ω, χ ρ * H ρ

lemma detectorScalar_def (Ω : Set EuclideanPlane) (χ H : EuclideanPlane → ℝ) :
    detectorScalar Ω χ H = ∫ ρ in Ω, χ ρ * H ρ := rfl

@[simp, grind =] lemma detectorScalar_zero (Ω : Set EuclideanPlane) (χ : EuclideanPlane → ℝ) :
    detectorScalar Ω χ (fun _ ↦ 0) = 0 := by simp [detectorScalar]

/-- Quartic tilted double-well readout potential $U_Y(y; q) = \frac{\alpha}{4} y^4 -
\frac{\beta}{2} y^2 - \gamma q y$. -/
def bistablePotential (α β γ q y : ℝ) : ℝ := (α / 4) * y ^ 4 - (β / 2) * y ^ 2 - γ * q * y

lemma bistablePotential_def (α β γ q y : ℝ) :
    bistablePotential α β γ q y = (α / 4) * y ^ 4 - (β / 2) * y ^ 2 - γ * q * y := rfl

/-- Derivative $\partial_y U_Y(y; q) = \alpha y^3 - \beta y - \gamma q$ of `bistablePotential`. -/
theorem hasDerivAt_bistablePotential (α β γ q y : ℝ) :
    HasDerivAt (bistablePotential α β γ q) (α * y ^ 3 - β * y - γ * q) y := by
  change HasDerivAt (fun z ↦ (α / 4) * z ^ 4 - (β / 2) * z ^ 2 - γ * q * z) _ y
  convert (((hasDerivAt_pow 4 y).const_mul (α / 4)).sub
    ((hasDerivAt_pow 2 y).const_mul (β / 2))).sub
    ((hasDerivAt_pow 1 y).const_mul (γ * q)) using 1
  · ext z; simp only [Pi.sub_apply, pow_one]
  · norm_num; ring

/-- Closed-form derivative `deriv (bistablePotential α β γ q) y = α * y ^ 3 - β * y - γ * q`. -/
@[simp, grind =] theorem deriv_bistablePotential (α β γ q y : ℝ) :
    deriv (bistablePotential α β γ q) y = α * y ^ 3 - β * y - γ * q :=
  (hasDerivAt_bistablePotential α β γ q y).deriv

/-- For $\alpha, \beta > 0$ at $q = 0$, $y_\pm = \pm \sqrt{\beta / \alpha}$ are global minima of
`bistablePotential` with barrier $\Delta U = \beta^2 / (4\alpha) > 0$ at $y = 0$. -/
theorem bistablePotential_minima_and_barrier {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) :
    bistablePotential α β γ 0 (Real.sqrt (β / α)) = -β ^ 2 / (4 * α) ∧
      bistablePotential α β γ 0 (-Real.sqrt (β / α)) = -β ^ 2 / (4 * α) ∧
      (∀ y : ℝ, bistablePotential α β γ 0 (Real.sqrt (β / α)) ≤ bistablePotential α β γ 0 y) ∧
      bistablePotential α β γ 0 0 - bistablePotential α β γ 0 (Real.sqrt (β / α)) =
        β ^ 2 / (4 * α) ∧ 0 < β ^ 2 / (4 * α) := by
  have hsq : Real.sqrt (β / α) ^ 2 = β / α := Real.sq_sqrt (div_nonneg hβ.le hα.le)
  have hval_pos : bistablePotential α β γ 0 (Real.sqrt (β / α)) = -β ^ 2 / (4 * α) := by
    rw [bistablePotential, show Real.sqrt (β / α) ^ 4 = (Real.sqrt (β / α) ^ 2) ^ 2 by ring, hsq]
    field_simp [hα.ne']; ring
  have hval_neg : bistablePotential α β γ 0 (-Real.sqrt (β / α)) = -β ^ 2 / (4 * α) := by
    rw [← hval_pos, bistablePotential, bistablePotential]; ring
  refine ⟨hval_pos, hval_neg, fun y ↦ ?_, by rw [bistablePotential, hval_pos]; ring,
    div_pos (pow_pos hβ 2) (by linarith)⟩
  rw [hval_pos, bistablePotential]
  have hsos : (α / 4) * y ^ 4 - (β / 2) * y ^ 2 - γ * 0 * y - (-β ^ 2 / (4 * α)) =
      (α / 4) * (y ^ 2 - β / α) ^ 2 := by field_simp [hα.ne']; ring
  linarith [mul_nonneg (show 0 ≤ α / 4 by linarith) (sq_nonneg (y ^ 2 - β / α))]

/-- Above the spinodal tilt $\gamma q > \frac{2}{3\sqrt{3}} \beta \sqrt{\beta / \alpha}$ ($\alpha,
\beta > 0$), $-\partial_y U_Y(y; q) > 0$ holds across all $y \le 0$. -/
theorem bistablePotential_spinodal_switch {α β γ q : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hq : 2 / (3 * Real.sqrt 3) * β * Real.sqrt (β / α) < γ * q) {y : ℝ} (hy : y ≤ 0) :
    0 < -deriv (bistablePotential α β γ q) y := by
  rw [deriv_bistablePotential]; set c := Real.sqrt (β / (3 * α))
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = β / (3 * α) := Real.sq_sqrt (div_nonneg hβ.le (by linarith))
  have hβ_eq : β = 3 * α * c ^ 2 := by rw [hc_sq]; field_simp [hα.ne']
  have hba : Real.sqrt (β / α) = Real.sqrt 3 * c := by
    rw [show β / α = 3 * c ^ 2 by rw [hβ_eq]; field_simp [hα.ne'],
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hc_nn]
  have hcrit : 2 / (3 * Real.sqrt 3) * β * Real.sqrt (β / α) = 2 * α * c ^ 3 := by
    have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [hba, hβ_eq]; field_simp [hs3]
  have hsos : 2 * α * c ^ 3 - (α * y ^ 3 - β * y) = α * (-y - c) ^ 2 * (-y + 2 * c) := by
    rw [hβ_eq]; ring
  linarith [mul_nonneg (mul_nonneg hα.le (sq_nonneg (-y - c))) (show 0 ≤ -y + 2 * c by linarith)]

/-- Binary readout operation selector mapping $y > 0$ to `o_π` and $y \le 0$ to `o_normal`. -/
def bistableSelector (y : ℝ) : WalkerOperation := if 0 < y then .phaseShift else .normal

lemma bistableSelector_def (y : ℝ) :
    bistableSelector y = if 0 < y then .phaseShift else .normal := rfl

@[simp, grind =] lemma bistableSelector_of_pos {y : ℝ} (hy : 0 < y) :
    bistableSelector y = .phaseShift := ite_eq_left hy

@[simp, grind =] lemma bistableSelector_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    bistableSelector y = .normal := ite_eq_right (not_lt.mpr hy)

/-- `bistableSelector` achieves nontrivial internal operation selection. -/
theorem hasNontrivialOperationSelection_bistableSelector :
    HasNontrivialOperationSelection bistableSelector := by
  refine (hasNontrivialOperationSelection_iff _).mpr ⟨1, -1, ?_⟩
  simp only [bistableSelector_of_pos zero_lt_one,
    bistableSelector_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  decide

/-! ### Architecture II: Hysteretic Wave Detector and Reliability Union Bound -/

/-- Hysteretic two-state detector update switching to $1$ above $\theta_+$, resetting to $0$ below
$\theta_-$, and holding $y \in \{0, 1\}$ across $[\theta_-, \theta_+]$. -/
def hystereticUpdate (θ_minus θ_plus : ℝ) (y : Fin 2) (q : ℝ) : Fin 2 :=
  if θ_plus < q then 1 else if q < θ_minus then 0 else y

lemma hystereticUpdate_def (θ_minus θ_plus : ℝ) (y : Fin 2) (q : ℝ) :
    hystereticUpdate θ_minus θ_plus y q =
      if θ_plus < q then 1 else if q < θ_minus then 0 else y := rfl

@[simp, grind =] lemma hystereticUpdate_of_gt {θ_minus θ_plus q : ℝ} (y : Fin 2) (hq : θ_plus < q) :
    hystereticUpdate θ_minus θ_plus y q = 1 := ite_eq_left hq

/-- Below $q < \theta_- \le \theta_+$, `hystereticUpdate` resets to $0$. -/
theorem hystereticUpdate_of_lt {θ_minus θ_plus q : ℝ} (hθ : θ_minus ≤ θ_plus) (y : Fin 2)
    (hq : q < θ_minus) : hystereticUpdate θ_minus θ_plus y q = 0 := by
  rw [hystereticUpdate, ite_eq_right (by linarith), ite_eq_left hq]

/-- Inside the deadband $\theta_- \le q \le \theta_+$, `hystereticUpdate` preserves $y$. -/
theorem hystereticUpdate_deadband {θ_minus θ_plus q : ℝ} (y : Fin 2)
    (hq_lo : θ_minus ≤ q) (hq_hi : q ≤ θ_plus) : hystereticUpdate θ_minus θ_plus y q = y := by
  rw [hystereticUpdate, ite_eq_right (not_lt.mpr hq_hi), ite_eq_right (not_lt.mpr hq_lo)]

/-- Binary detector selector mapping state $0$ to `o_normal` and state $1$ to `o_π`. -/
def thresholdSelector : Fin 2 → WalkerOperation
  | 0 => .normal
  | 1 => .phaseShift

lemma thresholdSelector_def (y : Fin 2) :
    thresholdSelector y = match y with | 0 => .normal | 1 => .phaseShift := by
  fin_cases y <;> rfl

@[simp, grind =] lemma thresholdSelector_zero : thresholdSelector 0 = .normal := rfl

@[simp, grind =] lemma thresholdSelector_one : thresholdSelector 1 = .phaseShift := rfl

/-- `thresholdSelector` realizes nontrivial internal operation selection. -/
theorem hasNontrivialOperationSelection_thresholdSelector :
    HasNontrivialOperationSelection thresholdSelector :=
  (hasNontrivialOperationSelection_iff _).mpr ⟨0, 1, by decide⟩

/-- Closed-loop thresholded wave-detector step coupling `besselWalkerStep` and `phaseShift` to
the spatially weighted detector signal $q_n = \int_\Omega \chi(\rho) H_n(\rho)\,d\rho$. -/
def detectorClosedStep (Ω : Set EuclideanPlane) (χ : EuclideanPlane → ℝ)
    (a κ χ_V T_F lam h₀ k_F θ_minus θ_plus : ℝ) (V : EuclideanPlane → ℝ) :
    ClosedWalkerPoint (EuclideanPlane → ℝ) (Fin 2) →
      ClosedWalkerPoint (EuclideanPlane → ℝ) (Fin 2) :=
  closedWalkerStep (walkerControlledStep (besselWalkerStep a κ χ_V T_F lam h₀ k_F V))
    (fun y H _ ↦ hystereticUpdate θ_minus θ_plus y (detectorScalar Ω χ H))
    thresholdSelector

lemma detectorClosedStep_def (Ω : Set EuclideanPlane) (χ : EuclideanPlane → ℝ)
    (a κ χ_V T_F lam h₀ k_F θ_minus θ_plus : ℝ) (V : EuclideanPlane → ℝ) :
    detectorClosedStep Ω χ a κ χ_V T_F lam h₀ k_F θ_minus θ_plus V =
      closedWalkerStep (walkerControlledStep (besselWalkerStep a κ χ_V T_F lam h₀ k_F V))
        (fun y H _ ↦ hystereticUpdate θ_minus θ_plus y (detectorScalar Ω χ H))
        thresholdSelector := rfl

/-- Closed-loop thresholded Bessel wave-detector switching: with matched spatial detector weight
$\chi = \sigma_0 \psi_{\mathbf{0}}$ on an open set $\Omega$ and thresholds
$0 < \theta_- \le \theta_+ < \int_\Omega \psi_{\mathbf{0}}(\rho)^2\,d\rho$, starting from rest
$\tilde{x}_0 = (\mathbf{0}, \mathbf{0}, \sigma_0, 0, 0)$ writes $H_1 = \sigma_0 \psi_{\mathbf{0}}$
with detector signal $q_1 = \int_\Omega \psi_{\mathbf{0}}^2 > \theta_+$, switches readout to
$y_2 = 1$ (`thresholdSelector 1 = .phaseShift`), and flips bounce phase to $-\sigma_0$ at step 3. -/
theorem detectorClosedStep_triggers_phaseShift {Ω : Set EuclideanPlane}
    (a κ χ_V T_F lam : ℝ) {h₀ k_F θ_minus θ_plus : ℝ} {V : EuclideanPlane → ℝ}
    (hΩ_open : IsOpen Ω) (hθ_pos : 0 < θ_minus) (hθ_le : θ_minus ≤ θ_plus)
    (hθ_lt : θ_plus < ∫ ρ in Ω, besselSource h₀ k_F 0 ρ ^ 2) (hV0 : ∇ V 0 = 0) (σ₀ : ℤˣ) :
    let χ : EuclideanPlane → ℝ := fun ρ ↦ bounceSign σ₀ * besselSource h₀ k_F 0 ρ
    let step := detectorClosedStep Ω χ a κ χ_V T_F lam h₀ k_F θ_minus θ_plus V
    let x₀ : ClosedWalkerPoint (EuclideanPlane → ℝ) (Fin 2) := ⟨0, 0, σ₀, 0, 0⟩
    let x₁ := step x₀; let x₂ := step x₁; let x₃ := step x₂
    x₁.field = bounceSign σ₀ • besselSource h₀ k_F 0 ∧
      detectorScalar Ω χ x₁.field = ∫ ρ in Ω, besselSource h₀ k_F 0 ρ ^ 2 ∧
      x₁.readout = 0 ∧ x₂.readout = 1 ∧
      thresholdSelector x₂.readout = .phaseShift ∧ x₃.phase = -σ₀ := by
  intro χ step x₀ x₁ x₂ x₃
  have hDet1 : detectorScalar Ω χ (bounceSign σ₀ • besselSource h₀ k_F 0) =
      ∫ ρ in Ω, besselSource h₀ k_F 0 ρ ^ 2 := by
    rw [detectorScalar_def]; refine setIntegral_congr_fun hΩ_open.measurableSet fun ρ _ ↦ ?_
    dsimp only [χ]; rw [Pi.smul_apply, smul_eq_mul]
    calc (bounceSign σ₀ * besselSource h₀ k_F 0 ρ) * (bounceSign σ₀ * besselSource h₀ k_F 0 ρ)
        = (bounceSign σ₀ * bounceSign σ₀) * besselSource h₀ k_F 0 ρ ^ 2 := by ring
      _ = besselSource h₀ k_F 0 ρ ^ 2 := by rw [bounceSign_mul_self, one_mul]
  have hStep0 : besselWalkerStep a κ χ_V T_F lam h₀ k_F V ⟨0, 0, σ₀, 0⟩ =
      ⟨0, 0, σ₀, bounceSign σ₀ • besselSource h₀ k_F 0⟩ := by
    have hv : nextVelocity a κ χ_V V 0 0 σ₀ 0 0 = 0 := by
      have h0_slope : readSlope (0 : EuclideanPlane → ℝ) 0 = 0 := readSlope_zero 0
      rw [nextVelocity_zero_noise, h0_slope, hV0, smul_zero, smul_zero, smul_zero, sub_zero,
        sub_zero]
    rw [besselWalkerStep_def, walkerStep_def]; ext ρ <;> simp [hv, writeWave_def]
  have hDet0 : detectorScalar Ω χ (0 : EuclideanPlane → ℝ) = 0 := detectorScalar_zero Ω χ
  have hy₁ : hystereticUpdate θ_minus θ_plus 0 (0 : ℝ) = 0 :=
    hystereticUpdate_of_lt hθ_le 0 hθ_pos
  have hx₁ : x₁ = ⟨0, 0, σ₀, bounceSign σ₀ • besselSource h₀ k_F 0, 0⟩ := by
    change detectorClosedStep Ω χ a κ χ_V T_F lam h₀ k_F θ_minus θ_plus V x₀ = _
    rw [detectorClosedStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def]
    simp only [x₀, thresholdSelector_zero, walkerControlledStep_normal,
      ClosedWalkerPoint.toWalkerPoint_def, hStep0, hDet0, hy₁]
  have hx₂_ph : x₂.phase = σ₀ := by
    change (detectorClosedStep Ω χ a κ χ_V T_F lam h₀ k_F θ_minus θ_plus V x₁).phase = σ₀
    rw [hx₁, detectorClosedStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def]
    simp [ClosedWalkerPoint.toWalkerPoint_def]
  have hx₂ : x₂.readout = 1 := by
    change (detectorClosedStep Ω χ a κ χ_V T_F lam h₀ k_F θ_minus θ_plus V x₁).readout = 1
    rw [hx₁, detectorClosedStep_def, closedWalkerStep_eq, closedWalkerControlledOp_readout,
      hDet1, hystereticUpdate_of_gt 0 hθ_lt]
  have hx₃ : x₃.phase = -σ₀ := by
    change (detectorClosedStep Ω χ a κ χ_V T_F lam h₀ k_F θ_minus θ_plus V x₂).phase = -σ₀
    rw [detectorClosedStep_def, closedWalkerStep_eq, hx₂, thresholdSelector_one,
      closedWalkerControlledOp_def, walkerControlledStep_phaseShift, besselWalkerStep_phase,
      phaseShift_phase, ClosedWalkerPoint.toWalkerPoint_def, hx₂_ph]
  exact ⟨by rw [hx₁], by rw [hx₁, hDet1], by rw [hx₁], hx₂, by rw [hx₂]; rfl, hx₃⟩

/-- Three-stage reliability union bound: failure bounds $\mathbb{P}(E_Y^c) \le \delta_Y$,
$\mathbb{P}(E_C^c) \le \delta_C$, and $\mathbb{P}(E_F^c) \le \delta_F$ imply joint success
probability at least $1 - (\delta_Y + \delta_C + \delta_F)$. -/
theorem threeStage_reliability_union_bound {Ω_prob : Type u} [MeasurableSpace Ω_prob]
    (P : Measure Ω_prob) [IsProbabilityMeasure P] {E_Y E_C E_F : Set Ω_prob}
    {δ_Y δ_C δ_F : ℝ} (hY : MeasurableSet E_Y) (hC : MeasurableSet E_C)
    (hF : MeasurableSet E_F) (hbY : P.real E_Yᶜ ≤ δ_Y) (hbC : P.real E_Cᶜ ≤ δ_C)
    (hbF : P.real E_Fᶜ ≤ δ_F) : 1 - (δ_Y + δ_C + δ_F) ≤ P.real (E_Y ∩ E_C ∩ E_F) := by
  have hCompl : P.real (E_Y ∩ E_C ∩ E_F)ᶜ = 1 - P.real (E_Y ∩ E_C ∩ E_F) := by
    rw [measureReal_compl ((hY.inter hC).inter hF), probReal_univ]
  have hEq : (E_Y ∩ E_C ∩ E_F)ᶜ = E_Yᶜ ∪ E_Cᶜ ∪ E_Fᶜ := by simp only [Set.compl_inter]
  linarith [hEq ▸ hCompl, measureReal_union_le (μ := P) (E_Yᶜ ∪ E_Cᶜ) E_Fᶜ,
    measureReal_union_le (μ := P) E_Yᶜ E_Cᶜ]

/-! ### Architecture III: Boundary-Controlled Faraday Reservoir -/

/-- Readout-controlled Faraday bath operating regime $(M_e, \phi, h_0, k_F, a, \kappa, \chi, V,
\Omega)$ selected by the internal readout state $y_n$. -/
@[ext] structure FaradayBathRegime where
  /-- Dimensionless Faraday memory parameter $M_e(y_n)$. -/
  memParam : ℝ
  /-- Forcing-phase action $\phi^{(n)} \in \{o_{\mathrm{normal}}, o_\pi\}$. -/
  phaseOp : WalkerOperation
  /-- Single-impact wave source amplitude $h_0(y_n)$. -/
  amp : ℝ
  /-- Faraday wavenumber $k_F(y_n)$. -/
  wavenumber : ℝ
  /-- Stroboscopic horizontal velocity damping $a(y_n)$. -/
  damping : ℝ
  /-- Wave-slope guidance coupling $\kappa(y_n)$. -/
  waveCoupling : ℝ
  /-- External confinement coupling $\chi(y_n)$. -/
  potentialCoupling : ℝ
  /-- Confinement potential landscape $V_{y_n} : \mathbb{R}^2 \to \mathbb{R}$. -/
  potential : EuclideanPlane → ℝ
  /-- Effective accessible bath region $\Omega^{(n)} \subseteq \mathbb{R}^2$. -/
  bathDomain : Set EuclideanPlane

/-- Effective bounce phase $\sigma_{\mathrm{eff}}$ after applying the regime forcing-phase action
$\phi^{(n)}$. -/
def FaradayBathRegime.effectivePhase (p : FaradayBathRegime) (σ : ℤˣ) : ℤˣ :=
  phaseSignAbstractOp p.phaseOp σ

lemma FaradayBathRegime.effectivePhase_def (p : FaradayBathRegime) (σ : ℤˣ) :
    p.effectivePhase σ = phaseSignAbstractOp p.phaseOp σ := rfl

@[simp, grind =] lemma FaradayBathRegime.effectivePhase_of_normal
    {p : FaradayBathRegime} (hp : p.phaseOp = .normal) (σ : ℤˣ) :
    p.effectivePhase σ = σ := by simp [FaradayBathRegime.effectivePhase, hp]

@[simp, grind =] lemma FaradayBathRegime.effectivePhase_of_phaseShift
    {p : FaradayBathRegime} (hp : p.phaseOp = .phaseShift) (σ : ℤˣ) :
    p.effectivePhase σ = -σ := by simp [FaradayBathRegime.effectivePhase, hp]

/-- Confinement predicate $\mathbf{r} \in \Omega^{(n)}$ testing whether a walker state lies inside
the regime's accessible bath region. -/
def FaradayBathRegime.inBathDomain {𝓗 : Type u} (p : FaradayBathRegime)
    (x : WalkerPoint 𝓗) : Prop :=
  x ∈ walkerDomain (𝓗 := 𝓗) p.bathDomain

lemma FaradayBathRegime.inBathDomain_def {𝓗 : Type u} (p : FaradayBathRegime)
    (x : WalkerPoint 𝓗) : p.inBathDomain x ↔ x.pos ∈ p.bathDomain := Iff.rfl

/-- State-dependent Bessel wave update $\lambda(y_n) H_n + \sigma_{\mathrm{eff}} h_0(y_n)
J_0(k_F(y_n) \lVert \cdot - \mathbf{r}_n \rVert)$ controlled by `FaradayBathRegime`. -/
def boundaryControlledWaveUpdate (p : FaradayBathRegime) (r : EuclideanPlane) (σ : ℤˣ)
    (H : EuclideanPlane → ℝ) : EuclideanPlane → ℝ :=
  memoryDecay p.memParam • H +
    bounceSign (p.effectivePhase σ) • besselSource p.amp p.wavenumber r

lemma boundaryControlledWaveUpdate_def (p : FaradayBathRegime) (r : EuclideanPlane) (σ : ℤˣ)
    (H : EuclideanPlane → ℝ) :
    boundaryControlledWaveUpdate p r σ H =
      memoryDecay p.memParam • H +
        bounceSign (p.effectivePhase σ) • besselSource p.amp p.wavenumber r := rfl

/-- Boundary-controlled stroboscopic walker update executing the regime's forcing-phase action
$\phi^{(n)}$ followed by Bessel walker evolution under $(M_e, h_0, k_F, a, \kappa, \chi, V)$. -/
def boundaryControlledWalkerStep (T_F : ℝ) (p : FaradayBathRegime) :
    WalkerPoint (EuclideanPlane → ℝ) → WalkerPoint (EuclideanPlane → ℝ) :=
  walkerControlledStep
    (besselWalkerStep p.damping p.waveCoupling p.potentialCoupling T_F
      (memoryDecay p.memParam) p.amp p.wavenumber p.potential)
    p.phaseOp

lemma boundaryControlledWalkerStep_def (T_F : ℝ) (p : FaradayBathRegime)
    (x : WalkerPoint (EuclideanPlane → ℝ)) :
    boundaryControlledWalkerStep T_F p x =
      walkerControlledStep
        (besselWalkerStep p.damping p.waveCoupling p.potentialCoupling T_F
          (memoryDecay p.memParam) p.amp p.wavenumber p.potential)
        p.phaseOp x := rfl

@[simp, grind =] lemma boundaryControlledWalkerStep_field (T_F : ℝ) (p : FaradayBathRegime)
    (x : WalkerPoint (EuclideanPlane → ℝ)) :
    (boundaryControlledWalkerStep T_F p x).field =
      boundaryControlledWaveUpdate p x.pos x.phase x.field := by
  rw [boundaryControlledWalkerStep_def, boundaryControlledWaveUpdate_def,
    FaradayBathRegime.effectivePhase_def]
  cases hp : p.phaseOp <;> simp [besselWalkerStep_def, walkerStep_field, writeWave_def]

/-- Closed-loop boundary-controlled Faraday reservoir step $\tilde{x}_{n+1} =
F_{C_{\mathrm{bath}}(y_n)}(\tilde{x}_n)$ coupling `boundaryControlledWalkerStep` to a readout
selector $C_{\mathrm{bath}} : X_Y \to \mathrm{FaradayBathRegime}$. -/
def boundaryControlledClosedStep {X_Y : Type v} (T_F : ℝ)
    (R : X_Y → (EuclideanPlane → ℝ) → DropletProbe → X_Y) (C_bath : X_Y → FaradayBathRegime) :
    ClosedWalkerPoint (EuclideanPlane → ℝ) X_Y → ClosedWalkerPoint (EuclideanPlane → ℝ) X_Y :=
  closedWalkerStep (boundaryControlledWalkerStep T_F) R C_bath

lemma boundaryControlledClosedStep_def {X_Y : Type v} (T_F : ℝ)
    (R : X_Y → (EuclideanPlane → ℝ) → DropletProbe → X_Y) (C_bath : X_Y → FaradayBathRegime) :
    boundaryControlledClosedStep T_F R C_bath =
      closedWalkerStep (boundaryControlledWalkerStep T_F) R C_bath := rfl

/-- Closed-loop boundary-controlled Faraday reservoir wave and velocity update laws: under
`C_bath y_n`, the field and velocity evolve with $\lambda(y_n), h_0(y_n), k_F(y_n), a(y_n),
\kappa(y_n), \chi(y_n), V_{y_n}$ and effective bounce phase $\sigma_{\mathrm{eff}}(y_n)$. -/
theorem boundaryControlledClosedStep_field_and_vel {X_Y : Type v} (T_F : ℝ)
    (R : X_Y → (EuclideanPlane → ℝ) → DropletProbe → X_Y) (C_bath : X_Y → FaradayBathRegime)
    (x : ClosedWalkerPoint (EuclideanPlane → ℝ) X_Y) :
    let p := C_bath x.readout
    (boundaryControlledClosedStep T_F R C_bath x).field =
        memoryDecay p.memParam • x.field +
          bounceSign (p.effectivePhase x.phase) • besselSource p.amp p.wavenumber x.pos ∧
      (boundaryControlledClosedStep T_F R C_bath x).vel =
        nextVelocity p.damping p.waveCoupling p.potentialCoupling p.potential
          x.vel x.pos (p.effectivePhase x.phase) x.field 0 := by
  intro p
  rw [boundaryControlledClosedStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def]
  dsimp only
  refine ⟨?_, ?_⟩
  · change (boundaryControlledWalkerStep T_F p x.toWalkerPoint).field = _
    rw [boundaryControlledWalkerStep_field, boundaryControlledWaveUpdate_def]; rfl
  · change (boundaryControlledWalkerStep T_F p x.toWalkerPoint).vel = _
    rw [boundaryControlledWalkerStep_def, FaradayBathRegime.effectivePhase_def]
    cases hp : p.phaseOp <;>
      simp [besselWalkerStep_def, walkerStep_def, ClosedWalkerPoint.toWalkerPoint_def]

/-- Increasing $M_e > 0$ strictly increases $\lambda(M_e) = \exp(-1 / M_e)$. -/
theorem memoryDecay_strictMonoOn_Ioi : StrictMonoOn memoryDecay (Set.Ioi 0) := by
  intro m₁ hm₁ m₂ _ hlt; rw [memoryDecay_def, memoryDecay_def, Real.exp_lt_exp, neg_div, neg_div]
  exact neg_lt_neg (one_div_lt_one_div_of_lt hm₁ hlt)

/-- Concrete two-regime boundary-controlled Faraday reservoir instantiation: two readout-selected
regimes with memory parameters $0 < M_1 < M_2$, opposite forcing-phase controls (`normal` vs
`phaseShift`), and nested bath balls $B(0, R_1) \subset B(0, R_2)$ realize nontrivial operation
selection (`HasNontrivialOperationSelection`), strictly switch memory decay $\lambda(M_1) <
\lambda(M_2)$, flip bounce phase under regime 2, and preserve bath-domain confinement at
$\mathbf{0}$. -/
theorem boundaryControlledClosedStep_switches_regime_and_memory {M₁ M₂ R₁ R₂ h₀ k_F T_F : ℝ}
    (hM₁ : 0 < M₁) (hM_lt : M₁ < M₂) (hR₁ : 0 < R₁) (hR_lt : R₁ < R₂) (σ₀ : ℤˣ) :
    let reg₁ : FaradayBathRegime :=
      { memParam := M₁, phaseOp := .normal, amp := h₀, wavenumber := k_F,
        damping := 0, waveCoupling := 0, potentialCoupling := 1,
        potential := harmonicPotential 1 1, bathDomain := Metric.ball 0 R₁ }
    let reg₂ : FaradayBathRegime :=
      { memParam := M₂, phaseOp := .phaseShift, amp := h₀, wavenumber := k_F,
        damping := 0, waveCoupling := 0, potentialCoupling := 1,
        potential := harmonicPotential 1 1, bathDomain := Metric.ball 0 R₂ }
    let C_bath : Bool → FaradayBathRegime := fun b ↦ bif b then reg₂ else reg₁
    let step := boundaryControlledClosedStep T_F (fun b _ _ ↦ !b) C_bath
    HasNontrivialOperationSelection C_bath ∧
      memoryDecay (C_bath false).memParam < memoryDecay (C_bath true).memParam ∧
      (step ⟨0, 0, σ₀, 0, false⟩).phase = σ₀ ∧
      (step ⟨0, 0, σ₀, 0, true⟩).phase = -σ₀ ∧
      (C_bath false).inBathDomain (step ⟨0, 0, σ₀, 0, false⟩).toWalkerPoint ∧
      (C_bath true).inBathDomain (step ⟨0, 0, σ₀, 0, true⟩).toWalkerPoint := by
  intro reg₁ reg₂ C_bath step
  have hdec : memoryDecay M₁ < memoryDecay M₂ :=
    memoryDecay_strictMonoOn_Ioi hM₁ (hM₁.trans hM_lt) hM_lt
  have hpos_f : (step ⟨0, 0, σ₀, 0, false⟩).pos = 0 := by
    simp [step, boundaryControlledClosedStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def,
      C_bath, reg₁, boundaryControlledWalkerStep_def, besselWalkerStep_def, walkerStep_def,
      nextPosition_def, nextVelocity_zero_noise]
  have hpos_t : (step ⟨0, 0, σ₀, 0, true⟩).pos = 0 := by
    simp [step, boundaryControlledClosedStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def,
      C_bath, reg₂, boundaryControlledWalkerStep_def, besselWalkerStep_def, walkerStep_def,
      nextPosition_def, nextVelocity_zero_noise]
  refine ⟨(hasNontrivialOperationSelection_iff C_bath).mpr ⟨false, true, by
      intro hEq; have hm := congr_arg FaradayBathRegime.memParam hEq
      simp [C_bath, reg₁, reg₂] at hm; linarith⟩,
    hdec, ?_, ?_, ?_, ?_⟩
  · simp [step, boundaryControlledClosedStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def,
      C_bath, reg₁, boundaryControlledWalkerStep_def, ClosedWalkerPoint.toWalkerPoint_def]
  · simp [step, boundaryControlledClosedStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def,
      C_bath, reg₂, boundaryControlledWalkerStep_def, ClosedWalkerPoint.toWalkerPoint_def]
  · rw [FaradayBathRegime.inBathDomain_def, ClosedWalkerPoint.toWalkerPoint_pos, hpos_f]
    simpa [C_bath, reg₁] using hR₁
  · rw [FaradayBathRegime.inBathDomain_def, ClosedWalkerPoint.toWalkerPoint_pos, hpos_t]
    simpa [C_bath, reg₂] using hR₁.trans hR_lt

/-! ### Architecture IV: Coupled Walkers and Architecture V: Finite-State Wave Machine -/

/-- Superposed two-walker wave-writing update $H_{n+1} = \lambda H_n + \sigma_n^A
\psi_{\mathbf{r}_n^A} + \sigma_n^B \psi_{\mathbf{r}_n^B}$. -/
def coupledWriteWave {𝓗 : Type u} [Add 𝓗] [SMul ℝ 𝓗]
    (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (rA : EuclideanPlane) (σA : ℤˣ)
    (rB : EuclideanPlane) (σB : ℤˣ) (H : 𝓗) : 𝓗 :=
  lam • H + bounceSign σA • ψ rA + bounceSign σB • ψ rB

lemma coupledWriteWave_def {𝓗 : Type u} [Add 𝓗] [SMul ℝ 𝓗]
    (lam : ℝ) (ψ : EuclideanPlane → 𝓗) (rA : EuclideanPlane) (σA : ℤˣ)
    (rB : EuclideanPlane) (σB : ℤˣ) (H : 𝓗) :
    coupledWriteWave lam ψ rA σA rB σB H =
      lam • H + bounceSign σA • ψ rA + bounceSign σB • ψ rB := rfl

section CoupledWalker
variable {𝓞 : Type w} (aB κB χB T_F lam : ℝ) (V_B : EuclideanPlane → ℝ)
  (ψ : EuclideanPlane → EuclideanPlane → ℝ)
  (F_A : 𝓞 → WalkerPoint (EuclideanPlane → ℝ) → WalkerPoint (EuclideanPlane → ℝ))

/-- Controlled two-walker update applying $o \in \mathcal{O}$ to walker $A$ (yielding updated bounce
phase `xA'.phase`) while co-evolving controller walker $B$ and writing both sources into the
shared wave field $H_{n+1}$. -/
def coupledControlledOp (o : 𝓞) (s : CoupledWalkerPoint (EuclideanPlane → ℝ)) :
    CoupledWalkerPoint (EuclideanPlane → ℝ) :=
  let xA' := F_A o ⟨s.posA, s.velA, s.phaseA, s.field⟩
  let vB' := nextVelocity aB κB χB V_B s.velB s.posB s.phaseB s.field 0
  { posA := xA'.pos, velA := xA'.vel, phaseA := xA'.phase,
    posB := nextPosition T_F s.posB vB', velB := vB', phaseB := s.phaseB,
    field := coupledWriteWave lam ψ s.posA xA'.phase s.posB s.phaseB s.field }

lemma coupledControlledOp_def (o : 𝓞) (s : CoupledWalkerPoint (EuclideanPlane → ℝ)) :
    coupledControlledOp aB κB χB T_F lam V_B ψ F_A o s =
      let xA' := F_A o ⟨s.posA, s.velA, s.phaseA, s.field⟩
      let vB' := nextVelocity aB κB χB V_B s.velB s.posB s.phaseB s.field 0
      { posA := xA'.pos, velA := xA'.vel, phaseA := xA'.phase,
        posB := nextPosition T_F s.posB vB', velB := vB', phaseB := s.phaseB,
        field := coupledWriteWave lam ψ s.posA xA'.phase s.posB s.phaseB s.field } := rfl

/-- Closed-loop two-walker evolution where controller position $\mathbf{r}_n^B$ selects the
operation applied to walker $A$. -/
def coupledControllerStep (C : EuclideanPlane → 𝓞) :
    CoupledWalkerPoint (EuclideanPlane → ℝ) → CoupledWalkerPoint (EuclideanPlane → ℝ) :=
  closedLoopMap (coupledControlledOp aB κB χB T_F lam V_B ψ F_A) CoupledWalkerPoint.posB C

lemma coupledControllerStep_def (C : EuclideanPlane → 𝓞)
    (s : CoupledWalkerPoint (EuclideanPlane → ℝ)) :
    coupledControllerStep aB κB χB T_F lam V_B ψ F_A C s =
      closedLoopMap (coupledControlledOp aB κB χB T_F lam V_B ψ F_A)
        CoupledWalkerPoint.posB C s := rfl

@[simp, grind =] lemma coupledControllerStep_field (C : EuclideanPlane → 𝓞)
    (s : CoupledWalkerPoint (EuclideanPlane → ℝ)) :
    (coupledControllerStep aB κB χB T_F lam V_B ψ F_A C s).field =
      coupledWriteWave lam ψ s.posA
        (F_A (C s.posB) ⟨s.posA, s.velA, s.phaseA, s.field⟩).phase
        s.posB s.phaseB s.field := rfl

end CoupledWalker

/-- Concrete two-walker Bessel spatial-basin controller: when controller walker $B$'s position
$\mathbf{r}^B \in \mathbb{R}^2$ lies in disjoint spatial readout basins $Y_1 = \{r_0 < -1\}$ versus
$Y_2 = \{r_0 > 1\}$ selecting `o_normal` versus `o_π` on Bessel walker $A$, the coupled closed
loop realizes `HasNontrivialOperationSelection`, `ImplementsClosedControlledOn` for walker $A$'s
bounce phase, and phase-opposed superposed Bessel wave writing
$\lambda H_n - \sigma_n^A \psi_{\mathbf{r}_n^A} + \sigma_n^B \psi_{\mathbf{r}_n^B}$ whenever
$\mathbf{r}_n^B \in Y_2$. -/
theorem coupledControllerStep_bessel_spatial_basins (aA κA χA aB κB χB T_F lam h₀ k_F : ℝ)
    (V_A V_B : EuclideanPlane → ℝ) :
    let Y₁ : Set EuclideanPlane := {r | r 0 < -1}
    let Y₂ : Set EuclideanPlane := {r | 1 < r 0}
    let C : EuclideanPlane → WalkerOperation := fun r ↦ if r 0 < 0 then .normal else .phaseShift
    let F_A := walkerControlledStep (besselWalkerStep aA κA χA T_F lam h₀ k_F V_A)
    let step := coupledControllerStep aB κB χB T_F lam V_B (besselSource h₀ k_F) F_A C
    Disjoint Y₁ Y₂ ∧ HasNontrivialOperationSelection C ∧
      ImplementsClosedControlledOn
        (coupledControlledOp aB κB χB T_F lam V_B (besselSource h₀ k_F) F_A)
        CoupledWalkerPoint.posB C phaseSignAbstractOp id CoupledWalkerPoint.phaseA Set.univ ∧
      (∀ s : CoupledWalkerPoint (EuclideanPlane → ℝ), s.posB ∈ Y₁ →
        (step s).phaseA = s.phaseA ∧
          (step s).field = coupledWriteWave lam (besselSource h₀ k_F)
            s.posA s.phaseA s.posB s.phaseB s.field) ∧
      (∀ s : CoupledWalkerPoint (EuclideanPlane → ℝ), s.posB ∈ Y₂ →
        (step s).phaseA = -s.phaseA ∧
          (step s).field = coupledWriteWave lam (besselSource h₀ k_F)
            s.posA (-s.phaseA) s.posB s.phaseB s.field) := by
  intro Y₁ Y₂ C F_A step
  let r₁ : EuclideanPlane := !₂[-2, 0]
  let r₂ : EuclideanPlane := !₂[2, 0]
  have hr₁ : r₁ ∈ Y₁ := by simp [Y₁, r₁]
  have hr₂ : r₂ ∈ Y₂ := by simp [Y₂, r₂]
  have hC₁ : ∀ r ∈ Y₁, C r = .normal := fun r hr ↦ ite_eq_left (by dsimp [Y₁] at hr; linarith)
  have hC₂ : ∀ r ∈ Y₂, C r = .phaseShift := fun r hr ↦
    ite_eq_right (by dsimp [Y₂] at hr; linarith)
  refine ⟨Set.disjoint_left.mpr fun r h₁ h₂ ↦ by dsimp [Y₁, Y₂] at h₁ h₂; linarith,
    (hasNontrivialOperationSelection_iff C).mpr ⟨r₁, r₂, by
      rw [hC₁ r₁ hr₁, hC₂ r₂ hr₂]; decide⟩, ?_, ?_, ?_⟩
  · rw [implementsClosedControlledOn_iff]; intro s _
    rw [coupledControlledOp_def]
    cases hCs : C s.posB <;> simp [F_A]
  · intro s hs; dsimp only [step]
    rw [coupledControllerStep_def, closedLoopMap_def, hC₁ s.posB hs]
    simp [coupledControlledOp_def, F_A]
  · intro s hs; dsimp only [step]
    rw [coupledControllerStep_def, closedLoopMap_def, hC₂ s.posB hs]
    simp [coupledControlledOp_def, F_A]

/-- Autonomous finite-state wave machine: disjoint physical basins $\{B_a\}$ and readout basins
$\{Y_\ell\}$ with $C = o_\ell$ on $Y_\ell$ and $F_{o_\ell}(B_a \cap p_Y^{-1}(Y_\ell)) \subseteq
B_{G_{o_\ell}(a)}$ implement closed controlled transitions. -/
theorem finiteStateWaveMachine_implementsClosedControlledOn
    {X : Type u} {X_Y : Type v} {𝓞 : Type w} {A L_idx : Type*} [Nonempty A]
    (𝓑 : BasinRealization X A) (𝒴 : BasinRealization X_Y L_idx)
    (F : 𝓞 → X → X) (p_Y : X → X_Y) (C : X_Y → 𝓞) (o_sel : L_idx → 𝓞) (G : 𝓞 → A → A)
    (hDisj : Pairwise fun a b ↦ Disjoint (𝓑.basin a) (𝓑.basin b))
    (hSel : ∀ ℓ : L_idx, ∀ y ∈ 𝒴.basin ℓ, C y = o_sel ℓ)
    (hRoute : ∀ (a : A) (ℓ : L_idx),
      F (o_sel ℓ) '' (𝓑.basin a ∩ p_Y ⁻¹' 𝒴.basin ℓ) ⊆ 𝓑.basin (G (o_sel ℓ) a)) :
    ImplementsClosedControlledOn F p_Y C G id 𝓑.inducedProj
      (𝓑.domain ∩ p_Y ⁻¹' 𝒴.domain) := by
  rw [implementsClosedControlledOn_iff]; rintro x ⟨hxB, hxY⟩
  obtain ⟨a, ha⟩ := (𝓑.mem_domain_iff x).mp hxB; obtain ⟨ℓ, hℓ⟩ := (𝒴.mem_domain_iff (p_Y x)).mp hxY
  rw [hSel ℓ (p_Y x) hℓ, id_eq, 𝓑.inducedProj_eq_of_mem hDisj ha,
    𝓑.inducedProj_eq_of_mem hDisj (hRoute a ℓ ⟨x, ⟨ha, hℓ⟩, rfl⟩)]

end Papers.arxiv_2607_23902
