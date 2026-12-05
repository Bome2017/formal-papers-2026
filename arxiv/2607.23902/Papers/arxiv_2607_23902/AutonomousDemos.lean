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

public import Papers.arxiv_2607_23902.ClosedLoopArchitectures

import TauCeti.Analysis.Calculus.Gradient

/-!
# Minimal Autonomous Demonstrations and Three-Regime Closure Comparison

Formalizes the two minimal experimental demonstrations and the three-regime closure synthesis:
1. **Autonomous wave-energy eraser**: a 3-bounce closed-loop `besselWalkerStep` trajectory on open
   finite-measure $\Omega \ni \mathbf{0}$ whose normalized $L^2(\Omega)$ wave energy crosses
   $\Theta_E$, switches the hysteretic detector to $y_2 = 1$ ($o_\pi$), flips bounce phase to
   $-\sigma_0$, and erases wave energy strictly below both passive decay and pre-shift energy.
2. **Autonomous wave-slope spatial branch**: a closed-loop `besselWalkerStep` system with
   hysteretic directional slope readout $q_n = \langle \nabla H_n(\mathbf{r}_n), \hat{\mathbf{e}}
   \rangle$ selecting left- or right-centered harmonic confinement potentials and routing the
   droplet into disjoint spatial half-planes $R_L$ and $R_R$.
3. **Three-regime closure comparison**: contrasting external schedules, observer-only readouts,
   and closed-loop feedback systems.

## Main declarations

- `Papers.arxiv_2607_23902.autonomousEraserStep`,
  `Papers.arxiv_2607_23902.autonomousEraser_triggers_and_erases_bessel_memory`.
- `Papers.arxiv_2607_23902.branchReadoutUpdate`,
  `Papers.arxiv_2607_23902.shiftedHarmonicPotential`,
  `Papers.arxiv_2607_23902.gradient_shiftedHarmonicPotential`,
  `Papers.arxiv_2607_23902.branchControlledWalkerStep`,
  `Papers.arxiv_2607_23902.autonomousBranchStep`,
  `Papers.arxiv_2607_23902.branchLeftRegion`, `Papers.arxiv_2607_23902.branchRightRegion`,
  `Papers.arxiv_2607_23902.disjoint_branchLeftRegion_branchRightRegion`,
  `Papers.arxiv_2607_23902.autonomousBranchStep_implementsClosedControlledOn`,
  `Papers.arxiv_2607_23902.autonomousBranchStep_bessel_slope_routes`.
- `Papers.arxiv_2607_23902.observerOnlyStep`,
  `Papers.arxiv_2607_23902.threeRegime_closure_comparison`.

## Source correspondence

Formalizes `arXiv:2607.23902v1`, `waveComp.tex` §§X.F--H, XII (`\label{sec:construct}`, Eq. (54),
lines 1335--1446 and 1660--1674) and `s8_extension.tex` (Minimal demonstrations: Autonomous Eraser
and Autonomous Branch, Reservoir-computing interpretation, Experimental validation, and Design
principle, lines 773--1173).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2607_23902

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Gradient Real
universe u v w

/-! ### Minimal Demonstration 1: Autonomous Wave-Energy Eraser -/

/-- Closed-loop autonomous wave-energy eraser coupling `besselWalkerStep` and `phaseShift` to a
hysteretic normalized-$L^2(\Omega)$ wave-energy detector on $[\Theta_E - \Delta, \Theta_E]$. -/
def autonomousEraserStep (Ω : Set EuclideanPlane) (a κ χ T_F lam h₀ k_F Θ_E Δ : ℝ)
    (V : EuclideanPlane → ℝ) :
    ClosedWalkerPoint (EuclideanPlane → ℝ) (Fin 2) →
      ClosedWalkerPoint (EuclideanPlane → ℝ) (Fin 2) :=
  closedWalkerStep (walkerControlledStep (besselWalkerStep a κ χ T_F lam h₀ k_F V))
    (fun y H _ ↦ hystereticUpdate (Θ_E - Δ) Θ_E y (normalizedWaveEnergy Ω h₀ k_F H))
    thresholdSelector

lemma autonomousEraserStep_def (Ω : Set EuclideanPlane) (a κ χ T_F lam h₀ k_F Θ_E Δ : ℝ)
    (V : EuclideanPlane → ℝ) :
    autonomousEraserStep Ω a κ χ T_F lam h₀ k_F Θ_E Δ V =
      closedWalkerStep (walkerControlledStep (besselWalkerStep a κ χ T_F lam h₀ k_F V))
        (fun y H _ ↦ hystereticUpdate (Θ_E - Δ) Θ_E y (normalizedWaveEnergy Ω h₀ k_F H))
        thresholdSelector := rfl

private lemma stationary_besselWalkerStep_at_zero (a κ χ T_F lam h₀ k_F c : ℝ)
    {V : EuclideanPlane → ℝ} (hV0 : ∇ V 0 = 0) (σ_in σ₀ : ℤˣ) :
    besselWalkerStep a κ χ T_F lam h₀ k_F V
      ⟨0, 0, σ_in, c • (bounceSign σ₀ • besselSource h₀ k_F 0)⟩ =
      ⟨0, 0, σ_in, (lam * c + bounceSign σ_in * bounceSign σ₀) •
        (bounceSign σ₀ • besselSource h₀ k_F 0)⟩ := by
  have hSlope : readSlope (c • (bounceSign σ₀ • besselSource h₀ k_F 0)) 0 = 0 := by
    rw [readSlope_smul, readSlope_smul, readSlope_besselSource_self, smul_zero, smul_zero]
  have hv : nextVelocity a κ χ V 0 0 σ_in (c • (bounceSign σ₀ • besselSource h₀ k_F 0)) 0 = 0 := by
    rw [nextVelocity_zero_noise, hSlope, hV0, smul_zero, smul_zero, smul_zero, sub_zero, sub_zero]
  rw [besselWalkerStep_def, walkerStep_def]; ext ρ
  · simp [hv]
  · simp [hv]
  · rfl
  · rw [writeWave_def]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (bounceSign σ_in * besselSource h₀ k_F 0 ρ) * (bounceSign_sq σ₀).symm

/-- Autonomous wave-energy erasure on open finite-measure $\Omega \ni \mathbf{0}$ ($\frac{2}{3} \le
\lambda < 1$, $h_0 \neq 0$, $0 < \Delta < \Theta_E < 1$, $\nabla V(\mathbf{0}) = \mathbf{0}$) from
$\tilde{x}_0 = (\mathbf{0}, \mathbf{0}, \sigma_0, 0, 0)$: step 1 writes $H_1 = \sigma_0
\psi_{\mathbf{0}}$ with $E_W(H_1) = 1 > \Theta_E$ and $y_1 = 0$; step 2 switches internally to
$y_2 = 1$ (`thresholdSelector y_2 = .phaseShift`) with $H_2 = (\lambda + 1) \sigma_0
\psi_{\mathbf{0}}$; and step 3 autonomously applies $o_\pi$, flipping phase to $-\sigma_0$ and
reducing $E_W$ strictly below both passive decay $E_W(\lambda H_2)$ and $E_W(H_2)$. -/
theorem autonomousEraser_triggers_and_erases_bessel_memory {Ω : Set EuclideanPlane}
    (a κ χ T_F : ℝ) {lam h₀ k_F Θ_E Δ : ℝ} {V : EuclideanPlane → ℝ}
    (hΩ_open : IsOpen Ω) (h0 : (0 : EuclideanPlane) ∈ Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (hlam_ge : 2 / 3 ≤ lam) (hlam_lt : lam < 1) (hh₀ : h₀ ≠ 0)
    (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < Θ_E) (hΘ_lt : Θ_E < 1) (hV0 : ∇ V 0 = 0) (σ₀ : ℤˣ) :
    let step := autonomousEraserStep Ω a κ χ T_F lam h₀ k_F Θ_E Δ V
    let x₀ : ClosedWalkerPoint (EuclideanPlane → ℝ) (Fin 2) := ⟨0, 0, σ₀, 0, 0⟩
    let x₁ := step x₀; let x₂ := step x₁; let x₃ := step x₂
    x₁.field = bounceSign σ₀ • besselSource h₀ k_F 0 ∧
      normalizedWaveEnergy Ω h₀ k_F x₁.field = 1 ∧ x₁.readout = 0 ∧ x₂.readout = 1 ∧
      thresholdSelector x₂.readout = .phaseShift ∧
      x₂.field = (lam + 1) • (bounceSign σ₀ • besselSource h₀ k_F 0) ∧ x₃.phase = -σ₀ ∧
      normalizedWaveEnergy Ω h₀ k_F x₃.field < normalizedWaveEnergy Ω h₀ k_F (lam • x₂.field) ∧
      normalizedWaveEnergy Ω h₀ k_F x₃.field < normalizedWaveEnergy Ω h₀ k_F x₂.field := by
  intro step x₀ x₁ x₂ x₃
  have hEψ : normalizedWaveEnergy Ω h₀ k_F (bounceSign σ₀ • besselSource h₀ k_F 0) = 1 := by
    rw [normalizedWaveEnergy_bounceSign_smul]
    exact normalizedWaveEnergy_besselSource_zero hh₀ hΩ_open h0 hΩ_fin
  have hx₁ : x₁ = ⟨0, 0, σ₀, bounceSign σ₀ • besselSource h₀ k_F 0, 0⟩ := by
    have h0s := stationary_besselWalkerStep_at_zero a κ χ T_F lam h₀ k_F 0 hV0 σ₀ σ₀
    rw [zero_smul, mul_zero, zero_add, bounceSign_mul_self, one_smul] at h0s
    have hE0 : normalizedWaveEnergy Ω h₀ k_F (0 : EuclideanPlane → ℝ) = 0 :=
      normalizedWaveEnergy_zero Ω h₀ k_F
    have hy₁ : hystereticUpdate (Θ_E - Δ) Θ_E 0 (0 : ℝ) = 0 :=
      hystereticUpdate_of_lt (by linarith) 0 (by linarith)
    change autonomousEraserStep Ω a κ χ T_F lam h₀ k_F Θ_E Δ V x₀ = _
    rw [autonomousEraserStep, closedWalkerStep_eq, closedWalkerControlledOp_def]
    simp only [x₀, thresholdSelector_zero, walkerControlledStep_normal,
      ClosedWalkerPoint.toWalkerPoint_def, h0s, hE0, hy₁]
  have hx₂ : x₂ = ⟨0, 0, σ₀, (lam + 1) • (bounceSign σ₀ • besselSource h₀ k_F 0), 1⟩ := by
    have h1s := stationary_besselWalkerStep_at_zero a κ χ T_F lam h₀ k_F 1 hV0 σ₀ σ₀
    rw [one_smul, mul_one, bounceSign_mul_self] at h1s
    change autonomousEraserStep Ω a κ χ T_F lam h₀ k_F Θ_E Δ V x₁ = _
    rw [hx₁, autonomousEraserStep, closedWalkerStep_eq, closedWalkerControlledOp_def]
    simp only [thresholdSelector_zero, walkerControlledStep_normal,
      ClosedWalkerPoint.toWalkerPoint_def, h1s, hEψ, hystereticUpdate_of_gt 0 hΘ_lt]
  have hx₃ : x₃.phase = -σ₀ ∧
      x₃.field = (lam ^ 2 + lam - 1) • (bounceSign σ₀ • besselSource h₀ k_F 0) := by
    have h2s := stationary_besselWalkerStep_at_zero a κ χ T_F lam h₀ k_F (lam + 1) hV0 (-σ₀) σ₀
    rw [bounceSign_neg, neg_mul, bounceSign_mul_self,
      show lam * (lam + 1) + -1 = lam ^ 2 + lam - 1 by ring] at h2s
    have hx₃_eq : x₃ = autonomousEraserStep Ω a κ χ T_F lam h₀ k_F Θ_E Δ V x₂ := rfl
    rw [hx₃_eq, hx₂, autonomousEraserStep, closedWalkerStep_eq, closedWalkerControlledOp_def]
    simp only [thresholdSelector_one, walkerControlledStep_phaseShift,
      ClosedWalkerPoint.toWalkerPoint_def, phaseShift_def, h2s, and_self]
  have hE₂ : normalizedWaveEnergy Ω h₀ k_F x₂.field = (lam + 1) ^ 2 := by
    rw [hx₂, normalizedWaveEnergy_smul, hEψ, mul_one]
  have hE₂_decay : normalizedWaveEnergy Ω h₀ k_F (lam • x₂.field) = (lam ^ 2 + lam) ^ 2 := by
    rw [hx₂, smul_smul, show lam * (lam + 1) = lam ^ 2 + lam by ring,
      normalizedWaveEnergy_smul, hEψ, mul_one]
  have hE₃ : normalizedWaveEnergy Ω h₀ k_F x₃.field = (lam ^ 2 + lam - 1) ^ 2 := by
    rw [hx₃.2, normalizedWaveEnergy_smul, hEψ, mul_one]
  refine ⟨by rw [hx₁], by rw [hx₁, hEψ], by rw [hx₁], by rw [hx₂], by rw [hx₂]; rfl,
    by rw [hx₂], hx₃.1, by rw [hE₃, hE₂_decay]; nlinarith, ?_⟩
  rw [hE₃, hE₂]
  have hpos : 0 < (2 - lam ^ 2) * (lam ^ 2 + 2 * lam) := mul_pos (by nlinarith) (by nlinarith)
  linarith [show (lam + 1) ^ 2 - (lam ^ 2 + lam - 1) ^ 2 =
    (2 - lam ^ 2) * (lam ^ 2 + 2 * lam) by ring]

/-! ### Minimal Demonstration 2: Autonomous Wave-Controlled Spatial Branch -/

/-- Hysteretic wave-slope branch readout update routing to `.left` when $q < -\theta$, `.right`
when $q > \theta$, and holding $y$ across $|q| \le \theta$. -/
def branchReadoutUpdate (θ : ℝ) (y : BranchChoice) (q : ℝ) : BranchChoice :=
  if q < -θ then .left else if θ < q then .right else y

lemma branchReadoutUpdate_def (θ : ℝ) (y : BranchChoice) (q : ℝ) :
    branchReadoutUpdate θ y q = if q < -θ then .left else if θ < q then .right else y := rfl

@[simp, grind =] lemma branchReadoutUpdate_of_lt_neg {θ q : ℝ} (y : BranchChoice) (hq : q < -θ) :
    branchReadoutUpdate θ y q = .left := ite_eq_left hq

/-- Above $q > \theta \ge 0$, `branchReadoutUpdate` routes to `.right`. -/
theorem branchReadoutUpdate_of_gt {θ q : ℝ} (hθ : 0 ≤ θ) (y : BranchChoice) (hq : θ < q) :
    branchReadoutUpdate θ y q = .right := by
  rw [branchReadoutUpdate, ite_eq_right (by linarith), ite_eq_left hq]

/-- Within $|q| \le \theta$, `branchReadoutUpdate` preserves the branch state $y$. -/
theorem branchReadoutUpdate_deadband {θ q : ℝ} (y : BranchChoice) (hq : |q| ≤ θ) :
    branchReadoutUpdate θ y q = y := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hq
  rw [branchReadoutUpdate, ite_eq_right (not_lt.mpr hlo), ite_eq_right (not_lt.mpr hhi)]

/-- Default `.left` initialization branch equipping `BranchChoice` with `Inhabited`. -/
instance instInhabitedBranchChoice : Inhabited BranchChoice := ⟨.left⟩

/-- Shifted harmonic confinement potential $V_{\mathbf{c}}(\mathbf{r}) = \frac{1}{2} \lVert
\mathbf{r} - \mathbf{c} \rVert^2$ centered at $\mathbf{c} \in \mathbb{R}^2$. -/
def shiftedHarmonicPotential (c r : EuclideanPlane) : ℝ := (1 / 2) * ‖r - c‖ ^ 2

lemma shiftedHarmonicPotential_def (c r : EuclideanPlane) :
    shiftedHarmonicPotential c r = (1 / 2) * ‖r - c‖ ^ 2 := rfl

/-- Gradient $\nabla V_{\mathbf{c}}(\mathbf{r}) = \mathbf{r} - \mathbf{c}$ of the shifted harmonic
confinement potential. -/
@[simp, grind =] theorem gradient_shiftedHarmonicPotential (c r : EuclideanPlane) :
    ∇ (shiftedHarmonicPotential c) r = r - c := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((TauCeti.hasGradientAt_norm_sq_sub c r).hasFDerivAt.const_mul (1 / 2)).congr_fderiv ?_
  ext z
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
    smul_eq_mul, real_inner_smul_left]
  ring

/-- Confinement-routing operation family $F_{o_L}, F_{o_R}$ steering the Bessel walker toward
left well $-d \hat{\mathbf{e}}$ or right well $+d \hat{\mathbf{e}}$. -/
def branchControlledWalkerStep (e_hat : EuclideanPlane) (d a κ χ T_F lam h₀ k_F : ℝ) :
    BranchChoice → WalkerPoint (EuclideanPlane → ℝ) → WalkerPoint (EuclideanPlane → ℝ)
  | .left => besselWalkerStep a κ χ T_F lam h₀ k_F (shiftedHarmonicPotential (-(d • e_hat)))
  | .right => besselWalkerStep a κ χ T_F lam h₀ k_F (shiftedHarmonicPotential (d • e_hat))

lemma branchControlledWalkerStep_def (e_hat : EuclideanPlane) (d a κ χ T_F lam h₀ k_F : ℝ)
    (b : BranchChoice) (x : WalkerPoint (EuclideanPlane → ℝ)) :
    branchControlledWalkerStep e_hat d a κ χ T_F lam h₀ k_F b x =
      match b with
      | .left =>
          besselWalkerStep a κ χ T_F lam h₀ k_F (shiftedHarmonicPotential (-(d • e_hat))) x
      | .right =>
          besselWalkerStep a κ χ T_F lam h₀ k_F (shiftedHarmonicPotential (d • e_hat)) x := by
  cases b <;> rfl

@[simp, grind =] lemma branchControlledWalkerStep_left (e_hat : EuclideanPlane)
    (d a κ χ T_F lam h₀ k_F : ℝ) (x : WalkerPoint (EuclideanPlane → ℝ)) :
    branchControlledWalkerStep e_hat d a κ χ T_F lam h₀ k_F .left x =
      besselWalkerStep a κ χ T_F lam h₀ k_F (shiftedHarmonicPotential (-(d • e_hat))) x := rfl

@[simp, grind =] lemma branchControlledWalkerStep_right (e_hat : EuclideanPlane)
    (d a κ χ T_F lam h₀ k_F : ℝ) (x : WalkerPoint (EuclideanPlane → ℝ)) :
    branchControlledWalkerStep e_hat d a κ χ T_F lam h₀ k_F .right x =
      besselWalkerStep a κ χ T_F lam h₀ k_F (shiftedHarmonicPotential (d • e_hat)) x := rfl

/-- Closed-loop autonomous spatial branch step coupling `branchControlledWalkerStep` to the
directional wave-slope readout $q_n = \langle \nabla H_n(\mathbf{r}_n), \hat{\mathbf{e}} \rangle$
and hysteretic branch update `branchReadoutUpdate`. -/
def autonomousBranchStep (e_hat : EuclideanPlane) (d a κ χ T_F lam h₀ k_F θ : ℝ) :
    ClosedWalkerPoint (EuclideanPlane → ℝ) BranchChoice →
      ClosedWalkerPoint (EuclideanPlane → ℝ) BranchChoice :=
  closedWalkerStep (branchControlledWalkerStep e_hat d a κ χ T_F lam h₀ k_F)
    (fun y H probe ↦ branchReadoutUpdate θ y (slopeScalar e_hat H probe.1))
    id

lemma autonomousBranchStep_def (e_hat : EuclideanPlane) (d a κ χ T_F lam h₀ k_F θ : ℝ) :
    autonomousBranchStep e_hat d a κ χ T_F lam h₀ k_F θ =
      closedWalkerStep (branchControlledWalkerStep e_hat d a κ χ T_F lam h₀ k_F)
        (fun y H probe ↦ branchReadoutUpdate θ y (slopeScalar e_hat H probe.1))
        id := rfl

/-- Left spatial half-plane $R_L = \{\mathbf{r} \in \mathbb{R}^2 : \langle \mathbf{r},
\hat{\mathbf{e}} \rangle < 0\}$. -/
def branchLeftRegion (e_hat : EuclideanPlane) : Set EuclideanPlane :=
  {r | @inner ℝ EuclideanPlane _ r e_hat < 0}

lemma branchLeftRegion_def (e_hat : EuclideanPlane) :
    branchLeftRegion e_hat = {r | @inner ℝ EuclideanPlane _ r e_hat < 0} := rfl

/-- Right spatial half-plane $R_R = \{\mathbf{r} \in \mathbb{R}^2 : \langle \mathbf{r},
\hat{\mathbf{e}} \rangle > 0\}$. -/
def branchRightRegion (e_hat : EuclideanPlane) : Set EuclideanPlane :=
  {r | 0 < @inner ℝ EuclideanPlane _ r e_hat}

lemma branchRightRegion_def (e_hat : EuclideanPlane) :
    branchRightRegion e_hat = {r | 0 < @inner ℝ EuclideanPlane _ r e_hat} := rfl

/-- The left and right spatial half-planes $R_L$ and $R_R$ are disjoint. -/
theorem disjoint_branchLeftRegion_branchRightRegion (e_hat : EuclideanPlane) :
    Disjoint (branchLeftRegion e_hat) (branchRightRegion e_hat) :=
  Set.disjoint_left.mpr fun r hL hR ↦ by
    rw [branchLeftRegion_def, Set.mem_ofPred_eq] at hL
    rw [branchRightRegion_def, Set.mem_ofPred_eq] at hR
    linarith

private lemma branchControlledWalkerStep_inner_bounds {e_hat : EuclideanPlane}
    (he : ‖e_hat‖ = 1) {d χ T_F : ℝ} (hT : 0 < T_F)
    (a κ lam h₀ k_F : ℝ) {x : ClosedWalkerPoint (EuclideanPlane → ℝ) BranchChoice}
    (hpos : x.pos = 0) (hvel : x.vel = 0)
    (hslope : |κ| * ‖readSlope x.field 0‖ < χ * d) :
    ((branchControlledWalkerStep e_hat d a κ χ T_F lam h₀ k_F .left x.toWalkerPoint).pos ∈
        branchLeftRegion e_hat) ∧
      ((branchControlledWalkerStep e_hat d a κ χ T_F lam h₀ k_F .right x.toWalkerPoint).pos ∈
        branchRightRegion e_hat) := by
  have he_sq : @inner ℝ EuclideanPlane _ e_hat e_hat = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hcs : |κ * bounceSign x.phase * slopeScalar e_hat x.field 0| < χ * d := by
    calc |κ * bounceSign x.phase * slopeScalar e_hat x.field 0|
        = |κ| * |bounceSign x.phase| * |@inner ℝ EuclideanPlane _ (readSlope x.field 0) e_hat| := by
          rw [abs_mul, abs_mul, slopeScalar_def]
      _ = |κ| * |@inner ℝ EuclideanPlane _ (readSlope x.field 0) e_hat| := by
          rw [abs_bounceSign, mul_one]
      _ ≤ |κ| * (‖readSlope x.field 0‖ * ‖e_hat‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = |κ| * ‖readSlope x.field 0‖ := by rw [he, mul_one]
      _ < χ * d := hslope
  obtain ⟨hcs_lo, hcs_hi⟩ := abs_lt.mp hcs
  have hq0 : inner ℝ (readSlope x.field 0) e_hat = slopeScalar e_hat x.field 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [branchLeftRegion_def, Set.mem_ofPred_eq, branchControlledWalkerStep_left,
      besselWalkerStep_def, walkerStep_def, nextPosition_def, nextVelocity_zero_noise,
      ClosedWalkerPoint.toWalkerPoint_def]
    simp only [hpos, hvel, zero_add, smul_zero, zero_sub, gradient_shiftedHarmonicPotential,
      inner_sub_left, inner_neg_left, real_inner_smul_left, he_sq, mul_one, neg_neg, hq0]
    exact mul_neg_of_pos_of_neg hT (by linarith)
  · rw [branchRightRegion_def, Set.mem_ofPred_eq, branchControlledWalkerStep_right,
      besselWalkerStep_def, walkerStep_def, nextPosition_def, nextVelocity_zero_noise,
      ClosedWalkerPoint.toWalkerPoint_def]
    simp only [hpos, hvel, zero_add, smul_zero, zero_sub, gradient_shiftedHarmonicPotential,
      inner_sub_left, inner_neg_left, real_inner_smul_left, he_sq, mul_one, hq0]
    exact mul_pos hT (by linarith)

/-- Concrete closed-loop spatial branching (`ImplementsClosedControlledOn` +
`HasNontrivialOperationSelection`) on `branchControlledWalkerStep`: across the initialization
region $B_0 = \{\tilde{x} : \mathbf{r} = \mathbf{0},\, \mathbf{v} = \mathbf{0},\, |\kappa|
\lVert \nabla H(\mathbf{0}) \rVert < \chi d\}$, selecting `.left` routes the Bessel walker into
$R_L$ and selecting `.right` routes it into $R_R$. -/
theorem autonomousBranchStep_implementsClosedControlledOn {e_hat : EuclideanPlane}
    (he : ‖e_hat‖ = 1) {d χ T_F : ℝ} (hT : 0 < T_F)
    (a κ lam h₀ k_F : ℝ) :
    let B₀ : Set (ClosedWalkerPoint (EuclideanPlane → ℝ) BranchChoice) :=
      {x | x.pos = 0 ∧ x.vel = 0 ∧ |κ| * ‖readSlope x.field 0‖ < χ * d}
    let 𝓑 : BasinRealization (ClosedWalkerPoint (EuclideanPlane → ℝ) BranchChoice) BranchChoice :=
      ⟨fun b ↦ match b with
        | .left => {x | x.pos ∈ branchLeftRegion e_hat}
        | .right => {x | x.pos ∈ branchRightRegion e_hat}⟩
    HasNontrivialOperationSelection (id : BranchChoice → BranchChoice) ∧
      ImplementsClosedControlledOn
        (closedWalkerControlledOp (branchControlledWalkerStep e_hat d a κ χ T_F lam h₀ k_F)
          (fun y H probe ↦ branchReadoutUpdate 0 y (slopeScalar e_hat H probe.1)))
        ClosedWalkerPoint.readoutProj id (fun u _ ↦ u) id 𝓑.inducedProj B₀ := by
  intro B₀ 𝓑
  have hDisjR := disjoint_branchLeftRegion_branchRightRegion e_hat
  have hDisjB : Pairwise fun a b : BranchChoice ↦ Disjoint (𝓑.basin a) (𝓑.basin b) := by
    intro a b hab; cases a <;> cases b
    · exact False.elim (hab rfl)
    · exact Set.disjoint_left.mpr fun x hxL hxR ↦ Set.disjoint_left.mp hDisjR hxL hxR
    · exact Set.disjoint_left.mpr fun x hxR hxL ↦ Set.disjoint_left.mp hDisjR.symm hxR hxL
    · exact False.elim (hab rfl)
  refine ⟨(hasNontrivialOperationSelection_iff _).mpr ⟨.left, .right, by decide⟩, ?_⟩
  rw [implementsClosedControlledOn_iff]; rintro x ⟨hpos, hvel, hslope⟩
  have hRoute := branchControlledWalkerStep_inner_bounds he hT a κ lam h₀ k_F hpos hvel hslope
  cases hC : x.readoutProj with
  | left =>
    exact 𝓑.inducedProj_eq_of_mem hDisjB (by
      simpa [𝓑, closedLoopMap_def, closedWalkerControlledOp_def, hC] using hRoute.1)
  | right =>
    exact 𝓑.inducedProj_eq_of_mem hDisjB (by
      simpa [𝓑, closedLoopMap_def, closedWalkerControlledOp_def, hC] using hRoute.2)

private lemma readSlope_besselSource_axis {e_hat : EuclideanPlane} (he : ‖e_hat‖ = 1)
    {r_d : ℝ} (hr_d : 0 < r_d) (h₀ k_F : ℝ) :
    readSlope (besselSource h₀ k_F (-(r_d • e_hat))) 0 =
      -(h₀ * k_F * Real.besselJ 1 (k_F * r_d)) • e_hat := by
  have hne : (0 : EuclideanPlane) ≠ -(r_d • e_hat) := by
    intro hEq; have hn := congr_arg norm hEq
    simp only [norm_zero, norm_neg, norm_smul, Real.norm_of_nonneg hr_d.le, he, mul_one] at hn
    linarith
  have hsub : (0 : EuclideanPlane) - -(r_d • e_hat) = r_d • e_hat := by simp
  have hnorm : ‖(0 : EuclideanPlane) - -(r_d • e_hat)‖ = r_d := by
    rw [hsub, norm_smul, Real.norm_of_nonneg hr_d.le, he, mul_one]
  rw [readSlope_def, gradient_besselSource_of_ne h₀ k_F hne, hnorm, hsub, smul_smul,
    div_mul_cancel₀ _ hr_d.ne']

private lemma norm_readSlope_besselSource_le (h₀ k_F : ℝ) (p r : EuclideanPlane) :
    ‖readSlope (besselSource h₀ k_F p) r‖ ≤ |h₀| * |k_F| := by
  by_cases hpr : r = p
  · subst hpr; rw [readSlope_besselSource_self, norm_zero]; positivity
  · rw [readSlope_def, gradient_besselSource_of_ne h₀ k_F hpr, norm_smul, Real.norm_eq_abs,
      abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpr))]
    exact mul_le_of_le_one_right (by positivity)
      (by simpa using Real.abs_besselJ_natCast_le_one 1 (k_F * ‖r - p‖))

/-- End-to-end Bessel wave-slope switching and spatial routing under `autonomousBranchStep`:
starting at rest at $\mathbf{0}$ from any initial branch $y_0 \in \{L, R\}$ with off-center Bessel
source $\psi_{-r_d \hat{\mathbf{e}}}$ ($r_d > 0$, $q_0 = k_F J_1(k_F r_d) > \theta \ge 0$,
$0 < \chi T_F \le 1/2$, $|a| \le \frac{1}{4}\chi T_F$, $|\kappa|(q_0 + |\lambda||k_F|) <
\frac{3}{4}(\chi T_F)(\chi d)$), unit amplitude $h_0 = +1$ produces wave slope $q = -q_0 < -\theta$,
switching the readout to `.left` on step 1 and routing the physical droplet into $R_L$ on step 2,
whereas $h_0 = -1$ produces $q = +q_0 > \theta$, switching to `.right` on step 1 and routing into
$R_R$ on step 2. -/
theorem autonomousBranchStep_bessel_slope_routes {e_hat : EuclideanPlane} (he : ‖e_hat‖ = 1)
    {d χ T_F r_d k_F θ a κ lam : ℝ} (hd : 0 < d) (hχ : 0 < χ) (hT : 0 < T_F) (hr_d : 0 < r_d)
    (hθ_nn : 0 ≤ θ) (hq_gt : θ < k_F * Real.besselJ 1 (k_F * r_d))
    (hχT_le : χ * T_F ≤ 1 / 2) (ha : |a| ≤ (1 / 4) * (χ * T_F))
    (hdom : |κ| * (k_F * Real.besselJ 1 (k_F * r_d) + (|lam| + 1) * |k_F|) <
      (3 / 4) * (χ * T_F) * (χ * d))
    (σ₀ : ℤˣ) (y₀ : BranchChoice) :
    let stepL := autonomousBranchStep e_hat d a κ χ T_F lam 1 k_F θ
    let stepR := autonomousBranchStep e_hat d a κ χ T_F lam (-1) k_F θ
    let xL₀ : ClosedWalkerPoint (EuclideanPlane → ℝ) BranchChoice :=
      ⟨0, 0, σ₀, besselSource 1 k_F (-(r_d • e_hat)), y₀⟩
    let xR₀ : ClosedWalkerPoint (EuclideanPlane → ℝ) BranchChoice :=
      ⟨0, 0, σ₀, besselSource (-1) k_F (-(r_d • e_hat)), y₀⟩
    (stepL xL₀).readout = .left ∧ (stepL (stepL xL₀)).pos ∈ branchLeftRegion e_hat ∧
      (stepR xR₀).readout = .right ∧ (stepR (stepR xR₀)).pos ∈ branchRightRegion e_hat := by
  intro stepL stepR xL₀ xR₀
  have he_sq : @inner ℝ EuclideanPlane _ e_hat e_hat = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hq_pos : 0 < k_F * Real.besselJ 1 (k_F * r_d) := hθ_nn.trans_lt hq_gt
  have hχT_pos : 0 < χ * T_F := mul_pos hχ hT
  have ha_bounds := abs_le.mp ha
  have hSlopeL : readSlope xL₀.field 0 = -(k_F * Real.besselJ 1 (k_F * r_d)) • e_hat := by
    dsimp [xL₀]; rw [readSlope_besselSource_axis he hr_d 1 k_F, one_mul]
  have hSlopeR : readSlope xR₀.field 0 = (k_F * Real.besselJ 1 (k_F * r_d)) • e_hat := by
    dsimp [xR₀]; rw [readSlope_besselSource_axis he hr_d (-1) k_F]; simp
  have hqL : slopeScalar e_hat xL₀.field 0 = -(k_F * Real.besselJ 1 (k_F * r_d)) := by
    rw [slopeScalar_def, hSlopeL, real_inner_smul_left, he_sq, mul_one]
  have hqR : slopeScalar e_hat xR₀.field 0 = k_F * Real.besselJ 1 (k_F * r_d) := by
    rw [slopeScalar_def, hSlopeR, real_inner_smul_left, he_sq, mul_one]
  have hyL : (stepL xL₀).readout = .left := by
    change (autonomousBranchStep e_hat d a κ χ T_F lam 1 k_F θ xL₀).readout = .left
    rw [autonomousBranchStep_def, closedWalkerStep_eq, closedWalkerControlledOp_readout]
    simp only [xL₀, ClosedWalkerPoint.probe_mk]
    exact branchReadoutUpdate_of_lt_neg y₀ (by rw [hqL]; linarith)
  have hyR : (stepR xR₀).readout = .right := by
    change (autonomousBranchStep e_hat d a κ χ T_F lam (-1) k_F θ xR₀).readout = .right
    rw [autonomousBranchStep_def, closedWalkerStep_eq, closedWalkerControlledOp_readout]
    simp only [xR₀, ClosedWalkerPoint.probe_mk]
    exact branchReadoutUpdate_of_gt hθ_nn y₀ (by rw [hqR]; exact hq_gt)
  have hStep1_axis : ∀ (h₀ : ℝ), |h₀| = 1 →
      let x₀ : ClosedWalkerPoint (EuclideanPlane → ℝ) BranchChoice :=
        ⟨0, 0, σ₀, besselSource h₀ k_F (-(r_d • e_hat)), y₀⟩
      let x₁ := autonomousBranchStep e_hat d a κ χ T_F lam h₀ k_F θ x₀
      ∃ c₁ : ℝ, x₁.vel = c₁ • e_hat ∧ x₁.pos = (T_F * c₁) • e_hat ∧
        |c₁| ≤ |κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d ∧
        |κ * bounceSign σ₀ * slopeScalar e_hat x₁.field x₁.pos| ≤ |κ| * ((|lam| + 1) * |k_F|) := by
    intro h₀ hh₀ x₀ x₁
    have hSl0 : readSlope x₀.field 0 = -(h₀ * k_F * Real.besselJ 1 (k_F * r_d)) • e_hat :=
      readSlope_besselSource_axis he hr_d h₀ k_F
    let sgnY : ℝ := match y₀ with | .left => -1 | .right => 1
    let c₁ : ℝ :=
      κ * bounceSign σ₀ * (h₀ * k_F * Real.besselJ 1 (k_F * r_d)) + sgnY * (χ * d)
    have hv₁ : x₁.vel = c₁ • e_hat := by
      change (autonomousBranchStep e_hat d a κ χ T_F lam h₀ k_F θ x₀).vel = c₁ • e_hat
      rw [autonomousBranchStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def]
      cases y₀ <;>
        (simp only [x₀, id_eq, branchControlledWalkerStep_left, branchControlledWalkerStep_right,
          besselWalkerStep_def, walkerStep_def, ClosedWalkerPoint.toWalkerPoint_def,
          nextVelocity_zero_noise, hSl0, gradient_shiftedHarmonicPotential];
         module)
    have hp₁ : x₁.pos = (T_F * c₁) • e_hat := by
      change (autonomousBranchStep e_hat d a κ χ T_F lam h₀ k_F θ x₀).pos = (T_F * c₁) • e_hat
      have hpos_eq : x₁.pos = x₀.pos + T_F • x₁.vel := by
        change (autonomousBranchStep e_hat d a κ χ T_F lam h₀ k_F θ x₀).pos =
          x₀.pos + T_F • (autonomousBranchStep e_hat d a κ χ T_F lam h₀ k_F θ x₀).vel
        rw [autonomousBranchStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def]
        cases y₀ <;> rfl
      rw [hpos_eq, hv₁, smul_smul]; simp [x₀]
    have hf₁ : x₁.field = lam • besselSource h₀ k_F (-(r_d • e_hat)) +
        bounceSign σ₀ • besselSource h₀ k_F 0 := by
      change (autonomousBranchStep e_hat d a κ χ T_F lam h₀ k_F θ x₀).field = _
      rw [autonomousBranchStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def]
      cases y₀ <;> rfl
    have hc₁_le : |c₁| ≤ |κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d := by
      have hsgn : |sgnY| = 1 := by cases y₀ <;> norm_num [sgnY]
      calc |c₁|
          ≤ |κ * bounceSign σ₀ * (h₀ * k_F * Real.besselJ 1 (k_F * r_d))| + |sgnY * (χ * d)| :=
            abs_add_le _ _
        _ = |κ| * |bounceSign σ₀| * (|h₀| * |k_F * Real.besselJ 1 (k_F * r_d)|) +
              |sgnY| * |χ * d| := by
            simp only [abs_mul]; ring
        _ = |κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d := by
            rw [abs_bounceSign, hh₀, hsgn, abs_of_pos hq_pos, abs_of_pos (mul_pos hχ hd)]; ring
    have hSl1_norm : ‖readSlope x₁.field x₁.pos‖ ≤ (|lam| + 1) * |k_F| := by
      rw [hf₁, readSlope_def,
        TauCeti.gradient_add ((differentiable_besselSource h₀ k_F _ x₁.pos).const_smul lam)
          ((differentiable_besselSource h₀ k_F 0 x₁.pos).const_smul (bounceSign σ₀)),
        ← readSlope_def, ← readSlope_def, readSlope_smul, readSlope_smul]
      calc ‖lam • readSlope (besselSource h₀ k_F (-(r_d • e_hat))) x₁.pos +
              bounceSign σ₀ • readSlope (besselSource h₀ k_F 0) x₁.pos‖
          ≤ ‖lam • readSlope (besselSource h₀ k_F (-(r_d • e_hat))) x₁.pos‖ +
              ‖bounceSign σ₀ • readSlope (besselSource h₀ k_F 0) x₁.pos‖ := norm_add_le _ _
        _ = |lam| * ‖readSlope (besselSource h₀ k_F (-(r_d • e_hat))) x₁.pos‖ +
              |bounceSign σ₀| * ‖readSlope (besselSource h₀ k_F 0) x₁.pos‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |lam| * (|h₀| * |k_F|) + 1 * (|h₀| * |k_F|) := by
            rw [abs_bounceSign]
            gcongr
            · exact norm_readSlope_besselSource_le h₀ k_F _ x₁.pos
            · exact norm_readSlope_besselSource_le h₀ k_F 0 x₁.pos
        _ = (|lam| + 1) * |k_F| := by rw [hh₀]; ring
    have hSl1_cs : |κ * bounceSign σ₀ * slopeScalar e_hat x₁.field x₁.pos| ≤
        |κ| * ((|lam| + 1) * |k_F|) := by
      calc |κ * bounceSign σ₀ * slopeScalar e_hat x₁.field x₁.pos|
          = |κ| * |bounceSign σ₀| *
              |@inner ℝ EuclideanPlane _ (readSlope x₁.field x₁.pos) e_hat| := by
            rw [abs_mul, abs_mul, slopeScalar_def]
        _ ≤ |κ| * 1 * (‖readSlope x₁.field x₁.pos‖ * ‖e_hat‖) := by
            rw [abs_bounceSign]
            exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ ≤ |κ| * ((|lam| + 1) * |k_F|) := by rw [mul_one, he, mul_one]; gcongr
    exact ⟨c₁, hv₁, hp₁, hc₁_le, hSl1_cs⟩
  obtain ⟨cL, hvL, hpL, hcL, hSlL2⟩ := hStep1_axis 1 (by norm_num)
  obtain ⟨cR, hvR, hpR, hcR, hSlR2⟩ := hStep1_axis (-1) (by norm_num)
  have h1aχ_pos : 0 < 1 + a - χ * T_F := by linarith
  have h1aχ_le : 1 + a - χ * T_F ≤ 1 - (3 / 4) * (χ * T_F) := by linarith
  have hχd_pos : 0 < χ * d := mul_pos hχ hd
  refine ⟨hyL, ?_, hyR, ?_⟩
  · have hposL : (stepL (stepL xL₀)).pos =
        (branchControlledWalkerStep e_hat d a κ χ T_F lam 1 k_F .left
          (stepL xL₀).toWalkerPoint).pos := by
      change (autonomousBranchStep e_hat d a κ χ T_F lam 1 k_F θ (stepL xL₀)).pos = _
      rw [autonomousBranchStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def, id_eq, hyL]
    have hcL_up : cL ≤ |κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d :=
      (le_abs_self cL).trans hcL
    have hSlL2_up : -(κ * bounceSign (stepL xL₀).phase *
        slopeScalar e_hat (stepL xL₀).field (stepL xL₀).pos) ≤
        |κ| * ((|lam| + 1) * |k_F|) := by
      have hph : (stepL xL₀).phase = σ₀ := by
        change (autonomousBranchStep e_hat d a κ χ T_F lam 1 k_F θ xL₀).phase = σ₀
        rw [autonomousBranchStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def]
        cases y₀ <;> rfl
      rw [hph]
      exact (neg_le_abs _).trans hSlL2
    have hProdL : (1 + a - χ * T_F) * cL ≤
        (1 - (3 / 4) * (χ * T_F)) * (|κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d) := by
      calc (1 + a - χ * T_F) * cL
          ≤ (1 + a - χ * T_F) * (|κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d) :=
            mul_le_mul_of_nonneg_left hcL_up h1aχ_pos.le
        _ ≤ (1 - (3 / 4) * (χ * T_F)) * (|κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d) :=
            mul_le_mul_of_nonneg_right h1aχ_le (by positivity)
    rw [branchLeftRegion_def, Set.mem_ofPred_eq, hposL, branchControlledWalkerStep_left,
      besselWalkerStep_def, walkerStep_def, nextPosition_def, nextVelocity_zero_noise,
      ClosedWalkerPoint.toWalkerPoint_def, hpL, hvL, gradient_shiftedHarmonicPotential]
    simp only [sub_neg_eq_add, smul_add, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hEqL : T_F * cL + T_F * (a * cL -
        κ * bounceSign (stepL xL₀).phase *
          inner ℝ (readSlope (stepL xL₀).field ((T_F * cL) • e_hat)) e_hat -
        (χ * (T_F * cL) + χ * d)) =
        T_F * ((1 + a - χ * T_F) * cL -
          κ * bounceSign (stepL xL₀).phase *
            slopeScalar e_hat (stepL xL₀).field (stepL xL₀).pos - χ * d) := by
      rw [← hpL, ← slopeScalar_def]; ring
    rw [hEqL]
    refine mul_neg_of_pos_of_neg hT ?_
    nlinarith [mul_nonneg (show 0 ≤ (3 / 4) * (χ * T_F) by linarith)
      (show 0 ≤ |κ| * (k_F * Real.besselJ 1 (k_F * r_d)) by positivity)]
  · have hposR : (stepR (stepR xR₀)).pos =
        (branchControlledWalkerStep e_hat d a κ χ T_F lam (-1) k_F .right
          (stepR xR₀).toWalkerPoint).pos := by
      change (autonomousBranchStep e_hat d a κ χ T_F lam (-1) k_F θ (stepR xR₀)).pos = _
      rw [autonomousBranchStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def, id_eq, hyR]
    have hcR_lo : -(|κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d) ≤ cR :=
      neg_le_of_abs_le hcR
    have hSlR2_up : κ * bounceSign (stepR xR₀).phase *
        slopeScalar e_hat (stepR xR₀).field (stepR xR₀).pos ≤
        |κ| * ((|lam| + 1) * |k_F|) := by
      have hph : (stepR xR₀).phase = σ₀ := by
        change (autonomousBranchStep e_hat d a κ χ T_F lam (-1) k_F θ xR₀).phase = σ₀
        rw [autonomousBranchStep_def, closedWalkerStep_eq, closedWalkerControlledOp_def]
        cases y₀ <;> rfl
      rw [hph]
      exact (le_abs_self _).trans hSlR2
    have hProdR : -(1 - (3 / 4) * (χ * T_F)) *
        (|κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d) ≤ (1 + a - χ * T_F) * cR := by
      calc -(1 - (3 / 4) * (χ * T_F)) * (|κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d)
          ≤ -(1 + a - χ * T_F) * (|κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d) := by
            nlinarith [show 0 ≤ |κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d by positivity]
        _ = (1 + a - χ * T_F) * (-(|κ| * (k_F * Real.besselJ 1 (k_F * r_d)) + χ * d)) := by ring
        _ ≤ (1 + a - χ * T_F) * cR := mul_le_mul_of_nonneg_left hcR_lo h1aχ_pos.le
    rw [branchRightRegion_def, Set.mem_ofPred_eq, hposR, branchControlledWalkerStep_right,
      besselWalkerStep_def, walkerStep_def, nextPosition_def, nextVelocity_zero_noise,
      ClosedWalkerPoint.toWalkerPoint_def, hpR, hvR, gradient_shiftedHarmonicPotential]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    have hEqR : T_F * cR + T_F * (a * cR -
        κ * bounceSign (stepR xR₀).phase *
          inner ℝ (readSlope (stepR xR₀).field ((T_F * cR) • e_hat)) e_hat -
        χ * (T_F * cR - d)) =
        T_F * ((1 + a - χ * T_F) * cR -
          κ * bounceSign (stepR xR₀).phase *
            slopeScalar e_hat (stepR xR₀).field (stepR xR₀).pos + χ * d) := by
      rw [← hpR, ← slopeScalar_def]; ring
    rw [hEqR]
    refine mul_pos hT ?_
    nlinarith [mul_nonneg (show 0 ≤ (3 / 4) * (χ * T_F) by linarith)
      (show 0 ≤ |κ| * (k_F * Real.besselJ 1 (k_F * r_d)) by positivity)]

/-! ### Three-Regime Experimental Closure Comparison -/

/-- Observer-side readout map $(x, y) \mapsto (F_0(x), D(x))$ without feedback into $X$. -/
def observerOnlyStep {X : Type u} {X_Y : Type v} (F₀ : X → X) (D : X → X_Y)
    (s : X × X_Y) : X × X_Y := (F₀ s.1, D s.1)

lemma observerOnlyStep_def {X : Type u} {X_Y : Type v} (F₀ : X → X) (D : X → X_Y)
    (s : X × X_Y) : observerOnlyStep F₀ D s = (F₀ s.1, D s.1) := rfl

/-- Three-regime experimental closure comparison contrasting (1) external operation schedules,
(2) observer-only readout without feedback (constant operation selection), and (3) physical readout
with feedback (`HasNontrivialOperationSelection` and `ImplementsClosedControlledOn`). -/
theorem threeRegime_closure_comparison {X : Type u} {X_Y : Type v} {𝓞 : Type w} {𝓤 A : Type*}
    (F : 𝓞 → X → X) (D : X → X_Y) (p_Y : X → X_Y) (C : X_Y → 𝓞) (o₀ : 𝓞)
    (G : 𝓤 → A → A) (Θ : 𝓞 → 𝓤) (proj : X → A) {U : Set X}
    (hMaps : ∀ o, Set.MapsTo (F o) U U) (hCtrl : PreservesControlledOn F G Θ proj U)
    (hNontriv : ∃ y₁ y₂ : X_Y, C y₁ ≠ C y₂) :
    (∀ (ops : List 𝓞), ∀ x ∈ U,
      proj (applySchedule F ops x) = applySchedule G (ops.map Θ) (proj x)) ∧
    (PreservesTransitionsOn (observerOnlyStep (F o₀) D) (F o₀) Prod.fst Set.univ ∧
      ¬ HasNontrivialOperationSelection (fun _ : X_Y ↦ o₀)) ∧
    (HasNontrivialOperationSelection C ∧ ImplementsClosedControlledOn F p_Y C G Θ proj U) := by
  refine ⟨fun ops x hx ↦ applySchedule_proj_eq_of_preservesControlledOn hMaps hCtrl ops hx,
    ⟨(preservesTransitionsOn_iff _ _ _ _).mpr fun _ _ ↦ rfl, ?_⟩,
    ⟨(hasNontrivialOperationSelection_iff C).mpr hNontriv, ?_⟩⟩
  · rw [hasNontrivialOperationSelection_iff]; push Not; exact fun _ _ ↦ rfl
  · rw [implementsClosedControlledOn_iff]
    rw [preservesControlledOn_iff] at hCtrl; exact fun x hx ↦ hCtrl (C (p_Y x)) x hx

end Papers.arxiv_2607_23902
