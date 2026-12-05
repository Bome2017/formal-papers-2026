/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian M. Escobar Ruiz, Miguel E. Gómez
   Quintanar, Lidia Jiménez-Lara, Jaume Llibre, "Singular barriers and quartic integrability
   breaking in the TTW system", arXiv:2606.22322 (v2), https://arxiv.org/abs/2606.22322v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_22322.Hamiltonian
public import TauCeti.Topology.Algebra.Module.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Non-Canonical Polar Variables and First-Order Resonant Averaging

This module formalizes the first half of Section 4 and Remark 1 of
`main_JBC_.tex` (`arXiv:2606.22322v2`):

1. **Non-canonical polar-type coordinates `(r, θ, s, α)`**:
   For barrier strength $\gamma > 0$ and scale $c = 2\sqrt{\gamma}$, each 1D singular oscillator
   is parameterized on $q > c$ via $R(q) = \frac{1}{2}\sqrt{q^2 - c^2}$,
   $$X^2 = \frac{r}{2} + R(r)\cos\theta, \qquad
     P_X = -\frac{\sqrt{2}\,R(r)\sin\theta}{X},$$
   and analogously for $(Y, P_Y)$ in $(s, \theta + \alpha)$. On each invariant quadrant
   $(\sigma_1, \sigma_2) \in \{\pm 1\}^2$, the transformation maps $\{r > c,\, s > c\}$ smoothly
   into `quadrant σ₁ σ₂` with constant Jacobian determinant $-1/8 \neq 0$, pulling back
   $\mathcal{H}_{\gamma, \varepsilon a}$ to $r + s + \varepsilon a X^2 Y^2$.
2. **Exact differential equations in `(r, θ, s, α)`**:
   Any solution $t \mapsto (r(t), \theta(t), s(t), \alpha(t))$ of the exact polar system pulls back
   to a trajectory of Hamilton's equations for `ttwHamiltonian γ (ε * a)`.
3. **First-order resonant averaging and simple zeros**:
   Averaging $(F_{11}, F_{12})$ over $\theta \in [0, 2\pi]$ on $s = h - r$ yields the closed-form
   averaged field $(f_{11}, f_{12})$. Along the in-phase branch $\alpha = 0$, the reduced profile
   $D(r) = -2 \widehat{U}'(r)$ satisfies $D'(r) = -2 \widehat{U}''(r) > 0$ on $(c, h - c)$ and
   vanishes uniquely at $r_* = h/2$. The Jacobian determinant of $(f_{11}, f_{12})$ at $(h/2, 0)$
   is $\frac{\pi^2 a^2}{32}(3h^2 - 16\gamma) \neq 0$, and at the anti-phase zero $(h/2, \pi)$ is
   $-\frac{\pi^2 a^2}{32}(h^2 - 48\gamma)$ (nonzero for $h \neq 4\sqrt{3\gamma}$, Remark 1).

All proofs are verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22322.polarCoord`: non-canonical polar-type coordinate map
  $(r, \theta, s, \alpha) \mapsto (X, Y, P_X, P_Y)$ on each open quadrant.
* `Papers.arxiv_2606_22322.fderiv_polarCoordVec_det`: exact Jacobian determinant $-1/8$ of
  `polarCoordVec`.
* `Papers.arxiv_2606_22322.hasDerivAt_polarCoord_of_polarRhs`: pullback of trajectories from
  the exact polar vector field `polarRhs` to Hamilton's equations for `ttwHamiltonian`.
* `Papers.arxiv_2606_22322.integral_firstOrderF11`,
  `Papers.arxiv_2606_22322.integral_firstOrderF12`: closed-form $\theta$-averages
  $(f_{11}, f_{12})$.
* `Papers.arxiv_2606_22322.strictMonoOn_avgBranchD`,
  `Papers.arxiv_2606_22322.tendsto_avgBranchD_atBot_left`,
  `Papers.arxiv_2606_22322.tendsto_avgBranchD_atTop_right`,
  `Papers.arxiv_2606_22322.avgBranchD_eq_zero_iff`: strict monotonicity, boundary blow-up
  $D(r) \to \mp\infty$, and unique zero $r_* = h/2$ of $D(r)$ on $(2\sqrt{\gamma}, h -
  2\sqrt{\gamma})$.
* `Papers.arxiv_2606_22322.avgSystem_eq_zero_iff`,
  `Papers.arxiv_2606_22322.avgSystem_eq_zero_iff_of_le_crit`,
  `Papers.arxiv_2606_22322.exists_antiphase_asymmetric_zero_of_gt_crit`: complete zero-set
  classification of $(f_{11}, f_{12})$ on $(2\sqrt{\gamma}, h - 2\sqrt{\gamma}) \times \mathbb{R}$,
  including the anti-phase pitchfork bifurcation at $h = 4\sqrt{3\gamma}$.
* `Papers.arxiv_2606_22322.fderiv_avgSystem_half_zero_det`,
  `Papers.arxiv_2606_22322.fderiv_avgSystem_half_pi_det`: exact Jacobian determinants of
  $(f_{11}, f_{12})$ at $(h/2, 0)$ and $(h/2, \pi)$.

## Source correspondence

* Non-canonical polar variables, exact polar equations, and first-order averaging:
  `main_JBC_.tex`, Section 4 (`\label{eq:avg-X-transform}` at
  line 418 through `\label{eq:avg-jacobian-det}` at line 741; lines 413–743).
* Anti-phase averaged equilibrium $(h/2, \pi)$:
  `main_JBC_.tex`, Section 4, Remark 1 (lines 934–944).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_22322

open TauCeti MeasureTheory intervalIntegral

/-! ### 1. Non-canonical polar variables `(r, θ, s, α)` -/

/-- Barrier threshold $c = 2\sqrt{\gamma}$ for the 1D singular oscillator action variable. -/
def barrierScale (γ : ℝ) : ℝ := 2 * Real.sqrt γ

lemma barrierScale_def (γ : ℝ) : barrierScale γ = 2 * Real.sqrt γ := rfl

lemma barrierScale_pos {γ : ℝ} (hγ : 0 < γ) : 0 < barrierScale γ := by
  rw [barrierScale_def]; positivity

lemma barrierScale_sq {γ : ℝ} (hγ : 0 ≤ γ) : barrierScale γ ^ 2 = 4 * γ := by
  rw [barrierScale_def, mul_pow, Real.sq_sqrt hγ]; norm_num

/-- Polar amplitude $R(q) = \frac{1}{2}\sqrt{q^2 - c^2}$ for $q > c = 2\sqrt{\gamma}$. -/
def polarRadius (γ q : ℝ) : ℝ := Real.sqrt (q ^ 2 - barrierScale γ ^ 2) / 2

lemma polarRadius_def (γ q : ℝ) :
    polarRadius γ q = Real.sqrt (q ^ 2 - barrierScale γ ^ 2) / 2 := rfl

lemma polarRadius_pos {γ q : ℝ} (hγ : 0 < γ) (hq : barrierScale γ < q) :
    0 < polarRadius γ q := by
  have hc := barrierScale_pos hγ
  have hsub : 0 < q ^ 2 - barrierScale γ ^ 2 := by nlinarith
  rw [polarRadius_def]; positivity

lemma polarRadius_sq {γ q : ℝ} (hγ : 0 < γ) (hq : barrierScale γ < q) :
    polarRadius γ q ^ 2 = (q ^ 2 - 4 * γ) / 4 := by
  have hc := barrierScale_pos hγ
  have hsub : 0 ≤ q ^ 2 - barrierScale γ ^ 2 := by nlinarith
  rw [polarRadius_def, div_pow, Real.sq_sqrt hsub, barrierScale_sq hγ.le]; ring

lemma polarRadius_lt_half {γ q : ℝ} (hγ : 0 < γ) (hq : barrierScale γ < q) :
    polarRadius γ q < q / 2 := by
  have hc := barrierScale_pos hγ
  have hq0 : 0 < q := hc.trans hq
  have hsub : q ^ 2 - barrierScale γ ^ 2 < q ^ 2 := by nlinarith [sq_pos_of_pos hc]
  rw [polarRadius_def]
  have hlt : Real.sqrt (q ^ 2 - barrierScale γ ^ 2) < q := by
    calc Real.sqrt (q ^ 2 - barrierScale γ ^ 2) < Real.sqrt (q ^ 2) :=
          Real.sqrt_lt_sqrt (by nlinarith) hsub
      _ = q := Real.sqrt_sq hq0.le
  linarith

lemma polarRadialFactor_pos {γ q : ℝ} (hγ : 0 < γ) (hq : barrierScale γ < q) (θ : ℝ) :
    0 < q / 2 + polarRadius γ q * Real.cos θ := by
  have hR := polarRadius_pos hγ hq
  have hlt := polarRadius_lt_half hγ hq
  have hcos := Real.neg_one_le_cos θ
  nlinarith

lemma hasDerivAt_polarRadius {γ q : ℝ} (hγ : 0 < γ) (hq : barrierScale γ < q) :
    HasDerivAt (polarRadius γ) (q / (4 * polarRadius γ q)) q := by
  have hc := barrierScale_pos hγ
  have hsub : q ^ 2 - barrierScale γ ^ 2 ≠ 0 := by nlinarith
  have hR := (polarRadius_pos hγ hq).ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - barrierScale γ ^ 2) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).sub_const (barrierScale γ ^ 2)
  convert (h1.sqrt hsub).div_const (2 : ℝ) using 1
  · funext x; exact polarRadius_def γ x
  · rw [polarRadius_def]; field_simp [hR]; norm_num

lemma contDiffAt_polarRadius {γ q : ℝ} (hγ : 0 < γ) (hq : barrierScale γ < q) :
    ContDiffAt ℝ ⊤ (polarRadius γ) q := by
  have hc := barrierScale_pos hγ
  have hsub : q ^ 2 - barrierScale γ ^ 2 ≠ 0 := by nlinarith
  exact (((contDiff_id.pow 2).sub contDiff_const).contDiffAt.sqrt hsub).div_const (2 : ℝ)

/-- Non-canonical polar-type coordinate map $(r, \theta, s, \alpha) \mapsto (X, Y, P_X, P_Y)$
parameterizing each invariant quadrant $(\sigma_1, \sigma_2) \in \{\pm 1\}^2$. -/
def polarCoord (γ σ₁ σ₂ r θ s α : ℝ) : PhaseSpace :=
  mkPhase
    (σ₁ * Real.sqrt (r / 2 + polarRadius γ r * Real.cos θ))
    (σ₂ * Real.sqrt (s / 2 + polarRadius γ s * Real.cos (θ + α)))
    (-(Real.sqrt 2 * polarRadius γ r * Real.sin θ) /
      (σ₁ * Real.sqrt (r / 2 + polarRadius γ r * Real.cos θ)))
    (-(Real.sqrt 2 * polarRadius γ s * Real.sin (θ + α)) /
      (σ₂ * Real.sqrt (s / 2 + polarRadius γ s * Real.cos (θ + α))))

@[simp] lemma posX_polarCoord (γ σ₁ σ₂ r θ s α : ℝ) :
    posX (polarCoord γ σ₁ σ₂ r θ s α) =
      σ₁ * Real.sqrt (r / 2 + polarRadius γ r * Real.cos θ) := by simp [polarCoord]

@[simp] lemma posY_polarCoord (γ σ₁ σ₂ r θ s α : ℝ) :
    posY (polarCoord γ σ₁ σ₂ r θ s α) =
      σ₂ * Real.sqrt (s / 2 + polarRadius γ s * Real.cos (θ + α)) := by simp [polarCoord]

@[simp] lemma momX_polarCoord (γ σ₁ σ₂ r θ s α : ℝ) :
    momX (polarCoord γ σ₁ σ₂ r θ s α) =
      -(Real.sqrt 2 * polarRadius γ r * Real.sin θ) /
        (σ₁ * Real.sqrt (r / 2 + polarRadius γ r * Real.cos θ)) := by simp [polarCoord]

@[simp] lemma momY_polarCoord (γ σ₁ σ₂ r θ s α : ℝ) :
    momY (polarCoord γ σ₁ σ₂ r θ s α) =
      -(Real.sqrt 2 * polarRadius γ s * Real.sin (θ + α)) /
        (σ₂ * Real.sqrt (s / 2 + polarRadius γ s * Real.cos (θ + α))) := by simp [polarCoord]

/-- Dimensionless quartically deformed TTW Hamiltonian expressed in polar coordinates
$(r, \theta, s, \alpha)$ with coupling $\kappa = \varepsilon a$. -/
def polarHamiltonian (γ ε a r θ s α : ℝ) : ℝ :=
  r + s + ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
    (s / 2 + polarRadius γ s * Real.cos (θ + α))

lemma polarHamiltonian_def (γ ε a r θ s α : ℝ) :
    polarHamiltonian γ ε a r θ s α =
      r + s + ε * a * (r / 2 + polarRadius γ r * Real.cos θ) *
        (s / 2 + polarRadius γ s * Real.cos (θ + α)) := rfl

/-- For $\gamma > 0$, $\sigma_1^2 = \sigma_2^2 = 1$, and $r, s > 2\sqrt{\gamma}$, `polarCoord`
lands in the open quadrant `quadrant σ₁ σ₂`. -/
theorem polarCoord_mem_quadrant {γ σ₁ σ₂ r θ s α : ℝ} (hγ : 0 < γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (hr : barrierScale γ < r) (hs : barrierScale γ < s) :
    polarCoord γ σ₁ σ₂ r θ s α ∈ quadrant σ₁ σ₂ := by
  rw [mem_quadrant, posX_polarCoord, posY_polarCoord]
  have hAr := polarRadialFactor_pos hγ hr θ
  have hAs := polarRadialFactor_pos hγ hs (θ + α)
  refine ⟨?_, ?_⟩
  · have h1 : σ₁ * (σ₁ * Real.sqrt (r / 2 + polarRadius γ r * Real.cos θ)) =
        Real.sqrt (r / 2 + polarRadius γ r * Real.cos θ) := by
      calc σ₁ * (σ₁ * Real.sqrt _) = σ₁ ^ 2 * Real.sqrt _ := by ring
        _ = Real.sqrt _ := by rw [hσ₁, one_mul]
    rw [h1]; exact Real.sqrt_pos.mpr hAr
  · have h2 : σ₂ * (σ₂ * Real.sqrt (s / 2 + polarRadius γ s * Real.cos (θ + α))) =
        Real.sqrt (s / 2 + polarRadius γ s * Real.cos (θ + α)) := by
      calc σ₂ * (σ₂ * Real.sqrt _) = σ₂ ^ 2 * Real.sqrt _ := by ring
        _ = Real.sqrt _ := by rw [hσ₂, one_mul]
    rw [h2]; exact Real.sqrt_pos.mpr hAs

private lemma oneDim_polar_energy {γ σ q φ : ℝ} (hγ : 0 < γ) (hσ : σ ^ 2 = 1)
    (hq : barrierScale γ < q) :
    let A := q / 2 + polarRadius γ q * Real.cos φ
    let X := σ * Real.sqrt A
    let P := -(Real.sqrt 2 * polarRadius γ q * Real.sin φ) / X
    P ^ 2 / 2 + X ^ 2 + γ / X ^ 2 = q := by
  intro A X P
  have hA : 0 < A := polarRadialFactor_pos hγ hq φ
  have hX2 : X ^ 2 = A := by dsimp [X]; rw [mul_pow, hσ, one_mul, Real.sq_sqrt hA.le]
  have hP2 : P ^ 2 = 2 * polarRadius γ q ^ 2 * Real.sin φ ^ 2 / A := by
    dsimp [P]; rw [div_pow, hX2]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc (-(Real.sqrt 2 * polarRadius γ q * Real.sin φ)) ^ 2 / A =
          (Real.sqrt 2) ^ 2 * polarRadius γ q ^ 2 * Real.sin φ ^ 2 / A := by ring
      _ = 2 * polarRadius γ q ^ 2 * Real.sin φ ^ 2 / A := by rw [h2]
  have hR2 := polarRadius_sq hγ hq
  have htrig := Real.sin_sq_add_cos_sq φ
  change P ^ 2 / 2 + X ^ 2 + γ / X ^ 2 = q
  rw [hP2, hX2]; field_simp [hA.ne']; dsimp [A]
  linear_combination polarRadius γ q ^ 2 * htrig + hR2

/-- Pullback of `ttwHamiltonian γ (ε * a)` along `polarCoord`. -/
theorem ttwHamiltonian_polarCoord {γ ε a σ₁ σ₂ r θ s α : ℝ} (hγ : 0 < γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (hr : barrierScale γ < r) (hs : barrierScale γ < s) :
    ttwHamiltonian γ (ε * a) (polarCoord γ σ₁ σ₂ r θ s α) =
      polarHamiltonian γ ε a r θ s α := by
  have h1 := oneDim_polar_energy (φ := θ) hγ hσ₁ hr
  have h2 := oneDim_polar_energy (φ := θ + α) hγ hσ₂ hs
  have hX2 : posX (polarCoord γ σ₁ σ₂ r θ s α) ^ 2 = r / 2 + polarRadius γ r * Real.cos θ := by
    rw [posX_polarCoord, mul_pow, hσ₁, one_mul,
      Real.sq_sqrt (polarRadialFactor_pos hγ hr θ).le]
  have hY2 : posY (polarCoord γ σ₁ σ₂ r θ s α) ^ 2 =
      s / 2 + polarRadius γ s * Real.cos (θ + α) := by
    rw [posY_polarCoord, mul_pow, hσ₂, one_mul,
      Real.sq_sqrt (polarRadialFactor_pos hγ hs (θ + α)).le]
  rw [ttwHamiltonian_def, polarHamiltonian_def]
  simp only [posX_polarCoord, posY_polarCoord, momX_polarCoord, momY_polarCoord] at h1 h2 hX2 hY2 ⊢
  rw [hX2] at h1 ⊢
  rw [hY2] at h2 ⊢
  linear_combination h1 + h2

/-- Coordinatewise representation of `polarCoord` on `Fin 4 → ℝ` for Jacobian analysis. -/
def polarCoordVec (γ σ₁ σ₂ : ℝ) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let z := polarCoord γ σ₁ σ₂ (w 0) (w 1) (w 2) (w 3)
  ![posX z, posY z, momX z, momY z]

private lemma contDiffAt_polarCoord_components {γ σ₁ σ₂ : ℝ} (hγ : 0 < γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) {w : Fin 4 → ℝ}
    (hw : barrierScale γ < w 0 ∧ barrierScale γ < w 2) :
    ContDiffAt ℝ ⊤ (fun u : Fin 4 → ℝ ↦ posX (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3))) w ∧
    ContDiffAt ℝ ⊤ (fun u : Fin 4 → ℝ ↦ posY (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3))) w ∧
    ContDiffAt ℝ ⊤ (fun u : Fin 4 → ℝ ↦ momX (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3))) w ∧
    ContDiffAt ℝ ⊤ (fun u : Fin 4 → ℝ ↦ momY (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3))) w := by
  have hu0 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ u 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff
  have hu1 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ u 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff
  have hu2 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ u 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff
  have hu3 : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ u 3) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff
  have hRr := (contDiffAt_polarRadius hγ hw.1).comp w hu0.contDiffAt
  have hRs := (contDiffAt_polarRadius hγ hw.2).comp w hu2.contDiffAt
  have hAr := (hu0.contDiffAt.div_const 2).add
    (hRr.mul (Real.contDiff_cos.contDiffAt.comp w hu1.contDiffAt))
  have hAs := (hu2.contDiffAt.div_const 2).add
    (hRs.mul (Real.contDiff_cos.contDiffAt.comp w (hu1.add hu3).contDiffAt))
  have hX : ContDiffAt ℝ ⊤
      (fun u : Fin 4 → ℝ ↦ posX (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3))) w := by
    simpa [posX_polarCoord] using
      contDiffAt_const.mul (hAr.sqrt (polarRadialFactor_pos hγ hw.1 (w 1)).ne')
  have hY : ContDiffAt ℝ ⊤
      (fun u : Fin 4 → ℝ ↦ posY (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3))) w := by
    simpa [posY_polarCoord] using
      contDiffAt_const.mul (hAs.sqrt (polarRadialFactor_pos hγ hw.2 (w 1 + w 3)).ne')
  have hσ₁_ne : σ₁ ≠ 0 := by intro h0; rw [h0] at hσ₁; norm_num at hσ₁
  have hσ₂_ne : σ₂ ≠ 0 := by intro h0; rw [h0] at hσ₂; norm_num at hσ₂
  have hX_ne : posX (polarCoord γ σ₁ σ₂ (w 0) (w 1) (w 2) (w 3)) ≠ 0 := by
    rw [posX_polarCoord]
    exact mul_ne_zero hσ₁_ne (Real.sqrt_pos.mpr (polarRadialFactor_pos hγ hw.1 (w 1))).ne'
  have hY_ne : posY (polarCoord γ σ₁ σ₂ (w 0) (w 1) (w 2) (w 3)) ≠ 0 := by
    rw [posY_polarCoord]
    exact mul_ne_zero hσ₂_ne (Real.sqrt_pos.mpr (polarRadialFactor_pos hγ hw.2 (w 1 + w 3))).ne'
  have hPX : ContDiffAt ℝ ⊤
      (fun u : Fin 4 → ℝ ↦ momX (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3))) w := by
    have hnum := (((contDiffAt_const (c := Real.sqrt 2)).mul hRr).mul
      (Real.contDiff_sin.contDiffAt.comp w hu1.contDiffAt)).neg
    refine (hnum.div hX hX_ne).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [momX_polarCoord, posX_polarCoord]
  have hPY : ContDiffAt ℝ ⊤
      (fun u : Fin 4 → ℝ ↦ momY (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3))) w := by
    have hnum := (((contDiffAt_const (c := Real.sqrt 2)).mul hRs).mul
      (Real.contDiff_sin.contDiffAt.comp w (hu1.add hu3).contDiffAt)).neg
    refine (hnum.div hY hY_ne).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [momY_polarCoord, posY_polarCoord]
  exact ⟨hX, hY, hPX, hPY⟩

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `polarCoord` on
`{w : Fin 4 → ℝ | barrierScale γ < w 0 ∧ barrierScale γ < w 2}`. -/
theorem contDiffOn_polarCoord {γ σ₁ σ₂ : ℝ} (hγ : 0 < γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) :
    ContDiffOn ℝ ⊤ (fun w : Fin 4 → ℝ ↦ polarCoord γ σ₁ σ₂ (w 0) (w 1) (w 2) (w 3))
      {w : Fin 4 → ℝ | barrierScale γ < w 0 ∧ barrierScale γ < w 2} := by
  intro w hw
  obtain ⟨hX, hY, hPX, hPY⟩ := contDiffAt_polarCoord_components hγ hσ₁ hσ₂ hw
  have hlin : ∀ a b : ℝ, a • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
      b • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[a, b] := fun a b ↦ by
    ext i; fin_cases i <;> simp
  have hpos : ContDiffAt ℝ ⊤
      (fun u : Fin 4 → ℝ ↦ !₂[posX (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3)),
        posY (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3))]) w := by
    convert (hX.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      (hY.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) using 1
    funext u; exact (hlin _ _).symm
  have hmom : ContDiffAt ℝ ⊤
      (fun u : Fin 4 → ℝ ↦ !₂[momX (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3)),
        momY (polarCoord γ σ₁ σ₂ (u 0) (u 1) (u 2) (u 3))]) w := by
    convert (hPX.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      (hPY.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) using 1
    funext u; exact (hlin _ _).symm
  exact (hpos.prodMk hmom).contDiffWithinAt

private lemma polar1D_jac_det {γ σ q φ : ℝ} (hγ : 0 < γ) (hσ : σ ^ 2 = 1)
    (hq : barrierScale γ < q) :
    let R := polarRadius γ q
    let A := q / 2 + R * Real.cos φ
    let X := σ * Real.sqrt A
    let dXq := σ * (1 / (2 * Real.sqrt A)) * (1 / 2 + (q / (4 * R)) * Real.cos φ)
    let dXφ := σ * (1 / (2 * Real.sqrt A)) * (-R * Real.sin φ)
    let dPq := -(Real.sqrt 2 * (q / (4 * R)) * Real.sin φ) / X +
      (Real.sqrt 2 * R * Real.sin φ) / X ^ 2 * dXq
    let dPφ := -(Real.sqrt 2 * R * Real.cos φ) / X +
      (Real.sqrt 2 * R * Real.sin φ) / X ^ 2 * dXφ
    dXq * dPφ - dXφ * dPq = -1 / (2 * Real.sqrt 2) := by
  intro R A X dXq dXφ dPq dPφ
  have hR := polarRadius_pos hγ hq; have hA : 0 < A := polarRadialFactor_pos hγ hq φ
  have hσ_ne : σ ≠ 0 := by intro h0; rw [h0] at hσ; norm_num at hσ
  have hrtA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htrig := Real.sin_sq_add_cos_sq φ
  dsimp only [dXq, dXφ, dPq, dPφ, X, R]
  field_simp [hR.ne', hσ_ne, hrtA_ne, hrt2_ne]
  ring_nf
  have hsqA4 : Real.sqrt A ^ 4 = A ^ 2 := by linear_combination (Real.sqrt A ^ 2 + A) * hsqA
  have hsin : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by linarith [htrig]
  rw [hsqA4, hsqA, hrt2, hsin]
  dsimp [A]
  ring

/-- Exact Jacobian determinant `-1 / 8` of `polarCoordVec γ σ₁ σ₂` on `{w | c < w 0 ∧ c < w 2}`. -/
theorem fderiv_polarCoordVec_det {γ σ₁ σ₂ : ℝ} (hγ : 0 < γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) {w : Fin 4 → ℝ}
    (hw : barrierScale γ < w 0 ∧ barrierScale γ < w 2) :
    (fderiv ℝ (polarCoordVec γ σ₁ σ₂) w).det = -1 / 8 := by
  set r := w 0; set θ := w 1; set s := w 2; set α := w 3
  set Rr := polarRadius γ r; set Rs := polarRadius γ s
  set Ar := r / 2 + Rr * Real.cos θ; set As := s / 2 + Rs * Real.cos (θ + α)
  set X := σ₁ * Real.sqrt Ar; set Y := σ₂ * Real.sqrt As
  have hAr_pos : 0 < Ar := polarRadialFactor_pos hγ hw.1 θ
  have hAs_pos : 0 < As := polarRadialFactor_pos hγ hw.2 (θ + α)
  have hX2 : X ^ 2 = Ar := by dsimp [X]; rw [mul_pow, hσ₁, one_mul, Real.sq_sqrt hAr_pos.le]
  have hY2 : Y ^ 2 = As := by dsimp [Y]; rw [mul_pow, hσ₂, one_mul, Real.sq_sqrt hAs_pos.le]
  have hX_ne : X ≠ 0 := by intro h0; rw [h0] at hX2; linarith
  have hY_ne : Y ≠ 0 := by intro h0; rw [h0] at hY2; linarith
  have hd0 : HasFDerivAt (fun u : Fin 4 → ℝ ↦ u 0) (ContinuousLinearMap.proj 0) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt
  have hd1 : HasFDerivAt (fun u : Fin 4 → ℝ ↦ u 1) (ContinuousLinearMap.proj 1) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).hasFDerivAt
  have hd2 : HasFDerivAt (fun u : Fin 4 → ℝ ↦ u 2) (ContinuousLinearMap.proj 2) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).hasFDerivAt
  have hd3 : HasFDerivAt (fun u : Fin 4 → ℝ ↦ u 3) (ContinuousLinearMap.proj 3) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).hasFDerivAt
  have hdRr := (hasDerivAt_polarRadius hγ hw.1).comp_hasFDerivAt w hd0
  have hdRs := (hasDerivAt_polarRadius hγ hw.2).comp_hasFDerivAt w hd2
  have hdcos1 := (Real.hasDerivAt_cos θ).comp_hasFDerivAt w hd1
  have hdcos2 := (Real.hasDerivAt_cos (θ + α)).comp_hasFDerivAt w (hd1.add hd3)
  have hdsin1 := (Real.hasDerivAt_sin θ).comp_hasFDerivAt w hd1
  have hdsin2 := (Real.hasDerivAt_sin (θ + α)).comp_hasFDerivAt w (hd1.add hd3)
  have hdAr := (hd0.mul_const (2 : ℝ)⁻¹).add (hdRr.mul hdcos1)
  have hdAs := (hd2.mul_const (2 : ℝ)⁻¹).add (hdRs.mul hdcos2)
  have hdX := (hdAr.sqrt hAr_pos.ne').const_smul σ₁
  have hdY := (hdAs.sqrt hAs_pos.ne').const_smul σ₂
  have hdNumX := ((hdRr.const_mul (Real.sqrt 2)).mul hdsin1).neg
  have hdNumY := ((hdRs.const_mul (Real.sqrt 2)).mul hdsin2).neg
  have hdPX := hdNumX.mul ((hasDerivAt_inv hX_ne).comp_hasFDerivAt w hdX)
  have hdPY := hdNumY.mul ((hasDerivAt_inv hY_ne).comp_hasFDerivAt w hdY)
  set dXr := σ₁ * (1 / (2 * Real.sqrt Ar)) * (1 / 2 + (r / (4 * Rr)) * Real.cos θ)
  set dXθ := σ₁ * (1 / (2 * Real.sqrt Ar)) * (-Rr * Real.sin θ)
  set dYs := σ₂ * (1 / (2 * Real.sqrt As)) * (1 / 2 + (s / (4 * Rs)) * Real.cos (θ + α))
  set dYα := σ₂ * (1 / (2 * Real.sqrt As)) * (-Rs * Real.sin (θ + α))
  set dPXr := -(Real.sqrt 2 * (r / (4 * Rr)) * Real.sin θ) / X +
    (Real.sqrt 2 * Rr * Real.sin θ) / X ^ 2 * dXr
  set dPXθ := -(Real.sqrt 2 * Rr * Real.cos θ) / X +
    (Real.sqrt 2 * Rr * Real.sin θ) / X ^ 2 * dXθ
  set dPYs := -(Real.sqrt 2 * (s / (4 * Rs)) * Real.sin (θ + α)) / Y +
    (Real.sqrt 2 * Rs * Real.sin (θ + α)) / Y ^ 2 * dYs
  set dPYα := -(Real.sqrt 2 * Rs * Real.cos (θ + α)) / Y +
    (Real.sqrt 2 * Rs * Real.sin (θ + α)) / Y ^ 2 * dYα
  let p0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
  let p1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1
  let p2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2
  let p3 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3
  have hdX' : HasFDerivAt (fun u : Fin 4 → ℝ ↦ polarCoordVec γ σ₁ σ₂ u 0)
      (dXr • p0 + dXθ • p1) w := by
    refine hdX.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    dsimp only [p0, p1, dXr, dXθ, r, θ, Ar, Rr]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply,
      div_eq_mul_inv, smul_eq_mul]
    ring
  have hdY' : HasFDerivAt (fun u : Fin 4 → ℝ ↦ polarCoordVec γ σ₁ σ₂ u 1)
      (dYs • p2 + dYα • (p1 + p3)) w := by
    refine hdY.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    dsimp only [p1, p2, p3, dYs, dYα, s, θ, α, As, Rs]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.mul_apply, Pi.add_apply,
      Function.comp_apply, div_eq_mul_inv, smul_eq_mul]
    ring
  have hdPX' : HasFDerivAt (fun u : Fin 4 → ℝ ↦ polarCoordVec γ σ₁ σ₂ u 2)
      (dPXr • p0 + dPXθ • p1) w := by
    refine (hdPX.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ ?_)
    · dsimp only [polarCoordVec]
      simp only [momX_polarCoord, Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
        Function.comp_apply, smul_eq_mul, div_eq_mul_inv]
      have harg : u 0 * 2⁻¹ + polarRadius γ (u 0) * Real.cos (u 1) =
          u 0 * (1 / 2) + polarRadius γ (u 0) * Real.cos (u 1) := by ring
      rw [harg]
      rfl
    · dsimp only [p0, p1, dPXr, dPXθ, dXr, dXθ, X, r, θ, Ar, Rr]
      simp only [add_apply, smul_apply,
        neg_apply, ContinuousLinearMap.proj_apply,
        Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, Function.comp_apply,
        div_eq_mul_inv, smul_eq_mul]
      ring
  have hdPY' : HasFDerivAt (fun u : Fin 4 → ℝ ↦ polarCoordVec γ σ₁ σ₂ u 3)
      (dPYs • p2 + dPYα • (p1 + p3)) w := by
    refine (hdPY.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun u ↦ ?_)
    · dsimp only [polarCoordVec]
      simp only [momY_polarCoord, Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply,
        Function.comp_apply, smul_eq_mul, div_eq_mul_inv]
      have harg : u 2 * 2⁻¹ + polarRadius γ (u 2) * Real.cos (u 1 + u 3) =
          u 2 * (1 / 2) + polarRadius γ (u 2) * Real.cos (u 1 + u 3) := by ring
      rw [harg]
      rfl
    · dsimp only [p1, p2, p3, dPYs, dPYα, dYs, dYα, Y, s, θ, α, As, Rs]
      simp only [add_apply, smul_apply,
        neg_apply, ContinuousLinearMap.proj_apply,
        Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, Function.comp_apply,
        div_eq_mul_inv, smul_eq_mul]
      ring
  have hpi : HasFDerivAt (polarCoordVec γ σ₁ σ₂)
      (ContinuousLinearMap.pi
        ![dXr • p0 + dXθ • p1,
          dYs • p2 + dYα • (p1 + p3),
          dPXr • p0 + dPXθ • p1,
          dPYs • p2 + dPYα • (p1 + p3)]) w :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hdX'
      · exact hdY'
      · exact hdPX'
      · exact hdPY'
  rw [hpi.fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_four]
  simp only [p0, p1, p2, p3, LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.pi_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    smul_apply, add_apply, ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  norm_num
  have hdet1 : dXr * dPXθ - dXθ * dPXr = -1 / (2 * Real.sqrt 2) := polar1D_jac_det hγ hσ₁ hw.1
  have hdet2 : dYs * dPYα - dYα * dPYs = -1 / (2 * Real.sqrt 2) := polar1D_jac_det hγ hσ₂ hw.2
  calc dXr * (-(dYs * (dPXθ * dPYα)) + dYα * (dPXθ * dPYs)) -
        dXθ * (-(dYs * (dPXr * dPYα)) + dYα * (dPXr * dPYs))
    _ = -((dXr * dPXθ - dXθ * dPXr) * (dYs * dPYα - dYα * dPYs)) := by ring
    _ = -((-1 / (2 * Real.sqrt 2)) * (-1 / (2 * Real.sqrt 2))) := by rw [hdet1, hdet2]
    _ = -(1 / 8) := by
      have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; rw [hrt2]; norm_num

/-- Nonvanishing of the Jacobian determinant of `polarCoordVec γ σ₁ σ₂`. -/
theorem fderiv_polarCoordVec_det_ne_zero {γ σ₁ σ₂ : ℝ} (hγ : 0 < γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) {w : Fin 4 → ℝ}
    (hw : barrierScale γ < w 0 ∧ barrierScale γ < w 2) :
    (fderiv ℝ (polarCoordVec γ σ₁ σ₂) w).det ≠ 0 := by
  rw [fderiv_polarCoordVec_det hγ hσ₁ hσ₂ hw]; norm_num

/-! ### 2. Exact differential equations in `(r, θ, s, α)` -/

/-- Exact right-hand side $(\dot{r}, \dot{\theta}, \dot{s}, \dot{\alpha})$ of the TTW Hamiltonian
flow with coupling $\kappa = \varepsilon a$ in the polar coordinates $(r, \theta, s, \alpha)$. -/
def polarRhs (γ ε a r θ s α : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (2 * Real.sqrt 2 * ε * a * polarRadius γ r * Real.sin θ *
      (s / 2 + polarRadius γ s * Real.cos (θ + α)),
    2 * Real.sqrt 2 + Real.sqrt 2 * ε * a * (s / 2 + polarRadius γ s * Real.cos (θ + α)) *
      (1 + r / (2 * polarRadius γ r) * Real.cos θ),
    2 * Real.sqrt 2 * ε * a * polarRadius γ s * Real.sin (θ + α) *
      (r / 2 + polarRadius γ r * Real.cos θ),
    Real.sqrt 2 * ε * a *
      ((r / 2 + polarRadius γ r * Real.cos θ) *
          (1 + s / (2 * polarRadius γ s) * Real.cos (θ + α)) -
        (s / 2 + polarRadius γ s * Real.cos (θ + α)) *
          (1 + r / (2 * polarRadius γ r) * Real.cos θ)))

lemma polarRhs_def (γ ε a r θ s α : ℝ) :
    polarRhs γ ε a r θ s α =
      (2 * Real.sqrt 2 * ε * a * polarRadius γ r * Real.sin θ *
          (s / 2 + polarRadius γ s * Real.cos (θ + α)),
        2 * Real.sqrt 2 + Real.sqrt 2 * ε * a * (s / 2 + polarRadius γ s * Real.cos (θ + α)) *
          (1 + r / (2 * polarRadius γ r) * Real.cos θ),
        2 * Real.sqrt 2 * ε * a * polarRadius γ s * Real.sin (θ + α) *
          (r / 2 + polarRadius γ r * Real.cos θ),
        Real.sqrt 2 * ε * a *
          ((r / 2 + polarRadius γ r * Real.cos θ) *
              (1 + s / (2 * polarRadius γ s) * Real.cos (θ + α)) -
            (s / 2 + polarRadius γ s * Real.cos (θ + α)) *
              (1 + r / (2 * polarRadius γ r) * Real.cos θ))) := rfl

private def polar1DCoord (γ σ : ℝ) (q φ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  σ * Real.sqrt (q τ / 2 + polarRadius γ (q τ) * Real.cos (φ τ))

private def polar1DMom (γ σ : ℝ) (q φ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -(Real.sqrt 2 * polarRadius γ (q τ) * Real.sin (φ τ)) / polar1DCoord γ σ q φ τ

private lemma hasDerivAt_polarCoord1D {γ ε a σ B t : ℝ} {q φ : ℝ → ℝ}
    (hγ : 0 < γ) (hσ : σ ^ 2 = 1) (hq : barrierScale γ < q t)
    (hdq : HasDerivAt q (2 * Real.sqrt 2 * ε * a * polarRadius γ (q t) * Real.sin (φ t) * B) t)
    (hdφ : HasDerivAt φ
      (2 * Real.sqrt 2 + Real.sqrt 2 * ε * a * B *
        (1 + q t / (2 * polarRadius γ (q t)) * Real.cos (φ t))) t) :
    HasDerivAt (polar1DCoord γ σ q φ) (polar1DMom γ σ q φ t) t ∧
      HasDerivAt (polar1DMom γ σ q φ)
        (-2 * polar1DCoord γ σ q φ t + 2 * γ / polar1DCoord γ σ q φ t ^ 3 -
          2 * (ε * a) * polar1DCoord γ σ q φ t * B) t := by
  let A := fun τ ↦ q τ / 2 + polarRadius γ (q τ) * Real.cos (φ τ)
  set R := polarRadius γ (q t); set A₀ := A t; set X₀ := polar1DCoord γ σ q φ t
  have hR := polarRadius_pos hγ hq; have hA₀ : 0 < A₀ := polarRadialFactor_pos hγ hq (φ t)
  have hR_ne : R ≠ 0 := hR.ne'
  have hX₀2 : X₀ ^ 2 = A₀ := by
    dsimp [X₀, polar1DCoord, A₀, A]; rw [mul_pow, hσ, one_mul, Real.sq_sqrt hA₀.le]
  have hX₀_ne : X₀ ≠ 0 := by intro h0; rw [h0] at hX₀2; linarith
  have hdR := (hasDerivAt_polarRadius hγ hq).comp t hdq
  have hdcos := (Real.hasDerivAt_cos (φ t)).comp t hdφ
  have hdsin := (Real.hasDerivAt_sin (φ t)).comp t hdφ
  have hdA_val : (2 * Real.sqrt 2 * ε * a * R * Real.sin (φ t) * B) / 2 +
      ((q t / (4 * R) * (2 * Real.sqrt 2 * ε * a * R * Real.sin (φ t) * B)) * Real.cos (φ t) +
        R * (-Real.sin (φ t) * (2 * Real.sqrt 2 + Real.sqrt 2 * ε * a * B *
          (1 + q t / (2 * R) * Real.cos (φ t))))) =
      -2 * Real.sqrt 2 * R * Real.sin (φ t) := by field_simp [hR_ne]; ring
  have hdA : HasDerivAt A (-2 * Real.sqrt 2 * R * Real.sin (φ t)) t := by
    refine ((hdq.div_const 2).add (hdR.mul hdcos)).congr_deriv ?_
    dsimp only [Pi.mul_apply, Pi.neg_apply, Function.comp_apply]
    exact hdA_val
  have hdX : HasDerivAt (polar1DCoord γ σ q φ) (polar1DMom γ σ q φ t) t := by
    refine ((hdA.sqrt hA₀.ne').const_smul σ).congr_deriv ?_
    dsimp only [polar1DMom, Pi.smul_apply, smul_eq_mul]
    have hrtA_ne : Real.sqrt A₀ ≠ 0 := (Real.sqrt_pos.mpr hA₀).ne'
    have hP_eq : -(Real.sqrt 2 * polarRadius γ (q t) * Real.sin (φ t)) / polar1DCoord γ σ q φ t =
        -(Real.sqrt 2 * R * Real.sin (φ t)) / X₀ := rfl
    have hA_eq : A t = A₀ := rfl
    rw [hP_eq, hA_eq]
    field_simp [hrtA_ne, hX₀_ne]
    rw [show X₀ = σ * Real.sqrt A₀ from rfl]
    ring_nf
    rw [hσ]
    ring
  refine ⟨hdX, ?_⟩
  have hdNum := ((hdR.const_mul (Real.sqrt 2)).mul hdsin).neg
  refine (hdNum.div hdX hX₀_ne).congr_deriv ?_
  dsimp only [polar1DMom, Pi.mul_apply, Pi.neg_apply, Function.comp_apply]
  have hR_eq2 : polarRadius γ (q t) = R := rfl
  have hX_eq : polar1DCoord γ σ q φ t = X₀ := rfl
  rw [hR_eq2, hX_eq]
  have hR2 : R ^ 2 = (q t ^ 2 - 4 * γ) / 4 := polarRadius_sq hγ hq
  have htrig := Real.sin_sq_add_cos_sq (φ t)
  have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hA_def : A₀ = q t / 2 + R * Real.cos (φ t) := rfl
  have hR_ne : R ≠ 0 := hR.ne'
  clear_value X₀ A₀ R
  field_simp [hR_ne, hX₀_ne]
  ring_nf
  have hX₀4 : X₀ ^ 4 = A₀ ^ 2 := by nlinarith [hX₀2]
  have hsin : Real.sin (φ t) ^ 2 = 1 - Real.cos (φ t) ^ 2 := by linarith [htrig]
  rw [hrt2, hX₀4, hX₀2, hsin, hA_def]
  linear_combination (-16 : ℝ) * hR2

private lemma hasDerivAt_mkPhase {X Y PX PY : ℝ → ℝ} {dX dY dPX dPY t : ℝ}
    (hX : HasDerivAt X dX t) (hY : HasDerivAt Y dY t)
    (hPX : HasDerivAt PX dPX t) (hPY : HasDerivAt PY dPY t) :
    HasDerivAt (fun τ ↦ mkPhase (X τ) (Y τ) (PX τ) (PY τ))
      (mkPhase dX dY dPX dPY) t := by
  have hlin : ∀ a b : ℝ, a • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
      b • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = !₂[a, b] := fun a b ↦ by
    ext i; fin_cases i <;> simp
  have h1 : HasDerivAt (fun τ ↦ !₂[X τ, Y τ]) (!₂[dX, dY]) t := by
    convert (hX.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      (hY.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) using 1
    · funext τ; exact (hlin (X τ) (Y τ)).symm
    · exact (hlin dX dY).symm
  have h2 : HasDerivAt (fun τ ↦ !₂[PX τ, PY τ]) (!₂[dPX, dPY]) t := by
    convert (hPX.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
      (hPY.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) using 1
    · funext τ; exact (hlin (PX τ) (PY τ)).symm
    · exact (hlin dPX dPY).symm
  exact h1.prodMk h2

private lemma hasDerivAt_polarCoord_X {γ ε a σ₁ σ₂ t : ℝ} {r θ s α : ℝ → ℝ}
    (hγ : 0 < γ) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (hr : barrierScale γ < r t) (hs : barrierScale γ < s t)
    (hdr : HasDerivAt r (polarRhs γ ε a (r t) (θ t) (s t) (α t)).1 t)
    (hdθ : HasDerivAt θ (polarRhs γ ε a (r t) (θ t) (s t) (α t)).2.1 t) :
    HasDerivAt (polar1DCoord γ σ₁ r θ) (polar1DMom γ σ₁ r θ t) t ∧
      HasDerivAt (polar1DMom γ σ₁ r θ)
        (-2 * posX (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) +
            2 * γ / posX (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) ^ 3 -
          2 * (ε * a) * posX (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) *
            posY (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) ^ 2) t := by
  have hdr' : HasDerivAt r
      (2 * Real.sqrt 2 * ε * a * polarRadius γ (r t) * Real.sin (θ t) *
        (s t / 2 + polarRadius γ (s t) * Real.cos (θ t + α t))) t := by
    simpa only [polarRhs_def] using hdr
  have hdθ' : HasDerivAt θ
      (2 * Real.sqrt 2 + Real.sqrt 2 * ε * a *
        (s t / 2 + polarRadius γ (s t) * Real.cos (θ t + α t)) *
        (1 + r t / (2 * polarRadius γ (r t)) * Real.cos (θ t))) t := by
    simpa only [polarRhs_def] using hdθ
  obtain ⟨hdX, hdPX⟩ := hasDerivAt_polarCoord1D hγ hσ₁ hr hdr' hdθ'
  have hposX : posX (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) =
      polar1DCoord γ σ₁ r θ t := by
    dsimp [polar1DCoord]; rw [posX_polarCoord]
  have hposY2 : posY (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) ^ 2 =
      s t / 2 + polarRadius γ (s t) * Real.cos (θ t + α t) := by
    rw [posY_polarCoord, mul_pow, hσ₂, one_mul,
      Real.sq_sqrt (polarRadialFactor_pos hγ hs (θ t + α t)).le]
  exact ⟨hdX, hdPX.congr_deriv (by rw [hposX, hposY2])⟩

private lemma hasDerivAt_polarCoord_Y {γ ε a σ₁ σ₂ t : ℝ} {r θ s α φ : ℝ → ℝ}
    (hγ : 0 < γ) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (hr : barrierScale γ < r t) (hs : barrierScale γ < s t)
    (hφ : ∀ τ, φ τ = θ τ + α τ)
    (hdθ : HasDerivAt θ (polarRhs γ ε a (r t) (θ t) (s t) (α t)).2.1 t)
    (hds : HasDerivAt s (polarRhs γ ε a (r t) (θ t) (s t) (α t)).2.2.1 t)
    (hdα : HasDerivAt α (polarRhs γ ε a (r t) (θ t) (s t) (α t)).2.2.2 t) :
    HasDerivAt (polar1DCoord γ σ₂ s φ) (polar1DMom γ σ₂ s φ t) t ∧
      HasDerivAt (polar1DMom γ σ₂ s φ)
        (-2 * posY (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) +
            2 * γ / posY (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) ^ 3 -
          2 * (ε * a) * posX (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) ^ 2 *
            posY (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t))) t := by
  have hφ_eq : φ = fun τ ↦ θ τ + α τ := funext hφ
  have hdφ : HasDerivAt φ
      (2 * Real.sqrt 2 + Real.sqrt 2 * ε * a * (r t / 2 + polarRadius γ (r t) * Real.cos (θ t)) *
        (1 + s t / (2 * polarRadius γ (s t)) * Real.cos (φ t))) t := by
    rw [hφ_eq]; dsimp only
    refine (hdθ.add hdα).congr_deriv ?_; simp only [polarRhs_def]; ring
  have hds' : HasDerivAt s
      (2 * Real.sqrt 2 * ε * a * polarRadius γ (s t) * Real.sin (φ t) *
        (r t / 2 + polarRadius γ (r t) * Real.cos (θ t))) t := by
    rw [hφ t]; simpa only [polarRhs_def] using hds
  obtain ⟨hdY, hdPY⟩ := hasDerivAt_polarCoord1D hγ hσ₂ hs hds' hdφ
  have hposY : posY (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) =
      polar1DCoord γ σ₂ s φ t := by
    dsimp [polar1DCoord]; rw [posY_polarCoord, hφ t]
  have hposX2 : posX (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) ^ 2 =
      r t / 2 + polarRadius γ (r t) * Real.cos (θ t) := by
    rw [posX_polarCoord, mul_pow, hσ₁, one_mul,
      Real.sq_sqrt (polarRadialFactor_pos hγ hr (θ t)).le]
  refine ⟨hdY, hdPY.congr_deriv ?_⟩
  rw [hposY, hposX2]; ring

/-- Any differentiable curve $t \mapsto (r(t), \theta(t), s(t), \alpha(t))$ solving `polarRhs`
pulls back via `polarCoord` to a solution of Hamilton's equations for `ttwHamiltonian γ (ε * a)`. -/
theorem hasDerivAt_polarCoord_of_polarRhs {γ ε a σ₁ σ₂ t : ℝ} {r θ s α : ℝ → ℝ}
    (hγ : 0 < γ) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (hr : barrierScale γ < r t) (hs : barrierScale γ < s t)
    (hdr : HasDerivAt r (polarRhs γ ε a (r t) (θ t) (s t) (α t)).1 t)
    (hdθ : HasDerivAt θ (polarRhs γ ε a (r t) (θ t) (s t) (α t)).2.1 t)
    (hds : HasDerivAt s (polarRhs γ ε a (r t) (θ t) (s t) (α t)).2.2.1 t)
    (hdα : HasDerivAt α (polarRhs γ ε a (r t) (θ t) (s t) (α t)).2.2.2 t) :
    HasDerivAt (fun τ ↦ polarCoord γ σ₁ σ₂ (r τ) (θ τ) (s τ) (α τ))
      (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ (ε * a))
        (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t))) t := by
  have hz_mem : polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t) ∈ quadrant σ₁ σ₂ :=
    polarCoord_mem_quadrant hγ hσ₁ hσ₂ hr hs
  rw [symplecticForm_hamiltonianVectorField_ttwHamiltonian γ (ε * a)
    (quadrant_subset_barrierFreeDomain hz_mem)]
  obtain ⟨hdX, hdPX⟩ := hasDerivAt_polarCoord_X (σ₂ := σ₂) hγ hσ₁ hσ₂ hr hs hdr hdθ
  obtain ⟨hdY, hdPY⟩ := hasDerivAt_polarCoord_Y (σ₁ := σ₁) (φ := fun u ↦ θ u + α u)
    hγ hσ₁ hσ₂ hr hs (fun _ ↦ rfl) hdθ hds hdα
  have hfun : (fun τ ↦ polarCoord γ σ₁ σ₂ (r τ) (θ τ) (s τ) (α τ)) =
      fun τ ↦ mkPhase (polar1DCoord γ σ₁ r θ τ) (polar1DCoord γ σ₂ s (fun u ↦ θ u + α u) τ)
        (polar1DMom γ σ₁ r θ τ) (polar1DMom γ σ₂ s (fun u ↦ θ u + α u) τ) := by
    funext τ; apply phaseSpace_ext <;> simp [polar1DCoord, polar1DMom]
  rw [hfun]
  have hmomX : momX (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) =
      polar1DMom γ σ₁ r θ t := by
    dsimp [polar1DMom, polar1DCoord]; rw [momX_polarCoord]
  have hmomY : momY (polarCoord γ σ₁ σ₂ (r t) (θ t) (s t) (α t)) =
      polar1DMom γ σ₂ s (fun u ↦ θ u + α u) t := by
    dsimp [polar1DMom, polar1DCoord]; rw [momY_polarCoord]
  rw [hmomX, hmomY]
  exact hasDerivAt_mkPhase hdX hdY hdPX hdPY

/-! ### 3. First-order resonant averaging and simple zeros -/

/-- First-order fast-angle vector field component $F_{11}(\theta, r, \alpha)$ on $s = h - r$. -/
def firstOrderF11 (γ a h θ r α : ℝ) : ℝ :=
  a * polarRadius γ r * Real.sin θ * ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α))

lemma firstOrderF11_def (γ a h θ r α : ℝ) :
    firstOrderF11 γ a h θ r α =
      a * polarRadius γ r * Real.sin θ *
        ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α)) := rfl

/-- First-order fast-angle vector field component $F_{12}(\theta, r, \alpha)$ on $s = h - r$. -/
def firstOrderF12 (γ a h θ r α : ℝ) : ℝ :=
  (a / 2) *
    ((r / 2 + polarRadius γ r * Real.cos θ) *
        (1 + (h - r) / (2 * polarRadius γ (h - r)) * Real.cos (θ + α)) -
      ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α)) *
        (1 + r / (2 * polarRadius γ r) * Real.cos θ))

lemma firstOrderF12_def (γ a h θ r α : ℝ) :
    firstOrderF12 γ a h θ r α =
      (a / 2) *
        ((r / 2 + polarRadius γ r * Real.cos θ) *
            (1 + (h - r) / (2 * polarRadius γ (h - r)) * Real.cos (θ + α)) -
          ((h - r) / 2 + polarRadius γ (h - r) * Real.cos (θ + α)) *
            (1 + r / (2 * polarRadius γ r) * Real.cos θ)) := rfl

/-- Averaged first-order component $f_{11}(r, \alpha) = \int_0^{2\pi} F_{11}\,d\theta$. -/
def avgF11 (γ a h r α : ℝ) : ℝ :=
  -Real.pi * a * polarRadius γ r * polarRadius γ (h - r) * Real.sin α

/-- Averaged first-order component $f_{12}(r, \alpha) = \int_0^{2\pi} F_{12}\,d\theta$. -/
def avgF12 (γ a h r α : ℝ) : ℝ :=
  (Real.pi * a / 2) *
    ((2 * r - h) +
      ((h - r) * polarRadius γ r / polarRadius γ (h - r) -
        r * polarRadius γ (h - r) / polarRadius γ r) / 2 * Real.cos α)

private lemma integral_sin_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
  simp [integral_sin]

private lemma integral_cos_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  simp [integral_cos]

private lemma integral_sin_mul_cos_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ * Real.cos θ = 0 := by
  simp [integral_sin_mul_cos₁]

private lemma integral_sin_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  rw [integral_sin_sq]
  simp only [Real.sin_zero, zero_mul, Real.sin_two_pi, sub_zero, sub_self]; ring

private lemma integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have h1 : ∀ θ : ℝ, Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := fun θ ↦ by
    linarith [Real.sin_sq_add_cos_sq θ]
  simp_rw [h1]
  have i0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have i1 : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.pow 2).intervalIntegrable (0 : ℝ) (2 * Real.pi)
  rw [intervalIntegral.integral_sub i0 i1, intervalIntegral.integral_const,
    integral_sin_sq_two_pi]
  simp only [smul_eq_mul, sub_zero]; ring

/-- Closed-form evaluation
$\int_0^{2\pi} F_{11}(\theta, r, \alpha)\,d\theta = f_{11}(r, \alpha)$. -/
theorem integral_firstOrderF11 (γ a h r α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), firstOrderF11 γ a h θ r α = avgF11 γ a h r α := by
  set Rr := polarRadius γ r; set Rs := polarRadius γ (h - r)
  have hexp : ∀ θ : ℝ, firstOrderF11 γ a h θ r α =
      (a * Rr * ((h - r) / 2)) * Real.sin θ +
      ((a * Rr * Rs * Real.cos α) * (Real.sin θ * Real.cos θ) -
        (a * Rr * Rs * Real.sin α) * Real.sin θ ^ 2) := by
    intro θ; dsimp [firstOrderF11, Rr, Rs]; rw [Real.cos_add]; ring
  simp_rw [hexp]
  have i1 : IntervalIntegrable Real.sin volume 0 (2 * Real.pi) :=
    Real.continuous_sin.intervalIntegrable (0 : ℝ) (2 * Real.pi)
  have i2 : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ * Real.cos θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable (0 : ℝ) (2 * Real.pi)
  have i3 : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.pow 2).intervalIntegrable (0 : ℝ) (2 * Real.pi)
  rw [intervalIntegral.integral_add (i1.const_mul _) ((i2.const_mul _).sub (i3.const_mul _)),
    intervalIntegral.integral_sub (i2.const_mul _) (i3.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sin_two_pi, integral_sin_mul_cos_two_pi, integral_sin_sq_two_pi]
  dsimp [avgF11, Rr, Rs]; ring

/-- Closed-form evaluation
$\int_0^{2\pi} F_{12}(\theta, r, \alpha)\,d\theta = f_{12}(r, \alpha)$. -/
theorem integral_firstOrderF12 (γ a h r α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), firstOrderF12 γ a h θ r α = avgF12 γ a h r α := by
  set Rr := polarRadius γ r; set Rs := polarRadius γ (h - r)
  set c0 := (a / 4) * (2 * r - h)
  set c1 := (a / 2) * (Rr - (h - r) / 2 * (r / (2 * Rr)) +
    (r / 2) * ((h - r) / (2 * Rs)) * Real.cos α - Rs * Real.cos α)
  set c2 := (a / 2) * (Rs * Real.sin α - (r / 2) * ((h - r) / (2 * Rs)) * Real.sin α)
  set c3 := (a / 2) * (Rr * ((h - r) / (2 * Rs)) * Real.cos α - Rs * (r / (2 * Rr)) * Real.cos α)
  set c4 := (a / 2) * (-Rr * ((h - r) / (2 * Rs)) * Real.sin α + Rs * (r / (2 * Rr)) * Real.sin α)
  have hexp : ∀ θ : ℝ, firstOrderF12 γ a h θ r α =
      c0 + (c1 * Real.cos θ + (c2 * Real.sin θ +
        (c3 * Real.cos θ ^ 2 + c4 * (Real.sin θ * Real.cos θ)))) := by
    intro θ; dsimp [firstOrderF12, c0, c1, c2, c3, c4, Rr, Rs]; rw [Real.cos_add]; ring
  simp_rw [hexp]
  have i0 : IntervalIntegrable (fun _ : ℝ ↦ c0) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have i1 : IntervalIntegrable Real.cos volume 0 (2 * Real.pi) :=
    Real.continuous_cos.intervalIntegrable (0 : ℝ) (2 * Real.pi)
  have i2 : IntervalIntegrable Real.sin volume 0 (2 * Real.pi) :=
    Real.continuous_sin.intervalIntegrable (0 : ℝ) (2 * Real.pi)
  have i3 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.pow 2).intervalIntegrable (0 : ℝ) (2 * Real.pi)
  have i4 : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ * Real.cos θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable (0 : ℝ) (2 * Real.pi)
  rw [intervalIntegral.integral_add i0 ((i1.const_mul _).add ((i2.const_mul _).add
      ((i3.const_mul _).add (i4.const_mul _)))),
    intervalIntegral.integral_add (i1.const_mul _)
      ((i2.const_mul _).add ((i3.const_mul _).add (i4.const_mul _))),
    intervalIntegral.integral_add (i2.const_mul _) ((i3.const_mul _).add (i4.const_mul _)),
    intervalIntegral.integral_add (i3.const_mul _) (i4.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_two_pi, integral_sin_two_pi, integral_cos_sq_two_pi, integral_sin_mul_cos_two_pi]
  simp only [smul_eq_mul, sub_zero]; dsimp [avgF12, c0, c3, Rr, Rs]; ring

/-- Auxiliary strictly concave potential $\widehat{U}(r) = r(h - r) + 2 R(r) R(h - r)$ on
$(c, h - c)$. -/
def avgPotentialU (γ h r : ℝ) : ℝ :=
  r * (h - r) + 2 * polarRadius γ r * polarRadius γ (h - r)

/-- Reduced in-phase branch profile
$D(r) = 2(2r - h) + \frac{(h-r)R(r)}{R(h-r)} - \frac{r R(h-r)}{R(r)}$. -/
def avgBranchD (γ h r : ℝ) : ℝ :=
  2 * (2 * r - h) +
    ((h - r) * polarRadius γ r / polarRadius γ (h - r) -
      r * polarRadius γ (h - r) / polarRadius γ r)

/-- Exact derivative $D'(r) = -2 \widehat{U}''(r)$ on $(c, h - c)$. -/
def avgBranchDDeriv (γ h r : ℝ) : ℝ :=
  4 + r * (h - r) / (2 * polarRadius γ r * polarRadius γ (h - r)) +
    γ * (polarRadius γ r / polarRadius γ (h - r) ^ 3 +
      polarRadius γ (h - r) / polarRadius γ r ^ 3)

lemma hasDerivAt_avgPotentialU {γ h r : ℝ} (hγ : 0 < γ)
    (hr : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ)) :
    HasDerivAt (avgPotentialU γ h) (-avgBranchD γ h r / 2) r := by
  have hr1 := hr.1; have hs1 : barrierScale γ < h - r := by linarith [hr.2]
  have hRr := (polarRadius_pos hγ hr1).ne'; have hRs := (polarRadius_pos hγ hs1).ne'
  have hd1 := (hasDerivAt_id r).mul ((hasDerivAt_id r).const_sub h)
  have hdRr := hasDerivAt_polarRadius hγ hr1
  have hdRs := (hasDerivAt_polarRadius hγ hs1).comp r ((hasDerivAt_id r).const_sub h)
  refine (hd1.add ((hdRr.const_mul 2).mul hdRs)).congr_deriv ?_
  dsimp [avgBranchD]; field_simp [hRr, hRs]; ring

lemma hasDerivAt_avgBranchD {γ h r : ℝ} (hγ : 0 < γ)
    (hr : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ)) :
    HasDerivAt (avgBranchD γ h) (avgBranchDDeriv γ h r) r := by
  have hr1 := hr.1; have hs1 : barrierScale γ < h - r := by linarith [hr.2]
  set Rr := polarRadius γ r; set Rs := polarRadius γ (h - r)
  have hRr := (polarRadius_pos hγ hr1).ne'; have hRs := (polarRadius_pos hγ hs1).ne'
  have hdRr := hasDerivAt_polarRadius hγ hr1
  have hdRs := (hasDerivAt_polarRadius hγ hs1).comp r ((hasDerivAt_id r).const_sub h)
  have hd_lin : HasDerivAt (fun x : ℝ ↦ 2 * (2 * x - h)) 4 r :=
    ((((hasDerivAt_id r).const_mul 2).sub_const h).const_mul 2).congr_deriv (by norm_num)
  have hd_t1 := (((hasDerivAt_id r).const_sub h).mul hdRr).div hdRs hRs
  have hd_t2 := ((hasDerivAt_id r).mul hdRs).div hdRr hRr
  refine (hd_lin.add (hd_t1.sub hd_t2)).congr_deriv ?_
  dsimp only [avgBranchDDeriv, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, id_eq]
  rw [show polarRadius γ r = Rr from rfl, show polarRadius γ (h - r) = Rs from rfl]
  have hRr_pos := polarRadius_pos hγ hr1; have hRs_pos := polarRadius_pos hγ hs1
  have hRr' : Rr ≠ 0 := hRr; have hRs' : Rs ≠ 0 := hRs
  have hRr2 := polarRadius_sq hγ hr1; have hRs2 := polarRadius_sq hγ hs1
  have hden : (4 * Rr ^ 3 * Rs ^ 3 : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hden
  have h1 : (((-1 * Rr + (h - r) * (r / (4 * Rr))) * Rs -
      (h - r) * Rr * ((h - r) / (4 * Rs) * -1)) / Rs ^ 2) * (4 * Rr ^ 3 * Rs ^ 3) =
      (-4 * Rr ^ 4 * Rs ^ 2 + r * (h - r) * Rr ^ 2 * Rs ^ 2 + (h - r) ^ 2 * Rr ^ 4) := by
    field_simp [hRr', hRs']; ring
  have h2 : (((1 * Rs + r * ((h - r) / (4 * Rs) * -1)) * Rr -
      r * Rs * (r / (4 * Rr))) / Rr ^ 2) * (4 * Rr ^ 3 * Rs ^ 3) =
      (4 * Rr ^ 2 * Rs ^ 4 - r * (h - r) * Rr ^ 2 * Rs ^ 2 - r ^ 2 * Rs ^ 4) := by
    field_simp [hRr', hRs']; ring
  have h3 : (4 + r * (h - r) / (2 * Rr * Rs) + γ * (Rr / Rs ^ 3 + Rs / Rr ^ 3)) *
      (4 * Rr ^ 3 * Rs ^ 3) =
      16 * Rr ^ 3 * Rs ^ 3 + 2 * r * (h - r) * Rr ^ 2 * Rs ^ 2 + 4 * γ * (Rr ^ 4 + Rs ^ 4) := by
    field_simp [hRr', hRs']; ring
  calc (4 + (((-1 * Rr + (h - r) * (r / (4 * Rr))) * Rs -
          (h - r) * Rr * ((h - r) / (4 * Rs) * -1)) / Rs ^ 2 -
        ((1 * Rs + r * ((h - r) / (4 * Rs) * -1)) * Rr -
          r * Rs * (r / (4 * Rr))) / Rr ^ 2)) *
      (4 * Rr ^ 3 * Rs ^ 3)
    _ = 16 * Rr ^ 3 * Rs ^ 3 +
        (((-1 * Rr + (h - r) * (r / (4 * Rr))) * Rs -
          (h - r) * Rr * ((h - r) / (4 * Rs) * -1)) / Rs ^ 2) * (4 * Rr ^ 3 * Rs ^ 3) -
        (((1 * Rs + r * ((h - r) / (4 * Rs) * -1)) * Rr -
          r * Rs * (r / (4 * Rr))) / Rr ^ 2) * (4 * Rr ^ 3 * Rs ^ 3) := by ring
    _ = 16 * Rr ^ 3 * Rs ^ 3 +
        (-4 * Rr ^ 4 * Rs ^ 2 + r * (h - r) * Rr ^ 2 * Rs ^ 2 + (h - r) ^ 2 * Rr ^ 4) -
        (4 * Rr ^ 2 * Rs ^ 4 - r * (h - r) * Rr ^ 2 * Rs ^ 2 - r ^ 2 * Rs ^ 4) := by rw [h1, h2]
    _ = 16 * Rr ^ 3 * Rs ^ 3 + 2 * r * (h - r) * Rr ^ 2 * Rs ^ 2 + 4 * γ * (Rr ^ 4 + Rs ^ 4) := by
      rw [hRr2, hRs2]; ring
    _ = (4 + r * (h - r) / (2 * Rr * Rs) + γ * (Rr / Rs ^ 3 + Rs / Rr ^ 3)) *
        (4 * Rr ^ 3 * Rs ^ 3) := h3.symm

lemma avgBranchDDeriv_pos {γ h r : ℝ} (hγ : 0 < γ)
    (hr : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ)) :
    0 < avgBranchDDeriv γ h r := by
  have hc := barrierScale_pos hγ
  have hs1 : barrierScale γ < h - r := by linarith [hr.2]
  have hr0 : 0 < r := hc.trans hr.1; have hs0 : 0 < h - r := hc.trans hs1
  have hRr := polarRadius_pos hγ hr.1; have hRs := polarRadius_pos hγ hs1
  dsimp [avgBranchDDeriv]; positivity

/-- Strict concavity $\widehat{U}''(r) < 0$ on $(c, h - c)$. -/
theorem secondDeriv_avgPotentialU_neg {γ h r : ℝ} (hγ : 0 < γ)
    (hr : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ)) :
    deriv (deriv (avgPotentialU γ h)) r < 0 := by
  have hev : deriv (avgPotentialU γ h) =ᶠ[nhds r] fun x ↦ -avgBranchD γ h x / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact (hasDerivAt_avgPotentialU hγ hx).deriv
  have hd : HasDerivAt (deriv (avgPotentialU γ h)) (-avgBranchDDeriv γ h r / 2) r :=
    (((hasDerivAt_avgBranchD hγ hr).neg).div_const 2).congr_of_eventuallyEq hev
  rw [hd.deriv]; linarith [avgBranchDDeriv_pos hγ hr]

/-- Strict monotonicity of $D(r)$ on $(c, h - c)$. -/
theorem strictMonoOn_avgBranchD {γ h : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (avgBranchD γ h) (Set.Ioo (barrierScale γ) (h - barrierScale γ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
  · intro x hx; exact (hasDerivAt_avgBranchD hγ hx).continuousAt.continuousWithinAt
  · intro x hx; rw [interior_Ioo] at hx
    rw [(hasDerivAt_avgBranchD hγ hx).deriv]; exact avgBranchDDeriv_pos hγ hx

lemma half_mem_admissible {γ h : ℝ} (hh : 4 * Real.sqrt γ < h) :
    h / 2 ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ) := by
  rw [barrierScale_def]; constructor <;> linarith

lemma avgBranchD_half_eq_zero (γ h : ℝ) : avgBranchD γ h (h / 2) = 0 := by
  dsimp [avgBranchD]; rw [show h - h / 2 = h / 2 by ring]; ring

/-- Unique zero $r_* = h/2$ of $D(r)$ in $(c, h - c)$ for $h > 4\sqrt{\gamma}$. -/
theorem avgBranchD_eq_zero_iff {γ h r : ℝ} (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h)
    (hr : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ)) :
    avgBranchD γ h r = 0 ↔ r = h / 2 := by
  constructor
  · intro h0; rw [← avgBranchD_half_eq_zero γ h] at h0
    exact (strictMonoOn_avgBranchD hγ).injOn hr (half_mem_admissible hh) h0
  · rintro rfl; exact avgBranchD_half_eq_zero γ h

lemma avgF11_half_zero (γ a h : ℝ) : avgF11 γ a h (h / 2) 0 = 0 := by simp [avgF11]

lemma avgF12_half_zero (γ a h : ℝ) : avgF12 γ a h (h / 2) 0 = 0 := by
  dsimp [avgF12]; rw [show h - h / 2 = h / 2 by ring]; ring

lemma avgF11_half_pi (γ a h : ℝ) : avgF11 γ a h (h / 2) Real.pi = 0 := by simp [avgF11]

lemma avgF12_half_pi (γ a h : ℝ) : avgF12 γ a h (h / 2) Real.pi = 0 := by
  dsimp [avgF12]; rw [show h - h / 2 = h / 2 by ring]; ring

/-- Exchange antisymmetry $D(h - r) = -D(r)$ of the in-phase branch profile. -/
lemma avgBranchD_symm (γ h r : ℝ) : avgBranchD γ h (h - r) = -avgBranchD γ h r := by
  dsimp [avgBranchD]; rw [show h - (h - r) = r by ring]; ring

/-- Boundary limit $D(r) \to -\infty$ as $r \to (2\sqrt{\gamma})^+$. -/
theorem tendsto_avgBranchD_atBot_left {γ h : ℝ} (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h) :
    Filter.Tendsto (avgBranchD γ h)
      (nhdsWithin (barrierScale γ) (Set.Ioi (barrierScale γ))) Filter.atBot := by
  set c := barrierScale γ; set l := nhdsWithin c (Set.Ioi c)
  have hc : 0 < c := barrierScale_pos hγ
  have hch : c < h - c := by dsimp [c]; rw [barrierScale_def]; linarith
  have hR_cont : Continuous (polarRadius γ) :=
    (((continuous_pow 2).sub continuous_const).sqrt).div_const 2
  have hRc : polarRadius γ c = 0 := by simp [polarRadius_def, c]
  have hRhc : 0 < polarRadius γ (h - c) := polarRadius_pos hγ hch
  have hR_lim : Filter.Tendsto (polarRadius γ) l (nhds 0) := by
    simpa [hRc] using (hR_cont.tendsto c).mono_left nhdsWithin_le_nhds
  have hRs_lim : Filter.Tendsto (fun r ↦ polarRadius γ (h - r)) l (nhds (polarRadius γ (h - c))) :=
    ((hR_cont.comp (continuous_const.sub continuous_id)).tendsto c).mono_left nhdsWithin_le_nhds
  have hlin_lim : Filter.Tendsto
      (fun r ↦ 2 * (2 * r - h) + (h - r) * polarRadius γ r / polarRadius γ (h - r))
      l (nhds (2 * (2 * c - h))) := by
    have h1 : Filter.Tendsto (fun r ↦ 2 * (2 * r - h)) l (nhds (2 * (2 * c - h))) := by
      have hc1 : Continuous (fun r : ℝ ↦ 2 * (2 * r - h)) :=
        ((continuous_const.mul continuous_id).sub continuous_const).const_mul 2
      exact (hc1.tendsto c).mono_left nhdsWithin_le_nhds
    have hsub : Filter.Tendsto (fun r ↦ h - r) l (nhds (h - c)) :=
      ((continuous_const.sub continuous_id).tendsto c).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun r ↦ (h - r) * polarRadius γ r / polarRadius γ (h - r))
        l (nhds 0) := by
      have hdiv := (hsub.mul hR_lim).div hRs_lim hRhc.ne'
      rw [mul_zero, zero_div] at hdiv
      exact hdiv.congr (fun _ ↦ rfl)
    simpa only [add_zero] using h1.add h2
  have hnum_lim : Filter.Tendsto (fun r ↦ r * polarRadius γ (h - r)) l
      (nhds (c * polarRadius γ (h - c))) :=
    ((continuous_id.tendsto c).mono_left nhdsWithin_le_nhds).mul hRs_lim
  rw [Filter.tendsto_atBot]; intro M
  set A := 2 * (2 * c - h) + 1; set B := c * polarRadius γ (h - c) / 2
  have hB : 0 < B := by dsimp [B]; positivity
  set K := max (A - M) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ε := B / K
  have hε : 0 < ε := div_pos hB hK
  have hltA : 2 * (2 * c - h) < A := by dsimp [A]; linarith
  have hltB : B < c * polarRadius γ (h - c) := by dsimp [B]; linarith [mul_pos hc hRhc]
  filter_upwards [self_mem_nhdsWithin, hlin_lim.eventually (Iio_mem_nhds hltA),
    hnum_lim.eventually (Ioi_mem_nhds hltB), hR_lim.eventually (Iio_mem_nhds hε)]
    with r hr1 hr2 hr3 hr4
  have hRr_pos : 0 < polarRadius γ r := polarRadius_pos hγ hr1
  have hquot : K < r * polarRadius γ (h - r) / polarRadius γ r := by
    rw [lt_div_iff₀ hRr_pos]
    have hKε : K * polarRadius γ r < K * ε := mul_lt_mul_of_pos_left hr4 hK
    rw [mul_div_cancel₀ B hK.ne'] at hKε; linarith
  have hAM : A - M ≤ K := le_max_left _ _
  dsimp [avgBranchD]; linarith

/-- Boundary limit $D(r) \to +\infty$ as $r \to (h - 2\sqrt{\gamma})^-$. -/
theorem tendsto_avgBranchD_atTop_right {γ h : ℝ} (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h) :
    Filter.Tendsto (avgBranchD γ h)
      (nhdsWithin (h - barrierScale γ) (Set.Iio (h - barrierScale γ))) Filter.atTop := by
  have hf : Filter.Tendsto (fun r ↦ h - r)
      (nhdsWithin (h - barrierScale γ) (Set.Iio (h - barrierScale γ)))
      (nhdsWithin (barrierScale γ) (Set.Ioi (barrierScale γ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun r : ℝ ↦ h - r) := continuous_const.sub continuous_id
      have hc : h - (h - barrierScale γ) = barrierScale γ := by ring
      simpa only [hc] using (hcont.tendsto (h - barrierScale γ)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun r hr ↦ show barrierScale γ < h - r by
        linarith [Set.mem_Iio.mp hr]
  rw [Filter.tendsto_atTop]; intro M
  filter_upwards [(Filter.tendsto_atBot.mp ((tendsto_avgBranchD_atBot_left hγ hh).comp hf)) (-M)]
    with r hr
  have hsymm := avgBranchD_symm γ h r
  dsimp only [Function.comp_apply] at hr; linarith

/-- Exact factorization of $f_{12}(r, \alpha)$ on $(c, h - c)$:
$f_{12}(r, \alpha) = \frac{\pi a}{16 R(r) R(h - r)}(2r - h)
\bigl(8 R(r) R(h - r) + (r(h - r) + 4\gamma)\cos\alpha\bigr)$. -/
theorem avgF12_eq_factor {γ a h r α : ℝ} (hγ : 0 < γ)
    (hr : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ)) :
    avgF12 γ a h r α =
      (Real.pi * a / (16 * polarRadius γ r * polarRadius γ (h - r))) * (2 * r - h) *
        (8 * polarRadius γ r * polarRadius γ (h - r) +
          (r * (h - r) + 4 * γ) * Real.cos α) := by
  have hs1 : barrierScale γ < h - r := by linarith [hr.2]
  have hRr_ne : polarRadius γ r ≠ 0 := (polarRadius_pos hγ hr.1).ne'
  have hRs_ne : polarRadius γ (h - r) ≠ 0 := (polarRadius_pos hγ hs1).ne'
  have hRr2 := polarRadius_sq hγ hr.1; have hRs2 := polarRadius_sq hγ hs1
  dsimp [avgF12]; field_simp [hRr_ne, hRs_ne]; rw [hRr2, hRs2]; ring

/-- Quadratic identity governing the off-midpoint anti-phase factor
$8 R(r) R(h - r) - (r(h - r) + 4\gamma)$ on $(c, h - c)$. -/
lemma polarRadius_mul_sq_sub_eq {γ h r : ℝ} (hγ : 0 < γ)
    (hr : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ)) :
    (8 * polarRadius γ r * polarRadius γ (h - r)) ^ 2 - (r * (h - r) + 4 * γ) ^ 2 =
      3 * (r * (h - r) + 4 * γ) ^ 2 - 16 * γ * h ^ 2 := by
  have hRr2 := polarRadius_sq hγ hr.1
  have hRs2 := polarRadius_sq (q := h - r) hγ (by linarith [hr.2])
  calc (8 * polarRadius γ r * polarRadius γ (h - r)) ^ 2 - (r * (h - r) + 4 * γ) ^ 2
      = 64 * polarRadius γ r ^ 2 * polarRadius γ (h - r) ^ 2 - (r * (h - r) + 4 * γ) ^ 2 := by ring
    _ = 64 * ((r ^ 2 - 4 * γ) / 4) * (((h - r) ^ 2 - 4 * γ) / 4) -
          (r * (h - r) + 4 * γ) ^ 2 := by rw [hRr2, hRs2]
    _ = 3 * (r * (h - r) + 4 * γ) ^ 2 - 16 * γ * h ^ 2 := by ring

/-- Full zero-set classification of the first-order averaged system `(avgF11, avgF12) = (0, 0)`
on the admissible strip `(2√γ, h - 2√γ) × ℝ`:
- on the in-phase branch (`cos α = 1`), the unique zero is `r = h / 2`;
- on the anti-phase branch (`cos α = -1`), `r = h / 2` is always a zero, and off-midpoint
  zeros satisfy `3(r(h - r) + 4γ)² = 16γh²` (which occur if and only if `h > 4√(3γ)`). -/
theorem avgSystem_eq_zero_iff {γ a h r α : ℝ} (hγ : 0 < γ) (ha : a ≠ 0)
    (hr : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ)) :
    (avgF11 γ a h r α = 0 ∧ avgF12 γ a h r α = 0) ↔
      (Real.cos α = 1 ∧ r = h / 2) ∨
      (Real.cos α = -1 ∧ (r = h / 2 ∨ 3 * (r * (h - r) + 4 * γ) ^ 2 = 16 * γ * h ^ 2)) := by
  have hc := barrierScale_pos hγ
  have hs1 : barrierScale γ < h - r := by linarith [hr.2]
  have hr_pos : 0 < r := hc.trans hr.1; have hs_pos : 0 < h - r := hc.trans hs1
  have hRr_pos : 0 < polarRadius γ r := polarRadius_pos hγ hr.1
  have hRs_pos : 0 < polarRadius γ (h - r) := polarRadius_pos hγ hs1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hf11_iff : avgF11 γ a h r α = 0 ↔ Real.cos α = 1 ∨ Real.cos α = -1 := by
    rw [← Real.sin_eq_zero_iff_cos_eq]; dsimp [avgF11]
    have hcoeff : -Real.pi * a * polarRadius γ r * polarRadius γ (h - r) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hpi) ha) hRr_pos.ne') hRs_pos.ne'
    exact mul_eq_zero_iff_left hcoeff
  have hpref : Real.pi * a / (16 * polarRadius γ r * polarRadius γ (h - r)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hpi ha) (by positivity)
  have hP_pos : 0 < r * (h - r) + 4 * γ := by positivity
  have hR8_pos : 0 < 8 * polarRadius γ r * polarRadius γ (h - r) := by positivity
  have hsq_id := polarRadius_mul_sq_sub_eq hγ hr
  rw [hf11_iff, avgF12_eq_factor hγ hr]
  constructor
  · rintro ⟨hcos | hcos, hf12⟩
    · left; refine ⟨hcos, ?_⟩; rw [hcos, mul_one] at hf12
      have hfac_pos : 0 < 8 * polarRadius γ r * polarRadius γ (h - r) + (r * (h - r) + 4 * γ) :=
        by linarith
      rcases mul_eq_zero.mp hf12 with h1 | h2
      · linarith [(mul_eq_zero.mp h1).resolve_left hpref]
      · exact absurd h2 hfac_pos.ne'
    · right; refine ⟨hcos, ?_⟩; rw [hcos] at hf12
      rcases mul_eq_zero.mp hf12 with h1 | h2
      · left; linarith [(mul_eq_zero.mp h1).resolve_left hpref]
      · right
        have heq : 8 * polarRadius γ r * polarRadius γ (h - r) = r * (h - r) + 4 * γ := by linarith
        rw [heq, sub_self] at hsq_id; linarith
  · rintro (⟨hcos, rfl⟩ | ⟨hcos, rfl | hq⟩)
    · exact ⟨Or.inl hcos, by ring⟩
    · exact ⟨Or.inr hcos, by ring⟩
    · refine ⟨Or.inr hcos, ?_⟩; rw [hcos]
      have heq : 8 * polarRadius γ r * polarRadius γ (h - r) = r * (h - r) + 4 * γ :=
        (sq_eq_sq₀ hR8_pos.le hP_pos.le).mp (by linarith)
      rw [show 8 * polarRadius γ r * polarRadius γ (h - r) + (r * (h - r) + 4 * γ) * -1 = 0 by
        linarith, mul_zero]

/-- On the in-phase branch (`cos α = 1`), the averaged system `(avgF11, avgF12)` vanishes
uniquely at `r = h / 2` in `(2√γ, h - 2√γ)`. -/
theorem avgSystem_inPhase_eq_zero_iff {γ a h r α : ℝ} (hγ : 0 < γ) (ha : a ≠ 0)
    (hr : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ)) (hcos : Real.cos α = 1) :
    (avgF11 γ a h r α = 0 ∧ avgF12 γ a h r α = 0) ↔ r = h / 2 := by
  rw [avgSystem_eq_zero_iff hγ ha hr, hcos]
  exact ⟨fun h ↦ h.elim And.right (fun h ↦ by norm_num at h), fun hr' ↦ Or.inl ⟨rfl, hr'⟩⟩

/-- Below and at the anti-phase pitchfork threshold `h ≤ 4√(3γ)`, the averaged system
`(avgF11, avgF12)` vanishes on `(2√γ, h - 2√γ) × ℝ` if and only if `r = h / 2` and
`α = k * π` for some `k : ℤ`. -/
theorem avgSystem_eq_zero_iff_of_le_crit {γ a h r α : ℝ} (hγ : 0 < γ) (ha : a ≠ 0)
    (hr : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ))
    (hle : h ≤ 4 * Real.sqrt (3 * γ)) :
    (avgF11 γ a h r α = 0 ∧ avgF12 γ a h r α = 0) ↔
      r = h / 2 ∧ ∃ k : ℤ, α = k * Real.pi := by
  have hc := barrierScale_pos hγ
  have hh : 4 * Real.sqrt γ < h := by
    have hlt := hr.1.trans hr.2; rw [barrierScale_def] at hlt; linarith
  have hh_pos : 0 < h := lt_trans (by positivity) hh
  have hh2_gt : 16 * γ < h ^ 2 := by
    have hsq : (4 * Real.sqrt γ) ^ 2 = 16 * γ := by rw [mul_pow, Real.sq_sqrt hγ.le]; norm_num
    nlinarith [Real.sqrt_nonneg γ]
  have hh2_le : h ^ 2 ≤ 48 * γ := by
    have hsq : (4 * Real.sqrt (3 * γ)) ^ 2 = 48 * γ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith [Real.sqrt_nonneg (3 * γ)]
  have hcos_iff : (Real.cos α = 1 ∨ Real.cos α = -1) ↔ ∃ k : ℤ, α = k * Real.pi := by
    rw [← Real.sin_eq_zero_iff_cos_eq, Real.sin_eq_zero_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  rw [avgSystem_eq_zero_iff hγ ha hr]
  constructor
  · rintro (⟨hcos, hr'⟩ | ⟨hcos, hr' | hq⟩)
    · exact ⟨hr', hcos_iff.mp (Or.inl hcos)⟩
    · exact ⟨hr', hcos_iff.mp (Or.inr hcos)⟩
    · refine ⟨?_, hcos_iff.mp (Or.inr hcos)⟩
      by_contra hne
      have hsq_pos : 0 < (r - h / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hr_pos : 0 < r := hc.trans hr.1
      have hs_pos : 0 < h - r := hc.trans (by linarith [hr.2])
      have hP_pos : 0 < r * (h - r) + 4 * γ := by positivity
      have hP_lt : r * (h - r) + 4 * γ < h ^ 2 / 4 + 4 * γ := by nlinarith
      have hdiff : 3 * (h ^ 2 / 4 + 4 * γ) ^ 2 - 16 * γ * h ^ 2 =
          (h ^ 2 - 48 * γ) * (3 * h ^ 2 - 16 * γ) / 16 := by ring
      nlinarith
  · rintro ⟨hr', hk⟩
    rcases hcos_iff.mpr hk with hcos | hcos
    · exact Or.inl ⟨hcos, hr'⟩
    · exact Or.inr ⟨hcos, Or.inl hr'⟩

/-- On `(2√γ, h - 2√γ) × (-π, π]` below and at the pitchfork threshold `h ≤ 4√(3γ)`, the
only zeros of `(avgF11, avgF12)` are the in-phase equilibrium `(h / 2, 0)` and the
anti-phase equilibrium `(h / 2, π)`. -/
theorem avgSystem_eq_zero_Ioc_iff_of_le_crit {γ a h r α : ℝ} (hγ : 0 < γ) (ha : a ≠ 0)
    (hr : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ))
    (hα : α ∈ Set.Ioc (-Real.pi) Real.pi)
    (hle : h ≤ 4 * Real.sqrt (3 * γ)) :
    (avgF11 γ a h r α = 0 ∧ avgF12 γ a h r α = 0) ↔
      (r = h / 2 ∧ α = 0) ∨ (r = h / 2 ∧ α = Real.pi) := by
  rw [avgSystem_eq_zero_iff_of_le_crit hγ ha hr hle]
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · rintro ⟨hr', k, rfl⟩
    have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith [hα.1])
    have hk_le : k ≤ (1 : ℤ) := by exact_mod_cast (show (k : ℝ) ≤ 1 by nlinarith [hα.2])
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact Or.inl ⟨hr', by simp⟩
    · exact Or.inr ⟨hr', by simp⟩
  · rintro (⟨hr', rfl⟩ | ⟨hr', rfl⟩)
    · exact ⟨hr', 0, by simp⟩
    · exact ⟨hr', 1, by simp⟩

/-- Above the anti-phase pitchfork threshold `h > 4√(3γ)`, there exist off-midpoint
anti-phase zeros `(r, π)` with `r ∈ (2√γ, h - 2√γ)` and `r ≠ h / 2`. -/
theorem exists_antiphase_asymmetric_zero_of_gt_crit {γ a h : ℝ} (hγ : 0 < γ)
    (hgt : 4 * Real.sqrt (3 * γ) < h) :
    ∃ r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ),
      r ≠ h / 2 ∧ avgF11 γ a h r Real.pi = 0 ∧ avgF12 γ a h r Real.pi = 0 := by
  have hh_pos : 0 < h := lt_trans (by positivity) hgt
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqγ : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have h3_pos : 0 < Real.sqrt 3 := by positivity
  have hh2_gt : 48 * γ < h ^ 2 := by
    have hsq : (4 * Real.sqrt (3 * γ)) ^ 2 = 48 * γ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith [Real.sqrt_nonneg (3 * γ)]
  have hc_lt_half : barrierScale γ < h / 2 := by
    rw [barrierScale_def]; linarith [Real.sqrt_lt_sqrt hγ.le (show γ < 3 * γ by linarith)]
  set Δ := h ^ 2 / 4 - 4 * Real.sqrt γ * h / Real.sqrt 3 + 4 * γ
  have hΔ_pos : 0 < Δ := by
    have h1 : 0 < h ^ 2 / 4 + 4 * γ := by positivity
    have h2 : 0 < 4 * Real.sqrt γ * h / Real.sqrt 3 := by positivity
    have hsq_diff : (h ^ 2 / 4 + 4 * γ) ^ 2 - (4 * Real.sqrt γ * h / Real.sqrt 3) ^ 2 =
        (h ^ 2 - 48 * γ) * (3 * h ^ 2 - 16 * γ) / 48 := by
      field_simp [h3_pos.ne']; rw [hsq3, hsqγ]; ring
    dsimp [Δ]; nlinarith
  set r := h / 2 - Real.sqrt Δ
  have hrtΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hc_lt_r : barrierScale γ < r := by
    have hdiff_pos : 0 < h / 2 - barrierScale γ := by linarith
    have hdiv_gt : 2 < 4 / Real.sqrt 3 := (lt_div_iff₀ h3_pos).mpr (by nlinarith [hsq3])
    have heq : (h / 2 - barrierScale γ) ^ 2 - Δ = (4 / Real.sqrt 3 - 2) * Real.sqrt γ * h := by
      rw [sub_sq, barrierScale_sq hγ.le, barrierScale_def]; dsimp [Δ]; ring
    have hprod : 0 < (4 / Real.sqrt 3 - 2) * Real.sqrt γ * h :=
      mul_pos (mul_pos (by linarith) (Real.sqrt_pos.mpr hγ)) hh_pos
    have hrt_lt : Real.sqrt Δ < h / 2 - barrierScale γ := by
      rw [← Real.sqrt_sq hdiff_pos.le]
      exact Real.sqrt_lt_sqrt hΔ_pos.le (by linarith)
    dsimp [r]; linarith
  have hr_mem : r ∈ Set.Ioo (barrierScale γ) (h - barrierScale γ) :=
    ⟨hc_lt_r, by dsimp [r]; linarith⟩
  refine ⟨r, hr_mem, by dsimp [r]; linarith, by simp [avgF11], ?_⟩
  rw [avgF12_eq_factor hγ hr_mem, Real.cos_pi]
  have hr_prod : r * (h - r) + 4 * γ = 4 * Real.sqrt γ * h / Real.sqrt 3 := by
    have h1 : r * (h - r) = h ^ 2 / 4 - Real.sqrt Δ ^ 2 := by dsimp [r]; ring
    rw [h1, Real.sq_sqrt hΔ_pos.le]; dsimp [Δ]; ring
  have hsq_id := polarRadius_mul_sq_sub_eq hγ hr_mem
  have h3eq : 3 * (r * (h - r) + 4 * γ) ^ 2 = 16 * γ * h ^ 2 := by
    rw [hr_prod]; field_simp [h3_pos.ne']; rw [hsq3, hsqγ]; ring
  have hRr := polarRadius_pos hγ hr_mem.1
  have hRs := polarRadius_pos (q := h - r) hγ (by linarith [hr_mem.2])
  have hR8_pos : 0 < 8 * polarRadius γ r * polarRadius γ (h - r) := by positivity
  have hP_pos : 0 < r * (h - r) + 4 * γ := by rw [hr_prod]; positivity
  have heq : 8 * polarRadius γ r * polarRadius γ (h - r) = r * (h - r) + 4 * γ :=
    (sq_eq_sq₀ hR8_pos.le hP_pos.le).mp (by linarith)
  rw [show 8 * polarRadius γ r * polarRadius γ (h - r) + (r * (h - r) + 4 * γ) * -1 = 0 by
    linarith, mul_zero]


private lemma fderiv_avgSystem_at_half_of_sin_eq_zero {γ a h α₀ : ℝ}
    (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h) (hsin : Real.sin α₀ = 0) :
    (fderiv ℝ (fun p : ℝ × ℝ ↦ (avgF11 γ a h p.1 p.2, avgF12 γ a h p.1 p.2))
      (h / 2, α₀)).det =
    Real.pi ^ 2 * a ^ 2 / 4 * polarRadius γ (h / 2) ^ 2 *
      (4 * Real.cos α₀ + (avgBranchDDeriv γ h (h / 2) - 4)) := by
  have hr_mem := half_mem_admissible hh; have hr1 := hr_mem.1
  set R := polarRadius γ (h / 2)
  have hs_eq : h - h / 2 = h / 2 := by ring
  have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (h / 2, α₀) :=
    hasFDerivAt_fst
  have hd2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (h / 2, α₀) :=
    hasFDerivAt_snd
  have hdRr := (hasDerivAt_polarRadius hγ hr1).comp_hasFDerivAt (h / 2, α₀) hd1
  have hdRs := (hasDerivAt_polarRadius hγ (by linarith [hr_mem.2])).comp_hasFDerivAt (h / 2, α₀)
    (hd1.const_sub h)
  have hdsin := HasFDerivAt.comp (h / 2, α₀) (Real.hasDerivAt_sin α₀).hasFDerivAt hd2
  have hdcos := HasFDerivAt.comp (h / 2, α₀) (Real.hasDerivAt_cos α₀).hasFDerivAt hd2
  have hdG : HasFDerivAt
      (fun p : ℝ × ℝ ↦ (h - p.1) * polarRadius γ p.1 / polarRadius γ (h - p.1) -
        p.1 * polarRadius γ (h - p.1) / polarRadius γ p.1)
      ((avgBranchDDeriv γ h (h / 2) - 4) • ContinuousLinearMap.fst ℝ ℝ ℝ) (h / 2, α₀) := by
    have hdD := (hasDerivAt_avgBranchD hγ hr_mem).comp_hasFDerivAt (h / 2, α₀) hd1
    have hdL : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * (2 * p.1 - h))
        ((4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (h / 2, α₀) := by
      refine (((hd1.const_mul 2).sub_const h).const_mul 2).congr_fderiv ?_
      ext <;> simp
      norm_num
    have heq : (fun p : ℝ × ℝ ↦ (h - p.1) * polarRadius γ p.1 / polarRadius γ (h - p.1) -
        p.1 * polarRadius γ (h - p.1) / polarRadius γ p.1) =
        fun p : ℝ × ℝ ↦ avgBranchD γ h p.1 - 2 * (2 * p.1 - h) := by
      ext p; dsimp [avgBranchD]; ring
    rw [heq]; refine (hdD.sub hdL).congr_fderiv ?_; ext <;> simp
  have hdf11 := (((hdRr.const_mul (-Real.pi * a)).mul hdRs).mul hdsin)
  have hdf12 := ((((hd1.const_mul 2).sub_const h).add
    ((hdG.mul_const (2 : ℝ)⁻¹).mul hdcos)).const_mul (Real.pi * a / 2))
  have hdf : HasFDerivAt (fun p : ℝ × ℝ ↦ (avgF11 γ a h p.1 p.2, avgF12 γ a h p.1 p.2))
      _ (h / 2, α₀) := hdf11.prodMk hdf12
  rw [hdf.fderiv, ContinuousLinearMap.det, LinearMap.det_finTwoProd]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, add_apply,
    neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
    Pi.mul_apply, smul_eq_mul, hs_eq, hsin]
  have hcos2 : Real.cos α₀ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq α₀]
  dsimp [R]; rw [hs_eq]
  linear_combination
    (Real.pi ^ 2 * a ^ 2 * polarRadius γ (h / 2) ^ 2 *
      (avgBranchDDeriv γ h (h / 2) / 4 - 1)) * hcos2

/-- Exact Jacobian determinant of `(r, α) ↦ (avgF11, avgF12)` at the in-phase zero `(h / 2, 0)`. -/
theorem fderiv_avgSystem_half_zero_det {γ a h : ℝ} (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h) :
    (fderiv ℝ (fun p : ℝ × ℝ ↦ (avgF11 γ a h p.1 p.2, avgF12 γ a h p.1 p.2))
      (h / 2, 0)).det =
    Real.pi ^ 2 * a ^ 2 / 32 * (3 * h ^ 2 - 16 * γ) := by
  rw [fderiv_avgSystem_at_half_of_sin_eq_zero hγ hh Real.sin_zero]
  simp only [Real.cos_zero, mul_one, add_sub_cancel]
  have hr1 := (half_mem_admissible hh).1
  set R := polarRadius γ (h / 2)
  have hR_ne : R ≠ 0 := (polarRadius_pos hγ hr1).ne'; have hR2 := polarRadius_sq hγ hr1
  have hR3 : R ^ 3 = R * R ^ 2 := by ring
  dsimp [avgBranchDDeriv]; rw [show h - h / 2 = h / 2 by ring]
  change Real.pi ^ 2 * a ^ 2 / 4 * R ^ 2 *
    (4 + h / 2 * (h / 2) / (2 * R * R) + γ * (R / R ^ 3 + R / R ^ 3)) =
    Real.pi ^ 2 * a ^ 2 / 32 * (3 * h ^ 2 - 16 * γ)
  rw [hR3]; field_simp [hR_ne]; rw [hR2]; ring

/-- Nonvanishing of the Jacobian determinant at `(h / 2, 0)` for `a ≠ 0` and `h > 4√γ`. -/
theorem fderiv_avgSystem_half_zero_det_ne_zero {γ a h : ℝ} (hγ : 0 < γ) (ha : a ≠ 0)
    (hh : 4 * Real.sqrt γ < h) :
    (fderiv ℝ (fun p : ℝ × ℝ ↦ (avgF11 γ a h p.1 p.2, avgF12 γ a h p.1 p.2))
      (h / 2, 0)).det ≠ 0 := by
  rw [fderiv_avgSystem_half_zero_det hγ hh]
  have hsq : 16 * γ < h ^ 2 := by
    have : (4 * Real.sqrt γ) ^ 2 = 16 * γ := by rw [mul_pow, Real.sq_sqrt hγ.le]; norm_num
    nlinarith [Real.sqrt_nonneg γ]
  have hpos : 0 < 3 * h ^ 2 - 16 * γ := by linarith
  have hpi := Real.pi_ne_zero; positivity

/-- Exact Jacobian determinant of `(r, α) ↦ (avgF11, avgF12)` at the anti-phase zero
`(h / 2, π)`, matching Section 4, Remark 1 (`main_JBC_.tex`, lines 934–944). -/
theorem fderiv_avgSystem_half_pi_det {γ a h : ℝ} (hγ : 0 < γ) (hh : 4 * Real.sqrt γ < h) :
    (fderiv ℝ (fun p : ℝ × ℝ ↦ (avgF11 γ a h p.1 p.2, avgF12 γ a h p.1 p.2))
      (h / 2, Real.pi)).det =
    -Real.pi ^ 2 * a ^ 2 / 32 * (h ^ 2 - 48 * γ) := by
  rw [fderiv_avgSystem_at_half_of_sin_eq_zero hγ hh Real.sin_pi]; simp only [Real.cos_pi]
  have hr1 := (half_mem_admissible hh).1
  set R := polarRadius γ (h / 2)
  have hR_ne : R ≠ 0 := (polarRadius_pos hγ hr1).ne'; have hR2 := polarRadius_sq hγ hr1
  have hR3 : R ^ 3 = R * R ^ 2 := by ring
  dsimp [avgBranchDDeriv]; rw [show h - h / 2 = h / 2 by ring]
  change Real.pi ^ 2 * a ^ 2 / 4 * R ^ 2 *
    (4 * -1 + (4 + h / 2 * (h / 2) / (2 * R * R) + γ * (R / R ^ 3 + R / R ^ 3) - 4)) =
    -Real.pi ^ 2 * a ^ 2 / 32 * (h ^ 2 - 48 * γ)
  rw [hR3]; field_simp [hR_ne]; rw [hR2]; ring

/-- Nonvanishing of the anti-phase Jacobian determinant at `(h / 2, π)` away from
$h = 4\sqrt{3\gamma}$ (Section 4, Remark 1). -/
theorem fderiv_avgSystem_half_pi_det_ne_zero {γ a h : ℝ} (hγ : 0 < γ) (ha : a ≠ 0)
    (hh : 4 * Real.sqrt γ < h) (hcrit : h ≠ 4 * Real.sqrt (3 * γ)) :
    (fderiv ℝ (fun p : ℝ × ℝ ↦ (avgF11 γ a h p.1 p.2, avgF12 γ a h p.1 p.2))
      (h / 2, Real.pi)).det ≠ 0 := by
  rw [fderiv_avgSystem_half_pi_det hγ hh]
  have hne : h ^ 2 - 48 * γ ≠ 0 := by
    intro h0; apply hcrit
    have hh0 : 0 ≤ h := by linarith [Real.sqrt_nonneg γ]
    have hsq : h ^ 2 = (4 * Real.sqrt (3 * γ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    exact (sq_eq_sq₀ hh0 (by positivity)).mp hsq
  have hpi := Real.pi_ne_zero
  intro hdet
  have hprod : (-Real.pi ^ 2 * a ^ 2 / 32) * (h ^ 2 - 48 * γ) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h1 | h2
  · have : Real.pi ^ 2 * a ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp this with hp | ha2
    · exact hpi (sq_eq_zero_iff.mp hp)
    · exact ha (sq_eq_zero_iff.mp ha2)
  · exact hne h2

end Papers.arxiv_2606_22322
