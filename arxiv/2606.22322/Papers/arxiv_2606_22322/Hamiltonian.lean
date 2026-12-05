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

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.Compact

/-!
# Dimensional and Dimensionless Quartically Deformed $k = 1$ TTW Hamiltonians

This module defines the phase space $T^*\mathbb{R}^2 \cong \mathbb{R}^2 \times \mathbb{R}^2$
equipped with the canonical symplectic form `TauCeti.stdSymplecticForm`, the dimensional
quartically deformed $k = 1$ Tremblay--Turbiner--Winternitz (TTW) Hamiltonian (in both Cartesian
and polar coordinates), the oscillator-adapted nondimensionalization scaling, the dimensionless
two-parameter Hamiltonian
$$\mathcal{H}(X, Y, P_X, P_Y) = \frac{1}{2}(P_X^2 + P_Y^2) + X^2 + Y^2 + \frac{\gamma}{X^2}
  + \frac{\gamma}{Y^2} + \kappa X^2 Y^2,$$
their Hamiltonian vector fields and equations of motion on the barrier-free domain $\{X \neq 0,
Y \neq 0\}$, dynamical equivalence under nondimensionalization, their discrete $D_4$ reflection
and exchange symmetries, and the impenetrable singular barrier confinement in each open quadrant
for $\gamma > 0$.

## Main declarations

* `Papers.arxiv_2606_22322.PhaseSpace`: canonical 4-dimensional phase space
  `EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)` (canonically symplectomorphic to
  `TauCeti.CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))`).
* `Papers.arxiv_2606_22322.dimHamiltonian`: dimensional Hamiltonian with mass `m`, frequency
  `ω`, barrier strength `g`, and quartic coupling `A`.
* `Papers.arxiv_2606_22322.dimHamiltonian_polar`: polar-coordinate expression of
  `dimHamiltonian`.
* `Papers.arxiv_2606_22322.ttwHamiltonian`: dimensionless Hamiltonian with parameters `γ, κ`.
* `Papers.arxiv_2606_22322.dimHamiltonian_nondimScale`: reduction of `dimHamiltonian`
  to `ttwHamiltonian` under oscillator-adapted nondimensionalization.
* `Papers.arxiv_2606_22322.symplecticForm_hamiltonianVectorField_dimHamiltonian` and
  `Papers.arxiv_2606_22322.symplecticForm_hamiltonianVectorField_ttwHamiltonian`: explicit
  Hamiltonian vector fields on `barrierFreeDomain`.
* `Papers.arxiv_2606_22322.hasDerivAt_nondimScale_iff`: equivalence between dimensional and
  dimensionless Hamiltonian flows under time rescaling $\tau = \omega t$.
* `Papers.arxiv_2606_22322.quadrant_invariant_of_hamiltonian_flow`: dynamical singular barrier
  confinement keeping Hamiltonian trajectories for $\gamma > 0$ inside a single open quadrant.

## Source correspondence

* Polar and Cartesian dimensional Hamiltonians (`\label{eq:Hdim}`, $g > 0$ at line 127),
  nondimensionalization, equations of motion, and discrete symmetries:
  `main_JBC_.tex` (`arXiv:2606.22322v2`), Sections 1–2
  (`\label{eq:intro-H}` at line 80, `\label{eq:Hdim}` at line 125, `\label{eq:Hdimensionless}` at
  line 191; lines 57–220).
* Equations of motion and singular barrier confinement:
  `main_JBC_.tex`, Sections 1, 2, and 4
  (`\label{eq:avg-eq}` at line 410; lines 127, 211, 397–411).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_22322

open TauCeti ContinuousLinearMap
open scoped InnerProductSpace

/-! ### Phase space and coordinate accessors -/

/-- Canonical 4-dimensional phase space $T^*\mathbb{R}^2$ of positions $(X, Y)$ and conjugate
momenta $(P_X, P_Y)$, paired with `TauCeti.stdSymplecticForm`. -/
abbrev PhaseSpace : Type :=
  EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- Standard symplectic form $\omega_0 = dX \wedge dP_X + dY \wedge dP_Y$ on `PhaseSpace`. -/
def symplecticForm : SymplecticForm PhaseSpace :=
  stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))

/-- First position coordinate $X$ of a phase-space point. -/
def posX (z : PhaseSpace) : ℝ := z.1 0

/-- Second position coordinate $Y$ of a phase-space point. -/
def posY (z : PhaseSpace) : ℝ := z.1 1

/-- First conjugate momentum coordinate $P_X$ of a phase-space point. -/
def momX (z : PhaseSpace) : ℝ := z.2 0

/-- Second conjugate momentum coordinate $P_Y$ of a phase-space point. -/
def momY (z : PhaseSpace) : ℝ := z.2 1

/-- Construct a point in `PhaseSpace` from Cartesian coordinates $(X, Y, P_X, P_Y)$. -/
def mkPhase (X Y PX PY : ℝ) : PhaseSpace :=
  (!₂[X, Y], !₂[PX, PY])

lemma symplecticForm_def :
    symplecticForm = stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2)) := rfl

lemma mkPhase_def (X Y PX PY : ℝ) :
    mkPhase X Y PX PY = (!₂[X, Y], !₂[PX, PY]) := rfl

@[simp] lemma posX_zero : posX 0 = 0 := rfl
@[simp] lemma posY_zero : posY 0 = 0 := rfl
@[simp] lemma momX_zero : momX 0 = 0 := rfl
@[simp] lemma momY_zero : momY 0 = 0 := rfl

@[simp]
lemma posX_mkPhase (X Y PX PY : ℝ) : posX (mkPhase X Y PX PY) = X := by
  simp [posX, mkPhase]

@[simp]
lemma posY_mkPhase (X Y PX PY : ℝ) : posY (mkPhase X Y PX PY) = Y := by
  simp [posY, mkPhase]

@[simp]
lemma momX_mkPhase (X Y PX PY : ℝ) : momX (mkPhase X Y PX PY) = PX := by
  simp [momX, mkPhase]

@[simp]
lemma momY_mkPhase (X Y PX PY : ℝ) : momY (mkPhase X Y PX PY) = PY := by
  simp [momY, mkPhase]

@[simp]
lemma mkPhase_coords (z : PhaseSpace) :
    mkPhase (posX z) (posY z) (momX z) (momY z) = z := by
  ext i <;> fin_cases i <;> rfl

/-- Extensionality for `PhaseSpace` in terms of the four canonical coordinates. -/
lemma phaseSpace_ext {z w : PhaseSpace} (hX : posX z = posX w) (hY : posY z = posY w)
    (hPX : momX z = momX w) (hPY : momY z = momY w) : z = w := by
  rw [← mkPhase_coords z, ← mkPhase_coords w, hX, hY, hPX, hPY]

@[simp]
lemma symplecticForm_mkPhase (X₁ Y₁ PX₁ PY₁ X₂ Y₂ PX₂ PY₂ : ℝ) :
    symplecticForm (mkPhase X₁ Y₁ PX₁ PY₁) (mkPhase X₂ Y₂ PX₂ PY₂) =
      X₁ * PX₂ + Y₁ * PY₂ - (PX₁ * X₂ + PY₁ * Y₂) := by
  simp only [symplecticForm, stdSymplecticForm_apply, mkPhase,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
  ring

lemma symplecticForm_apply_coords (z₁ z₂ : PhaseSpace) :
    symplecticForm z₁ z₂ =
      posX z₁ * momX z₂ + posY z₁ * momY z₂ - (momX z₁ * posX z₂ + momY z₁ * posY z₂) := by
  rw [← mkPhase_coords z₁, ← mkPhase_coords z₂]
  simp only [posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase, symplecticForm_mkPhase]

/-! ### Barrier-free domain and invariant quadrants -/

/-- The barrier-free phase-space domain $\{ (X, Y, P_X, P_Y) \mid X \neq 0 \land Y \neq 0 \}$
obtained by removing the singular coordinate axes. -/
def barrierFreeDomain : Set PhaseSpace :=
  {z | posX z ≠ 0 ∧ posY z ≠ 0}

@[simp]
lemma mem_barrierFreeDomain {z : PhaseSpace} :
    z ∈ barrierFreeDomain ↔ posX z ≠ 0 ∧ posY z ≠ 0 :=
  Iff.rfl

/-- `barrierFreeDomain` is open in `PhaseSpace`. -/
lemma isOpen_barrierFreeDomain : IsOpen barrierFreeDomain := by
  have hX : Continuous posX := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
    continuous_fst
  have hY : Continuous posY := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
    continuous_fst
  exact (isOpen_ne_fun hX continuous_const).inter (isOpen_ne_fun hY continuous_const)

/-- Open phase-space quadrant labeled by signs $\sigma_1, \sigma_2 \in \{+1, -1\}$:
$\sigma_1 X > 0$ and $\sigma_2 Y > 0$. -/
def quadrant (σ₁ σ₂ : ℝ) : Set PhaseSpace :=
  {z | 0 < σ₁ * posX z ∧ 0 < σ₂ * posY z}

@[simp]
lemma mem_quadrant {σ₁ σ₂ : ℝ} {z : PhaseSpace} :
    z ∈ quadrant σ₁ σ₂ ↔ 0 < σ₁ * posX z ∧ 0 < σ₂ * posY z :=
  Iff.rfl

/-- Every point of `quadrant σ₁ σ₂` lies in `barrierFreeDomain`. -/
lemma quadrant_subset_barrierFreeDomain {σ₁ σ₂ : ℝ} :
    quadrant σ₁ σ₂ ⊆ barrierFreeDomain := by
  intro z hz
  exact ⟨right_ne_zero_of_mul hz.1.ne', right_ne_zero_of_mul hz.2.ne'⟩

/-- `quadrant σ₁ σ₂` is open in `PhaseSpace`. -/
lemma isOpen_quadrant (σ₁ σ₂ : ℝ) : IsOpen (quadrant σ₁ σ₂) := by
  have hX : Continuous posX := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
    continuous_fst
  have hY : Continuous posY := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
    continuous_fst
  exact (isOpen_lt continuous_const (continuous_const.mul hX)).inter
    (isOpen_lt continuous_const (continuous_const.mul hY))

/-! ### Dimensional and dimensionless TTW Hamiltonians -/

/-- Dimensional quartically deformed $k = 1$ TTW Hamiltonian on `PhaseSpace`:
$$H(x, y, p_x, p_y) = \frac{p_x^2 + p_y^2}{2m} + m\omega^2(x^2 + y^2)
  + \frac{g}{x^2} + \frac{g}{y^2} + A x^2 y^2.$$ -/
def dimHamiltonian (m ω g A : ℝ) (z : PhaseSpace) : ℝ :=
  (momX z ^ 2 + momY z ^ 2) / (2 * m) + m * ω ^ 2 * (posX z ^ 2 + posY z ^ 2) +
    g / posX z ^ 2 + g / posY z ^ 2 + A * posX z ^ 2 * posY z ^ 2

lemma dimHamiltonian_def (m ω g A : ℝ) (z : PhaseSpace) :
    dimHamiltonian m ω g A z =
      (momX z ^ 2 + momY z ^ 2) / (2 * m) + m * ω ^ 2 * (posX z ^ 2 + posY z ^ 2) +
        g / posX z ^ 2 + g / posY z ^ 2 + A * posX z ^ 2 * posY z ^ 2 :=
  rfl

@[simp]
lemma dimHamiltonian_mkPhase (m ω g A X Y PX PY : ℝ) :
    dimHamiltonian m ω g A (mkPhase X Y PX PY) =
      (PX ^ 2 + PY ^ 2) / (2 * m) + m * ω ^ 2 * (X ^ 2 + Y ^ 2) +
        g / X ^ 2 + g / Y ^ 2 + A * X ^ 2 * Y ^ 2 := by
  simp [dimHamiltonian_def]

/-- Polar-coordinate expression of the dimensional $k = 1$ TTW Hamiltonian under
$x = r\cos\theta$, $y = r\sin\theta$, $p_x = p_r\cos\theta - \frac{p_\theta}{r}\sin\theta$,
$p_y = p_r\sin\theta + \frac{p_\theta}{r}\cos\theta$:
$$H = \frac{1}{2m}\left(p_r^2 + \frac{p_\theta^2}{r^2}\right) + m\omega^2 r^2
  + \frac{g}{r^2\cos^2\theta} + \frac{g}{r^2\sin^2\theta} + A r^4 \cos^2\theta\sin^2\theta.$$ -/
theorem dimHamiltonian_polar {m ω g A r θ pr pθ : ℝ}
    (hr : r ≠ 0) (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    dimHamiltonian m ω g A
      (mkPhase (r * Real.cos θ) (r * Real.sin θ)
        (pr * Real.cos θ - pθ / r * Real.sin θ)
        (pr * Real.sin θ + pθ / r * Real.cos θ)) =
      (pr ^ 2 + pθ ^ 2 / r ^ 2) / (2 * m) + m * ω ^ 2 * r ^ 2 +
        g / (r ^ 2 * Real.cos θ ^ 2) + g / (r ^ 2 * Real.sin θ ^ 2) +
        A * r ^ 4 * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [dimHamiltonian_mkPhase, mul_pow]
  have hkin :
      (pr * Real.cos θ - pθ / r * Real.sin θ) ^ 2 +
        (pr * Real.sin θ + pθ / r * Real.cos θ) ^ 2 = pr ^ 2 + pθ ^ 2 / r ^ 2 := by
    linear_combination (pr ^ 2 + pθ ^ 2 / r ^ 2) * htrig
  have hpot :
      r ^ 2 * Real.cos θ ^ 2 + r ^ 2 * Real.sin θ ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * htrig
  rw [hkin, hpot]
  field_simp [hr, hc, hs]

/-- Dimensionless quartically deformed $k = 1$ TTW Hamiltonian on `PhaseSpace`:
$$\mathcal{H}(X, Y, P_X, P_Y) = \frac{1}{2}(P_X^2 + P_Y^2) + X^2 + Y^2
  + \frac{\gamma}{X^2} + \frac{\gamma}{Y^2} + \kappa X^2 Y^2.$$ -/
def ttwHamiltonian (γ κ : ℝ) (z : PhaseSpace) : ℝ :=
  (momX z ^ 2 + momY z ^ 2) / 2 + (posX z ^ 2 + posY z ^ 2) +
    γ / posX z ^ 2 + γ / posY z ^ 2 + κ * posX z ^ 2 * posY z ^ 2

lemma ttwHamiltonian_def (γ κ : ℝ) (z : PhaseSpace) :
    ttwHamiltonian γ κ z =
      (momX z ^ 2 + momY z ^ 2) / 2 + (posX z ^ 2 + posY z ^ 2) +
        γ / posX z ^ 2 + γ / posY z ^ 2 + κ * posX z ^ 2 * posY z ^ 2 :=
  rfl

@[simp]
lemma ttwHamiltonian_mkPhase (γ κ X Y PX PY : ℝ) :
    ttwHamiltonian γ κ (mkPhase X Y PX PY) =
      (PX ^ 2 + PY ^ 2) / 2 + (X ^ 2 + Y ^ 2) + γ / X ^ 2 + γ / Y ^ 2 + κ * X ^ 2 * Y ^ 2 := by
  simp [ttwHamiltonian_def]

/-- Oscillator-adapted nondimensionalization map
$(X, Y, P_X, P_Y) \mapsto \left(\sqrt{\frac{J_0}{m\omega}} X, \sqrt{\frac{J_0}{m\omega}} Y,
\sqrt{m\omega J_0} P_X, \sqrt{m\omega J_0} P_Y\right)$. -/
def nondimScale (m ω J₀ : ℝ) (z : PhaseSpace) : PhaseSpace :=
  mkPhase (Real.sqrt (J₀ / (m * ω)) * posX z) (Real.sqrt (J₀ / (m * ω)) * posY z)
    (Real.sqrt (m * ω * J₀) * momX z) (Real.sqrt (m * ω * J₀) * momY z)

/-- Conformally symplectic scaling of `symplecticForm` under `nondimScale`:
$\omega_0(\Phi(z_1), \Phi(z_2)) = J_0 \, \omega_0(z_1, z_2)$, reflecting
$p_x\,dx + p_y\,dy = J_0(P_X\,dX + P_Y\,dY)$. -/
theorem symplecticForm_nondimScale {m ω J₀ : ℝ} (hm : 0 < m) (hω : 0 < ω) (hJ₀ : 0 < J₀)
    (z₁ z₂ : PhaseSpace) :
    symplecticForm (nondimScale m ω J₀ z₁) (nondimScale m ω J₀ z₂) =
      J₀ * symplecticForm z₁ z₂ := by
  have hprod : Real.sqrt (J₀ / (m * ω)) * Real.sqrt (m * ω * J₀) = J₀ := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : J₀ / (m * ω) * (m * ω * J₀) = J₀ ^ 2 := by field_simp
    rw [h1, Real.sqrt_sq hJ₀.le]
  rw [← mkPhase_coords z₁, ← mkPhase_coords z₂]
  simp only [nondimScale, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase,
    symplecticForm_mkPhase]
  linear_combination (posX z₁ * momX z₂ + posY z₁ * momY z₂ -
    (momX z₁ * posX z₂ + momY z₁ * posY z₂)) * hprod

/-- Reduction of the dimensional Hamiltonian to the two-parameter dimensionless form
$\mathcal{H} = H / (J_0 \omega)$ with $\gamma = g m / J_0^2$ and
$\kappa = A J_0 / (m^2 \omega^3)$. -/
theorem dimHamiltonian_nondimScale {m ω J₀ : ℝ} (hm : 0 < m) (hω : 0 < ω) (hJ₀ : 0 < J₀)
    (g A : ℝ) (z : PhaseSpace) :
    dimHamiltonian m ω g A (nondimScale m ω J₀ z) =
      (J₀ * ω) * ttwHamiltonian (g * m / J₀ ^ 2) (A * J₀ / (m ^ 2 * ω ^ 3)) z := by
  have hq_sq : Real.sqrt (J₀ / (m * ω)) ^ 2 = J₀ / (m * ω) := Real.sq_sqrt (by positivity)
  have hp_sq : Real.sqrt (m * ω * J₀) ^ 2 = m * ω * J₀ := Real.sq_sqrt (by positivity)
  have hq_ne : Real.sqrt (J₀ / (m * ω)) ≠ 0 := by positivity
  simp only [dimHamiltonian_def, ttwHamiltonian_def, nondimScale, posX_mkPhase, posY_mkPhase,
    momX_mkPhase, momY_mkPhase]
  rw [mul_pow, mul_pow, mul_pow, mul_pow, hq_sq, hp_sq]
  by_cases hX : posX z = 0
  · by_cases hY : posY z = 0
    · simp [hX, hY]; field_simp
    · field_simp [hX, hY]
  · by_cases hY : posY z = 0
    · field_simp [hX, hY]
    · field_simp [hX, hY]

/-- Unit-action ($J_0 = 1$) specialization of `dimHamiltonian_nondimScale`, giving
$\gamma = g m$ and $\kappa = A / (m^2 \omega^3)$. -/
theorem dimHamiltonian_nondimScale_one {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (g A : ℝ) (z : PhaseSpace) :
    dimHamiltonian m ω g A (nondimScale m ω 1 z) =
      ω * ttwHamiltonian (g * m) (A / (m ^ 2 * ω ^ 3)) z := by
  simpa using dimHamiltonian_nondimScale hm hω zero_lt_one g A z

/-! ### Discrete $D_4$ dihedral symmetries -/

/-- Reflection $(X, Y, P_X, P_Y) \mapsto (-X, Y, -P_X, P_Y)$. -/
def reflectX (z : PhaseSpace) : PhaseSpace :=
  mkPhase (-posX z) (posY z) (-momX z) (momY z)

/-- Reflection $(X, Y, P_X, P_Y) \mapsto (X, -Y, P_X, -P_Y)$. -/
def reflectY (z : PhaseSpace) : PhaseSpace :=
  mkPhase (posX z) (-posY z) (momX z) (-momY z)

/-- Coordinate exchange $(X, Y, P_X, P_Y) \mapsto (Y, X, P_Y, P_X)$. -/
def exchangeXY (z : PhaseSpace) : PhaseSpace :=
  mkPhase (posY z) (posX z) (momY z) (momX z)

@[simp] lemma posX_exchangeXY (z : PhaseSpace) : posX (exchangeXY z) = posY z := posX_mkPhase ..
@[simp] lemma posY_exchangeXY (z : PhaseSpace) : posY (exchangeXY z) = posX z := posY_mkPhase ..
@[simp] lemma momX_exchangeXY (z : PhaseSpace) : momX (exchangeXY z) = momY z := momX_mkPhase ..
@[simp] lemma momY_exchangeXY (z : PhaseSpace) : momY (exchangeXY z) = momX z := momY_mkPhase ..

@[simp]
lemma dimHamiltonian_reflectX (m ω g A : ℝ) (z : PhaseSpace) :
    dimHamiltonian m ω g A (reflectX z) = dimHamiltonian m ω g A z := by
  simp [dimHamiltonian_def, reflectX]

@[simp]
lemma dimHamiltonian_reflectY (m ω g A : ℝ) (z : PhaseSpace) :
    dimHamiltonian m ω g A (reflectY z) = dimHamiltonian m ω g A z := by
  simp [dimHamiltonian_def, reflectY]

@[simp]
lemma dimHamiltonian_exchangeXY (m ω g A : ℝ) (z : PhaseSpace) :
    dimHamiltonian m ω g A (exchangeXY z) = dimHamiltonian m ω g A z := by
  simp only [dimHamiltonian_def, exchangeXY, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase]
  ring

@[simp]
lemma ttwHamiltonian_reflectX (γ κ : ℝ) (z : PhaseSpace) :
    ttwHamiltonian γ κ (reflectX z) = ttwHamiltonian γ κ z := by
  simp [ttwHamiltonian_def, reflectX]

@[simp]
lemma ttwHamiltonian_reflectY (γ κ : ℝ) (z : PhaseSpace) :
    ttwHamiltonian γ κ (reflectY z) = ttwHamiltonian γ κ z := by
  simp [ttwHamiltonian_def, reflectY]

@[simp]
lemma ttwHamiltonian_exchangeXY (γ κ : ℝ) (z : PhaseSpace) :
    ttwHamiltonian γ κ (exchangeXY z) = ttwHamiltonian γ κ z := by
  simp only [ttwHamiltonian_def, exchangeXY, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase]
  ring

@[simp]
lemma symplecticForm_reflectX (z₁ z₂ : PhaseSpace) :
    symplecticForm (reflectX z₁) (reflectX z₂) = symplecticForm z₁ z₂ := by
  simp [reflectX, symplecticForm_apply_coords]

@[simp]
lemma symplecticForm_reflectY (z₁ z₂ : PhaseSpace) :
    symplecticForm (reflectY z₁) (reflectY z₂) = symplecticForm z₁ z₂ := by
  simp [reflectY, symplecticForm_apply_coords]

@[simp]
lemma symplecticForm_exchangeXY (z₁ z₂ : PhaseSpace) :
    symplecticForm (exchangeXY z₁) (exchangeXY z₂) = symplecticForm z₁ z₂ := by
  simp only [exchangeXY, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase,
    symplecticForm_apply_coords]
  ring

/-! ### Differentiability, Hamiltonian vector fields, and nondimensionalized flow -/

private lemma hasDerivAt_inv_sq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-2 / x ^ 3) x := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h := (hasDerivAt_pow 2 x).inv hx2
  convert h using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

private def projPosX : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fst ℝ _ _)

private def projPosY : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fst ℝ _ _)

private def projMomX : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (snd ℝ _ _)

private def projMomY : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (snd ℝ _ _)

private lemma hasFDerivAt_posX (z : PhaseSpace) : HasFDerivAt posX projPosX z :=
  projPosX.hasFDerivAt

private lemma hasFDerivAt_posY (z : PhaseSpace) : HasFDerivAt posY projPosY z :=
  projPosY.hasFDerivAt

private lemma hasFDerivAt_momX (z : PhaseSpace) : HasFDerivAt momX projMomX z :=
  projMomX.hasFDerivAt

private lemma hasFDerivAt_momY (z : PhaseSpace) : HasFDerivAt momY projMomY z :=
  projMomY.hasFDerivAt

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `dimHamiltonian m ω g A` on `barrierFreeDomain`. -/
theorem contDiffOn_dimHamiltonian (m ω g A : ℝ) :
    ContDiffOn ℝ ⊤ (dimHamiltonian m ω g A) barrierFreeDomain := by
  have hX : ContDiffOn ℝ ⊤ posX barrierFreeDomain := projPosX.contDiff.contDiffOn
  have hY : ContDiffOn ℝ ⊤ posY barrierFreeDomain := projPosY.contDiff.contDiffOn
  have hPX : ContDiffOn ℝ ⊤ momX barrierFreeDomain := projMomX.contDiff.contDiffOn
  have hPY : ContDiffOn ℝ ⊤ momY barrierFreeDomain := projMomY.contDiff.contDiffOn
  have hXsq : ContDiffOn ℝ ⊤ (fun z ↦ posX z ^ 2) barrierFreeDomain := ContDiffOn.pow hX 2
  have hYsq : ContDiffOn ℝ ⊤ (fun z ↦ posY z ^ 2) barrierFreeDomain := ContDiffOn.pow hY 2
  have hPXsq : ContDiffOn ℝ ⊤ (fun z ↦ momX z ^ 2) barrierFreeDomain := ContDiffOn.pow hPX 2
  have hPYsq : ContDiffOn ℝ ⊤ (fun z ↦ momY z ^ 2) barrierFreeDomain := ContDiffOn.pow hPY 2
  have hX2 : ContDiffOn ℝ ⊤ (fun z ↦ g * (posX z ^ 2)⁻¹) barrierFreeDomain :=
    ContDiffOn.mul contDiffOn_const (ContDiffOn.inv hXsq fun z hz ↦ pow_ne_zero 2 hz.1)
  have hY2 : ContDiffOn ℝ ⊤ (fun z ↦ g * (posY z ^ 2)⁻¹) barrierFreeDomain :=
    ContDiffOn.mul contDiffOn_const (ContDiffOn.inv hYsq fun z hz ↦ pow_ne_zero 2 hz.2)
  have heq : dimHamiltonian m ω g A = fun z ↦
      ((momX z ^ 2 + momY z ^ 2) * (2 * m)⁻¹ + m * ω ^ 2 * (posX z ^ 2 + posY z ^ 2) +
        g * (posX z ^ 2)⁻¹ + g * (posY z ^ 2)⁻¹) + A * posX z ^ 2 * posY z ^ 2 := by
    ext z
    simp [dimHamiltonian_def, div_eq_mul_inv]
  rw [heq]
  exact ContDiffOn.add
    (ContDiffOn.add
      (ContDiffOn.add
        (ContDiffOn.add (ContDiffOn.mul (ContDiffOn.add hPXsq hPYsq) contDiffOn_const)
          (ContDiffOn.mul contDiffOn_const (ContDiffOn.add hXsq hYsq)))
        hX2)
      hY2)
    (ContDiffOn.mul (ContDiffOn.mul contDiffOn_const hXsq) hYsq)

/-- `dimHamiltonian m ω g A` is differentiable at every point of `barrierFreeDomain`. -/
theorem differentiableAt_dimHamiltonian (m ω g A : ℝ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    DifferentiableAt ℝ (dimHamiltonian m ω g A) z :=
  ((contDiffOn_dimHamiltonian m ω g A z hz).contDiffAt
    (isOpen_barrierFreeDomain.mem_nhds hz)).differentiableAt (by simp)

/-- Explicit Hamiltonian vector field of `dimHamiltonian m ω g A` on `barrierFreeDomain`,
encoding Hamilton's equations
$$\dot{x} = \frac{p_x}{m}, \quad \dot{y} = \frac{p_y}{m}, \quad
  \dot{p}_x = -2m\omega^2 x + \frac{2g}{x^3} - 2A x y^2, \quad
  \dot{p}_y = -2m\omega^2 y + \frac{2g}{y^3} - 2A x^2 y.$$ -/
theorem symplecticForm_hamiltonianVectorField_dimHamiltonian (m ω g A : ℝ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    symplecticForm.hamiltonianVectorField (dimHamiltonian m ω g A) z =
      mkPhase (momX z / m) (momY z / m)
        (-2 * m * ω ^ 2 * posX z + 2 * g / posX z ^ 3 - 2 * A * posX z * posY z ^ 2)
        (-2 * m * ω ^ 2 * posY z + 2 * g / posY z ^ 3 - 2 * A * posX z ^ 2 * posY z) := by
  have hdX := hasFDerivAt_posX z
  have hdY := hasFDerivAt_posY z
  have hdPX := hasFDerivAt_momX z
  have hdPY := hasFDerivAt_momY z
  have h1 := ((hdPX.pow 2).add (hdPY.pow 2)).mul_const (2 * m)⁻¹
  have h2 := ((hdX.pow 2).add (hdY.pow 2)).const_mul (m * ω ^ 2)
  have h3 := ((hasDerivAt_inv_sq hz.1).comp_hasFDerivAt z hdX).const_mul g
  have h4 := ((hasDerivAt_inv_sq hz.2).comp_hasFDerivAt z hdY).const_mul g
  have h5 := ((hdX.pow 2).const_mul A).mul (hdY.pow 2)
  have hH : HasFDerivAt (dimHamiltonian m ω g A)
      ((innerSL ℝ (!₂[2 * m * ω ^ 2 * posX z - 2 * g / posX z ^ 3 + 2 * A * posX z * posY z ^ 2,
          2 * m * ω ^ 2 * posY z - 2 * g / posY z ^ 3 + 2 * A * posX z ^ 2 * posY z] :
          EuclideanSpace ℝ (Fin 2))).coprod
        (innerSL ℝ (!₂[momX z / m, momY z / m] : EuclideanSpace ℝ (Fin 2)))) z := by
    have heq : dimHamiltonian m ω g A = fun w ↦
        ((momX w ^ 2 + momY w ^ 2) * (2 * m)⁻¹ + m * ω ^ 2 * (posX w ^ 2 + posY w ^ 2) +
          g * (posX w ^ 2)⁻¹ + g * (posY w ^ 2)⁻¹) + A * posX w ^ 2 * posY w ^ 2 := by
      ext w
      simp [dimHamiltonian_def, div_eq_mul_inv]
    rw [heq]
    refine (((h1.add h2).add h3).add h4 |>.add h5).congr_fderiv ?_
    refine ContinuousLinearMap.prod_ext ?_ ?_
    · ext w
      simp only [add_apply, comp_apply, smul_apply, coprod_apply, projPosX, projPosY,
        projMomX, projMomY, EuclideanSpace.proj, PiLp.proj_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply, innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul,
        Nat.add_one_sub_one, pow_one]
      ring
    · ext w
      simp only [add_apply, comp_apply, smul_apply, coprod_apply, projPosX, projPosY,
        projMomX, projMomY, EuclideanSpace.proj, PiLp.proj_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul,
        Nat.add_one_sub_one, pow_one]
      ring
  rw [symplecticForm, stdSymplecticForm_hamiltonianVectorField hH]
  ext i <;> fin_cases i <;> simp [mkPhase] <;> ring

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `ttwHamiltonian γ κ` on `barrierFreeDomain`. -/
theorem contDiffOn_ttwHamiltonian (γ κ : ℝ) :
    ContDiffOn ℝ ⊤ (ttwHamiltonian γ κ) barrierFreeDomain := by
  have hX : ContDiffOn ℝ ⊤ posX barrierFreeDomain := projPosX.contDiff.contDiffOn
  have hY : ContDiffOn ℝ ⊤ posY barrierFreeDomain := projPosY.contDiff.contDiffOn
  have hPX : ContDiffOn ℝ ⊤ momX barrierFreeDomain := projMomX.contDiff.contDiffOn
  have hPY : ContDiffOn ℝ ⊤ momY barrierFreeDomain := projMomY.contDiff.contDiffOn
  have hXsq : ContDiffOn ℝ ⊤ (fun z ↦ posX z ^ 2) barrierFreeDomain := ContDiffOn.pow hX 2
  have hYsq : ContDiffOn ℝ ⊤ (fun z ↦ posY z ^ 2) barrierFreeDomain := ContDiffOn.pow hY 2
  have hPXsq : ContDiffOn ℝ ⊤ (fun z ↦ momX z ^ 2) barrierFreeDomain := ContDiffOn.pow hPX 2
  have hPYsq : ContDiffOn ℝ ⊤ (fun z ↦ momY z ^ 2) barrierFreeDomain := ContDiffOn.pow hPY 2
  have hX2 : ContDiffOn ℝ ⊤ (fun z ↦ γ * (posX z ^ 2)⁻¹) barrierFreeDomain :=
    ContDiffOn.mul contDiffOn_const (ContDiffOn.inv hXsq fun z hz ↦ pow_ne_zero 2 hz.1)
  have hY2 : ContDiffOn ℝ ⊤ (fun z ↦ γ * (posY z ^ 2)⁻¹) barrierFreeDomain :=
    ContDiffOn.mul contDiffOn_const (ContDiffOn.inv hYsq fun z hz ↦ pow_ne_zero 2 hz.2)
  have heq : ttwHamiltonian γ κ = fun z ↦
      ((momX z ^ 2 + momY z ^ 2) * (2 : ℝ)⁻¹ + (posX z ^ 2 + posY z ^ 2) +
        γ * (posX z ^ 2)⁻¹ + γ * (posY z ^ 2)⁻¹) + κ * posX z ^ 2 * posY z ^ 2 := by
    ext z
    simp [ttwHamiltonian_def, div_eq_mul_inv]
  rw [heq]
  exact ContDiffOn.add
    (ContDiffOn.add
      (ContDiffOn.add
        (ContDiffOn.add (ContDiffOn.mul (ContDiffOn.add hPXsq hPYsq) contDiffOn_const)
          (ContDiffOn.add hXsq hYsq))
        hX2)
      hY2)
    (ContDiffOn.mul (ContDiffOn.mul contDiffOn_const hXsq) hYsq)

/-- `ttwHamiltonian γ κ` is differentiable at every point of `barrierFreeDomain`. -/
theorem differentiableAt_ttwHamiltonian (γ κ : ℝ) {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) :
    DifferentiableAt ℝ (ttwHamiltonian γ κ) z :=
  ((contDiffOn_ttwHamiltonian γ κ z hz).contDiffAt
    (isOpen_barrierFreeDomain.mem_nhds hz)).differentiableAt (by simp)

/-- Explicit Hamiltonian vector field of `ttwHamiltonian γ κ` on `barrierFreeDomain`, encoding
Hamilton's equations
$$\dot{X} = P_X, \quad \dot{Y} = P_Y, \quad
  \dot{P}_X = -2X + \frac{2\gamma}{X^3} - 2\kappa X Y^2, \quad
  \dot{P}_Y = -2Y + \frac{2\gamma}{Y^3} - 2\kappa X^2 Y.$$ -/
theorem symplecticForm_hamiltonianVectorField_ttwHamiltonian (γ κ : ℝ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) z =
      mkPhase (momX z) (momY z)
        (-2 * posX z + 2 * γ / posX z ^ 3 - 2 * κ * posX z * posY z ^ 2)
        (-2 * posY z + 2 * γ / posY z ^ 3 - 2 * κ * posX z ^ 2 * posY z) := by
  have hdX := hasFDerivAt_posX z
  have hdY := hasFDerivAt_posY z
  have hdPX := hasFDerivAt_momX z
  have hdPY := hasFDerivAt_momY z
  have h1 := ((hdPX.pow 2).add (hdPY.pow 2)).mul_const (2 : ℝ)⁻¹
  have h2 := (hdX.pow 2).add (hdY.pow 2)
  have h3 := ((hasDerivAt_inv_sq hz.1).comp_hasFDerivAt z hdX).const_mul γ
  have h4 := ((hasDerivAt_inv_sq hz.2).comp_hasFDerivAt z hdY).const_mul γ
  have h5 := ((hdX.pow 2).const_mul κ).mul (hdY.pow 2)
  have hH : HasFDerivAt (ttwHamiltonian γ κ)
      ((innerSL ℝ (!₂[2 * posX z - 2 * γ / posX z ^ 3 + 2 * κ * posX z * posY z ^ 2,
          2 * posY z - 2 * γ / posY z ^ 3 + 2 * κ * posX z ^ 2 * posY z] :
          EuclideanSpace ℝ (Fin 2))).coprod
        (innerSL ℝ (!₂[momX z, momY z] : EuclideanSpace ℝ (Fin 2)))) z := by
    have heq : ttwHamiltonian γ κ = fun w ↦
        ((momX w ^ 2 + momY w ^ 2) * (2 : ℝ)⁻¹ + (posX w ^ 2 + posY w ^ 2) +
          γ * (posX w ^ 2)⁻¹ + γ * (posY w ^ 2)⁻¹) + κ * posX w ^ 2 * posY w ^ 2 := by
      ext w
      simp [ttwHamiltonian_def, div_eq_mul_inv]
    rw [heq]
    refine (((h1.add h2).add h3).add h4 |>.add h5).congr_fderiv ?_
    refine ContinuousLinearMap.prod_ext ?_ ?_
    · ext w
      simp only [add_apply, comp_apply, smul_apply, coprod_apply, projPosX, projPosY,
        projMomX, projMomY, EuclideanSpace.proj, PiLp.proj_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply, innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul,
        Nat.add_one_sub_one, pow_one]
      ring
    · ext w
      simp only [add_apply, comp_apply, smul_apply, coprod_apply, projPosX, projPosY,
        projMomX, projMomY, EuclideanSpace.proj, PiLp.proj_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul,
        Nat.add_one_sub_one, pow_one]
      ring
  rw [symplecticForm, stdSymplecticForm_hamiltonianVectorField hH]
  ext i <;> fin_cases i <;> simp [mkPhase] <;> ring

private def phaseScaleLinear (cq cp : ℝ) : PhaseSpace →ₗ[ℝ] PhaseSpace where
  toFun z := mkPhase (cq * posX z) (cq * posY z) (cp * momX z) (cp * momY z)
  map_add' z w := by
    ext i <;> fin_cases i <;> simp [mkPhase, posX, posY, momX, momY, mul_add]
  map_smul' r z := by
    ext i <;> fin_cases i <;> simp [mkPhase, posX, posY, momX, momY] <;> ring

private def phaseScaleCLE {cq cp : ℝ} (hcq : cq ≠ 0) (hcp : cp ≠ 0) :
    PhaseSpace ≃L[ℝ] PhaseSpace :=
  { phaseScaleLinear cq cp with
    invFun := phaseScaleLinear cq⁻¹ cp⁻¹
    left_inv := fun z ↦ by
      apply phaseSpace_ext <;> simp [phaseScaleLinear, inv_mul_cancel_left₀ hcq,
        inv_mul_cancel_left₀ hcp]
    right_inv := fun z ↦ by
      apply phaseSpace_ext <;> simp [phaseScaleLinear, mul_inv_cancel_left₀ hcq,
        mul_inv_cancel_left₀ hcp]
    continuous_toFun := (phaseScaleLinear cq cp).continuous_of_finiteDimensional
    continuous_invFun := (phaseScaleLinear cq⁻¹ cp⁻¹).continuous_of_finiteDimensional }

/-- Equivariance of the Hamiltonian vector field under `nondimScale` and time rescaling $\omega$:
$$\omega \, \Phi\bigl(X_{\mathcal{H}(\gamma,\kappa)}(z)\bigr)
  = X_{H(m,\omega,g,A)}\bigl(\Phi(z)\bigr).$$ -/
theorem nondimScale_hamiltonianVectorField {m ω J₀ : ℝ} (hm : 0 < m) (hω : 0 < ω) (hJ₀ : 0 < J₀)
    (g A : ℝ) {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) :
    ω • nondimScale m ω J₀
      (symplecticForm.hamiltonianVectorField
        (ttwHamiltonian (g * m / J₀ ^ 2) (A * J₀ / (m ^ 2 * ω ^ 3))) z) =
    symplecticForm.hamiltonianVectorField (dimHamiltonian m ω g A) (nondimScale m ω J₀ z) := by
  set cq := Real.sqrt (J₀ / (m * ω))
  set cp := Real.sqrt (m * ω * J₀)
  have hcq_pos : 0 < cq := by positivity
  have hcp_pos : 0 < cp := by positivity
  have hcq_sq : cq ^ 2 = J₀ / (m * ω) := Real.sq_sqrt (by positivity)
  have hcp_sq : cp ^ 2 = m * ω * J₀ := Real.sq_sqrt (by positivity)
  have hprod : cq * cp = J₀ := by
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : J₀ / (m * ω) * (m * ω * J₀) = J₀ ^ 2 := by field_simp
    rw [h1, Real.sqrt_sq hJ₀.le]
  have hratio : m * ω * cq = cp := by
    apply (sq_eq_sq₀ (by positivity) hcp_pos.le).mp
    calc
      (m * ω * cq) ^ 2 = m ^ 2 * ω ^ 2 * cq ^ 2 := by ring
      _ = m ^ 2 * ω ^ 2 * (J₀ / (m * ω)) := by rw [hcq_sq]
      _ = m * ω * J₀ := by field_simp
      _ = cp ^ 2 := hcp_sq.symm
  have hz' : nondimScale m ω J₀ z ∈ barrierFreeDomain := by
    refine ⟨mul_ne_zero hcq_pos.ne' hz.1, mul_ne_zero hcq_pos.ne' hz.2⟩
  rw [symplecticForm_hamiltonianVectorField_ttwHamiltonian _ _ hz,
    symplecticForm_hamiltonianVectorField_dimHamiltonian _ _ _ _ hz']
  apply phaseSpace_ext
  · simp only [nondimScale, posX_mkPhase, momX_mkPhase]
    change ω * (cq * momX z) = cp * momX z / m
    have : cp = m * ω * cq := hratio.symm
    rw [this]
    field_simp
  · simp only [nondimScale, posY_mkPhase, momY_mkPhase]
    change ω * (cq * momY z) = cp * momY z / m
    have : cp = m * ω * cq := hratio.symm
    rw [this]
    field_simp
  · simp only [nondimScale, posX_mkPhase, posY_mkPhase, momX_mkPhase]
    change ω * (cp * (-2 * posX z + 2 * (g * m / J₀ ^ 2) / posX z ^ 3 -
        2 * (A * J₀ / (m ^ 2 * ω ^ 3)) * posX z * posY z ^ 2)) =
      -2 * m * ω ^ 2 * (cq * posX z) + 2 * g / (cq * posX z) ^ 3 -
        2 * A * (cq * posX z) * (cq * posY z) ^ 2
    have hJ : J₀ = cq * cp := hprod.symm
    have hcp_eq : cp = m * ω * cq := hratio.symm
    rw [hJ, hcp_eq]
    field_simp [hcq_pos.ne', hcp_pos.ne', hm.ne', hω.ne', hz.1]
  · simp only [nondimScale, posX_mkPhase, posY_mkPhase, momY_mkPhase]
    change ω * (cp * (-2 * posY z + 2 * (g * m / J₀ ^ 2) / posY z ^ 3 -
        2 * (A * J₀ / (m ^ 2 * ω ^ 3)) * posX z ^ 2 * posY z)) =
      -2 * m * ω ^ 2 * (cq * posY z) + 2 * g / (cq * posY z) ^ 3 -
        2 * A * (cq * posX z) ^ 2 * (cq * posY z)
    have hJ : J₀ = cq * cp := hprod.symm
    have hcp_eq : cp = m * ω * cq := hratio.symm
    rw [hJ, hcp_eq]
    field_simp [hcq_pos.ne', hcp_pos.ne', hm.ne', hω.ne', hz.2]

/-- **Dynamical equivalence under nondimensionalization**: along $x(t) = \Phi(z(\omega t))$ with
$\tau = \omega t$, $x(t)$ satisfies Hamilton's equations for `dimHamiltonian m ω g A` at time
$t$ if and only if $z(\tau)$ satisfies Hamilton's equations for
`ttwHamiltonian (g * m / J₀ ^ 2) (A * J₀ / (m ^ 2 * ω ^ 3))` at dimensionless time
$\tau = \omega t$. -/
theorem hasDerivAt_nondimScale_iff {m ω J₀ : ℝ} (hm : 0 < m) (hω : 0 < ω) (hJ₀ : 0 < J₀)
    (g A : ℝ) {z : ℝ → PhaseSpace} {τ : ℝ} (hz : z (ω * τ) ∈ barrierFreeDomain) :
    HasDerivAt (fun t ↦ nondimScale m ω J₀ (z (ω * t)))
      (symplecticForm.hamiltonianVectorField (dimHamiltonian m ω g A)
        (nondimScale m ω J₀ (z (ω * τ)))) τ ↔
    HasDerivAt z
      (symplecticForm.hamiltonianVectorField
        (ttwHamiltonian (g * m / J₀ ^ 2) (A * J₀ / (m ^ 2 * ω ^ 3))) (z (ω * τ)))
      (ω * τ) := by
  set cq := Real.sqrt (J₀ / (m * ω))
  set cp := Real.sqrt (m * ω * J₀)
  have hcq : cq ≠ 0 := by positivity
  have hcp : cp ≠ 0 := by positivity
  let e : PhaseSpace ≃L[ℝ] PhaseSpace := phaseScaleCLE hcq hcp
  have he_eq : ∀ w : PhaseSpace, e w = nondimScale m ω J₀ w := fun _ ↦ rfl
  set v := symplecticForm.hamiltonianVectorField
    (ttwHamiltonian (g * m / J₀ ^ 2) (A * J₀ / (m ^ 2 * ω ^ 3))) (z (ω * τ))
  have hv : ω • e v =
      symplecticForm.hamiltonianVectorField (dimHamiltonian m ω g A)
        (nondimScale m ω J₀ (z (ω * τ))) := by
    rw [he_eq]
    exact nondimScale_hamiltonianVectorField hm hω hJ₀ g A hz
  constructor
  · intro h
    have h1 : HasDerivAt (fun t ↦ e.symm (e (z (ω * t))))
        (e.symm (symplecticForm.hamiltonianVectorField (dimHamiltonian m ω g A)
          (nondimScale m ω J₀ (z (ω * τ))))) τ :=
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ h
    simp only [ContinuousLinearEquiv.symm_apply_apply] at h1
    have h1' : HasDerivAt (fun t ↦ z (ω * t))
        (e.symm (symplecticForm.hamiltonianVectorField (dimHamiltonian m ω g A)
          (nondimScale m ω J₀ (z (ω * τ))))) (ω⁻¹ * (ω * τ)) := by
      simpa [inv_mul_cancel_left₀ hω.ne'] using h1
    have h2 : HasDerivAt (fun s ↦ z (ω * (ω⁻¹ * s)))
        (ω⁻¹ • e.symm (symplecticForm.hamiltonianVectorField (dimHamiltonian m ω g A)
          (nondimScale m ω J₀ (z (ω * τ))))) (ω * τ) := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ω⁻¹ * s) ω⁻¹ (ω * τ) := by
        simpa using (hasDerivAt_id (ω * τ)).const_mul ω⁻¹
      exact h1'.scomp (ω * τ) hlin
    have hfun : (fun s ↦ z (ω * (ω⁻¹ * s))) = z :=
      funext fun s ↦ congrArg z (mul_inv_cancel_left₀ hω.ne' s)
    rw [hfun, ← hv, map_smul, ContinuousLinearEquiv.symm_apply_apply,
      inv_smul_smul₀ hω.ne'] at h2
    exact h2
  · intro h
    have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω τ := by
      simpa using (hasDerivAt_id τ).const_mul ω
    have hz' : HasDerivAt z v (ω * τ) := h
    have h1 : HasDerivAt (fun t ↦ z (ω * t)) (ω • v) τ :=
      hz'.scomp τ hlin
    have h2 : HasDerivAt (fun t ↦ e (z (ω * t))) (e (ω • v)) τ :=
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ h1
    rw [map_smul, hv] at h2
    exact h2

/-! ### Singular barrier confinement in invariant quadrants -/

/-- Lower bound on $X^2$ and $Y^2$ enforced by energy conservation $\mathcal{H} = h$
for $\gamma > 0$ and bounded position $X^2 + Y^2 \le M$:
$$X^2 \ge \frac{\gamma}{h + |\kappa| M^2}, \qquad Y^2 \ge \frac{\gamma}{h + |\kappa| M^2}.$$ -/
theorem pos_sq_ge_of_energy_le {γ κ h M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) (hE : ttwHamiltonian γ κ z ≤ h)
    (hb : posX z ^ 2 + posY z ^ 2 ≤ M) :
    0 < h + |κ| * M ^ 2 ∧
      γ / (h + |κ| * M ^ 2) ≤ posX z ^ 2 ∧
      γ / (h + |κ| * M ^ 2) ≤ posY z ^ 2 := by
  have hx2 : 0 < posX z ^ 2 := sq_pos_of_ne_zero hz.1
  have hy2 : 0 < posY z ^ 2 := sq_pos_of_ne_zero hz.2
  have hkin : 0 ≤ (momX z ^ 2 + momY z ^ 2) / 2 := by positivity
  have hpot : 0 ≤ posX z ^ 2 + posY z ^ 2 := by positivity
  have hgx : 0 < γ / posX z ^ 2 := div_pos hγ hx2
  have hgy : 0 < γ / posY z ^ 2 := div_pos hγ hy2
  have hquart : -(|κ| * M ^ 2) ≤ κ * posX z ^ 2 * posY z ^ 2 := by
    have hxM : posX z ^ 2 ≤ M := by linarith
    have hyM : posY z ^ 2 ≤ M := by linarith
    have hprod : posX z ^ 2 * posY z ^ 2 ≤ M ^ 2 := by nlinarith
    have h1 : |κ * posX z ^ 2 * posY z ^ 2| ≤ |κ| * M ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hx2, abs_of_pos hy2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (abs_nonneg κ)
    exact (abs_le.mp h1).1
  have hsum : γ / posX z ^ 2 + γ / posY z ^ 2 ≤ h + |κ| * M ^ 2 := by
    have := ttwHamiltonian_def γ κ z
    linarith
  have hden : 0 < h + |κ| * M ^ 2 := by linarith
  refine ⟨hden, ?_, ?_⟩
  · rw [div_le_iff₀ hden]
    have h1 : γ / posX z ^ 2 ≤ h + |κ| * M ^ 2 := by linarith
    rw [div_le_iff₀ hx2] at h1
    linarith
  · rw [div_le_iff₀ hden]
    have h1 : γ / posY z ^ 2 ≤ h + |κ| * M ^ 2 := by linarith
    rw [div_le_iff₀ hy2] at h1
    linarith

private lemma sign_preserved_on_connected {f : ℝ → ℝ} {s : Set ℝ} (hs : IsConnected s)
    (hf : ContinuousOn f s) (hne : ∀ τ ∈ s, f τ ≠ 0) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hf₀ : 0 < f t₀) : 0 < f t := by
  have hsub : (Set.univ : Set s) ⊆ {x : s | 0 < f x} ∪ {x : s | f x < 0} := by
    rintro ⟨τ, hτ⟩ _
    exact (lt_or_gt_of_ne (hne τ hτ).symm).imp id id
  have ho1 : IsOpen {x : s | 0 < f x} := isOpen_lt continuous_const hf.domRestrict
  have ho2 : IsOpen {x : s | f x < 0} := isOpen_lt hf.domRestrict continuous_const
  have hdisj : Disjoint {x : s | 0 < f x} {x : s | f x < 0} :=
    Set.disjoint_left.2 fun x (h1 : 0 < f x) (h2 : f x < 0) ↦ lt_asymm h1 h2
  let _ : ConnectedSpace s := Subtype.connectedSpace hs
  have hleft := isPreconnected_univ.subset_left_of_subset_union
    ho1 ho2 hdisj hsub ⟨⟨t₀, ht₀⟩, Set.mem_univ _, hf₀⟩
  exact hleft (Set.mem_univ ⟨t, ht⟩)

/-- **Quadrant invariance under singular barriers**: any continuous curve
$z : \mathbb{R} \to \text{PhaseSpace}$ on a connected time interval $s$ with $t_0 \in s$,
$z(t_0) \in \text{quadrant } \sigma_1 \, \sigma_2$, and $z(t) \in \text{barrierFreeDomain}$
for all $t \in s$ remains in $\text{quadrant } \sigma_1 \, \sigma_2$ for all $t \in s$. -/
theorem quadrant_invariant_of_mem_barrierFreeDomain {σ₁ σ₂ : ℝ} {z : ℝ → PhaseSpace}
    {s : Set ℝ} (hs : IsConnected s) (hcont : ContinuousOn (fun t ↦ (posX (z t), posY (z t))) s)
    (hbf : ∀ t ∈ s, z t ∈ barrierFreeDomain) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hz₀ : z t₀ ∈ quadrant σ₁ σ₂) :
    z t ∈ quadrant σ₁ σ₂ := by
  have hσ₁ : σ₁ ≠ 0 := left_ne_zero_of_mul hz₀.1.ne'
  have hσ₂ : σ₂ ≠ 0 := left_ne_zero_of_mul hz₀.2.ne'
  exact ⟨sign_preserved_on_connected hs
      (continuousOn_const.mul (continuous_fst.comp_continuousOn hcont))
      (fun τ hτ ↦ mul_ne_zero hσ₁ (hbf τ hτ).1) ht₀ ht hz₀.1,
    sign_preserved_on_connected hs
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hcont))
      (fun τ hτ ↦ mul_ne_zero hσ₂ (hbf τ hτ).2) ht₀ ht hz₀.2⟩

private lemma energy_const_on_Ioo {γ κ a b : ℝ} {z : ℝ → PhaseSpace}
    (hbf : ∀ τ ∈ Set.Ioo a b, z τ ∈ barrierFreeDomain)
    (hode : ∀ τ ∈ Set.Ioo a b,
      HasDerivAt z (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (z τ)) τ) :
    ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, ttwHamiltonian γ κ (z u) = ttwHamiltonian γ κ (z v) := by
  intro u hu v hv
  refine IsOpen.is_const_of_deriv_eq_zero (𝕜 := ℝ) (G := ℝ)
    (f := fun t ↦ ttwHamiltonian γ κ (z t)) isOpen_Ioo isPreconnected_Ioo ?_ ?_ hu hv
  · intro τ hτ
    have hd : HasDerivAt (fun t ↦ ttwHamiltonian γ κ (z t))
        (fderiv ℝ (ttwHamiltonian γ κ) (z τ)
          (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (z τ))) τ :=
      (differentiableAt_ttwHamiltonian γ κ (hbf τ hτ)).hasFDerivAt.comp_hasDerivAt τ (hode τ hτ)
    exact hd.differentiableAt.differentiableWithinAt
  · intro τ hτ
    have hd : HasDerivAt (fun t ↦ ttwHamiltonian γ κ (z t))
        (fderiv ℝ (ttwHamiltonian γ κ) (z τ)
          (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (z τ))) τ :=
      (differentiableAt_ttwHamiltonian γ κ (hbf τ hτ)).hasFDerivAt.comp_hasDerivAt τ (hode τ hτ)
    rw [hd.deriv, symplecticForm.fderiv_apply_hamiltonianVectorField]
    simp

private lemma barrierFree_on_Icc_of_left {γ κ t₀ t₁ : ℝ} (hγ : 0 < γ) (hlt : t₀ < t₁)
    {z : ℝ → PhaseSpace} {s : Set ℝ} (hsub : Set.Icc t₀ t₁ ⊆ s)
    (hcont : ContinuousOn z s)
    (hode : ∀ τ ∈ s, z τ ∈ barrierFreeDomain →
      HasDerivAt z (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (z τ)) τ)
    (hz₀ : z t₀ ∈ barrierFreeDomain) :
    ∀ τ ∈ Set.Icc t₀ t₁, z τ ∈ barrierFreeDomain := by
  by_contra! hnot
  rcases hnot with ⟨t₂, ht₂_Icc, ht₂_not⟩
  let F : Set ℝ := Set.Icc t₀ t₁ ∩ {τ | z τ ∉ barrierFreeDomain}
  have hcont_Icc : ContinuousOn z (Set.Icc t₀ t₁) := hcont.mono hsub
  have hF_closed : IsClosed F :=
    hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isOpen_barrierFreeDomain.isClosed_compl
  have hF_compact : IsCompact F :=
    isCompact_Icc.of_isClosed_subset hF_closed Set.inter_subset_left
  have hF_ne : F.Nonempty := ⟨t₂, ht₂_Icc, ht₂_not⟩
  set t_star := sInf F
  have ht_star_mem : t_star ∈ F := hF_compact.sInf_mem hF_ne
  have ht_star_Icc : t_star ∈ Set.Icc t₀ t₁ := ht_star_mem.1
  have ht_star_not : z t_star ∉ barrierFreeDomain := ht_star_mem.2
  have ht₀_lt : t₀ < t_star := by
    refine lt_of_le_of_ne ht_star_Icc.1 ?_
    intro h_eq
    exact ht_star_not (h_eq ▸ hz₀)
  have hbf_Ico : ∀ τ ∈ Set.Ico t₀ t_star, z τ ∈ barrierFreeDomain := by
    intro τ hτ
    by_contra hτ_not
    have hτ_F : τ ∈ F := ⟨⟨hτ.1, hτ.2.le.trans ht_star_Icc.2⟩, hτ_not⟩
    exact not_le.mpr hτ.2 (csInf_le hF_compact.bddBelow hτ_F)
  have henergy : ∀ τ ∈ Set.Ico t₀ t_star, ttwHamiltonian γ κ (z τ) = ttwHamiltonian γ κ (z t₀) := by
    have hconst := energy_const_on_Ioo (fun τ hτ ↦ hbf_Ico τ ⟨hτ.1.le, hτ.2⟩)
      (fun τ hτ ↦ hode τ (hsub ⟨hτ.1.le, hτ.2.le.trans ht_star_Icc.2⟩)
        (hbf_Ico τ ⟨hτ.1.le, hτ.2⟩))
    have ht₀_cl : t₀ ∈ closure (Set.Ioo t₀ t_star) := by
      rw [closure_Ioo ht₀_lt.ne]
      exact Set.left_mem_Icc.mpr ht₀_lt.le
    have : Filter.NeBot (nhdsWithin t₀ (Set.Ioo t₀ t_star)) :=
      mem_closure_iff_nhdsWithin_neBot.mp ht₀_cl
    have ht₀_tendsto : Filter.Tendsto (fun u ↦ ttwHamiltonian γ κ (z u))
        (nhdsWithin t₀ (Set.Ioo t₀ t_star)) (nhds (ttwHamiltonian γ κ (z t₀))) := by
      refine (differentiableAt_ttwHamiltonian γ κ hz₀).continuousAt.tendsto.comp ?_
      exact (hcont t₀ (hsub (Set.left_mem_Icc.mpr hlt.le))).mono_left
        (nhdsWithin_mono t₀ (fun u hu ↦ hsub ⟨hu.1.le, hu.2.le.trans ht_star_Icc.2⟩))
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with h_eq | hlt_τ
    · rw [← h_eq]
    · have hτ_Ioo : τ ∈ Set.Ioo t₀ t_star := ⟨hlt_τ, hτ.2⟩
      have h_ev : (fun u ↦ ttwHamiltonian γ κ (z u)) =ᶠ[nhdsWithin t₀ (Set.Ioo t₀ t_star)]
          fun _ ↦ ttwHamiltonian γ κ (z τ) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hconst u hu τ hτ_Ioo
      have hconst_tendsto : Filter.Tendsto (fun u ↦ ttwHamiltonian γ κ (z u))
          (nhdsWithin t₀ (Set.Ioo t₀ t_star)) (nhds (ttwHamiltonian γ κ (z τ))) :=
        tendsto_const_nhds.congr' h_ev.symm
      exact tendsto_nhds_unique hconst_tendsto ht₀_tendsto
  let rSq : ℝ → ℝ := fun u ↦ posX (z u) ^ 2 + posY (z u) ^ 2
  have hrSq_cont : ContinuousOn rSq (Set.Icc t₀ t_star) := by
    have hz_sub : ContinuousOn z (Set.Icc t₀ t_star) :=
      hcont.mono (fun u hu ↦ hsub ⟨hu.1, hu.2.trans ht_star_Icc.2⟩)
    exact ((projPosX.continuous.comp_continuousOn hz_sub).pow 2).add
      ((projPosY.continuous.comp_continuousOn hz_sub).pow 2)
  rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht₀_lt.le) hrSq_cont with
    ⟨u_max, _, hu_max⟩
  set M := rSq u_max
  have hM : 0 ≤ M := by
    dsimp only [M, rSq]
    positivity
  set h := ttwHamiltonian γ κ (z t₀)
  set c := γ / (h + |κ| * M ^ 2)
  have hc_pos : 0 < c :=
    div_pos hγ (pos_sq_ge_of_energy_le hγ hM hz₀ le_rfl (hu_max (Set.left_mem_Icc.mpr ht₀_lt.le))).1
  have hbound : ∀ τ ∈ Set.Ico t₀ t_star, c ≤ posX (z τ) ^ 2 ∧ c ≤ posY (z τ) ^ 2 := by
    intro τ hτ
    have hpos := pos_sq_ge_of_energy_le hγ hM (hbf_Ico τ hτ) (henergy τ hτ).le
      (hu_max ⟨hτ.1, hτ.2.le⟩)
    exact ⟨hpos.2.1, hpos.2.2⟩
  have ht_star_cl : t_star ∈ closure (Set.Ico t₀ t_star) := by
    rw [closure_Ico ht₀_lt.ne]
    exact Set.right_mem_Icc.mpr ht₀_lt.le
  have : Filter.NeBot (nhdsWithin t_star (Set.Ico t₀ t_star)) :=
    mem_closure_iff_nhdsWithin_neBot.mp ht_star_cl
  have hz_tendsto : Filter.Tendsto z (nhdsWithin t_star (Set.Ico t₀ t_star)) (nhds (z t_star)) :=
    (hcont t_star (hsub ht_star_Icc)).mono_left
      (nhdsWithin_mono t_star (fun u hu ↦ hsub ⟨hu.1, hu.2.le.trans ht_star_Icc.2⟩))
  have hx_lim : c ≤ posX (z t_star) ^ 2 := by
    refine ge_of_tendsto (((projPosX.continuous.pow 2).tendsto (z t_star)).comp hz_tendsto) ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hbound τ hτ).1
  have hy_lim : c ≤ posY (z t_star) ^ 2 := by
    refine ge_of_tendsto (((projPosY.continuous.pow 2).tendsto (z t_star)).comp hz_tendsto) ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hbound τ hτ).2
  have hx_ne : posX (z t_star) ≠ 0 := by
    intro hx0
    rw [hx0, sq, mul_zero] at hx_lim
    linarith
  have hy_ne : posY (z t_star) ≠ 0 := by
    intro hy0
    rw [hy0, sq, mul_zero] at hy_lim
    linarith
  exact ht_star_not ⟨hx_ne, hy_ne⟩

private lemma barrierFree_on_Icc_of_right {γ κ t₁ t₀ : ℝ} (hγ : 0 < γ) (hlt : t₁ < t₀)
    {z : ℝ → PhaseSpace} {s : Set ℝ} (hsub : Set.Icc t₁ t₀ ⊆ s)
    (hcont : ContinuousOn z s)
    (hode : ∀ τ ∈ s, z τ ∈ barrierFreeDomain →
      HasDerivAt z (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (z τ)) τ)
    (hz₀ : z t₀ ∈ barrierFreeDomain) :
    ∀ τ ∈ Set.Icc t₁ t₀, z τ ∈ barrierFreeDomain := by
  by_contra! hnot
  rcases hnot with ⟨t₂, ht₂_Icc, ht₂_not⟩
  let F : Set ℝ := Set.Icc t₁ t₀ ∩ {τ | z τ ∉ barrierFreeDomain}
  have hcont_Icc : ContinuousOn z (Set.Icc t₁ t₀) := hcont.mono hsub
  have hF_closed : IsClosed F :=
    hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isOpen_barrierFreeDomain.isClosed_compl
  have hF_compact : IsCompact F :=
    isCompact_Icc.of_isClosed_subset hF_closed Set.inter_subset_left
  have hF_ne : F.Nonempty := ⟨t₂, ht₂_Icc, ht₂_not⟩
  set t_star := sSup F
  have ht_star_mem : t_star ∈ F := hF_compact.sSup_mem hF_ne
  have ht_star_Icc : t_star ∈ Set.Icc t₁ t₀ := ht_star_mem.1
  have ht_star_not : z t_star ∉ barrierFreeDomain := ht_star_mem.2
  have ht_star_lt : t_star < t₀ := by
    refine lt_of_le_of_ne ht_star_Icc.2 ?_
    intro h_eq
    exact ht_star_not (h_eq ▸ hz₀)
  have hbf_Ioc : ∀ τ ∈ Set.Ioc t_star t₀, z τ ∈ barrierFreeDomain := by
    intro τ hτ
    by_contra hτ_not
    have hτ_F : τ ∈ F := ⟨⟨ht_star_Icc.1.trans hτ.1.le, hτ.2⟩, hτ_not⟩
    exact not_le.mpr hτ.1 (le_csSup hF_compact.bddAbove hτ_F)
  have henergy : ∀ τ ∈ Set.Ioc t_star t₀, ttwHamiltonian γ κ (z τ) = ttwHamiltonian γ κ (z t₀) := by
    have hconst := energy_const_on_Ioo (fun τ hτ ↦ hbf_Ioc τ ⟨hτ.1, hτ.2.le⟩)
      (fun τ hτ ↦ hode τ (hsub ⟨ht_star_Icc.1.trans hτ.1.le, hτ.2.le⟩)
        (hbf_Ioc τ ⟨hτ.1, hτ.2.le⟩))
    have ht₀_cl : t₀ ∈ closure (Set.Ioo t_star t₀) := by
      rw [closure_Ioo ht_star_lt.ne]
      exact Set.right_mem_Icc.mpr ht_star_lt.le
    have : Filter.NeBot (nhdsWithin t₀ (Set.Ioo t_star t₀)) :=
      mem_closure_iff_nhdsWithin_neBot.mp ht₀_cl
    have ht₀_tendsto : Filter.Tendsto (fun u ↦ ttwHamiltonian γ κ (z u))
        (nhdsWithin t₀ (Set.Ioo t_star t₀)) (nhds (ttwHamiltonian γ κ (z t₀))) := by
      refine (differentiableAt_ttwHamiltonian γ κ hz₀).continuousAt.tendsto.comp ?_
      exact (hcont t₀ (hsub (Set.right_mem_Icc.mpr hlt.le))).mono_left
        (nhdsWithin_mono t₀ (fun u hu ↦ hsub ⟨ht_star_Icc.1.trans hu.1.le, hu.2.le⟩))
    intro τ hτ
    rcases eq_or_lt_of_le hτ.2 with h_eq | hlt_τ
    · rw [h_eq]
    · have hτ_Ioo : τ ∈ Set.Ioo t_star t₀ := ⟨hτ.1, hlt_τ⟩
      have h_ev : (fun u ↦ ttwHamiltonian γ κ (z u)) =ᶠ[nhdsWithin t₀ (Set.Ioo t_star t₀)]
          fun _ ↦ ttwHamiltonian γ κ (z τ) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact hconst u hu τ hτ_Ioo
      have hconst_tendsto : Filter.Tendsto (fun u ↦ ttwHamiltonian γ κ (z u))
          (nhdsWithin t₀ (Set.Ioo t_star t₀)) (nhds (ttwHamiltonian γ κ (z τ))) :=
        tendsto_const_nhds.congr' h_ev.symm
      exact tendsto_nhds_unique hconst_tendsto ht₀_tendsto
  let rSq : ℝ → ℝ := fun u ↦ posX (z u) ^ 2 + posY (z u) ^ 2
  have hrSq_cont : ContinuousOn rSq (Set.Icc t_star t₀) := by
    have hz_sub : ContinuousOn z (Set.Icc t_star t₀) :=
      hcont.mono (fun u hu ↦ hsub ⟨ht_star_Icc.1.trans hu.1, hu.2⟩)
    exact ((projPosX.continuous.comp_continuousOn hz_sub).pow 2).add
      ((projPosY.continuous.comp_continuousOn hz_sub).pow 2)
  rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ht_star_lt.le) hrSq_cont with
    ⟨u_max, _, hu_max⟩
  set M := rSq u_max
  have hM : 0 ≤ M := by
    dsimp only [M, rSq]
    positivity
  set h := ttwHamiltonian γ κ (z t₀)
  set c := γ / (h + |κ| * M ^ 2)
  have hc_pos : 0 < c :=
    div_pos hγ
      (pos_sq_ge_of_energy_le hγ hM hz₀ le_rfl (hu_max (Set.right_mem_Icc.mpr ht_star_lt.le))).1
  have hbound : ∀ τ ∈ Set.Ioc t_star t₀, c ≤ posX (z τ) ^ 2 ∧ c ≤ posY (z τ) ^ 2 := by
    intro τ hτ
    have hpos := pos_sq_ge_of_energy_le hγ hM (hbf_Ioc τ hτ) (henergy τ hτ).le
      (hu_max ⟨hτ.1.le, hτ.2⟩)
    exact ⟨hpos.2.1, hpos.2.2⟩
  have ht_star_cl : t_star ∈ closure (Set.Ioc t_star t₀) := by
    rw [closure_Ioc ht_star_lt.ne]
    exact Set.left_mem_Icc.mpr ht_star_lt.le
  have : Filter.NeBot (nhdsWithin t_star (Set.Ioc t_star t₀)) :=
    mem_closure_iff_nhdsWithin_neBot.mp ht_star_cl
  have hz_tendsto : Filter.Tendsto z (nhdsWithin t_star (Set.Ioc t_star t₀)) (nhds (z t_star)) :=
    (hcont t_star (hsub ht_star_Icc)).mono_left
      (nhdsWithin_mono t_star (fun u hu ↦ hsub ⟨ht_star_Icc.1.trans hu.1.le, hu.2⟩))
  have hx_lim : c ≤ posX (z t_star) ^ 2 := by
    refine ge_of_tendsto (((projPosX.continuous.pow 2).tendsto (z t_star)).comp hz_tendsto) ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hbound τ hτ).1
  have hy_lim : c ≤ posY (z t_star) ^ 2 := by
    refine ge_of_tendsto (((projPosY.continuous.pow 2).tendsto (z t_star)).comp hz_tendsto) ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (hbound τ hτ).2
  have hx_ne : posX (z t_star) ≠ 0 := by
    intro hx0
    rw [hx0, sq, mul_zero] at hx_lim
    linarith
  have hy_ne : posY (z t_star) ≠ 0 := by
    intro hy0
    rw [hy0, sq, mul_zero] at hy_lim
    linarith
  exact ht_star_not ⟨hx_ne, hy_ne⟩

/-- **Dynamical singular-barrier confinement for $\gamma > 0$**: along any continuous
trajectory $z : \mathbb{R} \to \text{PhaseSpace}$ on a convex time domain $s$ solving
Hamilton's equations for `ttwHamiltonian γ κ` whenever $z(t) \in \text{barrierFreeDomain}$,
energy conservation prevents $X(t)$ or $Y(t)$ from reaching the singular axes $X = 0$ or
$Y = 0$; consequently, a trajectory starting in `quadrant σ₁ σ₂` at $t_0 \in s$ remains in
`quadrant σ₁ σ₂` for all $t \in s$. -/
theorem quadrant_invariant_of_hamiltonian_flow {γ κ σ₁ σ₂ : ℝ} (hγ : 0 < γ)
    {z : ℝ → PhaseSpace} {s : Set ℝ} (hs : Convex ℝ s)
    (hcont : ContinuousOn z s)
    (hode : ∀ t ∈ s, z t ∈ barrierFreeDomain →
      HasDerivAt z (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (z t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) (hz₀ : z t₀ ∈ quadrant σ₁ σ₂) :
    z t ∈ quadrant σ₁ σ₂ := by
  have hz₀_bf : z t₀ ∈ barrierFreeDomain := quadrant_subset_barrierFreeDomain hz₀
  have hbf : ∀ τ ∈ s, z τ ∈ barrierFreeDomain := by
    intro τ hτ
    rcases lt_trichotomy τ t₀ with hlt | rfl | hgt
    · exact barrierFree_on_Icc_of_right hγ hlt (hs.ordConnected.out hτ ht₀) hcont hode hz₀_bf τ
        (Set.left_mem_Icc.mpr hlt.le)
    · exact hz₀_bf
    · exact barrierFree_on_Icc_of_left hγ hgt (hs.ordConnected.out ht₀ hτ) hcont hode hz₀_bf τ
        (Set.right_mem_Icc.mpr hgt.le)
  have hxy_cont : ContinuousOn (fun τ ↦ (posX (z τ), posY (z τ))) s :=
    (projPosX.continuous.comp_continuousOn hcont).prodMk
      (projPosY.continuous.comp_continuousOn hcont)
  exact quadrant_invariant_of_mem_barrierFreeDomain (hs.isConnected ⟨t₀, ht₀⟩) hxy_cont
    hbf ht₀ ht hz₀

end Papers.arxiv_2606_22322
