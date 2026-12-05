module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Neuman, Miloslav Capek, Lukas
   Jelinek, "Multiport Antenna Q-factor", arXiv:2605.12564 (v1),
   https://arxiv.org/abs/2605.12564v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12564/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Multiport Antenna Bandwidth, Radiation Q-Factor, and Power Wave Operators

This module formalizes the foundational definitions and algebraic identities for multiport
antenna bandwidth, radiation Q-factor, port-level matrix reduction, and incident/reflected
power wave operators.

## Main declarations

* `Papers.arxiv_2605_12564.tarc`: total active reflection coefficient $\Gamma^{\mathrm{t}} =
  \sqrt{1 - \eta}$.
* `Papers.arxiv_2605_12564.bandwidthSet`: operating bandwidth set
  $B = \{\omega \in \mathbb{R} \mid \Gamma^{\mathrm{t}}(\omega) < \Gamma^{\mathrm{t}}_{\max}\}$.
* `Papers.arxiv_2605_12564.fractionalBandwidth`: fractional bandwidth
  $(\omega_+ - \omega_-) / \omega_0$.
* `Papers.arxiv_2605_12564.radiationQ`: radiation Q-factor
  $2 \omega_0 \max(W_{\mathrm{m}}, W_{\mathrm{e}}) / P_{\mathrm{rad}}$.
* `Papers.arxiv_2605_12564.impedanceQ`: single-port impedance Q-factor
  $\omega_0 \Vert Z'(\omega_0)\Vert / (2 R(\omega_0))$.
* `Papers.arxiv_2605_12564.radiationQ_eq_mom`: quadratic-form decomposition of the radiation
  Q-factor into stored-energy and reactive-power terms.
* `Papers.arxiv_2605_12564.radiationQ_eq_port`: port-level reduction of the radiation Q-factor.
* `Papers.arxiv_2605_12564.portAdmittance_decomp_of_impedance`: Hermitian decomposition
  $\mathbf{y}_0 = \mathbf{g}_0 + \mathrm{i}\mathbf{b}_0$ from $\mathbf{Z}_0 = \mathbf{R}_0 +
  \mathrm{i}\mathbf{X}_0$ and $\mathbf{Z}_0 \mathbf{Y}_0 = \mathbf{I}$.
* `Papers.arxiv_2605_12564.norm_sq_incident_sub_reflected`: net active power balance
  $\Vert \mathbf{k}_{\mathrm{i}} \mathbf{v} \Vert^2 -
  \Vert \mathbf{k}_{\mathrm{r}} \mathbf{v} \Vert^2 = \mathrm{Re}(\mathbf{v}^{\mathrm{H}}
  \mathbf{y} \mathbf{v})$.
* `Papers.arxiv_2605_12564.lossless_tarc_eq_norm_ratio`: exact TARC expression
  $\Gamma^{\mathrm{t}} = \Vert \mathbf{k}_{\mathrm{r}} \mathbf{v} \Vert /
  \Vert \mathbf{k}_{\mathrm{i}} \mathbf{v} \Vert$ for lossless multiport antennas.
* `Papers.arxiv_2605_12564.singlePort_lossless_tarc_eq_reflection_coeff`: single-port lossless
  TARC reduction $\Gamma^{\mathrm{t}} = \lvert (Z - R_0) / (Z + R_0) \rvert$.

## Source correspondence

* Section II (`sec:Bandwidth`, `eq:TARC`, `eq:FBW`, `eq:RadiationQ`, `eq:ImpedanceQ`) of
  `main.tex` (`arXiv:2605.12564v1`).
* Section III (`sec:PortOperators`, `eq:RadiationQMoM`, `eq:RadiationQPort`) of
  `main.tex` (`arXiv:2605.12564v1`).
* Section IV (`sec:TARCApproximation`, `eq:Avec`, `eq:Bvec`) of
  `main.tex` (`arXiv:2605.12564v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12564

open scoped Matrix ComplexConjugate

/-- Total active reflection coefficient (TARC) $\Gamma^{\mathrm{t}} = \sqrt{1 - \eta}$ expressed
in terms of total antenna efficiency $\eta$. -/
noncomputable def tarc (η : ℝ) : ℝ :=
  Real.sqrt (1 - η)

theorem tarc_def (η : ℝ) : tarc η = Real.sqrt (1 - η) := rfl

/-- Antenna bandwidth set $B = \{\omega \in \mathbb{R} \mid \Gamma^{\mathrm{t}}(\omega) <
\Gamma^{\mathrm{t}}_{\max}\}$ defined by a maximal allowed TARC threshold
$\Gamma^{\mathrm{t}}_{\max}$. -/
def bandwidthSet (Γt : ℝ → ℝ) (tarcMax : ℝ) : Set ℝ :=
  {ω : ℝ | Γt ω < tarcMax}

theorem bandwidthSet_def (Γt : ℝ → ℝ) (tarcMax : ℝ) :
    bandwidthSet Γt tarcMax = {ω : ℝ | Γt ω < tarcMax} := rfl

@[simp]
theorem mem_bandwidthSet_iff {Γt : ℝ → ℝ} {tarcMax ω : ℝ} :
    ω ∈ bandwidthSet Γt tarcMax ↔ Γt ω < tarcMax := Iff.rfl

/-- Fractional bandwidth $F = (\omega_+ - \omega_-) / \omega_0$ around center frequency
$\omega_0$. -/
noncomputable def fractionalBandwidth (ω_minus ω_plus ω₀ : ℝ) : ℝ :=
  (ω_plus - ω_minus) / ω₀

theorem fractionalBandwidth_def (ω_minus ω_plus ω₀ : ℝ) :
    fractionalBandwidth ω_minus ω_plus ω₀ = (ω_plus - ω_minus) / ω₀ := rfl

/-- Radiation Q-factor $Q_{\mathrm{rad}} = 2 \omega_0 \max(W_{\mathrm{m}}, W_{\mathrm{e}}) /
P_{\mathrm{rad}}$ from stored magnetic energy $W_{\mathrm{m}}$, stored electric energy
$W_{\mathrm{e}}$, and cycle-mean radiated power $P_{\mathrm{rad}}$. -/
noncomputable def radiationQ (ω₀ W_m W_e P_rad : ℝ) : ℝ :=
  2 * ω₀ * max W_m W_e / P_rad

theorem radiationQ_def (ω₀ W_m W_e P_rad : ℝ) :
    radiationQ ω₀ W_m W_e P_rad = 2 * ω₀ * max W_m W_e / P_rad := rfl

/-- Single-port impedance Q-factor $Q_Z = \omega_0 \Vert Z'(\omega_0)\Vert / (2 R(\omega_0))$. -/
noncomputable def impedanceQ (ω₀ : ℝ) (Z' : ℂ) (R₀ : ℝ) : ℝ :=
  ω₀ * ‖Z'‖ / (2 * R₀)

theorem impedanceQ_def (ω₀ : ℝ) (Z' : ℂ) (R₀ : ℝ) :
    impedanceQ ω₀ Z' R₀ = ω₀ * ‖Z'‖ / (2 * R₀) := rfl

/-- Complex Hermitian quadratic form $x^{\mathrm{H}} M x$ for a matrix $M \in \mathbb{C}^{N
\times N}$ and vector $x \in \mathbb{C}^N$. -/
def hermQuadForm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) : ℂ :=
  star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x)

theorem hermQuadForm_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    hermQuadForm M x = star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x) := rfl

/-- The complex conjugate of a Hermitian quadratic form $x^{\mathrm{H}} M x$ equals
$x^{\mathrm{H}} M^{\mathrm{H}} x$. -/
theorem star_hermQuadForm {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    star (hermQuadForm M x) = hermQuadForm Mᴴ x := by
  simp only [hermQuadForm_def, dotProduct, star_sum, star_mul', Matrix.mulVec,
    Matrix.conjTranspose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, star_star]
  ring

/-- For a Hermitian matrix $M$, the quadratic form $x^{\mathrm{H}} M x$ is purely real. -/
theorem hermQuadForm_im_eq_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (x : EuclideanSpace ℂ (Fin N)) :
    (hermQuadForm M x).im = 0 := by
  have hstar : star (hermQuadForm M x) = hermQuadForm M x := by
    rw [star_hermQuadForm, hM.eq]
  have him : -(hermQuadForm M x).im = (hermQuadForm M x).im := by
    simpa [Complex.conj_im] using congrArg Complex.im hstar
  linarith

/-- For a Hermitian matrix $M$, $x^{\mathrm{H}} M x = \mathrm{Re}(x^{\mathrm{H}} M x)$. -/
theorem hermQuadForm_eq_re {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (x : EuclideanSpace ℂ (Fin N)) :
    hermQuadForm M x = ((hermQuadForm M x).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [hermQuadForm_im_eq_zero hM]

/-- Cycle-mean radiated power $P_{\mathrm{rad}} = \frac{1}{2}\mathrm{Re}(x^{\mathrm{H}} R
x)$. -/
noncomputable def radiatedPower {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * (hermQuadForm R x).re

theorem radiatedPower_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    radiatedPower R x = (1 / 2 : ℝ) * (hermQuadForm R x).re := rfl

/-- Cycle-mean reactive power $P_{\mathrm{react}} = \frac{1}{2}\mathrm{Re}(x^{\mathrm{H}}
X x)$. -/
noncomputable def reactivePower {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (1 / 2 : ℝ) * (hermQuadForm X x).re

theorem reactivePower_def {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    reactivePower X x = (1 / 2 : ℝ) * (hermQuadForm X x).re := rfl

/-- Cycle-mean stored magnetic energy
$W_{\mathrm{m}} = \frac{1}{8\omega}\mathrm{Re}(x^{\mathrm{H}} (\omega W + X) x)$. -/
noncomputable def storedMagneticEnergy {N : ℕ} (ω : ℝ) (W X : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (1 / (8 * ω)) * (hermQuadForm ((ω : ℂ) • W + X) x).re

theorem storedMagneticEnergy_def {N : ℕ} (ω : ℝ) (W X : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    storedMagneticEnergy ω W X x =
      (1 / (8 * ω)) * (hermQuadForm ((ω : ℂ) • W + X) x).re := rfl

/-- Cycle-mean stored electric energy
$W_{\mathrm{e}} = \frac{1}{8\omega}\mathrm{Re}(x^{\mathrm{H}} (\omega W - X) x)$. -/
noncomputable def storedElectricEnergy {N : ℕ} (ω : ℝ) (W X : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (1 / (8 * ω)) * (hermQuadForm ((ω : ℂ) • W - X) x).re

theorem storedElectricEnergy_def {N : ℕ} (ω : ℝ) (W X : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    storedElectricEnergy ω W X x =
      (1 / (8 * ω)) * (hermQuadForm ((ω : ℂ) • W - X) x).re := rfl

private theorem hermQuadForm_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    hermQuadForm (A + B) x = hermQuadForm A x + hermQuadForm B x := by
  simp [hermQuadForm_def, Matrix.add_mulVec, dotProduct_add]

private theorem hermQuadForm_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    hermQuadForm (A - B) x = hermQuadForm A x - hermQuadForm B x := by
  simp [hermQuadForm_def, Matrix.sub_mulVec, dotProduct_sub]

private theorem hermQuadForm_smul {N : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    hermQuadForm (c • A) x = c * hermQuadForm A x := by
  simp [hermQuadForm_def, Matrix.smul_mulVec, dotProduct_smul]

private theorem hermQuadForm_real_smul {N : ℕ} (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    hermQuadForm (r • A) x = r • hermQuadForm A x := by
  simp [hermQuadForm_def, Matrix.smul_mulVec, dotProduct_smul]

/-- Quadratic-form formula for the radiation Q-factor:
$$Q_{\mathrm{rad}} = \frac{\omega}{2}\frac{\mathrm{Re}(x^{\mathrm{H}} W x)}
{\mathrm{Re}(x^{\mathrm{H}} R x)} +
\frac{1}{2}\frac{\lvert\mathrm{Re}(x^{\mathrm{H}} X x)\rvert}
{\mathrm{Re}(x^{\mathrm{H}} R x)}.$$ -/
theorem radiationQ_eq_mom {N : ℕ} {ω : ℝ} (hω : 0 < ω)
    (R X W : Matrix (Fin N) (Fin N) ℂ) (x : EuclideanSpace ℂ (Fin N))
    (hR : (hermQuadForm R x).re ≠ 0) :
    radiationQ ω (storedMagneticEnergy ω W X x) (storedElectricEnergy ω W X x)
      (radiatedPower R x) =
      (ω / 2) * ((hermQuadForm W x).re / (hermQuadForm R x).re) +
        (1 / 2) * (|(hermQuadForm X x).re| / (hermQuadForm R x).re) := by
  have hωne : ω ≠ 0 := hω.ne'
  have hWm : storedMagneticEnergy ω W X x =
      (1 / (8 * ω)) * (ω * (hermQuadForm W x).re + (hermQuadForm X x).re) := by
    simp [storedMagneticEnergy_def, hermQuadForm_add, hermQuadForm_real_smul]
  have hWe : storedElectricEnergy ω W X x =
      (1 / (8 * ω)) * (ω * (hermQuadForm W x).re - (hermQuadForm X x).re) := by
    simp [storedElectricEnergy_def, hermQuadForm_sub, hermQuadForm_real_smul]
  have hmax : max (storedMagneticEnergy ω W X x) (storedElectricEnergy ω W X x) =
      (1 / (8 * ω)) * (ω * (hermQuadForm W x).re + |(hermQuadForm X x).re|) := by
    rw [hWm, hWe, ← mul_max_of_nonneg _ _ (by positivity)]
    congr 1
    rcases le_total 0 (hermQuadForm X x).re with hX | hX
    · rw [abs_of_nonneg hX, max_eq_left (by linarith)]
    · rw [abs_of_nonpos hX, max_eq_right (by linarith)]
      ring
  rw [radiationQ_def, hmax, radiatedPower_def]
  field_simp [hωne, hR]
  norm_num

/-- Congruence reduction of an $N \times N$ matrix $M$ to a $P \times P$ port matrix
$\mathbf{P}^{\mathrm{H}} \mathbf{D}^{\mathrm{H}} \mathbf{Y}_0^{\mathrm{H}} M
\mathbf{Y}_0 \mathbf{D} \mathbf{P}$. -/
def portReduce {N P : ℕ} (Y₀ D : Matrix (Fin N) (Fin N) ℂ)
    (Pmat : Matrix (Fin N) (Fin P) ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin P) (Fin P) ℂ :=
  Pmatᴴ * Dᴴ * Y₀ᴴ * M * Y₀ * D * Pmat

theorem portReduce_def {N P : ℕ} (Y₀ D : Matrix (Fin N) (Fin N) ℂ)
    (Pmat : Matrix (Fin N) (Fin P) ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    portReduce Y₀ D Pmat M = Pmatᴴ * Dᴴ * Y₀ᴴ * M * Y₀ * D * Pmat := rfl

/-- Port-excited current vector $\mathbf{I} = \mathbf{Y}_0 \mathbf{D} \mathbf{P} \mathbf{v}$. -/
noncomputable def portCurrent {N P : ℕ} (Y₀ D : Matrix (Fin N) (Fin N) ℂ)
    (Pmat : Matrix (Fin N) (Fin P) ℂ) (v : EuclideanSpace ℂ (Fin P)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 ((Y₀ * D * Pmat) *ᵥ WithLp.ofLp v)

theorem portCurrent_def {N P : ℕ} (Y₀ D : Matrix (Fin N) (Fin N) ℂ)
    (Pmat : Matrix (Fin N) (Fin P) ℂ) (v : EuclideanSpace ℂ (Fin P)) :
    portCurrent Y₀ D Pmat v = WithLp.toLp 2 ((Y₀ * D * Pmat) *ᵥ WithLp.ofLp v) := rfl

/-- Equality of quadratic forms under port-level matrix reduction:
$\mathbf{I}^{\mathrm{H}} M \mathbf{I} = \mathbf{v}^{\mathrm{H}} m \mathbf{v}$. -/
theorem hermQuadForm_portReduce {N P : ℕ} (Y₀ D : Matrix (Fin N) (Fin N) ℂ)
    (Pmat : Matrix (Fin N) (Fin P) ℂ) (M : Matrix (Fin N) (Fin N) ℂ)
    (v : EuclideanSpace ℂ (Fin P)) :
    hermQuadForm M (portCurrent Y₀ D Pmat v) =
      hermQuadForm (portReduce Y₀ D Pmat M) v := by
  simp [hermQuadForm_def, portCurrent_def, portReduce_def, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul]

/-- Port-level radiation Q-factor formula expressed directly in terms of port voltage vector
$\mathbf{v}$ and port matrices $\mathbf{g}_0, \mathbf{b}_0, \mathbf{w}$. -/
theorem radiationQ_eq_port {N P : ℕ} {ω : ℝ} (hω : 0 < ω)
    (Y₀ D : Matrix (Fin N) (Fin N) ℂ) (Pmat : Matrix (Fin N) (Fin P) ℂ)
    (R₀ X₀ W : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin P))
    (hg : (hermQuadForm (portReduce Y₀ D Pmat R₀) v).re ≠ 0) :
    let I := portCurrent Y₀ D Pmat v
    let g₀ := portReduce Y₀ D Pmat R₀
    let b₀ := portReduce Y₀ D Pmat X₀
    let w := portReduce Y₀ D Pmat W
    radiationQ ω (storedMagneticEnergy ω W X₀ I) (storedElectricEnergy ω W X₀ I)
      (radiatedPower R₀ I) =
      (ω / 2) * ((hermQuadForm w v).re / (hermQuadForm g₀ v).re) +
        (1 / 2) * (|(hermQuadForm b₀ v).re| / (hermQuadForm g₀ v).re) := by
  intro I g₀ b₀ w
  have hR : (hermQuadForm R₀ I).re ≠ 0 := by
    simpa [I, g₀, hermQuadForm_portReduce] using hg
  rw [radiationQ_eq_mom hω R₀ X₀ W I hR]
  simp only [I, g₀, b₀, w, hermQuadForm_portReduce]

/-- Diagonal transmission-line characteristic impedance square-root matrix
$\mathbf{\Lambda} = \mathrm{diag}(\sqrt{R_{0,p}})$. -/
noncomputable def diagSqrtMatrix {P : ℕ} (R₀ : Fin P → ℝ) :
    Matrix (Fin P) (Fin P) ℂ :=
  Matrix.diagonal fun p => (Real.sqrt (R₀ p) : ℂ)

theorem diagSqrtMatrix_def {P : ℕ} (R₀ : Fin P → ℝ) :
    diagSqrtMatrix R₀ = Matrix.diagonal fun p => (Real.sqrt (R₀ p) : ℂ) := rfl

/-- Inverse diagonal characteristic impedance square-root matrix
$\mathbf{\Lambda}^{-1} = \mathrm{diag}((\sqrt{R_{0,p}})^{-1})$. -/
noncomputable def diagInvSqrtMatrix {P : ℕ} (R₀ : Fin P → ℝ) :
    Matrix (Fin P) (Fin P) ℂ :=
  Matrix.diagonal fun p => ((Real.sqrt (R₀ p))⁻¹ : ℂ)

theorem diagInvSqrtMatrix_def {P : ℕ} (R₀ : Fin P → ℝ) :
    diagInvSqrtMatrix R₀ = Matrix.diagonal fun p => ((Real.sqrt (R₀ p))⁻¹ : ℂ) := rfl

/-- Incident power wave transfer matrix
$\mathbf{k}_{\mathrm{i}} = \frac{1}{2}(\mathbf{\Lambda}^{-1} + \mathbf{\Lambda}\mathbf{y})$. -/
noncomputable def incidentWaveMatrix {P : ℕ} (R₀ : Fin P → ℝ)
    (y : Matrix (Fin P) (Fin P) ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  ((1 / 2 : ℂ)) • (diagInvSqrtMatrix R₀ + diagSqrtMatrix R₀ * y)

theorem incidentWaveMatrix_def {P : ℕ} (R₀ : Fin P → ℝ)
    (y : Matrix (Fin P) (Fin P) ℂ) :
    incidentWaveMatrix R₀ y =
      ((1 / 2 : ℂ)) • (diagInvSqrtMatrix R₀ + diagSqrtMatrix R₀ * y) := rfl

/-- Reflected power wave transfer matrix
$\mathbf{k}_{\mathrm{r}} = \frac{1}{2}(\mathbf{\Lambda}^{-1} - \mathbf{\Lambda}\mathbf{y})$. -/
noncomputable def reflectedWaveMatrix {P : ℕ} (R₀ : Fin P → ℝ)
    (y : Matrix (Fin P) (Fin P) ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  ((1 / 2 : ℂ)) • (diagInvSqrtMatrix R₀ - diagSqrtMatrix R₀ * y)

theorem reflectedWaveMatrix_def {P : ℕ} (R₀ : Fin P → ℝ)
    (y : Matrix (Fin P) (Fin P) ℂ) :
    reflectedWaveMatrix R₀ y =
      ((1 / 2 : ℂ)) • (diagInvSqrtMatrix R₀ - diagSqrtMatrix R₀ * y) := rfl

/-- Action of a matrix on a Euclidean port vector. -/
noncomputable def applyPortMatrix {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ)
    (v : EuclideanSpace ℂ (Fin P)) : EuclideanSpace ℂ (Fin P) :=
  WithLp.toLp 2 (M *ᵥ WithLp.ofLp v)

theorem applyPortMatrix_def {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ)
    (v : EuclideanSpace ℂ (Fin P)) :
    applyPortMatrix M v = WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) := rfl

/-- Squared Euclidean norm of `applyPortMatrix M v` expressed as a quadratic form. -/
theorem norm_sq_applyPortMatrix {P : ℕ} (M : Matrix (Fin P) (Fin P) ℂ)
    (v : EuclideanSpace ℂ (Fin P)) :
    ‖applyPortMatrix M v‖ ^ 2 = (hermQuadForm (Mᴴ * M) v).re := by
  rw [applyPortMatrix_def, EuclideanSpace.norm_sq_eq]
  have h1 : (hermQuadForm (Mᴴ * M) v).re =
      (star (M *ᵥ WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v)).re := by
    simp [hermQuadForm_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  rw [h1, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [WithLp.ofLp_toLp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Active power balance between incident and reflected power waves:
$\Vert \mathbf{k}_{\mathrm{i}}\mathbf{v}\Vert^2 - \Vert \mathbf{k}_{\mathrm{r}}\mathbf{v}\Vert^2
= \mathrm{Re}(\mathbf{v}^{\mathrm{H}}\mathbf{y}\mathbf{v})$. -/
theorem norm_sq_incident_sub_reflected {P : ℕ} {R₀ : Fin P → ℝ}
    (hR₀ : ∀ p, 0 < R₀ p) (y : Matrix (Fin P) (Fin P) ℂ)
    (v : EuclideanSpace ℂ (Fin P)) :
    ‖applyPortMatrix (incidentWaveMatrix R₀ y) v‖ ^ 2 -
      ‖applyPortMatrix (reflectedWaveMatrix R₀ y) v‖ ^ 2 =
      (hermQuadForm y v).re := by
  rw [norm_sq_applyPortMatrix, norm_sq_applyPortMatrix]
  have hΛ : diagSqrtMatrix R₀ * diagInvSqrtMatrix R₀ = 1 := by
    rw [diagSqrtMatrix_def, diagInvSqrtMatrix_def, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      have hne : Real.sqrt (R₀ i) ≠ 0 := (Real.sqrt_pos.mpr (hR₀ i)).ne'
      exact_mod_cast mul_inv_cancel₀ hne
    · rfl
  have hΛ_herm : (diagSqrtMatrix R₀)ᴴ = diagSqrtMatrix R₀ := by
    rw [diagSqrtMatrix_def, Matrix.diagonal_conjTranspose]
    ext i j
    simp [Matrix.diagonal_apply]
  have hΛinv_herm : (diagInvSqrtMatrix R₀)ᴴ = diagInvSqrtMatrix R₀ := by
    rw [diagInvSqrtMatrix_def, Matrix.diagonal_conjTranspose]
    ext i j
    simp [Matrix.diagonal_apply]
  let A := diagInvSqrtMatrix R₀
  let B := diagSqrtMatrix R₀ * y
  have hB_herm : Bᴴ = yᴴ * diagSqrtMatrix R₀ := by
    simp [B, Matrix.conjTranspose_mul, hΛ_herm]
  have hdiff : (incidentWaveMatrix R₀ y)ᴴ * incidentWaveMatrix R₀ y -
      (reflectedWaveMatrix R₀ y)ᴴ * reflectedWaveMatrix R₀ y =
      ((1 / 2 : ℂ)) • (y + yᴴ) := by
    have hki : incidentWaveMatrix R₀ y = ((1 / 2 : ℂ)) • (A + B) := rfl
    have hkr : reflectedWaveMatrix R₀ y = ((1 / 2 : ℂ)) • (A - B) := rfl
    rw [hki, hkr]
    simp only [Matrix.conjTranspose_smul, star_div₀, star_one, star_ofNat,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub]
    have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
    rw [h14]
    have hexp : (A + B)ᴴ * (A + B) - (A - B)ᴴ * (A - B) =
        (2 : ℂ) • (Aᴴ * B + Bᴴ * A) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
        Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, smul_smul]
    have h24 : (1 / 4 : ℂ) * 2 = 1 / 2 := by norm_num
    rw [h24]
    congr 1
    have hAB : Aᴴ * B = y := by
      simp only [A, B, hΛinv_herm, ← Matrix.mul_assoc]
      have hcomm : diagInvSqrtMatrix R₀ * diagSqrtMatrix R₀ = 1 := by
        rw [diagInvSqrtMatrix_def, diagSqrtMatrix_def, Matrix.diagonal_mul_diagonal]
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with h
        · subst h
          have hne : Real.sqrt (R₀ i) ≠ 0 := (Real.sqrt_pos.mpr (hR₀ i)).ne'
          exact_mod_cast inv_mul_cancel₀ hne
        · rfl
      rw [hcomm, Matrix.one_mul]
    have hBA : Bᴴ * A = yᴴ := by
      rw [hB_herm, Matrix.mul_assoc, hΛ, Matrix.mul_one]
    rw [hAB, hBA]
  have hquad : hermQuadForm ((incidentWaveMatrix R₀ y)ᴴ * incidentWaveMatrix R₀ y) v -
      hermQuadForm ((reflectedWaveMatrix R₀ y)ᴴ * reflectedWaveMatrix R₀ y) v =
      ((1 / 2 : ℂ)) * (hermQuadForm y v + star (hermQuadForm y v)) := by
    rw [← hermQuadForm_sub, hdiff, hermQuadForm_smul, hermQuadForm_add, star_hermQuadForm]
  have hre := congrArg Complex.re hquad
  have hhalf_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
  simp only [Complex.sub_re, Complex.mul_re, hhalf_re, hhalf_im, Complex.add_re,
    Complex.star_def, Complex.conj_re, Complex.add_im, Complex.conj_im] at hre
  linarith

/-- For a lossless antenna with port admittance $\mathbf{y} = \mathbf{y}_0 + \mathrm{i}
\mathbf{b}_{\mathrm{L}}$ where $\mathbf{b}_{\mathrm{L}}$ is real diagonal, the shunt tuning
network absorbs zero active power: $\mathrm{Re}(\mathbf{v}^{\mathrm{H}} \mathbf{y}
\mathbf{v}) = \mathrm{Re}(\mathbf{v}^{\mathrm{H}} \mathbf{y}_0 \mathbf{v})$. -/
theorem re_hermQuadForm_add_shuntSusceptance {P : ℕ}
    (y₀ : Matrix (Fin P) (Fin P) ℂ) (bL : Fin P → ℝ)
    (v : EuclideanSpace ℂ (Fin P)) :
    (hermQuadForm (y₀ + Complex.I • Matrix.diagonal fun p => (bL p : ℂ)) v).re =
      (hermQuadForm y₀ v).re := by
  rw [hermQuadForm_add, Complex.add_re, add_eq_left, hermQuadForm_smul]
  have hdiag : (hermQuadForm (Matrix.diagonal fun p => (bL p : ℂ)) v).im = 0 := by
    apply hermQuadForm_im_eq_zero
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext i j
    simp [Matrix.diagonal_apply]
  simp [Complex.mul_re, hdiag]

/-- For a lossless matched-network antenna, total efficiency $\eta = P_{\mathrm{rad}} /
P_{\mathrm{in}}$ equals $1 - \Vert \mathbf{k}_{\mathrm{r}}\mathbf{v}\Vert^2 /
\Vert \mathbf{k}_{\mathrm{i}}\mathbf{v}\Vert^2$, and $\Gamma^{\mathrm{t}} =
\Vert \mathbf{k}_{\mathrm{r}}\mathbf{v}\Vert / \Vert \mathbf{k}_{\mathrm{i}}\mathbf{v}\Vert$. -/
theorem lossless_tarc_eq_norm_ratio {P : ℕ} {R₀ : Fin P → ℝ}
    (hR₀ : ∀ p, 0 < R₀ p) (y₀ : Matrix (Fin P) (Fin P) ℂ) (bL : Fin P → ℝ)
    (v : EuclideanSpace ℂ (Fin P))
    (hki : applyPortMatrix (incidentWaveMatrix R₀
      (y₀ + Complex.I • Matrix.diagonal fun p => (bL p : ℂ))) v ≠ 0) :
    let y := y₀ + Complex.I • Matrix.diagonal fun p => (bL p : ℂ)
    let a := applyPortMatrix (incidentWaveMatrix R₀ y) v
    let b := applyPortMatrix (reflectedWaveMatrix R₀ y) v
    let η := radiatedPower y₀ v / ((1 / 2 : ℝ) * ‖a‖ ^ 2)
    tarc η = ‖b‖ / ‖a‖ := by
  intro y a b η
  have hbal := norm_sq_incident_sub_reflected hR₀ y v
  rw [re_hermQuadForm_add_shuntSusceptance] at hbal
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr hki
  have ha_ne : ‖a‖ ≠ 0 := ha_pos.ne'
  have hη : 1 - η = ‖b‖ ^ 2 / ‖a‖ ^ 2 := by
    dsimp only [η]
    rw [radiatedPower_def]
    have h1 : (1 / 2 : ℝ) * (hermQuadForm y₀ v).re / ((1 / 2 : ℝ) * ‖a‖ ^ 2) =
        (hermQuadForm y₀ v).re / ‖a‖ ^ 2 := by
      field_simp [ha_ne]
    rw [h1, ← hbal]
    field_simp [ha_ne]
    ring
  rw [tarc_def, hη, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-- For a lossless MoM impedance matrix $\mathbf{Z}_0 = \mathbf{R}_0 + \mathrm{i}\mathbf{X}_0$
with Hermitian $\mathbf{R}_0, \mathbf{X}_0$ and right inverse $\mathbf{Z}_0\mathbf{Y}_0 =
\mathbf{I}$, the reduced port admittance matrix $\mathbf{y}_0 =
\mathbf{P}^{\mathrm{H}}\mathbf{D}^{\mathrm{H}}\mathbf{Y}_0\mathbf{D}\mathbf{P}$ decomposes as
$\mathbf{y}_0 = \mathbf{g}_0 + \mathrm{i}\mathbf{b}_0$ with $\mathbf{g}_0 =
\mathrm{portReduce}\,\mathbf{Y}_0\,\mathbf{D}\,\mathbf{P}\,\mathbf{R}_0$ Hermitian and
$\mathbf{b}_0 = -\mathrm{portReduce}\,\mathbf{Y}_0\,\mathbf{D}\,\mathbf{P}\,\mathbf{X}_0$
Hermitian. -/
theorem portAdmittance_decomp_of_impedance {N P : ℕ}
    (Z₀ Y₀ R₀ X₀ D : Matrix (Fin N) (Fin N) ℂ) (Pmat : Matrix (Fin N) (Fin P) ℂ)
    (hZ : Z₀ = R₀ + Complex.I • X₀) (hR : R₀.IsHermitian) (hX : X₀.IsHermitian)
    (hZY : Z₀ * Y₀ = 1) :
    let g₀ := portReduce Y₀ D Pmat R₀
    let b₀ := -portReduce Y₀ D Pmat X₀
    Pmatᴴ * Dᴴ * Y₀ * D * Pmat = g₀ + Complex.I • b₀ ∧
      g₀.IsHermitian ∧ b₀.IsHermitian := by
  intro g₀ b₀
  have hY_eq : Y₀ = Y₀ᴴ * R₀ * Y₀ - Complex.I • (Y₀ᴴ * X₀ * Y₀) := by
    have h1 : Y₀ᴴ * (Z₀ * Y₀) = Y₀ᴴ * 1 := congrArg (Y₀ᴴ * ·) hZY
    simp only [Matrix.mul_one, hZ, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul] at h1
    have h2 : (Y₀ᴴ * (R₀ * Y₀) + Complex.I • (Y₀ᴴ * (X₀ * Y₀)))ᴴ = (Y₀ᴴ)ᴴ :=
      congrArg Matrix.conjTranspose h1
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hR.eq, hX.eq, Matrix.mul_assoc] at h2
    simpa [sub_eq_add_neg, neg_smul, Matrix.mul_assoc] using h2.symm
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [g₀, b₀, portReduce_def]
    calc
      Pmatᴴ * Dᴴ * Y₀ * D * Pmat
          = Pmatᴴ * Dᴴ * (Y₀ᴴ * R₀ * Y₀ - Complex.I • (Y₀ᴴ * X₀ * Y₀)) * D * Pmat := by
              conv_lhs => rw [hY_eq]
      _ = Pmatᴴ * Dᴴ * Y₀ᴴ * R₀ * Y₀ * D * Pmat +
            Complex.I • (-(Pmatᴴ * Dᴴ * Y₀ᴴ * X₀ * Y₀ * D * Pmat)) := by
              simp only [sub_eq_add_neg, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg,
                Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, smul_neg, Matrix.mul_assoc]
  · dsimp only [g₀, portReduce_def]
    rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR.eq,
      Matrix.mul_assoc]
  · dsimp only [b₀, portReduce_def]
    rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]

/-- For a lossless single-port antenna ($P = 1$, $B_{\mathrm{L}} = 0$, $v \ne 0$) with input
impedance $Z \ne 0$, $Z + R_0 \ne 0$, and $1 + R_0 Z^{-1} \ne 0$, the TARC reduces to the
magnitude of the reflection coefficient $\Gamma^{\mathrm{t}} = \lvert (Z - R_0)/(Z + R_0)\rvert$
(Section II, `sec:Bandwidth`). -/
theorem singlePort_lossless_tarc_eq_reflection_coeff {R₀ : ℝ} (hR₀ : 0 < R₀)
    {Z : ℂ} (hZ : Z ≠ 0) (hZR : Z + (R₀ : ℂ) ≠ 0)
    (v : EuclideanSpace ℂ (Fin 1)) (hv : v ≠ 0) :
    let R_vec : Fin 1 → ℝ := fun _ => R₀
    let y₀ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => Z⁻¹
    let a := applyPortMatrix (incidentWaveMatrix R_vec y₀) v
    let η := radiatedPower y₀ v / ((1 / 2 : ℝ) * ‖a‖ ^ 2)
    tarc η = ‖(Z - (R₀ : ℂ)) / (Z + (R₀ : ℂ))‖ := by
  intro R_vec y₀ a η
  have hsqrt_pos : 0 < Real.sqrt R₀ := Real.sqrt_pos.mpr hR₀
  have hsqrt_ne : Real.sqrt R₀ ≠ 0 := hsqrt_pos.ne'
  have hsqrtC_ne : (Real.sqrt R₀ : ℂ) ≠ 0 := by exact_mod_cast hsqrt_ne
  have hv0 : WithLp.ofLp v 0 ≠ 0 := by
    intro h0
    apply hv
    ext i
    fin_cases i
    exact h0
  have h1RZ : (1 : ℂ) + (R₀ : ℂ) * Z⁻¹ ≠ 0 := by
    intro h0
    apply hZR
    have hmul := congrArg (· * Z) h0
    simp only [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hZ, mul_one, zero_mul] at hmul
    linear_combination hmul
  have hki_entry : ((incidentWaveMatrix R_vec y₀) *ᵥ WithLp.ofLp v) 0 =
      ((1 / 2 : ℂ) * ((Real.sqrt R₀ : ℂ))⁻¹ * ((1 : ℂ) + (R₀ : ℂ) * Z⁻¹)) *
        WithLp.ofLp v 0 := by
    simp only [incidentWaveMatrix_def, diagInvSqrtMatrix_def, diagSqrtMatrix_def,
      Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.mul_apply,
      Matrix.of_apply, ↓reduceIte, smul_eq_mul, y₀, R_vec]
    have hsq : ((Real.sqrt R₀ : ℂ)) ^ 2 = (R₀ : ℂ) := by
      exact_mod_cast Real.sq_sqrt hR₀.le
    rw [← hsq]
    field_simp [hsqrtC_ne]
  have hkr_entry : ((reflectedWaveMatrix R_vec y₀) *ᵥ WithLp.ofLp v) 0 =
      ((1 / 2 : ℂ) * ((Real.sqrt R₀ : ℂ))⁻¹ * ((1 : ℂ) - (R₀ : ℂ) * Z⁻¹)) *
        WithLp.ofLp v 0 := by
    simp only [reflectedWaveMatrix_def, diagInvSqrtMatrix_def, diagSqrtMatrix_def,
      Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.mul_apply,
      Matrix.of_apply, ↓reduceIte, smul_eq_mul, y₀, R_vec]
    have hsq : ((Real.sqrt R₀ : ℂ)) ^ 2 = (R₀ : ℂ) := by
      exact_mod_cast Real.sq_sqrt hR₀.le
    rw [← hsq]
    field_simp [hsqrtC_ne]
  have hki_ne : a ≠ 0 := by
    intro h0
    have h0' := congrFun (congrArg WithLp.ofLp h0) 0
    dsimp only [a] at h0'
    rw [applyPortMatrix_def, WithLp.ofLp_toLp, hki_entry] at h0'
    simp [hsqrtC_ne, h1RZ, hv0] at h0'
  have hratio := lossless_tarc_eq_norm_ratio (fun _ => hR₀) y₀ (fun _ => 0) v (by
    have hy0 : y₀ + Complex.I • Matrix.diagonal (fun _ => ((0 : ℝ) : ℂ)) = y₀ := by simp
    simpa [hy0, a] using hki_ne)
  have hy0 : y₀ + Complex.I • Matrix.diagonal (fun _ => ((0 : ℝ) : ℂ)) = y₀ := by simp
  simp only [hy0] at hratio
  rw [hratio]
  have ha_norm : ‖a‖ =
      ‖(1 / 2 : ℂ) * ((Real.sqrt R₀ : ℂ))⁻¹ * ((1 : ℂ) + (R₀ : ℂ) * Z⁻¹)‖ *
        ‖WithLp.ofLp v 0‖ := by
    dsimp only [a]
    rw [applyPortMatrix_def, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hki_entry, norm_mul]
    rw [Real.sqrt_sq (by positivity)]
  have hb_norm : ‖applyPortMatrix (reflectedWaveMatrix R_vec y₀) v‖ =
      ‖(1 / 2 : ℂ) * ((Real.sqrt R₀ : ℂ))⁻¹ * ((1 : ℂ) - (R₀ : ℂ) * Z⁻¹)‖ *
        ‖WithLp.ofLp v 0‖ := by
    rw [applyPortMatrix_def, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hkr_entry, norm_mul]
    rw [Real.sqrt_sq (by positivity)]
  rw [hb_norm, ha_norm]
  have hv0_norm : ‖WithLp.ofLp v 0‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hden_ne : ‖(1 / 2 : ℂ) * ((Real.sqrt R₀ : ℂ))⁻¹ * ((1 : ℂ) + (R₀ : ℂ) * Z⁻¹)‖ ≠ 0 := by
    simp [hsqrt_ne, h1RZ]
  have hdiv1 :
      ‖(1 / 2 : ℂ) * ((Real.sqrt R₀ : ℂ))⁻¹ * ((1 : ℂ) - (R₀ : ℂ) * Z⁻¹)‖ *
        ‖WithLp.ofLp v 0‖ /
      (‖(1 / 2 : ℂ) * ((Real.sqrt R₀ : ℂ))⁻¹ * ((1 : ℂ) + (R₀ : ℂ) * Z⁻¹)‖ *
        ‖WithLp.ofLp v 0‖) =
      ‖(1 / 2 : ℂ) * ((Real.sqrt R₀ : ℂ))⁻¹ * ((1 : ℂ) - (R₀ : ℂ) * Z⁻¹)‖ /
      ‖(1 / 2 : ℂ) * ((Real.sqrt R₀ : ℂ))⁻¹ * ((1 : ℂ) + (R₀ : ℂ) * Z⁻¹)‖ := by
    field_simp [hv0_norm, hden_ne]
  rw [hdiv1, ← norm_div]
  congr 1
  field_simp [hsqrtC_ne, hZ, hZR, h1RZ]

end Papers.arxiv_2605_12564
