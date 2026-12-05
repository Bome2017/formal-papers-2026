module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Fully Discrete Active
   Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations",
   arXiv:2605.12915, https://arxiv.org/abs/2605.12915. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12915.OperatorSplitting
public import Papers.arxiv_2605_12915.VerticalEdgeStencil
public import Papers.arxiv_2605_12915.VonNeumannPhase

/-!
# Vertical-Edge Scalar Acoustic Pressure Gain, Compact Trigonometric Identity, and Convected Gains

This module formalizes the vertical-edge von Neumann gain identities, symmetries, density gain,
and convected branch comparison in Section 6 (`main.tex` L1789–2025) of Duraisamy
(`arXiv:2605.12915v1`):

1. **Scalar acoustic pressure gain, impedance cancellation, and compact trigonometric identity**
   (Section 6, L1814–1925):
   `scalarAcousticPressureGain`, exact cancellation of the background acoustic impedance $Z_0$
   when substituting a polarized linearized acoustic Fourier mode into `vertEdgePR`, `vertEdgePL`,
   and `vertEdgeAcousticP`, all thirteen polynomial CFL coefficients (`vnCoeffP0`, `vnCoeffPx`,
   `vnCoeffPsigma`, `vnCoeffPy`, `vnCoeffPxy`, `vnCoeffPhy`, `vnCoeffUxy`, `vnCoeffUx`,
   `vnCoeffUhy`, `vnCoeffUsigma`, `vnCoeffVxy`, `vnCoeffVhy`, `vnCoeffVy`), the real and imaginary
   trigonometric aggregates `vnPressureReal`, `vnVelImagU`, `vnVelImagV`, and the exact identity
   `scalarAcousticPressureGain_eq_compact`.
2. **Wave-vector parity, branch conjugation, acoustic density gain, and clean pressure error**
   (Section 6, L1927–1952):
   Even/odd wave-vector parities of `vnPressureReal`, `vnVelImagU`, and `vnVelImagV`, conjugation
   symmetries under $s \mapsto -s$ and $(\xi, \eta) \mapsto (-\xi, -\eta)$, identical acoustic
   density gain on isentropic acoustic branches (`vertEdgeAcousticRho`), and
   `scalarAcousticPressureError`.
3. **Convected Euler branch gains: additive RB vs. transported RB-TAI**
   (Section 6, L1953–1966, L2018–2025):
   `fullRbPressureGain`, `fullRbtaiPressureGain`, and `exactConvectedPhase`, proving exact
   elimination of convective-acoustic splitting cross-defects in RB-TAI (so the full convected
   modulus error equals the pure acoustic error independently of background velocity $(u_0, v_0)$)
   versus the explicit $(A_{\mathrm{adv}} - 1)(1 - g_{\mathrm{ex}})$ cross-term defect in RB.

## Main declarations

* `Papers.arxiv_2605_12915.scalarAcousticPressureGain`,
  `Papers.arxiv_2605_12915.vertEdgeAcousticP_fourier_gain_eq`,
  `Papers.arxiv_2605_12915.vnPressureReal`, `Papers.arxiv_2605_12915.vnVelImagU`,
  `Papers.arxiv_2605_12915.vnVelImagV`,
  `Papers.arxiv_2605_12915.scalarAcousticPressureGain_eq_compact`
* `Papers.arxiv_2605_12915.acousticDensityGain_eq_pressureGain`,
  `Papers.arxiv_2605_12915.vertEdgeAcousticRho_fourier_gain_eq`,
  `Papers.arxiv_2605_12915.scalarAcousticPressureError`
* `Papers.arxiv_2605_12915.fullRbPressureGain`,
  `Papers.arxiv_2605_12915.fullRbtaiPressureGain`,
  `Papers.arxiv_2605_12915.exactConvectedPhase`,
  `Papers.arxiv_2605_12915.norm_fullRbtaiPressureGain_sub_exactConvectedPhase`,
  `Papers.arxiv_2605_12915.fullRbPressureGain_sub_exactConvectedPhase`

## Source correspondence

* `main.tex` (`arXiv:2605.12915v1`):
  - Section 6 (L1814–2025): impedance cancellation (L1814–1847),
    `\label{eq:scalar-acoustic-pressure-gain}` (L1850–1860),
    `\label{eq:scalar-acoustic-pressure-gain-compact}` and thirteen polynomial coefficients
    (L1867–1925), symmetries (L1927–1932), `\label{eq:scalar-acoustic-pressure-error}` and density
    gain (L1936–1952), and full convected RB vs. RB-TAI comparison (L1953–1966, L2018–2025).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_12915

/-! ### 1. Scalar Acoustic Pressure Gain, Impedance Cancellation, and Compact Identity -/

/-- Single-branch vertical-edge scalar acoustic pressure gain $g_{p,\mathrm{ac}}^{E_v, s}$ formed by
summing the right and left half-plane complex stencil contractions (`main.tex`
`\label{eq:scalar-acoustic-pressure-gain}`, L1851–1859). -/
def scalarAcousticPressureGain (s kxHat kyHat ξ η ν : ℝ) : ℂ :=
  (stencilPairComplex (stencilARpp ν) (phaseArrayR ξ η) +
    (s : ℂ) * (kxHat : ℂ) * stencilPairComplex (stencilARup ν) (phaseArrayR ξ η) +
    (s : ℂ) * (kyHat : ℂ) * stencilPairComplex (stencilARvp ν) (phaseArrayR ξ η)) +
  (stencilPairComplex (stencilALpp ν) (phaseArrayL ξ η) +
    (s : ℂ) * (kxHat : ℂ) * stencilPairComplex (stencilALup ν) (phaseArrayL ξ η) +
    (s : ℂ) * (kyHat : ℂ) * stencilPairComplex (stencilALvp ν) (phaseArrayL ξ η))

/-- Definitional equation for `scalarAcousticPressureGain`. -/
theorem scalarAcousticPressureGain_def (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureGain s kxHat kyHat ξ η ν =
      (stencilPairComplex (stencilARpp ν) (phaseArrayR ξ η) +
        (s : ℂ) * (kxHat : ℂ) * stencilPairComplex (stencilARup ν) (phaseArrayR ξ η) +
        (s : ℂ) * (kyHat : ℂ) * stencilPairComplex (stencilARvp ν) (phaseArrayR ξ η)) +
      (stencilPairComplex (stencilALpp ν) (phaseArrayL ξ η) +
        (s : ℂ) * (kxHat : ℂ) * stencilPairComplex (stencilALup ν) (phaseArrayL ξ η) +
        (s : ℂ) * (kyHat : ℂ) * stencilPairComplex (stencilALvp ν) (phaseArrayL ξ η)) := by rfl

private lemma stencilPair_re_add_I_im (A : Fin 3 → Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℂ) :
    (stencilPair A (fun i j ↦ (W i j).re) : ℂ) +
        Complex.I * (stencilPair A (fun i j ↦ (W i j).im) : ℂ) =
      stencilPairComplex A W := by
  rw [stencilPair_def, stencilPair_def, stencilPairComplex_def]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  calc (A i j : ℂ) * ((W i j).re : ℂ) + Complex.I * ((A i j : ℂ) * ((W i j).im : ℂ))
      = (A i j : ℂ) * (((W i j).re : ℂ) + ((W i j).im : ℂ) * Complex.I) := by ring
    _ = (A i j : ℂ) * W i j := by rw [Complex.re_add_im]

/-- **Right Half-Plane Impedance Cancellation** (`main.tex` L1824–1846): substituting the polarized
acoustic Fourier mode $U^R = (s \widehat{k}_x / Z_0) \widehat{p} \Phi^R$,
$V^R = (s \widehat{k}_y / Z_0) \widehat{p} \Phi^R$, $P^R = \widehat{p} \Phi^R$ into the real
operator `vertEdgePR` (applied to real and imaginary parts) cancels $Z_0 \neq 0$ identically. -/
theorem vertEdgePR_fourier_gain_eq {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {pHat : ℂ} (hp : pHat ≠ 0)
    (s kxHat kyHat ξ η ν : ℝ) :
    let UR : Fin 3 → Fin 3 → ℂ :=
      fun i j ↦ ((s * kxHat / Z₀ : ℝ) : ℂ) * pHat * phaseArrayR ξ η i j
    let VR : Fin 3 → Fin 3 → ℂ :=
      fun i j ↦ ((s * kyHat / Z₀ : ℝ) : ℂ) * pHat * phaseArrayR ξ η i j
    let PR : Fin 3 → Fin 3 → ℂ := fun i j ↦ pHat * phaseArrayR ξ η i j
    ((vertEdgePR ν Z₀ (fun i j ↦ (UR i j).re) (fun i j ↦ (VR i j).re)
          (fun i j ↦ (PR i j).re) : ℂ) +
        Complex.I * (vertEdgePR ν Z₀ (fun i j ↦ (UR i j).im) (fun i j ↦ (VR i j).im)
          (fun i j ↦ (PR i j).im) : ℂ)) / pHat =
      stencilPairComplex (stencilARpp ν) (phaseArrayR ξ η) +
        (s : ℂ) * (kxHat : ℂ) * stencilPairComplex (stencilARup ν) (phaseArrayR ξ η) +
        (s : ℂ) * (kyHat : ℂ) * stencilPairComplex (stencilARvp ν) (phaseArrayR ξ η) := by
  intro UR VR PR
  rw [vertEdgePR_def, vertEdgePR_def]
  have hre_im :
      ((Z₀ * stencilPair (stencilARup ν) (fun i j ↦ (UR i j).re) +
          Z₀ * stencilPair (stencilARvp ν) (fun i j ↦ (VR i j).re) +
          stencilPair (stencilARpp ν) (fun i j ↦ (PR i j).re) : ℝ) : ℂ) +
        Complex.I * ((Z₀ * stencilPair (stencilARup ν) (fun i j ↦ (UR i j).im) +
          Z₀ * stencilPair (stencilARvp ν) (fun i j ↦ (VR i j).im) +
          stencilPair (stencilARpp ν) (fun i j ↦ (PR i j).im) : ℝ) : ℂ) =
      (Z₀ : ℂ) * stencilPairComplex (stencilARup ν) UR +
        (Z₀ : ℂ) * stencilPairComplex (stencilARvp ν) VR +
        stencilPairComplex (stencilARpp ν) PR := by
    rw [← stencilPair_re_add_I_im (stencilARup ν) UR,
      ← stencilPair_re_add_I_im (stencilARvp ν) VR,
      ← stencilPair_re_add_I_im (stencilARpp ν) PR]
    push_cast; ring
  rw [hre_im]
  dsimp only [UR, VR, PR]
  rw [stencilPairComplex_smul_right, stencilPairComplex_smul_right, stencilPairComplex_smul_right]
  have hZ₀C : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  push_cast
  field_simp [hZ₀C, hp]
  ring

/-- **Left Half-Plane Impedance Cancellation** (`main.tex` L1824–1846): substituting the polarized
acoustic Fourier mode into `vertEdgePL` cancels $Z_0 \neq 0$ identically. -/
theorem vertEdgePL_fourier_gain_eq {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {pHat : ℂ} (hp : pHat ≠ 0)
    (s kxHat kyHat ξ η ν : ℝ) :
    let UL : Fin 3 → Fin 3 → ℂ :=
      fun i j ↦ ((s * kxHat / Z₀ : ℝ) : ℂ) * pHat * phaseArrayL ξ η i j
    let VL : Fin 3 → Fin 3 → ℂ :=
      fun i j ↦ ((s * kyHat / Z₀ : ℝ) : ℂ) * pHat * phaseArrayL ξ η i j
    let PL : Fin 3 → Fin 3 → ℂ := fun i j ↦ pHat * phaseArrayL ξ η i j
    ((vertEdgePL ν Z₀ (fun i j ↦ (UL i j).re) (fun i j ↦ (VL i j).re)
          (fun i j ↦ (PL i j).re) : ℂ) +
        Complex.I * (vertEdgePL ν Z₀ (fun i j ↦ (UL i j).im) (fun i j ↦ (VL i j).im)
          (fun i j ↦ (PL i j).im) : ℂ)) / pHat =
      stencilPairComplex (stencilALpp ν) (phaseArrayL ξ η) +
        (s : ℂ) * (kxHat : ℂ) * stencilPairComplex (stencilALup ν) (phaseArrayL ξ η) +
        (s : ℂ) * (kyHat : ℂ) * stencilPairComplex (stencilALvp ν) (phaseArrayL ξ η) := by
  intro UL VL PL
  rw [vertEdgePL_def, vertEdgePL_def]
  have hre_im :
      ((Z₀ * stencilPair (stencilALup ν) (fun i j ↦ (UL i j).re) +
          Z₀ * stencilPair (stencilALvp ν) (fun i j ↦ (VL i j).re) +
          stencilPair (stencilALpp ν) (fun i j ↦ (PL i j).re) : ℝ) : ℂ) +
        Complex.I * ((Z₀ * stencilPair (stencilALup ν) (fun i j ↦ (UL i j).im) +
          Z₀ * stencilPair (stencilALvp ν) (fun i j ↦ (VL i j).im) +
          stencilPair (stencilALpp ν) (fun i j ↦ (PL i j).im) : ℝ) : ℂ) =
      (Z₀ : ℂ) * stencilPairComplex (stencilALup ν) UL +
        (Z₀ : ℂ) * stencilPairComplex (stencilALvp ν) VL +
        stencilPairComplex (stencilALpp ν) PL := by
    rw [← stencilPair_re_add_I_im (stencilALup ν) UL,
      ← stencilPair_re_add_I_im (stencilALvp ν) VL,
      ← stencilPair_re_add_I_im (stencilALpp ν) PL]
    push_cast; ring
  rw [hre_im]
  dsimp only [UL, VL, PL]
  rw [stencilPairComplex_smul_right, stencilPairComplex_smul_right, stencilPairComplex_smul_right]
  have hZ₀C : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  push_cast
  field_simp [hZ₀C, hp]
  ring

/-- **Full Vertical-Edge Acoustic Pressure Gain Impedance Cancellation** (`main.tex`
`\label{eq:scalar-acoustic-pressure-gain}`, L1824–1859): for any $Z_0 \neq 0$ and $\widehat{p}
\neq 0$, $(P_R + P_L) / \widehat{p}$ produced by `vertEdgeAcousticP` equals
`scalarAcousticPressureGain s kxHat kyHat ξ η ν`, completely independent of $Z_0$. -/
theorem vertEdgeAcousticP_fourier_gain_eq {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {pHat : ℂ} (hp : pHat ≠ 0)
    (s kxHat kyHat ξ η ν : ℝ) :
    let UR : Fin 3 → Fin 3 → ℂ :=
      fun i j ↦ ((s * kxHat / Z₀ : ℝ) : ℂ) * pHat * phaseArrayR ξ η i j
    let VR : Fin 3 → Fin 3 → ℂ :=
      fun i j ↦ ((s * kyHat / Z₀ : ℝ) : ℂ) * pHat * phaseArrayR ξ η i j
    let PR : Fin 3 → Fin 3 → ℂ := fun i j ↦ pHat * phaseArrayR ξ η i j
    let UL : Fin 3 → Fin 3 → ℂ :=
      fun i j ↦ ((s * kxHat / Z₀ : ℝ) : ℂ) * pHat * phaseArrayL ξ η i j
    let VL : Fin 3 → Fin 3 → ℂ :=
      fun i j ↦ ((s * kyHat / Z₀ : ℝ) : ℂ) * pHat * phaseArrayL ξ η i j
    let PL : Fin 3 → Fin 3 → ℂ := fun i j ↦ pHat * phaseArrayL ξ η i j
    ((vertEdgeAcousticP ν Z₀
          (fun i j ↦ (UR i j).re) (fun i j ↦ (VR i j).re) (fun i j ↦ (PR i j).re)
          (fun i j ↦ (UL i j).re) (fun i j ↦ (VL i j).re) (fun i j ↦ (PL i j).re) : ℂ) +
        Complex.I * (vertEdgeAcousticP ν Z₀
          (fun i j ↦ (UR i j).im) (fun i j ↦ (VR i j).im) (fun i j ↦ (PR i j).im)
          (fun i j ↦ (UL i j).im) (fun i j ↦ (VL i j).im) (fun i j ↦ (PL i j).im) : ℂ)) / pHat =
      scalarAcousticPressureGain s kxHat kyHat ξ η ν := by
  intro UR VR PR UL VL PL
  rw [vertEdgeAcousticP_def, vertEdgeAcousticP_def, Complex.ofReal_add, Complex.ofReal_add,
    mul_add,
    show ((vertEdgePR ν Z₀ (fun i j ↦ (UR i j).re) (fun i j ↦ (VR i j).re)
            (fun i j ↦ (PR i j).re) : ℂ) +
          (vertEdgePL ν Z₀ (fun i j ↦ (UL i j).re) (fun i j ↦ (VL i j).re)
            (fun i j ↦ (PL i j).re) : ℂ)) +
        (Complex.I * (vertEdgePR ν Z₀ (fun i j ↦ (UR i j).im) (fun i j ↦ (VR i j).im)
            (fun i j ↦ (PR i j).im) : ℂ) +
          Complex.I * (vertEdgePL ν Z₀ (fun i j ↦ (UL i j).im) (fun i j ↦ (VL i j).im)
            (fun i j ↦ (PL i j).im) : ℂ)) =
        ((vertEdgePR ν Z₀ (fun i j ↦ (UR i j).re) (fun i j ↦ (VR i j).re)
            (fun i j ↦ (PR i j).re) : ℂ) +
          Complex.I * (vertEdgePR ν Z₀ (fun i j ↦ (UR i j).im) (fun i j ↦ (VR i j).im)
            (fun i j ↦ (PR i j).im) : ℂ)) +
        ((vertEdgePL ν Z₀ (fun i j ↦ (UL i j).re) (fun i j ↦ (VL i j).re)
            (fun i j ↦ (PL i j).re) : ℂ) +
          Complex.I * (vertEdgePL ν Z₀ (fun i j ↦ (UL i j).im) (fun i j ↦ (VL i j).im)
            (fun i j ↦ (PL i j).im) : ℂ)) by ring,
    add_div, vertEdgePR_fourier_gain_eq hZ₀ hp, vertEdgePL_fourier_gain_eq hZ₀ hp,
    scalarAcousticPressureGain_def]

/-- Compact pressure-pressure constant coefficient
$p_0(\nu) = -(\nu - 1)(4\nu^3 - 4\nu^2 - 3\nu + 1)$ (`main.tex` L1893). -/
def vnCoeffP0 (ν : ℝ) : ℝ := -(ν - 1) * (4 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 1)

/-- Definitional equation for `vnCoeffP0`. -/
theorem vnCoeffP0_def (ν : ℝ) :
    vnCoeffP0 ν = -(ν - 1) * (4 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 1) := by rfl

/-- Compact pressure-pressure $\cos\xi$ coefficient
$p_x(\nu) = -\nu(2\nu - 1)(2\nu^2 - \nu - 2)/2$ (`main.tex` L1894). -/
def vnCoeffPx (ν : ℝ) : ℝ := -(ν * (2 * ν - 1) * (2 * ν ^ 2 - ν - 2)) / 2

/-- Definitional equation for `vnCoeffPx`. -/
theorem vnCoeffPx_def (ν : ℝ) :
    vnCoeffPx ν = -(ν * (2 * ν - 1) * (2 * ν ^ 2 - ν - 2)) / 2 := by rfl

/-- Compact pressure-pressure Simpson cell-center coefficient
$p_\sigma(\sigma, \nu) = \frac{3\nu\sigma}{2}(4\nu^3 - 6\nu^2 - 3\nu + 3)$ (`main.tex` L1895). -/
def vnCoeffPsigma (σ ν : ℝ) : ℝ := (3 * ν * σ / 2) * (4 * ν ^ 3 - 6 * ν ^ 2 - 3 * ν + 3)

/-- Definitional equation for `vnCoeffPsigma`. -/
theorem vnCoeffPsigma_def (σ ν : ℝ) :
    vnCoeffPsigma σ ν = (3 * ν * σ / 2) * (4 * ν ^ 3 - 6 * ν ^ 2 - 3 * ν + 3) := by rfl

/-- Compact pressure-pressure $\cos(\eta/2)$ coefficient
$p_y(\nu) = \nu(4\nu^3 - 10\nu^2 + 9\nu - 1)/4$ (`main.tex` L1896). -/
def vnCoeffPy (ν : ℝ) : ℝ := ν * (4 * ν ^ 3 - 10 * ν ^ 2 + 9 * ν - 1) / 4

/-- Definitional equation for `vnCoeffPy`. -/
theorem vnCoeffPy_def (ν : ℝ) :
    vnCoeffPy ν = ν * (4 * ν ^ 3 - 10 * ν ^ 2 + 9 * ν - 1) / 4 := by rfl

/-- Compact pressure-pressure $\cos\xi \cos(\eta/2)$ coefficient
$p_{xy}(\nu) = \nu(4\nu^3 - 2\nu^2 + \nu - 1)/8$ (`main.tex` L1897). -/
def vnCoeffPxy (ν : ℝ) : ℝ := ν * (4 * ν ^ 3 - 2 * ν ^ 2 + ν - 1) / 8

/-- Definitional equation for `vnCoeffPxy`. -/
theorem vnCoeffPxy_def (ν : ℝ) :
    vnCoeffPxy ν = ν * (4 * ν ^ 3 - 2 * ν ^ 2 + ν - 1) / 8 := by rfl

/-- Compact pressure-pressure $\cos(\xi/2)\cos(\eta/2)$ coefficient
$p_{hy}(\nu) = -\nu(4\nu^3 - 6\nu^2 - \nu + 1)/2$ (`main.tex` L1898). -/
def vnCoeffPhy (ν : ℝ) : ℝ := -(ν * (4 * ν ^ 3 - 6 * ν ^ 2 - ν + 1)) / 2

/-- Definitional equation for `vnCoeffPhy`. -/
theorem vnCoeffPhy_def (ν : ℝ) :
    vnCoeffPhy ν = -(ν * (4 * ν ^ 3 - 6 * ν ^ 2 - ν + 1)) / 2 := by rfl

/-- Compact normal-velocity-to-pressure $\sin\xi \cos(\eta/2)$ coefficient
$u_{xy}(\nu) = \nu(9\nu^3 - 4\nu^2 + 3\nu - 3)/24$ (`main.tex` L1918). -/
def vnCoeffUxy (ν : ℝ) : ℝ := ν * (9 * ν ^ 3 - 4 * ν ^ 2 + 3 * ν - 3) / 24

/-- Definitional equation for `vnCoeffUxy`. -/
theorem vnCoeffUxy_def (ν : ℝ) :
    vnCoeffUxy ν = ν * (9 * ν ^ 3 - 4 * ν ^ 2 + 3 * ν - 3) / 24 := by rfl

/-- Compact normal-velocity-to-pressure $\sin\xi$ coefficient
$u_x(\nu) = -\nu(9\nu^3 - 8\nu^2 - 9\nu + 6)/6$ (`main.tex` L1919). -/
def vnCoeffUx (ν : ℝ) : ℝ := -(ν * (9 * ν ^ 3 - 8 * ν ^ 2 - 9 * ν + 6)) / 6

/-- Definitional equation for `vnCoeffUx`. -/
theorem vnCoeffUx_def (ν : ℝ) :
    vnCoeffUx ν = -(ν * (9 * ν ^ 3 - 8 * ν ^ 2 - 9 * ν + 6)) / 6 := by rfl

/-- Compact normal-velocity-to-pressure $\sin(\xi/2)\cos(\eta/2)$ coefficient
$u_{hy}(\nu) = -\nu(3\nu^3 - 4\nu^2 - \nu + 1)/2$ (`main.tex` L1920). -/
def vnCoeffUhy (ν : ℝ) : ℝ := -(ν * (3 * ν ^ 3 - 4 * ν ^ 2 - ν + 1)) / 2

/-- Definitional equation for `vnCoeffUhy`. -/
theorem vnCoeffUhy_def (ν : ℝ) :
    vnCoeffUhy ν = -(ν * (3 * ν ^ 3 - 4 * ν ^ 2 - ν + 1)) / 2 := by rfl

/-- Compact normal-velocity-to-pressure Simpson cell-center coefficient
$u_\sigma(\sigma, \nu) = \frac{3\nu\sigma}{2}(3\nu^3 - 4\nu^2 - 3\nu + 3)$ (`main.tex` L1921). -/
def vnCoeffUsigma (σ ν : ℝ) : ℝ := (3 * ν * σ / 2) * (3 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 3)

/-- Definitional equation for `vnCoeffUsigma`. -/
theorem vnCoeffUsigma_def (σ ν : ℝ) :
    vnCoeffUsigma σ ν = (3 * ν * σ / 2) * (3 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 3) := by rfl

/-- Compact tangential-velocity-to-pressure $\cos\xi \sin(\eta/2)$ coefficient
$v_{xy}(\nu) = \nu^2(4\nu - 3)/12$ (`main.tex` L1922). -/
def vnCoeffVxy (ν : ℝ) : ℝ := ν ^ 2 * (4 * ν - 3) / 12

/-- Definitional equation for `vnCoeffVxy`. -/
theorem vnCoeffVxy_def (ν : ℝ) : vnCoeffVxy ν = ν ^ 2 * (4 * ν - 3) / 12 := by rfl

/-- Compact tangential-velocity-to-pressure $\cos(\xi/2)\sin(\eta/2)$ coefficient
$v_{hy}(\nu) = -\nu^2(2\nu - 3)/3$ (`main.tex` L1923). -/
def vnCoeffVhy (ν : ℝ) : ℝ := -(ν ^ 2 * (2 * ν - 3)) / 3

/-- Definitional equation for `vnCoeffVhy`. -/
theorem vnCoeffVhy_def (ν : ℝ) : vnCoeffVhy ν = -(ν ^ 2 * (2 * ν - 3)) / 3 := by rfl

/-- Compact tangential-velocity-to-pressure $\sin(\eta/2)$ coefficient
$v_y(\nu) = \nu(4\nu^2 - 9\nu + 6)/6$ (`main.tex` L1924). -/
def vnCoeffVy (ν : ℝ) : ℝ := ν * (4 * ν ^ 2 - 9 * ν + 6) / 6

/-- Definitional equation for `vnCoeffVy`. -/
theorem vnCoeffVy_def (ν : ℝ) : vnCoeffVy ν = ν * (4 * ν ^ 2 - 9 * ν + 6) / 6 := by rfl

/-- Real even pressure-pressure Fourier gain part $\mathcal{P}(\xi, \eta, \nu)$ (`main.tex`
L1880–1888). -/
def vnPressureReal (ξ η ν : ℝ) : ℝ :=
  vnCoeffP0 ν +
    2 * vnCoeffPx ν * Real.cos ξ +
    2 * vnCoeffPsigma (cellSincFactor ξ η) ν * Real.cos (ξ / 2) +
    2 * vnCoeffPy ν * Real.cos (η / 2) +
    4 * vnCoeffPxy ν * Real.cos ξ * Real.cos (η / 2) +
    4 * vnCoeffPhy ν * Real.cos (ξ / 2) * Real.cos (η / 2)

/-- Definitional equation for `vnPressureReal`. -/
theorem vnPressureReal_def (ξ η ν : ℝ) :
    vnPressureReal ξ η ν =
      vnCoeffP0 ν +
        2 * vnCoeffPx ν * Real.cos ξ +
        2 * vnCoeffPsigma (cellSincFactor ξ η) ν * Real.cos (ξ / 2) +
        2 * vnCoeffPy ν * Real.cos (η / 2) +
        4 * vnCoeffPxy ν * Real.cos ξ * Real.cos (η / 2) +
        4 * vnCoeffPhy ν * Real.cos (ξ / 2) * Real.cos (η / 2) := by rfl

/-- Imaginary normal-velocity-to-pressure Fourier gain part $\mathcal{U}(\xi, \eta, \nu)$
(`main.tex` L1904–1908). -/
def vnVelImagU (ξ η ν : ℝ) : ℝ :=
  4 * vnCoeffUxy ν * Real.sin ξ * Real.cos (η / 2) +
    2 * vnCoeffUx ν * Real.sin ξ +
    4 * vnCoeffUhy ν * Real.sin (ξ / 2) * Real.cos (η / 2) +
    2 * vnCoeffUsigma (cellSincFactor ξ η) ν * Real.sin (ξ / 2)

/-- Definitional equation for `vnVelImagU`. -/
theorem vnVelImagU_def (ξ η ν : ℝ) :
    vnVelImagU ξ η ν =
      4 * vnCoeffUxy ν * Real.sin ξ * Real.cos (η / 2) +
        2 * vnCoeffUx ν * Real.sin ξ +
        4 * vnCoeffUhy ν * Real.sin (ξ / 2) * Real.cos (η / 2) +
        2 * vnCoeffUsigma (cellSincFactor ξ η) ν * Real.sin (ξ / 2) := by rfl

/-- Imaginary tangential-velocity-to-pressure Fourier gain part $\mathcal{V}(\xi, \eta, \nu)$
(`main.tex` L1910–1913). -/
def vnVelImagV (ξ η ν : ℝ) : ℝ :=
  4 * vnCoeffVxy ν * Real.cos ξ * Real.sin (η / 2) +
    4 * vnCoeffVhy ν * Real.cos (ξ / 2) * Real.sin (η / 2) +
    2 * vnCoeffVy ν * Real.sin (η / 2)

/-- Definitional equation for `vnVelImagV`. -/
theorem vnVelImagV_def (ξ η ν : ℝ) :
    vnVelImagV ξ η ν =
      4 * vnCoeffVxy ν * Real.cos ξ * Real.sin (η / 2) +
        4 * vnCoeffVhy ν * Real.cos (ξ / 2) * Real.sin (η / 2) +
        2 * vnCoeffVy ν * Real.sin (η / 2) := by rfl

private lemma exp_I_add_exp_neg_I (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
      2 * (Real.cos θ : ℂ) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_I_sub_exp_neg_I (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ)) =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma four_exp_cos_cos (a b : ℝ) :
    Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((-a + b : ℝ) : ℂ)) =
      4 * (Real.cos a : ℂ) * (Real.cos b : ℂ) := by
  have heq : Complex.exp (Complex.I * ((-a + b : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((a - b : ℝ) : ℂ)) := by congr 1; push_cast; ring
  rw [heq, show Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((a - b : ℝ) : ℂ)) =
      (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((a - b : ℝ) : ℂ))) +
      (Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ))) by ring,
    exp_I_add_exp_neg_I, exp_I_add_exp_neg_I, Real.cos_sub, Real.cos_add]
  push_cast; ring

private lemma four_exp_sin_cos (a b : ℝ) :
    (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) -
      Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ))) +
      (Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((-a + b : ℝ) : ℂ))) =
      4 * Complex.I * (Real.sin a : ℂ) * (Real.cos b : ℂ) := by
  have heq : Complex.exp (Complex.I * ((-a + b : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((a - b : ℝ) : ℂ)) := by congr 1; push_cast; ring
  rw [heq, show (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ))) +
        (Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((a - b : ℝ) : ℂ))) =
      (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((a - b : ℝ) : ℂ))) +
      (Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ))) by ring,
    exp_I_sub_exp_neg_I, exp_I_sub_exp_neg_I, Real.sin_sub, Real.sin_add]
  push_cast; ring

private lemma four_exp_cos_sin (a b : ℝ) :
    (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ))) -
      (Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((-a + b : ℝ) : ℂ))) =
      -4 * Complex.I * (Real.cos a : ℂ) * (Real.sin b : ℂ) := by
  have heq : Complex.exp (Complex.I * ((-a + b : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((a - b : ℝ) : ℂ)) := by congr 1; push_cast; ring
  rw [heq, show (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ))) -
        (Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((a - b : ℝ) : ℂ))) =
      (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((a - b : ℝ) : ℂ))) -
      (Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * ((a + b : ℝ) : ℂ))) by ring,
    exp_I_sub_exp_neg_I, exp_I_sub_exp_neg_I, Real.sin_sub, Real.sin_add]
  push_cast; ring

private lemma rightCenterPhase_add_leftCenterPhase (ξ η : ℝ) :
    rightCenterPhase ξ η + leftCenterPhase ξ η =
      ((9 / 2 * cellSincFactor ξ η * Real.cos (ξ / 2) -
        (1 / 4) * Real.cos (η / 2) -
        (1 / 4) * Real.cos ξ * Real.cos (η / 2) -
        (1 / 2) - (1 / 2) * Real.cos ξ -
        Real.cos (ξ / 2) * Real.cos (η / 2) : ℝ) : ℂ) := by
  rw [rightCenterPhase_def, leftCenterPhase_def]
  have hc : (cellSincFactor ξ η : ℂ) * Complex.exp (Complex.I * ((ξ / 2 : ℝ) : ℂ)) +
      (cellSincFactor ξ η : ℂ) * Complex.exp (-Complex.I * ((ξ / 2 : ℝ) : ℂ)) =
      2 * (cellSincFactor ξ η : ℂ) * (Real.cos (ξ / 2) : ℂ) := by
    rw [← mul_add, exp_I_add_exp_neg_I]; ring
  have h1 : (ξ - η) / 2 = ξ / 2 - η / 2 := by ring
  have h2 : (ξ + η) / 2 = ξ / 2 + η / 2 := by ring
  have h3 : (-ξ + η) / 2 = -(ξ / 2) + η / 2 := by ring
  rw [h1, h2, h3]
  have hpush : (9 / 4 : ℂ) * (2 * (cellSincFactor ξ η : ℂ) * (Real.cos (ξ / 2) : ℂ)) -
      (1 / 8 : ℂ) * (2 * (Real.cos (η / 2) : ℂ)) -
      (1 / 16 : ℂ) * (4 * (Real.cos ξ : ℂ) * (Real.cos (η / 2) : ℂ)) -
      (1 / 4 : ℂ) * (2 * (Real.cos ξ : ℂ)) -
      (1 / 4 : ℂ) * (4 * (Real.cos (ξ / 2) : ℂ) * (Real.cos (η / 2) : ℂ)) - (1 / 2 : ℂ) =
      ((9 / 2 * cellSincFactor ξ η * Real.cos (ξ / 2) -
        (1 / 4) * Real.cos (η / 2) -
        (1 / 4) * Real.cos ξ * Real.cos (η / 2) -
        (1 / 2) - (1 / 2) * Real.cos ξ -
        Real.cos (ξ / 2) * Real.cos (η / 2) : ℝ) : ℂ) := by push_cast; ring
  linear_combination (9 / 4 : ℂ) * hc -
    (1 / 8 : ℂ) * exp_I_add_exp_neg_I (η / 2) -
    (1 / 16 : ℂ) * four_exp_cos_cos ξ (η / 2) -
    (1 / 4 : ℂ) * exp_I_add_exp_neg_I ξ -
    (1 / 4 : ℂ) * four_exp_cos_cos (ξ / 2) (η / 2) + hpush

private lemma rightCenterPhase_sub_leftCenterPhase (ξ η : ℝ) :
    rightCenterPhase ξ η - leftCenterPhase ξ η =
      Complex.I * ((9 / 2 * cellSincFactor ξ η * Real.sin (ξ / 2) -
        (1 / 4) * Real.sin ξ * Real.cos (η / 2) -
        (1 / 2) * Real.sin ξ -
        Real.sin (ξ / 2) * Real.cos (η / 2) : ℝ) : ℂ) := by
  rw [rightCenterPhase_def, leftCenterPhase_def]
  have hc : (cellSincFactor ξ η : ℂ) * Complex.exp (Complex.I * ((ξ / 2 : ℝ) : ℂ)) -
      (cellSincFactor ξ η : ℂ) * Complex.exp (-Complex.I * ((ξ / 2 : ℝ) : ℂ)) =
      2 * Complex.I * (cellSincFactor ξ η : ℂ) * (Real.sin (ξ / 2) : ℂ) := by
    rw [← mul_sub, exp_I_sub_exp_neg_I]; ring
  have h1 : (ξ - η) / 2 = ξ / 2 - η / 2 := by ring
  have h2 : (ξ + η) / 2 = ξ / 2 + η / 2 := by ring
  have h3 : (-ξ + η) / 2 = -(ξ / 2) + η / 2 := by ring
  rw [h1, h2, h3]
  have hpush : (9 / 4 : ℂ) * (2 * Complex.I * (cellSincFactor ξ η : ℂ) * (Real.sin (ξ / 2) : ℂ)) -
      (1 / 16 : ℂ) * (4 * Complex.I * (Real.sin ξ : ℂ) * (Real.cos (η / 2) : ℂ)) -
      (1 / 4 : ℂ) * (2 * Complex.I * (Real.sin ξ : ℂ)) -
      (1 / 4 : ℂ) * (4 * Complex.I * (Real.sin (ξ / 2) : ℂ) * (Real.cos (η / 2) : ℂ)) =
      Complex.I * ((9 / 2 * cellSincFactor ξ η * Real.sin (ξ / 2) -
        (1 / 4) * Real.sin ξ * Real.cos (η / 2) -
        (1 / 2) * Real.sin ξ -
        Real.sin (ξ / 2) * Real.cos (η / 2) : ℝ) : ℂ) := by push_cast; ring
  linear_combination (9 / 4 : ℂ) * hc -
    (1 / 16 : ℂ) * four_exp_sin_cos ξ (η / 2) -
    (1 / 4 : ℂ) * exp_I_sub_exp_neg_I ξ -
    (1 / 4 : ℂ) * four_exp_sin_cos (ξ / 2) (η / 2) + hpush

/-- Exact trigonometric evaluation of the conjugate-pair pressure-pressure contraction
$\langle A^R_{pp}, \Phi^R \rangle + \langle A^L_{pp}, \Phi^L \rangle =
\mathcal{P}(\xi, \eta, \nu)$. -/
theorem stencilPairComplex_pp_phaseArray (ξ η ν : ℝ) :
    stencilPairComplex (stencilARpp ν) (phaseArrayR ξ η) +
        stencilPairComplex (stencilALpp ν) (phaseArrayL ξ η) =
      (vnPressureReal ξ η ν : ℂ) := by
  rw [stencilPairComplex_eq_nine, stencilPairComplex_eq_nine]
  simp only [stencilARpp_def, stencilALpp_def, phaseArrayR_def, phaseArrayL_def]
  have h1 : (ξ - η) / 2 = ξ / 2 - η / 2 := by ring
  have h2 : (ξ + η) / 2 = ξ / 2 + η / 2 := by ring
  have h3 : (-ξ + η) / 2 = -(ξ / 2) + η / 2 := by ring
  rw [h1, h2, h3]
  set w00 : ℂ := ((ν ^ 2 * (4 * ν ^ 2 - 9 * ν + 6) / 6 : ℝ) : ℂ)
  set w01 : ℂ := ((-(8 * ν ^ 4 - 18 * ν ^ 3 + 6 * ν ^ 2 + 9 * ν - 3) / 6 : ℝ) : ℂ)
  set w10 : ℂ := ((-(2 * ν ^ 3 * (2 * ν - 3)) / 3 : ℝ) : ℂ)
  set w11 : ℂ := ((2 * ν * (4 * ν ^ 3 - 6 * ν ^ 2 - 3 * ν + 3) / 3 : ℝ) : ℂ)
  set w20 : ℂ := ((ν ^ 3 * (4 * ν - 3) / 6 : ℝ) : ℂ)
  set w21 : ℂ := ((-(ν * (8 * ν ^ 3 - 6 * ν ^ 2 - 6 * ν + 3)) / 6 : ℝ) : ℂ)
  have hcast : w00 * (4 * (Real.cos (η / 2) : ℂ)) + w01 * 2 +
      w10 * (4 * (Real.cos (ξ / 2) : ℂ) * (Real.cos (η / 2) : ℂ)) +
      w11 * ((9 / 2 * cellSincFactor ξ η * Real.cos (ξ / 2) -
        (1 / 4) * Real.cos (η / 2) - (1 / 4) * Real.cos ξ * Real.cos (η / 2) -
        (1 / 2) - (1 / 2) * Real.cos ξ - Real.cos (ξ / 2) * Real.cos (η / 2) : ℝ) : ℂ) +
      w20 * (4 * (Real.cos ξ : ℂ) * (Real.cos (η / 2) : ℂ)) +
      w21 * (2 * (Real.cos ξ : ℂ)) = (vnPressureReal ξ η ν : ℂ) := by
    dsimp only [w00, w01, w10, w11, w20, w21]
    rw [vnPressureReal_def, vnCoeffP0_def, vnCoeffPx_def, vnCoeffPsigma_def, vnCoeffPy_def,
      vnCoeffPxy_def, vnCoeffPhy_def]
    push_cast; ring
  linear_combination 2 * w00 * exp_I_add_exp_neg_I (η / 2) +
    w10 * four_exp_cos_cos (ξ / 2) (η / 2) +
    w11 * rightCenterPhase_add_leftCenterPhase ξ η +
    w20 * four_exp_cos_cos ξ (η / 2) +
    w21 * exp_I_add_exp_neg_I ξ + hcast

/-- Exact trigonometric evaluation of the normal-velocity-to-pressure contraction
$\langle A^R_{up}, \Phi^R \rangle + \langle A^L_{up}, \Phi^L \rangle =
-i\,\mathcal{U}(\xi, \eta, \nu)$. -/
theorem stencilPairComplex_up_phaseArray (ξ η ν : ℝ) :
    stencilPairComplex (stencilARup ν) (phaseArrayR ξ η) +
        stencilPairComplex (stencilALup ν) (phaseArrayL ξ η) =
      -Complex.I * (vnVelImagU ξ η ν : ℂ) := by
  rw [stencilPairComplex_eq_nine, stencilPairComplex_eq_nine]
  simp only [stencilARup_def, stencilALup_def, phaseArrayR_def, phaseArrayL_def]
  have h1 : (ξ - η) / 2 = ξ / 2 - η / 2 := by ring
  have h2 : (ξ + η) / 2 = ξ / 2 + η / 2 := by ring
  have h3 : (-ξ + η) / 2 = -(ξ / 2) + η / 2 := by ring
  rw [h1, h2, h3]
  have hw00 : ((-(ν ^ 2 * (ν - 1) ^ 2) / 2 : ℝ) : ℂ) = -((ν ^ 2 * (ν - 1) ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hw01 : (((ν - 1) * (2 * ν ^ 3 - 2 * ν ^ 2 - 2 * ν + 1) / 2 : ℝ) : ℂ) =
      -((-((ν - 1) * (2 * ν ^ 3 - 2 * ν ^ 2 - 2 * ν + 1)) / 2 : ℝ) : ℂ) := by push_cast; ring
  have hw10 : ((-(ν ^ 3 * (3 * ν - 4)) / 3 : ℝ) : ℂ) = -((ν ^ 3 * (3 * ν - 4) / 3 : ℝ) : ℂ) := by
    push_cast; ring
  have hw11 : ((-(2 * ν * (3 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 3)) / 3 : ℝ) : ℂ) =
      -((2 * ν * (3 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 3) / 3 : ℝ) : ℂ) := by push_cast; ring
  have hw20 : ((-(ν ^ 3 * (3 * ν - 2)) / 6 : ℝ) : ℂ) = -((ν ^ 3 * (3 * ν - 2) / 6 : ℝ) : ℂ) := by
    push_cast; ring
  have hw21 : ((-(ν * (6 * ν ^ 3 - 4 * ν ^ 2 - 6 * ν + 3)) / 6 : ℝ) : ℂ) =
      -((ν * (6 * ν ^ 3 - 4 * ν ^ 2 - 6 * ν + 3) / 6 : ℝ) : ℂ) := by push_cast; ring
  rw [hw00, hw01, hw10, hw11, hw20, hw21]
  set u10 : ℂ := ((ν ^ 3 * (3 * ν - 4) / 3 : ℝ) : ℂ)
  set u11 : ℂ := ((2 * ν * (3 * ν ^ 3 - 4 * ν ^ 2 - 3 * ν + 3) / 3 : ℝ) : ℂ)
  set u20 : ℂ := ((ν ^ 3 * (3 * ν - 2) / 6 : ℝ) : ℂ)
  set u21 : ℂ := ((ν * (6 * ν ^ 3 - 4 * ν ^ 2 - 6 * ν + 3) / 6 : ℝ) : ℂ)
  have hcast : u10 * (4 * Complex.I * (Real.sin (ξ / 2) : ℂ) * (Real.cos (η / 2) : ℂ)) -
      u11 * (Complex.I * ((9 / 2 * cellSincFactor ξ η * Real.sin (ξ / 2) -
        (1 / 4) * Real.sin ξ * Real.cos (η / 2) - (1 / 2) * Real.sin ξ -
        Real.sin (ξ / 2) * Real.cos (η / 2) : ℝ) : ℂ)) -
      u20 * (4 * Complex.I * (Real.sin ξ : ℂ) * (Real.cos (η / 2) : ℂ)) +
      u21 * (2 * Complex.I * (Real.sin ξ : ℂ)) = -Complex.I * (vnVelImagU ξ η ν : ℂ) := by
    dsimp only [u10, u11, u20, u21]
    rw [vnVelImagU_def, vnCoeffUxy_def, vnCoeffUx_def, vnCoeffUhy_def, vnCoeffUsigma_def]
    push_cast; ring
  linear_combination u10 * four_exp_sin_cos (ξ / 2) (η / 2) -
    u11 * rightCenterPhase_sub_leftCenterPhase ξ η -
    u20 * four_exp_sin_cos ξ (η / 2) +
    u21 * exp_I_sub_exp_neg_I ξ + hcast

/-- Exact trigonometric evaluation of the tangential-velocity-to-pressure contraction
$\langle A^R_{vp}, \Phi^R \rangle + \langle A^L_{vp}, \Phi^L \rangle =
-i\,\mathcal{V}(\xi, \eta, \nu)$. -/
theorem stencilPairComplex_vp_phaseArray (ξ η ν : ℝ) :
    stencilPairComplex (stencilARvp ν) (phaseArrayR ξ η) +
        stencilPairComplex (stencilALvp ν) (phaseArrayL ξ η) =
      -Complex.I * (vnVelImagV ξ η ν : ℂ) := by
  rw [stencilPairComplex_eq_nine, stencilPairComplex_eq_nine]
  simp only [stencilARvp_def, stencilALvp_def, phaseArrayR_def, phaseArrayL_def,
    Complex.ofReal_zero, zero_mul, add_zero]
  have h1 : (ξ - η) / 2 = ξ / 2 - η / 2 := by ring
  have h2 : (ξ + η) / 2 = ξ / 2 + η / 2 := by ring
  have h3 : (-ξ + η) / 2 = -(ξ / 2) + η / 2 := by ring
  rw [h1, h2, h3]
  have hv0 : ((-(ν * (4 * ν ^ 2 - 9 * ν + 6)) / 12 : ℝ) : ℂ) =
      -((ν * (4 * ν ^ 2 - 9 * ν + 6) / 12 : ℝ) : ℂ) := by push_cast; ring
  have hv1 : ((-(ν ^ 2 * (2 * ν - 3)) / 3 : ℝ) : ℂ) =
      -((ν ^ 2 * (2 * ν - 3) / 3 : ℝ) : ℂ) := by push_cast; ring
  have hv2 : ((-(ν ^ 2 * (4 * ν - 3)) / 12 : ℝ) : ℂ) =
      -((ν ^ 2 * (4 * ν - 3) / 12 : ℝ) : ℂ) := by push_cast; ring
  rw [hv0, hv1, hv2]
  set v0 : ℂ := ((ν * (4 * ν ^ 2 - 9 * ν + 6) / 12 : ℝ) : ℂ)
  set v1 : ℂ := ((ν ^ 2 * (2 * ν - 3) / 3 : ℝ) : ℂ)
  set v2 : ℂ := ((ν ^ 2 * (4 * ν - 3) / 12 : ℝ) : ℂ)
  have hcast : -2 * v0 * (2 * Complex.I * (Real.sin (η / 2) : ℂ)) -
      v1 * (-4 * Complex.I * (Real.cos (ξ / 2) : ℂ) * (Real.sin (η / 2) : ℂ)) +
      v2 * (-4 * Complex.I * (Real.cos ξ : ℂ) * (Real.sin (η / 2) : ℂ)) =
      -Complex.I * (vnVelImagV ξ η ν : ℂ) := by
    dsimp only [v0, v1, v2]
    rw [vnVelImagV_def, vnCoeffVxy_def, vnCoeffVhy_def, vnCoeffVy_def]
    push_cast; ring
  linear_combination -2 * v0 * exp_I_sub_exp_neg_I (η / 2) -
    v1 * four_exp_cos_sin (ξ / 2) (η / 2) +
    v2 * four_exp_cos_sin ξ (η / 2) + hcast

/-- **Compact Trigonometric Decomposition of the Vertical-Edge Scalar Acoustic Pressure Gain**
(`main.tex` `\label{eq:scalar-acoustic-pressure-gain-compact}`, L1868–1875):
$g_{p,\mathrm{ac}}^{E_v, s} = \mathcal{P}(\xi, \eta, \nu) - i\,s\bigl[\widehat{k}_x\,
\mathcal{U}(\xi, \eta, \nu) + \widehat{k}_y\,\mathcal{V}(\xi, \eta, \nu)\bigr]$. -/
theorem scalarAcousticPressureGain_eq_compact (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureGain s kxHat kyHat ξ η ν =
      (vnPressureReal ξ η ν : ℂ) -
        Complex.I * (s : ℂ) *
          ((kxHat : ℂ) * (vnVelImagU ξ η ν : ℂ) + (kyHat : ℂ) * (vnVelImagV ξ η ν : ℂ)) := by
  rw [scalarAcousticPressureGain_def]
  linear_combination stencilPairComplex_pp_phaseArray ξ η ν +
    (s : ℂ) * (kxHat : ℂ) * stencilPairComplex_up_phaseArray ξ η ν +
    (s : ℂ) * (kyHat : ℂ) * stencilPairComplex_vp_phaseArray ξ η ν

/-- Real part of `scalarAcousticPressureGain` equals `vnPressureReal ξ η ν`. -/
@[simp] theorem re_scalarAcousticPressureGain (s kxHat kyHat ξ η ν : ℝ) :
    (scalarAcousticPressureGain s kxHat kyHat ξ η ν).re = vnPressureReal ξ η ν := by
  rw [scalarAcousticPressureGain_eq_compact]
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Imaginary part of `scalarAcousticPressureGain` equals
$-s (\widehat{k}_x \mathcal{U} + \widehat{k}_y \mathcal{V})$. -/
@[simp] theorem im_scalarAcousticPressureGain (s kxHat kyHat ξ η ν : ℝ) :
    (scalarAcousticPressureGain s kxHat kyHat ξ η ν).im =
      -s * (kxHat * vnVelImagU ξ η ν + kyHat * vnVelImagV ξ η ν) := by
  rw [scalarAcousticPressureGain_eq_compact]
  simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-! ### 2. Parity, Conjugation, Acoustic Density Gain, and Clean Pressure Error -/

/-- `vnPressureReal` is even in $\xi$ (`main.tex` L1927–1928). -/
theorem vnPressureReal_neg_left (ξ η ν : ℝ) :
    vnPressureReal (-ξ) η ν = vnPressureReal ξ η ν := by
  rw [vnPressureReal_def, vnPressureReal_def, cellSincFactor_neg_left, Real.cos_neg, neg_div,
    Real.cos_neg]

/-- `vnPressureReal` is even in $\eta$ (`main.tex` L1927–1928). -/
theorem vnPressureReal_neg_right (ξ η ν : ℝ) :
    vnPressureReal ξ (-η) ν = vnPressureReal ξ η ν := by
  rw [vnPressureReal_def, vnPressureReal_def, cellSincFactor_neg_right, neg_div, Real.cos_neg]

/-- `vnPressureReal` is even under $(\xi, \eta) \mapsto (-\xi, -\eta)$. -/
theorem vnPressureReal_neg_neg (ξ η ν : ℝ) :
    vnPressureReal (-ξ) (-η) ν = vnPressureReal ξ η ν := by
  rw [vnPressureReal_neg_left, vnPressureReal_neg_right]

/-- `vnVelImagU` is odd in $\xi$ (`main.tex` L1928–1930). -/
theorem vnVelImagU_neg_left (ξ η ν : ℝ) :
    vnVelImagU (-ξ) η ν = -vnVelImagU ξ η ν := by
  rw [vnVelImagU_def, vnVelImagU_def, cellSincFactor_neg_left, Real.sin_neg, neg_div, Real.sin_neg]
  ring

/-- `vnVelImagU` is even in $\eta$ (`main.tex` L1928–1930). -/
theorem vnVelImagU_neg_right (ξ η ν : ℝ) :
    vnVelImagU ξ (-η) ν = vnVelImagU ξ η ν := by
  rw [vnVelImagU_def, vnVelImagU_def, cellSincFactor_neg_right, neg_div, Real.cos_neg]

/-- `vnVelImagU` is odd under $(\xi, \eta) \mapsto (-\xi, -\eta)$. -/
theorem vnVelImagU_neg_neg (ξ η ν : ℝ) :
    vnVelImagU (-ξ) (-η) ν = -vnVelImagU ξ η ν := by
  rw [vnVelImagU_neg_left, vnVelImagU_neg_right]

/-- `vnVelImagV` is even in $\xi$ (`main.tex` L1928–1930). -/
theorem vnVelImagV_neg_left (ξ η ν : ℝ) :
    vnVelImagV (-ξ) η ν = vnVelImagV ξ η ν := by
  rw [vnVelImagV_def, vnVelImagV_def, Real.cos_neg, neg_div, Real.cos_neg]

/-- `vnVelImagV` is odd in $\eta$ (`main.tex` L1928–1930). -/
theorem vnVelImagV_neg_right (ξ η ν : ℝ) :
    vnVelImagV ξ (-η) ν = -vnVelImagV ξ η ν := by
  rw [vnVelImagV_def, vnVelImagV_def, neg_div, Real.sin_neg]
  ring

/-- `vnVelImagV` is odd under $(\xi, \eta) \mapsto (-\xi, -\eta)$. -/
theorem vnVelImagV_neg_neg (ξ η ν : ℝ) :
    vnVelImagV (-ξ) (-η) ν = -vnVelImagV ξ η ν := by
  rw [vnVelImagV_neg_left, vnVelImagV_neg_right]

/-- At $(\xi, \eta) = (0, 0)$, `vnPressureReal 0 0 ν = 1` for all $\nu \in \mathbb{R}$. -/
@[simp] theorem vnPressureReal_zero_zero (ν : ℝ) : vnPressureReal 0 0 ν = 1 := by
  rw [vnPressureReal_def, vnCoeffP0_def, vnCoeffPx_def, vnCoeffPsigma_def, vnCoeffPy_def,
    vnCoeffPxy_def, vnCoeffPhy_def, cellSincFactor_zero_zero]
  simp only [zero_div, Real.cos_zero, mul_one]
  ring

/-- At $\nu = 0$, `vnPressureReal ξ η 0 = 1` for all $(\xi, \eta) \in \mathbb{R}^2$. -/
@[simp] theorem vnPressureReal_nu_zero (ξ η : ℝ) : vnPressureReal ξ η 0 = 1 := by
  rw [vnPressureReal_def, vnCoeffP0_def, vnCoeffPx_def, vnCoeffPsigma_def, vnCoeffPy_def,
    vnCoeffPxy_def, vnCoeffPhy_def]
  ring

/-- At $\xi = 0$, `vnVelImagU 0 η ν = 0`. -/
@[simp] theorem vnVelImagU_zero_left (η ν : ℝ) : vnVelImagU 0 η ν = 0 := by
  simp [vnVelImagU_def]

/-- At $\nu = 0$, `vnVelImagU ξ η 0 = 0`. -/
@[simp] theorem vnVelImagU_nu_zero (ξ η : ℝ) : vnVelImagU ξ η 0 = 0 := by
  rw [vnVelImagU_def, vnCoeffUxy_def, vnCoeffUx_def, vnCoeffUhy_def, vnCoeffUsigma_def]
  ring

/-- At $\eta = 0$, `vnVelImagV ξ 0 ν = 0`. -/
@[simp] theorem vnVelImagV_zero_right (ξ ν : ℝ) : vnVelImagV ξ 0 ν = 0 := by
  simp [vnVelImagV_def]

/-- At $\nu = 0$, `vnVelImagV ξ η 0 = 0`. -/
@[simp] theorem vnVelImagV_nu_zero (ξ η : ℝ) : vnVelImagV ξ η 0 = 0 := by
  rw [vnVelImagV_def, vnCoeffVxy_def, vnCoeffVhy_def, vnCoeffVy_def]
  ring

/-- Exact closed form of `vnVelImagV` on purely tangential Fourier modes ($\xi = 0$):
$\mathcal{V}(0, \eta, \nu) = 2\nu\sin(\eta / 2)$ for all $\eta, \nu \in \mathbb{R}$. -/
theorem vnVelImagV_zero_left (η ν : ℝ) :
    vnVelImagV 0 η ν = 2 * ν * Real.sin (η / 2) := by
  rw [vnVelImagV_def, vnCoeffVxy_def, vnCoeffVhy_def, vnCoeffVy_def, zero_div, Real.cos_zero]
  ring

/-- At $(\xi, \eta) = (0, 0)$, `scalarAcousticPressureGain` equals `1`. -/
@[simp] theorem scalarAcousticPressureGain_zero_zero (s kxHat kyHat ν : ℝ) :
    scalarAcousticPressureGain s kxHat kyHat 0 0 ν = 1 := by
  rw [scalarAcousticPressureGain_eq_compact]; simp

/-- At $\nu = 0$, `scalarAcousticPressureGain` equals `1` for every wavevector. -/
@[simp] theorem scalarAcousticPressureGain_nu_zero (s kxHat kyHat ξ η : ℝ) :
    scalarAcousticPressureGain s kxHat kyHat ξ η 0 = 1 := by
  rw [scalarAcousticPressureGain_eq_compact]; simp

/-- Reversing the acoustic family sign $s \mapsto -s$ conjugates `scalarAcousticPressureGain`
(`main.tex` L1927–1930). -/
theorem scalarAcousticPressureGain_neg_branch (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureGain (-s) kxHat kyHat ξ η ν =
      starRingEnd ℂ (scalarAcousticPressureGain s kxHat kyHat ξ η ν) := by
  rw [scalarAcousticPressureGain_eq_compact, scalarAcousticPressureGain_eq_compact]
  simp only [Complex.ofReal_neg, map_sub, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Reversing $(\xi, \eta) \mapsto (-\xi, -\eta)$ at fixed $(\widehat{k}_x, \widehat{k}_y)$
conjugates `scalarAcousticPressureGain` (`main.tex` L1927–1930). -/
theorem scalarAcousticPressureGain_neg_wavevector (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureGain s kxHat kyHat (-ξ) (-η) ν =
      starRingEnd ℂ (scalarAcousticPressureGain s kxHat kyHat ξ η ν) := by
  rw [scalarAcousticPressureGain_eq_compact, scalarAcousticPressureGain_eq_compact,
    vnPressureReal_neg_neg, vnVelImagU_neg_neg, vnVelImagV_neg_neg]
  simp only [Complex.ofReal_neg, map_sub, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Reflection invariance across $x = 0$: negating both $\widehat{k}_x$ and $\xi$ leaves
`scalarAcousticPressureGain` invariant. -/
theorem scalarAcousticPressureGain_reflect_x (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureGain s (-kxHat) kyHat (-ξ) η ν =
      scalarAcousticPressureGain s kxHat kyHat ξ η ν := by
  rw [scalarAcousticPressureGain_eq_compact, scalarAcousticPressureGain_eq_compact,
    vnPressureReal_neg_left, vnVelImagU_neg_left, vnVelImagV_neg_left]
  push_cast; ring

/-- Reflection invariance across $y = 0$: negating both $\widehat{k}_y$ and $\eta$ leaves
`scalarAcousticPressureGain` invariant. -/
theorem scalarAcousticPressureGain_reflect_y (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureGain s kxHat (-kyHat) ξ (-η) ν =
      scalarAcousticPressureGain s kxHat kyHat ξ η ν := by
  rw [scalarAcousticPressureGain_eq_compact, scalarAcousticPressureGain_eq_compact,
    vnPressureReal_neg_right, vnVelImagU_neg_right, vnVelImagV_neg_right]
  push_cast; ring

/-- Simultaneous wave-vector and direction inversion leaves `scalarAcousticPressureGain`
invariant. -/
theorem scalarAcousticPressureGain_neg_all (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureGain s (-kxHat) (-kyHat) (-ξ) (-η) ν =
      scalarAcousticPressureGain s kxHat kyHat ξ η ν := by
  rw [scalarAcousticPressureGain_reflect_x, scalarAcousticPressureGain_reflect_y]

/-- **Linearized Acoustic Density Gain Identity** (`main.tex` L1944–1952): when the incoming
Fourier mode satisfies the isentropic acoustic relation $\widehat{\rho}^n = \widehat{p} / c_0^2$
($c_0 \neq 0$, $\widehat{\rho}^n \neq 0$), the frozen-invariant density update
$\widehat{\rho}_{\mathrm{ac}}^{n+1} = \widehat{\rho}^n + (g \widehat{p} - \widehat{p}) / c_0^2$
has exact scalar gain $\widehat{\rho}_{\mathrm{ac}}^{n+1} / \widehat{\rho}^n = g$. -/
theorem acousticDensityGain_eq_pressureGain {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {ρHat pHat : ℂ}
    (hρ : ρHat = pHat / (c₀ : ℂ) ^ 2) (hρ_ne : ρHat ≠ 0) (gAc : ℂ) :
    (ρHat + (gAc * pHat - pHat) / (c₀ : ℂ) ^ 2) / ρHat = gAc := by
  have hc₀C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  have hc₀2 : (c₀ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hc₀C
  have hp : pHat = ρHat * (c₀ : ℂ) ^ 2 := by rw [hρ, div_mul_cancel₀ _ hc₀2]
  rw [hp]
  field_simp [hc₀C, hρ_ne]
  ring

/-- Compatibility of the complex density gain formula with `vertEdgeAcousticRho` applied to real
and imaginary parts (`main.tex` L1946–1952, L2385–2388). -/
theorem vertEdgeAcousticRho_fourier_gain_eq {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {ρHat pHat : ℂ}
    (hρ : ρHat = pHat / (c₀ : ℂ) ^ 2) (gAc : ℂ) :
    (vertEdgeAcousticRho ρHat.re pHat.re c₀ (gAc * pHat).re : ℂ) +
        Complex.I * (vertEdgeAcousticRho ρHat.im pHat.im c₀ (gAc * pHat).im : ℂ) =
      gAc * ρHat := by
  rw [vertEdgeAcousticRho_def, vertEdgeAcousticRho_def]
  have hc₀C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  have hc₀2 : (c₀ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hc₀C
  have hp : pHat = ρHat * (c₀ : ℂ) ^ 2 := by rw [hρ, div_mul_cancel₀ _ hc₀2]
  have hre : (ρHat.re : ℂ) + Complex.I * (ρHat.im : ℂ) = ρHat := by
    simpa [mul_comm] using Complex.re_add_im ρHat
  have hpre : (pHat.re : ℂ) + Complex.I * (pHat.im : ℂ) = pHat := by
    simpa [mul_comm] using Complex.re_add_im pHat
  have hgre : ((gAc * pHat).re : ℂ) + Complex.I * ((gAc * pHat).im : ℂ) = gAc * pHat := by
    simpa [mul_comm] using Complex.re_add_im (gAc * pHat)
  push_cast
  calc (ρHat.re : ℂ) + (((gAc * pHat).re : ℂ) - (pHat.re : ℂ)) / (c₀ : ℂ) ^ 2 +
        Complex.I * ((ρHat.im : ℂ) + (((gAc * pHat).im : ℂ) - (pHat.im : ℂ)) / (c₀ : ℂ) ^ 2)
      = ((ρHat.re : ℂ) + Complex.I * (ρHat.im : ℂ)) +
          ((((gAc * pHat).re : ℂ) + Complex.I * ((gAc * pHat).im : ℂ)) -
            ((pHat.re : ℂ) + Complex.I * (pHat.im : ℂ))) / (c₀ : ℂ) ^ 2 := by
            field_simp [hc₀C]; ring
    _ = ρHat + (gAc * pHat - pHat) / (c₀ : ℂ) ^ 2 := by rw [hre, hgre, hpre]
    _ = gAc * ρHat := by rw [hp]; field_simp [hc₀C]; ring

/-- Clean scalar acoustic pressure error
$E_{p,\mathrm{ac}}^{E_v, s} = |g_{p,\mathrm{ac}}^{E_v, s} - \exp(-i s \nu \sqrt{\xi^2 + \eta^2})|$
(`main.tex` `\label{eq:scalar-acoustic-pressure-error}`, L1937–1940). -/
def scalarAcousticPressureError (s kxHat kyHat ξ η ν : ℝ) : ℝ :=
  ‖scalarAcousticPressureGain s kxHat kyHat ξ η ν -
    Complex.exp (-Complex.I * (s * ν * Real.sqrt (ξ ^ 2 + η ^ 2)))‖

/-- Definitional equation for `scalarAcousticPressureError`. -/
theorem scalarAcousticPressureError_def (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureError s kxHat kyHat ξ η ν =
      ‖scalarAcousticPressureGain s kxHat kyHat ξ η ν -
        Complex.exp (-Complex.I * (s * ν * Real.sqrt (ξ ^ 2 + η ^ 2)))‖ := by rfl

/-- Nonnegativity of `scalarAcousticPressureError`. -/
theorem scalarAcousticPressureError_nonneg (s kxHat kyHat ξ η ν : ℝ) :
    0 ≤ scalarAcousticPressureError s kxHat kyHat ξ η ν := norm_nonneg _

/-- Zero pressure-gain error at $(\xi, \eta) = (0, 0)$. -/
@[simp] theorem scalarAcousticPressureError_zero_zero (s kxHat kyHat ν : ℝ) :
    scalarAcousticPressureError s kxHat kyHat 0 0 ν = 0 := by
  simp [scalarAcousticPressureError_def]

/-- Zero pressure-gain error at zero CFL number $\nu = 0$. -/
@[simp] theorem scalarAcousticPressureError_nu_zero (s kxHat kyHat ξ η : ℝ) :
    scalarAcousticPressureError s kxHat kyHat ξ η 0 = 0 := by
  simp [scalarAcousticPressureError_def]

/-- Acoustic branch-reversal invariance of `scalarAcousticPressureError`. -/
theorem scalarAcousticPressureError_neg_branch (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureError (-s) kxHat kyHat ξ η ν =
      scalarAcousticPressureError s kxHat kyHat ξ η ν := by
  rw [scalarAcousticPressureError_def, scalarAcousticPressureError_def,
    scalarAcousticPressureGain_neg_branch]
  have hexp : Complex.exp (-Complex.I * ((-s : ℝ) * ν * Real.sqrt (ξ ^ 2 + η ^ 2))) =
      starRingEnd ℂ (Complex.exp (-Complex.I * (s * ν * Real.sqrt (ξ ^ 2 + η ^ 2)))) := by
    rw [← Complex.exp_conj]
    simp only [Complex.ofReal_neg, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    congr 1; ring
  rw [hexp, ← map_sub, Complex.norm_conj]

/-- Reflection invariance across $x = 0$ for `scalarAcousticPressureError`. -/
theorem scalarAcousticPressureError_reflect_x (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureError s (-kxHat) kyHat (-ξ) η ν =
      scalarAcousticPressureError s kxHat kyHat ξ η ν := by
  rw [scalarAcousticPressureError_def, scalarAcousticPressureError_def,
    scalarAcousticPressureGain_reflect_x, neg_sq]

/-- Reflection invariance across $y = 0$ for `scalarAcousticPressureError`. -/
theorem scalarAcousticPressureError_reflect_y (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureError s kxHat (-kyHat) ξ (-η) ν =
      scalarAcousticPressureError s kxHat kyHat ξ η ν := by
  rw [scalarAcousticPressureError_def, scalarAcousticPressureError_def,
    scalarAcousticPressureGain_reflect_y, neg_sq]

/-- Simultaneous inversion invariance for `scalarAcousticPressureError`. -/
theorem scalarAcousticPressureError_neg_all (s kxHat kyHat ξ η ν : ℝ) :
    scalarAcousticPressureError s (-kxHat) (-kyHat) (-ξ) (-η) ν =
      scalarAcousticPressureError s kxHat kyHat ξ η ν := by
  rw [scalarAcousticPressureError_reflect_x, scalarAcousticPressureError_reflect_y]

/-! ### 3. Full Euler Convected Branch Gains: Additive RB vs. Transported RB-TAI -/

/-- Additive Roe–Barsukow (RB) full convected pressure gain
$g_{p,\mathrm{full}}^{\mathrm{RB}} = A_{\mathrm{adv}} + g_{\mathrm{ac}} - 1$
(`main.tex` L1959–1963). -/
def fullRbPressureGain (Aadv gAc : ℂ) : ℂ := Aadv + gAc - 1

/-- Definitional equation for `fullRbPressureGain`. -/
theorem fullRbPressureGain_def (Aadv gAc : ℂ) :
    fullRbPressureGain Aadv gAc = Aadv + gAc - 1 := by rfl

/-- Transported Acoustic Increment (RB-TAI) full convected pressure gain
$g_{p,\mathrm{full}}^{\mathrm{RB\text{-}TAI}} = A_{\mathrm{adv}} g_{\mathrm{ac}}$
(`main.tex` L1953–1966, L2018–2025). -/
def fullRbtaiPressureGain (Aadv gAc : ℂ) : ℂ := Aadv * gAc

/-- Definitional equation for `fullRbtaiPressureGain`. -/
theorem fullRbtaiPressureGain_def (Aadv gAc : ℂ) :
    fullRbtaiPressureGain Aadv gAc = Aadv * gAc := by rfl

/-- Exact full convected Euler acoustic phase
$g_{p,\mathrm{ex}}^s = \exp\bigl(-i[(u_0 k_x + v_0 k_y) +
s c_0 \sqrt{k_x^2 + k_y^2}]\,\Delta t\bigr)$ (`main.tex` L1964–1965, L2019–2023). -/
def exactConvectedPhase (u₀ v₀ c₀ s kx ky dt : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((u₀ * kx + v₀ * ky + s * c₀ * Real.sqrt (kx ^ 2 + ky ^ 2)) * dt))

/-- Definitional equation for `exactConvectedPhase`. -/
theorem exactConvectedPhase_def (u₀ v₀ c₀ s kx ky dt : ℝ) :
    exactConvectedPhase u₀ v₀ c₀ s kx ky dt =
      Complex.exp
        (-Complex.I * ((u₀ * kx + v₀ * ky + s * c₀ * Real.sqrt (kx ^ 2 + ky ^ 2)) * dt)) := by rfl

/-- Exact factorization of `exactConvectedPhase` into advective and acoustic phase factors. -/
theorem exactConvectedPhase_eq_mul (u₀ v₀ c₀ s kx ky dt : ℝ) :
    exactConvectedPhase u₀ v₀ c₀ s kx ky dt =
      Complex.exp (-Complex.I * ((u₀ * kx + v₀ * ky) * dt)) *
        Complex.exp (-Complex.I * (s * c₀ * Real.sqrt (kx ^ 2 + ky ^ 2) * dt)) := by
  rw [exactConvectedPhase_def, ← Complex.exp_add]; congr 1; ring

/-- Bridge to `OperatorSplitting.exactFourierFactor`. -/
theorem exactConvectedPhase_eq_exactFourierFactor (u₀ v₀ c₀ s kx ky dt : ℝ) :
    exactConvectedPhase u₀ v₀ c₀ s kx ky dt =
      exactFourierFactor ((u₀ * kx + v₀ * ky) * dt)
        (s * c₀ * Real.sqrt (kx ^ 2 + ky ^ 2) * dt) := by
  rw [exactConvectedPhase_def, exactFourierFactor_def]; congr 1; push_cast; ring

/-- Unitarity of `exactConvectedPhase` for all parameters. -/
theorem norm_exactConvectedPhase (u₀ v₀ c₀ s kx ky dt : ℝ) :
    ‖exactConvectedPhase u₀ v₀ c₀ s kx ky dt‖ = 1 := by
  rw [exactConvectedPhase_eq_exactFourierFactor, norm_exactFourierFactor]

/-- Bridge from `fullRbPressureGain` with exact advection and exact acoustics to
`OperatorSplitting.additiveFourierFactor`. -/
theorem fullRbPressureGain_exact_eq_additiveFourierFactor (u₀ v₀ c₀ s kx ky dt : ℝ) :
    fullRbPressureGain
        (Complex.exp (-Complex.I * ((u₀ * kx + v₀ * ky) * dt)))
        (Complex.exp (-Complex.I * (s * c₀ * Real.sqrt (kx ^ 2 + ky ^ 2) * dt))) =
      additiveFourierFactor ((u₀ * kx + v₀ * ky) * dt)
        (s * c₀ * Real.sqrt (kx ^ 2 + ky ^ 2) * dt) := by
  rw [fullRbPressureGain_def, additiveFourierFactor_def]; push_cast; rfl

/-- Bridge from `fullRbtaiPressureGain` with exact advection and exact acoustics to
`OperatorSplitting.transportedFourierFactor`. -/
theorem fullRbtaiPressureGain_exact_eq_transportedFourierFactor (u₀ v₀ c₀ s kx ky dt : ℝ) :
    fullRbtaiPressureGain
        (Complex.exp (-Complex.I * ((u₀ * kx + v₀ * ky) * dt)))
        (Complex.exp (-Complex.I * (s * c₀ * Real.sqrt (kx ^ 2 + ky ^ 2) * dt))) =
      transportedFourierFactor ((u₀ * kx + v₀ * ky) * dt)
        (s * c₀ * Real.sqrt (kx ^ 2 + ky ^ 2) * dt) := by
  rw [fullRbtaiPressureGain_def, transportedFourierFactor_eq_mul]; push_cast; rfl

/-- **Zero Convective-Acoustic Cross-Defect for RB-TAI**: when advection is exact
($A_{\mathrm{adv}} = e^{-i(u_0 k_x + v_0 k_y)\Delta t}$), the full convected RB-TAI pressure error
equals the pure acoustic pressure error $|g_{\mathrm{ac}} - e^{-i s c_0 K \Delta t}|$ identically,
independent of background advection $(u_0, v_0)$. -/
theorem norm_fullRbtaiPressureGain_sub_exactConvectedPhase (u₀ v₀ c₀ s kx ky dt : ℝ) (gAc : ℂ) :
    let Aadv : ℂ := Complex.exp (-Complex.I * ((u₀ * kx + v₀ * ky) * dt))
    ‖fullRbtaiPressureGain Aadv gAc - exactConvectedPhase u₀ v₀ c₀ s kx ky dt‖ =
      ‖gAc - Complex.exp (-Complex.I * (s * c₀ * Real.sqrt (kx ^ 2 + ky ^ 2) * dt))‖ := by
  intro Aadv
  rw [fullRbtaiPressureGain_def, exactConvectedPhase_eq_mul, ← mul_sub, norm_mul]
  have hA : ‖Aadv‖ = 1 := by
    dsimp only [Aadv]
    rw [show -Complex.I * ((↑u₀ * ↑kx + ↑v₀ * ↑ky) * ↑dt) =
        ((-((u₀ * kx + v₀ * ky) * dt) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hA, one_mul]

/-- Exact link between RB-TAI convected pressure error and `scalarAcousticPressureError` under
acoustic CFL scaling $\Delta t = \nu h / c_0$ ($c_0 > 0$, $h \ge 0$). -/
theorem norm_fullRbtaiPressureGain_eq_scalarAcousticPressureError {c₀ h : ℝ} (hc₀ : 0 < c₀)
    (hh : 0 ≤ h) (u₀ v₀ s kxHat kyHat kx ky ν : ℝ) :
    let dt : ℝ := ν * h / c₀
    let Aadv : ℂ := Complex.exp (-Complex.I * ((u₀ * kx + v₀ * ky) * dt))
    let gAc : ℂ := scalarAcousticPressureGain s kxHat kyHat (kx * h) (ky * h) ν
    ‖fullRbtaiPressureGain Aadv gAc - exactConvectedPhase u₀ v₀ c₀ s kx ky dt‖ =
      scalarAcousticPressureError s kxHat kyHat (kx * h) (ky * h) ν := by
  intro dt Aadv gAc
  rw [norm_fullRbtaiPressureGain_sub_exactConvectedPhase, scalarAcousticPressureError_def]
  congr 2; congr 1
  have hsqrt : Real.sqrt ((kx * h) ^ 2 + (ky * h) ^ 2) = Real.sqrt (kx ^ 2 + ky ^ 2) * h := by
    rw [show (kx * h) ^ 2 + (ky * h) ^ 2 = (kx ^ 2 + ky ^ 2) * h ^ 2 by ring,
      Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _)), Real.sqrt_sq hh]
  rw [hsqrt]
  dsimp only [dt]
  have hc₀C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀.ne'
  push_cast
  field_simp [hc₀C]

/-- **Exact Additive RB Cross-Term Defect Identity**: when advection is exact
($A_{\mathrm{adv}} = e^{-i(u_0 k_x + v_0 k_y)\Delta t}$), the full additive RB pressure error
splits into the pure acoustic error plus the $O(\Delta t^2)$ convective-acoustic cross-defect
$(A_{\mathrm{adv}} - 1)(1 - e^{-i s c_0 K \Delta t})$. -/
theorem fullRbPressureGain_sub_exactConvectedPhase (u₀ v₀ c₀ s kx ky dt : ℝ) (gAc : ℂ) :
    let Aadv : ℂ := Complex.exp (-Complex.I * ((u₀ * kx + v₀ * ky) * dt))
    fullRbPressureGain Aadv gAc - exactConvectedPhase u₀ v₀ c₀ s kx ky dt =
      (Aadv - 1) * (1 - Complex.exp (-Complex.I * (s * c₀ * Real.sqrt (kx ^ 2 + ky ^ 2) * dt))) +
        (gAc - Complex.exp (-Complex.I * (s * c₀ * Real.sqrt (kx ^ 2 + ky ^ 2) * dt))) := by
  intro Aadv
  rw [fullRbPressureGain_def, exactConvectedPhase_eq_mul]
  dsimp only [Aadv]
  ring

end Papers.arxiv_2605_12915

end
