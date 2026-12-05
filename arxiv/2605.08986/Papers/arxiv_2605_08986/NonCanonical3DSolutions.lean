module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. I. Jafarov, S. M. Nagiyev, J. Van der
   Jeugt, "Impact of the non-canonical approach to the exact solution of the ideal
   one-dimensional electron gas confined with an anisotropic quantum wire of oscillator-shaped
   profile", arXiv:2605.08986 (v1), https://arxiv.org/abs/2605.08986v1, DOI:
   https://doi.org/10.1140/epjp/s13360-026-07764-9. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08986.NonCanonicalRadial

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Global Cartesian Extensions and 3D Non-Canonical Schrödinger Eigenstates

Formalization of the Section 4 global Cartesian extensions `\Psi_{nm}^{(e)}, \Psi_{nm}^{(o)}`,
polar agreements, `\hat{R}`-reflection symmetries, and exact 3D non-canonical Schrödinger
eigenvalue equations of `arXiv:2605.08986v1`, under standard Lean axioms.

## Source correspondence

* `eij-smn-jvdj-qw-pdm-epjp-final.tex` (`arXiv:2605.08986v1`),
  Section 4 (lines 590–615): `\label{psit-even-01}`, `\label{e-odd}`.
-/

public section

namespace Papers.arxiv_2605_08986

open Real Complex Set Filter
open scoped Nat Topology

section NonCanonicalFull3DSolutions

private noncomputable def etaCart (q : ℝ × ℝ) : ℝ :=
  (q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2)

private noncomputable def paperPhaseSignCart (m : ℕ) (q : ℝ × ℝ) : ℝ :=
  if 0 ≤ q.1 * q.2 then 1 else (-1 : ℝ) ^ m

private noncomputable def oddParityPhaseSignCart (m : ℕ) (q : ℝ × ℝ) : ℝ :=
  (if 0 ≤ q.2 then 1 else -1) * paperPhaseSignCart m q

private lemma etaCart_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    etaCart (r * Real.cos θ, r * Real.sin θ) = Real.cos (2 * θ) := by
  dsimp [etaCart]
  have hden : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  have hnum : (r * Real.cos θ) ^ 2 - (r * Real.sin θ) ^ 2 = r ^ 2 * Real.cos (2 * θ) := by
    rw [Real.cos_two_mul']; ring
  rw [hnum, hden, mul_div_cancel_left₀ _ (sq_pos_of_pos hr).ne']

private lemma paperPhaseSignCart_polar (m : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    paperPhaseSignCart m (r * Real.cos θ, r * Real.sin θ) = paperPhaseSign m θ := by
  have hmul : (r * Real.cos θ) * (r * Real.sin θ) = r ^ 2 * (Real.cos θ * Real.sin θ) := by ring
  simp only [paperPhaseSignCart, paperPhaseSign_def, hmul,
    mul_nonneg_iff_of_pos_left (sq_pos_of_pos hr)]

private lemma oddParityPhaseSignCart_polar (m : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    oddParityPhaseSignCart m (r * Real.cos θ, r * Real.sin θ) = oddParityPhaseSign m θ := by
  simp only [oddParityPhaseSignCart, oddParityPhaseSign_def, paperPhaseSignCart_polar m hr θ,
    mul_nonneg_iff_of_pos_left hr]

private lemma one_sub_etaCart_sq {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    1 - etaCart (x, y) ^ 2 = 4 * x ^ 2 * y ^ 2 / (x ^ 2 + y ^ 2) ^ 2 ∧
      0 < 1 - etaCart (x, y) ^ 2 := by
  have hden : x ^ 2 + y ^ 2 ≠ 0 := (add_pos (sq_pos_of_ne_zero hx) (sq_pos_of_ne_zero hy)).ne'
  have heq : 1 - etaCart (x, y) ^ 2 = 4 * x ^ 2 * y ^ 2 / (x ^ 2 + y ^ 2) ^ 2 := by
    dsimp [etaCart]; field_simp [hden]; ring
  refine ⟨heq, ?_⟩; rw [heq]; positivity

private lemma contDiffAt_etaCart {x y : ℝ} (hp : (x, y) ≠ (0, 0)) :
    ContDiffAt ℝ 2 etaCart (x, y) := by
  have hden : x ^ 2 + y ^ 2 ≠ 0 := by
    intro h; apply hp
    have hx : x ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
    exact Prod.ext (sq_eq_zero_iff.mp hx) (sq_eq_zero_iff.mp hy)
  exact ((contDiffAt_fst.pow 2).sub (contDiffAt_snd.pow 2)).div
    ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)) hden

private lemma paperPhaseSignCart_eventuallyEq (m : ℕ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    paperPhaseSignCart m =ᶠ[𝓝 (x, y)] fun _ ↦ paperPhaseSignCart m (x, y) := by
  have hc : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 * q.2) (x, y) :=
    continuousAt_fst.mul continuousAt_snd
  rcases (mul_ne_zero hx hy).lt_or_gt with h | h
  · filter_upwards [hc.eventually (Iio_mem_nhds h)] with q hq
    simp [paperPhaseSignCart, not_le.mpr hq, not_le.mpr h]
  · filter_upwards [hc.eventually (Ioi_mem_nhds h)] with q hq
    simp [paperPhaseSignCart, hq.le, h.le]

private lemma oddParityPhaseSignCart_eventuallyEq (m : ℕ) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    oddParityPhaseSignCart m =ᶠ[𝓝 (x, y)] fun _ ↦ oddParityPhaseSignCart m (x, y) := by
  rcases hy.lt_or_gt with h | h
  · filter_upwards [continuousAt_snd.eventually (Iio_mem_nhds h),
      paperPhaseSignCart_eventuallyEq m hx hy] with q hqy hqp
    simp [oddParityPhaseSignCart, not_le.mpr hqy, not_le.mpr h, hqp]
  · filter_upwards [continuousAt_snd.eventually (Ioi_mem_nhds h),
      paperPhaseSignCart_eventuallyEq m hx hy] with q hqy hqp
    simp [oddParityPhaseSignCart, hqy.le, h.le, hqp]

/-- Global Cartesian extension `\Psi_{nm}^{(e)}(x, y)` of the 2D non-canonical even stationary
wavefunction (`\ref{psit-even-01}`, avoiding `Complex.arg`). -/
noncomputable def nonCanonicalEvenWavefn2DCart (m₀ ω ℏ a γ : ℝ) (n m : ℕ)
    (q : ℝ × ℝ) : ℂ :=
  ((nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) *
    (2 ^ (γ - 3 / 2) * (if 0 ≤ q.1 * q.2 then 1 else (-1 : ℝ) ^ m) * Real.Gamma (γ - 1 / 2) *
      Real.sqrt (((m : ℝ) + γ - 1 / 2) * (m ! : ℝ) /
        (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ - 1))) *
      (1 - ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2)) ^ 2) ^ ((γ - 1 / 2) / 2) *
      (Polynomial.gegenbauerPoly ℝ (γ - 1 / 2) m).eval
        ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2))) : ℝ) : ℂ)

/-- Global Cartesian extension `\Psi_{nm}^{(o)}(x, y)` of the 2D non-canonical odd stationary
wavefunction (`\ref{psit-odd-01}`, avoiding `Complex.arg`). -/
noncomputable def nonCanonicalOddWavefn2DCart (m₀ ω ℏ a γ : ℝ) (n m : ℕ)
    (q : ℝ × ℝ) : ℂ :=
  ((nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) *
    (2 ^ (γ - 1 / 2) * ((if 0 ≤ q.2 then 1 else -1) *
        (if 0 ≤ q.1 * q.2 then 1 else (-1 : ℝ) ^ m)) * Real.Gamma (γ + 1 / 2) *
      Real.sqrt (((m : ℝ) + γ + 1 / 2) * (m ! : ℝ) /
        (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ + 1))) *
      (1 - ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2)) ^ 2) ^ ((γ + 1 / 2) / 2) *
      (Polynomial.gegenbauerPoly ℝ (γ + 1 / 2) m).eval
        ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2))) : ℝ) : ℂ)

/-- Global Cartesian 3D non-canonical even wavefunction `\Psi_{n,m,\kappa_z}^{(e)}(x, y, z)`. -/
noncomputable def nonCanonicalEvenWavefn3DCart (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z : ℝ)
    (p : ℝ × ℝ × ℝ) : ℂ :=
  nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m (p.1, p.2.1) * axialWavefn κ_z p.2.2

/-- Global Cartesian 3D non-canonical odd wavefunction `\Psi_{n,m,\kappa_z}^{(o)}(x, y, z)`. -/
noncomputable def nonCanonicalOddWavefn3DCart (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z : ℝ)
    (p : ℝ × ℝ × ℝ) : ℂ :=
  nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m (p.1, p.2.1) * axialWavefn κ_z p.2.2

/-- Definitional expansion of `nonCanonicalEvenWavefn2DCart`. -/
theorem nonCanonicalEvenWavefn2DCart_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (q : ℝ × ℝ) :
    nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m q =
      ((nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) *
        (2 ^ (γ - 3 / 2) * (if 0 ≤ q.1 * q.2 then 1 else (-1 : ℝ) ^ m) * Real.Gamma (γ - 1 / 2) *
          Real.sqrt (((m : ℝ) + γ - 1 / 2) * (m ! : ℝ) /
            (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ - 1))) *
          (1 - ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2)) ^ 2) ^ ((γ - 1 / 2) / 2) *
          (Polynomial.gegenbauerPoly ℝ (γ - 1 / 2) m).eval
            ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2))) : ℝ) : ℂ) := by rfl

/-- Definitional expansion of `nonCanonicalOddWavefn2DCart`. -/
theorem nonCanonicalOddWavefn2DCart_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (q : ℝ × ℝ) :
    nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m q =
      ((nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) *
        (2 ^ (γ - 1 / 2) * ((if 0 ≤ q.2 then 1 else -1) *
            (if 0 ≤ q.1 * q.2 then 1 else (-1 : ℝ) ^ m)) * Real.Gamma (γ + 1 / 2) *
          Real.sqrt (((m : ℝ) + γ + 1 / 2) * (m ! : ℝ) /
            (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ + 1))) *
          (1 - ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2)) ^ 2) ^ ((γ + 1 / 2) / 2) *
          (Polynomial.gegenbauerPoly ℝ (γ + 1 / 2) m).eval
            ((q.1 ^ 2 - q.2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2))) : ℝ) : ℂ) := by rfl

/-- Definitional expansion of `nonCanonicalEvenWavefn3DCart`. -/
theorem nonCanonicalEvenWavefn3DCart_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z : ℝ)
    (p : ℝ × ℝ × ℝ) :
    nonCanonicalEvenWavefn3DCart m₀ ω ℏ a γ n m κ_z p =
      nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m (p.1, p.2.1) * axialWavefn κ_z p.2.2 := by rfl

/-- Definitional expansion of `nonCanonicalOddWavefn3DCart`. -/
theorem nonCanonicalOddWavefn3DCart_def (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z : ℝ)
    (p : ℝ × ℝ × ℝ) :
    nonCanonicalOddWavefn3DCart m₀ ω ℏ a γ n m κ_z p =
      nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m (p.1, p.2.1) * axialWavefn κ_z p.2.2 := by rfl

private lemma nonCanonicalEvenWavefn2DCart_eq_helpers (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (q : ℝ × ℝ) :
    nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m q =
      ((nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) *
        (2 ^ (γ - 3 / 2) * paperPhaseSignCart m q * Real.Gamma (γ - 1 / 2) *
          Real.sqrt (((m : ℝ) + γ - 1 / 2) * (m ! : ℝ) /
            (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ - 1))) *
          (1 - etaCart q ^ 2) ^ ((γ - 1 / 2) / 2) *
          (Polynomial.gegenbauerPoly ℝ (γ - 1 / 2) m).eval (etaCart q)) : ℝ) : ℂ) := rfl

private lemma nonCanonicalOddWavefn2DCart_eq_helpers (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (q : ℝ × ℝ) :
    nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m q =
      ((nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) *
        (2 ^ (γ - 1 / 2) * oddParityPhaseSignCart m q * Real.Gamma (γ + 1 / 2) *
          Real.sqrt (((m : ℝ) + γ + 1 / 2) * (m ! : ℝ) /
            (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ + 1))) *
          (1 - etaCart q ^ 2) ^ ((γ + 1 / 2) / 2) *
          (Polynomial.gegenbauerPoly ℝ (γ + 1 / 2) m).eval (etaCart q)) : ℝ) : ℂ) := rfl

/-- Polar agreement `nonCanonicalEvenWavefn2DCart ... (r cos θ, r sin θ) =
nonCanonicalEvenWavefn2D ... r θ` for all `r > 0` and `θ : ℝ`. -/
@[simp]
theorem nonCanonicalEvenWavefn2DCart_polar (m₀ ω ℏ a γ : ℝ) (n m : ℕ) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) :
    nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m (r * Real.cos θ, r * Real.sin θ) =
      nonCanonicalEvenWavefn2D m₀ ω ℏ a γ n m r θ := by
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [nonCanonicalEvenWavefn2DCart_eq_helpers, nonCanonicalEvenWavefn2D_def,
    nonCanonicalEvenAngularWavefn_def, nonCanonicalEvenAngNorm_def, hsq, Real.sqrt_sq hr.le,
    etaCart_polar hr θ, paperPhaseSignCart_polar m hr θ]

/-- Polar agreement `nonCanonicalOddWavefn2DCart ... (r cos θ, r sin θ) =
nonCanonicalOddWavefn2D ... r θ` for all `r > 0` and `θ : ℝ`. -/
@[simp]
theorem nonCanonicalOddWavefn2DCart_polar (m₀ ω ℏ a γ : ℝ) (n m : ℕ) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) :
    nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m (r * Real.cos θ, r * Real.sin θ) =
      nonCanonicalOddWavefn2D m₀ ω ℏ a γ n m r θ := by
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [nonCanonicalOddWavefn2DCart_eq_helpers, nonCanonicalOddWavefn2D_def,
    nonCanonicalOddAngularWavefn_def, nonCanonicalOddAngNorm_def, hsq, Real.sqrt_sq hr.le,
    etaCart_polar hr θ, oddParityPhaseSignCart_polar m hr θ]

/-- Polar agreement for the full 3D non-canonical even wavefunction (`r > 0`). -/
@[simp]
theorem nonCanonicalEvenWavefn3DCart_polar (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z : ℝ)
    {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    nonCanonicalEvenWavefn3DCart m₀ ω ℏ a γ n m κ_z (r * Real.cos θ, r * Real.sin θ, z) =
      nonCanonicalEvenWavefn3D m₀ ω ℏ a γ n m κ_z r θ z := by
  rw [nonCanonicalEvenWavefn3DCart_def, nonCanonicalEvenWavefn3D_def,
    nonCanonicalEvenWavefn2DCart_polar m₀ ω ℏ a γ n m hr θ]

/-- Polar agreement for the full 3D non-canonical odd wavefunction (`r > 0`). -/
@[simp]
theorem nonCanonicalOddWavefn3DCart_polar (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (κ_z : ℝ)
    {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    nonCanonicalOddWavefn3DCart m₀ ω ℏ a γ n m κ_z (r * Real.cos θ, r * Real.sin θ, z) =
      nonCanonicalOddWavefn3D m₀ ω ℏ a γ n m κ_z r θ z := by
  rw [nonCanonicalOddWavefn3DCart_def, nonCanonicalOddWavefn3D_def,
    nonCanonicalOddWavefn2DCart_polar m₀ ω ℏ a γ n m hr θ]

/-- `\hat{R}`-even parity `\Psi_{nm}^{(e)}(-x, -y) = +\Psi_{nm}^{(e)}(x, y)`. -/
theorem reflectionXY_nonCanonicalEvenWavefn2DCart (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (x y : ℝ) :
    reflectionXY (nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m) x y =
      nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m (x, y) := by
  have h1 : (-x) ^ 2 + (-y) ^ 2 = x ^ 2 + y ^ 2 := by ring
  have h2 : etaCart (-x, -y) = etaCart (x, y) := by dsimp [etaCart]; ring
  have h3 : paperPhaseSignCart m (-x, -y) = paperPhaseSignCart m (x, y) := by
    simp [paperPhaseSignCart]
  rw [reflectionXY_apply, nonCanonicalEvenWavefn2DCart_eq_helpers,
    nonCanonicalEvenWavefn2DCart_eq_helpers, h1, h2, h3]

/-- `\hat{R}`-odd parity `\Psi_{nm}^{(o)}(-x, -y) = -\Psi_{nm}^{(o)}(x, y)` for `y \ne 0`. -/
theorem reflectionXY_nonCanonicalOddWavefn2DCart (m₀ ω ℏ a γ : ℝ) (n m : ℕ) (x : ℝ)
    {y : ℝ} (hy : y ≠ 0) :
    reflectionXY (nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m) x y =
      -nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m (x, y) := by
  rw [reflectionXY_apply, nonCanonicalOddWavefn2DCart_eq_helpers,
    nonCanonicalOddWavefn2DCart_eq_helpers]
  have h3 : oddParityPhaseSignCart m (-x, -y) = -oddParityPhaseSignCart m (x, y) := by
    simp only [oddParityPhaseSignCart, paperPhaseSignCart, neg_mul_neg]
    rcases hy.lt_or_gt with h | h
    · simp only [not_le.mpr h, (neg_pos.mpr h).le, ↓reduceIte]; split_ifs <;> ring
    · simp only [h.le, not_le.mpr (neg_lt_zero.mpr h), ↓reduceIte]; split_ifs <;> ring
  rw [show (-x) ^ 2 + (-y) ^ 2 = x ^ 2 + y ^ 2 by ring,
    show etaCart (-x, -y) = etaCart (x, y) by dsimp [etaCart]; ring, h3]
  norm_cast; ring

private lemma contDiffAt_quadrant_cart_helper (m₀ ω ℏ a C s lam c_norm : ℝ) (n m : ℕ)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦
      radialLaguerreFn m₀ ω ℏ a C s n (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) *
        (c_norm * (1 - etaCart q ^ 2) ^ (lam / 2) *
          (Polynomial.gegenbauerPoly ℝ lam m).eval (etaCart q))) (x, y) := by
  have hp : (x, y) ≠ (0, 0) := fun h ↦ hx (congrArg Prod.fst h)
  have hr_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) :=
    Real.sqrt_pos.mpr (add_pos (sq_pos_of_ne_zero hx) (sq_pos_of_ne_zero hy))
  obtain ⟨_, h_eta_pos⟩ := one_sub_etaCart_sq hx hy
  have heta := contDiffAt_etaCart hp
  have hrad : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦
      radialLaguerreFn m₀ ω ℏ a C s n (Real.sqrt (q.1 ^ 2 + q.2 ^ 2))) (x, y) :=
    ContDiffAt.comp (x := (x, y)) (contDiffAt_radialLaguerreFn m₀ ω ℏ a C s n hr_pos)
      (contDiffAt_sqrt_sq_add_sq hp 2)
  have h_pow : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (1 - etaCart q ^ 2) ^ (lam / 2)) (x, y) :=
    (contDiffAt_const.sub (heta.pow 2)).rpow_const_of_ne h_eta_pos.ne'
  have h_poly : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦
      (Polynomial.gegenbauerPoly ℝ lam m).eval (etaCart q)) (x, y) :=
    ContDiffAt.comp (x := (x, y)) (contDiffAt_polynomial_eval _ _) heta
  exact hrad.mul ((contDiffAt_const.mul h_pow).mul h_poly)

private lemma contDiffAt_nonCanonicalEvenWavefn2DCart (m₀ ω ℏ a γ : ℝ) (n m : ℕ)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m) (x, y) := by
  have h_eq : nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m =
      radialLaguerreFn m₀ ω ℏ a (nonCanonicalEvenRadNorm m₀ ω ℏ a γ n m)
        (nonCanonicalEvenRadExponent a γ m) n := by
    ext r; rw [nonCanonicalEvenRadialWavefn_def, radialLaguerreFn_def]
  have hbase := contDiffAt_quadrant_cart_helper m₀ ω ℏ a
    (nonCanonicalEvenRadNorm m₀ ω ℏ a γ n m) (nonCanonicalEvenRadExponent a γ m) (γ - 1 / 2)
    (2 ^ (γ - 3 / 2) * paperPhaseSignCart m (x, y) * Real.Gamma (γ - 1 / 2) *
      Real.sqrt (((m : ℝ) + γ - 1 / 2) * (m ! : ℝ) /
        (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ - 1)))) n m hx hy
  have hev : nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m =ᶠ[𝓝 (x, y)]
      fun q : ℝ × ℝ ↦ ((radialLaguerreFn m₀ ω ℏ a
        (nonCanonicalEvenRadNorm m₀ ω ℏ a γ n m) (nonCanonicalEvenRadExponent a γ m) n
        (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) *
        (2 ^ (γ - 3 / 2) * paperPhaseSignCart m (x, y) * Real.Gamma (γ - 1 / 2) *
          Real.sqrt (((m : ℝ) + γ - 1 / 2) * (m ! : ℝ) /
            (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ - 1))) *
          (1 - etaCart q ^ 2) ^ ((γ - 1 / 2) / 2) *
          (Polynomial.gegenbauerPoly ℝ (γ - 1 / 2) m).eval (etaCart q)) : ℝ) : ℂ) := by
    filter_upwards [paperPhaseSignCart_eventuallyEq m hx hy] with q hq
    rw [nonCanonicalEvenWavefn2DCart_eq_helpers, h_eq, hq]
  exact (hbase.continuousLinearMap_comp Complex.ofRealCLM).congr_of_eventuallyEq hev

private lemma contDiffAt_nonCanonicalOddWavefn2DCart (m₀ ω ℏ a γ : ℝ) (n m : ℕ)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m) (x, y) := by
  have h_eq : nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m =
      radialLaguerreFn m₀ ω ℏ a (nonCanonicalOddRadNorm m₀ ω ℏ a γ n m)
        (nonCanonicalOddRadExponent a γ m) n := by
    ext r; rw [nonCanonicalOddRadialWavefn_def, radialLaguerreFn_def]
  have hbase := contDiffAt_quadrant_cart_helper m₀ ω ℏ a
    (nonCanonicalOddRadNorm m₀ ω ℏ a γ n m) (nonCanonicalOddRadExponent a γ m) (γ + 1 / 2)
    (2 ^ (γ - 1 / 2) * oddParityPhaseSignCart m (x, y) * Real.Gamma (γ + 1 / 2) *
      Real.sqrt (((m : ℝ) + γ + 1 / 2) * (m ! : ℝ) /
        (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ + 1)))) n m hx hy
  have hev : nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m =ᶠ[𝓝 (x, y)]
      fun q : ℝ × ℝ ↦ ((radialLaguerreFn m₀ ω ℏ a
        (nonCanonicalOddRadNorm m₀ ω ℏ a γ n m) (nonCanonicalOddRadExponent a γ m) n
        (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) *
        (2 ^ (γ - 1 / 2) * oddParityPhaseSignCart m (x, y) * Real.Gamma (γ + 1 / 2) *
          Real.sqrt (((m : ℝ) + γ + 1 / 2) * (m ! : ℝ) /
            (Real.pi * Real.Gamma ((m : ℝ) + 2 * γ + 1))) *
          (1 - etaCart q ^ 2) ^ ((γ + 1 / 2) / 2) *
          (Polynomial.gegenbauerPoly ℝ (γ + 1 / 2) m).eval (etaCart q)) : ℝ) : ℂ) := by
    filter_upwards [oddParityPhaseSignCart_eventuallyEq m hx hy] with q hq
    rw [nonCanonicalOddWavefn2DCart_eq_helpers, h_eq, hq]
  exact (hbase.continuousLinearMap_comp Complex.ofRealCLM).congr_of_eventuallyEq hev

private lemma momNonCanX2D_mul_const (ℏ γ : ℝ) (f : ℝ × ℝ → ℂ) (c : ℂ) (x y : ℝ) :
    momNonCanX2D ℏ γ (fun p ↦ f p * c) x y = momNonCanX2D ℏ γ f x y * c := by
  simp only [momNonCanX2D_def, momCanX2D_def, partialX2D_def, reflectionXY_apply]
  rw [deriv_mul_const_field]; ring

private lemma momNonCanY2D_mul_const (ℏ γ : ℝ) (f : ℝ × ℝ → ℂ) (c : ℂ) (x y : ℝ) :
    momNonCanY2D ℏ γ (fun p ↦ f p * c) x y = momNonCanY2D ℏ γ f x y * c := by
  simp only [momNonCanY2D_def, momCanY2D_def, partialY2D_def, reflectionXY_apply]
  rw [deriv_mul_const_field]; ring

private lemma vonRoosNonCanKinetic2D_mul_const (M : ℝ → ℝ) (ℏ γ : ℝ) (u : ℝ × ℝ → ℂ) (c : ℂ)
    (x y : ℝ) :
    vonRoosNonCanKinetic2D M ℏ γ (fun p ↦ u p * c) x y =
      vonRoosNonCanKinetic2D M ℏ γ u x y * c := by
  have hx1 : ∀ a b, momNonCanX2D ℏ γ (fun p ↦
      ((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (u p * c)) a b =
      momNonCanX2D ℏ γ (fun p ↦
        ((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u p) a b * c :=
    fun a b ↦ by
      have hf : (fun p : ℝ × ℝ ↦ ((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          (u p * c)) =
          (fun p ↦ (((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u p) * c) :=
        by ext p; ring
      rw [hf, momNonCanX2D_mul_const]
  have hy1 : ∀ a b, momNonCanY2D ℏ γ (fun p ↦
      ((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (u p * c)) a b =
      momNonCanY2D ℏ γ (fun p ↦
        ((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u p) a b * c :=
    fun a b ↦ by
      have hf : (fun p : ℝ × ℝ ↦ ((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          (u p * c)) =
          (fun p ↦ (((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * u p) * c) :=
        by ext p; ring
      rw [hf, momNonCanY2D_mul_const]
  rw [vonRoosNonCanKinetic2D_def, vonRoosNonCanKinetic2D_def]; dsimp only
  simp_rw [hx1, hy1]
  have hfx : (fun p : ℝ × ℝ ↦ ((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (momNonCanX2D ℏ γ (fun q ↦ ((M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        u q) p.1 p.2 * c)) =
      (fun p ↦ (((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        momNonCanX2D ℏ γ (fun q ↦ ((M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          u q) p.1 p.2) * c) := by ext p; ring
  have hfy : (fun p : ℝ × ℝ ↦ ((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (momNonCanY2D ℏ γ (fun q ↦ ((M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        u q) p.1 p.2 * c)) =
      (fun p ↦ (((M (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        momNonCanY2D ℏ γ (fun q ↦ ((M (Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          u q) p.1 p.2) * c) := by ext p; ring
  rw [hfx, hfy, momNonCanX2D_mul_const, momNonCanY2D_mul_const]; ring

private lemma axial_kinetic_eigen (m₀ ℏ κ_z x y z : ℝ) (u : ℝ × ℝ → ℂ) :
    (1 / (2 * (m₀ : ℂ))) *
        momCanZ ℏ (fun p ↦ momCanZ ℏ (fun q ↦ u (q.1, q.2.1) * axialWavefn κ_z q.2.2)
          p.1 p.2.1 p.2.2) x y z =
      (axialEnergy m₀ ℏ κ_z : ℂ) * (u (x, y) * axialWavefn κ_z z) := by
  have hd : ∀ t : ℝ, HasDerivAt (axialWavefn κ_z)
      (Complex.I * (κ_z : ℂ) * axialWavefn κ_z t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((κ_z * s : ℝ) : ℂ))
        (Complex.I * (κ_z : ℂ)) t :=
      (((hasDerivAt_id' t).const_mul κ_z).congr_deriv (by simp)).ofReal_comp.const_mul Complex.I
    have h2 : (fun s : ℝ ↦ ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((κ_z * s : ℝ) : ℂ))) = axialWavefn κ_z := by
      ext s; rw [axialWavefn_def]
    rw [← h2]
    exact ((Complex.hasDerivAt_exp _).comp t h1 |>.const_mul
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)).congr_deriv (by ring)
  have h1 : ∀ t : ℝ, momCanZ ℏ (fun q ↦ u (q.1, q.2.1) * axialWavefn κ_z q.2.2) x y t =
      (-(Complex.I * (ℏ : ℂ)) * (Complex.I * (κ_z : ℂ))) * (u (x, y) * axialWavefn κ_z t) :=
    fun t ↦ by rw [momCanZ_def, partialZ_def, ((hd t).const_mul (u (x, y))).deriv]; ring
  rw [momCanZ_def, partialZ_def]; simp_rw [h1]
  rw [(((hd z).const_mul (u (x, y))).const_mul _).deriv, axialEnergy_def]
  push_cast
  calc (1 / (2 * (m₀ : ℂ))) *
        (-(Complex.I * (ℏ : ℂ)) *
          (-(Complex.I * (ℏ : ℂ)) * (Complex.I * (κ_z : ℂ)) *
            (u (x, y) * (Complex.I * (κ_z : ℂ) * axialWavefn κ_z z))))
      = (Complex.I ^ 2) ^ 2 * ((ℏ : ℂ) ^ 2 * (κ_z : ℂ) ^ 2 / (2 * (m₀ : ℂ))) *
          (u (x, y) * axialWavefn κ_z z) := by ring
    _ = ((ℏ : ℂ) ^ 2 * (κ_z : ℂ) ^ 2 / (2 * (m₀ : ℂ))) * (u (x, y) * axialWavefn κ_z z) := by
          rw [Complex.I_sq]; ring

private lemma contDiffAt_pdmMass {m₀ ω ℏ a ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ 2 (pdmMass m₀ ω ℏ a) ρ := by
  have hev : pdmMass m₀ ω ℏ a =ᶠ[𝓝 ρ]
      fun t ↦ m₀ * (lambda0 m₀ ω ℏ) ^ (2 * a) * t ^ (2 * a) := by
    filter_upwards [eventually_gt_nhds hρ] with t ht; exact pdmMass_eq_rpow_of_pos a ht
  exact (contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hρ.ne')).congr_of_eventuallyEq hev

private lemma radial_kinetic_potential_eigen {m₀ ω ℏ a E c_r c_ang ρ θ : ℝ} {P Φ : ℝ → ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (hρ : 0 < ρ)
    (hode : deriv (deriv P) ρ +
        (1 / ρ - deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) * deriv P ρ +
        (-(1 / 4) * (deriv (deriv (pdmMass m₀ ω ℏ a)) ρ / pdmMass m₀ ω ℏ a ρ) +
          (7 / 16) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) ^ 2 +
          c_r * (1 / ρ) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) +
          2 * pdmMass m₀ ω ℏ a ρ * E / ℏ ^ 2 - c_ang -
          pdmMass m₀ ω ℏ a ρ ^ 2 * ω ^ 2 / ℏ ^ 2 * ρ ^ 2) * P ρ = 0) :
    -((ℏ : ℂ) ^ 2 / (2 * (pdmMass m₀ ω ℏ a ρ : ℂ))) *
        (((deriv (deriv P) ρ +
          (1 / ρ - deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) * deriv P ρ +
          (-(1 / 4) * (deriv (deriv (pdmMass m₀ ω ℏ a)) ρ / pdmMass m₀ ω ℏ a ρ) +
            (7 / 16) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) ^ 2 +
            c_r * (1 / ρ) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) - c_ang) * P ρ) *
          Φ θ : ℝ) : ℂ) +
      (pdmPotential m₀ ω ℏ a (ρ * Real.cos θ) (ρ * Real.sin θ) : ℂ) *
        ((P ρ * Φ θ : ℝ) : ℂ) =
      (E : ℂ) * ((P ρ * Φ θ : ℝ) : ℂ) := by
  rw [pdmPotential_polar, abs_of_pos hρ, effectiveRadialPotential_def]
  have hM_ne : pdmMass m₀ ω ℏ a ρ ≠ 0 := (pdmMass_pos hm₀ hω hℏ a hρ.ne').ne'
  have hℏ_ne : ℏ ≠ 0 := hℏ.ne'
  have h_real :
      -(ℏ ^ 2 / (2 * pdmMass m₀ ω ℏ a ρ)) *
          ((deriv (deriv P) ρ +
            (1 / ρ - deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) * deriv P ρ +
            (-(1 / 4) * (deriv (deriv (pdmMass m₀ ω ℏ a)) ρ / pdmMass m₀ ω ℏ a ρ) +
              (7 / 16) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) ^ 2 +
              c_r * (1 / ρ) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) - c_ang) * P ρ) *
            Φ θ) +
        (pdmMass m₀ ω ℏ a ρ * ω ^ 2 / 2 * ρ ^ 2) * (P ρ * Φ θ) =
        E * (P ρ * Φ θ) := by
    have h1 := congrArg (fun t ↦ -(ℏ ^ 2 / (2 * pdmMass m₀ ω ℏ a ρ)) * Φ θ * t) hode
    rw [mul_zero] at h1
    have h2 :
        -(ℏ ^ 2 / (2 * pdmMass m₀ ω ℏ a ρ)) *
            ((deriv (deriv P) ρ +
              (1 / ρ - deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) * deriv P ρ +
              (-(1 / 4) * (deriv (deriv (pdmMass m₀ ω ℏ a)) ρ / pdmMass m₀ ω ℏ a ρ) +
                (7 / 16) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) ^ 2 +
                c_r * (1 / ρ) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) - c_ang) *
                P ρ) *
              Φ θ) +
          (pdmMass m₀ ω ℏ a ρ * ω ^ 2 / 2 * ρ ^ 2) * (P ρ * Φ θ) -
          E * (P ρ * Φ θ) = 0 := by
      calc -(ℏ ^ 2 / (2 * pdmMass m₀ ω ℏ a ρ)) *
              ((deriv (deriv P) ρ +
                (1 / ρ - deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) * deriv P ρ +
                (-(1 / 4) * (deriv (deriv (pdmMass m₀ ω ℏ a)) ρ / pdmMass m₀ ω ℏ a ρ) +
                  (7 / 16) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) ^ 2 +
                  c_r * (1 / ρ) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) - c_ang) *
                  P ρ) *
                Φ θ) +
            (pdmMass m₀ ω ℏ a ρ * ω ^ 2 / 2 * ρ ^ 2) * (P ρ * Φ θ) -
            E * (P ρ * Φ θ)
          = -(ℏ ^ 2 / (2 * pdmMass m₀ ω ℏ a ρ)) * Φ θ *
              (deriv (deriv P) ρ +
                (1 / ρ - deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) * deriv P ρ +
                (-(1 / 4) * (deriv (deriv (pdmMass m₀ ω ℏ a)) ρ / pdmMass m₀ ω ℏ a ρ) +
                  (7 / 16) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) ^ 2 +
                  c_r * (1 / ρ) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) +
                  2 * pdmMass m₀ ω ℏ a ρ * E / ℏ ^ 2 - c_ang -
                  pdmMass m₀ ω ℏ a ρ ^ 2 * ω ^ 2 / ℏ ^ 2 * ρ ^ 2) * P ρ) := by
            field_simp [hM_ne, hℏ_ne]; ring
        _ = 0 := h1
    linarith
  exact_mod_cast h_real

/-- Full 3D non-canonical Schrödinger equation (`\ref{scheq-03}` with `\hat{p}^p`) for the
even stationary eigenstates `nonCanonicalEvenWavefn3DCart` (`\ref{psit-even-01}`,
`\ref{e-even}`, lines 597, 606) on open quadrants `x \ne 0, y \ne 0`. -/
theorem nonCanonicalEvenWavefn3DCart_schrodinger {m₀ ω ℏ a γ κ_z x y z : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hγ : 1 / 2 ≤ γ)
    (hx : x ≠ 0) (hy : y ≠ 0) (n m : ℕ) :
    vonRoosNonCanHamiltonian3D m₀ ω ℏ a γ
        (nonCanonicalEvenWavefn3DCart m₀ ω ℏ a γ n m κ_z) x y z =
      (nonCanonicalEvenTotalEnergy m₀ ω ℏ a γ n m κ_z : ℂ) *
        nonCanonicalEvenWavefn3DCart m₀ ω ℏ a γ n m κ_z (x, y, z) := by
  let zc : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hzc : zc ≠ 0 := fun h ↦ hx (by simpa [zc] using congrArg Complex.re h)
  let ρ : ℝ := ‖zc‖; let θ : ℝ := Complex.arg zc
  have hρ : 0 < ρ := norm_pos_iff.mpr hzc
  have hx_pol : ρ * Real.cos θ = x := by dsimp [ρ, θ]; simp [zc]
  have hy_pol : ρ * Real.sin θ = y := by dsimp [ρ, θ]; simp [zc]
  have hcos : Real.cos θ ≠ 0 := fun h ↦ hx (by rw [← hx_pol, h, mul_zero])
  have hsin : Real.sin θ ≠ 0 := fun h ↦ hy (by rw [← hy_pol, h, mul_zero])
  let u := nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m
  let P := nonCanonicalEvenRadialWavefn m₀ ω ℏ a γ n m
  let Φ := nonCanonicalEvenAngularWavefn γ m
  have hu_cd : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ) := by
    rw [hx_pol, hy_pol]; exact contDiffAt_nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m hx hy
  have hu_refl_cd : ContDiffAt ℝ 2 u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)) := by
    rw [hx_pol, hy_pol]
    exact contDiffAt_nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m (neg_ne_zero.mpr hx)
      (neg_ne_zero.mpr hy)
  have hP_cd : ContDiffAt ℝ 2 P ρ := by
    have heq : P = radialLaguerreFn m₀ ω ℏ a (nonCanonicalEvenRadNorm m₀ ω ℏ a γ n m)
        (nonCanonicalEvenRadExponent a γ m) n := by
      ext r; dsimp [P]; rw [nonCanonicalEvenRadialWavefn_def, radialLaguerreFn_def]
    rw [heq]; exact contDiffAt_radialLaguerreFn m₀ ω ℏ a _ _ n hρ
  have hprod : ∀ᶠ q in 𝓝 (ρ, θ), u (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
      (P q.1 : ℂ) * (Φ q.2 : ℂ) := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hρ)] with q hq
    dsimp [u, P, Φ]
    rw [nonCanonicalEvenWavefn2DCart_polar m₀ ω ℏ a γ n m hq q.2,
      nonCanonicalEvenWavefn2D_def]; push_cast; rfl
  have h_even : u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)) = (P ρ : ℂ) * (Φ θ : ℂ) := by
    have hr := reflectionXY_nonCanonicalEvenWavefn2DCart m₀ ω ℏ a γ n m (ρ * Real.cos θ)
      (ρ * Real.sin θ)
    rw [reflectionXY_apply] at hr
    dsimp [u, P, Φ] at hr ⊢
    rw [hr, nonCanonicalEvenWavefn2DCart_polar m₀ ω ℏ a γ n m hρ θ,
      nonCanonicalEvenWavefn2D_def]; push_cast; rfl
  have hu_val : u (ρ * Real.cos θ, ρ * Real.sin θ) = ((P ρ * Φ θ : ℝ) : ℂ) := by
    dsimp [u, P, Φ]
    rw [nonCanonicalEvenWavefn2DCart_polar m₀ ω ℏ a γ n m hρ θ, nonCanonicalEvenWavefn2D_def]
  have hode : deriv (deriv P) ρ +
      (1 / ρ - deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) * deriv P ρ +
      (-(1 / 4) * (deriv (deriv (pdmMass m₀ ω ℏ a)) ρ / pdmMass m₀ ω ℏ a ρ) +
        (7 / 16) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) ^ 2 +
        (γ - 3 / 4) * (1 / ρ) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) +
        2 * pdmMass m₀ ω ℏ a ρ * nonCanonicalEvenEnergy ω ℏ a γ n m / ℏ ^ 2 -
        nonCanonicalEvenQuantumNum γ m ^ 2 / ρ ^ 2 -
        pdmMass m₀ ω ℏ a ρ ^ 2 * ω ^ 2 / ℏ ^ 2 * ρ ^ 2) * P ρ = 0 := by
    rw [nonCanonicalEvenRadialODE_eq hm₀ hω hℏ hρ m P]
    exact nonCanonicalEvenRadialWavefn_ode hm₀ hω hℏ ha hγ hρ n m
  have hkin : vonRoosNonCanKinetic2D (pdmMass m₀ ω ℏ a) ℏ γ u (ρ * Real.cos θ) (ρ * Real.sin θ) +
      (pdmPotential m₀ ω ℏ a (ρ * Real.cos θ) (ρ * Real.sin θ) : ℂ) *
        u (ρ * Real.cos θ, ρ * Real.sin θ) =
      (nonCanonicalEvenEnergy ω ℏ a γ n m : ℂ) * u (ρ * Real.cos θ, ρ * Real.sin θ) := by
    rw [vonRoosNonCanKinetic2D_polar_even_product m hρ hcos hsin (contDiffAt_pdmMass hρ)
      (pdmMass_pos hm₀ hω hℏ a hρ.ne') hP_cd hu_cd hu_refl_cd hprod h_even
      (nonCanonicalEvenAngularWavefn_ode γ m hcos hsin), hu_val]
    exact radial_kinetic_potential_eigen (Φ := Φ) hm₀ hω hℏ hρ hode
  have h_2d_slice :
      vonRoosNonCanKinetic2D (pdmMass m₀ ω ℏ a) ℏ γ
          (fun p ↦ nonCanonicalEvenWavefn3DCart m₀ ω ℏ a γ n m κ_z (p.1, p.2, z)) x y =
        vonRoosNonCanKinetic2D (pdmMass m₀ ω ℏ a) ℏ γ u x y * axialWavefn κ_z z := by
    have hfun : (fun p : ℝ × ℝ ↦
        nonCanonicalEvenWavefn3DCart m₀ ω ℏ a γ n m κ_z (p.1, p.2, z)) =
        (fun p ↦ u p * axialWavefn κ_z z) := by
      ext p; exact nonCanonicalEvenWavefn3DCart_def m₀ ω ℏ a γ n m κ_z (p.1, p.2, z)
    rw [hfun, vonRoosNonCanKinetic2D_mul_const]
  rw [vonRoosNonCanHamiltonian3D_def, vonRoosNonCanKinetic3D_def, h_2d_slice,
    show nonCanonicalEvenWavefn3DCart m₀ ω ℏ a γ n m κ_z =
      fun q ↦ u (q.1, q.2.1) * axialWavefn κ_z q.2.2 from rfl,
    axial_kinetic_eigen m₀ ℏ κ_z x y z u]
  rw [← hx_pol, ← hy_pol, nonCanonicalEvenTotalEnergy_def]
  change _ = ((nonCanonicalEvenEnergy ω ℏ a γ n m + axialEnergy m₀ ℏ κ_z : ℝ) : ℂ) *
    (u (ρ * Real.cos θ, ρ * Real.sin θ) * axialWavefn κ_z z)
  push_cast
  linear_combination hkin * axialWavefn κ_z z

/-- Full 3D non-canonical Schrödinger equation (`\ref{scheq-03}` with `\hat{p}^p`) for the
odd stationary eigenstates `nonCanonicalOddWavefn3DCart` (`\ref{psit-odd-01}`,
`\ref{e-odd}`, lines 599, 608) on open quadrants `x \ne 0, y \ne 0`. -/
theorem nonCanonicalOddWavefn3DCart_schrodinger {m₀ ω ℏ a γ κ_z x y z : ℝ}
    (hm₀ : 0 < m₀) (hω : 0 < ω) (hℏ : 0 < ℏ) (ha : -1 < a) (hγ : 1 / 2 ≤ γ)
    (hx : x ≠ 0) (hy : y ≠ 0) (n m : ℕ) :
    vonRoosNonCanHamiltonian3D m₀ ω ℏ a γ
        (nonCanonicalOddWavefn3DCart m₀ ω ℏ a γ n m κ_z) x y z =
      (nonCanonicalOddTotalEnergy m₀ ω ℏ a γ n m κ_z : ℂ) *
        nonCanonicalOddWavefn3DCart m₀ ω ℏ a γ n m κ_z (x, y, z) := by
  let zc : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hzc : zc ≠ 0 := fun h ↦ hx (by simpa [zc] using congrArg Complex.re h)
  let ρ : ℝ := ‖zc‖; let θ : ℝ := Complex.arg zc
  have hρ : 0 < ρ := norm_pos_iff.mpr hzc
  have hx_pol : ρ * Real.cos θ = x := by dsimp [ρ, θ]; simp [zc]
  have hy_pol : ρ * Real.sin θ = y := by dsimp [ρ, θ]; simp [zc]
  have hcos : Real.cos θ ≠ 0 := fun h ↦ hx (by rw [← hx_pol, h, mul_zero])
  have hsin : Real.sin θ ≠ 0 := fun h ↦ hy (by rw [← hy_pol, h, mul_zero])
  let u := nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m
  let P := nonCanonicalOddRadialWavefn m₀ ω ℏ a γ n m
  let Φ := nonCanonicalOddAngularWavefn γ m
  have hu_cd : ContDiffAt ℝ 2 u (ρ * Real.cos θ, ρ * Real.sin θ) := by
    rw [hx_pol, hy_pol]; exact contDiffAt_nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m hx hy
  have hu_refl_cd : ContDiffAt ℝ 2 u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)) := by
    rw [hx_pol, hy_pol]
    exact contDiffAt_nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m (neg_ne_zero.mpr hx)
      (neg_ne_zero.mpr hy)
  have hP_cd : ContDiffAt ℝ 2 P ρ := by
    have heq : P = radialLaguerreFn m₀ ω ℏ a (nonCanonicalOddRadNorm m₀ ω ℏ a γ n m)
        (nonCanonicalOddRadExponent a γ m) n := by
      ext r; dsimp [P]; rw [nonCanonicalOddRadialWavefn_def, radialLaguerreFn_def]
    rw [heq]; exact contDiffAt_radialLaguerreFn m₀ ω ℏ a _ _ n hρ
  have hprod : ∀ᶠ q in 𝓝 (ρ, θ), u (q.1 * Real.cos q.2, q.1 * Real.sin q.2) =
      (P q.1 : ℂ) * (Φ q.2 : ℂ) := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hρ)] with q hq
    dsimp [u, P, Φ]
    rw [nonCanonicalOddWavefn2DCart_polar m₀ ω ℏ a γ n m hq q.2,
      nonCanonicalOddWavefn2D_def]; push_cast; rfl
  have h_odd : u (-(ρ * Real.cos θ), -(ρ * Real.sin θ)) = -((P ρ : ℂ) * (Φ θ : ℂ)) := by
    have hy_ne : ρ * Real.sin θ ≠ 0 := by rw [hy_pol]; exact hy
    have hr := reflectionXY_nonCanonicalOddWavefn2DCart m₀ ω ℏ a γ n m (ρ * Real.cos θ) hy_ne
    rw [reflectionXY_apply] at hr
    dsimp [u, P, Φ] at hr ⊢
    rw [hr, nonCanonicalOddWavefn2DCart_polar m₀ ω ℏ a γ n m hρ θ,
      nonCanonicalOddWavefn2D_def]; push_cast; ring
  have hu_val : u (ρ * Real.cos θ, ρ * Real.sin θ) = ((P ρ * Φ θ : ℝ) : ℂ) := by
    dsimp [u, P, Φ]
    rw [nonCanonicalOddWavefn2DCart_polar m₀ ω ℏ a γ n m hρ θ, nonCanonicalOddWavefn2D_def]
  have hode : deriv (deriv P) ρ +
      (1 / ρ - deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) * deriv P ρ +
      (-(1 / 4) * (deriv (deriv (pdmMass m₀ ω ℏ a)) ρ / pdmMass m₀ ω ℏ a ρ) +
        (7 / 16) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) ^ 2 +
        (-(γ - 1 / 4)) * (1 / ρ) * (deriv (pdmMass m₀ ω ℏ a) ρ / pdmMass m₀ ω ℏ a ρ) +
        2 * pdmMass m₀ ω ℏ a ρ * nonCanonicalOddEnergy ω ℏ a γ n m / ℏ ^ 2 -
        nonCanonicalOddQuantumNum γ m ^ 2 / ρ ^ 2 -
        pdmMass m₀ ω ℏ a ρ ^ 2 * ω ^ 2 / ℏ ^ 2 * ρ ^ 2) * P ρ = 0 := by
    have h1 := nonCanonicalOddRadialODE_eq (a := a) (γ := γ)
      (E := nonCanonicalOddEnergy ω ℏ a γ n m) hm₀ hω hℏ hρ m P
    have h2 := nonCanonicalOddRadialWavefn_ode hm₀ hω hℏ ha hγ hρ n m
    dsimp [P] at h1 h2 ⊢; linarith
  have hkin : vonRoosNonCanKinetic2D (pdmMass m₀ ω ℏ a) ℏ γ u (ρ * Real.cos θ) (ρ * Real.sin θ) +
      (pdmPotential m₀ ω ℏ a (ρ * Real.cos θ) (ρ * Real.sin θ) : ℂ) *
        u (ρ * Real.cos θ, ρ * Real.sin θ) =
      (nonCanonicalOddEnergy ω ℏ a γ n m : ℂ) * u (ρ * Real.cos θ, ρ * Real.sin θ) := by
    rw [vonRoosNonCanKinetic2D_polar_odd_product m hρ hcos hsin (contDiffAt_pdmMass hρ)
      (pdmMass_pos hm₀ hω hℏ a hρ.ne') hP_cd hu_cd hu_refl_cd hprod h_odd
      (nonCanonicalOddAngularWavefn_ode γ m hcos hsin), hu_val]
    have h_eig := radial_kinetic_potential_eigen (Φ := Φ) (θ := θ) hm₀ hω hℏ hρ hode
    convert h_eig using 4; ring
  have h_2d_slice :
      vonRoosNonCanKinetic2D (pdmMass m₀ ω ℏ a) ℏ γ
          (fun p ↦ nonCanonicalOddWavefn3DCart m₀ ω ℏ a γ n m κ_z (p.1, p.2, z)) x y =
        vonRoosNonCanKinetic2D (pdmMass m₀ ω ℏ a) ℏ γ u x y * axialWavefn κ_z z := by
    have hfun : (fun p : ℝ × ℝ ↦
        nonCanonicalOddWavefn3DCart m₀ ω ℏ a γ n m κ_z (p.1, p.2, z)) =
        (fun p ↦ u p * axialWavefn κ_z z) := by
      ext p; exact nonCanonicalOddWavefn3DCart_def m₀ ω ℏ a γ n m κ_z (p.1, p.2, z)
    rw [hfun, vonRoosNonCanKinetic2D_mul_const]
  rw [vonRoosNonCanHamiltonian3D_def, vonRoosNonCanKinetic3D_def, h_2d_slice,
    show nonCanonicalOddWavefn3DCart m₀ ω ℏ a γ n m κ_z =
      fun q ↦ u (q.1, q.2.1) * axialWavefn κ_z q.2.2 from rfl,
    axial_kinetic_eigen m₀ ℏ κ_z x y z u]
  rw [← hx_pol, ← hy_pol, nonCanonicalOddTotalEnergy_def]
  change _ = ((nonCanonicalOddEnergy ω ℏ a γ n m + axialEnergy m₀ ℏ κ_z : ℝ) : ℂ) *
    (u (ρ * Real.cos θ, ρ * Real.sin θ) * axialWavefn κ_z z)
  push_cast
  linear_combination hkin * axialWavefn κ_z z

end NonCanonicalFull3DSolutions

end Papers.arxiv_2605_08986
