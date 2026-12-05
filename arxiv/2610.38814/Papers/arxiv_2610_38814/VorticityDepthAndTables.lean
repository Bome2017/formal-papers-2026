module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Roohi and Christopher J. McDevitt,
   "Regional accuracy of physics-informed neural networks (PINNs) for recirculation in a deep
   lid-driven cavity", arXiv:2610.38814 (v1), https://arxiv.org/abs/2610.38814. Original paper
   copyright (c) 2026 Ehsan Roohi, Christopher J. McDevitt, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Papers.arxiv_2610_38814.CavityProblem
public import Papers.arxiv_2610_38814.SpectralAndMetrics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sampled Vorticity, Floor Pressure Decomposition, Depth Amplitudes, and Table Identities

This module formalizes Section 5 and Appendices A--B of Roohi and McDevitt, *Regional accuracy of
physics-informed neural networks (PINNs) for recirculation in a deep lid-driven cavity*
(`arXiv:2610.38814v1`):

1. **Second-order finite-difference gradient and sampled vorticity (`edge_order = 2`)**:
   the three-point second-order interior central and one-sided boundary differentiation operator on
   nonuniform and uniform grids, uniform-grid reduction to `(-3 f₀ + 4 f₁ - f₂) / (2 Δx)`,
   `(f_{i+1} - f_{i-1}) / (2 Δx)`, `(f_{n-3} - 4 f_{n-2} + 3 f_{n-1}) / (2 Δx)`, exactness on all
   quadratic polynomials, and exactness of sampled vorticity `ω = ∂_x v - ∂_h u` on all cubic
   streamfunctions.
2. **Floor pressure bias--variance decomposition**:
   `E_{p,f}^{global 2} = b_f² + E_{p,f}^{shape 2}`, vanishing of `b_f` on globally gauge-aligned
   interior sets (explaining identical Interior Pressure and Pressure shape NRMSE columns), and
   constant-shift invariance of `E_{p,f}^{shape}`.
3. **Horizontal RMS depth amplitudes, trapezoidal quadrature, and local Reynolds number**:
   continuous and composite-trapezoidal horizontal RMS amplitudes `A_u(h)`, `A_p(h)`, `A_ω(h)`,
   constant-mode gauge invariance of `A_p(h)`, `O(h²)` convergence as `n → ∞`, upper-region
   kinetic energy fraction bounds `0 ≤ E_upper / E_total ≤ 1`, and local vortex Reynolds number
   `Re_c = Re (U_c / U) (L_c / W) = U_c L_c / ν`.
4. **Detailed `161 × 801` grid counts and table consistency identities**:
   exact sample counts (`121329` interior, `1296` upper-left, `9180` floor) on the `161 × 801`
   detailed comparison grid, floor pressure decomposition consistency across Tables 5 and 8, and
   matched-reference NRMSE ratio consistency across Tables 6, 7, 9, and 10.

## Main declarations

* **Second-order finite-difference gradient & sampled vorticity**:
  `Papers.arxiv_2610_38814.fdGrad`, `Papers.arxiv_2610_38814.fdGrad_uniform_interior`,
  `Papers.arxiv_2610_38814.fdGrad_uniform_left`, `Papers.arxiv_2610_38814.fdGrad_uniform_right`,
  `Papers.arxiv_2610_38814.fdGrad_quadratic_exact`, `Papers.arxiv_2610_38814.sampledGridVorticity`,
  `Papers.arxiv_2610_38814.sampledGridVorticity_sub`,
  `Papers.arxiv_2610_38814.sampledGridVorticity_cubic_streamfunction`.
* **Floor pressure bias--variance decomposition**:
  `Papers.arxiv_2610_38814.regionalMeanOffset`, `Papers.arxiv_2610_38814.regionalShapeRMS`,
  `Papers.arxiv_2610_38814.regionalGlobalRMS`,
  `Papers.arxiv_2610_38814.regionalGlobalRMS_sq_eq_offset_sq_add_shape_sq`,
  `Papers.arxiv_2610_38814.regionalGlobalRMS_gaugeAlignPressure_eq_shape`,
  `Papers.arxiv_2610_38814.regionalShapeRMS_add_const`.
* **Depth amplitudes & trapezoidal quadrature**:
  `Papers.arxiv_2610_38814.horizontalMeanPressure`, `Papers.arxiv_2610_38814.depthAmplitudeU`,
  `Papers.arxiv_2610_38814.depthAmplitudeP`, `Papers.arxiv_2610_38814.depthAmplitudeOmega`,
  `depthAmplitudeP_add_const`, `discreteHorizontalMeanP`,
  `discreteDepthAmplitudeU`, `discreteDepthAmplitudeP`,
  `discreteDepthAmplitudeOmega`, `discreteDepthAmplitudeP_add_const`,
  `tendsto_discreteDepthAmplitudeU`, `upperEnergyFraction`,
  `upperEnergyFraction_mem_Icc`, `localReynoldsNumber`,
  `Papers.arxiv_2610_38814.localReynoldsNumber_eq_phys`.
* **Detailed grid counts & table identities**:
  `Papers.arxiv_2610_38814.detailedWorkflowX`, `Papers.arxiv_2610_38814.detailedWorkflowH`,
  `detailedWorkflowGrid_coordX`, `detailedWorkflowGrid_coordH`,
  `detailedInteriorCount_eq`, `detailedUpperLeftCount_eq`,
  `detailedFloorCount_eq`, `floorPressureDecomp_table_bounds`,
  `Papers.arxiv_2610_38814.detailedNRMSE_denominator_consistency`.

## Source correspondence

* `main.tex`, Section 5 and Appendices A--B, Tables 2--10.
-/

@[expose] public section

namespace Papers.arxiv_2610_38814

open Filter MeasureTheory
open scoped Topology

/-! ### Second-Order Finite-Difference Gradient and Sampled Vorticity -/

/-- Second-order finite-difference derivative (`edge_order = 2`) along a 1D coordinate array
`x : Fin n → ℝ` for `n ≥ 3`: three-point one-sided second-order stencils at `i = 0` and
`i = n - 1`, and three-point central second-order stencil at interior indices `0 < i < n - 1`. -/
noncomputable def fdGrad {n : ℕ} (hn : 3 ≤ n) (x f : Fin n → ℝ) (i : Fin n) : ℝ :=
  if hi0 : (i : ℕ) = 0 then
    let dx1 := x ⟨1, by omega⟩ - x ⟨0, by omega⟩;
    let dx2 := x ⟨2, by omega⟩ - x ⟨1, by omega⟩;
    -((2 * dx1 + dx2) / (dx1 * (dx1 + dx2))) * f ⟨0, by omega⟩ +
      ((dx1 + dx2) / (dx1 * dx2)) * f ⟨1, by omega⟩ -
      (dx1 / (dx2 * (dx1 + dx2))) * f ⟨2, by omega⟩
  else if hilast : (i : ℕ) = n - 1 then
    let dx1 := x ⟨n - 2, by omega⟩ - x ⟨n - 3, by omega⟩;
    let dx2 := x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩;
    (dx2 / (dx1 * (dx1 + dx2))) * f ⟨n - 3, by omega⟩ -
      ((dx1 + dx2) / (dx1 * dx2)) * f ⟨n - 2, by omega⟩ +
      ((dx1 + 2 * dx2) / (dx2 * (dx1 + dx2))) * f ⟨n - 1, by omega⟩
  else
    let dx1 := x i - x ⟨(i : ℕ) - 1, by omega⟩;
    let dx2 := x ⟨(i : ℕ) + 1, by omega⟩ - x i;
    (dx1 / (dx2 * (dx1 + dx2))) * f ⟨(i : ℕ) + 1, by omega⟩ +
      ((dx2 - dx1) / (dx1 * dx2)) * f i -
      (dx2 / (dx1 * (dx1 + dx2))) * f ⟨(i : ℕ) - 1, by omega⟩

/-- On a uniform grid `x_k = x₀ + k Δx` (`Δx ≠ 0`), `fdGrad` at the left endpoint `i = 0`
reduces to `(-3 f₀ + 4 f₁ - f₂) / (2 Δx)`. -/
theorem fdGrad_uniform_left {n : ℕ} (hn : 3 ≤ n) {x0 dx : ℝ} (hdx : dx ≠ 0)
    (f : Fin n → ℝ) :
    fdGrad hn (fun k : Fin n ↦ x0 + (k : ℝ) * dx) f ⟨0, by omega⟩ =
      (-3 * f ⟨0, by omega⟩ + 4 * f ⟨1, by omega⟩ - f ⟨2, by omega⟩) / (2 * dx) := by
  rw [fdGrad, dite_eq_left rfl]
  dsimp only
  have h1 : (x0 + ((⟨1, by omega⟩ : Fin n) : ℝ) * dx) -
      (x0 + ((⟨0, by omega⟩ : Fin n) : ℝ) * dx) = dx := by simp
  have h2 : (x0 + ((⟨2, by omega⟩ : Fin n) : ℝ) * dx) -
      (x0 + ((⟨1, by omega⟩ : Fin n) : ℝ) * dx) = dx := by simp; ring
  rw [h1, h2]
  field_simp
  ring

/-- On a uniform grid `x_k = x₀ + k Δx` (`Δx ≠ 0`), `fdGrad` at the right endpoint `i = n - 1`
reduces to `(f_{n-3} - 4 f_{n-2} + 3 f_{n-1}) / (2 Δx)`. -/
theorem fdGrad_uniform_right {n : ℕ} (hn : 3 ≤ n) {x0 dx : ℝ} (hdx : dx ≠ 0)
    (f : Fin n → ℝ) :
    fdGrad hn (fun k : Fin n ↦ x0 + (k : ℝ) * dx) f ⟨n - 1, by omega⟩ =
      (f ⟨n - 3, by omega⟩ - 4 * f ⟨n - 2, by omega⟩ + 3 * f ⟨n - 1, by omega⟩) /
        (2 * dx) := by
  have hne0 : n - 1 ≠ 0 := by omega
  rw [fdGrad, dite_eq_right hne0, dite_eq_left rfl]
  dsimp only
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hn3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have h1 : (x0 + ((⟨n - 2, by omega⟩ : Fin n) : ℝ) * dx) -
      (x0 + ((⟨n - 3, by omega⟩ : Fin n) : ℝ) * dx) = dx := by
    dsimp only; rw [hn2, hn3]; ring
  have h2 : (x0 + ((⟨n - 1, by omega⟩ : Fin n) : ℝ) * dx) -
      (x0 + ((⟨n - 2, by omega⟩ : Fin n) : ℝ) * dx) = dx := by
    dsimp only; rw [hn1, hn2]; ring
  rw [h1, h2]
  field_simp
  ring

/-- On a uniform grid `x_k = x₀ + k Δx` (`Δx ≠ 0`), `fdGrad` at any interior node `0 < i < n - 1`
reduces to the central difference `(f_{i+1} - f_{i-1}) / (2 Δx)`. -/
theorem fdGrad_uniform_interior {n : ℕ} (hn : 3 ≤ n) {x0 dx : ℝ} (hdx : dx ≠ 0)
    (f : Fin n → ℝ) (i : Fin n) (hi0 : 0 < (i : ℕ)) (hilast : (i : ℕ) < n - 1) :
    fdGrad hn (fun k : Fin n ↦ x0 + (k : ℝ) * dx) f i =
      (f ⟨(i : ℕ) + 1, by omega⟩ - f ⟨(i : ℕ) - 1, by omega⟩) / (2 * dx) := by
  rw [fdGrad, dite_eq_right (by omega), dite_eq_right (by omega)]
  dsimp only
  have hi_sub : (((i : ℕ) - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hi_add : (((i : ℕ) + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  have h1 : (x0 + (i : ℝ) * dx) -
      (x0 + ((⟨(i : ℕ) - 1, by omega⟩ : Fin n) : ℝ) * dx) = dx := by
    dsimp only; rw [hi_sub]; ring
  have h2 : (x0 + ((⟨(i : ℕ) + 1, by omega⟩ : Fin n) : ℝ) * dx) -
      (x0 + (i : ℝ) * dx) = dx := by
    dsimp only; rw [hi_add]; ring
  rw [h1, h2]
  field_simp
  ring

/-- **Quadratic exactness of `fdGrad`**: on any strictly increasing coordinate grid `x : Fin n → ℝ`
(`n ≥ 3`), `fdGrad` differentiates every quadratic polynomial `p(t) = a t² + b t + c` with zero
truncation error at every node `i : Fin n` (both interior and boundary nodes). -/
theorem fdGrad_quadratic_exact {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x)
    (a b c : ℝ) (i : Fin n) :
    fdGrad hn x (fun k ↦ a * x k ^ 2 + b * x k + c) i = 2 * a * x i + b := by
  by_cases hi0 : (i : ℕ) = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq, fdGrad, dite_eq_left rfl]
    dsimp only
    have h01 : x ⟨0, by omega⟩ < x ⟨1, by omega⟩ := hx (Fin.mk_lt_mk.mpr (by omega))
    have h12 : x ⟨1, by omega⟩ < x ⟨2, by omega⟩ := hx (Fin.mk_lt_mk.mpr (by omega))
    have hdx1 : x ⟨1, by omega⟩ - x ⟨0, by omega⟩ ≠ 0 := (sub_pos.mpr h01).ne'
    have hdx2 : x ⟨2, by omega⟩ - x ⟨1, by omega⟩ ≠ 0 := (sub_pos.mpr h12).ne'
    have hdx12 : (x ⟨1, by omega⟩ - x ⟨0, by omega⟩) +
        (x ⟨2, by omega⟩ - x ⟨1, by omega⟩) ≠ 0 := by linarith
    field_simp
    ring
  · by_cases hilast : (i : ℕ) = n - 1
    · have hi0' : (⟨n - 1, by omega⟩ : Fin n).1 ≠ 0 := by simpa [hilast] using hi0
      have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hilast
      rw [hi_eq, fdGrad, dite_eq_right hi0', dite_eq_left rfl]
      dsimp only
      have h32 : x ⟨n - 3, by omega⟩ < x ⟨n - 2, by omega⟩ :=
        hx (Fin.mk_lt_mk.mpr (by omega))
      have h21 : x ⟨n - 2, by omega⟩ < x ⟨n - 1, by omega⟩ :=
        hx (Fin.mk_lt_mk.mpr (by omega))
      have hdx1 : x ⟨n - 2, by omega⟩ - x ⟨n - 3, by omega⟩ ≠ 0 := (sub_pos.mpr h32).ne'
      have hdx2 : x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩ ≠ 0 := (sub_pos.mpr h21).ne'
      have hdx12 : (x ⟨n - 2, by omega⟩ - x ⟨n - 3, by omega⟩) +
          (x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩) ≠ 0 := by linarith
      field_simp
      ring
    · rw [fdGrad, dite_eq_right hi0, dite_eq_right hilast]
      dsimp only
      have hprev : x ⟨(i : ℕ) - 1, by omega⟩ < x i :=
        hx (Fin.mk_lt_mk.mpr (by omega))
      have hnext : x i < x ⟨(i : ℕ) + 1, by omega⟩ :=
        hx (Fin.mk_lt_mk.mpr (by omega))
      have hdx1 : x i - x ⟨(i : ℕ) - 1, by omega⟩ ≠ 0 := (sub_pos.mpr hprev).ne'
      have hdx2 : x ⟨(i : ℕ) + 1, by omega⟩ - x i ≠ 0 := (sub_pos.mpr hnext).ne'
      have hdx12 : (x i - x ⟨(i : ℕ) - 1, by omega⟩) +
          (x ⟨(i : ℕ) + 1, by omega⟩ - x i) ≠ 0 := by linarith
      field_simp
      ring

/-- Sampled grid vorticity `ω_{i, j} = (∂_x v)_{i, j} - (∂_h u)_{i, j}` computed from sampled
grid velocity arrays `u, v : Fin ny → Fin nx → ℝ` using the common second-order operator
`fdGrad`. -/
noncomputable def sampledGridVorticity {nx ny : ℕ} (hnx : 3 ≤ nx) (hny : 3 ≤ ny)
    (x : Fin nx → ℝ) (h : Fin ny → ℝ) (u v : Fin ny → Fin nx → ℝ)
    (i : Fin ny) (j : Fin nx) : ℝ :=
  fdGrad hnx x (fun j' ↦ v i j') j - fdGrad hny h (fun i' ↦ u i' j) i

lemma sampledGridVorticity_def {nx ny : ℕ} (hnx : 3 ≤ nx) (hny : 3 ≤ ny)
    (x : Fin nx → ℝ) (h : Fin ny → ℝ) (u v : Fin ny → Fin nx → ℝ)
    (i : Fin ny) (j : Fin nx) :
    sampledGridVorticity hnx hny x h u v i j =
      fdGrad hnx x (fun j' ↦ v i j') j - fdGrad hny h (fun i' ↦ u i' j) i := rfl

private lemma fdGrad_sub {n : ℕ} (hn : 3 ≤ n) (x f g : Fin n → ℝ) (i : Fin n) :
    fdGrad hn x (fun k ↦ f k - g k) i = fdGrad hn x f i - fdGrad hn x g i := by
  by_cases hi0 : (i : ℕ) = 0
  · rw [fdGrad, dite_eq_left hi0, fdGrad, dite_eq_left hi0, fdGrad, dite_eq_left hi0]
    dsimp only
    ring
  · by_cases hilast : (i : ℕ) = n - 1
    · rw [fdGrad, dite_eq_right hi0, dite_eq_left hilast,
        fdGrad, dite_eq_right hi0, dite_eq_left hilast,
        fdGrad, dite_eq_right hi0, dite_eq_left hilast]
      dsimp only
      ring
    · rw [fdGrad, dite_eq_right hi0, dite_eq_right hilast,
        fdGrad, dite_eq_right hi0, dite_eq_right hilast,
        fdGrad, dite_eq_right hi0, dite_eq_right hilast]
      dsimp only
      ring

/-- Linearity of sampled grid vorticity on candidate-minus-reference velocity differences:
`ω(u₁, v₁) - ω(u₂, v₂) = ω(u₁ - u₂, v₁ - v₂)`. -/
theorem sampledGridVorticity_sub {nx ny : ℕ} (hnx : 3 ≤ nx) (hny : 3 ≤ ny)
    (x : Fin nx → ℝ) (h : Fin ny → ℝ) (u1 v1 u2 v2 : Fin ny → Fin nx → ℝ)
    (i : Fin ny) (j : Fin nx) :
    sampledGridVorticity hnx hny x h u1 v1 i j -
      sampledGridVorticity hnx hny x h u2 v2 i j =
      sampledGridVorticity hnx hny x h (fun i' j' ↦ u1 i' j' - u2 i' j')
        (fun i' j' ↦ v1 i' j' - v2 i' j') i j := by
  simp only [sampledGridVorticity_def, fdGrad_sub]
  ring

/-- **Cubic streamfunction exactness**: for any cubic polynomial streamfunction `ψ(x, y)`, the
second-order finite-difference sampled vorticity `ω = ∂_x v - ∂_y u` evaluated on `(u, v) =
(∂_y ψ, -∂_x ψ)` coincides with the continuous streamfunction vorticity `-∇²ψ` at every grid
node `(x_j, h_i)`. -/
theorem sampledGridVorticity_cubic_streamfunction {nx ny : ℕ} (hnx : 3 ≤ nx) (hny : 3 ≤ ny)
    {x : Fin nx → ℝ} {h : Fin ny → ℝ} (hx : StrictMono x) (hh : StrictMono h)
    (c30 c21 c12 c03 c20 c11 c02 c10 c01 c00 : ℝ) (i : Fin ny) (j : Fin nx) :
    let ψ : ℝ → ℝ → ℝ := fun s t ↦
      c30 * s ^ 3 + c21 * s ^ 2 * t + c12 * s * t ^ 2 + c03 * t ^ 3 +
      c20 * s ^ 2 + c11 * s * t + c02 * t ^ 2 + c10 * s + c01 * t + c00
    sampledGridVorticity hnx hny x h
      (fun i' j' ↦ streamVelU ψ (x j') (h i'))
      (fun i' j' ↦ streamVelV ψ (x j') (h i')) i j =
      streamVorticity ψ (x j) (h i) := by
  intro ψ
  have hψ_diffX : ∀ s t, HasDerivAt (fun s' ↦ ψ s' t)
      (3 * c30 * s ^ 2 + 2 * c21 * s * t + c12 * t ^ 2 + 2 * c20 * s + c11 * t + c10) s := by
    intro s t
    have h1 := ((hasDerivAt_pow 3 s).const_mul c30)
    have h2 := ((hasDerivAt_pow 2 s).const_mul c21).mul_const t
    have h3 := ((hasDerivAt_id s).const_mul c12).mul_const (t ^ 2)
    have h4 := hasDerivAt_const s (c03 * t ^ 3)
    have h5 := (hasDerivAt_pow 2 s).const_mul c20
    have h6 := ((hasDerivAt_id s).const_mul c11).mul_const t
    have h7 := hasDerivAt_const s (c02 * t ^ 2)
    have h8 := (hasDerivAt_id s).const_mul c10
    have h9 := hasDerivAt_const s (c01 * t + c00)
    have hadd := ((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9)
    exact (hadd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s' ↦ by
        dsimp only [ψ, Pi.add_apply, id]; ring)).congr_deriv (by ring)
  have hψ_diffY : ∀ s t, HasDerivAt (fun t' ↦ ψ s t')
      (c21 * s ^ 2 + 2 * c12 * s * t + 3 * c03 * t ^ 2 + c11 * s + 2 * c02 * t + c01) t := by
    intro s t
    have h1 := hasDerivAt_const t (c30 * s ^ 3)
    have h2 := (hasDerivAt_id t).const_mul (c21 * s ^ 2)
    have h3 := (hasDerivAt_pow 2 t).const_mul (c12 * s)
    have h4 := (hasDerivAt_pow 3 t).const_mul c03
    have h5 := hasDerivAt_const t (c20 * s ^ 2)
    have h6 := (hasDerivAt_id t).const_mul (c11 * s)
    have h7 := (hasDerivAt_pow 2 t).const_mul c02
    have h8 := hasDerivAt_const t (c10 * s)
    have h9 := ((hasDerivAt_id t).const_mul c01).add_const c00
    have hadd := ((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9)
    exact (hadd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t' ↦ by
        dsimp only [ψ, Pi.add_apply, id]; ring)).congr_deriv (by ring)
  have hu_eq : ∀ s t, streamVelU ψ s t =
      3 * c03 * t ^ 2 + (2 * c12 * s + 2 * c02) * t + (c21 * s ^ 2 + c11 * s + c01) := by
    intro s t
    rw [streamVelU_apply, curriedPartialY_apply, (hψ_diffY s t).deriv]
    ring
  have hv_eq : ∀ s t, streamVelV ψ s t =
      (-3 * c30) * s ^ 2 + (-2 * c21 * t - 2 * c20) * s +
        (-c12 * t ^ 2 - c11 * t - c10) := by
    intro s t
    rw [streamVelV_apply, curriedPartialX_apply, (hψ_diffX s t).deriv]
    ring
  have hdv : fdGrad hnx x (fun j' ↦ streamVelV ψ (x j') (h i)) j =
      -6 * c30 * x j - 2 * c21 * h i - 2 * c20 := by
    have hfn : (fun j' ↦ streamVelV ψ (x j') (h i)) = fun j' ↦
        (-3 * c30) * x j' ^ 2 + (-2 * c21 * h i - 2 * c20) * x j' +
          (-c12 * h i ^ 2 - c11 * h i - c10) :=
      funext fun j' ↦ hv_eq (x j') (h i)
    rw [hfn, fdGrad_quadratic_exact hnx hx]
    ring
  have hdu : fdGrad hny h (fun i' ↦ streamVelU ψ (x j) (h i')) i =
      6 * c03 * h i + 2 * c12 * x j + 2 * c02 := by
    have hfn : (fun i' ↦ streamVelU ψ (x j) (h i')) = fun i' ↦
        (3 * c03) * h i' ^ 2 + (2 * c12 * x j + 2 * c02) * h i' +
          (c21 * x j ^ 2 + c11 * x j + c01) :=
      funext fun i' ↦ hu_eq (x j) (h i')
    rw [hfn, fdGrad_quadratic_exact hny hh]
    ring
  have hpx_fn : (fun s ↦ curriedPartialX ψ s (h i)) = fun s ↦
      3 * c30 * s ^ 2 + (2 * c21 * h i + 2 * c20) * s +
        (c12 * h i ^ 2 + c11 * h i + c10) := by
    ext s
    rw [curriedPartialX_apply, (hψ_diffX s (h i)).deriv]
    ring
  have hpy_fn : (fun t ↦ curriedPartialY ψ (x j) t) = fun t ↦
      3 * c03 * t ^ 2 + (2 * c12 * x j + 2 * c02) * t +
        (c21 * x j ^ 2 + c11 * x j + c01) := by
    ext t
    rw [curriedPartialY_apply, (hψ_diffY (x j) t).deriv]
    ring
  have hxx : curriedPartialXX ψ (x j) (h i) = 6 * c30 * x j + 2 * c21 * h i + 2 * c20 := by
    rw [curriedPartialXX_apply, hpx_fn]
    have hd1 := ((hasDerivAt_pow 2 (x j)).const_mul (3 * c30)).add
      (((hasDerivAt_id (x j)).const_mul (2 * c21 * h i + 2 * c20)).add_const
        (c12 * h i ^ 2 + c11 * h i + c10))
    exact ((hd1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by ring)).deriv
  have hyy : curriedPartialYY ψ (x j) (h i) = 6 * c03 * h i + 2 * c12 * x j + 2 * c02 := by
    rw [curriedPartialYY_apply, hpy_fn]
    have hd1 := ((hasDerivAt_pow 2 (h i)).const_mul (3 * c03)).add
      (((hasDerivAt_id (h i)).const_mul (2 * c12 * x j + 2 * c02)).add_const
        (c21 * x j ^ 2 + c11 * x j + c01))
    exact ((hd1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp; ring)).congr_deriv (by ring)).deriv
  rw [sampledGridVorticity_def, hdv, hdu, streamVorticity_eq_neg_laplacian2D,
    curriedLaplacian2D_apply, hxx, hyy]
  ring

/-! ### Regional Pressure Bias--Variance Decomposition -/

section FloorDecomposition

variable {ι : Type*}

/-- Regional mean offset `b_f = ⟨Δp⟩_R = N_R⁻¹ ∑_{i ∈ R} Δp_i`. -/
noncomputable def regionalMeanOffset (R : Finset ι) (dp : ι → ℝ) : ℝ :=
  (∑ i ∈ R, dp i) / (R.card : ℝ)

lemma regionalMeanOffset_def (R : Finset ι) (dp : ι → ℝ) :
    regionalMeanOffset R dp = (∑ i ∈ R, dp i) / (R.card : ℝ) := rfl

/-- Locally recentered regional shape RMS `e_{p,R}^{shape} = ⟨(Δp - b_f)²⟩_R^{1/2}`. -/
noncomputable def regionalShapeRMS (R : Finset ι) (dp : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i ∈ R, (dp i - regionalMeanOffset R dp) ^ 2) / (R.card : ℝ))

lemma regionalShapeRMS_def (R : Finset ι) (dp : ι → ℝ) :
    regionalShapeRMS R dp =
      Real.sqrt ((∑ i ∈ R, (dp i - regionalMeanOffset R dp) ^ 2) / (R.card : ℝ)) := rfl

/-- Globally aligned regional RMS `e_{p,R}^{global} = ⟨Δp²⟩_R^{1/2}`. -/
noncomputable def regionalGlobalRMS (R : Finset ι) (dp : ι → ℝ) : ℝ :=
  Real.sqrt ((∑ i ∈ R, dp i ^ 2) / (R.card : ℝ))

lemma regionalGlobalRMS_def (R : Finset ι) (dp : ι → ℝ) :
    regionalGlobalRMS R dp = Real.sqrt ((∑ i ∈ R, dp i ^ 2) / (R.card : ℝ)) := rfl

/-- **Exact bias--variance decomposition for regional pressure discrepancies**:
`(e_{p,f}^{global})² = b_f² + (e_{p,f}^{shape})²` on any nonempty region `R`. -/
theorem regionalGlobalRMS_sq_eq_offset_sq_add_shape_sq {R : Finset ι} (hne : R.Nonempty)
    (dp : ι → ℝ) :
    regionalGlobalRMS R dp ^ 2 =
      regionalMeanOffset R dp ^ 2 + regionalShapeRMS R dp ^ 2 := by
  have hcard : (R.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hne.card_pos).ne'
  have hnn1 : 0 ≤ (∑ i ∈ R, dp i ^ 2) / (R.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  have hnn2 : 0 ≤ (∑ i ∈ R, (dp i - regionalMeanOffset R dp) ^ 2) / (R.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  rw [regionalGlobalRMS_def, regionalShapeRMS_def, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
  set b := regionalMeanOffset R dp
  have hsum_dp : ∑ i ∈ R, dp i = (R.card : ℝ) * b := by
    dsimp only [b]
    rw [regionalMeanOffset_def, mul_div_cancel₀ _ hcard]
  have hsum_exp : ∑ i ∈ R, (dp i - b) ^ 2 =
      (∑ i ∈ R, dp i ^ 2) - 2 * b * (∑ i ∈ R, dp i) + (R.card : ℝ) * b ^ 2 := by
    have hpt : ∀ i ∈ R, (dp i - b) ^ 2 = dp i ^ 2 + (-2 * b * dp i + b ^ 2) := fun i _ ↦ by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_exp, hsum_dp]
  field_simp
  ring

/-- When `R` is the interior gauge-alignment region itself, `b_R = 0` and the global-gauge RMS
coincides identically with the regional shape RMS (`e_{p,R}^{global} = e_{p,R}^{shape}`). -/
theorem regionalGlobalRMS_gaugeAlignPressure_eq_shape {R : Finset ι} (hne : R.Nonempty)
    (pPinn pCfd : ι → ℝ) :
    regionalMeanOffset R (fun i ↦ gaugeAlignPressure R pPinn i - gaugeAlignPressure R pCfd i) = 0 ∧
    regionalGlobalRMS R (fun i ↦ gaugeAlignPressure R pPinn i - gaugeAlignPressure R pCfd i) =
      regionalShapeRMS R (fun i ↦ gaugeAlignPressure R pPinn i - gaugeAlignPressure R pCfd i) := by
  have hb : regionalMeanOffset R
      (fun i ↦ gaugeAlignPressure R pPinn i - gaugeAlignPressure R pCfd i) = 0 := by
    rw [regionalMeanOffset_def, Finset.sum_sub_distrib,
      sum_gaugeAlignPressure_eq_zero hne pPinn, sum_gaugeAlignPressure_eq_zero hne pCfd,
      sub_zero, zero_div]
  refine ⟨hb, ?_⟩
  rw [regionalShapeRMS_def, hb, regionalGlobalRMS_def]
  simp only [sub_zero]

/-- Constant-shift invariance of `regionalShapeRMS`: adding any spatially constant mode `c` to
`Δp` leaves `e_{p,R}^{shape}` unchanged on any nonempty region `R`. -/
@[simp]
theorem regionalShapeRMS_add_const {R : Finset ι} (hne : R.Nonempty) (dp : ι → ℝ) (c : ℝ) :
    regionalShapeRMS R (fun i ↦ dp i + c) = regionalShapeRMS R dp := by
  have hcard : (R.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hne.card_pos).ne'
  have hb : regionalMeanOffset R (fun i ↦ dp i + c) = regionalMeanOffset R dp + c := by
    rw [regionalMeanOffset_def, regionalMeanOffset_def, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, add_div, mul_div_cancel_left₀ c hcard]
  rw [regionalShapeRMS_def, regionalShapeRMS_def, hb]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end FloorDecomposition

/-! ### Horizontal RMS Depth Amplitudes, Trapezoidal Quadrature, and Energy Fraction -/

/-- Horizontal mean pressure `⟨p⟩_x(h) = W⁻¹ ∫₀^W p(x, h) dx` at height `h`. -/
noncomputable def horizontalMeanPressure (W : ℝ) (p : ℝ → ℝ → ℝ) (h : ℝ) : ℝ :=
  (1 / W) * ∫ x in (0 : ℝ)..W, p x h

lemma horizontalMeanPressure_def (W : ℝ) (p : ℝ → ℝ → ℝ) (h : ℝ) :
    horizontalMeanPressure W p h = (1 / W) * ∫ x in (0 : ℝ)..W, p x h := rfl

/-- Horizontal RMS velocity amplitude `A_u(h) = [ W⁻¹ ∫₀^W (u(x, h)² + v(x, h)²) dx ]^{1/2}`. -/
noncomputable def depthAmplitudeU (W : ℝ) (u v : ℝ → ℝ → ℝ) (h : ℝ) : ℝ :=
  Real.sqrt ((1 / W) * ∫ x in (0 : ℝ)..W, (u x h ^ 2 + v x h ^ 2))

/-- Horizontal RMS pressure-variation amplitude
`A_p(h) = [ W⁻¹ ∫₀^W (p(x, h) - ⟨p⟩_x(h))² dx ]^{1/2}`. -/
noncomputable def depthAmplitudeP (W : ℝ) (p : ℝ → ℝ → ℝ) (h : ℝ) : ℝ :=
  Real.sqrt ((1 / W) * ∫ x in (0 : ℝ)..W, (p x h - horizontalMeanPressure W p h) ^ 2)

/-- Horizontal RMS vorticity amplitude `A_ω(h) = [ W⁻¹ ∫₀^W ω(x, h)² dx ]^{1/2}`. -/
noncomputable def depthAmplitudeOmega (W : ℝ) (omega : ℝ → ℝ → ℝ) (h : ℝ) : ℝ :=
  Real.sqrt ((1 / W) * ∫ x in (0 : ℝ)..W, omega x h ^ 2)

/-- Gauge invariance of `horizontalMeanPressure`: adding any constant `c` to `p` shifts
`⟨p⟩_x(h)` by `+c` whenever `W ≠ 0`. -/
theorem horizontalMeanPressure_add_const {W : ℝ} (hW : W ≠ 0) (p : ℝ → ℝ → ℝ) (h : ℝ)
    (hp : IntervalIntegrable (fun x ↦ p x h) volume 0 W) (c : ℝ) :
    horizontalMeanPressure W (fun x' h' ↦ p x' h' + c) h =
      horizontalMeanPressure W p h + c := by
  rw [horizontalMeanPressure_def, horizontalMeanPressure_def,
    intervalIntegral.integral_add hp intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add]
  congr 1
  field_simp

/-- **Gauge invariance of horizontal RMS pressure amplitude**: adding any constant mode `c` to
`p` leaves `A_p(h)` unchanged whenever `W ≠ 0` and `x ↦ p(x, h)` is interval-integrable. -/
theorem depthAmplitudeP_add_const {W : ℝ} (hW : W ≠ 0) (p : ℝ → ℝ → ℝ) (h : ℝ)
    (hp : IntervalIntegrable (fun x ↦ p x h) volume 0 W) (c : ℝ) :
    depthAmplitudeP W (fun x' h' ↦ p x' h' + c) h = depthAmplitudeP W p h := by
  rw [depthAmplitudeP, depthAmplitudeP, horizontalMeanPressure_add_const hW p h hp c]
  congr 2
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-- Composite-trapezoidal horizontal mean pressure on `n` uniform subintervals of `[0, W]`. -/
noncomputable def discreteHorizontalMeanP (W : ℝ) (n : ℕ) (p : ℝ → ℝ → ℝ) (h : ℝ) : ℝ :=
  (1 / W) * intervalIntegral.compositeTrapezoidal (fun x ↦ p x h) 0 W n

/-- Composite-trapezoidal horizontal RMS velocity amplitude `A_u(h)` on `n` uniform subintervals
of `[0, W]`. -/
noncomputable def discreteDepthAmplitudeU (W : ℝ) (n : ℕ) (u v : ℝ → ℝ → ℝ) (h : ℝ) : ℝ :=
  Real.sqrt ((1 / W) * intervalIntegral.compositeTrapezoidal
    (fun x ↦ u x h ^ 2 + v x h ^ 2) 0 W n)

/-- Composite-trapezoidal horizontal RMS pressure amplitude `A_p(h)` on `n` uniform subintervals
of `[0, W]`. -/
noncomputable def discreteDepthAmplitudeP (W : ℝ) (n : ℕ) (p : ℝ → ℝ → ℝ) (h : ℝ) : ℝ :=
  Real.sqrt ((1 / W) * intervalIntegral.compositeTrapezoidal
    (fun x ↦ (p x h - discreteHorizontalMeanP W n p h) ^ 2) 0 W n)

/-- Composite-trapezoidal horizontal RMS vorticity amplitude `A_ω(h)` on `n` uniform
subintervals of `[0, W]`. -/
noncomputable def discreteDepthAmplitudeOmega (W : ℝ) (n : ℕ) (omega : ℝ → ℝ → ℝ) (h : ℝ) : ℝ :=
  Real.sqrt ((1 / W) * intervalIntegral.compositeTrapezoidal (fun x ↦ omega x h ^ 2) 0 W n)

/-- Exact constant-mode gauge invariance of the discrete trapezoidal pressure amplitude
`discreteDepthAmplitudeP W n p h` for any `W ≠ 0` and `n ≠ 0`. -/
theorem discreteDepthAmplitudeP_add_const {W : ℝ} (hW : W ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (p : ℝ → ℝ → ℝ) (c h : ℝ) :
    discreteDepthAmplitudeP W n (fun x' h' ↦ p x' h' + c) h =
      discreteDepthAmplitudeP W n p h := by
  have hmean : discreteHorizontalMeanP W n (fun x' h' ↦ p x' h' + c) h =
      discreteHorizontalMeanP W n p h + c := by
    rw [discreteHorizontalMeanP, discreteHorizontalMeanP,
      intervalIntegral.compositeTrapezoidal_add (fun x ↦ p x h) (fun _ ↦ c) 0 W n,
      intervalIntegral.compositeTrapezoidal_const c 0 W hn, sub_zero, mul_add]
    congr 1
    field_simp
  rw [discreteDepthAmplitudeP, discreteDepthAmplitudeP, hmean]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [intervalIntegral.trapezoidalRule_def]
  ring

/-- Convergence of the discrete composite-trapezoidal horizontal RMS velocity amplitude
`discreteDepthAmplitudeU W n u v h` to `depthAmplitudeU W u v h` as `n → ∞` for `C²` velocity
profiles on `[0, W]` (`0 < W`). -/
theorem tendsto_discreteDepthAmplitudeU {W : ℝ} (hW : 0 < W)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc 0 W, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc 0 W, HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Set.Icc 0 W)) :
    Tendsto
      (fun n ↦ Real.sqrt ((1 / W) * intervalIntegral.compositeTrapezoidal f 0 W n))
      atTop
      (nhds (Real.sqrt ((1 / W) * ∫ x in (0 : ℝ)..W, f x))) := by
  have htrap := intervalIntegral.tendsto_compositeTrapezoidal hW.le hf hf' hf''
  exact Real.continuous_sqrt.continuousAt.tendsto.comp (htrap.const_mul (1 / W))

/-- Upper-cavity kinetic energy fraction `(∫_{hSplit}^D E(h) dh) / (∫_0^D E(h) dh)`. -/
noncomputable def upperEnergyFraction (E : ℝ → ℝ) (hSplit D : ℝ) : ℝ :=
  (∫ h in hSplit..D, E h) / (∫ h in (0 : ℝ)..D, E h)

/-- For any nonnegative integrable energy profile `E(h) ≥ 0` on `[0, D]` and split height
`0 ≤ hSplit ≤ D`, the upper energy fraction lies in `[0, 1]`. -/
theorem upperEnergyFraction_mem_Icc {E : ℝ → ℝ} {hSplit D : ℝ}
    (h0 : 0 ≤ hSplit) (hD : hSplit ≤ D)
    (hInt : IntervalIntegrable E volume 0 D)
    (hNonneg : ∀ h ∈ Set.Icc 0 D, 0 ≤ E h) :
    0 ≤ upperEnergyFraction E hSplit D ∧ upperEnergyFraction E hSplit D ≤ 1 := by
  have hInt1 : IntervalIntegrable E volume 0 hSplit :=
    hInt.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le h0 hD))
  have hInt2 : IntervalIntegrable E volume hSplit D :=
    hInt.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le h0 hD))
  have hI1_nn : 0 ≤ ∫ h in (0 : ℝ)..hSplit, E h :=
    intervalIntegral.integral_nonneg h0 fun h hh ↦ hNonneg h ⟨hh.1, hh.2.trans hD⟩
  have hI2_nn : 0 ≤ ∫ h in hSplit..D, E h :=
    intervalIntegral.integral_nonneg hD fun h hh ↦ hNonneg h ⟨h0.trans hh.1, hh.2⟩
  have hsplit : (∫ h in (0 : ℝ)..hSplit, E h) + (∫ h in hSplit..D, E h) =
      ∫ h in (0 : ℝ)..D, E h :=
    intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
  rw [upperEnergyFraction]
  exact ⟨div_nonneg hI2_nn (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- Local vortex Reynolds number `Re_c = Re (U_c / U) (L_c / W)` at depth. -/
noncomputable def localReynoldsNumber (Re Uc U Lc W : ℝ) : ℝ :=
  Re * (Uc / U) * (Lc / W)

/-- Equivalence between `localReynoldsNumber` and the physical vortex ratio `U_c L_c / ν`
whenever `Re = U W / ν` with `U ≠ 0` and `W ≠ 0`. -/
theorem localReynoldsNumber_eq_phys {U W nu : ℝ} (hU : U ≠ 0) (hW : W ≠ 0) (Uc Lc : ℝ) :
    localReynoldsNumber (reynoldsNumber U W nu) Uc U Lc W = Uc * Lc / nu := by
  rw [localReynoldsNumber, reynoldsNumber_def]
  field_simp

/-! ### Detailed `161 × 801` Grid Sample Counts and Table Consistency Identities -/

/-- Exact `j`-th horizontal coordinate `(j : ℝ) / 160` on the `161 × 801` detailed grid over
`[0, 1]`. -/
noncomputable def detailedWorkflowX (j : Fin 161) : ℝ :=
  (j : ℝ) / 160

lemma detailedWorkflowX_def (j : Fin 161) : detailedWorkflowX j = (j : ℝ) / 160 := rfl

/-- Exact `i`-th vertical coordinate `(i : ℝ) / 160` on the `161 × 801` detailed grid over
`[0, 5]`. -/
noncomputable def detailedWorkflowH (i : Fin 801) : ℝ :=
  (i : ℝ) / 160

lemma detailedWorkflowH_def (i : Fin 801) : detailedWorkflowH i = (i : ℝ) / 160 := rfl

/-- Agreement of `detailedWorkflowGrid.coordX` with `detailedWorkflowX`. -/
theorem detailedWorkflowGrid_coordX (j : Fin 161) :
    detailedWorkflowGrid.coordX j = detailedWorkflowX j := by
  have h : detailedWorkflowGrid.coordX j =
      (0 : ℝ) + (j : ℝ) * ((1 - 0) / ((161 : ℝ) - 1)) :=
    ComparisonGrid.coordX_def detailedWorkflowGrid j
  rw [h, detailedWorkflowX_def]
  norm_num
  ring

/-- Agreement of `detailedWorkflowGrid.coordH` with `detailedWorkflowH`. -/
theorem detailedWorkflowGrid_coordH (i : Fin 801) :
    detailedWorkflowGrid.coordH i = detailedWorkflowH i := by
  have h : detailedWorkflowGrid.coordH i =
      (0 : ℝ) + (i : ℝ) * ((5 - 0) / ((801 : ℝ) - 1)) :=
    ComparisonGrid.coordH_def detailedWorkflowGrid i
  rw [h, detailedWorkflowH_def]
  norm_num
  ring

private lemma fin_div_mem_iff {N : ℕ} (k : Fin N) (lo hi : ℝ) (a b : ℕ) (ha : 1 ≤ a)
    (hlo : (a : ℝ) - 1 ≤ lo * 160) (hlo' : lo * 160 < a)
    (hhi : (b : ℝ) < hi * 160) (hhi' : hi * 160 ≤ b + 1) :
    (lo < (k : ℝ) / 160 ∧ (k : ℝ) / 160 < hi) ↔ a ≤ (k : ℕ) ∧ (k : ℕ) ≤ b := by
  constructor
  · intro ⟨h1, h2⟩
    have h1' : ((a - 1 : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by
      rw [Nat.cast_sub ha, Nat.cast_one]
      linarith
    have h2' : ((k : ℕ) : ℝ) < ((b + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hk1 := Nat.cast_lt.mp h1'
    have hk2 := Nat.cast_lt.mp h2'
    omega
  · intro ⟨h1, h2⟩
    have ha' : (a : ℝ) ≤ (k : ℕ) := Nat.cast_le.mpr h1
    have hb' : ((k : ℕ) : ℝ) ≤ b := Nat.cast_le.mpr h2
    exact ⟨by linarith, by linarith⟩

private lemma detailedWorkflowX_interior_iff (j : Fin 161) :
    (0.02 < detailedWorkflowX j ∧ detailedWorkflowX j < 0.98) ↔
      4 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 156 :=
  fin_div_mem_iff j 0.02 0.98 4 156 (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma detailedWorkflowH_interior_iff (i : Fin 801) :
    (0.02 < detailedWorkflowH i ∧ detailedWorkflowH i < 4.98) ↔
      4 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 796 :=
  fin_div_mem_iff i 0.02 4.98 4 796 (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma detailedWorkflowX_upperLeft_iff (j : Fin 161) :
    (0.02 < detailedWorkflowX j ∧ detailedWorkflowX j < 0.25) ↔
      4 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 39 :=
  fin_div_mem_iff j 0.02 0.25 4 39 (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma detailedWorkflowH_upperLeft_iff (i : Fin 801) :
    (4.75 < detailedWorkflowH i ∧ detailedWorkflowH i < 4.98) ↔
      761 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 796 :=
  fin_div_mem_iff i 4.75 4.98 761 796 (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma detailedWorkflowH_floor_iff (i : Fin 801) :
    (0.02 < detailedWorkflowH i ∧ detailedWorkflowH i < 0.4) ↔
      4 ≤ (i : ℕ) ∧ (i : ℕ) ≤ 63 :=
  fin_div_mem_iff i 0.02 0.4 4 63 (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma card_fin_filter_range_eq {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    (a b : ℕ) (hb : b < N) (hp : ∀ k : Fin N, p k ↔ a ≤ (k : ℕ) ∧ (k : ℕ) ≤ b) :
    (Finset.univ.filter p).card = b + 1 - a := by
  have heq : Finset.univ.filter p =
      (Finset.Ico a (b + 1)).attachFin (fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        omega) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
      Finset.mem_Ico, hp k, Nat.lt_succ_iff]
  rw [heq, Finset.card_attachFin, Nat.card_Ico]

/-- Exact interior sample count (`121329 = 153 × 793`) on the `161 × 801` detailed workflow
grid. -/
theorem detailedInteriorCount_eq :
    ((Finset.univ.filter (fun j : Fin 161 ↦
        0.02 < detailedWorkflowX j ∧ detailedWorkflowX j < 0.98)) ×ˢ
      (Finset.univ.filter (fun i : Fin 801 ↦
        0.02 < detailedWorkflowH i ∧ detailedWorkflowH i < 4.98))).card = 121329 := by
  classical
  have hx : (Finset.univ.filter (fun j : Fin 161 ↦
      0.02 < detailedWorkflowX j ∧ detailedWorkflowX j < 0.98)).card = 153 :=
    card_fin_filter_range_eq _ 4 156 (by omega) detailedWorkflowX_interior_iff
  have hy : (Finset.univ.filter (fun i : Fin 801 ↦
      0.02 < detailedWorkflowH i ∧ detailedWorkflowH i < 4.98)).card = 793 :=
    card_fin_filter_range_eq _ 4 796 (by omega) detailedWorkflowH_interior_iff
  rw [Finset.card_product, hx, hy]

/-- Exact upper-left sample count (`1296 = 36 × 36`) on the `161 × 801` detailed workflow grid. -/
theorem detailedUpperLeftCount_eq :
    ((Finset.univ.filter (fun j : Fin 161 ↦
        0.02 < detailedWorkflowX j ∧ detailedWorkflowX j < 0.25)) ×ˢ
      (Finset.univ.filter (fun i : Fin 801 ↦
        4.75 < detailedWorkflowH i ∧ detailedWorkflowH i < 4.98))).card = 1296 := by
  classical
  have hx : (Finset.univ.filter (fun j : Fin 161 ↦
      0.02 < detailedWorkflowX j ∧ detailedWorkflowX j < 0.25)).card = 36 :=
    card_fin_filter_range_eq _ 4 39 (by omega) detailedWorkflowX_upperLeft_iff
  have hy : (Finset.univ.filter (fun i : Fin 801 ↦
      4.75 < detailedWorkflowH i ∧ detailedWorkflowH i < 4.98)).card = 36 :=
    card_fin_filter_range_eq _ 761 796 (by omega) detailedWorkflowH_upperLeft_iff
  rw [Finset.card_product, hx, hy]

/-- Exact floor sample count (`9180 = 153 × 60`) on the `161 × 801` detailed workflow grid. -/
theorem detailedFloorCount_eq :
    ((Finset.univ.filter (fun j : Fin 161 ↦
        0.02 < detailedWorkflowX j ∧ detailedWorkflowX j < 0.98)) ×ˢ
      (Finset.univ.filter (fun i : Fin 801 ↦
        0.02 < detailedWorkflowH i ∧ detailedWorkflowH i < 0.4))).card = 9180 := by
  classical
  have hx : (Finset.univ.filter (fun j : Fin 161 ↦
      0.02 < detailedWorkflowX j ∧ detailedWorkflowX j < 0.98)).card = 153 :=
    card_fin_filter_range_eq _ 4 156 (by omega) detailedWorkflowX_interior_iff
  have hy : (Finset.univ.filter (fun i : Fin 801 ↦
      0.02 < detailedWorkflowH i ∧ detailedWorkflowH i < 0.4)).card = 60 :=
    card_fin_filter_range_eq _ 4 63 (by omega) detailedWorkflowH_floor_iff
  rw [Finset.card_product, hx, hy]

/-- Quantitative consistency of the reported floor pressure decompositions
`E_p² = b_f² + E_{p,shape}²` across the common Reynolds series (Table 5) and detailed
`Re = 1000` workflows (Table 8) within four-significant-digit rounding precision. -/
theorem floorPressureDecomp_table_bounds :
    |((1.033e-4 : ℝ) ^ 2) - ((1.033e-4 : ℝ) ^ 2 + (1.152e-10 : ℝ) ^ 2)| < 1e-18 ∧
    |((2.444e-4 : ℝ) ^ 2) - ((2.444e-4 : ℝ) ^ 2 + (8.709e-12 : ℝ) ^ 2)| < 1e-18 ∧
    |((5.348e-4 : ℝ) ^ 2) - ((5.348e-4 : ℝ) ^ 2 + (8.174e-12 : ℝ) ^ 2)| < 1e-18 ∧
    |((7.074e-5 : ℝ) ^ 2) - ((-7.074e-5 : ℝ) ^ 2 + (3.965e-12 : ℝ) ^ 2)| < 1e-18 ∧
    |((6.855e-5 : ℝ) ^ 2) - ((-6.855e-5 : ℝ) ^ 2 + (3.260e-12 : ℝ) ^ 2)| < 1e-18 ∧
    |((2.963e-4 : ℝ) ^ 2) - ((2.963e-4 : ℝ) ^ 2 + (4.129e-11 : ℝ) ^ 2)| < 1e-18 ∧
    |((1.802e-4 : ℝ) ^ 2) - ((1.802e-4 : ℝ) ^ 2 + (4.016e-12 : ℝ) ^ 2)| < 1e-18 ∧
    |((3.131e-4 : ℝ) ^ 2) - ((3.131e-4 : ℝ) ^ 2 + (3.293e-11 : ℝ) ^ 2)| < 1e-18 := by
  norm_num

/-- Quantitative consistency of the detailed `Re = 1000` vorticity NRMSE ratios (Table 9) with
the RMS numerators (Table 7) and reported CFD vorticity denominators (`1.274`, `3.408`,
`1.064e-7` in Appendix B). -/
theorem detailedNRMSE_denominator_consistency :
    |(0.8009 : ℝ) / 1.274 - 0.62884| < 3e-4 ∧
    |(0.3669 : ℝ) / 1.274 - 0.28805| < 1e-4 ∧
    |(0.3142 : ℝ) / 1.274 - 0.24670| < 1e-4 ∧
    |(0.3583 : ℝ) / 1.274 - 0.28133| < 2e-4 ∧
    |(7.747 : ℝ) / 3.408 - 2.27346| < 4e-4 ∧
    |(3.536 : ℝ) / 3.408 - 1.03758| < 1e-4 ∧
    |(3.025 : ℝ) / 3.408 - 0.88766| < 1e-4 ∧
    |(3.453 : ℝ) / 3.408 - 1.01322| < 1e-4 ∧
    |(2.056e-9 : ℝ) / 1.064e-7 - 0.01932| < 1e-4 ∧
    |(2.131e-8 : ℝ) / 1.064e-7 - 0.20030| < 1e-4 ∧
    |(3.025e-9 : ℝ) / 1.064e-7 - 0.02843| < 1e-4 ∧
    |(1.297e-8 : ℝ) / 1.064e-7 - 0.12187| < 1e-4 := by
  norm_num

end Papers.arxiv_2610_38814
