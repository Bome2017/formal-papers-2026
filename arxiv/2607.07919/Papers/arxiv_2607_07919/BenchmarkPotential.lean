module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Wang, Chun Liu, Wenrui Hao, "Learning
   the Energy Landscapes of Dynamical Systems via Energetic Variational Optimal Transport under
   Data Quantity--Quality Trade-offs", arXiv:2607.07919, https://arxiv.org/abs/2607.07919.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2607_07919.EuclideanBox
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Three-Well Benchmark Energy Landscape and Waddington Potential

This module formalizes the analytical three-well benchmark potential (`\label{eq:11}`, Section 3.1)
and the stationary Waddington potential `ψ(x) = -ln ρ_ss(x)` (Section 3.2 and Discussions) from
`arXiv:2607.07919` (`v1`).

## Main declarations

* `Papers.arxiv_2607_07919.benchmarkPotential`: two-dimensional three-well benchmark potential
  `ψ(x, y) = (x² / 2 + (y - 1) / 2)² + ((y - 1)² - 1)² / 2` with global minima
  (`benchmarkPotential_eq_zero_iff`), exact critical-point classification
  (`gradient_benchmarkPotential_eq_zero_iff`), local-minima classification
  (`isLocalMin_benchmarkPotential_iff`), and nominal-vs-exact upper-well comparison at `(0, 2)` and
  `(0, 1 + √3 / 2)` (`not_isLocalMin_benchmarkPotential_nominalA`).
* `Papers.arxiv_2607_07919.waddingtonPotential`: Waddington landscape `ψ(x) = -ln ρ_ss(x)` on
  `EuclideanSpace ℝ (Fin d)` with smoothness on `{x | 0 < ρ_ss x}`, gradient formula
  `∇ψ(x) = -(1 / ρ_ss(x)) • ∇ρ_ss(x)`, and Gibbs additive recovery `waddingtonPotential_gibbs`.

## Source correspondence

* Benchmark three-well energy landscape (`arXiv:2607.07919`, `ws-m3as.tex`, Section 3.1, lines
  315--322): `benchmarkPotential`, `benchmarkWellB`, `benchmarkWellC`,
  `benchmarkNominalA`, `benchmarkExactWellA`, `gradient_benchmarkPotential_eq_zero_iff`,
  `isLocalMin_benchmarkPotential_iff`.
* Waddington landscape `ψ(x) = -ln ρ_ss(x)` (`arXiv:2607.07919`, `ws-m3as.tex`, Section 3.2, line
  361; Discussions, line 466): `waddingtonPotential`, `gradient_waddingtonPotential`,
  `waddingtonPotential_gibbs`.

## Formalization Notes

* In `arXiv:2607.07919` (`v1`, Section 3.1, line 321), the prose lists the upper well of
  `\label{eq:11}` at the rounded coordinate `x_A = (0, 2)^⊤` alongside the exact global minima
  `x_B = (-1, 0)^⊤` and `x_C = (1, 0)^⊤`. At `(0, 2)`, `∇ψ(0, 2) = (0, 1 / 2) ≠ 0` and
  `ψ(0, 2) = 1 / 4`, so `(0, 2)` is not a local minimum
  (`gradient_benchmarkPotential_nominalA_ne_zero`, `not_isLocalMin_benchmarkPotential_nominalA`);
  the exact upper local minimum is `(0, 1 + √3 / 2)` with `ψ = 7 / 32 < 1 / 4`
  (`isLocalMin_benchmarkPotential_iff`, `benchmarkPotential_exactWellA_lt_nominalA`).
-/

public section

namespace Papers.arxiv_2607_07919

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix

/-! ### Coordinate Helpers for Low-Dimensional Euclidean Spaces -/

section CoordHelpers

private lemma contDiff_coord {d : ℕ} {n : WithTop ℕ∞} (i : Fin d) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

private lemma hasFDerivAt_coord {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt

private lemma hasGradientAt_of_hasFDerivAt_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {g₀ g₁ : ℝ}
    (hf : HasFDerivAt f
      (g₀ • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
       g₁ • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p) :
    HasGradientAt f (WithLp.toLp 2 ![g₀, g₁]) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma euclid2_eq_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  refine ⟨fun h ↦ ⟨congr_arg (· 0) h, congr_arg (· 1) h⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i; fin_cases i
  · exact h0
  · exact h1

end CoordHelpers

/-! ### 1. Three-Well Benchmark Energy Landscape -/

section BenchmarkLandscape

/-- Two-dimensional three-well benchmark potential landscape
`ψ(x, y) = (x² / 2 + (y - 1) / 2)² + ((y - 1)² - 1)² / 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def benchmarkPotential (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 ^ 2 / 2 + (p 1 - 1) / 2) ^ 2 + ((p 1 - 1) ^ 2 - 1) ^ 2 / 2

/-- Definitional formula for `benchmarkPotential`. -/
theorem benchmarkPotential_def (p : EuclideanSpace ℝ (Fin 2)) :
    benchmarkPotential p = (p 0 ^ 2 / 2 + (p 1 - 1) / 2) ^ 2 + ((p 1 - 1) ^ 2 - 1) ^ 2 / 2 := by
  rfl

@[simp, grind =]
theorem benchmarkPotential_toLp (x y : ℝ) :
    benchmarkPotential (WithLp.toLp 2 ![x, y]) =
      (x ^ 2 / 2 + (y - 1) / 2) ^ 2 + ((y - 1) ^ 2 - 1) ^ 2 / 2 := by rfl

/-- Lower-left global minimum well `x_B = (-1, 0)` of `benchmarkPotential`. -/
noncomputable def benchmarkWellB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]

/-- Definitional formula for `benchmarkWellB`. -/
theorem benchmarkWellB_def : benchmarkWellB = WithLp.toLp 2 ![-1, 0] := by rfl

@[simp, grind =] theorem benchmarkWellB_zero : benchmarkWellB 0 = -1 := by rfl
@[simp, grind =] theorem benchmarkWellB_one : benchmarkWellB 1 = 0 := by rfl

/-- Lower-right global minimum well `x_C = (1, 0)` of `benchmarkPotential`. -/
noncomputable def benchmarkWellC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Definitional formula for `benchmarkWellC`. -/
theorem benchmarkWellC_def : benchmarkWellC = WithLp.toLp 2 ![1, 0] := by rfl

@[simp, grind =] theorem benchmarkWellC_zero : benchmarkWellC 0 = 1 := by rfl
@[simp, grind =] theorem benchmarkWellC_one : benchmarkWellC 1 = 0 := by rfl

/-- Nominal rounded upper-well coordinate `x_A = (0, 2)` printed in the prose description of the
benchmark energy landscape. -/
noncomputable def benchmarkNominalA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]

/-- Definitional formula for `benchmarkNominalA`. -/
theorem benchmarkNominalA_def : benchmarkNominalA = WithLp.toLp 2 ![0, 2] := by rfl

@[simp, grind =] theorem benchmarkNominalA_zero : benchmarkNominalA 0 = 0 := by rfl
@[simp, grind =] theorem benchmarkNominalA_one : benchmarkNominalA 1 = 2 := by rfl

/-- Exact upper local-minimum well `(0, 1 + √3 / 2)` of `benchmarkPotential`. -/
noncomputable def benchmarkExactWellA : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1 + Real.sqrt 3 / 2]

/-- Definitional formula for `benchmarkExactWellA`. -/
theorem benchmarkExactWellA_def :
    benchmarkExactWellA = WithLp.toLp 2 ![0, 1 + Real.sqrt 3 / 2] := by rfl

@[simp, grind =] theorem benchmarkExactWellA_zero : benchmarkExactWellA 0 = 0 := by rfl
@[simp, grind =]
theorem benchmarkExactWellA_one : benchmarkExactWellA 1 = 1 + Real.sqrt 3 / 2 := by rfl

/-- Lower saddle point `(0, 1 - √3 / 2)` separating the global wells `benchmarkWellB` and
`benchmarkWellC` along `x = 0`. -/
noncomputable def benchmarkLowerSaddle : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1 - Real.sqrt 3 / 2]

/-- Definitional formula for `benchmarkLowerSaddle`. -/
theorem benchmarkLowerSaddle_def :
    benchmarkLowerSaddle = WithLp.toLp 2 ![0, 1 - Real.sqrt 3 / 2] := by rfl

@[simp, grind =] theorem benchmarkLowerSaddle_zero : benchmarkLowerSaddle 0 = 0 := by rfl
@[simp, grind =]
theorem benchmarkLowerSaddle_one : benchmarkLowerSaddle 1 = 1 - Real.sqrt 3 / 2 := by rfl

/-- Central critical point `(0, 1)` on the symmetry axis `x = 0` of `benchmarkPotential`. -/
noncomputable def benchmarkUpperSaddle : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- Definitional formula for `benchmarkUpperSaddle`. -/
theorem benchmarkUpperSaddle_def : benchmarkUpperSaddle = WithLp.toLp 2 ![0, 1] := by rfl

@[simp, grind =] theorem benchmarkUpperSaddle_zero : benchmarkUpperSaddle 0 = 0 := by rfl
@[simp, grind =] theorem benchmarkUpperSaddle_one : benchmarkUpperSaddle 1 = 1 := by rfl

/-- `benchmarkPotential` is `C^∞` smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_benchmarkPotential : ContDiff ℝ ∞ benchmarkPotential := by
  have hx : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := contDiff_coord 0
  have hy : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := contDiff_coord 1
  have hu : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 ^ 2 / 2 + (p 1 - 1) / 2) :=
    ((hx.pow 2).div_const 2).add ((hy.sub contDiff_const).div_const 2)
  have hv : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ ((p 1 - 1) ^ 2 - 1) ^ 2 / 2) :=
    ((((hy.sub contDiff_const).pow 2).sub contDiff_const).pow 2).div_const 2
  exact (hu.pow 2).add hv

/-- Reflection symmetry `ψ(-x, y) = ψ(x, y)` of `benchmarkPotential` across the `y`-axis. -/
theorem benchmarkPotential_reflect_x (p : EuclideanSpace ℝ (Fin 2)) :
    benchmarkPotential (WithLp.toLp 2 ![-p 0, p 1]) = benchmarkPotential p := by
  simp [benchmarkPotential_def]

/-- `benchmarkPotential` is everywhere nonnegative on `EuclideanSpace ℝ (Fin 2)`. -/
theorem benchmarkPotential_nonneg (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ benchmarkPotential p := by
  rw [benchmarkPotential_def]; positivity

@[simp, grind =]
theorem benchmarkPotential_wellB : benchmarkPotential benchmarkWellB = 0 := by
  norm_num [benchmarkPotential_def, benchmarkWellB_def]

@[simp, grind =]
theorem benchmarkPotential_wellC : benchmarkPotential benchmarkWellC = 0 := by
  norm_num [benchmarkPotential_def, benchmarkWellC_def]

/-- Exact characterization of the zero locus (and global minima) of `benchmarkPotential`:
`ψ(p) = 0` if and only if `p = (-1, 0)` or `p = (1, 0)`. -/
theorem benchmarkPotential_eq_zero_iff (p : EuclideanSpace ℝ (Fin 2)) :
    benchmarkPotential p = 0 ↔ p = benchmarkWellB ∨ p = benchmarkWellC := by
  constructor
  · intro h
    rw [benchmarkPotential_def] at h
    have h1 : 0 ≤ (p 0 ^ 2 / 2 + (p 1 - 1) / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ((p 1 - 1) ^ 2 - 1) ^ 2 / 2 := by positivity
    have hu : p 0 ^ 2 / 2 + (p 1 - 1) / 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv : (p 1 - 1) ^ 2 - 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv' : p 1 * (p 1 - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hv' with hy0 | hy2
    · rcases sq_eq_one_iff.mp (by linarith : p 0 ^ 2 = 1) with hx1 | hxm1
      · exact Or.inr (euclid2_eq_iff.mpr ⟨hx1, hy0⟩)
      · exact Or.inl (euclid2_eq_iff.mpr ⟨hxm1, hy0⟩)
    · have hxnonneg : 0 ≤ p 0 ^ 2 := sq_nonneg _
      linarith
  · rintro (rfl | rfl)
    · exact benchmarkPotential_wellB
    · exact benchmarkPotential_wellC

/-- `benchmarkWellB = (-1, 0)` is a global minimum of `benchmarkPotential` on all of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isMinOn_benchmarkPotential_wellB :
    IsMinOn benchmarkPotential Set.univ benchmarkWellB := by
  intro p _; rw [benchmarkPotential_wellB]; exact benchmarkPotential_nonneg p

/-- `benchmarkWellC = (1, 0)` is a global minimum of `benchmarkPotential` on all of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isMinOn_benchmarkPotential_wellC :
    IsMinOn benchmarkPotential Set.univ benchmarkWellC := by
  intro p _; rw [benchmarkPotential_wellC]; exact benchmarkPotential_nonneg p

/-- Exact `HasGradientAt` formula for `benchmarkPotential` at any point `p`:
`∇ψ(x, y) = (x (x² + y - 1), x² / 2 + (y - 1) / 2 + 2 (y - 1) ((y - 1)² - 1))`. -/
theorem hasGradientAt_benchmarkPotential (p : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt benchmarkPotential
      (WithLp.toLp 2
        ![p 0 * (p 0 ^ 2 + p 1 - 1),
          p 0 ^ 2 / 2 + (p 1 - 1) / 2 + 2 * (p 1 - 1) * ((p 1 - 1) ^ 2 - 1)]) p := by
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hx : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) proj0 p := hasFDerivAt_coord 0 p
  have hy : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) proj1 p := hasFDerivAt_coord 1 p
  have hy1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 - 1) proj1 p := by
    simpa using hy.sub_const (1 : ℝ)
  have hx2_1d : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (p 0) (p 0) := by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * p 0) (p 0) :=
      (hasDerivAt_pow 2 (p 0)).congr_deriv (by ring)
    simpa only [div_eq_mul_inv] using (hp.mul_const (2 : ℝ)⁻¹).congr_deriv (by ring)
  have hy1_1d : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) (p 1 - 1) := by
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 (p 1 - 1) := hasDerivAt_id (p 1 - 1)
    simpa only [div_eq_mul_inv] using (hid.mul_const (2 : ℝ)⁻¹).congr_deriv (by ring)
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 / 2) (p 0 • proj0) p := by
    change HasFDerivAt ((fun t : ℝ ↦ t ^ 2 / 2) ∘ fun q ↦ q 0) _ p
    exact hx2_1d.comp_hasFDerivAt p hx
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 1 - 1) / 2)
      ((1 / 2 : ℝ) • proj1) p := by
    change HasFDerivAt ((fun t : ℝ ↦ t / 2) ∘ fun q ↦ q 1 - 1) _ p
    exact hy1_1d.comp_hasFDerivAt p hy1
  have hu : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 / 2 + (q 1 - 1) / 2)
      (p 0 • proj0 + (1 / 2 : ℝ) • proj1) p :=
    HasFDerivAt.add (f := fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 / 2)
      (g := fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 1 - 1) / 2) h1 h2
  have hu2_1d : HasDerivAt (fun t : ℝ ↦ t ^ 2)
      (2 * (p 0 ^ 2 / 2 + (p 1 - 1) / 2)) (p 0 ^ 2 / 2 + (p 1 - 1) / 2) :=
    (hasDerivAt_pow 2 (p 0 ^ 2 / 2 + (p 1 - 1) / 2)).congr_deriv (by ring)
  have hterm1 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 ^ 2 / 2 + (q 1 - 1) / 2) ^ 2)
      ((2 * (p 0 ^ 2 / 2 + (p 1 - 1) / 2)) • (p 0 • proj0 + (1 / 2 : ℝ) • proj1)) p := by
    change HasFDerivAt ((fun t : ℝ ↦ t ^ 2) ∘ fun q ↦ q 0 ^ 2 / 2 + (q 1 - 1) / 2) _ p
    exact hu2_1d.comp_hasFDerivAt p hu
  have hv_1d : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2 / 2)
      (2 * (p 1 - 1) * ((p 1 - 1) ^ 2 - 1)) (p 1 - 1) := by
    have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * (p 1 - 1)) (p 1 - 1) :=
      ((hasDerivAt_pow 2 (p 1 - 1)).congr_deriv (by ring)).sub_const 1
    have hp_out : HasDerivAt (fun s : ℝ ↦ s ^ 2)
        (2 * ((p 1 - 1) ^ 2 - 1)) ((p 1 - 1) ^ 2 - 1) :=
      (hasDerivAt_pow 2 ((p 1 - 1) ^ 2 - 1)).congr_deriv (by ring)
    have ht4 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2)
        (2 * ((p 1 - 1) ^ 2 - 1) * (2 * (p 1 - 1))) (p 1 - 1) := by
      change HasDerivAt ((fun s : ℝ ↦ s ^ 2) ∘ fun t ↦ t ^ 2 - 1) _ (p 1 - 1)
      exact hp_out.comp (p 1 - 1) ht2
    simpa only [div_eq_mul_inv] using (ht4.mul_const (2 : ℝ)⁻¹).congr_deriv (by ring)
  have hterm2 : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ ((q 1 - 1) ^ 2 - 1) ^ 2 / 2)
      ((2 * (p 1 - 1) * ((p 1 - 1) ^ 2 - 1)) • proj1) p := by
    change HasFDerivAt ((fun t : ℝ ↦ (t ^ 2 - 1) ^ 2 / 2) ∘ fun q ↦ q 1 - 1) _ p
    exact hv_1d.comp_hasFDerivAt p hy1
  apply hasGradientAt_of_hasFDerivAt_two
  rw [show benchmarkPotential = fun q : EuclideanSpace ℝ (Fin 2) ↦
    (q 0 ^ 2 / 2 + (q 1 - 1) / 2) ^ 2 + ((q 1 - 1) ^ 2 - 1) ^ 2 / 2 from rfl]
  refine (HasFDerivAt.add
    (f := fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 ^ 2 / 2 + (q 1 - 1) / 2) ^ 2)
    (g := fun q : EuclideanSpace ℝ (Fin 2) ↦ ((q 1 - 1) ^ 2 - 1) ^ 2 / 2)
    hterm1 hterm2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, smul_eq_mul, proj0, proj1]
  change 2 * (p 0 ^ 2 / 2 + (p 1 - 1) / 2) * (p 0 * v 0 + 1 / 2 * v 1) +
      2 * (p 1 - 1) * ((p 1 - 1) ^ 2 - 1) * v 1 =
    p 0 * (p 0 ^ 2 + p 1 - 1) * v 0 +
      (p 0 ^ 2 / 2 + (p 1 - 1) / 2 + 2 * (p 1 - 1) * ((p 1 - 1) ^ 2 - 1)) * v 1
  ring

/-- Explicit coordinate formula for `gradient benchmarkPotential p`. -/
theorem gradient_benchmarkPotential (p : EuclideanSpace ℝ (Fin 2)) :
    gradient benchmarkPotential p =
      WithLp.toLp 2
        ![p 0 * (p 0 ^ 2 + p 1 - 1),
          p 0 ^ 2 / 2 + (p 1 - 1) / 2 + 2 * (p 1 - 1) * ((p 1 - 1) ^ 2 - 1)] :=
  (hasGradientAt_benchmarkPotential p).gradient

/-- Complete five-point critical-point classification for `benchmarkPotential`:
`∇ψ(p) = 0` if and only if `p` is one of the two global wells `(-1, 0)` and `(1, 0)`, the exact
upper well `(0, 1 + √3 / 2)`, the lower saddle `(0, 1 - √3 / 2)`, or the central critical point
`(0, 1)`. -/
theorem gradient_benchmarkPotential_eq_zero_iff (p : EuclideanSpace ℝ (Fin 2)) :
    gradient benchmarkPotential p = 0 ↔
      p = benchmarkWellB ∨ p = benchmarkWellC ∨ p = benchmarkExactWellA ∨
        p = benchmarkLowerSaddle ∨ p = benchmarkUpperSaddle := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [gradient_benchmarkPotential, euclid2_eq_iff]
  change p 0 * (p 0 ^ 2 + p 1 - 1) = 0 ∧
      p 0 ^ 2 / 2 + (p 1 - 1) / 2 + 2 * (p 1 - 1) * ((p 1 - 1) ^ 2 - 1) = 0 ↔ _
  constructor
  · rintro ⟨hg0, hg1⟩
    rcases mul_eq_zero.mp hg0 with hx0 | hparab
    · have hcubic : (p 1 - 1) * (4 * (p 1 - 1) ^ 2 - 3) = 0 := by nlinarith [hx0, hg1]
      rcases mul_eq_zero.mp hcubic with hy1 | hquad
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (euclid2_eq_iff.mpr ⟨hx0, by rw [benchmarkUpperSaddle_one]; linarith⟩))))
      · have hdiff : (p 1 - 1 - Real.sqrt 3 / 2) * (p 1 - 1 + Real.sqrt 3 / 2) = 0 := by
          nlinarith [hquad, hsq3]
        rcases mul_eq_zero.mp hdiff with hplus | hminus
        · exact Or.inr (Or.inr (Or.inl
            (euclid2_eq_iff.mpr ⟨hx0, by rw [benchmarkExactWellA_one]; linarith⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (euclid2_eq_iff.mpr ⟨hx0, by rw [benchmarkLowerSaddle_one]; linarith⟩))))
    · have hu : p 0 ^ 2 / 2 + (p 1 - 1) / 2 = 0 := by linarith
      have hv_prod : (p 1 - 1) * ((p 1 - 1) ^ 2 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hv_prod with hy1 | hv2
      · have hx0 : p 0 = 0 := sq_eq_zero_iff.mp (by linarith : p 0 ^ 2 = 0)
        exact Or.inr (Or.inr (Or.inr (Or.inr
          (euclid2_eq_iff.mpr ⟨hx0, by rw [benchmarkUpperSaddle_one]; linarith⟩))))
      · rcases mul_eq_zero.mp (by linarith : p 1 * (p 1 - 2) = 0) with hy0 | hy2
        · rcases sq_eq_one_iff.mp (by linarith : p 0 ^ 2 = 1) with hx1 | hxm1
          · exact Or.inr (Or.inl (euclid2_eq_iff.mpr ⟨hx1, hy0⟩))
          · exact Or.inl (euclid2_eq_iff.mpr ⟨hxm1, hy0⟩)
        · have hxnonneg : 0 ≤ p 0 ^ 2 := sq_nonneg _
          linarith
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · norm_num [benchmarkWellB_def]
    · norm_num [benchmarkWellC_def]
    · simp only [benchmarkExactWellA_zero, benchmarkExactWellA_one, zero_mul, true_and]
      have hsub : 1 + Real.sqrt 3 / 2 - 1 = Real.sqrt 3 / 2 := by ring
      have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by nlinarith [hsq3]
      rw [hsub, hsq]; ring
    · simp only [benchmarkLowerSaddle_zero, benchmarkLowerSaddle_one, zero_mul, true_and]
      have hsub : 1 - Real.sqrt 3 / 2 - 1 = -Real.sqrt 3 / 2 := by ring
      have hsq : (-Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by nlinarith [hsq3]
      rw [hsub, hsq]; ring
    · norm_num [benchmarkUpperSaddle_def]

/-- Potential value at the nominal rounded upper-well coordinate `benchmarkNominalA = (0, 2)`. -/
@[simp, grind =]
theorem benchmarkPotential_nominalA : benchmarkPotential benchmarkNominalA = 1 / 4 := by
  norm_num [benchmarkPotential_def, benchmarkNominalA_def]

/-- Potential value at the exact upper well `benchmarkExactWellA = (0, 1 + √3 / 2)`. -/
@[simp, grind =]
theorem benchmarkPotential_exactWellA : benchmarkPotential benchmarkExactWellA = 7 / 32 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [benchmarkPotential_def, benchmarkExactWellA_zero, benchmarkExactWellA_one]
  have hsub : 1 + Real.sqrt 3 / 2 - 1 = Real.sqrt 3 / 2 := by ring
  rw [hsub]; nlinarith [hsq3]

/-- Potential value at the lower saddle `benchmarkLowerSaddle = (0, 1 - √3 / 2)`. -/
@[simp, grind =]
theorem benchmarkPotential_lowerSaddle : benchmarkPotential benchmarkLowerSaddle = 7 / 32 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [benchmarkPotential_def, benchmarkLowerSaddle_zero, benchmarkLowerSaddle_one]
  have hsub : 1 - Real.sqrt 3 / 2 - 1 = -Real.sqrt 3 / 2 := by ring
  rw [hsub]; nlinarith [hsq3]

/-- Potential value at the central critical point `benchmarkUpperSaddle = (0, 1)`. -/
@[simp, grind =]
theorem benchmarkPotential_upperSaddle : benchmarkPotential benchmarkUpperSaddle = 1 / 2 := by
  norm_num [benchmarkPotential_def, benchmarkUpperSaddle_def]

/-- The exact upper well `(0, 1 + √3 / 2)` has strictly lower energy (`7 / 32`) than the rounded
nominal point `(0, 2)` (`1 / 4 = 8 / 32`). -/
theorem benchmarkPotential_exactWellA_lt_nominalA :
    benchmarkPotential benchmarkExactWellA < benchmarkPotential benchmarkNominalA := by
  rw [benchmarkPotential_exactWellA, benchmarkPotential_nominalA]; norm_num

/-- Exact gradient `(0, 1 / 2)` of `benchmarkPotential` at the nominal point `(0, 2)`. -/
@[simp, grind =]
theorem gradient_benchmarkPotential_nominalA :
    gradient benchmarkPotential benchmarkNominalA = WithLp.toLp 2 ![0, 1 / 2] := by
  rw [gradient_benchmarkPotential, euclid2_eq_iff]; norm_num [benchmarkNominalA_def]

/-- The gradient of `benchmarkPotential` is nonzero at the rounded coordinate `(0, 2)`. -/
theorem gradient_benchmarkPotential_nominalA_ne_zero :
    gradient benchmarkPotential benchmarkNominalA ≠ 0 := by
  rw [gradient_benchmarkPotential_nominalA, Ne, euclid2_eq_iff]; norm_num

private lemma gradient_eq_zero_of_isLocalMin {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : EuclideanSpace ℝ (Fin d)} (hmin : IsLocalMin f p) :
    gradient f p = 0 := by
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

/-- The nominal coordinate `benchmarkNominalA = (0, 2)` is not a local minimum of
`benchmarkPotential`. -/
theorem not_isLocalMin_benchmarkPotential_nominalA :
    ¬ IsLocalMin benchmarkPotential benchmarkNominalA :=
  fun hmin ↦ gradient_benchmarkPotential_nominalA_ne_zero (gradient_eq_zero_of_isLocalMin hmin)

private lemma benchmarkPotential_sub_seven_thirtySeconds (p : EuclideanSpace ℝ (Fin 2)) :
    benchmarkPotential p - 7 / 32 =
      p 0 ^ 4 / 4 + p 0 ^ 2 * (p 1 - 1) / 2 + ((p 1 - 1) ^ 2 - 3 / 4) ^ 2 / 2 := by
  rw [benchmarkPotential_def]; ring

/-- `benchmarkExactWellA = (0, 1 + √3 / 2)` is a local minimum of `benchmarkPotential`. -/
theorem isLocalMin_benchmarkPotential_exactWellA :
    IsLocalMin benchmarkPotential benchmarkExactWellA := by
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) | 1 < p 1} :=
    isOpen_lt continuous_const (contDiff_coord 1 (n := 1)).continuous
  have hmem : benchmarkExactWellA ∈ {p : EuclideanSpace ℝ (Fin 2) | 1 < p 1} := by
    change 1 < benchmarkExactWellA 1; rw [benchmarkExactWellA_one]; linarith
  filter_upwards [hopen.mem_nhds hmem] with p (hp : 1 < p 1)
  rw [benchmarkPotential_exactWellA]
  have hsub := benchmarkPotential_sub_seven_thirtySeconds p
  have h1 : 0 ≤ p 0 ^ 4 / 4 := by positivity
  have h2 : 0 ≤ p 0 ^ 2 * (p 1 - 1) / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  have h3 : 0 ≤ ((p 1 - 1) ^ 2 - 3 / 4) ^ 2 / 2 := by positivity
  linarith

/-- `benchmarkLowerSaddle = (0, 1 - √3 / 2)` is not a local minimum of `benchmarkPotential`:
horizontal perturbations `(δ, 1 - √3 / 2)` strictly lower the potential for small `δ ≠ 0`. -/
theorem not_isLocalMin_benchmarkPotential_lowerSaddle :
    ¬ IsLocalMin benchmarkPotential benchmarkLowerSaddle := by
  intro hmin
  rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem] at hmin
  obtain ⟨U, hU, hle⟩ := hmin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by nlinarith [hsq3, Real.sqrt_nonneg 3]
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![δ, 1 - Real.sqrt 3 / 2]
  have hdist : dist q benchmarkLowerSaddle < ε := by
    have hdiff : q - benchmarkLowerSaddle = WithLp.toLp 2 ![δ, 0] := by
      rw [euclid2_eq_iff]; simp [q, benchmarkLowerSaddle_def]
    rw [dist_eq_norm, hdiff, EuclideanSpace.norm_eq]
    simpa [Fin.sum_univ_two, Real.sqrt_sq hδ_pos.le] using hδ_lt_ε
  have hq_ge := hle q (hball hdist)
  rw [benchmarkPotential_lowerSaddle] at hq_ge
  have hsub := benchmarkPotential_sub_seven_thirtySeconds q
  have hq0 : q 0 = δ := rfl
  have hq1 : q 1 - 1 = -Real.sqrt 3 / 2 := by change 1 - Real.sqrt 3 / 2 - 1 = _; ring
  have hsq3' : (-Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by nlinarith [hsq3]
  rw [hq0, hq1, hsq3'] at hsub
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  have hδ2_le : δ ^ 2 ≤ 1 / 4 := by nlinarith [hδ_pos, hδ_le_half]
  have hneg : δ ^ 4 / 4 + δ ^ 2 * (-Real.sqrt 3 / 2) / 2 < 0 := by
    rw [show δ ^ 4 / 4 + δ ^ 2 * (-Real.sqrt 3 / 2) / 2 =
      δ ^ 2 * (δ ^ 2 / 4 - Real.sqrt 3 / 4) by ring]
    exact mul_neg_of_pos_of_neg hδ2_pos (by linarith)
  linarith

/-- `benchmarkUpperSaddle = (0, 1)` is not a local minimum of `benchmarkPotential`: vertical
perturbations `(0, 1 + δ)` strictly lower the potential for small `δ ≠ 0`. -/
theorem not_isLocalMin_benchmarkPotential_upperSaddle :
    ¬ IsLocalMin benchmarkPotential benchmarkUpperSaddle := by
  intro hmin
  rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem] at hmin
  obtain ⟨U, hU, hle⟩ := hmin
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 + δ]
  have hdist : dist q benchmarkUpperSaddle < ε := by
    have hdiff : q - benchmarkUpperSaddle = WithLp.toLp 2 ![0, δ] := by
      rw [euclid2_eq_iff]; simp [q, benchmarkUpperSaddle_def]
    rw [dist_eq_norm, hdiff, EuclideanSpace.norm_eq]
    simpa [Fin.sum_univ_two, Real.sqrt_sq hδ_pos.le] using hδ_lt_ε
  have hq_ge := hle q (hball hdist)
  rw [benchmarkPotential_upperSaddle] at hq_ge
  have hq_val : benchmarkPotential q = 1 / 2 + δ ^ 2 * (2 * δ ^ 2 - 3) / 4 := by
    simp only [benchmarkPotential_def, q]
    change (0 ^ 2 / 2 + (1 + δ - 1) / 2) ^ 2 + ((1 + δ - 1) ^ 2 - 1) ^ 2 / 2 = _; ring
  rw [hq_val] at hq_ge
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  have hδ2_le : δ ^ 2 ≤ 1 := by nlinarith [hδ_pos, hδ_le_one]
  have hneg : δ ^ 2 * (2 * δ ^ 2 - 3) / 4 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ2_pos (by linarith)) (by norm_num)
  linarith

/-- Complete three-well classification of the local minima of `benchmarkPotential`:
`p` is a local minimum of `benchmarkPotential` if and only if `p` is one of the three wells
`benchmarkExactWellA = (0, 1 + √3 / 2)`, `benchmarkWellB = (-1, 0)`, or
`benchmarkWellC = (1, 0)`. -/
theorem isLocalMin_benchmarkPotential_iff (p : EuclideanSpace ℝ (Fin 2)) :
    IsLocalMin benchmarkPotential p ↔
      p = benchmarkExactWellA ∨ p = benchmarkWellB ∨ p = benchmarkWellC := by
  constructor
  · intro hmin
    rcases (gradient_benchmarkPotential_eq_zero_iff p).mp
      (gradient_eq_zero_of_isLocalMin hmin) with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact absurd hmin not_isLocalMin_benchmarkPotential_lowerSaddle
    · exact absurd hmin not_isLocalMin_benchmarkPotential_upperSaddle
  · rintro (rfl | rfl | rfl)
    · exact isLocalMin_benchmarkPotential_exactWellA
    · exact isMinOn_benchmarkPotential_wellB.isLocalMin Filter.univ_mem
    · exact isMinOn_benchmarkPotential_wellC.isLocalMin Filter.univ_mem

end BenchmarkLandscape

/-! ### 2. Waddington Landscape Potential -/

section WaddingtonPotential

variable {d : ℕ}

/-- Waddington potential landscape `ψ(x) = -ln ρ_ss(x)` constructed from a stationary probability
density `ρ_ss` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def waddingtonPotential (ρ_ss : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -Real.log (ρ_ss x)

/-- Definitional formula for `waddingtonPotential`. -/
theorem waddingtonPotential_def (ρ_ss : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    waddingtonPotential ρ_ss x = -Real.log (ρ_ss x) := by rfl

@[simp, grind =]
theorem waddingtonPotential_apply (ρ_ss : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    waddingtonPotential ρ_ss x = -Real.log (ρ_ss x) := by rfl

/-- Smoothness of `waddingtonPotential ρ_ss` on `{x | 0 < ρ_ss x}` whenever `ρ_ss` is `C^n` on its
strictly positive locus. -/
theorem contDiffOn_waddingtonPotential {n : WithTop ℕ∞} {ρ_ss : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiffOn ℝ n ρ_ss {x | 0 < ρ_ss x}) :
    ContDiffOn ℝ n (waddingtonPotential ρ_ss) {x | 0 < ρ_ss x} :=
  (hρ.log fun _ hx ↦ hx.ne').neg

/-- Exact `HasGradientAt` formula `∇(-ln ρ_ss)(x) = -(1 / ρ_ss(x)) • ∇ρ_ss(x)` at any point where
`ρ_ss` is differentiable and strictly positive. -/
theorem hasGradientAt_waddingtonPotential {ρ_ss : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hdiff : DifferentiableAt ℝ ρ_ss x) (hpos : 0 < ρ_ss x) :
    HasGradientAt (waddingtonPotential ρ_ss) (-(1 / ρ_ss x) • gradient ρ_ss x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (waddingtonPotential ρ_ss) (-((ρ_ss x)⁻¹ • fderiv ℝ ρ_ss x)) x := by
    change HasFDerivAt (fun y ↦ -Real.log (ρ_ss y)) _ x
    exact (hdiff.hasFDerivAt.log hpos.ne').neg
  refine hf.congr_fderiv ?_
  ext v
  simp only [one_div, InnerProductSpace.toDual_apply_apply, map_smul, neg_apply, smul_apply,
    inner_gradient_left, smul_eq_mul, neg_mul]

/-- Gradient identity `∇(waddingtonPotential ρ_ss)(x) = -(1 / ρ_ss(x)) • ∇ρ_ss(x)` when `ρ_ss` is
differentiable and strictly positive at `x`. -/
theorem gradient_waddingtonPotential {ρ_ss : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hdiff : DifferentiableAt ℝ ρ_ss x) (hpos : 0 < ρ_ss x) :
    gradient (waddingtonPotential ρ_ss) x = -(1 / ρ_ss x) • gradient ρ_ss x :=
  (hasGradientAt_waddingtonPotential hdiff hpos).gradient

/-- Gibbs ground-truth identity: for a normalized Boltzmann--Gibbs stationary distribution
`ρ_ss(y) = exp(-ψ(y)) / Z` with partition constant `0 < Z`, the Waddington landscape recovers `ψ`
up to the additive constant `ln Z`. -/
theorem waddingtonPotential_gibbs (ψ : EuclideanSpace ℝ (Fin d) → ℝ) {Z : ℝ} (hZ : 0 < Z)
    (x : EuclideanSpace ℝ (Fin d)) :
    waddingtonPotential (fun y ↦ Real.exp (-ψ y) / Z) x = ψ x + Real.log Z := by
  rw [waddingtonPotential_def, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring

end WaddingtonPotential

end Papers.arxiv_2607_07919
