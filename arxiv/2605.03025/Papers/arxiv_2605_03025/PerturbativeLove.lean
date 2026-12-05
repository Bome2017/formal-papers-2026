module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Perturbative Static Axial Love Numbers of the Scalar-Flat Wormhole

Formalizes Section 4 of `main.tex` (`arXiv:2605.03025v2`): `O(p)`
expansion of the static axial fluid master equations on the Dadhich background, the `l = 2`
background mode and sources, Taylor bounds on `r ≥ 4 * M` and `atTop`, closed-form Case 1 and
Case 2 solutions, throat derivative regularity iff criteria at `r → (2 * M)+`, the `l = 2`
magnetic tidal Love number, black-hole-like throat vanishing, and vanishing of the `r⁻²` term
at `O(p)`.

## Main declarations

- `diffOpOApply`, `diffOpO`, `diffOpO_eq_diffOpOApply`, `sourceS`, `sourceSTilde`
- `masterFluidLHS1`, `masterFluidLHS2`, `dadhichG`, `dadhichPr`, `dadhichPt`,
  `masterFluidLHS1_at_zero`, `hasDerivAt_masterFluidLHS1_zero`, `masterFluidLHS2_at_zero`,
  `hasDerivAt_masterFluidLHS2_zero`, `order_one_eq_sourceS_of_masterFluidLHS1`,
  `order_one_eq_sourceSTilde_of_masterFluidLHS2`
- `h00Mode`, `diffOpO_h00Mode`, `sourceS_h00Mode`, `sourceSTilde_h00Mode`
- `sourceSApprox`, `sourceSTildeApprox1`, `sourceSTildeApprox3`, `sourceS_approx_bound`,
  `sourceS_approx_isBigO`, `sourceSTilde_approx1_bound`, `sourceSTilde_approx1_isBigO`,
  `sourceSTilde_approx3_bound`, `sourceSTilde_approx3_isBigO`
- `h01Case1`, `diffOpO_h01Case1`, `throat_regularity_h01Case1_iff`, `h0TotalCase1Poly`,
  `h0TotalCase1_asymptotic`, `vanishing_love_case1`, `vanishing_love_case1_of_throat_regular`,
  `h0TotalCase1Poly_throat`, `h0TotalCase1Poly_throat_eq_zero_iff`
- `h01Case2Order1`, `diffOpO_h01Case2Order1`, `throat_regularity_h01Case2Order1_iff`,
  `h0TotalCase2Order1Poly`, `h0TotalCase2Order1_asymptotic`, `vanishing_love_case2_order1`,
  `vanishing_love_case2_order1_of_throat_regular`, `h0TotalCase2Order1Poly_throat`,
  `h0TotalCase2Order1Poly_throat_eq_zero_iff`
- `h01Case2Order3`, `diffOpO_h01Case2Order3`, `throat_regularity_h01Case2Order3_iff`,
  `h0TotalCase2Order3Poly`, `h0TotalCase2Order3_asymptotic`, `vanishing_love_case2_order3`,
  `vanishing_love_case2_order3_of_throat_regular`
- `magneticTLN2`, `magneticTLN2_def`, `magneticTLN2_eq_zero_of_spin_zero`

## Source correspondence

`main.tex` (`arXiv:2605.03025v2`): Section 4 (`\label{sec-4}`,
lines 187–298), `\label{h0-expansion}` through `\label{h0-large-2}`, using Dadhich background
`\label{wormhole metric ansatz}` (`main.tex:87`) and `\label{TEM}` (`main.tex:105-108`), and
master equations `\label{master-Love}` (`main.tex:173-176`) and `\label{master-Love-2}`
(`main.tex:179-182`).

## Source notes

At `main.tex:278-283` of `arXiv:2605.03025v2`, Case 2 `h₀₁` places `c₁` inside
`log (1 - 2 * M / r)` rather than multiplying the homogeneous mode `r³ (1 - 2 * M / r)`, and
the solution matches only the `O(r⁻¹)` truncation `sourceSTildeApprox1`. Both repaired
`h01Case2Order1` and `O(r⁻³)` `h01Case2Order3` are formalized here.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Filter Asymptotics
open scoped Asymptotics ContDiff Topology

/-! ### 1. Differential Operator and Perturbative Sources (`main.tex:198-204, 273-275`) -/

/-- Value of the static axial differential operator `O` with supplied `h''`
(`\label{Operator-O}`, `main.tex:198-200`). -/
def diffOpOApply (M : ℝ) (l : ℕ) (h h'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 - 2 * M / r) * h'' r + (4 * M / r ^ 3 - (l : ℝ) * ((l : ℝ) + 1) / r ^ 2) * h r

/-- Unfolding lemma for `diffOpOApply`. -/
theorem diffOpOApply_def (M : ℝ) (l : ℕ) (h h'' : ℝ → ℝ) (r : ℝ) :
    diffOpOApply M l h h'' r =
      (1 - 2 * M / r) * h'' r + (4 * M / r ^ 3 - (l : ℝ) * ((l : ℝ) + 1) / r ^ 2) * h r := by rfl

/-- Static axial radial differential operator `O[h](r)`
(`\label{Operator-O}`, `main.tex:198-200`). -/
def diffOpO (M : ℝ) (l : ℕ) (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 - 2 * M / r) * deriv (deriv h) r +
    (4 * M / r ^ 3 - (l : ℝ) * ((l : ℝ) + 1) / r ^ 2) * h r

/-- Unfolding lemma for `diffOpO`. -/
theorem diffOpO_def (M : ℝ) (l : ℕ) (h : ℝ → ℝ) (r : ℝ) :
    diffOpO M l h r = (1 - 2 * M / r) * deriv (deriv h) r +
      (4 * M / r ^ 3 - (l : ℝ) * ((l : ℝ) + 1) / r ^ 2) * h r := by rfl

/-- `diffOpO` equals `diffOpOApply` applied to `deriv (deriv h)`. -/
theorem diffOpO_eq_diffOpOApply (M : ℝ) (l : ℕ) (h : ℝ → ℝ) (r : ℝ) :
    diffOpO M l h r = diffOpOApply M l h (deriv (deriv h)) r := by rfl

/-- Inhomogeneous `O(p)` source `S[r]` for the `u^μ` fluid master equation
(`\label{linear-source}`, `main.tex:202-204`). -/
def sourceS (M : ℝ) (h0 h0' : ℝ → ℝ) (r : ℝ) : ℝ :=
  M / (r ^ 3 * Real.sqrt (1 - 2 * M / r)) * (4 * h0 r - r * h0' r)

/-- Unfolding lemma for `sourceS`. -/
theorem sourceS_def (M : ℝ) (h0 h0' : ℝ → ℝ) (r : ℝ) :
    sourceS M h0 h0' r = M / (r ^ 3 * Real.sqrt (1 - 2 * M / r)) * (4 * h0 r - r * h0' r) := by rfl

/-- Inhomogeneous `O(p)` source `S̃[r]` for the hypersurface-orthogonal `u_μ` equation
(`\label{linear-source-2}`, `main.tex:273-275`). -/
def sourceSTilde (M : ℝ) (h0 h0' : ℝ → ℝ) (r : ℝ) : ℝ :=
  M / (r ^ 3 * Real.sqrt (1 - 2 * M / r)) * (2 * h0 r - r * h0' r)

/-- Unfolding lemma for `sourceSTilde`. -/
theorem sourceSTilde_def (M : ℝ) (h0 h0' : ℝ → ℝ) (r : ℝ) :
    sourceSTilde M h0 h0' r =
      M / (r ^ 3 * Real.sqrt (1 - 2 * M / r)) * (2 * h0 r - r * h0' r) := by rfl

/-! ### 2. O(p) Expansion of the Master Equations (`main.tex:173-182, 194-211, 268-270`) -/

/-- LHS of the static axial perturbation master equation (`\label{master-Love}`,
`main.tex:173-176`) for `u^μ` fluid. -/
def masterFluidLHS1 (g ρ pr pt : ℝ → ℝ) (l : ℕ) (h0 h0' h0'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  g r * h0'' r - 4 * Real.pi * r * (ρ r + pr r) * h0' r -
    h0 r * ((((l : ℝ) + 2) * ((l : ℝ) - 1)) / r ^ 2 +
      8 * Real.pi * (ρ r - pr r + 2 * pt r) + 2 * g r / r ^ 2)

/-- Unfolding lemma for `masterFluidLHS1`. -/
theorem masterFluidLHS1_def (g ρ pr pt : ℝ → ℝ) (l : ℕ) (h0 h0' h0'' : ℝ → ℝ) (r : ℝ) :
    masterFluidLHS1 g ρ pr pt l h0 h0' h0'' r =
      g r * h0'' r - 4 * Real.pi * r * (ρ r + pr r) * h0' r -
        h0 r * ((((l : ℝ) + 2) * ((l : ℝ) - 1)) / r ^ 2 +
          8 * Real.pi * (ρ r - pr r + 2 * pt r) + 2 * g r / r ^ 2) := by rfl

/-- LHS of the static axial perturbation master equation (`\label{master-Love-2}`,
`main.tex:179-182`) for `u_μ` fluid. -/
def masterFluidLHS2 (g ρ pr : ℝ → ℝ) (l : ℕ) (h0 h0' h0'' : ℝ → ℝ) (r : ℝ) : ℝ :=
  g r * h0'' r - 4 * Real.pi * r * (ρ r + pr r) * h0' r -
    h0 r * ((((l : ℝ) + 2) * ((l : ℝ) - 1)) / r ^ 2 -
      8 * Real.pi * (ρ r + pr r) + 2 * g r / r ^ 2)

/-- Unfolding lemma for `masterFluidLHS2`. -/
theorem masterFluidLHS2_def (g ρ pr : ℝ → ℝ) (l : ℕ) (h0 h0' h0'' : ℝ → ℝ) (r : ℝ) :
    masterFluidLHS2 g ρ pr l h0 h0' h0'' r =
      g r * h0'' r - 4 * Real.pi * r * (ρ r + pr r) * h0' r -
        h0 r * ((((l : ℝ) + 2) * ((l : ℝ) - 1)) / r ^ 2 -
          8 * Real.pi * (ρ r + pr r) + 2 * g r / r ^ 2) := by rfl

/-- Dadhich wormhole inverse radial metric component `g(r) = 1 - 2M / r` (`main.tex:95`). -/
@[expose] def dadhichG (M r : ℝ) : ℝ := 1 - 2 * M / r

/-- Unfolding lemma for `dadhichG`. -/
theorem dadhichG_def (M r : ℝ) : dadhichG M r = 1 - 2 * M / r := by rfl

/-- Dadhich background radial pressure `p_r(r)` (`\label{TEM}`, `main.tex:106`). -/
def dadhichPr (M p r : ℝ) : ℝ :=
  -(2 * p * M) / (8 * Real.pi * r ^ 3 * (p + Real.sqrt (1 - 2 * M / r)))

/-- Unfolding lemma for `dadhichPr`. -/
theorem dadhichPr_def (M p r : ℝ) :
    dadhichPr M p r = -(2 * p * M) / (8 * Real.pi * r ^ 3 * (p + Real.sqrt (1 - 2 * M / r))) :=
  by rfl

/-- Dadhich background tangential pressure `p_t(r)` (`\label{TEM}`, `main.tex:107`). -/
def dadhichPt (M p r : ℝ) : ℝ :=
  p * M / (8 * Real.pi * r ^ 3 * (p + Real.sqrt (1 - 2 * M / r)))

/-- Unfolding lemma for `dadhichPt`. -/
theorem dadhichPt_def (M p r : ℝ) :
    dadhichPt M p r = p * M / (8 * Real.pi * r ^ 3 * (p + Real.sqrt (1 - 2 * M / r))) := by rfl

private lemma exterior_pos {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    0 < r ∧ 0 < 1 - 2 * M / r ∧ 0 < Real.sqrt (1 - 2 * M / r) := by
  have hr0 : 0 < r := by linarith
  have h1 : 0 < 1 - 2 * M / r := by rw [sub_pos, div_lt_one hr0]; exact hr
  exact ⟨hr0, h1, Real.sqrt_pos.mpr h1⟩

private lemma hasDerivAt_masterFluid_aux (c0 c1 a b : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun p : ℝ ↦ c0 + p * c1 + (p / (p + s)) * (a + p * b)) (c1 + a / s) 0 := by
  have hdiv : HasDerivAt (fun p : ℝ ↦ p / (p + s)) (1 / s) 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).fun_div ((hasDerivAt_id' (0 : ℝ)).add_const s)
      (by simpa using hs)
    convert h using 1
    field_simp [hs]; ring
  have hfl : HasDerivAt (fun p : ℝ ↦ a + p * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hlin : HasDerivAt (fun p : ℝ ↦ c0 + p * c1) c1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c1).const_add c0
  convert hlin.fun_add (hdiv.fun_mul hfl) using 1
  simp only [zero_div, zero_mul, add_zero]; ring

/-- At `p = 0`, `masterFluidLHS1` on the Dadhich background reduces to `diffOpOApply`
(`\label{linearzed-master}`, `main.tex:194-196`). -/
theorem masterFluidLHS1_at_zero (M : ℝ) (l : ℕ) (h00 h00'' h01 h01'' : ℝ → ℝ) (r : ℝ)
    (h00' h01' : ℝ → ℝ) :
    masterFluidLHS1 (dadhichG M) (fun _ ↦ 0) (dadhichPr M 0) (dadhichPt M 0) l
        (fun s ↦ h00 s + 0 * h01 s) (fun s ↦ h00' s + 0 * h01' s)
        (fun s ↦ h00'' s + 0 * h01'' s) r = diffOpOApply M l h00 h00'' r := by
  simp only [masterFluidLHS1_def, dadhichG_def, dadhichPr_def, dadhichPt_def, diffOpOApply_def,
    zero_mul, add_zero, mul_zero, zero_div, sub_zero, neg_zero, mul_sub, mul_one, sub_div,
    add_div]
  ring

/-- At `p = 0`, `masterFluidLHS2` on the Dadhich background reduces to `diffOpOApply`
(`\label{linear-master-2}`, `main.tex:268-270`). -/
theorem masterFluidLHS2_at_zero (M : ℝ) (l : ℕ) (h00 h00'' h01 h01'' : ℝ → ℝ) (r : ℝ)
    (h00' h01' : ℝ → ℝ) :
    masterFluidLHS2 (dadhichG M) (fun _ ↦ 0) (dadhichPr M 0) l
        (fun s ↦ h00 s + 0 * h01 s) (fun s ↦ h00' s + 0 * h01' s)
        (fun s ↦ h00'' s + 0 * h01'' s) r = diffOpOApply M l h00 h00'' r := by
  simp only [masterFluidLHS2_def, dadhichG_def, dadhichPr_def, diffOpOApply_def,
    zero_mul, add_zero, mul_zero, zero_div, sub_zero, neg_zero, mul_sub, mul_one, sub_div,
    add_div]
  ring

/-- First-order `p`-derivative of `masterFluidLHS1` at `p = 0` on `r > 2 * M > 0`, yielding
`O[h₀₁] - S[r]` (`\label{linearzed-master}`, `main.tex:194-211`). -/
theorem hasDerivAt_masterFluidLHS1_zero (M : ℝ) (l : ℕ) (h00 h00' h00'' h01 h01' h01'' : ℝ → ℝ)
    (r : ℝ) (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (fun p ↦ masterFluidLHS1 (dadhichG M) (fun _ ↦ 0) (dadhichPr M p) (dadhichPt M p) l
        (fun s ↦ h00 s + p * h01 s) (fun s ↦ h00' s + p * h01' s)
        (fun s ↦ h00'' s + p * h01'' s) r)
      (diffOpOApply M l h01 h01'' r - sourceS M h00 h00' r) 0 := by
  obtain ⟨hr0, _, hs_pos⟩ := exterior_pos hM hr
  have h := hasDerivAt_masterFluid_aux (diffOpOApply M l h00 h00'' r)
    (diffOpOApply M l h01 h01'' r) (M / r ^ 2 * h00' r - 4 * M / r ^ 3 * h00 r)
    (M / r ^ 2 * h01' r - 4 * M / r ^ 3 * h01 r) hs_pos.ne'
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  · simp only [sourceS_def]; field_simp [hr0.ne', hs_pos.ne']; ring
  · simp only [masterFluidLHS1_def, dadhichG_def, dadhichPr_def, dadhichPt_def, diffOpOApply_def]
    field_simp [hr0.ne', Real.pi_ne_zero]; ring

/-- First-order `p`-derivative of `masterFluidLHS2` at `p = 0` on `r > 2 * M > 0`, yielding
`O[h₀₁] - S̃[r]` (`\label{linear-master-2}`, `main.tex:268-270`). -/
theorem hasDerivAt_masterFluidLHS2_zero (M : ℝ) (l : ℕ) (h00 h00' h00'' h01 h01' h01'' : ℝ → ℝ)
    (r : ℝ) (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (fun p ↦ masterFluidLHS2 (dadhichG M) (fun _ ↦ 0) (dadhichPr M p) l
        (fun s ↦ h00 s + p * h01 s) (fun s ↦ h00' s + p * h01' s)
        (fun s ↦ h00'' s + p * h01'' s) r)
      (diffOpOApply M l h01 h01'' r - sourceSTilde M h00 h00' r) 0 := by
  obtain ⟨hr0, _, hs_pos⟩ := exterior_pos hM hr
  have h := hasDerivAt_masterFluid_aux (diffOpOApply M l h00 h00'' r)
    (diffOpOApply M l h01 h01'' r) (M / r ^ 2 * h00' r - 2 * M / r ^ 3 * h00 r)
    (M / r ^ 2 * h01' r - 2 * M / r ^ 3 * h01 r) hs_pos.ne'
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
  · simp only [sourceSTilde_def]; field_simp [hr0.ne', hs_pos.ne']; ring
  · simp only [masterFluidLHS2_def, dadhichG_def, dadhichPr_def, diffOpOApply_def]
    field_simp [hr0.ne', Real.pi_ne_zero]; ring

/-- If `masterFluidLHS1` vanishes at `p = 0` to `O(p)`, then `O[h₀₀] = 0` and `O[h₀₁] = S[r]`
(`\label{unper}`, `main.tex:207-211`). -/
theorem order_one_eq_sourceS_of_masterFluidLHS1 (M : ℝ) (l : ℕ)
    (h00 h00' h00'' h01 h01' h01'' : ℝ → ℝ) (r : ℝ) (hM : 0 < M) (hr : 2 * M < r)
    (hval : masterFluidLHS1 (dadhichG M) (fun _ ↦ 0) (dadhichPr M 0) (dadhichPt M 0) l
      (fun s ↦ h00 s + 0 * h01 s) (fun s ↦ h00' s + 0 * h01' s)
      (fun s ↦ h00'' s + 0 * h01'' s) r = 0)
    (hder : HasDerivAt (fun p ↦ masterFluidLHS1 (dadhichG M) (fun _ ↦ 0) (dadhichPr M p)
      (dadhichPt M p) l (fun s ↦ h00 s + p * h01 s) (fun s ↦ h00' s + p * h01' s)
      (fun s ↦ h00'' s + p * h01'' s) r) 0 0) :
    diffOpOApply M l h00 h00'' r = 0 ∧ diffOpOApply M l h01 h01'' r = sourceS M h00 h00' r :=
  ⟨masterFluidLHS1_at_zero M l h00 h00'' h01 h01'' r h00' h01' ▸ hval,
   sub_eq_zero.mp
     ((hasDerivAt_masterFluidLHS1_zero M l h00 h00' h00'' h01 h01' h01'' r hM hr).unique hder)⟩

/-- If `masterFluidLHS2` vanishes at `p = 0` to `O(p)`, then `O[h₀₀] = 0` and `O[h₀₁] = S̃[r]`
(`\label{linear-master-2}`, `main.tex:268-275`). -/
theorem order_one_eq_sourceSTilde_of_masterFluidLHS2 (M : ℝ) (l : ℕ)
    (h00 h00' h00'' h01 h01' h01'' : ℝ → ℝ) (r : ℝ) (hM : 0 < M) (hr : 2 * M < r)
    (hval : masterFluidLHS2 (dadhichG M) (fun _ ↦ 0) (dadhichPr M 0) l
      (fun s ↦ h00 s + 0 * h01 s) (fun s ↦ h00' s + 0 * h01' s)
      (fun s ↦ h00'' s + 0 * h01'' s) r = 0)
    (hder : HasDerivAt (fun p ↦ masterFluidLHS2 (dadhichG M) (fun _ ↦ 0) (dadhichPr M p) l
      (fun s ↦ h00 s + p * h01 s) (fun s ↦ h00' s + p * h01' s)
      (fun s ↦ h00'' s + p * h01'' s) r) 0 0) :
    diffOpOApply M l h00 h00'' r = 0 ∧
      diffOpOApply M l h01 h01'' r = sourceSTilde M h00 h00' r :=
  ⟨masterFluidLHS2_at_zero M l h00 h00'' h01 h01'' r h00' h01' ▸ hval,
   sub_eq_zero.mp
     ((hasDerivAt_masterFluidLHS2_zero M l h00 h00' h00'' h01 h01' h01'' r hM hr).unique hder)⟩

/-! ### 3. The `l = 2` Background Solution and Source Evaluations (`main.tex:215-217`) -/

/-- The throat-regular `l = 2` unperturbed solution `h₀₀(r) = A r³ (1 - 2M / r)`
(`\label{h00}`, `main.tex:215-217`). -/
def h00Mode (A M r : ℝ) : ℝ := A * r ^ 3 * (1 - 2 * M / r)

/-- Unfolding lemma for `h00Mode`. -/
theorem h00Mode_def (A M r : ℝ) : h00Mode A M r = A * r ^ 3 * (1 - 2 * M / r) := by rfl

/-- Polynomial form `h00Mode A M r = A r³ - 2 A M r²` valid for all `r : ℝ`. -/
theorem h00Mode_eq_poly (A M r : ℝ) : h00Mode A M r = A * r ^ 3 - 2 * A * M * r ^ 2 := by
  by_cases hr : r = 0
  · subst hr; simp [h00Mode_def]
  · simp only [h00Mode_def]; field_simp [hr]

/-- The background mode `h00Mode` vanishes at the wormhole throat `r = 2 * M`. -/
theorem h00Mode_at_throat (A M : ℝ) : h00Mode A M (2 * M) = 0 := by rw [h00Mode_eq_poly]; ring

/-- `h00Mode A M` is `C^∞` on `ℝ`. -/
theorem contDiff_h00Mode (A M : ℝ) : ContDiff ℝ ∞ (h00Mode A M) := by
  have hfun : h00Mode A M = fun r ↦ A * r ^ 3 - 2 * A * M * r ^ 2 := funext (h00Mode_eq_poly A M)
  rw [hfun]
  exact ((contDiff_const (c := A)).mul (contDiff_id.pow 3)).sub
    ((contDiff_const (c := 2 * A * M)).mul (contDiff_id.pow 2))

/-- `h00Mode A M` is continuous on `(0, ∞)`. -/
theorem continuousOn_h00Mode (A M : ℝ) : ContinuousOn (h00Mode A M) (Set.Ioi 0) :=
  (contDiff_h00Mode A M).continuous.continuousOn

/-- `h00Mode A M` is smooth (`C^∞`) at the wormhole throat `r = 2 * M`. -/
theorem contDiffAt_h00Mode_throat (A M : ℝ) : ContDiffAt ℝ ∞ (h00Mode A M) (2 * M) :=
  (contDiff_h00Mode A M).contDiffAt

/-- First derivative of `h00Mode A M` at any `r : ℝ`. -/
theorem hasDerivAt_h00Mode (A M r : ℝ) :
    HasDerivAt (h00Mode A M) (3 * A * r ^ 2 - 4 * A * M * r) r := by
  have hfun : h00Mode A M = fun s ↦ A * s ^ 3 - 2 * A * M * s ^ 2 := funext (h00Mode_eq_poly A M)
  rw [hfun]
  convert ((hasDerivAt_pow 3 r).const_mul A).fun_sub ((hasDerivAt_pow 2 r).const_mul (2 * A * M))
    using 1
  ring

/-- The `l = 2` background mode `h00Mode A M` solves `O[h₀₀] = 0` for all `r ≠ 0`
(`\label{unper}`, `main.tex:209`). -/
theorem diffOpO_h00Mode (A M : ℝ) {r : ℝ} (hr : r ≠ 0) : diffOpO M 2 (h00Mode A M) r = 0 := by
  have hd1 : deriv (h00Mode A M) = fun s ↦ 3 * A * s ^ 2 - 4 * A * M * s :=
    funext fun s ↦ (hasDerivAt_h00Mode A M s).deriv
  have hd2 : HasDerivAt (deriv (h00Mode A M)) (6 * A * r - 4 * A * M) r := by
    rw [hd1]
    convert ((hasDerivAt_pow 2 r).const_mul (3 * A)).fun_sub
      ((hasDerivAt_id r).const_mul (4 * A * M)) using 1
    · ext s; simp
    · simp; ring
  rw [diffOpO_def, hd2.deriv, h00Mode_eq_poly]; field_simp [hr]; ring

/-- Evaluation of `sourceS` on `h00Mode A M` for `r > 0`. -/
theorem sourceS_h00Mode (A M : ℝ) {r : ℝ} (hr : 0 < r) :
    sourceS M (h00Mode A M) (deriv (h00Mode A M)) r =
      A * M * (1 - 4 * M / r) / Real.sqrt (1 - 2 * M / r) := by
  rw [sourceS_def, h00Mode_eq_poly, (hasDerivAt_h00Mode A M r).deriv]; field_simp [hr.ne']; ring

/-- Evaluation of `sourceSTilde` on `h00Mode A M` for `r > 0`. -/
theorem sourceSTilde_h00Mode (A M : ℝ) {r : ℝ} (hr : 0 < r) :
    sourceSTilde M (h00Mode A M) (deriv (h00Mode A M)) r =
      -A * M / Real.sqrt (1 - 2 * M / r) := by
  rw [sourceSTilde_def, h00Mode_eq_poly, (hasDerivAt_h00Mode A M r).deriv]
  field_simp [hr.ne']; ring

/-! ### 4. Asymptotic Source Approximations and Taylor Bounds (`main.tex:222-224`) -/

/-- `O(r⁻³)` asymptotic truncation of `S[r]` (`\label{approx-S}`, `main.tex:222-224`). -/
def sourceSApprox (A M r : ℝ) : ℝ :=
  A * M - 3 * A * M ^ 2 / r - (5 / 2) * A * M ^ 3 / r ^ 2 - (7 / 2) * A * M ^ 4 / r ^ 3

/-- Unfolding lemma for `sourceSApprox`. -/
theorem sourceSApprox_def (A M r : ℝ) :
    sourceSApprox A M r =
      A * M - 3 * A * M ^ 2 / r - (5 / 2) * A * M ^ 3 / r ^ 2 - (7 / 2) * A * M ^ 4 / r ^ 3 :=
  by rfl

/-- `O(r⁻¹)` asymptotic truncation of `S̃[r]` used in `main.tex:278-283`. -/
def sourceSTildeApprox1 (A M r : ℝ) : ℝ := -A * M - A * M ^ 2 / r

/-- Unfolding lemma for `sourceSTildeApprox1`. -/
theorem sourceSTildeApprox1_def (A M r : ℝ) :
    sourceSTildeApprox1 A M r = -A * M - A * M ^ 2 / r := by rfl

/-- `O(r⁻³)` asymptotic truncation of `S̃[r]`. -/
def sourceSTildeApprox3 (A M r : ℝ) : ℝ :=
  -A * M - A * M ^ 2 / r - (3 / 2) * A * M ^ 3 / r ^ 2 - (5 / 2) * A * M ^ 4 / r ^ 3

/-- Unfolding lemma for `sourceSTildeApprox3`. -/
theorem sourceSTildeApprox3_def (A M r : ℝ) :
    sourceSTildeApprox3 A M r =
      -A * M - A * M ^ 2 / r - (3 / 2) * A * M ^ 3 / r ^ 2 - (5 / 2) * A * M ^ 4 / r ^ 3 := by rfl

private lemma inv_sqrt_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    let s := Real.sqrt (1 - t)
    |1 / s - (1 + t / 2)| ≤ (7 / 6) * t ^ 2 ∧
      |1 / s - (1 + t / 2 + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3)| ≤ (4 / 3) * t ^ 4 := by
  intro s
  have hs_lo : (1 / 2 : ℝ) ≤ s := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hs_pos : 0 < s := by linarith
  have hsq : s ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hbnd : ∀ (p num : ℝ), 1 ≤ p → 0 ≤ num → 1 - (1 - t) * p ^ 2 = num →
      |1 / s - p| ≤ (4 / 3) * num := by
    intro p num hp hnum hid
    have hsp : s ≤ s * p := le_mul_of_one_le_right hs_pos.le hp
    have hden_ge : (3 / 4 : ℝ) ≤ s * (1 + s * p) := by nlinarith
    have heq : 1 / s - p = num / (s * (1 + s * p)) := by
      rw [← hid, ← hsq]; field_simp [hs_pos.ne', (by linarith : 1 + s * p ≠ 0)]; ring
    rw [heq, abs_of_nonneg (div_nonneg hnum (by linarith))]
    exact (div_le_div_of_nonneg_left hnum (by norm_num) hden_ge).trans_eq (by ring)
  have h1 : |1 / s - (1 + t / 2)| ≤ (7 / 6) * t ^ 2 := by
    refine (hbnd (1 + t / 2) (t ^ 2 * (3 / 4 + t / 4)) (by linarith)
      (mul_nonneg (sq_nonneg t) (by linarith)) (by ring)).trans ?_
    nlinarith [sq_nonneg t]
  have h3 : |1 / s - (1 + t / 2 + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3)| ≤ (4 / 3) * t ^ 4 := by
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    have ht3 : t ^ 3 ≤ 1 / 8 := by nlinarith
    have hpoly : (35 / 64 : ℝ) + 7 / 32 * t + 35 / 256 * t ^ 2 + 25 / 256 * t ^ 3 ≤ 1 := by linarith
    have hnum_le := mul_le_of_le_one_right (pow_nonneg ht0 4) hpoly
    exact (hbnd (1 + t / 2 + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3)
      (t ^ 4 * (35 / 64 + 7 / 32 * t + 35 / 256 * t ^ 2 + 25 / 256 * t ^ 3))
      (by nlinarith [sq_nonneg t, pow_nonneg ht0 3]) (by positivity) (by ring)).trans
      (by linarith)
  exact ⟨h1, h3⟩

private lemma two_mul_div_bounds {M r : ℝ} (hM : 0 < M) (hr : 4 * M ≤ r) :
    0 < r ∧ 0 ≤ 2 * M / r ∧ 2 * M / r ≤ 1 / 2 := by
  have hr0 : 0 < r := by linarith
  exact ⟨hr0, by positivity, by rw [div_le_iff₀ hr0]; linarith⟩

private lemma isBigO_of_ge_four_M {f : ℝ → ℝ} {M C : ℝ} {k : ℤ} (hM : 0 < M)
    (hC : ∀ {r : ℝ}, 4 * M ≤ r → |f r| ≤ C * r ^ k) : f =O[atTop] (fun r ↦ r ^ k) := by
  refine IsBigO.of_bound C ((eventually_ge_atTop (4 * M)).mono fun r hr ↦ ?_)
  have hr0 : 0 < r := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos hr0 k)]
  exact hC hr

/-- Quantitative Taylor remainder bound on `r ≥ 4 * M` for `S[r] - sourceSApprox A M r`
(`\label{approx-S}`, `main.tex:222-224`). -/
theorem sourceS_approx_bound (A M : ℝ) (hM : 0 < M) {r : ℝ} (hr : 4 * M ≤ r) :
    |sourceS M (h00Mode A M) (deriv (h00Mode A M)) r - sourceSApprox A M r| ≤
      32 * |A| * M ^ 5 * r ^ (-4 : ℤ) := by
  obtain ⟨hr0, ht0, ht1⟩ := two_mul_div_bounds hM hr
  obtain ⟨_, h3⟩ := inv_sqrt_one_sub_bounds ht0 ht1
  set t := 2 * M / r
  set p3 := 1 + t / 2 + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3
  have hid : sourceS M (h00Mode A M) (deriv (h00Mode A M)) r - sourceSApprox A M r =
      A * M * ((1 - 2 * t) * (1 / Real.sqrt (1 - t) - p3) - (5 / 8) * t ^ 4) := by
    rw [sourceS_h00Mode A M hr0, sourceSApprox_def]; simp only [t, p3]; field_simp [hr0.ne']; ring
  have h12t : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs := abs_sub ((1 - 2 * t) * (1 / Real.sqrt (1 - t) - p3)) ((5 / 8) * t ^ 4)
  have hmul := mul_le_mul h12t h3 (abs_nonneg _) zero_le_one
  rw [abs_mul] at habs
  have h58 : |(5 / 8 : ℝ) * t ^ 4| = (5 / 8) * t ^ 4 := abs_of_nonneg (by positivity)
  have hstep : |(1 - 2 * t) * (1 / Real.sqrt (1 - t) - p3) - (5 / 8) * t ^ 4| ≤ 2 * t ^ 4 := by
    nlinarith [pow_nonneg ht0 4]
  rw [hid, abs_mul, abs_mul, abs_of_pos hM]
  calc |A| * M * |(1 - 2 * t) * (1 / Real.sqrt (1 - t) - p3) - (5 / 8) * t ^ 4|
      ≤ |A| * M * (2 * t ^ 4) := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = 32 * |A| * M ^ 5 * r ^ (-4 : ℤ) := by
        rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast]
        simp only [t]; field_simp [hr0.ne']; ring

/-- `S[r] - sourceSApprox A M r = O(r⁻⁴)` as `r → ∞` (`\label{approx-S}`,
`main.tex:222-224`). -/
theorem sourceS_approx_isBigO (A M : ℝ) (hM : 0 < M) :
    (fun r ↦ sourceS M (h00Mode A M) (deriv (h00Mode A M)) r - sourceSApprox A M r) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) := isBigO_of_ge_four_M hM (sourceS_approx_bound A M hM)

/-- Quantitative Taylor remainder bound on `r ≥ 4 * M` for `S̃[r] - sourceSTildeApprox1 A M r`. -/
theorem sourceSTilde_approx1_bound (A M : ℝ) (hM : 0 < M) {r : ℝ} (hr : 4 * M ≤ r) :
    |sourceSTilde M (h00Mode A M) (deriv (h00Mode A M)) r - sourceSTildeApprox1 A M r| ≤
      (14 / 3) * |A| * M ^ 3 * r ^ (-2 : ℤ) := by
  obtain ⟨hr0, ht0, ht1⟩ := two_mul_div_bounds hM hr
  obtain ⟨h1, _⟩ := inv_sqrt_one_sub_bounds ht0 ht1
  have hid : sourceSTilde M (h00Mode A M) (deriv (h00Mode A M)) r - sourceSTildeApprox1 A M r =
      -(A * M) * (1 / Real.sqrt (1 - 2 * M / r) - (1 + (2 * M / r) / 2)) := by
    rw [sourceSTilde_h00Mode A M hr0, sourceSTildeApprox1_def]; field_simp [hr0.ne']; ring
  rw [hid, abs_mul, abs_neg, abs_mul, abs_of_pos hM]
  calc |A| * M * |1 / Real.sqrt (1 - 2 * M / r) - (1 + (2 * M / r) / 2)|
      ≤ |A| * M * ((7 / 6) * (2 * M / r) ^ 2) := by gcongr
    _ = (14 / 3) * |A| * M ^ 3 * r ^ (-2 : ℤ) := by
        rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]; field_simp [hr0.ne']; ring

/-- `S̃[r] - sourceSTildeApprox1 A M r = O(r⁻²)` as `r → ∞`. -/
theorem sourceSTilde_approx1_isBigO (A M : ℝ) (hM : 0 < M) :
    (fun r ↦ sourceSTilde M (h00Mode A M) (deriv (h00Mode A M)) r -
        sourceSTildeApprox1 A M r) =O[atTop]
      (fun r ↦ r ^ (-2 : ℤ)) := isBigO_of_ge_four_M hM (sourceSTilde_approx1_bound A M hM)

/-- Quantitative Taylor remainder bound on `r ≥ 4 * M` for `S̃[r] - sourceSTildeApprox3 A M r`. -/
theorem sourceSTilde_approx3_bound (A M : ℝ) (hM : 0 < M) {r : ℝ} (hr : 4 * M ≤ r) :
    |sourceSTilde M (h00Mode A M) (deriv (h00Mode A M)) r - sourceSTildeApprox3 A M r| ≤
      (64 / 3) * |A| * M ^ 5 * r ^ (-4 : ℤ) := by
  obtain ⟨hr0, ht0, ht1⟩ := two_mul_div_bounds hM hr
  obtain ⟨_, h3⟩ := inv_sqrt_one_sub_bounds ht0 ht1
  set t := 2 * M / r
  set p3 := 1 + t / 2 + (3 / 8) * t ^ 2 + (5 / 16) * t ^ 3
  have hid : sourceSTilde M (h00Mode A M) (deriv (h00Mode A M)) r - sourceSTildeApprox3 A M r =
      -(A * M) * (1 / Real.sqrt (1 - t) - p3) := by
    rw [sourceSTilde_h00Mode A M hr0, sourceSTildeApprox3_def]
    simp only [t, p3]; field_simp [hr0.ne']; ring
  rw [hid, abs_mul, abs_neg, abs_mul, abs_of_pos hM]
  calc |A| * M * |1 / Real.sqrt (1 - t) - p3| ≤ |A| * M * ((4 / 3) * t ^ 4) := by gcongr
    _ = (64 / 3) * |A| * M ^ 5 * r ^ (-4 : ℤ) := by
        rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast]
        simp only [t]; field_simp [hr0.ne']; ring

/-- `S̃[r] - sourceSTildeApprox3 A M r = O(r⁻⁴)` as `r → ∞`. -/
theorem sourceSTilde_approx3_isBigO (A M : ℝ) (hM : 0 < M) :
    (fun r ↦ sourceSTilde M (h00Mode A M) (deriv (h00Mode A M)) r -
        sourceSTildeApprox3 A M r) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) := isBigO_of_ge_four_M hM (sourceSTilde_approx3_bound A M hM)

/-! ### 5. Shared Laurent-Logarithmic Ansatz Machinery -/

private def laurentLogAnsatz (a3 a2 a1 a0 am1 cLog M r : ℝ) : ℝ :=
  a3 * r ^ 3 + a2 * r ^ 2 + a1 * r + a0 + am1 * r⁻¹ +
    cLog * r ^ 3 * (1 - 2 * M / r) * Real.log (1 - 2 * M / r)

private def laurentPolyDeriv (a3 a2 a1 am1 cLog M r : ℝ) : ℝ :=
  3 * a3 * r ^ 2 + 2 * a2 * r + a1 - am1 / r ^ 2 + 2 * M * cLog * r

private def laurentLogDeriv (a3 a2 a1 am1 cLog M r : ℝ) : ℝ :=
  laurentPolyDeriv a3 a2 a1 am1 cLog M r +
    cLog * r * (3 * r - 4 * M) * Real.log (1 - 2 * M / r)

private lemma hasDerivAt_one_sub_two_M_div {M r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ 1 - 2 * M / s) (2 * M / r ^ 2) r := by
  convert ((hasDerivAt_inv hr).const_mul (2 * M)).const_sub 1 using 1
  · funext s; simp [div_eq_mul_inv]
  · ring

private lemma hasDerivAt_log_one_sub_two_M_div {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 - 2 * M / s)) ((2 * M / r ^ 2) / (1 - 2 * M / r)) r := by
  obtain ⟨hr0, hg_pos, _⟩ := exterior_pos hM hr
  convert (hasDerivAt_one_sub_two_M_div hr0.ne').log hg_pos.ne' using 1

private lemma hasDerivAt_laurentLogAnsatz (a3 a2 a1 a0 am1 cLog M : ℝ) (hM : 0 < M) {r : ℝ}
    (hr : 2 * M < r) :
    HasDerivAt (laurentLogAnsatz a3 a2 a1 a0 am1 cLog M)
      (laurentLogDeriv a3 a2 a1 am1 cLog M r) r := by
  obtain ⟨hr0, hg_pos, _⟩ := exterior_pos hM hr
  have hp : HasDerivAt (fun s ↦ a3 * s ^ 3 + a2 * s ^ 2 + a1 * s + a0 + am1 * s⁻¹)
      (3 * a3 * r ^ 2 + 2 * a2 * r + a1 - am1 / r ^ 2) r := by
    have h321 := (((hasDerivAt_pow 3 r).const_mul a3).fun_add
      ((hasDerivAt_pow 2 r).const_mul a2)).fun_add ((hasDerivAt_id r).const_mul a1)
    convert (h321.add_const a0).fun_add ((hasDerivAt_inv hr0.ne').const_mul am1) using 1
    · ext s; simp
    · norm_num; field_simp [hr0.ne']; ring
  have hu : HasDerivAt (fun s ↦ cLog * s ^ 3 * (1 - 2 * M / s)) (cLog * r * (3 * r - 4 * M)) r := by
    convert ((hasDerivAt_pow 3 r).const_mul cLog).fun_mul (hasDerivAt_one_sub_two_M_div hr0.ne')
      using 1
    field_simp [hr0.ne']; ring
  convert hp.fun_add (hu.fun_mul (hasDerivAt_log_one_sub_two_M_div hM hr)) using 1
  · ext s; simp [laurentLogAnsatz]
  · simp only [laurentLogDeriv, laurentPolyDeriv]; field_simp [hr0.ne', hg_pos.ne']; ring

private lemma diffOpO_laurentLogAnsatz (a3 a2 a1 a0 am1 cLog M : ℝ) (hM : 0 < M) {r : ℝ}
    (hr : 2 * M < r) :
    diffOpO M 2 (laurentLogAnsatz a3 a2 a1 a0 am1 cLog M) r =
      (-8 * a3 * M - 4 * a2 + 8 * cLog * M) + (-6 * a1 - 12 * cLog * M ^ 2) / r +
        (4 * a1 * M - 6 * a0) / r ^ 2 + (4 * a0 * M - 4 * am1) / r ^ 3 := by
  obtain ⟨hr0, hg_pos, _⟩ := exterior_pos hM hr
  have heq : ∀ᶠ s in 𝓝 r, deriv (laurentLogAnsatz a3 a2 a1 a0 am1 cLog M) s =
      laurentLogDeriv a3 a2 a1 am1 cLog M s := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact (hasDerivAt_laurentLogAnsatz a3 a2 a1 a0 am1 cLog M hM hs).deriv
  have hpd : HasDerivAt (laurentPolyDeriv a3 a2 a1 am1 cLog M)
      (6 * a3 * r + 2 * a2 + 2 * am1 / r ^ 3 + 2 * M * cLog) r := by
    have h21 := (((hasDerivAt_pow 2 r).const_mul (3 * a3)).fun_add
      ((hasDerivAt_id r).const_mul (2 * a2))).add_const a1
    have hm2 := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr0.ne')).const_mul am1
    convert (h21.fun_sub hm2).fun_add ((hasDerivAt_id r).const_mul (2 * M * cLog)) using 1
    · funext s; simp [laurentPolyDeriv, div_eq_mul_inv]
    · field_simp [hr0.ne']; ring
  have hlc : HasDerivAt (fun s ↦ cLog * s * (3 * s - 4 * M)) (6 * cLog * r - 4 * M * cLog) r := by
    convert ((hasDerivAt_id r).const_mul cLog).fun_mul
      (((hasDerivAt_id r).const_mul 3).sub_const (4 * M)) using 1
    · ext s; simp
    · simp; ring
  have hd2 : HasDerivAt (deriv (laurentLogAnsatz a3 a2 a1 a0 am1 cLog M))
      (6 * a3 * r + 2 * a2 + 2 * am1 / r ^ 3 + 2 * M * cLog +
        ((6 * cLog * r - 4 * M * cLog) * Real.log (1 - 2 * M / r) +
          cLog * r * (3 * r - 4 * M) * ((2 * M / r ^ 2) / (1 - 2 * M / r)))) r :=
    (hpd.fun_add (hlc.fun_mul (hasDerivAt_log_one_sub_two_M_div hM hr))).congr_of_eventuallyEq heq
  rw [diffOpO_def, hd2.deriv, laurentLogAnsatz]
  norm_num; field_simp [hr0.ne', hg_pos.ne']; ring

private lemma diffOpO_case_of_eqOn {f : ℝ → ℝ} {a3 a2 a1 a0 am1 cLog M r : ℝ} (hM : 0 < M)
    (hr : 2 * M < r)
    (heq : Set.EqOn f (laurentLogAnsatz a3 a2 a1 a0 am1 cLog M) (Set.Ioi (2 * M))) :
    diffOpO M 2 f r = (-8 * a3 * M - 4 * a2 + 8 * cLog * M) + (-6 * a1 - 12 * cLog * M ^ 2) / r +
      (4 * a1 * M - 6 * a0) / r ^ 2 + (4 * a0 * M - 4 * am1) / r ^ 3 := by
  have hev : f =ᶠ[𝓝 r] laurentLogAnsatz a3 a2 a1 a0 am1 cLog M := by
    filter_upwards [Ioi_mem_nhds hr] with s hs; exact heq hs
  have hd_ev : deriv f =ᶠ[𝓝 r] deriv (laurentLogAnsatz a3 a2 a1 a0 am1 cLog M) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact Filter.EventuallyEq.deriv_eq (by filter_upwards [Ioi_mem_nhds hs] with u hu; exact heq hu)
  rw [diffOpO_def, hev.eq_of_nhds, hd_ev.deriv_eq, ← diffOpO_def]
  exact diffOpO_laurentLogAnsatz a3 a2 a1 a0 am1 cLog M hM hr

private lemma not_tendsto_nhds_of_mul_atBot {f g : ℝ → ℝ} {a c L : ℝ} (hc : c ≠ 0)
    (hf : Tendsto f (𝓝[>] a) (𝓝 c)) (hg : Tendsto g (𝓝[>] a) atBot)
    (hprod : Tendsto (fun r ↦ f r * g r) (𝓝[>] a) (𝓝 L)) : False := by
  have hc_abs : 0 < |c| / 2 := by positivity
  let B := |L| + 1
  let N := B / (|c| / 2)
  have hN0 : 0 ≤ N := by positivity
  have ev1 : ∀ᶠ r in 𝓝[>] a, |c| / 2 ≤ |f r| := by
    refine ((Metric.tendsto_nhds.mp hf) (|c| / 2) hc_abs).mono fun r hr ↦ ?_
    rw [Real.dist_eq] at hr; have := abs_sub_abs_le_abs_sub c (f r); rw [abs_sub_comm] at this
    linarith
  have ev2 : ∀ᶠ r in 𝓝[>] a, g r ≤ -N := tendsto_atBot.mp hg (-N)
  have ev3 : ∀ᶠ r in 𝓝[>] a, |f r * g r| < B := by
    refine ((Metric.tendsto_nhds.mp hprod) 1 zero_lt_one).mono fun r hr ↦ ?_
    rw [Real.dist_eq] at hr; have := abs_sub_abs_le_abs_sub (f r * g r) L; linarith
  obtain ⟨r, hr1, hr2, hr3⟩ := (ev1.and (ev2.and ev3)).exists
  have hlog_neg : N ≤ |g r| := by rw [abs_of_nonpos (by linarith)]; linarith
  have hprod_ge : B ≤ |f r * g r| := by
    rw [abs_mul]
    calc B = (|c| / 2) * N := by dsimp only [N]; field_simp [hc_abs.ne']
      _ ≤ |f r| * |g r| := mul_le_mul hr1 hlog_neg hN0 (by positivity)
  linarith

private lemma throat_iff_of_eqOn {f : ℝ → ℝ} {a3 a2 a1 a0 am1 cLog M : ℝ} (hM : 0 < M)
    (heq : Set.EqOn f (laurentLogAnsatz a3 a2 a1 a0 am1 cLog M) (Set.Ioi (2 * M))) :
    (∃ L : ℝ, Tendsto (deriv f) (𝓝[>] (2 * M)) (𝓝 L)) ↔ cLog = 0 := by
  have hd_ev : deriv f =ᶠ[𝓝[>] (2 * M)] laurentLogDeriv a3 a2 a1 am1 cLog M := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hdf := Filter.EventuallyEq.deriv_eq
      (by filter_upwards [Ioi_mem_nhds hr] with u hu; exact heq hu)
    exact hdf.trans (hasDerivAt_laurentLogAnsatz a3 a2 a1 a0 am1 cLog M hM hr).deriv
  have h2M_ne : (2 * M) ≠ 0 := by linarith
  have hpoly_lim : Tendsto (laurentPolyDeriv a3 a2 a1 am1 cLog M) (𝓝[>] (2 * M))
      (𝓝 (laurentPolyDeriv a3 a2 a1 am1 cLog M (2 * M))) := by
    have hcont : ContinuousAt (laurentPolyDeriv a3 a2 a1 am1 cLog M) (2 * M) := by
      unfold laurentPolyDeriv; fun_prop (disch := simp [h2M_ne])
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · rintro ⟨L, hL⟩; by_contra hc
    have hmul_lim : Tendsto (fun r ↦ cLog * r * (3 * r - 4 * M) * Real.log (1 - 2 * M / r))
        (𝓝[>] (2 * M)) (𝓝 (L - laurentPolyDeriv a3 a2 a1 am1 cLog M (2 * M))) := by
      simpa [laurentLogDeriv] using (hL.congr' hd_ev).sub hpoly_lim
    have hcoeff_lim : Tendsto (fun r ↦ cLog * r * (3 * r - 4 * M)) (𝓝[>] (2 * M))
        (𝓝 (4 * M ^ 2 * cLog)) := by
      have hcont : ContinuousAt (fun r ↦ cLog * r * (3 * r - 4 * M)) (2 * M) := by fun_prop
      convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2; ring
    have hlog_lim : Tendsto (fun r ↦ Real.log (1 - 2 * M / r)) (𝓝[>] (2 * M)) atBot := by
      refine Real.tendsto_log_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hcont : ContinuousAt (fun r : ℝ ↦ 1 - 2 * M / r) (2 * M) := by
          fun_prop (disch := simp [h2M_ne])
        convert hcont.tendsto.mono_left nhdsWithin_le_nhds using 2; field_simp [h2M_ne]; ring
      · filter_upwards [self_mem_nhdsWithin] with r hr; exact (exterior_pos hM hr).2.1.ne'
    exact not_tendsto_nhds_of_mul_atBot
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hM.ne')) hc)
      hcoeff_lim hlog_lim hmul_lim
  · intro hc
    refine ⟨laurentPolyDeriv a3 a2 a1 am1 cLog M (2 * M),
      hpoly_lim.congr' (hd_ev.symm.mono fun r hr ↦ ?_)⟩
    rw [← hr, hc]; simp [laurentLogDeriv]

private lemma isBigO_laurentLogAnsatz (a3 a2 a1 a0 am1 cLog M : ℝ) (hM : 0 < M) :
    (fun r ↦ laurentLogAnsatz a3 a2 a1 a0 am1 cLog M r -
        (a3 * r ^ 3 + (a2 - 2 * M * cLog) * r ^ 2 + (a1 + 2 * M ^ 2 * cLog) * r +
          (a0 + 4 / 3 * M ^ 3 * cLog) + (am1 + 4 / 3 * M ^ 4 * cLog) / r +
          (8 / 5 * M ^ 5 * cLog) / r ^ 2 + (32 / 15 * M ^ 6 * cLog) / r ^ 3)) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) := by
  refine isBigO_of_ge_four_M hM (C := |cLog| * (832 / 3) * M ^ 7) fun {r} hr ↦ ?_
  obtain ⟨hr0, ht0, ht1⟩ := two_mul_div_bounds hM hr
  set t := 2 * M / r
  have hlog := Real.abs_log_sub_add_sum_range_le (x := t) (by rw [abs_of_nonneg ht0]; linarith) 6
  rw [abs_of_nonneg ht0] at hlog
  set R := (∑ i ∈ Finset.range 6, t ^ (i + 1) / (i + 1)) + Real.log (1 - t)
  have h1t_ge : (1 / 2 : ℝ) ≤ 1 - t := by linarith
  have hR : |R| ≤ 2 * t ^ 7 :=
    hlog.trans ((div_le_div_of_nonneg_left (pow_nonneg ht0 7) (by norm_num) h1t_ge).trans_eq
      (by ring))
  have hsum : (∑ i ∈ Finset.range 6, t ^ (i + 1) / (i + 1)) =
      t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 4 + t ^ 5 / 5 + t ^ 6 / 6 := by
    simp [Finset.sum_range_succ]; ring
  have hlog_eq : Real.log (1 - t) = R - (∑ i ∈ Finset.range 6, t ^ (i + 1) / (i + 1)) := by simp [R]
  have hid : laurentLogAnsatz a3 a2 a1 a0 am1 cLog M r -
      (a3 * r ^ 3 + (a2 - 2 * M * cLog) * r ^ 2 + (a1 + 2 * M ^ 2 * cLog) * r +
        (a0 + 4 / 3 * M ^ 3 * cLog) + (am1 + 4 / 3 * M ^ 4 * cLog) / r +
        (8 / 5 * M ^ 5 * cLog) / r ^ 2 + (32 / 15 * M ^ 6 * cLog) / r ^ 3) =
      cLog * (r ^ 3 * ((1 - t) * R + t ^ 7 / 6)) := by
    simp only [laurentLogAnsatz]
    rw [show (1 - 2 * M / r) = 1 - t from rfl, hlog_eq, hsum]
    simp only [t]; field_simp [hr0.ne']; ring
  have h1t : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs := abs_add_le ((1 - t) * R) (t ^ 7 / 6)
  have hmul := mul_le_mul h1t hR (abs_nonneg _) zero_le_one
  rw [abs_mul] at habs
  have ht7 : |t ^ 7 / 6| = t ^ 7 / 6 := abs_of_nonneg (by positivity)
  have hstep : |(1 - t) * R + t ^ 7 / 6| ≤ (13 / 6) * t ^ 7 := by linarith
  rw [hid, abs_mul, abs_mul, abs_of_pos (pow_pos hr0 3)]
  calc |cLog| * (r ^ 3 * |(1 - t) * R + t ^ 7 / 6|)
      ≤ |cLog| * (r ^ 3 * ((13 / 6) * t ^ 7)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by positivity)) (by positivity)
    _ = |cLog| * (832 / 3) * M ^ 7 * r ^ (-4 : ℤ) := by
        rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast]
        simp only [t]; field_simp [hr0.ne']; ring

private lemma total_asymptotic_of_eqOn {f poly : ℝ → ℝ} {A M p a3 a2 a1 a0 am1 cLog rem2 rem3 : ℝ}
    (hM : 0 < M) (heq : Set.EqOn f (laurentLogAnsatz a3 a2 a1 a0 am1 cLog M) (Set.Ioi (2 * M)))
    (hid : ∀ r : ℝ, r ≠ 0 →
      (A * r ^ 3 - 2 * A * M * r ^ 2) + p * (a3 * r ^ 3 + (a2 - 2 * M * cLog) * r ^ 2 +
        (a1 + 2 * M ^ 2 * cLog) * r + (a0 + 4 / 3 * M ^ 3 * cLog) +
        (am1 + 4 / 3 * M ^ 4 * cLog) / r + (8 / 5 * M ^ 5 * cLog) / r ^ 2 +
        (32 / 15 * M ^ 6 * cLog) / r ^ 3) = poly r + rem2 / r ^ 2 + rem3 / r ^ 3) :
    (fun r ↦ h00Mode A M r + p * f r - (poly r + rem2 / r ^ 2 + rem3 / r ^ 3)) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) := by
  have hbase := (isBigO_laurentLogAnsatz a3 a2 a1 a0 am1 cLog M hM).const_mul_left p
  refine hbase.congr' ((eventually_gt_atTop (2 * M)).mono fun r hr ↦ ?_) EventuallyEq.rfl
  have hr0 : 0 < r := by linarith
  dsimp only
  rw [← heq hr, h00Mode_eq_poly, ← hid r hr0.ne']
  ring

/-! ### 6. Case 1 Analytical Solution and Vanishing Love Number (`main.tex:226-265`) -/

/-- Closed-form `O(p)` perturbation `h₀₁` solving `O[h₀₁] = sourceSApprox` for the `u^μ` fluid
equation (`\label{approx-h01}`, `main.tex:226-231`). -/
def h01Case1 (A M d1 d2 r : ℝ) : ℝ :=
  ((1 : ℝ) / (96 * M ^ 5 * r)) *
    (-3 * r ^ 3 * (39 * A * M ^ 5 - 4 * d2) * (2 * M - r) * Real.log (1 - 2 * M / r) -
      2 * M * (42 * A * M ^ 7 * r + 93 * A * M ^ 6 * r ^ 2 +
        (29 * A + 96 * d1) * M ^ 5 * r ^ 3 - (67 * A + 48 * d1) * M ^ 4 * r ^ 4 -
        8 * d2 * M ^ 3 - 8 * d2 * M ^ 2 * r - 12 * d2 * M * r ^ 2 + 12 * d2 * r ^ 3))

/-- Unfolding lemma for `h01Case1`. -/
theorem h01Case1_def (A M d1 d2 r : ℝ) :
    h01Case1 A M d1 d2 r = ((1 : ℝ) / (96 * M ^ 5 * r)) *
      (-3 * r ^ 3 * (39 * A * M ^ 5 - 4 * d2) * (2 * M - r) * Real.log (1 - 2 * M / r) -
        2 * M * (42 * A * M ^ 7 * r + 93 * A * M ^ 6 * r ^ 2 +
          (29 * A + 96 * d1) * M ^ 5 * r ^ 3 - (67 * A + 48 * d1) * M ^ 4 * r ^ 4 -
          8 * d2 * M ^ 3 - 8 * d2 * M ^ 2 * r - 12 * d2 * M * r ^ 2 + 12 * d2 * r ^ 3)) := by rfl

private lemma eqOn_h01Case1 (A M d1 d2 : ℝ) (hM : 0 < M) :
    Set.EqOn (h01Case1 A M d1 d2)
      (laurentLogAnsatz ((67 * A + 48 * d1) / 48)
        (-((29 * A + 96 * d1) * M ^ 5 + 12 * d2) / (48 * M ^ 4))
        (-(93 * A * M ^ 6 - 12 * d2 * M) / (48 * M ^ 4))
        (-(42 * A * M ^ 7 - 8 * d2 * M ^ 2) / (48 * M ^ 4))
        (d2 / (6 * M)) ((39 * A * M ^ 5 - 4 * d2) / (32 * M ^ 5)) M)
      (Set.Ioi (2 * M)) := by
  intro r hr
  have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
  simp only [h01Case1_def, laurentLogAnsatz]; field_simp [hM.ne', hr0.ne']; ring

/-- `h01Case1` satisfies `O[h₀₁] = sourceSApprox A M r` on `r > 2 * M > 0`. -/
theorem diffOpO_h01Case1 (A M d1 d2 : ℝ) (hM : 0 < M) {r : ℝ} (hr : 2 * M < r) :
    diffOpO M 2 (h01Case1 A M d1 d2) r = sourceSApprox A M r := by
  have hr0 : 0 < r := by linarith
  rw [diffOpO_case_of_eqOn hM hr (eqOn_h01Case1 A M d1 d2 hM), sourceSApprox_def]
  field_simp [hM.ne', hr0.ne']; ring

/-- Throat regularity criterion (`\label{Un-natural}`, `main.tex:235-237`):
`deriv (h01Case1 A M d1 d2)` has a finite right limit as `r → (2 * M)+` if and only if
`39 * A * M⁵ = 4 * d₂`. -/
theorem throat_regularity_h01Case1_iff (A M d1 d2 : ℝ) (hM : 0 < M) :
    (∃ L : ℝ, Tendsto (deriv (h01Case1 A M d1 d2)) (𝓝[>] (2 * M)) (𝓝 L)) ↔
      39 * A * M ^ 5 = 4 * d2 := by
  rw [throat_iff_of_eqOn hM (eqOn_h01Case1 A M d1 d2 hM)]
  constructor
  · intro h; field_simp [hM.ne'] at h; linarith
  · intro h; simp [sub_eq_zero.mpr h]

/-- Growing and `r⁻¹` asymptotic terms of `h₀ = h₀₀ + p h₀₁` in Case 1
(`\label{h0-large}`, `main.tex:245-249`). -/
def h0TotalCase1Poly (A M d1 p r : ℝ) : ℝ :=
  r ^ 3 * (p * (67 * A + 48 * d1) / 48 + A) +
    r ^ 2 * (-M * p * (73 * A + 48 * d1) / 24 - 2 * A * M) +
    (1 / 2) * A * M ^ 2 * p * r + (3 / 4) * A * M ^ 3 * p + 13 * A * M ^ 4 * p / (8 * r)

/-- Unfolding lemma for `h0TotalCase1Poly`. -/
theorem h0TotalCase1Poly_def (A M d1 p r : ℝ) :
    h0TotalCase1Poly A M d1 p r =
      r ^ 3 * (p * (67 * A + 48 * d1) / 48 + A) +
        r ^ 2 * (-M * p * (73 * A + 48 * d1) / 24 - 2 * A * M) +
        (1 / 2) * A * M ^ 2 * p * r + (3 / 4) * A * M ^ 3 * p + 13 * A * M ^ 4 * p / (8 * r) :=
  by rfl

/-- Large-`r` asymptotic expansion of `h₀₀ + p h₀₁` in Case 1 to `O(r⁻⁴)`
(`\label{h0-up-analytical}`, `main.tex:239-249`). -/
theorem h0TotalCase1_asymptotic (A M d1 d2 p : ℝ) (hM : 0 < M) :
    (fun r ↦ h00Mode A M r + p * h01Case1 A M d1 d2 r -
        (h0TotalCase1Poly A M d1 p r +
          p * (39 * A * M ^ 5 - 4 * d2) / 20 / r ^ 2 +
          M * p * (39 * A * M ^ 5 - 4 * d2) / 15 / r ^ 3)) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) :=
  total_asymptotic_of_eqOn hM (eqOn_h01Case1 A M d1 d2 hM) fun r hr0 ↦ by
    rw [h0TotalCase1Poly_def]; field_simp [hM.ne', hr0]; ring

/-- Vanishing Love number in Case 1: under `39 * A * M⁵ = 4 * d₂`, the `r⁻²` and `r⁻³` terms vanish
so `h₀₀ + p h₀₁` matches `h0TotalCase1Poly` up to `O(r⁻⁴)`. -/
theorem vanishing_love_case1 (A M d1 d2 p : ℝ) (hM : 0 < M) (hreg : 39 * A * M ^ 5 = 4 * d2) :
    (fun r ↦ h00Mode A M r + p * h01Case1 A M d1 d2 r - h0TotalCase1Poly A M d1 p r) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) := by
  simpa [sub_eq_zero.mpr hreg] using h0TotalCase1_asymptotic A M d1 d2 p hM

/-- Vanishing Love number in Case 1 directly from throat derivative regularity at `r → (2 * M)+`. -/
theorem vanishing_love_case1_of_throat_regular (A M d1 d2 p : ℝ) (hM : 0 < M)
    (hreg : ∃ L : ℝ, Tendsto (deriv (h01Case1 A M d1 d2)) (𝓝[>] (2 * M)) (𝓝 L)) :
    (fun r ↦ h00Mode A M r + p * h01Case1 A M d1 d2 r - h0TotalCase1Poly A M d1 p r) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) :=
  vanishing_love_case1 A M d1 d2 p hM ((throat_regularity_h01Case1_iff A M d1 d2 hM).mp hreg)

/-! ### 7. Case 2 Repaired Order-1 and Exact Order-3 Solutions (`main.tex:278-298`) -/

/-- Repaired first-order closed-form solution `h₀₁` for Case 2 (`main.tex:278-283` with `c₁`
placed outside `log`), solving `O[h₀₁] = sourceSTildeApprox1`. -/
def h01Case2Order1 (A M c1 c2 r : ℝ) : ℝ :=
  c1 * r ^ 3 * (1 - 2 * M / r) +
    (A / 12) * r ^ 3 * (1 - 2 * M / r) * Real.log (1 - 2 * M / r) +
    c2 / (24 * M ^ 5 * r) * (4 * M ^ 4 + 4 * M ^ 3 * r + 6 * M ^ 2 * r ^ 2 - 6 * M * r ^ 3) +
    c2 * r ^ 2 / (4 * M ^ 4) * (1 - r / (2 * M)) * Real.log (1 - 2 * M / r) +
    A / 72 * r ^ 2 * (17 * r - 4 * M)

/-- Unfolding lemma for `h01Case2Order1`. -/
theorem h01Case2Order1_def (A M c1 c2 r : ℝ) :
    h01Case2Order1 A M c1 c2 r =
      c1 * r ^ 3 * (1 - 2 * M / r) +
        (A / 12) * r ^ 3 * (1 - 2 * M / r) * Real.log (1 - 2 * M / r) +
        c2 / (24 * M ^ 5 * r) * (4 * M ^ 4 + 4 * M ^ 3 * r + 6 * M ^ 2 * r ^ 2 - 6 * M * r ^ 3) +
        c2 * r ^ 2 / (4 * M ^ 4) * (1 - r / (2 * M)) * Real.log (1 - 2 * M / r) +
        A / 72 * r ^ 2 * (17 * r - 4 * M) := by rfl

private lemma eqOn_h01Case2Order1 (A M c1 c2 : ℝ) (hM : 0 < M) :
    Set.EqOn (h01Case2Order1 A M c1 c2)
      (laurentLogAnsatz (c1 + 17 * A / 72) (-2 * c1 * M - A * M / 18 - c2 / (4 * M ^ 4))
        (c2 / (4 * M ^ 3)) (c2 / (6 * M ^ 2)) (c2 / (6 * M))
        (A / 12 - c2 / (8 * M ^ 5)) M) (Set.Ioi (2 * M)) := by
  intro r hr
  have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
  simp only [h01Case2Order1_def, laurentLogAnsatz]; field_simp [hM.ne', hr0.ne']; ring

/-- `h01Case2Order1` satisfies `O[h₀₁] = sourceSTildeApprox1 A M r` on `r > 2 * M > 0`. -/
theorem diffOpO_h01Case2Order1 (A M c1 c2 : ℝ) (hM : 0 < M) {r : ℝ} (hr : 2 * M < r) :
    diffOpO M 2 (h01Case2Order1 A M c1 c2) r = sourceSTildeApprox1 A M r := by
  have hr0 : 0 < r := by linarith
  rw [diffOpO_case_of_eqOn hM hr (eqOn_h01Case2Order1 A M c1 c2 hM), sourceSTildeApprox1_def]
  field_simp [hM.ne', hr0.ne']; ring

/-- Throat regularity criterion for `h01Case2Order1`: `deriv (h01Case2Order1 A M c1 c2)` has a
finite right limit at `r → (2 * M)+` if and only if `c₂ = (2 / 3) * A * M⁵`. -/
theorem throat_regularity_h01Case2Order1_iff (A M c1 c2 : ℝ) (hM : 0 < M) :
    (∃ L : ℝ, Tendsto (deriv (h01Case2Order1 A M c1 c2)) (𝓝[>] (2 * M)) (𝓝 L)) ↔
      c2 = (2 / 3) * A * M ^ 5 := by
  rw [throat_iff_of_eqOn hM (eqOn_h01Case2Order1 A M c1 c2 hM)]
  constructor
  · intro h; field_simp [hM.ne'] at h; linarith
  · intro h; rw [h]; field_simp [hM.ne']; ring

/-- Growing and `r⁻¹` asymptotic terms of `h₀ = h₀₀ + p h₀₁` for `h01Case2Order1`
(`\label{h0-large-2}`, `main.tex:293-297`). -/
def h0TotalCase2Order1Poly (A M c1 p r : ℝ) : ℝ :=
  r ^ 3 * (p * (17 * A / 72 + c1) + A) - r ^ 2 * (p * (2 * A * M / 9 + 2 * c1 * M) + 2 * A * M) +
    (1 / 6) * A * M ^ 2 * p * r + (1 / 9) * A * M ^ 3 * p + A * M ^ 4 * p / (9 * r)

/-- Unfolding lemma for `h0TotalCase2Order1Poly`. -/
theorem h0TotalCase2Order1Poly_def (A M c1 p r : ℝ) :
    h0TotalCase2Order1Poly A M c1 p r =
      r ^ 3 * (p * (17 * A / 72 + c1) + A) -
        r ^ 2 * (p * (2 * A * M / 9 + 2 * c1 * M) + 2 * A * M) +
        (1 / 6) * A * M ^ 2 * p * r + (1 / 9) * A * M ^ 3 * p + A * M ^ 4 * p / (9 * r) := by rfl

/-- Large-`r` asymptotic expansion of `h₀₀ + p h01Case2Order1` up to `O(r⁻⁴)`. -/
theorem h0TotalCase2Order1_asymptotic (A M c1 c2 p : ℝ) (hM : 0 < M) :
    (fun r ↦ h00Mode A M r + p * h01Case2Order1 A M c1 c2 r -
        (h0TotalCase2Order1Poly A M c1 p r +
          p * (2 * A * M ^ 5 - 3 * c2) / 15 / r ^ 2 +
          4 * M * p * (2 * A * M ^ 5 - 3 * c2) / 45 / r ^ 3)) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) :=
  total_asymptotic_of_eqOn hM (eqOn_h01Case2Order1 A M c1 c2 hM) fun r hr0 ↦ by
    rw [h0TotalCase2Order1Poly_def]; field_simp [hM.ne', hr0]; ring

/-- Vanishing Love number in Case 2 (`O(r⁻¹)` truncation): under `c₂ = (2 / 3) A M⁵`, the `r⁻²`
and `r⁻³` terms vanish, matching `\label{h0-large-2}` (`main.tex:293-298`) up to `O(r⁻⁴)`. -/
theorem vanishing_love_case2_order1 (A M c1 c2 p : ℝ) (hM : 0 < M)
    (hreg : c2 = (2 / 3) * A * M ^ 5) :
    (fun r ↦ h00Mode A M r + p * h01Case2Order1 A M c1 c2 r -
        h0TotalCase2Order1Poly A M c1 p r) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) := by
  have hz : 2 * A * M ^ 5 - 3 * c2 = 0 := by rw [hreg]; ring
  simpa [hz] using h0TotalCase2Order1_asymptotic A M c1 c2 p hM

/-- Closed-form `O(r⁻³)`-accurate solution `h₀₁` for Case 2 (`u_μ` fluid), solving
`O[h₀₁] = sourceSTildeApprox3`. -/
def h01Case2Order3 (A M c1 c2 r : ℝ) : ℝ :=
  c1 * r ^ 3 * (1 - 2 * M / r) +
    (71 * A / 96) * r ^ 3 * (1 - 2 * M / r) * Real.log (1 - 2 * M / r) +
    c2 / (24 * M ^ 5 * r) * (4 * M ^ 4 + 4 * M ^ 3 * r + 6 * M ^ 2 * r ^ 2 - 6 * M * r ^ 3) +
    c2 * r ^ 2 / (4 * M ^ 4) * (1 - r / (2 * M)) * Real.log (1 - 2 * M / r) +
    A * ((83 / 48) * M * r ^ 2 - (21 / 16) * M ^ 2 * r - (5 / 8) * M ^ 3)

/-- Unfolding lemma for `h01Case2Order3`. -/
theorem h01Case2Order3_def (A M c1 c2 r : ℝ) :
    h01Case2Order3 A M c1 c2 r =
      c1 * r ^ 3 * (1 - 2 * M / r) +
        (71 * A / 96) * r ^ 3 * (1 - 2 * M / r) * Real.log (1 - 2 * M / r) +
        c2 / (24 * M ^ 5 * r) * (4 * M ^ 4 + 4 * M ^ 3 * r + 6 * M ^ 2 * r ^ 2 - 6 * M * r ^ 3) +
        c2 * r ^ 2 / (4 * M ^ 4) * (1 - r / (2 * M)) * Real.log (1 - 2 * M / r) +
        A * ((83 / 48) * M * r ^ 2 - (21 / 16) * M ^ 2 * r - (5 / 8) * M ^ 3) := by rfl

private lemma eqOn_h01Case2Order3 (A M c1 c2 : ℝ) (hM : 0 < M) :
    Set.EqOn (h01Case2Order3 A M c1 c2)
      (laurentLogAnsatz c1 (-2 * c1 * M + 83 * A * M / 48 - c2 / (4 * M ^ 4))
        (-21 * A * M ^ 2 / 16 + c2 / (4 * M ^ 3)) (-5 * A * M ^ 3 / 8 + c2 / (6 * M ^ 2))
        (c2 / (6 * M)) (71 * A / 96 - c2 / (8 * M ^ 5)) M) (Set.Ioi (2 * M)) := by
  intro r hr
  have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
  simp only [h01Case2Order3_def, laurentLogAnsatz]; field_simp [hM.ne', hr0.ne']; ring

/-- `h01Case2Order3` satisfies `O[h₀₁] = sourceSTildeApprox3 A M r` on `r > 2 * M > 0`. -/
theorem diffOpO_h01Case2Order3 (A M c1 c2 : ℝ) (hM : 0 < M) {r : ℝ} (hr : 2 * M < r) :
    diffOpO M 2 (h01Case2Order3 A M c1 c2) r = sourceSTildeApprox3 A M r := by
  have hr0 : 0 < r := by linarith
  rw [diffOpO_case_of_eqOn hM hr (eqOn_h01Case2Order3 A M c1 c2 hM), sourceSTildeApprox3_def]
  field_simp [hM.ne', hr0.ne']; ring

/-- Throat regularity criterion for `h01Case2Order3`: `deriv (h01Case2Order3 A M c1 c2)` has a
finite right limit at `r → (2 * M)+` if and only if `c₂ = (71 / 12) * A * M⁵`. -/
theorem throat_regularity_h01Case2Order3_iff (A M c1 c2 : ℝ) (hM : 0 < M) :
    (∃ L : ℝ, Tendsto (deriv (h01Case2Order3 A M c1 c2)) (𝓝[>] (2 * M)) (𝓝 L)) ↔
      c2 = (71 / 12) * A * M ^ 5 := by
  rw [throat_iff_of_eqOn hM (eqOn_h01Case2Order3 A M c1 c2 hM)]
  constructor
  · intro h; field_simp [hM.ne'] at h; linarith
  · intro h; rw [h]; field_simp [hM.ne']; ring

/-- Growing and `r⁻¹` asymptotic terms of `h₀ = h₀₀ + p h₀₁` for `h01Case2Order3`. -/
def h0TotalCase2Order3Poly (A M c1 p r : ℝ) : ℝ :=
  r ^ 3 * (A + p * c1) + r ^ 2 * (-2 * A * M + p * (A * M / 4 - 2 * c1 * M)) +
    (1 / 6) * A * M ^ 2 * p * r + (13 / 36) * A * M ^ 3 * p + 71 * A * M ^ 4 * p / (72 * r)

/-- Unfolding lemma for `h0TotalCase2Order3Poly`. -/
theorem h0TotalCase2Order3Poly_def (A M c1 p r : ℝ) :
    h0TotalCase2Order3Poly A M c1 p r =
      r ^ 3 * (A + p * c1) + r ^ 2 * (-2 * A * M + p * (A * M / 4 - 2 * c1 * M)) +
        (1 / 6) * A * M ^ 2 * p * r + (13 / 36) * A * M ^ 3 * p +
        71 * A * M ^ 4 * p / (72 * r) := by rfl

/-- Large-`r` asymptotic expansion of `h₀₀ + p h01Case2Order3` up to `O(r⁻⁴)`. -/
theorem h0TotalCase2Order3_asymptotic (A M c1 c2 p : ℝ) (hM : 0 < M) :
    (fun r ↦ h00Mode A M r + p * h01Case2Order3 A M c1 c2 r -
        (h0TotalCase2Order3Poly A M c1 p r +
          p * (71 * A * M ^ 5 - 12 * c2) / 60 / r ^ 2 +
          M * p * (71 * A * M ^ 5 - 12 * c2) / 45 / r ^ 3)) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) :=
  total_asymptotic_of_eqOn hM (eqOn_h01Case2Order3 A M c1 c2 hM) fun r hr0 ↦ by
    rw [h0TotalCase2Order3Poly_def]; field_simp [hM.ne', hr0]; ring

/-- Vanishing Love number in Case 2 (`O(r⁻³)` truncation): under `c₂ = (71 / 12) A M⁵`, the `r⁻²`
and `r⁻³` terms also vanish up to `O(r⁻⁴)`. -/
theorem vanishing_love_case2_order3 (A M c1 c2 p : ℝ) (hM : 0 < M)
    (hreg : c2 = (71 / 12) * A * M ^ 5) :
    (fun r ↦ h00Mode A M r + p * h01Case2Order3 A M c1 c2 r -
        h0TotalCase2Order3Poly A M c1 p r) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) := by
  have hz : 71 * A * M ^ 5 - 12 * c2 = 0 := by rw [hreg]; ring
  simpa [hz] using h0TotalCase2Order3_asymptotic A M c1 c2 p hM

/-! ### 8. Magnetic Love Number, Throat Values & Case 2 Corollaries (`main.tex:257-265, 298`) -/

/-- Dimensionless `l = 2` static magnetic tidal Love number
`k_2^B = -(1 / M^5) * sqrt(4π / 5) * (S_2 / B_2)` (`\label{Magnetic-TLN2}`, `main.tex:259`). -/
def magneticTLN2 (M spin2 magB2 : ℝ) : ℝ :=
  -(1 / M ^ 5) * Real.sqrt (4 * Real.pi / 5) * (spin2 / magB2)

/-- Unfolding lemma for `magneticTLN2`. -/
theorem magneticTLN2_def (M spin2 magB2 : ℝ) :
    magneticTLN2 M spin2 magB2 =
      -(1 / M ^ 5) * Real.sqrt (4 * Real.pi / 5) * (spin2 / magB2) := by rfl

/-- When the induced spin quadrupole moment `spin2` vanishes, `magneticTLN2` vanishes. -/
theorem magneticTLN2_eq_zero_of_spin_zero (M magB2 : ℝ) :
    magneticTLN2 M 0 magB2 = 0 := by
  simp [magneticTLN2_def]

/-- Throat value (`r = 2 * M`) of the Case 1 regular total solution `h0TotalCase1Poly`
(`\label{Bh-like-bs}`, `main.tex:261-264`). -/
theorem h0TotalCase1Poly_throat (A M d1 p : ℝ) (hM : M ≠ 0) :
    h0TotalCase1Poly A M d1 p (2 * M) = (25 / 16) * p * A * M ^ 3 := by
  rw [h0TotalCase1Poly_def]
  field_simp [hM]
  ring

/-- Black-hole-like throat vanishing `h₀(2M) = 0` in Case 1 is equivalent to `A = 0` for
`M ≠ 0` and `p ≠ 0` (`\label{Bh-like-bs}`, `main.tex:261-264`). -/
theorem h0TotalCase1Poly_throat_eq_zero_iff (A M d1 p : ℝ) (hM : M ≠ 0) (hp : p ≠ 0) :
    h0TotalCase1Poly A M d1 p (2 * M) = 0 ↔ A = 0 := by
  rw [h0TotalCase1Poly_throat A M d1 p hM]
  simp [hM, hp]

/-- Throat value (`r = 2 * M`) of the Case 2 (`O(r⁻¹)`) regular total solution
`h0TotalCase2Order1Poly` (`main.tex:298`). -/
theorem h0TotalCase2Order1Poly_throat (A M c1 p : ℝ) (hM : M ≠ 0) :
    h0TotalCase2Order1Poly A M c1 p (2 * M) = (3 / 2) * p * A * M ^ 3 := by
  rw [h0TotalCase2Order1Poly_def]
  field_simp [hM]
  ring

/-- Black-hole-like throat vanishing `h₀(2M) = 0` in Case 2 (`O(r⁻¹)`) is equivalent to `A = 0`
for `M ≠ 0` and `p ≠ 0` (`main.tex:298`). -/
theorem h0TotalCase2Order1Poly_throat_eq_zero_iff (A M c1 p : ℝ) (hM : M ≠ 0) (hp : p ≠ 0) :
    h0TotalCase2Order1Poly A M c1 p (2 * M) = 0 ↔ A = 0 := by
  rw [h0TotalCase2Order1Poly_throat A M c1 p hM]
  simp [hM, hp]

/-- Vanishing Love number in Case 2 (`O(r⁻¹)` truncation) directly from throat derivative
regularity at `r → (2 * M)+`. -/
theorem vanishing_love_case2_order1_of_throat_regular (A M c1 c2 p : ℝ) (hM : 0 < M)
    (hreg : ∃ L : ℝ, Tendsto (deriv (h01Case2Order1 A M c1 c2)) (𝓝[>] (2 * M)) (𝓝 L)) :
    (fun r ↦ h00Mode A M r + p * h01Case2Order1 A M c1 c2 r -
        h0TotalCase2Order1Poly A M c1 p r) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) :=
  vanishing_love_case2_order1 A M c1 c2 p hM
    ((throat_regularity_h01Case2Order1_iff A M c1 c2 hM).mp hreg)

/-- Vanishing Love number in Case 2 (`O(r⁻³)` truncation) directly from throat derivative
regularity at `r → (2 * M)+`. -/
theorem vanishing_love_case2_order3_of_throat_regular (A M c1 c2 p : ℝ) (hM : 0 < M)
    (hreg : ∃ L : ℝ, Tendsto (deriv (h01Case2Order3 A M c1 c2)) (𝓝[>] (2 * M)) (𝓝 L)) :
    (fun r ↦ h00Mode A M r + p * h01Case2Order3 A M c1 c2 r -
        h0TotalCase2Order3Poly A M c1 p r) =O[atTop]
      (fun r ↦ r ^ (-4 : ℤ)) :=
  vanishing_love_case2_order3 A M c1 c2 p hM
    ((throat_regularity_h01Case2Order3_iff A M c1 c2 hM).mp hreg)

end Papers.arxiv_2605_03025
