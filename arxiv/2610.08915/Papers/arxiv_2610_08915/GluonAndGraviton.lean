module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aswini Bala, Sachin Jain, Deep Mazumdar,
   "Cosmological Correlators from Generating Potentials and Projective Geometry",
   arXiv:2610.08915 (v1), https://arxiv.org/abs/2610.08915. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.LegendreHessian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_08915.ProjectiveTriangle

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Gluon and Graviton Four-Point Correlators and Projective Triangle Hessian

Formalization of Sections 5 and 6 (including Footnotes 6–7) of *Cosmological Correlators from
Generating Potentials and Projective Geometry* (`arXiv:2610.08915v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main contents

* **Gluon four-point correlator and kinematic Jacobi identity**: `gluonNumerator`, explicit
  shifted-divisor formulas `gluonNumerator_zero_eq`, `gluonNumerator_one_eq`,
  `gluonNumerator_two_eq`, the kinematic Jacobi identity `gluonKinJacobi`, and the full
  color-dressed four-gluon correlator `fourPointYM` (`fourPointYM_eq_expanded`).
* **Color-ordered amplitude, Euler operator, and Kleiss–Kuijf identity**: `colorOrderedYM`,
  `colorOrderedYM_eq_partial_divisors`, `colorOrderedYM_eq_deriv_U`, cyclic color orderings
  `colorOrderedYM_cyc1` and `colorOrderedYM_cyc2`, the Euler operator `eulerOp`, its
  degree-zero homogeneity annihilation `eulerOp_eq_zero_of_homog` and `eulerOp_phi4_eq_zero`, and
  the Kleiss–Kuijf identity `kleissKuijf_eq_eulerOp` / `kleissKuijf_eq_zero`.
* **Graviton four-point correlator and differential double copy**: `gravitonNumerator`, explicit
  formulas `gravitonNumerator_zero_eq`, `gravitonNumerator_one_eq`, `gravitonNumerator_two_eq`,
  separation from the naive algebraic square `gravitonNumerator_ne_sq_ones`, and the four-graviton
  correlator `fourPointGR` (`fourPointGR_eq_expanded`).
* **Projective triangle Hessian metric (Footnote 7)**: `openTriangleTU`, `hessianPotential`,
  `triangleHessian`, smoothness `contDiffAt_hessianPotential`, explicit Hessian entries
  `triangleHessian_apply`, positive determinant `det_triangleHessian` / `det_triangleHessian_pos`,
  positive definiteness `triangleHessian_posDef`, and the correspondence
  `gravitonNumerator_eq_hessian`.
-/

public section

noncomputable section

open scoped Matrix Topology
open Filter Set

namespace Papers.arxiv_2610_08915

section GluonCorrelator

/-- Helicity-stripped gluon four-point kinematic numerator `n_i = D_i Φ_4` in channel `i`. -/
def gluonNumerator (i : Fin 3) (p : Fin 3 → ℝ) : ℝ :=
  channelOp i phi4 p

/-- Definitional equation for `gluonNumerator`. -/
theorem gluonNumerator_def :
    gluonNumerator = fun (i : Fin 3) (p : Fin 3 → ℝ) ↦ channelOp i phi4 p := by
  funext i p; rw [gluonNumerator]

/-- Evaluation of `gluonNumerator`. -/
@[simp]
theorem gluonNumerator_apply (i : Fin 3) (p : Fin 3 → ℝ) :
    gluonNumerator i p = channelOp i phi4 p := by
  rw [gluonNumerator_def]

private lemma gluonNumerator_eq_sum_delta {p : Fin 3 → ℝ} (hp : IsPositiveChamber p)
    (i : Fin 3) :
    gluonNumerator i p =
      -(1 / sigma p) * ∑ j : Fin 3, (delta j p)⁻¹ * delta j (channelDir i) := by
  rw [gluonNumerator_apply, channelOp_def, lineDeriv_phi4 hp (channelDir i), channelDir_sigma,
    mul_zero, zero_sub]
  ring

/-- Explicit `S`-channel gluon numerator `n_S = (2 / Σ) (Δ_U⁻¹ - Δ_T⁻¹)` on the positive
chamber. -/
theorem gluonNumerator_zero_eq {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    gluonNumerator 0 p = 2 / sigma p * ((delta 2 p)⁻¹ - (delta 1 p)⁻¹) := by
  rw [gluonNumerator_eq_sum_delta hp 0, Fin.sum_univ_three]
  simp
  ring

/-- Explicit `T`-channel gluon numerator `n_T = (2 / Σ) (Δ_S⁻¹ - Δ_U⁻¹)` on the positive
chamber. -/
theorem gluonNumerator_one_eq {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    gluonNumerator 1 p = 2 / sigma p * ((delta 0 p)⁻¹ - (delta 2 p)⁻¹) := by
  rw [gluonNumerator_eq_sum_delta hp 1, Fin.sum_univ_three]
  simp
  ring

/-- Explicit `U`-channel gluon numerator `n_U = (2 / Σ) (Δ_T⁻¹ - Δ_S⁻¹)` on the positive
chamber. -/
theorem gluonNumerator_two_eq {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    gluonNumerator 2 p = 2 / sigma p * ((delta 1 p)⁻¹ - (delta 0 p)⁻¹) := by
  rw [gluonNumerator_eq_sum_delta hp 2, Fin.sum_univ_three]
  simp
  ring

/-- Kinematic Jacobi identity `n_S + n_T + n_U = 0` on the positive chamber, arising from
closure of the projective triangle directional derivatives. -/
theorem gluonKinJacobi {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    gluonNumerator 0 p + gluonNumerator 1 p + gluonNumerator 2 p = 0 := by
  simp only [gluonNumerator_apply]
  exact channelOp_sum_eq_zero (differentiableAt_phi4 hp)

/-- Color-dressed Yang–Mills four-point correlator
`F_4^{YM} = H_{4,YM} ∑_i c_i n_i / S_i`. -/
def fourPointYM (H4_YM : ℝ) (c p : Fin 3 → ℝ) : ℝ :=
  H4_YM * ∑ i : Fin 3, c i * gluonNumerator i p / p i

/-- Definitional equation for `fourPointYM`. -/
theorem fourPointYM_def :
    fourPointYM = fun (H4_YM : ℝ) (c p : Fin 3 → ℝ) ↦
      H4_YM * ∑ i : Fin 3, c i * gluonNumerator i p / p i := by
  funext H4_YM c p; rw [fourPointYM]

/-- Evaluation of `fourPointYM`. -/
@[simp]
theorem fourPointYM_apply (H4_YM : ℝ) (c p : Fin 3 → ℝ) :
    fourPointYM H4_YM c p = H4_YM * ∑ i : Fin 3, c i * gluonNumerator i p / p i := by
  rw [fourPointYM_def]

/-- Expanded channel formula for `fourPointYM` on the positive chamber. -/
theorem fourPointYM_eq_expanded (H4_YM : ℝ) (c : Fin 3 → ℝ) {p : Fin 3 → ℝ}
    (hp : IsPositiveChamber p) :
    fourPointYM H4_YM c p =
      2 * H4_YM / sigma p *
        (c 0 / p 0 * ((delta 2 p)⁻¹ - (delta 1 p)⁻¹) +
          c 1 / p 1 * ((delta 0 p)⁻¹ - (delta 2 p)⁻¹) +
          c 2 / p 2 * ((delta 1 p)⁻¹ - (delta 0 p)⁻¹)) := by
  rw [fourPointYM_apply, Fin.sum_univ_three, gluonNumerator_zero_eq hp,
    gluonNumerator_one_eq hp, gluonNumerator_two_eq hp]
  ring

end GluonCorrelator

section ColorOrderedAndKleissKuijf

/-- Color-ordered four-gluon amplitude `A(S, T, U) = n_S / S - n_T / T`. -/
def colorOrderedYM (p : Fin 3 → ℝ) : ℝ :=
  gluonNumerator 0 p / p 0 - gluonNumerator 1 p / p 1

/-- Definitional equation for `colorOrderedYM`. -/
theorem colorOrderedYM_def :
    colorOrderedYM = fun p ↦ gluonNumerator 0 p / p 0 - gluonNumerator 1 p / p 1 := by
  funext p; rw [colorOrderedYM]

/-- Evaluation of `colorOrderedYM`. -/
@[simp]
theorem colorOrderedYM_apply (p : Fin 3 → ℝ) :
    colorOrderedYM p = gluonNumerator 0 p / p 0 - gluonNumerator 1 p / p 1 := by
  rw [colorOrderedYM_def]

/-- Shifted-energy divisor expansion of `colorOrderedYM` on the positive chamber. -/
theorem colorOrderedYM_eq_partial_divisors {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    colorOrderedYM p =
      (p 0 * p 1)⁻¹ * (3 / sigma p + (delta 2 p)⁻¹ - (delta 0 p)⁻¹ - (delta 1 p)⁻¹) := by
  rw [colorOrderedYM_apply, gluonNumerator_zero_eq hp, gluonNumerator_one_eq hp]
  have hp0 : p 0 ≠ 0 := hp.coord_ne_zero 0
  have hp1 : p 1 ≠ 0 := hp.coord_ne_zero 1
  have hσ : sigma p ≠ 0 := hp.sigma_ne_zero
  have h0 : delta 0 p ≠ 0 := hp.delta_ne_zero 0
  have h1 : delta 1 p ≠ 0 := hp.delta_ne_zero 1
  have h2 : delta 2 p ≠ 0 := hp.delta_ne_zero 2
  field_simp
  simp only [sigma_def, delta_zero, delta_one, delta_two]
  ring

/-- Representation of `colorOrderedYM` as `(2 / (S T)) ∂_U Φ_4` on the positive chamber. -/
theorem colorOrderedYM_eq_deriv_U {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    colorOrderedYM p = 2 / (p 0 * p 1) * lineDeriv ℝ phi4 p (Pi.single 2 1) := by
  rw [colorOrderedYM_eq_partial_divisors hp, lineDeriv_phi4 hp (Pi.single 2 1),
    Fin.sum_univ_three]
  simp only [sigma_def, delta_zero, delta_one, delta_two, Pi.single_apply]
  norm_num
  ring

private lemma gluonNumerator_cyc (i : Fin 3) (p : Fin 3 → ℝ) :
    gluonNumerator i ![p 1, p 2, p 0] = gluonNumerator (i + 1) p := by
  have hsig : sigma ![p 1, p 2, p 0] = sigma p := by
    simp only [sigma_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hpath : ∀ t : ℝ,
      ![p 1, p 2, p 0] + t • channelDir i =
        ![(p + t • channelDir (i + 1)) 1, (p + t • channelDir (i + 1)) 2,
          (p + t • channelDir (i + 1)) 0] := by
    intro t
    ext j
    fin_cases i <;> fin_cases j <;> simp
  have hfun : (fun t : ℝ ↦ phi4 (![p 1, p 2, p 0] + t • channelDir i)) =
      fun t : ℝ ↦ phi4 (p + t • channelDir (i + 1)) := by
    funext t
    rw [hpath t, phi4_cyc]
  simp only [gluonNumerator_apply, channelOp_def, hsig, lineDeriv, hfun]

/-- First cyclic permutation of `colorOrderedYM` in terms of channel numerators. -/
theorem colorOrderedYM_cyc1_eq_sub (p : Fin 3 → ℝ) :
    colorOrderedYM ![p 1, p 2, p 0] =
      gluonNumerator 1 p / p 1 - gluonNumerator 2 p / p 2 := by
  rw [colorOrderedYM_apply, gluonNumerator_cyc 0 p, gluonNumerator_cyc 1 p]
  simp

/-- First cyclic permutation `A(T, U, S) = (2 / (T U)) ∂_S Φ_4` on the positive chamber. -/
theorem colorOrderedYM_cyc1 {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    colorOrderedYM ![p 1, p 2, p 0] = 2 / (p 1 * p 2) * lineDeriv ℝ phi4 p (Pi.single 0 1) := by
  let e0 : Fin 3 → ℝ := Pi.single 0 1
  let e2 : Fin 3 → ℝ := Pi.single 2 1
  have hpath : ∀ t : ℝ,
      ![p 1, p 2, p 0] + t • e2 =
        ![(p + t • e0) 1, (p + t • e0) 2, (p + t • e0) 0] := by
    intro t
    ext j
    fin_cases j <;> simp [e0, e2]
  have hfun : (fun t : ℝ ↦ phi4 (![p 1, p 2, p 0] + t • e2)) =
      fun t : ℝ ↦ phi4 (p + t • e0) := by
    funext t
    rw [hpath t, phi4_cyc]
  have hd : lineDeriv ℝ phi4 ![p 1, p 2, p 0] e2 = lineDeriv ℝ phi4 p e0 := by
    simp only [lineDeriv, hfun]
  rw [colorOrderedYM_eq_deriv_U hp.cyc]
  simpa [e0, e2] using congrArg (fun x ↦ 2 / (p 1 * p 2) * x) hd

/-- Second cyclic permutation of `colorOrderedYM` in terms of channel numerators. -/
theorem colorOrderedYM_cyc2_eq_sub (p : Fin 3 → ℝ) :
    colorOrderedYM ![p 2, p 0, p 1] =
      gluonNumerator 2 p / p 2 - gluonNumerator 0 p / p 0 := by
  have h := colorOrderedYM_cyc1_eq_sub ![p 1, p 2, p 0]
  have h0 : ![![p 1, p 2, p 0] 1, ![p 1, p 2, p 0] 2, ![p 1, p 2, p 0] 0] = ![p 2, p 0, p 1] := by
    ext j; fin_cases j <;> rfl
  rw [h0] at h
  rw [h, gluonNumerator_cyc 1 p, gluonNumerator_cyc 2 p]
  simp

/-- Second cyclic permutation `A(U, S, T) = (2 / (U S)) ∂_T Φ_4` on the positive chamber. -/
theorem colorOrderedYM_cyc2 {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    colorOrderedYM ![p 2, p 0, p 1] = 2 / (p 2 * p 0) * lineDeriv ℝ phi4 p (Pi.single 1 1) := by
  let e1 : Fin 3 → ℝ := Pi.single 1 1
  let e2 : Fin 3 → ℝ := Pi.single 2 1
  have hpath : ∀ t : ℝ,
      ![p 2, p 0, p 1] + t • e2 =
        ![(p + t • e1) 2, (p + t • e1) 0, (p + t • e1) 1] := by
    intro t
    ext j
    fin_cases j <;> simp [e1, e2]
  have hcyc2 : ∀ q : Fin 3 → ℝ, phi4 ![q 2, q 0, q 1] = phi4 q := fun q ↦ by
    have heq : ![q 2, q 0, q 1] =
        ![![q 1, q 2, q 0] 1, ![q 1, q 2, q 0] 2, ![q 1, q 2, q 0] 0] := by
      ext j; fin_cases j <;> rfl
    rw [heq, phi4_cyc, phi4_cyc]
  have hfun : (fun t : ℝ ↦ phi4 (![p 2, p 0, p 1] + t • e2)) =
      fun t : ℝ ↦ phi4 (p + t • e1) := by
    funext t
    rw [hpath t, hcyc2]
  have hd : lineDeriv ℝ phi4 ![p 2, p 0, p 1] e2 = lineDeriv ℝ phi4 p e1 := by
    simp only [lineDeriv, hfun]
  have hmem : IsPositiveChamber ![p 2, p 0, p 1] := by
    have heq : ![p 2, p 0, p 1] =
        ![![p 1, p 2, p 0] 1, ![p 1, p 2, p 0] 2, ![p 1, p 2, p 0] 0] := by
      ext j; fin_cases j <;> rfl
    rw [heq]; exact hp.cyc.cyc
  rw [colorOrderedYM_eq_deriv_U hmem]
  simpa [e1, e2] using congrArg (fun x ↦ 2 / (p 2 * p 0) * x) hd

/-- Euler homogeneity operator `Ê(f) = S ∂_S f + T ∂_T f + U ∂_U f`. -/
def eulerOp (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, p i * lineDeriv ℝ f p (Pi.single i 1)

/-- Definitional equation for `eulerOp`. -/
theorem eulerOp_def :
    eulerOp = fun (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) ↦
      ∑ i : Fin 3, p i * lineDeriv ℝ f p (Pi.single i 1) := by
  funext f p; rw [eulerOp]

/-- Evaluation of `eulerOp`. -/
@[simp]
theorem eulerOp_apply (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    eulerOp f p = ∑ i : Fin 3, p i * lineDeriv ℝ f p (Pi.single i 1) := by
  rw [eulerOp_def]

/-- When `f` is differentiable at `p`, `eulerOp f p` equals `fderiv ℝ f p p`. -/
theorem eulerOp_eq_fderiv_self {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) : eulerOp f p = fderiv ℝ f p p := by
  rw [eulerOp_apply]
  have h : ∀ i : Fin 3, p i * lineDeriv ℝ f p (Pi.single i 1) =
      fderiv ℝ f p (p i • Pi.single i (1 : ℝ)) := fun i ↦ by
    rw [hf.lineDeriv_eq_fderiv, map_smul, smul_eq_mul]
  simp_rw [h, ← map_sum]
  congr 1
  ext j
  simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases j <;> simp

/-- Euler's homogeneous function theorem at degree zero: if `f` is differentiable at `p` and
locally invariant along the ray `t ↦ t • p` near `t = 1`, then `eulerOp f p = 0`. -/
theorem eulerOp_eq_zero_of_homog {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) (hhom : ∀ᶠ t : ℝ in 𝓝 1, f (t • p) = f p) :
    eulerOp f p = 0 := by
  rw [eulerOp_eq_fderiv_self hf]
  have hhom' : (fun t : ℝ ↦ f (t • p)) =ᶠ[𝓝 1] fun t ↦ (1 : ℝ) • f p := by
    filter_upwards [hhom] with t ht
    simpa using ht
  simpa using
    hf.hasFDerivAt.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_const (1 : ℝ) (1 : ℝ)) hhom'

/-- The Euler operator annihilates `phi4` on the positive chamber by degree-zero homogeneity. -/
theorem eulerOp_phi4_eq_zero {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    eulerOp phi4 p = 0 := by
  refine eulerOp_eq_zero_of_homog (differentiableAt_phi4 hp) ?_
  filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
  exact phi4_smul_eq ht

/-- Relating the cyclic sum of color-ordered amplitudes to the Euler operator on `phi4`. -/
theorem kleissKuijf_eq_eulerOp {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    colorOrderedYM p + colorOrderedYM ![p 1, p 2, p 0] + colorOrderedYM ![p 2, p 0, p 1] =
      2 / (p 0 * p 1 * p 2) * eulerOp phi4 p := by
  rw [colorOrderedYM_eq_deriv_U hp, colorOrderedYM_cyc1 hp, colorOrderedYM_cyc2 hp,
    eulerOp_apply, Fin.sum_univ_three]
  have hp0 : p 0 ≠ 0 := hp.coord_ne_zero 0
  have hp1 : p 1 ≠ 0 := hp.coord_ne_zero 1
  have hp2 : p 2 ≠ 0 := hp.coord_ne_zero 2
  field_simp
  ring

/-- Kleiss–Kuijf identity `A(S, T, U) + A(T, U, S) + A(U, S, T) = 0` on the positive chamber. -/
theorem kleissKuijf_eq_zero {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    colorOrderedYM p + colorOrderedYM ![p 1, p 2, p 0] + colorOrderedYM ![p 2, p 0, p 1] = 0 := by
  rw [kleissKuijf_eq_eulerOp hp, eulerOp_phi4_eq_zero hp, mul_zero]

end ColorOrderedAndKleissKuijf

section GravitonCorrelator

/-- Graviton four-point kinematic numerator `D_i^2 Φ_4` via the differential double copy. -/
def gravitonNumerator (i : Fin 3) (p : Fin 3 → ℝ) : ℝ :=
  (channelOp i)^[2] phi4 p

/-- Definitional equation for `gravitonNumerator`. -/
theorem gravitonNumerator_def :
    gravitonNumerator = fun (i : Fin 3) (p : Fin 3 → ℝ) ↦ (channelOp i)^[2] phi4 p := by
  funext i p; rw [gravitonNumerator]

/-- Evaluation of `gravitonNumerator`. -/
@[simp]
theorem gravitonNumerator_apply (i : Fin 3) (p : Fin 3 → ℝ) :
    gravitonNumerator i p = (channelOp i)^[2] phi4 p := by
  rw [gravitonNumerator_def]

/-- `gravitonNumerator i` equals `channelOp i (gluonNumerator i)`. -/
theorem gravitonNumerator_eq_channelOp_gluonNumerator (i : Fin 3) (p : Fin 3 → ℝ) :
    gravitonNumerator i p = channelOp i (gluonNumerator i) p := by
  rw [gravitonNumerator_apply, Function.iterate_succ_apply', Function.iterate_one]
  congr 1

private lemma channelOp_two_inv_sigma_mul_sub {i j k : Fin 3} {p : Fin 3 → ℝ}
    (hp : IsPositiveChamber p) (hj : delta j (channelDir i) = -2)
    (hk : delta k (channelDir i) = 2) :
    channelOp i (fun q ↦ 2 * ((sigma q)⁻¹ ^ 1 * ((delta j q)⁻¹ ^ 1 - (delta k q)⁻¹ ^ 1))) p =
      8 / sigma p ^ 2 * ((delta j p)⁻¹ ^ 2 + (delta k p)⁻¹ ^ 2) := by
  have hdj : DifferentiableAt ℝ (fun q ↦ (delta j q)⁻¹ ^ 1) p :=
    ((differentiableAt_delta j p).inv (hp.delta_ne_zero j)).pow 1
  have hdk : DifferentiableAt ℝ (fun q ↦ (delta k q)⁻¹ ^ 1) p :=
    ((differentiableAt_delta k p).inv (hp.delta_ne_zero k)).pow 1
  have hσ : DifferentiableAt ℝ (fun q ↦ (sigma q)⁻¹ ^ 1) p :=
    ((differentiableAt_sigma p).inv hp.sigma_ne_zero).pow 1
  have hdiff : DifferentiableAt ℝ
      (fun q ↦ (sigma q)⁻¹ ^ 1 * ((delta j q)⁻¹ ^ 1 - (delta k q)⁻¹ ^ 1)) p :=
    hσ.mul (hdj.sub hdk)
  have hsub : DifferentiableAt ℝ (fun q ↦ (delta j q)⁻¹ ^ 1 - (delta k q)⁻¹ ^ 1) p :=
    hdj.sub hdk
  rw [channelOp_const_smul 2 hdiff i,
    channelOp_mul_sigma_inv_pow hp.sigma_ne_zero hsub i 1,
    channelOp_sub hdj hdk i,
    channelOp_inv_delta_pow i j 1 (hp.delta_ne_zero j),
    channelOp_inv_delta_pow i k 1 (hp.delta_ne_zero k),
    hj, hk]
  ring

/-- Explicit `S`-channel graviton numerator `D_S^2 Φ_4 = (8 / Σ^2) (Δ_U⁻² + Δ_T⁻²)` on the
positive chamber. -/
theorem gravitonNumerator_zero_eq {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    gravitonNumerator 0 p = 8 / sigma p ^ 2 * ((delta 2 p)⁻¹ ^ 2 + (delta 1 p)⁻¹ ^ 2) := by
  rw [gravitonNumerator_eq_channelOp_gluonNumerator]
  have heq : gluonNumerator 0 =ᶠ[𝓝 p]
      fun q ↦ 2 * ((sigma q)⁻¹ ^ 1 * ((delta 2 q)⁻¹ ^ 1 - (delta 1 q)⁻¹ ^ 1)) := by
    filter_upwards [isOpen_positiveChamber.mem_nhds hp] with q hq
    rw [gluonNumerator_zero_eq hq]
    ring
  rw [channelOp_congr_nhds heq 0]
  exact channelOp_two_inv_sigma_mul_sub hp (by simp; norm_num) (by simp; norm_num)

/-- Explicit `T`-channel graviton numerator `D_T^2 Φ_4 = (8 / Σ^2) (Δ_S⁻² + Δ_U⁻²)` on the
positive chamber. -/
theorem gravitonNumerator_one_eq {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    gravitonNumerator 1 p = 8 / sigma p ^ 2 * ((delta 0 p)⁻¹ ^ 2 + (delta 2 p)⁻¹ ^ 2) := by
  rw [gravitonNumerator_eq_channelOp_gluonNumerator]
  have heq : gluonNumerator 1 =ᶠ[𝓝 p]
      fun q ↦ 2 * ((sigma q)⁻¹ ^ 1 * ((delta 0 q)⁻¹ ^ 1 - (delta 2 q)⁻¹ ^ 1)) := by
    filter_upwards [isOpen_positiveChamber.mem_nhds hp] with q hq
    rw [gluonNumerator_one_eq hq]
    ring
  rw [channelOp_congr_nhds heq 1]
  exact channelOp_two_inv_sigma_mul_sub hp (by simp; norm_num) (by simp; norm_num)

/-- Explicit `U`-channel graviton numerator `D_U^2 Φ_4 = (8 / Σ^2) (Δ_T⁻² + Δ_S⁻²)` on the
positive chamber. -/
theorem gravitonNumerator_two_eq {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    gravitonNumerator 2 p = 8 / sigma p ^ 2 * ((delta 1 p)⁻¹ ^ 2 + (delta 0 p)⁻¹ ^ 2) := by
  rw [gravitonNumerator_eq_channelOp_gluonNumerator]
  have heq : gluonNumerator 2 =ᶠ[𝓝 p]
      fun q ↦ 2 * ((sigma q)⁻¹ ^ 1 * ((delta 1 q)⁻¹ ^ 1 - (delta 0 q)⁻¹ ^ 1)) := by
    filter_upwards [isOpen_positiveChamber.mem_nhds hp] with q hq
    rw [gluonNumerator_two_eq hq]
    ring
  rw [channelOp_congr_nhds heq 2]
  exact channelOp_two_inv_sigma_mul_sub hp (by simp; norm_num) (by simp; norm_num)

/-- Separation between the differential double copy `D_S^2 Φ_4` and the naive algebraic square
`n_S^2` at `(S, T, U) = (1, 1, 1)`: `16 / 9 ≠ 0`. -/
theorem gravitonNumerator_ne_sq_ones :
    gravitonNumerator 0 ![1, 1, 1] ≠ gluonNumerator 0 ![1, 1, 1] ^ 2 := by
  rw [gravitonNumerator_zero_eq isPositiveChamber_ones,
    gluonNumerator_zero_eq isPositiveChamber_ones]
  simp only [sigma_def, delta_one, delta_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

/-- Graviton four-point exchange correlator `F_4^{GR} = H_{4,YM}^2 ∑_i (D_i^2 Φ_4) / S_i`. -/
def fourPointGR (H4_YM : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  H4_YM ^ 2 * ∑ i : Fin 3, gravitonNumerator i p / p i

/-- Definitional equation for `fourPointGR`. -/
theorem fourPointGR_def :
    fourPointGR = fun (H4_YM : ℝ) (p : Fin 3 → ℝ) ↦
      H4_YM ^ 2 * ∑ i : Fin 3, gravitonNumerator i p / p i := by
  funext H4_YM p; rw [fourPointGR]

/-- Evaluation of `fourPointGR`. -/
@[simp]
theorem fourPointGR_apply (H4_YM : ℝ) (p : Fin 3 → ℝ) :
    fourPointGR H4_YM p = H4_YM ^ 2 * ∑ i : Fin 3, gravitonNumerator i p / p i := by
  rw [fourPointGR_def]

/-- Expanded channel formula for `fourPointGR` on the positive chamber. -/
theorem fourPointGR_eq_expanded (H4_YM : ℝ) {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    fourPointGR H4_YM p =
      8 * H4_YM ^ 2 / sigma p ^ 2 *
        (((delta 2 p)⁻¹ ^ 2 + (delta 1 p)⁻¹ ^ 2) / p 0 +
          ((delta 0 p)⁻¹ ^ 2 + (delta 2 p)⁻¹ ^ 2) / p 1 +
          ((delta 1 p)⁻¹ ^ 2 + (delta 0 p)⁻¹ ^ 2) / p 2) := by
  rw [fourPointGR_apply, Fin.sum_univ_three, gravitonNumerator_zero_eq hp,
    gravitonNumerator_one_eq hp, gravitonNumerator_two_eq hp]
  ring

end GravitonCorrelator

section TriangleHessianMetric

/-- Open projective triangle in `(T~, U~)` coordinates on `EuclideanSpace ℝ (Fin 2)`, with
`S~ = 1 - T~ - U~`. -/
def openTriangleTU : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < 1 - x 0 - x 1}

/-- Definitional equation for `openTriangleTU`. -/
theorem openTriangleTU_def :
    openTriangleTU =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 < x 1 ∧ 0 < 1 - x 0 - x 1} := by
  rw [openTriangleTU]

/-- Membership characterization for `openTriangleTU`. -/
@[simp]
theorem mem_openTriangleTU {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ openTriangleTU ↔ 0 < x 0 ∧ 0 < x 1 ∧ 0 < 1 - x 0 - x 1 :=
  Iff.rfl

/-- `openTriangleTU` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openTriangleTU : IsOpen openTriangleTU := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact (isOpen_lt continuous_const hc0).inter
    ((isOpen_lt continuous_const hc1).inter
      (isOpen_lt continuous_const ((continuous_const.sub hc0).sub hc1)))

/-- Positive-chamber points project to `![T~, U~]` inside `openTriangleTU`. -/
theorem barycentricTU_mem_openTriangleTU {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    WithLp.toLp 2 ![barycentricFun p 1, barycentricFun p 2] ∈ openTriangleTU := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using barycentricFun_pos hp 1
  · simpa using barycentricFun_pos hp 2
  · have hsum := barycentricFun_add_eq_one hp.sigma_ne_zero
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show 1 - barycentricFun p 1 - barycentricFun p 2 = barycentricFun p 0 by linarith]
    exact barycentricFun_pos hp 0

/-- Scaled projective triangle potential `2 Φ_4(1 - T~ - U~, T~, U~)`. -/
def hessianPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * phi4Triangle ![1 - x 0 - x 1, x 0, x 1]

/-- Definitional equation for `hessianPotential`. -/
theorem hessianPotential_def :
    hessianPotential = fun x ↦ 2 * phi4Triangle ![1 - x 0 - x 1, x 0, x 1] := by
  funext x; rw [hessianPotential]

/-- Evaluation of `hessianPotential`. -/
@[simp]
theorem hessianPotential_apply (x : EuclideanSpace ℝ (Fin 2)) :
    hessianPotential x = 2 * phi4Triangle ![1 - x 0 - x 1, x 0, x 1] := by
  rw [hessianPotential_def]

/-- Additive logarithmic form `-log S~ - log T~ - log U~` of `hessianPotential` on
`openTriangleTU`. -/
theorem hessianPotential_eq_neg_log_sum {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openTriangleTU) :
    hessianPotential x = -Real.log (1 - x 0 - x 1) - Real.log (x 0) - Real.log (x 1) := by
  rw [hessianPotential_apply, phi4Triangle_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hs : 1 - x 0 - x 1 ≠ 0 := hx.2.2.ne'
  have ht : x 0 ≠ 0 := hx.1.ne'
  have hu : x 1 ≠ 0 := hx.2.1.ne'
  rw [Real.log_mul (mul_ne_zero hs ht) hu, Real.log_mul hs ht]
  ring

/-- Hessian matrix `g_Δ` of `hessianPotential` in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin 2)`. -/
def triangleHessian (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) hessianPotential x

/-- Definitional equation for `triangleHessian`. -/
theorem triangleHessian_def :
    triangleHessian = fun x ↦
      TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) hessianPotential x := by
  funext x; rw [triangleHessian]

/-- Evaluation of `triangleHessian` as `TauCeti.hessianMatrix`. -/
theorem triangleHessian_eq_hessianMatrix (x : EuclideanSpace ℝ (Fin 2)) :
    triangleHessian x =
      TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) hessianPotential x := by
  rw [triangleHessian_def]

/-- `hessianPotential` is `C^∞` (in fact `C^ω`) on `openTriangleTU`. -/
theorem contDiffAt_hessianPotential {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openTriangleTU) :
    ContDiffAt ℝ ⊤ hessianPotential x := by
  have hp0 : ContDiffAt ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hs : ContDiffAt ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 - z 0 - z 1) x :=
    (contDiffAt_const.sub hp0).sub hp1
  have hsum :
      ContDiffAt ℝ ⊤
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          -Real.log (1 - z 0 - z 1) - Real.log (z 0) - Real.log (z 1)) x :=
    (((hs.log hx.2.2.ne').neg).sub (hp0.log hx.1.ne')).sub (hp1.log hx.2.1.ne')
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_openTriangleTU.mem_nhds hx] with y hy
  exact hessianPotential_eq_neg_log_sum hy

private lemma hasFDerivAt_one_sub_coords (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 - z 0 - z 1)
      (-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
  have h := ((hasFDerivAt_const (1 : ℝ) x).sub
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).sub
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  refine h.congr_fderiv ?_
  ext v
  simp [sub_eq_add_neg]
  ring

private lemma hasFDerivAt_hessianPotential {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openTriangleTU) :
    HasFDerivAt hessianPotential
      (((1 - x 0 - x 1)⁻¹ - (x 0)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        ((1 - x 0 - x 1)⁻¹ - (x 1)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
  have hs := ((hasFDerivAt_one_sub_coords x).log hx.2.2.ne').neg
  have ht := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.log hx.1.ne').neg
  have hu := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.log hx.2.1.ne').neg
  have hcomb := ((hs.add ht).add hu).congr_fderiv (g' :=
    ((1 - x 0 - x 1)⁻¹ - (x 0)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      ((1 - x 0 - x 1)⁻¹ - (x 1)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (by
    ext v
    simp
    ring)
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_openTriangleTU.mem_nhds hx] with y hy
  rw [hessianPotential_eq_neg_log_sum hy]
  rfl

private lemma fderiv_hessianPotential_eventuallyEq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ openTriangleTU) :
    fderiv ℝ hessianPotential =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦
        ((1 - y 0 - y 1)⁻¹ - (y 0)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          ((1 - y 0 - y 1)⁻¹ - (y 1)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  filter_upwards [isOpen_openTriangleTU.mem_nhds hx] with y hy
  exact (hasFDerivAt_hessianPotential hy).fderiv

/-- Explicit entries of the projective triangle Hessian metric `g_Δ` on `openTriangleTU`. -/
theorem triangleHessian_apply {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openTriangleTU) :
    triangleHessian x =
      !![(x 0)⁻¹ ^ 2 + (1 - x 0 - x 1)⁻¹ ^ 2, (1 - x 0 - x 1)⁻¹ ^ 2;
        (1 - x 0 - x 1)⁻¹ ^ 2, (x 1)⁻¹ ^ 2 + (1 - x 0 - x 1)⁻¹ ^ 2] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hinv_s := ((hasDerivAt_inv hx.2.2.ne').comp_hasFDerivAt x
    (hasFDerivAt_one_sub_coords x)).congr_fderiv
      (g' := (1 - x 0 - x 1)⁻¹ ^ 2 • (p0 + p1)) (by
        ext v
        simp only [smul_apply, neg_apply, add_apply, smul_eq_mul, ← inv_pow]
        ring)
  have hinv_t := ((hasDerivAt_inv hx.1.ne').comp_hasFDerivAt x p0.hasFDerivAt).congr_fderiv
    (g' := -((x 0)⁻¹ ^ 2 • p0)) (by
      ext v
      simp only [smul_apply, neg_apply, smul_eq_mul, ← inv_pow, p0]
      change -(x 0)⁻¹ ^ 2 * v 0 = -((x 0)⁻¹ ^ 2 * v 0)
      ring)
  have hinv_u := ((hasDerivAt_inv hx.2.1.ne').comp_hasFDerivAt x p1.hasFDerivAt).congr_fderiv
    (g' := -((x 1)⁻¹ ^ 2 • p1)) (by
      ext v
      simp only [smul_apply, neg_apply, smul_eq_mul, ← inv_pow, p1]
      change -(x 1)⁻¹ ^ 2 * v 1 = -((x 1)⁻¹ ^ 2 * v 1)
      ring)
  have hc0 := hinv_s.sub hinv_t
  have hc1 := hinv_s.sub hinv_u
  have hf2 := ((hc0.smul_const p0).add (hc1.smul_const p1)).congr_of_eventuallyEq
    (fderiv_hessianPotential_eventuallyEq hx)
  ext i j
  rw [triangleHessian_eq_hessianMatrix, TauCeti.hessianMatrix_apply, hf2.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [p0, p1, EuclideanSpace.basisFun_apply] <;> ring

/-- Explicit determinant of the Hessian metric `g_Δ` on `openTriangleTU`. -/
theorem det_triangleHessian {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openTriangleTU) :
    (triangleHessian x).det =
      ((1 - x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2) /
        ((1 - x 0 - x 1) ^ 2 * x 0 ^ 2 * x 1 ^ 2) := by
  rw [triangleHessian_apply hx, Matrix.det_fin_two]
  have hs : 1 - x 0 - x 1 ≠ 0 := hx.2.2.ne'
  have ht : x 0 ≠ 0 := hx.1.ne'
  have hu : x 1 ≠ 0 := hx.2.1.ne'
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp
  ring

/-- The determinant of `triangleHessian x` is strictly positive on `openTriangleTU`. -/
theorem det_triangleHessian_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openTriangleTU) :
    0 < (triangleHessian x).det := by
  rw [det_triangleHessian hx]
  have hs : 0 < (1 - x 0 - x 1) ^ 2 := sq_pos_of_pos hx.2.2
  have ht : 0 < x 0 ^ 2 := sq_pos_of_pos hx.1
  have hu : 0 < x 1 ^ 2 := sq_pos_of_pos hx.2.1
  positivity

/-- `triangleHessian x` is positive definite at every point of `openTriangleTU`, defining a
Hessian Riemannian metric on the projective triangle. -/
theorem triangleHessian_posDef {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ openTriangleTU) :
    (triangleHessian x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    rw [Matrix.transpose_apply, triangleHessian_apply hx]
    fin_cases i <;> fin_cases j <;> rfl
  · intro v hv
    have hquad :
        star v ⬝ᵥ (triangleHessian x *ᵥ v) =
          (v 0 * (x 0)⁻¹) ^ 2 + (v 1 * (x 1)⁻¹) ^ 2 +
            ((v 0 + v 1) * (1 - x 0 - x 1)⁻¹) ^ 2 := by
      rw [triangleHessian_apply hx, star_trivial, dotProduct, Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hquad]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have ht : (x 0)⁻¹ ≠ 0 := inv_ne_zero hx.1.ne'
    have hu : (x 1)⁻¹ ≠ 0 := inv_ne_zero hx.2.1.ne'
    rcases hne with hv0 | hv1
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero hv0 ht)) (sq_nonneg _))
        (sq_nonneg _)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hv1 hu)))
        (sq_nonneg _)

/-- Identification of the graviton four-point numerators with the Hessian metric `g_Δ` at
`x = ![T~, U~]`: `n_U^{GR}` and `n_T^{GR}` are `(8 / Σ^4)` times the diagonal entries `(0, 0)`
and `(1, 1)`, and `n_S^{GR}` is `(8 / Σ^4)` times the `(1, -1)` quadratic form. -/
theorem gravitonNumerator_eq_hessian {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    let x := WithLp.toLp 2 ![barycentricFun p 1, barycentricFun p 2]
    gravitonNumerator 2 p = 8 / sigma p ^ 4 * triangleHessian x 0 0 ∧
      gravitonNumerator 1 p = 8 / sigma p ^ 4 * triangleHessian x 1 1 ∧
      gravitonNumerator 0 p =
        8 / sigma p ^ 4 * (triangleHessian x 0 0 + triangleHessian x 1 1 -
          2 * triangleHessian x 0 1) := by
  intro x
  have hx : x ∈ openTriangleTU := barycentricTU_mem_openTriangleTU hp
  have hσ : sigma p ≠ 0 := hp.sigma_ne_zero
  have h0 : delta 0 p ≠ 0 := hp.delta_ne_zero 0
  have h1 : delta 1 p ≠ 0 := hp.delta_ne_zero 1
  have h2 : delta 2 p ≠ 0 := hp.delta_ne_zero 2
  have hx0 : x 0 = delta 1 p / sigma p := by
    simp [x, barycentricFun_apply]
  have hx1 : x 1 = delta 2 p / sigma p := by
    simp [x, barycentricFun_apply]
  have hxs : 1 - x 0 - x 1 = delta 0 p / sigma p := by
    rw [hx0, hx1]
    have hsum := delta_sum_eq_sigma p
    field_simp
    linarith
  rw [triangleHessian_apply hx]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hxs, hx0, hx1, gravitonNumerator_two_eq hp, gravitonNumerator_one_eq hp,
    gravitonNumerator_zero_eq hp]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end TriangleHessianMetric

end Papers.arxiv_2610_08915
