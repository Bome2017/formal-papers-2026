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

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.Analysis.Calculus.DifferentialForm.Plane
public import TauCeti.Analysis.Convex.StdSimplex
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-Point Generating Potential and Projective Triangle Geometry

Formalization of Section 4 and Figure 1 of *Cosmological Correlators from Generating Potentials
and Projective Geometry* (`arXiv:2610.08915v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main contents

* Grassmannian Mandelstam parameterization `mandelstamFromSkew` from `4 × 4` real skew-symmetric
  matrices, total energy `sigma`, shifted-energy divisors `delta`, and the open positive chamber
  `IsPositiveChamber`, with explicit non-vacuity witnesses.
* Barycentric coordinates `barycentricFun` and `barycentricSimplex` in `Convexity.StdSimplex`,
  together with the Figure 1 vertex/factorization and edge/shifted-divisor characterizations.
* The four-point generating potential `phi4` and its projective-triangle representation
  `phi4Triangle`, degree-zero homogeneity, permutation invariance, smoothness, and explicit
  Fréchet derivatives.
* The canonical logarithmic 2-form `omega4` on `openTriangle2D`, the identity
  `dlogRatio1 ∧ dlogRatio2 = omega4`, and the canonical-density relation
  `omega4 = exp (2 * phi4Triangle) • (dx ∧ dy)`.
* The normalized directional channel operators `channelOp` and `tildeChannelOp`, their chain-rule
  correspondence, closure identity `D_S + D_T + D_U = 0`, and edge translations.
-/

public section

noncomputable section

open scoped Matrix Topology
open Filter Set

namespace Papers.arxiv_2610_08915

section MandelstamAndChamber

/-- Four-point Grassmannian Mandelstam variables `(S, T, U)` extracted from a `4 × 4` matrix
`c` in the right-branch orthogonal Grassmannian gauge (`1`-indexed entries `c_{12}, ..., c_{34}`
shifted to `Fin 4`). -/
def mandelstamFromSkew (c : Matrix (Fin 4) (Fin 4) ℝ) : Fin 3 → ℝ :=
  ![c 0 2 * c 1 3 - c 0 3 * c 1 2,
    c 0 2 * c 1 3 - c 0 1 * c 2 3,
    -c 0 3 * c 1 2 - c 0 1 * c 2 3]

/-- Definitional equation for `mandelstamFromSkew`. -/
theorem mandelstamFromSkew_def (c : Matrix (Fin 4) (Fin 4) ℝ) :
    mandelstamFromSkew c =
      ![c 0 2 * c 1 3 - c 0 3 * c 1 2,
        c 0 2 * c 1 3 - c 0 1 * c 2 3,
        -c 0 3 * c 1 2 - c 0 1 * c 2 3] := by
  rw [mandelstamFromSkew]

/-- First Mandelstam component `S` of `mandelstamFromSkew`. -/
@[simp]
theorem mandelstamFromSkew_zero (c : Matrix (Fin 4) (Fin 4) ℝ) :
    mandelstamFromSkew c 0 = c 0 2 * c 1 3 - c 0 3 * c 1 2 := by
  rw [mandelstamFromSkew]; rfl

/-- Second Mandelstam component `T` of `mandelstamFromSkew`. -/
@[simp]
theorem mandelstamFromSkew_one (c : Matrix (Fin 4) (Fin 4) ℝ) :
    mandelstamFromSkew c 1 = c 0 2 * c 1 3 - c 0 1 * c 2 3 := by
  rw [mandelstamFromSkew]; rfl

/-- Third Mandelstam component `U` of `mandelstamFromSkew`. -/
@[simp]
theorem mandelstamFromSkew_two (c : Matrix (Fin 4) (Fin 4) ℝ) :
    mandelstamFromSkew c 2 = -c 0 3 * c 1 2 - c 0 1 * c 2 3 := by
  rw [mandelstamFromSkew]; rfl

private def skewMatrixOfMandelstam (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 1, 1, 1],
      ![-1, 0, -(p 0 - p 1 + p 2) / 2, (p 0 + p 1 - p 2) / 2],
      ![-1, (p 0 - p 1 + p 2) / 2, 0, -(-p 0 + p 1 + p 2) / 2],
      ![-1, -(p 0 + p 1 - p 2) / 2, (-p 0 + p 1 + p 2) / 2, 0]]

private theorem skewMatrixOfMandelstam_skew (p : Fin 3 → ℝ) :
    (skewMatrixOfMandelstam p)ᵀ = -skewMatrixOfMandelstam p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewMatrixOfMandelstam] <;> ring

/-- Every triple `(S, T, U) : Fin 3 → ℝ` is realized by `mandelstamFromSkew c` for an explicit
`4 × 4` real skew-symmetric matrix `c`. -/
theorem exists_skewAdjoint_mandelstamFromSkew_eq (p : Fin 3 → ℝ) :
    ∃ c : Matrix (Fin 4) (Fin 4) ℝ, cᵀ = -c ∧ mandelstamFromSkew c = p := by
  refine ⟨skewMatrixOfMandelstam p, skewMatrixOfMandelstam_skew p, ?_⟩
  ext i
  fin_cases i <;> simp [mandelstamFromSkew, skewMatrixOfMandelstam] <;> ring

/-- Concrete `4 × 4` real skew-symmetric matrix realizing `(S, T, U) = (2, 3, 4)` inside the
positive chamber. -/
def witnessSkewMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  skewMatrixOfMandelstam ![2, 3, 4]

/-- The witness matrix `witnessSkewMatrix` is skew-symmetric. -/
theorem witnessSkewMatrix_skew : witnessSkewMatrixᵀ = -witnessSkewMatrix :=
  skewMatrixOfMandelstam_skew ![2, 3, 4]

/-- The witness matrix `witnessSkewMatrix` maps to `![2, 3, 4]`. -/
theorem mandelstamFromSkew_witnessSkewMatrix :
    mandelstamFromSkew witnessSkewMatrix = ![2, 3, 4] := by
  ext i
  fin_cases i <;>
    simp [witnessSkewMatrix, mandelstamFromSkew, skewMatrixOfMandelstam] <;> norm_num

/-- Total four-point kinematic sum `Σ = S + T + U`. -/
def sigma (p : Fin 3 → ℝ) : ℝ :=
  p 0 + p 1 + p 2

/-- Definitional equation for `sigma`. -/
theorem sigma_def (p : Fin 3 → ℝ) : sigma p = p 0 + p 1 + p 2 := by
  rw [sigma]

/-- `sigma p` as a `Finset.univ` sum over `Fin 3`. -/
theorem sigma_eq_sum (p : Fin 3 → ℝ) : sigma p = ∑ i : Fin 3, p i := by
  rw [sigma_def, Fin.sum_univ_three]

/-- `sigma` is additive. -/
@[simp]
theorem sigma_add (p q : Fin 3 → ℝ) : sigma (p + q) = sigma p + sigma q := by
  simp only [sigma_def, Pi.add_apply]; ring

/-- `sigma` is homogeneous of degree one under scalar multiplication. -/
@[simp]
theorem sigma_smul (c : ℝ) (p : Fin 3 → ℝ) : sigma (c • p) = c * sigma p := by
  simp only [sigma_def, Pi.smul_apply, smul_eq_mul]; ring

/-- `sigma` respects negation. -/
@[simp]
theorem sigma_neg (p : Fin 3 → ℝ) : sigma (-p) = -sigma p := by
  simp only [sigma_def, Pi.neg_apply]; ring

/-- `sigma` respects subtraction. -/
@[simp]
theorem sigma_sub (p q : Fin 3 → ℝ) : sigma (p - q) = sigma p - sigma q := by
  simp only [sigma_def, Pi.sub_apply]; ring

/-- Shifted-energy divisors `Δ_S, Δ_T, Δ_U`, defined by `Δ_i = Σ - 2 p_i`. -/
def delta (i : Fin 3) (p : Fin 3 → ℝ) : ℝ :=
  sigma p - 2 * p i

/-- Definitional equation for `delta`. -/
theorem delta_def (i : Fin 3) (p : Fin 3 → ℝ) : delta i p = sigma p - 2 * p i := by
  rw [delta]

/-- Explicit formula for `Δ_S = -S + T + U`. -/
@[simp]
theorem delta_zero (p : Fin 3 → ℝ) : delta 0 p = -p 0 + p 1 + p 2 := by
  rw [delta_def, sigma_def]; ring

/-- Explicit formula for `Δ_T = S - T + U`. -/
@[simp]
theorem delta_one (p : Fin 3 → ℝ) : delta 1 p = p 0 - p 1 + p 2 := by
  rw [delta_def, sigma_def]; ring

/-- Explicit formula for `Δ_U = S + T - U`. -/
@[simp]
theorem delta_two (p : Fin 3 → ℝ) : delta 2 p = p 0 + p 1 - p 2 := by
  rw [delta_def, sigma_def]; ring

/-- `delta i` is additive. -/
@[simp]
theorem delta_add (i : Fin 3) (p q : Fin 3 → ℝ) : delta i (p + q) = delta i p + delta i q := by
  simp only [delta_def, sigma_add, Pi.add_apply]; ring

/-- `delta i` is homogeneous of degree one under scalar multiplication. -/
@[simp]
theorem delta_smul (i : Fin 3) (c : ℝ) (p : Fin 3 → ℝ) :
    delta i (c • p) = c * delta i p := by
  simp only [delta_def, sigma_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- `delta i` respects negation. -/
@[simp]
theorem delta_neg (i : Fin 3) (p : Fin 3 → ℝ) : delta i (-p) = -delta i p := by
  simp only [delta_def, sigma_neg, Pi.neg_apply]; ring

/-- `delta i` respects subtraction. -/
@[simp]
theorem delta_sub (i : Fin 3) (p q : Fin 3 → ℝ) : delta i (p - q) = delta i p - delta i q := by
  simp only [delta_def, sigma_sub, Pi.sub_apply]; ring

/-- The shifted-energy divisors sum to the total kinematic sum: `Δ_S + Δ_T + Δ_U = Σ`. -/
theorem delta_sum_eq_sigma (p : Fin 3 → ℝ) : delta 0 p + delta 1 p + delta 2 p = sigma p := by
  rw [delta_zero, delta_one, delta_two, sigma_def]; ring

/-- `Finset.univ` form of `delta_sum_eq_sigma`. -/
theorem sum_delta_eq_sigma (p : Fin 3 → ℝ) : ∑ i : Fin 3, delta i p = sigma p := by
  rw [Fin.sum_univ_three, delta_sum_eq_sigma]

/-- Sum of `Δ_T` and `Δ_U` equals `2 S`. -/
theorem delta_one_add_delta_two (p : Fin 3 → ℝ) : delta 1 p + delta 2 p = 2 * p 0 := by
  rw [delta_one, delta_two]; ring

/-- Sum of `Δ_U` and `Δ_S` equals `2 T`. -/
theorem delta_two_add_delta_zero (p : Fin 3 → ℝ) : delta 2 p + delta 0 p = 2 * p 1 := by
  rw [delta_two, delta_zero]; ring

/-- Sum of `Δ_S` and `Δ_T` equals `2 U`. -/
theorem delta_zero_add_delta_one (p : Fin 3 → ℝ) : delta 0 p + delta 1 p = 2 * p 2 := by
  rw [delta_zero, delta_one]; ring

/-- Any two distinct shifted-energy divisors sum to twice the remaining Mandelstam variable. -/
theorem delta_add_delta_eq_two_mul (p : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : delta i p + delta j p = 2 * p k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [delta_zero, delta_one, delta_two] <;> ring

/-- `Δ_S` in Grassmannian coordinates equals `-2 c_{01} c_{23}`. -/
theorem delta_zero_mandelstamFromSkew (c : Matrix (Fin 4) (Fin 4) ℝ) :
    delta 0 (mandelstamFromSkew c) = -2 * (c 0 1 * c 2 3) := by
  simp only [delta_zero, mandelstamFromSkew_zero, mandelstamFromSkew_one,
    mandelstamFromSkew_two]
  ring

/-- `Δ_T` in Grassmannian coordinates equals `-2 c_{03} c_{12}`. -/
theorem delta_one_mandelstamFromSkew (c : Matrix (Fin 4) (Fin 4) ℝ) :
    delta 1 (mandelstamFromSkew c) = -2 * (c 0 3 * c 1 2) := by
  simp only [delta_one, mandelstamFromSkew_zero, mandelstamFromSkew_one,
    mandelstamFromSkew_two]
  ring

/-- `Δ_U` in Grassmannian coordinates equals `2 c_{02} c_{13}`. -/
theorem delta_two_mandelstamFromSkew (c : Matrix (Fin 4) (Fin 4) ℝ) :
    delta 2 (mandelstamFromSkew c) = 2 * (c 0 2 * c 1 3) := by
  simp only [delta_two, mandelstamFromSkew_zero, mandelstamFromSkew_one,
    mandelstamFromSkew_two]
  ring

/-- `sigma` viewed as a continuous linear functional on `Fin 3 → ℝ`. -/
def sigmaCLM : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2

/-- `sigmaCLM` evaluates to `sigma`. -/
@[simp]
theorem sigmaCLM_apply (v : Fin 3 → ℝ) : sigmaCLM v = sigma v := by
  simp [sigmaCLM, sigma_def]

/-- `delta i` viewed as a continuous linear functional on `Fin 3 → ℝ`. -/
def deltaCLM (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  sigmaCLM - (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

/-- `deltaCLM i` evaluates to `delta i`. -/
@[simp]
theorem deltaCLM_apply (i : Fin 3) (v : Fin 3 → ℝ) : deltaCLM i v = delta i v := by
  simp [deltaCLM, delta_def]

/-- The open positive chamber where `Σ > 0` and every shifted-energy divisor `Δ_i > 0`. -/
def IsPositiveChamber (p : Fin 3 → ℝ) : Prop :=
  0 < sigma p ∧ ∀ i : Fin 3, 0 < delta i p

/-- Characterization of `IsPositiveChamber`. -/
theorem isPositiveChamber_iff (p : Fin 3 → ℝ) :
    IsPositiveChamber p ↔ 0 < sigma p ∧ ∀ i : Fin 3, 0 < delta i p := by
  rw [IsPositiveChamber]

/-- `Σ > 0` on the positive chamber. -/
theorem IsPositiveChamber.sigma_pos {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) : 0 < sigma p :=
  hp.1

/-- `Σ ≠ 0` on the positive chamber. -/
theorem IsPositiveChamber.sigma_ne_zero {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    sigma p ≠ 0 :=
  hp.sigma_pos.ne'

/-- Every `Δ_i > 0` on the positive chamber. -/
theorem IsPositiveChamber.delta_pos {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (i : Fin 3) :
    0 < delta i p :=
  hp.2 i

/-- Every `Δ_i ≠ 0` on the positive chamber. -/
theorem IsPositiveChamber.delta_ne_zero {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (i : Fin 3) :
    delta i p ≠ 0 :=
  (hp.delta_pos i).ne'

/-- Every Mandelstam coordinate `p_i` is strictly positive in the positive chamber. -/
theorem IsPositiveChamber.coord_pos {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (i : Fin 3) :
    0 < p i := by
  fin_cases i <;> dsimp
  · have h := add_pos (hp.delta_pos 1) (hp.delta_pos 2)
    rw [delta_one_add_delta_two] at h; linarith
  · have h := add_pos (hp.delta_pos 2) (hp.delta_pos 0)
    rw [delta_two_add_delta_zero] at h; linarith
  · have h := add_pos (hp.delta_pos 0) (hp.delta_pos 1)
    rw [delta_zero_add_delta_one] at h; linarith

/-- Every Mandelstam coordinate `p_i` is nonzero in the positive chamber. -/
theorem IsPositiveChamber.coord_ne_zero {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (i : Fin 3) :
    p i ≠ 0 :=
  (hp.coord_pos i).ne'

/-- Scaling by `λ > 0` preserves `IsPositiveChamber`. -/
theorem IsPositiveChamber.smul {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) {lam : ℝ}
    (hlam : 0 < lam) : IsPositiveChamber (lam • p) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [sigma_smul]; exact mul_pos hlam hp.sigma_pos
  · rw [delta_smul]; exact mul_pos hlam (hp.delta_pos i)

/-- Permuting coordinates preserves `IsPositiveChamber`. -/
theorem IsPositiveChamber.perm {p : Fin 3 → ℝ} (hp : IsPositiveChamber p)
    (σ : Equiv.Perm (Fin 3)) : IsPositiveChamber (p ∘ σ) := by
  have hsig : sigma (p ∘ σ) = sigma p := by
    simp only [sigma_eq_sum, Function.comp_apply, Equiv.sum_comp]
  refine ⟨hsig.symm ▸ hp.sigma_pos, fun i ↦ ?_⟩
  have hdel : delta i (p ∘ σ) = delta (σ i) p := by simp [delta_def, hsig]
  rw [hdel]
  exact hp.delta_pos (σ i)

/-- Cyclic permutation preserves `IsPositiveChamber`. -/
theorem IsPositiveChamber.cyc {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    IsPositiveChamber ![p 1, p 2, p 0] := by
  refine ⟨?_, fun i ↦ ?_⟩
  · have hsig : sigma ![p 1, p 2, p 0] = sigma p := by simp [sigma_def]; ring
    rw [hsig]; exact hp.sigma_pos
  · fin_cases i <;> dsimp
    · rw [show delta 0 ![p 1, p 2, p 0] = delta 1 p by simp [delta_zero, delta_one]; ring]
      exact hp.delta_pos 1
    · rw [show delta 1 ![p 1, p 2, p 0] = delta 2 p by simp [delta_one, delta_two]; ring]
      exact hp.delta_pos 2
    · rw [show delta 2 ![p 1, p 2, p 0] = delta 0 p by simp [delta_two, delta_zero]; ring]
      exact hp.delta_pos 0

/-- The positive chamber `{p | IsPositiveChamber p}` is open in `Fin 3 → ℝ`. -/
theorem isOpen_positiveChamber : IsOpen {p : Fin 3 → ℝ | IsPositiveChamber p} := by
  have hset : {p : Fin 3 → ℝ | IsPositiveChamber p} =
      {p | 0 < sigmaCLM p} ∩ ⋂ i : Fin 3, {p | 0 < deltaCLM i p} := by
    ext p; simp [isPositiveChamber_iff]
  rw [hset]
  exact (isOpen_lt continuous_const sigmaCLM.continuous).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (deltaCLM i).continuous)

/-- Non-vacuity witness `![1, 1, 1]` inside `IsPositiveChamber`. -/
theorem isPositiveChamber_ones : IsPositiveChamber ![1, 1, 1] := by
  refine ⟨?_, fun i ↦ ?_⟩
  · simp [sigma_def]; norm_num
  · fin_cases i <;> simp

/-- Non-vacuity witness `![2, 3, 4]` inside `IsPositiveChamber`. -/
theorem isPositiveChamber_two_three_four : IsPositiveChamber ![2, 3, 4] := by
  refine ⟨?_, fun i ↦ ?_⟩
  · simp [sigma_def]; norm_num
  · fin_cases i <;> simp <;> norm_num

/-- Non-vacuity of the Grassmannian skew-symmetric parameterization inside `IsPositiveChamber`. -/
theorem isPositiveChamber_mandelstamFromSkew_witness :
    IsPositiveChamber (mandelstamFromSkew witnessSkewMatrix) := by
  rw [mandelstamFromSkew_witnessSkewMatrix]
  exact isPositiveChamber_two_three_four

/-- Normalized barycentric coordinates `(S~, T~, U~) = (Δ_S / Σ, Δ_T / Σ, Δ_U / Σ)`. -/
def barycentricFun (p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  delta i p / sigma p

/-- Definitional equation for `barycentricFun`. -/
theorem barycentricFun_def (p : Fin 3 → ℝ) : barycentricFun p = fun i ↦ delta i p / sigma p := by
  funext i; rw [barycentricFun]

/-- Evaluation of `barycentricFun`. -/
@[simp]
theorem barycentricFun_apply (p : Fin 3 → ℝ) (i : Fin 3) :
    barycentricFun p i = delta i p / sigma p := by
  rw [barycentricFun]

/-- Each barycentric coordinate is strictly positive in the positive chamber. -/
theorem barycentricFun_pos {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (i : Fin 3) :
    0 < barycentricFun p i :=
  div_pos (hp.delta_pos i) hp.sigma_pos

/-- Each barycentric coordinate is nonnegative when `Σ > 0` and all `Δ_i ≥ 0`. -/
theorem barycentricFun_nonneg {p : Fin 3 → ℝ} (hσ : 0 < sigma p) (hΔ : ∀ i, 0 ≤ delta i p)
    (i : Fin 3) : 0 ≤ barycentricFun p i :=
  div_nonneg (hΔ i) hσ.le

/-- Barycentric coordinates sum to `1` whenever `Σ ≠ 0`. -/
theorem barycentricFun_sum_eq_one {p : Fin 3 → ℝ} (hσ : sigma p ≠ 0) :
    ∑ i : Fin 3, barycentricFun p i = 1 := by
  simp only [barycentricFun_apply, ← Finset.sum_div]
  rw [sum_delta_eq_sigma, div_self hσ]

/-- Expanded sum `S~ + T~ + U~ = 1` whenever `Σ ≠ 0`. -/
theorem barycentricFun_add_eq_one {p : Fin 3 → ℝ} (hσ : sigma p ≠ 0) :
    barycentricFun p 0 + barycentricFun p 1 + barycentricFun p 2 = 1 := by
  rw [← Fin.sum_univ_three, barycentricFun_sum_eq_one hσ]

/-- Projective invariance of barycentric coordinates under nonzero rescaling. -/
theorem barycentricFun_smul {p : Fin 3 → ℝ} {lam : ℝ} (hlam : lam ≠ 0) :
    barycentricFun (lam • p) = barycentricFun p := by
  ext i
  simp only [barycentricFun_apply, delta_smul, sigma_smul]
  exact mul_div_mul_left (delta i p) (sigma p) hlam

/-- The projective triangle point `barycentricFun p` packaged as an element of
`Convexity.StdSimplex ℝ (Fin 3)`. -/
def barycentricSimplex (p : Fin 3 → ℝ) (hσ : 0 < sigma p) (hΔ : ∀ i, 0 ≤ delta i p) :
    Convexity.StdSimplex ℝ (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm (barycentricFun p)
  nonneg i := by simpa using barycentricFun_nonneg hσ hΔ i
  total := by simpa [Finsupp.sum_fintype] using barycentricFun_sum_eq_one hσ.ne'

/-- Coordinates of `barycentricSimplex` agree with `barycentricFun`. -/
@[simp]
theorem barycentricSimplex_apply (p : Fin 3 → ℝ) (hσ : 0 < sigma p)
    (hΔ : ∀ i, 0 ≤ delta i p) (i : Fin 3) :
    (barycentricSimplex p hσ hΔ).weights i = barycentricFun p i := by
  simp [barycentricSimplex]

/-- `barycentricFun p` lies in the image of `Convexity.StdSimplex ℝ (Fin 3)`. -/
theorem barycentricFun_mem_range_weights {p : Fin 3 → ℝ} (hσ : 0 < sigma p)
    (hΔ : ∀ i, 0 ≤ delta i p) :
    barycentricFun p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ ⇑t.weights) :=
  ⟨barycentricSimplex p hσ hΔ, by ext i; simp⟩

/-- Figure 1 vertex dictionary: `barycentricFun p i = 1` iff the factorization coordinate
`p i = 0`. -/
theorem barycentricFun_eq_one_iff {p : Fin 3 → ℝ} (hσ : sigma p ≠ 0) (i : Fin 3) :
    barycentricFun p i = 1 ↔ p i = 0 := by
  rw [barycentricFun_apply, div_eq_one_iff_eq hσ, delta_def]
  constructor <;> intro h <;> linarith

/-- Vanishing of a barycentric coordinate corresponds to the shifted-energy divisor `Δ_i = 0`. -/
theorem barycentricFun_eq_zero_iff {p : Fin 3 → ℝ} (hσ : sigma p ≠ 0) (i : Fin 3) :
    barycentricFun p i = 0 ↔ delta i p = 0 := by
  rw [barycentricFun_apply, div_eq_zero_iff, or_iff_left hσ]

/-- At the vertex `S~ = 1` of the closed projective triangle, `T~ = 0` and `U~ = 0`. -/
theorem barycentricFun_zero_eq_one_imp {p : Fin 3 → ℝ} (hσ : 0 < sigma p)
    (hΔ : ∀ j, 0 ≤ delta j p) (h0 : barycentricFun p 0 = 1) :
    barycentricFun p 1 = 0 ∧ barycentricFun p 2 = 0 := by
  have h1 := barycentricFun_nonneg hσ hΔ 1
  have h2 := barycentricFun_nonneg hσ hΔ 2
  have hsum := barycentricFun_add_eq_one hσ.ne'
  rw [h0] at hsum
  constructor <;> linarith

/-- Figure 1 vertex characterization in `Convexity.StdSimplex ℝ (Fin 3)`: `barycentricSimplex`
equals the `i`-th vertex iff `p i = 0`. -/
theorem barycentricSimplex_eq_single_iff {p : Fin 3 → ℝ} (hσ : 0 < sigma p)
    (hΔ : ∀ j, 0 ≤ delta j p) (i : Fin 3) :
    barycentricSimplex p hσ hΔ = Convexity.StdSimplex.single i ↔ p i = 0 := by
  constructor
  · intro h
    rw [← barycentricFun_eq_one_iff hσ.ne' i, ← barycentricSimplex_apply p hσ hΔ i, h]
    simp
  · intro hpi
    have hi : barycentricFun p i = 1 := (barycentricFun_eq_one_iff hσ.ne' i).mpr hpi
    have hsum := barycentricFun_add_eq_one hσ.ne'
    ext j
    simp only [barycentricSimplex_apply, Convexity.StdSimplex.weights_single]
    by_cases hij : j = i
    · subst hij; simpa using hi
    · have h0 := barycentricFun_nonneg hσ hΔ 0
      have h1 := barycentricFun_nonneg hσ hΔ 1
      have h2 := barycentricFun_nonneg hσ hΔ 2
      rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hij h.symm).elim]
      fin_cases i <;> fin_cases j <;> dsimp at hi hij ⊢
      · exact (hij rfl).elim
      · linarith
      · linarith
      · linarith
      · exact (hij rfl).elim
      · linarith
      · linarith
      · linarith
      · exact (hij rfl).elim

/-- Figure 1 opposite-edge dictionary for `Δ_S`: `T~ + U~ = 1 ↔ Δ_S = 0`. -/
theorem barycentricFun_one_add_two_eq_one_iff {p : Fin 3 → ℝ} (hσ : sigma p ≠ 0) :
    barycentricFun p 1 + barycentricFun p 2 = 1 ↔ delta 0 p = 0 := by
  have hsum := barycentricFun_add_eq_one hσ
  rw [← barycentricFun_eq_zero_iff hσ 0]
  constructor <;> intro h <;> linarith

/-- Figure 1 opposite-edge dictionary for `Δ_T`: `U~ + S~ = 1 ↔ Δ_T = 0`. -/
theorem barycentricFun_two_add_zero_eq_one_iff {p : Fin 3 → ℝ} (hσ : sigma p ≠ 0) :
    barycentricFun p 2 + barycentricFun p 0 = 1 ↔ delta 1 p = 0 := by
  have hsum := barycentricFun_add_eq_one hσ
  rw [← barycentricFun_eq_zero_iff hσ 1]
  constructor <;> intro h <;> linarith

/-- Figure 1 opposite-edge dictionary for `Δ_U`: `S~ + T~ = 1 ↔ Δ_U = 0`. -/
theorem barycentricFun_zero_add_one_eq_one_iff {p : Fin 3 → ℝ} (hσ : sigma p ≠ 0) :
    barycentricFun p 0 + barycentricFun p 1 = 1 ↔ delta 2 p = 0 := by
  have hsum := barycentricFun_add_eq_one hσ
  rw [← barycentricFun_eq_zero_iff hσ 2]
  constructor <;> intro h <;> linarith

/-- Relative-boundary characterization via `TauCeti.stdSimplexBoundary`: `barycentricFun p` lies
on the boundary iff some shifted-energy divisor `Δ_i` vanishes. -/
theorem barycentricFun_mem_stdSimplexBoundary_iff {p : Fin 3 → ℝ} (hσ : 0 < sigma p)
    (hΔ : ∀ i, 0 ≤ delta i p) :
    barycentricFun p ∈ TauCeti.stdSimplexBoundary (Fin 3) ↔ ∃ i : Fin 3, delta i p = 0 := by
  rw [TauCeti.mem_stdSimplexBoundary, and_iff_right (barycentricFun_mem_range_weights hσ hΔ)]
  exact exists_congr fun i ↦ barycentricFun_eq_zero_iff hσ.ne' i

end MandelstamAndChamber

section GeneratingPotential

/-- Four-point generating potential `Φ_4(S, T, U) = (1/2) log (Σ^3 / (Δ_S Δ_T Δ_U))`. -/
def phi4 (p : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (sigma p ^ 3 / (delta 0 p * delta 1 p * delta 2 p))

/-- Definitional equation for `phi4`. -/
theorem phi4_def (p : Fin 3 → ℝ) :
    phi4 p = (1 / 2 : ℝ) * Real.log (sigma p ^ 3 / (delta 0 p * delta 1 p * delta 2 p)) := by
  rw [phi4]

/-- Generating potential on projective triangle coordinates `-(1/2) log (q_0 q_1 q_2)`. -/
def phi4Triangle (q : Fin 3 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (q 0 * q 1 * q 2)

/-- Definitional equation for `phi4Triangle`. -/
theorem phi4Triangle_def (q : Fin 3 → ℝ) :
    phi4Triangle q = -(1 / 2 : ℝ) * Real.log (q 0 * q 1 * q 2) := by
  rw [phi4Triangle]

/-- On the positive chamber, `phi4 p` equals `phi4Triangle (barycentricFun p)`. -/
theorem phi4_eq_phi4Triangle {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    phi4 p = phi4Triangle (barycentricFun p) := by
  rw [phi4_def, phi4Triangle_def]
  have hσ := hp.sigma_ne_zero
  have hprod :
      barycentricFun p 0 * barycentricFun p 1 * barycentricFun p 2 =
        (sigma p ^ 3 / (delta 0 p * delta 1 p * delta 2 p))⁻¹ := by
    simp only [barycentricFun_apply]
    field_simp
  rw [hprod, Real.log_inv]; ring

/-- Additive logarithmic expansion of `phi4` on the positive chamber. -/
theorem phi4_eq_log_sum {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    phi4 p = (1 / 2 : ℝ) * (3 * Real.log (sigma p) -
      Real.log (delta 0 p) - Real.log (delta 1 p) - Real.log (delta 2 p)) := by
  have hσ := hp.sigma_ne_zero
  have h0 := hp.delta_ne_zero 0
  have h1 := hp.delta_ne_zero 1
  have h2 := hp.delta_ne_zero 2
  have h01 := mul_ne_zero h0 h1
  have h012 := mul_ne_zero h01 h2
  rw [phi4_def, Real.log_div (pow_ne_zero 3 hσ) h012, Real.log_pow,
    Real.log_mul h01 h2, Real.log_mul h0 h1]
  push_cast; ring

/-- Degree-zero homogeneity of `phi4`: `Φ_4(λ S, λ T, λ U) = Φ_4(S, T, U)` for `λ ≠ 0`. -/
theorem phi4_smul_eq {p : Fin 3 → ℝ} {lam : ℝ} (hlam : lam ≠ 0) :
    phi4 (lam • p) = phi4 p := by
  simp only [phi4_def, sigma_smul, delta_smul]
  have hr :
      (lam * sigma p) ^ 3 / (lam * delta 0 p * (lam * delta 1 p) * (lam * delta 2 p)) =
        sigma p ^ 3 / (delta 0 p * delta 1 p * delta 2 p) := by
    field_simp
  rw [hr]

/-- Full `S_3` permutation invariance of `phi4`. -/
theorem phi4_perm (p : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) : phi4 (p ∘ σ) = phi4 p := by
  have hsig : sigma (p ∘ σ) = sigma p := by
    simp only [sigma_eq_sum, Function.comp_apply, Equiv.sum_comp]
  have hprod :
      delta 0 (p ∘ σ) * delta 1 (p ∘ σ) * delta 2 (p ∘ σ) =
        delta 0 p * delta 1 p * delta 2 p := by
    have hdel : ∀ i : Fin 3, delta i (p ∘ σ) = delta (σ i) p := fun i ↦ by
      simp [delta_def, hsig]
    rw [← Fin.prod_univ_three (fun i ↦ delta i (p ∘ σ)),
      ← Fin.prod_univ_three (fun i ↦ delta i p)]
    simpa [hdel] using Equiv.prod_comp σ (fun i ↦ delta i p)
  rw [phi4_def, phi4_def, hsig, hprod]

/-- Cyclic invariance `Φ_4(T, U, S) = Φ_4(S, T, U)`. -/
theorem phi4_cyc (p : Fin 3 → ℝ) : phi4 ![p 1, p 2, p 0] = phi4 p := by
  have hsig : sigma ![p 1, p 2, p 0] = sigma p := by simp [sigma_def]; ring
  have h0 : delta 0 ![p 1, p 2, p 0] = delta 1 p := by simp [delta_zero, delta_one]; ring
  have h1 : delta 1 ![p 1, p 2, p 0] = delta 2 p := by simp [delta_one, delta_two]; ring
  have h2 : delta 2 ![p 1, p 2, p 0] = delta 0 p := by simp [delta_two, delta_zero]; ring
  rw [phi4_def, phi4_def, hsig, h0, h1, h2]
  ring_nf

/-- `sigma` has Fréchet derivative `sigmaCLM` everywhere. -/
theorem hasFDerivAt_sigma (p : Fin 3 → ℝ) : HasFDerivAt sigma sigmaCLM p := by
  have h : sigma = fun q ↦ sigmaCLM q := funext fun q ↦ (sigmaCLM_apply q).symm
  rw [h]
  exact sigmaCLM.hasFDerivAt

/-- `sigma` is everywhere differentiable. -/
theorem differentiableAt_sigma (p : Fin 3 → ℝ) : DifferentiableAt ℝ sigma p :=
  (hasFDerivAt_sigma p).differentiableAt

/-- Explicit Fréchet derivative of `sigma`. -/
@[simp]
theorem fderiv_sigma (p : Fin 3 → ℝ) : fderiv ℝ sigma p = sigmaCLM :=
  (hasFDerivAt_sigma p).fderiv

/-- `delta i` has Fréchet derivative `deltaCLM i` everywhere. -/
theorem hasFDerivAt_delta (i : Fin 3) (p : Fin 3 → ℝ) :
    HasFDerivAt (delta i) (deltaCLM i) p := by
  have h : delta i = fun q ↦ deltaCLM i q := funext fun q ↦ (deltaCLM_apply i q).symm
  rw [h]
  exact (deltaCLM i).hasFDerivAt

/-- `delta i` is everywhere differentiable. -/
theorem differentiableAt_delta (i : Fin 3) (p : Fin 3 → ℝ) : DifferentiableAt ℝ (delta i) p :=
  (hasFDerivAt_delta i p).differentiableAt

/-- Explicit Fréchet derivative of `delta i`. -/
@[simp]
theorem fderiv_delta (i : Fin 3) (p : Fin 3 → ℝ) : fderiv ℝ (delta i) p = deltaCLM i :=
  (hasFDerivAt_delta i p).fderiv

/-- `phi4` is `C^n` (including `C^ω`) at every point of the positive chamber. -/
theorem contDiffAt_phi4 {n : WithTop ℕ∞} {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    ContDiffAt ℝ n phi4 p := by
  have hσ := hp.sigma_ne_zero
  have h012 : delta 0 p * delta 1 p * delta 2 p ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hp.delta_ne_zero 0) (hp.delta_ne_zero 1)) (hp.delta_ne_zero 2)
  have hnum : ContDiffAt ℝ n (fun q : Fin 3 → ℝ ↦ sigmaCLM q ^ 3) p :=
    sigmaCLM.contDiff.contDiffAt.pow 3
  have hden :
      ContDiffAt ℝ n (fun q : Fin 3 → ℝ ↦ deltaCLM 0 q * deltaCLM 1 q * deltaCLM 2 q) p :=
    ((deltaCLM 0).contDiff.contDiffAt.mul (deltaCLM 1).contDiff.contDiffAt).mul
      (deltaCLM 2).contDiff.contDiffAt
  have hquot :
      ContDiffAt ℝ n
        (fun q : Fin 3 → ℝ ↦ sigmaCLM q ^ 3 / (deltaCLM 0 q * deltaCLM 1 q * deltaCLM 2 q)) p :=
    hnum.div hden (by simpa using h012)
  have hlog :
      ContDiffAt ℝ n
        (fun q : Fin 3 → ℝ ↦
          (1 / 2 : ℝ) *
            Real.log (sigmaCLM q ^ 3 / (deltaCLM 0 q * deltaCLM 1 q * deltaCLM 2 q))) p :=
    (contDiffAt_const (c := (1 / 2 : ℝ))).mul
      (hquot.log (div_ne_zero (pow_ne_zero 3 hσ) (by simpa using h012)))
  exact hlog.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [phi4_def])

/-- `phi4` is `C^n` on the open positive chamber. -/
theorem contDiffOn_phi4 {n : WithTop ℕ∞} :
    ContDiffOn ℝ n phi4 {p : Fin 3 → ℝ | IsPositiveChamber p} :=
  fun _ hp ↦ (contDiffAt_phi4 hp).contDiffWithinAt

/-- Explicit Fréchet derivative of `phi4` on the positive chamber. -/
theorem hasFDerivAt_phi4 {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    HasFDerivAt phi4
      ((1 / 2 : ℝ) •
        ((3 / sigma p) • sigmaCLM - ∑ i : Fin 3, (delta i p)⁻¹ • deltaCLM i))
      p := by
  have hls := (hasFDerivAt_sigma p).log hp.sigma_ne_zero
  have hl0 := (hasFDerivAt_delta 0 p).log (hp.delta_ne_zero 0)
  have hl1 := (hasFDerivAt_delta 1 p).log (hp.delta_ne_zero 1)
  have hl2 := (hasFDerivAt_delta 2 p).log (hp.delta_ne_zero 2)
  have hcomb := (((hls.const_mul 3).sub hl0).sub hl1).sub hl2 |>.const_mul (1 / 2 : ℝ)
  have heq :
      (fun q ↦ (1 / 2 : ℝ) * (3 * Real.log (sigma q) -
          Real.log (delta 0 q) - Real.log (delta 1 q) - Real.log (delta 2 q))) =ᶠ[𝓝 p]
        phi4 := by
    filter_upwards [isOpen_positiveChamber.mem_nhds hp] with q hq
    exact (phi4_eq_log_sum hq).symm
  have hder :
      (1 / 2 : ℝ) •
          ((3 : ℝ) • ((sigma p)⁻¹ • sigmaCLM) -
            (delta 0 p)⁻¹ • deltaCLM 0 -
            (delta 1 p)⁻¹ • deltaCLM 1 -
            (delta 2 p)⁻¹ • deltaCLM 2) =
        (1 / 2 : ℝ) •
          ((3 / sigma p) • sigmaCLM - ∑ i : Fin 3, (delta i p)⁻¹ • deltaCLM i) := by
    ext v; simp [Fin.sum_univ_three, div_eq_mul_inv]; ring
  rw [hder] at hcomb
  exact hcomb.congr_of_eventuallyEq heq.symm

/-- `phi4` is differentiable at every point of the positive chamber. -/
theorem differentiableAt_phi4 {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    DifferentiableAt ℝ phi4 p :=
  (hasFDerivAt_phi4 hp).differentiableAt

/-- Explicit Fréchet derivative of `phi4` evaluated on a tangent vector `v`. -/
theorem fderiv_phi4_apply {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (v : Fin 3 → ℝ) :
    fderiv ℝ phi4 p v =
      (1 / 2 : ℝ) * ((3 / sigma p) * sigma v - ∑ i : Fin 3, (delta i p)⁻¹ * delta i v) := by
  rw [(hasFDerivAt_phi4 hp).fderiv]
  simp [Fin.sum_univ_three]

/-- Explicit directional derivative of `phi4` along `v` inside the positive chamber. -/
theorem lineDeriv_phi4 {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) (v : Fin 3 → ℝ) :
    lineDeriv ℝ phi4 p v =
      (1 / 2 : ℝ) * ((3 / sigma p) * sigma v - ∑ i : Fin 3, (delta i p)⁻¹ * delta i v) := by
  rw [(differentiableAt_phi4 hp).lineDeriv_eq_fderiv, fderiv_phi4_apply hp v]

/-- `phi4Triangle` is `C^n` whenever all three coordinates are nonzero. -/
theorem contDiffAt_phi4Triangle {n : WithTop ℕ∞} {q : Fin 3 → ℝ} (hq0 : q 0 ≠ 0)
    (hq1 : q 1 ≠ 0) (hq2 : q 2 ≠ 0) : ContDiffAt ℝ n phi4Triangle q := by
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.contDiffAt
    (n := n) (x := q)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.contDiffAt
    (n := n) (x := q)
  have hp2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.contDiffAt
    (n := n) (x := q)
  have hlog :
      ContDiffAt ℝ n (fun r : Fin 3 → ℝ ↦ -(1 / 2 : ℝ) * Real.log (r 0 * r 1 * r 2)) q :=
    (contDiffAt_const (c := -(1 / 2 : ℝ))).mul
      (((hp0.mul hp1).mul hp2).log (mul_ne_zero (mul_ne_zero hq0 hq1) hq2))
  exact hlog.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp [phi4Triangle_def])

/-- Explicit Fréchet derivative of `phi4Triangle` whenever `q 0, q 1, q 2 ≠ 0`. -/
theorem hasFDerivAt_phi4Triangle {q : Fin 3 → ℝ} (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0)
    (hq2 : q 2 ≠ 0) :
    HasFDerivAt phi4Triangle
      (-(1 / 2 : ℝ) •
        ∑ i : Fin 3, (q i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
      q := by
  have hl0 :
      HasFDerivAt (fun r : Fin 3 → ℝ ↦ Real.log (r 0))
        ((q 0)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.log hq0
  have hl1 :
      HasFDerivAt (fun r : Fin 3 → ℝ ↦ Real.log (r 1))
        ((q 1)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.log hq1
  have hl2 :
      HasFDerivAt (fun r : Fin 3 → ℝ ↦ Real.log (r 2))
        ((q 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.log hq2
  have hsum := ((hl0.add hl1).add hl2).const_mul (-(1 / 2 : ℝ))
  have hder :
      (-(1 / 2 : ℝ)) •
          ((q 0)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
            (q 1)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
            (q 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) =
        -(1 / 2 : ℝ) •
          ∑ i : Fin 3,
            (q i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i := by
    ext v; simp [Fin.sum_univ_three]
  rw [hder] at hsum
  have heq :
      (fun r : Fin 3 → ℝ ↦ -(1 / 2 : ℝ) * (Real.log (r 0) + Real.log (r 1) +
          Real.log (r 2))) =ᶠ[𝓝 q]
        phi4Triangle := by
    have hopen : IsOpen {r : Fin 3 → ℝ | r 0 ≠ 0 ∧ r 1 ≠ 0 ∧ r 2 ≠ 0} :=
      (isOpen_compl_singleton.preimage (continuous_apply 0)).inter
        ((isOpen_compl_singleton.preimage (continuous_apply 1)).inter
          (isOpen_compl_singleton.preimage (continuous_apply 2)))
    filter_upwards [hopen.mem_nhds ⟨hq0, hq1, hq2⟩] with r hr
    rw [phi4Triangle_def, Real.log_mul (mul_ne_zero hr.1 hr.2.1) hr.2.2, Real.log_mul hr.1 hr.2.1]
  exact hsum.congr_of_eventuallyEq heq.symm

/-- `phi4Triangle` is differentiable whenever `0 < q 0`, `0 < q 1`, and `0 < q 2`. -/
theorem differentiableAt_phi4Triangle {q : Fin 3 → ℝ} (hq0 : 0 < q 0) (hq1 : 0 < q 1)
    (hq2 : 0 < q 2) : DifferentiableAt ℝ phi4Triangle q :=
  (hasFDerivAt_phi4Triangle hq0.ne' hq1.ne' hq2.ne').differentiableAt

/-- Fréchet derivative of `phi4Triangle` evaluated on a tangent vector `v`. -/
theorem fderiv_phi4Triangle_apply {q v : Fin 3 → ℝ} (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0)
    (hq2 : q 2 ≠ 0) :
    fderiv ℝ phi4Triangle q v = -(1 / 2 : ℝ) * ∑ i : Fin 3, (q i)⁻¹ * v i := by
  rw [(hasFDerivAt_phi4Triangle hq0 hq1 hq2).fderiv]
  simp [Fin.sum_univ_three]
  ring

end GeneratingPotential

section CanonicalForm

/-- Open two-dimensional projective triangle in `(S~, T~)` coordinates, with
`U~ = 1 - S~ - T~`. -/
def openTriangle2D : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ 0 < 1 - q.1 - q.2}

/-- Definitional equation for `openTriangle2D`. -/
theorem openTriangle2D_def :
    openTriangle2D = {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ 0 < 1 - q.1 - q.2} := by
  rw [openTriangle2D]

/-- Membership characterization for `openTriangle2D`. -/
@[simp]
theorem mem_openTriangle2D {q : ℝ × ℝ} :
    q ∈ openTriangle2D ↔ 0 < q.1 ∧ 0 < q.2 ∧ 0 < 1 - q.1 - q.2 :=
  Iff.rfl

/-- `openTriangle2D` is open in `ℝ × ℝ`. -/
theorem isOpen_openTriangle2D : IsOpen openTriangle2D :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_const ((continuous_const.sub continuous_fst).sub continuous_snd)))

/-- Any positive-chamber point projects to `(barycentricFun p 0, barycentricFun p 1)` in
`openTriangle2D`. -/
theorem barycentricPair_mem_openTriangle2D {p : Fin 3 → ℝ} (hp : IsPositiveChamber p) :
    (barycentricFun p 0, barycentricFun p 1) ∈ openTriangle2D := by
  refine ⟨barycentricFun_pos hp 0, barycentricFun_pos hp 1, ?_⟩
  have hsum := barycentricFun_add_eq_one hp.sigma_ne_zero
  rw [show 1 - barycentricFun p 0 - barycentricFun p 1 = barycentricFun p 2 by linarith]
  exact barycentricFun_pos hp 2

/-- Canonical logarithmic 2-form `Ω_4 = (S~ T~ U~)⁻¹ dS~ ∧ dT~` on the projective triangle. -/
def omega4 (q : ℝ × ℝ) : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (q.1 * q.2 * (1 - q.1 - q.2))⁻¹ • ((Prod.realPlaneDx q).wedge (Prod.realPlaneDy q))

/-- Definitional equation for `omega4`. -/
theorem omega4_def (q : ℝ × ℝ) :
    omega4 q =
      (q.1 * q.2 * (1 - q.1 - q.2))⁻¹ • ((Prod.realPlaneDx q).wedge (Prod.realPlaneDy q)) := by
  rw [omega4]

/-- Evaluation of `omega4` on an ordered pair `![v, w]` of tangent vectors. -/
@[simp]
theorem omega4_apply (q v w : ℝ × ℝ) :
    omega4 q ![v, w] = (q.1 * q.2 * (1 - q.1 - q.2))⁻¹ * (v.1 * w.2 - w.1 * v.2) := by
  rw [omega4_def]
  simp [ContinuousAlternatingMap.wedge_apply_one_one, smul_eq_mul]

/-- Logarithmic 1-form `d log (S~ / U~)` on `ℝ × ℝ`. -/
def dlogRatio1 (q : ℝ × ℝ) : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  extDeriv
    (fun r : ℝ × ℝ ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0)
        (Real.log (r.1 / (1 - r.1 - r.2))))
    q

/-- Definitional equation for `dlogRatio1`. -/
theorem dlogRatio1_def (q : ℝ × ℝ) :
    dlogRatio1 q =
      extDeriv
        (fun r : ℝ × ℝ ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0)
            (Real.log (r.1 / (1 - r.1 - r.2))))
        q := by
  rw [dlogRatio1]

/-- Logarithmic 1-form `d log (T~ / U~)` on `ℝ × ℝ`. -/
def dlogRatio2 (q : ℝ × ℝ) : (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  extDeriv
    (fun r : ℝ × ℝ ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0)
        (Real.log (r.2 / (1 - r.1 - r.2))))
    q

/-- Definitional equation for `dlogRatio2`. -/
theorem dlogRatio2_def (q : ℝ × ℝ) :
    dlogRatio2 q =
      extDeriv
        (fun r : ℝ × ℝ ↦
          ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ × ℝ) (Fin 0)
            (Real.log (r.2 / (1 - r.1 - r.2))))
        q := by
  rw [dlogRatio2]

private theorem hasFDerivAt_one_sub_fst_sub_snd (q : ℝ × ℝ) :
    HasFDerivAt (fun r : ℝ × ℝ ↦ 1 - r.1 - r.2)
      (-(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  have hc := ((hasFDerivAt_const (1 : ℝ) q).sub (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).sub
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hder :
      (0 - ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) =
        -(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    apply ContinuousLinearMap.ext; intro v; simp; ring
  rwa [hder] at hc

private theorem hasFDerivAt_log_ratio1 {q : ℝ × ℝ} (hq : q ∈ openTriangle2D) :
    HasFDerivAt (fun r : ℝ × ℝ ↦ Real.log (r.1 / (1 - r.1 - r.2)))
      ((q.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 - q.1 - q.2)⁻¹ •
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
      q := by
  have h1 :
      HasFDerivAt (fun r : ℝ × ℝ ↦ Real.log r.1)
        ((q.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).log hq.1.ne'
  have h2 := (hasFDerivAt_one_sub_fst_sub_snd q).log hq.2.2.ne'
  have hsub := h1.sub h2
  have heq :
      (fun r : ℝ × ℝ ↦ Real.log r.1 - Real.log (1 - r.1 - r.2)) =ᶠ[𝓝 q]
        (fun r : ℝ × ℝ ↦ Real.log (r.1 / (1 - r.1 - r.2))) := by
    filter_upwards [isOpen_openTriangle2D.mem_nhds hq] with r hr
    exact (Real.log_div hr.1.ne' hr.2.2.ne').symm
  have hder :
      (q.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (1 - q.1 - q.2)⁻¹ •
            (-(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        (q.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 - q.1 - q.2)⁻¹ •
            (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    apply ContinuousLinearMap.ext; intro v; simp; ring
  rw [hder] at hsub
  exact hsub.congr_of_eventuallyEq heq.symm

private theorem hasFDerivAt_log_ratio2 {q : ℝ × ℝ} (hq : q ∈ openTriangle2D) :
    HasFDerivAt (fun r : ℝ × ℝ ↦ Real.log (r.2 / (1 - r.1 - r.2)))
      ((q.2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (1 - q.1 - q.2)⁻¹ •
          (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
      q := by
  have h1 :
      HasFDerivAt (fun r : ℝ × ℝ ↦ Real.log r.2)
        ((q.2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).log hq.2.1.ne'
  have h2 := (hasFDerivAt_one_sub_fst_sub_snd q).log hq.2.2.ne'
  have hsub := h1.sub h2
  have heq :
      (fun r : ℝ × ℝ ↦ Real.log r.2 - Real.log (1 - r.1 - r.2)) =ᶠ[𝓝 q]
        (fun r : ℝ × ℝ ↦ Real.log (r.2 / (1 - r.1 - r.2))) := by
    filter_upwards [isOpen_openTriangle2D.mem_nhds hq] with r hr
    exact (Real.log_div hr.2.1.ne' hr.2.2.ne').symm
  have hder :
      (q.2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ -
          (1 - q.1 - q.2)⁻¹ •
            (-(ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        (q.2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (1 - q.1 - q.2)⁻¹ •
            (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    apply ContinuousLinearMap.ext; intro v; simp; ring
  rw [hder] at hsub
  exact hsub.congr_of_eventuallyEq heq.symm

/-- Evaluation of `dlogRatio1` on `openTriangle2D`. -/
theorem dlogRatio1_apply {q : ℝ × ℝ} (hq : q ∈ openTriangle2D) (v : ℝ × ℝ) :
    dlogRatio1 q ![v] = v.1 / q.1 + (v.1 + v.2) / (1 - q.1 - q.2) := by
  rw [dlogRatio1_def, extDeriv_constOfIsEmpty, (hasFDerivAt_log_ratio1 hq).fderiv]
  simp [div_eq_mul_inv]; ring

/-- Evaluation of `dlogRatio2` on `openTriangle2D`. -/
theorem dlogRatio2_apply {q : ℝ × ℝ} (hq : q ∈ openTriangle2D) (v : ℝ × ℝ) :
    dlogRatio2 q ![v] = v.2 / q.2 + (v.1 + v.2) / (1 - q.1 - q.2) := by
  rw [dlogRatio2_def, extDeriv_constOfIsEmpty, (hasFDerivAt_log_ratio2 hq).fderiv]
  simp [div_eq_mul_inv]; ring

/-- Canonical-form wedge identity on the open projective triangle:
`d log (S~ / U~) ∧ d log (T~ / U~) = Ω_4`. -/
theorem dlogRatio_wedge_eq_omega4 {q : ℝ × ℝ} (hq : q ∈ openTriangle2D) :
    (dlogRatio1 q).wedge (dlogRatio2 q) = omega4 q := by
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.wedge_apply_one_one, dlogRatio1_apply hq, dlogRatio1_apply hq,
    dlogRatio2_apply hq, dlogRatio2_apply hq, omega4_apply]
  have hx := hq.1.ne'
  have hy := hq.2.1.ne'
  have hu := hq.2.2.ne'
  field_simp; ring

/-- Canonical-density relation `Ω_4 = exp(2 Φ_4) dS~ ∧ dT~` on `openTriangle2D`. -/
theorem omega4_eq_exp_two_phi4 {q : ℝ × ℝ} (hq : q ∈ openTriangle2D) :
    omega4 q =
      Real.exp (2 * phi4Triangle ![q.1, q.2, 1 - q.1 - q.2]) •
        ((Prod.realPlaneDx q).wedge (Prod.realPlaneDy q)) := by
  have hpos : 0 < q.1 * q.2 * (1 - q.1 - q.2) := mul_pos (mul_pos hq.1 hq.2.1) hq.2.2
  have hexp :
      Real.exp (2 * phi4Triangle ![q.1, q.2, 1 - q.1 - q.2]) =
        (q.1 * q.2 * (1 - q.1 - q.2))⁻¹ := by
    rw [phi4Triangle_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show 2 * (-(1 / 2 : ℝ) * Real.log (q.1 * q.2 * (1 - q.1 - q.2))) =
        -Real.log (q.1 * q.2 * (1 - q.1 - q.2)) by ring, Real.exp_neg, Real.exp_log hpos]
  rw [omega4_def, hexp]

end CanonicalForm

section DirectionalOperators

/-- Channel directions in `(S, T, U)` coordinates: `0 ↦ (0, -1, 1)`, `1 ↦ (1, 0, -1)`,
`2 ↦ (-1, 1, 0)`. -/
def channelDir (i : Fin 3) : Fin 3 → ℝ :=
  ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] i

/-- Definitional equation for `channelDir`. -/
theorem channelDir_def (i : Fin 3) :
    channelDir i = ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]] i := by
  rw [channelDir]

/-- `S`-channel direction `(0, -1, 1)`. -/
@[simp]
theorem channelDir_zero : channelDir 0 = ![0, -1, 1] := by
  rw [channelDir]; rfl

/-- `T`-channel direction `(1, 0, -1)`. -/
@[simp]
theorem channelDir_one : channelDir 1 = ![1, 0, -1] := by
  rw [channelDir]; rfl

/-- `U`-channel direction `(-1, 1, 0)`. -/
@[simp]
theorem channelDir_two : channelDir 2 = ![-1, 1, 0] := by
  rw [channelDir]; rfl

/-- Barycentric edge-translation directions in `(S~, T~, U~)` coordinates:
`0 ↦ (0, 1, -1)`, `1 ↦ (-1, 0, 1)`, `2 ↦ (1, -1, 0)`. -/
def tildeDir (i : Fin 3) : Fin 3 → ℝ :=
  ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]] i

/-- Definitional equation for `tildeDir`. -/
theorem tildeDir_def (i : Fin 3) :
    tildeDir i = ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]] i := by
  rw [tildeDir]

/-- `S`-channel barycentric edge direction `(0, 1, -1)`. -/
@[simp]
theorem tildeDir_zero : tildeDir 0 = ![0, 1, -1] := by
  rw [tildeDir]; rfl

/-- `T`-channel barycentric edge direction `(-1, 0, 1)`. -/
@[simp]
theorem tildeDir_one : tildeDir 1 = ![-1, 0, 1] := by
  rw [tildeDir]; rfl

/-- `U`-channel barycentric edge direction `(1, -1, 0)`. -/
@[simp]
theorem tildeDir_two : tildeDir 2 = ![1, -1, 0] := by
  rw [tildeDir]; rfl

/-- `tildeDir i` is the negative of `channelDir i`. -/
theorem tildeDir_eq_neg_channelDir (i : Fin 3) : tildeDir i = -channelDir i := by
  ext j; fin_cases i <;> fin_cases j <;> simp

/-- Closure of the three channel directions: `channelDir 0 + channelDir 1 + channelDir 2 = 0`. -/
theorem channelDir_sum_eq_zero : channelDir 0 + channelDir 1 + channelDir 2 = 0 := by
  ext j; fin_cases j <;> simp

/-- Closure of the three barycentric edge directions:
`tildeDir 0 + tildeDir 1 + tildeDir 2 = 0`. -/
theorem tildeDir_sum_eq_zero : tildeDir 0 + tildeDir 1 + tildeDir 2 = 0 := by
  ext j; fin_cases j <;> simp

/-- Every channel direction preserves `Σ`: `sigma (channelDir i) = 0`. -/
@[simp]
theorem channelDir_sigma (i : Fin 3) : sigma (channelDir i) = 0 := by
  fin_cases i <;> simp [sigma_def]

/-- Components of `tildeDir i` sum to `0` (tangent to the plane `S~ + T~ + U~ = 1`). -/
@[simp]
theorem tildeDir_sum_entries (i : Fin 3) : ∑ j : Fin 3, tildeDir i j = 0 := by
  rw [Fin.sum_univ_three]; fin_cases i <;> simp

/-- The `i`-th entry of `tildeDir i` vanishes (moves parallel to the edge `Δ_i = 0`). -/
@[simp]
theorem tildeDir_self_entry (i : Fin 3) : tildeDir i i = 0 := by
  fin_cases i <;> simp

/-- The `i`-th entry of `channelDir i` vanishes. -/
@[simp]
theorem channelDir_self_entry (i : Fin 3) : channelDir i i = 0 := by
  fin_cases i <;> simp

/-- Action of `delta j` on `channelDir i`: `delta j (channelDir i) = 2 * tildeDir i j`. -/
@[simp]
theorem delta_channelDir (i j : Fin 3) : delta j (channelDir i) = 2 * tildeDir i j := by
  rw [delta_def, channelDir_sigma, zero_sub, tildeDir_eq_neg_channelDir, Pi.neg_apply]
  ring

/-- `delta i (channelDir i) = 0`. -/
theorem delta_self_channelDir (i : Fin 3) : delta i (channelDir i) = 0 := by
  simp

/-- Normalized channel directional derivative `D_i f = (2 / Σ) ∂_{channelDir i} f`. -/
def channelOp (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (2 / sigma p) * lineDeriv ℝ f p (channelDir i)

/-- Definitional equation for `channelOp`. -/
theorem channelOp_def (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) :
    channelOp i f p = (2 / sigma p) * lineDeriv ℝ f p (channelDir i) := by
  rw [channelOp]

/-- Barycentric-coordinate channel directional derivative
`D~_i g = (4 / Σ^2) ∂_{tildeDir i} g`. -/
def tildeChannelOp (i : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (sigmaVal : ℝ) (q : Fin 3 → ℝ) : ℝ :=
  (4 / sigmaVal ^ 2) * lineDeriv ℝ g q (tildeDir i)

/-- Definitional equation for `tildeChannelOp`. -/
theorem tildeChannelOp_def (i : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (sigmaVal : ℝ) (q : Fin 3 → ℝ) :
    tildeChannelOp i g sigmaVal q = (4 / sigmaVal ^ 2) * lineDeriv ℝ g q (tildeDir i) := by
  rw [tildeChannelOp]

/-- Evaluation of `channelOp` via the Fréchet derivative when `f` is differentiable at `p`. -/
theorem channelOp_eq_fderiv {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) (i : Fin 3) :
    channelOp i f p = (2 / sigma p) * fderiv ℝ f p (channelDir i) := by
  rw [channelOp_def, hf.lineDeriv_eq_fderiv]

/-- Computation of `channelOp` from a `HasLineDerivAt` witness. -/
theorem HasLineDerivAt.channelOp_eq {f : (Fin 3 → ℝ) → ℝ} {f' : ℝ} {p : Fin 3 → ℝ} {i : Fin 3}
    (hf : HasLineDerivAt ℝ f f' p (channelDir i)) :
    channelOp i f p = (2 / sigma p) * f' := by
  rw [channelOp_def, hf.lineDeriv]

/-- Computation of `channelOp` from a `HasFDerivAt` witness. -/
theorem HasFDerivAt.channelOp_eq {f : (Fin 3 → ℝ) → ℝ} {f' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} (hf : HasFDerivAt f f' p) (i : Fin 3) :
    channelOp i f p = (2 / sigma p) * f' (channelDir i) :=
  HasLineDerivAt.channelOp_eq (hf.hasLineDerivAt (channelDir i))

/-- Locality of `channelOp` on neighborhoods. -/
theorem channelOp_congr_nhds {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} (hfg : f =ᶠ[𝓝 p] g)
    (i : Fin 3) : channelOp i f p = channelOp i g p := by
  rw [channelOp_def, channelOp_def, hfg.lineDeriv_eq]

/-- Constant functions are annihilated by `channelOp i`. -/
@[simp]
theorem channelOp_const (c : ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    channelOp i (fun _ ↦ c) p = 0 := by
  rw [HasFDerivAt.channelOp_eq (hasFDerivAt_const c p) i]
  simp

/-- Additivity of `channelOp` for functions differentiable at `p`. -/
theorem channelOp_add {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 3) :
    channelOp i (fun q ↦ f q + g q) p = channelOp i f p + channelOp i g p := by
  change channelOp i (f + g) p = channelOp i f p + channelOp i g p
  rw [channelOp_eq_fderiv (hf.add hg), channelOp_eq_fderiv hf, channelOp_eq_fderiv hg,
    fderiv_add hf hg]
  simp only [add_apply]; ring

/-- `channelOp` respects subtraction for functions differentiable at `p`. -/
theorem channelOp_sub {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 3) :
    channelOp i (fun q ↦ f q - g q) p = channelOp i f p - channelOp i g p := by
  change channelOp i (f - g) p = channelOp i f p - channelOp i g p
  rw [channelOp_eq_fderiv (hf.sub hg), channelOp_eq_fderiv hf, channelOp_eq_fderiv hg,
    fderiv_sub hf hg]
  simp only [sub_apply]; ring

/-- `channelOp` respects negation for functions differentiable at `p`. -/
theorem channelOp_neg {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f p)
    (i : Fin 3) : channelOp i (fun q ↦ -f q) p = -channelOp i f p := by
  change channelOp i (-f) p = -channelOp i f p
  rw [channelOp_eq_fderiv hf.neg, channelOp_eq_fderiv hf, fderiv_neg]
  simp only [neg_apply]; ring

/-- `channelOp` commutes with constant scalar multiplication. -/
theorem channelOp_const_smul {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f p) (i : Fin 3) :
    channelOp i (fun q ↦ c * f q) p = c * channelOp i f p := by
  rw [channelOp_eq_fderiv (hf.const_mul c), channelOp_eq_fderiv hf, fderiv_const_mul hf]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Leibniz rule for `channelOp` on a product of functions differentiable at `p`. -/
theorem channelOp_mul {f g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 3) :
    channelOp i (fun q ↦ f q * g q) p = f p * channelOp i g p + g p * channelOp i f p := by
  change channelOp i (f * g) p = f p * channelOp i g p + g p * channelOp i f p
  rw [channelOp_eq_fderiv (hf.mul hg), channelOp_eq_fderiv hf, channelOp_eq_fderiv hg,
    fderiv_mul hf hg]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Total kinematic energy `sigma` is annihilated by every `channelOp i`. -/
@[simp]
theorem channelOp_sigma (i : Fin 3) (p : Fin 3 → ℝ) : channelOp i sigma p = 0 := by
  rw [HasFDerivAt.channelOp_eq (hasFDerivAt_sigma p) i, sigmaCLM_apply, channelDir_sigma,
    mul_zero]

/-- Any integer power `sigma ^ k` is annihilated by `channelOp i`. -/
theorem channelOp_sigma_pow (i : Fin 3) (k : ℕ) (p : Fin 3 → ℝ) :
    channelOp i (fun q ↦ sigma q ^ k) p = 0 := by
  rw [HasFDerivAt.channelOp_eq ((hasFDerivAt_sigma p).pow k) i]
  simp [mul_zero]

/-- Any inverse power `(sigma q)⁻¹ ^ k` is annihilated by `channelOp i` when `sigma p ≠ 0`. -/
theorem channelOp_sigma_inv_pow (i : Fin 3) (k : ℕ) {p : Fin 3 → ℝ} (hσ : sigma p ≠ 0) :
    channelOp i (fun q ↦ (sigma q)⁻¹ ^ k) p = 0 := by
  have hinv := (hasDerivAt_inv hσ).comp_hasFDerivAt p (hasFDerivAt_sigma p)
  have hpow : HasFDerivAt (fun q ↦ (sigma q)⁻¹ ^ k) _ p := hinv.pow k
  rw [HasFDerivAt.channelOp_eq hpow i]
  simp [mul_zero]

/-- Inverse powers of `sigma` pull out of `channelOp i` as constants. -/
theorem channelOp_mul_sigma_inv_pow {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} (hσ : sigma p ≠ 0)
    (hf : DifferentiableAt ℝ f p) (i : Fin 3) (k : ℕ) :
    channelOp i (fun q ↦ (sigma q)⁻¹ ^ k * f q) p = (sigma p)⁻¹ ^ k * channelOp i f p := by
  have hdif : DifferentiableAt ℝ (fun q ↦ (sigma q)⁻¹ ^ k) p :=
    ((differentiableAt_sigma p).inv hσ).pow k
  rw [channelOp_mul hdif hf, channelOp_sigma_inv_pow i k hσ, mul_zero, add_zero]

/-- Quotient by `sigma ^ k` commutes with `channelOp i` when `sigma p ≠ 0`. -/
theorem channelOp_div_sigma_pow {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ} (hσ : sigma p ≠ 0)
    (hf : DifferentiableAt ℝ f p) (i : Fin 3) (k : ℕ) :
    channelOp i (fun q ↦ f q / sigma q ^ k) p = channelOp i f p / sigma p ^ k := by
  have heq : (fun q ↦ f q / sigma q ^ k) = (fun q ↦ (sigma q)⁻¹ ^ k * f q) := by
    ext q; rw [div_eq_mul_inv, inv_pow, mul_comm]
  rw [heq, channelOp_mul_sigma_inv_pow hσ hf i k, inv_pow, div_eq_mul_inv, mul_comm]

/-- Action of `channelOp i` on a shifted-energy divisor `delta j`. -/
@[simp]
theorem channelOp_delta (i j : Fin 3) (p : Fin 3 → ℝ) :
    channelOp i (delta j) p = (2 / sigma p) * delta j (channelDir i) := by
  rw [HasFDerivAt.channelOp_eq (hasFDerivAt_delta j p) i, deltaCLM_apply]

/-- Action of `channelOp i` on `(delta j q)⁻¹ ^ k` when `delta j p ≠ 0`. -/
theorem channelOp_inv_delta_pow (i j : Fin 3) (k : ℕ) {p : Fin 3 → ℝ} (hΔ : delta j p ≠ 0) :
    channelOp i (fun q ↦ (delta j q)⁻¹ ^ k) p =
      -((k : ℝ) * (2 / sigma p) * delta j (channelDir i)) * (delta j p)⁻¹ ^ (k + 1) := by
  have hinv := (hasDerivAt_inv hΔ).comp_hasFDerivAt p (hasFDerivAt_delta j p)
  have hpow :
      HasFDerivAt (fun q ↦ (delta j q)⁻¹ ^ k)
        ((k • (delta j p)⁻¹ ^ (k - 1)) • ((-(delta j p ^ 2)⁻¹) • deltaCLM j)) p :=
    hinv.pow k
  rw [HasFDerivAt.channelOp_eq hpow i]
  cases k with
  | zero => simp
  | succ m =>
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        deltaCLM_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpow1 : (delta j p)⁻¹ ^ (m + 1 + 1) = (delta j p)⁻¹ ^ m * (delta j p ^ 2)⁻¹ := by
        rw [inv_pow, inv_pow, ← mul_inv, ← pow_add]
      rw [hpow1]; ring

/-- Equivalence between `channelOp` in `(S, T, U)` coordinates and `tildeChannelOp` in
barycentric coordinates `(S~, T~, U~)` whenever `sigma p ≠ 0` and `g` is differentiable at
`barycentricFun p`. -/
theorem channelOp_eq_tildeChannelOp (i : Fin 3) {g : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hσ : sigma p ≠ 0) (hg : DifferentiableAt ℝ g (barycentricFun p)) :
    channelOp i (fun q ↦ g (barycentricFun q)) p =
      tildeChannelOp i g (sigma p) (barycentricFun p) := by
  have hpath : ∀ t : ℝ,
      barycentricFun (p + t • channelDir i) =
        barycentricFun p + t • ((2 / sigma p) • tildeDir i) := by
    intro t; ext j
    simp only [barycentricFun_apply, sigma_add, sigma_smul, channelDir_sigma, mul_zero,
      add_zero, delta_add, delta_smul, delta_channelDir, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp
  have hcomp :
      HasLineDerivAt ℝ (fun q ↦ g (barycentricFun q))
        (fderiv ℝ g (barycentricFun p) ((2 / sigma p) • tildeDir i)) p (channelDir i) := by
    rw [HasLineDerivAt]
    simp_rw [hpath]
    exact hg.hasFDerivAt.hasLineDerivAt ((2 / sigma p) • tildeDir i)
  rw [HasLineDerivAt.channelOp_eq hcomp, tildeChannelOp_def, hg.lineDeriv_eq_fderiv,
    map_smul, smul_eq_mul]
  ring

/-- Closure of the directional channel operators: `D_S f + D_T f + D_U f = 0` for any
function `f` differentiable at `p`. -/
theorem channelOp_sum_eq_zero {f : (Fin 3 → ℝ) → ℝ} {p : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f p) :
    channelOp 0 f p + channelOp 1 f p + channelOp 2 f p = 0 := by
  rw [channelOp_eq_fderiv hf 0, channelOp_eq_fderiv hf 1, channelOp_eq_fderiv hf 2]
  have hsum :
      fderiv ℝ f p (channelDir 0) + fderiv ℝ f p (channelDir 1) +
        fderiv ℝ f p (channelDir 2) = 0 := by
    rw [← map_add, ← map_add, channelDir_sum_eq_zero, map_zero]
  rw [show (2 / sigma p) * fderiv ℝ f p (channelDir 0) +
      (2 / sigma p) * fderiv ℝ f p (channelDir 1) +
      (2 / sigma p) * fderiv ℝ f p (channelDir 2) =
    (2 / sigma p) * (fderiv ℝ f p (channelDir 0) + fderiv ℝ f p (channelDir 1) +
      fderiv ℝ f p (channelDir 2)) by ring, hsum, mul_zero]

/-- Infinitesimal edge translation along `tildeDir i` produces `lineDeriv ℝ g q (tildeDir i)`. -/
theorem hasDerivAt_edgeTranslation (i : Fin 3) {g : (Fin 3 → ℝ) → ℝ} {q : Fin 3 → ℝ}
    (hg : DifferentiableAt ℝ g q) :
    HasDerivAt (fun a : ℝ ↦ g (q + a • tildeDir i)) (lineDeriv ℝ g q (tildeDir i)) 0 := by
  rw [hg.lineDeriv_eq_fderiv]
  simpa [HasLineDerivAt] using hg.hasFDerivAt.hasLineDerivAt (tildeDir i)

/-- Translation along `tildeDir i` preserves the total barycentric coordinate sum. -/
theorem edgeTranslation_sum_eq (i : Fin 3) (q : Fin 3 → ℝ) (a : ℝ) :
    ∑ j : Fin 3, (q + a • tildeDir i) j = ∑ j : Fin 3, q j := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    tildeDir_sum_entries, mul_zero, add_zero]

/-- Translation along `tildeDir i` leaves the `i`-th barycentric coordinate unchanged. -/
theorem edgeTranslation_self_eq (i : Fin 3) (q : Fin 3 → ℝ) (a : ℝ) :
    (q + a • tildeDir i) i = q i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tildeDir_self_entry, mul_zero, add_zero]

/-- Geometric closure of the projective triangle under equal translations parallel to its three
oriented edges. -/
theorem edgeTranslation_closure (q : Fin 3 → ℝ) (a : ℝ) :
    q + a • tildeDir 0 + a • tildeDir 1 + a • tildeDir 2 = q := by
  have h : a • tildeDir 0 + a • tildeDir 1 + a • tildeDir 2 = 0 := by
    rw [← smul_add, ← smul_add, tildeDir_sum_eq_zero, smul_zero]
  rw [add_assoc (q + a • tildeDir 0), add_assoc q, ← add_assoc (a • tildeDir 0), h, add_zero]

end DirectionalOperators

end Papers.arxiv_2610_08915
