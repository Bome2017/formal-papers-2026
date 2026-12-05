module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isonormal potentials in
   one degree of freedom", arXiv:2608.24624, https://arxiv.org/abs/2608.24624. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2608_24624.AreaInvariant
public import Papers.arxiv_2608_24624.FormalSeries
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Auxiliary Hamiltonian Series and Cauchy Convergence Estimates

This module formalizes Section 2 of Treschev (*Isonormal potentials in one degree of freedom*,
`arXiv:2608.24624v1`), constructing the convergent jointly real-analytic auxiliary Hamiltonian
`F(x, y, δ)` whose Hamiltonian flow preserves the mechanical form `y^2 / 2 + V(x, δ)` of the
Hamiltonian along deformations of normalized Morse coordinates.

## Main declarations

* `Papers.arxiv_2608_24624.auxCoeffSeq`: the odd-index coefficient functions
  `f_{2k+1}(u) = (2^k / (2k+1)!!) ∂_u^k g(u)` solving `\eqref{f_2k+1}` in `u = v^2`.
* `Papers.arxiv_2608_24624.auxCoeffSeq_succ`,
  `Papers.arxiv_2608_24624.deriv_x_auxCoeffSeq_comp_sq`,
  `Papers.arxiv_2608_24624.homologicalOp`, and
  `Papers.arxiv_2608_24624.auxFullCoeffSeq_homological_eq`: recurrence, spatial operator `D`,
  and exact satisfaction of the homological hierarchy `\eqref{ave+}` (with `f_{2k} = 0`).
* `Papers.arxiv_2608_24624.invXDeriv` and
  `Papers.arxiv_2608_24624.isEvenSeries_iff_iterated_invXDeriv_coeff_one_eq_zero`: the formal
  operator `(1 / v) ∂_v` and the singularity-free parity characterization `\eqref{partialf}`.
* `Papers.arxiv_2608_24624.auxCoeffSeq_eq_circleIntegral`,
  `Papers.arxiv_2608_24624.lem_conver_bound`, and
  `Papers.arxiv_2608_24624.lem_conver_sSup`: Cauchy contour integral representation and
  Lemma 2.1.
* `Papers.arxiv_2608_24624.exists_realAnalytic_auxHamiltonian`: convergence, joint real
  analyticity, cubic vanishing at `(0, 0)`, and the exact Poisson bracket equation `\eqref{ave}`
  `∂_δ ℋ = {F, ℋ}` for the auxiliary Hamiltonian `F`.

## Source correspondence

* `isonormal_01.tex`, Section 2, L268–370 (`\eqref{hamF}`,
  `\eqref{ave}`, `\eqref{F}`, `\eqref{ave+}`, `D`, `\eqref{f_2k+1}`, `\eqref{partialf}`,
  Lemma 2.1 `\label{lem:conver}`).

## Formalization Notes

None in Lemma 2.1 or the homological recurrence; note that `TauCeti.stdSymplecticForm` uses the
position-first sign convention `ω((x₁, y₁), (x₂, y₂)) = x₁ y₂ - y₁ x₂`, under which the flow
`\eqref{hamF}` (`dx/dδ = ∂_y F, dy/dδ = -∂_x F`) is `stdSymplecticForm.hamiltonianVectorField F`
and invariance `d/dδ ℋ(x(δ), y(δ), δ) = 0` reads `∂_δ ℋ = stdSymplecticForm.poissonBracket F ℋ`
with `f_1(v^2) = g(v^2)` for `∂_δ v = -g(v^2) ∂_x v`.
-/

public section

open Filter Function Metric PowerSeries Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_24624

section HomologicalRecurrenceAndParity

/-- Odd-index coefficient sequence `f_{2k+1}(u) = (2^k / (2k+1)!!) ∂_u^k g(u)` solving the
homological recurrence `\eqref{f_2k+1}` in the variable `u = v^2` when `f_1(v^2) = g(v^2)`. -/
noncomputable def auxCoeffSeq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (g : 𝕜 → 𝕜) (k : ℕ) (u : 𝕜) : 𝕜 :=
  ((2 : 𝕜) ^ k / (Nat.doubleFactorial (2 * k + 1) : 𝕜)) * iteratedDeriv k g u

theorem auxCoeffSeq_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] (g : 𝕜 → 𝕜) (k : ℕ) :
    auxCoeffSeq g k = fun u ↦
      ((2 : 𝕜) ^ k / (Nat.doubleFactorial (2 * k + 1) : 𝕜)) * iteratedDeriv k g u := by
  rfl

@[simp]
theorem auxCoeffSeq_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] (g : 𝕜 → 𝕜) :
    auxCoeffSeq g 0 = g := by
  ext u
  simp [auxCoeffSeq]

@[simp]
theorem auxCoeffSeq_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (g : 𝕜 → 𝕜) (k : ℕ) (u : 𝕜) :
    auxCoeffSeq g k u =
      ((2 : 𝕜) ^ k / (Nat.doubleFactorial (2 * k + 1) : 𝕜)) * iteratedDeriv k g u := by
  rfl

private lemma analyticAt_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {g : 𝕜 → 𝕜} {u : 𝕜} (hg : AnalyticAt 𝕜 g u) :
    ∀ k : ℕ, AnalyticAt 𝕜 (iteratedDeriv k g) u
  | 0 => by simpa using hg
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (analyticAt_iteratedDeriv hg k).deriv

private lemma doubleFactorial_two_mul_succ_add_one (k : ℕ) :
    Nat.doubleFactorial (2 * (k + 1) + 1) = (2 * k + 3) * Nat.doubleFactorial (2 * k + 1) := by
  change Nat.doubleFactorial (2 * k + 1 + 2) = _
  rw [Nat.doubleFactorial_add_two]

/-- Recurrence `\eqref{f_2k+1}` in variable `u = v^2` (where `D = (1/v) ∂_v = 2 ∂_u`):
`(2k + 3) f_{2k+3}(u) = 2 f_{2k+1}'(u)`. -/
theorem auxCoeffSeq_succ {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (g : 𝕜 → 𝕜) (k : ℕ) (u : 𝕜) :
    (2 * k + 3 : 𝕜) * auxCoeffSeq g (k + 1) u = 2 * deriv (auxCoeffSeq g k) u := by
  rw [auxCoeffSeq_def g k, deriv_const_mul_field, ← iteratedDeriv_succ, auxCoeffSeq_apply,
    doubleFactorial_two_mul_succ_add_one, Nat.cast_mul]
  have h2k3 : (2 * k + 3 : 𝕜) ≠ 0 := by
    exact_mod_cast (by omega : 2 * k + 3 ≠ 0)
  have hdf : (Nat.doubleFactorial (2 * k + 1) : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hcast : ((2 * k + 3 : ℕ) : 𝕜) = (2 * k + 3 : 𝕜) := by push_cast; ring
  rw [hcast, pow_succ]
  field_simp [h2k3, hdf]

/-- Spatial homological equation `\eqref{ave+}` for odd `y`-degrees (singularity-free form):
`(2k + 3) f_{2k+3}(v(x)^2) v(x) v'(x) = ∂_x (f_{2k+1}(v(x)^2))`. -/
theorem deriv_x_auxCoeffSeq_comp_sq {g v : ℝ → ℝ} {x : ℝ} (k : ℕ)
    (hg : AnalyticAt ℝ g (v x ^ 2)) (hv : DifferentiableAt ℝ v x) :
    (2 * k + 3 : ℝ) * auxCoeffSeq g (k + 1) (v x ^ 2) * (v x * deriv v x) =
      deriv (fun ξ ↦ auxCoeffSeq g k (v ξ ^ 2)) x := by
  have hg_diff : DifferentiableAt ℝ (iteratedDeriv k g) (v x ^ 2) :=
    (analyticAt_iteratedDeriv hg k).differentiableAt
  have haux_diff : DifferentiableAt ℝ (auxCoeffSeq g k) (v x ^ 2) := by
    rw [auxCoeffSeq_def]
    exact hg_diff.const_mul _
  have hsq : HasDerivAt (fun ξ ↦ v ξ ^ 2) (2 * v x * deriv v x) x := by
    simpa [pow_one, mul_assoc] using hv.hasDerivAt.fun_pow 2
  have hcomp : deriv (fun ξ ↦ auxCoeffSeq g k (v ξ ^ 2)) x =
      deriv (auxCoeffSeq g k) (v x ^ 2) * (2 * v x * deriv v x) := by
    change deriv ((auxCoeffSeq g k) ∘ (fun ξ ↦ v ξ ^ 2)) x = _
    rw [deriv_comp x haux_diff hsq.differentiableAt, hsq.deriv]
  rw [hcomp]
  linear_combination (v x * deriv v x) * auxCoeffSeq_succ g k (v x ^ 2)

/-- The differential operator `D = (v(x) v'(x))⁻¹ ∂_x` from Section 2 (`L329`). -/
noncomputable def homologicalOp (v f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x / (v x * deriv v x)

theorem homologicalOp_def (v f : ℝ → ℝ) :
    homologicalOp v f = fun x ↦ deriv f x / (v x * deriv v x) := by
  rfl

@[simp]
theorem homologicalOp_apply (v f : ℝ → ℝ) (x : ℝ) :
    homologicalOp v f x = deriv f x / (v x * deriv v x) := by
  rfl

/-- Away from `v(x) v'(x) = 0`, `D = (v v')⁻¹ ∂_x` acts on functions of `v(x)^2` as `2 ∂_u`,
establishing the Section 2 recurrence `\eqref{f_2k+1}` `f_{2k+3} = (2k+3)⁻¹ D f_{2k+1}`. -/
theorem auxCoeffSeq_succ_eq_inv_mul_homologicalOp {g v : ℝ → ℝ} {x : ℝ} (k : ℕ)
    (hg : AnalyticAt ℝ g (v x ^ 2)) (hv : DifferentiableAt ℝ v x)
    (hvx : v x * deriv v x ≠ 0) :
    auxCoeffSeq g (k + 1) (v x ^ 2) =
      (1 / (2 * k + 3 : ℝ)) * homologicalOp v (fun ξ ↦ auxCoeffSeq g k (v ξ ^ 2)) x := by
  have h2k3 : (2 * k + 3 : ℝ) ≠ 0 := by positivity
  have hv0 : v x ≠ 0 := left_ne_zero_of_mul hvx
  have hdv0 : deriv v x ≠ 0 := right_ne_zero_of_mul hvx
  rw [homologicalOp_apply, ← deriv_x_auxCoeffSeq_comp_sq k hg hv]
  field_simp [h2k3, hv0, hdv0]

/-- Iterated operator formula `\eqref{f_2k+1}`: on any open set `U` where `g ∘ v^2` and `v` are
`C^∞` (e.g. real-analytic) and `v(x) v'(x) ≠ 0`, `f_{2k+1}(v(x)^2) = ((2k+1)!!)⁻¹ (D^k f_1)(x)`. -/
theorem auxCoeffSeq_eq_inv_doubleFactorial_iterated_homologicalOp
    {g v : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hg : ∀ x ∈ U, AnalyticAt ℝ g (v x ^ 2))
    (hv : ∀ x ∈ U, DifferentiableAt ℝ v x)
    (hvx : ∀ x ∈ U, v x * deriv v x ≠ 0) :
    ∀ k : ℕ, ∀ x ∈ U,
      auxCoeffSeq g k (v x ^ 2) =
        (1 / (Nat.doubleFactorial (2 * k + 1) : ℝ)) *
          ((homologicalOp v)^[k] (fun ξ ↦ g (v ξ ^ 2))) x := by
  intro k
  have hiter : ∀ m : ℕ, ∀ x ∈ U,
      ((homologicalOp v)^[m] (fun ξ ↦ g (v ξ ^ 2))) x =
        (Nat.doubleFactorial (2 * m + 1) : ℝ) * auxCoeffSeq g m (v x ^ 2) := by
    intro m
    induction m with
    | zero =>
      intro x _
      simp
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      have hev : (homologicalOp v)^[m] (fun ξ ↦ g (v ξ ^ 2)) =ᶠ[𝓝 x]
          fun ξ ↦ (Nat.doubleFactorial (2 * m + 1) : ℝ) * auxCoeffSeq g m (v ξ ^ 2) := by
        filter_upwards [hU.mem_nhds hx] with ξ hξ using ih ξ hξ
      rw [homologicalOp_apply, hev.deriv_eq, deriv_const_mul_field,
        ← deriv_x_auxCoeffSeq_comp_sq m (hg x hx) (hv x hx),
        doubleFactorial_two_mul_succ_add_one, Nat.cast_mul]
      have hcast : ((2 * m + 3 : ℕ) : ℝ) = (2 * m + 3 : ℝ) := by push_cast; ring
      rw [hcast]
      have hv0 : v x ≠ 0 := left_ne_zero_of_mul (hvx x hx)
      have hdv0 : deriv v x ≠ 0 := right_ne_zero_of_mul (hvx x hx)
      field_simp [hv0, hdv0]
  intro x hx
  rw [hiter k x hx]
  have hdf : (Nat.doubleFactorial (2 * k + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  field_simp [hdf]

/-- Full `y`-power coefficient sequence `f_m(x)` of `\eqref{F}`, setting `f_{2k} = 0` and
`f_{2k+1}(x) = auxCoeffSeq g k (v(x)^2)` (`L325`, `\eqref{f_2k+1}`). -/
noncomputable def auxFullCoeffSeq (g v : ℝ → ℝ) : ℕ → ℝ → ℝ
  | m => if m % 2 = 0 then 0 else fun x ↦ auxCoeffSeq g (m / 2) (v x ^ 2)

theorem auxFullCoeffSeq_def (g v : ℝ → ℝ) (m : ℕ) :
    auxFullCoeffSeq g v m =
      if m % 2 = 0 then 0 else fun x ↦ auxCoeffSeq g (m / 2) (v x ^ 2) := by
  rfl

@[simp]
theorem auxFullCoeffSeq_two_mul (g v : ℝ → ℝ) (k : ℕ) :
    auxFullCoeffSeq g v (2 * k) = 0 := by
  simp [auxFullCoeffSeq]

@[simp]
theorem auxFullCoeffSeq_two_mul_add_one (g v : ℝ → ℝ) (k : ℕ) :
    auxFullCoeffSeq g v (2 * k + 1) = fun x ↦ auxCoeffSeq g k (v x ^ 2) := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [auxFullCoeffSeq, hmod, hdiv]

/-- Both columns of the homological hierarchy `\eqref{ave+}` (even indices `f_{2k} = 0` and odd
indices `f_{2k+1} = auxCoeffSeq g k (v^2)`) satisfy `(m + 2) f_{m+2}(x) v(x) v'(x) - f_m'(x) = 0`
for every `m : ℕ`. -/
theorem auxFullCoeffSeq_homological_eq {g v : ℝ → ℝ} {x : ℝ} (m : ℕ)
    (hg : AnalyticAt ℝ g (v x ^ 2)) (hv : DifferentiableAt ℝ v x) :
    (m + 2 : ℝ) * auxFullCoeffSeq g v (m + 2) x * (v x * deriv v x) -
      deriv (auxFullCoeffSeq g v m) x = 0 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]
    have h2 : 2 * k + 2 = 2 * (k + 1) := by ring
    rw [h2, auxFullCoeffSeq_two_mul, auxFullCoeffSeq_two_mul]
    simp
  · have h2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
    have hcast : ((2 * k + 1 : ℕ) + 2 : ℝ) = (2 * k + 3 : ℝ) := by push_cast; ring
    rw [h2, hcast, auxFullCoeffSeq_two_mul_add_one, auxFullCoeffSeq_two_mul_add_one,
      deriv_x_auxCoeffSeq_comp_sq k hg hv, sub_self]

/-- Formal operator `(1 / X) (d / dX)` on `R⟦X⟧` from `\eqref{partialf}`, shifting `d⁄dX P` down
by one power of `X`. -/
noncomputable def invXDeriv {R : Type*} [CommRing R] (P : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ coeff (n + 1) (d⁄dX P)

theorem invXDeriv_def {R : Type*} [CommRing R] (P : R⟦X⟧) :
    invXDeriv P = PowerSeries.mk fun n ↦ coeff (n + 1) (d⁄dX P) := by
  rfl

@[simp]
theorem coeff_invXDeriv {R : Type*} [CommRing R] (P : R⟦X⟧) (n : ℕ) :
    coeff n (invXDeriv P) = (n + 2 : R) * coeff (n + 2) P := by
  rw [invXDeriv_def, coeff_mk, coeff_derivative]
  push_cast
  ring

/-- Whenever `coeff 1 P = 0`, `invXDeriv P` is the exact formal quotient `(d⁄dX P) / X` with zero
remainder (`X * invXDeriv P = d⁄dX P`). -/
theorem X_mul_invXDeriv_eq_derivative {R : Type*} [CommRing R] {P : R⟦X⟧}
    (hP1 : coeff 1 P = 0) :
    X * invXDeriv P = d⁄dX P := by
  ext n
  rcases n with _ | n
  · simp [coeff_zero_eq_constantCoeff, coeff_derivative, hP1]
  · rw [coeff_succ_X_mul, invXDeriv_def, coeff_mk]

/-- On series in `X^2`, the formal operator `(1 / X) (d / dX)` acts as `2 (d / d(X^2))`, i.e.,
`invXDeriv (Q.subst (X ^ 2)) = (2 • d⁄dX Q).subst (X ^ 2)`. -/
theorem invXDeriv_subst_X_sq {R : Type*} [CommRing R] (Q : R⟦X⟧) :
    invXDeriv (Q.subst (X ^ 2 : R⟦X⟧)) = ((2 : R) • d⁄dX Q).subst (X ^ 2 : R⟦X⟧) := by
  have hsq : HasSubst (X ^ 2 : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hd : d⁄dX (Q.subst (X ^ 2 : R⟦X⟧)) =
      X * (((2 : R) • d⁄dX Q).subst (X ^ 2 : R⟦X⟧)) := by
    rw [derivative_subst hsq, subst_smul hsq]
    have hdX2 : d⁄dX (X ^ 2 : R⟦X⟧) = (2 : R) • X := by
      rw [sq, (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧).leibniz X X, derivative_X]
      ext k
      simp [two_smul]
    rw [hdX2, Algebra.mul_smul_comm, mul_comm _ X, ← Algebra.mul_smul_comm]
  ext n
  rw [invXDeriv_def, coeff_mk, hd, coeff_succ_X_mul]

private lemma coeff_iterate_invXDeriv {R : Type*} [CommRing R] (P : R⟦X⟧) :
    ∀ k n : ℕ,
      coeff n ((invXDeriv^[k]) P) =
        (∏ j ∈ Finset.range k, (n + 2 * (j + 1) : R)) * coeff (n + 2 * k) P
  | 0, n => by simp
  | k + 1, n => by
    rw [Function.iterate_succ_apply', coeff_invXDeriv, coeff_iterate_invXDeriv P k (n + 2),
      Finset.prod_range_succ']
    have hidx : n + 2 + 2 * k = n + 2 * (k + 1) := by ring
    rw [hidx]
    have hprod : ∏ j ∈ Finset.range k, ((n + 2 : ℕ) + 2 * (j + 1) : R) =
        ∏ j ∈ Finset.range k, (n + 2 * (j + 1 + 1) : R) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hprod]
    push_cast
    ring

/-- The linear coefficient `∂_v|_{v=0} ((1/v ∂_v)^k f₁)` in `\eqref{partialf}` equals
`(2k + 1)!! * coeff (2k + 1) f₁`. -/
theorem coeff_one_iterate_invXDeriv {R : Type*} [CommRing R] (f₁ : R⟦X⟧) (k : ℕ) :
    coeff 1 ((invXDeriv^[k]) f₁) =
      (Nat.doubleFactorial (2 * k + 1) : R) * coeff (2 * k + 1) f₁ := by
  rw [coeff_iterate_invXDeriv, Nat.doubleFactorial_eq_prod_odd, Nat.cast_prod]
  have hidx : 1 + 2 * k = 2 * k + 1 := by ring
  rw [hidx]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- **Section 2 parity characterization (`\eqref{partialf}`)**: for `f₁ ∈ ℂ⟦X⟧` with vanishing
linear term `coeff 1 f₁ = 0` (in particular for `f₁ = O(v^2)`), `f₁` is an even formal power
series if and only if `∂_v|_{v=0} ((1/v ∂_v)^k f₁) = 0` for all `k ≥ 1`. -/
theorem isEvenSeries_iff_iterated_invXDeriv_coeff_one_eq_zero {f₁ : ℂ⟦X⟧}
    (hf₁ : coeff 1 f₁ = 0) :
    IsEvenSeries f₁ ↔ ∀ k ≥ 1, coeff 1 ((invXDeriv^[k]) f₁) = 0 := by
  rw [isEvenSeries_iff_coeff_odd_eq_zero]
  constructor
  · intro h k _
    rw [coeff_one_iterate_invXDeriv, h k, mul_zero]
  · intro h k
    rcases k with _ | k
    · simpa using hf₁
    · have hk := h (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      rw [coeff_one_iterate_invXDeriv] at hk
      have hdf : (Nat.doubleFactorial (2 * (k + 1) + 1) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      exact (mul_eq_zero.mp hk).resolve_left hdf

end HomologicalRecurrenceAndParity

section CauchyContourAndConvergence

/-- **Cauchy contour integral representation (`L359–361`)**: if `g` is holomorphic on `ball 0 r`
and continuous on `closedBall 0 r`, then for every `u ∈ ball 0 r`,
`f_{2k+1}(u) = ((2k)!! / (2πi (2k+1)!!)) ∮_{|ξ|=r} g(ξ) / (ξ - u)^{k+1} dξ`. -/
theorem auxCoeffSeq_eq_circleIntegral {g : ℂ → ℂ} {r : ℝ} {u : ℂ} (k : ℕ)
    (hg : DiffContOnCl ℂ g (ball 0 r)) (hu : u ∈ ball (0 : ℂ) r) :
    auxCoeffSeq g k u =
      ((Nat.doubleFactorial (2 * k) : ℂ) /
        (2 * Real.pi * Complex.I * (Nat.doubleFactorial (2 * k + 1) : ℂ))) *
        ∮ ξ in C(0, r), g ξ / (ξ - u) ^ (k + 1) := by
  have hcauchy := hg.circleIntegral_one_div_sub_pow_smul k hu
  have hint_eq : (∮ ξ in C(0, r), g ξ / (ξ - u) ^ (k + 1)) =
      (2 * Real.pi * Complex.I / (k.factorial : ℂ)) * iteratedDeriv k g u := by
    simpa [smul_eq_mul, div_eq_inv_mul, mul_comm (g _)] using hcauchy
  rw [hint_eq, auxCoeffSeq_apply, Nat.doubleFactorial_two_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdf : (Nat.doubleFactorial (2 * k + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  field_simp [hpi, hfac, hdf]

private lemma two_pow_mul_factorial_le_odd_doubleFactorial (k : ℕ) :
    2 ^ k * k.factorial ≤ Nat.doubleFactorial (2 * k + 1) := by
  rw [← Nat.doubleFactorial_two_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Nat.doubleFactorial (2 * (k + 1)) = (2 * k + 2) * Nat.doubleFactorial (2 * k) :=
      Nat.doubleFactorial_add_two (2 * k)
    rw [h1, doubleFactorial_two_mul_succ_add_one]
    exact Nat.mul_le_mul (by omega) ih

/-- Pointwise Cauchy bound in variable `u`: if `g` is `DiffContOnCl ℂ g (ball 0 r)` and bounded
by `M` on `closedBall 0 r`, then for `ε ∈ (0, r)` and `‖u‖ ≤ r - ε`,
`‖auxCoeffSeq g k u‖ ≤ ε ^ (-k) * M`. -/
theorem norm_auxCoeffSeq_le {g : ℂ → ℂ} {r M ε : ℝ} (k : ℕ)
    (hg : DiffContOnCl ℂ g (ball 0 r))
    (hM : ∀ w ∈ closedBall (0 : ℂ) r, ‖g w‖ ≤ M)
    (hε : ε ∈ Ioo 0 r) {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) (r - ε)) :
    ‖auxCoeffSeq g k u‖ ≤ ε ^ (-(k : ℤ)) * M := by
  have hε_pos : 0 < ε := hε.1
  have hr_pos : 0 < r := hε.1.trans hε.2
  have hM_nn : 0 ≤ M :=
    (norm_nonneg (g 0)).trans (hM 0 (mem_closedBall_self hr_pos.le))
  have hcb_sub : closedBall u ε ⊆ closedBall (0 : ℂ) r := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hu ⊢
    rw [mem_closedBall, dist_eq_norm] at hz
    have htri : ‖z‖ ≤ ‖z - u‖ + ‖u‖ := by
      simpa using norm_add_le (z - u) u
    linarith
  have hb_sub : ball u ε ⊆ ball (0 : ℂ) r := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    rw [mem_closedBall, dist_zero_right] at hu
    rw [mem_ball, dist_eq_norm] at hz
    have htri : ‖z‖ ≤ ‖z - u‖ + ‖u‖ := by
      simpa using norm_add_le (z - u) u
    linarith
  have hg_u : DiffContOnCl ℂ g (ball u ε) :=
    ⟨hg.differentiableOn.mono hb_sub,
      hg.continuousOn_ball.mono (closure_ball_subset_closedBall.trans hcb_sub)⟩
  have hM_sph : ∀ z ∈ sphere u ε, ‖g z‖ ≤ M :=
    fun z hz ↦ hM z (hcb_sub (sphere_subset_closedBall hz))
  have hderiv := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hε_pos hg_u hM_sph
  have hdf_pos : (0 : ℝ) < (Nat.doubleFactorial (2 * k + 1) : ℝ) := by positivity
  have hdf_le : (2 : ℝ) ^ k * (k.factorial : ℝ) ≤ (Nat.doubleFactorial (2 * k + 1) : ℝ) := by
    exact_mod_cast two_pow_mul_factorial_le_odd_doubleFactorial k
  rw [auxCoeffSeq_apply, norm_mul, norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
  calc
    (2 : ℝ) ^ k / (Nat.doubleFactorial (2 * k + 1) : ℝ) * ‖iteratedDeriv k g u‖
        ≤ (2 : ℝ) ^ k / (Nat.doubleFactorial (2 * k + 1) : ℝ) *
            ((k.factorial : ℝ) * M / ε ^ k) :=
          mul_le_mul_of_nonneg_left hderiv (by positivity)
    _ = ((2 : ℝ) ^ k * (k.factorial : ℝ) / (Nat.doubleFactorial (2 * k + 1) : ℝ)) *
          (M / ε ^ k) := by ring
    _ ≤ 1 * (M / ε ^ k) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hM_nn (pow_nonneg hε_pos.le k))
          rwa [div_le_one hdf_pos]
    _ = ε ^ (-(k : ℤ)) * M := by
          rw [one_mul, zpow_neg, zpow_natCast, div_eq_inv_mul]

/-- **Lemma 2.1, pointwise bound**: if `g` is holomorphic on `ball 0 r`,
continuous on `closedBall 0 r`, and satisfies `‖g w‖ ≤ M` for `‖w‖ ≤ r`, then for every
`ε ∈ (0, r)`, `k : ℕ`, and `v : ℂ` with `‖v ^ 2‖ ≤ r - ε`,
`‖auxCoeffSeq g k (v ^ 2)‖ ≤ ε ^ (-k) * M`. -/
theorem lem_conver_bound {g : ℂ → ℂ} {r M ε : ℝ} (k : ℕ)
    (hg : DiffContOnCl ℂ g (ball 0 r))
    (hM : ∀ w ∈ closedBall (0 : ℂ) r, ‖g w‖ ≤ M)
    (hε : ε ∈ Ioo 0 r) {v : ℂ} (hv : ‖v ^ 2‖ ≤ r - ε) :
    ‖auxCoeffSeq g k (v ^ 2)‖ ≤ ε ^ (-(k : ℤ)) * M :=
  norm_auxCoeffSeq_le k hg hM hε (by simpa [mem_closedBall, dist_zero_right] using hv)

/-- **Lemma 2.1, supremum form**: for `g` holomorphic on `ball 0 r` and
continuous on `closedBall 0 r` with `M = sup_{|w| ≤ r} |g(w)|`, and any `ε ∈ (0, r)` and `k : ℕ`,
both `sup_{|v^2| ≤ r - ε} |f_{2k+1}(v^2)|` and `sup_{|u| ≤ r - ε} |f_{2k+1}(u)|` are bounded above
by `ε ^ (-k) * M`. -/
theorem lem_conver_sSup {g : ℂ → ℂ} {r ε : ℝ} (k : ℕ)
    (hg : DiffContOnCl ℂ g (ball 0 r)) (hε : ε ∈ Ioo 0 r) :
    sSup ((fun v : ℂ ↦ ‖auxCoeffSeq g k (v ^ 2)‖) '' {v : ℂ | ‖v ^ 2‖ ≤ r - ε}) ≤
        ε ^ (-(k : ℤ)) * sSup ((fun w : ℂ ↦ ‖g w‖) '' closedBall 0 r) ∧
      sSup ((fun u : ℂ ↦ ‖auxCoeffSeq g k u‖) '' closedBall 0 (r - ε)) ≤
        ε ^ (-(k : ℤ)) * sSup ((fun w : ℂ ↦ ‖g w‖) '' closedBall 0 r) := by
  set M := sSup ((fun w : ℂ ↦ ‖g w‖) '' closedBall 0 r)
  have hbdd : BddAbove ((fun w : ℂ ↦ ‖g w‖) '' closedBall 0 r) :=
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn hg.continuousOn_ball.norm).bddAbove
  have hM : ∀ w ∈ closedBall (0 : ℂ) r, ‖g w‖ ≤ M :=
    fun w hw ↦ le_csSup hbdd ⟨w, hw, rfl⟩
  have hre : 0 ≤ r - ε := sub_nonneg.mpr hε.2.le
  refine ⟨?_, ?_⟩
  · refine csSup_le ⟨‖auxCoeffSeq g k 0‖, 0, by simp [hre], by simp⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact lem_conver_bound k hg hM hε hv
  · refine csSup_le ⟨‖auxCoeffSeq g k 0‖, 0, mem_closedBall_self hre, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact norm_auxCoeffSeq_le k hg hM hε hu

end CauchyContourAndConvergence

section JointAnalyticAuxHamiltonian

private lemma deriv_complex_eq_ofReal_deriv {Φ : ℂ → ℂ} {φ : ℝ → ℝ} {x : ℝ}
    (hΦ : DifferentiableAt ℂ Φ (x : ℂ)) (hφ : DifferentiableAt ℝ φ x)
    (heq : ∀ᶠ ξ : ℝ in 𝓝 x, Φ (ξ : ℂ) = (φ ξ : ℂ)) :
    deriv Φ (x : ℂ) = ((deriv φ x : ℝ) : ℂ) :=
  (hΦ.hasDerivAt.comp_ofReal.congr_of_eventuallyEq (heq.mono fun _ h ↦ h.symm)).unique
    hφ.hasDerivAt.ofReal_comp

private lemma iteratedDeriv_complex_eq_ofReal {G : ℂ → ℂ} {g : ℝ → ℝ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (ball 0 R)) (hg : AnalyticOnNhd ℝ g (ball 0 R))
    (hreal : ∀ u ∈ ball (0 : ℝ) R, G (u : ℂ) = (g u : ℂ)) :
    ∀ k : ℕ, ∀ u ∈ ball (0 : ℝ) R,
      iteratedDeriv k G (u : ℂ) = ((iteratedDeriv k g u : ℝ) : ℂ)
  | 0, u, hu => by simpa using hreal u hu
  | k + 1, u, hu => by
    have huC : (u : ℂ) ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_zero_right] using hu
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    refine deriv_complex_eq_ofReal_deriv
      (analyticAt_iteratedDeriv (hG _ huC) k).differentiableAt
      (analyticAt_iteratedDeriv (hg _ hu) k).differentiableAt ?_
    filter_upwards [isOpen_ball.mem_nhds hu] with ξ hξ
    exact iteratedDeriv_complex_eq_ofReal hG hg hreal k ξ hξ

private lemma auxCoeffSeq_complex_eq_ofReal {G : ℂ → ℂ} {g : ℝ → ℝ} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (ball 0 R)) (hg : AnalyticOnNhd ℝ g (ball 0 R))
    (hreal : ∀ u ∈ ball (0 : ℝ) R, G (u : ℂ) = (g u : ℂ))
    (k : ℕ) {u : ℝ} (hu : u ∈ ball (0 : ℝ) R) :
    auxCoeffSeq G k (u : ℂ) = ((auxCoeffSeq g k u : ℝ) : ℂ) := by
  rw [auxCoeffSeq_apply, auxCoeffSeq_apply, iteratedDeriv_complex_eq_ofReal hG hg hreal k u hu]
  push_cast
  rfl

private lemma stdSymplecticForm_poissonBracket_apply (A B : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    TauCeti.stdSymplecticForm.poissonBracket A B p =
      fderiv ℝ A p (1, 0) * fderiv ℝ B p (0, 1) -
        fderiv ℝ A p (0, 1) * fderiv ℝ B p (1, 0) := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
  set X := TauCeti.stdSymplecticForm.hamiltonianVectorField B p
  have hX1 : X.1 = fderiv ℝ B p (0, 1) := by
    have h := TauCeti.stdSymplecticForm.apply_hamiltonianVectorField B p (0, 1)
    rw [TauCeti.stdSymplecticForm_apply] at h
    simpa [X] using h
  have hX2 : X.2 = -fderiv ℝ B p (1, 0) := by
    have h := TauCeti.stdSymplecticForm.apply_hamiltonianVectorField B p (1, 0)
    rw [TauCeti.stdSymplecticForm_apply] at h
    have h' : -X.2 = fderiv ℝ B p (1, 0) := by simpa [X] using h
    linarith
  have hdecomp : X = X.1 • ((1, 0) : ℝ × ℝ) + X.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hX1, hX2]
  ring

private lemma apply_zero_of_abs_le_mul_abs {f : ℝ → ℝ} {K : ℝ}
    (hf : ContinuousAt f 0) (hbd : ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → |f t| ≤ K * |t|) :
    f 0 = 0 := by
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have htend : Tendsto seq atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hev : ∀ᶠ n : ℕ in atTop, |f (seq n)| ≤ K * |seq n| :=
    (htend.eventually hbd).mono fun n hn ↦ hn (one_div_ne_zero (by positivity))
  have ht2 : Tendsto (fun n ↦ K * |seq n|) atTop (𝓝 0) := by simpa using htend.norm.const_mul K
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto (hf.norm.tendsto.comp htend) ht2 hev)
    (abs_nonneg _))

private lemma vanishing_at_origin_of_cubic_bound {Φ : ℝ × ℝ → ℝ} {C : ℝ}
    (hΦ : AnalyticAt ℝ Φ (0, 0)) (hC : 0 ≤ C)
    (hbd : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), |Φ p| ≤ C * ‖p‖ ^ 3) :
    Φ (0, 0) = 0 ∧
      fderiv ℝ Φ (0, 0) = 0 ∧
      fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField Φ) (0, 0) = 0 := by
  have hΦ0 : Φ (0, 0) = 0 := by
    have h0 := hbd.self_of_nhds
    have hnorm0 : ‖((0, 0) : ℝ × ℝ)‖ = 0 := by simp
    rw [hnorm0, zero_pow (by norm_num), mul_zero] at h0
    exact abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
  have hdir : ∀ u : ℝ × ℝ,
      fderiv ℝ Φ (0, 0) u = 0 ∧ fderiv ℝ (fderiv ℝ Φ) (0, 0) u u = 0 := by
    intro u
    let Lu : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight u
    have hLu0 : Lu 0 = (0, 0) := by ext <;> simp [Lu]
    let ψ : ℝ → ℝ := fun t ↦ Φ (t • u)
    have hψ : AnalyticAt ℝ ψ 0 := hΦ.comp_of_eq (Lu.analyticAt 0) hLu0
    have hψ0 : ψ 0 = 0 := by
      change Φ ((0 : ℝ) • u) = 0
      rw [zero_smul]
      exact hΦ0
    let K : ℝ := C * ‖u‖ ^ 3
    have hK : 0 ≤ K := by positivity
    have hψ_bd : ∀ᶠ t : ℝ in 𝓝 0, |ψ t| ≤ K * |t| ^ 3 := by
      filter_upwards [(Lu.continuous.tendsto' 0 (0, 0) hLu0).eventually hbd] with t ht
      have hnorm : ‖t • u‖ ^ 3 = ‖u‖ ^ 3 * |t| ^ 3 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow]; ring
      calc
        |ψ t| ≤ C * ‖t • u‖ ^ 3 := ht
        _ = K * |t| ^ 3 := by rw [hnorm]; ring
    set ψ₁ : ℝ → ℝ := dslope ψ 0
    have hψ₁ : AnalyticAt ℝ ψ₁ 0 := hψ.dslope 0
    have hψ_eq1 : ∀ t : ℝ, ψ t = t * ψ₁ t := fun t ↦ by
      simpa [ψ₁, hψ0, smul_eq_mul] using (sub_smul_dslope ψ 0 t).symm
    have hψ₁0 : ψ₁ 0 = 0 := by
      refine apply_zero_of_abs_le_mul_abs (K := K) hψ₁.continuousAt ?_
      filter_upwards [hψ_bd, ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht ht1 htne
      have htpos : 0 < |t| := abs_pos.mpr htne
      have ht_le : |t| ≤ 1 := by
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at ht1; exact ht1.le
      refine le_of_mul_le_mul_left ?_ htpos
      calc
        |t| * |ψ₁ t| = |ψ t| := by rw [hψ_eq1 t, abs_mul]
        _ ≤ K * |t| ^ 3 := ht
        _ = |t| * (K * |t| ^ 2) := by ring
        _ ≤ |t| * (K * |t|) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK) htpos.le
            nlinarith
    set ψ₂ : ℝ → ℝ := dslope ψ₁ 0
    have hψ₂ : AnalyticAt ℝ ψ₂ 0 := hψ₁.dslope 0
    have hψ₁_eq : ∀ t : ℝ, ψ₁ t = t * ψ₂ t := fun t ↦ by
      simpa [ψ₂, hψ₁0, smul_eq_mul] using (sub_smul_dslope ψ₁ 0 t).symm
    have hψ₂0 : ψ₂ 0 = 0 := by
      refine apply_zero_of_abs_le_mul_abs (K := K) hψ₂.continuousAt ?_
      filter_upwards [hψ_bd] with t ht htne
      refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos (abs_pos.mpr htne))
      calc
        |t| ^ 2 * |ψ₂ t| = |ψ t| := by rw [hψ_eq1 t, hψ₁_eq t, abs_mul, abs_mul]; ring
        _ ≤ K * |t| ^ 3 := ht
        _ = |t| ^ 2 * (K * |t|) := by ring
    have hψ_sq : ψ = fun t ↦ t ^ 2 * ψ₂ t := by ext t; rw [hψ_eq1 t, hψ₁_eq t]; ring
    have hdψ_ev : ∀ᶠ t : ℝ in 𝓝 0, deriv ψ t = 2 * t * ψ₂ t + t ^ 2 * deriv ψ₂ t := by
      filter_upwards [hψ₂.eventually_analyticAt] with t ht
      rw [hψ_sq]
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa [pow_one] using (hasDerivAt_id t).fun_pow 2
      exact (h1.mul ht.differentiableAt.hasDerivAt).deriv
    have hdψ0 : deriv ψ 0 = 0 := by
      have h0 := hdψ_ev.self_of_nhds
      rw [hψ₂0] at h0
      norm_num at h0
      exact h0
    have hddψ0 : deriv (deriv ψ) 0 = 0 := by
      rw [EventuallyEq.deriv_eq hdψ_ev]
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t * ψ₂ t)
          ((2 * 1) * ψ₂ 0 + (2 * 0) * deriv ψ₂ 0) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul hψ₂.differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * deriv ψ₂ t)
          ((2 * 0) * deriv ψ₂ 0 + 0 ^ 2 * deriv (deriv ψ₂) 0) 0 := by
        have hsq0 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * 0) 0 := by
          simpa [pow_one] using (hasDerivAt_id (0 : ℝ)).fun_pow 2
        exact hsq0.mul hψ₂.deriv.differentiableAt.hasDerivAt
      simpa [hψ₂0] using (h1.fun_add h2).deriv
    have hLu_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s • u) u t := fun t ↦ by
      simpa using (hasDerivAt_id t).smul_const u
    have hdψ_fd : ∀ᶠ t : ℝ in 𝓝 0, deriv ψ t = fderiv ℝ Φ (t • u) u := by
      filter_upwards [(Lu.continuous.tendsto' 0 (0, 0) hLu0).eventually hΦ.eventually_analyticAt]
        with t ht
      exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hLu_d t)).deriv
    have hfd1 : fderiv ℝ Φ (0, 0) u = 0 := by
      have h0 := hdψ_fd.self_of_nhds
      rw [hdψ0, zero_smul] at h0
      exact h0.symm
    have hfd2 : fderiv ℝ (fderiv ℝ Φ) (0, 0) u u = 0 := by
      let evu : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
      have hf1 : HasFDerivAt (fun q ↦ fderiv ℝ Φ q u)
          (evu.comp (fderiv ℝ (fderiv ℝ Φ) (0, 0))) (0, 0) :=
        evu.hasFDerivAt.comp (0, 0) hΦ.fderiv.differentiableAt.hasFDerivAt
      have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Φ (t • u) u)
          (fderiv ℝ (fderiv ℝ Φ) (0, 0) u u) 0 := by
        have hz : ((0 : ℝ) • u) = (0, 0) := by ext <;> simp
        have hf1' : HasFDerivAt (fun q ↦ fderiv ℝ Φ q u)
            (evu.comp (fderiv ℝ (fderiv ℝ Φ) (0, 0))) ((0 : ℝ) • u) := hz.symm ▸ hf1
        exact hf1'.comp_hasDerivAt 0 (hLu_d 0)
      have hd_eq : deriv (fun t : ℝ ↦ fderiv ℝ Φ (t • u) u) 0 = deriv (deriv ψ) 0 :=
        (EventuallyEq.deriv_eq hdψ_fd).symm
      rwa [hcomp.deriv, hddψ0] at hd_eq
    exact ⟨hfd1, hfd2⟩
  refine ⟨hΦ0, ContinuousLinearMap.ext fun u ↦ (hdir u).1, ?_⟩
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [zero_apply,
    TauCeti.SymplecticForm.fderiv_hamiltonianVectorField_apply_eq_zero_iff
      TauCeti.stdSymplecticForm hΦ.fderiv.differentiableAt u]
  intro w
  have hsymm : IsSymmSndFDerivAt ℝ Φ (0, 0) :=
    (hΦ.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  have huw := (hdir (u + w)).2
  have huu := (hdir u).2
  have hww := (hdir w).2
  simp only [map_add, add_apply] at huw
  have hsw : fderiv ℝ (fderiv ℝ Φ) (0, 0) w u = fderiv ℝ (fderiv ℝ Φ) (0, 0) u w := hsymm w u
  linarith

private noncomputable def realEmbThree : ℝ × (ℝ × ℝ) →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun i : Fin 3 ↦
    match i with
    | 0 => Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
    | 1 => Complex.ofRealCLM.comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    | 2 => Complex.ofRealCLM.comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private noncomputable def complexProjTwo : (Fin 3 → ℂ) →L[ℂ] (Bool → ℂ) :=
  ContinuousLinearMap.pi fun b : Bool ↦
    match b with
    | false => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 1
    | true => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 0

private lemma complexProjTwo_realEmbThree (δ : ℝ) (p : ℝ × ℝ) (b : Bool) :
    complexProjTwo (realEmbThree (δ, p)) b = (if b then (δ : ℂ) else (p.1 : ℂ)) := by
  cases b <;> rfl

private lemma local_auxHamiltonian_chart
    {g : ℝ → ℝ} {G : ℂ → ℂ} {r_g M r_y : ℝ}
    (hr_g : 0 < r_g) (hM : 0 ≤ M) (hr_y : 0 < r_y) (hry_sq : r_y ^ 2 ≤ r_g / 8)
    (hG_an : AnalyticOnNhd ℂ G (ball 0 r_g)) (hg_an : AnalyticOnNhd ℝ g (ball 0 r_g))
    (hg0 : g 0 = 0) (hG_real : ∀ u ∈ ball (0 : ℝ) r_g, G (u : ℂ) = (g u : ℂ))
    (hG_bd : ∀ k : ℕ, ∀ w : ℂ, ‖w‖ ≤ r_g / 2 → ‖auxCoeffSeq G k w‖ ≤ (r_g / 2) ^ (-(k : ℤ)) * M)
    {v : ℝ → ℝ → ℝ} {r₀ ε₀ : ℝ}
    (hv : AnalyticOnNhd ℝ (Function.uncurry v) (ball 0 r₀ ×ˢ Ioo (-ε₀) (1 + ε₀)))
    (hv_zero : ∀ δ ∈ Ioo (-ε₀) (1 + ε₀), v 0 δ = 0)
    (hv_pde : ∀ x ∈ ball 0 r₀, ∀ δ ∈ Ioo (-ε₀) (1 + ε₀),
      deriv (fun t ↦ v x t) δ = -g (v x δ ^ 2) * deriv (fun ξ ↦ v ξ δ) x)
    {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Ioo (-ε₀) (1 + ε₀)) (hr₀ : 0 < r₀) :
    let F : ℝ → ℝ × ℝ → ℝ := fun δ p ↦
      ∑' k : ℕ, p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2)
    ∃ ρ > 0,
      (∀ δ ∈ Ioo (δ₀ - ρ) (δ₀ + ρ), ∀ p : ℝ × ℝ, p.1 ∈ ball 0 ρ → p.2 ∈ ball 0 r_y →
        AnalyticAt ℝ (Function.uncurry F) (δ, p)) ∧
      (∀ δ ∈ Ioo (δ₀ - ρ) (δ₀ + ρ), ∀ p : ℝ × ℝ, p.1 ∈ ball 0 ρ → p.2 ∈ ball 0 r_y →
        HasSum (fun k : ℕ ↦ p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2)) (F δ p)) ∧
      (∀ δ ∈ Ioo (δ₀ - ρ) (δ₀ + ρ),
        F δ (0, 0) = 0 ∧
        fderiv ℝ (F δ) (0, 0) = 0 ∧
        fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField (F δ)) (0, 0) = 0) ∧
      (∀ δ ∈ Ioo (δ₀ - ρ) (δ₀ + ρ), ∀ p : ℝ × ℝ, p.1 ∈ ball 0 ρ → p.2 ∈ ball 0 r_y →
        deriv (fun t ↦ hamiltonian (potentialFromCoord fun x ↦ v x t) p) δ =
          TauCeti.stdSymplecticForm.poissonBracket (F δ)
            (hamiltonian (potentialFromCoord fun x ↦ v x δ)) p) := by
  intro F
  let toProd₂ : (Bool → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool ↦ ℝ) false).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool ↦ ℝ) true)
  let a₀ : Bool → ℝ := fun b ↦ if b then δ₀ else 0
  have hv_pi : AnalyticAt ℝ (Function.uncurry v ∘ toProd₂) a₀ :=
    (hv (0, δ₀) ⟨mem_ball_self hr₀, hδ₀⟩).comp_of_eq (toProd₂.analyticAt a₀) (by simp [toProd₂, a₀])
  obtain ⟨ρ₁, hρ₁_pos, V_C, hVC_an, hVC_real, -⟩ := hv_pi.exists_complexification
  let a_C : Bool → ℂ := fun b ↦ (a₀ b : ℂ)
  have hVC0 : V_C a_C = 0 := by
    simpa [a_C, a₀, toProd₂, hv_zero δ₀ hδ₀] using hVC_real a₀ (mem_ball_self hρ₁_pos)
  have hVC_sq_nhds : {z : Bool → ℂ | ‖V_C z ^ 2‖ ≤ r_g / 2} ∈ 𝓝 a_C := by
    have hcont : ContinuousAt (fun z : Bool → ℂ ↦ ‖V_C z ^ 2‖) a_C :=
      (((hVC_an a_C (mem_ball_self hρ₁_pos)).continuousAt).pow 2).norm
    have hval : ‖V_C a_C ^ 2‖ < r_g / 2 := by
      rw [hVC0, zero_pow two_ne_zero, norm_zero]
      linarith
    exact hcont.tendsto.eventually (Iic_mem_nhds hval)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ := Metric.mem_nhds_iff.mp hVC_sq_nhds
  let η_δ : ℝ := min (δ₀ - (-ε₀)) (1 + ε₀ - δ₀)
  have hη_δ_pos : 0 < η_δ := lt_min (by linarith [hδ₀.1]) (by linarith [hδ₀.2])
  let ρ : ℝ := min (min ρ₁ ρ₂) (min r₀ η_δ)
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ₁_pos hρ₂_pos) (lt_min hr₀ hη_δ_pos)
  have hρ_le_ρ₁ : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_le_ρ₂ : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_le_r₀ : ρ ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_le_η : ρ ≤ η_δ := (min_le_right _ _).trans (min_le_right _ _)
  have hIoo_sub : Ioo (δ₀ - ρ) (δ₀ + ρ) ⊆ Ioo (-ε₀) (1 + ε₀) := by
    intro δ hδ
    have h1 : ρ ≤ δ₀ - (-ε₀) := hρ_le_η.trans (min_le_left _ _)
    have h2 : ρ ≤ 1 + ε₀ - δ₀ := hρ_le_η.trans (min_le_right _ _)
    exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  let Ω : Set (Fin 3 → ℂ) :=
    (complexProjTwo ⁻¹' ball a_C ρ) ∩ ((fun w : Fin 3 → ℂ ↦ w 2) ⁻¹' ball (0 : ℂ) r_y)
  have hΩ_open : IsOpen Ω :=
    (isOpen_ball.preimage complexProjTwo.continuous).inter
      (isOpen_ball.preimage (continuous_apply 2))
  let T : ℕ → (Fin 3 → ℂ) → ℂ := fun k w ↦
    w 2 ^ (2 * k + 1) * auxCoeffSeq G k (V_C (complexProjTwo w) ^ 2)
  have hVC_sq_le : ∀ z ∈ ball a_C ρ, ‖V_C z ^ 2‖ ≤ r_g / 2 :=
    fun z hz ↦ hρ₂_sub (ball_subset_ball hρ_le_ρ₂ hz)
  have hVC_sq_ball : ∀ z ∈ ball a_C ρ, V_C z ^ 2 ∈ ball (0 : ℂ) r_g := fun z hz ↦ by
    rw [mem_ball, dist_zero_right]; linarith [hVC_sq_le z hz]
  have hT_an : ∀ k : ℕ, AnalyticOnNhd ℂ (T k) Ω := by
    intro k w hw
    have hw2 : AnalyticAt ℂ (fun z : Fin 3 → ℂ ↦ z 2 ^ (2 * k + 1)) w :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 ↦ ℂ) 2).analyticAt w).pow _
    have hw_sq : AnalyticAt ℂ (fun z : Fin 3 → ℂ ↦ V_C (complexProjTwo z) ^ 2) w :=
      ((hVC_an _ (ball_subset_ball hρ_le_ρ₁ hw.1)).comp (complexProjTwo.analyticAt w)).pow 2
    have haux_an : AnalyticAt ℂ (auxCoeffSeq G k) (V_C (complexProjTwo w) ^ 2) := by
      rw [auxCoeffSeq_def]
      exact analyticAt_const.mul (analyticAt_iteratedDeriv (hG_an _ (hVC_sq_ball _ hw.1)) k)
    exact hw2.mul (AnalyticAt.comp (g := auxCoeffSeq G k) haux_an hw_sq)
  let ub : ℕ → ℝ := fun k ↦ (M * r_y) * (1 / 4 : ℝ) ^ k
  have hub_sum : Summable ub :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (M * r_y)
  have hT_bd : ∀ k : ℕ, ∀ w ∈ Ω, ‖T k w‖ ≤ ub k := by
    intro k w hw
    have hy_lt : ‖w 2‖ ≤ r_y := by
      have h : w 2 ∈ ball (0 : ℂ) r_y := hw.2
      rw [mem_ball, dist_zero_right] at h; exact h.le
    have haux_le : ‖auxCoeffSeq G k (V_C (complexProjTwo w) ^ 2)‖ ≤
        ((r_g / 2) ^ k)⁻¹ * M := by
      simpa [zpow_neg, zpow_natCast] using hG_bd k _ (hVC_sq_le _ hw.1)
    have hpow_y : ‖w 2‖ ^ (2 * k + 1) ≤ r_y * (r_y ^ 2) ^ k :=
      (pow_le_pow_left₀ (norm_nonneg _) hy_lt _).trans_eq (by ring)
    have hratio_pow : (r_y ^ 2 / (r_g / 2)) ^ k ≤ (1 / 4 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith)) k
    calc
      ‖T k w‖ = ‖w 2‖ ^ (2 * k + 1) * ‖auxCoeffSeq G k (V_C (complexProjTwo w) ^ 2)‖ := by
        simp [T, norm_pow]
      _ ≤ (r_y * (r_y ^ 2) ^ k) * (((r_g / 2) ^ k)⁻¹ * M) :=
        mul_le_mul hpow_y haux_le (norm_nonneg _) (by positivity)
      _ = (M * r_y) * ((r_y ^ 2) ^ k / (r_g / 2) ^ k) := by rw [div_eq_mul_inv]; ring
      _ = (M * r_y) * (r_y ^ 2 / (r_g / 2)) ^ k := by rw [← div_pow]
      _ ≤ (M * r_y) * (1 / 4 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hratio_pow (by positivity)
  let F_C : (Fin 3 → ℂ) → ℂ := fun w ↦ ∑' k : ℕ, T k w
  have hFC_an : AnalyticOnNhd ℂ F_C Ω := by
    refine (continuousOn_tsum (fun k ↦ (hT_an k).continuousOn) hub_sum hT_bd
      ).analyticOnNhd_of_differentiableAt_update hΩ_open ?_
    intro w hw i
    let U : Set ℂ := {ζ : ℂ | Function.update w i ζ ∈ Ω}
    have hupd_diff : Differentiable ℂ (fun ζ : ℂ ↦ Function.update w i ζ) :=
      differentiable_pi.mpr fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji]
    have hU_open : IsOpen U := hΩ_open.preimage (continuous_const.update i continuous_id)
    exact (Complex.differentiableOn_tsum_of_summable_norm hub_sum
      (fun k ζ hζ ↦ (((hT_an k _ hζ).differentiableAt).comp ζ
        (hupd_diff ζ)).differentiableWithinAt)
      hU_open (fun k ζ hζ ↦ hT_bd k _ hζ)).differentiableAt
      (hU_open.mem_nhds (by simpa [U] using hw))
  have hreal_mem : ∀ δ ∈ Ioo (δ₀ - ρ) (δ₀ + ρ), ∀ p : ℝ × ℝ,
      p.1 ∈ ball 0 ρ → p.2 ∈ ball 0 r_y →
      realEmbThree (δ, p) ∈ Ω ∧ (fun b : Bool ↦ if b then δ else p.1) ∈ ball a₀ ρ := by
    intro δ hδ p hp1 hp2
    have hqa₀ : (fun b : Bool ↦ if b then δ else p.1) ∈ ball a₀ ρ := by
      rw [mem_ball, dist_pi_lt_iff hρ_pos]
      intro b; cases b
      · simpa [a₀] using hp1
      · simp only [a₀, ↓reduceIte, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    refine ⟨⟨?_, ?_⟩, hqa₀⟩
    · change complexProjTwo (realEmbThree (δ, p)) ∈ ball a_C ρ
      rw [mem_ball, dist_pi_lt_iff hρ_pos]
      intro b; rw [complexProjTwo_realEmbThree]; cases b
      · simpa [a_C, a₀, mem_ball, dist_zero_right] using hp1
      · simp only [a_C, a₀, ↓reduceIte, Complex.dist_eq, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    · simpa [realEmbThree, mem_ball, dist_zero_right] using hp2
  have hv_sq_bounds : ∀ δ ∈ Ioo (δ₀ - ρ) (δ₀ + ρ), ∀ x ∈ ball (0 : ℝ) ρ,
      V_C (fun b : Bool ↦ ((if b then δ else x : ℝ) : ℂ)) = (v x δ : ℂ) ∧
      |v x δ ^ 2| ≤ r_g / 2 ∧ v x δ ^ 2 ∈ ball (0 : ℝ) r_g := by
    intro δ hδ x hx
    obtain ⟨hwΩ, hqa₀⟩ := hreal_mem δ hδ (x, 0) hx (mem_ball_self hr_y)
    have hproj : complexProjTwo (realEmbThree (δ, (x, 0))) =
        fun b : Bool ↦ ((if b then δ else x : ℝ) : ℂ) := by ext b; cases b <;> rfl
    have hval : V_C (fun b : Bool ↦ ((if b then δ else x : ℝ) : ℂ)) = (v x δ : ℂ) := by
      simpa [toProd₂] using hVC_real _ (ball_subset_ball hρ_le_ρ₁ hqa₀)
    have hle : |v x δ ^ 2| ≤ r_g / 2 := by
      have hc := hVC_sq_le _ hwΩ.1
      rw [hproj, hval] at hc
      simpa [Complex.norm_real, Real.norm_eq_abs] using hc
    refine ⟨hval, hle, ?_⟩
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith
  have hT_real : ∀ δ ∈ Ioo (δ₀ - ρ) (δ₀ + ρ), ∀ p : ℝ × ℝ,
      p.1 ∈ ball 0 ρ → p.2 ∈ ball 0 r_y → ∀ k : ℕ,
      T k (realEmbThree (δ, p)) =
        ((p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2) : ℝ) : ℂ) := by
    intro δ hδ p hp1 _ k
    obtain ⟨hVC_val, -, hv_sq_mem⟩ := hv_sq_bounds δ hδ p.1 hp1
    have hproj : complexProjTwo (realEmbThree (δ, p)) =
        fun b : Bool ↦ ((if b then δ else p.1 : ℝ) : ℂ) := by ext b; cases b <;> rfl
    have haux_eq := auxCoeffSeq_complex_eq_ofReal hG_an hg_an hG_real k hv_sq_mem
    have hsq_cast : ((v p.1 δ : ℂ) ^ 2) = ((v p.1 δ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    change (p.2 : ℂ) ^ (2 * k + 1) *
      auxCoeffSeq G k (V_C (complexProjTwo (realEmbThree (δ, p))) ^ 2) = _
    rw [hproj, hVC_val, hsq_cast, haux_eq]
    push_cast
    rfl
  have hHasSum : ∀ δ ∈ Ioo (δ₀ - ρ) (δ₀ + ρ), ∀ p : ℝ × ℝ,
      p.1 ∈ ball 0 ρ → p.2 ∈ ball 0 r_y →
      HasSum (fun k : ℕ ↦ p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2)) (F δ p) ∧
        F_C (realEmbThree (δ, p)) = (F δ p : ℂ) := by
    intro δ hδ p hp1 hp2
    obtain ⟨hwΩ, -⟩ := hreal_mem δ hδ p hp1 hp2
    have hsumC : HasSum (fun k : ℕ ↦ T k (realEmbThree (δ, p))) (F_C (realEmbThree (δ, p))) :=
      (Summable.of_norm_bounded hub_sum fun k ↦ hT_bd k _ hwΩ).hasSum
    have hre_sum : HasSum (fun k : ℕ ↦ p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2))
        ((F_C (realEmbThree (δ, p))).re) := by
      have hre := Complex.reCLM.hasSum hsumC
      have hcongr : (fun k : ℕ ↦ (T k (realEmbThree (δ, p))).re) =
          fun k : ℕ ↦ p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2) :=
        funext fun k ↦ by rw [hT_real δ hδ p hp1 hp2 k, Complex.ofReal_re]
      rwa [← hcongr]
    have hF_hs : HasSum (fun k : ℕ ↦ p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2)) (F δ p) :=
      hre_sum.summable.hasSum
    have hsum_cast : HasSum (fun k : ℕ ↦ T k (realEmbThree (δ, p))) (F δ p : ℂ) := by
      have hc := Complex.ofRealCLM.hasSum hF_hs
      have hcongr : (fun k : ℕ ↦ T k (realEmbThree (δ, p))) =
          fun k : ℕ ↦ ((p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2) : ℝ) : ℂ) :=
        funext (hT_real δ hδ p hp1 hp2)
      rwa [hcongr]
    exact ⟨hF_hs, hsumC.unique hsum_cast⟩
  have hAn : ∀ δ ∈ Ioo (δ₀ - ρ) (δ₀ + ρ), ∀ p : ℝ × ℝ,
      p.1 ∈ ball 0 ρ → p.2 ∈ ball 0 r_y →
      AnalyticAt ℝ (Function.uncurry F) (δ, p) := by
    intro δ hδ p hp1 hp2
    obtain ⟨hwΩ, -⟩ := hreal_mem δ hδ p hp1 hp2
    have hmodel : AnalyticAt ℝ (fun q : ℝ × (ℝ × ℝ) ↦ (F_C (realEmbThree q)).re) (δ, p) :=
      (Complex.reCLM.analyticAt _).comp
        (((hFC_an _ hwΩ).restrictScalars (𝕜 := ℝ)).comp (realEmbThree.analyticAt (δ, p)))
    have hW_open : IsOpen (Ioo (δ₀ - ρ) (δ₀ + ρ) ×ˢ (ball (0 : ℝ) ρ ×ˢ ball (0 : ℝ) r_y)) :=
      isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)
    refine hmodel.congr ?_
    filter_upwards [hW_open.mem_nhds ⟨hδ, hp1, hp2⟩] with q hq
    rw [(hHasSum q.1 hq.1 q.2 hq.2.1 hq.2.2).2, Complex.ofReal_re]
    rfl
  have hOrigin : ∀ δ ∈ Ioo (δ₀ - ρ) (δ₀ + ρ),
      F δ (0, 0) = 0 ∧
      fderiv ℝ (F δ) (0, 0) = 0 ∧
      fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField (F δ)) (0, 0) = 0 := by
    intro δ hδ
    have hδ_dom : δ ∈ Ioo (-ε₀) (1 + ε₀) := hIoo_sub hδ
    have hFδ_an : AnalyticAt ℝ (F δ) (0, 0) :=
      (hAn δ hδ (0, 0) (mem_ball_self hρ_pos) (mem_ball_self hr_y)).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl
    have hv_an0 : AnalyticAt ℝ (fun x : ℝ ↦ v x δ) 0 :=
      (hv (0, δ) ⟨mem_ball_self hr₀, hδ_dom⟩).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl
    have hv0 : v 0 δ = 0 := hv_zero δ hδ_dom
    let v₁ : ℝ → ℝ := dslope (fun x ↦ v x δ) 0
    let g₁ : ℝ → ℝ := dslope g 0
    have hv_eq : ∀ x : ℝ, v x δ = x * v₁ x := fun x ↦ by
      simpa [v₁, hv0, smul_eq_mul] using (sub_smul_dslope (fun ξ ↦ v ξ δ) 0 x).symm
    have hg_eq : ∀ u : ℝ, g u = u * g₁ u := fun u ↦ by
      simpa [g₁, hg0, smul_eq_mul] using (sub_smul_dslope g 0 u).symm
    have hv₁_bd : ∀ᶠ x : ℝ in 𝓝 0, |v₁ x| ≤ |v₁ 0| + 1 := by
      have hlt : ‖v₁ 0‖ < |v₁ 0| + 1 := by rw [Real.norm_eq_abs]; linarith
      exact (hv_an0.dslope 0).continuousAt.norm.tendsto.eventually (Iic_mem_nhds hlt)
    have hg₁_bd : ∀ᶠ x : ℝ in 𝓝 0, |g₁ (v x δ ^ 2)| ≤ |g₁ 0| + 1 := by
      have h0sq : v 0 δ ^ 2 = 0 := by rw [hv0, zero_pow two_ne_zero]
      have hc2 : ContinuousAt g₁ (v 0 δ ^ 2) :=
        h0sq.symm ▸ ((hg_an 0 (mem_ball_self hr_g)).dslope 0).continuousAt
      have hc1 : ContinuousAt (fun x ↦ v x δ ^ 2) 0 := hv_an0.continuousAt.fun_pow 2
      have hlt : |g₁ (v 0 δ ^ 2)| < |g₁ 0| + 1 := by rw [h0sq]; linarith
      exact (ContinuousAt.comp (g := g₁) (f := fun x ↦ v x δ ^ 2) hc2 hc1).abs.tendsto.eventually
        (Iic_mem_nhds hlt)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hv₁_bd.and hg₁_bd)
    let r_loc : ℝ := min r₁ (min ρ r_y)
    let C₁ : ℝ := (|g₁ 0| + 1) * (|v₁ 0| + 1) ^ 2
    let C₂ : ℝ := (4 / 3 : ℝ) * M / (r_g / 2)
    refine vanishing_at_origin_of_cubic_bound (C := C₁ + C₂) hFδ_an (by positivity) ?_
    filter_upwards [ball_mem_nhds ((0, 0) : ℝ × ℝ) (lt_min hr₁_pos (lt_min hρ_pos hr_y))] with p hp
    have hlt_loc : max |p.1| |p.2| < r_loc := by
      simpa only [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero] using hp
    have hp1_lt : |p.1| < r_loc := (le_max_left _ _).trans_lt hlt_loc
    have hp2_lt : |p.2| < r_loc := (le_max_right _ _).trans_lt hlt_loc
    have hp1_ρ : p.1 ∈ ball (0 : ℝ) ρ := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact hp1_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hp2_ry : p.2 ∈ ball (0 : ℝ) r_y := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact hp2_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hv₁_x, hg₁_x⟩ := hr₁_sub (by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; exact hp1_lt.trans_le (min_le_left _ _))
    have htail_hs : HasSum
        (fun k : ℕ ↦ p.2 ^ (2 * (k + 1) + 1) * auxCoeffSeq g (k + 1) (v p.1 δ ^ 2))
        (F δ p - p.2 * g (v p.1 δ ^ 2)) := by
      simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' (f := fun k : ℕ ↦
        p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2)) 1).mpr
        (hHasSum δ hδ p hp1_ρ hp2_ry).1
    have hp1_norm : |p.1| ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have hp2_norm : |p.2| ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have hk0_le : |p.2 * g (v p.1 δ ^ 2)| ≤ C₁ * ‖p‖ ^ 3 := by
      rw [hg_eq, hv_eq, abs_mul, abs_mul, abs_pow, abs_mul]
      have hv_sq : (|p.1| * |v₁ p.1|) ^ 2 ≤ (|v₁ 0| + 1) ^ 2 * |p.1| ^ 2 := by
        calc
          (|p.1| * |v₁ p.1|) ^ 2 = |v₁ p.1| ^ 2 * |p.1| ^ 2 := by ring
          _ ≤ (|v₁ 0| + 1) ^ 2 * |p.1| ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hv₁_x 2) (sq_nonneg _)
      calc
        |p.2| * ((|p.1| * |v₁ p.1|) ^ 2 * |g₁ ((p.1 * v₁ p.1) ^ 2)|)
            ≤ |p.2| * (((|v₁ 0| + 1) ^ 2 * |p.1| ^ 2) * (|g₁ 0| + 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hv_sq (by rwa [← hv_eq]) (abs_nonneg _) (by positivity)) (abs_nonneg _)
        _ = C₁ * (|p.2| * |p.1| ^ 2) := by ring
        _ ≤ C₁ * (‖p‖ * ‖p‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hp2_norm
                (pow_le_pow_left₀ (abs_nonneg _) hp1_norm 2) (sq_nonneg _) (norm_nonneg _))
                (by positivity)
        _ = C₁ * ‖p‖ ^ 3 := by ring
    obtain ⟨-, hv_sq_le, hv_sq_mem⟩ := hv_sq_bounds δ hδ p.1 hp1_ρ
    have htail_term : ∀ k : ℕ,
        ‖p.2 ^ (2 * (k + 1) + 1) * auxCoeffSeq g (k + 1) (v p.1 δ ^ 2)‖ ≤
          (|p.2| ^ 3 * (M / (r_g / 2))) * (1 / 4 : ℝ) ^ k := by
      intro k
      have haux_norm : |auxCoeffSeq g (k + 1) (v p.1 δ ^ 2)| ≤
          ((r_g / 2) ^ k * (r_g / 2))⁻¹ * M := by
        have hb := hG_bd (k + 1) ((v p.1 δ ^ 2 : ℝ) : ℂ)
          (by simpa [Complex.norm_real, Real.norm_eq_abs] using hv_sq_le)
        rw [auxCoeffSeq_complex_eq_ofReal hG_an hg_an hG_real (k + 1) hv_sq_mem,
          Complex.norm_real, Real.norm_eq_abs, zpow_neg, zpow_natCast, pow_succ] at hb
        exact hb
      have hy_le : |p.2| ≤ r_y := by
        rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hp2_ry; exact hp2_ry.le
      have hpow : |p.2| ^ (2 * (k + 1) + 1) ≤ |p.2| ^ 3 * (r_y ^ 2) ^ k := by
        rw [show 2 * (k + 1) + 1 = 3 + 2 * k by ring, pow_add, pow_mul]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hy_le 2) k)
          (by positivity)
      have hratio : (r_y ^ 2 / (r_g / 2)) ^ k ≤ (1 / 4 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith)) k
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        |p.2| ^ (2 * (k + 1) + 1) * |auxCoeffSeq g (k + 1) (v p.1 δ ^ 2)|
            ≤ (|p.2| ^ 3 * (r_y ^ 2) ^ k) * (((r_g / 2) ^ k * (r_g / 2))⁻¹ * M) :=
              mul_le_mul hpow haux_norm (abs_nonneg _) (by positivity)
        _ = (|p.2| ^ 3 * (M / (r_g / 2))) * ((r_y ^ 2) ^ k / (r_g / 2) ^ k) := by
              rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = (|p.2| ^ 3 * (M / (r_g / 2))) * (r_y ^ 2 / (r_g / 2)) ^ k := by rw [← div_pow]
        _ ≤ (|p.2| ^ 3 * (M / (r_g / 2))) * (1 / 4 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
    have hgeom_hs : HasSum (fun k : ℕ ↦ (|p.2| ^ 3 * (M / (r_g / 2))) * (1 / 4 : ℝ) ^ k)
        (C₂ * |p.2| ^ 3) := by
      have hg4 := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      have hval : (|p.2| ^ 3 * (M / (r_g / 2))) * (1 - (1 / 4 : ℝ))⁻¹ = C₂ * |p.2| ^ 3 := by
        simp only [C₂]; ring
      rw [← hval]; exact hg4.mul_left _
    have htail_le : |F δ p - p.2 * g (v p.1 δ ^ 2)| ≤ C₂ * ‖p‖ ^ 3 := by
      have h1 : ‖F δ p - p.2 * g (v p.1 δ ^ 2)‖ ≤ C₂ * |p.2| ^ 3 := by
        rw [← htail_hs.tsum_eq, ← hgeom_hs.tsum_eq]
        exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          htail_term hgeom_hs.summable)).trans
          (Summable.tsum_le_tsum htail_term
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_term hgeom_hs.summable)
            hgeom_hs.summable)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) hp2_norm 3) (by positivity))
    have htri : |F δ p| ≤ |p.2 * g (v p.1 δ ^ 2)| + |F δ p - p.2 * g (v p.1 δ ^ 2)| := by
      have h := abs_add_le (p.2 * g (v p.1 δ ^ 2)) (F δ p - p.2 * g (v p.1 δ ^ 2))
      rwa [add_sub_cancel] at h
    linarith
  have hPoisson : ∀ δ ∈ Ioo (δ₀ - ρ) (δ₀ + ρ), ∀ p : ℝ × ℝ,
      p.1 ∈ ball 0 ρ → p.2 ∈ ball 0 r_y →
      deriv (fun t ↦ hamiltonian (potentialFromCoord fun x ↦ v x t) p) δ =
        TauCeti.stdSymplecticForm.poissonBracket (F δ)
          (hamiltonian (potentialFromCoord fun x ↦ v x δ)) p := by
    intro δ hδ p hp1 hp2
    have hδ_dom : δ ∈ Ioo (-ε₀) (1 + ε₀) := hIoo_sub hδ
    have hp1_r₀ : p.1 ∈ ball (0 : ℝ) r₀ := ball_subset_ball hρ_le_r₀ hp1
    have hFδ_diff : DifferentiableAt ℝ (F δ) p :=
      ((hAn δ hδ p hp1 hp2).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hd_emb1 : HasDerivAt (fun ξ : ℝ ↦ (ξ, p.2)) (1, 0) p.1 := by
      simpa using ((hasDerivAt_id p.1).hasFDerivAt.prodMk
        (hasDerivAt_const p.1 p.2).hasFDerivAt).hasDerivAt
    have hd_emb2 : HasDerivAt (fun η : ℝ ↦ (p.1, η)) (0, 1) p.2 := by
      simpa using ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
        (hasDerivAt_id p.2).hasFDerivAt).hasDerivAt
    have hdx_F : fderiv ℝ (F δ) p (1, 0) = deriv (fun ξ : ℝ ↦ F δ (ξ, p.2)) p.1 :=
      (hFδ_diff.hasFDerivAt.comp_hasDerivAt p.1 hd_emb1).deriv.symm
    have hdy_F : fderiv ℝ (F δ) p (0, 1) = deriv (fun η : ℝ ↦ F δ (p.1, η)) p.2 :=
      (hFδ_diff.hasFDerivAt.comp_hasDerivAt p.2 hd_emb2).deriv.symm
    obtain ⟨hwΩ, -⟩ := hreal_mem δ hδ p hp1 hp2
    have hv_x_an : ∀ ξ ∈ ball (0 : ℝ) ρ, AnalyticAt ℝ (fun s : ℝ ↦ v s δ) ξ :=
      fun ξ hξ ↦ (hv (ξ, δ) ⟨ball_subset_ball hρ_le_r₀ hξ, hδ_dom⟩).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl
    -- Term-by-term x-derivative via complex Weierstrass differentiation
    let embX : ℂ → Fin 3 → ℂ := fun ζ ↦ Function.update (realEmbThree (δ, p)) 1 ζ
    have hembX_diff : Differentiable ℂ embX :=
      differentiable_pi.mpr fun j ↦ by
        by_cases hj : j = 1
        · subst hj; simp [embX]
        · simp [embX, Function.update_of_ne hj]
    have hembX_Ω : ∀ ζ ∈ ball (0 : ℂ) ρ, embX ζ ∈ Ω := by
      intro ζ hζ
      refine ⟨?_, by simpa [embX] using hwΩ.2⟩
      change complexProjTwo (embX ζ) ∈ ball a_C ρ
      rw [mem_ball, dist_pi_lt_iff hρ_pos]
      intro b; cases b
      · simpa [complexProjTwo, embX, a_C, a₀] using hζ
      · have hb : complexProjTwo (realEmbThree (δ, p)) ∈ ball a_C ρ := hwΩ.1
        rw [mem_ball, dist_pi_lt_iff hρ_pos] at hb
        simpa [complexProjTwo, embX] using hb true
    have hp1C : (p.1 : ℂ) ∈ ball (0 : ℂ) ρ := by simpa [mem_ball, dist_zero_right] using hp1
    have hembX_real : ∀ ξ : ℝ, embX (ξ : ℂ) = realEmbThree (δ, (ξ, p.2)) :=
      fun ξ ↦ by ext i; fin_cases i <;> rfl
    have hsum_dxC := Complex.hasSum_deriv_of_summable_norm (F := fun k ζ ↦ T k (embX ζ)) hub_sum
      (fun k ζ hζ ↦ (((hT_an k _ (hembX_Ω ζ hζ)).differentiableAt).comp ζ
        (hembX_diff ζ)).differentiableWithinAt)
      isOpen_ball (fun k ζ hζ ↦ hT_bd k _ (hembX_Ω ζ hζ)) hp1C
    have hFC_dx_eq : deriv (fun ζ : ℂ ↦ F_C (embX ζ)) (p.1 : ℂ) =
        ((deriv (fun ξ : ℝ ↦ F δ (ξ, p.2)) p.1 : ℝ) : ℂ) := by
      have hdiff_F1 : DifferentiableAt ℝ (fun ξ : ℝ ↦ F δ (ξ, p.2)) p.1 := by
        change DifferentiableAt ℝ ((F δ) ∘ fun ξ : ℝ ↦ (ξ, p.2)) p.1
        exact (hFδ_diff.hasFDerivAt.comp_hasDerivAt p.1 hd_emb1).differentiableAt
      exact deriv_complex_eq_ofReal_deriv
        (Φ := fun ζ : ℂ ↦ F_C (embX ζ)) (φ := fun ξ : ℝ ↦ F δ (ξ, p.2))
        (((hFC_an _ (hembX_Ω _ hp1C)).differentiableAt).comp _ (hembX_diff _))
        hdiff_F1
        (by
          filter_upwards [isOpen_ball.mem_nhds hp1] with ξ hξ
          rw [hembX_real, (hHasSum δ hδ (ξ, p.2) hξ hp2).2])
    have hTk_dx_eq : ∀ k : ℕ, deriv (fun ζ : ℂ ↦ T k (embX ζ)) (p.1 : ℂ) =
        ((p.2 ^ (2 * k + 1) * deriv (fun ξ : ℝ ↦ auxCoeffSeq g k (v ξ δ ^ 2)) p.1 : ℝ) : ℂ) := by
      intro k
      have haux_diff : DifferentiableAt ℝ (auxCoeffSeq g k) (v p.1 δ ^ 2) := by
        rw [auxCoeffSeq_def]
        exact (analyticAt_iteratedDeriv
          (hg_an _ (hv_sq_bounds δ hδ p.1 hp1).2.2) k).differentiableAt.const_mul _
      have hv_sq_diff : DifferentiableAt ℝ (fun ξ : ℝ ↦ v ξ δ ^ 2) p.1 :=
        (hv_x_an p.1 hp1).differentiableAt.fun_pow 2
      have hcomp_diff : DifferentiableAt ℝ (fun ξ : ℝ ↦ auxCoeffSeq g k (v ξ δ ^ 2)) p.1 := by
        change DifferentiableAt ℝ ((auxCoeffSeq g k) ∘ fun ξ : ℝ ↦ v ξ δ ^ 2) p.1
        exact haux_diff.comp p.1 hv_sq_diff
      have hTr_diff : DifferentiableAt ℝ
          (fun ξ : ℝ ↦ p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v ξ δ ^ 2)) p.1 :=
        hcomp_diff.const_mul _
      rw [deriv_complex_eq_ofReal_deriv
        (Φ := fun ζ : ℂ ↦ T k (embX ζ))
        (φ := fun ξ : ℝ ↦ p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v ξ δ ^ 2))
        (((hT_an k _ (hembX_Ω _ hp1C)).differentiableAt).comp _ (hembX_diff _)) hTr_diff
        (by
          filter_upwards [isOpen_ball.mem_nhds hp1] with ξ hξ
          rw [hembX_real]; exact hT_real δ hδ (ξ, p.2) hξ hp2 k),
        deriv_const_mul_field]
    have hsum_dx : HasSum
        (fun k : ℕ ↦ p.2 ^ (2 * k + 1) * deriv (fun ξ : ℝ ↦ auxCoeffSeq g k (v ξ δ ^ 2)) p.1)
        (deriv (fun ξ : ℝ ↦ F δ (ξ, p.2)) p.1) := by
      have hre := Complex.reCLM.hasSum hsum_dxC
      have hFC_dx_eq' : deriv (fun w : ℂ ↦ ∑' i : ℕ, T i (embX w)) (p.1 : ℂ) =
          ((deriv (fun ξ : ℝ ↦ F δ (ξ, p.2)) p.1 : ℝ) : ℂ) := hFC_dx_eq
      simpa only [Complex.reCLM_apply, hTk_dx_eq, hFC_dx_eq', Complex.ofReal_re] using hre
    -- Term-by-term y-derivative via complex Weierstrass differentiation
    let embY : ℂ → Fin 3 → ℂ := fun η ↦ Function.update (realEmbThree (δ, p)) 2 η
    have hembY_diff : Differentiable ℂ embY :=
      differentiable_pi.mpr fun j ↦ by
        by_cases hj : j = 2
        · subst hj; simp [embY]
        · simp [embY, Function.update_of_ne hj]
    have hembY_Ω : ∀ η ∈ ball (0 : ℂ) r_y, embY η ∈ Ω := by
      intro η hη
      refine ⟨?_, by simpa [embY] using hη⟩
      change complexProjTwo (embY η) ∈ ball a_C ρ
      have hb : complexProjTwo (realEmbThree (δ, p)) ∈ ball a_C ρ := hwΩ.1
      rw [mem_ball, dist_pi_lt_iff hρ_pos] at hb ⊢
      intro b; cases b
      · simpa [complexProjTwo, embY] using hb false
      · simpa [complexProjTwo, embY] using hb true
    have hp2C : (p.2 : ℂ) ∈ ball (0 : ℂ) r_y := by simpa [mem_ball, dist_zero_right] using hp2
    have hembY_real : ∀ η : ℝ, embY (η : ℂ) = realEmbThree (δ, (p.1, η)) :=
      fun η ↦ by ext i; fin_cases i <;> rfl
    have hsum_dyC := Complex.hasSum_deriv_of_summable_norm (F := fun k η ↦ T k (embY η)) hub_sum
      (fun k η hη ↦ (((hT_an k _ (hembY_Ω η hη)).differentiableAt).comp η
        (hembY_diff η)).differentiableWithinAt)
      isOpen_ball (fun k η hη ↦ hT_bd k _ (hembY_Ω η hη)) hp2C
    have hFC_dy_eq : deriv (fun η : ℂ ↦ F_C (embY η)) (p.2 : ℂ) =
        ((deriv (fun η : ℝ ↦ F δ (p.1, η)) p.2 : ℝ) : ℂ) := by
      have hdiff_F2 : DifferentiableAt ℝ (fun η : ℝ ↦ F δ (p.1, η)) p.2 := by
        change DifferentiableAt ℝ ((F δ) ∘ fun η : ℝ ↦ (p.1, η)) p.2
        exact (hFδ_diff.hasFDerivAt.comp_hasDerivAt p.2 hd_emb2).differentiableAt
      exact deriv_complex_eq_ofReal_deriv
        (Φ := fun η : ℂ ↦ F_C (embY η)) (φ := fun η : ℝ ↦ F δ (p.1, η))
        (((hFC_an _ (hembY_Ω _ hp2C)).differentiableAt).comp _ (hembY_diff _))
        hdiff_F2
        (by
          filter_upwards [isOpen_ball.mem_nhds hp2] with η hη
          rw [hembY_real, (hHasSum δ hδ (p.1, η) hp1 hη).2])
    have hTk_dy_eq : ∀ k : ℕ, deriv (fun η : ℂ ↦ T k (embY η)) (p.2 : ℂ) =
        (((2 * k + 1 : ℝ) * p.2 ^ (2 * k) * auxCoeffSeq g k (v p.1 δ ^ 2) : ℝ) : ℂ) := by
      intro k
      have hTr_hd : HasDerivAt
          (fun η : ℝ ↦ η ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2))
          (((2 * k + 1 : ℕ) * p.2 ^ (2 * k)) * auxCoeffSeq g k (v p.1 δ ^ 2)) p.2 := by
        simpa using ((hasDerivAt_id p.2).fun_pow (2 * k + 1)).mul_const _
      rw [deriv_complex_eq_ofReal_deriv
        (Φ := fun η : ℂ ↦ T k (embY η))
        (φ := fun η : ℝ ↦ η ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2))
        (((hT_an k _ (hembY_Ω _ hp2C)).differentiableAt).comp _ (hembY_diff _))
        hTr_hd.differentiableAt
        (by
          filter_upwards [isOpen_ball.mem_nhds hp2] with η hη
          rw [hembY_real]; exact hT_real δ hδ (p.1, η) hp1 hη k),
        hTr_hd.deriv]
      push_cast; ring
    have hsum_dy : HasSum
        (fun k : ℕ ↦ (2 * k + 1 : ℝ) * p.2 ^ (2 * k) * auxCoeffSeq g k (v p.1 δ ^ 2))
        (deriv (fun η : ℝ ↦ F δ (p.1, η)) p.2) := by
      have hre := Complex.reCLM.hasSum hsum_dyC
      have hFC_dy_eq' : deriv (fun w : ℂ ↦ ∑' i : ℕ, T i (embY w)) (p.2 : ℂ) =
          ((deriv (fun η : ℝ ↦ F δ (p.1, η)) p.2 : ℝ) : ℂ) := hFC_dy_eq
      simpa only [Complex.reCLM_apply, hTk_dy_eq, hFC_dy_eq', Complex.ofReal_re] using hre
    -- Telescoping cancellation of the homological series
    let vx : ℝ := v p.1 δ * deriv (fun ξ ↦ v ξ δ) p.1
    have hsum1 : HasSum
        (fun k : ℕ ↦ p.2 ^ (2 * k + 2) * deriv (fun ξ : ℝ ↦ auxCoeffSeq g k (v ξ δ ^ 2)) p.1)
        (p.2 * deriv (fun ξ : ℝ ↦ F δ (ξ, p.2)) p.1) := by
      simpa [pow_succ', mul_assoc] using hsum_dx.mul_left p.2
    have hsum2_shift : HasSum
        (fun k : ℕ ↦
          (2 * (k + 1 : ℕ) + 1 : ℝ) * p.2 ^ (2 * (k + 1)) *
            auxCoeffSeq g (k + 1) (v p.1 δ ^ 2) * vx)
        (deriv (fun η : ℝ ↦ F δ (p.1, η)) p.2 * vx - g (v p.1 δ ^ 2) * vx) := by
      simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' (f := fun k : ℕ ↦
        (2 * k + 1 : ℝ) * p.2 ^ (2 * k) * auxCoeffSeq g k (v p.1 δ ^ 2) * vx) 1).mpr
        (hsum_dy.mul_right vx)
    have hterms_eq :
        (fun k : ℕ ↦
          (2 * (k + 1 : ℕ) + 1 : ℝ) * p.2 ^ (2 * (k + 1)) *
            auxCoeffSeq g (k + 1) (v p.1 δ ^ 2) * vx) =
        fun k : ℕ ↦ p.2 ^ (2 * k + 2) * deriv (fun ξ : ℝ ↦ auxCoeffSeq g k (v ξ δ ^ 2)) p.1 := by
      ext k
      have hd_hom := deriv_x_auxCoeffSeq_comp_sq (v := fun ξ ↦ v ξ δ) (x := p.1) k
        (hg_an _ (hv_sq_bounds δ hδ p.1 hp1).2.2) (hv_x_an p.1 hp1).differentiableAt
      have hc : (2 * (k + 1 : ℕ) + 1 : ℝ) = (2 * k + 3 : ℝ) := by push_cast; ring
      rw [hc, show 2 * (k + 1) = 2 * k + 2 by ring, ← hd_hom]
      dsimp [vx]; ring
    rw [hterms_eq] at hsum2_shift
    have htel : deriv (fun η : ℝ ↦ F δ (p.1, η)) p.2 * vx - g (v p.1 δ ^ 2) * vx =
        p.2 * deriv (fun ξ : ℝ ↦ F δ (ξ, p.2)) p.1 :=
      hsum2_shift.unique hsum1
    -- Compute `∂_δ ℋ` and `fderiv ℋ`
    let calH : ℝ → ℝ × ℝ → ℝ := fun t q ↦ hamiltonian (potentialFromCoord fun x ↦ v x t) q
    have hv_t_diff : DifferentiableAt ℝ (fun t : ℝ ↦ v p.1 t) δ :=
      ((hv (p.1, δ) ⟨hp1_r₀, hδ_dom⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have hd_calH_t : deriv (fun t ↦ calH t p) δ = -g (v p.1 δ ^ 2) * vx := by
      have hd2 : HasDerivAt (fun t ↦ v p.1 t ^ 2 / 2) (v p.1 δ * deriv (fun t ↦ v p.1 t) δ) δ := by
        have hsq : HasDerivAt (fun t ↦ v p.1 t ^ 2)
            (2 * v p.1 δ * deriv (fun t ↦ v p.1 t) δ) δ := by
          simpa [pow_one, mul_assoc] using hv_t_diff.hasDerivAt.fun_pow 2
        convert hsq.div_const (2 : ℝ) using 1
        ring
      have hd_sum : HasDerivAt (fun t ↦ calH t p) (v p.1 δ * deriv (fun t ↦ v p.1 t) δ) δ := by
        have hcal_t : (fun t ↦ calH t p) = fun t ↦ p.2 ^ 2 / 2 + v p.1 t ^ 2 / 2 := by
          ext t; simp [calH]
        rw [hcal_t]
        simpa using (hasDerivAt_const δ (p.2 ^ 2 / 2)).fun_add hd2
      rw [hd_sum.deriv, hv_pde p.1 hp1_r₀ δ hδ_dom]
      dsimp [vx]; ring
    have hfd_calH : fderiv ℝ (calH δ) p (1, 0) = vx ∧ fderiv ℝ (calH δ) p (0, 1) = p.2 := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2 / 2)
          (p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have hsq : HasDerivAt (fun η : ℝ ↦ η ^ 2 / 2) p.2 p.2 := by
          simpa [pow_one] using ((hasDerivAt_id p.2).fun_pow 2).div_const (2 : ℝ)
        exact hsq.comp_hasFDerivAt p hasFDerivAt_snd
      have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ v q.1 δ ^ 2 / 2)
          (vx • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        have hsq : HasDerivAt (fun ξ : ℝ ↦ v ξ δ ^ 2 / 2) vx p.1 := by
          have hs : HasDerivAt (fun ξ : ℝ ↦ v ξ δ ^ 2) (2 * v p.1 δ * deriv (fun ξ ↦ v ξ δ) p.1)
              p.1 := by
            simpa [pow_one, mul_assoc] using (hv_x_an p.1 hp1).differentiableAt.hasDerivAt.fun_pow 2
          convert hs.div_const (2 : ℝ) using 1
          dsimp [vx]; ring
        exact hsq.comp_hasFDerivAt p hasFDerivAt_fst
      have hcal_q : calH δ = fun q : ℝ × ℝ ↦ q.2 ^ 2 / 2 + v q.1 δ ^ 2 / 2 := by
        ext q; simp [calH]
      rw [hcal_q, (h1.fun_add h2).fderiv]
      simp
    rw [hd_calH_t, stdSymplecticForm_poissonBracket_apply, hdx_F, hdy_F, hfd_calH.1, hfd_calH.2]
    linarith
  exact ⟨ρ, hρ_pos, hAn, fun δ hδ p hp1 hp2 ↦ (hHasSum δ hδ p hp1 hp2).1, hOrigin, hPoisson⟩

/-- **Section 2 main existence theorem (`\eqref{ave}`, `\eqref{F}`, `\eqref{f_2k+1}`)**:
given a real-analytic function `g` at `0` with `g(0) = 0` and a jointly real-analytic family of
normalized coordinates `v(x, δ)` on `ball 0 r₀ × (-ε₀, 1 + ε₀)` satisfying the transport equation
`∂_δ v = -g(v^2) ∂_x v`, the odd power series
`F(x, y, δ) = ∑_{k=0}^∞ y^{2k+1} f_{2k+1}(v(x, δ)^2)` converges to a jointly real-analytic
auxiliary Hamiltonian on `(-η_F, 1 + η_F) × ball (0, 0) r_F`, vanishes to third order at the
origin (so both `X_F(0, 0) = 0` and `D X_F(0, 0) = 0`), and satisfies the exact Poisson bracket
identity `∂_δ ℋ = {F, ℋ}` for `ℋ(x, y, δ) = y^2 / 2 + v(x, δ)^2 / 2`. -/
theorem exists_realAnalytic_auxHamiltonian {g : ℝ → ℝ} {v : ℝ → ℝ → ℝ} {r₀ ε₀ : ℝ}
    (hr₀ : 0 < r₀) (hε₀ : 0 < ε₀)
    (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 0)
    (hv : AnalyticOnNhd ℝ (Function.uncurry v) (ball 0 r₀ ×ˢ Ioo (-ε₀) (1 + ε₀)))
    (hv_norm : ∀ δ ∈ Ioo (-ε₀) (1 + ε₀), v 0 δ = 0 ∧ deriv (fun x ↦ v x δ) 0 = 1)
    (hv_pde : ∀ x ∈ ball 0 r₀, ∀ δ ∈ Ioo (-ε₀) (1 + ε₀),
      deriv (fun t ↦ v x t) δ = -g (v x δ ^ 2) * deriv (fun ξ ↦ v ξ δ) x) :
    ∃ r_F ∈ Ioo 0 r₀, ∃ η_F ∈ Ioo 0 ε₀, ∃ F : ℝ → ℝ × ℝ → ℝ,
      AnalyticOnNhd ℝ (Function.uncurry F) (Ioo (-η_F) (1 + η_F) ×ˢ ball (0, 0) r_F) ∧
      (∀ δ ∈ Ioo (-η_F) (1 + η_F), ∀ p ∈ ball (0, 0) r_F,
        HasSum (fun k : ℕ ↦ p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2)) (F δ p)) ∧
      (∀ δ ∈ Ioo (-η_F) (1 + η_F),
        F δ (0, 0) = 0 ∧
        fderiv ℝ (F δ) (0, 0) = 0 ∧
        fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField (F δ)) (0, 0) = 0) ∧
      (∀ δ ∈ Ioo (-η_F) (1 + η_F), ∀ p ∈ ball (0, 0) r_F,
        deriv (fun t ↦ hamiltonian (potentialFromCoord fun x ↦ v x t) p) δ =
          TauCeti.stdSymplecticForm.poissonBracket (F δ)
            (hamiltonian (potentialFromCoord fun x ↦ v x δ)) p) := by
  -- Step 1: Complexify `g` on a closed disk `closedBall 0 r_g` and extract Lemma 2.1 bounds.
  obtain ⟨G, hG0, hG_ev⟩ := exists_complexification_1d hg
  obtain ⟨r₁, hr₁_pos, hr₁_G⟩ := Metric.mem_nhds_iff.mp hG0.eventually_analyticAt
  obtain ⟨r₂, hr₂_pos, hr₂_real⟩ :=
    Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and hG_ev)
  let r_m : ℝ := min r₁ r₂
  have hr_m_pos : 0 < r_m := lt_min hr₁_pos hr₂_pos
  let r_g : ℝ := r_m / 2
  have hr_g_pos : 0 < r_g := half_pos hr_m_pos
  have hr_g_lt_rm : r_g < r_m := half_lt_self hr_m_pos
  have hcb_sub_r₁ : closedBall (0 : ℂ) r_g ⊆ ball (0 : ℂ) r₁ :=
    closedBall_subset_ball (hr_g_lt_rm.trans_le (min_le_left r₁ r₂))
  have hG_cb : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) r_g) := fun z hz ↦ hr₁_G (hcb_sub_r₁ hz)
  have hG_an : AnalyticOnNhd ℂ G (ball (0 : ℂ) r_g) :=
    fun z hz ↦ hr₁_G (ball_subset_ball (hr_g_lt_rm.le.trans (min_le_left r₁ r₂)) hz)
  have hg_an : AnalyticOnNhd ℝ g (ball (0 : ℝ) r_g) :=
    fun u hu ↦ (hr₂_real (ball_subset_ball (hr_g_lt_rm.le.trans (min_le_right r₁ r₂)) hu)).1
  have hG_real : ∀ u ∈ ball (0 : ℝ) r_g, G (u : ℂ) = (g u : ℂ) :=
    fun u hu ↦ (hr₂_real (ball_subset_ball (hr_g_lt_rm.le.trans (min_le_right r₁ r₂)) hu)).2
  have hG_dc : DiffContOnCl ℂ G (ball (0 : ℂ) r_g) :=
    (hG_cb.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  let M : ℝ := sSup ((fun w ↦ ‖G w‖) '' closedBall (0 : ℂ) r_g)
  have hbdd_M : BddAbove ((fun w ↦ ‖G w‖) '' closedBall (0 : ℂ) r_g) :=
    ((isCompact_closedBall (0 : ℂ) r_g).image_of_continuousOn hG_dc.continuousOn_ball.norm).bddAbove
  have hM_le : ∀ w ∈ closedBall (0 : ℂ) r_g, ‖G w‖ ≤ M :=
    fun w hw ↦ le_csSup hbdd_M ⟨w, hw, rfl⟩
  have hM_nn : 0 ≤ M := (norm_nonneg (G 0)).trans (hM_le 0 (mem_closedBall_self hr_g_pos.le))
  have hG_bd : ∀ k : ℕ, ∀ w : ℂ, ‖w‖ ≤ r_g / 2 →
      ‖auxCoeffSeq G k w‖ ≤ (r_g / 2) ^ (-(k : ℤ)) * M := by
    intro k w hw
    exact norm_auxCoeffSeq_le k hG_dc hM_le ⟨by linarith, by linarith⟩
      (by rw [mem_closedBall, dist_zero_right]; linarith)
  let r_y : ℝ := (1 / 2 : ℝ) * Real.sqrt (r_g / 2)
  have hry_pos : 0 < r_y := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hry_sq : r_y ^ 2 ≤ r_g / 8 := by
    have hsq : r_y ^ 2 = (1 / 4 : ℝ) * (Real.sqrt (r_g / 2)) ^ 2 := by simp only [r_y]; ring
    rw [hsq, Real.sq_sqrt (by linarith)]
    linarith
  -- Step 2: Cover `Icc 0 1` by finitely many complexified local charts.
  let F : ℝ → ℝ × ℝ → ℝ := fun δ p ↦
    ∑' k : ℕ, p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2)
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ Ioo (-ε₀) (1 + ε₀) :=
    fun δ hδ ↦ ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hchart : ∀ δ₀ : Icc (0 : ℝ) 1,
      ∃ ρ > 0,
        (∀ δ ∈ Ioo ((δ₀ : ℝ) - ρ) ((δ₀ : ℝ) + ρ), ∀ p : ℝ × ℝ,
          p.1 ∈ ball 0 ρ → p.2 ∈ ball 0 r_y →
          AnalyticAt ℝ (Function.uncurry F) (δ, p)) ∧
        (∀ δ ∈ Ioo ((δ₀ : ℝ) - ρ) ((δ₀ : ℝ) + ρ), ∀ p : ℝ × ℝ,
          p.1 ∈ ball 0 ρ → p.2 ∈ ball 0 r_y →
          HasSum (fun k : ℕ ↦ p.2 ^ (2 * k + 1) * auxCoeffSeq g k (v p.1 δ ^ 2)) (F δ p)) ∧
        (∀ δ ∈ Ioo ((δ₀ : ℝ) - ρ) ((δ₀ : ℝ) + ρ),
          F δ (0, 0) = 0 ∧
          fderiv ℝ (F δ) (0, 0) = 0 ∧
          fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField (F δ)) (0, 0) = 0) ∧
        (∀ δ ∈ Ioo ((δ₀ : ℝ) - ρ) ((δ₀ : ℝ) + ρ), ∀ p : ℝ × ℝ,
          p.1 ∈ ball 0 ρ → p.2 ∈ ball 0 r_y →
          deriv (fun t ↦ hamiltonian (potentialFromCoord fun x ↦ v x t) p) δ =
            TauCeti.stdSymplecticForm.poissonBracket (F δ)
              (hamiltonian (potentialFromCoord fun x ↦ v x δ)) p) :=
    fun δ₀ ↦ local_auxHamiltonian_chart hr_g_pos hM_nn hry_pos hry_sq hG_an hg_an hg0 hG_real
      hG_bd hv (fun δ hδ ↦ (hv_norm δ hδ).1) hv_pde (hIcc_sub δ₀.2) hr₀
  choose ρ hρ_spec using hchart
  obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : Icc (0 : ℝ) 1 ↦ Ioo ((i : ℝ) - ρ i) ((i : ℝ) + ρ i))
    (fun _ ↦ isOpen_Ioo)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, by
      have hp := (hρ_spec ⟨x, hx⟩).1; exact ⟨by linarith, by linarith⟩⟩)
  have h0_mem : (0 : ℝ) ∈ ⋃ i ∈ S, Ioo ((i : ℝ) - ρ i) ((i : ℝ) + ρ i) :=
    hS_cov ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ ⋃ i ∈ S, Ioo ((i : ℝ) - ρ i) ((i : ℝ) + ρ i) :=
    hS_cov ⟨zero_le_one, le_rfl⟩
  have hS_ne : S.Nonempty := by rcases mem_iUnion₂.mp h0_mem with ⟨i, hi, -⟩; exact ⟨i, hi⟩
  have hU_open : IsOpen (⋃ i ∈ S, Ioo ((i : ℝ) - ρ i) ((i : ℝ) + ρ i)) :=
    isOpen_biUnion fun _ _ ↦ isOpen_Ioo
  obtain ⟨η₁, hη₁_pos, hη₁_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
  obtain ⟨η₂, hη₂_pos, hη₂_sub⟩ := Metric.isOpen_iff.mp hU_open 1 h1_mem
  let η_F : ℝ := min (ε₀ / 2) (min η₁ η₂)
  have hηF_pos : 0 < η_F := lt_min (half_pos hε₀) (lt_min hη₁_pos hη₂_pos)
  have hIoo_cov : Ioo (-η_F) (1 + η_F) ⊆ ⋃ i ∈ S, Ioo ((i : ℝ) - ρ i) ((i : ℝ) + ρ i) := by
    intro δ hδ
    by_cases h0 : δ < 0
    · refine hη₁_sub ?_
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      have hle : η_F ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith [hδ.1], by linarith⟩
    · by_cases h1 : δ ≤ 1
      · exact hS_cov ⟨not_lt.mp h0, h1⟩
      · refine hη₂_sub ?_
        rw [mem_ball, Real.dist_eq, abs_lt]
        have hle : η_F ≤ η₂ := (min_le_right _ _).trans (min_le_right _ _)
        exact ⟨by linarith [not_le.mp h1], by linarith [hδ.2]⟩
  let ρ_min : ℝ := S.inf' hS_ne ρ
  have hρ_min_pos : 0 < ρ_min := (Finset.lt_inf'_iff hS_ne).mpr fun i _ ↦ (hρ_spec i).1
  let r_F : ℝ := min (r₀ / 2) (min r_y ρ_min)
  have hrF_pos : 0 < r_F := lt_min (half_pos hr₀) (lt_min hry_pos hρ_min_pos)
  have hp_mem : ∀ {p : ℝ × ℝ}, p ∈ ball (0, 0) r_F → ∀ i ∈ S,
      p.1 ∈ ball 0 (ρ i) ∧ p.2 ∈ ball 0 r_y := by
    intro p hp i hi
    rw [mem_ball, Prod.dist_eq] at hp
    have hp1 : |p.1| < r_F := by simpa using (le_max_left _ _).trans_lt hp
    have hp2 : |p.2| < r_F := by simpa using (le_max_right _ _).trans_lt hp
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact hp1.trans_le (((min_le_right _ _).trans (min_le_right _ _)).trans (Finset.inf'_le ρ hi))
    · rw [mem_ball, dist_zero_right, Real.norm_eq_abs]
      exact hp2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨r_F, ⟨hrF_pos, (min_le_left _ _).trans_lt (half_lt_self hr₀)⟩,
    η_F, ⟨hηF_pos, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩, F, ?_, ?_, ?_, ?_⟩
  · rintro ⟨δ, p⟩ ⟨hδ, hp⟩
    rcases mem_iUnion₂.mp (hIoo_cov hδ) with ⟨i, hi, hδ_i⟩
    obtain ⟨hp1, hp2⟩ := hp_mem hp i hi
    exact (hρ_spec i).2.1 δ hδ_i p hp1 hp2
  · intro δ hδ p hp
    rcases mem_iUnion₂.mp (hIoo_cov hδ) with ⟨i, hi, hδ_i⟩
    obtain ⟨hp1, hp2⟩ := hp_mem hp i hi
    exact (hρ_spec i).2.2.1 δ hδ_i p hp1 hp2
  · intro δ hδ
    rcases mem_iUnion₂.mp (hIoo_cov hδ) with ⟨i, _, hδ_i⟩
    exact (hρ_spec i).2.2.2.1 δ hδ_i
  · intro δ hδ p hp
    rcases mem_iUnion₂.mp (hIoo_cov hδ) with ⟨i, hi, hδ_i⟩
    obtain ⟨hp1, hp2⟩ := hp_mem hp i hi
    exact (hρ_spec i).2.2.2.2 δ hδ_i p hp1 hp2

end JointAnalyticAuxHamiltonian

end Papers.arxiv_2608_24624
