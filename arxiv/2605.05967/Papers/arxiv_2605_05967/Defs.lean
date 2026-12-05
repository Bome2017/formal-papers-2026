module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.ProjIcc

/-!
# Misspecified Kernelized Bandit Optimization: Problem Setup and Spectral Definitions

Foundational definitions and structural lemmas for misspecified kernelized optimization and bandits
under stationary bounded kernels, kernel ridge regression (KRR), Mercer decompositions, effective
dimension, Lebesgue constants, and regret metrics. Verified against standard Lean axioms.

## Main declarations

- **Domain & kernels**: `unitCube` (`_def`, `mem_unitCube_iff`, `_nonempty`, `convex_`,
  `isCompact_`, `measurableSet_`), `IsStationaryBoundedKernel` (`_iff`, `.symm`, `.abs_le`,
  `.diag_nonneg`, `.diag_le`, `.pos_kappa`).
- **Empirical KRR & posterior variance**: `kernelGramMatrix` (`_def`, `_apply`), `kernelEvalVec`
  (`_def`, `_apply`), `unnormKRR` (`_def`, `_apply`, `_add`, `_smul`, `_sub`, `_zero`),
  `empiricalKRR` (`_def`, `_apply`, `_add`, `_smul`, `_sub`, `_zero`), `unnormPosteriorVar` (`_def`,
  `_apply`, `_nonneg`, `_le_diag`), `unnormPosteriorStd` (`_def`, `_apply`, `_nonneg`),
  `posteriorVar` (`_def`, `_apply`, `_nonneg`), `posteriorStd` (`_def`, `_apply`, `_nonneg`, `_sq`),
  `posDef_kernelGramMatrix_add_smul`, `isUnit_kernelGramMatrix_add_smul`,
  `lam_mul_norm_sq_inv_mulVec_add_unnormPosteriorVar`, `norm_inv_mulVec_kernelEvalVec_sq_le`,
  `abs_unnormKRR_le_of_abs_le`.
- **Spectral complexity & regret**: `MercerDecomposition`, `effectiveDim` (`_def`, `_nonneg`,
  `summable_effectiveDim_term`, `_le_tsum_div`), `popKRR` (`_def`, `_apply`, `_zero`, `_smul`),
  `supNorm` (`_def`, `_nonneg`, `abs_le_supNorm`, `_le`), `lebesgueConst` (`_def`, `_nonneg`),
  `supNorm_popKRR_le`, `abs_popKRR_le`, `HasPolyEffectiveDim` (`_def`), `HasPolyEigendecay`
  (`_def`, `.hasPolyEffectiveDim`), `simpleRegret` (`_def`, `_apply`, `_self`), `onlineRegret`
  (`_def`, `_apply`, `_zero`, `_succ`).
- **Concrete witness**: `projToUnitCube`, `witnessMeasure`, `isProbabilityMeasure_witnessMeasure`,
  `witnessKernel`, `witnessKernel_isStationaryBounded`, `witnessEigenval`, `witnessEigenfun`,
  `witnessMercer`, `witnessHasPolyEigendecay`, `witnessHasPolyEffectiveDim`.

## Source correspondence

Formalizes Section 2 and Section 3.1 of
`main.tex` (`arXiv:2605.05967`): `unitCube` (`[-1, 1]^m`),
`IsStationaryBoundedKernel` (`\ref{ass:valboundisoker}`), KRR `\eqref{eq:krr}` and `\sigma_{x,\tau}`
(`unnormKRR`, `empiricalKRR`, `unnormPosteriorVar`, `unnormPosteriorStd`, `posteriorVar`,
`posteriorStd`), regret (`\ref{def:online}`), Mercer decomposition `\eqref{eq:mercer}`
(`MercerDecomposition`), `effectiveDim` (`\eqref{eq:deff}`), `popKRR` (`\eqref{eq:popul}`),
`lebesgueConst` (`\eqref{eq:leb}`), and `\defpoly \implies \defeff`
(`HasPolyEigendecay.hasPolyEffectiveDim`).

## Formalization notes

- For `0 < s ≤ 1` in `HasPolyEigendecay.hasPolyEffectiveDim`, `∫_N^∞ x^{-s} dx` diverges, yet
  summable eigenvalues (`∑' i, μ_i < ∞`) give `d_eff(k | τ) ≤ (∑' i, μ_i) / τ ≤ (∑' i, μ_i) *
  τ^{-1/s}` on `(0, 1]`.
- In `HasPolyEffectiveDim`, prose states `τ ∈ (0, 1]` before displaying `τ > 0`; we formalize
  `τ ∈ Set.Ioc 0 1` since `τ^{-1/s} → 0` while `d_eff(k | τ) ≥ μ_0 / (τ + μ_0)`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_05967

open Matrix MeasureTheory
open scoped ENNReal

/-! ### Domain and Stationary Bounded Kernels -/

section DomainAndKernel

/-- The `m`-dimensional closed hypercube `[-1, 1]^m` in `EuclideanSpace ℝ (Fin m)`. -/
def unitCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) := {x | ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1}
/-- Definitional equality for `unitCube`. -/
lemma unitCube_def (m : ℕ) : unitCube m = {x | ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1} := rfl
/-- Membership characterization for `unitCube`. -/
@[simp, grind =] lemma mem_unitCube_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ unitCube m ↔ ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- The hypercube `unitCube m` is nonempty (it contains `0`). -/
theorem unitCube_nonempty (m : ℕ) : (unitCube m).Nonempty := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
/-- The hypercube `unitCube m` is convex over `ℝ`. -/
theorem convex_unitCube (m : ℕ) : Convex ℝ (unitCube m) := fun x hx y hy a b ha hb hab j ↦ by
  have hxj := hx j; have hyj := hy j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc] at hxj hyj ⊢
  exact ⟨by nlinarith, by nlinarith⟩
/-- The hypercube `unitCube m` is compact in `EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_unitCube (m : ℕ) : IsCompact (unitCube m) := by
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  rw [show unitCube m = e '' Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1) from
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin m) ℝ x, fun j _ ↦ hx j,
      (EuclideanSpace.equiv (Fin m) ℝ).symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ j ↦ hyx ▸ hy j (Set.mem_univ j)⟩]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous
/-- The hypercube `unitCube m` is Borel measurable. -/
theorem measurableSet_unitCube (m : ℕ) : MeasurableSet (unitCube m) :=
  (isCompact_unitCube m).isClosed.measurableSet

/-- A positive semidefinite stationary kernel on `X ⊆ [-1, 1]^m` bounded in magnitude by `κ ≥ 1`.
-/
@[mk_iff]
structure IsStationaryBoundedKernel {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    (k : X → X → ℝ) (κ : ℝ) : Prop where
  /-- Every finite Gram matrix of `k` is positive semidefinite. -/
  posSemidef : ∀ n : ℕ, ∀ xs : Fin n → X, Matrix.PosSemidef (Matrix.of fun i j ↦ k (xs i) (xs j))
  /-- Translation-invariance via a profile `K0` bounded by `κ` on `X - X`. -/
  stationary : ∃ K0 : EuclideanSpace ℝ (Fin m) → ℝ,
    (∀ x y : X, k x y = K0 ((x : EuclideanSpace ℝ (Fin m)) - y)) ∧
    (∀ x y : X, |K0 ((x : EuclideanSpace ℝ (Fin m)) - y)| ≤ κ)
  /-- Uniform bound parameter satisfies `1 ≤ κ`. -/
  one_le_kappa : 1 ≤ κ

/-- A stationary bounded kernel is symmetric (`k x y = k y x`). -/
theorem IsStationaryBoundedKernel.symm {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    {k : X → X → ℝ} {κ : ℝ} (hk : IsStationaryBoundedKernel k κ) (x y : X) : k x y = k y x := by
  simpa using (hk.posSemidef 2 ![x, y]).isHermitian.apply 1 0
/-- Every entry `k x y` of a stationary bounded kernel satisfies `|k x y| ≤ κ`. -/
theorem IsStationaryBoundedKernel.abs_le {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    {k : X → X → ℝ} {κ : ℝ} (hk : IsStationaryBoundedKernel k κ) (x y : X) : |k x y| ≤ κ :=
  let ⟨_, hK0, hbound⟩ := hk.stationary; hK0 x y ▸ hbound x y
/-- Diagonal entries `k x x` of a stationary bounded kernel are nonnegative. -/
theorem IsStationaryBoundedKernel.diag_nonneg {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    {k : X → X → ℝ} {κ : ℝ} (hk : IsStationaryBoundedKernel k κ) (x : X) : 0 ≤ k x x := by
  simpa using (hk.posSemidef 1 ![x]).diag_nonneg (i := 0)
/-- Diagonal entries `k x x` of a stationary bounded kernel are at most `κ`. -/
theorem IsStationaryBoundedKernel.diag_le {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    {k : X → X → ℝ} {κ : ℝ} (hk : IsStationaryBoundedKernel k κ) (x : X) : k x x ≤ κ :=
  (le_abs_self (k x x)).trans (hk.abs_le x x)
/-- The bound parameter `κ` of a stationary bounded kernel is strictly positive. -/
theorem IsStationaryBoundedKernel.pos_kappa {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin m))}
    {k : X → X → ℝ} {κ : ℝ} (hk : IsStationaryBoundedKernel k κ) : 0 < κ :=
  lt_of_lt_of_le zero_lt_one hk.one_le_kappa

end DomainAndKernel

/-! ### Empirical KRR and Posterior Variance -/

section EmpiricalKRR

/-- The `n × n` kernel Gram matrix `(k (xs i) (xs j))_{i, j}`. -/
def kernelGramMatrix {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ k (xs i) (xs j)
/-- Definitional equality for `kernelGramMatrix`. -/
lemma kernelGramMatrix_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) :
    kernelGramMatrix k xs = Matrix.of fun i j ↦ k (xs i) (xs j) := rfl
/-- Entrywise evaluation of `kernelGramMatrix`. -/
@[simp, grind =] lemma kernelGramMatrix_apply {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (i j : Fin n) : kernelGramMatrix k xs i j = k (xs i) (xs j) := rfl

/-- The kernel evaluation vector `(k (xs i) x)_i` at query point `x`. -/
def kernelEvalVec {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (x : X) : Fin n → ℝ :=
  fun i ↦ k (xs i) x
/-- Definitional equality for `kernelEvalVec`. -/
lemma kernelEvalVec_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (x : X) :
    kernelEvalVec k xs x = fun i ↦ k (xs i) x := rfl
/-- Entrywise evaluation of `kernelEvalVec`. -/
@[simp, grind =] lemma kernelEvalVec_apply {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (x : X) (i : Fin n) : kernelEvalVec k xs x i = k (xs i) x := rfl

/-- Unnormalized kernel ridge regression estimator `k_xs(x)ᵀ (K + lam • I)⁻¹ ys`. -/
def unnormKRR {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ)
    (lam : ℝ) (x : X) : ℝ :=
  kernelEvalVec k xs x ⬝ᵥ
    ((kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ ys)
/-- Definitional equality for `unnormKRR`. -/
lemma unnormKRR_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ)
    (lam : ℝ) (x : X) : unnormKRR k xs ys lam x = kernelEvalVec k xs x ⬝ᵥ
      ((kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ ys) := rfl
/-- Application lemma for `unnormKRR`. -/
lemma unnormKRR_apply {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ)
    (lam : ℝ) (x : X) : unnormKRR k xs ys lam x = kernelEvalVec k xs x ⬝ᵥ
      ((kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ ys) := rfl

/-- Normalized empirical KRR estimator `k_xs(x)ᵀ (K + n * tau • I)⁻¹ ys`. -/
def empiricalKRR {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ)
    (tau : ℝ) (x : X) : ℝ := unnormKRR k xs ys (n * tau) x
/-- Definitional equality for `empiricalKRR`. -/
lemma empiricalKRR_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ)
    (tau : ℝ) (x : X) : empiricalKRR k xs ys tau x = unnormKRR k xs ys (n * tau) x := rfl
/-- Application lemma for `empiricalKRR`. -/
lemma empiricalKRR_apply {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (ys : Fin n → ℝ)
    (tau : ℝ) (x : X) : empiricalKRR k xs ys tau x = kernelEvalVec k xs x ⬝ᵥ
      ((kernelGramMatrix k xs + (n * tau) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ ys) := rfl

/-- Unnormalized posterior variance `k(x, x) - k_xs(x)ᵀ (K + lam • I)⁻¹ k_xs(x)`. -/
def unnormPosteriorVar {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (lam : ℝ) (x : X) : ℝ :=
  k x x - kernelEvalVec k xs x ⬝ᵥ
    ((kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ kernelEvalVec k xs x)
/-- Definitional equality for `unnormPosteriorVar`. -/
lemma unnormPosteriorVar_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (lam : ℝ)
    (x : X) : unnormPosteriorVar k xs lam x = k x x - kernelEvalVec k xs x ⬝ᵥ
      ((kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        kernelEvalVec k xs x) := rfl
/-- Application lemma for `unnormPosteriorVar`. -/
lemma unnormPosteriorVar_apply {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (lam : ℝ)
    (x : X) : unnormPosteriorVar k xs lam x = k x x - kernelEvalVec k xs x ⬝ᵥ
      ((kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        kernelEvalVec k xs x) := rfl

/-- Unnormalized posterior standard deviation `√(unnormPosteriorVar k xs lam x)`. -/
def unnormPosteriorStd {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (lam : ℝ) (x : X) : ℝ := Real.sqrt (unnormPosteriorVar k xs lam x)
/-- Definitional equality for `unnormPosteriorStd`. -/
lemma unnormPosteriorStd_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (lam : ℝ)
    (x : X) : unnormPosteriorStd k xs lam x = Real.sqrt (unnormPosteriorVar k xs lam x) := rfl
/-- Application lemma for `unnormPosteriorStd`. -/
lemma unnormPosteriorStd_apply {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (lam : ℝ)
    (x : X) : unnormPosteriorStd k xs lam x = Real.sqrt (unnormPosteriorVar k xs lam x) := rfl
/-- The unnormalized posterior standard deviation is always nonnegative. -/
theorem unnormPosteriorStd_nonneg {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (lam : ℝ) (x : X) : 0 ≤ unnormPosteriorStd k xs lam x := Real.sqrt_nonneg _

/-- Normalized posterior variance `k(x, x) - k_xs(x)ᵀ (K + n * tau • I)⁻¹ k_xs(x)`. -/
def posteriorVar {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (tau : ℝ) (x : X) : ℝ :=
  unnormPosteriorVar k xs (n * tau) x
/-- Definitional equality for `posteriorVar`. -/
lemma posteriorVar_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (tau : ℝ) (x : X) : posteriorVar k xs tau x = unnormPosteriorVar k xs (n * tau) x := rfl
/-- Application lemma for `posteriorVar`. -/
lemma posteriorVar_apply {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (tau : ℝ)
    (x : X) : posteriorVar k xs tau x = k x x - kernelEvalVec k xs x ⬝ᵥ
      ((kernelGramMatrix k xs + (n * tau) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
        kernelEvalVec k xs x) := rfl

/-- Normalized posterior standard deviation `√(posteriorVar k xs tau x)`. -/
def posteriorStd {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (tau : ℝ) (x : X) : ℝ :=
  Real.sqrt (posteriorVar k xs tau x)
/-- Definitional equality for `posteriorStd`. -/
lemma posteriorStd_def {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (tau : ℝ) (x : X) : posteriorStd k xs tau x = Real.sqrt (posteriorVar k xs tau x) := rfl
/-- Application lemma for `posteriorStd`. -/
lemma posteriorStd_apply {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (tau : ℝ) (x : X) : posteriorStd k xs tau x = Real.sqrt (posteriorVar k xs tau x) := rfl
/-- The normalized posterior standard deviation is always nonnegative. -/
theorem posteriorStd_nonneg {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (tau : ℝ) (x : X) : 0 ≤ posteriorStd k xs tau x := Real.sqrt_nonneg _

/-- Adding `lam • 1` with `lam > 0` to a positive semidefinite Gram matrix yields a positive
definite matrix. -/
theorem posDef_kernelGramMatrix_add_smul {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k xs)) (hlam : 0 < lam) :
    Matrix.PosDef (kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hH : (kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    ext i j; have hij : kernelGramMatrix k xs i j = kernelGramMatrix k xs j i := by
      simpa using hK.isHermitian.apply j i
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, star_trivial, hij]; simp only [eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos (hK.dotProduct_mulVec_nonneg x) (mul_pos hlam
    (Finset.sum_pos' (fun j _ ↦ by simp [mul_self_nonneg])
      ⟨i, Finset.mem_univ i, by simp [mul_self_pos.mpr hi]⟩))

/-- For `lam > 0` and positive semidefinite Gram matrix `K`, `K + lam • 1` is a unit in the matrix
ring. -/
theorem isUnit_kernelGramMatrix_add_smul {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k xs)) (hlam : 0 < lam) :
    IsUnit (kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  (posDef_kernelGramMatrix_add_smul k xs hK hlam).isUnit

/-- Additivity of `unnormKRR` in the observation vector `ys`. -/
theorem unnormKRR_add {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (ys₁ ys₂ : Fin n → ℝ)
    (lam : ℝ) (x : X) : unnormKRR k xs (ys₁ + ys₂) lam x =
      unnormKRR k xs ys₁ lam x + unnormKRR k xs ys₂ lam x := by
  simp only [unnormKRR, Matrix.mulVec_add, dotProduct_add]
/-- Scalar homogeneity of `unnormKRR` in the observation vector `ys`. -/
theorem unnormKRR_smul {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (c : ℝ)
    (ys : Fin n → ℝ) (lam : ℝ) (x : X) :
    unnormKRR k xs (c • ys) lam x = c * unnormKRR k xs ys lam x := by
  simp only [unnormKRR, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
/-- Subtractivity of `unnormKRR` in the observation vector `ys`. -/
theorem unnormKRR_sub {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (ys₁ ys₂ : Fin n → ℝ)
    (lam : ℝ) (x : X) : unnormKRR k xs (ys₁ - ys₂) lam x =
      unnormKRR k xs ys₁ lam x - unnormKRR k xs ys₂ lam x := by
  simp only [unnormKRR, Matrix.mulVec_sub, dotProduct_sub]
/-- Value of `unnormKRR` on zero observations. -/
theorem unnormKRR_zero {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (lam : ℝ) (x : X) :
    unnormKRR k xs 0 lam x = 0 := by simp only [unnormKRR, Matrix.mulVec_zero, dotProduct_zero]

/-- Additivity of `empiricalKRR` in the observation vector `ys`. -/
theorem empiricalKRR_add {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (ys₁ ys₂ : Fin n → ℝ)
    (tau : ℝ) (x : X) : empiricalKRR k xs (ys₁ + ys₂) tau x =
      empiricalKRR k xs ys₁ tau x + empiricalKRR k xs ys₂ tau x :=
  unnormKRR_add k xs ys₁ ys₂ (n * tau) x
/-- Scalar homogeneity of `empiricalKRR` in the observation vector `ys`. -/
theorem empiricalKRR_smul {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (c : ℝ)
    (ys : Fin n → ℝ) (tau : ℝ) (x : X) :
    empiricalKRR k xs (c • ys) tau x = c * empiricalKRR k xs ys tau x :=
  unnormKRR_smul k xs c ys (n * tau) x
/-- Subtractivity of `empiricalKRR` in the observation vector `ys`. -/
theorem empiricalKRR_sub {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (ys₁ ys₂ : Fin n → ℝ)
    (tau : ℝ) (x : X) : empiricalKRR k xs (ys₁ - ys₂) tau x =
      empiricalKRR k xs ys₁ tau x - empiricalKRR k xs ys₂ tau x :=
  unnormKRR_sub k xs ys₁ ys₂ (n * tau) x
/-- Value of `empiricalKRR` on zero observations. -/
theorem empiricalKRR_zero {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X) (tau : ℝ) (x : X) :
    empiricalKRR k xs 0 tau x = 0 := unnormKRR_zero k xs (n * tau) x

private lemma posSemidef_kernelGramMatrix_of_snoc {X : Type*} (k : X → X → ℝ) {n : ℕ}
    (xs : Fin n → X) (x : X) (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x))) :
    Matrix.PosSemidef (kernelGramMatrix k xs) := by
  have hsub := hK.submatrix Fin.castSucc
  rwa [show (kernelGramMatrix k (Fin.snoc xs x)).submatrix Fin.castSucc Fin.castSucc =
    kernelGramMatrix k xs by ext i j; simp [Fin.snoc_castSucc]] at hsub

private lemma quadraticForm_snoc_eq {X : Type*} (k : X → X → ℝ) {n : ℕ}
    (xs : Fin n → X) (x : X) {lam : ℝ}
    (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x))) (hlam : 0 < lam) :
    let u := -((kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
      kernelEvalVec k xs x)
    lam * (u ⬝ᵥ u) + (Fin.snoc u 1) ⬝ᵥ (kernelGramMatrix k (Fin.snoc xs x) *ᵥ Fin.snoc u 1) =
      unnormPosteriorVar k xs lam x := by
  intro u
  set K := kernelGramMatrix k xs; set v := kernelEvalVec k xs x
  set A := K + lam • (1 : Matrix (Fin n) (Fin n) ℝ); set w := A⁻¹ *ᵥ v
  have hA_unit := isUnit_kernelGramMatrix_add_smul k xs
    (posSemidef_kernelGramMatrix_of_snoc k xs x hK) hlam
  have hAw : A *ᵥ w = v := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit), Matrix.one_mulVec]
  have hKw : K *ᵥ w = v - lam • w :=
    eq_sub_of_add_eq (by simpa [A, Matrix.add_mulVec, Matrix.smul_mulVec] using hAw)
  have hsymm : ∀ i : Fin n, k x (xs i) = k (xs i) x := fun i ↦ by
    simpa [star_trivial] using (hK.isHermitian.apply (Fin.last n) i.castSucc).symm
  have h_quad : (Fin.snoc u 1) ⬝ᵥ (kernelGramMatrix k (Fin.snoc xs x) *ᵥ Fin.snoc u 1) =
      u ⬝ᵥ (K *ᵥ u) + 2 * (v ⬝ᵥ u) + k x x := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, kernelGramMatrix_apply, kernelEvalVec_apply, hsymm, K, v]
    rw [show (∑ i : Fin n, u i * ((∑ j : Fin n, k (xs i) (xs j) * u j) + k (xs i) x * 1)) =
        (∑ i : Fin n, u i * ∑ j : Fin n, k (xs i) (xs j) * u j) +
          ∑ i : Fin n, k (xs i) x * u i by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    ring
  rw [show u = -w from rfl, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    dotProduct_neg] at h_quad
  rw [show u = -w from rfl, dotProduct_neg, neg_dotProduct, neg_neg, h_quad, hKw, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_comm w v, unnormPosteriorVar_apply]
  change lam * (w ⬝ᵥ w) + (v ⬝ᵥ w - lam * (w ⬝ᵥ w) + 2 * -(v ⬝ᵥ w) + k x x) = k x x - v ⬝ᵥ w; ring

/-- Quadratic-form inequality relating the KRR weight norm and the unnormalized posterior
variance via the `(n + 1) × (n + 1)` augmented Gram matrix. -/
theorem lam_mul_norm_sq_inv_mulVec_add_unnormPosteriorVar {X : Type*} (k : X → X → ℝ)
    {n : ℕ} (xs : Fin n → X) (x : X) {lam : ℝ}
    (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x))) (hlam : 0 < lam) :
    let u := -((kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
      kernelEvalVec k xs x)
    lam * (u ⬝ᵥ u) ≤ unnormPosteriorVar k xs lam x := by
  intro u; have h_id := quadraticForm_snoc_eq k xs x hK hlam; dsimp only at h_id
  have h_nn := Matrix.PosSemidef.dotProduct_mulVec_nonneg hK (Fin.snoc u 1)
  simp only [star_trivial] at h_nn; linarith
/-- The unnormalized posterior variance is nonnegative whenever the augmented Gram matrix is
positive semidefinite and `lam > 0`. -/
theorem unnormPosteriorVar_nonneg {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (x : X) {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x)))
    (hlam : 0 < lam) : 0 ≤ unnormPosteriorVar k xs lam x := by
  have h_le := lam_mul_norm_sq_inv_mulVec_add_unnormPosteriorVar k xs x hK hlam; dsimp only at h_le
  exact le_trans (mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)) h_le
/-- The unnormalized posterior variance is bounded above by `k x x`. -/
theorem unnormPosteriorVar_le_diag {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (x : X) {lam : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x)))
    (hlam : 0 < lam) : unnormPosteriorVar k xs lam x ≤ k x x := by
  have hA := (posDef_kernelGramMatrix_add_smul k xs
    (posSemidef_kernelGramMatrix_of_snoc k xs x hK) hlam).inv.posSemidef
  have h_nn := Matrix.PosSemidef.dotProduct_mulVec_nonneg hA (kernelEvalVec k xs x)
  simp only [star_trivial] at h_nn; rw [unnormPosteriorVar_apply]; linarith
/-- The normalized posterior variance is nonnegative for any `n : ℕ` and `tau > 0`. -/
theorem posteriorVar_nonneg {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (x : X) {tau : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x)))
    (htau : 0 < tau) : 0 ≤ posteriorVar k xs tau x := by
  rcases n with _ | n
  · have hdiag := hK.diag_nonneg (i := Fin.last 0)
    simp only [kernelGramMatrix_apply, Fin.snoc_last] at hdiag
    simp [posteriorVar_apply, dotProduct, hdiag]
  · exact unnormPosteriorVar_nonneg k xs x hK (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) htau)
/-- Squaring the normalized posterior standard deviation recovers the posterior variance. -/
theorem posteriorStd_sq {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (x : X) {tau : ℝ} (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x)))
    (htau : 0 < tau) : posteriorStd k xs tau x ^ 2 = posteriorVar k xs tau x :=
  Real.sq_sqrt (posteriorVar_nonneg k xs x hK htau)
/-- Squared Euclidean norm bound on the KRR representer weights
`w = (K + lam • I)⁻¹ k_xs(x)`: `w ⬝ᵥ w ≤ unnormPosteriorVar k xs lam x / lam`. -/
theorem norm_inv_mulVec_kernelEvalVec_sq_le {X : Type*} (k : X → X → ℝ) {n : ℕ}
    (xs : Fin n → X) (x : X) {lam : ℝ}
    (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x))) (hlam : 0 < lam) :
    let w := (kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ
      kernelEvalVec k xs x
    w ⬝ᵥ w ≤ unnormPosteriorVar k xs lam x / lam := by
  intro w; have h_le := lam_mul_norm_sq_inv_mulVec_add_unnormPosteriorVar k xs x hK hlam
  dsimp only at h_le; rw [dotProduct_neg, neg_dotProduct, neg_neg] at h_le
  exact (le_div_iff₀' hlam).mpr h_le
/-- Pointwise bound on unnormalized KRR with bounded labels: if `|ys t| ≤ eps` for all `t`, then
`|unnormKRR k xs ys lam x| ≤ eps * Real.sqrt (n / lam) * unnormPosteriorStd k xs lam x`. -/
theorem abs_unnormKRR_le_of_abs_le {X : Type*} (k : X → X → ℝ) {n : ℕ} (xs : Fin n → X)
    (ys : Fin n → ℝ) (x : X) {lam eps : ℝ}
    (hK : Matrix.PosSemidef (kernelGramMatrix k (Fin.snoc xs x))) (hlam : 0 < lam)
    (hys : ∀ t, |ys t| ≤ eps) :
    |unnormKRR k xs ys lam x| ≤ eps * Real.sqrt (n / lam) * unnormPosteriorStd k xs lam x := by
  by_cases hn : n = 0
  · subst hn; simp [unnormKRR_apply, dotProduct]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have heps : 0 ≤ eps := le_trans (abs_nonneg (ys ⟨0, hn_pos⟩)) (hys ⟨0, hn_pos⟩)
    set A := kernelGramMatrix k xs + lam • (1 : Matrix (Fin n) (Fin n) ℝ)
    set v := kernelEvalVec k xs x; set w := A⁻¹ *ᵥ v
    have hA_inv_symm : (A⁻¹)ᵀ = A⁻¹ := by
      have hK_symm : (kernelGramMatrix k xs)ᵀ = kernelGramMatrix k xs := by
        ext i j; simpa [star_trivial] using
          ((posSemidef_kernelGramMatrix_of_snoc k xs x hK).isHermitian.apply j i).symm
      rw [Matrix.transpose_nonsing_inv]
      simp [A, Matrix.transpose_add, Matrix.transpose_smul, hK_symm]
    have hkrr_eq : unnormKRR k xs ys lam x = w ⬝ᵥ ys := by
      rw [unnormKRR_apply]; change v ⬝ᵥ (A⁻¹ *ᵥ ys) = (A⁻¹ *ᵥ v) ⬝ᵥ ys
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_inv_symm]
    have h_abs_sum : |w ⬝ᵥ ys| ≤ eps * ∑ t : Fin n, |w t| := by
      calc |w ⬝ᵥ ys| ≤ ∑ t : Fin n, |w t * ys t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin n, |w t| * eps := Finset.sum_le_sum fun t _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hys t) (abs_nonneg (w t))
        _ = eps * ∑ t : Fin n, |w t| := by rw [← Finset.sum_mul, mul_comm]
    have h_cs_sq : (∑ t : Fin n, |w t|) ^ 2 ≤ (w ⬝ᵥ w) * (n : ℝ) := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin n)) (fun t ↦ |w t|) (fun _ ↦ (1 : ℝ))
    have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun t _ ↦ mul_self_nonneg (w t)
    have h_cs : ∑ t : Fin n, |w t| ≤ Real.sqrt (w ⬝ᵥ w) * Real.sqrt n := by
      have h_sqrt := Real.sqrt_le_sqrt h_cs_sq
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun t _ ↦ abs_nonneg (w t)), Real.sqrt_mul hww] at h_sqrt
    have hw_norm := norm_inv_mulVec_kernelEvalVec_sq_le k xs x hK hlam; dsimp only at hw_norm
    have h_sqrt_w : Real.sqrt (w ⬝ᵥ w) ≤ unnormPosteriorStd k xs lam x / Real.sqrt lam := by
      have h1 := Real.sqrt_le_sqrt hw_norm
      rwa [Real.sqrt_div (unnormPosteriorVar_nonneg k xs x hK hlam), ← unnormPosteriorStd_def] at h1
    calc |unnormKRR k xs ys lam x| = |w ⬝ᵥ ys| := by rw [hkrr_eq]
      _ ≤ eps * ((unnormPosteriorStd k xs lam x / Real.sqrt lam) * Real.sqrt n) :=
        h_abs_sum.trans (mul_le_mul_of_nonneg_left (h_cs.trans
          (mul_le_mul_of_nonneg_right h_sqrt_w (Real.sqrt_nonneg n))) heps)
      _ = eps * Real.sqrt (n / lam) * unnormPosteriorStd k xs lam x := by
        rw [Real.sqrt_div (Nat.cast_nonneg n)]; ring

end EmpiricalKRR

/-! ### Mercer Decomposition, Effective Dimension, Population KRR, and Lebesgue Constant -/

section SpectralTheory

/-- Mercer spectral decomposition of a kernel `k` with respect to a measure `D` on `X`. -/
structure MercerDecomposition {X : Type*} [MeasurableSpace X]
    (k : X → X → ℝ) (D : Measure X) where
  /-- Nonnegative Mercer eigenvalues `(μ_i)_{i ∈ ℕ}`. -/
  eigenval : ℕ → ℝ
  /-- Orthonormal Mercer eigenfunctions `(φ_i)_{i ∈ ℕ}` in `L^2(X; D)`. -/
  eigenfun : ℕ → X → ℝ
  /-- Eigenvalues are nonnegative. -/
  eigenval_nonneg : ∀ i, 0 ≤ eigenval i
  /-- Eigenvalues are summable. -/
  summable_eigenval : Summable eigenval
  /-- Each eigenfunction is measurable. -/
  measurable_eigenfun : ∀ i, Measurable (eigenfun i)
  /-- Eigenfunctions are orthonormal in `L^2(X; D)`. -/
  orthonormal_eigenfun : ∀ i j, ∫ x, eigenfun i x * eigenfun j x ∂D = if i = j then 1 else 0
  /-- Pointwise series expansion `k(x, y) = ∑' i, μ_i φ_i(x) φ_i(y)`. -/
  hasSum_kernel : ∀ x y, HasSum (fun i ↦ eigenval i * eigenfun i x * eigenfun i y) (k x y)

/-- Kernel effective dimension `d_{\mathrm{eff}}(k | τ) = ∑' i, μ_i / (τ + μ_i)`. -/
def effectiveDim {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (tau : ℝ) : ℝ := ∑' i, M.eigenval i / (tau + M.eigenval i)
/-- Definitional equality for `effectiveDim`. -/
lemma effectiveDim_def {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (tau : ℝ) :
    effectiveDim M tau = ∑' i, M.eigenval i / (tau + M.eigenval i) := rfl
/-- The effective dimension is nonnegative for any `tau ≥ 0`. -/
theorem effectiveDim_nonneg {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 ≤ tau) : 0 ≤ effectiveDim M tau :=
  tsum_nonneg fun i ↦ div_nonneg (M.eigenval_nonneg i) (add_nonneg htau (M.eigenval_nonneg i))
/-- For `tau > 0`, the series defining `effectiveDim M tau` is summable. -/
theorem summable_effectiveDim_term {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    {D : Measure X} (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau) :
    Summable (fun i ↦ M.eigenval i / (tau + M.eigenval i)) :=
  Summable.of_nonneg_of_le
    (fun i ↦ div_nonneg (M.eigenval_nonneg i) (add_nonneg htau.le (M.eigenval_nonneg i)))
    (fun i ↦ div_le_div_of_nonneg_left (M.eigenval_nonneg i) htau
      (le_add_of_nonneg_right (M.eigenval_nonneg i))) (M.summable_eigenval.div_const tau)
/-- For `tau > 0`, `effectiveDim M tau` is bounded above by `(∑' i, M.eigenval i) / tau`. -/
theorem effectiveDim_le_tsum_div {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) {tau : ℝ} (htau : 0 < tau) :
    effectiveDim M tau ≤ (∑' i, M.eigenval i) / tau := by
  have h1 := (summable_effectiveDim_term M htau).tsum_le_tsum
    (fun i ↦ div_le_div_of_nonneg_left (M.eigenval_nonneg i) htau
      (le_add_of_nonneg_right (M.eigenval_nonneg i))) (M.summable_eigenval.div_const tau)
  rwa [tsum_div_const] at h1

/-- Regularized population KRR operator
`P_τ f(x) = ∑' i, (μ_i (∫ z, φ_i(z) f(z) dD) / (τ + μ_i)) φ_i(x)`. -/
def popKRR {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (tau : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑' i, (M.eigenval i * (∫ z, M.eigenfun i z * f z ∂D) / (tau + M.eigenval i)) * M.eigenfun i x
/-- Definitional equality for `popKRR`. -/
lemma popKRR_def {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (tau : ℝ) (f : X → ℝ) (x : X) : popKRR M tau f x =
      ∑' i, (M.eigenval i * (∫ z, M.eigenfun i z * f z ∂D) /
        (tau + M.eigenval i)) * M.eigenfun i x := rfl
/-- Application lemma for `popKRR`. -/
lemma popKRR_apply {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (tau : ℝ) (f : X → ℝ) (x : X) : popKRR M tau f x =
      ∑' i, (M.eigenval i * (∫ z, M.eigenfun i z * f z ∂D) /
        (tau + M.eigenval i)) * M.eigenfun i x := rfl
/-- The population KRR operator maps the zero function to zero. -/
theorem popKRR_zero {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (tau : ℝ) (x : X) : popKRR M tau 0 x = 0 := by simp [popKRR]
/-- Scalar homogeneity of `popKRR`. -/
theorem popKRR_smul {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (tau c : ℝ) (f : X → ℝ) (x : X) :
    popKRR M tau (c • f) x = c * popKRR M tau f x := by
  simp only [popKRR, Pi.smul_apply, smul_eq_mul]; rw [← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [show (fun z ↦ M.eigenfun i z * (c * f z)) = fun z ↦ c * (M.eigenfun i z * f z) from
    funext fun z ↦ by ring, integral_const_mul]; ring

/-- Supremum norm `‖g‖_∞ = sSup (Set.range fun x ↦ |g x|)` of a real-valued function. -/
def supNorm {X : Type*} (g : X → ℝ) : ℝ := sSup (Set.range fun x ↦ |g x|)
/-- Definitional equality for `supNorm`. -/
lemma supNorm_def {X : Type*} (g : X → ℝ) : supNorm g = sSup (Set.range fun x ↦ |g x|) := rfl
/-- The supremum norm `supNorm g` is always nonnegative. -/
theorem supNorm_nonneg {X : Type*} (g : X → ℝ) : 0 ≤ supNorm g := by
  by_cases hne : (Set.range fun x ↦ |g x|).Nonempty
  · by_cases hbdd : BddAbove (Set.range fun x ↦ |g x|)
    · obtain ⟨_, x, rfl⟩ := hne; exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨x, rfl⟩)
    · rw [supNorm_def, Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [supNorm_def, hne, Real.sSup_empty]
/-- Pointwise bound `|g x| ≤ supNorm g` whenever `|g|` is bounded above. -/
theorem abs_le_supNorm {X : Type*} {g : X → ℝ} (hg : BddAbove (Set.range fun x ↦ |g x|))
    (x : X) : |g x| ≤ supNorm g := le_csSup hg (Set.mem_range_self x)
/-- Upper bound `supNorm g ≤ C` from a uniform pointwise bound `∀ x, |g x| ≤ C` on a nonempty
domain. -/
theorem supNorm_le {X : Type*} [Nonempty X] {g : X → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C) :
    supNorm g ≤ C := csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hg)

/-- Lebesgue constant `Λ(P_τ) = sup_{‖g‖_∞ > 0} ‖P_τ g‖_∞ / ‖g‖_∞` of the population KRR
operator over bounded measurable functions. -/
def lebesgueConst {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (tau : ℝ) : ℝ :=
  sSup (Set.range fun g : {g : X → ℝ // Measurable g ∧
    BddAbove (Set.range fun x ↦ |g x|) ∧ supNorm g ≠ 0} ↦
    supNorm (popKRR M tau g.1) / supNorm g.1)
/-- Definitional equality for `lebesgueConst`. -/
lemma lebesgueConst_def {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (tau : ℝ) :
    lebesgueConst M tau = sSup (Set.range fun g : {g : X → ℝ // Measurable g ∧
      BddAbove (Set.range fun x ↦ |g x|) ∧ supNorm g ≠ 0} ↦
      supNorm (popKRR M tau g.1) / supNorm g.1) := rfl
/-- The Lebesgue constant `lebesgueConst M tau` is always nonnegative. -/
theorem lebesgueConst_nonneg {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (tau : ℝ) : 0 ≤ lebesgueConst M tau :=
  Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ h ▸ div_nonneg (supNorm_nonneg _) (supNorm_nonneg _)
/-- Operator-norm bound `supNorm (popKRR M tau g) ≤ lebesgueConst M tau * supNorm g` for bounded
measurable functions `g`. -/
theorem supNorm_popKRR_le {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) {tau : ℝ}
    (hBdd : BddAbove (Set.range fun g : {g : X → ℝ // Measurable g ∧
      BddAbove (Set.range fun x ↦ |g x|) ∧ supNorm g ≠ 0} ↦
      supNorm (popKRR M tau g.1) / supNorm g.1))
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : BddAbove (Set.range fun x ↦ |g x|)) :
    supNorm (popKRR M tau g) ≤ lebesgueConst M tau * supNorm g := by
  by_cases h0 : supNorm g = 0
  · rw [h0, mul_zero]
    by_cases hne : Nonempty X
    · have hg_zero : g = 0 := funext fun x ↦ abs_nonpos_iff.mp (h0 ▸ abs_le_supNorm hg_bdd x)
      rw [show popKRR M tau g = 0 from funext fun x ↦ by rw [hg_zero, popKRR_zero, Pi.zero_apply]]
      exact supNorm_le fun _ ↦ by simp
    · rw [not_nonempty_iff] at hne; rw [supNorm_def, Set.range_eq_empty _, Real.sSup_empty]
  · exact (div_le_iff₀ (lt_of_le_of_ne (supNorm_nonneg g) (Ne.symm h0))).mp
      (le_csSup hBdd ⟨⟨g, hg_meas, hg_bdd, h0⟩, rfl⟩)
/-- Pointwise bound `|popKRR M tau g x| ≤ lebesgueConst M tau * supNorm g` for bounded measurable
functions `g`. -/
theorem abs_popKRR_le {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) {tau : ℝ}
    (hBdd : BddAbove (Set.range fun g : {g : X → ℝ // Measurable g ∧
      BddAbove (Set.range fun x ↦ |g x|) ∧ supNorm g ≠ 0} ↦
      supNorm (popKRR M tau g.1) / supNorm g.1))
    (hPopBdd : ∀ g : X → ℝ, Measurable g → BddAbove (Set.range fun x ↦ |g x|) →
      BddAbove (Set.range fun x ↦ |popKRR M tau g x|))
    {g : X → ℝ} (hg_meas : Measurable g) (hg_bdd : BddAbove (Set.range fun x ↦ |g x|)) (x : X) :
    |popKRR M tau g x| ≤ lebesgueConst M tau * supNorm g :=
  (abs_le_supNorm (hPopBdd g hg_meas hg_bdd) x).trans (supNorm_popKRR_le M hBdd hg_meas hg_bdd)

/-- Polynomial effective dimension condition: `0 < s`, `0 < C2`, and
`effectiveDim M tau ≤ C2 * tau ^ (-1 / s)` for all `tau ∈ (0, 1]`. -/
def HasPolyEffectiveDim {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (s C2 : ℝ) : Prop :=
  0 < s ∧ 0 < C2 ∧ ∀ tau ∈ Set.Ioc (0 : ℝ) 1, effectiveDim M tau ≤ C2 * tau ^ (-1 / s)
/-- Definitional equality for `HasPolyEffectiveDim`. -/
lemma hasPolyEffectiveDim_def {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (s C2 : ℝ) : HasPolyEffectiveDim M s C2 ↔
      0 < s ∧ 0 < C2 ∧ ∀ tau ∈ Set.Ioc (0 : ℝ) 1, effectiveDim M tau ≤ C2 * tau ^ (-1 / s) :=
  Iff.rfl
/-- Polynomial eigendecay condition: `0 < s`, `0 < C1`, and
`M.eigenval i ≤ C1 * ((i + 1 : ℝ) ^ (-s))` for all `i : ℕ`. -/
def HasPolyEigendecay {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (s C1 : ℝ) : Prop :=
  0 < s ∧ 0 < C1 ∧ ∀ i : ℕ, M.eigenval i ≤ C1 * ((i + 1 : ℝ) ^ (-s))
/-- Definitional equality for `HasPolyEigendecay`. -/
lemma hasPolyEigendecay_def {X : Type*} [MeasurableSpace X] {k : X → X → ℝ} {D : Measure X}
    (M : MercerDecomposition k D) (s C1 : ℝ) : HasPolyEigendecay M s C1 ↔
      0 < s ∧ 0 < C1 ∧ ∀ i : ℕ, M.eigenval i ≤ C1 * ((i + 1 : ℝ) ^ (-s)) := Iff.rfl

private lemma rpow_neg_intervalIntegrable {s : ℝ} (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (-s)) volume (a : ℝ) (b : ℝ) := by
  refine (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_).intervalIntegrable
  rw [Set.uIcc_of_le (Nat.cast_le.mpr hab)] at hx
  exact (lt_of_lt_of_le (Nat.cast_pos.mpr ha) hx.1).ne'

private lemma sum_nat_add_one_rpow_neg_le {s : ℝ} (hs : 1 < s) (N K : ℕ) (hN : 0 < N) :
    ∑ i ∈ Finset.range K, ((i + N + 1 : ℕ) : ℝ) ^ (-s) ≤ (N : ℝ) ^ (1 - s) / (s - 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h_step : ∀ i : ℕ, ((i + N + 1 : ℕ) : ℝ) ^ (-s) ≤
      ∫ x in ((i + N : ℕ) : ℝ)..((i + 1 + N : ℕ) : ℝ), x ^ (-s) := fun i ↦ by
    have ha : (0 : ℝ) < ((i + N : ℕ) : ℝ) := by positivity
    have h_mono := intervalIntegral.integral_mono_on
      (by exact_mod_cast Nat.le_succ (i + N) : ((i + N : ℕ) : ℝ) ≤ ((i + N + 1 : ℕ) : ℝ))
      intervalIntegrable_const
      (rpow_neg_intervalIntegrable (i + N) (i + N + 1) (by omega) (Nat.le_succ _))
      fun x hx ↦ Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha hx.1) hx.2 (by linarith)
    rw [intervalIntegral.integral_const (c := ((i + N + 1 : ℕ) : ℝ) ^ (-s)), smul_eq_mul,
      show ((i + N + 1 : ℕ) : ℝ) - ((i + N : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at h_mono
    rwa [Nat.add_right_comm i 1 N]
  have h_sum_int : ∑ i ∈ Finset.range K, ((i + N + 1 : ℕ) : ℝ) ^ (-s) ≤
      ∫ x in (N : ℝ)..((K + N : ℕ) : ℝ), x ^ (-s) :=
    (Finset.sum_le_sum fun i _ ↦ h_step i).trans_eq (by
      simpa using intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := fun x : ℝ ↦ x ^ (-s)) (a := fun i : ℕ ↦ ((i + N : ℕ) : ℝ)) (n := K)
        fun i _ ↦ rpow_neg_intervalIntegrable (i + N) (i + 1 + N) (by omega) (by omega))
  have h_not_mem : (0 : ℝ) ∉ Set.uIcc (N : ℝ) ((K + N : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_left N K)]; intro h0; linarith [h0.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h_not_mem⟩)] at h_sum_int
  have h_num : (((K + N : ℕ) : ℝ) ^ (-s + 1) - (N : ℝ) ^ (-s + 1)) / (-s + 1) =
      ((N : ℝ) ^ (1 - s) - ((K + N : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
    rw [show (-s + 1 : ℝ) = 1 - s by ring]
    have h1 : (1 - s : ℝ) ≠ 0 := by linarith
    have h2 : (s - 1 : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have h_le : ((N : ℝ) ^ (1 - s) - ((K + N : ℕ) : ℝ) ^ (1 - s)) / (s - 1) ≤
      (N : ℝ) ^ (1 - s) / (s - 1) := div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg (K + N)) (1 - s))) (by linarith)
  linarith

/-- Polynomial eigendecay implies polynomial effective dimension with the same exponent `s > 0`.
-/
theorem HasPolyEigendecay.hasPolyEffectiveDim {X : Type*} [MeasurableSpace X]
    {k : X → X → ℝ} {D : Measure X} {M : MercerDecomposition k D}
    {s C1 : ℝ} (hDecay : HasPolyEigendecay M s C1) :
    ∃ C2 > 0, HasPolyEffectiveDim M s C2 := by
  obtain ⟨hs, hC1, hmu⟩ := hDecay
  by_cases hs1 : s ≤ 1
  · have h_tsum_nn : 0 ≤ ∑' i, M.eigenval i := tsum_nonneg M.eigenval_nonneg
    refine ⟨(∑' i, M.eigenval i) + 1, by linarith, hs, by linarith, fun tau ⟨htau0, htau1⟩ ↦ ?_⟩
    have h_pow : tau⁻¹ ≤ tau ^ (-1 / s) := by
      rw [← Real.rpow_neg_one tau]
      exact Real.rpow_le_rpow_of_exponent_ge htau0 htau1
        (by rw [neg_div]; linarith [(one_le_div hs).mpr hs1])
    calc effectiveDim M tau ≤ (∑' i, M.eigenval i) / tau := effectiveDim_le_tsum_div M htau0
      _ ≤ ((∑' i, M.eigenval i) + 1) * tau ^ (-1 / s) := by
        rw [div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left h_pow h_tsum_nn).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg htau0.le (-1 / s)))
  · push Not at hs1
    set C2 : ℝ := C1 ^ (1 / s) + 1 + C1 ^ (1 / s) / (s - 1)
    have hC1_pow : 0 < C1 ^ (1 / s) := Real.rpow_pos_of_pos hC1 (1 / s)
    have hC2 : 0 < C2 := by positivity
    refine ⟨C2, hC2, hs, hC2, fun tau ⟨htau0, htau1⟩ ↦ ?_⟩
    set u : ℝ := (C1 / tau) ^ (1 / s)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos hC1 htau0) (1 / s)
    set N : ℕ := Nat.ceil u; have hN_pos : 0 < N := Nat.ceil_pos.mpr hu_pos
    have hu_eq : u = C1 ^ (1 / s) * tau ^ (-1 / s) := by
      dsimp only [u]; rw [Real.div_rpow hC1.le htau0.le (1 / s), div_eq_mul_inv,
        ← Real.rpow_neg htau0.le (1 / s), neg_div]
    have h_one_le : (1 : ℝ) ≤ tau ^ (-1 / s) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      htau0 htau1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs.le)
    have h_head : ∑ i ∈ Finset.range N, M.eigenval i / (tau + M.eigenval i) ≤
        (C1 ^ (1 / s) + 1) * tau ^ (-1 / s) := by
      calc ∑ i ∈ Finset.range N, M.eigenval i / (tau + M.eigenval i)
        _ ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            div_le_one_of_le₀ (le_add_of_nonneg_left htau0.le)
              (add_nonneg htau0.le (M.eigenval_nonneg i))
        _ ≤ C1 ^ (1 / s) * tau ^ (-1 / s) + 1 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          rw [← hu_eq]; exact (Nat.ceil_lt_add_one hu_pos.le).le
        _ ≤ (C1 ^ (1 / s) + 1) * tau ^ (-1 / s) := by linarith
    have h_tail_partial : ∀ K : ℕ,
        ∑ i ∈ Finset.range K, M.eigenval (i + N) / (tau + M.eigenval (i + N)) ≤
          (C1 ^ (1 / s) / (s - 1)) * tau ^ (-1 / s) := fun K ↦ by
      have h_term : ∀ i : ℕ, M.eigenval (i + N) / (tau + M.eigenval (i + N)) ≤
          (C1 / tau) * ((i + N + 1 : ℕ) : ℝ) ^ (-s) := fun i ↦ by
        have h1 : M.eigenval (i + N) / (tau + M.eigenval (i + N)) ≤ M.eigenval (i + N) / tau :=
          div_le_div_of_nonneg_left (M.eigenval_nonneg (i + N)) htau0
            (le_add_of_nonneg_right (M.eigenval_nonneg (i + N)))
        have h2 : M.eigenval (i + N) / tau ≤ (C1 * ((i + N + 1 : ℕ) : ℝ) ^ (-s)) / tau :=
          div_le_div_of_nonneg_right
            (by simpa [Nat.cast_add, add_assoc] using hmu (i + N)) htau0.le
        linarith [show (C1 * ((i + N + 1 : ℕ) : ℝ) ^ (-s)) / tau =
          (C1 / tau) * ((i + N + 1 : ℕ) : ℝ) ^ (-s) by ring]
      have hct_pos : 0 < C1 / tau := div_pos hC1 htau0
      have hu1s : (C1 / tau) * u ^ (1 - s) = u := by
        have hmul : u ^ (1 - s) = (C1 / tau) ^ ((1 / s) * (1 - s)) := by
          dsimp only [u]; rw [← Real.rpow_mul hct_pos.le]
        rw [hmul]; nth_rw 1 [← Real.rpow_one (C1 / tau)]; rw [← Real.rpow_add hct_pos]
        congr 1; have hs0 : s ≠ 0 := hs.ne'; field_simp; ring
      calc ∑ i ∈ Finset.range K, M.eigenval (i + N) / (tau + M.eigenval (i + N))
        _ ≤ (C1 / tau) * ∑ i ∈ Finset.range K, ((i + N + 1 : ℕ) : ℝ) ^ (-s) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ h_term i
        _ ≤ (C1 / tau) * (u ^ (1 - s) / (s - 1)) := mul_le_mul_of_nonneg_left
          ((sum_nat_add_one_rpow_neg_le hs1 N K hN_pos).trans (div_le_div_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hu_pos (Nat.le_ceil u) (by linarith)) (by linarith)))
          hct_pos.le
        _ = (C1 ^ (1 / s) / (s - 1)) * tau ^ (-1 / s) := by
          rw [show (C1 / tau) * (u ^ (1 - s) / (s - 1)) = ((C1 / tau) * u ^ (1 - s)) / (s - 1)
            by ring, hu1s, hu_eq]; ring
    have h_tail := Real.tsum_le_of_sum_range_le (fun i ↦
      div_nonneg (M.eigenval_nonneg (i + N)) (add_nonneg htau0.le (M.eigenval_nonneg (i + N))))
      h_tail_partial
    have h_split := (summable_effectiveDim_term M htau0).sum_add_tsum_nat_add N
    rw [← effectiveDim_def] at h_split; linarith

end SpectralTheory

/-! ### Simple Regret and Online Regret -/

section Regret

/-- Simple regret `f xStar - f xHat` of a recommendation `xHat` relative to benchmark `xStar`. -/
def simpleRegret {X : Type*} (f : X → ℝ) (xStar xHat : X) : ℝ := f xStar - f xHat
/-- Definitional equality for `simpleRegret`. -/
lemma simpleRegret_def {X : Type*} (f : X → ℝ) (xStar xHat : X) :
    simpleRegret f xStar xHat = f xStar - f xHat := rfl
/-- Application lemma for `simpleRegret`. -/
lemma simpleRegret_apply {X : Type*} (f : X → ℝ) (xStar xHat : X) :
    simpleRegret f xStar xHat = f xStar - f xHat := rfl
/-- Recommending the benchmark point `xStar` incurs zero simple regret. -/
@[simp, grind =] lemma simpleRegret_self {X : Type*} (f : X → ℝ) (xStar : X) :
    simpleRegret f xStar xStar = 0 := sub_self (f xStar)

/-- Cumulative online regret `∑ t : Fin n, (f xStar - f (xs t))` over `n` rounds. -/
def onlineRegret {X : Type*} (f : X → ℝ) (xStar : X) (n : ℕ) (xs : Fin n → X) : ℝ :=
  ∑ t : Fin n, (f xStar - f (xs t))
/-- Definitional equality for `onlineRegret`. -/
lemma onlineRegret_def {X : Type*} (f : X → ℝ) (xStar : X) (n : ℕ) (xs : Fin n → X) :
    onlineRegret f xStar n xs = ∑ t : Fin n, (f xStar - f (xs t)) := rfl
/-- Application lemma for `onlineRegret`. -/
lemma onlineRegret_apply {X : Type*} (f : X → ℝ) (xStar : X) (n : ℕ) (xs : Fin n → X) :
    onlineRegret f xStar n xs = ∑ t : Fin n, (f xStar - f (xs t)) := rfl
/-- Online regret over zero rounds is zero. -/
@[simp, grind =] lemma onlineRegret_zero {X : Type*} (f : X → ℝ) (xStar : X) (xs : Fin 0 → X) :
    onlineRegret f xStar 0 xs = 0 := by simp [onlineRegret]
/-- Online regret decomposes across `n + 1` rounds by separating the final round. -/
@[simp, grind =] lemma onlineRegret_succ {X : Type*} (f : X → ℝ) (xStar : X) (n : ℕ)
    (xs : Fin (n + 1) → X) : onlineRegret f xStar (n + 1) xs =
      onlineRegret f xStar n (xs ∘ Fin.castSucc) + (f xStar - f (xs (Fin.last n))) := by
  simp only [onlineRegret, Fin.sum_univ_castSucc, Function.comp_apply]

end Regret

/-! ### Non-Degenerate Concrete Witness -/

section ConcreteWitness

private lemma continuous_embed1D : Continuous
    (fun t : ℝ ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

/-- Projection of `ℝ` onto the 1-dimensional hypercube `unitCube 1`. -/
def projToUnitCube (t : ℝ) : unitCube 1 :=
  ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ (Set.projIcc (-1 : ℝ) 1 (by norm_num) t).1),
    fun _ ↦ (Set.projIcc (-1 : ℝ) 1 (by norm_num) t).2⟩
private lemma continuous_projToUnitCube : Continuous projToUnitCube :=
  Continuous.subtype_mk (continuous_embed1D.comp (continuous_subtype_val.comp continuous_projIcc)) _
private lemma projToUnitCube_of_mem {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (projToUnitCube t).1 0 = t := by
  simp [projToUnitCube, Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) ht]

/-- Uniform probability measure on the 1-dimensional hypercube `unitCube 1`. -/
def witnessMeasure : Measure (unitCube 1) :=
  Measure.map projToUnitCube ((1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- The uniform measure `witnessMeasure` on `unitCube 1` is a probability measure. -/
theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := ⟨by
  rw [witnessMeasure, Measure.map_apply continuous_projToUnitCube.measurable MeasurableSet.univ,
    Set.preimage_univ, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc]
  norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

private lemma integral_witnessMeasure_mul {g₁ g₂ : unitCube 1 → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    ∫ x, g₁ x * g₂ x ∂witnessMeasure =
      (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, g₁ (projToUnitCube t) * g₂ (projToUnitCube t) := by
  have h_map : ∫ x, (fun y ↦ g₁ y * g₂ y) x ∂witnessMeasure = ∫ t, (fun y ↦ g₁ y * g₂ y)
      (projToUnitCube t) ∂((1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    integral_map continuous_projToUnitCube.measurable.aemeasurable
      (hg₁.mul hg₂).aestronglyMeasurable
  dsimp only at h_map; rw [h_map, integral_smul_measure,
    show (1 / 2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, smul_eq_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Concrete continuous periodic kernel `k(x, y) = cos(π (x₀ - y₀))` on `unitCube 1`. -/
def witnessKernel (x y : unitCube 1) : ℝ := Real.cos (Real.pi * (x.1 0 - y.1 0))

/-- The kernel `witnessKernel` is a stationary bounded kernel on `unitCube 1` with `κ = 1`. -/
theorem witnessKernel_isStationaryBounded : IsStationaryBoundedKernel witnessKernel 1 := by
  refine ⟨fun n xs ↦ ?_, ⟨fun u ↦ Real.cos (Real.pi * u 0), fun _ _ ↦ rfl,
    fun _ _ ↦ Real.abs_cos_le_one _⟩, le_rfl⟩
  have hH : (Matrix.of fun i j : Fin n ↦ witnessKernel (xs i) (xs j)).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, witnessKernel]
    rw [← neg_sub, mul_neg, Real.cos_neg]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun z ↦ ?_
  rw [show star z ⬝ᵥ (Matrix.of (fun i j : Fin n ↦ witnessKernel (xs i) (xs j)) *ᵥ z) =
      (∑ i : Fin n, z i * Real.cos (Real.pi * (xs i).1 0)) ^ 2 +
        (∑ i : Fin n, z i * Real.sin (Real.pi * (xs i).1 0)) ^ 2 from by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, witnessKernel, star_trivial]
    simp_rw [fun i j : Fin n ↦ show Real.cos (Real.pi * ((xs i).1 0 - (xs j).1 0)) =
        Real.cos (Real.pi * (xs i).1 0) * Real.cos (Real.pi * (xs j).1 0) +
          Real.sin (Real.pi * (xs i).1 0) * Real.sin (Real.pi * (xs j).1 0) by
      rw [mul_sub, Real.cos_sub], sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Eigenvalue sequence `(1/2, 1/2, 0, 0, ...)` for `witnessMercer`. -/
def witnessEigenval : ℕ → ℝ | 0 => 1 / 2 | 1 => 1 / 2 | _ + 2 => 0

/-- Full trigonometric orthonormal basis on `unitCube 1` ordered by frequency and parity. -/
def witnessEigenfun (i : ℕ) (x : unitCube 1) : ℝ :=
  Real.sqrt 2 * Real.cos (((i / 2 + 1 : ℕ) : ℝ) * Real.pi * x.1 0 -
    ((i % 2 : ℕ) : ℝ) * (Real.pi / 2))

private lemma continuous_witnessEigenfun (i : ℕ) : Continuous (witnessEigenfun i) :=
  continuous_const.mul (Real.continuous_cos.comp ((continuous_const.mul ((PiLp.continuous_apply 2
    (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val)).sub continuous_const))
private lemma integral_cos_int_mul_pi (m : ℤ) :
    ∫ t in (-1 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t) = if m = 0 then 2 else 0 := by
  by_cases hm : m = 0
  · subst hm; simp; norm_num
  · simp only [hm, ↓reduceIte]
    rw [intervalIntegral.integral_comp_mul_left Real.cos (a := (-1 : ℝ)) (b := 1)
      (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero), integral_cos, smul_eq_mul,
      show Real.sin ((m : ℝ) * Real.pi * 1) = 0 by rw [mul_one]; exact Real.sin_int_mul_pi m,
      show Real.sin ((m : ℝ) * Real.pi * (-1)) = 0 by
        rw [mul_neg, mul_one, Real.sin_neg, Real.sin_int_mul_pi m, neg_zero], sub_self, mul_zero]
private lemma integral_sin_int_mul_pi (m : ℤ) :
    ∫ t in (-1 : ℝ)..1, Real.sin ((m : ℝ) * Real.pi * t) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [intervalIntegral.integral_comp_mul_left Real.sin (a := (-1 : ℝ)) (b := 1)
      (mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero), integral_sin, smul_eq_mul,
      show Real.cos ((m : ℝ) * Real.pi * (-1)) = Real.cos ((m : ℝ) * Real.pi * 1) by
        rw [mul_neg, mul_one, Real.cos_neg], sub_self, mul_zero]
private lemma integral_cos_int_mul_pi_sub (m : ℤ) (θ : ℝ) :
    ∫ t in (-1 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * t - θ) =
      (if m = 0 then 2 else 0) * Real.cos θ := by
  simp_rw [fun t : ℝ ↦ show Real.cos ((m : ℝ) * Real.pi * t - θ) = Real.cos θ *
    Real.cos ((m : ℝ) * Real.pi * t) + Real.sin θ * Real.sin ((m : ℝ) * Real.pi * t) by
    rw [Real.cos_sub]; ring]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by continuity) (-1) 1)
    (Continuous.intervalIntegrable (by continuity) (-1) 1), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_int_mul_pi, integral_sin_int_mul_pi]; ring
private lemma integral_shifted_cos_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (φ ψ : ℝ) :
    ∫ t in (-1 : ℝ)..1, (Real.sqrt 2 * Real.cos ((a : ℝ) * Real.pi * t - φ)) *
      (Real.sqrt 2 * Real.cos ((b : ℝ) * Real.pi * t - ψ)) =
      (if a = b then 2 else 0) * Real.cos (φ - ψ) := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp_rw [fun t : ℝ ↦ show (Real.sqrt 2 * Real.cos ((a : ℝ) * Real.pi * t - φ)) *
      (Real.sqrt 2 * Real.cos ((b : ℝ) * Real.pi * t - ψ)) =
      Real.cos ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi * t - (φ - ψ)) +
        Real.cos ((((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * Real.pi * t - (φ + ψ)) by
    have h1 : ((a : ℝ) * Real.pi * t - φ - ((b : ℝ) * Real.pi * t - ψ)) =
        (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * Real.pi * t - (φ - ψ) := by push_cast; ring
    have h2 : ((a : ℝ) * Real.pi * t - φ + ((b : ℝ) * Real.pi * t - ψ)) =
        (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * Real.pi * t - (φ + ψ) := by push_cast; ring
    rw [show (Real.sqrt 2 * Real.cos ((a : ℝ) * Real.pi * t - φ)) *
        (Real.sqrt 2 * Real.cos ((b : ℝ) * Real.pi * t - ψ)) = (Real.sqrt 2 * Real.sqrt 2) *
        (Real.cos ((a : ℝ) * Real.pi * t - φ) * Real.cos ((b : ℝ) * Real.pi * t - ψ)) by ring,
      hsq, ← mul_assoc, Real.two_mul_cos_mul_cos, h1, h2]]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by continuity) (-1) 1)
    (Continuous.intervalIntegrable (by continuity) (-1) 1),
    integral_cos_int_mul_pi_sub, integral_cos_int_mul_pi_sub]
  have hab_pos : (a : ℤ) + (b : ℤ) ≠ 0 := by omega
  have hab_sub : ((a : ℤ) - (b : ℤ) = 0) ↔ a = b := by omega
  simp only [hab_pos, ↓reduceIte, zero_mul, add_zero, hab_sub]

/-- Explicit Mercer decomposition of `witnessKernel` under `witnessMeasure` with two active
trigonometric modes (`μ₀ = μ₁ = 1/2`, `μ_{i+2} = 0`) and full orthonormal Fourier basis. -/
def witnessMercer : MercerDecomposition witnessKernel witnessMeasure where
  eigenval := witnessEigenval
  eigenfun := witnessEigenfun
  eigenval_nonneg := by intro i; rcases i with _ | _ | i <;> norm_num [witnessEigenval]
  summable_eigenval := by rw [← summable_nat_add_iff 2]; simp [witnessEigenval]
  measurable_eigenfun := by intro i; exact (continuous_witnessEigenfun i).measurable
  orthonormal_eigenfun := by
    intro i j
    rw [integral_witnessMeasure_mul (continuous_witnessEigenfun i) (continuous_witnessEigenfun j),
      intervalIntegral.integral_congr (fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        simp only [witnessEigenfun, projToUnitCube_of_mem ht] :
        Set.EqOn (fun t ↦ witnessEigenfun i (projToUnitCube t) *
          witnessEigenfun j (projToUnitCube t))
          (fun t ↦ (Real.sqrt 2 * Real.cos (((i / 2 + 1 : ℕ) : ℝ) * Real.pi * t -
            ((i % 2 : ℕ) : ℝ) * (Real.pi / 2))) *
            (Real.sqrt 2 * Real.cos (((j / 2 + 1 : ℕ) : ℝ) * Real.pi * t -
            ((j % 2 : ℕ) : ℝ) * (Real.pi / 2)))) (Set.uIcc (-1 : ℝ) 1)),
      integral_shifted_cos_mul (i / 2 + 1) (j / 2 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      simp only [hi, hj, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, sub_self, zero_sub,
        sub_zero, Real.cos_neg, Real.cos_zero, Real.cos_pi_div_two, mul_one, mul_zero] <;>
      split_ifs <;> first | omega | norm_num
  hasSum_kernel := by
    intro x y
    have h_sum2 : (∑ i ∈ Finset.range 2,
        witnessEigenval i * witnessEigenfun i x * witnessEigenfun i y) = witnessKernel x y := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [witnessEigenval, witnessEigenfun, witnessKernel]; norm_num
      have hsinx : Real.cos (Real.pi * x.1 0 - Real.pi / 2) = Real.sin (Real.pi * x.1 0) :=
        Real.cos_sub_pi_div_two _
      have hsiny : Real.cos (Real.pi * y.1 0 - Real.pi / 2) = Real.sin (Real.pi * y.1 0) :=
        Real.cos_sub_pi_div_two _
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [hsinx, hsiny]
      calc _ = (Real.sqrt 2 * Real.sqrt 2) * ((1 / 2 : ℝ) *
            (Real.cos (Real.pi * x.1 0) * Real.cos (Real.pi * y.1 0) +
             Real.sin (Real.pi * x.1 0) * Real.sin (Real.pi * y.1 0))) := by ring
        _ = Real.cos (Real.pi * (x.1 0 - y.1 0)) := by rw [hsq, ← Real.cos_sub, ← mul_sub]; ring
    have h_tail : HasSum (fun i : ℕ ↦ witnessEigenval (i + 2) * witnessEigenfun (i + 2) x *
        witnessEigenfun (i + 2) y) 0 := by
      convert hasSum_zero using 1; ext i; simp [witnessEigenval]
    have h_full := (hasSum_nat_add_iff 2
      (f := fun i ↦ witnessEigenval i * witnessEigenfun i x * witnessEigenfun i y)).mp h_tail
    rwa [zero_add, h_sum2] at h_full

/-- The concrete witness `witnessMercer` satisfies polynomial eigendecay `HasPolyEigendecay`
for every exponent `s > 0` with constant `C1 = 2 ^ s`. -/
theorem witnessHasPolyEigendecay {s : ℝ} (hs : 0 < s) :
    HasPolyEigendecay witnessMercer s (2 ^ s) := by
  refine ⟨hs, Real.rpow_pos_of_pos (by norm_num) s, fun i ↦ ?_⟩
  dsimp only [witnessMercer]; rcases i with _ | _ | i
  · simp only [witnessEigenval, Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
    linarith [Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hs.le]
  · dsimp only [witnessEigenval]
    rw [show ((0 + 1 : ℕ) : ℝ) + 1 = 2 by norm_num, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      add_neg_cancel, Real.rpow_zero]; norm_num
  · simp only [witnessEigenval]; positivity

/-- The concrete witness `witnessMercer` satisfies polynomial effective dimension
`HasPolyEffectiveDim` for every exponent `s > 0`. -/
theorem witnessHasPolyEffectiveDim {s : ℝ} (hs : 0 < s) :
    ∃ C2 > 0, HasPolyEffectiveDim witnessMercer s C2 :=
  (witnessHasPolyEigendecay hs).hasPolyEffectiveDim

end ConcreteWitness

end Papers.arxiv_2605_05967

end
