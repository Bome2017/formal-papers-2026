module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Jing, Leiyi Dong, Jia Zhao,
   "High-Order Variable-Scaled Energetic Variational Neural Networks for Phase-Field Gradient
   Flows", arXiv:2609.25489, https://arxiv.org/abs/2609.25489. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mass Conservation, Mobility-Weighted Metrics, and Discrete Periodic $H^{-1}$ Inner Products

This module formalizes the mass-conservation geometry and discrete $H^{-1}$ metric structures of
Sections 2.1, 2.3, and 2.4 of `arXiv:2609.25489` (*High-Order Variable-Scaled Energetic
Variational Neural Networks for Phase-Field Gradient Flows* by Xiaobo Jing, Leiyi Dong, and Jia
Zhao).

Specifically, it formalizes:
- The discrete spatial mean `gridMean`, the affine mass manifold `massManifold N m₀`, and the
  mean-value projection `meanProject`, together with membership, fixation, idempotence, and
  mean-zero difference properties (`meanProject_mem_massManifold`, `meanProject_eq_self_of_mem`,
  `meanProject_idempotent`, `sub_mem_zeroMean`).
- The mobility-weighted inner product `mobilityWeightedInner` and squared norm
  `mobilityWeightedNormSq` with symmetry, bilinearity, and positivity for positive mobility
  `M > 0` and symmetric positive-definite inverse mobility `K_inv`.
- The Poisson characterization `discreteHMinusOneNormSq_eq_grad_norm_sq` of the homogeneous
  $H^{-1}$ norm `⟨f, ψ⟩ = ‖∇ψ‖²`, together with a concrete 1D periodic three-point discrete
  Laplacian `periodicNegLaplacian` and forward difference `periodicForwardDiff` on `Fin N → ℝ`:
  exact discrete integration by parts (`sum_periodicNegLaplacian_mul_eq`), zero-mean range
  (`periodicNegLaplacian_mem_zeroMean`), kernel characterization on `massManifold N 0`
  (`eq_zero_of_periodicNegLaplacian_eq_zero_of_mem_zeroMean`), and concrete instantiation of
  `discreteHMinusOneNormSq_eq_grad_norm_sq`.

## Main declarations

- **Discrete mass manifold and projection**:
  `gridMean`, `gridMean_def`, `massManifold`, `mem_massManifold_iff`, `meanProject`,
  `meanProject_apply`, `meanProject_mem_massManifold`, `meanProject_eq_self_of_mem`,
  `meanProject_idempotent`, `sub_mem_zeroMean`.
- **Mobility-weighted metric**:
  `mobilityWeightedInner`, `mobilityWeightedInner_def`, `mobilityWeightedNormSq`,
  `mobilityWeightedNormSq_def`, `mobilityWeightedNormSq_eq_inner`,
  `mobilityWeightedInner_symm`, `mobilityWeightedInner_add_left`,
  `mobilityWeightedInner_smul_left`, `mobilityWeightedNormSq_nonneg`,
  `mobilityWeightedNormSq_pos`, `discreteHMinusOneNormSq_eq_grad_norm_sq`.
- **Concrete 1D periodic finite-difference Laplacian and $H^{-1}$ identity**:
  `periodicForwardDiff`, `periodicForwardDiff_apply`, `periodicNegLaplacian`,
  `periodicNegLaplacian_apply`, `sum_periodicNegLaplacian_mul_eq`,
  `periodicNegLaplacian_mem_zeroMean`, `periodicForwardDiff_eq_zero_of_sum_mul_eq_zero`,
  `eq_zero_of_periodicNegLaplacian_eq_zero_of_mem_zeroMean`,
  `periodicDiscreteHMinusOne_eq_grad_norm_sq`.

## Source correspondence

From `arXiv:2609.25489`:

- , `\eqref{eq:mobility-gf}`, `\eqref{eq:ch-minmove}`,
  , :
  `gridMean`, `massManifold`, `meanProject`, `meanProject_mem_massManifold`,
  `sub_mem_zeroMean`, `mobilityWeightedInner`, `mobilityWeightedNormSq`,
  `discreteHMinusOneNormSq_eq_grad_norm_sq`, `periodicForwardDiff`, `periodicNegLaplacian`,
  `sum_periodicNegLaplacian_mul_eq`, `periodicNegLaplacian_mem_zeroMean`,
  `periodicDiscreteHMinusOne_eq_grad_norm_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25489

open InnerProductSpace
open scoped RealInnerProductSpace

/-! ### Discrete Mass Manifold and Mean-Value Projection -/

section MassManifold

/-- Discrete spatial mean `(1 / N) * ∑ i, u i` on a uniform `N`-point quadrature grid. -/
noncomputable def gridMean {N : ℕ} (u : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, u i) / (N : ℝ)

/-- Definitional expansion of `gridMean`. -/
lemma gridMean_def {N : ℕ} (u : Fin N → ℝ) :
    gridMean u = (∑ i : Fin N, u i) / (N : ℝ) := by
  unfold gridMean; rfl

/-- Discrete affine mass manifold `M_{m₀} = {φ : Fin N → ℝ | gridMean φ = m₀}`. -/
def massManifold (N : ℕ) (m₀ : ℝ) : Set (Fin N → ℝ) :=
  {φ | gridMean φ = m₀}

/-- Membership characterization for `massManifold N m₀`. -/
@[simp, grind =]
lemma mem_massManifold_iff {N : ℕ} {m₀ : ℝ} {φ : Fin N → ℝ} :
    φ ∈ massManifold N m₀ ↔ gridMean φ = m₀ := Iff.rfl

/-- Mean-value correction `φ ↦ φ - gridMean φ + m₀` projecting grid functions onto
`massManifold N m₀`. -/
noncomputable def meanProject {N : ℕ} (m₀ : ℝ) (u : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ u i - gridMean u + m₀

/-- Coordinatewise evaluation of `meanProject`. -/
@[simp, grind =]
lemma meanProject_apply {N : ℕ} (m₀ : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    meanProject m₀ u i = u i - gridMean u + m₀ := by
  unfold meanProject; rfl

/-- For `0 < N`, `meanProject m₀ u` always lies in `massManifold N m₀`. -/
theorem meanProject_mem_massManifold {N : ℕ} (hN : 0 < N) (m₀ : ℝ) (u : Fin N → ℝ) :
    meanProject m₀ u ∈ massManifold N m₀ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mem_massManifold_iff, gridMean_def]
  simp only [meanProject_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [gridMean_def]
  field_simp [hN_ne]
  ring

/-- `meanProject m₀` fixes every state already in `massManifold N m₀`. -/
theorem meanProject_eq_self_of_mem {N : ℕ} {m₀ : ℝ} {u : Fin N → ℝ}
    (hu : u ∈ massManifold N m₀) :
    meanProject m₀ u = u := by
  ext i
  rw [mem_massManifold_iff] at hu
  simp [meanProject_apply, hu]

/-- Idempotence `meanProject m₀ (meanProject m₀ u) = meanProject m₀ u` for `0 < N`. -/
@[simp]
theorem meanProject_idempotent {N : ℕ} (hN : 0 < N) (m₀ : ℝ) (u : Fin N → ℝ) :
    meanProject m₀ (meanProject m₀ u) = meanProject m₀ u :=
  meanProject_eq_self_of_mem (meanProject_mem_massManifold hN m₀ u)

/-- Any difference `φ - ψ` of two states in `massManifold N m₀` is mean-zero (`gridMean = 0`). -/
theorem sub_mem_zeroMean {N : ℕ} {m₀ : ℝ} {φ ψ : Fin N → ℝ}
    (hφ : φ ∈ massManifold N m₀) (hψ : ψ ∈ massManifold N m₀) :
    φ - ψ ∈ massManifold N 0 := by
  rw [mem_massManifold_iff] at hφ hψ ⊢
  simp only [gridMean_def, Pi.sub_apply, Finset.sum_sub_distrib, sub_div] at hφ hψ ⊢
  linarith

end MassManifold

/-! ### Mobility-Weighted Inner Product and Poisson $H^{-1}$ Characterization -/

section MobilityWeightedMetric

/-- Mobility-weighted inner product `(1 / M) * ⟪K_inv u, v⟫` for constant mobility `M` and
inverse/pseudoinverse mobility operator `K_inv : H → H`. -/
noncomputable def mobilityWeightedInner {H : Type*} [Inner ℝ H]
    (M : ℝ) (K_inv : H → H) (u v : H) : ℝ :=
  (1 / M) * inner ℝ (K_inv u) v

/-- Definitional expansion of `mobilityWeightedInner`. -/
lemma mobilityWeightedInner_def {H : Type*} [Inner ℝ H]
    (M : ℝ) (K_inv : H → H) (u v : H) :
    mobilityWeightedInner M K_inv u v = (1 / M) * inner ℝ (K_inv u) v := by
  unfold mobilityWeightedInner; rfl

/-- Mobility-weighted squared norm `(1 / M) * ⟪K_inv u, u⟫`. -/
noncomputable def mobilityWeightedNormSq {H : Type*} [Inner ℝ H]
    (M : ℝ) (K_inv : H → H) (u : H) : ℝ :=
  (1 / M) * inner ℝ (K_inv u) u

/-- Definitional expansion of `mobilityWeightedNormSq`. -/
lemma mobilityWeightedNormSq_def {H : Type*} [Inner ℝ H]
    (M : ℝ) (K_inv : H → H) (u : H) :
    mobilityWeightedNormSq M K_inv u = (1 / M) * inner ℝ (K_inv u) u := by
  unfold mobilityWeightedNormSq; rfl

/-- `mobilityWeightedNormSq M K_inv u` equals `mobilityWeightedInner M K_inv u u`. -/
@[simp, grind =]
lemma mobilityWeightedNormSq_eq_inner {H : Type*} [Inner ℝ H]
    (M : ℝ) (K_inv : H → H) (u : H) :
    mobilityWeightedNormSq M K_inv u = mobilityWeightedInner M K_inv u u := by
  unfold mobilityWeightedNormSq mobilityWeightedInner; rfl

/-- Symmetry of `mobilityWeightedInner M K_inv` when `K_inv` is symmetric with respect to the
underlying real inner product. -/
theorem mobilityWeightedInner_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : ℝ) {K_inv : H → H} (hsymm : ∀ x y : H, ⟪K_inv x, y⟫ = ⟪x, K_inv y⟫) (u v : H) :
    mobilityWeightedInner M K_inv u v = mobilityWeightedInner M K_inv v u := by
  rw [mobilityWeightedInner_def, mobilityWeightedInner_def, hsymm u v, real_inner_comm]

/-- Left additivity of `mobilityWeightedInner M K_inv` for additive `K_inv`. -/
theorem mobilityWeightedInner_add_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : ℝ) {K_inv : H → H} (hadd : ∀ x y : H, K_inv (x + y) = K_inv x + K_inv y)
    (u₁ u₂ v : H) :
    mobilityWeightedInner M K_inv (u₁ + u₂) v =
      mobilityWeightedInner M K_inv u₁ v + mobilityWeightedInner M K_inv u₂ v := by
  rw [mobilityWeightedInner_def, mobilityWeightedInner_def, mobilityWeightedInner_def,
    hadd, inner_add_left, mul_add]

/-- Left homogeneity of `mobilityWeightedInner M K_inv` for homogeneous `K_inv`. -/
theorem mobilityWeightedInner_smul_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : ℝ) {K_inv : H → H} (hsmul : ∀ (a : ℝ) (x : H), K_inv (a • x) = a • K_inv x)
    (a : ℝ) (u v : H) :
    mobilityWeightedInner M K_inv (a • u) v = a * mobilityWeightedInner M K_inv u v := by
  rw [mobilityWeightedInner_def, mobilityWeightedInner_def, hsmul, real_inner_smul_left]
  ring

/-- Nonnegativity of `mobilityWeightedNormSq M K_inv u` when `0 < M` and `K_inv` is positive
semidefinite. -/
theorem mobilityWeightedNormSq_nonneg {H : Type*} [Inner ℝ H] {M : ℝ} (hM : 0 < M)
    {K_inv : H → H} (hpsd : ∀ u : H, 0 ≤ inner ℝ (K_inv u) u) (u : H) :
    0 ≤ mobilityWeightedNormSq M K_inv u :=
  mul_nonneg (one_div_nonneg.mpr hM.le) (hpsd u)

/-- Strict positivity of `mobilityWeightedNormSq M K_inv u` on a subspace `V` when `0 < M` and
`K_inv` is strictly positive definite on `V`. -/
theorem mobilityWeightedNormSq_pos {H : Type*} [Inner ℝ H] [Zero H] {M : ℝ} (hM : 0 < M)
    {K_inv : H → H} {V : Set H} (hpd : ∀ u ∈ V, u ≠ 0 → 0 < inner ℝ (K_inv u) u)
    {u : H} (huV : u ∈ V) (hu0 : u ≠ 0) :
    0 < mobilityWeightedNormSq M K_inv u :=
  mul_pos (one_div_pos.mpr hM) (hpd u huV hu0)

/-- Discrete Poisson characterization of the homogeneous $H^{-1}$ squared norm: if `-Δ ψ = f`
with symmetric positive-semidefinite discrete operator `negLap` satisfying
`⟪negLap ψ, ψ⟫ = ⟪gradOp ψ, gradOp ψ⟫`, then `⟪f, ψ⟫ = ‖gradOp ψ‖^2`. -/
theorem discreteHMinusOneNormSq_eq_grad_norm_sq {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {negLap : H → H} {gradOp : H → V} {f ψ : H}
    (hpoisson : negLap ψ = f)
    (hibp : inner ℝ (negLap ψ) ψ = inner ℝ (gradOp ψ) (gradOp ψ)) :
    inner ℝ f ψ = ‖gradOp ψ‖ ^ 2 := by
  rw [← hpoisson, hibp, real_inner_self_eq_norm_sq]

end MobilityWeightedMetric

/-! ### Concrete 1D Periodic Finite-Difference Laplacian and Integration by Parts -/

section PeriodicFiniteDifference1D

/-- Periodic forward finite difference `(u (i + 1) - u i) / dx` on a uniform `N`-point periodic
grid `Fin N → ℝ` with spacing `dx`. -/
noncomputable def periodicForwardDiff {N : ℕ} [NeZero N] (dx : ℝ) (u : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (u (i + 1) - u i) / dx

/-- Coordinatewise evaluation of `periodicForwardDiff`. -/
@[simp, grind =]
lemma periodicForwardDiff_apply {N : ℕ} [NeZero N] (dx : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    periodicForwardDiff dx u i = (u (i + 1) - u i) / dx := by
  unfold periodicForwardDiff; rfl

/-- Three-point periodic negative discrete Laplacian `(2 u_i - u_{i+1} - u_{i-1}) / dx^2` on a
uniform `N`-point periodic grid `Fin N → ℝ` with spacing `dx`. -/
noncomputable def periodicNegLaplacian {N : ℕ} [NeZero N] (dx : ℝ) (u : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (2 * u i - u (i + 1) - u (i - 1)) / dx ^ 2

/-- Coordinatewise evaluation of `periodicNegLaplacian`. -/
@[simp, grind =]
lemma periodicNegLaplacian_apply {N : ℕ} [NeZero N] (dx : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    periodicNegLaplacian dx u i = (2 * u i - u (i + 1) - u (i - 1)) / dx ^ 2 := by
  unfold periodicNegLaplacian; rfl

private lemma sum_fin_add_one {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    ∑ i : Fin N, f (i + 1) = ∑ i : Fin N, f i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin N)) f

private lemma sum_fin_sub_one {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    ∑ i : Fin N, f (i - 1) = ∑ i : Fin N, f i :=
  Equiv.sum_comp (Equiv.subRight (1 : Fin N)) f

/-- The periodic discrete negative Laplacian maps every periodic grid function into the mean-zero
subspace `massManifold N 0`. -/
theorem periodicNegLaplacian_mem_zeroMean {N : ℕ} [NeZero N] (dx : ℝ) (u : Fin N → ℝ) :
    periodicNegLaplacian dx u ∈ massManifold N 0 := by
  rw [mem_massManifold_iff, gridMean_def]
  have hsum : ∑ i : Fin N, periodicNegLaplacian dx u i = 0 := by
    simp only [periodicNegLaplacian_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, sum_fin_add_one, sum_fin_sub_one]
    ring
  rw [hsum, zero_div]

/-- Exact discrete integration by parts for the 1D periodic three-point negative Laplacian:
`∑ i, periodicNegLaplacian dx ψ i * ψ i = ∑ i, (periodicForwardDiff dx ψ i) ^ 2`. -/
theorem sum_periodicNegLaplacian_mul_eq {N : ℕ} [NeZero N] (dx : ℝ) (ψ : Fin N → ℝ) :
    ∑ i : Fin N, periodicNegLaplacian dx ψ i * ψ i =
      ∑ i : Fin N, periodicForwardDiff dx ψ i ^ 2 := by
  have hsplit : ∀ i : Fin N,
      periodicNegLaplacian dx ψ i * ψ i =
        ((ψ i - ψ (i + 1)) * ψ i + (ψ i - ψ (i - 1)) * ψ i) / dx ^ 2 := by
    intro i
    rw [periodicNegLaplacian_apply]
    ring
  have hshift :
      ∑ i : Fin N, (ψ i - ψ (i - 1)) * ψ i =
        ∑ i : Fin N, (ψ (i + 1) - ψ i) * ψ (i + 1) := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : Fin N)) (fun i ↦ (ψ i - ψ (i - 1)) * ψ i)
    refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp
  rw [Finset.sum_congr rfl (fun i _ ↦ hsplit i), ← Finset.sum_div, Finset.sum_add_distrib,
    hshift, ← Finset.sum_add_distrib]
  have hrhs :
      ∑ i : Fin N, ((ψ i - ψ (i + 1)) * ψ i + (ψ (i + 1) - ψ i) * ψ (i + 1)) =
        ∑ i : Fin N, (ψ (i + 1) - ψ i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrhs, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [periodicForwardDiff_apply, div_pow]

/-- If `∑ i, periodicNegLaplacian dx ψ i * ψ i = 0` with `dx ≠ 0`, then `periodicForwardDiff dx ψ`
vanishes identically and hence `ψ` is spatially constant. -/
theorem periodicForwardDiff_eq_zero_of_sum_mul_eq_zero {N : ℕ} [NeZero N] {dx : ℝ} (hdx : dx ≠ 0)
    {ψ : Fin N → ℝ} (h0 : ∑ i : Fin N, periodicNegLaplacian dx ψ i * ψ i = 0) :
    ∀ i : Fin N, ψ (i + 1) = ψ i := by
  rw [sum_periodicNegLaplacian_mul_eq,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h0
  intro i
  have hi := sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i))
  rw [periodicForwardDiff_apply, div_eq_zero_iff, or_iff_left hdx, sub_eq_zero] at hi
  exact hi

/-- Positive definiteness on the mean-zero subspace `massManifold N 0`: if `dx ≠ 0`,
`ψ ∈ massManifold N 0`, and `∑ i, periodicNegLaplacian dx ψ i * ψ i = 0`, then `ψ = 0`. -/
theorem eq_zero_of_periodicNegLaplacian_eq_zero_of_mem_zeroMean {N : ℕ} [NeZero N] {dx : ℝ}
    (hdx : dx ≠ 0) {ψ : Fin N → ℝ} (hzero : ψ ∈ massManifold N 0)
    (h0 : ∑ i : Fin N, periodicNegLaplacian dx ψ i * ψ i = 0) :
    ψ = 0 := by
  have hN : 0 < N := NeZero.pos N
  have hstep := periodicForwardDiff_eq_zero_of_sum_mul_eq_zero hdx h0
  have hconst : ∀ n : ℕ, ψ ⟨n % N, Nat.mod_lt n hN⟩ = ψ ⟨0, hN⟩ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk1 : (⟨k % N, Nat.mod_lt k hN⟩ : Fin N) + 1 = ⟨(k + 1) % N, Nat.mod_lt _ hN⟩ := by
        ext
        simp [Fin.val_add, Nat.add_mod]
      rw [← hk1, hstep, ih]
  have hall : ∀ i : Fin N, ψ i = ψ ⟨0, hN⟩ := by
    intro i
    have hi : (⟨i.1 % N, Nat.mod_lt i.1 hN⟩ : Fin N) = i := by
      ext
      exact Nat.mod_eq_of_lt i.isLt
    rw [← hi, hconst i.1]
  rw [mem_massManifold_iff, gridMean_def] at hzero
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [div_eq_zero_iff, or_iff_left hN_ne] at hzero
  have hsum : ∑ i : Fin N, ψ i = (N : ℝ) * ψ ⟨0, hN⟩ := by
    rw [Finset.sum_congr rfl (fun i _ ↦ hall i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, mul_eq_zero, or_iff_right hN_ne] at hzero
  ext i
  rw [hall i, hzero, Pi.zero_apply]

/-- Concrete `EuclideanSpace ℝ (Fin N)` instantiation of `discreteHMinusOneNormSq_eq_grad_norm_sq`
for the 1D periodic finite-difference Poisson problem `periodicNegLaplacian dx ψ = f`. -/
theorem periodicDiscreteHMinusOne_eq_grad_norm_sq {N : ℕ} [NeZero N] (dx : ℝ)
    {f ψ : EuclideanSpace ℝ (Fin N)}
    (hpoisson : WithLp.toLp 2 (periodicNegLaplacian dx ψ.ofLp) = f) :
    inner ℝ f ψ = ‖WithLp.toLp 2 (periodicForwardDiff dx ψ.ofLp)‖ ^ 2 := by
  refine discreteHMinusOneNormSq_eq_grad_norm_sq
    (negLap := fun u : EuclideanSpace ℝ (Fin N) ↦
      WithLp.toLp 2 (periodicNegLaplacian dx u.ofLp))
    (gradOp := fun u : EuclideanSpace ℝ (Fin N) ↦
      WithLp.toLp 2 (periodicForwardDiff dx u.ofLp))
    hpoisson ?_
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
  have hcomm :
      ∑ i : Fin N,
        inner ℝ ((WithLp.toLp 2 (periodicNegLaplacian dx ψ.ofLp)).ofLp i) (ψ.ofLp i) =
        ∑ i : Fin N, periodicNegLaplacian dx ψ.ofLp i * ψ.ofLp i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hcomm, sum_periodicNegLaplacian_mul_eq]

end PeriodicFiniteDifference1D

end Papers.arxiv_2609_25489
