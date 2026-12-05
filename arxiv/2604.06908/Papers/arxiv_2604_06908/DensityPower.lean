module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Roy, Atin Gayen, Aditi Kar
   Gangopadhyay, Sugata Gangopadhyay, "Quantum Relative-alpha-Entropies: A Structural and
   Geometric Perspective", arXiv:2604.06908 (v1), https://arxiv.org/abs/2604.06908. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06908.Defs
public import Papers.arxiv_2604_06908.Basic
public import PaperLib.InformationTheory.QuantumEntropy.RenyiDivergence
public import TauCeti.Analysis.Matrix.Entropy

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Quantum Density Power Divergence

This module formalizes the Quantum Density Power Divergence `S̄_α(ρ ‖ σ)` and its classical
density-power counterpart from Section VI of `arXiv:2604.06908v1`
(`Quantum_relative_alpha_enropy.tex`), verified under standard Lean
axioms:

1. Eigenbasis spectral representation and commuting/diagonal reduction to the single-sum classical
   density power divergence (`classicalDensityPowerDiv`).
2. Pointwise Bregman power kernel `bregmanPowerKernel`, non-negativity, and exact equality
   characterization (`= 0 ↔ ρ = σ`) for all positive semidefinite matrices and for classical
   nonnegative weight vectors.
3. Unitary conjugation invariance and convexity in the first argument on both the positive
   semidefinite cone and the convex set of density matrices for all `α > 0`, `α ≠ 1`.
4. Explicit counterexamples demonstrating failure of tensor-product additivity, failure of joint
   convexity, violation of the data-processing inequality, and failure of positive scalar
   multiplication invariance, together with failure of classical `f`-divergence membership.
5. Convergence as `α → 1` (`α ≠ 1`) to Umegaki's quantum relative entropy (`Matrix.relativeEntropy`)
   and to the discrete Kullback–Leibler divergence (`InformationTheory.discreteKLDiv`).

## Main declarations

- `Papers.arxiv_2604_06908.quantumDensityPowerDivReal_eq_spectral_sum`,
  `Papers.arxiv_2604_06908.IsSpectralDecomp.quantumDensityPowerDivReal_eq_classical`,
  `Papers.arxiv_2604_06908.quantumDensityPowerDivReal_diagonal`.
- `Papers.arxiv_2604_06908.bregmanPowerKernel`,
  `Papers.arxiv_2604_06908.bregmanPowerKernel_nonneg`,
  `Papers.arxiv_2604_06908.bregmanPowerKernel_eq_zero_iff`,
  `Papers.arxiv_2604_06908.classicalDensityPowerDiv_nonneg`,
  `Papers.arxiv_2604_06908.classicalDensityPowerDiv_eq_zero_iff`,
  `Papers.arxiv_2604_06908.PosSemidef.quantumDensityPowerDivReal_nonneg`,
  `Papers.arxiv_2604_06908.PosSemidef.quantumDensityPowerDivReal_eq_zero_iff`,
  `Papers.arxiv_2604_06908.PosSemidef.quantumDensityPowerDiv_nonneg`,
  `Papers.arxiv_2604_06908.PosSemidef.quantumDensityPowerDiv_eq_zero_iff`.
- `Papers.arxiv_2604_06908.PosSemidef.quantumDensityPowerDivReal_unitary_conj`,
  `Papers.arxiv_2604_06908.PosSemidef.quantumDensityPowerDiv_unitary_conj`,
  `Papers.arxiv_2604_06908.PosSemidef.convexOn_quantumDensityPowerDivReal_firstArg`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.convexOn_quantumDensityPowerDivReal_firstArg`.
- `Papers.arxiv_2604_06908.exists_quantumDensityPowerDiv_not_additive`,
  `Papers.arxiv_2604_06908.exists_quantumDensityPowerDiv_not_jointlyConvex`,
  `Papers.arxiv_2604_06908.exists_quantumDensityPowerDiv_violates_dpi`,
  `Papers.arxiv_2604_06908.exists_quantumDensityPowerDiv_not_smul_invariant`,
  `Papers.arxiv_2604_06908.exists_classicalDensityPowerDivDoubleSum_neg`,
  `Papers.arxiv_2604_06908.exists_classicalDensityPowerDiv_not_classicalFDiv`.
- `Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumDensityPowerDivReal_nhdsNE_one`,
  `Papers.arxiv_2604_06908.IsDensityMatrix.tendsto_quantumDensityPowerDiv_nhdsNE_one`,
  `Papers.arxiv_2604_06908.tendsto_classicalDensityPowerDiv_nhdsNE_one`.

## Source correspondence

`Quantum_relative_alpha_enropy.tex`, Section VI
(`\label{6sec:QuantumDPD}`, lines 1466–1524):
- Equation `(QDPD2)` (lines 1487–1498): `quantumDensityPowerDivReal_eq_spectral_sum`,
  `IsSpectralDecomp.quantumDensityPowerDivReal_eq_classical`,
  `quantumDensityPowerDivReal_diagonal`.
- Non-negativity and equality iff `ρ = σ` (lines 1500–1504): `bregmanPowerKernel`,
  `bregmanPowerKernel_nonneg`, `bregmanPowerKernel_eq_zero_iff`,
  `PosSemidef.quantumDensityPowerDivReal_nonneg`,
  `PosSemidef.quantumDensityPowerDivReal_eq_zero_iff`,
  `PosSemidef.quantumDensityPowerDiv_nonneg`,
  `PosSemidef.quantumDensityPowerDiv_eq_zero_iff`, `classicalDensityPowerDiv_nonneg`,
  `classicalDensityPowerDiv_eq_zero_iff`.
- Unitary invariance and first-argument convexity (lines 1502–1504):
  `PosSemidef.quantumDensityPowerDivReal_unitary_conj`,
  `PosSemidef.quantumDensityPowerDiv_unitary_conj`,
  `PosSemidef.convexOn_quantumDensityPowerDivReal_firstArg`,
  `IsDensityMatrix.convexOn_quantumDensityPowerDivReal_firstArg`.
- Structural non-properties (lines 1502–1505 and line 1515):
  `exists_quantumDensityPowerDiv_not_additive`,
  `exists_quantumDensityPowerDiv_not_jointlyConvex`,
  `exists_quantumDensityPowerDiv_violates_dpi`,
  `exists_quantumDensityPowerDiv_not_smul_invariant`,
  `exists_classicalDensityPowerDiv_not_classicalFDiv`.
- Limits as `α → 1` (lines 1517–1522):
  `IsDensityMatrix.tendsto_quantumDensityPowerDivReal_nhdsNE_one`,
  `IsDensityMatrix.tendsto_quantumDensityPowerDiv_nhdsNE_one`,
  `tendsto_classicalDensityPowerDiv_nhdsNE_one`.

## Formalization Notes

In `arXiv:2604.06908v1`, Section VI (lines 1508–1513), the displayed classical density power
divergence writes a double sum `\sum_{i,j=1}^n p_i q_j^{\alpha-1}` in place of the single sum
`\sum_{i=1}^n p_i q_i^{\alpha-1}`. With the double sum, `classicalDensityPowerDivDoubleSum`
evaluates to `-1 < 0` on the uniform binary distribution `p = q = (1/2, 1/2)` at `α = 2`
(`exists_classicalDensityPowerDivDoubleSum_neg`), whereas the standard single-sum density power
divergence `classicalDensityPowerDiv` is nonnegative and vanishes iff `p = q`.
-/

public section

namespace Papers.arxiv_2604_06908

open Matrix Filter Topology
open scoped InnerProductSpace MatrixOrder ComplexOrder Kronecker

/-! ### Spectral Representation and Classical Reduction -/

section SpectralAndClassical

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Spectral representation of `quantumDensityPowerDivReal` for arbitrary spectral decompositions
`IsSpectralDecomp ρ p x` and `IsSpectralDecomp σ q y`. -/
theorem quantumDensityPowerDivReal_eq_spectral_sum
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y) (α : ℝ) :
    quantumDensityPowerDivReal α ρ σ =
      α / (1 - α) * (∑ i, ∑ j, p i * q j ^ (α - 1) * ‖⟪x i, y j⟫_𝕜‖ ^ 2) -
        1 / (1 - α) * (∑ i, p i ^ α) + ∑ j, q j ^ α := by
  rw [quantumDensityPowerDivReal_def, re_trace_mul_rpow_sub_one_of_isSpectralDecomp hx hy α,
    hx.re_trace_rpow_eq_sum α, hy.re_trace_rpow_eq_sum α]

/-- When `ρ` and `σ` share an orthonormal eigenbasis `x`, `quantumDensityPowerDivReal α ρ σ`
reduces to the single-sum classical density power divergence `classicalDensityPowerDiv α p q`. -/
theorem IsSpectralDecomp.quantumDensityPowerDivReal_eq_classical
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q x) (α : ℝ) :
    quantumDensityPowerDivReal α ρ σ = classicalDensityPowerDiv α p q := by
  rw [quantumDensityPowerDivReal_eq_spectral_sum hx hy α, classicalDensityPowerDiv_def]
  have hsum : (∑ i, ∑ j, p i * q j ^ (α - 1) * ‖⟪x i, x j⟫_𝕜‖ ^ 2) =
      ∑ i, p i * q i ^ (α - 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : ∀ j, ‖⟪x i, x j⟫_𝕜‖ ^ 2 = if i = j then (1 : ℝ) else 0 := fun j ↦ by
      rw [orthonormal_iff_ite.mp x.orthonormal i j]
      split_ifs <;> simp
    simp_rw [hinner, mul_ite, mul_one, mul_zero]
    simp
  rw [hsum]

/-- A diagonal matrix with nonnegative real entries admits an `IsSpectralDecomp` on the standard
basis `EuclideanSpace.basisFun n 𝕜`. -/
theorem isSpectralDecomp_diagonal {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsSpectralDecomp (diagonal fun i ↦ (d i : 𝕜)) d (EuclideanSpace.basisFun n 𝕜) := by
  refine ⟨hd, fun j ↦ ?_⟩
  apply WithLp.ofLp_injective 2
  ext i
  rw [toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_diagonal,
    EuclideanSpace.basisFun_apply, WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single,
    Pi.single_apply, smul_eq_mul]
  by_cases h : i = j <;> simp [h]

/-- For diagonal matrices with nonnegative real eigenvalues `p` and `q`,
`quantumDensityPowerDivReal` equals `classicalDensityPowerDiv α p q`. -/
theorem quantumDensityPowerDivReal_diagonal {p q : n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (α : ℝ) :
    quantumDensityPowerDivReal α (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) =
      classicalDensityPowerDiv α p q :=
  (isSpectralDecomp_diagonal hp).quantumDensityPowerDivReal_eq_classical
    (isSpectralDecomp_diagonal hq) α

private lemma ker_mulVecLin_diagonal_le_iff {p q : n → ℝ} :
    LinearMap.ker (diagonal fun i ↦ (q i : 𝕜)).mulVecLin ≤
      LinearMap.ker (diagonal fun i ↦ (p i : 𝕜)).mulVecLin ↔
      ∀ i, q i = 0 → p i = 0 := by
  constructor
  · intro hker i hqi
    have hmem : Pi.single i (1 : 𝕜) ∈
        LinearMap.ker (diagonal fun j ↦ (q j : 𝕜)).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext j
      rw [mulVec_diagonal]
      by_cases hij : j = i
      · subst hij; simp [hqi]
      · simp [hij]
    have hpv := LinearMap.mem_ker.mp (hker hmem)
    rw [mulVecLin_apply] at hpv
    have hpi := congrFun hpv i
    simpa [mulVec_diagonal] using hpi
  · intro hsupp v hv
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    ext i
    have hqvi : (q i : 𝕜) * v i = 0 := by
      simpa [mulVec_diagonal] using congrFun hv i
    rw [mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.mp hqvi with hq0 | hvi0
    · rw [hsupp i (RCLike.ofReal_eq_zero.mp hq0), RCLike.ofReal_zero, zero_mul]
    · rw [hvi0, mul_zero]

/-- For diagonal matrices with nonnegative real eigenvalues `p` and `q`, if
`∀ i, q i = 0 → p i = 0`, then `quantumDensityPowerDiv` coerces `classicalDensityPowerDiv α p q`. -/
theorem quantumDensityPowerDiv_diagonal_of_supp_le {p q : n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hsupp : ∀ i, q i = 0 → p i = 0) (α : ℝ) :
    quantumDensityPowerDiv α (diagonal fun i ↦ (p i : 𝕜)) (diagonal fun i ↦ (q i : 𝕜)) =
      (classicalDensityPowerDiv α p q : EReal) := by
  rw [quantumDensityPowerDiv_of_ker_le (ker_mulVecLin_diagonal_le_iff.mpr hsupp),
    quantumDensityPowerDivReal_diagonal hp hq α]

end SpectralAndClassical

/-! ### Bregman Power Kernel, Non-Negativity, and Equality Characterization -/

section NonNegativity

/-- Pointwise Bregman power divergence kernel
`α / (1 - α) * x * y ^ (α - 1) - 1 / (1 - α) * x ^ α + y ^ α`. -/
noncomputable def bregmanPowerKernel (α x y : ℝ) : ℝ :=
  α / (1 - α) * x * y ^ (α - 1) - 1 / (1 - α) * x ^ α + y ^ α

/-- Definitional expansion of `bregmanPowerKernel`. -/
theorem bregmanPowerKernel_def (α x y : ℝ) :
    bregmanPowerKernel α x y =
      α / (1 - α) * x * y ^ (α - 1) - 1 / (1 - α) * x ^ α + y ^ α := by
  rfl

private lemma bregmanPowerKernel_factor {α x y : ℝ} (hα1 : α ≠ 1) (hx : 0 ≤ x) (hy : 0 < y) :
    bregmanPowerKernel α x y =
      y ^ α / (α - 1) * ((x / y) ^ α - α * (x / y) + (α - 1)) := by
  have hαsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have h1sub : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hy_ne : y ≠ 0 := hy.ne'
  have hyα : y ^ α ≠ 0 := (Real.rpow_pos_of_pos hy α).ne'
  have hy1 : y ^ (α - 1) = y ^ α / y := by
    rw [sub_eq_add_neg, Real.rpow_add hy, Real.rpow_neg_one, div_eq_mul_inv]
  have hxyα : (x / y) ^ α = x ^ α / y ^ α := by
    rw [div_eq_mul_inv, Real.mul_rpow hx (inv_nonneg.mpr hy.le),
      Real.inv_rpow hy.le, div_eq_mul_inv]
  rw [bregmanPowerKernel_def, hy1, hxyα]
  field_simp [hαsub, h1sub, hy_ne, hyα]
  ring

private lemma rpow_eq_one_iff_of_pos_exp {t α : ℝ} (ht : 0 ≤ t) (hα : 0 < α) :
    t ^ α = 1 ↔ t = 1 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases ht.eq_or_lt with rfl | ht_pos
      · rw [Real.zero_rpow hα.ne'] at h; norm_num at h
      · exact (Real.rpow_lt_one ht hlt hα).ne h
    · exact (Real.one_lt_rpow hgt hα).ne' h
  · intro h; subst h; simp

/-- Non-negativity of the pointwise Bregman power kernel `bregmanPowerKernel α x y` for
`0 < α`, `α ≠ 1`, `0 ≤ x`, `0 ≤ y`, and `α < 1 → y = 0 → x = 0`. -/
theorem bregmanPowerKernel_nonneg {α x y : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : α < 1 → y = 0 → x = 0) :
    0 ≤ bregmanPowerKernel α x y := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
    · rw [hxy hαlt rfl, bregmanPowerKernel_def, Real.zero_rpow hα.ne']
      simp
    · have hα_sub : 0 < α - 1 := sub_pos.mpr hαgt
      rw [bregmanPowerKernel_def, Real.zero_rpow hα_sub.ne', Real.zero_rpow hα.ne']
      simp only [mul_zero, zero_sub, add_zero]
      have hrewrite : -(1 / (1 - α) * x ^ α) = 1 / (α - 1) * x ^ α := by
        have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
        have hαsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
        field_simp [h1α, hαsub]
        ring
      rw [hrewrite]
      exact mul_nonneg (div_nonneg zero_le_one hα_sub.le) (Real.rpow_nonneg hx α)
  · have ht : 0 ≤ x / y := div_nonneg hx hy_pos.le
    have hyα : 0 < y ^ α := Real.rpow_pos_of_pos hy_pos α
    rw [bregmanPowerKernel_factor hα1 hx hy_pos]
    rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
    · have hw2 : 0 ≤ 1 - α := (sub_pos.mpr hαlt).le
      have hmean := Real.geom_mean_le_arith_mean2_weighted hα.le hw2 ht zero_le_one (by ring)
      simp only [Real.one_rpow, mul_one] at hmean
      have hnum : (x / y) ^ α - α * (x / y) + (α - 1) ≤ 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos hyα.le (sub_neg.mpr hαlt).le) hnum
    · have hw1 : 0 ≤ 1 / α := (one_div_pos.mpr hα).le
      have hw2 : 0 ≤ 1 - 1 / α := by
        rw [sub_nonneg, one_div]
        exact inv_le_one_of_one_le₀ hαgt.le
      have hmean := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (Real.rpow_nonneg ht α)
        zero_le_one (by ring)
      have hpow : ((x / y) ^ α) ^ (1 / α) = x / y := by
        rw [← Real.rpow_mul ht, mul_one_div_cancel hα.ne', Real.rpow_one]
      simp only [hpow, Real.one_rpow, mul_one] at hmean
      have hmul := mul_le_mul_of_nonneg_left hmean hα.le
      have hmul_rhs : α * (1 / α * (x / y) ^ α + (1 - 1 / α)) = (x / y) ^ α + (α - 1) := by
        field_simp [hα.ne']
      rw [hmul_rhs] at hmul
      have hnum : 0 ≤ (x / y) ^ α - α * (x / y) + (α - 1) := by linarith
      exact mul_nonneg (div_nonneg hyα.le (sub_pos.mpr hαgt).le) hnum

/-- Equality characterization for `bregmanPowerKernel`: under `0 < α`, `α ≠ 1`, `0 ≤ x`,
`0 ≤ y`, and `α < 1 → y = 0 → x = 0`, `bregmanPowerKernel α x y = 0` iff `x = y`. -/
theorem bregmanPowerKernel_eq_zero_iff {α x y : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hxy : α < 1 → y = 0 → x = 0) :
    bregmanPowerKernel α x y = 0 ↔ x = y := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by
    subst h
    rcases hx.eq_or_lt with rfl | hx_pos
    · rw [bregmanPowerKernel_def, Real.zero_rpow hα.ne']; simp
    · rw [bregmanPowerKernel_factor hα1 hx hx_pos, div_self hx_pos.ne', Real.one_rpow]
      simp⟩
  rcases hy.eq_or_lt with rfl | hy_pos
  · rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
    · exact hxy hαlt rfl
    · have hα_sub : 0 < α - 1 := sub_pos.mpr hαgt
      rw [bregmanPowerKernel_def, Real.zero_rpow hα_sub.ne', Real.zero_rpow hα.ne'] at heq
      simp only [mul_zero, zero_sub, add_zero] at heq
      have hrewrite : -(1 / (1 - α) * x ^ α) = 1 / (α - 1) * x ^ α := by
        have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
        have hαsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
        field_simp [h1α, hαsub]
        ring
      rw [hrewrite, mul_eq_zero, one_div, inv_eq_zero,
        or_iff_right hα_sub.ne'] at heq
      exact (Real.rpow_eq_zero hx hα.ne').mp heq
  · have ht : 0 ≤ x / y := div_nonneg hx hy_pos.le
    have hyα_ne : (y ^ α) ≠ 0 := (Real.rpow_pos_of_pos hy_pos α).ne'
    have hαsub_ne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    rw [bregmanPowerKernel_factor hα1 hx hy_pos, mul_eq_zero,
      div_eq_zero_iff, or_iff_right (by simp [hyα_ne, hαsub_ne])] at heq
    have ht1 : x / y = 1 := by
      rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
      · have hw2 : 0 < 1 - α := sub_pos.mpr hαlt
        have heq_mean : (x / y) ^ α * (1 : ℝ) ^ (1 - α) = α * (x / y) + (1 - α) * 1 := by
          simp only [Real.one_rpow, mul_one]
          linarith
        exact (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hα hw2 ht zero_le_one
          (by ring)).mp heq_mean
      · have hw1 : 0 < 1 / α := one_div_pos.mpr hα
        have hw2 : 0 < 1 - 1 / α := by
          rw [sub_pos, one_div]
          exact inv_lt_one_of_one_lt₀ hαgt
        have hpow : ((x / y) ^ α) ^ (1 / α) = x / y := by
          rw [← Real.rpow_mul ht, mul_one_div_cancel hα.ne', Real.rpow_one]
        have hsub : (x / y) ^ α + (α - 1) = α * (x / y) := by linarith
        have hlin : x / y = 1 / α * (x / y) ^ α + (1 - 1 / α) := by
          calc x / y = α⁻¹ * (α * (x / y)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
            _ = α⁻¹ * ((x / y) ^ α + (α - 1)) := by rw [hsub]
            _ = 1 / α * (x / y) ^ α + (1 - 1 / α) := by
                rw [one_div, mul_add, mul_sub, mul_one, inv_mul_cancel₀ hα.ne']
        have heq_mean :
            ((x / y) ^ α) ^ (1 / α) * (1 : ℝ) ^ (1 - 1 / α) =
              1 / α * (x / y) ^ α + (1 - 1 / α) * 1 := by
          simpa only [hpow, Real.one_rpow, mul_one] using hlin
        have hpow1 := (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2
          (Real.rpow_nonneg ht α) zero_le_one (by ring)).mp heq_mean
        exact (rpow_eq_one_iff_of_pos_exp ht hα).mp hpow1
    exact (div_eq_one_iff_eq hy_pos.ne').mp ht1

/-- Rewrite of `classicalDensityPowerDiv` as a sum of pointwise Bregman power kernels. -/
theorem classicalDensityPowerDiv_eq_sum_bregmanPowerKernel {X : Type*} [Fintype X]
    (α : ℝ) (p q : X → ℝ) :
    classicalDensityPowerDiv α p q = ∑ x, bregmanPowerKernel α (p x) (q x) := by
  rw [classicalDensityPowerDiv_def]
  simp_rw [bregmanPowerKernel_def, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

/-- Non-negativity of the single-sum classical density power divergence for `0 < α`, `α ≠ 1`,
nonnegative `p, q`, and support domination `∀ x, q x = 0 → p x = 0`. -/
theorem classicalDensityPowerDiv_nonneg {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, q x = 0 → p x = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    0 ≤ classicalDensityPowerDiv α p q := by
  rw [classicalDensityPowerDiv_eq_sum_bregmanPowerKernel]
  exact Finset.sum_nonneg fun x _ ↦
    bregmanPowerKernel_nonneg hα hα1 (hp x) (hq x) (fun _ hqx ↦ hsupp x hqx)

/-- Equality characterization for the single-sum classical density power divergence:
`classicalDensityPowerDiv α p q = 0 ↔ p = q`. -/
theorem classicalDensityPowerDiv_eq_zero_iff {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, q x = 0 → p x = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    classicalDensityPowerDiv α p q = 0 ↔ p = q := by
  rw [classicalDensityPowerDiv_eq_sum_bregmanPowerKernel,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      bregmanPowerKernel_nonneg hα hα1 (hp x) (hq x) (fun _ hqx ↦ hsupp x hqx)]
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ ?_⟩
  · exact (bregmanPowerKernel_eq_zero_iff hα hα1 (hp x) (hq x)
      (fun _ hqx ↦ hsupp x hqx)).mp (h x (Finset.mem_univ x))
  · subst h
    intro x _
    exact (bregmanPowerKernel_eq_zero_iff hα hα1 (hp x) (hq x)
      (fun _ hqx ↦ hsupp x hqx)).mpr rfl

section QuantumNonNeg

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Spectral Bregman-kernel sum representation of `quantumDensityPowerDivReal`: under
`IsSpectralDecomp ρ p x` and `IsSpectralDecomp σ q y`,
`quantumDensityPowerDivReal α ρ σ = ∑ i, ∑ j, ‖⟪x i, y j⟫‖² * bregmanPowerKernel α (p i) (q j)`. -/
theorem quantumDensityPowerDivReal_eq_sum_bregmanPowerKernel
    {ρ σ : Matrix n n 𝕜} {p q : n → ℝ}
    {x y : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)}
    (hx : IsSpectralDecomp ρ p x) (hy : IsSpectralDecomp σ q y) (α : ℝ) :
    quantumDensityPowerDivReal α ρ σ =
      ∑ i, ∑ j, ‖⟪x i, y j⟫_𝕜‖ ^ 2 * bregmanPowerKernel α (p i) (q j) := by
  rw [quantumDensityPowerDivReal_eq_spectral_sum hx hy α]
  have hp_sum : ∑ i, p i ^ α = ∑ i, ∑ j, ‖⟪x i, y j⟫_𝕜‖ ^ 2 * p i ^ α := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ∑ j, ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 1 := by
      simpa only [overlapMatrix_apply] using sum_overlapMatrix_right x y i
    rw [← Finset.sum_mul, hrow, one_mul]
  have hq_sum : ∑ j, q j ^ α = ∑ i, ∑ j, ‖⟪x i, y j⟫_𝕜‖ ^ 2 * q j ^ α := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : ∑ i, ‖⟪x i, y j⟫_𝕜‖ ^ 2 = 1 := by
      simpa only [overlapMatrix_apply] using sum_overlapMatrix_left x y j
    rw [← Finset.sum_mul, hcol, one_mul]
  rw [hp_sum, hq_sum]
  simp_rw [bregmanPowerKernel_def, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Non-negativity of `quantumDensityPowerDivReal` for positive semidefinite matrices `ρ` and `σ`
satisfying `ker σ ≤ ker ρ`, for all `α > 0`, `α ≠ 1`. -/
theorem PosSemidef.quantumDensityPowerDivReal_nonneg {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    0 ≤ quantumDensityPowerDivReal α ρ σ := by
  have hx := PosSemidef.isSpectralDecomp hρ
  have hy := PosSemidef.isSpectralDecomp hσ
  rw [quantumDensityPowerDivReal_eq_sum_bregmanPowerKernel hx hy α]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hij : ⟪hρ.isHermitian.eigenvectorBasis i, hσ.isHermitian.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  · refine mul_nonneg (sq_nonneg _) (bregmanPowerKernel_nonneg hα hα1
      (hρ.eigenvalues_nonneg i) (hσ.eigenvalues_nonneg j) fun _ hqj ↦
      eigenval_eq_zero_of_ker_le_of_inner_ne_zero hx hy hker hij hqj)

/-- Equality characterization of `quantumDensityPowerDivReal`: for positive semidefinite matrices
`ρ` and `σ` satisfying `ker σ ≤ ker ρ`, and `α > 0`, `α ≠ 1`,
`quantumDensityPowerDivReal α ρ σ = 0 ↔ ρ = σ`. -/
theorem PosSemidef.quantumDensityPowerDivReal_eq_zero_iff {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    quantumDensityPowerDivReal α ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by
    subst h
    have hx := PosSemidef.isSpectralDecomp hρ
    rw [hx.quantumDensityPowerDivReal_eq_classical hx α]
    exact (classicalDensityPowerDiv_eq_zero_iff hρ.eigenvalues_nonneg hρ.eigenvalues_nonneg
      (fun _ h ↦ h) hα hα1).mpr rfl⟩
  have hρH : ρ.IsHermitian := hρ.isHermitian
  have hσH : σ.IsHermitian := hσ.isHermitian
  have hx := PosSemidef.isSpectralDecomp hρ
  have hy := PosSemidef.isSpectralDecomp hσ
  rw [quantumDensityPowerDivReal_eq_sum_bregmanPowerKernel hx hy α] at heq
  have hterm_nn : ∀ i j : n,
      0 ≤ ‖⟪hρH.eigenvectorBasis i, hσH.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
        bregmanPowerKernel α (hρH.eigenvalues i) (hσH.eigenvalues j) := fun i j ↦ by
    by_cases hij : ⟪hρH.eigenvectorBasis i, hσH.eigenvectorBasis j⟫_𝕜 = 0
    · simp [hij]
    · exact mul_nonneg (sq_nonneg _) (bregmanPowerKernel_nonneg hα hα1
        (hρ.eigenvalues_nonneg i) (hσ.eigenvalues_nonneg j) fun _ hqj ↦
        eigenval_eq_zero_of_ker_le_of_inner_ne_zero hx hy hker hij hqj)
  have hterm_zero : ∀ i j : n,
      ‖⟪hρH.eigenvectorBasis i, hσH.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
        bregmanPowerKernel α (hρH.eigenvalues i) (hσH.eigenvalues j) = 0 := fun i j ↦ by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ hterm_nn i' j').mp heq i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nn i j').mp hrow j
      (Finset.mem_univ j)
  have heig_overlap : ∀ i j : n,
      (hρH.eigenvalues i : 𝕜) * ⟪hρH.eigenvectorBasis i, hσH.eigenvectorBasis j⟫_𝕜 =
        (hσH.eigenvalues j : 𝕜) * ⟪hρH.eigenvectorBasis i, hσH.eigenvectorBasis j⟫_𝕜 := by
    intro i j
    by_cases hij : ⟪hρH.eigenvectorBasis i, hσH.eigenvectorBasis j⟫_𝕜 = 0
    · simp [hij]
    · have hw_ne : ‖⟪hρH.eigenvectorBasis i, hσH.eigenvectorBasis j⟫_𝕜‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hij)
      have hbreg := (mul_eq_zero.mp (hterm_zero i j)).resolve_left hw_ne
      have heq_eig := (bregmanPowerKernel_eq_zero_iff hα hα1 (hρ.eigenvalues_nonneg i)
        (hσ.eigenvalues_nonneg j) fun _ hqj ↦
        eigenval_eq_zero_of_ker_le_of_inner_ne_zero hx hy hker hij hqj).mp hbreg
      rw [heq_eig]
  have hlin : ρ.toEuclideanLin = σ.toEuclideanLin :=
    hσH.eigenvectorBasis.toBasis.ext fun j ↦
      hρH.eigenvectorBasis.repr.injective <| PiLp.ext fun i ↦ by
        rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
          OrthonormalBasis.coe_toBasis,
          ← (isSymmetric_toEuclideanLin_iff.mpr hx.isHermitian) (hρH.eigenvectorBasis i)
            (hσH.eigenvectorBasis j),
          hx.toEuclideanLin_apply, hy.toEuclideanLin_apply,
          inner_smul_left, inner_smul_right, RCLike.conj_ofReal, heig_overlap i j]
  exact Matrix.toEuclideanLin.injective hlin

/-- Unconditional non-negativity of `quantumDensityPowerDiv` for all positive semidefinite
matrices `ρ` and `σ` and all `α > 0`, `α ≠ 1`. -/
theorem PosSemidef.quantumDensityPowerDiv_nonneg {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    0 ≤ quantumDensityPowerDiv α ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [quantumDensityPowerDiv_of_ker_le hker, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact PosSemidef.quantumDensityPowerDivReal_nonneg hρ hσ hker hα hα1
  · rw [quantumDensityPowerDiv_of_not_ker_le hker]
    exact le_top

/-- Unconditional equality characterization of `quantumDensityPowerDiv` for all positive
semidefinite matrices `ρ` and `σ` and all `α > 0`, `α ≠ 1`:
`quantumDensityPowerDiv α ρ σ = 0 ↔ ρ = σ`. -/
theorem PosSemidef.quantumDensityPowerDiv_eq_zero_iff {ρ σ : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    quantumDensityPowerDiv α ρ σ = 0 ↔ ρ = σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [quantumDensityPowerDiv_of_ker_le hker, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    exact PosSemidef.quantumDensityPowerDivReal_eq_zero_iff hρ hσ hker hα hα1
  · rw [quantumDensityPowerDiv_of_not_ker_le hker]
    refine ⟨fun h ↦ absurd h EReal.top_ne_zero, fun h ↦ ?_⟩
    subst h
    exact absurd le_rfl hker

end QuantumNonNeg

end NonNegativity

/-! ### Unitary Invariance and Convexity in the First Argument -/

section UnitaryAndConvexity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma ker_conj_unitary_le_iff {ρ σ U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) :
    LinearMap.ker (U * σ * Uᴴ).mulVecLin ≤ LinearMap.ker (U * ρ * Uᴴ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hmem : ∀ (A : Matrix n n 𝕜) (v : n → 𝕜),
      v ∈ LinearMap.ker (U * A * Uᴴ).mulVecLin ↔ Uᴴ *ᵥ v ∈ LinearMap.ker A.mulVecLin := by
    intro A v
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have h1 := congrArg (Uᴴ *ᵥ ·) hv
      simpa only [mulVec_zero, mulVec_mulVec, ← Matrix.mul_assoc, hUU', Matrix.one_mul] using h1
    · calc (U * A * Uᴴ) *ᵥ v = U *ᵥ (A *ᵥ (Uᴴ *ᵥ v)) := by
            simp only [Matrix.mul_assoc, mulVec_mulVec]
        _ = 0 := by rw [hv, mulVec_zero]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ (hmem ρ v).mpr (h ((hmem σ v).mp hv))⟩
  have hv' : U *ᵥ v ∈ LinearMap.ker (U * σ * Uᴴ).mulVecLin := by
    rw [hmem, mulVec_mulVec, hUU', one_mulVec]; exact hv
  have hρv := (hmem ρ (U *ᵥ v)).mp (h hv')
  rwa [mulVec_mulVec, hUU', one_mulVec] at hρv

/-- Unitary conjugation invariance of `quantumDensityPowerDivReal` on positive semidefinite
matrices. -/
theorem PosSemidef.quantumDensityPowerDivReal_unitary_conj {ρ σ U : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) (α : ℝ) :
    quantumDensityPowerDivReal α (U * ρ * Uᴴ) (U * σ * Uᴴ) =
      quantumDensityPowerDivReal α ρ σ := by
  have hUU' : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hprod : (U * ρ * Uᴴ) * (U * σ * Uᴴ) ^ (α - 1) = U * (ρ * σ ^ (α - 1)) * Uᴴ := by
    rw [hσ.rpow_unitary_conj hU (α - 1)]
    calc (U * ρ * Uᴴ) * (U * σ ^ (α - 1) * Uᴴ)
        = U * ρ * (Uᴴ * U) * σ ^ (α - 1) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (ρ * σ ^ (α - 1)) * Uᴴ := by
        rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [quantumDensityPowerDivReal_def, quantumDensityPowerDivReal_def, hprod,
    hρ.rpow_unitary_conj hU α, hσ.rpow_unitary_conj hU α,
    trace_conj_of_conjTranspose_mul_self hUU', trace_conj_of_conjTranspose_mul_self hUU',
    trace_conj_of_conjTranspose_mul_self hUU']

/-- Unitary conjugation invariance of the extended-real `quantumDensityPowerDiv` on positive
semidefinite matrices. -/
theorem PosSemidef.quantumDensityPowerDiv_unitary_conj {ρ σ U : Matrix n n 𝕜}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hU : U ∈ unitaryGroup n 𝕜) (α : ℝ) :
    quantumDensityPowerDiv α (U * ρ * Uᴴ) (U * σ * Uᴴ) = quantumDensityPowerDiv α ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hker' : LinearMap.ker (U * σ * Uᴴ).mulVecLin ≤ LinearMap.ker (U * ρ * Uᴴ).mulVecLin :=
      (ker_conj_unitary_le_iff hU).mpr hker
    rw [quantumDensityPowerDiv_of_ker_le hker', quantumDensityPowerDiv_of_ker_le hker,
      PosSemidef.quantumDensityPowerDivReal_unitary_conj hρ hσ hU α]
  · have hker' :
        ¬LinearMap.ker (U * σ * Uᴴ).mulVecLin ≤ LinearMap.ker (U * ρ * Uᴴ).mulVecLin := by
      rwa [ker_conj_unitary_le_iff hU]
    rw [quantumDensityPowerDiv_of_not_ker_le hker', quantumDensityPowerDiv_of_not_ker_le hker]

/-- Convexity of `ρ ↦ quantumDensityPowerDivReal α ρ σ` on the positive semidefinite cone for any
fixed matrix `σ` and `0 < α`, `α ≠ 1`. -/
theorem PosSemidef.convexOn_quantumDensityPowerDivReal_firstArg
    (σ : Matrix n n 𝕜) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    ConvexOn ℝ {ρ : Matrix n n 𝕜 | ρ.PosSemidef}
      (fun ρ ↦ quantumDensityPowerDivReal α ρ σ) := by
  have hconv_psd : Convex ℝ {ρ : Matrix n n 𝕜 | ρ.PosSemidef} :=
    fun ρ hρ τ hτ a b ha hb _ ↦ (hρ.smul ha).add (hτ.smul hb)
  refine ⟨hconv_psd, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hρ₁ hρ₂
  set ρ := a • ρ₁ + b • ρ₂
  have hρ : ρ.PosSemidef := (hρ₁.smul ha).add (hρ₂.smul hb)
  have hlin : α / (1 - α) * RCLike.re (ρ * σ ^ (α - 1)).trace + RCLike.re (σ ^ α).trace =
      a * (α / (1 - α) * RCLike.re (ρ₁ * σ ^ (α - 1)).trace + RCLike.re (σ ^ α).trace) +
        b * (α / (1 - α) * RCLike.re (ρ₂ * σ ^ (α - 1)).trace + RCLike.re (σ ^ α).trace) := by
    simp only [ρ, add_mul, smul_mul_assoc, trace_add, trace_smul, map_add,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
    have hab1 : RCLike.re (σ ^ α).trace = a * RCLike.re (σ ^ α).trace +
        b * RCLike.re (σ ^ α).trace := by
      calc RCLike.re (σ ^ α).trace = (a + b) * RCLike.re (σ ^ α).trace := by rw [hab, one_mul]
        _ = _ := by ring
    linarith
  have htr_rpow : ∀ {A : Matrix n n 𝕜}, A.PosSemidef →
      RCLike.re (A ^ α).trace = RCLike.re (cfc (fun t : ℝ ↦ t ^ α) A).trace := fun hA ↦ by
    rw [CFC.rpow_eq_cfc_real hA.nonneg]
  have hrpow_ineq : -(1 / (1 - α)) * RCLike.re (ρ ^ α).trace ≤
      a * (-(1 / (1 - α)) * RCLike.re (ρ₁ ^ α).trace) +
        b * (-(1 / (1 - α)) * RCLike.re (ρ₂ ^ α).trace) := by
    rw [htr_rpow hρ, htr_rpow hρ₁, htr_rpow hρ₂]
    rcases lt_or_gt_of_ne hα1 with hαlt | hαgt
    · have hconc := PosSemidef.re_trace_cfc_concaveOn (𝕜 := 𝕜) (n := n)
        (Real.concaveOn_rpow hα.le hαlt.le)
      have hineq := hconc.2 hρ₁ hρ₂ ha hb hab
      simp only [smul_eq_mul] at hineq
      have hcoef : 0 ≤ 1 / (1 - α) := div_nonneg zero_le_one (sub_pos.mpr hαlt).le
      nlinarith [mul_le_mul_of_nonneg_left hineq hcoef]
    · have hconv := PosSemidef.re_trace_cfc_convexOn (𝕜 := 𝕜) (n := n)
        (convexOn_rpow hαgt.le)
      have hineq := hconv.2 hρ₁ hρ₂ ha hb hab
      simp only [smul_eq_mul] at hineq
      have hrewrite : -(1 / (1 - α)) = 1 / (α - 1) := by
        have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
        have hαsub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
        field_simp [h1α, hαsub]
        ring
      have hcoef : 0 ≤ 1 / (α - 1) := div_nonneg zero_le_one (sub_pos.mpr hαgt).le
      rw [hrewrite]
      nlinarith [mul_le_mul_of_nonneg_left hineq hcoef]
  dsimp only
  simp only [smul_eq_mul]
  rw [quantumDensityPowerDivReal_def, quantumDensityPowerDivReal_def,
    quantumDensityPowerDivReal_def]
  linarith

/-- Convexity of `ρ ↦ quantumDensityPowerDivReal α ρ σ` on the set of density matrices for any
fixed matrix `σ` and `0 < α`, `α ≠ 1`. -/
theorem IsDensityMatrix.convexOn_quantumDensityPowerDivReal_firstArg
    (σ : Matrix n n 𝕜) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    ConvexOn ℝ {ρ : Matrix n n 𝕜 | ρ.IsDensityMatrix}
      (fun ρ ↦ quantumDensityPowerDivReal α ρ σ) :=
  (PosSemidef.convexOn_quantumDensityPowerDivReal_firstArg σ hα hα1).subset
    (fun _ hρ ↦ hρ.posSemidef) convex_setOf_isDensityMatrix

end UnitaryAndConvexity

/-! ### Structural Counterexamples and Classical Double-Sum Erratum -/

section Counterexamples

private lemma posSemidef_diagonal_ofReal {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagonal fun i ↦ (d i : 𝕜)).PosSemidef :=
  PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simpa using hd i, by simp⟩

private lemma isDensityMatrix_diagonal_ofReal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) (hsum : ∑ i, d i = 1) :
    (diagonal fun i ↦ (d i : 𝕜)).IsDensityMatrix := by
  refine isDensityMatrix_iff.mpr ⟨posSemidef_diagonal_ofReal hd, ?_⟩
  rw [trace_diagonal, ← RCLike.ofReal_sum, hsum, RCLike.ofReal_one]

/-- Failure of tensor-product additivity for `quantumDensityPowerDiv` at `α = 2`:
for `ρ = diag(1, 0)` and `σ = diag(1/2, 1/2)`,
`S̄_2(ρ ⊗ₖ ρ ‖ σ ⊗ₖ σ) = 3/4 ≠ 1 = 2 * S̄_2(ρ ‖ σ)`. -/
theorem exists_quantumDensityPowerDiv_not_additive {𝕜 : Type*} [RCLike 𝕜] :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) 𝕜,
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
        quantumDensityPowerDiv 2 (ρ ⊗ₖ ρ) (σ ⊗ₖ σ) ≠
          quantumDensityPowerDiv 2 ρ σ + quantumDensityPowerDiv 2 ρ σ := by
  let p : Fin 2 → ℝ := ![1, 0]
  let q : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
  let ρ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (p i : 𝕜)
  let σ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (q i : 𝕜)
  have hp : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq : ∀ i, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hρ : ρ.IsDensityMatrix :=
    isDensityMatrix_diagonal_ofReal hp (by simp [p, Fin.sum_univ_two])
  have hσ : σ.IsDensityMatrix :=
    isDensityMatrix_diagonal_ofReal hq (by simp [q, Fin.sum_univ_two]; norm_num)
  have hsupp : ∀ i, q i = 0 → p i = 0 := fun i hi ↦ by
    fin_cases i <;> norm_num [q] at hi
  have hsingle : quantumDensityPowerDiv 2 ρ σ = ((2⁻¹ : ℝ) : EReal) := by
    rw [quantumDensityPowerDiv_diagonal_of_supp_le hp hq hsupp 2, classicalDensityPowerDiv_def]
    norm_num [p, q, Fin.sum_univ_two]
  have hkron_ρ : ρ ⊗ₖ ρ = diagonal fun ij : Fin 2 × Fin 2 ↦ ((p ij.1 * p ij.2 : ℝ) : 𝕜) := by
    rw [diagonal_kronecker_diagonal]
    refine congrArg diagonal (funext fun ij ↦ ?_)
    rw [RCLike.ofReal_mul]
  have hkron_σ : σ ⊗ₖ σ = diagonal fun ij : Fin 2 × Fin 2 ↦ ((q ij.1 * q ij.2 : ℝ) : 𝕜) := by
    rw [diagonal_kronecker_diagonal]
    refine congrArg diagonal (funext fun ij ↦ ?_)
    rw [RCLike.ofReal_mul]
  have hpk : ∀ ij : Fin 2 × Fin 2, 0 ≤ p ij.1 * p ij.2 := fun ij ↦
    mul_nonneg (hp ij.1) (hp ij.2)
  have hqk : ∀ ij : Fin 2 × Fin 2, 0 ≤ q ij.1 * q ij.2 := fun ij ↦
    mul_nonneg (hq ij.1) (hq ij.2)
  have hsupp_k : ∀ ij : Fin 2 × Fin 2, q ij.1 * q ij.2 = 0 → p ij.1 * p ij.2 = 0 := by
    rintro ⟨i₁, i₂⟩ hij
    rcases mul_eq_zero.mp hij with h1 | h2
    · exact absurd h1 (by fin_cases i₁ <;> norm_num [q])
    · exact absurd h2 (by fin_cases i₂ <;> norm_num [q])
  have hprod : quantumDensityPowerDiv 2 (ρ ⊗ₖ ρ) (σ ⊗ₖ σ) = ((3 / 4 : ℝ) : EReal) := by
    rw [hkron_ρ, hkron_σ, quantumDensityPowerDiv_diagonal_of_supp_le hpk hqk hsupp_k 2,
      classicalDensityPowerDiv_def]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, p, q]
    norm_num
  refine ⟨ρ, σ, hρ, hσ, ?_⟩
  rw [hprod, hsingle, ← EReal.coe_add]
  norm_num [EReal.coe_eq_coe_iff]

/-- Failure of joint convexity for `quantumDensityPowerDiv` (and `quantumDensityPowerDivReal`)
at `α = 3` on `Fin 3`. -/
theorem exists_quantumDensityPowerDiv_not_jointlyConvex {𝕜 : Type*} [RCLike 𝕜] :
    ∃ ρ₁ ρ₂ σ₁ σ₂ : Matrix (Fin 3) (Fin 3) 𝕜,
      ρ₁.IsDensityMatrix ∧ ρ₂.IsDensityMatrix ∧ σ₁.IsDensityMatrix ∧ σ₂.IsDensityMatrix ∧
        (2⁻¹ : EReal) * quantumDensityPowerDiv 3 ρ₁ σ₁ +
            (2⁻¹ : EReal) * quantumDensityPowerDiv 3 ρ₂ σ₂ <
          quantumDensityPowerDiv 3 ((2⁻¹ : ℝ) • ρ₁ + (2⁻¹ : ℝ) • ρ₂)
            ((2⁻¹ : ℝ) • σ₁ + (2⁻¹ : ℝ) • σ₂) ∧
        ¬ ConvexOn ℝ
          ({ρ : Matrix (Fin 3) (Fin 3) 𝕜 | ρ.IsDensityMatrix} ×ˢ
            {σ : Matrix (Fin 3) (Fin 3) 𝕜 | σ.IsDensityMatrix})
          (fun p ↦ quantumDensityPowerDivReal 3 p.1 p.2) := by
  let pv : Fin 3 → ℝ := ![9 / 20, 9 / 20, 1 / 10]
  let q₁v : Fin 3 → ℝ := ![1 / 20, 3 / 20, 4 / 5]
  let q₂v : Fin 3 → ℝ := ![3 / 20, 1 / 20, 4 / 5]
  let qmv : Fin 3 → ℝ := ![1 / 10, 1 / 10, 4 / 5]
  let ρ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal fun i ↦ (pv i : 𝕜)
  let σ₁ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal fun i ↦ (q₁v i : 𝕜)
  let σ₂ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal fun i ↦ (q₂v i : 𝕜)
  let σm : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal fun i ↦ (qmv i : 𝕜)
  have hpv : ∀ i, 0 ≤ pv i := fun i ↦ by fin_cases i <;> norm_num [pv]
  have hq₁v : ∀ i, 0 ≤ q₁v i := fun i ↦ by fin_cases i <;> norm_num [q₁v]
  have hq₂v : ∀ i, 0 ≤ q₂v i := fun i ↦ by fin_cases i <;> norm_num [q₂v]
  have hqmv : ∀ i, 0 ≤ qmv i := fun i ↦ by fin_cases i <;> norm_num [qmv]
  have hρ : ρ.IsDensityMatrix :=
    isDensityMatrix_diagonal_ofReal hpv (by simp [pv, Fin.sum_univ_three]; norm_num)
  have hσ₁ : σ₁.IsDensityMatrix :=
    isDensityMatrix_diagonal_ofReal hq₁v (by simp [q₁v, Fin.sum_univ_three]; norm_num)
  have hσ₂ : σ₂.IsDensityMatrix :=
    isDensityMatrix_diagonal_ofReal hq₂v (by simp [q₂v, Fin.sum_univ_three]; norm_num)
  have hmid_ρ : (2⁻¹ : ℝ) • ρ + (2⁻¹ : ℝ) • ρ = ρ := by
    rw [← add_smul]
    norm_num
  have hmid_σ : (2⁻¹ : ℝ) • σ₁ + (2⁻¹ : ℝ) • σ₂ = σm := by
    simp only [σ₁, σ₂, σm, ← diagonal_smul, diagonal_add]
    refine congrArg diagonal (funext fun i ↦ ?_)
    simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_mul,
      ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
    congr 1
    fin_cases i <;> norm_num [q₁v, q₂v, qmv]
  have hsupp₁ : ∀ i, q₁v i = 0 → pv i = 0 := fun i hi ↦ by
    fin_cases i <;> norm_num [q₁v] at hi
  have hsupp₂ : ∀ i, q₂v i = 0 → pv i = 0 := fun i hi ↦ by
    fin_cases i <;> norm_num [q₂v] at hi
  have hsuppm : ∀ i, qmv i = 0 → pv i = 0 := fun i hi ↦ by
    fin_cases i <;> norm_num [qmv] at hi
  have hv₁_real : quantumDensityPowerDivReal 3 ρ σ₁ = 49425 / 100000 := by
    rw [quantumDensityPowerDivReal_diagonal hpv hq₁v 3, classicalDensityPowerDiv_def]
    simp only [pv, q₁v, Fin.sum_univ_three]
    norm_num [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num,
      show (3 : ℝ) = (3 : ℕ) by norm_num]
  have hv₂_real : quantumDensityPowerDivReal 3 ρ σ₂ = 49425 / 100000 := by
    rw [quantumDensityPowerDivReal_diagonal hpv hq₂v 3, classicalDensityPowerDiv_def]
    simp only [pv, q₂v, Fin.sum_univ_three]
    norm_num [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num,
      show (3 : ℝ) = (3 : ℕ) by norm_num]
  have hvm_diag : quantumDensityPowerDivReal 3 ρ σm = 496125 / 1000000 := by
    rw [quantumDensityPowerDivReal_diagonal hpv hqmv 3, classicalDensityPowerDiv_def]
    simp only [pv, qmv, Fin.sum_univ_three]
    norm_num [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num,
      show (3 : ℝ) = (3 : ℕ) by norm_num]
  have hvm_real :
      quantumDensityPowerDivReal 3 ((2⁻¹ : ℝ) • ρ + (2⁻¹ : ℝ) • ρ)
        ((2⁻¹ : ℝ) • σ₁ + (2⁻¹ : ℝ) • σ₂) = 496125 / 1000000 := by
    rw [hmid_ρ, hmid_σ, hvm_diag]
  have hv₁ : quantumDensityPowerDiv 3 ρ σ₁ = ((49425 / 100000 : ℝ) : EReal) := by
    rw [quantumDensityPowerDiv_diagonal_of_supp_le hpv hq₁v hsupp₁ 3,
      ← quantumDensityPowerDivReal_diagonal (𝕜 := 𝕜) hpv hq₁v 3, hv₁_real]
  have hv₂ : quantumDensityPowerDiv 3 ρ σ₂ = ((49425 / 100000 : ℝ) : EReal) := by
    rw [quantumDensityPowerDiv_diagonal_of_supp_le hpv hq₂v hsupp₂ 3,
      ← quantumDensityPowerDivReal_diagonal (𝕜 := 𝕜) hpv hq₂v 3, hv₂_real]
  have hvm :
      quantumDensityPowerDiv 3 ((2⁻¹ : ℝ) • ρ + (2⁻¹ : ℝ) • ρ)
        ((2⁻¹ : ℝ) • σ₁ + (2⁻¹ : ℝ) • σ₂) = ((496125 / 1000000 : ℝ) : EReal) := by
    rw [hmid_ρ, hmid_σ, quantumDensityPowerDiv_diagonal_of_supp_le hpv hqmv hsuppm 3,
      ← quantumDensityPowerDivReal_diagonal (𝕜 := 𝕜) hpv hqmv 3, hvm_diag]
  refine ⟨ρ, ρ, σ₁, σ₂, hρ, hρ, hσ₁, hσ₂, ?_, ?_⟩
  · rw [hv₁, hv₂, hvm, show (2⁻¹ : EReal) = ((2⁻¹ : ℝ) : EReal) by rfl,
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    norm_num
  · intro hconv
    have hmem₁ : (ρ, σ₁) ∈
        ({ρ : Matrix (Fin 3) (Fin 3) 𝕜 | ρ.IsDensityMatrix} ×ˢ
          {σ : Matrix (Fin 3) (Fin 3) 𝕜 | σ.IsDensityMatrix}) := ⟨hρ, hσ₁⟩
    have hmem₂ : (ρ, σ₂) ∈
        ({ρ : Matrix (Fin 3) (Fin 3) 𝕜 | ρ.IsDensityMatrix} ×ˢ
          {σ : Matrix (Fin 3) (Fin 3) 𝕜 | σ.IsDensityMatrix}) := ⟨hρ, hσ₂⟩
    have hineq := hconv.2 hmem₁ hmem₂
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simp only [smul_eq_mul, Prod.smul_mk] at hineq
    change quantumDensityPowerDivReal 3 ((2⁻¹ : ℝ) • ρ + (2⁻¹ : ℝ) • ρ)
        ((2⁻¹ : ℝ) • σ₁ + (2⁻¹ : ℝ) • σ₂) ≤
      2⁻¹ * quantumDensityPowerDivReal 3 ρ σ₁ + 2⁻¹ * quantumDensityPowerDivReal 3 ρ σ₂ at hineq
    linarith [hv₁_real, hv₂_real, hvm_real]

/-- Violation of the data-processing inequality for `quantumDensityPowerDiv` at `α = 2`
under the `3 × 3 → 2 × 2` Kraus channel `K = (|0⟩⟨e₁|, |1⟩⟨e₂|, |1⟩⟨e₃|)`. -/
theorem exists_quantumDensityPowerDiv_violates_dpi {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (K : Fin 3 → Matrix (Fin 2) (Fin 3) 𝕜) (ρ σ : Matrix (Fin 3) (Fin 3) 𝕜),
      IsKrausChannel K ∧ ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
        quantumDensityPowerDiv 2 ρ σ <
          quantumDensityPowerDiv 2 (krausApply K ρ) (krausApply K σ) := by
  let K : Fin 3 → Matrix (Fin 2) (Fin 3) 𝕜 :=
    ![Matrix.single 0 0 1, Matrix.single 1 1 1, Matrix.single 1 2 1]
  have hK : IsKrausChannel K := by
    rw [isKrausChannel_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
  let pv : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let qv : Fin 3 → ℝ := ![7 / 10, 1 / 5, 1 / 10]
  let p'v : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let q'v : Fin 2 → ℝ := ![7 / 10, 3 / 10]
  let ρ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal fun i ↦ (pv i : 𝕜)
  let σ : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal fun i ↦ (qv i : 𝕜)
  have hpv : ∀ i, 0 ≤ pv i := fun i ↦ by fin_cases i <;> norm_num [pv]
  have hqv : ∀ i, 0 ≤ qv i := fun i ↦ by fin_cases i <;> norm_num [qv]
  have hp'v : ∀ i, 0 ≤ p'v i := fun i ↦ by fin_cases i <;> norm_num [p'v]
  have hq'v : ∀ i, 0 ≤ q'v i := fun i ↦ by fin_cases i <;> norm_num [q'v]
  have hρ : ρ.IsDensityMatrix :=
    isDensityMatrix_diagonal_ofReal hpv (by simp [pv, Fin.sum_univ_three]; norm_num)
  have hσ : σ.IsDensityMatrix :=
    isDensityMatrix_diagonal_ofReal hqv (by simp [qv, Fin.sum_univ_three]; norm_num)
  have hsupp : ∀ i, qv i = 0 → pv i = 0 := fun i hi ↦ by
    fin_cases i <;> norm_num [qv] at hi
  have hsupp' : ∀ i, q'v i = 0 → p'v i = 0 := fun i hi ↦ by
    fin_cases i <;> norm_num [q'v] at hi
  have hKρ : krausApply K ρ = diagonal fun i ↦ (p'v i : 𝕜) := by
    have h00 : krausApply K ρ 0 0 = (p'v 0 : 𝕜) := by
      simp [krausApply_def, K, ρ, pv, p'v, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
    have h01 : krausApply K ρ 0 1 = 0 := by
      simp [krausApply_def, K, ρ, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
    have h10 : krausApply K ρ 1 0 = 0 := by
      simp [krausApply_def, K, ρ, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
    have h11 : krausApply K ρ 1 1 = (p'v 1 : 𝕜) := by
      have hcalc : krausApply K ρ 1 1 = (pv 1 : 𝕜) + (pv 2 : 𝕜) := by
        simp [krausApply_def, K, ρ, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
      rw [hcalc, ← RCLike.ofReal_add]
      exact_mod_cast (by norm_num [pv, p'v] : pv 1 + pv 2 = p'v 1)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hKσ : krausApply K σ = diagonal fun i ↦ (q'v i : 𝕜) := by
    have h00 : krausApply K σ 0 0 = (q'v 0 : 𝕜) := by
      simp [krausApply_def, K, σ, qv, q'v, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
    have h01 : krausApply K σ 0 1 = 0 := by
      simp [krausApply_def, K, σ, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
    have h10 : krausApply K σ 1 0 = 0 := by
      simp [krausApply_def, K, σ, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
    have h11 : krausApply K σ 1 1 = (q'v 1 : 𝕜) := by
      have hcalc : krausApply K σ 1 1 = (qv 1 : 𝕜) + (qv 2 : 𝕜) := by
        simp [krausApply_def, K, σ, Fin.sum_univ_three, Matrix.mul_apply, Matrix.single]
      rw [hcalc, ← RCLike.ofReal_add]
      exact_mod_cast (by norm_num [qv, q'v] : qv 1 + qv 2 = q'v 1)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hpre : quantumDensityPowerDiv 2 ρ σ = ((13 / 200 : ℝ) : EReal) := by
    rw [quantumDensityPowerDiv_diagonal_of_supp_le hpv hqv hsupp 2, classicalDensityPowerDiv_def]
    simp only [pv, qv, Fin.sum_univ_three]
    norm_num
  have hpost :
      quantumDensityPowerDiv 2 (krausApply K ρ) (krausApply K σ) = ((2 / 25 : ℝ) : EReal) := by
    rw [hKρ, hKσ, quantumDensityPowerDiv_diagonal_of_supp_le hp'v hq'v hsupp' 2,
      classicalDensityPowerDiv_def]
    simp only [p'v, q'v, Fin.sum_univ_two]
    norm_num
  refine ⟨K, ρ, σ, hK, hρ, hσ, ?_⟩
  rw [hpre, hpost, EReal.coe_lt_coe_iff]
  norm_num

/-- Failure of positive scalar multiplication invariance for `quantumDensityPowerDiv` at `α = 2`:
for `ρ = σ = diag(1/2, 1/2)` and `k₁ = 2`, `k₂ = 1`, `S̄_2(2 • ρ ‖ σ) = 1/2 ≠ 0 = S̄_2(ρ ‖ σ)`. -/
theorem exists_quantumDensityPowerDiv_not_smul_invariant {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (k₁ k₂ : ℝ) (ρ σ : Matrix (Fin 2) (Fin 2) 𝕜),
      0 < k₁ ∧ 0 < k₂ ∧ ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
        quantumDensityPowerDiv 2 (k₁ • ρ) (k₂ • σ) ≠ quantumDensityPowerDiv 2 ρ σ := by
  let q : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
  let p₂ : Fin 2 → ℝ := ![1, 1]
  let ρ : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal fun i ↦ (q i : 𝕜)
  have hq : ∀ i, 0 ≤ q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hp₂ : ∀ i, 0 ≤ p₂ i := fun i ↦ by fin_cases i <;> norm_num [p₂]
  have hρ : ρ.IsDensityMatrix :=
    isDensityMatrix_diagonal_ofReal hq (by simp [q, Fin.sum_univ_two]; norm_num)
  have h2ρ : (2 : ℝ) • ρ = diagonal fun i ↦ (p₂ i : 𝕜) := by
    simp only [ρ, ← diagonal_smul]
    refine congrArg diagonal (funext fun i ↦ ?_)
    simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul]
    congr 1
    fin_cases i <;> norm_num [q, p₂]
  have hsupp₂ : ∀ i, q i = 0 → p₂ i = 0 := fun i hi ↦ by
    fin_cases i <;> norm_num [q] at hi
  have hself : quantumDensityPowerDiv 2 ρ ρ = 0 :=
    (PosSemidef.quantumDensityPowerDiv_eq_zero_iff hρ.posSemidef hρ.posSemidef (by norm_num)
      (by norm_num)).mpr rfl
  have hscaled : quantumDensityPowerDiv 2 ((2 : ℝ) • ρ) ((1 : ℝ) • ρ) = ((2⁻¹ : ℝ) : EReal) := by
    rw [one_smul, h2ρ, quantumDensityPowerDiv_diagonal_of_supp_le hp₂ hq hsupp₂ 2,
      classicalDensityPowerDiv_def]
    simp only [p₂, q, Fin.sum_univ_two]
    norm_num
  refine ⟨2, 1, ρ, ρ, by norm_num, by norm_num, hρ, hρ, ?_⟩
  rw [hscaled, hself, ← EReal.coe_zero]
  norm_num [EReal.coe_eq_coe_iff]

/-- Witness to the erratum in the displayed double-sum formula `classicalDensityPowerDivDoubleSum`:
on the uniform binary probability distribution `p = q = (1/2, 1/2)` at `α = 2`,
`classicalDensityPowerDivDoubleSum 2 p q = -1 < 0`. -/
theorem exists_classicalDensityPowerDivDoubleSum_neg :
    ∃ p q : Fin 2 → ℝ,
      ProbabilityTheory.IsProbDist p ∧ ProbabilityTheory.IsProbDist q ∧
        classicalDensityPowerDivDoubleSum 2 p q = -1 ∧
        classicalDensityPowerDivDoubleSum 2 p q < 0 := by
  let p : Fin 2 → ℝ := ![2⁻¹, 2⁻¹]
  have hp : ProbabilityTheory.IsProbDist p := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [p], ?_⟩
    simp [p, Fin.sum_univ_two]
    norm_num
  have hval : classicalDensityPowerDivDoubleSum 2 p p = -1 := by
    rw [classicalDensityPowerDivDoubleSum_def]
    simp [p, Fin.sum_univ_two]
    norm_num
  exact ⟨p, p, hp, hp, hval, by linarith⟩

/-- Classical density power divergence at `α = 2` does not belong to the class of convex Csiszár
`f`-divergences on strictly positive probability distributions. -/
theorem exists_classicalDensityPowerDiv_not_classicalFDiv :
    ¬ ∃ f : ℝ → ℝ, ConvexOn ℝ (Set.Ioi 0) f ∧
      ∀ (X : Type) [Fintype X] (p q : X → ℝ),
        ProbabilityTheory.IsProbDist p → ProbabilityTheory.IsProbDist q →
        (∀ x, 0 < p x) → (∀ x, 0 < q x) →
        classicalDensityPowerDiv 2 p q = classicalFDiv f p q := by
  rintro ⟨f, hf_conv, hf_eq⟩
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let q : Fin 3 → ℝ := ![7 / 10, 1 / 5, 1 / 10]
  let p' : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let q' : Fin 2 → ℝ := ![7 / 10, 3 / 10]
  have hp_pos : ∀ i, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hp'_pos : ∀ i, 0 < p' i := fun i ↦ by fin_cases i <;> norm_num [p']
  have hq'_pos : ∀ i, 0 < q' i := fun i ↦ by fin_cases i <;> norm_num [q']
  have hp : ProbabilityTheory.IsProbDist p :=
    ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun i ↦ (hp_pos i).le, by simp [p, Fin.sum_univ_three]; norm_num⟩
  have hq : ProbabilityTheory.IsProbDist q :=
    ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun i ↦ (hq_pos i).le, by simp [q, Fin.sum_univ_three]; norm_num⟩
  have hp' : ProbabilityTheory.IsProbDist p' :=
    ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun i ↦ (hp'_pos i).le, by simp [p', Fin.sum_univ_two]; norm_num⟩
  have hq' : ProbabilityTheory.IsProbDist q' :=
    ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun i ↦ (hq'_pos i).le, by simp [q', Fin.sum_univ_two]; norm_num⟩
  have hval_p : classicalDensityPowerDiv 2 p q = 13 / 200 := by
    rw [classicalDensityPowerDiv_def]; simp only [p, q, Fin.sum_univ_three]; norm_num
  have hval_p' : classicalDensityPowerDiv 2 p' q' = 2 / 25 := by
    rw [classicalDensityPowerDiv_def]; simp only [p', q', Fin.sum_univ_two]; norm_num
  have hf_le : classicalFDiv f p' q' ≤ classicalFDiv f p q := by
    classical
    rw [classicalFDiv_def, classicalFDiv_def]
    dsimp only
    simp only [Fin.sum_univ_two, Fin.sum_univ_three]
    have hq1_ne : q 1 ≠ 0 := (hq_pos 1).ne'
    have hq2_ne : q 2 ≠ 0 := (hq_pos 2).ne'
    have hq'1_ne : q' 1 ≠ 0 := (hq'_pos 1).ne'
    have hq0_ne : q 0 ≠ 0 := (hq_pos 0).ne'
    have hq'0_ne : q' 0 ≠ 0 := (hq'_pos 0).ne'
    simp only [hq0_ne, hq1_ne, hq2_ne, hq'0_ne, hq'1_ne, ↓reduceIte]
    have hjens := hf_conv.2
      (show p 1 / q 1 ∈ Set.Ioi (0 : ℝ) from div_pos (hp_pos 1) (hq_pos 1))
      (show p 2 / q 2 ∈ Set.Ioi (0 : ℝ) from div_pos (hp_pos 2) (hq_pos 2))
      (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (0 : ℝ) ≤ 1 / 3 by norm_num)
      (by norm_num)
    have harg : (2 / 3 : ℝ) • (p 1 / q 1) + (1 / 3 : ℝ) • (p 2 / q 2) = p' 1 / q' 1 := by
      simp only [smul_eq_mul, p, q, p', q']
      norm_num
    rw [harg] at hjens
    have hmul := mul_le_mul_of_nonneg_left hjens (by norm_num : (0 : ℝ) ≤ 3 / 10)
    have h0eq : q' 0 * f (p' 0 / q' 0) = q 0 * f (p 0 / q 0) := by
      simp only [p, q, p', q']; norm_num
    have hcomb :
        (3 / 10 : ℝ) * ((2 / 3 : ℝ) • f (p 1 / q 1) + (1 / 3 : ℝ) • f (p 2 / q 2)) =
          q 1 * f (p 1 / q 1) + q 2 * f (p 2 / q 2) := by
      simp only [smul_eq_mul, q]
      norm_num
      ring
    have hq'1_eq : (q' 1 : ℝ) = 3 / 10 := by norm_num [q']
    have hmul' : q' 1 * f (p' 1 / q' 1) ≤ q 1 * f (p 1 / q 1) + q 2 * f (p 2 / q 2) := by
      rw [hq'1_eq, ← hcomb]
      exact hmul
    linarith [h0eq, hmul']
  rw [← hf_eq (Fin 2) p' q' hp' hq' hp'_pos hq'_pos,
    ← hf_eq (Fin 3) p q hp hq hp_pos hq_pos, hval_p, hval_p'] at hf_le
  norm_num at hf_le

end Counterexamples

/-! ### Limits as `α → 1` -/

section Limits

private lemma hasDerivAt_sum_ite_exp_sub {ι : Type*} (s : Finset ι) (w c : ι → ℝ)
    (t : ℝ) :
    HasDerivAt
      (fun α : ℝ ↦ ∑ i ∈ s, if c i = 0 then (0 : ℝ) else w i * Real.exp (Real.log (c i) * (α - t)))
      (∑ i ∈ s, if c i = 0 then (0 : ℝ) else
        w i * (Real.log (c i) * Real.exp (Real.log (c i) * (1 - t))))
      1 := by
  have hsum :
      HasDerivAt
        (∑ i ∈ s, fun α : ℝ ↦
          if c i = 0 then (0 : ℝ) else w i * Real.exp (Real.log (c i) * (α - t)))
        (∑ i ∈ s, if c i = 0 then (0 : ℝ) else
          w i * (Real.log (c i) * Real.exp (Real.log (c i) * (1 - t))))
        1 := by
    refine HasDerivAt.sum fun i _ ↦ ?_
    by_cases hci : c i = 0
    · simp only [hci, ↓reduceIte]
      exact hasDerivAt_const 1 (0 : ℝ)
    · simp only [hci, ↓reduceIte]
      have harg : HasDerivAt (fun α : ℝ ↦ Real.log (c i) * (α - t)) (Real.log (c i)) 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).sub_const t).const_mul (Real.log (c i))
      simpa [mul_comm (Real.exp _)] using harg.exp.const_mul (w i)
  convert hsum using 1
  ext α
  simp [Finset.sum_apply]

private lemma tendsto_sum_ite_exp_nhdsNE_one {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    Tendsto
      (fun α : ℝ ↦ ∑ i ∈ s, if c i = 0 then (0 : ℝ) else Real.exp (Real.log (c i) * α))
      (𝓝[≠] 1)
      (𝓝 (∑ i ∈ s, if c i = 0 then (0 : ℝ) else Real.exp (Real.log (c i) * 1))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine Tendsto.add ?_ ih
    by_cases hca : c a = 0
    · simp only [hca, ↓reduceIte]
      exact tendsto_const_nhds
    · simp only [hca, ↓reduceIte]
      have hcont : Continuous fun α : ℝ ↦ Real.exp (Real.log (c a) * α) := by fun_prop
      exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds

/-- As `α → 1` (`α ≠ 1`), `quantumDensityPowerDivReal α ρ σ` converges to Umegaki's relative
entropy trace `RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace` for density matrices `ρ`
and `σ` satisfying `ker σ ≤ ker ρ`. -/
theorem IsDensityMatrix.tendsto_quantumDensityPowerDivReal_nhdsNE_one
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    Tendsto (fun α : ℝ ↦ quantumDensityPowerDivReal α ρ σ) (𝓝[≠] 1)
      (𝓝 (RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace)) := by
  classical
  have hρH : ρ.IsHermitian := hρ.isHermitian
  have hσH : σ.IsHermitian := hσ.isHermitian
  set p := hρH.eigenvalues
  set q := hσH.eigenvalues
  set x := hρH.eigenvectorBasis
  set y := hσH.eigenvectorBasis
  have hx : IsSpectralDecomp ρ p x := PosSemidef.isSpectralDecomp hρ.posSemidef
  have hy : IsSpectralDecomp σ q y := PosSemidef.isSpectralDecomp hσ.posSemidef
  let w : n × n → ℝ := fun ij ↦ ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2
  have hw_zero_of_q : ∀ ij : n × n, q ij.2 = 0 → p ij.1 * w ij = 0 := by
    intro ij hqj
    by_cases hij : ⟪x ij.1, y ij.2⟫_𝕜 = 0
    · simp [w, hij]
    · have hpi := eigenval_eq_zero_of_ker_le_of_inner_ne_zero hx hy hker hij hqj
      simp [hpi]
  let A : ℝ → ℝ := fun α ↦
    ∑ ij : n × n, if q ij.2 = 0 then 0 else
      p ij.1 * w ij * Real.exp (Real.log (q ij.2) * (α - 1))
  let B : ℝ → ℝ := fun α ↦
    ∑ i : n, if p i = 0 then 0 else Real.exp (Real.log (p i) * α)
  let C : ℝ → ℝ := fun α ↦
    ∑ j : n, if q j = 0 then 0 else Real.exp (Real.log (q j) * α)
  let g : ℝ → ℝ := fun α ↦ α * A α - B α
  have hA_eq : ∀ α : ℝ, RCLike.re (ρ * σ ^ (α - 1)).trace = A α := fun α ↦ by
    rw [re_trace_mul_rpow_sub_one_of_isSpectralDecomp hx hy α, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases hqj : q ij.2 = 0
    · have hpw := hw_zero_of_q ij hqj
      have h0 : p ij.1 * q ij.2 ^ (α - 1) * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2 = 0 := by
        calc p ij.1 * q ij.2 ^ (α - 1) * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2
            = (p ij.1 * w ij) * q ij.2 ^ (α - 1) := by dsimp [w]; ring
          _ = 0 := by rw [hpw, zero_mul]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hqj h]
      exact h0
    · have hqpos : 0 < q ij.2 := (hσ.posSemidef.eigenvalues_nonneg ij.2).lt_of_ne' hqj
      simp only [hqj, ↓reduceIte, Real.rpow_def_of_pos hqpos, w]
      ring
  have hB_eq : ∀ α : ℝ, 0 < α → RCLike.re (ρ ^ α).trace = B α := fun α hα ↦ by
    rw [hx.re_trace_rpow_eq_sum α]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hpi : p i = 0
    · simp [hpi, Real.zero_rpow hα.ne']
    · have hppos : 0 < p i := (hρ.posSemidef.eigenvalues_nonneg i).lt_of_ne' hpi
      simp [hpi, Real.rpow_def_of_pos hppos]
  have hC_eq : ∀ α : ℝ, 0 < α → RCLike.re (σ ^ α).trace = C α := fun α hα ↦ by
    rw [hy.re_trace_rpow_eq_sum α]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hqj : q j = 0
    · simp [hqj, Real.zero_rpow hα.ne']
    · have hqpos : 0 < q j := (hσ.posSemidef.eigenvalues_nonneg j).lt_of_ne' hqj
      simp [hqj, Real.rpow_def_of_pos hqpos]
  have hA1 : A 1 = 1 := by
    have hterm : ∀ ij : n × n,
        (if q ij.2 = 0 then (0 : ℝ) else
          p ij.1 * w ij * Real.exp (Real.log (q ij.2) * (1 - 1))) = p ij.1 * w ij := by
      intro ij
      by_cases hqj : q ij.2 = 0
      · simp [hqj, hw_zero_of_q ij hqj]
      · simp [hqj]
    dsimp [A]
    simp_rw [hterm, Fintype.sum_prod_type]
    have hrow : ∀ i : n, ∑ j : n, w (i, j) = 1 := fun i ↦ by
      simpa only [w, overlapMatrix_apply] using sum_overlapMatrix_right x y i
    simp_rw [← Finset.mul_sum, hrow, mul_one]
    simpa [hx.re_trace_eq_sum] using hρ.re_trace
  have hB1 : B 1 = 1 := by
    dsimp [B]
    have hterm : ∀ i : n,
        (if p i = 0 then (0 : ℝ) else Real.exp (Real.log (p i) * 1)) = p i := fun i ↦ by
      by_cases hpi : p i = 0
      · simp [hpi]
      · have hppos : 0 < p i := (hρ.posSemidef.eigenvalues_nonneg i).lt_of_ne' hpi
        simp [hpi, Real.exp_log hppos]
    simp_rw [hterm]
    simpa [hx.re_trace_eq_sum] using hρ.re_trace
  have hC1 : C 1 = 1 := by
    dsimp [C]
    have hterm : ∀ j : n,
        (if q j = 0 then (0 : ℝ) else Real.exp (Real.log (q j) * 1)) = q j := fun j ↦ by
      by_cases hqj : q j = 0
      · simp [hqj]
      · have hqpos : 0 < q j := (hσ.posSemidef.eigenvalues_nonneg j).lt_of_ne' hqj
        simp [hqj, Real.exp_log hqpos]
    simp_rw [hterm]
    simpa [hy.re_trace_eq_sum] using hσ.re_trace
  have hg1 : g 1 = 0 := by simp [g, hA1, hB1]
  have hderivA : HasDerivAt A (RCLike.re (ρ * cfc Real.log σ).trace) 1 := by
    have h := hasDerivAt_sum_ite_exp_sub (Finset.univ : Finset (n × n))
      (fun ij ↦ p ij.1 * w ij) (fun ij ↦ q ij.2) 1
    have hval : (∑ ij : n × n, if q ij.2 = 0 then (0 : ℝ) else
          p ij.1 * w ij * (Real.log (q ij.2) * Real.exp (Real.log (q ij.2) * (1 - 1)))) =
        RCLike.re (ρ * cfc Real.log σ).trace := by
      have hid : ρ * cfc Real.log σ = cfc (fun t : ℝ ↦ t) ρ * cfc Real.log σ := by
        rw [cfc_id' ℝ ρ hρH.isSelfAdjoint]
      rw [hid, re_trace_cfc_mul_cfc_of_isSpectralDecomp hx hy (fun t : ℝ ↦ t) Real.log,
        ← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      by_cases hqj : q ij.2 = 0
      · have hpw := hw_zero_of_q ij hqj
        have h0 : p ij.1 * Real.log (q ij.2) * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2 = 0 := by
          calc p ij.1 * Real.log (q ij.2) * ‖⟪x ij.1, y ij.2⟫_𝕜‖ ^ 2
              = (p ij.1 * w ij) * Real.log (q ij.2) := by dsimp [w]; ring
            _ = 0 := by rw [hpw, zero_mul]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hqj h]
        exact h0.symm
      · simp only [hqj, ↓reduceIte, sub_self, mul_zero, Real.exp_zero, mul_one, w]
        ring
    rwa [hval] at h
  have hderivB : HasDerivAt B (RCLike.re (ρ * cfc Real.log ρ).trace) 1 := by
    have h := hasDerivAt_sum_ite_exp_sub (Finset.univ : Finset n)
      (fun _ ↦ (1 : ℝ)) p 0
    simp only [sub_zero, one_mul] at h
    have hval : (∑ i : n, if p i = 0 then (0 : ℝ) else
          Real.log (p i) * Real.exp (Real.log (p i) * 1)) =
        RCLike.re (ρ * cfc Real.log ρ).trace := by
      rw [hρH.mul_cfc Real.log, hx.re_trace_cfc_eq_sum (fun t ↦ t * Real.log t)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hpi : p i = 0
      · simp [hpi]
      · have hppos : 0 < p i := (hρ.posSemidef.eigenvalues_nonneg i).lt_of_ne' hpi
        simp [hpi, Real.exp_log hppos, mul_comm]
    rwa [hval] at h
  have hderiv_g : HasDerivAt g
      (1 + RCLike.re (ρ * cfc Real.log σ).trace - RCLike.re (ρ * cfc Real.log ρ).trace) 1 := by
    have hm := (hasDerivAt_id (1 : ℝ)).fun_mul hderivA
    have hs := hm.fun_sub hderivB
    simpa [g, hA1] using hs
  have hC_lim : Tendsto C (𝓝[≠] 1) (𝓝 1) := by
    have h := tendsto_sum_ite_exp_nhdsNE_one (Finset.univ : Finset n) q
    rwa [show (∑ j : n, if q j = 0 then (0 : ℝ) else Real.exp (Real.log (q j) * 1)) = 1 from
      hC1] at h
  have hlim : Tendsto (fun α : ℝ ↦ C α - slope g 1 α) (𝓝[≠] 1)
      (𝓝 (1 - (1 + RCLike.re (ρ * cfc Real.log σ).trace -
        RCLike.re (ρ * cfc Real.log ρ).trace))) :=
    hC_lim.sub hderiv_g.tendsto_slope
  have hkl : 1 - (1 + RCLike.re (ρ * cfc Real.log σ).trace -
      RCLike.re (ρ * cfc Real.log ρ).trace) =
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
    rw [mul_sub, trace_sub, map_sub]
    ring
  rw [hkl] at hlim
  refine hlim.congr' ?_
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[≠] (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hmem, self_mem_nhdsWithin] with α (hα : 0 < α) (hα1 : α ≠ 1)
  rw [slope_def_field, hg1, sub_zero, quantumDensityPowerDivReal_def, hA_eq α, hB_eq α hα,
    hC_eq α hα]
  have hsub1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hsub2 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  dsimp [g]
  field_simp [hsub1, hsub2]
  ring

/-- Unconditional `EReal` limit: as `α → 1` (`α ≠ 1`), `quantumDensityPowerDiv α ρ σ` converges to
Umegaki's relative entropy `Matrix.relativeEntropy ρ σ` for any density matrices `ρ` and `σ`. -/
theorem IsDensityMatrix.tendsto_quantumDensityPowerDiv_nhdsNE_one
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    Tendsto (fun α : ℝ ↦ quantumDensityPowerDiv α ρ σ) (𝓝[≠] 1)
      (𝓝 (Matrix.relativeEntropy ρ σ)) := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · simp_rw [quantumDensityPowerDiv_of_ker_le hker]
    rw [Matrix.relativeEntropy_of_ker_le hker]
    exact (continuous_coe_real_ereal.tendsto _).comp
      (IsDensityMatrix.tendsto_quantumDensityPowerDivReal_nhdsNE_one hρ hσ hker)
  · simp_rw [quantumDensityPowerDiv_of_not_ker_le hker]
    rw [Matrix.relativeEntropy_of_not_ker_le hker]
    exact tendsto_const_nhds

/-- As `α → 1` (`α ≠ 1`), the single-sum classical density power divergence
`classicalDensityPowerDiv α p q` converges to the discrete Kullback–Leibler divergence
`InformationTheory.discreteKLDiv p q`. -/
theorem tendsto_classicalDensityPowerDiv_nhdsNE_one {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hsupp : ∀ x, q x = 0 → p x = 0) :
    Tendsto (fun α : ℝ ↦ classicalDensityPowerDiv α p q) (𝓝[≠] 1)
      (𝓝 (InformationTheory.discreteKLDiv p q)) := by
  let A : ℝ → ℝ := fun α ↦
    ∑ x : X, if q x = 0 then 0 else p x * Real.exp (Real.log (q x) * (α - 1))
  let B : ℝ → ℝ := fun α ↦
    ∑ x : X, if p x = 0 then 0 else Real.exp (Real.log (p x) * α)
  let C : ℝ → ℝ := fun α ↦
    ∑ x : X, if q x = 0 then 0 else Real.exp (Real.log (q x) * α)
  let g : ℝ → ℝ := fun α ↦ α * A α - B α
  have hA_eq : ∀ α : ℝ, ∑ x : X, p x * q x ^ (α - 1) = A α := fun α ↦ by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hqx : q x = 0
    · simp [hqx, hsupp x hqx]
    · have hqpos : 0 < q x := (hq.nonneg x).lt_of_ne' hqx
      simp [hqx, Real.rpow_def_of_pos hqpos]
  have hB_eq : ∀ α : ℝ, 0 < α → ∑ x : X, p x ^ α = B α := fun α hα ↦ by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx, Real.zero_rpow hα.ne']
    · have hppos : 0 < p x := (hp.nonneg x).lt_of_ne' hpx
      simp [hpx, Real.rpow_def_of_pos hppos]
  have hC_eq : ∀ α : ℝ, 0 < α → ∑ x : X, q x ^ α = C α := fun α hα ↦ by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hqx : q x = 0
    · simp [hqx, Real.zero_rpow hα.ne']
    · have hqpos : 0 < q x := (hq.nonneg x).lt_of_ne' hqx
      simp [hqx, Real.rpow_def_of_pos hqpos]
  have hA1 : A 1 = 1 := by
    dsimp [A]
    have hsum : ∑ x : X, (if q x = 0 then (0 : ℝ) else p x * Real.exp (Real.log (q x) * (1 - 1))) =
        ∑ x : X, p x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hqx : q x = 0
      · simp [hqx, hsupp x hqx]
      · simp [hqx]
    rw [hsum, hp.sum_eq_one]
  have hB1 : B 1 = 1 := by
    dsimp [B]
    have hsum : ∑ x : X, (if p x = 0 then (0 : ℝ) else Real.exp (Real.log (p x) * 1)) =
        ∑ x : X, p x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hpx : p x = 0
      · simp [hpx]
      · have hppos : 0 < p x := (hp.nonneg x).lt_of_ne' hpx
        simp [hpx, Real.exp_log hppos]
    rw [hsum, hp.sum_eq_one]
  have hC1 : C 1 = 1 := by
    dsimp [C]
    have hsum : ∑ x : X, (if q x = 0 then (0 : ℝ) else Real.exp (Real.log (q x) * 1)) =
        ∑ x : X, q x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hqx : q x = 0
      · simp [hqx]
      · have hqpos : 0 < q x := (hq.nonneg x).lt_of_ne' hqx
        simp [hqx, Real.exp_log hqpos]
    rw [hsum, hq.sum_eq_one]
  have hg1 : g 1 = 0 := by simp [g, hA1, hB1]
  have hderivA : HasDerivAt A (∑ x : X, p x * Real.log (q x)) 1 := by
    have h := hasDerivAt_sum_ite_exp_sub Finset.univ p q 1
    convert h using 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hqx : q x = 0
    · simp [hqx, hsupp x hqx]
    · simp [hqx]
  have hderivB : HasDerivAt B (∑ x : X, p x * Real.log (p x)) 1 := by
    have h := hasDerivAt_sum_ite_exp_sub Finset.univ (fun _ ↦ (1 : ℝ)) p 0
    simp only [sub_zero, one_mul] at h
    convert h using 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hppos : 0 < p x := (hp.nonneg x).lt_of_ne' hpx
      simp [hpx, Real.exp_log hppos, mul_comm]
  have hderiv_g :
      HasDerivAt g (1 + ∑ x : X, p x * Real.log (q x) - ∑ x : X, p x * Real.log (p x)) 1 := by
    have hm := (hasDerivAt_id (1 : ℝ)).fun_mul hderivA
    have hs := hm.fun_sub hderivB
    simpa [g, hA1] using hs
  have hC_lim : Tendsto C (𝓝[≠] 1) (𝓝 1) := by
    have h := tendsto_sum_ite_exp_nhdsNE_one (Finset.univ : Finset X) q
    rwa [show (∑ x : X, if q x = 0 then (0 : ℝ) else Real.exp (Real.log (q x) * 1)) = 1 from
      hC1] at h
  have hlim : Tendsto (fun α : ℝ ↦ C α - slope g 1 α) (𝓝[≠] 1)
      (𝓝 (1 - (1 + ∑ x : X, p x * Real.log (q x) - ∑ x : X, p x * Real.log (p x)))) :=
    hC_lim.sub hderiv_g.tendsto_slope
  have hkl : 1 - (1 + ∑ x : X, p x * Real.log (q x) - ∑ x : X, p x * Real.log (p x)) =
      InformationTheory.discreteKLDiv p q := by
    rw [InformationTheory.discreteKLDiv_eq_sum]
    have hsub : ∑ x : X, p x * Real.log (p x) - ∑ x : X, p x * Real.log (q x) =
        ∑ x : X, p x * Real.log (p x / q x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hpx : p x = 0
      · simp [hpx]
      · have hqx : q x ≠ 0 := mt (hsupp x) hpx
        rw [Real.log_div hpx hqx]
        ring
    linarith
  rw [hkl] at hlim
  refine hlim.congr' ?_
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝[≠] (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hmem, self_mem_nhdsWithin] with α (hα : 0 < α) (hα1 : α ≠ 1)
  rw [slope_def_field, hg1, sub_zero, classicalDensityPowerDiv_def, hA_eq α, hB_eq α hα,
    hC_eq α hα]
  have hsub1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hsub2 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  dsimp [g]
  field_simp [hsub1, hsub2]
  ring

end Limits

end Papers.arxiv_2604_06908
