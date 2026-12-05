module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto de A. Capistrano-Filho, William
   Artiles Roqueta, "Optimal Polynomial Stabilization of the Linearized Periodic
   Whitham--Boussinesq System", arXiv:2608.25226v1, https://arxiv.org/abs/2608.25226. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.25226/README.md.
-/

public import PaperLib.Analysis.Spectral.CompactResolvent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_25226.Defs
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
public import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
public import TauCeti.Analysis.Semigroups.Resolvent.Complex

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Well-Posedness of the Conservative and Damped Whitham--Boussinesq Systems

This module establishes the functional-analytic well-posedness theory for the linearized periodic
Whitham--Boussinesq system on `ℝ / (2πℤ)` with dispersion parameter `β > 0`, under standard Lean
axioms.

## Main results

* **Density and skew-symmetry**: `dense_conservativeOp_domain`, `inner_conservativeOp_eq_neg`,
  `re_inner_conservativeOp_self`.
* **Fourier matrix invertibility**: `fourierMatrix`, `det_fourierMatrix`, `isUnit_fourierMatrix`.
* **Resolvent isomorphisms**: `resolventSubEquiv`, `mem_resolventSet_conservativeOp_of_pos`,
  `resolvent_conservativeOp_of_pos_eq`, `resolventAddEquiv`,
  `neg_mem_resolventSet_conservativeOp_of_pos`.
* **Skew-adjointness and conservative unitary group**: `isSelfAdjoint_neg_I_smul_conservativeOp`,
  `adjoint_conservativeOp_eq_neg`, `existsUnique_conservativeGroup`, `conservativeGroup`,
  `conservativeGroup_isUnitary`, `conservativeGroup_complexGenerator`, `conservativeGroup_norm_eq`,
  `conservativeGroup_continuous`, `conservativeGroup_mild_all`,
  `conservativeGroup_unique_mild_all`, `conservativeGroup_mem_domain`,
  `conservativeGroup_hasDerivAt`, `conservativeGroup_continuous_op`,
  `conservativeGroup_unique_classical_all`, `conservativeGroup_isMildSolution`,
  `conservativeGroup_unique_mildSolution`, `conservativeGroup_isClassicalSolution`,
  `conservativeGroup_unique_classicalSolution`.
* **Damping operator, damped contraction semigroup, and energy dissipation**:
  `dampingOp_isSelfAdjoint`, `inner_dampingOp_self`, `re_inner_dampingOp_self_nonneg`,
  `re_inner_dampedOp_self`, `isMDissipative_dampedOp`, `existsUnique_dampedSemigroup`,
  `dampedSemigroup`, `dampedSemigroup_isComplexLinear`, `dampedSemigroup_complexGenerator`,
  `dampedSemigroup_hasGrowthBound_zero_one`, `dampedSemigroup_isMildSolution`,
  `dampedSemigroup_unique_mildSolution`, `dampedSemigroup_isClassicalSolution`,
  `dampedSemigroup_unique_classicalSolution`, `mem_resolventSet_dampedOp_of_re_pos`,
  `hasDerivWithinAt_energy_damped`, `dampedSemigroup_norm_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_25226

open TauCeti TauCeti.Semigroups Filter Topology
open scoped InnerProductSpace ContDiff TauCeti.CircleSobolev

/-! ### 1. Density and skew-symmetry of the conservative operator -/

private theorem inclusion_single {s t : ℝ} (hst : t ≤ s) (k : ℤ) (c : ℂ) :
    CircleSobolev.inclusion hst (CircleSobolev.single (s := s) k c) =
      CircleSobolev.single (s := t) k c := by
  ext n
  simp [CircleSobolev.coeff_single]

/-- The domain `D(𝒜) = H^{1/2}(𝕋) × L²(𝕋)` is dense in the energy space `ℋ`. -/
theorem dense_conservativeOp_domain {β : ℝ} (hβ : 0 < β) :
    Dense ((conservativeOp hβ).domain : Set (EnergySpace β hβ)) := by
  intro Z
  let f : Finset ℤ → DomainSpace := fun F ↦
    WithLp.toLp 2 (∑ k ∈ F, CircleSobolev.single (s := 1 / 2) k (Z.h.coeff k),
      ∑ k ∈ F, CircleSobolev.single (s := 0) k (Z.u.coeff k))
  have h1 : Tendsto (fun F : Finset ℤ ↦
      ∑ k ∈ F, CircleSobolev.single (s := 0) k (Z.h.coeff k)) atTop (𝓝 Z.h) :=
    CircleSobolev.hasSum_single Z.h
  have h2 : Tendsto (fun F : Finset ℤ ↦
      ∑ k ∈ F, CircleSobolev.single (s := -1 / 2) k (Z.u.coeff k)) atTop (𝓝 Z.u) :=
    CircleSobolev.hasSum_single Z.u
  have hpair : Tendsto (fun F : Finset ℤ ↦
      (∑ k ∈ F, CircleSobolev.single (s := 0) k (Z.h.coeff k),
        ∑ k ∈ F, CircleSobolev.single (s := -1 / 2) k (Z.u.coeff k))) atTop (𝓝 (Z.h, Z.u)) :=
    h1.prodMk_nhds h2
  have hcont : Continuous fun p : CircleSobolev 0 ℂ × CircleSobolev (-1 / 2) ℂ ↦
      (toStdProd hβ).symm ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm p) :=
    (toStdProd hβ).symm.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.continuous
  have htend : Tendsto (fun F : Finset ℤ ↦ domainEmb hβ (f F)) atTop (𝓝 Z) := by
    have hcomp := (hcont.tendsto (Z.h, Z.u)).comp hpair
    have hZ : (toStdProd hβ).symm ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm (Z.h, Z.u)) =
        Z := by
      refine EnergySpace.ext ?_ ?_ <;> simp
    rw [hZ] at hcomp
    refine hcomp.congr fun F ↦ ?_
    refine EnergySpace.ext ?_ ?_
    · simp only [Function.comp_apply, toStdProd_symm_apply_h,
        WithLp.prodContinuousLinearEquiv_symm_apply, domainEmb_apply_h, f, map_sum,
        inclusion_single]
    · simp only [Function.comp_apply, toStdProd_symm_apply_u,
        WithLp.prodContinuousLinearEquiv_symm_apply, domainEmb_apply_u, f, map_sum,
        inclusion_single]
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun F ↦
    (mem_conservativeOp_domain_iff hβ _).mpr ⟨f F, rfl⟩)

private theorem coeff_derivative_two_pi {s t : ℝ} (h : s + 1 ≤ t) (a : CircleSobolev t ℂ)
    (k : ℤ) :
    (CircleSobolev.derivative (2 * Real.pi) h a).coeff k =
      Complex.I * (k : ℂ) * a.coeff k := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  simp only [CircleSobolev.coeff_derivative, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hcancel : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (2 * (Real.pi : ℂ))) =
      Complex.I * (k : ℂ) := by field_simp
  rw [hcancel]

/-- The conservative operator `𝒜` is skew-symmetric on `D(𝒜)` with respect to the energy inner
product. -/
theorem inner_conservativeOp_eq_neg {β : ℝ} (hβ : 0 < β) (Z W : (conservativeOp hβ).domain) :
    ⟪conservativeOp hβ Z, (W : EnergySpace β hβ)⟫_ℂ =
      -⟪(Z : EnergySpace β hβ), conservativeOp hβ W⟫_ℂ := by
  obtain ⟨d₁, hd₁⟩ := (mem_conservativeOp_domain_iff hβ Z.1).mp Z.2
  obtain ⟨d₂, hd₂⟩ := (mem_conservativeOp_domain_iff hβ W.1).mp W.2
  have hZ : Z = ⟨domainEmb hβ d₁, (mem_conservativeOp_domain_iff hβ _).mpr ⟨d₁, rfl⟩⟩ :=
    Subtype.ext hd₁.symm
  have hW : W = ⟨domainEmb hβ d₂, (mem_conservativeOp_domain_iff hβ _).mpr ⟨d₂, rfl⟩⟩ :=
    Subtype.ext hd₂.symm
  rw [hZ, hW, conservativeOp_domainEmb, conservativeOp_domainEmb]
  change ⟪conservativeOpDom hβ d₁, domainEmb hβ d₂⟫_ℂ =
    -⟪domainEmb hβ d₁, conservativeOpDom hβ d₂⟫_ℂ
  rw [EnergySpace.inner_eq_tsum, EnergySpace.inner_eq_tsum, neg_add, ← tsum_neg, ← tsum_neg]
  rw [add_comm]
  have hkp : ∀ k : ℤ, (k : ℂ) * (pSymbol β k : ℂ) = (mSymbol β k : ℂ) := fun k ↦ by
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, mul_pSymbol_eq_mSymbol hβ k]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    simp only [conservativeOpDom_apply_u, domainEmb_apply_u, domainEmb_apply_h,
      conservativeOpDom_apply_h, CircleSobolev.coeff_neg, Pi.neg_apply, coeff_derivative_two_pi,
      CircleSobolev.coeff_inclusion, coeff_Tβ, map_neg, map_mul, Complex.conj_I, map_intCast]
    calc
      (pSymbol β k : ℂ) * -(-Complex.I * (k : ℂ) * starRingEnd ℂ ((WithLp.ofLp d₁).1.coeff k)) *
          (WithLp.ofLp d₂).2.coeff k
        = Complex.I * ((k : ℂ) * (pSymbol β k : ℂ)) * starRingEnd ℂ ((WithLp.ofLp d₁).1.coeff k) *
            (WithLp.ofLp d₂).2.coeff k := by ring
      _ = Complex.I * (mSymbol β k : ℂ) * starRingEnd ℂ ((WithLp.ofLp d₁).1.coeff k) *
            (WithLp.ofLp d₂).2.coeff k := by rw [hkp k]
      _ = -(starRingEnd ℂ ((WithLp.ofLp d₁).1.coeff k) *
            (-Complex.I * (mSymbol β k : ℂ) * (WithLp.ofLp d₂).2.coeff k)) := by ring
  · refine tsum_congr fun k ↦ ?_
    simp only [conservativeOpDom_apply_h, domainEmb_apply_h, domainEmb_apply_u,
      conservativeOpDom_apply_u, coeff_Tβ, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_neg,
      Pi.neg_apply, coeff_derivative_two_pi, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal]
    calc
      - -Complex.I * (mSymbol β k : ℂ) * starRingEnd ℂ ((WithLp.ofLp d₁).2.coeff k) *
          (WithLp.ofLp d₂).1.coeff k
        = Complex.I * ((k : ℂ) * (pSymbol β k : ℂ)) * starRingEnd ℂ ((WithLp.ofLp d₁).2.coeff k) *
            (WithLp.ofLp d₂).1.coeff k := by rw [hkp k]; ring
      _ = -((pSymbol β k : ℂ) * starRingEnd ℂ ((WithLp.ofLp d₁).2.coeff k) *
            -(Complex.I * (k : ℂ) * (WithLp.ofLp d₂).1.coeff k)) := by ring

/-- The quadratic form of the conservative operator `𝒜` is purely imaginary. -/
theorem re_inner_conservativeOp_self {β : ℝ} (hβ : 0 < β) (Z : (conservativeOp hβ).domain) :
    (⟪conservativeOp hβ Z, (Z : EnergySpace β hβ)⟫_ℂ).re = 0 := by
  have h := inner_conservativeOp_eq_neg hβ Z Z
  rw [← inner_conj_symm (Z : EnergySpace β hβ) (conservativeOp hβ Z)] at h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at hre
  linarith

/-! ### 2. Invertibility of the Fourier resolvent matrices -/

/-- The `2 × 2` Fourier-mode matrix `M_λ(k)` associated with `λ I - 𝒜`. -/
def fourierMatrix (β lam : ℝ) (k : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(lam : ℂ), Complex.I * (mSymbol β k : ℂ)], ![Complex.I * (k : ℂ), (lam : ℂ)]]

theorem fourierMatrix_def (β lam : ℝ) (k : ℤ) :
    fourierMatrix β lam k =
      Matrix.of
        ![![(lam : ℂ), Complex.I * (mSymbol β k : ℂ)],
          ![Complex.I * (k : ℂ), (lam : ℂ)]] := by
  rfl

/-- Explicit determinant `det M_λ(k) = λ² + k m_β(k)` of the Fourier resolvent matrix. -/
theorem det_fourierMatrix (β lam : ℝ) (k : ℤ) :
    (fourierMatrix β lam k).det = ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ) := by
  rw [fourierMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_intCast]
  calc
    (lam : ℂ) * (lam : ℂ) - Complex.I * (mSymbol β k : ℂ) * (Complex.I * (k : ℂ))
      = (lam : ℂ) ^ 2 - Complex.I ^ 2 * ((k : ℂ) * (mSymbol β k : ℂ)) := by ring
    _ = (lam : ℂ) ^ 2 + (k : ℂ) * (mSymbol β k : ℂ) := by rw [Complex.I_sq]; ring

/-- For every `λ > 0` and every Fourier mode `k ∈ ℤ`, the matrix `M_λ(k)` is invertible. -/
theorem isUnit_fourierMatrix {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam) (k : ℤ) :
    IsUnit (fourierMatrix β lam k) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_fourierMatrix]
  have hpos : 0 < lam ^ 2 + (k : ℝ) * mSymbol β k :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (mul_mSymbol_nonneg hβ k)
  exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpos.ne')

/-! ### 3. Resolvent isomorphisms for `λ I ∓ 𝒜` -/

private theorem abs_mul_tanh_div_eq_mul_mSymbol (β : ℝ) (k : ℤ) :
    |(k : ℝ)| * (Real.tanh (β * |(k : ℝ)|) / β) = (k : ℝ) * mSymbol β k := by
  rw [mSymbol_def]
  rcases le_or_gt 0 (k : ℝ) with hk | hk
  · rw [abs_of_nonneg hk]
  · rw [abs_of_neg hk, mul_neg, Real.tanh_neg, neg_div]
    ring

private theorem resolventDenom_lower {β : ℝ} (hβ : 0 < β) (lam : ℝ) (k : ℤ) :
    min (lam ^ 2) (Real.tanh β / β) * (1 + |(k : ℝ)|) ≤
      lam ^ 2 + (k : ℝ) * mSymbol β k := by
  set c₀ := min (lam ^ 2) (Real.tanh β / β)
  have hc₁ : c₀ ≤ lam ^ 2 := min_le_left _ _
  have hc₂ : c₀ ≤ Real.tanh β / β := min_le_right _ _
  by_cases hk : k = 0
  · subst hk; simp [c₀]
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have htanh : Real.tanh β / β ≤ Real.tanh (β * |(k : ℝ)|) / β :=
      div_le_div_of_nonneg_right
        (Real.tanh_strictMono.monotone (le_mul_of_one_le_right hβ.le h1)) hβ.le
    rw [← abs_mul_tanh_div_eq_mul_mSymbol β k]
    calc
      c₀ * (1 + |(k : ℝ)|) = c₀ + c₀ * |(k : ℝ)| := by ring
      _ ≤ lam ^ 2 + (Real.tanh β / β) * |(k : ℝ)| :=
        add_le_add hc₁ (mul_le_mul_of_nonneg_right hc₂ (abs_nonneg _))
      _ ≤ lam ^ 2 + (Real.tanh (β * |(k : ℝ)|) / β) * |(k : ℝ)| :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right htanh (abs_nonneg _))
      _ = lam ^ 2 + |(k : ℝ)| * (Real.tanh (β * |(k : ℝ)|) / β) := by ring

private theorem resolventDenom_const_pos {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam) :
    0 < min (lam ^ 2) (Real.tanh β / β) :=
  lt_min (sq_pos_of_pos hlam)
    (div_pos (by simpa [Real.tanh_zero] using Real.tanh_strictMono hβ) hβ)

private theorem weight_half_le_one_add_abs (k : ℤ) :
    CircleSobolev.weight (1 / 2) k ≤ 1 + |(k : ℝ)| := by
  have h1 : CircleSobolev.weight (1 / 2) k ≤ CircleSobolev.weight 1 k :=
    CircleSobolev.weight_le_weight (by norm_num) k
  simpa [CircleSobolev.weight_def] using h1

private theorem weight_half_eq_mul_neg_half (k : ℤ) :
    CircleSobolev.weight (1 / 2) k = (1 + |(k : ℝ)|) * CircleSobolev.weight (-1 / 2) k := by
  have h1 : CircleSobolev.weight 1 k * CircleSobolev.weight (-1 / 2) k =
      CircleSobolev.weight (1 / 2) k := by
    rw [← CircleSobolev.weight_add]; norm_num
  simpa [CircleSobolev.weight_def] using h1.symm

private theorem resolventDenom_inv_le {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam) (k : ℤ) :
    ‖((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ)‖⁻¹ ≤
      (min (lam ^ 2) (Real.tanh β / β) * (1 + |(k : ℝ)|))⁻¹ := by
  have hden : 0 < lam ^ 2 + (k : ℝ) * mSymbol β k :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (mul_mSymbol_nonneg hβ k)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden]
  exact inv_anti₀ (mul_pos (resolventDenom_const_pos hβ hlam) (by positivity))
    (resolventDenom_lower hβ lam k)

private theorem resolvent_m11_bound {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam) (k : ℤ) :
    CircleSobolev.weight (1 / 2) k *
        ‖(lam : ℂ) / ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ)‖ ≤
      (lam / min (lam ^ 2) (Real.tanh β / β)) * CircleSobolev.weight 0 k := by
  have hc₀ : 0 < min (lam ^ 2) (Real.tanh β / β) := resolventDenom_const_pos hβ hlam
  have h1k : 0 < 1 + |(k : ℝ)| := by positivity
  rw [CircleSobolev.weight_zero_left, mul_one, norm_div, div_eq_mul_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hlam]
  calc
    CircleSobolev.weight (1 / 2) k *
        (lam * ‖((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ)‖⁻¹)
      ≤ (1 + |(k : ℝ)|) * (lam * (min (lam ^ 2) (Real.tanh β / β) * (1 + |(k : ℝ)|))⁻¹) :=
        mul_le_mul (weight_half_le_one_add_abs k)
          (mul_le_mul_of_nonneg_left (resolventDenom_inv_le hβ hlam k) hlam.le)
          (by positivity) h1k.le
    _ = lam / min (lam ^ 2) (Real.tanh β / β) := by field_simp

private theorem resolvent_m12_bound {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam)
    {σ : ℝ} (hσ : |σ| = 1) (k : ℤ) :
    CircleSobolev.weight (1 / 2) k *
        ‖-(σ : ℂ) * Complex.I * (mSymbol β k : ℂ) /
          ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ)‖ ≤
      (1 / (β * min (lam ^ 2) (Real.tanh β / β))) * CircleSobolev.weight (-1 / 2) k := by
  have hc₀ : 0 < min (lam ^ 2) (Real.tanh β / β) := resolventDenom_const_pos hβ hlam
  have h1k : 0 < 1 + |(k : ℝ)| := by positivity
  have hnum : ‖-(σ : ℂ) * Complex.I * (mSymbol β k : ℂ)‖ ≤ 1 / β := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hσ, Complex.norm_I,
      one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact abs_mSymbol_le hβ k
  rw [weight_half_eq_mul_neg_half k, norm_div, div_eq_mul_inv]
  calc
    (1 + |(k : ℝ)|) * CircleSobolev.weight (-1 / 2) k *
        (‖-(σ : ℂ) * Complex.I * (mSymbol β k : ℂ)‖ *
          ‖((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ)‖⁻¹)
      ≤ (1 + |(k : ℝ)|) * CircleSobolev.weight (-1 / 2) k *
          ((1 / β) * (min (lam ^ 2) (Real.tanh β / β) * (1 + |(k : ℝ)|))⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hnum (resolventDenom_inv_le hβ hlam k) (by positivity) (by positivity))
          (mul_nonneg h1k.le (CircleSobolev.weight_nonneg _ _))
    _ = (1 / (β * min (lam ^ 2) (Real.tanh β / β))) * CircleSobolev.weight (-1 / 2) k := by
        field_simp

private theorem resolvent_m21_bound {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam)
    {σ : ℝ} (hσ : |σ| = 1) (k : ℤ) :
    CircleSobolev.weight 0 k *
        ‖-(σ : ℂ) * Complex.I * (k : ℂ) /
          ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ)‖ ≤
      (1 / min (lam ^ 2) (Real.tanh β / β)) * CircleSobolev.weight 0 k := by
  have hc₀ : 0 < min (lam ^ 2) (Real.tanh β / β) := resolventDenom_const_pos hβ hlam
  have h1k : 0 < 1 + |(k : ℝ)| := by positivity
  rw [CircleSobolev.weight_zero_left, one_mul, mul_one, norm_div, div_eq_mul_inv, norm_mul,
    norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hσ, Complex.norm_I, one_mul, one_mul,
    Complex.norm_intCast]
  calc
    |(k : ℝ)| * ‖((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ)‖⁻¹
      ≤ (1 + |(k : ℝ)|) * (min (lam ^ 2) (Real.tanh β / β) * (1 + |(k : ℝ)|))⁻¹ :=
        mul_le_mul (by linarith) (resolventDenom_inv_le hβ hlam k) (by positivity) h1k.le
    _ = 1 / min (lam ^ 2) (Real.tanh β / β) := by field_simp

private theorem resolvent_m22_bound {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam) (k : ℤ) :
    CircleSobolev.weight 0 k *
        ‖(lam : ℂ) / ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ)‖ ≤
      (lam / min (lam ^ 2) (Real.tanh β / β)) * CircleSobolev.weight (-1 / 2) k := by
  have h11 := resolvent_m11_bound hβ hlam k
  have hmul : CircleSobolev.weight (1 / 2) k * CircleSobolev.weight (-1 / 2) k = 1 := by
    rw [← CircleSobolev.weight_add]; norm_num
  rw [CircleSobolev.weight_zero_left, mul_one] at h11
  rw [CircleSobolev.weight_zero_left, one_mul]
  calc
    ‖(lam : ℂ) / ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ)‖
      = (CircleSobolev.weight (1 / 2) k *
          ‖(lam : ℂ) / ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ)‖) *
          CircleSobolev.weight (-1 / 2) k := by
        linear_combination
          -‖(lam : ℂ) / ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ)‖ * hmul
    _ ≤ (lam / min (lam ^ 2) (Real.tanh β / β)) * CircleSobolev.weight (-1 / 2) k :=
        mul_le_mul_of_nonneg_right h11 (CircleSobolev.weight_nonneg _ _)

private def resolventSignEquiv {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam)
    (σ : ℝ) (hσ : σ ^ 2 = 1) : DomainSpace ≃L[ℂ] EnergySpace β hβ := by
  have hσabs : |σ| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hσ, Real.sqrt_one]
  let fwd : DomainSpace →L[ℂ] EnergySpace β hβ :=
    (lam : ℂ) • domainEmb hβ - (σ : ℂ) • conservativeOpDom hβ
  let m11 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev (1 / 2) ℂ :=
    CircleSobolev.fourierMultiplier
      (fun k ↦ (lam : ℂ) / ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ))
      (resolvent_m11_bound hβ hlam)
  let m12 : CircleSobolev (-1 / 2) ℂ →L[ℂ] CircleSobolev (1 / 2) ℂ :=
    CircleSobolev.fourierMultiplier
      (fun k ↦ -(σ : ℂ) * Complex.I * (mSymbol β k : ℂ) /
        ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ))
      (resolvent_m12_bound hβ hlam hσabs)
  let m21 : CircleSobolev 0 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.fourierMultiplier
      (fun k ↦ -(σ : ℂ) * Complex.I * (k : ℂ) /
        ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ))
      (resolvent_m21_bound hβ hlam hσabs)
  let m22 : CircleSobolev (-1 / 2) ℂ →L[ℂ] CircleSobolev 0 ℂ :=
    CircleSobolev.fourierMultiplier
      (fun k ↦ (lam : ℂ) / ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ))
      (resolvent_m22_bound hβ hlam)
  let eStd : EnergySpace β hβ →L[ℂ] CircleSobolev 0 ℂ × CircleSobolev (-1 / 2) ℂ :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).toContinuousLinearMap.comp
      (toStdProd hβ).toContinuousLinearMap
  let p₁ : EnergySpace β hβ →L[ℂ] CircleSobolev 0 ℂ :=
    (ContinuousLinearMap.fst ℂ _ _).comp eStd
  let p₂ : EnergySpace β hβ →L[ℂ] CircleSobolev (-1 / 2) ℂ :=
    (ContinuousLinearMap.snd ℂ _ _).comp eStd
  let inv : EnergySpace β hβ →L[ℂ] DomainSpace :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ _ _).symm.toContinuousLinearMap.comp
      ((m11.comp p₁ + m12.comp p₂).prod (m21.comp p₁ + m22.comp p₂))
  have hden_ne : ∀ k : ℤ, ((lam ^ 2 + (k : ℝ) * mSymbol β k : ℝ) : ℂ) ≠ 0 := fun k ↦
    Complex.ofReal_ne_zero.mpr
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (mul_mSymbol_nonneg hβ k)).ne'
  have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hp1 : ∀ F : EnergySpace β hβ, p₁ F = F.h := fun F ↦ by simp [p₁, eStd]
  have hp2 : ∀ F : EnergySpace β hβ, p₂ F = F.u := fun F ↦ by simp [p₂, eStd]
  have hinv1 : ∀ F : EnergySpace β hβ, (WithLp.ofLp (inv F)).1 = m11 F.h + m12 F.u := fun F ↦ by
    simp [inv, hp1, hp2]
  have hinv2 : ∀ F : EnergySpace β hβ, (WithLp.ofLp (inv F)).2 = m21 F.h + m22 F.u := fun F ↦ by
    simp [inv, hp1, hp2]
  have hfwd_h : ∀ d : DomainSpace,
      (fwd d).h = (lam : ℂ) • (domainEmb hβ d).h - (σ : ℂ) • (conservativeOpDom hβ d).h :=
    fun _ ↦ rfl
  have hfwd_u : ∀ d : DomainSpace,
      (fwd d).u = (lam : ℂ) • (domainEmb hβ d).u - (σ : ℂ) • (conservativeOpDom hβ d).u :=
    fun _ ↦ rfl
  refine ContinuousLinearEquiv.equivOfInverse fwd inv ?_ ?_
  · intro d
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · ext k
      rw [hinv1, CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_fourierMultiplier,
        CircleSobolev.coeff_fourierMultiplier, hfwd_h, hfwd_u]
      simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, Pi.sub_apply, Pi.smul_apply,
        domainEmb_apply_h, domainEmb_apply_u, conservativeOpDom_apply_h, conservativeOpDom_apply_u,
        CircleSobolev.coeff_inclusion, CircleSobolev.coeff_neg, Pi.neg_apply, coeff_Tβ,
        coeff_derivative_two_pi, smul_eq_mul]
      have hd : ((lam : ℂ) ^ 2 + (k : ℂ) * (mSymbol β k : ℂ)) ≠ 0 := by
        simpa [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul,
          Complex.ofReal_intCast] using hden_ne k
      push_cast
      field_simp [hd]
      linear_combination (k : ℂ) * (mSymbol β k : ℂ) * (WithLp.ofLp d).1.coeff k * hσc -
        (σ : ℂ) ^ 2 * (k : ℂ) * (mSymbol β k : ℂ) * (WithLp.ofLp d).1.coeff k * Complex.I_sq
    · ext k
      rw [hinv2, CircleSobolev.coeff_add, Pi.add_apply, CircleSobolev.coeff_fourierMultiplier,
        CircleSobolev.coeff_fourierMultiplier, hfwd_h, hfwd_u]
      simp only [CircleSobolev.coeff_sub, CircleSobolev.coeff_smul, Pi.sub_apply, Pi.smul_apply,
        domainEmb_apply_h, domainEmb_apply_u, conservativeOpDom_apply_h, conservativeOpDom_apply_u,
        CircleSobolev.coeff_inclusion, CircleSobolev.coeff_neg, Pi.neg_apply, coeff_Tβ,
        coeff_derivative_two_pi, smul_eq_mul]
      have hd : ((lam : ℂ) ^ 2 + (k : ℂ) * (mSymbol β k : ℂ)) ≠ 0 := by
        simpa [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul,
          Complex.ofReal_intCast] using hden_ne k
      push_cast
      field_simp [hd]
      linear_combination (k : ℂ) * (mSymbol β k : ℂ) * (WithLp.ofLp d).2.coeff k * hσc -
        (σ : ℂ) ^ 2 * (k : ℂ) * (mSymbol β k : ℂ) * (WithLp.ofLp d).2.coeff k * Complex.I_sq
  · intro F
    refine EnergySpace.ext ?_ ?_
    · ext k
      rw [hfwd_h, CircleSobolev.coeff_sub, Pi.sub_apply, CircleSobolev.coeff_smul,
        CircleSobolev.coeff_smul, Pi.smul_apply, Pi.smul_apply, domainEmb_apply_h,
        conservativeOpDom_apply_h, CircleSobolev.coeff_inclusion, coeff_Tβ, hinv1, hinv2,
        CircleSobolev.coeff_add, CircleSobolev.coeff_add, Pi.add_apply, Pi.add_apply,
        CircleSobolev.coeff_fourierMultiplier, CircleSobolev.coeff_fourierMultiplier,
        CircleSobolev.coeff_fourierMultiplier, CircleSobolev.coeff_fourierMultiplier]
      simp only [smul_eq_mul]
      have hd : ((lam : ℂ) ^ 2 + (k : ℂ) * (mSymbol β k : ℂ)) ≠ 0 := by
        simpa [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul,
          Complex.ofReal_intCast] using hden_ne k
      push_cast
      field_simp [hd]
      linear_combination (k : ℂ) * (mSymbol β k : ℂ) * F.h.coeff k * hσc -
        (σ : ℂ) ^ 2 * (k : ℂ) * (mSymbol β k : ℂ) * F.h.coeff k * Complex.I_sq
    · ext k
      rw [hfwd_u, CircleSobolev.coeff_sub, Pi.sub_apply, CircleSobolev.coeff_smul,
        CircleSobolev.coeff_smul, Pi.smul_apply, Pi.smul_apply, domainEmb_apply_u,
        conservativeOpDom_apply_u, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_neg,
        Pi.neg_apply, coeff_derivative_two_pi, hinv1, hinv2, CircleSobolev.coeff_add,
        CircleSobolev.coeff_add, Pi.add_apply, Pi.add_apply,
        CircleSobolev.coeff_fourierMultiplier, CircleSobolev.coeff_fourierMultiplier,
        CircleSobolev.coeff_fourierMultiplier, CircleSobolev.coeff_fourierMultiplier]
      simp only [smul_eq_mul]
      have hd : ((lam : ℂ) ^ 2 + (k : ℂ) * (mSymbol β k : ℂ)) ≠ 0 := by
        simpa [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul,
          Complex.ofReal_intCast] using hden_ne k
      push_cast
      field_simp [hd]
      linear_combination (k : ℂ) * (mSymbol β k : ℂ) * F.u.coeff k * hσc -
        (σ : ℂ) ^ 2 * (k : ℂ) * (mSymbol β k : ℂ) * F.u.coeff k * Complex.I_sq

private theorem resolventSignEquiv_apply {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (d : DomainSpace) :
    resolventSignEquiv hβ hlam σ hσ d =
      (lam : ℂ) • domainEmb hβ d - (σ : ℂ) • conservativeOpDom hβ d := by
  rfl

/-- For every `λ > 0`, `λ I - 𝒜 : D(𝒜) ≃L[ℂ] ℋ` is a continuous linear isomorphism. -/
def resolventSubEquiv {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam) :
    DomainSpace ≃L[ℂ] EnergySpace β hβ :=
  resolventSignEquiv hβ hlam 1 (by norm_num)

@[simp]
theorem resolventSubEquiv_apply {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam)
    (d : DomainSpace) :
    resolventSubEquiv hβ hlam d = (lam : ℂ) • domainEmb hβ d - conservativeOpDom hβ d := by
  change (lam : ℂ) • domainEmb hβ d - ((1 : ℝ) : ℂ) • conservativeOpDom hβ d = _
  simp

/-- Every positive real `λ > 0` belongs to the resolvent set of the conservative operator `𝒜`. -/
theorem mem_resolventSet_conservativeOp_of_pos {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam) :
    (lam : ℂ) ∈ (conservativeOp hβ).resolventSet :=
  LinearPMap.mem_resolventSet_of_embedding (conservativeOp_domain hβ) (conservativeOp_domainEmb hβ)
    (resolventSubEquiv hβ hlam) (resolventSubEquiv_apply hβ hlam)

/-- Explicit factorization `(λ I - 𝒜)⁻¹ = ι ∘ (λ I - 𝒜)_D⁻¹` for `λ > 0`. -/
theorem resolvent_conservativeOp_of_pos_eq {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam) :
    (conservativeOp hβ).resolvent (lam : ℂ) =
      (domainEmb hβ).comp (resolventSubEquiv hβ hlam).symm.toContinuousLinearMap :=
  LinearPMap.resolvent_eq_of_embedding (conservativeOp_domain hβ) (conservativeOp_domainEmb hβ)
    (resolventSubEquiv hβ hlam) (resolventSubEquiv_apply hβ hlam)

/-- For every `λ > 0`, `λ I + 𝒜 : D(𝒜) ≃L[ℂ] ℋ` is a continuous linear isomorphism. -/
def resolventAddEquiv {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam) :
    DomainSpace ≃L[ℂ] EnergySpace β hβ :=
  resolventSignEquiv hβ hlam (-1) (by norm_num)

@[simp]
theorem resolventAddEquiv_apply {β : ℝ} (hβ : 0 < β) {lam : ℝ} (hlam : 0 < lam)
    (d : DomainSpace) :
    resolventAddEquiv hβ hlam d = (lam : ℂ) • domainEmb hβ d + conservativeOpDom hβ d := by
  change (lam : ℂ) • domainEmb hβ d - ((-1 : ℝ) : ℂ) • conservativeOpDom hβ d = _
  simp [sub_eq_add_neg]

/-- Every negative real `-λ` (`λ > 0`) belongs to the resolvent set of `𝒜`. -/
theorem neg_mem_resolventSet_conservativeOp_of_pos {β : ℝ} (hβ : 0 < β) {lam : ℝ}
    (hlam : 0 < lam) :
    (-(lam : ℂ)) ∈ (conservativeOp hβ).resolventSet := by
  refine LinearPMap.mem_resolventSet_of_embedding (conservativeOp_domain hβ)
    (conservativeOp_domainEmb hβ) ((resolventAddEquiv hβ hlam).trans (ContinuousLinearEquiv.neg ℂ))
    fun d ↦ ?_
  change -(resolventAddEquiv hβ hlam d) = (-(lam : ℂ)) • domainEmb hβ d - conservativeOpDom hβ d
  rw [resolventAddEquiv_apply, neg_add, neg_smul, sub_eq_add_neg]

/-! ### 4. Skew-adjointness and generation of the conservative unitary group -/

/-- The operator `-i 𝒜` is self-adjoint on the energy space `ℋ`. -/
theorem isSelfAdjoint_neg_I_smul_conservativeOp {β : ℝ} (hβ : 0 < β) :
    IsSelfAdjoint ((-Complex.I) • conservativeOp hβ) := by
  set T : EnergySpace β hβ →ₗ.[ℂ] EnergySpace β hβ := (-Complex.I) • conservativeOp hβ
  have hT_dense : Dense (T.domain : Set (EnergySpace β hβ)) := by
    simpa only [T, LinearPMap.smul_domain] using dense_conservativeOp_domain hβ
  have hform : T.IsFormalAdjoint T := by
    intro Z W
    change ⟪(-Complex.I) • conservativeOp hβ Z, (W : EnergySpace β hβ)⟫_ℂ =
      ⟪(Z : EnergySpace β hβ), (-Complex.I) • conservativeOp hβ W⟫_ℂ
    rw [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg,
      inner_conservativeOp_eq_neg hβ Z W]
    ring
  have hadd : ∀ φ : EnergySpace β hβ,
      ∃ Z : T.domain, T Z + Complex.I • (Z : EnergySpace β hβ) = φ := by
    intro φ
    let d := (resolventSubEquiv hβ zero_lt_one).symm ((-Complex.I) • φ)
    have hmem : domainEmb hβ d ∈ T.domain :=
      (mem_conservativeOp_domain_iff hβ _).mpr ⟨d, rfl⟩
    refine ⟨⟨domainEmb hβ d, hmem⟩, ?_⟩
    change (-Complex.I) • conservativeOp hβ ⟨domainEmb hβ d, hmem⟩ +
      Complex.I • domainEmb hβ d = φ
    rw [conservativeOp_domainEmb]
    have happ := (resolventSubEquiv hβ zero_lt_one).apply_symm_apply ((-Complex.I) • φ)
    rw [resolventSubEquiv_apply, Complex.ofReal_one, one_smul] at happ
    calc
      (-Complex.I) • conservativeOpDom hβ d + Complex.I • domainEmb hβ d
        = Complex.I • (domainEmb hβ d - conservativeOpDom hβ d) := by
          rw [smul_sub, neg_smul]; abel
      _ = Complex.I • ((-Complex.I) • φ) := by rw [happ]
      _ = φ := by rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hsub : ∀ φ : EnergySpace β hβ,
      ∃ Z : T.domain, T Z - Complex.I • (Z : EnergySpace β hβ) = φ := by
    intro φ
    let d := (resolventAddEquiv hβ zero_lt_one).symm (Complex.I • φ)
    have hmem : domainEmb hβ d ∈ T.domain :=
      (mem_conservativeOp_domain_iff hβ _).mpr ⟨d, rfl⟩
    refine ⟨⟨domainEmb hβ d, hmem⟩, ?_⟩
    change (-Complex.I) • conservativeOp hβ ⟨domainEmb hβ d, hmem⟩ -
      Complex.I • domainEmb hβ d = φ
    rw [conservativeOp_domainEmb]
    have happ := (resolventAddEquiv hβ zero_lt_one).apply_symm_apply (Complex.I • φ)
    rw [resolventAddEquiv_apply, Complex.ofReal_one, one_smul] at happ
    calc
      (-Complex.I) • conservativeOpDom hβ d - Complex.I • domainEmb hβ d
        = (-Complex.I) • (domainEmb hβ d + conservativeOpDom hβ d) := by
          rw [smul_add, neg_smul, neg_smul, sub_eq_add_neg]; abel
      _ = (-Complex.I) • (Complex.I • φ) := by rw [happ]
      _ = φ := by rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [LinearPMap.isSelfAdjoint_def]
  have hle1 : T ≤ T.adjoint := hform.le_adjoint hT_dense
  have hdom : T.adjoint.domain ≤ T.domain := by
    intro y hy
    set z : EnergySpace β hβ := T.adjoint ⟨y, hy⟩
    obtain ⟨w, hw⟩ := hadd (z + Complex.I • y)
    obtain ⟨x, hx⟩ := hsub (y - (w : EnergySpace β hβ))
    have hinner : ⟪y - (w : EnergySpace β hβ), y - (w : EnergySpace β hβ)⟫_ℂ = 0 := by
      have hadj : ⟪T x, y⟫_ℂ = ⟪(x : EnergySpace β hβ), z⟫_ℂ := by
        rw [← inner_conj_symm (T x) y, ← T.adjoint_isFormalAdjoint hT_dense ⟨y, hy⟩ x,
          inner_conj_symm]
      rw [show ⟪y - (w : EnergySpace β hβ), y - (w : EnergySpace β hβ)⟫_ℂ =
        ⟪T x - Complex.I • (x : EnergySpace β hβ), y - (w : EnergySpace β hβ)⟫_ℂ by rw [hx]]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hadj, hform x w]
      simp only [inner_smul_left, Complex.conj_I]
      have hxw : ⟪(x : EnergySpace β hβ), T w + Complex.I • (w : EnergySpace β hβ)⟫_ℂ =
          ⟪(x : EnergySpace β hβ), z + Complex.I • y⟫_ℂ := by rw [hw]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right] at hxw
      linear_combination -hxw
    have hyw : y = (w : EnergySpace β hβ) := sub_eq_zero.mp (inner_self_eq_zero.mp hinner)
    rw [hyw]
    exact w.2
  refine le_antisymm ?_ hle1
  refine ⟨hdom, fun x y hxy ↦ ?_⟩
  have hy' : (⟨(y : EnergySpace β hβ), hle1.1 y.2⟩ : T.adjoint.domain) = x :=
    Subtype.ext hxy.symm
  rw [← hy']
  exact (hle1.2 rfl).symm

/-- The conservative operator `𝒜` is skew-adjoint (`𝒜* = -𝒜`). -/
theorem adjoint_conservativeOp_eq_neg {β : ℝ} (hβ : 0 < β) :
    (conservativeOp hβ).adjoint = -conservativeOp hβ := by
  have hsa : ((-Complex.I) • conservativeOp hβ).adjoint = (-Complex.I) • conservativeOp hβ :=
    LinearPMap.isSelfAdjoint_def.mp (isSelfAdjoint_neg_I_smul_conservativeOp hβ)
  rw [LinearPMap.adjoint_smul (conservativeOp hβ) (neg_ne_zero.mpr Complex.I_ne_zero), map_neg,
    Complex.conj_I, neg_neg] at hsa
  have hdom : (conservativeOp hβ).adjoint.domain = (-conservativeOp hβ).domain := by
    have h := congrArg LinearPMap.domain hsa
    simpa only [LinearPMap.smul_domain, LinearPMap.neg_domain] using h
  refine LinearPMap.ext hdom fun x hx hx' ↦ ?_
  have happ : (Complex.I • (conservativeOp hβ).adjoint) ⟨x, hx⟩ =
      ((-Complex.I) • conservativeOp hβ) ⟨x, hx'⟩ := by
    exact hsa.le.2 (x := ⟨x, hx⟩) (y := ⟨x, hx'⟩) rfl
  change Complex.I • (conservativeOp hβ).adjoint ⟨x, hx⟩ =
    (-Complex.I) • conservativeOp hβ ⟨x, hx'⟩ at happ
  have hmul := congrArg ((-Complex.I) • ·) happ
  rw [smul_smul, smul_smul, neg_mul, neg_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    neg_one_smul] at hmul
  exact hmul

private theorem I_smul_neg_I_smul_conservativeOp {β : ℝ} (hβ : 0 < β) :
    Complex.I • ((-Complex.I) • conservativeOp hβ) = conservativeOp hβ := by
  refine LinearPMap.ext rfl fun x hx hx' ↦ ?_
  change Complex.I • ((-Complex.I) • conservativeOp hβ ⟨x, hx'⟩) = conservativeOp hβ ⟨x, hx'⟩
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- By Stone's theorem, `𝒜` generates a unique strongly continuous unitary group on `ℋ`. -/
theorem existsUnique_conservativeGroup {β : ℝ} (hβ : 0 < β) :
    ∃! U : StronglyContinuousGroup (EnergySpace β hβ),
      ∃ hU : U.IsUnitary, U.complexGenerator hU = conservativeOp hβ := by
  simpa only [I_smul_neg_I_smul_conservativeOp hβ] using
    (isSelfAdjoint_neg_I_smul_conservativeOp hβ).existsUnique_isUnitary_complexGenerator_eq_I_smul

/-- The strongly continuous unitary group `{e^{t𝒜}}_{t ∈ ℝ}` generated by `𝒜`. -/
def conservativeGroup {β : ℝ} (hβ : 0 < β) : StronglyContinuousGroup (EnergySpace β hβ) :=
  (existsUnique_conservativeGroup hβ).exists.choose

/-- The conservative group is unitary on `ℋ`. -/
theorem conservativeGroup_isUnitary {β : ℝ} (hβ : 0 < β) :
    (conservativeGroup hβ).IsUnitary :=
  (existsUnique_conservativeGroup hβ).exists.choose_spec.choose

/-- The complex generator of `conservativeGroup hβ` is `conservativeOp hβ`. -/
theorem conservativeGroup_complexGenerator {β : ℝ} (hβ : 0 < β) :
    (conservativeGroup hβ).complexGenerator (conservativeGroup_isUnitary hβ) =
      conservativeOp hβ :=
  (existsUnique_conservativeGroup hβ).exists.choose_spec.choose_spec

private theorem conservativeGroup_generator {β : ℝ} (hβ : 0 < β) :
    (conservativeGroup hβ).toSemigroup.generator = (conservativeOp hβ).restrictScalars ℝ := by
  rw [← (conservativeGroup hβ).generator_def,
    ← (conservativeGroup hβ).complexGenerator_restrictScalars (conservativeGroup_isUnitary hβ),
    conservativeGroup_complexGenerator hβ]

/-- Conservation of the energy norm along orbits of the conservative group. -/
theorem conservativeGroup_norm_eq {β : ℝ} (hβ : 0 < β) (t : ℝ) (Z₀ : EnergySpace β hβ) :
    ‖conservativeGroup hβ t Z₀‖ = ‖Z₀‖ :=
  (conservativeGroup_isUnitary hβ).norm_map t Z₀

/-- Every orbit `t ↦ S(t) Z₀` is a mild solution of the conservative Cauchy problem. -/
theorem conservativeGroup_isMildSolution {β : ℝ} (hβ : 0 < β) (Z₀ : EnergySpace β hβ) :
    IsMildSolution ((conservativeOp hβ).restrictScalars ℝ) Z₀
      (fun t ↦ conservativeGroup hβ t Z₀) := by
  have hm := (conservativeGroup hβ).toSemigroup.isMildSolution_realOperator Z₀
  rw [conservativeGroup_generator hβ] at hm
  rw [isMildSolution_iff] at hm ⊢
  refine ⟨hm.1, ?_, ?_, ?_⟩
  · refine hm.2.1.congr fun t ht ↦ ?_
    dsimp only
    rw [StronglyContinuousGroup.toSemigroup_realOperator_of_nonneg _ ht]
  · simp
  · intro t ht
    obtain ⟨hmem, heq⟩ := hm.2.2.2 t ht
    have hint : ∫ s in Set.Ioc 0 t, conservativeGroup hβ s Z₀ =
        ∫ s in Set.Ioc 0 t, (conservativeGroup hβ).toSemigroup.realOperator s Z₀ :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [StronglyContinuousGroup.toSemigroup_realOperator_of_nonneg _ hs.1.le]
    refine ⟨hint.symm ▸ hmem, ?_⟩
    rw [show (⟨∫ s in Set.Ioc 0 t, conservativeGroup hβ s Z₀, hint.symm ▸ hmem⟩ :
        ((conservativeOp hβ).restrictScalars ℝ).domain) =
      ⟨∫ s in Set.Ioc 0 t, (conservativeGroup hβ).toSemigroup.realOperator s Z₀, hmem⟩ from
        Subtype.ext hint, heq,
      StronglyContinuousGroup.toSemigroup_realOperator_of_nonneg _ ht]

/-- Uniqueness of mild solutions to the conservative Cauchy problem on `[0, ∞)`. -/
theorem conservativeGroup_unique_mildSolution {β : ℝ} (hβ : 0 < β) (Z₀ : EnergySpace β hβ)
    {u : ℝ → EnergySpace β hβ}
    (hu : IsMildSolution ((conservativeOp hβ).restrictScalars ℝ) Z₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = conservativeGroup hβ t Z₀ := by
  rw [← conservativeGroup_generator hβ] at hu
  rw [hu.eq_realOperator ht, StronglyContinuousGroup.toSemigroup_realOperator_of_nonneg _ ht]

/-- For `Z₀ ∈ D(𝒜)`, the orbit `t ↦ S(t) Z₀` is a classical solution of the conservative Cauchy
problem. -/
theorem conservativeGroup_isClassicalSolution {β : ℝ} (hβ : 0 < β)
    (Z₀ : (conservativeOp hβ).domain) :
    IsClassicalSolution ((conservativeOp hβ).restrictScalars ℝ) (Z₀ : EnergySpace β hβ)
      (fun t ↦ conservativeGroup hβ t (Z₀ : EnergySpace β hβ)) := by
  have hmem : (Z₀ : EnergySpace β hβ) ∈ (conservativeGroup hβ).toSemigroup.domain := by
    rw [← (conservativeGroup hβ).toSemigroup.generator_domain, conservativeGroup_generator hβ,
      LinearPMap.mem_restrictScalars_domain]
    exact Z₀.2
  have hc := (conservativeGroup hβ).toSemigroup.isClassicalSolution_realOperator ⟨Z₀.1, hmem⟩
  rw [conservativeGroup_generator hβ] at hc
  rw [isClassicalSolution_iff] at hc ⊢
  refine ⟨by simp, ?_⟩
  obtain ⟨_, u', hu'c, hu'd⟩ := hc
  refine ⟨u', hu'c, fun t ht ↦ ?_⟩
  obtain ⟨htdom, hderiv, heq⟩ := hu'd t ht
  have heqOn : Set.EqOn (fun s ↦ conservativeGroup hβ s (Z₀ : EnergySpace β hβ))
      (fun s ↦ (conservativeGroup hβ).toSemigroup.realOperator s (Z₀ : EnergySpace β hβ))
      (Set.Ici 0) := fun s hs ↦
    congrArg (fun T : EnergySpace β hβ →L[ℝ] EnergySpace β hβ ↦ T (Z₀ : EnergySpace β hβ))
      (StronglyContinuousGroup.toSemigroup_realOperator_of_nonneg (conservativeGroup hβ) hs).symm
  have htEq : conservativeGroup hβ t (Z₀ : EnergySpace β hβ) =
      (conservativeGroup hβ).toSemigroup.realOperator t (Z₀ : EnergySpace β hβ) := heqOn ht
  have hdom' : conservativeGroup hβ t (Z₀ : EnergySpace β hβ) ∈
      ((conservativeOp hβ).restrictScalars ℝ).domain := htEq.symm ▸ htdom
  refine ⟨hdom', hderiv.congr heqOn htEq, ?_⟩
  rw [heq]
  congr 1
  exact Subtype.ext htEq.symm

/-- Uniqueness of classical solutions to the conservative Cauchy problem on `[0, ∞)`. -/
theorem conservativeGroup_unique_classicalSolution {β : ℝ} (hβ : 0 < β) (Z₀ : EnergySpace β hβ)
    {u : ℝ → EnergySpace β hβ}
    (hu : IsClassicalSolution ((conservativeOp hβ).restrictScalars ℝ) Z₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = conservativeGroup hβ t Z₀ := by
  rw [← conservativeGroup_generator hβ] at hu
  rw [hu.eq_realOperator ht, StronglyContinuousGroup.toSemigroup_realOperator_of_nonneg _ ht]

private theorem conservativeGroup_reflect_generator {β : ℝ} (hβ : 0 < β) :
    (conservativeGroup hβ).reflect.toSemigroup.generator =
      -((conservativeOp hβ).restrictScalars ℝ) := by
  rw [← (conservativeGroup hβ).reflect.generator_def,
    (conservativeGroup hβ).reflect_generator,
    (conservativeGroup hβ).generator_def,
    conservativeGroup_generator hβ]

private theorem mem_conservativeGroup_domain_iff {β : ℝ} (hβ : 0 < β) (x : EnergySpace β hβ) :
    x ∈ (conservativeGroup hβ).domain ↔ x ∈ (conservativeOp hβ).domain := by
  rw [← (conservativeGroup hβ).generator_domain, (conservativeGroup hβ).generator_def,
    conservativeGroup_generator hβ, LinearPMap.mem_restrictScalars_domain]

private theorem conservativeGroup_generator_apply {β : ℝ} (hβ : 0 < β)
    (x : EnergySpace β hβ) (hx : x ∈ (conservativeGroup hβ).generator.domain)
    (hx' : x ∈ (conservativeOp hβ).domain) :
    (conservativeGroup hβ).generator ⟨x, hx⟩ = conservativeOp hβ ⟨x, hx'⟩ := by
  have h1 : (conservativeGroup hβ).generator = (conservativeOp hβ).restrictScalars ℝ := by
    rw [(conservativeGroup hβ).generator_def, conservativeGroup_generator hβ]
  generalize (conservativeGroup hβ).generator = G at h1 hx ⊢
  subst h1
  exact (conservativeOp hβ).restrictScalars_apply ℝ ⟨x, hx⟩

private theorem intervalIntegral_eq_neg_setIntegral_neg {β : ℝ} {hβ : 0 < β}
    {u : ℝ → EnergySpace β hβ} {t : ℝ} (ht : t ≤ 0) :
    (∫ s in (0 : ℝ)..t, u s) = -(∫ r in Set.Ioc 0 (-t), u (-r)) := by
  rw [intervalIntegral.integral_symm t 0]
  congr 1
  rw [← intervalIntegral.integral_of_le (neg_nonneg.mpr ht)]
  have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -t) (f := u)).symm
  simp only [neg_neg, neg_zero] at h
  exact h

/-- For every `Z₀ ∈ ℋ`, the conservative orbit `t ↦ S(t) Z₀` is continuous on all of `ℝ`. -/
theorem conservativeGroup_continuous {β : ℝ} (hβ : 0 < β) (Z₀ : EnergySpace β hβ) :
    Continuous (fun t : ℝ ↦ conservativeGroup hβ t Z₀) :=
  (conservativeGroup hβ).continuous_orbit Z₀

/-- Every orbit `t ↦ S(t) Z₀` satisfies the two-sided mild integral equation on all of `ℝ`:
`∫₀ᵗ S(s) Z₀ ds ∈ D(𝒜)` and `𝒜 (∫₀ᵗ S(s) Z₀ ds) = S(t) Z₀ - Z₀` for every `t ∈ ℝ`. -/
theorem conservativeGroup_mild_all {β : ℝ} (hβ : 0 < β) (Z₀ : EnergySpace β hβ) (t : ℝ) :
    ∃ hmem : (∫ s in (0 : ℝ)..t, conservativeGroup hβ s Z₀) ∈ (conservativeOp hβ).domain,
      conservativeOp hβ ⟨∫ s in (0 : ℝ)..t, conservativeGroup hβ s Z₀, hmem⟩ =
        conservativeGroup hβ t Z₀ - Z₀ := by
  rcases le_total 0 t with ht | ht
  · have hm := conservativeGroup_isMildSolution hβ Z₀
    have hmem_r := hm.integral_mem_domain ht
    have hmem : (∫ s in Set.Ioc 0 t, conservativeGroup hβ s Z₀) ∈ (conservativeOp hβ).domain :=
      ((conservativeOp hβ).mem_restrictScalars_domain ℝ).mp hmem_r
    have heq := hm.map_integral_eq_sub ht
    rw [LinearPMap.restrictScalars_apply] at heq
    have hint : (∫ s in (0 : ℝ)..t, conservativeGroup hβ s Z₀) =
        ∫ s in Set.Ioc 0 t, conservativeGroup hβ s Z₀ := intervalIntegral.integral_of_le ht
    refine ⟨hint.symm ▸ hmem, ?_⟩
    rw [← heq]
    congr 1
    exact Subtype.ext hint
  · have hm := (conservativeGroup hβ).reflect.toSemigroup.isMildSolution_realOperator Z₀
    rw [conservativeGroup_reflect_generator hβ] at hm
    have hr : 0 ≤ -t := neg_nonneg.mpr ht
    have hmem_ref := hm.integral_mem_domain hr
    have heq_ref := hm.map_integral_eq_sub hr
    have hcongr :
        (∫ r in Set.Ioc 0 (-t), (conservativeGroup hβ).reflect.toSemigroup.realOperator r Z₀) =
          ∫ r in Set.Ioc 0 (-t), conservativeGroup hβ (-r) Z₀ :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr' ↦ by
        rw [StronglyContinuousGroup.reflect_toSemigroup_realOperator_of_nonneg _ hr'.1.le]
    have hmem_ref' :
        (∫ r in Set.Ioc 0 (-t), (conservativeGroup hβ).reflect.toSemigroup.realOperator r Z₀) ∈
          (conservativeOp hβ).domain := by
      rw [LinearPMap.neg_domain, LinearPMap.mem_restrictScalars_domain] at hmem_ref
      exact hmem_ref
    have hmem_pos : (∫ r in Set.Ioc 0 (-t), conservativeGroup hβ (-r) Z₀) ∈
        (conservativeOp hβ).domain := hcongr ▸ hmem_ref'
    have hint := intervalIntegral_eq_neg_setIntegral_neg
      (u := fun s ↦ conservativeGroup hβ s Z₀) ht
    have hmem : (∫ s in (0 : ℝ)..t, conservativeGroup hβ s Z₀) ∈ (conservativeOp hβ).domain := by
      rw [hint]; exact (conservativeOp hβ).domain.neg_mem hmem_pos
    refine ⟨hmem, ?_⟩
    have hsub : (⟨∫ s in (0 : ℝ)..t, conservativeGroup hβ s Z₀, hmem⟩ :
        (conservativeOp hβ).domain) =
        -⟨∫ r in Set.Ioc 0 (-t), conservativeGroup hβ (-r) Z₀, hmem_pos⟩ :=
      Subtype.ext hint
    rw [hsub, LinearPMap.map_neg]
    rw [LinearPMap.neg_apply, LinearPMap.restrictScalars_apply,
      StronglyContinuousGroup.reflect_toSemigroup_realOperator_of_nonneg _ hr, neg_neg] at heq_ref
    rw [← heq_ref]
    congr 2
    exact Subtype.ext hcongr.symm

/-- Two-sided uniqueness of mild solutions to the conservative Cauchy problem on all of `ℝ`. -/
theorem conservativeGroup_unique_mild_all {β : ℝ} (hβ : 0 < β) (Z₀ : EnergySpace β hβ)
    {u : ℝ → EnergySpace β hβ} (hcont : Continuous u) (hu0 : u 0 = Z₀)
    (hmild : ∀ t : ℝ, ∃ hmem : (∫ s in (0 : ℝ)..t, u s) ∈ (conservativeOp hβ).domain,
      conservativeOp hβ ⟨∫ s in (0 : ℝ)..t, u s, hmem⟩ = u t - Z₀)
    (t : ℝ) :
    u t = conservativeGroup hβ t Z₀ := by
  rcases le_total 0 t with ht | ht
  · have hu : IsMildSolution ((conservativeOp hβ).restrictScalars ℝ) Z₀ u := by
      rw [isMildSolution_iff]
      refine ⟨inferInstance, hcont.continuousOn, hu0, fun s hs ↦ ?_⟩
      obtain ⟨hmem, heq⟩ := hmild s
      have hint : (∫ r in (0 : ℝ)..s, u r) = ∫ r in Set.Ioc 0 s, u r :=
        intervalIntegral.integral_of_le hs
      have hmem' : (∫ r in Set.Ioc 0 s, u r) ∈ (conservativeOp hβ).domain := hint ▸ hmem
      refine ⟨((conservativeOp hβ).mem_restrictScalars_domain ℝ).mpr hmem', ?_⟩
      rw [LinearPMap.restrictScalars_apply, ← heq]
      congr 1
      exact Subtype.ext hint.symm
    exact conservativeGroup_unique_mildSolution hβ Z₀ hu ht
  · have hv : IsMildSolution ((conservativeGroup hβ).reflect.toSemigroup.generator) Z₀
        (fun r ↦ u (-r)) := by
      rw [conservativeGroup_reflect_generator hβ, isMildSolution_iff]
      refine ⟨inferInstance, (hcont.comp continuous_neg).continuousOn, by simpa using hu0,
        fun r hr ↦ ?_⟩
      obtain ⟨hmem, heq⟩ := hmild (-r)
      have hint := intervalIntegral_eq_neg_setIntegral_neg (u := u) (neg_nonpos.mpr hr)
      simp only [neg_neg] at hint
      have hmem_pos : (∫ s in Set.Ioc 0 r, u (-s)) ∈ (conservativeOp hβ).domain := by
        have h1 : -(∫ s in (0 : ℝ)..(-r), u s) ∈ (conservativeOp hβ).domain :=
          (conservativeOp hβ).domain.neg_mem hmem
        rwa [hint, neg_neg] at h1
      have hmem_neg : (∫ s in Set.Ioc 0 r, u (-s)) ∈
          (-((conservativeOp hβ).restrictScalars ℝ)).domain := by
        rw [LinearPMap.neg_domain, LinearPMap.mem_restrictScalars_domain]
        exact hmem_pos
      refine ⟨hmem_neg, ?_⟩
      rw [LinearPMap.neg_apply, LinearPMap.restrictScalars_apply, ← heq]
      have hsub : (⟨∫ s in (0 : ℝ)..(-r), u s, hmem⟩ : (conservativeOp hβ).domain) =
          -⟨∫ s in Set.Ioc 0 r, u (-s), hmem_pos⟩ := Subtype.ext hint
      rw [hsub, LinearPMap.map_neg]
    have hEq := hv.eq_realOperator (neg_nonneg.mpr ht)
    rw [StronglyContinuousGroup.reflect_toSemigroup_realOperator_of_nonneg _ (neg_nonneg.mpr ht),
      neg_neg] at hEq
    simpa only [neg_neg] using hEq

/-- Domain invariance of the conservative group: `S(t) Z₀ ∈ D(𝒜)` for all `Z₀ ∈ D(𝒜)` and
`t ∈ ℝ`. -/
theorem conservativeGroup_mem_domain {β : ℝ} (hβ : 0 < β)
    (Z₀ : (conservativeOp hβ).domain) (t : ℝ) :
    conservativeGroup hβ t (Z₀ : EnergySpace β hβ) ∈ (conservativeOp hβ).domain := by
  have hmem0 : (Z₀ : EnergySpace β hβ) ∈ (conservativeGroup hβ).domain :=
    (mem_conservativeGroup_domain_iff hβ Z₀.1).mpr Z₀.2
  exact (mem_conservativeGroup_domain_iff hβ _).mp
    ((conservativeGroup hβ).map_mem_domain ⟨Z₀.1, hmem0⟩ t)

/-- For `Z₀ ∈ D(𝒜)`, the conservative orbit `t ↦ S(t) Z₀` is differentiable at every `t ∈ ℝ` with
derivative `𝒜 (S(t) Z₀)`. -/
theorem conservativeGroup_hasDerivAt {β : ℝ} (hβ : 0 < β)
    (Z₀ : (conservativeOp hβ).domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ conservativeGroup hβ s (Z₀ : EnergySpace β hβ))
      (conservativeOp hβ
        ⟨conservativeGroup hβ t (Z₀ : EnergySpace β hβ),
          conservativeGroup_mem_domain hβ Z₀ t⟩) t := by
  have hmem0 : (Z₀ : EnergySpace β hβ) ∈ (conservativeGroup hβ).domain :=
    (mem_conservativeGroup_domain_iff hβ Z₀.1).mpr Z₀.2
  have hd := (conservativeGroup hβ).hasDerivAt ⟨Z₀.1, hmem0⟩ t
  rw [← (conservativeGroup hβ).generator_map ⟨Z₀.1, hmem0⟩ t] at hd
  rwa [conservativeGroup_generator_apply hβ _ _ (conservativeGroup_mem_domain hβ Z₀ t)] at hd

/-- For `Z₀ ∈ D(𝒜)`, the map `t ↦ 𝒜 (S(t) Z₀)` is continuous on all of `ℝ`, giving
`S(·) Z₀ ∈ C(ℝ; D(𝒜)) ∩ C¹(ℝ; ℋ)`. -/
theorem conservativeGroup_continuous_op {β : ℝ} (hβ : 0 < β)
    (Z₀ : (conservativeOp hβ).domain) :
    Continuous (fun t : ℝ ↦
      conservativeOp hβ
        ⟨conservativeGroup hβ t (Z₀ : EnergySpace β hβ),
          conservativeGroup_mem_domain hβ Z₀ t⟩) := by
  have hmem0 : (Z₀ : EnergySpace β hβ) ∈ (conservativeGroup hβ).domain :=
    (mem_conservativeGroup_domain_iff hβ Z₀.1).mpr Z₀.2
  have heq : (fun t : ℝ ↦
      conservativeOp hβ
        ⟨conservativeGroup hβ t (Z₀ : EnergySpace β hβ),
          conservativeGroup_mem_domain hβ Z₀ t⟩) =
      fun t : ℝ ↦ conservativeGroup hβ t (conservativeOp hβ Z₀) := by
    funext t
    have hmap := (conservativeGroup hβ).generator_map ⟨Z₀.1, hmem0⟩ t
    rw [conservativeGroup_generator_apply hβ _ _ (conservativeGroup_mem_domain hβ Z₀ t),
      conservativeGroup_generator_apply hβ _ _ Z₀.2] at hmap
    exact hmap
  rw [heq]
  exact (conservativeGroup hβ).continuous_orbit (conservativeOp hβ Z₀)

/-- Two-sided uniqueness of classical solutions `u ∈ C(ℝ; D(𝒜)) ∩ C¹(ℝ; ℋ)` to the conservative
Cauchy problem on all of `ℝ`. -/
theorem conservativeGroup_unique_classical_all {β : ℝ} (hβ : 0 < β) (Z₀ : EnergySpace β hβ)
    {u : ℝ → EnergySpace β hβ} (hu0 : u 0 = Z₀)
    (hdom : ∀ t : ℝ, u t ∈ (conservativeOp hβ).domain)
    (hderiv : ∀ t : ℝ, HasDerivAt u (conservativeOp hβ ⟨u t, hdom t⟩) t)
    (hcont : Continuous (fun t : ℝ ↦ conservativeOp hβ ⟨u t, hdom t⟩)) (t : ℝ) :
    u t = conservativeGroup hβ t Z₀ := by
  rcases le_total 0 t with ht | ht
  · have hu : IsClassicalSolution ((conservativeOp hβ).restrictScalars ℝ) Z₀ u := by
      rw [isClassicalSolution_iff]
      refine ⟨hu0, fun s ↦ conservativeOp hβ ⟨u s, hdom s⟩, hcont.continuousOn, fun s _ ↦ ?_⟩
      refine ⟨((conservativeOp hβ).mem_restrictScalars_domain ℝ).mpr (hdom s),
        (hderiv s).hasDerivWithinAt, ?_⟩
      rw [LinearPMap.restrictScalars_apply]
    exact conservativeGroup_unique_classicalSolution hβ Z₀ hu ht
  · have hv : IsClassicalSolution ((conservativeGroup hβ).reflect.toSemigroup.generator) Z₀
        (fun r ↦ u (-r)) := by
      rw [conservativeGroup_reflect_generator hβ, isClassicalSolution_iff]
      refine ⟨by simpa using hu0, fun r ↦ -(conservativeOp hβ ⟨u (-r), hdom (-r)⟩),
        ((hcont.comp continuous_neg).neg).continuousOn, fun r _ ↦ ?_⟩
      have hmem_neg : u (-r) ∈ (-((conservativeOp hβ).restrictScalars ℝ)).domain := by
        rw [LinearPMap.neg_domain, LinearPMap.mem_restrictScalars_domain]
        exact hdom (-r)
      refine ⟨hmem_neg, ?_, ?_⟩
      · have hd := (hderiv (-r)).scomp r (hasDerivAt_neg r)
        simpa only [Function.comp_def, neg_one_smul] using hd.hasDerivWithinAt
      · rw [LinearPMap.neg_apply, LinearPMap.restrictScalars_apply]
    have hEq := hv.eq_realOperator (neg_nonneg.mpr ht)
    rw [StronglyContinuousGroup.reflect_toSemigroup_realOperator_of_nonneg _ (neg_nonneg.mpr ht),
      neg_neg] at hEq
    simpa only [neg_neg] using hEq

/-! ### 5. Damping operator, damped contraction semigroup, and energy dissipation -/

/-- The bounded damping operator `𝒟 = ℬ ℬ*` is self-adjoint on `ℋ`. -/
theorem dampingOp_isSelfAdjoint {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    IsSelfAdjoint (dampingOp hβ a b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro Z W
  change ⟪dampingOp hβ a b Z, W⟫_ℂ = ⟪Z, dampingOp hβ a b W⟫_ℂ
  rw [dampingOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← controlOp_adjoint_eq hβ ha hb, ← ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_left]

/-- Quadratic form identity `⟨𝒟 Z, Z⟩_ℋ = ‖ℬ* Z‖_𝒰²`. -/
theorem inner_dampingOp_self {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (Z : EnergySpace β hβ) :
    ⟪dampingOp hβ a b Z, Z⟫_ℂ = ((‖controlAdjointOp hβ a b Z‖ ^ 2 : ℝ) : ℂ) := by
  rw [dampingOp_def, ContinuousLinearMap.comp_apply, ← controlOp_adjoint_eq hβ ha hb,
    ← ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    controlOp_adjoint_eq hβ ha hb]
  exact (Complex.ofReal_pow _ 2).symm

/-- Nonnegativity of the damping quadratic form `Re ⟨𝒟 Z, Z⟩_ℋ ≥ 0`. -/
theorem re_inner_dampingOp_self_nonneg {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (Z : EnergySpace β hβ) :
    0 ≤ (⟪dampingOp hβ a b Z, Z⟫_ℂ).re := by
  rw [inner_dampingOp_self hβ ha hb, Complex.ofReal_re]
  positivity

/-- Dissipativity identity `Re ⟨𝒜_d Z, Z⟩_ℋ = -‖ℬ* Z‖_𝒰²` on `D(𝒜_d)`. -/
theorem re_inner_dampedOp_self {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (Z : (dampedOp hβ a b).domain) :
    (⟪dampedOp hβ a b Z, (Z : EnergySpace β hβ)⟫_ℂ).re =
      -(‖controlAdjointOp hβ a b (Z : EnergySpace β hβ)‖ ^ 2) := by
  rw [dampedOp_apply, inner_sub_left, Complex.sub_re, re_inner_conservativeOp_self,
    inner_dampingOp_self hβ ha hb, Complex.ofReal_re, zero_sub]

private theorem dampedOp_restrictScalars_eq_vadd {β : ℝ} (hβ : 0 < β)
    (a b : AddCircle (2 * Real.pi) → ℝ) :
    (dampedOp hβ a b).restrictScalars ℝ =
      (((-(dampingOp hβ a b)).restrictScalars ℝ : EnergySpace β hβ →L[ℝ] EnergySpace β hβ) :
        EnergySpace β hβ →ₗ[ℝ] EnergySpace β hβ) +ᵥ (conservativeOp hβ).restrictScalars ℝ := by
  let B : EnergySpace β hβ →L[ℝ] EnergySpace β hβ := (-(dampingOp hβ a b)).restrictScalars ℝ
  have hdom : ((dampedOp hβ a b).restrictScalars ℝ).domain =
      ((B : EnergySpace β hβ →ₗ[ℝ] EnergySpace β hβ) +ᵥ
        (conservativeOp hβ).restrictScalars ℝ).domain := by
    rw [LinearPMap.restrictScalars_domain, dampedOp_domain, LinearPMap.vadd_domain,
      LinearPMap.restrictScalars_domain]
  refine LinearPMap.ext hdom fun x hx hx' ↦ ?_
  have hx0 : x ∈ (dampedOp hβ a b).domain :=
    ((dampedOp hβ a b).mem_restrictScalars_domain ℝ).mp hx
  have hx1 : x ∈ (conservativeOp hβ).domain := by rwa [dampedOp_domain] at hx0
  rw [(dampedOp hβ a b).restrictScalars_apply ℝ ⟨x, hx⟩, LinearPMap.vadd_apply,
    (conservativeOp hβ).restrictScalars_apply ℝ, dampedOp_apply]
  change conservativeOp hβ ⟨x, hx1⟩ - dampingOp hβ a b x =
    -(dampingOp hβ a b x) + conservativeOp hβ ⟨x, hx1⟩
  rw [sub_eq_neg_add]

/-- The damped generator `𝒜_d = 𝒜 - 𝒟` is maximal dissipative on `ℋ`. -/
theorem isMDissipative_dampedOp {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    IsMDissipative ((dampedOp hβ a b).restrictScalars ℝ) := by
  have hdiss : IsDissipative ((dampedOp hβ a b).restrictScalars ℝ) := by
    let _ : InnerProductSpace ℝ (EnergySpace β hβ) :=
      InnerProductSpace.rclikeToReal ℂ (EnergySpace β hβ)
    refine (isDissipative_iff_real_inner_nonpos _).mpr fun Z ↦ ?_
    rw [real_inner_eq_re_inner, (dampedOp hβ a b).restrictScalars_apply ℝ Z,
      RCLike.re_to_complex, re_inner_dampedOp_self hβ ha hb]
    linarith [sq_nonneg ‖controlAdjointOp hβ a b (Z : EnergySpace β hβ)‖]
  let B : EnergySpace β hβ →L[ℝ] EnergySpace β hβ := (-(dampingOp hβ a b)).restrictScalars ℝ
  have hgb : (conservativeGroup hβ).toSemigroup.HasGrowthBound 0 1 :=
    (conservativeGroup_isUnitary hβ).hasGrowthBound_zero_one.toSemigroup
  obtain ⟨T, hTgen, hTgb⟩ :=
    (conservativeGroup hβ).toSemigroup.exists_generator_eq_vadd_of_hasGrowthBound_one hgb B
  rw [conservativeGroup_generator hβ, ← dampedOp_restrictScalars_eq_vadd hβ a b] at hTgen
  have hlam : 0 < ‖B‖ + 1 := by positivity
  have hsurj := T.smul_sub_generator_surjective hTgb (show 0 + ‖B‖ < ‖B‖ + 1 by linarith)
  rw [hTgen] at hsurj
  exact hdiss.isMDissipative hlam hsurj

/-- Existence and uniqueness of the complex-linear contraction semigroup generated by `𝒜_d`. -/
theorem existsUnique_dampedSemigroup {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    ∃! S : ContractionSemigroup (EnergySpace β hβ),
      ∃ hS : S.toStronglyContinuousSemigroup.IsComplexLinear,
        S.toStronglyContinuousSemigroup.complexGenerator hS = dampedOp hβ a b := by
  have hdense :
      Dense (((dampedOp hβ a b).restrictScalars ℝ).domain : Set (EnergySpace β hβ)) := by
    rw [LinearPMap.restrictScalars_domain, Submodule.coe_restrictScalars, dampedOp_domain]
    exact dense_conservativeOp_domain hβ
  obtain ⟨S, hSgen⟩ :=
    (isMDissipative_dampedOp hβ ha hb).exists_contractionSemigroup_generator_eq hdense
  have hSlin : S.toStronglyContinuousSemigroup.IsComplexLinear :=
    S.toStronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars hSgen
  have hScgen : S.toStronglyContinuousSemigroup.complexGenerator hSlin = dampedOp hβ a b :=
    S.toStronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars
      hSlin hSgen
  refine ⟨S, ⟨hSlin, hScgen⟩, ?_⟩
  rintro T ⟨hTlin, hTcgen⟩
  refine ContractionSemigroup.eq_of_generator_eq ?_
  rw [← T.toStronglyContinuousSemigroup.complexGenerator_restrictScalars hTlin, hTcgen, hSgen]

/-- The contraction semigroup `{S_d(t)}_{t ≥ 0}` generated by the damped operator `𝒜_d`. -/
def dampedSemigroup {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    ContractionSemigroup (EnergySpace β hβ) :=
  (existsUnique_dampedSemigroup hβ ha hb).exists.choose

/-- The damped semigroup is complex-linear. -/
theorem dampedSemigroup_isComplexLinear {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.IsComplexLinear :=
  (existsUnique_dampedSemigroup hβ ha hb).exists.choose_spec.choose

/-- The complex generator of `dampedSemigroup hβ ha hb` is `dampedOp hβ a b`. -/
theorem dampedSemigroup_complexGenerator {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.complexGenerator
      (dampedSemigroup_isComplexLinear hβ ha hb) = dampedOp hβ a b :=
  (existsUnique_dampedSemigroup hβ ha hb).exists.choose_spec.choose_spec

private theorem dampedSemigroup_generator {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.generator =
      (dampedOp hβ a b).restrictScalars ℝ := by
  rw [← (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.complexGenerator_restrictScalars
    (dampedSemigroup_isComplexLinear hβ ha hb), dampedSemigroup_complexGenerator hβ ha hb]

/-- The damped semigroup has growth bound `(0, 1)`. -/
theorem dampedSemigroup_hasGrowthBound_zero_one {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x) :
    (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.HasGrowthBound 0 1 :=
  (dampedSemigroup hβ ha hb).hasGrowthBound

/-- Every orbit `t ↦ S_d(t) Z₀` is a mild solution of the damped Cauchy problem. -/
theorem dampedSemigroup_isMildSolution {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (Z₀ : EnergySpace β hβ) :
    IsMildSolution ((dampedOp hβ a b).restrictScalars ℝ) Z₀
      (fun t ↦ (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.realOperator t Z₀) := by
  rw [← dampedSemigroup_generator hβ ha hb]
  exact (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.isMildSolution_realOperator Z₀

/-- Uniqueness of mild solutions to the damped Cauchy problem on `[0, ∞)`. -/
theorem dampedSemigroup_unique_mildSolution {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (Z₀ : EnergySpace β hβ) {u : ℝ → EnergySpace β hβ}
    (hu : IsMildSolution ((dampedOp hβ a b).restrictScalars ℝ) Z₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.realOperator t Z₀ := by
  rw [← dampedSemigroup_generator hβ ha hb] at hu
  exact hu.eq_realOperator ht

/-- For `Z₀ ∈ D(𝒜_d)`, the orbit `t ↦ S_d(t) Z₀` is a classical solution of the damped Cauchy
problem. -/
theorem dampedSemigroup_isClassicalSolution {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (Z₀ : (dampedOp hβ a b).domain) :
    IsClassicalSolution ((dampedOp hβ a b).restrictScalars ℝ) (Z₀ : EnergySpace β hβ)
      (fun t ↦ (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.realOperator t
        (Z₀ : EnergySpace β hβ)) := by
  have hmem : (Z₀ : EnergySpace β hβ) ∈
      (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.domain := by
    rw [← (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.generator_domain,
      dampedSemigroup_generator hβ ha hb, LinearPMap.mem_restrictScalars_domain]
    exact Z₀.2
  rw [← dampedSemigroup_generator hβ ha hb]
  exact (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.isClassicalSolution_realOperator
    ⟨Z₀.1, hmem⟩

/-- Uniqueness of classical solutions to the damped Cauchy problem on `[0, ∞)`. -/
theorem dampedSemigroup_unique_classicalSolution {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (Z₀ : EnergySpace β hβ) {u : ℝ → EnergySpace β hβ}
    (hu : IsClassicalSolution ((dampedOp hβ a b).restrictScalars ℝ) Z₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.realOperator t Z₀ := by
  rw [← dampedSemigroup_generator hβ ha hb] at hu
  exact hu.eq_realOperator ht

/-- The open right half-plane `{z : ℂ | 0 < z.re}` is contained in the resolvent set of `𝒜_d`. -/
theorem mem_resolventSet_dampedOp_of_re_pos {β : ℝ} (hβ : 0 < β)
    {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    {z : ℂ} (hz : 0 < z.re) :
    z ∈ (dampedOp hβ a b).resolventSet := by
  rw [← dampedSemigroup_complexGenerator hβ ha hb]
  exact (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.mem_resolventSet_complexGenerator
    (dampedSemigroup_isComplexLinear hβ ha hb)
    (dampedSemigroup_hasGrowthBound_zero_one hβ ha hb) hz

/-- Energy dissipation identity for classical solutions of the damped system:
`(d/dt) E(Z(t)) = -‖a h(t)‖_{L²}² - ‖b P_β u(t)‖_{L²}²` for `t ≥ 0`. -/
theorem hasDerivWithinAt_energy_damped {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (Z₀ : (dampedOp hβ a b).domain) {t : ℝ} (ht : 0 ≤ t) :
    let Z : ℝ → EnergySpace β hβ := fun s ↦
      (dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.realOperator s
        (Z₀ : EnergySpace β hβ)
    HasDerivWithinAt (fun s ↦ energy hβ (Z s))
      (-(‖mulOp a 0 (Z t).h‖ ^ 2) -
        ‖mulOp b 0 (CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 by norm_num)
          (Pβ hβ (-1 / 2) (Z t).u))‖ ^ 2)
      (Set.Ici 0) t := by
  intro Z
  let _ : InnerProductSpace ℝ (EnergySpace β hβ) :=
    InnerProductSpace.rclikeToReal ℂ (EnergySpace β hβ)
  have hcls := dampedSemigroup_isClassicalSolution hβ ha hb Z₀
  have hderiv : HasDerivWithinAt Z
      (((dampedOp hβ a b).restrictScalars ℝ) ⟨Z t, hcls.mem_domain ht⟩) (Set.Ici 0) t :=
    hcls.hasDerivWithinAt ht
  have hsq : HasDerivWithinAt (fun s ↦ ‖Z s‖ ^ 2)
      (2 * ⟪Z t, ((dampedOp hβ a b).restrictScalars ℝ) ⟨Z t, hcls.mem_domain ht⟩⟫_ℝ)
      (Set.Ici 0) t :=
    hderiv.norm_sq
  have hhalf := hsq.const_mul (1 / 2 : ℝ)
  have hfun : (fun s ↦ (1 / 2 : ℝ) * ‖Z s‖ ^ 2) = fun s ↦ energy hβ (Z s) := by
    funext s; exact (energy_def hβ (Z s)).symm
  rw [hfun] at hhalf
  have hval : (1 / 2 : ℝ) *
      (2 * ⟪Z t, ((dampedOp hβ a b).restrictScalars ℝ) ⟨Z t, hcls.mem_domain ht⟩⟫_ℝ) =
      -(‖mulOp a 0 (Z t).h‖ ^ 2) -
        ‖mulOp b 0 (CircleSobolev.inclusion (show (0 : ℝ) ≤ -1 / 2 + 1 by norm_num)
          (Pβ hβ (-1 / 2) (Z t).u))‖ ^ 2 := by
    rw [real_inner_comm, real_inner_eq_re_inner, (dampedOp hβ a b).restrictScalars_apply ℝ,
      RCLike.re_to_complex, re_inner_dampedOp_self hβ ha hb, controlAdjointOp_apply,
      WithLp.prod_norm_sq_eq_of_L2]
    dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
    ring
  rwa [hval] at hhalf

/-- Contraction bound `‖S_d(t) Z₀‖_ℋ ≤ ‖Z₀‖_ℋ` for all `Z₀ ∈ ℋ` and `t ≥ 0`. -/
theorem dampedSemigroup_norm_le {β : ℝ} (hβ : 0 < β) {a b : AddCircle (2 * Real.pi) → ℝ}
    (ha : ContDiff ℝ ∞ fun x : ℝ ↦ a x) (hb : ContDiff ℝ ∞ fun x : ℝ ↦ b x)
    (Z₀ : EnergySpace β hβ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.realOperator t Z₀‖ ≤ ‖Z₀‖ := by
  have hgb := (dampedSemigroup_hasGrowthBound_zero_one hβ ha hb).bound t ht
  simp only [zero_mul, Real.exp_zero, mul_one] at hgb
  calc
    ‖(dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.realOperator t Z₀‖
      ≤ ‖(dampedSemigroup hβ ha hb).toStronglyContinuousSemigroup.realOperator t‖ * ‖Z₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖Z₀‖ := mul_le_mul_of_nonneg_right hgb (norm_nonneg _)
    _ = ‖Z₀‖ := one_mul _

end Papers.arxiv_2608_25226
