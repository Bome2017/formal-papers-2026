module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs
public import Papers.arxiv_2607_03031.LinearHeat

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spectral Characterization of $H^1_0$ and $D(A)$, Duhamel $H^1_0$ Contraction, and Nonlinear Bounds

This module establishes the spectral and parabolic Duhamel foundations in
$\mathcal{H}^1 = H^1_0(0, 1) \times \mathbb{R}$ for the boundary-shifted Allen–Cahn system
on $(0, 1)$ under standard Lean axioms (strong local/maximal well-posedness for Section 2 Lemma 2.1
and modal ODEs are established in `WellPosednessH1Strong` and `ModalODEs`):

1. **Spectral characterizations of `UnitIntervalH10` and `D(A)` (`h10Spectral`,
   `mem_dirichletLaplacianL2_domain_of_summable`)**:
   orthonormal sine gradient expansion for $H^1_0(0, 1)$ and spectral characterization of the
   Dirichlet Laplacian domain $D(A) = H^2(0, 1) \cap H^1_0(0, 1)$.
2. **Duhamel smoothing and local Lipschitz bounds in `StateSpaceH1` (`mildHeatH10`,
   `norm_mildHeatH10_sub_le`, `continuousOn_mildHeatH10`, `shiftedNonlin`)**:
   $H^1_0$ energy and continuity of the Duhamel operator on $C([s, s + T_0]; L^2(0, 1))$,
   and local Lipschitzness of the shifted nonlinearity $H^1_0 \times \mathbb{R} \to L^2$.

## Source correspondence

Corresponds to `quantitative-rapid-stabilization-s.tex`, Section 2:
- `\label{Dirichlet-Laplace}`: `inner_dirichletLaplacianL2_dirichletSineL2`,
  `mem_dirichletLaplacianL2_domain_of_summable`.
- Supporting $H^1_0$ Duhamel and nonlinear estimates for `\label{Well-posedness-th}` (Lemma 2.1):
  `mildHeatH10`, `norm_mildHeatH10_sub_le`, `continuousOn_mildHeatH10`, `shiftedNonlin`,
  `norm_shiftedNonlin_le`, `norm_shiftedNonlin_sub_le`, `continuous_shiftedNonlin`.

## Formalization Notes

None.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff ENNReal NNReal InnerProductSpace Matrix Topology

public section

namespace Papers.arxiv_2607_03031

/-! ### Section 1: Spectral Characterization of `H^1_0(0, 1)` and `D(A)` -/

/-- Lower bound `1 ≤ λ_{k+1} = ((k + 1) π)^2` on all 1D Dirichlet eigenvalues. -/
theorem one_le_dirichletEigenvalue (k : ℕ) : 1 ≤ dirichletEigenvalue k := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
  have hpi : (1 : ℝ) ≤ ((k : ℝ) + 1) * Real.pi := by nlinarith [Real.two_le_pi]
  rw [dirichletEigenvalue_def]; nlinarith

/-- Continuity on `s` of the modal coordinate `t ↦ ⟪f t, φ_{k+1}⟫` for `ContinuousOn f s`. -/
theorem continuousOn_inner_dirichletSineL2 {f : ℝ → UnitIntervalL2} {s : Set ℝ}
    (hf : ContinuousOn f s) (k : ℕ) :
    ContinuousOn (fun t ↦ ⟪f t, dirichletSineL2 k⟫_ℝ) s := by
  rw [show (fun t ↦ ⟪f t, dirichletSineL2 k⟫_ℝ) =
      fun t ↦ (innerSL ℝ (dirichletSineL2 k)) (f t) from
    funext fun t ↦ by rw [innerSL_apply_apply, real_inner_comm]]
  exact (innerSL ℝ (dirichletSineL2 k)).continuous.comp_continuousOn hf

private lemma continuousOn_finsetSum {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    have hf' : ∀ j ∈ s, ContinuousOn (f j) t := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : ContinuousOn (fun x ↦ f i x + ∑ j ∈ s, f j x) t :=
      (hf i (Finset.mem_insert_self i s)).add (ih hf')
    simpa only [Finset.sum_insert hi] using hsum

private lemma intervalIntegral_finsetSum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ τ in a..b, ∑ i ∈ s, f i τ = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf' : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun τ ↦ ∑ j ∈ s, f j τ) volume a b := by
      have hi' := IntervalIntegrable.sum s hf'
      rwa [show (∑ j ∈ s, f j) = fun τ ↦ ∑ j ∈ s, f j τ from
        funext fun τ ↦ Finset.sum_apply τ s f] at hi'
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum, ih hf']

/-- Summability of an orthonormal series `∑ a_k • e_k` when `∑ a_k^2 < ∞`. -/
theorem summable_of_orthonormal_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {e : ℕ → E} (he : Orthonormal ℝ e) {a : ℕ → ℝ}
    (ha : Summable (fun k ↦ a k ^ 2)) : Summable (fun k ↦ a k • e k) := by
  rw [summable_iff_vanishing_norm]; intro ε hε
  obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing.mp ha) (Iio (ε ^ 2)) (Iio_mem_nhds (sq_pos_of_pos hε))
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hsq : ‖∑ k ∈ s, a k • e k‖ ^ 2 < ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, he.inner_sum]; simpa [sq] using hs₀ s hs
  nlinarith [norm_nonneg (∑ k ∈ s, a k • e k)]

/-- Parseval identity `‖∑' k, a_k e_k‖^2 = ∑' k, a_k^2` for an orthonormal sequence. -/
theorem norm_tsum_sq_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {e : ℕ → E} (he : Orthonormal ℝ e) {a : ℕ → ℝ}
    (ha : Summable (fun k ↦ a k ^ 2)) :
    ‖∑' k : ℕ, a k • e k‖ ^ 2 = ∑' k : ℕ, a k ^ 2 :=
  tendsto_nhds_unique (((continuous_norm.pow 2).continuousAt.tendsto.comp
    (summable_of_orthonormal_smul he ha).hasSum).congr fun s ↦ by
      dsimp only [Function.comp_apply, Pi.pow_apply]
      rw [← real_inner_self_eq_norm_sq, he.inner_sum]; simp [sq]) ha.hasSum

/-- Tail norm identity `‖(∑' k, a_k e_k) - ∑_{j < N} a_j e_j‖^2 = ∑' k, a_{k+N}^2`. -/
theorem norm_tsum_sub_sum_sq_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {e : ℕ → E} (he : Orthonormal ℝ e) {a : ℕ → ℝ}
    (ha : Summable (fun k ↦ a k ^ 2)) (N : ℕ) :
    ‖(∑' k : ℕ, a k • e k) - ∑ j ∈ Finset.range N, a j • e j‖ ^ 2 =
      ∑' k : ℕ, a (k + N) ^ 2 := by
  have htail := (hasSum_nat_add_iff' N).mpr (summable_of_orthonormal_smul he ha).hasSum
  have he' : Orthonormal ℝ (e ∘ (· + N)) := he.comp _ (add_left_injective N)
  have ha' : Summable (fun k ↦ a (k + N) ^ 2) := (summable_nat_add_iff N).mpr ha
  rw [← htail.tsum_eq]
  exact norm_tsum_sq_of_orthonormal he' ha'

/-- Orthonormal basis vector `(1 + λ_{k+1})^{-1/2} φ_{k+1}` of `UnitIntervalH10`. -/
noncomputable def h10SineNormed (k : ℕ) : UnitIntervalH10 :=
  (Real.sqrt (1 + dirichletEigenvalue k))⁻¹ • dirichletSineH10 k

/-- Definitional unfolding of `h10SineNormed`. -/
theorem h10SineNormed_def (k : ℕ) :
    h10SineNormed k = (Real.sqrt (1 + dirichletEigenvalue k))⁻¹ • dirichletSineH10 k := by rfl

/-- Inner product decomposition in `H^1(0, 1)`: `⟪u, v⟫_{H^1} = ⟪u, v⟫_{L^2} + ⟪u_x, v_x⟫_{L^2}`. -/
theorem inner_unitIntervalH1_eq (u v : UnitIntervalH1) :
    ⟪u, v⟫_ℝ = ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ +
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ := by
  have hadd := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u + v)
  have hsub := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u - v)
  rw [show TauCeti.W1p.value (u + v) = TauCeti.W1p.value u + TauCeti.W1p.value v by
        simp only [← TauCeti.W1p.valueL_apply, map_add], TauCeti.W1p.gradient_add] at hadd
  rw [show TauCeti.W1p.value (u - v) = TauCeti.W1p.value u - TauCeti.W1p.value v by
        simp only [← TauCeti.W1p.valueL_apply, map_sub], TauCeti.W1p.gradient_sub] at hsub
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v,
    norm_add_sq_real (TauCeti.W1p.value u) (TauCeti.W1p.value v),
    norm_sub_sq_real (TauCeti.W1p.value u) (TauCeti.W1p.value v),
    norm_add_sq_real (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v),
    norm_sub_sq_real (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)]

/-- Orthonormality of `h10SineNormed` in `UnitIntervalH10`. -/
theorem orthonormal_h10SineNormed : Orthonormal ℝ h10SineNormed := by
  rw [orthonormal_iff_ite]; intro j k
  change ⟪(h10SineNormed j : UnitIntervalH1), (h10SineNormed k : UnitIntervalH1)⟫_ℝ = _
  dsimp only [h10SineNormed]
  rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, inner_unitIntervalH1_eq,
    ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply,
    ← TauCeti.W1p.gradientL_apply, map_smul, map_smul, map_smul, map_smul,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.gradientL_apply, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, value_dirichletSineH10,
    value_dirichletSineH10, inner_gradient_dirichletSineH10, value_dirichletSineH10,
    inner_dirichletSineL2]
  split_ifs with h
  · subst h
    have hp : 0 < 1 + dirichletEigenvalue j := by linarith [dirichletEigenvalue_pos j]
    simp only [mul_one]; rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le]; field_simp [hp.ne']
  · simp

/-- Orthonormal gradient eigenfunctions `λ_{k+1}^{-1/2} (φ_{k+1})_x` in `L^2(0, 1)`. -/
noncomputable def gradSineL2 (k : ℕ) : UnitIntervalL2 :=
  (Real.sqrt (dirichletEigenvalue k))⁻¹ •
    TauCeti.W1p.gradient (dirichletSineH10 k : UnitIntervalH1)

/-- Orthonormality of `gradSineL2` in `UnitIntervalL2`. -/
theorem orthonormal_gradSineL2 : Orthonormal ℝ gradSineL2 := by
  rw [orthonormal_iff_ite]; intro j k; dsimp only [gradSineL2]
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    inner_gradient_dirichletSineH10, value_dirichletSineH10, inner_dirichletSineL2]
  split_ifs with h
  · subst h; have hp : 0 < dirichletEigenvalue j := dirichletEigenvalue_pos j
    rw [mul_one, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le]; field_simp [hp.ne']
  · simp

/-- Modal gradient formula `⟪w_x, gradSineL2 k⟫ = √λ_{k+1} ⟪w, φ_{k+1}⟫` for `w ∈ H^1_0(0, 1)`. -/
theorem inner_gradient_gradSineL2 (w : UnitIntervalH10) (k : ℕ) :
    ⟪TauCeti.W1p.gradient (w : UnitIntervalH1), gradSineL2 k⟫_ℝ =
      Real.sqrt (dirichletEigenvalue k) *
        ⟪TauCeti.W1p.value (w : UnitIntervalH1), dirichletSineL2 k⟫_ℝ := by
  dsimp only [gradSineL2]
  rw [inner_smul_right,
    real_inner_comm (TauCeti.W1p.gradient (dirichletSineH10 k : UnitIntervalH1))
      (TauCeti.W1p.gradient (w : UnitIntervalH1)),
    inner_gradient_dirichletSineH10,
    real_inner_comm (TauCeti.W1p.value (w : UnitIntervalH1)) (dirichletSineL2 k)]
  have hp : 0 < dirichletEigenvalue k := dirichletEigenvalue_pos k
  have hsq : Real.sqrt (dirichletEigenvalue k) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  calc (Real.sqrt (dirichletEigenvalue k))⁻¹ *
        (dirichletEigenvalue k * ⟪TauCeti.W1p.value (w : UnitIntervalH1), dirichletSineL2 k⟫_ℝ)
      = ((Real.sqrt (dirichletEigenvalue k))⁻¹ *
          (Real.sqrt (dirichletEigenvalue k) * Real.sqrt (dirichletEigenvalue k))) *
          ⟪TauCeti.W1p.value (w : UnitIntervalH1), dirichletSineL2 k⟫_ℝ := by
        rw [Real.mul_self_sqrt hp.le]; ring
    _ = Real.sqrt (dirichletEigenvalue k) *
          ⟪TauCeti.W1p.value (w : UnitIntervalH1), dirichletSineL2 k⟫_ℝ := by
        rw [← mul_assoc, inv_mul_cancel₀ hsq, one_mul]

/-- Summability of `λ_{k+1} ⟪w, φ_{k+1}⟫^2` for every `w ∈ H^1_0(0, 1)`. -/
theorem summable_eigenvalue_mul_inner_sq (w : UnitIntervalH10) :
    Summable (fun k : ℕ ↦
      dirichletEigenvalue k *
        ⟪TauCeti.W1p.value (w : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2) := by
  refine (orthonormal_gradSineL2.inner_products_summable
    (TauCeti.W1p.gradient (w : UnitIntervalH1))).congr fun k ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm, inner_gradient_gradSineL2, mul_pow,
    Real.sq_sqrt (dirichletEigenvalue_pos k).le]

private lemma tsum_eigenvalue_mul_inner_sq_le (w : UnitIntervalH10) :
    ∑' k : ℕ, dirichletEigenvalue k *
        ⟪TauCeti.W1p.value (w : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2 ≤
      ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2 := by
  refine le_trans (le_of_eq ?_)
    (orthonormal_gradSineL2.tsum_inner_products_le (TauCeti.W1p.gradient (w : UnitIntervalH1)))
  congr 1; ext k
  conv_rhs => rw [Real.norm_eq_abs, sq_abs, real_inner_comm, inner_gradient_gradSineL2, mul_pow,
    Real.sq_sqrt (dirichletEigenvalue_pos k).le]

/-- Spectral synthesis `∑' k, c_k φ_{k+1}` in `UnitIntervalH10`. -/
noncomputable def h10Spectral (c : ℕ → ℝ) : UnitIntervalH10 :=
  ∑' k : ℕ, (Real.sqrt (1 + dirichletEigenvalue k) * c k) • h10SineNormed k

/-- Definitional unfolding of `h10Spectral`. -/
theorem h10Spectral_def (c : ℕ → ℝ) :
    h10Spectral c = ∑' k : ℕ, (Real.sqrt (1 + dirichletEigenvalue k) * c k) • h10SineNormed k :=
  by rfl

/-- Summability of the `h10SineNormed` coefficients when `∑ λ_{k+1} c_k^2 < ∞`. -/
theorem summable_h10Spectral_coeff_sq {c : ℕ → ℝ}
    (hc : Summable (fun k ↦ dirichletEigenvalue k * c k ^ 2)) :
    Summable (fun k ↦ (Real.sqrt (1 + dirichletEigenvalue k) * c k) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hc.mul_left 2)
  have hlam1 := one_le_dirichletEigenvalue k
  rw [mul_pow, Real.sq_sqrt (by linarith [dirichletEigenvalue_pos k])]
  nlinarith [sq_nonneg (c k)]

/-- Convergence of the sine expansion of `h10Spectral c` in `L^2(0, 1)`. -/
theorem hasSum_h10Spectral_value {c : ℕ → ℝ}
    (hc : Summable (fun k ↦ dirichletEigenvalue k * c k ^ 2)) :
    HasSum (fun k : ℕ ↦ c k • dirichletSineL2 k)
      (TauCeti.W1p.value (h10Spectral c : UnitIntervalH1)) := by
  have hval := (summable_of_orthonormal_smul orthonormal_h10SineNormed
    (summable_h10Spectral_coeff_sq hc)).hasSum.map
    (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
    (ContinuousLinearMap.continuous _)
  rw [TauCeti.W1p0.valueL_apply] at hval; refine hval.congr_fun fun k ↦ ?_
  have hp : 0 < 1 + dirichletEigenvalue k := by linarith [dirichletEigenvalue_pos k]
  simp only [Function.comp_apply, h10SineNormed, TauCeti.W1p0.valueL_apply, map_smul,
    value_dirichletSineH10, smul_smul]
  congr 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr hp)]

/-- Identification `W1p.value (h10Spectral c) = y` when `⟪y, φ_{k+1}⟫ = c_k`. -/
theorem value_h10Spectral_eq_of_inner {c : ℕ → ℝ} {y : UnitIntervalL2}
    (hc : Summable (fun k ↦ dirichletEigenvalue k * c k ^ 2))
    (hy : ∀ k : ℕ, ⟪y, dirichletSineL2 k⟫_ℝ = c k) :
    TauCeti.W1p.value (h10Spectral c : UnitIntervalH1) = y := by
  refine dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply, real_inner_comm y _, hy k]
  refine (innerSL_apply_apply ℝ _ _).symm.trans ((((hasSum_h10Spectral_value hc).map
    (innerSL ℝ (dirichletSineL2 k)) (ContinuousLinearMap.continuous _)).congr_fun fun j ↦ by
      dsimp only [Function.comp_apply]; rw [innerSL_apply_apply ℝ, inner_smul_right,
        inner_dirichletSineL2]
      by_cases hjk : j = k <;> simp [hjk, Ne.symm]).unique (hasSum_ite_eq k (c k)))

/-- Parseval identity `‖h10Spectral c‖_{H^1}^2 = ∑' k, (1 + λ_{k+1}) c_k^2`. -/
theorem norm_sq_h10Spectral {c : ℕ → ℝ}
    (hc : Summable (fun k ↦ dirichletEigenvalue k * c k ^ 2)) :
    ‖h10Spectral c‖ ^ 2 = ∑' k : ℕ, (1 + dirichletEigenvalue k) * c k ^ 2 := by
  rw [h10Spectral, norm_tsum_sq_of_orthonormal orthonormal_h10SineNormed
    (summable_h10Spectral_coeff_sq hc)]
  congr 1; ext k; rw [mul_pow, Real.sq_sqrt (by linarith [dirichletEigenvalue_pos k])]

/-- Gradient Parseval identity `‖(h10Spectral c)_x‖_{L^2}^2 = ∑' k, λ_{k+1} c_k^2`. -/
theorem norm_gradient_sq_h10Spectral {c : ℕ → ℝ} {y : UnitIntervalL2}
    (hc : Summable (fun k ↦ dirichletEigenvalue k * c k ^ 2))
    (hy : ∀ k : ℕ, ⟪y, dirichletSineL2 k⟫_ℝ = c k) :
    ‖TauCeti.W1p.gradient (h10Spectral c : UnitIntervalH1)‖ ^ 2 =
      ∑' k : ℕ, dirichletEigenvalue k * c k ^ 2 := by
  have hH1 : ‖(h10Spectral c : UnitIntervalH1)‖ ^ 2 =
      ∑' k : ℕ, (1 + dirichletEigenvalue k) * c k ^ 2 := norm_sq_h10Spectral hc
  have hL2 : ‖y‖ ^ 2 = ∑' k : ℕ, c k ^ 2 := by
    rw [← dirichletSineBasis.repr.norm_map y, ← Real.rpow_two,
      ← ENNReal.toReal_ofNat (n := 2), lp.norm_rpow_eq_tsum (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]; congr 1; ext k
    rw [dirichletSineBasis_repr_apply, real_inner_comm, hy k, Real.norm_eq_abs, sq_abs]
  have hsplit := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (h10Spectral c : UnitIntervalH1)
  rw [value_h10Spectral_eq_of_inner hc hy] at hsplit
  have htsum_add : ∑' k : ℕ, (1 + dirichletEigenvalue k) * c k ^ 2 =
      (∑' k : ℕ, c k ^ 2) + ∑' k : ℕ, dirichletEigenvalue k * c k ^ 2 := by
    simp_rw [add_mul, one_mul]
    exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      nlinarith [one_le_dirichletEigenvalue k, sq_nonneg (c k)]) hc).tsum_add hc
  linarith

/-- Spectral reconstruction `w = h10Spectral (fun k ↦ ⟪w, φ_{k+1}⟫)` in `UnitIntervalH10`. -/
theorem eq_h10Spectral_of_unitIntervalH10 (w : UnitIntervalH10) :
    w = h10Spectral (fun k ↦ ⟪TauCeti.W1p.value (w : UnitIntervalH1), dirichletSineL2 k⟫_ℝ) :=
  Subtype.ext <| TauCeti.W1p.ext_value <|
    (value_h10Spectral_eq_of_inner (summable_eigenvalue_mul_inner_sq w) fun _ ↦ rfl).symm

/-- Spectral formula for `‖w‖_{H^1}^2` on `UnitIntervalH10`. -/
theorem norm_unitIntervalH10_sq_eq_tsum (w : UnitIntervalH10) :
    ‖w‖ ^ 2 = ∑' k : ℕ, (1 + dirichletEigenvalue k) *
      ⟪TauCeti.W1p.value (w : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2 := by
  conv_lhs => rw [eq_h10Spectral_of_unitIntervalH10 w]
  exact norm_sq_h10Spectral (summable_eigenvalue_mul_inner_sq w)

/-- Spectral formula for `‖w_x‖_{L^2}^2` on `UnitIntervalH10`. -/
theorem norm_gradient_sq_eq_tsum (w : UnitIntervalH10) :
    ‖TauCeti.W1p.gradient (w : UnitIntervalH1)‖ ^ 2 =
      ∑' k : ℕ, dirichletEigenvalue k *
        ⟪TauCeti.W1p.value (w : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2 := by
  conv_lhs => rw [eq_h10Spectral_of_unitIntervalH10 w]
  exact norm_gradient_sq_h10Spectral (summable_eigenvalue_mul_inner_sq w) fun _ ↦ rfl

/-- Modal eigenvalue action `⟪Δ u, φ_{k+1}⟫ = -λ_{k+1} ⟪u, φ_{k+1}⟫` for `u ∈ D(A)`. -/
theorem inner_dirichletLaplacianL2_dirichletSineL2
    {u : UnitIntervalL2}
    (hu : u ∈ (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen).domain) (k : ℕ) :
    ⟪TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen ⟨u, hu⟩, dirichletSineL2 k⟫_ℝ =
      -dirichletEigenvalue k * ⟪u, dirichletSineL2 k⟫_ℝ := by
  obtain ⟨uW, huW, hact⟩ :=
    TauCeti.PDE.exists_w1p0_of_mem_dirichletLaplacianL2_domain unitIntervalOpen ⟨u, hu⟩
  have hk := hact (dirichletSineH10 k)
  rw [value_dirichletSineH10] at hk
  have heig := inner_gradient_dirichletSineH10 k uW
  rw [huW] at heig
  calc ⟪TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen ⟨u, hu⟩, dirichletSineL2 k⟫_ℝ
      = -⟪TauCeti.W1p.gradient (uW : UnitIntervalH1),
          TauCeti.W1p.gradient (dirichletSineH10 k : UnitIntervalH1)⟫_ℝ := by rw [hk, neg_neg]
    _ = -⟪TauCeti.W1p.gradient (dirichletSineH10 k : UnitIntervalH1),
          TauCeti.W1p.gradient (uW : UnitIntervalH1)⟫_ℝ := by rw [real_inner_comm]
    _ = -(dirichletEigenvalue k * ⟪dirichletSineL2 k, u⟫_ℝ) := by rw [heig]
    _ = -dirichletEigenvalue k * ⟪u, dirichletSineL2 k⟫_ℝ := by
          rw [real_inner_comm (dirichletSineL2 k) u, neg_mul]

/-- Spectral characterization of `D(A)`: if `∑ (λ_{k+1} ⟪u, φ_{k+1}⟫)^2 < ∞`, then `u ∈ D(A)`. -/
theorem mem_dirichletLaplacianL2_domain_of_summable
    {u : UnitIntervalL2}
    (hu : Summable (fun k : ℕ ↦ (dirichletEigenvalue k * ⟪u, dirichletSineL2 k⟫_ℝ) ^ 2)) :
    u ∈ (TauCeti.PDE.dirichletLaplacianL2 unitIntervalOpen).domain := by
  let c : ℕ → ℝ := fun k ↦ ⟪u, dirichletSineL2 k⟫_ℝ
  have hc_eig : Summable (fun k : ℕ ↦ dirichletEigenvalue k * c k ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (dirichletEigenvalue_pos k).le
      (sq_nonneg _)) (fun k ↦ ?_) hu
    have hmul := mul_le_mul_of_nonneg_right (one_le_dirichletEigenvalue k)
      (mul_nonneg (dirichletEigenvalue_pos k).le (sq_nonneg (c k)))
    simpa only [c, one_mul, ← mul_assoc, ← sq, mul_pow] using hmul
  let uW : UnitIntervalH10 := h10Spectral c
  have huW_val : TauCeti.W1p.value (uW : UnitIntervalH1) = u :=
    value_h10Spectral_eq_of_inner hc_eig fun _ ↦ rfl
  let g_seq : ℕ → UnitIntervalL2 := fun k ↦ (-dirichletEigenvalue k * c k) • dirichletSineL2 k
  have hg_sum : Summable g_seq :=
    summable_of_orthonormal_smul orthonormal_dirichletSineL2 (hu.congr fun k ↦ by ring)
  let g : UnitIntervalL2 := ∑' k : ℕ, g_seq k
  have hg_inner : ∀ k : ℕ, ⟪g, dirichletSineL2 k⟫_ℝ = -dirichletEigenvalue k * c k := fun k ↦ by
    have h1 := ((hg_sum.hasSum.map (innerSL ℝ (dirichletSineL2 k))
      (ContinuousLinearMap.continuous _)).congr_fun fun j ↦ by
        dsimp only [Function.comp_apply, g_seq]
        rw [innerSL_apply_apply ℝ, real_inner_comm, inner_smul_left, starRingEnd_apply,
          star_trivial, inner_dirichletSineL2]
        by_cases hjk : j = k <;> simp [hjk, neg_mul]).unique
      (hasSum_ite_eq k (-dirichletEigenvalue k * c k))
    simpa [real_inner_comm] using h1
  rw [TauCeti.PDE.mem_dirichletLaplacianL2_domain_iff]
  refine ⟨uW, huW_val, g, fun v ↦ ?_⟩
  let gL : UnitIntervalH10 →L[ℝ] UnitIntervalL2 :=
    (TauCeti.W1p.gradientL (mu := volume) (Omega := unitIntervalOpen) (p := 2)).comp
      (TauCeti.w1p0Submodule volume unitIntervalOpen 2).toSubmodule.subtypeL
  have huW_hasSum : HasSum (fun k : ℕ ↦
      (Real.sqrt (1 + dirichletEigenvalue k) * c k) • h10SineNormed k) uW :=
    (summable_of_orthonormal_smul orthonormal_h10SineNormed
      (summable_h10Spectral_coeff_sq hc_eig)).hasSum
  have hgL_eq : gL uW = TauCeti.W1p.gradient (uW : UnitIntervalH1) := by
    simp only [gL, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      TauCeti.W1p.gradientL_apply]
  have hgrad_hasSum : HasSum (fun k : ℕ ↦
      c k • TauCeti.W1p.gradient (dirichletSineH10 k : UnitIntervalH1))
      (TauCeti.W1p.gradient (uW : UnitIntervalH1)) := by
    rw [← hgL_eq]
    refine (huW_hasSum.map gL gL.continuous).congr_fun fun k ↦ ?_
    have hp : 0 < 1 + dirichletEigenvalue k := by linarith [dirichletEigenvalue_pos k]
    simp only [Function.comp_apply, gL, h10SineNormed, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, TauCeti.W1p.gradientL_apply, map_smul,
      smul_smul]
    congr 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr hp)]
  have hlhs_hasSum : HasSum (fun k : ℕ ↦
      c k * (dirichletEigenvalue k *
        ⟪dirichletSineL2 k, TauCeti.W1p.value (v : UnitIntervalH1)⟫_ℝ))
      ⟪TauCeti.W1p.gradient (uW : UnitIntervalH1), TauCeti.W1p.gradient (v : UnitIntervalH1)⟫_ℝ :=
    by
      rw [real_inner_comm (TauCeti.W1p.gradient (v : UnitIntervalH1))
        (TauCeti.W1p.gradient (uW : UnitIntervalH1)), ← innerSL_apply_apply ℝ]
      refine (hgrad_hasSum.map (innerSL ℝ (TauCeti.W1p.gradient (v : UnitIntervalH1)))
        (ContinuousLinearMap.continuous _)).congr_fun fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [innerSL_apply_apply ℝ,
        real_inner_comm (c k • TauCeti.W1p.gradient (dirichletSineH10 k : UnitIntervalH1))
          (TauCeti.W1p.gradient (v : UnitIntervalH1)),
        inner_smul_left, starRingEnd_apply, star_trivial, inner_gradient_dirichletSineH10]
  have hrhs_hasSum : HasSum (fun k : ℕ ↦
      ⟪TauCeti.W1p.value (v : UnitIntervalH1), dirichletSineL2 k⟫_ℝ * ⟪g, dirichletSineL2 k⟫_ℝ)
      ⟪g, TauCeti.W1p.value (v : UnitIntervalH1)⟫_ℝ := by
    have hv_sum := dirichletSineBasis.hasSum_repr (TauCeti.W1p.value (v : UnitIntervalH1))
    rw [← innerSL_apply_apply ℝ]
    refine (hv_sum.map (innerSL ℝ g) (ContinuousLinearMap.continuous _)).congr_fun fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [innerSL_apply_apply ℝ, dirichletSineBasis_repr_apply, dirichletSineBasis_apply,
      inner_smul_right,
      real_inner_comm (TauCeti.W1p.value (v : UnitIntervalH1)) (dirichletSineL2 k)]
  have hneg_hasSum : HasSum (fun k : ℕ ↦
      c k * (dirichletEigenvalue k *
        ⟪dirichletSineL2 k, TauCeti.W1p.value (v : UnitIntervalH1)⟫_ℝ))
      (-⟪g, TauCeti.W1p.value (v : UnitIntervalH1)⟫_ℝ) :=
    hrhs_hasSum.neg.congr_fun fun k ↦ by
      rw [hg_inner k, real_inner_comm (TauCeti.W1p.value (v : UnitIntervalH1)) (dirichletSineL2 k)]
      ring
  exact hlhs_hasSum.unique hneg_hasSum

/-! ### Section 2: Duhamel `H^1_0` Contraction and Nonlinear Lipschitz Bounds -/

/-- Continuity on `[t₁, t₂]` of `mildHeatCurve t₁ y₀ f` when `f ∈ L^1((t₁, t₂); L^2)`. -/
theorem continuousOn_mildHeatCurve_of_integrableOn {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (y₀ : UnitIntervalL2) {f : ℝ → UnitIntervalL2} (hf : IntegrableOn f (Ioo t₁ t₂)) :
    ContinuousOn (mildHeatCurve t₁ y₀ f) (Icc t₁ t₂) := by
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · rw [Icc_self]; exact continuousOn_singleton _ _
  obtain ⟨y, hy, _⟩ := existsUnique_dirichletHeatMildSolOn hlt y₀ hf
  have hmem := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hy
  exact hmem.1.congr fun t ht ↦ (hmem.2.1 t ht).symm

/-- Scalar interval Cauchy–Schwarz inequality `(∫ u v)^2 ≤ (∫ u^2) (∫ v^2)` for continuous
functions on `[a, b]`. -/
theorem sq_intervalIntegral_mul_le {a b : ℝ} (hab : a ≤ b) {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b)) :
    (∫ τ in a..b, u τ * v τ) ^ 2 ≤
      (∫ τ in a..b, u τ ^ 2) * ∫ τ in a..b, v τ ^ 2 := by
  set A := ∫ τ in a..b, u τ ^ 2
  set B := ∫ τ in a..b, u τ * v τ
  set C := ∫ τ in a..b, v τ ^ 2
  have hu2_int : IntervalIntegrable (fun τ ↦ u τ ^ 2) volume a b :=
    (hu.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have huv_int : IntervalIntegrable (fun τ ↦ u τ * v τ) volume a b :=
    (hu.mul hv).intervalIntegrable_of_Icc (μ := volume) hab
  have hv2_int : IntervalIntegrable (fun τ ↦ v τ ^ 2) volume a b :=
    (hv.pow 2).intervalIntegrable_of_Icc (μ := volume) hab
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * B + C := fun r ↦ by
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hab
      fun x _ ↦ sq_nonneg (r * u x - v x)
    have hid : (fun τ ↦ (r * u τ - v τ) ^ 2) =
        fun τ ↦ (r ^ 2 * u τ ^ 2 - (2 * r) * (u τ * v τ)) + v τ ^ 2 := funext fun τ ↦ by ring
    rw [hid, intervalIntegral.integral_add (f := fun τ ↦ r ^ 2 * u τ ^ 2 - (2 * r) * (u τ * v τ))
        (g := fun τ ↦ v τ ^ 2) ((hu2_int.const_mul _).sub (huv_int.const_mul _)) hv2_int,
      intervalIntegral.integral_sub (f := fun τ ↦ r ^ 2 * u τ ^ 2)
        (g := fun τ ↦ (2 * r) * (u τ * v τ)) (hu2_int.const_mul _) (huv_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero] at hq
      have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hB]
      linarith
    simp [← hA0, hB0]
  · have hq := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp] at hq
    nlinarith [(div_le_iff₀ hA_pos).mp (sub_nonneg.mp hq)]

/-- Exponential kernel integral bound `∫_{t₁}^t exp(-2 (t - τ) λ_{k+1}) dτ ≤ 1 / (2 λ_{k+1})`. -/
theorem integral_exp_neg_two_mul_le {t₁ t : ℝ} (_ht : t₁ ≤ t) (k : ℕ) :
    ∫ τ in t₁..t, Real.exp (-2 * (t - τ) * dirichletEigenvalue k) ≤
      1 / (2 * dirichletEigenvalue k) := by
  set lam := dirichletEigenvalue k
  have hlam : 0 < lam := dirichletEigenvalue_pos k
  have hd : ∀ τ ∈ uIcc t₁ t,
      HasDerivAt (fun x ↦ Real.exp (-2 * (t - x) * lam) / (2 * lam))
        (Real.exp (-2 * (t - τ) * lam)) τ := fun τ _ ↦ by
    have he : HasDerivAt (fun x ↦ Real.exp (2 * lam * x - 2 * t * lam))
        ((2 * lam) * Real.exp (2 * lam * τ - 2 * t * lam)) τ :=
      ((((hasDerivAt_id' τ).const_mul (2 * lam)).sub_const (2 * t * lam)).exp).congr_deriv
        (by ring)
    have he' : (fun x ↦ Real.exp (-2 * (t - x) * lam) / (2 * lam)) =
        fun x ↦ Real.exp (2 * lam * x - 2 * t * lam) / (2 * lam) :=
      funext fun x ↦ by congr 2; ring
    have hderiv_eq : 2 * lam * Real.exp (2 * lam * τ - 2 * t * lam) / (2 * lam) =
        Real.exp (-2 * (t - τ) * lam) := by
      rw [show 2 * lam * τ - 2 * t * lam = -2 * (t - τ) * lam by ring]; field_simp [hlam.ne']
    rw [he']; exact (he.div_const (2 * lam)).congr_deriv hderiv_eq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun τ ↦ Real.exp (-2 * (t - τ) * lam)).intervalIntegrable t₁ t)]
  simp only [sub_self, mul_zero, zero_mul, Real.exp_zero, one_div]
  linarith [show 0 ≤ Real.exp (-2 * (t - t₁) * lam) / (2 * lam) by positivity]

/-- Mode-by-mode Duhamel `H^1_0` smoothing inequality:
`λ_{k+1} (∫ e^{-(t-τ)λ_{k+1}} f_k)^2 ≤ (1/2) ∫ f_k^2`. -/
theorem dirichletEigenvalue_mul_duhamel_mode_sq_le {t₁ t₂ : ℝ} {f : ℝ → UnitIntervalL2}
    (hf : ContinuousOn f (Icc t₁ t₂)) {t : ℝ} (ht : t ∈ Icc t₁ t₂) (k : ℕ) :
    dirichletEigenvalue k *
        (∫ τ in t₁..t, Real.exp (-(t - τ) * dirichletEigenvalue k) *
          ⟪f τ, dirichletSineL2 k⟫_ℝ) ^ 2 ≤
      (1 / 2) * ∫ τ in t₁..t, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2 := by
  have hlam : 0 < dirichletEigenvalue k := dirichletEigenvalue_pos k
  have hu : ContinuousOn (fun τ ↦ Real.exp (-(t - τ) * dirichletEigenvalue k)) (Icc t₁ t) :=
    (by fun_prop : Continuous fun τ ↦ Real.exp (-(t - τ) * dirichletEigenvalue k)).continuousOn
  have hv := continuousOn_inner_dirichletSineL2 (hf.mono (Icc_subset_Icc_right ht.2)) k
  have hcs := sq_intervalIntegral_mul_le ht.1 hu hv
  have hexp_eq : (fun τ ↦ Real.exp (-(t - τ) * dirichletEigenvalue k) ^ 2) =
      fun τ ↦ Real.exp (-2 * (t - τ) * dirichletEigenvalue k) := funext fun τ ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp_eq] at hcs
  have hint_v : 0 ≤ ∫ τ in t₁..t, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
  have hres := mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_right (integral_exp_neg_two_mul_le ht.1 k) hint_v)) hlam.le
  refine hres.trans_eq ?_; field_simp [hlam.ne']

/-- Lift of the mild heat Duhamel solution curve `mildHeatCurve t₁ (W1p.value w₀) f t` into
`UnitIntervalH10`. -/
noncomputable def mildHeatH10 (t₁ : ℝ) (w₀ : UnitIntervalH10) (f : ℝ → UnitIntervalL2)
    (t : ℝ) : UnitIntervalH10 :=
  h10Spectral (fun k ↦ ⟪mildHeatCurve t₁ (TauCeti.W1p.value (w₀ : UnitIntervalH1)) f t,
    dirichletSineL2 k⟫_ℝ)

/-- Definitional unfolding of `mildHeatH10`. -/
theorem mildHeatH10_def (t₁ : ℝ) (w₀ : UnitIntervalH10) (f : ℝ → UnitIntervalL2) (t : ℝ) :
    mildHeatH10 t₁ w₀ f t = h10Spectral (fun k ↦
      ⟪mildHeatCurve t₁ (TauCeti.W1p.value (w₀ : UnitIntervalH1)) f t, dirichletSineL2 k⟫_ℝ) :=
  by rfl

/-- Linearity in the forcing `f` of `mildHeatCurve` at zero initial datum. -/
theorem mildHeatCurve_zero_sub_zero_eq {t₁ t₂ : ℝ} {f₁ f₂ : ℝ → UnitIntervalL2}
    (hf₁ : ContinuousOn f₁ (Icc t₁ t₂)) (hf₂ : ContinuousOn f₂ (Icc t₁ t₂))
    {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    mildHeatCurve t₁ 0 f₁ t - mildHeatCurve t₁ 0 f₂ t =
      mildHeatCurve t₁ 0 (fun τ ↦ f₁ τ - f₂ τ) t := by
  have hi₁ := (hf₁.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hi₂ := (hf₂.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hisub : IntegrableOn (fun τ ↦ f₁ τ - f₂ τ) (Ioo t₁ t₂) := hi₁.sub hi₂
  refine dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply,
    real_inner_comm (mildHeatCurve t₁ 0 f₁ t - mildHeatCurve t₁ 0 f₂ t) (dirichletSineL2 k),
    real_inner_comm (mildHeatCurve t₁ 0 (fun τ ↦ f₁ τ - f₂ τ) t) (dirichletSineL2 k),
    inner_sub_left, inner_mildHeatCurve_dirichletSineL2 0 hi₁ ht k,
    inner_mildHeatCurve_dirichletSineL2 0 hi₂ ht k,
    inner_mildHeatCurve_dirichletSineL2 0 hisub ht k]
  simp only [inner_zero_left, mul_zero, zero_add]
  have hint : ∀ {g : ℝ → UnitIntervalL2}, ContinuousOn g (Icc t₁ t₂) →
      IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * dirichletEigenvalue k) *
        ⟪g τ, dirichletSineL2 k⟫_ℝ) volume t₁ t := fun {_} hg ↦
    ((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_inner_dirichletSineL2 (hg.mono (Icc_subset_Icc_right ht.2))
        k)).intervalIntegrable_of_Icc (μ := volume) ht.1
  rw [← intervalIntegral.integral_sub (hint hf₁) (hint hf₂)]
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [inner_sub_left]; ring

/-- Splitting `mildHeatCurve t₁ y₀ f t = mildHeatCurve t₁ y₀ 0 t + mildHeatCurve t₁ 0 f t`. -/
theorem mildHeatCurve_split_eq {t₁ t₂ : ℝ} (y₀ : UnitIntervalL2)
    {f : ℝ → UnitIntervalL2} (hf : ContinuousOn f (Icc t₁ t₂)) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    mildHeatCurve t₁ y₀ f t = mildHeatCurve t₁ y₀ 0 t + mildHeatCurve t₁ 0 f t := by
  have hi := (hf.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hi0 : IntegrableOn (0 : ℝ → UnitIntervalL2) (Ioo t₁ t₂) :=
    (continuous_zero.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  refine dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply,
    real_inner_comm (mildHeatCurve t₁ y₀ f t) (dirichletSineL2 k),
    real_inner_comm (mildHeatCurve t₁ y₀ 0 t + mildHeatCurve t₁ 0 f t) (dirichletSineL2 k),
    inner_add_left, inner_mildHeatCurve_dirichletSineL2 y₀ hi ht k,
    inner_mildHeatCurve_dirichletSineL2 y₀ hi0 ht k,
    inner_mildHeatCurve_dirichletSineL2 0 hi ht k]
  simp

/-- Semigroup cocycle identity for `mildHeatCurve` across `[t₁, t₂]` and `[t₂, t₃]`. -/
theorem mildHeatCurve_cocycle {t₁ t₂ t₃ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ ≤ t₃)
    (y₀ : UnitIntervalL2) {f : ℝ → UnitIntervalL2} (hf : ContinuousOn f (Icc t₁ t₃)) :
    mildHeatCurve t₁ y₀ f t₃ = mildHeatCurve t₂ (mildHeatCurve t₁ y₀ f t₂) f t₃ := by
  have hi13 := (hf.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hi12 := ((hf.mono (Icc_subset_Icc_right ht₂₃)).integrableOn_Icc (μ := volume)).mono_set
    Ioo_subset_Icc_self
  have hi23 := ((hf.mono (Icc_subset_Icc_left ht₁₂)).integrableOn_Icc (μ := volume)).mono_set
    Ioo_subset_Icc_self
  have ht13 : t₃ ∈ Icc t₁ t₃ := ⟨ht₁₂.trans ht₂₃, le_rfl⟩
  have ht12 : t₂ ∈ Icc t₁ t₂ := ⟨ht₁₂, le_rfl⟩
  have ht23' : t₃ ∈ Icc t₂ t₃ := ⟨ht₂₃, le_rfl⟩
  refine dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply,
    real_inner_comm (mildHeatCurve t₁ y₀ f t₃) (dirichletSineL2 k),
    real_inner_comm (mildHeatCurve t₂ (mildHeatCurve t₁ y₀ f t₂) f t₃) (dirichletSineL2 k),
    inner_mildHeatCurve_dirichletSineL2 y₀ hi13 ht13 k,
    inner_mildHeatCurve_dirichletSineL2 (mildHeatCurve t₁ y₀ f t₂) hi23 ht23' k,
    inner_mildHeatCurve_dirichletSineL2 y₀ hi12 ht12 k]
  set lam := dirichletEigenvalue k
  have hint : ∀ {a b : ℝ}, t₁ ≤ a → a ≤ b → b ≤ t₃ →
      IntervalIntegrable (fun τ ↦ Real.exp (-(t₃ - τ) * lam) * ⟪f τ, dirichletSineL2 k⟫_ℝ)
        volume a b := fun ha _ hb ↦
    ((Continuous.continuousOn (by fun_prop)).mul (continuousOn_inner_dirichletSineL2
      (hf.mono (Icc_subset_Icc ha hb)) k)).intervalIntegrable_of_Icc (μ := volume) (by assumption)
  have hint12 : IntervalIntegrable
      (fun τ ↦ Real.exp (-(t₂ - τ) * lam) * ⟪f τ, dirichletSineL2 k⟫_ℝ) volume t₁ t₂ :=
    ((Continuous.continuousOn (by fun_prop)).mul (continuousOn_inner_dirichletSineL2
      (hf.mono (Icc_subset_Icc_right ht₂₃)) k)).intervalIntegrable_of_Icc (μ := volume) ht₁₂
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl ht₁₂ ht₂₃) (hint ht₁₂ ht₂₃ le_rfl),
    mul_add, ← mul_assoc, ← Real.exp_add, ← intervalIntegral.integral_const_mul]
  have hexp : -(t₃ - t₂) * lam + -(t₂ - t₁) * lam = -(t₃ - t₁) * lam := by ring
  rw [hexp, add_assoc]
  congr 2; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Summability and `L^2`-in-time gradient bound for `mildHeatCurve t₁ 0 f t`. -/
theorem summable_eigenvalue_mildHeatCurve_zero_init {t₁ t₂ : ℝ} {f : ℝ → UnitIntervalL2}
    (hf : ContinuousOn f (Icc t₁ t₂)) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    Summable (fun k : ℕ ↦ dirichletEigenvalue k *
      ⟪mildHeatCurve t₁ 0 f t, dirichletSineL2 k⟫_ℝ ^ 2) ∧
      ∑' k : ℕ, dirichletEigenvalue k * ⟪mildHeatCurve t₁ 0 f t, dirichletSineL2 k⟫_ℝ ^ 2 ≤
        (1 / 2) * ∫ τ in t₁..t, ‖f τ‖ ^ 2 := by
  have hi := (hf.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hfn_int : IntervalIntegrable (fun τ ↦ ‖f τ‖ ^ 2) volume t₁ t :=
    ((hf.mono (Icc_subset_Icc_right ht.2)).norm.pow 2).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hmode_int : ∀ k : ℕ, IntervalIntegrable (fun τ ↦ ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2)
      volume t₁ t := fun k ↦
    ((continuousOn_inner_dirichletSineL2 (hf.mono (Icc_subset_Icc_right ht.2)) k).pow
      2).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, dirichletEigenvalue k *
      ⟪mildHeatCurve t₁ 0 f t, dirichletSineL2 k⟫_ℝ ^ 2 ≤
      (1 / 2) * ∫ τ in t₁..t, ‖f τ‖ ^ 2 := fun N ↦ by
    have hsum1 : ∑ k ∈ Finset.range N, dirichletEigenvalue k *
        ⟪mildHeatCurve t₁ 0 f t, dirichletSineL2 k⟫_ℝ ^ 2 ≤
        (1 / 2) * ∑ k ∈ Finset.range N, ∫ τ in t₁..t, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [inner_mildHeatCurve_dirichletSineL2 0 hi ht k, inner_zero_left, mul_zero, zero_add]
      exact dirichletEigenvalue_mul_duhamel_mode_sq_le hf ht k
    refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← intervalIntegral_finsetSum (Finset.range N) fun k _ ↦ hmode_int k]
    have hsum_int : IntervalIntegrable
        (fun τ ↦ ∑ k ∈ Finset.range N, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2) volume t₁ t :=
      (continuousOn_finsetSum (Finset.range N) fun k _ ↦
        (continuousOn_inner_dirichletSineL2 (hf.mono (Icc_subset_Icc_right ht.2)) k).pow
          2).intervalIntegrable_of_Icc (μ := volume) ht.1
    refine intervalIntegral.integral_mono_on ht.1 hsum_int hfn_int fun τ _ ↦ ?_
    have hsum_eq : ∑ k ∈ Finset.range N, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2 =
        ∑ k ∈ Finset.range N, ‖⟪dirichletSineL2 k, f τ⟫_ℝ‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [real_inner_comm (dirichletSineL2 k) (f τ), Real.norm_eq_abs, sq_abs]
    rw [hsum_eq]
    exact orthonormal_dirichletSineL2.sum_inner_products_le (s := Finset.range N) (x := f τ)
  have hsum := summable_of_sum_range_le
    (fun k ↦ mul_nonneg (dirichletEigenvalue_pos k).le (sq_nonneg _)) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

private lemma summable_eigenvalue_mildHeatCurve_zero_forcing {t₁ : ℝ} (w₀ : UnitIntervalH10)
    {t : ℝ} (ht : t₁ ≤ t) :
    Summable (fun k : ℕ ↦ dirichletEigenvalue k *
      ⟪mildHeatCurve t₁ (TauCeti.W1p.value (w₀ : UnitIntervalH1)) 0 t,
        dirichletSineL2 k⟫_ℝ ^ 2) := by
  have hi0 : IntegrableOn (0 : ℝ → UnitIntervalL2) (Ioo t₁ t) :=
    (continuous_zero.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (dirichletEigenvalue_pos k).le
    (sq_nonneg _)) (fun k ↦ ?_) (summable_eigenvalue_mul_inner_sq w₀)
  rw [inner_mildHeatCurve_dirichletSineL2 (TauCeti.W1p.value (w₀ : UnitIntervalH1))
    hi0 (right_mem_Icc.mpr ht) k]
  simp only [Pi.zero_apply, inner_zero_left, mul_zero, intervalIntegral.integral_zero, add_zero]
  have hexp : Real.exp (-(t - t₁) * dirichletEigenvalue k) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht, dirichletEigenvalue_pos k])
  have hexp2 : Real.exp (-(t - t₁) * dirichletEigenvalue k) ^ 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-(t - t₁) * dirichletEigenvalue k)]
  rw [mul_pow, ← mul_assoc, mul_comm (dirichletEigenvalue k)]
  calc (Real.exp (-(t - t₁) * dirichletEigenvalue k) ^ 2 * dirichletEigenvalue k) *
        ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2
      = Real.exp (-(t - t₁) * dirichletEigenvalue k) ^ 2 *
          (dirichletEigenvalue k *
            ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2) := by ring
    _ ≤ 1 * (dirichletEigenvalue k *
          ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2) :=
        mul_le_mul_of_nonneg_right hexp2
          (mul_nonneg (dirichletEigenvalue_pos k).le (sq_nonneg _))
    _ = dirichletEigenvalue k *
          ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2 := one_mul _

/-- Summability of `λ_{k+1} ⟪mildHeatCurve t₁ w₀ f t, φ_{k+1}⟫^2` for `w₀ ∈ H^1_0` and
continuous `f`. -/
theorem summable_eigenvalue_mildHeatCurve {t₁ t₂ : ℝ} (w₀ : UnitIntervalH10)
    {f : ℝ → UnitIntervalL2} (hf : ContinuousOn f (Icc t₁ t₂)) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    Summable (fun k : ℕ ↦ dirichletEigenvalue k *
      ⟪mildHeatCurve t₁ (TauCeti.W1p.value (w₀ : UnitIntervalH1)) f t,
        dirichletSineL2 k⟫_ℝ ^ 2) := by
  have h1 := summable_eigenvalue_mildHeatCurve_zero_forcing w₀ ht.1
  have h2 := (summable_eigenvalue_mildHeatCurve_zero_init hf ht).1
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (dirichletEigenvalue_pos k).le
    (sq_nonneg _)) (fun k ↦ ?_) ((h1.mul_left 2).add (h2.mul_left 2))
  rw [mildHeatCurve_split_eq (TauCeti.W1p.value (w₀ : UnitIntervalH1)) hf ht, inner_add_left]
  nlinarith [dirichletEigenvalue_pos k,
    sq_nonneg (⟪mildHeatCurve t₁ (TauCeti.W1p.value (w₀ : UnitIntervalH1)) 0 t,
      dirichletSineL2 k⟫_ℝ - ⟪mildHeatCurve t₁ 0 f t, dirichletSineL2 k⟫_ℝ)]

/-- Identification `W1p.value (mildHeatH10 t₁ w₀ f t) = mildHeatCurve t₁ (W1p.value w₀) f t`. -/
theorem value_mildHeatH10 {t₁ t₂ : ℝ} (w₀ : UnitIntervalH10) {f : ℝ → UnitIntervalL2}
    (hf : ContinuousOn f (Icc t₁ t₂)) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    TauCeti.W1p.value (mildHeatH10 t₁ w₀ f t : UnitIntervalH1) =
      mildHeatCurve t₁ (TauCeti.W1p.value (w₀ : UnitIntervalH1)) f t :=
  value_h10Spectral_eq_of_inner (summable_eigenvalue_mildHeatCurve w₀ hf ht) fun _ ↦ rfl

/-- Initial condition `mildHeatH10 t₁ w₀ f t₁ = w₀`. -/
theorem mildHeatH10_init (t₁ : ℝ) (w₀ : UnitIntervalH10) (f : ℝ → UnitIntervalL2) :
    mildHeatH10 t₁ w₀ f t₁ = w₀ := by
  have hcurve : mildHeatCurve t₁ (TauCeti.W1p.value (w₀ : UnitIntervalH1)) f t₁ =
      TauCeti.W1p.value (w₀ : UnitIntervalH1) := by
    rw [mildHeatCurve_def, sub_self, Real.toNNReal_zero,
      ← (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).toStronglyContinuousSemigroup_apply,
      (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).map_zero_apply,
      intervalIntegral.integral_same, add_zero]
  refine Subtype.ext <| TauCeti.W1p.ext_value ?_
  rw [mildHeatH10]; simp_rw [hcurve]
  exact value_h10Spectral_eq_of_inner (summable_eigenvalue_mul_inner_sq w₀) fun _ ↦ rfl

/-- Splitting `mildHeatH10 t₁ w₀ f t = mildHeatH10 t₁ w₀ 0 t + mildHeatH10 t₁ 0 f t`. -/
theorem mildHeatH10_split_eq {t₁ t₂ : ℝ} (w₀ : UnitIntervalH10) {f : ℝ → UnitIntervalL2}
    (hf : ContinuousOn f (Icc t₁ t₂)) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    mildHeatH10 t₁ w₀ f t = mildHeatH10 t₁ w₀ 0 t + mildHeatH10 t₁ 0 f t := by
  have h0val : TauCeti.W1p.value ((0 : UnitIntervalH10) : UnitIntervalH1) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, Submodule.coe_zero, map_zero]
  have h0c : ContinuousOn (0 : ℝ → UnitIntervalL2) (Icc t₁ t₂) := continuous_zero.continuousOn
  refine Subtype.ext <| TauCeti.W1p.ext_value ?_
  have hadd := map_add (TauCeti.W1p.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
    (mildHeatH10 t₁ w₀ 0 t : UnitIntervalH1) (mildHeatH10 t₁ 0 f t : UnitIntervalH1)
  simp only [TauCeti.W1p.valueL_apply] at hadd
  change TauCeti.W1p.value (mildHeatH10 t₁ w₀ f t : UnitIntervalH1) =
    TauCeti.W1p.value ((mildHeatH10 t₁ w₀ 0 t : UnitIntervalH1) +
      (mildHeatH10 t₁ 0 f t : UnitIntervalH1))
  rw [hadd, value_mildHeatH10 w₀ hf ht, value_mildHeatH10 w₀ h0c ht,
    value_mildHeatH10 0 hf ht, h0val, mildHeatCurve_split_eq _ hf ht]

/-- Difference formula `mildHeatH10 t₁ w₀ f₁ t - mildHeatH10 t₁ w₀ f₂ t =
mildHeatH10 t₁ 0 (f₁ - f₂) t`. -/
theorem mildHeatH10_sub_eq {t₁ t₂ : ℝ} (w₀ : UnitIntervalH10) {f₁ f₂ : ℝ → UnitIntervalL2}
    (hf₁ : ContinuousOn f₁ (Icc t₁ t₂)) (hf₂ : ContinuousOn f₂ (Icc t₁ t₂))
    {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    mildHeatH10 t₁ w₀ f₁ t - mildHeatH10 t₁ w₀ f₂ t =
      mildHeatH10 t₁ 0 (fun τ ↦ f₁ τ - f₂ τ) t := by
  have h0val : TauCeti.W1p.value ((0 : UnitIntervalH10) : UnitIntervalH1) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, Submodule.coe_zero, map_zero]
  have hfsub : ContinuousOn (fun τ ↦ f₁ τ - f₂ τ) (Icc t₁ t₂) := hf₁.sub hf₂
  refine Subtype.ext <| TauCeti.W1p.ext_value ?_
  have hsub := map_sub (TauCeti.W1p.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
    (mildHeatH10 t₁ w₀ f₁ t : UnitIntervalH1) (mildHeatH10 t₁ w₀ f₂ t : UnitIntervalH1)
  simp only [TauCeti.W1p.valueL_apply] at hsub
  change TauCeti.W1p.value ((mildHeatH10 t₁ w₀ f₁ t : UnitIntervalH1) -
      (mildHeatH10 t₁ w₀ f₂ t : UnitIntervalH1)) =
    TauCeti.W1p.value (mildHeatH10 t₁ 0 (fun τ ↦ f₁ τ - f₂ τ) t : UnitIntervalH1)
  rw [hsub, value_mildHeatH10 w₀ hf₁ ht, value_mildHeatH10 w₀ hf₂ ht,
    value_mildHeatH10 0 hfsub ht, h0val,
    mildHeatCurve_split_eq _ hf₁ ht, mildHeatCurve_split_eq _ hf₂ ht,
    add_sub_add_left_eq_sub, mildHeatCurve_zero_sub_zero_eq hf₁ hf₂ ht]

/-- Semigroup `H^1_0` contraction `‖mildHeatH10 t₁ w₀ 0 t‖_{H^1} ≤ ‖w₀‖_{H^1}` for `t₁ ≤ t`. -/
theorem norm_mildHeatH10_zero_forcing_le {t₁ : ℝ} (w₀ : UnitIntervalH10) {t : ℝ}
    (ht : t₁ ≤ t) : ‖mildHeatH10 t₁ w₀ 0 t‖ ≤ ‖w₀‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg w₀) ?_
  have h0c : ContinuousOn (0 : ℝ → UnitIntervalL2) (Icc t₁ t) := continuous_zero.continuousOn
  have hi0 : IntegrableOn (0 : ℝ → UnitIntervalL2) (Ioo t₁ t) :=
    (h0c.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hc_sum : Summable (fun k : ℕ ↦ (1 + dirichletEigenvalue k) *
      ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2) :=
    (summable_h10Spectral_coeff_sq (summable_eigenvalue_mul_inner_sq w₀)).congr fun k ↦ by
      rw [mul_pow, Real.sq_sqrt (by linarith [dirichletEigenvalue_pos k])]
  rw [norm_unitIntervalH10_sq_eq_tsum w₀, norm_unitIntervalH10_sq_eq_tsum (mildHeatH10 t₁ w₀ 0 t),
    value_mildHeatH10 w₀ h0c (right_mem_Icc.mpr ht)]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ hc_sum
  · rw [inner_mildHeatCurve_dirichletSineL2 (TauCeti.W1p.value (w₀ : UnitIntervalH1))
      hi0 (right_mem_Icc.mpr ht) k]
    simp only [Pi.zero_apply, inner_zero_left, mul_zero, intervalIntegral.integral_zero, add_zero]
    have hexp : Real.exp (-(t - t₁) * dirichletEigenvalue k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht, dirichletEigenvalue_pos k])
    have hexp2 : Real.exp (-(t - t₁) * dirichletEigenvalue k) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos (-(t - t₁) * dirichletEigenvalue k)]
    rw [mul_pow]
    have hnonneg : 0 ≤ (1 + dirichletEigenvalue k) *
        ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2 :=
      mul_nonneg (by linarith [dirichletEigenvalue_pos k]) (sq_nonneg _)
    calc (1 + dirichletEigenvalue k) *
          (Real.exp (-(t - t₁) * dirichletEigenvalue k) ^ 2 *
            ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2)
        = Real.exp (-(t - t₁) * dirichletEigenvalue k) ^ 2 *
            ((1 + dirichletEigenvalue k) *
              ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2) := by ring
      _ ≤ 1 * ((1 + dirichletEigenvalue k) *
            ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2) :=
          mul_le_mul_of_nonneg_right hexp2 hnonneg
      _ = _ := one_mul _
  · exact (summable_h10Spectral_coeff_sq
      (summable_eigenvalue_mildHeatCurve_zero_forcing w₀ ht)).congr fun k ↦ by
        rw [mul_pow, Real.sq_sqrt (by linarith [dirichletEigenvalue_pos k])]

/-- Duhamel `H^1_0` smoothing estimate `‖mildHeatH10 t₁ 0 f t‖_{H^1} ≤ √(t - t₁) M` when
`‖f‖_{L^2} ≤ M`. -/
theorem norm_mildHeatH10_zero_init_le {t₁ t₂ : ℝ} {f : ℝ → UnitIntervalL2}
    (hf : ContinuousOn f (Icc t₁ t₂)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ τ ∈ Icc t₁ t₂, ‖f τ‖ ≤ M) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    ‖mildHeatH10 t₁ 0 f t‖ ≤ Real.sqrt (t - t₁) * M := by
  have h0val : TauCeti.W1p.value ((0 : UnitIntervalH10) : UnitIntervalH1) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, Submodule.coe_zero, map_zero]
  have hgrad := (summable_eigenvalue_mildHeatCurve_zero_init hf ht).2
  have hgrad_eq : ‖TauCeti.W1p.gradient (mildHeatH10 t₁ 0 f t : UnitIntervalH1)‖ ^ 2 =
      ∑' k : ℕ, dirichletEigenvalue k * ⟪mildHeatCurve t₁ 0 f t, dirichletSineL2 k⟫_ℝ ^ 2 := by
    rw [norm_gradient_sq_eq_tsum, value_mildHeatH10 0 hf ht, h0val]
  have hint_le : ∫ τ in t₁..t, ‖f τ‖ ^ 2 ≤ (t - t₁) * M ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on ht.1
      ((hf.mono (Icc_subset_Icc_right ht.2)).norm.pow 2 |>.intervalIntegrable_of_Icc
        (μ := volume) ht.1)
      intervalIntegrable_const fun τ hτ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hbound τ ⟨hτ.1, hτ.2.trans ht.2⟩) 2
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hsq : ‖mildHeatH10 t₁ 0 f t‖ ^ 2 ≤ (Real.sqrt (t - t₁) * M) ^ 2 := by
    have hnorm_sq := norm_unitIntervalH10_sq_le_mul_norm_gradient_sq (mildHeatH10 t₁ 0 f t)
    have hstep1 : ‖mildHeatH10 t₁ 0 f t‖ ^ 2 ≤
        ((1 + 1 / Real.pi ^ 2) / 2) * ∫ τ in t₁..t, ‖f τ‖ ^ 2 := by
      have hh : (1 + 1 / Real.pi ^ 2) * ((1 / 2) * ∫ τ in t₁..t, ‖f τ‖ ^ 2) =
          ((1 + 1 / Real.pi ^ 2) / 2) * ∫ τ in t₁..t, ‖f τ‖ ^ 2 := by ring
      rw [← hh]
      exact hnorm_sq.trans (mul_le_mul_of_nonneg_left (hgrad_eq.symm ▸ hgrad) (by positivity))
    have hstep2 : ((1 + 1 / Real.pi ^ 2) / 2) * ∫ τ in t₁..t, ‖f τ‖ ^ 2 ≤ (t - t₁) * M ^ 2 :=
      (mul_le_mul one_add_inv_pi_sq_div_two_lt_one.le hint_le
        (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht.1)]
    exact hstep1.trans hstep2
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hM) hsq

/-- Lipschitz continuity `‖mildHeatH10 t₁ w₀ f₁ t - mildHeatH10 t₁ w₀ f₂ t‖_{H^1} ≤ √(t - t₁) M`
with respect to `f ∈ C([t₁, t₂]; L^2)`. -/
theorem norm_mildHeatH10_sub_le {t₁ t₂ : ℝ} (w₀ : UnitIntervalH10)
    {f₁ f₂ : ℝ → UnitIntervalL2} (hf₁ : ContinuousOn f₁ (Icc t₁ t₂))
    (hf₂ : ContinuousOn f₂ (Icc t₁ t₂)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ τ ∈ Icc t₁ t₂, ‖f₁ τ - f₂ τ‖ ≤ M) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    ‖mildHeatH10 t₁ w₀ f₁ t - mildHeatH10 t₁ w₀ f₂ t‖ ≤ Real.sqrt (t - t₁) * M := by
  rw [mildHeatH10_sub_eq w₀ hf₁ hf₂ ht]
  exact norm_mildHeatH10_zero_init_le (hf₁.sub hf₂) hM hbound ht

private lemma continuousOn_mildHeatH10_zero_forcing {t₁ t₂ : ℝ} (_ht₁₂ : t₁ ≤ t₂)
    (w₀ : UnitIntervalH10) : ContinuousOn (fun t ↦ mildHeatH10 t₁ w₀ 0 t) (Icc t₁ t₂) := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun U hU ↦ ?_
  rw [Metric.mem_uniformity_dist] at hU; obtain ⟨ε, hε, hUε⟩ := hU
  let c : ℕ → ℝ := fun k ↦ (1 + dirichletEigenvalue k) *
    ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 k⟫_ℝ ^ 2
  have hc_sum : Summable c :=
    (summable_h10Spectral_coeff_sq (summable_eigenvalue_mul_inner_sq w₀)).congr fun k ↦ by
      rw [mul_pow, Real.sq_sqrt (by linarith [dirichletEigenvalue_pos k])]
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, c (k + N)) atTop (𝓝 0) := by
    have hts : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, c k) - ∑ k ∈ Finset.range N, c k)
        atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, c k)).sub
        hc_sum.hasSum.tendsto_sum_nat
    exact hts.congr fun N ↦ by rw [← hc_sum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  obtain ⟨N, hN⟩ := (htail_lim.eventually (Iio_mem_nhds (sq_pos_of_pos hε))).exists
  let P : ℝ → UnitIntervalH10 := fun t ↦ ∑ j ∈ Finset.range N,
    (Real.sqrt (1 + dirichletEigenvalue j) * Real.exp (-(t - t₁) * dirichletEigenvalue j) *
      ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 j⟫_ℝ) • h10SineNormed j
  have hP_cont : ContinuousOn P (Icc t₁ t₂) := continuousOn_finsetSum (Finset.range N) fun j _ ↦
    ((by fun_prop : Continuous fun t ↦ Real.sqrt (1 + dirichletEigenvalue j) *
      Real.exp (-(t - t₁) * dirichletEigenvalue j) *
      ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 j⟫_ℝ).smul
      continuous_const).continuousOn
  refine ⟨P, hP_cont, fun t ht ↦ hUε ?_⟩
  rw [dist_eq_norm]
  have hi0 : IntegrableOn (0 : ℝ → UnitIntervalL2) (Ioo t₁ t) :=
    (continuous_zero.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  let a : ℕ → ℝ := fun k ↦ Real.sqrt (1 + dirichletEigenvalue k) *
    (Real.exp (-(t - t₁) * dirichletEigenvalue k) *
      ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 k⟫_ℝ)
  have ha_sq : Summable (fun k ↦ a k ^ 2) :=
    (summable_h10Spectral_coeff_sq (summable_eigenvalue_mildHeatCurve_zero_forcing w₀ ht.1)).congr
      fun k ↦ by
        dsimp only [a]
        rw [inner_mildHeatCurve_dirichletSineL2 (TauCeti.W1p.value (w₀ : UnitIntervalH1))
          hi0 (right_mem_Icc.mpr ht.1) k]
        simp only [Pi.zero_apply, inner_zero_left, mul_zero, intervalIntegral.integral_zero,
          add_zero]
  have hmild_eq : mildHeatH10 t₁ w₀ 0 t = ∑' k : ℕ, a k • h10SineNormed k := by
    dsimp only [mildHeatH10, h10Spectral]; congr 1; ext k
    rw [inner_mildHeatCurve_dirichletSineL2 (TauCeti.W1p.value (w₀ : UnitIntervalH1))
      hi0 (right_mem_Icc.mpr ht.1) k]
    simp [a]
  have hP_eq : P t = ∑ j ∈ Finset.range N, a j • h10SineNormed j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [a, mul_assoc]
  have hsq_tail : ‖mildHeatH10 t₁ w₀ 0 t - P t‖ ^ 2 ≤ ∑' k : ℕ, c (k + N) := by
    rw [hmild_eq, hP_eq, norm_tsum_sub_sum_sq_of_orthonormal orthonormal_h10SineNormed ha_sq N]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff N).mpr ha_sq)
      ((summable_nat_add_iff N).mpr hc_sum)
    have hexp : Real.exp (-(t - t₁) * dirichletEigenvalue (k + N)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht.1, dirichletEigenvalue_pos (k + N)])
    have hexp2 : Real.exp (-(t - t₁) * dirichletEigenvalue (k + N)) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos (-(t - t₁) * dirichletEigenvalue (k + N))]
    dsimp only [a, c]
    rw [mul_pow, Real.sq_sqrt (by linarith [dirichletEigenvalue_pos (k + N)]), mul_pow]
    have hnn : 0 ≤ (1 + dirichletEigenvalue (k + N)) *
        ⟪TauCeti.W1p.value (w₀ : UnitIntervalH1), dirichletSineL2 (k + N)⟫_ℝ ^ 2 :=
      mul_nonneg (by linarith [dirichletEigenvalue_pos (k + N)]) (sq_nonneg _)
    nlinarith
  nlinarith [norm_nonneg (mildHeatH10 t₁ w₀ 0 t - P t), hsq_tail.trans_lt hN]

private lemma continuousOn_mildHeatH10_zero_init {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {f : ℝ → UnitIntervalL2} (hf : ContinuousOn f (Icc t₁ t₂)) :
    ContinuousOn (fun t ↦ mildHeatH10 t₁ 0 f t) (Icc t₁ t₂) := by
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · rw [Icc_self]; exact continuousOn_singleton _ _
  have h0val : TauCeti.W1p.value ((0 : UnitIntervalH10) : UnitIntervalH1) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, Submodule.coe_zero, map_zero]
  let μ := volume.restrict (Ioo t₁ t₂)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  have hi : IntegrableOn f (Ioo t₁ t₂) :=
    (hf.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hnorm_sq_int : Integrable (fun τ ↦ ‖f τ‖ ^ 2) μ :=
    ((hf.norm.pow 2).integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  let T_N : ℕ → ℝ → ℝ := fun N τ ↦ ‖f τ‖ ^ 2 - ∑ k ∈ Finset.range N, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2
  have hT_meas : ∀ N : ℕ, AEStronglyMeasurable (T_N N) μ := fun N ↦
    ((hf.norm.pow 2).sub (continuousOn_finsetSum (Finset.range N) fun k _ ↦
      (continuousOn_inner_dirichletSineL2 hf k).pow 2)).aestronglyMeasurable
      measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have hT_bound : ∀ N : ℕ, ∀ᵐ τ ∂μ, ‖T_N N τ‖ ≤ ‖f τ‖ ^ 2 := fun N ↦
    Filter.Eventually.of_forall fun τ ↦ by
      have hbes :=
        orthonormal_dirichletSineL2.sum_inner_products_le (s := Finset.range N) (x := f τ)
      have hsum_eq : ∑ k ∈ Finset.range N, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2 =
          ∑ k ∈ Finset.range N, ‖⟪dirichletSineL2 k, f τ⟫_ℝ‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [real_inner_comm (dirichletSineL2 k) (f τ), Real.norm_eq_abs, sq_abs]
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hsum_eq.symm ▸ hbes))]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hT_lim : ∀ᵐ τ ∂μ, Tendsto (fun N : ℕ ↦ T_N N τ) atTop (𝓝 0) :=
    Filter.Eventually.of_forall fun τ ↦ by
      have hsum : Summable (fun k : ℕ ↦ ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2) :=
        (orthonormal_dirichletSineL2.inner_products_summable (f τ)).congr fun k ↦ by
          rw [real_inner_comm (dirichletSineL2 k) (f τ), Real.norm_eq_abs, sq_abs]
      have hparseval : ‖f τ‖ ^ 2 = ∑' k : ℕ, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2 := by
        rw [← dirichletSineBasis.repr.norm_map (f τ), ← Real.rpow_two,
          ← ENNReal.toReal_ofNat (n := 2), lp.norm_rpow_eq_tsum (by norm_num)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]; congr 1; ext k
        rw [dirichletSineBasis_repr_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]
      have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2)).sub
        hsum.hasSum.tendsto_sum_nat
      rw [sub_self] at hsub
      simpa only [T_N, hparseval] using hsub
  have hint_lim : Tendsto (fun N : ℕ ↦ ∫ τ in t₁..t₂, T_N N τ) atTop (𝓝 0) := by
    have hd := tendsto_integral_of_dominated_convergence (fun τ ↦ ‖f τ‖ ^ 2) hT_meas hnorm_sq_int
      hT_bound hT_lim
    simp only [integral_zero] at hd
    exact hd.congr fun N ↦ by
      rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
  refine continuousOn_of_uniform_approx_of_continuousOn fun U hU ↦ ?_
  rw [Metric.mem_uniformity_dist] at hU; obtain ⟨ε, hε, hUε⟩ := hU
  obtain ⟨N, hN⟩ := (hint_lim.eventually (Iio_mem_nhds (sq_pos_of_pos hε))).exists
  let P : ℝ → UnitIntervalH10 := fun t ↦ ∑ j ∈ Finset.range N,
    (Real.sqrt (1 + dirichletEigenvalue j) * ⟪mildHeatCurve t₁ 0 f t, dirichletSineL2 j⟫_ℝ) •
      h10SineNormed j
  have hP_cont : ContinuousOn P (Icc t₁ t₂) := continuousOn_finsetSum (Finset.range N) fun j _ ↦
    (continuousOn_const.mul (continuousOn_inner_dirichletSineL2
      (continuousOn_mildHeatCurve_of_integrableOn hlt.le 0 hi) j)).smul continuousOn_const
  refine ⟨P, hP_cont, fun t ht ↦ hUε ?_⟩
  rw [dist_eq_norm]
  let a : ℕ → ℝ := fun k ↦ Real.sqrt (1 + dirichletEigenvalue k) *
    ⟪mildHeatCurve t₁ 0 f t, dirichletSineL2 k⟫_ℝ
  have ha_sq : Summable (fun k ↦ a k ^ 2) :=
    (summable_h10Spectral_coeff_sq (summable_eigenvalue_mildHeatCurve_zero_init hf ht).1).congr
      fun k ↦ by dsimp only [a]
  have hmild_eq : mildHeatH10 t₁ 0 f t = ∑' k : ℕ, a k • h10SineNormed k := by
    dsimp only [mildHeatH10, h10Spectral]; congr 1; ext k; rw [h0val]
  have htail_le : ∑' k : ℕ, a (k + N) ^ 2 ≤ ∫ τ in t₁..t₂, T_N N τ := by
    have hmode_int : ∀ k : ℕ, IntervalIntegrable (fun τ ↦ ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2)
        volume t₁ t₂ := fun k ↦
      ((continuousOn_inner_dirichletSineL2 hf k).pow 2).intervalIntegrable_of_Icc
        (μ := volume) hlt.le
    refine ((summable_nat_add_iff N).mpr ha_sq).tsum_le_of_sum_range_le fun M ↦ ?_
    have hterm_le : ∀ k : ℕ, a k ^ 2 ≤ ∫ τ in t₁..t₂, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2 := fun k ↦ by
      dsimp only [a]
      rw [mul_pow, Real.sq_sqrt (by linarith [dirichletEigenvalue_pos k])]
      have h1 : (1 + dirichletEigenvalue k) * ⟪mildHeatCurve t₁ 0 f t, dirichletSineL2 k⟫_ℝ ^ 2 ≤
          2 * (dirichletEigenvalue k * ⟪mildHeatCurve t₁ 0 f t, dirichletSineL2 k⟫_ℝ ^ 2) := by
        nlinarith [one_le_dirichletEigenvalue k,
          sq_nonneg ⟪mildHeatCurve t₁ 0 f t, dirichletSineL2 k⟫_ℝ]
      have h2 := dirichletEigenvalue_mul_duhamel_mode_sq_le hf ht k
      rw [inner_mildHeatCurve_dirichletSineL2 0 hi ht k, inner_zero_left, mul_zero, zero_add]
      rw [inner_mildHeatCurve_dirichletSineL2 0 hi ht k, inner_zero_left, mul_zero, zero_add] at h1
      have h3 : ∫ τ in t₁..t, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2 ≤
          ∫ τ in t₁..t₂, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2 :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (hmode_int k)
      linarith
    have hsum_le : ∑ k ∈ Finset.range M, a (k + N) ^ 2 ≤
        ∫ τ in t₁..t₂, ∑ k ∈ Finset.range M, ⟪f τ, dirichletSineL2 (k + N)⟫_ℝ ^ 2 := by
      rw [intervalIntegral_finsetSum (Finset.range M) fun k _ ↦ hmode_int (k + N)]
      exact Finset.sum_le_sum fun k _ ↦ hterm_le (k + N)
    have hint_part : IntervalIntegrable
        (fun τ ↦ ∑ k ∈ Finset.range M, ⟪f τ, dirichletSineL2 (k + N)⟫_ℝ ^ 2) volume t₁ t₂ :=
      (continuousOn_finsetSum (Finset.range M) fun k _ ↦
        (continuousOn_inner_dirichletSineL2 hf (k + N)).pow 2).intervalIntegrable_of_Icc
          (μ := volume) hlt.le
    have hint_rem : IntervalIntegrable (T_N N) volume t₁ t₂ :=
      ((hf.norm.pow 2).sub (continuousOn_finsetSum (Finset.range N) fun k _ ↦
        (continuousOn_inner_dirichletSineL2 hf k).pow 2)).intervalIntegrable_of_Icc
          (μ := volume) hlt.le
    refine hsum_le.trans (intervalIntegral.integral_mono_on hlt.le hint_part hint_rem fun τ _ ↦ ?_)
    dsimp only [T_N]
    have hsum_disj : (∑ k ∈ Finset.range N, ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2) +
        (∑ k ∈ Finset.range M, ⟪f τ, dirichletSineL2 (k + N)⟫_ℝ ^ 2) =
        ∑ k ∈ Finset.range (N + M), ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2 := by
      rw [Finset.sum_range_add]; simp_rw [add_comm N]
    have hbes := orthonormal_dirichletSineL2.sum_inner_products_le
      (s := Finset.range (N + M)) (x := f τ)
    have hsum_eq : ∑ k ∈ Finset.range (N + M), ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2 =
        ∑ k ∈ Finset.range (N + M), ‖⟪dirichletSineL2 k, f τ⟫_ℝ‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [real_inner_comm (dirichletSineL2 k) (f τ), Real.norm_eq_abs, sq_abs]
    linarith [hsum_eq.symm ▸ hbes]
  have hnorm_sq : ‖mildHeatH10 t₁ 0 f t - P t‖ ^ 2 = ∑' k : ℕ, a (k + N) ^ 2 := by
    rw [hmild_eq]
    exact norm_tsum_sub_sum_sq_of_orthonormal orthonormal_h10SineNormed ha_sq N
  nlinarith [norm_nonneg (mildHeatH10 t₁ 0 f t - P t), (hnorm_sq ▸ htail_le).trans_lt hN]

/-- Continuity on `[t₁, t₂]` of `t ↦ mildHeatH10 t₁ w₀ f t` in `UnitIntervalH10` for `w₀ ∈ H^1_0`
and continuous `f`. -/
theorem continuousOn_mildHeatH10 {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (w₀ : UnitIntervalH10)
    {f : ℝ → UnitIntervalL2} (hf : ContinuousOn f (Icc t₁ t₂)) :
    ContinuousOn (mildHeatH10 t₁ w₀ f) (Icc t₁ t₂) := by
  have hc := (continuousOn_mildHeatH10_zero_forcing ht₁₂ w₀).add
    (continuousOn_mildHeatH10_zero_init ht₁₂ hf)
  exact hc.congr fun t ht ↦ by rw [Pi.add_apply, ← mildHeatH10_split_eq w₀ hf ht]

/-- Pointwise a.e. Sobolev embedding `|D a + w| ≤ √2 ‖(w, a)‖_{H^1}` on `(0, 1)`. -/
theorem ae_abs_boundaryLiftOp_add_value_le (wa : StateSpaceH1) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      |((boundaryLiftOp wa.snd + TauCeti.W1p.value (wa.fst : UnitIntervalH1) :
        UnitIntervalL2) : ℝ → ℝ) x| ≤ Real.sqrt 2 * ‖wa‖ := by
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  filter_upwards [Lp.coeFn_add (boundaryLiftOp wa.snd)
      (TauCeti.W1p.value (wa.fst : UnitIntervalH1)),
    Lp.coeFn_smul wa.snd boundaryProfileL2, memLp_boundaryProfileFun.coeFn_toLp,
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (wa.fst : UnitIntervalH1)] with
    x hadd hsmul hprof hrep
  rw [hadd, Pi.add_apply, boundaryLiftOp_apply, hsmul, Pi.smul_apply, smul_eq_mul,
    boundaryProfileL2_def, hprof, hrep]
  have hb : |wa.snd * boundaryProfileFun x| ≤ |wa.snd| := by
    rw [abs_mul, boundaryProfileFun_def]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hw : |TauCeti.W1p.intervalRepresentativeL zero_lt_one (wa.fst : UnitIntervalH1)
      (projIcc 0 1 zero_le_one x)| ≤ Real.sqrt 2 * ‖wa.fst‖ := by
    have hraw := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst zero_lt_one
      (wa.fst : UnitIntervalH1) (projIcc 0 1 zero_le_one x)
    rwa [sub_zero, TauCeti.sobolevIntervalConst_one, Submodule.norm_coe] at hraw
  rw [norm_stateSpaceH1]
  refine (abs_add_le _ _).trans ?_
  nlinarith [abs_nonneg wa.snd]

/-- Component projection bound `‖z.fst‖_{L^2} ≤ ‖z‖_{\mathcal{H}}`. -/
theorem norm_stateSpaceH_fst_le (z : StateSpaceH) : ‖z.fst‖ ≤ ‖z‖ := by
  linarith [norm_stateSpaceH z, abs_nonneg z.snd]

/-- Norm bound `‖D a + w‖_{L^2} ≤ ‖(w, a)‖_{\mathcal{H}}`. -/
theorem norm_boundaryLiftOp_add_fst_le (z : StateSpaceH) :
    ‖boundaryLiftOp z.snd + z.fst‖ ≤ ‖z‖ := by
  have hz := norm_stateSpaceH z
  linarith [norm_add_le (boundaryLiftOp z.snd) z.fst, norm_boundaryLiftOp_apply_le z.snd]

/-- Shifted Allen–Cahn nonlinearity `w - D G(w, a) - (D a + w)^3` as a map `H^1 → L^2`. -/
noncomputable def shiftedNonlin (G : StateSpaceH → ℝ)
    (wa : StateSpaceH1) : UnitIntervalL2 :=
  let z := stateSpaceH1ToH wa
  z.fst - boundaryLiftOp (G z) - cubicNemytskiiL2 (boundaryLiftOp z.snd + z.fst)

/-- Definitional unfolding of `shiftedNonlin`. -/
theorem shiftedNonlin_def (G : StateSpaceH → ℝ) (wa : StateSpaceH1) :
    shiftedNonlin G wa = let z := stateSpaceH1ToH wa
      z.fst - boundaryLiftOp (G z) - cubicNemytskiiL2 (boundaryLiftOp z.snd + z.fst) := by rfl

/-- Linear-plus-cubic growth bound on `shiftedNonlin` for a continuous linear feedback `G`. -/
theorem norm_shiftedNonlin_le (G : StateSpaceH →L[ℝ] ℝ) {R : ℝ}
    {wa : StateSpaceH1} (hwa : ‖wa‖ ≤ R) :
    ‖shiftedNonlin (fun z ↦ G z) wa‖ ≤ (1 + ‖G‖ + 2 * R ^ 2) * ‖wa‖ := by
  dsimp only [shiftedNonlin]
  set z := stateSpaceH1ToH wa
  have hz_le : ‖z‖ ≤ ‖wa‖ := norm_stateSpaceH1ToH_le wa
  have h1 : ‖z.fst‖ ≤ ‖wa‖ := (norm_stateSpaceH_fst_le z).trans hz_le
  have h2 : ‖boundaryLiftOp (G z)‖ ≤ ‖G‖ * ‖wa‖ :=
    (norm_boundaryLiftOp_apply_le _).trans <|
      (Real.norm_eq_abs _ ▸ G.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz_le (norm_nonneg G))
  have hae := ae_abs_boundaryLiftOp_add_value_le wa
  have h3a : ‖cubicNemytskiiL2 (boundaryLiftOp z.snd + z.fst)‖ ≤
      (Real.sqrt 2 * ‖wa‖) ^ 2 * ‖boundaryLiftOp z.snd + z.fst‖ := by
    have hr := norm_cubicNemytskiiL2_le_of_ae_abs_le hae
    rwa [← stateSpaceH1ToH_fst, ← stateSpaceH1ToH_snd] at hr
  have h3b : ‖boundaryLiftOp z.snd + z.fst‖ ≤ ‖wa‖ :=
    (norm_boundaryLiftOp_add_fst_le z).trans hz_le
  have h3 : ‖cubicNemytskiiL2 (boundaryLiftOp z.snd + z.fst)‖ ≤ 2 * R ^ 2 * ‖wa‖ := by
    refine h3a.trans ?_; rw [mul_pow, Real.sq_sqrt zero_le_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwa 2)
      zero_le_two) h3b (norm_nonneg _) (by positivity)
  have hsub := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
  exact hsub.trans_eq (by ring)

/-- Local Lipschitz bound for the shifted cubic map `(w, a) ↦ (D a + w)^3` in `H^1 → L^2`. -/
theorem norm_cubic_shifted_sub_le {R : ℝ} {wa₁ wa₂ : StateSpaceH1}
    (h₁ : ‖wa₁‖ ≤ R) (h₂ : ‖wa₂‖ ≤ R) :
    ‖cubicNemytskiiL2 (boundaryLiftOp (stateSpaceH1ToH wa₁).snd + (stateSpaceH1ToH wa₁).fst) -
      cubicNemytskiiL2 (boundaryLiftOp (stateSpaceH1ToH wa₂).snd + (stateSpaceH1ToH wa₂).fst)‖ ≤
      6 * R ^ 2 * ‖stateSpaceH1ToH wa₁ - stateSpaceH1ToH wa₂‖ := by
  set z₁ := stateSpaceH1ToH wa₁; set z₂ := stateSpaceH1ToH wa₂
  have hae₁ : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      |((boundaryLiftOp z₁.snd + z₁.fst : UnitIntervalL2) : ℝ → ℝ) x| ≤ Real.sqrt 2 * R :=
    (ae_abs_boundaryLiftOp_add_value_le wa₁).mono fun x hx ↦ by
      rw [← stateSpaceH1ToH_fst, ← stateSpaceH1ToH_snd] at hx
      exact hx.trans (mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _))
  have hae₂ : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      |((boundaryLiftOp z₂.snd + z₂.fst : UnitIntervalL2) : ℝ → ℝ) x| ≤ Real.sqrt 2 * R :=
    (ae_abs_boundaryLiftOp_add_value_le wa₂).mono fun x hx ↦ by
      rw [← stateSpaceH1ToH_fst, ← stateSpaceH1ToH_snd] at hx
      exact hx.trans (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _))
  have hd_arg : ‖(boundaryLiftOp z₁.snd + z₁.fst) - (boundaryLiftOp z₂.snd + z₂.fst)‖ ≤
      ‖z₁ - z₂‖ := by
    have hrew : (boundaryLiftOp z₁.snd + z₁.fst) - (boundaryLiftOp z₂.snd + z₂.fst) =
        boundaryLiftOp (z₁ - z₂).snd + (z₁ - z₂).fst := by
      have hf : (z₁ - z₂).fst = z₁.fst - z₂.fst := rfl
      have hs : (z₁ - z₂).snd = z₁.snd - z₂.snd := rfl
      rw [hf, hs, map_sub]; abel
    rw [hrew]; exact norm_boundaryLiftOp_add_fst_le (z₁ - z₂)
  have hconst : (3 / 2 : ℝ) * ((Real.sqrt 2 * R) ^ 2 + (Real.sqrt 2 * R) ^ 2) = 6 * R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
  exact (norm_cubicNemytskiiL2_sub_le_of_ae_abs_le hae₁ hae₂).trans
    (by rw [hconst]; exact mul_le_mul_of_nonneg_left hd_arg (by positivity))

/-- Local Lipschitz estimate for `shiftedNonlin` with respect to the `StateSpaceH` norm. -/
theorem norm_shiftedNonlin_sub_le (G : StateSpaceH →L[ℝ] ℝ) {R : ℝ}
    {wa₁ wa₂ : StateSpaceH1} (h₁ : ‖wa₁‖ ≤ R) (h₂ : ‖wa₂‖ ≤ R) :
    ‖shiftedNonlin (fun z ↦ G z) wa₁ - shiftedNonlin (fun z ↦ G z) wa₂‖ ≤
      (1 + ‖G‖ + 6 * R ^ 2) * ‖stateSpaceH1ToH wa₁ - stateSpaceH1ToH wa₂‖ := by
  dsimp only [shiftedNonlin]
  set z₁ := stateSpaceH1ToH wa₁; set z₂ := stateSpaceH1ToH wa₂
  have hd_fst : ‖z₁.fst - z₂.fst‖ ≤ ‖z₁ - z₂‖ := norm_stateSpaceH_fst_le (z₁ - z₂)
  have hd_lift : ‖boundaryLiftOp (G z₁) - boundaryLiftOp (G z₂)‖ ≤ ‖G‖ * ‖z₁ - z₂‖ := by
    rw [← map_sub, ← map_sub]
    exact (norm_boundaryLiftOp_apply_le _).trans (Real.norm_eq_abs _ ▸ G.le_opNorm (z₁ - z₂))
  have hcube := norm_cubic_shifted_sub_le h₁ h₂
  rw [show (z₁.fst - boundaryLiftOp (G z₁) - cubicNemytskiiL2 (boundaryLiftOp z₁.snd + z₁.fst)) -
      (z₂.fst - boundaryLiftOp (G z₂) - cubicNemytskiiL2 (boundaryLiftOp z₂.snd + z₂.fst)) =
      (z₁.fst - z₂.fst) - (boundaryLiftOp (G z₁) - boundaryLiftOp (G z₂)) -
        (cubicNemytskiiL2 (boundaryLiftOp z₁.snd + z₁.fst) -
          cubicNemytskiiL2 (boundaryLiftOp z₂.snd + z₂.fst)) by abel]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add hd_fst hd_lift)) hcube)).trans_eq (by ring)

/-- Continuity of `shiftedNonlin G : StateSpaceH1 → UnitIntervalL2` for continuous `G`. -/
theorem continuous_shiftedNonlin {G : StateSpaceH → ℝ} (hG : Continuous G) :
    Continuous (shiftedNonlin G) := by
  have h1 : Continuous (fun wa : StateSpaceH1 ↦ (stateSpaceH1ToH wa).fst) :=
    continuous_fst.comp ((WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ).continuous.comp
      stateSpaceH1ToH.continuous)
  have h2 : Continuous (fun wa : StateSpaceH1 ↦ boundaryLiftOp (G (stateSpaceH1ToH wa))) :=
    boundaryLiftOp.continuous.comp (hG.comp stateSpaceH1ToH.continuous)
  have h3 : Continuous (fun wa : StateSpaceH1 ↦
      cubicNemytskiiL2 (boundaryLiftOp (stateSpaceH1ToH wa).snd + (stateSpaceH1ToH wa).fst)) := by
    rw [continuous_iff_continuousAt]; intro wa₀; rw [Metric.continuousAt_iff]; intro ε hε
    let R := ‖wa₀‖ + 1
    have hL : 0 < 6 * R ^ 2 := by positivity
    refine ⟨min 1 (ε / (6 * R ^ 2)), lt_min zero_lt_one (div_pos hε hL), fun {wa} hwa ↦ ?_⟩
    rw [dist_eq_norm] at hwa ⊢
    have hwa_norm : ‖wa‖ ≤ R := by
      linarith [norm_sub_norm_le wa wa₀, hwa.trans_le (min_le_left _ _)]
    have hz_sub : ‖stateSpaceH1ToH wa - stateSpaceH1ToH wa₀‖ ≤ ‖wa - wa₀‖ := by
      rw [← map_sub]; exact norm_stateSpaceH1ToH_le (wa - wa₀)
    have hlip := (norm_cubic_shifted_sub_le hwa_norm (by linarith : ‖wa₀‖ ≤ R)).trans
      (mul_le_mul_of_nonneg_left hz_sub hL.le)
    refine hlip.trans_lt ?_
    calc 6 * R ^ 2 * ‖wa - wa₀‖
        < 6 * R ^ 2 * (ε / (6 * R ^ 2)) :=
          mul_lt_mul_of_pos_left (hwa.trans_le (min_le_right _ _)) hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  exact (h1.sub h2).sub h3

end Papers.arxiv_2607_03031
