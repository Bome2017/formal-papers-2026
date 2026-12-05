module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wang, Peter Benner, Jan Heiland,
   "Partial Observation of Linear Systems with the Mori-Zwanzig Formalism", arXiv:2606.23341,
   https://arxiv.org/abs/2606.23341, DOI: https://doi.org/10.1002/pamm.70222. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian

import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Vector Quadrature, Damped Spring Chains, and 2D Wave Operators

This module supplies the numerical-quadrature and spatially discretized PDE building blocks for
Mori--Zwanzig experiments on linear damped oscillator chains and the damped 2D wave equation:

1. **Vector-valued composite trapezoidal quadrature**: coordinatewise trapezoidal quadrature
   `Papers.arxiv_2606_23341.compositeTrapezoidalVec` for `f : ℝ → (Fin m → ℝ)`,
   coordinate-evaluation commutation with Bochner interval integrals
   (`Papers.arxiv_2606_23341.integral_pi_apply`), the endpoint-and-interior vector formula
   (`Papers.arxiv_2606_23341.compositeTrapezoidalVec_eq_step_smul`), the $O(h^2)$ sup-norm $C^2$
   error bound (`Papers.arxiv_2606_23341.norm_integral_sub_compositeTrapezoidalVec_le`), and
   asymptotic convergence under continuity alone
   (`Papers.arxiv_2606_23341.tendsto_compositeTrapezoidalVec`).
2. **Damped second-order spring-chain operators and periodic forcing**: the first-order block
   state-space matrix `Papers.arxiv_2606_23341.dampedSecondOrderMatrix` parameterized by stiffness
   and damping matrices `K, D`, block extractions, scaled symmetry/positivity instantiations on the
   grounded Dirichlet chain `Matrix.poissonTridiag`, the free Neumann chain
   `Matrix.neumannLaplacian1D`, and the continuous periodic forcing input
   `Papers.arxiv_2606_23341.periodicChainForcing`.
3. **2D discrete Dirichlet Laplacian and damped wave first-order matrix**: the negative-definite
   Kronecker-sum 2D Dirichlet Laplacian `Papers.arxiv_2606_23341.dirichletLaplacian2D`, its
   5-point central-difference stencil action
   `Papers.arxiv_2606_23341.dirichletLaplacian2D_mulVec`, symmetry and positivity of
   `-dirichletLaplacian2D`, the first-order wave state-space matrix
   `Papers.arxiv_2606_23341.waveFirstOrderMatrix`, and the centered Gaussian initial pulse
   `Papers.arxiv_2606_23341.gaussianPulse2D`.

## Main declarations

- **Vector-valued composite trapezoidal quadrature**:
  `Papers.arxiv_2606_23341.compositeTrapezoidalVec`,
  `Papers.arxiv_2606_23341.compositeTrapezoidalVec_def`,
  `Papers.arxiv_2606_23341.compositeTrapezoidalVec_apply`,
  `Papers.arxiv_2606_23341.integral_pi_apply`,
  `Papers.arxiv_2606_23341.compositeTrapezoidalVec_eq_step_smul`,
  `Papers.arxiv_2606_23341.abs_integral_sub_compositeTrapezoidalVec_apply_le`,
  `Papers.arxiv_2606_23341.norm_integral_sub_compositeTrapezoidalVec_le`,
  `Papers.arxiv_2606_23341.tendsto_compositeTrapezoidalVec`.
- **Damped 1D spring-chain matrix operators and periodic forcing**:
  `Papers.arxiv_2606_23341.dampedSecondOrderMatrix`,
  `Papers.arxiv_2606_23341.dampedSecondOrderMatrix_def`,
  `Papers.arxiv_2606_23341.dampedSecondOrderMatrix_toBlocks₁₁`,
  `Papers.arxiv_2606_23341.dampedSecondOrderMatrix_toBlocks₁₂`,
  `Papers.arxiv_2606_23341.dampedSecondOrderMatrix_toBlocks₂₁`,
  `Papers.arxiv_2606_23341.dampedSecondOrderMatrix_toBlocks₂₂`,
  `Papers.arxiv_2606_23341.dampedSecondOrderMatrix_mulVec`,
  `Papers.arxiv_2606_23341.isSymm_scaled_poissonTridiag`,
  `Papers.arxiv_2606_23341.posDef_scaled_poissonTridiag`,
  `Papers.arxiv_2606_23341.isSymm_scaled_neumannLaplacian1D`,
  `Papers.arxiv_2606_23341.posSemidef_scaled_neumannLaplacian1D`,
  `Papers.arxiv_2606_23341.posDef_neg_dampedSecondOrder_toBlocks₂₁_poissonTridiag`,
  `Papers.arxiv_2606_23341.posSemidef_neg_dampedSecondOrder_toBlocks₂₁_neumann`,
  `Papers.arxiv_2606_23341.posDef_neg_dampedSecondOrder_toBlocks₂₂_one`,
  `Papers.arxiv_2606_23341.periodicChainForcing`,
  `Papers.arxiv_2606_23341.periodicChainForcing_def`,
  `Papers.arxiv_2606_23341.periodicChainForcing_apply`,
  `Papers.arxiv_2606_23341.continuous_periodicChainForcing`.
- **2D discrete Dirichlet Laplacian, wave matrix, and Gaussian pulse**:
  `Papers.arxiv_2606_23341.dirichletLaplacian2D`,
  `Papers.arxiv_2606_23341.dirichletLaplacian2D_def`,
  `Papers.arxiv_2606_23341.dirichletLaplacian2D_apply`,
  `Papers.arxiv_2606_23341.isSymm_dirichletLaplacian2D`,
  `Papers.arxiv_2606_23341.posDef_neg_dirichletLaplacian2D`,
  `Papers.arxiv_2606_23341.dirichletLaplacian2D_mulVec`,
  `Papers.arxiv_2606_23341.waveFirstOrderMatrix`,
  `Papers.arxiv_2606_23341.waveFirstOrderMatrix_def`,
  `Papers.arxiv_2606_23341.waveFirstOrderMatrix_toBlocks₁₁`,
  `Papers.arxiv_2606_23341.waveFirstOrderMatrix_toBlocks₁₂`,
  `Papers.arxiv_2606_23341.waveFirstOrderMatrix_toBlocks₂₁`,
  `Papers.arxiv_2606_23341.waveFirstOrderMatrix_toBlocks₂₂`,
  `Papers.arxiv_2606_23341.waveFirstOrderMatrix_mulVec`,
  `Papers.arxiv_2606_23341.gaussianPulse2D`, `Papers.arxiv_2606_23341.gaussianPulse2D_def`,
  `Papers.arxiv_2606_23341.gaussianPulse2D_apply`,
  `Papers.arxiv_2606_23341.gaussianPulse2D_pos`,
  `Papers.arxiv_2606_23341.gaussianPulse2D_le_one`.

## Source correspondence

- `sections/numerical_examples.tex`:
  - Trapezoidal discretization of the memory integral:
    `Papers.arxiv_2606_23341.compositeTrapezoidalVec`,
    `Papers.arxiv_2606_23341.integral_pi_apply`,
    `Papers.arxiv_2606_23341.compositeTrapezoidalVec_eq_step_smul`,
    `Papers.arxiv_2606_23341.abs_integral_sub_compositeTrapezoidalVec_apply_le`,
    `Papers.arxiv_2606_23341.norm_integral_sub_compositeTrapezoidalVec_le`,
    `Papers.arxiv_2606_23341.tendsto_compositeTrapezoidalVec`.
  - Damped oscillatory system and periodic forcing:
    `Papers.arxiv_2606_23341.dampedSecondOrderMatrix`,
    `Papers.arxiv_2606_23341.posDef_neg_dampedSecondOrder_toBlocks₂₁_poissonTridiag`,
    `Papers.arxiv_2606_23341.posSemidef_neg_dampedSecondOrder_toBlocks₂₁_neumann`,
    `Papers.arxiv_2606_23341.posDef_neg_dampedSecondOrder_toBlocks₂₂_one`,
    `Papers.arxiv_2606_23341.periodicChainForcing`,
    `Papers.arxiv_2606_23341.continuous_periodicChainForcing`.
  - 2D damped wave equation, five-point Dirichlet Laplacian, and Gaussian initial pulse:
    `Papers.arxiv_2606_23341.dirichletLaplacian2D`,
    `Papers.arxiv_2606_23341.isSymm_dirichletLaplacian2D`,
    `Papers.arxiv_2606_23341.posDef_neg_dirichletLaplacian2D`,
    `Papers.arxiv_2606_23341.dirichletLaplacian2D_mulVec`,
    `Papers.arxiv_2606_23341.waveFirstOrderMatrix`,
    `Papers.arxiv_2606_23341.waveFirstOrderMatrix_mulVec`,
    `Papers.arxiv_2606_23341.gaussianPulse2D`, `Papers.arxiv_2606_23341.gaussianPulse2D_pos`,
    `Papers.arxiv_2606_23341.gaussianPulse2D_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_23341

open Filter MeasureTheory Set
open scoped Kronecker Matrix Topology

/-! ### 1. Vector-Valued Composite Trapezoidal Quadrature -/

section VectorTrapezoidal

/-- The `n`-panel uniform composite trapezoidal quadrature rule applied coordinatewise to a
vector-valued function `f : ℝ → (Fin m → ℝ)` on `[a, b]`. -/
noncomputable def compositeTrapezoidalVec {m : ℕ} (f : ℝ → (Fin m → ℝ)) (a b : ℝ) (n : ℕ) :
    Fin m → ℝ :=
  fun i ↦ intervalIntegral.compositeTrapezoidal (fun t ↦ f t i) a b n

/-- Definitional expansion of `Papers.arxiv_2606_23341.compositeTrapezoidalVec`. -/
theorem compositeTrapezoidalVec_def {m : ℕ} (f : ℝ → (Fin m → ℝ)) (a b : ℝ) (n : ℕ) :
    compositeTrapezoidalVec f a b n =
      fun i ↦ intervalIntegral.compositeTrapezoidal (fun t ↦ f t i) a b n :=
  rfl

/-- Coordinate evaluation formula for `Papers.arxiv_2606_23341.compositeTrapezoidalVec`. -/
@[simp, grind =]
theorem compositeTrapezoidalVec_apply {m : ℕ} (f : ℝ → (Fin m → ℝ)) (a b : ℝ) (n : ℕ)
    (i : Fin m) :
    compositeTrapezoidalVec f a b n i =
      intervalIntegral.compositeTrapezoidal (fun t ↦ f t i) a b n :=
  rfl

/-- Coordinate projection commutes with Bochner interval integration for any `IntervalIntegrable`
function `f : ℝ → (Fin m → ℝ)`. -/
theorem integral_pi_apply {m : ℕ} {f : ℝ → (Fin m → ℝ)} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (i : Fin m) :
    (∫ t in a..b, f t) i = ∫ t in a..b, f t i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).intervalIntegral_comp_comm
    hf).symm

/-- Endpoint-and-interior vector form of `Papers.arxiv_2606_23341.compositeTrapezoidalVec` for
`1 ≤ n`:
`compositeTrapezoidalVec f a b n =`
`  (h / 2) • (f a + f b) + h • ∑ k ∈ Finset.Ico 1 n, f (trapezoidalNode a b n k)`
where `h = intervalIntegral.trapezoidalStep a b n`. -/
theorem compositeTrapezoidalVec_eq_step_smul {m : ℕ} (f : ℝ → (Fin m → ℝ)) (a b : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    compositeTrapezoidalVec f a b n =
      (intervalIntegral.trapezoidalStep a b n / 2) • (f a + f b) +
        intervalIntegral.trapezoidalStep a b n •
          ∑ k ∈ Finset.Ico 1 n, f (intervalIntegral.trapezoidalNode a b n k) := by
  ext i
  rw [compositeTrapezoidalVec_apply,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico _ a b (by omega)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  ring

/-- Coordinatewise `O(h^2)` error bound for `Papers.arxiv_2606_23341.compositeTrapezoidalVec` when
`a ≤ b`, `0 < n`, `f` has first derivative `f'` and second derivative `f''` on `Icc a b`, `f''` is
interval-integrable on `a..b`, and `‖f'' t‖ ≤ M` on `Icc a b`. -/
theorem abs_integral_sub_compositeTrapezoidalVec_apply_le {m : ℕ}
    {f f' f'' : ℝ → (Fin m → ℝ)} {a b M : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : 0 < n)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ t ∈ Icc a b, ‖f'' t‖ ≤ M) (i : Fin m) :
    |((∫ t in a..b, f t) - compositeTrapezoidalVec f a b n) i| ≤
      M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by
  have hf_cont : ContinuousOn f (Icc a b) := fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hf_int : IntervalIntegrable f volume a b := hf_cont.intervalIntegrable_of_Icc hab
  let L : (Fin m → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i
  have hfi : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ f s i) (f' t i) t :=
    fun t ht ↦ L.hasFDerivAt.comp_hasDerivAt t (hf t ht)
  have hf'i : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ f' s i) (f'' t i) t :=
    fun t ht ↦ L.hasFDerivAt.comp_hasDerivAt t (hf' t ht)
  have hf''i : IntervalIntegrable (fun t ↦ f'' t i) volume a b :=
    ⟨L.integrable_comp hf''.1, L.integrable_comp hf''.2⟩
  have hMi : ∀ t ∈ Icc a b, |f'' t i| ≤ M := fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (f'' t) i).trans (hM t ht)
  rw [Pi.sub_apply, integral_pi_apply hf_int i, compositeTrapezoidalVec_apply]
  exact intervalIntegral.abs_integral_sub_compositeTrapezoidal_le hab hn hfi hf'i hf''i hMi

/-- Sup-norm `O(h^2)` error bound for `Papers.arxiv_2606_23341.compositeTrapezoidalVec` when
`a ≤ b`, `0 < n`, `f` has first derivative `f'` and second derivative `f''` on `Icc a b`, `f''` is
interval-integrable on `a..b`, and `‖f'' t‖ ≤ M` on `Icc a b`:
`‖(∫ t in a..b, f t) - compositeTrapezoidalVec f a b n‖ ≤ M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2)`.
-/
theorem norm_integral_sub_compositeTrapezoidalVec_le {m : ℕ}
    {f f' f'' : ℝ → (Fin m → ℝ)} {a b M : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : 0 < n)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a b, HasDerivAt f' (f'' t) t)
    (hf'' : IntervalIntegrable f'' volume a b)
    (hM : ∀ t ∈ Icc a b, ‖f'' t‖ ≤ M) :
    ‖(∫ t in a..b, f t) - compositeTrapezoidalVec f a b n‖ ≤
      M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (f'' a)).trans (hM a ⟨le_rfl, hab⟩)
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hr_nn : 0 ≤ M * (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) := by positivity
  refine (pi_norm_le_iff_of_nonneg hr_nn).mpr fun i ↦ ?_
  simpa only [Real.norm_eq_abs] using
    abs_integral_sub_compositeTrapezoidalVec_apply_le hab hn hf hf' hf'' hM i

private lemma tendsto_compositeTrapezoidal_continuousOn_of_le {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    Tendsto (fun n ↦ intervalIntegral.compositeTrapezoidal g a b n) atTop
      (nhds (∫ t in a..b, g t)) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  have huc : UniformContinuousOn g (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := ε / (2 * (b - a))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hn)
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hstep_lt : intervalIntegral.trapezoidalStep a b n < δ := by
    rw [intervalIntegral.trapezoidalStep_def]
    have hN_lt : (b - a) / δ < (n : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left N 1) hn))
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [div_lt_iff₀ hn_pos_real]
    rw [div_lt_iff₀ hδ_pos] at hN_lt
    linarith
  have hsub_Icc : ∀ k < n,
      Icc (intervalIntegral.trapezoidalNode a b n k)
        (intervalIntegral.trapezoidalNode a b n (k + 1)) ⊆ Icc a b := fun k hk ↦
    Icc_subset_Icc (intervalIntegral.trapezoidalNode_mem_Icc hab hn_ne hk.le).1
      (intervalIntegral.trapezoidalNode_mem_Icc hab hn_ne hk).2
  have hsplit : ∫ t in a..b, g t =
      ∑ k ∈ Finset.range n,
        ∫ t in intervalIntegral.trapezoidalNode a b n k..
          intervalIntegral.trapezoidalNode a b n (k + 1), g t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := intervalIntegral.trapezoidalNode a b n) (n := n) (f := g) fun k hk ↦
        (hg.mono (hsub_Icc k hk)).intervalIntegrable_of_Icc (μ := volume)
          (intervalIntegral.trapezoidalNode_mono hab n (Nat.le_succ k))
    rw [intervalIntegral.trapezoidalNode_zero, intervalIntegral.trapezoidalNode_self a b hn_ne] at h
    exact h.symm
  have hpanel : ∀ k ∈ Finset.range n,
      |(∫ t in intervalIntegral.trapezoidalNode a b n k..
          intervalIntegral.trapezoidalNode a b n (k + 1), g t) -
        intervalIntegral.trapezoidalRule g
          (intervalIntegral.trapezoidalNode a b n k)
          (intervalIntegral.trapezoidalNode a b n (k + 1))| ≤
        η * intervalIntegral.trapezoidalStep a b n := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    let x₀ : ℝ := intervalIntegral.trapezoidalNode a b n k
    let x₁ : ℝ := intervalIntegral.trapezoidalNode a b n (k + 1)
    have hle : x₀ ≤ x₁ := intervalIntegral.trapezoidalNode_mono hab n (Nat.le_succ k)
    have hx_sub : x₁ - x₀ = intervalIntegral.trapezoidalStep a b n :=
      intervalIntegral.trapezoidalNode_succ_sub a b n k
    have hx₀_mem : x₀ ∈ Icc a b := intervalIntegral.trapezoidalNode_mem_Icc hab hn_ne hk_lt.le
    have hx₁_mem : x₁ ∈ Icc a b := intervalIntegral.trapezoidalNode_mem_Icc hab hn_ne hk_lt
    have hconst_int : ∫ t in x₀..x₁, ((g x₀ + g x₁) / 2) =
        intervalIntegral.trapezoidalRule g x₀ x₁ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.trapezoidalRule_def]
      ring
    have hg_int : IntervalIntegrable g volume x₀ x₁ :=
      (hg.mono (hsub_Icc k hk_lt)).intervalIntegrable_of_Icc hle
    rw [← hconst_int, ← intervalIntegral.integral_sub hg_int intervalIntegrable_const]
    have hmono : |∫ t in x₀..x₁, (g t - (g x₀ + g x₁) / 2)| ≤ ∫ t in x₀..x₁, η := by
      refine (intervalIntegral.abs_integral_le_integral_abs hle).trans ?_
      refine intervalIntegral.integral_mono_on hle
        (hg_int.sub intervalIntegrable_const).abs
        intervalIntegrable_const fun t ht ↦ ?_
      have ht_mem : t ∈ Icc a b := hsub_Icc k hk_lt ht
      have hdx₀ : dist t x₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact lt_of_le_of_lt (by linarith [ht.2]) (hx_sub ▸ hstep_lt)
      have hdx₁ : dist t x₁ < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        exact lt_of_le_of_lt (by linarith [ht.1]) (hx_sub ▸ hstep_lt)
      have hgx₀ : |g t - g x₀| < η := by simpa only [Real.dist_eq] using hδ t ht_mem x₀ hx₀_mem hdx₀
      have hgx₁ : |g t - g x₁| < η := by simpa only [Real.dist_eq] using hδ t ht_mem x₁ hx₁_mem hdx₁
      have htri : |g t - (g x₀ + g x₁) / 2| ≤ (|g t - g x₀| + |g t - g x₁|) / 2 := by
        rw [show g t - (g x₀ + g x₁) / 2 = ((g t - g x₀) + (g t - g x₁)) / 2 by ring,
          abs_div, abs_two]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
      linarith
    calc |∫ t in x₀..x₁, (g t - (g x₀ + g x₁) / 2)|
        ≤ ∫ t in x₀..x₁, η := hmono
      _ = η * intervalIntegral.trapezoidalStep a b n := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hx_sub, mul_comm]
  rw [Real.dist_eq, abs_sub_comm, hsplit, intervalIntegral.compositeTrapezoidal_def,
    ← Finset.sum_sub_distrib]
  have hsum_le : |∑ k ∈ Finset.range n,
      ((∫ t in intervalIntegral.trapezoidalNode a b n k..
          intervalIntegral.trapezoidalNode a b n (k + 1), g t) -
        intervalIntegral.trapezoidalRule g
          (intervalIntegral.trapezoidalNode a b n k)
          (intervalIntegral.trapezoidalNode a b n (k + 1)))| ≤
      ε / 2 := by
    calc |∑ k ∈ Finset.range n,
          ((∫ t in intervalIntegral.trapezoidalNode a b n k..
              intervalIntegral.trapezoidalNode a b n (k + 1), g t) -
            intervalIntegral.trapezoidalRule g
              (intervalIntegral.trapezoidalNode a b n k)
              (intervalIntegral.trapezoidalNode a b n (k + 1)))|
        ≤ ∑ k ∈ Finset.range n,
            |(∫ t in intervalIntegral.trapezoidalNode a b n k..
                intervalIntegral.trapezoidalNode a b n (k + 1), g t) -
              intervalIntegral.trapezoidalRule g
                (intervalIntegral.trapezoidalNode a b n k)
                (intervalIntegral.trapezoidalNode a b n (k + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, (η * intervalIntegral.trapezoidalStep a b n) :=
          Finset.sum_le_sum hpanel
      _ = (n : ℝ) * (η * ((b - a) / (n : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            intervalIntegral.trapezoidalStep_def]
      _ = ε / 2 := by
          have hn_real_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
          have hba_ne : b - a ≠ 0 := hba_pos.ne'
          dsimp only [η]
          field_simp
  linarith

private lemma tendsto_compositeTrapezoidal_continuousOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (uIcc a b)) :
    Tendsto (fun n ↦ intervalIntegral.compositeTrapezoidal g a b n) atTop
      (nhds (∫ t in a..b, g t)) := by
  rcases le_total a b with hab | hba
  · exact tendsto_compositeTrapezoidal_continuousOn_of_le hab (uIcc_of_le hab ▸ hg)
  · have hg_ba : ContinuousOn g (Icc b a) := by
      rwa [uIcc_comm, uIcc_of_le hba] at hg
    have htend := (tendsto_compositeTrapezoidal_continuousOn_of_le hba hg_ba).neg
    rw [← intervalIntegral.integral_symm b a] at htend
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < n := hn
    rw [intervalIntegral.compositeTrapezoidal_eq_trapezoidal_integral g b a hn_pos,
      ← trapezoidal_integral_symm g hn_pos a b,
      intervalIntegral.compositeTrapezoidal_eq_trapezoidal_integral g a b hn_pos]

/-- Asymptotic convergence of `Papers.arxiv_2606_23341.compositeTrapezoidalVec` for every
continuous vector-valued function `f : ℝ → (Fin m → ℝ)` on `Set.uIcc a b`:
`Tendsto (fun n ↦ compositeTrapezoidalVec f a b n) atTop (nhds (∫ t in a..b, f t))`. -/
theorem tendsto_compositeTrapezoidalVec {m : ℕ} {f : ℝ → (Fin m → ℝ)} {a b : ℝ}
    (hf : ContinuousOn f (uIcc a b)) :
    Tendsto (fun n ↦ compositeTrapezoidalVec f a b n) atTop (nhds (∫ t in a..b, f t)) := by
  rw [tendsto_pi_nhds]
  intro i
  have hfi_cont : ContinuousOn (fun t ↦ f t i) (uIcc a b) :=
    (continuous_apply i).comp_continuousOn hf
  have hf_int : IntervalIntegrable f volume a b := hf.intervalIntegrable
  rw [integral_pi_apply hf_int i]
  exact tendsto_compositeTrapezoidal_continuousOn hfi_cont

end VectorTrapezoidal

/-! ### 2. Damped 1D Spring-Chain Matrix Operators and Periodic Forcing -/

section DampedSpringChain

/-- First-order state-space block matrix `[[0, I], [-(kScale / m) K, -(cScale / m) D]]` on
`Fin n ⊕ Fin n` for a damped second-order linear mechanical system
`m x'' + cScale D x' + kScale K x = 0`. -/
noncomputable def dampedSecondOrderMatrix {n : ℕ} (m kScale cScale : ℝ)
    (K D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-((kScale / m) • K)) (-((cScale / m) • D))

/-- Definitional expansion of `Papers.arxiv_2606_23341.dampedSecondOrderMatrix`. -/
theorem dampedSecondOrderMatrix_def {n : ℕ} (m kScale cScale : ℝ)
    (K D : Matrix (Fin n) (Fin n) ℝ) :
    dampedSecondOrderMatrix m kScale cScale K D =
      Matrix.fromBlocks 0 1 (-((kScale / m) • K)) (-((cScale / m) • D)) :=
  rfl

/-- Upper-left block of `Papers.arxiv_2606_23341.dampedSecondOrderMatrix` is `0`. -/
@[simp]
theorem dampedSecondOrderMatrix_toBlocks₁₁ {n : ℕ} (m kScale cScale : ℝ)
    (K D : Matrix (Fin n) (Fin n) ℝ) :
    (dampedSecondOrderMatrix m kScale cScale K D).toBlocks₁₁ = 0 :=
  Matrix.toBlocks_fromBlocks₁₁ _ _ _ _

/-- Upper-right block of `Papers.arxiv_2606_23341.dampedSecondOrderMatrix` is `1`. -/
@[simp]
theorem dampedSecondOrderMatrix_toBlocks₁₂ {n : ℕ} (m kScale cScale : ℝ)
    (K D : Matrix (Fin n) (Fin n) ℝ) :
    (dampedSecondOrderMatrix m kScale cScale K D).toBlocks₁₂ = 1 :=
  Matrix.toBlocks_fromBlocks₁₂ _ _ _ _

/-- Lower-left block of `Papers.arxiv_2606_23341.dampedSecondOrderMatrix` is
`-((kScale / m) • K)`. -/
@[simp]
theorem dampedSecondOrderMatrix_toBlocks₂₁ {n : ℕ} (m kScale cScale : ℝ)
    (K D : Matrix (Fin n) (Fin n) ℝ) :
    (dampedSecondOrderMatrix m kScale cScale K D).toBlocks₂₁ = -((kScale / m) • K) :=
  Matrix.toBlocks_fromBlocks₂₁ _ _ _ _

/-- Lower-right block of `Papers.arxiv_2606_23341.dampedSecondOrderMatrix` is
`-((cScale / m) • D)`. -/
@[simp]
theorem dampedSecondOrderMatrix_toBlocks₂₂ {n : ℕ} (m kScale cScale : ℝ)
    (K D : Matrix (Fin n) (Fin n) ℝ) :
    (dampedSecondOrderMatrix m kScale cScale K D).toBlocks₂₂ = -((cScale / m) • D) :=
  Matrix.toBlocks_fromBlocks₂₂ _ _ _ _

/-- Matrix-vector action of `Papers.arxiv_2606_23341.dampedSecondOrderMatrix` on a partitioned
state vector `Sum.elim u v`: `(u, v) ↦ (v, -((kScale / m) • (K *ᵥ u)) - (cScale / m) • (D *ᵥ v))`.
-/
theorem dampedSecondOrderMatrix_mulVec {n : ℕ} (m kScale cScale : ℝ)
    (K D : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    dampedSecondOrderMatrix m kScale cScale K D *ᵥ Sum.elim u v =
      Sum.elim v (-((kScale / m) • (K *ᵥ u)) - (cScale / m) • (D *ᵥ v)) := by
  rw [dampedSecondOrderMatrix_def, Matrix.fromBlocks_mulVec]
  simp [Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    sub_eq_add_neg]

/-- Any scalar multiple `α • Matrix.poissonTridiag n` of the grounded 1D spring-chain stiffness
matrix is symmetric. -/
theorem isSymm_scaled_poissonTridiag (n : ℕ) (α : ℝ) :
    (α • Matrix.poissonTridiag n).IsSymm :=
  (Matrix.isSymm_poissonTridiag n).smul α

/-- Any positive scalar multiple `α • Matrix.poissonTridiag n` (`0 < α`) of the grounded 1D
spring-chain stiffness matrix is symmetric positive definite. -/
theorem posDef_scaled_poissonTridiag (n : ℕ) {α : ℝ} (hα : 0 < α) :
    (α • Matrix.poissonTridiag n).PosDef :=
  (Matrix.posDef_poissonTridiag n).smul hα

/-- Any scalar multiple `α • Matrix.neumannLaplacian1D n` of the free 1D spring-chain stiffness
matrix is symmetric. -/
theorem isSymm_scaled_neumannLaplacian1D (n : ℕ) (α : ℝ) :
    (α • Matrix.neumannLaplacian1D n).IsSymm :=
  (Matrix.isSymm_neumannLaplacian1D n).smul α

/-- Any nonnegative scalar multiple `α • Matrix.neumannLaplacian1D n` (`0 ≤ α`) of the free 1D
spring-chain stiffness matrix is symmetric positive semidefinite. -/
theorem posSemidef_scaled_neumannLaplacian1D (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (α • Matrix.neumannLaplacian1D n).PosSemidef :=
  (Matrix.posSemidef_neumannLaplacian1D n).smul hα

/-- For `0 < m` and `0 < kScale`, the negated lower-left block of
`Papers.arxiv_2606_23341.dampedSecondOrderMatrix` with grounded spring-chain stiffness
`Matrix.poissonTridiag n` is symmetric positive definite. -/
theorem posDef_neg_dampedSecondOrder_toBlocks₂₁_poissonTridiag {n : ℕ} {m kScale : ℝ}
    (hm : 0 < m) (hk : 0 < kScale) (cScale : ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    (-(dampedSecondOrderMatrix m kScale cScale (Matrix.poissonTridiag n) D).toBlocks₂₁).PosDef := by
  rw [dampedSecondOrderMatrix_toBlocks₂₁, neg_neg]
  exact posDef_scaled_poissonTridiag n (div_pos hk hm)

/-- For `0 < m` and `0 ≤ kScale`, the negated lower-left block of
`Papers.arxiv_2606_23341.dampedSecondOrderMatrix` with free spring-chain stiffness
`Matrix.neumannLaplacian1D n` is symmetric positive semidefinite. -/
theorem posSemidef_neg_dampedSecondOrder_toBlocks₂₁_neumann {n : ℕ} {m kScale : ℝ}
    (hm : 0 < m) (hk : 0 ≤ kScale) (cScale : ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    (-(dampedSecondOrderMatrix m kScale cScale (Matrix.neumannLaplacian1D n)
      D).toBlocks₂₁).PosSemidef := by
  rw [dampedSecondOrderMatrix_toBlocks₂₁, neg_neg]
  exact posSemidef_scaled_neumannLaplacian1D n (div_nonneg hk hm.le)

/-- For `0 < m` and `0 < cScale`, the negated lower-right block of
`Papers.arxiv_2606_23341.dampedSecondOrderMatrix` with uniform viscous damping `D = 1` is
symmetric positive definite. -/
theorem posDef_neg_dampedSecondOrder_toBlocks₂₂_one {n : ℕ} {m cScale : ℝ}
    (hm : 0 < m) (hc : 0 < cScale) (kScale : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    (-(dampedSecondOrderMatrix m kScale cScale K
      (1 : Matrix (Fin n) (Fin n) ℝ)).toBlocks₂₂).PosDef := by
  rw [dampedSecondOrderMatrix_toBlocks₂₂, neg_neg]
  exact Matrix.PosDef.one.smul (div_pos hc hm)

/-- Prescribed periodic external forcing input `(0, b₂(t))` on `Fin n ⊕ Fin n`, applying
`(F₀ / m) * sin (ωf * t + φ i)` to oscillators where `forced i = true` and `0` elsewhere. -/
noncomputable def periodicChainForcing {n : ℕ} (m F₀ ωf : ℝ) (forced : Fin n → Bool)
    (φ : Fin n → ℝ) (t : ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (0 : Fin n → ℝ)
    (fun i ↦ if forced i then (F₀ / m) * Real.sin (ωf * t + φ i) else 0)

/-- Definitional expansion of `Papers.arxiv_2606_23341.periodicChainForcing`. -/
theorem periodicChainForcing_def {n : ℕ} (m F₀ ωf : ℝ) (forced : Fin n → Bool)
    (φ : Fin n → ℝ) (t : ℝ) :
    periodicChainForcing m F₀ ωf forced φ t =
      Sum.elim (0 : Fin n → ℝ)
        (fun i ↦ if forced i then (F₀ / m) * Real.sin (ωf * t + φ i) else 0) :=
  rfl

/-- Componentwise evaluation formula for `Papers.arxiv_2606_23341.periodicChainForcing`. -/
@[simp, grind =]
theorem periodicChainForcing_apply {n : ℕ} (m F₀ ωf : ℝ) (forced : Fin n → Bool)
    (φ : Fin n → ℝ) (t : ℝ) (s : Fin n ⊕ Fin n) :
    periodicChainForcing m F₀ ωf forced φ t s =
      Sum.elim (0 : Fin n → ℝ)
        (fun i ↦ if forced i then (F₀ / m) * Real.sin (ωf * t + φ i) else 0) s :=
  rfl

/-- `Papers.arxiv_2606_23341.periodicChainForcing m F₀ ωf forced φ : ℝ → (Fin n ⊕ Fin n → ℝ)` is
continuous in time `t`. -/
theorem continuous_periodicChainForcing {n : ℕ} (m F₀ ωf : ℝ) (forced : Fin n → Bool)
    (φ : Fin n → ℝ) : Continuous (periodicChainForcing m F₀ ωf forced φ) := by
  refine continuous_pi_iff.mpr fun s ↦ ?_
  rcases s with i | i
  · simpa using continuous_const
  · by_cases hi : forced i
    · simp only [periodicChainForcing_apply, Sum.elim_inr, hi, ↓reduceIte]
      exact continuous_const.mul
        (Real.continuous_sin.comp ((continuous_const.mul continuous_id).add continuous_const))
    · simp [hi, continuous_const]

end DampedSpringChain

/-! ### 3. 2D Discrete Dirichlet Laplacian and Damped Wave First-Order Matrix -/

section Wave2D

/-- Negative-definite (when `hy ≠ 0, hx ≠ 0`) 2D five-point discrete Dirichlet Laplacian on
`Fin ny × Fin nx` with mesh widths `hy` and `hx`, defined as
`-(Matrix.kroneckerSum (Matrix.dirichletLaplacian1D ny hy) (Matrix.dirichletLaplacian1D nx hx))`.
-/
noncomputable def dirichletLaplacian2D (ny nx : ℕ) (hy hx : ℝ) :
    Matrix (Fin ny × Fin nx) (Fin ny × Fin nx) ℝ :=
  -(Matrix.kroneckerSum (Matrix.dirichletLaplacian1D ny hy) (Matrix.dirichletLaplacian1D nx hx))

/-- Definitional expansion of `Papers.arxiv_2606_23341.dirichletLaplacian2D`. -/
theorem dirichletLaplacian2D_def (ny nx : ℕ) (hy hx : ℝ) :
    dirichletLaplacian2D ny nx hy hx =
      -(Matrix.kroneckerSum
        (Matrix.dirichletLaplacian1D ny hy) (Matrix.dirichletLaplacian1D nx hx)) :=
  rfl

/-- Entrywise formula for `Papers.arxiv_2606_23341.dirichletLaplacian2D`. -/
@[simp, grind =]
theorem dirichletLaplacian2D_apply (ny nx : ℕ) (hy hx : ℝ) (p q : Fin ny × Fin nx) :
    dirichletLaplacian2D ny nx hy hx p q =
      -((if p.2 = q.2 then
          (hy ^ 2)⁻¹ * (if p.1.1 = q.1.1 then (2 : ℝ)
            else if p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1 then -1 else 0)
        else 0) +
        (if p.1 = q.1 then
          (hx ^ 2)⁻¹ * (if p.2.1 = q.2.1 then (2 : ℝ)
            else if p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1 then -1 else 0)
        else 0)) := by
  simp [dirichletLaplacian2D_def, Matrix.kroneckerSum_apply, Matrix.dirichletLaplacian1D_apply,
    Matrix.poissonTridiag_apply]

/-- `Papers.arxiv_2606_23341.dirichletLaplacian2D ny nx hy hx` is symmetric. -/
theorem isSymm_dirichletLaplacian2D (ny nx : ℕ) (hy hx : ℝ) :
    (dirichletLaplacian2D ny nx hy hx).IsSymm := by
  rw [dirichletLaplacian2D_def]
  exact ((Matrix.isSymm_dirichletLaplacian1D ny hy).kroneckerSum
    (Matrix.isSymm_dirichletLaplacian1D nx hx)).neg

/-- `-Papers.arxiv_2606_23341.dirichletLaplacian2D ny nx hy hx` is symmetric positive definite
whenever `hy ≠ 0` and `hx ≠ 0`. -/
theorem posDef_neg_dirichletLaplacian2D (ny nx : ℕ) {hy hx : ℝ} (hhy : hy ≠ 0) (hhx : hx ≠ 0) :
    (-dirichletLaplacian2D ny nx hy hx).PosDef := by
  rw [dirichletLaplacian2D_def, neg_neg, Matrix.kroneckerSum_def]
  have hy_pd :
      ((Matrix.dirichletLaplacian1D ny hy) ⊗ₖ (1 : Matrix (Fin nx) (Fin nx) ℝ)).PosDef := by
    rw [← Matrix.submatrix_prodComm_kronecker (1 : Matrix (Fin nx) (Fin nx) ℝ)
      (Matrix.dirichletLaplacian1D ny hy)]
    exact (Matrix.PosDef.one_kronecker (Matrix.posDef_dirichletLaplacian1D ny hhy)).submatrix
      (Equiv.prodComm (Fin ny) (Fin nx)).injective
  have hx_pd :
      ((1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ (Matrix.dirichletLaplacian1D nx hx)).PosDef :=
    Matrix.PosDef.one_kronecker (Matrix.posDef_dirichletLaplacian1D nx hhx)
  exact hy_pd.add hx_pd

private lemma poissonTridiag_mulVec (m : ℕ) (v : Fin m → ℝ) (i : Fin m) :
    (Matrix.poissonTridiag m *ᵥ v) i =
      2 * v i - (if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0) -
        (if h : i.1 + 1 < m then v ⟨i.1 + 1, h⟩ else 0) := by
  have hpt : ∀ j : Fin m, Matrix.poissonTridiag m i j * v j =
      (if i.1 = j.1 then 2 * v j else 0) - (if j.1 + 1 = i.1 then v j else 0) -
        (if i.1 + 1 = j.1 then v j else 0) := fun j ↦ by
    simp only [Matrix.poissonTridiag_apply]
    split_ifs <;> try omega
    all_goals ring
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [hpt, Finset.sum_sub_distrib]
  have h0 : (∑ j : Fin m, if i.1 = j.1 then 2 * v j else 0) = 2 * v i := by
    have heq : ∀ j : Fin m, (if i.1 = j.1 then 2 * v j else 0) =
        if j = i then 2 * v j else 0 := fun j ↦ by
      simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 : (∑ j : Fin m, if j.1 + 1 = i.1 then v j else 0) =
      if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := by
    split_ifs with h
    · have heq : ∀ j : Fin m, (if j.1 + 1 = i.1 then v j else 0) =
          if j = ⟨i.1 - 1, by omega⟩ then v j else 0 := fun j ↦ by
        simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> [omega; rfl]
  have h2 : (∑ j : Fin m, if i.1 + 1 = j.1 then v j else 0) =
      if h : i.1 + 1 < m then v ⟨i.1 + 1, h⟩ else 0 := by
    split_ifs with h
    · have heq : ∀ j : Fin m, (if i.1 + 1 = j.1 then v j else 0) =
          if j = ⟨i.1 + 1, h⟩ then v j else 0 := fun j ↦ by
        simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
      simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · exact Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> [omega; rfl]
  rw [h0, h1, h2]

private lemma kroneckerSum_mulVec_apply {ny nx : ℕ} (A : Matrix (Fin ny) (Fin ny) ℝ)
    (B : Matrix (Fin nx) (Fin nx) ℝ) (u : Fin ny × Fin nx → ℝ) (iy : Fin ny) (ix : Fin nx) :
    (Matrix.kroneckerSum A B *ᵥ u) (iy, ix) =
      (A *ᵥ fun jy ↦ u (jy, ix)) iy + (B *ᵥ fun jx ↦ u (iy, jx)) ix := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerSum_apply,
    add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun jy _ ↦ ?_
    have hpt : ∀ jx : Fin nx, (if ix = jx then A iy jy else 0) * u (jy, jx) =
        if jx = ix then A iy jy * u (jy, jx) else 0 := fun jx ↦ by
      by_cases h : jx = ix
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jx _ ↦ ?_
    have hpt : ∀ jy : Fin ny, (if iy = jy then B ix jx else 0) * u (jy, jx) =
        if jy = iy then B ix jx * u (jy, jx) else 0 := fun jy ↦ by
      by_cases h : jy = iy
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Five-point central-difference stencil action of `Papers.arxiv_2606_23341.dirichletLaplacian2D`
with homogeneous Dirichlet boundary values (`0` outside `Fin ny × Fin nx`):
`(L *ᵥ u) (iy, ix) = (u_{iy-1,ix} - 2 u_{iy,ix} + u_{iy+1,ix}) / hy² +`
`  (u_{iy,ix-1} - 2 u_{iy,ix} + u_{iy,ix+1}) / hx²`.
-/
theorem dirichletLaplacian2D_mulVec (ny nx : ℕ) (hy hx : ℝ)
    (u : Fin ny × Fin nx → ℝ) (iy : Fin ny) (ix : Fin nx) :
    (dirichletLaplacian2D ny nx hy hx *ᵥ u) (iy, ix) =
      ((if h : 0 < iy.1 then u (⟨iy.1 - 1, by omega⟩, ix) else 0) - 2 * u (iy, ix) +
        (if h : iy.1 + 1 < ny then u (⟨iy.1 + 1, h⟩, ix) else 0)) / hy ^ 2 +
      ((if h : 0 < ix.1 then u (iy, ⟨ix.1 - 1, by omega⟩) else 0) - 2 * u (iy, ix) +
        (if h : ix.1 + 1 < nx then u (iy, ⟨ix.1 + 1, h⟩) else 0)) / hx ^ 2 := by
  rw [dirichletLaplacian2D_def, Matrix.neg_mulVec, Pi.neg_apply, kroneckerSum_mulVec_apply,
    Matrix.dirichletLaplacian1D_def, Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    poissonTridiag_mulVec ny _ iy, poissonTridiag_mulVec nx _ ix]
  ring

/-- First-order state-space matrix `[[0, I], [c² L, -γ I]]` on
`(Fin ny × Fin nx) ⊕ (Fin ny × Fin nx)` for the damped 2D wave equation
`u_tt + γ u_t = c² L u`. -/
noncomputable def waveFirstOrderMatrix (ny nx : ℕ) (hy hx c γ : ℝ) :
    Matrix ((Fin ny × Fin nx) ⊕ (Fin ny × Fin nx))
      ((Fin ny × Fin nx) ⊕ (Fin ny × Fin nx)) ℝ :=
  Matrix.fromBlocks 0 1 (c ^ 2 • dirichletLaplacian2D ny nx hy hx) (-(γ • 1))

/-- Definitional expansion of `Papers.arxiv_2606_23341.waveFirstOrderMatrix`. -/
theorem waveFirstOrderMatrix_def (ny nx : ℕ) (hy hx c γ : ℝ) :
    waveFirstOrderMatrix ny nx hy hx c γ =
      Matrix.fromBlocks 0 1 (c ^ 2 • dirichletLaplacian2D ny nx hy hx) (-(γ • 1)) :=
  rfl

/-- Upper-left block of `Papers.arxiv_2606_23341.waveFirstOrderMatrix` is `0`. -/
@[simp]
theorem waveFirstOrderMatrix_toBlocks₁₁ (ny nx : ℕ) (hy hx c γ : ℝ) :
    (waveFirstOrderMatrix ny nx hy hx c γ).toBlocks₁₁ = 0 :=
  Matrix.toBlocks_fromBlocks₁₁ _ _ _ _

/-- Upper-right block of `Papers.arxiv_2606_23341.waveFirstOrderMatrix` is `1`. -/
@[simp]
theorem waveFirstOrderMatrix_toBlocks₁₂ (ny nx : ℕ) (hy hx c γ : ℝ) :
    (waveFirstOrderMatrix ny nx hy hx c γ).toBlocks₁₂ = 1 :=
  Matrix.toBlocks_fromBlocks₁₂ _ _ _ _

/-- Lower-left block of `Papers.arxiv_2606_23341.waveFirstOrderMatrix` is
`c ^ 2 • dirichletLaplacian2D ny nx hy hx`. -/
@[simp]
theorem waveFirstOrderMatrix_toBlocks₂₁ (ny nx : ℕ) (hy hx c γ : ℝ) :
    (waveFirstOrderMatrix ny nx hy hx c γ).toBlocks₂₁ =
      c ^ 2 • dirichletLaplacian2D ny nx hy hx :=
  Matrix.toBlocks_fromBlocks₂₁ _ _ _ _

/-- Lower-right block of `Papers.arxiv_2606_23341.waveFirstOrderMatrix` is `-(γ • 1)`. -/
@[simp]
theorem waveFirstOrderMatrix_toBlocks₂₂ (ny nx : ℕ) (hy hx c γ : ℝ) :
    (waveFirstOrderMatrix ny nx hy hx c γ).toBlocks₂₂ = -(γ • 1) :=
  Matrix.toBlocks_fromBlocks₂₂ _ _ _ _

/-- Matrix-vector action of `Papers.arxiv_2606_23341.waveFirstOrderMatrix` on a partitioned wave
state `Sum.elim u v`: `(u, v) ↦ (v, c² (L *ᵥ u) - γ • v)`. -/
theorem waveFirstOrderMatrix_mulVec (ny nx : ℕ) (hy hx c γ : ℝ)
    (u v : Fin ny × Fin nx → ℝ) :
    waveFirstOrderMatrix ny nx hy hx c γ *ᵥ Sum.elim u v =
      Sum.elim v (c ^ 2 • (dirichletLaplacian2D ny nx hy hx *ᵥ u) - γ • v) := by
  rw [waveFirstOrderMatrix_def, Matrix.fromBlocks_mulVec]
  simp [Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    sub_eq_add_neg]

/-- Centered Gaussian initial displacement `exp (-100 * ((x - 0.5)² + (y - 0.5)²))` evaluated on
the tensor-product grid `ygrid × xgrid`. -/
noncomputable def gaussianPulse2D {ny nx : ℕ} (xgrid : Fin nx → ℝ) (ygrid : Fin ny → ℝ) :
    Fin ny × Fin nx → ℝ :=
  fun p ↦ Real.exp (-100 * ((xgrid p.2 - 0.5) ^ 2 + (ygrid p.1 - 0.5) ^ 2))

/-- Definitional expansion of `Papers.arxiv_2606_23341.gaussianPulse2D`. -/
theorem gaussianPulse2D_def {ny nx : ℕ} (xgrid : Fin nx → ℝ) (ygrid : Fin ny → ℝ) :
    gaussianPulse2D xgrid ygrid =
      fun p ↦ Real.exp (-100 * ((xgrid p.2 - 0.5) ^ 2 + (ygrid p.1 - 0.5) ^ 2)) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2606_23341.gaussianPulse2D`. -/
@[simp, grind =]
theorem gaussianPulse2D_apply {ny nx : ℕ} (xgrid : Fin nx → ℝ) (ygrid : Fin ny → ℝ)
    (p : Fin ny × Fin nx) :
    gaussianPulse2D xgrid ygrid p =
      Real.exp (-100 * ((xgrid p.2 - 0.5) ^ 2 + (ygrid p.1 - 0.5) ^ 2)) :=
  rfl

/-- Every entry of `Papers.arxiv_2606_23341.gaussianPulse2D` is strictly positive. -/
theorem gaussianPulse2D_pos {ny nx : ℕ} (xgrid : Fin nx → ℝ) (ygrid : Fin ny → ℝ)
    (p : Fin ny × Fin nx) : 0 < gaussianPulse2D xgrid ygrid p :=
  Real.exp_pos _

/-- Every entry of `Papers.arxiv_2606_23341.gaussianPulse2D` is at most `1`. -/
theorem gaussianPulse2D_le_one {ny nx : ℕ} (xgrid : Fin nx → ℝ) (ygrid : Fin ny → ℝ)
    (p : Fin ny × Fin nx) : gaussianPulse2D xgrid ygrid p ≤ 1 := by
  rw [gaussianPulse2D_apply, Real.exp_le_one_iff]
  have hsq : 0 ≤ (xgrid p.2 - 0.5) ^ 2 + (ygrid p.1 - 0.5) ^ 2 := by positivity
  linarith

end Wave2D

end Papers.arxiv_2606_23341
