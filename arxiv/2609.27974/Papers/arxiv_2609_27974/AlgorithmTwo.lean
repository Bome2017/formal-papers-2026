module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Zakaria Mazgouri, Michel
   Théra, "Splitting Algorithms Using Pairs Monotonicity to Solve the Sum of Two Non-monotone
   Operators Problem", arXiv:2609.27974, https://arxiv.org/abs/2609.27974. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.Basic
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.CompactRContinuity
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.RContinuity
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.Resolvent
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.WeakConvergence

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Generalized Tseng Forward–Backward–Forward Splitting Algorithm (Algorithm 2)

This module formalizes Algorithm 2, Theorem 4, and Remark 3.5(b) from Section 3 of
*Splitting Algorithms Using Pairs Monotonicity to Solve the Sum of Two Non-monotone Operators
Problem* (`arXiv:2609.27974`, `Sum_LMT_2026.tex`, lines 740–983):

- **Algorithm 2 and well-posedness under Assumption 3**:
  `MonotoneOperator.IsAlgTwoSeq` and `MonotoneOperator.exists_isAlgTwoSeq` for a linear map
  `v : H →ₗ[ℝ] H` satisfying `ran A ⊆ ran v ⊆ ran (γ B + v)`.
- **Theorem 4(i) (Vanishing transformed residual)**:
  `MonotoneOperator.algTwo_tendsto_sub_v_zero`, establishing `‖v (y k) - v (x k)‖ → 0` and
  monotone convergence of `‖v (x k) - v x_star‖` for `x_star ∈ zer(A + B)` when `0 < γ < 1 / L`.
- **Theorem 4(ii), part 1 (Sequential weak cluster points in `S`)**:
  `MonotoneOperator.algTwo_mem_zeroSet_of_tendsto_subseq_toWeakSpace`, proving that every
  *sequential* weak cluster point of `(y k)` belongs to `zer(A + B)` when `A + B` is sequentially
  weak-to-strong closed (see `README.md#formalization-notes` / `Errata.lean` for the counterexample
  showing that an
  unbounded `(y k)` can admit a non-sequential topological weak cluster point outside `S`).
- **Theorem 4(ii), part 2 (Weak convergence when `v⁻¹` is Lipschitz)**:
  `MonotoneOperator.algTwo_tendsto_toWeakSpace`, proving that if `v⁻¹ : ran v → H` is Lipschitz
  continuous (`‖u₁ - u₂‖ ≤ L_inv * ‖v u₁ - v u₂‖`), then `(x k)` converges weakly to a point of
  `zer(A + B)` without assuming continuity of `v`.
- **Theorem 4(iii) (Convergence to `S` under `R`-continuity)**:
  `MonotoneOperator.algTwo_tendsto_infDist_zero`, proving `Metric.infDist (y k) (zer (A + B)) → 0`
  whenever `(A + B)⁻¹` is $R$-continuous at `0`.
- **Remark 3.5(b) (Alternative splitting decomposition invariance)**:
  `MonotoneOperator.zeroSet_opAdd_eq_of_opAdd_eq`.

## Source correspondence

- `Sum_LMT_2026.tex`:
  - Assumption 3 & Algorithm 2 (`y_k ∈ (γ B + v)⁻¹(v(x_k) - γ A(x_k))`,
    `x_{k+1} ∈ y_k + γ v⁻¹(A(x_k) - A(y_k))`): `IsAlgTwoSeq`, `exists_isAlgTwoSeq`
  -  (Theorem 4):
    - Part (i): `algTwo_tendsto_sub_v_zero`
    - Part (ii), first claim (repaired for sequential weak cluster points):
      `algTwo_mem_zeroSet_of_tendsto_subseq_toWeakSpace`
    - Part (ii), second claim (weak convergence of `(x_k)`): `algTwo_tendsto_toWeakSpace`
    - Part (iii): `algTwo_tendsto_infDist_zero`
  -  (Remark 3.5(b)): `zeroSet_opAdd_eq_of_opAdd_eq`

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for:
1. Theorem 4(ii) first assertion (line 771): non-sequential topological weak cluster points of
   `(y k)` need not belong to `S`; repaired in
   `algTwo_mem_zeroSet_of_tendsto_subseq_toWeakSpace` using sequential weak convergence along a
   subsequence.
2. Theorem 4(ii) proof step (lines 923–926): convergence of `(‖v(x_{k+1}) - v(x^*)‖)` and
   Lipschitz continuity of `v⁻¹` do not imply convergence of `(‖x_{k+1} - x^*‖)`;
   `algTwo_tendsto_toWeakSpace` avoids this step by establishing Fejér-like monotonicity of
   `(v (x k))` toward every sequential weak cluster point of `(v (x k))` and transferring weak
   convergence via a bounded linear left inverse `W` of `v`.
3. Remark 3.5(a) (lines 965–966): existence of a single-valued Lipschitz selection `ṽ⁻¹` does not
   imply weak convergence of `(x k)`.
-/

@[expose] public section

open Bornology Filter Set Topology
open PaperLib.MonotoneOperator
open scoped InnerProductSpace

namespace MonotoneOperator

section AlgorithmTwoDef

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Sequences `x, y : ℕ → H` satisfy the generalized Tseng forward–backward–forward splitting
recurrence for `(A, B, v, γ)` (with linear `v : H →ₗ[ℝ] H`) if for every `k : ℕ`,
`y k ∈ (γ B + v)⁻¹ (v (x k) - γ • A (x k))` and `x (k + 1) = y k + γ • w` for some
`w ∈ v⁻¹ (A (x k) - A (y k))`. -/
def IsAlgTwoSeq (A : H → H) (v : H →ₗ[ℝ] H) (B : H → Set H) (γ : ℝ)
    (x y : ℕ → H) : Prop :=
  ∀ k : ℕ,
    y k ∈ opInv (opAdd (opSmul γ B) (ofFun v)) (v (x k) - γ • A (x k)) ∧
      ∃ w : H, v w = A (x k) - A (y k) ∧ x (k + 1) = y k + γ • w

/-- Definitional unfolding of `MonotoneOperator.IsAlgTwoSeq`. -/
theorem isAlgTwoSeq_def (A : H → H) (v : H →ₗ[ℝ] H) (B : H → Set H) (γ : ℝ)
    (x y : ℕ → H) :
    IsAlgTwoSeq A v B γ x y =
      (∀ k : ℕ,
        y k ∈ opInv (opAdd (opSmul γ B) (ofFun v)) (v (x k) - γ • A (x k)) ∧
          ∃ w : H, v w = A (x k) - A (y k) ∧ x (k + 1) = y k + γ • w) :=
  rfl

/-- Characterization of `MonotoneOperator.IsAlgTwoSeq`. -/
@[simp, grind =]
theorem isAlgTwoSeq_iff {A : H → H} {v : H →ₗ[ℝ] H} {B : H → Set H} {γ : ℝ}
    {x y : ℕ → H} :
    IsAlgTwoSeq A v B γ x y ↔
      ∀ k : ℕ,
        (∃ b ∈ B (y k), γ • b + v (y k) = v (x k) - γ • A (x k)) ∧
          ∃ w : H, v w = A (x k) - A (y k) ∧ x (k + 1) = y k + γ • w := by
  simp only [isAlgTwoSeq_def, mem_opInv_iff, mem_opAdd_iff, mem_opSmul_iff, mem_ofFun_iff]
  refine forall_congr' fun k ↦ and_congr_left' ?_
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, _, rfl, hsum⟩
    exact ⟨b, hb, hsum⟩
  · rintro ⟨b, hb, hsum⟩
    exact ⟨γ • b, ⟨b, hb, rfl⟩, v (y k), rfl, hsum⟩

/-- Existence of generalized Tseng splitting sequences `(x, y)` (`IsAlgTwoSeq`) from any initial
point `x₀ : H` for linear `v : H →ₗ[ℝ] H` satisfying `ran A ⊆ ran v ⊆ ran (γ B + v)`. -/
theorem exists_isAlgTwoSeq {A : H → H} {v : H →ₗ[ℝ] H} {B : H → Set H} {γ : ℝ}
    (hA_ran : Set.range A ⊆ Set.range v)
    (hB_ran : Set.range v ⊆ operatorRange (opAdd (opSmul γ B) (ofFun v))) (x₀ : H) :
    ∃ x y : ℕ → H, x 0 = x₀ ∧ IsAlgTwoSeq A v B γ x y := by
  classical
  have hstep : ∀ u : H,
      ∃ y' : H, ∃ w : H,
        y' ∈ opInv (opAdd (opSmul γ B) (ofFun v)) (v u - γ • A u) ∧ v w = A u - A y' := by
    intro u
    obtain ⟨z, hz⟩ := hA_ran (mem_range_self u)
    have hvu : v u - γ • A u ∈ Set.range v :=
      ⟨u - γ • z, by rw [map_sub, map_smul, hz]⟩
    obtain ⟨y', hy'⟩ := mem_operatorRange_iff.mp (hB_ran hvu)
    obtain ⟨z₁, hz₁⟩ := hA_ran (mem_range_self u)
    obtain ⟨z₂, hz₂⟩ := hA_ran (mem_range_self y')
    refine ⟨y', z₁ - z₂, mem_opInv_iff.mpr hy', ?_⟩
    rw [map_sub, hz₁, hz₂]
  choose stepY stepW hstepY hstepW using hstep
  let x : ℕ → H := Nat.rec x₀ (fun _ cur ↦ stepY cur + γ • stepW cur)
  let y : ℕ → H := fun k ↦ stepY (x k)
  exact ⟨x, y, rfl, fun k ↦ ⟨hstepY (x k), stepW (x k), hstepW (x k), rfl⟩⟩

end AlgorithmTwoDef

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def algTwoResidual (A : H → H) (v : H →ₗ[ℝ] H) (γ : ℝ)
    (x y : ℕ → H) (k : ℕ) : H :=
  γ⁻¹ • (v (y k) - v (x k)) + (A (x k) - A (y k))

private lemma neg_algTwoResidual_mem {A : H → H} {v : H →ₗ[ℝ] H} {B : H → Set H} {γ : ℝ}
    (hγ : γ ≠ 0) {x y : ℕ → H} (hseq : IsAlgTwoSeq A v B γ x y) (k : ℕ) :
    -algTwoResidual A v γ x y k ∈ opAdd (ofFun A) B (y k) := by
  obtain ⟨⟨b, hb, hsum⟩, -⟩ := isAlgTwoSeq_iff.mp hseq k
  have hgb : γ • b = v (x k) - v (y k) - γ • A (x k) := by
    rw [eq_sub_of_add_eq hsum]
    abel
  have hb_eq : b = -(γ⁻¹ • (v (y k) - v (x k)) + A (x k)) := by
    calc b = γ⁻¹ • (γ • b) := (inv_smul_smul₀ hγ b).symm
      _ = γ⁻¹ • (v (x k) - v (y k) - γ • A (x k)) := by rw [hgb]
      _ = -(γ⁻¹ • (v (y k) - v (x k)) + A (x k)) := by
        rw [smul_sub, inv_smul_smul₀ hγ, show v (x k) - v (y k) = -(v (y k) - v (x k)) by abel,
          smul_neg]
        abel
  refine mem_opAdd_iff.mpr ⟨A (y k), mem_ofFun_iff.mpr rfl, b, hb, ?_⟩
  rw [hb_eq, algTwoResidual]
  abel

private lemma algTwo_v_succ_eq {A : H → H} {v : H →ₗ[ℝ] H} {B : H → Set H} {γ : ℝ}
    {x y : ℕ → H} (hseq : IsAlgTwoSeq A v B γ x y) (k : ℕ) :
    v (x (k + 1)) = v (y k) + γ • (A (x k) - A (y k)) := by
  obtain ⟨-, w, hw, hx_eq⟩ := isAlgTwoSeq_iff.mp hseq k
  rw [hx_eq, map_add, map_smul, hw]

private lemma algTwo_v_norm_sq_descent_of_inner_nonpos
    {A : H → H} {v : H →ₗ[ℝ] H} {B : H → Set H} {L γ : ℝ}
    (hγ_pos : 0 < γ) (hA_lip : IsPairLipschitz L A v)
    {x y : ℕ → H} (hseq : IsAlgTwoSeq A v B γ x y)
    {z : H} {k : ℕ} (hinner : ⟪algTwoResidual A v γ x y k, v (y k) - z⟫_ℝ ≤ 0) :
    ‖v (x (k + 1)) - z‖ ^ 2 ≤
      ‖v (x k) - z‖ ^ 2 - (1 - γ ^ 2 * L ^ 2) * ‖v (x k) - v (y k)‖ ^ 2 := by
  have hv_succ := algTwo_v_succ_eq hseq k
  have hres_eq : γ • algTwoResidual A v γ x y k = v (x (k + 1)) - v (x k) := by
    rw [algTwoResidual, smul_add, smul_inv_smul₀ hγ_pos.ne', hv_succ]
    abel
  have hinner_diff : ⟪v (x (k + 1)) - v (x k), v (y k) - z⟫_ℝ ≤ 0 := by
    rw [← hres_eq, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hγ_pos.le hinner
  have hid :
      ‖v (x (k + 1)) - z‖ ^ 2 - ‖v (x k) - z‖ ^ 2 =
        2 * ⟪v (x (k + 1)) - v (x k), v (y k) - z⟫_ℝ +
          ‖v (x (k + 1)) - v (y k)‖ ^ 2 - ‖v (x k) - v (y k)‖ ^ 2 := by
    have h1 : ‖v (x (k + 1)) - z‖ ^ 2 =
        ‖v (x (k + 1)) - v (y k)‖ ^ 2 +
          2 * ⟪v (x (k + 1)) - v (y k), v (y k) - z⟫_ℝ + ‖v (y k) - z‖ ^ 2 := by
      rw [show v (x (k + 1)) - z = (v (x (k + 1)) - v (y k)) + (v (y k) - z) by abel,
        norm_add_sq_real]
    have h2 : ‖v (x k) - z‖ ^ 2 =
        ‖v (x k) - v (y k)‖ ^ 2 +
          2 * ⟪v (x k) - v (y k), v (y k) - z⟫_ℝ + ‖v (y k) - z‖ ^ 2 := by
      rw [show v (x k) - z = (v (x k) - v (y k)) + (v (y k) - z) by abel, norm_add_sq_real]
    have h3 :
        ⟪v (x (k + 1)) - v (y k), v (y k) - z⟫_ℝ - ⟪v (x k) - v (y k), v (y k) - z⟫_ℝ =
          ⟪v (x (k + 1)) - v (x k), v (y k) - z⟫_ℝ := by
      rw [← inner_sub_left]
      congr 1
      abel
    linarith
  have hv_diff : v (x (k + 1)) - v (y k) = γ • (A (x k) - A (y k)) := by
    rw [hv_succ]
    abel
  have hnorm_diff :
      ‖v (x (k + 1)) - v (y k)‖ ^ 2 ≤ γ ^ 2 * L ^ 2 * ‖v (x k) - v (y k)‖ ^ 2 := by
    rw [hv_diff, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
    have hsq : ‖A (x k) - A (y k)‖ ^ 2 ≤ L ^ 2 * ‖v (x k) - v (y k)‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hA_lip (x k) (y k)) 2
      rwa [mul_pow] at h1
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg γ)]
  linarith

private lemma algTwo_inner_residual_zeroSet_nonpos
    {A : H → H} {v : H →ₗ[ℝ] H} {B : H → Set H} {γ : ℝ}
    (hγ_pos : 0 < γ) (hA_mono : IsPairMonotone A v)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    {x y : ℕ → H} (hseq : IsAlgTwoSeq A v B γ x y)
    {x_star : H} (hx_star : x_star ∈ zeroSet (opAdd (ofFun A) B)) (k : ℕ) :
    ⟪algTwoResidual A v γ x y k, v (y k) - v x_star⟫_ℝ ≤ 0 := by
  have hy_mem := neg_algTwoResidual_mem hγ_pos.ne' hseq k
  simp only [mem_opAdd_iff, mem_ofFun_iff] at hy_mem
  rcases hy_mem with ⟨_, rfl, byk, hbyk, hsum_y⟩
  have hstar_mem := hx_star
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff] at hstar_mem
  rcases hstar_mem with ⟨_, rfl, b_star, hb_star, hsum_star⟩
  have hB : 0 ≤ ⟪byk - b_star, v (y k) - v x_star⟫_ℝ :=
    isSetPairMonotone_ofFun_right_iff.mp hB_mono hbyk hb_star
  have hA : 0 ≤ ⟪A (y k) - A x_star, v (y k) - v x_star⟫_ℝ := hA_mono (y k) x_star
  have hAB : 0 ≤ ⟪(A (y k) + byk) - (A x_star + b_star), v (y k) - v x_star⟫_ℝ := by
    rw [show (A (y k) + byk) - (A x_star + b_star) = (A (y k) - A x_star) + (byk - b_star) by abel,
      inner_add_left]
    exact add_nonneg hA hB
  rw [hsum_y, hsum_star, sub_zero, inner_neg_left, neg_nonneg] at hAB
  exact hAB

private lemma algTwo_v_norm_sq_descent
    {A : H → H} {v : H →ₗ[ℝ] H} {B : H → Set H} {L γ : ℝ}
    (hγ_pos : 0 < γ) (hA_mono : IsPairMonotone A v)
    (hB_mono : IsSetPairMonotone B (ofFun v)) (hA_lip : IsPairLipschitz L A v)
    {x y : ℕ → H} (hseq : IsAlgTwoSeq A v B γ x y)
    {x_star : H} (hx_star : x_star ∈ zeroSet (opAdd (ofFun A) B)) (k : ℕ) :
    ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤
      ‖v (x k) - v x_star‖ ^ 2 - (1 - γ ^ 2 * L ^ 2) * ‖v (x k) - v (y k)‖ ^ 2 :=
  algTwo_v_norm_sq_descent_of_inner_nonpos hγ_pos hA_lip hseq
    (algTwo_inner_residual_zeroSet_nonpos hγ_pos hA_mono hB_mono hseq hx_star k)

private lemma algTwo_residual_tendsto_zero
    {A : H → H} {v : H →ₗ[ℝ] H} {L : ℝ} (γ : ℝ)
    (hA_lip : IsPairLipschitz L A v)
    {x y : ℕ → H} (hv_diff : Tendsto (fun k ↦ ‖v (y k) - v (x k)‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ algTwoResidual A v γ x y k) atTop (𝓝 0) := by
  have hv_zero : Tendsto (fun k ↦ v (y k) - v (x k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hv_diff
  have h1 : Tendsto (fun k ↦ γ⁻¹ • (v (y k) - v (x k))) atTop (𝓝 0) := by
    simpa using hv_zero.const_smul γ⁻¹
  have h2 : Tendsto (fun k ↦ A (x k) - A (y k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hv_diff.const_mul (max L 0))
    have hlip := hA_lip (x k) (y k)
    rw [norm_sub_rev (v (x k)) (v (y k))] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
  simpa [algTwoResidual] using h1.add h2

end Helpers

section TheoremFour

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Vanishing transformed residual under generalized Tseng splitting**: in a real inner
product space `H` with linear `v : H →ₗ[ℝ] H`, if `S = zer(A + B) ≠ ∅`, `(A, v)` and `(B, v)` are
monotone, `(A, v)` is `L`-Lipschitz (`L > 0`), and `0 < γ < 1 / L`, then any sequences `(x, y)`
satisfying `IsAlgTwoSeq A v B γ x y` satisfy `‖v (y k) - v (x k)‖ → 0`, and
`(‖v (x k) - v x_star‖)` is antitone and convergent for every `x_star ∈ S`. -/
theorem algTwo_tendsto_sub_v_zero
    {A : H → H} {v : H →ₗ[ℝ] H} {B : H → Set H} {L γ : ℝ}
    (hS : (zeroSet (opAdd (ofFun A) B)).Nonempty)
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / L)
    (hA_mono : IsPairMonotone A v)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hA_lip : IsPairLipschitz L A v)
    {x y : ℕ → H} (hseq : IsAlgTwoSeq A v B γ x y) :
    Tendsto (fun k ↦ ‖v (y k) - v (x k)‖) atTop (𝓝 0) ∧
      ∀ x_star ∈ zeroSet (opAdd (ofFun A) B),
        Antitone (fun k ↦ ‖v (x k) - v x_star‖) ∧
          ∃ l ≥ (0 : ℝ), Tendsto (fun k ↦ ‖v (x k) - v x_star‖) atTop (𝓝 l) := by
  have hγL : γ * L < 1 := (lt_div_iff₀ hL).mp (by simpa [one_div] using hγ_lt)
  have hε : 0 < 1 - γ ^ 2 * L ^ 2 := by
    have hnn : 0 ≤ γ * L := mul_nonneg hγ_pos.le hL.le
    nlinarith [sq_nonneg (1 - γ * L)]
  have hanti_all : ∀ x_star ∈ zeroSet (opAdd (ofFun A) B),
      Antitone (fun k ↦ ‖v (x k) - v x_star‖) ∧
        ∃ l ≥ (0 : ℝ), Tendsto (fun k ↦ ‖v (x k) - v x_star‖) atTop (𝓝 l) := by
    intro x_star hx_star
    have hanti : Antitone (fun k ↦ ‖v (x k) - v x_star‖) :=
      antitone_nat_of_succ_le fun k ↦ by
        have hd := algTwo_v_norm_sq_descent hγ_pos hA_mono hB_mono hA_lip hseq hx_star k
        have hnn : 0 ≤ (1 - γ ^ 2 * L ^ 2) * ‖v (x k) - v (y k)‖ ^ 2 :=
          mul_nonneg hε.le (sq_nonneg _)
        have hsq : ‖v (x (k + 1)) - v x_star‖ ^ 2 ≤ ‖v (x k) - v x_star‖ ^ 2 := by linarith
        nlinarith [norm_nonneg (v (x (k + 1)) - v x_star), norm_nonneg (v (x k) - v x_star)]
    have hbdd : BddBelow (range fun k ↦ ‖v (x k) - v x_star‖) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
    have hlim := tendsto_atTop_ciInf hanti hbdd
    exact ⟨hanti, ⨅ k, ‖v (x k) - v x_star‖, ge_of_tendsto' hlim fun _ ↦ norm_nonneg _, hlim⟩
  obtain ⟨x_star, hx_star⟩ := hS
  have hanti_sq : Antitone (fun k ↦ ‖v (x k) - v x_star‖ ^ 2) :=
    antitone_nat_of_succ_le fun k ↦ by
      have hd := algTwo_v_norm_sq_descent hγ_pos hA_mono hB_mono hA_lip hseq hx_star k
      have hnn : 0 ≤ (1 - γ ^ 2 * L ^ 2) * ‖v (x k) - v (y k)‖ ^ 2 :=
        mul_nonneg hε.le (sq_nonneg _)
      linarith
  have ha_lim :
      Tendsto (fun k ↦ ‖v (x k) - v x_star‖ ^ 2) atTop (𝓝 (⨅ k, ‖v (x k) - v x_star‖ ^ 2)) :=
    tendsto_atTop_ciInf hanti_sq ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  have ha_shift :
      Tendsto (fun k ↦ ‖v (x (k + 1)) - v x_star‖ ^ 2) atTop
        (𝓝 (⨅ k, ‖v (x k) - v x_star‖ ^ 2)) :=
    ha_lim.comp (tendsto_add_atTop_nat 1)
  have hdiff_lim :
      Tendsto (fun k ↦ (‖v (x k) - v x_star‖ ^ 2 - ‖v (x (k + 1)) - v x_star‖ ^ 2) /
        (1 - γ ^ 2 * L ^ 2)) atTop (𝓝 0) := by
    have h0 := ha_lim.sub ha_shift
    rw [sub_self] at h0
    simpa using h0.div_const (1 - γ ^ 2 * L ^ 2)
  have hsq_lim : Tendsto (fun k ↦ ‖v (y k) - v (x k)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hdiff_lim
    rw [norm_sub_rev (v (y k)) (v (x k)), le_div_iff₀ hε]
    have hd := algTwo_v_norm_sq_descent hγ_pos hA_mono hB_mono hA_lip hseq hx_star k
    linarith
  have hnorm_lim : Tendsto (fun k ↦ ‖v (y k) - v (x k)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  exact ⟨hnorm_lim, hanti_all⟩

/-- **Sequential weak cluster points lie in `zer(A + B)`**: in a real inner product space `H`
with linear `v : H →ₗ[ℝ] H`, if `S = zer(A + B) ≠ ∅`, `(A, v)` and `(B, v)` are monotone,
`(A, v)` is `L`-Lipschitz (`L > 0`), `0 < γ < 1 / L`, `opAdd (ofFun A) B` has a sequentially
weak-to-strong closed graph, and `(x, y)` satisfies `IsAlgTwoSeq A v B γ x y`, then every
sequential weak limit `y_star` of a subsequence `(y (φ k))` (`StrictMono φ`) belongs to
`zer(A + B)`. -/
theorem algTwo_mem_zeroSet_of_tendsto_subseq_toWeakSpace
    {A : H → H} {v : H →ₗ[ℝ] H} {B : H → Set H} {L γ : ℝ}
    (hS : (zeroSet (opAdd (ofFun A) B)).Nonempty)
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / L)
    (hA_mono : IsPairMonotone A v)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hA_lip : IsPairLipschitz L A v)
    (hclosed : IsSeqWeakToStrongClosed (opAdd (ofFun A) B))
    {x y : ℕ → H} (hseq : IsAlgTwoSeq A v B γ x y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {y_star : H}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ H (y (φ k))) atTop (𝓝 (toWeakSpace ℝ H y_star))) :
    y_star ∈ zeroSet (opAdd (ofFun A) B) := by
  have hv_diff := (algTwo_tendsto_sub_v_zero hS hL hγ_pos hγ_lt hA_mono hB_mono hA_lip hseq).1
  have hres := algTwo_residual_tendsto_zero γ hA_lip hv_diff
  have hneg_res : Tendsto (fun k ↦ -algTwoResidual A v γ x y (φ k)) atTop (𝓝 0) := by
    simpa using (hres.comp hφ.tendsto_atTop).neg
  exact mem_zeroSet_iff.mpr <|
    hclosed (fun k ↦ y (φ k)) (fun k ↦ -algTwoResidual A v γ x y (φ k)) y_star 0
      (fun k ↦ neg_algTwoResidual_mem hγ_pos.ne' hseq (φ k)) hweak hneg_res

/-- **Weak convergence under Lipschitz `v⁻¹`**: in a real Hilbert space `H` (`[CompleteSpace H]`)
with linear `v : H →ₗ[ℝ] H`, if `S = zer(A + B) ≠ ∅`, `(A, v)` and `(B, v)` are monotone,
`(A, v)` is `L`-Lipschitz (`L > 0`), `0 < γ < 1 / L`, `opAdd (ofFun A) B` has a sequentially
weak-to-strong closed graph, `v⁻¹ : ran v → H` is Lipschitz continuous
(`∀ u₁ u₂, ‖u₁ - u₂‖ ≤ L_inv * ‖v u₁ - v u₂‖`), and `(x, y)` satisfies `IsAlgTwoSeq A v B γ x y`,
then `(x k)` converges weakly to a point `x_inf ∈ zer(A + B)` (without assuming continuity of `v`).
-/
theorem algTwo_tendsto_toWeakSpace [CompleteSpace H]
    {A : H → H} {v : H →ₗ[ℝ] H} {B : H → Set H} {L L_inv γ : ℝ}
    (hS : (zeroSet (opAdd (ofFun A) B)).Nonempty)
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / L)
    (hA_mono : IsPairMonotone A v)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hA_lip : IsPairLipschitz L A v)
    (hclosed : IsSeqWeakToStrongClosed (opAdd (ofFun A) B))
    (hv_inv_lip : ∀ u₁ u₂ : H, ‖u₁ - u₂‖ ≤ L_inv * ‖v u₁ - v u₂‖)
    {x y : ℕ → H} (hseq : IsAlgTwoSeq A v B γ x y) :
    ∃ x_inf ∈ zeroSet (opAdd (ofFun A) B),
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_inf)) := by
  have ⟨hv_diff, hanti_all⟩ :=
    algTwo_tendsto_sub_v_zero hS hL hγ_pos hγ_lt hA_mono hB_mono hA_lip hseq
  have hres_lim := algTwo_residual_tendsto_zero γ hA_lip hv_diff
  have hγL : γ * L < 1 := (lt_div_iff₀ hL).mp (by simpa [one_div] using hγ_lt)
  have hε : 0 < 1 - γ ^ 2 * L ^ 2 := by
    have hnn : 0 ≤ γ * L := mul_nonneg hγ_pos.le hL.le
    nlinarith [sq_nonneg (1 - γ * L)]
  have hm_bdd : IsBounded (range fun k ↦ v (x k)) := by
    obtain ⟨x₀_star, hx₀_star⟩ := hS
    have hanti := (hanti_all x₀_star hx₀_star).1
    refine isBounded_iff_forall_norm_le.mpr ⟨‖v (x 0) - v x₀_star‖ + ‖v x₀_star‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hle : ‖v (x k) - v x₀_star‖ ≤ ‖v (x 0) - v x₀_star‖ := hanti (Nat.zero_le k)
    have htri : ‖v (x k)‖ ≤ ‖v (x k) - v x₀_star‖ + ‖v x₀_star‖ := by
      simpa [sub_add_cancel] using norm_add_le (v (x k) - v x₀_star) (v x₀_star)
    linarith
  have hp_bdd : IsBounded (range fun k ↦ v (y k)) := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hm_bdd
    have hv_diff_bdd : ∃ R : ℝ, ∀ k : ℕ, ‖v (y k) - v (x k)‖ ≤ R := by
      have hev : ∀ᶠ k in atTop, ‖v (y k) - v (x k)‖ < 1 := (tendsto_order.mp hv_diff).2 1 one_pos
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        (fun k ↦ ‖v (y k) - v (x k)‖)
      refine ⟨max M₀ 1, fun k ↦ ?_⟩
      by_cases hk : k < N
      · exact (Finset.le_sup' (fun j ↦ ‖v (y j) - v (x j)‖)
          (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
      · exact (hN k (not_lt.mp hk)).le.trans (le_max_right _ _)
    obtain ⟨R, hR⟩ := hv_diff_bdd
    refine isBounded_iff_forall_norm_le.mpr ⟨R + max 0 M, ?_⟩
    rintro _ ⟨k, rfl⟩
    have htri : ‖v (y k)‖ ≤ ‖v (y k) - v (x k)‖ + ‖v (x k)‖ := by
      simpa [sub_add_cancel] using norm_add_le (v (y k) - v (x k)) (v (x k))
    have hmk : ‖v (x k)‖ ≤ max 0 M := (hM _ (mem_range_self k)).trans (le_max_right _ _)
    linarith [hR k]
  let S_v : Set H := {z : H | ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun k ↦ toWeakSpace ℝ H (v (x (φ k)))) atTop (𝓝 (toWeakSpace ℝ H z))}
  have hS_v_ne : S_v.Nonempty := by
    have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    have hcomp := TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hm_bdd
    obtain ⟨z₀, φ₀, hφ₀, hlim₀⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun k ↦ mem_range_self k
    exact ⟨z₀, φ₀, hφ₀, hlim₀⟩
  have hS_v_lim : ∀ z ∈ S_v, ∃ l : ℝ, Tendsto (fun k ↦ ‖v (x k) - z‖) atTop (𝓝 l) := by
    rintro z ⟨φ, hφ, hz_lim⟩
    have hv_zero_sub : Tendsto (fun k ↦ toWeakSpace ℝ H (v (y (φ k)) - v (x (φ k)))) atTop
        (𝓝 (toWeakSpace ℝ H 0)) := by
      have h0 : Tendsto (fun k ↦ v (y (φ k)) - v (x (φ k))) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (hv_diff.comp hφ.tendsto_atTop)
      exact ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp h0
    have hp_weak :
        Tendsto (fun k ↦ toWeakSpace ℝ H (v (y (φ k)))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
      have hsum := hv_zero_sub.add hz_lim
      rw [← map_add, zero_add] at hsum
      refine hsum.congr fun k ↦ ?_
      rw [← map_add, sub_add_cancel]
    have hinner_nonpos : ∀ k : ℕ, ⟪algTwoResidual A v γ x y k, v (y k) - z⟫_ℝ ≤ 0 := by
      intro k
      have hmono_pair : ∀ j : ℕ,
          0 ≤ ⟪(-algTwoResidual A v γ x y j) - (-algTwoResidual A v γ x y k),
            v (y j) - v (y k)⟫_ℝ := by
        intro j
        have hj := neg_algTwoResidual_mem hγ_pos.ne' hseq j
        have hk := neg_algTwoResidual_mem hγ_pos.ne' hseq k
        simp only [mem_opAdd_iff, mem_ofFun_iff] at hj hk
        rcases hj with ⟨_, rfl, bj, hbj, hsum_j⟩
        rcases hk with ⟨_, rfl, bk, hbk, hsum_k⟩
        have hB := isSetPairMonotone_ofFun_right_iff.mp hB_mono hbj hbk
        have hA := hA_mono (y j) (y k)
        rw [← hsum_j, ← hsum_k,
          show (A (y j) + bj) - (A (y k) + bk) = (A (y j) - A (y k)) + (bj - bk) by abel,
          inner_add_left]
        exact add_nonneg hA hB
      have hdiff_lim :
          Tendsto (fun n ↦ ⟪(-algTwoResidual A v γ x y (φ n)) - (-algTwoResidual A v γ x y k),
            v (y (φ n)) - v (y k)⟫_ℝ) atTop (𝓝 ⟪algTwoResidual A v γ x y k, z - v (y k)⟫_ℝ) := by
        have hsplit : ∀ n : ℕ,
            ⟪(-algTwoResidual A v γ x y (φ n)) - (-algTwoResidual A v γ x y k),
              v (y (φ n)) - v (y k)⟫_ℝ =
            -⟪algTwoResidual A v γ x y (φ n), v (y (φ n)) - v (y k)⟫_ℝ +
              ⟪algTwoResidual A v γ x y k, v (y (φ n)) - v (y k)⟫_ℝ := fun n ↦ by
          rw [show (-algTwoResidual A v γ x y (φ n)) - (-algTwoResidual A v γ x y k) =
            -(algTwoResidual A v γ x y (φ n)) + algTwoResidual A v γ x y k by abel,
            inner_add_left, inner_neg_left]
        simp_rw [hsplit]
        obtain ⟨R_p, hR_p⟩ := isBounded_iff_forall_norm_le.mp hp_bdd
        have hterm1 :
            Tendsto (fun n ↦ -⟪algTwoResidual A v γ x y (φ n), v (y (φ n)) - v (y k)⟫_ℝ)
              atTop (𝓝 0) := by
          have hnorm1 :
              Tendsto (fun n ↦ ‖algTwoResidual A v γ x y (φ n)‖ * (max 0 R_p + ‖v (y k)‖))
                atTop (𝓝 0) := by
            simpa using ((hres_lim.comp hφ.tendsto_atTop).norm).mul_const (max 0 R_p + ‖v (y k)‖)
          have habs :
              Tendsto (fun n ↦ ‖-⟪algTwoResidual A v γ x y (φ n), v (y (φ n)) - v (y k)⟫_ℝ‖)
                atTop (𝓝 0) := by
            refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm1
            rw [norm_neg, Real.norm_eq_abs]
            have hpy_le : ‖v (y (φ n)) - v (y k)‖ ≤ max 0 R_p + ‖v (y k)‖ := by
              have hp1 : ‖v (y (φ n))‖ ≤ max 0 R_p :=
                (hR_p _ (mem_range_self _)).trans (le_max_right _ _)
              linarith [norm_sub_le (v (y (φ n))) (v (y k))]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hpy_le (norm_nonneg _))
          exact tendsto_zero_iff_norm_tendsto_zero.mpr habs
        have hterm2 :
            Tendsto (fun n ↦ ⟪algTwoResidual A v γ x y k, v (y (φ n)) - v (y k)⟫_ℝ)
              atTop (𝓝 ⟪algTwoResidual A v γ x y k, z - v (y k)⟫_ℝ) := by
          have hw := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hp_weak)
            (innerSL ℝ (algTwoResidual A v γ x y k))
          have hw_sub := hw.sub_const ⟪algTwoResidual A v γ x y k, v (y k)⟫_ℝ
          simpa only [innerSL_apply_apply, ← inner_sub_right] using hw_sub
        simpa using hterm1.add hterm2
      have h0_le : 0 ≤ ⟪algTwoResidual A v γ x y k, z - v (y k)⟫_ℝ :=
        ge_of_tendsto hdiff_lim (Eventually.of_forall fun n ↦ hmono_pair (φ n))
      rw [show v (y k) - z = -(z - v (y k)) by abel, inner_neg_right, neg_nonpos]
      exact h0_le
    have hanti_z : Antitone (fun k ↦ ‖v (x k) - z‖) :=
      antitone_nat_of_succ_le fun k ↦ by
        have hd := algTwo_v_norm_sq_descent_of_inner_nonpos hγ_pos hA_lip hseq (hinner_nonpos k)
        have hnn : 0 ≤ (1 - γ ^ 2 * L ^ 2) * ‖v (x k) - v (y k)‖ ^ 2 :=
          mul_nonneg hε.le (sq_nonneg _)
        have hsq : ‖v (x (k + 1)) - z‖ ^ 2 ≤ ‖v (x k) - z‖ ^ 2 := by linarith
        nlinarith [norm_nonneg (v (x (k + 1)) - z), norm_nonneg (v (x k) - z)]
    have hbdd_z : BddBelow (range fun k ↦ ‖v (x k) - z‖) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
    exact ⟨⨅ k, ‖v (x k) - z‖, tendsto_atTop_ciInf hanti_z hbdd_z⟩
  obtain ⟨z_star, ⟨-, hv_lim⟩, -⟩ :=
    opial_tendsto_toWeakSpace_of_tendsto_norm_sub hS_v_ne hS_v_lim
      (fun φ hφ z hz ↦ ⟨φ, hφ, hz⟩)
  obtain ⟨x_inf, hx_lim⟩ := tendsto_toWeakSpace_of_linear_isBoundedBelow hv_inv_lip hv_lim
  have hxy_diff : Tendsto (fun k ↦ y k - x k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hv_diff.const_mul (max L_inv 0))
    exact (hv_inv_lip (y k) (x k)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hy_lim : Tendsto (fun k ↦ toWeakSpace ℝ H (y k)) atTop (𝓝 (toWeakSpace ℝ H x_inf)) := by
    have hweak_diff : Tendsto (fun k ↦ toWeakSpace ℝ H (y k - x k)) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
      ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hxy_diff
    have hsum := hweak_diff.add hx_lim
    rw [← map_add, zero_add] at hsum
    exact hsum.congr fun k ↦ by rw [← map_add, sub_add_cancel]
  have hx_inf_mem : x_inf ∈ zeroSet (opAdd (ofFun A) B) :=
    algTwo_mem_zeroSet_of_tendsto_subseq_toWeakSpace hS hL hγ_pos hγ_lt hA_mono hB_mono hA_lip
      hclosed hseq strictMono_id hy_lim
  exact ⟨x_inf, hx_inf_mem, hx_lim⟩

/-- **Distance convergence to `zer(A + B)` under $R$-continuity**: in a real inner product space
`H` with linear `v : H →ₗ[ℝ] H`, if `(A, v)` and `(B, v)` are monotone, `(A, v)` is
`L`-Lipschitz (`L > 0`), `0 < γ < 1 / L`, `(A + B)⁻¹` is $R$-continuous at `0` (which ensures
`S = zer(A + B) ≠ ∅`), and `(x, y)` satisfies `IsAlgTwoSeq A v B γ x y`, then
`Metric.infDist (y k) (zer (A + B)) → 0`. -/
theorem algTwo_tendsto_infDist_zero
    {A : H → H} {v : H →ₗ[ℝ] H} {B : H → Set H} {L γ : ℝ}
    (hL : 0 < L) (hγ_pos : 0 < γ) (hγ_lt : γ < 1 / L)
    (hA_mono : IsPairMonotone A v)
    (hB_mono : IsSetPairMonotone B (ofFun v))
    (hA_lip : IsPairLipschitz L A v)
    (hR : IsRContinuousAt (opInv (opAdd (ofFun A) B)) 0)
    {x y : ℕ → H} (hseq : IsAlgTwoSeq A v B γ x y) :
    Tendsto (fun k ↦ Metric.infDist (y k) (zeroSet (opAdd (ofFun A) B))) atTop (𝓝 0) := by
  have hS : (zeroSet (opAdd (ofFun A) B)).Nonempty := hR.1
  have hv_diff := (algTwo_tendsto_sub_v_zero hS hL hγ_pos hγ_lt hA_mono hB_mono hA_lip hseq).1
  have hres := algTwo_residual_tendsto_zero γ hA_lip hv_diff
  have hneg_res : Tendsto (fun k ↦ -algTwoResidual A v γ x y k) atTop (𝓝 0) := by
    simpa using hres.neg
  have hinf := hR.tendsto_infDist_zero hneg_res
    (fun k ↦ mem_opInv_iff.mpr (neg_algTwoResidual_mem hγ_pos.ne' hseq k))
  have hopInv_zero : opInv (opAdd (ofFun A) B) 0 = zeroSet (opAdd (ofFun A) B) := by
    ext z
    rfl
  simpa only [hopInv_zero] using hinf

omit [InnerProductSpace ℝ H] in
/-- **Splitting decomposition invariance**: if `opAdd (ofFun A) B = opAdd (ofFun A') B'`, then
their zero sets coincide (`zeroSet (opAdd (ofFun A) B) = zeroSet (opAdd (ofFun A') B')`). -/
theorem zeroSet_opAdd_eq_of_opAdd_eq {A A' : H → H} {B B' : H → Set H}
    (heq : opAdd (ofFun A) B = opAdd (ofFun A') B') :
    zeroSet (opAdd (ofFun A) B) = zeroSet (opAdd (ofFun A') B') :=
  congrArg zeroSet heq

end TheoremFour

end MonotoneOperator
