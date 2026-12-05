module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Tian, "Random Frame Decompositions from Weighted Residual Flows", arXiv:2601.00349
(2026-01-01), https://arxiv.org/abs/2601.00349. Original paper copyright (c) 2026 James Tian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2601_00349.EnergyBalance

/-!
# Uniform Extinction under Quantitative Leakage and Splitting

This module formalizes Section 5 of James Tian, *Random Frame Decompositions
from Weighted Residual Flows* (`arXiv:2601.00349`), proving one-step conditional contraction,
geometric decay in expectation, and almost-sure energy extinction along random branches of the
weighted residual (WR) dynamics under the uniform leakage hypothesis `HasLeakage`:

1. **One-step conditional contraction**:
   `Papers.arxiv_2601_00349.sum_wrEnergyProb_mul_re_inner_le` establishes the node-level
   contraction inequality `∑ j, p_x(j | w) * re ⟪x, R_{wj} x⟫ ≤ (1 - α / m) * re ⟪x, R_w x⟫` via
   Cauchy–Schwarz and `HasLeakage`, and
   `Papers.arxiv_2601_00349.condExp_wrEnergyProcess_succ_le_mul` lifts this to the conditional
   expectation bound `ν_x[M_{n+1} | ℱ_n] ≤ (1 - α / m) * M_n` almost surely.
2. **Expectation decay and almost-sure extinction**:
   `Papers.arxiv_2601_00349.integral_wrEnergyProcess_succ_le`,
   `Papers.arxiv_2601_00349.integral_wrEnergyProcess_le_of_ne_zero`, and
   `Papers.arxiv_2601_00349.integral_wrEnergyProcess_le_of_pos` establish geometric decay
   `E[M_n] ≤ (1 - α / m)^n * re ⟪x, R₀ x⟫`, yielding almost-sure boundary extinction
   `Papers.arxiv_2601_00349.ae_re_inner_wrLimit_eq_zero`,
   `Papers.arxiv_2601_00349.ae_tendsto_wrEnergyProcess_zero`,
   `Papers.arxiv_2601_00349.wrEnergyMeasure_wrExtinctionEvent_eq_one`, and
   `Papers.arxiv_2601_00349.wrEnergyMeasure_real_wrExtinctionEvent_eq_one`, packaged in
   `Papers.arxiv_2601_00349.thm_5_3_uniform_extinction_explicit` and
   `Papers.arxiv_2601_00349.thm_5_3_uniform_extinction`.
3. **Splitting specialization**: `Papers.arxiv_2601_00349.cor_5_4_splitting_extinction`
   specializes the rate to `1 - 1 / m` whenever `IsSplittingOnSupport R₀ P` holds.
4. **Non-vacuity and sharpness witnesses**:
   `Papers.arxiv_2601_00349.exists_wrUniformExtinction_noncommuting_witness` exhibits explicit
   contraction `(11 / 12)^n` and almost-sure extinction on `EuclideanSpace ℂ (Fin 3)` for three
   non-commuting rank-one projections with `R₀ = (span {e₀, e₁}).starProjection` and `α = 1 / 4`,
   while `Papers.arxiv_2601_00349.exists_not_wrExtinction_without_leakage` constructs a
   counterexample on `EuclideanSpace ℂ (Fin 2)` without `HasLeakage` where `ν_x(E_ext(x)) = 0`.

## Main declarations

* `Papers.arxiv_2601_00349.sum_wrEnergyProb_mul_re_inner_le`,
  `Papers.arxiv_2601_00349.condExp_wrEnergyProcess_succ_le_mul`.
* `Papers.arxiv_2601_00349.integral_wrEnergyProcess_succ_le`,
  `Papers.arxiv_2601_00349.integral_wrEnergyProcess_le_of_ne_zero`,
  `Papers.arxiv_2601_00349.integral_wrEnergyProcess_le_of_pos`,
  `Papers.arxiv_2601_00349.ae_re_inner_wrLimit_eq_zero`,
  `Papers.arxiv_2601_00349.ae_tendsto_wrEnergyProcess_zero`,
  `Papers.arxiv_2601_00349.wrEnergyMeasure_wrExtinctionEvent_eq_one`,
  `Papers.arxiv_2601_00349.wrEnergyMeasure_real_wrExtinctionEvent_eq_one`,
  `Papers.arxiv_2601_00349.thm_5_3_uniform_extinction_explicit`,
  `Papers.arxiv_2601_00349.thm_5_3_uniform_extinction`.
* `Papers.arxiv_2601_00349.cor_5_4_splitting_extinction`.
* `Papers.arxiv_2601_00349.exists_wrUniformExtinction_noncommuting_witness`,
  `Papers.arxiv_2601_00349.exists_not_wrExtinction_without_leakage`.

## Source correspondence

Corresponds to `wr-frame.tex` (`arXiv:2601.00349`), Section 5
(, lines 875--1113):
*  (lines 935--1086): `sum_wrEnergyProb_mul_re_inner_le`,
  `condExp_wrEnergyProcess_succ_le_mul`, `integral_wrEnergyProcess_succ_le`,
  `integral_wrEnergyProcess_le_of_ne_zero`, `integral_wrEnergyProcess_le_of_pos`,
  `ae_re_inner_wrLimit_eq_zero`, `ae_tendsto_wrEnergyProcess_zero`,
  `wrEnergyMeasure_wrExtinctionEvent_eq_one`, `wrEnergyMeasure_real_wrExtinctionEvent_eq_one`,
  `thm_5_3_uniform_extinction_explicit`, `thm_5_3_uniform_extinction`.
* Splitting Corollary (lines 1087--1097): `cor_5_4_splitting_extinction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00349

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace InnerProduct

section Helpers

private lemma re_inner_right_nonneg_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A : E →L[ℂ] E} (hA : 0 ≤ A) (x : E) :
    0 ≤ RCLike.re ⟪x, A x⟫_ℂ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right x

private lemma re_inner_right_le_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A B : E →L[ℂ] E} (h : A ≤ B) (x : E) :
    RCLike.re ⟪x, A x⟫_ℂ ≤ RCLike.re ⟪x, B x⟫_ℂ := by
  have hpos := re_inner_right_nonneg_of_nonneg (sub_nonneg.mpr h) x
  simp only [sub_apply, inner_sub_right, map_sub, sub_nonneg] at hpos
  exact hpos

private lemma pos_natCast_of_sum_eq_one {m : ℕ} {q : Fin m → ℝ} (hq_sum : ∑ j, q j = 1) :
    (0 : ℝ) < (m : ℝ) := by
  refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hm ↦ ?_)
  subst hm
  simp at hq_sum

private lemma wrEnergyProcess_eq_zero_of_init_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {m : ℕ} {P : Fin m → (E →L[ℂ] E)}
    (hP : ∀ j, IsStarProjection (P j)) (x : E) (n : ℕ) (ω : ℕ → Fin m) :
    wrEnergyProcess (0 : E →L[ℂ] E) P x n ω = 0 := by
  have h0 : (0 : E →L[ℂ] E) ≤ 0 := le_rfl
  have hnn := wrEnergyProcess_nonneg h0 hP x n ω
  have hle := wrEnergyProcess_le_init h0 hP x n ω
  simp only [zero_apply, inner_zero_right, map_zero] at hle
  linarith

private lemma starProjection_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    0 ≤ K.starProjection :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection (by simp))

private lemma rate_mem_Ico_of_hasLeakage {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {m : ℕ} {R₀ : E →L[ℂ] E} {P : Fin m → (E →L[ℂ] E)} {q : Fin m → ℝ}
    {α : ℝ} (hR₀ : 0 ≤ R₀) (hne : R₀ ≠ 0) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : HasLeakage R₀ P α) (hq_sum : ∑ j, q j = 1) :
    0 ≤ 1 - α / (m : ℝ) ∧ 1 - α / (m : ℝ) < 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := pos_natCast_of_sum_eq_one hq_sum
  have hα_pos : 0 < α := ((hasLeakage_iff R₀ P α).mp hLeak).1
  have hα_le : α ≤ (m : ℝ) := HasLeakage.le_natCast hR₀ hne hP hLeak
  have hc_nn : 0 ≤ 1 - α / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]
    exact hα_le
  exact ⟨hc_nn, sub_lt_self 1 (div_pos hα_pos hm_pos)⟩

end Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. One-Step Contraction under Uniform Leakage -/

section Contraction

variable {m : ℕ}

/-- **One-step nodewise contraction**: under uniform leakage `HasLeakage R₀ P α`, the expected
child residual energy weighted by `wrEnergyProb R₀ P x q w` satisfies
`∑ j, wrEnergyProb R₀ P x q w j * re ⟪x, R_{wj} x⟫ ≤ (1 - α / m) * re ⟪x, R_w x⟫`. -/
theorem sum_wrEnergyProb_mul_re_inner_le {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {q : Fin m → ℝ} {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : HasLeakage R₀ P α) (hq_sum : ∑ j, q j = 1) (x : H) (w : List (Fin m)) :
    ∑ j : Fin m, wrEnergyProb R₀ P x q w j * RCLike.re ⟪x, wrResidual R₀ P (w ++ [j]) x⟫_ℂ ≤
      (1 - α / (m : ℝ)) * RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := pos_natCast_of_sum_eq_one hq_sum
  set v : H := (wrResidual R₀ P w).posSqrt x
  set s : Fin m → ℝ := fun j ↦ wrEnergyCoeff R₀ P x w j
  set S : ℝ := wrEnergyTotal R₀ P x w
  have hRw : 0 ≤ wrResidual R₀ P w := wrResidual_nonneg hR₀ hP w
  have hA_eq : RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ = ‖v‖ ^ 2 := by
    rw [← inner_re_symm, ← ContinuousLinearMap.norm_posSqrt_apply_sq hRw x]
  have hv_mem : v ∈ wrInitialSupport R₀ :=
    wrResidual_posSqrt_apply_mem_wrInitialSupport hR₀ hP w x
  obtain ⟨hα_pos, hbounds⟩ := (hasLeakage_iff_sum_norm_sq hP α).mp hLeak
  have hS_eq : S = ∑ j : Fin m, ‖P j v‖ ^ 2 := wrEnergyTotal_eq_sum_norm_sq hP x w
  have hS_ge : α * ‖v‖ ^ 2 ≤ S := by
    rw [hS_eq]
    exact (hbounds v hv_mem).1
  by_cases hS : 0 < S
  · have hchild_eq (j : Fin m) :
        RCLike.re ⟪x, wrResidual R₀ P (w ++ [j]) x⟫_ℂ = ‖v‖ ^ 2 - s j := by
      have hsub := wrResidual_sub_append_singleton hR₀ hP w j
      have hre := congrArg (fun T : H →L[ℂ] H ↦ RCLike.re ⟪x, T x⟫_ℂ) hsub
      simp only [sub_apply, inner_sub_right, map_sub] at hre
      rw [hA_eq, ← wrEnergyCoeff_def] at hre
      linarith
    have hterm (j : Fin m) :
        wrEnergyProb R₀ P x q w j * RCLike.re ⟪x, wrResidual R₀ P (w ++ [j]) x⟫_ℂ =
          (s j / S) * ‖v‖ ^ 2 - s j ^ 2 / S := by
      rw [wrEnergyProb_def, ite_eq_left hS, hchild_eq j]
      change (s j / S) * (‖v‖ ^ 2 - s j) = (s j / S) * ‖v‖ ^ 2 - s j ^ 2 / S
      ring
    have hcs : S ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, s j ^ 2 := by
      have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (s i - s j) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hid : ∑ i : Fin m, ∑ j : Fin m, (s i - s j) ^ 2 =
          2 * ((m : ℝ) * ∑ j : Fin m, s j ^ 2 - S ^ 2) := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have hS_sum : ∑ j : Fin m, s j = S := rfl
        rw [hS_sum]
        ring
      linarith
    have hsq_ge : S ^ 2 / ((m : ℝ) * S) ≤ (∑ j : Fin m, s j ^ 2) / S := by
      rw [div_le_div_iff₀ (mul_pos hm_pos hS) hS]
      nlinarith [hcs, hS]
    have hS_div_m : S / (m : ℝ) ≤ (∑ j : Fin m, s j ^ 2) / S := by
      have heq : S ^ 2 / ((m : ℝ) * S) = S / (m : ℝ) := by
        field_simp [hS.ne', hm_pos.ne']
      rwa [heq] at hsq_ge
    have hdiv_le : α * ‖v‖ ^ 2 / (m : ℝ) ≤ S / (m : ℝ) :=
      div_le_div_of_nonneg_right hS_ge hm_pos.le
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    rw [hA_eq]
    change (S / S) * ‖v‖ ^ 2 - (∑ j : Fin m, s j ^ 2) / S ≤ (1 - α / (m : ℝ)) * ‖v‖ ^ 2
    rw [div_self hS.ne', one_mul]
    calc ‖v‖ ^ 2 - (∑ j : Fin m, s j ^ 2) / S
        ≤ ‖v‖ ^ 2 - S / (m : ℝ) := sub_le_sub_left hS_div_m (‖v‖ ^ 2)
      _ ≤ ‖v‖ ^ 2 - α * ‖v‖ ^ 2 / (m : ℝ) := sub_le_sub_left hdiv_le (‖v‖ ^ 2)
      _ = (1 - α / (m : ℝ)) * ‖v‖ ^ 2 := by ring
  · have hS_le : S ≤ 0 := not_lt.mp hS
    have hv_sq_eq : ‖v‖ ^ 2 = 0 := by
      have hαv_le : α * ‖v‖ ^ 2 ≤ 0 := hS_ge.trans hS_le
      have hαv_nn : 0 ≤ α * ‖v‖ ^ 2 := mul_nonneg hα_pos.le (sq_nonneg _)
      exact (mul_eq_zero.mp (le_antisymm hαv_le hαv_nn)).resolve_left hα_pos.ne'
    have hA_zero : RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ = 0 := by
      rw [hA_eq, hv_sq_eq]
    have hchild_zero (j : Fin m) :
        RCLike.re ⟪x, wrResidual R₀ P (w ++ [j]) x⟫_ℂ = 0 := by
      have hnn : 0 ≤ RCLike.re ⟪x, wrResidual R₀ P (w ++ [j]) x⟫_ℂ :=
        re_inner_right_nonneg_of_nonneg (wrResidual_nonneg hR₀ hP (w ++ [j])) x
      have hle : RCLike.re ⟪x, wrResidual R₀ P (w ++ [j]) x⟫_ℂ ≤
          RCLike.re ⟪x, wrResidual R₀ P w x⟫_ℂ :=
        re_inner_right_le_of_le (wrResidual_append_singleton_le hR₀ hP w j) x
      linarith
    simp_rw [hchild_zero, hA_zero]
    simp

/-- **One-step conditional contraction** for the energy process under uniform leakage `HasLeakage`:
`ν_x[M_{n+1} | ℱ_n] ≤ (1 - α / m) * M_n` almost surely. -/
theorem condExp_wrEnergyProcess_succ_le_mul {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : HasLeakage R₀ P α) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)[wrEnergyProcess R₀ P x (n + 1) |
        ProbabilityTheory.prefixFiltration (Fin m) n]
      ≤ᵐ[wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum]
        fun ω ↦ (1 - α / (m : ℝ)) * wrEnergyProcess R₀ P x n ω := by
  filter_upwards [condExp_wrEnergyProcess_succ_ae_eq R₀ P x q hP hq_nonneg hq_sum n] with ω hω
  rw [hω, wrEnergyProcess_def, wrBranchResidual_def]
  exact sum_wrEnergyProb_mul_re_inner_le hR₀ hP hLeak hq_sum x
    (ProbabilityTheory.prefixList n ω)

end Contraction

/-! ### 2. Expectation Decay and Almost-Sure Extinction -/

section UniformExtinction

variable {m : ℕ}

/-- One-step expectation contraction `E[M_{n+1}] ≤ (1 - α / m) * E[M_n]` under `HasLeakage`. -/
theorem integral_wrEnergyProcess_succ_le {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : HasLeakage R₀ P α) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    ∫ ω, wrEnergyProcess R₀ P x (n + 1) ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) ≤
      (1 - α / (m : ℝ)) *
        ∫ ω, wrEnergyProcess R₀ P x n ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) := by
  let μ := wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
  let ℱ := ProbabilityTheory.prefixFiltration (Fin m)
  have hle := condExp_wrEnergyProcess_succ_le_mul hR₀ hP hLeak x q hq_nonneg hq_sum n
  have hint_rhs : Integrable (fun ω ↦ (1 - α / (m : ℝ)) * wrEnergyProcess R₀ P x n ω) μ :=
    (integrable_wrEnergyProcess R₀ P x q hP hq_nonneg hq_sum n).const_mul _
  have hint_mono := integral_mono_ae integrable_condExp hint_rhs hle
  rwa [integral_condExp (ℱ.le n), integral_const_mul] at hint_mono

/-- Geometric expectation decay `E[M_n] ≤ (1 - α / m)^n * re ⟪x, R₀ x⟫` when `R₀ ≠ 0` and
`HasLeakage R₀ P α` holds. -/
theorem integral_wrEnergyProcess_le_of_ne_zero {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {α : ℝ} (hR₀ : 0 ≤ R₀) (hne : R₀ ≠ 0) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : HasLeakage R₀ P α) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    ∫ ω, wrEnergyProcess R₀ P x n ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) ≤
      (1 - α / (m : ℝ)) ^ n * RCLike.re ⟪x, R₀ x⟫_ℂ := by
  let μ := wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
  have hm_pos : (0 : ℝ) < (m : ℝ) := pos_natCast_of_sum_eq_one hq_sum
  have hα_le : α ≤ (m : ℝ) := HasLeakage.le_natCast hR₀ hne hP hLeak
  have hc_nn : 0 ≤ 1 - α / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]
    exact hα_le
  induction n with
  | zero =>
    simp [wrEnergyProcess_zero, integral_const, probReal_univ]
  | succ n ih =>
    calc ∫ ω, wrEnergyProcess R₀ P x (n + 1) ω ∂μ
        ≤ (1 - α / (m : ℝ)) * ∫ ω, wrEnergyProcess R₀ P x n ω ∂μ :=
          integral_wrEnergyProcess_succ_le hR₀ hP hLeak x q hq_nonneg hq_sum n
      _ ≤ (1 - α / (m : ℝ)) * ((1 - α / (m : ℝ)) ^ n * RCLike.re ⟪x, R₀ x⟫_ℂ) :=
          mul_le_mul_of_nonneg_left ih hc_nn
      _ = (1 - α / (m : ℝ)) ^ (n + 1) * RCLike.re ⟪x, R₀ x⟫_ℂ := by
          rw [pow_succ', mul_assoc]

/-- Geometric expectation decay `E[M_n] ≤ (1 - α / m)^n * re ⟪x, R₀ x⟫` when `0 < re ⟪x, R₀ x⟫`
and `HasLeakage R₀ P α` holds. -/
theorem integral_wrEnergyProcess_le_of_pos {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : HasLeakage R₀ P α) {x : H} (hx : 0 < RCLike.re ⟪x, R₀ x⟫_ℂ)
    (q : Fin m → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) (n : ℕ) :
    ∫ ω, wrEnergyProcess R₀ P x n ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) ≤
      (1 - α / (m : ℝ)) ^ n * RCLike.re ⟪x, R₀ x⟫_ℂ := by
  have hne : R₀ ≠ 0 := by
    rintro rfl
    simp at hx
  exact integral_wrEnergyProcess_le_of_ne_zero hR₀ hne hP hLeak x q hq_nonneg hq_sum n

/-- Almost-sure boundary energy extinction `re ⟪x, R_∞(ω) x⟫ = 0` under `HasLeakage R₀ P α`,
for every vector `x : H` (including `re ⟪x, R₀ x⟫ = 0` and `R₀ = 0`). -/
theorem ae_re_inner_wrLimit_eq_zero {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : HasLeakage R₀ P α) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∀ᵐ ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum),
      RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0 := by
  let μ := wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum
  have hx_nn : 0 ≤ RCLike.re ⟪x, R₀ x⟫_ℂ := re_inner_right_nonneg_of_nonneg hR₀ x
  rcases eq_or_lt_of_le hx_nn with hx0 | hx_pos
  · refine Eventually.of_forall fun ω ↦ ?_
    have hnn : 0 ≤ RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ :=
      re_inner_right_nonneg_of_nonneg (wrLimit_nonneg hR₀ hP ω) x
    have hle : RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ ≤ RCLike.re ⟪x, R₀ x⟫_ℂ :=
      re_inner_right_le_of_le (wrLimit_le_init hR₀ hP ω) x
    linarith
  · have hne : R₀ ≠ 0 := by
      rintro rfl
      simp at hx_pos
    obtain ⟨hc_nn, hc_lt⟩ := rate_mem_Ico_of_hasLeakage hR₀ hne hP hLeak hq_sum
    have hgeom : Tendsto (fun n ↦ (1 - α / (m : ℝ)) ^ n * RCLike.re ⟪x, R₀ x⟫_ℂ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt).mul_const
        (RCLike.re ⟪x, R₀ x⟫_ℂ)
    have hint_nn (n : ℕ) : 0 ≤ ∫ ω, wrEnergyProcess R₀ P x n ω ∂μ :=
      integral_nonneg (wrEnergyProcess_nonneg hR₀ hP x n)
    have hsqueeze : Tendsto (fun n ↦ ∫ ω, wrEnergyProcess R₀ P x n ω ∂μ) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom hint_nn
        (integral_wrEnergyProcess_le_of_pos hR₀ hP hLeak hx_pos q hq_nonneg hq_sum)
    have hint_zero : ∫ ω, RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ ∂μ = 0 :=
      tendsto_nhds_unique (tendsto_integral_wrEnergyProcess hR₀ hP x q hq_nonneg hq_sum) hsqueeze
    exact (integral_eq_zero_iff_of_nonneg
      (fun ω ↦ re_inner_right_nonneg_of_nonneg (wrLimit_nonneg hR₀ hP ω) x)
      (integrable_re_inner_wrLimit hR₀ hP x q hq_nonneg hq_sum)).mp hint_zero

/-- Almost-sure convergence `wrEnergyProcess R₀ P x n ω → 0` under `HasLeakage R₀ P α`. -/
theorem ae_tendsto_wrEnergyProcess_zero {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : HasLeakage R₀ P α) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∀ᵐ ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum),
      Tendsto (fun n ↦ wrEnergyProcess R₀ P x n ω) atTop (𝓝 0) := by
  filter_upwards [ae_re_inner_wrLimit_eq_zero hR₀ hP hLeak x q hq_nonneg hq_sum] with ω hω
  simpa [hω] using tendsto_wrEnergyProcess hR₀ hP x ω

/-- Under `HasLeakage R₀ P α`, the extinction event `wrExtinctionEvent R₀ P x` has `ν_x`-measure
`1`. -/
theorem wrEnergyMeasure_wrExtinctionEvent_eq_one {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : HasLeakage R₀ P α) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum (wrExtinctionEvent R₀ P x) = 1 := by
  have hae := ae_re_inner_wrLimit_eq_zero hR₀ hP hLeak x q hq_nonneg hq_sum
  have hnull : wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum (wrExtinctionEvent R₀ P x)ᶜ = 0 := by
    rw [ae_iff] at hae
    rwa [wrExtinctionEvent_def]
  exact (prob_compl_eq_zero_iff (measurableSet_wrExtinctionEvent hR₀ hP x)).mp hnull

/-- Under `HasLeakage R₀ P α`, the real-valued probability `(ν_x).real (wrExtinctionEvent R₀ P x)`
equals `1`. -/
theorem wrEnergyMeasure_real_wrExtinctionEvent_eq_one {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : HasLeakage R₀ P α) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    (wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum).real (wrExtinctionEvent R₀ P x) = 1 :=
  (wrEnergyMeasure_real_wrExtinctionEvent_eq_one_iff R₀ P x q hP hq_nonneg hq_sum).mpr
    (wrEnergyMeasure_wrExtinctionEvent_eq_one hR₀ hP hLeak x q hq_nonneg hq_sum)

/-- **Uniform extinction theorem (explicit rate)**: under `HasLeakage R₀ P α` and for any state
`x : H` with `0 < re ⟪x, R₀ x⟫`, the explicit contraction factor `c := 1 - α / m` lies in `[0, 1)`
and gives one-step expectation contraction, geometric expectation decay `E[M_n] ≤ c^n re ⟪x, R₀ x⟫`,
almost-sure convergence `M_n(ω) → 0`, `re ⟪x, R_∞(ω) x⟫ = 0` almost surely, and
`ν_x(E_ext(x)) = 1`. -/
theorem thm_5_3_uniform_extinction_explicit {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    {α : ℝ} (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : HasLeakage R₀ P α) {x : H} (hx : 0 < RCLike.re ⟪x, R₀ x⟫_ℂ)
    (q : Fin m → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    0 ≤ 1 - α / (m : ℝ) ∧ 1 - α / (m : ℝ) < 1 ∧
      (∀ n : ℕ,
        ∫ ω, wrEnergyProcess R₀ P x (n + 1) ω
            ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) ≤
          (1 - α / (m : ℝ)) *
            ∫ ω, wrEnergyProcess R₀ P x n ω
              ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)) ∧
      (∀ n : ℕ,
        ∫ ω, wrEnergyProcess R₀ P x n ω
            ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) ≤
          (1 - α / (m : ℝ)) ^ n * RCLike.re ⟪x, R₀ x⟫_ℂ) ∧
      (∀ᵐ ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum),
        Tendsto (fun n ↦ wrEnergyProcess R₀ P x n ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum),
        RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0) ∧
      wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum (wrExtinctionEvent R₀ P x) = 1 := by
  have hne : R₀ ≠ 0 := by
    rintro rfl
    simp at hx
  obtain ⟨hc_nn, hc_lt⟩ := rate_mem_Ico_of_hasLeakage hR₀ hne hP hLeak hq_sum
  exact ⟨hc_nn, hc_lt,
    integral_wrEnergyProcess_succ_le hR₀ hP hLeak x q hq_nonneg hq_sum,
    integral_wrEnergyProcess_le_of_pos hR₀ hP hLeak hx q hq_nonneg hq_sum,
    ae_tendsto_wrEnergyProcess_zero hR₀ hP hLeak x q hq_nonneg hq_sum,
    ae_re_inner_wrLimit_eq_zero hR₀ hP hLeak x q hq_nonneg hq_sum,
    wrEnergyMeasure_wrExtinctionEvent_eq_one hR₀ hP hLeak x q hq_nonneg hq_sum⟩

/-- **Uniform extinction theorem**: assuming `0 ≤ R₀` and uniform leakage `∃ α, HasLeakage R₀ P α`,
there exists a uniform contraction rate `0 ≤ c < 1` such that for every `x : H` (including
`re ⟪x, R₀ x⟫ = 0` and `R₀ = 0`), one has one-step expectation contraction, geometric decay
`E[M_n] ≤ c^n re ⟪x, R₀ x⟫`, almost-sure convergence `M_n(ω) → 0`, `re ⟪x, R_∞(ω) x⟫ = 0` almost
surely, and `ν_x(E_ext(x)) = 1`. -/
theorem thm_5_3_uniform_extinction {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hLeak : ∃ α, HasLeakage R₀ P α) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x : H,
      (∀ n : ℕ,
        ∫ ω, wrEnergyProcess R₀ P x (n + 1) ω
            ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) ≤
          c * ∫ ω, wrEnergyProcess R₀ P x n ω
            ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum)) ∧
      (∀ n : ℕ,
        ∫ ω, wrEnergyProcess R₀ P x n ω
            ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) ≤
          c ^ n * RCLike.re ⟪x, R₀ x⟫_ℂ) ∧
      (∀ᵐ ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum),
        Tendsto (fun n ↦ wrEnergyProcess R₀ P x n ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum),
        RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0) ∧
      wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum (wrExtinctionEvent R₀ P x) = 1 := by
  obtain ⟨α, hα⟩ := hLeak
  by_cases hne : R₀ = 0
  · subst hne
    refine ⟨0, le_rfl, one_pos, fun x ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · intro n
      simp [wrEnergyProcess_eq_zero_of_init_zero hP x]
    · intro n
      simp [wrEnergyProcess_eq_zero_of_init_zero hP x]
    · exact ae_tendsto_wrEnergyProcess_zero hR₀ hP hα x q hq_nonneg hq_sum
    · exact ae_re_inner_wrLimit_eq_zero hR₀ hP hα x q hq_nonneg hq_sum
    · exact wrEnergyMeasure_wrExtinctionEvent_eq_one hR₀ hP hα x q hq_nonneg hq_sum
  · obtain ⟨hc_nn, hc_lt⟩ := rate_mem_Ico_of_hasLeakage hR₀ hne hP hα hq_sum
    exact ⟨1 - α / (m : ℝ), hc_nn, hc_lt, fun x ↦
      ⟨integral_wrEnergyProcess_succ_le hR₀ hP hα x q hq_nonneg hq_sum,
        integral_wrEnergyProcess_le_of_ne_zero hR₀ hne hP hα x q hq_nonneg hq_sum,
        ae_tendsto_wrEnergyProcess_zero hR₀ hP hα x q hq_nonneg hq_sum,
        ae_re_inner_wrLimit_eq_zero hR₀ hP hα x q hq_nonneg hq_sum,
        wrEnergyMeasure_wrExtinctionEvent_eq_one hR₀ hP hα x q hq_nonneg hq_sum⟩⟩

end UniformExtinction

/-! ### 3. Splitting Specialization -/

section SplittingExtinction

variable {m : ℕ}

/-- **Splitting extinction corollary**: under `IsSplittingOnSupport R₀ P`, uniform leakage holds
with `α = 1`, yielding explicit rate `1 - 1 / m ∈ [0, 1)`, geometric expectation decay
`E[M_n] ≤ (1 - 1 / m)^n * re ⟪x, R₀ x⟫` for every `x : H`, and almost-sure extinction. -/
theorem cor_5_4_splitting_extinction {R₀ : H →L[ℂ] H} {P : Fin m → (H →L[ℂ] H)}
    (hR₀ : 0 ≤ R₀) (hP : ∀ j, IsStarProjection (P j))
    (hsplit : IsSplittingOnSupport R₀ P) (x : H) (q : Fin m → ℝ)
    (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1) :
    0 ≤ 1 - 1 / (m : ℝ) ∧ 1 - 1 / (m : ℝ) < 1 ∧
      (∀ n : ℕ,
        ∫ ω, wrEnergyProcess R₀ P x n ω
            ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum) ≤
          (1 - 1 / (m : ℝ)) ^ n * RCLike.re ⟪x, R₀ x⟫_ℂ) ∧
      (∀ᵐ ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum),
        Tendsto (fun n ↦ wrEnergyProcess R₀ P x n ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂(wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum),
        RCLike.re ⟪x, wrLimit R₀ P ω x⟫_ℂ = 0) ∧
      wrEnergyMeasure R₀ P x q hP hq_nonneg hq_sum (wrExtinctionEvent R₀ P x) = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := pos_natCast_of_sum_eq_one hq_sum
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by
    have hm_nat : 1 ≤ m := Nat.pos_of_ne_zero fun hm ↦ by subst hm; simp at hq_sum
    exact_mod_cast hm_nat
  have hc_nn : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm_pos]
    exact hm_ge_one
  have hc_lt : 1 - 1 / (m : ℝ) < 1 := sub_lt_self 1 (div_pos one_pos hm_pos)
  have hleak : HasLeakage R₀ P 1 := hsplit.hasLeakage_one
  refine ⟨hc_nn, hc_lt, ?_,
    ae_tendsto_wrEnergyProcess_zero hR₀ hP hleak x q hq_nonneg hq_sum,
    ae_re_inner_wrLimit_eq_zero hR₀ hP hleak x q hq_nonneg hq_sum,
    wrEnergyMeasure_wrExtinctionEvent_eq_one hR₀ hP hleak x q hq_nonneg hq_sum⟩
  intro n
  by_cases hne : R₀ = 0
  · subst hne
    simp [wrEnergyProcess_eq_zero_of_init_zero hP x]
  · exact integral_wrEnergyProcess_le_of_ne_zero hR₀ hne hP hleak x q hq_nonneg hq_sum n

end SplittingExtinction

/-! ### 4. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-commuting proper-subspace witness on `EuclideanSpace ℂ (Fin 3)`**: with non-commuting
rank-one projections `P 0` onto `span {e₀}`, `P 1` onto `span {e₀ + e₁}`, and `P 2` onto
`span {e₂}`, and `R₀ = (span {e₀, e₁}).starProjection`, uniform leakage holds with `α = 1 / 4`,
giving explicit geometric decay `(11 / 12)^n * re ⟪x, R₀ x⟫` and almost-sure extinction
`ν_x(E_ext(x)) = 1`. -/
theorem exists_wrUniformExtinction_noncommuting_witness :
    ∃ (K : Submodule ℂ (EuclideanSpace ℂ (Fin 3)))
      (P : Fin 3 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)))
      (x : EuclideanSpace ℂ (Fin 3)) (q : Fin 3 → ℝ)
      (hP : ∀ j, IsStarProjection (P j))
      (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1),
      K ≠ ⊥ ∧ K ≠ ⊤ ∧
      P 0 ∘L P 1 ≠ P 1 ∘L P 0 ∧
      P 2 ≠ 0 ∧
      HasLeakage K.starProjection P (1 / 4) ∧
      0 < RCLike.re ⟪x, K.starProjection x⟫_ℂ ∧
      (∀ n : ℕ,
        ∫ ω, wrEnergyProcess K.starProjection P x (n + 1) ω
            ∂(wrEnergyMeasure K.starProjection P x q hP hq_nonneg hq_sum) ≤
          (11 / 12 : ℝ) *
            ∫ ω, wrEnergyProcess K.starProjection P x n ω
              ∂(wrEnergyMeasure K.starProjection P x q hP hq_nonneg hq_sum)) ∧
      (∀ n : ℕ,
        ∫ ω, wrEnergyProcess K.starProjection P x n ω
            ∂(wrEnergyMeasure K.starProjection P x q hP hq_nonneg hq_sum) ≤
          (11 / 12 : ℝ) ^ n * RCLike.re ⟪x, K.starProjection x⟫_ℂ) ∧
      (∀ᵐ ω ∂(wrEnergyMeasure K.starProjection P x q hP hq_nonneg hq_sum),
        Tendsto (fun n ↦ wrEnergyProcess K.starProjection P x n ω) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂(wrEnergyMeasure K.starProjection P x q hP hq_nonneg hq_sum),
        RCLike.re ⟪x, wrLimit K.starProjection P ω x⟫_ℂ = 0) ∧
      wrEnergyMeasure K.starProjection P x q hP hq_nonneg hq_sum
        (wrExtinctionEvent K.starProjection P x) = 1 := by
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {e₀, e₁}
  let U₀ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {e₀}
  let U₁ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {e₀ + e₁}
  let U₂ : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {e₂}
  let P : Fin 3 → (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :=
    Fin.cons U₀.starProjection (Fin.cons U₁.starProjection (Fin.cons U₂.starProjection finZeroElim))
  have hP : ∀ j, IsStarProjection (P j) := fun j ↦ by
    fin_cases j <;> simp [P]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₂_norm : ‖e₂‖ = 1 := by simp [e₂]
  have he01_inner : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he20_inner : ⟪e₂, e₀⟫_ℂ = 0 := by simp [e₀, e₂, EuclideanSpace.inner_single_left]
  have he21_inner : ⟪e₂, e₁⟫_ℂ = 0 := by simp [e₁, e₂, EuclideanSpace.inner_single_left]
  have hnorm_sum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e₀ e₁ he01_inner
    rw [he₀_norm, he₁_norm, ← sq] at h
    linarith
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    have he0_mem : e₀ ∈ K := Submodule.subset_span (by simp)
    rw [hbot, Submodule.mem_bot] at he0_mem
    have hn := he₀_norm
    rw [he0_mem, norm_zero] at hn
    norm_num at hn
  have he2_orth : e₂ ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [inner_add_left, ha, hb, add_zero]) (fun c a _ ha ↦ by
      rw [inner_smul_left, ha, mul_zero]) hv
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz1
    · exact inner_eq_zero_symm.mpr he20_inner
    · rw [Set.mem_singleton_iff.mp hz1]
      exact inner_eq_zero_symm.mpr he21_inner
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have he2_mem : e₂ ∈ K := by rw [htop]; trivial
    have hzero : ⟪e₂, e₂⟫_ℂ = 0 := he2_orth e₂ he2_mem
    have hsq : ‖e₂‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) e₂, hzero, map_zero]
    rw [he₂_norm] at hsq
    norm_num at hsq
  have hP0_e1 : P 0 e₁ = 0 := by
    change U₀.starProjection e₁ = 0
    rw [Submodule.starProjection_unit_singleton ℂ he₀_norm e₁, he01_inner, zero_smul]
  have hP1_e1 : P 1 e₁ = (1 / 2 : ℂ) • (e₀ + e₁) := by
    change U₁.starProjection e₁ = (1 / 2 : ℂ) • (e₀ + e₁)
    rw [Submodule.starProjection_singleton ℂ e₁, inner_add_left, he01_inner, zero_add,
      inner_self_eq_norm_sq_to_K, he₁_norm, hnorm_sum_sq]
    norm_num
  have hnoncomm : P 0 ∘L P 1 ≠ P 1 ∘L P 0 := by
    intro hcomm
    have hval := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) ↦
      (T e₁) 0) hcomm
    have hlhs : ((P 0 ∘L P 1) e₁) 0 = 1 / 2 := by
      rw [ContinuousLinearMap.comp_apply, hP1_e1, map_smul]
      change ((1 / 2 : ℂ) • U₀.starProjection (e₀ + e₁)) 0 = 1 / 2
      rw [Submodule.starProjection_unit_singleton ℂ he₀_norm, inner_add_right,
        inner_self_eq_norm_sq_to_K, he₀_norm, he01_inner]
      simp [e₀]
    have hrhs : ((P 1 ∘L P 0) e₁) 0 = 0 := by
      rw [ContinuousLinearMap.comp_apply, hP0_e1, map_zero]
      simp
    rw [hlhs, hrhs] at hval
    norm_num at hval
  have hP2_ne : P 2 ≠ 0 := by
    intro h0
    have hval := congr($h0 e₂)
    have hp2 : P 2 e₂ = e₂ := by
      change U₂.starProjection e₂ = e₂
      exact U₂.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton e₂))
    rw [hp2, zero_apply] at hval
    have hn := he₂_norm
    rw [hval, norm_zero] at hn
    norm_num at hn
  have hsupp_eq : wrInitialSupport K.starProjection = K := by
    rw [wrInitialSupport_eq_ker_orthogonal (starProjection_nonneg K), Submodule.ker_starProjection,
      Submodule.orthogonal_orthogonal]
  have hleak : HasLeakage K.starProjection P (1 / 4) := by
    rw [hasLeakage_iff_sum_norm_sq hP (1 / 4)]
    refine ⟨by norm_num, fun v hv ↦ ?_⟩
    rw [hsupp_eq] at hv
    have hv2 : v 2 = 0 := by
      have hinner : ⟪e₂, v⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal K e₂).mp he2_orth v hv)
      simpa [e₂, EuclideanSpace.inner_single_left] using hinner
    have hv_norm : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hv2, norm_zero, zero_pow two_ne_zero,
        add_zero]
    have hP0_norm : ‖P 0 v‖ ^ 2 = ‖v 0‖ ^ 2 := by
      change ‖U₀.starProjection v‖ ^ 2 = ‖v 0‖ ^ 2
      rw [Submodule.starProjection_unit_singleton ℂ he₀_norm v, norm_smul, he₀_norm, mul_one]
      congr 2
      simp [e₀, EuclideanSpace.inner_single_left]
    have hP1_norm : ‖P 1 v‖ ^ 2 = (1 / 2 : ℝ) * ‖v 0 + v 1‖ ^ 2 := by
      change ‖U₁.starProjection v‖ ^ 2 = (1 / 2 : ℝ) * ‖v 0 + v 1‖ ^ 2
      rw [Submodule.starProjection_singleton ℂ v, hnorm_sum_sq, norm_smul, mul_pow, norm_div,
        RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
      have hinner_v : ⟪e₀ + e₁, v⟫_ℂ = v 0 + v 1 := by
        rw [inner_add_left]
        simp [e₀, e₁, EuclideanSpace.inner_single_left]
      rw [hinner_v, hnorm_sum_sq]
      ring
    have hP2_norm : ‖P 2 v‖ ^ 2 = 0 := by
      change ‖U₂.starProjection v‖ ^ 2 = 0
      rw [Submodule.starProjection_unit_singleton ℂ he₂_norm v]
      have hinner2 : ⟪e₂, v⟫_ℂ = 0 := by simpa [e₂, EuclideanSpace.inner_single_left] using hv2
      rw [hinner2, zero_smul, norm_zero, zero_pow two_ne_zero]
    have hcomb : ‖v 0 + (1 / 2 : ℂ) * v 1‖ ^ 2 + (1 / 4 : ℝ) * ‖v 0‖ ^ 2 =
        ‖v 0‖ ^ 2 + (1 / 2 : ℝ) * ‖v 0 + v 1‖ ^ 2 -
          (1 / 4 : ℝ) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul]
      norm_num [Complex.normSq_ofNat]
      ring
    have hnonneg : 0 ≤ ‖v 0 + (1 / 2 : ℂ) * v 1‖ ^ 2 + (1 / 4 : ℝ) * ‖v 0‖ ^ 2 := by positivity
    rw [Fin.sum_univ_three, hP0_norm, hP1_norm, hP2_norm, hv_norm]
    exact ⟨by linarith, by
      have hcs : ‖v 0 + v 1‖ ^ 2 ≤ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
        have hpara : ‖v 0 + v 1‖ ^ 2 + ‖v 0 - v 1‖ ^ 2 = 2 * ‖v 0‖ ^ 2 + 2 * ‖v 1‖ ^ 2 := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
          ring
        linarith [sq_nonneg ‖v 0 - v 1‖]
      nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]⟩
  let q : Fin 3 → ℝ := fun _ ↦ 1 / 3
  have hq_nonneg : ∀ j, 0 ≤ q j := fun _ ↦ by norm_num [q]
  have hq_sum : ∑ j : Fin 3, q j = 1 := by norm_num [q, Fin.sum_univ_three]
  have he1_mem : e₁ ∈ K := Submodule.subset_span (by simp)
  have hx_pos : 0 < RCLike.re ⟪e₁, K.starProjection e₁⟫_ℂ := by
    rw [K.starProjection_eq_self_iff.mpr he1_mem, ← norm_sq_eq_re_inner (𝕜 := ℂ) e₁, he₁_norm]
    norm_num
  have hthm := thm_5_3_uniform_extinction_explicit (starProjection_nonneg K) hP hleak hx_pos
    q hq_nonneg hq_sum
  have hrate : (1 : ℝ) - (1 / 4 : ℝ) / ((3 : ℕ) : ℝ) = 11 / 12 := by norm_num
  refine ⟨K, P, e₁, q, hP, hq_nonneg, hq_sum, hK_ne_bot, hK_ne_top, hnoncomm, hP2_ne, hleak,
    hx_pos, ?_, ?_, hthm.2.2.2.2.1, hthm.2.2.2.2.2.1, hthm.2.2.2.2.2.2⟩
  · simpa only [hrate] using hthm.2.2.1
  · simpa only [hrate] using hthm.2.2.2.1

/-- **Sharpness counterexample without `HasLeakage`**: on `EuclideanSpace ℂ (Fin 2)` with `R₀ = 1`,
`U = span {e₀}`, `P = ![U.starProjection, U.starProjection]`, and `x = e₁`, we have
`0 < re ⟪x, 1 x⟫ = 1`, `∀ α, ¬ HasLeakage 1 P α`, the residual energy `M_n(ω)` stays constantly
`1` along every branch, and `ν_x(E_ext(x)) = 0` for every fallback distribution `q`. -/
theorem exists_not_wrExtinction_without_leakage :
    ∃ (P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (x : EuclideanSpace ℂ (Fin 2))
      (hP : ∀ j, IsStarProjection (P j)),
      0 ≤ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      P 0 ≠ 0 ∧ P 1 ≠ 0 ∧
      RCLike.re ⟪x, (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) x⟫_ℂ = 1 ∧
      0 < RCLike.re ⟪x, (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) x⟫_ℂ ∧
      (∀ α : ℝ, ¬ HasLeakage (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P α) ∧
      (∀ (ω : ℕ → Fin 2) (n : ℕ),
        wrEnergyProcess (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P x n ω =
          1) ∧
      (∀ ω : ℕ → Fin 2,
        RCLike.re ⟪x,
          wrLimit (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P ω x⟫_ℂ = 1) ∧
      (∀ (q : Fin 2 → ℝ) (hq_nonneg : ∀ j, 0 ≤ q j) (hq_sum : ∑ j, q j = 1),
        wrEnergyMeasure (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
          P x q hP hq_nonneg hq_sum (wrExtinctionEvent 1 P x) = 0) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {e₀}
  let P : Fin 2 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    Fin.cons U.starProjection (Fin.cons U.starProjection finZeroElim)
  have hP : ∀ j, IsStarProjection (P j) := fun j ↦ by
    fin_cases j <;> simp [P]
  have hOne_pos : 0 ≤ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he01_inner : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hUe1 : U.starProjection e₁ = 0 := by
    rw [Submodule.starProjection_unit_singleton ℂ he₀_norm e₁, he01_inner, zero_smul]
  have hPj_ne (j : Fin 2) : P j ≠ 0 := by
    intro hj
    have hval := congr($hj e₀)
    have hpj : P j e₀ = e₀ := by
      have hP_eq : P j = U.starProjection := by fin_cases j <;> rfl
      rw [hP_eq]
      exact U.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton e₀))
    rw [hpj, zero_apply] at hval
    have hn := he₀_norm
    rw [hval, norm_zero] at hn
    norm_num at hn
  have hP0_ne : P 0 ≠ 0 := hPj_ne 0
  have hP1_ne : P 1 ≠ 0 := hPj_ne 1
  have hx_eq : RCLike.re ⟪e₁, (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      e₁⟫_ℂ = 1 := by
    rw [one_apply_eq_self, ← norm_sq_eq_re_inner (𝕜 := ℂ) e₁, he₁_norm, one_pow]
  have hx_pos : 0 < RCLike.re ⟪e₁, (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      e₁⟫_ℂ := by
    rw [hx_eq]
    norm_num
  have hno_leak :
      ∀ α : ℝ, ¬ HasLeakage (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P α := by
    intro α hleak
    have he1_mem : e₁ ∈
        wrInitialSupport (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
      rw [wrInitialSupport_eq_ker_orthogonal hOne_pos, Submodule.mem_orthogonal]
      intro u hu
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, one_apply_eq_self] at hu
      rw [hu, inner_zero_left]
    have hbound := (hasLeakage_iff _ P α).mp hleak
    have hineq := hbound.2 e₁ he1_mem
    have hPj_e1 : ∀ j : Fin 2, P j e₁ = 0 := fun j ↦ by
      fin_cases j <;> exact hUe1
    simp only [Fin.sum_univ_two, hPj_e1, inner_zero_right, map_zero, add_zero, he₁_norm,
      one_pow, mul_one] at hineq
    linarith [hbound.1]
  have hres_succ : ∀ (ω : ℕ → Fin 2) (n : ℕ),
      wrBranchResidual (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P ω (n + 1) =
        1 - U.starProjection := by
    intro ω n
    have hQ : IsStarProjection U.starProjection := by simp
    have hQsub : IsStarProjection (1 - U.starProjection) := hQ.one_sub
    have hP_eq : ∀ j : Fin 2, P j = U.starProjection := fun j ↦ by
      fin_cases j <;> rfl
    induction n with
    | zero =>
      rw [wrBranchResidual_succ, wrBranchResidual_zero, hP_eq (ω 0), wrStep_def,
        ContinuousLinearMap.posSqrt_one]
      ext v
      simp
    | succ n ih =>
      rw [wrBranchResidual_succ, ih, hP_eq (ω (n + 1)), wrStep_def,
        ContinuousLinearMap.posSqrt_of_isStarProjection hQsub]
      change (1 - U.starProjection) * ((1 - U.starProjection) * (1 - U.starProjection)) =
        1 - U.starProjection
      rw [hQsub.isIdempotentElem.eq, hQsub.isIdempotentElem.eq]
  have hproc_eq : ∀ (ω : ℕ → Fin 2) (n : ℕ),
      wrEnergyProcess (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P e₁ n ω =
        1 := by
    intro ω n
    rw [wrEnergyProcess_def]
    cases n with
    | zero =>
      rw [wrBranchResidual_zero]
      exact hx_eq
    | succ n =>
      rw [hres_succ ω n, sub_apply, one_apply_eq_self, hUe1, sub_zero,
        ← norm_sq_eq_re_inner (𝕜 := ℂ) e₁, he₁_norm, one_pow]
  have hlim_apply (ω : ℕ → Fin 2) :
      wrLimit (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P ω e₁ = e₁ := by
    have hsot : Tendsto (fun n : ℕ ↦ wrBranchResidual 1 P ω (n + 1) e₁) atTop
        (𝓝 (wrLimit 1 P ω e₁)) :=
      (tendsto_wrBranchResidual_sot hOne_pos hP ω e₁).comp (tendsto_add_atTop_nat 1)
    have hconst : (fun n : ℕ ↦ wrBranchResidual 1 P ω (n + 1) e₁) = fun _ ↦ e₁ := by
      ext n
      rw [hres_succ ω n, sub_apply, one_apply_eq_self, hUe1, sub_zero]
    rw [hconst] at hsot
    exact (tendsto_nhds_unique tendsto_const_nhds hsot).symm
  have hlim_re (ω : ℕ → Fin 2) :
      RCLike.re ⟪e₁,
        wrLimit (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) P ω e₁⟫_ℂ = 1 := by
    rw [hlim_apply ω, ← norm_sq_eq_re_inner (𝕜 := ℂ) e₁, he₁_norm, one_pow]
  refine ⟨P, e₁, hP, hOne_pos, hP0_ne, hP1_ne, hx_eq, hx_pos, hno_leak, hproc_eq, hlim_re,
    fun q hq_nonneg hq_sum ↦ ?_⟩
  have hemp : wrExtinctionEvent (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      P e₁ = ∅ := by
    ext ω
    simp [mem_wrExtinctionEvent_iff, hlim_re ω]
  rw [hemp, measure_empty]

end Witnesses

end Papers.arxiv_2601_00349
