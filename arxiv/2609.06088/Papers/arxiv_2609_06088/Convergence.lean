module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Nang Thieu, "Dynamical Systems and Nonconvex Quadratic Programs", arXiv:2609.06088
(2026-09-05), https://arxiv.org/abs/2609.06088. Original paper copyright (c) 2026 Nguyen Nang
Thieu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_06088.Preliminaries

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences

/-!
# Asymptotic Convergence of the Projected Dynamical System to the KKT Set

Formalization of Theorem 1 (`thm1`) and Corollary 1 (`cor1`) of Nguyen Nang Thieu's
*Dynamical Systems and Nonconvex Quadratic Programs* (`arXiv:2609.06088`, 2026-09-05).

## Main declarations

* `Papers.arxiv_2609_06088.iqpTrajectory_deriv_norm_sq_add_inner_le_zero`: differential
  Lyapunov-descent
  inequality $\rho \eta \|\dot{x}(t)\|^2 + \langle Q x(t) + q, \dot{x}(t) \rangle \le 0$ for
  $t \ge 0$.
* `Papers.arxiv_2609_06088.iqpTrajectory_tendsto_kktSet`: asymptotic convergence to the KKT set,
  locking onto a
  single polyhedral connected component $\Omega \subseteq C_*$, and full trajectory convergence
  when $C_*$ is finite (Theorem 1).
* `Papers.arxiv_2609_06088.iqpTrajectory_subseq_tendsto_of_isBounded`: subsequence convergence to
  a KKT point
  when the feasible polyhedron $C$ is bounded (Corollary 1).

## Source correspondence

* `Thieu_p3_260828_arxiv.tex` (`arXiv:2609.06088`, 2026-09-05),
  Section 3 (`Sect-3`):
  - Theorem `\ref{thm1}` (`\eqref{convergence_1}`, `\eqref{convergence_1a}`):
    `Papers.arxiv_2609_06088.iqpTrajectory_tendsto_kktSet`.
  - Corollary `\ref{cor1}`: `Papers.arxiv_2609_06088.iqpTrajectory_subseq_tendsto_of_isBounded`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_06088

section Convergence

variable {m n : ℕ}

/-- Pointwise Lyapunov-descent inequality `\eqref{dynamic_sys_A32}` along the feasible trajectory:
for `η > 0`, `ρ > 0`, `x₀ ∈ iqpFeasible A b`, and all `t ≥ 0`,
`ρ * η * ‖x'(t)‖ ^ 2 + ⟪Q x(t) + q, x'(t)⟫ ≤ 0`. -/
theorem iqpTrajectory_deriv_norm_sq_add_inner_le_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ iqpFeasible A b)
    {t : ℝ} (ht : 0 ≤ t) :
    let x := iqpTrajectory Q q A b hC η ρ x₀
    let x' := iqpFlowField Q q A b hC η ρ (x t)
    ρ * η * ‖x'‖ ^ 2 + ⟪Q.toEuclideanLin (x t) + q, x'⟫_ℝ ≤ 0 := by
  dsimp only
  set x := iqpTrajectory Q q A b hC η ρ x₀
  set x' := iqpFlowField Q q A b hC η ρ (x t)
  have hx_mem : x t ∈ iqpFeasible A b :=
    iqpFeasible_flow_invariant Q q A b hC hη ρ hx₀ t ht
  set p := iqpProj A b hC (x t - ρ⁻¹ • (Q.toEuclideanLin (x t) + q))
  have hp_eq : p = x t + η • x' := by
    dsimp [x', iqpFlowField_def, p]
    rw [smul_smul, mul_inv_cancel₀ hη.ne', one_smul]
    abel
  have hvi := inner_iqpProj_le_zero A b hC (x t - ρ⁻¹ • (Q.toEuclideanLin (x t) + q)) hx_mem
  change ⟪x t - ρ⁻¹ • (Q.toEuclideanLin (x t) + q) - p, x t - p⟫_ℝ ≤ 0 at hvi
  rw [hp_eq] at hvi
  have h1 : x t - ρ⁻¹ • (Q.toEuclideanLin (x t) + q) - (x t + η • x') =
      -(η • x' + ρ⁻¹ • (Q.toEuclideanLin (x t) + q)) := by abel
  have h2 : x t - (x t + η • x') = -(η • x') := by abel
  rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg, inner_add_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at hvi
  have hmul := mul_le_mul_of_nonneg_left hvi (div_pos hρ hη).le
  have heq : (ρ / η) * (η * (η * ‖x'‖ ^ 2) + ρ⁻¹ * (η * ⟪Q.toEuclideanLin (x t) + q, x'⟫_ℝ)) =
      ρ * η * ‖x'‖ ^ 2 + ⟪Q.toEuclideanLin (x t) + q, x'⟫_ℝ := by
    field_simp [hη.ne', hρ.ne']
  rw [mul_zero] at hmul
  linarith

private lemma hasDerivAt_iqpObj_trajectory {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) (η ρ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ iqpObj Q q (iqpTrajectory Q q A b hC η ρ x₀ s))
      ⟪Q.toEuclideanLin (iqpTrajectory Q q A b hC η ρ x₀ t) + q,
        iqpFlowField Q q A b hC η ρ (iqpTrajectory Q q A b hC η ρ x₀ t)⟫_ℝ t := by
  have h1 := (hasGradientAt_iqpObj hQ q (iqpTrajectory Q q A b hC η ρ x₀ t)).hasFDerivAt
  have h2 := hasDerivAt_iqpTrajectory Q q A b hC η ρ x₀ t
  have hcomp := h1.comp_hasDerivAt t h2
  simp only [InnerProductSpace.toDual_apply_apply] at hcomp
  exact hcomp

/-- **Theorem 1** (`thm1`): under symmetry of `Q`, `η > 0`, `ρ > 0`, boundedness below of
`iqpObj Q q` on `iqpFeasible A b`, and `x₀ ∈ iqpFeasible A b`:
1. `Metric.infDist (x t) (iqpKKTSet Q q A b) → 0` as `t → +∞`;
2. there exists a closed polyhedral-union connected component `Ω` of `iqpKKTSet Q q A b` such that
   `Metric.infDist (x t) Ω → 0` as `t → +∞`;
3. if `iqpKKTSet Q q A b` is finite, then `x t → xBar` for some `xBar ∈ iqpKKTSet Q q A b`. -/
theorem iqpTrajectory_tendsto_kktSet {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hbdd : BddBelow (iqpObj Q q '' iqpFeasible A b))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ iqpFeasible A b) :
    let x := iqpTrajectory Q q A b hC η ρ x₀
    let Cstar := iqpKKTSet Q q A b
    Tendsto (fun t ↦ Metric.infDist (x t) Cstar) atTop (𝓝 0) ∧
    (∃ Ω : Set (EuclideanSpace ℝ (Fin n)),
      (∃ xStar ∈ Cstar, Ω = connectedComponentIn Cstar xStar) ∧
      IsClosed Ω ∧
      (∃ sΩ : Finset (Set (EuclideanSpace ℝ (Fin n))),
        (∀ P ∈ sΩ, TauCeti.IsConvexPolyhedron P) ∧ Ω = ⋃ P ∈ sΩ, P) ∧
      Tendsto (fun t ↦ Metric.infDist (x t) Ω) atTop (𝓝 0)) ∧
    (Cstar.Finite → ∃ xBar ∈ Cstar, Tendsto x atTop (𝓝 xBar)) := by
  dsimp only
  set x := iqpTrajectory Q q A b hC η ρ x₀
  set x' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ iqpFlowField Q q A b hC η ρ (x t)
  set Cstar := iqpKKTSet Q q A b
  have hx_cont : Continuous x := continuous_iqpTrajectory Q q A b hC η ρ x₀
  have hx'_cont : Continuous x' :=
    (lipschitzWith_iqpFlowField Q q A b hC η ρ).continuous.comp hx_cont
  have hx'sq_cont : Continuous fun t ↦ ‖x' t‖ ^ 2 := hx'_cont.norm.pow 2
  set vStar : ℝ := sInf (iqpObj Q q '' iqpFeasible A b)
  have hM_bound : ∀ t ≥ (0 : ℝ),
      ∫ s in (0 : ℝ)..t, ‖x' s‖ ^ 2 ≤ (iqpObj Q q x₀ - vStar) / (ρ * η) := by
    intro t ht
    have hgrad_cont : Continuous fun s ↦ ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ := by
      have h1 : Continuous fun s ↦ Q.toEuclideanLin.toContinuousLinearMap (x s) + q :=
        (Q.toEuclideanLin.toContinuousLinearMap.continuous.comp hx_cont).add continuous_const
      exact h1.inner hx'_cont
    have hcomb_int : IntervalIntegrable
        (fun s ↦ ρ * η * ‖x' s‖ ^ 2 + ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ) volume 0 t :=
      ((continuous_const.mul hx'sq_cont).add hgrad_cont).intervalIntegrable 0 t
    have hint_comb : ∫ s in (0 : ℝ)..t,
        (ρ * η * ‖x' s‖ ^ 2 + ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ) ≤ 0 := by
      simpa using intervalIntegral.integral_mono_on ht hcomb_int
        (continuous_const.intervalIntegrable 0 t) fun s hs ↦
        iqpTrajectory_deriv_norm_sq_add_inner_le_zero Q q A b hC hη hρ hx₀ hs.1
    have hint_grad : ∫ s in (0 : ℝ)..t, ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ =
        iqpObj Q q (x t) - iqpObj Q q x₀ := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_iqpObj_trajectory hQ q A b hC η ρ x₀ s)
        (hgrad_cont.intervalIntegrable 0 t)
      simpa [x, iqpTrajectory_zero] using hftc
    have hint_add : ∫ s in (0 : ℝ)..t,
        (ρ * η * ‖x' s‖ ^ 2 + ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ) =
        ρ * η * (∫ s in (0 : ℝ)..t, ‖x' s‖ ^ 2) + (iqpObj Q q (x t) - iqpObj Q q x₀) := by
      have h1 : IntervalIntegrable (fun s ↦ ρ * η * ‖x' s‖ ^ 2) volume 0 t :=
        (continuous_const.mul hx'sq_cont).intervalIntegrable 0 t
      have h2 : IntervalIntegrable (fun s ↦ ⟪Q.toEuclideanLin (x s) + q, x' s⟫_ℝ) volume 0 t :=
        hgrad_cont.intervalIntegrable 0 t
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul, hint_grad]
    have hv : vStar ≤ iqpObj Q q (x t) :=
      csInf_le hbdd ⟨x t, iqpFeasible_flow_invariant Q q A b hC hη ρ hx₀ t ht, rfl⟩
    have hle : ρ * η * (∫ s in (0 : ℝ)..t, ‖x' s‖ ^ 2) ≤ iqpObj Q q x₀ - vStar := by
      linarith
    exact (le_div_iff₀' (mul_pos hρ hη)).mpr hle
  set M : ℝ := (iqpObj Q q x₀ - vStar) / (ρ * η) + 1
  have hM_pos : 0 < M := by
    have h0 : (0 : ℝ) ≤ ∫ s in (0 : ℝ)..0, ‖x' s‖ ^ 2 := by simp
    linarith [hM_bound 0 le_rfl]
  have hint_sq_Ioi : IntegrableOn (fun t ↦ ‖x' t‖ ^ 2) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded M 0
      (fun t ↦ hx'sq_cont.integrableOn_Ioc) tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have heq : ∫ s in (0 : ℝ)..t, ‖‖x' s‖ ^ 2‖ = ∫ s in (0 : ℝ)..t, ‖x' s‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (∫ s in (0 : ℝ)..t, ‖‖x' s‖ ^ 2‖) ≤ M
    rw [heq]
    exact (hM_bound t ht).trans (by linarith)
  have hint_sq_Ici : IntegrableOn (fun t ↦ ‖x' t‖ ^ 2) (Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_sq_Ioi
  have hx_dist : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      ‖x t - x s‖ ≤ Real.sqrt M * Real.sqrt (t - s) := by
    intro s t hs hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · simp
    · have hsub_eq : x t - x s = ∫ τ in s..t, x' τ := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ _ ↦ hasDerivAt_iqpTrajectory Q q A b hC η ρ x₀ τ)
          (hx'_cont.intervalIntegrable s t)
        exact hftc.symm
      have hnorm_int : ‖x t - x s‖ ≤ ∫ τ in s..t, ‖x' τ‖ := by
        rw [hsub_eq]
        exact intervalIntegral.norm_integral_le_integral_norm hst
      have hts_pos : 0 < t - s := sub_pos.mpr hlt
      set c : ℝ := Real.sqrt (M / (t - s))
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hM_pos hts_pos)
      have hc_sq : c ^ 2 = M / (t - s) := Real.sq_sqrt (div_pos hM_pos hts_pos).le
      have ham : ∫ τ in s..t, (2 * c * ‖x' τ‖) ≤ ∫ τ in s..t, (c ^ 2 + ‖x' τ‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hst
          ((continuous_const.mul hx'_cont.norm).intervalIntegrable s t)
          ((continuous_const.add hx'sq_cont).intervalIntegrable s t) fun τ _ ↦ ?_
        nlinarith [sq_nonneg (c - ‖x' τ‖)]
      have hlhs : ∫ τ in s..t, (2 * c * ‖x' τ‖) = 2 * c * ∫ τ in s..t, ‖x' τ‖ :=
        intervalIntegral.integral_const_mul _ _
      have hrhs_c : ∫ _ in s..t, c ^ 2 = (t - s) * c ^ 2 := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      have hsq_le : ∫ τ in s..t, ‖x' τ‖ ^ 2 ≤ M := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hx'sq_cont.intervalIntegrable (μ := volume) 0 s)
          (hx'sq_cont.intervalIntegrable (μ := volume) s t)
        have h0s_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, ‖x' τ‖ ^ 2 :=
          intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _
        have h0t_le : ∫ τ in (0 : ℝ)..t, ‖x' τ‖ ^ 2 ≤ M :=
          (hM_bound t (hs.trans hst)).trans (by linarith)
        linarith
      have hrhs : ∫ τ in s..t, (c ^ 2 + ‖x' τ‖ ^ 2) ≤ 2 * M := by
        rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable s t)
            (hx'sq_cont.intervalIntegrable s t), hrhs_c, hc_sq,
          mul_div_cancel₀ _ hts_pos.ne']
        linarith
      have h2c : c * ∫ τ in s..t, ‖x' τ‖ ≤ M := by linarith
      have hint_le : ∫ τ in s..t, ‖x' τ‖ ≤ Real.sqrt M * Real.sqrt (t - s) := by
        have hsqrt_prod : c * Real.sqrt (t - s) = Real.sqrt M := by
          dsimp [c]
          rw [← Real.sqrt_mul (div_pos hM_pos hts_pos).le, div_mul_cancel₀ _ hts_pos.ne']
        have hdiv : ∫ τ in s..t, ‖x' τ‖ ≤ M / c := (le_div_iff₀' hc_pos).mpr h2c
        refine hdiv.trans_eq ?_
        rw [div_eq_iff hc_pos.ne']
        calc M = Real.sqrt M * Real.sqrt M := (Real.mul_self_sqrt hM_pos.le).symm
          _ = Real.sqrt M * (c * Real.sqrt (t - s)) := by rw [hsqrt_prod]
          _ = Real.sqrt M * Real.sqrt (t - s) * c := by ring
      exact hnorm_int.trans hint_le
  set L : ℝ := |η|⁻¹ * (|ρ|⁻¹ * ‖Q‖ + 2)
  have hx'_uc : UniformContinuousOn x' (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    have hL_nn : 0 ≤ L := by positivity
    refine ⟨(ε / ((L + 1) * Real.sqrt M)) ^ 2, by positivity, fun s hs t ht hst ↦ ?_⟩
    have hst' : |t - s| < (ε / ((L + 1) * Real.sqrt M)) ^ 2 := by
      simpa [Real.dist_eq, abs_sub_comm] using hst
    have hholder : ‖x' t - x' s‖ ≤ L * (Real.sqrt M * Real.sqrt |t - s|) := by
      have hlip := (lipschitzWith_iqpFlowField Q q A b hC η ρ).dist_le_mul (x t) (x s)
      rw [Real.coe_toNNReal _ hL_nn, dist_eq_norm, dist_eq_norm] at hlip
      have hxt : ‖x t - x s‖ ≤ Real.sqrt M * Real.sqrt |t - s| := by
        rcases le_total s t with hle | hle
        · simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hx_dist s t hs hle
        · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          exact hx_dist t s ht hle
      exact hlip.trans (mul_le_mul_of_nonneg_left hxt hL_nn)
    have hsqrt : Real.sqrt |t - s| < ε / ((L + 1) * Real.sqrt M) := by
      calc Real.sqrt |t - s|
          < Real.sqrt ((ε / ((L + 1) * Real.sqrt M)) ^ 2) :=
            Real.sqrt_lt_sqrt (abs_nonneg _) hst'
        _ = ε / ((L + 1) * Real.sqrt M) := Real.sqrt_sq (by positivity)
    have hmul : L * (Real.sqrt M * Real.sqrt |t - s|) < ε := by
      have h1 : L * (Real.sqrt M * Real.sqrt |t - s|) ≤
          L * (Real.sqrt M * (ε / ((L + 1) * Real.sqrt M))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt.le (Real.sqrt_nonneg _)) hL_nn
      have h2 : L * (Real.sqrt M * (ε / ((L + 1) * Real.sqrt M))) = (L / (L + 1)) * ε := by
        have hM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
        field_simp [hM_ne]
      have h3 : (L / (L + 1)) * ε < 1 * ε :=
        mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hε
      linarith
    rw [dist_eq_norm, norm_sub_rev]
    exact hholder.trans_lt hmul
  have hx'_bdd : ∃ B > 0, ∀ t ∈ Ici (0 : ℝ), ‖x' t‖ ≤ B := by
    obtain ⟨δ₀, hδ₀_pos, huc₀⟩ := Metric.uniformContinuousOn_iff.mp hx'_uc 1 one_pos
    have hsq_bdd : ∀ t ∈ Ici (0 : ℝ), ‖x' t‖ ^ 2 ≤ 4 * M / δ₀ + 2 := by
      intro t ht
      have hclose : ∀ s ∈ Icc t (t + δ₀ / 2), ‖x' t‖ ≤ ‖x' s‖ + 1 := fun s hs ↦ by
        have hdist : dist s t < δ₀ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2]
        have hs0 : s ∈ Ici (0 : ℝ) := ht.trans hs.1
        have h1 : ‖x' s - x' t‖ < 1 := by simpa [dist_eq_norm] using huc₀ s hs0 t ht hdist
        have h2 : ‖x' t‖ ≤ ‖x' s‖ + ‖x' s - x' t‖ := by
          calc ‖x' t‖ = ‖x' s - (x' s - x' t)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖x' s‖ + ‖x' s - x' t‖ := norm_sub_le _ _
        linarith
      have hsq_pt : ∀ s ∈ Icc t (t + δ₀ / 2), ‖x' t‖ ^ 2 ≤ 2 * ‖x' s‖ ^ 2 + 2 := fun s hs ↦ by
        have h1 := hclose s hs
        nlinarith [norm_nonneg (x' s), norm_nonneg (x' t), sq_nonneg (‖x' s‖ - 1)]
      have hint_le : (δ₀ / 2) * ‖x' t‖ ^ 2 ≤ 2 * M + 2 * (δ₀ / 2) := by
        have hle_int : ∫ _ in t..(t + δ₀ / 2), ‖x' t‖ ^ 2 ≤
            ∫ s in t..(t + δ₀ / 2), (2 * ‖x' s‖ ^ 2 + 2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (continuous_const.intervalIntegrable _ _)
            (((continuous_const.mul hx'sq_cont).add continuous_const).intervalIntegrable _ _)
            hsq_pt
        have hlhs : ∫ _ in t..(t + δ₀ / 2), ‖x' t‖ ^ 2 = (δ₀ / 2) * ‖x' t‖ ^ 2 := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
        have hrhs : ∫ s in t..(t + δ₀ / 2), (2 * ‖x' s‖ ^ 2 + 2) =
            2 * (∫ s in t..(t + δ₀ / 2), ‖x' s‖ ^ 2) + 2 * (δ₀ / 2) := by
          have h1 : IntervalIntegrable (fun s ↦ 2 * ‖x' s‖ ^ 2) volume t (t + δ₀ / 2) :=
            (continuous_const.mul hx'sq_cont).intervalIntegrable _ _
          have h2 : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume t (t + δ₀ / 2) :=
            continuous_const.intervalIntegrable _ _
          rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const]
          simp [smul_eq_mul]; ring
        have hpiece_le : ∫ s in t..(t + δ₀ / 2), ‖x' s‖ ^ 2 ≤ M := by
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hx'sq_cont.intervalIntegrable (μ := volume) 0 t)
            (hx'sq_cont.intervalIntegrable (μ := volume) t (t + δ₀ / 2))
          have h0t_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖x' s‖ ^ 2 :=
            intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
          have h0td_le : ∫ s in (0 : ℝ)..(t + δ₀ / 2), ‖x' s‖ ^ 2 ≤ M :=
            (hM_bound (t + δ₀ / 2) (by linarith [show 0 ≤ t from ht])).trans (by linarith)
          linarith
        linarith
      have hdiv := (div_le_div_iff_of_pos_right (half_pos hδ₀_pos)).mpr hint_le
      calc ‖x' t‖ ^ 2
          = ((δ₀ / 2) * ‖x' t‖ ^ 2) / (δ₀ / 2) :=
            (mul_div_cancel_left₀ _ (half_pos hδ₀_pos).ne').symm
        _ ≤ (2 * M + 2 * (δ₀ / 2)) / (δ₀ / 2) := hdiv
        _ = 4 * M / δ₀ + 2 := by field_simp [hδ₀_pos.ne']; ring
    refine ⟨Real.sqrt (4 * M / δ₀ + 2) + 1, by positivity, fun t ht ↦ ?_⟩
    have h1 : ‖x' t‖ ≤ Real.sqrt (4 * M / δ₀ + 2) :=
      Real.le_sqrt_of_sq_le (hsq_bdd t ht)
    linarith
  obtain ⟨B, hB_pos, hB⟩ := hx'_bdd
  have hx'sq_uc : UniformContinuousOn (fun t ↦ ‖x' t‖ ^ 2) (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, huc⟩ :=
      Metric.uniformContinuousOn_iff.mp hx'_uc (ε / (2 * B)) (div_pos hε (by positivity))
    refine ⟨δ, hδ_pos, fun s hs t ht hst ↦ ?_⟩
    have hdiff_norm : |‖x' s‖ - ‖x' t‖| < ε / (2 * B) := by
      have h1 : |‖x' s‖ - ‖x' t‖| ≤ ‖x' s - x' t‖ := abs_norm_sub_norm_le _ _
      have h2 : ‖x' s - x' t‖ < ε / (2 * B) := by simpa [dist_eq_norm] using huc s hs t ht hst
      exact h1.trans_lt h2
    have hsum_bd : ‖x' s‖ + ‖x' t‖ ≤ 2 * B := by linarith [hB s hs, hB t ht]
    have hsq_diff : |‖x' s‖ ^ 2 - ‖x' t‖ ^ 2| = (‖x' s‖ + ‖x' t‖) * |‖x' s‖ - ‖x' t‖| := by
      rw [show ‖x' s‖ ^ 2 - ‖x' t‖ ^ 2 = (‖x' s‖ + ‖x' t‖) * (‖x' s‖ - ‖x' t‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [Real.dist_eq, hsq_diff]
    calc (‖x' s‖ + ‖x' t‖) * |‖x' s‖ - ‖x' t‖|
        ≤ (2 * B) * |‖x' s‖ - ‖x' t‖| :=
          mul_le_mul_of_nonneg_right hsum_bd (abs_nonneg _)
      _ < (2 * B) * (ε / (2 * B)) := mul_lt_mul_of_pos_left hdiff_norm (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hx'sq_tendsto : Tendsto (fun t ↦ ‖x' t‖ ^ 2) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hint_sq_Ici hx'sq_uc
  have hx'_norm_tendsto : Tendsto (fun t ↦ ‖x' t‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (‖x' t‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hx'sq_tendsto
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hCstar_ne : Cstar.Nonempty := by
    obtain ⟨x_init, hx_init⟩ := hC
    have hne_poly : ((-A).halfspacePolyhedron (-b)).Nonempty := by
      refine ⟨x_init.ofLp, ?_⟩
      rw [Matrix.mem_halfspacePolyhedron_iff]
      intro i
      simpa [neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hx_init i
    have hbdd_qp : BddBelow (Optimization.qpObj Q q.ofLp '' (-A).halfspacePolyhedron (-b)) := by
      obtain ⟨L, hL⟩ := hbdd
      refine ⟨L, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      have hpC : WithLp.toLp 2 p ∈ iqpFeasible A b := fun i ↦ by
        rw [Matrix.mem_halfspacePolyhedron_iff] at hp
        simpa [neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hp i
      have hval := hL ⟨WithLp.toLp 2 p, hpC, rfl⟩
      simpa [iqpObj_eq_qpObj] using hval
    obtain ⟨pStar, hpStar, hmin⟩ :=
      Optimization.exists_isMinOn_qpObj_of_bddBelow Q q.ofLp (-A) (-b) hne_poly hbdd_qp
    let xStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 pStar
    have hxStarC : xStar ∈ iqpFeasible A b := fun i ↦ by
      rw [Matrix.mem_halfspacePolyhedron_iff] at hpStar
      simpa [xStar, neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hpStar i
    have hxStar_min : IsMinOn (iqpObj Q q) (iqpFeasible A b) xStar := fun y hy ↦ by
      have hy_poly : y.ofLp ∈ (-A).halfspacePolyhedron (-b) := by
        rw [Matrix.mem_halfspacePolyhedron_iff]
        intro i
        simpa [neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hy i
      have hle := hmin hy_poly
      simpa [iqpObj_eq_qpObj, xStar] using hle
    exact ⟨xStar, mem_iqpKKTSet_of_isLocalMinOn hQ hxStarC hxStar_min.isLocalMinOn⟩
  have hdist_Cstar : Tendsto (fun t ↦ Metric.infDist (x t) Cstar) atTop (𝓝 0) := by
    obtain ⟨ε, hε_pos, ℓ, hℓ_pos, hEB⟩ :=
      exists_errorBound_iqpKKTSet Q q A b hρ hCstar_ne
    have hres_tendsto : Tendsto (fun t ↦
        ‖iqpProj A b hC (x t - ρ⁻¹ • (Q.toEuclideanLin (x t) + q)) - x t‖) atTop (𝓝 0) := by
      have hmul : Tendsto (fun t ↦ η * ‖x' t‖) atTop (𝓝 (η * 0)) :=
        tendsto_const_nhds.mul hx'_norm_tendsto
      rw [mul_zero] at hmul
      refine hmul.congr fun t ↦ ?_
      have heq : iqpProj A b hC (x t - ρ⁻¹ • (Q.toEuclideanLin (x t) + q)) - x t = η • x' t := by
        dsimp [x', iqpFlowField_def]
        rw [smul_smul, mul_inv_cancel₀ hη.ne', one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    have hevent : ∀ᶠ t in atTop,
        0 ≤ Metric.infDist (x t) Cstar ∧
        Metric.infDist (x t) Cstar ≤
          ℓ * ‖iqpProj A b hC (x t - ρ⁻¹ • (Q.toEuclideanLin (x t) + q)) - x t‖ := by
      have hlt := (tendsto_order.1 hres_tendsto).2 ε hε_pos
      filter_upwards [eventually_ge_atTop (0 : ℝ), hlt] with t ht hres_lt
      refine ⟨Metric.infDist_nonneg, ?_⟩
      have hx_mem : x t ∈ iqpFeasible A b := iqpFeasible_flow_invariant Q q A b hC hη ρ hx₀ t ht
      have heq_proj : iqpProj A b (hCstar_ne.mono (iqpKKTSet_subset_iqpFeasible Q q A b))
          (x t - ρ⁻¹ • (Q.toEuclideanLin (x t) + q)) =
          iqpProj A b hC (x t - ρ⁻¹ • (Q.toEuclideanLin (x t) + q)) := rfl
      rw [← heq_proj] at hres_lt
      simpa only [heq_proj] using hEB (x t) hx_mem hres_lt
    have hbound_tendsto : Tendsto (fun t ↦
        ℓ * ‖iqpProj A b hC (x t - ρ⁻¹ • (Q.toEuclideanLin (x t) + q)) - x t‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hres_tendsto
    exact squeeze_zero' (hevent.mono fun _ h ↦ h.1) (hevent.mono fun _ h ↦ h.2) hbound_tendsto
  obtain ⟨comps, hcomp_props, hcomp_poly, hcomp_disj,
      hcomp_union, ⟨δ, hδ_pos, hsep⟩, hcomp_cc, _⟩ :=
    iqpKKTComponents hQ q A b
  have hcomp_exists : ∃ K₀ ∈ comps, Tendsto (fun t ↦ Metric.infDist (x t) K₀) atTop (𝓝 0) := by
    have hlt := (tendsto_order.1 hdist_Cstar).2 (δ / 3) (by positivity)
    obtain ⟨τ₁, hτ₁⟩ := eventually_atTop.mp hlt
    have hinf_lt : Metric.infDist (x τ₁) Cstar < δ / 3 := hτ₁ τ₁ le_rfl
    obtain ⟨z₀, hz₀_Cstar, hz₀_dist⟩ := (Metric.infDist_lt_iff hCstar_ne).mp hinf_lt
    have hz₀_union : z₀ ∈ ⋃ K ∈ comps, K := hcomp_union ▸ hz₀_Cstar
    rw [Set.mem_iUnion₂] at hz₀_union
    obtain ⟨K₀, hK₀, hz₀K₀⟩ := hz₀_union
    let V : Set (EuclideanSpace ℝ (Fin n)) → Set (EuclideanSpace ℝ (Fin n)) :=
      fun K ↦ {y | Metric.infDist y K < δ / 3}
    have hV_open : ∀ K, IsOpen (V K) := fun K ↦
      isOpen_lt (Metric.continuous_infDist_pt K) continuous_const
    let U₁ : Set (EuclideanSpace ℝ (Fin n)) := V K₀
    let U₂ : Set (EuclideanSpace ℝ (Fin n)) := ⋃ K ∈ comps.erase K₀, V K
    have hU₁_open : IsOpen U₁ := hV_open K₀
    have hU₂_open : IsOpen U₂ := isOpen_biUnion fun K _ ↦ hV_open K
    have hU_disj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      simp only [U₂, Set.mem_iUnion, Finset.mem_erase, exists_prop] at hy₂
      obtain ⟨K, ⟨hKK₀, hK⟩, hyK⟩ := hy₂
      obtain ⟨u, huK₀, hdu⟩ := (Metric.infDist_lt_iff (hcomp_props K₀ hK₀).1).mp hy₁
      obtain ⟨v, hvK, hdv⟩ := (Metric.infDist_lt_iff (hcomp_props K hK).1).mp hyK
      have huv := hsep K₀ hK₀ K hK hKK₀.symm u huK₀ v hvK
      have htri : dist u v ≤ dist u y + dist y v := dist_triangle u y v
      rw [dist_comm u y] at htri
      linarith
    have hx_sub : x '' Ici τ₁ ⊆ U₁ ∪ U₂ := by
      rintro y ⟨t, ht, rfl⟩
      have hlt_t : Metric.infDist (x t) Cstar < δ / 3 := hτ₁ t ht
      obtain ⟨z, hz_Cstar, hdz⟩ := (Metric.infDist_lt_iff hCstar_ne).mp hlt_t
      have hz_union : z ∈ ⋃ K ∈ comps, K := hcomp_union ▸ hz_Cstar
      rw [Set.mem_iUnion₂] at hz_union
      obtain ⟨K, hK, hzK⟩ := hz_union
      have hyK : x t ∈ V K := (Metric.infDist_le_dist_of_mem hzK).trans_lt hdz
      by_cases hKK₀ : K = K₀
      · left; simpa [U₁, ← hKK₀] using hyK
      · right; exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hKK₀, hK⟩) hyK
    have hx_preconn : IsPreconnected (x '' Ici τ₁) :=
      isPreconnected_Ici.image x hx_cont.continuousOn
    have hxτ₁_U₁ : x τ₁ ∈ U₁ := (Metric.infDist_le_dist_of_mem hz₀K₀).trans_lt hz₀_dist
    have hx_in_U₁ : x '' Ici τ₁ ⊆ U₁ :=
      hx_preconn.subset_left_of_subset_union hU₁_open hU₂_open hU_disj hx_sub
        ⟨x τ₁, ⟨τ₁, le_rfl, rfl⟩, hxτ₁_U₁⟩
    have hdist_eq : ∀ t ≥ τ₁, Metric.infDist (x t) K₀ = Metric.infDist (x t) Cstar := by
      intro t ht
      have hle1 : Metric.infDist (x t) Cstar ≤ Metric.infDist (x t) K₀ := by
        refine Metric.infDist_le_infDist_of_subset ?_ (hcomp_props K₀ hK₀).1
        change K₀ ⊆ iqpKKTSet Q q A b
        rw [← hcomp_union]
        exact Set.subset_biUnion_of_mem (u := fun K ↦ K) hK₀
      have hx_lt_K₀ : Metric.infDist (x t) K₀ < δ / 3 := hx_in_U₁ ⟨t, ht, rfl⟩
      obtain ⟨u₀, hu₀K₀, hdu₀⟩ := (Metric.infDist_lt_iff (hcomp_props K₀ hK₀).1).mp hx_lt_K₀
      have hle2 : Metric.infDist (x t) K₀ ≤ Metric.infDist (x t) Cstar := by
        refine (Metric.le_infDist hCstar_ne).mpr fun z hz ↦ ?_
        have hz_union : z ∈ ⋃ K ∈ comps, K := hcomp_union ▸ hz
        rw [Set.mem_iUnion₂] at hz_union
        obtain ⟨K, hK, hzK⟩ := hz_union
        by_cases hKK₀ : K = K₀
        · subst hKK₀; exact Metric.infDist_le_dist_of_mem hzK
        · have huv := hsep K₀ hK₀ K hK (Ne.symm hKK₀) u₀ hu₀K₀ z hzK
          have htri : dist u₀ z ≤ dist u₀ (x t) + dist (x t) z := dist_triangle u₀ (x t) z
          rw [dist_comm u₀ (x t)] at htri
          linarith
      exact le_antisymm hle2 hle1
    refine ⟨K₀, hK₀, hdist_Cstar.congr' ?_⟩
    filter_upwards [eventually_ge_atTop τ₁] with t ht
    exact (hdist_eq t ht).symm
  obtain ⟨Ω, hΩ_mem, hΩ_tendsto⟩ := hcomp_exists
  obtain ⟨hΩ_ne, hΩ_closed, hΩ_conn⟩ := hcomp_props Ω hΩ_mem
  obtain ⟨sΩ, hsΩ, hΩ_eq⟩ := hcomp_poly Ω hΩ_mem
  obtain ⟨xStar, hxStar⟩ := hΩ_ne
  refine ⟨hdist_Cstar, ⟨Ω, ⟨xStar, ?_, (hcomp_cc Ω hΩ_mem xStar hxStar).symm⟩,
    hΩ_closed, ⟨sΩ, hsΩ, hΩ_eq⟩, hΩ_tendsto⟩, fun hfin ↦ ?_⟩
  · change xStar ∈ iqpKKTSet Q q A b
    rw [← hcomp_union]
    exact Set.mem_biUnion hΩ_mem hxStar
  · have hΩ_sub : Ω ⊆ Cstar := by
      change Ω ⊆ iqpKKTSet Q q A b
      rw [← hcomp_union]
      exact Set.subset_biUnion_of_mem (u := fun K ↦ K) hΩ_mem
    have hΩ_fin : Ω.Finite := hfin.subset hΩ_sub
    have hΩ_single : Ω = {xStar} := by
      ext y
      refine ⟨fun hy ↦ ?_, fun hy ↦ by rwa [Set.mem_singleton_iff.mp hy]⟩
      by_contra hne
      have h1 : IsClosed ({xStar} : Set (EuclideanSpace ℝ (Fin n))) := isClosed_singleton
      have h2 : IsClosed (Ω \ {xStar}) := (hΩ_fin.subset Set.sdiff_subset).isClosed
      have hsub : Ω ⊆ {xStar} ∪ (Ω \ {xStar}) := fun z hz ↦ by
        by_cases hz' : z = xStar
        · left; exact hz'
        · right; exact ⟨hz, hz'⟩
      have hdisj : Disjoint ({xStar} : Set (EuclideanSpace ℝ (Fin n))) (Ω \ {xStar}) :=
        Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ hz₂.2 hz₁
      rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hΩ_closed).mp
          hΩ_conn.isPreconnected {xStar} (Ω \ {xStar}) h1 h2 hsub hdisj with hleft | hright
      · exact hne (Set.mem_singleton_iff.mp (hleft hy))
      · exact (hright hxStar).2 rfl
    have hdist_xStar : Tendsto (fun t ↦ dist (x t) xStar) atTop (𝓝 0) := by
      simpa only [hΩ_single, Metric.infDist_singleton] using hΩ_tendsto
    refine ⟨xStar, ?_, tendsto_iff_dist_tendsto_zero.mpr hdist_xStar⟩
    change xStar ∈ iqpKKTSet Q q A b
    rw [← hcomp_union]
    exact Set.mem_biUnion hΩ_mem hxStar

/-- **Corollary 1** (`cor1`): under the hypotheses of Theorem 1, if `iqpFeasible A b` is bounded,
then there exists a strictly increasing diverging sequence `t_k → +∞` with `t_k ≥ 0` such that
`x(t_k)` converges to a KKT point `xBar ∈ iqpKKTSet Q q A b`. -/
theorem iqpTrajectory_subseq_tendsto_of_isBounded {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : EuclideanSpace ℝ (Fin n)) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hC : (iqpFeasible A b).Nonempty) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    (hbdd : BddBelow (iqpObj Q q '' iqpFeasible A b))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ iqpFeasible A b)
    (hC_bdd : Bornology.IsBounded (iqpFeasible A b)) :
    ∃ (t : ℕ → ℝ) (xBar : EuclideanSpace ℝ (Fin n)),
      (∀ k, 0 ≤ t k) ∧ StrictMono t ∧ Tendsto t atTop atTop ∧
      xBar ∈ iqpKKTSet Q q A b ∧
      Tendsto (fun k ↦ iqpTrajectory Q q A b hC η ρ x₀ (t k)) atTop (𝓝 xBar) := by
  have hC_compact : IsCompact (iqpFeasible A b) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_iqpFeasible A b) hC_bdd
  have hmem : ∀ k : ℕ, iqpTrajectory Q q A b hC η ρ x₀ (k : ℝ) ∈ iqpFeasible A b := fun k ↦
    iqpFeasible_flow_invariant Q q A b hC hη ρ hx₀ (k : ℝ) (Nat.cast_nonneg k)
  obtain ⟨xBar, _, φ, hφ_mono, hφ_lim⟩ := hC_compact.tendsto_subseq hmem
  have hdist_thm := (iqpTrajectory_tendsto_kktSet hQ q A b hC hη hρ hbdd hx₀).1
  have ht_lim : Tendsto (fun k ↦ (φ k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
  have hdist_sub : Tendsto (fun k ↦
      Metric.infDist (iqpTrajectory Q q A b hC η ρ x₀ (φ k : ℝ)) (iqpKKTSet Q q A b))
      atTop (𝓝 0) :=
    hdist_thm.comp ht_lim
  have hdist_xBar : Tendsto (fun k ↦
      Metric.infDist (iqpTrajectory Q q A b hC η ρ x₀ (φ k : ℝ)) (iqpKKTSet Q q A b))
      atTop (𝓝 (Metric.infDist xBar (iqpKKTSet Q q A b))) :=
    (Metric.continuous_infDist_pt (iqpKKTSet Q q A b)).continuousAt.tendsto.comp hφ_lim
  have hinf0 : Metric.infDist xBar (iqpKKTSet Q q A b) = 0 :=
    tendsto_nhds_unique hdist_xBar hdist_sub
  have hxBar_mem : xBar ∈ iqpKKTSet Q q A b := by
    have hCstar_ne : (iqpKKTSet Q q A b).Nonempty := by
      have hne_poly : ((-A).halfspacePolyhedron (-b)).Nonempty := by
        refine ⟨x₀.ofLp, ?_⟩
        rw [Matrix.mem_halfspacePolyhedron_iff]
        intro i
        simpa [neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hx₀ i
      have hbdd_qp : BddBelow (Optimization.qpObj Q q.ofLp '' (-A).halfspacePolyhedron (-b)) := by
        obtain ⟨L, hL⟩ := hbdd
        refine ⟨L, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have hpC : WithLp.toLp 2 p ∈ iqpFeasible A b := fun i ↦ by
          rw [Matrix.mem_halfspacePolyhedron_iff] at hp
          simpa [neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hp i
        have hval := hL ⟨WithLp.toLp 2 p, hpC, rfl⟩
        simpa [iqpObj_eq_qpObj] using hval
      obtain ⟨pStar, hpStar, hmin⟩ :=
        Optimization.exists_isMinOn_qpObj_of_bddBelow Q q.ofLp (-A) (-b) hne_poly hbdd_qp
      let xStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 pStar
      have hxStarC : xStar ∈ iqpFeasible A b := fun i ↦ by
        rw [Matrix.mem_halfspacePolyhedron_iff] at hpStar
        simpa [xStar, neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hpStar i
      have hxStar_min : IsMinOn (iqpObj Q q) (iqpFeasible A b) xStar := fun y hy ↦ by
        have hy_poly : y.ofLp ∈ (-A).halfspacePolyhedron (-b) := by
          rw [Matrix.mem_halfspacePolyhedron_iff]
          intro i
          simpa [neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hy i
        have hle := hmin hy_poly
        simpa [iqpObj_eq_qpObj, xStar] using hle
      exact ⟨xStar, mem_iqpKKTSet_of_isLocalMinOn hQ hxStarC hxStar_min.isLocalMinOn⟩
    exact ((isClosed_iqpKKTSet Q q A b).mem_iff_infDist_zero hCstar_ne).mpr hinf0
  exact ⟨fun k ↦ (φ k : ℝ), xBar, fun k ↦ Nat.cast_nonneg _,
    fun a b hab ↦ Nat.cast_lt.mpr (hφ_mono hab), ht_lim, hxBar_mem, hφ_lim⟩

end Convergence

end Papers.arxiv_2609_06088
