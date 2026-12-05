module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Akil Narayan, John Turnage,
   "Constructive Tchakaloff results and well-conditioned quadrature through randomized least
   squares", arXiv:2609.09506, https://arxiv.org/abs/2609.09506. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09506.Admissibility
public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaTail
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Admissible Subspaces, Examples, and Comparison Witness

Formalizes Appendix A (`app:subspaces`, `subspaces.tex:1-378`) and the separation witness
(`sssec:admissibility-comparison`, `preliminaries.tex:1068-1126`) of `arXiv:2609.09506`.
`lem:finite-K-isolated-zero` (`subspaces.tex:125-140`) omits the exterior lower bound on `L`
(`subspaces.tex:152`); the sharp repaired theorem is proved here, counterexample in `Errata`.

## Main declarations

Proves `relTailProb_eq_zero_of_finite_K_pos_Linf`, `isRelAdmissible_of_finite_K_pos_Linf`,
`isRelAdmissible_of_finite_K_isolated_zeros`, `isRelAdmissible_induced_of_christoffel_tail`,
`integrableOn_norm_sub_rpow_ball_iff`, `memLp_two_norm_sub_neg_rpow_ball_iff`,
`isRelAdmissible_induced_of_singularity`, `isRelAdmissible_induced_of_freud`, and the
separation witness `exists_relAdmissible_absAdmissible_not_hasRefWeightConcentration`.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_09506

open MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators Interval

/-! ### 1. Bounded Christoffel Function (`lem:finite-K-positive-Linf`) -/

section FiniteKPosLinf
variable {D : Type*} [MeasurableSpace D]

private lemma funcOpNorm_pos_of_ne_zero {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0) :
    0 < funcOpNorm μ φ Lfn :=
  lt_of_le_of_ne (funcOpNorm_nonneg hφ Lfn) (Ne.symm (mt (funcOpNorm_eq_zero_iff hφ Lfn).mp hL))

private lemma rieszRepInf_sq_le_christoffel {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    (hLinf : 0 < rieszRepInf μ φ Lfn) (x : D) : rieszRepInf μ φ Lfn ^ 2 ≤ christoffel φ x := by
  have hp := funcOpNorm_pos_of_ne_zero hφ hL
  have h1 := rieszRepInf_mul_le_norm hφ Lfn x; have h2 := norm_rieszRep_eval_le hφ Lfn x
  exact (sq_le_sq' (by linarith [Real.sqrt_nonneg (christoffel φ x)])
    (le_of_mul_le_mul_right (by linarith) hp)).trans_eq (Real.sq_sqrt (christoffel_nonneg φ x))

lemma christoffel_pos_of_rieszRepInf_pos {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    (hLinf : 0 < rieszRepInf μ φ Lfn) (x : D) : 0 < christoffel φ x :=
  lt_of_lt_of_le (sq_pos_of_pos hLinf) (rieszRepInf_sq_le_christoffel hφ hL hLinf x)

lemma one_le_christoffelEssSup_div_rieszRepInf_sq {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hK : christoffelEssSup μ φ ≠ ⊤) (hLinf : 0 < rieszRepInf μ φ Lfn) :
    1 ≤ (christoffelEssSup μ φ).toReal / rieszRepInf μ φ Lfn ^ 2 := by
  have : IsProbabilityMeasure (samplingMeasure μ τsq) := isProbabilityMeasure_samplingMeasure hτ
  have hae : ∀ᵐ x ∂samplingMeasure μ τsq, christoffel φ x ≤ (christoffelEssSup μ φ).toReal :=
    samplingMeasure_absolutelyContinuous μ τsq (ae_christoffel_le_toReal hK)
  obtain ⟨x₀, hx₀⟩ := hae.exists
  exact (one_le_div (sq_pos_of_pos hLinf)).mpr
    ((rieszRepInf_sq_le_christoffel hφ hL hLinf x₀).trans hx₀)

/-- **Finite `K`, positive `L_inf` tail vanishing** (`lem:finite-K-positive-Linf`,
`subspaces.tex:68-88`): if `K < ∞` and `L_inf > 0`, then `p_J = 0` whenever `J > K / L_inf²`. -/
theorem relTailProb_eq_zero_of_finite_K_pos_Linf {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hK : christoffelEssSup μ φ ≠ ⊤) (hLinf : 0 < rieszRepInf μ φ Lfn)
    {J : ℝ} (hJ : (christoffelEssSup μ φ).toReal / rieszRepInf μ φ Lfn ^ 2 < J) :
    relTailProb μ φ Lfn τsq J = 0 := by
  set K := (christoffelEssSup μ φ).toReal; set L_inf := rieszRepInf μ φ Lfn
  have hone := one_le_christoffelEssSup_div_rieszRepInf_sq hφ hL hτ hK hLinf
  have hJ_pos : 0 < J := zero_lt_one.trans (hone.trans_lt hJ)
  have hK_pos : 0 < K :=
    lt_of_lt_of_le (sq_pos_of_pos hLinf) ((one_le_div (sq_pos_of_pos hLinf)).mp hone)
  have hsqrt_lt : Real.sqrt K < L_inf * Real.sqrt J := by
    refine (Real.sqrt_lt' (mul_pos hLinf (Real.sqrt_pos.mpr hJ_pos))).mpr ?_
    rw [mul_pow, Real.sq_sqrt hJ_pos.le]
    exact ((div_lt_iff₀ (sq_pos_of_pos hLinf)).mp hJ).trans_eq (by ring)
  have hae_cos : ∀ᵐ x ∂samplingMeasure μ τsq, J ^ (-(1 / 2 : ℝ)) < cosGamma μ φ Lfn x := by
    filter_upwards [samplingMeasure_absolutelyContinuous μ τsq (ae_christoffel_le_toReal hK)]
      with x hxK
    have hk_pos := christoffel_pos_of_rieszRepInf_pos hφ hL hLinf x
    have hnorm_pos := funcOpNorm_pos_of_ne_zero hφ hL
    have hinv_lt : J ^ (-(1 / 2 : ℝ)) < L_inf / Real.sqrt K := by
      rw [Real.rpow_neg hJ_pos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
        div_lt_div_iff₀ (Real.sqrt_pos.mpr hJ_pos) (Real.sqrt_pos.mpr hK_pos), one_mul]
      simpa [mul_comm] using hsqrt_lt
    refine hinv_lt.trans_le ?_; rw [cosGamma_eq_of_pos hφ hL hk_pos]
    have hratio : L_inf / Real.sqrt (christoffel φ x) = (L_inf * funcOpNorm μ φ Lfn) /
        (funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x)) := by
      field_simp [hnorm_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']
    exact (div_le_div_of_nonneg_left hLinf.le (Real.sqrt_pos.mpr hk_pos)
      (Real.sqrt_le_sqrt hxK)).trans (hratio ▸ div_le_div_of_nonneg_right
        (rieszRepInf_mul_le_norm hφ Lfn x) (mul_nonneg hnorm_pos.le (Real.sqrt_nonneg _)))
  rw [relTailProb_eq_measureReal, measureReal_def, show { x : D | cosGamma μ φ Lfn x ≤
      J ^ (-(1 / 2 : ℝ)) } = { x : D | ¬ J ^ (-(1 / 2 : ℝ)) < cosGamma μ φ Lfn x } by
    ext; simp only [Set.mem_ofPred_eq, not_lt], ae_iff.mp hae_cos, ENNReal.toReal_zero]

/-- **Finite `K`, positive `L_inf` relative admissibility** (`lem:finite-K-positive-Linf`,
`subspaces.tex:68-88`). -/
theorem isRelAdmissible_of_finite_K_pos_Linf {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    {τsq : D → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hK : christoffelEssSup μ φ ≠ ⊤) (hLinf : 0 < rieszRepInf μ φ Lfn)
    (hQ : samplingParamQ μ φ τsq ≠ ⊤) : IsRelAdmissible μ φ Lfn τsq := by
  rw [isRelAdmissible_def]; refine ⟨hQ, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop ((christoffelEssSup μ φ).toReal /
    rieszRepInf μ φ Lfn ^ 2 + 1)] with J hJ
  rw [relTailProb_eq_zero_of_finite_K_pos_Linf hφ hL hτ hK hLinf (by linarith), mul_zero]

end FiniteKPosLinf

/-! ### 2. Isolated Algebraic Zeros (`lem:finite-K-isolated-zero`) -/

section FiniteKIsolatedZeros

private lemma nontrivial_euclideanSpace_of_pos {d : ℕ} (hd : 0 < d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hd)

private lemma volume_real_ball_euclidean {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball c r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_pos hd
  rw [measureReal_def, Measure.addHaar_ball volume c hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d), measureReal_def]

/-- **Finite isolated zeros** (`subspaces.tex:188-199`, sharp repaired version of
`lem:finite-K-isolated-zero`). -/
theorem isRelAdmissible_of_finite_K_isolated_zeros {d R : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hD : μ Dᶜ = 0)
    {N : ℕ} {φ : Fin N → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : IsL2Orthonormal μ φ)
    {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    {τsq : EuclideanSpace ℝ (Fin d) → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hK : christoffelEssSup μ φ ≠ ⊤) (hQ : samplingParamQ μ φ τsq ≠ ⊤)
    {c : Fin R → EuclideanSpace ℝ (Fin d)} {r₀ α : Fin R → ℝ}
    (hr₀ : ∀ i, 0 < r₀ i) (hα : ∀ i, 0 < α i ∧ α i < (d : ℝ) / 2)
    (h_ext : ∃ L_ext > 0, ∀ x ∈ D \ ⋃ i, Metric.ball (c i) (r₀ i),
      L_ext * funcOpNorm μ φ Lfn ≤ ‖rieszRep φ Lfn x‖)
    (h_int : ∀ i, ∃ C > 0, ∀ x ∈ D ∩ Metric.ball (c i) (r₀ i),
      C * ‖x - c i‖ ^ α i ≤ ‖rieszRep φ Lfn x‖ / funcOpNorm μ φ Lfn)
    (h_dens : ∀ i, ∃ C_ρ ≥ 0, ∀ s ⊆ D ∩ Metric.ball (c i) (r₀ i), MeasurableSet s →
      (samplingMeasure μ τsq).real s ≤ C_ρ * volume.real s) : IsRelAdmissible μ φ Lfn τsq := by
  rw [isRelAdmissible_def]; refine ⟨hQ, ?_⟩
  set ρ := samplingMeasure μ τsq
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
  have hnorm_pos := funcOpNorm_pos_of_ne_zero hφ hL
  set K := (christoffelEssSup μ φ).toReal; set K₁ : ℝ := K + 1
  have hK₁_pos : 0 < K₁ := by have := ENNReal.toReal_nonneg (a := christoffelEssSup μ φ); linarith
  obtain ⟨L_ext, hLext_pos, hLext⟩ := h_ext
  choose C hC_pos hC_int using h_int; choose C_ρ hCρ_nn hCρ_dens using h_dens
  have hae_D : ∀ᵐ x ∂ρ, x ∈ D := ae_iff.mpr (samplingMeasure_absolutelyContinuous μ τsq hD)
  have hae_K := samplingMeasure_absolutelyContinuous μ τsq (ae_christoffel_le_toReal hK)
  set ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let A : Fin R → ℝ := fun i ↦ (Real.sqrt K₁ / C i) ^ (1 / α i)
  let J_cut : ℝ := max 2 (K₁ / L_ext ^ 2 + 1)
  have hsum_tend : Tendsto (fun J : ℝ ↦ ∑ i : Fin R,
      (C_ρ i * ω_d * A i ^ d) * J ^ (1 - (d : ℝ) / (2 * α i))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i : Fin R, (0 : ℝ) by simp]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    rw [show (fun J : ℝ ↦ (C_ρ i * ω_d * A i ^ d) * J ^ (1 - (d : ℝ) / (2 * α i))) = fun J ↦
      (C_ρ i * ω_d * A i ^ d) * J ^ (-((d : ℝ) / (2 * α i) - 1)) by ext J; congr 2; ring]
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop
      (sub_pos.mpr ((lt_div_iff₀ (mul_pos two_pos (hα i).1)).mpr (by linarith [(hα i).2]))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
    ((eventually_ge_atTop J_cut).mono fun J _ ↦ mul_nonneg
      (by linarith [le_max_left 2 (K₁ / L_ext ^ 2 + 1)]) (relTailProb_nonneg μ φ Lfn τsq J)) ?_
  filter_upwards [eventually_ge_atTop J_cut] with J hJ
  have hJ_gt_one : 1 < J := by linarith [le_max_left 2 (K₁ / L_ext ^ 2 + 1)]
  have hJ_pos : 0 < J := zero_lt_one.trans hJ_gt_one
  have hsqrt_K₁_lt : Real.sqrt (K₁ / J) < L_ext := by
    refine (Real.sqrt_lt' hLext_pos).mpr ?_
    have h1 : K₁ / L_ext ^ 2 < J := by linarith [le_max_right 2 (K₁ / L_ext ^ 2 + 1)]
    rw [div_lt_iff₀ hJ_pos]; rw [div_lt_iff₀ (sq_pos_of_pos hLext_pos)] at h1; linarith
  let rad : Fin R → ℝ := fun i ↦ min (r₀ i) (A i * J ^ (-(1 / (2 * α i))))
  have hrad_pos (i : Fin R) : 0 < rad i := lt_min (hr₀ i) (mul_pos
    (Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.mpr hK₁_pos) (hC_pos i)) _)
    (Real.rpow_pos_of_pos hJ_pos _))
  have hae_sub : (relGoodSet μ φ Lfn J)ᶜ ≤ᵐ[ρ] ⋃ i : Fin R, D ∩ Metric.ball (c i) (rad i) := by
    filter_upwards [hae_D, hae_K] with x hxD hxK hxE
    have hx_cos : cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) := by
      simpa [compl_relGoodSet] using hxE
    have hk_pos : 0 < christoffel φ x := by_contra fun hle ↦ by
      rw [cosGamma_eq_one_of_christoffel_eq_zero μ φ Lfn
        (le_antisymm (not_lt.mp hle) (christoffel_nonneg φ x)),
        Real.rpow_neg hJ_pos.le] at hx_cos
      exact absurd (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hJ_gt_one (by norm_num)))
        (not_lt.mpr hx_cos)
    rw [cosGamma_eq_of_pos hφ hL hk_pos,
      div_le_iff₀ (mul_pos hnorm_pos (Real.sqrt_pos.mpr hk_pos))] at hx_cos
    have hL_lt_sqrt : ‖rieszRep φ Lfn x‖ / funcOpNorm μ φ Lfn < Real.sqrt (K₁ / J) :=
      (((div_le_iff₀ hnorm_pos).mpr (hx_cos.trans_eq (by ring))).trans_lt
        (mul_lt_mul_of_pos_right (Real.sqrt_lt_sqrt (christoffel_nonneg φ x)
          (by linarith : christoffel φ x < K₁)) (Real.rpow_pos_of_pos hJ_pos _))).trans_eq (by
        rw [Real.rpow_neg hJ_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div hK₁_pos.le, div_eq_mul_inv])
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (by_contra fun hnot ↦ by
      have := (le_div_iff₀ hnorm_pos).mpr (hLext x ⟨hxD, hnot⟩); linarith :
        x ∈ ⋃ i : Fin R, Metric.ball (c i) (r₀ i))
    refine Set.mem_iUnion.mpr ⟨i, hxD, ?_⟩; rw [Metric.mem_ball, dist_eq_norm]; refine lt_min hi ?_
    have hstrict := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg (x - c i)) (α i))
      ((lt_div_iff₀' (hC_pos i)).mpr ((hC_int i x ⟨hxD, hi⟩).trans_lt hL_lt_sqrt))
      (one_div_pos.mpr (hα i).1)
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (hα i).1.ne', Real.rpow_one] at hstrict
    refine hstrict.trans_eq ?_
    rw [show Real.sqrt (K₁ / J) / C i = (Real.sqrt K₁ / C i) * J ^ (-(1 / 2 : ℝ)) from (by
        rw [Real.sqrt_div hK₁_pos.le, Real.rpow_neg hJ_pos.le, ← Real.sqrt_eq_rpow]; ring),
      Real.mul_rpow (div_nonneg (Real.sqrt_nonneg _) (hC_pos i).le)
        (Real.rpow_nonneg hJ_pos.le _), ← Real.rpow_mul hJ_pos.le]; congr 2; ring
  have hterm_le (i : Fin R) : ρ.real (D ∩ Metric.ball (c i) (rad i)) ≤
      (C_ρ i * ω_d * A i ^ d) * J ^ (-(d : ℝ) / (2 * α i)) := by
    have h2 : volume.real (D ∩ Metric.ball (c i) (rad i)) ≤ rad i ^ d * ω_d :=
      (measureReal_mono Set.inter_subset_right measure_ball_ne_top).trans_eq
        (volume_real_ball_euclidean hd (c i) (hrad_pos i).le)
    have h4 : rad i ^ d ≤ A i ^ d * J ^ (-(d : ℝ) / (2 * α i)) :=
      (pow_le_pow_left₀ (hrad_pos i).le (min_le_right _ _) d).trans_eq (by
        rw [mul_pow, ← Real.rpow_natCast (J ^ _), ← Real.rpow_mul hJ_pos.le]; congr 2; ring)
    exact ((hCρ_dens i _ (Set.inter_subset_inter_right D
      (Metric.ball_subset_ball (min_le_left _ _))) (hDm.inter measurableSet_ball)).trans
      (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h4 measureReal_nonneg))
        (hCρ_nn i))).trans_eq (by ring)
  have hp_le : relTailProb μ φ Lfn τsq J ≤
      ∑ i : Fin R, (C_ρ i * ω_d * A i ^ d) * J ^ (-(d : ℝ) / (2 * α i)) := by
    rw [relTailProb_def]
    exact (ENNReal.toReal_mono (measure_ne_top ρ _) (measure_mono_ae hae_sub)).trans
      ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ hterm_le i))
  refine (mul_le_mul_of_nonneg_left hp_le hJ_pos.le).trans_eq ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, mul_comm J, mul_assoc]; congr 1
  nth_rw 1 [← Real.rpow_one J]; rw [← Real.rpow_add hJ_pos]; congr 1; ring

/-- **Isolated algebraic zero** (`lem:finite-K-isolated-zero`, `subspaces.tex:125-184`,
repaired). -/
theorem isRelAdmissible_of_finite_K_isolated_zero {d : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hD : μ Dᶜ = 0)
    {N : ℕ} {φ : Fin N → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : IsL2Orthonormal μ φ)
    {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    {τsq : EuclideanSpace ℝ (Fin d) → ℝ} (hτ : IsSamplingDensity μ φ τsq)
    (hK : christoffelEssSup μ φ ≠ ⊤) (hQ : samplingParamQ μ φ τsq ≠ ⊤)
    (c : EuclideanSpace ℝ (Fin d)) {r₀ α : ℝ} (hr₀ : 0 < r₀)
    (hα_pos : 0 < α) (hα_lt : α < (d : ℝ) / 2)
    (h_ext : ∃ L_ext > 0, ∀ x ∈ D \ Metric.ball c r₀,
      L_ext * funcOpNorm μ φ Lfn ≤ ‖rieszRep φ Lfn x‖)
    (h_int : ∃ C > 0, ∀ x ∈ D ∩ Metric.ball c r₀,
      C * ‖x - c‖ ^ α ≤ ‖rieszRep φ Lfn x‖ / funcOpNorm μ φ Lfn)
    (h_dens : ∃ C_ρ ≥ 0, ∀ s ⊆ D ∩ Metric.ball c r₀, MeasurableSet s →
      (samplingMeasure μ τsq).real s ≤ C_ρ * volume.real s) : IsRelAdmissible μ φ Lfn τsq :=
  isRelAdmissible_of_finite_K_isolated_zeros (R := 1) hd hDm hD hφ hL hτ hK hQ
    (c := fun _ ↦ c) (r₀ := fun _ ↦ r₀) (α := fun _ ↦ α)
    (fun _ ↦ hr₀) (fun _ ↦ ⟨hα_pos, hα_lt⟩) (by simpa only [Set.iUnion_const] using h_ext)
    (fun _ ↦ h_int) (fun _ ↦ h_dens)

end FiniteKIsolatedZeros

/-! ### 3. Unbounded Christoffel Function (`lem:induced-tail-admissibility`) -/

section InducedTail
variable {D : Type*} [MeasurableSpace D]

/-- Upper-tail set `A_T = {x : D | T ≤ k(x)}` (`subspaces.tex:213`). -/
def christoffelTailSet {N : ℕ} (φ : Fin N → D → ℂ) (T : ℝ) : Set D :=
  { x : D | T ≤ christoffel φ x }

omit [MeasurableSpace D] in
lemma christoffelTailSet_def {N : ℕ} (φ : Fin N → D → ℂ) (T : ℝ) :
    christoffelTailSet φ T = { x : D | T ≤ christoffel φ x } := by rfl

omit [MeasurableSpace D] in
@[simp] lemma mem_christoffelTailSet_iff {N : ℕ} (φ : Fin N → D → ℂ) (T : ℝ) (x : D) :
    x ∈ christoffelTailSet φ T ↔ T ≤ christoffel φ x := Iff.rfl

lemma measurableSet_christoffelTailSet {μ : Measure D} {N : ℕ} {φ : Fin N → D → ℂ}
    (hφ : IsL2Orthonormal μ φ) (T : ℝ) : MeasurableSet (christoffelTailSet φ T) :=
  measurable_christoffel hφ measurableSet_Ici

/-- **Christoffel-tail admissibility** (`lem:induced-tail-admissibility`,
`subspaces.tex:225-254`). -/
theorem isRelAdmissible_induced_of_christoffel_tail {μ : Measure D} {N : ℕ} (hN : 0 < N)
    {φ : Fin N → D → ℂ} (hφ : IsL2Orthonormal μ φ)
    {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0) (hLinf : 0 < rieszRepInf μ φ Lfn)
    (htail : Tendsto (fun T : ℝ ↦ T * ∫ x in christoffelTailSet φ T, christoffel φ x ∂μ)
      atTop (𝓝 0)) : IsRelAdmissible μ φ Lfn (inducedDensity φ) := by
  rw [isRelAdmissible_def]
  refine ⟨by rw [samplingParamQ_inducedDensity hN hφ]; exact ENNReal.natCast_ne_top N, ?_⟩
  set τ := inducedDensity φ; set ρ := samplingMeasure μ τ; set L_inf := rieszRepInf μ φ Lfn
  have hτ := isSamplingDensity_inducedDensity hN hφ
  have hnorm_pos := funcOpNorm_pos_of_ne_zero hφ hL
  have hcomp := (htail.comp (Tendsto.const_mul_atTop (sq_pos_of_pos hLinf) tendsto_id)).const_mul
    (1 / ((N : ℝ) * L_inf ^ 2))
  rw [mul_zero] at hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
    ((eventually_ge_atTop (1 : ℝ)).mono fun J hJ ↦
      mul_nonneg (by linarith) (relTailProb_nonneg μ φ Lfn τ J)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with J hJ
  have hJ_pos : 0 < J := by linarith
  set A := christoffelTailSet φ (L_inf ^ 2 * J)
  have hsub : (relGoodSet μ φ Lfn J)ᶜ ⊆ A := fun x hx ↦ by
    have hx_cos : cosGamma μ φ Lfn x ≤ J ^ (-(1 / 2 : ℝ)) := by simpa [compl_relGoodSet] using hx
    have hk_pos := christoffel_pos_of_rieszRepInf_pos hφ hL hLinf x
    rw [cosGamma_eq_of_pos hφ hL hk_pos] at hx_cos
    have hsq_pos := Real.sqrt_pos.mpr hk_pos
    have hratio : L_inf / Real.sqrt (christoffel φ x) = (L_inf * funcOpNorm μ φ Lfn) /
        (funcOpNorm μ φ Lfn * Real.sqrt (christoffel φ x)) := by
      field_simp [hnorm_pos.ne', hsq_pos.ne']
    have h1 := (hratio ▸ div_le_div_of_nonneg_right (rieszRepInf_mul_le_norm hφ Lfn x)
      (mul_nonneg hnorm_pos.le hsq_pos.le)).trans hx_cos
    rw [Real.rpow_neg hJ_pos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
      div_le_div_iff₀ hsq_pos (Real.sqrt_pos.mpr hJ_pos), one_mul] at h1
    have hsq := sq_le_sq' (by linarith [mul_pos hLinf (Real.sqrt_pos.mpr hJ_pos)]) h1
    rwa [mul_pow, Real.sq_sqrt hJ_pos.le, Real.sq_sqrt (christoffel_nonneg φ x)] at hsq
  have hAm := measurableSet_christoffelTailSet hφ (L_inf ^ 2 * J)
  have hρ_A : ρ.real A = (∫ x in A, christoffel φ x ∂μ) / (N : ℝ) := by
    rw [show ρ.real A = ∫ x in A, (1 : ℝ) ∂ρ by simp, ← integral_indicator hAm,
      integral_samplingMeasure hτ, show (fun x ↦ τ x • A.indicator (fun _ ↦ (1 : ℝ)) x) =
        A.indicator (fun x ↦ christoffel φ x / (N : ℝ)) by
          ext x; by_cases hx : x ∈ A <;> simp [hx, τ, inducedDensity_def],
      integral_indicator hAm, integral_div]
  have hp_le : relTailProb μ φ Lfn τ J ≤ (∫ x in A, christoffel φ x ∂μ) / (N : ℝ) := by
    have : IsProbabilityMeasure ρ := isProbabilityMeasure_samplingMeasure hτ
    rw [relTailProb_def, ← hρ_A]; exact measureReal_mono hsub
  refine (mul_le_mul_of_nonneg_left hp_le hJ_pos.le).trans_eq ?_
  dsimp only [Function.comp_apply, id_eq]
  change J * ((∫ x in A, christoffel φ x ∂μ) / (N : ℝ)) =
    (1 / ((N : ℝ) * L_inf ^ 2)) * ((L_inf ^ 2 * J) * ∫ x in A, christoffel φ x ∂μ)
  field_simp [Nat.cast_ne_zero.mpr hN.ne', hLinf.ne']

end InducedTail

/-! ### 4. Isolated Singularity Example (`ex:singularity`, `subspaces.tex:259-321`) -/

section SingularityExample

private lemma ball_indicator_norm_sub {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (R s : ℝ) :
    (Metric.ball c R).indicator (fun z ↦ ‖z - c‖ ^ s) = fun x ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (fun z ↦ ‖z‖ ^ s) (x - c) := by
  ext x; have hiff : x ∈ Metric.ball c R ↔ x - c ∈ Metric.ball 0 R := by
    simp [Metric.mem_ball, dist_eq_norm]
  by_cases hx : x ∈ Metric.ball c R <;> simp [hx, hiff.mp, mt hiff.mpr]

private lemma norm_sub_rpow_ball_integrableOn_iff {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (s : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ s) (Metric.ball c R) volume ↔
      -(d : ℝ) < s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_pos hd
  have htrans : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ s) (Metric.ball c R)
      volume ↔ IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ s) (Metric.ball 0 R)
        volume := by
    rw [← integrable_indicator_iff measurableSet_ball,
      ← integrable_indicator_iff measurableSet_ball, ball_indicator_norm_sub c R s]
    exact ⟨fun h ↦ by simpa [sub_add_cancel] using h.comp_add_right c, fun h ↦ h.comp_sub_right c⟩
  rw [htrans, integrableOn_fun_norm_addHaar (μ := volume) (f := fun y : ℝ ↦ y ^ s),
    finrank_euclideanSpace_fin, integrableOn_congr_fun (fun y hy ↦ by
      rw [smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy.1, Nat.cast_pred hd])
      measurableSet_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  constructor <;> intro h <;> linarith

/-- **Exact `L²` integrability threshold** (`subspaces.tex:270-271, 283-284`). -/
theorem integrableOn_norm_sub_rpow_ball_iff {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (α : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ (-2 * α))
      (Metric.ball c R) volume ↔ α < (d : ℝ) / 2 := by
  rw [norm_sub_rpow_ball_integrableOn_iff hd c hR (-2 * α)]; constructor <;> intro h <;> linarith

/-- **Exact `L²` membership threshold** for `x ↦ ‖x - c‖ ^ (-α)` on `B(c, R)`. -/
theorem memLp_two_norm_sub_neg_rpow_ball_iff {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (α : ℝ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ (-α)) 2
      (volume.restrict (Metric.ball c R)) ↔ α < (d : ℝ) / 2 := by
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ (-α))
      (volume.restrict (Metric.ball c R)) :=
    ((continuous_norm.measurable.comp (measurable_id.sub_const c)).pow_const
      (-α)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm, show Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (‖x - c‖ ^ (-α)) ^ 2) (volume.restrict (Metric.ball c R)) ↔ IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ (-2 * α)) (Metric.ball c R) volume from
    integrableOn_congr_fun (fun x _ ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring) measurableSet_ball,
    integrableOn_norm_sub_rpow_ball_iff hd c hR α]

private lemma integral_norm_sub_rpow_ball {d : ℕ} (hd : 0 < d)
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) {α : ℝ} (hα : α < (d : ℝ) / 2) :
    ∫ x : EuclideanSpace ℝ (Fin d) in Metric.ball c r, ‖x - c‖ ^ (-2 * α) ∂volume =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (r ^ ((d : ℝ) - 2 * α) / ((d : ℝ) - 2 * α)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_pos hd
  have htrans : ∫ x in Metric.ball c r, ‖x - c‖ ^ (-2 * α) ∂volume =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, ‖y‖ ^ (-2 * α) ∂volume := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ball_indicator_norm_sub c r (-2 * α), integral_sub_right_eq_self]
  have hind0 : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun z ↦ ‖z‖ ^ (-2 * α)) =
      fun x ↦ (Set.Iio r).indicator (fun t : ℝ ↦ t ^ (-2 * α)) ‖x‖ := by
    ext x; have hiff : x ∈ Metric.ball 0 r ↔ ‖x‖ < r := by simp [Metric.mem_ball, dist_zero_right]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r <;>
      simp [hx, hiff.mp, mt hiff.mpr]
  rw [htrans, ← integral_indicator measurableSet_ball, hind0, integral_fun_norm_addHaar
    (μ := volume) (f := (Set.Iio r).indicator (fun t : ℝ ↦ t ^ (-2 * α))),
    finrank_euclideanSpace_fin]
  have h1d : ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) • (Set.Iio r).indicator
      (fun t : ℝ ↦ t ^ (-2 * α)) y = ∫ y in Set.Ioo 0 r, y ^ ((d : ℝ) - 1 - 2 * α) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy0 : 0 < y <;> by_cases hyr : y < r
    · simp only [Set.mem_Ioi, hy0, Set.indicator_of_mem, Set.mem_Iio, hyr, Set.mem_Ioo,
        and_self, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hy0, Nat.cast_pred hd]
      congr 1; ring
    all_goals simp [hy0, hyr]
  have hpow_int : ∫ y in Set.Ioo 0 r, y ^ ((d : ℝ) - 1 - 2 * α) =
      r ^ ((d : ℝ) - 2 * α) / ((d : ℝ) - 2 * α) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by linarith)), show (d : ℝ) - 1 - 2 * α + 1 = (d : ℝ) - 2 * α by ring,
      Real.zero_rpow (by linarith), sub_zero]
  rw [h1d, hpow_int]; simp only [nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- **Christoffel-tail convergence for an isolated singularity** (`ex:singularity`,
`subspaces.tex:259-321`). -/
theorem christoffel_tail_tendsto_zero_of_singularity {d : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D)
    {N : ℕ} {φ : Fin N → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : IsL2Orthonormal (volume.restrict D) φ)
    (c : EuclideanSpace ℝ (Fin d)) {ε C₀ C₁ α : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hα_pos : 0 < α) (hα_lt : α < (d : ℝ) / 4)
    (h_ext : ∀ x ∈ D \ Metric.ball c ε, christoffel φ x ≤ C₀)
    (h_int : ∀ x ∈ D ∩ (Metric.ball c ε \ {c}), christoffel φ x ≤ C₁ * ‖x - c‖ ^ (-2 * α)) :
    Tendsto (fun T : ℝ ↦
      T * ∫ x in christoffelTailSet φ T, christoffel φ x ∂volume.restrict D) atTop (𝓝 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_pos hd
  have hα_l2 : α < (d : ℝ) / 2 := by linarith
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict D; set T₀ : ℝ := C₀ + 1
  have hT₀_pos : 0 < T₀ := by positivity
  set ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  set C_ball : ℝ :=
    C₁ * ((d : ℝ) * ω_d / ((d : ℝ) - 2 * α)) * (2 * C₁) ^ (((d : ℝ) - 2 * α) / (2 * α))
  have htend_rhs : Tendsto (fun T : ℝ ↦
      C_ball * T ^ (1 - ((d : ℝ) - 2 * α) / (2 * α))) atTop (𝓝 0) := by
    rw [show (fun T : ℝ ↦ C_ball * T ^ (1 - ((d : ℝ) - 2 * α) / (2 * α))) = fun T ↦
      C_ball * T ^ (-(((d : ℝ) - 2 * α) / (2 * α) - 1)) by ext T; congr 2; ring]
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop
      (sub_pos.mpr ((lt_div_iff₀ (mul_pos two_pos hα_pos)).mpr (by linarith))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    ((eventually_ge_atTop T₀).mono fun T hT ↦ mul_nonneg (lt_of_lt_of_le hT₀_pos hT).le
      (setIntegral_nonneg (measurableSet_christoffelTailSet hφ T) fun _ _ ↦ christoffel_nonneg φ _))
    ?_
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hT_pos : 0 < T := lt_of_lt_of_le hT₀_pos hT
  let r_T : ℝ := (2 * C₁ / T) ^ (1 / (2 * α))
  have hr_T_pos : 0 < r_T := Real.rpow_pos_of_pos (div_pos (mul_pos two_pos hC₁) hT_pos) _
  set A_T := christoffelTailSet φ T; set B_T := Metric.ball c r_T
  have hAm := measurableSet_christoffelTailSet hφ T
  have hae_ne : ∀ᵐ x ∂μ, x ≠ c := ae_iff.mpr (by
    rw [show { x | ¬ x ≠ c } = {c} by ext; simp]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton c).le) bot_le)
  have hae_sub : ∀ᵐ x ∂μ, A_T.indicator (christoffel φ) x ≤
      B_T.indicator (fun y ↦ C₁ * ‖y - c‖ ^ (-2 * α)) x := by
    filter_upwards [ae_restrict_mem hDm, hae_ne] with x hxD hxc
    by_cases hxA : x ∈ A_T
    · have hx_ball : x ∈ Metric.ball c ε := by_contra fun hnot ↦ by
        linarith [h_ext x ⟨hxD, hnot⟩, (mem_christoffelTailSet_iff φ T x).mp hxA]
      have hx_le := h_int x ⟨hxD, hx_ball, hxc⟩
      have hx_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
      have hpow_lt : ‖x - c‖ ^ (2 * α) < 2 * C₁ / T := by
        have hT_le := ((mem_christoffelTailSet_iff φ T x).mp hxA).trans hx_le
        rw [show ‖x - c‖ ^ (-2 * α) = (‖x - c‖ ^ (2 * α))⁻¹ from (by
            rw [← Real.rpow_neg hx_pos.le]; congr 1; ring),
          ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx_pos _)] at hT_le
        have hle := (le_div_iff₀' hT_pos).mpr hT_le; have := div_pos hC₁ hT_pos
        linarith [show (2 : ℝ) * C₁ / T = 2 * (C₁ / T) by ring]
      have hx_rT : ‖x - c‖ < r_T := by
        have h := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg (x - c)) (2 * α)) hpow_lt
          (one_div_pos.mpr (mul_pos two_pos hα_pos))
        rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (mul_pos two_pos hα_pos).ne',
          Real.rpow_one] at h
      rw [Set.indicator_of_mem hxA, Set.indicator_of_mem
        (by simpa [B_T, Metric.mem_ball, dist_eq_norm] using hx_rT)]; exact hx_le
    · rw [Set.indicator_of_notMem hxA]; exact Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  have hbi : Integrable (B_T.indicator fun y ↦ C₁ * ‖y - c‖ ^ (-2 * α)) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (((integrableOn_norm_sub_rpow_ball_iff hd c hr_T_pos α).mpr hα_l2).const_mul C₁)
  have hint_le_vol : ∫ x in A_T, christoffel φ x ∂μ ≤
      ∫ x in B_T, C₁ * ‖x - c‖ ^ (-2 * α) ∂volume := by
    rw [← integral_indicator hAm, ← integral_indicator measurableSet_ball]
    exact (integral_mono_ae ((integrable_christoffel hφ).indicator hAm)
      (hbi.mono_measure Measure.restrict_le_self) hae_sub).trans
      (integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _) hbi)
  have heval : ∫ x in B_T, C₁ * ‖x - c‖ ^ (-2 * α) ∂volume =
      C_ball * T ^ (-(((d : ℝ) - 2 * α) / (2 * α))) := by
    rw [integral_const_mul, integral_norm_sub_rpow_ball hd c hr_T_pos hα_l2,
      show r_T ^ ((d : ℝ) - 2 * α) = (2 * C₁) ^ (((d : ℝ) - 2 * α) / (2 * α)) *
        T ^ (-(((d : ℝ) - 2 * α) / (2 * α))) from (by
          dsimp only [r_T]; rw [← Real.rpow_mul (by positivity),
            Real.div_rpow (by positivity) hT_pos.le, div_eq_mul_inv, ← Real.rpow_neg hT_pos.le]
          congr 2 <;> ring)]
    dsimp only [C_ball]; ring
  refine (mul_le_mul_of_nonneg_left (hint_le_vol.trans_eq heval) hT_pos.le).trans_eq ?_
  rw [← mul_assoc, mul_comm T C_ball, mul_assoc]
  congr 1; nth_rw 1 [← Real.rpow_one T]; rw [← Real.rpow_add hT_pos, ← sub_eq_add_neg]

/-- Relative admissibility for an isolated singularity (`ex:singularity`, `subspaces.tex:259-321`)
under induced sampling when `α < d / 4` and `L_inf > 0`. -/
theorem isRelAdmissible_induced_of_singularity {d : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D)
    {N : ℕ} (hN : 0 < N) {φ : Fin N → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : IsL2Orthonormal (volume.restrict D) φ)
    {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0)
    (hLinf : 0 < rieszRepInf (volume.restrict D) φ Lfn)
    (c : EuclideanSpace ℝ (Fin d)) {ε C₀ C₁ α : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 < C₁) (hα_pos : 0 < α) (hα_lt : α < (d : ℝ) / 4)
    (h_ext : ∀ x ∈ D \ Metric.ball c ε, christoffel φ x ≤ C₀)
    (h_int : ∀ x ∈ D ∩ (Metric.ball c ε \ {c}), christoffel φ x ≤ C₁ * ‖x - c‖ ^ (-2 * α)) :
    IsRelAdmissible (volume.restrict D) φ Lfn (inducedDensity φ) :=
  isRelAdmissible_induced_of_christoffel_tail hN hφ hL hLinf
    (christoffel_tail_tendsto_zero_of_singularity hd hDm hφ c hC₀ hC₁ hα_pos hα_lt h_ext h_int)

end SingularityExample

/-! ### 5. Freud-Type Exponentially Decaying Measures (`ex:freud`, `subspaces.tex:323-369`) -/

section FreudExample

private lemma freud_radial_eqOn {d : ℕ} (hd : 0 < d) (p α R : ℝ) :
    Set.EqOn (fun y ↦ y ^ (d - 1) • (Set.Ioi R).indicator
      (fun t ↦ t ^ (2 * p) * Real.exp (-t ^ α)) y)
      ((Set.Ioi R).indicator (fun t ↦ t ^ ((d : ℝ) - 1 + 2 * p) * Real.exp (-t ^ α)))
      (Set.Ioi 0) := fun y hy ↦ by
  by_cases hyR : R < y
  · simp only [Set.mem_Ioi, hyR, Set.indicator_of_mem, smul_eq_mul]
    rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hy, Nat.cast_pred hd]
  · simp [hyR]

/-- **Christoffel-tail convergence for stretched-exponential / Freud-type measures** (`ex:freud`,
`subspaces.tex:323-369`). -/
theorem christoffel_tail_tendsto_zero_of_freud {d : ℕ} (hd : 0 < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {N : ℕ} {φ : Fin N → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : IsL2Orthonormal μ φ)
    {C α C_tilde p R₀ : ℝ} (hC : 0 < C) (hα : 0 < α) (hCt : 0 < C_tilde) (hp : 0 ≤ p)
    (hμ_dom : μ.restrict { x : EuclideanSpace ℝ (Fin d) | R₀ ≤ ‖x‖ } ≤
      (volume.withDensity (fun x ↦ ENNReal.ofReal (C * Real.exp (-‖x‖ ^ α)))).restrict
        { x : EuclideanSpace ℝ (Fin d) | R₀ ≤ ‖x‖ })
    (hk_bdd : ∀ x : EuclideanSpace ℝ (Fin d), christoffel φ x ≤ C_tilde * (1 + ‖x‖ ^ (2 * p))) :
    Tendsto (fun T : ℝ ↦
      T * ∫ x in christoffelTailSet φ T, christoffel φ x ∂μ) atTop (𝓝 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_pos hd
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · refine tendsto_const_nhds.congr' ((eventually_ge_atTop (2 * C_tilde + 1)).mono fun T hT ↦ ?_)
    dsimp only
    rw [show christoffelTailSet φ T = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have h1 := hk_bdd x; simp only [mul_zero, Real.rpow_zero] at h1
      linarith [(mem_christoffelTailSet_iff φ T x).mp hx], setIntegral_empty, mul_zero]
  · let w_exp : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ C * Real.exp (-‖x‖ ^ α)
    set ν := volume.withDensity (fun x ↦ ENNReal.ofReal (w_exp x))
    set pgam : ℝ := (d : ℝ) - 1 + 2 * p; set B : ℝ := 1 / α
    have hB : 0 < B := one_div_pos.mpr hα
    have hB_inv : (1 / B : ℝ) = α := by simp [B]
    set M_gam : ℝ := max ((pgam + 1) * B) 1; set R_cut : ℝ := max (max R₀ 1) (M_gam ^ B)
    have hR_cut_pos : 0 < R_cut :=
      lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans (le_max_left _ _))
    set T₀ : ℝ := max (2 * C_tilde + 1) (4 * C_tilde * R_cut ^ (2 * p) + 1)
    have hT₀_pos : 0 < T₀ := by positivity
    set ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    set C_geom : ℝ := 2 * C * C_tilde * (d : ℝ) * ω_d * B * M_gam
    have hrhs_tend : Tendsto (fun T : ℝ ↦
        C_geom * T * ((T / (4 * C_tilde)) ^ (1 / (2 * p))) ^ (pgam + 1 - α) *
          Real.exp (-((T / (4 * C_tilde)) ^ (α / (2 * p))))) atTop (𝓝 0) := by
      set q : ℝ := (2 * p + pgam + 1 - α) / α
      have hcomp := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q 1 one_pos).comp
        ((tendsto_rpow_atTop (div_pos hα (mul_pos two_pos hp_pos))).comp
          (Tendsto.atTop_div_const (by positivity : 0 < 4 * C_tilde) tendsto_id))).const_mul
        (4 * C_tilde * C_geom)
      rw [mul_zero] at hcomp; refine hcomp.congr' ((eventually_ge_atTop T₀).mono fun T hT ↦ ?_)
      set w : ℝ := T / (4 * C_tilde)
      have hw_pos : 0 < w := div_pos (lt_of_lt_of_le hT₀_pos hT) (by positivity)
      have h1 : (w ^ (α / (2 * p))) ^ q = w ^ ((2 * p + pgam + 1 - α) / (2 * p)) := by
        rw [← Real.rpow_mul hw_pos.le]; congr 1; dsimp only [q]; field_simp [hα.ne', hp_pos.ne']
      have h2 : w * (w ^ (1 / (2 * p))) ^ (pgam + 1 - α) =
          w ^ ((2 * p + pgam + 1 - α) / (2 * p)) := by
        nth_rw 1 [← Real.rpow_one w]; rw [← Real.rpow_mul hw_pos.le, ← Real.rpow_add hw_pos]
        congr 1; field_simp [hp_pos.ne']; ring
      dsimp only [Function.comp_apply, id_eq]; simp only [neg_mul, one_mul]; rw [h1, ← h2]
      rw [show C_geom * T = 4 * C_tilde * C_geom * w from (by dsimp only [w]; field_simp)]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      ((eventually_ge_atTop T₀).mono fun T hT ↦ mul_nonneg (lt_of_lt_of_le hT₀_pos hT).le
        (setIntegral_nonneg (measurableSet_christoffelTailSet hφ T)
          fun _ _ ↦ christoffel_nonneg φ _)) ?_
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hT_pos := lt_of_lt_of_le hT₀_pos hT
    let R : ℝ := (T / (4 * C_tilde)) ^ (1 / (2 * p))
    have hR_gt_cut : R_cut < R := by
      have h := Real.rpow_lt_rpow (Real.rpow_nonneg hR_cut_pos.le (2 * p))
        ((lt_div_iff₀' (by positivity : 0 < 4 * C_tilde)).mpr
          (by linarith [le_max_right (2 * C_tilde + 1) (4 * C_tilde * R_cut ^ (2 * p) + 1)]))
        (one_div_pos.mpr (mul_pos two_pos hp_pos))
      rwa [← Real.rpow_mul hR_cut_pos.le, mul_one_div_cancel (mul_pos two_pos hp_pos).ne',
        Real.rpow_one] at h
    have hR_ge_R₀ : R₀ ≤ R := ((le_max_left R₀ 1).trans (le_max_left _ _)).trans hR_gt_cut.le
    have hR_ge_one : 1 ≤ R := ((le_max_right R₀ 1).trans (le_max_left _ _)).trans hR_gt_cut.le
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
    set A_T := christoffelTailSet φ T
    set S_R : Set (EuclideanSpace ℝ (Fin d)) := { x | R < ‖x‖ }
    have hAm := measurableSet_christoffelTailSet hφ T
    have hSm : MeasurableSet S_R := measurableSet_lt measurable_const continuous_norm.measurable
    have hsub_SR : A_T ⊆ S_R := fun x hx ↦ by
      have hx_gt : 1 < ‖x‖ := by_contra fun hle ↦ by
        have h1 := Real.rpow_le_one (norm_nonneg _) (not_lt.mp hle) (by positivity : 0 ≤ 2 * p)
        have := (mem_christoffelTailSet_iff φ T x).mp hx; have := hk_bdd x
        nlinarith [le_max_left (2 * C_tilde + 1) (4 * C_tilde * R_cut ^ (2 * p) + 1)]
      have h1_le := Real.one_le_rpow hx_gt.le (by positivity : 0 ≤ 2 * p)
      have hpow_gt : T / (4 * C_tilde) < ‖x‖ ^ (2 * p) :=
        (div_lt_div_of_pos_left hT_pos (by positivity) (by linarith : 2 * C_tilde < 4 * C_tilde))
          |>.trans_le <| (div_le_iff₀' (by positivity : 0 < 2 * C_tilde)).mpr <|
            ((mem_christoffelTailSet_iff φ T x).mp hx).trans ((hk_bdd x).trans (by nlinarith))
      have hr := Real.rpow_lt_rpow (div_pos hT_pos (by positivity)).le hpow_gt
        (one_div_pos.mpr (mul_pos two_pos hp_pos))
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (mul_pos two_pos hp_pos).ne',
        Real.rpow_one] at hr
    have hSR_sub_S₀ : S_R ⊆ { x : EuclideanSpace ℝ (Fin d) | R₀ ≤ ‖x‖ } :=
      fun _ hx ↦ hR_ge_R₀.trans (le_of_lt hx)
    have hμ_SR : μ.restrict S_R ≤ ν.restrict S_R := by
      rw [← Set.inter_eq_left.mpr hSR_sub_S₀, ← Measure.restrict_restrict hSm]
      exact (Measure.restrict_mono Set.Subset.rfl hμ_dom).trans_eq
        (by rw [Measure.restrict_restrict hSm, Set.inter_eq_left.mpr hSR_sub_S₀])
    let g : ℝ → ℝ := (Set.Ioi R).indicator (fun t ↦ t ^ (2 * p) * Real.exp (-t ^ α))
    have hw_meas : Measurable w_exp :=
      measurable_const.mul ((continuous_norm.measurable.pow_const α).neg.exp)
    have hint_g_vol : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ g ‖x‖) volume := by
      rw [integrable_fun_norm_addHaar, finrank_euclideanSpace_fin]
      have h1d : IntegrableOn (fun t : ℝ ↦ t ^ pgam * Real.exp (-t ^ α)) (Set.Ioi R) volume :=
        (Real.integrableOn_rpow_mul_exp_neg_div_rpow_Ioi pgam one_pos hB hR_pos).congr_fun
          (fun t _ ↦ by dsimp only; rw [div_one, hB_inv]) measurableSet_Ioi
      exact ((integrable_indicator_iff measurableSet_Ioi).mpr h1d).integrableOn.congr_fun
        (freud_radial_eqOn hd p α R).symm measurableSet_Ioi
    have hscale_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (ENNReal.ofReal (w_exp x)).toReal •
          S_R.indicator (fun z ↦ (2 * C_tilde) * ‖z‖ ^ (2 * p)) x) =
        fun x : EuclideanSpace ℝ (Fin d) ↦ (2 * C * C_tilde) * g ‖x‖ := by
      ext x; rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.exp_pos _).le)]
      by_cases hxR : R < ‖x‖
      · simp only [S_R, Set.mem_ofPred_eq, hxR, Set.indicator_of_mem, smul_eq_mul, g, Set.mem_Ioi]
        ring
      · simp [S_R, g, hxR]
    have hint_SR_ν : IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 * C_tilde) * ‖x‖ ^ (2 * p)) S_R ν := by
      rw [← integrable_indicator_iff hSm, integrable_withDensity_iff_integrable_smul₀'
        hw_meas.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hscale_eq]
      exact hint_g_vol.const_mul (2 * C * C_tilde)
    have hint_SR_μ := hint_SR_ν.mono_measure' hμ_SR
    have hint_le : ∫ x in A_T, christoffel φ x ∂μ ≤ ∫ x in S_R, (2 * C_tilde) * ‖x‖ ^ (2 * p) ∂ν :=
      ((setIntegral_mono_on (integrable_christoffel hφ).integrableOn (hint_SR_μ.mono_set hsub_SR)
          hAm fun x hxA ↦ by
        have := Real.one_le_rpow (hR_ge_one.trans (hsub_SR hxA).le) (by positivity : 0 ≤ 2 * p)
        exact (hk_bdd x).trans (by nlinarith)).trans (setIntegral_mono_set hint_SR_μ
          (ae_of_all _ fun _ ↦ by positivity) hsub_SR.eventuallySubset)).trans
        (integral_mono_measure hμ_SR (ae_of_all _ fun _ ↦ by positivity) hint_SR_ν)
    have heval_ν : ∫ x in S_R, (2 * C_tilde) * ‖x‖ ^ (2 * p) ∂ν ≤
        C_geom * R ^ (pgam + 1 - α) * Real.exp (-R ^ α) := by
      rw [← integral_indicator hSm, integral_withDensity_eq_integral_toReal_smul₀
          hw_meas.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        hscale_eq, integral_const_mul, integral_fun_norm_addHaar (μ := volume) (f := g),
        finrank_euclideanSpace_fin, setIntegral_congr_fun measurableSet_Ioi
          (freud_radial_eqOn hd p α R), setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hR_pos.le),
        show (fun t : ℝ ↦ t ^ pgam * Real.exp (-t ^ α)) = fun t ↦
          t ^ pgam * Real.exp (-((t / 1) ^ (1 / B))) from (by ext t; rw [div_one, hB_inv])]
      simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
      have hgam := Real.integral_Ioi_rpow_mul_exp_neg_div_rpow_le pgam one_pos hB
        ((one_mul _).trans_le ((le_max_right _ _).trans hR_gt_cut.le))
      refine (mul_le_mul_of_nonneg_left hgam (mul_nonneg (mul_nonneg (by positivity)
        (Nat.cast_nonneg d)) measureReal_nonneg)).trans_eq ?_
      rw [Real.one_rpow, one_mul, div_one, hB_inv]; dsimp only [C_geom, ω_d]; ring
    refine (mul_le_mul_of_nonneg_left (hint_le.trans heval_ν) hT_pos.le).trans_eq ?_
    rw [show R ^ α = (T / (4 * C_tilde)) ^ (α / (2 * p)) from (by
      dsimp only [R]; rw [← Real.rpow_mul (div_pos hT_pos (by positivity)).le,
        one_div_mul_eq_div])]
    ring

/-- Specialization of `christoffel_tail_tendsto_zero_of_freud` to
`μ = (volume.restrict D).withDensity (ENNReal.ofReal ∘ w)` (`subspaces.tex:325-332`). -/
theorem christoffel_tail_tendsto_zero_of_freud_density {d : ℕ} (hd : 0 < d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDm : MeasurableSet D)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    {N : ℕ} {φ : Fin N → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : IsL2Orthonormal ((volume.restrict D).withDensity (fun x ↦ ENNReal.ofReal (w x))) φ)
    {C α C_tilde p R₀ : ℝ} (hC : 0 < C) (hα : 0 < α) (hCt : 0 < C_tilde) (hp : 0 ≤ p)
    (hw_tail : ∀ x ∈ D, R₀ ≤ ‖x‖ → w x ≤ C * Real.exp (-‖x‖ ^ α))
    (hk_bdd : ∀ x : EuclideanSpace ℝ (Fin d), christoffel φ x ≤ C_tilde * (1 + ‖x‖ ^ (2 * p))) :
    Tendsto (fun T : ℝ ↦
      T * ∫ x in christoffelTailSet φ T, christoffel φ x
        ∂(volume.restrict D).withDensity (fun x ↦ ENNReal.ofReal (w x))) atTop (𝓝 0) := by
  refine christoffel_tail_tendsto_zero_of_freud hd hφ hC hα hCt hp (R₀ := R₀) ?_ hk_bdd
  rw [Measure.le_iff]; intro s hs
  have hS₀m : MeasurableSet { x : EuclideanSpace ℝ (Fin d) | R₀ ≤ ‖x‖ } :=
    measurableSet_le measurable_const continuous_norm.measurable
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, withDensity_apply _ (hs.inter hS₀m),
    withDensity_apply _ (hs.inter hS₀m), Measure.restrict_restrict (hs.inter hS₀m)]
  exact (lintegral_mono_ae <| (ae_restrict_mem ((hs.inter hS₀m).inter hDm)).mono fun x h ↦
    ENNReal.ofReal_le_ofReal (hw_tail x h.2 h.1.2)).trans
      (lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl)

/-- Relative admissibility for Freud-type exponentially decaying measures (`ex:freud`,
`subspaces.tex:323-369`) under induced sampling when `L_inf > 0`. -/
theorem isRelAdmissible_induced_of_freud {d : ℕ} (hd : 0 < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {N : ℕ} (hN : 0 < N) {φ : Fin N → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : IsL2Orthonormal μ φ)
    {Lfn : trialSubmodule φ →ₗ[ℂ] ℂ} (hL : Lfn ≠ 0) (hLinf : 0 < rieszRepInf μ φ Lfn)
    {C α C_tilde p R₀ : ℝ} (hC : 0 < C) (hα : 0 < α) (hCt : 0 < C_tilde) (hp : 0 ≤ p)
    (hμ_dom : μ.restrict { x : EuclideanSpace ℝ (Fin d) | R₀ ≤ ‖x‖ } ≤
      (volume.withDensity (fun x ↦ ENNReal.ofReal (C * Real.exp (-‖x‖ ^ α)))).restrict
        { x : EuclideanSpace ℝ (Fin d) | R₀ ≤ ‖x‖ })
    (hk_bdd : ∀ x : EuclideanSpace ℝ (Fin d), christoffel φ x ≤ C_tilde * (1 + ‖x‖ ^ (2 * p))) :
    IsRelAdmissible μ φ Lfn (inducedDensity φ) :=
  isRelAdmissible_induced_of_christoffel_tail hN hφ hL hLinf
    (christoffel_tail_tendsto_zero_of_freud hd hφ hC hα hCt hp hμ_dom hk_bdd)

end FreudExample

/-! ### 6. Comparison Witness (`sssec:admissibility-comparison`, `preliminaries.tex:1068-1126`) -/

section ComparisonWitness

/-- Ambient measure `μ = volume.restrict [0, 1]` for the separation witness. -/
def sepWitnessMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

lemma sepWitnessMeasure_def : sepWitnessMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

/-- Orthonormal singleton basis `φ₀(x) = √3 x` on `[0, 1]` (`β = 1`, `d = 1`). -/
def sepWitnessBasis : Fin 1 → ℝ → ℂ := fun _ x ↦ ((Real.sqrt 3 * x : ℝ) : ℂ)

lemma sepWitnessBasis_def :
    sepWitnessBasis = fun (_ : Fin 1) (x : ℝ) ↦ ((Real.sqrt 3 * x : ℝ) : ℂ) := by rfl

@[simp] lemma sepWitnessBasis_apply (i : Fin 1) (x : ℝ) :
    sepWitnessBasis i x = ((Real.sqrt 3 * x : ℝ) : ℂ) := by rfl

/-- The singleton basis `sepWitnessBasis` is `L²(sepWitnessMeasure)`-orthonormal. -/
theorem isL2Orthonormal_sepWitness : IsL2Orthonormal sepWitnessMeasure sepWitnessBasis := by
  rw [isL2Orthonormal_def]
  have hmeas (n : Fin 1) : Measurable (sepWitnessBasis n) :=
    Complex.continuous_ofReal.measurable.comp (continuous_const.mul continuous_id).measurable
  refine ⟨hmeas, fun n ↦ (memLp_norm_iff (hmeas n).aestronglyMeasurable).mp ?_, fun i j ↦ ?_⟩
  · rw [memLp_two_iff_integrable_sq (hmeas n).norm.aestronglyMeasurable, sepWitnessMeasure_def]
    exact (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).norm).pow 2)
      |>.continuousOn.integrableOn_Icc
  · obtain rfl : i = j := Subsingleton.elim i j
    simp only [↓reduceIte, sepWitnessBasis_apply, sepWitnessMeasure_def]
    rw [show (fun x : ℝ ↦ star ((Real.sqrt 3 * x : ℝ) : ℂ) * ((Real.sqrt 3 * x : ℝ) : ℂ)) =
        fun x : ℝ ↦ ((3 * x ^ 2 : ℝ) : ℂ) by
      ext x; simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)], integral_complex_ofReal,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_pow, ← Complex.ofReal_one]
    congr 1; norm_num

private lemma christoffel_sepWitness_eq (x : ℝ) : christoffel sepWitnessBasis x = 3 * x ^ 2 := by
  rw [christoffel_def, Fin.sum_univ_one, sepWitnessBasis_apply, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]

/-- Riesz functional `L(v) = ∫ star(φ₀) v dμ` with representer `φ₀`. -/
def sepWitnessLfn : trialSubmodule sepWitnessBasis →ₗ[ℂ] ℂ where
  toFun v := ∫ x, star (sepWitnessBasis 0 x) * v.1 x ∂sepWitnessMeasure
  map_add' u v := by
    have hi (w : trialSubmodule sepWitnessBasis) := trialSubmodule_integrable_conj_mul
      isL2Orthonormal_sepWitness (basis_mem_trialSubmodule sepWitnessBasis 0) w.2
    simpa only [Submodule.coe_add, Pi.add_apply, mul_add] using integral_add (hi u) (hi v)
  map_smul' c v := by simpa [mul_left_comm, smul_eq_mul] using
    integral_const_mul c (fun x ↦ star (sepWitnessBasis 0 x) * v.1 x)

@[simp] lemma sepWitnessLfn_apply (v : trialSubmodule sepWitnessBasis) :
    sepWitnessLfn v = ∫ x, star (sepWitnessBasis 0 x) * v.1 x ∂sepWitnessMeasure := by rfl

/-- The Riesz representer of `sepWitnessLfn` is `φ₀`. -/
theorem rieszRep_sepWitness : rieszRep sepWitnessBasis sepWitnessLfn = sepWitnessBasis 0 := by
  rw [rieszRep_def, Fin.sum_univ_one, momentVector_def]; dsimp only
  rw [sepWitnessLfn_apply, isL2Orthonormal_sepWitness.integral_conj_mul 0 0]; simp

/-- The dual norm of `sepWitnessLfn` is `1`. -/
theorem funcOpNorm_sepWitness : funcOpNorm sepWitnessMeasure sepWitnessBasis sepWitnessLfn = 1 := by
  rw [funcOpNorm_eq_norm_momentVector isL2Orthonormal_sepWitness, Fin.sum_univ_one,
    momentVector_def]
  dsimp only; rw [sepWitnessLfn_apply, isL2Orthonormal_sepWitness.integral_conj_mul 0 0]; simp

/-- The functional `sepWitnessLfn` is nonzero. -/
theorem sepWitnessLfn_ne_zero : sepWitnessLfn ≠ 0 := fun h0 ↦ by
  have h1 := funcOpNorm_sepWitness
  rw [h0, (funcOpNorm_eq_zero_iff isL2Orthonormal_sepWitness 0).mpr rfl] at h1; norm_num at h1

/-- The separation witness is relatively admissible (`cos γ ≡ 1`). -/
theorem isRelAdmissible_sepWitness :
    IsRelAdmissible sepWitnessMeasure sepWitnessBasis sepWitnessLfn
      (inducedDensity sepWitnessBasis) := by
  rw [isRelAdmissible_def]; refine ⟨?_, tendsto_const_nhds.congr' ?_⟩
  · rw [samplingParamQ_inducedDensity one_pos isL2Orthonormal_sepWitness]; simp
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with J hJ
  have hcos (x : ℝ) : cosGamma sepWitnessMeasure sepWitnessBasis sepWitnessLfn x = 1 := by
    by_cases hx0 : x = 0
    · exact cosGamma_eq_one_of_christoffel_eq_zero _ _ _ (by simp [christoffel_def, hx0])
    · have hk_pos : 0 < christoffel sepWitnessBasis x := by
        rw [christoffel_sepWitness_eq]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx0)
      rw [cosGamma_eq_of_pos isL2Orthonormal_sepWitness sepWitnessLfn_ne_zero hk_pos,
        rieszRep_sepWitness, funcOpNorm_sepWitness, one_mul, christoffel_def, Fin.sum_univ_one,
        sepWitnessBasis_apply, Complex.norm_real, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs,
        div_self (abs_ne_zero.mpr (mul_ne_zero (by positivity) hx0))]
  rw [relTailProb_eq_measureReal, show { x : ℝ | cosGamma sepWitnessMeasure sepWitnessBasis
      sepWitnessLfn x ≤ J ^ (-(1 / 2 : ℝ)) } = ∅ from by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hcos x]
    rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]
    exact inv_lt_one_of_one_lt₀ ((Real.lt_sqrt zero_le_one).mpr (by simpa using hJ)),
    measureReal_empty, mul_zero]

/-- The separation witness is absolutely admissible (`A_{L,ρ} = 1` a.e.). -/
theorem isAbsAdmissible_sepWitness :
    IsAbsAdmissible sepWitnessMeasure sepWitnessBasis sepWitnessLfn
      (inducedDensity sepWitnessBasis) := by
  have hτ := isSamplingDensity_inducedDensity one_pos isL2Orthonormal_sepWitness
  refine isAbsAdmissible_of_memLp isL2Orthonormal_sepWitness sepWitnessLfn hτ (by
    rw [samplingParamQ_inducedDensity one_pos isL2Orthonormal_sepWitness]; simp) ?_
  rw [memLp_two_iff_integrable_sq ((measurable_absAmpFactor isL2Orthonormal_sepWitness
    sepWitnessLfn hτ.measurable).aestronglyMeasurable), integrable_samplingMeasure_iff hτ]
  have hae_ne : ∀ᵐ x ∂sepWitnessMeasure, x ≠ 0 := ae_iff.mpr (by
    rw [show { x : ℝ | ¬ x ≠ 0 } = {0} by ext; simp]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton 0).le) bot_le)
  have : IsFiniteMeasure sepWitnessMeasure := ⟨by simp [sepWitnessMeasure_def]⟩
  refine (integrable_const (1 : ℝ)).congr (Filter.EventuallyEq.symm ?_)
  filter_upwards [hae_ne] with x hx0
  have hk_pos : 0 < christoffel sepWitnessBasis x := by
    rw [christoffel_sepWitness_eq]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx0)
  rw [smul_eq_mul, absAmpFactor_def, inducedDensity_def, funcOpNorm_sepWitness, one_mul,
    Nat.cast_one, div_one, div_pow, Real.sq_sqrt hk_pos.le]; field_simp [hk_pos.ne']

/-- The separation witness fails reference-weight Orlicz concentration for `W ≡ 1`. -/
theorem not_hasRefWeightConcentration_sepWitness :
    ¬ HasRefWeightConcentration sepWitnessMeasure sepWitnessBasis sepWitnessLfn
      (inducedDensity sepWitnessBasis) (fun _ ↦ 1) := by
  intro hconc
  have hτ := isSamplingDensity_inducedDensity one_pos isL2Orthonormal_sepWitness
  rw [hasRefWeightConcentration_iff_exists_exp_integral_le_two isL2Orthonormal_sepWitness
    sepWitnessLfn hτ measurable_const (fun _ ↦ zero_le_one)] at hconc
  obtain ⟨c, hc_pos, hexp_int, _⟩ := hconc
  rw [integrable_samplingMeasure_iff hτ] at hexp_int
  have hexp_Ioo := hexp_int.mono_measure (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
  set a : ℝ := c * Real.sqrt 3; have ha_pos : 0 < a := mul_pos hc_pos (by positivity)
  suffices hconst_int : IntegrableOn (fun x : ℝ ↦ (1 / (2 * a ^ 3)) * x ^ (-1 : ℝ))
      (Set.Ioo (0 : ℝ) 1) volume from
    absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp
      (IntegrableOn.congr_fun (hconst_int.const_mul (2 * a ^ 3))
        (fun _ _ ↦ by field_simp [ha_pos.ne']) measurableSet_Ioo)) (by norm_num)
  refine hexp_Ioo.mono' ((measurable_const.mul (measurable_id.pow_const (-1)))
    |>.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x (hx : x ∈ Set.Ioo 0 1)
  have hx_pos := hx.1
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hx_pos.le _))]
  have h_tau : inducedDensity sepWitnessBasis x = 3 * x ^ 2 := by
    simp [inducedDensity_def, christoffel_sepWitness_eq]
  have h_mag : refWeightMag sepWitnessBasis sepWitnessLfn (inducedDensity sepWitnessBasis)
      (fun _ ↦ 1) x = 1 / (Real.sqrt 3 * x) := by
    rw [refWeightMag_def, div_one, norm_refWeight_of_nonneg _ _ (hτ.nonneg x), rieszRep_sepWitness,
      sepWitnessBasis_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity), h_tau,
      show 3 * x ^ 2 = Real.sqrt 3 ^ 2 * x ^ 2 from (by rw [Real.sq_sqrt (by norm_num)])]
    field_simp [hx_pos.ne']
  rw [smul_eq_mul, h_tau, h_mag, show (1 / (2 * a ^ 3)) * x ^ (-1 : ℝ) =
    (3 * x ^ 2) * (((1 / (Real.sqrt 3 * x)) / c) ^ 3 / 6) from by
      rw [Real.rpow_neg_one]; dsimp only [a]; field_simp [hx_pos.ne', hc_pos.ne']; ring]
  exact mul_le_mul_of_nonneg_left ((le_trans (by norm_num [Nat.factorial])
    ((Finset.single_le_sum (f := fun i : ℕ ↦ ((1 / (Real.sqrt 3 * x)) / c) ^ i /
      (Nat.factorial i : ℝ)) (fun _ _ ↦ by positivity) (by norm_num : 3 ∈ Finset.range 4))
      |>.trans (Real.sum_le_exp_of_nonneg (by positivity) 4)))) (by positivity)

/-- Summary separation theorem (`sssec:admissibility-comparison`, `preliminaries.tex:1065-1126`). -/
theorem exists_relAdmissible_absAdmissible_not_hasRefWeightConcentration :
    ∃ (μ : Measure ℝ) (φ : Fin 1 → ℝ → ℂ) (Lfn : trialSubmodule φ →ₗ[ℂ] ℂ)
      (τsq W : ℝ → ℝ),
      IsL2Orthonormal μ φ ∧ IsSamplingDensity μ φ τsq ∧
      IsRelAdmissible μ φ Lfn τsq ∧ IsAbsAdmissible μ φ Lfn τsq ∧
      ¬ HasRefWeightConcentration μ φ Lfn τsq W :=
  ⟨sepWitnessMeasure, sepWitnessBasis, sepWitnessLfn, inducedDensity sepWitnessBasis, fun _ ↦ 1,
    isL2Orthonormal_sepWitness,
    isSamplingDensity_inducedDensity one_pos isL2Orthonormal_sepWitness,
    isRelAdmissible_sepWitness, isAbsAdmissible_sepWitness,
    not_hasRefWeightConcentration_sepWitness⟩

end ComparisonWitness
end Papers.arxiv_2609_09506
end
