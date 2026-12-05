module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Upadhyay, Siddhartha Ganguly,
   Debasish Chatterjee, "Exact Solutions to a Class of Constrained Optimal Control Problems via
   Lossless Convexification for Digital Control", arXiv:2607.12109,
   https://arxiv.org/abs/2607.12109, DOI: https://doi.org/10.1016/j.automatica.2026.113169.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalStability.ConvexSampling
public import Papers.arxiv_2607_12109.CSIPFormulation
public import Papers.arxiv_2607_12109.ProblemSetup

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Results for Lossless Convexification and Exact CSIP Optimal Control

Formalizes the four main theorems of `Problem_Setup.tex` and `main_results.tex`
(`arXiv:2607.12109`):

1. **Repaired Theorem 1 (Lossless Convexification)**: under Kalman controllability
   `Matrix.IsControllable P.A P.B`, trivial output/terminal/state constraints (`P.C = 0`,
   `P.rF = 0`, `P.stateSubspace = ⊤`), and nontrivial linear terminal cost (`P.cF.linear ≠ 0`),
   every optimal pair `(u_star, s_star)` of the convex relaxation satisfies
   `P.kappa (u_star t₀) = s_star t₀` at every interior joint continuity point `t₀ ∈ (0, P.T)`,
   yielding optimality for the original nonconvex OCP on piecewise-constant parametrizations,
   accompanied by a concrete `Fin 2` non-degenerate witness.
2. **Theorem 2 (CSIP Compactness, Convexity, and Attainment)**: the parameterized CSIP feasible
   set `P.csipFeasSet x0 N` is compact and convex and attains `P.csipOptimalValue x0 N`.
3. **Theorem 3 (Finite-Sample CSIP Extraction)**: unconditional infeasibility detection,
   unconditional lower semicontinuity, and unconditional exact finite-sample value recovery for
   linear-subspace constraints using `du * N + N` sample points, together with continuity under
   `P.HasStrictSlater` and a generalization to closed convex path constraints `X` with Slater
   feasibility.
4. **Theorem 4 (Tikhonov-Regularized Optimizer Extraction)**: unique attainment of regularized
   CSIP minima, unconditional exact value recovery, convergence of finite-sample regularized
   minimizers as `ε → 0⁺` without near-monotonicity of `P.c` or strict Slater assumptions,
   canonical quadratic specialization, and strict-Slater continuity of the regularized sampled
   value.

## Main declarations

- `Papers.arxiv_2607_12109.lossless_convexification_of_controllable`,
  `Papers.arxiv_2607_12109.isOptimalControl_paramControlFun_of_isRelaxedOptimal`,
  `Papers.arxiv_2607_12109.mainResults_lossless_witness_fin_two`.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.terminalParamFeasSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.terminalParamFeasSet_def`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.mem_terminalParamFeasSet_iff`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.csipFeasSet_eq_fullFeasSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.sampledCsipFeasSet_eq_sampledFeasSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.csipOptimalValue_eq_fullValue`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.sampledValueFn_eq_sampledValue`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.regCsipOptimalValue_eq_fullValue`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.regSampledValueFn_eq_sampledValue`.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.csipFeasSet_isCompact`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.csipFeasSet_convex`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.exists_isMinOn_csipFeasSet`.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.exists_empty_sampledCsipFeasSet_of_empty_csipFeasSet`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.lowerSemicontinuousOn_sampledValueFn`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.exists_isMaxOn_sampledValueFn_eq_csipOptimalValue`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.continuousOn_sampledValueFn_of_strictSlater`,
  `Papers.arxiv_2607_12109.continuousOn_sampledValue_of_convex_slater`,
  `Papers.arxiv_2607_12109.exists_isMaxOn_sampledValue_of_convex_slater`.
- `Papers.arxiv_2607_12109.AnnularLinearOCP.existsUnique_regCsipMin`,
  `AnnularLinearOCP.exists_isMaxOn_regSampledValueFn_eq_regCsipOptimalValue`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.tendsto_regCsipMinimizer`,
  `Papers.arxiv_2607_12109.tendsto_regCsipMinimizer_canonical`,
  `Papers.arxiv_2607_12109.AnnularLinearOCP.continuousOn_regSampledValueFn_of_strictSlater`.

## Source correspondence

Anchored to `arXiv:2607.12109`:
- `Problem_Setup.tex` (`\label{COCP_criteria}`, Theorem 2.2).
- `main_results.tex` (`\label{lemm:feas:conv:comp}`, `\label{thm:sampling_thm}`,
  `\label{thrm:opt:extract}`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2607_12109

/-! ### 1. Repaired Theorem 1: Lossless Convexification -/

section LosslessConvexification

private lemma linearMap_apply_eq_dotProduct {dx : ℕ}
    (f : EuclideanSpace ℝ (Fin dx) →ₗ[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin dx)) :
    f y = (fun i : Fin dx ↦ f (EuclideanSpace.single i 1)) ⬝ᵥ y.ofLp := by
  have hy : y = ∑ i : Fin dx, y.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    apply (WithLp.equiv 2 (Fin dx → ℝ)).injective
    ext j; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma exp_add_mul_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp (s • A) * NormedSpace.exp (t • A) = NormedSpace.exp ((s + t) • A) := by
  rw [add_smul]
  exact (Matrix.exp_add_of_commute (s • A) (t • A)
    (((Commute.refl A).smul_left s).smul_right t)).symm

private lemma dotProduct_exp_mulVec_B {dx du : ℕ} (A : Matrix (Fin dx) (Fin dx) ℝ)
    (B : Matrix (Fin dx) (Fin du) ℝ) (q : Fin dx → ℝ) (T s : ℝ) (v : Fin du → ℝ) :
    q ⬝ᵥ (NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ v)) =
      (Bᵀ *ᵥ (NormedSpace.exp ((-s) • Aᵀ) *ᵥ (NormedSpace.exp (T • Aᵀ) *ᵥ q))) ⬝ᵥ v := by
  have hexp_t : (NormedSpace.exp ((T - s) • A))ᵀ = NormedSpace.exp ((T - s) • Aᵀ) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  have hexp_split : NormedSpace.exp ((T - s) • Aᵀ) *ᵥ q =
      NormedSpace.exp ((-s) • Aᵀ) *ᵥ (NormedSpace.exp (T • Aᵀ) *ᵥ q) := by
    rw [show T - s = -s + T by ring, ← exp_add_mul_exp Aᵀ (-s) T, Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hexp_t, hexp_split,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma integral_Icc_indicator_eq_intervalIntegral {a b T : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) (f : ℝ → ℝ) :
    ∫ s in (0 : ℝ)..T, (Icc a b).indicator f s = ∫ s in a..b, f s := by
  have hT : 0 ≤ T := (ha.le.trans hab).trans hb
  have hsub : Ioc (0 : ℝ) T ∩ Icc a b = Icc a b := by
    ext s; simp only [mem_inter_iff, mem_Ioc, mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨ha.trans_le h.1, h.2.trans hb⟩, h⟩⟩
  rw [intervalIntegral.integral_of_le hT, setIntegral_indicator measurableSet_Icc,
    hsub, setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hab]

private lemma continuous_exp_smul_local {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

private lemma continuous_matrix_mulVec_pair {p q : ℕ} :
    Continuous fun z : Matrix (Fin p) (Fin q) ℝ × (Fin q → ℝ) ↦ z.1 *ᵥ z.2 := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun z : Matrix (Fin p) (Fin q) ℝ × (Fin q → ℝ) ↦ ∑ j : Fin q, z.1 i j * z.2 j
  fun_prop

private lemma cF_sub_eq_neg_mul_gramian {dx du dr m : ℕ} {P : AnnularLinearOCP dx du dr m}
    (hT : 0 < P.T) (x0 : EuclideanSpace ℝ (Fin dx)) {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    (hu_pc : IsPiecewiseContinuousOn u_star 0 P.T) {a b η : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ P.T) {S : ℝ → ℝ} (hS_cont : Continuous S) :
    let q : Fin dx → ℝ := fun i ↦ P.cF.linear (EuclideanSpace.single i 1)
    let ξ : Fin dx → ℝ := NormedSpace.exp (P.T • P.Aᵀ) *ᵥ q
    let w_dir : ℝ → EuclideanSpace ℝ (Fin du) := fun s ↦
      WithLp.toLp 2 (S s • (P.Bᵀ *ᵥ (NormedSpace.exp ((-s) • P.Aᵀ) *ᵥ ξ)))
    let δu : ℝ → EuclideanSpace ℝ (Fin du) := (Icc a b).indicator fun s ↦ (-η) • w_dir s
    Continuous w_dir ∧ IsPiecewiseContinuousOn δu 0 P.T ∧
      P.cF (P.stateTrajectory x0 (fun s ↦ u_star s + δu s) P.T) -
        P.cF (P.stateTrajectory x0 u_star P.T) =
      (-η) * (ξ ⬝ᵥ (Matrix.weightedControllabilityGramian P.A P.B S a b *ᵥ ξ)) := by
  intro q ξ w_dir δu
  have hw_cont : Continuous w_dir :=
    (PiLp.continuous_toLp 2 (fun _ : Fin du ↦ ℝ)).comp (hS_cont.smul
      (continuous_matrix_mulVec_pair.comp (continuous_const.prodMk
        (continuous_matrix_mulVec_pair.comp (((continuous_exp_smul_local P.Aᵀ).comp
          continuous_neg).prodMk continuous_const)))))
  have hδu_pc : IsPiecewiseContinuousOn δu 0 P.T := by
    have hcont_w : ContinuousOn (fun s ↦ (-η) • w_dir s) (Icc a b) :=
      (hw_cont.const_smul (-η)).continuousOn
    simpa only [zero_add] using
      (isPiecewiseContinuousOn_const (0 : EuclideanSpace ℝ (Fin du)) 0 P.T).add_indicator hcont_w
  refine ⟨hw_cont, hδu_pc, ?_⟩
  have hsub := P.stateTrajectory_add_sub_eq x0 hT.le hu_pc hδu_pc P.T (right_mem_Icc.mpr hT.le)
  let F : ℝ → Fin dx → ℝ := fun s ↦ NormedSpace.exp ((P.T - s) • P.A) *ᵥ (P.B *ᵥ (δu s).ofLp)
  have hF_ind : F = (Icc a b).indicator fun s ↦
      NormedSpace.exp ((P.T - s) • P.A) *ᵥ (P.B *ᵥ ((-η) • (w_dir s).ofLp)) := by
    ext s i; by_cases hs : s ∈ Icc a b <;> simp [F, δu, hs, WithLp.ofLp_smul]
  have hF_int : IntervalIntegrable F volume 0 P.T := by
    have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((P.T - s) • P.A) :=
      (continuous_exp_smul_local P.A).comp (continuous_const.sub continuous_id)
    have hB : Continuous fun s : ℝ ↦ P.B *ᵥ ((-η) • (w_dir s).ofLp) :=
      continuous_matrix_mulVec_pair.comp (continuous_const.prodMk
        ((continuous_const (y := -η)).smul
          ((PiLp.continuous_ofLp 2 (fun _ : Fin du ↦ ℝ)).comp hw_cont)))
    rw [hF_ind, intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact ((continuous_matrix_mulVec_pair.comp
      (hexp.prodMk hB)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator
      measurableSet_Icc
  let L_q : (Fin dx → ℝ) →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ q ⬝ᵥ y, map_add' := fun _ _ ↦ dotProduct_add _ _ _,
      map_smul' := fun _ _ ↦ dotProduct_smul _ _ _ })
  have hcF_diff : P.cF (P.stateTrajectory x0 (fun s ↦ u_star s + δu s) P.T) -
      P.cF (P.stateTrajectory x0 u_star P.T) =
      q ⬝ᵥ (P.stateTrajectory x0 (fun s ↦ u_star s + δu s) P.T -
        P.stateTrajectory x0 u_star P.T).ofLp := by
    rw [← vsub_eq_sub, ← vsub_eq_sub, ← P.cF.linear_apply_vsub, vsub_eq_sub,
      linearMap_apply_eq_dotProduct]
  have h_integrand : (fun s ↦ q ⬝ᵥ F s) = (Icc a b).indicator fun s ↦
      (-η) * (S s * ((P.Bᵀ *ᵥ (NormedSpace.exp ((-s) • P.Aᵀ) *ᵥ ξ)) ⬝ᵥ
        (P.Bᵀ *ᵥ (NormedSpace.exp ((-s) • P.Aᵀ) *ᵥ ξ)))) := by
    ext s; by_cases hs : s ∈ Icc a b
    · have hδu_s : (δu s).ofLp =
          (-η * S s) • (P.Bᵀ *ᵥ (NormedSpace.exp ((-s) • P.Aᵀ) *ᵥ ξ)) := by
        simp only [δu, indicator_of_mem hs, w_dir, WithLp.ofLp_smul, smul_smul]
      simp only [F, indicator_of_mem hs, dotProduct_exp_mulVec_B, hδu_s, dotProduct_smul,
        smul_eq_mul]; ring
    · simp only [F, δu, indicator_of_notMem hs, WithLp.ofLp_zero, Matrix.mulVec_zero,
        dotProduct_zero]
  rw [hcF_diff, hsub]; change L_q (∫ s in (0 : ℝ)..P.T, F s) = _
  rw [← L_q.intervalIntegral_comp_comm hF_int]; change (∫ s in (0 : ℝ)..P.T, q ⬝ᵥ F s) = _
  rw [h_integrand, integral_Icc_indicator_eq_intervalIntegral ha hab hb,
    intervalIntegral.integral_const_mul,
    Matrix.dotProduct_weightedControllabilityGramian_mulVec P.A P.B hab hS_cont.continuousOn ξ]

/-- **Repaired Theorem 1 (Lossless Convexification, `Problem_Setup.tex`):** under Kalman
controllability `Matrix.IsControllable P.A P.B`, trivial state/output/terminal constraints
(`P.stateSubspace = ⊤`, `P.C = 0`, `P.rF = 0`), and nontrivial linear terminal cost
(`P.cF.linear ≠ 0`), any optimal pair `(u_star, s_star)` of the convex relaxation satisfies
`P.kappa (u_star t₀) = s_star t₀` at every interior joint continuity point `t₀ ∈ Ioo 0 P.T`. -/
theorem lossless_convexification_of_controllable
    {dx du dr m : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (hx_top : P.stateSubspace = ⊤) (hC : P.C = 0) (hrF : P.rF = 0)
    (hcF_ne : P.cF.linear ≠ 0) (hctrl : Matrix.IsControllable P.A P.B)
    {x0 : EuclideanSpace ℝ (Fin dx)} {u_star : ℝ → EuclideanSpace ℝ (Fin du)}
    {s_star : ℝ → ℝ} (hopt : P.IsRelaxedOptimal x0 u_star s_star)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 P.T)
    (hu_cont : ContinuousAt u_star t₀) (hs_cont : ContinuousAt s_star t₀) :
    P.kappa (u_star t₀) = s_star t₀ := by
  by_contra h_ne
  have hfeas := hopt.1
  rw [AnnularLinearOCP.isRelaxedFeasible_iff] at hfeas
  have hle_t₀ : P.kappa (u_star t₀) ≤ s_star t₀ :=
    (hfeas.2.2.2.2 t₀ (Ioo_subset_Icc_self ht₀)).2.2
  have hgap_pos : 0 < s_star t₀ - P.kappa (u_star t₀) := sub_pos.mpr (lt_of_le_of_ne hle_t₀ h_ne)
  let gap : ℝ := s_star t₀ - P.kappa (u_star t₀)
  have hnhds : (fun t ↦ s_star t - P.kappa (u_star t)) ⁻¹' Ioi (gap / 2) ∩ Ioo 0 P.T ∈ 𝓝 t₀ :=
    Filter.inter_mem
      ((hs_cont.sub (hP.continuous_kappa.continuousAt.comp hu_cont)).preimage_mem_nhds
        (Ioi_mem_nhds (half_lt_self hgap_pos)))
      (isOpen_Ioo.mem_nhds ht₀)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hIcc_sub : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      gap / 2 < s_star t - P.kappa (u_star t) ∧ t ∈ Ioo 0 P.T := fun t ht ↦ hr_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδ_eq : δ = r / 2 := rfl
    exact ⟨by linarith [ht.1, hδ_eq], by linarith [ht.2, hδ_eq]⟩
  have ha_pos : 0 < t₀ - δ := (hIcc_sub (t₀ - δ) ⟨le_rfl, by linarith⟩).2.1
  have hb_lt : t₀ + δ < P.T := (hIcc_sub (t₀ + δ) ⟨by linarith, le_rfl⟩).2.2
  have hab_lt : t₀ - δ < t₀ + δ := by linarith
  let q : Fin dx → ℝ := fun i ↦ P.cF.linear (EuclideanSpace.single i 1)
  have hq_ne : q ≠ 0 := fun hq0 ↦ hcF_ne <| by
    ext y; rw [LinearMap.zero_apply, linearMap_apply_eq_dotProduct]
    change q ⬝ᵥ y.ofLp = 0; rw [hq0, zero_dotProduct]
  let ξ : Fin dx → ℝ := NormedSpace.exp (P.T • P.Aᵀ) *ᵥ q
  have hξ_ne : ξ ≠ 0 := fun hξ0 ↦ hq_ne <| calc
    q = (1 : Matrix (Fin dx) (Fin dx) ℝ) *ᵥ q := (Matrix.one_mulVec q).symm
    _ = (NormedSpace.exp ((-P.T) • P.Aᵀ) * NormedSpace.exp (P.T • P.Aᵀ)) *ᵥ q := by
      rw [exp_add_mul_exp P.Aᵀ (-P.T) P.T, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    _ = NormedSpace.exp ((-P.T) • P.Aᵀ) *ᵥ ξ := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [hξ0, Matrix.mulVec_zero]
  let S : ℝ → ℝ := fun s ↦ max 0 (1 - |s - t₀| / δ)
  have hS_cont : Continuous S := continuous_const.max
    (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ))
  have hW_posDef : (Matrix.weightedControllabilityGramian P.A P.B S (t₀ - δ) (t₀ + δ)).PosDef :=
    Matrix.posDef_weightedControllabilityGramian_of_isControllable hctrl hab_lt
      hS_cont.continuousOn (fun s _ ↦ le_max_left 0 _) ⟨t₀, ⟨by linarith, by linarith⟩, by
        simp only [S, sub_self, abs_zero, zero_div, sub_zero]
        exact lt_of_lt_of_le zero_lt_one (le_max_right 0 1)⟩
  have hquad_pos : 0 < ξ ⬝ᵥ
      (Matrix.weightedControllabilityGramian P.A P.B S (t₀ - δ) (t₀ + δ) *ᵥ ξ) := by
    simpa [star_trivial] using hW_posDef.dotProduct_mulVec_pos hξ_ne
  let w_dir : ℝ → EuclideanSpace ℝ (Fin du) := fun s ↦
    WithLp.toLp 2 (S s • (P.Bᵀ *ᵥ (NormedSpace.exp ((-s) • P.Aᵀ) *ᵥ ξ)))
  have hw_cont : Continuous w_dir :=
    (cF_sub_eq_neg_mul_gramian (η := 0) hP.T_pos x0 hfeas.1 ha_pos hab_lt.le hb_lt.le hS_cont).1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw_cont.continuousOn (s := Icc (t₀ - δ) (t₀ + δ)))
  let M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  obtain ⟨L_lip, hLip⟩ := hP.2.2.2.1
  let η : ℝ := (gap / 2) / ((L_lip : ℝ) * M₀ + 1)
  have hη_pos : 0 < η := div_pos (half_pos hgap_pos) (by positivity)
  let δu : ℝ → EuclideanSpace ℝ (Fin du) :=
    (Icc (t₀ - δ) (t₀ + δ)).indicator fun s ↦ (-η) • w_dir s
  obtain ⟨_, hδu_pc, hcF_val⟩ :=
    cF_sub_eq_neg_mul_gramian (η := η) hP.T_pos x0 hfeas.1 ha_pos hab_lt.le hb_lt.le hS_cont
  have hfeas_new : P.IsRelaxedFeasible x0 (fun s ↦ u_star s + δu s) s_star := by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff]
    refine ⟨hfeas.1.add hδu_pc, hfeas.2.1, by rw [hrF]; rfl,
      by rw [hx_top]; exact fun _ _ ↦ Submodule.mem_top, fun t ht ↦ ?_⟩
    refine ⟨(hfeas.2.2.2.2 t ht).1, fun j ↦ by simpa [hC] using (hfeas.2.2.2.2 t ht).2.1 j, ?_⟩
    by_cases ht_mem : t ∈ Icc (t₀ - δ) (t₀ + δ)
    · have hδu_norm : ‖δu t‖ ≤ η * M₀ := by
        rw [show δu t = (-η) • w_dir t from indicator_of_mem ht_mem _, norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
        exact mul_le_mul_of_nonneg_left ((hM t ht_mem).trans (le_max_left M 0)) hη_pos.le
      have hdist := ((le_abs_self _).trans_eq (Real.dist_eq _ _).symm).trans
        (hLip.dist_le_mul (u_star t + δu t) (u_star t))
      rw [dist_eq_norm, add_sub_cancel_left] at hdist
      have hLM : (L_lip : ℝ) * ‖δu t‖ ≤ gap / 2 := calc
        (L_lip : ℝ) * ‖δu t‖ ≤ (L_lip : ℝ) * (η * M₀) :=
          mul_le_mul_of_nonneg_left hδu_norm L_lip.coe_nonneg
        _ = (gap / 2) * (((L_lip : ℝ) * M₀) / ((L_lip : ℝ) * M₀ + 1)) := by simp only [η]; ring
        _ ≤ (gap / 2) * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = gap / 2 := mul_one _
      linarith [(hIcc_sub t ht_mem).1]
    · dsimp only [δu]; rw [indicator_of_notMem ht_mem _, add_zero]; exact (hfeas.2.2.2.2 t ht).2.2
  have hcF_lt : P.cF (P.stateTrajectory x0 (fun s ↦ u_star s + δu s) P.T) <
      P.cF (P.stateTrajectory x0 u_star P.T) := by
    have hneg := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη_pos) hquad_pos
    linarith [hcF_val]
  have hcost_lt : P.relaxedCost x0 (fun s ↦ u_star s + δu s) s_star <
      P.relaxedCost x0 u_star s_star := by
    rw [AnnularLinearOCP.relaxedCost_def, AnnularLinearOCP.relaxedCost_def]; linarith
  exact (hcost_lt.not_ge (hopt.2 (fun s ↦ u_star s + δu s) s_star hfeas_new)).elim

private lemma paramControlFun_and_paramSlackFun_apply_same_index {du N : ℕ} (hN : 0 < N)
    (T : ℝ) (w : ParamSpace du N) (t : ℝ) :
    ∃ k : Fin N, paramControlFun T N w.1 t = w.1 k ∧ paramSlackFun T N w.2 t = w.2 k := by
  let idx := min ⌊(t - 0) / Dynamics.timeGridStep 0 T N⌋₊ (N - 1)
  have hidx : idx < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN zero_lt_one)
  refine ⟨⟨idx, hidx⟩, ?_, ?_⟩
  · rw [paramControlFun_def, Dynamics.clampedPiecewiseConstFun_apply]
    exact dite_eq_left_of_eq_true (eq_true hidx)
  · rw [paramSlackFun_def, Dynamics.clampedPiecewiseConstFun_apply]
    exact dite_eq_left_of_eq_true (eq_true hidx)

/-- Piecewise-constant lossless convexification corollary: under the hypotheses of
`lossless_convexification_of_controllable`, if
`(paramControlFun P.T N w.1, paramSlackFun P.T N w.2)` (`0 < N`) is relaxed-optimal, then
`P.kappa (w.1 k) = w.2 k` for all `k : Fin N`, equality holds everywhere on `[0, P.T]`, and
`paramControlFun P.T N w.1` is optimal for the original nonconvex OCP. -/
theorem isOptimalControl_paramControlFun_of_isRelaxedOptimal
    {dx du dr m N : ℕ} {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (hx_top : P.stateSubspace = ⊤) (hC : P.C = 0) (hrF : P.rF = 0)
    (hcF_ne : P.cF.linear ≠ 0) (hctrl : Matrix.IsControllable P.A P.B)
    (hN : 0 < N) {x0 : EuclideanSpace ℝ (Fin dx)} {w : ParamSpace du N}
    (hopt : P.IsRelaxedOptimal x0 (paramControlFun P.T N w.1) (paramSlackFun P.T N w.2)) :
    (∀ k : Fin N, P.kappa (w.1 k) = w.2 k) ∧
    (∀ t ∈ Icc 0 P.T, P.kappa (paramControlFun P.T N w.1 t) = paramSlackFun P.T N w.2 t) ∧
    P.IsOptimalControl x0 (paramControlFun P.T N w.1) := by
  have hk_eq : ∀ k : Fin N, P.kappa (w.1 k) = w.2 k := fun k ↦ by
    let a := Dynamics.timeGridNode 0 P.T N k.1
    let b := Dynamics.timeGridNode 0 P.T N (k.1 + 1)
    let t₀ := (a + b) / 2
    have hab : a < b := Dynamics.strictMono_timeGridNode hP.T_pos hN (Nat.lt_succ_self k.1)
    have ha0 : 0 ≤ a := by
      have h0 := Dynamics.monotone_timeGridNode hP.T_pos.le N (Nat.zero_le k.1)
      rwa [Dynamics.timeGridNode_zero] at h0
    have hbT : b ≤ P.T := by
      have hT := Dynamics.monotone_timeGridNode hP.T_pos.le N k.2
      rwa [Dynamics.timeGridNode_eq_right 0 P.T hN.ne'] at hT
    have ht₀_Ioo : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have ht₀_PT : t₀ ∈ Ioo 0 P.T := ⟨by linarith [ha0, ht₀_Ioo.1], by linarith [hbT, ht₀_Ioo.2]⟩
    have hu_ev : paramControlFun P.T N w.1 =ᶠ[𝓝 t₀] fun _ ↦ w.1 k :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_Ioo) fun _ hs ↦
        paramControlFun_eq_of_mem_Ico hP.T_pos hN k.2 w.1 (Ioo_subset_Ico_self hs)
    have hs_ev : paramSlackFun P.T N w.2 =ᶠ[𝓝 t₀] fun _ ↦ w.2 k :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀_Ioo) fun _ hs ↦
        paramSlackFun_eq_of_mem_Ico hP.T_pos hN k.2 w.2 (Ioo_subset_Ico_self hs)
    have hloss := lossless_convexification_of_controllable hP hx_top hC hrF hcF_ne hctrl hopt
      ht₀_PT (continuousAt_const.congr hu_ev.symm) (continuousAt_const.congr hs_ev.symm)
    rwa [paramControlFun_eq_of_mem_Ico hP.T_pos hN k.2 w.1 (Ioo_subset_Ico_self ht₀_Ioo),
      paramSlackFun_eq_of_mem_Ico hP.T_pos hN k.2 w.2 (Ioo_subset_Ico_self ht₀_Ioo)] at hloss
  have h_all_eq : ∀ t : ℝ,
      P.kappa (paramControlFun P.T N w.1 t) = paramSlackFun P.T N w.2 t := fun t ↦ by
    obtain ⟨k, hk1, hk2⟩ := paramControlFun_and_paramSlackFun_apply_same_index hN P.T w t
    rw [hk1, hk2, hk_eq k]
  refine ⟨hk_eq, fun t _ ↦ h_all_eq t, P.isOptimalControl_of_isRelaxedOptimal_of_ae_eq hP hopt
    (fun t ht ↦ ?_) (ae_of_all _ h_all_eq)⟩
  rw [h_all_eq t]; exact ((AnnularLinearOCP.isRelaxedFeasible_iff.mp hopt.1).2.2.2.2 t ht).1.1

private def witnessShiftA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
private def witnessShiftB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
private def witnessShiftCF : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  { toFun := fun x ↦ x.ofLp 0
    linear := { toFun := fun x ↦ x.ofLp 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    map_vadd' := fun _ _ ↦ rfl }
private noncomputable def witnessShiftOCP : AnnularLinearOCP 2 2 1 1 where
  T := 1; A := witnessShiftA; B := witnessShiftB; v := 0; rF := 0; stateSubspace := ⊤
  kappa := norm; rho1 := 1; rho2 := 2; C := 0; d := fun _ ↦ 1; c := id; cF := witnessShiftCF

private lemma witnessShiftOCP_isRegular : witnessShiftOCP.IsRegular := by
  rw [AnnularLinearOCP.isRegular_iff]
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, zero_lt_one,
    fun M ↦ ⟨M, fun _ hx ↦ hx⟩, ⟨1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    convexOn_norm convex_univ, norm_nonneg, fun _ hu ↦ norm_pos_iff.mpr hu,
    ⟨zero_lt_one, by norm_num [witnessShiftOCP]⟩, ?_, convexOn_id (convex_Ici 0),
    fun _ hs ↦ hs, fun _ hs ↦ hs, (LipschitzWith.id (α := ℝ)).locallyLipschitz.locallyLipschitzOn⟩
  · change |‖x‖ - ‖y‖| ≤ (1 : ℝ) * dist x y; rw [one_mul, dist_eq_norm]
    exact abs_norm_sub_norm_le x y
  · refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩; rw [AnnularLinearOCP.mem_controlConstraintSet_iff]
    have hnorm1 : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    refine ⟨by change 1 ≤ ‖_‖; linarith, by change ‖_‖ ≤ 2; linarith, fun _ ↦ by
      simp [witnessShiftOCP]⟩

private lemma witnessShiftOCP_exp (τ : ℝ) :
    NormedSpace.exp (τ • witnessShiftA) = 1 + τ • witnessShiftA := by
  have hA2 : witnessShiftA ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessShiftA, pow_two, Matrix.mul_apply]
  rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro k hk; have hk2 : 2 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    rw [smul_pow, ← Nat.sub_add_cancel hk2, pow_add witnessShiftA, hA2, mul_zero, smul_zero,
      smul_zero]

private lemma witnessShiftOCP_cF_trajectory {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : IsPiecewiseContinuousOn u 0 1) :
    witnessShiftOCP.cF (witnessShiftOCP.stateTrajectory 0 u 1) =
      ∫ s in (0 : ℝ)..1, (1 - s) * (u s).ofLp 0 := by
  have hpc : IsPiecewiseContinuousOn (fun s ↦ witnessShiftB *ᵥ (u s).ofLp) 0 1 :=
    hu.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
      (continuous_matrix_mulVec_pair.comp (continuous_const.prodMk
        (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))).continuousOn
  have hfor : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ (witnessShiftB *ᵥ (u s).ofLp))
      volume 0 1 := by
    have hAB : IsPiecewiseContinuousOn
        (fun s ↦ witnessShiftA *ᵥ (witnessShiftB *ᵥ (u s).ofLp)) 0 1 :=
      hpc.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        (continuous_matrix_mulVec_pair.comp (continuous_const.prodMk continuous_id)).continuousOn
    rw [show (fun s ↦ NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ (witnessShiftB *ᵥ (u s).ofLp)) =
        fun s ↦ (witnessShiftB *ᵥ (u s).ofLp) +
          (1 - s) • (witnessShiftA *ᵥ (witnessShiftB *ᵥ (u s).ofLp)) by
      ext s i; rw [witnessShiftOCP_exp (1 - s), Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec]]
    exact (hpc.intervalIntegrable zero_le_one).add
      ((hAB.intervalIntegrable zero_le_one).continuousOn_smul
        (continuous_const.sub continuous_id).continuousOn)
  let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
  have hst : witnessShiftOCP.cF (witnessShiftOCP.stateTrajectory 0 u 1) =
      proj0 (∫ s in (0 : ℝ)..1,
        NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ (witnessShiftB *ᵥ (u s).ofLp)) := by
    change (witnessShiftOCP.stateTrajectory 0 u 1).ofLp 0 = _
    rw [AnnularLinearOCP.stateTrajectory_ofLp, Matrix.linearVariationOfConstants_def]
    simp [witnessShiftOCP, proj0]
  rw [hst, ← proj0.intervalIntegral_comp_comm hfor]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change (NormedSpace.exp ((1 - s) • witnessShiftA) *ᵥ (witnessShiftB *ᵥ (u s).ofLp)) 0 =
    (1 - s) * (u s).ofLp 0
  rw [witnessShiftOCP_exp (1 - s), Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp [witnessShiftA, witnessShiftB, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Non-degenerate `Fin 2` intended-domain witness showing that all hypotheses of
`lossless_convexification_of_controllable` are jointly inhabited (`dx = du = 2`, `dr = m = 1`,
shift integrator `(A, B)`, `cF x = x₀`, `κ = norm`, `ρ₁ = 1 < ρ₂ = 2`, `C = 0`, `d = 1`,
`c = id`). -/
theorem mainResults_lossless_witness_fin_two :
    ∃ (P : AnnularLinearOCP 2 2 1 1) (x0 : EuclideanSpace ℝ (Fin 2))
      (u_star : ℝ → EuclideanSpace ℝ (Fin 2)) (s_star : ℝ → ℝ) (t₀ : ℝ),
      P.IsRegular ∧ P.stateSubspace = ⊤ ∧ P.C = 0 ∧ P.rF = 0 ∧
      P.cF.linear ≠ 0 ∧ Matrix.IsControllable P.A P.B ∧
      P.IsRelaxedOptimal x0 u_star s_star ∧ t₀ ∈ Ioo 0 P.T ∧
      ContinuousAt u_star t₀ ∧ ContinuousAt s_star t₀ ∧
      P.kappa (u_star t₀) = s_star t₀ := by
  have hcF_ne : witnessShiftOCP.cF.linear ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun h0 (WithLp.toLp 2 ![1, 0])
    change (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 at h1
    simp at h1
  have hctrl : Matrix.IsControllable witnessShiftOCP.A witnessShiftOCP.B := by
    rw [Matrix.isControllable_iff, eq_top_iff]
    intro y _
    have hy : y = y 0 • ((witnessShiftA ^ 1 * witnessShiftB) *ᵥ fun _ : Fin 2 ↦ 1) +
        y 1 • ((witnessShiftA ^ 0 * witnessShiftB) *ᵥ fun _ : Fin 2 ↦ 1) := by
      ext i; fin_cases i <;>
        simp [witnessShiftA, witnessShiftB, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
    rw [hy]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 1 _))
      (Submodule.smul_mem _ _ (Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 _))
  let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(-1 : ℝ), 0]
  let s_star : ℝ → ℝ := fun _ ↦ (1 : ℝ)
  have hT1 : witnessShiftOCP.T = 1 := rfl
  have hopt_feas : witnessShiftOCP.IsRelaxedFeasible 0 u_star s_star := by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff, hT1]
    refine ⟨isPiecewiseContinuousOn_const _ 0 1, isPiecewiseContinuousOn_const _ 0 1, rfl,
      fun _ _ ↦ Submodule.mem_top, fun _ _ ↦
        ⟨⟨le_rfl, by norm_num [witnessShiftOCP]⟩, fun _ ↦ by simp [witnessShiftOCP], ?_⟩⟩
    change ‖WithLp.toLp 2 ![(-1 : ℝ), (0 : ℝ)]‖ ≤ 1
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hstar_cost : witnessShiftOCP.relaxedCost 0 u_star s_star = 1 / 2 := by
    rw [AnnularLinearOCP.relaxedCost_def, hT1,
      witnessShiftOCP_cF_trajectory (isPiecewiseContinuousOn_const _ 0 1)]
    have hfn : (fun s : ℝ ↦ (1 - s) * (u_star s).ofLp 0) = fun s : ℝ ↦ s - 1 := by
      ext s; simp [u_star]
    have hint_id : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [hfn, intervalIntegral.integral_sub hint_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const,
      show ∫ t in (0 : ℝ)..1, witnessShiftOCP.c (s_star t) = 1 by simp [witnessShiftOCP, s_star]]
    norm_num
  have hlower : ∀ u s, witnessShiftOCP.IsRelaxedFeasible 0 u s →
      1 / 2 ≤ witnessShiftOCP.relaxedCost 0 u s := fun u s hfeas ↦ by
    rw [AnnularLinearOCP.isRelaxedFeasible_iff, hT1] at hfeas
    have hpc0 : IsPiecewiseContinuousOn (fun t ↦ (u t).ofLp 0) 0 1 :=
      hfeas.1.comp_continuousOn (mapsTo_univ _ _) isClosed_univ
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn
    have hint1 : IntervalIntegrable (fun t ↦ (1 - t) * (u t).ofLp 0) volume 0 1 :=
      (hpc0.intervalIntegrable zero_le_one).continuousOn_smul
        (continuous_const.sub continuous_id).continuousOn
    have hint2 : IntervalIntegrable (fun t ↦ s t) volume 0 1 :=
      hfeas.2.1.intervalIntegrable zero_le_one
    rw [AnnularLinearOCP.relaxedCost_def, hT1, witnessShiftOCP_cF_trajectory hfeas.1,
      show (∫ t in (0 : ℝ)..1, (1 - t) * (u t).ofLp 0) +
          ∫ t in (0 : ℝ)..1, witnessShiftOCP.c (s t) =
        ∫ t in (0 : ℝ)..1, ((1 - t) * (u t).ofLp 0 + s t) from
        (intervalIntegral.integral_add hint1 hint2).symm,
      show (1 / 2 : ℝ) = ∫ t in (0 : ℝ)..1, (t : ℝ) by simp [integral_id]]
    refine intervalIntegral.integral_mono_on zero_le_one (continuous_id.intervalIntegrable 0 1)
      (hint1.add hint2) fun t ht ↦ ?_
    have hpt := hfeas.2.2.2.2 t ht
    have h1s : 1 ≤ s t := hpt.1.1
    have hs_nonneg : 0 ≤ s t := by linarith
    have hku : ‖u t‖ ≤ s t := hpt.2.2
    have hn : ‖u t‖ ^ 2 = ((u t).ofLp 0) ^ 2 + ((u t).ofLp 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hle_sq : ‖u t‖ ^ 2 ≤ (s t) ^ 2 := by nlinarith [norm_nonneg (u t), hs_nonneg]
    have hsq : ((u t).ofLp 0) ^ 2 ≤ (s t) ^ 2 := by nlinarith [sq_nonneg ((u t).ofLp 1)]
    have hu0_ge : -(s t) ≤ (u t).ofLp 0 := by nlinarith
    nlinarith [ht.1, ht.2, h1s]
  have ht₀ : (1 / 2 : ℝ) ∈ Ioo 0 witnessShiftOCP.T := ⟨by norm_num, by norm_num [witnessShiftOCP]⟩
  have hopt : witnessShiftOCP.IsRelaxedOptimal 0 u_star s_star :=
    ⟨hopt_feas, fun u s h ↦ by linarith [hstar_cost, hlower u s h]⟩
  exact ⟨witnessShiftOCP, 0, u_star, s_star, 1 / 2, witnessShiftOCP_isRegular, rfl, rfl, rfl,
    hcF_ne, hctrl, hopt, ht₀, continuousAt_const, continuousAt_const,
    lossless_convexification_of_controllable witnessShiftOCP_isRegular rfl rfl rfl hcF_ne hctrl
      hopt ht₀ continuousAt_const continuousAt_const⟩

end LosslessConvexification

/-! ### 2. CSIP Bridge Lemmas and Theorem 2: Compactness, Convexity, and Attainment -/

section TheoremTwo

variable {dx du dr m : ℕ}

/-- Terminal-constrained admissible parameter set
`{w ∈ P.paramFeasSet N | P.rF (P.paramStateFun x0 N w.1 P.T) = 0}`. -/
def AnnularLinearOCP.terminalParamFeasSet (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) : Set (ParamSpace du N) :=
  { w ∈ P.paramFeasSet N | P.rF (P.paramStateFun x0 N w.1 P.T) = 0 }

theorem AnnularLinearOCP.terminalParamFeasSet_def (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) :
    P.terminalParamFeasSet x0 N =
      { w ∈ P.paramFeasSet N | P.rF (P.paramStateFun x0 N w.1 P.T) = 0 } := rfl

@[simp, grind =]
theorem AnnularLinearOCP.mem_terminalParamFeasSet_iff {P : AnnularLinearOCP dx du dr m}
    {x0 : EuclideanSpace ℝ (Fin dx)} {N : ℕ} {w : ParamSpace du N} :
    w ∈ P.terminalParamFeasSet x0 N ↔
      w ∈ P.paramFeasSet N ∧ P.rF (P.paramStateFun x0 N w.1 P.T) = 0 := Iff.rfl

private lemma continuous_terminalResidual {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    Continuous fun w : ParamSpace du N ↦ P.rF (P.paramStateFun x0 N w.1 P.T) :=
  ((P.rF.linear.continuous_of_finiteDimensional.comp
    (((P.continuous_paramStateFun x0 hP.T_pos hN (right_mem_Icc.mpr hP.T_pos.le)).comp
      continuous_fst).sub (continuous_const (y := (0 : EuclideanSpace ℝ (Fin dx)))))).add
      (continuous_const (y := P.rF 0))).congr fun w ↦ by
    change P.rF.linear (P.paramStateFun x0 N w.1 P.T - 0) + P.rF 0 =
      P.rF (P.paramStateFun x0 N w.1 P.T)
    rw [← vsub_eq_sub, P.rF.linear_apply_vsub, vsub_eq_sub, sub_add_cancel]

private lemma isCompact_terminalParamFeasSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    IsCompact (P.terminalParamFeasSet x0 N) := by
  rw [show P.terminalParamFeasSet x0 N = P.paramFeasSet N ∩
      (fun w : ParamSpace du N ↦ P.rF (P.paramStateFun x0 N w.1 P.T)) ⁻¹' {0} by ext w; simp]
  exact (P.isCompact_paramFeasSet hP N).inter_right
    (isClosed_singleton.preimage (continuous_terminalResidual hP x0 hN))

private lemma paramStateFun_affine_combo (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hT : 0 < P.T) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc 0 P.T) (u v : ParamSpace du N) {a b : ℝ} (hab : a + b = 1) :
    P.paramStateFun x0 N (a • u + b • v).1 t =
      a • P.paramStateFun x0 N u.1 t + b • P.paramStateFun x0 N v.1 t := by
  have hb_eq : b = 1 - a := by linarith
  have hline : (a • u + b • v).1 = AffineMap.lineMap v.1 u.1 a := by
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, AffineMap.lineMap_apply_module, hb_eq, add_comm]
  change P.paramStateAffineMap x0 hT hN t ht (a • u + b • v).1 =
    a • P.paramStateAffineMap x0 hT hN t ht u.1 + b • P.paramStateAffineMap x0 hT hN t ht v.1
  rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hb_eq]; abel

private lemma convex_terminalParamFeasSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    Convex ℝ (P.terminalParamFeasSet x0 N) := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
  rw [AnnularLinearOCP.mem_terminalParamFeasSet_iff] at hw₁ hw₂ ⊢
  refine ⟨P.convex_paramFeasSet hP N hw₁.1 hw₂.1 ha hb hab, ?_⟩
  let A_aff := P.rF.comp (P.paramStateAffineMap x0 hP.T_pos hN P.T (right_mem_Icc.mpr hP.T_pos.le))
  have hb_eq : b = 1 - a := by linarith
  have hline : (a • w₁ + b • w₂).1 = AffineMap.lineMap w₂.1 w₁.1 a := by
    rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, AffineMap.lineMap_apply_module, hb_eq, add_comm]
  change A_aff (a • w₁ + b • w₂).1 = 0
  rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
  change (1 - a) • P.rF (P.paramStateFun x0 N w₂.1 P.T) +
    a • P.rF (P.paramStateFun x0 N w₁.1 P.T) = 0
  rw [hw₁.2, hw₂.2, smul_zero, smul_zero, add_zero]

/-- Bridge identifying `P.csipFeasSet x0 N` with `VariationalAnalysis.fullFeasSet` factored
through `ContinuousLinearMap.fst`. -/
theorem AnnularLinearOCP.csipFeasSet_eq_fullFeasSet (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) :
    P.csipFeasSet x0 N =
      VariationalAnalysis.fullFeasSet (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx)))
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        (Icc 0 P.T) := by
  ext w; simp only [AnnularLinearOCP.mem_csipFeasSet_iff, VariationalAnalysis.mem_fullFeasSet_iff,
    AnnularLinearOCP.mem_terminalParamFeasSet_iff, ContinuousLinearMap.coe_fst',
    SetLike.mem_coe]; tauto

/-- Bridge identifying `P.sampledCsipFeasSet x0 N Tseq` with
`VariationalAnalysis.sampledFeasSet` factored through `ContinuousLinearMap.fst`. -/
theorem AnnularLinearOCP.sampledCsipFeasSet_eq_sampledFeasSet (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (Tseq : Fin (du * N + N) → ℝ) :
    P.sampledCsipFeasSet x0 N Tseq =
      VariationalAnalysis.sampledFeasSet (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx)))
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        Tseq := by
  ext w; simp only [AnnularLinearOCP.mem_sampledCsipFeasSet_iff,
    VariationalAnalysis.mem_sampledFeasSet_iff, AnnularLinearOCP.mem_terminalParamFeasSet_iff,
    ContinuousLinearMap.coe_fst', SetLike.mem_coe]; tauto

/-- Bridge identifying `P.csipOptimalValue x0 N` with `VariationalAnalysis.fullValue`. -/
theorem AnnularLinearOCP.csipOptimalValue_eq_fullValue (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) :
    P.csipOptimalValue x0 N =
      VariationalAnalysis.fullValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        (Icc 0 P.T) := by
  rw [AnnularLinearOCP.csipOptimalValue_def, VariationalAnalysis.fullValue_def,
    P.csipFeasSet_eq_fullFeasSet]

/-- Bridge identifying `P.sampledValueFn x0 N Tseq` with `VariationalAnalysis.sampledValue`. -/
theorem AnnularLinearOCP.sampledValueFn_eq_sampledValue (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (Tseq : Fin (du * N + N) → ℝ) :
    P.sampledValueFn x0 N Tseq =
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        Tseq := by
  rw [AnnularLinearOCP.sampledValueFn_def, VariationalAnalysis.sampledValue_def,
    P.sampledCsipFeasSet_eq_sampledFeasSet]

/-- Bridge identifying `P.regCsipOptimalValue x0 N η ε` with `VariationalAnalysis.fullValue`. -/
theorem AnnularLinearOCP.regCsipOptimalValue_eq_fullValue (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (η : ParamSpace du N → ℝ) (ε : ℝ) :
    P.regCsipOptimalValue x0 N η ε =
      VariationalAnalysis.fullValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.regParamObjective x0 N η ε)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        (Icc 0 P.T) := by
  rw [AnnularLinearOCP.regCsipOptimalValue_def, VariationalAnalysis.fullValue_def,
    P.csipFeasSet_eq_fullFeasSet]

/-- Bridge identifying `P.regSampledValueFn x0 N η ε Tseq` with
`VariationalAnalysis.sampledValue`. -/
theorem AnnularLinearOCP.regSampledValueFn_eq_sampledValue (P : AnnularLinearOCP dx du dr m)
    (x0 : EuclideanSpace ℝ (Fin dx)) (N : ℕ) (η : ParamSpace du N → ℝ) (ε : ℝ)
    (Tseq : Fin (du * N + N) → ℝ) :
    P.regSampledValueFn x0 N η ε Tseq =
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.regParamObjective x0 N η ε)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        Tseq := by
  rw [AnnularLinearOCP.regSampledValueFn_def, VariationalAnalysis.sampledValue_def,
    P.sampledCsipFeasSet_eq_sampledFeasSet]

/-- **Theorem 2(a) (`lemm:feas:conv:comp`, compactness):** under `P.IsRegular` and `0 < N`, the
CSIP feasible set `P.csipFeasSet x0 N` is compact. -/
theorem AnnularLinearOCP.csipFeasSet_isCompact {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    IsCompact (P.csipFeasSet x0 N) := by
  rw [P.csipFeasSet_eq_fullFeasSet]
  exact VariationalAnalysis.fullFeasSet_isCompact (isCompact_terminalParamFeasSet hP x0 hN)
    (Submodule.isClosed_of_finiteDimensional P.stateSubspace) fun t ht ↦
      ((P.continuous_paramStateFun x0 hP.T_pos hN ht).comp continuous_fst).continuousOn

/-- **Theorem 2(b) (`lemm:feas:conv:comp`, convexity):** under `P.IsRegular` and `0 < N`, the
CSIP feasible set `P.csipFeasSet x0 N` is convex. -/
theorem AnnularLinearOCP.csipFeasSet_convex {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    Convex ℝ (P.csipFeasSet x0 N) := by
  rw [P.csipFeasSet_eq_fullFeasSet]
  exact VariationalAnalysis.fullFeasSet_convex (convex_terminalParamFeasSet hP x0 hN)
    P.stateSubspace.convex fun _ ht u _ v _ _ _ _ _ hab ↦
      paramStateFun_affine_combo P x0 hP.T_pos hN ht u v hab

/-- **Theorem 2(c) (`lemm:feas:conv:comp`, attainment):** under `P.IsRegular` and `0 < N`, when
`P.csipFeasSet x0 N` is nonempty, `P.paramObjective x0 N` attains `P.csipOptimalValue x0 N` on
`P.csipFeasSet x0 N`. -/
theorem AnnularLinearOCP.exists_isMinOn_csipFeasSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) :
    ∃ w ∈ P.csipFeasSet x0 N, IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w ∧
      P.paramObjective x0 N w = P.csipOptimalValue x0 N := by
  obtain ⟨w, hw_mem, hw_min⟩ := (P.csipFeasSet_isCompact hP x0 hN).exists_isMinOn hne
    ((P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1)
  refine ⟨w, hw_mem, hw_min, ?_⟩
  rw [P.csipOptimalValue_eq_fullValue]; rw [P.csipFeasSet_eq_fullFeasSet] at hw_mem hw_min
  exact (VariationalAnalysis.fullValue_eq_of_isMinOn hw_mem hw_min).symm

end TheoremTwo

/-! ### 3. Theorem 3: Finite-Sample CSIP Extraction -/

section TheoremThree

variable {dx du dr m : ℕ}

private lemma finrank_controlParam (du N : ℕ) :
    Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin du)) = du * N := by
  rw [Module.finrank_pi_fintype, finrank_euclideanSpace_fin, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma isClosed_and_convex_paramState_mem {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    {X : Set (EuclideanSpace ℝ (Fin dx))} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    IsClosed { α : Fin N → EuclideanSpace ℝ (Fin du) | P.paramStateFun x0 N α t ∈ X } ∧
      Convex ℝ { α : Fin N → EuclideanSpace ℝ (Fin du) | P.paramStateFun x0 N α t ∈ X } := by
  refine ⟨hX_closed.preimage (P.continuous_paramStateFun x0 hP.T_pos hN ht), ?_⟩
  intro α₁ hα₁ α₂ hα₂ a b ha hb hab
  let A_aff := P.paramStateAffineMap x0 hP.T_pos hN t ht
  have hb_eq : b = 1 - a := by linarith
  have hline : a • α₁ + b • α₂ = AffineMap.lineMap α₂ α₁ a := by
    rw [AffineMap.lineMap_apply_module, hb_eq, add_comm]
  change A_aff (a • α₁ + b • α₂) ∈ X
  rw [hline, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, ← hb_eq]
  exact hX_conv hα₂ hα₁ hb ha (by linarith)

private lemma continuousOn_uncurry_paramState_prod {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N) :
    ContinuousOn
      (Function.uncurry fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t)
      (Icc 0 P.T ×ˢ P.terminalParamFeasSet x0 N) :=
  ContinuousOn.comp
    (g := fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin du)) ↦ P.paramStateFun x0 N p.2 p.1)
    (f := fun p : ℝ × ParamSpace du N ↦ (p.1, p.2.1))
    (P.continuousOn_uncurry_paramStateFun x0 hP.T_pos hN)
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    (fun _ hp ↦ ⟨hp.1, mem_univ _⟩)

private lemma exists_isMaxOn_sampledValue_eq_csipValue_of_continuousOn
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) {J : ParamSpace du N → ℝ}
    (hJ : ContinuousOn J (P.paramFeasSet N)) :
    ∃ T_star ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      IsMaxOn
        (VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
          (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J
          (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
            (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t))
        (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) T_star ∧
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        T_star =
      VariationalAnalysis.fullValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t)
        (Icc 0 P.T) := by
  classical
  let L : ParamSpace du N →ₗ[ℝ] (Fin N → EuclideanSpace ℝ (Fin du)) :=
    (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ)).toLinearMap
  let g₁ : ℝ → (Fin N → EuclideanSpace ℝ (Fin du)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin dx) :=
    fun t ↦ if ht : t ∈ Icc 0 P.T then P.paramStateAffineMap x0 hP.T_pos hN t ht
      else AffineMap.const ℝ _ 0
  have hg₁_eq : ∀ t ∈ Icc 0 P.T, ∀ w : ParamSpace du N,
      g₁ t (L w) = P.paramStateFun x0 N w.1 t := fun t ht w ↦ by
    dsimp only [g₁, L]; rw [dite_eq_left_of_eq_true (eq_true ht),
      AnnularLinearOCP.paramStateAffineMap_apply]; rfl
  have hfull_eq : VariationalAnalysis.fullFeasSet (P.terminalParamFeasSet x0 N)
      (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (fun t w ↦ g₁ t (L w)) (Icc 0 P.T) =
      P.csipFeasSet x0 N := by
    rw [P.csipFeasSet_eq_fullFeasSet]; ext w
    simp only [VariationalAnalysis.mem_fullFeasSet_iff, SetLike.mem_coe,
      ContinuousLinearMap.coe_fst']
    exact ⟨fun ⟨hw, hg⟩ ↦ ⟨hw, fun t ht ↦ by simpa [hg₁_eq t ht w] using hg t ht⟩,
      fun ⟨hw, hg⟩ ↦ ⟨hw, fun t ht ↦ by simpa [hg₁_eq t ht w] using hg t ht⟩⟩
  have hsamp_eq : ∀ T ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      VariationalAnalysis.sampledFeasSet (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (fun t w ↦ g₁ t (L w)) T =
      VariationalAnalysis.sampledFeasSet (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx)))
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t) T := by
    intro T hT; ext w
    simp only [VariationalAnalysis.mem_sampledFeasSet_iff, SetLike.mem_coe,
      ContinuousLinearMap.coe_fst']
    exact ⟨fun ⟨hw, hg⟩ ↦ ⟨hw, fun i ↦ by simpa [hg₁_eq (T i) (hT i (mem_univ i)) w] using hg i⟩,
      fun ⟨hw, hg⟩ ↦ ⟨hw, fun i ↦ by simpa [hg₁_eq (T i) (hT i (mem_univ i)) w] using hg i⟩⟩
  have hdim : Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin du)) ≤
      Fintype.card (Fin (du * N + N)) := by
    rw [finrank_controlParam, Fintype.card_fin]; exact Nat.le_add_right _ _
  have hS : (Icc 0 P.T).Nonempty := ⟨0, le_rfl, hP.T_pos.le⟩
  obtain ⟨T_star, hT_mem, hT_max, hT_eq⟩ :=
    VariationalAnalysis.exists_isMaxOn_sampledValue_eq_fullValue_of_submodule
      P.stateSubspace L g₁
      ((isCompact_terminalParamFeasSet hP x0 hN).bddBelow_image (hJ.mono fun _ hw ↦ hw.1))
      (by rwa [hfull_eq]) hS hdim
  refine ⟨T_star, hT_mem, fun T hT ↦ ?_, ?_⟩
  · have h1 := hT_max hT
    change VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J (fun t w ↦ g₁ t (L w)) T ≤
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J (fun t w ↦ g₁ t (L w)) T_star at h1
    rw [VariationalAnalysis.sampledValue_def, VariationalAnalysis.sampledValue_def,
      hsamp_eq T hT, hsamp_eq T_star hT_mem] at h1
    exact h1
  · simp only [VariationalAnalysis.sampledValue_def, VariationalAnalysis.fullValue_def,
      hsamp_eq T_star hT_mem, hfull_eq, P.csipFeasSet_eq_fullFeasSet] at hT_eq ⊢
    exact hT_eq

private lemma continuousOn_sampledValue_of_strictSlater_aux
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hslater : P.HasStrictSlater x0 N) {J : ParamSpace du N → ℝ}
    (hJ : ContinuousOn J (P.paramFeasSet N)) :
    ContinuousOn
      (VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) J
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t))
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) := by
  rw [AnnularLinearOCP.hasStrictSlater_def] at hslater
  rcases hslater with ⟨w₀, O, _, _, hO_int, hrF, hx, hk⟩
  exact VariationalAnalysis.continuousOn_sampledValue_of_slater
    (isCompact_terminalParamFeasSet hP x0 hN) (convex_terminalParamFeasSet hP x0 hN)
    (Submodule.isClosed_of_finiteDimensional P.stateSubspace) P.stateSubspace.convex
    (hJ.mono fun _ hw ↦ hw.1) (continuousOn_uncurry_paramState_prod hP x0 hN)
    (fun _ ht u _ v _ _ _ _ _ hab ↦ paramStateFun_affine_combo P x0 hP.T_pos hN ht u v hab)
    ⟨w₀, ⟨fun k ↦ ⟨⟨(hk k).1.le, (hk k).2.1.le⟩, fun j ↦ ((hk k).2.2.1 j).le,
      (hk k).2.2.2.le⟩, hrF⟩, fun t ht ↦ hO_int (hx t ht)⟩

/-- **Theorem 3 (Unconditional Infeasibility Detection):** if `P.csipFeasSet x0 N` is empty
(`P.IsRegular`, `0 < N`), then some `(du * N + N)`-point sample tuple already yields an empty
sampled feasible set `P.sampledCsipFeasSet x0 N Tseq = ∅`. -/
theorem AnnularLinearOCP.exists_empty_sampledCsipFeasSet_of_empty_csipFeasSet
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hempty : P.csipFeasSet x0 N = ∅) :
    ∃ Tseq ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      P.sampledCsipFeasSet x0 N Tseq = ∅ := by
  let L := ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ)
  have hdim : Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin du)) + 1 ≤
      Fintype.card (Fin (du * N + N)) := by
    rw [finrank_controlParam, Fintype.card_fin]; omega
  rw [P.csipFeasSet_eq_fullFeasSet] at hempty
  obtain ⟨Tseq, hT_mem, hT_emp⟩ :=
    VariationalAnalysis.exists_empty_sampledFeasSet_of_empty_fullFeasSet
      (g₁ := fun t α ↦ P.paramStateFun x0 N α t) (S := Icc 0 P.T) L
      (isCompact_terminalParamFeasSet hP x0 hN) (convex_terminalParamFeasSet hP x0 hN)
      ⟨0, le_rfl, hP.T_pos.le⟩ hdim
      (fun _ ht ↦ isClosed_and_convex_paramState_mem hP x0 hN
        (Submodule.isClosed_of_finiteDimensional P.stateSubspace) P.stateSubspace.convex ht)
      hempty
  exact ⟨Tseq, hT_mem, by rwa [P.sampledCsipFeasSet_eq_sampledFeasSet]⟩

/-- **Theorem 3 (Unconditional Lower Semicontinuity):** whenever `P.csipFeasSet x0 N` is nonempty
(`P.IsRegular`, `0 < N`), `P.sampledValueFn x0 N` is lower semicontinuous on
`(Icc 0 P.T) ^ (du * N + N)`. -/
theorem AnnularLinearOCP.lowerSemicontinuousOn_sampledValueFn
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) :
    LowerSemicontinuousOn (P.sampledValueFn x0 N)
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) := by
  rw [show P.sampledValueFn x0 N =
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t) from
      funext (P.sampledValueFn_eq_sampledValue x0 N)]
  refine VariationalAnalysis.lowerSemicontinuousOn_sampledValue
    (isCompact_terminalParamFeasSet hP x0 hN)
    (Submodule.isClosed_of_finiteDimensional P.stateSubspace)
    ((P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1)
    (continuousOn_uncurry_paramState_prod hP x0 hN) fun _ hT ↦ ?_
  have hsub := VariationalAnalysis.fullFeasSet_subset_sampledFeasSet
    (P := P.terminalParamFeasSet x0 N) (X := (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))))
    (g := fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
      (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t) hT
  rw [← P.csipFeasSet_eq_fullFeasSet] at hsub
  exact hne.mono hsub

/-- **Theorem 3(ii)-(iii) (`thm:sampling_thm`, unconditional subspace recovery):** without any
Slater hypothesis, whenever `P.IsRegular`, `0 < N`, and `(P.csipFeasSet x0 N).Nonempty`, there
exists a `(du * N + N)`-point maximizer `T_star` of `P.sampledValueFn x0 N` whose value equals
`P.csipOptimalValue x0 N`. -/
theorem AnnularLinearOCP.exists_isMaxOn_sampledValueFn_eq_csipOptimalValue
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) :
    ∃ T_star ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      IsMaxOn (P.sampledValueFn x0 N)
        (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) T_star ∧
      P.sampledValueFn x0 N T_star = P.csipOptimalValue x0 N := by
  obtain ⟨T_star, hT_mem, hT_max, hT_eq⟩ := exists_isMaxOn_sampledValue_eq_csipValue_of_continuousOn
    hP x0 hN hne (P.continuousOn_paramObjective hP x0 hN)
  exact ⟨T_star, hT_mem, fun _ hT ↦ by
    simpa only [← P.sampledValueFn_eq_sampledValue] using hT_max hT,
    by simpa only [← P.sampledValueFn_eq_sampledValue, ← P.csipOptimalValue_eq_fullValue] using
      hT_eq⟩

/-- **Theorem 3(i) (`thm:sampling_thm`, strict-Slater continuity):** under `P.IsRegular`,
`0 < N`, and `P.HasStrictSlater x0 N`, `P.sampledValueFn x0 N` is continuous on
`(Icc 0 P.T) ^ (du * N + N)`. -/
theorem AnnularLinearOCP.continuousOn_sampledValueFn_of_strictSlater
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hslater : P.HasStrictSlater x0 N) :
    ContinuousOn (P.sampledValueFn x0 N)
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) := by
  rw [show P.sampledValueFn x0 N =
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t) from
      funext (P.sampledValueFn_eq_sampledValue x0 N)]
  exact continuousOn_sampledValue_of_strictSlater_aux hP x0 hN hslater
    (P.continuousOn_paramObjective hP x0 hN)

/-- **Generalized Theorem 3(i):** continuity of `VariationalAnalysis.sampledValue` over
`(Icc 0 P.T) ^ (du * N + N)` for any closed convex path constraint set `X` admitting an interior
Slater point `w₀ ∈ P.terminalParamFeasSet x0 N`. -/
theorem continuousOn_sampledValue_of_convex_slater
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    {X : Set (EuclideanSpace ℝ (Fin dx))} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hslater : ∃ w₀ ∈ P.terminalParamFeasSet x0 N,
      ∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w₀.1 t ∈ interior X) :
    ContinuousOn
      (VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N) X (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t))
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) :=
  VariationalAnalysis.continuousOn_sampledValue_of_slater
    (isCompact_terminalParamFeasSet hP x0 hN) (convex_terminalParamFeasSet hP x0 hN)
    hX_closed hX_conv ((P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1)
    (continuousOn_uncurry_paramState_prod hP x0 hN)
    (fun _ ht u _ v _ _ _ _ _ hab ↦ paramStateFun_affine_combo P x0 hP.T_pos hN ht u v hab)
    hslater

/-- **Generalized Theorem 3(ii)-(iii):** exact finite-sample value recovery over
`(Icc 0 P.T) ^ (du * N + N)` for any closed convex path constraint set `X` admitting an interior
Slater point `w₀ ∈ P.terminalParamFeasSet x0 N`, using `du * N + 1 ≤ du * N + N`. -/
theorem exists_isMaxOn_sampledValue_of_convex_slater
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    {X : Set (EuclideanSpace ℝ (Fin dx))} (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hslater : ∃ w₀ ∈ P.terminalParamFeasSet x0 N,
      ∀ t ∈ Icc 0 P.T, P.paramStateFun x0 N w₀.1 t ∈ interior X) :
    ∃ T_star ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      IsMaxOn
        (VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N) X (P.paramObjective x0 N)
          (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t))
        (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) T_star ∧
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N) X (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t) T_star =
      VariationalAnalysis.fullValue (P.terminalParamFeasSet x0 N) X (P.paramObjective x0 N)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t) (Icc 0 P.T) := by
  let L := ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ)
  let g₁ : ℝ → (Fin N → EuclideanSpace ℝ (Fin du)) → EuclideanSpace ℝ (Fin dx) :=
    fun t α ↦ P.paramStateFun x0 N α t
  have hg_eq : (fun t (w : ParamSpace du N) ↦ g₁ t (L w)) =
      fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N w.1 t := rfl
  have hdim : Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin du)) + 1 ≤
      Fintype.card (Fin (du * N + N)) := by
    rw [finrank_controlParam, Fintype.card_fin]; omega
  rcases hslater with ⟨w₀, hw₀_mem, hw₀_int⟩
  have hne : (VariationalAnalysis.fullFeasSet (P.terminalParamFeasSet x0 N) X
      (fun t w ↦ g₁ t (L w)) (Icc 0 P.T)).Nonempty :=
    ⟨w₀, hw₀_mem, fun t ht ↦ interior_subset (hw₀_int t ht)⟩
  have hcont : ContinuousOn (VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N) X
      (P.paramObjective x0 N) (fun t w ↦ g₁ t (L w)))
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) := by
    rw [hg_eq]; exact continuousOn_sampledValue_of_convex_slater hP x0 hN hX_closed hX_conv
      ⟨w₀, hw₀_mem, hw₀_int⟩
  obtain ⟨T_star, hT_mem, hT_max, hT_eq⟩ :=
    VariationalAnalysis.exists_isMaxOn_sampledValue_eq_fullValue
      L (isCompact_terminalParamFeasSet hP x0 hN)
      ((P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1)
      ((P.convexOn_paramObjective hP x0 hN).subset (fun _ hw ↦ hw.1)
        (convex_terminalParamFeasSet hP x0 hN)) isCompact_Icc ⟨0, le_rfl, hP.T_pos.le⟩ hdim
      (fun _ ht ↦ isClosed_and_convex_paramState_mem hP x0 hN hX_closed hX_conv ht) hne hcont
  rw [hg_eq] at hT_max hT_eq; exact ⟨T_star, hT_mem, hT_max, hT_eq⟩

end TheoremThree

/-! ### 4. Theorem 4: Tikhonov-Regularized Optimizer Extraction -/

section TheoremFour

variable {dx du dr m : ℕ}

private lemma continuousOn_regParamObjective {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    {η : ParamSpace du N → ℝ} (hη_cont : ContinuousOn η (P.paramFeasSet N)) (ε : ℝ) :
    ContinuousOn (P.regParamObjective x0 N η ε) (P.paramFeasSet N) := by
  rw [show P.regParamObjective x0 N η ε = fun w ↦ P.paramObjective x0 N w + ε * η w from
    funext (P.regParamObjective_def x0 N η ε)]
  exact (P.continuousOn_paramObjective hP x0 hN).add (continuousOn_const.mul hη_cont)

private lemma strictConvexOn_regParamObjective {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    {η : ParamSpace du N → ℝ} (hη_strict : StrictConvexOn ℝ (P.paramFeasSet N) η)
    {ε : ℝ} (hε : 0 < ε) :
    StrictConvexOn ℝ (P.paramFeasSet N) (P.regParamObjective x0 N η ε) := by
  refine ⟨P.convex_paramFeasSet hP N, fun u hu v hv huv a b ha hb hab ↦ ?_⟩
  have hJ := (P.convexOn_paramObjective hP x0 hN).2 hu hv ha.le hb.le hab
  have hη := hη_strict.2 hu hv huv ha hb hab
  simp only [AnnularLinearOCP.regParamObjective_def, smul_eq_mul] at hJ hη ⊢; nlinarith

/-- **Theorem 4 (Unique Regularized Attainment):** under `P.IsRegular`, `0 < N`, nonempty
`P.csipFeasSet x0 N`, `0 < ε`, and a continuous strictly convex regularizer `η` on
`P.paramFeasSet N`, `P.regParamObjective x0 N η ε` has a unique minimizer on `P.csipFeasSet x0 N`.
-/
theorem AnnularLinearOCP.existsUnique_regCsipMin {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) {η : ParamSpace du N → ℝ}
    (hη_cont : ContinuousOn η (P.paramFeasSet N))
    (hη_strict : StrictConvexOn ℝ (P.paramFeasSet N) η) {ε : ℝ} (hε : 0 < ε) :
    ∃! w : ParamSpace du N, w ∈ P.csipFeasSet x0 N ∧
      IsMinOn (P.regParamObjective x0 N η ε) (P.csipFeasSet x0 N) w := by
  have hsub : P.csipFeasSet x0 N ⊆ P.paramFeasSet N := fun _ hw ↦ hw.1
  exact VariationalAnalysis.existsUnique_isMinOn_strictConvexOn
    (P.csipFeasSet_isCompact hP x0 hN) (P.csipFeasSet_convex hP x0 hN) hne
    ((continuousOn_regParamObjective hP x0 hN hη_cont ε).mono hsub)
    ((strictConvexOn_regParamObjective hP x0 hN hη_strict hε).subset hsub
      (P.csipFeasSet_convex hP x0 hN))

/-- **Theorem 4(b) (Unconditional Regularized Finite-Sample Recovery):** for any `ε : ℝ`,
continuous `η` on `P.paramFeasSet N`, and nonempty `P.csipFeasSet x0 N` (without strict Slater or
near-monotonicity of `P.c`), there exists a `(du * N + N)`-point maximizer `T_star` of
`P.regSampledValueFn x0 N η ε` whose value equals `P.regCsipOptimalValue x0 N η ε`. -/
theorem AnnularLinearOCP.exists_isMaxOn_regSampledValueFn_eq_regCsipOptimalValue
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) {η : ParamSpace du N → ℝ}
    (hη_cont : ContinuousOn η (P.paramFeasSet N)) (ε : ℝ) :
    ∃ T_star ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T),
      IsMaxOn (P.regSampledValueFn x0 N η ε)
        (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) T_star ∧
      P.regSampledValueFn x0 N η ε T_star = P.regCsipOptimalValue x0 N η ε := by
  obtain ⟨T_star, hT_mem, hT_max, hT_eq⟩ := exists_isMaxOn_sampledValue_eq_csipValue_of_continuousOn
    hP x0 hN hne (continuousOn_regParamObjective hP x0 hN hη_cont ε)
  exact ⟨T_star, hT_mem, fun _ hT ↦ by
    simpa only [← P.regSampledValueFn_eq_sampledValue] using hT_max hT,
    by simpa only [← P.regSampledValueFn_eq_sampledValue,
      ← P.regCsipOptimalValue_eq_fullValue] using hT_eq⟩

private lemma isCompact_and_convex_csipOptimalSet {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) :
    let F := P.csipFeasSet x0 N
    let F_opt := { w ∈ F | IsMinOn (P.paramObjective x0 N) F w }
    IsCompact F_opt ∧ Convex ℝ F_opt ∧ F_opt.Nonempty := by
  let F := P.csipFeasSet x0 N
  let F_opt := { w ∈ F | IsMinOn (P.paramObjective x0 N) F w }
  have hF_conv := P.csipFeasSet_convex hP x0 hN
  have hJ_cont : ContinuousOn (P.paramObjective x0 N) F :=
    (P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1
  have hJ_conv : ConvexOn ℝ F (P.paramObjective x0 N) :=
    (P.convexOn_paramObjective hP x0 hN).subset (fun _ hw ↦ hw.1) hF_conv
  obtain ⟨w₀, hw₀_mem, hw₀_min, _⟩ := P.exists_isMinOn_csipFeasSet hP x0 hN hne
  have hF_opt_comp : IsCompact F_opt := by
    have hcompF : CompactSpace F := isCompact_iff_compactSpace.mp (P.csipFeasSet_isCompact hP x0 hN)
    have hclosed : IsClosed { w : F | P.paramObjective x0 N w ≤ P.paramObjective x0 N w₀ } :=
      isClosed_le (continuousOn_iff_continuous_domRestrict.mp hJ_cont) continuous_const
    have h_eq : Subtype.val ''
        { w : F | P.paramObjective x0 N w ≤ P.paramObjective x0 N w₀ } = F_opt := by
      ext w; simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, exists_prop,
        mem_ofPred_eq, F_opt]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun z hz ↦ h2.trans (hw₀_min hz)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hw₀_mem⟩⟩
    rw [← h_eq]; exact hclosed.isCompact.image continuous_subtype_val
  have hF_opt_conv : Convex ℝ F_opt := fun u hu v hv a b ha hb hab ↦
    ⟨hF_conv hu.1 hv.1 ha hb hab, fun z hz ↦ by
      have h_conv := hJ_conv.2 hu.1 hv.1 ha hb hab; simp only [smul_eq_mul] at h_conv
      calc
        P.paramObjective x0 N (a • u + b • v) ≤
            a * P.paramObjective x0 N u + b * P.paramObjective x0 N v := h_conv
        _ ≤ a * P.paramObjective x0 N z + b * P.paramObjective x0 N z := add_le_add
          (mul_le_mul_of_nonneg_left (hu.2 hz) ha) (mul_le_mul_of_nonneg_left (hv.2 hz) hb)
        _ = P.paramObjective x0 N z := by rw [← add_mul, hab, one_mul]⟩
  exact ⟨hF_opt_comp, hF_opt_conv, ⟨w₀, hw₀_mem, hw₀_min⟩⟩

/-- **Theorem 4(c) (`thrm:opt:extract`, generalized optimizer extraction):** without
near-monotonicity of `P.c` or strict Slater hypotheses, there exists a unique `η`-minimal optimal
solution `w_star` of the CSIP, and every family `(T_star ε, w ε)` (`ε > 0`) of finite-sample
minimax-saddle optimizers stays feasible for the full CSIP (`w ε ∈ P.csipFeasSet x0 N`) and
converges to `w_star` as `ε → 0⁺`. -/
theorem AnnularLinearOCP.tendsto_regCsipMinimizer {P : AnnularLinearOCP dx du dr m}
    (hP : P.IsRegular) (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) {η : ParamSpace du N → ℝ}
    (hη_cont : ContinuousOn η (P.paramFeasSet N))
    (hη_strict : StrictConvexOn ℝ (P.paramFeasSet N) η) :
    ∃! w_star : ParamSpace du N,
      w_star ∈ { w ∈ P.csipFeasSet x0 N | IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w } ∧
      IsMinOn η
        { w ∈ P.csipFeasSet x0 N | IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w }
        w_star ∧
      ∀ (T_star : ℝ → Fin (du * N + N) → ℝ) (w : ℝ → ParamSpace du N),
        (∀ ε > 0, T_star ε ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T) ∧
          IsMaxOn (P.regSampledValueFn x0 N η ε)
            (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) (T_star ε) ∧
          w ε ∈ P.sampledCsipFeasSet x0 N (T_star ε) ∧
          IsMinOn (P.regParamObjective x0 N η ε) (P.sampledCsipFeasSet x0 N (T_star ε)) (w ε)) →
        (∀ ε > 0, w ε ∈ P.csipFeasSet x0 N) ∧ Tendsto w (𝓝[>] 0) (𝓝 w_star) := by
  let F := P.csipFeasSet x0 N
  let F_opt := { w ∈ F | IsMinOn (P.paramObjective x0 N) F w }
  obtain ⟨hF_opt_comp, hF_opt_conv, hF_opt_ne⟩ := isCompact_and_convex_csipOptimalSet hP x0 hN hne
  have hsub_opt : F_opt ⊆ P.paramFeasSet N := fun _ hw ↦ hw.1.1
  obtain ⟨w_star, ⟨hw_star_mem, hw_star_min⟩, hw_star_uniq⟩ :=
    VariationalAnalysis.existsUnique_isMinOn_strictConvexOn hF_opt_comp hF_opt_conv hF_opt_ne
      (hη_cont.mono hsub_opt) (hη_strict.subset hsub_opt hF_opt_conv)
  refine ⟨w_star, ⟨hw_star_mem, hw_star_min, fun T_star w hTW ↦ ?_⟩, fun u hu ↦
    hw_star_uniq u ⟨hu.1, hu.2.1⟩⟩
  refine VariationalAnalysis.tikhonov_tendsto_of_relaxed_superset
    (F_eps := fun ε ↦ P.sampledCsipFeasSet x0 N (T_star ε))
    (P.csipFeasSet_isCompact hP x0 hN) (P.csipFeasSet_convex hP x0 hN) hne
    (fun _ hw ↦ hw.1) ((P.continuousOn_paramObjective hP x0 hN).mono fun _ hw ↦ hw.1)
    (P.convexOn_paramObjective hP x0 hN) hη_cont hη_strict hw_star_mem hw_star_min fun ε hε ↦ ?_
  rcases hTW ε hε with ⟨hT_mem, hT_max, hw_mem, hw_min⟩
  obtain ⟨T₀, hT₀_mem, hT₀_max, hT₀_eq⟩ :=
    P.exists_isMaxOn_regSampledValueFn_eq_regCsipOptimalValue hP x0 hN hne hη_cont ε
  have hfun : (fun x ↦ P.paramObjective x0 N x + ε * η x) = P.regParamObjective x0 N η ε :=
    (funext (P.regParamObjective_def x0 N η ε)).symm
  refine ⟨?_, fun _ hx ↦ hx.1, ?_, ?_, ?_, hw_mem, by rwa [hfun]⟩
  · rw [P.csipFeasSet_eq_fullFeasSet, P.sampledCsipFeasSet_eq_sampledFeasSet]
    exact VariationalAnalysis.fullFeasSet_subset_sampledFeasSet hT_mem
  · rw [P.sampledCsipFeasSet_eq_sampledFeasSet]
    exact VariationalAnalysis.sampledFeasSet_isCompact (isCompact_terminalParamFeasSet hP x0 hN)
      (Submodule.isClosed_of_finiteDimensional P.stateSubspace) fun i ↦
        ((P.continuous_paramStateFun x0 hP.T_pos hN (hT_mem i (mem_univ i))).comp
          continuous_fst).continuousOn
  · rw [P.sampledCsipFeasSet_eq_sampledFeasSet]
    exact VariationalAnalysis.sampledFeasSet_convex (convex_terminalParamFeasSet hP x0 hN)
      P.stateSubspace.convex fun i u _ v _ _ _ _ _ hab ↦
        paramStateFun_affine_combo P x0 hP.T_pos hN (hT_mem i (mem_univ i)) u v hab
  · rw [hfun, ← P.regSampledValueFn_def, ← P.regCsipOptimalValue_def, ← hT₀_eq]
    exact le_antisymm (hT₀_max hT_mem) (hT_max hT₀_mem)

/-- Specialization of `AnnularLinearOCP.tendsto_regCsipMinimizer` to the canonical quadratic
Tikhonov regularizer `canonicalRegularizer du N`. -/
theorem tendsto_regCsipMinimizer_canonical {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hne : (P.csipFeasSet x0 N).Nonempty) :
    ∃! w_star : ParamSpace du N,
      w_star ∈ { w ∈ P.csipFeasSet x0 N | IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w } ∧
      IsMinOn (canonicalRegularizer du N)
        { w ∈ P.csipFeasSet x0 N | IsMinOn (P.paramObjective x0 N) (P.csipFeasSet x0 N) w }
        w_star ∧
      ∀ (T_star : ℝ → Fin (du * N + N) → ℝ) (w : ℝ → ParamSpace du N),
        (∀ ε > 0, T_star ε ∈ Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T) ∧
          IsMaxOn (P.regSampledValueFn x0 N (canonicalRegularizer du N) ε)
            (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) (T_star ε) ∧
          w ε ∈ P.sampledCsipFeasSet x0 N (T_star ε) ∧
          IsMinOn (P.regParamObjective x0 N (canonicalRegularizer du N) ε)
            (P.sampledCsipFeasSet x0 N (T_star ε)) (w ε)) →
        (∀ ε > 0, w ε ∈ P.csipFeasSet x0 N) ∧ Tendsto w (𝓝[>] 0) (𝓝 w_star) :=
  P.tendsto_regCsipMinimizer hP x0 hN hne (continuous_canonicalRegularizer du N).continuousOn
    ((strictConvexOn_canonicalRegularizer du N).subset (subset_univ _) (P.convex_paramFeasSet hP N))

/-- **Theorem 4(a) (`thrm:opt:extract`, strict-Slater continuity):** under `P.IsRegular`, `0 < N`,
`P.HasStrictSlater x0 N`, and continuous `η` on `P.paramFeasSet N`, `P.regSampledValueFn x0 N η ε`
is continuous on `(Icc 0 P.T) ^ (du * N + N)`. -/
theorem AnnularLinearOCP.continuousOn_regSampledValueFn_of_strictSlater
    {P : AnnularLinearOCP dx du dr m} (hP : P.IsRegular)
    (x0 : EuclideanSpace ℝ (Fin dx)) {N : ℕ} (hN : 0 < N)
    (hslater : P.HasStrictSlater x0 N) {η : ParamSpace du N → ℝ}
    (hη_cont : ContinuousOn η (P.paramFeasSet N)) (ε : ℝ) :
    ContinuousOn (P.regSampledValueFn x0 N η ε)
      (Set.pi univ (fun _ : Fin (du * N + N) ↦ Icc 0 P.T)) := by
  rw [show P.regSampledValueFn x0 N η ε =
      VariationalAnalysis.sampledValue (P.terminalParamFeasSet x0 N)
        (P.stateSubspace : Set (EuclideanSpace ℝ (Fin dx))) (P.regParamObjective x0 N η ε)
        (fun t (w : ParamSpace du N) ↦ P.paramStateFun x0 N
          (ContinuousLinearMap.fst ℝ (Fin N → EuclideanSpace ℝ (Fin du)) (Fin N → ℝ) w) t) from
      funext (P.regSampledValueFn_eq_sampledValue x0 N η ε)]
  exact continuousOn_sampledValue_of_strictSlater_aux hP x0 hN hslater
    (continuousOn_regParamObjective hP x0 hN hη_cont ε)

end TheoremFour

end Papers.arxiv_2607_12109
