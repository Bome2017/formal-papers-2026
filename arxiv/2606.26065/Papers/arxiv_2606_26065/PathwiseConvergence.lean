module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_26065.BorelCantelliAssembly
public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.DyadicAssembly
public import Papers.arxiv_2606_26065.DyadicSpaces
public import Papers.arxiv_2606_26065.LpAssembly
public import Papers.arxiv_2606_26065.SecondChaosClosure
public import Papers.arxiv_2606_26065.TimeLiftPaths
public import Papers.arxiv_2606_26065.TimeLiftSetup

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Papers.arxiv_2606_26065.FiniteShellRandom
import Papers.arxiv_2606_26065.TimeLiftBlock

/-!
# Borel--Cantelli Simultaneous Block Control and Full-Sequence Pathwise Convergence

Formalizes Lemma `lem:BC` (`\eqref{eq:loss-hierarchy}`--`\eqref{eq:path-block}`, simultaneous
pathwise block control across all admissible triples and all cutoffs on a full-probability event
`Ω_*` with no inter-block independence hypothesis) and Theorem `thm:pathwise`
(`\eqref{eq:path-uniform}`, `\eqref{eq:path-conv}`, `P`-a.e. agreement with the `L^p` assembly,
and second Wiener chaos membership) for both decoupled and Wick-centered second-chaos operators.

## Main declarations

* `Papers.arxiv_2606_26065.exists_loss_hierarchy_params`: choice of `0 < ε₀ < ε` and `ρ > 0`
  satisfying `ε₀ + 3 ρ < ε` (`\eqref{eq:loss-hierarchy}`).
* `Papers.arxiv_2606_26065.decoupledBlockPath_simultaneous_bound`,
  `Papers.arxiv_2606_26065.wickBlockPath_simultaneous_bound`: Lemma `lem:BC`
  (`\eqref{eq:path-block}`).
* `Papers.arxiv_2606_26065.decoupledPathwiseOp`,
  `Papers.arxiv_2606_26065.wickPathwiseOp`: pathwise full-series operators `ℬ^∘_Λ(ω)` on `Ω_*`.
* `Papers.arxiv_2606_26065.decoupledPathwiseOp_pathwise_convergence`,
  `Papers.arxiv_2606_26065.wickPathwiseOp_pathwise_convergence`: Theorem `thm:pathwise`
  (`\eqref{eq:path-uniform}`, full-sequence `\eqref{eq:path-conv}`, `P`-a.e. coincidence with the
  `L^p` limit operator, and second Wiener chaos closure).

## Source correspondence

Formalizes Section 3.3 (`\label{lem:BC}`, `\eqref{eq:loss-hierarchy}`, `\eqref{eq:path-block}`,
`\eqref{eq:path-uniform}`, `\eqref{eq:path-conv}`) of
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set
open TopologicalSpace (SeparableSpace)

namespace Papers.arxiv_2606_26065

local instance instSeparableL2FreqPC (d : ℕ) : SeparableSpace (L2Freq d) :=
  separableSpace_L2Freq d

/-! ### 1. Loss Hierarchy and Simultaneous Borel--Cantelli Block Bounds (`lem:BC`) -/

/-- Existence of intermediate loss parameters `0 < ε₀ < ε` and `ρ > 0` with `ε₀ + 3 ρ < ε`
(`\eqref{eq:loss-hierarchy}`). -/
lemma exists_loss_hierarchy_params {eps : ℝ} (heps : 0 < eps) :
    ∃ eps0 ρ : ℝ, 0 < eps0 ∧ eps0 < eps ∧ 0 < ρ ∧ eps0 + 3 * ρ < eps :=
  ⟨eps / 4, eps / 6, by linarith, by linarith, by linarith, by linarith⟩

private lemma dyadic_loss_absorb_blockProfile {d : ℕ} (adm : DyadicAdmissibility)
    (gEnv : ℕ → ℝ) (hg_nn : ∀ jN, 0 ≤ gEnv jN) {eps eps0 ρ : ℝ}
    (hρ : 0 ≤ ρ) (h_hier : eps0 + 3 * ρ ≤ eps) {jN jQ jM : ℕ}
    (hadm : IsAdmissibleTriad adm jN jQ jM) :
    (dyadicScale jN) ^ ρ * (dyadicScale jQ) ^ ρ * (dyadicScale jM) ^ ρ *
        blockProfile d gEnv eps0 jN jQ jM ≤
      adm.cOut ^ ρ * blockProfile d gEnv eps jN jQ jM := by
  have hdN := dyadicScale_pos jN
  have hdQ := dyadicScale_pos jQ
  have hdM := dyadicScale_pos jM
  have h1N := one_le_dyadicScale jN
  have h1Q := one_le_dyadicScale jQ
  have h1M := one_le_dyadicScale jM
  have hcOut_nn : 0 ≤ adm.cOut := zero_le_one.trans adm.hcOut_ge_one
  have hQ_le : dyadicScale jQ ≤ dyadicScale jN :=
    ((isAdmissibleTriad_iff adm jN jQ jM).mp hadm).1.trans
      (mul_le_of_le_one_left hdN.le adm.hcAp_lt_one.le)
  have hM_le : dyadicScale jM ≤ adm.cOut * dyadicScale jN :=
    ((isAdmissibleTriad_iff adm jN jQ jM).mp hadm).2
  have hQr : (dyadicScale jQ) ^ ρ ≤ (dyadicScale jN) ^ ρ :=
    Real.rpow_le_rpow hdQ.le hQ_le hρ
  have hMr : (dyadicScale jM) ^ ρ ≤ adm.cOut ^ ρ * (dyadicScale jN) ^ ρ :=
    (Real.rpow_le_rpow hdM.le hM_le hρ).trans_eq (Real.mul_rpow hcOut_nn hdN.le)
  have hN3 : (dyadicScale jN) ^ ρ * (dyadicScale jN) ^ ρ * (dyadicScale jN) ^ ρ =
      (dyadicScale jN) ^ (3 * ρ) := by
    rw [← Real.rpow_add hdN, ← Real.rpow_add hdN]
    congr 1; ring
  have hL_le : (dyadicScale jN) ^ ρ * (dyadicScale jQ) ^ ρ * (dyadicScale jM) ^ ρ ≤
      adm.cOut ^ ρ * (dyadicScale jN) ^ (3 * ρ) := by
    calc (dyadicScale jN) ^ ρ * (dyadicScale jQ) ^ ρ * (dyadicScale jM) ^ ρ
        ≤ (dyadicScale jN) ^ ρ * (dyadicScale jN) ^ ρ *
            (adm.cOut ^ ρ * (dyadicScale jN) ^ ρ) := by
          gcongr
      _ = adm.cOut ^ ρ * ((dyadicScale jN) ^ ρ * (dyadicScale jN) ^ ρ * (dyadicScale jN) ^ ρ) := by
          ring
      _ = adm.cOut ^ ρ * (dyadicScale jN) ^ (3 * ρ) := by rw [hN3]
  have heps0_le : eps0 ≤ eps := by linarith
  have hN_pow : (dyadicScale jN) ^ (3 * ρ) * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps0) ≤
      (dyadicScale jN) ^ ((d : ℝ) / 2 + eps) := by
    rw [← Real.rpow_add hdN, show 3 * ρ + ((d : ℝ) / 2 + eps0) = (d : ℝ) / 2 + (eps0 + 3 * ρ) by
      ring]
    exact Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
  have hQ_pow : (dyadicScale jQ) ^ ((d : ℝ) / 2 + eps0) ≤
      (dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) :=
    Real.rpow_le_rpow_of_exponent_le h1Q (by linarith)
  have hM_pow : (dyadicScale jM) ^ ((d : ℝ) / 2 + eps0) ≤
      (dyadicScale jM) ^ ((d : ℝ) / 2 + eps) :=
    Real.rpow_le_rpow_of_exponent_le h1M (by linarith)
  rw [blockProfile_apply, blockProfile_apply]
  calc
    (dyadicScale jN) ^ ρ * (dyadicScale jQ) ^ ρ * (dyadicScale jM) ^ ρ *
        (gEnv jN * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps0) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps0) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps0)))
      ≤ (adm.cOut ^ ρ * (dyadicScale jN) ^ (3 * ρ)) *
          (gEnv jN * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps0) *
            ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) +
              (dyadicScale jM) ^ ((d : ℝ) / 2 + eps))) := by
        refine mul_le_mul hL_le (mul_le_mul_of_nonneg_left (add_le_add hQ_pow hM_pow)
          (mul_nonneg (hg_nn jN) (Real.rpow_nonneg hdN.le _)))
          (mul_nonneg (mul_nonneg (hg_nn jN) (Real.rpow_nonneg hdN.le _))
            (add_nonneg (Real.rpow_nonneg hdQ.le _) (Real.rpow_nonneg hdM.le _)))
          (mul_nonneg (Real.rpow_nonneg hcOut_nn _) (Real.rpow_nonneg hdN.le _))
    _ = adm.cOut ^ ρ * (gEnv jN *
          ((dyadicScale jN) ^ (3 * ρ) * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps0)) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps))) := by
        ring
    _ ≤ adm.cOut ^ ρ * (gEnv jN * (dyadicScale jN) ^ ((d : ℝ) / 2 + eps) *
          ((dyadicScale jQ) ^ ((d : ℝ) / 2 + eps) + (dyadicScale jM) ^ ((d : ℝ) / 2 + eps))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hN_pow (hg_nn jN))
          (add_nonneg (Real.rpow_nonneg hdQ.le _) (Real.rpow_nonneg hdM.le _)))
          (Real.rpow_nonneg hcOut_nn _)

private lemma norm_le_iSup_of_finite_cover {E Ω α : Type*} [NormedAddCommGroup E]
    (S : Finset α) (hS : S.Nonempty) (g : GalerkinCutoff → Ω → E) (f : α → Ω → E)
    (hcov : ∀ Λ : GalerkinCutoff, ∃ q ∈ S, g Λ = f q) (Λ : GalerkinCutoff) (ω : Ω) :
    ‖g Λ ω‖ ≤ ⨆ Λ' : GalerkinCutoff, ‖g Λ' ω‖ := by
  obtain ⟨q₁, _, hmax⟩ := S.exists_max_image (fun q ↦ ‖f q ω‖) hS
  have hbdd : BddAbove (Set.range fun Λ' : GalerkinCutoff ↦ ‖g Λ' ω‖) := by
    refine ⟨‖f q₁ ω‖, Set.forall_mem_range.mpr fun Λ' ↦ ?_⟩
    obtain ⟨q, hq, hgq⟩ := hcov Λ'
    rw [hgq]; exact hmax q hq
  exact le_ciSup hbdd Λ

private lemma simult_pathwise_block_bound {d K : ℕ} {T eps eps0 ρ : ℝ}
    {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂)
    (hρ : 0 < ρ) (h_hier : eps0 + 3 * ρ ≤ eps)
    (B : GalerkinCutoff → Triads M.adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (hcov : ∀ tr : Triads M.adm, ∃ (α : Type) (S : Finset α) (f : α → Ω →
      C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d)),
      S.Nonempty ∧ ∀ Λ : GalerkinCutoff, ∃ q ∈ S, B Λ tr = f q)
    (hiSup_bd : ∀ {p : ℝ}, 2 ≤ p →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ tr : Triads M.adm,
        MemLp (fun ω ↦ ⨆ Λ : GalerkinCutoff, ‖B Λ tr ω‖) (ENNReal.ofReal p) P ∧
        (eLpNorm (fun ω ↦ ⨆ Λ : GalerkinCutoff, ‖B Λ tr ω‖) (ENNReal.ofReal p) P).toReal ≤
          C * M.C_m * M.C_S ^ 2 * M.sk.const *
            blockProfile d M.gEnv eps0 tr.1.1 tr.1.2.1 tr.1.2.2) :
    ∃ Ω_star : Set Ω, (∀ᵐ ω ∂P, ω ∈ Ω_star) ∧ P Ω_star = 1 ∧
      ∃ C_star : Ω → ℝ, Measurable C_star ∧ (∀ ω, 0 ≤ C_star ω) ∧
        ∀ ω ∈ Ω_star, ∀ (Λ : GalerkinCutoff) (tr : Triads M.adm),
          ‖B Λ tr ω‖ ≤ C_star ω * blockProfile d M.gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2 := by
  let p : ℝ := max 2 (1 / ρ + 1)
  have hp2 : 2 ≤ p := le_max_left _ _
  have hp_pos : 0 < p := by linarith
  have hpρ_gt : 1 < p * ρ := by
    have h1 : 1 / ρ < p := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    calc (1 : ℝ) = (1 / ρ) * ρ := by field_simp [hρ.ne']
      _ < p * ρ := mul_lt_mul_of_pos_right h1 hρ
  obtain ⟨C_sup, hC_sup, hiSup⟩ := hiSup_bd hp2
  let X : Triads M.adm → Ω → ℝ := fun tr ω ↦ ⨆ Λ : GalerkinCutoff, ‖B Λ tr ω‖
  let A : Triads M.adm → ℝ := fun tr ↦ blockProfile d M.gEnv eps0 tr.1.1 tr.1.2.1 tr.1.2.2
  let L : Triads M.adm → ℝ := fun tr ↦
    (dyadicScale tr.1.1) ^ ρ * (dyadicScale tr.1.2.1) ^ ρ * (dyadicScale tr.1.2.2) ^ ρ
  have hX_nn : ∀ tr ω, 0 ≤ X tr ω := fun _ _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hA_nn : ∀ tr, 0 ≤ A tr := fun tr ↦ by
    dsimp [A]; rw [blockProfile_apply]
    have := (M.gEnv_pos tr.1.1).le
    have := (dyadicScale_pos tr.1.1).le
    have := (dyadicScale_pos tr.1.2.1).le
    have := (dyadicScale_pos tr.1.2.2).le
    positivity
  have hL_ge1 : ∀ tr, 1 ≤ L tr := fun tr ↦
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (one_le_dyadicScale _) hρ.le)
        (Real.one_le_rpow (one_le_dyadicScale _) hρ.le))
      (Real.one_le_rpow (one_le_dyadicScale _) hρ.le)
  have hsk_nn : 0 ≤ M.sk.const := by
    rw [SoftIncidenceKernel.const_def]
    exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)
  let C_p : ℝ := C_sup * M.C_m * M.C_S ^ 2 * M.sk.const
  have hCp_nn : 0 ≤ C_p :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_sup M.hC_m_nonneg) (sq_nonneg _)) hsk_nn
  have hL_summ : Summable fun tr : Triads M.adm ↦ L tr ^ (-p) := by
    refine (summable_dyadicScale_triad_neg_rpow M.adm (by linarith : 0 < p * ρ)).congr
      fun tr ↦ ?_
    have hdN := dyadicScale_pos tr.1.1
    have hdQ := dyadicScale_pos tr.1.2.1
    have hdM := dyadicScale_pos tr.1.2.2
    dsimp [L]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hdN.le _) (Real.rpow_nonneg hdQ.le _))
        (Real.rpow_nonneg hdM.le _),
      Real.mul_rpow (Real.rpow_nonneg hdN.le _) (Real.rpow_nonneg hdQ.le _),
      ← Real.rpow_mul hdN.le, ← Real.rpow_mul hdQ.le, ← Real.rpow_mul hdM.le]
    congr 1
    · congr 1
      · congr 1; ring
      · congr 1; ring
    · congr 1; ring
  obtain ⟨Ω_star, hΩ_ae, hP_star, C0, hC0_meas, hC0_ge1, hbound⟩ :=
    dyadic_borel_cantelli_device_nonneg hX_nn hA_nn hL_ge1 hp_pos hCp_nn
      (fun tr ↦ (hiSup tr).1) (fun tr ↦ (hiSup tr).2) hL_summ
  have hcOut_nn : 0 ≤ M.adm.cOut := zero_le_one.trans M.adm.hcOut_ge_one
  refine ⟨Ω_star, hΩ_ae, hP_star, fun ω ↦ M.adm.cOut ^ ρ * C0 ω,
    measurable_const.mul hC0_meas,
    fun ω ↦ mul_nonneg (Real.rpow_nonneg hcOut_nn _) (by linarith [hC0_ge1 ω]),
    fun ω hω Λ tr ↦ ?_⟩
  obtain ⟨_, S, f, hSne, hf_cov⟩ := hcov tr
  have hle_X : ‖B Λ tr ω‖ ≤ X tr ω :=
    norm_le_iSup_of_finite_cover S hSne (fun Λ' ↦ B Λ' tr) f hf_cov Λ ω
  have hX_le := hbound ω hω tr
  have habs := dyadic_loss_absorb_blockProfile (d := d) M.adm M.gEnv
    (fun jN ↦ (M.gEnv_pos jN).le) hρ.le h_hier tr.2
  calc ‖B Λ tr ω‖ ≤ X tr ω := hle_X
    _ ≤ C0 ω * L tr * A tr := hX_le
    _ = C0 ω * (L tr * blockProfile d M.gEnv eps0 tr.1.1 tr.1.2.1 tr.1.2.2) := by
        dsimp [L, A]; ring
    _ ≤ C0 ω * (M.adm.cOut ^ ρ * blockProfile d M.gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2) :=
        mul_le_mul_of_nonneg_left habs (by linarith [hC0_ge1 ω])
    _ = (M.adm.cOut ^ ρ * C0 ω) * blockProfile d M.gEnv eps tr.1.1 tr.1.2.1 tr.1.2.2 := by ring

/-- Lemma `lem:BC` (`\eqref{eq:loss-hierarchy}`--`\eqref{eq:path-block}`, decoupled case):
simultaneous pathwise block control across all admissible dyadic triples and all Galerkin
cutoffs `Λ ∈ 𝔻 ∪ {∞}` on a full-probability event `Ω_*`, without any inter-block independence. -/
theorem decoupledBlockPath_simultaneous_bound {d K : ℕ} {T eps : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (gal : GalerkinFiniteStateCondition M) :
    ∃ Ω_star : Set Ω, (∀ᵐ ω ∂P, ω ∈ Ω_star) ∧ P Ω_star = 1 ∧
      ∃ C_star : Ω → ℝ, Measurable C_star ∧ (∀ ω, 0 ≤ C_star ω) ∧
        ∀ ω ∈ Ω_star, ∀ (Λ : GalerkinCutoff) {jN jQ jM : ℕ},
          IsAdmissibleTriad M.adm jN jQ jM →
          ‖decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM ω‖ ≤
            C_star ω * blockProfile d M.gEnv eps jN jQ jM := by
  let _ := hW1.isProbabilityMeasure
  obtain ⟨eps0, ρ, heps0, _, hρ, h_hier⟩ := exists_loss_hierarchy_params heps
  obtain ⟨K_rho, _, h_rho⟩ := rhoGalerkinPair_finite_states M.cs M.gm
  obtain ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn, hbd⟩ :=
    simult_pathwise_block_bound M hρ h_hier.le
      (fun Λ tr ↦ decoupledBlockPath hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
      (fun tr ↦ by
        obtain ⟨s_rho, _, h_rho_cov⟩ := (h_rho tr.1.1).1
        obtain ⟨s_t, _, h_t_cov⟩ := gal.finite_states tr.1.1 tr.1.2.1 tr.1.2.2
        obtain ⟨Λ₁, h1, _⟩ := h_rho_cov ⊤
        obtain ⟨Λ₂, h2, _⟩ := h_t_cov ⊤
        refine ⟨GalerkinCutoff × GalerkinCutoff, s_rho ×ˢ s_t,
          fun q ↦ canonDecoupledOpPath hW1 hW2 hindep M ass tr.1.1 tr.1.2.1 tr.1.2.2
            (pairStateOfModel M q.1 q.2 tr.1.1 tr.1.2.1 tr.1.2.2),
          ⟨(Λ₁, Λ₂), Finset.mem_product.mpr ⟨h1, h2⟩⟩, fun Λ ↦ ?_⟩
        obtain ⟨a, ha, ha_eq⟩ := h_rho_cov Λ
        obtain ⟨b, hb, hb_eq⟩ := h_t_cov Λ
        exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩,
          decoupledBlockPath_eq_of_state_eq hW1 hW2 hindep M ass ha_eq hb_eq⟩)
      (fun {p} hp ↦ by
        obtain ⟨C, hC, hiSup⟩ :=
          exists_decoupledBlock_iSup_eLpNorm_le hp heps0 hW1 hW2 hindep M ass gal
        exact ⟨C, hC, fun tr ↦ hiSup tr.2⟩)
  exact ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn,
    fun ω hω Λ {jN jQ jM} hadm ↦ hbd ω hω Λ ⟨(jN, jQ, jM), hadm⟩⟩

/-- Lemma `lem:BC` (`\eqref{eq:loss-hierarchy}`--`\eqref{eq:path-block}`, Wick-centered case):
simultaneous pathwise block control across all admissible dyadic triples and all Galerkin
cutoffs `Λ ∈ 𝔻 ∪ {∞}` on a full-probability event `Ω_*`, without any inter-block independence. -/
theorem wickBlockPath_simultaneous_bound {d K : ℕ} {T eps : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (heps : 0 < eps)
    (hW : IsIsonormalProcess W P) (M : LocalizedTimeModel d K T ℋ ℋ)
    (ass : TimeRegularityAssumption M) (gal : GalerkinFiniteStateCondition M) :
    ∃ Ω_star : Set Ω, (∀ᵐ ω ∂P, ω ∈ Ω_star) ∧ P Ω_star = 1 ∧
      ∃ C_star : Ω → ℝ, Measurable C_star ∧ (∀ ω, 0 ≤ C_star ω) ∧
        ∀ ω ∈ Ω_star, ∀ (Λ : GalerkinCutoff) {jN jQ jM : ℕ},
          IsAdmissibleTriad M.adm jN jQ jM →
          ‖wickBlockPath hW M ass Λ jN jQ jM ω‖ ≤
            C_star ω * blockProfile d M.gEnv eps jN jQ jM := by
  let _ := hW.isProbabilityMeasure
  obtain ⟨eps0, ρ, heps0, _, hρ, h_hier⟩ := exists_loss_hierarchy_params heps
  obtain ⟨K_rho, _, h_rho⟩ := rhoGalerkinPair_finite_states M.cs M.gm
  obtain ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn, hbd⟩ :=
    simult_pathwise_block_bound M hρ h_hier.le
      (fun Λ tr ↦ wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
      (fun tr ↦ by
        obtain ⟨s_rho, _, h_rho_cov⟩ := (h_rho tr.1.1).1
        obtain ⟨s_t, _, h_t_cov⟩ := gal.finite_states tr.1.1 tr.1.2.1 tr.1.2.2
        obtain ⟨Λ₁, h1, _⟩ := h_rho_cov ⊤
        obtain ⟨Λ₂, h2, _⟩ := h_t_cov ⊤
        refine ⟨GalerkinCutoff × GalerkinCutoff, s_rho ×ˢ s_t,
          fun q ↦ canonWickOpPath hW M ass tr.1.1 tr.1.2.1 tr.1.2.2
            (pairStateOfModel M q.1 q.2 tr.1.1 tr.1.2.1 tr.1.2.2),
          ⟨(Λ₁, Λ₂), Finset.mem_product.mpr ⟨h1, h2⟩⟩, fun Λ ↦ ?_⟩
        obtain ⟨a, ha, ha_eq⟩ := h_rho_cov Λ
        obtain ⟨b, hb, hb_eq⟩ := h_t_cov Λ
        exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩,
          wickBlockPath_eq_of_state_eq hW M ass ha_eq hb_eq⟩)
      (fun {p} hp ↦ by
        obtain ⟨C, hC, hiSup⟩ := exists_wickBlock_iSup_eLpNorm_le hp heps0 hW M ass gal
        exact ⟨C, hC, fun tr ↦ hiSup tr.2⟩)
  exact ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn,
    fun ω hω Λ {jN jQ jM} hadm ↦ hbd ω hω Λ ⟨(jN, jQ, jM), hadm⟩⟩

/-! ### 2. Full-Sequence Pathwise Convergence (`thm:pathwise`) -/

private noncomputable def canonExhaustingSeqPC (adm : DyadicAdmissibility) :
    ℕ → Finset (Triads adm) :=
  let _ : Encodable (Triads adm) := Encodable.ofCountable (Triads adm)
  fun m ↦ (Finset.range m).biUnion fun k ↦ Option.toFinset (@Encodable.decode (Triads adm) _ k)

private lemma tendsto_canonExhaustingSeqPC (adm : DyadicAdmissibility) :
    Tendsto (canonExhaustingSeqPC adm) atTop atTop := by
  let _ : Encodable (Triads adm) := Encodable.ofCountable (Triads adm)
  refine Filter.tendsto_atTop_atTop.mpr fun F ↦ ⟨F.sup Encodable.encode + 1, fun m hm x hxF ↦ ?_⟩
  refine Finset.mem_biUnion.mpr ⟨Encodable.encode x, Finset.mem_range.mpr ?_, ?_⟩
  · exact Nat.lt_of_le_of_lt (Finset.le_sup hxF) hm
  · simp [Encodable.encodek]

private lemma pathwise_ae_eq_Lp {d K : ℕ} {T σ β ζ : ℝ}
    {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂)
    (B : Triads M.adm → Ω → C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d))
    (B_Lp : Ω → DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ)
    (hB_meas : ∀ tr, AEStronglyMeasurable (B tr) P)
    (h_fin_mem : ∀ E : Finset (Triads M.adm),
      MemLp (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) M.hT E B) (ENNReal.ofReal 2) P)
    (hB_lp : Tendsto (fun E : Finset (Triads M.adm) ↦
      (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
        M.hT E B ω - B_Lp ω‖) (ENNReal.ofReal 2) P).toReal) atTop (𝓝 0))
    (hB_lp_mem : MemLp B_Lp (ENNReal.ofReal 2) P)
    (h_path : ∀ᵐ ω ∂P,
      Tendsto (fun F : Finset (Triads M.adm) ↦
        finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) M.hT (F.image Subtype.val)
          (restrictBlock (fun tr ↦ B tr ω) F))
        atTop (𝓝 (assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) M.hT M.adm
          (fun tr ↦ B tr ω)))) :
    (fun ω ↦ assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) M.hT M.adm
      (fun tr ↦ B tr ω)) =ᵐ[P] B_Lp := by
  let seq := canonExhaustingSeqPC M.adm
  have hseq := tendsto_canonExhaustingSeqPC M.adm
  have h1 : TendstoInMeasure P
      (fun m ↦ finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) M.hT (seq m) B)
      atTop
      (fun ω ↦ assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) M.hT M.adm
        (fun tr ↦ B tr ω)) := by
    refine MeasureTheory.tendstoInMeasure_of_tendsto_ae
      (fun m ↦ aestronglyMeasurable_finiteShellVolterraRandom M.hT (seq m) B hB_meas) ?_
    filter_upwards [h_path] with ω hω
    simpa only [finiteShellVolterraRandom_def, Function.comp_def] using hω.comp hseq
  have h2 : TendstoInMeasure P
      (fun m ↦ finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) M.hT (seq m) B)
      atTop B_Lp := by
    refine MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm
      (p := ENNReal.ofReal 2) (by norm_num) ?_
    have h_ofReal : Tendsto (fun m ↦ ENNReal.ofReal
        (eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
          M.hT (seq m) B ω - B_Lp ω‖) (ENNReal.ofReal 2) P).toReal) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (hB_lp.comp hseq)
    refine h_ofReal.congr fun m ↦ ?_
    have hdiff_mem := (h_fin_mem (seq m)).sub hB_lp_mem
    have heq : eLpNorm (fun ω ↦ ‖finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
          M.hT (seq m) B ω - B_Lp ω‖) (ENNReal.ofReal 2) P =
        eLpNorm (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ)
          M.hT (seq m) B - B_Lp) (ENNReal.ofReal 2) P :=
      eLpNorm_norm _ hdiff_mem.aestronglyMeasurable
    rw [heq, ENNReal.ofReal_toReal hdiff_mem.eLpNorm_ne_top]
  exact MeasureTheory.tendstoInMeasure_ae_unique h1 h2

private lemma eval_secondChaos_of_ae_eq {d : ℕ} {T σ β ζ : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {S : Submodule ℝ (Lp ℝ 2 P)}
    {B_path B_Lp : Ω → DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ}
    (hae : B_path =ᵐ[P] B_Lp) (w : DyadicSourceSpace d T σ) (jM : ℕ) (t : ℝ) (g : L2Freq d)
    (hLp : ∃ hInt : MemLp (fun ω ↦ ⟪(B_Lp ω w).toSeq jM t, g⟫) 2 P, hInt.toLp _ ∈ S) :
    ∃ hInt : MemLp (fun ω ↦ ⟪(B_path ω w).toSeq jM t, g⟫) 2 P, hInt.toLp _ ∈ S := by
  obtain ⟨hInt₀, hmem₀⟩ := hLp
  have hae_eval : (fun ω ↦ ⟪(B_path ω w).toSeq jM t, g⟫) =ᵐ[P]
      fun ω ↦ ⟪(B_Lp ω w).toSeq jM t, g⟫ :=
    hae.mono fun ω hω ↦ by simp only [hω]
  have hInt : MemLp (fun ω ↦ ⟪(B_path ω w).toSeq jM t, g⟫) 2 P := hInt₀.ae_eq hae_eval.symm
  have htoLp : hInt.toLp _ = hInt₀.toLp _ :=
    Lp.ext (hInt.coeFn_toLp.trans (hae_eval.trans hInt₀.coeFn_toLp.symm))
  exact ⟨hInt, htoLp ▸ hmem₀⟩

/-- Pathwise full-series decoupled second-chaos operator `ℬ^∘_Λ(ω) : 𝕏_T^σ →L[ℝ] 𝕐_T^{β,ζ}`
(`\eqref{eq:assembled}`). -/
def decoupledPathwiseOp {d K : ℕ} {T σ β ζ : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (ω : Ω) :
    DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ :=
  assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) M.hT M.adm
    (fun tr ↦ decoupledBlockPath hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2 ω)

/-- Definitional expansion of `decoupledPathwiseOp`. -/
lemma decoupledPathwiseOp_def {d K : ℕ} {T σ β ζ : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (ω : Ω) :
    decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW1 hW2 hindep M ass Λ ω =
      assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) M.hT M.adm
        (fun tr ↦ decoupledBlockPath hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2 ω) := by
  unfold decoupledPathwiseOp; rfl

/-- Pathwise full-series Wick-centered second-chaos operator `ℬ^∘_Λ(ω) : 𝕏_T^σ →L[ℝ] 𝕐_T^{β,ζ}`
(`\eqref{eq:assembled}`). -/
def wickPathwiseOp {d K : ℕ} {T σ β ζ : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (ω : Ω) :
    DyadicSourceSpace d T σ →L[ℝ] DyadicTargetSpace d T β ζ :=
  assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) M.hT M.adm
    (fun tr ↦ wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2 ω)

/-- Definitional expansion of `wickPathwiseOp`. -/
lemma wickPathwiseOp_def {d K : ℕ} {T σ β ζ : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    (Λ : GalerkinCutoff) (ω : Ω) :
    wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW M ass Λ ω =
      assembledDeterministicCLM (σ := σ) (β := β) (ζ := ζ) M.hT M.adm
        (fun tr ↦ wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2 ω) := by
  unfold wickPathwiseOp; rfl

/-- Theorem `thm:pathwise` (`\eqref{eq:path-uniform}`, `\eqref{eq:path-conv}`, `P`-a.e. agreement
with the `L^p` assembly, and second Wiener chaos closure; decoupled case). -/
theorem decoupledPathwiseOp_pathwise_convergence {d K : ℕ} {T σ β ζ eps : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (heps : 0 < eps)
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    (gal : GalerkinFiniteStateCondition M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤) :
    ∃ Ω_star : Set Ω, (∀ᵐ ω ∂P, ω ∈ Ω_star) ∧ P Ω_star = 1 ∧
      ∃ C_star : Ω → ℝ, Measurable C_star ∧ (∀ ω, 0 ≤ C_star ω) ∧
        (∀ ω ∈ Ω_star, ∀ (Λ : GalerkinCutoff) {jN jQ jM : ℕ},
          IsAdmissibleTriad M.adm jN jQ jM →
          ‖decoupledBlockPath hW1 hW2 hindep M ass Λ jN jQ jM ω‖ ≤
            C_star ω * blockProfile d M.gEnv eps jN jQ jM) ∧
        (∀ ω ∈ Ω_star, ∀ (Λ : GalerkinCutoff),
          Tendsto (fun F : Finset (Triads M.adm) ↦
            finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) M.hT (F.image Subtype.val)
              (restrictBlock (fun tr ↦
                decoupledBlockPath hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2 ω) F))
            atTop (𝓝 (decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ)
              hW1 hW2 hindep M ass Λ ω)) ∧
          ‖decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW1 hW2 hindep M ass Λ ω‖ ≤
            C_star ω * (T * (sobolevMajorant d M.adm M.gEnv eps β σ).toReal +
              T ^ 2 * (besovMajorant d M.adm M.gEnv eps ζ σ).toReal)) ∧
        (∀ ω ∈ Ω_star,
          (⨆ Λ : GalerkinCutoff,
            ‖decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW1 hW2 hindep M ass Λ ω‖) ≤
            C_star ω * (T * (sobolevMajorant d M.adm M.gEnv eps β σ).toReal +
              T ^ 2 * (besovMajorant d M.adm M.gEnv eps ζ σ).toReal)) ∧
        (∀ ω ∈ Ω_star,
          Tendsto (fun jL : ℕ ↦ decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ)
              hW1 hW2 hindep M ass (jL : GalerkinCutoff) ω)
            atTop (𝓝 (decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ)
              hW1 hW2 hindep M ass ⊤ ω))) ∧
        (∀ Λ : GalerkinCutoff,
          decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW1 hW2 hindep M ass Λ =ᵐ[P]
            decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ)
              heps hW1 hW2 hindep M ass hMaj Λ) ∧
        (∀ (Λ : GalerkinCutoff) (w : DyadicSourceSpace d T σ) (jM : ℕ) {t : ℝ},
          t ∈ Icc (0 : ℝ) T → ∀ g : L2Freq d,
            ∃ hInt : MemLp (fun ω ↦
                ⟪(decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ)
                  hW1 hW2 hindep M ass Λ ω w).toSeq jM t, g⟫) 2 P,
              hInt.toLp _ ∈ decoupledSecondChaosSubmodule hW1 hW2) := by
  let _ := hW1.isProbabilityMeasure
  obtain ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn, hblk⟩ :=
    decoupledBlockPath_simultaneous_bound heps hW1 hW2 hindep M ass gal
  obtain ⟨_, _, h_rho⟩ := rhoGalerkinPair_finite_states M.cs M.gm
  have hconv_series : ∀ ω ∈ Ω_star, ∀ (Λ : GalerkinCutoff),
      Tendsto (fun F : Finset (Triads M.adm) ↦
        finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) M.hT (F.image Subtype.val)
          (restrictBlock (fun tr ↦
            decoupledBlockPath hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2 ω) F))
        atTop (𝓝 (decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ)
          hW1 hW2 hindep M ass Λ ω)) ∧
      ‖decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW1 hW2 hindep M ass Λ ω‖ ≤
        C_star ω * (T * (sobolevMajorant d M.adm M.gEnv eps β σ).toReal +
          T ^ 2 * (besovMajorant d M.adm M.gEnv eps ζ σ).toReal) := fun ω hω Λ ↦ by
    rw [decoupledPathwiseOp_def]
    exact ⟨tendsto_finiteShellVolterraCLM_assembledDeterministicCLM M.hT M.adm M.gEnv eps hMaj
        _ (hC_nn ω) fun tr ↦ hblk ω hω Λ tr.2,
      norm_assembledDeterministicCLM_le M.hT M.adm M.gEnv eps hMaj _ (hC_nn ω) fun tr ↦
        hblk ω hω Λ tr.2⟩
  have hsup_bd : ∀ ω ∈ Ω_star,
      (⨆ Λ : GalerkinCutoff,
        ‖decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW1 hW2 hindep M ass Λ ω‖) ≤
        C_star ω * (T * (sobolevMajorant d M.adm M.gEnv eps β σ).toReal +
          T ^ 2 * (besovMajorant d M.adm M.gEnv eps ζ σ).toReal) := fun ω hω ↦
    Real.iSup_le (fun Λ ↦ (hconv_series ω hω Λ).2)
      (mul_nonneg (hC_nn ω) (add_nonneg (mul_nonneg M.hT ENNReal.toReal_nonneg)
        (mul_nonneg (sq_nonneg T) ENNReal.toReal_nonneg)))
  have hpath_conv : ∀ ω ∈ Ω_star,
      Tendsto (fun jL : ℕ ↦ decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ)
          hW1 hW2 hindep M ass (jL : GalerkinCutoff) ω)
        atTop (𝓝 (decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ)
          hW1 hW2 hindep M ass ⊤ ω)) := fun ω hω ↦ by
    simp only [decoupledPathwiseOp_def]
    refine tendsto_assembledDeterministicCLM (ι := ℕ) (l := atTop) M.hT M.adm M.gEnv eps hMaj
      (fun (jL : ℕ) tr ↦ decoupledBlockPath hW1 hW2 hindep M ass (jL : GalerkinCutoff)
        tr.1.1 tr.1.2.1 tr.1.2.2 ω)
      (fun tr ↦ decoupledBlockPath hW1 hW2 hindep M ass ⊤ tr.1.1 tr.1.2.1 tr.1.2.2 ω)
      (hC_nn ω) (fun (jL : ℕ) tr ↦ hblk ω hω (jL : GalerkinCutoff) tr.2) fun tr ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(h_rho tr.1.1).2, gal.eventually_top tr.1.1 tr.1.2.1 tr.1.2.2] with jL h1 h2
    have heq := decoupledBlockPath_eq_of_state_eq hW1 hW2 hindep M ass h1 h2
    rw [← stateOfModel_eq_pairStateOfModel_self, ← decoupledBlockPath_def] at heq
    exact (congrFun heq ω).symm
  obtain ⟨C2, hC2, hLp2⟩ :=
    decoupledAssembledOp_Lp_assembly (σ := σ) (β := β) (ζ := ζ) heps hW1 hW2 hindep M ass hMaj
      (p := 2) le_rfl
  obtain ⟨Cblk, hCblk, hblk2⟩ :=
    exists_decoupledBlock_eLpNorm_le (p := 2) le_rfl heps hW1 hW2 hindep M ass
  have hsk_nn : 0 ≤ M.sk.const := by
    rw [SoftIncidenceKernel.const_def]
    exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)
  have hae_eq : ∀ Λ : GalerkinCutoff,
      decoupledPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW1 hW2 hindep M ass Λ =ᵐ[P]
        decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW1 hW2 hindep M ass hMaj Λ := by
    intro Λ
    have hfin_mem : ∀ E : Finset (Triads M.adm),
        MemLp (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) M.hT E
          (fun tr ↦ decoupledBlockPath hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2))
          (ENNReal.ofReal 2) P := fun E ↦
      finiteShellVolterraRandom_memLp_of_bd M.hT M.adm M.gEnv eps hMaj _ le_rfl
        (mul_nonneg (mul_nonneg (mul_nonneg hCblk M.hC_m_nonneg) (sq_nonneg _)) hsk_nn)
        (fun tr ↦ aestronglyMeasurable_decoupledBlockPath hW1 hW2 hindep M ass Λ
          tr.1.1 tr.1.2.1 tr.1.2.2)
        (fun tr ↦ (hblk2 Λ tr.2).1) (fun tr ↦ (hblk2 Λ tr.2).2) E
    exact pathwise_ae_eq_Lp M
      (fun tr ↦ decoupledBlockPath hW1 hW2 hindep M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
      (decoupledAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW1 hW2 hindep M ass hMaj Λ)
      (fun tr ↦ aestronglyMeasurable_decoupledBlockPath hW1 hW2 hindep M ass Λ
        tr.1.1 tr.1.2.1 tr.1.2.2)
      hfin_mem (hLp2 Λ).2.2.1 (hLp2 Λ).1
      (hΩ_ae.mono fun ω hω ↦ by
        simpa only [decoupledPathwiseOp_def] using (hconv_series ω hω Λ).1)
  refine ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn, hblk, hconv_series, hsup_bd, hpath_conv,
    hae_eq, fun Λ w jM {t} ht g ↦ ?_⟩
  exact eval_secondChaos_of_ae_eq (hae_eq Λ) w jM t g
    (decoupledAssembledOp_eval_mem_secondChaos heps hW1 hW2 hindep M ass hMaj Λ w jM ht g)

/-- Theorem `thm:pathwise` (`\eqref{eq:path-uniform}`, `\eqref{eq:path-conv}`, `P`-a.e. agreement
with the `L^p` assembly, and second Wiener chaos closure; Wick-centered same-family case). -/
theorem wickPathwiseOp_pathwise_convergence {d K : ℕ} {T σ β ζ eps : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}
    (heps : 0 < eps)
    (hW : IsIsonormalProcess W P) (M : LocalizedTimeModel d K T ℋ ℋ)
    (ass : TimeRegularityAssumption M) (gal : GalerkinFiniteStateCondition M)
    (hMaj : sobolevMajorant d M.adm M.gEnv eps β σ +
      besovMajorant d M.adm M.gEnv eps ζ σ < ⊤) :
    ∃ Ω_star : Set Ω, (∀ᵐ ω ∂P, ω ∈ Ω_star) ∧ P Ω_star = 1 ∧
      ∃ C_star : Ω → ℝ, Measurable C_star ∧ (∀ ω, 0 ≤ C_star ω) ∧
        (∀ ω ∈ Ω_star, ∀ (Λ : GalerkinCutoff) {jN jQ jM : ℕ},
          IsAdmissibleTriad M.adm jN jQ jM →
          ‖wickBlockPath hW M ass Λ jN jQ jM ω‖ ≤
            C_star ω * blockProfile d M.gEnv eps jN jQ jM) ∧
        (∀ ω ∈ Ω_star, ∀ (Λ : GalerkinCutoff),
          Tendsto (fun F : Finset (Triads M.adm) ↦
            finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) M.hT (F.image Subtype.val)
              (restrictBlock (fun tr ↦
                wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2 ω) F))
            atTop (𝓝 (wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW M ass Λ ω)) ∧
          ‖wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW M ass Λ ω‖ ≤
            C_star ω * (T * (sobolevMajorant d M.adm M.gEnv eps β σ).toReal +
              T ^ 2 * (besovMajorant d M.adm M.gEnv eps ζ σ).toReal)) ∧
        (∀ ω ∈ Ω_star,
          (⨆ Λ : GalerkinCutoff,
            ‖wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW M ass Λ ω‖) ≤
            C_star ω * (T * (sobolevMajorant d M.adm M.gEnv eps β σ).toReal +
              T ^ 2 * (besovMajorant d M.adm M.gEnv eps ζ σ).toReal)) ∧
        (∀ ω ∈ Ω_star,
          Tendsto (fun jL : ℕ ↦ wickPathwiseOp (σ := σ) (β := β) (ζ := ζ)
              hW M ass (jL : GalerkinCutoff) ω)
            atTop (𝓝 (wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW M ass ⊤ ω))) ∧
        (∀ Λ : GalerkinCutoff,
          wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW M ass Λ =ᵐ[P]
            wickAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW M ass hMaj Λ) ∧
        (∀ (Λ : GalerkinCutoff) (w : DyadicSourceSpace d T σ) (jM : ℕ) {t : ℝ},
          t ∈ Icc (0 : ℝ) T → ∀ g : L2Freq d,
            ∃ hInt : MemLp (fun ω ↦
                ⟪(wickPathwiseOp (σ := σ) (β := β) (ζ := ζ)
                  hW M ass Λ ω w).toSeq jM t, g⟫) 2 P,
              hInt.toLp _ ∈ wickSecondChaosSubmodule hW) := by
  let _ := hW.isProbabilityMeasure
  obtain ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn, hblk⟩ :=
    wickBlockPath_simultaneous_bound heps hW M ass gal
  obtain ⟨_, _, h_rho⟩ := rhoGalerkinPair_finite_states M.cs M.gm
  have hconv_series : ∀ ω ∈ Ω_star, ∀ (Λ : GalerkinCutoff),
      Tendsto (fun F : Finset (Triads M.adm) ↦
        finiteShellVolterraCLM (σ := σ) (β := β) (ζ := ζ) M.hT (F.image Subtype.val)
          (restrictBlock (fun tr ↦
            wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2 ω) F))
        atTop (𝓝 (wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW M ass Λ ω)) ∧
      ‖wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW M ass Λ ω‖ ≤
        C_star ω * (T * (sobolevMajorant d M.adm M.gEnv eps β σ).toReal +
          T ^ 2 * (besovMajorant d M.adm M.gEnv eps ζ σ).toReal) := fun ω hω Λ ↦ by
    rw [wickPathwiseOp_def]
    exact ⟨tendsto_finiteShellVolterraCLM_assembledDeterministicCLM M.hT M.adm M.gEnv eps hMaj
        _ (hC_nn ω) fun tr ↦ hblk ω hω Λ tr.2,
      norm_assembledDeterministicCLM_le M.hT M.adm M.gEnv eps hMaj _ (hC_nn ω) fun tr ↦
        hblk ω hω Λ tr.2⟩
  have hsup_bd : ∀ ω ∈ Ω_star,
      (⨆ Λ : GalerkinCutoff,
        ‖wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW M ass Λ ω‖) ≤
        C_star ω * (T * (sobolevMajorant d M.adm M.gEnv eps β σ).toReal +
          T ^ 2 * (besovMajorant d M.adm M.gEnv eps ζ σ).toReal) := fun ω hω ↦
    Real.iSup_le (fun Λ ↦ (hconv_series ω hω Λ).2)
      (mul_nonneg (hC_nn ω) (add_nonneg (mul_nonneg M.hT ENNReal.toReal_nonneg)
        (mul_nonneg (sq_nonneg T) ENNReal.toReal_nonneg)))
  have hpath_conv : ∀ ω ∈ Ω_star,
      Tendsto (fun jL : ℕ ↦ wickPathwiseOp (σ := σ) (β := β) (ζ := ζ)
          hW M ass (jL : GalerkinCutoff) ω)
        atTop (𝓝 (wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW M ass ⊤ ω)) := fun ω hω ↦ by
    simp only [wickPathwiseOp_def]
    refine tendsto_assembledDeterministicCLM (ι := ℕ) (l := atTop) M.hT M.adm M.gEnv eps hMaj
      (fun (jL : ℕ) tr ↦ wickBlockPath hW M ass (jL : GalerkinCutoff)
        tr.1.1 tr.1.2.1 tr.1.2.2 ω)
      (fun tr ↦ wickBlockPath hW M ass ⊤ tr.1.1 tr.1.2.1 tr.1.2.2 ω)
      (hC_nn ω) (fun (jL : ℕ) tr ↦ hblk ω hω (jL : GalerkinCutoff) tr.2) fun tr ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(h_rho tr.1.1).2, gal.eventually_top tr.1.1 tr.1.2.1 tr.1.2.2] with jL h1 h2
    have heq := wickBlockPath_eq_of_state_eq hW M ass h1 h2
    rw [← stateOfModel_eq_pairStateOfModel_self, ← wickBlockPath_def] at heq
    exact (congrFun heq ω).symm
  obtain ⟨C2, hC2, hLp2⟩ :=
    wickAssembledOp_Lp_assembly (σ := σ) (β := β) (ζ := ζ) heps hW M ass hMaj (p := 2) le_rfl
  obtain ⟨Cblk, hCblk, hblk2⟩ := exists_wickBlock_eLpNorm_le (p := 2) le_rfl heps hW M ass
  have hsk_nn : 0 ≤ M.sk.const := by
    rw [SoftIncidenceKernel.const_def]
    exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)
  have hae_eq : ∀ Λ : GalerkinCutoff,
      wickPathwiseOp (σ := σ) (β := β) (ζ := ζ) hW M ass Λ =ᵐ[P]
        wickAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW M ass hMaj Λ := by
    intro Λ
    have hfin_mem : ∀ E : Finset (Triads M.adm),
        MemLp (finiteShellVolterraRandom (σ := σ) (β := β) (ζ := ζ) M.hT E
          (fun tr ↦ wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2))
          (ENNReal.ofReal 2) P := fun E ↦
      finiteShellVolterraRandom_memLp_of_bd M.hT M.adm M.gEnv eps hMaj _ le_rfl
        (mul_nonneg (mul_nonneg (mul_nonneg hCblk M.hC_m_nonneg) (sq_nonneg _)) hsk_nn)
        (fun tr ↦ aestronglyMeasurable_wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
        (fun tr ↦ (hblk2 Λ tr.2).1) (fun tr ↦ (hblk2 Λ tr.2).2) E
    exact pathwise_ae_eq_Lp M
      (fun tr ↦ wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
      (wickAssembledOp (σ := σ) (β := β) (ζ := ζ) heps hW M ass hMaj Λ)
      (fun tr ↦ aestronglyMeasurable_wickBlockPath hW M ass Λ tr.1.1 tr.1.2.1 tr.1.2.2)
      hfin_mem (hLp2 Λ).2.2.1 (hLp2 Λ).1
      (hΩ_ae.mono fun ω hω ↦ by simpa only [wickPathwiseOp_def] using (hconv_series ω hω Λ).1)
  refine ⟨Ω_star, hΩ_ae, hP_star, C_star, hC_meas, hC_nn, hblk, hconv_series, hsup_bd, hpath_conv,
    hae_eq, fun Λ w jM {t} ht g ↦ ?_⟩
  exact eval_secondChaos_of_ae_eq (hae_eq Λ) w jM t g
    (wickAssembledOp_eval_mem_secondChaos heps hW M ass hMaj Λ w jM ht g)

end Papers.arxiv_2606_26065
