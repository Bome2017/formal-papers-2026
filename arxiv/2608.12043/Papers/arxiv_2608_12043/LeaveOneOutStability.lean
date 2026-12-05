module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
TaeHo Yoon and Nicolas Loizou, "Direct Acceleration of Stochastic Root-Finding Without Variance
Reduction and Regularization", arXiv:2608.12043, https://arxiv.org/abs/2608.12043. Original paper
copyright (c) 2026 TaeHo Yoon and Nicolas Loizou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_12043.LeaveOneOutMeasurability
public import Papers.arxiv_2608_12043.MagicIdentity

import Mathlib.Tactic

/-!
# Error Extraction and Leave-One-Out Stability for S-Dual-OHM (`arXiv:2608.12043`)

Formalizes Lemma 4.3 and Lemma A.2 of Yoon and Loizou (`arXiv:2608.12043`), connecting the
Dual-OHM magic identity to leave-one-out stability of S-Dual-OHM trajectories under
Assumptions 3.1 and 3.2:

- **Lemma 4.3** (`lemma:extract-dependence-on-lower-bound`,
  `Papers.arxiv_2608_12043.sDualOHM_extract_dependence`): extracts the dependence on stochastic
  errors $e_k$ from Lemma 4.2, yielding
  $\mathbb{E}\left[\frac{(N-1)\alpha^2}{4}\|\mathbb{F}(x_{N-1})\|^2
    + \frac{\alpha}{2}\langle \mathbb{F}(x_{N-1}), x_{N-1} - x_0\rangle\right]
  - \sum_{j=1}^{N-1}\lambda_{N,j}\left(\frac{\alpha\sigma^2}{2B}
    + \mathbb{E}[\langle e_{j-1}, \mathbb{T}(x_{N-1})\rangle]\right) \le 0$.
- **Lemma A.2** (`lemma:loo-stability`, `Papers.arxiv_2608_12043.sDualOHM_loo_stability` and
  `Papers.arxiv_2608_12043.sDualOHM_loo_stability_terminal`): leave-one-out stability bound
  $\mathbb{E}[\|x_k - x_k^{(s)}\|^2] \le \frac{\alpha^2 \sigma^2}{B}
    \left(1 + \frac{(N-k)(N-k-1)}{(N-s)(N-s-1)}\right)$ for $s + 1 \le k < N$, and terminal bound
  $\mathbb{E}[\|x_{N-1} - x_{N-1}^{(s)}\|^2] \le \frac{\alpha^2 \sigma^2}{B}$.

## Main declarations

- `Papers.arxiv_2608_12043.integrable_norm_T_sDualOHM_sq`
- `Papers.arxiv_2608_12043.sDualOHM_extract_dependence`
- `Papers.arxiv_2608_12043.sDualOHM_loo_stability`,
  `Papers.arxiv_2608_12043.sDualOHM_loo_stability_terminal`

## Source correspondence

- Lemma 4.3 (`lemma:extract-dependence-on-lower-bound`, `arxiv.tex`, lines 393–404 & 824–844):
  `Papers.arxiv_2608_12043.sDualOHM_extract_dependence`.
- Lemma A.2 (`lemma:loo-stability`, `arxiv.tex`, lines 868–951):
  `Papers.arxiv_2608_12043.sDualOHM_loo_stability`,
  `Papers.arxiv_2608_12043.sDualOHM_loo_stability_terminal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12043

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators ENNReal NNReal

section LeaveOneOutStability

variable {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ξ]

/-- Strong measurability and $L^2$-integrability of $T \circ x_k$ for $k < N$. -/
theorem integrable_norm_T_sDualOHM_sq {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L α σ : ℝ} (hL : 0 < L)
    {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hF : IsCocoercive (1 / L) F)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat))
    (x₀ : E) {k : ℕ} (hkN : k < N) :
    StronglyMeasurable (fun ω ↦ nonexpansiveOp α F (sDualOHM (N := N) (B := B) α F Fhat x₀ k ω)) ∧
    Integrable (fun ω ↦ ‖nonexpansiveOp α F (sDualOHM (N := N) (B := B) α F Fhat x₀ k ω)‖ ^ 2)
      (sDualOHMMeasure N B ν) := by
  have hxm := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ hkN
  have hxsq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ hkN
  have hFm := (continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hxm
  have hFsq := integrable_norm_comp_sq_of_isCocoercive hL hF hxm.aestronglyMeasurable hxsq
  refine ⟨hxm.sub (hFm.const_smul α), ?_⟩
  refine integrable_norm_sub_sq hxm.aestronglyMeasurable (hFm.const_smul α).aestronglyMeasurable
    hxsq ?_
  have heq : (fun ω ↦ ‖α • F (sDualOHM (N := N) (B := B) α F Fhat x₀ k ω)‖ ^ 2) =
      fun ω ↦ α ^ 2 * ‖F (sDualOHM (N := N) (B := B) α F Fhat x₀ k ω)‖ ^ 2 := by
    ext ω
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq]
  exact hFsq.const_mul (α ^ 2)

/-- **Lemma 4.3** (`lemma:extract-dependence-on-lower-bound`, `arxiv.tex`, lines 393–404 &
824–844): under Assumptions 3.1 and 3.2 with $L > 0$, $0 < \alpha \le 2 / L$, $B \ge 1$, and
$N \ge 1$,
$$\mathbb{E}\left[\frac{(N - 1) \alpha^2}{4} \|\mathbb{F}(x_{N-1})\|^2
  + \frac{\alpha}{2} \langle \mathbb{F}(x_{N-1}), x_{N-1} - x_0 \rangle\right]
  - \sum_{j=1}^{N-1} \lambda_{N, j} \left(\frac{\alpha \sigma^2}{2 B}
    + \mathbb{E}[\langle e_{j-1}, \mathbb{T}(x_{N-1}) \rangle]\right) \le 0.$$ -/
theorem sDualOHM_extract_dependence {N B : ℕ} (hN : 1 ≤ N) (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L α σ : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα : α ≤ 2 / L) {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hcoc : IsCocoerciveInExpectation L F Fhat ν)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat)) (x₀ : E) :
    let μ := sDualOHMMeasure N B ν
    let x := fun k ω ↦ sDualOHM (N := N) (B := B) α F Fhat x₀ k ω
    let e := fun k ω ↦ sDualOHMError (N := N) (B := B) α F Fhat x₀ k ω
    (∫ ω, (((N : ℝ) - 1) * α ^ 2 / 4 * ‖F (x (N - 1) ω)‖ ^ 2 +
        (α / 2) * ⟪F (x (N - 1) ω), x (N - 1) ω - x₀⟫_ℝ) ∂μ) -
      ∑ j ∈ Finset.Icc 1 (N - 1),
        dualOHMLambda N j α *
          (α * σ ^ 2 / (2 * (B : ℝ)) +
            ∫ ω, ⟪e (j - 1) ω, nonexpansiveOp α F (x (N - 1) ω)⟫_ℝ ∂μ) ≤ 0 := by
  intro μ x e
  have hF : IsCocoercive (1 / L) F := hcoc.isCocoercive hL horacle
  have hN1 : N - 1 < N := by omega
  have hxN_m := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ hN1
  have hxN_sq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ hN1
  have hFN_m : StronglyMeasurable (fun ω ↦ F (x (N - 1) ω)) :=
    (continuous_of_isCocoercive hL hF).comp_stronglyMeasurable hxN_m
  have hFN_sq : Integrable (fun ω ↦ ‖F (x (N - 1) ω)‖ ^ 2) μ :=
    integrable_norm_comp_sq_of_isCocoercive hL hF hxN_m.aestronglyMeasurable hxN_sq
  have ⟨hTN_m, hTN_sq⟩ := integrable_norm_T_sDualOHM_sq (α := α) hB hL horacle hF hFhat x₀ hN1
  have hmain_int : Integrable (fun ω ↦
      ((N : ℝ) - 1) * α ^ 2 / 4 * ‖F (x (N - 1) ω)‖ ^ 2 +
        (α / 2) * ⟪F (x (N - 1) ω), x (N - 1) ω - x₀⟫_ℝ) μ := by
    refine (hFN_sq.const_mul _).add ?_
    refine (integrable_inner_of_integrable_norm_sq hFN_m.aestronglyMeasurable
      (hxN_m.sub stronglyMeasurable_const).aestronglyMeasurable hFN_sq
      (integrable_norm_sub_sq hxN_m.aestronglyMeasurable aestronglyMeasurable_const
        hxN_sq (integrable_const _))).const_mul (α / 2)
  have hQ_int : ∀ j ∈ Finset.Icc 1 (N - 1),
      Integrable (fun ω ↦
        dualOHMQ α (x (j - 1) ω) (x (N - 1) ω)
          (sDualOHMStepF F Fhat ω (j - 1) (x (j - 1) ω)) (F (x (N - 1) ω))) μ := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjlt : j - 1 < N := by omega
    have hxj_m := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ hjlt
    have hxj_sq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ hjlt
    have hFj_m := sDualOHMStepF_stronglyMeasurable hB α hL horacle hF hFhat x₀ hjlt
    have hFj_sq := integrable_norm_sDualOHMStepF_sq hB α hL horacle hF hFhat x₀ hjlt
    simp_rw [dualOHMQ_def]
    refine (integrable_inner_of_integrable_norm_sq
      (hxj_m.sub hxN_m).aestronglyMeasurable (hFj_m.sub hFN_m).aestronglyMeasurable
      (integrable_norm_sub_sq hxj_m.aestronglyMeasurable hxN_m.aestronglyMeasurable hxj_sq hxN_sq)
      (integrable_norm_sub_sq hFj_m.aestronglyMeasurable hFN_m.aestronglyMeasurable
        hFj_sq hFN_sq)).sub
      ((integrable_norm_sub_sq hFj_m.aestronglyMeasurable hFN_m.aestronglyMeasurable
        hFj_sq hFN_sq).const_mul (α / 2))
  have hmagic_zero :
      (∫ ω, (((N : ℝ) - 1) * α ^ 2 / 4 * ‖F (x (N - 1) ω)‖ ^ 2 +
          (α / 2) * ⟪F (x (N - 1) ω), x (N - 1) ω - x₀⟫_ℝ) ∂μ) +
        ∑ j ∈ Finset.Icc 1 (N - 1),
          dualOHMLambda N j α *
            ∫ ω, dualOHMQ α (x (j - 1) ω) (x (N - 1) ω)
              (sDualOHMStepF F Fhat ω (j - 1) (x (j - 1) ω)) (F (x (N - 1) ω)) ∂μ = 0 := by
    have hpt : ∀ ω : Fin N → Fin B → Ξ,
        (((N : ℝ) - 1) * α ^ 2 / 4 * ‖F (x (N - 1) ω)‖ ^ 2 +
          (α / 2) * ⟪F (x (N - 1) ω), x (N - 1) ω - x₀⟫_ℝ) +
        ∑ j ∈ Finset.Icc 1 (N - 1),
          dualOHMLambda N j α *
            dualOHMQ α (x (j - 1) ω) (x (N - 1) ω)
              (sDualOHMStepF F Fhat ω (j - 1) (x (j - 1) ω)) (F (x (N - 1) ω)) = 0 := by
      intro ω
      have hid := dualOHMSeq_magic_identity hN α (sDualOHMStepF F Fhat ω) F x₀
      dsimp only at hid
      have hTeq : (fun k y ↦ y - α • sDualOHMStepF F Fhat ω k y) =
          sDualOHMStepT α F Fhat ω := by
        ext k y
        exact (sDualOHMStepT_eq α F Fhat ω k y).symm
      rw [hTeq] at hid
      exact hid
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (N - 1),
        dualOHMLambda N j α *
          dualOHMQ α (x (j - 1) ω) (x (N - 1) ω)
            (sDualOHMStepF F Fhat ω (j - 1) (x (j - 1) ω)) (F (x (N - 1) ω))) μ :=
      integrable_finsetSum _ fun j hj ↦ (hQ_int j hj).const_mul _
    have hint_zero : ∫ ω, ((((N : ℝ) - 1) * α ^ 2 / 4 * ‖F (x (N - 1) ω)‖ ^ 2 +
          (α / 2) * ⟪F (x (N - 1) ω), x (N - 1) ω - x₀⟫_ℝ) +
        ∑ j ∈ Finset.Icc 1 (N - 1),
          dualOHMLambda N j α *
            dualOHMQ α (x (j - 1) ω) (x (N - 1) ω)
              (sDualOHMStepF F Fhat ω (j - 1) (x (j - 1) ω)) (F (x (N - 1) ω))) ∂μ = 0 := by
      simp_rw [hpt, integral_zero]
    rw [integral_add hmain_int hsum_int,
      integral_finsetSum _ fun j hj ↦ (hQ_int j hj).const_mul _] at hint_zero
    simp_rw [integral_const_mul] at hint_zero
    exact hint_zero
  have hQ_lb : ∀ j ∈ Finset.Icc 1 (N - 1),
      -(α * σ ^ 2 / (2 * (B : ℝ)) +
          ∫ ω, ⟪e (j - 1) ω, nonexpansiveOp α F (x (N - 1) ω)⟫_ℝ ∂μ) ≤
        ∫ ω, dualOHMQ α (x (j - 1) ω) (x (N - 1) ω)
          (sDualOHMStepF F Fhat ω (j - 1) (x (j - 1) ω)) (F (x (N - 1) ω)) ∂μ := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjlt : j - 1 < N := by omega
    have hxj_m := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ hjlt
    have hxj_sq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ hjlt
    have ⟨hTj_m, hTj_sq⟩ :=
      integrable_norm_T_sDualOHM_sq (α := α) hB hL horacle hF hFhat x₀ hjlt
    have hej_m := sDualOHMError_stronglyMeasurable hB α hL horacle hF hFhat x₀ hjlt
    have hej_sq := integrable_norm_sDualOHMError_sq hB α hL horacle hF hFhat x₀ hjlt
    have hpt_decomp : ∀ ω : Fin N → Fin B → Ξ,
        ⟪nonexpansiveOp α F (x (j - 1) ω), e (j - 1) ω⟫_ℝ -
          ⟪e (j - 1) ω, nonexpansiveOp α F (x (N - 1) ω)⟫_ℝ -
          (α / 2) * ‖e (j - 1) ω‖ ^ 2 ≤
        dualOHMQ α (x (j - 1) ω) (x (N - 1) ω)
          (sDualOHMStepF F Fhat ω (j - 1) (x (j - 1) ω)) (F (x (N - 1) ω)) := by
      intro ω
      have hsplitF : sDualOHMStepF F Fhat ω (j - 1) (x (j - 1) ω) - F (x (N - 1) ω) =
          (F (x (j - 1) ω) - F (x (N - 1) ω)) + e (j - 1) ω := by
        simp only [e, sDualOHMError_def]
        abel
      have hcoc_pt : 0 ≤ ⟪x (j - 1) ω - x (N - 1) ω, F (x (j - 1) ω) - F (x (N - 1) ω)⟫_ℝ -
          (α / 2) * ‖F (x (j - 1) ω) - F (x (N - 1) ω)‖ ^ 2 := by
        have h1 := hF (x (j - 1) ω) (x (N - 1) ω)
        rw [real_inner_comm] at h1
        have hα2 : α / 2 ≤ 1 / L := by
          have : α * L ≤ 2 := (le_div_iff₀ hL).mp hα
          have hL' : L ≠ 0 := hL.ne'
          rw [div_le_div_iff₀ two_pos hL]
          linarith
        have h2 : (α / 2) * ‖F (x (j - 1) ω) - F (x (N - 1) ω)‖ ^ 2 ≤
            (1 / L) * ‖F (x (j - 1) ω) - F (x (N - 1) ω)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hα2 (sq_nonneg _)
        linarith
      rw [dualOHMQ_def, hsplitF, inner_add_right, norm_add_sq_real]
      have hT1 : ⟪nonexpansiveOp α F (x (j - 1) ω), e (j - 1) ω⟫_ℝ =
          ⟪x (j - 1) ω, e (j - 1) ω⟫_ℝ - α * ⟪F (x (j - 1) ω), e (j - 1) ω⟫_ℝ := by
        rw [nonexpansiveOp_apply, inner_sub_left, real_inner_smul_left]
      have hT2 : ⟪e (j - 1) ω, nonexpansiveOp α F (x (N - 1) ω)⟫_ℝ =
          ⟪x (N - 1) ω, e (j - 1) ω⟫_ℝ - α * ⟪F (x (N - 1) ω), e (j - 1) ω⟫_ℝ := by
        rw [real_inner_comm, nonexpansiveOp_apply, inner_sub_left, real_inner_smul_left]
      have hlin1 : ⟪x (j - 1) ω - x (N - 1) ω, e (j - 1) ω⟫_ℝ =
          ⟪x (j - 1) ω, e (j - 1) ω⟫_ℝ - ⟪x (N - 1) ω, e (j - 1) ω⟫_ℝ := inner_sub_left _ _ _
      have hlin2 : ⟪F (x (j - 1) ω) - F (x (N - 1) ω), e (j - 1) ω⟫_ℝ =
          ⟪F (x (j - 1) ω), e (j - 1) ω⟫_ℝ - ⟪F (x (N - 1) ω), e (j - 1) ω⟫_ℝ :=
        inner_sub_left _ _ _
      rw [hT1, hT2, hlin1, hlin2]
      linarith
    have hint1 : Integrable (fun ω ↦ ⟪nonexpansiveOp α F (x (j - 1) ω), e (j - 1) ω⟫_ℝ) μ :=
      integrable_inner_of_integrable_norm_sq hTj_m.aestronglyMeasurable hej_m.aestronglyMeasurable
        hTj_sq hej_sq
    have hint2 : Integrable (fun ω ↦ ⟪e (j - 1) ω, nonexpansiveOp α F (x (N - 1) ω)⟫_ℝ) μ :=
      integrable_inner_of_integrable_norm_sq hej_m.aestronglyMeasurable hTN_m.aestronglyMeasurable
        hej_sq hTN_sq
    have hint3 : Integrable (fun ω ↦ (α / 2) * ‖e (j - 1) ω‖ ^ 2) μ := hej_sq.const_mul (α / 2)
    have hint12 : Integrable (fun ω ↦
        ⟪nonexpansiveOp α F (x (j - 1) ω), e (j - 1) ω⟫_ℝ -
          ⟪e (j - 1) ω, nonexpansiveOp α F (x (N - 1) ω)⟫_ℝ) μ := hint1.sub hint2
    have hint123 : Integrable (fun ω ↦
        ⟪nonexpansiveOp α F (x (j - 1) ω), e (j - 1) ω⟫_ℝ -
          ⟪e (j - 1) ω, nonexpansiveOp α F (x (N - 1) ω)⟫_ℝ -
          (α / 2) * ‖e (j - 1) ω‖ ^ 2) μ := hint12.sub hint3
    have hmono := integral_mono hint123 (hQ_int j (Finset.mem_Icc.mpr hj)) hpt_decomp
    rw [integral_sub hint12 hint3, integral_sub hint1 hint2, integral_const_mul] at hmono
    have horth := integral_inner_nonexpansiveOp_sDualOHMError_eq_zero hB α hL horacle
      hF hFhat x₀ hjlt
    have hvar := integral_norm_sDualOHMError_sq_le hB α hL horacle hF hFhat x₀ hjlt
    have hmul : (α / 2) * ∫ ω, ‖e (j - 1) ω‖ ^ 2 ∂μ ≤ α * σ ^ 2 / (2 * (B : ℝ)) := by
      calc (α / 2) * ∫ ω, ‖e (j - 1) ω‖ ^ 2 ∂μ
          ≤ (α / 2) * (σ ^ 2 / (B : ℝ)) := mul_le_mul_of_nonneg_left hvar (by positivity)
        _ = α * σ ^ 2 / (2 * (B : ℝ)) := by ring
    change ∫ ω, ⟪nonexpansiveOp α F (x (j - 1) ω), e (j - 1) ω⟫_ℝ ∂μ = 0 at horth
    linarith
  have hsum_lb :
      -(∑ j ∈ Finset.Icc 1 (N - 1),
          dualOHMLambda N j α *
            (α * σ ^ 2 / (2 * (B : ℝ)) +
              ∫ ω, ⟪e (j - 1) ω, nonexpansiveOp α F (x (N - 1) ω)⟫_ℝ ∂μ)) ≤
        ∑ j ∈ Finset.Icc 1 (N - 1),
          dualOHMLambda N j α *
            ∫ ω, dualOHMQ α (x (j - 1) ω) (x (N - 1) ω)
              (sDualOHMStepF F Fhat ω (j - 1) (x (j - 1) ω)) (F (x (N - 1) ω)) ∂μ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjN : j < N := by
      rw [Finset.mem_Icc] at hj
      omega
    have hlam : 0 ≤ dualOHMLambda N j α := dualOHMLambda_nonneg hjN hα₀.le
    have hmul := mul_le_mul_of_nonneg_left (hQ_lb j hj) hlam
    linarith
  linarith

/-- **Lemma A.2 (Leave-one-out stability)** (`lemma:loo-stability`, `arxiv.tex`, lines 868–951):
under Assumptions 3.1 and 3.2 with $L > 0$, $0 < \alpha \le 2 / L$, and $B \ge 1$, for every
$s \in \mathrm{Fin}\,N$ with $s + 1 < N$ and every $k \in \{s + 1, \dots, N - 1\}$,
$$\mathbb{E}\left[\|x_k - x_k^{(s)}\|^2\right] \le \frac{\alpha^2 \sigma^2}{B}
  \left(1 + \frac{(N - k)(N - k - 1)}{(N - s)(N - s - 1)}\right).$$ -/
theorem sDualOHM_loo_stability {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L α σ : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα : α ≤ 2 / L) {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hcoc : IsCocoerciveInExpectation L F Fhat ν)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat)) (x₀ : E)
    (s : Fin N) (hs : s.val + 1 < N) :
    ∀ k : ℕ, s.val + 1 ≤ k → k < N →
      ∫ p, ‖sDualOHM (N := N) (B := B) α F Fhat x₀ k p.1 -
          sDualOHMLoo (N := N) (B := B) α F Fhat x₀ s k p‖ ^ 2
        ∂(sDualOHMLooMeasure N B ν) ≤
        (α ^ 2 * σ ^ 2 / (B : ℝ)) *
          (1 + ((N : ℝ) - (k : ℝ)) * ((N : ℝ) - (k : ℝ) - 1) /
            (((N : ℝ) - (s.val : ℝ)) * ((N : ℝ) - (s.val : ℝ) - 1))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos s).ne'
  have hF : IsCocoercive (1 / L) F := hcoc.isCocoercive hL horacle
  let μL := sDualOHMLooMeasure (n + 1) B ν
  let x := fun k ω ↦ sDualOHM (N := n + 1) (B := B) α F Fhat x₀ k ω
  let xL := fun k p ↦ sDualOHMLoo (N := n + 1) (B := B) α F Fhat x₀ s k p
  let T1 := fun t (p : (Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ)) ↦
    sDualOHMStepT (N := n + 1) (B := B) α F Fhat p.1 t (x t p.1)
  let T2 := fun t (p : (Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ)) ↦
    sDualOHMStepT (N := n + 1) (B := B) α F Fhat (replaceBatch s p.1 p.2) t (xL t p)
  have hTdiff_sq : ∀ t : ℕ, t < n + 1 →
      Integrable (fun p ↦ ‖T1 t p - T2 t p‖ ^ 2) μL := by
    intro t ht
    have ⟨hxm, hxsq, hfm, hfsq⟩ := sDualOHM_stronglyMeasurable_and_L2 hB α hL horacle hF
      hFhat x₀ t ht
    have hT1m_base : StronglyMeasurable
        (fun ω ↦ sDualOHMStepT (N := n + 1) (B := B) α F Fhat ω t (x t ω)) := by
      have heq : (fun ω ↦ sDualOHMStepT (N := n + 1) (B := B) α F Fhat ω t (x t ω)) =
          fun ω ↦ x t ω - α • sDualOHMStepF F Fhat ω t (x t ω) := by
        ext ω
        exact sDualOHMStepT_eq α F Fhat ω t _
      rw [heq]
      exact hxm.sub (hfm.const_smul α)
    have hT1sq_base : Integrable
        (fun ω ↦ ‖sDualOHMStepT (N := n + 1) (B := B) α F Fhat ω t (x t ω)‖ ^ 2)
        (sDualOHMMeasure (n + 1) B ν) := by
      have heq : (fun ω ↦ ‖sDualOHMStepT (N := n + 1) (B := B) α F Fhat ω t (x t ω)‖ ^ 2) =
          fun ω ↦ ‖x t ω - α • sDualOHMStepF F Fhat ω t (x t ω)‖ ^ 2 := by
        ext ω
        rw [sDualOHMStepT_eq]
      rw [heq]
      refine integrable_norm_sub_sq hxm.aestronglyMeasurable
        (hfm.const_smul α).aestronglyMeasurable hxsq ?_
      have hsm :
          (fun ω : Fin (n + 1) → Fin B → Ξ ↦ ‖α • sDualOHMStepF F Fhat ω t (x t ω)‖ ^ 2) =
          fun ω ↦ α ^ 2 * ‖sDualOHMStepF F Fhat ω t (x t ω)‖ ^ 2 := by
        ext ω
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hsm]
      exact hfsq.const_mul (α ^ 2)
    have ⟨_, _, hT2m, hT2sq⟩ := sDualOHMLoo_stronglyMeasurable_and_L2 hB α hL horacle hF
      hFhat x₀ s ht
    exact integrable_norm_sub_sq (hT1m_base.comp_measurable measurable_fst).aestronglyMeasurable
      hT2m.aestronglyMeasurable (hT1sq_base.comp_fst (miniBatchMeasure B ν)) hT2sq
  have hxdiff_sq : ∀ t : ℕ, t < n + 1 →
      Integrable (fun p ↦ ‖x t p.1 - xL t p‖ ^ 2) μL := by
    intro t ht
    have hxm := sDualOHM_stronglyMeasurable hB α hL horacle hF hFhat x₀ ht
    have hxsq := integrable_norm_sDualOHM_sq hB α hL horacle hF hFhat x₀ ht
    have hLm := sDualOHMLoo_stronglyMeasurable hB α hL horacle hF hFhat x₀ s ht
    have hLsq := integrable_norm_sDualOHMLoo_sq hB α hL horacle hF hFhat x₀ s ht
    exact integrable_norm_sub_sq (hxm.comp_measurable measurable_fst).aestronglyMeasurable
      hLm.aestronglyMeasurable (hxsq.comp_fst (miniBatchMeasure B ν)) hLsq
  have hstep_jensen : ∀ k : ℕ, s.val + 1 ≤ k → k < n + 1 →
      ∫ p, ‖x k p.1 - xL k p‖ ^ 2 ∂μL ≤
        dualOHMWeight (n + 1) k s.val * (∫ p, ‖T1 s.val p - T2 s.val p‖ ^ 2 ∂μL) +
          ∑ t ∈ Finset.Ico (s.val + 1) k,
            dualOHMWeight (n + 1) k t * (∫ p, ‖T1 t p - T2 t p‖ ^ 2 ∂μL) := by
    intro k hk1 hkN
    have hpt : ∀ p : (Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ),
        ‖x k p.1 - xL k p‖ ^ 2 ≤
          ∑ t ∈ Finset.Ico s.val k, dualOHMWeight (n + 1) k t * ‖T1 t p - T2 t p‖ ^ 2 := by
      intro p
      have hx1 := dualOHMSeq_eq_convex_comb (sDualOHMStepT α F Fhat p.1) x₀ (by omega) hkN
      have hx2 := dualOHMSeq_eq_convex_comb (sDualOHMStepT α F Fhat (replaceBatch s p.1 p.2))
        x₀ (by omega) hkN
      have hsub : x k p.1 - xL k p =
          ∑ t ∈ Finset.range k, dualOHMWeight (n + 1) k t • (T1 t p - T2 t p) := by
        change dualOHMSeq (n + 1) (sDualOHMStepT α F Fhat p.1) x₀ k -
            dualOHMSeq (n + 1) (sDualOHMStepT α F Fhat (replaceBatch s p.1 p.2)) x₀ k = _
        rw [hx1, hx2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ (smul_sub _ _ _).symm
      have hj := norm_sum_smul_sq_le (Finset.range k)
        (fun t ht ↦ dualOHMWeight_nonneg hkN (Finset.mem_range.mp ht))
        (sum_dualOHMWeight_le_one (by omega) hkN) (fun t ↦ T1 t p - T2 t p)
      rw [← hsub] at hj
      have hzero_lt : ∀ t ∈ Finset.range s.val,
          dualOHMWeight (n + 1) k t * ‖T1 t p - T2 t p‖ ^ 2 = 0 := by
        intro t ht
        rw [Finset.mem_range] at ht
        have hx_eq : xL t p = x t p.1 := sDualOHMLoo_eq_of_le α F Fhat x₀ s ht.le p
        have hT_eq : T1 t p = T2 t p := by
          dsimp only [T1, T2]
          rw [hx_eq]
          have htN : t < n + 1 := by omega
          have hne : (⟨t, htN⟩ : Fin (n + 1)) ≠ s := Fin.ne_of_val_ne (by dsimp; omega)
          rw [sDualOHMStepT_of_lt _ _ _ _ htN, sDualOHMStepT_of_lt _ _ _ _ htN,
            replaceBatch_apply_ne s p.1 p.2 hne]
        rw [hT_eq, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      have hsplit : Finset.range k = Finset.range s.val ∪ Finset.Ico s.val k := by
        ext t
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range s.val) (Finset.Ico s.val k) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_range] at ht1
        rw [Finset.mem_Ico] at ht2
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero hzero_lt, zero_add] at hj
      exact hj
    have hint_rhs : Integrable (fun p ↦ ∑ t ∈ Finset.Ico s.val k,
        dualOHMWeight (n + 1) k t * ‖T1 t p - T2 t p‖ ^ 2) μL :=
      integrable_finsetSum _ fun t ht ↦
        (hTdiff_sq t (by rw [Finset.mem_Ico] at ht; omega)).const_mul _
    have hmono := integral_mono (hxdiff_sq k hkN) hint_rhs hpt
    rw [integral_finsetSum _ fun t ht ↦
      (hTdiff_sq t (by rw [Finset.mem_Ico] at ht; omega)).const_mul _] at hmono
    simp_rw [integral_const_mul] at hmono
    have hcons : Finset.Ico s.val k = insert s.val (Finset.Ico (s.val + 1) k) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hcons, Finset.sum_insert (by simp)] at hmono
    exact hmono
  have hbase_bound :
      ∫ p, ‖T1 s.val p - T2 s.val p‖ ^ 2 ∂μL ≤ 2 * (α ^ 2 * σ ^ 2 / (B : ℝ)) := by
    have hint_s := hTdiff_sq s.val s.isLt
    change ∫ p, ‖T1 s.val p - T2 s.val p‖ ^ 2 ∂(sDualOHMLooMeasure (n + 1) B ν) ≤ _
    rw [integral_sDualOHMLoo_split ν s hint_s]
    have hnonempty : Nonempty (Fin B → Ξ) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact IsProbabilityMeasure.ne_zero (miniBatchMeasure B ν) (Measure.eq_zero_of_isEmpty _)
    obtain ⟨b₀⟩ := hnonempty
    have hpt : ∀ ω_rest : Fin n → Fin B → Ξ,
        ∫ q : (Fin B → Ξ) × (Fin B → Ξ),
            ‖T1 s.val (s.insertNth q.1 ω_rest, q.2) - T2 s.val (s.insertNth q.1 ω_rest, q.2)‖ ^ 2
            ∂((miniBatchMeasure B ν).prod (miniBatchMeasure B ν)) ≤
          2 * (α ^ 2 * σ ^ 2 / (B : ℝ)) := by
      intro ω_rest
      let z : E := x s.val (s.insertNth b₀ ω_rest)
      have heq : ∀ q : (Fin B → Ξ) × (Fin B → Ξ),
          T1 s.val (s.insertNth q.1 ω_rest, q.2) - T2 s.val (s.insertNth q.1 ω_rest, q.2) =
            miniBatchT α Fhat z q.1 - miniBatchT α Fhat z q.2 := by
        intro q
        have hxz : x s.val (s.insertNth q.1 ω_rest) = z :=
          sDualOHM_insertNth_indep α F Fhat x₀ s le_rfl ω_rest q.1 b₀
        have hxLz : xL s.val (s.insertNth q.1 ω_rest, q.2) = z := by
          have h1 : xL s.val (s.insertNth q.1 ω_rest, q.2) = x s.val (s.insertNth q.1 ω_rest) :=
            sDualOHMLoo_eq_of_le α F Fhat x₀ s le_rfl (s.insertNth q.1 ω_rest, q.2)
          rw [h1, hxz]
        dsimp only [T1, T2]
        rw [hxz, hxLz, sDualOHMStepT_of_lt _ _ _ _ s.isLt, sDualOHMStepT_of_lt _ _ _ _ s.isLt]
        exact congrArg₂ (fun b1 b2 ↦ miniBatchT α Fhat z b1 - miniBatchT α Fhat z b2)
          (Fin.insertNth_apply_same (α := fun _ ↦ Fin B → Ξ) s q.1 ω_rest)
          (replaceBatch_apply_same s _ q.2)
      simp_rw [heq]
      exact integral_norm_independent_copy_diff_sq_le hB horacle α z
    have hint_outer : Integrable
        (fun ω_rest : Fin n → Fin B → Ξ ↦
          ∫ q : (Fin B → Ξ) × (Fin B → Ξ),
            ‖T1 s.val (s.insertNth q.1 ω_rest, q.2) - T2 s.val (s.insertNth q.1 ω_rest, q.2)‖ ^ 2
            ∂((miniBatchMeasure B ν).prod (miniBatchMeasure B ν)))
        (sDualOHMMeasure n B ν) := by
      let μB := miniBatchMeasure B ν
      let e1 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin B → Ξ) s).symm
      let eProd := e1.prodCongr (MeasurableEquiv.refl (Fin B → Ξ))
      let assocEquiv :=
        ((MeasurableEquiv.prodComm (α := Fin B → Ξ) (β := Fin n → Fin B → Ξ)).prodCongr
          (MeasurableEquiv.refl (Fin B → Ξ))).trans (MeasurableEquiv.prodAssoc)
      have hmp : MeasurePreserving e1 (μB.prod (sDualOHMMeasure n B ν))
          (sDualOHMMeasure (n + 1) B ν) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μB) s).symm
      have hmp_prod := hmp.prod (MeasurePreserving.id μB)
      have hmp_assoc : MeasurePreserving assocEquiv
          ((μB.prod (sDualOHMMeasure n B ν)).prod μB)
          ((sDualOHMMeasure n B ν).prod (μB.prod μB)) :=
        (MeasureTheory.measurePreserving_prodAssoc _ _ _).comp
          (Measure.measurePreserving_swap.prod (MeasurePreserving.id μB))
      have htr := (hmp_prod.integrable_comp_emb eProd.measurableEmbedding).mpr hint_s
      have hre := (hmp_assoc.symm.integrable_comp_emb assocEquiv.symm.measurableEmbedding).mpr htr
      exact hre.integral_prod_left
    have hmono := integral_mono hint_outer (integrable_const _) hpt
    simpa [probReal_univ] using hmono
  have hcontract_gt : ∀ t : ℕ, s.val < t → t < n + 1 →
      ∫ p, ‖T1 t p - T2 t p‖ ^ 2 ∂μL ≤ ∫ p, ‖x t p.1 - xL t p‖ ^ 2 ∂μL := by
    intro t hst htN
    let tidx : Fin (n + 1) := ⟨t, htN⟩
    have hint_t := hTdiff_sq t htN
    have hint_x := hxdiff_sq t htN
    change ∫ p, ‖T1 t p - T2 t p‖ ^ 2 ∂(sDualOHMLooMeasure (n + 1) B ν) ≤
      ∫ p, ‖x t p.1 - xL t p‖ ^ 2 ∂(sDualOHMLooMeasure (n + 1) B ν)
    rw [integral_sDualOHMLoo_split_coord ν tidx hint_t,
      integral_sDualOHMLoo_split_coord ν tidx hint_x]
    have hnonempty : Nonempty (Fin B → Ξ) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact IsProbabilityMeasure.ne_zero (miniBatchMeasure B ν) (Measure.eq_zero_of_isEmpty _)
    obtain ⟨b₀⟩ := hnonempty
    have hinner : ∀ (b' : Fin B → Ξ) (ω_rest : Fin n → Fin B → Ξ),
        ∫ b : Fin B → Ξ, ‖T1 t (tidx.insertNth b ω_rest, b') -
            T2 t (tidx.insertNth b ω_rest, b')‖ ^ 2 ∂(miniBatchMeasure B ν) ≤
          ∫ b : Fin B → Ξ, ‖x t (tidx.insertNth b ω_rest) -
            xL t (tidx.insertNth b ω_rest, b')‖ ^ 2 ∂(miniBatchMeasure B ν) := by
      intro b' ω_rest
      let u : E := x t (tidx.insertNth b₀ ω_rest)
      let v : E := xL t (tidx.insertNth b₀ ω_rest, b')
      have hu : ∀ b, x t (tidx.insertNth b ω_rest) = u := fun b ↦
        sDualOHM_insertNth_indep α F Fhat x₀ tidx le_rfl ω_rest b b₀
      have hv : ∀ b, xL t (tidx.insertNth b ω_rest, b') = v := fun b ↦
        sDualOHMLoo_insertNth_indep_ge α F Fhat x₀ s tidx le_rfl ω_rest b' b b₀
      have hne : (⟨t, htN⟩ : Fin (n + 1)) ≠ s := Fin.ne_of_val_ne (by dsimp; omega)
      have hlhs : ∀ b : Fin B → Ξ,
          T1 t (tidx.insertNth b ω_rest, b') - T2 t (tidx.insertNth b ω_rest, b') =
            miniBatchT α Fhat u b - miniBatchT α Fhat v b := by
        intro b
        dsimp only [T1, T2]
        rw [hu b, hv b, sDualOHMStepT_of_lt _ _ _ _ htN, sDualOHMStepT_of_lt _ _ _ _ htN,
          replaceBatch_apply_ne s _ b' hne]
        exact congrArg (fun b1 ↦ miniBatchT α Fhat u b1 - miniBatchT α Fhat v b1)
          (Fin.insertNth_apply_same (α := fun _ ↦ Fin B → Ξ) tidx b ω_rest)
      simp_rw [hlhs, hu, hv, integral_const, probReal_univ, one_smul]
      exact integral_norm_miniBatchT_sub_sq_le_sq_norm hB hL hα₀.le hα horacle hcoc u v
    have hsplit_int : ∀ {φ : (Fin (n + 1) → Fin B → Ξ) × (Fin B → Ξ) → ℝ},
        Integrable φ (sDualOHMLooMeasure (n + 1) B ν) →
        (∀ᵐ b' ∂(miniBatchMeasure B ν),
          Integrable (fun ω_rest : Fin n → Fin B → Ξ ↦
            ∫ b : Fin B → Ξ, φ (tidx.insertNth b ω_rest, b') ∂(miniBatchMeasure B ν))
            (sDualOHMMeasure n B ν)) ∧
        Integrable (fun b' : Fin B → Ξ ↦
          ∫ ω_rest : Fin n → Fin B → Ξ,
            ∫ b : Fin B → Ξ, φ (tidx.insertNth b ω_rest, b') ∂(miniBatchMeasure B ν)
            ∂(sDualOHMMeasure n B ν)) (miniBatchMeasure B ν) := by
      intro φ hφ
      rw [sDualOHMLooMeasure_def] at hφ
      have h1 : ∀ᵐ b' ∂(miniBatchMeasure B ν),
          Integrable (fun ω ↦ φ (ω, b')) (sDualOHMMeasure (n + 1) B ν) := hφ.prod_left_ae
      have h2 : ∀ᵐ b' ∂(miniBatchMeasure B ν),
          Integrable (fun ω_rest : Fin n → Fin B → Ξ ↦
            ∫ b : Fin B → Ξ, φ (tidx.insertNth b ω_rest, b') ∂(miniBatchMeasure B ν))
            (sDualOHMMeasure n B ν) := by
        refine h1.mono fun b' hb' ↦ ?_
        let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Fin B → Ξ) tidx).symm
        have hmp := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) ↦ miniBatchMeasure B ν) tidx).symm
        have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hb'
        exact hcomp.integral_prod_right
      have h3 : Integrable (fun b' : Fin B → Ξ ↦
          ∫ ω_rest : Fin n → Fin B → Ξ,
            ∫ b : Fin B → Ξ, φ (tidx.insertNth b ω_rest, b') ∂(miniBatchMeasure B ν)
            ∂(sDualOHMMeasure n B ν)) (miniBatchMeasure B ν) := by
        refine hφ.integral_prod_right.congr ?_
        exact h1.mono fun b' hb' ↦ integral_sDualOHMMeasure_split_coord ν tidx hb'
      exact ⟨h2, h3⟩
    have ⟨ht_ae, ht_int⟩ := hsplit_int hint_t
    have ⟨hx_ae, hx_int⟩ := hsplit_int hint_x
    refine integral_mono_ae ht_int hx_int ?_
    filter_upwards [ht_ae, hx_ae] with b' htb' hxb'
    exact integral_mono htb' hxb' fun ω_rest ↦ hinner b' ω_rest
  intro k hk1 hkN
  induction k using Nat.strong_induction_on with
  | ind l ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hlt
    · have hrec := hstep_jensen (s.val + 1) le_rfl hkN
      have hempty : Finset.Ico (s.val + 1) (s.val + 1) = ∅ := Finset.Ico_self _
      rw [hempty, Finset.sum_empty, add_zero] at hrec
      have hw_nn : 0 ≤ dualOHMWeight (n + 1) (s.val + 1) s.val :=
        dualOHMWeight_nonneg hkN (Nat.lt_succ_self _)
      calc ∫ p, ‖x (s.val + 1) p.1 - xL (s.val + 1) p‖ ^ 2 ∂μL
          ≤ dualOHMWeight (n + 1) (s.val + 1) s.val *
              ∫ p, ‖T1 s.val p - T2 s.val p‖ ^ 2 ∂μL := hrec
        _ ≤ dualOHMWeight (n + 1) (s.val + 1) s.val * (2 * (α ^ 2 * σ ^ 2 / (B : ℝ))) :=
              mul_le_mul_of_nonneg_left hbase_bound hw_nn
        _ = (α ^ 2 * σ ^ 2 / (B : ℝ)) *
              (1 + (((n + 1 : ℕ) : ℝ) - ((s.val + 1 : ℕ) : ℝ)) *
                (((n + 1 : ℕ) : ℝ) - ((s.val + 1 : ℕ) : ℝ) - 1) /
                ((((n + 1 : ℕ) : ℝ) - (s.val : ℝ)) * (((n + 1 : ℕ) : ℝ) - (s.val : ℝ) - 1))) :=
              loo_weight_base_eq hs (α ^ 2 * σ ^ 2 / (B : ℝ))
    · have hsl : s.val + 2 ≤ l := by omega
      have hrec := hstep_jensen l (by omega) hkN
      have hw_s : 0 ≤ dualOHMWeight (n + 1) l s.val := dualOHMWeight_nonneg hkN (by omega)
      have h1 : dualOHMWeight (n + 1) l s.val * ∫ p, ‖T1 s.val p - T2 s.val p‖ ^ 2 ∂μL ≤
          2 * dualOHMWeight (n + 1) l s.val * (α ^ 2 * σ ^ 2 / (B : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hbase_bound hw_s
        linarith
      have h2 : ∑ t ∈ Finset.Ico (s.val + 1) l,
            dualOHMWeight (n + 1) l t * ∫ p, ‖T1 t p - T2 t p‖ ^ 2 ∂μL ≤
          ∑ t ∈ Finset.Ico (s.val + 1) l,
            dualOHMWeight (n + 1) l t *
              ((α ^ 2 * σ ^ 2 / (B : ℝ)) *
                (1 + (((n + 1 : ℕ) : ℝ) - (t : ℝ)) * (((n + 1 : ℕ) : ℝ) - (t : ℝ) - 1) /
                  ((((n + 1 : ℕ) : ℝ) - (s.val : ℝ)) *
                    (((n + 1 : ℕ) : ℝ) - (s.val : ℝ) - 1)))) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht
        have hwt : 0 ≤ dualOHMWeight (n + 1) l t := dualOHMWeight_nonneg hkN ht.2
        refine mul_le_mul_of_nonneg_left ?_ hwt
        exact (hcontract_gt t (by omega) (by omega)).trans (ih t ht.2 ht.1 (by omega))
      calc ∫ p, ‖x l p.1 - xL l p‖ ^ 2 ∂μL
          ≤ 2 * dualOHMWeight (n + 1) l s.val * (α ^ 2 * σ ^ 2 / (B : ℝ)) +
            ∑ t ∈ Finset.Ico (s.val + 1) l,
              dualOHMWeight (n + 1) l t *
                ((α ^ 2 * σ ^ 2 / (B : ℝ)) *
                  (1 + (((n + 1 : ℕ) : ℝ) - (t : ℝ)) * (((n + 1 : ℕ) : ℝ) - (t : ℝ) - 1) /
                    ((((n + 1 : ℕ) : ℝ) - (s.val : ℝ)) * (((n + 1 : ℕ) : ℝ) - (s.val : ℝ) - 1)))) :=
              by linarith
        _ = (α ^ 2 * σ ^ 2 / (B : ℝ)) *
              (1 + (((n + 1 : ℕ) : ℝ) - (l : ℝ)) * (((n + 1 : ℕ) : ℝ) - (l : ℝ) - 1) /
                ((((n + 1 : ℕ) : ℝ) - (s.val : ℝ)) * (((n + 1 : ℕ) : ℝ) - (s.val : ℝ) - 1))) :=
              loo_weight_recursion_step hsl hkN (α ^ 2 * σ ^ 2 / (B : ℝ))

/-- **Lemma A.2 (terminal specialization)** (`eq:loo-stability-terminal`, `arxiv.tex`,
lines 881–887): for $s \in \{0, \dots, N - 2\}$,
$\mathbb{E}[\|x_{N-1} - x_{N-1}^{(s)}\|^2] \le \frac{\alpha^2 \sigma^2}{B}$. -/
theorem sDualOHM_loo_stability_terminal {N B : ℕ} (hB : 0 < B)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {L α σ : ℝ} (hL : 0 < L)
    (hα₀ : 0 < α) (hα : α ≤ 2 / L) {F : E → E} {Fhat : E → Ξ → E}
    (horacle : IsStochasticOracle F Fhat ν σ)
    (hcoc : IsCocoerciveInExpectation L F Fhat ν)
    (hFhat : StronglyMeasurable (Function.uncurry Fhat)) (x₀ : E)
    (s : Fin N) (hs : s.val + 1 < N) :
    ∫ p, ‖sDualOHM (N := N) (B := B) α F Fhat x₀ (N - 1) p.1 -
        sDualOHMLoo (N := N) (B := B) α F Fhat x₀ s (N - 1) p‖ ^ 2
      ∂(sDualOHMLooMeasure N B ν) ≤ α ^ 2 * σ ^ 2 / (B : ℝ) := by
  have h := sDualOHM_loo_stability hB hL hα₀ hα horacle hcoc hFhat x₀ s hs (N - 1)
    (by omega) (by omega)
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hcast] at h
  have hzero : ((N : ℝ) - ((N : ℝ) - 1) - 1) = 0 := by ring
  rw [hzero, mul_zero, zero_div, add_zero, mul_one] at h
  exact h

end LeaveOneOutStability

end Papers.arxiv_2608_12043
