module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_14731.Trajectories

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Ghost-Iterate One-Step Recursions and Mini-batch / Homogeneous Baselines

This module formalizes the ghost-iterate one-step descent recursions (Lemmas 1 and 2) and the
baseline convergence rates for Large Mini-batch SGD and homogeneous
Local SGD (Appendix B.4 Lemma) from `arXiv:2607.14731v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_14731.InProblemClassAt.seqA_succ_le_sharp`,
  `Papers.arxiv_2607_14731.InProblemClassAt.lemma7_woodworth`,
  `Papers.arxiv_2607_14731.InProblemClassAt.avg_iterate_recursion`: canonical ghost-iterate
  one-step recursions isolating consensus error (Lemmas 2 and 1).
* `Papers.arxiv_2607_14731.minibatchStepsize`,
  `Papers.arxiv_2607_14731.InProblemClassAt.minibatchSGD_rate`,
  `Papers.arxiv_2607_14731.InProblemClass.minibatchSGD_rate`: baseline convergence rate for Large
  Mini-batch SGD.
* `Papers.arxiv_2607_14731.homogeneousStepsize`,
  `Papers.arxiv_2607_14731.InHomogeneousClassAt.localSGD_single_machine_rate`,
  `Papers.arxiv_2607_14731.InHomogeneousClass.localSGD_single_machine_rate`: Appendix B.4
  homogeneous Local SGD baseline rate matching single-machine SGD.

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):
* Section 2.1 (`\label{eq:mbsgd_rate}`, lines 328–332): `minibatchStepsize`,
  `InProblemClassAt.minibatchSGD_rate`.
* Section 3.1 (`\label{lem:avg-recursion}`, lines 685–694):
  `InProblemClassAt.avg_iterate_recursion`.
* Appendix B.1 & B.4 (`\label{lem:lemma7_woodworth}`, lines 1099–1107, 1241–1246):
  `InProblemClassAt.lemma7_woodworth`, `InHomogeneousClassAt.localSGD_single_machine_rate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2607_14731

/-! ### 1. Boundary Helpers and Ghost-Iterate One-Step Recursions (Lemmas 1 and 2) -/

section GhostRecursion

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- With zero step-size `η = 0`, `localSGD` remains identically `0`. -/
@[simp]
theorem localSGD_zero_stepsize (P : ProblemInstance M d 𝒵) (K : ℕ) :
    ∀ (t : ℕ) (ω : SampleHist M 𝒵 t) (m : Fin M), localSGD P K 0 t ω m = 0
  | 0, ω, m => localSGD_zero P K 0 ω m
  | t + 1, ω', m => by
    have htent : tentativeLocalSGD P K 0 t (histInit ω') (histLast ω') = fun _ ↦ 0 := by
      ext n i
      simp [tentativeLocalSGD_def, localSGD_zero_stepsize P K t]
    by_cases hmod : (t + 1) % K = 0
    · rw [localSGD_succ_of_mod_eq_zero P 0 hmod, htent, finAvgVec_zero]
    · rw [localSGD_succ_of_mod_ne_zero P 0 hmod, htent]

/-- With zero step-size `η = 0`, `ghostIter` remains identically `0`. -/
@[simp]
theorem ghostIter_zero_stepsize (P : ProblemInstance M d 𝒵) (K t : ℕ) (ω : SampleHist M 𝒵 t) :
    ghostIter P K 0 t ω = 0 := by
  simp [ghostIter_def, finAvgVec_def, localSGD_zero_stepsize]

/-- With zero step-size `η = 0`, `localSGDOutput` equals `0`. -/
@[simp]
theorem localSGDOutput_zero_stepsize (P : ProblemInstance M d 𝒵) (K R : ℕ)
    (ω : SampleHist M 𝒵 (K * R)) :
    localSGDOutput P K R 0 ω = 0 := by
  simp [localSGDOutput_def]

namespace InProblemClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- When `H = 0`, `P.globalObj` is constant and equal to `P.globalObj xStar` everywhere. -/
theorem globalObj_eq_xStar_of_H_eq_zero (h : InProblemClassAt P H B σ xStar) (hH0 : H = 0)
    (x : EuclideanSpace ℝ (Fin d)) : P.globalObj x = P.globalObj xStar := by
  have : Nonempty (Fin M) := h.nonempty_finM
  have hle : P.globalObj x - P.globalObj xStar ≤ 0 := by
    have hm : ∀ m : Fin M, P.F m x - P.F m xStar ≤ ⟪P.gradF m xStar, x - xStar⟫ := fun m ↦ by
      have hb := h.bregmanDiv_le m xStar x
      rw [ProblemInstance.bregmanDiv_def, hH0, zero_div, zero_mul] at hb
      linarith
    have havg := finAvg_mono hm
    rw [finAvg_sub, ← ProblemInstance.globalObj_def, ← ProblemInstance.globalObj_def,
      ← inner_finAvgVec_left, ← ProblemInstance.globalGrad_def, h.globalGrad_xStar,
      inner_zero_left] at havg
    exact havg
  linarith [h.sub_globalObj_xStar_nonneg x]

/-- Pointwise smoothness-convexity bound on the client-averaged population gradient at any tuple
`x : Fin M → EuclideanSpace ℝ (Fin d)`:
`‖finAvgVec (fun m ↦ P.gradF m (x m))‖ ^ 2 ≤ 2 * H * (F(xbar) - F(xStar)) + H ^ 2 * Ξ(x)`. -/
private theorem norm_finAvgVec_gradF_sq_le (h : InProblemClassAt P H B σ xStar)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    ‖finAvgVec (fun m : Fin M ↦ P.gradF m (x m))‖ ^ 2 ≤
      2 * H * (P.globalObj (finAvgVec x) - P.globalObj xStar) +
        H ^ 2 * finAvg (fun m : Fin M ↦ ‖x m - finAvgVec x‖ ^ 2) := by
  have : Nonempty (Fin M) := h.nonempty_finM
  let xbar := finAvgVec x
  let gbar := finAvgVec (fun m : Fin M ↦ P.gradF m (x m))
  rcases eq_or_lt_of_le h.H_nonneg with hH0 | hH_pos
  · have hgbar0 : gbar = 0 := by
      have hconst : (fun m : Fin M ↦ P.gradF m (x m)) = fun m ↦ P.gradF m xStar := by
        ext m i
        have hlip := (h.hasLipschitzGrad m).lipschitz (x m) xStar
        rw [← hH0, zero_mul] at hlip
        have heq : P.gradF m (x m) = P.gradF m xStar :=
          sub_eq_zero.mp (norm_le_zero_iff.mp hlip)
        rw [heq]
      dsimp only [gbar]
      rw [hconst, ← ProblemInstance.globalGrad_def, h.globalGrad_xStar]
    rw [show finAvgVec (fun m : Fin M ↦ P.gradF m (x m)) = 0 from hgbar0, ← hH0]
    simp
  · let u := xbar - H⁻¹ • gbar
    have hm_bound : ∀ m : Fin M,
        P.F m u - P.F m xbar ≤
          ⟪P.gradF m (x m), u - xbar⟫ + (H / 2) * ‖x m - u‖ ^ 2 := fun m ↦ by
      have h1 := h.bregmanDiv_nonneg m (x m) xbar
      have h2 := h.bregmanDiv_le m (x m) u
      rw [ProblemInstance.bregmanDiv_def] at h1 h2
      have hinn : ⟪P.gradF m (x m), u - x m⟫ - ⟪P.gradF m (x m), xbar - x m⟫ =
          ⟪P.gradF m (x m), u - xbar⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      linarith
    have havg := finAvg_mono hm_bound
    rw [finAvg_sub, ← ProblemInstance.globalObj_def, ← ProblemInstance.globalObj_def,
      finAvg_add, ← inner_finAvgVec_left, finAvg_const_mul,
      finAvg_norm_sub_sq_eq x u] at havg
    have hu_sub : u - xbar = -(H⁻¹ • gbar) := by simp [u]
    have hxbar_sub : xbar - u = H⁻¹ • gbar := by simp [u]
    rw [hu_sub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hxbar_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.H_nonneg), mul_pow] at havg
    have hopt : P.globalObj xStar - P.globalObj xbar ≤ P.globalObj u - P.globalObj xbar := by
      linarith [h.globalObj_xStar_le u]
    have hcomb := hopt.trans havg
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * H)
    have hsimp : (2 * H) * (-(H⁻¹ * ‖gbar‖ ^ 2) +
        H / 2 * (finAvg (fun a ↦ ‖x a - xbar‖ ^ 2) + (H⁻¹) ^ 2 * ‖gbar‖ ^ 2)) =
        -‖gbar‖ ^ 2 + H ^ 2 * finAvg (fun a ↦ ‖x a - xbar‖ ^ 2) := by
      field_simp [hH_pos.ne']; ring
    linarith

/-- Pointwise inner-product lower bound `F(xbar) - F(xStar) ≤ ⟪gbar, xbar - xStar⟫ + (H / 2) * Ξ`.
-/
private theorem sub_globalObj_le_inner_finAvgVec_gradF (h : InProblemClassAt P H B σ xStar)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    P.globalObj (finAvgVec x) - P.globalObj xStar ≤
      ⟪finAvgVec (fun m : Fin M ↦ P.gradF m (x m)), finAvgVec x - xStar⟫ +
        (H / 2) * finAvg (fun m : Fin M ↦ ‖x m - finAvgVec x‖ ^ 2) := by
  let xbar := finAvgVec x
  have hm : ∀ m : Fin M, P.F m xbar - P.F m xStar ≤
      ⟪P.gradF m (x m), xbar - xStar⟫ + (H / 2) * ‖x m - xbar‖ ^ 2 := fun m ↦ by
    have h1 := h.bregmanDiv_nonneg m (x m) xStar
    have h2 := h.bregmanDiv_le m (x m) xbar
    rw [ProblemInstance.bregmanDiv_def] at h1 h2
    have hinn : ⟪P.gradF m (x m), xbar - x m⟫ - ⟪P.gradF m (x m), xStar - x m⟫ =
        ⟪P.gradF m (x m), xbar - xStar⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  have havg := finAvg_mono hm
  rwa [finAvg_sub, ← ProblemInstance.globalObj_def, ← ProblemInstance.globalObj_def,
    finAvg_add, ← inner_finAvgVec_left, finAvg_const_mul] at havg

/-- Sharp one-step ghost-iterate recursion valid for all `0 ≤ η`:
`A(t + 1) ≤ A(t) - η * (2 - 2 * η * H) * D(t) + η * H * (1 + η * H) * C(t) + η ^ 2 * σ ^ 2 / M`. -/
theorem seqA_succ_le_sharp (h : InProblemClassAt P H B σ xStar) (K : ℕ) {η : ℝ} (hη0 : 0 ≤ η)
    (t : ℕ) :
    seqA P K η xStar (t + 1) ≤
      seqA P K η xStar t - η * (2 - 2 * η * H) * seqD P K η xStar t +
        η * H * (1 + η * H) * seqC P K η t + η ^ 2 * σ ^ 2 / M := by
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  have htower := h.integral_histLaw_succ (h.integrable_norm_ghostIter_sub_sq K η (t + 1) xStar)
  rw [seqA_def, htower.2]
  let maj : SampleHist M 𝒵 t → ℝ := fun ω ↦
    (‖ghostIter P K η t ω - xStar‖ ^ 2 -
      η * (2 - 2 * η * H) * (P.globalObj (ghostIter P K η t ω) - P.globalObj xStar) +
      η * H * (1 + η * H) * seqXi P K η t ω) + η ^ 2 * σ ^ 2 / M
  have hxi_int : Integrable (seqXi P K η t) (P.histLaw t) := by
    have hfun : seqXi P K η t =
        fun ω ↦ finAvg (fun m : Fin M ↦ ‖localSGD P K η t ω m - ghostIter P K η t ω‖ ^ 2) :=
      funext (seqXi_def P K η t)
    rw [hfun]
    simp_rw [finAvg_def]
    exact (integrable_finsetSum Finset.univ fun m _ ↦
      h.integrable_norm_consensus_sq K η t m).const_mul _
  have hmaj_int : Integrable maj (P.histLaw t) :=
    ((((h.integrable_norm_ghostIter_sub_sq K η t xStar).sub
      ((h.integrable_globalObj_ghostIter_sub K η t).const_mul _)).add
      (hxi_int.const_mul _))).add (integrable_const _)
  have hpt : ∀ ω : SampleHist M 𝒵 t,
      ∫ z, ‖ghostIter P K η (t + 1) (histSnoc ω z) - xStar‖ ^ 2 ∂P.stepLaw ≤ maj ω := fun ω ↦ by
    let x := localSGD P K η t ω
    let xbar := ghostIter P K η t ω
    let gbar := finAvgVec (fun m : Fin M ↦ P.gradF m (x m))
    have hstep_eq : (fun z ↦ ‖ghostIter P K η (t + 1) (histSnoc ω z) - xStar‖ ^ 2) =
        fun z ↦ ‖(xbar - xStar) - η • finAvgVec (fun m ↦ P.gradLoss (x m) (z m))‖ ^ 2 := by
      ext z
      rw [ghostIter_histSnoc P K η h.M_pos ω z]
      congr 2; abel
    rw [hstep_eq]
    have hcond := h.integral_norm_sub_finAvgVec_gradLoss_sq_le (xbar - xStar) x η
    have hexp : ‖(xbar - xStar) - η • gbar‖ ^ 2 =
        ‖xbar - xStar‖ ^ 2 - 2 * η * ⟪gbar, xbar - xStar⟫ + η ^ 2 * ‖gbar‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη0, mul_pow,
        real_inner_smul_right, real_inner_comm (xbar - xStar) gbar]
      ring
    have hinn := h.sub_globalObj_le_inner_finAvgVec_gradF x
    have hgnorm := h.norm_finAvgVec_gradF_sq_le x
    dsimp only [maj]
    rw [seqXi_def]
    have h1 : 2 * η * (P.globalObj xbar - P.globalObj xStar) ≤
        2 * η * ⟪gbar, xbar - xStar⟫ +
          η * H * finAvg (fun m : Fin M ↦ ‖x m - xbar‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hinn (by positivity : 0 ≤ 2 * η)
      simpa only [xbar, gbar, ghostIter_def] using hm.trans_eq (by ring)
    have h2 : η ^ 2 * ‖gbar‖ ^ 2 ≤
        2 * η ^ 2 * H * (P.globalObj xbar - P.globalObj xStar) +
          η ^ 2 * H ^ 2 * finAvg (fun m : Fin M ↦ ‖x m - xbar‖ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hgnorm (sq_nonneg η)
      simpa only [xbar, gbar, ghostIter_def] using hm.trans_eq (by ring)
    dsimp only [xbar, gbar, x] at hcond hexp h1 h2 ⊢
    linarith
  have hint_le := integral_mono htower.1 hmaj_int hpt
  have hxi_eq : ∫ ω, seqXi P K η t ω ∂(P.histLaw t) = seqC P K η t := by
    simp_rw [seqXi_def, seqC_def, finAvg_def]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦
      h.integrable_norm_consensus_sq K η t m]
  dsimp only [maj] at hint_le
  rw [integral_add
      (f := fun ω ↦ ‖ghostIter P K η t ω - xStar‖ ^ 2 -
        η * (2 - 2 * η * H) * (P.globalObj (ghostIter P K η t ω) - P.globalObj xStar) +
        η * H * (1 + η * H) * seqXi P K η t ω)
      (g := fun _ ↦ η ^ 2 * σ ^ 2 / M)
      (((h.integrable_norm_ghostIter_sub_sq K η t xStar).sub
        ((h.integrable_globalObj_ghostIter_sub K η t).const_mul _)).add (hxi_int.const_mul _))
      (integrable_const _),
    integral_add
      (f := fun ω ↦ ‖ghostIter P K η t ω - xStar‖ ^ 2 -
        η * (2 - 2 * η * H) * (P.globalObj (ghostIter P K η t ω) - P.globalObj xStar))
      (g := fun ω ↦ η * H * (1 + η * H) * seqXi P K η t ω)
      ((h.integrable_norm_ghostIter_sub_sq K η t xStar).sub
        ((h.integrable_globalObj_ghostIter_sub K η t).const_mul _))
      (hxi_int.const_mul _),
    integral_sub
      (f := fun ω ↦ ‖ghostIter P K η t ω - xStar‖ ^ 2)
      (g := fun ω ↦ η * (2 - 2 * η * H) * (P.globalObj (ghostIter P K η t ω) - P.globalObj xStar))
      (h.integrable_norm_ghostIter_sub_sq K η t xStar)
      ((h.integrable_globalObj_ghostIter_sub K η t).const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    ← seqA_def, ← seqD_def, hxi_eq] at hint_le
  exact hint_le

/-- Rearranged one-step ghost-iterate recursion for `0 ≤ η` and `η * H ≤ 1 / 2`:
`A(t + 1) ≤ A(t) - η * D(t) + 3 * η ^ 2 * σ ^ 2 / M + 2 * η * H * C(t)`. -/
theorem seqA_succ_le (h : InProblemClassAt P H B σ xStar) (K : ℕ) {η : ℝ}
    (hη0 : 0 ≤ η) (hηH : η * H ≤ 1 / 2) (t : ℕ) :
    seqA P K η xStar (t + 1) ≤
      seqA P K η xStar t - η * seqD P K η xStar t +
        3 * η ^ 2 * σ ^ 2 / M + 2 * η * H * seqC P K η t := by
  have hsharp := h.seqA_succ_le_sharp K hη0 t
  have hD0 := h.seqD_nonneg K η t
  have hC0 := seqC_nonneg P K η t
  have hH0 := h.H_nonneg
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hnoise_nonneg : 0 ≤ η ^ 2 * σ ^ 2 / M := div_nonneg (by positivity) hM0
  have hd_term : η * seqD P K η xStar t ≤ η * (2 - 2 * η * H) * seqD P K η xStar t := by
    have h1 : 1 ≤ 2 - 2 * η * H := by linarith
    have hm := mul_le_mul_of_nonneg_left h1 hη0
    rw [mul_one] at hm
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hm hD0
  have hc_term : η * H * (1 + η * H) * seqC P K η t ≤ 2 * η * H * seqC P K η t := by
    have h1 : 1 + η * H ≤ 2 := by linarith
    have hm := mul_le_mul_of_nonneg_left h1 (mul_nonneg hη0 hH0)
    have hm2 := mul_le_mul_of_nonneg_right hm hC0
    linarith [show η * H * 2 * seqC P K η t = 2 * η * H * seqC P K η t by ring]
  have hnoise_eq : 3 * η ^ 2 * σ ^ 2 / M = 3 * (η ^ 2 * σ ^ 2 / M) := by ring
  linarith [mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hnoise_nonneg]

/-- **Lemma 2** (`\label{lem:lemma7_woodworth}`, Woodworth et al. 2020 Lemma 7): for
`h : InProblemClassAt P H B σ xStar` with `0 < η` and `η * H ≤ 1 / 2`,
`D(t) ≤ (A(t) - A(t + 1)) / η + 3 * η * σ ^ 2 / M + 2 * H * C(t)`. -/
theorem lemma7_woodworth (h : InProblemClassAt P H B σ xStar) (K : ℕ) {η : ℝ}
    (hη : 0 < η) (hηH : η * H ≤ 1 / 2) (t : ℕ) :
    seqD P K η xStar t ≤
      (seqA P K η xStar t - seqA P K η xStar (t + 1)) / η +
        3 * η * σ ^ 2 / M + 2 * H * seqC P K η t := by
  have hrec := h.seqA_succ_le K hη.le hηH t
  have hdiv : η * seqD P K η xStar t ≤
      η * ((seqA P K η xStar t - seqA P K η xStar (t + 1)) / η +
        3 * η * σ ^ 2 / M + 2 * H * seqC P K η t) := by
    have hid : η * ((seqA P K η xStar t - seqA P K η xStar (t + 1)) / η +
        3 * η * σ ^ 2 / M + 2 * H * seqC P K η t) =
        (seqA P K η xStar t - seqA P K η xStar (t + 1)) +
          3 * η ^ 2 * σ ^ 2 / M + 2 * η * H * seqC P K η t := by
      field_simp [hη.ne']
    rw [hid]; linarith
  exact le_of_mul_le_mul_left hdiv hη

/-- Division-bound form of Lemma 2 (`0 < H`, `0 < η`, `η ≤ 1 / (2 * H)`). -/
theorem lemma7_woodworth_of_le_one_div_two_mul_H (h : InProblemClassAt P H B σ xStar)
    (hH : 0 < H) (K : ℕ) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / (2 * H)) (t : ℕ) :
    seqD P K η xStar t ≤
      (seqA P K η xStar t - seqA P K η xStar (t + 1)) / η +
        3 * η * σ ^ 2 / M + 2 * H * seqC P K η t := by
  refine h.lemma7_woodworth K hη ?_ t
  have hm := mul_le_mul_of_nonneg_right hη_le hH.le
  rwa [show 1 / (2 * H) * H = 1 / 2 by field_simp [hH.ne']] at hm

/-- **Lemma 1** (`\label{lem:avg-recursion}`, average iterate recursion with consensus error): for
`h : InProblemClassAt P H B σ xStar` with `0 < η` and `η * H ≤ 1 / 10`,
`D(t) ≤ (A(t) - A(t + 1)) / η + 3 * η * σ ^ 2 / M + 2 * H * C(t)`. -/
theorem avg_iterate_recursion (h : InProblemClassAt P H B σ xStar) (K : ℕ) {η : ℝ}
    (hη : 0 < η) (hηH : η * H ≤ 1 / 10) (t : ℕ) :
    seqD P K η xStar t ≤
      (seqA P K η xStar t - seqA P K η xStar (t + 1)) / η +
        3 * η * σ ^ 2 / M + 2 * H * seqC P K η t :=
  h.lemma7_woodworth K hη (by linarith) t

/-- Division-bound form of Lemma 1 (`0 < H`, `0 < η`, `η ≤ 1 / (10 * H)`). -/
theorem avg_iterate_recursion_of_le_one_div_ten_mul_H (h : InProblemClassAt P H B σ xStar)
    (hH : 0 < H) (K : ℕ) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / (10 * H)) (t : ℕ) :
    seqD P K η xStar t ≤
      (seqA P K η xStar t - seqA P K η xStar (t + 1)) / η +
        3 * η * σ ^ 2 / M + 2 * H * seqC P K η t := by
  refine h.avg_iterate_recursion K hη ?_ t
  have hm := mul_le_mul_of_nonneg_right hη_le hH.le
  rwa [show 1 / (10 * H) * H = 1 / 10 by field_simp [hH.ne']] at hm

end InProblemClassAt

end GhostRecursion

/-! ### 2. Large Mini-batch SGD Convergence Rate -/

section MinibatchSGD

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Tuned step-size `\eta = \min\{\frac{1}{2 K H}, \frac{B \sqrt{M}}{\sigma \sqrt{K R}}\}` for
Algorithm 2 (Large Mini-batch SGD), guarded against zero denominators. -/
def minibatchStepsize (H B σ : ℝ) (M K R : ℕ) : ℝ :=
  if 0 < H then
    let cap := 1 / (2 * (K : ℝ) * H)
    if 0 < σ then min cap (B * Real.sqrt M / (σ * Real.sqrt ((K : ℝ) * R))) else cap
  else 0

/-- Definitional formula for `minibatchStepsize`. -/
theorem minibatchStepsize_def (H B σ : ℝ) (M K R : ℕ) :
    minibatchStepsize H B σ M K R =
      if 0 < H then
        let cap := 1 / (2 * (K : ℝ) * H)
        if 0 < σ then min cap (B * Real.sqrt M / (σ * Real.sqrt ((K : ℝ) * R))) else cap
      else 0 := by rfl

/-- In the generic positive regime (`0 < H`, `0 < σ`), `minibatchStepsize` equals the literal
two-term minimum. -/
@[simp]
theorem minibatchStepsize_of_pos {H B σ : ℝ} (M K R : ℕ) (hH : 0 < H) (hσ : 0 < σ) :
    minibatchStepsize H B σ M K R =
      min (1 / (2 * (K : ℝ) * H)) (B * Real.sqrt M / (σ * Real.sqrt ((K : ℝ) * R))) := by
  simp [minibatchStepsize_def, hH, hσ]

/-- With zero step-size `η = 0`, `minibatchSGD` remains identically `0`. -/
@[simp]
theorem minibatchSGD_zero_stepsize (P : ProblemInstance M d 𝒵) (K : ℕ) :
    ∀ (r : ℕ) (ω : SampleHist M 𝒵 (K * r)), minibatchSGD P K 0 r ω = 0
  | 0, ω => minibatchSGD_zero P K 0 ω
  | r + 1, ω => by
    rw [minibatchSGD_succ]
    dsimp only
    rw [minibatchSGD_zero_stepsize P K r, zero_smul, sub_zero]

/-- With zero step-size `η = 0`, `minibatchSGDOutput` equals `0`. -/
@[simp]
theorem minibatchSGDOutput_zero_stepsize (P : ProblemInstance M d 𝒵) (K R : ℕ)
    (ω : SampleHist M 𝒵 (K * R)) : minibatchSGDOutput P K R 0 ω = 0 := by
  simp [minibatchSGDOutput_def]

/-- Partial mini-batch noise accumulator across `j` independent inner draws at a fixed base
history of length `K * r`. -/
private def mbPartialDiff (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (r : ℕ)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    (j : ℕ) → SampleHist M 𝒵 (K * r + j) → EuclideanSpace ℝ (Fin d)
  | 0, ω₀ =>
    let xPrev := minibatchSGD P K η r (fun i ↦ ω₀ (Fin.cast (Nat.add_zero (K * r)).symm i))
    (xPrev - xStar) - ((K : ℝ) * η) • P.globalGrad xPrev
  | j + 1, ω' =>
    let xPrev := minibatchSGD P K η r (histPrefix (Nat.le_add_right (K * r) (j + 1)) ω')
    let z := histLast ω'
    mbPartialDiff P K η r xStar j (histInit ω') -
      η • finAvgVec (fun m : Fin M ↦ P.gradLoss xPrev (z m) - P.gradF m xPrev)

private theorem mbPartialDiff_eq_sum (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (r : ℕ)
    (xStar : EuclideanSpace ℝ (Fin d)) (hM : 0 < M) :
    ∀ (j : ℕ) (ω : SampleHist M 𝒵 (K * r + j)),
      mbPartialDiff P K η r xStar j ω =
        let xPrev := minibatchSGD P K η r (histPrefix (Nat.le_add_right (K * r) j) ω)
        (xPrev - xStar) - ((K : ℝ) * η) • P.globalGrad xPrev -
          η • ∑ k : Fin j, finAvgVec (fun m : Fin M ↦
            P.gradLoss xPrev (ω ⟨K * r + k.1, Nat.add_lt_add_left k.2 (K * r)⟩ m) -
              P.gradF m xPrev)
  | 0, ω => by
    simp only [mbPartialDiff, Finset.univ_eq_empty, Finset.sum_empty, smul_zero, sub_zero]
    have harg : (fun i ↦ ω (Fin.cast (Nat.add_zero (K * r)).symm i)) =
        histPrefix (Nat.le_add_right (K * r) 0) ω := by
      ext i m; simp [histPrefix_apply]
    rw [harg]
  | j + 1, ω' => by
    have hxEq : histPrefix (Nat.le_add_right (K * r) j) (histInit ω') =
        histPrefix (Nat.le_add_right (K * r) (j + 1)) ω' :=
      histPrefix_le_succ (Nat.le_add_right (K * r) j) ω' |>.symm
    rw [mbPartialDiff, mbPartialDiff_eq_sum P K η r xStar hM j (histInit ω')]
    dsimp only
    rw [hxEq, Fin.sum_univ_castSucc]
    have hcast : ∀ k : Fin j,
        (histInit ω') ⟨K * r + k.1, Nat.add_lt_add_left k.2 (K * r)⟩ =
          ω' ⟨K * r + (Fin.castSucc k).1, Nat.add_lt_add_left (Fin.castSucc k).2 (K * r)⟩ :=
      fun _ ↦ by rw [histInit_apply]; rfl
    have hlast : ω' ⟨K * r + (Fin.last j).1, Nat.add_lt_add_left (Fin.last j).2 (K * r)⟩ =
        histLast ω' := by
      rw [histLast_apply]; exact congr_arg ω' (Fin.ext rfl)
    simp_rw [hcast, hlast]
    rw [smul_add, sub_sub]

namespace InProblemClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

private theorem measurable_mbPartialDiff (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ)
    {r : ℕ} (hr_meas : Measurable (minibatchSGD P K η r)) :
    ∀ j : ℕ, Measurable (mbPartialDiff P K η r xStar j)
  | 0 => by
    have hx : Measurable fun ω₀ : SampleHist M 𝒵 (K * r + 0) ↦
        minibatchSGD P K η r (fun i ↦ ω₀ (Fin.cast (Nat.add_zero (K * r)).symm i)) :=
      hr_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
    have hg : Measurable fun ω₀ : SampleHist M 𝒵 (K * r + 0) ↦
        P.globalGrad (minibatchSGD P K η r
          (fun i ↦ ω₀ (Fin.cast (Nat.add_zero (K * r)).symm i))) :=
      h.hasLipschitzGrad_globalObj.continuous_grad.measurable.comp hx
    exact (hx.sub measurable_const).sub (measurable_const_smul_euclidean ((K : ℝ) * η) hg)
  | j + 1 => by
    have hx : Measurable fun ω' : SampleHist M 𝒵 (K * r + (j + 1)) ↦
        minibatchSGD P K η r (histPrefix (Nat.le_add_right (K * r) (j + 1)) ω') :=
      hr_meas.comp (measurable_histPrefix _)
    have hm_sum : Measurable fun ω' : SampleHist M 𝒵 (K * r + (j + 1)) ↦
        ∑ m : Fin M,
          (P.gradLoss (minibatchSGD P K η r (histPrefix (Nat.le_add_right (K * r) (j + 1)) ω'))
            (histLast ω' m) -
          P.gradF m (minibatchSGD P K η r
            (histPrefix (Nat.le_add_right (K * r) (j + 1)) ω'))) := by
      refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
      have hz : Measurable fun ω' : SampleHist M 𝒵 (K * r + (j + 1)) ↦ histLast ω' m :=
        (measurable_pi_apply m).comp measurable_histLast
      exact (h.measurable_gradLoss.comp (hx.prodMk hz)).sub
        ((h.hasLipschitzGrad m).continuous_grad.measurable.comp hx)
    have hm_avg : Measurable fun ω' : SampleHist M 𝒵 (K * r + (j + 1)) ↦
        finAvgVec (fun m : Fin M ↦
          P.gradLoss (minibatchSGD P K η r (histPrefix (Nat.le_add_right (K * r) (j + 1)) ω'))
            (histLast ω' m) -
          P.gradF m (minibatchSGD P K η r
            (histPrefix (Nat.le_add_right (K * r) (j + 1)) ω'))) := by
      simpa only [finAvgVec_def] using
        measurable_const_smul_euclidean (Fintype.card (Fin M) : ℝ)⁻¹ hm_sum
    exact ((h.measurable_mbPartialDiff K η hr_meas j).comp measurable_histInit).sub
      (measurable_const_smul_euclidean η hm_avg)

private theorem integrable_and_integral_mbPartialDiff_sq (h : InProblemClassAt P H B σ xStar)
    (K : ℕ) (η : ℝ) {r : ℕ}
    (hr_meas : Measurable (minibatchSGD P K η r))
    (hr_sq : Integrable (fun ω ↦ ‖minibatchSGD P K η r ω‖ ^ 2) (P.histLaw (K * r))) :
    ∀ j : ℕ,
      Integrable (fun ω ↦ ‖mbPartialDiff P K η r xStar j ω‖ ^ 2) (P.histLaw (K * r + j)) ∧
        ∫ ω, ‖mbPartialDiff P K η r xStar j ω‖ ^ 2 ∂(P.histLaw (K * r + j)) ≤
          ∫ ω₀, ‖(minibatchSGD P K η r ω₀ - xStar) -
            ((K : ℝ) * η) • P.globalGrad (minibatchSGD P K η r ω₀)‖ ^ 2 ∂(P.histLaw (K * r)) +
            (j : ℝ) * (η ^ 2 * σ ^ 2 / M)
  | 0 => by
    have : IsProbabilityMeasure (P.histLaw (K * r)) := h.isProbabilityMeasure_histLaw (K * r)
    have hsub_sq : Integrable (fun ω₀ ↦ ‖minibatchSGD P K η r ω₀ - xStar‖ ^ 2)
        (P.histLaw (K * r)) := integrable_norm_sub_sq hr_meas hr_sq xStar
    have hg_meas : Measurable fun ω₀ ↦
        ((K : ℝ) * η) • P.globalGrad (minibatchSGD P K η r ω₀) :=
      measurable_const_smul_euclidean ((K : ℝ) * η)
        (h.hasLipschitzGrad_globalObj.continuous_grad.measurable.comp hr_meas)
    have hg_sq : Integrable (fun ω₀ ↦
        ‖((K : ℝ) * η) • P.globalGrad (minibatchSGD P K η r ω₀)‖ ^ 2) (P.histLaw (K * r)) := by
      refine (hsub_sq.const_mul (((K : ℝ) * η * H) ^ 2)).mono'
        (hg_meas.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hlip := h.hasLipschitzGrad_globalObj.lipschitz (minibatchSGD P K η r ω₀) xStar
      rw [h.globalGrad_xStar, sub_zero] at hlip
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      have := mul_le_mul_of_nonneg_left hpow (sq_nonneg ((K : ℝ) * η))
      linarith [show ((K : ℝ) * η) ^ 2 * (H * ‖minibatchSGD P K η r ω₀ - xStar‖) ^ 2 =
        ((K : ℝ) * η * H) ^ 2 * ‖minibatchSGD P K η r ω₀ - xStar‖ ^ 2 by ring]
    have h0_int : Integrable (fun ω₀ ↦
        ‖(minibatchSGD P K η r ω₀ - xStar) -
          ((K : ℝ) * η) • P.globalGrad (minibatchSGD P K η r ω₀)‖ ^ 2) (P.histLaw (K * r)) := by
      refine ((hsub_sq.const_mul 2).add (hg_sq.const_mul 2)).mono'
        (((hr_meas.sub measurable_const).sub hg_meas).norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
      rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sub_sq_le_two_mul_add_two_mul _ _
    have h0_fn : (fun ω₀ : SampleHist M 𝒵 (K * r + 0) ↦ ‖mbPartialDiff P K η r xStar 0 ω₀‖ ^ 2) =
        fun ω₀ : SampleHist M 𝒵 (K * r + 0) ↦
          ‖(minibatchSGD P K η r ω₀ - xStar) -
            ((K : ℝ) * η) • P.globalGrad (minibatchSGD P K η r ω₀)‖ ^ 2 := by
      ext ω₀; rfl
    have h0_int' : Integrable (fun ω : SampleHist M 𝒵 (K * r + 0) ↦
        ‖mbPartialDiff P K η r xStar 0 ω‖ ^ 2) (P.histLaw (K * r + 0)) := by
      rw [h0_fn]
      exact h0_int
    refine ⟨h0_int', ?_⟩
    have hint_eq : ∫ ω : SampleHist M 𝒵 (K * r + 0), ‖mbPartialDiff P K η r xStar 0 ω‖ ^ 2
          ∂(P.histLaw (K * r + 0)) =
        ∫ ω₀, ‖(minibatchSGD P K η r ω₀ - xStar) -
          ((K : ℝ) * η) • P.globalGrad (minibatchSGD P K η r ω₀)‖ ^ 2 ∂(P.histLaw (K * r)) := by
      rw [h0_fn]; rfl
    rw [hint_eq]; simp
  | j + 1 => by
    obtain ⟨hj_int, hj_le⟩ := h.integrable_and_integral_mbPartialDiff_sq K η hr_meas hr_sq j
    have : IsProbabilityMeasure P.stepLaw := h.isProbabilityMeasure_stepLaw
    let g : SampleHist M 𝒵 (K * r + j + 1) → ℝ :=
      fun ω' ↦ ‖mbPartialDiff P K η r xStar (j + 1) ω'‖ ^ 2
    have hg_meas : Measurable g :=
      ((h.measurable_mbPartialDiff K η hr_meas (j + 1)).norm.pow_const 2)
    have hcond_step : ∀ ω : SampleHist M 𝒵 (K * r + j),
        Integrable (fun z ↦ g (histSnoc ω z)) P.stepLaw ∧
          ∫ z, g (histSnoc ω z) ∂P.stepLaw ≤
            ‖mbPartialDiff P K η r xStar j ω‖ ^ 2 + η ^ 2 * σ ^ 2 / M := fun ω ↦ by
      let xPrev := minibatchSGD P K η r (histPrefix (Nat.le_add_right (K * r) j) ω)
      let u := mbPartialDiff P K η r xStar j ω
      let ξ : StepSample M 𝒵 → EuclideanSpace ℝ (Fin d) :=
        fun z ↦ η • finAvgVec (fun m : Fin M ↦ P.gradLoss xPrev (z m) - P.gradF m xPrev)
      have hge : (fun z ↦ g (histSnoc ω z)) = fun z ↦ ‖u - ξ z‖ ^ 2 := by
        ext z
        have hxEq : histPrefix (Nat.le_add_right (K * r) (j + 1)) (histSnoc ω z) =
            histPrefix (Nat.le_add_right (K * r) j) ω :=
          (histPrefix_le_succ (Nat.le_add_right (K * r) j) (histSnoc ω z)).trans
            (by rw [histInit_histSnoc])
        simp only [g, mbPartialDiff, histInit_histSnoc, histLast_histSnoc, hxEq, u, ξ, xPrev]
      rw [hge]
      have hξ_meas : Measurable ξ := by
        have hm_sum : Measurable fun z : StepSample M 𝒵 ↦
            ∑ m : Fin M, (P.gradLoss xPrev (z m) - P.gradF m xPrev) :=
          Finset.measurable_sum Finset.univ fun m _ ↦
            ((h.measurable_gradLoss_at xPrev).sub measurable_const).comp (measurable_pi_apply m)
        exact measurable_const_smul_euclidean η
          (by simpa only [finAvgVec_def] using
            measurable_const_smul_euclidean (Fintype.card (Fin M) : ℝ)⁻¹ hm_sum)
      have hnoise := h.integral_norm_finAvgVec_noise_sq_le (fun _ : Fin M ↦ xPrev)
      have hξ_sq : Integrable (fun z ↦ ‖ξ z‖ ^ 2) P.stepLaw := by
        have heq : (fun z ↦ ‖ξ z‖ ^ 2) = fun z ↦
            η ^ 2 * ‖finAvgVec (fun m ↦ P.gradLoss xPrev (z m) - P.gradF m xPrev)‖ ^ 2 := by
          ext z; simp [ξ, norm_smul, mul_pow]
        rw [heq]; exact hnoise.1.const_mul (η ^ 2)
      have hξ_zero : ∫ z, ξ z ∂P.stepLaw = 0 := by
        have hmean := h.integral_finAvgVec_gradLoss (fun _ : Fin M ↦ xPrev)
        have hsub : ξ = fun z ↦ η • (finAvgVec (fun m ↦ P.gradLoss xPrev (z m)) -
            finAvgVec (fun m ↦ P.gradF m xPrev)) := by
          ext z i; simp [ξ, ← finAvgVec_sub]
        rw [hsub, integral_smul, integral_sub hmean.1 (integrable_const _), hmean.2,
          integral_const, probReal_univ, one_smul, sub_self, smul_zero]
      have hint_sub : Integrable (fun z ↦ ‖u - ξ z‖ ^ 2) P.stepLaw := by
        simpa only [norm_sub_rev] using integrable_norm_sub_sq hξ_meas hξ_sq u
      refine ⟨hint_sub, ?_⟩
      rw [integral_norm_sub_sq_of_integral_eq_zero u hξ_meas hξ_sq hξ_zero]
      have hle : ∫ z, ‖ξ z‖ ^ 2 ∂P.stepLaw ≤ η ^ 2 * (σ ^ 2 / M) := by
        have heq : (fun z ↦ ‖ξ z‖ ^ 2) = fun z ↦
            η ^ 2 * ‖finAvgVec (fun m ↦ P.gradLoss xPrev (z m) - P.gradF m xPrev)‖ ^ 2 := by
          ext z; simp [ξ, norm_smul, mul_pow]
        rw [heq, integral_const_mul]
        exact mul_le_mul_of_nonneg_left hnoise.2 (sq_nonneg η)
      linarith [show η ^ 2 * (σ ^ 2 / M) = η ^ 2 * σ ^ 2 / M by ring]
    have hg_int : Integrable g (P.histLaw (K * r + j + 1)) := by
      have : IsProbabilityMeasure (P.histLaw (K * r + j)) := h.isProbabilityMeasure_histLaw _
      refine h.integrable_histLaw_succ_of_le hg_meas (fun ω ↦ (hcond_step ω).1)
        (hj_int.add (integrable_const (η ^ 2 * σ ^ 2 / M))) fun ω ↦ ?_
      simpa only [Real.norm_of_nonneg (sq_nonneg _), g, Pi.add_apply] using (hcond_step ω).2
    refine ⟨hg_int, ?_⟩
    have : IsProbabilityMeasure (P.histLaw (K * r + j)) := h.isProbabilityMeasure_histLaw _
    have htower := h.integral_histLaw_succ hg_int
    have htower_eq : ∫ ω, ‖mbPartialDiff P K η r xStar (j + 1) ω‖ ^ 2
          ∂(P.histLaw (K * r + (j + 1))) =
        ∫ ω, (∫ z, g (histSnoc ω z) ∂P.stepLaw) ∂(P.histLaw (K * r + j)) := htower.2
    rw [htower_eq]
    have hmono := integral_mono htower.1 (hj_int.add (integrable_const (η ^ 2 * σ ^ 2 / M)))
      fun ω ↦ (hcond_step ω).2
    have hadd : ∫ ω, ((fun ω ↦ ‖mbPartialDiff P K η r xStar j ω‖ ^ 2) ω +
          (η ^ 2 * σ ^ 2 / M)) ∂(P.histLaw (K * r + j)) =
        ∫ ω, ‖mbPartialDiff P K η r xStar j ω‖ ^ 2 ∂(P.histLaw (K * r + j)) +
          (η ^ 2 * σ ^ 2 / M) := by
      rw [integral_add hj_int (integrable_const _), integral_const, probReal_univ, one_smul]
    change _ ≤ ∫ ω, ((fun ω ↦ ‖mbPartialDiff P K η r xStar j ω‖ ^ 2) ω +
      (η ^ 2 * σ ^ 2 / M)) ∂(P.histLaw (K * r + j)) at hmono
    rw [hadd] at hmono
    push_cast
    linarith

private def mbCastEquiv (M K r : ℕ) :
    SampleHist M 𝒵 (K * (r + 1)) ≃ᵐ SampleHist M 𝒵 (K * r + K) :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ StepSample M 𝒵) (finCongr (by ring)).symm

private theorem mbCastEquiv_apply {K r : ℕ} (ω : SampleHist M 𝒵 (K * (r + 1)))
    (i : Fin (K * r + K)) :
    mbCastEquiv M K r ω i = ω (Fin.cast (by ring) i) := by
  rfl

private theorem measurePreserving_mbCastEquiv (h : InProblemClassAt P H B σ xStar)
    (K r : ℕ) :
    MeasurePreserving (mbCastEquiv M K r) (P.histLaw (K * (r + 1))) (P.histLaw (K * r + K)) := by
  have : IsProbabilityMeasure P.stepLaw := h.isProbabilityMeasure_stepLaw
  simpa only [mbCastEquiv, ProblemInstance.histLaw_def] using
    measurePreserving_piCongrLeft (fun _ : Fin (K * r + K) ↦ P.stepLaw) (finCongr (by ring)).symm

private theorem minibatchSGD_succ_sub_eq (h : InProblemClassAt P H B σ xStar) (K : ℕ) (η : ℝ)
    (r : ℕ) (ω : SampleHist M 𝒵 (K * (r + 1))) :
    minibatchSGD P K η (r + 1) ω - xStar =
      mbPartialDiff P K η r xStar K (mbCastEquiv M K r ω) := by
  have : Nonempty (Fin M) := h.nonempty_finM
  let eω := mbCastEquiv M K r ω
  rw [mbPartialDiff_eq_sum P K η r xStar h.M_pos K eω]
  have hωCast : (fun j ↦ ω (Fin.cast (by ring) j)) = eω :=
    funext fun j ↦ (mbCastEquiv_apply ω j).symm
  have hωCast_pt : ∀ j : Fin (K * r + K), ω (Fin.cast (by ring) j) = eω j :=
    fun j ↦ (mbCastEquiv_apply ω j).symm
  have hmb_def : minibatchSGD P K η (r + 1) ω =
      minibatchSGD P K η r (histPrefix (Nat.le_add_right (K * r) K) eω) -
        η • ∑ k : Fin K, finAvgVec (fun m : Fin M ↦
          P.gradLoss (minibatchSGD P K η r (histPrefix (Nat.le_add_right (K * r) K) eω))
            (eω ⟨K * r + k.1, Nat.add_lt_add_left k.2 (K * r)⟩ m)) := by
    rw [minibatchSGD_succ]
    dsimp only
    rw [hωCast]
    simp_rw [hωCast_pt]
  rw [hmb_def]
  set xPrev := minibatchSGD P K η r (histPrefix (Nat.le_add_right (K * r) K) eω)
  have hsum_split : ∑ k : Fin K, finAvgVec (fun m : Fin M ↦
        P.gradLoss xPrev (eω ⟨K * r + k.1, Nat.add_lt_add_left k.2 (K * r)⟩ m) -
          P.gradF m xPrev) =
      (∑ k : Fin K, finAvgVec (fun m : Fin M ↦
        P.gradLoss xPrev (eω ⟨K * r + k.1, Nat.add_lt_add_left k.2 (K * r)⟩ m))) -
        (K : ℝ) • P.globalGrad xPrev := by
    simp_rw [finAvgVec_sub, ← ProblemInstance.globalGrad_def]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, Nat.cast_smul_eq_nsmul ℝ]
  dsimp only
  rw [hsum_split, smul_sub, smul_smul, mul_comm η (K : ℝ)]
  abel

/-- Measurability and square-integrability of `minibatchSGD P K η r`. -/
theorem measurable_and_integrable_minibatchSGD (h : InProblemClassAt P H B σ xStar)
    (K : ℕ) (η : ℝ) :
    ∀ r : ℕ, Measurable (minibatchSGD P K η r) ∧
      Integrable (fun ω ↦ ‖minibatchSGD P K η r ω‖ ^ 2) (P.histLaw (K * r))
  | 0 => by
    have : IsProbabilityMeasure (P.histLaw (K * 0)) := h.isProbabilityMeasure_histLaw (K * 0)
    have h0 : minibatchSGD P K η 0 = fun _ ↦ 0 := funext (minibatchSGD_zero P K η)
    exact ⟨h0 ▸ measurable_const, by simp⟩
  | r + 1 => by
    obtain ⟨hr_meas, hr_sq⟩ := h.measurable_and_integrable_minibatchSGD K η r
    let e := mbCastEquiv M (𝒵 := 𝒵) K r
    have hmb_eq : ∀ ω, minibatchSGD P K η (r + 1) ω - xStar =
        mbPartialDiff P K η r xStar K (e ω) := h.minibatchSGD_succ_sub_eq K η r
    have hm_diff : Measurable fun ω ↦ minibatchSGD P K η (r + 1) ω - xStar :=
      (funext hmb_eq) ▸ (h.measurable_mbPartialDiff K η hr_meas K).comp e.measurable
    have hm_succ : Measurable (minibatchSGD P K η (r + 1)) := by
      have hid : minibatchSGD P K η (r + 1) =
          fun ω ↦ (minibatchSGD P K η (r + 1) ω - xStar) + xStar := by ext ω i; simp
      exact hid ▸ hm_diff.add_const xStar
    obtain ⟨hpart_int, _⟩ := h.integrable_and_integral_mbPartialDiff_sq K η hr_meas hr_sq K
    have hdiff_sq : Integrable (fun ω ↦ ‖minibatchSGD P K η (r + 1) ω - xStar‖ ^ 2)
        (P.histLaw (K * (r + 1))) := by
      simp_rw [hmb_eq]
      exact ((h.measurePreserving_mbCastEquiv K r).integrable_comp_emb
        e.measurableEmbedding).mpr hpart_int
    have : IsProbabilityMeasure (P.histLaw (K * (r + 1))) :=
      h.isProbabilityMeasure_histLaw (K * (r + 1))
    have hsucc_sq : Integrable (fun ω ↦ ‖minibatchSGD P K η (r + 1) ω‖ ^ 2)
        (P.histLaw (K * (r + 1))) := by
      simpa only [sub_neg_eq_add, sub_add_cancel] using
        integrable_norm_sub_sq hm_diff hdiff_sq (-xStar)
    exact ⟨hm_succ, hsucc_sq⟩

/-- One-round expected descent inequality for `minibatchSGD` (`0 ≤ η`, `η * (K * H) ≤ 1 / 2`). -/
theorem minibatchSGD_round_descent (h : InProblemClassAt P H B σ xStar) (K : ℕ) {η : ℝ}
    (hη0 : 0 ≤ η) (hηKH : η * ((K : ℝ) * H) ≤ 1 / 2) (r : ℕ) :
    ∫ ω, ‖minibatchSGD P K η (r + 1) ω - xStar‖ ^ 2 ∂(P.histLaw (K * (r + 1))) ≤
      ∫ ω₀, ‖minibatchSGD P K η r ω₀ - xStar‖ ^ 2 ∂(P.histLaw (K * r)) -
        ((K : ℝ) * η) * ∫ ω₀,
          (P.globalObj (minibatchSGD P K η r ω₀) - P.globalObj xStar) ∂(P.histLaw (K * r)) +
        (K : ℝ) * (η ^ 2 * σ ^ 2 / M) := by
  obtain ⟨hr_meas, hr_sq⟩ := h.measurable_and_integrable_minibatchSGD K η r
  have : IsProbabilityMeasure (P.histLaw (K * r)) := h.isProbabilityMeasure_histLaw (K * r)
  obtain ⟨h0_int, _⟩ := h.integrable_and_integral_mbPartialDiff_sq K η hr_meas hr_sq 0
  obtain ⟨_, hK_le⟩ := h.integrable_and_integral_mbPartialDiff_sq K η hr_meas hr_sq K
  have hint_eq : ∫ ω, ‖minibatchSGD P K η (r + 1) ω - xStar‖ ^ 2 ∂(P.histLaw (K * (r + 1))) =
      ∫ ω', ‖mbPartialDiff P K η r xStar K ω'‖ ^ 2 ∂(P.histLaw (K * r + K)) := by
    simp_rw [h.minibatchSGD_succ_sub_eq K η r]
    exact (h.measurePreserving_mbCastEquiv K r).integral_comp'
      (fun ω' ↦ ‖mbPartialDiff P K η r xStar K ω'‖ ^ 2)
  rw [hint_eq]
  have hsub_sq : Integrable (fun ω₀ ↦ ‖minibatchSGD P K η r ω₀ - xStar‖ ^ 2)
      (P.histLaw (K * r)) := integrable_norm_sub_sq hr_meas hr_sq xStar
  have hf_int : Integrable (fun ω₀ ↦ P.globalObj (minibatchSGD P K η r ω₀) - P.globalObj xStar)
      (P.histLaw (K * r)) :=
    (h.integrable_comp_of_hasLipschitzGrad h.hasLipschitzGrad_globalObj hr_meas hr_sq).sub
      (integrable_const _)
  have hbase_le : ∫ ω₀, ‖(minibatchSGD P K η r ω₀ - xStar) -
        ((K : ℝ) * η) • P.globalGrad (minibatchSGD P K η r ω₀)‖ ^ 2 ∂(P.histLaw (K * r)) ≤
      ∫ ω₀, ‖minibatchSGD P K η r ω₀ - xStar‖ ^ 2 ∂(P.histLaw (K * r)) -
        ((K : ℝ) * η) * ∫ ω₀,
          (P.globalObj (minibatchSGD P K η r ω₀) - P.globalObj xStar) ∂(P.histLaw (K * r)) := by
    rw [← integral_const_mul, ← integral_sub hsub_sq (hf_int.const_mul _)]
    refine integral_mono h0_int (hsub_sq.sub (hf_int.const_mul _)) fun ω₀ ↦ ?_
    let x := minibatchSGD P K η r ω₀
    have hγ0 : 0 ≤ (K : ℝ) * η := mul_nonneg (Nat.cast_nonneg K) hη0
    have hexp : ‖(x - xStar) - ((K : ℝ) * η) • P.globalGrad x‖ ^ 2 =
        ‖x - xStar‖ ^ 2 - 2 * ((K : ℝ) * η) * ⟪P.globalGrad x, x - xStar⟫ +
          ((K : ℝ) * η) ^ 2 * ‖P.globalGrad x‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ0, mul_pow,
        real_inner_smul_right, real_inner_comm (x - xStar) (P.globalGrad x)]
      ring
    have hconv := h.convexOn_globalObj.add_inner_le_of_hasFDerivAt
      (h.hasLipschitzGrad_globalObj.hasFDerivAt x) xStar
    have hgn := h.norm_globalGrad_sq_le x
    have hf0 := h.sub_globalObj_xStar_nonneg x
    change ‖(x - xStar) - ((K : ℝ) * η) • P.globalGrad x‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - ((K : ℝ) * η) * (P.globalObj x - P.globalObj xStar)
    have h1 : 2 * ((K : ℝ) * η) * (P.globalObj x - P.globalObj xStar) ≤
        2 * ((K : ℝ) * η) * ⟪P.globalGrad x, x - xStar⟫ := by
      have : P.globalObj x - P.globalObj xStar ≤ ⟪P.globalGrad x, x - xStar⟫ := by
        rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at hconv; linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : ((K : ℝ) * η) ^ 2 * ‖P.globalGrad x‖ ^ 2 ≤
        ((K : ℝ) * η) * (P.globalObj x - P.globalObj xStar) := by
      have hm := mul_le_mul_of_nonneg_left hgn (sq_nonneg ((K : ℝ) * η))
      have hkh : 2 * ((K : ℝ) * η * H) ≤ 1 := by linarith [mul_comm (K : ℝ) η]
      have hid : ((K : ℝ) * η) ^ 2 * (2 * H * (P.globalObj x - P.globalObj xStar)) =
          (2 * ((K : ℝ) * η * H)) * (((K : ℝ) * η) * (P.globalObj x - P.globalObj xStar)) := by
        ring
      have hprod := mul_le_mul_of_nonneg_right hkh (mul_nonneg hγ0 hf0)
      rw [one_mul] at hprod; linarith
    linarith
  linarith

/-- General step-size rate for Large Mini-batch SGD (`0 < K`, `0 < R`, `0 < η`,
`η * (K * H) ≤ 1 / 2`). -/
theorem minibatchSGD_rate_of_stepsize (h : InProblemClassAt P H B σ xStar)
    {K R : ℕ} (hK : 0 < K) (hR : 0 < R) {η : ℝ} (hη : 0 < η)
    (hηKH : η * ((K : ℝ) * H) ≤ 1 / 2) :
    ∫ ω, (P.globalObj (minibatchSGDOutput P K R η ω) - P.globalObj xStar)
        ∂(P.histLaw (K * R)) ≤
      B ^ 2 / ((K : ℝ) * R * η) + η * σ ^ 2 / M := by
  have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp hR
  have : IsProbabilityMeasure (P.histLaw (K * R)) := h.isProbabilityMeasure_histLaw (K * R)
  have hm_out : Measurable (minibatchSGDOutput P K R η) := by
    have hm_sum : Measurable fun ω : SampleHist M 𝒵 (K * R) ↦
        ∑ r : Fin R, minibatchSGD P K η r.1 (histPrefix (Nat.mul_le_mul_left K r.2.le) ω) :=
      Finset.measurable_sum Finset.univ fun r _ ↦
        (h.measurable_and_integrable_minibatchSGD K η r.1).1.comp (measurable_histPrefix _)
    rw [funext (minibatchSGDOutput_def P K R η)]
    simpa only [finAvgVec_def] using
      measurable_const_smul_euclidean (Fintype.card (Fin R) : ℝ)⁻¹ hm_sum
  have hsq_out : Integrable (fun ω ↦ ‖minibatchSGDOutput P K R η ω‖ ^ 2) (P.histLaw (K * R)) := by
    have havg : Integrable (fun ω : SampleHist M 𝒵 (K * R) ↦
        finAvg (fun r : Fin R ↦
          ‖minibatchSGD P K η r.1 (histPrefix (Nat.mul_le_mul_left K r.2.le) ω)‖ ^ 2))
        (P.histLaw (K * R)) := by
      simp only [finAvg_def]
      refine (integrable_finsetSum Finset.univ fun (r : Fin R) _ ↦ ?_).const_mul _
      have : IsProbabilityMeasure (P.histLaw (K * r.1)) := h.isProbabilityMeasure_histLaw _
      exact h.integrable_comp_histPrefix (Nat.mul_le_mul_left K r.2.le)
        (h.measurable_and_integrable_minibatchSGD K η r.1).2
    refine havg.mono' (hm_out.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), minibatchSGDOutput_def]
    exact sq_norm_finAvgVec_le _
  have hout_int : Integrable
      (fun ω ↦ P.globalObj (minibatchSGDOutput P K R η ω) - P.globalObj xStar)
      (P.histLaw (K * R)) :=
    (h.integrable_comp_of_hasLipschitzGrad h.hasLipschitzGrad_globalObj hm_out hsq_out).sub
      (integrable_const _)
  let dRound : ℕ → ℝ := fun r ↦
    ∫ ω₀, (P.globalObj (minibatchSGD P K η r ω₀) - P.globalObj xStar) ∂(P.histLaw (K * r))
  let aRound : ℕ → ℝ := fun r ↦
    ∫ ω₀, ‖minibatchSGD P K η r ω₀ - xStar‖ ^ 2 ∂(P.histLaw (K * r))
  have hr_int : ∀ r : Fin R, Integrable (fun ω : SampleHist M 𝒵 (K * R) ↦
      P.globalObj (minibatchSGD P K η r.1 (histPrefix (Nat.mul_le_mul_left K r.2.le) ω)) -
        P.globalObj xStar) (P.histLaw (K * R)) := fun r ↦ by
    have : IsProbabilityMeasure (P.histLaw (K * r.1)) := h.isProbabilityMeasure_histLaw _
    exact h.integrable_comp_histPrefix (Nat.mul_le_mul_left K r.2.le)
      ((h.integrable_comp_of_hasLipschitzGrad h.hasLipschitzGrad_globalObj
        (h.measurable_and_integrable_minibatchSGD K η r.1).1
        (h.measurable_and_integrable_minibatchSGD K η r.1).2).sub (integrable_const _))
  have hjensen : ∫ ω, (P.globalObj (minibatchSGDOutput P K R η ω) - P.globalObj xStar)
        ∂(P.histLaw (K * R)) ≤ (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, dRound r := by
    have havg_int : Integrable (fun ω : SampleHist M 𝒵 (K * R) ↦
        finAvg (fun r : Fin R ↦
          P.globalObj (minibatchSGD P K η r.1 (histPrefix (Nat.mul_le_mul_left K r.2.le) ω)) -
            P.globalObj xStar)) (P.histLaw (K * R)) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum Finset.univ fun r _ ↦ hr_int r).const_mul _
    have hpt : ∀ ω, P.globalObj (minibatchSGDOutput P K R η ω) - P.globalObj xStar ≤
        finAvg (fun r : Fin R ↦
          P.globalObj (minibatchSGD P K η r.1 (histPrefix (Nat.mul_le_mul_left K r.2.le) ω)) -
            P.globalObj xStar) := fun ω ↦ by
      rw [minibatchSGDOutput_def, finAvg_sub, finAvg_const]
      linarith [convexOn_map_finAvgVec_le h.convexOn_globalObj
        (fun r : Fin R ↦ minibatchSGD P K η r.1 (histPrefix (Nat.mul_le_mul_left K r.2.le) ω))]
    calc
      ∫ ω, (P.globalObj (minibatchSGDOutput P K R η ω) - P.globalObj xStar) ∂(P.histLaw (K * R))
        ≤ ∫ ω, finAvg (fun r : Fin R ↦
            P.globalObj (minibatchSGD P K η r.1 (histPrefix (Nat.mul_le_mul_left K r.2.le) ω)) -
              P.globalObj xStar) ∂(P.histLaw (K * R)) := integral_mono hout_int havg_int hpt
      _ = (R : ℝ)⁻¹ * ∑ r : Fin R, dRound r.1 := by
          simp only [finAvg_def, Fintype.card_fin]
          rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ hr_int r]
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          have : IsProbabilityMeasure (P.histLaw (K * r.1)) := h.isProbabilityMeasure_histLaw _
          exact h.integral_comp_histPrefix _
            (((h.integrable_comp_of_hasLipschitzGrad h.hasLipschitzGrad_globalObj
              (h.measurable_and_integrable_minibatchSGD K η r.1).1
              (h.measurable_and_integrable_minibatchSGD K η r.1).2).sub
              (integrable_const _)).aestronglyMeasurable)
      _ = (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, dRound r := by
          rw [Fin.sum_univ_eq_sum_range dRound R]
  have hKη_pos : 0 < (K : ℝ) * η := mul_pos (Nat.cast_pos.mpr hK) hη
  have hstep : ∀ r : ℕ, dRound r ≤ (aRound r - aRound (r + 1)) / ((K : ℝ) * η) +
      η * σ ^ 2 / M := fun r ↦ by
    have hd := h.minibatchSGD_round_descent K hη.le hηKH r
    have hmul : ((K : ℝ) * η) * dRound r ≤
        ((K : ℝ) * η) * ((aRound r - aRound (r + 1)) / ((K : ℝ) * η) + η * σ ^ 2 / M) := by
      have hid : ((K : ℝ) * η) * ((aRound r - aRound (r + 1)) / ((K : ℝ) * η) + η * σ ^ 2 / M) =
          (aRound r - aRound (r + 1)) + (K : ℝ) * (η ^ 2 * σ ^ 2 / M) := by
        field_simp [hKη_pos.ne']
      rw [hid]; dsimp only [aRound, dRound]; linarith
    exact le_of_mul_le_mul_left hmul hKη_pos
  have hsum_le : ∑ r ∈ Finset.range R, dRound r ≤
      (aRound 0 - aRound R) / ((K : ℝ) * η) + (R : ℝ) * (η * σ ^ 2 / M) := by
    calc
      ∑ r ∈ Finset.range R, dRound r
        ≤ ∑ r ∈ Finset.range R, ((aRound r - aRound (r + 1)) / ((K : ℝ) * η) + η * σ ^ 2 / M) :=
          Finset.sum_le_sum fun r _ ↦ hstep r
      _ = (∑ r ∈ Finset.range R, (aRound r - aRound (r + 1))) / ((K : ℝ) * η) +
            (R : ℝ) * (η * σ ^ 2 / M) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ = (aRound 0 - aRound R) / ((K : ℝ) * η) + (R : ℝ) * (η * σ ^ 2 / M) := by
          rw [Finset.sum_range_sub' aRound R]
  have ha0 : aRound 0 ≤ B ^ 2 := by
    have : IsProbabilityMeasure (P.histLaw (K * 0)) := h.isProbabilityMeasure_histLaw (K * 0)
    have heq : aRound 0 = ‖xStar‖ ^ 2 := by
      simp [aRound, zero_sub, norm_neg, integral_const, probReal_univ]
    exact heq ▸ pow_le_pow_left₀ (norm_nonneg xStar) h.norm_xStar_le 2
  have haR : 0 ≤ aRound R := integral_nonneg fun _ ↦ sq_nonneg _
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  calc
    ∫ ω, (P.globalObj (minibatchSGDOutput P K R η ω) - P.globalObj xStar) ∂(P.histLaw (K * R))
      ≤ (R : ℝ)⁻¹ * ((aRound 0 - aRound R) / ((K : ℝ) * η) + (R : ℝ) * (η * σ ^ 2 / M)) :=
        hjensen.trans (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hR_pos.le))
    _ ≤ (R : ℝ)⁻¹ * (B ^ 2 / ((K : ℝ) * η) + (R : ℝ) * (η * σ ^ 2 / M)) := by
        gcongr; linarith
    _ = B ^ 2 / ((K : ℝ) * R * η) + η * σ ^ 2 / M := by field_simp [hR_pos.ne']

/-- **Large Mini-batch SGD Convergence Rate**: for any problem in
`\mathcal{P}^{H, B, \sigma}`, `0 < K`, `0 < R`, Algorithm 2 with `minibatchStepsize H B σ M K R`
achieves expected suboptimality at most
`2 * (H * B ^ 2 / R + σ * B / Real.sqrt (M * K * R))`. -/
theorem minibatchSGD_rate (h : InProblemClassAt P H B σ xStar) {K R : ℕ}
    (hK : 0 < K) (hR : 0 < R) :
    ∫ ω, (P.globalObj (minibatchSGDOutput P K R (minibatchStepsize H B σ M K R) ω) -
        P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
      2 * (H * B ^ 2 / R + σ * B / Real.sqrt ((M : ℝ) * K * R)) := by
  have hrhs_nonneg : 0 ≤ 2 * (H * B ^ 2 / R + σ * B / Real.sqrt ((M : ℝ) * K * R)) := by
    have hH0 := h.H_nonneg; have hB0 := h.B_nonneg; have hσ0 := h.sigma_nonneg
    positivity
  rcases eq_or_lt_of_le h.H_nonneg with hH0 | hH_pos
  · have hzero : (fun ω ↦ P.globalObj (minibatchSGDOutput P K R
        (minibatchStepsize H B σ M K R) ω) - P.globalObj xStar) = fun _ ↦ 0 := by
      ext ω; rw [h.globalObj_eq_xStar_of_H_eq_zero hH0.symm, sub_self]
    rw [hzero, integral_zero]; exact hrhs_nonneg
  rcases eq_or_lt_of_le h.B_nonneg with hB0 | hB_pos
  · have hxStar0 : xStar = 0 := norm_le_zero_iff.mp (hB0 ▸ h.norm_xStar_le)
    rcases eq_or_lt_of_le h.sigma_nonneg with hσ0 | hσ_pos
    · have hη_eq : minibatchStepsize H B σ M K R = 1 / (2 * (K : ℝ) * H) := by
        simp [minibatchStepsize_def, hH_pos, ← hσ0]
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      have hη_pos : 0 < minibatchStepsize H B σ M K R := by rw [hη_eq]; positivity
      have hηKH : minibatchStepsize H B σ M K R * ((K : ℝ) * H) ≤ 1 / 2 := by
        rw [hη_eq]; field_simp [hK_pos.ne', hH_pos.ne']; rfl
      have hrate := h.minibatchSGD_rate_of_stepsize hK hR hη_pos hηKH
      have hzero_rhs : B ^ 2 / ((K : ℝ) * R * minibatchStepsize H B σ M K R) +
          minibatchStepsize H B σ M K R * σ ^ 2 / M = 0 := by
        rw [← hB0, ← hσ0]; simp
      rw [hzero_rhs] at hrate
      exact hrate.trans hrhs_nonneg
    · have hη0 : minibatchStepsize H B σ M K R = 0 := by
        simp [hH_pos, hσ_pos, ← hB0]
      rw [hη0]; simp [← hB0, hxStar0]
  · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr h.M_pos
    set η := minibatchStepsize H B σ M K R
    rcases eq_or_lt_of_le h.sigma_nonneg with hσ0 | hσ_pos
    · have hη_eq : η = 1 / (2 * (K : ℝ) * H) := by
        simp [η, minibatchStepsize_def, hH_pos, ← hσ0]
      have hη_pos : 0 < η := by rw [hη_eq]; positivity
      have hηKH : η * ((K : ℝ) * H) ≤ 1 / 2 := by
        rw [hη_eq]; field_simp [hK_pos.ne', hH_pos.ne']; rfl
      have hrate := h.minibatchSGD_rate_of_stepsize hK hR hη_pos hηKH
      rw [hη_eq, ← hσ0] at hrate
      have hsimp : B ^ 2 / ((K : ℝ) * R * (1 / (2 * (K : ℝ) * H))) +
          1 / (2 * (K : ℝ) * H) * 0 ^ 2 / M = 2 * (H * B ^ 2 / R) := by
        field_simp [hK_pos.ne', hR_pos.ne', hH_pos.ne']; ring
      rw [hsimp] at hrate
      have hsub : 0 ≤ σ * B / Real.sqrt ((M : ℝ) * K * R) := by rw [← hσ0]; simp
      have hle_rhs : 2 * (H * B ^ 2 / (R : ℝ)) ≤
          2 * (H * B ^ 2 / R + σ * B / Real.sqrt ((M : ℝ) * K * R)) := by linarith
      exact (hrate.trans_eq' (by rw [hη_eq])).trans hle_rhs
    · have hη_eq : η = min (1 / (2 * (K : ℝ) * H))
          (B * Real.sqrt M / (σ * Real.sqrt ((K : ℝ) * R))) :=
        minibatchStepsize_of_pos M K R hH_pos hσ_pos
      have ht1_pos : 0 < 1 / (2 * (K : ℝ) * H) := by positivity
      have ht2_pos : 0 < B * Real.sqrt M / (σ * Real.sqrt ((K : ℝ) * R)) := by positivity
      have hη_pos : 0 < η := by rw [hη_eq]; exact lt_min ht1_pos ht2_pos
      have hη_le1 : η ≤ 1 / (2 * (K : ℝ) * H) := by rw [hη_eq]; exact min_le_left _ _
      have hη_le2 : η ≤ B * Real.sqrt M / (σ * Real.sqrt ((K : ℝ) * R)) := by
        rw [hη_eq]; exact min_le_right _ _
      have hηKH : η * ((K : ℝ) * H) ≤ 1 / 2 := by
        have hm := mul_le_mul_of_nonneg_right hη_le1 (by positivity : 0 ≤ (K : ℝ) * H)
        rwa [show 1 / (2 * (K : ℝ) * H) * ((K : ℝ) * H) = 1 / 2 by
          field_simp [hK_pos.ne', hH_pos.ne']] at hm
      have hrate := h.minibatchSGD_rate_of_stepsize hK hR hη_pos hηKH
      have hsqrt_MKR : Real.sqrt ((M : ℝ) * K * R) =
          Real.sqrt M * Real.sqrt ((K : ℝ) * R) := by
        rw [mul_assoc, Real.sqrt_mul hM_pos.le]
      have hinv_le : 1 / η ≤ 2 * (K : ℝ) * H +
          σ * Real.sqrt ((K : ℝ) * R) / (B * Real.sqrt M) := by
        rcases min_cases (1 / (2 * (K : ℝ) * H))
            (B * Real.sqrt M / (σ * Real.sqrt ((K : ℝ) * R))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hη_eq, hmin, one_div_one_div]
          linarith [show 0 ≤ σ * Real.sqrt ((K : ℝ) * R) / (B * Real.sqrt M) by positivity]
        · rw [hη_eq, hmin, one_div_div]
          linarith [show 0 ≤ 2 * (K : ℝ) * H by positivity]
      have hterm1 : B ^ 2 / ((K : ℝ) * R * η) ≤
          2 * H * B ^ 2 / R + σ * B / Real.sqrt ((M : ℝ) * K * R) := by
        have hrew : B ^ 2 / ((K : ℝ) * R * η) = (B ^ 2 / ((K : ℝ) * R)) * (1 / η) := by ring
        rw [hrew]
        have hm := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ B ^ 2 / ((K : ℝ) * R))
        refine hm.trans_eq ?_
        have hsqrtM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
        have hsqrtKR_ne : Real.sqrt ((K : ℝ) * R) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos hK_pos hR_pos)).ne'
        have hsqKR : Real.sqrt ((K : ℝ) * R) ^ 2 = (K : ℝ) * R :=
          Real.sq_sqrt (mul_nonneg hK_pos.le hR_pos.le)
        rw [hsqrt_MKR]
        field_simp [hK_pos.ne', hR_pos.ne', hB_pos.ne', hsqrtM_ne, hsqrtKR_ne]
        nlinarith [hsqKR]
      have hterm2 : η * σ ^ 2 / M ≤ σ * B / Real.sqrt ((M : ℝ) * K * R) := by
        have hm := mul_le_mul_of_nonneg_right hη_le2 (by positivity : 0 ≤ σ ^ 2 / M)
        refine (hm.trans_eq' (by ring)).trans_eq ?_
        have hsqrtM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
        have hsqrtKR_ne : Real.sqrt ((K : ℝ) * R) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos hK_pos hR_pos)).ne'
        have hsqM : Real.sqrt M ^ 2 = (M : ℝ) := Real.sq_sqrt hM_pos.le
        rw [hsqrt_MKR]
        field_simp [hM_pos.ne', hσ_pos.ne', hsqrtM_ne, hsqrtKR_ne]
        nlinarith [hsqM]
      have hsum_terms := add_le_add hterm1 hterm2
      have hid_rhs : 2 * H * B ^ 2 / (R : ℝ) + σ * B / Real.sqrt ((M : ℝ) * K * R) +
          σ * B / Real.sqrt ((M : ℝ) * K * R) =
          2 * (H * B ^ 2 / R + σ * B / Real.sqrt ((M : ℝ) * K * R)) := by ring
      linarith [hid_rhs]

end InProblemClassAt

/-- Existential `InProblemClass` version of `InProblemClassAt.minibatchSGD_rate`. -/
theorem InProblemClass.minibatchSGD_rate {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    (h : InProblemClass P H B σ) {K R : ℕ} (hK : 0 < K) (hR : 0 < R) :
    ∃ xStar : EuclideanSpace ℝ (Fin d), IsMinOn P.globalObj univ xStar ∧ ‖xStar‖ ≤ B ∧
      ∫ ω, (P.globalObj (minibatchSGDOutput P K R (minibatchStepsize H B σ M K R) ω) -
          P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
        2 * (H * B ^ 2 / R + σ * B / Real.sqrt ((M : ℝ) * K * R)) := by
  rw [inProblemClass_iff] at h
  rcases h with ⟨xStar, hx⟩
  exact ⟨xStar, hx.isMinOn, hx.norm_xStar_le, hx.minibatchSGD_rate hK hR⟩

end MinibatchSGD

/-! ### 3. Homogeneous Local SGD Single-Machine Comparison (Appendix B.4) -/

section HomogeneousBaseline

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Step-size `\eta = \min\{\frac{1}{2H}, \frac{B}{\sigma \sqrt{KR}}\}` from the Appendix B.4
homogeneous Local SGD comparison lemma, guarded against zero denominators. -/
def homogeneousStepsize (H B σ : ℝ) (K R : ℕ) : ℝ :=
  if 0 < H then
    let cap := 1 / (2 * H)
    if 0 < σ then min cap (B / (σ * Real.sqrt ((K : ℝ) * R))) else cap
  else 0

/-- Definitional formula for `homogeneousStepsize`. -/
theorem homogeneousStepsize_def (H B σ : ℝ) (K R : ℕ) :
    homogeneousStepsize H B σ K R =
      if 0 < H then
        let cap := 1 / (2 * H)
        if 0 < σ then min cap (B / (σ * Real.sqrt ((K : ℝ) * R))) else cap
      else 0 := by rfl

/-- In the generic positive regime (`0 < H`, `0 < σ`), `homogeneousStepsize` equals the literal
two-term minimum `\min\{\frac{1}{2H}, \frac{B}{\sigma \sqrt{KR}}\}`. -/
@[simp]
theorem homogeneousStepsize_of_pos {H B σ : ℝ} (K R : ℕ) (hH : 0 < H) (hσ : 0 < σ) :
    homogeneousStepsize H B σ K R =
      min (1 / (2 * H)) (B / (σ * Real.sqrt ((K : ℝ) * R))) := by
  simp [homogeneousStepsize_def, hH, hσ]

namespace InHomogeneousClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- Under homogeneity, every client objective `P.F m` coincides with `P.globalObj`. -/
theorem F_eq_globalObj (h : InHomogeneousClassAt P H B σ xStar) (m : Fin M)
    (x : EuclideanSpace ℝ (Fin d)) : P.F m x = P.globalObj x := by
  have hP : InProblemClassAt P H B σ xStar := (inHomogeneousClassAt_iff.mp h).1
  have : Nonempty (Fin M) := hP.nonempty_finM
  rw [ProblemInstance.globalObj_def]
  have hconst : (fun n : Fin M ↦ P.F n x) = fun _ : Fin M ↦ P.F m x := by
    ext n; exact congr_fun (h.F_eq n m) x
  rw [hconst, finAvg_const]

/-- **Appendix B.4 Lemma** (`neurips_2026.tex`, lines 1241–1246): for problems in
`\mathcal{P}_{\mathrm{hom}}^{H, B, \sigma}`, Local SGD with `homogeneousStepsize H B σ K R` is
never worse than single-machine SGD:
`\mathbb{E}[F(\hat{x}^{\mathrm{Local\text{-}SGD}}) - F(x^\star)] ≤
  2 * (H * B ^ 2 / (K * R) + σ * B / Real.sqrt (K * R))`. -/
theorem localSGD_single_machine_rate (h : InHomogeneousClassAt P H B σ xStar)
    {K R : ℕ} (hK : 0 < K) (hR : 0 < R) :
    ∫ ω, (P.globalObj (localSGDOutput P K R (homogeneousStepsize H B σ K R) ω) -
        P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
      2 * (H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R)) := by
  have hP : InProblemClassAt P H B σ xStar := (inHomogeneousClassAt_iff.mp h).1
  have hrhs_nonneg : 0 ≤ 2 * (H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R)) := by
    have := hP.H_nonneg; have := hP.B_nonneg; have := hP.sigma_nonneg; positivity
  rcases eq_or_lt_of_le hP.H_nonneg with hH0 | hH_pos
  · have hzero : (fun ω ↦ P.globalObj (localSGDOutput P K R (homogeneousStepsize H B σ K R) ω) -
        P.globalObj xStar) = fun _ ↦ 0 := by
      ext ω; rw [hP.globalObj_eq_xStar_of_H_eq_zero hH0.symm, sub_self]
    rw [hzero, integral_zero]; exact hrhs_nonneg
  have hstep_rec : ∀ {η : ℝ}, 0 < η → η * H ≤ 1 / 2 → ∀ t : ℕ,
      seqD P K η xStar t ≤ (seqB P K η xStar t - seqB P K η xStar (t + 1)) / η + η * σ ^ 2 := by
    intro η hη hηH t
    have : Nonempty (Fin M) := hP.nonempty_finM
    have : IsProbabilityMeasure P.stepLaw := hP.isProbabilityMeasure_stepLaw
    have : IsProbabilityMeasure (P.histLaw t) := hP.isProbabilityMeasure_histLaw t
    have : IsProbabilityMeasure (P.histLaw (t + 1)) := hP.isProbabilityMeasure_histLaw (t + 1)
    have htent_int : ∀ m : Fin M, Integrable (fun ω' : SampleHist M 𝒵 (t + 1) ↦
        ‖tentativeLocalSGD P K η t (histInit ω') (histLast ω') m - xStar‖ ^ 2)
        (P.histLaw (t + 1)) := fun m ↦ by
      have hx : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦ localSGD P K η t (histInit ω') m :=
        (hP.measurable_localSGD K η t m).comp measurable_histInit
      have hz : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦ histLast ω' m :=
        (measurable_pi_apply m).comp measurable_histLast
      have hm_tent : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦
          tentativeLocalSGD P K η t (histInit ω') (histLast ω') m := by
        simp only [tentativeLocalSGD_def]
        exact hx.sub
          (measurable_const_smul_euclidean η (hP.measurable_gradLoss.comp (hx.prodMk hz)))
      have hcond : ∀ ω : SampleHist M 𝒵 t, Integrable (fun z ↦
          ‖tentativeLocalSGD P K η t ω z m - xStar‖ ^ 2) P.stepLaw := fun ω ↦ by
        let x := localSGD P K η t ω m
        have hgl_meas : Measurable fun z : StepSample M 𝒵 ↦ η • P.gradLoss x (z m) :=
          measurable_const_smul_euclidean η
            ((hP.measurable_gradLoss_at x).comp (measurable_pi_apply m))
        have hgl_sq : Integrable (fun z : StepSample M 𝒵 ↦ ‖η • P.gradLoss x (z m)‖ ^ 2)
            P.stepLaw := by
          have heq : (fun z : StepSample M 𝒵 ↦ ‖η • P.gradLoss x (z m)‖ ^ 2) =
              fun z ↦ η ^ 2 * ‖P.gradLoss x (z m)‖ ^ 2 := by ext z; simp [norm_smul, mul_pow]
          rw [heq]
          exact (hP.integrable_stepLaw_eval m (hP.integrable_gradLoss_norm_sq m x)).const_mul _
        refine (integrable_norm_sub_sq hgl_meas hgl_sq (x - xStar)).congr
          (Filter.Eventually.of_forall fun z ↦ ?_)
        simp only [tentativeLocalSGD_def, x]
        rw [← norm_neg]; congr 2; abel
      let W : SampleHist M 𝒵 t → ℝ := fun ω ↦
        ‖localSGD P K η t ω m - xStar‖ ^ 2 + η ^ 2 * σ ^ 2
      have hW_int : Integrable W (P.histLaw t) :=
        (hP.integrable_norm_localSGD_sub_sq K η t m xStar).add (integrable_const (η ^ 2 * σ ^ 2))
      refine hP.integrable_histLaw_succ_of_le ((hm_tent.sub measurable_const).norm.pow_const 2)
        (fun ω ↦ by simpa only [histInit_histSnoc, histLast_histSnoc] using hcond ω)
        hW_int fun ω ↦ ?_
      let x := localSGD P K η t ω m
      have hrew : (fun z ↦ ‖‖tentativeLocalSGD P K η t (histInit (histSnoc ω z))
            (histLast (histSnoc ω z)) m - xStar‖ ^ 2‖) =
          fun z ↦ (‖x - xStar‖ ^ 2 - 2 * η * ⟪P.gradLoss x (z m), x - xStar⟫) +
            η ^ 2 * ‖P.gradLoss x (z m)‖ ^ 2 := by
        ext z
        simp only [histInit_histSnoc, histLast_histSnoc, tentativeLocalSGD_def,
          Real.norm_of_nonneg (sq_nonneg _)]
        have hs : x - η • P.gradLoss x (z m) - xStar = (x - xStar) - η • P.gradLoss x (z m) := by
          abel
        rw [hs, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
          real_inner_smul_right, real_inner_comm (x - xStar)]
        ring
      have hinn_z : Integrable (fun z : StepSample M 𝒵 ↦ 2 * η * ⟪P.gradLoss x (z m), x - xStar⟫)
          P.stepLaw :=
        ((innerSL ℝ (x - xStar)).integrable_comp
          (hP.integrable_stepLaw_eval m (hP.integrable_gradLoss m x))).const_mul (2 * η) |>.congr
          (Filter.Eventually.of_forall fun z ↦ by
            change 2 * η * ⟪x - xStar, P.gradLoss x (z m)⟫ = 2 * η * ⟪P.gradLoss x (z m), x - xStar⟫
            rw [real_inner_comm])
      have hsq_z : Integrable (fun z : StepSample M 𝒵 ↦ η ^ 2 * ‖P.gradLoss x (z m)‖ ^ 2)
          P.stepLaw :=
        (hP.integrable_stepLaw_eval m (hP.integrable_gradLoss_norm_sq m x)).const_mul (η ^ 2)
      rw [hrew,
        integral_add (f := fun z ↦ ‖x - xStar‖ ^ 2 - 2 * η * ⟪P.gradLoss x (z m), x - xStar⟫)
          ((integrable_const _).sub hinn_z) hsq_z,
        integral_sub (f := fun _ ↦ ‖x - xStar‖ ^ 2) (integrable_const _) hinn_z,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        integral_inner_const_right (hP.integrable_stepLaw_eval m (hP.integrable_gradLoss m x)),
        hP.integral_stepLaw_eval m (hP.measurable_gradLoss_at x).aestronglyMeasurable,
        hP.unbiased m x,
        hP.integral_stepLaw_eval m
          (((hP.measurable_gradLoss_at x).norm.pow_const 2).aestronglyMeasurable)]
      have hsec := hP.second_moment_le m x
      have hfg := h.gradF_eq_globalGrad m x
      have hconv := hP.convexOn_globalObj.add_inner_le_of_hasFDerivAt
        (hP.hasLipschitzGrad_globalObj.hasFDerivAt x) xStar
      have hgn := hP.norm_globalGrad_sq_le x
      have hf0 := hP.sub_globalObj_xStar_nonneg x
      rw [hfg] at hsec ⊢
      have h1 : P.globalObj x - P.globalObj xStar ≤ ⟪P.globalGrad x, x - xStar⟫ := by
        rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at hconv; linarith
      have h2 : η ^ 2 * ‖P.globalGrad x‖ ^ 2 ≤ η * (P.globalObj x - P.globalObj xStar) := by
        have hm := mul_le_mul_of_nonneg_left hgn (sq_nonneg η)
        have hcoef : η ^ 2 * (2 * H) ≤ η := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hcoef hf0]
      dsimp only [W, x]
      nlinarith [mul_le_mul_of_nonneg_left hsec (sq_nonneg η),
        mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * η)]
    have hB_succ : seqB P K η xStar (t + 1) ≤
        finAvg (fun m : Fin M ↦ ∫ ω',
          ‖tentativeLocalSGD P K η t (histInit ω') (histLast ω') m - xStar‖ ^ 2
            ∂(P.histLaw (t + 1))) := by
      rw [seqB_def]
      by_cases hmod : (t + 1) % K = 0
      · have hsum_int : Integrable (fun ω' ↦ finAvg (fun n : Fin M ↦
            ‖tentativeLocalSGD P K η t (histInit ω') (histLast ω') n - xStar‖ ^ 2))
            (P.histLaw (t + 1)) := by
          simp only [finAvg_def]
          exact (integrable_finsetSum Finset.univ fun n _ ↦ htent_int n).const_mul _
        have hpt : ∀ (m : Fin M) (ω' : SampleHist M 𝒵 (t + 1)),
            ‖localSGD P K η (t + 1) ω' m - xStar‖ ^ 2 ≤
              finAvg (fun n : Fin M ↦
                ‖tentativeLocalSGD P K η t (histInit ω') (histLast ω') n - xStar‖ ^ 2) :=
          fun m ω' ↦ by
            have hdiff : localSGD P K η (t + 1) ω' m - xStar =
                finAvgVec (fun n : Fin M ↦
                  tentativeLocalSGD P K η t (histInit ω') (histLast ω') n - xStar) := by
              rw [localSGD_succ_of_mod_eq_zero P η hmod ω' m, finAvgVec_sub, finAvgVec_const]
            rw [hdiff]
            exact sq_norm_finAvgVec_le _
        have hm_le : ∀ m : Fin M,
            ∫ ω', ‖localSGD P K η (t + 1) ω' m - xStar‖ ^ 2 ∂(P.histLaw (t + 1)) ≤
              finAvg (fun n : Fin M ↦ ∫ ω',
                ‖tentativeLocalSGD P K η t (histInit ω') (histLast ω') n - xStar‖ ^ 2
                  ∂(P.histLaw (t + 1))) := fun m ↦ by
          refine (integral_mono (hP.integrable_norm_localSGD_sub_sq K η (t + 1) m xStar)
            hsum_int (hpt m)).trans_eq ?_
          simp only [finAvg_def]
          rw [integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ htent_int n]
        exact finAvg_le_of_forall_le hm_le
      · refine finAvg_mono fun m ↦ le_of_eq (integral_congr_ae
          (Filter.Eventually.of_forall fun ω' ↦ ?_))
        dsimp only; rw [localSGD_succ_of_mod_ne_zero P η hmod ω' m]
    have hm_tower : ∀ m : Fin M,
        ∫ ω', ‖tentativeLocalSGD P K η t (histInit ω') (histLast ω') m - xStar‖ ^ 2
            ∂(P.histLaw (t + 1)) ≤
          ∫ ω, ‖localSGD P K η t ω m - xStar‖ ^ 2 ∂(P.histLaw t) -
            η * ∫ ω, (P.globalObj (localSGD P K η t ω m) - P.globalObj xStar) ∂(P.histLaw t) +
            η ^ 2 * σ ^ 2 := fun m ↦ by
      have htower := hP.integral_histLaw_succ (htent_int m)
      rw [htower.2]
      have hf_m_int : Integrable
          (fun ω ↦ P.globalObj (localSGD P K η t ω m) - P.globalObj xStar) (P.histLaw t) := by
        simpa only [h.F_eq_globalObj m] using hP.integrable_F_localSGD_sub K η t m
      have hmaj_int : Integrable (fun ω ↦
          (‖localSGD P K η t ω m - xStar‖ ^ 2 -
            η * (P.globalObj (localSGD P K η t ω m) - P.globalObj xStar)) +
          η ^ 2 * σ ^ 2) (P.histLaw t) :=
        ((hP.integrable_norm_localSGD_sub_sq K η t m xStar).sub
          (hf_m_int.const_mul η)).add (integrable_const (η ^ 2 * σ ^ 2))
      refine (integral_mono htower.1 hmaj_int fun ω ↦ ?_).trans_eq ?_
      · let x := localSGD P K η t ω m
        have hrew : (fun z ↦ ‖tentativeLocalSGD P K η t (histInit (histSnoc ω z))
              (histLast (histSnoc ω z)) m - xStar‖ ^ 2) =
            fun z ↦ (‖x - xStar‖ ^ 2 - 2 * η * ⟪P.gradLoss x (z m), x - xStar⟫) +
              η ^ 2 * ‖P.gradLoss x (z m)‖ ^ 2 := by
          ext z
          simp only [histInit_histSnoc, histLast_histSnoc, tentativeLocalSGD_def]
          have hs : x - η • P.gradLoss x (z m) - xStar = (x - xStar) - η • P.gradLoss x (z m) :=
            by abel
          rw [hs, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
            real_inner_smul_right, real_inner_comm (x - xStar)]
          ring
        have hinn_z : Integrable
            (fun z : StepSample M 𝒵 ↦ 2 * η * ⟪P.gradLoss x (z m), x - xStar⟫) P.stepLaw :=
          ((innerSL ℝ (x - xStar)).integrable_comp
            (hP.integrable_stepLaw_eval m (hP.integrable_gradLoss m x))).const_mul (2 * η) |>.congr
            (Filter.Eventually.of_forall fun z ↦ by
              change 2 * η * ⟪x - xStar, P.gradLoss x (z m)⟫ =
                2 * η * ⟪P.gradLoss x (z m), x - xStar⟫
              rw [real_inner_comm])
        have hsq_z : Integrable (fun z : StepSample M 𝒵 ↦ η ^ 2 * ‖P.gradLoss x (z m)‖ ^ 2)
            P.stepLaw :=
          (hP.integrable_stepLaw_eval m (hP.integrable_gradLoss_norm_sq m x)).const_mul (η ^ 2)
        rw [hrew,
          integral_add (f := fun z ↦ ‖x - xStar‖ ^ 2 - 2 * η * ⟪P.gradLoss x (z m), x - xStar⟫)
            ((integrable_const _).sub hinn_z) hsq_z,
          integral_sub (f := fun _ ↦ ‖x - xStar‖ ^ 2) (integrable_const _) hinn_z,
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
          integral_inner_const_right (hP.integrable_stepLaw_eval m (hP.integrable_gradLoss m x)),
          hP.integral_stepLaw_eval m (hP.measurable_gradLoss_at x).aestronglyMeasurable,
          hP.unbiased m x,
          hP.integral_stepLaw_eval m
            (((hP.measurable_gradLoss_at x).norm.pow_const 2).aestronglyMeasurable)]
        have hsec := hP.second_moment_le m x
        rw [h.gradF_eq_globalGrad m x] at hsec ⊢
        have hconv := hP.convexOn_globalObj.add_inner_le_of_hasFDerivAt
          (hP.hasLipschitzGrad_globalObj.hasFDerivAt x) xStar
        have hgn := hP.norm_globalGrad_sq_le x
        have hf0 := hP.sub_globalObj_xStar_nonneg x
        have h1 : P.globalObj x - P.globalObj xStar ≤ ⟪P.globalGrad x, x - xStar⟫ := by
          rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at hconv; linarith
        have h2 : η ^ 2 * ‖P.globalGrad x‖ ^ 2 ≤ η * (P.globalObj x - P.globalObj xStar) := by
          have hm := mul_le_mul_of_nonneg_left hgn (sq_nonneg η)
          have hcoef : η ^ 2 * (2 * H) ≤ η := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hcoef hf0]
        change _ ≤ (‖x - xStar‖ ^ 2 - η * (P.globalObj x - P.globalObj xStar)) + η ^ 2 * σ ^ 2
        nlinarith [mul_le_mul_of_nonneg_left hsec (sq_nonneg η),
          mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * η)]
      · rw [integral_add
            (f := fun ω ↦ ‖localSGD P K η t ω m - xStar‖ ^ 2 -
              η * (P.globalObj (localSGD P K η t ω m) - P.globalObj xStar))
            (g := fun _ ↦ η ^ 2 * σ ^ 2)
            ((hP.integrable_norm_localSGD_sub_sq K η t m xStar).sub (hf_m_int.const_mul η))
            (integrable_const _),
          integral_sub (f := fun ω ↦ ‖localSGD P K η t ω m - xStar‖ ^ 2)
            (hP.integrable_norm_localSGD_sub_sq K η t m xStar) (hf_m_int.const_mul η),
          integral_const_mul, integral_const, probReal_univ, one_smul]
    have havg_tower := hB_succ.trans (finAvg_mono hm_tower)
    rw [finAvg_add, finAvg_sub, finAvg_const, finAvg_const_mul,
      ← seqB_def, ← seqE_def] at havg_tower
    have hD_le_E : seqD P K η xStar t ≤ seqE P K η xStar t := by
      rw [seqD_def, seqE_def]
      have hf_m_int : ∀ m : Fin M, Integrable
          (fun ω ↦ P.globalObj (localSGD P K η t ω m) - P.globalObj xStar) (P.histLaw t) :=
        fun m ↦ by simpa only [h.F_eq_globalObj m] using hP.integrable_F_localSGD_sub K η t m
      have havg_int : Integrable (fun ω ↦ finAvg (fun m : Fin M ↦
          P.globalObj (localSGD P K η t ω m) - P.globalObj xStar)) (P.histLaw t) := by
        simp only [finAvg_def]
        exact (integrable_finsetSum Finset.univ fun m _ ↦ hf_m_int m).const_mul _
      refine (integral_mono (hP.integrable_globalObj_ghostIter_sub K η t)
        havg_int fun ω ↦ ?_).trans_eq ?_
      · rw [ghostIter_def, finAvg_sub, finAvg_const]
        linarith [convexOn_map_finAvgVec_le hP.convexOn_globalObj (localSGD P K η t ω)]
      · simp only [finAvg_def]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hf_m_int m]
    have hmul : η * seqD P K η xStar t ≤
        η * ((seqB P K η xStar t - seqB P K η xStar (t + 1)) / η + η * σ ^ 2) := by
      have hid : η * ((seqB P K η xStar t - seqB P K η xStar (t + 1)) / η + η * σ ^ 2) =
          (seqB P K η xStar t - seqB P K η xStar (t + 1)) + η ^ 2 * σ ^ 2 := by
        field_simp [hη.ne']
      rw [hid]; nlinarith
    exact le_of_mul_le_mul_left hmul hη
  have hKR_pos : 0 < K * R := Nat.mul_pos hK hR
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have htelescope : ∀ {η : ℝ}, 0 < η → η * H ≤ 1 / 2 →
      ∫ ω, (P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
        B ^ 2 / ((K : ℝ) * R * η) + η * σ ^ 2 := fun {η} hη hηH ↦ by
    have hj := hP.integral_globalObj_localSGDOutput_sub_le hKR_pos η
    have hsum : ∑ t ∈ Finset.range (K * R), seqD P K η xStar t ≤
        (seqB P K η xStar 0 - seqB P K η xStar (K * R)) / η + (K * R : ℝ) * (η * σ ^ 2) := by
      calc
        ∑ t ∈ Finset.range (K * R), seqD P K η xStar t
          ≤ ∑ t ∈ Finset.range (K * R),
              ((seqB P K η xStar t - seqB P K η xStar (t + 1)) / η + η * σ ^ 2) :=
            Finset.sum_le_sum fun t _ ↦ hstep_rec hη hηH t
        _ = (seqB P K η xStar 0 - seqB P K η xStar (K * R)) / η + (K * R : ℝ) * (η * σ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_range_sub' _ (K * R),
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    have hb0 := (hP.seqB_zero K η).2
    have hbT := seqB_nonneg P K η xStar (K * R)
    calc
      ∫ ω, (P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar) ∂(P.histLaw (K * R))
        ≤ ((K * R : ℝ)⁻¹) * ((B ^ 2 - 0) / η + (K * R : ℝ) * (η * σ ^ 2)) := by
          refine hj.trans (mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity))
          gcongr
      _ = B ^ 2 / ((K : ℝ) * R * η) + η * σ ^ 2 := by
          field_simp [hK_pos.ne', hR_pos.ne', hη.ne']; ring
  rcases eq_or_lt_of_le hP.B_nonneg with hB0 | hB_pos
  · have hxStar0 : xStar = 0 := norm_le_zero_iff.mp (hB0 ▸ hP.norm_xStar_le)
    rcases eq_or_lt_of_le hP.sigma_nonneg with hσ0 | hσ_pos
    · have hη_eq : homogeneousStepsize H B σ K R = 1 / (2 * H) := by
        simp [homogeneousStepsize_def, hH_pos, ← hσ0]
      have hη_pos : 0 < homogeneousStepsize H B σ K R := by rw [hη_eq]; positivity
      have hηH : homogeneousStepsize H B σ K R * H ≤ 1 / 2 := by
        rw [hη_eq]; field_simp [hH_pos.ne']; rfl
      have hr := htelescope hη_pos hηH
      have hzero_rhs : B ^ 2 / ((K : ℝ) * R * homogeneousStepsize H B σ K R) +
          homogeneousStepsize H B σ K R * σ ^ 2 = 0 := by
        rw [← hB0, ← hσ0]; simp
      rw [hzero_rhs] at hr; exact hr.trans hrhs_nonneg
    · have hη0 : homogeneousStepsize H B σ K R = 0 := by
        simp [hH_pos, hσ_pos, ← hB0]
      rw [hη0]; simp [← hB0, hxStar0]
  · set η := homogeneousStepsize H B σ K R
    rcases eq_or_lt_of_le hP.sigma_nonneg with hσ0 | hσ_pos
    · have hη_eq : η = 1 / (2 * H) := by simp [η, homogeneousStepsize_def, hH_pos, ← hσ0]
      have hη_pos : 0 < η := by rw [hη_eq]; positivity
      have hηH : η * H ≤ 1 / 2 := by rw [hη_eq]; field_simp [hH_pos.ne']; rfl
      have hr := htelescope hη_pos hηH
      rw [hη_eq, ← hσ0] at hr
      have hsimp : B ^ 2 / ((K : ℝ) * R * (1 / (2 * H))) + 1 / (2 * H) * 0 ^ 2 =
          2 * (H * B ^ 2 / ((K : ℝ) * R)) := by
        field_simp [hK_pos.ne', hR_pos.ne', hH_pos.ne']; ring
      rw [hsimp] at hr
      have : 0 ≤ σ * B / Real.sqrt ((K : ℝ) * R) := by rw [← hσ0]; simp
      have hle_rhs : 2 * (H * B ^ 2 / ((K : ℝ) * R)) ≤
          2 * (H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R)) := by linarith
      exact (hr.trans_eq' (by rw [hη_eq])).trans hle_rhs
    · have hη_eq : η = min (1 / (2 * H)) (B / (σ * Real.sqrt ((K : ℝ) * R))) :=
        homogeneousStepsize_of_pos K R hH_pos hσ_pos
      have hη_pos : 0 < η := by rw [hη_eq]; exact lt_min (by positivity) (by positivity)
      have hη_le1 : η ≤ 1 / (2 * H) := by rw [hη_eq]; exact min_le_left _ _
      have hη_le2 : η ≤ B / (σ * Real.sqrt ((K : ℝ) * R)) := by rw [hη_eq]; exact min_le_right _ _
      have hηH : η * H ≤ 1 / 2 := by
        have hm := mul_le_mul_of_nonneg_right hη_le1 hH_pos.le
        rwa [show 1 / (2 * H) * H = 1 / 2 by field_simp [hH_pos.ne']] at hm
      have hr := htelescope hη_pos hηH
      have hinv : 1 / η ≤ 2 * H + σ * Real.sqrt ((K : ℝ) * R) / B := by
        rcases min_cases (1 / (2 * H)) (B / (σ * Real.sqrt ((K : ℝ) * R))) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hη_eq, hm, one_div_one_div]
          linarith [show 0 ≤ σ * Real.sqrt ((K : ℝ) * R) / B by positivity]
        · rw [hη_eq, hm, one_div_div]
          linarith [show 0 ≤ 2 * H by positivity]
      have ht1 : B ^ 2 / ((K : ℝ) * R * η) ≤
          2 * H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R) := by
        rw [show B ^ 2 / ((K : ℝ) * R * η) = (B ^ 2 / ((K : ℝ) * R)) * (1 / η) by ring]
        refine (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq ?_
        have hsqrt_ne : Real.sqrt ((K : ℝ) * R) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos hK_pos hR_pos)).ne'
        have hsq : Real.sqrt ((K : ℝ) * R) ^ 2 = (K : ℝ) * R :=
          Real.sq_sqrt (mul_nonneg hK_pos.le hR_pos.le)
        field_simp [hK_pos.ne', hR_pos.ne', hB_pos.ne', hsqrt_ne]
        nlinarith [hsq]
      have ht2 : η * σ ^ 2 ≤ σ * B / Real.sqrt ((K : ℝ) * R) := by
        refine (mul_le_mul_of_nonneg_right hη_le2 (sq_nonneg σ)).trans_eq ?_
        have hsqrt_ne : Real.sqrt ((K : ℝ) * R) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos hK_pos hR_pos)).ne'
        field_simp [hσ_pos.ne', hsqrt_ne]
      have hsum_terms := add_le_add ht1 ht2
      have hid_rhs : 2 * H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R) +
          σ * B / Real.sqrt ((K : ℝ) * R) =
          2 * (H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R)) := by ring
      linarith [hid_rhs]

end InHomogeneousClassAt

/-- Existential `InHomogeneousClass` version of
`InHomogeneousClassAt.localSGD_single_machine_rate`. -/
theorem InHomogeneousClass.localSGD_single_machine_rate {P : ProblemInstance M d 𝒵} {H B σ : ℝ}
    (h : InHomogeneousClass P H B σ) {K R : ℕ} (hK : 0 < K) (hR : 0 < R) :
    ∃ xStar : EuclideanSpace ℝ (Fin d), IsMinOn P.globalObj univ xStar ∧ ‖xStar‖ ≤ B ∧
      ∫ ω, (P.globalObj (localSGDOutput P K R (homogeneousStepsize H B σ K R) ω) -
          P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
        2 * (H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R)) := by
  rw [inHomogeneousClass_iff] at h
  rcases h with ⟨xStar, hx⟩
  have hP : InProblemClassAt P H B σ xStar := (inHomogeneousClassAt_iff.mp hx).1
  exact ⟨xStar, hP.isMinOn, hP.norm_xStar_le, hx.localSGD_single_machine_rate hK hR⟩

end HomogeneousBaseline

end Papers.arxiv_2607_14731

end
