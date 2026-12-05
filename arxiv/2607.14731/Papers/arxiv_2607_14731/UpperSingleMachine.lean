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

public import Papers.arxiv_2607_14731.UpperConsensusBounds

import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Single-Machine-Style Local SGD Upper Bounds (`\mathcal{P}^{H, B, \sigma}_{\zeta_\star, \tau}`)

This module formalizes the single-machine-mimicking Local SGD upper bound analysis from
`arXiv:2607.14731v1`, proved under standard Lean axioms:
* Lemmas 11 and 12 (horizon heterogeneity and consensus bounds via `B_{\max}`), together with an
  explicit counterexample showing why the literal Lemma 12 statement requires `η * H ≤ 2` and
  the sharp repaired statement under `η * H ≤ 2`;
* Lemma 13 (`descent_seqB_seqD`), the coupled one-step descent recursion for `D(t) + R(t)` and
  iterate variance recursion for `B(t + 1)` under `0 < η` and `η * H ≤ 1 / 4`;
* The tuned step-size `singleMachineStepsize`, Lemma 14 (`maxB_maxV_maxC_le`), and Theorems 2 and 7
  (`localSGD_singlemachine_rate`) with explicit constant `13`.

## Main declarations

* `Papers.arxiv_2607_14731.InZetaStarTauClassAt.maxV_le_of_maxB`: horizon heterogeneity bound
  via `maxB` (Lemma 11).
* `Papers.arxiv_2607_14731.exists_counterexample_lemma12`,
  `Papers.arxiv_2607_14731.InZetaStarTauClassAt.maxC_le_of_maxB`: counterexample to the
  unconditioned Lemma 12 statement and repaired consensus bound under `η * H ≤ 2`
  (Lemma 12).
* `Papers.arxiv_2607_14731.InProblemClassAt.descent_seqB_seqD`: coupled one-step descent and
  iterate recursion for `B(t)` and `D(t) + R(t)` (Lemma 13).
* `Papers.arxiv_2607_14731.singleMachineStepsize`,
  `Papers.arxiv_2607_14731.InZetaStarTauClassAt.maxB_maxV_maxC_le`,
  `Papers.arxiv_2607_14731.InZetaStarTauClassAt.localSGD_singlemachine_rate`,
  `Papers.arxiv_2607_14731.InZetaStarTauClass.localSGD_singlemachine_rate`: tuned step-size,
  trajectory boundedness (Lemma 14), and
  single-machine-style Local SGD convergence rate (Theorems 2 and 7).

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):
* Section 3.2 (`\label{thm:lsgd_singlemachine_informal}`, lines 758–763):
  `InZetaStarTauClass.localSGD_singlemachine_rate`.
* Appendix C (`\label{lem:bound_V_max_through_B_max}`, lines
  1409–1655): `maxV_le_of_maxB`, `exists_counterexample_lemma12`, `maxC_le_of_maxB`,
  `descent_seqB_seqD`, `maxB_maxV_maxC_le`.
* Appendix D (`\label{thm:lsgd_singlemachine_new}`, lines 1686–1703, 1737–1784):
  `singleMachineStepsize`, `InZetaStarTauClassAt.localSGD_singlemachine_rate`.

## Formalization Notes

Lemma 12 (`\label{lem:bound_C_max_through_B_max}`, `neurips_2026.tex`, lines 1427–1435) omits the
step-size restriction `η ≤ 2 / H` (`η * H ≤ 2`) inherited from Lemma 7. For `H = 2`, `B = 1`, `σ
= 0`, `ζStar = 1`, `τ = 0`,
`K = 3`, `R = 1`, and `η = 100`, `seqC P 3 100 2 = 392040000 > 540000`. See
`exists_counterexample_lemma12` and the repaired bound `InZetaStarTauClassAt.maxC_le_of_maxB`.
-/

public section

noncomputable section

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2607_14731

/-! ### 1. Horizon Heterogeneity and Consensus Bounds via `B_{\max}` (Lemmas 11 & 12) -/

section MaxBRelations

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

namespace InZetaStarTauClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- **Lemma 11** (`\label{lem:bound_V_max_through_B_max}`, `neurips_2026.tex`, lines 1409–1425):
`maxV P K R η ≤ 2 * τ ^ 2 * maxB P K R η xStar + 2 * ζStar ^ 2`. -/
theorem maxV_le_of_maxB (h : InZetaStarTauClassAt P H B σ ζStar τ xStar)
    (K R : ℕ) (η : ℝ) :
    maxV P K R η ≤ 2 * τ ^ 2 * maxB P K R η xStar + 2 * ζStar ^ 2 := by
  have hP := (inZetaStarTauClassAt_iff.mp h).1
  have h1 := h.maxV_le K R η
  have h2 := (hP.maxA_and_maxC_le_maxB K R η).1
  nlinarith [sq_nonneg τ]

/-- **Repaired Lemma 12** (`\label{lem:bound_C_max_through_B_max}`, `neurips_2026.tex`, lines
1427–1435): under `1 ≤ K`, `0 ≤ η`, and the step-size bound `η * H ≤ 2` inherited from Lemma 7,
`maxC P K R η ≤ 6 * η ^ 2 * K ^ 2 * τ ^ 2 * maxB P K R η xStar + 6 * η ^ 2 * K ^ 2 * ζStar ^ 2
+ 3 * η ^ 2 * K * σ ^ 2`. -/
theorem maxC_le_of_maxB (h : InZetaStarTauClassAt P H B σ ζStar τ xStar)
    {K R : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 ≤ η) (hηH : η * H ≤ 2) :
    maxC P K R η ≤
      6 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 * maxB P K R η xStar +
        6 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 + 3 * η ^ 2 * K * σ ^ 2 := by
  have hP := (inZetaStarTauClassAt_iff.mp h).1
  have hC := hP.maxC_le_of_maxV (R := R) hK hη0 hηH
  have hV := h.maxV_le_of_maxB K R η
  have hmul : 3 * η ^ 2 * (K : ℝ) ^ 2 * maxV P K R η ≤
      3 * η ^ 2 * (K : ℝ) ^ 2 * (2 * τ ^ 2 * maxB P K R η xStar + 2 * ζStar ^ 2) :=
    mul_le_mul_of_nonneg_left hV (by positivity)
  linarith [show 3 * η ^ 2 * (K : ℝ) ^ 2 * (2 * τ ^ 2 * maxB P K R η xStar + 2 * ζStar ^ 2) =
    6 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 * maxB P K R η xStar +
      6 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 by ring]

/-- Division-bound variant of `maxC_le_of_maxB` (`0 < H`, `0 ≤ η`, `η ≤ 2 / H`). -/
theorem maxC_le_of_maxB_of_le_two_div (h : InZetaStarTauClassAt P H B σ ζStar τ xStar)
    (hH : 0 < H) {K R : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 2 / H) :
    maxC P K R η ≤
      6 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 * maxB P K R η xStar +
        6 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 + 3 * η ^ 2 * K * σ ^ 2 :=
  h.maxC_le_of_maxB hK hη0 ((le_div_iff₀ hH).mp hη)

end InZetaStarTauClassAt

private lemma convexOn_norm_sq_plus_inner {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 + ⟪v, x⟫) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hb' : b = 1 - a := by linarith
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by rw [hb']; ring
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
  have hinn : ⟪v, a • x + b • y⟫ = a * ⟪v, x⟫ + b * ⟪v, y⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith

private lemma hasLipschitzGrad_norm_sq_plus_inner {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 + ⟪v, x⟫)
      (fun x ↦ (2 : ℝ) • x + v) := by
  refine ⟨zero_le_two, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) * (‖y‖ ^ 2 / 2))
        ((2 : ℝ) • innerSL ℝ x) x :=
      ((TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x).const_smul (2 : ℝ)).congr_fderiv
        (by ext w; simp)
    have hd_sq' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ x) x :=
      hd_sq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)
    have hd := hd_sq'.add (innerSL ℝ v).hasFDerivAt
    refine hd.congr_fderiv ?_
    ext w; simp
  · rw [show ((2 : ℝ) • x + v) - ((2 : ℝ) • y + v) = (2 : ℝ) • (x - y) by
      rw [smul_sub]; abel, norm_smul, Real.norm_of_nonneg zero_le_two]

/-- **Case 1 Erratum — Counterexample to the literal Lemma 12 statement**: without the step-size
bound `η ≤ 2 / H`, there exists a `2`-client deterministic quadratic problem in
`\mathcal{P}^{2, 1, 0}_{1, 0}` on `ℝ^1` (`K = 3`, `R = 1`, `η = 100`) where `seqC P 3 100 2 =
392040000` and `maxC P 3 1 100` strictly exceeds the Lemma 12 right-hand side `540000`. -/
theorem exists_counterexample_lemma12 :
    ∃ P : ProblemInstance 2 1 (Fin 2),
      InZetaStarTauClassAt P 2 1 0 1 0 0 ∧
        seqC P 3 100 2 = 392040000 ∧
        6 * (100 : ℝ) ^ 2 * (3 : ℝ) ^ 2 * (0 : ℝ) ^ 2 * maxB P 3 1 100 0 +
          6 * (100 : ℝ) ^ 2 * (3 : ℝ) ^ 2 * (1 : ℝ) ^ 2 +
          3 * (100 : ℝ) ^ 2 * (3 : ℝ) * (0 : ℝ) ^ 2 <
          maxC P 3 1 100 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let F : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun m x ↦ if m = 0 then ‖x‖ ^ 2 + ⟪-e₀, x⟫ else ‖x‖ ^ 2 + ⟪e₀, x⟫
  let gradF : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun m x ↦ if m = 0 then (2 : ℝ) • x + (-e₀) else (2 : ℝ) • x + e₀
  let P := ProblemInstance.ofDeterministic F gradF
  have h1_ne : (1 : Fin 2) ≠ 0 := by decide
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hconv : ∀ m : Fin 2, ConvexOn ℝ univ (F m) := fun m ↦ by
    match m with
    | 0 => simpa [F] using convexOn_norm_sq_plus_inner (-e₀)
    | 1 => simpa [F, h1_ne] using convexOn_norm_sq_plus_inner e₀
  have hsmooth : ∀ m : Fin 2, TauCeti.HasLipschitzGrad 2 (F m) (gradF m) := fun m ↦ by
    match m with
    | 0 => simpa [F, gradF] using hasLipschitzGrad_norm_sq_plus_inner (-e₀)
    | 1 => simpa [F, gradF, h1_ne] using hasLipschitzGrad_norm_sq_plus_inner e₀
  have hglobal : ∀ x : EuclideanSpace ℝ (Fin 1), P.globalObj x = ‖x‖ ^ 2 := fun x ↦ by
    rw [ProblemInstance.globalObj_def, finAvg_def, Fintype.card_fin, Fin.sum_univ_two]
    simp only [P, ProblemInstance.ofDeterministic_F, F, ↓reduceIte, h1_ne, inner_neg_left]
    ring
  have hmin : IsMinOn P.globalObj univ 0 := fun x _ ↦ by
    change P.globalObj 0 ≤ P.globalObj x
    rw [hglobal, hglobal, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg ‖x‖
  have hP : InProblemClassAt P 2 1 0 0 :=
    inProblemClassAt_ofDeterministic (by decide) zero_le_one le_rfl hconv hsmooth hmin
      (by simp)
  have hOpt : HasOptHeterogeneity P 0 1 := by
    rw [hasOptHeterogeneity_iff]
    refine ⟨zero_le_one, ?_⟩
    rw [finAvg_def, Fintype.card_fin, Fin.sum_univ_two]
    simp [P, gradF, he₀_norm]
    norm_num
  have hSec : HasSecondOrderHeterogeneity P 0 := by
    rw [hasSecondOrderHeterogeneity_iff]
    refine ⟨le_rfl, fun x y ↦ ?_⟩
    have hg : ∀ z : EuclideanSpace ℝ (Fin 1), P.globalGrad z = (2 : ℝ) • z := fun z ↦ by
      ext i
      rw [ProblemInstance.globalGrad_def, finAvgVec_def, Fintype.card_fin, Fin.sum_univ_two]
      simp only [P, ProblemInstance.ofDeterministic_gradF, gradF, ↓reduceIte, h1_ne]
      simp; ring
    have hm0 : (P.gradF 0 x - P.gradF 0 y) - (P.globalGrad x - P.globalGrad y) = 0 := by
      rw [hg, hg]; simp only [P, ProblemInstance.ofDeterministic_gradF, gradF, ↓reduceIte]; abel
    have hm1 : (P.gradF 1 x - P.gradF 1 y) - (P.globalGrad x - P.globalGrad y) = 0 := by
      rw [hg, hg]; simp only [P, ProblemInstance.ofDeterministic_gradF, gradF, h1_ne, ↓reduceIte]
      abel
    rw [finAvg_def, Fin.sum_univ_two, hm0, hm1]
    simp
  have hClass : InZetaStarTauClassAt P 2 1 0 1 0 0 :=
    inZetaStarTauClassAt_iff.mpr ⟨hP, hOpt, hSec⟩
  have hstep1_0 : detLocalSGD gradF 3 100 1 0 = (100 : ℝ) • e₀ := by
    have hmod : (0 + 1) % 3 ≠ 0 := by decide
    rw [detLocalSGD_succ, ite_eq_right_iff.mpr (fun hc ↦ (hmod hc).elim), detLocalSGD_zero]
    simp [gradF]
  have hstep1_1 : detLocalSGD gradF 3 100 1 1 = (-100 : ℝ) • e₀ := by
    have hmod : (0 + 1) % 3 ≠ 0 := by decide
    rw [detLocalSGD_succ, ite_eq_right_iff.mpr (fun hc ↦ (hmod hc).elim), detLocalSGD_zero]
    simp [gradF, h1_ne, neg_smul]
  have hstep2_0 : detLocalSGD gradF 3 100 2 0 = (-19800 : ℝ) • e₀ := by
    have hmod : (1 + 1) % 3 ≠ 0 := by decide
    rw [detLocalSGD_succ, ite_eq_right_iff.mpr (fun hc ↦ (hmod hc).elim), hstep1_0]
    simp only [gradF, ↓reduceIte]
    ext i; simp; ring
  have hstep2_1 : detLocalSGD gradF 3 100 2 1 = (19800 : ℝ) • e₀ := by
    have hmod : (1 + 1) % 3 ≠ 0 := by decide
    rw [detLocalSGD_succ, ite_eq_right_iff.mpr (fun hc ↦ (hmod hc).elim), hstep1_1]
    simp only [gradF, h1_ne, ↓reduceIte]
    ext i; simp; ring
  have hghost2 : detGhostIter gradF 3 100 2 = 0 := by
    rw [detGhostIter_def, finAvgVec_def, Fin.sum_univ_two, hstep2_0, hstep2_1,
      ← add_smul, show (-19800 : ℝ) + 19800 = 0 by norm_num, zero_smul, smul_zero]
  have hseqC2 : seqC P 3 100 2 = 392040000 := by
    have : IsProbabilityMeasure (P.histLaw 2) := hP.isProbabilityMeasure_histLaw 2
    rw [seqC_def]
    have hae := localSGD_ae_eq_detLocalSGD (F := F) (gradF := gradF) 3 100 2
    have hterm : ∀ m : Fin 2,
        ∫ ω, ‖localSGD P 3 100 2 ω m - ghostIter P 3 100 2 ω‖ ^ 2 ∂(P.histLaw 2) =
          ‖detLocalSGD gradF 3 100 2 m‖ ^ 2 := fun m ↦ by
      have hae_m : (fun ω ↦ ‖localSGD P 3 100 2 ω m - ghostIter P 3 100 2 ω‖ ^ 2) =ᵐ[P.histLaw 2]
          fun _ ↦ ‖detLocalSGD gradF 3 100 2 m‖ ^ 2 := by
        filter_upwards [hae] with ω hω
        have hg : ghostIter P 3 100 2 ω = 0 := by
          rw [ghostIter_def, show localSGD P 3 100 2 ω = detLocalSGD gradF 3 100 2 from funext hω,
            ← detGhostIter_def, hghost2]
        rw [hω m, hg, sub_zero]
      rw [integral_congr_ae hae_m, integral_const, probReal_univ, one_smul]
    rw [finAvg_def, Fintype.card_fin, Fin.sum_univ_two, hterm 0, hterm 1, hstep2_0, hstep2_1,
      norm_smul, norm_smul, he₀_norm, mul_one, mul_one]
    norm_num
  have hmaxC_ge : (392040000 : ℝ) ≤ maxC P 3 1 100 := by
    rw [← hseqC2]
    exact le_maxC (P := P) (K := 3) (R := 1) (η := 100) (by decide)
  refine ⟨P, hClass, hseqC2, ?_⟩
  linarith

end MaxBRelations

/-! ### 2. Coupled One-Step Descent Lemma Using `B(t)` and `D(t)` (Lemma 13) -/

section DescentLemma

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

namespace InProblemClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

private theorem integrable_norm_gradF_localSGD_sq (h : InProblemClassAt P H B σ xStar)
    (K : ℕ) (η : ℝ) (t : ℕ) (m : Fin M) :
    Integrable (fun ω : SampleHist M 𝒵 t ↦
      ‖P.gradF m (localSGD P K η t ω m)‖ ^ 2) (P.histLaw t) := by
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  have hm : Measurable fun ω : SampleHist M 𝒵 t ↦ P.gradF m (localSGD P K η t ω m) :=
    (h.hasLipschitzGrad m).continuous_grad.measurable.comp (h.measurable_localSGD K η t m)
  refine ((integrable_const (2 * ‖P.gradF m 0‖ ^ 2)).add
    ((h.integrable_norm_localSGD_sq K η t m).const_mul (2 * H ^ 2))).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  let x := localSGD P K η t ω m
  have hlip := (h.hasLipschitzGrad m).lipschitz x 0
  rw [sub_zero] at hlip
  have htri : ‖P.gradF m x‖ ≤ ‖P.gradF m 0‖ + H * ‖x‖ := by
    calc
      ‖P.gradF m x‖ = ‖P.gradF m 0 + (P.gradF m x - P.gradF m 0)‖ := by abel_nf
      _ ≤ ‖P.gradF m 0‖ + ‖P.gradF m x - P.gradF m 0‖ := norm_add_le _ _
      _ ≤ ‖P.gradF m 0‖ + H * ‖x‖ := by linarith
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (mod_am_gm (a := ‖P.gradF m 0‖) (b := H * ‖x‖) zero_lt_one)
  dsimp only [x] at hsq ⊢
  linarith [show (1 + 1 / (1 : ℝ)) * ‖P.gradF m 0‖ ^ 2 +
    (1 + 1) * (H * ‖localSGD P K η t ω m‖) ^ 2 =
    2 * ‖P.gradF m 0‖ ^ 2 + 2 * H ^ 2 * ‖localSGD P K η t ω m‖ ^ 2 by ring]

/-- **Lemma 13** (`\label{lem:descent_Bt_Dt}`, `neurips_2026.tex`, lines 1448–1606):
for any `h : InProblemClassAt P H B σ xStar`, `0 < η`, and `η * H ≤ 1 / 4`, the Local SGD
iterates satisfy for all `t : ℕ`:
1. `seqD P K η xStar t + seqR P K η t ≤ (seqB P K η xStar t - seqB P K η xStar (t + 1)) / η +
   2 * η * seqV P K η t + η * σ ^ 2 + 2 * Real.sqrt (seqV P K η t * seqC P K η t)`;
2. `seqB P K η xStar (t + 1) ≤ seqB P K η xStar t + 2 * η ^ 2 * seqV P K η t + η ^ 2 * σ ^ 2 +
   2 * η * Real.sqrt (seqV P K η t * seqC P K η t)`. -/
theorem descent_seqB_seqD (h : InProblemClassAt P H B σ xStar) (K : ℕ) {η : ℝ}
    (hη : 0 < η) (hηH : η * H ≤ 1 / 4) (t : ℕ) :
    (seqD P K η xStar t + seqR P K η t ≤
        (seqB P K η xStar t - seqB P K η xStar (t + 1)) / η +
          2 * η * seqV P K η t + η * σ ^ 2 +
          2 * Real.sqrt (seqV P K η t * seqC P K η t)) ∧
      (seqB P K η xStar (t + 1) ≤
        seqB P K η xStar t + 2 * η ^ 2 * seqV P K η t + η ^ 2 * σ ^ 2 +
          2 * η * Real.sqrt (seqV P K η t * seqC P K η t)) := by
  have : Nonempty (Fin M) := h.nonempty_finM
  have : IsProbabilityMeasure P.stepLaw := h.isProbabilityMeasure_stepLaw
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  have : IsProbabilityMeasure (P.histLaw (t + 1)) := h.isProbabilityMeasure_histLaw (t + 1)
  have htent_int : ∀ m : Fin M, Integrable (fun ω' : SampleHist M 𝒵 (t + 1) ↦
      ‖tentativeLocalSGD P K η t (histInit ω') (histLast ω') m - xStar‖ ^ 2)
      (P.histLaw (t + 1)) := fun m ↦ by
    have hx : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦
        localSGD P K η t (histInit ω') m :=
      (h.measurable_localSGD K η t m).comp measurable_histInit
    have hz : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦ histLast ω' m :=
      (measurable_pi_apply m).comp measurable_histLast
    have hm_tent : Measurable fun ω' : SampleHist M 𝒵 (t + 1) ↦
        tentativeLocalSGD P K η t (histInit ω') (histLast ω') m := by
      simp only [tentativeLocalSGD_def]
      exact hx.sub
        (measurable_const_smul_euclidean η (h.measurable_gradLoss.comp (hx.prodMk hz)))
    have hcond : ∀ ω : SampleHist M 𝒵 t, Integrable (fun z ↦
        ‖tentativeLocalSGD P K η t ω z m - xStar‖ ^ 2) P.stepLaw := fun ω ↦ by
      let x := localSGD P K η t ω m
      have hgl_meas : Measurable fun z : StepSample M 𝒵 ↦ η • P.gradLoss x (z m) :=
        measurable_const_smul_euclidean η
          ((h.measurable_gradLoss_at x).comp (measurable_pi_apply m))
      have hgl_sq : Integrable (fun z : StepSample M 𝒵 ↦ ‖η • P.gradLoss x (z m)‖ ^ 2)
          P.stepLaw := by
        have heq : (fun z : StepSample M 𝒵 ↦ ‖η • P.gradLoss x (z m)‖ ^ 2) =
            fun z ↦ η ^ 2 * ‖P.gradLoss x (z m)‖ ^ 2 := by ext z; simp [norm_smul, mul_pow]
        rw [heq]
        exact (h.integrable_stepLaw_eval m (h.integrable_gradLoss_norm_sq m x)).const_mul _
      refine (integrable_norm_sub_sq hgl_meas hgl_sq (x - xStar)).congr
        (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [tentativeLocalSGD_def, x]
      rw [← norm_neg]; congr 2; abel
    let W : SampleHist M 𝒵 t → ℝ := fun ω ↦
      2 * ‖localSGD P K η t ω m - xStar‖ ^ 2 +
        2 * η ^ 2 * (2 * ‖P.gradF m 0‖ ^ 2 + 2 * H ^ 2 * ‖localSGD P K η t ω m‖ ^ 2 + σ ^ 2)
    have hW_int : Integrable W (P.histLaw t) :=
      ((h.integrable_norm_localSGD_sub_sq K η t m xStar).const_mul 2).add
        ((((integrable_const (2 * ‖P.gradF m 0‖ ^ 2)).add
          ((h.integrable_norm_localSGD_sq K η t m).const_mul (2 * H ^ 2))).add
          (integrable_const (σ ^ 2))).const_mul (2 * η ^ 2))
    refine h.integrable_histLaw_succ_of_le ((hm_tent.sub measurable_const).norm.pow_const 2)
      (fun ω ↦ by simpa only [histInit_histSnoc, histLast_histSnoc] using hcond ω)
      hW_int fun ω ↦ ?_
    let x := localSGD P K η t ω m
    have hpt : ∀ z : StepSample M 𝒵,
        ‖‖tentativeLocalSGD P K η t (histInit (histSnoc ω z))
            (histLast (histSnoc ω z)) m - xStar‖ ^ 2‖ ≤
          2 * ‖x - xStar‖ ^ 2 + 2 * η ^ 2 * ‖P.gradLoss x (z m)‖ ^ 2 := fun z ↦ by
      simp only [histInit_histSnoc, histLast_histSnoc, tentativeLocalSGD_def,
        Real.norm_of_nonneg (sq_nonneg _)]
      have hs : x - η • P.gradLoss x (z m) - xStar = (x - xStar) - η • P.gradLoss x (z m) := by
        abel
      calc
        ‖x - η • P.gradLoss x (z m) - xStar‖ ^ 2
          = ‖(x - xStar) - η • P.gradLoss x (z m)‖ ^ 2 := by rw [hs]
        _ ≤ 2 * ‖x - xStar‖ ^ 2 + 2 * ‖η • P.gradLoss x (z m)‖ ^ 2 :=
            norm_sub_sq_le_two_mul_add_two_mul _ _
        _ = 2 * ‖x - xStar‖ ^ 2 + 2 * η ^ 2 * ‖P.gradLoss x (z m)‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg hη.le, mul_pow]; ring
    have hmaj_int : Integrable (fun z : StepSample M 𝒵 ↦
        2 * ‖x - xStar‖ ^ 2 + 2 * η ^ 2 * ‖P.gradLoss x (z m)‖ ^ 2) P.stepLaw :=
      (integrable_const _).add
        ((h.integrable_stepLaw_eval m (h.integrable_gradLoss_norm_sq m x)).const_mul _)
    have hint_le := integral_mono (by simpa only [histInit_histSnoc, histLast_histSnoc] using
      (hcond ω).norm) hmaj_int hpt
    refine hint_le.trans ?_
    rw [integral_add (integrable_const _)
        ((h.integrable_stepLaw_eval m (h.integrable_gradLoss_norm_sq m x)).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      h.integral_stepLaw_eval m
        (((h.measurable_gradLoss_at x).norm.pow_const 2).aestronglyMeasurable)]
    have hsec := h.second_moment_le m x
    have hlip : ‖P.gradF m x‖ ^ 2 ≤ 2 * ‖P.gradF m 0‖ ^ 2 + 2 * H ^ 2 * ‖x‖ ^ 2 := by
      have hd := (h.hasLipschitzGrad m).lipschitz x 0
      rw [sub_zero] at hd
      have htri : ‖P.gradF m x‖ ≤ ‖P.gradF m 0‖ + H * ‖x‖ := by
        calc
          ‖P.gradF m x‖ = ‖P.gradF m 0 + (P.gradF m x - P.gradF m 0)‖ := by abel_nf
          _ ≤ ‖P.gradF m 0‖ + ‖P.gradF m x - P.gradF m 0‖ := norm_add_le _ _
          _ ≤ ‖P.gradF m 0‖ + H * ‖x‖ := by linarith
      have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
        (mod_am_gm (a := ‖P.gradF m 0‖) (b := H * ‖x‖) zero_lt_one)
      linarith [show (1 + 1 / (1 : ℝ)) * ‖P.gradF m 0‖ ^ 2 + (1 + 1) * (H * ‖x‖) ^ 2 =
        2 * ‖P.gradF m 0‖ ^ 2 + 2 * H ^ 2 * ‖x‖ ^ 2 by ring]
    have h1 : 2 * η ^ 2 * ∫ z, ‖P.gradLoss x z‖ ^ 2 ∂(P.dist m) ≤
        2 * η ^ 2 * (2 * ‖P.gradF m 0‖ ^ 2 + 2 * H ^ 2 * ‖x‖ ^ 2 + σ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsec, hlip]) (by positivity)
    dsimp only [W, x]; linarith only [hint_le, h1]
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
        refine (integral_mono (h.integrable_norm_localSGD_sub_sq K η (t + 1) m xStar)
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
          2 * η * ∫ ω, (P.F m (localSGD P K η t ω m) - P.F m xStar) ∂(P.histLaw t) +
          η ^ 2 * ∫ ω, ‖P.gradF m (localSGD P K η t ω m)‖ ^ 2 ∂(P.histLaw t) +
          η ^ 2 * σ ^ 2 := fun m ↦ by
    have htower := h.integral_histLaw_succ (htent_int m)
    rw [htower.2]
    have hgrad_int := h.integrable_norm_gradF_localSGD_sq K η t m
    have hf_m_int := h.integrable_F_localSGD_sub K η t m
    have hmaj_int : Integrable (fun ω ↦
        (‖localSGD P K η t ω m - xStar‖ ^ 2 -
          2 * η * (P.F m (localSGD P K η t ω m) - P.F m xStar) +
          η ^ 2 * ‖P.gradF m (localSGD P K η t ω m)‖ ^ 2) + η ^ 2 * σ ^ 2) (P.histLaw t) :=
      (((h.integrable_norm_localSGD_sub_sq K η t m xStar).sub (hf_m_int.const_mul (2 * η))).add
        (hgrad_int.const_mul (η ^ 2))).add (integrable_const (η ^ 2 * σ ^ 2))
    refine (integral_mono htower.1 hmaj_int fun ω ↦ ?_).trans_eq ?_
    · let x := localSGD P K η t ω m
      have hrew : (fun z ↦ ‖tentativeLocalSGD P K η t (histInit (histSnoc ω z))
            (histLast (histSnoc ω z)) m - xStar‖ ^ 2) =
          fun z ↦ (‖x - xStar‖ ^ 2 - 2 * η * ⟪P.gradLoss x (z m), x - xStar⟫) +
            η ^ 2 * ‖P.gradLoss x (z m)‖ ^ 2 := by
        ext z
        simp only [histInit_histSnoc, histLast_histSnoc, tentativeLocalSGD_def]
        have hs : x - η • P.gradLoss x (z m) - xStar = (x - xStar) - η • P.gradLoss x (z m) := by
          abel
        rw [hs, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, mul_pow,
          real_inner_smul_right, real_inner_comm (x - xStar)]
        ring
      have hinn_z : Integrable (fun z : StepSample M 𝒵 ↦ 2 * η * ⟪P.gradLoss x (z m), x - xStar⟫)
          P.stepLaw :=
        ((innerSL ℝ (x - xStar)).integrable_comp
          (h.integrable_stepLaw_eval m (h.integrable_gradLoss m x))).const_mul (2 * η) |>.congr
          (Filter.Eventually.of_forall fun z ↦ by
            change 2 * η * ⟪x - xStar, P.gradLoss x (z m)⟫ = 2 * η * ⟪P.gradLoss x (z m), x - xStar⟫
            rw [real_inner_comm])
      have hsq_z : Integrable (fun z : StepSample M 𝒵 ↦ η ^ 2 * ‖P.gradLoss x (z m)‖ ^ 2)
          P.stepLaw :=
        (h.integrable_stepLaw_eval m (h.integrable_gradLoss_norm_sq m x)).const_mul (η ^ 2)
      rw [hrew,
        integral_add (f := fun z ↦ ‖x - xStar‖ ^ 2 - 2 * η * ⟪P.gradLoss x (z m), x - xStar⟫)
          ((integrable_const _).sub hinn_z) hsq_z,
        integral_sub (f := fun _ ↦ ‖x - xStar‖ ^ 2) (integrable_const _) hinn_z,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        integral_inner_const_right (h.integrable_stepLaw_eval m (h.integrable_gradLoss m x)),
        h.integral_stepLaw_eval m (h.measurable_gradLoss_at x).aestronglyMeasurable,
        h.unbiased m x,
        h.integral_stepLaw_eval m
          (((h.measurable_gradLoss_at x).norm.pow_const 2).aestronglyMeasurable)]
      have hsec := h.second_moment_le m x
      have hconv := (h.convexOn m).add_inner_le_of_hasFDerivAt
        ((h.hasLipschitzGrad m).hasFDerivAt x) xStar
      have h1 : P.F m x - P.F m xStar ≤ ⟪P.gradF m x, x - xStar⟫ := by
        rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at hconv
        linarith only [hconv]
      change _ ≤ (‖x - xStar‖ ^ 2 - 2 * η * (P.F m x - P.F m xStar) + η ^ 2 * ‖P.gradF m x‖ ^ 2) +
        η ^ 2 * σ ^ 2
      nlinarith only [mul_le_mul_of_nonneg_left hsec (sq_nonneg η),
        mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * η)]
    · rw [integral_add
          (f := fun ω ↦ ‖localSGD P K η t ω m - xStar‖ ^ 2 -
            2 * η * (P.F m (localSGD P K η t ω m) - P.F m xStar) +
            η ^ 2 * ‖P.gradF m (localSGD P K η t ω m)‖ ^ 2)
          (((h.integrable_norm_localSGD_sub_sq K η t m xStar).sub
            (hf_m_int.const_mul (2 * η))).add (hgrad_int.const_mul (η ^ 2)))
          (integrable_const _),
        integral_add
          (f := fun ω ↦ ‖localSGD P K η t ω m - xStar‖ ^ 2 -
            2 * η * (P.F m (localSGD P K η t ω m) - P.F m xStar))
          ((h.integrable_norm_localSGD_sub_sq K η t m xStar).sub (hf_m_int.const_mul (2 * η)))
          (hgrad_int.const_mul (η ^ 2)),
        integral_sub (f := fun ω ↦ ‖localSGD P K η t ω m - xStar‖ ^ 2)
          (h.integrable_norm_localSGD_sub_sq K η t m xStar) (hf_m_int.const_mul (2 * η)),
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have havg_tower := hB_succ.trans (finAvg_mono hm_tower)
  rw [finAvg_add, finAvg_add, finAvg_sub, finAvg_const, finAvg_const_mul, finAvg_const_mul,
    ← seqB_def, ← seqS_def] at havg_tower
  have hgrad_avg_bound :
      finAvg (fun m : Fin M ↦ ∫ ω, ‖P.gradF m (localSGD P K η t ω m)‖ ^ 2 ∂(P.histLaw t)) ≤
        4 * H * seqR P K η t + 4 * H * seqD P K η xStar t + 2 * seqV P K η t := by
    have hcomm_L :
        finAvg (fun m : Fin M ↦ ∫ ω, ‖P.gradF m (localSGD P K η t ω m)‖ ^ 2 ∂(P.histLaw t)) =
          ∫ ω, finAvg (fun m : Fin M ↦ ‖P.gradF m (localSGD P K η t ω m)‖ ^ 2) ∂(P.histLaw t) := by
      simp only [finAvg_def]
      rw [← integral_finsetSum Finset.univ fun m _ ↦ h.integrable_norm_gradF_localSGD_sq K η t m,
        ← integral_const_mul]
    have hL_int : Integrable (fun ω ↦ finAvg (fun m : Fin M ↦
        ‖P.gradF m (localSGD P K η t ω m)‖ ^ 2)) (P.histLaw t) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum Finset.univ fun m _ ↦
        h.integrable_norm_gradF_localSGD_sq K η t m).const_mul _
    have hR_int : Integrable (fun ω ↦
        4 * H * finAvg (fun m : Fin M ↦
          P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω)) +
        4 * H * (P.globalObj (ghostIter P K η t ω) - P.globalObj xStar) +
        2 * finAvg (fun m : Fin M ↦
          ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2))
        (P.histLaw t) := by
      have h1 : Integrable (fun ω ↦ finAvg (fun m : Fin M ↦
          P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω))) (P.histLaw t) := by
        simp only [finAvg_def]
        exact (integrable_finsetSum Finset.univ fun m _ ↦
          h.integrable_bregmanDiv_localSGD_ghostIter K η t m).const_mul _
      have h2 := h.integrable_globalObj_ghostIter_sub K η t
      have h3 : Integrable (fun ω ↦ finAvg (fun m : Fin M ↦
          ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2))
          (P.histLaw t) := by
        simp only [finAvg_def]
        exact (integrable_finsetSum Finset.univ fun m _ ↦
          h.integrable_norm_gradF_sub_globalGrad_sq K η t m).const_mul _
      exact ((h1.const_mul (4 * H)).add (h2.const_mul (4 * H))).add (h3.const_mul 2)
    have hpt : ∀ ω : SampleHist M 𝒵 t,
        finAvg (fun m : Fin M ↦ ‖P.gradF m (localSGD P K η t ω m)‖ ^ 2) ≤
          4 * H * finAvg (fun m : Fin M ↦
            P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω)) +
          4 * H * (P.globalObj (ghostIter P K η t ω) - P.globalObj xStar) +
          2 * finAvg (fun m : Fin M ↦
            ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2) :=
      fun ω ↦ by
        let x := localSGD P K η t ω
        let xbar := ghostIter P K η t ω
        have hstep1 : ∀ m : Fin M, ‖P.gradF m (x m)‖ ^ 2 ≤
            4 * H * P.bregmanDiv m (x m) xbar + 2 * ‖P.gradF m xbar‖ ^ 2 := fun m ↦ by
          have htri : ‖P.gradF m (x m)‖ ^ 2 ≤
              2 * ‖P.gradF m (x m) - P.gradF m xbar‖ ^ 2 + 2 * ‖P.gradF m xbar‖ ^ 2 := by
            calc
              ‖P.gradF m (x m)‖ ^ 2
                = ‖(P.gradF m (x m) - P.gradF m xbar) + P.gradF m xbar‖ ^ 2 := by
                    rw [sub_add_cancel]
              _ ≤ 2 * ‖P.gradF m (x m) - P.gradF m xbar‖ ^ 2 + 2 * ‖P.gradF m xbar‖ ^ 2 :=
                  norm_add_sq_le_two_mul_add_two_mul _ _
          have hco := h.norm_gradF_sub_sq_le_two_mul_bregmanDiv m (x m) xbar
          linarith only [htri, hco]
        have havg1 := finAvg_mono hstep1
        rw [finAvg_add, finAvg_const_mul, finAvg_const_mul] at havg1
        have hvar_id : finAvg (fun m : Fin M ↦ ‖P.gradF m xbar‖ ^ 2) =
            finAvg (fun m : Fin M ↦ ‖P.gradF m xbar - P.globalGrad xbar‖ ^ 2) +
              ‖P.globalGrad xbar‖ ^ 2 := by
          simpa only [ProblemInstance.globalGrad_def] using
            finAvg_norm_sq_eq (fun m : Fin M ↦ P.gradF m xbar)
        have hgn := h.norm_globalGrad_sq_le xbar
        linarith only [havg1, hvar_id, hgn]
    have hmono := integral_mono hL_int hR_int hpt
    rw [← hcomm_L] at hmono
    refine hmono.trans_eq ?_
    have h1 : Integrable (fun ω ↦ finAvg (fun m : Fin M ↦
        P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω))) (P.histLaw t) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum Finset.univ fun m _ ↦
        h.integrable_bregmanDiv_localSGD_ghostIter K η t m).const_mul _
    have h2 := h.integrable_globalObj_ghostIter_sub K η t
    have h3 : Integrable (fun ω ↦ finAvg (fun m : Fin M ↦
        ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2))
        (P.histLaw t) := by
      simp only [finAvg_def]
      exact (integrable_finsetSum Finset.univ fun m _ ↦
        h.integrable_norm_gradF_sub_globalGrad_sq K η t m).const_mul _
    rw [integral_add
          (f := fun ω ↦ 4 * H * finAvg (fun m : Fin M ↦
              P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω)) +
            4 * H * (P.globalObj (ghostIter P K η t ω) - P.globalObj xStar))
          (g := fun ω ↦ 2 * finAvg (fun m : Fin M ↦
              ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2))
          ((h1.const_mul (4 * H)).add (h2.const_mul (4 * H))) (h3.const_mul 2),
      integral_add
          (f := fun ω ↦ 4 * H * finAvg (fun m : Fin M ↦
              P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω)))
          (g := fun ω ↦ 4 * H * (P.globalObj (ghostIter P K η t ω) - P.globalObj xStar))
          (h1.const_mul (4 * H)) (h2.const_mul (4 * H)),
      integral_const_mul, integral_const_mul, integral_const_mul, ← seqD_def]
    have hR_comm :
        ∫ ω, finAvg (fun m : Fin M ↦ P.bregmanDiv m (localSGD P K η t ω m) (ghostIter P K η t ω))
          ∂(P.histLaw t) = seqR P K η t := by
      rw [seqR_def]; simp only [finAvg_def]
      rw [← integral_finsetSum Finset.univ fun m _ ↦
        h.integrable_bregmanDiv_localSGD_ghostIter K η t m, ← integral_const_mul]
    have hV_comm :
        ∫ ω, finAvg (fun m : Fin M ↦
          ‖P.gradF m (ghostIter P K η t ω) - P.globalGrad (ghostIter P K η t ω)‖ ^ 2)
          ∂(P.histLaw t) = seqV P K η t := by
      rw [seqV_def]; simp only [finAvg_def]
      rw [← integral_finsetSum Finset.univ fun m _ ↦
        h.integrable_norm_gradF_sub_globalGrad_sq K η t m, ← integral_const_mul]
    rw [hR_comm, hV_comm]
  have hS_eq := h.seqS_eq_seqR_add_seqD_add_seqQ K η t
  have hQ_cs := h.abs_seqQ_le_sqrt_seqV_mul_seqC K η t
  have hQ_neg : -seqQ P K η t ≤ Real.sqrt (seqV P K η t * seqC P K η t) := by
    rw [Real.sqrt_mul (seqV_nonneg P K η t)]
    exact neg_le.mp (abs_le.mp hQ_cs).1
  have hmaster :
      2 * η * (1 - 2 * η * H) * (seqD P K η xStar t + seqR P K η t) ≤
        seqB P K η xStar t - seqB P K η xStar (t + 1) +
          2 * η ^ 2 * seqV P K η t + η ^ 2 * σ ^ 2 +
          2 * η * Real.sqrt (seqV P K η t * seqC P K η t) := by
    have hgrad_mul := mul_le_mul_of_nonneg_left hgrad_avg_bound (sq_nonneg η)
    have hQ_mul := mul_le_mul_of_nonneg_left hQ_neg (by positivity : 0 ≤ 2 * η)
    have hid_lhs : 2 * η * (1 - 2 * η * H) * (seqD P K η xStar t + seqR P K η t) =
        2 * η * (seqR P K η t + seqD P K η xStar t) -
          η ^ 2 * (4 * H * seqR P K η t + 4 * H * seqD P K η xStar t) := by ring
    have hid_S : 2 * η * seqS P K η xStar t =
        2 * η * (seqR P K η t + seqD P K η xStar t) - 2 * η * (-seqQ P K η t) := by
      rw [hS_eq]; ring
    have hid_V : η ^ 2 * (4 * H * seqR P K η t + 4 * H * seqD P K η xStar t + 2 * seqV P K η t) =
        η ^ 2 * (4 * H * seqR P K η t + 4 * H * seqD P K η xStar t) + 2 * η ^ 2 * seqV P K η t :=
      by ring
    linarith only [havg_tower, hgrad_mul, hQ_mul, hid_lhs, hid_S, hid_V]
  have hD_nonneg := h.seqD_nonneg K η t
  have hR_nonneg := (h.seqR_sandwich K η t).1
  have hDR_nonneg : 0 ≤ seqD P K η xStar t + seqR P K η t := add_nonneg hD_nonneg hR_nonneg
  have h12 : (1 : ℝ) / 2 ≤ 1 - 2 * η * H := by linarith only [hηH]
  have h2η_le : η ≤ 2 * η * (1 - 2 * η * H) := by
    calc
      η = 2 * η * ((1 : ℝ) / 2) := by ring
      _ ≤ 2 * η * (1 - 2 * η * H) := mul_le_mul_of_nonneg_left h12 (by positivity)
  have hdrop_nonneg : 0 ≤ 2 * η * (1 - 2 * η * H) * (seqD P K η xStar t + seqR P K η t) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith only [h12])) hDR_nonneg
  refine ⟨?_, by linarith only [hmaster, hdrop_nonneg]⟩
  have hmul_D : η * (seqD P K η xStar t + seqR P K η t) ≤
      η * ((seqB P K η xStar t - seqB P K η xStar (t + 1)) / η +
        2 * η * seqV P K η t + η * σ ^ 2 + 2 * Real.sqrt (seqV P K η t * seqC P K η t)) := by
    have hid : η * ((seqB P K η xStar t - seqB P K η xStar (t + 1)) / η +
        2 * η * seqV P K η t + η * σ ^ 2 + 2 * Real.sqrt (seqV P K η t * seqC P K η t)) =
        seqB P K η xStar t - seqB P K η xStar (t + 1) +
          2 * η ^ 2 * seqV P K η t + η ^ 2 * σ ^ 2 +
          2 * η * Real.sqrt (seqV P K η t * seqC P K η t) := by
      field_simp [hη.ne']
    rw [hid]
    exact (mul_le_mul_of_nonneg_right h2η_le hDR_nonneg).trans hmaster
  exact le_of_mul_le_mul_left hmul_D hη

end InProblemClassAt

end DescentLemma

/-! ### 3. Tuned Step-Size, Trajectory Bounds (Lemma 14), and Theorems 2 & 7 -/

section SingleMachineRate

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Tuned step-size
`\eta = \min\{\frac{1}{4H}, \frac{1}{10 \tau K \sqrt{R}}, \frac{B}{10 \zeta_\star K \sqrt{R}},
\frac{B}{10 \sigma \sqrt{K R}}\}`
for Theorem 7 (`neurips_2026.tex`, lines 1688), guarded against zero denominators. -/
def singleMachineStepsize (H B σ ζStar τ : ℝ) (K R : ℕ) : ℝ :=
  if 0 < H then
    let t1 := 1 / (4 * H)
    let t2 := if 0 < τ ∧ 0 < K ∧ 0 < R then
      min t1 (1 / (10 * τ * (K : ℝ) * Real.sqrt R)) else t1
    let t3 := if 0 < ζStar ∧ 0 < K ∧ 0 < R then
      min t2 (B / (10 * ζStar * (K : ℝ) * Real.sqrt R)) else t2
    if 0 < σ ∧ 0 < K ∧ 0 < R then
      min t3 (B / (10 * σ * Real.sqrt ((K : ℝ) * R))) else t3
  else 0

/-- Definitional formula for `singleMachineStepsize`. -/
theorem singleMachineStepsize_def (H B σ ζStar τ : ℝ) (K R : ℕ) :
    singleMachineStepsize H B σ ζStar τ K R =
      if 0 < H then
        let t1 := 1 / (4 * H)
        let t2 := if 0 < τ ∧ 0 < K ∧ 0 < R then
          min t1 (1 / (10 * τ * (K : ℝ) * Real.sqrt R)) else t1
        let t3 := if 0 < ζStar ∧ 0 < K ∧ 0 < R then
          min t2 (B / (10 * ζStar * (K : ℝ) * Real.sqrt R)) else t2
        if 0 < σ ∧ 0 < K ∧ 0 < R then
          min t3 (B / (10 * σ * Real.sqrt ((K : ℝ) * R))) else t3
      else 0 := by rfl

/-- In the generic positive regime (`0 < H`, `0 < τ`, `0 < ζStar`, `0 < σ`, `0 < K`, `0 < R`,
with arbitrary `0 ≤ B`), `singleMachineStepsize` equals the literal 4-term minimum from
Theorem 7 (`neurips_2026.tex`, line 1688). -/
@[simp]
theorem singleMachineStepsize_of_pos {H B σ ζStar τ : ℝ} {K R : ℕ}
    (hH : 0 < H) (hτ : 0 < τ) (hζ : 0 < ζStar) (hσ : 0 < σ) (hK : 0 < K) (hR : 0 < R) :
    singleMachineStepsize H B σ ζStar τ K R =
      min (1 / (4 * H)) (min (1 / (10 * τ * (K : ℝ) * Real.sqrt R))
        (min (B / (10 * ζStar * (K : ℝ) * Real.sqrt R))
          (B / (10 * σ * Real.sqrt ((K : ℝ) * R))))) := by
  simp [singleMachineStepsize_def, hH, hτ, hζ, hσ, hK, hR, min_assoc]

private theorem ite_min_nonneg_sm {a b : ℝ} (p : Prop) [Decidable p]
    (ha : 0 ≤ a) (hb : p → 0 ≤ b) : 0 ≤ (if p then min a b else a) := by
  split_ifs with hp
  · exact le_min ha (hb hp)
  · exact ha

private theorem ite_min_pos_sm {a b : ℝ} (p : Prop) [Decidable p]
    (ha : 0 < a) (hb : p → 0 < b) : 0 < (if p then min a b else a) := by
  split_ifs with hp
  · exact lt_min ha (hb hp)
  · exact ha

private theorem singleMachineStepsize_nonneg (H B σ ζStar τ : ℝ) (K R : ℕ)
    (hB : 0 ≤ B) : 0 ≤ singleMachineStepsize H B σ ζStar τ K R := by
  rw [singleMachineStepsize_def]
  by_cases hH : 0 < H
  · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hH).elim)]
    refine ite_min_nonneg_sm _ (ite_min_nonneg_sm _ (ite_min_nonneg_sm _
      (by positivity) fun h ↦ by have := h.1; positivity)
      fun h ↦ by have := h.1; positivity)
      fun h ↦ by have := h.1; positivity
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (hH hc).elim)]

private theorem singleMachineStepsize_pos {H B σ ζStar τ : ℝ} {K R : ℕ}
    (hH : 0 < H) (hB : 0 < B) (hK : 0 < K) (hR : 0 < R) :
    0 < singleMachineStepsize H B σ ζStar τ K R := by
  rw [singleMachineStepsize_def, ite_eq_left_iff.mpr (fun hc ↦ (hc hH).elim)]
  refine ite_min_pos_sm _ (ite_min_pos_sm _ (ite_min_pos_sm _ (by positivity)
    fun h ↦ by have := h.1; positivity)
    fun h ↦ by have := h.1; positivity)
    fun h ↦ by have := h.1; positivity

namespace InZetaStarTauClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ ζStar τ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- **Lemma 14** (`\label{lem:bound_B_max_V_max_C_max_through_B2}`, `neurips_2026.tex`, lines
1608–1655): under `1 ≤ K`, `0 ≤ η`, `η * H ≤ 1 / 4`, `100 * η ^ 2 * τ ^ 2 * K ^ 2 * R ≤ 1`,
`100 * η ^ 2 * ζStar ^ 2 * K ^ 2 * R ≤ B ^ 2`, and `100 * η ^ 2 * σ ^ 2 * K * R ≤ B ^ 2`,
the trajectory maxima satisfy:
1. `maxB P K R η xStar ≤ 2 * B ^ 2`;
2. `maxV P K R η ≤ 4 * τ ^ 2 * B ^ 2 + 2 * ζStar ^ 2`;
3. `maxC P K R η ≤ 12 * η ^ 2 * K ^ 2 * τ ^ 2 * B ^ 2 + 6 * η ^ 2 * K ^ 2 * ζStar ^ 2 +
   3 * η ^ 2 * K * σ ^ 2`. -/
theorem maxB_maxV_maxC_le (h : InZetaStarTauClassAt P H B σ ζStar τ xStar)
    {K R : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη0 : 0 ≤ η) (hηH : η * H ≤ 1 / 4)
    (hητ : 100 * η ^ 2 * τ ^ 2 * (K : ℝ) ^ 2 * R ≤ 1)
    (hηζ : 100 * η ^ 2 * ζStar ^ 2 * (K : ℝ) ^ 2 * R ≤ B ^ 2)
    (hησ : 100 * η ^ 2 * σ ^ 2 * (K : ℝ) * R ≤ B ^ 2) :
    maxB P K R η xStar ≤ 2 * B ^ 2 ∧
      maxV P K R η ≤ 4 * τ ^ 2 * B ^ 2 + 2 * ζStar ^ 2 ∧
      maxC P K R η ≤
        12 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 * B ^ 2 +
          6 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 + 3 * η ^ 2 * K * σ ^ 2 := by
  have hP := (inZetaStarTauClassAt_iff.mp h).1
  have hB0 := hP.B_nonneg
  have hσ0 := hP.sigma_nonneg
  have hζ0 := (hasOptHeterogeneity_iff.mp (inZetaStarTauClassAt_iff.mp h).2.1).1
  have hτ0 := (hasSecondOrderHeterogeneity_iff.mp (inZetaStarTauClassAt_iff.mp h).2.2).1
  have hBmax_le : maxB P K R η xStar ≤ 2 * B ^ 2 := by
    rcases eq_or_lt_of_le hη0 with hη_eq | hη_pos
    · have hb_le : ∀ t ≤ K * R, seqB P K η xStar t ≤ 2 * B ^ 2 := fun t _ ↦ by
        have : Nonempty (Fin M) := hP.nonempty_finM
        have : IsProbabilityMeasure (P.histLaw t) := hP.isProbabilityMeasure_histLaw t
        rw [← hη_eq, seqB_def]
        have hzero : (fun m : Fin M ↦ ∫ ω, ‖localSGD P K 0 t ω m - xStar‖ ^ 2 ∂(P.histLaw t)) =
            fun _ ↦ ‖xStar‖ ^ 2 := by
          ext m
          simp [localSGD_zero_stepsize, probReal_univ]
        rw [hzero, finAvg_const]
        have hxB := pow_le_pow_left₀ (norm_nonneg xStar) hP.norm_xStar_le 2
        linarith only [hxB, sq_nonneg B]
      exact maxB_le_iff.mpr hb_le
    · let U2 : ℝ := τ ^ 2 * maxB P K R η xStar + ζStar ^ 2
      let U : ℝ := Real.sqrt U2
      have hBmax0 := maxB_nonneg P K R η xStar
      have hU2_nonneg : 0 ≤ U2 := by dsimp only [U2]; positivity
      have hU_nonneg : 0 ≤ U := Real.sqrt_nonneg U2
      have hU_sq : U ^ 2 = U2 := Real.sq_sqrt hU2_nonneg
      have hV_ub : maxV P K R η ≤ 2 * U2 := by
        simpa only [U2, mul_add, mul_assoc] using h.maxV_le_of_maxB K R η
      have hC_ub : maxC P K R η ≤ 6 * η ^ 2 * (K : ℝ) ^ 2 * U2 + 3 * η ^ 2 * K * σ ^ 2 := by
        have hC := h.maxC_le_of_maxB (R := R) hK hη0 (by linarith only [hηH])
        refine hC.trans_eq ?_
        dsimp only [U2]; ring
      have hsqrt_C : Real.sqrt (maxC P K R η) ≤
          Real.sqrt 6 * η * K * U + Real.sqrt 3 * η * Real.sqrt K * σ := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        refine hC_ub.trans ?_
        have hK_nonneg : (0 : ℝ) ≤ K := Nat.cast_nonneg K
        have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_nonneg
        have hcross : 0 ≤ 2 * (Real.sqrt 6 * η * K * U) * (Real.sqrt 3 * η * Real.sqrt K * σ) := by
          positivity
        have hexp : (Real.sqrt 6 * η * K * U + Real.sqrt 3 * η * Real.sqrt K * σ) ^ 2 =
            6 * η ^ 2 * (K : ℝ) ^ 2 * U2 + 3 * η ^ 2 * K * σ ^ 2 +
              2 * (Real.sqrt 6 * η * K * U) * (Real.sqrt 3 * η * Real.sqrt K * σ) := by
          rw [add_sq]
          simp only [mul_pow, hsq6, hsq3, hsqK, hU_sq]
          ring
        linarith only [hcross, hexp]
      have hsqrt3_le : Real.sqrt 3 ≤ 7 / 4 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsqrt6_le : Real.sqrt 6 ≤ 5 / 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
      have hstep : ∀ t : ℕ, t ≤ K * R →
          seqB P K η xStar (t + 1) ≤
            seqB P K η xStar t + 14 * η ^ 2 * K * τ ^ 2 * maxB P K R η xStar +
              14 * η ^ 2 * K * ζStar ^ 2 + 4 * η ^ 2 * σ ^ 2 := fun t ht ↦ by
        have hrec := (hP.descent_seqB_seqD K hη_pos hηH t).2
        have hV_t : seqV P K η t ≤ 2 * U2 := (le_maxV ht).trans hV_ub
        have hC_t : seqC P K η t ≤ maxC P K R η := le_maxC ht
        have hVC_t : Real.sqrt (seqV P K η t * seqC P K η t) ≤
            Real.sqrt (2 * U2) * Real.sqrt (maxC P K R η) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (mul_le_mul hV_t hC_t (seqC_nonneg P K η t) (by positivity))
        have hsqrt_2U : Real.sqrt (2 * U2) = Real.sqrt 2 * U := by
          rw [Real.sqrt_mul zero_le_two]
        have h26 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
          rw [← Real.sqrt_mul zero_le_two, show (2 : ℝ) * 6 = 2 ^ 2 * 3 by norm_num,
            Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
        have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
          rw [← Real.sqrt_mul zero_le_two]; norm_num
        have hcross_bound :
            2 * η * Real.sqrt (seqV P K η t * seqC P K η t) ≤
              4 * Real.sqrt 3 * η ^ 2 * K * U2 +
                2 * Real.sqrt 6 * η ^ 2 * (Real.sqrt K * U * σ) := by
          have hm1 : 2 * η * Real.sqrt (seqV P K η t * seqC P K η t) ≤
              2 * η * (Real.sqrt 2 * U) *
                (Real.sqrt 6 * η * K * U + Real.sqrt 3 * η * Real.sqrt K * σ) := by
            have hm := mul_le_mul_of_nonneg_left hsqrt_C (by positivity : 0 ≤ Real.sqrt 2 * U)
            have hm' := hVC_t.trans_eq (by rw [hsqrt_2U]) |>.trans hm
            have hm2 := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 2 * η)
            exact hm2.trans_eq (by ring)
          refine hm1.trans_eq ?_
          calc
            2 * η * (Real.sqrt 2 * U) *
                (Real.sqrt 6 * η * K * U + Real.sqrt 3 * η * Real.sqrt K * σ)
              = 2 * (Real.sqrt 2 * Real.sqrt 6) * η ^ 2 * K * U ^ 2 +
                  2 * (Real.sqrt 2 * Real.sqrt 3) * η ^ 2 * (Real.sqrt K * U * σ) := by ring
            _ = 4 * Real.sqrt 3 * η ^ 2 * K * U2 +
                  2 * Real.sqrt 6 * η ^ 2 * (Real.sqrt K * U * σ) := by
                rw [h26, h23, hU_sq]; ring
        have hamgm : 2 * (Real.sqrt K * U * σ) ≤ K * U2 + σ ^ 2 := by
          have hsq : 0 ≤ (Real.sqrt K * U - σ) ^ 2 := sq_nonneg _
          have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt (Nat.cast_nonneg K)
          have hexp : (Real.sqrt K * U - σ) ^ 2 =
              K * U2 - 2 * (Real.sqrt K * U * σ) + σ ^ 2 := by
            rw [sub_sq, mul_pow, hsqK, hU_sq]; ring
          linarith only [hsq, hexp]
        have hcross2 : 2 * Real.sqrt 6 * η ^ 2 * (Real.sqrt K * U * σ) ≤
            Real.sqrt 6 * η ^ 2 * (K * U2 + σ ^ 2) := by
          have hm := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ Real.sqrt 6 * η ^ 2)
          calc
            2 * Real.sqrt 6 * η ^ 2 * (Real.sqrt K * U * σ)
              = Real.sqrt 6 * η ^ 2 * (2 * (Real.sqrt K * U * σ)) := by ring
            _ ≤ Real.sqrt 6 * η ^ 2 * (K * U2 + σ ^ 2) := hm
        have h2V : 2 * η ^ 2 * seqV P K η t ≤ 2 * η ^ 2 * (2 * U2) :=
          mul_le_mul_of_nonneg_left hV_t (by positivity)
        have hcoef_U2 : 4 + 4 * Real.sqrt 3 * K + Real.sqrt 6 * K ≤ 14 * K := by
          have h1 : 4 * Real.sqrt 3 * K ≤ 7 * K := by
            calc
              4 * Real.sqrt 3 * (K : ℝ) = Real.sqrt 3 * (4 * K) := by ring
              _ ≤ (7 / 4 : ℝ) * (4 * K) :=
                  mul_le_mul_of_nonneg_right hsqrt3_le (by positivity)
              _ = 7 * K := by ring
          have h2 : Real.sqrt 6 * K ≤ (5 / 2 : ℝ) * K :=
            mul_le_mul_of_nonneg_right hsqrt6_le (Nat.cast_nonneg K)
          linarith only [hK_ge, h1, h2]
        have hcoef_sig : 1 + Real.sqrt 6 ≤ 4 := by linarith only [hsqrt6_le]
        have hU2_term : (4 + 4 * Real.sqrt 3 * K + Real.sqrt 6 * K) * (η ^ 2 * U2) ≤
            14 * K * (η ^ 2 * U2) :=
          mul_le_mul_of_nonneg_right hcoef_U2 (by positivity)
        have hsig_term : (1 + Real.sqrt 6) * (η ^ 2 * σ ^ 2) ≤ 4 * (η ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef_sig (by positivity)
        have hid1 : 2 * η ^ 2 * (2 * U2) + η ^ 2 * σ ^ 2 +
            (4 * Real.sqrt 3 * η ^ 2 * K * U2 + Real.sqrt 6 * η ^ 2 * (K * U2 + σ ^ 2)) =
            (4 + 4 * Real.sqrt 3 * K + Real.sqrt 6 * K) * (η ^ 2 * U2) +
              (1 + Real.sqrt 6) * (η ^ 2 * σ ^ 2) := by ring
        have hid2 : 14 * K * (η ^ 2 * U2) + 4 * (η ^ 2 * σ ^ 2) =
            14 * η ^ 2 * K * τ ^ 2 * maxB P K R η xStar +
              14 * η ^ 2 * K * ζStar ^ 2 + 4 * η ^ 2 * σ ^ 2 := by
          dsimp only [U2]; ring
        linarith only [hrec, h2V, hcross_bound, hcross2, hU2_term, hsig_term, hid1, hid2]
      have hB_t : ∀ t : ℕ, t ≤ K * R →
          seqB P K η xStar t ≤
            B ^ 2 + (t : ℝ) * (14 * η ^ 2 * K * τ ^ 2 * maxB P K R η xStar +
              14 * η ^ 2 * K * ζStar ^ 2 + 4 * η ^ 2 * σ ^ 2) := by
        intro t ht
        induction t with
        | zero => simpa using (hP.seqB_zero K η).2
        | succ t ih =>
          have ht_le : t ≤ K * R := Nat.le_trans (Nat.le_succ t) ht
          have iht := ih ht_le
          have hs := hstep t ht_le
          push_cast; linarith only [iht, hs]
      have hBmax_comb : maxB P K R η xStar ≤
          B ^ 2 + (14 / 100 : ℝ) * maxB P K R η xStar + (18 / 100 : ℝ) * B ^ 2 := by
        refine maxB_le_iff.mpr fun t ht ↦ (hB_t t ht).trans ?_
        have htr : (t : ℝ) ≤ (K : ℝ) * R := by exact_mod_cast ht
        have hc : 0 ≤ 14 * η ^ 2 * K * τ ^ 2 * maxB P K R η xStar +
            14 * η ^ 2 * K * ζStar ^ 2 + 4 * η ^ 2 * σ ^ 2 := by positivity
        have h1 : (t : ℝ) * (14 * η ^ 2 * K * τ ^ 2 * maxB P K R η xStar +
            14 * η ^ 2 * K * ζStar ^ 2 + 4 * η ^ 2 * σ ^ 2) ≤
            ((K : ℝ) * R) * (14 * η ^ 2 * K * τ ^ 2 * maxB P K R η xStar +
              14 * η ^ 2 * K * ζStar ^ 2 + 4 * η ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_right htr hc
        have ht1 : 14 * η ^ 2 * (K : ℝ) ^ 2 * R * τ ^ 2 * maxB P K R η xStar ≤
            (14 / 100 : ℝ) * maxB P K R η xStar := by
          have hm := mul_le_mul_of_nonneg_right hητ (by positivity : 0 ≤ (14 / 100 : ℝ))
          have hm2 := mul_le_mul_of_nonneg_right hm hBmax0
          have hid_t : (100 * η ^ 2 * τ ^ 2 * (K : ℝ) ^ 2 * R) * (14 / 100 : ℝ) *
              maxB P K R η xStar =
              14 * η ^ 2 * (K : ℝ) ^ 2 * R * τ ^ 2 * maxB P K R η xStar := by ring
          linarith only [hm2, hid_t]
        have ht2 : 14 * η ^ 2 * (K : ℝ) ^ 2 * R * ζStar ^ 2 ≤ (14 / 100 : ℝ) * B ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right hηζ (by positivity : 0 ≤ (14 / 100 : ℝ))
          have hid_z : (100 * η ^ 2 * ζStar ^ 2 * (K : ℝ) ^ 2 * R) * (14 / 100 : ℝ) =
              14 * η ^ 2 * (K : ℝ) ^ 2 * R * ζStar ^ 2 := by ring
          linarith only [hm, hid_z]
        have ht3 : 4 * η ^ 2 * (K : ℝ) * R * σ ^ 2 ≤ (4 / 100 : ℝ) * B ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right hησ (by positivity : 0 ≤ (4 / 100 : ℝ))
          have hid_s : (100 * η ^ 2 * σ ^ 2 * (K : ℝ) * R) * (4 / 100 : ℝ) =
              4 * η ^ 2 * (K : ℝ) * R * σ ^ 2 := by ring
          linarith only [hm, hid_s]
        have hid : ((K : ℝ) * R) * (14 * η ^ 2 * K * τ ^ 2 * maxB P K R η xStar +
            14 * η ^ 2 * K * ζStar ^ 2 + 4 * η ^ 2 * σ ^ 2) =
            14 * η ^ 2 * (K : ℝ) ^ 2 * R * τ ^ 2 * maxB P K R η xStar +
              14 * η ^ 2 * (K : ℝ) ^ 2 * R * ζStar ^ 2 +
              4 * η ^ 2 * (K : ℝ) * R * σ ^ 2 := by ring
        linarith only [h1, ht1, ht2, ht3, hid]
      linarith only [hBmax_comb, hBmax0, sq_nonneg B]
  have hVmax_le : maxV P K R η ≤ 4 * τ ^ 2 * B ^ 2 + 2 * ζStar ^ 2 := by
    have hV := h.maxV_le_of_maxB K R η
    have hmul := mul_le_mul_of_nonneg_left hBmax_le (by positivity : 0 ≤ 2 * τ ^ 2)
    have hid : 2 * τ ^ 2 * (2 * B ^ 2) = 4 * τ ^ 2 * B ^ 2 := by ring
    linarith only [hV, hmul, hid]
  have hCmax_le : maxC P K R η ≤
      12 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 * B ^ 2 +
        6 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 + 3 * η ^ 2 * K * σ ^ 2 := by
    have hC := h.maxC_le_of_maxB (R := R) hK hη0 (by linarith only [hηH])
    have hmul := mul_le_mul_of_nonneg_left hBmax_le
      (by positivity : 0 ≤ 6 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2)
    have hid : 6 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 * (2 * B ^ 2) =
        12 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 * B ^ 2 := by ring
    linarith only [hC, hmul, hid]
  exact ⟨hBmax_le, hVmax_le, hCmax_le⟩

/-- **Theorem 7** (`\label{thm:lsgd_singlemachine_new}`, `neurips_2026.tex`, lines 1686–1703,
1737–1784): for any `h : InZetaStarTauClassAt P H B σ ζStar τ xStar`, `1 ≤ K`, and `1 ≤ R`, Local
SGD with `singleMachineStepsize H B σ ζStar τ K R` satisfies
`\mathbb{E}[F(\hat{x}^{\mathrm{Local\text{-}SGD}}) - F(x^\star)] ≤
  13 * (H * B ^ 2 / (K * R) + σ * B / √(K * R) + ζ_\star * B / √R + τ * B ^ 2 / √R)`. -/
theorem localSGD_singlemachine_rate (h : InZetaStarTauClassAt P H B σ ζStar τ xStar)
    {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∫ ω, (P.globalObj (localSGDOutput P K R (singleMachineStepsize H B σ ζStar τ K R) ω) -
        P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
      13 * (H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R) +
        ζStar * B / Real.sqrt R + τ * B ^ 2 / Real.sqrt R) := by
  rcases inZetaStarTauClassAt_iff.mp h with ⟨hP, hOpt, hSec⟩
  have hζ0 : 0 ≤ ζStar := (hasOptHeterogeneity_iff.mp hOpt).1
  have hτ0 : 0 ≤ τ := (hasSecondOrderHeterogeneity_iff.mp hSec).1
  have hH0 := hP.H_nonneg
  have hB0 := hP.B_nonneg
  have hσ0 := hP.sigma_nonneg
  have hrhs_nonneg : 0 ≤ 13 * (H * B ^ 2 / ((K : ℝ) * R) +
      σ * B / Real.sqrt ((K : ℝ) * R) + ζStar * B / Real.sqrt R +
      τ * B ^ 2 / Real.sqrt R) := by positivity
  rcases eq_or_lt_of_le hH0 with hH_eq | hH_pos
  · have hzero : (fun ω ↦ P.globalObj (localSGDOutput P K R
        (singleMachineStepsize H B σ ζStar τ K R) ω) - P.globalObj xStar) = fun _ ↦ 0 := by
      ext ω; rw [hP.globalObj_eq_xStar_of_H_eq_zero hH_eq.symm, sub_self]
    rw [hzero, integral_zero]; exact hrhs_nonneg
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast hR
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKR_nat : 0 < K * R := Nat.mul_pos hK hR
  have htelescope : ∀ {η : ℝ}, 0 < η → η * H ≤ 1 / 4 →
      100 * η ^ 2 * τ ^ 2 * (K : ℝ) ^ 2 * R ≤ 1 →
      100 * η ^ 2 * ζStar ^ 2 * (K : ℝ) ^ 2 * R ≤ B ^ 2 →
      100 * η ^ 2 * σ ^ 2 * (K : ℝ) * R ≤ B ^ 2 →
      ∫ ω, (P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
        B ^ 2 / (η * K * R) + 5 * η * σ ^ 2 +
          28 * η * K * τ ^ 2 * B ^ 2 + 28 * η * K * ζStar ^ 2 := by
    intro η hη hηH hητ hηζ hησ
    obtain ⟨_, hV_ub, hC_ub⟩ := h.maxB_maxV_maxC_le hK hη.le hηH hητ hηζ hησ
    let U0_sq : ℝ := τ ^ 2 * B ^ 2 + ζStar ^ 2
    let U0 : ℝ := Real.sqrt U0_sq
    have hU0_nonneg : 0 ≤ U0 := Real.sqrt_nonneg U0_sq
    have hU0_sq : U0 ^ 2 = U0_sq := Real.sq_sqrt (by dsimp only [U0_sq]; positivity)
    have hV_le : maxV P K R η ≤ 4 * U0_sq := by
      have h1 : 4 * τ ^ 2 * B ^ 2 + 2 * ζStar ^ 2 ≤ 4 * τ ^ 2 * B ^ 2 + 4 * ζStar ^ 2 := by
        linarith only [sq_nonneg ζStar]
      refine hV_ub.trans (h1.trans_eq ?_)
      dsimp only [U0_sq]; ring
    have hC_le : maxC P K R η ≤ 12 * η ^ 2 * (K : ℝ) ^ 2 * U0_sq + 3 * η ^ 2 * K * σ ^ 2 := by
      have h2 : 0 ≤ 6 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 := by positivity
      have h1 : 12 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 * B ^ 2 +
          6 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 + 3 * η ^ 2 * K * σ ^ 2 ≤
          12 * η ^ 2 * (K : ℝ) ^ 2 * τ ^ 2 * B ^ 2 +
            12 * η ^ 2 * (K : ℝ) ^ 2 * ζStar ^ 2 + 3 * η ^ 2 * K * σ ^ 2 := by
        linarith only [h2]
      refine hC_ub.trans (h1.trans_eq ?_)
      dsimp only [U0_sq]; ring
    have hsqrt_C : Real.sqrt (maxC P K R η) ≤ 4 * η * K * U0 + 2 * η * Real.sqrt K * σ := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, hC_le.trans ?_⟩
      have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
      have hcross : 0 ≤ 2 * (4 * η * K * U0) * (2 * η * Real.sqrt K * σ) := by positivity
      have hU0_sq_nonneg : 0 ≤ U0_sq := by dsimp only [U0_sq]; positivity
      have h1 : 12 * (η ^ 2 * (K : ℝ) ^ 2 * U0_sq) ≤ 16 * (η ^ 2 * (K : ℝ) ^ 2 * U0_sq) := by
        gcongr; norm_num
      have h2 : 3 * (η ^ 2 * K * σ ^ 2) ≤ 4 * (η ^ 2 * K * σ ^ 2) := by
        gcongr; norm_num
      calc
        12 * η ^ 2 * (K : ℝ) ^ 2 * U0_sq + 3 * η ^ 2 * K * σ ^ 2
          = 12 * (η ^ 2 * (K : ℝ) ^ 2 * U0_sq) + 3 * (η ^ 2 * K * σ ^ 2) := by ring
        _ ≤ 16 * (η ^ 2 * (K : ℝ) ^ 2 * U0_sq) + 4 * (η ^ 2 * K * σ ^ 2) +
              2 * (4 * η * K * U0) * (2 * η * Real.sqrt K * σ) := by
            linarith only [h1, h2, hcross]
        _ = (4 * η * K * U0 + 2 * η * Real.sqrt K * σ) ^ 2 := by
            rw [add_sq]; simp only [mul_pow, hsqK, hU0_sq]; ring
    have hD_step : ∀ t : ℕ, t ≤ K * R →
        seqD P K η xStar t ≤
          (seqB P K η xStar t - seqB P K η xStar (t + 1)) / η +
            5 * η * σ ^ 2 + 28 * η * K * τ ^ 2 * B ^ 2 + 28 * η * K * ζStar ^ 2 := fun t ht ↦ by
      have hrec := (hP.descent_seqB_seqD K hη hηH t).1
      have hR_nonneg := (hP.seqR_sandwich K η t).1
      have hV_t : seqV P K η t ≤ 4 * U0_sq := (le_maxV ht).trans hV_le
      have hC_t : seqC P K η t ≤ maxC P K R η := le_maxC ht
      have hVC_t : Real.sqrt (seqV P K η t * seqC P K η t) ≤
          (2 * U0) * Real.sqrt (maxC P K R η) := by
        rw [show (2 : ℝ) * U0 = Real.sqrt (4 * U0_sq) by
          rw [show 4 * U0_sq = (2 * U0) ^ 2 by rw [mul_pow, hU0_sq]; ring,
            Real.sqrt_sq (by positivity)],
          ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (mul_le_mul hV_t hC_t (seqC_nonneg P K η t) (by positivity))
      have hcross : 2 * Real.sqrt (seqV P K η t * seqC P K η t) ≤
          16 * η * K * U0_sq + 8 * η * (Real.sqrt K * U0 * σ) := by
        have hm := mul_le_mul_of_nonneg_left hsqrt_C (by positivity : 0 ≤ 2 * (2 * U0))
        have hm2 := ((mul_le_mul_of_nonneg_left hVC_t zero_le_two).trans_eq
          (mul_assoc _ _ _).symm).trans hm
        refine hm2.trans_eq ?_
        calc
          2 * (2 * U0) * (4 * η * K * U0 + 2 * η * Real.sqrt K * σ)
            = 16 * η * K * U0 ^ 2 + 8 * η * (Real.sqrt K * U0 * σ) := by ring
          _ = 16 * η * K * U0_sq + 8 * η * (Real.sqrt K * U0 * σ) := by rw [hU0_sq]
      have hamgm : 2 * (Real.sqrt K * U0 * σ) ≤ K * U0_sq + σ ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt K * U0 - σ) ^ 2 := sq_nonneg _
        have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK_pos.le
        have hexp : (Real.sqrt K * U0 - σ) ^ 2 =
            K * U0_sq - 2 * (Real.sqrt K * U0 * σ) + σ ^ 2 := by
          rw [sub_sq, mul_pow, hsqK, hU0_sq]; ring
        linarith only [hsq, hexp]
      have hcross2 : 8 * η * (Real.sqrt K * U0 * σ) ≤ 4 * η * (K * U0_sq + σ ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hamgm (by positivity : 0 ≤ 4 * η)
        calc
          8 * η * (Real.sqrt K * U0 * σ)
            = 4 * η * (2 * (Real.sqrt K * U0 * σ)) := by ring
          _ ≤ 4 * η * (K * U0_sq + σ ^ 2) := hm
      have h2V : 2 * η * seqV P K η t ≤ 8 * η * K * U0_sq := by
        have h1 : 2 * η * seqV P K η t ≤ 8 * η * U0_sq :=
          (mul_le_mul_of_nonneg_left hV_t (by positivity : 0 ≤ 2 * η)).trans_eq (by ring)
        have hU2_nonneg : 0 ≤ U0_sq := by dsimp only [U0_sq]; positivity
        have h2 : 8 * η * U0_sq ≤ 8 * η * K * U0_sq := by
          calc
            8 * η * U0_sq = (8 * η * U0_sq) * 1 := by ring
            _ ≤ (8 * η * U0_sq) * K := mul_le_mul_of_nonneg_left hK_ge (by positivity)
            _ = 8 * η * K * U0_sq := by ring
        exact h1.trans h2
      have hid : 5 * η * σ ^ 2 + 28 * η * K * U0_sq =
          5 * η * σ ^ 2 + 28 * η * K * τ ^ 2 * B ^ 2 + 28 * η * K * ζStar ^ 2 := by
        dsimp only [U0_sq]; ring
      have hid_comb : η * σ ^ 2 + 8 * η * K * U0_sq +
          (16 * η * K * U0_sq + 4 * η * (K * U0_sq + σ ^ 2)) =
          5 * η * σ ^ 2 + 28 * η * K * U0_sq := by ring
      linarith only [hrec, hR_nonneg, h2V, hcross, hcross2, hid_comb, hid]
    have hj := hP.integral_globalObj_localSGDOutput_sub_le hKR_nat η
    have hsum : ∑ t ∈ Finset.range (K * R), seqD P K η xStar t ≤
        (seqB P K η xStar 0 - seqB P K η xStar (K * R)) / η +
          ((K : ℝ) * R) * (5 * η * σ ^ 2 + 28 * η * K * τ ^ 2 * B ^ 2 +
            28 * η * K * ζStar ^ 2) := by
      calc
        ∑ t ∈ Finset.range (K * R), seqD P K η xStar t
          ≤ ∑ t ∈ Finset.range (K * R),
              ((seqB P K η xStar t - seqB P K η xStar (t + 1)) / η +
                (5 * η * σ ^ 2 + 28 * η * K * τ ^ 2 * B ^ 2 + 28 * η * K * ζStar ^ 2)) :=
            Finset.sum_le_sum fun t ht ↦ (hD_step t (Finset.mem_range.mp ht).le).trans_eq (by ring)
        _ = (seqB P K η xStar 0 - seqB P K η xStar (K * R)) / η +
              ((K : ℝ) * R) * (5 * η * σ ^ 2 + 28 * η * K * τ ^ 2 * B ^ 2 +
                28 * η * K * ζStar ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_range_sub' _ (K * R),
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    have hb0 := (hP.seqB_zero K η).2
    have hbT := seqB_nonneg P K η xStar (K * R)
    have h1 : (seqB P K η xStar 0 - seqB P K η xStar (K * R)) / η ≤ B ^ 2 / η := by
      gcongr; linarith only [hb0, hbT]
    have h2 := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add h1 le_rfl))
      (by positivity : 0 ≤ ((K * R : ℕ) : ℝ)⁻¹)
    rw [Nat.cast_mul] at h2
    refine hj.trans (h2.trans_eq ?_)
    field_simp [hK_pos.ne', hR_pos.ne', hη.ne']; ring
  set η := singleMachineStepsize H B σ ζStar τ K R
  set c1 : ℝ := 1 / (4 * H)
  set c2 : ℝ := 1 / (10 * τ * (K : ℝ) * Real.sqrt R)
  set c3 : ℝ := B / (10 * ζStar * (K : ℝ) * Real.sqrt R)
  set c4 : ℝ := B / (10 * σ * Real.sqrt ((K : ℝ) * R))
  set t2 : ℝ := if 0 < τ ∧ 0 < K ∧ 0 < R then min c1 c2 else c1
  set t3 : ℝ := if 0 < ζStar ∧ 0 < K ∧ 0 < R then min t2 c3 else t2
  have hη_eq : η = if 0 < σ ∧ 0 < K ∧ 0 < R then min t3 c4 else t3 := by
    dsimp only [η]; rw [singleMachineStepsize_def, ite_eq_left_iff.mpr (fun hc ↦ (hc hH_pos).elim)]
  have ht2_le : t2 ≤ c1 := by
    dsimp only [t2]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have ht3_le : t3 ≤ t2 := by
    dsimp only [t3]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hη_le_t3 : η ≤ t3 := by
    rw [hη_eq]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hη_le1 : η ≤ c1 := hη_le_t3.trans (ht3_le.trans ht2_le)
  have hη_le2 : 0 < τ → η ≤ c2 := fun hτ ↦ by
    have ht2_c2 : t2 ≤ c2 := by
      dsimp only [t2]
      rw [ite_eq_left_iff.mpr (fun hc ↦ (hc ⟨hτ, hK, hR⟩).elim)]
      exact min_le_right _ _
    exact hη_le_t3.trans (ht3_le.trans ht2_c2)
  have hη_le3 : 0 < ζStar → η ≤ c3 := fun hζ ↦ by
    have ht3_c3 : t3 ≤ c3 := by
      dsimp only [t3]
      rw [ite_eq_left_iff.mpr (fun hc ↦ (hc ⟨hζ, hK, hR⟩).elim)]
      exact min_le_right _ _
    exact hη_le_t3.trans ht3_c3
  have hη_le4 : 0 < σ → η ≤ c4 := fun hσ ↦ by
    rw [hη_eq, ite_eq_left_iff.mpr (fun hc ↦ (hc ⟨hσ, hK, hR⟩).elim)]
    exact min_le_right _ _
  have hη_cases : η = c1 ∨ (0 < τ ∧ η = c2) ∨ (0 < ζStar ∧ η = c3) ∨ (0 < σ ∧ η = c4) := by
    have h2 : t2 = c1 ∨ (0 < τ ∧ t2 = c2) := by
      dsimp only [t2]; split_ifs with hc
      · rcases min_cases c1 c2 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨hc.1, hm⟩
      · exact Or.inl rfl
    have h3 : t3 = t2 ∨ (0 < ζStar ∧ t3 = c3) := by
      dsimp only [t3]; split_ifs with hc
      · rcases min_cases t2 c3 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨hc.1, hm⟩
      · exact Or.inl rfl
    have h4 : η = t3 ∨ (0 < σ ∧ η = c4) := by
      rw [hη_eq]; split_ifs with hc
      · rcases min_cases t3 c4 with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact Or.inl hm
        · exact Or.inr ⟨hc.1, hm⟩
      · exact Or.inl rfl
    rcases h4 with h4a | h4b
    · rw [h4a]
      rcases h3 with h3a | h3b
      · rw [h3a]
        rcases h2 with h2a | h2b
        · exact Or.inl h2a
        · exact Or.inr (Or.inl h2b)
      · exact Or.inr (Or.inr (Or.inl h3b))
    · exact Or.inr (Or.inr (Or.inr h4b))
  have hη_nonneg : 0 ≤ η := singleMachineStepsize_nonneg H B σ ζStar τ K R hB0
  have hηH : η * H ≤ 1 / 4 := by
    have hm := mul_le_mul_of_nonneg_right hη_le1 hH_pos.le
    rwa [show c1 * H = 1 / 4 by dsimp only [c1]; field_simp [hH_pos.ne']] at hm
  have hητ : 100 * η ^ 2 * τ ^ 2 * (K : ℝ) ^ 2 * R ≤ 1 := by
    rcases eq_or_lt_of_le hτ0 with hτ_eq | hτ_pos
    · rw [← hτ_eq]; simp
    · have hsq := pow_le_pow_left₀ hη_nonneg (hη_le2 hτ_pos) 2
      have hmul := mul_le_mul_of_nonneg_right hsq
        (by positivity : 0 ≤ 100 * τ ^ 2 * (K : ℝ) ^ 2 * R)
      have hid : c2 ^ 2 * (100 * τ ^ 2 * (K : ℝ) ^ 2 * R) = 1 := by
        dsimp only [c2]
        have hsqrtR : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
        have hsqR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
        rw [div_pow, one_pow, mul_pow, mul_pow, mul_pow, hsqR]
        field_simp [hτ_pos.ne', hK_pos.ne', hR_pos.ne']; ring
      linarith only [hmul, hid]
  have hηζ : 100 * η ^ 2 * ζStar ^ 2 * (K : ℝ) ^ 2 * R ≤ B ^ 2 := by
    rcases eq_or_lt_of_le hζ0 with hζ_eq | hζ_pos
    · have h0 : 100 * η ^ 2 * ζStar ^ 2 * (K : ℝ) ^ 2 * R = 0 := by rw [← hζ_eq]; ring
      rw [h0]; exact sq_nonneg B
    · have hsq := pow_le_pow_left₀ hη_nonneg (hη_le3 hζ_pos) 2
      have hmul := mul_le_mul_of_nonneg_right hsq
        (by positivity : 0 ≤ 100 * ζStar ^ 2 * (K : ℝ) ^ 2 * R)
      have hid : c3 ^ 2 * (100 * ζStar ^ 2 * (K : ℝ) ^ 2 * R) = B ^ 2 := by
        dsimp only [c3]
        have hsqR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
        rw [div_pow, mul_pow, mul_pow, mul_pow, hsqR]
        field_simp [hζ_pos.ne', hK_pos.ne', hR_pos.ne']; ring
      linarith only [hmul, hid]
  have hησ : 100 * η ^ 2 * σ ^ 2 * (K : ℝ) * R ≤ B ^ 2 := by
    rcases eq_or_lt_of_le hσ0 with hσ_eq | hσ_pos
    · have h0 : 100 * η ^ 2 * σ ^ 2 * (K : ℝ) * R = 0 := by rw [← hσ_eq]; ring
      rw [h0]; exact sq_nonneg B
    · have hsq := pow_le_pow_left₀ hη_nonneg (hη_le4 hσ_pos) 2
      have hmul := mul_le_mul_of_nonneg_right hsq
        (by positivity : 0 ≤ 100 * σ ^ 2 * (K : ℝ) * R)
      have hid : c4 ^ 2 * (100 * σ ^ 2 * (K : ℝ) * R) = B ^ 2 := by
        dsimp only [c4]
        have hsqKR : Real.sqrt ((K : ℝ) * R) ^ 2 = K * R :=
          Real.sq_sqrt (mul_nonneg hK_pos.le hR_pos.le)
        rw [div_pow, mul_pow, mul_pow, hsqKR]
        field_simp [hσ_pos.ne', hK_pos.ne', hR_pos.ne']; ring
      linarith only [hmul, hid]
  rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
  · have hxStar0 : xStar = 0 := norm_le_zero_iff.mp (hB_eq ▸ hP.norm_xStar_le)
    by_cases hη0 : η = 0
    · have hint0 : ∫ ω, (P.globalObj (localSGDOutput P K R η ω) - P.globalObj xStar)
          ∂(P.histLaw (K * R)) = 0 := by rw [hη0]; simp [hxStar0]
      exact hint0 ▸ hrhs_nonneg
    · have hη_pos : 0 < η := lt_of_le_of_ne hη_nonneg (Ne.symm hη0)
      have hζ_eq : ζStar = 0 := by
        by_contra hne
        have hζ_pos : 0 < ζStar := lt_of_le_of_ne hζ0 (Ne.symm hne)
        have hle := hη_le3 hζ_pos
        dsimp only [c3] at hle
        rw [← hB_eq, zero_div] at hle
        linarith only [hle, hη_pos]
      have hσ_eq : σ = 0 := by
        by_contra hne
        have hσ_pos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hne)
        have hle := hη_le4 hσ_pos
        dsimp only [c4] at hle
        rw [← hB_eq, zero_div] at hle
        linarith only [hle, hη_pos]
      have hrate := htelescope hη_pos hηH hητ hηζ hησ
      rw [← hB_eq, hζ_eq, hσ_eq] at hrate
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
        add_zero] at hrate
      exact hrate.trans hrhs_nonneg
  · have hη_pos : 0 < η := singleMachineStepsize_pos hH_pos hB_pos hK hR
    have hrate := htelescope hη_pos hηH hητ hηζ hησ
    set T1 : ℝ := H * B ^ 2 / ((K : ℝ) * R)
    set T2 : ℝ := σ * B / Real.sqrt ((K : ℝ) * R)
    set T3 : ℝ := ζStar * B / Real.sqrt R
    set T4 : ℝ := τ * B ^ 2 / Real.sqrt R
    have hT1 : 0 ≤ T1 := by dsimp only [T1]; positivity
    have hT2 : 0 ≤ T2 := by dsimp only [T2]; positivity
    have hT3 : 0 ≤ T3 := by dsimp only [T3]; positivity
    have hT4 : 0 ≤ T4 := by dsimp only [T4]; positivity
    have hterm_sig : 5 * η * σ ^ 2 ≤ (5 / 10 : ℝ) * T2 := by
      rcases eq_or_lt_of_le hσ0 with hσ_eq | hσ_pos
      · have h0 : 5 * η * σ ^ 2 = 0 := by rw [← hσ_eq]; ring
        rw [h0]; exact mul_nonneg (by norm_num) hT2
      · have hm := mul_le_mul_of_nonneg_left (hη_le4 hσ_pos) (by positivity : 0 ≤ 5 * σ ^ 2)
        have hm' : 5 * η * σ ^ 2 ≤ 5 * σ ^ 2 * c4 := by linarith only [hm]
        refine hm'.trans_eq ?_
        dsimp only [c4, T2]
        have hsqrtKR : Real.sqrt ((K : ℝ) * R) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos hK_pos hR_pos)).ne'
        field_simp [hσ_pos.ne', hsqrtKR]
    have hterm_tau : 28 * η * K * τ ^ 2 * B ^ 2 ≤ (28 / 10 : ℝ) * T4 := by
      rcases eq_or_lt_of_le hτ0 with hτ_eq | hτ_pos
      · have h0 : 28 * η * K * τ ^ 2 * B ^ 2 = 0 := by rw [← hτ_eq]; ring
        rw [h0]; exact mul_nonneg (by norm_num) hT4
      · have hm := mul_le_mul_of_nonneg_left (hη_le2 hτ_pos)
          (by positivity : 0 ≤ 28 * (K : ℝ) * τ ^ 2 * B ^ 2)
        have hm' : 28 * η * K * τ ^ 2 * B ^ 2 ≤ 28 * (K : ℝ) * τ ^ 2 * B ^ 2 * c2 := by
          linarith only [hm]
        refine hm'.trans_eq ?_
        dsimp only [c2, T4]
        have hsqrtR : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
        field_simp [hτ_pos.ne', hK_pos.ne', hsqrtR]
    have hterm_zeta : 28 * η * K * ζStar ^ 2 ≤ (28 / 10 : ℝ) * T3 := by
      rcases eq_or_lt_of_le hζ0 with hζ_eq | hζ_pos
      · have h0 : 28 * η * K * ζStar ^ 2 = 0 := by rw [← hζ_eq]; ring
        rw [h0]; exact mul_nonneg (by norm_num) hT3
      · have hm := mul_le_mul_of_nonneg_left (hη_le3 hζ_pos)
          (by positivity : 0 ≤ 28 * (K : ℝ) * ζStar ^ 2)
        have hm' : 28 * η * K * ζStar ^ 2 ≤ 28 * (K : ℝ) * ζStar ^ 2 * c3 := by
          linarith only [hm]
        refine hm'.trans_eq ?_
        dsimp only [c3, T3]
        have hsqrtR : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
        field_simp [hζ_pos.ne', hK_pos.ne', hsqrtR]
    have hterm_B : B ^ 2 / (η * K * R) ≤ 4 * T1 + 10 * T4 + 10 * T3 + 10 * T2 := by
      have hsqR : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR_pos.le
      have hsqKR : Real.sqrt ((K : ℝ) * R) ^ 2 = K * R :=
        Real.sq_sqrt (mul_nonneg hK_pos.le hR_pos.le)
      have hsqrtR : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
      have hsqrtKR : Real.sqrt ((K : ℝ) * R) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos hK_pos hR_pos)).ne'
      rcases hη_cases with h1 | ⟨hτ_pos, h2⟩ | ⟨hζ_pos, h3⟩ | ⟨hσ_pos, h4⟩
      · have heq : B ^ 2 / (η * K * R) = 4 * T1 := by
          rw [h1]; dsimp only [c1, T1]; field_simp [hH_pos.ne', hK_pos.ne', hR_pos.ne']
        linarith only [heq, hT2, hT3, hT4]
      · have heq : B ^ 2 / (η * K * R) = 10 * T4 := by
          rw [h2]; dsimp only [c2, T4]
          field_simp [hτ_pos.ne', hK_pos.ne', hR_pos.ne', hsqrtR]
          nlinarith only [hsqR]
        linarith only [heq, hT1, hT2, hT3]
      · have heq : B ^ 2 / (η * K * R) = 10 * T3 := by
          rw [h3]; dsimp only [c3, T3]
          field_simp [hB_pos.ne', hζ_pos.ne', hK_pos.ne', hR_pos.ne', hsqrtR]
          nlinarith only [hsqR]
        linarith only [heq, hT1, hT2, hT4]
      · have heq : B ^ 2 / (η * K * R) = 10 * T2 := by
          rw [h4]; dsimp only [c4, T2]
          field_simp [hB_pos.ne', hσ_pos.ne', hK_pos.ne', hR_pos.ne', hsqrtKR]
          nlinarith only [hsqKR]
        linarith only [heq, hT1, hT3, hT4]
    linarith only [hrate, hterm_sig, hterm_tau, hterm_zeta, hterm_B, hT1, hT2, hT3, hT4]

end InZetaStarTauClassAt

/-- **Theorem 2** (`\label{thm:lsgd_singlemachine_informal}`, `neurips_2026.tex`, lines 758–763):
existential `\mathcal{P}^{H, B, \sigma}_{\zeta_\star, \tau}` form of Theorem 7. -/
theorem InZetaStarTauClass.localSGD_singlemachine_rate {P : ProblemInstance M d 𝒵}
    {H B σ ζStar τ : ℝ} (h : InZetaStarTauClass P H B σ ζStar τ)
    {K R : ℕ} (hK : 1 ≤ K) (hR : 1 ≤ R) :
    ∃ xStar : EuclideanSpace ℝ (Fin d), IsMinOn P.globalObj univ xStar ∧ ‖xStar‖ ≤ B ∧
      ∫ ω, (P.globalObj (localSGDOutput P K R (singleMachineStepsize H B σ ζStar τ K R) ω) -
          P.globalObj xStar) ∂(P.histLaw (K * R)) ≤
        13 * (H * B ^ 2 / ((K : ℝ) * R) + σ * B / Real.sqrt ((K : ℝ) * R) +
          ζStar * B / Real.sqrt R + τ * B ^ 2 / Real.sqrt R) := by
  rw [inZetaStarTauClass_iff] at h
  rcases h with ⟨xStar, hx⟩
  have hP := (inZetaStarTauClassAt_iff.mp hx).1
  exact ⟨xStar, hP.isMinOn, hP.norm_xStar_le, hx.localSGD_singlemachine_rate hK hR⟩

end SingleMachineRate

end Papers.arxiv_2607_14731

end
