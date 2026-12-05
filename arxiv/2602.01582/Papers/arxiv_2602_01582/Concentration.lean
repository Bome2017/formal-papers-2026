module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Lei, Mohammad Jalali, Chin Wa Lau,
   Farzan Farnia, "On the Fragility of AI-Based Channel Decoders under Small Channel
   Perturbations", arXiv:2602.01582 (v1), https://arxiv.org/abs/2602.01582. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2602_01582.AdversarialAttacks
public import Papers.arxiv_2602_01582.Errata
public import Papers.arxiv_2602_01582.GaussianSmoothing
public import Papers.arxiv_2602_01582.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Sample Concentration for UAP Evaluation and UAP-PCA

This module formalizes Theorem 4.3 and Appendix A.3 of Lei, Jalali, Lau, and Farnia
(arXiv:2602.01582v1), together
with an end-to-end intended-domain joint-inhabitation witness on a two-dimensional AWGN channel
with threshold bit-error loss, all proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_01582.measurable_smoothedAdvLoss` and
  `Papers.arxiv_2602_01582.measurable_gradient_gaussianSmoothedLoss` — joint Borel
  measurability of the Gaussian-smoothed adversarial loss `(y, x^\star) \mapsto g(y, \delta)` and
  smoothed loss gradient `(y, x^\star) \mapsto \nabla \tilde g_{x^\star}(y)`.
* `Papers.arxiv_2602_01582.hoeffding_iid_Icc` and
  `Papers.arxiv_2602_01582.uap_obj_concentration` — two-sided Hoeffding concentration for
  bounded i.i.d. random variables and for the empirical universal adversarial objective
  `\widehat F_N(\delta)` around `F(\delta)`.
* `Papers.arxiv_2602_01582.sigma_concentration_sharp` and
  `Papers.arxiv_2602_01582.sigma_concentration` — operator-norm concentration of the empirical
  second-moment matrix `\widehat\Sigma_q` around `\Sigma_q` via intrinsic-dimension Matrix
  Bernstein (with sharp constant `2\sqrt{2}` and Theorem 4.3 constant `4\sqrt{2}`).
* `Papers.arxiv_2602_01582.uap_concentration` and
  `Papers.arxiv_2602_01582.uap_concentration_selector` — finite-sample high-probability
  concentration guarantees for `\widehat F_N(\delta)`, `\widehat\Sigma_q`, and the principal
  angle `\sin \angle(\hat u_1, u_1)` of any empirical top eigenvector `\hat u_1` (and of any
  arbitrary selector `\hat u_1(\omega)`).
* `Papers.arxiv_2602_01582.thresholdBitLoss`,
  `Papers.arxiv_2602_01582.awgnJointMeasure`, and
  `Papers.arxiv_2602_01582.intended_domain_joint_witness` — non-degenerate 2D AWGN channel and
  decoder witness jointly satisfying every hypothesis of Proposition 4.1, Proposition 4.2, and
  Theorem 4.3.

## Source correspondence

* `main.tex`, Section 4.2, Theorem 4.3
  (, lines 358–377): `uap_concentration`,
  `uap_concentration_selector`.
* `main.tex`, Section 4.2, eq. (18) (,
  line 362) and Appendix A.3.1 (lines 616–631): `hoeffding_iid_Icc`, `uap_obj_concentration`.
* `main.tex`, Section 4.2, eq. (19) (,
  line 367) and Appendix A.3.2 (lines 633–669): `sigma_concentration_sharp`, `sigma_concentration`.
* `main.tex`, Section 4.2, eq. (20) (,
  line 371) and Appendix A.3.3–A.3.4 (lines 671–681): `uap_concentration`.

## Formalization Notes

* `main.tex`, Appendix A.3.3 (`Principal component concentration`,
  lines 673–675, arXiv:2602.01582v1): the intermediate step writes
  `\sin \angle(\hat u_1, u_1) \le \|E\|_{\mathrm{op}} / \Delta`, omitting the factor of `2` in
  Davis–Kahan (documented and refuted by counterexamples in `Papers.arxiv_2602_01582.Errata`).
  Theorem 4.3 itself (`uap_concentration`) holds verbatim as stated, because
  `0 \preceq q_i q_i^\top, \Sigma_q \preceq L^2 I_n` implies
  `\|q_i q_i^\top - \Sigma_q\|_{\mathrm{op}} \le L^2` and variance at most `L^4`, yielding the
  `2\sqrt{2}` concentration bound in `sigma_concentration_sharp` which absorbs the factor of `2`
  into `4\sqrt{2}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal ENNReal

namespace Papers.arxiv_2602_01582

/-! ### Joint Measurability of Smoothed Loss and Gradient -/

/-- Joint Borel measurability of `(y, xStar) ↦ smoothedAdvLoss f ℓ xStar ν y δ` for measurable
decoder `f` and loss `ℓ`. -/
theorem measurable_smoothedAdvLoss {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hℓ : Measurable (Function.uncurry ℓ))
    (ν : ℝ) (δ : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      smoothedAdvLoss f ℓ p.2 ν p.1 δ) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      smoothedAdvLoss f ℓ p.2 ν p.1 δ) =
      fun p ↦ ∫ v, ℓ (f (p.1 + v + δ)) p.2
        ∂(ProbabilityTheory.multivariateGaussian 0 ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) :=
    funext fun p ↦ smoothedAdvLoss_eq_integral f ℓ p.2 ν p.1 δ
  rw [heq]
  have harg : Measurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) ↦ (f (q.1.1 + q.2 + δ), q.1.2)) := by
    have hshift : Continuous (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n) ↦ q.1.1 + q.2 + δ) :=
      ((continuous_fst.comp continuous_fst).add continuous_snd).add continuous_const
    exact (hf.comp hshift.measurable).prodMk (continuous_snd.comp continuous_fst).measurable
  exact (hℓ.comp harg).stronglyMeasurable.integral_prod_right'.measurable

/-- Joint Borel measurability of `(y, xStar) ↦ gradient (gaussianSmoothedLoss f ℓ xStar ν) y`
for `ν > 0` and measurable bounded loss `ℓ`. -/
theorem measurable_gradient_gaussianSmoothedLoss {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {ν C : ℝ} (hν : 0 < ν) (hC : 0 ≤ C)
    (hf : Measurable f) (hℓ : Measurable (Function.uncurry ℓ))
    (hb : ∀ y x, 0 ≤ ℓ y x ∧ ℓ y x ≤ C) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      gradient (gaussianSmoothedLoss f ℓ p.2 ν) p.1) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      gradient (gaussianSmoothedLoss f ℓ p.2 ν) p.1) =
      fun p ↦ (ν ^ 2)⁻¹ • ∫ v, ℓ (f (p.1 + v)) p.2 • v
        ∂(ProbabilityTheory.multivariateGaussian 0
          ((ν ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
    funext p
    exact stein_first_order_gradient (f := f) (ℓ := ℓ) (xStar := p.2) hν hC
      (hℓ.comp (hf.prodMk measurable_const)) (fun u ↦ hb (f u) p.2) p.1
  rw [heq]
  have harg : Measurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) ↦ (f (q.1.1 + q.2), q.1.2)) := by
    have hshift : Continuous (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n) ↦ q.1.1 + q.2) :=
      (continuous_fst.comp continuous_fst).add continuous_snd
    exact (hf.comp hshift.measurable).prodMk (continuous_snd.comp continuous_fst).measurable
  have hsm : StronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) ↦ ℓ (f (q.1.1 + q.2)) q.1.2 • q.2) :=
    (hℓ.comp harg).stronglyMeasurable.smul continuous_snd.stronglyMeasurable
  exact (continuous_const_smul (ν ^ 2)⁻¹).measurable.comp
    hsm.integral_prod_right'.measurable

/-! ### Part 1: Scalar Hoeffding Concentration for `empUniversalObj` -/

/-- Two-sided Hoeffding inequality for independent `[0, C]`-bounded real random variables with
common mean `m`. -/
theorem hoeffding_iid_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) {C η m : ℝ}
    (hC : 0 ≤ C) (hη₀ : 0 < η) (hη₁ : η < 1)
    {Z : Fin N → Ω → ℝ} (hZ_ind : iIndepFun Z μ)
    (hZm : ∀ i : Fin N, AEMeasurable (Z i) μ)
    (hZb : ∀ i : Fin N, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc 0 C)
    (hZmean : ∀ i : Fin N, ∫ ω, Z i ω ∂μ = m) :
    1 - η / 2 ≤
      μ.real {ω | |(N : ℝ)⁻¹ * ∑ i : Fin N, Z i ω - m| ≤
        C * Real.sqrt (Real.log (4 / η) / (2 * N))} := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases hC.eq_or_lt with rfl | hC_pos
  · have hm0 : m = 0 := (hZmean ⟨0, hN⟩).symm.trans
      (integral_eq_zero_of_ae ((hZb ⟨0, hN⟩).mono fun _ hω ↦ le_antisymm hω.2 hω.1))
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin N, Z i ω = 0 :=
      ae_all_iff.mpr fun i ↦ (hZb i).mono fun _ hω ↦ le_antisymm hω.2 hω.1
    have hprob1 : μ.real {ω | |(N : ℝ)⁻¹ * ∑ i : Fin N, Z i ω - m| ≤
        0 * Real.sqrt (Real.log (4 / η) / (2 * N))} = 1 := by
      rw [measureReal_congr (Filter.eventuallyEqSet_univ.mpr
        (hall.mono fun ω hω ↦ by simp [hm0, hω])), probReal_univ]
    linarith
  · set ε : ℝ := C * Real.sqrt (Real.log (4 / η) / (2 * N))
    have h4η : 1 < 4 / η := by rw [one_lt_div hη₀]; linarith
    have hlog_pos : 0 < Real.log (4 / η) := Real.log_pos h4η
    have hε_nonneg : 0 ≤ ε := by positivity
    set c : ℝ≥0 := ⟨C ^ 2 / 4, by positivity⟩
    have hsubG : ∀ i : Fin N, HasSubgaussianMGF (fun ω ↦ Z i ω - m) c μ := by
      intro i
      have h_raw := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hZm i) (hZb i)
      have h_eq : (fun ω ↦ Z i ω - μ[Z i]) = (fun ω ↦ Z i ω - m) := by
        funext ω; change Z i ω - ∫ ω', Z i ω' ∂μ = Z i ω - m; rw [hZmean i]
      have h_c_eq : (‖C - 0‖₊ / 2) ^ 2 = c := by
        rw [sub_zero, Real.nnNorm_of_nonneg hC_pos.le]
        ext
        change (C / 2) ^ 2 = C ^ 2 / 4
        ring
      rwa [h_eq, h_c_eq] at h_raw
    have hind_pos : iIndepFun (fun i ω ↦ Z i ω - m) μ :=
      hZ_ind.comp (fun _ x ↦ x - m) (fun _ ↦ measurable_sub_const m)
    have hind_neg : iIndepFun (fun i ω ↦ -(Z i ω - m)) μ :=
      hZ_ind.comp (fun _ x ↦ -(x - m)) (fun _ ↦ (measurable_sub_const m).neg)
    have hsum_c : 2 * ∑ _i ∈ (Finset.univ : Finset (Fin N)), (c : ℝ) = N * C ^ 2 / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change 2 * ((N : ℝ) * (C ^ 2 / 4)) = N * C ^ 2 / 2; ring
    have hexp_eq : Real.exp (-(N * ε) ^ 2 /
        (2 * ∑ _i ∈ (Finset.univ : Finset (Fin N)), (c : ℝ))) = η / 4 := by
      have hsq : Real.sqrt (Real.log (4 / η) / (2 * N)) ^ 2 = Real.log (4 / η) / (2 * N) :=
        Real.sq_sqrt (by positivity)
      have hnum : -(N * ε) ^ 2 = -(N ^ 2 * C ^ 2 * (Real.log (4 / η) / (2 * N))) := by
        dsimp only [ε]
        calc -(N * (C * Real.sqrt (Real.log (4 / η) / (2 * N)))) ^ 2
            = -(N ^ 2 * C ^ 2 * Real.sqrt (Real.log (4 / η) / (2 * N)) ^ 2) := by ring
          _ = -(N ^ 2 * C ^ 2 * (Real.log (4 / η) / (2 * N))) := by rw [hsq]
      rw [hnum, hsum_c]
      have hdiv : -(N ^ 2 * C ^ 2 * (Real.log (4 / η) / (2 * N))) / (N * C ^ 2 / 2) =
          -Real.log (4 / η) := by field_simp [hN_pos.ne', hC_pos.ne']
      rw [hdiv, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have htail_pos : μ.real {ω | N * ε ≤ ∑ i : Fin N, (Z i ω - m)} ≤ η / 4 := by
      have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_pos
        (c := fun _ ↦ c) (s := Finset.univ) (fun i _ ↦ hsubG i) (ε := N * ε) (by positivity)
      rw [NNReal.coe_sum, hexp_eq] at h; exact h
    have htail_neg : μ.real {ω | N * ε ≤ ∑ i : Fin N, (-(Z i ω - m))} ≤ η / 4 := by
      have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_neg
        (c := fun _ ↦ c) (s := Finset.univ) (fun i _ ↦ (hsubG i).neg) (ε := N * ε)
        (by positivity)
      rw [NNReal.coe_sum, hexp_eq] at h; exact h
    let E : Set Ω := {ω | |(N : ℝ)⁻¹ * ∑ i : Fin N, Z i ω - m| ≤ ε}
    have hE_meas : NullMeasurableSet E μ := nullMeasurableSet_le
      (continuous_abs.measurable.comp_aemeasurable
        (((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hZm i).const_mul
          (N : ℝ)⁻¹).sub_const m)) aemeasurable_const
    have hcompl_sub : Eᶜ ⊆
        {ω | N * ε ≤ ∑ i : Fin N, (Z i ω - m)} ∪
          {ω | N * ε ≤ ∑ i : Fin N, (-(Z i ω - m))} := by
      intro ω hω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      have hid : (N : ℝ)⁻¹ * ∑ i : Fin N, Z i ω - m =
          (N : ℝ)⁻¹ * ∑ i : Fin N, (Z i ω - m) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN_pos.ne']
      rw [hid, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)] at hω
      have hω' : N * ε < |∑ i : Fin N, (Z i ω - m)| :=
        (mul_lt_mul_of_pos_left hω hN_pos).trans_eq (mul_inv_cancel_left₀ hN_pos.ne' _)
      rcases le_or_gt 0 (∑ i : Fin N, (Z i ω - m)) with hs | hs
      · left; rw [abs_of_nonneg hs] at hω'; exact hω'.le
      · right; rw [abs_of_neg hs, ← Finset.sum_neg_distrib] at hω'; exact hω'.le
    have hcompl_le : μ.real Eᶜ ≤ η / 2 :=
      ((measureReal_mono hcompl_sub).trans (measureReal_union_le _ _)).trans
        ((add_le_add htail_pos htail_neg).trans_eq (by ring))
    rw [probReal_compl_eq_one_sub₀ hE_meas] at hcompl_le
    linarith

/-- Concentration of the empirical universal adversarial objective `\widehat F_N(\delta)` around
the population universal objective `F(\delta)` via Hoeffding's inequality. -/
theorem uap_obj_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N n : ℕ} (hN : 0 < N) {C η : ℝ}
    (hC : 0 ≤ C) (hη₀ : 0 < η) (hη₁ : η < 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hℓ : Measurable (Function.uncurry ℓ))
    (hb : ∀ y x, 0 ≤ ℓ y x ∧ ℓ y x ≤ C) (ν : ℝ)
    {Y XStar : Fin N → Ω → EuclideanSpace ℝ (Fin n)} {Y₀ XStar₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hY_meas : ∀ i : Fin N, AEMeasurable (Y i) μ)
    (hX_meas : ∀ i : Fin N, AEMeasurable (XStar i) μ)
    (hY₀_meas : AEMeasurable Y₀ μ) (hX₀_meas : AEMeasurable XStar₀ μ)
    (h_indep : iIndepFun (fun i ω ↦ (Y i ω, XStar i ω)) μ)
    (h_map : ∀ i : Fin N,
      Measure.map (fun ω ↦ (Y i ω, XStar i ω)) μ = Measure.map (fun ω ↦ (Y₀ ω, XStar₀ ω)) μ)
    (δ : EuclideanSpace ℝ (Fin n)) :
    1 - η / 2 ≤
      μ.real {ω | |empUniversalObj f ℓ ν (fun i ↦ Y i ω) (fun i ↦ XStar i ω) δ -
          popUniversalObj f ℓ ν μ Y₀ XStar₀ δ| ≤
        C * Real.sqrt (Real.log (4 / η) / (2 * N))} := by
  let lossMap : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ smoothedAdvLoss f ℓ p.2 ν p.1 δ
  have hloss_meas : Measurable lossMap := measurable_smoothedAdvLoss hf hℓ ν δ
  let Z : Fin N → Ω → ℝ := fun i ω ↦ lossMap (Y i ω, XStar i ω)
  have hpair_meas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (Y i ω, XStar i ω)) μ :=
    fun i ↦ (hY_meas i).prodMk (hX_meas i)
  have hpair₀_meas : AEMeasurable (fun ω ↦ (Y₀ ω, XStar₀ ω)) μ := hY₀_meas.prodMk hX₀_meas
  have hZ_ind : iIndepFun Z μ := h_indep.comp (fun _ p ↦ lossMap p) (fun _ ↦ hloss_meas)
  have hZm : ∀ i : Fin N, AEMeasurable (Z i) μ :=
    fun i ↦ hloss_meas.comp_aemeasurable (hpair_meas i)
  have hZb : ∀ i : Fin N, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc 0 C := fun i ↦
    Filter.Eventually.of_forall fun ω ↦
      smoothedAdvLoss_mem_Icc (f := f) (ℓ := ℓ) (xStar := XStar i ω) (ν := ν) hC
        (hℓ.comp (hf.prodMk measurable_const)) (fun u ↦ hb (f u) (XStar i ω)) (Y i ω) δ
  have hZmean : ∀ i : Fin N, ∫ ω, Z i ω ∂μ = popUniversalObj f ℓ ν μ Y₀ XStar₀ δ := by
    intro i; rw [popUniversalObj_apply]
    change ∫ ω, lossMap (Y i ω, XStar i ω) ∂μ = ∫ ω, lossMap (Y₀ ω, XStar₀ ω) ∂μ
    rw [← integral_map (hpair_meas i) hloss_meas.aestronglyMeasurable, h_map i,
      integral_map hpair₀_meas hloss_meas.aestronglyMeasurable]
  simpa only [empUniversalObj_apply, Z, lossMap] using
    hoeffding_iid_Icc hN hC hη₀ hη₁ hZ_ind hZm hZb hZmean

/-! ### Part 2: Matrix Concentration for `empSecondMomentMatrix` -/

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_and_integral_sum_finset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun ω ↦ ∑ j ∈ insert i s, f j ω) = fun ω ↦ f i ω + ∑ j ∈ s, f j ω := by
      funext ω; exact Finset.sum_insert hi
    rw [hfun]
    exact ⟨(hf i (Finset.mem_insert_self i s)).add hint_s,
      (integral_add (hf i (Finset.mem_insert_self i s)) hint_s).trans
        (by rw [Finset.sum_insert hi, heq_s])⟩

private def outerProdMat {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec v.ofLp v.ofLp

private lemma outerProdMat_isSymm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (outerProdMat v).IsSymm := by
  ext j k; simp [outerProdMat, Matrix.vecMulVec_apply, mul_comm]

private lemma dotProduct_outerProdMat_mulVec {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℝ) :
    x ⬝ᵥ outerProdMat v *ᵥ x = (x ⬝ᵥ v.ofLp) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, outerProdMat, Matrix.vecMulVec_apply, sq,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma outerProdMat_posSemidef {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (outerProdMat v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (outerProdMat_isSymm v)) fun x ↦ ?_
  rw [star_trivial, dotProduct_outerProdMat_mulVec]; exact sq_nonneg _

private lemma outerProdMat_le_norm_sq_smul_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    outerProdMat v ≤ (‖v‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isSymm_one.smul (‖v‖ ^ 2)).sub (outerProdMat_isSymm v))) fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_outerProdMat_mulVec]
  have hnorm_x : x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hinner : x ⬝ᵥ v.ofLp = ⟪WithLp.toLp 2 x, v⟫_ℝ := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  have hcs : (x ⬝ᵥ v.ofLp) ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [hinner, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (WithLp.toLp 2 x) v) 2
  rw [hnorm_x]; linarith

private lemma outerProdMat_opNorm_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖outerProdMat v‖ ≤ ‖v‖ ^ 2 := by
  rw [← (outerProdMat_posSemidef v).lambdaMax_eq_norm]
  by_cases hn : 0 < n
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [(outerProdMat_isSymm v).lambdaMax_le_iff_le_smul_one]
    exact outerProdMat_le_norm_sq_smul_one v
  · have _ : IsEmpty (Fin n) := ⟨fun i ↦ hn i.pos⟩
    rw [Matrix.lambdaMax_empty]; exact sq_nonneg _

private lemma outerProdMat_le_sq_smul_one_of_norm_le {n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hv : ‖v‖ ≤ L) :
    outerProdMat v ≤ (L ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  (outerProdMat_le_norm_sq_smul_one v).trans
    (Matrix.le_iff.mpr (by
      rw [← sub_smul]
      exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hv 2))))

private lemma continuous_outerProdMat {n : ℕ} :
    Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ outerProdMat v) :=
  continuous_pi fun j ↦ continuous_pi fun k ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))).mul
      ((continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)))

private lemma continuous_empSecondMomentMatrix {N n : ℕ} :
    Continuous (fun w : Fin N → EuclideanSpace ℝ (Fin n) ↦ empSecondMomentMatrix w) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  simp_rw [empSecondMomentMatrix_apply]
  exact continuous_const.mul
    (continuous_sum_finset Finset.univ fun i _ ↦
      ((continuous_apply j).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_apply i))).mul
        ((continuous_apply k).comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_apply i))))

private def entryCLM {n : ℕ} (j k : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def quadCLM {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ x ⬝ᵥ A *ᵥ x
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private def mulVecEntryCLM {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (A *ᵥ x) j
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec]
      map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec] }

private lemma integrable_outerProdMat {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : Ω → EuclideanSpace ℝ (Fin n)}
    (hq_meas : AEMeasurable q μ) {L : ℝ} (hq_bdd : ∀ᵐ ω ∂μ, ‖q ω‖ ≤ L) :
    Integrable (fun ω ↦ outerProdMat (q ω)) μ := by
  refine Integrable.of_bound
    (continuous_outerProdMat.measurable.comp_aemeasurable hq_meas).aestronglyMeasurable
    (L ^ 2) ?_
  filter_upwards [hq_bdd] with ω hω
  exact (outerProdMat_opNorm_le (q ω)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2)

private lemma integral_outerProdMat_eq_popSecondMomentMatrix {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {q₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hq₀_meas : AEMeasurable q₀ μ) {L : ℝ} (hq₀_bdd : ∀ᵐ ω ∂μ, ‖q₀ ω‖ ≤ L) :
    ∫ ω, outerProdMat (q₀ ω) ∂μ = popSecondMomentMatrix μ q₀ := by
  have hint := integrable_outerProdMat hq₀_meas hq₀_bdd
  ext j k
  change (entryCLM j k) (∫ ω, outerProdMat (q₀ ω) ∂μ) = popSecondMomentMatrix μ q₀ j k
  rw [← (entryCLM j k).integral_comp_comm hint]; rfl

private lemma popSecondMomentMatrix_le_sq_smul_one {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {q₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hq₀_meas : AEMeasurable q₀ μ) {L : ℝ} (hq₀_bdd : ∀ᵐ ω ∂μ, ‖q₀ ω‖ ≤ L) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ≤ popSecondMomentMatrix μ q₀ ∧
      popSecondMomentMatrix μ q₀ ≤ (L ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hmem : MemLp q₀ 2 μ := MemLp.of_bound hq₀_meas.aestronglyMeasurable L hq₀_bdd
  refine ⟨Matrix.le_iff.mpr (by simpa using posSemidef_popSecondMomentMatrix hmem), ?_⟩
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isSymm_one.smul (L ^ 2)).sub (isSymm_popSecondMomentMatrix μ q₀))) fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, popSecondMomentMatrix_def,
    ProbabilityTheory.dotProduct_secondMomentMatrix_mulVec hmem x]
  have hint_sq : Integrable (fun ω ↦ (x ⬝ᵥ (q₀ ω).ofLp) ^ 2) μ := by
    have hdot : MemLp (fun ω ↦ ⟪WithLp.toLp 2 x, q₀ ω⟫_ℝ) 2 μ :=
      (innerSL ℝ (WithLp.toLp 2 x)).comp_memLp' hmem
    have heq : (fun ω ↦ (x ⬝ᵥ (q₀ ω).ofLp) ^ 2) = fun ω ↦ ‖⟪WithLp.toLp 2 x, q₀ ω⟫_ℝ‖ ^ 2 := by
      funext ω; rw [Real.norm_eq_abs, sq_abs]; congr 1
      rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    rw [heq]; exact hdot.integrable_norm_pow two_ne_zero
  have hae : ∀ᵐ ω ∂μ, (x ⬝ᵥ (q₀ ω).ofLp) ^ 2 ≤ L ^ 2 * (x ⬝ᵥ x) := by
    filter_upwards [hq₀_bdd] with ω hω
    have hinner : x ⬝ᵥ (q₀ ω).ofLp = ⟪WithLp.toLp 2 x, q₀ ω⟫_ℝ := by
      rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    have hnorm_x : x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    calc
      (x ⬝ᵥ (q₀ ω).ofLp) ^ 2 = |⟪WithLp.toLp 2 x, q₀ ω⟫_ℝ| ^ 2 := by rw [hinner, sq_abs]
      _ ≤ (‖WithLp.toLp 2 x‖ * ‖q₀ ω‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (WithLp.toLp 2 x) (q₀ ω)) 2
      _ ≤ (‖WithLp.toLp 2 x‖ * L) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hω (norm_nonneg _)) 2
      _ = L ^ 2 * (x ⬝ᵥ x) := by rw [hnorm_x]; ring
  have hint_le : ∫ ω, (x ⬝ᵥ (q₀ ω).ofLp) ^ 2 ∂μ ≤ L ^ 2 * (x ⬝ᵥ x) :=
    (integral_mono_ae hint_sq (integrable_const _) hae).trans_eq (by simp)
  linarith

private lemma empSecondMomentMatrix_le_sq_smul_one {N n : ℕ} (hN : 0 < N)
    {w : Fin N → EuclideanSpace ℝ (Fin n)} {L : ℝ} (hw : ∀ i : Fin N, ‖w i‖ ≤ L) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ≤ empSecondMomentMatrix w ∧
      empSecondMomentMatrix w ≤ (L ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨Matrix.le_iff.mpr (by simpa using posSemidef_empSecondMomentMatrix w), ?_⟩
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      ((Matrix.isSymm_one.smul (L ^ 2)).sub (isSymm_empSecondMomentMatrix w))) fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_empSecondMomentMatrix_mulVec]
  have hsum_le : ∑ i : Fin N, (x ⬝ᵥ (w i).ofLp) ^ 2 ≤ (N : ℝ) * (L ^ 2 * (x ⬝ᵥ x)) := by
    calc
      ∑ i : Fin N, (x ⬝ᵥ (w i).ofLp) ^ 2 ≤ ∑ _i : Fin N, L ^ 2 * (x ⬝ᵥ x) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hq_i := (Matrix.le_iff.mp
              (outerProdMat_le_sq_smul_one_of_norm_le (hw i))).re_dotProduct_nonneg x
            simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
              Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
              dotProduct_outerProdMat_mulVec, sub_nonneg] at hq_i
            exact hq_i
      _ = (N : ℝ) * (L ^ 2 * (x ⬝ᵥ x)) := by simp
  have hinv_le : (N : ℝ)⁻¹ * ∑ i : Fin N, (x ⬝ᵥ (w i).ofLp) ^ 2 ≤ L ^ 2 * (x ⬝ᵥ x) :=
    (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hN_pos.ne' _)
  linarith

private lemma ae_norm_le_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {q q₀ : Ω → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hq : AEMeasurable q μ) (hq₀ : AEMeasurable q₀ μ)
    (hmap : Measure.map q μ = Measure.map q₀ μ)
    (hbdd : ∀ᵐ ω ∂μ, ‖q ω‖ ≤ L) :
    ∀ᵐ ω ∂μ, ‖q₀ ω‖ ≤ L := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {v | ‖v‖ ≤ L}
  have hSc : MeasurableSet Sᶜ := (isClosed_le continuous_norm continuous_const).measurableSet.compl
  have h0 : μ (q ⁻¹' Sᶜ) = 0 := ae_iff.mp hbdd
  rw [← Measure.map_apply_of_aemeasurable hq hSc, hmap,
    Measure.map_apply_of_aemeasurable hq₀ hSc] at h0
  rw [ae_iff]; exact h0

private lemma norm_sub_le_of_between_zero_and_smul_one {n : ℕ} [Nonempty (Fin n)]
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {c : ℝ}
    (hA0 : 0 ≤ A) (hAc : A ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hB0 : 0 ≤ B) (hBc : B ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ‖A - B‖ ≤ c := by
  have hdiff_symm : (A - B).IsSymm := hA.sub hB
  have hdiff_le : A - B ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.le_iff] at hAc hB0 ⊢
    rw [show c • (1 : Matrix (Fin n) (Fin n) ℝ) - (A - B) = (c • 1 - A) + B by abel]
    exact hAc.add (by simpa only [sub_zero] using hB0)
  have hneg_le : -(A - B) ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [neg_sub, Matrix.le_iff]; rw [Matrix.le_iff] at hBc hA0
    rw [show c • (1 : Matrix (Fin n) (Fin n) ℝ) - (B - A) = (c • 1 - B) + A by abel]
    exact hBc.add (by simpa only [sub_zero] using hA0)
  rw [hdiff_symm.norm_le_iff_lambdaMax_le, hdiff_symm.lambdaMax_le_iff_le_smul_one,
    hdiff_symm.neg.lambdaMax_le_iff_le_smul_one]
  exact ⟨hdiff_le, hneg_le⟩

private lemma integral_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {m : ℝ}
    (hY : Integrable Y μ) (hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ)
    (hm : ∫ ω, Y ω ∂μ = m) :
    ∫ ω, (Y ω - m) ^ 2 ∂μ ≤ ∫ ω, Y ω ^ 2 ∂μ := by
  have hlin : Integrable (fun ω ↦ 2 * m * Y ω) μ := hY.const_mul (2 * m)
  have hconst : Integrable (fun _ : Ω ↦ m ^ 2) μ := integrable_const (m ^ 2)
  have hexp : (fun ω ↦ (Y ω - m) ^ 2) = fun ω ↦ (Y ω ^ 2 - 2 * m * Y ω) + m ^ 2 := by
    funext ω; ring
  rw [hexp, integral_add (f := fun ω ↦ Y ω ^ 2 - 2 * m * Y ω) (g := fun _ ↦ m ^ 2)
    (hY2.sub hlin) hconst, integral_sub hY2 hlin, integral_const_mul, hm,
    integral_const, probReal_univ, smul_eq_mul]
  nlinarith [sq_nonneg m]

private lemma integrable_mulVec_coord_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {q : Ω → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hL : 0 ≤ L) (hq_bdd : ∀ᵐ ω ∂μ, ‖q ω‖ ≤ L)
    (hM_int : Integrable (fun ω ↦ outerProdMat (q ω)) μ) (x : Fin n → ℝ) (j : Fin n) :
    Integrable (fun ω ↦ (outerProdMat (q ω) *ᵥ x) j ^ 2) μ := by
  have hY : Integrable (fun ω ↦ (outerProdMat (q ω) *ᵥ x) j) μ :=
    (mulVecEntryCLM x j).integrable_comp hM_int
  have hY_bdd : ∀ᵐ ω ∂μ, ‖(outerProdMat (q ω) *ᵥ x) j‖ ≤ L ^ 2 * ∑ k : Fin n, |x k| := by
    filter_upwards [hq_bdd] with ω hω
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc
      |∑ k : Fin n, outerProdMat (q ω) j k * x k|
          ≤ ∑ k : Fin n, |outerProdMat (q ω) j k * x k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, L ^ 2 * |x k| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, outerProdMat, Matrix.vecMulVec_apply]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have hqj : |q ω j| ≤ L := by
            have h := PiLp.norm_apply_le (q ω) j; rw [Real.norm_eq_abs] at h; exact h.trans hω
          have hqk : |q ω k| ≤ L := by
            have h := PiLp.norm_apply_le (q ω) k; rw [Real.norm_eq_abs] at h; exact h.trans hω
          exact (abs_mul _ _).le.trans ((mul_le_mul hqj hqk (abs_nonneg _) hL).trans_eq (sq L).symm)
      _ = L ^ 2 * ∑ k : Fin n, |x k| := (Finset.mul_sum _ _ _).symm
  refine Integrable.of_bound (hY.aestronglyMeasurable.pow 2)
    ((L ^ 2 * ∑ k : Fin n, |x k|) ^ 2) ?_
  filter_upwards [hY_bdd] with ω hω
  rw [Real.norm_eq_abs, abs_sq]
  have h' : |(outerProdMat (q ω) *ᵥ x) j| ≤ L ^ 2 * ∑ k : Fin n, |x k| := by
    simpa only [Real.norm_eq_abs] using hω
  calc (outerProdMat (q ω) *ᵥ x) j ^ 2
      = |(outerProdMat (q ω) *ᵥ x) j| ^ 2 := (sq_abs _).symm
    _ ≤ (L ^ 2 * ∑ k : Fin n, |x k|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h' 2

private lemma sum_integral_centered_outerProdMat_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N n : ℕ} (hN : 0 < N) {L : ℝ} (hL : 0 ≤ L)
    {q : Fin N → Ω → EuclideanSpace ℝ (Fin n)} {q₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hq_meas : ∀ i : Fin N, AEMeasurable (q i) μ) (hq₀_meas : AEMeasurable q₀ μ)
    (hq_map : ∀ i : Fin N, Measure.map (q i) μ = Measure.map q₀ μ)
    (hq_bdd : ∀ i : Fin N, ∀ᵐ ω ∂μ, ‖q i ω‖ ≤ L)
    (hq₀_bdd : ∀ᵐ ω ∂μ, ‖q₀ ω‖ ≤ L) :
    ∑ i ∈ (Finset.univ : Finset (Fin N)),
      ∫ ω, ((N : ℝ)⁻¹ • (outerProdMat (q i ω) - popSecondMomentMatrix μ q₀)) ^ 2 ∂μ ≤
        (L ^ 4 / N) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let sigmaPop : Matrix (Fin n) (Fin n) ℝ := popSecondMomentMatrix μ q₀
  have hSigma_symm : sigmaPop.IsSymm := isSymm_popSecondMomentMatrix μ q₀
  have hSigma_int : ∫ ω, outerProdMat (q₀ ω) ∂μ = sigmaPop :=
    integral_outerProdMat_eq_popSecondMomentMatrix hq₀_meas hq₀_bdd
  let Z : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ :=
    fun i ω ↦ (N : ℝ)⁻¹ • (outerProdMat (q i ω) - sigmaPop)
  have hM_int_i : ∀ i : Fin N, Integrable (fun ω ↦ outerProdMat (q i ω)) μ :=
    fun i ↦ integrable_outerProdMat (hq_meas i) (hq_bdd i)
  have hM_exp_i : ∀ i : Fin N, ∫ ω, outerProdMat (q i ω) ∂μ = sigmaPop := by
    intro i
    rw [← hSigma_int, ← integral_map (hq_meas i) continuous_outerProdMat.aestronglyMeasurable,
      hq_map i, integral_map hq₀_meas continuous_outerProdMat.aestronglyMeasurable]
  have hZ_symm : ∀ i : Fin N, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun i ↦
    Filter.Eventually.of_forall fun ω ↦ ((outerProdMat_isSymm (q i ω)).sub hSigma_symm).smul _
  have hZsq_int : ∀ i : Fin N, Integrable (fun ω ↦ (Z i ω) ^ 2) μ := by
    intro i
    have hZ_cont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
        (N : ℝ)⁻¹ • (outerProdMat v - sigmaPop)) :=
      (continuous_const_smul (N : ℝ)⁻¹).comp (continuous_outerProdMat.sub continuous_const)
    refine Integrable.of_bound
      ((hZ_cont.measurable.comp_aemeasurable (hq_meas i)).pow_const 2).aestronglyMeasurable
      (((N : ℝ)⁻¹ * (L ^ 2 + ‖sigmaPop‖)) ^ 2) ?_
    filter_upwards [hq_bdd i] with ω hω
    have hnorm_z : ‖Z i ω‖ ≤ (N : ℝ)⁻¹ * (L ^ 2 + ‖sigmaPop‖) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      have hsub : ‖outerProdMat (q i ω) - sigmaPop‖ ≤ L ^ 2 + ‖sigmaPop‖ :=
        (norm_sub_le _ _).trans (by
          linarith [(outerProdMat_opNorm_le (q i ω)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2)])
      exact mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hN_pos.le)
    exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm_z 2)
  have hsum_symm : (∑ i ∈ (Finset.univ : Finset (Fin N)), ∫ ω, (Z i ω) ^ 2 ∂μ).IsSymm := by
    ext j k; simp only [Matrix.transpose_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (entryCLM k j) (∫ ω, (Z i ω) ^ 2 ∂μ) = (entryCLM j k) (∫ ω, (Z i ω) ^ 2 ∂μ)
    rw [← (entryCLM k j).integral_comp_comm (hZsq_int i),
      ← (entryCLM j k).integral_comp_comm (hZsq_int i)]
    refine integral_congr_ae ?_
    filter_upwards [hZ_symm i] with ω hω
    have hsq_s : ((Z i ω) ^ 2).IsSymm := by rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hω.eq]
    exact congr_fun (congr_fun hsq_s.eq j) k
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul (L ^ 4 / N)).sub hsum_symm))
    fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  have hquad_sq : ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.IsSymm →
      x ⬝ᵥ (A ^ 2) *ᵥ x = ∑ j : Fin n, (A *ᵥ x) j ^ 2 := by
    intro A hA
    rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hA.eq, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  have hmem_q₀ : MemLp q₀ 2 μ := MemLp.of_bound hq₀_meas.aestronglyMeasurable L hq₀_bdd
  have hSigma_quad_le : x ⬝ᵥ sigmaPop *ᵥ x ≤ L ^ 2 * (x ⬝ᵥ x) := by
    have hle := (Matrix.le_iff.mp
      (popSecondMomentMatrix_le_sq_smul_one hq₀_meas hq₀_bdd).2).re_dotProduct_nonneg x
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hle
    exact hle
  have hdot_cont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ (x ⬝ᵥ v.ofLp) ^ 2) := by
    have hlin : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ x ⬝ᵥ v.ofLp) := by
      simp_rw [dotProduct]
      exact continuous_sum_finset Finset.univ fun k _ ↦
        continuous_const.mul
          ((continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)))
    exact hlin.pow 2
  have hterm_le : ∀ i : Fin N,
      x ⬝ᵥ (∫ ω, (Z i ω) ^ 2 ∂μ) *ᵥ x ≤ (N : ℝ)⁻¹ ^ 2 * L ^ 4 * (x ⬝ᵥ x) := by
    intro i
    change (quadCLM x) (∫ ω, (Z i ω) ^ 2 ∂μ) ≤ (N : ℝ)⁻¹ ^ 2 * L ^ 4 * (x ⬝ᵥ x)
    rw [← (quadCLM x).integral_comp_comm (hZsq_int i)]
    change ∫ ω, x ⬝ᵥ (Z i ω) ^ 2 *ᵥ x ∂μ ≤ (N : ℝ)⁻¹ ^ 2 * L ^ 4 * (x ⬝ᵥ x)
    have hZ_sq_quad : ∀ ω : Ω,
        x ⬝ᵥ (Z i ω) ^ 2 *ᵥ x =
          (N : ℝ)⁻¹ ^ 2 *
            ∑ j : Fin n, ((outerProdMat (q i ω) *ᵥ x) j - (sigmaPop *ᵥ x) j) ^ 2 := by
      intro ω; dsimp only [Z]
      rw [smul_pow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hquad_sq ((outerProdMat_isSymm (q i ω)).sub hSigma_symm)]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.sub_mulVec, Pi.sub_apply]
    simp_rw [hZ_sq_quad, integral_const_mul]
    have hY2_int : ∀ j : Fin n, Integrable (fun ω ↦ (outerProdMat (q i ω) *ᵥ x) j ^ 2) μ :=
      integrable_mulVec_coord_sq hL (hq_bdd i) (hM_int_i i) x
    have hcoord_int : ∀ j : Fin n,
        Integrable (fun ω ↦ ((outerProdMat (q i ω) *ᵥ x) j - (sigmaPop *ᵥ x) j) ^ 2) μ := by
      intro j
      have hY : Integrable (fun ω ↦ (outerProdMat (q i ω) *ᵥ x) j) μ :=
        (mulVecEntryCLM x j).integrable_comp (hM_int_i i)
      have hexp_eq : (fun ω ↦ ((outerProdMat (q i ω) *ᵥ x) j - (sigmaPop *ᵥ x) j) ^ 2) =
          fun ω ↦ ((outerProdMat (q i ω) *ᵥ x) j ^ 2 -
            2 * (sigmaPop *ᵥ x) j * (outerProdMat (q i ω) *ᵥ x) j) + (sigmaPop *ᵥ x) j ^ 2 := by
        funext ω; ring
      rw [hexp_eq]; exact ((hY2_int j).sub (hY.const_mul _)).add (integrable_const _)
    have hsum_coord :
        ∫ ω, ∑ j : Fin n, ((outerProdMat (q i ω) *ᵥ x) j - (sigmaPop *ᵥ x) j) ^ 2 ∂μ ≤
          ∫ ω, x ⬝ᵥ outerProdMat (q i ω) ^ 2 *ᵥ x ∂μ := by
      rw [(integrable_and_integral_sum_finset Finset.univ fun j _ ↦ hcoord_int j).2]
      calc ∑ j : Fin n, ∫ ω, ((outerProdMat (q i ω) *ᵥ x) j - (sigmaPop *ᵥ x) j) ^ 2 ∂μ
          ≤ ∑ j : Fin n, ∫ ω, (outerProdMat (q i ω) *ᵥ x) j ^ 2 ∂μ :=
            Finset.sum_le_sum fun j _ ↦ integral_sub_mean_sq_le
              ((mulVecEntryCLM x j).integrable_comp (hM_int_i i)) (hY2_int j)
              (by
                change ∫ ω, (mulVecEntryCLM x j) (outerProdMat (q i ω)) ∂μ =
                  (mulVecEntryCLM x j) sigmaPop
                rw [(mulVecEntryCLM x j).integral_comp_comm (hM_int_i i), hM_exp_i i])
        _ = ∫ ω, ∑ j : Fin n, (outerProdMat (q i ω) *ᵥ x) j ^ 2 ∂μ :=
            (integrable_and_integral_sum_finset Finset.univ fun j _ ↦ hY2_int j).2.symm
        _ = ∫ ω, x ⬝ᵥ outerProdMat (q i ω) ^ 2 *ᵥ x ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
              (hquad_sq (outerProdMat_isSymm (q i ω))).symm)
    have hMsq_quad : ∀ v : EuclideanSpace ℝ (Fin n),
        x ⬝ᵥ outerProdMat v ^ 2 *ᵥ x = ‖v‖ ^ 2 * (x ⬝ᵥ v.ofLp) ^ 2 := by
      intro v; rw [hquad_sq (outerProdMat_isSymm v), EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ j : Fin n, (outerProdMat v *ᵥ x) j ^ 2 = v j ^ 2 * (x ⬝ᵥ v.ofLp) ^ 2 := by
        intro j
        have hmul : (outerProdMat v *ᵥ x) j = v j * (x ⬝ᵥ v.ofLp) := by
          simp only [Matrix.mulVec, dotProduct, outerProdMat, Matrix.vecMulVec_apply,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hmul, mul_pow]
      simp_rw [hcoord, ← Finset.sum_mul, Real.norm_eq_abs, sq_abs]
    have hMsq_int : Integrable (fun ω ↦ outerProdMat (q i ω) ^ 2) μ := by
      refine Integrable.of_bound
        (((continuous_outerProdMat.pow 2).measurable.comp_aemeasurable
          (hq_meas i)).aestronglyMeasurable) ((L ^ 2) ^ 2) ?_
      filter_upwards [hq_bdd i] with ω hω
      exact (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _)
        ((outerProdMat_opNorm_le (q i ω)).trans (pow_le_pow_left₀ (norm_nonneg _) hω 2)) 2)
    have hdot_int : Integrable (fun ω ↦ L ^ 2 * (x ⬝ᵥ (q i ω).ofLp) ^ 2) μ := by
      have hbound : ∀ᵐ ω ∂μ, ‖(x ⬝ᵥ (q i ω).ofLp) ^ 2‖ ≤ (‖WithLp.toLp 2 x‖ * L) ^ 2 := by
        filter_upwards [hq_bdd i] with ω hω
        rw [Real.norm_eq_abs, abs_sq]
        have hinner : x ⬝ᵥ (q i ω).ofLp = ⟪WithLp.toLp 2 x, q i ω⟫_ℝ := by
          rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
        rw [hinner, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_real_inner_le_norm (WithLp.toLp 2 x) (q i ω)).trans
            (mul_le_mul_of_nonneg_left hω (norm_nonneg _))) 2
      exact (Integrable.of_bound
        (hdot_cont.measurable.comp_aemeasurable (hq_meas i)).aestronglyMeasurable
        ((‖WithLp.toLp 2 x‖ * L) ^ 2) hbound).const_mul (L ^ 2)
    have hMsq_le : ∫ ω, x ⬝ᵥ outerProdMat (q i ω) ^ 2 *ᵥ x ∂μ ≤ L ^ 4 * (x ⬝ᵥ x) := by
      calc ∫ ω, x ⬝ᵥ outerProdMat (q i ω) ^ 2 *ᵥ x ∂μ
          ≤ ∫ ω, L ^ 2 * (x ⬝ᵥ (q i ω).ofLp) ^ 2 ∂μ := by
            refine integral_mono_ae ((quadCLM x).integrable_comp hMsq_int) hdot_int ?_
            filter_upwards [hq_bdd i] with ω hω
            rw [hMsq_quad]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hω 2) (sq_nonneg _)
        _ = L ^ 2 * ∫ ω, (x ⬝ᵥ (q i ω).ofLp) ^ 2 ∂μ := integral_const_mul _ _
        _ = L ^ 2 * ∫ ω, (x ⬝ᵥ (q₀ ω).ofLp) ^ 2 ∂μ := by
            congr 1; rw [← integral_map (hq_meas i) hdot_cont.aestronglyMeasurable, hq_map i,
              integral_map hq₀_meas hdot_cont.aestronglyMeasurable]
        _ = L ^ 2 * (x ⬝ᵥ sigmaPop *ᵥ x) := by
            dsimp only [sigmaPop]
            rw [popSecondMomentMatrix_def,
              ProbabilityTheory.dotProduct_secondMomentMatrix_mulVec hmem_q₀ x]
        _ ≤ L ^ 2 * (L ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hSigma_quad_le (sq_nonneg L)
        _ = L ^ 4 * (x ⬝ᵥ x) := by ring
    calc (N : ℝ)⁻¹ ^ 2 *
          ∫ ω, ∑ j : Fin n, ((outerProdMat (q i ω) *ᵥ x) j - (sigmaPop *ᵥ x) j) ^ 2 ∂μ
        ≤ (N : ℝ)⁻¹ ^ 2 * ∫ ω, x ⬝ᵥ outerProdMat (q i ω) ^ 2 *ᵥ x ∂μ :=
          mul_le_mul_of_nonneg_left hsum_coord (sq_nonneg _)
      _ ≤ (N : ℝ)⁻¹ ^ 2 * (L ^ 4 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hMsq_le (sq_nonneg _)
      _ = (N : ℝ)⁻¹ ^ 2 * L ^ 4 * (x ⬝ᵥ x) := by ring
  have hsum_le : ∑ i ∈ (Finset.univ : Finset (Fin N)), x ⬝ᵥ (∫ ω, (Z i ω) ^ 2 ∂μ) *ᵥ x ≤
      (L ^ 4 / N) * (x ⬝ᵥ x) := by
    calc ∑ i ∈ (Finset.univ : Finset (Fin N)), x ⬝ᵥ (∫ ω, (Z i ω) ^ 2 ∂μ) *ᵥ x
        ≤ ∑ _i ∈ (Finset.univ : Finset (Fin N)), (N : ℝ)⁻¹ ^ 2 * L ^ 4 * (x ⬝ᵥ x) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (N : ℝ) * ((N : ℝ)⁻¹ ^ 2 * L ^ 4 * (x ⬝ᵥ x)) := by simp
      _ = (L ^ 4 / N) * (x ⬝ᵥ x) := by field_simp [hN_pos.ne']
  exact sub_nonneg.mpr hsum_le

/-- Sharp operator-norm concentration for the empirical second-moment matrix `\widehat\Sigma_q`
around `\Sigma_q` with prefactor `2\sqrt{2}`. -/
theorem sigma_concentration_sharp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {L η : ℝ}
    (hL : 0 ≤ L) (hη₀ : 0 < η) (hη₁ : η < 1)
    {q : Fin N → Ω → EuclideanSpace ℝ (Fin n)} {q₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hq_ind : iIndepFun q μ) (hq_meas : ∀ i : Fin N, AEMeasurable (q i) μ)
    (hq₀_meas : AEMeasurable q₀ μ)
    (hq_map : ∀ i : Fin N, Measure.map (q i) μ = Measure.map q₀ μ)
    (hq_bdd : ∀ i : Fin N, ∀ᵐ ω ∂μ, ‖q i ω‖ ≤ L) :
    1 - η / 2 ≤
      μ.real {ω | ‖empSecondMomentMatrix (fun i ↦ q i ω) - popSecondMomentMatrix μ q₀‖ ≤
        2 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log (4 * n / η) / N)} := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq₀_bdd : ∀ᵐ ω ∂μ, ‖q₀ ω‖ ≤ L :=
    ae_norm_le_of_map_eq (hq_meas ⟨0, hN⟩) hq₀_meas (hq_map ⟨0, hN⟩) (hq_bdd ⟨0, hN⟩)
  let sigmaPop : Matrix (Fin n) (Fin n) ℝ := popSecondMomentMatrix μ q₀
  have hSigma_symm : sigmaPop.IsSymm := isSymm_popSecondMomentMatrix μ q₀
  obtain ⟨hSigma_nonneg, hSigma_le⟩ := popSecondMomentMatrix_le_sq_smul_one hq₀_meas hq₀_bdd
  have hSigma_int : ∫ ω, outerProdMat (q₀ ω) ∂μ = sigmaPop :=
    integral_outerProdMat_eq_popSecondMomentMatrix hq₀_meas hq₀_bdd
  have hae_diff_norm : ∀ᵐ ω ∂μ, ‖empSecondMomentMatrix (fun i ↦ q i ω) - sigmaPop‖ ≤ L ^ 2 := by
    filter_upwards [ae_all_iff.mpr hq_bdd] with ω hω
    obtain ⟨hemp_nonneg, hemp_le⟩ := empSecondMomentMatrix_le_sq_smul_one hN hω
    exact norm_sub_le_of_between_zero_and_smul_one
      (isSymm_empSecondMomentMatrix (fun i ↦ q i ω)) hSigma_symm
      hemp_nonneg hemp_le hSigma_nonneg hSigma_le
  rcases hL.eq_or_lt with rfl | hL_pos
  · have hprob1 : μ.real {ω | ‖empSecondMomentMatrix (fun i ↦ q i ω) - sigmaPop‖ ≤
        2 * Real.sqrt 2 * (0 : ℝ) ^ 2 * Real.sqrt (Real.log (4 * n / η) / N)} = 1 := by
      have hae0 : ∀ᵐ ω ∂μ, ‖empSecondMomentMatrix (fun i ↦ q i ω) - sigmaPop‖ ≤
          2 * Real.sqrt 2 * (0 : ℝ) ^ 2 * Real.sqrt (Real.log (4 * n / η) / N) := by
        filter_upwards [hae_diff_norm] with ω hω; simpa using hω
      rw [measureReal_congr (Filter.eventuallyEqSet_univ.mpr hae0), probReal_univ]
    linarith
  · set u : ℝ := Real.sqrt (Real.log (4 * n / η) / N)
    set s : ℝ := 2 * Real.sqrt 2 * L ^ 2 * u
    rcases lt_or_ge (5 / (2 * Real.sqrt 2)) u with hu_gt | hu_le
    · have hL2_le_s : L ^ 2 ≤ s := by
        have h1 : 5 * L ^ 2 < s := by
          have hmul : 2 * Real.sqrt 2 * (5 / (2 * Real.sqrt 2)) = 5 := by
            field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
          calc 5 * L ^ 2 = (2 * Real.sqrt 2 * (5 / (2 * Real.sqrt 2))) * L ^ 2 := by rw [hmul]
            _ < (2 * Real.sqrt 2 * u) * L ^ 2 := by gcongr
            _ = s := by dsimp only [s]; ring
        nlinarith [sq_pos_of_pos hL_pos]
      have hprob1 : μ.real {ω | ‖empSecondMomentMatrix (fun i ↦ q i ω) - sigmaPop‖ ≤ s} = 1 := by
        have haes : ∀ᵐ ω ∂μ, ‖empSecondMomentMatrix (fun i ↦ q i ω) - sigmaPop‖ ≤ s := by
          filter_upwards [hae_diff_norm] with ω hω; exact hω.trans hL2_le_s
        rw [measureReal_congr (Filter.eventuallyEqSet_univ.mpr haes), probReal_univ]
      linarith
    · let Z : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ :=
        fun i ω ↦ (N : ℝ)⁻¹ • (outerProdMat (q i ω) - sigmaPop)
      have hsum_Z : ∀ ω : Ω, ∑ i ∈ (Finset.univ : Finset (Fin N)), Z i ω =
          empSecondMomentMatrix (fun i ↦ q i ω) - sigmaPop := by
        intro ω
        simp only [Z, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_sub, empSecondMomentMatrix_def, outerProdMat]
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN_pos.ne', one_smul]
      have hZ_cont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦
          (N : ℝ)⁻¹ • (outerProdMat v - sigmaPop)) :=
        (continuous_const_smul (N : ℝ)⁻¹).comp (continuous_outerProdMat.sub continuous_const)
      have hZ_ind : iIndepFun Z μ :=
        hq_ind.comp (fun _ v ↦ (N : ℝ)⁻¹ • (outerProdMat v - sigmaPop))
          (fun _ ↦ hZ_cont.measurable)
      have hZ_meas : ∀ i : Fin N, AEMeasurable (Z i) μ :=
        fun i ↦ hZ_cont.measurable.comp_aemeasurable (hq_meas i)
      have hZ_symm : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂μ, (Z i ω).IsSymm :=
        fun i _ ↦ Filter.Eventually.of_forall fun ω ↦
          ((outerProdMat_isSymm (q i ω)).sub hSigma_symm).smul _
      have hM_exp_i : ∀ i : Fin N, ∫ ω, outerProdMat (q i ω) ∂μ = sigmaPop := by
        intro i
        rw [← hSigma_int, ← integral_map (hq_meas i) continuous_outerProdMat.aestronglyMeasurable,
          hq_map i, integral_map hq₀_meas continuous_outerProdMat.aestronglyMeasurable]
      have hZ_mean : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∫ ω, Z i ω ∂μ = 0 := by
        intro i _; simp only [Z]
        rw [integral_smul, integral_sub (integrable_outerProdMat (hq_meas i) (hq_bdd i))
          (integrable_const sigmaPop), hM_exp_i i, integral_const, probReal_univ, one_smul,
          sub_self, smul_zero]
      set b : ℝ := L ^ 2 / N
      have hZ_bdd : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ b := by
        intro i _; filter_upwards [hq_bdd i] with ω hω
        have hMi_nonneg : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ outerProdMat (q i ω) :=
          Matrix.le_iff.mpr (by simpa using outerProdMat_posSemidef (q i ω))
        have hnorm_diff : ‖outerProdMat (q i ω) - sigmaPop‖ ≤ L ^ 2 :=
          norm_sub_le_of_between_zero_and_smul_one (outerProdMat_isSymm (q i ω)) hSigma_symm
            hMi_nonneg (outerProdMat_le_sq_smul_one_of_norm_le hω) hSigma_nonneg hSigma_le
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hnorm_diff hN_pos.le
      set V : Matrix (Fin n) (Fin n) ℝ := (L ^ 4 / N) • (1 : Matrix (Fin n) (Fin n) ℝ)
      have hV_le : ∑ i ∈ (Finset.univ : Finset (Fin N)), ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V :=
        sum_integral_centered_outerProdMat_sq_le hN hL_pos.le hq_meas hq₀_meas hq_map
          hq_bdd hq₀_bdd
      have h4n_gt : 4 < 4 * (n : ℝ) / η := by
        rw [lt_div_iff₀ hη₀]; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; nlinarith
      have hlog4_gt : 1 < Real.log 4 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)]
        exact Real.exp_one_lt_d9.trans (by norm_num)
      have hlog_gt : Real.log 4 < Real.log (4 * (n : ℝ) / η) :=
        Real.log_lt_log (by norm_num) h4n_gt
      have hlog_pos : 0 < Real.log (4 * (n : ℝ) / η) := by linarith
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hlog_pos hN_pos)
      have hs_pos : 0 < s := by positivity
      have hbern := Matrix.intrinsic_matrix_bernstein_norm hZ_ind hZ_meas (by positivity)
        hZ_symm hZ_mean hZ_bdd (Matrix.PosSemidef.one.smul (by positivity)) hV_le
        hs_pos.le (Or.inl hs_pos)
      have hV_norm : ‖V‖ = L ^ 4 / N := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ← Matrix.diagonal_one,
          Matrix.l2_opNorm_diagonal]; simp
      have hV_dim : V.intrinsicDim = (n : ℝ) := by
        rw [Matrix.intrinsicDim_smul_of_pos _ (by positivity), Matrix.intrinsicDim_one,
          Fintype.card_fin]
      have hu_sq : u ^ 2 = Real.log (4 * (n : ℝ) / η) / N :=
        Real.sq_sqrt (div_nonneg hlog_pos.le hN_pos.le)
      have hexp_ge : Real.log (8 * (n : ℝ) / η) ≤ (s ^ 2 / 2) / (‖V‖ + b * s / 3) := by
        have hnum : s ^ 2 / 2 = 4 * (L ^ 4 / N) * Real.log (4 * (n : ℝ) / η) := by
          have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
          calc s ^ 2 / 2 = (4 * Real.sqrt 2 ^ 2 * L ^ 4 * u ^ 2) / 2 := by dsimp only [s]; ring
            _ = 4 * (L ^ 4 / N) * Real.log (4 * (n : ℝ) / η) := by rw [hsq2, hu_sq]; ring
        have hden : ‖V‖ + b * s / 3 = (L ^ 4 / N) * (1 + 2 * Real.sqrt 2 * u / 3) := by
          rw [hV_norm]; dsimp only [b, s]; ring
        have hratio : (s ^ 2 / 2) / (‖V‖ + b * s / 3) =
            (4 * Real.log (4 * (n : ℝ) / η)) / (1 + 2 * Real.sqrt 2 * u / 3) := by
          rw [hnum, hden]
          have hL4 : L ^ 4 / N ≠ 0 := by positivity
          field_simp [hL4]
        have hden_le : 1 + 2 * Real.sqrt 2 * u / 3 ≤ 8 / 3 := by
          have hmul : 2 * Real.sqrt 2 * (5 / (2 * Real.sqrt 2)) = 5 := by
            field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
          have h2u : 2 * Real.sqrt 2 * u ≤ 5 :=
            (mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq hmul
          linarith
        have hge32 : (3 / 2 : ℝ) * Real.log (4 * (n : ℝ) / η) ≤
            (4 * Real.log (4 * (n : ℝ) / η)) / (1 + 2 * Real.sqrt 2 * u / 3) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [hlog_pos]
        have hlog8 : Real.log (8 * (n : ℝ) / η) ≤ (3 / 2 : ℝ) * Real.log (4 * (n : ℝ) / η) := by
          have h8eq : 8 * (n : ℝ) / η = 2 * (4 * (n : ℝ) / η) := by ring
          have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
          rw [h8eq, Real.log_mul (by norm_num) (by positivity)]
          linarith
        rw [hratio]; exact hlog8.trans hge32
      have htail_le : μ.real {ω | s ≤ ‖empSecondMomentMatrix (fun i ↦ q i ω) - sigmaPop‖} ≤
          η / 2 := by
        have hsum_eq : {ω | s ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin N)), Z i ω‖} =
            {ω | s ≤ ‖empSecondMomentMatrix (fun i ↦ q i ω) - sigmaPop‖} := by
          ext ω; simp only [Set.mem_ofPred_eq, hsum_Z ω]
        rw [hsum_eq] at hbern
        calc μ.real {ω | s ≤ ‖empSecondMomentMatrix (fun i ↦ q i ω) - sigmaPop‖}
            ≤ 4 * V.intrinsicDim * Real.exp (-(s ^ 2 / 2) / (‖V‖ + b * s / 3)) := hbern
          _ = 4 * (n : ℝ) * Real.exp (-((s ^ 2 / 2) / (‖V‖ + b * s / 3))) := by
              rw [hV_dim, neg_div]
          _ ≤ 4 * (n : ℝ) * Real.exp (-Real.log (8 * (n : ℝ) / η)) := by gcongr
          _ = η / 2 := by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
              field_simp [hn_pos.ne', hη₀.ne']; ring
      let E : Set Ω := {ω | ‖empSecondMomentMatrix (fun i ↦ q i ω) - sigmaPop‖ ≤ s}
      have hE_meas : NullMeasurableSet E μ := nullMeasurableSet_le
        ((continuous_norm.comp
          (continuous_empSecondMomentMatrix.sub continuous_const)).measurable.comp_aemeasurable
          (aemeasurable_pi_iff.mpr hq_meas)) aemeasurable_const
      have hcompl_le : μ.real Eᶜ ≤ η / 2 := (measureReal_mono fun ω hω ↦ by
        simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢; exact hω.le).trans
        htail_le
      rw [probReal_compl_eq_one_sub₀ hE_meas] at hcompl_le
      change 1 - η / 2 ≤ μ.real E; linarith

/-- Operator-norm concentration of the empirical gradient second-moment matrix `\widehat\Sigma_q`
around `\Sigma_q` with constant `4\sqrt{2}`. -/
theorem sigma_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N n : ℕ} (hN : 0 < N) (hn : 0 < n) {L η : ℝ}
    (hL : 0 ≤ L) (hη₀ : 0 < η) (hη₁ : η < 1)
    {q : Fin N → Ω → EuclideanSpace ℝ (Fin n)} {q₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hq_ind : iIndepFun q μ) (hq_meas : ∀ i : Fin N, AEMeasurable (q i) μ)
    (hq₀_meas : AEMeasurable q₀ μ)
    (hq_map : ∀ i : Fin N, Measure.map (q i) μ = Measure.map q₀ μ)
    (hq_bdd : ∀ i : Fin N, ∀ᵐ ω ∂μ, ‖q i ω‖ ≤ L) :
    1 - η / 2 ≤
      μ.real {ω | ‖empSecondMomentMatrix (fun i ↦ q i ω) - popSecondMomentMatrix μ q₀‖ ≤
        4 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log (4 * n / η) / N)} := by
  refine (sigma_concentration_sharp hN hn hL hη₀ hη₁ hq_ind hq_meas hq₀_meas hq_map
    hq_bdd).trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hnonneg : 0 ≤ Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log (4 * n / η) / N) := by positivity
  linarith

/-! ### Part 3: Theorem 4.3 (`uap_concentration`) -/

/-- **Finite-sample concentration for UAP objective and UAP-PCA**: under bounded loss
`0 \le \ell \le C`, bounded per-sample gradients `\|q_i\|_2 \le L` almost surely, and positive
population eigengap `\Delta = \lambda_1(\Sigma_q) - \lambda_2(\Sigma_q) > 0`, with probability at
least `1 - \eta` the objective, second-moment, and Davis–Kahan top-eigenvector bounds hold
simultaneously for every empirical unit top eigenvector `\hat u_1`. -/
theorem uap_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N n : ℕ} (hN : 0 < N) (hn : 2 ≤ n)
    {ν C L η : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) (hL : 0 ≤ L) (hη₀ : 0 < η) (hη₁ : η < 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hℓ : Measurable (Function.uncurry ℓ))
    (hb : ∀ y x, 0 ≤ ℓ y x ∧ ℓ y x ≤ C)
    {Y XStar : Fin N → Ω → EuclideanSpace ℝ (Fin n)} {Y₀ XStar₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hY_meas : ∀ i : Fin N, AEMeasurable (Y i) μ)
    (hX_meas : ∀ i : Fin N, AEMeasurable (XStar i) μ)
    (hY₀_meas : AEMeasurable Y₀ μ) (hX₀_meas : AEMeasurable XStar₀ μ)
    (h_indep : iIndepFun (fun i ω ↦ (Y i ω, XStar i ω)) μ)
    (h_map : ∀ i : Fin N,
      Measure.map (fun ω ↦ (Y i ω, XStar i ω)) μ = Measure.map (fun ω ↦ (Y₀ ω, XStar₀ ω)) μ)
    (hq_bdd : ∀ i : Fin N,
      ∀ᵐ ω ∂μ, ‖perSampleGrad f ℓ (fun j ↦ Y j ω) (fun j ↦ XStar j ω) ν i‖ ≤ L)
    {u₁ : EuclideanSpace ℝ (Fin n)}
    (hgap : 0 < eigengap (popSecondMomentMatrix μ
      (fun ω ↦ gradient (gaussianSmoothedLoss f ℓ (XStar₀ ω) ν) (Y₀ ω))))
    (hu₁ : IsUnitTopEigenvector (popSecondMomentMatrix μ
      (fun ω ↦ gradient (gaussianSmoothedLoss f ℓ (XStar₀ ω) ν) (Y₀ ω))) u₁)
    (δ : EuclideanSpace ℝ (Fin n)) :
    let q : Fin N → Ω → EuclideanSpace ℝ (Fin n) :=
      fun i ω ↦ perSampleGrad f ℓ (fun j ↦ Y j ω) (fun j ↦ XStar j ω) ν i
    let q₀ : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω ↦ gradient (gaussianSmoothedLoss f ℓ (XStar₀ ω) ν) (Y₀ ω)
    1 - η ≤ μ.real {ω |
      |empUniversalObj f ℓ ν (fun i ↦ Y i ω) (fun i ↦ XStar i ω) δ -
          popUniversalObj f ℓ ν μ Y₀ XStar₀ δ| ≤
        C * Real.sqrt (Real.log (4 / η) / (2 * N)) ∧
      ‖empSecondMomentMatrix (fun i ↦ q i ω) - popSecondMomentMatrix μ q₀‖ ≤
        4 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log (4 * n / η) / N) ∧
      ∀ uhat₁ : EuclideanSpace ℝ (Fin n),
        IsUnitTopEigenvector (empSecondMomentMatrix (fun i ↦ q i ω)) uhat₁ →
        subspaceSinAngle uhat₁ u₁ ≤
          (4 * Real.sqrt 2 * L ^ 2 / eigengap (popSecondMomentMatrix μ q₀)) *
            Real.sqrt (Real.log (4 * n / η) / N)} := by
  intro q q₀
  have hn_pos : 0 < n := by omega
  let gradMap : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ gradient (gaussianSmoothedLoss f ℓ p.2 ν) p.1
  have hgrad_meas : Measurable gradMap := measurable_gradient_gaussianSmoothedLoss hν hC hf hℓ hb
  have hpair_meas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (Y i ω, XStar i ω)) μ :=
    fun i ↦ (hY_meas i).prodMk (hX_meas i)
  have hpair₀_meas : AEMeasurable (fun ω ↦ (Y₀ ω, XStar₀ ω)) μ := hY₀_meas.prodMk hX₀_meas
  have hq_eq : ∀ i : Fin N, q i = fun ω ↦ gradMap (Y i ω, XStar i ω) := fun i ↦
    funext fun ω ↦ perSampleGrad_apply f ℓ (fun j ↦ Y j ω) (fun j ↦ XStar j ω) ν i
  have hq_ind : iIndepFun q μ := by
    have h := h_indep.comp (fun _ p ↦ gradMap p) (fun _ ↦ hgrad_meas)
    have hfun : (fun i ↦ (fun p ↦ gradMap p) ∘ fun ω ↦ (Y i ω, XStar i ω)) = q :=
      funext fun i ↦ funext fun ω ↦ hq_eq i ▸ rfl
    rwa [hfun] at h
  have hq_meas : ∀ i : Fin N, AEMeasurable (q i) μ := fun i ↦
    hq_eq i ▸ hgrad_meas.comp_aemeasurable (hpair_meas i)
  have hq₀_meas : AEMeasurable q₀ μ := hgrad_meas.comp_aemeasurable hpair₀_meas
  have hq_map : ∀ i : Fin N, Measure.map (q i) μ = Measure.map q₀ μ := by
    intro i; rw [hq_eq i]
    change Measure.map (gradMap ∘ fun ω ↦ (Y i ω, XStar i ω)) μ =
      Measure.map (gradMap ∘ fun ω ↦ (Y₀ ω, XStar₀ ω)) μ
    rw [← AEMeasurable.map_map_of_aemeasurable hgrad_meas.aemeasurable (hpair_meas i),
      ← AEMeasurable.map_map_of_aemeasurable hgrad_meas.aemeasurable hpair₀_meas, h_map i]
  have hobj := uap_obj_concentration hN hC hη₀ hη₁ hf hℓ hb ν hY_meas hX_meas hY₀_meas hX₀_meas
    h_indep h_map δ
  have hsig := sigma_concentration_sharp hN hn_pos hL hη₀ hη₁ hq_ind hq_meas hq₀_meas hq_map
    hq_bdd
  let A₁ : Set Ω := {ω | |empUniversalObj f ℓ ν (fun i ↦ Y i ω) (fun i ↦ XStar i ω) δ -
      popUniversalObj f ℓ ν μ Y₀ XStar₀ δ| ≤ C * Real.sqrt (Real.log (4 / η) / (2 * N))}
  let A₂ : Set Ω := {ω | ‖empSecondMomentMatrix (fun i ↦ q i ω) - popSecondMomentMatrix μ q₀‖ ≤
      2 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log (4 * n / η) / N)}
  have hA₁_meas : NullMeasurableSet A₁ μ := by
    let lossMap : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p ↦ smoothedAdvLoss f ℓ p.2 ν p.1 δ
    have hm_sum : AEMeasurable (fun ω ↦ ∑ i : Fin N, lossMap (Y i ω, XStar i ω)) μ :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (measurable_smoothedAdvLoss hf hℓ ν δ).comp_aemeasurable (hpair_meas i)
    exact nullMeasurableSet_le
      (continuous_abs.measurable.comp_aemeasurable ((hm_sum.const_mul (N : ℝ)⁻¹).sub_const _))
      aemeasurable_const
  have hA₂_meas : NullMeasurableSet A₂ μ := by
    have hdiff_cont : Continuous (fun w : Fin N → EuclideanSpace ℝ (Fin n) ↦
        empSecondMomentMatrix w - popSecondMomentMatrix μ q₀) :=
      continuous_empSecondMomentMatrix.sub continuous_const
    exact nullMeasurableSet_le
      ((continuous_norm.comp hdiff_cont).measurable.comp_aemeasurable
        (aemeasurable_pi_iff.mpr hq_meas)) aemeasurable_const
  have hsub : A₁ ∩ A₂ ⊆ {ω |
      |empUniversalObj f ℓ ν (fun i ↦ Y i ω) (fun i ↦ XStar i ω) δ -
          popUniversalObj f ℓ ν μ Y₀ XStar₀ δ| ≤
        C * Real.sqrt (Real.log (4 / η) / (2 * N)) ∧
      ‖empSecondMomentMatrix (fun i ↦ q i ω) - popSecondMomentMatrix μ q₀‖ ≤
        4 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log (4 * n / η) / N) ∧
      ∀ uhat₁ : EuclideanSpace ℝ (Fin n),
        IsUnitTopEigenvector (empSecondMomentMatrix (fun i ↦ q i ω)) uhat₁ →
        subspaceSinAngle uhat₁ u₁ ≤
          (4 * Real.sqrt 2 * L ^ 2 / eigengap (popSecondMomentMatrix μ q₀)) *
            Real.sqrt (Real.log (4 * n / η) / N)} := by
    intro ω ⟨hω₁, hω₂⟩
    simp only [A₁, A₂, Set.mem_ofPred_eq] at hω₁ hω₂ ⊢
    have hnonneg : 0 ≤ Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log (4 * n / η) / N) := by positivity
    refine ⟨hω₁, by linarith, fun uhat₁ huhat₁ ↦ ?_⟩
    have hdk := davisKahan_top_eigenvector hn (isSymm_popSecondMomentMatrix μ q₀)
      (isSymm_empSecondMomentMatrix (fun i ↦ q i ω)) hu₁ huhat₁ hgap
    calc subspaceSinAngle uhat₁ u₁
        ≤ 2 * ‖empSecondMomentMatrix (fun i ↦ q i ω) - popSecondMomentMatrix μ q₀‖ /
            eigengap (popSecondMomentMatrix μ q₀) := hdk
      _ ≤ 2 * (2 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log (4 * n / η) / N)) /
            eigengap (popSecondMomentMatrix μ q₀) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hω₂ zero_le_two) hgap.le
      _ = (4 * Real.sqrt 2 * L ^ 2 / eigengap (popSecondMomentMatrix μ q₀)) *
            Real.sqrt (Real.log (4 * n / η) / N) := by ring
  have hinter_ge : 1 - η ≤ μ.real (A₁ ∩ A₂) := by
    have hA₁c : μ.real A₁ᶜ ≤ η / 2 := by rw [probReal_compl_eq_one_sub₀ hA₁_meas]; linarith
    have hA₂c : μ.real A₂ᶜ ≤ η / 2 := by rw [probReal_compl_eq_one_sub₀ hA₂_meas]; linarith
    have hcompl : μ.real (A₁ ∩ A₂)ᶜ ≤ η := by
      rw [Set.compl_inter]; exact (measureReal_union_le A₁ᶜ A₂ᶜ).trans (by linarith)
    rw [probReal_compl_eq_one_sub₀ (hA₁_meas.inter hA₂_meas)] at hcompl
    linarith
  exact hinter_ge.trans (measureReal_mono hsub)

/-- Selector corollary of `uap_concentration`: for any empirical top-eigenvector selector
`\hat u_1 : \Omega \to \mathbb{R}^n` (without requiring measurability of `\hat u_1`), the three
UAP and UAP-PCA concentration bounds hold simultaneously with probability at least `1 - \eta`. -/
theorem uap_concentration_selector {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N n : ℕ} (hN : 0 < N) (hn : 2 ≤ n)
    {ν C L η : ℝ} (hν : 0 < ν) (hC : 0 ≤ C) (hL : 0 ≤ L) (hη₀ : 0 < η) (hη₁ : η < 1)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ℓ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hℓ : Measurable (Function.uncurry ℓ))
    (hb : ∀ y x, 0 ≤ ℓ y x ∧ ℓ y x ≤ C)
    {Y XStar : Fin N → Ω → EuclideanSpace ℝ (Fin n)} {Y₀ XStar₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hY_meas : ∀ i : Fin N, AEMeasurable (Y i) μ)
    (hX_meas : ∀ i : Fin N, AEMeasurable (XStar i) μ)
    (hY₀_meas : AEMeasurable Y₀ μ) (hX₀_meas : AEMeasurable XStar₀ μ)
    (h_indep : iIndepFun (fun i ω ↦ (Y i ω, XStar i ω)) μ)
    (h_map : ∀ i : Fin N,
      Measure.map (fun ω ↦ (Y i ω, XStar i ω)) μ = Measure.map (fun ω ↦ (Y₀ ω, XStar₀ ω)) μ)
    (hq_bdd : ∀ i : Fin N,
      ∀ᵐ ω ∂μ, ‖perSampleGrad f ℓ (fun j ↦ Y j ω) (fun j ↦ XStar j ω) ν i‖ ≤ L)
    {u₁ : EuclideanSpace ℝ (Fin n)}
    (hgap : 0 < eigengap (popSecondMomentMatrix μ
      (fun ω ↦ gradient (gaussianSmoothedLoss f ℓ (XStar₀ ω) ν) (Y₀ ω))))
    (hu₁ : IsUnitTopEigenvector (popSecondMomentMatrix μ
      (fun ω ↦ gradient (gaussianSmoothedLoss f ℓ (XStar₀ ω) ν) (Y₀ ω))) u₁)
    (uhat₁Sel : Ω → EuclideanSpace ℝ (Fin n))
    (huhat₁Sel : ∀ ω : Ω, IsUnitTopEigenvector
      (empSecondMomentMatrix (fun i ↦ perSampleGrad f ℓ (fun j ↦ Y j ω) (fun j ↦ XStar j ω) ν i))
      (uhat₁Sel ω))
    (δ : EuclideanSpace ℝ (Fin n)) :
    let q : Fin N → Ω → EuclideanSpace ℝ (Fin n) :=
      fun i ω ↦ perSampleGrad f ℓ (fun j ↦ Y j ω) (fun j ↦ XStar j ω) ν i
    let q₀ : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω ↦ gradient (gaussianSmoothedLoss f ℓ (XStar₀ ω) ν) (Y₀ ω)
    1 - η ≤ μ.real {ω |
      |empUniversalObj f ℓ ν (fun i ↦ Y i ω) (fun i ↦ XStar i ω) δ -
          popUniversalObj f ℓ ν μ Y₀ XStar₀ δ| ≤
        C * Real.sqrt (Real.log (4 / η) / (2 * N)) ∧
      ‖empSecondMomentMatrix (fun i ↦ q i ω) - popSecondMomentMatrix μ q₀‖ ≤
        4 * Real.sqrt 2 * L ^ 2 * Real.sqrt (Real.log (4 * n / η) / N) ∧
      subspaceSinAngle (uhat₁Sel ω) u₁ ≤
        (4 * Real.sqrt 2 * L ^ 2 / eigengap (popSecondMomentMatrix μ q₀)) *
          Real.sqrt (Real.log (4 * n / η) / N)} := by
  refine (uap_concentration hN hn hν hC hL hη₀ hη₁ hf hℓ hb hY_meas hX_meas hY₀_meas hX₀_meas
    h_indep h_map hq_bdd hgap hu₁ δ).trans (measureReal_mono fun ω hω ↦ ?_)
  exact ⟨hω.1, hω.2.1, hω.2.2 (uhat₁Sel ω) (huhat₁Sel ω)⟩

/-! ### Part 4: Intended-Domain Joint-Inhabitation Witness -/

/-- Threshold 0–1 bit-error loss on coordinate `0` of a two-dimensional received signal:
returns `1` when `y 0 * xStar 0 < 0` and `0` otherwise. -/
@[expose] def thresholdBitLoss (y xStar : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if y 0 * xStar 0 < 0 then 1 else 0

theorem thresholdBitLoss_def (y xStar : EuclideanSpace ℝ (Fin 2)) :
    thresholdBitLoss y xStar = if y 0 * xStar 0 < 0 then 1 else 0 := rfl

@[simp, grind =] theorem thresholdBitLoss_apply (y xStar : EuclideanSpace ℝ (Fin 2)) :
    thresholdBitLoss y xStar = if y 0 * xStar 0 < 0 then 1 else 0 := rfl

/-- Joint probability measure of `2` i.i.d. received vectors in `ℝ²` over an AWGN channel
with noise standard deviation `1` and transmitted BPSK codeword `unitVec0 = (1, 0)`. -/
@[expose] def awgnJointMeasure : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
  Measure.pi (fun _ : Fin 2 ↦ awgnReceivedLaw unitVec0 1)

theorem awgnJointMeasure_def :
    awgnJointMeasure = Measure.pi (fun _ : Fin 2 ↦ awgnReceivedLaw unitVec0 1) := rfl

private lemma measurable_uncurry_thresholdBitLoss :
    Measurable (Function.uncurry thresholdBitLoss) := by
  have hmul : Continuous
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 0 * p.2 0) :=
    ((continuous_apply 0).comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_fst)).mul
      ((continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_snd))
  exact Measurable.ite
    (isOpen_lt hmul continuous_const).measurableSet measurable_const measurable_const

private lemma thresholdBitLoss_mem_Icc (y xStar : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ thresholdBitLoss y xStar ∧ thresholdBitLoss y xStar ≤ 1 := by
  rw [thresholdBitLoss_apply]; split_ifs <;> norm_num

private lemma integral_Iic_gaussianPDFReal_mul_id (a : ℝ) :
    ∫ x in Set.Iic a, ProbabilityTheory.gaussianPDFReal 0 1 x * x =
      -(√(2 * Real.pi))⁻¹ * Real.exp (-a ^ 2 / 2) := by
  let f : ℝ → ℝ := fun t ↦ -(√(2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
  let f' : ℝ → ℝ := fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 t * t
  have hderiv : ∀ x ∈ Set.Iic a, HasDerivAt f (f' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
    refine (h1.exp.const_mul (-(√(2 * Real.pi))⁻¹)).congr_deriv ?_
    change -(√(2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * -x) =
      ProbabilityTheory.gaussianPDFReal 0 1 x * x
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]; ring
  have hf'_int : IntegrableOn f' (Set.Iic a) := by
    have habs_int : Integrable (fun x : ℝ ↦ |x|) (ProbabilityTheory.gaussianReal 0 1) :=
      TauCeti.Probability.integrable_abs_gaussianReal 0 1
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul₀'
        (ProbabilityTheory.measurable_gaussianPDF 0 1).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)]
      at habs_int
    refine (habs_int.mono'
      ((ProbabilityTheory.measurable_gaussianPDFReal 0 1).mul measurable_id).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)).integrableOn
    simp only [Pi.mul_apply, id_eq, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x),
      ProbabilityTheory.toReal_gaussianPDF, smul_eq_mul, le_refl]
  have htend : Filter.Tendsto f Filter.atBot (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ -t) Filter.atBot Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop
    have h2 : Filter.Tendsto (fun t : ℝ ↦ (-t) ^ 2 / 2) Filter.atBot Filter.atTop :=
      Filter.Tendsto.atTop_div_const zero_lt_two ((Filter.tendsto_pow_atTop two_ne_zero).comp h1)
    have h3 : Filter.Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) Filter.atBot Filter.atBot := by
      have heq : (fun t : ℝ ↦ -t ^ 2 / 2) = fun t ↦ -((-t) ^ 2 / 2) := by funext t; ring
      rw [heq]; exact Filter.tendsto_neg_atTop_atBot.comp h2
    have h4 := Filter.Tendsto.const_mul (-(√(2 * Real.pi))⁻¹) (Real.tendsto_exp_atBot.comp h3)
    rw [mul_zero] at h4; exact h4
  simpa only [f, sub_zero] using
    MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hf'_int htend

private lemma gradient_gaussianSmoothedLoss_thresholdBitLoss (u : EuclideanSpace ℝ (Fin 2)) :
    gradient (gaussianSmoothedLoss id thresholdBitLoss unitVec0 1) u 0 =
      -(√(2 * Real.pi))⁻¹ * Real.exp (-u 0 ^ 2 / 2) ∧
      gradient (gaussianSmoothedLoss id thresholdBitLoss unitVec0 1) u 1 = 0 := by
  let q_vec := gradient (gaussianSmoothedLoss id thresholdBitLoss unitVec0 1) u
  have hm_u : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ thresholdBitLoss (id v) unitVec0) :=
    measurable_uncurry_thresholdBitLoss.comp (measurable_id.prodMk measurable_const)
  have hb_u : ∀ v, 0 ≤ thresholdBitLoss (id v) unitVec0 ∧ thresholdBitLoss (id v) unitVec0 ≤ 1 :=
    fun v ↦ thresholdBitLoss_mem_Icc (id v) unitVec0
  let toVec : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)
  have htoVec_meas : Measurable toVec :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      MeasurableEquiv.finTwoArrow.symm.measurable
  have htoVec_0 : ∀ p : ℝ × ℝ, toVec p 0 = p.1 := fun _ ↦ rfl
  have htoVec_1 : ∀ p : ℝ × ℝ, toVec p 1 = p.2 := fun _ ↦ rfl
  have hlaw : ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
        toVec := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
    have hpi : (fun i : Fin 2 ↦
        ProbabilityTheory.gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i) 1) =
        fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1 := by funext i; simp
    have hmp := (measurePreserving_finTwoArrow (ProbabilityTheory.gaussianReal 0 1)).symm.map_eq
    rw [hpi, ← hmp, Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
      MeasurableEquiv.finTwoArrow.symm.measurable]
    rfl
  have hinner_eq : ∀ a : EuclideanSpace ℝ (Fin 2),
      ⟪q_vec, a⟫_ℝ =
        ∫ p : ℝ × ℝ, thresholdBitLoss (u + toVec p) unitVec0 * ⟪toVec p, a⟫_ℝ
          ∂((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) := by
    intro a
    rw [stein_first_order_inner zero_lt_one zero_le_one hm_u hb_u u a]
    simp only [one_pow, inv_one, one_mul, one_smul, id_eq]
    have hint_meas : AEStronglyMeasurable
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ thresholdBitLoss (u + v) unitVec0 * ⟪v, a⟫_ℝ)
        (((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
          toVec) := by
      have hm1 : Measurable
          (fun v : EuclideanSpace ℝ (Fin 2) ↦ thresholdBitLoss (u + v) unitVec0) :=
        measurable_uncurry_thresholdBitLoss.comp
          ((measurable_const.add measurable_id).prodMk measurable_const)
      have hm2 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, a⟫_ℝ) :=
        (continuous_id.inner continuous_const).measurable
      exact (hm1.mul hm2).aestronglyMeasurable
    rw [hlaw, integral_map htoVec_meas.aemeasurable hint_meas]
  have hq0 : q_vec 0 = -(√(2 * Real.pi))⁻¹ * Real.exp (-u 0 ^ 2 / 2) := by
    have hcoord0 : q_vec 0 = ⟪q_vec, unitVec0⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [unitVec0_apply]
    rw [hcoord0, hinner_eq unitVec0]
    have hprod_fun :
        (fun p : ℝ × ℝ ↦ thresholdBitLoss (u + toVec p) unitVec0 * ⟪toVec p, unitVec0⟫_ℝ) =
          fun p : ℝ × ℝ ↦ ((if u 0 + p.1 < 0 then (1 : ℝ) else 0) * p.1) * (1 : ℝ) := by
      funext p
      have h1 : ⟪toVec p, unitVec0⟫_ℝ = p.1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [unitVec0_apply, htoVec_0 p]
      simp only [thresholdBitLoss_apply, h1, PiLp.add_apply, unitVec0_apply, Fin.isValue,
        ↓reduceIte, mul_one, htoVec_0 p]
    rw [hprod_fun,
      integral_prod_mul (fun x₀ : ℝ ↦ (if u 0 + x₀ < 0 then (1 : ℝ) else 0) * x₀)
        (fun _ : ℝ ↦ (1 : ℝ)),
      integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hind_eq : (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x •
        ((if u 0 + x < 0 then (1 : ℝ) else 0) * x)) =
        (Set.Iio (-u 0)).indicator (fun x : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 x * x) := by
      funext x
      by_cases hx : x < -u 0
      · have hx1 : u 0 + x < 0 := by linarith
        have hx2 : x ∈ Set.Iio (-u 0) := hx
        simp [hx1, hx2]
      · have hx1 : ¬ u 0 + x < 0 := by linarith
        have hx2 : x ∉ Set.Iio (-u 0) := hx
        simp [hx1, hx2]
    rw [hind_eq, integral_indicator measurableSet_Iio,
      Measure.restrict_congr_set Iio_ae_eq_Iic, integral_Iic_gaussianPDFReal_mul_id, neg_sq]
  have hq1 : q_vec 1 = 0 := by
    have hcoord1 : q_vec 1 = ⟪q_vec, unitVec1⟫_ℝ := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [unitVec1_apply]
    rw [hcoord1, hinner_eq unitVec1]
    have hprod_fun :
        (fun p : ℝ × ℝ ↦ thresholdBitLoss (u + toVec p) unitVec0 * ⟪toVec p, unitVec1⟫_ℝ) =
          fun p : ℝ × ℝ ↦ (if u 0 + p.1 < 0 then (1 : ℝ) else 0) * p.2 := by
      funext p
      have h1 : ⟪toVec p, unitVec1⟫_ℝ = p.2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [unitVec1_apply, htoVec_1 p]
      simp only [thresholdBitLoss_apply, h1, PiLp.add_apply, unitVec0_apply, Fin.isValue,
        ↓reduceIte, mul_one, htoVec_0 p]
    rw [hprod_fun,
      integral_prod_mul (fun x₀ : ℝ ↦ if u 0 + x₀ < 0 then (1 : ℝ) else 0) (fun x₁ : ℝ ↦ x₁),
      integral_id_gaussianReal, mul_zero]
  exact ⟨hq0, hq1⟩

private lemma norm_gradient_thresholdBitLoss_le_one (u : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient (gaussianSmoothedLoss id thresholdBitLoss unitVec0 1) u‖ ≤ 1 := by
  obtain ⟨hq0, hq1⟩ := gradient_gaussianSmoothedLoss_thresholdBitLoss u
  have hnorm_sq : ‖gradient (gaussianSmoothedLoss id thresholdBitLoss unitVec0 1) u‖ ^ 2 =
      ((√(2 * Real.pi))⁻¹ * Real.exp (-u 0 ^ 2 / 2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hq0, hq1]
    simp only [Fin.isValue, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.norm_eq_abs, sq_abs]
    ring
  have hsqrt_ge : 1 ≤ √(2 * Real.pi) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  have hprod_le : (√(2 * Real.pi))⁻¹ * Real.exp (-u 0 ^ 2 / 2) ≤ 1 :=
    (mul_le_mul (inv_le_one_of_one_le₀ hsqrt_ge)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (u 0)]))
      (Real.exp_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hprod_nonneg : 0 ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-u 0 ^ 2 / 2) := by positivity
  nlinarith [norm_nonneg (gradient (gaussianSmoothedLoss id thresholdBitLoss unitVec0 1) u)]

private lemma eigenvalues_diag_fin_two {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.diagonal ![c, 0]).lambdaMax = c ∧
      secondEigenvalue (Matrix.diagonal ![c, 0]) = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![c, 0]
  have hA : A.IsSymm := Matrix.isSymm_diagonal _
  have hAH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let c_eq : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
  have hA00 : A 0 0 = c := by simp [A]
  have hA11 : A 1 1 = 0 := by simp [A]
  have hA01 : A 0 1 = 0 := by simp [A]
  have hA10 : A 1 0 = 0 := by simp [A]
  have htr : hAH.eigenvalues₀ 0 + hAH.eigenvalues₀ 1 = c := by
    have h1 := hAH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← Equiv.sum_comp e, ← Equiv.sum_comp c_eq] at h1
    simp only [e, c_eq, hAH.eigenvalues_apply_equivOfCardEq, Fin.sum_univ_two,
      Matrix.trace_fin_two] at h1
    rw [hA00, hA11] at h1
    change c + 0 = hAH.eigenvalues₀ 0 + hAH.eigenvalues₀ 1 at h1
    linarith
  have hdet : hAH.eigenvalues₀ 0 * hAH.eigenvalues₀ 1 = 0 := by
    have h1 := hAH.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [← Equiv.prod_comp e, ← Equiv.prod_comp c_eq] at h1
    simp only [e, c_eq, hAH.eigenvalues_apply_equivOfCardEq, Fin.prod_univ_two,
      Matrix.det_fin_two] at h1
    rw [hA00, hA11, hA01, hA10] at h1
    change c * 0 - 0 * 0 = hAH.eigenvalues₀ 0 * hAH.eigenvalues₀ 1 at h1
    linarith
  have hle : hAH.eigenvalues₀ 1 ≤ hAH.eigenvalues₀ 0 :=
    hAH.eigenvalues₀_antitone (Fin.zero_le 1)
  have heig : hAH.eigenvalues₀ 0 = c ∧ hAH.eigenvalues₀ 1 = 0 := by
    rcases mul_eq_zero.mp hdet with h0 | h1
    · have hc0 : c = 0 := by linarith
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, h1⟩
  refine ⟨?_, ?_⟩
  · change A.lambdaMax = c; rw [hAH.lambdaMax_eq_eigenvalues₀]; exact heig.1
  · change secondEigenvalue A = 0
    rw [secondEigenvalue_eq_eigenvalues₀_of_isSymm hA one_lt_two]; exact heig.2

/-- **Intended-domain joint-inhabitation witness**: on the two-dimensional AWGN channel
`awgnJointMeasure` (`N = 2`, `n = 2`, `\nu = 1`, `C = 1`, `L = 1`, `\eta = 1/2`) with identity
decoder, threshold 0–1 bit-error loss `thresholdBitLoss`, and transmitted BPSK codeword
`unitVec0 = (1, 0)`, every hypothesis of Gaussian-smoothing smoothness (`prop_smoothness`),
UAP-PCA top-eigenvector characterization (`pca_characterization`), and finite-sample concentration
(`uap_concentration`, including `0 < eigengap (popSecondMomentMatrix \mu q_0)`) holds jointly. -/
theorem intended_domain_joint_witness :
    let μ : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) := awgnJointMeasure
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := thresholdBitLoss
    let Y : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun i ω ↦ ω i
    let XStar : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ unitVec0
    let Y₀ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ω 0
    let XStar₀ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ unitVec0
    let q : Fin 2 → (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun i ω ↦ perSampleGrad f ℓ (fun j ↦ Y j ω) (fun j ↦ XStar j ω) 1 i
    let q₀ : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ gradient (gaussianSmoothedLoss f ℓ (XStar₀ ω) 1) (Y₀ ω)
    IsProbabilityMeasure μ ∧
      Measurable f ∧ Measurable (Function.uncurry ℓ) ∧
      (∀ y x, 0 ≤ ℓ y x ∧ ℓ y x ≤ 1) ∧
      Measurable (fun u ↦ ℓ (f u) unitVec0) ∧
      (∀ u, 0 ≤ ℓ (f u) unitVec0 ∧ ℓ (f u) unitVec0 ≤ 1) ∧
      (∀ i : Fin 2, AEMeasurable (Y i) μ) ∧
      (∀ i : Fin 2, AEMeasurable (XStar i) μ) ∧
      AEMeasurable Y₀ μ ∧ AEMeasurable XStar₀ μ ∧
      iIndepFun (fun i ω ↦ (Y i ω, XStar i ω)) μ ∧
      (∀ i : Fin 2,
        Measure.map (fun ω ↦ (Y i ω, XStar i ω)) μ =
          Measure.map (fun ω ↦ (Y₀ ω, XStar₀ ω)) μ) ∧
      (∀ i : Fin 2, ∀ᵐ ω ∂μ, ‖q i ω‖ ≤ 1) ∧
      0 < eigengap (popSecondMomentMatrix μ q₀) ∧
      IsUnitTopEigenvector (popSecondMomentMatrix μ q₀) unitVec0 ∧
      (∀ ω : Fin 2 → EuclideanSpace ℝ (Fin 2), ∀ β : ℝ, 0 < β →
        ∀ δ : EuclideanSpace ℝ (Fin 2), ‖δ‖ = 1 →
          uapPcaSurrogate (fun i ↦ q i ω) β δ ≤ uapPcaSurrogate (fun i ↦ q i ω) β unitVec0) := by
  intro μ f ℓ Y XStar Y₀ XStar₀ q q₀
  have hprob : IsProbabilityMeasure μ := by dsimp only [μ, awgnJointMeasure]; infer_instance
  have h_indep : iIndepFun (fun i ω ↦ (Y i ω, XStar i ω)) μ := by
    dsimp only [μ, awgnJointMeasure, Y, XStar]
    exact iIndepFun_pi (X := fun (_ : Fin 2) y ↦ (y, unitVec0))
      (fun _ ↦ (measurable_id.prodMk measurable_const).aemeasurable)
  have h_map : ∀ i : Fin 2,
      Measure.map (fun ω ↦ (Y i ω, XStar i ω)) μ =
        Measure.map (fun ω ↦ (Y₀ ω, XStar₀ ω)) μ := by
    intro i
    have hm_pair : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y, unitVec0)) :=
      measurable_id.prodMk measurable_const
    change Measure.map ((fun y ↦ (y, unitVec0)) ∘ fun ω ↦ ω i) μ =
      Measure.map ((fun y ↦ (y, unitVec0)) ∘ fun ω ↦ ω 0) μ
    rw [← Measure.map_map hm_pair (measurable_pi_apply i),
      ← Measure.map_map hm_pair (measurable_pi_apply 0)]
    dsimp only [μ, awgnJointMeasure]
    rw [(measurePreserving_eval (fun _ : Fin 2 ↦ awgnReceivedLaw unitVec0 1) i).map_eq,
      (measurePreserving_eval (fun _ : Fin 2 ↦ awgnReceivedLaw unitVec0 1) 0).map_eq]
  have hq_bdd : ∀ i : Fin 2, ∀ᵐ ω ∂μ, ‖q i ω‖ ≤ 1 := by
    intro i; refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp only [q, f, ℓ, Y, XStar]; rw [perSampleGrad_apply]
    exact norm_gradient_thresholdBitLoss_le_one (ω i)
  have hq₀_coord : ∀ ω,
      q₀ ω 0 = -(√(2 * Real.pi))⁻¹ * Real.exp (-Y₀ ω 0 ^ 2 / 2) ∧ q₀ ω 1 = 0 :=
    fun ω ↦ gradient_gaussianSmoothedLoss_thresholdBitLoss (Y₀ ω)
  let c₀ : ℝ := ∫ ω, q₀ ω 0 ^ 2 ∂μ
  have hc₀_pos : 0 < c₀ := by
    have hpos_all : ∀ ω, 0 < q₀ ω 0 ^ 2 := fun ω ↦ by
      rw [(hq₀_coord ω).1]
      exact sq_pos_of_neg (mul_neg_of_neg_of_pos
        (neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))) (Real.exp_pos _))
    have hint_c₀ : Integrable (fun ω ↦ q₀ ω 0 ^ 2) μ := by
      have hcont_c₀ : Continuous (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
          (-(√(2 * Real.pi))⁻¹ * Real.exp (-(ω 0) 0 ^ 2 / 2)) ^ 2) := by
        have hcoord : Continuous (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ (ω 0) 0) :=
          (continuous_apply 0).comp
            ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_apply 0))
        exact (continuous_const.mul
          (Real.continuous_exp.comp ((hcoord.pow 2).neg.div_const 2))).pow 2
      have heq_c₀ : (fun ω ↦ q₀ ω 0 ^ 2) =
          fun ω ↦ (-(√(2 * Real.pi))⁻¹ * Real.exp (-(ω 0) 0 ^ 2 / 2)) ^ 2 :=
        funext fun ω ↦ by rw [(hq₀_coord ω).1]
      rw [heq_c₀]
      refine Integrable.of_bound hcont_c₀.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq, ← congr_fun heq_c₀ ω]
      have hle : |q₀ ω 0| ≤ 1 := by
        have h := PiLp.norm_apply_le (q₀ ω) 0; rw [Real.norm_eq_abs] at h
        exact h.trans (norm_gradient_thresholdBitLoss_le_one (Y₀ ω))
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [integral_pos_iff_support_of_nonneg (fun ω ↦ sq_nonneg _) hint_c₀]
    have hsupp : Function.support (fun ω ↦ q₀ ω 0 ^ 2) = Set.univ := by
      ext ω; simp only [Function.mem_support, Set.mem_univ, iff_true]; exact (hpos_all ω).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hSigma_diag : popSecondMomentMatrix μ q₀ = Matrix.diagonal ![c₀, 0] := by
    ext j k
    rw [popSecondMomentMatrix_apply, Matrix.diagonal_apply]
    fin_cases j <;> fin_cases k <;> simp [c₀, sq, (hq₀_coord _).2]
  obtain ⟨hlam_diag, hsec_diag⟩ := eigenvalues_diag_fin_two hc₀_pos.le
  have hlam : (popSecondMomentMatrix μ q₀).lambdaMax = c₀ := by rw [hSigma_diag]; exact hlam_diag
  have hgap : 0 < eigengap (popSecondMomentMatrix μ q₀) := by
    rw [eigengap_def, hlam, show secondEigenvalue (popSecondMomentMatrix μ q₀) = 0 by
      rw [hSigma_diag]; exact hsec_diag, sub_zero]; exact hc₀_pos
  have hu₁ : IsUnitTopEigenvector (popSecondMomentMatrix μ q₀) unitVec0 := by
    rw [isUnitTopEigenvector_def, hlam]
    refine ⟨norm_unitVec0, ?_⟩
    ext j
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hSigma_diag, Matrix.diagonal_apply, unitVec0_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases j <;> simp
  have hpca : ∀ ω : Fin 2 → EuclideanSpace ℝ (Fin 2), ∀ β : ℝ, 0 < β →
      ∀ δ : EuclideanSpace ℝ (Fin 2), ‖δ‖ = 1 →
        uapPcaSurrogate (fun i ↦ q i ω) β δ ≤ uapPcaSurrogate (fun i ↦ q i ω) β unitVec0 := by
    intro ω β hβ δ hδ
    have hq_1 : ∀ i : Fin 2, q i ω 1 = 0 := fun i ↦ by
      dsimp only [q, f, ℓ, Y, XStar]; rw [perSampleGrad_apply]
      exact (gradient_gaussianSmoothedLoss_thresholdBitLoss (ω i)).2
    have hδ0_sq : δ 0 ^ 2 ≤ 1 := by
      have hsq : δ 0 ^ 2 + δ 1 ^ 2 = 1 := by
        simpa only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
          hδ, one_pow] using (EuclideanSpace.norm_sq_eq δ).symm
      nlinarith [sq_nonneg (δ 1)]
    rw [uapPcaSurrogate_eq_inv_mul_sum_sq _ hβ, uapPcaSurrogate_eq_inv_mul_sum_sq _ hβ]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    have h1 : ⟪δ, q i ω⟫_ℝ = δ 0 * q i ω 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hq_1 i, mul_comm]
    have h2 : ⟪unitVec0, q i ω⟫_ℝ = q i ω 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [unitVec0_apply, hq_1 i]
    rw [h1, h2, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hδ0_sq
  exact ⟨hprob, measurable_id, measurable_uncurry_thresholdBitLoss, thresholdBitLoss_mem_Icc,
    measurable_uncurry_thresholdBitLoss.comp (measurable_id.prodMk measurable_const),
    fun u ↦ thresholdBitLoss_mem_Icc (id u) unitVec0,
    fun i ↦ (measurable_pi_apply i).aemeasurable, fun _ ↦ aemeasurable_const,
    (measurable_pi_apply 0).aemeasurable, aemeasurable_const,
    h_indep, h_map, hq_bdd, hgap, hu₁, hpca⟩

end Papers.arxiv_2602_01582
