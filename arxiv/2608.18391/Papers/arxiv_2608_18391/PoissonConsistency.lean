module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.PoissonAndRemarks

import all Papers.arxiv_2608_18391.Method
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.ConditionalProbability
import TauCeti.Probability.Moments.Azuma

/-!
# Conditional Azuma Tail Bounds and `O(1 / w)` MSE for the Poisson 1-Bit MLE

This module establishes the 1D smooth Poisson log-likelihood derivative bounds, conditional
Azuma concentration tails, and uniform `O(1 / w)` conditional mean-squared error bound for the
sliding-window 1-bit MLE `aquteEst` on `poissonRealFamily` (`sec:Poisson`,
`ITW_Final_Final.tex:599-601`, `807-843`).

## Main declarations

- `Papers.arxiv_2608_18391.integrable_poisson_aquteEst_sq_sub`: integrability of the
  squared estimation error `(aquteEst ... n - θ₁)^2` under `changeMeasure poissonRealFamily`.
- `Papers.arxiv_2608_18391.poisson_aquteEst_cond_mse_le`: uniform `O(1 / w)` conditional MSE
  bound for `aquteEst` on `poissonRealFamily` over compact `Θ₁ ⊆ (0, ∞)`.
- `Papers.arxiv_2608_18391.poisson_condExp_aquteEst_sq_sub_le`: a.e. `ℱ_{n - w}`-conditional
  MSE bound `P[(θ̂_n - θ₁)^2 | ℱ_{n-w}] ≤ᵐ C / w`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:MainResult` (`ITW_Final_Final.tex:599-601`), Step 1 of Theorem `thm:wadd`, and
  Section `sec:Poisson` (`ITW_Final_Final.tex:807-843`).

## Formalization notes

None; all statements hold under standard Lean axioms.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. 1D Smooth Poisson Log-Likelihood Derivatives and Uniform Bounds -/

private lemma aquteEst_eq (P_X : ℝ → Measure ℝ) (Θ₁ : Set ℝ) (θ₀ : ℝ)
    (w : ℕ) {τ_min τ_max : ℝ} (hle : τ_min ≤ τ_max) (init : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) :
    aquteEst P_X Θ₁ θ₀ w hle init n ω =
      aquteMLE P_X Θ₁ w
        (fun i ↦ threshSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω)
        (fun i ↦ bitSeq (aqutePolicy P_X Θ₁ θ₀ w hle init) (n - w + i.1) ω) := rfl

private noncomputable def pBitProb (b : ℤ) (k : ℕ) (θ : ℝ) : ℝ :=
  if b = 1 then poissonCdfPoly k θ else if b = -1 then 1 - poissonCdfPoly k θ else 0

private noncomputable def pLogLik (b : ℤ) (k : ℕ) (θ : ℝ) : ℝ := Real.log (pBitProb b k θ)
private noncomputable def pCdfD1 (k : ℕ) : ℝ → ℝ := deriv (poissonCdfPoly k)
private noncomputable def pCdfD2 (k : ℕ) : ℝ → ℝ := deriv (pCdfD1 k)
private noncomputable def pCdfD3 (k : ℕ) : ℝ → ℝ := deriv (pCdfD2 k)

private noncomputable def pLogLikDeriv1 (b : ℤ) (k : ℕ) (θ : ℝ) : ℝ :=
  if b = 1 then pCdfD1 k θ / poissonCdfPoly k θ
  else if b = -1 then -pCdfD1 k θ / (1 - poissonCdfPoly k θ) else 0

private noncomputable def pLogLikDeriv2 (b : ℤ) (k : ℕ) (θ : ℝ) : ℝ :=
  if b = 1 then (pCdfD2 k θ * poissonCdfPoly k θ - pCdfD1 k θ ^ 2) / poissonCdfPoly k θ ^ 2
  else if b = -1 then
    (-pCdfD2 k θ * (1 - poissonCdfPoly k θ) - pCdfD1 k θ ^ 2) / (1 - poissonCdfPoly k θ) ^ 2
  else 0

private noncomputable def pLogLikDeriv3 (b : ℤ) (k : ℕ) (θ : ℝ) : ℝ :=
  if b = 1 then
    (pCdfD3 k θ * poissonCdfPoly k θ ^ 2 - 3 * pCdfD1 k θ * pCdfD2 k θ * poissonCdfPoly k θ +
      2 * pCdfD1 k θ ^ 3) / poissonCdfPoly k θ ^ 3
  else if b = -1 then
    (-pCdfD3 k θ * (1 - poissonCdfPoly k θ) ^ 2 -
      3 * pCdfD1 k θ * pCdfD2 k θ * (1 - poissonCdfPoly k θ) - 2 * pCdfD1 k θ ^ 3) /
      (1 - poissonCdfPoly k θ) ^ 3
  else 0

private lemma pCdf_contDiff_nat (k n : ℕ) : ContDiff ℝ n (poissonCdfPoly k) :=
  (poissonCdfPoly_contDiff k).of_le (WithTop.coe_le_coe.mpr le_top)

private lemma continuous_pCdf_order (k : ℕ) :
    Continuous (poissonCdfPoly k) ∧ Continuous (pCdfD1 k) ∧
      Continuous (pCdfD2 k) ∧ Continuous (pCdfD3 k) := by
  have h3 : ContDiff ℝ ((0 : WithTop ℕ∞) + 1 + 1 + 1) (poissonCdfPoly k) :=
    (pCdf_contDiff_nat k 3).of_le (le_of_eq (by norm_cast))
  exact ⟨h3.continuous, h3.deriv'.continuous, h3.deriv'.deriv'.continuous,
    h3.deriv'.deriv'.deriv'.continuous⟩

private lemma hasDerivAt_pCdf_order (k : ℕ) (θ : ℝ) :
    HasDerivAt (poissonCdfPoly k) (pCdfD1 k θ) θ ∧
      HasDerivAt (pCdfD1 k) (pCdfD2 k θ) θ ∧ HasDerivAt (pCdfD2 k) (pCdfD3 k θ) θ :=
  ⟨((pCdf_contDiff_nat k 1).differentiable one_ne_zero θ).hasDerivAt,
    (((pCdf_contDiff_nat k 2).deriv').differentiable one_ne_zero θ).hasDerivAt,
    ((((pCdf_contDiff_nat k 3).deriv').deriv').differentiable one_ne_zero θ).hasDerivAt⟩

private lemma continuousOn_pLogLik_and_derivs {b : ℤ} (hb : b = 1 ∨ b = -1) (k : ℕ) :
    ContinuousOn (pLogLik b k) (Set.Ioi 0) ∧ ContinuousOn (pLogLikDeriv1 b k) (Set.Ioi 0) ∧
      ContinuousOn (pLogLikDeriv2 b k) (Set.Ioi 0) ∧
      ContinuousOn (pLogLikDeriv3 b k) (Set.Ioi 0) := by
  obtain ⟨hc0, hc1, hc2, hc3⟩ := continuous_pCdf_order k
  rcases hb with rfl | rfl
  · have hnz : ∀ θ ∈ Set.Ioi (0 : ℝ), poissonCdfPoly k θ ≠ 0 :=
      fun θ hθ ↦ (poissonCdfPoly_mem_Ioo hθ).1.ne'
    refine ⟨((hc0.continuousOn).log hnz).congr fun θ _ ↦ by simp [pLogLik, pBitProb], ?_, ?_, ?_⟩
    · rw [show pLogLikDeriv1 1 k = fun θ ↦ pCdfD1 k θ / poissonCdfPoly k θ from
        funext fun θ ↦ by simp [pLogLikDeriv1]]
      fun_prop (disch := intro θ hθ; exact hnz θ hθ)
    · rw [show pLogLikDeriv2 1 k = fun θ ↦ (pCdfD2 k θ * poissonCdfPoly k θ - pCdfD1 k θ ^ 2) /
        poissonCdfPoly k θ ^ 2 from funext fun θ ↦ by simp [pLogLikDeriv2]]
      fun_prop (disch := intro θ hθ; simp [hnz θ hθ])
    · rw [show pLogLikDeriv3 1 k = fun θ ↦ (pCdfD3 k θ * poissonCdfPoly k θ ^ 2 -
          3 * pCdfD1 k θ * pCdfD2 k θ * poissonCdfPoly k θ + 2 * pCdfD1 k θ ^ 3) /
        poissonCdfPoly k θ ^ 3 from funext fun θ ↦ by simp [pLogLikDeriv3]]
      fun_prop (disch := intro θ hθ; simp [hnz θ hθ])
  · have hnz : ∀ θ ∈ Set.Ioi (0 : ℝ), 1 - poissonCdfPoly k θ ≠ 0 :=
      fun θ hθ ↦ (sub_pos.mpr (poissonCdfPoly_mem_Ioo hθ).2).ne'
    refine ⟨((continuousOn_const.sub hc0.continuousOn).log hnz).congr fun θ _ ↦ by
        simp [pLogLik, pBitProb], ?_, ?_, ?_⟩
    · rw [show pLogLikDeriv1 (-1) k = fun θ ↦ -pCdfD1 k θ / (1 - poissonCdfPoly k θ) from
        funext fun θ ↦ by simp [pLogLikDeriv1]]
      fun_prop (disch := intro θ hθ; exact hnz θ hθ)
    · rw [show pLogLikDeriv2 (-1) k = fun θ ↦ (-pCdfD2 k θ * (1 - poissonCdfPoly k θ) -
        pCdfD1 k θ ^ 2) / (1 - poissonCdfPoly k θ) ^ 2 from
        funext fun θ ↦ by simp [pLogLikDeriv2]]
      fun_prop (disch := intro θ hθ; simp [hnz θ hθ])
    · rw [show pLogLikDeriv3 (-1) k = fun θ ↦ (-pCdfD3 k θ * (1 - poissonCdfPoly k θ) ^ 2 -
          3 * pCdfD1 k θ * pCdfD2 k θ * (1 - poissonCdfPoly k θ) - 2 * pCdfD1 k θ ^ 3) /
        (1 - poissonCdfPoly k θ) ^ 3 from funext fun θ ↦ by simp [pLogLikDeriv3]]
      fun_prop (disch := intro θ hθ; simp [hnz θ hθ])

private lemma hasDerivAt_pLogLik_order {b : ℤ} (hb : b = 1 ∨ b = -1) (k : ℕ)
    {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (pLogLik b k) (pLogLikDeriv1 b k θ) θ ∧
      HasDerivAt (pLogLikDeriv1 b k) (pLogLikDeriv2 b k θ) θ ∧
      HasDerivAt (pLogLikDeriv2 b k) (pLogLikDeriv3 b k θ) θ := by
  obtain ⟨hd0, hd1, hd2⟩ := hasDerivAt_pCdf_order k θ
  have hmem := poissonCdfPoly_mem_Ioo (k := k) hθ
  rcases hb with rfl | rfl
  · have hqne : poissonCdfPoly k θ ≠ 0 := hmem.1.ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [show pLogLik 1 k = fun t ↦ Real.log (poissonCdfPoly k t) from
        funext fun t ↦ by simp [pLogLik, pBitProb]]
      simpa only [pLogLikDeriv1, ite_true] using hd0.log hqne
    · rw [show pLogLikDeriv1 1 k = fun t ↦ pCdfD1 k t / poissonCdfPoly k t from
        funext fun t ↦ by simp [pLogLikDeriv1]]
      refine (hd1.div hd0 hqne).congr_deriv ?_
      simp only [pLogLikDeriv2, ite_true]; field_simp [hqne]
    · rw [show pLogLikDeriv2 1 k = fun t ↦
          (pCdfD2 k t * poissonCdfPoly k t - pCdfD1 k t ^ 2) / poissonCdfPoly k t ^ 2 from
        funext fun t ↦ by simp [pLogLikDeriv2]]
      refine (((hd2.fun_mul hd0).fun_sub (hd1.fun_pow 2)).fun_div (hd0.fun_pow 2)
        (pow_ne_zero 2 hqne)).congr_deriv ?_
      simp only [pLogLikDeriv3, ite_true]
      have hpow : poissonCdfPoly k θ ^ 2 ≠ 0 := pow_ne_zero 2 hqne
      field_simp [hqne, hpow]; ring
  · have h1q : 1 - poissonCdfPoly k θ ≠ 0 := (sub_pos.mpr hmem.2).ne'
    have hd1q : HasDerivAt (fun t ↦ 1 - poissonCdfPoly k t) (-pCdfD1 k θ) θ := by
      simpa using (hasDerivAt_const θ (1 : ℝ)).fun_sub hd0
    refine ⟨?_, ?_, ?_⟩
    · rw [show pLogLik (-1) k = fun t ↦ Real.log (1 - poissonCdfPoly k t) from
        funext fun t ↦ by simp [pLogLik, pBitProb]]
      refine (hd1q.log h1q).congr_deriv ?_
      simp only [pLogLikDeriv1, show (-1 : ℤ) ≠ 1 by norm_num, ite_false, ite_true]
    · rw [show pLogLikDeriv1 (-1) k = fun t ↦ -pCdfD1 k t / (1 - poissonCdfPoly k t) from
        funext fun t ↦ by simp [pLogLikDeriv1]]
      refine (hd1.fun_neg.fun_div hd1q h1q).congr_deriv ?_
      simp only [pLogLikDeriv2, show (-1 : ℤ) ≠ 1 by norm_num, ite_false, ite_true]; ring
    · rw [show pLogLikDeriv2 (-1) k = fun t ↦
          (-pCdfD2 k t * (1 - poissonCdfPoly k t) - pCdfD1 k t ^ 2) /
            (1 - poissonCdfPoly k t) ^ 2 from
        funext fun t ↦ by simp [pLogLikDeriv2]]
      refine (((hd2.fun_neg.fun_mul hd1q).fun_sub (hd1.fun_pow 2)).fun_div (hd1q.fun_pow 2)
        (pow_ne_zero 2 h1q)).congr_deriv ?_
      simp only [pLogLikDeriv3, show (-1 : ℤ) ≠ 1 by norm_num, ite_false, ite_true]
      have hpow : (1 - poissonCdfPoly k θ) ^ 2 ≠ 0 := pow_ne_zero 2 h1q
      field_simp [h1q, hpow]; ring

private lemma exists_pLogLikDeriv_bound (S_idx : Finset ℕ) (hS : S_idx.Nonempty)
    {K : Set ℝ} (hK : IsCompact K) (hKne : K.Nonempty) (hK_pos : K ⊆ Set.Ioi 0)
    (f : ℤ → ℕ → ℝ → ℝ)
    (hf : ∀ b, b = 1 ∨ b = -1 → ∀ k ∈ S_idx, ContinuousOn (f b k) (Set.Ioi 0)) :
    ∃ M > 0, ∀ k ∈ S_idx, ∀ θ ∈ K, ∀ b : ℤ, b = 1 ∨ b = -1 → |f b k θ| ≤ M := by
  have hk : ∀ k : {x // x ∈ S_idx},
      ∃ M > 0, ∀ θ ∈ K, ∀ b : ℤ, b = 1 ∨ b = -1 → |f b k.1 θ| ≤ M := fun k ↦ by
    obtain ⟨θa, _, hma⟩ := hK.exists_isMaxOn hKne ((hf 1 (Or.inl rfl) k.1 k.2).mono hK_pos).abs
    obtain ⟨θb, _, hmb⟩ := hK.exists_isMaxOn hKne ((hf (-1) (Or.inr rfl) k.1 k.2).mono hK_pos).abs
    refine ⟨max (max |f 1 k.1 θa| |f (-1) k.1 θb|) 1, by positivity, fun θ hθ _ hb ↦ ?_⟩
    rcases hb with rfl | rfl
    · exact (hma hθ).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hmb hθ).trans ((le_max_right _ _).trans (le_max_left _ _))
  choose M hM_pos hM_bd using hk
  obtain ⟨k₀, hk₀, hk₀_max⟩ := S_idx.attach.exists_max_image M (Finset.attach_nonempty_iff.mpr hS)
  exact ⟨M k₀, hM_pos k₀, fun k hk θ hθ b hb ↦
    (hM_bd ⟨k, hk⟩ θ hθ b hb).trans (hk₀_max ⟨k, hk⟩ (Finset.mem_attach _ _))⟩

private lemma pLogLik_eq_log_bitProb {b : ℤ} (hb : b = 1 ∨ b = -1) {θ τ : ℝ}
    (hθ : 0 ≤ θ) (hτ : 0 ≤ τ) :
    Real.log (bitProb poissonRealFamily b θ τ) = pLogLik b ⌊τ⌋₊ θ := by
  rcases hb with rfl | rfl <;> simp [pLogLik, pBitProb, poissonCdfPoly_eq_cdf_of_floor hθ hτ]

private lemma deriv_cdf_poisson_eq_pCdfD1 {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 ≤ τ) :
    deriv (fun t ↦ cdf (poissonRealFamily t) τ) θ = pCdfD1 ⌊τ⌋₊ θ := by
  have hev : (fun t ↦ cdf (poissonRealFamily t) τ) =ᶠ[𝓝 θ] poissonCdfPoly ⌊τ⌋₊ :=
    Filter.Eventually.mono (eventually_gt_nhds hθ) fun t ht ↦
      (poissonCdfPoly_eq_cdf_of_floor ht.le hτ).symm
  rw [hev.deriv_eq]; rfl

/-! ### 2. Conditional Azuma Tail Bounds and `O(1 / w)` Conditional MSE -/

private lemma isProbabilityMeasure_changeMeasure_zero_p (θ₀ θ₁ : ℝ) :
    IsProbabilityMeasure (changeMeasure poissonRealFamily θ₀ θ₁ 0) := by
  rw [changeMeasure_zero]; infer_instance

private lemma measurable_thresh_bit_fn {τ_min τ_max : ℝ} (pol : QuantizationPolicy τ_min τ_max)
    (t : ℕ) {m : MeasurableSpace (ℕ → ℝ)}
    (hmτ : @Measurable _ ℝ m _ (threshSeq pol t)) (hmb : @Measurable _ ℤ m _ (bitSeq pol t))
    (fn : ℝ → ℤ → ℝ) (h1 : Measurable (fun τ ↦ fn τ 1)) (h2 : Measurable (fun τ ↦ fn τ (-1))) :
    @Measurable _ ℝ m _ (fun ω ↦ fn (threshSeq pol t ω) (bitSeq pol t ω)) := by
  let _ : MeasurableSpace (ℕ → ℝ) := m
  rw [show (fun ω ↦ fn (threshSeq pol t ω) (bitSeq pol t ω)) = fun ω ↦
      if bitSeq pol t ω = 1 then fn (threshSeq pol t ω) 1
      else if bitSeq pol t ω = -1 then fn (threshSeq pol t ω) (-1) else 0 from
    funext fun ω ↦ by rcases bitSeq_eq_one_or_neg_one pol t ω with hb | hb <;> simp [hb]]
  exact Measurable.ite (hmb (measurableSet_singleton 1)) (h1.comp hmτ)
    (Measurable.ite (hmb (measurableSet_singleton (-1))) (h2.comp hmτ) measurable_const)

private lemma condExp_cond_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {k s : ℕ} (hks : k ≤ s)
    {A : Set Ω} (hA : MeasurableSet[ℱ k] A) (hAne : P A ≠ 0)
    {f : Ω → ℝ} (hf_int : Integrable f P) (hce : P[f | ℱ s] =ᵐ[P] 0) :
    (P[|A])[f | ℱ s] =ᵐ[P[|A]] 0 := by
  let μ := P[|A]; have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hAne
  refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := P[|A]) (ℱ.le s)
    (hf_int.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hAne))
    (fun _ _ _ ↦ integrableOn_zero) (fun S hS _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  have hSA := hS.inter (ℱ.mono hks A hA)
  have hint : ∫ ω in S, f ω ∂μ = (P A)⁻¹.toReal * ∫ ω in S ∩ A, f ω ∂P := by
    change ∫ ω in S, f ω ∂((P A)⁻¹ • P.restrict A) = _
    rw [Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
      Measure.restrict_restrict (ℱ.le s S hS)]
  rw [integral_zero, hint, ← setIntegral_condExp (ℱ.le s) hf_int hSA,
    setIntegral_congr_ae (ℱ.le s _ hSA) (hce.mono fun _ hω _ ↦ hω)]; simp

private lemma integral_sq_sum_martingale_diff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hZ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k))
    (hZ_bdd : ∀ k ω, |Z k ω| ≤ M) (hZ_mart : ∀ k, μ[Z k | ℱ k] =ᵐ[μ] 0) (w : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range w, Z k ω) ^ 2 ∂μ ≤ (w : ℝ) * M ^ 2 := by
  have hZ_int : ∀ k, Integrable (Z k) μ := fun k ↦ Integrable.of_bound
    ((hZ_sm k).mono (ℱ.le (k + 1))).aestronglyMeasurable M
    (ae_of_all _ fun ω ↦ by simpa using hZ_bdd k ω)
  have hprod_int : ∀ i j, Integrable (fun ω ↦ Z i ω * Z j ω) μ := fun i j ↦
    Integrable.of_bound (((hZ_sm i).mono (ℱ.le _)).mul
      ((hZ_sm j).mono (ℱ.le _))).aestronglyMeasurable (M ^ 2) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hZ_bdd i ω) (hZ_bdd j ω) (abs_nonneg _) hM)
  have hcross : ∀ {i j : ℕ}, i < j → ∫ ω, Z i ω * Z j ω ∂μ = 0 := fun {i j} hij ↦ by
    have hce : μ[fun ω ↦ Z i ω * Z j ω | ℱ j] =ᵐ[μ] 0 := by
      have hpull := condExp_smul_of_aestronglyMeasurable_left (m := ℱ j) (μ := μ)
        ((hZ_sm i).mono (ℱ.mono (Nat.succ_le_of_lt hij))).aestronglyMeasurable
        (hprod_int i j) (hZ_int j)
      filter_upwards [hpull, hZ_mart j] with ω hω1 hω2
      simp only [Pi.zero_apply] at hω2 ⊢
      have hω1' : μ[fun ω' ↦ Z i ω' * Z j ω' | ℱ j] ω = Z i ω * μ[Z j | ℱ j] ω := hω1
      rw [hω1', hω2, mul_zero]
    rw [← integral_condExp (ℱ.le j) (f := fun ω ↦ Z i ω * Z j ω), integral_congr_ae hce]; simp
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
  refine (Finset.sum_le_sum fun i hi ↦ (?_ : _ ≤ M ^ 2)).trans_eq (by simp [sq])
  rw [integral_finsetSum _ fun j _ ↦ hprod_int i j, Finset.sum_eq_single i]
  · exact (integral_mono (hprod_int i i) (integrable_const (M ^ 2))
      fun ω ↦ by have ⟨_, _⟩ := abs_le.mp (hZ_bdd i ω); nlinarith).trans_eq (by simp)
  · exact fun j _ hij ↦ (lt_or_gt_of_ne hij).elim
      (fun hlt ↦ by simpa only [mul_comm] using hcross hlt) (fun hgt ↦ hcross hgt)
  · exact fun hni ↦ absurd hi hni

private lemma azuma_ge_le_shifted {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {D : ℕ → Ω → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (D t))
    (h_bound : ∀ t ω, |D t ω| ≤ c) (h_mart : ∀ t, μ[D t | ℱ t] =ᵐ[μ] 0)
    (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ t ∈ Finset.range n, D t ω} ≤
      Real.exp (-ε ^ 2 / (2 * (n : ℝ) * c ^ 2)) := by
  let Y : ℕ → Ω → ℝ := fun i ↦ match i with | 0 => fun _ ↦ 0 | t + 1 => D t
  let b : ℕ → ℝ≥0 := fun i ↦ match i with | 0 => 0 | _ + 1 => NNReal.mk c hc
  simpa only [show ∀ ω, ∑ i ∈ Finset.range (n + 1), Y i ω = ∑ t ∈ Finset.range n, D t ω from
      fun ω ↦ by rw [Finset.sum_range_succ']; simp [Y],
    show ∑ i ∈ Finset.range (n + 1), (b i : ℝ) ^ 2 = (n : ℝ) * c ^ 2 from
      by rw [Finset.sum_range_succ']; simp [b], mul_assoc] using
    TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences (μ := μ)
      (Y := Y) (b := b)
      (fun i ↦ match i with | 0 => stronglyMeasurable_const | t + 1 => h_adapted t)
      (n + 1) (fun i _ ↦ match i with
        | 0 => ae_of_all _ fun _ ↦ by simp [Y, b] | k + 1 => ae_of_all _ (h_bound k))
      (by simp [Y]) (fun i _ ↦ h_mart i) hε

private lemma poisson_shifted_bitSeq_meas_and_mart (Θ₁ : Set ℝ)
    (θ₀ θ₁ τ_min τ_max : ℝ) (hle : τ_min ≤ τ_max)
    (w : ℕ) (init : QuantizationPolicy τ_min τ_max) {n : ℕ} {A : Set (ℕ → ℝ)}
    (hA : MeasurableSet[bitFiltration (aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init) (n - w)] A)
    (hAne : changeMeasure poissonRealFamily θ₀ θ₁ 0 A ≠ 0) (fn : ℝ → ℤ → ℝ) (g : ℝ → ℝ)
    (h1 : Measurable (fun τ ↦ fn τ 1)) (h2 : Measurable (fun τ ↦ fn τ (-1)))
    (hg : Measurable g) (Bφ Bg : ℝ)
    (hBφ : ∀ τ ∈ Set.Icc τ_min τ_max, ∀ b : ℤ, b = 1 ∨ b = -1 → |fn τ b| ≤ Bφ)
    (hBg : ∀ τ ∈ Set.Icc τ_min τ_max, |g τ| ≤ Bg)
    (hzero : ∀ τ ∈ Set.Icc τ_min τ_max,
      cdf (poissonRealFamily θ₁) τ * fn τ 1 +
        (1 - cdf (poissonRealFamily θ₁) τ) * fn τ (-1) + g τ = 0) :
    let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
    let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
    let ℱ : Filtration ℕ inferInstance := shiftFiltration (bitFiltration pol) (n - w)
    let D : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦
      fn (threshSeq pol (n - w + k) ω) (bitSeq pol (n - w + k) ω) +
        g (threshSeq pol (n - w + k) ω)
    (∀ k, StronglyMeasurable[ℱ (k + 1)] (D k)) ∧ (∀ k ω, |D k ω| ≤ Bφ + Bg) ∧
      (∀ k, (P[|A])[D k | ℱ k] =ᵐ[P[|A]] 0) := by
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
  let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
  have : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure_zero_p θ₀ θ₁
  let ℱ : Filtration ℕ inferInstance := shiftFiltration (bitFiltration pol) (n - w)
  have hℱ : ∀ m, ℱ m = bitFiltration pol (n - w + m) := fun m ↦ shiftFiltration_apply _ _ _
  let D : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦
    fn (threshSeq pol (n - w + k) ω) (bitSeq pol (n - w + k) ω) + g (threshSeq pol (n - w + k) ω)
  refine ⟨fun k ↦ ?_, fun k ω ↦ (abs_add_le _ _).trans (add_le_add
    (hBφ _ (threshSeq_mem_Icc pol _ ω) _ (bitSeq_eq_one_or_neg_one pol _ ω))
    (hBg _ (threshSeq_mem_Icc pol _ ω))), fun k ↦ ?_⟩
  · let _ : MeasurableSpace (ℕ → ℝ) := ℱ (k + 1)
    have hmτ : Measurable[ℱ (k + 1)] (threshSeq pol (n - w + k)) := by
      rw [hℱ]
      exact (measurable_threshSeq_filtration pol _).mono
        ((bitFiltration pol).mono (Nat.le_succ _)) le_rfl
    have hmb : Measurable[ℱ (k + 1)] (bitSeq pol (n - w + k)) := by
      rw [hℱ, ← add_assoc]; exact measurable_bitSeq_succ pol _
    exact ((measurable_thresh_bit_fn pol _ hmτ hmb fn h1 h2).add (hg.comp hmτ)).stronglyMeasurable
  · let τk := threshSeq pol (n - w + k); let bk := bitSeq pol (n - w + k)
    have hτm := measurable_threshSeq pol (n - w + k)
    have hfn_int : Integrable (fun ω ↦ fn (τk ω) (bk ω)) P := Integrable.of_bound
      (measurable_thresh_bit_fn pol _ hτm (measurable_bitSeq pol _) fn h1 h2).aestronglyMeasurable
      Bφ (ae_of_all _ fun ω ↦
        Real.norm_eq_abs _ ▸
          hBφ _ (threshSeq_mem_Icc pol _ ω) _ (bitSeq_eq_one_or_neg_one pol _ ω))
    have hmcdf : Measurable (fun τ ↦ cdf (poissonRealFamily θ₁) τ) :=
      (monotone_cdf (poissonRealFamily θ₁)).measurable
    have hce_int : Integrable (fun ω ↦
        cdf (poissonRealFamily θ₁) (τk ω) * fn (τk ω) 1 +
          (1 - cdf (poissonRealFamily θ₁) (τk ω)) * fn (τk ω) (-1)) P :=
      Integrable.of_bound (((hmcdf.comp hτm).mul (h1.comp hτm)).add
        ((measurable_const.sub (hmcdf.comp hτm)).mul (h2.comp hτm))).aestronglyMeasurable
        Bφ (ae_of_all _ fun ω ↦ by
          have hq0 := cdf_nonneg (poissonRealFamily θ₁) (τk ω)
          have hq1 := cdf_le_one (poissonRealFamily θ₁) (τk ω)
          have ha := abs_le.mp (hBφ (τk ω) (threshSeq_mem_Icc pol _ ω) 1 (Or.inl rfl))
          have hb := abs_le.mp (hBφ (τk ω) (threshSeq_mem_Icc pol _ ω) (-1) (Or.inr rfl))
          rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith)
    have hce_fn : P[fun ω ↦ fn (τk ω) (bk ω) | ℱ k] =ᵐ[P] fun ω ↦
        cdf (poissonRealFamily θ₁) (τk ω) * fn (τk ω) 1 +
          (1 - cdf (poissonRealFamily θ₁) (τk ω)) * fn (τk ω) (-1) := by
      simpa only [ℱ, shiftFiltration_apply, P, τk, bk, ← changeMeasure_zero (θ₀ := θ₀)] using
        condExp_bitSeq_fn_infinitePi (fun _ ↦ poissonRealFamily θ₁) pol (n - w + k) fn h1 h2
          (changeMeasure_zero poissonRealFamily θ₀ θ₁ ▸ hfn_int)
          (changeMeasure_zero poissonRealFamily θ₀ θ₁ ▸ hce_int)
    have hg_sm : StronglyMeasurable[ℱ k] (fun ω ↦ g (τk ω)) := by
      rw [hℱ]; exact (hg.comp (measurable_threshSeq_filtration pol (n - w + k))).stronglyMeasurable
    have hg_int : Integrable (fun ω ↦ g (τk ω)) P := Integrable.of_bound
      (hg_sm.mono (ℱ.le k)).aestronglyMeasurable Bg
      (ae_of_all _ fun ω ↦ Real.norm_eq_abs _ ▸ hBg _ (threshSeq_mem_Icc pol _ ω))
    have hce_P : P[D k | ℱ k] =ᵐ[P] 0 := by
      have hce_g := condExp_of_stronglyMeasurable (ℱ.le k) hg_sm hg_int
      filter_upwards [condExp_add hfn_int hg_int (ℱ k), hce_fn] with ω hω1 hω2
      change P[(fun ω' ↦ fn (τk ω') (bk ω')) + (fun ω' ↦ g (τk ω')) | ℱ k] ω = 0
      rw [hω1, Pi.add_apply, hω2, congr_fun hce_g ω]
      exact hzero _ (threshSeq_mem_Icc pol (n - w + k) ω)
    have hA' : MeasurableSet[ℱ 0] A := by rw [hℱ 0, add_zero]; exact hA
    exact condExp_cond_eq_zero (Nat.zero_le k) hA' hAne (hfn_int.add hg_int) hce_P

private lemma poisson_aquteEst_max {Θ₁ : Set ℝ} (θ₀ θ₁ : ℝ)
    (hΘ₁ : IsCompact Θ₁) (hθ₁_int : θ₁ ∈ interior Θ₁) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    {τ_min τ_max : ℝ} (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max)
    (w : ℕ) (init : QuantizationPolicy τ_min τ_max) (n : ℕ) (ω : ℕ → ℝ) :
    let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
    let τ_win : Fin w → ℝ := fun i ↦ threshSeq pol (n - w + i.1) ω
    let b_win : Fin w → ℤ := fun i ↦ bitSeq pol (n - w + i.1) ω
    ∀ θ' ∈ Θ₁, windowLogLikSum poissonRealFamily w τ_win b_win θ' ≤
      windowLogLikSum poissonRealFamily w τ_win b_win
        (aquteEst poissonRealFamily Θ₁ θ₀ w hle init n ω) := by
  dsimp only
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
  let τ_win : Fin w → ℝ := fun i ↦ threshSeq pol (n - w + i.1) ω
  let b_win : Fin w → ℤ := fun i ↦ bitSeq pol (n - w + i.1) ω
  have hcont_sum : ContinuousOn (windowLogLikSum poissonRealFamily w τ_win b_win) Θ₁ := by
    rw [funext (windowLogLikSum_def poissonRealFamily w τ_win b_win)]
    refine continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.log ?_ fun θ hθ ↦ ?_
    · have hτ_nn : 0 ≤ τ_win i := hτ₀.trans (threshSeq_mem_Icc pol (n - w + i.1) ω).1
      have hq : ContinuousOn (fun θ ↦ cdf (poissonRealFamily θ) (τ_win i)) Θ₁ :=
        (poissonCdfPoly_contDiff ⌊τ_win i⌋₊).continuous.continuousOn.congr fun θ hθ ↦
          (poissonCdfPoly_eq_cdf_of_floor (hΘ₁_pos hθ).le hτ_nn).symm
      rcases bitSeq_eq_one_or_neg_one pol (n - w + i.1) ω with hb | hb
      · exact hq.congr fun θ _ ↦ by simp [b_win, hb]
      · exact ((continuousOn_const (c := (1 : ℝ))).sub hq).congr fun θ _ ↦ by simp [b_win, hb]
    · have hτ_nn : 0 ≤ τ_win i := hτ₀.trans (threshSeq_mem_Icc pol (n - w + i.1) ω).1
      have hmem := poissonCdfPoly_mem_Ioo (k := ⌊τ_win i⌋₊) (hΘ₁_pos hθ)
      rw [poissonCdfPoly_eq_cdf_of_floor (hΘ₁_pos hθ).le hτ_nn] at hmem
      rcases bitSeq_eq_one_or_neg_one pol (n - w + i.1) ω with hb | hb
      · simp [b_win, hb, hmem.1.ne']
      · simp [b_win, hb, (sub_pos.mpr hmem.2).ne']
  obtain ⟨θ_max, hθ_mem, hθ_max⟩ := hΘ₁.exists_isMaxOn ⟨θ₁, interior_subset hθ₁_int⟩ hcont_sum
  intro θ' hθ'; rw [aquteEst_eq]
  exact aquteMLE_max ⟨θ_max, hθ_mem, fun u hu ↦ hθ_max hu⟩ hθ'

private lemma abs_log_le_neg_log {δ a : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ha1 : δ ≤ a) (ha2 : a ≤ 1 - δ) : |Real.log a| ≤ -Real.log δ :=
  abs_le.mpr ⟨by linarith [Real.log_le_log hδ.1 ha1], by
    linarith [Real.log_le_log (hδ.1.trans_le ha1) (show a ≤ 1 by linarith [hδ.1, ha2]),
      Real.log_one, Real.log_nonpos hδ.1.le (by linarith [hδ.2])]⟩

private lemma pLogLik_abs_le {b : ℤ} (hb : b = 1 ∨ b = -1) {k : ℕ} {θ δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hθ : 0 ≤ θ)
    (hq : δ ≤ cdf (poissonRealFamily θ) (k : ℝ) ∧ cdf (poissonRealFamily θ) (k : ℝ) ≤ 1 - δ) :
    |pLogLik b k θ| ≤ -Real.log δ := by
  have hcdf := poissonCdfPoly_eq_cdf (k := k) hθ
  rcases hb with rfl | rfl <;> simp only [pLogLik, pBitProb, hcdf, ite_true,
    show (-1 : ℤ) ≠ 1 by norm_num, ite_false]
  · exact abs_log_le_neg_log hδ hq.1 hq.2
  · exact abs_log_le_neg_log hδ (by linarith [hq.2]) (by linarith [hq.1])

private lemma klDistance_abs_le_of_Icc {θ u τ δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hq1 : δ ≤ cdf (poissonRealFamily θ) τ ∧ cdf (poissonRealFamily θ) τ ≤ 1 - δ)
    (hq2 : δ ≤ cdf (poissonRealFamily u) τ ∧ cdf (poissonRealFamily u) τ ≤ 1 - δ) :
    |klDistance poissonRealFamily θ u τ| ≤ 4 * (-Real.log δ) := by
  have hlog_div : ∀ a b : ℝ, δ ≤ a → a ≤ 1 - δ → δ ≤ b → b ≤ 1 - δ →
      |Real.log (a / b)| ≤ 2 * (-Real.log δ) := fun a b ha1 ha2 hb1 hb2 ↦ by
    rw [Real.log_div (hδ.1.trans_le ha1).ne' (hδ.1.trans_le hb1).ne']
    exact (abs_sub _ _).trans
      (by linarith [abs_log_le_neg_log hδ ha1 ha2, abs_log_le_neg_log hδ hb1 hb2])
  let q1 := cdf (poissonRealFamily θ) τ; let q2 := cdf (poissonRealFamily u) τ
  have hL1 := abs_le.mp (hlog_div q1 q2 hq1.1 hq1.2 hq2.1 hq2.2)
  have hL2 := abs_le.mp (hlog_div (1 - q1) (1 - q2) (by linarith [hq1.2]) (by linarith [hq1.1])
    (by linarith [hq2.2]) (by linarith [hq2.1]))
  have hq1_0 : 0 ≤ q1 := hδ.1.le.trans hq1.1; have hq1_1 : q1 ≤ 1 := by linarith [hδ.1, hq1.2]
  rw [klDistance_def, binaryKLDiv_def, abs_le]; constructor <;> nlinarith

private lemma poisson_aquteEst_tail_exp_bound (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    (hΘ₁ : IsCompact Θ₁) (hθ₁_int : θ₁ ∈ interior Θ₁) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (c₁ : ℝ), 0 < c₁ ∧
      ∀ (w : ℕ), 0 < w → ∀ (init : QuantizationPolicy τ_min τ_max) (n : ℕ), w ≤ n →
        let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
        let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
        ∀ (A : Set (ℕ → ℝ)), MeasurableSet[bitFiltration pol (n - w)] A → P A ≠ 0 →
          (P[|A]).real {ω | ε ≤ |aquteEst poissonRealFamily Θ₁ θ₀ w hle init n ω - θ₁|} ≤
            (m : ℝ) * Real.exp (-c₁ * (w : ℝ)) := by
  have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hθ₁_int
  have hθ₁_pos : 0 < θ₁ := hΘ₁_pos hθ₁_mem
  obtain ⟨δ, hδ_mem, hδ_bnd⟩ := poisson_satisfies_A3 hΘ₁ hΘ₁_pos hτ₀ hle
  let S_idx : Finset ℕ := Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊
  have hS_ne : S_idx.Nonempty := ⟨⌊τ_min⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hle⟩⟩
  let Kε : Set ℝ := Θ₁ ∩ {u : ℝ | ε ≤ |u - θ₁|}
  rcases Kε.eq_empty_or_nonempty with hKε_emp | _
  · refine ⟨0, 1, zero_lt_one, fun w _ init n _ A _ _ ↦ ?_⟩
    rw [show {ω | ε ≤ |aquteEst poissonRealFamily Θ₁ θ₀ w hle init n ω - θ₁|} = ∅ from
      Set.eq_empty_of_forall_notMem fun ω hge ↦
        hKε_emp.subset ⟨poisson_aquteEst_mem θ₀ w hΘ₁ ⟨θ₁, hθ₁_mem⟩ hΘ₁_pos hτ₀ hle init n ω,
          hge⟩]
    simp
  · obtain ⟨cε, hcε_pos, hcε_bd⟩ := poisson_satisfies_A4 hΘ₁ hΘ₁_pos hτ₀ hle ε hε
    have hball_close : ∀ u : Kε, ∃ r > 0, ∀ θ ∈ Metric.ball u.1 r, 0 < θ ∧
        ∀ k ∈ S_idx, ∀ b : ℤ, b = 1 ∨ b = -1 → |pLogLik b k θ - pLogLik b k u.1| ≤ cε / 4 := by
      intro u
      have hu_pos : 0 < u.1 := hΘ₁_pos u.2.1
      have hk_ball : ∀ k : {x // x ∈ S_idx}, ∃ rk > 0, ∀ θ ∈ Metric.ball u.1 rk,
          ∀ b : ℤ, b = 1 ∨ b = -1 → |pLogLik b k.1 θ - pLogLik b k.1 u.1| ≤ cε / 4 := fun k ↦ by
        obtain ⟨r1, hr1, hb1⟩ := Metric.continuousAt_iff.mp
          ((continuousOn_pLogLik_and_derivs (Or.inl rfl) k.1).1.continuousAt
            (isOpen_Ioi.mem_nhds hu_pos)) (cε / 4) (by positivity)
        obtain ⟨r2, hr2, hb2⟩ := Metric.continuousAt_iff.mp
          ((continuousOn_pLogLik_and_derivs (Or.inr rfl) k.1).1.continuousAt
            (isOpen_Ioi.mem_nhds hu_pos)) (cε / 4) (by positivity)
        refine ⟨min r1 r2, lt_min hr1 hr2, fun θ hθ _ hb ↦ ?_⟩
        rcases hb with rfl | rfl
        · exact (hb1 (hθ.trans_le (min_le_left _ _))).le
        · exact (hb2 (hθ.trans_le (min_le_right _ _))).le
      choose rk hrk_pos hrk_bd using hk_ball
      obtain ⟨k₀, _, hk₀_min⟩ :=
        S_idx.attach.exists_min_image rk (Finset.attach_nonempty_iff.mpr hS_ne)
      refine ⟨min (u.1 / 2) (rk k₀), lt_min (half_pos hu_pos) (hrk_pos k₀), fun θ hθ ↦ ⟨?_, ?_⟩⟩
      · have hd := abs_sub_lt_iff.mp
          (Real.dist_eq θ u.1 ▸ (Metric.mem_ball.mp hθ).trans_le (min_le_left _ _))
        linarith
      · exact fun k hk b hb ↦ hrk_bd ⟨k, hk⟩ θ
          (hθ.trans_le ((min_le_right _ _).trans (hk₀_min ⟨k, hk⟩ (Finset.mem_attach _ _)))) b hb
    choose r hr_pos hr_bd using hball_close
    obtain ⟨J, hJ_cov⟩ := (hΘ₁.inter_right
      (isClosed_Ici.preimage (continuous_id.sub continuous_const).abs)).elim_finite_subcover
      (fun u : Kε ↦ Metric.ball u.1 (r u)) (fun _ ↦ Metric.isOpen_ball)
      fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr_pos ⟨u, hu⟩)⟩
    have hlog_nn : 0 ≤ -Real.log δ :=
      neg_nonneg.mpr (Real.log_nonpos hδ_mem.1.le (by linarith [hδ_mem.2]))
    let Bφ : ℝ := 2 * (-Real.log δ); let Bg : ℝ := 4 * (-Real.log δ) + 1
    let c₁ : ℝ := ((3 / 4 : ℝ) * cε) ^ 2 / (2 * (Bφ + Bg) ^ 2)
    refine ⟨J.card, c₁, by positivity, fun w hw init n hn A hA hAne ↦ ?_⟩
    let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
    let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
    have : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure_zero_p θ₀ θ₁
    have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hAne
    let E : Kε → Set (ℕ → ℝ) := fun u ↦ {ω | (3 / 4 : ℝ) * (w : ℝ) * cε ≤ ∑ k ∈ Finset.range w,
      ((pLogLik (bitSeq pol (n - w + k) ω) ⌊threshSeq pol (n - w + k) ω⌋₊ u.1 -
        pLogLik (bitSeq pol (n - w + k) ω) ⌊threshSeq pol (n - w + k) ω⌋₊ θ₁) +
       klDistance poissonRealFamily θ₁ u.1 (threshSeq pol (n - w + k) ω))}
    have hsub_union : {ω | ε ≤ |aquteEst poissonRealFamily Θ₁ θ₀ w hle init n ω - θ₁|} ⊆
        ⋃ u ∈ J, E u := by
      intro ω hω; let θhat := aquteEst poissonRealFamily Θ₁ θ₀ w hle init n ω
      let τs := fun k ↦ threshSeq pol (n - w + k) ω; let bs := fun k ↦ bitSeq pol (n - w + k) ω
      have hmem_θ := poisson_aquteEst_mem θ₀ w hΘ₁ ⟨θ₁, hθ₁_mem⟩ hΘ₁_pos hτ₀ hle init n ω
      have hmax0 := poisson_aquteEst_max θ₀ θ₁ hΘ₁ hθ₁_int hΘ₁_pos hτ₀ hle w init n ω θ₁ hθ₁_mem
      obtain ⟨u, huJ, hu_ball⟩ := Set.mem_iUnion₂.mp (hJ_cov ⟨hmem_θ, hω⟩)
      rw [windowLogLikSum_def, windowLogLikSum_def] at hmax0
      have hsum0 : ∑ k ∈ Finset.range w, pLogLik (bs k) ⌊τs k⌋₊ θ₁ ≤
          ∑ k ∈ Finset.range w, pLogLik (bs k) ⌊τs k⌋₊ θhat := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ pLogLik (bs k) ⌊τs k⌋₊ θ₁) w,
          ← Fin.sum_univ_eq_sum_range (fun k ↦ pLogLik (bs k) ⌊τs k⌋₊ θhat) w]
        dsimp only [bs, τs, pol]
        have hsum_L : ∑ i : Fin w, pLogLik (bitSeq (aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init)
            (n - w + i.1) ω) ⌊threshSeq (aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init)
            (n - w + i.1) ω⌋₊ θ₁ =
            ∑ i : Fin w, Real.log (bitProb poissonRealFamily
              (bitSeq (aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init) (n - w + i.1) ω) θ₁
              (threshSeq (aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init) (n - w + i.1) ω)) :=
          Finset.sum_congr rfl fun i _ ↦ (pLogLik_eq_log_bitProb
            (bitSeq_eq_one_or_neg_one _ (n - w + i.1) ω) hθ₁_pos.le
            (hτ₀.trans (threshSeq_mem_Icc _ (n - w + i.1) ω).1)).symm
        have hsum_R : ∑ i : Fin w, pLogLik (bitSeq (aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init)
            (n - w + i.1) ω) ⌊threshSeq (aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init)
            (n - w + i.1) ω⌋₊ θhat =
            ∑ i : Fin w, Real.log (bitProb poissonRealFamily
              (bitSeq (aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init) (n - w + i.1) ω) θhat
              (threshSeq (aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init) (n - w + i.1) ω)) :=
          Finset.sum_congr rfl fun i _ ↦ (pLogLik_eq_log_bitProb
            (bitSeq_eq_one_or_neg_one _ (n - w + i.1) ω) (hΘ₁_pos hmem_θ).le
            (hτ₀.trans (threshSeq_mem_Icc _ (n - w + i.1) ω).1)).symm
        rw [hsum_L, hsum_R]; exact hmax0
      have hsum_step : ∑ k ∈ Finset.range w,
          (pLogLik (bs k) ⌊τs k⌋₊ θhat - pLogLik (bs k) ⌊τs k⌋₊ θ₁ + 3 / 4 * cε) ≤
          ∑ k ∈ Finset.range w, ((pLogLik (bs k) ⌊τs k⌋₊ u.1 - pLogLik (bs k) ⌊τs k⌋₊ θ₁) +
            klDistance poissonRealFamily θ₁ u.1 (τs k)) := Finset.sum_le_sum fun k _ ↦ by
        have hτk := threshSeq_mem_Icc pol (n - w + k) ω
        linarith [(abs_le.mp ((hr_bd u θhat hu_ball).2 ⌊τs k⌋₊
          (Finset.mem_Icc.mpr ⟨Nat.floor_mono hτk.1, Nat.floor_mono hτk.2⟩)
          (bs k) (bitSeq_eq_one_or_neg_one pol _ ω))).2,
          hcε_bd θ₁ hθ₁_mem u.1 u.2.1 (τs k) hτk u.2.2]
      refine Set.mem_iUnion₂.mpr ⟨u, huJ, ?_⟩; change (3 / 4 : ℝ) * (w : ℝ) * cε ≤ _
      dsimp only [bs, τs] at hsum0 hsum_step
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at hsum0 hsum_step ⊢
      linarith [show (3 / 4 : ℝ) * (w : ℝ) * cε = (w : ℝ) * (3 / 4 * cε) by ring]
    have hazuma_u : ∀ u ∈ J, (P[|A]).real (E u) ≤ Real.exp (-c₁ * (w : ℝ)) := fun u _ ↦ by
      let fn : ℝ → ℤ → ℝ := fun τ b ↦ pLogLik b ⌊τ⌋₊ u.1 - pLogLik b ⌊τ⌋₊ θ₁
      let g : ℝ → ℝ := fun τ ↦ klDistance poissonRealFamily θ₁ u.1 τ
      have hg_meas : Measurable g := by
        have m1 := (monotone_cdf (poissonRealFamily θ₁)).measurable
        have mu := (monotone_cdf (poissonRealFamily u.1)).measurable
        simp only [g, klDistance_def, binaryKLDiv_def]
        exact (m1.mul (m1.div mu).log).add ((measurable_const.sub m1).mul
          ((measurable_const.sub m1).div (measurable_const.sub mu)).log)
      have hm_fn : ∀ b, Measurable (fun τ ↦ fn τ b) := fun b ↦
        ((measurable_of_countable (fun k : ℕ ↦ pLogLik b k u.1)).comp
          (Nat.measurable_floor (R := ℝ))).sub
          ((measurable_of_countable (fun k : ℕ ↦ pLogLik b k θ₁)).comp
            (Nat.measurable_floor (R := ℝ)))
      have hzero : ∀ τ ∈ Set.Icc τ_min τ_max,
          cdf (poissonRealFamily θ₁) τ * fn τ 1 +
            (1 - cdf (poissonRealFamily θ₁) τ) * fn τ (-1) + g τ = 0 := fun τ hτ ↦ by
        have h1q := hδ_bnd θ₁ hθ₁_mem τ hτ; have huq := hδ_bnd u.1 u.2.1 τ hτ
        have hτ_nn := hτ₀.trans hτ.1
        simp only [fn, g, klDistance_def, binaryKLDiv_def, pLogLik, pBitProb, ite_true,
          show (-1 : ℤ) ≠ 1 by norm_num, ite_false]
        rw [poissonCdfPoly_eq_cdf_of_floor hθ₁_pos.le hτ_nn,
          poissonCdfPoly_eq_cdf_of_floor (hΘ₁_pos u.2.1).le hτ_nn,
          Real.log_div (hδ_mem.1.trans_le h1q.1).ne' (hδ_mem.1.trans_le huq.1).ne',
          Real.log_div (by linarith [h1q.2, hδ_mem.1] : 0 < 1 - cdf (poissonRealFamily θ₁) τ).ne'
            (by linarith [huq.2, hδ_mem.1] : 0 < 1 - cdf (poissonRealFamily u.1) τ).ne']; ring
      have hBφ_bd : ∀ τ ∈ Set.Icc τ_min τ_max, ∀ b : ℤ, b = 1 ∨ b = -1 → |fn τ b| ≤ Bφ :=
        fun τ hτ b hb ↦ by
          have hbd_θ : ∀ θ' ∈ Θ₁, |pLogLik b ⌊τ⌋₊ θ'| ≤ -Real.log δ := fun θ' hθ' ↦ by
            have h1 := hδ_bnd θ' hθ' τ hτ
            rw [← poissonCdfPoly_eq_cdf_of_floor (hΘ₁_pos hθ').le (hτ₀.trans hτ.1),
              poissonCdfPoly_eq_cdf (hΘ₁_pos hθ').le] at h1
            exact pLogLik_abs_le hb hδ_mem (hΘ₁_pos hθ').le h1
          exact (abs_sub _ _).trans (by dsimp [Bφ]; linarith [hbd_θ u.1 u.2.1, hbd_θ θ₁ hθ₁_mem])
      obtain ⟨hD_sm, hD_bdd, hD_mart⟩ :=
        poisson_shifted_bitSeq_meas_and_mart Θ₁ θ₀ θ₁ τ_min τ_max
          hle w init hA hAne fn g (hm_fn 1) (hm_fn (-1)) hg_meas Bφ Bg hBφ_bd
          (fun τ hτ ↦ (klDistance_abs_le_of_Icc hδ_mem (hδ_bnd θ₁ hθ₁_mem τ hτ)
            (hδ_bnd u.1 u.2.1 τ hτ)).trans (by dsimp [Bg]; linarith)) hzero
      simpa only [E, fn, g, show -((3 / 4 : ℝ) * (w : ℝ) * cε) ^ 2 /
          (2 * (w : ℝ) * (Bφ + Bg) ^ 2) = -c₁ * (w : ℝ) by
            simp only [c₁]; field_simp [(Nat.cast_pos.mpr hw).ne']] using
        azuma_ge_le_shifted (by positivity : 0 ≤ Bφ + Bg) hD_sm hD_bdd hD_mart w
          (by positivity : 0 ≤ (3 / 4 : ℝ) * (w : ℝ) * cε)
    exact (measureReal_mono hsub_union (measure_ne_top _ _)).trans <|
      (measureReal_biUnion_finset_le J E).trans ((Finset.sum_le_sum hazuma_u).trans_eq (by simp))

private lemma poisson_neg_hessian_tail_exp_bound (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    (hθ₁_int : θ₁ ∈ interior Θ₁) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) :
    ∃ (I₀ c₂ : ℝ), 0 < I₀ ∧ 0 < c₂ ∧
      ∀ (w : ℕ), 0 < w → ∀ (init : QuantizationPolicy τ_min τ_max) (n : ℕ), w ≤ n →
        let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
        let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
        ∀ (A : Set (ℕ → ℝ)), MeasurableSet[bitFiltration pol (n - w)] A → P A ≠ 0 →
          (P[|A]).real {ω | (w : ℝ)⁻¹ * ∑ k ∈ Finset.range w,
              (-pLogLikDeriv2 (bitSeq pol (n - w + k) ω) ⌊threshSeq pol (n - w + k) ω⌋₊ θ₁) <
                3 * I₀ / 4} ≤ Real.exp (-c₂ * (w : ℝ)) := by
  have hθ₁_pos : 0 < θ₁ := hΘ₁_pos (interior_subset hθ₁_int)
  obtain ⟨I₀, hI₀_pos, hI₀_bd⟩ := poisson_satisfies_A5_Icc hθ₁_pos hτ₀ hle
  let S_idx : Finset ℕ := Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊
  have hS_ne : S_idx.Nonempty := ⟨⌊τ_min⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hle⟩⟩
  obtain ⟨M₂, _, hM₂⟩ := exists_pLogLikDeriv_bound S_idx hS_ne isCompact_singleton
    (Set.singleton_nonempty θ₁) (Set.singleton_subset_iff.mpr hθ₁_pos) pLogLikDeriv2
    fun b hb k _ ↦ (continuousOn_pLogLik_and_derivs hb k).2.2.1
  let c₂ : ℝ := (I₀ / 4) ^ 2 / (2 * (M₂ + M₂) ^ 2)
  refine ⟨I₀, c₂, hI₀_pos, by positivity, fun w hw init n hn A hA hAne ↦ ?_⟩
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
  let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
  have : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure_zero_p θ₀ θ₁
  have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hAne
  let pFisher : ℕ → ℝ := fun k ↦
    (pCdfD1 k θ₁) ^ 2 / (poissonCdfPoly k θ₁ * (1 - poissonCdfPoly k θ₁))
  have hpFisher_ge : ∀ τ ∈ Set.Icc τ_min τ_max, I₀ ≤ pFisher ⌊τ⌋₊ := fun τ hτ ↦ by
    have hτ_nn := hτ₀.trans hτ.1
    simpa only [pFisher, deriv_cdf_poisson_eq_pCdfD1 hθ₁_pos hτ_nn,
      (poissonCdfPoly_eq_cdf_of_floor hθ₁_pos.le hτ_nn).symm] using hI₀_bd τ hτ
  have hzero : ∀ τ ∈ Set.Icc τ_min τ_max,
      cdf (poissonRealFamily θ₁) τ * pLogLikDeriv2 1 ⌊τ⌋₊ θ₁ +
        (1 - cdf (poissonRealFamily θ₁) τ) * pLogLikDeriv2 (-1) ⌊τ⌋₊ θ₁ +
          pFisher ⌊τ⌋₊ = 0 := fun τ hτ ↦ by
    have hmem := poissonCdfPoly_mem_Ioo (k := ⌊τ⌋₊) hθ₁_pos
    have hq : cdf (poissonRealFamily θ₁) τ = poissonCdfPoly ⌊τ⌋₊ θ₁ :=
      (poissonCdfPoly_eq_cdf_of_floor hθ₁_pos.le (hτ₀.trans hτ.1)).symm
    simp only [pFisher, pLogLikDeriv2, ite_true, show (-1 : ℤ) ≠ 1 by norm_num, ite_false, hq]
    field_simp [hmem.1.ne', (sub_pos.mpr hmem.2).ne']; ring
  have hfisher_bd : ∀ τ ∈ Set.Icc τ_min τ_max, |pFisher ⌊τ⌋₊| ≤ M₂ := fun τ hτ ↦ by
    have hk : ⌊τ⌋₊ ∈ S_idx := Finset.mem_Icc.mpr ⟨Nat.floor_mono hτ.1, Nat.floor_mono hτ.2⟩
    have hmem := poissonCdfPoly_mem_Ioo (k := ⌊τ⌋₊) hθ₁_pos
    have hq : cdf (poissonRealFamily θ₁) τ = poissonCdfPoly ⌊τ⌋₊ θ₁ :=
      (poissonCdfPoly_eq_cdf_of_floor hθ₁_pos.le (hτ₀.trans hτ.1)).symm
    have h1 := abs_le.mp (hM₂ ⌊τ⌋₊ hk θ₁ (Set.mem_singleton θ₁) 1 (Or.inl rfl))
    have h2 := abs_le.mp (hM₂ ⌊τ⌋₊ hk θ₁ (Set.mem_singleton θ₁) (-1) (Or.inr rfl))
    have hz := hzero τ hτ; rw [hq] at hz
    rw [abs_le]; constructor <;> nlinarith [hmem.1, hmem.2]
  have hm_d2 : ∀ b, Measurable (fun τ ↦ pLogLikDeriv2 b ⌊τ⌋₊ θ₁) := fun b ↦
    (measurable_of_countable (fun k : ℕ ↦ pLogLikDeriv2 b k θ₁)).comp
      (Nat.measurable_floor (R := ℝ))
  have hm_f : Measurable (fun τ ↦ pFisher ⌊τ⌋₊) :=
    (measurable_of_countable pFisher).comp (Nat.measurable_floor (R := ℝ))
  obtain ⟨hD_sm, hD_bdd, hD_mart⟩ := poisson_shifted_bitSeq_meas_and_mart Θ₁ θ₀ θ₁ τ_min τ_max
    hle w init hA hAne (fun τ b ↦ pLogLikDeriv2 b ⌊τ⌋₊ θ₁) (fun τ ↦ pFisher ⌊τ⌋₊)
    (hm_d2 1) (hm_d2 (-1)) hm_f M₂ M₂
    (fun τ hτ b hb ↦ hM₂ ⌊τ⌋₊ (Finset.mem_Icc.mpr ⟨Nat.floor_mono hτ.1, Nat.floor_mono hτ.2⟩)
      θ₁ (Set.mem_singleton θ₁) b hb) hfisher_bd hzero
  have hsub : {ω | (w : ℝ)⁻¹ * ∑ k ∈ Finset.range w, (-pLogLikDeriv2
      (bitSeq pol (n - w + k) ω) ⌊threshSeq pol (n - w + k) ω⌋₊ θ₁) < 3 * I₀ / 4} ⊆
      {ω | (w : ℝ) * (I₀ / 4) ≤ ∑ k ∈ Finset.range w, (pLogLikDeriv2
        (bitSeq pol (n - w + k) ω) ⌊threshSeq pol (n - w + k) ω⌋₊ θ₁ +
        pFisher ⌊threshSeq pol (n - w + k) ω⌋₊)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; rw [inv_mul_lt_iff₀ (Nat.cast_pos.mpr hw)] at hω
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hω ⊢
    have hfish_sum : (w : ℝ) * I₀ ≤ ∑ k ∈ Finset.range w, pFisher ⌊threshSeq pol (n - w + k) ω⌋₊ :=
      (by simp : (w : ℝ) * I₀ = ∑ _k ∈ Finset.range w, I₀).trans_le
        (Finset.sum_le_sum fun k _ ↦ hpFisher_ge _ (threshSeq_mem_Icc pol _ ω))
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans <| by
    simpa only [show -((w : ℝ) * (I₀ / 4)) ^ 2 / (2 * (w : ℝ) * (M₂ + M₂) ^ 2) =
      -c₂ * (w : ℝ) by simp only [c₂]; field_simp [(Nat.cast_pos.mpr hw).ne']] using
      azuma_ge_le_shifted (by positivity : 0 ≤ M₂ + M₂) hD_sm hD_bdd hD_mart w
        (by positivity : 0 ≤ (w : ℝ) * (I₀ / 4))

private lemma exists_mvt_ball_center {f f' : ℝ → ℝ} {θ₁ r₀ θ_hat : ℝ}
    (hderiv : ∀ x ∈ Metric.ball θ₁ r₀, HasDerivAt f (f' x) x)
    (hclose : |θ_hat - θ₁| < r₀) (hne : θ_hat ≠ θ₁) :
    ∃ ξ ∈ Metric.ball θ₁ r₀, f θ_hat - f θ₁ = f' ξ * (θ_hat - θ₁) ∧
      |ξ - θ₁| ≤ |θ_hat - θ₁| := by
  have h1 := abs_lt.mp hclose
  have mvt : ∀ {a b}, a < b → -r₀ < a - θ₁ → b - θ₁ < r₀ →
      ∃ ξ ∈ Metric.ball θ₁ r₀, f b - f a = f' ξ * (b - a) ∧ a < ξ ∧ ξ < b :=
    fun {a b} hab ha hb ↦ by
      have hIcc : Set.Icc a b ⊆ Metric.ball θ₁ r₀ := fun x hx ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope f f' hab
        (fun x hx ↦ (hderiv x (hIcc hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ hderiv x (hIcc (Set.Ioo_subset_Icc_self hx)))
      exact ⟨ξ, hIcc (Set.Ioo_subset_Icc_self hξ),
        ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hs).symm, hξ⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨ξ, hξb, _, _, hb⟩ := mvt hlt h1.1 (by linarith [h1.2])
    exact ⟨ξ, hξb, by linarith,
      by rw [abs_of_neg (sub_neg.mpr hb), abs_of_neg (sub_neg.mpr hlt)]; linarith⟩
  · obtain ⟨ξ, hξb, h1', ha, _⟩ := mvt hlt (by linarith [h1.1]) h1.2
    exact ⟨ξ, hξb, h1',
      by rw [abs_of_pos (sub_pos.mpr ha), abs_of_pos (sub_pos.mpr hlt)]; linarith⟩

private lemma poisson_good_event_sq_sub_le {Θ₁ : Set ℝ} {θ₁ τ_min τ_max : ℝ}
    (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0) (hτ₀ : 0 ≤ τ_min)
    {r₀ I₀ M₃ : ℝ} (hr₀ : 0 < r₀) (hI₀ : 0 < I₀) (hM₃ : 0 < M₃)
    (hball_int : Metric.ball θ₁ r₀ ⊆ interior Θ₁)
    (hM₃_bd : ∀ k ∈ Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊, ∀ θ ∈ Metric.ball θ₁ r₀,
      ∀ b : ℤ, b = 1 ∨ b = -1 → |pLogLikDeriv3 b k θ| ≤ M₃)
    {w : ℕ} (hw : 0 < w) {τ_win : Fin w → ℝ} {b_win : Fin w → ℤ}
    (hτ_win : ∀ i, τ_win i ∈ Set.Icc τ_min τ_max)
    (hb_win : ∀ i, b_win i = 1 ∨ b_win i = -1) {θ_hat : ℝ}
    (hmax : ∀ θ ∈ Θ₁,
      windowLogLikSum poissonRealFamily w τ_win b_win θ ≤
        windowLogLikSum poissonRealFamily w τ_win b_win θ_hat)
    (hclose1 : |θ_hat - θ₁| < r₀) (hclose2 : |θ_hat - θ₁| < I₀ / (4 * M₃))
    (hhess : 3 * I₀ / 4 ≤ -(w : ℝ)⁻¹ * ∑ i : Fin w,
      pLogLikDeriv2 (b_win i) ⌊τ_win i⌋₊ θ₁) :
    (θ_hat - θ₁) ^ 2 ≤ (4 / I₀ ^ 2) *
      ((w : ℝ)⁻¹ * ∑ i : Fin w, pLogLikDeriv1 (b_win i) ⌊τ_win i⌋₊ θ₁) ^ 2 := by
  by_cases heq : θ_hat = θ₁
  · subst heq; rw [sub_self, zero_pow two_ne_zero]; positivity
  · let S := fun (f : ℤ → ℕ → ℝ → ℝ) θ ↦ (w : ℝ)⁻¹ * ∑ i : Fin w, f (b_win i) ⌊τ_win i⌋₊ θ
    let L := S pLogLik; let L1 := S pLogLikDeriv1; let L2 := S pLogLikDeriv2
    have hball_pos : ∀ θ ∈ Metric.ball θ₁ r₀, 0 < θ :=
      fun θ hθ ↦ hΘ₁_pos (interior_subset (hball_int hθ))
    have hder : ∀ θ ∈ Metric.ball θ₁ r₀, HasDerivAt L (L1 θ) θ ∧
        HasDerivAt L1 (L2 θ) θ ∧ HasDerivAt L2 (S pLogLikDeriv3 θ) θ := fun θ hθ ↦ by
      let h := fun i ↦ hasDerivAt_pLogLik_order (hb_win i) ⌊τ_win i⌋₊ (hball_pos θ hθ)
      exact ⟨by simpa [L, L1, S] using (HasDerivAt.sum fun i _ ↦ (h i).1).const_mul (w : ℝ)⁻¹,
        by simpa [L1, L2, S] using (HasDerivAt.sum fun i _ ↦ (h i).2.1).const_mul (w : ℝ)⁻¹,
        by simpa [L2, S] using (HasDerivAt.sum fun i _ ↦ (h i).2.2).const_mul (w : ℝ)⁻¹⟩
    have hθ_ball : θ_hat ∈ Metric.ball θ₁ r₀ := by rwa [Metric.mem_ball, Real.dist_eq]
    have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
    have hL1_zero : L1 θ_hat = 0 := by
      refine IsLocalMax.hasDerivAt_eq_zero ?_ (hder θ_hat hθ_ball).1
      obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior θ_hat (hball_int hθ_ball)
      refine Metric.eventually_nhds_iff.mpr ⟨ρ, hρ, fun θ hθ ↦ ?_⟩
      have hθ_mem : θ ∈ Θ₁ := interior_subset (hρ_sub hθ)
      have hL_eq : ∀ u, 0 < u →
          L u = (w : ℝ)⁻¹ * windowLogLikSum poissonRealFamily w τ_win b_win u := fun u hu ↦ by
        rw [windowLogLikSum_def]
        exact congrArg ((w : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦
          (pLogLik_eq_log_bitProb (hb_win i) hu.le (hτ₀.trans (hτ_win i).1)).symm)
      rw [hL_eq θ (hΘ₁_pos hθ_mem), hL_eq θ_hat (hball_pos θ_hat hθ_ball)]
      exact mul_le_mul_of_nonneg_left (hmax θ hθ_mem) (inv_nonneg.mpr hw_pos.le)
    obtain ⟨ξ, hξ_ball, hξ_mvt, hξ_dist⟩ :=
      exists_mvt_ball_center (fun x hx ↦ (hder x hx).2.1) hclose1 heq
    have hL2_diff : |L2 ξ - L2 θ₁| ≤ M₃ * |ξ - θ₁| := by
      have hbd : ∀ x ∈ Metric.ball θ₁ r₀, ‖deriv L2 x‖ ≤ M₃ := fun x hx ↦ by
        rw [(hder x hx).2.2.deriv, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hw_pos.le)]
        exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ hM₃_bd ⌊τ_win i⌋₊
            (Finset.mem_Icc.mpr ⟨Nat.floor_mono (hτ_win i).1, Nat.floor_mono (hτ_win i).2⟩)
            x hx (b_win i) (hb_win i))) (by positivity)).trans_eq
          (by simp [Finset.sum_const, hw_pos.ne'])
      simpa only [Real.norm_eq_abs] using (convex_ball θ₁ r₀).norm_image_sub_le_of_norm_deriv_le
        (fun x hx ↦ (hder x hx).2.2.differentiableAt) hbd (Metric.mem_ball_self hr₀) hξ_ball
    have hL2_ξ : I₀ / 2 ≤ -L2 ξ := by
      have h1 : |L2 ξ - L2 θ₁| ≤ I₀ / 4 := hL2_diff.trans <| (mul_le_mul_of_nonneg_left
        (hξ_dist.trans hclose2.le) hM₃.le).trans_eq (by field_simp)
      linarith [(abs_le.mp h1).2,
        show 3 * I₀ / 4 ≤ -L2 θ₁ by simpa only [L2, S, neg_mul] using hhess]
    have hsq : (I₀ / 2) ^ 2 * (θ_hat - θ₁) ^ 2 ≤ (L1 θ₁) ^ 2 := by
      rw [show L1 θ₁ = (-L2 ξ) * (θ_hat - θ₁) by linarith, mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [hI₀]) hL2_ξ) (sq_nonneg _)
    exact le_of_eq_of_le (by field_simp; ring)
      (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 / I₀ ^ 2))

/-- Integrability of the squared estimation error `(aquteEst ... n - θ₁)^2` for the Poisson
family under `changeMeasure poissonRealFamily θ₀ θ₁ 0`. -/
theorem integrable_poisson_aquteEst_sq_sub (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    (hΘ₁ : IsCompact Θ₁) (hθ₁_int : θ₁ ∈ interior Θ₁) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max)
    {w : ℕ} (init : QuantizationPolicy τ_min τ_max) {n : ℕ} (hn : w ≤ n) :
    Integrable (fun ω ↦ (aquteEst poissonRealFamily Θ₁ θ₀ w hle init n ω - θ₁) ^ 2)
      (changeMeasure poissonRealFamily θ₀ θ₁ 0) := by
  obtain ⟨R, hD⟩ := hΘ₁.isBounded.subset_closedBall θ₁
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
  have : IsProbabilityMeasure (changeMeasure poissonRealFamily θ₀ θ₁ 0) :=
    isProbabilityMeasure_changeMeasure_zero_p θ₀ θ₁
  refine Integrable.of_bound
    ((((measurable_aquteEst_filtration poissonRealFamily Θ₁ θ₀ w hle init hn).mono
      ((bitFiltration pol).le n) le_rfl).sub measurable_const).pow_const 2).aestronglyMeasurable
    (R ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_sq]; nlinarith [abs_le.mp (Real.dist_eq _ θ₁ ▸
    Metric.mem_closedBall.mp (hD (poisson_aquteEst_mem θ₀ w hΘ₁
      ⟨θ₁, interior_subset hθ₁_int⟩ hΘ₁_pos hτ₀ hle init n ω)))]

/-- Uniform conditional mean-squared error bound `O(1 / w)` for the sliding-window Poisson
1-bit MLE `aquteEst` on compact `Θ₁ ⊆ (0, ∞)`. -/
theorem poisson_aquteEst_cond_mse_le (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    (hΘ₁ : IsCompact Θ₁) (hθ₁_int : θ₁ ∈ interior Θ₁) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (w : ℕ), 0 < w → ∀ (init : QuantizationPolicy τ_min τ_max) (n : ℕ), w ≤ n →
        let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
        let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
        ∀ (A : Set (ℕ → ℝ)), MeasurableSet[bitFiltration pol (n - w)] A →
          ∫ ω in A, (aquteEst poissonRealFamily Θ₁ θ₀ w hle init n ω - θ₁) ^ 2 ∂P ≤
            (C / (w : ℝ)) * P.real A := by
  have hθ₁_mem : θ₁ ∈ Θ₁ := interior_subset hθ₁_int; have hθ₁_pos : 0 < θ₁ := hΘ₁_pos hθ₁_mem
  obtain ⟨r₀, hr₀_pos, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior θ₁ hθ₁_int
  let S_idx : Finset ℕ := Finset.Icc ⌊τ_min⌋₊ ⌊τ_max⌋₊
  have hS_ne : S_idx.Nonempty := ⟨⌊τ_min⌋₊, Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_mono hle⟩⟩
  have hIcc_pos : Set.Icc (θ₁ - r₀ / 2) (θ₁ + r₀ / 2) ⊆ Set.Ioi 0 := fun θ hθ ↦
    hΘ₁_pos (interior_subset (hball_int (Metric.mem_ball.mpr (Real.dist_eq θ θ₁ ▸
      abs_lt.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩))))
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_pLogLikDeriv_bound S_idx hS_ne isCompact_singleton
    (Set.singleton_nonempty θ₁) (Set.singleton_subset_iff.mpr hθ₁_pos) pLogLikDeriv1
    fun b hb k _ ↦ (continuousOn_pLogLik_and_derivs hb k).2.1
  obtain ⟨M₃, hM₃_pos, hM₃⟩ := exists_pLogLikDeriv_bound S_idx hS_ne isCompact_Icc
    ⟨θ₁, by linarith, by linarith⟩ hIcc_pos pLogLikDeriv3
    fun b hb k _ ↦ (continuousOn_pLogLik_and_derivs hb k).2.2.2
  obtain ⟨I₀, c₂, hI₀_pos, hc₂_pos, hhess_tail⟩ :=
    poisson_neg_hessian_tail_exp_bound Θ₁ θ₀ θ₁ τ_min τ_max hθ₁_int hΘ₁_pos hτ₀ hle
  obtain ⟨m, c₁, hc₁_pos, hest_tail⟩ :=
    poisson_aquteEst_tail_exp_bound Θ₁ θ₀ θ₁ τ_min τ_max hΘ₁ hθ₁_int hΘ₁_pos hτ₀ hle
      (by positivity : 0 < min (r₀ / 2) (I₀ / (8 * M₃)))
  obtain ⟨R, hD⟩ := hΘ₁.isBounded.subset_closedBall θ₁
  let C : ℝ := 4 * M₁ ^ 2 / I₀ ^ 2 + R ^ 2 * ((m : ℝ) / c₁ + 1 / c₂)
  refine ⟨C, by positivity, fun w hw init n hn A hA ↦ ?_⟩
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
  let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
  let θhat := aquteEst poissonRealFamily Θ₁ θ₀ w hle init n
  have : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure_zero_p θ₀ θ₁
  by_cases hA0 : P A = 0
  · rw [Measure.restrict_eq_zero.mpr hA0, integral_zero_measure, measureReal_def, hA0]; simp
  have : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hA0
  have hscore_zero : ∀ τ ∈ Set.Icc τ_min τ_max,
      cdf (poissonRealFamily θ₁) τ * pLogLikDeriv1 1 ⌊τ⌋₊ θ₁ +
        (1 - cdf (poissonRealFamily θ₁) τ) * pLogLikDeriv1 (-1) ⌊τ⌋₊ θ₁ + 0 = 0 := fun τ hτ ↦ by
    have hmem := poissonCdfPoly_mem_Ioo (k := ⌊τ⌋₊) hθ₁_pos
    have hq : cdf (poissonRealFamily θ₁) τ = poissonCdfPoly ⌊τ⌋₊ θ₁ :=
      (poissonCdfPoly_eq_cdf_of_floor hθ₁_pos.le (hτ₀.trans hτ.1)).symm
    simp only [pLogLikDeriv1, ite_true, show (-1 : ℤ) ≠ 1 by norm_num, ite_false, hq]
    field_simp [hmem.1.ne', (sub_pos.mpr hmem.2).ne']; ring
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦
    pLogLikDeriv1 (bitSeq pol (n - w + k) ω) ⌊threshSeq pol (n - w + k) ω⌋₊ θ₁
  have hm_d1 : ∀ b, Measurable (fun τ ↦ pLogLikDeriv1 b ⌊τ⌋₊ θ₁) := fun b ↦
    (measurable_of_countable (fun k : ℕ ↦ pLogLikDeriv1 b k θ₁)).comp
      (Nat.measurable_floor (R := ℝ))
  obtain ⟨hZ_sm, hZ_bdd, hZ_mart⟩ := poisson_shifted_bitSeq_meas_and_mart Θ₁ θ₀ θ₁ τ_min τ_max
    hle w init hA hA0 (fun τ b ↦ pLogLikDeriv1 b ⌊τ⌋₊ θ₁) (fun _ ↦ 0)
    (hm_d1 1) (hm_d1 (-1)) measurable_const M₁ 0
    (fun τ hτ b hb ↦ hM₁ ⌊τ⌋₊ (Finset.mem_Icc.mpr ⟨Nat.floor_mono hτ.1, Nat.floor_mono hτ.2⟩)
      θ₁ (Set.mem_singleton θ₁) b hb) (fun _ _ ↦ by rw [abs_zero]) hscore_zero
  dsimp only at hZ_sm hZ_bdd hZ_mart; simp only [add_zero] at hZ_sm hZ_bdd hZ_mart
  have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hL2_int : Integrable (fun ω ↦ (4 / I₀ ^ 2) * ((w : ℝ)⁻¹ * ∑ k ∈ Finset.range w, Z k ω) ^ 2)
      (P[|A]) := by
    refine Integrable.of_bound (StronglyMeasurable.aestronglyMeasurable <|
      stronglyMeasurable_const.mul ((Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        (hZ_sm k).mono ((shiftFiltration (bitFiltration pol) (n - w)).le _)).const_mul _ |>.pow 2))
      ((4 / I₀ ^ 2) * M₁ ^ 2) (ae_of_all _ fun ω ↦ ?_)
    have hsb : |(w : ℝ)⁻¹ * ∑ k ∈ Finset.range w, Z k ω| ≤ M₁ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hw_pos.le)]
      exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ ↦ hZ_bdd k ω)) (by positivity)).trans_eq
        (by simp [Finset.sum_const, hw_pos.ne'])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [abs_le.mp hsb]) (by positivity)
  have hscore_mse : ∫ ω, (4 / I₀ ^ 2) * ((w : ℝ)⁻¹ * ∑ k ∈ Finset.range w, Z k ω) ^ 2 ∂(P[|A]) ≤
      (4 * M₁ ^ 2 / I₀ ^ 2) / (w : ℝ) := by
    simp_rw [mul_pow, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (integral_sq_sum_martingale_diff_le hM₁_pos.le hZ_sm hZ_bdd hZ_mart w)
      (by positivity)) (by positivity)).trans_eq (by field_simp)
  let B₁ : Set (ℕ → ℝ) := {ω | min (r₀ / 2) (I₀ / (8 * M₃)) ≤ |θhat ω - θ₁|}
  let B₂ : Set (ℕ → ℝ) := {ω | (w : ℝ)⁻¹ * ∑ k ∈ Finset.range w,
    (-pLogLikDeriv2 (bitSeq pol (n - w + k) ω) ⌊threshSeq pol (n - w + k) ω⌋₊ θ₁) <
      3 * I₀ / 4}
  have hB₁_meas : MeasurableSet B₁ := measurableSet_le measurable_const <|
    continuous_abs.measurable.comp (((measurable_aquteEst_filtration poissonRealFamily Θ₁ θ₀
      w hle init hn).mono ((bitFiltration pol).le n) le_rfl).sub measurable_const)
  have hm_d2 : ∀ b, Measurable (fun τ ↦ -pLogLikDeriv2 b ⌊τ⌋₊ θ₁) := fun b ↦
    (measurable_of_countable (fun k : ℕ ↦ -pLogLikDeriv2 b k θ₁)).comp
      (Nat.measurable_floor (R := ℝ))
  have hB₂_meas : MeasurableSet B₂ := measurableSet_lt ((Finset.measurable_sum _ fun k _ ↦
    measurable_thresh_bit_fn pol (n - w + k) (measurable_threshSeq pol _) (measurable_bitSeq pol _)
      (fun τ b ↦ -pLogLikDeriv2 b ⌊τ⌋₊ θ₁) (hm_d2 1) (hm_d2 (-1))).const_mul _) measurable_const
  have hexp_le : ∀ c : ℝ, 0 < c → Real.exp (-c * (w : ℝ)) ≤ (1 / c) / (w : ℝ) := fun c hc ↦ by
    rw [neg_mul, Real.exp_neg, show (1 / c) / (w : ℝ) = (c * (w : ℝ))⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c * (w : ℝ))])
  have hbad_meas : (P[|A]).real (B₁ ∪ B₂) ≤ ((m : ℝ) / c₁ + 1 / c₂) / (w : ℝ) :=
    (measureReal_union_le B₁ B₂).trans <| (add_le_add (hest_tail w hw init n hn A hA hA0)
      (hhess_tail w hw init n hn A hA hA0)).trans <| (add_le_add (mul_le_mul_of_nonneg_left
        (hexp_le c₁ hc₁_pos) (Nat.cast_nonneg _)) (hexp_le c₂ hc₂_pos)).trans_eq (by ring)
  have hind_int : Integrable ((B₁ ∪ B₂).indicator (fun _ ↦ R ^ 2)) (P[|A]) :=
    (integrable_const (R ^ 2)).indicator (hB₁_meas.union hB₂_meas)
  have h_int_cond : Integrable (fun ω ↦ (θhat ω - θ₁) ^ 2) (P[|A]) :=
    (integrable_poisson_aquteEst_sq_sub Θ₁ θ₀ θ₁ τ_min τ_max hΘ₁ hθ₁_int
      hΘ₁_pos hτ₀ hle init hn).integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hA0)
  have hcond_mse : ∫ ω, (θhat ω - θ₁) ^ 2 ∂(P[|A]) ≤ C / (w : ℝ) := by
    refine (integral_mono h_int_cond (hL2_int.add hind_int) fun ω ↦ ?_).trans ?_
    · dsimp only [Pi.add_apply]
      by_cases hω : ω ∈ B₁ ∪ B₂
      · rw [Set.indicator_of_mem hω]
        have := abs_le.mp (Real.dist_eq _ θ₁ ▸ Metric.mem_closedBall.mp
          (hD (poisson_aquteEst_mem θ₀ w hΘ₁ ⟨θ₁, hθ₁_mem⟩ hΘ₁_pos hτ₀ hle init n ω)))
        exact le_add_of_nonneg_of_le (by positivity) (by nlinarith)
      · rw [Set.indicator_of_notMem hω, add_zero]; rw [Set.mem_union, not_or] at hω
        have hlt1 : |θhat ω - θ₁| < min (r₀ / 2) (I₀ / (8 * M₃)) := lt_of_not_ge hω.1
        have hhess : 3 * I₀ / 4 ≤ -(w : ℝ)⁻¹ * ∑ i : Fin w,
            pLogLikDeriv2 (bitSeq pol (n - w + i.1) ω) ⌊threshSeq pol (n - w + i.1) ω⌋₊ θ₁ := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦
            pLogLikDeriv2 (bitSeq pol (n - w + k) ω) ⌊threshSeq pol (n - w + k) ω⌋₊ θ₁) w]
          simpa only [Finset.sum_neg_distrib, mul_neg, neg_mul] using
            (le_of_not_gt hω.2 : 3 * I₀ / 4 ≤ _)
        exact (poisson_good_event_sq_sub_le hΘ₁_pos hτ₀ (half_pos hr₀_pos) hI₀_pos hM₃_pos
          ((Metric.ball_subset_ball (by linarith)).trans hball_int) (fun k hk θ hθ b hb ↦
            hM₃ k hk θ (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ; exact ⟨by linarith, by linarith⟩)
              b hb) hw (fun i ↦ threshSeq_mem_Icc pol _ ω)
          (fun i ↦ bitSeq_eq_one_or_neg_one pol _ ω)
          (poisson_aquteEst_max θ₀ θ₁ hΘ₁ hθ₁_int hΘ₁_pos hτ₀ hle w init n ω)
          (hlt1.trans_le (min_le_left _ _))
          (hlt1.trans_le ((min_le_right _ _).trans (by gcongr; norm_num))) hhess).trans_eq
          (by rw [Fin.sum_univ_eq_sum_range (fun k ↦ Z k ω) w])
    · dsimp only [Pi.add_apply]
      rw [integral_add hL2_int hind_int, integral_indicator (hB₁_meas.union hB₂_meas),
        setIntegral_const, smul_eq_mul, mul_comm]
      exact (add_le_add hscore_mse (mul_le_mul_of_nonneg_left hbad_meas (sq_nonneg _))).trans_eq
        (by simp only [C]; ring)
  have hcond_eq : (P.real A)⁻¹ * ∫ ω in A, (θhat ω - θ₁) ^ 2 ∂P =
      ∫ ω, (θhat ω - θ₁) ^ 2 ∂(P[|A]) := by
    change _ = ∫ ω, _ ∂((P A)⁻¹ • P.restrict A)
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← measureReal_def]
  have hPA_pos : 0 < P.real A := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hA0 (measure_ne_top P A)
  rw [← hcond_eq, inv_mul_le_iff₀ hPA_pos] at hcond_mse
  simpa [mul_comm] using hcond_mse

/-- Almost-everywhere `ℱ_{n - w}`-conditional mean-squared error bound `O(1 / w)` for the
sliding-window Poisson 1-bit MLE `aquteEst` over compact `Θ₁ ⊆ (0, ∞)`. -/
theorem poisson_condExp_aquteEst_sq_sub_le (Θ₁ : Set ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    (hΘ₁ : IsCompact Θ₁) (hθ₁_int : θ₁ ∈ interior Θ₁) (hΘ₁_pos : Θ₁ ⊆ Set.Ioi 0)
    (hτ₀ : 0 ≤ τ_min) (hle : τ_min ≤ τ_max) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (w : ℕ), 0 < w → ∀ (init : QuantizationPolicy τ_min τ_max) (n : ℕ), w ≤ n →
        let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
        let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
        P[fun ω ↦ (aquteEst poissonRealFamily Θ₁ θ₀ w hle init n ω - θ₁) ^ 2 |
            bitFiltration pol (n - w)] ≤ᵐ[P] fun _ ↦ C / (w : ℝ) := by
  obtain ⟨C, hC_pos, hmse⟩ :=
    poisson_aquteEst_cond_mse_le Θ₁ θ₀ θ₁ τ_min τ_max hΘ₁ hθ₁_int hΘ₁_pos hτ₀ hle
  refine ⟨C, hC_pos, fun w hw init n hn ↦ ?_⟩
  let pol := aqutePolicy poissonRealFamily Θ₁ θ₀ w hle init
  let P := changeMeasure poissonRealFamily θ₀ θ₁ 0
  have : IsProbabilityMeasure P := isProbabilityMeasure_changeMeasure_zero_p θ₀ θ₁
  let f : (ℕ → ℝ) → ℝ := fun ω ↦ (aquteEst poissonRealFamily Θ₁ θ₀ w hle init n ω - θ₁) ^ 2
  let m := bitFiltration pol (n - w); have hm : m ≤ MeasurableSpace.pi := (bitFiltration pol).le _
  refine ae_of_ae_trim hm <| @ae_le_of_forall_setIntegral_le (ℕ → ℝ) m (P.trim hm) (P[f | m])
    (fun _ ↦ C / (w : ℝ)) (integrable_condExp.trim hm stronglyMeasurable_condExp)
    (integrable_const _) fun A hA _ ↦ ?_
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hA,
    setIntegral_condExp hm (integrable_poisson_aquteEst_sq_sub Θ₁ θ₀ θ₁ τ_min τ_max
      hΘ₁ hθ₁_int hΘ₁_pos hτ₀ hle init hn) hA]
  exact (hmse w hw init n hn A hA).trans_eq <| by
    simp [P, measureReal_def, trim_measurableSet_eq hm hA, mul_comm]

end Papers.arxiv_2608_18391
