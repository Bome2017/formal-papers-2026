module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Louis Sharrock, David T.
   Frazier, Jeremias Knoblauch, "Markov chain Monte Carlo for predictively oriented posteriors",
   arXiv:2610.01818 (v1), https://arxiv.org/abs/2610.01818v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01818.Defs
public import Papers.arxiv_2610_01818.FiniteParticleBias
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Predictive Concentration and Kernel Scoring Rule Bounds

Predictive generalisation bounds, general U-statistic
finite-particle bias, Hilbert-space RKHS kernel scoring rules, and a continuous-domain witness on
$\Theta = \mathbb{R}, \mathcal{X} = \mathbb{R}$.

## Main declarations

* `integrable_empiricalScore_pi`, `integrable_finiteParticleBias_pi`,
  `expected_scoreDivergence_particleProPosterior_le`,
  `expected_scoreDivergence_particleProPosterior_rate`: Section 5.2 & Appendix A.3 bounds.
* `finiteParticleBias_kernelScore_eq`: general U-statistic decomposition
  $\beta_{n,m}(Q) = m^{-1} \iint \eta(\theta, \theta')\,\mathrm{d}Q(\theta)\,\mathrm{d}Q(\theta')$.
* `kernelMeanEmbedding`, `kernelScoringRule`, `kernelInteraction`,
  `scoreDivergence_kernelScoringRule_eq`, `isProperScoringRule_kernelScoringRule`,
  `isConvexScoringRule_kernelScoringRule`, `empiricalScore_inducedPredictive_kernelScoringRule_eq`,
  `finiteParticleBias_kernelScoringRule_eq`, `hasVanishingParticleBias_kernelScoringRule`:
  Hilbert-space RKHS scoring rule API, properness, convexity, and
  `\label{lemma:di-beta}`.
* `exists_predictive_concentration_witness`: continuous-domain joint witness on
  $\Theta = \mathbb{R}$, $\mathcal{X} = \mathbb{R}$.

## Source correspondence

* `mcmc-pro-v3.tex` (`arXiv:2610.01818v1`): Section 5.2,
  Appendix A.3, and Appendix B.3.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_01818

universe u
section PrivateHelpers
private lemma mp_integral_comp {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {ν : Measure α} {proj : Ω → α}
    (hmp : MeasurePreserving proj μ ν) {f : α → E} (hf : Integrable f ν) :
    (∫ ω, f (proj ω) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hmp.map_eq] at hf ⊢; exact (integral_map hmp.aemeasurable hf.aestronglyMeasurable).symm
private lemma integral_empiricalMeasure_of_sm {Θ E : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (θ : Fin m → Θ)
    {f : Θ → E} (hf : StronglyMeasurable f) :
    (∫ θ', f θ' ∂empiricalMeasure θ) = (m : ℝ)⁻¹ • ∑ j : Fin m, f (θ j) := by
  rw [empiricalMeasure_eq_empiricalFiniteMeasure,
    TauCeti.Probability.integral_empiricalFiniteMeasure hf, Fintype.card_fin]
private lemma measurePreserving_pair_eval {Θ : Type*} [MeasurableSpace Θ] {m : ℕ}
    (Q : Measure Θ) [IsProbabilityMeasure Q] {j l : Fin m} (hjl : j ≠ l) :
    MeasurePreserving (fun θ : Fin m → Θ ↦ (θ j, θ l)) (productPrior m Q) (Q.prod Q) := by
  have hm := (measurable_pi_apply (X := fun _ : Fin m ↦ Θ) j).prodMk (measurable_pi_apply l)
  refine ⟨hm, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
  let s : Fin m → Set Θ := fun k ↦ if k = j then A else if k = l then B else Set.univ
  have hpre : (fun θ : Fin m → Θ ↦ (θ j, θ l)) ⁻¹' (A ×ˢ B) = Set.univ.pi s := by
    ext θ; simp only [mem_preimage, mem_prod, mem_univ_pi]
    exact ⟨fun ⟨hj, hl⟩ k ↦ by dsimp [s]; split_ifs with h1 h2; exacts [h1 ▸ hj, h2 ▸ hl, trivial],
      fun hk ↦ ⟨by simpa [s] using hk j, by simpa [s, hjl.symm] using hk l⟩⟩
  rw [Measure.map_apply hm (hA.prod hB), hpre, productPrior_def, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← Finset.mul_prod_erase
      (Finset.univ.erase j) _ (Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩),
    Finset.prod_eq_one fun k hk ↦ by
      simp [s, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]]
  simp [s, hjl.symm]
private lemma integral_centered_avg_sq_eq_pi {α : Type*} [MeasurableSpace α]
    {P₀ : Measure α} [IsProbabilityMeasure P₀] {Z : α → ℝ} {n : ℕ} (hn : 0 < n)
    (hZ_meas : Measurable Z) (hZ_mean : (∫ y, Z y ∂P₀) = 0)
    (hZ2_int : Integrable (fun y ↦ Z y ^ 2) P₀) :
    (∫ x : Fin n → α, ((n : ℝ)⁻¹ * ∑ i : Fin n, Z (x i)) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦ P₀)) = (n : ℝ)⁻¹ * ∫ y, Z y ^ 2 ∂P₀ := by
  let Pn := Measure.pi fun _ : Fin n ↦ P₀
  have hmp := fun i : Fin n ↦ measurePreserving_eval (fun _ : Fin n ↦ P₀) i
  have hL2 : ∀ i : Fin n, MemLp (fun x : Fin n → α ↦ Z (x i)) 2 Pn := fun i ↦
    (memLp_two_iff_integrable_sq (hZ_meas.comp (measurable_pi_apply i)).aestronglyMeasurable).mpr
      ((hmp i).integrable_comp_of_integrable hZ2_int)
  have hpi : ∀ i j : Fin n, Integrable (fun x : Fin n → α ↦ Z (x i) * Z (x j)) Pn :=
    fun i j ↦ (hL2 i).integrable_mul (hL2 j)
  have hpair : ∀ i j : Fin n,
      (∫ x : Fin n → α, Z (x i) * Z (x j) ∂Pn) = if i = j then ∫ y, Z y ^ 2 ∂P₀ else 0 := by
    intro i j; by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; simp_rw [← sq]; exact mp_integral_comp (hmp i) hZ2_int
    · rw [ite_eq_right hij]
      let g : Fin n → α → ℝ := fun k y ↦ if k = i then Z y else if k = j then Z y else 1
      have hprod : ∀ x : Fin n → α, Z (x i) * Z (x j) = ∏ k : Fin n, g k (x k) := fun x ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← Finset.mul_prod_erase
          (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
          Finset.prod_eq_one fun k hk ↦ by simp [g,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]]
        simp [g, Ne.symm hij]
      simp_rw [hprod]; dsimp [Pn]; rw [integral_fintype_prod_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [g] using hZ_mean)
  simp_rw [fun x : Fin n → α ↦ show ((n : ℝ)⁻¹ * ∑ i : Fin n, Z (x i)) ^ 2 =
      ((n : ℝ)⁻¹ ^ 2) * ∑ i : Fin n, ∑ j : Fin n, Z (x i) * Z (x j) from by
    rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpi i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hpi _ j, hpair]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr hn.ne']
private lemma integrable_of_sm_bound {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : Ω → E}
    (hf : StronglyMeasurable f) (B : ℝ) (hf_bdd : ∀ ω, ‖f ω‖ ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hf_bdd)
private lemma integrable_norm_sq_of_bound {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : Ω → E}
    (hf : StronglyMeasurable f) {B : ℝ} (hf_bdd : ∀ ω, ‖f ω‖ ≤ B) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (integrable_const (B ^ 2)).mono' (hf.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (hf_bdd ω) 2))
private lemma integrable_inner_const {Ω 𝓗 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {f : Ω → 𝓗}
    (hf : Integrable f μ) (v : 𝓗) : Integrable (fun ω ↦ inner ℝ (f ω) v) μ :=
  ((innerSL ℝ v).integrable_comp hf).congr
    (Filter.Eventually.of_forall fun ω ↦ by simp [innerSL_apply_apply, real_inner_comm])
private lemma integral_inner_const_left {Ω 𝓗 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {f : Ω → 𝓗}
    (hf : Integrable f μ) (v : 𝓗) : (∫ ω, inner ℝ (f ω) v ∂μ) = inner ℝ (∫ ω, f ω ∂μ) v := by
  rw [show (fun ω ↦ inner ℝ (f ω) v) = fun ω ↦ innerSL ℝ v (f ω) from
      funext fun ω ↦ by rw [innerSL_apply_apply, real_inner_comm],
    (innerSL ℝ v).integral_comp_comm hf, innerSL_apply_apply, real_inner_comm]
private lemma avg_const_bound_le {α : Type*} {n : ℕ} (hn : 0 < n) {f : α → ℝ} {B : ℝ}
    (x : Fin n → α) (hf : ∀ y, |f y| ≤ B) : |(n : ℝ)⁻¹ * ∑ i : Fin n, f (x i)| ≤ B := by
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hf (x i)).trans_eq
      (show (∑ _ : Fin n, B) = (n : ℝ) * B by simp))) (by positivity)).trans_eq ?_
  exact inv_mul_cancel_left₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hn.ne') B
private lemma aemeasurable_finiteParticleLoss_of_uncurry {Θ 𝓧 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝓧] {P : Kernel Θ 𝓧} {S : Measure 𝓧 → 𝓧 → ℝ} {π₀ : Measure Θ}
    {n m : ℕ} (hS_emp_meas : Measurable (Function.uncurry fun (θ : Fin m → Θ) (y : 𝓧) ↦
      S (inducedPredictive P (empiricalMeasure θ)) y)) (x : Fin n → 𝓧) :
    AEMeasurable (finiteParticleLoss (m := m) P S x) (productPrior m π₀) :=
  (by simp_rw [finiteParticleLoss_def, empiricalScore_def]; exact (Finset.measurable_sum
    Finset.univ fun i _ ↦ hS_emp_meas.comp (measurable_id.prodMk measurable_const)).const_mul _ :
      Measurable fun θ : Fin m → Θ ↦ finiteParticleLoss P S x θ).aemeasurable
end PrivateHelpers
section PredictiveConcentration
variable {Θ 𝓧 : Type u} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- Integrability and unbiased expectation of `empiricalScore` under $P_0^{\otimes n}$. -/
theorem integrable_empiricalScore_pi (S : Measure 𝓧 → 𝓧 → ℝ) (P' P₀ : Measure 𝓧)
    [IsProbabilityMeasure P₀] {n : ℕ} (hn : 0 < n) (hS : Integrable (S P') P₀) :
    Integrable (fun x : Fin n → 𝓧 ↦ empiricalScore S x P')
      (Measure.pi fun _ : Fin n ↦ P₀) ∧
    (∫ x : Fin n → 𝓧, empiricalScore S x P' ∂(Measure.pi fun _ : Fin n ↦ P₀)) =
      expectedScore S P' P₀ := by
  let Pn := Measure.pi fun _ : Fin n ↦ P₀
  have hmp : ∀ i : Fin n, MeasurePreserving (Function.eval i) Pn P₀ :=
    fun i ↦ measurePreserving_eval _ i
  have hi : ∀ i : Fin n, Integrable (fun x : Fin n → 𝓧 ↦ S P' (x i)) Pn :=
    fun i ↦ (hmp i).integrable_comp_of_integrable hS
  refine ⟨by simpa only [empiricalScore_def] using
    (integrable_finsetSum Finset.univ fun i _ ↦ hi i).const_mul (n : ℝ)⁻¹, ?_⟩
  simp_rw [empiricalScore_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hi i]
  simp_rw [fun i ↦ (mp_integral_comp (hmp i) hS).trans (expectedScore_def S P' P₀).symm]
  simp [inv_mul_cancel_left₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hn.ne')]

/-- Integrability of `x ↦ finiteParticleBias P S m x Q_star` under $P_0^{\otimes n}$. -/
theorem integrable_finiteParticleBias_pi (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    {S : Measure 𝓧 → 𝓧 → ℝ} (hS_conv : IsConvexScoringRule S) {P₀ : Measure 𝓧}
    [IsProbabilityMeasure P₀] {M : ∀ n : ℕ, (Fin n → 𝓧) → Measure Θ → ℝ} {C_bias : ℝ}
    (h_bias : HasVanishingParticleBias P S M C_bias) {Q_star : Measure Θ}
    [IsProbabilityMeasure Q_star] {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h_int_M : Integrable (fun x : Fin n → 𝓧 ↦ M n x Q_star) (Measure.pi fun _ : Fin n ↦ P₀))
    (hS_emp_meas : Measurable (Function.uncurry fun (θ : Fin m → Θ) (y : 𝓧) ↦
      S (inducedPredictive P (empiricalMeasure θ)) y))
    (h_int_star : ∀ y : 𝓧, Integrable (fun θ : Fin m → Θ ↦
      S (inducedPredictive P (empiricalMeasure θ)) y) (productPrior m Q_star))
    (hS_star_int : Integrable (S (inducedPredictive P Q_star)) P₀) :
    Integrable (fun x : Fin n → 𝓧 ↦ finiteParticleBias P S m x Q_star)
      (Measure.pi fun _ : Fin n ↦ P₀) := by
  let Pn := Measure.pi fun _ : Fin n ↦ P₀
  have havg := hS_emp_meas.stronglyMeasurable.integral_prod_left (μ := productPrior m Q_star)
  have ha1 : AEStronglyMeasurable (fun x : Fin n → 𝓧 ↦
      ∫ θ : Fin m → Θ, finiteParticleLoss P S x θ ∂productPrior m Q_star) Pn := by
    simp_rw [finiteParticleLoss_def, empiricalScore_def, integral_const_mul,
      fun x : Fin n → 𝓧 ↦ integral_finsetSum Finset.univ fun i _ ↦ h_int_star (x i)]
    exact ((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      havg.comp_measurable (measurable_pi_apply i)).const_smul (n : ℝ)⁻¹).aestronglyMeasurable
  have ha : AEStronglyMeasurable (fun x : Fin n → 𝓧 ↦ finiteParticleBias P S m x Q_star) Pn :=
    (ha1.sub (integrable_empiricalScore_pi S (inducedPredictive P Q_star) P₀ hn
      hS_star_int).1.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [finiteParticleBias_def])
  refine (h_int_M.const_mul (C_bias / (m : ℝ))).mono' ha (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (finiteParticleBias_nonneg P hS_conv hm x Q_star fun i ↦
    h_int_star (x i))]
  linarith [(((hasVanishingParticleBias_def P S M C_bias).mp h_bias).2 n m hm x Q_star).2,
    show C_bias * M n x Q_star / (m : ℝ) = (C_bias / (m : ℝ)) * M n x Q_star by ring]

/-- **Predictive concentration for particle PrO posteriors**
(`\label{thm:predictive-concentration}`, Section 5.2 & Appendix A.3). -/
theorem expected_scoreDivergence_particleProPosterior_le
    (P : Kernel Θ 𝓧) [IsMarkovKernel P] {S : Measure 𝓧 → 𝓧 → ℝ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {P₀ : Measure 𝓧} [IsProbabilityMeasure P₀]
    (hS_prop : IsProperScoringRule S P₀) (hS_conv : IsConvexScoringRule S)
    {M : ∀ n : ℕ, (Fin n → 𝓧) → Measure Θ → ℝ} {C_bias : ℝ}
    (h_bias : HasVanishingParticleBias P S M C_bias) {r : ℕ → ℝ} {C_ent : ℝ}
    (h_conc : HasUniformScoreConcentration P S π₀ P₀ r C_ent) {Q_star : Measure Θ} {C_M : ℝ}
    (h_opt : HasOptimalPredictivePriorKL P S π₀ P₀ M Q_star C_M) {lam : ℝ} (hlam : 0 < lam)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hS_emp_meas : Measurable (Function.uncurry fun (θ : Fin m → Θ) (y : 𝓧) ↦
      S (inducedPredictive P (empiricalMeasure θ)) y))
    (hL_bdd : ∀ x : Fin n → 𝓧, ∃ B : ℝ, ∀ᵐ θ ∂productPrior m π₀, B ≤ finiteParticleLoss P S x θ)
    (h_int_gibbs : ∀ x : Fin n → 𝓧, ∀ i : Fin n, Integrable (fun θ : Fin m → Θ ↦
      S (inducedPredictive P (empiricalMeasure θ)) (x i)) (particleProGibbs (m := m) P S π₀ lam x))
    (h_int_star : ∀ y : 𝓧, Integrable (fun θ : Fin m → Θ ↦
      S (inducedPredictive P (empiricalMeasure θ)) y) (productPrior m Q_star))
    (hS_star_int : Integrable (S (inducedPredictive P Q_star)) P₀)
    (h_div_meas : AEStronglyMeasurable (fun x : Fin n → 𝓧 ↦ scoreDivergence S
      (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀)
      (Measure.pi fun _ : Fin n ↦ P₀)) :
    (∫ x : Fin n → 𝓧, scoreDivergence S
      (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀
      ∂(Measure.pi fun _ : Fin n ↦ P₀)) ≤ scoreDivergence S (inducedPredictive P Q_star) P₀ +
        (klDiv Q_star π₀).toReal / lam + C_bias * C_M / (m : ℝ) + C_ent * r n := by
  let Pn := Measure.pi fun _ : Fin n ↦ P₀; let _ := h_opt.isProb
  let Δ : (Fin n → 𝓧) → ℝ := fun x ↦ sSup {d : ℝ | ∃ Q : Measure Θ, IsProbabilityMeasure Q ∧
    klDiv Q π₀ ≠ ∞ ∧ d = |empiricalScore S x (inducedPredictive P Q) -
      expectedScore S (inducedPredictive P Q) P₀|}
  have hLm := aemeasurable_finiteParticleLoss_of_uncurry (P := P) (S := S) (π₀ := π₀)
    (n := n) hS_emp_meas
  have hLs : ∀ x : Fin n → 𝓧, Integrable (finiteParticleLoss P S x) (productPrior m Q_star) :=
    fun x ↦ by
      change Integrable (fun θ : Fin m → Θ ↦ finiteParticleLoss P S x θ) (productPrior m Q_star)
      simp_rw [finiteParticleLoss_def, empiricalScore_def]
      exact (integrable_finsetSum Finset.univ fun i _ ↦ h_int_star (x i)).const_mul _
  have hbp : ∀ x : Fin n → 𝓧, IsProbabilityMeasure (particleProPosterior P S π₀ lam m x) :=
    fun x ↦ isProbabilityMeasure_particleProPosterior P S hlam hm x (hLm x) (hL_bdd x)
  have hnn : ∀ x : Fin n → 𝓧,
      0 ≤ scoreDivergence S (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀ :=
    fun x ↦ by let _ := hbp x; exact (isProperScoringRule_def S P₀).mp hS_prop _ inferInstance
  let c₀ : ℝ := (klDiv Q_star π₀).toReal / lam - expectedScore S P₀ P₀
  let f₁ : (Fin n → 𝓧) → ℝ := fun x ↦ empiricalScore S x (inducedPredictive P Q_star) + c₀
  let f₂ : (Fin n → 𝓧) → ℝ := fun x ↦ finiteParticleBias P S m x Q_star
  have hub : ∀ x : Fin n → 𝓧,
      scoreDivergence S (inducedPredictive P (particleProPosterior P S π₀ lam m x)) P₀ ≤
        f₁ x + f₂ x + Δ x := fun x ↦ by
    let Qb := particleProPosterior P S π₀ lam m x; let _ := hbp x
    have hvar := proObjective_particleProPosterior_le P hS_conv hlam hm x (hLm x) (hL_bdd x)
      (h_int_gibbs x) Q_star h_opt.kl_ne_top (hLs x)
    rw [proObjective_def, proObjective_def] at hvar
    have hkl : 0 ≤ (klDiv Qb π₀).toReal / lam := div_nonneg ENNReal.toReal_nonneg hlam.le
    have hΔ := le_csSup (h_conc.sup_bddAbove n hn x)
      ⟨Qb, hbp x, klDiv_particleProPosterior_ne_top P S hlam hm x (hLm x) (hL_bdd x), rfl⟩
    have hneg := neg_le_abs
      (empiricalScore S x (inducedPredictive P Qb) - expectedScore S (inducedPredictive P Qb) P₀)
    rw [scoreDivergence_def]; dsimp only [Qb, f₁, f₂, c₀] at hkl hvar hΔ hneg ⊢; linarith
  obtain ⟨hsi, hse⟩ := integrable_empiricalScore_pi S (inducedPredictive P Q_star) P₀ hn hS_star_int
  have hbi := integrable_finiteParticleBias_pi P hS_conv h_bias hn hm
    (h_opt.bias_moment_integrable n hn) hS_emp_meas h_int_star hS_star_int
  have hΔi : Integrable Δ Pn := h_conc.sup_integrable n hn
  have hf₁ : Integrable f₁ Pn := hsi.add (integrable_const c₀)
  have hf₁₂ : Integrable (fun x ↦ f₁ x + f₂ x) Pn := hf₁.add hbi
  have hri : Integrable (fun x ↦ f₁ x + f₂ x + Δ x) Pn := hf₁₂.add hΔi
  have hmono := integral_mono (hri.mono' h_div_meas (Filter.Eventually.of_forall fun x ↦
    (Real.norm_of_nonneg (hnn x)).trans_le (hub x))) hri hub
  have hrhs : (∫ x : Fin n → 𝓧, (f₁ x + f₂ x + Δ x) ∂Pn) =
      scoreDivergence S (inducedPredictive P Q_star) P₀ + (klDiv Q_star π₀).toReal / lam +
        (∫ x : Fin n → 𝓧, f₂ x ∂Pn) + (∫ x : Fin n → 𝓧, Δ x ∂Pn) := by
    rw [integral_add hf₁₂ hΔi, integral_add hf₁ hbi]; dsimp only [f₁]
    rw [integral_add hsi (integrable_const c₀), integral_const, hse]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, c₀,
      scoreDivergence_def, f₂]; ring
  have hbe : (∫ x : Fin n → 𝓧, f₂ x ∂Pn) ≤ C_bias * C_M / (m : ℝ) := by
    have hC : 0 ≤ C_bias / (m : ℝ) :=
      div_nonneg ((hasVanishingParticleBias_def P S M C_bias).mp h_bias).1.le (Nat.cast_nonneg m)
    refine (integral_mono hbi ((h_opt.bias_moment_integrable n hn).const_mul (C_bias / (m : ℝ)))
      fun x ↦ ?_).trans ((integral_const_mul (C_bias / (m : ℝ)) _).trans_le ?_)
    · linarith [(((hasVanishingParticleBias_def P S M C_bias).mp h_bias).2 n m hm x Q_star).2,
        show C_bias * M n x Q_star / (m : ℝ) = (C_bias / (m : ℝ)) * M n x Q_star by ring]
    · exact (mul_le_mul_of_nonneg_left (h_opt.bias_moment_bdd n hn) hC).trans_eq (by ring)
  linarith [h_conc.uniform_bound n hn]

/-- **Predictive concentration rate corollary**:
specializing to $\lambda_n = c_\lambda \sqrt{n} / \log n$ ($n \ge 2$, $c_\lambda > 0$). -/
theorem expected_scoreDivergence_particleProPosterior_rate
    (P : Kernel Θ 𝓧) [IsMarkovKernel P] {S : Measure 𝓧 → 𝓧 → ℝ}
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {P₀ : Measure 𝓧} [IsProbabilityMeasure P₀]
    (hS_prop : IsProperScoringRule S P₀) (hS_conv : IsConvexScoringRule S)
    {M : ∀ n : ℕ, (Fin n → 𝓧) → Measure Θ → ℝ} {C_bias : ℝ}
    (h_bias : HasVanishingParticleBias P S M C_bias) {r : ℕ → ℝ} {C_ent : ℝ}
    (h_conc : HasUniformScoreConcentration P S π₀ P₀ r C_ent) {Q_star : Measure Θ} {C_M : ℝ}
    (h_opt : HasOptimalPredictivePriorKL P S π₀ P₀ M Q_star C_M) {c_lam : ℝ} (hc_lam : 0 < c_lam)
    {n m : ℕ} (hn2 : 2 ≤ n) (hm : 0 < m)
    (hS_emp_meas : Measurable (Function.uncurry fun (θ : Fin m → Θ) (y : 𝓧) ↦
      S (inducedPredictive P (empiricalMeasure θ)) y))
    (hL_bdd : ∀ x : Fin n → 𝓧, ∃ B : ℝ, ∀ᵐ θ ∂productPrior m π₀, B ≤ finiteParticleLoss P S x θ)
    (h_int_gibbs : ∀ x : Fin n → 𝓧, ∀ i : Fin n, Integrable (fun θ : Fin m → Θ ↦
      S (inducedPredictive P (empiricalMeasure θ)) (x i))
      (particleProGibbs (m := m) P S π₀ (c_lam * Real.sqrt n / Real.log n) x))
    (h_int_star : ∀ y : 𝓧, Integrable (fun θ : Fin m → Θ ↦
      S (inducedPredictive P (empiricalMeasure θ)) y) (productPrior m Q_star))
    (hS_star_int : Integrable (S (inducedPredictive P Q_star)) P₀)
    (h_div_meas : AEStronglyMeasurable (fun x : Fin n → 𝓧 ↦ scoreDivergence S
      (inducedPredictive P (particleProPosterior P S π₀ (c_lam * Real.sqrt n / Real.log n) m x))
      P₀) (Measure.pi fun _ : Fin n ↦ P₀)) :
    (∫ x : Fin n → 𝓧, scoreDivergence S
      (inducedPredictive P (particleProPosterior P S π₀ (c_lam * Real.sqrt n / Real.log n) m x))
      P₀ ∂(Measure.pi fun _ : Fin n ↦ P₀)) ≤
      scoreDivergence S (inducedPredictive P Q_star) P₀ +
        ((klDiv Q_star π₀).toReal / c_lam + C_ent) * max (Real.log n / Real.sqrt n) (r n) +
        C_bias * C_M / (m : ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) hn2
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (lt_of_lt_of_le (by decide) hn2 : 1 < n))
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hbase := expected_scoreDivergence_particleProPosterior_le P hS_prop hS_conv h_bias h_conc
    h_opt (div_pos (mul_pos hc_lam hsqrt) hlog) hn hm hS_emp_meas hL_bdd h_int_gibbs h_int_star
    hS_star_int h_div_meas
  have hrew : (klDiv Q_star π₀).toReal / (c_lam * Real.sqrt n / Real.log n) =
      ((klDiv Q_star π₀).toReal / c_lam) * (Real.log n / Real.sqrt n) := by
    field_simp [hc_lam.ne', hlog.ne', hsqrt.ne']
  linarith [mul_le_mul_of_nonneg_left (le_max_left (Real.log n / Real.sqrt n) (r n))
      (div_nonneg ENNReal.toReal_nonneg hc_lam.le (a := (klDiv Q_star π₀).toReal)),
    mul_le_mul_of_nonneg_left (le_max_right (Real.log n / Real.sqrt n) (r n)) h_conc.const_pos.le]
end PredictiveConcentration
section KernelScoringRules
section GeneralUStatistic

/-- General U-statistic decomposition for the finite-particle bias. -/
theorem finiteParticleBias_kernelScore_eq {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ) (η : Θ → Θ → ℝ)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧) (Q : Measure Θ) [IsProbabilityMeasure Q]
    (h_diag : ∀ θ : Θ, η θ θ = 0)
    (h_rep : ∀ Q' : Measure Θ, IsProbabilityMeasure Q' →
      empiricalScore S x (inducedPredictive P Q') =
        (∫ θ, empiricalScore S x (P θ) ∂Q') - ∫ θ, ∫ θ', η θ θ' ∂Q' ∂Q')
    (hS_meas : Measurable (fun θ : Θ ↦ empiricalScore S x (P θ)))
    (hη_meas : Measurable (Function.uncurry η))
    (hS_int : Integrable (fun θ : Θ ↦ empiricalScore S x (P θ)) Q)
    (hη_int : Integrable (Function.uncurry η) (Q.prod Q)) :
    finiteParticleBias P S m x Q = (m : ℝ)⁻¹ * ∫ θ, ∫ θ', η θ θ' ∂Q ∂Q := by
  let Qm := productPrior m Q; have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmp : ∀ j : Fin m, MeasurePreserving (Function.eval j) Qm Q := fun j ↦ by
    dsimp [Qm]; rw [productPrior_def]; exact measurePreserving_eval _ j
  have hemp : ∀ θ : Fin m → Θ, finiteParticleLoss P S x θ =
      (m : ℝ)⁻¹ * ∑ j : Fin m, empiricalScore S x (P (θ j)) -
        ((m : ℝ)⁻¹ ^ 2) * ∑ p : Fin m × Fin m, η (θ p.1) (θ p.2) := fun θ ↦ by
    let _ := isProbabilityMeasure_empiricalMeasure hm θ
    rw [finiteParticleLoss_def, h_rep (empiricalMeasure θ) inferInstance]
    have h1 := integral_empiricalMeasure_of_sm θ hS_meas.stronglyMeasurable
    have h2i : ∀ θ₁ : Θ, (∫ θ₂, η θ₁ θ₂ ∂empiricalMeasure θ) =
        (m : ℝ)⁻¹ * ∑ l : Fin m, η θ₁ (θ l) := fun θ₁ ↦ by
      simpa [smul_eq_mul] using integral_empiricalMeasure_of_sm θ
        (hη_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
    have h2m : Measurable (fun θ₁ : Θ ↦ (m : ℝ)⁻¹ * ∑ l : Fin m, η θ₁ (θ l)) :=
      (Finset.measurable_sum Finset.univ fun l _ ↦
        hη_meas.comp (measurable_id.prodMk measurable_const)).const_mul _
    have h2 := integral_empiricalMeasure_of_sm θ h2m.stronglyMeasurable
    simp_rw [h2i] at h2 ⊢; simp only [smul_eq_mul] at h1 h2
    rw [h1, h2, ← Finset.mul_sum, ← mul_assoc, ← sq, ← Finset.univ_product_univ, Finset.sum_product]
  have hiS : ∀ j : Fin m, Integrable (fun θ : Fin m → Θ ↦ empiricalScore S x (P (θ j))) Qm :=
    fun j ↦ (hmp j).integrable_comp_of_integrable hS_int
  have hiη : ∀ p : Fin m × Fin m, Integrable (fun θ : Fin m → Θ ↦ η (θ p.1) (θ p.2)) Qm :=
    fun ⟨j, l⟩ ↦ by
      by_cases hjl : j = l
      · subst hjl; simp only [h_diag]; exact integrable_zero _ _ _
      · exact (measurePreserving_pair_eval Q hjl).integrable_comp_of_integrable hη_int
  have heη : ∀ p : Fin m × Fin m, (∫ θ : Fin m → Θ, η (θ p.1) (θ p.2) ∂Qm) =
      if p.1 = p.2 then 0 else ∫ θ₁, ∫ θ₂, η θ₁ θ₂ ∂Q ∂Q := fun ⟨j, l⟩ ↦ by
    by_cases hjl : j = l
    · subst hjl; simp [h_diag]
    · rw [ite_eq_right hjl]; dsimp only [Qm]
      simpa only [Function.uncurry_apply_pair, integral_prod _ hη_int] using
        mp_integral_comp (measurePreserving_pair_eval Q hjl) hη_int
  have hloss : (∫ θ : Fin m → Θ, finiteParticleLoss P S x θ ∂Qm) =
      (∫ θ', empiricalScore S x (P θ') ∂Q) - (1 - (m : ℝ)⁻¹) * ∫ θ₁, ∫ θ₂, η θ₁ θ₂ ∂Q ∂Q := by
    simp_rw [hemp]
    rw [integral_sub ((integrable_finsetSum _ fun j _ ↦ hiS j).const_mul _)
      ((integrable_finsetSum _ fun p _ ↦ hiη p).const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦ hiS j,
      integral_finsetSum _ fun p _ ↦ hiη p]
    have hs1 : (m : ℝ)⁻¹ * ∑ j : Fin m, ∫ θ : Fin m → Θ, empiricalScore S x (P (θ j)) ∂Qm =
        ∫ θ', empiricalScore S x (P θ') ∂Q := by
      simp_rw [fun j ↦ mp_integral_comp (hmp j) hS_int]; simp [inv_mul_cancel_left₀ hm_ne]
    have hs2 : ((m : ℝ)⁻¹ ^ 2) * ∑ p : Fin m × Fin m, ∫ θ : Fin m → Θ, η (θ p.1) (θ p.2) ∂Qm =
        (1 - (m : ℝ)⁻¹) * ∫ θ₁, ∫ θ₂, η θ₁ θ₂ ∂Q ∂Q := by
      simp_rw [heη, Fintype.sum_prod_type]
      have hrow : ∀ j : Fin m, (∑ l : Fin m, if j = l then (0 : ℝ) else
          ∫ θ₁, ∫ θ₂, η θ₁ θ₂ ∂Q ∂Q) = ((m : ℝ) - 1) * ∫ θ₁, ∫ θ₂, η θ₁ θ₂ ∂Q ∂Q := fun j ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_left rfl, zero_add,
          Finset.sum_congr rfl fun l hl ↦ ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hl))]
        simp [Finset.card_erase_of_mem (Finset.mem_univ j), Nat.cast_sub hm, sub_mul]
      simp [hrow]; field_simp [hm_ne]
    rw [hs1, hs2]
  rw [finiteParticleBias_def, hloss, h_rep Q inferInstance]; ring
end GeneralUStatistic
section HilbertFeatureMap
variable {𝓧 : Type u} [MeasurableSpace 𝓧]
variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- Kernel mean embedding $\mu_\varphi(P') = \int_{\mathcal{X}} \varphi(x)\,\mathrm{d}P'(x)$. -/
noncomputable def kernelMeanEmbedding (φ : 𝓧 → 𝓗) (P' : Measure 𝓧) : 𝓗 := ∫ y, φ y ∂P'

/-- Unfolding definition of `kernelMeanEmbedding`. -/
theorem kernelMeanEmbedding_def (φ : 𝓧 → 𝓗) (P' : Measure 𝓧) :
    kernelMeanEmbedding φ P' = ∫ y, φ y ∂P' := by unfold kernelMeanEmbedding; rfl

/-- Boundedness of `kernelMeanEmbedding` under `‖φ y‖ ≤ B` and any probability measure `P'`. -/
theorem norm_kernelMeanEmbedding_le (φ : 𝓧 → 𝓗) {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B)
    (P' : Measure 𝓧) [IsProbabilityMeasure P'] : ‖kernelMeanEmbedding φ P'‖ ≤ B := by
  have ⟨y₀⟩ : Nonempty 𝓧 := by
    by_contra h; rw [not_nonempty_iff] at h
    simpa [Set.univ_eq_empty_iff.mpr h] using measure_univ (μ := P')
  rw [kernelMeanEmbedding_def]; refine (norm_integral_le_integral_norm φ).trans ?_
  by_cases hi : Integrable (fun y ↦ ‖φ y‖) P'
  · exact (integral_mono hi (integrable_const B) hφ_bdd).trans_eq (by simp)
  · rw [integral_undef hi]; exact (norm_nonneg (φ y₀)).trans (hφ_bdd y₀)
private lemma kernelMeanEmbedding_conv (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ}
    (hφ_bdd : ∀ y, ‖φ y‖ ≤ B) (P₁ P₂ : Measure 𝓧)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kernelMeanEmbedding φ (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) =
      a • kernelMeanEmbedding φ P₁ + b • kernelMeanEmbedding φ P₂ := by
  rw [kernelMeanEmbedding_def, kernelMeanEmbedding_def, kernelMeanEmbedding_def,
    integral_add_measure ((integrable_of_sm_bound hφ B hφ_bdd).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_of_sm_bound hφ B hφ_bdd).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
private lemma kernelMeanEmbedding_bind {Ω : Type*} [MeasurableSpace Ω] (K : Kernel Ω 𝓧)
    [IsMarkovKernel K] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B) :
    kernelMeanEmbedding φ (K ∘ₘ μ) = ∫ ω, kernelMeanEmbedding φ (K ω) ∂μ := by
  simpa only [kernelMeanEmbedding_def] using
    Measure.integral_bind K.aemeasurable (integrable_of_sm_bound hφ B hφ_bdd)

/-- The Hilbert-space RKHS kernel scoring rule
$S_\kappa(P', x) = \|\mu_\varphi(P')\|_{\mathcal{H}}^2 - 2\langle \mu_\varphi(P'), \varphi(x)
\rangle_{\mathcal{H}}$. -/
noncomputable def kernelScoringRule (φ : 𝓧 → 𝓗) (P' : Measure 𝓧) (x : 𝓧) : ℝ :=
  ‖kernelMeanEmbedding φ P'‖ ^ 2 - 2 * inner ℝ (kernelMeanEmbedding φ P') (φ x)

/-- Unfolding definition of `kernelScoringRule`. -/
theorem kernelScoringRule_def (φ : 𝓧 → 𝓗) (P' : Measure 𝓧) (x : 𝓧) : kernelScoringRule φ P' x =
    ‖kernelMeanEmbedding φ P'‖ ^ 2 - 2 * inner ℝ (kernelMeanEmbedding φ P') (φ x) := by
  unfold kernelScoringRule; rfl

/-- Uniform pointwise bound `|kernelScoringRule φ P' x| ≤ 3 * B ^ 2`. -/
theorem abs_kernelScoringRule_le (φ : 𝓧 → 𝓗) {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B)
    (P' : Measure 𝓧) [IsProbabilityMeasure P'] (x : 𝓧) :
    |kernelScoringRule φ P' x| ≤ 3 * B ^ 2 := by
  have hμ := norm_kernelMeanEmbedding_le φ hφ_bdd P'
  have hμ2 : ‖kernelMeanEmbedding φ P'‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμ 2
  have hin : |inner ℝ (kernelMeanEmbedding φ P') (φ x)| ≤ B ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hμ (hφ_bdd x) (norm_nonneg _)
      ((norm_nonneg (φ x)).trans (hφ_bdd x))).trans_eq (sq B).symm)
  have hsub : |‖kernelMeanEmbedding φ P'‖ ^ 2 - 2 * inner ℝ (kernelMeanEmbedding φ P') (φ x)| ≤
      ‖kernelMeanEmbedding φ P'‖ ^ 2 + 2 * |inner ℝ (kernelMeanEmbedding φ P') (φ x)| := by
    refine (abs_sub_le _ 0 _).trans_eq ?_
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _), abs_mul,
      abs_of_nonneg zero_le_two]
  rw [kernelScoringRule_def]; linarith
private lemma abs_empiricalScore_kernelScoringRule_le (φ : 𝓧 → 𝓗) {B : ℝ}
    (hφ_bdd : ∀ y, ‖φ y‖ ≤ B) (P' : Measure 𝓧) [IsProbabilityMeasure P'] {n : ℕ} (x : Fin n → 𝓧) :
    |empiricalScore (kernelScoringRule φ) x P'| ≤ 3 * B ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp only [empiricalScore_def, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      abs_zero]; positivity
  · rw [empiricalScore_def]; exact avg_const_bound_le (Nat.pos_of_ne_zero hn) x
      (abs_kernelScoringRule_le φ hφ_bdd P')
private lemma norm_sq_convex_combination {u v : 𝓗} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have ha2 : a - a ^ 2 = a * b := by nlinarith
  have hb2 : b - b ^ 2 = a * b := by nlinarith
  have hexp : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    linear_combination ‖u‖ ^ 2 * ha2 + ‖v‖ ^ 2 * hb2
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖u - v‖)]
section CompleteHilbert
variable [CompleteSpace 𝓗]
private lemma expectedScore_kernelScoringRule_eq (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ}
    (hφ_bdd : ∀ y, ‖φ y‖ ≤ B) (P' P₀ : Measure 𝓧) [IsProbabilityMeasure P₀] :
    expectedScore (kernelScoringRule φ) P' P₀ = ‖kernelMeanEmbedding φ P'‖ ^ 2 -
        2 * inner ℝ (kernelMeanEmbedding φ P') (kernelMeanEmbedding φ P₀) := by
  have hφ_int := integrable_of_sm_bound (μ := P₀) hφ B hφ_bdd
  let L := innerSL ℝ (kernelMeanEmbedding φ P')
  have hin : Integrable (fun y ↦ 2 * inner ℝ (kernelMeanEmbedding φ P') (φ y)) P₀ :=
    (L.integrable_comp hφ_int).const_mul 2
  rw [expectedScore_def]; simp_rw [kernelScoringRule_def]
  rw [integral_sub (integrable_const _) hin, integral_const, integral_const_mul,
    show (fun y ↦ inner ℝ (kernelMeanEmbedding φ P') (φ y)) = fun y ↦ L (φ y) from rfl,
    L.integral_comp_comm hφ_int, ← kernelMeanEmbedding_def]; simp [L, Measure.real]

/-- Exact squared-MMD identity for the kernel score divergence:
$d_{\mathcal{S}_\kappa}(P', P_0) = \|\mu_\varphi(P') - \mu_\varphi(P_0)\|_{\mathcal{H}}^2$. -/
theorem scoreDivergence_kernelScoringRule_eq (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ}
    (hφ_bdd : ∀ y, ‖φ y‖ ≤ B) (P' P₀ : Measure 𝓧) [IsProbabilityMeasure P₀] :
    scoreDivergence (kernelScoringRule φ) P' P₀ =
      ‖kernelMeanEmbedding φ P' - kernelMeanEmbedding φ P₀‖ ^ 2 := by
  rw [scoreDivergence_def, expectedScore_kernelScoringRule_eq φ hφ hφ_bdd P' P₀,
    expectedScore_kernelScoringRule_eq φ hφ hφ_bdd P₀ P₀, norm_sub_sq_real,
    real_inner_self_eq_norm_sq]; ring

/-- Every bounded measurable Hilbert-space kernel scoring rule is proper at $P_0$. -/
theorem isProperScoringRule_kernelScoringRule (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ}
    (hφ_bdd : ∀ y, ‖φ y‖ ≤ B) (P₀ : Measure 𝓧) [IsProbabilityMeasure P₀] :
    IsProperScoringRule (kernelScoringRule φ) P₀ := by
  rw [isProperScoringRule_def]
  intro P' _; rw [scoreDivergence_kernelScoringRule_eq φ hφ hφ_bdd P' P₀]; exact sq_nonneg _

/-- Every bounded measurable Hilbert-space kernel scoring rule satisfies `IsConvexScoringRule`. -/
theorem isConvexScoringRule_kernelScoringRule (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ)
    {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B) : IsConvexScoringRule (kernelScoringRule φ) where
  score_convex x P₁ P₂ _ _ a b ha hb hab := by
    rw [kernelScoringRule_def, kernelScoringRule_def, kernelScoringRule_def,
      kernelMeanEmbedding_conv φ hφ hφ_bdd P₁ P₂ ha hb, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    linarith [norm_sq_convex_combination (u := kernelMeanEmbedding φ P₁)
      (v := kernelMeanEmbedding φ P₂) ha hb hab]
  score_kernel_jensen {Ω} _ K _ μ _ x _ := by
    let f : Ω → 𝓗 := fun ω ↦ kernelMeanEmbedding φ (K ω)
    have hfm : StronglyMeasurable f := hφ.integral_kernel
    have hfb : ∀ ω : Ω, ‖f ω‖ ≤ B := fun ω ↦ norm_kernelMeanEmbedding_le φ hφ_bdd (K ω)
    have hfi := integrable_of_sm_bound (μ := μ) hfm B hfb
    have hfsq := integrable_norm_sq_of_bound (μ := μ) hfm hfb; let fbar : 𝓗 := ∫ ω, f ω ∂μ
    have hin : Integrable (fun ω ↦ 2 * inner ℝ (f ω) fbar) μ :=
      (integrable_inner_const hfi fbar).const_mul 2
    have hvar : 0 ≤ (∫ ω, ‖f ω‖ ^ 2 ∂μ) - ‖fbar‖ ^ 2 := by
      have hid : 0 ≤ ∫ ω, ‖f ω - fbar‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      simp_rw [norm_sub_sq_real (f _) fbar] at hid
      have hsub : Integrable (fun ω ↦ ‖f ω‖ ^ 2 - 2 * inner ℝ (f ω) fbar) μ := hfsq.sub hin
      rw [integral_add hsub (integrable_const _), integral_sub hfsq hin, integral_const,
        integral_const_mul, integral_inner_const_left hfi fbar, real_inner_self_eq_norm_sq] at hid
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hid
      linarith
    rw [kernelScoringRule_def, kernelMeanEmbedding_bind K μ φ hφ hφ_bdd]
    simp_rw [kernelScoringRule_def]
    rw [integral_sub hfsq ((integrable_inner_const hfi (φ x)).const_mul 2),
      integral_const_mul, integral_inner_const_left hfi (φ x)]
    change ‖fbar‖ ^ 2 - 2 * inner ℝ fbar (φ x) ≤ (∫ ω, ‖f ω‖ ^ 2 ∂μ) - 2 * inner ℝ fbar (φ x)
    linarith
  div_jointly_convex P₁ P₂ P₀₁ P₀₂ _ _ _ _ a b ha hb hab := by
    let _ : IsProbabilityMeasure (ENNReal.ofReal a • P₀₁ + ENNReal.ofReal b • P₀₂) :=
      ⟨by simp [← ENNReal.ofReal_add ha hb, hab]⟩
    rw [scoreDivergence_kernelScoringRule_eq φ hφ hφ_bdd,
      scoreDivergence_kernelScoringRule_eq φ hφ hφ_bdd,
      scoreDivergence_kernelScoringRule_eq φ hφ hφ_bdd,
      kernelMeanEmbedding_conv φ hφ hφ_bdd P₁ P₂ ha hb,
      kernelMeanEmbedding_conv φ hφ hφ_bdd P₀₁ P₀₂ ha hb,
      show (a • kernelMeanEmbedding φ P₁ + b • kernelMeanEmbedding φ P₂) -
          (a • kernelMeanEmbedding φ P₀₁ + b • kernelMeanEmbedding φ P₀₂) =
        a • (kernelMeanEmbedding φ P₁ - kernelMeanEmbedding φ P₀₁) +
          b • (kernelMeanEmbedding φ P₂ - kernelMeanEmbedding φ P₀₂) by module]
    exact norm_sq_convex_combination ha hb hab
end CompleteHilbert

/-- The kernel interaction term
$\eta(\theta, \theta') = \frac{1}{2} \|\mu_\varphi(P_\theta) - \mu_\varphi(P_{\theta'})\|^2$. -/
noncomputable def kernelInteraction {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧)
    (φ : 𝓧 → 𝓗) (θ θ' : Θ) : ℝ :=
  (1 / 2 : ℝ) * ‖kernelMeanEmbedding φ (P θ) - kernelMeanEmbedding φ (P θ')‖ ^ 2

/-- Unfolding definition of `kernelInteraction`. -/
theorem kernelInteraction_def {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧) (φ : 𝓧 → 𝓗)
    (θ θ' : Θ) : kernelInteraction P φ θ θ' =
      (1 / 2 : ℝ) * ‖kernelMeanEmbedding φ (P θ) - kernelMeanEmbedding φ (P θ')‖ ^ 2 := by
  unfold kernelInteraction; rfl

/-- Nonnegativity of `kernelInteraction`. -/
theorem kernelInteraction_nonneg {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧) (φ : 𝓧 → 𝓗)
    (θ θ' : Θ) : 0 ≤ kernelInteraction P φ θ θ' := by rw [kernelInteraction_def]; positivity

/-- Vanishing on the diagonal: `kernelInteraction P φ θ θ = 0`. -/
@[simp]
theorem kernelInteraction_self {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧) (φ : 𝓧 → 𝓗)
    (θ : Θ) : kernelInteraction P φ θ θ = 0 := by simp [kernelInteraction_def]

/-- Uniform upper bound `kernelInteraction P φ θ θ' ≤ 2 * B ^ 2`. -/
theorem kernelInteraction_le {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    (φ : 𝓧 → 𝓗) {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B) (θ θ' : Θ) :
    kernelInteraction P φ θ θ' ≤ 2 * B ^ 2 := by
  have h1 := norm_kernelMeanEmbedding_le φ hφ_bdd (P θ)
  have h2 := norm_kernelMeanEmbedding_le φ hφ_bdd (P θ')
  have hsq : ‖kernelMeanEmbedding φ (P θ) - kernelMeanEmbedding φ (P θ')‖ ^ 2 ≤ (2 * B) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
  rw [kernelInteraction_def]; linarith

/-- Joint measurability of `kernelInteraction P φ`. -/
theorem measurable_kernelInteraction {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧)
    (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) :
    Measurable (Function.uncurry (kernelInteraction P φ)) := by
  have hμ : StronglyMeasurable (fun θ : Θ ↦ kernelMeanEmbedding φ (P θ)) := by
    simpa only [kernelMeanEmbedding_def] using hφ.integral_kernel
  have hdiff : StronglyMeasurable
      (fun p : Θ × Θ ↦ kernelMeanEmbedding φ (P p.1) - kernelMeanEmbedding φ (P p.2)) :=
    hμ.comp_fst.sub hμ.comp_snd
  simpa only [Function.uncurry_def, kernelInteraction_def] using
    (hdiff.norm.measurable.pow_const 2).const_mul (1 / 2 : ℝ)
private lemma integrable_kernelInteraction {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧)
    [IsMarkovKernel P] (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B)
    (Q : Measure Θ) [IsProbabilityMeasure Q] :
    Integrable (Function.uncurry (kernelInteraction P φ)) (Q.prod Q) :=
  integrable_of_sm_bound (measurable_kernelInteraction P φ hφ).stronglyMeasurable (2 * B ^ 2)
    fun p ↦ by
      rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (kernelInteraction_nonneg P φ p.1 p.2)]
      exact kernelInteraction_le P φ hφ_bdd p.1 p.2
section CompleteHilbertBias
variable [CompleteSpace 𝓗]

/-- Predictive interaction representation. -/
theorem empiricalScore_inducedPredictive_kernelScoringRule_eq
    {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B)
    {n : ℕ} (hn : 0 < n) (x : Fin n → 𝓧) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    empiricalScore (kernelScoringRule φ) x (inducedPredictive P Q) =
      (∫ θ, empiricalScore (kernelScoringRule φ) x (P θ) ∂Q) -
        ∫ θ, ∫ θ', kernelInteraction P φ θ θ' ∂Q ∂Q := by
  let f : Θ → 𝓗 := fun θ ↦ kernelMeanEmbedding φ (P θ)
  have hfm : StronglyMeasurable f := by
    simpa only [f, kernelMeanEmbedding_def] using hφ.integral_kernel
  have hfi := integrable_of_sm_bound (μ := Q) hfm B
    fun θ ↦ norm_kernelMeanEmbedding_le φ hφ_bdd (P θ)
  have hfsq := integrable_norm_sq_of_bound (μ := Q) hfm
    fun θ ↦ norm_kernelMeanEmbedding_le φ hφ_bdd (P θ)
  let xbar : 𝓗 := (n : ℝ)⁻¹ • ∑ i : Fin n, φ (x i)
  have hemp : ∀ P' : Measure 𝓧, empiricalScore (kernelScoringRule φ) x P' =
      ‖kernelMeanEmbedding φ P'‖ ^ 2 - 2 * inner ℝ (kernelMeanEmbedding φ P') xbar := fun P' ↦ by
    rw [empiricalScore_def]; simp_rw [kernelScoringRule_def]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
    congr 1; dsimp [xbar]; rw [real_inner_smul_right, inner_sum, ← Finset.mul_sum]; ring
  have hη : (∫ θ, ∫ θ', kernelInteraction P φ θ θ' ∂Q ∂Q) =
      (∫ θ, ‖f θ‖ ^ 2 ∂Q) - ‖∫ θ, f θ ∂Q‖ ^ 2 := by
    have hslice : ∀ θ : Θ, (∫ θ', kernelInteraction P φ θ θ' ∂Q) =
        (1 / 2 : ℝ) * ‖f θ‖ ^ 2 - inner ℝ (f θ) (∫ θ', f θ' ∂Q) +
          (1 / 2 : ℝ) * ∫ θ', ‖f θ'‖ ^ 2 ∂Q := fun θ ↦ by
      simp_rw [show ∀ θ', kernelInteraction P φ θ θ' =
          (1 / 2 : ℝ) * ‖f θ‖ ^ 2 - inner ℝ (f θ) (f θ') + (1 / 2 : ℝ) * ‖f θ'‖ ^ 2 from
        fun θ' ↦ by rw [kernelInteraction_def, norm_sub_sq_real]; dsimp [f]; ring]
      let L := innerSL ℝ (f θ)
      have hin : Integrable (fun θ' : Θ ↦ inner ℝ (f θ) (f θ')) Q := L.integrable_comp hfi
      have hsub : Integrable (fun θ' : Θ ↦ (1 / 2 : ℝ) * ‖f θ‖ ^ 2 - inner ℝ (f θ) (f θ')) Q :=
        (integrable_const _).sub hin
      rw [integral_add hsub (hfsq.const_mul (1 / 2 : ℝ)), integral_sub (integrable_const _) hin,
        integral_const, integral_const_mul,
        show (fun θ' : Θ ↦ inner ℝ (f θ) (f θ')) = fun θ' ↦ L (f θ') from rfl,
        L.integral_comp_comm hfi]; simp [L, Measure.real]
    simp_rw [hslice]; have hfb_int := integrable_inner_const hfi (∫ θ', f θ' ∂Q)
    have hsub2 : Integrable (fun θ : Θ ↦
        (1 / 2 : ℝ) * ‖f θ‖ ^ 2 - inner ℝ (f θ) (∫ θ', f θ' ∂Q)) Q :=
      (hfsq.const_mul (1 / 2 : ℝ)).sub hfb_int
    rw [integral_add hsub2 (integrable_const _), integral_sub (hfsq.const_mul (1 / 2 : ℝ)) hfb_int,
      integral_const_mul, integral_const, integral_inner_const_left hfi, real_inner_self_eq_norm_sq]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]; ring
  have hfirst : (∫ θ, empiricalScore (kernelScoringRule φ) x (P θ) ∂Q) =
      (∫ θ, ‖f θ‖ ^ 2 ∂Q) - 2 * inner ℝ (∫ θ, f θ ∂Q) xbar := by
    simp_rw [hemp (P _)]
    rw [integral_sub hfsq ((integrable_inner_const hfi xbar).const_mul 2),
      integral_const_mul, integral_inner_const_left hfi xbar]
  rw [hemp (inducedPredictive P Q), inducedPredictive_def,
    kernelMeanEmbedding_bind P Q φ hφ hφ_bdd, hfirst, hη]; ring

/-- **Exact finite-particle bias for kernel scoring rules**. -/
theorem finiteParticleBias_kernelScoringRule_eq
    {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (x : Fin n → 𝓧) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    finiteParticleBias P (kernelScoringRule φ) m x Q =
      (m : ℝ)⁻¹ * ∫ θ, ∫ θ', kernelInteraction P φ θ θ' ∂Q ∂Q := by
  have hμ : StronglyMeasurable (fun θ : Θ ↦ kernelMeanEmbedding φ (P θ)) := by
    simpa only [kernelMeanEmbedding_def] using hφ.integral_kernel
  have hSm : Measurable (fun θ : Θ ↦ empiricalScore (kernelScoringRule φ) x (P θ)) := by
    simp_rw [empiricalScore_def, kernelScoringRule_def]
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hμ.norm.pow 2).sub ((hμ.inner stronglyMeasurable_const).const_mul 2)).measurable).const_mul
        _
  have hSi : Integrable (fun θ : Θ ↦ empiricalScore (kernelScoringRule φ) x (P θ)) Q :=
    integrable_of_sm_bound hSm.stronglyMeasurable (3 * B ^ 2) fun θ ↦ by
      simpa only [Real.norm_eq_abs] using abs_empiricalScore_kernelScoringRule_le φ hφ_bdd (P θ) x
  exact finiteParticleBias_kernelScore_eq P (kernelScoringRule φ) (kernelInteraction P φ) hm x Q
    (kernelInteraction_self P φ)
    (fun Q' _ ↦ empiricalScore_inducedPredictive_kernelScoringRule_eq P φ hφ hφ_bdd hn x Q')
    hSm (measurable_kernelInteraction P φ hφ) hSi (integrable_kernelInteraction P φ hφ hφ_bdd Q)

/-- Boundedness of the kernel-score finite-particle bias for all $n \ge 0$ and $m \ge 1$. -/
theorem finiteParticleBias_kernelScoringRule_le
    {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B)
    {n m : ℕ} (hm : 0 < m) (x : Fin n → 𝓧) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    finiteParticleBias P (kernelScoringRule φ) m x Q ≤ 2 * B ^ 2 / (m : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    rw [show finiteParticleBias P (kernelScoringRule φ) m x Q = 0 by
      simp [finiteParticleBias_def, finiteParticleLoss_def, empiricalScore_def]]; positivity
  · rw [finiteParticleBias_kernelScoringRule_eq P φ hφ hφ_bdd (Nat.pos_of_ne_zero hn) hm x Q]
    have hηi := integrable_kernelInteraction P φ hφ hφ_bdd Q
    have hle : (∫ θ, ∫ θ', kernelInteraction P φ θ θ' ∂Q ∂Q) ≤ 2 * B ^ 2 := by
      change (∫ θ, ∫ θ', Function.uncurry (kernelInteraction P φ) (θ, θ') ∂Q ∂Q) ≤ 2 * B ^ 2
      rw [← integral_prod _ hηi]; exact (integral_mono hηi (integrable_const _)
        fun p ↦ kernelInteraction_le P φ hφ_bdd p.1 p.2).trans_eq (by simp [Measure.real])
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

/-- Every bounded measurable Hilbert-space kernel scoring rule satisfies
`HasVanishingParticleBias` with $C = 1$. -/
theorem hasVanishingParticleBias_kernelScoringRule
    {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B) :
    HasVanishingParticleBias P (kernelScoringRule φ)
      (fun _ _ Q ↦ (∫ θ, ∫ θ', kernelInteraction P φ θ θ' ∂Q ∂Q) + 1) 1 := by
  rw [hasVanishingParticleBias_def]; refine ⟨zero_lt_one, fun n m hm x Q _ ↦ ?_⟩
  have hη : 0 ≤ ∫ θ, ∫ θ', kernelInteraction P φ θ θ' ∂Q ∂Q :=
    integral_nonneg fun θ ↦ integral_nonneg fun θ' ↦ kernelInteraction_nonneg P φ θ θ'
  refine ⟨by linarith, ?_⟩
  by_cases hn : n = 0
  · subst hn
    rw [show finiteParticleBias P (kernelScoringRule φ) m x Q = 0 by
      simp [finiteParticleBias_def, finiteParticleLoss_def, empiricalScore_def]]; positivity
  · rw [finiteParticleBias_kernelScoringRule_eq P φ hφ hφ_bdd (Nat.pos_of_ne_zero hn) hm x Q,
      one_mul, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg m)

/-- Joint measurability of
`(θ, y) ↦ kernelScoringRule φ (inducedPredictive P (empiricalMeasure θ)) y`. -/
theorem measurable_kernelScoringRule_empiricalMeasure
    {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B) (m : ℕ) :
    Measurable (Function.uncurry fun (θ : Fin m → Θ) (y : 𝓧) ↦
      kernelScoringRule φ (inducedPredictive P (empiricalMeasure θ)) y) := by
  by_cases hm : m = 0
  · subst hm
    rw [show (Function.uncurry fun (θ : Fin 0 → Θ) (y : 𝓧) ↦
        kernelScoringRule φ (inducedPredictive P (empiricalMeasure θ)) y) = fun _ ↦ 0 from by
      ext ⟨θ, y⟩; simp [kernelScoringRule_def, kernelMeanEmbedding_def, inducedPredictive_def,
        empiricalMeasure_def]]
    exact measurable_const
  · have hμ : StronglyMeasurable (fun θ' : Θ ↦ kernelMeanEmbedding φ (P θ')) := by
      simpa only [kernelMeanEmbedding_def] using hφ.integral_kernel
    have hemb : ∀ θ : Fin m → Θ, kernelMeanEmbedding φ (inducedPredictive P (empiricalMeasure θ)) =
        (m : ℝ)⁻¹ • ∑ j : Fin m, kernelMeanEmbedding φ (P (θ j)) := fun θ ↦ by
      let _ := isProbabilityMeasure_empiricalMeasure (Nat.pos_of_ne_zero hm) θ
      rw [inducedPredictive_def, kernelMeanEmbedding_bind P (empiricalMeasure θ) φ hφ hφ_bdd]
      exact integral_empiricalMeasure_of_sm θ hμ
    have hem : StronglyMeasurable
        (fun θ : Fin m → Θ ↦ kernelMeanEmbedding φ (inducedPredictive P (empiricalMeasure θ))) := by
      simp_rw [hemb]; exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        hμ.comp_measurable (measurable_pi_apply j)).const_smul (m : ℝ)⁻¹
    have hsub : Measurable (fun p : (Fin m → Θ) × 𝓧 ↦
        ‖kernelMeanEmbedding φ (inducedPredictive P (empiricalMeasure p.1))‖ ^ 2 -
          2 * inner ℝ (kernelMeanEmbedding φ (inducedPredictive P (empiricalMeasure p.1)))
            (φ p.2)) :=
      (hem.comp_fst.norm.measurable.pow_const 2).sub
        ((hem.comp_fst.inner hφ.comp_snd).measurable.const_mul 2)
    simpa only [Function.uncurry_def, kernelScoringRule_def] using hsub

/-- Measurability of `x ↦ scoreDivergence (kernelScoringRule φ) (inducedPredictive P ...) P₀`. -/
theorem measurable_scoreDivergence_particleProPosterior_kernelScoringRule
    {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ 𝓧) [IsMarkovKernel P]
    (φ : 𝓧 → 𝓗) (hφ : StronglyMeasurable φ) {B : ℝ} (hφ_bdd : ∀ y, ‖φ y‖ ≤ B)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (P₀ : Measure 𝓧) [IsProbabilityMeasure P₀]
    {lam : ℝ} (hlam : 0 < lam) {n m : ℕ} (hm : 0 < m) :
    Measurable (fun x : Fin n → 𝓧 ↦ scoreDivergence (kernelScoringRule φ)
      (inducedPredictive P (particleProPosterior P (kernelScoringRule φ) π₀ lam m x)) P₀) := by
  let μ₀ := productPrior m π₀; let f : Θ → 𝓗 := fun θ ↦ kernelMeanEmbedding φ (P θ)
  have hfm : StronglyMeasurable f := by
    simpa only [f, kernelMeanEmbedding_def] using hφ.integral_kernel
  have hfb : ∀ θ : Θ, ‖f θ‖ ≤ B := fun θ ↦ norm_kernelMeanEmbedding_le φ hφ_bdd (P θ)
  have hSj := measurable_kernelScoringRule_empiricalMeasure P φ hφ hφ_bdd m
  have hΦm : Measurable (fun p : (Fin n → 𝓧) × (Fin m → Θ) ↦
      (m : ℝ) * lam * finiteParticleLoss P (kernelScoringRule φ) p.1 p.2) := by
    simp_rw [finiteParticleLoss_def, empiricalScore_def]
    exact ((Finset.measurable_sum Finset.univ fun i _ ↦
      hSj.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).const_mul
        _).const_mul _
  have hemb : ∀ x : Fin n → 𝓧, kernelMeanEmbedding φ
        (inducedPredictive P (particleProPosterior P (kernelScoringRule φ) π₀ lam m x)) =
        (∫ θ : Fin m → Θ, Real.exp (-((m : ℝ) * lam *
            finiteParticleLoss P (kernelScoringRule φ) x θ)) ∂μ₀)⁻¹ •
          ((m : ℝ)⁻¹ • ∑ j : Fin m, ∫ θ : Fin m → Θ, Real.exp (-((m : ℝ) * lam *
            finiteParticleLoss P (kernelScoringRule φ) x θ)) • f (θ j) ∂μ₀) := fun x ↦ by
    let Φ : (Fin m → Θ) → ℝ :=
      fun θ ↦ (m : ℝ) * lam * finiteParticleLoss P (kernelScoringRule φ) x θ
    let Qnm := particleProGibbs (m := m) P (kernelScoringRule φ) π₀ lam x
    let _ : IsProbabilityMeasure Qnm := by
      dsimp only [Qnm]; rw [particleProGibbs_def]
      exact isProbabilityMeasure_gibbsPosterior_of_bddBelow
        (hΦm.comp (measurable_const.prodMk measurable_id)).aemeasurable
        ⟨(m : ℝ) * lam * (-(3 * B ^ 2)), Filter.Eventually.of_forall fun θ ↦
          mul_le_mul_of_nonneg_left (by
            let _ := isProbabilityMeasure_empiricalMeasure hm θ; rw [finiteParticleLoss_def]
            exact (abs_le.mp (abs_empiricalScore_kernelScoringRule_le φ hφ_bdd _ x)).1)
            (mul_pos (Nat.cast_pos.mpr hm) hlam).le⟩
    let _ : IsProbabilityMeasure (particleProPosterior P (kernelScoringRule φ) π₀ lam m x) := by
      rw [particleProPosterior_def]; exact isProbabilityMeasure_meanParticleMarginal hm Qnm
    rw [inducedPredictive_def, kernelMeanEmbedding_bind P _ φ hφ hφ_bdd, particleProPosterior_def]
    have hsm : (∫ θ, f θ ∂meanParticleMarginal Qnm) =
        (m : ℝ)⁻¹ • ∑ j : Fin m, ∫ θ, f θ ∂particleMarginal Qnm j := by
      rw [meanParticleMarginal_def, Finset.smul_sum, integral_finsetSum_measure fun j _ ↦
        (integrable_of_sm_bound hfm B hfb).smul_measure (by simp [hm.ne'])]
      simp_rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.smul_sum]
    have hmeq : ∀ j : Fin m, (∫ θ, f θ ∂particleMarginal Qnm j) =
        (∫ θ : Fin m → Θ, Real.exp (-Φ θ) ∂μ₀)⁻¹ •
          ∫ θ : Fin m → Θ, Real.exp (-Φ θ) • f (θ j) ∂μ₀ := fun j ↦ by
      rw [particleMarginal_def, integral_map (measurable_pi_apply j).aemeasurable
        hfm.aestronglyMeasurable]
      change (∫ θ : Fin m → Θ, f (θ j) ∂Qnm) = _
      rw [show Qnm = μ₀.tilted fun θ ↦ -Φ θ from by
        dsimp [Qnm, Φ]; rw [particleProGibbs_def, gibbsPosterior_eq_tilted], integral_tilted,
        show (fun θ : Fin m → Θ ↦ (Real.exp (-Φ θ) / ∫ θ', Real.exp (-Φ θ') ∂μ₀) • f (θ j)) =
          fun θ ↦ (∫ θ', Real.exp (-Φ θ') ∂μ₀)⁻¹ • (Real.exp (-Φ θ) • f (θ j)) from
          funext fun θ ↦ by rw [div_eq_inv_mul, smul_smul], integral_smul]
    rw [hsm]; simp_rw [hmeq]; rw [← Finset.smul_sum, smul_comm]
  have hexp : StronglyMeasurable (fun p : (Fin m → Θ) × (Fin n → 𝓧) ↦
      Real.exp (-((m : ℝ) * lam * finiteParticleLoss P (kernelScoringRule φ) p.2 p.1))) :=
    (Real.continuous_exp.measurable.comp (hΦm.comp measurable_swap).neg).stronglyMeasurable
  have hem : StronglyMeasurable (fun x : Fin n → 𝓧 ↦ kernelMeanEmbedding φ
      (inducedPredictive P (particleProPosterior P (kernelScoringRule φ) π₀ lam m x))) := by
    simp_rw [hemb]
    exact hexp.integral_prod_left'.inv₀.smul ((Finset.stronglyMeasurable_fun_sum Finset.univ
      fun j _ ↦ (hexp.smul (hfm.comp_measurable
        ((measurable_pi_apply j).comp measurable_fst))).integral_prod_left').const_smul (m : ℝ)⁻¹)
  simp_rw [scoreDivergence_kernelScoringRule_eq φ hφ hφ_bdd _ P₀]
  exact (hem.sub stronglyMeasurable_const).norm.measurable.pow_const 2
end CompleteHilbertBias
end HilbertFeatureMap
end KernelScoringRules
section ContinuousWitness
private lemma csSup_mul_nonneg {T : Set ℝ} (hT_ne : T.Nonempty) (hT_bdd : BddAbove T)
    {a : ℝ} (ha : 0 ≤ a) : sSup {d : ℝ | ∃ c ∈ T, d = c * a} = sSup T * a := by
  let S := {d : ℝ | ∃ c ∈ T, d = c * a}; have hSb : BddAbove S := ⟨sSup T * a, fun _ ⟨c, hc, hd⟩ ↦
    hd ▸ mul_le_mul_of_nonneg_right (le_csSup hT_bdd hc) ha⟩
  rcases eq_or_lt_of_le ha with rfl | hap
  · have h0 : S = {0} := Set.ext fun d ↦ by
      simp only [S, mem_ofPred_eq, mem_singleton_iff, mul_zero]
      exact ⟨fun ⟨_, _, hd⟩ ↦ hd, fun hd ↦ ⟨hT_ne.some, hT_ne.some_mem, hd⟩⟩
    rw [show {d : ℝ | ∃ c ∈ T, d = c * 0} = S from rfl, h0, csSup_singleton, mul_zero]
  · refine le_antisymm (csSup_le ⟨hT_ne.some * a, hT_ne.some, hT_ne.some_mem, rfl⟩ fun _ ⟨c, hc,
        hd⟩ ↦ hd ▸ mul_le_mul_of_nonneg_right (le_csSup hT_bdd hc) hap.le) ?_
    rw [← le_div_iff₀ hap]
    exact csSup_le hT_ne fun c hc ↦ (le_div_iff₀ hap).mpr (le_csSup hSb ⟨c, hc, rfl⟩)
private lemma real_kernelScoringRule_emp_sub_exp {n : ℕ} (hn : 0 < n) (φ : ℝ → ℝ)
    (hφ_sm : StronglyMeasurable φ) (hφ_bdd : ∀ y, ‖φ y‖ ≤ 1)
    (P' P₀ : Measure ℝ) [IsProbabilityMeasure P₀] (x : Fin n → ℝ) :
    empiricalScore (kernelScoringRule φ) x P' - expectedScore (kernelScoringRule φ) P' P₀ =
      -2 * (kernelMeanEmbedding φ P' *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (φ (x i) - kernelMeanEmbedding φ P₀))) := by
  have hm0 : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hn.ne')
  rw [expectedScore_kernelScoringRule_eq φ hφ_sm hφ_bdd P' P₀, empiricalScore_def,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [kernelScoringRule_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, hm0, one_mul, RCLike.inner_apply,
    conj_trivial]
  simp_rw [show ∀ i : Fin n, 2 * (φ (x i) * kernelMeanEmbedding φ P') =
    (2 * kernelMeanEmbedding φ P') * φ (x i) from fun i ↦ by ring, ← Finset.mul_sum]
  rw [show -2 * kernelMeanEmbedding φ P' * (n : ℝ)⁻¹ * (n : ℝ) = -2 * kernelMeanEmbedding φ P' *
      ((n : ℝ)⁻¹ * (n : ℝ)) from by ring, hm0, mul_one]; ring
private lemma inv_sqrt_le_two_rpow_neg_half {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hs0 := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hs1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsn : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hsq := Real.sqrt_le_sqrt (show (n : ℝ) + 1 ≤ 4 * (n : ℝ) by linarith)
    rwa [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsq
  have hreq : (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity), one_div]
  rw [hreq, one_div, inv_le_iff_one_le_mul₀ hs0]
  calc (1 : ℝ) = Real.sqrt ((n : ℝ) + 1) * (Real.sqrt ((n : ℝ) + 1))⁻¹ :=
        (mul_inv_cancel₀ hs1.ne').symm
    _ ≤ (2 * Real.sqrt (n : ℝ)) * (Real.sqrt ((n : ℝ) + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hsn (by positivity)
    _ = 2 * (Real.sqrt ((n : ℝ) + 1))⁻¹ * Real.sqrt (n : ℝ) := by ring

/-- **Continuous-domain joint non-vacuity witness** on $\Theta = \mathbb{R}$, $\mathcal{X} =
\mathbb{R}$: Gaussian location $P_\theta = \mathcal{N}(\theta, 1)$, prior $\Pi = \mathcal{N}(0,
1)$, target $P_0 = P_{Q^\star}$, and feature map $\varphi(y) = (1 + y^2)^{-1}$ jointly inhabit
all hypotheses of `expected_scoreDivergence_particleProPosterior_le` with $r_n = (n + 1)^{-1/2}$. -/
theorem exists_predictive_concentration_witness :
    ∃ (P : Kernel ℝ ℝ) (_ : IsMarkovKernel P) (φ : ℝ → ℝ) (π₀ P₀ Q_star : Measure ℝ)
      (_ : IsProbabilityMeasure π₀) (_ : IsProbabilityMeasure P₀)
      (M : ∀ n : ℕ, (Fin n → ℝ) → Measure ℝ → ℝ) (r : ℕ → ℝ) (C_bias C_M C_ent : ℝ),
      P (0 : ℝ) ≠ P (1 : ℝ) ∧ φ 0 ≠ φ 1 ∧ IsProperScoringRule (kernelScoringRule φ) P₀ ∧
      IsConvexScoringRule (kernelScoringRule φ) ∧
      HasVanishingParticleBias P (kernelScoringRule φ) M C_bias ∧
      HasUniformScoreConcentration P (kernelScoringRule φ) π₀ P₀ r C_ent ∧
      HasOptimalPredictivePriorKL P (kernelScoringRule φ) π₀ P₀ M Q_star C_M ∧
      ∀ {lam : ℝ}, 0 < lam → ∀ {n m : ℕ}, 0 < n → 0 < m →
        Measurable (Function.uncurry fun (θ : Fin m → ℝ) (y : ℝ) ↦
          kernelScoringRule φ (inducedPredictive P (empiricalMeasure θ)) y) ∧
        (∀ x : Fin n → ℝ, ∃ B : ℝ, ∀ᵐ θ ∂productPrior m π₀,
          B ≤ finiteParticleLoss P (kernelScoringRule φ) x θ) ∧
        (∀ x : Fin n → ℝ, ∀ i : Fin n, Integrable (fun θ : Fin m → ℝ ↦
          kernelScoringRule φ (inducedPredictive P (empiricalMeasure θ)) (x i))
          (particleProGibbs (m := m) P (kernelScoringRule φ) π₀ lam x)) ∧
        (∀ y : ℝ, Integrable (fun θ : Fin m → ℝ ↦
          kernelScoringRule φ (inducedPredictive P (empiricalMeasure θ)) y)
          (productPrior m Q_star)) ∧
        Integrable (kernelScoringRule φ (inducedPredictive P Q_star)) P₀ ∧
        AEStronglyMeasurable (fun x : Fin n → ℝ ↦ scoreDivergence (kernelScoringRule φ)
          (inducedPredictive P (particleProPosterior P (kernelScoringRule φ) π₀ lam m x)) P₀)
          (Measure.pi fun _ : Fin n ↦ P₀) := by
  let P : Kernel ℝ ℝ :=
    ⟨fun θ ↦ gaussianReal θ 1, measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)⟩
  let hP : IsMarkovKernel P := ⟨fun θ ↦ instIsProbabilityMeasureGaussianReal θ 1⟩
  let φ : ℝ → ℝ := fun y ↦ (1 + y ^ 2)⁻¹
  let π₀ : Measure ℝ := gaussianReal 0 1; let Q_star : Measure ℝ := gaussianReal 0 1
  let P₀ : Measure ℝ := inducedPredictive P Q_star
  let hπ₀ := instIsProbabilityMeasureGaussianReal 0 1
  let hQ_star := instIsProbabilityMeasureGaussianReal 0 1
  let hP₀ := instIsProbabilityMeasureInducedPredictive P Q_star
  let M : ∀ n : ℕ, (Fin n → ℝ) → Measure ℝ → ℝ :=
    fun _ _ Q ↦ (∫ θ, ∫ θ', kernelInteraction P φ θ θ' ∂Q ∂Q) + 1
  let r : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ (-(1 / 2 : ℝ))
  let C_M : ℝ := (∫ θ, ∫ θ', kernelInteraction P φ θ θ' ∂Q_star ∂Q_star) + 1
  have hφm : Measurable φ := (Continuous.inv₀ (by fun_prop) fun y ↦ by positivity).measurable
  have hφs : StronglyMeasurable φ := hφm.stronglyMeasurable
  have hφb : ∀ y : ℝ, ‖φ y‖ ≤ 1 := fun y ↦ by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg y))
  have hPne : P (0 : ℝ) ≠ P (1 : ℝ) := fun h ↦ by
    have h' : gaussianReal (0 : ℝ) 1 = gaussianReal 1 1 := h
    rw [gaussianReal_ext_iff] at h'; norm_num at h'
  have h_prop := isProperScoringRule_kernelScoringRule φ hφs hφb P₀
  let Z : ℝ → ℝ := fun y ↦ φ y - kernelMeanEmbedding φ P₀
  let A : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Z (x i)
  let T : Set ℝ := {c : ℝ | ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ klDiv Q π₀ ≠ ∞ ∧
    c = 2 * |kernelMeanEmbedding φ (inducedPredictive P Q)|}
  have hTne : T.Nonempty := ⟨_, π₀, hπ₀, by simp, rfl⟩
  have hTmem : ∀ c ∈ T, c ≤ 2 := fun c ⟨Q, _, _, hc⟩ ↦ by
    linarith [show |kernelMeanEmbedding φ (inducedPredictive P Q)| ≤ 1 by
      simpa [Real.norm_eq_abs] using norm_kernelMeanEmbedding_le φ hφb (inducedPredictive P Q)]
  have hTb : BddAbove T := ⟨2, hTmem⟩
  have hTnn : 0 ≤ sSup T := by
    obtain ⟨c, Q, _, _, rfl⟩ := hTne
    exact le_trans (by positivity) (le_csSup hTb ⟨Q, ‹_›, ‹_›, rfl⟩)
  have hsup : ∀ {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ),
      sSup {d : ℝ | ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ klDiv Q π₀ ≠ ∞ ∧
        d = |empiricalScore (kernelScoringRule φ) x (inducedPredictive P Q) -
          expectedScore (kernelScoringRule φ) (inducedPredictive P Q) P₀|} =
        sSup T * |A n x| := fun {n} hn x ↦ by
    have habs : ∀ Q : Measure ℝ, |empiricalScore (kernelScoringRule φ) x (inducedPredictive P Q) -
          expectedScore (kernelScoringRule φ) (inducedPredictive P Q) P₀| =
          2 * |kernelMeanEmbedding φ (inducedPredictive P Q)| * |A n x| := fun Q ↦ by
      rw [real_kernelScoringRule_emp_sub_exp hn φ hφs hφb (inducedPredictive P Q) P₀ x,
        abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num), ← mul_assoc]
    rw [show {d : ℝ | ∃ Q : Measure ℝ, IsProbabilityMeasure Q ∧ klDiv Q π₀ ≠ ∞ ∧
        d = |empiricalScore (kernelScoringRule φ) x (inducedPredictive P Q) -
          expectedScore (kernelScoringRule φ) (inducedPredictive P Q) P₀|} =
        {d : ℝ | ∃ c ∈ T, d = c * |A n x|} from Set.ext fun d ↦ by
      simp only [mem_ofPred_eq, T]
      exact ⟨fun ⟨Q, hQ, hkl, hd⟩ ↦ ⟨_, ⟨Q, hQ, hkl, rfl⟩, hd ▸ habs Q⟩,
        fun ⟨_, ⟨Q, hQ, hkl, rfl⟩, hd⟩ ↦ ⟨Q, hQ, hkl, hd ▸ (habs Q).symm⟩⟩]
    exact csSup_mul_nonneg hTne hTb (abs_nonneg (A n x))
  have hZm : Measurable Z := hφm.sub measurable_const
  have hZb : ∀ y : ℝ, |Z y| ≤ 2 := fun y ↦ by
    dsimp [Z]; linarith [abs_sub (φ y) (kernelMeanEmbedding φ P₀),
      show |φ y| ≤ 1 by simpa [Real.norm_eq_abs] using hφb y,
      show |kernelMeanEmbedding φ P₀| ≤ 1 by
        simpa [Real.norm_eq_abs] using norm_kernelMeanEmbedding_le φ hφb P₀]
  have hZmean : (∫ y, Z y ∂P₀) = 0 := by
    dsimp [Z]; rw [integral_sub (integrable_of_sm_bound hφs 1 hφb) (integrable_const _),
      integral_const, ← kernelMeanEmbedding_def]; simp [Measure.real]
  have hZ2 : Integrable (fun y ↦ Z y ^ 2) P₀ := by
    simpa only [Real.norm_eq_abs, sq_abs] using integrable_norm_sq_of_bound hZm.stronglyMeasurable
      fun y ↦ by simpa [Real.norm_eq_abs] using hZb y
  have hAm : ∀ n : ℕ, Measurable (A n) := fun n ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦ hZm.comp (measurable_pi_apply i)).const_mul _
  have hAle : ∀ {n : ℕ}, 0 < n → ∀ x : Fin n → ℝ, |A n x| ≤ 2 :=
    fun hn x ↦ avg_const_bound_le hn x hZb
  have h_conc : HasUniformScoreConcentration P (kernelScoringRule φ) π₀ P₀ r 8 :=
    { rate_pos := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
      rate_tendsto := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      const_pos := by norm_num
      sup_bddAbove := fun n hn x ↦ ⟨4, fun d ⟨Q, hQ, _, hd⟩ ↦ by
        have hμ := show |kernelMeanEmbedding φ (inducedPredictive P Q)| ≤ 1 by
          simpa [Real.norm_eq_abs] using norm_kernelMeanEmbedding_le φ hφb (inducedPredictive P Q)
        rw [hd, real_kernelScoringRule_emp_sub_exp hn φ hφs hφb (inducedPredictive P Q) P₀ x,
          abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
        nlinarith [abs_nonneg (kernelMeanEmbedding φ (inducedPredictive P Q)),
          abs_nonneg (A n x), hAle hn x]⟩
      sup_integrable := fun n hn ↦ by
        simp_rw [hsup hn]
        refine integrable_of_sm_bound ((measurable_const.mul
          (continuous_abs.measurable.comp (hAm n))).stronglyMeasurable) 4 fun x ↦ ?_
        rw [Real.norm_of_nonneg (mul_nonneg hTnn (abs_nonneg _))]
        nlinarith [csSup_le hTne hTmem, abs_nonneg (A n x), hAle hn x]
      uniform_bound := fun n hn ↦ by
        simp_rw [hsup hn]; let Pn := Measure.pi fun _ : Fin n ↦ P₀
        have hAam : Measurable (fun x : Fin n → ℝ ↦ |A n x|) :=
          continuous_abs.measurable.comp (hAm n)
        have hAm2 : MemLp (fun x : Fin n → ℝ ↦ |A n x|) 2 Pn :=
          (memLp_two_iff_integrable_sq hAam.aestronglyMeasurable).mpr
            (integrable_of_sm_bound (hAam.pow_const 2).stronglyMeasurable 4 fun x ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              nlinarith [abs_nonneg (A n x), sq_abs (A n x), hAle hn x])
        have hcs :=
          TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hAm2 (memLp_const (1 : ℝ))
        simp only [mul_one, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
          smul_eq_mul, one_pow, sq_abs] at hcs
        have hZ2le : (∫ y, Z y ^ 2 ∂P₀) ≤ 4 := (integral_mono hZ2 (integrable_const (4 : ℝ))
          fun y ↦ by nlinarith [abs_nonneg (Z y), sq_abs (Z y), hZb y]).trans_eq
            (by simp [Measure.real])
        have hvar : (∫ x : Fin n → ℝ, A n x ^ 2 ∂Pn) ≤ 4 / (n : ℝ) := by
          rw [integral_centered_avg_sq_eq_pi hn hZm hZmean hZ2]
          exact (mul_le_mul_of_nonneg_left hZ2le (by positivity)).trans_eq (by ring)
        have hAint : (∫ x : Fin n → ℝ, |A n x| ∂Pn) ≤ 2 / Real.sqrt (n : ℝ) :=
          (Real.sqrt_le_sqrt (hcs.trans (hvar.trans_eq (by
            rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num)))).trans_eq (Real.sqrt_sq
              (by positivity)) |>.trans_eq' (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _))
        have hAr : (∫ x : Fin n → ℝ, |A n x| ∂Pn) ≤ 4 * r n := hAint.trans (by
          linarith [inv_sqrt_le_two_rpow_neg_half hn, show (2 : ℝ) / Real.sqrt (n : ℝ) =
            2 * ((1 : ℝ) / Real.sqrt (n : ℝ)) by ring])
        rw [integral_const_mul]
        exact (mul_le_mul (csSup_le hTne hTmem) hAr (integral_nonneg fun _ ↦ abs_nonneg _)
          (by norm_num)).trans_eq (by ring) }
  refine ⟨P, hP, φ, π₀, P₀, Q_star, hπ₀, hP₀, M, r, 1, C_M, 8, hPne,
    by dsimp [φ]; norm_num, h_prop, isConvexScoringRule_kernelScoringRule φ hφs hφb,
    hasVanishingParticleBias_kernelScoringRule P φ hφs hφb, h_conc,
    { isProb := hQ_star, isMinimizer := fun Q _ ↦ by
        rw [scoreDivergence_kernelScoringRule_eq φ hφs hφb (inducedPredictive P Q_star) P₀,
          show inducedPredictive P Q_star = P₀ from rfl, sub_self, norm_zero, sq, mul_zero]
        exact (isProperScoringRule_def _ _).mp h_prop _ inferInstance
      kl_ne_top := by simp [Q_star, π₀]
      bias_moment_integrable := fun n _ ↦ integrable_const _
      bias_moment_bdd := fun n _ ↦ by rw [integral_const]; simp [Measure.real, C_M] }, ?_⟩
  intro lam hlam n m hn hm; have hj := measurable_kernelScoringRule_empiricalMeasure P φ hφs hφb m
  have hbdd : ∀ x : Fin n → ℝ, ∃ B : ℝ, ∀ᵐ θ ∂productPrior m π₀,
      B ≤ finiteParticleLoss P (kernelScoringRule φ) x θ := fun x ↦
    ⟨-(3 : ℝ), Filter.Eventually.of_forall fun θ ↦ by
      let _ := isProbabilityMeasure_empiricalMeasure hm θ; rw [finiteParticleLoss_def]
      simpa using (abs_le.mp (abs_empiricalScore_kernelScoringRule_le φ hφb _ x)).1⟩
  have hint_emp : ∀ (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ] (y : ℝ),
      Integrable (fun θ : Fin m → ℝ ↦
        kernelScoringRule φ (inducedPredictive P (empiricalMeasure θ)) y) μ := fun μ _ y ↦
    integrable_of_sm_bound (hj.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
      3 fun θ ↦ by
        let _ := isProbabilityMeasure_empiricalMeasure hm θ
        simpa using abs_kernelScoringRule_le φ hφb _ y
  refine ⟨hj, hbdd, fun x i ↦ ?_, fun y ↦ hint_emp _ y, ?_,
    (measurable_scoreDivergence_particleProPosterior_kernelScoringRule P φ hφs hφb
      π₀ P₀ hlam hm).aestronglyMeasurable⟩
  · let _ := isProbabilityMeasure_particleProGibbs P (kernelScoringRule φ) hlam hm x
      (aemeasurable_finiteParticleLoss_of_uncurry hj x) (hbdd x)
    exact hint_emp _ (x i)
  · have hm' : StronglyMeasurable (kernelScoringRule φ (inducedPredictive P Q_star)) := by
      rw [show kernelScoringRule φ (inducedPredictive P Q_star) = fun y ↦
          ‖kernelMeanEmbedding φ (inducedPredictive P Q_star)‖ ^ 2 -
            2 * inner ℝ (kernelMeanEmbedding φ (inducedPredictive P Q_star)) (φ y) from
          funext fun y ↦ kernelScoringRule_def _ _ y]
      exact stronglyMeasurable_const.sub ((stronglyMeasurable_const.inner hφs).const_mul 2)
    exact integrable_of_sm_bound hm' 3 fun y ↦ by simpa using abs_kernelScoringRule_le φ hφb _ y
end ContinuousWitness
end Papers.arxiv_2610_01818
