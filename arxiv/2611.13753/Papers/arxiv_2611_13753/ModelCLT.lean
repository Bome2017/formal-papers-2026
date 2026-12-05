module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import Papers.arxiv_2611_13753.KubiliusSieve
public import Papers.arxiv_2611_13753.KubiliusModel
public import Papers.arxiv_2611_13753.CovarianceIntegrals
public import Papers.arxiv_2611_13753.ModelMeans
public import Papers.arxiv_2611_13753.ModelSmallOutputs
public import Papers.arxiv_2611_13753.ModelCovariance
public import Papers.arxiv_2611_13753.AssociationCF
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Analysis.Bochner.CramerWold
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Multivariate Central Limit Theorem for the Bernoulli Model and Truncated Arithmetic Counts

Formalizes Section 6.5 (Lindeberg--Feller CLT and Cram\'er--Wold transfer, `eq:modelCLT`) and the
truncated-count moment and distributional transfer (`eq:truncatedmoments`) of `arXiv:2611.13753v1`:
- `tendstoInDistribution_modelCoordVec_center_mean`: multivariate Gaussian convergence of the
  centered and scaled Bernoulli random-model vector `Z` (`eq:modelCLT`);
- `tendsto_cov_truncArithCoordVec`: covariance asymptotics for the truncated arithmetic vector
  `truncArithCoordVec` (`eq:truncatedmoments`);
- `abs_integral_truncArithCoordVec_sub_centerVec_le`: `O_K(log_3 x)` mean transfer for
  `truncArithCoordVec`;
- `tendstoInDistribution_truncArithCoordVec_center_modelMean` and
  `tendstoInDistribution_truncArithCoordVec_center_mean`: multivariate Gaussian limit for
  `truncArithCoordVec` centered at the model mean and at its own `unifIntMeasure` mean.

All statements build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard
Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology ArithmeticFunction

namespace ProbabilityTheory

open ArithmeticFunction

section Helpers

private lemma tendsto_iterLog3_div_iterLog2_zero :
    Tendsto (fun x : ℝ ↦ Real.iterLog 3 x / Real.iterLog 2 x) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact (hdiv.comp (Real.tendsto_iterLog_atTop 2)).congr'
    (Eventually.of_forall fun x ↦ by rw [Function.comp_apply, ← Real.iterLog_succ 2 x])

private lemma tendsto_sqrt_iterLog3_div_iterLog2_zero :
    Tendsto (fun x : ℝ ↦ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using tendsto_iterLog3_div_iterLog2_zero.sqrt

private lemma directionalMarginal_multivariateGaussian {K : ℕ} (hK : 2 ≤ K)
    (v : EuclideanSpace ℝ (Fin (K + 1))) (σ2 : ℝ≥0)
    (hσ2_eq : (σ2 : ℝ) = v.ofLp ⬝ᵥ (sylowLimitCovarianceMatrix K).mulVec v.ofLp) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
      (sylowLimitCovarianceMatrix K)).directionalMarginal v =
      gaussianReal 0 σ2 := by
  have hpsd : (sylowLimitCovarianceMatrix K).PosSemidef :=
    (sylowLimitCovarianceMatrix_posDef hK).posSemidef
  refine Measure.ext_of_charFun (funext fun s : ℝ ↦ ?_)
  rw [MeasureTheory.charFun_directionalMarginal, charFun_multivariateGaussian hpsd (s • v),
    charFun_gaussianReal]
  have h0 : ⟪s • v, (0 : EuclideanSpace ℝ (Fin (K + 1)))⟫ = 0 := inner_zero_right _
  have hdot : (s • v).ofLp ⬝ᵥ (sylowLimitCovarianceMatrix K).mulVec (s • v).ofLp =
      s ^ 2 * (σ2 : ℝ) := by
    change (s • v.ofLp) ⬝ᵥ (sylowLimitCovarianceMatrix K).mulVec (s • v.ofLp) =
      s ^ 2 * (σ2 : ℝ)
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hσ2_eq]
    ring
  rw [h0, hdot]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  ring_nf

private lemma integral_sq_sub_mean_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂P) ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
  let m : ℝ := ∫ ω', f ω' ∂P
  have hf1 : Integrable f P := hf.integrable one_le_two
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have hsub1 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) P := hf2.sub (hf1.const_mul (2 * m))
  have hlin : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * m * f ω + m ^ 2 := by
    ext ω; ring
  rw [hlin, integral_add hsub1 (integrable_const _), integral_sub hf2 (hf1.const_mul (2 * m)),
    integral_const_mul, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul]
  linarith [sq_nonneg m]

private lemma memLp_two_modelCoordInd {K : ℕ} (y : ℝ) (i : Fin (K + 1)) (q : ℕ) :
    MemLp (modelCoordInd K y i q) 2 (bernoulliPrimeMeasure y) :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [modelCoordInd_def, Real.norm_eq_abs]; split_ifs <;> norm_num)

private lemma abs_modelCoordInd_le_one {K : ℕ} (y : ℝ) (i : Fin (K + 1)) (q : ℕ)
    (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) :
    |modelCoordInd K y i q ω| ≤ 1 := by
  rw [modelCoordInd_def]; split_ifs <;> norm_num

private lemma cov_eq_integral_centered_model {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    cov[f, g; P] = ∫ ω, (f ω - ∫ ω', f ω' ∂P) * (g ω - ∫ ω', g ω' ∂P) ∂P := by
  rw [covariance_eq_sub hf hg]
  have hf1 : Integrable f P := hf.integrable one_le_two
  have hg1 : Integrable g P := hg.integrable one_le_two
  have hfg : Integrable (fun ω ↦ f ω * g ω) P := hf.integrable_mul hg
  have hsub1 : Integrable (fun ω ↦ f ω * g ω - (∫ ω', g ω' ∂P) * f ω) P :=
    hfg.sub (hf1.const_mul _)
  have hsub2 : Integrable (fun ω ↦ f ω * g ω - (∫ ω', g ω' ∂P) * f ω -
      (∫ ω', f ω' ∂P) * g ω) P := hsub1.sub (hg1.const_mul _)
  have hlin : (fun ω ↦ (f ω - ∫ ω', f ω' ∂P) * (g ω - ∫ ω', g ω' ∂P)) =
      fun ω ↦ f ω * g ω - (∫ ω', g ω' ∂P) * f ω - (∫ ω', f ω' ∂P) * g ω +
        (∫ ω', f ω' ∂P) * (∫ ω', g ω' ∂P) := by ext ω; ring
  rw [hlin, integral_add hsub2 (integrable_const _), integral_sub hsub1 (hg1.const_mul _),
    integral_sub hfg (hf1.const_mul _), integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  change (∫ ω, f ω * g ω ∂P) - (∫ ω, f ω ∂P) * (∫ ω, g ω ∂P) = _
  ring

private lemma finset_sort_eq {M : Type*} [CommMonoid M] (s : Finset ℕ) (f : ℕ → M) :
    ∏ j ∈ Finset.range (s.sort (· ≤ ·)).length,
        (if hj : j < (s.sort (· ≤ ·)).length then f ((s.sort (· ≤ ·))[j]'hj) else 1) =
      ∏ q ∈ s, f q := by
  let l := s.sort (· ≤ ·)
  have hnodup : l.Nodup := s.sort_nodup (· ≤ ·)
  have hto : l.toFinset = s := s.sort_toFinset (· ≤ ·)
  refine Finset.prod_bij (fun j hj ↦ l[j]'(Finset.mem_range.mp hj)) ?_ ?_ ?_ ?_
  · intro j hj
    exact (s.mem_sort (· ≤ ·)).mp (List.getElem_mem (Finset.mem_range.mp hj))
  · intro j₁ hj₁ j₂ hj₂ heq
    exact hnodup.getElem_inj_iff.mp heq
  · intro q hq
    rw [← hto, List.mem_toFinset, List.mem_iff_getElem] at hq
    rcases hq with ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
  · intro j hj
    have hj_lt : j < l.length := Finset.mem_range.mp hj
    change (if h : j < l.length then f (l[j]'h) else 1) = f (l[j]'hj_lt)
    simp only [hj_lt, ↓reduceDIte]

private lemma finset_addSum_sort_eq {M : Type*} [AddCommMonoid M] (s : Finset ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range (s.sort (· ≤ ·)).length,
        (if hj : j < (s.sort (· ≤ ·)).length then f ((s.sort (· ≤ ·))[j]'hj) else 0) =
      ∑ q ∈ s, f q := by
  let l := s.sort (· ≤ ·)
  have hnodup : l.Nodup := s.sort_nodup (· ≤ ·)
  have hto : l.toFinset = s := s.sort_toFinset (· ≤ ·)
  refine Finset.sum_bij (fun j hj ↦ l[j]'(Finset.mem_range.mp hj)) ?_ ?_ ?_ ?_
  · intro j hj
    exact (s.mem_sort (· ≤ ·)).mp (List.getElem_mem (Finset.mem_range.mp hj))
  · intro j₁ hj₁ j₂ hj₂ heq
    exact hnodup.getElem_inj_iff.mp heq
  · intro q hq
    rw [← hto, List.mem_toFinset, List.mem_iff_getElem] at hq
    rcases hq with ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_range.mpr hj, rfl⟩
  · intro j hj
    have hj_lt : j < l.length := Finset.mem_range.mp hj
    change (if h : j < l.length then f (l[j]'h) else 0) = f (l[j]'hj_lt)
    simp only [hj_lt, ↓reduceDIte]

private lemma sum_sum_mul_cov_swap {K : ℕ} (s : Finset ℕ) (v : Fin (K + 1) → ℝ)
    (C : ℕ → Fin (K + 1) → Fin (K + 1) → ℝ) :
    (∑ q ∈ s, ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1), v i * v i' * C q i i') =
      ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1), v i * v i' * ∑ q ∈ s, C q i i' := by
  calc (∑ q ∈ s, ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1), v i * v i' * C q i i')
      = ∑ i : Fin (K + 1), ∑ q ∈ s, ∑ i' : Fin (K + 1), v i * v i' * C q i i' :=
        Finset.sum_comm
    _ = ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1), ∑ q ∈ s, v i * v i' * C q i i' :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1), v i * v i' * ∑ q ∈ s, C q i i' := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]

private lemma map_comp_eval_pi {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {β : Type*} [MeasurableSpace β] (i : Fin m)
    {g : α → β} (hg : Measurable g) :
    (Measure.pi fun _ : Fin m ↦ μ).map (fun ω : Fin m → α ↦ g (ω i)) = μ.map g := by
  rw [show (fun ω : Fin m → α ↦ g (ω i)) = g ∘ Function.eval i from rfl,
    ← Measure.map_map hg (measurable_pi_apply i), (measurePreserving_eval _ i).map_eq]

private lemma integral_comp_eval_pi {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : Fin m) {g : α → ℝ}
    (hg : Measurable g) :
    ∫ ω : Fin m → α, g (ω i) ∂Measure.pi (fun _ : Fin m ↦ μ) = ∫ a, g a ∂μ := by
  have hmap : (Measure.pi fun _ : Fin m ↦ μ).map (Function.eval i) = μ :=
    (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq
  calc ∫ ω : Fin m → α, g (ω i) ∂Measure.pi (fun _ : Fin m ↦ μ)
      = ∫ ω : Fin m → α, g (Function.eval i ω) ∂Measure.pi (fun _ : Fin m ↦ μ) := rfl
    _ = ∫ a, g a ∂((Measure.pi fun _ : Fin m ↦ μ).map (Function.eval i)) :=
        (integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ a, g a ∂μ := by rw [hmap]

end Helpers

section ModelCLT

private lemma tendstoInDistribution_midProj {K : ℕ} (hK : 2 ≤ K)
    (v : EuclideanSpace ℝ (Fin (K + 1))) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (σ2 : ℝ≥0)
    (hσ2_eq : (σ2 : ℝ) = v.ofLp ⬝ᵥ (sylowLimitCovarianceMatrix K).mulVec v.ofLp) :
    let Q_md : ℝ → Finset ℕ := fun x ↦
      (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ))
    let scale : ℝ → ℝ := fun x ↦ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)
    let m_q : ℝ → ℕ → ℝ := fun x q ↦
      ∫ ω', (∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY x) i q ω')
        ∂bernoulliPrimeMeasure (cutoffY x)
    let midProj : (x : ℝ) → (↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) → ℝ :=
      fun x ω ↦ scale x * ∑ q ∈ Q_md x,
        (∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY x) i q ω - m_q x q)
    TendstoInDistribution (fun n ω ↦ midProj (u n) ω) atTop id
      (fun n ↦ bernoulliPrimeMeasure (cutoffY (u n))) (gaussianReal 0 σ2) := by
  intro Q_md scale m_q midProj
  let P : (x : ℝ) → Measure (↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) :=
    fun x ↦ bernoulliPrimeMeasure (cutoffY x)
  let block : (x : ℝ) → ℕ → (↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) → ℝ :=
    fun x q ω ↦
      scale x * (∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY x) i q ω - m_q x q)
  let qs : ℕ → List ℕ := fun n ↦ (Q_md (u n)).sort (· ≤ ·)
  let k : ℕ → ℕ := fun n ↦ (qs n).length
  let Ω_ind : ℕ → Type :=
    fun n ↦ Fin (k n) → (↥(Nat.primesLE ⌊cutoffY (u n)⌋₊) → Bool)
  let P_ind : (n : ℕ) → Measure (Ω_ind n) :=
    fun n ↦ Measure.pi (fun _ : Fin (k n) ↦ P (u n))
  have hP_ind_prob : ∀ n, IsProbabilityMeasure (P_ind n) := fun n ↦ by
    dsimp only [P_ind]; infer_instance
  let W : (n : ℕ) → ℕ → Ω_ind n → ℝ := fun n j ωs ↦
    if hj : j < k n then block (u n) ((qs n)[j]'hj) (ωs ⟨j, hj⟩) else 0
  have hW_mem : ∀ n j, MemLp (W n j) 2 (P_ind n) := fun n j ↦ by
    let B : ℝ := |scale (u n)| * (2 * ∑ i : Fin (K + 1), |v i|)
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable B (ae_of_all _ fun ωs ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hj : j < k n
    · simp only [W, hj, ↓reduceDIte, block, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hsum_bd : ∀ ω, |∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY (u n)) i
          ((qs n)[j]'hj) ω| ≤ ∑ i : Fin (K + 1), |v i| := fun ω ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_modelCoordInd_le_one _ _ _ _))
      have hm_bd : |m_q (u n) ((qs n)[j]'hj)| ≤ ∑ i : Fin (K + 1), |v i| := by
        dsimp only [m_q]
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        calc ∫ ω', ‖∑ i : Fin (K + 1),
                v i * modelCoordInd K (cutoffY (u n)) i ((qs n)[j]'hj) ω'‖ ∂P (u n)
            ≤ ∫ _ω', (∑ i : Fin (K + 1), |v i|) ∂P (u n) :=
              integral_mono Integrable.of_finite (integrable_const _) fun ω' ↦ hsum_bd ω'
          _ = ∑ i : Fin (K + 1), |v i| := by simp
      exact (abs_sub _ _).trans (by linarith [hsum_bd (ωs ⟨j, hj⟩), hm_bd])
    · simp only [W, hj, ↓reduceDIte, abs_zero]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg zero_le_two
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hLind : IsLindebergArray W k P_ind := by
    rw [isLindebergArray_iff]
    refine ⟨fun n j _ ↦ hW_mem n j, fun ε hε ↦ ?_⟩
    have hscale_lim : Tendsto (fun n ↦ |scale (u n)| * (2 * ∑ i : Fin (K + 1), |v i|))
        atTop (𝓝 0) := by
      have h1 := ((tendsto_sqrt_iterLog3_div_iterLog2_zero.comp hu).abs).mul_const
        (2 * ∑ i : Fin (K + 1), |v i|)
      simpa only [Function.comp_apply, abs_zero, zero_mul] using h1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hscale_lim.eventually_lt_const hε] with n hn
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < k n := Finset.mem_range.mp hj
    have h_empty : {ωs : Ω_ind n | ε < |W n j ωs|} = ∅ := by
      ext ωs; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hbd : |W n j ωs| ≤ |scale (u n)| * (2 * ∑ i : Fin (K + 1), |v i|) := by
        simp only [W, hj_lt, ↓reduceDIte, block, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hsum_bd : ∀ ω, |∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY (u n)) i
            ((qs n)[j]'hj_lt) ω| ≤ ∑ i : Fin (K + 1), |v i| := fun ω ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_modelCoordInd_le_one _ _ _ _))
        have hm_bd : |m_q (u n) ((qs n)[j]'hj_lt)| ≤ ∑ i : Fin (K + 1), |v i| := by
          dsimp only [m_q]
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          calc ∫ ω', ‖∑ i : Fin (K + 1),
                  v i * modelCoordInd K (cutoffY (u n)) i ((qs n)[j]'hj_lt) ω'‖ ∂P (u n)
              ≤ ∫ _ω', (∑ i : Fin (K + 1), |v i|) ∂P (u n) :=
                integral_mono Integrable.of_finite (integrable_const _) fun ω' ↦ hsum_bd ω'
            _ = ∑ i : Fin (K + 1), |v i| := by simp
        exact (abs_sub _ _).trans (by linarith [hsum_bd (ωs ⟨j, hj_lt⟩), hm_bd])
      exact hbd.trans hn.le
    rw [h_empty, setIntegral_empty]
  have hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (W n)) (P_ind n) := fun n ↦ by
    let φ : Fin (k n) → (↥(Nat.primesLE ⌊cutoffY (u n)⌋₊) → Bool) → ℝ :=
      fun r ω ↦ block (u n) ((qs n)[r.1]'r.2) ω
    have h_pi : iIndepFun (fun r (ωs : Ω_ind n) ↦ φ r (ωs r)) (P_ind n) :=
      iIndepFun_pi fun _ ↦ (measurable_of_countable _).aemeasurable
    let g : ↥(Finset.range (k n)) → Fin (k n) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hg_inj : Function.Injective g := fun a b hab ↦
      Subtype.ext (congrArg Fin.val hab)
    have h_eq : (Finset.range (k n)).restrict (W n) = fun j ωs ↦ φ (g j) (ωs (g j)) := by
      ext j ωs
      change W n j.1 ωs = φ (g j) (ωs (g j))
      simp only [W, Finset.mem_range.mp j.2, ↓reduceDIte, φ, g]
    rw [h_eq]
    exact h_pi.precomp hg_inj
  have hmean : ∀ n, ∀ j < k n, ∫ ωs, W n j ωs ∂P_ind n = 0 := fun n j hj ↦ by
    have hfun : W n j = fun ωs : Ω_ind n ↦ block (u n) ((qs n)[j]'hj) (ωs ⟨j, hj⟩) := by
      ext ωs; simp [W, hj]
    rw [hfun, show P_ind n = Measure.pi (fun _ : Fin (k n) ↦ P (u n)) from rfl,
      integral_comp_eval_pi (P (u n)) ⟨j, hj⟩ (measurable_of_countable _)]
    simp only [block, integral_const_mul,
      integral_sub Integrable.of_finite (integrable_const _), integral_const, smul_eq_mul,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    change scale (u n) * (m_q (u n) ((qs n)[j]'hj) - m_q (u n) ((qs n)[j]'hj)) = 0
    simp
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ωs, W n j ωs ^ 2 ∂P_ind n)
      atTop (𝓝 (σ2 : ℝ)) := by
    have hlim_sum : Tendsto (fun n ↦
        ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1), v i * v i' *
          ((Real.iterLog 3 (u n) / Real.iterLog 2 (u n)) *
            ∑ q ∈ Q_md (u n),
              cov[modelCoordInd K (cutoffY (u n)) i q, modelCoordInd K (cutoffY (u n)) i' q;
                P (u n)])) atTop (𝓝 (σ2 : ℝ)) := by
      have hdot : (σ2 : ℝ) = ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1),
          v i * v i' * sylowLimitCovarianceMatrix K i i' := by
        rw [hσ2_eq]
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by
          change v.ofLp i * (sylowLimitCovarianceMatrix K i i' * v.ofLp i') =
            v i * v i' * sylowLimitCovarianceMatrix K i i'
          ring
      rw [hdot]
      refine tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun i' _ ↦ ?_
      exact (Filter.Tendsto.comp (tendsto_sum_cov_modelCoordInd_mid K hK i i') hu).const_mul
        (v i * v i')
    refine hlim_sum.congr' ?_
    filter_upwards [hu.eventually ((Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0),
      hu.eventually ((Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0)] with n hl2 hl3
    have hratio_nn : 0 ≤ Real.iterLog 3 (u n) / Real.iterLog 2 (u n) :=
      div_nonneg hl3.le hl2.le
    have hterm_eq : ∀ q : ℕ,
        ∫ ω, (block (u n) q ω) ^ 2 ∂P (u n) =
          (Real.iterLog 3 (u n) / Real.iterLog 2 (u n)) *
            ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1), v i * v i' *
              cov[modelCoordInd K (cutoffY (u n)) i q, modelCoordInd K (cutoffY (u n)) i' q;
                P (u n)] := fun q ↦ by
      have hdiff_eq : ∀ ω, (block (u n) q ω) ^ 2 = (scale (u n)) ^ 2 *
          ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1),
            (v i * (modelCoordInd K (cutoffY (u n)) i q ω -
              ∫ ω', modelCoordInd K (cutoffY (u n)) i q ω' ∂P (u n))) *
            (v i' * (modelCoordInd K (cutoffY (u n)) i' q ω -
              ∫ ω', modelCoordInd K (cutoffY (u n)) i' q ω' ∂P (u n))) := fun ω ↦ by
        dsimp only [block, m_q, P]
        rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
        simp_rw [integral_const_mul, ← Finset.sum_sub_distrib, ← mul_sub, mul_pow, sq,
          Finset.sum_mul_sum]
      have heq_fn : (fun ω ↦ (block (u n) q ω) ^ 2) = fun ω ↦ (scale (u n)) ^ 2 *
          ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1),
            (v i * (modelCoordInd K (cutoffY (u n)) i q ω -
              ∫ ω', modelCoordInd K (cutoffY (u n)) i q ω' ∂P (u n))) *
            (v i' * (modelCoordInd K (cutoffY (u n)) i' q ω -
              ∫ ω', modelCoordInd K (cutoffY (u n)) i' q ω' ∂P (u n))) := funext hdiff_eq
      rw [heq_fn, integral_const_mul, Real.sq_sqrt hratio_nn,
        integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      have hprod_fn : (fun ω ↦
            (v i * (modelCoordInd K (cutoffY (u n)) i q ω -
              ∫ ω', modelCoordInd K (cutoffY (u n)) i q ω' ∂P (u n))) *
            (v i' * (modelCoordInd K (cutoffY (u n)) i' q ω -
              ∫ ω', modelCoordInd K (cutoffY (u n)) i' q ω' ∂P (u n)))) =
          fun ω ↦ (v i * v i') *
            ((modelCoordInd K (cutoffY (u n)) i q ω -
              ∫ ω', modelCoordInd K (cutoffY (u n)) i q ω' ∂P (u n)) *
            (modelCoordInd K (cutoffY (u n)) i' q ω -
              ∫ ω', modelCoordInd K (cutoffY (u n)) i' q ω' ∂P (u n))) := by
        ext ω; ring
      rw [hprod_fn, integral_const_mul,
        ← cov_eq_integral_centered_model (P (u n)) (memLp_two_modelCoordInd _ _ _)
          (memLp_two_modelCoordInd _ _ _)]
    have hLHS : ∑ j ∈ Finset.range (k n), ∫ ωs, W n j ωs ^ 2 ∂P_ind n =
        ∑ q ∈ Q_md (u n), ∫ ω, (block (u n) q ω) ^ 2 ∂P (u n) := by
      have hstep : ∑ j ∈ Finset.range (k n), ∫ ωs, W n j ωs ^ 2 ∂P_ind n =
          ∑ j ∈ Finset.range (k n), (if hj : j < k n then
            ∫ ω, (block (u n) ((qs n)[j]'hj) ω) ^ 2 ∂P (u n) else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < k n := Finset.mem_range.mp hj
        simp only [hj_lt, ↓reduceDIte]
        have hfun : (fun ωs : Ω_ind n ↦ W n j ωs ^ 2) =
            fun ωs : Ω_ind n ↦ (block (u n) ((qs n)[j]'hj_lt) (ωs ⟨j, hj_lt⟩)) ^ 2 := by
          ext ωs; simp [W, hj_lt]
        rw [hfun, show P_ind n = Measure.pi (fun _ : Fin (k n) ↦ P (u n)) from rfl]
        dsimp only [Ω_ind]
        exact integral_comp_eval_pi (P (u n)) ⟨j, hj_lt⟩
          (g := fun ω ↦ (block (u n) ((qs n)[j]'hj_lt) ω) ^ 2) (measurable_of_countable _)
      rw [hstep]
      exact finset_addSum_sort_eq (Q_md (u n)) fun q ↦ ∫ ω, (block (u n) q ω) ^ 2 ∂P (u n)
    rw [hLHS]
    simp_rw [hterm_eq, ← Finset.mul_sum]
    let Cq : ℕ → Fin (K + 1) → Fin (K + 1) → ℝ := fun q i i' ↦
      cov[modelCoordInd K (cutoffY (u n)) i q, modelCoordInd K (cutoffY (u n)) i' q; P (u n)]
    symm
    change (Real.iterLog 3 (u n) / Real.iterLog 2 (u n)) *
        ∑ q ∈ Q_md (u n), ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1), v i * v i' * Cq q i i' =
      ∑ i : Fin (K + 1), ∑ i' : Fin (K + 1), v i * v i' *
        ((Real.iterLog 3 (u n) / Real.iterLog 2 (u n)) * ∑ q ∈ Q_md (u n), Cq q i i')
    rw [sum_sum_mul_cov_swap (Q_md (u n)) (fun i ↦ v i) Cq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ by ring
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (measurable_of_countable _).aemeasurable) aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id]
  have hLindeberg_cf := hLind.tendsto_charFun_sum hindep hmean hvar t
  have hcf_prod_eq : ∀ n,
      charFun ((P_ind n).map (fun ωs ↦ ∑ j ∈ Finset.range (k n), W n j ωs)) t =
        ∏ q ∈ Q_md (u n), charFun ((P (u n)).map (block (u n) q)) t := fun n ↦ by
    have hprod := congr_fun ((hindep n).charFun_map_fun_finsetSum_eq_prod
      fun j hj ↦ (hW_mem n j).aemeasurable) t
    simp only [Finset.prod_apply] at hprod
    rw [hprod]
    have hstep : ∏ j ∈ Finset.range (k n), charFun ((P_ind n).map (W n j)) t =
        ∏ j ∈ Finset.range (k n), (if hj : j < k n then
          charFun ((P (u n)).map (block (u n) ((qs n)[j]'hj))) t else 1) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k n := Finset.mem_range.mp hj
      simp only [hj_lt, ↓reduceDIte]
      have hfun : W n j =
          fun ωs : Ω_ind n ↦ block (u n) ((qs n)[j]'hj_lt) (ωs ⟨j, hj_lt⟩) := by
        ext ωs; simp [W, hj_lt]
      rw [hfun, show P_ind n = Measure.pi (fun _ : Fin (k n) ↦ P (u n)) from rfl,
        map_comp_eval_pi (P (u n)) ⟨j, hj_lt⟩ (measurable_of_countable _)]
    rw [hstep]
    exact finset_sort_eq (Q_md (u n)) fun q ↦ charFun ((P (u n)).map (block (u n) q)) t
  have h_cf_diff : Tendsto (fun n ↦
      charFun ((P (u n)).map (fun ω ↦ midProj (u n) ω)) t -
        charFun ((P_ind n).map (fun ωs ↦ ∑ j ∈ Finset.range (k n), W n j ωs)) t)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcmp := Filter.Tendsto.comp
      (tendsto_norm_charFun_mid_sub_prod_zero K hK (fun i ↦ v i) t) hu
    refine hcmp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hcf_prod_eq n]
    have h1 : charFun ((P (u n)).map (fun ω ↦ midProj (u n) ω)) t =
        ∫ ω, Complex.exp (Complex.I * (t * (scale (u n) * ∑ q ∈ Q_md (u n),
          (∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY (u n)) i q ω -
            m_q (u n) q)))) ∂P (u n) := by
      rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [midProj]
      congr 1; push_cast; ring
    have h2 : (∏ q ∈ Q_md (u n), charFun ((P (u n)).map (block (u n) q)) t) =
        ∏ q ∈ Q_md (u n), ∫ ω, Complex.exp (Complex.I * (t * (scale (u n) *
          (∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY (u n)) i q ω -
            m_q (u n) q)))) ∂P (u n) := by
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [charFun_apply_real, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only [block]
      congr 1; push_cast; ring
    rw [h1, h2]
  simpa only [P, zero_add, sub_add_cancel] using h_cf_diff.add hLindeberg_cf

/-- **Multivariate Gaussian limit for the centered Bernoulli model vector (`eq:modelCLT`)**:
for `K ≥ 2`, `√(log_3 x / log_2 x) (Z - E_B Z)` converges in distribution under
`bernoulliPrimeMeasure (cutoffY x)` to `multivariateGaussian 0 (sylowLimitCovarianceMatrix K)`. -/
theorem tendstoInDistribution_modelCoordVec_center_mean (K : ℕ) (hK : 2 ≤ K) :
    TendstoInDistribution
      (fun x ω ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
        Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
          (modelCoordVec K x ω i -
            ∫ ω', modelCoordVec K x ω' i ∂bernoulliPrimeMeasure (cutoffY x)))
      atTop id (fun x ↦ bernoulliPrimeMeasure (cutoffY x))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
        (sylowLimitCovarianceMatrix K)) := by
  let E := EuclideanSpace ℝ (Fin (K + 1))
  let P : (x : ℝ) → Measure (↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) :=
    fun x ↦ bernoulliPrimeMeasure (cutoffY x)
  let scale : ℝ → ℝ := fun x ↦ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)
  let X : (x : ℝ) → (↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) → E := fun x ω ↦
    WithLp.toLp 2 fun i : Fin (K + 1) ↦
      scale x * (modelCoordVec K x ω i - ∫ ω', modelCoordVec K x ω' i ∂P x)
  let μ₀ : Measure E := multivariateGaussian (0 : E) (sylowLimitCovarianceMatrix K)
  refine ⟨fun x ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
  have hmap_id :
      (⟨μ₀.map id, inferInstance⟩ : ProbabilityMeasure E) = ⟨μ₀, inferInstance⟩ := by
    ext1; simp
  rw [hmap_id]
  refine Filter.tendsto_of_seq_tendsto fun u hu ↦ ?_
  let μ_seq : ℕ → ProbabilityMeasure E :=
    fun n ↦ ⟨(P (u n)).map (X (u n)), inferInstance⟩
  let ν₀ : ProbabilityMeasure E := ⟨μ₀, inferInstance⟩
  change Tendsto μ_seq atTop (𝓝 ν₀)
  rw [ProbabilityMeasure.tendsto_iff_forall_directionalMarginal_tendsto]
  intro v
  have hσ2 : 0 ≤ v.ofLp ⬝ᵥ (sylowLimitCovarianceMatrix K).mulVec v.ofLp := by
    simpa only [star_trivial] using
      (sylowLimitCovarianceMatrix_posDef hK).posSemidef.dotProduct_mulVec_nonneg v.ofLp
  let σ2 : ℝ≥0 := ⟨v.ofLp ⬝ᵥ (sylowLimitCovarianceMatrix K).mulVec v.ofLp, hσ2⟩
  let Q_fin : ℝ → Finset ℕ := fun x ↦ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)
  let Q_sm : ℝ → Finset ℕ := fun x ↦
    (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ (q : ℝ) < cutoffZ x)
  let Q_md : ℝ → Finset ℕ := fun x ↦
    (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ))
  let m_q : ℝ → ℕ → ℝ := fun x q ↦
    ∫ ω', (∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY x) i q ω') ∂P x
  let smallProj : (x : ℝ) → (↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) → ℝ :=
    fun x ω ↦ scale x * ∑ q ∈ Q_sm x,
      (∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY x) i q ω - m_q x q)
  let midProj : (x : ℝ) → (↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) → ℝ :=
    fun x ω ↦ scale x * ∑ q ∈ Q_md x,
      (∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY x) i q ω - m_q x q)
  have h_inner_split : ∀ x ω, ⟪X x ω, v⟫ = smallProj x ω + midProj x ω := fun x ω ↦ by
    have hinner : ⟪X x ω, v⟫ = ∑ i : Fin (K + 1),
        scale x * (modelCoordVec K x ω i - ∫ ω', modelCoordVec K x ω' i ∂P x) * v i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [X, mul_comm]
    rw [hinner]
    have h_eq1 : (∑ i : Fin (K + 1),
          scale x * (modelCoordVec K x ω i - ∫ ω', modelCoordVec K x ω' i ∂P x) * v i) =
        scale x * ∑ q ∈ Q_fin x,
          (∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY x) i q ω - m_q x q) := by
      have h_i : ∀ i : Fin (K + 1),
          modelCoordVec K x ω i - ∫ ω', modelCoordVec K x ω' i ∂P x =
          ∑ q ∈ Q_fin x, (modelCoordInd K (cutoffY x) i q ω -
            ∫ ω', modelCoordInd K (cutoffY x) i q ω' ∂P x) := fun i ↦ by
        simp_rw [modelCoordVec_apply, modelCoordSum_def]
        rw [integral_finsetSum (Q_fin x) fun _ _ ↦ Integrable.of_finite, Finset.sum_sub_distrib]
      calc (∑ i : Fin (K + 1),
            scale x * (modelCoordVec K x ω i - ∫ ω', modelCoordVec K x ω' i ∂P x) * v i)
          = scale x * ∑ i : Fin (K + 1),
              v i * (modelCoordVec K x ω i - ∫ ω', modelCoordVec K x ω' i ∂P x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = scale x * ∑ i : Fin (K + 1), ∑ q ∈ Q_fin x,
              v i * (modelCoordInd K (cutoffY x) i q ω -
                ∫ ω', modelCoordInd K (cutoffY x) i q ω' ∂P x) := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [h_i i, Finset.mul_sum]
        _ = scale x * ∑ q ∈ Q_fin x, ∑ i : Fin (K + 1),
              v i * (modelCoordInd K (cutoffY x) i q ω -
                ∫ ω', modelCoordInd K (cutoffY x) i q ω' ∂P x) := by
            congr 1; exact Finset.sum_comm
        _ = scale x * ∑ q ∈ Q_fin x,
              (∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY x) i q ω - m_q x q) := by
            congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
            dsimp only [m_q]
            rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
            simp_rw [integral_const_mul, mul_sub, Finset.sum_sub_distrib]
    have hsplit_q : Q_fin x = Q_sm x ∪ Q_md x := by
      ext q; simp only [Q_fin, Q_sm, Q_md, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hq
        rcases lt_or_ge (q : ℝ) (cutoffZ x) with hlt | hge
        · exact Or.inl ⟨hq.1, hq.2, hlt⟩
        · exact Or.inr ⟨hq.1, hq.2, hge⟩
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    have hdisj : Disjoint (Q_sm x) (Q_md x) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
    rw [h_eq1, hsplit_q, Finset.sum_union hdisj, mul_add]
  have hsmall_sq_lim :
      Tendsto (fun x : ℝ ↦ ∫ ω, (smallProj x ω) ^ 2 ∂P x) atTop (𝓝 0) := by
    have hterm_lim : ∀ i : Fin (K + 1),
        Tendsto (fun x : ℝ ↦
          ∫ ω, ((∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) -
            ∫ ω', (∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω') ∂P x) ^ 2 ∂P x)
          atTop (𝓝 0) := fun i ↦ by
      let c : ℝ → ℝ := fun x ↦ if i.1 ≤ 1 then ((Q_sm x).card : ℝ) else 0
      have hbd := tendsto_integral_sq_small_output_modelCoordSum_sub_zero K hK i
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun x ↦ ?_) hbd
      let f : (↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) → ℝ := fun ω ↦
        (∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) - c x
      have hf_mem : MemLp f 2 (P x) := MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
        ((Q_sm x).card + |c x|) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
          exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun q _ ↦
            abs_modelCoordInd_le_one _ _ _ _).trans (by simp)))
      have h_sub_eq : (fun ω ↦ (f ω - ∫ ω', f ω' ∂P x) ^ 2) =
          fun ω ↦ ((∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) -
            ∫ ω', (∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω') ∂P x) ^ 2 := by
        ext ω
        dsimp only [f]
        rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, smul_eq_mul,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
        ring_nf
      rw [← h_sub_eq]
      exact integral_sq_sub_mean_le (P x) hf_mem
    have hupper : Tendsto (fun x : ℝ ↦
        (scale x) ^ 2 * ((K + 1 : ℝ) * ∑ i : Fin (K + 1), (v i) ^ 2 *
          ∫ ω, ((∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) -
            ∫ ω', (∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω') ∂P x) ^ 2 ∂P x))
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun x : ℝ ↦
          (K + 1 : ℝ) * ∑ i : Fin (K + 1), (v i) ^ 2 *
            ∫ ω, ((∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) -
              ∫ ω', (∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω') ∂P x) ^ 2 ∂P x)
          atTop (𝓝 0) := by
        have hs := (tendsto_finsetSum Finset.univ fun i _ ↦
          (hterm_lim i).const_mul ((v i) ^ 2)).const_mul (K + 1 : ℝ)
        simpa only [mul_zero, Finset.sum_const_zero] using hs
      simpa only [pow_two, mul_zero] using
        (tendsto_sqrt_iterLog3_div_iterLog2_zero.pow 2).mul hsum
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun x ↦ ?_) hupper
    have hpt : ∀ ω, (smallProj x ω) ^ 2 ≤ (scale x) ^ 2 * ((K + 1 : ℝ) *
        ∑ i : Fin (K + 1), (v i) ^ 2 *
          ((∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) -
            ∫ ω', (∑ q ∈ Q_sm x,
              modelCoordInd K (cutoffY x) i q ω') ∂P x) ^ 2) := fun ω ↦ by
      have hrew : smallProj x ω = scale x * ∑ i : Fin (K + 1), v i *
          ((∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) -
            ∫ ω', (∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω') ∂P x) := by
        dsimp only [smallProj, m_q]
        congr 1
        have h_i : ∀ i : Fin (K + 1),
            (∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) -
              ∫ ω', (∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω') ∂P x =
            ∑ q ∈ Q_sm x, (modelCoordInd K (cutoffY x) i q ω -
              ∫ ω', modelCoordInd K (cutoffY x) i q ω' ∂P x) := fun i ↦ by
          rw [integral_finsetSum (Q_sm x) fun _ _ ↦ Integrable.of_finite, Finset.sum_sub_distrib]
        calc ∑ q ∈ Q_sm x,
              (∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY x) i q ω -
                ∫ ω', ∑ i : Fin (K + 1), v i * modelCoordInd K (cutoffY x) i q ω' ∂P x)
            = ∑ q ∈ Q_sm x, ∑ i : Fin (K + 1), v i *
                (modelCoordInd K (cutoffY x) i q ω -
                  ∫ ω', modelCoordInd K (cutoffY x) i q ω' ∂P x) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
              simp_rw [integral_const_mul, mul_sub, Finset.sum_sub_distrib]
          _ = ∑ i : Fin (K + 1), ∑ q ∈ Q_sm x, v i *
                (modelCoordInd K (cutoffY x) i q ω -
                  ∫ ω', modelCoordInd K (cutoffY x) i q ω' ∂P x) := Finset.sum_comm
          _ = ∑ i : Fin (K + 1), v i *
                ((∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) -
                  ∫ ω', (∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω') ∂P x) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [h_i i, Finset.mul_sum]
      rw [hrew, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (K + 1))))
        (f := fun i ↦ v i * ((∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) -
          ∫ ω', (∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω') ∂P x))
      rw [Finset.card_univ, Fintype.card_fin] at hcs
      push_cast at hcs
      refine hcs.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc ∫ ω, (smallProj x ω) ^ 2 ∂P x
        ≤ ∫ ω, (scale x) ^ 2 * ((K + 1 : ℝ) * ∑ i : Fin (K + 1), (v i) ^ 2 *
            ((∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) -
              ∫ ω', (∑ q ∈ Q_sm x,
                modelCoordInd K (cutoffY x) i q ω') ∂P x) ^ 2) ∂P x :=
          integral_mono Integrable.of_finite Integrable.of_finite hpt
      _ = (scale x) ^ 2 * ((K + 1 : ℝ) * ∑ i : Fin (K + 1), (v i) ^ 2 *
            ∫ ω, ((∑ q ∈ Q_sm x, modelCoordInd K (cutoffY x) i q ω) -
              ∫ ω', (∑ q ∈ Q_sm x,
                modelCoordInd K (cutoffY x) i q ω') ∂P x) ^ 2 ∂P x) := by
          rw [integral_const_mul, integral_const_mul,
            integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
          congr 2; refine Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hmid := tendstoInDistribution_midProj hK v hu σ2 rfl
  have h_inner_dist : TendstoInDistribution (fun n ω ↦ ⟪X (u n) ω, v⟫) atTop id
      (fun n ↦ P (u n)) (gaussianReal 0 σ2) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hmid
      (fun n ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
    have hcheb : ∀ n,
        (P (u n)).real {ω | ε ≤ dist (⟪X (u n) ω, v⟫) (midProj (u n) ω)} ≤
          (∫ ω, (smallProj (u n) ω) ^ 2 ∂P (u n)) / ε ^ 2 := fun n ↦ by
      have hset : {ω | ε ≤ dist (⟪X (u n) ω, v⟫) (midProj (u n) ω)} =
          {ω | ε ^ 2 ≤ (smallProj (u n) ω) ^ 2} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Real.dist_eq, h_inner_split (u n) ω, add_sub_cancel_right]
        rw [← sq_abs (smallProj (u n) ω)]
        exact ⟨fun h ↦ pow_le_pow_left₀ hε.le h 2,
          fun h ↦ (abs_le_of_sq_le_sq' (by nlinarith) (abs_nonneg _)).2⟩
      rw [hset]
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P (u n))
        (ae_of_all _ fun ω ↦ sq_nonneg (smallProj (u n) ω)) Integrable.of_finite (ε ^ 2)
      rw [measureReal_def, le_div_iff₀ (pow_pos hε 2)]
      calc ((P (u n)) {ω | ε ^ 2 ≤ (smallProj (u n) ω) ^ 2}).toReal * ε ^ 2
          = ε ^ 2 * ((P (u n)) {ω | ε ^ 2 ≤ (smallProj (u n) ω) ^ 2}).toReal := mul_comm _ _
        _ ≤ ∫ ω, (smallProj (u n) ω) ^ 2 ∂P (u n) := hmk
    have hlim_div : Tendsto (fun n ↦ (∫ ω, (smallProj (u n) ω) ^ 2 ∂P (u n)) / ε ^ 2)
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_div] using (hsmall_sq_lim.comp hu).div_const (ε ^ 2)
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hcheb hlim_div
  have hmarg_eq : ∀ n, (μ_seq n).directionalMarginal v =
      ⟨(P (u n)).map (fun ω ↦ ⟪X (u n) ω, v⟫), inferInstance⟩ := fun n ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_directionalMarginal]
    change ((P (u n)).map (X (u n))).directionalMarginal v = _
    rw [Measure.directionalMarginal_def,
      Measure.map_map (Continuous.measurable (by fun_prop)) (measurable_of_countable _)]
    rfl
  have hlim_eq : ν₀.directionalMarginal v = ⟨gaussianReal 0 σ2, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_directionalMarginal]
    change μ₀.directionalMarginal v = gaussianReal 0 σ2
    exact directionalMarginal_multivariateGaussian hK v σ2 rfl
  have ht := h_inner_dist.tendsto
  have hmap_g : (⟨(gaussianReal 0 σ2).map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal 0 σ2, inferInstance⟩ := by
    ext1; simp
  rw [hmap_g] at ht
  simpa only [hmarg_eq, hlim_eq] using ht

end ModelCLT

section TVTransfer

private lemma tendstoInDistribution_of_tendsto_tvDist
    {E Ω' : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω₁ Ω₂ : ℝ → Type*}
    [∀ x, MeasurableSpace (Ω₁ x)] [∀ x, MeasurableSpace (Ω₂ x)]
    {P : (x : ℝ) → Measure (Ω₁ x)} [∀ x, IsProbabilityMeasure (P x)]
    {Q : (x : ℝ) → Measure (Ω₂ x)} [∀ x, IsProbabilityMeasure (Q x)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (x : ℝ) → Ω₁ x → E} {Y : (x : ℝ) → Ω₂ x → E} {Z : Ω' → E}
    (hX : TendstoInDistribution X atTop Z P P')
    (hY : ∀ x, AEMeasurable (Y x) (Q x))
    (htv : Tendsto (fun x ↦ tvDist ((Q x).map (Y x)) ((P x).map (X x)) / 2) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z Q P' := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY hX.aemeasurable_limit]
  have hX_int :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX.forall_aemeasurable
      hX.aemeasurable_limit).mp hX
  intro f
  have hf_diff : Tendsto (fun x ↦
      ∫ ω, f (Y x ω) ∂Q x - ∫ ω, f (X x ω) ∂P x) atTop (𝓝 0) := by
    let g : E → ℝ := fun y ↦ f y + ‖f‖
    have hg_meas : Measurable g := (f.continuous.add continuous_const).measurable
    have hg0 : ∀ y, 0 ≤ g y := fun y ↦ by
      dsimp only [g]; linarith [BoundedContinuousFunction.neg_norm_le_apply f y]
    have hgM : ∀ y, g y ≤ 2 * ‖f‖ := fun y ↦ by
      dsimp only [g]; linarith [BoundedContinuousFunction.apply_le_norm f y]
    have hbd : ∀ x, |∫ ω, f (Y x ω) ∂Q x - ∫ ω, f (X x ω) ∂P x| ≤
        (2 * ‖f‖) * (tvDist ((Q x).map (Y x)) ((P x).map (X x)) / 2) := fun x ↦ by
      have h1 : ∫ ω, f (Y x ω) ∂Q x = (∫ y, g y ∂(Q x).map (Y x)) - ‖f‖ := by
        rw [integral_map (hY x) hg_meas.aestronglyMeasurable]
        have hfint : Integrable (fun ω ↦ f (Y x ω)) (Q x) :=
          Integrable.of_bound
            (f.continuous.measurable.comp_aemeasurable (hY x)).aestronglyMeasurable
            ‖f‖ (ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
        dsimp only [g]
        rw [integral_add hfint (integrable_const _), integral_const, smul_eq_mul, measureReal_def,
          measure_univ, ENNReal.toReal_one, one_mul, add_sub_cancel_right]
      have h2 : ∫ ω, f (X x ω) ∂P x = (∫ y, g y ∂(P x).map (X x)) - ‖f‖ := by
        rw [integral_map (hX.forall_aemeasurable x) hg_meas.aestronglyMeasurable]
        have hfint : Integrable (fun ω ↦ f (X x ω)) (P x) :=
          Integrable.of_bound
            (f.continuous.measurable.comp_aemeasurable
              (hX.forall_aemeasurable x)).aestronglyMeasurable
            ‖f‖ (ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
        dsimp only [g]
        rw [integral_add hfint (integrable_const _), integral_const, smul_eq_mul, measureReal_def,
          measure_univ, ENNReal.toReal_one, one_mul, add_sub_cancel_right]
      have hprob1 : IsProbabilityMeasure ((Q x).map (Y x)) :=
        (Measure.isProbabilityMeasure_map_iff (hY x)).mpr inferInstance
      have hprob2 : IsProbabilityMeasure ((P x).map (X x)) :=
        (Measure.isProbabilityMeasure_map_iff (hX.forall_aemeasurable x)).mpr inferInstance
      rw [h1, h2, sub_sub_sub_cancel_right]
      exact abs_integral_sub_integral_le_mul_tvDist _ _ hg_meas hg0 hgM
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim := htv.const_mul (2 * ‖f‖)
    rw [mul_zero] at hlim
    exact squeeze_zero (fun _ ↦ abs_nonneg _) hbd hlim
  simpa only [zero_add, sub_add_cancel] using hf_diff.add (hX_int f)

private lemma truncArithCoordVec_bounds {K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx : Real.exp (Real.exp 1) < x) (n : ℕ) (i : Fin (K + 1)) :
    0 ≤ truncArithCoordVec K x n i ∧ truncArithCoordVec K x n i ≤ cutoffQ x := by
  have hcard :
      (((Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)).card : ℝ) ≤ cutoffQ x := by
    have hc : ((Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)).card ≤ ⌊cutoffQ x⌋₊ :=
      (Finset.card_le_card (t := Finset.Icc 1 ⌊cutoffQ x⌋₊) fun q hq ↦
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1).pos,
          Nat.le_of_mem_primesLE (Finset.mem_filter.mp hq).1⟩).trans (by simp)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (cutoffQ_pos_of_exp_exp_lt hx).le)
  have hind_01 : ∀ {M : ℕ} (h : Fin M ⊕ Unit) q m,
      (occupancyIndicator h q m : ℝ) ≤ 1 := fun h q m ↦ by
    rcases h with j | ⟨⟩
    · rw [occupancyIndicator_inl]; split_ifs <;> norm_num
    · rw [occupancyIndicator_inr]; split_ifs <;> norm_num
  have hocc_le : ∀ {M : ℕ} (h : Fin M ⊕ Unit),
      (truncOccupancyCount M (cutoffY x) (cutoffQ x) h n : ℝ) ≤ cutoffQ x := fun h ↦ by
    rw [truncOccupancyCount_def, Nat.cast_sum]
    refine (Finset.sum_le_sum fun q _ ↦ hind_01 h q _).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    convert hcard
  rw [truncArithCoordVec_def]; dsimp only
  split_ifs with h0 hk h1 h2
  · exact ⟨Nat.cast_nonneg _, hocc_le _⟩
  · omega
  · exact ⟨Nat.cast_nonneg _, hocc_le _⟩
  · have hle : truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
          (Sum.inl ⟨i.1 - 1, by omega⟩) n ≤
        truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
          (Sum.inl ⟨i.1 - 2, by omega⟩) n := by
      rw [truncOccupancyCount_def, truncOccupancyCount_def]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      simp only [occupancyIndicator_inl]
      split_ifs with hA hB <;> omega
    refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr hle), ?_⟩
    linarith [hocc_le (Sum.inl (α := Fin (K + 1)) (β := Unit) ⟨i.1 - 2, by omega⟩),
      show (0 : ℝ) ≤ (truncOccupancyCount (K + 1) (cutoffY x) (cutoffQ x)
        (Sum.inl ⟨i.1 - 1, by omega⟩) n : ℝ) from Nat.cast_nonneg _]
  · omega

private lemma modelCoordVec_bounds_clt {K : ℕ} {x : ℝ} (hx : Real.exp (Real.exp 1) < x)
    (ω : ↥(Nat.primesLE ⌊cutoffY x⌋₊) → Bool) (i : Fin (K + 1)) :
    0 ≤ modelCoordVec K x ω i ∧ modelCoordVec K x ω i ≤ cutoffQ x := by
  rw [modelCoordVec_apply, modelCoordSum_def]
  refine ⟨Finset.sum_nonneg fun q _ ↦ by rw [modelCoordInd_def]; split_ifs <;> norm_num, ?_⟩
  have hcard :
      (((Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)).card : ℝ) ≤ cutoffQ x := by
    have hc : ((Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)).card ≤ ⌊cutoffQ x⌋₊ :=
      (Finset.card_le_card (t := Finset.Icc 1 ⌊cutoffQ x⌋₊) fun q hq ↦
        Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hq).1).pos,
          Nat.le_of_mem_primesLE (Finset.mem_filter.mp hq).1⟩).trans (by simp)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (cutoffQ_pos_of_exp_exp_lt hx).le)
  have hind : ∀ q, modelCoordInd K (cutoffY x) i q ω ≤ 1 := fun q ↦ by
    rw [modelCoordInd_def]; split_ifs <;> norm_num
  calc ∑ q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·),
          modelCoordInd K (cutoffY x) i q ω
      ≤ ∑ _q ∈ (Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·), (1 : ℝ) :=
        Finset.sum_le_sum fun q _ ↦ hind q
    _ = (((Nat.primesLE ⌊cutoffQ x⌋₊).filter (5 ≤ ·)).card : ℝ) := by simp
    _ ≤ cutoffQ x := hcard

/-- **Truncated arithmetic covariance asymptotics (`eq:truncatedmoments`)**:
for `K ≥ 2` and `i, j : Fin (K + 1)`,
`(log_3 x / log_2 x) * Cov_x(T̂_i, T̂_j) → (Σ_K)_{ij}` as `x → ∞`. -/
theorem tendsto_cov_truncArithCoordVec (K : ℕ) (hK : 2 ≤ K) (i j : Fin (K + 1)) :
    Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      cov[fun n ↦ truncArithCoordVec K x n i, fun n ↦ truncArithCoordVec K x n j;
        unifIntMeasure x]) atTop (𝓝 (sylowLimitCovarianceMatrix K i j)) := by
  have hmod := tendsto_cov_modelCoordSum K hK i j
  have hdiff : Tendsto (fun x : ℝ ↦ (Real.iterLog 3 x / Real.iterLog 2 x) *
      (cov[fun n ↦ truncArithCoordVec K x n i, fun n ↦ truncArithCoordVec K x n j;
          unifIntMeasure x] -
        cov[modelCoordSum K x i, modelCoordSum K x j;
          bernoulliPrimeMeasure (cutoffY x)])) atTop (𝓝 0) := by
    have hlim3 : Tendsto (fun x : ℝ ↦ 3 * ((Real.iterLog 3 x / Real.iterLog 2 x) *
        (cutoffQ x) ^ 2 * kubiliusTV x (cutoffY x))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_cutoffQ_sq_mul_kubiliusTV_zero.const_mul 3
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim3)
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1)),
      (Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hx hl2 hl3
    dsimp only [Function.comp_apply]
    have hratio_nn : 0 ≤ Real.iterLog 3 x / Real.iterLog 2 x := div_nonneg hl3.le hl2.le
    have hQ_nn : 0 ≤ cutoffQ x := (cutoffQ_pos_of_exp_exp_lt hx).le
    have hmem_T : ∀ k : Fin (K + 1),
        MemLp (fun n ↦ truncArithCoordVec K x n k) 2 (unifIntMeasure x) := fun k ↦
      MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (cutoffQ x)
        (ae_of_all _ fun n ↦ by
          have hb := truncArithCoordVec_bounds (by omega) hx n k
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
    have hmem_Z : ∀ k : Fin (K + 1),
        MemLp (modelCoordSum K x k) 2 (bernoulliPrimeMeasure (cutoffY x)) := fun k ↦
      MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (cutoffQ x)
        (ae_of_all _ fun ω ↦ by
          have hb := modelCoordVec_bounds_clt hx ω k
          rw [modelCoordVec_apply] at hb
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
    rw [covariance_eq_sub (hmem_T i) (hmem_T j), covariance_eq_sub (hmem_Z i) (hmem_Z j)]
    set ET : Fin (K + 1) → ℝ := fun k ↦ ∫ n, truncArithCoordVec K x n k ∂unifIntMeasure x
    set EZ : Fin (K + 1) → ℝ := fun k ↦
      ∫ ω, modelCoordVec K x ω k ∂bernoulliPrimeMeasure (cutoffY x)
    set ET2 := ∫ n, truncArithCoordVec K x n i * truncArithCoordVec K x n j ∂unifIntMeasure x
    set EZ2 := ∫ ω, modelCoordVec K x ω i * modelCoordVec K x ω j
      ∂bernoulliPrimeMeasure (cutoffY x)
    have hcov_diff : (ET2 - ET i * ET j) - (EZ2 - EZ i * EZ j) =
        (ET2 - EZ2) - ((ET i - EZ i) * ET j + EZ i * (ET j - EZ j)) := by ring
    have hbd2 : |ET2 - EZ2| ≤ (cutoffQ x) ^ 2 * kubiliusTV x (cutoffY x) :=
      abs_integral_truncArith_mul_sub_modelCoord_mul_le (by omega) hx i j
    have hbdi : |ET i - EZ i| ≤ cutoffQ x * kubiliusTV x (cutoffY x) :=
      abs_integral_truncArith_sub_modelCoord_le (by omega) hx i
    have hbdj : |ET j - EZ j| ≤ cutoffQ x * kubiliusTV x (cutoffY x) :=
      abs_integral_truncArith_sub_modelCoord_le (by omega) hx j
    have hETj_bd : |ET j| ≤ cutoffQ x := by
      have h0 : 0 ≤ ET j :=
        integral_nonneg fun n ↦ (truncArithCoordVec_bounds (by omega) hx n j).1
      have h1 : ET j ≤ cutoffQ x :=
        (integral_mono (integrable_unifIntMeasure x _) (integrable_const _)
          fun n ↦ (truncArithCoordVec_bounds (by omega) hx n j).2).trans_eq (by simp)
      rw [abs_of_nonneg h0]; exact h1
    have hEZi_bd : |EZ i| ≤ cutoffQ x := by
      have h0 : 0 ≤ EZ i := integral_nonneg fun ω ↦ (modelCoordVec_bounds_clt hx ω i).1
      have h1 : EZ i ≤ cutoffQ x :=
        (integral_mono Integrable.of_finite (integrable_const _)
          fun ω ↦ (modelCoordVec_bounds_clt hx ω i).2).trans_eq (by simp)
      rw [abs_of_nonneg h0]; exact h1
    have hcov_abs : |(ET2 - ET i * ET j) - (EZ2 - EZ i * EZ j)| ≤
        3 * ((cutoffQ x) ^ 2 * kubiliusTV x (cutoffY x)) := by
      rw [hcov_diff]
      have h1 : |(ET i - EZ i) * ET j| ≤ (cutoffQ x) ^ 2 * kubiliusTV x (cutoffY x) := by
        rw [abs_mul]
        exact (mul_le_mul hbdi hETj_bd (abs_nonneg _) (mul_nonneg hQ_nn
          (kubiliusTV_nonneg _ _))).trans_eq (by ring)
      have h2 : |EZ i * (ET j - EZ j)| ≤ (cutoffQ x) ^ 2 * kubiliusTV x (cutoffY x) := by
        rw [abs_mul]
        exact (mul_le_mul hEZi_bd hbdj (abs_nonneg _) hQ_nn).trans_eq (by ring)
      exact (abs_sub _ _).trans
        ((add_le_add hbd2 ((abs_add_le _ _).trans (add_le_add h1 h2))).trans_eq (by ring))
    change |(Real.iterLog 3 x / Real.iterLog 2 x) *
        ((ET2 - ET i * ET j) - (EZ2 - EZ i * EZ j))| ≤ _
    rw [abs_mul, abs_of_nonneg hratio_nn]
    exact (mul_le_mul_of_nonneg_left hcov_abs hratio_nn).trans_eq (by ring)
  simpa only [zero_add, mul_sub, sub_add_cancel] using hdiff.add hmod

/-- **Truncated arithmetic mean approximation**:
for `K ≥ 2`, `|E_x T̂_i - centerVec K x i| ≤ O_K(log_3 x)` uniformly in `i : Fin (K + 1)`. -/
theorem abs_integral_truncArithCoordVec_sub_centerVec_le (K : ℕ) (hK : 2 ≤ K) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ i : Fin (K + 1),
      |∫ n, truncArithCoordVec K x n i ∂unifIntMeasure x - centerVec K x i| ≤
        C * Real.iterLog 3 x := by
  obtain ⟨C₁, hC₁, hMean⟩ := abs_integral_modelCoordSum_sub_centerVec_le K hK
  have hQtv : Tendsto (fun x ↦ cutoffQ x * kubiliusTV x (cutoffY x)) atTop (𝓝 0) := by
    have h := tendsto_pow_mul_kubiliusTV_zero 5
    refine h.congr (fun x ↦ ?_)
    rw [cutoffQ_def, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨C₁ + 1, by linarith, ?_⟩
  filter_upwards [hMean, eventually_gt_atTop (Real.exp (Real.exp 1)),
    (Real.tendsto_iterLog_atTop 3).eventually_ge_atTop 1,
    hQtv.eventually_lt_const one_pos] with x hx hx_exp hl3 htv i
  have h1 : |∫ n, truncArithCoordVec K x n i ∂unifIntMeasure x -
      ∫ ω, modelCoordVec K x ω i ∂bernoulliPrimeMeasure (cutoffY x)| ≤
      1 * Real.iterLog 3 x :=
    (abs_integral_truncArith_sub_modelCoord_le (by omega) hx_exp i).trans
      (htv.le.trans (by linarith))
  have h2 := hx i
  calc |∫ n, truncArithCoordVec K x n i ∂unifIntMeasure x - centerVec K x i|
      ≤ |∫ n, truncArithCoordVec K x n i ∂unifIntMeasure x -
          ∫ ω, modelCoordVec K x ω i ∂bernoulliPrimeMeasure (cutoffY x)| +
        |∫ ω, modelCoordSum K x i ω ∂bernoulliPrimeMeasure (cutoffY x) - centerVec K x i| :=
        abs_sub_le _ _ _
    _ ≤ 1 * Real.iterLog 3 x + C₁ * Real.iterLog 3 x := add_le_add h1 h2
    _ = (C₁ + 1) * Real.iterLog 3 x := by ring

/-- **Truncated arithmetic CLT centered at the Bernoulli model mean**:
`√(log_3 x / log_2 x) (T̂ - E_B Z)` converges in distribution under `unifIntMeasure x` to
`multivariateGaussian 0 (sylowLimitCovarianceMatrix K)`. -/
theorem tendstoInDistribution_truncArithCoordVec_center_modelMean (K : ℕ) (hK : 2 ≤ K) :
    TendstoInDistribution
      (fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
        Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
          (truncArithCoordVec K x n i -
            ∫ ω', modelCoordVec K x ω' i ∂bernoulliPrimeMeasure (cutoffY x)))
      atTop id unifIntMeasure
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
        (sylowLimitCovarianceMatrix K)) := by
  let g : ℝ → (Fin (K + 1) → ℝ) → EuclideanSpace ℝ (Fin (K + 1)) := fun x v ↦
    WithLp.toLp 2 fun i : Fin (K + 1) ↦
      Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
        (v i - ∫ ω', modelCoordVec K x ω' i ∂bernoulliPrimeMeasure (cutoffY x))
  have hg_meas : ∀ x, Measurable (g x) := fun x ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin (K + 1) ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦
        measurable_const.mul ((measurable_pi_apply i).sub measurable_const))
  refine tendstoInDistribution_of_tendsto_tvDist
    (tendstoInDistribution_modelCoordVec_center_mean K hK)
    (fun x ↦ (measurable_of_countable _).aemeasurable) ?_
  have htv0 : Tendsto (fun x ↦ kubiliusTV x (cutoffY x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using tendsto_pow_mul_kubiliusTV_zero 0
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg tvDist_nonneg zero_le_two) ?_ htv0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hm_T : Measurable (truncArithCoordVec K x) := measurable_of_countable _
  have hm_Z : Measurable (modelCoordVec K x) := measurable_of_countable _
  have hprob_T : IsProbabilityMeasure ((unifIntMeasure x).map (truncArithCoordVec K x)) :=
    (Measure.isProbabilityMeasure_map_iff hm_T.aemeasurable).mpr inferInstance
  have hprob_Z :
      IsProbabilityMeasure ((bernoulliPrimeMeasure (cutoffY x)).map (modelCoordVec K x)) :=
    (Measure.isProbabilityMeasure_map_iff hm_Z.aemeasurable).mpr inferInstance
  have hmap1 : (unifIntMeasure x).map (fun n ↦ g x (truncArithCoordVec K x n)) =
      ((unifIntMeasure x).map (truncArithCoordVec K x)).map (g x) :=
    (Measure.map_map (hg_meas x) hm_T).symm
  have hmap2 : (bernoulliPrimeMeasure (cutoffY x)).map (fun ω ↦ g x (modelCoordVec K x ω)) =
      ((bernoulliPrimeMeasure (cutoffY x)).map (modelCoordVec K x)).map (g x) :=
    (Measure.map_map (hg_meas x) hm_Z).symm
  change tvDist ((unifIntMeasure x).map (fun n ↦ g x (truncArithCoordVec K x n)))
      ((bernoulliPrimeMeasure (cutoffY x)).map (fun ω ↦ g x (modelCoordVec K x ω))) / 2 ≤
    kubiliusTV x (cutoffY x)
  rw [hmap1, hmap2]
  exact (div_le_div_of_nonneg_right (tvDist_map_le_of_prob (hg_meas x) _ _) zero_le_two).trans
    (tvDist_truncArithCoordVec_modelCoordVec_le (by omega) hx1)

/-- **Truncated arithmetic CLT centered at its own mean**:
`√(log_3 x / log_2 x) (T̂ - E_x T̂)` converges in distribution under `unifIntMeasure x` to
`multivariateGaussian 0 (sylowLimitCovarianceMatrix K)`. -/
theorem tendstoInDistribution_truncArithCoordVec_center_mean (K : ℕ) (hK : 2 ≤ K) :
    TendstoInDistribution
      (fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
        Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x) *
          (truncArithCoordVec K x n i -
            ∫ n', truncArithCoordVec K x n' i ∂unifIntMeasure x))
      atTop id unifIntMeasure
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin (K + 1)))
        (sylowLimitCovarianceMatrix K)) := by
  let E := EuclideanSpace ℝ (Fin (K + 1))
  let scale : ℝ → ℝ := fun x ↦ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)
  let X : ℝ → ℕ → E := fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
    scale x * (truncArithCoordVec K x n i -
      ∫ ω', modelCoordVec K x ω' i ∂bernoulliPrimeMeasure (cutoffY x))
  let Y : ℝ → ℕ → E := fun x n ↦ WithLp.toLp 2 fun i : Fin (K + 1) ↦
    scale x * (truncArithCoordVec K x n i -
      ∫ n', truncArithCoordVec K x n' i ∂unifIntMeasure x)
  let μ₀ : Measure E := multivariateGaussian (0 : E) (sylowLimitCovarianceMatrix K)
  have hX := tendstoInDistribution_truncArithCoordVec_center_modelMean K hK
  refine ⟨fun x ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
  refine Filter.tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hX_seq : TendstoInDistribution (fun n ↦ X (u n)) atTop id
      (fun n ↦ unifIntMeasure (u n)) μ₀ :=
    ⟨fun n ↦ hX.forall_aemeasurable (u n), aemeasurable_id, hX.tendsto.comp hu⟩
  have hdist_lim : Tendsto (fun x : ℝ ↦ Real.sqrt (K + 1 : ℝ) *
      (scale x * (cutoffQ x * kubiliusTV x (cutoffY x)))) atTop (𝓝 0) := by
    have hQtv : Tendsto (fun x ↦ cutoffQ x * kubiliusTV x (cutoffY x)) atTop (𝓝 0) := by
      have h := tendsto_pow_mul_kubiliusTV_zero 5
      refine h.congr (fun x ↦ ?_)
      rw [cutoffQ_def, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simpa only [mul_zero] using
      ((tendsto_sqrt_iterLog3_div_iterLog2_zero.mul hQtv).const_mul (Real.sqrt (K + 1 : ℝ)))
  have hY_seq : TendstoInDistribution (fun n ↦ Y (u n)) atTop id
      (fun n ↦ unifIntMeasure (u n)) μ₀ := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hX_seq
      (fun n ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    have h_ev : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, dist (Y x n) (X x n) < ε := by
      filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1)),
        (hdist_lim.eventually_lt_const hε)] with x hx hlt n
      have hdiff_sq : dist (Y x n) (X x n) ^ 2 ≤
          (Real.sqrt (K + 1 : ℝ) *
            (scale x * (cutoffQ x * kubiliusTV x (cutoffY x)))) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq]
        have hcomp : ∀ i : Fin (K + 1), dist (Y x n i) (X x n i) ^ 2 ≤
            (scale x * (cutoffQ x * kubiliusTV x (cutoffY x))) ^ 2 := fun i ↦ by
          rw [Real.dist_eq]
          have hsub : Y x n i - X x n i = scale x *
              (∫ ω', modelCoordVec K x ω' i ∂bernoulliPrimeMeasure (cutoffY x) -
                ∫ n', truncArithCoordVec K x n' i ∂unifIntMeasure x) := by
            dsimp only [Y, X]; ring
          refine (pow_le_pow_left₀ (abs_nonneg _) ?_ 2).trans_eq (sq_abs _)
          rw [hsub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
              (mul_nonneg (cutoffQ_pos_of_exp_exp_lt hx).le (kubiliusTV_nonneg _ _)))]
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          rw [abs_sub_comm]
          exact abs_integral_truncArith_sub_modelCoord_le (by omega) hx i
        calc ∑ i : Fin (K + 1), dist (Y x n i) (X x n i) ^ 2
            ≤ ∑ _i : Fin (K + 1), (scale x * (cutoffQ x * kubiliusTV x (cutoffY x))) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hcomp i
          _ = (K + 1 : ℝ) * (scale x * (cutoffQ x * kubiliusTV x (cutoffY x))) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
          _ = (Real.sqrt (K + 1 : ℝ) *
              (scale x * (cutoffQ x * kubiliusTV x (cutoffY x)))) ^ 2 := by
              conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hnn : 0 ≤ Real.sqrt (K + 1 : ℝ) *
          (scale x * (cutoffQ x * kubiliusTV x (cutoffY x))) :=
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (cutoffQ_pos_of_exp_exp_lt hx).le (kubiliusTV_nonneg _ _)))
      have hle : dist (Y x n) (X x n) ≤
          Real.sqrt (K + 1 : ℝ) * (scale x * (cutoffQ x * kubiliusTV x (cutoffY x))) := by
        nlinarith [dist_nonneg (x := Y x n) (y := X x n)]
      exact hle.trans_lt hlt
    filter_upwards [hu.eventually h_ev] with n hn
    symm
    have h_empty : {ω | ε ≤ dist (Y (u n) ω) (X (u n) ω)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact not_le_of_gt (hn ω)
    rw [h_empty, measureReal_empty]
  exact hY_seq.tendsto

end TVTransfer

end ProbabilityTheory

end
