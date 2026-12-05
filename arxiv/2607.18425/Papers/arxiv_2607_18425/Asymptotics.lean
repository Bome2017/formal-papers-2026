module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Marinescu, "Mutual Information
   second order expansion is the Pearson's chi-square statistic", arXiv:2607.18425,
   https://arxiv.org/abs/2607.18425. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18425.Defs
public import Papers.arxiv_2607_18425.HessianCalculus
public import Papers.arxiv_2607_18425.SpectralStructure
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Statistics.Asymptotic.MEstimator
public import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Asymptotic Expansions and Null Distributions for Mutual Information

This module proves the main asymptotic results of arXiv:2607.18425:

1. **Multivariate CLT for multinomial empirical frequencies**:
   `tendstoInDistribution_scaledEmpiricalDiff_multivariateGaussian` establishes that
   $\sqrt{n}(\hat{\bm{p}}_n - \bm{p}) \xrightarrow{d} \mathcal{N}(0, \Sigma)$ in
   $\mathbb{R}^{IJ - 1}$ for every joint probability table $\bm{p}$.
2. **Second-order expansion of mutual information (Section 2, Theorem 1, `\label{eq:MI2order2}`)**:
   `abs_tableMI_sub_half_inner_miHessian_le`,
   `tendsto_multinomialMeasure_abs_two_mul_tableMI_sub_quadFormStat_ge`,
   `tendstoInMeasure_two_mul_tableMI_sub_quadFormStat`,
   `tendstoInDistribution_quadFormStat_weightedChiSq`,
   `tendstoInDistribution_two_mul_tableMI_weightedChiSq`, and the bundled Theorem 1
   `mutualInfo_second_order_expansion` prove $2n\,\mathrm{MI}(\hat{\bm{p}}_n) = B_n + o_P(1)$,
   asymptotic convergence of both $B_n$ and $2n\,\mathrm{MI}(\hat{\bm{p}}_n)$ to a weighted
   sum of independent $\chi^2_1$ random variables with weights given by the eigenvalues of
   $\Sigma^{1/2} H \Sigma^{1/2}$, exact expectation $\mathbb{E}[B_n] = \mathrm{tr}(H\Sigma)$,
   and variance expansion $\mathrm{Var}(B_n) = 2\,\mathrm{tr}(H\Sigma H\Sigma) + O(n^{-1})$.
3. **Null asymptotics and equivalence with Pearson's chi-square (Section 3,
   `\label{sec:independence}`)**:
   `tendstoInDistribution_two_mul_tableMI_chiSquared`, `tendsto_measureReal_mem_miAcceptRegion`,
   `tendsto_multinomialMeasure_abs_pearsonChiSqStat_sub_quadFormStat_ge`,
   `tendsto_multinomialMeasure_abs_two_mul_tableMI_sub_pearsonChiSqStat_ge`, and
   `tendstoInDistribution_pearsonChiSqStat_chiSquared` prove that under independence $H_0$,
   both $2n\,\mathrm{MI}(\hat{\bm{p}}_n)$ and $\chi_n^2$ converge in distribution to
   $\chi^2_{(I-1)(J-1)}$, their difference vanishes in probability, and the acceptance region
   $R_0$ has asymptotic coverage $1 - \alpha$.
4. **Intended-domain non-vacuity and finite-sample variance rate witnesses**:
   `exists_intended_domain_independence_witness` and `exists_variance_remainder_nonzero_witness`
   exhibit a concrete non-uniform $2 \times 2$ independent table satisfying all theorem
   hypotheses and having strictly nonzero fourth-cumulant variance remainder.
-/

public section

noncomputable section

open Asymptotics Convexity Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2607_18425

section LocalInstances

local instance (n : ℕ) {ι : Type*} [Fintype ι] (q : StdSimplex NNReal ι) :
    IsProbabilityMeasure (multinomialMeasure n q) := isProbabilityMeasure_multinomialMeasure n q

local instance (m : ℕ) : IsProbabilityMeasure (chiSquaredMeasure (m : ℝ)) :=
  isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg m)

local instance : IsProbabilityMeasure (chiSquaredMeasure (1 : ℝ)) :=
  isProbabilityMeasure_chiSquaredMeasure zero_le_one

section MultinomialCLT

/-- Cell count vector from the first `n` trials of an infinite i.i.d. sequence of table cells. -/
def prefixCellCounts {I J : ℕ} (n : ℕ) (ω : ℕ → Fin I × Fin J) (c : Fin I × Fin J) : ℕ := by
  classical exact ((Finset.range n).filter fun k ↦ ω k = c).card

private lemma measurable_prefixCellCounts {I J : ℕ} (n : ℕ) :
    Measurable (prefixCellCounts n : (ℕ → Fin I × Fin J) → (Fin I × Fin J → ℕ)) := by
  classical
  have heq : (prefixCellCounts n : (ℕ → Fin I × Fin J) → (Fin I × Fin J → ℕ)) =
      fun ω ↦ ∑ k ∈ Finset.range n, Pi.single (ω k) (1 : ℕ) := by
    ext ω c; rw [prefixCellCounts, Finset.card_filter, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : ω k = c <;> simp [h]
  rw [heq]; exact Finset.measurable_sum (Finset.range n) fun k _ ↦
    (measurable_of_countable fun c : Fin I × Fin J ↦ Pi.single c (1 : ℕ)).comp
      (measurable_pi_apply k)

private lemma map_prefixCellCounts_infinitePi {I J : ℕ} (n : ℕ) {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) :
    (Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure (toStdSimplex p hp.1 hp.2)).map
      (prefixCellCounts n) = multinomialMeasure n (toStdSimplex p hp.1 hp.2) := by
  classical
  let q := toStdSimplex p hp.1 hp.2
  let P₀ : Measure (ℕ → Fin I × Fin J) := Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure q
  have hind : iIndepFun (fun k (ω : ℕ → Fin I × Fin J) ↦ ω k) P₀ :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hlaw (k : ℕ) : HasLaw (fun ω : ℕ → Fin I × Fin J ↦ ω k) (categoricalMeasure q) P₀ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ categoricalMeasure q) k).hasLaw
  have hmap := (hind.hasLaw_card_filter_multinomialMeasure hlaw (Finset.range n)).map_eq
  rw [Finset.card_range] at hmap; convert hmap using 2; ext ω c; simp [prefixCellCounts]

private lemma measureReal_sum_counts_ne_eq_zero {I J : ℕ} (n : ℕ) {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) :
    (multinomialMeasure n (toStdSimplex p hp.1 hp.2)).real {counts | ∑ c, counts c ≠ n} = 0 := by
  have hc : ({counts | ∑ c, counts c = n} : Set (Fin I × Fin J → ℕ))ᶜ =
      {counts | ∑ c, counts c ≠ n} := rfl
  rw [← hc, probReal_compl_eq_one_sub
    (measurableSet_eq_fun (measurable_of_countable _) measurable_const),
    Measure.real, TauCeti.Probability.multinomialMeasure_sum_eq n _]; norm_num

variable {I J : ℕ} [NeZero I] [NeZero J]

private def cellIndicatorVec (a : Fin I × Fin J) : EuclideanSpace ℝ (ReducedCell I J) :=
  WithLp.toLp 2 fun r : ReducedCell I J ↦ by classical exact if a = r.1 then (1 : ℝ) else 0

private lemma cellIndicatorVec_apply (a : Fin I × Fin J) (r : ReducedCell I J) :
    cellIndicatorVec a r = by classical exact if a = r.1 then (1 : ℝ) else 0 := rfl

private lemma memLp_cellIndicatorVec_zero {p : Fin I × Fin J → ℝ} (hp : IsJointProbTable p) :
    MemLp (fun ω : ℕ → Fin I × Fin J ↦ cellIndicatorVec (ω 0)) 2
      (Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure (toStdSimplex p hp.1 hp.2)) := by
  classical
  refine MemLp.of_bound
    ((measurable_of_countable cellIndicatorVec).comp (measurable_pi_apply 0)).aestronglyMeasurable
    (√(Fintype.card (ReducedCell I J) : ℝ)) (.of_forall fun ω ↦ Real.le_sqrt_of_sq_le ?_)
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ r : ReducedCell I J, ‖cellIndicatorVec (ω 0) r‖ ^ 2
      ≤ ∑ _r : ReducedCell I J, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
        rw [cellIndicatorVec_apply, Real.norm_eq_abs]; split_ifs <;> norm_num
    _ = (Fintype.card (ReducedCell I J) : ℝ) := by simp

private lemma integral_cellIndicatorVec_infinitePi {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) :
    ∫ ω : ℕ → Fin I × Fin J, cellIndicatorVec (ω 0)
      ∂(Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure (toStdSimplex p hp.1 hp.2)) =
      WithLp.toLp 2 (restrictCell p) := by
  classical
  let q := toStdSimplex p hp.1 hp.2
  let P₀ : Measure (ℕ → Fin I × Fin J) := Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure q
  have heval0 : P₀.map (fun ω : ℕ → Fin I × Fin J ↦ ω 0) = categoricalMeasure q :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ categoricalMeasure q) 0).map_eq
  ext r; rw [eval_integral_piLp
    (fun b ↦ (((memLp_cellIndicatorVec_zero hp).integrable one_le_two).eval_piLp b))]
  have hmap : ∫ ω : ℕ → Fin I × Fin J, cellIndicatorVec (ω 0) r ∂P₀ =
      ∫ c : Fin I × Fin J, cellIndicatorVec c r ∂categoricalMeasure q := by
    rw [← heval0, integral_map (measurable_pi_apply 0).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [hmap, integral_fintype Integrable.of_finite]
  simp only [categoricalMeasure_real_singleton, cellIndicatorVec_apply, q,
    toStdSimplex_weights_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, restrictCell_apply]

private lemma covMatrix_cellIndicatorVec_infinitePi {p : Fin I × Fin J → ℝ}
    (hp : IsJointProbTable p) :
    TauCeti.covMatrix
      ((Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure (toStdSimplex p hp.1 hp.2)).map
        (fun ω ↦ cellIndicatorVec (ω 0))) = multinomialCovMatrix p := by
  classical
  let q := toStdSimplex p hp.1 hp.2; ext a b
  rw [covMatrix_map_apply (memLp_cellIndicatorVec_zero hp) a b]
  have hcoord (x : ReducedCell I J) :
      (fun ω : ℕ → Fin I × Fin J ↦ cellIndicatorVec (ω 0) x) =
        (fun counts : Fin I × Fin J → ℕ ↦ (counts x.1 : ℝ)) ∘ prefixCellCounts 1 := by
    ext ω; by_cases h : ω 0 = x.1 <;>
      simp [cellIndicatorVec_apply, prefixCellCounts, Finset.range_one, Finset.filter_singleton, h]
  have hfa : Measurable (fun counts : Fin I × Fin J → ℕ ↦ (counts a.1 : ℝ)) :=
    measurable_from_nat.comp (measurable_pi_apply a.1)
  have hfb : Measurable (fun counts : Fin I × Fin J → ℕ ↦ (counts b.1 : ℝ)) :=
    measurable_from_nat.comp (measurable_pi_apply b.1)
  rw [hcoord a, hcoord b,
    ← covariance_map hfa.aestronglyMeasurable hfb.aestronglyMeasurable
      (measurable_prefixCellCounts 1).aemeasurable,
    map_prefixCellCounts_infinitePi 1 hp,
    TauCeti.Probability.covariance_cast_apply_multinomialMeasure 1 q a.1 b.1]
  simp [q, toStdSimplex_weights_apply, Subtype.ext_iff, multinomialCovMatrix_apply]

/-- **Multivariate CLT for multinomial empirical frequencies**: under `multinomialMeasure n q`,
the centered and $\sqrt{n}$-scaled reduced empirical frequency vector
`scaledEmpiricalDiff n p counts` converges in distribution as $n \to \infty$ to
$\mathcal{N}(0, \Sigma)$ on $\mathbb{R}^{IJ - 1}$. -/
theorem tendstoInDistribution_scaledEmpiricalDiff_multivariateGaussian
    {p : Fin I × Fin J → ℝ} (hp : IsJointProbTable p) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (ReducedCell I J)}
    (hZ : HasLaw Z (multivariateGaussian 0 (multinomialCovMatrix p)) P') :
    TendstoInDistribution (fun n counts ↦ scaledEmpiricalDiff n p counts) atTop Z
      (fun n ↦ multinomialMeasure n (toStdSimplex p hp.1 hp.2)) P' := by
  classical
  let q := toStdSimplex p hp.1 hp.2; let Ω₀ := ℕ → Fin I × Fin J
  let P₀ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ categoricalMeasure q
  let X : ℕ → Ω₀ → EuclideanSpace ℝ (ReducedCell I J) := fun k ω ↦ cellIndicatorVec (ω k)
  have hcoord_law (k : ℕ) : HasLaw (fun ω : Ω₀ ↦ ω k) (categoricalMeasure q) P₀ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ categoricalMeasure q) k).hasLaw
  have hindep : iIndepFun X P₀ := (iIndepFun_infinitePi fun _ ↦ measurable_id).comp
    (fun _ ↦ cellIndicatorVec) (fun _ ↦ measurable_of_countable _)
  have hlawX (k : ℕ) : HasLaw (X k) ((categoricalMeasure q).map cellIndicatorVec) P₀ :=
    ⟨(measurable_of_countable cellIndicatorVec).aemeasurable.comp_measurable
      (measurable_pi_apply k), by
      rw [← (hcoord_law k).map_eq]
      exact (Measure.map_map (g := cellIndicatorVec) (f := fun ω : Ω₀ ↦ ω k)
        (measurable_of_countable _) (measurable_pi_apply k)).symm⟩
  have hZ' : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P₀.map (X 0)))) P' := by
    rwa [covMatrix_cellIndicatorVec_infinitePi hp]
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hindep (fun k ↦ (hlawX k).identDistrib (hlawX 0)) (memLp_cellIndicatorVec_zero hp) hZ'
  have hmean : ∫ ω', X 0 ω' ∂P₀ = WithLp.toLp 2 (restrictCell p) :=
    integral_cellIndicatorVec_infinitePi hp
  have hpt (n : ℕ) (ω : Ω₀) :
      (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P₀) =
        scaledEmpiricalDiff n p (prefixCellCounts n ω) := by
    ext r
    have hsum_r : (∑ k ∈ Finset.range n, X k ω).ofLp r = (prefixCellCounts n ω r.1 : ℝ) := by
      rw [WithLp.ofLp_sum, Finset.sum_apply, prefixCellCounts, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change cellIndicatorVec (ω k) r = _
      by_cases h : ω k = r.1 <;> simp [cellIndicatorVec_apply, h]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hsum_r, hmean, restrictCell_apply,
      scaledEmpiricalDiff_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hsq_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      field_simp [hn0, hsq_ne]; rw [show √(n : ℝ) ^ 2 = (n : ℝ) by rw [sq, hsq]]
  refine ⟨fun n ↦ (measurable_of_countable _).aemeasurable, hZ.aemeasurable, ?_⟩
  refine hclt.tendsto.congr fun n ↦ Subtype.ext ?_
  change P₀.map (fun ω ↦
      (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P₀)) =
    (multinomialMeasure n q).map (scaledEmpiricalDiff n p)
  rw [← map_prefixCellCounts_infinitePi n hp,
    AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable
      (measurable_prefixCellCounts n).aemeasurable]
  exact Measure.map_congr (.of_forall fun ω ↦ hpt n ω)

private lemma eventually_measureReal_norm_scaledEmpiricalDiff_ge_lt
    {p : Fin I × Fin J → ℝ} (hp : IsJointProbTable p) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ n in atTop,
      (multinomialMeasure n (toStdSimplex p hp.1 hp.2)).real
        {counts | R ≤ ‖scaledEmpiricalDiff n p counts‖} < η :=
  (tendstoInDistribution_scaledEmpiricalDiff_multivariateGaussian hp
    (HasLaw.id (μ := multivariateGaussian 0
      (multinomialCovMatrix p)))).exists_eventually_measureReal_norm_ge_lt hη

private lemma tendsto_measureReal_event_of_bounded_diff
    {p : Fin I × Fin J → ℝ} (hp : IsJointProbTable p) {E : ℕ → Set (Fin I × Fin J → ℕ)}
    (hbound : ∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop, ∀ counts,
      ∑ c, counts c = n → ‖scaledEmpiricalDiff n p counts‖ < R → counts ∉ E n) :
    Tendsto (fun n : ℕ ↦ (multinomialMeasure n (toStdSimplex p hp.1 hp.2)).real (E n))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R, hR1, hevR⟩ := eventually_measureReal_norm_scaledEmpiricalDiff_ge_lt hp (half_pos hη)
  filter_upwards [hevR, hbound R hR1] with n hiR hb
  have hsub : E n ⊆
      {counts | ∑ c, counts c ≠ n} ∪ {counts | R ≤ ‖scaledEmpiricalDiff n p counts‖} := by
    intro counts hc; by_contra hnot
    simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_ne_iff, not_le] at hnot
    exact hb counts hnot.1 hnot.2 hc
  have hm := (measureReal_mono (μ := multinomialMeasure n (toStdSimplex p hp.1 hp.2)) hsub).trans
    (measureReal_union_le _ _)
  rw [measureReal_sum_counts_ne_eq_zero n hp, zero_add] at hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hm.trans_lt (hiR.trans (half_lt_self hη))

private lemma tendsto_sqrt_natCast : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0 ^ 2) + 1, fun n hn ↦ by
    have hceil := Nat.le_ceil (max B 0 ^ 2)
    have hn' : (Nat.ceil (max B 0 ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
    exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le (by linarith))⟩

private lemma abs_cell_le_card_mul_norm {δ : Fin I × Fin J → ℝ} (hδ : ∑ c, δ c = 0)
    (c : Fin I × Fin J) : |δ c| ≤ (I * J : ℝ) * ‖WithLp.toLp 2 (restrictCell δ)‖ := by
  let u : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell δ)
  have hnorm_sq : ‖u‖ ^ 2 = ∑ a : ReducedCell I J, (δ a.1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun a _ ↦ by simp [u, sq_abs]
  have ha_le (a : ReducedCell I J) : |δ a.1| ≤ ‖u‖ := by
    have hsq : |δ a.1| ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [sq_abs, hnorm_sq]
      exact Finset.single_le_sum (fun (e : ReducedCell I J) _ ↦ sq_nonneg (δ e.1))
        (Finset.mem_univ a)
    nlinarith [norm_nonneg u, abs_nonneg (δ a.1)]
  have hI : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast (NeZero.pos I)
  have hJ : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (NeZero.pos J)
  have hIJ : (1 : ℝ) ≤ (I * J : ℝ) := by nlinarith
  by_cases hcl : c = lastCell I J
  · subst hcl
    have hlast : δ (lastCell I J) = -∑ a : ReducedCell I J, δ a.1 := by
      have h := congr_fun (tangentExtend_restrictCell hδ) (lastCell I J)
      simp only [affineLift_lastCell, zero_sub, restrictCell_apply] at h; linarith
    rw [hlast, abs_neg]
    calc |∑ a : ReducedCell I J, δ a.1| ≤ ∑ a : ReducedCell I J, |δ a.1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : ReducedCell I J, ‖u‖ := Finset.sum_le_sum fun a _ ↦ ha_le a
      _ = (Fintype.card (ReducedCell I J) : ℝ) * ‖u‖ := by simp
      _ ≤ (I * J : ℝ) * ‖u‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u); rw [card_reducedCell]
          have hsub : ((I * J - 1 : ℕ) : ℝ) ≤ ((I * J : ℕ) : ℝ) :=
            Nat.cast_le.mpr (Nat.sub_le (I * J) 1)
          simpa [Nat.cast_mul] using hsub
  · calc |δ c| = |δ (⟨c, hcl⟩ : ReducedCell I J).1| := rfl
      _ ≤ ‖u‖ := ha_le ⟨c, hcl⟩
      _ ≤ (I * J : ℝ) * ‖u‖ := by nlinarith [norm_nonneg u]

private lemma abs_marginal_le_card_sq_mul_norm {δ : Fin I × Fin J → ℝ} (hδ : ∑ c, δ c = 0) :
    (∀ i, |rowMarginal δ i| ≤ (I * J : ℝ) ^ 2 * ‖WithLp.toLp 2 (restrictCell δ)‖) ∧
    (∀ j, |colMarginal δ j| ≤ (I * J : ℝ) ^ 2 * ‖WithLp.toLp 2 (restrictCell δ)‖) := by
  let u : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell δ)
  have hI : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast (NeZero.pos I)
  have hJ : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (NeZero.pos J)
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · calc |rowMarginal δ i| ≤ ∑ j : Fin J, |δ (i, j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin J, (I * J : ℝ) * ‖u‖ :=
          Finset.sum_le_sum fun j _ ↦ abs_cell_le_card_mul_norm hδ (i, j)
      _ = (J : ℝ) * ((I * J : ℝ) * ‖u‖) := by simp
      _ ≤ (I * J : ℝ) * ((I * J : ℝ) * ‖u‖) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hI) (by positivity)
      _ = (I * J : ℝ) ^ 2 * ‖u‖ := by ring
  · calc |colMarginal δ j| ≤ ∑ i : Fin I, |δ (i, j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin I, (I * J : ℝ) * ‖u‖ :=
          Finset.sum_le_sum fun i _ ↦ abs_cell_le_card_mul_norm hδ (i, j)
      _ = (I : ℝ) * ((I * J : ℝ) * ‖u‖) := by simp
      _ ≤ (I * J : ℝ) * ((I * J : ℝ) * ‖u‖) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hJ) (by positivity)
      _ = (I * J : ℝ) ^ 2 * ‖u‖ := by ring

private lemma cell_norm_le_of_scaledEmpiricalDiff_lt {n : ℕ} (hn : 0 < n)
    {p : Fin I × Fin J → ℝ} (hp : IsJointProbTable p) {counts : Fin I × Fin J → ℕ}
    (hsum : ∑ c, counts c = n) {R : ℝ} (hR : ‖scaledEmpiricalDiff n p counts‖ < R) :
    ‖WithLp.toLp 2 (restrictCell (empiricalTable n counts - p))‖ < R / √(n : ℝ) ∧
      ∀ c, |empiricalTable n counts c - p c| ≤ (I * J : ℝ) * (R / √(n : ℝ)) := by
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hδ_sum : ∑ e, (empiricalTable n counts - p) e = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_empiricalTable hn hsum, hp.2, sub_self]
  have hsn : ‖scaledEmpiricalDiff n p counts‖ =
      √(n : ℝ) * ‖WithLp.toLp 2 (restrictCell (empiricalTable n counts - p))‖ := by
    rw [scaledEmpiricalDiff_def, norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
  have hd_lt : ‖WithLp.toLp 2 (restrictCell (empiricalTable n counts - p))‖ < R / √(n : ℝ) := by
    rw [lt_div_iff₀ hsqrt_pos, mul_comm, ← hsn]; exact hR
  exact ⟨hd_lt, fun c ↦ (abs_cell_le_card_mul_norm hδ_sum c).trans (by gcongr)⟩

end MultinomialCLT

section TheoremOne

variable {I J : ℕ} [NeZero I] [NeZero J]

private lemma abs_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} (hf0 : f 0 = 0) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' t) t ∧ |f' t| ≤ M) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M := by
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa [hf0] using hM
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht_pos
      (fun x hx ↦ (hf x ⟨hx.1, hx.2.trans ht.2⟩).1.continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf x ⟨hx.1.le, hx.2.le.trans ht.2⟩).1)
    rw [hf0, sub_zero, sub_zero] at hslope
    have hft : f t = f' ξ * t := (div_eq_iff ht_pos.ne').mp hslope.symm
    calc |f t| = |f' ξ| * t := by rw [hft, abs_mul, abs_of_pos ht_pos]
      _ ≤ M * 1 := mul_le_mul (hf ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩).2 ht.2 ht_pos.le hM
      _ = M := mul_one M

private lemma hasDerivAt_mul_log_affine {x₀ Δ t : ℝ} (hx : 0 < x₀ + t * Δ) :
    HasDerivAt (fun s ↦ (x₀ + s * Δ) * Real.log (x₀ + s * Δ))
      (Δ * Real.log (x₀ + t * Δ) + Δ) t := by
  have haff : HasDerivAt (fun s ↦ x₀ + s * Δ) Δ t := by
    simpa using ((hasDerivAt_id t).mul_const Δ).const_add x₀
  convert haff.mul (haff.log hx.ne') using 1; have hx' : x₀ + Δ * t ≠ 0 := by linarith
  field_simp [hx']

private lemma hasDerivAt_tableMI_line {p δ : Fin I × Fin J → ℝ} (hδ : ∑ c, δ c = 0)
    {t : ℝ} (ht : ∀ c, 0 < p c + t * δ c) :
    HasDerivAt (fun s ↦ tableMI (fun c ↦ p c + s * δ c))
      ((∑ c, δ c * Real.log (p c + t * δ c)) -
        (∑ i, rowMarginal δ i * Real.log (rowMarginal p i + t * rowMarginal δ i)) -
        (∑ j, colMarginal δ j * Real.log (colMarginal p j + t * colMarginal δ j))) t := by
  have hrow_aff (s : ℝ) (i : Fin I) :
      rowMarginal (fun c ↦ p c + s * δ c) i = rowMarginal p i + s * rowMarginal δ i := by
    simp [rowMarginal_def, Finset.sum_add_distrib, Finset.mul_sum]
  have hcol_aff (s : ℝ) (j : Fin J) :
      colMarginal (fun c ↦ p c + s * δ c) j = colMarginal p j + s * colMarginal δ j := by
    simp [colMarginal_def, Finset.sum_add_distrib, Finset.mul_sum]
  have hev : (fun s ↦ tableMI (fun c ↦ p c + s * δ c)) =ᶠ[nhds t]
      (fun s ↦ (∑ c, (p c + s * δ c) * Real.log (p c + s * δ c)) -
        (∑ i, (rowMarginal p i + s * rowMarginal δ i) *
          Real.log (rowMarginal p i + s * rowMarginal δ i)) -
        (∑ j, (colMarginal p j + s * colMarginal δ j) *
          Real.log (colMarginal p j + s * colMarginal δ j))) := by
    have hopen : IsOpen {s : ℝ | ∀ c, 0 < p c + s * δ c} := by
      have : {s : ℝ | ∀ c, 0 < p c + s * δ c} =
          ⋂ c : Fin I × Fin J, {s : ℝ | 0 < p c + s * δ c} := by ext s; simp
      rw [this]; exact isOpen_iInter_of_finite fun c ↦
        isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
    filter_upwards [hopen.mem_nhds ht] with s hs
    rw [tableMI_eq_sum_log_sub_marginals hs]; simp_rw [hrow_aff s, hcol_aff s]
  have hd_cell : HasDerivAt (fun s ↦ ∑ c, (p c + s * δ c) * Real.log (p c + s * δ c))
      (∑ c, (δ c * Real.log (p c + t * δ c) + δ c)) t := by
    convert HasDerivAt.sum fun c _ ↦ hasDerivAt_mul_log_affine (ht c) using 1; ext s; simp
  have hd_row : HasDerivAt (fun s ↦ ∑ i, (rowMarginal p i + s * rowMarginal δ i) *
        Real.log (rowMarginal p i + s * rowMarginal δ i))
      (∑ i, (rowMarginal δ i * Real.log (rowMarginal p i + t * rowMarginal δ i) +
        rowMarginal δ i)) t := by
    convert HasDerivAt.sum fun i _ ↦
      hasDerivAt_mul_log_affine (by rw [← hrow_aff]; exact rowMarginal_pos ht i) using 1
    ext s; simp
  have hd_col : HasDerivAt (fun s ↦ ∑ j, (colMarginal p j + s * colMarginal δ j) *
        Real.log (colMarginal p j + s * colMarginal δ j))
      (∑ j, (colMarginal δ j * Real.log (colMarginal p j + t * colMarginal δ j) +
        colMarginal δ j)) t := by
    convert HasDerivAt.sum fun j _ ↦
      hasDerivAt_mul_log_affine (by rw [← hcol_aff]; exact colMarginal_pos ht j) using 1
    ext s; simp
  refine ((hd_cell.sub hd_row).sub hd_col).congr_of_eventuallyEq hev |>.congr_deriv ?_
  simp only [Finset.sum_add_distrib, hδ, sum_rowMarginal, sum_colMarginal, add_zero]

private lemma hasDerivAt_sum_mul_log {κ : Type*} [Fintype κ] {a b : κ → ℝ} {t : ℝ}
    (ht : ∀ k, 0 < a k + t * b k) :
    HasDerivAt (fun s ↦ ∑ k : κ, b k * Real.log (a k + s * b k))
      (∑ k : κ, (b k) ^ 2 / (a k + t * b k)) t := by
  have hd : ∀ k ∈ (Finset.univ : Finset κ),
      HasDerivAt (fun s ↦ b k * Real.log (a k + s * b k)) ((b k) ^ 2 / (a k + t * b k)) t := by
    intro k _; have haff : HasDerivAt (fun s ↦ a k + s * b k) (b k) t := by
      simpa using ((hasDerivAt_id t).mul_const (b k)).const_add (a k)
    convert (haff.log (ht k).ne').const_mul (b k) using 1; ring
  convert HasDerivAt.sum hd using 1; ext s; simp

private lemma hasDerivAt_sum_sq_div {κ : Type*} [Fintype κ] {a b : κ → ℝ} {t : ℝ}
    (ht : ∀ k, a k + t * b k ≠ 0) :
    HasDerivAt (fun s ↦ ∑ k : κ, (b k) ^ 2 / (a k + s * b k))
      (∑ k : κ, -((b k) ^ 3) / (a k + t * b k) ^ 2) t := by
  have hd : ∀ k ∈ (Finset.univ : Finset κ),
      HasDerivAt (fun s ↦ (b k) ^ 2 / (a k + s * b k)) (-((b k) ^ 3) / (a k + t * b k) ^ 2) t := by
    intro k _; have haff : HasDerivAt (fun s ↦ a k + s * b k) (b k) t := by
      simpa using ((hasDerivAt_id t).mul_const (b k)).const_add (a k)
    convert (haff.inv (ht k)).const_mul ((b k) ^ 2) using 1
    · ext s; simp [div_eq_mul_inv]
    · ring
  convert HasDerivAt.sum hd using 1; ext s; simp

private lemma abs_sum_cube_div_aff_sq_le {κ : Type*} [Fintype κ] {a b : κ → ℝ} {t : ℝ}
    (ha : ∀ k, 0 < a k) (hseg : ∀ k, a k / 2 ≤ a k + t * b k) (B : ℝ) (hb : ∀ k, |b k| ≤ B) :
    |∑ k : κ, -((b k) ^ 3) / (a k + t * b k) ^ 2| ≤ 4 * B ^ 3 * ∑ k : κ, ((a k) ^ 2)⁻¹ := by
  calc |∑ k, -((b k) ^ 3) / (a k + t * b k) ^ 2|
      ≤ ∑ k, |-((b k) ^ 3) / (a k + t * b k) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, 4 * B ^ 3 * ((a k) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hpos : 0 < a k + t * b k := lt_of_lt_of_le (half_pos (ha k)) (hseg k)
        rw [abs_div, abs_neg, abs_pow, abs_pow, abs_of_pos hpos]
        have hden : (a k) ^ 2 / 4 ≤ (a k + t * b k) ^ 2 := by have := hseg k; nlinarith [ha k]
        have hnum : |b k| ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hb k) 3
        calc |b k| ^ 3 / (a k + t * b k) ^ 2 ≤ |b k| ^ 3 / ((a k) ^ 2 / 4) :=
              div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) 3) (by positivity [ha k]) hden
          _ = 4 * |b k| ^ 3 * ((a k) ^ 2)⁻¹ := by field_simp [(ha k).ne']
          _ ≤ 4 * B ^ 3 * ((a k) ^ 2)⁻¹ := by gcongr
    _ = 4 * B ^ 3 * ∑ k, ((a k) ^ 2)⁻¹ := by simp only [← Finset.mul_sum]

/-- **Cubic Taylor remainder bound around an independent strictly positive table**: for any
independent strictly positive probability table `p0`, there exists `C > 0` such that for every
table `p` with `∑ c, p c = 1` and `p0 c / 2 ≤ p c` for all `c`,
$$|\mathrm{MI}(\bm{p}) - \tfrac{1}{2}(\bm{p} - \bm{p}^0)^\top H\big|_{\bm{p}^0}
(\bm{p} - \bm{p}^0)| \le C \|\bm{p} - \bm{p}^0\|_2^3.$$ -/
theorem abs_tableMI_sub_half_inner_miHessian_le
    {p0 : Fin I × Fin J → ℝ} (hp0 : IsPosJointProbTable p0)
    (hind0 : ∀ c, p0 c = indepTable p0 c) :
    ∃ C > (0 : ℝ), ∀ {p : Fin I × Fin J → ℝ},
      ∑ c, p c = 1 → (∀ c, p0 c / 2 ≤ p c) →
      |tableMI p - (1 / 2) *
        ⟪WithLp.toLp 2 (restrictCell (p - p0)),
          (miHessian p0).toEuclideanLin (WithLp.toLp 2 (restrictCell (p - p0)))⟫| ≤
        C * ‖WithLp.toLp 2 (restrictCell (p - p0))‖ ^ 3 := by
  let C : ℝ := 4 * ((I * J : ℝ) ^ 3) * (∑ c : Fin I × Fin J, ((p0 c) ^ 2)⁻¹) +
    4 * ((I * J : ℝ) ^ 6) *
      ((∑ i : Fin I, ((rowMarginal p0 i) ^ 2)⁻¹) + (∑ j : Fin J, ((colMarginal p0 j) ^ 2)⁻¹))
  have hI : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr (NeZero.pos I)
  have hJ : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (NeZero.pos J); have hC_pos : 0 < C := by
    have hs1 : 0 < ∑ c : Fin I × Fin J, ((p0 c) ^ 2)⁻¹ :=
      Finset.sum_pos (fun c _ ↦ inv_pos.mpr (sq_pos_of_pos (hp0.1 c))) Finset.univ_nonempty
    have hs2 : 0 ≤ ∑ i : Fin I, ((rowMarginal p0 i) ^ 2)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
    have hs3 : 0 ≤ ∑ j : Fin J, ((colMarginal p0 j) ^ 2)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {p} hsum hlower ↦ ?_⟩
  let δ : Fin I × Fin J → ℝ := p - p0
  let u : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell δ)
  have hδ_sum : ∑ c, δ c = 0 := by
    simp only [δ, Pi.sub_apply, Finset.sum_sub_distrib, hsum, hp0.2, sub_self]
  have hpos_seg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (c : Fin I × Fin J) :
      p0 c / 2 ≤ p0 c + t * δ c := by
    have h1 : p0 c + t * δ c = (1 - t) * p0 c + t * p c := by simp [δ]; ring
    have h2 := add_le_add_right (mul_le_mul_of_nonneg_left (hlower c) ht.1) ((1 - t) * p0 c)
    rw [h1]; nlinarith [ht.2, hp0.1 c]
  have hrow_seg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin I) :
      rowMarginal p0 i / 2 ≤ rowMarginal p0 i + t * rowMarginal δ i := by
    have haff : rowMarginal p0 i + t * rowMarginal δ i =
        ∑ j : Fin J, (p0 (i, j) + t * δ (i, j)) := by
      simp [rowMarginal_def, Finset.sum_add_distrib, Finset.mul_sum]
    rw [haff, rowMarginal_def, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦ hpos_seg t ht (i, j)
  have hcol_seg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (j : Fin J) :
      colMarginal p0 j / 2 ≤ colMarginal p0 j + t * colMarginal δ j := by
    have haff : colMarginal p0 j + t * colMarginal δ j =
        ∑ i : Fin I, (p0 (i, j) + t * δ (i, j)) := by
      simp [colMarginal_def, Finset.sum_add_distrib, Finset.mul_sum]
    rw [haff, colMarginal_def, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ ↦ hpos_seg t ht (i, j)
  let g₀ : ℝ → ℝ := fun t ↦ tableMI (fun c ↦ p0 c + t * δ c)
  let g₁ : ℝ → ℝ := fun t ↦ (∑ c, δ c * Real.log (p0 c + t * δ c)) -
    (∑ i, rowMarginal δ i * Real.log (rowMarginal p0 i + t * rowMarginal δ i)) -
    (∑ j, colMarginal δ j * Real.log (colMarginal p0 j + t * colMarginal δ j))
  let g₂ : ℝ → ℝ := fun t ↦ (∑ c, (δ c) ^ 2 / (p0 c + t * δ c)) -
    (∑ i, (rowMarginal δ i) ^ 2 / (rowMarginal p0 i + t * rowMarginal δ i)) -
    (∑ j, (colMarginal δ j) ^ 2 / (colMarginal p0 j + t * colMarginal δ j))
  let g₃ : ℝ → ℝ := fun t ↦ (∑ c, -((δ c) ^ 3) / (p0 c + t * δ c) ^ 2) -
    (∑ i, -((rowMarginal δ i) ^ 3) / (rowMarginal p0 i + t * rowMarginal δ i) ^ 2) -
    (∑ j, -((colMarginal δ j) ^ 3) / (colMarginal p0 j + t * colMarginal δ j) ^ 2)
  obtain ⟨hrow_abs, hcol_abs⟩ := abs_marginal_le_card_sq_mul_norm hδ_sum
  let M : ℝ := C * ‖u‖ ^ 3
  have hM_nonneg : 0 ≤ M := mul_nonneg hC_pos.le (pow_nonneg (norm_nonneg u) 3)
  have hg₃_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₃ t| ≤ M := by
    intro t ht; let S1 := ∑ c, -((δ c) ^ 3) / (p0 c + t * δ c) ^ 2
    let S2 := ∑ i, -((rowMarginal δ i) ^ 3) / (rowMarginal p0 i + t * rowMarginal δ i) ^ 2
    let S3 := ∑ j, -((colMarginal δ j) ^ 3) / (colMarginal p0 j + t * colMarginal δ j) ^ 2
    have hb1 : |S1| ≤ 4 * ((I * J : ℝ) * ‖u‖) ^ 3 * ∑ c, ((p0 c) ^ 2)⁻¹ :=
      abs_sum_cube_div_aff_sq_le hp0.1 (hpos_seg t ht) _ (abs_cell_le_card_mul_norm hδ_sum)
    have hb2 : |S2| ≤ 4 * ((I * J : ℝ) ^ 2 * ‖u‖) ^ 3 * ∑ i, ((rowMarginal p0 i) ^ 2)⁻¹ :=
      abs_sum_cube_div_aff_sq_le (rowMarginal_pos hp0.1) (hrow_seg t ht) _ hrow_abs
    have hb3 : |S3| ≤ 4 * ((I * J : ℝ) ^ 2 * ‖u‖) ^ 3 * ∑ j, ((colMarginal p0 j) ^ 2)⁻¹ :=
      abs_sum_cube_div_aff_sq_le (colMarginal_pos hp0.1) (hcol_seg t ht) _ hcol_abs
    have htri : |S1 - S2 - S3| ≤ |S1| + |S2| + |S3| := by
      calc |S1 - S2 - S3| ≤ |S1 - S2| + |S3| := by simpa using abs_sub_le (S1 - S2) 0 S3
        _ ≤ (|S1| + |S2|) + |S3| := add_le_add_left (by simpa using abs_sub_le S1 0 S2) |S3|
    have hM_eq : 4 * ((I * J : ℝ) * ‖u‖) ^ 3 * (∑ c, ((p0 c) ^ 2)⁻¹) +
        4 * ((I * J : ℝ) ^ 2 * ‖u‖) ^ 3 * (∑ i, ((rowMarginal p0 i) ^ 2)⁻¹) +
        4 * ((I * J : ℝ) ^ 2 * ‖u‖) ^ 3 * (∑ j, ((colMarginal p0 j) ^ 2)⁻¹) = M := by
      dsimp only [M, C]; ring
    change |S1 - S2 - S3| ≤ M; linarith
  have hstep2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₂ t - g₂ 0| ≤ M :=
    @abs_le_of_hasDerivAt_bound (fun t ↦ g₂ t - g₂ 0) g₃ (sub_self _) M hM_nonneg fun t ht ↦
      ⟨(((hasDerivAt_sum_sq_div fun c ↦
          (lt_of_lt_of_le (half_pos (hp0.1 c)) (hpos_seg t ht c)).ne').sub
          (hasDerivAt_sum_sq_div fun i ↦
            (lt_of_lt_of_le (half_pos (rowMarginal_pos hp0.1 i)) (hrow_seg t ht i)).ne')).sub
        (hasDerivAt_sum_sq_div fun j ↦
          (lt_of_lt_of_le (half_pos (colMarginal_pos hp0.1 j)) (hcol_seg t ht j)).ne')).sub_const _,
        hg₃_bound t ht⟩
  have hg₁_zero : g₁ 0 = 0 := by
    dsimp only [g₁]; have hterm (c : Fin I × Fin J) : δ c * Real.log (p0 c + 0 * δ c) =
        δ c * Real.log (rowMarginal p0 c.1) + δ c * Real.log (colMarginal p0 c.2) := by
      rw [zero_mul, add_zero, hind0 c, indepTable_def,
        Real.log_mul (rowMarginal_pos hp0.1 c.1).ne' (colMarginal_pos hp0.1 c.2).ne', mul_add]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : ∑ c : Fin I × Fin J, δ c * Real.log (rowMarginal p0 c.1) =
        ∑ i : Fin I, rowMarginal δ i * Real.log (rowMarginal p0 i + 0 * rowMarginal δ i) := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [rowMarginal_def, Finset.sum_mul]
    have hs2 : ∑ c : Fin I × Fin J, δ c * Real.log (colMarginal p0 c.2) =
        ∑ j : Fin J, colMarginal δ j * Real.log (colMarginal p0 j + 0 * colMarginal δ j) := by
      rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [colMarginal_def, Finset.sum_mul]
    rw [hs1, hs2]; ring
  have hstep1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₁ t - g₂ 0 * t| ≤ M :=
    @abs_le_of_hasDerivAt_bound (fun t ↦ g₁ t - g₂ 0 * t) (fun t ↦ g₂ t - g₂ 0)
      (by rw [hg₁_zero, mul_zero, sub_zero]) M hM_nonneg fun t ht ↦ by
      refine ⟨?_, hstep2 t ht⟩
      have hd1 := ((hasDerivAt_sum_mul_log fun c ↦
          lt_of_lt_of_le (half_pos (hp0.1 c)) (hpos_seg t ht c)).sub
        (hasDerivAt_sum_mul_log fun i ↦
          lt_of_lt_of_le (half_pos (rowMarginal_pos hp0.1 i)) (hrow_seg t ht i))).sub
        (hasDerivAt_sum_mul_log fun j ↦
          lt_of_lt_of_le (half_pos (colMarginal_pos hp0.1 j)) (hcol_seg t ht j))
      convert hd1.sub ((hasDerivAt_id t).const_mul (g₂ 0)) using 1
      · ext s; simp [g₁]
      · simp [g₂]
  have hg₀_zero : g₀ 0 = 0 := by simpa [g₀] using (tableMI_eq_zero_iff hp0).mpr hind0
  have hg₂_zero : g₂ 0 = ⟪u, (miHessian p0).toEuclideanLin u⟫ := by
    have hquad := inner_miHessian_eq hp0 (restrictCell δ)
    rw [tangentExtend_restrictCell hδ_sum] at hquad; simpa [g₂, u] using hquad.symm
  have hstep0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g₀ t - (1 / 2) * g₂ 0 * t ^ 2| ≤ M :=
    @abs_le_of_hasDerivAt_bound (fun t ↦ g₀ t - (1 / 2) * g₂ 0 * t ^ 2) (fun t ↦ g₁ t - g₂ 0 * t)
      (by simp [hg₀_zero]) M hM_nonneg fun t ht ↦ by
      refine ⟨?_, hstep1 t ht⟩
      have hquad : HasDerivAt (fun s : ℝ ↦ (1 / 2) * g₂ 0 * s ^ 2) (g₂ 0 * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul ((1 / 2) * g₂ 0)) using 1; ring
      exact (hasDerivAt_tableMI_line hδ_sum fun c ↦
        lt_of_lt_of_le (half_pos (hp0.1 c)) (hpos_seg t ht c)).sub hquad
  have hfinal := hstep0 1 ⟨zero_le_one, le_rfl⟩; have hg₀_one : g₀ 1 = tableMI p := by
    have h1 : (fun c ↦ p0 c + 1 * δ c) = p := by ext c; simp [δ]
    dsimp only [g₀]; rw [h1]
  rw [hg₀_one, hg₂_zero, one_pow, mul_one] at hfinal; simpa [M, u, δ] using hfinal

/-- **Convergence in probability of $2n\,\mathrm{MI}(\hat{\bm{p}}_n) - B_n \to 0$**
(Section 2, Theorem 1, `\label{eq:MI2order2}`). -/
theorem tendsto_multinomialMeasure_abs_two_mul_tableMI_sub_quadFormStat_ge
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦ (multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2)).real
      {counts | ε ≤ |2 * (n : ℝ) * tableMI (empiricalTable n counts) -
        quadFormStat n p counts|}) atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := abs_tableMI_sub_half_inner_miHessian_le hp hind
  let pMin : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun c _ ↦ hp.1 c
  have hpMin_le (c : Fin I × Fin J) : pMin ≤ p c := Finset.inf'_le p (Finset.mem_univ c)
  refine tendsto_measureReal_event_of_bounded_diff hp.isJointProbTable fun R hR1 ↦ ?_
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hn⟩,
    tendsto_sqrt_natCast.eventually (eventually_gt_atTop ((I * J : ℝ) * R / (pMin / 2))),
    tendsto_sqrt_natCast.eventually (eventually_gt_atTop (2 * C * R ^ 3 / ε))]
    with n hn hB₁ hB₂ counts hsum_n hnorm_lt hcounts
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨hd_lt, hcell_le⟩ :=
    cell_norm_le_of_scaledEmpiricalDiff_lt hn hp.isJointProbTable hsum_n hnorm_lt
  let pHat := empiricalTable n counts
  let d : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell (pHat - p))
  have hlower : ∀ c, p c / 2 ≤ pHat c := fun c ↦ by
    have hlt_half : (I * J : ℝ) * (R / √(n : ℝ)) < pMin / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hsqrt_pos]
      have := (div_lt_iff₀ (half_pos hpMin_pos)).mp hB₁; linarith
    have habs := abs_lt.mp ((hcell_le c).trans_lt hlt_half); linarith [hpMin_le c]
  have hrem := hC (sum_empiricalTable hn hsum_n) hlower; have h2n :
      |2 * (n : ℝ) * tableMI pHat - quadFormStat n p counts| =
        2 * (n : ℝ) * |tableMI pHat - (1 / 2) * ⟪d, (miHessian p).toEuclideanLin d⟫| := by
    have heq : 2 * (n : ℝ) * tableMI pHat - quadFormStat n p counts =
        (2 * (n : ℝ)) * (tableMI pHat - (1 / 2) * ⟪d, (miHessian p).toEuclideanLin d⟫) := by
      rw [quadFormStat_def]; dsimp only [pHat, d]; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  have hn_sq : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  have hcancel : 2 * (n : ℝ) * (C * (R / √(n : ℝ)) ^ 3) = 2 * C * R ^ 3 / √(n : ℝ) := by
    rw [div_pow, show √(n : ℝ) ^ 3 = √(n : ℝ) ^ 2 * √(n : ℝ) by ring, ← hn_sq]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)), hsqrt_pos.ne']
  have hbound : |2 * (n : ℝ) * tableMI pHat - quadFormStat n p counts| < ε := by
    rw [h2n]
    calc 2 * (n : ℝ) * |tableMI pHat - (1 / 2) * ⟪d, (miHessian p).toEuclideanLin d⟫|
        ≤ 2 * (n : ℝ) * (C * ‖d‖ ^ 3) := by gcongr
      _ ≤ 2 * (n : ℝ) * (C * (R / √(n : ℝ)) ^ 3) := by gcongr
      _ = 2 * C * R ^ 3 / √(n : ℝ) := hcancel
      _ < ε := by rw [div_lt_iff₀ hsqrt_pos]; have := (div_lt_iff₀ hε).mp hB₂; linarith
  exact not_le_of_gt hbound hcounts

/-- Convergence in measure of $2n\,\mathrm{MI}(\hat{\bm{p}}_n) - B_n \to 0$ on the infinite
i.i.d. categorical sample space. -/
theorem tendstoInMeasure_two_mul_tableMI_sub_quadFormStat
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) :
    TendstoInMeasure
      (Measure.infinitePi fun _ : ℕ ↦
        categoricalMeasure (toStdSimplex p hp.isJointProbTable.1 hp.2))
      (fun (n : ℕ) (ω : ℕ → Fin I × Fin J) ↦
        2 * (n : ℝ) * tableMI (empiricalTable n (prefixCellCounts n ω)) -
          quadFormStat n p (prefixCellCounts n ω))
      atTop 0 := by
  intro ε hε; rcases eq_or_ne ε ⊤ with rfl | hε_top
  · simp
  · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    have hlim := (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_multinomialMeasure_abs_two_mul_tableMI_sub_quadFormStat_ge hp hind hε_pos)
    rw [ENNReal.ofReal_zero] at hlim; refine hlim.congr fun n ↦ ?_
    have hedist (x : ℝ) : (ε ≤ edist x 0) ↔ (ε.toReal ≤ |x|) := by
      rw [edist_dist, Real.dist_eq, sub_zero]
      calc ε ≤ ENNReal.ofReal |x| ↔ ENNReal.ofReal ε.toReal ≤ ENNReal.ofReal |x| := by
            rw [ENNReal.ofReal_toReal hε_top]
        _ ↔ ε.toReal ≤ |x| := ENNReal.ofReal_le_ofReal_iff (abs_nonneg x)
    simp only [Function.comp_apply, Pi.zero_apply, hedist, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [← map_prefixCellCounts_infinitePi n hp.isJointProbTable,
      Measure.map_apply (measurable_prefixCellCounts n)
        (measurableSet_le measurable_const (measurable_of_countable _))]; rfl

/-- **Asymptotic weighted chi-square limit of $B_n$** (Section 2, Theorem 1):
$B_n \xrightarrow{d} \sum_{j=1}^{IJ - 1} \lambda_j W_j$, where $W_j \stackrel{\mathrm{i.i.d.}}{\sim}
\chi^2_1$ and $\lambda_j$ are the eigenvalues of $\Sigma^{1/2} H \Sigma^{1/2}$. -/
theorem tendstoInDistribution_quadFormStat_weightedChiSq
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p) :
    let B := CFC.sqrt (multinomialCovMatrix p) * miHessian p * CFC.sqrt (multinomialCovMatrix p)
    let hB : B.IsHermitian :=
      Matrix.isHermitian_sqrt_mul_mul_sqrt _
        (Matrix.isHermitian_iff_isSymm.mpr (isSymm_miHessian p))
    TendstoInDistribution (fun (n : ℕ) counts ↦ quadFormStat n p counts) atTop
      (fun w : ReducedCell I J → ℝ ↦ ∑ j : ReducedCell I J, hB.eigenvalues j * w j)
      (fun n ↦ multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2))
      (Measure.pi fun _ : ReducedCell I J ↦ chiSquaredMeasure 1) := by
  intro B hB; let S := multinomialCovMatrix p; let H := miHessian p
  let g : EuclideanSpace ℝ (ReducedCell I J) → ℝ := fun x ↦ ⟪x, H.toEuclideanLin x⟫
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hclt := (tendstoInDistribution_scaledEmpiricalDiff_multivariateGaussian
    hp.isJointProbTable (HasLaw.id (μ := multivariateGaussian 0 S))).continuous_comp hg_cont
  have hcomp (n : ℕ) (counts : Fin I × Fin J → ℕ) :
      g (scaledEmpiricalDiff n p counts) = quadFormStat n p counts := by
    dsimp only [g]; rw [scaledEmpiricalDiff_def, quadFormStat_def, map_smul,
      real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hclt' : TendstoInDistribution (fun (n : ℕ) counts ↦ quadFormStat n p counts) atTop g
      (fun n ↦ multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2))
      (multivariateGaussian 0 S) := by
    simpa only [Function.comp_def, id_eq, hcomp] using hclt
  let _ (r : ReducedCell I J) : SigmaFinite ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ x ^ 2)) := by
    rw [TauCeti.Probability.gaussianReal_map_sq]; infer_instance
  have hlaw_eq : (multivariateGaussian 0 S).map g =
      (Measure.pi fun _ : ReducedCell I J ↦ chiSquaredMeasure 1).map
        (fun w : ReducedCell I J → ℝ ↦ ∑ j : ReducedCell I J, hB.eigenvalues j * w j) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
      Measure.map_map hg_cont.measurable (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).measurable]
    have hg_sqrt : g ∘ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) =
        fun x : EuclideanSpace ℝ (ReducedCell I J) ↦ ⟪x, B.toEuclideanLin x⟫ :=
      funext fun x ↦ Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S H x
    rw [hg_sqrt, ProbabilityTheory.stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hg_eig :
        (fun x : EuclideanSpace ℝ (ReducedCell I J) ↦ ⟪x, B.toEuclideanLin x⟫) ∘
          (fun c : ReducedCell I J → ℝ ↦ ∑ j, c j • hB.eigenvectorBasis j) =
          fun c : ReducedCell I J → ℝ ↦ ∑ j, hB.eigenvalues j * c j ^ 2 := by
      ext c
      simpa [Real.norm_eq_abs, sq_abs] using hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    rw [hg_eig]; have hpi_sq : (Measure.pi fun _ : ReducedCell I J ↦ chiSquaredMeasure 1) =
        (Measure.pi fun _ : ReducedCell I J ↦ gaussianReal (0 : ℝ) 1).map
          (fun (c : ReducedCell I J → ℝ) j ↦ c j ^ 2) := by
      simp only [← TauCeti.Probability.gaussianReal_map_sq]
      exact (Measure.pi_map_pi fun _ ↦ (measurable_id.pow_const 2).aemeasurable).symm
    rw [hpi_sq, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have hmeas_w : AEMeasurable
      (fun w : ReducedCell I J → ℝ ↦ ∑ j : ReducedCell I J, hB.eigenvalues j * w j)
      (Measure.pi fun _ : ReducedCell I J ↦ chiSquaredMeasure 1) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)).aemeasurable
  exact (ProbabilityTheory.tendstoInDistribution_congr_target_law hg_cont.aemeasurable
    hmeas_w hlaw_eq).mp hclt'

/-- **Asymptotic weighted chi-square limit of $2n\,\mathrm{MI}(\hat{\bm{p}}_n)$**
(Section 2, Theorem 1, `\label{eq:MI2order2}`). -/
theorem tendstoInDistribution_two_mul_tableMI_weightedChiSq
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) :
    let B := CFC.sqrt (multinomialCovMatrix p) * miHessian p * CFC.sqrt (multinomialCovMatrix p)
    let hB : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt _
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_miHessian p))
    TendstoInDistribution (fun (n : ℕ) counts ↦ 2 * (n : ℝ) * tableMI (empiricalTable n counts))
      atTop (fun w : ReducedCell I J → ℝ ↦ ∑ j : ReducedCell I J, hB.eigenvalues j * w j)
      (fun n ↦ multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2))
      (Measure.pi fun _ : ReducedCell I J ↦ chiSquaredMeasure 1) := by
  intro B hB; refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_quadFormStat_weightedChiSq hp)
    (fun _ ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
  simpa only [Real.dist_eq, abs_sub_comm] using
    tendsto_multinomialMeasure_abs_two_mul_tableMI_sub_quadFormStat_ge hp hind hε

/-- **Bundled Theorem 1 (`\label{eq:MI2order2}`)**: second-order stochastic expansion, asymptotic
weighted chi-square distribution, exact finite-sample expectation, and $O(n^{-1})$ variance rate
for $2n\,\mathrm{MI}(\hat{\bm{p}}_n)$ and $B_n$. -/
theorem mutualInfo_second_order_expansion
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) :
    let B := CFC.sqrt (multinomialCovMatrix p) * miHessian p * CFC.sqrt (multinomialCovMatrix p)
    let hB : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt _
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_miHessian p))
    let P := fun n ↦ multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2)
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {counts | ε ≤ |2 * (n : ℝ) * tableMI (empiricalTable n counts) -
        quadFormStat n p counts|}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun (n : ℕ) counts ↦ quadFormStat n p counts) atTop
      (fun w : ReducedCell I J → ℝ ↦ ∑ j : ReducedCell I J, hB.eigenvalues j * w j)
      P (Measure.pi fun _ : ReducedCell I J ↦ chiSquaredMeasure 1) ∧
    TendstoInDistribution (fun (n : ℕ) counts ↦ 2 * (n : ℝ) * tableMI (empiricalTable n counts))
      atTop (fun w : ReducedCell I J → ℝ ↦ ∑ j : ReducedCell I J, hB.eigenvalues j * w j)
      P (Measure.pi fun _ : ReducedCell I J ↦ chiSquaredMeasure 1) ∧
    (∀ n : ℕ, 0 < n →
      ∫ counts, quadFormStat n p counts ∂P n = (miHessian p * multinomialCovMatrix p).trace) ∧
    ((fun n ↦ Var[quadFormStat n p; P n] -
      2 * (miHessian p * multinomialCovMatrix p * miHessian p *
        multinomialCovMatrix p).trace) =O[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹) :=
  ⟨fun _ hε ↦ tendsto_multinomialMeasure_abs_two_mul_tableMI_sub_quadFormStat_ge hp hind hε,
    tendstoInDistribution_quadFormStat_weightedChiSq hp,
    tendstoInDistribution_two_mul_tableMI_weightedChiSq hp hind,
    fun _ hn ↦ integral_quadFormStat_eq_trace hn hp.isJointProbTable,
    isBigO_variance_quadFormStat_sub hp.isJointProbTable⟩

end TheoremOne

section NullAsymptoticsAndPearsonEquivalence

variable {I J : ℕ} [NeZero I] [NeZero J]

/-- **Null $\chi^2_{(I-1)(J-1)}$ limit of $2n\,\mathrm{MI}(\hat{\bm{p}}_n)$** (Section 3):
under independence $H_0$, $2n\,\mathrm{MI}(\hat{\bm{p}}_n) \xrightarrow{d} \chi^2_{(I-1)(J-1)}$. -/
theorem tendstoInDistribution_two_mul_tableMI_chiSquared
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) :
    TendstoInDistribution
      (fun (n : ℕ) counts ↦ 2 * (n : ℝ) * tableMI (empiricalTable n counts)) atTop id
      (fun n ↦ multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2))
      (chiSquaredMeasure (((I - 1) * (J - 1) : ℕ) : ℝ)) := by
  classical
  let B := CFC.sqrt (multinomialCovMatrix p) * miHessian p * CFC.sqrt (multinomialCovMatrix p)
  let hB : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt _
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_miHessian p))
  let S := Finset.univ.filter fun j : ReducedCell I J ↦ hB.eigenvalues j = 1
  have hS_card : Fintype.card S = (I - 1) * (J - 1) := by
    rw [Fintype.card_coe]; exact card_filter_eigenvalues_sandwich_eq hp hind hB
  let μ := Measure.pi fun _ : ReducedCell I J ↦ chiSquaredMeasure 1
  let W : (ReducedCell I J → ℝ) → ℝ := fun w ↦ ∑ j : ReducedCell I J, hB.eigenvalues j * w j
  have hW_eq (w : ReducedCell I J → ℝ) : W w = ∑ s : S, w s.1 := by
    dsimp only [W]; have hsplit : ∑ j : ReducedCell I J, hB.eigenvalues j * w j =
        ∑ j : ReducedCell I J, if hB.eigenvalues j = 1 then w j else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rcases eigenvalues_sandwich_miHessian_eq_zero_or_one hp hind hB j with h | h <;> simp [h]
    rw [hsplit, ← Finset.sum_filter, ← Finset.sum_coe_sort]
  have hproj_law : μ.map (fun w (s : S) ↦ w s.1) = Measure.pi fun _ : S ↦ chiSquaredMeasure 1 := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi ht)]
    have hpre : (fun w (s : S) ↦ w s.1) ⁻¹' (Set.univ.pi t) =
        Set.univ.pi (fun j : ReducedCell I J ↦ if hj : j ∈ S then t ⟨j, hj⟩ else Set.univ) := by
      ext w; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      refine ⟨fun hw j ↦ ?_, fun hw s ↦ by simpa [s.2] using hw s.1⟩
      split_ifs with hj
      · exact hw ⟨j, hj⟩
      · trivial
    rw [hpre, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ S)]
    · exact (Finset.prod_bij (fun (s : S) _ ↦ s.1) (fun s _ ↦ s.2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
        (fun s _ ↦ by simp [s.2])).symm
    · intro j _ hj; simp [hj, measure_univ]
  let _ (s : S) : SigmaFinite ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ x ^ 2)) := by
    rw [TauCeti.Probability.gaussianReal_map_sq]; infer_instance
  have hpi_gauss : (Measure.pi fun _ : S ↦ chiSquaredMeasure 1) =
      (Measure.pi fun _ : S ↦ gaussianReal (0 : ℝ) 1).map (fun (y : S → ℝ) s ↦ y s ^ 2) := by
    simp only [← TauCeti.Probability.gaussianReal_map_sq]
    exact (Measure.pi_map_pi fun _ ↦ (measurable_id.pow_const 2).aemeasurable).symm
  have hindep_g : iIndepFun (fun (s : S) (y : S → ℝ) ↦ y s)
      (Measure.pi fun _ : S ↦ gaussianReal (0 : ℝ) 1) :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hlaw_g (s : S) : HasLaw (fun y : S → ℝ ↦ y s) (gaussianReal (0 : ℝ) 1)
      (Measure.pi fun _ : S ↦ gaussianReal (0 : ℝ) 1) :=
    ⟨(measurable_pi_apply s).aemeasurable, (measurePreserving_eval _ s).map_eq⟩
  have hmap_eq : μ.map W = (chiSquaredMeasure (((I - 1) * (J - 1) : ℕ) : ℝ)).map id := by
    have hcomp : W = (fun z : S → ℝ ↦ ∑ s : S, z s) ∘ (fun w (s : S) ↦ w s.1) := by
      ext w; exact hW_eq w
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hproj_law, hpi_gauss,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hsum_law := (TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep_g hlaw_g).map_eq
    rw [hS_card] at hsum_law; simpa [Function.comp_def] using hsum_law
  exact (ProbabilityTheory.tendstoInDistribution_congr_target_law (by fun_prop)
    aemeasurable_id hmap_eq).mp (tendstoInDistribution_two_mul_tableMI_weightedChiSq hp hind)

/-- **Asymptotic coverage $1 - \alpha$ of the mutual-information acceptance region $R_0$**
(Section 3, line 372): for $I, J > 1$ and $\alpha \in (0, 1)$, under independence $H_0$,
$\mathbb{P}_{H_0}(R_0) \to 1 - \alpha$ as $n \to \infty$. -/
theorem tendsto_measureReal_mem_miAcceptRegion
    {hI : 1 < I} {hJ : 1 < J} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) :
    Tendsto (fun (n : ℕ) ↦ (multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2)).real
      (miAcceptRegion I J α)) atTop (𝓝 (1 - α)) := by
  let q := toStdSimplex p hp.isJointProbTable.1 hp.2; let k : ℝ := (((I - 1) * (J - 1) : ℕ) : ℝ)
  have hk_pos : 0 < k := by
    dsimp only [k]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.sub_pos_of_lt hI) (Nat.sub_pos_of_lt hJ))
  have hcal := ProbabilityTheory.tendsto_measureReal_le_chiSquaredQuantile
    hk_pos hα₀ hα₁ (tendstoInDistribution_two_mul_tableMI_chiSquared hp hind)
    (HasLaw.id (μ := chiSquaredMeasure k))
  refine hcal.congr fun n ↦ ?_
  have hsum_zero : (multinomialMeasure n q) {counts | ∑ c, counts c ≠ n} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (measureReal_sum_counts_ne_eq_zero n hp.isJointProbTable)
  have hae : (fun counts : Fin I × Fin J → ℕ ↦
      2 * ((∑ c, counts c : ℕ) : ℝ) * tableMI (empiricalTable (∑ c, counts c) counts))
      =ᵐ[multinomialMeasure n q]
      (fun counts ↦ 2 * (n : ℝ) * tableMI (empiricalTable n counts)) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun counts (h : ¬ _) ↦ ?_) hsum_zero
    change ∑ c, counts c ≠ n; intro hsum; exact h (by simp [hsum])
  have hset_ae : (miAcceptRegion I J α : Set (Fin I × Fin J → ℕ)) =ᵐ[multinomialMeasure n q]
      {counts | 2 * (n : ℝ) * tableMI (empiricalTable n counts) ≤
        (chiSquaredMeasure k).quantile (1 - α)} := by
    filter_upwards [hae] with counts hc; simp only [mem_miAcceptRegion_iff, hc, k]
  exact measureReal_congr hset_ae.symm

private lemma inner_miHessian_tangent_rowCol_eq_zero
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c)
    {u : Fin I → ℝ} {v : Fin J → ℝ} (hu : ∑ i, u i = 0) (hv : ∑ j, v j = 0) :
    let w : Fin I × Fin J → ℝ := fun c ↦ u c.1 * colMarginal p c.2 + rowMarginal p c.1 * v c.2
    let z : EuclideanSpace ℝ (ReducedCell I J) := WithLp.toLp 2 (restrictCell w)
    ⟪z, (miHessian p).toEuclideanLin z⟫ = 0 := by
  intro w z; have hrow_p : ∑ i, rowMarginal p i = 1 := by rw [sum_rowMarginal, hp.2]
  have hcol_p : ∑ j, colMarginal p j = 1 := by rw [sum_colMarginal, hp.2]
  have hw_sum : ∑ c, w c = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hcol_p, mul_one, hv, mul_zero, hu,
      add_zero]
  have hrow_w (i : Fin I) : rowMarginal w i = u i := by
    simp [w, rowMarginal_def, Finset.sum_add_distrib, ← Finset.mul_sum, hcol_p, hv]
  have hcol_w (j : Fin J) : colMarginal w j = v j := by
    simp [w, colMarginal_def, Finset.sum_add_distrib, ← Finset.sum_mul, hrow_p, hu]
  have hquad := inner_miHessian_eq hp (restrictCell w); dsimp only at hquad
  rw [tangentExtend_restrictCell hw_sum,
    sum_sq_div_sub_marginals_eq_sum_residual_sq hp hind hw_sum] at hquad
  change ⟪z, (miHessian p).toEuclideanLin z⟫ = _ at hquad; rw [hquad]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hres : w c - (rowMarginal w c.1 / rowMarginal p c.1 +
      colMarginal w c.2 / colMarginal p c.2) * p c = 0 := by
    rw [hrow_w, hcol_w, hind c, indepTable_def]
    have hri : rowMarginal p c.1 ≠ 0 := (rowMarginal_pos hp.1 c.1).ne'
    have hcj : colMarginal p c.2 ≠ 0 := (colMarginal_pos hp.1 c.2).ne'
    dsimp only [w]; field_simp [hri, hcj]; ring
  rw [hres, zero_pow two_ne_zero, zero_div]

private lemma inner_miHessian_symm {p : Fin I × Fin J → ℝ}
    (a b : EuclideanSpace ℝ (ReducedCell I J)) :
    ⟪a, (miHessian p).toEuclideanLin b⟫ = ⟪b, (miHessian p).toEuclideanLin a⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(isSymm_miHessian p).apply i j]; ring

private lemma inner_miHessian_eq_zero_right
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c)
    {u : EuclideanSpace ℝ (ReducedCell I J)}
    (hu : ⟪u, (miHessian p).toEuclideanLin u⟫ = 0)
    (x : EuclideanSpace ℝ (ReducedCell I J)) :
    ⟪x, (miHessian p).toEuclideanLin u⟫ = 0 := by
  have hnonneg (z : EuclideanSpace ℝ (ReducedCell I J)) :
      0 ≤ ⟪z, (miHessian p).toEuclideanLin z⟫ := by
    have hq := inner_miHessian_eq hp z.ofLp; dsimp only at hq
    rw [sum_sq_div_sub_marginals_eq_sum_residual_sq hp hind (sum_affineLift 0 z.ofLp)] at hq
    change ⟪z, (miHessian p).toEuclideanLin z⟫ = _ at hq
    rw [hq]; exact Finset.sum_nonneg fun c _ ↦ div_nonneg (sq_nonneg _) (hp.1 c).le
  by_contra hne
  let c : ℝ := ⟪x, (miHessian p).toEuclideanLin u⟫
  let t : ℝ := -(⟪x, (miHessian p).toEuclideanLin x⟫ + 1) / (2 * c)
  have hquad := hnonneg (x + t • u)
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hu, inner_miHessian_symm u x] at hquad
  have hcalc : ⟪x, (miHessian p).toEuclideanLin x⟫ + t * c + (t * c + t * (t * 0)) = -1 := by
    dsimp only [t, c]; field_simp [hne]; ring
  linarith

private lemma continuousAt_miHessian
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p) :
    ContinuousAt (miHessian (I := I) (J := J)) p := by
  have hsum {κ : Type} (s : Finset κ) (f : κ → (Fin I × Fin J → ℝ) → ℝ)
      (hf : ∀ k ∈ s, ContinuousAt (f k) p) : ContinuousAt (fun q ↦ ∑ k ∈ s, f k q) p := by
    classical induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert k s hk ih =>
      have h1 : (fun q ↦ ∑ x ∈ insert k s, f x q) = fun q ↦ f k q + ∑ x ∈ s, f x q := by
        ext q; exact Finset.sum_insert hk
      rw [h1]; exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
  refine continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun b ↦ ?_
  have hpc (c : Fin I × Fin J) : ContinuousAt (fun q : Fin I × Fin J → ℝ ↦ q c) p :=
    (continuous_apply c).continuousAt
  have hrow (i : Fin I) : ContinuousAt (fun q : Fin I × Fin J → ℝ ↦ rowMarginal q i) p :=
    hsum Finset.univ _ fun j _ ↦ hpc (i, j)
  have hcol (j : Fin J) : ContinuousAt (fun q : Fin I × Fin J → ℝ ↦ colMarginal q j) p :=
    hsum Finset.univ _ fun i _ ↦ hpc (i, j)
  have hA : ContinuousAt (fun q : Fin I × Fin J → ℝ ↦ hessianA q a b) p := by
    simp only [hessianA_apply]; refine (ContinuousAt.sub ?_ ?_).sub ?_
    · split_ifs
      · exact (hpc a.1).inv₀ (hp.1 a.1).ne'
      · exact continuousAt_const
    · split_ifs
      · exact (hrow a.1.1).inv₀ (rowMarginal_pos hp.1 a.1.1).ne'
      · exact continuousAt_const
    · split_ifs
      · exact (hcol a.1.2).inv₀ (colMarginal_pos hp.1 a.1.2).ne'
      · exact continuousAt_const
  have hB : ContinuousAt (fun q : Fin I × Fin J → ℝ ↦ hessianB q a b) p := by
    simp only [hessianB_apply]
    refine ((((hpc (lastCell I J)).inv₀ (hp.1 (lastCell I J)).ne').sub
      ((hrow (lastRow I)).inv₀ (rowMarginal_pos hp.1 (lastRow I)).ne')).sub
      ((hcol (lastCol J)).inv₀ (colMarginal_pos hp.1 (lastCol J)).ne')).add ?_ |>.add ?_
    · split_ifs
      · exact (hrow (lastRow I)).inv₀ (rowMarginal_pos hp.1 (lastRow I)).ne'
      · exact continuousAt_const
    · split_ifs
      · exact (hcol (lastCol J)).inv₀ (colMarginal_pos hp.1 (lastCol J)).ne'
      · exact continuousAt_const
  have hC : ContinuousAt (fun q : Fin I × Fin J → ℝ ↦ hessianC q a b) p := by
    simp only [hessianC_apply]; refine ContinuousAt.add ?_ ?_
    · split_ifs
      · exact (hrow (lastRow I)).inv₀ (rowMarginal_pos hp.1 (lastRow I)).ne'
      · exact continuousAt_const
    · split_ifs
      · exact (hcol (lastCol J)).inv₀ (colMarginal_pos hp.1 (lastCol J)).ne'
      · exact continuousAt_const
  have hABC : ContinuousAt (fun q ↦ hessianA q a b + hessianB q a b + hessianC q a b) p :=
    (hA.add hB).add hC
  simpa only [miHessian_def, Matrix.add_apply] using hABC

private def rowColTangentCLM (p : Fin I × Fin J → ℝ) :
    EuclideanSpace ℝ (ReducedCell I J) →L[ℝ] EuclideanSpace ℝ (ReducedCell I J) :=
  let wLin : (Fin I × Fin J → ℝ) → (Fin I × Fin J → ℝ) := fun δ c ↦
    rowMarginal δ c.1 * colMarginal p c.2 + rowMarginal p c.1 * colMarginal δ c.2
  { toFun := fun v ↦ WithLp.toLp 2 (restrictCell (wLin (tangentExtend v.ofLp)))
    map_add' := fun x y ↦ by
      have htan : tangentExtend (x + y).ofLp = tangentExtend x.ofLp + tangentExtend y.ofLp := by
        ext c
        change affineLift 0 (x + y).ofLp c = affineLift 0 x.ofLp c + affineLift 0 y.ofLp c
        by_cases hc : c = lastCell I J
        · subst hc
          rw [affineLift_lastCell, affineLift_lastCell, affineLift_lastCell]
          simp only [zero_sub, PiLp.add_apply, Finset.sum_add_distrib]
          ring
        · have hc' : (⟨c, hc⟩ : ReducedCell I J).1 = c := rfl
          rw [← hc', affineLift_coe, affineLift_coe, affineLift_coe]; rfl
      ext a; change wLin (tangentExtend (x + y).ofLp) a.1 =
        wLin (tangentExtend x.ofLp) a.1 + wLin (tangentExtend y.ofLp) a.1
      rw [htan]; simp only [wLin, Pi.add_apply, rowMarginal_def, colMarginal_def,
        Finset.sum_add_distrib]; ring
    map_smul' := fun r x ↦ by
      have htan : tangentExtend (r • x).ofLp = r • tangentExtend x.ofLp := by
        ext c
        change affineLift 0 (r • x).ofLp c = r * affineLift 0 x.ofLp c
        by_cases hc : c = lastCell I J
        · subst hc
          rw [affineLift_lastCell, affineLift_lastCell]
          simp only [zero_sub, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          ring
        · have hc' : (⟨c, hc⟩ : ReducedCell I J).1 = c := rfl
          rw [← hc', affineLift_coe, affineLift_coe]; rfl
      ext a; change wLin (tangentExtend (r • x).ofLp) a.1 = r * wLin (tangentExtend x.ofLp) a.1
      rw [htan]; simp only [wLin, Pi.smul_apply, smul_eq_mul, rowMarginal_def, colMarginal_def,
        ← Finset.mul_sum]; ring
    cont := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a ↦ ?_)
      have hc (c : Fin I × Fin J) :
          Continuous fun v : EuclideanSpace ℝ (ReducedCell I J) ↦ tangentExtend v.ofLp c := by
        by_cases hc : c = lastCell I J
        · subst hc; simp only [affineLift_lastCell]; fun_prop
        · have hcoe : (fun v : EuclideanSpace ℝ (ReducedCell I J) ↦ tangentExtend v.ofLp c) =
              fun v ↦ v.ofLp ⟨c, hc⟩ := funext fun v ↦ affineLift_coe 0 v.ofLp ⟨c, hc⟩
          rw [hcoe]; fun_prop
      dsimp only [wLin, restrictCell_apply, rowMarginal_def, colMarginal_def]; fun_prop }

private noncomputable def plugInScaledDiff (n : ℕ) (counts : Fin I × Fin J → ℕ) :
    EuclideanSpace ℝ (ReducedCell I J) :=
  (√(n : ℝ)) • WithLp.toLp 2
    (restrictCell (empiricalTable n counts - indepTable (empiricalTable n counts)))

private lemma tendsto_measureReal_abs_empiricalTable_sub_ge
    {p : Fin I × Fin J → ℝ} (hp : IsJointProbTable p)
    (c : Fin I × Fin J) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (multinomialMeasure n (toStdSimplex p hp.1 hp.2)).real
      {counts | δ ≤ |empiricalTable n counts c - p c|}) atTop (𝓝 0) := by
  refine tendsto_measureReal_event_of_bounded_diff hp fun R hR1 ↦ ?_
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hn⟩,
    tendsto_sqrt_natCast.eventually (eventually_gt_atTop ((I * J : ℝ) * R / δ))]
    with n hn hB counts hsum_n hnorm_lt hcounts
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨_, hcell_le⟩ := cell_norm_le_of_scaledEmpiricalDiff_lt hn hp hsum_n hnorm_lt
  have hlt : |empiricalTable n counts c - p c| < δ := by
    refine (hcell_le c).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hsqrt_pos]; have := (div_lt_iff₀ hδ).mp hB; linarith
  exact not_le_of_gt hlt hcounts

private lemma tendsto_measureReal_norm_plugInScaledDiff_sub_ge
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2)).real
      {counts | δ ≤ ‖plugInScaledDiff n counts -
        (scaledEmpiricalDiff n p counts - rowColTangentCLM p (scaledEmpiricalDiff n p counts))‖})
      atTop (𝓝 0) := by
  refine tendsto_measureReal_event_of_bounded_diff hp.isJointProbTable fun R hR1 ↦ ?_
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hn⟩,
    tendsto_sqrt_natCast.eventually (eventually_gt_atTop ((I * J : ℝ) ^ 5 * R ^ 2 / δ))]
    with n hn hB counts hsum_n hnorm_lt hcounts
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn); obtain ⟨hd_lt, _⟩ :=
    cell_norm_le_of_scaledEmpiricalDiff_lt hn hp.isJointProbTable hsum_n hnorm_lt
  let pHat := empiricalTable n counts; let Δ := pHat - p
  let d := WithLp.toLp 2 (restrictCell Δ); have hΔ_sum : ∑ c, Δ c = 0 := by
    simp only [Δ, pHat, Pi.sub_apply, Finset.sum_sub_distrib, sum_empiricalTable hn hsum_n,
      hp.2, sub_self]
  have htan : tangentExtend (scaledEmpiricalDiff n p counts).ofLp = fun c ↦ √(n : ℝ) * Δ c := by
    ext c
    have h1 : (scaledEmpiricalDiff n p counts).ofLp = restrictCell (fun e ↦ √(n : ℝ) * Δ e) := by
      ext r; simp [scaledEmpiricalDiff_def, Δ, pHat]
    rw [h1]; exact congr_fun (tangentExtend_restrictCell (by simp [← Finset.mul_sum, hΔ_sum])) c
  let Evec := plugInScaledDiff n counts -
    (scaledEmpiricalDiff n p counts - rowColTangentCLM p (scaledEmpiricalDiff n p counts))
  have hdiff_coord (r : ReducedCell I J) :
      Evec r = -(√(n : ℝ) * (rowMarginal Δ r.1.1 * colMarginal Δ r.1.2)) := by
    have hp_eq : p r.1 = rowMarginal p r.1.1 * colMarginal p r.1.2 := by
      rw [hind r.1, indepTable_def]
    simp only [Evec, plugInScaledDiff, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      restrictCell_apply, rowColTangentCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, htan, scaledEmpiricalDiff_apply]
    change √(n : ℝ) * (pHat r.1 - rowMarginal pHat r.1.1 * colMarginal pHat r.1.2) -
      (√(n : ℝ) * (pHat r.1 - p r.1) -
        (rowMarginal (fun c ↦ √(n : ℝ) * Δ c) r.1.1 * colMarginal p r.1.2 +
          rowMarginal p r.1.1 * colMarginal (fun c ↦ √(n : ℝ) * Δ c) r.1.2)) = _
    have hrm : rowMarginal (fun c ↦ √(n : ℝ) * Δ c) r.1.1 = √(n : ℝ) * rowMarginal Δ r.1.1 := by
      simp [rowMarginal_def, Finset.mul_sum]
    have hcm : colMarginal (fun c ↦ √(n : ℝ) * Δ c) r.1.2 = √(n : ℝ) * colMarginal Δ r.1.2 := by
      simp [colMarginal_def, Finset.mul_sum]
    have hrp : rowMarginal pHat r.1.1 = rowMarginal p r.1.1 + rowMarginal Δ r.1.1 := by
      simp [Δ, rowMarginal_def]
    have hcp : colMarginal pHat r.1.2 = colMarginal p r.1.2 + colMarginal Δ r.1.2 := by
      simp [Δ, colMarginal_def]
    rw [hrm, hcm, hrp, hcp, hp_eq]; ring
  obtain ⟨hrow_abs, hcol_abs⟩ := abs_marginal_le_card_sq_mul_norm hΔ_sum
  have hsq : ‖Evec‖ ^ 2 ≤ ((I * J : ℝ) ^ 5 * R ^ 2 / √(n : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (r : ReducedCell I J) : ‖Evec r‖ ^ 2 ≤ ((I * J : ℝ) ^ 4 * R ^ 2 / √(n : ℝ)) ^ 2 := by
      have hr_le : ‖Evec r‖ ≤ (I * J : ℝ) ^ 4 * R ^ 2 / √(n : ℝ) := by
        rw [hdiff_coord r, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
          abs_of_nonneg hsqrt_pos.le]
        calc √(n : ℝ) * (|rowMarginal Δ r.1.1| * |colMarginal Δ r.1.2|)
            ≤ √(n : ℝ) * (((I * J : ℝ) ^ 2 * ‖d‖) * ((I * J : ℝ) ^ 2 * ‖d‖)) := by
              gcongr
              · exact hrow_abs r.1.1
              · exact hcol_abs r.1.2
          _ ≤ √(n : ℝ) * (((I * J : ℝ) ^ 2 * (R / √(n : ℝ))) *
                ((I * J : ℝ) ^ 2 * (R / √(n : ℝ)))) := by gcongr
          _ = (I * J : ℝ) ^ 4 * R ^ 2 / √(n : ℝ) := by field_simp [hsqrt_pos.ne']
      exact sq_le_sq.mpr
        (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hr_le)
    have hIJ : (1 : ℝ) ≤ (I * J : ℝ) := by
      exact_mod_cast Nat.mul_pos (NeZero.pos I) (NeZero.pos J)
    calc ∑ r : ReducedCell I J, ‖Evec r‖ ^ 2
        ≤ ∑ _r : ReducedCell I J, ((I * J : ℝ) ^ 4 * R ^ 2 / √(n : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hterm r
      _ = (Fintype.card (ReducedCell I J) : ℝ) *
            ((I * J : ℝ) ^ 4 * R ^ 2 / √(n : ℝ)) ^ 2 := by simp
      _ ≤ (I * J : ℝ) ^ 2 * ((I * J : ℝ) ^ 4 * R ^ 2 / √(n : ℝ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [card_reducedCell]; have hsub' : ((I * J - 1 : ℕ) : ℝ) ≤ (I : ℝ) * (J : ℝ) := by
            simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le (I * J) 1)
          nlinarith
      _ = ((I * J : ℝ) ^ 5 * R ^ 2 / √(n : ℝ)) ^ 2 := by ring
  have hnorm_diff : ‖Evec‖ < δ := by
    refine (le_of_sq_le_sq hsq (by positivity)).trans_lt ?_
    rw [div_lt_iff₀ hsqrt_pos]; have := (div_lt_iff₀ hδ).mp hB; linarith
  exact not_le_of_gt hnorm_diff hcounts

/-- **Asymptotic equivalence $\chi_n^2 - B_n \xrightarrow{P} 0$ under independence**
(Section 3.1): Pearson's chi-square independence statistic and the second-order mutual
information quadratic form $B_n$ are asymptotically equivalent in probability under $H_0$. -/
theorem tendsto_multinomialMeasure_abs_pearsonChiSqStat_sub_quadFormStat_ge
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦ (multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2)).real
      {counts | ε ≤ |pearsonChiSqStat n counts - quadFormStat n p counts|}) atTop (𝓝 0) := by
  let P := fun n ↦ multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2)
  have hclt := tendstoInDistribution_scaledEmpiricalDiff_multivariateGaussian
    hp.isJointProbTable (HasLaw.id (μ := multivariateGaussian 0 (multinomialCovMatrix p)))
  let Ahat : ℕ → (Fin I × Fin J → ℕ) → Matrix (ReducedCell I J) (ReducedCell I J) ℝ :=
    fun n counts ↦ miHessian (indepTable (empiricalTable n counts))
  let Hlin := (miHessian p).toEuclideanLin; let L := rowColTangentCLM p
  let Qplug (n : ℕ) (counts : Fin I × Fin J → ℕ) : ℝ :=
    ⟪plugInScaledDiff n counts, (Ahat n counts).toEuclideanLin (plugInScaledDiff n counts)⟫
  let Qlim (n : ℕ) (counts : Fin I × Fin J → ℕ) : ℝ :=
    ⟪plugInScaledDiff n counts, Hlin (plugInScaledDiff n counts)⟫
  have hL_null (v : EuclideanSpace ℝ (ReducedCell I J)) : ⟪L v, Hlin (L v)⟫ = 0 := by
    have hsum_v : ∑ c, tangentExtend v.ofLp c = 0 := sum_affineLift 0 v.ofLp
    exact inner_miHessian_tangent_rowCol_eq_zero hp hind
      (by rw [sum_rowMarginal, hsum_v]) (by rw [sum_colMarginal, hsum_v])
  have hXplug_dist : TendstoInDistribution (plugInScaledDiff (I := I) (J := J)) atTop
      (fun x ↦ x - L x) P (multivariateGaussian 0 (multinomialCovMatrix p)) := by
    have hcont_sub : Continuous fun x : EuclideanSpace ℝ (ReducedCell I J) ↦ x - L x := by fun_prop
    refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge
      (hclt.continuous_comp (E := EuclideanSpace ℝ (ReducedCell I J)) hcont_sub)
      (fun _ ↦ (measurable_of_countable _).aemeasurable) fun δ hδ ↦ ?_
    simpa only [Function.comp_def, dist_eq_norm] using
      tendsto_measureReal_norm_plugInScaledDiff_sub_ge hp hind δ hδ
  have hAhat_tend : ∀ a b : ReducedCell I J, ∀ δ > (0 : ℝ),
      Tendsto (fun (n : ℕ) ↦ (P n).real {counts | δ ≤ |Ahat n counts a b - miHessian p a b|})
        atTop (𝓝 0) := by
    have hindep_cont : Continuous (indepTable (I := I) (J := J)) := by
      refine continuous_pi fun c ↦ ?_
      simp only [indepTable_def, rowMarginal_def, colMarginal_def]; fun_prop
    have hp_eq : indepTable p = p := funext fun c ↦ (hind c).symm
    have hab_cont (a b : ReducedCell I J) :
        ContinuousAt (fun q : Fin I × Fin J → ℝ ↦ miHessian (indepTable q) a b) p :=
      ((continuous_apply b).comp (continuous_apply a)).continuousAt.comp
        ((hp_eq ▸ continuousAt_miHessian hp).comp hindep_cont.continuousAt)
    intro a b δ hδ; rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨γ, hγ_pos, hγ⟩ := Metric.continuousAt_iff.mp (hab_cont a b) δ hδ
    have hsum_tend : Tendsto (fun (n : ℕ) ↦ ∑ c : Fin I × Fin J,
        (P n).real {counts | γ / 2 ≤ |empiricalTable n counts c - p c|}) atTop (𝓝 0) := by
      simpa only [Finset.sum_const, nsmul_zero] using tendsto_finsetSum Finset.univ fun c _ ↦
        tendsto_measureReal_abs_empiricalTable_sub_ge hp.isJointProbTable c (half_pos hγ_pos)
    filter_upwards [hsum_tend.eventually (gt_mem_nhds hη)] with n hn
    have hsub : {counts | δ ≤ |Ahat n counts a b - miHessian p a b|} ⊆
        ⋃ c : Fin I × Fin J, {counts | γ / 2 ≤ |empiricalTable n counts c - p c|} := by
      intro counts hcounts; simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hcounts ⊢
      by_contra! hlt
      have hdist : dist (empiricalTable n counts) p < γ := by
        rw [dist_pi_lt_iff hγ_pos]; intro c; rw [Real.dist_eq]
        exact (hlt c).trans (half_lt_self hγ_pos)
      have hval := hγ hdist; rw [hp_eq, Real.dist_eq] at hval; exact not_le_of_gt hval hcounts
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact ((measureReal_mono (μ := P n) hsub).trans (measureReal_iUnion_fintype_le _)).trans_lt hn
  have hpart1 : ∀ δ > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real
      {counts | δ ≤ |Qplug n counts - Qlim n counts|}) atTop (𝓝 0) := fun δ hδ ↦
    ProbabilityTheory.tendsto_measureReal_abs_inner_matrix_diff_ge hXplug_dist hAhat_tend hδ
  have hpart2 : ∀ δ > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real
      {counts | δ ≤ |Qlim n counts - quadFormStat n p counts|}) atTop (𝓝 0) := by
    intro δ hδ; rw [Metric.tendsto_nhds]; intro η hη; obtain ⟨R, hR1, hevR⟩ :=
      eventually_measureReal_norm_scaledEmpiricalDiff_ge_lt hp.isJointProbTable (half_pos hη)
    let Hnorm : ℝ := ∑ a : ReducedCell I J, ∑ b : ReducedCell I J, |miHessian p a b|
    let Lip : ℝ := (2 * (R + ‖L‖ * R) + 1) * (Hnorm + 1)
    have hLip_pos : 0 < Lip := by positivity
    filter_upwards [hevR,
      (tendsto_measureReal_norm_plugInScaledDiff_sub_ge hp hind (min 1 (δ / Lip))
        (lt_min zero_lt_one (div_pos hδ hLip_pos))).eventually (gt_mem_nhds (half_pos hη))]
      with n hiR hiX
    have hsub : {counts | δ ≤ |Qlim n counts - quadFormStat n p counts|} ⊆
        {counts | R ≤ ‖scaledEmpiricalDiff n p counts‖} ∪
          {counts | min 1 (δ / Lip) ≤ ‖plugInScaledDiff n counts -
            (scaledEmpiricalDiff n p counts - L (scaledEmpiricalDiff n p counts))‖} := by
      intro counts hcounts; by_contra hnot
      simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_le] at hnot
      obtain ⟨hY_lt, hE_lt⟩ := hnot
      let Y := scaledEmpiricalDiff n p counts
      let Y₀ := Y - L Y; let E := plugInScaledDiff n counts - Y₀
      have hY₀_quad : ⟪Y₀, Hlin Y₀⟫ = quadFormStat n p counts := by
        have hY_quad : ⟪Y, Hlin Y⟫ = quadFormStat n p counts := by
          dsimp only [Y, Hlin]; rw [scaledEmpiricalDiff_def, quadFormStat_def, map_smul,
            real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
            Real.mul_self_sqrt (Nat.cast_nonneg n)]
        have hL1 : ⟪Y, Hlin (L Y)⟫ = 0 := inner_miHessian_eq_zero_right hp hind (hL_null Y) Y
        have hL2 : ⟪L Y, Hlin Y⟫ = 0 := by rw [inner_miHessian_symm (L Y) Y, hL1]
        dsimp only [Y₀]; rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hL1, hL2,
          hL_null Y, hY_quad]; ring
      have hbilin (u v : EuclideanSpace ℝ (ReducedCell I J)) :
          |⟪u, Hlin v⟫| ≤ ‖u‖ * ‖v‖ * Hnorm := by
        have heq : ⟪u, Hlin v⟫ =
            ∑ a : ReducedCell I J, ∑ b : ReducedCell I J, u a * v b * miHessian p a b := by
          simp only [Hlin, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [heq, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u a)
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v b)
          (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      have hY₀_norm : ‖Y₀‖ ≤ R + ‖L‖ * R := (norm_sub_le Y (L Y)).trans (add_le_add hY_lt.le
        ((L.le_opNorm Y).trans (mul_le_mul_of_nonneg_left hY_lt.le (norm_nonneg L))))
      have hE_lt1 : ‖E‖ < 1 := hE_lt.trans_le (min_le_left _ _)
      have hE_lt2 : ‖E‖ < δ / Lip := hE_lt.trans_le (min_le_right _ _)
      have hHnorm_nn : 0 ≤ Hnorm :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hdiff_eq : Qlim n counts - quadFormStat n p counts =
          2 * ⟪Y₀, Hlin E⟫ + ⟪E, Hlin E⟫ := by
        have hX_eq : plugInScaledDiff n counts = Y₀ + E := by simp [E]
        dsimp only [Qlim]; rw [hX_eq, ← hY₀_quad, map_add, inner_add_left, inner_add_right,
          inner_add_right, inner_miHessian_symm E Y₀]; ring
      have hlt_δ : |Qlim n counts - quadFormStat n p counts| < δ := by
        rw [hdiff_eq]
        calc |2 * ⟪Y₀, Hlin E⟫ + ⟪E, Hlin E⟫| ≤ 2 * |⟪Y₀, Hlin E⟫| + |⟪E, Hlin E⟫| := by
              have h := abs_add_le (2 * ⟪Y₀, Hlin E⟫) ⟪E, Hlin E⟫
              rwa [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
          _ ≤ 2 * (‖Y₀‖ * ‖E‖ * Hnorm) + (‖E‖ * ‖E‖ * Hnorm) := by
              gcongr; exacts [hbilin Y₀ E, hbilin E E]
          _ ≤ 2 * ((R + ‖L‖ * R) * ‖E‖ * Hnorm) + (1 * ‖E‖ * Hnorm) := by gcongr
          _ = (2 * (R + ‖L‖ * R) + 1) * Hnorm * ‖E‖ := by ring
          _ ≤ Lip * ‖E‖ := by dsimp only [Lip]; nlinarith [norm_nonneg E]
          _ < Lip * (δ / Lip) := mul_lt_mul_of_pos_left hE_lt2 hLip_pos
          _ = δ := mul_div_cancel₀ δ hLip_pos.ne'
      exact not_le_of_gt hlt_δ hcounts
    have hm := (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith
  have hpart3 : ∀ δ > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real
      {counts | δ ≤ |pearsonChiSqStat n counts - Qplug n counts|}) atTop (𝓝 0) := by
    intro δ hδ; rw [Metric.tendsto_nhds]; intro η hη
    let pMin : ℝ := Finset.univ.inf' Finset.univ_nonempty p
    have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun c _ ↦ hp.1 c
    have hpMin_le (c : Fin I × Fin J) : pMin ≤ p c := Finset.inf'_le p (Finset.mem_univ c)
    have hsum_tend : Tendsto (fun (n : ℕ) ↦ ∑ c : Fin I × Fin J,
        (P n).real {counts | pMin / 2 ≤ |empiricalTable n counts c - p c|}) atTop (𝓝 0) := by
      simpa only [Finset.sum_const, nsmul_zero] using tendsto_finsetSum Finset.univ fun c _ ↦
        tendsto_measureReal_abs_empiricalTable_sub_ge hp.isJointProbTable c (half_pos hpMin_pos)
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hn⟩,
      hsum_tend.eventually (gt_mem_nhds hη)] with n hn hsum_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsub : {counts | δ ≤ |pearsonChiSqStat n counts - Qplug n counts|} ⊆
        {counts | ∑ c, counts c ≠ n} ∪
          ⋃ c : Fin I × Fin J, {counts | pMin / 2 ≤ |empiricalTable n counts c - p c|} := by
      intro cnt hcnt; by_contra hnot
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, not_or, not_ne_iff] at hnot
      obtain ⟨hsum_n, hpHat_lt⟩ := hnot; push Not at hpHat_lt
      have hpHat_pos (c : Fin I × Fin J) : 0 < empiricalTable n cnt c := by
        have habs := abs_lt.mp (hpHat_lt c); linarith [hpMin_le c]
      have hrow_cnt (i : Fin I) : 0 < rowCount cnt i := by
        have hpos_r : 0 < rowMarginal (empiricalTable n cnt) i := rowMarginal_pos hpHat_pos i
        rw [rowMarginal_empiricalTable, div_pos_iff_of_pos_right hn_pos] at hpos_r
        exact Nat.cast_pos.mp hpos_r
      have hcol_cnt (j : Fin J) : 0 < colCount cnt j := by
        have hpos_c : 0 < colMarginal (empiricalTable n cnt) j := colMarginal_pos hpHat_pos j
        rw [colMarginal_empiricalTable, div_pos_iff_of_pos_right hn_pos] at hpos_c
        exact Nat.cast_pos.mp hpos_c
      have heq_plug : pearsonChiSqStat n cnt = Qplug n cnt := by
        rw [← testStatTwoPlugIn_eq_pearsonChiSqStat hn hsum_n hrow_cnt hcol_cnt]
        dsimp only [Qplug, plugInScaledDiff, Ahat]; change (n : ℝ) * ⟪WithLp.toLp 2
            (restrictCell (empiricalTable n cnt - indepTable (empiricalTable n cnt))),
          (miHessian (indepTable (empiricalTable n cnt))).toEuclideanLin
            (WithLp.toLp 2
              (restrictCell (empiricalTable n cnt - indepTable (empiricalTable n cnt))))⟫ = _
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
          Real.mul_self_sqrt (Nat.cast_nonneg n)]
      have hcnt' : δ ≤ |pearsonChiSqStat n cnt - Qplug n cnt| := hcnt
      rw [heq_plug, sub_self, abs_zero] at hcnt'; linarith
    have hm := (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)
    have hunion := measureReal_iUnion_fintype_le (μ := P n)
      (fun c : Fin I × Fin J ↦ {counts | pMin / 2 ≤ |empiricalTable n counts c - p c|})
    rw [measureReal_sum_counts_ne_eq_zero n hp.isJointProbTable, zero_add] at hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith
  have h12 : ∀ δ > (0 : ℝ), Tendsto (fun n : ℕ ↦ (P n).real
      {counts | δ ≤ |Qplug n counts - quadFormStat n p counts|}) atTop (𝓝 0) :=
    fun _ hδ ↦ ProbabilityTheory.tendsto_measureReal_abs_sub_ge_trans hpart1
      (fun _ hγ ↦ by simpa only [abs_sub_comm] using hpart2 _ hγ) hδ
  exact ProbabilityTheory.tendsto_measureReal_abs_sub_ge_trans hpart3
    (fun _ hγ ↦ by simpa only [abs_sub_comm] using h12 _ hγ) hε

/-- **Convergence in probability of $2n\,\mathrm{MI}(\hat{\bm{p}}_n) - \chi_n^2 \to 0$
under independence** (Section 3.1). -/
theorem tendsto_multinomialMeasure_abs_two_mul_tableMI_sub_pearsonChiSqStat_ge
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun (n : ℕ) ↦ (multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2)).real
      {counts | ε ≤ |2 * (n : ℝ) * tableMI (empiricalTable n counts) -
        pearsonChiSqStat n counts|}) atTop (𝓝 0) :=
  ProbabilityTheory.tendsto_measureReal_abs_sub_ge_trans
    (fun _ hδ ↦ tendsto_multinomialMeasure_abs_two_mul_tableMI_sub_quadFormStat_ge hp hind hδ)
    (fun _ hδ ↦ tendsto_multinomialMeasure_abs_pearsonChiSqStat_sub_quadFormStat_ge hp hind hδ) hε

/-- **Null $\chi^2_{(I-1)(J-1)}$ limit of Pearson's chi-square statistic $\chi_n^2$**
(Section 3.1): under independence $H_0$, $\chi_n^2 \xrightarrow{d} \chi^2_{(I-1)(J-1)}$. -/
theorem tendstoInDistribution_pearsonChiSqStat_chiSquared
    {p : Fin I × Fin J → ℝ} (hp : IsPosJointProbTable p)
    (hind : ∀ c, p c = indepTable p c) :
    TendstoInDistribution (fun (n : ℕ) counts ↦ pearsonChiSqStat n counts) atTop id
      (fun n ↦ multinomialMeasure n (toStdSimplex p hp.isJointProbTable.1 hp.2))
      (chiSquaredMeasure (((I - 1) * (J - 1) : ℕ) : ℝ)) := by
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_two_mul_tableMI_chiSquared hp hind)
    (fun _ ↦ (measurable_of_countable _).aemeasurable) fun ε hε ↦ ?_
  simpa only [Real.dist_eq, abs_sub_comm] using
    tendsto_multinomialMeasure_abs_two_mul_tableMI_sub_pearsonChiSqStat_ge hp hind hε

end NullAsymptoticsAndPearsonEquivalence

section NonVacuityAndVarianceWitnesses

private def witnessTable : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 1 / 6
  | (0, 1) => 1 / 3
  | (1, 0) => 1 / 6
  | (1, 1) => 1 / 3

private lemma isPosJointProbTable_witnessTable : IsPosJointProbTable witnessTable := by
  refine ⟨fun c ↦ ?_, ?_⟩
  · fin_cases c <;> simp [witnessTable]
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two, witnessTable]; norm_num

private lemma witnessTable_eq_indepTable (c : Fin 2 × Fin 2) :
    witnessTable c = indepTable witnessTable c := by
  fin_cases c <;>
    simp [witnessTable, indepTable_def, rowMarginal_def, colMarginal_def, Fin.sum_univ_two] <;>
    norm_num

private lemma trace_miHessian_covMatrix_witnessTable :
    (miHessian witnessTable * multinomialCovMatrix witnessTable).trace = 1 := by
  rw [trace_miHessian_mul_covMatrix_eq isPosJointProbTable_witnessTable
    witnessTable_eq_indepTable]; norm_num

/-- **Intended-domain non-vacuity witness**: exhibits a concrete non-uniform $2 \times 2$
strictly positive independent probability table satisfying all hypotheses of Theorem 1 and
Section 3, with $\mathrm{MI}(\bm{p}) = 0$ and $\mathrm{tr}(H\Sigma) = 1$. -/
theorem exists_intended_domain_independence_witness :
    ∃ p : Fin 2 × Fin 2 → ℝ,
      IsPosJointProbTable p ∧
      (∀ c, p c = indepTable p c) ∧
      tableMI p = 0 ∧
      (miHessian p * multinomialCovMatrix p).trace = 1 ∧
      p (0, 0) ≠ p (0, 1) :=
  ⟨witnessTable, isPosJointProbTable_witnessTable, witnessTable_eq_indepTable,
    (tableMI_eq_zero_iff isPosJointProbTable_witnessTable).mpr witnessTable_eq_indepTable,
    trace_miHessian_covMatrix_witnessTable, by simp [witnessTable]⟩

/-- **Finite-sample variance rate witness**: exhibits a concrete $2 \times 2$ independent
strictly positive probability table with strictly nonzero fourth-cumulant variance remainder
`quadFormVarRem p ≠ 0`, confirming that $\mathrm{Var}(B_n) - 2\,\mathrm{tr}(H\Sigma H\Sigma) =
\mathrm{quadFormVarRem}(\bm{p}) / n$ is genuinely $\Theta(n^{-1})$. -/
theorem exists_variance_remainder_nonzero_witness :
    ∃ p : Fin 2 × Fin 2 → ℝ,
      IsPosJointProbTable p ∧
      (∀ c, p c = indepTable p c) ∧
      quadFormVarRem p ≠ 0 := by
  refine ⟨witnessTable, isPosJointProbTable_witnessTable, witnessTable_eq_indepTable, ?_⟩
  let q := toStdSimplex witnessTable isPosJointProbTable_witnessTable.isJointProbTable.1
    isPosJointProbTable_witnessTable.2
  let P := multinomialMeasure 1 q
  let _ := isProbabilityMeasure_multinomialMeasure 1 q
  have htr2 :
      (miHessian witnessTable * multinomialCovMatrix witnessTable *
        miHessian witnessTable * multinomialCovMatrix witnessTable).trace = 1 := by
    have hsq : miHessian witnessTable * multinomialCovMatrix witnessTable *
          miHessian witnessTable * multinomialCovMatrix witnessTable =
          (miHessian witnessTable * multinomialCovMatrix witnessTable) ^ 2 := by
      rw [sq]; simp only [Matrix.mul_assoc]
    rw [hsq, miHessian_mul_idempotent isPosJointProbTable_witnessTable witnessTable_eq_indepTable,
      trace_miHessian_covMatrix_witnessTable]
  have hvar_eq := variance_quadFormStat_eq Nat.one_pos
    isPosJointProbTable_witnessTable.isJointProbTable
  have hmem : MemLp (quadFormStat 1 witnessTable) 2 P :=
    (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).2
      (integrable_multinomialMeasure _ 1 q)
  have hmean : ∫ x, quadFormStat 1 witnessTable x ∂P = 1 :=
    (integral_quadFormStat_eq_trace Nat.one_pos
      isPosJointProbTable_witnessTable.isJointProbTable).trans
      trace_miHessian_covMatrix_witnessTable
  let Ppi := Measure.pi fun _ : Fin 1 ↦ categoricalMeasure q
  have hmap : Ppi.map (fun ω : Fin 1 → Fin 2 × Fin 2 ↦
      fun e ↦ (Finset.univ.filter fun r : Fin 1 ↦ ω r = e).card) = P := by
    simp only [Ppi, P, TauCeti.Probability.map_card_filter_pi_categoricalMeasure, Fintype.card_fin]
  have heval0 : Ppi.map (fun ω : Fin 1 → Fin 2 × Fin 2 ↦ ω 0) = categoricalMeasure q :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ categoricalMeasure q) 0).map_eq
  have hvar_sum : Var[quadFormStat 1 witnessTable; P] =
      ∑ c : Fin 2 × Fin 2, witnessTable c *
        (quadFormStat 1 witnessTable (fun e ↦ if c = e then 1 else 0) - 1) ^ 2 := by
    rw [variance_eq_integral hmem.aemeasurable, hmean, ← hmap,
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    let ψ : Fin 2 × Fin 2 → ℝ := fun c ↦
      (quadFormStat 1 witnessTable (fun e ↦ if c = e then 1 else 0) - 1) ^ 2
    have hrewrite :
        (fun ω : Fin 1 → Fin 2 × Fin 2 ↦
          (quadFormStat 1 witnessTable
            (fun e ↦ (Finset.univ.filter fun r : Fin 1 ↦ ω r = e).card) - 1) ^ 2) =
        fun ω : Fin 1 → Fin 2 × Fin 2 ↦ ψ (ω 0) := by
      ext ω; dsimp only [ψ]; congr 3; ext e
      by_cases h : ω 0 = e <;> simp [Finset.univ_unique, Finset.filter_singleton, h]
    rw [hrewrite, ← integral_map (φ := fun ω : Fin 1 → Fin 2 × Fin 2 ↦ ω 0) (f := ψ)
      (measurable_of_countable _).aemeasurable
      (measurable_of_countable ψ).aestronglyMeasurable, heval0, integral_categoricalMeasure]
    simp only [q, toStdSimplex_weights_apply, smul_eq_mul]; rfl
  have hquad_atom (c : Fin 2 × Fin 2) :
      quadFormStat 1 witnessTable (fun e ↦ if c = e then 1 else 0) =
        (∑ e : Fin 2 × Fin 2,
          ((if c = e then (1 : ℝ) else 0) - witnessTable e) ^ 2 / witnessTable e) -
          (∑ i : Fin 2, ((if c.1 = i then (1 : ℝ) else 0) - rowMarginal witnessTable i) ^ 2 /
            rowMarginal witnessTable i) -
          (∑ j : Fin 2, ((if c.2 = j then (1 : ℝ) else 0) - colMarginal witnessTable j) ^ 2 /
            colMarginal witnessTable j) := by
    let δ : Fin 2 × Fin 2 → ℝ := fun e ↦ (if c = e then (1 : ℝ) else 0) - witnessTable e
    have hδ_sum : ∑ e, δ e = 0 := by
      simp [δ, Finset.sum_sub_distrib, isPosJointProbTable_witnessTable.2]
    have hdiff : WithLp.toLp 2
        (restrictCell ((empiricalTable 1 fun e ↦ if c = e then 1 else 0) - witnessTable)) =
        WithLp.toLp 2 (restrictCell δ) := by ext a; simp [δ]
    have hquad_eq : quadFormStat 1 witnessTable (fun e ↦ if c = e then 1 else 0) =
        ⟪WithLp.toLp 2 (restrictCell δ),
          (miHessian witnessTable).toEuclideanLin (WithLp.toLp 2 (restrictCell δ))⟫ := by
      rw [quadFormStat_def, hdiff, Nat.cast_one, one_mul]
    rw [hquad_eq]; have hq := inner_miHessian_eq isPosJointProbTable_witnessTable (restrictCell δ)
    dsimp only at hq; rw [tangentExtend_restrictCell hδ_sum] at hq
    have hrow_eq (i : Fin 2) :
        rowMarginal δ i = (if c.1 = i then (1 : ℝ) else 0) - rowMarginal witnessTable i := by
      by_cases hi : c.1 = i <;> simp [δ, rowMarginal_def, Finset.sum_sub_distrib, Prod.ext_iff, hi]
    have hcol_eq (j : Fin 2) :
        colMarginal δ j = (if c.2 = j then (1 : ℝ) else 0) - colMarginal witnessTable j := by
      by_cases hj : c.2 = j <;> simp [δ, colMarginal_def, Finset.sum_sub_distrib, Prod.ext_iff, hj]
    simp_rw [hrow_eq, hcol_eq] at hq; exact hq
  have hvar_val : Var[quadFormStat 1 witnessTable; P] = 2 + quadFormVarRem witnessTable := by
    change Var[quadFormStat 1 witnessTable; multinomialMeasure 1 (toStdSimplex witnessTable
      isPosJointProbTable_witnessTable.isJointProbTable.1 isPosJointProbTable_witnessTable.2)] = _
      at hvar_eq
    rw [hvar_eq, htr2, Nat.cast_one, div_one]; ring
  rw [hvar_sum] at hvar_val; simp_rw [hquad_atom] at hvar_val
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, witnessTable, rowMarginal_def,
    colMarginal_def] at hvar_val
  norm_num at hvar_val; linarith

end NonVacuityAndVarianceWitnesses
end LocalInstances
end Papers.arxiv_2607_18425
