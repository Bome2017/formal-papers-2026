module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144,
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.TwoVarTaylor
public import Papers.arxiv_2610_30144.FiniteSampleCalibration
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Asymptotic Generalized Chi-Square Calibration Limit

Formalizes the multinomial central limit theorem and asymptotic generalized chi-square
distributional limit of Theorem 5.2 (`thm:calibration`,
`main.tex:336-344`, `appendix.tex:386-400`) for `arXiv:2610.30144`:

1. **Multinomial + add-$a$ central limit theorem**:
   $\sqrt{n}(\widetilde p_n - p^\star) \Rightarrow Z \sim \mathcal{N}(0, \Sigma^\star)$ where
   $\Sigma^\star = \mathrm{Diag}(p^\star) - p^\star (p^\star)^{\mathsf T}$ (`appendix.tex:388-392`).
2. **Generalized chi-square limit**:
   $2 n D_\gamma^{\mathrm{TC}}(p^\star \Vert \widetilde p_n) \Rightarrow
   Z^{\mathsf T} H_{\gamma, p^\star} Z$ (`appendix.tex:393-400`).

## Main declarations

* `Papers.arxiv_2610_30144.multinomialCov_posSemidef`: positive semidefiniteness of
  $\Sigma^\star = \mathrm{Diag}(p^\star) - p^\star (p^\star)^{\mathsf T}$.
* `Papers.arxiv_2610_30144.tendstoInDistribution_addASmoothEstimator_gaussian`:
  $\sqrt{n}(\widetilde p_n - p^\star) \Rightarrow Z \sim \mathcal{N}(0, \Sigma^\star)$.
* `Papers.arxiv_2610_30144.quadFormVec`, `Papers.arxiv_2610_30144.quadFormLp`,
  `Papers.arxiv_2610_30144.continuous_quadFormLp`: matrix quadratic form on $\mathbb{R}^m$ and
  `EuclideanSpace ℝ (Fin m)` and its continuity.
* `Papers.arxiv_2610_30144.tendstoInDistribution_tcDivergence_quadraticForm`:
  $2 n D_\gamma^{\mathrm{TC}}(p^\star \Vert \widetilde p_n) \Rightarrow
  Z^{\mathsf T} H_{\gamma, p^\star} Z$.

## Source correspondence

* `main.tex`.
* `appendix.tex` (`appendix.tex:386-400`).

## Formalization Notes

None.
-/

public section

open Finset Real Filter MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2610_30144

section MultinomialCLT

variable {m : ℕ}

private noncomputable def oneHotVec (m : ℕ) (ξ : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m ↦ if ξ = j then (1 : ℝ) else 0)

private lemma measurable_oneHotVec (m : ℕ) : Measurable (oneHotVec m) := by
  refine (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp ?_
  refine Measurable.of_eval fun j ↦ ?_
  exact measurable_const.ite (measurableSet_singleton j) measurable_const

private lemma memLp_oneHotVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Fin m} (hξ : Measurable ξ) :
    MemLp (fun ω ↦ oneHotVec m (ξ ω)) 2 P := by
  refine MemLp.of_bound ((measurable_oneHotVec m).comp hξ).aestronglyMeasurable
    (Real.sqrt (m : ℝ)) (ae_of_all _ fun ω ↦ ?_)
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ j : Fin m, ‖(oneHotVec m (ξ ω)).ofLp j‖ ^ 2
    _ ≤ ∑ _j : Fin m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp only [oneHotVec, WithLp.ofLp_toLp]
        split_ifs <;> norm_num
    _ = (m : ℝ) := by simp

private lemma integral_oneHotVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Fin m} (hξ : Measurable ξ)
    {p_star : Fin m → ℝ} (h_law : ∀ j : Fin m, P.real {ω | ξ ω = j} = p_star j) :
    (∫ ω, oneHotVec m (ξ ω) ∂P) = WithLp.toLp 2 p_star := by
  ext j
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
    ((memLp_oneHotVec (P := P) hξ).integrable one_le_two)
  have hpt : (fun ω ↦ EuclideanSpace.proj (𝕜 := ℝ) j (oneHotVec m (ξ ω))) =
      (ξ ⁻¹' {j}).indicator (1 : Ω → ℝ) := by
    ext ω
    simp [oneHotVec, Set.indicator]
  change (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ ω, oneHotVec m (ξ ω) ∂P) = p_star j
  have hlaw_j : P.real (ξ ⁻¹' {j}) = p_star j := h_law j
  rw [← hproj, hpt, integral_indicator_one (hξ (measurableSet_singleton j)), hlaw_j]

private lemma covMatrix_map_oneHotVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Fin m} (hξ : Measurable ξ)
    {p_star : Fin m → ℝ} (h_law : ∀ j : Fin m, P.real {ω | ξ ω = j} = p_star j) :
    TauCeti.covMatrix (P.map (fun ω ↦ oneHotVec m (ξ ω))) = multinomialCov p_star := by
  ext j k
  rw [ProbabilityTheory.covMatrix_map_apply (memLp_oneHotVec (P := P) hξ) j k,
    multinomialCov_apply]
  let f : Fin m → Ω → ℝ := fun l ω ↦ if ξ ω = l then (1 : ℝ) else 0
  have hf_meas (l : Fin m) : Measurable (f l) :=
    measurable_const.ite (hξ (measurableSet_singleton l)) measurable_const
  have hf_int (l : Fin m) : ∫ ω, f l ω ∂P = p_star l := by
    have hpt : f l = (ξ ⁻¹' {l}).indicator (1 : Ω → ℝ) := by ext ω; simp [f, Set.indicator]
    have hlaw_l : P.real (ξ ⁻¹' {l}) = p_star l := h_law l
    rw [hpt, integral_indicator_one (hξ (measurableSet_singleton l)), hlaw_l]
  have hf_mem (l : Fin m) : MemLp (f l) 2 P :=
    MemLp.of_bound (hf_meas l).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      dsimp only [f]; split_ifs <;> norm_num)
  have hcov_eq : cov[fun ω ↦ (oneHotVec m (ξ ω)).ofLp j,
      fun ω ↦ (oneHotVec m (ξ ω)).ofLp k; P] =
      (∫ ω, f j ω * f k ω ∂P) - (∫ ω, f j ω ∂P) * (∫ ω, f k ω ∂P) := by
    change cov[f j, f k; P] = _
    exact covariance_eq_sub (hf_mem j) (hf_mem k)
  rw [hcov_eq, hf_int j, hf_int k]
  congr 1
  by_cases hjk : j = k
  · subst hjk
    have hsq : (fun ω ↦ f j ω * f j ω) = f j := by
      ext ω; dsimp only [f]; split_ifs <;> norm_num
    rw [hsq, hf_int j, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
  · have hzero : (fun ω ↦ f j ω * f k ω) = fun _ ↦ (0 : ℝ) := by
      ext ω; dsimp only [f]; split_ifs with h1 h2
      · exact False.elim (hjk (h1.symm.trans h2))
      · ring
      · ring
      · ring
    rw [hzero, integral_zero, ite_eq_right_iff.mpr fun h ↦ False.elim (hjk h)]

/-- Symmetry and positive semidefiniteness of the multinomial Fisher covariance
$\Sigma(p) = \mathrm{Diag}(p) - p p^{\mathsf T}$ for $p \in \Delta_m$. -/
theorem multinomialCov_posSemidef {p : Fin m → ℝ} (hp : p ∈ simplex m) :
    (multinomialCov p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, multinomialCov_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk, mul_comm]
  · obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
    have hquad : star v ⬝ᵥ (multinomialCov p).mulVec v =
        ∑ j : Fin m, p j * (v j - ∑ k : Fin m, p k * v k) ^ 2 := by
      have h1 : star v ⬝ᵥ (multinomialCov p).mulVec v =
          (∑ j : Fin m, p j * v j ^ 2) - (∑ j : Fin m, p j * v j) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, multinomialCov_apply, sub_mul,
          Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, mul_sub, Finset.mul_sum]
        have hprod : (∑ j : Fin m, ∑ k : Fin m, v j * (p j * p k * v k)) =
            (∑ j : Fin m, p j * v j) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hprod]
        refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ ↦ by ring) rfl
      have h2 : ∑ j : Fin m, p j * (v j - ∑ k : Fin m, p k * v k) ^ 2 =
          (∑ j : Fin m, p j * v j ^ 2) - (∑ j : Fin m, p j * v j) ^ 2 := by
        set μ := ∑ k : Fin m, p k * v k
        have hterm (j : Fin m) :
            p j * (v j - μ) ^ 2 = p j * v j ^ 2 - 2 * μ * (p j * v j) + μ ^ 2 * p j := by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1]
        dsimp only [μ]
        ring
      rw [h1, h2]
    rw [hquad]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp0 j) (sq_nonneg _)

/-- **Multinomial + add-$a$ central limit theorem** (`appendix.tex:388-392`):
for i.i.d. categorical draws $X_0, X_1, \ldots$ with distribution $p^\star \in \Delta_m$ and fixed
smoothing parameter $a \ge 0$, the scaled add-$a$ estimator $\sqrt{n}(\widetilde p_n - p^\star)$
converges in distribution to $Z \sim \mathcal{N}(0, \Sigma^\star)$ where
$\Sigma^\star = \mathrm{Diag}(p^\star) - p^\star (p^\star)^{\mathsf T}$. -/
theorem tendstoInDistribution_addASmoothEstimator_gaussian
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P)
    (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ simplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    {a : ℝ} (ha : 0 ≤ a)
    {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (hZ : HasLaw Z (multivariateGaussian 0 (multinomialCov p_star)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ WithLp.toLp 2 (fun j : Fin m ↦
        Real.sqrt (n : ℝ) *
          (addASmoothEstimator m n a
            (fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0) j - p_star j)))
      atTop Z (fun _ ↦ P) P' := by
  have : NeZero m := neZero_of_mem_simplex hp_star
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun k ω ↦ oneHotVec m (X k ω)
  have hY_indep : iIndepFun Y P :=
    h_indep.comp (fun _ ↦ oneHotVec m) (fun _ ↦ measurable_oneHotVec m)
  have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) P P :=
    (h_ident k).comp (measurable_oneHotVec m)
  have hY_Lp : MemLp (Y 0) 2 P := memLp_oneHotVec (hX_meas 0)
  have hY_int : (∫ ω, Y 0 ω ∂P) = WithLp.toLp 2 p_star := integral_oneHotVec (hX_meas 0) h_law
  have hY_cov : TauCeti.covMatrix (P.map (Y 0)) = multinomialCov p_star :=
    covMatrix_map_oneHotVec (hX_meas 0) h_law
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hY_indep hY_ident hY_Lp (hY_cov ▸ hZ)
  rw [hY_int] at hclt
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun n ω ↦
    (Real.sqrt (n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) • WithLp.toLp 2 p_star)
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun n ω ↦
    WithLp.toLp 2 (fun j : Fin m ↦
      Real.sqrt (n : ℝ) *
        (addASmoothEstimator m n a
          (fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0) j - p_star j))
  have hV_meas (n : ℕ) : AEMeasurable (V n) P := by
    refine ((WithLp.measurable_toLp 2 (Fin m → ℝ)).comp ?_).aemeasurable
    refine Measurable.of_eval fun j ↦ ?_
    simp_rw [addASmoothEstimator_def]
    refine measurable_const.mul ((Measurable.div ?_ measurable_const).sub measurable_const)
    refine (Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_).add measurable_const
    exact measurable_const.ite (hX_meas k (measurableSet_singleton j)) measurable_const
  let biasVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (onesVec m - (m : ℝ) • p_star)
  have hV_sub_W {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
      V n ω - W n ω =
        (-((m : ℝ) * a / ((n : ℝ) + m * a))) • W n ω +
          (Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a)) • biasVec := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hden_pos : 0 < (n : ℝ) + m * a := by positivity
    let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
    have hN0 (l : Fin m) : 0 ≤ N l := Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
    have hN_sum : ∑ l : Fin m, N l = n := by
      simp only [N]; rw [Finset.sum_comm]; simp
    ext j
    have hWj : (W n ω).ofLp j = Real.sqrt (n : ℝ) * (N j / (n : ℝ) - p_star j) := by
      have hsum_j : (∑ k ∈ Finset.range n, Y k ω).ofLp j = N j := by
        simp only [Y, oneHotVec, N, WithLp.ofLp_sum, Finset.sum_apply]
      simp only [W, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, hsum_j]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
      calc (Real.sqrt (n : ℝ))⁻¹ * (N j - (n : ℝ) * p_star j)
        _ = (Real.sqrt (n : ℝ))⁻¹ * (N j - (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * p_star j) := by
            rw [hsq]
        _ = Real.sqrt (n : ℝ) * (N j / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) - p_star j) := by
            field_simp [hsqrt_ne]
        _ = Real.sqrt (n : ℝ) * (N j / (n : ℝ) - p_star j) := by rw [hsq]
    have hadj := addASmoothEstimator_sub_apply hden_pos.ne' hN0 hN_sum p_star j
    have hcoeff : (n : ℝ) / ((n : ℝ) + m * a) - 1 = -((m : ℝ) * a / ((n : ℝ) + m * a)) := by
      field_simp [hden_pos.ne']; ring
    simp only [V, biasVec, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, hWj]
    rw [hadj]
    calc Real.sqrt (n : ℝ) *
          ((n : ℝ) / ((n : ℝ) + m * a) * (N j / (n : ℝ) - p_star j) +
            a / ((n : ℝ) + m * a) * (1 - (m : ℝ) * p_star j)) -
        Real.sqrt (n : ℝ) * (N j / (n : ℝ) - p_star j)
      _ = ((n : ℝ) / ((n : ℝ) + m * a) - 1) *
            (Real.sqrt (n : ℝ) * (N j / (n : ℝ) - p_star j)) +
          Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a) * (1 - (m : ℝ) * p_star j) := by ring
      _ = -((m : ℝ) * a / ((n : ℝ) + m * a)) *
            (Real.sqrt (n : ℝ) * (N j / (n : ℝ) - p_star j)) +
          Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a) * (1 - (m : ℝ) * p_star j) := by
          rw [hcoeff]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt hV_meas fun ε hε ↦ ?_
  let r₁ : ℕ → ℝ := fun n ↦ -((m : ℝ) * a / ((n : ℝ) + m * a))
  have hterm1 : Tendsto (fun n ↦ P.real {ω | ε / 2 ≤ ‖r₁ n • W n ω - 0‖}) atTop (𝓝 0) := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [r₁, mul_zero, zero_div, neg_zero, zero_smul, sub_zero, norm_zero]
      have h0 : {ω : Ω | ε / 2 ≤ (0 : ℝ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact half_pos hε
      simp only [h0, measureReal_empty, tendsto_const_nhds]
    · have hma_pos : 0 < (m : ℝ) * a := mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) ha_pos
      let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + m * a) / ((m : ℝ) * a)
      have hs_lim : Tendsto s atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro B
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B * ((m : ℝ) * a))
        refine ⟨N₀, fun n hn ↦ ?_⟩
        have h1 : B * ((m : ℝ) * a) < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hn)
        exact (le_div_iff₀ hma_pos).mpr (by linarith)
      let Y' : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun n ω ↦ (-r₁ n) • W n ω
      have hY'_eq : (fun n ω ↦ s n • (Y' n ω - 0)) = W := by
        ext n ω j
        simp only [Y', sub_zero, smul_smul, r₁, neg_neg, s]
        have hden_ne : (n : ℝ) + m * a ≠ 0 := by positivity
        have hmul : (((n : ℝ) + m * a) / ((m : ℝ) * a)) *
            ((m : ℝ) * a / ((n : ℝ) + m * a)) = 1 := by
          rw [div_mul_div_cancel₀ hma_pos.ne', div_self hden_ne]
        rw [hmul, one_smul]
      have hY'_clt : TendstoInDistribution (fun n ω ↦ s n • (Y' n ω - 0)) atTop Z
          (fun _ ↦ P) P' := by
        simpa only [hY'_eq] using hclt
      have ht := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hs_lim hY'_clt
        (half_pos hε)
      refine ht.congr fun n ↦ congrArg P.real ?_
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, Y', neg_smul, norm_neg]
  have hbias_lim : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a)) * ‖biasVec‖)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((a * ‖biasVec‖) / η + 1) ^ 2 + 1)
    refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_left 1 N₀).trans hn))
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hden_pos : 0 < (n : ℝ) + m * a := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hn_le_den : (n : ℝ) ≤ (n : ℝ) + m * a := by linarith [show 0 ≤ (m : ℝ) * a by positivity]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = n := Real.mul_self_sqrt hn_pos.le
    have hfrac_le : Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a) * ‖biasVec‖ ≤
        a * ‖biasVec‖ / Real.sqrt (n : ℝ) := by
      have h1 : Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a) * ‖biasVec‖ ≤
          Real.sqrt (n : ℝ) * a / (n : ℝ) * ‖biasVec‖ :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) hn_pos hn_le_den) (norm_nonneg _)
      have h2 : Real.sqrt (n : ℝ) * a / (n : ℝ) * ‖biasVec‖ =
          a * ‖biasVec‖ / Real.sqrt (n : ℝ) := by
        calc Real.sqrt (n : ℝ) * a / (n : ℝ) * ‖biasVec‖
          _ = Real.sqrt (n : ℝ) * a / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * ‖biasVec‖ := by
              rw [hsq]
          _ = a * ‖biasVec‖ / Real.sqrt (n : ℝ) := by field_simp [hsqrt_pos.ne']
      linarith
    have hsqrt_gt : (a * ‖biasVec‖) / η + 1 < Real.sqrt (n : ℝ) := by
      have hn_gt : ((a * ‖biasVec‖) / η + 1) ^ 2 + 1 < n :=
        hN₀.trans_le (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hn))
      calc (a * ‖biasVec‖) / η + 1
        _ = Real.sqrt (((a * ‖biasVec‖) / η + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hdiv_lt : a * ‖biasVec‖ / Real.sqrt (n : ℝ) < η := by
      rw [div_lt_iff₀ hsqrt_pos]
      have h1 := (div_lt_iff₀ hη).mp (by linarith : (a * ‖biasVec‖) / η < Real.sqrt (n : ℝ))
      linarith
    exact hfrac_le.trans_lt hdiv_lt
  rw [Metric.tendsto_atTop] at hterm1 hbias_lim ⊢
  intro η hη
  obtain ⟨N₁, hN₁⟩ := hterm1 (η / 2) (half_pos hη)
  obtain ⟨N₂, hN₂⟩ := hbias_lim (ε / 2) (half_pos hε)
  refine ⟨max 1 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  have hnN1 : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_right 1 _)).trans hn
  have hnN2 : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_right 1 _)).trans hn
  have hb_lt : (Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a)) * ‖biasVec‖ < ε / 2 := by
    have h := hN₂ n hnN2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  have hsub : {ω | ε ≤ dist (V n ω) (W n ω)} ⊆ {ω | ε / 2 ≤ ‖r₁ n • W n ω - 0‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, dist_eq_norm, sub_zero] at hω ⊢
    rw [hV_sub_W hn1 ω] at hω
    have htri : ‖r₁ n • W n ω + (Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a)) • biasVec‖ ≤
        ‖r₁ n • W n ω‖ + (Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a)) * ‖biasVec‖ := by
      calc ‖r₁ n • W n ω + (Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a)) • biasVec‖
        _ ≤ ‖r₁ n • W n ω‖ + ‖(Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a)) • biasVec‖ :=
            norm_add_le _ _
        _ = ‖r₁ n • W n ω‖ + (Real.sqrt (n : ℝ) * a / ((n : ℝ) + m * a)) * ‖biasVec‖ := by
            congr 1; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hm_le : P.real {ω | ε ≤ dist (V n ω) (W n ω)} ≤
      P.real {ω | ε / 2 ≤ ‖r₁ n • W n ω - 0‖} := measureReal_mono hsub
  have ht1 := hN₁ n hnN1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at ht1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

end MultinomialCLT

section GeneralizedChiSquareLimit

variable {m : ℕ}

/-- Matrix quadratic form $v^{\mathsf T} H v = \sum_{j, k} v_j H_{jk} v_k$ on $\mathbb{R}^m$. -/
def quadFormVec (H : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, ∑ k : Fin m, v j * (H j k * v k)

lemma quadFormVec_def (H : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    quadFormVec H v = ∑ j : Fin m, ∑ k : Fin m, v j * (H j k * v k) :=
  (rfl)

lemma quadFormVec_smul (H : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (v : Fin m → ℝ) :
    quadFormVec H (c • v) = c ^ 2 * quadFormVec H v := by
  simp only [quadFormVec_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Matrix quadratic form $v^{\mathsf T} H v$ on `EuclideanSpace ℝ (Fin m)`. -/
def quadFormLp (H : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  quadFormVec H v.ofLp

lemma quadFormLp_def (H : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    quadFormLp H v = quadFormVec H v.ofLp :=
  (rfl)

/-- Continuity of the quadratic form `quadFormLp H` on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_quadFormLp (H : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (quadFormLp H) := by
  have heq : quadFormLp H = fun v : EuclideanSpace ℝ (Fin m) ↦
      ∑ j : Fin m, ∑ k : Fin m, v.ofLp j * (H j k * v.ofLp k) := rfl
  rw [heq]
  have hc (l : Fin m) : Continuous (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp l) :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
  fun_prop

private lemma aemeasurable_of_comp_finite_sample {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Fin m} (hX_meas : ∀ k : ℕ, Measurable (X k))
    (n : ℕ) (g : (Fin n → Fin m) → ℝ) :
    AEMeasurable (fun ω ↦ g (fun k : Fin n ↦ X k.1 ω)) P := by
  have hsamp : Measurable (fun ω ↦ (fun k : Fin n ↦ X k.1 ω)) :=
    Measurable.of_eval fun k ↦ hX_meas k.1
  exact ((measurable_of_countable g).comp hsamp).aemeasurable

/-- **Generalized chi-square limit** (`thm:calibration`,
`main.tex:336-344`, `appendix.tex:393-400`):
for $p^\star \in \Delta_m^\circ$, fixed $(m, a, \gamma)$ with $a > 0$ and $\gamma > 0$,
$$2 n D_\gamma^{\mathrm{TC}}(p^\star \Vert \widetilde p_n) \Longrightarrow
Z^{\mathsf T} H_{\gamma, p^\star} Z$$
where $Z \sim \mathcal{N}(0, \Sigma^\star)$ and $\Sigma^\star = \mathrm{Diag}(p^\star) -
p^\star (p^\star)^{\mathsf T}$. -/
theorem tendstoInDistribution_tcDivergence_quadraticForm
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → Fin m} (h_indep : iIndepFun X P)
    (h_ident : ∀ k : ℕ, IdentDistrib (X k) (X 0) P P)
    (hX_meas : ∀ k : ℕ, Measurable (X k))
    {p_star : Fin m → ℝ} (hp_star : p_star ∈ interiorSimplex m)
    (h_law : ∀ j : Fin m, P.real {ω | X 0 ω = j} = p_star j)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ℝ} (ha : 0 < a)
    {Z : Ω' → EuclideanSpace ℝ (Fin m)}
    (hZ : HasLaw Z (multivariateGaussian 0 (multinomialCov p_star)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
        let p_tilde := addASmoothEstimator m n a N
        2 * (n : ℝ) * tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde)
      atTop
      (fun ω' ↦
        let H := localMetricH C γ p_star (semiDualPotential C γ p_star p_star)
        ∑ j : Fin m, ∑ k : Fin m, (Z ω').ofLp j * (H j k * (Z ω').ofLp k))
      (fun _ ↦ P) P' := by
  have hp_simp : p_star ∈ simplex m := interiorSimplex_subset_simplex m hp_star
  have : NeZero m := neZero_of_mem_simplex hp_simp
  set H_star := localMetricH C γ p_star (semiDualPotential C γ p_star p_star)
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun n ω ↦
    WithLp.toLp 2 (fun j : Fin m ↦
      Real.sqrt (n : ℝ) *
        (addASmoothEstimator m n a
          (fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0) j - p_star j))
  have hV_clt : TendstoInDistribution V atTop Z (fun _ ↦ P) P' :=
    tendstoInDistribution_addASmoothEstimator_gaussian h_indep h_ident hX_meas hp_simp h_law
      ha.le hZ
  have hQ_lim : TendstoInDistribution (fun n ω ↦ quadFormLp H_star (V n ω)) atTop
      (fun ω' ↦ quadFormLp H_star (Z ω')) (fun _ ↦ P) P' :=
    hV_clt.continuous_comp (g := quadFormLp H_star) (continuous_quadFormLp H_star)
  let T_stat : ℕ → Ω → ℝ := fun n ω ↦
    let N : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
    let p_tilde := addASmoothEstimator m n a N
    2 * (n : ℝ) * tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde
  have hT_meas (n : ℕ) : AEMeasurable (T_stat n) P := by
    have heq : T_stat n = fun ω ↦
        let N : Fin m → ℝ := fun l ↦ ∑ k : Fin n, if X k.1 ω = l then (1 : ℝ) else 0
        let p_tilde := addASmoothEstimator m n a N
        2 * (n : ℝ) * tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde := by
      ext ω
      have hsum_eq (l : Fin m) :
          (∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0) =
            ∑ k : Fin n, if X k.1 ω = l then (1 : ℝ) else 0 :=
        (Fin.sum_univ_eq_sum_range (fun k ↦ if X k ω = l then (1 : ℝ) else 0) n).symm
      simp only [T_stat]
      simp_rw [hsum_eq]
    rw [heq]
    exact aemeasurable_of_comp_finite_sample hX_meas n fun s ↦
      let N : Fin m → ℝ := fun l ↦ ∑ k : Fin n, if s k = l then (1 : ℝ) else 0
      let p_tilde := addASmoothEstimator m n a N
      2 * (n : ℝ) * tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hQ_lim hT_meas fun ε hε ↦ ?_
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose a norm truncation bound M_B so that P'(M_B ≤ ‖Z‖) < η / 3
  have hinter_empty : (⋂ K : ℕ, {ω' : Ω' | (K : ℝ) ≤ ‖Z ω'‖}) = ∅ := by
    ext ω'
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact exists_nat_gt ‖Z ω'‖
  have htail_Z : Tendsto (fun K : ℕ ↦ P' {ω' : Ω' | (K : ℝ) ≤ ‖Z ω'‖}) atTop (𝓝 0) := by
    have hmeas_set (K : ℕ) : NullMeasurableSet {ω' : Ω' | (K : ℝ) ≤ ‖Z ω'‖} P' :=
      nullMeasurableSet_le aemeasurable_const
        (continuous_norm.measurable.comp_aemeasurable hZ.aemeasurable)
    have hanti : Antitone (fun K : ℕ ↦ {ω' : Ω' | (K : ℝ) ≤ ‖Z ω'‖}) := by
      intro K₁ K₂ hle ω' hω'
      dsimp only [Set.mem_ofPred_eq] at hω' ⊢
      exact (Nat.cast_le.mpr hle).trans hω'
    have hfin : ∃ K : ℕ, P' {ω' : Ω' | (K : ℝ) ≤ ‖Z ω'‖} ≠ ⊤ :=
      ⟨0, measure_ne_top P' _⟩
    rw [← measure_empty (μ := P'), ← hinter_empty]
    exact tendsto_measure_iInter_atTop hmeas_set hanti hfin
  have htail_Z_real : Tendsto (fun K : ℕ ↦ P'.real {ω' : Ω' | (K : ℝ) ≤ ‖Z ω'‖}) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htail_Z
  obtain ⟨K_B, hKB⟩ := (Metric.tendsto_atTop.1 htail_Z_real) (η / 3) (by positivity)
  let M_B : ℝ := max 1 (K_B : ℝ)
  have hMB_pos : 0 < M_B := zero_lt_one.trans_le (le_max_left 1 _)
  have hZ_tail_lt : P'.real {ω' : Ω' | M_B ≤ ‖Z ω'‖} < η / 3 := by
    have hsub : {ω' : Ω' | M_B ≤ ‖Z ω'‖} ⊆ {ω' : Ω' | (K_B : ℝ) ≤ ‖Z ω'‖} := by
      intro ω' h
      dsimp only [Set.mem_ofPred_eq] at h ⊢
      exact (le_max_right 1 (K_B : ℝ)).trans h
    have h1 := hKB K_B le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
    exact (measureReal_mono hsub).trans_lt h1
  -- Bound P(M_B + 1 ≤ ‖V n‖) eventually < η / 2 via bounded continuous cutoff φ on ℝ
  have hnorm_clt : TendstoInDistribution (fun n ω ↦ ‖V n ω‖) atTop (fun ω' ↦ ‖Z ω'‖)
      (fun _ ↦ P) P' :=
    hV_clt.continuous_comp continuous_norm
  have hnorm_ev : ∀ᶠ n : ℕ in atTop, P.real {ω | M_B + 1 ≤ ‖V n ω‖} < η / 2 := by
    let φ_fun : ℝ → ℝ := fun x ↦ max 0 (min 1 (x - M_B))
    have hφ_cont : Continuous φ_fun :=
      continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))
    have hφ_bdd (x y : ℝ) : dist (φ_fun x) (φ_fun y) ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      have hx0 : 0 ≤ φ_fun x := le_max_left 0 _
      have hx1 : φ_fun x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
      have hy0 : 0 ≤ φ_fun y := le_max_left 0 _
      have hy1 : φ_fun y ≤ 1 := max_le zero_le_one (min_le_left 1 _)
      constructor <;> linarith
    let φ : BoundedContinuousFunction ℝ ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨φ_fun, hφ_cont⟩ 1 hφ_bdd
    have hφ_eval (x : ℝ) : φ x = max 0 (min 1 (x - M_B)) := rfl
    have hφ_nonneg (x : ℝ) : 0 ≤ φ x := le_max_left 0 _
    have hφ_le_one (x : ℝ) : φ x ≤ 1 := max_le zero_le_one (min_le_left 1 _)
    have hφ_int_lim : Tendsto (fun n : ℕ ↦ ∫ ω, φ ‖V n ω‖ ∂P) atTop
        (𝓝 (∫ ω', φ ‖Z ω'‖ ∂P')) :=
      (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
        hnorm_clt.forall_aemeasurable hnorm_clt.aemeasurable_limit).1 hnorm_clt φ
    have hφ_Z_lt : ∫ ω', φ ‖Z ω'‖ ∂P' < η / 2 := by
      let S_Z : Set Ω' := {ω' : Ω' | M_B ≤ ‖Z ω'‖}
      have hSZ_meas : NullMeasurableSet S_Z P' :=
        nullMeasurableSet_le aemeasurable_const
          (continuous_norm.measurable.comp_aemeasurable hZ.aemeasurable)
      have hφ_Z_le_ind (ω' : Ω') : φ ‖Z ω'‖ ≤ S_Z.indicator (fun _ ↦ (1 : ℝ)) ω' := by
        by_cases hω' : M_B ≤ ‖Z ω'‖
        · have hmem : ω' ∈ S_Z := hω'
          rw [Set.indicator_of_mem hmem]
          exact hφ_le_one _
        · have hnmem : ω' ∉ S_Z := hω'
          rw [Set.indicator_of_notMem hnmem, hφ_eval]
          have hle0 : ‖Z ω'‖ - M_B ≤ 0 := sub_nonpos.mpr (not_le.mp hω').le
          rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
      have hφ_Z_int : Integrable (fun ω' ↦ φ ‖Z ω'‖) P' :=
        Integrable.of_bound
          (φ.continuous.measurable.comp_aemeasurable
            hnorm_clt.aemeasurable_limit).aestronglyMeasurable
          1 (ae_of_all _ fun ω' ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg _)]
            exact hφ_le_one _)
      have hind_Z_int : Integrable (S_Z.indicator (fun _ ↦ (1 : ℝ))) P' :=
        (integrable_const (1 : ℝ)).indicator₀ hSZ_meas
      have h_int_ind : ∫ ω', S_Z.indicator (fun _ ↦ (1 : ℝ)) ω' ∂P' = P'.real S_Z := by
        rw [integral_indicator₀ hSZ_meas, setIntegral_const, smul_eq_mul, mul_one]
      have h_int_le : ∫ ω', φ ‖Z ω'‖ ∂P' ≤ P'.real S_Z :=
        h_int_ind ▸ integral_mono hφ_Z_int hind_Z_int hφ_Z_le_ind
      linarith [hZ_tail_lt]
    have hV_le_int (n : ℕ) : P.real {ω | M_B + 1 ≤ ‖V n ω‖} ≤ ∫ ω, φ ‖V n ω‖ ∂P := by
      let S_V : Set Ω := {ω | M_B + 1 ≤ ‖V n ω‖}
      have hSV_meas : NullMeasurableSet S_V P :=
        nullMeasurableSet_le aemeasurable_const (hnorm_clt.forall_aemeasurable n)
      have hind_le_φ (ω : Ω) : S_V.indicator (fun _ ↦ (1 : ℝ)) ω ≤ φ ‖V n ω‖ := by
        by_cases hω : M_B + 1 ≤ ‖V n ω‖
        · have hmem : ω ∈ S_V := hω
          rw [Set.indicator_of_mem hmem, hφ_eval]
          have hge1 : 1 ≤ ‖V n ω‖ - M_B := by linarith
          rw [min_eq_left hge1, max_eq_right zero_le_one]
        · have hnmem : ω ∉ S_V := hω
          rw [Set.indicator_of_notMem hnmem]
          exact hφ_nonneg _
      have hind_V_int : Integrable (S_V.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator₀ hSV_meas
      have hφ_V_int : Integrable (fun ω ↦ φ ‖V n ω‖) P :=
        Integrable.of_bound
          (φ.continuous.measurable.comp_aemeasurable
            (hnorm_clt.forall_aemeasurable n)).aestronglyMeasurable
          1 (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg _)]
            exact hφ_le_one _)
      have h_int_ind : ∫ ω, S_V.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real S_V := by
        rw [integral_indicator₀ hSV_meas, setIntegral_const, smul_eq_mul, mul_one]
      exact h_int_ind ▸ integral_mono hind_V_int hφ_V_int hind_le_φ
    exact (hφ_int_lim.eventually (gt_mem_nhds hφ_Z_lt)).mono fun n hn ↦ (hV_le_int n).trans_lt hn
  -- Choose uniform Taylor radius δ_T and Hessian continuity radius δ_H around p_star
  let ε_T : ℝ := ε / (4 * (M_B + 1) ^ 2)
  have hε_T : 0 < ε_T := by positivity
  obtain ⟨δ_T, hδT_pos, hδT⟩ := uniform_twoVar_tcDivergence_taylor hp_star C hγ hε_T
  let η_H : ℝ := ε / (2 * ((m : ℝ) ^ 2 * (M_B + 1) ^ 2 + 1))
  have hη_H : 0 < η_H := by positivity
  have hH_all : ∀ j k : Fin m, ∃ δ_jk > 0, ∀ {r : Fin m → ℝ}, r ∈ simplex m →
      dist r p_star < δ_jk →
      |localMetricH C γ r (semiDualPotential C γ r r) j k - H_star j k| < η_H := by
    intro j k
    have hc : ContinuousWithinAt (fun r : Fin m → ℝ ↦
        localMetricH C γ r (semiDualPotential C γ r r) j k) (simplex m) p_star :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (continuousWithinAt_localMetricH_self hp_star C hγ) j) k
    obtain ⟨δ_jk, hδ_jk_pos, hδ_jk⟩ := Metric.continuousWithinAt_iff.1 hc η_H hη_H
    exact ⟨δ_jk, hδ_jk_pos, fun {r} hr hrd ↦ by simpa only [Real.dist_eq] using hδ_jk hr hrd⟩
  choose δ_Hmat hδH_pos hδH_spec using hH_all
  let δ_H : ℝ := Finset.univ.inf' Finset.univ_nonempty fun x : Fin m × Fin m ↦ δ_Hmat x.1 x.2
  have hδH_pos : 0 < δ_H := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun x _ ↦ hδH_pos x.1 x.2
  let δ : ℝ := min δ_T δ_H
  have hδ_pos : 0 < δ := lt_min hδT_pos hδH_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((M_B + 1) / δ) ^ 2 + 1)
  let N_δ : ℕ := max 1 N₀
  obtain ⟨N_ev, hN_ev⟩ := eventually_atTop.1 hnorm_ev
  refine ⟨max N_δ N_ev, fun n hn ↦ ?_⟩
  have hn_δ : N_δ ≤ n := (le_max_left N_δ N_ev).trans hn
  have hn_ev : N_ev ≤ n := (le_max_right N_δ N_ev).trans hn
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn_δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hden_pos : 0 < (n : ℝ) + m * a := by positivity
  have hrad_lt : (M_B + 1) / Real.sqrt (n : ℝ) < δ := by
    have hn_gt : ((M_B + 1) / δ) ^ 2 < n := by
      have h1 : ((M_B + 1) / δ) ^ 2 + 1 < N₀ := hN₀
      have h2 : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right 1 N₀).trans hn_δ)
      linarith
    have hsqrt_gt : (M_B + 1) / δ < Real.sqrt (n : ℝ) := by
      calc (M_B + 1) / δ = Real.sqrt (((M_B + 1) / δ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
    rw [div_lt_iff₀ hsqrt_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hsqrt_gt
    linarith
  have hsub : {ω | ε ≤ dist (T_stat n ω) (quadFormLp H_star (V n ω))} ⊆
      {ω | M_B + 1 ≤ ‖V n ω‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hV_lt
    let N_cnt : Fin m → ℝ := fun l ↦ ∑ k ∈ Finset.range n, if X k ω = l then (1 : ℝ) else 0
    have hN0 (l : Fin m) : 0 ≤ N_cnt l := Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num
    have hN_sum : ∑ l : Fin m, N_cnt l = n := by
      simp only [N_cnt]; rw [Finset.sum_comm]; simp
    let p_tilde : Fin m → ℝ := addASmoothEstimator m n a N_cnt
    have hpt_simp : p_tilde ∈ simplex m :=
      addASmoothEstimator_mem_simplex ha.le hden_pos hN0 hN_sum
    have hpt_sub : p_tilde - p_star = (Real.sqrt (n : ℝ))⁻¹ • (V n ω).ofLp := by
      ext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, V, p_tilde, N_cnt]
      field_simp [hsqrt_pos.ne']
    have hcoord_le (j : Fin m) : |(V n ω).ofLp j| ≤ ‖V n ω‖ := by
      rw [EuclideanSpace.norm_eq]
      have hj_sq : ‖(V n ω).ofLp j‖ ^ 2 ≤ ∑ k : Fin m, ‖(V n ω).ofLp k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin m ↦ ‖(V n ω).ofLp k‖ ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
      calc |(V n ω).ofLp j| = Real.sqrt (‖(V n ω).ofLp j‖ ^ 2) := by
            rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
        _ ≤ Real.sqrt (∑ k : Fin m, ‖(V n ω).ofLp k‖ ^ 2) := Real.sqrt_le_sqrt hj_sq
    have hpt_norm : ‖p_tilde - p_star‖ < δ := by
      have hle : ‖p_tilde - p_star‖ ≤ (M_B + 1) / Real.sqrt (n : ℝ) := by
        rw [pi_norm_le_iff_of_nonneg (by positivity), hpt_sub]
        intro j
        simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr hsqrt_pos)]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right ((hcoord_le j).trans hV_lt.le) hsqrt_pos.le
      exact hle.trans_lt hrad_lt
    have hpt_norm_T : ‖p_tilde - p_star‖ < δ_T := hpt_norm.trans_le (min_le_left δ_T δ_H)
    have hpt_dist_H : dist p_tilde p_star < δ_H := by
      rw [dist_eq_norm]
      exact hpt_norm.trans_le (min_le_right δ_T δ_H)
    have hp_norm_T : ‖p_star - p_star‖ < δ_T := by simpa using hδT_pos
    set H_r := localMetricH C γ p_tilde (semiDualPotential C γ p_tilde p_tilde)
    have htaylor := hδT hp_simp hpt_simp hp_norm_T hpt_norm_T
    have hdiff_sub : p_star - p_tilde = (-(Real.sqrt (n : ℝ))⁻¹) • (V n ω).ofLp := by
      ext j
      have h1 := congrFun hpt_sub j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      linarith
    have hqf_scale : 2 * (n : ℝ) * (2⁻¹ * quadFormVec H_r (p_star - p_tilde)) =
        quadFormLp H_r (V n ω) := by
      rw [hdiff_sub, quadFormVec_smul, quadFormLp_def]
      have hsq : (-(Real.sqrt (n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
        rw [neg_sq, inv_pow, Real.sq_sqrt hn_pos.le]
      rw [hsq]
      field_simp [hn_pos.ne']
    have hl2_scale : 2 * (n : ℝ) * l2NormSq (p_star - p_tilde) = 2 * ‖V n ω‖ ^ 2 := by
      rw [hdiff_sub, l2NormSq_def, PiLp.norm_sq_eq_of_L2]
      have hsum_eq : ∑ j : Fin m, ((-(Real.sqrt (n : ℝ))⁻¹ • (V n ω).ofLp) j) ^ 2 =
          (n : ℝ)⁻¹ * ∑ j : Fin m, ‖(V n ω).ofLp j‖ ^ 2 := by
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, neg_sq, inv_pow,
          Real.sq_sqrt hn_pos.le, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
      rw [hsum_eq]
      field_simp [hn_pos.ne']
    have hT_eq : T_stat n ω =
        2 * (n : ℝ) * tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde) p_star p_tilde :=
      rfl
    have hpart1 : |T_stat n ω - quadFormLp H_r (V n ω)| ≤ ε / 2 := by
      rw [hT_eq, ← hqf_scale, ← mul_assoc (2 * (n : ℝ)) 2⁻¹]
      have hmul_eq : (2 * (n : ℝ)) * tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde)
            p_star p_tilde -
          2 * (n : ℝ) * 2⁻¹ * quadFormVec H_r (p_star - p_tilde) =
          (2 * (n : ℝ)) * (tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde)
            p_star p_tilde -
            2⁻¹ * ∑ j, ∑ k, (p_star j - p_tilde j) *
              (H_r j k * (p_star k - p_tilde k))) := by
        rw [quadFormVec_def]; simp only [Pi.sub_apply]; ring
      rw [hmul_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
      calc (2 * (n : ℝ)) * |tcDivergence C γ (semiDualPotential C γ p_tilde p_tilde)
              p_star p_tilde -
            2⁻¹ * ∑ j, ∑ k, (p_star j - p_tilde j) * (H_r j k * (p_star k - p_tilde k))|
        _ ≤ (2 * (n : ℝ)) * (ε_T * l2NormSq (p_star - p_tilde)) :=
            mul_le_mul_of_nonneg_left htaylor (by positivity)
        _ = ε_T * (2 * (n : ℝ) * l2NormSq (p_star - p_tilde)) := by ring
        _ = ε_T * (2 * ‖V n ω‖ ^ 2) := by rw [hl2_scale]
        _ ≤ ε_T * (2 * (M_B + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hV_lt.le 2) zero_le_two) hε_T.le
        _ = ε / 2 := by
            dsimp only [ε_T]
            have hden : (M_B + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
            field_simp [hden]
            ring
    have hpart2 : |quadFormLp H_r (V n ω) - quadFormLp H_star (V n ω)| < ε / 2 := by
      have hdiff_qf : quadFormLp H_r (V n ω) - quadFormLp H_star (V n ω) =
          ∑ j : Fin m, ∑ k : Fin m,
            (V n ω).ofLp j * ((H_r j k - H_star j k) * (V n ω).ofLp k) := by
        simp only [quadFormLp_def, quadFormVec_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      have habs_le : |quadFormLp H_r (V n ω) - quadFormLp H_star (V n ω)| ≤
          ((m : ℝ) ^ 2 * (M_B + 1) ^ 2) * η_H := by
        rw [hdiff_qf]
        calc |∑ j : Fin m, ∑ k : Fin m,
                (V n ω).ofLp j * ((H_r j k - H_star j k) * (V n ω).ofLp k)|
          _ ≤ ∑ j : Fin m, |∑ k : Fin m,
                (V n ω).ofLp j * ((H_r j k - H_star j k) * (V n ω).ofLp k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin m, ∑ k : Fin m,
                |(V n ω).ofLp j * ((H_r j k - H_star j k) * (V n ω).ofLp k)| :=
              Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin m, ∑ _k : Fin m, (M_B + 1) * (η_H * (M_B + 1)) := by
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
              have hj_le : |(V n ω).ofLp j| ≤ M_B + 1 := (hcoord_le j).trans hV_lt.le
              have hk_le : |(V n ω).ofLp k| ≤ M_B + 1 := (hcoord_le k).trans hV_lt.le
              have hH_le : |H_r j k - H_star j k| ≤ η_H :=
                (hδH_spec j k hpt_simp (lt_of_lt_of_le hpt_dist_H
                  (Finset.inf'_le (fun x : Fin m × Fin m ↦ δ_Hmat x.1 x.2)
                    (Finset.mem_univ (j, k))))).le
              rw [abs_mul ((V n ω).ofLp j), abs_mul (H_r j k - H_star j k)]
              exact mul_le_mul hj_le (mul_le_mul hH_le hk_le (abs_nonneg _) hη_H.le)
                (by positivity) (by linarith)
          _ = ((m : ℝ) ^ 2 * (M_B + 1) ^ 2) * η_H := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hfrac_lt : ((m : ℝ) ^ 2 * (M_B + 1) ^ 2) * η_H < ε / 2 := by
        dsimp only [η_H]
        have heq : ((m : ℝ) ^ 2 * (M_B + 1) ^ 2) *
              (ε / (2 * ((m : ℝ) ^ 2 * (M_B + 1) ^ 2 + 1))) =
            (ε / 2) * (((m : ℝ) ^ 2 * (M_B + 1) ^ 2) / ((m : ℝ) ^ 2 * (M_B + 1) ^ 2 + 1)) := by
          have hden : (m : ℝ) ^ 2 * (M_B + 1) ^ 2 + 1 ≠ 0 := by positivity
          field_simp [hden]
        rw [heq]
        have hfr : ((m : ℝ) ^ 2 * (M_B + 1) ^ 2) / ((m : ℝ) ^ 2 * (M_B + 1) ^ 2 + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        exact (mul_lt_mul_of_pos_left hfr (half_pos hε)).trans_eq (mul_one _)
      exact habs_le.trans_lt hfrac_lt
    have hdist_lt : dist (T_stat n ω) (quadFormLp H_star (V n ω)) < ε := by
      rw [Real.dist_eq]
      have htri : |T_stat n ω - quadFormLp H_star (V n ω)| ≤
          |T_stat n ω - quadFormLp H_r (V n ω)| +
            |quadFormLp H_r (V n ω) - quadFormLp H_star (V n ω)| :=
        abs_sub_le (T_stat n ω) (quadFormLp H_r (V n ω)) (quadFormLp H_star (V n ω))
      linarith
    exact not_le_of_gt hdist_lt hω
  have hmeas_le : P.real {ω | ε ≤ dist (T_stat n ω) (quadFormLp H_star (V n ω))} ≤
      P.real {ω | M_B + 1 ≤ ‖V n ω‖} := measureReal_mono hsub
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hmeas_le.trans_lt ((hN_ev n hn_ev).trans (half_lt_self hη))

end GeneralizedChiSquareLimit

end Papers.arxiv_2610_30144

end
