module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saparya Suresh, Sudheesh K. Kattumannil,
   Sujit Ghosh, "A new categorical correlation measure", arXiv:2610.34932 (v1),
   https://arxiv.org/abs/2610.34932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34932.Consistency
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Chebyshev

/-!
# Asymptotic Normality and $(2R + 1)$-Dimensional Delta Method for $\widehat{\mathrm{CM}}$

Joint $(R + 1)$-dimensional multivariate central limit theorem for
$\mathbf{V}_n = (\widehat{U}, \widehat{U}_1, \dots, \widehat{U}_R)$ (Lemma 3), asymptotic
normality of the oracle and plug-in estimators $\widehat{\mathrm{CM}}^*$ and
$\widehat{\mathrm{CM}}$ under constant within-category dispersion or independence (Theorem 1), and
the full $(2R + 1)$-dimensional delta-method CLT from Section 3 of Suresh, Kattumannil, and Ghosh
(`arXiv:2610.34932v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). See `AsymptoticNormalityDiscrepancy` for the discrete and atomless continuous
variance-discrepancy counterexamples comparing $\mathbf{a}^\top \Sigma \mathbf{a}$ with
$\mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g}$.

## Main declarations

- `uStatVec`, `uStatVecMean`, `uStatVecCovMatrix`, `posSemidef_uStatVecCovMatrix`,
  `tendstoInDistribution_uStatVec`: joint $(R + 1)$-dimensional $U$-statistic CLT (Lemma 3).
- `cmOracleWeight`, `tendstoInDistribution_cmHatOracle`,
  `tendstoInDistribution_cmHat_of_const_within_disp`, `uStatMean_uSubKernel_eq_mul_sq_of_indepFun`,
  `tendstoInDistribution_cmHat_of_indepFun`: asymptotic normality of $\widehat{\mathrm{CM}}^*$ and
  $\widehat{\mathrm{CM}}$ under constant within-category dispersion or independence (Theorem 1).
- `cmFullStatVec`, `cmFullMeanVec`, `cmFullInfluence`, `cmFullCovMatrix`,
  `posSemidef_cmFullCovMatrix`, `tendstoInDistribution_cmFullStatVec`, `cmDeltaLink`, `cmDeltaGrad`,
  `hasFDerivAt_cmDeltaLink`, `tendstoInDistribution_cmHat_deltaMethod`: general
  $(2R + 1)$-dimensional delta-method CLT for $\widehat{\mathrm{CM}}$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_34932

/-! ### 1. Joint Multivariate CLT for $\mathbf{V}_n = (\widehat{U}, \widehat{U}_1, \dots,
\widehat{U}_R)$ (Lemma 3) -/

section JointUStatCLT

/-- Coordinate kernels $(h_0, h_1, \dots, h_R)$ indexed by `Fin (R + 1)`. -/
@[expose] noncomputable def uStatVecKernel {R : ℕ} (i : Fin (R + 1)) :
    (Fin 2 → ℝ × Fin R) → ℝ :=
  Fin.cases uKernel uSubKernel i

/-- Defining formula for `uStatVecKernel`. -/
lemma uStatVecKernel_def {R : ℕ} (i : Fin (R + 1)) :
    uStatVecKernel i = Fin.cases uKernel uSubKernel i := rfl

/-- Zeroth coordinate of `uStatVecKernel` is `uKernel`. -/
@[simp] lemma uStatVecKernel_zero {R : ℕ} : uStatVecKernel (0 : Fin (R + 1)) = uKernel := rfl

/-- Successor coordinate `k.succ` of `uStatVecKernel` is `uSubKernel k`. -/
@[simp] lemma uStatVecKernel_succ {R : ℕ} (k : Fin R) :
    uStatVecKernel k.succ = uSubKernel k := rfl

private lemma isSymmetricKernel_uStatVecKernel {R : ℕ} (i : Fin (R + 1)) :
    IsSymmetricKernel (@uStatVecKernel R i) := by
  induction i using Fin.cases with
  | zero => exact isSymmetricKernel_uKernel
  | succ k => exact isSymmetricKernel_uSubKernel k

/-- Square-integrability of each coordinate kernel `uStatVecKernel i` under $\mu^{\otimes 2}$. -/
lemma memLp_two_uStatVecKernel {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (i : Fin (R + 1)) :
    MemLp (@uStatVecKernel R i) 2 (Measure.pi fun _ : Fin 2 ↦ μ) := by
  induction i using Fin.cases with
  | zero => exact memLp_two_uKernel μ hX
  | succ k => exact memLp_two_uSubKernel μ hX k

/-- Joint $U$-statistic vector $\mathbf{V}_n = (\widehat{U}, \widehat{U}_1, \dots, \widehat{U}_R)$
in `Fin (R + 1) → ℝ` (Lemma 3). -/
@[expose] noncomputable def uStatVec {n R : ℕ} (z : Fin n → ℝ × Fin R) : Fin (R + 1) → ℝ :=
  Fin.cases (uHat z) (fun k ↦ uSubHat k z)

/-- Defining formula for `uStatVec`. -/
lemma uStatVec_def {n R : ℕ} (z : Fin n → ℝ × Fin R) :
    uStatVec z = Fin.cases (uHat z) (fun k ↦ uSubHat k z) := rfl

/-- Zeroth coordinate of `uStatVec` is `uHat`. -/
@[simp] lemma uStatVec_zero {n R : ℕ} (z : Fin n → ℝ × Fin R) : uStatVec z 0 = uHat z := rfl

/-- Successor coordinate `k.succ` of `uStatVec` is `uSubHat k`. -/
@[simp] lemma uStatVec_succ {n R : ℕ} (z : Fin n → ℝ × Fin R) (k : Fin R) :
    uStatVec z k.succ = uSubHat k z := rfl

private lemma uStatVec_apply_eq {n R : ℕ} (z : Fin n → ℝ × Fin R) (i : Fin (R + 1)) :
    uStatVec z i = orderedUStatistic (uStatVecKernel i) z := by
  induction i using Fin.cases with
  | zero => rw [uStatVec_zero, uStatVecKernel_zero, uHat_def]
  | succ k => rw [uStatVec_succ, uStatVecKernel_succ, uSubHat_def]

/-- Population mean vector $\mathbb{E}[\mathbf{V}_n] = (U, U_1, \dots, U_R)$ in
`Fin (R + 1) → ℝ`. -/
@[expose] noncomputable def uStatVecMean {R : ℕ} (μ : Measure (ℝ × Fin R)) : Fin (R + 1) → ℝ :=
  Fin.cases (uStatMean μ uKernel) (fun k ↦ uStatMean μ (uSubKernel k))

/-- Defining formula for `uStatVecMean`. -/
lemma uStatVecMean_def {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    uStatVecMean μ = Fin.cases (uStatMean μ uKernel) (fun k ↦ uStatMean μ (uSubKernel k)) := rfl

/-- Zeroth coordinate of `uStatVecMean` is `uStatMean μ uKernel`. -/
@[simp] lemma uStatVecMean_zero {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    uStatVecMean μ 0 = uStatMean μ uKernel := rfl

/-- Successor coordinate `k.succ` of `uStatVecMean` is `uStatMean μ (uSubKernel k)`. -/
@[simp] lemma uStatVecMean_succ {R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R) :
    uStatVecMean μ k.succ = uStatMean μ (uSubKernel k) := rfl

private lemma uStatVecMean_apply_eq {R : ℕ} (μ : Measure (ℝ × Fin R)) (i : Fin (R + 1)) :
    uStatVecMean μ i = uStatMean μ (uStatVecKernel i) := by
  induction i using Fin.cases with
  | zero => rw [uStatVecMean_zero, uStatVecKernel_zero]
  | succ k => rw [uStatVecMean_succ, uStatVecKernel_succ]

/-- Asymptotic covariance matrix $\Sigma_{ij} = 4\,\mathrm{Cov}(g_{1,i}(Z), g_{1,j}(Z))$ of
$\sqrt{n}(\mathbf{V}_n - \mathbb{E}[\mathbf{V}_n])$ (Lemma 3). -/
@[expose] noncomputable def uStatVecCovMatrix {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    Matrix (Fin (R + 1)) (Fin (R + 1)) ℝ :=
  Matrix.of fun i j ↦
    4 * cov[uStatProj1 μ (uStatVecKernel i), uStatProj1 μ (uStatVecKernel j); μ]

/-- Defining formula for `uStatVecCovMatrix`. -/
lemma uStatVecCovMatrix_def {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    uStatVecCovMatrix μ =
      Matrix.of fun i j ↦
        4 * cov[uStatProj1 μ (uStatVecKernel i), uStatProj1 μ (uStatVecKernel j); μ] := rfl

/-- Entry `(i, j)` of `uStatVecCovMatrix`. -/
@[simp] lemma uStatVecCovMatrix_apply {R : ℕ} (μ : Measure (ℝ × Fin R)) (i j : Fin (R + 1)) :
    uStatVecCovMatrix μ i j =
      4 * cov[uStatProj1 μ (uStatVecKernel i), uStatProj1 μ (uStatVecKernel j); μ] := rfl

private lemma measurePreserving_takeFin_infinitePi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.val)
      (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val,
    (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)
    (MeasurableSet.univ_pi hs)]
  have hpre : (fun (ω : ℕ → α) (i : Fin n) ↦ ω i.val) ⁻¹' (Set.univ.pi s) =
      ((Finset.range n : Finset ℕ) : Set ℕ).pi
        (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.mem_range]
    exact ⟨fun h k hk ↦ by simpa [dite_eq_left hk] using h ⟨k, hk⟩,
      fun h i ↦ by simpa [dite_eq_left i.isLt] using h i.val i.isLt⟩
  rw [hpre, Measure.infinitePi_pi _ fun k hk ↦ by
    rw [dite_eq_left (Finset.mem_range.mp hk)]; exact hs _]
  exact (Finset.prod_bij (fun (i : Fin n) _ ↦ i.val) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ by simp).symm

private lemma tendstoInDistribution_pi_sum_multivariateGaussian {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {V : α → EuclideanSpace ℝ ι} (hV : MemLp V 2 μ) (hmean : ∫ a, V a ∂μ = 0) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → α) ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) := by
  let Pinf : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmk (k : ℕ) := measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ μ) k
  have hmap_k (k : ℕ) : Pinf.map (fun ω : ℕ → α ↦ V (ω k)) = μ.map V := by
    change Pinf.map (V ∘ Function.eval k) = μ.map V
    rw [← AEMeasurable.map_map_of_aemeasurable ((hmk k).map_eq.symm ▸ hV.aemeasurable)
      (hmk k).measurable.aemeasurable, (hmk k).map_eq]
  have hclt_inf : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → α) ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, V (ω k))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ ↦ Pinf)
      (multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) := by
    have hm0 : ∫ ω : ℕ → α, V (ω 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = 0 := by
      have hmap0 : (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω : ℕ → α ↦ ω 0) = μ :=
        (hmk 0).map_eq
      rw [← integral_map (hmk 0).measurable.aemeasurable (hmap0.symm ▸ hV.aestronglyMeasurable),
        hmap0]
      exact hmean
    have hident (k : ℕ) : IdentDistrib (fun ω : ℕ → α ↦ V (ω k)) (fun ω : ℕ → α ↦ V (ω 0))
        Pinf Pinf :=
      ⟨hV.aemeasurable.comp_quasiMeasurePreserving (hmk k).quasiMeasurePreserving,
        hV.aemeasurable.comp_quasiMeasurePreserving (hmk 0).quasiMeasurePreserving,
        (hmap_k k).trans (hmap_k 0).symm⟩
    simpa only [Function.comp_apply, Function.eval, hm0, smul_zero, sub_zero] using
      tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
        (P' := multivariateGaussian 0 (TauCeti.covMatrix (μ.map V))) (Z := id)
        ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ hV.aemeasurable.mk V) fun _ ↦
          hV.aemeasurable.measurable_mk).congr fun k ↦
            (hmk k).quasiMeasurePreserving.ae_eq_comp hV.aemeasurable.ae_eq_mk.symm)
        hident (hV.comp_measurePreserving (hmk 0)) (hmap_k 0 ▸ HasLaw.id)
  have hae (n : ℕ) : AEMeasurable
      (fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i)) (Measure.pi fun _ : Fin n ↦ μ) :=
    (measurable_const_smul (√(n : ℝ))⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hV.aemeasurable.comp_quasiMeasurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving)
  refine ⟨hae, hclt_inf.aemeasurable_limit, ?_⟩
  have hlaw (n : ℕ) :
      (Measure.pi fun _ : Fin n ↦ μ).map
          (fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i)) =
        Pinf.map (fun ω : ℕ → α ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, V (ω k)) := by
    have hmp := measurePreserving_takeFin_infinitePi μ n
    rw [← hmp.map_eq, AEMeasurable.map_map_of_aemeasurable (hmp.map_eq.symm ▸ hae n)
      hmp.measurable.aemeasurable]
    congr 1; funext ω; exact congrArg _ (Fin.sum_univ_eq_sum_range (fun k ↦ V (ω k)) n)
  have hpm (n : ℕ) :
      (⟨(Measure.pi fun _ : Fin n ↦ μ).map
          (fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ • ∑ i : Fin n, V (x i)), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ι)) =
      ⟨Pinf.map (fun ω : ℕ → α ↦ (√(n : ℝ))⁻¹ • ∑ k ∈ Finset.range n, V (ω k)), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hlaw n)
  simpa only [hpm] using hclt_inf.tendsto

private lemma tendstoInDistribution_toLp_of_uStat_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ℕ} (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    {V : ℝ × Fin R → EuclideanSpace ℝ ι} (hV : MemLp V 2 μ) (hmean : ∫ w, V w ∂μ = 0)
    {S : Matrix ι ι ℝ} (hS : TauCeti.covMatrix (μ.map V) = S)
    {X : (n : ℕ) → (Fin n → ℝ × Fin R) → EuclideanSpace ℝ ι}
    (hX_ae : ∀ n, AEMeasurable (X n) (Measure.pi fun _ : Fin n ↦ μ))
    (hsq : ∀ (n : ℕ) (z : Fin n → ℝ × Fin R),
      ∑ j : ι, (X n z j - ((√(n : ℝ))⁻¹ • ∑ m : Fin n, V (z m)) j) ^ 2 =
        ∑ i : Fin (R + 1),
          (√(n : ℝ) * (orderedUStatistic (uStatVecKernel i) z -
            uStatMean μ (uStatVecKernel i) - uStatHajekProj μ (uStatVecKernel i) z)) ^ 2) :
    TendstoInDistribution X atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) (multivariateGaussian 0 S) := by
  have hclt_lin : TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦ (√(n : ℝ))⁻¹ • ∑ m : Fin n, V (z m))
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) (multivariateGaussian 0 S) := by
    simpa only [hS] using tendstoInDistribution_pi_sum_multivariateGaussian μ hV hmean
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt_lin hX_ae fun ε hε ↦ ?_
  let δ : ℝ := ε / √((R + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := by positivity
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_measureReal_abs_sqrt_mul_sub_uStatHajekProj_ge μ
          (isSymmetricKernel_uStatVecKernel i) (memLp_two_uStatVecKernel μ hX i) hδ)
  have hsub : {z : Fin n → ℝ × Fin R |
      ε ≤ dist (X n z) ((√(n : ℝ))⁻¹ • ∑ m : Fin n, V (z m))} ⊆
      ⋃ i : Fin (R + 1), {z : Fin n → ℝ × Fin R |
        δ ≤ |√(n : ℝ) * (orderedUStatistic (uStatVecKernel i) z -
          uStatMean μ (uStatVecKernel i) - uStatHajekProj μ (uStatVecKernel i) z)|} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hz ⊢
    by_contra! hlt
    have hsum_lt : ∑ j : ι, (X n z j - ((√(n : ℝ))⁻¹ • ∑ m : Fin n, V (z m)) j) ^ 2 < ε ^ 2 := by
      rw [hsq]
      calc ∑ i : Fin (R + 1),
            (√(n : ℝ) * (orderedUStatistic (uStatVecKernel i) z -
              uStatMean μ (uStatVecKernel i) - uStatHajekProj μ (uStatVecKernel i) z)) ^ 2
          < ∑ _ : Fin (R + 1), δ ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
              rw [← sq_abs]
              exact pow_lt_pow_left₀ (hlt i) (abs_nonneg _) two_ne_zero
        _ = ((R + 1 : ℕ) : ℝ) * δ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ε ^ 2 := by
            dsimp [δ]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            field_simp [(Nat.cast_pos.mpr (Nat.succ_pos R)).ne']
    have hdist_lt : dist (X n z) ((√(n : ℝ))⁻¹ • ∑ m : Fin n, V (z m)) < ε := by
      rw [EuclideanSpace.dist_eq]
      simp_rw [Real.dist_eq, sq_abs]
      exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt).trans_eq
        (Real.sqrt_sq hε.le)
    exact not_le_of_gt hdist_lt hz
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

private noncomputable def uStatVecInfluence {R : ℕ} (μ : Measure (ℝ × Fin R)) (w : ℝ × Fin R) :
    EuclideanSpace ℝ (Fin (R + 1)) :=
  WithLp.toLp 2 (fun i : Fin (R + 1) ↦ 2 * uStatProj1 μ (uStatVecKernel i) w)

private lemma memLp_two_uStatVecInfluence {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    MemLp (uStatVecInfluence μ) 2 μ :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (R + 1) ↦ ℝ)).symm.toContinuousLinearMap.comp_memLp'
    (memLp_pi_iff.mpr fun i ↦
      (memLp_two_uStatProj1 μ (memLp_two_uStatVecKernel μ hX i)).const_mul 2)

private lemma integral_uStatVecInfluence {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    ∫ w, uStatVecInfluence μ w ∂μ = 0 := by
  ext i
  rw [eval_integral_piLp (q := 2) (fun j ↦
      ((memLp_two_uStatProj1 μ (memLp_two_uStatVecKernel μ hX j)).const_mul 2).integrable
        one_le_two) i,
    PiLp.zero_apply]
  change ∫ w, 2 * uStatProj1 μ (uStatVecKernel i) w ∂μ = 0
  rw [integral_const_mul,
    integral_uStatProj1 μ ((memLp_two_uStatVecKernel μ hX i).integrable one_le_two), mul_zero]

private lemma covMatrix_uStatVecInfluence {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    TauCeti.covMatrix (μ.map (uStatVecInfluence μ)) = uStatVecCovMatrix μ := by
  ext i j
  rw [covMatrix_map_apply (memLp_two_uStatVecInfluence μ hX) i j, uStatVecCovMatrix_apply]
  change cov[fun w ↦ 2 * uStatProj1 μ (uStatVecKernel i) w,
      fun w ↦ 2 * uStatProj1 μ (uStatVecKernel j) w; μ] = _
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- The joint $(R + 1) \times (R + 1)$ asymptotic covariance matrix `uStatVecCovMatrix μ` is
symmetric positive semidefinite. -/
theorem posSemidef_uStatVecCovMatrix {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    (uStatVecCovMatrix μ).PosSemidef :=
  covMatrix_uStatVecInfluence μ hX ▸
    posSemidef_covMatrix_map (memLp_two_uStatVecInfluence μ hX)

/-- **Lemma 3 (Joint multivariate CLT for $\mathbf{V}_n = (\widehat{U}, \widehat{U}_1, \dots,
\widehat{U}_R)$)**: $\sqrt{n}(\mathbf{V}_n - \mathbb{E}[\mathbf{V}_n])$ converges in distribution
under $\mu^{\otimes n}$ to $\mathcal{N}_{R+1}(\mathbf{0}, \Sigma)$ in
`EuclideanSpace ℝ (Fin (R + 1))`. -/
theorem tendstoInDistribution_uStatVec {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦
        WithLp.toLp 2 (√(n : ℝ) • (uStatVec z - uStatVecMean μ)))
      atTop (id : EuclideanSpace ℝ (Fin (R + 1)) → EuclideanSpace ℝ (Fin (R + 1)))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (multivariateGaussian 0 (uStatVecCovMatrix μ)) := by
  refine tendstoInDistribution_toLp_of_uStat_sq μ hX
    (memLp_two_uStatVecInfluence μ hX) (integral_uStatVecInfluence μ hX)
    (covMatrix_uStatVecInfluence μ hX) (fun n ↦
      (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (R + 1) ↦ ℝ)).symm.continuous.measurable.comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun i ↦ by
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, uStatVec_apply_eq,
            uStatVecMean_apply_eq]
          exact (((memLp_two_orderedUStatistic_pi μ
            (memLp_two_uStatVecKernel μ hX i)).sub (memLp_const _)).const_mul _).aemeasurable))
    fun n z ↦ Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_
  rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  simp only [uStatVecInfluence, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    uStatVec_apply_eq, uStatVecMean_apply_eq]
  have hproj := sqrt_mul_uStatHajekProj (n := n) μ (uStatVecKernel i) z
  push_cast at hproj; norm_num at hproj; rw [← hproj]; ring

end JointUStatCLT

/-! ### 2. Asymptotic Normality of $\widehat{\mathrm{CM}}^*$ and $\widehat{\mathrm{CM}}$
(Theorem 1) -/

section TheoremOne

/-- Oracle linear weight vector $\mathbf{a} = (1, -1/p_1, \dots, -1/p_R)$ in
`Fin (R + 1) → ℝ`. -/
@[expose] noncomputable def cmOracleWeight {R : ℕ} (p : Fin R → ℝ) : Fin (R + 1) → ℝ :=
  Fin.cases 1 (fun k ↦ -(p k)⁻¹)

/-- Defining formula for `cmOracleWeight`. -/
lemma cmOracleWeight_def {R : ℕ} (p : Fin R → ℝ) :
    cmOracleWeight p = Fin.cases 1 (fun k ↦ -(p k)⁻¹) := rfl

/-- Zeroth coordinate of `cmOracleWeight p` is `1`. -/
@[simp]
lemma cmOracleWeight_zero {R : ℕ} (p : Fin R → ℝ) : cmOracleWeight p 0 = 1 := rfl

/-- Successor coordinate `k.succ` of `cmOracleWeight p` is `-(p k)⁻¹`. -/
@[simp]
lemma cmOracleWeight_succ {R : ℕ} (p : Fin R → ℝ) (k : Fin R) :
    cmOracleWeight p k.succ = -(p k)⁻¹ := rfl

/-- **Theorem 1 (Oracle asymptotic normality)**: $\sqrt{n}(\widehat{\mathrm{CM}}^* - \mathrm{CM})$
converges in distribution under $\mu^{\otimes n}$ to $\mathcal{N}(0, \mathbf{a}^\top \Sigma
\mathbf{a})$ where $\mathbf{a} = (1, -1/p_1, \dots, -1/p_R)$. -/
theorem tendstoInDistribution_cmHatOracle {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦
        √(n : ℝ) * (cmHatOracle (catProb μ) z - cmUnivariate μ))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0
        (NNReal.mk
          (cmOracleWeight (catProb μ) ⬝ᵥ
            (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)))
          ((posSemidef_uStatVecCovMatrix μ hX).dotProduct_mulVec_nonneg
            (cmOracleWeight (catProb μ))))) := by
  let u₀ : EuclideanSpace ℝ (Fin (R + 1)) := WithLp.toLp 2 (cmOracleWeight (catProb μ))
  have hclt := tendstoInDistribution_uStatVec μ hX
  have hS := posSemidef_uStatVecCovMatrix μ hX
  have hpt (n : ℕ) (z : Fin n → ℝ × Fin R) :
      ⟪WithLp.toLp 2 (√(n : ℝ) • (uStatVec z - uStatVecMean μ)), u₀⟫ =
        √(n : ℝ) * (cmHatOracle (catProb μ) z - cmUnivariate μ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp only [u₀, RCLike.inner_apply, conj_trivial, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      cmOracleWeight_zero, cmOracleWeight_succ, uStatVec_zero, uStatVec_succ,
      uStatVecMean_zero, uStatVecMean_succ, cmHatOracle_def, cmUnivariate_eq_sub_sum μ hX,
      div_eq_mul_inv]
    have hsum :
        (∑ i : Fin R, -(catProb μ i)⁻¹ * (√(n : ℝ) * (uSubHat i z - uStatMean μ (uSubKernel i)))) =
        -(√(n : ℝ) * ((∑ x : Fin R, uSubHat x z * (catProb μ x)⁻¹) -
          ∑ x : Fin R, uStatMean μ (uSubKernel x) * (catProb μ x)⁻¹)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    ring
  simpa only [inner_zero_left, hpt] using
    (tendstoInDistribution_multivariateGaussian_iff hS hclt.forall_aemeasurable HasLaw.id).mp
      hclt u₀

private lemma tendsto_measureReal_abs_scale_mul_sqrt_pHat_ge {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ] (k : Fin R)
    {A : (n : ℕ) → (Fin n → ℝ × Fin R) → ℝ}
    (hA : ∀ ε > 0, Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {z : Fin n → ℝ × Fin R | ε ≤ |A n z|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {z : Fin n → ℝ × Fin R |
          ε ≤ |A n z * (√(n : ℝ) * (pHat k z - catProb μ k))|})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  let M : ℝ := √(2 / η) + 1
  have hM : 0 < M := by positivity
  have hM_sq : 2 / η < M ^ 2 := by
    calc 2 / η = √(2 / η) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < M ^ 2 := pow_lt_pow_left₀ (by dsimp [M]; linarith) (Real.sqrt_nonneg _) two_ne_zero
  let δ : ℝ := ε / M
  have hδ : 0 < δ := div_pos hε hM
  filter_upwards [(hA δ hδ).eventually (gt_mem_nhds (half_pos hη)),
    eventually_ge_atTop 1] with n hAn hn1
  let Pn : Measure (Fin n → ℝ × Fin R) := Measure.pi fun _ : Fin n ↦ μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let φ : ℝ × Fin R → ℝ := fun w ↦ (if w.2 = k then (1 : ℝ) else 0) - catProb μ k
  have hφ_bdd : ∀ w, |φ w| ≤ 1 := fun w ↦ by
    dsimp [φ]
    have hp0 : 0 ≤ catProb μ k := measureReal_nonneg
    have hp1 : catProb μ k ≤ 1 := measureReal_le_one
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hφ_mem : MemLp φ 2 μ :=
    memLp_of_bounded (a := -1) (b := 1) (Eventually.of_forall fun w ↦ abs_le.mp (hφ_bdd w))
      ((measurable_catInd k).sub measurable_const).aestronglyMeasurable 2
  have hφ_mean : ∫ w, φ w ∂μ = 0 := by
    dsimp [φ]
    rw [integral_sub (integrable_catInd μ k) (integrable_const _), integral_catInd μ k,
      integral_const, probReal_univ, one_smul, sub_self]
  let S : (Fin n → ℝ × Fin R) → ℝ := fun z ↦ √(n : ℝ) * (pHat k z - catProb μ k)
  have hS_eq : S = fun z ↦ (√(n : ℝ))⁻¹ * ∑ m : Fin n, φ (z m) := by
    ext z; dsimp [S, φ]; rw [pHat_def]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc,
      show √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ by
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le],
      show √(n : ℝ) * catProb μ k = (√(n : ℝ))⁻¹ * ((n : ℝ) * catProb μ k) by
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]; ring]
    ring
  have hS_mem : MemLp S 2 Pn := by
    rw [hS_eq]
    exact (memLp_finsetSum Finset.univ fun m _ ↦
      hφ_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) m)).const_mul _
  have hS_sq : ∫ z, (S z) ^ 2 ∂Pn ≤ 1 := by
    simp_rw [hS_eq, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
    rw [integral_const_mul]
    have hsum_mem (m : Fin n) : MemLp (fun z : Fin n → ℝ × Fin R ↦ φ (z m)) 2 Pn :=
      hφ_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) m)
    have hmean_m (m : Fin n) : ∫ z : Fin n → ℝ × Fin R, φ (z m) ∂Pn = 0 := by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) m
      rw [← integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hφ_mem.aestronglyMeasurable), hmp.map_eq, hφ_mean]
    have hsum_int :
        ∫ z, (∑ m : Fin n, φ (z m)) ^ 2 ∂Pn =
          Var[fun z : Fin n → ℝ × Fin R ↦ ∑ m : Fin n, φ (z m); Pn] := by
      rw [variance_eq_integral (memLp_finsetSum Finset.univ fun m _ ↦ hsum_mem m).aemeasurable,
        integral_finsetSum Finset.univ fun m _ ↦ (hsum_mem m).integrable one_le_two]
      simp_rw [hmean_m, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_zero, sub_zero]
    rw [hsum_int,
      show (fun z : Fin n → ℝ × Fin R ↦ ∑ m : Fin n, φ (z m)) =
        ∑ m : Fin n, fun z : Fin n → ℝ × Fin R ↦ φ (z m) from
        funext fun z ↦ (Finset.sum_apply z Finset.univ
          (fun m (w : Fin n → ℝ × Fin R) ↦ φ (w m))).symm,
      variance_sum_pi (fun _ : Fin n ↦ hφ_mem),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn_pos.ne']
    refine (variance_le_expectation_sq hφ_mem.aestronglyMeasurable).trans ?_
    calc ∫ w, (φ w) ^ 2 ∂μ
        ≤ ∫ _, (1 : ℝ) ∂μ :=
          integral_mono hφ_mem.integrable_sq (integrable_const _) fun w ↦ by
            rw [← sq_abs (φ w)]; nlinarith [hφ_bdd w, abs_nonneg (φ w)]
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hB_tail : Pn.real {z | M ≤ |S z|} < η / 2 := by
    have hle : Pn.real {z | M ≤ |S z|} ≤ (∫ z, (S z) ^ 2 ∂Pn) / M ^ 2 := by
      refine ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) ?_
      simpa only [Real.norm_eq_abs, sq_abs] using TauCeti.meas_ge_le_integral_norm_sq_div_sq
        ((memLp_two_iff_integrable_sq_norm hS_mem.aestronglyMeasurable).mp hS_mem) hM
    have hmul_gt : 2 < M ^ 2 * η := (div_lt_iff₀ hη).mp hM_sq
    have hdiv_lt : (1 : ℝ) / M ^ 2 < η / 2 := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hM) zero_lt_two]; linarith
    exact hle.trans_lt ((div_le_div_of_nonneg_right hS_sq (sq_nonneg M)).trans_lt hdiv_lt)
  have hsub : {z : Fin n → ℝ × Fin R | ε ≤ |A n z * S z|} ⊆
      {z | δ ≤ |A n z|} ∪ {z | M ≤ |S z|} := by
    intro z hz; simp only [Set.mem_union, Set.mem_ofPred_eq] at hz ⊢; by_contra! hlt
    have habs : |A n z * S z| < ε := by
      rw [abs_mul]
      calc |A n z| * |S z| < δ * M := mul_lt_mul'' hlt.1 hlt.2 (abs_nonneg _) (abs_nonneg _)
        _ = ε := by dsimp [δ]; field_simp [hM.ne']
    exact not_le_of_gt habs hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- Under constant within-category dispersion $U_k = c p_k^2$ with $p_k > 0$, the scaled plug-in
discrepancy $\sqrt{n}(\widehat{\mathrm{CM}} - \widehat{\mathrm{CM}}^*)$ converges to $0$ in
probability. -/
theorem tendsto_measureReal_abs_sqrt_mul_cmHat_sub_cmHatOracle_ge {R : ℕ}
    (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hdisp : ∃ c : ℝ, ∀ k : Fin R, uStatMean μ (uSubKernel k) = c * (catProb μ k) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {z : Fin n → ℝ × Fin R |
          ε ≤ |√(n : ℝ) * (cmHat z - cmHatOracle (catProb μ) z)|})
      atTop (𝓝 0) := by
  obtain ⟨c, hc⟩ := hdisp
  rw [← tendsto_add_atTop_iff_nat 1]
  let A (k : Fin R) (n : ℕ) (z : Fin n → ℝ × Fin R) : ℝ :=
    uSubHat k z * ((catProb μ k)⁻¹ * (pHat k z)⁻¹) - c
  let B (k : Fin R) (n : ℕ) (z : Fin n → ℝ × Fin R) : ℝ :=
    A k n z * (√(n : ℝ) * (pHat k z - catProb μ k))
  have hsum_lim : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      {z : Fin (n + 1) → ℝ × Fin R | ε ≤ |∑ k : Fin R, B k (n + 1) z|}) atTop (𝓝 0) := by
    refine tendsto_measureReal_abs_finsetSum_ge Finset.univ (fun k _ δ hδ ↦ ?_) hε
    have hA_lim (γ : ℝ) (hγ : 0 < γ) :
        Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
            {z : Fin n → ℝ × Fin R | γ ≤ |A k n z|})
          atTop (𝓝 0) := by
      have hval : uStatMean μ (uSubKernel k) * ((catProb μ k)⁻¹ * (catProb μ k)⁻¹) = c := by
        rw [hc k]; field_simp [(hp k).ne']
      simpa only [A, hval] using
        tendsto_measureReal_abs_mul_tendsto_zero
          (a := uStatMean μ (uSubKernel k)) (b := (catProb μ k)⁻¹ * (catProb μ k)⁻¹)
          (fun τ hτ ↦ tendsto_measureReal_abs_uSubHat_sub_ge μ hX k hτ)
          (fun τ hτ ↦ tendsto_measureReal_abs_mul_tendsto_zero
            (a := (catProb μ k)⁻¹) (b := (catProb μ k)⁻¹)
            (fun η hη ↦ by
              simp only [sub_self, abs_zero]
              refine tendsto_const_nhds.congr fun n ↦ ?_
              have hemp : {z : Fin n → ℝ × Fin R | η ≤ (0 : ℝ)} = ∅ :=
                Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hη h
              rw [hemp, measureReal_empty])
            (fun η hη ↦ by
              simpa only [sub_zero, abs_sub_comm] using
                tendsto_measureReal_abs_inv_sub_ge (hp k)
                  (fun σ hσ ↦ tendsto_measureReal_abs_pHat_sub_ge μ k hσ) hη) hτ) hγ
    exact (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_measureReal_abs_scale_mul_sqrt_pHat_ge μ k hA_lim hδ)
  have hp_pos_lim : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
      (⋃ k : Fin R, {z : Fin (n + 1) → ℝ × Fin R | pHat k z ≤ 0})) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_iUnion_fintype_le _) ?_
    have hsum0 : Tendsto
        (fun n : ℕ ↦ ∑ k : Fin R, (Measure.pi fun _ : Fin (n + 1) ↦ μ).real
          {z : Fin (n + 1) → ℝ × Fin R | pHat k z ≤ 0})
        atTop (𝓝 (∑ _ : Fin R, (0 : ℝ))) := by
      refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun z hz ↦ ?_)
        ((tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_measureReal_abs_pHat_sub_ge μ k (half_pos (hp k))))
      simp only [Set.mem_ofPred_eq] at hz ⊢
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hp k])]; linarith [hp k]
    simpa only [Finset.sum_const_zero] using hsum0
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa using hsum_lim.add hp_pos_lim)
  have hsub : {z : Fin (n + 1) → ℝ × Fin R |
      ε ≤ |√((n + 1 : ℕ) : ℝ) * (cmHat z - cmHatOracle (catProb μ) z)|} ⊆
      {z | ε ≤ |∑ k : Fin R, B k (n + 1) z|} ∪
        ⋃ k : Fin R, {z : Fin (n + 1) → ℝ × Fin R | pHat k z ≤ 0} := by
    intro z hz; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion] at hz ⊢
    by_cases hpos : ∀ k : Fin R, 0 < pHat k z
    · left
      have hsum0 : ∑ k : Fin R, c * (√((n + 1 : ℕ) : ℝ) * (pHat k z - catProb μ k)) = 0 := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
          sum_pHat_eq_one (Nat.succ_pos n) z, sum_catProb_eq_one μ, sub_self, mul_zero, mul_zero]
      have hid : √((n + 1 : ℕ) : ℝ) * (cmHat z - cmHatOracle (catProb μ) z) =
          ∑ k : Fin R, B k (n + 1) z := by
        have hdiff : √((n + 1 : ℕ) : ℝ) * (cmHat z - cmHatOracle (catProb μ) z) =
            ∑ k : Fin R, (uSubHat k z * ((catProb μ k)⁻¹ * (pHat k z)⁻¹)) *
              (√((n + 1 : ℕ) : ℝ) * (pHat k z - catProb μ k)) := by
          simp only [cmHat_def, cmHatOracle_def]
          rw [show uHat z - ∑ k : Fin R, uSubHat k z / pHat k z -
              (uHat z - ∑ k : Fin R, uSubHat k z / catProb μ k) =
              ∑ k : Fin R, (uSubHat k z / catProb μ k - uSubHat k z / pHat k z) by
            rw [Finset.sum_sub_distrib]; ring, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [(hp k).ne', (hpos k).ne']
        rw [hdiff, ← sub_zero (∑ k : Fin R, _), ← hsum0, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by dsimp [B, A]; ring
      rwa [← hid]
    · right; push Not at hpos; exact hpos
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Theorem 1 (Plug-in asymptotic normality under constant within-category dispersion)**: when
$p_k > 0$ and $U_k = c p_k^2$ for all $k$, $\sqrt{n}(\widehat{\mathrm{CM}} - \mathrm{CM})$
converges in distribution to the oracle Gaussian limit $\mathcal{N}(0, \mathbf{a}^\top \Sigma
\mathbf{a})$. -/
theorem tendstoInDistribution_cmHat_of_const_within_disp {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k)
    (hdisp : ∃ c : ℝ, ∀ k : Fin R, uStatMean μ (uSubKernel k) = c * (catProb μ k) ^ 2) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦ √(n : ℝ) * (cmHat z - cmUnivariate μ))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0
        (NNReal.mk
          (cmOracleWeight (catProb μ) ⬝ᵥ
            (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)))
          ((posSemidef_uStatVecCovMatrix μ hX).dotProduct_mulVec_nonneg
            (cmOracleWeight (catProb μ))))) := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_cmHatOracle μ hX)
    (fun n ↦ (measurable_const.mul (measurable_cmHat.sub measurable_const)).aemeasurable)
    fun ε hε ↦ ?_
  have hdist (n : ℕ) (z : Fin n → ℝ × Fin R) :
      dist (√(n : ℝ) * (cmHat z - cmUnivariate μ))
        (√(n : ℝ) * (cmHatOracle (catProb μ) z - cmUnivariate μ)) =
        |√(n : ℝ) * (cmHat z - cmHatOracle (catProb μ) z)| := by
    rw [Real.dist_eq]; congr 1; ring
  simp_rw [hdist]
  exact tendsto_measureReal_abs_sqrt_mul_cmHat_sub_cmHatOracle_ge μ hX hp hdisp hε

/-- Under independence $X \perp Y$, the sub-kernel expectations satisfy $U_k = U p_k^2$. -/
theorem uStatMean_uSubKernel_eq_mul_sq_of_indepFun {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hind : IndepFun Prod.fst Prod.snd μ) (k : Fin R) :
    uStatMean μ (uSubKernel k) = uStatMean μ uKernel * (catProb μ k) ^ 2 := by
  rw [uStatMean_uSubKernel, uStatMean_uKernel]
  have hind_k : IndepFun Prod.fst (fun w : ℝ × Fin R ↦ if w.2 = k then (1 : ℝ) else 0) μ :=
    hind.comp measurable_id (measurable_of_finite fun y : Fin R ↦ if y = k then (1 : ℝ) else 0)
  have hk_aes : AEStronglyMeasurable (fun w : ℝ × Fin R ↦ if w.2 = k then (1 : ℝ) else 0) μ :=
    (integrable_catInd μ k).aestronglyMeasurable
  have hf_int : Integrable (fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦ |z.1.1 - z.2.1|) (μ.prod μ) :=
    ((measurePreserving_fst.integrable_comp_of_integrable (hX.integrable one_le_two)).sub
      (measurePreserving_snd.integrable_comp_of_integrable (hX.integrable one_le_two))).abs
  have hg_int : Integrable (fun z : (ℝ × Fin R) × (ℝ × Fin R) ↦
      |z.1.1 - z.2.1| * (if z.1.2 = k ∧ z.2.2 = k then 1 else 0)) (μ.prod μ) :=
    hf_int.mono' (hf_int.aestronglyMeasurable.mul
      (Measurable.ite ((measurable_snd.comp measurable_fst) (measurableSet_singleton k) |>.inter
        ((measurable_snd.comp measurable_snd) (measurableSet_singleton k)))
        measurable_const measurable_const).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (by split_ifs <;> norm_num))]
        split_ifs <;> simp)
  have hinner (w₁ : ℝ × Fin R) :
      ∫ w₂ : ℝ × Fin R,
          |w₁.1 - w₂.1| * (if w₁.2 = k ∧ w₂.2 = k then (1 : ℝ) else 0) ∂μ =
        (if w₁.2 = k then (1 : ℝ) else 0) *
          ((∫ w₂ : ℝ × Fin R, |w₁.1 - w₂.1| ∂μ) * catProb μ k) := by
    have hpt (w₂ : ℝ × Fin R) :
        |w₁.1 - w₂.1| * (if w₁.2 = k ∧ w₂.2 = k then (1 : ℝ) else 0) =
          (if w₁.2 = k then (1 : ℝ) else 0) *
            (|w₁.1 - w₂.1| * (if w₂.2 = k then (1 : ℝ) else 0)) := by
      split_ifs <;> simp_all
    simp_rw [hpt, integral_const_mul]
    congr 1
    have hind_x : IndepFun (fun w₂ : ℝ × Fin R ↦ |w₁.1 - w₂.1|)
        (fun w₂ : ℝ × Fin R ↦ if w₂.2 = k then (1 : ℝ) else 0) μ :=
      hind_k.comp (measurable_const.sub measurable_id).norm measurable_id
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_x
      ((measurable_const.sub measurable_fst).norm).aestronglyMeasurable hk_aes,
      integral_catInd μ k]
  rw [integral_prod _ hg_int, integral_prod _ hf_int]
  simp_rw [hinner]
  have houter_cont : Continuous (fun x : ℝ ↦ ∫ w₂ : ℝ × Fin R, |x - w₂.1| ∂μ) := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦
      continuousAt_of_dominated (bound := fun w₂ : ℝ × Fin R ↦ 1 + |x₀ - w₂.1|)
        (Eventually.of_forall fun x ↦
          ((measurable_const.sub measurable_fst).norm).aestronglyMeasurable)
        ?_ ((integrable_const (1 : ℝ)).add
          ((integrable_const x₀).sub (hX.integrable one_le_two)).abs)
        (Eventually.of_forall fun w₂ ↦ (continuous_id.sub continuous_const).norm.continuousAt)
    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine Eventually.of_forall fun w₂ ↦ ?_
    rw [Real.norm_eq_abs, abs_abs]
    have hx1 : |x - x₀| ≤ 1 := (Real.dist_eq x x₀ ▸ Metric.mem_ball.mp hx).le
    linarith [abs_sub_le x x₀ w₂.1]
  have houter_ind : IndepFun (fun w₁ : ℝ × Fin R ↦ if w₁.2 = k then (1 : ℝ) else 0)
      (fun w₁ : ℝ × Fin R ↦ ∫ w₂ : ℝ × Fin R, |w₁.1 - w₂.1| ∂μ) μ :=
    hind_k.symm.comp measurable_id houter_cont.measurable
  simp_rw [show ∀ w₁ : ℝ × Fin R,
      (if w₁.2 = k then (1 : ℝ) else 0) * ((∫ w₂ : ℝ × Fin R, |w₁.1 - w₂.1| ∂μ) * catProb μ k) =
        catProb μ k * ((if w₁.2 = k then (1 : ℝ) else 0) * ∫ w₂ : ℝ × Fin R, |w₁.1 - w₂.1| ∂μ)
      from fun _ ↦ by ring]
  rw [integral_const_mul,
    ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral houter_ind hk_aes
      (houter_cont.comp continuous_fst).aestronglyMeasurable,
    integral_catInd μ k]
  ring

/-- **Theorem 1 (Null / independent plug-in asymptotic normality)**: under $X \perp Y$ with
$p_k > 0$, $\sqrt{n}(\widehat{\mathrm{CM}} - \mathrm{CM})$ converges in distribution to
$\mathcal{N}(0, \mathbf{a}^\top \Sigma \mathbf{a})$. -/
theorem tendstoInDistribution_cmHat_of_indepFun {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hind : IndepFun Prod.fst Prod.snd μ) (hp : ∀ k : Fin R, 0 < catProb μ k) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦ √(n : ℝ) * (cmHat z - cmUnivariate μ))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0
        (NNReal.mk
          (cmOracleWeight (catProb μ) ⬝ᵥ
            (uStatVecCovMatrix μ).mulVec (cmOracleWeight (catProb μ)))
          ((posSemidef_uStatVecCovMatrix μ hX).dotProduct_mulVec_nonneg
            (cmOracleWeight (catProb μ))))) :=
  tendstoInDistribution_cmHat_of_const_within_disp μ hX hp
    ⟨uStatMean μ uKernel, fun k ↦ uStatMean_uSubKernel_eq_mul_sq_of_indepFun μ hX hind k⟩

end TheoremOne

/-! ### 3. General $(2R + 1)$-Dimensional Delta Method for $\widehat{\mathrm{CM}}$ -/

section DeltaMethod

/-- Index `0` in `Fin (2 * R + 1)` corresponding to $\widehat{U}$. -/
@[expose] def uIdx {R : ℕ} : Fin (2 * R + 1) := ⟨0, by omega⟩

/-- Index `k + 1` in `Fin (2 * R + 1)` corresponding to $\widehat{U}_k$. -/
@[expose] def uSubIdx {R : ℕ} (k : Fin R) : Fin (2 * R + 1) := ⟨k.val + 1, by omega⟩

/-- Index `R + 1 + k` in `Fin (2 * R + 1)` corresponding to $\widehat{p}_k$. -/
@[expose] def pIdx {R : ℕ} (k : Fin R) : Fin (2 * R + 1) := ⟨R + 1 + k.val, by omega⟩

/-- Pack $(u, (u_k)_{k < R}, (p_k)_{k < R})$ into `Fin (2 * R + 1) → ℝ`. -/
@[expose] noncomputable def mkFullVec {R : ℕ} (u : ℝ) (uSub p : Fin R → ℝ) :
    Fin (2 * R + 1) → ℝ :=
  fun j ↦
    if hj0 : j.val = 0 then u
    else if hjR : j.val ≤ R then uSub ⟨j.val - 1, by omega⟩
    else p ⟨j.val - (R + 1), by omega⟩

/-- Defining formula for `mkFullVec`. -/
lemma mkFullVec_def {R : ℕ} (u : ℝ) (uSub p : Fin R → ℝ) :
    mkFullVec u uSub p = fun j ↦
      if hj0 : j.val = 0 then u
      else if hjR : j.val ≤ R then uSub ⟨j.val - 1, by omega⟩
      else p ⟨j.val - (R + 1), by omega⟩ := rfl

/-- Evaluation of `mkFullVec` at `uIdx`. -/
@[simp] lemma mkFullVec_uIdx {R : ℕ} (u : ℝ) (uSub p : Fin R → ℝ) :
    mkFullVec u uSub p uIdx = u := by simp [mkFullVec_def, uIdx]

/-- Evaluation of `mkFullVec` at `uSubIdx k`. -/
@[simp] lemma mkFullVec_uSubIdx {R : ℕ} (u : ℝ) (uSub p : Fin R → ℝ) (k : Fin R) :
    mkFullVec u uSub p (uSubIdx k) = uSub k := by simp [mkFullVec_def, uSubIdx]

/-- Evaluation of `mkFullVec` at `pIdx k`. -/
@[simp] lemma mkFullVec_pIdx {R : ℕ} (u : ℝ) (uSub p : Fin R → ℝ) (k : Fin R) :
    mkFullVec u uSub p (pIdx k) = p k := by
  rw [mkFullVec_def]; dsimp only [pIdx]
  rw [dite_eq_right (fun h ↦ by omega), dite_eq_right (fun h ↦ by omega)]
  congr 1; ext; dsimp; omega

/-- Split a sum over `Fin (2 * R + 1)` into `uIdx`, `uSubIdx`, and `pIdx` components. -/
lemma sum_fin_two_mul_add_one {R : ℕ} (f : Fin (2 * R + 1) → ℝ) :
    ∑ j : Fin (2 * R + 1), f j =
      f uIdx + (∑ k : Fin R, f (uSubIdx k)) + ∑ k : Fin R, f (pIdx k) := by
  rw [Fin.sum_univ_succ]
  have hconv : (∑ j : Fin (2 * R), f j.succ) =
      ∑ j : Fin (R + R), f ((finCongr (by omega : R + R = 2 * R) j).succ) :=
    Fintype.sum_equiv (finCongr (by omega : R + R = 2 * R)).symm _ _ fun j ↦ by simp
  rw [hconv, Fin.sum_univ_add, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg (f uIdx + ·) ?_) ?_
  · exact Finset.sum_congr rfl fun k _ ↦ congrArg f (Fin.ext rfl)
  · exact Finset.sum_congr rfl fun k _ ↦ congrArg f (Fin.ext (by dsimp [pIdx]; omega))

/-- Full $(2R + 1)$-dimensional estimator vector $(\widehat{U}, \widehat{U}_1, \dots,
\widehat{U}_R, \widehat{p}_1, \dots, \widehat{p}_R)$. -/
@[expose] noncomputable def cmFullStatVec {n R : ℕ} (z : Fin n → ℝ × Fin R) :
    Fin (2 * R + 1) → ℝ :=
  mkFullVec (uHat z) (fun k ↦ uSubHat k z) (fun k ↦ pHat k z)

/-- Defining formula for `cmFullStatVec`. -/
lemma cmFullStatVec_def {n R : ℕ} (z : Fin n → ℝ × Fin R) :
    cmFullStatVec z = mkFullVec (uHat z) (fun k ↦ uSubHat k z) (fun k ↦ pHat k z) := rfl

/-- Evaluation of `cmFullStatVec` at `uIdx`. -/
@[simp] lemma cmFullStatVec_uIdx {n R : ℕ} (z : Fin n → ℝ × Fin R) :
    cmFullStatVec z uIdx = uHat z := mkFullVec_uIdx _ _ _

/-- Evaluation of `cmFullStatVec` at `uSubIdx k`. -/
@[simp] lemma cmFullStatVec_uSubIdx {n R : ℕ} (z : Fin n → ℝ × Fin R) (k : Fin R) :
    cmFullStatVec z (uSubIdx k) = uSubHat k z := mkFullVec_uSubIdx _ _ _ k

/-- Evaluation of `cmFullStatVec` at `pIdx k`. -/
@[simp] lemma cmFullStatVec_pIdx {n R : ℕ} (z : Fin n → ℝ × Fin R) (k : Fin R) :
    cmFullStatVec z (pIdx k) = pHat k z := mkFullVec_pIdx _ _ _ k

/-- Full $(2R + 1)$-dimensional population mean vector $(U, U_1, \dots, U_R, p_1, \dots, p_R)$. -/
@[expose] noncomputable def cmFullMeanVec {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    Fin (2 * R + 1) → ℝ :=
  mkFullVec (uStatMean μ uKernel) (fun k ↦ uStatMean μ (uSubKernel k)) (catProb μ)

/-- Defining formula for `cmFullMeanVec`. -/
lemma cmFullMeanVec_def {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    cmFullMeanVec μ =
      mkFullVec (uStatMean μ uKernel) (fun k ↦ uStatMean μ (uSubKernel k)) (catProb μ) := rfl

/-- Evaluation of `cmFullMeanVec` at `uIdx`. -/
@[simp] lemma cmFullMeanVec_uIdx {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    cmFullMeanVec μ uIdx = uStatMean μ uKernel := mkFullVec_uIdx _ _ _

/-- Evaluation of `cmFullMeanVec` at `uSubIdx k`. -/
@[simp] lemma cmFullMeanVec_uSubIdx {R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R) :
    cmFullMeanVec μ (uSubIdx k) = uStatMean μ (uSubKernel k) := mkFullVec_uSubIdx _ _ _ k

/-- Evaluation of `cmFullMeanVec` at `pIdx k`. -/
@[simp] lemma cmFullMeanVec_pIdx {R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R) :
    cmFullMeanVec μ (pIdx k) = catProb μ k := mkFullVec_pIdx _ _ _ k

/-- Centered first-order influence vector $(2 g_{1,0}(w), 2 g_{1,1}(w), \dots, 2 g_{1,R}(w),
\mathbf{1}\{w.2 = 1\} - p_1, \dots, \mathbf{1}\{w.2 = R\} - p_R)$ in `Fin (2 * R + 1) → ℝ`. -/
@[expose] noncomputable def cmFullInfluence {R : ℕ} (μ : Measure (ℝ × Fin R)) (w : ℝ × Fin R) :
    Fin (2 * R + 1) → ℝ :=
  mkFullVec (2 * uStatProj1 μ uKernel w) (fun k ↦ 2 * uStatProj1 μ (uSubKernel k) w)
    (fun k ↦ (if w.2 = k then (1 : ℝ) else 0) - catProb μ k)

/-- Defining formula for `cmFullInfluence`. -/
lemma cmFullInfluence_def {R : ℕ} (μ : Measure (ℝ × Fin R)) (w : ℝ × Fin R) :
    cmFullInfluence μ w =
      mkFullVec (2 * uStatProj1 μ uKernel w) (fun k ↦ 2 * uStatProj1 μ (uSubKernel k) w)
        (fun k ↦ (if w.2 = k then (1 : ℝ) else 0) - catProb μ k) := rfl

/-- Evaluation of `cmFullInfluence` at `uIdx`. -/
@[simp] lemma cmFullInfluence_uIdx {R : ℕ} (μ : Measure (ℝ × Fin R)) (w : ℝ × Fin R) :
    cmFullInfluence μ w uIdx = 2 * uStatProj1 μ uKernel w := mkFullVec_uIdx _ _ _

/-- Evaluation of `cmFullInfluence` at `uSubIdx k`. -/
@[simp] lemma cmFullInfluence_uSubIdx {R : ℕ} (μ : Measure (ℝ × Fin R)) (w : ℝ × Fin R)
    (k : Fin R) :
    cmFullInfluence μ w (uSubIdx k) = 2 * uStatProj1 μ (uSubKernel k) w :=
  mkFullVec_uSubIdx _ _ _ k

/-- Evaluation of `cmFullInfluence` at `pIdx k`. -/
@[simp] lemma cmFullInfluence_pIdx {R : ℕ} (μ : Measure (ℝ × Fin R)) (w : ℝ × Fin R) (k : Fin R) :
    cmFullInfluence μ w (pIdx k) = (if w.2 = k then (1 : ℝ) else 0) - catProb μ k :=
  mkFullVec_pIdx _ _ _ k

/-- Asymptotic covariance matrix $\Sigma_{\mathrm{full}}$ of
$\sqrt{n}(\mathbf{W}_n - \mathbb{E}[\mathbf{W}_n])$ in
`Matrix (Fin (2 * R + 1)) (Fin (2 * R + 1)) ℝ`. -/
@[expose] noncomputable def cmFullCovMatrix {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    Matrix (Fin (2 * R + 1)) (Fin (2 * R + 1)) ℝ :=
  Matrix.of fun i j ↦
    cov[fun w ↦ cmFullInfluence μ w i, fun w ↦ cmFullInfluence μ w j; μ]

/-- Defining formula for `cmFullCovMatrix`. -/
lemma cmFullCovMatrix_def {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    cmFullCovMatrix μ =
      Matrix.of fun i j ↦
        cov[fun w ↦ cmFullInfluence μ w i, fun w ↦ cmFullInfluence μ w j; μ] := rfl

/-- Entry `(i, j)` of `cmFullCovMatrix`. -/
@[simp] lemma cmFullCovMatrix_apply {R : ℕ} (μ : Measure (ℝ × Fin R)) (i j : Fin (2 * R + 1)) :
    cmFullCovMatrix μ i j =
      cov[fun w ↦ cmFullInfluence μ w i, fun w ↦ cmFullInfluence μ w j; μ] := rfl

/-- Square-integrability of coordinate `j` of `cmFullInfluence μ` under `μ`. -/
lemma memLp_two_cmFullInfluence_coord {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (j : Fin (2 * R + 1)) :
    MemLp (fun w ↦ cmFullInfluence μ w j) 2 μ := by
  simp only [cmFullInfluence_def, mkFullVec_def]
  split_ifs
  · exact (memLp_two_uStatProj1 μ (memLp_two_uKernel μ hX)).const_mul 2
  · exact (memLp_two_uStatProj1 μ (memLp_two_uSubKernel μ hX _)).const_mul 2
  · refine memLp_of_bounded (a := -2) (b := 2) (Eventually.of_forall fun w ↦ ?_)
      ((measurable_catInd _).sub measurable_const).aestronglyMeasurable 2
    dsimp only [Pi.sub_apply]
    have hp0 : 0 ≤ catProb μ ⟨j.val - (R + 1), by omega⟩ := measureReal_nonneg
    have hp1 : catProb μ ⟨j.val - (R + 1), by omega⟩ ≤ 1 := measureReal_le_one
    split_ifs <;> constructor <;> linarith

/-- Zero expectation of coordinate `j` of `cmFullInfluence μ` under `μ`. -/
lemma integral_cmFullInfluence_coord {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (j : Fin (2 * R + 1)) :
    ∫ w, cmFullInfluence μ w j ∂μ = 0 := by
  simp only [cmFullInfluence_def, mkFullVec_def]
  split_ifs
  · rw [integral_const_mul,
      integral_uStatProj1 μ ((memLp_two_uKernel μ hX).integrable one_le_two), mul_zero]
  · rw [integral_const_mul,
      integral_uStatProj1 μ ((memLp_two_uSubKernel μ hX _).integrable one_le_two), mul_zero]
  · set k : Fin R := ⟨j.val - (R + 1), by omega⟩
    rw [integral_sub (integrable_catInd μ k) (integrable_const _), integral_catInd μ k,
      integral_const, probReal_univ, one_smul, sub_self]

private lemma memLp_two_cmFullInfluence {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    MemLp (fun w ↦ WithLp.toLp 2 (cmFullInfluence μ w)) 2 μ :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (2 * R + 1) ↦ ℝ)).symm.toContinuousLinearMap.comp_memLp'
    (memLp_pi_iff.mpr fun j ↦ memLp_two_cmFullInfluence_coord μ hX j)

private lemma covMatrix_cmFullInfluence {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    TauCeti.covMatrix (μ.map (fun w ↦ WithLp.toLp 2 (cmFullInfluence μ w))) =
      cmFullCovMatrix μ := by
  ext i j
  exact covMatrix_map_apply (memLp_two_cmFullInfluence μ hX) i j

/-- The full $(2R + 1) \times (2R + 1)$ covariance matrix `cmFullCovMatrix μ` is positive
semidefinite. -/
theorem posSemidef_cmFullCovMatrix {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    (cmFullCovMatrix μ).PosSemidef :=
  covMatrix_cmFullInfluence μ hX ▸
    posSemidef_covMatrix_map (memLp_two_cmFullInfluence μ hX)

/-- Joint $(2R + 1)$-dimensional central limit theorem for $(\widehat{U}, \widehat{U}_1, \dots,
\widehat{U}_R, \widehat{p}_1, \dots, \widehat{p}_R)$. -/
theorem tendstoInDistribution_cmFullStatVec {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦
        WithLp.toLp 2 (√(n : ℝ) • (cmFullStatVec z - cmFullMeanVec μ)))
      atTop (id : EuclideanSpace ℝ (Fin (2 * R + 1)) → EuclideanSpace ℝ (Fin (2 * R + 1)))
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (multivariateGaussian 0 (cmFullCovMatrix μ)) := by
  have hmean : ∫ w, WithLp.toLp 2 (cmFullInfluence μ w) ∂μ = 0 := by
    ext j
    rw [eval_integral_piLp (q := 2) (fun i ↦
        (memLp_two_cmFullInfluence_coord μ hX i).integrable one_le_two) j, PiLp.zero_apply]
    exact integral_cmFullInfluence_coord μ hX j
  have hae (n : ℕ) : AEMeasurable
      (fun z : Fin n → ℝ × Fin R ↦
        WithLp.toLp 2 (√(n : ℝ) • (cmFullStatVec z - cmFullMeanVec μ)))
      (Measure.pi fun _ : Fin n ↦ μ) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (2 * R + 1) ↦ ℝ)).symm.continuous.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun j ↦ ?_)
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cmFullStatVec_def, cmFullMeanVec_def,
      mkFullVec_def]
    split_ifs
    · exact (((memLp_two_orderedUStatistic_pi μ
        (memLp_two_uKernel μ hX)).sub (memLp_const _)).const_mul _).aemeasurable
    · exact (((memLp_two_orderedUStatistic_pi μ
        (memLp_two_uSubKernel μ hX _)).sub (memLp_const _)).const_mul _).aemeasurable
    · exact ((measurable_pHat _).sub measurable_const).const_mul _ |>.aemeasurable
  refine tendstoInDistribution_toLp_of_uStat_sq μ hX
    (memLp_two_cmFullInfluence μ hX) hmean (covMatrix_cmFullInfluence μ hX) hae fun n z ↦ ?_
  have hp_diff (k : Fin R) :
      WithLp.toLp 2 (√(n : ℝ) • (cmFullStatVec z - cmFullMeanVec μ)) (pIdx k) -
        ((√(n : ℝ))⁻¹ • ∑ m : Fin n, WithLp.toLp 2 (cmFullInfluence μ (z m))) (pIdx k) = 0 := by
    rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cmFullStatVec_pIdx, cmFullMeanVec_pIdx,
      cmFullInfluence_pIdx, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [pHat_def]
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]; ring
  have hu_diff :
      WithLp.toLp 2 (√(n : ℝ) • (cmFullStatVec z - cmFullMeanVec μ)) uIdx -
        ((√(n : ℝ))⁻¹ • ∑ m : Fin n, WithLp.toLp 2 (cmFullInfluence μ (z m))) uIdx =
        √(n : ℝ) * (orderedUStatistic uKernel z - uStatMean μ uKernel -
          uStatHajekProj μ uKernel z) := by
    rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cmFullStatVec_uIdx, cmFullMeanVec_uIdx,
      cmFullInfluence_uIdx, uHat_def]
    have hproj := sqrt_mul_uStatHajekProj (n := n) μ (@uKernel R) z
    push_cast at hproj; norm_num at hproj; rw [← hproj]; ring
  have husub_diff (k : Fin R) :
      WithLp.toLp 2 (√(n : ℝ) • (cmFullStatVec z - cmFullMeanVec μ)) (uSubIdx k) -
        ((√(n : ℝ))⁻¹ • ∑ m : Fin n, WithLp.toLp 2 (cmFullInfluence μ (z m))) (uSubIdx k) =
        √(n : ℝ) * (orderedUStatistic (uSubKernel k) z - uStatMean μ (uSubKernel k) -
          uStatHajekProj μ (uSubKernel k) z) := by
    rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cmFullStatVec_uSubIdx,
      cmFullMeanVec_uSubIdx, cmFullInfluence_uSubIdx, uSubHat_def]
    have hproj := sqrt_mul_uStatHajekProj (n := n) μ (@uSubKernel R k) z
    push_cast at hproj; norm_num at hproj; rw [← hproj]; ring
  rw [sum_fin_two_mul_add_one, Fin.sum_univ_succ]
  simp_rw [hu_diff, husub_diff, hp_diff, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
  simp [uStatVecKernel_zero, uStatVecKernel_succ]

/-- Smooth functional $g(u, (u_k), (p_k)) = u - \sum_{k=1}^R u_k / p_k$ for the delta method. -/
@[expose] noncomputable def cmDeltaLink {R : ℕ} (v : EuclideanSpace ℝ (Fin (2 * R + 1))) : ℝ :=
  v uIdx - ∑ k : Fin R, v (uSubIdx k) / v (pIdx k)

/-- Defining formula for `cmDeltaLink`. -/
lemma cmDeltaLink_def {R : ℕ} (v : EuclideanSpace ℝ (Fin (2 * R + 1))) :
    cmDeltaLink v = v uIdx - ∑ k : Fin R, v (uSubIdx k) / v (pIdx k) := rfl

/-- Gradient vector $\nabla g(U, (U_k), (p_k)) = (1, -1/p_k, U_k/p_k^2)$ in
`Fin (2 * R + 1) → ℝ`. -/
@[expose] noncomputable def cmDeltaGrad {R : ℕ} (μ : Measure (ℝ × Fin R)) : Fin (2 * R + 1) → ℝ :=
  mkFullVec 1 (fun k ↦ -(catProb μ k)⁻¹)
    (fun k ↦ uStatMean μ (uSubKernel k) / (catProb μ k) ^ 2)

/-- Defining formula for `cmDeltaGrad`. -/
lemma cmDeltaGrad_def {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    cmDeltaGrad μ =
      mkFullVec 1 (fun k ↦ -(catProb μ k)⁻¹)
        (fun k ↦ uStatMean μ (uSubKernel k) / (catProb μ k) ^ 2) := rfl

/-- Evaluation of `cmDeltaGrad` at `uIdx`. -/
@[simp] lemma cmDeltaGrad_uIdx {R : ℕ} (μ : Measure (ℝ × Fin R)) :
    cmDeltaGrad μ uIdx = 1 := mkFullVec_uIdx _ _ _

/-- Evaluation of `cmDeltaGrad` at `uSubIdx k`. -/
@[simp] lemma cmDeltaGrad_uSubIdx {R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R) :
    cmDeltaGrad μ (uSubIdx k) = -(catProb μ k)⁻¹ := mkFullVec_uSubIdx _ _ _ k

/-- Evaluation of `cmDeltaGrad` at `pIdx k`. -/
@[simp] lemma cmDeltaGrad_pIdx {R : ℕ} (μ : Measure (ℝ × Fin R)) (k : Fin R) :
    cmDeltaGrad μ (pIdx k) = uStatMean μ (uSubKernel k) / (catProb μ k) ^ 2 :=
  mkFullVec_pIdx _ _ _ k

/-- Fréchet differentiability of `cmDeltaLink` at `(U, (U_k), (p_k))` with gradient
`cmDeltaGrad μ = (1, -1/p_k, U_k/p_k^2)`. -/
theorem hasFDerivAt_cmDeltaLink {R : ℕ} (μ : Measure (ℝ × Fin R))
    (hp : ∀ k : Fin R, catProb μ k ≠ 0) :
    HasFDerivAt (@cmDeltaLink R)
      (innerSL ℝ (WithLp.toLp 2 (cmDeltaGrad μ)))
      (WithLp.toLp 2 (cmFullMeanVec μ)) := by
  let E := EuclideanSpace ℝ (Fin (2 * R + 1))
  let θ : E := WithLp.toLp 2 (cmFullMeanVec μ)
  have hterm (k : Fin R) :
      HasFDerivAt (fun v : E ↦ v (uSubIdx k) * (v (pIdx k))⁻¹)
        (θ (uSubIdx k) •
            ((ContinuousLinearMap.toSpanSingleton ℝ (-(θ (pIdx k) ^ 2)⁻¹)).comp
              (EuclideanSpace.proj (pIdx k) : E →L[ℝ] ℝ)) +
          (θ (pIdx k))⁻¹ • (EuclideanSpace.proj (uSubIdx k) : E →L[ℝ] ℝ)) θ := by
    have hinv : HasFDerivAt (fun v : E ↦ (v (pIdx k))⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(θ (pIdx k) ^ 2)⁻¹)).comp
          (EuclideanSpace.proj (pIdx k) : E →L[ℝ] ℝ)) θ :=
      (hasFDerivAt_inv (𝕜 := ℝ) (by simpa [θ] using hp k)).comp θ
        (EuclideanSpace.proj (pIdx k) : E →L[ℝ] ℝ).hasFDerivAt
    exact (EuclideanSpace.proj (uSubIdx k) : E →L[ℝ] ℝ).hasFDerivAt.mul hinv
  have hsum :
      HasFDerivAt (fun v : E ↦ ∑ k : Fin R, v (uSubIdx k) / v (pIdx k))
        (∑ k : Fin R,
          (θ (uSubIdx k) •
              ((ContinuousLinearMap.toSpanSingleton ℝ (-(θ (pIdx k) ^ 2)⁻¹)).comp
                (EuclideanSpace.proj (pIdx k) : E →L[ℝ] ℝ)) +
            (θ (pIdx k))⁻¹ • (EuclideanSpace.proj (uSubIdx k) : E →L[ℝ] ℝ))) θ := by
    convert HasFDerivAt.sum fun k _ ↦ hterm k using 1
    ext v; simp [div_eq_mul_inv]
  have hlink : (@cmDeltaLink R) = fun v : E ↦ v uIdx - ∑ k : Fin R, v (uSubIdx k) / v (pIdx k) := by
    ext v; exact cmDeltaLink_def v
  rw [hlink]
  refine (((EuclideanSpace.proj uIdx : E →L[ℝ] ℝ).hasFDerivAt).sub hsum).congr_fderiv ?_
  ext h
  have hp_eq (k : Fin R) : θ (pIdx k) = catProb μ k := cmFullMeanVec_pIdx μ k
  have hu_eq (k : Fin R) : θ (uSubIdx k) = uStatMean μ (uSubKernel k) := cmFullMeanVec_uSubIdx μ k
  simp only [sub_apply, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sum_fin_two_mul_add_one]
  simp only [cmDeltaGrad_uIdx, cmDeltaGrad_uSubIdx, cmDeltaGrad_pIdx, hp_eq, hu_eq]
  change h uIdx - ∑ k : Fin R,
      (uStatMean μ (uSubKernel k) * (h (pIdx k) * -(catProb μ k ^ 2)⁻¹) +
        (catProb μ k)⁻¹ * h (uSubIdx k)) =
    h uIdx * 1 + ∑ k : Fin R, h (uSubIdx k) * -(catProb μ k)⁻¹ +
      ∑ k : Fin R, h (pIdx k) * (uStatMean μ (uSubKernel k) / catProb μ k ^ 2)
  rw [mul_one, add_assoc, ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpk : catProb μ k ≠ 0 := hp k
  field_simp [hpk]
  ring

/-- **General $(2R + 1)$-dimensional delta-method CLT for $\widehat{\mathrm{CM}}$**: when
$p_k > 0$ for all $k$, $\sqrt{n}(\widehat{\mathrm{CM}} - \mathrm{CM})$ converges in distribution
to $\mathcal{N}(0, \mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g})$ with gradient
$\mathbf{g} = (1, -1/p_k, U_k/p_k^2)$. -/
theorem tendstoInDistribution_cmHat_deltaMethod {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) :
    TendstoInDistribution
      (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦ √(n : ℝ) * (cmHat z - cmUnivariate μ))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (gaussianReal 0
        (NNReal.mk
          (cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ))
          ((posSemidef_cmFullCovMatrix μ hX).dotProduct_mulVec_nonneg (cmDeltaGrad μ)))) := by
  have hgY (n : ℕ) : AEMeasurable
      (fun z : Fin n → ℝ × Fin R ↦
        cmDeltaLink (WithLp.toLp 2 (cmFullStatVec z)))
      (Measure.pi fun _ : Fin n ↦ μ) := by
    have heq : (fun z : Fin n → ℝ × Fin R ↦ cmDeltaLink (WithLp.toLp 2 (cmFullStatVec z))) =
        cmHat := by
      ext z; simp [cmDeltaLink_def, cmHat_def]
    rw [heq]
    exact measurable_cmHat.aemeasurable
  have hlink_mean : cmDeltaLink (WithLp.toLp 2 (cmFullMeanVec μ)) = cmUnivariate μ := by
    simp [cmDeltaLink_def, cmUnivariate_eq_sub_sum μ hX]
  have hstat_eq (n : ℕ) (z : Fin n → ℝ × Fin R) :
      √(n : ℝ) * (cmDeltaLink (WithLp.toLp 2 (cmFullStatVec z)) -
        cmDeltaLink (WithLp.toLp 2 (cmFullMeanVec μ))) =
        √(n : ℝ) * (cmHat z - cmUnivariate μ) := by
    rw [hlink_mean]
    simp [cmDeltaLink_def, cmHat_def]
  simpa only [hstat_eq] using
    tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
      (P'' := gaussianReal 0
        (NNReal.mk
          (cmDeltaGrad μ ⬝ᵥ (cmFullCovMatrix μ).mulVec (cmDeltaGrad μ))
          ((posSemidef_cmFullCovMatrix μ hX).dotProduct_mulVec_nonneg (cmDeltaGrad μ))))
      (posSemidef_cmFullCovMatrix μ hX) tendsto_sqrt_natCast_atTop
      (tendstoInDistribution_cmFullStatVec μ hX) HasLaw.id hgY
      (hasFDerivAt_cmDeltaLink μ fun k ↦ (hp k).ne') HasLaw.id

end DeltaMethod

end Papers.arxiv_2610_34932
