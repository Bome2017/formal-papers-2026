module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Kachaiev, Luc Brogat-Motte, Silvia
   Villa, Lorenzo Rosasco, "Markov Chain Convergence in Kernel-Induced Geometry",
   arXiv:2610.13916, https://arxiv.org/abs/2610.13916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13916.LearningStochasticBound
public import Papers.arxiv_2610_13916.SobolevSpectrum
public import Papers.arxiv_2610_13916.TorusPerturbedMaps

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Noisy Doubling Covariance Hilbert-Scale Contraction and KRR Assumptions

This module formalizes the covariance Hilbert-scale verification and KRR Markov/feature
assumptions for the noisy doubling map on `[0, 1)` (`Set.Ico (0 : ℝ) 1`) from Appendix B.4
(`expanding_map.tex:85-100, 184-380`) and Section 4 (`learning_guarantees.tex:134-155`) of
Kachaiev, Brogat-Motte, Villa, and Rosasco (`arXiv:2610.13916v1`):

1. **Full support on `[0, 1)` (`isOpenPosMeasure_volume_icoZeroOne`)**: subtype Lebesgue
   probability measure `volume` on `Set.Ico (0 : ℝ) 1` assigns positive measure to every nonempty
   open subset.
2. **Covariance kernel Fourier match (`covKernelTorusWeight`, `inner_covFeature_unitAddTorus_eq`)**:
   the squared periodic Sobolev kernel $K(x, y) = k(x, y)^2$ governing `covFeature
   PeriodicSobolevRKHS` matches `torusFourierKernel covKernelTorusWeight` on `UnitAddTorus (Fin 1)`
   under `unitAddTorusFin1EquivIcoZeroOne`, with summability threshold $\alpha > 1/2$ and
   embedding constant $\kappa_\alpha = (\sum_{m \ne 0} c_m^\alpha)^{1/2}$.
3. **Measure-preserving torus–interval transport (`centeredL2TorusEquivIco`,
   `powerSpaceTorusEquivIco`)**: unitary conjugation intertwining `torusLinearNoiseKernel 2 0`
   with `noisyDoublingKernel`, yielding exact $L^2_0(\pi)$ spectral radius $\rho = 1/4$,
   relaxation time $\tau_{\mathrm{rel}} = 4/3$, and unitary power-space equivalence
   `powerSpaceTorusEquivIco`.
4. **Pointwise covariance power-space realization, Hilbert-scale contraction, and KRR
   assumptions (`doublingCovPowerRealization`, `isHilbertScaleContracted_noisyDoubling_cov`,
   `krrMarkovAssumptions_noisyDoubling`, `krrFeatureAssumptions_noisyDoubling`)**:
   for every $\alpha \in (1/2, 1]$, `noisyDoublingKernel doublingNoiseScale` satisfies
   `IsHilbertScaleContracted` for `covFeature PeriodicSobolevRKHS` with rate
   $\rho_\alpha = \frac{1}{4}(8/5)^{\alpha/2} \le 1/\sqrt{10} < 1$ and embedding constant
   $\kappa_\alpha$, together with `KRRMarkovAssumptions` ($M = 1$, $\sigma = 1/2$, $\rho = 1/4$)
   and `KRRFeatureAssumptions`, plus the $\alpha = 1$ comparison $\rho < \rho_1 = 1/\sqrt{10}$.

## Source correspondence

- `expanding_map.tex:85-100` (`\label{eq:nd-l2-gap}`): `markovSpectralRadius_noisyDoubling`,
  `markovRelaxationTime_noisyDoubling`.
- `expanding_map.tex:184-343` (`\label{eq:nd-covariance-kernel}`, `\label{eq:nd-scale-bound}`,
  `\label{eq:nd-scale-contraction}`): `covKernelTorusWeight`,
  `isSymmetricFourierWeight_covKernelTorusWeight`, `summable_covKernelTorusWeight_rpow_iff`,
  `fourierScaleConst_covKernelTorusWeight_sq`, `fourierScaleConst_covKernelTorusWeight_one_sq`,
  `inner_covFeature_unitAddTorus_eq`, `doublingCovPowerRealization`,
  `norm_doublingCovPowerRealization_representer`, `isCompatiblePowerRealization_doublingCov`,
  `isHilbertScaleContracted_noisyDoubling_cov`.
- `expanding_map.tex:345-380` and `learning_guarantees.tex:134-155` (`\label{ass:markov-chain}`,
  `\label{ass:feature-map}`): `krrMarkovAssumptions_noisyDoubling`,
  `krrFeatureAssumptions_noisyDoubling`, `doublingCovContraction_one_eq`,
  `markovSpectralRadius_noisyDoubling_lt_one_div_sqrt_ten`,
  `isHilbertScaleContracted_noisyDoubling_cov_one`, `krrFeatureAssumptions_noisyDoubling_one`.

-/

public section

noncomputable section

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2610_13916

open MeasureTheory

/-! ### 1. Open-set positivity of Lebesgue measure on `[0, 1)` -/

section OpenPosIco

/-- Subtype Lebesgue measure `volume` on `Set.Ico (0 : ℝ) 1` assigns positive measure to every
nonempty open subset. -/
theorem isOpenPosMeasure_volume_icoZeroOne :
    (volume : Measure (Set.Ico (0 : ℝ) 1)).IsOpenPosMeasure := by
  refine ⟨fun U hU_open hU_ne hU_zero ↦ ?_⟩
  obtain ⟨x, hxU⟩ := hU_ne
  obtain ⟨V, hV_open, hVU⟩ := isOpen_induced_iff.mp hU_open
  have hxV : (x : ℝ) ∈ V := by
    change x ∈ Subtype.val ⁻¹' V
    rwa [hVU]
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hV_open (x : ℝ) hxV
  set b : ℝ := min 1 ((x : ℝ) + r)
  have hxb : (x : ℝ) < b := lt_min x.2.2 (lt_add_of_pos_right _ hr_pos)
  have hsub : Set.Ioo (x : ℝ) b ⊆ Subtype.val '' U := fun t ht ↦ by
    have ht_ico : t ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨x.2.1.trans ht.1.le, ht.2.trans_le (min_le_left _ _)⟩
    have ht_ball : t ∈ Metric.ball (x : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      have ht_lt : t < (x : ℝ) + r := ht.2.trans_le (min_le_right _ _)
      linarith
    refine ⟨⟨t, ht_ico⟩, ?_, rfl⟩
    rw [← hVU]
    exact hr_ball ht_ball
  have hemb : MeasurableEmbedding ((↑) : Set.Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hvol_pos : 0 < (volume : Measure ℝ) (Set.Ioo (x : ℝ) b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxb)
  have hvol_le : (volume : Measure ℝ) (Set.Ioo (x : ℝ) b) ≤
      (volume : Measure (Set.Ico (0 : ℝ) 1)) U := by
    calc (volume : Measure ℝ) (Set.Ioo (x : ℝ) b)
        ≤ (volume : Measure ℝ) (Subtype.val '' U) := measure_mono hsub
      _ = ((volume : Measure ℝ).comap Subtype.val) U :=
          (hemb.comap_apply (volume : Measure ℝ) U).symm
      _ = (volume : Measure (Set.Ico (0 : ℝ) 1)) U := rfl
  rw [hU_zero] at hvol_le
  exact hvol_pos.not_ge hvol_le

end OpenPosIco

/-! ### 2. Covariance kernel Fourier weights and torus-to-interval kernel match -/

section CovarianceKernelFourier

/-- Fourier weights on `Fin 1 → ℤ` matching the squared periodic Sobolev kernel weights
`covKernelWeight (m 0)`. -/
def covKernelTorusWeight (m : Fin 1 → ℤ) : ℝ := covKernelWeight (m 0)

/-- Definitional unfolding of `covKernelTorusWeight`. -/
theorem covKernelTorusWeight_def (m : Fin 1 → ℤ) :
    covKernelTorusWeight m = covKernelWeight (m 0) := by rfl

@[simp, grind =]
theorem covKernelTorusWeight_apply (m : Fin 1 → ℤ) :
    covKernelTorusWeight m = covKernelWeight (m 0) := by rfl

private lemma fin1_ne_zero_iff' (m : Fin 1 → ℤ) : m ≠ 0 ↔ m 0 ≠ 0 :=
  not_congr ⟨fun h ↦ by simp [h], fun h ↦ funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; exact h⟩

private def fin1NeZeroEquivIntNeZero : {m : Fin 1 → ℤ // m ≠ 0} ≃ {k : ℤ // k ≠ 0} where
  toFun m := ⟨m.1 0, fun h0 ↦ m.2 (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, h0]; rfl)⟩
  invFun k := ⟨fun _ : Fin 1 ↦ k.1, fun h0 ↦ k.2 (congrFun h0 0)⟩
  left_inv m := Subtype.ext <| funext fun i ↦ by rw [Fin.fin_one_eq_zero i]
  right_inv _ := rfl

/-- Exact formula `covKernelTorusWeight m = 2 * κ ^ 2 / ((m 0) ^ 2 + 4)` for nonzero `m`. -/
theorem covKernelTorusWeight_eq {m : Fin 1 → ℤ} (hm : m ≠ 0) :
    covKernelTorusWeight m = 2 * sobolevFeatureBound ^ 2 / ((m 0 : ℝ) ^ 2 + 4) :=
  covKernelWeight_eq_of_ne_zero ((fin1_ne_zero_iff' m).mp hm)

theorem covKernelTorusWeight_pos (m : Fin 1 → ℤ) : 0 < covKernelTorusWeight m :=
  covKernelWeight_pos (m 0)

theorem covKernelTorusWeight_nonneg (m : Fin 1 → ℤ) : 0 ≤ covKernelTorusWeight m :=
  covKernelWeight_nonneg (m 0)

/-- `covKernelTorusWeight` is a symmetric summable Fourier weight on `Fin 1 → ℤ`. -/
theorem isSymmetricFourierWeight_covKernelTorusWeight :
    IsSymmetricFourierWeight covKernelTorusWeight := by
  rw [isSymmetricFourierWeight_iff]
  refine ⟨covKernelTorusWeight_nonneg 0, fun m _ ↦ covKernelTorusWeight_pos m,
    fun m ↦ covKernelWeight_neg (m 0), ?_⟩
  exact (Equiv.funUnique (Fin 1) ℤ).summable_iff.mpr summable_covKernelWeight

/-- Hilbert-scale summability threshold $\sum_{m \ne 0} c_m^\alpha < \infty \iff \alpha > 1/2$. -/
theorem summable_covKernelTorusWeight_rpow_iff (α : ℝ) :
    Summable (fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦ covKernelTorusWeight m.1 ^ α) ↔
      1 / 2 < α := by
  rw [← (fin1NeZeroEquivIntNeZero.symm).summable_iff]
  exact summable_covKernelWeight_rpow_iff α

/-- Squared embedding constant $\kappa_\alpha^2 = \sum_{m \ne 0} c_m^\alpha$. -/
theorem fourierScaleConst_covKernelTorusWeight_sq (α : ℝ) :
    fourierScaleConst covKernelTorusWeight α ^ 2 =
      ∑' m : {m : ℤ // m ≠ 0}, covKernelWeight m.1 ^ α := by
  rw [fourierScaleConst_sq (fun m _ ↦ covKernelTorusWeight_nonneg m) α]
  exact fin1NeZeroEquivIntNeZero.tsum_eq (fun k : {k : ℤ // k ≠ 0} ↦ covKernelWeight k.1 ^ α)

/-- At $\alpha = 1$, $\kappa_1^2 = \kappa^4 - c_0$ (`expanding_map.tex:340-343`). -/
theorem fourierScaleConst_covKernelTorusWeight_one_sq :
    fourierScaleConst covKernelTorusWeight 1 ^ 2 =
      sobolevFeatureBound ^ 4 - covKernelWeight 0 := by
  rw [fourierScaleConst_covKernelTorusWeight_sq 1]
  simpa only [Real.rpow_one] using tsum_covKernelWeight_ne_zero

private lemma rkhsFeature_periodicSobolev_eq :
    rkhsFeature PeriodicSobolevRKHS = periodicSobolevFeature :=
  funext fun x ↦ (rkhsFeature_def PeriodicSobolevRKHS x).trans
    (periodicSobolevFeature_def x).symm

private lemma mFourier_funUnique_symm_sub (k : ℤ) (u v : UnitAddTorus (Fin 1)) :
    (UnitAddTorus.mFourier (fun _ : Fin 1 ↦ k) (u - v)).re =
      Real.cos (2 * Real.pi * (k : ℝ) *
        (((unitAddTorusFin1EquivIcoZeroOne u : Set.Ico (0 : ℝ) 1) : ℝ) -
         ((unitAddTorusFin1EquivIcoZeroOne v : Set.Ico (0 : ℝ) 1) : ℝ))) := by
  have hu : (((unitAddTorusFin1EquivIcoZeroOne u : Set.Ico (0 : ℝ) 1) : ℝ) : UnitAddCircle) =
      u 0 := by
    rw [unitAddTorusFin1EquivIcoZeroOne_apply, ← unitAddCircleEquivIcoZeroOne_symm_apply]
    exact unitAddCircleEquivIcoZeroOne.symm_apply_apply (u 0)
  have hv : (((unitAddTorusFin1EquivIcoZeroOne v : Set.Ico (0 : ℝ) 1) : ℝ) : UnitAddCircle) =
      v 0 := by
    rw [unitAddTorusFin1EquivIcoZeroOne_apply, ← unitAddCircleEquivIcoZeroOne_symm_apply]
    exact unitAddCircleEquivIcoZeroOne.symm_apply_apply (v 0)
  have huv : u 0 - v 0 =
      (((((unitAddTorusFin1EquivIcoZeroOne u : Set.Ico (0 : ℝ) 1) : ℝ) -
         ((unitAddTorusFin1EquivIcoZeroOne v : Set.Ico (0 : ℝ) 1) : ℝ)) : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, hu, hv]
  change (∏ i : Fin 1, fourier k ((u - v) i)).re = _
  rw [Fin.prod_univ_one, Pi.sub_apply, huv, fourier_coe_apply]
  set θ : ℝ := 2 * Real.pi * (k : ℝ) *
    (((unitAddTorusFin1EquivIcoZeroOne u : Set.Ico (0 : ℝ) 1) : ℝ) -
     ((unitAddTorusFin1EquivIcoZeroOne v : Set.Ico (0 : ℝ) 1) : ℝ))
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
      ((((unitAddTorusFin1EquivIcoZeroOne u : Set.Ico (0 : ℝ) 1) : ℝ) -
        ((unitAddTorusFin1EquivIcoZeroOne v : Set.Ico (0 : ℝ) 1) : ℝ) : ℝ) : ℂ) /
        ((1 : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
    dsimp only [θ]; push_cast; simp only [div_one]; ring
  rw [hexp, Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re,
    Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

/-- Exact kernel identity between `covFeature PeriodicSobolevRKHS` on `[0, 1)` and
`torusFourierKernel covKernelTorusWeight` on `UnitAddTorus (Fin 1)`. -/
theorem inner_covFeature_unitAddTorus_eq (u v : UnitAddTorus (Fin 1)) :
    ⟪covFeature PeriodicSobolevRKHS (unitAddTorusFin1EquivIcoZeroOne u),
      covFeature PeriodicSobolevRKHS (unitAddTorusFin1EquivIcoZeroOne v)⟫_ℝ =
      torusFourierKernel covKernelTorusWeight u v := by
  rw [inner_covFeature_eq_apply_sq, rkhsFeature_periodicSobolev_eq,
    ← inner_periodicSobolevFeature_right, inner_periodicSobolevFeature,
    periodicSobolevKernel_sq, torusFourierKernel_def]
  rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  change covKernelWeight k * Real.cos (2 * Real.pi * (k : ℝ) *
      (((unitAddTorusFin1EquivIcoZeroOne u : Set.Ico (0 : ℝ) 1) : ℝ) -
       ((unitAddTorusFin1EquivIcoZeroOne v : Set.Ico (0 : ℝ) 1) : ℝ))) =
    covKernelTorusWeight (fun _ : Fin 1 ↦ k) *
      (UnitAddTorus.mFourier (fun _ : Fin 1 ↦ k) (u - v)).re
  rw [mFourier_funUnique_symm_sub, covKernelTorusWeight_apply]

/-- Gram-identity form of `inner_covFeature_unitAddTorus_eq` against `torusFourierFeature`. -/
theorem inner_covFeature_unitAddTorus_eq_inner_torusFourierFeature (u v : UnitAddTorus (Fin 1)) :
    ⟪covFeature PeriodicSobolevRKHS (unitAddTorusFin1EquivIcoZeroOne u),
      covFeature PeriodicSobolevRKHS (unitAddTorusFin1EquivIcoZeroOne v)⟫_ℝ =
      ⟪torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight u,
        torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight v⟫_ℝ := by
  rw [inner_covFeature_unitAddTorus_eq,
    inner_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight u v]

/-- Continuity of `covFeature PeriodicSobolevRKHS` on `Set.Ico (0 : ℝ) 1`. -/
theorem continuous_covFeature_periodicSobolev :
    Continuous (covFeature PeriodicSobolevRKHS) :=
  continuous_covFeature PeriodicSobolevRKHS
    (rkhsFeature_periodicSobolev_eq ▸ continuous_periodicSobolevFeature)

/-- Constant norm identity $\|\Phi(x)\|_{\mathcal{L}_2(\mathcal{H})} = \kappa^2$ on `[0, 1)`. -/
theorem norm_covFeature_periodicSobolev (x : Set.Ico (0 : ℝ) 1) :
    ‖covFeature PeriodicSobolevRKHS x‖ = sobolevFeatureBound ^ 2 := by
  rw [norm_covFeature, rkhsFeature_periodicSobolev_eq, norm_periodicSobolevFeature]

/-- Square-integrability of `covFeature PeriodicSobolevRKHS` under `volume` on `[0, 1)`. -/
theorem memLp_covFeature_periodicSobolev :
    MemLp (covFeature PeriodicSobolevRKHS) 2 (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
  memLp_covFeature_of_norm_le PeriodicSobolevRKHS
    (rkhsFeature_periodicSobolev_eq ▸ continuous_periodicSobolevFeature.stronglyMeasurable)
    fun x ↦ by rw [rkhsFeature_periodicSobolev_eq]; exact (norm_periodicSobolevFeature x).le

end CovarianceKernelFourier

/-! ### 3. Measure-preserving transport of Markov and covariance operators -/

section TorusIcoOperatorTransport

/-- Continuity of the canonical map `Set.Ico (0 : ℝ) 1 → UnitAddTorus (Fin 1)`. -/
theorem continuous_unitAddTorusFin1EquivIcoZeroOne_symm :
    Continuous (unitAddTorusFin1EquivIcoZeroOne.symm :
      Set.Ico (0 : ℝ) 1 → UnitAddTorus (Fin 1)) := by
  have h : (unitAddTorusFin1EquivIcoZeroOne.symm :
      Set.Ico (0 : ℝ) 1 → UnitAddTorus (Fin 1)) =
      fun (x : Set.Ico (0 : ℝ) 1) (_ : Fin 1) ↦ ((x : ℝ) : UnitAddCircle) :=
    funext fun x ↦ funext fun i ↦ unitAddTorusFin1EquivIcoZeroOne_symm_apply x i
  rw [h]
  exact continuous_pi fun _ ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val

private lemma eq_of_forall_integral_mFourier_eq_fin1
    {μ ν : Measure (UnitAddTorus (Fin 1))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ m : Fin 1 → ℤ,
      ∫ x, UnitAddTorus.mFourier m x ∂μ = ∫ x, UnitAddTorus.mFourier m x ∂ν) :
    μ = ν := by
  have hspan : Set.EqOn (fun f : C(UnitAddTorus (Fin 1), ℂ) ↦ ∫ x, f x ∂μ)
      (fun f ↦ ∫ x, f x ∂ν)
      (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 1))) :
        Set C(UnitAddTorus (Fin 1), ℂ)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨m, rfl⟩ := hf; exact h m
    | zero => simp
    | add f g _ _ hf hg =>
      simp only [ContinuousMap.coe_add, Pi.add_apply] at hf hg ⊢
      have hfi (σ : Measure (UnitAddTorus (Fin 1))) [IsFiniteMeasure σ]
          (u : C(UnitAddTorus (Fin 1), ℂ)) : Integrable u σ :=
        u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add (hfi μ f) (hfi μ g), integral_add (hfi ν f) (hfi ν g), hf, hg]
    | smul c f _ hf =>
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, hf]
  have hdense : Dense (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin 1))) :
      Set C(UnitAddTorus (Fin 1), ℂ)) := by
    rw [dense_iff_closure_eq]
    exact congrArg SetLike.coe UnitAddTorus.span_mFourier_closure_eq_top
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  let fc : C(UnitAddTorus (Fin 1), ℂ) :=
    ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hcont (σ : Measure (UnitAddTorus (Fin 1))) [IsFiniteMeasure σ] :
      Continuous fun g : C(UnitAddTorus (Fin 1), ℂ) ↦ ∫ x, g x ∂σ := by
    refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨ε / (σ.real univ + 1), by positivity, fun g hg ↦ ?_⟩
    rw [dist_eq_norm, ← integral_sub
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hbd : ∀ x, ‖g x - g₀ x‖ ≤ dist g g₀ := fun x ↦ by
      simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (g - g₀) x
    calc ‖∫ x, g x - g₀ x ∂σ‖ ≤ ∫ x, ‖g x - g₀ x‖ ∂σ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, dist g g₀ ∂σ := integral_mono ((g.continuous.sub g₀.continuous).norm
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) hbd
      _ = σ.real univ * dist g g₀ := by simp [smul_eq_mul]
      _ ≤ σ.real univ * (ε / (σ.real univ + 1)) :=
          mul_le_mul_of_nonneg_left hg.le measureReal_nonneg
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [measureReal_nonneg (μ := σ) (s := univ)]
  have htop := Continuous.ext_on hdense (hcont μ) (hcont ν) hspan
  have hf := congrFun htop fc
  change ∫ x, Complex.ofRealCLM (f x) ∂μ = ∫ x, Complex.ofRealCLM (f x) ∂ν at hf
  rw [Complex.ofRealCLM.integral_comp_comm (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
    Complex.ofRealCLM.integral_comp_comm (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))] at hf
  exact Complex.ofReal_injective hf

/-- Pushforward of `torusLinearNoiseKernel 2 0` under `unitAddTorusFin1EquivIcoZeroOne` matches
`noisyDoublingKernel η` on `Set.Ico (0 : ℝ) 1`. -/
theorem map_unitAddTorusFin1EquivIcoZeroOne_torusLinearNoiseKernel {η : ℝ} (hη : 0 < η)
    (u : UnitAddTorus (Fin 1)) :
    (torusLinearNoiseKernel 2 0 (isTorusProbDensity_wrappedGaussianTorusDensity hη) u).map
        unitAddTorusFin1EquivIcoZeroOne =
      noisyDoublingKernel η (unitAddTorusFin1EquivIcoZeroOne u) := by
  let e := unitAddTorusFin1EquivIcoZeroOne
  have hυ := isTorusProbDensity_wrappedGaussianTorusDensity hη
  let μ₁ := torusLinearNoiseKernel 2 0 hυ u
  let μ₂ := (noisyDoublingKernel η (e u)).map e.symm
  have h12 : μ₁ = μ₂ := by
    refine eq_of_forall_integral_mFourier_eq_fin1 fun m ↦ ?_
    have hmL : ∫ z, UnitAddTorus.mFourier m z ∂μ₁ =
        Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (η : ℂ) ^ 2 * (m 0 : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (2 * m 0 : ℂ) *
            (((e u : Set.Ico (0 : ℝ) 1) : ℝ) : ℂ)) := by
      rw [integral_mFourier_torusLinearNoiseKernel 2 0 hυ m u,
        mFourierCoeff_wrappedGaussianTorusDensity hη (-m)]
      have h0 : UnitAddTorus.mFourier m 0 = 1 := by
        change (∏ i : Fin 1, fourier (m i) 0) = 1
        rw [Fin.prod_univ_one]
        exact fourier_eval_zero (m 0)
      have hu : (((e u : Set.Ico (0 : ℝ) 1) : ℝ) : UnitAddCircle) = u 0 := by
        rw [unitAddTorusFin1EquivIcoZeroOne_apply, ← unitAddCircleEquivIcoZeroOne_symm_apply]
        exact unitAddCircleEquivIcoZeroOne.symm_apply_apply (u 0)
      have h2m : UnitAddTorus.mFourier ((2 : ℕ) • m) u =
          Complex.exp (2 * Real.pi * Complex.I * (2 * m 0 : ℂ) *
            (((e u : Set.Ico (0 : ℝ) 1) : ℝ) : ℂ)) := by
        change (∏ i : Fin 1, fourier (((2 : ℕ) • m) i) (u i)) = _
        rw [Fin.prod_univ_one, ← hu, fourier_coe_apply]
        congr 1
        rw [Pi.smul_apply, nsmul_eq_mul]
        simp only [Int.cast_mul, Complex.ofReal_one, div_one]
        ring
      rw [h0, one_mul, h2m, Complex.ofReal_exp]
      congr 2
      simp only [Pi.neg_apply, Int.cast_neg, neg_sq]
      push_cast; ring
    have hmR : ∫ z, UnitAddTorus.mFourier m z ∂μ₂ =
        Complex.exp (-2 * (Real.pi : ℂ) ^ 2 * (η : ℂ) ^ 2 * (m 0 : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (2 * m 0 : ℂ) *
            (((e u : Set.Ico (0 : ℝ) 1) : ℝ) : ℂ)) := by
      rw [integral_map e.symm.measurable.aemeasurable
        (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable]
      have hfun : (fun y : Set.Ico (0 : ℝ) 1 ↦ UnitAddTorus.mFourier m (e.symm y)) =
          fun y : Set.Ico (0 : ℝ) 1 ↦
            Complex.exp (2 * Real.pi * Complex.I * (m 0 : ℂ) * ((y : ℝ) : ℂ)) :=
        funext fun y ↦ by
          change (∏ i : Fin 1, fourier (m i) (e.symm y i)) = _
          rw [Fin.prod_univ_one, unitAddTorusFin1EquivIcoZeroOne_symm_apply, fourier_coe_apply]
          simp only [Complex.ofReal_one, div_one]
      rw [hfun, integral_cexp_noisyDoublingKernel η (m 0) (e u)]
    exact hmL.trans hmR.symm
  calc (torusLinearNoiseKernel 2 0 hυ u).map e
      = μ₂.map e := congrArg (Measure.map e) h12
    _ = (noisyDoublingKernel η (e u)).map (e ∘ e.symm) :=
        Measure.map_map e.measurable e.symm.measurable
    _ = noisyDoublingKernel η (e u) := by
        rw [MeasurableEquiv.self_comp_symm, Measure.map_id]

/-- Pushforward of `torusLinearNoiseKernel 2 0` at `e.symm x` equals `noisyDoublingKernel η x`.
-/
theorem map_symm_torusLinearNoiseKernel_eq_noisyDoublingKernel {η : ℝ} (hη : 0 < η)
    (x : Set.Ico (0 : ℝ) 1) :
    (torusLinearNoiseKernel 2 0 (isTorusProbDensity_wrappedGaussianTorusDensity hη)
        (unitAddTorusFin1EquivIcoZeroOne.symm x)).map
        unitAddTorusFin1EquivIcoZeroOne =
      noisyDoublingKernel η x := by
  simpa only [unitAddTorusFin1EquivIcoZeroOne.apply_symm_apply] using
    map_unitAddTorusFin1EquivIcoZeroOne_torusLinearNoiseKernel hη
      (unitAddTorusFin1EquivIcoZeroOne.symm x)

theorem measurePreserving_unitAddTorusFin1EquivIcoZeroOne_symm :
    MeasurePreserving unitAddTorusFin1EquivIcoZeroOne.symm
      (volume : Measure (Set.Ico (0 : ℝ) 1)) (volume : Measure (UnitAddTorus (Fin 1))) :=
  MeasurePreserving.symm unitAddTorusFin1EquivIcoZeroOne
    measurePreserving_unitAddTorusFin1EquivIcoZeroOne

/-- Unitary isomorphism between $L^2(\mathbb{T}^1)$ and $L^2([0, 1))$ induced by
`unitAddTorusFin1EquivIcoZeroOne`. -/
@[expose]
def lpL2TorusEquivIco :
    Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  let f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
    Lp.compMeasurePreservingₗᵢ ℝ unitAddTorusFin1EquivIcoZeroOne.symm
      measurePreserving_unitAddTorusFin1EquivIcoZeroOne_symm
  let g : Lp ℝ 2 (volume : Measure (Set.Ico (0 : ℝ) 1)) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1))) :=
    Lp.compMeasurePreservingₗᵢ ℝ unitAddTorusFin1EquivIcoZeroOne
      measurePreserving_unitAddTorusFin1EquivIcoZeroOne
  { toLinearEquiv :=
      { toFun := f
        invFun := g
        map_add' := f.map_add
        map_smul' := f.map_smul
        left_inv := fun u ↦ by
          ext1
          have h1 : (g (f u) : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
              fun x ↦ (f u : Set.Ico (0 : ℝ) 1 → ℝ) (unitAddTorusFin1EquivIcoZeroOne x) :=
            Lp.coeFn_compMeasurePreserving (f u) measurePreserving_unitAddTorusFin1EquivIcoZeroOne
          have h2 : (fun x ↦ (f u : Set.Ico (0 : ℝ) 1 → ℝ) (unitAddTorusFin1EquivIcoZeroOne x)) =ᵐ[
                volume]
              fun x ↦ (u : UnitAddTorus (Fin 1) → ℝ)
                (unitAddTorusFin1EquivIcoZeroOne.symm (unitAddTorusFin1EquivIcoZeroOne x)) :=
            measurePreserving_unitAddTorusFin1EquivIcoZeroOne.quasiMeasurePreserving.ae_eq_comp
              (Lp.coeFn_compMeasurePreserving u
                measurePreserving_unitAddTorusFin1EquivIcoZeroOne_symm)
          refine h1.trans (h2.trans (.of_forall fun x ↦ ?_))
          dsimp only
          rw [unitAddTorusFin1EquivIcoZeroOne.symm_apply_apply]
        right_inv := fun v ↦ by
          ext1
          have h1 : (f (g v) : Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[volume]
              fun y ↦ (g v : UnitAddTorus (Fin 1) → ℝ) (unitAddTorusFin1EquivIcoZeroOne.symm y) :=
            Lp.coeFn_compMeasurePreserving (g v)
              measurePreserving_unitAddTorusFin1EquivIcoZeroOne_symm
          have h2 : (fun y ↦ (g v : UnitAddTorus (Fin 1) → ℝ)
                (unitAddTorusFin1EquivIcoZeroOne.symm y)) =ᵐ[volume]
              fun y ↦ (v : Set.Ico (0 : ℝ) 1 → ℝ)
                (unitAddTorusFin1EquivIcoZeroOne (unitAddTorusFin1EquivIcoZeroOne.symm y)) :=
            measurePreserving_unitAddTorusFin1EquivIcoZeroOne_symm.quasiMeasurePreserving.ae_eq_comp
              (Lp.coeFn_compMeasurePreserving v measurePreserving_unitAddTorusFin1EquivIcoZeroOne)
          refine h1.trans (h2.trans (.of_forall fun y ↦ ?_))
          dsimp only
          rw [unitAddTorusFin1EquivIcoZeroOne.apply_symm_apply] }
    norm_map' := f.norm_map }

theorem lpL2TorusEquivIco_def (u : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    lpL2TorusEquivIco u =
      Lp.compMeasurePreserving unitAddTorusFin1EquivIcoZeroOne.symm
        measurePreserving_unitAddTorusFin1EquivIcoZeroOne_symm u := by
  rfl

theorem coeFn_lpL2TorusEquivIco (u : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    (lpL2TorusEquivIco u : Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[volume]
      fun x ↦ (u : UnitAddTorus (Fin 1) → ℝ) (unitAddTorusFin1EquivIcoZeroOne.symm x) :=
  Lp.coeFn_compMeasurePreserving u measurePreserving_unitAddTorusFin1EquivIcoZeroOne_symm

theorem coeFn_lpL2TorusEquivIco_symm (v : Lp ℝ 2 (volume : Measure (Set.Ico (0 : ℝ) 1))) :
    (lpL2TorusEquivIco.symm v : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume]
      fun y ↦ (v : Set.Ico (0 : ℝ) 1 → ℝ) (unitAddTorusFin1EquivIcoZeroOne y) :=
  Lp.coeFn_compMeasurePreserving v measurePreserving_unitAddTorusFin1EquivIcoZeroOne

theorem integral_lpL2TorusEquivIco (u : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    ∫ x : Set.Ico (0 : ℝ) 1, (lpL2TorusEquivIco u : Set.Ico (0 : ℝ) 1 → ℝ) x ∂volume =
      ∫ y : UnitAddTorus (Fin 1), (u : UnitAddTorus (Fin 1) → ℝ) y ∂volume := by
  rw [integral_congr_ae (coeFn_lpL2TorusEquivIco u)]
  exact measurePreserving_unitAddTorusFin1EquivIcoZeroOne_symm.integral_comp'
    (g := (u : UnitAddTorus (Fin 1) → ℝ))

theorem integral_lpL2TorusEquivIco_symm (v : Lp ℝ 2 (volume : Measure (Set.Ico (0 : ℝ) 1))) :
    ∫ y : UnitAddTorus (Fin 1), (lpL2TorusEquivIco.symm v : UnitAddTorus (Fin 1) → ℝ) y ∂volume =
      ∫ x : Set.Ico (0 : ℝ) 1, (v : Set.Ico (0 : ℝ) 1 → ℝ) x ∂volume := by
  rw [integral_congr_ae (coeFn_lpL2TorusEquivIco_symm v)]
  exact measurePreserving_unitAddTorusFin1EquivIcoZeroOne.integral_comp'
    (g := (v : Set.Ico (0 : ℝ) 1 → ℝ))

/-- Unitary isomorphism between centered spaces $L^2_0(\mathbb{T}^1)$ and $L^2_0([0, 1))$. -/
@[expose]
def centeredL2TorusEquivIco :
    centeredL2 (volume : Measure (UnitAddTorus (Fin 1))) ≃ₗᵢ[ℝ]
      centeredL2 (volume : Measure (Set.Ico (0 : ℝ) 1)) where
  toFun f := ⟨lpL2TorusEquivIco f.1, by
    rw [mem_centeredL2_iff, integral_lpL2TorusEquivIco]
    exact mem_centeredL2_iff.mp f.2⟩
  invFun g := ⟨lpL2TorusEquivIco.symm g.1, by
    rw [mem_centeredL2_iff, integral_lpL2TorusEquivIco_symm]
    exact mem_centeredL2_iff.mp g.2⟩
  map_add' _ _ := Subtype.ext (map_add lpL2TorusEquivIco _ _)
  map_smul' _ _ := Subtype.ext (map_smul lpL2TorusEquivIco _ _)
  left_inv f := Subtype.ext (lpL2TorusEquivIco.left_inv f.1)
  right_inv g := Subtype.ext (lpL2TorusEquivIco.right_inv g.1)
  norm_map' f := lpL2TorusEquivIco.norm_map f.1

theorem centeredL2TorusEquivIco_def (f : centeredL2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    (centeredL2TorusEquivIco f : Lp ℝ 2 (volume : Measure (Set.Ico (0 : ℝ) 1))) =
      lpL2TorusEquivIco f.1 := by
  rfl

@[simp, grind =]
theorem coe_centeredL2TorusEquivIco (f : centeredL2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    ((centeredL2TorusEquivIco f : centeredL2 (volume : Measure (Set.Ico (0 : ℝ) 1))) :
        Lp ℝ 2 (volume : Measure (Set.Ico (0 : ℝ) 1))) =
      lpL2TorusEquivIco f.1 := by
  rfl

@[simp, grind =]
theorem coe_centeredL2TorusEquivIco_symm (g : centeredL2 (volume : Measure (Set.Ico (0 : ℝ) 1))) :
    ((centeredL2TorusEquivIco.symm g : centeredL2 (volume : Measure (UnitAddTorus (Fin 1)))) :
        Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) =
      lpL2TorusEquivIco.symm g.1 := by
  rfl

theorem coeFn_centeredL2TorusEquivIco
    (f : centeredL2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    ((centeredL2TorusEquivIco f : Lp ℝ 2 (volume : Measure (Set.Ico (0 : ℝ) 1))) :
        Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[volume]
      fun x ↦ (f.1 : UnitAddTorus (Fin 1) → ℝ) (unitAddTorusFin1EquivIcoZeroOne.symm x) :=
  coeFn_lpL2TorusEquivIco f.1

theorem lpL2TorusEquivIco_markovL2Op {η : ℝ} (hη : 0 < η)
    (f : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    lpL2TorusEquivIco
        (markovL2Op
          (torusLinearNoiseKernel 2 0 (isTorusProbDensity_wrappedGaussianTorusDensity hη))
          (invariant_torusLinearNoiseKernel (by norm_num) 0
            (isTorusProbDensity_wrappedGaussianTorusDensity hη))
          f) =
      markovL2Op (noisyDoublingKernel η) (invariant_noisyDoublingKernel_volume hη)
        (lpL2TorusEquivIco f) := by
  let P_t := torusLinearNoiseKernel 2 0 (isTorusProbDensity_wrappedGaussianTorusDensity hη)
  let hinv_t := invariant_torusLinearNoiseKernel (ℓ := 2) (by norm_num) 0
    (isTorusProbDensity_wrappedGaussianTorusDensity hη)
  let P_i := noisyDoublingKernel η
  let hinv_i := invariant_noisyDoublingKernel_volume hη
  let e := unitAddTorusFin1EquivIcoZeroOne
  ext1
  have hL : (lpL2TorusEquivIco (markovL2Op P_t hinv_t f) : Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[volume]
      fun x ↦ ∫ u', (f : UnitAddTorus (Fin 1) → ℝ) u' ∂(P_t (e.symm x)) :=
    (coeFn_lpL2TorusEquivIco (markovL2Op P_t hinv_t f)).trans <|
      measurePreserving_unitAddTorusFin1EquivIcoZeroOne_symm.quasiMeasurePreserving.ae_eq_comp
        (coeFn_markovL2Op P_t hinv_t f)
  have hcomp : (lpL2TorusEquivIco f : Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[P_i ∘ₘ volume]
      fun y' ↦ (f : UnitAddTorus (Fin 1) → ℝ) (e.symm y') := by
    rw [hinv_i.def]
    exact coeFn_lpL2TorusEquivIco f
  have hR1 : (markovL2Op P_i hinv_i (lpL2TorusEquivIco f) : Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[volume]
      fun x ↦ ∫ y', (f : UnitAddTorus (Fin 1) → ℝ) (e.symm y') ∂(P_i x) := by
    refine (coeFn_markovL2Op P_i hinv_i (lpL2TorusEquivIco f)).trans ?_
    filter_upwards [Measure.ae_ae_of_ae_comp hcomp] with x hx
    exact integral_congr_ae hx
  have hR2 : (fun x : Set.Ico (0 : ℝ) 1 ↦
        ∫ y', (f : UnitAddTorus (Fin 1) → ℝ) (e.symm y') ∂(P_i x)) =
      fun x ↦ ∫ u', (f : UnitAddTorus (Fin 1) → ℝ) u' ∂(P_t (e.symm x)) := funext fun x ↦ by
    rw [← map_symm_torusLinearNoiseKernel_eq_noisyDoublingKernel hη x,
      integral_map (φ := e) e.measurable.aemeasurable
        (f := fun y' ↦ (f : UnitAddTorus (Fin 1) → ℝ) (e.symm y'))
        ((Lp.stronglyMeasurable f).comp_measurable e.symm.measurable).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun u' ↦ ?_)
    dsimp only
    rw [e.symm_apply_apply]
  exact hL.trans (hR1.trans (.of_forall (congrFun hR2))).symm

/-- Conjugation intertwining `centeredMarkovL2Op` for `torusLinearNoiseKernel 2 0` and
`noisyDoublingKernel η`. -/
theorem centeredL2TorusEquivIco_centeredMarkovL2Op {η : ℝ} (hη : 0 < η)
    (f : centeredL2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    centeredL2TorusEquivIco
        (centeredMarkovL2Op
          (torusLinearNoiseKernel 2 0 (isTorusProbDensity_wrappedGaussianTorusDensity hη))
          (invariant_torusLinearNoiseKernel (by norm_num) 0
            (isTorusProbDensity_wrappedGaussianTorusDensity hη))
          f) =
      centeredMarkovL2Op (noisyDoublingKernel η) (invariant_noisyDoublingKernel_volume hη)
        (centeredL2TorusEquivIco f) :=
  Subtype.ext (lpL2TorusEquivIco_markovL2Op hη f.1)

/-- Exact $L^2_0(\pi)$ spectral radius of `noisyDoublingKernel η` for every $\eta > 0$:
$\rho = \exp(-2\pi^2 \eta^2)$. -/
theorem markovSpectralRadius_noisyDoublingKernel {η : ℝ} (hη : 0 < η) :
    markovSpectralRadius (noisyDoublingKernel η) (invariant_noisyDoublingKernel_volume hη) =
      Real.exp (-2 * Real.pi ^ 2 * η ^ 2) := by
  let P_t := torusLinearNoiseKernel 2 0 (isTorusProbDensity_wrappedGaussianTorusDensity hη)
  let hinv_t := invariant_torusLinearNoiseKernel (ℓ := 2) (by norm_num) 0
    (isTorusProbDensity_wrappedGaussianTorusDensity hη)
  let P_i := noisyDoublingKernel η
  let hinv_i := invariant_noisyDoublingKernel_volume hη
  have hnorm_eq : markovSpectralRadius P_i hinv_i = markovSpectralRadius P_t hinv_t := by
    rw [markovSpectralRadius_def, markovSpectralRadius_def]
    refine le_antisymm ?_ ?_
    · refine opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_
      let f := centeredL2TorusEquivIco.symm g
      have hfg : centeredL2TorusEquivIco f = g := centeredL2TorusEquivIco.apply_symm_apply g
      calc ‖centeredMarkovL2Op P_i hinv_i g‖
          = ‖centeredL2TorusEquivIco (centeredMarkovL2Op P_t hinv_t f)‖ := by
            rw [centeredL2TorusEquivIco_centeredMarkovL2Op hη f, hfg]
        _ = ‖centeredMarkovL2Op P_t hinv_t f‖ := centeredL2TorusEquivIco.norm_map _
        _ ≤ ‖centeredMarkovL2Op P_t hinv_t‖ * ‖f‖ := (centeredMarkovL2Op P_t hinv_t).le_opNorm f
        _ = ‖centeredMarkovL2Op P_t hinv_t‖ * ‖g‖ := by
            rw [centeredL2TorusEquivIco.symm.norm_map]
    · refine opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
      calc ‖centeredMarkovL2Op P_t hinv_t f‖
          = ‖centeredL2TorusEquivIco (centeredMarkovL2Op P_t hinv_t f)‖ :=
            (centeredL2TorusEquivIco.norm_map _).symm
        _ = ‖centeredMarkovL2Op P_i hinv_i (centeredL2TorusEquivIco f)‖ := by
            rw [centeredL2TorusEquivIco_centeredMarkovL2Op hη f]
        _ ≤ ‖centeredMarkovL2Op P_i hinv_i‖ * ‖centeredL2TorusEquivIco f‖ :=
            (centeredMarkovL2Op P_i hinv_i).le_opNorm _
        _ = ‖centeredMarkovL2Op P_i hinv_i‖ * ‖f‖ := by
            rw [centeredL2TorusEquivIco.norm_map]
  exact hnorm_eq.trans (markovSpectralRadius_noisyExpanding (by norm_num : 1 ≤ 2) 0 hη)

/-- Exact $L^2_0(\pi)$ spectral radius for the calibrated noisy doubling map
(`expanding_map.tex:93-99`): $\rho = 1 / 4$. -/
theorem markovSpectralRadius_noisyDoubling :
    markovSpectralRadius (noisyDoublingKernel doublingNoiseScale)
        (invariant_noisyDoublingKernel_volume doublingNoiseScale_pos) =
      1 / 4 := by
  rw [markovSpectralRadius_noisyDoublingKernel doublingNoiseScale_pos]
  simpa using exp_doublingNoiseScale_mul_sq 1

/-- Exact Markov relaxation time for the calibrated noisy doubling map (`expanding_map.tex:98`):
$\tau_{\mathrm{rel}} = (1 - \rho)^{-1} = 4 / 3$. -/
theorem markovRelaxationTime_noisyDoubling :
    markovRelaxationTime (noisyDoublingKernel doublingNoiseScale)
        (invariant_noisyDoublingKernel_volume doublingNoiseScale_pos) =
      4 / 3 := by
  rw [markovRelaxationTime_def, markovSpectralRadius_noisyDoubling]
  norm_num

private lemma memLp_covFeature_torus :
    MemLp (fun u : UnitAddTorus (Fin 1) ↦
      covFeature PeriodicSobolevRKHS (unitAddTorusFin1EquivIcoZeroOne u)) 2 volume :=
  memLp_covFeature_periodicSobolev.comp_measurePreserving
    measurePreserving_unitAddTorusFin1EquivIcoZeroOne

private lemma adjoint_centeredFeatureOp_ico_centeredL2TorusEquivIco
    (f : centeredL2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    (centeredFeatureOp memLp_covFeature_periodicSobolev).adjoint (centeredL2TorusEquivIco f) =
      (centeredFeatureOp memLp_covFeature_torus).adjoint f := by
  rw [adjoint_centeredFeatureOp_eq_integral_smul memLp_covFeature_periodicSobolev,
    adjoint_centeredFeatureOp_eq_integral_smul memLp_covFeature_torus]
  have hae : (fun x : Set.Ico (0 : ℝ) 1 ↦
        ((centeredL2TorusEquivIco f : centeredL2 volume) : Lp ℝ 2 volume) x •
          covFeature PeriodicSobolevRKHS x) =ᵐ[volume]
      fun x : Set.Ico (0 : ℝ) 1 ↦
        (f.1 : UnitAddTorus (Fin 1) → ℝ) (unitAddTorusFin1EquivIcoZeroOne.symm x) •
          covFeature PeriodicSobolevRKHS (unitAddTorusFin1EquivIcoZeroOne
            (unitAddTorusFin1EquivIcoZeroOne.symm x)) := by
    filter_upwards [coeFn_centeredL2TorusEquivIco f] with x hx
    rw [hx, unitAddTorusFin1EquivIcoZeroOne.apply_symm_apply]
  rw [integral_congr_ae hae]
  exact measurePreserving_unitAddTorusFin1EquivIcoZeroOne_symm.integral_comp'
    (g := fun u : UnitAddTorus (Fin 1) ↦
      (f.1 : UnitAddTorus (Fin 1) → ℝ) u •
        covFeature PeriodicSobolevRKHS (unitAddTorusFin1EquivIcoZeroOne u))

private lemma centeredL2TorusEquivIco_centeredIntegralOp_torus
    (f : centeredL2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    centeredL2TorusEquivIco (centeredIntegralOp memLp_covFeature_torus f) =
      centeredIntegralOp memLp_covFeature_periodicSobolev (centeredL2TorusEquivIco f) := by
  apply ext_inner_right ℝ; intro g'
  let g := centeredL2TorusEquivIco.symm g'
  have hgg' : centeredL2TorusEquivIco g = g' := centeredL2TorusEquivIco.apply_symm_apply g'
  rw [← hgg', centeredL2TorusEquivIco.inner_map_map, inner_centeredIntegralOp_apply,
    inner_centeredIntegralOp_apply]
  exact congrArg₂ (inner ℝ)
    (adjoint_centeredFeatureOp_ico_centeredL2TorusEquivIco f).symm
    (adjoint_centeredFeatureOp_ico_centeredL2TorusEquivIco g).symm

/-- `centeredL2TorusEquivIco` conjugates the centered integral operator of `torusFourierFeature`
with `covKernelTorusWeight` to that of `covFeature PeriodicSobolevRKHS`. -/
theorem centeredL2TorusEquivIco_centeredIntegralOp
    (f : centeredL2 (volume : Measure (UnitAddTorus (Fin 1)))) :
    centeredL2TorusEquivIco
        (centeredIntegralOp
          (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) f) =
      centeredIntegralOp memLp_covFeature_periodicSobolev (centeredL2TorusEquivIco f) := by
  rw [centeredIntegralOp_eq_of_inner_eq
    (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight)
    memLp_covFeature_torus
    (fun u v ↦ (inner_covFeature_unitAddTorus_eq_inner_torusFourierFeature u v).symm)]
  exact centeredL2TorusEquivIco_centeredIntegralOp_torus f

theorem centeredL2TorusEquivIco_symm_centeredIntegralOp
    (g : centeredL2 (volume : Measure (Set.Ico (0 : ℝ) 1))) :
    centeredL2TorusEquivIco.symm (centeredIntegralOp memLp_covFeature_periodicSobolev g) =
      centeredIntegralOp
        (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight)
        (centeredL2TorusEquivIco.symm g) := by
  apply centeredL2TorusEquivIco.injective
  rw [centeredL2TorusEquivIco.apply_symm_apply, centeredL2TorusEquivIco_centeredIntegralOp,
    centeredL2TorusEquivIco.apply_symm_apply]

/-- The effective centered subspace for `covFeature PeriodicSobolevRKHS` on `[0, 1)` is the entire
space $L^2_0(\pi)$. -/
theorem centeredEffectiveSubspace_covFeature_periodicSobolev :
    centeredEffectiveSubspace memLp_covFeature_periodicSobolev = ⊤ := by
  rw [centeredEffectiveSubspace_def, Submodule.orthogonal_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  rw [LinearMap.mem_ker, coe_coe] at hg
  have hker :
      centeredIntegralOp
        (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight)
        (centeredL2TorusEquivIco.symm g) = 0 := by
    rw [← centeredL2TorusEquivIco_symm_centeredIntegralOp, hg, map_zero]
  have htop := centeredEffectiveSubspace_torusFourierFeature
    isSymmetricFourierWeight_covKernelTorusWeight
  rw [centeredEffectiveSubspace_def, Submodule.orthogonal_eq_top_iff, Submodule.eq_bot_iff] at htop
  have h0 : centeredL2TorusEquivIco.symm g = 0 := htop _ hker
  simpa only [LinearIsometryEquiv.apply_symm_apply, map_zero] using
    congrArg centeredL2TorusEquivIco h0

/-- Unitary isomorphism between effective subspaces for `torusFourierFeature` with
`covKernelTorusWeight` and `covFeature PeriodicSobolevRKHS`. -/
@[expose]
def effectiveSubspaceTorusEquivIco :
    centeredEffectiveSubspace
        (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) ≃ₗᵢ[ℝ]
      centeredEffectiveSubspace memLp_covFeature_periodicSobolev where
  toFun f := ⟨centeredL2TorusEquivIco f.1,
    centeredEffectiveSubspace_covFeature_periodicSobolev ▸ Submodule.mem_top⟩
  invFun g := ⟨centeredL2TorusEquivIco.symm g.1,
    centeredEffectiveSubspace_torusFourierFeature
      isSymmetricFourierWeight_covKernelTorusWeight ▸ Submodule.mem_top⟩
  map_add' _ _ := Subtype.ext (map_add centeredL2TorusEquivIco _ _)
  map_smul' _ _ := Subtype.ext (map_smul centeredL2TorusEquivIco _ _)
  left_inv f := Subtype.ext (centeredL2TorusEquivIco.left_inv f.1)
  right_inv g := Subtype.ext (centeredL2TorusEquivIco.right_inv g.1)
  norm_map' f := centeredL2TorusEquivIco.norm_map f.1

@[simp, grind =]
theorem coe_effectiveSubspaceTorusEquivIco
    (f : centeredEffectiveSubspace
      (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight)) :
    (effectiveSubspaceTorusEquivIco f : centeredL2 (volume : Measure (Set.Ico (0 : ℝ) 1))) =
      centeredL2TorusEquivIco f.1 := by
  rfl

@[simp, grind =]
theorem coe_effectiveSubspaceTorusEquivIco_symm
    (g : centeredEffectiveSubspace memLp_covFeature_periodicSobolev) :
    (effectiveSubspaceTorusEquivIco.symm g :
        centeredL2 (volume : Measure (UnitAddTorus (Fin 1)))) =
      centeredL2TorusEquivIco.symm g.1 := by
  rfl

private lemma cfc_conjStarAlgEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℝ E₂] [CompleteSpace E₂] (e : E₁ ≃ₗᵢ[ℝ] E₂) (f : ℝ → ℝ)
    (T : E₁ →L[ℝ] E₁) (hf : ContinuousOn f (spectrum ℝ T)) (hT : IsSelfAdjoint T) :
    LinearIsometryEquiv.conjStarAlgEquiv e (cfc f T) =
      cfc f (LinearIsometryEquiv.conjStarAlgEquiv e T) :=
  StarAlgHom.map_cfc (R := ℝ) (S := ℝ) (LinearIsometryEquiv.conjStarAlgEquiv e).toStarAlgHom
    f T hf e.continuous_conjStarAlgEquiv hT
    (hT.map (LinearIsometryEquiv.conjStarAlgEquiv e).toStarAlgHom)

private lemma conjStarAlgEquiv_effectiveSubspaceTorusEquivIco_centeredEffectiveOp :
    LinearIsometryEquiv.conjStarAlgEquiv effectiveSubspaceTorusEquivIco
        (centeredEffectiveOp
          (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight)) =
      centeredEffectiveOp memLp_covFeature_periodicSobolev := by
  ext1 g
  apply Subtype.ext
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  change centeredL2TorusEquivIco
      (centeredIntegralOp
        (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight)
        (centeredL2TorusEquivIco.symm g.1)) =
    centeredIntegralOp memLp_covFeature_periodicSobolev g.1
  rw [centeredL2TorusEquivIco_centeredIntegralOp, centeredL2TorusEquivIco.apply_symm_apply]

/-- `effectiveSubspaceTorusEquivIco` conjugates `centeredEffectiveScaleOp` across torus and
`[0, 1)` covariance spaces. -/
theorem effectiveSubspaceTorusEquivIco_centeredEffectiveScaleOp (α : ℝ)
    (g : centeredEffectiveSubspace
      (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight)) :
    effectiveSubspaceTorusEquivIco
        (centeredEffectiveScaleOp
          (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) α g) =
      centeredEffectiveScaleOp memLp_covFeature_periodicSobolev α
        (effectiveSubspaceTorusEquivIco g) := by
  by_cases hα : α ≤ 0
  · rw [centeredEffectiveScaleOp_of_nonpos
        (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) hα,
      centeredEffectiveScaleOp_of_nonpos memLp_covFeature_periodicSobolev hα,
      id_apply, id_apply]
  · push Not at hα
    have hcfc :
        LinearIsometryEquiv.conjStarAlgEquiv effectiveSubspaceTorusEquivIco
            (centeredEffectiveScaleOp
              (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) α) =
          cfc (fun t : ℝ ↦ t ^ (max α 0 / 2))
            (LinearIsometryEquiv.conjStarAlgEquiv effectiveSubspaceTorusEquivIco
              (centeredEffectiveOp
                (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight))) :=
      cfc_conjStarAlgEquiv effectiveSubspaceTorusEquivIco
        (fun t : ℝ ↦ t ^ (max α 0 / 2))
        (centeredEffectiveOp
          (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight))
        (Real.continuous_rpow_const (by positivity)).continuousOn
        (isSelfAdjoint_centeredEffectiveOp
          (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight))
    have hcfc' :
        cfc (fun t : ℝ ↦ t ^ (max α 0 / 2))
            (LinearIsometryEquiv.conjStarAlgEquiv effectiveSubspaceTorusEquivIco
              (centeredEffectiveOp
                (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight))) =
          centeredEffectiveScaleOp memLp_covFeature_periodicSobolev α :=
      congrArg (cfc (fun t : ℝ ↦ t ^ (max α 0 / 2)))
        conjStarAlgEquiv_effectiveSubspaceTorusEquivIco_centeredEffectiveOp
    have hpt := DFunLike.congr_fun (hcfc.trans hcfc') (effectiveSubspaceTorusEquivIco g)
    have hconj :
        LinearIsometryEquiv.conjStarAlgEquiv effectiveSubspaceTorusEquivIco
            (centeredEffectiveScaleOp
              (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) α)
            (effectiveSubspaceTorusEquivIco g) =
          effectiveSubspaceTorusEquivIco
            (centeredEffectiveScaleOp
              (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) α g) := by
      rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
      exact congrArg (fun x ↦
        effectiveSubspaceTorusEquivIco
          (centeredEffectiveScaleOp
            (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) α x))
        (effectiveSubspaceTorusEquivIco.symm_apply_apply g)
    exact hconj.symm.trans hpt

/-- Unitary equivalence between the centered Hilbert-scale power spaces $\mathcal{E}_\alpha$ on
`UnitAddTorus (Fin 1)` (with weights `covKernelTorusWeight`) and on `Set.Ico (0 : ℝ) 1` (with
feature map `covFeature PeriodicSobolevRKHS`). -/
@[expose]
def powerSpaceTorusEquivIco (α : ℝ) :
    CenteredPowerSpace
        (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) α ≃ₗᵢ[ℝ]
      CenteredPowerSpace memLp_covFeature_periodicSobolev α :=
  (scaleIsoPos
      (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) α).symm.trans
    (effectiveSubspaceTorusEquivIco.trans
      (scaleIsoPos memLp_covFeature_periodicSobolev α))

theorem powerSpaceTorusEquivIco_def (α : ℝ) :
    powerSpaceTorusEquivIco α =
      (scaleIsoPos
          (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) α).symm.trans
        (effectiveSubspaceTorusEquivIco.trans
          (scaleIsoPos memLp_covFeature_periodicSobolev α)) := by
  rfl

@[simp, grind =]
theorem preimage_powerSpaceTorusEquivIco (α : ℝ)
    (f : CenteredPowerSpace
      (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) α) :
    (powerSpaceTorusEquivIco α f).preimage = effectiveSubspaceTorusEquivIco f.preimage := by
  rfl

@[simp, grind =]
theorem preimage_powerSpaceTorusEquivIco_symm (α : ℝ)
    (g : CenteredPowerSpace memLp_covFeature_periodicSobolev α) :
    ((powerSpaceTorusEquivIco α).symm g).preimage =
      effectiveSubspaceTorusEquivIco.symm g.preimage := by
  rfl

@[simp, grind =]
theorem toCenteredL2_powerSpaceTorusEquivIco (α : ℝ)
    (f : CenteredPowerSpace
      (memLp_torusFourierFeature isSymmetricFourierWeight_covKernelTorusWeight) α) :
    (powerSpaceTorusEquivIco α f).toCenteredL2 = centeredL2TorusEquivIco f.toCenteredL2 := by
  rw [CenteredPowerSpace.toCenteredL2_def, CenteredPowerSpace.toEffectiveSubspace_def,
    preimage_powerSpaceTorusEquivIco,
    ← effectiveSubspaceTorusEquivIco_centeredEffectiveScaleOp α f.preimage,
    coe_effectiveSubspaceTorusEquivIco]
  rfl

@[simp, grind =]
theorem toCenteredL2_powerSpaceTorusEquivIco_symm (α : ℝ)
    (g : CenteredPowerSpace memLp_covFeature_periodicSobolev α) :
    ((powerSpaceTorusEquivIco α).symm g).toCenteredL2 =
      centeredL2TorusEquivIco.symm g.toCenteredL2 := by
  apply centeredL2TorusEquivIco.injective
  rw [centeredL2TorusEquivIco.apply_symm_apply, ← toCenteredL2_powerSpaceTorusEquivIco,
    (powerSpaceTorusEquivIco α).apply_symm_apply]

end TorusIcoOperatorTransport

/-! ### 4. Covariance power-space realization, Hilbert-scale contraction, and KRR assumptions -/

section DoublingCovarianceVerification

/-- Continuous pointwise reproducing realization of `CenteredPowerSpace
memLp_covFeature_periodicSobolev α` for every $\alpha > 1 / 2$, transported from
`fourierScalePowerRealization` on `UnitAddTorus (Fin 1)`. -/
@[expose]
def doublingCovPowerRealization (α : ℝ) (hα : 1 / 2 < α) :
    PowerSpaceRealization memLp_covFeature_periodicSobolev α :=
  let ha := isSymmetricFourierWeight_covKernelTorusWeight
  let hα0 : 0 ≤ α := by linarith
  let hκ := (summable_covKernelTorusWeight_rpow_iff α).mpr hα
  let R := fourierScalePowerRealization ha hα0 hκ
  let U := powerSpaceTorusEquivIco α
  let e := unitAddTorusFin1EquivIcoZeroOne
  { representer := fun x ↦ U (R.representer (e.symm x))
    evalFun := fun f x ↦ R.evalFun (U.symm f) (e.symm x)
    stronglyMeasurable_representer :=
      (U.continuous.comp
        ((continuous_fourierScalePowerRealization_representer ha hα0 hκ).comp
          continuous_unitAddTorusFin1EquivIcoZeroOne_symm)).stronglyMeasurable
    evalFun_eq_inner := fun f x ↦ by
      rw [R.evalFun_eq_inner, ← U.inner_map_map, U.apply_symm_apply]
    coeFn_toCenteredL2_ae_eq := fun f ↦ by
      have h1 : ((f.toCenteredL2 : centeredL2 volume) : Lp ℝ 2 volume) =
          lpL2TorusEquivIco (U.symm f).toCenteredL2.1 := by
        rw [← coe_centeredL2TorusEquivIco, ← toCenteredL2_powerSpaceTorusEquivIco,
          U.apply_symm_apply]
      have h2 : (lpL2TorusEquivIco (U.symm f).toCenteredL2.1 : Set.Ico (0 : ℝ) 1 → ℝ) =ᵐ[volume]
          fun x ↦ (((U.symm f).toCenteredL2 : centeredL2 volume) : Lp ℝ 2 volume) (e.symm x) :=
        coeFn_lpL2TorusEquivIco (U.symm f).toCenteredL2.1
      have h3 : (fun x : Set.Ico (0 : ℝ) 1 ↦
            (((U.symm f).toCenteredL2 : centeredL2 volume) : Lp ℝ 2 volume) (e.symm x)) =ᵐ[volume]
          fun x ↦ R.evalFun (U.symm f) (e.symm x) :=
        measurePreserving_unitAddTorusFin1EquivIcoZeroOne_symm.quasiMeasurePreserving.ae_eq_comp
          (R.coeFn_toCenteredL2_ae_eq (U.symm f))
      exact h1 ▸ h2.trans h3 }

theorem doublingCovPowerRealization_representer (α : ℝ) (hα : 1 / 2 < α)
    (x : Set.Ico (0 : ℝ) 1) :
    (doublingCovPowerRealization α hα).representer x =
      powerSpaceTorusEquivIco α
        ((fourierScalePowerRealization isSymmetricFourierWeight_covKernelTorusWeight
          (by linarith) ((summable_covKernelTorusWeight_rpow_iff α).mpr hα)).representer
          (unitAddTorusFin1EquivIcoZeroOne.symm x)) := by
  rfl

theorem doublingCovPowerRealization_evalFun (α : ℝ) (hα : 1 / 2 < α)
    (f : CenteredPowerSpace memLp_covFeature_periodicSobolev α) (x : Set.Ico (0 : ℝ) 1) :
    (doublingCovPowerRealization α hα).evalFun f x =
      (fourierScalePowerRealization isSymmetricFourierWeight_covKernelTorusWeight
        (by linarith) ((summable_covKernelTorusWeight_rpow_iff α).mpr hα)).evalFun
        ((powerSpaceTorusEquivIco α).symm f) (unitAddTorusFin1EquivIcoZeroOne.symm x) := by
  rfl

/-- Continuity of the representer map $x \mapsto \overline{\Phi}_\alpha(x)$ on `[0, 1)`. -/
theorem continuous_representer_doublingCovPowerRealization (α : ℝ) (hα : 1 / 2 < α) :
    Continuous (doublingCovPowerRealization α hα).representer :=
  (powerSpaceTorusEquivIco α).continuous.comp
    ((continuous_fourierScalePowerRealization_representer
      isSymmetricFourierWeight_covKernelTorusWeight (by linarith)
      ((summable_covKernelTorusWeight_rpow_iff α).mpr hα)).comp
      continuous_unitAddTorusFin1EquivIcoZeroOne_symm)

/-- Continuity of every realized function $x \mapsto f(x)$ on `[0, 1)` for
$f \in \mathcal{E}_\alpha$. -/
theorem continuous_evalFun_doublingCovPowerRealization (α : ℝ) (hα : 1 / 2 < α)
    (f : CenteredPowerSpace memLp_covFeature_periodicSobolev α) :
    Continuous ((doublingCovPowerRealization α hα).evalFun f) :=
  (doublingCovPowerRealization α hα).continuous_evalFun_of_continuous
    (continuous_representer_doublingCovPowerRealization α hα) f

/-- Exact representer norm identity $\|\overline{\Phi}_\alpha(x)\|_\alpha = \kappa_\alpha$
for every $x \in [0, 1)$ (`expanding_map.tex:336`). -/
theorem norm_doublingCovPowerRealization_representer (α : ℝ) (hα : 1 / 2 < α)
    (x : Set.Ico (0 : ℝ) 1) :
    ‖(doublingCovPowerRealization α hα).representer x‖ =
      fourierScaleConst covKernelTorusWeight α := by
  rw [doublingCovPowerRealization_representer, (powerSpaceTorusEquivIco α).norm_map]
  exact norm_fourierScalePowerRealization_representer _ _ _ _

/-- Centered Dirac dual-norm identity (`expanding_map.tex:336`):
$\|\delta_x - \pi\|_{-\alpha} = \mathrm{MMD}_\alpha(\delta_x, \pi) = \kappa_\alpha$ for every
$x \in [0, 1)$. -/
theorem mmd_doublingCovPowerRealization_dirac_volume (α : ℝ) (hα : 1 / 2 < α)
    (x : Set.Ico (0 : ℝ) 1) :
    mmd (doublingCovPowerRealization α hα).representer (Measure.dirac x) volume =
      fourierScaleConst covKernelTorusWeight α := by
  let R := doublingCovPowerRealization α hα
  have hπ : Integrable R.representer volume :=
    R.integrable_representer_of_norm_le fun y ↦
      (norm_doublingCovPowerRealization_representer α hα y).le
  rw [R.mmd_representer_dirac_pi hπ x]
  exact norm_doublingCovPowerRealization_representer α hα x

/-- Compatibility of `doublingCovPowerRealization α hα` with `covFeature PeriodicSobolevRKHS` for
every $\alpha \in (1 / 2, 1]$. -/
theorem isCompatiblePowerRealization_doublingCov {α : ℝ} (hα_lo : 1 / 2 < α) (hα1 : α ≤ 1) :
    IsCompatiblePowerRealization (doublingCovPowerRealization α hα_lo) (by linarith) hα1 :=
  have : (volume : Measure (Set.Ico (0 : ℝ) 1)).IsOpenPosMeasure :=
    isOpenPosMeasure_volume_icoZeroOne
  IsCompatiblePowerRealization.of_continuous_isOpenPosMeasure _ (by linarith) hα1
    continuous_covFeature_periodicSobolev
    (continuous_evalFun_doublingCovPowerRealization α hα_lo)

private lemma fourierScaleContraction_term_eq (α : ℝ) (m : {m : Fin 1 → ℤ // m ≠ 0}) :
    ‖UnitAddTorus.mFourierCoeff
        (fun u ↦ (wrappedGaussianTorusDensity doublingNoiseScale u : ℂ)) m.1‖ *
        (covKernelTorusWeight m.1 / covKernelTorusWeight ((2 : ℕ) • m.1)) ^ (α / 2) =
      (4 : ℝ) ^ (-((m.1 0) ^ 2 : ℤ)) *
        (covKernelWeight (m.1 0) / covKernelWeight (2 * m.1 0)) ^ (α / 2) := by
  rw [mFourierCoeff_wrappedGaussianTorusDensity doublingNoiseScale_pos, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, exp_doublingNoiseScale_mul_sq,
    covKernelTorusWeight_apply, covKernelTorusWeight_apply, Pi.smul_apply, nsmul_eq_mul]
  rfl

/-- Exact Hilbert-scale contraction constant for the covariance kernel of the noisy doubling map
(`expanding_map.tex:323-334`):
$R_\alpha = \frac{1}{4}(8 / 5)^{\alpha / 2}$ for every $\alpha \in [0, 1]$. -/
theorem fourierScaleContraction_covKernelTorusWeight {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    fourierScaleContraction covKernelTorusWeight α 2
        (wrappedGaussianTorusDensity doublingNoiseScale) =
      (1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2) := by
  rw [fourierScaleContraction_def]
  have heq : (⨆ m : {m : Fin 1 → ℤ // m ≠ 0},
        ‖UnitAddTorus.mFourierCoeff
          (fun u ↦ (wrappedGaussianTorusDensity doublingNoiseScale u : ℂ)) m.1‖ *
          (covKernelTorusWeight m.1 / covKernelTorusWeight ((2 : ℕ) • m.1)) ^ (α / 2)) =
      ⨆ k : {k : ℤ // k ≠ 0},
        (4 : ℝ) ^ (-(k.1 ^ 2 : ℤ)) *
          (covKernelWeight k.1 / covKernelWeight (2 * k.1)) ^ (α / 2) := by
    have hfun : (fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦
          ‖UnitAddTorus.mFourierCoeff
            (fun u ↦ (wrappedGaussianTorusDensity doublingNoiseScale u : ℂ)) m.1‖ *
            (covKernelTorusWeight m.1 / covKernelTorusWeight ((2 : ℕ) • m.1)) ^ (α / 2)) =
        fun m ↦ (4 : ℝ) ^ (-(((fin1NeZeroEquivIntNeZero m).1) ^ 2 : ℤ)) *
          (covKernelWeight (fin1NeZeroEquivIntNeZero m).1 /
            covKernelWeight (2 * (fin1NeZeroEquivIntNeZero m).1)) ^ (α / 2) :=
      funext (fourierScaleContraction_term_eq α)
    rw [hfun]
    exact fin1NeZeroEquivIntNeZero.iSup_comp
      (g := fun k : {k : ℤ // k ≠ 0} ↦
        (4 : ℝ) ^ (-(k.1 ^ 2 : ℤ)) * (covKernelWeight k.1 / covKernelWeight (2 * k.1)) ^ (α / 2))
  exact heq.trans (iSup_covKernelScaleRatio hα0 hα1)

theorem bddAbove_covKernelTorusWeight_contraction {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    BddAbove (Set.range fun m : {m : Fin 1 → ℤ // m ≠ 0} ↦
      ‖UnitAddTorus.mFourierCoeff
        (fun u ↦ (wrappedGaussianTorusDensity doublingNoiseScale u : ℂ)) m.1‖ *
        (covKernelTorusWeight m.1 / covKernelTorusWeight ((2 : ℕ) • m.1)) ^ (α / 2)) := by
  by_contra hnot
  have hzero :
      fourierScaleContraction covKernelTorusWeight α 2
        (wrappedGaussianTorusDensity doublingNoiseScale) = 0 := by
    rw [fourierScaleContraction_def]
    exact Real.iSup_of_not_bddAbove hnot
  rw [fourierScaleContraction_covKernelTorusWeight hα0 hα1] at hzero
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2) := by positivity
  exact hpos.ne' hzero

/-- **Covariance Hilbert-scale contraction (`expanding_map.tex:310-343`)**: for every
$\alpha \in (1 / 2, 1]$, `noisyDoublingKernel doublingNoiseScale` satisfies
`IsHilbertScaleContracted` on `[0, 1)` for `covFeature PeriodicSobolevRKHS` with contraction
rate $\rho_\alpha = \frac{1}{4}(8 / 5)^{\alpha / 2} \le 1 / \sqrt{10} < 1$ and embedding
constant $\kappa_\alpha = \mathrm{fourierScaleConst}\,c\,\alpha$. -/
theorem isHilbertScaleContracted_noisyDoubling_cov {α : ℝ} (hα_lo : 1 / 2 < α) (hα1 : α ≤ 1) :
    IsHilbertScaleContracted (noisyDoublingKernel doublingNoiseScale) volume
      memLp_covFeature_periodicSobolev α (doublingCovPowerRealization α hα_lo)
      ((1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2)) (fourierScaleConst covKernelTorusWeight α) := by
  have hα0 : 0 ≤ α := by linarith
  have hκ := (summable_covKernelTorusWeight_rpow_iff α).mpr hα_lo
  have ha := isSymmetricFourierWeight_covKernelTorusWeight
  have hbdd := bddAbove_covKernelTorusWeight_contraction hα0 hα1
  have hR_eq := fourierScaleContraction_covKernelTorusWeight hα0 hα1
  have hR_lt : fourierScaleContraction covKernelTorusWeight α 2
      (wrappedGaussianTorusDensity doublingNoiseScale) < 1 := by
    rw [hR_eq]
    exact (covKernelScaleRatio_le_inv_sqrt_ten hα1).1.trans_lt
      (covKernelScaleRatio_le_inv_sqrt_ten hα1).2
  have hcon_t := isHilbertScaleContracted_torusLinearNoiseKernel ha hα0 hκ (by norm_num : 1 ≤ 2) 0
    (isTorusProbDensity_wrappedGaussianTorusDensity doublingNoiseScale_pos) hbdd hR_lt
  rw [hR_eq] at hcon_t
  obtain ⟨-, hρ0, hρ1, hκ0, -, P_t, hPt_norm, hPt_markov⟩ := hcon_t
  let U := powerSpaceTorusEquivIco α
  let e := unitAddTorusFin1EquivIcoZeroOne
  let P_i : CenteredPowerSpace memLp_covFeature_periodicSobolev α →L[ℝ]
      CenteredPowerSpace memLp_covFeature_periodicSobolev α :=
    U.toLinearIsometry.toContinuousLinearMap.comp
      (P_t.comp U.symm.toLinearIsometry.toContinuousLinearMap)
  refine ⟨hα0, hρ0, hρ1, hκ0,
    fun x ↦ (norm_doublingCovPowerRealization_representer α hα_lo x).le, P_i, ?_, ?_⟩
  · refine opNorm_le_bound _ hρ0 fun f ↦ ?_
    change ‖U (P_t (U.symm f))‖ ≤ _
    rw [U.norm_map]
    calc ‖P_t (U.symm f)‖ ≤ ‖P_t‖ * ‖U.symm f‖ := P_t.le_opNorm (U.symm f)
      _ ≤ ((1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2)) * ‖f‖ := by
          rw [U.symm.norm_map]
          exact mul_le_mul_of_nonneg_right hPt_norm (norm_nonneg f)
  · intro f x
    rw [doublingCovPowerRealization_evalFun]
    change (fourierScalePowerRealization ha hα0 hκ).evalFun (U.symm (U (P_t (U.symm f))))
        (e.symm x) = _
    rw [U.symm_apply_apply, hPt_markov (U.symm f) (e.symm x),
      ← map_symm_torusLinearNoiseKernel_eq_noisyDoublingKernel doublingNoiseScale_pos x]
    have hfun : (fun y : Set.Ico (0 : ℝ) 1 ↦
          (doublingCovPowerRealization α hα_lo).evalFun f y) =
        fun y ↦ (fourierScalePowerRealization ha hα0 hκ).evalFun (U.symm f) (e.symm y) :=
      funext fun y ↦ doublingCovPowerRealization_evalFun α hα_lo f y
    rw [hfun, integral_map (φ := e) e.measurable.aemeasurable
      (f := fun y ↦ (fourierScalePowerRealization ha hα0 hκ).evalFun (U.symm f) (e.symm y))
      ((continuous_fourierScalePowerRealization_evalFun ha hα0 hκ (U.symm f)).comp
        continuous_unitAddTorusFin1EquivIcoZeroOne_symm).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun u' ↦ ?_)
    dsimp only
    rw [e.symm_apply_apply]

/-- **Assumption 4.1 (`ass:markov-chain`) for the noisy doubling map** (`expanding_map.tex:85-100,
345-380`; `learning_guarantees.tex:134-155`): stationary under Lebesgue measure on `[0, 1)`,
$L^2_0(\pi)$ spectral radius $\rho = 1 / 4 < 1$, bounded innovations $M = 1$, and conditional
innovation variance $\sigma^2 = 1 / 4$ ($\sigma = 1 / 2$). -/
theorem krrMarkovAssumptions_noisyDoubling :
    KRRMarkovAssumptions (noisyDoublingKernel doublingNoiseScale) volume Subtype.val 1 (1 / 2) where
  invariant := invariant_noisyDoublingKernel_volume doublingNoiseScale_pos
  measurable_resp := measurable_subtype_coe
  memLp_resp := MemLp.of_bound continuous_subtype_val.aestronglyMeasurable 1 (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg x.2.1]; exact x.2.2.le)
  spectralGap := markovSpectralRadius_noisyDoubling ▸ (by norm_num : (1 / 4 : ℝ) < 1)
  M_nonneg := zero_le_one
  sigma_nonneg := by norm_num
  ae_abs_innov_le := fun x ↦ .of_forall fun y ↦ by
    rw [oneStepTarget_apply]
    exact abs_sub_doublingRegression_le_one x y
  integral_sq_innov_le := fun x ↦ by
    rw [oneStepTarget_apply]
    exact (integral_sq_sub_doublingRegression_le x).trans_eq (by norm_num)

/-- **Assumption 4.2 (`ass:feature-map`) for the noisy doubling map** (`expanding_map.tex:310-343`;
`learning_guarantees.tex:134-155`): for every $\alpha \in (1 / 2, 1]$, `PeriodicSobolevRKHS`
satisfies `KRRFeatureAssumptions` with feature bound $\kappa = \mathrm{sobolevFeatureBound}$,
contraction rate $\rho_\alpha = \frac{1}{4}(8 / 5)^{\alpha / 2}$, and embedding constant
$\kappa_\alpha = \mathrm{fourierScaleConst}\,c\,\alpha$. -/
theorem krrFeatureAssumptions_noisyDoubling {α : ℝ} (hα_lo : 1 / 2 < α) (hα1 : α ≤ 1) :
    KRRFeatureAssumptions PeriodicSobolevRKHS (noisyDoublingKernel doublingNoiseScale) volume
      sobolevFeatureBound α ((1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2))
      (fourierScaleConst covKernelTorusWeight α) :=
  have : (volume : Measure (Set.Ico (0 : ℝ) 1)).IsOpenPosMeasure :=
    isOpenPosMeasure_volume_icoZeroOne
  KRRFeatureAssumptions.of_continuous_isOpenPosMeasure PeriodicSobolevRKHS
    (noisyDoublingKernel doublingNoiseScale) volume
    (rkhsFeature_periodicSobolev_eq ▸ continuous_periodicSobolevFeature.stronglyMeasurable)
    (rkhsFeature_periodicSobolev_eq ▸ continuous_periodicSobolevFeature)
    sobolevFeatureBound_nonneg
    (fun x ↦ by rw [rkhsFeature_periodicSobolev_eq]; exact (norm_periodicSobolevFeature x).le)
    (by linarith) hα1 (doublingCovPowerRealization α hα_lo)
    (continuous_evalFun_doublingCovPowerRealization α hα_lo)
    (isHilbertScaleContracted_noisyDoubling_cov hα_lo hα1)

/-- Exact contraction constant at $\alpha = 1$: $\rho_1 = \frac{1}{4}(8 / 5)^{1/2} =
1 / \sqrt{10}$ (`expanding_map.tex:338`; `learning_guarantees.tex:153`). -/
theorem doublingCovContraction_one_eq :
    (1 / 4 : ℝ) * (8 / 5 : ℝ) ^ ((1 : ℝ) / 2) = 1 / Real.sqrt 10 := by
  rw [← Real.sqrt_eq_rpow]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 5),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  norm_num

/-- Strict separation $\rho = 1 / 4 < 1 / \sqrt{10} = \rho_1$ between the $L^2(\pi)$ spectral
radius and the $\alpha = 1$ covariance Hilbert-scale contraction rate
(`learning_guarantees.tex:153-154`). -/
theorem markovSpectralRadius_noisyDoubling_lt_one_div_sqrt_ten :
    markovSpectralRadius (noisyDoublingKernel doublingNoiseScale)
        (invariant_noisyDoublingKernel_volume doublingNoiseScale_pos) <
      1 / Real.sqrt 10 := by
  rw [markovSpectralRadius_noisyDoubling, one_div_lt_one_div (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num))]
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Specialization of `isHilbertScaleContracted_noisyDoubling_cov` at $\alpha = 1$ with
$\rho_1 = 1 / \sqrt{10}$. -/
theorem isHilbertScaleContracted_noisyDoubling_cov_one :
    IsHilbertScaleContracted (noisyDoublingKernel doublingNoiseScale) volume
      memLp_covFeature_periodicSobolev 1 (doublingCovPowerRealization 1 (by norm_num))
      (1 / Real.sqrt 10) (fourierScaleConst covKernelTorusWeight 1) := by
  simpa only [doublingCovContraction_one_eq] using
    isHilbertScaleContracted_noisyDoubling_cov (α := 1) (by norm_num) le_rfl

/-- Specialization of `krrFeatureAssumptions_noisyDoubling` at $\alpha = 1$ with
$\rho_1 = 1 / \sqrt{10}$. -/
theorem krrFeatureAssumptions_noisyDoubling_one :
    KRRFeatureAssumptions PeriodicSobolevRKHS (noisyDoublingKernel doublingNoiseScale) volume
      sobolevFeatureBound 1 (1 / Real.sqrt 10) (fourierScaleConst covKernelTorusWeight 1) := by
  simpa only [doublingCovContraction_one_eq] using
    krrFeatureAssumptions_noisyDoubling (α := 1) (by norm_num) le_rfl

/-- Uniform geometric $\mathrm{MMD}_\Phi$ convergence for the covariance feature map of
`PeriodicSobolevRKHS` along `noisyDoublingKernel doublingNoiseScale`. -/
theorem mmd_noisyDoubling_cov_pow_comp_le {α : ℝ} (hα_lo : 1 / 2 < α) (hα1 : α ≤ 1)
    (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsProbabilityMeasure μ] (n : ℕ) :
    mmd (covFeature PeriodicSobolevRKHS)
        (((noisyDoublingKernel doublingNoiseScale) ^ n : Kernel _ _) ∘ₘ μ) volume ≤
      (sobolevFeatureBound ^ 2) ^ (1 - α) * fourierScaleConst covKernelTorusWeight α *
        ((1 / 4 : ℝ) * (8 / 5 : ℝ) ^ (α / 2)) ^ n :=
  (isHilbertScaleContracted_noisyDoubling_cov hα_lo hα1).mmd_feature_pow_comp_le
    (invariant_noisyDoublingKernel_volume doublingNoiseScale_pos) (by linarith) hα1
    (isCompatiblePowerRealization_doublingCov hα_lo hα1) (sq_nonneg sobolevFeatureBound)
    continuous_covFeature_periodicSobolev.stronglyMeasurable
    (fun x ↦ (norm_covFeature_periodicSobolev x).le) μ n

end DoublingCovarianceVerification

end Papers.arxiv_2610_13916
