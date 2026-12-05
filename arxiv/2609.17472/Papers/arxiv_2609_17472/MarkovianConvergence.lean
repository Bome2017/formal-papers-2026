module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Papers.arxiv_2609_17472.FractionalSincKernel
public import Papers.arxiv_2609_17472.HolderDifference
public import Papers.arxiv_2609_17472.MarkovianSde
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.BrownianMotion.UsualFiltration
import TauCeti.Probability.Independence.Completion

/-!
# Fractional Sinc Convergence, Markovian OU Link, and Nonlinear Non-Vacuity Witnesses

Formalization (under standard Lean axioms) of Section 5 and Section 6.2 of `arXiv:2609.17472v1`
(Noé Corneille, Kristin Kirchner, Pietro Pezzoli Frigerio):

* `\label{thm:C0_error_fracker}` — `c0_and_lpLq_error_fracSinc`: exponential `h`-rate
  convergence in `C^0([0, T]; L^p(Ω))` and `L^p(Ω; L^q(0, T))` (`q ∈ [1, p]`) for calibrated
  fractional sinc approximations with `β = 0` (`H₁ ∈ (-1/2, 1/2)`, `H₂ ∈ (0, 1/2)`, `p > 1 / α`).
* `\label{rmk:calibrate_all_exponents_beta0}` — `c0_and_lpLq_error_fracSinc_nodes`: reformulation
  of `c0_and_lpLq_error_fracSinc` in terms of quadrature node counts `N₁(h, 0)` and `N₂(h, 0)`.
* `\label{thm:holder_bound_fracker}` — `holder_error_fracSinc`: exponential `h`-rate convergence
  in `C^{β_star}([0, T]; L^p(Ω))` and Kolmogorov–Chentsov `L^p(Ω; C^ν([0, T]))` norms for
  `β_star ∈ (0, α)` and `ν ∈ (0, β_star - 1 / p)`.
* `\label{rmk:calibrate_all_exponents}` — `holder_error_fracSinc_nodes`: node-count rate
  reformulation of `holder_error_fracSinc` in terms of `N₁(h, β_star)` and `N₂(h, β_star)`.
* `exists_unique_markovian_fracSinc_approximation`: end-to-end well-posedness, finite-dimensional
  Ornstein–Uhlenbeck auxiliary SDE reconstruction `XHat = X₀ + Y w₁ + Z w₂`, and strong
  convergence across both `β = 0` and `β_star ∈ (0, α)`.
* `fracSinc_markovian_nonvacuity` and `sincRlfBm_markovian_covariance_witness`: joint non-vacuity
  witnesses on canonical completed Wiener space for a rough-drift (`H₁ = -1/4`) nonlinear
  sin/cos SVE and for the 1D sinc Riemann–Liouville fractional Brownian motion covariance.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_17472

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.Frobenius Real Topology

/-! ### Private `L^p` integration, filtration completion, and nonlinear Lipschitz helpers -/

private lemma two_le_of_inv_fracAlpha_lt {H₁ H₂ p : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hp : 1 / fracAlpha H₁ H₂ < p) : 2 ≤ p := by
  have hα := fracAlpha_mem_Ioo hH₁ hH₂
  have h2 : (2 : ℝ) < 1 / fracAlpha H₁ H₂ := by rw [lt_div_iff₀ hα.1]; linarith [hα.2]
  linarith

private lemma integral_rpow_eLpNorm_Ioo_le {f : ℝ → ℝ} {r : ℝ≥0∞} {T q M : ℝ} (hT : 0 < T)
    (hq : 1 ≤ q) (hM : 0 ≤ M) (hfin : eLpNorm f r (volume.restrict (Ioo 0 T)) < ⊤)
    (hbd : ∀ u ∈ Icc 0 T, (eLpNorm f r (volume.restrict (Ioo 0 u))).toReal ≤ M) :
    (∫ u in Ioo 0 T, (eLpNorm f r (volume.restrict (Ioo 0 u))).toReal ^ q) ^ (1 / q) ≤
      M * max 1 T := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let φ : ℝ → ℝ := fun u ↦ (eLpNorm f r (volume.restrict (Ioo 0 (min u T)))).toReal ^ q
  have hmono : Monotone φ := fun u v huv ↦ by
    dsimp only [φ]
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono
      ((eLpNorm_mono_measure f (Measure.restrict_mono_set volume
        (Ioo_subset_Ioo_right (min_le_right v T)))).trans_lt hfin).ne
      (eLpNorm_mono_measure f (Measure.restrict_mono_set volume
        (Ioo_subset_Ioo_right (min_le_min huv le_rfl))))) hq0.le
  have hae : (fun u ↦ (eLpNorm f r (volume.restrict (Ioo 0 u))).toReal ^ q) =ᵐ[
      volume.restrict (Ioo 0 T)] φ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by dsimp only [φ]; rw [min_eq_left hu.2.le]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ M ^ q) (Ioo 0 T) volume :=
    integrableOn_const (hs := by simp [Real.volume_Ioo])
  have hpt : ∀ᵐ u ∂volume.restrict (Ioo 0 T),
      (eLpNorm f r (volume.restrict (Ioo 0 u))).toReal ^ q ≤ M ^ q :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
      Real.rpow_le_rpow ENNReal.toReal_nonneg (hbd u ⟨hu.1.le, hu.2.le⟩) hq0.le
  have hint_lhs : IntegrableOn (fun u ↦ (eLpNorm f r (volume.restrict (Ioo 0 u))).toReal ^ q)
      (Ioo 0 T) volume :=
    hint_const.mono' (hmono.measurable.aestronglyMeasurable.congr hae.symm)
      (hpt.mono fun _ hu ↦ by
        rwa [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)])
  have hint_le : ∫ u in Ioo 0 T, (eLpNorm f r (volume.restrict (Ioo 0 u))).toReal ^ q ≤ T * M ^ q :=
    (setIntegral_mono_ae_restrict hint_lhs hint_const hpt).trans_eq (by
      rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left hT.le, smul_eq_mul])
  have hpow := Real.rpow_le_rpow
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
    hint_le (one_div_nonneg.mpr hq0.le)
  rw [Real.mul_rpow hT.le (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
    mul_one_div_cancel hq0.ne', Real.rpow_one] at hpow
  have hT_rpow : T ^ (1 / q) ≤ max 1 T := by
    rcases le_or_gt T 1 with hT1 | hT1
    · exact ((Real.rpow_le_rpow hT.le hT1 (one_div_nonneg.mpr hq0.le)).trans_eq
        (Real.one_rpow _)).trans (le_max_left _ _)
    · exact ((Real.rpow_le_rpow_of_exponent_le hT1.le (div_le_one_of_le₀ hq hq0.le)).trans_eq
        (Real.rpow_one _)).trans (le_max_right _ _)
  exact hpow.trans ((mul_le_mul_of_nonneg_right hT_rpow hM).trans_eq (mul_comm _ _))

private lemma exp_neg_div_le_half_sum_nodes {H₁ H₂ β δ h : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hβ : β ∈ Ico 0 (fracAlpha H₁ H₂)) (hδ : δ < π ^ 2) (hh : 0 < h) :
    2 * Real.exp (-(π ^ 2 - δ) / h) ≤
      Real.exp (-sincRateFactor H₁ β 1 δ * Real.sqrt ((fracSincNodes1 H₁ β δ h : ℝ) - 3)) +
        Real.exp (-sincRateFactor H₂ β 2 δ * Real.sqrt ((fracSincNodes2 H₂ β δ h : ℝ) - 3)) := by
  linarith [exp_neg_div_step_le_fracSincNodes1 hH₁ hH₂ hβ hδ hh,
    exp_neg_div_step_le_fracSincNodes2 hH₁ hH₂ hβ hδ hh]

private lemma isFilteredIndepPreBrownian_nullAugment {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) :
    @IsFilteredIndepPreBrownian ι (NullMeasurableSpace Ω P) inferInstance (ℱ.nullAugment P)
      (fun i t (ω : NullMeasurableSpace Ω P) ↦ W i t ω) P.completion := by
  have := hW.isProbabilityMeasure
  have hPc : IsProbabilityMeasure P.completion := ⟨by change P univ = 1; exact measure_univ⟩
  refine ⟨hPc, fun i ↦ (hW.coord_isFilteredPreBrownianReal i).nullAugment.toIsPreBrownianReal,
    fun i ↦ (hW.coord_isFilteredPreBrownianReal i).nullAugment.adapted, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · rw [iIndepFun_iff]; intro S f' hf'
    exact (hW.2.2.2 hst).1.meas_biInter hf'
  · have hind : Indep (MeasurableSpace.comap (fun ω i ↦ W i t ω - W i s ω) inferInstance)
        (ℱ.nullAugment P s) P := by
      rw [Filtration.nullAugment_apply]
      exact ProbabilityTheory.Indep.eventuallyMeasurableSpace_right (hW.2.2.2 hst).2
    exact ProbabilityTheory.indep_completion_iff.mpr hind

private lemma norm_euclidean_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]

private lemma norm_matrix_fin1 (M : Matrix (Fin 1) (Fin 1) ℝ) : ‖M‖ = |M 0 0| := by
  rw [Matrix.frobenius_norm_def, Fin.sum_univ_one, Fin.sum_univ_one, Real.norm_eq_abs,
    ← Real.rpow_mul (abs_nonneg _)]
  norm_num

/-! ### Theorem 5.7 and Node-Count Remark: Pointwise and `L^p(Ω; L^q(0, T))` convergence (`β =
0`) -/

/-- **Theorem 5.7** (Section 5.2): exponential `h`-rate strong error bound in
`C^0([0, T]; L^p(Ω))` and `L^p(Ω; L^q(0, T))` (`q ∈ [1, p]`) for calibrated fractional sinc
approximations with `β = 0`, with `C > 0` independent of `h ∈ (0, h₀]` and `q ∈ [1, p]`. -/
theorem c0_and_lpLq_error_fracSinc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {H₁ H₂ h₀ δ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2))
    (hh₀ : 0 < h₀) (hδ : δ ∈ Ioo 0 (π ^ 2)) {p : ℝ} (hp : 1 / fracAlpha H₁ H₂ < p)
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsContinuousConvSVE hW X₀ b σ (hurstFracKernel H₁) (hurstFracKernel H₂) X)
    {XHat : Ioc 0 h₀ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : ∀ h : Ioc 0 h₀, IsContinuousConvSVE hW X₀ b σ
      (fracSincKernel1 H₁ δ h.1 0) (fracSincKernel2 H₂ δ h.1 0) (XHat h)) :
    ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc 1 p, ∀ h : Ioc 0 h₀,
      eC0LpNorm P (fun t ω ↦ X t ω - XHat h t ω) p T < ⊤ ∧
      eLpLqNorm P (fun t ω ↦ X t ω - XHat h t ω) p q T < ⊤ ∧
      c0LpNorm P (fun t ω ↦ X t ω - XHat h t ω) p T +
        lpLqNorm P (fun t ω ↦ X t ω - XHat h t ω) p q T ≤
        C * Real.exp (-(π ^ 2 - δ) / h.1) := by
  have := hW.isProbabilityMeasure
  have hp2 : 2 ≤ p := two_le_of_inv_fracAlpha_lt hH₁ hH₂ hp
  have hβ0 : (0 : ℝ) ∈ Ico 0 (fracAlpha H₁ H₂) := ⟨le_rfl, fracAlpha_pos hH₁ hH₂⟩
  have hk := hasConvKernelBounds_hurstFracKernel hH₁ hH₂ hh₀
  have hkHat := hasUnifConvKernelApprox_fracSincKernel_step (δ := δ) 0 hH₁ hH₂ hh₀
  have hK := hasNonConvKernelBounds_convVolterraKernel hk
  have hKHat := hasUnifNonConvKernelApprox_convVolterraKernel hkHat
  intro T hT
  have hc0_X := (isContinuousConvSVE_iff.mp hX).2.2.eC0LpNorm_lt_top hW hWc hp2 hX₀_lp hLip hK.1 hT
  obtain ⟨C₁, hC₁, hc0_bd⟩ := c0LpNorm_sub_conv_le hW hWc hp2 hX₀_lp hLip hk hX hkHat hXHat T hT
  obtain ⟨C₂, hC₂, hlq_bd⟩ := lpLqNorm_sub_conv_le hW hWc hp2 hX₀_lp hLip hk hX hkHat hXHat T hT
  let c₁ := sincErrorConstII T (1 / 2 - H₁) h₀ 1 0 δ
  let c₂ := sincErrorConstII T (1 / 2 - H₂) h₀ 2 0 δ
  let K_err := 3 * c₁ + 3 * c₂
  have hc₁_pos : 0 < c₁ := sincErrorConstII_pos hT ⟨by linarith [hH₁.2], by linarith [hH₁.1]⟩ hh₀
    ⟨le_rfl, one_lt_inv_iff₀.mpr ⟨by linarith [hH₁.2], by linarith [hH₁.1]⟩⟩
    ⟨le_rfl, by linarith [hH₁.1]⟩ hδ
  have hc₂_pos : 0 < c₂ := sincErrorConstII_pos hT ⟨by linarith [hH₂.2], by linarith [hH₂.1]⟩ hh₀
    ⟨by norm_num, (lt_inv_comm₀ two_pos (by linarith [hH₂.2])).mpr (by linarith [hH₂.1])⟩
    ⟨le_rfl, by linarith [hH₂.1]⟩ hδ
  have hK_err : 0 < K_err := by dsimp [K_err]; positivity
  refine ⟨(C₁ + C₂ * max 1 T) * K_err, by positivity, fun q hq h ↦ ?_⟩
  have hk1_u {u : ℝ} (hu : u ∈ Icc 0 T) :=
    fracSincKernel1_error_L1_step_le hT hH₁ hH₂ hβ0 hδ h.2 hu
  have hk2_u {u : ℝ} (hu : u ∈ Icc 0 T) :=
    fracSincKernel2_error_L2_step_le hT hH₁ hH₂ hβ0 hδ h.2 hu
  have h1_bd {u : ℝ} (hu : u ∈ Icc 0 T) :
      (eLpNorm (hurstFracKernel H₁ - fracSincKernel1 H₁ δ h.1 0) 1
        (volume.restrict (Ioo 0 u))).toReal ≤ 3 * c₁ * Real.exp (-(π ^ 2 - δ) / h.1) := by
    have hs := (hk1_u hu).2; rw [Real.rpow_zero, mul_one] at hs; exact hs
  have h2_bd {u : ℝ} (hu : u ∈ Icc 0 T) :
      (eLpNorm (hurstFracKernel H₂ - fracSincKernel2 H₂ δ h.1 0) 2
        (volume.restrict (Ioo 0 u))).toReal ≤ 3 * c₂ * Real.exp (-(π ^ 2 - δ) / h.1) := by
    have hs := (hk2_u hu).2; rw [Real.rpow_zero, mul_one] at hs; exact hs
  have hc0_Xh := (isContinuousConvSVE_iff.mp (hXHat h)).2.2.eC0LpNorm_lt_top hW hWc hp2
    hX₀_lp hLip (hKHat.hasNonConvKernelBounds h).1 hT
  have hM_nn : 0 ≤ C₁ * K_err * Real.exp (-(π ^ 2 - δ) / h.1) := by positivity
  obtain ⟨he0, hc0⟩ := eC0LpNorm_le_and_c0LpNorm_le (X := fun t ω ↦ X t ω - XHat h t ω) hM_nn
    fun t ht ↦ by
      have htT : (t : ℝ) ≤ T := (NNReal.coe_le_coe.2 ht).trans_eq (Real.coe_toNNReal T hT.le)
      have hmX := memLp_iff.mpr ((eLpNorm_le_eC0LpNorm ht).trans_lt hc0_X)
      have hmXh := memLp_iff.mpr ((eLpNorm_le_eC0LpNorm ht).trans_lt hc0_Xh)
      refine ⟨hmX.sub hmXh, ?_⟩
      have hpt := hc0_bd h (t : ℝ) ⟨t.coe_nonneg, htT⟩
      rw [Real.toNNReal_coe] at hpt
      have hsum : (eLpNorm (hurstFracKernel H₁ - fracSincKernel1 H₁ δ h.1 0) 1
            (volume.restrict (Ioo 0 (t : ℝ)))).toReal +
          (eLpNorm (hurstFracKernel H₂ - fracSincKernel2 H₂ δ h.1 0) 2
            (volume.restrict (Ioo 0 (t : ℝ)))).toReal ≤
          K_err * Real.exp (-(π ^ 2 - δ) / h.1) := by
        dsimp [K_err]; linarith [h1_bd ⟨t.coe_nonneg, htT⟩, h2_bd ⟨t.coe_nonneg, htT⟩]
      exact hpt.trans ((mul_le_mul_of_nonneg_left hsum hC₁.le).trans_eq (by ring))
  obtain ⟨helq, hlq⟩ := hlq_bd q hq h
  have h1_fin : eLpNorm (hurstFracKernel H₁ - fracSincKernel1 H₁ δ h.1 0) 1
      (volume.restrict (Ioo 0 T)) < ⊤ :=
    (hk1_u (right_mem_Icc.mpr hT.le)).1.eLpNorm_lt_top
  have h2_fin : eLpNorm (hurstFracKernel H₂ - fracSincKernel2 H₂ δ h.1 0) 2
      (volume.restrict (Ioo 0 T)) < ⊤ :=
    (hk2_u (right_mem_Icc.mpr hT.le)).1.eLpNorm_lt_top
  have hint1 := integral_rpow_eLpNorm_Ioo_le (M := 3 * c₁ * Real.exp (-(π ^ 2 - δ) / h.1))
    hT hq.1 (by positivity) h1_fin (fun _ hu ↦ h1_bd hu)
  have hint2 := integral_rpow_eLpNorm_Ioo_le (M := 3 * c₂ * Real.exp (-(π ^ 2 - δ) / h.1))
    hT hq.1 (by positivity) h2_fin (fun _ hu ↦ h2_bd hu)
  have hlq_le : lpLqNorm P (fun t ω ↦ X t ω - XHat h t ω) p q T ≤
      C₂ * max 1 T * K_err * Real.exp (-(π ^ 2 - δ) / h.1) := by
    refine hlq.trans ((mul_le_mul_of_nonneg_left (add_le_add hint1 hint2) hC₂.le).trans_eq ?_)
    dsimp [K_err]; ring
  exact ⟨he0.trans_lt ENNReal.ofReal_lt_top, helq, (add_le_add hc0 hlq_le).trans_eq (by ring)⟩

/-- **Node-count remark following Theorem 5.7** (Section 5.2): node-count convergence rate for
`c0_and_lpLq_error_fracSinc` in terms of `N₁ = fracSincNodes1 H₁ 0 δ h.1` and
`N₂ = fracSincNodes2 H₂ 0 δ h.1`. -/
theorem c0_and_lpLq_error_fracSinc_nodes {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {H₁ H₂ h₀ δ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2))
    (hh₀ : 0 < h₀) (hδ : δ ∈ Ioo 0 (π ^ 2)) {p : ℝ} (hp : 1 / fracAlpha H₁ H₂ < p)
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsContinuousConvSVE hW X₀ b σ (hurstFracKernel H₁) (hurstFracKernel H₂) X)
    {XHat : Ioc 0 h₀ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : ∀ h : Ioc 0 h₀, IsContinuousConvSVE hW X₀ b σ
      (fracSincKernel1 H₁ δ h.1 0) (fracSincKernel2 H₂ δ h.1 0) (XHat h)) :
    ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc 1 p, ∀ h : Ioc 0 h₀,
      eC0LpNorm P (fun t ω ↦ X t ω - XHat h t ω) p T < ⊤ ∧
      eLpLqNorm P (fun t ω ↦ X t ω - XHat h t ω) p q T < ⊤ ∧
      c0LpNorm P (fun t ω ↦ X t ω - XHat h t ω) p T +
        lpLqNorm P (fun t ω ↦ X t ω - XHat h t ω) p q T ≤
        C * (Real.exp (-sincRateFactor H₁ 0 1 δ *
            Real.sqrt ((fracSincNodes1 H₁ 0 δ h.1 : ℝ) - 3)) +
          Real.exp (-sincRateFactor H₂ 0 2 δ *
            Real.sqrt ((fracSincNodes2 H₂ 0 δ h.1 : ℝ) - 3))) := by
  have hβ0 : (0 : ℝ) ∈ Ico 0 (fracAlpha H₁ H₂) := ⟨le_rfl, fracAlpha_pos hH₁ hH₂⟩
  intro T hT
  obtain ⟨C, hC, hbd⟩ :=
    c0_and_lpLq_error_fracSinc hW hWc hH₁ hH₂ hh₀ hδ hp hX₀_lp hLip hX hXHat T hT
  refine ⟨C / 2, half_pos hC, fun q hq h ↦ ?_⟩
  obtain ⟨he0, helq, hle⟩ := hbd q hq h
  have hnodes := exp_neg_div_le_half_sum_nodes hH₁ hH₂ hβ0 hδ.2 h.2.1
  exact ⟨he0, helq, hle.trans ((mul_le_mul_of_nonneg_left hnodes (half_pos hC).le).trans_eq'
    (by ring))⟩

/-! ### Theorem 5.11 and Node-Count Remark: Strong convergence in Hölder norms (`β_star ∈ (0,
α)`) -/

/-- **Theorem 5.11** (Section 5.3): exponential `h`-rate strong convergence in
`C^{β_star}([0, T]; L^p(Ω))` and Kolmogorov–Chentsov `L^p(Ω; C^ν([0, T]))` (`ν ∈ (0, β_star - 1/p)`)
for calibrated fractional sinc approximations with `β_star ∈ (0, α)`. -/
theorem holder_error_fracSinc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {H₁ H₂ h₀ δ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2))
    (hh₀ : 0 < h₀) (hδ : δ ∈ Ioo 0 (π ^ 2)) {p : ℝ} (hp : 1 / fracAlpha H₁ H₂ < p)
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsContinuousConvSVE hW X₀ b σ (hurstFracKernel H₁) (hurstFracKernel H₂) X)
    {β_star : ℝ} (hβ : β_star ∈ Ioo 0 (fracAlpha H₁ H₂))
    {XHat : Ioc 0 h₀ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : ∀ h : Ioc 0 h₀, IsContinuousConvSVE hW X₀ b σ
      (fracSincKernel1 H₁ δ h.1 β_star) (fracSincKernel2 H₂ δ h.1 β_star) (XHat h)) :
    ∀ T : ℝ, 0 < T →
      (∃ C : ℝ, 0 < C ∧ ∀ h : Ioc 0 h₀,
        eHolderLpNorm P (fun t ω ↦ X t ω - XHat h t ω) p β_star T < ⊤ ∧
        holderLpNorm P (fun t ω ↦ X t ω - XHat h t ω) p β_star T ≤
          C * Real.exp (-(π ^ 2 - δ) / h.1)) ∧
      (∀ ν ∈ Ioo 0 (β_star - 1 / p), ∃ C_ν : ℝ, 0 < C_ν ∧ ∀ h : Ioc 0 h₀,
        (∀ᵐ ω ∂P, MemHolder ν.toNNReal
          (fun t : Icc (0 : ℝ≥0) T.toNNReal ↦ X t.1 ω - XHat h t.1 ω)) ∧
        eLpHolderNorm P (fun t ω ↦ X t ω - XHat h t ω) p ν T < ⊤ ∧
        lpHolderNorm P (fun t ω ↦ X t ω - XHat h t ω) p ν T ≤
          C_ν * Real.exp (-(π ^ 2 - δ) / h.1)) := by
  have hp2 : 2 ≤ p := two_le_of_inv_fracAlpha_lt hH₁ hH₂ hp
  have hmin : min (fracAlpha H₁ H₂) β_star = β_star := min_eq_right hβ.2.le
  intro T hT
  have hcT_pos := fracSincHolderConst_pos hT hH₁ hH₂ hh₀ hδ hβ
  obtain ⟨⟨C₁, hC₁, hpart1⟩, hpart2⟩ := holderLpNorm_sub_conv_le hW hWc hp2 hX₀_lp hLip
    (hasConvKernelHolderApprox_fracSincKernel hH₁ hH₂ hh₀ hδ hβ) hX hXHat T hT
  rw [hmin] at hpart1 hpart2
  refine ⟨⟨C₁ * (3 * fracSincHolderConst H₁ H₂ h₀ β_star δ T), by positivity, fun h ↦ ?_⟩,
    fun ν hν ↦ ?_⟩
  · obtain ⟨he, hle⟩ := hpart1 h
    exact ⟨he, hle.trans_eq (by ring)⟩
  · obtain ⟨C₂, hC₂, hν_bd⟩ := hpart2 ν hν
    refine ⟨C₂ * (3 * fracSincHolderConst H₁ H₂ h₀ β_star δ T), by positivity, fun h ↦ ?_⟩
    obtain ⟨hmh, he, hle⟩ := hν_bd h
    exact ⟨hmh, he, hle.trans_eq (by ring)⟩

/-- **Node-count remark following Theorem 5.11** (Section 5.3): node-count convergence rates for
`holder_error_fracSinc` in `C^{β_star}([0, T]; L^p(Ω))` and `L^p(Ω; C^ν([0, T]))` in terms of
`N₁ = fracSincNodes1 H₁ β_star δ h.1` and `N₂ = fracSincNodes2 H₂ β_star δ h.1`. -/
theorem holder_error_fracSinc_nodes {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {H₁ H₂ h₀ δ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2))
    (hh₀ : 0 < h₀) (hδ : δ ∈ Ioo 0 (π ^ 2)) {p : ℝ} (hp : 1 / fracAlpha H₁ H₂ < p)
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hX : IsContinuousConvSVE hW X₀ b σ (hurstFracKernel H₁) (hurstFracKernel H₂) X)
    {β_star : ℝ} (hβ : β_star ∈ Ioo 0 (fracAlpha H₁ H₂))
    {XHat : Ioc 0 h₀ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    (hXHat : ∀ h : Ioc 0 h₀, IsContinuousConvSVE hW X₀ b σ
      (fracSincKernel1 H₁ δ h.1 β_star) (fracSincKernel2 H₂ δ h.1 β_star) (XHat h)) :
    ∀ T : ℝ, 0 < T →
      (∃ C : ℝ, 0 < C ∧ ∀ h : Ioc 0 h₀,
        eHolderLpNorm P (fun t ω ↦ X t ω - XHat h t ω) p β_star T < ⊤ ∧
        holderLpNorm P (fun t ω ↦ X t ω - XHat h t ω) p β_star T ≤
          C * (Real.exp (-sincRateFactor H₁ β_star 1 δ *
              Real.sqrt ((fracSincNodes1 H₁ β_star δ h.1 : ℝ) - 3)) +
            Real.exp (-sincRateFactor H₂ β_star 2 δ *
              Real.sqrt ((fracSincNodes2 H₂ β_star δ h.1 : ℝ) - 3)))) ∧
      (∀ ν ∈ Ioo 0 (β_star - 1 / p), ∃ C_ν : ℝ, 0 < C_ν ∧ ∀ h : Ioc 0 h₀,
        (∀ᵐ ω ∂P, MemHolder ν.toNNReal
          (fun t : Icc (0 : ℝ≥0) T.toNNReal ↦ X t.1 ω - XHat h t.1 ω)) ∧
        eLpHolderNorm P (fun t ω ↦ X t ω - XHat h t ω) p ν T < ⊤ ∧
        lpHolderNorm P (fun t ω ↦ X t ω - XHat h t ω) p ν T ≤
          C_ν * (Real.exp (-sincRateFactor H₁ β_star 1 δ *
              Real.sqrt ((fracSincNodes1 H₁ β_star δ h.1 : ℝ) - 3)) +
            Real.exp (-sincRateFactor H₂ β_star 2 δ *
              Real.sqrt ((fracSincNodes2 H₂ β_star δ h.1 : ℝ) - 3)))) := by
  have hβ_Ico : β_star ∈ Ico 0 (fracAlpha H₁ H₂) := ⟨hβ.1.le, hβ.2⟩
  intro T hT
  obtain ⟨⟨C₁, hC₁, hpart1⟩, hpart2⟩ :=
    holder_error_fracSinc hW hWc hH₁ hH₂ hh₀ hδ hp hX₀_lp hLip hX hβ hXHat T hT
  refine ⟨⟨C₁ / 2, half_pos hC₁, fun h ↦ ?_⟩, fun ν hν ↦ ?_⟩
  · obtain ⟨he, hle⟩ := hpart1 h
    have hnodes := exp_neg_div_le_half_sum_nodes hH₁ hH₂ hβ_Ico hδ.2 h.2.1
    exact ⟨he, hle.trans ((mul_le_mul_of_nonneg_left hnodes (half_pos hC₁).le).trans_eq'
      (by ring))⟩
  · obtain ⟨C₂, hC₂, hν_bd⟩ := hpart2 ν hν
    refine ⟨C₂ / 2, half_pos hC₂, fun h ↦ ?_⟩
    obtain ⟨hmh, he, hle⟩ := hν_bd h
    have hnodes := exp_neg_div_le_half_sum_nodes hH₁ hH₂ hβ_Ico hδ.2 h.2.1
    exact ⟨hmh, he, hle.trans ((mul_le_mul_of_nonneg_left hnodes (half_pos hC₂).le).trans_eq'
      (by ring))⟩

/-! ### End-to-End Markovian OU Approximation and Convergence Theorem -/

/-- End-to-end well-posedness, finite-dimensional Ornstein–Uhlenbeck auxiliary SDE representation,
and strong convergence for calibrated fractional sinc approximations: constructs the unique
continuous fractional SVE `X`, the approximating family `(XHat h)_{h ∈ (0, h₀]}`, the unique
coupled OU SDE `(Y, Z)` on `[0, T]` reconstructing `XHat h = X₀ + Y w₁ + Z w₂`, and both the
`β_star = 0` (`C^0(L^p)` + `L^p(L^q)`) and `β_star > 0` (`C^{β_star}(L^p)` + `L^p(C^ν)`) error
bounds. -/
theorem exists_unique_markovian_fracSinc_approximation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hWc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s)
    {H₁ H₂ h₀ δ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2))
    (hh₀ : 0 < h₀) (hδ : δ ∈ Ioo 0 (π ^ 2)) {p : ℝ} (hp : 1 / fracAlpha H₁ H₂ < p)
    {X₀ : Ω → EuclideanSpace ℝ (Fin m)} (hX₀_lp : MemLp X₀ (ENNReal.ofReal p) P)
    (hX₀_m : Measurable[ℱ 0] X₀) {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {σ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin d) ℝ} {L : ℝ}
    (hLip : HasLipschitzSVECoeffs b σ L) {β_star : ℝ} (hβ : β_star ∈ Ico 0 (fracAlpha H₁ H₂)) :
    ∃ (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m))
      (XHat : Ioc 0 h₀ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)),
      IsContinuousConvSVE hW X₀ b σ (hurstFracKernel H₁) (hurstFracKernel H₂) X ∧
      (∀ X', IsContinuousConvSVE hW X₀ b σ (hurstFracKernel H₁) (hurstFracKernel H₂) X' →
        X' ≡ᵐ[P] X) ∧
      (∀ h : Ioc 0 h₀,
        IsContinuousConvSVE hW X₀ b σ (fracSincKernel1 H₁ δ h.1 β_star)
          (fracSincKernel2 H₂ δ h.1 β_star) (XHat h) ∧
        ∀ X', IsContinuousConvSVE hW X₀ b σ (fracSincKernel1 H₁ δ h.1 β_star)
          (fracSincKernel2 H₂ δ h.1 β_star) X' → X' ≡ᵐ[P] XHat h) ∧
      (∀ (h : Ioc 0 h₀) (T : ℝ≥0),
        ∃ (Y : ℝ≥0 → Ω → Matrix (Fin m) (Fin (fracSincNodes1 H₁ β_star δ h.1)) ℝ)
          (Z : ℝ≥0 → Ω → Matrix (Fin m) (Fin (fracSincNodes2 H₂ β_star δ h.1)) ℝ),
          Y 0 = 0 ∧ Z 0 = 0 ∧
          IsMarkovianAuxSDE hW X₀ b σ (fracSincWeights1 H₁ β_star δ h.1)
            (fracSincRates1 H₁ β_star δ h.1) (fracSincWeights2 H₂ β_star δ h.1)
            (fracSincRates2 H₂ β_star δ h.1) T Y Z ∧
          (∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) T,
            XHat h t ω = markovReconstruct X₀ (fracSincWeights1 H₁ β_star δ h.1)
              (fracSincWeights2 H₂ β_star δ h.1) Y Z t ω) ∧
          ∀ Y' Z', IsMarkovianAuxSDE hW X₀ b σ (fracSincWeights1 H₁ β_star δ h.1)
            (fracSincRates1 H₁ β_star δ h.1) (fracSincWeights2 H₂ β_star δ h.1)
            (fracSincRates2 H₂ β_star δ h.1) T Y' Z' →
            ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) T, Y' t ω = Y t ω ∧ Z' t ω = Z t ω) ∧
      (β_star = 0 → ∀ T : ℝ, 0 < T → ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc 1 p, ∀ h : Ioc 0 h₀,
        eC0LpNorm P (fun t ω ↦ X t ω - XHat h t ω) p T < ⊤ ∧
        eLpLqNorm P (fun t ω ↦ X t ω - XHat h t ω) p q T < ⊤ ∧
        c0LpNorm P (fun t ω ↦ X t ω - XHat h t ω) p T +
          lpLqNorm P (fun t ω ↦ X t ω - XHat h t ω) p q T ≤
          C * Real.exp (-(π ^ 2 - δ) / h.1)) ∧
      (0 < β_star → ∀ T : ℝ, 0 < T →
        (∃ C : ℝ, 0 < C ∧ ∀ h : Ioc 0 h₀,
          eHolderLpNorm P (fun t ω ↦ X t ω - XHat h t ω) p β_star T < ⊤ ∧
          holderLpNorm P (fun t ω ↦ X t ω - XHat h t ω) p β_star T ≤
            C * Real.exp (-(π ^ 2 - δ) / h.1)) ∧
        (∀ ν ∈ Ioo 0 (β_star - 1 / p), ∃ C_ν : ℝ, 0 < C_ν ∧ ∀ h : Ioc 0 h₀,
          (∀ᵐ ω ∂P, MemHolder ν.toNNReal
            (fun t : Icc (0 : ℝ≥0) T.toNNReal ↦ X t.1 ω - XHat h t.1 ω)) ∧
          eLpHolderNorm P (fun t ω ↦ X t ω - XHat h t ω) p ν T < ⊤ ∧
          lpHolderNorm P (fun t ω ↦ X t ω - XHat h t ω) p ν T ≤
            C_ν * Real.exp (-(π ^ 2 - δ) / h.1))) := by
  have hp2 : 2 ≤ p := two_le_of_inv_fracAlpha_lt hH₁ hH₂ hp
  have hα_pos := fracAlpha_pos hH₁ hH₂
  have hp0 : 0 < p := zero_lt_two.trans_le hp2
  have hα_gt : ∀ T : ℝ, 0 < T → 1 / p < fracAlpha H₁ H₂ := fun _ _ ↦ by
    rw [div_lt_iff₀ hp0]; rw [div_lt_iff₀ hα_pos] at hp; linarith
  have hk := hasConvKernelBounds_hurstFracKernel hH₁ hH₂ hh₀
  have hK := hasNonConvKernelBounds_convVolterraKernel hk
  obtain ⟨X, hX_sve, hX_uniq, _⟩ :=
    exists_unique_isContinuousSVE_holder hW hWc hnull hp2 hX₀_lp hX₀_m hLip hK hα_gt
  have hX_conv : IsContinuousConvSVE hW X₀ b σ (hurstFracKernel H₁) (hurstFracKernel H₂) X :=
    isContinuousConvSVE_iff.mpr ⟨hk.1, hk.2.1, hX_sve⟩
  have hkHat := hasUnifConvKernelApprox_fracSincKernel_step (δ := δ) β_star hH₁ hH₂ hh₀
  have hKHat := hasUnifNonConvKernelApprox_convVolterraKernel hkHat
  obtain ⟨_, _, hWith⟩ := hkHat
  choose XHat hXHat_all using fun h : Ioc 0 h₀ ↦
    exists_unique_isContinuousSVE_holder hW hWc hnull hp2 hX₀_lp hX₀_m hLip
      (hKHat.hasNonConvKernelBounds h) hα_gt
  have hXHat_conv : ∀ h : Ioc 0 h₀, IsContinuousConvSVE hW X₀ b σ
      (fracSincKernel1 H₁ δ h.1 β_star) (fracSincKernel2 H₂ δ h.1 β_star) (XHat h) :=
    fun h ↦ isContinuousConvSVE_iff.mpr ⟨(hWith.2.1 h).1, (hWith.2.1 h).2.1, (hXHat_all h).1⟩
  refine ⟨X, XHat, hX_conv, fun X' hX' ↦ hX_uniq X' (isContinuousConvSVE_iff.mp hX').2.2,
    fun h ↦ ⟨hXHat_conv h, fun X' hX' ↦ (hXHat_all h).2.1 X' (isContinuousConvSVE_iff.mp hX').2.2⟩,
    fun h T ↦ ?_, fun hβ0 ↦ ?_, fun hβ_pos ↦ ?_⟩
  · have hconv_mk : IsContinuousConvSVE hW X₀ b σ
        (markovApproxKernel (fracSincWeights1 H₁ β_star δ h.1) (fracSincRates1 H₁ β_star δ h.1))
        (markovApproxKernel (fracSincWeights2 H₂ β_star δ h.1) (fracSincRates2 H₂ β_star δ h.1))
        (XHat h) := by
      convert hXHat_conv h using 2
      · exact funext fun t ↦ (fracSincKernel1_eq_markovApproxKernel H₁ β_star δ h.1 t).symm
      · exact funext fun t ↦ (fracSincKernel2_eq_markovApproxKernel H₂ β_star δ h.1 t).symm
    exact exists_unique_markovianAuxSDE_and_reconstruct hW hWc hnull hLip _ _ _ _ T hconv_mk
  · subst hβ0
    exact c0_and_lpLq_error_fracSinc hW hWc hH₁ hH₂ hh₀ hδ hp hX₀_lp hLip hX_conv hXHat_conv
  · exact holder_error_fracSinc hW hWc hH₁ hH₂ hh₀ hδ hp hX₀_lp hLip hX_conv ⟨hβ_pos, hβ.2⟩
      hXHat_conv

/-! ### Genuine Nonlinear Domain Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness on canonical completed `Fin 1`-Wiener space for a rough-drift
(`H₁ = -1/4 < 0`, non-`L²` kernel) nonlinear SVE with `b(x) = sin(x₀)` and `σ(x) = cos(x₀)`:
instantiates all hypotheses simultaneously, constructs `X`, `XHat`, and the coupled Markovian
Ornstein–Uhlenbeck SDE `(Y, Z)`, and verifies both `β = 0` (`C^0(L^p)` + `L^p(L^q)`) and
`β_star = 3/16` (`C^{β_star}(L^p)` + `L^p(C^{1/32})`) exponential convergence bounds. -/
theorem fracSinc_markovian_nonvacuity :
    let Ω₀ := Fin 1 → ℕ → C(unitInterval, ℝ)
    let P₀ : Measure Ω₀ := piGluedWienerMeasure (Fin 1)
    let Ω := NullMeasurableSpace Ω₀ P₀
    let P : Measure Ω := P₀.completion
    let W : Fin 1 → ℝ≥0 → Ω → ℝ := fun j t ω ↦ piGluedWienerProcess (Fin 1) j t ω
    let X₀ : Ω → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sin (x 0))
    let σ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x ↦ Matrix.of (fun (_ _ : Fin 1) ↦ Real.cos (x 0))
    let H₁ : ℝ := -1 / 4
    let H₂ : ℝ := 1 / 4
    let h₀ : ℝ := 1 / 2
    let δ : ℝ := 1
    let p : ℝ := 8
    let β_star : ℝ := 3 / 16
    let ν : ℝ := 1 / 32
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (hW : IsFilteredIndepPreBrownian ℱ W P)
      (XHat₀ XHat : Ioc 0 h₀ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)),
      (∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) ∧
      (∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s) ∧
      MemLp X₀ (ENNReal.ofReal p) P ∧ Measurable[ℱ 0] X₀ ∧
      HasLipschitzSVECoeffs b σ 1 ∧
      b 0 ≠ b (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) ∧
      σ 0 ≠ σ (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) ∧
      H₁ ∈ Ioo (-1 / 2) (1 / 2) ∧ H₁ < 0 ∧ H₂ ∈ Ioo 0 (1 / 2) ∧ 0 < h₀ ∧
      δ ∈ Ioo 0 (π ^ 2) ∧ 1 / fracAlpha H₁ H₂ < p ∧
      β_star ∈ Ioo 0 (fracAlpha H₁ H₂) ∧ ν ∈ Ioo 0 (β_star - 1 / p) ∧
      IsContinuousConvSVE hW X₀ b σ (hurstFracKernel H₁) (hurstFracKernel H₂) X ∧
      (∀ h : Ioc 0 h₀,
        IsContinuousConvSVE hW X₀ b σ (fracSincKernel1 H₁ δ h.1 0)
          (fracSincKernel2 H₂ δ h.1 0) (XHat₀ h) ∧
        IsContinuousConvSVE hW X₀ b σ (fracSincKernel1 H₁ δ h.1 β_star)
          (fracSincKernel2 H₂ δ h.1 β_star) (XHat h) ∧
        ∃ (Y : ℝ≥0 → Ω → Matrix (Fin 1) (Fin (fracSincNodes1 H₁ β_star δ h.1)) ℝ)
          (Z : ℝ≥0 → Ω → Matrix (Fin 1) (Fin (fracSincNodes2 H₂ β_star δ h.1)) ℝ),
          IsMarkovianAuxSDE hW X₀ b σ (fracSincWeights1 H₁ β_star δ h.1)
            (fracSincRates1 H₁ β_star δ h.1) (fracSincWeights2 H₂ β_star δ h.1)
            (fracSincRates2 H₂ β_star δ h.1) 1 Y Z ∧
          ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) 1,
            XHat h t ω = markovReconstruct X₀ (fracSincWeights1 H₁ β_star δ h.1)
              (fracSincWeights2 H₂ β_star δ h.1) Y Z t ω) ∧
      (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ q ∈ Icc 1 p, ∀ h : Ioc 0 h₀,
        c0LpNorm P (fun t ω ↦ X t ω - XHat₀ h t ω) p 1 +
          lpLqNorm P (fun t ω ↦ X t ω - XHat₀ h t ω) p q 1 ≤
          C₀ * Real.exp (-(π ^ 2 - δ) / h.1)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ h : Ioc 0 h₀,
        holderLpNorm P (fun t ω ↦ X t ω - XHat h t ω) p β_star 1 ≤
          C * Real.exp (-(π ^ 2 - δ) / h.1)) ∧
      (∃ C_ν : ℝ, 0 < C_ν ∧ ∀ h : Ioc 0 h₀,
        (∀ᵐ ω ∂P, MemHolder ν.toNNReal
          (fun t : Icc (0 : ℝ≥0) (1 : ℝ).toNNReal ↦ X t.1 ω - XHat h t.1 ω)) ∧
        lpHolderNorm P (fun t ω ↦ X t ω - XHat h t ω) p ν 1 ≤
          C_ν * Real.exp (-(π ^ 2 - δ) / h.1)) := by
  dsimp only
  let Ω₀ := Fin 1 → ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := piGluedWienerMeasure (Fin 1)
  let W₀ : Fin 1 → ℝ≥0 → Ω₀ → ℝ := piGluedWienerProcess (Fin 1)
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) :=
    Filtration.natural (fun u (ω : Ω₀) (i : Fin 1) ↦ W₀ i u ω) fun u ↦
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hW₀ : IsFilteredIndepPreBrownian ℱ₀ W₀ P₀ :=
    isFilteredIndepPreBrownian_piGluedWienerProcess _
  let Ω := NullMeasurableSpace Ω₀ P₀
  let P : Measure Ω := P₀.completion
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) := ℱ₀.nullAugment P₀
  let W : Fin 1 → ℝ≥0 → Ω → ℝ := fun j t ω ↦ W₀ j t ω
  have hW : IsFilteredIndepPreBrownian ℱ W P := isFilteredIndepPreBrownian_nullAugment hW₀
  have := hW.isProbabilityMeasure
  have hWc : ∀ j : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) := fun j ↦ by
    change ∀ᵐ ω ∂P₀, Continuous (fun t ↦ W₀ j t ω)
    exact .of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)
  have hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s := fun s hs ↦ by
    change P₀ s = 0 at hs
    exact Filtration.measurableSet_nullAugment_of_null ℱ₀ P₀ 0 hs
  let X₀ : Ω → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.sin (x 0))
  let σ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun x ↦ Matrix.of (fun (_ _ : Fin 1) ↦ Real.cos (x 0))
  have hX₀_lp : MemLp X₀ (ENNReal.ofReal 8) P := memLp_const _
  have hX₀_m : Measurable[ℱ 0] X₀ := measurable_const
  have hLip : HasLipschitzSVECoeffs b σ 1 := by
    refine hasLipschitzSVECoeffs_iff.mpr ⟨zero_lt_one, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [norm_euclidean_fin1, norm_euclidean_fin1, one_mul]
      exact Real.abs_sin_sub_sin_le (x 0) (y 0)
    · rw [norm_matrix_fin1, norm_euclidean_fin1, one_mul]
      exact Real.abs_cos_sub_cos_le (x 0) (y 0)
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hb_ne : b 0 ≠ b (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) := by
    intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    simp [b] at h0
    linarith
  have hσ_ne : σ 0 ≠ σ (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) := by
    intro heq
    have h0 := congrFun (congrFun heq 0) 0
    simp [σ] at h0
    nlinarith [Real.sin_sq_add_cos_sq 1]
  have hH₁ : (-1 / 4 : ℝ) ∈ Ioo (-1 / 2) (1 / 2) := by norm_num
  have hH₁_neg : (-1 / 4 : ℝ) < 0 := by norm_num
  have hH₂ : (1 / 4 : ℝ) ∈ Ioo 0 (1 / 2) := by norm_num
  have hh₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ : (1 : ℝ) ∈ Ioo 0 (π ^ 2) := ⟨zero_lt_one, by nlinarith [Real.two_le_pi]⟩
  have hα_val : fracAlpha (-1 / 4) (1 / 4) = 1 / 4 := by rw [fracAlpha_def]; norm_num
  have hp : 1 / fracAlpha (-1 / 4) (1 / 4) < 8 := by rw [hα_val]; norm_num
  have hβ : (3 / 16 : ℝ) ∈ Ioo 0 (fracAlpha (-1 / 4) (1 / 4)) := by rw [hα_val]; norm_num
  have hν : (1 / 32 : ℝ) ∈ Ioo 0 (3 / 16 - 1 / 8) := by norm_num
  obtain ⟨X, XHat, hX_conv, _, hXHat_conv, hOU, _, hbd_hold⟩ :=
    exists_unique_markovian_fracSinc_approximation hW hWc hnull hH₁ hH₂ hh₀ hδ hp hX₀_lp hX₀_m
      hLip ⟨hβ.1.le, hβ.2⟩
  have hkHat₀ := hasUnifConvKernelApprox_fracSincKernel_step (δ := 1) 0 hH₁ hH₂ hh₀
  have hKHat₀ := hasUnifNonConvKernelApprox_convVolterraKernel hkHat₀
  obtain ⟨_, _, hWith₀⟩ := hkHat₀
  have hα_gt : ∀ T : ℝ, 0 < T → 1 / (8 : ℝ) < fracAlpha (-1 / 4) (1 / 4) := fun _ _ ↦ by
    rw [hα_val]; norm_num
  choose XHat₀ hXHat₀_all using fun h : Ioc 0 (1 / 2 : ℝ) ↦
    exists_unique_isContinuousSVE_holder hW hWc hnull (by norm_num) hX₀_lp hX₀_m hLip
      (hKHat₀.hasNonConvKernelBounds h) hα_gt
  have hXHat₀_conv : ∀ h : Ioc 0 (1 / 2 : ℝ), IsContinuousConvSVE hW X₀ b σ
      (fracSincKernel1 (-1 / 4) 1 h.1 0) (fracSincKernel2 (1 / 4) 1 h.1 0) (XHat₀ h) :=
    fun h ↦ isContinuousConvSVE_iff.mpr ⟨(hWith₀.2.1 h).1, (hWith₀.2.1 h).2.1, (hXHat₀_all h).1⟩
  obtain ⟨C₀, hC₀, hbd₀_1⟩ := c0_and_lpLq_error_fracSinc hW hWc hH₁ hH₂ hh₀ hδ hp hX₀_lp hLip
    hX_conv hXHat₀_conv 1 zero_lt_one
  obtain ⟨⟨C, hC, hbd_h1⟩, hbd_nu⟩ := hbd_hold hβ.1 1 zero_lt_one
  obtain ⟨C_ν, hC_ν, hbd_nu1⟩ := hbd_nu (1 / 32) hν
  refine ⟨ℱ, hW, XHat₀, XHat, X, hWc, hnull, hX₀_lp, hX₀_m, hLip, hb_ne, hσ_ne,
    hH₁, hH₁_neg, hH₂, hh₀, hδ, hp, hβ, hν, hX_conv, fun h ↦ ?_,
    ⟨C₀, hC₀, fun q hq h ↦ (hbd₀_1 q hq h).2.2⟩, ⟨C, hC, fun h ↦ (hbd_h1 h).2⟩,
    ⟨C_ν, hC_ν, fun h ↦ ⟨(hbd_nu1 h).1, (hbd_nu1 h).2.2⟩⟩⟩
  obtain ⟨Y, Z, _, _, hSDE, hrec, _⟩ := hOU h 1
  exact ⟨hXHat₀_conv h, (hXHat_conv h).1, Y, Z, hSDE, hrec⟩

/-- Joint non-vacuity witness on canonical completed `Fin 1`-Wiener space for the 1D sinc
Riemann–Liouville fractional Brownian motion (`X₀ = 0, b = 0, σ = 1, H = 1/4, δ = 1, h = 1/4,
β = 1/8`), combining `IsContinuousConvSVE`, Markovian Ornstein–Uhlenbeck reconstruction
`IsMarkovianAuxSDE`, and the exact closed-form double-sum covariance `sincRlfBmClosedCov`
(`\label{eq:sinc_cov_optim}`). -/
theorem sincRlfBm_markovian_covariance_witness :
    let Ω₀ := Fin 1 → ℕ → C(unitInterval, ℝ)
    let P₀ : Measure Ω₀ := piGluedWienerMeasure (Fin 1)
    let Ω := NullMeasurableSpace Ω₀ P₀
    let P : Measure Ω := P₀.completion
    let W : Fin 1 → ℝ≥0 → Ω → ℝ := fun j t ω ↦ piGluedWienerProcess (Fin 1) j t ω
    let σ_id : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (hW : IsFilteredIndepPreBrownian ℱ W P)
      (XHat : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (Y : ℝ≥0 → Ω → Matrix (Fin 1) (Fin 0) ℝ)
      (Z : ℝ≥0 → Ω → Matrix (Fin 1) (Fin (fracSincNodes2 (1 / 4) (1 / 8) 1 (1 / 4))) ℝ),
      IsContinuousConvSVE hW 0 0 σ_id 0 (fracSincKernel2 (1 / 4) 1 (1 / 4) (1 / 8)) XHat ∧
      IsMarkovianAuxSDE hW 0 0 σ_id Fin.elim0 Fin.elim0
        (fracSincWeights2 (1 / 4) (1 / 8) 1 (1 / 4))
        (fracSincRates2 (1 / 4) (1 / 8) 1 (1 / 4)) 1 Y Z ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) 1,
        XHat t ω = markovReconstruct 0 Fin.elim0
          (fracSincWeights2 (1 / 4) (1 / 8) 1 (1 / 4)) Y Z t ω) ∧
      ∀ s t : ℝ≥0, s ≤ t →
        covariance (fun ω ↦ XHat t ω 0) (fun ω ↦ XHat s ω 0) P =
          sincRlfBmClosedCov (1 / 4) 1 (1 / 4) (1 / 8) (t : ℝ) (s : ℝ) := by
  dsimp only
  let Ω₀ := Fin 1 → ℕ → C(unitInterval, ℝ)
  let P₀ : Measure Ω₀ := piGluedWienerMeasure (Fin 1)
  let W₀ : Fin 1 → ℝ≥0 → Ω₀ → ℝ := piGluedWienerProcess (Fin 1)
  let ℱ₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) :=
    Filtration.natural (fun u (ω : Ω₀) (i : Fin 1) ↦ W₀ i u ω) fun u ↦
      (Measurable.of_eval fun i ↦
        (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hW₀ : IsFilteredIndepPreBrownian ℱ₀ W₀ P₀ :=
    isFilteredIndepPreBrownian_piGluedWienerProcess _
  let Ω := NullMeasurableSpace Ω₀ P₀
  let P : Measure Ω := P₀.completion
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) := ℱ₀.nullAugment P₀
  let W : Fin 1 → ℝ≥0 → Ω → ℝ := fun j t ω ↦ W₀ j t ω
  have hW : IsFilteredIndepPreBrownian ℱ W P := isFilteredIndepPreBrownian_nullAugment hW₀
  have := hW.isProbabilityMeasure
  have hWc : ∀ j : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω) := fun j ↦ by
    change ∀ᵐ ω ∂P₀, Continuous (fun t ↦ W₀ j t ω)
    exact .of_forall fun ω ↦ continuous_gluedWienerProcess (ω j)
  have hnull : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s := fun s hs ↦ by
    change P₀ s = 0 at hs
    exact Filtration.measurableSet_nullAugment_of_null ℱ₀ P₀ 0 hs
  let σ_id : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hLip : HasLipschitzSVECoeffs (0 : EuclideanSpace ℝ (Fin 1) → _) σ_id 1 :=
    hasLipschitzSVECoeffs_iff.mpr ⟨zero_lt_one, fun x y ↦ by simp, fun x y ↦ by simp [σ_id]⟩
  have hH₁ : (-1 / 4 : ℝ) ∈ Ioo (-1 / 2) (1 / 2) := by norm_num
  have hH₂ : (1 / 4 : ℝ) ∈ Ioo 0 (1 / 2) := by norm_num
  have hh₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hα_val : fracAlpha (-1 / 4) (1 / 4) = 1 / 4 := by rw [fracAlpha_def]; norm_num
  have hWith := hasUnifConvKernelApproxWith_fracSincKernel (δ := 1) hH₁ hH₂ hh₀
  let ξ : FracSincIndex (-1 / 4) (1 / 4) (1 / 2) :=
    ⟨(1 / 4, 1 / 8), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by rw [hα_val]; norm_num⟩⟩
  have hk_rl : HasConvKernelBounds 0 (fracSincKernel2 (1 / 4) 1 (1 / 4) (1 / 8))
      (fracEta (-1 / 4) (1 / 4) (1 / 2)) (fun _ ↦ fracAlpha (-1 / 4) (1 / 4)) := by
    refine ⟨measurable_const, (hWith.2.1 ξ).2.1,
      isAENonnegAntitoneOn_of_antitoneOn (fun _ _ ↦ le_rfl) antitoneOn_const,
      (hWith.2.1 ξ).2.2.2, fun T hT ↦ ⟨fracEta_pos hH₁ hH₂ hh₀ hT,
      fracAlpha_mem_Ioc hH₁ hH₂, fun t ht ↦ ?_⟩⟩
    have hη_pos := fracEta_pos hH₁ hH₂ hh₀ hT
    refine ⟨⟨MemLp.zero, by
      simp only [eLpNorm_zero, ENNReal.toReal_zero]
      exact mul_nonneg hη_pos.le (Real.rpow_nonneg ht.1 _)⟩, ?_⟩
    have hs2 := (memLpSlicePair_hurstFracKernel_fracEtaTilde hH₁ hH₂ ht).2
    have hmaj : eLpNorm (fracSincKernel2 (1 / 4) 1 (1 / 4) (1 / 8)) 2
        (volume.restrict (Ioo 0 t)) ≤
        eLpNorm (fun u ↦ (1 + 2 * (1 / 2 : ℝ)) * hurstFracKernel (1 / 4) u) 2
          (volume.restrict (Ioo 0 t)) := by
      refine eLpNorm_mono_ae (hWith.2.1 ξ).2.1.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
      have hnn : 0 ≤ fracSincKernel2 (1 / 4) 1 (1 / 4) (1 / 8) u := by
        rw [fracSincKernel2_apply]
        exact mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by norm_num)).le)
          (sincFracQuad_pos (by norm_num) (by norm_num) _ _ u).le
      have hle := fracSincKernel2_le_hurstFracKernel (H₂ := 1 / 4) (δ := 1) (h := 1 / 4)
        (h₀ := 1 / 2) (β := 1 / 8) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hu.1
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hle)]
      exact hle
    have hmul : eLpNorm (fun u ↦ (1 + 2 * (1 / 2 : ℝ)) * hurstFracKernel (1 / 4) u) 2
        (volume.restrict (Ioo 0 t)) ≤
        ENNReal.ofReal (1 + 2 * (1 / 2 : ℝ)) *
          eLpNorm (hurstFracKernel (1 / 4)) 2 (volume.restrict (Ioo 0 t)) := by
      simpa only [Pi.smul_def, smul_eq_mul,
        Real.eNorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 1 + 2 * (1 / 2))] using
        eLpNorm_const_smul_le' (c := (1 + 2 * (1 / 2 : ℝ))) (f := hurstFracKernel (1 / 4))
    refine ⟨(hmaj.trans hmul).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs2.1.eLpNorm_lt_top), ?_⟩
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs2.1.eLpNorm_ne_top) (hmaj.trans hmul)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hr
    exact hr.trans ((mul_le_mul_of_nonneg_left hs2.2 (by norm_num)).trans_eq
      (by rw [fracEta_def]; ring))
  have hα_gt : ∀ T : ℝ, 0 < T → 1 / (8 : ℝ) < fracAlpha (-1 / 4) (1 / 4) := fun _ _ ↦ by
    rw [hα_val]; norm_num
  obtain ⟨XHat, hXHat_sve, _⟩ := exists_unique_isContinuousSVE_holder hW hWc hnull (by norm_num)
    (MemLp.zero : MemLp (0 : Ω → EuclideanSpace ℝ (Fin 1)) (ENNReal.ofReal 8) P)
    measurable_const hLip (hasNonConvKernelBounds_convVolterraKernel hk_rl) hα_gt
  have hXHat : IsContinuousConvSVE hW 0 0 σ_id 0 (fracSincKernel2 (1 / 4) 1 (1 / 4) (1 / 8)) XHat :=
    isContinuousConvSVE_iff.mpr ⟨measurable_const, (hWith.2.1 ξ).2.1, hXHat_sve⟩
  have hconv_mk : IsContinuousConvSVE hW 0 0 σ_id (markovApproxKernel Fin.elim0 Fin.elim0)
      (markovApproxKernel (fracSincWeights2 (1 / 4) (1 / 8) 1 (1 / 4))
        (fracSincRates2 (1 / 4) (1 / 8) 1 (1 / 4))) XHat := by
    convert hXHat using 2
    · exact funext fun t ↦ by simp [markovApproxKernel_apply]
    · exact funext fun t ↦
        (fracSincKernel2_eq_markovApproxKernel (1 / 4) (1 / 8) 1 (1 / 4) t).symm
  obtain ⟨Y, Z, _, _, hSDE, hrec, _⟩ := exists_unique_markovianAuxSDE_and_reconstruct hW hWc hnull
    hLip Fin.elim0 Fin.elim0 _ _ 1 hconv_mk
  exact ⟨ℱ, hW, XHat, Y, Z, hXHat, hSDE, hrec, fun s t hst ↦
    covariance_sincRlfBm_eq_closedCov hW hWc (1 / 4) 1 (1 / 4) (1 / 8) hXHat hst⟩

end Papers.arxiv_2609_17472

end
