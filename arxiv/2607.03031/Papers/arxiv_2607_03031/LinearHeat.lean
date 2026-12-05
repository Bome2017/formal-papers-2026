module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengquan Xiang, Yu Xiao, Can Zhang,
   "Quantitative rapid boundary stabilization via modal decomposition and its application to the
   Allen-Cahn equation", arXiv:2607.03031, https://arxiv.org/abs/2607.03031. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03031.Defs

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear 1D Heat Well-Posedness, Maximum Principle, and Boundary Shift Equivalence

This module establishes the linear parabolic theory on $(0, 1)$ used throughout the stabilization
and well-posedness analysis under standard Lean axioms:

1. **Mild well-posedness and energy bounds (`existsUnique_dirichletHeatMildSolOn`,
   `dirichletHeatMildSolOn_norm_bounds`)**: unique mild solution
   $y \in C([t_1, t_2]; L^2(0, 1)) \cap L^2(t_1, t_2; H^1_0(0, 1))$ of the homogeneous-boundary
   inhomogeneous 1D heat equation $y_t - y_{xx} = f$ with
   $\max\{\|y\|_{C([t_1, t_2]; L^2)}, \|y\|_{L^2(t_1, t_2; H^1_0)}\} \le \|y_0\|_{L^2} +
   \|f\|_{L^1(t_1, t_2; L^2)}$.
   preservation $y(t) \ge 0$ on $[t_1, t_2]$ for modal transposition solutions of
2. **Boundary shift equivalence (`isAllenCahnMildSolOn_iff_isShiftedMildSolOn`)**: equivalence
   between boundary-coupled Allen–Cahn transposition solutions $(y, a)$ and homogeneous-boundary
   shifted mild solutions $(w, a) = (y - \mathcal{D} a, a)$.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Topology

public section

namespace Papers.arxiv_2607_03031

/-! ### Section 1: Spectral Reconstruction in `H^1_0(0, 1)` -/

private noncomputable def dirichletSineH10Normed (k : ℕ) : UnitIntervalH10 :=
  (Real.sqrt (1 + dirichletEigenvalue k))⁻¹ • dirichletSineH10 k

private lemma orthonormal_dirichletSineH10Normed : Orthonormal ℝ dirichletSineH10Normed := by
  have hinner : ∀ u v : UnitIntervalH1, ⟪u, v⟫_ℝ = ⟪TauCeti.W1p.value u, TauCeti.W1p.value v⟫_ℝ +
        ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient v⟫_ℝ := fun u v ↦ by
    have hadd := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u + v)
    have hsub := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u - v)
    rw [show TauCeti.W1p.value (u + v) = TauCeti.W1p.value u + TauCeti.W1p.value v by
          simp only [← TauCeti.W1p.valueL_apply, map_add], TauCeti.W1p.gradient_add] at hadd
    rw [show TauCeti.W1p.value (u - v) = TauCeti.W1p.value u - TauCeti.W1p.value v by
          simp only [← TauCeti.W1p.valueL_apply, map_sub], TauCeti.W1p.gradient_sub] at hsub
    linarith [norm_add_sq_real u v, norm_sub_sq_real u v,
      norm_add_sq_real (TauCeti.W1p.value u) (TauCeti.W1p.value v),
      norm_sub_sq_real (TauCeti.W1p.value u) (TauCeti.W1p.value v),
      norm_add_sq_real (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v),
      norm_sub_sq_real (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)]
  rw [orthonormal_iff_ite]; intro j k; change ⟪(dirichletSineH10Normed j : UnitIntervalH1),
    (dirichletSineH10Normed k : UnitIntervalH1)⟫_ℝ = _
  dsimp only [dirichletSineH10Normed]
  rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, hinner,
    ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply,
    ← TauCeti.W1p.gradientL_apply, map_smul, map_smul, map_smul, map_smul,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.gradientL_apply, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, value_dirichletSineH10,
    value_dirichletSineH10, inner_gradient_dirichletSineH10, value_dirichletSineH10,
    inner_dirichletSineL2]
  split_ifs with h
  · subst h; have hp : 0 < 1 + dirichletEigenvalue j := by linarith [dirichletEigenvalue_pos j]
    simp only [mul_one]; rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le]; field_simp [hp.ne']
  · simp

private lemma summable_dirichletSineH10Normed_smul {a : ℕ → ℝ}
    (ha : Summable (fun k ↦ a k ^ 2)) : Summable (fun k ↦ a k • dirichletSineH10Normed k) := by
  rw [summable_iff_vanishing_norm]; intro ε hε
  obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing.mp ha) (Iio (ε ^ 2)) (Iio_mem_nhds (sq_pos_of_pos
    hε))
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hsq : ‖∑ k ∈ s, a k • dirichletSineH10Normed k‖ ^ 2 < ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, orthonormal_dirichletSineH10Normed.inner_sum]
    simpa [sq] using hs₀ s hs
  nlinarith [norm_nonneg (∑ k ∈ s, a k • dirichletSineH10Normed k)]

private lemma norm_tsum_dirichletSineH10Normed_sq {a : ℕ → ℝ}
    (ha : Summable (fun k ↦ a k ^ 2)) :
    ‖∑' k : ℕ, a k • dirichletSineH10Normed k‖ ^ 2 = ∑' k : ℕ, a k ^ 2 :=
  tendsto_nhds_unique (((continuous_norm.pow 2).continuousAt.tendsto.comp
    (summable_dirichletSineH10Normed_smul ha).hasSum).congr fun s ↦ by
      dsimp only [Function.comp_apply, Pi.pow_apply]
      rw [← real_inner_self_eq_norm_sq, orthonormal_dirichletSineH10Normed.inner_sum]; simp [sq])
    ha.hasSum

private noncomputable def spectralH10 (c : ℕ → ℝ) : UnitIntervalH10 :=
  ∑' k : ℕ, (Real.sqrt (1 + dirichletEigenvalue k) * c k) • dirichletSineH10Normed k

private lemma summable_spectralH10_coeff_sq {c : ℕ → ℝ}
    (hc : Summable (fun k ↦ dirichletEigenvalue k * c k ^ 2)) :
    Summable (fun k ↦ (Real.sqrt (1 + dirichletEigenvalue k) * c k) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hc.mul_left 2)
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
  have hpi : (1 : ℝ) ≤ ((k : ℝ) + 1) * Real.pi := by nlinarith [Real.two_le_pi]
  have hlam1 : 1 ≤ dirichletEigenvalue k := by rw [dirichletEigenvalue_def]; nlinarith
  rw [mul_pow, Real.sq_sqrt (by linarith [dirichletEigenvalue_pos k])]
  nlinarith [sq_nonneg (c k)]

private lemma hasSum_spectralH10_value {c : ℕ → ℝ}
    (hc : Summable (fun k ↦ dirichletEigenvalue k * c k ^ 2)) :
    HasSum (fun k : ℕ ↦ c k • dirichletSineL2 k)
      (TauCeti.W1p.value (spectralH10 c : UnitIntervalH1)) := by
  have hval := (summable_dirichletSineH10Normed_smul (summable_spectralH10_coeff_sq
    hc)).hasSum.map
    (TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2))
    (ContinuousLinearMap.continuous _)
  rw [TauCeti.W1p0.valueL_apply] at hval; refine hval.congr_fun fun k ↦ ?_
  have hp : 0 < 1 + dirichletEigenvalue k := by linarith [dirichletEigenvalue_pos k]
  simp only [Function.comp_apply, dirichletSineH10Normed, TauCeti.W1p0.valueL_apply,
    map_smul, value_dirichletSineH10, smul_smul]
  congr 1; field_simp [ne_of_gt (Real.sqrt_pos.mpr hp)]

private lemma value_spectralH10_eq_of_inner {c : ℕ → ℝ} {y : UnitIntervalL2}
    (hc : Summable (fun k ↦ dirichletEigenvalue k * c k ^ 2))
    (hy : ∀ k : ℕ, ⟪y, dirichletSineL2 k⟫_ℝ = c k) :
    TauCeti.W1p.value (spectralH10 c : UnitIntervalH1) = y := by
  refine dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply, real_inner_comm y _, hy k]
  refine (innerSL_apply_apply ℝ _ _).symm.trans ((((hasSum_spectralH10_value hc).map
    (innerSL ℝ (dirichletSineL2 k)) (ContinuousLinearMap.continuous _)).congr_fun
    fun j ↦ by dsimp only [Function.comp_apply]; rw [innerSL_apply_apply ℝ, inner_smul_right,
        inner_dirichletSineL2]; by_cases hjk : j = k <;> simp [hjk, Ne.symm]).unique
    (hasSum_ite_eq k (c k)))

private lemma norm_gradient_sq_spectralH10 {c : ℕ → ℝ} {y : UnitIntervalL2}
    (hc : Summable (fun k ↦ dirichletEigenvalue k * c k ^ 2))
    (hy : ∀ k : ℕ, ⟪y, dirichletSineL2 k⟫_ℝ = c k) :
    ‖TauCeti.W1p.gradient (spectralH10 c : UnitIntervalH1)‖ ^ 2 =
      ∑' k : ℕ, dirichletEigenvalue k * c k ^ 2 := by
  have hH1 : ‖(spectralH10 c : UnitIntervalH1)‖ ^ 2 =
      ∑' k : ℕ, (1 + dirichletEigenvalue k) * c k ^ 2 := by
    change ‖spectralH10 c‖ ^ 2 = _
    rw [spectralH10, norm_tsum_dirichletSineH10Normed_sq (summable_spectralH10_coeff_sq hc)]
    congr 1; ext k; rw [mul_pow, Real.sq_sqrt (by linarith [dirichletEigenvalue_pos k])]
  have hL2 : ‖y‖ ^ 2 = ∑' k : ℕ, c k ^ 2 := by
    rw [← dirichletSineBasis.repr.norm_map y, ← Real.rpow_two,
      ← ENNReal.toReal_ofNat (n := 2), lp.norm_rpow_eq_tsum (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]; congr 1; ext k
    rw [dirichletSineBasis_repr_apply, real_inner_comm, hy k, Real.norm_eq_abs, sq_abs]
  have hsplit := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (spectralH10 c : UnitIntervalH1)
  rw [value_spectralH10_eq_of_inner hc hy] at hsplit
  have htsum_add : ∑' k : ℕ, (1 + dirichletEigenvalue k) * c k ^ 2 =
      (∑' k : ℕ, c k ^ 2) + ∑' k : ℕ, dirichletEigenvalue k * c k ^ 2 := by
    simp_rw [add_mul, one_mul]; exact (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ by
        have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_pos k
        have hpi : (1 : ℝ) ≤ ((k : ℝ) + 1) * Real.pi := by nlinarith [Real.two_le_pi]
        have h1 : 1 ≤ dirichletEigenvalue k := by rw [dirichletEigenvalue_def]; nlinarith
        nlinarith [sq_nonneg (c k)]) hc).tsum_add hc
  linarith

/-! ### Section 2: Mild Heat Curve & Modal Representation -/

/-- Canonical mild solution formula for `y_t - y_{xx} = f` with homogeneous Dirichlet boundary
conditions and initial datum `y(t₁) = y₀`. -/
@[expose] noncomputable def mildHeatCurve (t₁ : ℝ) (y₀ : UnitIntervalL2)
    (f : ℝ → UnitIntervalL2) (t : ℝ) : UnitIntervalL2 :=
  TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - t₁).toNNReal y₀ +
    ∫ τ in t₁..t, TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - τ).toNNReal (f τ)

/-- Definitional unfolding of `mildHeatCurve`. -/
theorem mildHeatCurve_def (t₁ : ℝ) (y₀ : UnitIntervalL2)
    (f : ℝ → UnitIntervalL2) (t : ℝ) : mildHeatCurve t₁ y₀ f t =
    TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - t₁).toNNReal y₀ +
      ∫ τ in t₁..t, TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - τ).toNNReal (f τ) :=
  rfl

private lemma continuous_uncurry_dirichletSemigroupL2 :
    Continuous (fun p : ℝ × UnitIntervalL2 ↦
      (TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen).realOperator p.1 p.2) := by
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  rw [continuous_iff_continuousAt]; rintro ⟨s₀, x₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp
    (S.continuous_realOperator_apply x₀).continuousAt (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁ (half_pos hε), fun {p} hp ↦ ?_⟩
  have hs := h1 ((max_lt_iff.mp hp).1.trans_le (min_le_left _ _))
  have hx : dist p.2 x₀ < ε / 2 := (max_lt_iff.mp hp).2.trans_le (min_le_right _ _)
  rw [dist_eq_norm] at hs hx ⊢
  have hle : ‖S.realOperator p.1 (p.2 - x₀)‖ ≤ ‖p.2 - x₀‖ := ((S.realOperator p.1).le_opNorm
    _).trans
    ((mul_le_mul_of_nonneg_right (S.contracting_real p.1) (norm_nonneg _)).trans_eq (one_mul _))
  rw [show S.realOperator p.1 p.2 - S.realOperator s₀ x₀ =
      S.realOperator p.1 (p.2 - x₀) + (S.realOperator p.1 x₀ - S.realOperator s₀ x₀) by
    rw [map_sub]; abel]
  linarith [norm_add_le (S.realOperator p.1 (p.2 - x₀))
    (S.realOperator p.1 x₀ - S.realOperator s₀ x₀)]

private lemma intervalIntegrable_dirichletSemigroupL2_apply {t₁ t₂ : ℝ}
    {f : ℝ → UnitIntervalL2} (hf : IntegrableOn f (Ioo t₁ t₂))
    {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    IntervalIntegrable
      (fun τ ↦ TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen (t - τ).toNNReal (f τ))
      volume t₁ t := by
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  rw [show (fun τ ↦ S (t - τ).toNNReal (f τ)) = fun τ ↦ S.realOperator (t - τ) (f τ) from
      funext fun τ ↦ by rw [S.realOperator_def, S.toStronglyContinuousSemigroup_apply],
    intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hf_ioc := (hf.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Ioc_subset_Ioc_right ht.2)
  exact hf_ioc.norm.mono' (continuous_uncurry_dirichletSemigroupL2.comp_aestronglyMeasurable
    ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
      hf_ioc.aestronglyMeasurable))
    (Filter.Eventually.of_forall fun τ ↦ ((S.realOperator (t - τ)).le_opNorm (f τ)).trans
      ((mul_le_mul_of_nonneg_right (S.contracting_real _) (norm_nonneg _)).trans_eq (one_mul _)))

private lemma norm_mildHeatCurve_le {t₁ t₂ : ℝ} (y₀ : UnitIntervalL2)
    {f : ℝ → UnitIntervalL2} (hf : IntegrableOn f (Ioo t₁ t₂))
    {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    ‖mildHeatCurve t₁ y₀ f t‖ ≤ ‖y₀‖ + ∫ τ in t₁..t, ‖f τ‖ := by
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  refine (norm_add_le _ _).trans (add_le_add (((S (t - t₁).toNNReal).le_opNorm y₀).trans <|
    (mul_le_mul_of_nonneg_right (S.contracting _) (norm_nonneg y₀)).trans_eq (one_mul _))
    ((intervalIntegral.norm_integral_le_integral_norm ht.1).trans <|
      intervalIntegral.integral_mono_on ht.1
        (intervalIntegrable_dirichletSemigroupL2_apply hf ht).norm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
          ((hf.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Ioc_subset_Ioc_right ht.2)).norm)
        fun τ _ ↦ ((S (t - τ).toNNReal).le_opNorm (f τ)).trans
          ((mul_le_mul_of_nonneg_right (S.contracting _) (norm_nonneg _)).trans_eq (one_mul _))))

private lemma continuousOn_mildHeatCurve {t₁ t₂ : ℝ} (y₀ : UnitIntervalL2)
    {f : ℝ → UnitIntervalL2} (hf : IntegrableOn f (Ioo t₁ t₂)) :
    ContinuousOn (mildHeatCurve t₁ y₀ f) (Icc t₁ t₂) := by
  let S := TauCeti.PDE.dirichletSemigroupL2 unitIntervalOpen
  refine ((show Continuous (fun t : ℝ ↦ S (t - t₁).toNNReal y₀) by
    rw [show (fun t : ℝ ↦ S (t - t₁).toNNReal y₀) = fun t ↦ S.realOperator (t - t₁) y₀ from
      funext fun t ↦ by rw [S.realOperator_def, S.toStronglyContinuousSemigroup_apply]]
    exact (S.continuous_realOperator_apply y₀).comp
      (continuous_id.sub continuous_const)).continuousOn).add ?_
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]; intro seq t₀
    htend_seq
  have htend_val := continuous_subtype_val.continuousAt.tendsto.comp htend_seq
  have hf_ioc := hf.congr_set_ae Ioo_ae_eq_Ioc.symm
  let F : ℕ → ℝ → UnitIntervalL2 := fun n τ ↦
    (Ioc t₁ (seq n : ℝ)).indicator (fun τ ↦ S.realOperator ((seq n : ℝ) - τ) (f τ)) τ
  have heq_int : ∀ s ∈ Icc t₁ t₂, (∫ τ in t₁..s, S (s - τ).toNNReal (f τ)) =
      ∫ τ in Ioc t₁ t₂, (Ioc t₁ s).indicator (fun τ ↦ S.realOperator (s - τ) (f τ)) τ :=
    fun s hs ↦ by
      rw [intervalIntegral.integral_of_le hs.1,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; ext τ; rw [Set.indicator_indicator, inter_eq_right.mpr (Ioc_subset_Ioc_right hs.2)]
      by_cases hτ : τ ∈ Ioc t₁ s <;>
        simp [hτ, S.realOperator_def, S.toStronglyContinuousSemigroup_apply]
  change Tendsto (fun n ↦ ∫ τ in t₁..(seq n : ℝ), S ((seq n : ℝ) - τ).toNNReal (f τ)) atTop
    (𝓝 (∫ τ in t₁..(t₀ : ℝ), S ((t₀ : ℝ) - τ).toNNReal (f τ)))
  rw [heq_int t₀ t₀.2]
  refine (tendsto_integral_of_dominated_convergence (fun τ ↦ ‖f τ‖)
    (fun n ↦ (continuous_uncurry_dirichletSemigroupL2.comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
        hf_ioc.aestronglyMeasurable)).indicator measurableSet_Ioc) hf_ioc.norm
    (fun n ↦ Filter.Eventually.of_forall fun τ ↦ by
      by_cases hτ : τ ∈ Ioc t₁ (seq n : ℝ)
      · dsimp only [F]; rw [indicator_of_mem hτ]
        exact ((S.realOperator ((seq n : ℝ) - τ)).le_opNorm (f τ)).trans
          ((mul_le_mul_of_nonneg_right (S.contracting_real _) (norm_nonneg _)).trans_eq (one_mul
            _))
      · dsimp only [F]; rw [indicator_of_notMem hτ, norm_zero]; exact norm_nonneg _)
    ?_).congr fun n ↦ (heq_int _ (seq n).2).symm
  filter_upwards [show ∀ᵐ τ ∂volume.restrict (Ioc t₁ t₂), τ ≠ (t₀ : ℝ) by rw [ae_iff]; simp] with
    τ hτ
  rcases lt_or_gt_of_ne hτ with hlt | hgt
  · have hev := htend_val.eventually (Ioi_mem_nhds hlt)
    by_cases ht₁τ : t₁ < τ
    · rw [indicator_of_mem (⟨ht₁τ, hlt.le⟩ : τ ∈ Ioc t₁ (t₀ : ℝ))]
      exact Tendsto.congr' (hev.mono fun n hn ↦ by
        dsimp only [F]; rw [indicator_of_mem (⟨ht₁τ, hn.le⟩ : τ ∈ Ioc t₁ (seq n : ℝ))]
        rfl)
        ((((S.continuous_realOperator_apply (f τ)).comp
          (continuous_id.sub continuous_const)).tendsto (t₀ : ℝ)).comp htend_val)
    · rw [indicator_of_notMem (fun h : τ ∈ Ioc t₁ (t₀ : ℝ) ↦ ht₁τ h.1)]
      exact Tendsto.congr' (Filter.Eventually.of_forall fun n ↦ by
        dsimp only [F]; rw [indicator_of_notMem (fun h : τ ∈ Ioc t₁ (seq n : ℝ) ↦ ht₁τ h.1)])
        tendsto_const_nhds
  · rw [indicator_of_notMem (fun h : τ ∈ Ioc t₁ (t₀ : ℝ) ↦ not_lt.mpr h.2 hgt)]
    exact Tendsto.congr' ((htend_val.eventually (Iio_mem_nhds hgt)).mono fun n hn ↦ by
      dsimp only [F]; rw [indicator_of_notMem (fun h : τ ∈ Ioc t₁ (seq n : ℝ) ↦ not_lt.mpr h.2
        hn)])
      tendsto_const_nhds

/-- Modal representation of `mildHeatCurve` along `dirichletSineL2 k`. -/
theorem inner_mildHeatCurve_dirichletSineL2 {t₁ t₂ : ℝ} (y₀ : UnitIntervalL2)
    {f : ℝ → UnitIntervalL2} (hf : IntegrableOn f (Ioo t₁ t₂))
    {t : ℝ} (ht : t ∈ Icc t₁ t₂) (k : ℕ) :
    ⟪mildHeatCurve t₁ y₀ f t, dirichletSineL2 k⟫_ℝ =
      Real.exp (-(t - t₁) * dirichletEigenvalue k) * ⟪y₀, dirichletSineL2 k⟫_ℝ +
        ∫ τ in t₁..t, Real.exp (-(t - τ) * dirichletEigenvalue k) *
          ⟪f τ, dirichletSineL2 k⟫_ℝ := by
  rw [mildHeatCurve_def, inner_add_left, inner_unitIntervalSemigroup_dirichletSineL2,
    Real.coe_toNNReal _ (sub_nonneg.mpr ht.1),
    real_inner_comm (dirichletSineL2 k) (∫ τ in t₁..t, _),
    ← innerSL_apply_apply ℝ (dirichletSineL2 k),
    ← ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (dirichletSineL2 k))
      (intervalIntegrable_dirichletSemigroupL2_apply hf ht)]
  congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le ht.1] at hτ; rw [innerSL_apply_apply, real_inner_comm,
    inner_unitIntervalSemigroup_dirichletSineL2, Real.coe_toNNReal _ (sub_nonneg.mpr hτ.2)]

/-! ### Section 3: `L^2(t₁, t₂; H^1_0)` Regularity & Energy Estimate (Lemma A.1) -/

private lemma integrable_prod_of_bound_snd {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F : ℝ × ℝ → ℝ} (hmeas : AEStronglyMeasurable F (μ.prod μ))
    {g : ℝ → ℝ} (hg : Integrable g μ) (hbound : ∀ᵐ s ∂μ, ∀ τ : ℝ, ‖F (s, τ)‖ ≤ g τ) :
    Integrable F (μ.prod μ) := by
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, (integrable_const (∫ τ, g τ ∂μ)).mono' hmeas.norm.integral_prod_right' ?_⟩
  · filter_upwards [hbound, hmeas.prodMk_left] with s hs hsm
    exact hg.mono' hsm (Filter.Eventually.of_forall hs)
  · filter_upwards [hbound] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg
      _)
      hg (Filter.Eventually.of_forall hs)

private lemma integral_dirichletEigenvalue_mul_exp_sq {τ t₂ : ℝ} (k : ℕ) :
    ∫ t in τ..t₂, dirichletEigenvalue k *
      Real.exp (-2 * (t - τ) * dirichletEigenvalue k) ≤ 1 / 2 := by
  set lam := dirichletEigenvalue k
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
      (((((hasDerivAt_id' t).sub_const τ).const_mul (-2)).mul_const lam).exp.const_mul
        (-(1 / 2))).congr_deriv (by ring))
    ((by fun_prop : Continuous fun s ↦ lam * Real.exp (-2 * (s - τ) * lam)).intervalIntegrable
      τ t₂)]
  simp only [sub_self, mul_zero, zero_mul, Real.exp_zero, mul_one]
  linarith [Real.exp_pos (-2 * (t₂ - τ) * lam)]

private lemma weighted_sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha_int : Integrable a μ) (ha_nn : ∀ᵐ x ∂μ, 0 ≤ a x)
    (hb_meas : AEStronglyMeasurable b μ) (hb_nn : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hb_le : ∀ᵐ x ∂μ, b x ≤ 1) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, a x ∂μ) * ∫ x, a x * b x ^ 2 ∂μ := by
  have hab : Integrable (fun x ↦ a x * b x) μ :=
    ha_int.mono' (ha_int.aestronglyMeasurable.mul hb_meas)
      (by filter_upwards [ha_nn, hb_nn, hb_le] with x ha0 hb0 hb1
          rw [Real.norm_of_nonneg (mul_nonneg ha0 hb0)]
          exact (mul_le_mul_of_nonneg_left hb1 ha0).trans_eq (mul_one _))
  have hab2 : Integrable (fun x ↦ a x * b x ^ 2) μ :=
    ha_int.mono' (ha_int.aestronglyMeasurable.mul (hb_meas.pow 2))
      (by filter_upwards [ha_nn, hb_nn, hb_le] with x ha0 hb0 hb1
          rw [Real.norm_of_nonneg (mul_nonneg ha0 (sq_nonneg _))]
          exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (b x)]) ha0).trans_eq
            (mul_one _))
  set A := ∫ x, a x ∂μ; set B := ∫ x, a x * b x ∂μ; set C := ∫ x, a x * b x ^ 2 ∂μ
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := integral_eq_zero_of_ae
      (((integral_eq_zero_iff_of_nonneg_ae ha_nn ha_int).mp hA0).mono
        fun x (hx : a x = (0 : ℝ)) ↦ show a x * b x = (0 : ℝ) by rw [hx, zero_mul])
    simp [hA0, hB0]
  · have hA_pos : 0 < A := lt_of_le_of_ne (integral_nonneg_of_ae ha_nn) (Ne.symm
    hA0)
    set c := B / A
    have hnn : 0 ≤ ∫ x, a x * (b x - c) ^ 2 ∂μ :=
      integral_nonneg_of_ae (ha_nn.mono fun x hx ↦ mul_nonneg hx (sq_nonneg _))
    simp_rw [show ∀ x, a x * (b x - c) ^ 2 =
      (a x * b x ^ 2 - (2 * c) * (a x * b x)) + c ^ 2 * a x from fun _ ↦ by ring] at hnn
    rw [integral_add (f := fun x ↦ a x * b x ^ 2 - (2 * c) * (a x * b x))
          (g := fun x ↦ c ^ 2 * a x) (hab2.sub (hab.const_mul (2 * c))) (ha_int.const_mul (c ^
            2)), integral_sub hab2 (hab.const_mul (2 * c)),
        integral_const_mul, integral_const_mul] at hnn
    have : C - 2 * c * B + c ^ 2 * A = C - B ^ 2 / A := by dsimp only [c]; field_simp [hA0]; ring
    exact mul_comm C A ▸ (div_le_iff₀ hA_pos).mp (sub_nonneg.mp (by linarith))

private lemma single_mode_l2_sq_bound {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (y₀ : UnitIntervalL2) {f : ℝ → UnitIntervalL2}
    (hf : IntegrableOn f (Ioo t₁ t₂)) (k : ℕ) :
    ∫ t in Ioo t₁ t₂, dirichletEigenvalue k * ⟪mildHeatCurve t₁ y₀ f t, dirichletSineL2 k⟫_ℝ ^ 2 ≤
    ⟪y₀, dirichletSineL2 k⟫_ℝ ^ 2 + (∫ τ in Ioo t₁ t₂, |⟪f τ, dirichletSineL2 k⟫_ℝ|) ^ 2 := by
  let μ := volume.restrict (Ioo t₁ t₂); have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  set lam := dirichletEigenvalue k; set φ := dirichletSineL2 k
  have hlam_nn : 0 ≤ lam := (dirichletEigenvalue_pos k).le
  let a : ℝ → ℝ := fun τ ↦ |⟪f τ, φ⟫_ℝ|
  have ha_int : Integrable a μ := hf.norm.mono' (by
    rw [show a = fun τ ↦ ‖(innerSL ℝ φ) (f τ)‖ from funext fun τ ↦ by simp [a, real_inner_comm]]
    exact (innerSL ℝ φ).continuous.norm.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun τ ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_real_inner_le_norm _ _).trans_eq
        (by rw [orthonormal_dirichletSineL2.1 k, mul_one]))
  let b : ℝ → ℝ → ℝ := fun t τ ↦ if τ < t then Real.exp (-(t - τ) * lam) else 0
  have hprod_int : Integrable (Function.uncurry fun t τ ↦ a τ * (lam * b t τ ^ 2)) (μ.prod μ) :=
    integrable_prod_of_bound_snd
      ((ha_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((measurable_const.mul ((continuous_pow 2).measurable.comp
          (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
            ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Real.exp (-(p.1 - p.2) * lam)).measurable)
            measurable_const))).aestronglyMeasurable))
      (ha_int.const_mul lam) (Filter.Eventually.of_forall fun t τ ↦ by
        dsimp only [Function.uncurry]
        have hb2 : b t τ ^ 2 ≤ 1 := by
          dsimp only [b]; split_ifs with hτt
          · have : Real.exp (-(t - τ) * lam) ≤ 1 := by
              rw [Real.exp_le_one_iff]; nlinarith [sub_nonneg.mpr hτt.le]
            nlinarith [Real.exp_pos (-(t - τ) * lam)]
          · norm_num
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg hlam_nn (sq_nonneg _)))]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 hlam_nn)
          (abs_nonneg _)).trans_eq (by ring))
  have hint_inhom : Integrable
      (fun t ↦ lam * (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * ⟪f τ, φ⟫_ℝ) ^ 2) μ :=
    ((continuous_const.continuousOn.mul (ContinuousOn.pow
      ((((innerSL ℝ φ).continuous.comp_continuousOn (continuousOn_mildHeatCurve y₀ hf)).sub
        (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ ↦
          Real.exp (-(t - t₁) * lam) * ⟪y₀, φ⟫_ℝ))).congr fun s hs ↦ by
        dsimp only [Function.comp_apply, Pi.sub_apply]
        rw [innerSL_apply_apply ℝ, real_inner_comm,
          inner_mildHeatCurve_dirichletSineL2 y₀ hf hs k]; ring) 2)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)
  have h_step1 : ∫ t in Ioo t₁ t₂,
      lam * (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * ⟪f τ, φ⟫_ℝ) ^ 2 ≤
      ∫ t, (∫ τ in Ioo t₁ t₂, a τ) *
        ∫ τ, Function.uncurry (fun t τ ↦ a τ * (lam * b t τ ^ 2)) (t, τ) ∂μ ∂μ := by
    refine integral_mono_ae hint_inhom
      ((hprod_int.integral_prod_left).const_mul (∫ τ in Ioo t₁ t₂, a τ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_ioo
    have hcs := weighted_sq_integral_le
      (IntegrableOn.mono_set ha_int (Ioo_subset_Ioo_right ht_ioo.2.le))
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by fun_prop : Continuous fun τ ↦ Real.exp (-(t - τ) * lam)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (by filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := t₁) (b := t))] with τ hτ
          rw [Real.exp_le_one_iff]; nlinarith [sub_nonneg.mpr hτ.2.le])
    have hsq : (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * ⟪f τ, φ⟫_ℝ) ^ 2 ≤
        (∫ τ in Ioo t₁ t, a τ) * ∫ τ in Ioo t₁ t, a τ * Real.exp (-(t - τ) * lam) ^ 2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) ((intervalIntegral.abs_integral_le_integral_abs
        ht_ioo.1.le).trans_eq (by
        rw [intervalIntegral.integral_of_le ht_ioo.1.le, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
        dsimp only; rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm])) 2).trans hcs
    have hb_eq : lam * ∫ τ in Ioo t₁ t, a τ * Real.exp (-(t - τ) * lam) ^ 2 =
        ∫ τ in Ioo t₁ t₂, a τ * (lam * b t τ ^ 2) := by
      rw [← integral_const_mul,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; ext τ; by_cases hτt : τ < t
      · by_cases h1 : t₁ < τ
        · rw [indicator_of_mem (⟨h1, hτt⟩ : τ ∈ Ioo t₁ t),
            indicator_of_mem (⟨h1, hτt.trans ht_ioo.2⟩ : τ ∈ Ioo t₁ t₂)]
          dsimp only [b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hτt h]; ring
        · rw [indicator_of_notMem (fun h : τ ∈ Ioo t₁ t ↦ h1 h.1),
            indicator_of_notMem (fun h : τ ∈ Ioo t₁ t₂ ↦ h1 h.1)]
      · by_cases hm2 : τ ∈ Ioo t₁ t₂ <;> simp [b, hτt, hm2]
    have hb_nn : 0 ≤ ∫ τ in Ioo t₁ t₂, a τ * (lam * b t τ ^ 2) :=
      integral_nonneg fun _ ↦ by dsimp only [b]; split_ifs <;> positivity
    refine ((mul_le_mul_of_nonneg_left hsq hlam_nn).trans_eq (mul_left_comm _ _ _)).trans ?_
    rw [hb_eq]; exact (mul_le_mul_of_nonneg_right (setIntegral_mono_set ha_int
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall (Ioo_subset_Ioo_right ht_ioo.2.le))) hb_nn).trans_eq
      (by dsimp only [Function.uncurry])
  have h_right_le : (fun τ ↦ a τ * ∫ t, lam * b t τ ^ 2 ∂μ) ≤ᵐ[μ] fun τ ↦ a τ * (1 / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ_ioo
    refine mul_le_mul_of_nonneg_left
      ((le_of_eq ?_).trans (integral_dirichletEigenvalue_mul_exp_sq (τ := τ) (t₂ := t₂) k))
      (abs_nonneg _)
    rw [intervalIntegral.integral_of_le hτ_ioo.2.le, integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 1; ext t; by_cases hτt : τ < t
    · by_cases ht2 : t < t₂
      · rw [indicator_of_mem (⟨hτ_ioo.1.trans hτt, ht2⟩ : t ∈ Ioo t₁ t₂),
          indicator_of_mem (⟨hτt, ht2⟩ : t ∈ Ioo τ t₂)]
        dsimp only [b]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hτt h, ← Real.exp_nat_mul]
        dsimp only [lam]; ring_nf
      · rw [indicator_of_notMem (fun h : t ∈ Ioo t₁ t₂ ↦ ht2 h.2),
          indicator_of_notMem (fun h : t ∈ Ioo τ t₂ ↦ ht2 h.2)]
    · simp [b, hτt]
  have hinhom : ∫ t in Ioo t₁ t₂,
      lam * (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * ⟪f τ, φ⟫_ℝ) ^ 2 ≤
      (1 / 2) * (∫ τ in Ioo t₁ t₂, a τ) ^ 2 := by
    refine (h_step1.trans_eq (integral_const_mul _ _)).trans ?_
    have hswap : ∫ t, ∫ τ, Function.uncurry (fun t τ ↦ a τ * (lam * b t τ ^ 2)) (t, τ) ∂μ ∂μ =
        ∫ τ, ∫ t, a τ * (lam * b t τ ^ 2) ∂μ ∂μ := integral_integral_swap hprod_int
    rw [hswap]
    have ha_int_nn : 0 ≤ ∫ τ in Ioo t₁ t₂, a τ := integral_nonneg fun _ ↦ abs_nonneg _
    refine (mul_le_mul_of_nonneg_left ((le_of_eq ?_).trans (integral_mono_ae
      (hprod_int.integral_prod_right.congr (Filter.Eventually.of_forall fun τ ↦ by
        dsimp only [Function.uncurry]; exact integral_const_mul _ _))
      (ha_int.mul_const (1 / 2)) h_right_le)) ha_int_nn).trans_eq ?_
    · exact integral_congr_ae (Filter.Eventually.of_forall fun τ ↦
        integral_const_mul (a τ) fun t ↦ lam * b t τ ^ 2)
    · rw [integral_mul_const]; ring
  have hint_tot : Integrable (fun t ↦ lam * ⟪mildHeatCurve t₁ y₀ f t, φ⟫_ℝ ^ 2) μ := by
    rw [show (fun t ↦ lam * ⟪mildHeatCurve t₁ y₀ f t, φ⟫_ℝ ^ 2) =
        fun t ↦ lam * ((innerSL ℝ φ) (mildHeatCurve t₁ y₀ f t)) ^ 2 from
      funext fun t ↦ by rw [innerSL_apply_apply, real_inner_comm]]
    exact (continuous_const.continuousOn.mul
      (((innerSL ℝ φ).continuous.comp_continuousOn (continuousOn_mildHeatCurve y₀ hf)).pow 2)
      ).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_hom : Integrable (fun t ↦ lam * (Real.exp (-(t - t₁) * lam) * ⟪y₀, φ⟫_ℝ) ^ 2) μ :=
    (by fun_prop : Continuous fun t : ℝ ↦
      lam * (Real.exp (-(t - t₁) * lam) * ⟪y₀, φ⟫_ℝ) ^ 2).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hhom : ∫ t in Ioo t₁ t₂, lam * (Real.exp (-(t - t₁) * lam) * ⟪y₀, φ⟫_ℝ) ^ 2 ≤
      (1 / 2) * ⟪y₀, φ⟫_ℝ ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      show (fun t ↦ lam * (Real.exp (-(t - t₁) * lam) * ⟪y₀, φ⟫_ℝ) ^ 2) =
        fun t ↦ (lam * Real.exp (-2 * (t - t₁) * lam)) * ⟪y₀, φ⟫_ℝ ^ 2 from
        funext fun t ↦ by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf,
      intervalIntegral.integral_mul_const]
    gcongr; exact integral_dirichletEigenvalue_mul_exp_sq k
  have h_tot_le : ∫ t in Ioo t₁ t₂, lam * ⟪mildHeatCurve t₁ y₀ f t, φ⟫_ℝ ^ 2 ≤
      2 * (∫ t in Ioo t₁ t₂, lam * (Real.exp (-(t - t₁) * lam) * ⟪y₀, φ⟫_ℝ) ^ 2) +
        2 * ∫ t in Ioo t₁ t₂, lam * (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * ⟪f τ, φ⟫_ℝ) ^ 2 :=
          by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_hom.const_mul 2) (hint_inhom.const_mul 2)]
    refine integral_mono_ae hint_tot
      (Integrable.add (hint_hom.const_mul 2) (hint_inhom.const_mul 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_ioo
    rw [inner_mildHeatCurve_dirichletSineL2 y₀ hf (Ioo_subset_Icc_self ht_ioo) k]
    nlinarith [sq_nonneg (Real.exp (-(t - t₁) * lam) * ⟪y₀, φ⟫_ℝ -
      ∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * ⟪f τ, φ⟫_ℝ)]
  linarith

private lemma summable_inner_dirichletSineL2_sq (u : UnitIntervalL2) :
    Summable (fun k : ℕ ↦ ⟪u, dirichletSineL2 k⟫_ℝ ^ 2) := by
  have hsum := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
    (dirichletSineBasis.repr u).2
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum; refine hsum.congr fun k ↦ ?_
  rw [dirichletSineBasis_repr_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_tsum_inner_dirichletSineL2 (u : UnitIntervalL2) :
    ‖u‖ ^ 2 = ∑' k : ℕ, ⟪u, dirichletSineL2 k⟫_ℝ ^ 2 := by
  rw [← dirichletSineBasis.repr.norm_map u, ← Real.rpow_two,
    ← ENNReal.toReal_ofNat (n := 2), lp.norm_rpow_eq_tsum (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]; congr 1; ext k
  rw [dirichletSineBasis_repr_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]

private lemma partial_sum_dirichletEigenvalue_integral_le {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (y₀ : UnitIntervalL2) {f : ℝ → UnitIntervalL2}
    (hf : IntegrableOn f (Ioo t₁ t₂)) (N : ℕ) :
    ∫ t in Ioo t₁ t₂, ∑ j : Fin N, dirichletEigenvalue j.1 *
      ⟪mildHeatCurve t₁ y₀ f t, dirichletSineL2 j.1⟫_ℝ ^ 2 ≤
    (‖y₀‖ + ∫ τ in t₁..t₂, ‖f τ‖) ^ 2 := by
  let μ := volume.restrict (Ioo t₁ t₂)
  let V : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦
    WithLp.toLp 2 fun j : Fin N ↦ |⟪f τ, dirichletSineL2 j.1⟫_ℝ|
  have hV_norm : ∀ τ : ℝ, ‖V τ‖ ≤ ‖f τ‖ := fun τ ↦ by
    have hsq : ‖V τ‖ ^ 2 ≤ ‖f τ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [V, Real.norm_eq_abs, sq_abs]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ⟪f τ, dirichletSineL2 k⟫_ℝ ^ 2) N]
      exact ((summable_inner_dirichletSineL2_sq (f τ)).sum_le_tsum _ fun _ _ ↦ sq_nonneg
        _).trans_eq
        (norm_sq_eq_tsum_inner_dirichletSineL2 (f τ)).symm
    nlinarith [norm_nonneg (V τ), norm_nonneg (f τ)]
  have hV_int : Integrable V μ := hf.norm.mono' (by
    rw [show V = fun τ ↦ ∑ j : Fin N,
        ‖(innerSL ℝ (dirichletSineL2 j.1)) (f τ)‖ •
          EuclideanSpace.single j (1 : ℝ) from
      funext fun τ ↦ by ext j; simp [V, Pi.single_apply, real_inner_comm]]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      ((innerSL ℝ (dirichletSineL2 j.1)).continuous.norm.comp_aestronglyMeasurable
        hf.aestronglyMeasurable).smul_const _) (Filter.Eventually.of_forall hV_norm)
  have hmink : ∑ j : Fin N, (∫ τ in Ioo t₁ t₂, |⟪f τ, dirichletSineL2 j.1⟫_ℝ|) ^ 2 ≤
      (∫ τ in t₁..t₂, ‖f τ‖) ^ 2 := by
    have hnorm_int : ‖∫ τ, V τ ∂μ‖ ≤ ∫ τ in t₁..t₂, ‖f τ‖ := by
      refine (norm_integral_le_integral_norm V).trans ?_
      have hint_V : Integrable (fun τ ↦ ‖V τ‖) μ := hV_int.norm
      have hint_f : Integrable (fun τ ↦ ‖f τ‖) μ := hf.norm
      have hle_pt : ∀ τ, ‖V τ‖ ≤ ‖f τ‖ := hV_norm
      refine (integral_mono hint_V hint_f hle_pt).trans_eq ?_
      rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    have hsq : ‖∫ τ, V τ ∂μ‖ ^ 2 ≤ (∫ τ in t₁..t₂, ‖f τ‖) ^ 2 := by
      have hrhs_nn : 0 ≤ ∫ τ in t₁..t₂, ‖f τ‖ :=
        intervalIntegral.integral_nonneg (μ := volume) ht.le fun _ _ ↦ norm_nonneg _
      nlinarith [norm_nonneg (∫ τ, V τ ∂μ)]
    rw [EuclideanSpace.norm_sq_eq] at hsq; refine le_trans (le_of_eq ?_) hsq; congr 1; ext j
    let proj : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
      { toFun := fun x ↦ x.ofLp j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        cont := PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j }
    change (∫ τ, |⟪f τ, dirichletSineL2 j.1⟫_ℝ| ∂μ) ^ 2 = ‖(∫ τ, V τ ∂μ).ofLp j‖ ^ 2
    rw [show (∫ τ, V τ ∂μ).ofLp j = proj (∫ τ, V τ ∂μ) from rfl,
      ← proj.integral_comp_comm hV_int, Real.norm_eq_abs, sq_abs]; rfl
  let g : ℕ → ℝ → ℝ := fun k t ↦ dirichletEigenvalue k *
    ⟪mildHeatCurve t₁ y₀ f t, dirichletSineL2 k⟫_ℝ ^ 2
  have hg_int : ∀ k : ℕ, Integrable (g k) μ := fun k ↦ by
    rw [show g k = fun t ↦ dirichletEigenvalue k *
        ((innerSL ℝ (dirichletSineL2 k)) (mildHeatCurve t₁ y₀ f t)) ^ 2 from
      funext fun t ↦ by dsimp only [g]; rw [innerSL_apply_apply, real_inner_comm]]
    exact (continuous_const.continuousOn.mul
      (((innerSL ℝ (dirichletSineL2 k)).continuous.comp_continuousOn
        (continuousOn_mildHeatCurve y₀ hf)).pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_finsetSum _ fun j _ ↦ hg_int j.1]
  have hf_nn : 0 ≤ ∫ τ in t₁..t₂, ‖f τ‖ :=
    intervalIntegral.integral_nonneg (μ := volume) ht.le fun _ _ ↦ norm_nonneg _
  exact (((Finset.sum_le_sum fun j _ ↦ single_mode_l2_sq_bound ht y₀ hf j.1).trans_eq
    Finset.sum_add_distrib).trans (add_le_add
    ((Fin.sum_univ_eq_sum_range (fun k ↦ ⟪y₀, dirichletSineL2 k⟫_ℝ ^ 2) N).trans_le
      (((summable_inner_dirichletSineL2_sq y₀).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans_eq
        (norm_sq_eq_tsum_inner_dirichletSineL2 y₀).symm)) hmink)).trans
    (by nlinarith [norm_nonneg y₀])

private lemma mildHeatCurve_h10_regularity {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (y₀ : UnitIntervalL2) {f : ℝ → UnitIntervalL2}
    (hf : IntegrableOn f (Ioo t₁ t₂)) :
    ∃ yH1 : ℝ → UnitIntervalH10, MemLp yH1 2 (volume.restrict (Ioo t₁ t₂)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
        TauCeti.W1p.value (yH1 t : UnitIntervalH1) = mildHeatCurve t₁ y₀ f t) ∧
      ∫ τ in t₁..t₂, ‖TauCeti.W1p.gradient (yH1 τ : UnitIntervalH1)‖ ^ 2 ≤
        (‖y₀‖ + ∫ τ in t₁..t₂, ‖f τ‖) ^ 2 := by
  let y := mildHeatCurve t₁ y₀ f; let μ := volume.restrict (Ioo t₁ t₂)
  set B := ‖y₀‖ + ∫ τ in t₁..t₂, ‖f τ‖; have hB_nn : 0 ≤ B := add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg ht.le fun _ _ ↦ norm_nonneg _)
  let y_ext : ℝ → UnitIntervalL2 := fun t ↦ mildHeatCurve t₁ y₀ f (projIcc t₁ t₂ ht.le t)
  have hy_ext_cont : Continuous y_ext := (continuousOn_mildHeatCurve y₀ hf).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) (fun t ↦ (projIcc t₁ t₂ ht.le t).2)
  have hy_eq_ext : ∀ t ∈ Ioo t₁ t₂, y t = y_ext t := fun t ht_ioo ↦ by
    dsimp only [y, y_ext]
    rw [congrArg Subtype.val (projIcc_of_mem ht.le (Ioo_subset_Icc_self ht_ioo))]
  let g : ℕ → ℝ → ℝ := fun k t ↦ dirichletEigenvalue k * ⟪y_ext t, dirichletSineL2 k⟫_ℝ ^ 2
  have hg_cont : ∀ k : ℕ, Continuous (g k) := fun k ↦ by
    rw [show g k = fun t ↦ dirichletEigenvalue k *
        ((innerSL ℝ (dirichletSineL2 k)) (y_ext t)) ^ 2 from
        funext fun t ↦ by dsimp only [g]; rw [innerSL_apply_apply, real_inner_comm]]
    exact continuous_const.mul
      (((innerSL ℝ (dirichletSineL2 k)).continuous.comp hy_ext_cont).pow 2)
  let S_N : ℕ → ℝ → ℝ := fun N t ↦ ∑ j : Fin N, g j.1 t
  have hS_meas : ∀ N : ℕ, Measurable (fun t ↦ ENNReal.ofReal (S_N N t)) := fun N ↦
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun j _ ↦ (hg_cont j.1).measurable)
  have hS_mono : Monotone S_N := fun m n hmn t ↦ by
    dsimp only [S_N]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ g k t) m, Fin.sum_univ_eq_sum_range (fun k ↦ g k t) n]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun _ _ _ ↦ mul_nonneg (dirichletEigenvalue_pos _).le (sq_nonneg _)
  have hsup_le : ∫⁻ t, (⨆ N : ℕ, ENNReal.ofReal (S_N N t)) ∂μ ≤ ENNReal.ofReal (B ^ 2) :=
    (lintegral_iSup hS_meas fun m n hmn t ↦
      ENNReal.ofReal_le_ofReal (hS_mono hmn t)).trans_le (iSup_le fun N ↦ by
      have hint_S : Integrable (S_N N) μ := integrable_finsetSum _ fun j _ ↦
        (hg_cont j.1).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_S
        (Filter.Eventually.of_forall fun t ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (dirichletEigenvalue_pos j.1).le (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show ∫ t, S_N N t ∂μ = ∫ t in Ioo t₁ t₂, ∑ j : Fin N, dirichletEigenvalue j.1 *
            ⟪mildHeatCurve t₁ y₀ f t, dirichletSineL2 j.1⟫_ℝ ^ 2 from
        integral_congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_ioo
          dsimp only [S_N, g]; rw [← hy_eq_ext t ht_ioo])]
      exact partial_sum_dirichletEigenvalue_integral_le ht y₀ hf N)
  have hae_fin : ∀ᵐ t ∂μ, (⨆ N : ℕ, ENNReal.ofReal (S_N N t)) ≠ ⊤ :=
    (ae_lt_top' (Measurable.iSup hS_meas).aemeasurable
      (lt_of_le_of_lt hsup_le ENNReal.ofReal_lt_top).ne).mono fun _ h ↦ h.ne
  have hae_summable : ∀ᵐ t ∂μ, Summable (fun k : ℕ ↦ dirichletEigenvalue k *
        ⟪y t, dirichletSineL2 k⟫_ℝ ^ 2) := by
    filter_upwards [hae_fin, ae_restrict_mem measurableSet_Ioo] with t ht_fin ht_ioo
    rw [hy_eq_ext t ht_ioo]
    refine summable_of_sum_range_le (c := (⨆ M : ℕ, ENNReal.ofReal (S_N M t)).toReal)
      (fun k ↦ mul_nonneg (dirichletEigenvalue_pos k).le (sq_nonneg _)) fun N ↦ ?_
    have h1 := (ENNReal.ofReal_le_iff_le_toReal ht_fin).mp
      (le_iSup (fun M ↦ ENNReal.ofReal (S_N M t)) N)
    dsimp only [S_N, g] at h1
    rwa [Fin.sum_univ_eq_sum_range (fun k ↦ dirichletEigenvalue k *
      ⟪y_ext t, dirichletSineL2 k⟫_ℝ ^ 2) N] at h1
  classical
  let yH1 : ℝ → UnitIntervalH10 := fun t ↦ if h : Summable (fun k : ℕ ↦ dirichletEigenvalue k *
        ⟪y t, dirichletSineL2 k⟫_ℝ ^ 2) then
      spectralH10 (fun k ↦ ⟪y t, dirichletSineL2 k⟫_ℝ) else 0
  have hyH1_val : ∀ᵐ t ∂μ, TauCeti.W1p.value (yH1 t : UnitIntervalH1) = y t := by
    filter_upwards [hae_summable] with t ht_sum
    dsimp only [yH1]; rw [dite_eq_left_iff.mpr fun h ↦ absurd ht_sum h]
    exact value_spectralH10_eq_of_inner ht_sum fun _ ↦ rfl
  have hyH1_grad_sq : ∀ᵐ t ∂μ, ‖TauCeti.W1p.gradient (yH1 t : UnitIntervalH1)‖ ^ 2 =
      ∑' k : ℕ, dirichletEigenvalue k * ⟪y t, dirichletSineL2 k⟫_ℝ ^ 2 := by
    filter_upwards [hae_summable] with t ht_sum
    dsimp only [yH1]; rw [dite_eq_left_iff.mpr fun h ↦ absurd ht_sum h]
    exact norm_gradient_sq_spectralH10 ht_sum fun _ ↦ rfl
  have hcongr : (fun t ↦ ENNReal.ofReal (‖TauCeti.W1p.gradient (yH1 t : UnitIntervalH1)‖ ^ 2))
      =ᵐ[μ] fun t ↦ ⨆ N : ℕ, ENNReal.ofReal (S_N N t) := by
    filter_upwards [hyH1_grad_sq, hae_summable, ae_restrict_mem measurableSet_Ioo] with
      t hgrad ht_sum ht_ioo
    rw [hgrad, hy_eq_ext t ht_ioo]
    have hsum_ext : Summable (fun k : ℕ ↦ g k t) := by
      dsimp only [g]; rw [← hy_eq_ext t ht_ioo]; exact ht_sum
    exact tendsto_nhds_unique (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((hsum_ext.hasSum.tendsto_sum_nat).congr fun N ↦ by
          dsimp only [S_N]; rw [Fin.sum_univ_eq_sum_range (fun k ↦ g k t) N]))
      (tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal (hS_mono hmn t))
  have hgrad_lint : ∫⁻ t, ENNReal.ofReal (‖TauCeti.W1p.gradient (yH1 t : UnitIntervalH1)‖ ^ 2) ∂μ
    ≤ ENNReal.ofReal (B ^ 2) := (lintegral_congr_ae hcongr).trans_le hsup_le
  refine ⟨yH1, ?_, hyH1_val, ?_⟩
  · rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (aestronglyMeasurable_of_tendsto_ae (f := fun N t ↦ ∑ j : Fin N,
        ⟪y_ext t, dirichletSineL2 j.1⟫_ℝ • dirichletSineH10 j.1) atTop
        (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ by
          rw [show (fun t ↦ ⟪y_ext t, dirichletSineL2 j.1⟫_ℝ • dirichletSineH10 j.1)
            = fun t ↦ ((innerSL ℝ (dirichletSineL2 j.1)) (y_ext t)) •
                dirichletSineH10 j.1 from funext fun t ↦ by
                  rw [innerSL_apply_apply, real_inner_comm]]
          exact (((innerSL ℝ (dirichletSineL2 j.1)).continuous.comp
            hy_ext_cont).aestronglyMeasurable).smul_const _) (by
          filter_upwards [hae_summable, ae_restrict_mem measurableSet_Ioo] with t ht_sum ht_ioo
          dsimp only [yH1]; rw [dite_eq_left_iff.mpr fun h ↦ absurd ht_sum h]
          refine ((summable_dirichletSineH10Normed_smul
            (summable_spectralH10_coeff_sq ht_sum)).hasSum.tendsto_sum_nat).congr fun N ↦ ?_
          rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hpos : 0 < 1 + dirichletEigenvalue j.1 := by linarith [dirichletEigenvalue_pos j.1]
          dsimp only [dirichletSineH10Normed]; rw [hy_eq_ext t ht_ioo, smul_smul]; congr 1
          field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)])), ENNReal.toReal_ofNat]
    exact (lintegral_mono fun t ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 + 1 / Real.pi ^ 2)]
      exact ENNReal.ofReal_le_ofReal
        (norm_unitIntervalH10_sq_le_mul_norm_gradient_sq (yH1 t))).trans_lt <|
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans_lt <|
        (mul_le_mul_of_nonneg_left hgrad_lint (by positivity)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  · rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
      ← ENNReal.ofReal_le_ofReal_iff (sq_nonneg B), ofReal_integral_eq_lintegral_ofReal
        ⟨((Measurable.iSup hS_meas).ennreal_toReal.aestronglyMeasurable).congr
          (hcongr.mono fun t ht_eq ↦ by
            dsimp only at ht_eq ⊢; rw [← ht_eq, ENNReal.toReal_ofReal (sq_nonneg _)]),
          by rw [HasFiniteIntegral,
                show (fun t ↦ ‖‖TauCeti.W1p.gradient (yH1 t : UnitIntervalH1)‖ ^ 2‖ₑ) =
                  fun t ↦ ENNReal.ofReal (‖TauCeti.W1p.gradient (yH1 t : UnitIntervalH1)‖ ^ 2)
                    from
                  funext fun t ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
             exact lt_of_le_of_lt hgrad_lint ENNReal.ofReal_lt_top⟩
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hgrad_lint

/-- Quantitative `C([t₁, t₂]; L^2(0, 1))` and `L^2(t₁, t₂; H^1_0(0, 1))` energy estimate
(Appendix A.1, Lemma A.1, estimate `(A.2)`) for mild solutions of `y_t - y_{xx} = f`. -/
theorem dirichletHeatMildSolOn_norm_bounds {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    {y₀ : UnitIntervalL2} {f y : ℝ → UnitIntervalL2}
    (hf : IntegrableOn f (Ioo t₁ t₂)) (hsol : IsDirichletHeatMildSolOn t₁ t₂ y₀ f y) :
    (∀ t ∈ Icc t₁ t₂, ‖y t‖ ≤ ‖y₀‖ + ∫ τ in t₁..t, ‖f τ‖) ∧
      ∃ yH1 : ℝ → UnitIntervalH10, MemLp yH1 2 (volume.restrict (Ioo t₁ t₂)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), TauCeti.W1p.value (yH1 t : UnitIntervalH1) = y t) ∧
        ∫ τ in t₁..t₂, ‖TauCeti.W1p.gradient (yH1 τ : UnitIntervalH1)‖ ^ 2 ≤
          (‖y₀‖ + ∫ τ in t₁..t₂, ‖f τ‖) ^ 2 := by
  have hy_eq : Set.EqOn y (mildHeatCurve t₁ y₀ f) (Icc t₁ t₂) :=
    ((isDirichletHeatMildSolOn_def _ _ _ _ _).mp hsol).2.1
  obtain ⟨yH1, hyH1_memLp, hyH1_val, hgrad_int_le⟩ := mildHeatCurve_h10_regularity ht y₀ hf
  refine ⟨fun t ht_icc ↦ by rw [hy_eq ht_icc]; exact norm_mildHeatCurve_le y₀ hf ht_icc,
    yH1, hyH1_memLp, ?_, hgrad_int_le⟩
  filter_upwards [hyH1_val, ae_restrict_mem measurableSet_Ioo] with t ht_val ht_ioo
  rw [ht_val, hy_eq (Ioo_subset_Icc_self ht_ioo)]

/-- Existence and uniqueness on `[t₁, t₂]` (Appendix A.1, Lemma A.1) of the mild solution
`y ∈ C([t₁, t₂]; L^2(0, 1)) ∩ L^2(t₁, t₂; H^1_0(0, 1))` of `y_t - y_{xx} = f`. -/
theorem existsUnique_dirichletHeatMildSolOn {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (y₀ : UnitIntervalL2) {f : ℝ → UnitIntervalL2}
    (hf : IntegrableOn f (Ioo t₁ t₂)) :
    ∃ y : ℝ → UnitIntervalL2, IsDirichletHeatMildSolOn t₁ t₂ y₀ f y ∧
      ∀ y', IsDirichletHeatMildSolOn t₁ t₂ y₀ f y' → Set.EqOn y' y (Icc t₁ t₂) := by
  obtain ⟨yH1, hyH1_mem, hyH1_val, _⟩ := mildHeatCurve_h10_regularity ht y₀ hf
  exact ⟨mildHeatCurve t₁ y₀ f, (isDirichletHeatMildSolOn_def t₁ t₂ y₀ f _).mpr
    ⟨continuousOn_mildHeatCurve y₀ hf, fun _ _ ↦ rfl, ⟨yH1, hyH1_mem, hyH1_val⟩⟩,
    fun y' hy' t ht_icc ↦ ((isDirichletHeatMildSolOn_def _ _ _ _ _).mp hy').2.1 t ht_icc⟩

/-! ### Section 4: Boundary Shift Equivalence (`w = y - \mathcal{D} a`) -/

private lemma intervalIntegral_exp_mul_add_control {t₁ t₂ t : ℝ} (ht : t ∈ Icc t₁ t₂)
    {a u : ℝ → ℝ} (ha_cont : ContinuousOn a (Icc t₁ t₂))
    (hu_int : IntervalIntegrable u volume t₁ t₂)
    (ha_eq : ∀ s ∈ Icc t₁ t₂,
      a s = a t₁ + ∫ τ in t₁..s, ((1 - Real.pi ^ 2 / 4) * a τ + u τ)) (lam : ℝ) :
    ∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * (a τ + u τ) =
      a t - Real.exp (-(t - t₁) * lam) * a t₁ -
        (lam - Real.pi ^ 2 / 4) * ∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * a τ := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · simp
  · set g : ℝ → ℝ := fun τ ↦ (1 - Real.pi ^ 2 / 4) * a τ + u τ
    let μ := volume.restrict (Ioo t₁ t); have : IsFiniteMeasure μ := ⟨by simp [μ,
      Real.volume_Ioo]⟩
    have hu_sub : IntervalIntegrable u volume t₁ t := hu_int.mono_set
      (by rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2)
    have hint_a : IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * lam) * a τ) volume t₁ t :=
      ((Continuous.continuousOn (by fun_prop)).mul
        (ha_cont.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc hlt.le
    have hint_u : IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * lam) * u τ) volume t₁ t :=
      hu_sub.continuousOn_mul (Continuous.continuousOn (by fun_prop))
    have hg_int : Integrable g μ := (((ha_cont.const_mul (1 - Real.pi ^ 2 / 4)).mono
        (Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self).add
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp hu_sub)
    have hftc : ∀ r ∈ Icc t₁ t,
        ∫ s in r..t, lam * Real.exp (-(t - s) * lam) = 1 - Real.exp (-(t - r) * lam) := fun r _ ↦
          by
      have hder : ∀ s ∈ uIcc r t, HasDerivAt (fun x ↦ Real.exp (-(t - x) * lam))
          (lam * Real.exp (-(t - s) * lam)) s := fun s _ ↦ by
        rw [show (fun x ↦ Real.exp (-(t - x) * lam)) = fun x ↦ Real.exp (x * lam - t * lam) from
          funext fun x ↦ by congr 1; ring]
        exact ((((hasDerivAt_id' s).mul_const lam).sub_const (t * lam)).exp).congr_deriv
          (by rw [show s * lam - t * lam = -(t - s) * lam by ring]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((by fun_prop : Continuous fun x ↦ lam * Real.exp (-(t - x) * lam)).intervalIntegrable r
          t)]
      simp
    let F : ℝ × ℝ → ℝ := Function.uncurry
      fun s τ ↦ if τ < s then lam * Real.exp (-(t - s) * lam) * g τ else 0
    have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
      (((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          lam * Real.exp (-(t - p.1) * lam)).aestronglyMeasurable).mul
        (hg_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).indicator
        (measurableSet_lt measurable_snd measurable_fst) |>.congr
        (Filter.Eventually.of_forall fun p ↦ by
          by_cases h : p.2 < p.1 <;> simp [F, Function.uncurry, Set.indicator, h])
    have hF_int : Integrable F (μ.prod μ) := integrable_prod_of_bound_snd hF_meas
        (hg_int.norm.const_mul (|lam| * Real.exp (|lam| * (t - t₁)))) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs τ
          dsimp only [F, Function.uncurry]; split_ifs with hτs
          · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
            have hexp_le : Real.exp (-(t - s) * lam) ≤ Real.exp (|lam| * (t - t₁)) :=
              Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
                rw [abs_mul, abs_neg, mul_comm, abs_of_pos (sub_pos.mpr hs.2)]
                exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) (abs_nonneg _))
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)) (norm_nonneg _)
          · rw [norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _))
    have hlhs : ∫ s, ∫ τ, F (s, τ) ∂μ ∂μ = lam * (∫ s in t₁..t, Real.exp (-(t - s) * lam) * a s) -
        a t₁ * (1 - Real.exp (-(t - t₁) * lam)) := by
      have hcongr : ∫ s, ∫ τ, F (s, τ) ∂μ ∂μ =
          ∫ s in t₁..t, lam * Real.exp (-(t - s) * lam) * (a s - a t₁) := by
        rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [show ∫ τ, F (s, τ) ∂μ = ∫ τ in Ioo t₁ s, lam * Real.exp (-(t - s) * lam) * g τ by
              rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
              congr 1; ext τ; by_cases hτs : τ < s
              · by_cases h1 : t₁ < τ <;> simp [F, hτs, h1, hτs.trans hs.2]
              · simp [F, hτs], integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hs.1.le,
          ha_eq s (Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht.2 hs))]; ring
      rw [hcongr, show (fun s ↦ lam * Real.exp (-(t - s) * lam) * (a s - a t₁)) =
          fun s ↦ lam * (Real.exp (-(t - s) * lam) * a s) -
            a t₁ * (lam * Real.exp (-(t - s) * lam)) from funext fun s ↦ by ring,
        intervalIntegral.integral_sub (hint_a.const_mul lam)
          ((by fun_prop : Continuous fun s ↦ lam * Real.exp (-(t - s) * lam)).intervalIntegrable
            t₁ t |>.const_mul (a t₁)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hftc t₁ (left_mem_Icc.mpr hlt.le)]
    have hrhs : ∫ τ, ∫ s, F (s, τ) ∂μ ∂μ = (a t - a t₁) -
        (1 - Real.pi ^ 2 / 4) * (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * a τ) -
        ∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * u τ := by
      have hcongr : ∫ τ, ∫ s, F (s, τ) ∂μ ∂μ =
          ∫ τ in t₁..t, (1 - Real.exp (-(t - τ) * lam)) * g τ := by
        rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [show ∫ s, F (s, τ) ∂μ = ∫ s in Ioo τ t, lam * Real.exp (-(t - s) * lam) * g τ by
              rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
              congr 1; ext s; by_cases hτs : τ < s
              · by_cases h2 : s < t <;> simp [F, hτs, h2, hτ.1.trans hτs]
              · simp [F, hτs], integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hτ.2.le, hftc τ (Ioo_subset_Icc_self hτ)]
      have hg_split : (fun τ ↦ (1 - Real.exp (-(t - τ) * lam)) * g τ) =
          fun τ ↦ g τ - ((1 - Real.pi ^ 2 / 4) * (Real.exp (-(t - τ) * lam) * a τ) +
            Real.exp (-(t - τ) * lam) * u τ) := funext fun τ ↦ by dsimp only [g]; ring
      have hg_ii := (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mpr hg_int
      rw [hcongr, hg_split, intervalIntegral.integral_sub hg_ii ((hint_a.const_mul _).add hint_u),
        intervalIntegral.integral_add (hint_a.const_mul _) hint_u,
        intervalIntegral.integral_const_mul]
      linarith [ha_eq t ht]
    have hswap := integral_integral_swap hF_int
    rw [show (fun τ ↦ Real.exp (-(t - τ) * lam) * (a τ + u τ)) =
        fun τ ↦ Real.exp (-(t - τ) * lam) * a τ + Real.exp (-(t - τ) * lam) * u τ from
        funext fun τ ↦ by ring, intervalIntegral.integral_add hint_a hint_u]
    dsimp only [F, Function.uncurry] at hlhs hrhs; linarith

private lemma integrableOn_cubicNemytskiiL2_of_h10_lift {t₁ t₂ : ℝ}
    {ya : ℝ → StateSpaceH} (hy_cont : ContinuousOn ya (Icc t₁ t₂))
    (hw_reg : ∃ wH1 : ℝ → UnitIntervalH10, MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
        TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (ya t).fst - boundaryLiftOp (ya t).snd) :
    IntegrableOn (fun τ ↦ cubicNemytskiiL2 (ya τ).fst) (Ioo t₁ t₂) := by
  let μ := volume.restrict (Ioo t₁ t₂); obtain ⟨wH1, hw_mem, hw_val⟩ := hw_reg
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  have hy_fst_cont : ContinuousOn (fun t ↦ (ya t).fst) (Icc t₁ t₂) :=
    continuous_fst.comp_continuousOn (eqv.continuous.comp_continuousOn hy_cont)
  have hy_snd_cont : ContinuousOn (fun t ↦ (ya t).snd) (Icc t₁ t₂) :=
    continuous_snd.comp_continuousOn (eqv.continuous.comp_continuousOn hy_cont)
  let yH1 : ℝ → UnitIntervalH1 := fun τ ↦ (wH1 τ : UnitIntervalH1) + (ya τ).snd •
    boundaryProfileH1
  have hyH1_mem : MemLp yH1 2 μ := by
    have h2_cont := hy_snd_cont.smul (continuousOn_const (c := boundaryProfileH1))
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn h2_cont
    exact (MemLp.of_le (g := wH1) hw_mem
      (continuous_subtype_val.comp_aestronglyMeasurable hw_mem.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)).add
      (MemLp.of_bound (h2_cont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) M₂
        (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦ hM₂ τ (Ioo_subset_Icc_self hτ)))
  have hyH1_val : ∀ᵐ τ ∂μ, TauCeti.W1p.value (yH1 τ) = (ya τ).fst := by
    filter_upwards [hw_val] with τ hτ; dsimp only [yH1]
    rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, hτ, value_boundaryProfileH1, boundaryLiftOp_apply, sub_add_cancel]
  have hΦ_cont : Continuous (fun u : UnitIntervalH1 ↦ cubicNemytskiiL2 (TauCeti.W1p.value u)) := by
    rw [Metric.continuous_iff]; intro u₀ ε hε
    set C : ℝ := (3 / 2 : ℝ) * ((Real.sqrt 2 * (‖u₀‖ + 1)) ^ 2 + (Real.sqrt 2 * ‖u₀‖) ^ 2) + 1
    refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε (by positivity)), fun u hu ↦ ?_⟩
    rw [dist_eq_norm] at hu ⊢
    have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by
      linarith [norm_sub_norm_le u u₀, hu.trans_le (min_le_left _ _)]
    have hae : ∀ (v : UnitIntervalH1) (R : ℝ), ‖v‖ ≤ R →
        ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), |TauCeti.W1p.value v x| ≤ Real.sqrt 2 * R := by
      intro v R hR
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v] with x hx
      rw [hx]; simpa only [sub_zero, TauCeti.sobolevIntervalConst_one] using
        (TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst zero_lt_one v
          (projIcc 0 1 zero_le_one x)).trans (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _))
    have hval_le : ‖TauCeti.W1p.value u - TauCeti.W1p.value u₀‖ ≤ ‖u - u₀‖ := by
      rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
        ← map_sub, TauCeti.W1p.valueL_apply]
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg ‖TauCeti.W1p.gradient (u - u₀)‖]
    exact (((norm_cubicNemytskiiL2_sub_le_of_ae_abs_le (hae u _ hu_norm) (hae u₀ _ le_rfl)).trans
      (mul_le_mul_of_nonneg_left hval_le (by positivity))).trans
      (by dsimp only [C]; nlinarith [norm_nonneg (u - u₀)])).trans_lt
      ((mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) (by positivity)).trans_eq
        (mul_div_cancel₀ ε (by positivity)))
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_fst_cont
  refine ((by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hyH1_mem.integrable_norm_rpow (by norm_num) (by norm_num) :
      Integrable (fun τ ↦ ‖yH1 τ‖ ^ 2) μ).const_mul (2 * max My 0)).mono'
    ((hΦ_cont.comp_aestronglyMeasurable hyH1_mem.aestronglyMeasurable).congr
      (hyH1_val.mono fun τ hτ ↦ by dsimp only; rw [hτ])) ?_
  filter_upwards [hyH1_val, ae_restrict_mem measurableSet_Ioo] with τ hτ ht_ioo
  have hcb := (memLp_cube_of_unitIntervalH1 (yH1 τ)).2; rw [hτ] at hcb
  exact hcb.trans ((mul_le_mul_of_nonneg_left ((hMy τ (Ioo_subset_Icc_self ht_ioo)).trans
    (le_max_left _ _)) (by positivity)).trans_eq (by ring))

/-- Boundary shift equivalence `w(t) = y(t) - \mathcal{D} a(t)` between boundary-coupled
Allen–Cahn transposition mild solutions `(y, a)` and homogeneous-boundary shifted mild solutions
`(w, a)` on `[t₁, t₂]`. -/
theorem isAllenCahnMildSolOn_iff_isShiftedMildSolOn {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (ya₀ : StateSpaceH) (u : ℝ → ℝ) (ya : ℝ → StateSpaceH) :
    IsAllenCahnMildSolOn t₁ t₂ ya₀ u ya ↔
      IsShiftedMildSolOn t₁ t₂ (toShiftedStateH ya₀) u (fun t ↦ toShiftedStateH (ya t)) := by
  let wa₀ := toShiftedStateH ya₀; let wa : ℝ → StateSpaceH := fun t ↦ toShiftedStateH (ya t)
  have hwa₀_fst : wa₀.fst = ya₀.fst - boundaryLiftOp ya₀.snd := by simp [wa₀,
    toShiftedStateH_apply]
  have hwa₀_snd : wa₀.snd = ya₀.snd := by simp [wa₀, toShiftedStateH_apply]
  have hwa_fst : ∀ t, (wa t).fst = (ya t).fst - boundaryLiftOp (ya t).snd := fun t ↦ by
    simp [wa, toShiftedStateH_apply]
  have hwa_snd : ∀ t, (wa t).snd = (ya t).snd := fun t ↦ by simp [wa, toShiftedStateH_apply]
  have hcube_arg : ∀ τ, boundaryLiftOp (wa τ).snd + (wa τ).fst = (ya τ).fst := fun τ ↦ by
    rw [hwa_snd, hwa_fst, add_sub_cancel]
  have hcont_iff : ContinuousOn ya (Icc t₁ t₂) ↔ ContinuousOn wa (Icc t₁ t₂) :=
    ⟨fun h ↦ toShiftedStateH.continuous.comp_continuousOn h,
      fun h ↦ (toShiftedStateH.symm.continuous.comp_continuousOn h).congr
        fun t _ ↦ (toShiftedStateH.symm_apply_apply (ya t)).symm⟩
  let eqv := WithLp.prodContinuousLinearEquiv 1 ℝ UnitIntervalL2 ℝ
  have hfst_cont : ∀ {zb : ℝ → StateSpaceH}, ContinuousOn zb (Icc t₁ t₂) →
      ContinuousOn (fun t ↦ (zb t).fst) (Icc t₁ t₂) := fun h ↦
    continuous_fst.comp_continuousOn (eqv.continuous.comp_continuousOn h)
  let fy : ℝ → UnitIntervalL2 := fun τ ↦ (ya τ).fst - cubicNemytskiiL2 (ya τ).fst
  let fw : ℝ → UnitIntervalL2 := fun τ ↦
    (wa τ).fst - boundaryLiftOp (u τ) - cubicNemytskiiL2 (boundaryLiftOp (wa τ).snd + (wa τ).fst)
  have hmodal_iff : ∀ (hy_cont : ContinuousOn ya (Icc t₁ t₂))
      (hu_int : IntervalIntegrable u volume t₁ t₂)
      (ha_eq : ∀ t ∈ Icc t₁ t₂,
        (ya t).snd = ya₀.snd + ∫ τ in t₁..t, ((1 - Real.pi ^ 2 / 4) * (ya τ).snd + u τ))
      (hw_reg : ∃ wH1 : ℝ → UnitIntervalH10, MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
          TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (ya t).fst - boundaryLiftOp (ya t).snd),
      IsInhomogHeatTranspositionSolOn t₁ t₂ ya₀.fst (fun τ ↦ (ya τ).snd) 0 fy
        (fun t ↦ (ya t).fst) ↔
      IsDirichletHeatMildSolOn t₁ t₂ wa₀.fst fw (fun t ↦ (wa t).fst) := by
    intro hy_cont hu_int ha_eq hw_reg
    have hy_snd_cont : ContinuousOn (fun t ↦ (ya t).snd) (Icc t₁ t₂) :=
      continuous_snd.comp_continuousOn (eqv.continuous.comp_continuousOn hy_cont)
    have hcube_int := integrableOn_cubicNemytskiiL2_of_h10_lift hy_cont hw_reg
    have hfy_int : IntegrableOn fy (Ioo t₁ t₂) :=
      ((hfst_cont hy_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self).sub hcube_int
    have hfw_int : IntegrableOn fw (Ioo t₁ t₂) := by
      rw [show fw = fun τ ↦ (wa τ).fst - boundaryLiftOp (u τ) - cubicNemytskiiL2 (ya τ).fst from
        funext fun τ ↦ by dsimp only [fw]; rw [hcube_arg]]
      exact (((hfst_cont (hcont_iff.mp hy_cont)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).sub
        (boundaryLiftOp.integrable_comp
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp hu_int))).sub hcube_int
    have ha_init : (ya t₁).snd = ya₀.snd := by simpa using ha_eq t₁ (left_mem_Icc.mpr hle)
    have hmode_equiv : ∀ t ∈ Icc t₁ t₂, ∀ k : ℕ, (⟪(ya t).fst, dirichletSineL2 k⟫_ℝ =
          Real.exp (-(t - t₁) * dirichletEigenvalue k) * ⟪ya₀.fst, dirichletSineL2 k⟫_ℝ +
            ∫ τ in t₁..t, Real.exp (-(t - τ) * dirichletEigenvalue k) *
              (⟪fy τ, dirichletSineL2 k⟫_ℝ + Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) *
                  ((ya τ).snd - (-1 : ℝ) ^ (k + 1) * 0))) ↔ (⟪(wa t).fst, dirichletSineL2 k⟫_ℝ =
          Real.exp (-(t - t₁) * dirichletEigenvalue k) * ⟪wa₀.fst, dirichletSineL2 k⟫_ℝ +
            ∫ τ in t₁..t, Real.exp (-(t - τ) * dirichletEigenvalue k) *
              ⟪fw τ, dirichletSineL2 k⟫_ℝ) := fun t ht k ↦ by
      set φ := dirichletSineL2 k; set lam := dirichletEigenvalue k; set ψ := boundaryProfileL2
      have hibp := intervalIntegral_exp_mul_add_control ht hy_snd_cont hu_int
        (fun s hs ↦ by rw [ha_init]; exact ha_eq s hs) lam
      have hLHS : ⟪(wa t).fst, φ⟫_ℝ = ⟪(ya t).fst, φ⟫_ℝ - (ya t).snd * ⟪ψ, φ⟫_ℝ := by
        simp [hwa_fst, boundaryLiftOp_apply, inner_sub_left, inner_smul_left, ψ]
      have hINIT : Real.exp (-(t - t₁) * lam) * ⟪wa₀.fst, φ⟫_ℝ =
          Real.exp (-(t - t₁) * lam) * ⟪ya₀.fst, φ⟫_ℝ -
            (Real.exp (-(t - t₁) * lam) * ya₀.snd) * ⟪ψ, φ⟫_ℝ := by
        simp [hwa₀_fst, boundaryLiftOp_apply, inner_sub_left, inner_smul_left, ψ]; ring
      have hint1 : IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * lam) * ⟪fy τ, φ⟫_ℝ)
          volume t₁ t := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
        have hinner_int : IntegrableOn (fun τ ↦ ⟪fy τ, φ⟫_ℝ) (Ioo t₁ t) := by
          rw [show (fun τ ↦ ⟪fy τ, φ⟫_ℝ) = fun τ ↦ (innerSL ℝ φ) (fy τ) from
            funext fun τ ↦ by rw [innerSL_apply_apply, real_inner_comm]]
          exact (innerSL ℝ φ).integrable_comp (hfy_int.mono_set (Ioo_subset_Ioo_right ht.2))
        refine hinner_int.norm.mono'
          (((by fun_prop : Continuous fun τ ↦ Real.exp (-(t - τ) * lam)).aestronglyMeasurable).mul
            hinner_int.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
          (by nlinarith [(dirichletEigenvalue_pos k).le, sub_nonneg.mpr hτ.2.le]))
          (norm_nonneg _)).trans_eq (one_mul _)
      have hint_a :
          IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * lam) * (ya τ).snd) volume t₁ t :=
        ((Continuous.continuousOn (by fun_prop)).mul
          (hy_snd_cont.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
      have hint2 : IntervalIntegrable (fun τ ↦ Real.exp (-(t - τ) * lam) *
          (((ya τ).snd + u τ) * ⟪ψ, φ⟫_ℝ)) volume t₁ t := by
        have hsum_int :=
          (hy_snd_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1 |>.add
            (hu_int.mono_set (by
              rw [uIcc_of_le ht.1, uIcc_of_le hle]; exact Icc_subset_Icc_right ht.2))
        rw [show (fun τ ↦ Real.exp (-(t - τ) * lam) * (((ya τ).snd + u τ) * ⟪ψ, φ⟫_ℝ)) =
            fun τ ↦ (Real.exp (-(t - τ) * lam) * ((ya τ).snd + u τ)) * ⟪ψ, φ⟫_ℝ from
            funext fun τ ↦ by ring]
        exact (hsum_int.continuousOn_mul (Continuous.continuousOn (by fun_prop))).mul_const _
      have hINT_w : ∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * ⟪fw τ, φ⟫_ℝ =
          (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * ⟪fy τ, φ⟫_ℝ) -
            (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * ((ya τ).snd + u τ)) * ⟪ψ, φ⟫_ℝ := by
        rw [show (fun τ ↦ Real.exp (-(t - τ) * lam) * ⟪fw τ, φ⟫_ℝ) =
            fun τ ↦ Real.exp (-(t - τ) * lam) * ⟪fy τ, φ⟫_ℝ -
              Real.exp (-(t - τ) * lam) * (((ya τ).snd + u τ) * ⟪ψ, φ⟫_ℝ) from funext fun τ ↦ by
              have hvec : fw τ = fy τ - ((ya τ).snd + u τ) • ψ := by
                dsimp only [fw, fy]
                rw [hcube_arg, hwa_fst, boundaryLiftOp_apply, boundaryLiftOp_apply, add_smul]
                abel
              simp [hvec, inner_sub_left, inner_smul_left]; ring,
          intervalIntegral.integral_sub hint1 hint2]
        congr 1; rw [show (fun τ ↦ Real.exp (-(t - τ) * lam) * (((ya τ).snd + u τ) * ⟪ψ, φ⟫_ℝ)) =
            fun τ ↦ (Real.exp (-(t - τ) * lam) * ((ya τ).snd + u τ)) * ⟪ψ, φ⟫_ℝ from
            funext fun τ ↦ by ring, intervalIntegral.integral_mul_const]
      have hINT_y : ∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * (⟪fy τ, φ⟫_ℝ +
              Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * ((ya τ).snd - (-1 : ℝ) ^ (k + 1) * 0)) =
          (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * ⟪fy τ, φ⟫_ℝ) +
            (lam - Real.pi ^ 2 / 4) * (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * (ya τ).snd) *
              ⟪ψ, φ⟫_ℝ := by
        rw [show (fun τ ↦ Real.exp (-(t - τ) * lam) * (⟪fy τ, φ⟫_ℝ +
            Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi) * ((ya τ).snd - (-1 : ℝ) ^ (k + 1) * 0))) =
          fun τ ↦ Real.exp (-(t - τ) * lam) * ⟪fy τ, φ⟫_ℝ +
            (Real.exp (-(t - τ) * lam) * (ya τ).snd) *
              (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi)) from funext fun τ ↦ by ring,
          intervalIntegral.integral_add hint1
            (hint_a.mul_const (Real.sqrt 2 * (((k : ℝ) + 1) * Real.pi))),
          intervalIntegral.integral_mul_const,
          ← eigenvalue_sub_pi_sq_div_four_mul_inner_boundaryProfile k]
        ring
      have hmul_ibp : (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * ((ya τ).snd + u τ)) * ⟪ψ, φ⟫_ℝ =
          (ya t).snd * ⟪ψ, φ⟫_ℝ - (Real.exp (-(t - t₁) * lam) * ya₀.snd) * ⟪ψ, φ⟫_ℝ -
            (lam - Real.pi ^ 2 / 4) * (∫ τ in t₁..t, Real.exp (-(t - τ) * lam) * (ya τ).snd) *
              ⟪ψ, φ⟫_ℝ := by rw [hibp, ha_init, sub_mul, sub_mul]
      constructor <;> intro h <;> linarith [h, hLHS, hINIT, hINT_w, hINT_y, hmul_ibp]
    constructor
    · intro htrans
      obtain ⟨_, htrans_k⟩ := (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mp htrans
      refine (isDirichletHeatMildSolOn_def _ _ _ _ _).mpr
        ⟨hfst_cont (hcont_iff.mp hy_cont), fun t ht ↦ ?_, ?_⟩
      · refine dirichletSineBasis.repr.injective (lp.ext (funext fun k ↦ ?_))
        rw [dirichletSineBasis_repr_apply, dirichletSineBasis_repr_apply]
        change ⟪dirichletSineL2 k, (wa t).fst⟫_ℝ =
          ⟪dirichletSineL2 k, mildHeatCurve t₁ wa₀.fst fw t⟫_ℝ
        rw [real_inner_comm (WithLp.fst (wa t)) (dirichletSineL2 k),
          real_inner_comm (mildHeatCurve t₁ (WithLp.fst wa₀) fw t) (dirichletSineL2 k),
          inner_mildHeatCurve_dirichletSineL2 wa₀.fst hfw_int ht k]
        exact (hmode_equiv t ht k).mp (htrans_k t ht k)
      · obtain ⟨wH1, hw_mem, hw_val⟩ := hw_reg
        exact ⟨wH1, hw_mem, hw_val.mono fun t ht_val ↦ by rwa [hwa_fst]⟩
    · intro hmild
      obtain ⟨_, hmild_eq, _⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hmild
      refine (isInhomogHeatTranspositionSolOn_def _ _ _ _ _ _ _).mpr
        ⟨hfst_cont hy_cont, fun t ht k ↦ (hmode_equiv t ht k).mpr ?_⟩
      rw [← inner_mildHeatCurve_dirichletSineL2 wa₀.fst hfw_int ht k]
      exact congrArg (fun z : UnitIntervalL2 ↦ ⟪z, dirichletSineL2 k⟫_ℝ) (hmild_eq t ht)
  rw [isAllenCahnMildSolOn_def, isShiftedMildSolOn_def]; constructor
  · rintro ⟨hy_cont, hu_int, ha_eq, htrans, hw_reg⟩
    refine ⟨hcont_iff.mp hy_cont, hu_int, fun t ht ↦ ?_,
      (hmodal_iff hy_cont hu_int ha_eq hw_reg).mp htrans⟩
    rw [hwa_snd, hwa₀_snd]
    change (ya t).snd = ya₀.snd + ∫ τ in t₁..t, ((1 - Real.pi ^ 2 / 4) * (wa τ).snd + u τ)
    simp_rw [hwa_snd]; exact ha_eq t ht
  · rintro ⟨hw_cont, hu_int, ha_eq, hmild⟩
    have hy_cont : ContinuousOn ya (Icc t₁ t₂) := hcont_iff.mpr hw_cont
    have ha_eq' : ∀ t ∈ Icc t₁ t₂,
        (ya t).snd = ya₀.snd + ∫ τ in t₁..t, ((1 - Real.pi ^ 2 / 4) * (ya τ).snd + u τ) :=
      fun t ht ↦ by simpa only [toShiftedStateH_apply, WithLp.toLp_snd] using ha_eq t ht
    obtain ⟨_, _, wH1, hw_mem, hw_val⟩ := (isDirichletHeatMildSolOn_def _ _ _ _ _).mp hmild
    have hw_reg : ∃ wH1 : ℝ → UnitIntervalH10, MemLp wH1 2 (volume.restrict (Ioo t₁ t₂)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
          TauCeti.W1p.value (wH1 t : UnitIntervalH1) = (ya t).fst - boundaryLiftOp (ya t).snd :=
      ⟨wH1, hw_mem, hw_val.mono fun t ht_val ↦ by rwa [hwa_fst] at ht_val⟩
    exact ⟨hy_cont, hu_int, ha_eq', (hmodal_iff hy_cont hu_int ha_eq' hw_reg).mpr hmild, hw_reg⟩

end Papers.arxiv_2607_03031
