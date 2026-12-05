module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.Existence
public import Papers.arxiv_2607_12864.ParabolicRegularity
public import Papers.arxiv_2607_12864.Uniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Spatial Muller's Ratchet: Global Well-Posedness, Parabolic Smoothness, and Total-Mass Control

Uniform parabolic Hölder continuity of coordinate partial sums weighted by powers of the $\ell_1$
norm, existence and uniqueness of the global continuous non-negative mild solution
$u : [0, \infty) \times \mathbb{R} \to \ell_1^+$ together with coordinatewise and total-mass
$\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R}; \mathbb{R})$ parabolic regularity and classical
PDEs, global well-posedness and uniqueness on $(0, \infty) \times \mathbb{R}$ within the class of
uniformly bounded $\mathscr{C}^{1,2}$ mild solutions, and the uniform monostable total-mass bound
$\sup_{T \ge 0} \|u(T, \cdot)\|_{L_\infty(\mathbb{R}; \ell_1)} \le 1$ under standard Lean axioms
(`arXiv:2607.12864`).

## Main declarations

* `uniform_holder_partialSum_mul_norm_pow`: uniform parabolic Hölder estimate on $[\delta, T]
  \times \mathbb{R}$ for $(\sum_{k \in \mathcal{I}} v_k(t, x)) \|v(t, x)\|_{\ell_1}^p$ uniformly
  over all subsets $\mathcal{I} \subseteq \mathbb{N}_0$.
* `IsContinuousMildSolution`, `existsUnique_continuousMildSolution`, `continuousMildSolution`:
  characterizing predicate, existence/uniqueness and $\mathscr{C}^{1,2}$ regularity theorem, and
  canonical global continuous mild solution witness with full Duhamel, Hölder, PDE, and initial
  continuity API.
* `eq_continuousMildSolution_on_pos`, `exists_globalMildSolution_and_unique_on_pos`: global
  existence and $(0, \infty) \times \mathbb{R}$ uniqueness of non-negative mild solutions with
  locally bounded spatial $L_\infty$ norm and $\mathscr{C}^{1,2}$ coordinates and total mass.
* `continuousMildSolution_norm_le_one`, `uniform_bound_total_mass`: pointwise and uniform
  $L_\infty(\mathbb{R}; \ell_1)$ unit-mass bounds in the monostable regime via the parabolic
  maximum principle.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_uniform_Holder_continuity}`: `uniform_holder_partialSum_mul_norm_pow`.
  * `\label{Paper02_smoothness_mild_solution}`,
    `\label{Paper02_coordinate_wise_strong_duhamel}`,
    `\label{Paper02_aux_global_mild_holder_i}`,
    `\label{Paper02_F(v)_in_L_infty_aux_func_g_ii}`:
    `IsContinuousMildSolution`, `existsUnique_continuousMildSolution`, `continuousMildSolution`,
    `continuousMildSolution_duhamel_coord`, `continuousMildSolution_duhamel_shift`,
    `continuousMildSolution_contDiff_coord`, `continuousMildSolution_pde_coord`,
    `continuousMildSolution_contDiff_norm`, `continuousMildSolution_pde_norm`.
  * `\label{Paper02_deterministic_scaling_foutel_rodier_etheridge}`:
    `exists_globalMildSolution_and_unique_on_pos`.
  * `\label{Paper02_uniform_bound_total_mass}`:
    `continuousMildSolution_norm_le_one`, `uniform_bound_total_mass`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

/-! ### 1. Continuous Linear Summation, Slab Bounds, and Uniform Parabolic Hölder Continuity -/

private def tsumLinearMap : ℓ¹(ℕ, ℝ) →ₗ[ℝ] ℝ where
  toFun z := ∑' k : ℕ, z k
  map_add' z₁ z₂ := Summable.tsum_add (summable_lp_one z₁) (summable_lp_one z₂)
  map_smul' c z := by simp [tsum_mul_left]

private def tsumCLM : ℓ¹(ℕ, ℝ) →L[ℝ] ℝ :=
  tsumLinearMap.mkContinuous 1 fun z ↦ by
    rw [one_mul, norm_lp_one_eq_tsum_abs]
    have hle := norm_tsum_le_tsum_norm (summable_lp_one z).norm
    simp_rw [Real.norm_eq_abs] at hle ⊢; exact hle

private lemma tsumCLM_apply (z : ℓ¹(ℕ, ℝ)) : tsumCLM z = ∑' k : ℕ, z k := rfl

private lemma tsumCLM_eq_norm_of_nonneg {z : ℓ¹(ℕ, ℝ)} (hz : IsNonnegSeq z) :
    tsumCLM z = ‖z‖ :=
  hz.norm_eq_tsum.symm

private lemma eq_zero_on_open_of_continuousOn_ae_zero {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {φ : ℝ × ℝ → ℝ} (hφ_cont : ContinuousOn φ U)
    (hφ_ae : ∀ᵐ p ∂(volume.restrict U), φ p = 0) :
    ∀ p ∈ U, φ p = 0 := by
  intro p₀ hp₀; by_contra hne
  let W : Set (ℝ × ℝ) := U ∩ φ ⁻¹' ({0}ᶜ)
  have hW_open : IsOpen W := hφ_cont.isOpen_inter_preimage hU isOpen_compl_singleton
  have hW_pos : 0 < volume W := hW_open.measure_pos (μ := volume) ⟨p₀, hp₀, by simpa using hne⟩
  have hnull : (volume.restrict U) {p : ℝ × ℝ | ¬ φ p = 0} = 0 := ae_iff.mp hφ_ae
  rw [Measure.restrict_apply' hU.measurableSet] at hnull
  have hsub : W ⊆ {p : ℝ × ℝ | ¬ φ p = 0} ∩ U := fun p hp ↦ ⟨by simpa using hp.2, hp.1⟩
  exact hW_pos.ne' (measure_mono_null hsub hnull)

private lemma norm_le_of_continuous_eLpNorm_lt_top {g : ℝ → ℓ¹(ℕ, ℝ)} (hg_cont : Continuous g)
    {B : ℝ} (hB : ∀ᵐ y : ℝ ∂volume, ‖g y‖ ≤ B) (x : ℝ) :
    ‖g x‖ ≤ B := by
  by_contra hlt; push Not at hlt
  have hW_pos : 0 < volume {y : ℝ | B < ‖g y‖} :=
    (isOpen_lt continuous_const hg_cont.norm).measure_pos (μ := volume) ⟨x, hlt⟩
  exact hW_pos.ne' (measure_mono_null (fun _ hy ↦ not_le.mpr hy) (ae_iff.mp hB))

private lemma ae_norm_le_iSup_eLpNorm_toReal {T : ℝ} {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)} {t : ℝ}
    (hmeas_t : AEStronglyMeasurable (v t) volume)
    (hv_sup : (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (v τ) ⊤ volume) < ⊤) (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ᵐ y : ℝ ∂volume, ‖v t y‖ ≤ (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (v τ) ⊤ volume).toReal := by
  have hle_sup : eLpNorm (v t) ⊤ volume ≤ ⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (v τ) ⊤ volume :=
    le_iSup₂_of_le t ht le_rfl
  have hlt_top : eLpNorm (v t) ⊤ volume < ⊤ := hle_sup.trans_lt hv_sup
  filter_upwards [eNorm_ae_le_eLpNormEssSup (v t) volume] with y hy
  exact ((ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp
    (by rwa [← coe_nnNorm (v t y), ENNReal.ofReal_coe_nnreal, ← eNorm_eq_nnNorm,
      eLpNorm_exponent_top hmeas_t])).trans (ENNReal.toReal_mono hv_sup.ne hle_sup)

private lemma norm_le_of_continuousOn_iSup_eLpNorm_slab {T : ℝ} {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv_cont : ContinuousOn (Function.uncurry v) (Ioc (0 : ℝ) T ×ˢ univ))
    (hv_sup : (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (v τ) ⊤ volume) < ⊤) :
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ,
      ‖v t x‖ ≤ (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (v τ) ⊤ volume).toReal := by
  intro t ht x
  have hcont_t : Continuous (v t) :=
    hv_cont.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩
  exact norm_le_of_continuous_eLpNorm_lt_top hcont_t
    (ae_norm_le_iSup_eLpNorm_toReal hcont_t.stronglyMeasurable.aestronglyMeasurable hv_sup
      (Ioc_subset_Icc_self ht)) x

private lemma stronglyMeasurable_slabTrunc {T : ℝ} {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv_cont : ContinuousOn (Function.uncurry v) (Ioc (0 : ℝ) T ×ˢ univ)) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦ if p.1 ∈ Ioc (0 : ℝ) T then v p.1 p.2 else 0) := by
  rw [stronglyMeasurable_lp_one_iff]; intro k
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) T ×ˢ univ
  have hcont_k : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2 k) S :=
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_continuousOn hv_cont
  classical
  have hmeas : Measurable (S.piecewise (fun p : ℝ × ℝ ↦ v p.1 p.2 k) 0) :=
    hcont_k.measurable_piecewise continuousOn_const (measurableSet_Ioc.prod MeasurableSet.univ)
  have heq : (fun p : ℝ × ℝ ↦ (if p.1 ∈ Ioc (0 : ℝ) T then v p.1 p.2 else 0) k) =
      S.piecewise (fun p : ℝ × ℝ ↦ v p.1 p.2 k) 0 := by
    ext p
    by_cases hp : p.1 ∈ Ioc (0 : ℝ) T
    · simp [Set.piecewise, hp, show p ∈ S from ⟨hp, mem_univ p.2⟩]
    · simp [Set.piecewise, hp, show p ∉ S from fun h ↦ hp h.1]
  rwa [heq]

private lemma slabTrunc_reaction_memLp_top {T : ℝ} {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv_cont : ContinuousOn (Function.uncurry v) (Ioc (0 : ℝ) T ×ˢ univ))
    (hv_nn : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (v t x))
    (hv_sup : (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (v τ) ⊤ volume) < ⊤) :
    let gPos : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦
      reactionTerm s qPos qNeg μ (if τ ∈ Ioc (0 : ℝ) T then v τ y else 0)
    StronglyMeasurable (Function.uncurry gPos) ∧
      MemLp (Function.uncurry gPos) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) := by
  let vPos : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦ if τ ∈ Ioc (0 : ℝ) T then v τ y else 0
  have hvPos_meas := stronglyMeasurable_slabTrunc hv_cont
  have hvPos_nn : ∀ p : ℝ × ℝ, IsNonnegSeq (vPos p.1 p.2) := fun p ↦ by
    dsimp [vPos]; split_ifs with hp
    · exact hv_nn p.1 (Ioc_subset_Icc_self hp) p.2
    · exact isNonnegSeq_zero
  have hvPos_top : MemLp (Function.uncurry vPos) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) := by
    refine memLp_top_of_bound hvPos_meas.aestronglyMeasurable
      (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (v τ) ⊤ volume).toReal
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry, vPos]; split_ifs with hp
    · exact norm_le_of_continuousOn_iSup_eLpNorm_slab hv_cont hv_sup p.1 hp p.2
    · rw [norm_zero]; exact ENNReal.toReal_nonneg
  exact ⟨stronglyMeasurable_reactionTerm_comp hs hvPos_meas,
    memLp_top_reactionTerm_comp hs hq hμ hvPos_meas (Filter.Eventually.of_forall hvPos_nn)
      hvPos_top⟩

private lemma vector_duhamel_of_coord_on_slab {m T : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv_coord : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      v t x k = heatSemigroupReal m t (fun y ↦ f y k) x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroupReal m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y) k) x)
    (hv_cont : ContinuousOn (Function.uncurry v) (Ioc (0 : ℝ) T ×ˢ univ))
    (hv_nn : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (v t x))
    (hv_sup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (v t) ⊤ volume) < ⊤) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      v t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) x := by
  let gPos : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦
    reactionTerm s qPos qNeg μ (if τ ∈ Ioc (0 : ℝ) T then v τ y else 0)
  obtain ⟨hgPos_meas, hgPos_top⟩ := slabTrunc_reaction_memLp_top hs hq hμ hv_cont hv_nn hv_sup
  have hgPos_slice := ae_slab_slice_norm_le hgPos_meas hgPos_top
  intro t ht x
  have hae_eq : (fun τ : ℝ ↦ heatSemigroup m (t - τ) (gPos τ) x) =ᵐ[volume.restrict (Icc 0 t)]
      fun τ : ℝ ↦ heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with τ hτ hne0
    have hτ_Ioc : τ ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hτ.1 hne0.symm, hτ.2.trans ht.2⟩
    congr 1; ext y k; dsimp [gPos]; rw [ite_eq_left_iff.mpr (absurd hτ_Ioc)]
  have hint_v := (integrableOn_heatSemigroup_duhamel hm hgPos_meas hgPos_top ht x).congr_fun_ae
    hae_eq
  ext k
  rw [hv_coord k t ht x, lp.coeFn_add, Pi.add_apply,
    heatSemigroup_apply_of_integrable (fun ht_pos ↦
      integrable_gaussianKernel_smul hm ht_pos hf.stronglyMeasurable.aestronglyMeasurable
        (ae_norm_le_eLpNorm_toReal hf.memLp_top) x) k, integral_lp_one_apply hint_v k]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume 0),
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hgPos_slice]
    with τ hτ hne0 hτ_bdd
  have hτ_Ioc : τ ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hτ.1 hne0.symm, hτ.2.trans ht.2⟩
  have hfv_eq : (fun y : ℝ ↦ reactionTerm s qPos qNeg μ (v τ y)) = gPos τ := by
    ext y j; dsimp [gPos]; rw [ite_eq_left_iff.mpr (absurd hτ_Ioc)]
  have hfv_meas : AEStronglyMeasurable (fun y : ℝ ↦ reactionTerm s qPos qNeg μ (v τ y)) volume :=
    hfv_eq ▸ (hgPos_meas.comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hfv_bdd : ∀ᵐ y : ℝ ∂volume, ‖reactionTerm s qPos qNeg μ (v τ y)‖ ≤
      (eLpNorm (Function.uncurry gPos) ⊤ (volume.restrict (Icc 0 T ×ˢ univ))).toReal :=
    hτ_bdd.mono fun y hy ↦ by simpa [gPos, hτ_Ioc] using hy
  exact (heatSemigroup_apply_of_integrable
    (fun htτ_pos ↦ integrable_gaussianKernel_smul hm htτ_pos hfv_meas hfv_bdd x) k).symm

private lemma abs_pow_sub_pow_le {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haM : a ≤ M) (hbM : b ≤ M) (p : ℕ) :
    |a ^ p - b ^ p| ≤ (p : ℝ) * M ^ (p - 1) * |a - b| := by
  have hM : 0 ≤ M := ha.trans haM
  induction p with
  | zero => simp
  | succ q ih =>
    rcases q with _ | r
    · simp
    · have hsplit : a ^ (r + 2) - b ^ (r + 2) =
          (a - b) * a ^ (r + 1) + b * (a ^ (r + 1) - b ^ (r + 1)) := by
        rw [pow_succ a (r + 1), pow_succ b (r + 1)]; ring
      have ha_pow : |a ^ (r + 1)| ≤ M ^ (r + 1) := by
        rw [abs_of_nonneg (pow_nonneg ha _)]; exact pow_le_pow_left₀ ha haM (r + 1)
      have hterm1 : |(a - b) * a ^ (r + 1)| ≤ M ^ (r + 1) * |a - b| := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ha_pow (abs_nonneg _)
      have hterm2 : |b * (a ^ (r + 1) - b ^ (r + 1))| ≤
          M * (((r + 1 : ℕ) : ℝ) * M ^ r * |a - b|) := by
        rw [abs_mul, abs_of_nonneg hb]; exact mul_le_mul hbM (by simpa using ih) (abs_nonneg _) hM
      calc |a ^ (r + 2) - b ^ (r + 2)|
          = |(a - b) * a ^ (r + 1) + b * (a ^ (r + 1) - b ^ (r + 1))| := by rw [hsplit]
        _ ≤ |(a - b) * a ^ (r + 1)| + |b * (a ^ (r + 1) - b ^ (r + 1))| := abs_add_le _ _
        _ ≤ M ^ (r + 1) * |a - b| + M * (((r + 1 : ℕ) : ℝ) * M ^ r * |a - b|) :=
            add_le_add hterm1 hterm2
        _ = ((r + 2 : ℕ) : ℝ) * M ^ (r + 1) * |a - b| := by push_cast; rw [pow_succ M r]; ring

/-- Uniform parabolic Hölder continuity on $[\delta, T] \times \mathbb{R}$ of the weighted
coordinate partial sums $(\sum_{k \in \mathcal{I}} v_k(t, x)) \|v(t, x)\|_{\ell_1}^p$ uniformly
over all index subsets $\mathcal{I} \subseteq \mathbb{N}$ for any continuous non-negative strong
Duhamel solution on $[0, T] \times \mathbb{R}$ with bounded spatial $L_\infty$ supremum. -/
theorem uniform_holder_partialSum_mul_norm_pow {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {T : ℝ} (hT : 0 < T) {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv_duh : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      v t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) x)
    (hv_cont : ContinuousOn (Function.uncurry v) (Ioc (0 : ℝ) T ×ˢ univ))
    (hv_nn : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ, IsNonnegSeq (v t x))
    (hv_sup : (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (v t) ⊤ volume) < ⊤)
    (p : ℕ) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) T) :
    ∃ C > 0, ∀ I : Set ℕ, ∀ t₁ ∈ Icc δ T, ∀ t₂ ∈ Icc δ T, ∀ x₁ x₂ : ℝ,
      |(∑' k : ℕ, I.indicator (v t₁ x₁) k) * ‖v t₁ x₁‖ ^ p -
        (∑' k : ℕ, I.indicator (v t₂ x₂) k) * ‖v t₂ x₂‖ ^ p| ≤
        C * (|x₁ - x₂| + |t₁ - t₂| ^ ((1 : ℝ) / 2)) := by
  let gPos : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦
    reactionTerm s qPos qNeg μ (if τ ∈ Ioc (0 : ℝ) T then v τ y else 0)
  obtain ⟨hgPos_meas, hgPos_top⟩ := slabTrunc_reaction_memLp_top hs hq hμ hv_cont hv_nn hv_sup
  obtain ⟨C₀, hC₀_pos, hhol⟩ :=
    heat_holder_ell1 hm hT hf.stronglyMeasurable hf.memLp_top hgPos_meas hgPos_top hδ
  have hv_eq_gPos : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ,
      v t x = heatSemigroup m t f x +
        ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (gPos τ) x := by
    intro t ht x; rw [hv_duh t ht x]; refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (Measure.ae_ne volume 0)] with τ hτ hne0
    have hτ_Ioc : τ ∈ Ioc (0 : ℝ) T := ⟨lt_of_le_of_ne hτ.1 hne0.symm, hτ.2.trans ht.2⟩
    congr 1; ext y k; dsimp [gPos]; rw [ite_eq_left_iff.mpr (absurd hτ_Ioc)]
  let B : ℝ := (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (v t) ⊤ volume).toReal
  have hB_nn : 0 ≤ B := ENNReal.toReal_nonneg
  let K : ℝ := B ^ p + B * ((p : ℝ) * B ^ (p - 1)) + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨K * C₀, mul_pos hK_pos hC₀_pos, fun I t₁ ht₁ t₂ ht₂ x₁ x₂ ↦ ?_⟩
  have hsum_sub (z : ℓ¹(ℕ, ℝ)) :
      Summable (fun k : ℕ ↦ I.indicator z k) ∧ |∑' k : ℕ, I.indicator z k| ≤ ‖z‖ := by
    have hle_abs (k : ℕ) : |I.indicator z k| ≤ |z k| := by by_cases hk : k ∈ I <;> simp [hk]
    have hmaj : Summable (fun k : ℕ ↦ |I.indicator z k|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle_abs (summable_abs_lp_one z)
    refine ⟨hmaj.of_abs, ?_⟩
    rw [norm_lp_one_eq_tsum_abs, ← Real.norm_eq_abs]
    exact ((norm_tsum_le_tsum_norm (hmaj.congr fun _ ↦ (Real.norm_eq_abs _).symm)).trans
      (by simp_rw [Real.norm_eq_abs]; exact hmaj.tsum_le_tsum hle_abs (summable_abs_lp_one z)))
  let z₁ : ℓ¹(ℕ, ℝ) := v t₁ x₁; let z₂ : ℓ¹(ℕ, ℝ) := v t₂ x₂
  have hz₁_B : ‖z₁‖ ≤ B :=
    norm_le_of_continuousOn_iSup_eLpNorm_slab hv_cont hv_sup t₁ ⟨hδ.1.trans_le ht₁.1, ht₁.2⟩ x₁
  have hz₂_B : ‖z₂‖ ≤ B :=
    norm_le_of_continuousOn_iSup_eLpNorm_slab hv_cont hv_sup t₂ ⟨hδ.1.trans_le ht₂.1, ht₂.2⟩ x₂
  let S₁ : ℝ := ∑' k : ℕ, I.indicator z₁ k; let S₂ : ℝ := ∑' k : ℕ, I.indicator z₂ k
  have hS_diff : |S₁ - S₂| ≤ ‖z₁ - z₂‖ := by
    have hsub : S₁ - S₂ = ∑' k : ℕ, I.indicator (z₁ - z₂) k := by
      rw [← (hsum_sub z₁).1.tsum_sub (hsum_sub z₂).1]
      exact tsum_congr fun k ↦ by rw [lp.coeFn_sub, Set.indicator_sub', Pi.sub_apply]
    rw [hsub]; exact (hsum_sub (z₁ - z₂)).2
  have hpow_diff : |‖z₁‖ ^ p - ‖z₂‖ ^ p| ≤ (p : ℝ) * B ^ (p - 1) * ‖z₁ - z₂‖ :=
    (abs_pow_sub_pow_le (norm_nonneg z₁) (norm_nonneg z₂) hz₁_B hz₂_B p).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z₁ z₂) (by positivity))
  have hstep1 : |S₁ * ‖z₁‖ ^ p - S₂ * ‖z₂‖ ^ p| ≤ K * ‖z₁ - z₂‖ := by
    rw [show S₁ * ‖z₁‖ ^ p - S₂ * ‖z₂‖ ^ p =
      (S₁ - S₂) * ‖z₁‖ ^ p + S₂ * (‖z₁‖ ^ p - ‖z₂‖ ^ p) by ring]
    have ht1 : |(S₁ - S₂) * ‖z₁‖ ^ p| ≤ ‖z₁ - z₂‖ * B ^ p := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact mul_le_mul hS_diff (pow_le_pow_left₀ (norm_nonneg _) hz₁_B p)
        (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    have ht2 : |S₂ * (‖z₁‖ ^ p - ‖z₂‖ ^ p)| ≤ B * ((p : ℝ) * B ^ (p - 1) * ‖z₁ - z₂‖) := by
      rw [abs_mul]; exact mul_le_mul ((hsum_sub z₂).2.trans hz₂_B) hpow_diff (abs_nonneg _) hB_nn
    refine (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans ?_)
    dsimp [K]; nlinarith [norm_nonneg (z₁ - z₂)]
  have hstep2 : ‖z₁ - z₂‖ ≤ C₀ * (|x₁ - x₂| + |t₁ - t₂| ^ ((1 : ℝ) / 2)) := by
    dsimp [z₁, z₂]
    rw [hv_eq_gPos t₁ ⟨(hδ.1.trans_le ht₁.1).le, ht₁.2⟩ x₁,
      hv_eq_gPos t₂ ⟨(hδ.1.trans_le ht₂.1).le, ht₂.2⟩ x₂]
    exact hhol t₁ ht₁ t₂ ht₂ x₁ x₂
  exact hstep1.trans
    ((mul_le_mul_of_nonneg_left hstep2 hK_pos.le).trans_eq (mul_assoc _ _ _).symm)

/-! ### 2. Continuous Global Mild Solution and $\mathscr{C}^{1,2}$ Parabolic Regularity -/

/-- Characterizing properties of the unique continuous non-negative global mild solution to the
spatial Muller's ratchet PDE system on $[0, \infty) \times \mathbb{R}$. -/
structure IsContinuousMildSolution (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (f : ℝ → ℓ¹(ℕ, ℝ)) (v : ℝ → ℝ → ℓ¹(ℕ, ℝ)) : Prop where
  /-- Pointwise non-negativity $v(t, x) \in \ell_1^+$ for all $t \ge 0$ and $x \in \mathbb{R}$. -/
  nonneg : ∀ t ≥ 0, ∀ x : ℝ, IsNonnegSeq (v t x)
  /-- Joint continuity into $\ell_1$ on $(0, \infty) \times \mathbb{R}$. -/
  continuousOn : ContinuousOn (Function.uncurry v) (Ioi (0 : ℝ) ×ˢ univ)
  /-- Global mild solution property on $[0, \infty) \times \mathbb{R}$. -/
  mild : IsMildSolution m s qPos qNeg μ f v
  /-- Pointwise coordinatewise Duhamel identity for all $k \in \mathbb{N}$, $t \ge 0$, and
  $x \in \mathbb{R}$. -/
  duhamel_coord : ∀ k : ℕ, ∀ t ≥ 0, ∀ x : ℝ,
    v t x k = heatSemigroupReal m t (fun y ↦ f y k) x +
      ∫ τ in Icc (0 : ℝ) t,
        heatSemigroupReal m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y) k) x
  /-- Membership in $L_{4\deg q_-}([0, T] \times \mathbb{R}, \hat{\lambda}; \ell_1) \cap
  L_\infty([0, T] \times \mathbb{R}; \ell_1)$ on every finite time horizon $T > 0$. -/
  memLp_slab : ∀ T > 0,
    MemLp (Function.uncurry v) (4 * qNeg.natDegree : ℝ≥0∞) (weightedSlabMeasure T) ∧
      MemLp (Function.uncurry v) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ))
  /-- Uniform spatial $L_\infty(\mathbb{R}; \ell_1)$ bound across $t \in [0, T]$ for every
  $T > 0$. -/
  iSup_eLpNorm_lt_top : ∀ T > 0, (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (v t) ⊤ volume) < ⊤

/-- Pointwise vector $\ell_1$ Duhamel identity on $[0, \infty) \times \mathbb{R}$ for any
solution satisfying `IsContinuousMildSolution`. -/
theorem IsContinuousMildSolution.duhamel {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hv : IsContinuousMildSolution m s qPos qNeg μ f v)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    v t x = heatSemigroup m t f x +
      ∫ τ in Icc (0 : ℝ) t,
        heatSemigroup m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) x := by
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  exact vector_duhamel_of_coord_on_slab hm hs hq hμ hf
    (fun k τ hτ y ↦ hv.duhamel_coord k τ hτ.1 y)
    (hv.continuousOn.mono (prod_mono Ioc_subset_Ioi_self Subset.rfl))
    (fun τ hτ y ↦ hv.nonneg τ hτ.1 y) (hv.iSup_eLpNorm_lt_top T hT) t
    ⟨ht, by dsimp [T]; linarith⟩ x

/-- Initial-value identity $v(0, x) = f(x)$ for any solution satisfying
`IsContinuousMildSolution`. -/
theorem IsContinuousMildSolution.zero {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hv : IsContinuousMildSolution m s qPos qNeg μ f v) (x : ℝ) :
    v 0 x = f x := by
  rw [hv.duhamel hm hs hq hμ hf le_rfl x, heatSemigroup_zero,
    Measure.restrict_eq_zero.mpr (Icc_self (0 : ℝ) ▸ measure_singleton 0),
    integral_zero_measure, add_zero]

/-- Pointwise uniqueness on $[0, \infty) \times \mathbb{R}$ between any two solutions satisfying
`IsContinuousMildSolution`. -/
theorem IsContinuousMildSolution.eq_of_isContinuousMildSolution {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {v w : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hv : IsContinuousMildSolution m s qPos qNeg μ f v)
    (hw : IsContinuousMildSolution m s qPos qNeg μ f w) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    w t x = v t x := by
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  exact continuousMildSolution_eq_on_slab hm hs hq hμ hT
    (fun τ hτ y ↦ hw.duhamel hm hs hq hμ hf hτ.1 y)
    (hw.continuousOn.mono (prod_mono Ioc_subset_Ioi_self Subset.rfl))
    (fun τ hτ y ↦ hw.nonneg τ hτ.1 y) (hw.iSup_eLpNorm_lt_top T hT)
    (fun τ hτ y ↦ hv.duhamel hm hs hq hμ hf hτ.1 y)
    (hv.continuousOn.mono (prod_mono Ioc_subset_Ioi_self Subset.rfl))
    (fun τ hτ y ↦ hv.nonneg τ hτ.1 y) (hv.iSup_eLpNorm_lt_top T hT)
    t ⟨ht, by dsimp [T]; linarith⟩ x

private lemma IsContinuousMildSolution.reaction_memLp_top {m : ℝ} {s : ℕ → ℝ}
    (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv : IsContinuousMildSolution m s qPos qNeg μ f v) {T : ℝ} (hT : 0 < T) :
    StronglyMeasurable (Function.uncurry fun τ y ↦ reactionTerm s qPos qNeg μ (v τ y)) ∧
      MemLp (Function.uncurry fun τ y ↦ reactionTerm s qPos qNeg μ (v τ y)) ⊤
        (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) :=
  ⟨stronglyMeasurable_reactionTerm_comp hs hv.mild.stronglyMeasurable,
    memLp_top_reactionTerm_comp hs hq hμ hv.mild.stronglyMeasurable
      ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun p hp ↦
        hv.nonneg p.1 hp.1.1 p.2) (hv.memLp_slab T hT).2⟩

private lemma measurable_heatSemigroup_pair (m δ : ℝ) {fv : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hfv : StronglyMeasurable (Function.uncurry fv)) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦ heatSemigroup m (δ - p.2) (fv p.2) p.1) := by
  simp_rw [heatSemigroup_def]
  exact StronglyMeasurable.ite
    (measurableSet_lt measurable_const (measurable_const.sub measurable_snd))
    ((((measurable_gaussianKernel_pair m).comp
      ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_fst).sub measurable_snd))).stronglyMeasurable.smul
      (hfv.comp_measurable
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).integral_prod_right)
    (hfv.comp_measurable (measurable_snd.prodMk measurable_fst))

/-- Shifted vector Duhamel identity $v(t, x) = (P_{t-\delta} v(\delta, \cdot))(x) +
\int_\delta^t (P_{t-\tau} F(v(\tau, \cdot)))(x)\,d\tau$ for $0 < \delta \le t$. -/
theorem IsContinuousMildSolution.duhamel_shift {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv : IsContinuousMildSolution m s qPos qNeg μ f v)
    {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) (x : ℝ) :
    v t x = heatSemigroup m (t - δ) (v δ) x +
      ∫ τ in Icc δ t, heatSemigroup m (t - τ)
        (fun y ↦ reactionTerm s qPos qNeg μ (v τ y)) x := by
  rcases ht.eq_or_lt with rfl | hlt
  · rw [sub_self, heatSemigroup_zero,
      Measure.restrict_eq_zero.mpr (Icc_self δ ▸ measure_singleton δ),
      integral_zero_measure, add_zero]
  · let r : ℝ := t - δ
    have hr : 0 < r := sub_pos.mpr hlt
    let T : ℝ := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    let fv : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦ reactionTerm s qPos qNeg μ (v τ y)
    obtain ⟨hfv_meas, hfv_top⟩ := hv.reaction_memLp_top hs hq hμ hT
    have hfv_slice := ae_slab_slice_norm_le hfv_meas hfv_top
    let Mg : ℝ :=
      (eLpNorm (Function.uncurry fv) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ))).toReal
    let Mf : ℝ := (eLpNorm f ⊤ volume).toReal
    have hf_ae := ae_norm_le_eLpNorm_toReal hf.memLp_top
    have ht_Icc : t ∈ Icc (0 : ℝ) T := ⟨(hδ.trans hlt).le, by dsimp [T]; linarith⟩
    have hδ_Ioc : δ ∈ Ioc (0 : ℝ) T := ⟨hδ, by dsimp [T]; linarith⟩
    have hint_t := integrableOn_heatSemigroup_duhamel hm hfv_meas hfv_top ht_Icc x
    have hsplit_int : (∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (fv τ) x) =
        (∫ τ in Icc (0 : ℝ) δ, heatSemigroup m (t - τ) (fv τ) x) +
          ∫ τ in Icc δ t, heatSemigroup m (t - τ) (fv τ) x := by
      have hdisj : Disjoint (Icc (0 : ℝ) δ) (Ioc δ t) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
      rw [← Icc_union_Ioc_eq_Icc hδ.le ht,
        setIntegral_union hdisj measurableSet_Ioc
          (hint_t.mono_set (Icc_subset_Icc_right ht))
          (hint_t.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hδ.le))),
        ← integral_Icc_eq_integral_Ioc (x := δ) (y := t)]
    let u₁ : ℝ → ℓ¹(ℕ, ℝ) := heatSemigroup m δ f
    let u₂ : ℝ → ℓ¹(ℕ, ℝ) := fun y ↦ ∫ τ in Icc (0 : ℝ) δ, heatSemigroup m (δ - τ) (fv τ) y
    have hvδ_eq (y : ℝ) : v δ y = u₁ y + u₂ y := hv.duhamel hm hs hq hμ hf hδ.le y
    have hu₁_meas : StronglyMeasurable u₁ := by
      dsimp only [u₁]; rw [funext (heatSemigroup_of_pos hδ f)]
      exact (((measurable_gaussianKernel_pair m).comp
        (measurable_const.prodMk (measurable_fst.sub measurable_snd))).stronglyMeasurable.smul
        (hf.stronglyMeasurable.comp_measurable measurable_snd)).integral_prod_right
    have hu₁_bdd : ∀ᵐ y : ℝ ∂volume, ‖u₁ y‖ ≤ Mf :=
      Filter.Eventually.of_forall fun y ↦ norm_heatSemigroup_le hm hδ hf_ae y
    have hvδ_cont : Continuous (v δ) := hv.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun y ↦ ⟨hδ, mem_univ y⟩
    let Bv : ℝ := (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (v τ) ⊤ volume).toReal
    have hvδ_bdd : ∀ y : ℝ, ‖v δ y‖ ≤ Bv := norm_le_of_continuousOn_iSup_eLpNorm_slab
      (hv.continuousOn.mono (prod_mono Ioc_subset_Ioi_self Subset.rfl))
      (hv.iSup_eLpNorm_lt_top T hT) δ hδ_Ioc
    have hu₂_eq_sub : u₂ = fun y ↦ v δ y - u₁ y :=
      funext fun y ↦ eq_sub_of_add_eq' (hvδ_eq y).symm
    have hu₂_meas : AEStronglyMeasurable u₂ volume := by
      rw [hu₂_eq_sub]
      exact hvδ_cont.stronglyMeasurable.aestronglyMeasurable.sub hu₁_meas.aestronglyMeasurable
    have hu₂_bdd : ∀ᵐ y : ℝ ∂volume, ‖u₂ y‖ ≤ Bv + Mf := by
      filter_upwards [hu₁_bdd] with y hy
      rw [hu₂_eq_sub]; exact (norm_sub_le _ _).trans (add_le_add (hvδ_bdd y) hy)
    have hP_split : heatSemigroup m r (v δ) x =
        heatSemigroup m r u₁ x + heatSemigroup m r u₂ x := by
      have hint₁ := integrable_gaussianKernel_smul hm hr hu₁_meas.aestronglyMeasurable hu₁_bdd x
      have hint₂ := integrable_gaussianKernel_smul hm hr hu₂_meas hu₂_bdd x
      rw [show v δ = fun y ↦ u₁ y + u₂ y from funext hvδ_eq,
        heatSemigroup_of_pos hr, heatSemigroup_of_pos hr, heatSemigroup_of_pos hr,
        ← integral_add hint₁ hint₂]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ smul_add _ _ _)
    have hP_u₁ : heatSemigroup m r u₁ x = heatSemigroup m t f x := by
      have hadd := heatSemigroup_add hm hr.le hδ.le hf.stronglyMeasurable.aestronglyMeasurable
        hf_ae x
      rw [show r + δ = t by dsimp [r]; ring] at hadd; exact hadd.symm
    have hP_u₂ : heatSemigroup m r u₂ x =
        ∫ τ in Icc (0 : ℝ) δ, heatSemigroup m (t - τ) (fv τ) x := by
      let μ₂ : Measure ℝ := volume.restrict (Icc (0 : ℝ) δ)
      let Φ : ℝ × ℝ → ℓ¹(ℕ, ℝ) :=
        fun p ↦ gaussianKernel m r (x - p.1) • heatSemigroup m (δ - p.2) (fv p.2) p.1
      have hΦ_sm : StronglyMeasurable Φ :=
        (((continuous_gaussianKernel hm hr).comp
          (continuous_const.sub continuous_fst)).stronglyMeasurable).smul
          (measurable_heatSemigroup_pair m δ hfv_meas)
      have hmaj : Integrable (fun p : ℝ × ℝ ↦ gaussianKernel m r (x - p.1) * Mg)
          (volume.prod μ₂) :=
        (integrable_gaussianKernel_sub hm hr x).mul_prod
          (integrableOn_const (C := Mg) measure_Icc_lt_top.ne)
      have hτ_ae : ∀ᵐ τ : ℝ ∂μ₂, τ < δ ∧ ∀ᵐ z : ℝ ∂volume, ‖fv τ z‖ ≤ Mg := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne _ δ),
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hδ_Ioc.2) hfv_slice]
          with τ hτ hne hτ_bdd
        exact ⟨lt_of_le_of_ne hτ.2 hne, hτ_bdd⟩
      have hmset : MeasurableSet {p : ℝ × ℝ | ‖Φ p‖ ≤ gaussianKernel m r (x - p.1) * Mg} :=
        measurableSet_le hΦ_sm.norm.measurable (((continuous_gaussianKernel hm hr).comp
          (continuous_const.sub continuous_fst)).measurable.mul measurable_const)
      have hΦ_int : Integrable Φ (volume.prod μ₂) := hmaj.mono' hΦ_sm.aestronglyMeasurable
        ((Measure.ae_prod_iff_ae_ae hmset).mpr (Filter.Eventually.of_forall fun y ↦
          hτ_ae.mono fun τ ⟨hτ_lt, hτ_bdd⟩ ↦ by
            dsimp [Φ]; rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg _ _ _)]
            exact mul_le_mul_of_nonneg_left
              (norm_heatSemigroup_le hm (sub_pos.mpr hτ_lt) hτ_bdd y)
              (gaussianKernel_nonneg _ _ _)))
      rw [heatSemigroup_of_pos hr, show (∫ y : ℝ, gaussianKernel m r (x - y) • u₂ y) =
        ∫ y : ℝ, ∫ τ, Φ (y, τ) ∂μ₂ from integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
          dsimp [u₂, Φ, μ₂]; rw [← integral_smul]), integral_integral_swap hΦ_int]
      refine integral_congr_ae (hτ_ae.mono fun τ ⟨hτ_lt, hτ_bdd⟩ ↦ ?_)
      have hfvτ_meas : AEStronglyMeasurable (fv τ) volume :=
        (hfv_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have hadd := heatSemigroup_add hm hr.le (sub_pos.mpr hτ_lt).le hfvτ_meas hτ_bdd x
      rw [show r + (δ - τ) = t - τ by dsimp [r]; ring] at hadd
      exact (heatSemigroup_of_pos hr (heatSemigroup m (δ - τ) (fv τ)) x).symm.trans hadd.symm
    rw [hv.duhamel hm hs hq hμ hf ht_Icc.1 x, hsplit_int, hP_split, hP_u₁, hP_u₂, add_assoc]

/-- Parabolic Hölder estimate on $[\delta, T] \times \mathbb{R}$ for any solution satisfying
`IsContinuousMildSolution`. -/
theorem IsContinuousMildSolution.holder_on_slab {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hv : IsContinuousMildSolution m s qPos qNeg μ f v)
    {T : ℝ} (hT : 0 < T) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) T) :
    ∃ C > 0, ∀ t₁ ∈ Icc δ T, ∀ t₂ ∈ Icc δ T, ∀ x₁ x₂ : ℝ,
      ‖v t₁ x₁ - v t₂ x₂‖ ≤ C * (|x₁ - x₂| + |t₁ - t₂| ^ ((1 : ℝ) / 2)) := by
  obtain ⟨hfv_meas, hfv_top⟩ := hv.reaction_memLp_top hs hq hμ hT
  obtain ⟨C, hC_pos, hhol⟩ :=
    heat_holder_ell1 hm hT hf.stronglyMeasurable hf.memLp_top hfv_meas hfv_top hδ
  refine ⟨C, hC_pos, fun t₁ ht₁ t₂ ht₂ x₁ x₂ ↦ ?_⟩
  rw [hv.duhamel hm hs hq hμ hf (hδ.1.le.trans ht₁.1) x₁,
    hv.duhamel hm hs hq hμ hf (hδ.1.le.trans ht₂.1) x₂]
  exact hhol t₁ ht₁ t₂ ht₂ x₁ x₂

private lemma clm_heatSemigroup {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (L : ℓ¹(ℕ, ℝ) →L[ℝ] ℝ)
    {w : ℝ → ℓ¹(ℕ, ℝ)} (hw_meas : AEStronglyMeasurable w volume)
    {Mw : ℝ} (hw_bdd : ∀ᵐ y : ℝ ∂volume, ‖w y‖ ≤ Mw) (x : ℝ) :
    L (heatSemigroup m r w x) = heatSemigroupReal m r (fun y ↦ L (w y)) x := by
  rw [heatSemigroup_of_pos hr, heatSemigroupReal_of_pos hr,
    ← L.integral_comp_comm (integrable_gaussianKernel_smul hm hr hw_meas hw_bdd x)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only [Function.comp_apply]; rw [L.map_smul, smul_eq_mul])

private lemma clm_contDiff_and_pde {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {v : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hv : IsContinuousMildSolution m s qPos qNeg μ f v)
    (L : ℓ¹(ℕ, ℝ) →L[ℝ] ℝ) :
    IsContDiffTimeOneSpaceTwo (fun t x ↦ L (v t x)) ∧
      ∀ t > 0, ∀ x : ℝ, deriv (fun τ ↦ L (v τ x)) t =
        (m / 2) * deriv (deriv (fun y ↦ L (v t y))) x +
          L (reactionTerm s qPos qNeg μ (v t x)) := by
  let fv : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦ reactionTerm s qPos qNeg μ (v τ y)
  have hv_slab_bdd {T : ℝ} (hT : 0 < T) :
      ∃ A > 0, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ, ‖v t x‖ ≤ A :=
    ⟨max (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (v τ) ⊤ volume).toReal 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht x ↦
        (norm_le_of_continuousOn_iSup_eLpNorm_slab
          (hv.continuousOn.mono (prod_mono Ioc_subset_Ioi_self Subset.rfl))
          (hv.iSup_eLpNorm_lt_top T hT) t ht x).trans (le_max_left _ _)⟩
  have hfv_cont : ContinuousOn (Function.uncurry fv) (Ioi (0 : ℝ) ×ˢ univ) := fun p₀ hp₀ ↦ by
    have hp₀_pos : 0 < p₀.1 := hp₀.1
    obtain ⟨A, hA_pos, hvA⟩ := hv_slab_bdd (T := p₀.1 + 1) (by linarith)
    obtain ⟨Lip, hLip_pos, hLip⟩ := reactionTerm_lipschitz_on_bounded hs hq hμ hA_pos
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp (hv.continuousOn p₀ hp₀)
      (ε / Lip) (div_pos hε hLip_pos)
    refine ⟨min η (1 / 2), lt_min hη_pos (by norm_num), fun p hp hdist ↦ ?_⟩
    have hd1 : |p.1 - p₀.1| < 1 / 2 :=
      (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
    have hp_T : p.1 ∈ Ioc (0 : ℝ) (p₀.1 + 1) := ⟨hp.1, by linarith [(abs_lt.mp hd1).2]⟩
    have hd_v : ‖v p.1 p.2 - v p₀.1 p₀.2‖ < ε / Lip := by
      simpa [dist_eq_norm, Function.uncurry] using hη hp (hdist.trans_le (min_le_left _ _))
    rw [dist_eq_norm]
    exact (hLip _ _ (hv.nonneg p.1 hp.1.le p.2) (hv.nonneg p₀.1 hp₀_pos.le p₀.2)
      (hvA p.1 hp_T p.2) (hvA p₀.1 ⟨hp₀_pos, by linarith⟩ p₀.2)).trans_lt
      ((mul_lt_mul_of_pos_left hd_v hLip_pos).trans_eq (mul_div_cancel₀ ε hLip_pos.ne'))
  refine isContDiffTimeOneSpaceTwo_and_pde_of_duhamel_holder hm
    (u := fun t x ↦ L (v t x)) (g := fun t x ↦ L (fv t x)) ?_ (L.continuous.comp_continuousOn
      hfv_cont) ?_ ?_ ?_
  · intro δ hδ
    obtain ⟨A, hA_pos, hvA⟩ := hv_slab_bdd (T := δ + 1) (by linarith)
    refine ⟨‖L‖ * A, mul_nonneg (norm_nonneg L) hA_pos.le, fun x ↦ ?_,
      L.continuous.comp (hv.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨hδ, mem_univ x⟩)⟩
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hvA δ ⟨hδ, by linarith⟩ x)
      (norm_nonneg L))
  · intro δ hδ T hδT
    obtain ⟨A, hA_pos, hvA⟩ := hv_slab_bdd (hδ.trans hδT)
    obtain ⟨Bp, hBp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).exists_bound_of_continuousOn
      qPos.continuous.continuousOn
    obtain ⟨Bn, hBn⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A)).exists_bound_of_continuousOn
      qNeg.continuous.continuousOn
    let MF : ℝ := A * (max Bp 0 + max Bn 0)
    refine ⟨‖L‖ * MF, mul_nonneg (norm_nonneg L) (by dsimp [MF]; positivity), fun t ht x ↦ ?_⟩
    have ht_Ioc : t ∈ Ioc (0 : ℝ) T := ⟨hδ.trans_le ht.1, ht.2⟩
    have hzA : ‖v t x‖ ≤ A := hvA t ht_Ioc x
    have hqp : qPos.eval ‖v t x‖ ≤ max Bp 0 := ((le_abs_self _).trans
      (Real.norm_eq_abs _ ▸ hBp ‖v t x‖ ⟨norm_nonneg _, hzA⟩)).trans (le_max_left _ _)
    have hqn : qNeg.eval ‖v t x‖ ≤ max Bn 0 := ((le_abs_self _).trans
      (Real.norm_eq_abs _ ▸ hBn ‖v t x‖ ⟨norm_nonneg _, hzA⟩)).trans (le_max_left _ _)
    have hF_le : ‖fv t x‖ ≤ MF :=
      (norm_reactionTerm_le hs hq hμ (hv.nonneg t ht_Ioc.1.le x)).trans
        (mul_le_mul hzA (add_le_add hqp hqn) (add_nonneg (hq.eval_nonneg_pos _ (norm_nonneg _))
          (hq.eval_nonneg_neg _ (norm_nonneg _))) hA_pos.le)
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hF_le (norm_nonneg L))
  · intro δ hδ T hδT
    have hT : 0 < T := hδ.trans hδT
    obtain ⟨A, hA_pos, hvA⟩ := hv_slab_bdd hT
    obtain ⟨Lip, hLip_pos, hLip⟩ := reactionTerm_lipschitz_on_bounded hs hq hμ hA_pos
    obtain ⟨C₀, hC₀_pos, hhol⟩ := hv.holder_on_slab hm hs hq hμ hf hT ⟨hδ, hδT⟩
    refine ⟨‖L‖ * (Lip * C₀), by positivity, fun t₁ ht₁ t₂ ht₂ x₁ x₂ ↦ ?_⟩
    have h1 : |L (fv t₁ x₁) - L (fv t₂ x₂)| ≤ ‖L‖ * ‖fv t₁ x₁ - fv t₂ x₂‖ := by
      rw [← map_sub, ← Real.norm_eq_abs]; exact L.le_opNorm _
    have h2 : ‖fv t₁ x₁ - fv t₂ x₂‖ ≤ Lip * ‖v t₁ x₁ - v t₂ x₂‖ :=
      hLip _ _ (hv.nonneg t₁ (hδ.le.trans ht₁.1) x₁) (hv.nonneg t₂ (hδ.le.trans ht₂.1) x₂)
        (hvA t₁ ⟨hδ.trans_le ht₁.1, ht₁.2⟩ x₁) (hvA t₂ ⟨hδ.trans_le ht₂.1, ht₂.2⟩ x₂)
    exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans
      (mul_le_mul_of_nonneg_left (hhol t₁ ht₁ t₂ ht₂ x₁ x₂) hLip_pos.le))
      (norm_nonneg L))).trans_eq (by ring)
  · intro δ hδ t ht x
    have hT : 0 < t + 1 := by linarith
    obtain ⟨hfv_meas, hfv_top⟩ := hv.reaction_memLp_top hs hq hμ hT
    have hfv_slice := ae_slab_slice_norm_le hfv_meas hfv_top
    have hint_δt := (integrableOn_heatSemigroup_duhamel hm hfv_meas hfv_top
      ⟨(hδ.trans ht).le, by linarith⟩ x).mono_set (Icc_subset_Icc_left hδ.le)
    obtain ⟨A, _, hvA⟩ := hv_slab_bdd hT
    have hvδ_meas : AEStronglyMeasurable (v δ) volume :=
      (hv.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨hδ, mem_univ y⟩).stronglyMeasurable.aestronglyMeasurable
    rw [hv.duhamel_shift hm hs hq hμ hf hδ ht.le x, map_add,
      clm_heatSemigroup hm (sub_pos.mpr ht) L hvδ_meas
        (Filter.Eventually.of_forall (hvA δ ⟨hδ, by linarith⟩)) x,
      ← L.integral_comp_comm hint_δt]
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne _ t),
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hδ.le (by linarith)) hfv_slice]
      with τ hτ hne hτ_bdd
    exact clm_heatSemigroup hm (sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)) L
      (hfv_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      hτ_bdd x

private lemma isContDiffTimeOneSpaceTwo_congr_pos {u₁ u₂ : ℝ → ℝ → ℝ}
    (hu₁ : IsContDiffTimeOneSpaceTwo u₁) (heq : ∀ t > 0, ∀ x : ℝ, u₂ t x = u₁ t x) :
    IsContDiffTimeOneSpaceTwo u₂ ∧
      ∀ t > 0, ∀ x : ℝ, deriv (fun τ ↦ u₂ τ x) t = deriv (fun τ ↦ u₁ τ x) t ∧
        deriv (deriv (u₂ t)) x = deriv (deriv (u₁ t)) x := by
  have hdt (t : ℝ) (ht : 0 < t) (x : ℝ) : (fun τ ↦ u₂ τ x) =ᶠ[𝓝 t] (fun τ ↦ u₁ τ x) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun τ hτ ↦ heq τ hτ x
  have hspace (t : ℝ) (ht : 0 < t) : u₂ t = u₁ t := funext (heq t ht)
  exact ⟨{
    continuousOn := hu₁.continuousOn.congr fun p hp ↦ heq p.1 hp.1 p.2
    differentiableAt_time := fun t ht x ↦
      (hu₁.differentiableAt_time t ht x).congr_of_eventuallyEq (hdt t ht x)
    continuousOn_deriv_time :=
      hu₁.continuousOn_deriv_time.congr fun p hp ↦ (hdt p.1 hp.1 p.2).deriv_eq
    contDiff_space := fun t ht ↦ hspace t ht ▸ hu₁.contDiff_space t ht
    continuousOn_deriv_space :=
      hu₁.continuousOn_deriv_space.congr fun p hp ↦ by rw [hspace p.1 hp.1]
    continuousOn_deriv2_space :=
      hu₁.continuousOn_deriv2_space.congr fun p hp ↦ by rw [hspace p.1 hp.1] },
    fun t ht x ↦ ⟨(hdt t ht x).deriv_eq, by rw [hspace t ht]⟩⟩

/-- Existence and pointwise uniqueness of a continuous non-negative global mild solution
$v : [0, \infty) \times \mathbb{R} \to \ell_1^+$, together with $\mathscr{C}^{1,2}((0, \infty)
\times \mathbb{R}; \mathbb{R})$ parabolic smoothness and classical PDEs for every coordinate $v_k$
and for the total-mass density $\|v(t, x)\|_{\ell_1}$. -/
theorem existsUnique_continuousMildSolution {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) :
    ∃ v : ℝ → ℝ → ℓ¹(ℕ, ℝ),
      IsContinuousMildSolution m s qPos qNeg μ f v ∧
      (∀ w : ℝ → ℝ → ℓ¹(ℕ, ℝ),
        IsContinuousMildSolution m s qPos qNeg μ f w → ∀ t ≥ 0, ∀ x : ℝ, w t x = v t x) ∧
      (∀ k : ℕ, IsContDiffTimeOneSpaceTwo (fun t x ↦ v t x k)) ∧
      (∀ k : ℕ, ∀ t > 0, ∀ x : ℝ,
        deriv (fun τ ↦ v τ x k) t =
          (m / 2) * deriv (deriv (fun y ↦ v t y k)) x + reactionTerm s qPos qNeg μ (v t x) k) ∧
      IsContDiffTimeOneSpaceTwo (fun t x ↦ ‖v t x‖) ∧
      (∀ t > 0, ∀ x : ℝ,
        deriv (fun τ ↦ ‖v τ x‖) t =
          (m / 2) * deriv (deriv (fun y ↦ ‖v t y‖)) x +
            ∑' k : ℕ, reactionTerm s qPos qNeg μ (v t x) k) := by
  obtain ⟨v, hMild, hNonneg, hDuh, hMemTop⟩ := exists_global_nonneg_mildSolution hm hs hq hμ hf
  let fv : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦ reactionTerm s qPos qNeg μ (v τ y)
  have hfv_meas : StronglyMeasurable (Function.uncurry fv) :=
    stronglyMeasurable_reactionTerm_comp hs hMild.stronglyMeasurable
  have hfv_top (T : ℝ) (hT : 0 < T) :
      MemLp (Function.uncurry fv) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) :=
    memLp_top_reactionTerm_comp hs hq hμ hMild.stronglyMeasurable
      ((ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono fun p hp ↦
        hNonneg p.1 hp.1.1 p.2) (hMemTop T hT)
  have hv_cont_slab (T : ℝ) (hT : 0 < T) :
      ContinuousOn (Function.uncurry v) (Ioc (0 : ℝ) T ×ˢ univ) :=
    (continuousOn_heat_duhamel_ell1 hm hT hf.stronglyMeasurable hf.memLp_top hfv_meas
      (hfv_top T hT)).congr fun p hp ↦ hDuh p.1 hp.1.1.le p.2
  have hv_cont : ContinuousOn (Function.uncurry v) (Ioi (0 : ℝ) ×ˢ univ) := fun p hp ↦ by
    have hp_pos : 0 < p.1 := hp.1
    have hnhds : Ioo (0 : ℝ) (p.1 + 1) ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hp_pos, by linarith⟩, trivial⟩
    exact (((hv_cont_slab (p.1 + 1) (by linarith)).mono
      (prod_mono Ioo_subset_Ioc_self Subset.rfl)).continuousAt hnhds).continuousWithinAt
  have hv_coord : ∀ k : ℕ, ∀ t ≥ 0, ∀ x : ℝ,
      v t x k = heatSemigroupReal m t (fun y ↦ f y k) x +
        ∫ τ in Icc (0 : ℝ) t,
          heatSemigroupReal m (t - τ) (fun y ↦ reactionTerm s qPos qNeg μ (v τ y) k) x := by
    intro k t ht x
    have hT : 0 < t + 1 := by linarith
    have ht_Icc : t ∈ Icc (0 : ℝ) (t + 1) := ⟨ht, by linarith⟩
    have hint := integrableOn_heatSemigroup_duhamel hm hfv_meas (hfv_top (t + 1) hT) ht_Icc x
    have hslice := ae_slab_slice_norm_le hfv_meas (hfv_top (t + 1) hT)
    have heq_k := congrArg (fun z : ℓ¹(ℕ, ℝ) ↦ z k) (hDuh t ht x)
    simp only [lp.coeFn_add, Pi.add_apply] at heq_k
    rw [heq_k, heatSemigroup_apply_of_integrable (fun ht_pos ↦
        integrable_gaussianKernel_smul hm ht_pos hf.stronglyMeasurable.aestronglyMeasurable
          (ae_norm_le_eLpNorm_toReal hf.memLp_top) x) k, integral_lp_one_apply hint k]
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht_Icc.2) hslice]
      with τ hτ_bdd
    exact heatSemigroup_apply_of_integrable (fun htτ_pos ↦ integrable_gaussianKernel_smul hm
      htτ_pos
      (hfv_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      hτ_bdd x) k
  have hv_sup : ∀ T > 0, (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (v t) ⊤ volume) < ⊤ := fun T hT ↦ by
    let Mf : ℝ := (eLpNorm f ⊤ volume).toReal
    let Mg : ℝ := (eLpNorm (Function.uncurry fv) ⊤
      (volume.restrict (Icc (0 : ℝ) T ×ˢ univ))).toReal
    have hMg_nn : 0 ≤ Mg := ENNReal.toReal_nonneg
    have hf_ae := ae_norm_le_eLpNorm_toReal hf.memLp_top
    have hslice := ae_slab_slice_norm_le hfv_meas (hfv_top T hT)
    have hv0 : v 0 = f := funext fun x ↦ by
      rw [hDuh 0 le_rfl x, heatSemigroup_zero,
        Measure.restrict_eq_zero.mpr (Icc_self (0 : ℝ) ▸ measure_singleton 0),
        integral_zero_measure, add_zero]
    refine (iSup₂_le fun t ht ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := Mf + T * Mg))
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [hv0, ← ENNReal.ofReal_toReal hf.memLp_top.eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (mul_nonneg hT.le hMg_nn))
    · have hvt_meas : AEStronglyMeasurable (v t) volume :=
        ((hv_cont_slab T hT).comp_continuous (continuous_const.prodMk continuous_id)
          fun x ↦ ⟨⟨ht_pos, ht.2⟩, mem_univ x⟩).stronglyMeasurable.aestronglyMeasurable
      rw [eLpNorm_exponent_top hvt_meas]
      refine eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [hDuh t ht.1 x]
      have h2 : ‖∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ) (fv τ) x‖ ≤ T * Mg := by
        refine (norm_integral_le_of_norm_le
          (integrableOn_const (C := Mg) measure_Icc_lt_top.ne) ?_).trans ?_
        · filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (Measure.ae_ne _ t),
            ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) hslice]
            with τ hτ hne hτ_bdd
          exact norm_heatSemigroup_le hm (sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)) hτ_bdd x
        · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal ht.1]
          exact mul_le_mul_of_nonneg_right ht.2 hMg_nn
      exact (norm_add_le _ _).trans (add_le_add (norm_heatSemigroup_le hm ht_pos hf_ae x) h2)
  have hv_spec : IsContinuousMildSolution m s qPos qNeg μ f v :=
    { nonneg := hNonneg, continuousOn := hv_cont, mild := hMild, duhamel_coord := hv_coord,
      memLp_slab := fun T hT ↦
        ⟨memLp_weightedSlabMeasure_of_memLp_top (hMemTop T hT), hMemTop T hT⟩,
      iSup_eLpNorm_lt_top := hv_sup }
  have hreg_coord (k : ℕ) :=
    clm_contDiff_and_pde hm hs hq hμ hf hv_spec (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k)
  have hreg_tsum := clm_contDiff_and_pde hm hs hq hμ hf hv_spec tsumCLM
  obtain ⟨hnorm_cd, hnorm_deriv⟩ := isContDiffTimeOneSpaceTwo_congr_pos hreg_tsum.1
    (fun t ht x ↦ (tsumCLM_eq_norm_of_nonneg (hNonneg t ht.le x)).symm)
  refine ⟨v, hv_spec,
    fun w hw t ht x ↦ hv_spec.eq_of_isContinuousMildSolution hm hs hq hμ hf hw ht x,
    fun k ↦ (hreg_coord k).1, fun k t ht x ↦ (hreg_coord k).2 t ht x, hnorm_cd, fun t ht x ↦ ?_⟩
  obtain ⟨hdt_eq, hdxx_eq⟩ := hnorm_deriv t ht x
  rw [hdt_eq, hdxx_eq]; exact hreg_tsum.2 t ht x

/-- Canonical continuous non-negative global mild solution $u : [0, \infty) \times \mathbb{R} \to
\ell_1^+$ to the spatial Muller's ratchet PDE system when the model and initial-profile hypotheses
hold, and $0$ otherwise. -/
def continuousMildSolution (m : ℝ) (s : ℕ → ℝ) (qPos qNeg : Polynomial ℝ) (μ : ℝ)
    (f : ℝ → ℓ¹(ℕ, ℝ)) : ℝ → ℝ → ℓ¹(ℕ, ℝ) :=
  let := Classical.dec
    (0 < m ∧ IsFitnessSeq s ∧ IsBirthDeathPolyPair qPos qNeg ∧ μ ∈ Icc (0 : ℝ) 1 ∧
      IsInitialProfile f)
  if h : 0 < m ∧ IsFitnessSeq s ∧ IsBirthDeathPolyPair qPos qNeg ∧ μ ∈ Icc (0 : ℝ) 1 ∧
      IsInitialProfile f then
    Classical.choose (existsUnique_continuousMildSolution h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 0

/-- The canonical witness `continuousMildSolution` satisfies `IsContinuousMildSolution`. -/
theorem continuousMildSolution_spec {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) :
    IsContinuousMildSolution m s qPos qNeg μ f (continuousMildSolution m s qPos qNeg μ f) := by
  have hdef : continuousMildSolution m s qPos qNeg μ f =
      Classical.choose (existsUnique_continuousMildSolution hm hs hq hμ hf) := by
    simp only [continuousMildSolution, hm, hs, hq, hμ, hf, and_self, ↓reduceDIte]
  rw [hdef]; exact (Classical.choose_spec (existsUnique_continuousMildSolution hm hs hq hμ hf)).1

/-- Any solution satisfying `IsContinuousMildSolution` agrees everywhere on $[0, \infty) \times
\mathbb{R}$ with `continuousMildSolution`. -/
theorem continuousMildSolution_eq_of_isContinuousMildSolution {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {w : ℝ → ℝ → ℓ¹(ℕ, ℝ)}
    (hw : IsContinuousMildSolution m s qPos qNeg μ f w) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    w t x = continuousMildSolution m s qPos qNeg μ f t x :=
  (continuousMildSolution_spec hm hs hq hμ hf).eq_of_isContinuousMildSolution
    hm hs hq hμ hf hw ht x

/-- `continuousMildSolution` is a global mild solution on $[0, \infty) \times \mathbb{R}$. -/
theorem continuousMildSolution_isMildSolution {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) :
    IsMildSolution m s qPos qNeg μ f (continuousMildSolution m s qPos qNeg μ f) :=
  (continuousMildSolution_spec hm hs hq hμ hf).mild

/-- `continuousMildSolution` takes values in the non-negative cone $\ell_1^+$ on
$[0, \infty) \times \mathbb{R}$. -/
theorem continuousMildSolution_nonneg {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    IsNonnegSeq (continuousMildSolution m s qPos qNeg μ f t x) :=
  (continuousMildSolution_spec hm hs hq hμ hf).nonneg t ht x

/-- `continuousMildSolution` attains the initial datum $f$ everywhere at $t = 0$. -/
theorem continuousMildSolution_zero {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (x : ℝ) :
    continuousMildSolution m s qPos qNeg μ f 0 x = f x :=
  (continuousMildSolution_spec hm hs hq hμ hf).zero hm hs hq hμ hf x

/-- Pointwise vector $\ell_1$ Duhamel identity for `continuousMildSolution` on
$[0, \infty) \times \mathbb{R}$. -/
theorem continuousMildSolution_duhamel {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    continuousMildSolution m s qPos qNeg μ f t x = heatSemigroup m t f x +
      ∫ τ in Icc (0 : ℝ) t, heatSemigroup m (t - τ)
        (fun y ↦ reactionTerm s qPos qNeg μ (continuousMildSolution m s qPos qNeg μ f τ y)) x :=
  (continuousMildSolution_spec hm hs hq hμ hf).duhamel hm hs hq hμ hf ht x

/-- Pointwise coordinatewise Duhamel identity for `continuousMildSolution` on
$[0, \infty) \times \mathbb{R}$. -/
theorem continuousMildSolution_duhamel_coord {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    continuousMildSolution m s qPos qNeg μ f t x k = heatSemigroupReal m t (fun y ↦ f y k) x +
      ∫ τ in Icc (0 : ℝ) t, heatSemigroupReal m (t - τ)
        (fun y ↦ reactionTerm s qPos qNeg μ (continuousMildSolution m s qPos qNeg μ f τ y) k) x :=
  (continuousMildSolution_spec hm hs hq hμ hf).duhamel_coord k t ht x

/-- Shifted vector $\ell_1$ Duhamel identity for `continuousMildSolution` starting from any
positive horizon $\delta > 0$. -/
theorem continuousMildSolution_duhamel_shift {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) (x : ℝ) :
    continuousMildSolution m s qPos qNeg μ f t x =
      heatSemigroup m (t - δ) (continuousMildSolution m s qPos qNeg μ f δ) x +
        ∫ τ in Icc δ t, heatSemigroup m (t - τ)
          (fun y ↦ reactionTerm s qPos qNeg μ (continuousMildSolution m s qPos qNeg μ f τ y)) x :=
  (continuousMildSolution_spec hm hs hq hμ hf).duhamel_shift hm hs hq hμ hf hδ ht x

/-- Joint continuity of `continuousMildSolution` into $\ell_1$ on $(0, \infty) \times
\mathbb{R}$. -/
theorem continuousMildSolution_continuousOn {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) :
    ContinuousOn (Function.uncurry (continuousMildSolution m s qPos qNeg μ f))
      (Ioi (0 : ℝ) ×ˢ univ) :=
  (continuousMildSolution_spec hm hs hq hμ hf).continuousOn

/-- Parabolic Hölder continuity of `continuousMildSolution` on $[\delta, T] \times \mathbb{R}$. -/
theorem continuousMildSolution_holder_on_slab {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {T : ℝ} (hT : 0 < T)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) T) :
    ∃ C > 0, ∀ t₁ ∈ Icc δ T, ∀ t₂ ∈ Icc δ T, ∀ x₁ x₂ : ℝ,
      ‖continuousMildSolution m s qPos qNeg μ f t₁ x₁ -
        continuousMildSolution m s qPos qNeg μ f t₂ x₂‖ ≤
        C * (|x₁ - x₂| + |t₁ - t₂| ^ ((1 : ℝ) / 2)) :=
  (continuousMildSolution_spec hm hs hq hμ hf).holder_on_slab hm hs hq hμ hf hT hδ

/-- Uniform spatial $L_\infty(\mathbb{R}; \ell_1)$ bound of `continuousMildSolution` on
$[0, T]$. -/
theorem continuousMildSolution_iSup_eLpNorm_lt_top {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {T : ℝ} (hT : 0 < T) :
    (⨆ t ∈ Icc (0 : ℝ) T, eLpNorm (continuousMildSolution m s qPos qNeg μ f t) ⊤ volume) < ⊤ :=
  (continuousMildSolution_spec hm hs hq hμ hf).iSup_eLpNorm_lt_top T hT

/-- Pointwise $\ell_1$ norm bound of `continuousMildSolution` on $(0, T] \times \mathbb{R}$. -/
theorem continuousMildSolution_norm_bdd_on_Ioc {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {T : ℝ} (hT : 0 < T) :
    ∃ M ≥ 0, ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : ℝ,
      ‖continuousMildSolution m s qPos qNeg μ f t x‖ ≤ M := by
  let hv := continuousMildSolution_spec hm hs hq hμ hf
  exact ⟨(⨆ τ ∈ Icc (0 : ℝ) T,
    eLpNorm (continuousMildSolution m s qPos qNeg μ f τ) ⊤ volume).toReal,
    ENNReal.toReal_nonneg, norm_le_of_continuousOn_iSup_eLpNorm_slab
      (hv.continuousOn.mono (prod_mono Ioc_subset_Ioi_self Subset.rfl))
      (hv.iSup_eLpNorm_lt_top T hT)⟩

/-- Coordinatewise $\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R}; \mathbb{R})$ regularity of
`continuousMildSolution`. -/
theorem continuousMildSolution_contDiff_coord {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (k : ℕ) :
    IsContDiffTimeOneSpaceTwo (fun t x ↦ continuousMildSolution m s qPos qNeg μ f t x k) :=
  (clm_contDiff_and_pde hm hs hq hμ hf (continuousMildSolution_spec hm hs hq hμ hf)
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k)).1

/-- Classical coordinatewise reaction-diffusion PDE satisfied by `continuousMildSolution` on
$(0, \infty) \times \mathbb{R}$. -/
theorem continuousMildSolution_pde_coord {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) (k : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun τ ↦ continuousMildSolution m s qPos qNeg μ f τ x k) t =
      (m / 2) * deriv (deriv (fun y ↦ continuousMildSolution m s qPos qNeg μ f t y k)) x +
        reactionTerm s qPos qNeg μ (continuousMildSolution m s qPos qNeg μ f t x) k :=
  (clm_contDiff_and_pde hm hs hq hμ hf (continuousMildSolution_spec hm hs hq hμ hf)
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k)).2 t ht x

/-- $\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R}; \mathbb{R})$ regularity of the total-mass
density $(t, x) \mapsto \|u(t, x)\|_{\ell_1}$ of `continuousMildSolution`. -/
theorem continuousMildSolution_contDiff_norm {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) :
    IsContDiffTimeOneSpaceTwo (fun t x ↦ ‖continuousMildSolution m s qPos qNeg μ f t x‖) := by
  have hv := continuousMildSolution_spec hm hs hq hμ hf
  exact (isContDiffTimeOneSpaceTwo_congr_pos (clm_contDiff_and_pde hm hs hq hμ hf hv tsumCLM).1
    (fun t ht x ↦ (tsumCLM_eq_norm_of_nonneg (hv.nonneg t ht.le x)).symm)).1

/-- Classical reaction-diffusion PDE satisfied by the total-mass density $\|u(t, x)\|_{\ell_1}$ of
`continuousMildSolution` on $(0, \infty) \times \mathbb{R}$. -/
theorem continuousMildSolution_pde_norm {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    deriv (fun τ ↦ ‖continuousMildSolution m s qPos qNeg μ f τ x‖) t =
      (m / 2) * deriv (deriv (fun y ↦ ‖continuousMildSolution m s qPos qNeg μ f t y‖)) x +
        ∑' k : ℕ,
          reactionTerm s qPos qNeg μ (continuousMildSolution m s qPos qNeg μ f t x) k := by
  have hv := continuousMildSolution_spec hm hs hq hμ hf
  have htsum := clm_contDiff_and_pde hm hs hq hμ hf hv tsumCLM
  obtain ⟨hdt_eq, hdxx_eq⟩ := (isContDiffTimeOneSpaceTwo_congr_pos htsum.1
    (fun τ hτ y ↦ (tsumCLM_eq_norm_of_nonneg (hv.nonneg τ hτ.le y)).symm)).2 t ht x
  rw [hdt_eq, hdxx_eq]; exact htsum.2 t ht x

/-- Joint space-time convergence $u_k(t, y) \to f_k(x)$ as $(t, y) \to (0^+, x)$ at any spatial
point $x$ where $f_k$ is continuous. -/
theorem continuousMildSolution_tendsto_init_coord_prod {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {k : ℕ} {x : ℝ} (hx : ContinuousAt (fun y ↦ f y k) x) :
    Tendsto (fun p : ℝ × ℝ ↦ continuousMildSolution m s qPos qNeg μ f p.1 p.2 k)
      (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 (f x k)) := by
  have hv := continuousMildSolution_spec hm hs hq hμ hf
  let fv : ℝ → ℝ → ℓ¹(ℕ, ℝ) :=
    fun τ y ↦ reactionTerm s qPos qNeg μ (continuousMildSolution m s qPos qNeg μ f τ y)
  obtain ⟨hfv_meas, hfv_top⟩ := hv.reaction_memLp_top hs hq hμ zero_lt_one
  let Mg : ℝ := (eLpNorm (Function.uncurry fv) ⊤ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ))).toReal
  have hslice := ae_slab_slice_norm_le hfv_meas hfv_top
  have hfk_meas : AEStronglyMeasurable (fun y : ℝ ↦ f y k) volume :=
    ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).continuous.comp_stronglyMeasurable
      hf.stronglyMeasurable).aestronglyMeasurable
  have hfk_bdd : ∀ᵐ y : ℝ ∂volume, |f y k| ≤ (eLpNorm f ⊤ volume).toReal :=
    (ae_norm_le_eLpNorm_toReal hf.memLp_top).mono fun y hy ↦
      (abs_apply_le_norm_lp_one (f y) k).trans hy
  have hterm1 := tendsto_heatSemigroupReal_nhdsWithin_zero hm hfk_meas hfk_bdd hx
  let D : ℝ × ℝ → ℝ := fun p ↦
    ∫ τ in Icc (0 : ℝ) p.1, heatSemigroupReal m (p.1 - τ) (fun y ↦ fv τ y k) p.2
  have hterm2 : Tendsto D (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun p : ℝ × ℝ ↦ p.1 * Mg) ?_ ?_
    · filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one) univ_mem] with p hp
      have hp_Icc : p.1 ∈ Icc (0 : ℝ) 1 := ⟨hp.1.1.le, hp.1.2.le⟩
      refine (norm_integral_le_of_norm_le
        (integrableOn_const (C := Mg) (μ := volume) measure_Icc_lt_top.ne) ?_).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne _ p.1),
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hp_Icc.2) hslice]
          with τ hτ hne hτ_bdd
        rw [Real.norm_eq_abs]
        exact abs_heatSemigroupReal_le hm (sub_pos.mpr (lt_of_le_of_ne hτ.2 hne))
          (hτ_bdd.mono fun y hy ↦ (abs_apply_le_norm_lp_one (fv τ y) k).trans hy) p.2
      · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hp_Icc.1]
    · have ht0 : Tendsto (fun p : ℝ × ℝ ↦ p.1) (𝓝[>] 0 ×ˢ 𝓝 x) (𝓝 0) :=
        tendsto_fst.mono_left (Filter.prod_mono_left _ nhdsWithin_le_nhds)
      simpa using ht0.mul_const Mg
  have hsum := hterm1.add hterm2; rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
  exact (hv.duhamel_coord k p.1 hp.1.out.le p.2).symm

/-- Initial-time right-continuity $u_k(t, x) \to f_k(x)$ as $t \to 0^+$ at any spatial point $x$
where $f_k$ is continuous. -/
theorem continuousMildSolution_tendsto_init_coord {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {k : ℕ} {x : ℝ} (hx : ContinuousAt (fun y ↦ f y k) x) :
    Tendsto (fun t : ℝ ↦ continuousMildSolution m s qPos qNeg μ f t x k)
      (𝓝[>] 0) (𝓝 (f x k)) :=
  (continuousMildSolution_tendsto_init_coord_prod hm hs hq hμ hf hx).comp
    (tendsto_id.prodMk tendsto_const_nhds)

/-! ### 3. Global Well-Posedness and $(0, \infty) \times \mathbb{R}$ Uniqueness -/

/-- Any non-negative global mild solution $w$ whose spatial $L_\infty(\mathbb{R}; \ell_1)$ norm
is uniformly bounded on $[0, T]$ for every $T > 0$ and whose coordinates belong to
$\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R}; \mathbb{R})$ coincides with
`continuousMildSolution` everywhere on $(0, \infty) \times \mathbb{R}$. -/
theorem eq_continuousMildSolution_on_pos {m : ℝ} (hm : 0 < m) {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f)
    {w : ℝ → ℝ → ℓ¹(ℕ, ℝ)} (hw_mild : IsMildSolution m s qPos qNeg μ f w)
    (hw_nn : ∀ t ≥ 0, ∀ x : ℝ, IsNonnegSeq (w t x))
    (hw_sup : ∀ T > 0, (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (w τ) ⊤ volume) < ⊤)
    (hw_cd : ∀ k : ℕ, IsContDiffTimeOneSpaceTwo (fun t x ↦ w t x k))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    w t x = continuousMildSolution m s qPos qNeg μ f t x := by
  let u := continuousMildSolution m s qPos qNeg μ f
  have hu_spec := continuousMildSolution_spec hm hs hq hμ hf
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  let Bw : ℝ := (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (w τ) ⊤ volume).toReal
  have hw_top : MemLp (Function.uncurry w) ⊤ (volume.restrict (Icc (0 : ℝ) T ×ˢ univ)) := by
    refine memLp_top_of_bound hw_mild.stronglyMeasurable.aestronglyMeasurable Bw ?_
    rw [show volume.restrict (Icc (0 : ℝ) T ×ˢ (univ : Set ℝ)) =
        (volume.restrict (Icc (0 : ℝ) T)).prod volume by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
    have hmset : MeasurableSet {p : ℝ × ℝ | ‖Function.uncurry w p‖ ≤ Bw} :=
      measurableSet_le hw_mild.stronglyMeasurable.norm.measurable measurable_const
    refine (Measure.ae_prod_iff_ae_ae hmset).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact ae_norm_le_iSup_eLpNorm_toReal
      (hw_mild.stronglyMeasurable.comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable (hw_sup T hT) hτ
  have hae_eq := localMildSolution_ae_eq hm hs hq hμ hf hT
    (memLp_weightedSlabMeasure_of_memLp_top hw_top) (hw_mild.toLocal T)
    (fun k ↦ (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono
      fun p hp ↦ hw_nn p.1 hp.1.1 p.2 k)
    (hu_spec.memLp_slab T hT).1 (hu_spec.mild.toLocal T)
    (fun k ↦ (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono
      fun p hp ↦ hu_spec.nonneg p.1 hp.1.1 p.2 k)
  let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) T ×ˢ univ
  ext k
  have hφ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2 k - u p.1 p.2 k) U :=
    (((hw_cd k).continuousOn).sub
      (continuousMildSolution_contDiff_coord hm hs hq hμ hf k).continuousOn).mono
      (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl)
  have hφ_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict U), w p.1 p.2 k - u p.1 p.2 k = 0 :=
    (ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl) hae_eq).mono
      fun p hp ↦ sub_eq_zero.mpr (congrArg (fun z : ℓ¹(ℕ, ℝ) ↦ z k) hp)
  exact sub_eq_zero.mp (eq_zero_on_open_of_continuousOn_ae_zero (isOpen_Ioo.prod isOpen_univ)
    hφ_cont hφ_ae (t, x) ⟨⟨ht, by dsimp [T]; linarith⟩, mem_univ x⟩)

/-- Global existence and $(0, \infty) \times \mathbb{R}$ uniqueness of a non-negative mild
solution $u : [0, \infty) \times \mathbb{R} \to \ell_1^+$ with finite spatial
$L_\infty(\mathbb{R}; \ell_1)$ supremum on every compact time horizon and
$\mathscr{C}^{1,2}((0, \infty) \times \mathbb{R}; \mathbb{R})$ coordinates and total mass. -/
theorem exists_globalMildSolution_and_unique_on_pos {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos qNeg : Polynomial ℝ}
    (hq : IsBirthDeathPolyPair qPos qNeg) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsInitialProfile f) :
    ∃ u : ℝ → ℝ → ℓ¹(ℕ, ℝ),
      IsMildSolution m s qPos qNeg μ f u ∧
      (∀ t ≥ 0, ∀ x : ℝ, IsNonnegSeq (u t x)) ∧
      (∀ x : ℝ, u 0 x = f x) ∧
      (∀ T > 0, (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (u τ) ⊤ volume) < ⊤) ∧
      (∀ k : ℕ, IsContDiffTimeOneSpaceTwo (fun t x ↦ u t x k)) ∧
      IsContDiffTimeOneSpaceTwo (fun t x ↦ ‖u t x‖) ∧
      ∀ w : ℝ → ℝ → ℓ¹(ℕ, ℝ),
        IsMildSolution m s qPos qNeg μ f w →
        (∀ t ≥ 0, ∀ x : ℝ, IsNonnegSeq (w t x)) →
        (∀ T > 0, (⨆ τ ∈ Icc (0 : ℝ) T, eLpNorm (w τ) ⊤ volume) < ⊤) →
        (∀ k : ℕ, IsContDiffTimeOneSpaceTwo (fun t x ↦ w t x k)) →
        IsContDiffTimeOneSpaceTwo (fun t x ↦ ‖w t x‖) →
        ∀ t > 0, ∀ x : ℝ, w t x = u t x :=
  ⟨continuousMildSolution m s qPos qNeg μ f,
    continuousMildSolution_isMildSolution hm hs hq hμ hf,
    fun _ ht x ↦ continuousMildSolution_nonneg hm hs hq hμ hf ht x,
    continuousMildSolution_zero hm hs hq hμ hf,
    fun _ hT ↦ continuousMildSolution_iSup_eLpNorm_lt_top hm hs hq hμ hf hT,
    continuousMildSolution_contDiff_coord hm hs hq hμ hf,
    continuousMildSolution_contDiff_norm hm hs hq hμ hf,
    fun _ hw_mild hw_nn hw_sup hw_cd _ _ ht x ↦
      eq_continuousMildSolution_on_pos hm hs hq hμ hf hw_mild hw_nn hw_sup hw_cd ht x⟩

/-! ### 4. Parabolic Maximum Principle and Uniform Unit Bound on Total Mass -/

private lemma tsum_reactionTerm_le_mul_sub {s : ℕ → ℝ} (hs : IsFitnessSeq s)
    {qPos qNeg : Polynomial ℝ} (hq : IsBirthDeathPolyPair qPos qNeg)
    {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1) {z : ℓ¹(ℕ, ℝ)} (hz : IsNonnegSeq z) :
    (∑' k : ℕ, reactionTerm s qPos qNeg μ z k) ≤ ‖z‖ * (qPos.eval ‖z‖ - qNeg.eval ‖z‖) := by
  have hlim_lhs : Tendsto (fun J : ℕ ↦ ∑ k ∈ Finset.range (J + 1),
      reactionTerm s qPos qNeg μ z k) atTop (𝓝 (∑' k : ℕ, reactionTerm s qPos qNeg μ z k)) :=
    (summable_lp_one _).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_z : Tendsto (fun J : ℕ ↦ ∑ k ∈ Finset.range (J + 1), z k) atTop (𝓝 ‖z‖) := by
    rw [hz.norm_eq_tsum]
    exact (summable_lp_one z).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto hlim_lhs (hlim_z.mul_const _)
    (Filter.Eventually.of_forall (sum_reactionTerm_le_mul_sub hs hq hμ hz))

private lemma short_time_norm_le_one_add {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    ‖continuousMildSolution m s qPos qNeg μ f δ x‖ ≤
      1 + max 0 (sSup ((fun r : ℝ ↦ r * (qPos.eval r - qNeg.eval r)) '' Ici 0)) * δ := by
  have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem
  have hfi := hf.initial
  let u := continuousMildSolution m s qPos qNeg μ f
  have hv := continuousMildSolution_spec hm hs hq hμ hfi
  let K₀ : ℝ := max 0 (sSup ((fun r : ℝ ↦ r * (qPos.eval r - qNeg.eval r)) '' Ici 0))
  have hf_ae_one : ∀ᵐ y : ℝ ∂volume, ‖f y‖ ≤ 1 :=
    (ae_norm_le_eLpNorm_toReal hfi.memLp_top).mono fun y hy ↦
      hy.trans (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hf.eLpNorm_le_one)
  have hT₁ : 0 < δ + 1 := by linarith
  let fv : ℝ → ℝ → ℓ¹(ℕ, ℝ) := fun τ y ↦ reactionTerm s qPos qNeg μ (u τ y)
  obtain ⟨hfv_meas, hfv_top⟩ := hv.reaction_memLp_top hs hq hμ hT₁
  have hslice := ae_slab_slice_norm_le hfv_meas hfv_top
  have hδ_Icc : δ ∈ Icc (0 : ℝ) (δ + 1) := ⟨hδ.le, by linarith⟩
  have hint_duh := integrableOn_heatSemigroup_duhamel hm hfv_meas hfv_top hδ_Icc x
  have hpartial (J : ℕ) : ∑ k ∈ Finset.range (J + 1), u δ x k ≤ 1 + K₀ * δ := by
    let ΦJ : ℓ¹(ℕ, ℝ) →L[ℝ] ℝ := ∑ k ∈ Finset.range (J + 1), lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k
    have hΦJ_apply (z : ℓ¹(ℕ, ℝ)) : ΦJ z = ∑ k ∈ Finset.range (J + 1), z k := by
      simp only [ΦJ, FunLike.coe_sum, Finset.sum_apply]; rfl
    have hΦJ_le_norm (z : ℓ¹(ℕ, ℝ)) : ΦJ z ≤ ‖z‖ := by
      rw [hΦJ_apply, norm_lp_one_eq_tsum_abs]
      exact (Finset.sum_le_sum fun k _ ↦ le_abs_self (z k)).trans
        ((summable_abs_lp_one z).sum_le_tsum (Finset.range (J + 1)) fun k _ ↦ abs_nonneg (z k))
    have h1 : ΦJ (heatSemigroup m δ f x) ≤ 1 :=
      (hΦJ_le_norm _).trans (norm_heatSemigroup_le hm hδ hf_ae_one x)
    have h2 : ΦJ (∫ τ in Icc (0 : ℝ) δ, heatSemigroup m (δ - τ) (fv τ) x) ≤ K₀ * δ := by
      rw [← ΦJ.integral_comp_comm hint_duh]
      have hslice_le : ∀ᵐ τ : ℝ ∂(volume.restrict (Icc (0 : ℝ) δ)),
          ΦJ (heatSemigroup m (δ - τ) (fv τ) x) ≤ K₀ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne _ δ),
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hδ_Icc.2) hslice]
          with τ hτ hne hτ_bdd
        have hδτ : 0 < δ - τ := sub_pos.mpr (lt_of_le_of_ne hτ.2 hne)
        have hfvτ_meas : AEStronglyMeasurable (fv τ) volume :=
          (hfv_meas.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        have hboch := integrable_gaussianKernel_smul hm hδτ hfvτ_meas hτ_bdd x
        rw [heatSemigroup_of_pos hδτ, ← ΦJ.integral_comp_comm hboch]
        refine (integral_mono_ae (ΦJ.integrable_comp hboch)
          ((integrable_gaussianKernel_sub hm hδτ x).mul_const K₀)
          (Filter.Eventually.of_forall fun y ↦ ?_)).trans_eq ?_
        · dsimp only; rw [map_smul, smul_eq_mul, hΦJ_apply]
          exact mul_le_mul_of_nonneg_left
            ((sum_reactionTerm_le_sSup hs hq hμ (hv.nonneg τ hτ.1 y) J).trans (le_max_right 0 _))
            (gaussianKernel_nonneg _ _ _)
        · rw [integral_mul_const, integral_gaussianKernel_sub hm hδτ x, one_mul]
      refine (integral_mono_ae (ΦJ.integrable_comp hint_duh)
        (integrableOn_const (C := K₀) (μ := volume) measure_Icc_lt_top.ne) hslice_le).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal hδ.le, mul_comm]
    have heval : ∑ k ∈ Finset.range (J + 1), u δ x k = ΦJ (heatSemigroup m δ f x) +
        ΦJ (∫ τ in Icc (0 : ℝ) δ, heatSemigroup m (δ - τ) (fv τ) x) := by
      rw [← map_add, ← hv.duhamel hm hs hq hμ hfi hδ.le x, hΦJ_apply]
    linarith
  have hlim : Tendsto (fun J : ℕ ↦ ∑ k ∈ Finset.range (J + 1), u δ x k) atTop (𝓝 ‖u δ x‖) := by
    rw [(hv.nonneg δ hδ.le x).norm_eq_tsum]
    exact (summable_lp_one (u δ x)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto' hlim hpartial

/-- Pointwise unit total-mass bound $\|u(T, x)\|_{\ell_1} \le 1$ on $(0, \infty) \times
\mathbb{R}$ for `continuousMildSolution` under a monostable reaction term and controlled initial
profile. -/
theorem continuousMildSolution_norm_le_one {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ‖continuousMildSolution m s qPos qNeg μ f T x‖ ≤ 1 := by
  have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem
  have hfi := hf.initial
  let u := continuousMildSolution m s qPos qNeg μ f
  let W : ℝ → ℝ → ℝ := fun τ y ↦ ‖u τ y‖
  have hW_reg : IsContDiffTimeOneSpaceTwo W :=
    continuousMildSolution_contDiff_norm hm hs hq hμ hfi
  let K₀ : ℝ := max 0 (sSup ((fun r : ℝ ↦ r * (qPos.eval r - qNeg.eval r)) '' Ici 0))
  have hK₀_nn : 0 ≤ K₀ := le_max_left 0 _
  obtain ⟨M₀, _, hu_M₀⟩ := continuousMildSolution_norm_bdd_on_Ioc hm hs hq hμ hfi hT
  let MT : ℝ := max M₀ 1
  have hMT_ge1 : 1 ≤ MT := le_max_right M₀ 1
  have hW_MT : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ y : ℝ, W τ y ≤ MT := fun τ hτ y ↦
    (hu_M₀ τ hτ y).trans (le_max_left M₀ 1)
  let Qpoly : Polynomial ℝ := Polynomial.X * (qPos - qNeg)
  have hQ_eval (r : ℝ) : Qpoly.eval r = r * (qPos.eval r - qNeg.eval r) := by
    simp [Qpoly, Polynomial.eval_mul, Polynomial.eval_sub]
  have hQ_one : Qpoly.eval 1 = 0 := by rw [hQ_eval, hmono.eval_one_eq, sub_self, mul_zero]
  obtain ⟨Kd, hKd⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := MT)).exists_bound_of_continuousOn
    (f := fun r : ℝ ↦ Qpoly.derivative.eval r) Qpoly.derivative.continuous.continuousOn
  let L : ℝ := max Kd 0
  have hL_nn : 0 ≤ L := le_max_right Kd 0
  have hQ_lip : ∀ r ∈ Icc (1 : ℝ) MT, Qpoly.eval r ≤ L * (r - 1) := fun r hr ↦ by
    have hmvt := (convex_Icc (1 : ℝ) MT).norm_image_sub_le_of_norm_hasDerivWithin_le (C := L)
      (fun z _ ↦ (Polynomial.hasDerivAt Qpoly z).hasDerivWithinAt)
      (fun z hz ↦ (hKd z hz).trans (le_max_left _ _)) ⟨le_rfl, hMT_ge1⟩ hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hQ_one, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr hr.1)] at hmvt
    exact (le_abs_self _).trans hmvt
  have hbarrier {δ ε η : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) T) (hε : 0 < ε) (hη : 0 < η) (y : ℝ) :
      exp (-(L + 1) * (T - δ)) * (W T y - 1) - K₀ * δ - ε - η * (y ^ 2 + m * (T - δ)) ≤ 0 := by
    let E_t (τ : ℝ) : ℝ := exp (-(L + 1) * (τ - δ))
    let Φ (τ z : ℝ) : ℝ := E_t τ * (W τ z - 1) - K₀ * δ - ε - η * (z ^ 2 + m * (τ - δ))
    let R : ℝ := √((MT + 1) / η)
    have hR_pos : 0 < R := sqrt_pos.mpr (by positivity)
    have hR_sq : η * R ^ 2 = MT + 1 := by
      dsimp [R]; rw [sq_sqrt (by positivity), mul_div_cancel₀ _ hη.ne']
    have h_init (z : ℝ) : Φ δ z < 0 := by
      have hwδ : W δ z ≤ 1 + K₀ * δ := short_time_norm_le_one_add hm hmono hf hδ.1 z
      have he0 : E_t δ = 1 := by dsimp [E_t]; simp
      have hsq : 0 ≤ η * (z ^ 2 + m * (δ - δ)) := by rw [sub_self, mul_zero, add_zero]; positivity
      dsimp [Φ]; rw [he0]; linarith
    have h_far {τ z : ℝ} (hτ : τ ∈ Icc δ T) (hz : R ≤ |z|) : Φ τ z < 0 := by
      have hτ_pos : 0 < τ := hδ.1.trans_le hτ.1
      have hE_le1 : E_t τ ≤ 1 := exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hτ.1]))
      have hEW_le : E_t τ * (W τ z - 1) ≤ MT := by
        rcases le_or_gt (W τ z - 1) 0 with hle | hgt
        · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hle).trans (by linarith)
        · exact (mul_le_mul_of_nonneg_right hE_le1 hgt.le).trans
            (by linarith [hW_MT τ ⟨hτ_pos, hτ.2⟩ z])
      have h1 : R ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ hR_pos.le hz 2
      have hm_nn : 0 ≤ η * (m * (τ - δ)) :=
        mul_nonneg hη.le (mul_nonneg hm.le (sub_nonneg.mpr hτ.1))
      have hkδ_nn : 0 ≤ K₀ * δ := mul_nonneg hK₀_nn hδ.1.le
      dsimp [Φ]; linarith [mul_le_mul_of_nonneg_left h1 hη.le]
    let Kbox : Set (ℝ × ℝ) := Icc δ T ×ˢ Icc (-R) R
    have hK_cpt : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
    have hΦ_cont : ContinuousOn (Function.uncurry Φ) Kbox := by
      have hcE : Continuous (fun p : ℝ × ℝ ↦ E_t p.1) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
      have hcW : ContinuousOn (Function.uncurry W) Kbox := hW_reg.continuousOn.mono
        (prod_mono (fun τ hτ ↦ hδ.1.trans_le hτ.1) (subset_univ _))
      have hcP : Continuous (fun p : ℝ × ℝ ↦ η * (p.2 ^ 2 + m * (p.1 - δ))) :=
        continuous_const.mul ((continuous_snd.pow 2).add
          (continuous_const.mul (continuous_fst.sub continuous_const)))
      exact (((hcE.continuousOn.mul (hcW.sub continuousOn_const)).sub
        continuousOn_const).sub continuousOn_const).sub hcP.continuousOn
    obtain ⟨⟨t₀, x₀⟩, hp₀K, hp₀_max⟩ := hK_cpt.exists_isMaxOn
      ⟨(δ, 0), ⟨le_rfl, hδ.2.le⟩, ⟨by linarith, by linarith⟩⟩ hΦ_cont
    have hp₀_nonpos : Φ t₀ x₀ ≤ 0 := by
      by_contra hpos; push Not at hpos
      have ht₀_gt : δ < t₀ := lt_of_le_of_ne hp₀K.1.1 fun heq ↦ by
        rw [← heq] at hpos; exact (h_init x₀).not_gt hpos
      have ht₀_pos : 0 < t₀ := hδ.1.trans ht₀_gt
      have hx₀_Ioo : x₀ ∈ Ioo (-R) R := abs_lt.mp (by
        by_contra hge; push Not at hge; exact (h_far hp₀K.1 hge).not_gt hpos)
      have hEt₀_pos : 0 < E_t t₀ := exp_pos _
      have hEW_pos : 0 < E_t t₀ * (W t₀ x₀ - 1) := by
        have hkδ_nn : 0 ≤ K₀ * δ := mul_nonneg hK₀_nn hδ.1.le
        have hpen_nn : 0 ≤ η * (x₀ ^ 2 + m * (t₀ - δ)) :=
          mul_nonneg hη.le
            (add_nonneg (sq_nonneg x₀) (mul_nonneg hm.le (sub_nonneg.mpr ht₀_gt.le)))
        dsimp [Φ] at hpos; linarith
      have hW_mem : W t₀ x₀ ∈ Icc (1 : ℝ) MT :=
        ⟨by linarith [pos_of_mul_pos_right hEW_pos hEt₀_pos.le], hW_MT t₀ ⟨ht₀_pos, hp₀K.1.2⟩ x₀⟩
      have hE_deriv : HasDerivAt E_t (-(L + 1) * E_t t₀) t₀ :=
        ((((hasDerivAt_id t₀).sub_const δ).const_mul (-(L + 1))).congr_deriv
          (mul_one _)).exp.congr_deriv (by dsimp [E_t]; ring)
      have hpen_t_deriv : HasDerivAt (fun τ ↦ η * (x₀ ^ 2 + m * (τ - δ))) (η * m) t₀ :=
        (((((hasDerivAt_id t₀).sub_const δ).const_mul m).congr_deriv (mul_one _)).const_add
          (x₀ ^ 2) |>.const_mul η).congr_deriv (by ring)
      have hW_dt := (hW_reg.differentiableAt_time t₀ ht₀_pos x₀).hasDerivAt
      have hΦ_t_deriv : HasDerivAt (fun τ ↦ Φ τ x₀)
          (-(L + 1) * E_t t₀ * (W t₀ x₀ - 1) + E_t t₀ * deriv (fun τ ↦ W τ x₀) t₀ - η * m) t₀ :=
        ((((hE_deriv.mul (hW_dt.sub_const 1)).sub_const (K₀ * δ)).sub_const ε).sub
          hpen_t_deriv).congr_deriv (by ring)
      have hloc_t : IsLocalMaxOn (fun τ ↦ Φ τ x₀) (Iic t₀) t₀ := by
        have hnhds_Iic : Icc δ t₀ ∈ 𝓝[≤] t₀ :=
          mem_nhdsWithin.mpr ⟨Ioo δ (t₀ + 1), isOpen_Ioo, ⟨ht₀_gt, by linarith⟩,
            fun τ ⟨h1, h2⟩ ↦ ⟨h1.1.le, h2⟩⟩
        filter_upwards [hnhds_Iic] with τ hτ
        exact @hp₀_max (τ, x₀) ⟨⟨hτ.1, hτ.2.trans hp₀K.1.2⟩, hp₀K.2⟩
      have hdt_nonneg := hloc_t.hasDerivWithinAt_Iic_nonneg hΦ_t_deriv.hasDerivWithinAt
      have hW_cd2 : ContDiff ℝ 2 (W t₀) := hW_reg.contDiff_space t₀ ht₀_pos
      have hΦ_y1 (z : ℝ) : HasDerivAt (Φ t₀) (E_t t₀ * deriv (W t₀) z - 2 * η * z) z := by
        have hWz := (hW_cd2.differentiable (by norm_num) z).hasDerivAt
        have hpen_z : HasDerivAt (fun w ↦ η * (w ^ 2 + m * (t₀ - δ))) (2 * η * z) z :=
          ((((hasDerivAt_pow 2 z).add_const (m * (t₀ - δ))).const_mul η)).congr_deriv
            (by push_cast; ring)
        exact ((((hWz.sub_const 1).const_mul (E_t t₀)).sub_const (K₀ * δ)).sub_const ε |>.sub
          hpen_z).congr_deriv (by ring)
      have hd1_diff : DifferentiableAt ℝ (deriv (W t₀)) x₀ := by
        simpa [iteratedDeriv_one] using hW_cd2.differentiable_iteratedDeriv' 1 x₀
      have hdxx_Φ : deriv (deriv (Φ t₀)) x₀ = E_t t₀ * deriv (deriv (W t₀)) x₀ - 2 * η := by
        rw [show deriv (Φ t₀) = fun z ↦ E_t t₀ * deriv (W t₀) z - 2 * η * z from
          funext fun z ↦ (hΦ_y1 z).deriv]
        exact ((hd1_diff.hasDerivAt.const_mul (E_t t₀)).sub
          (((hasDerivAt_id x₀).const_mul (2 * η)).congr_deriv (mul_one _))).deriv
      have hloc_x : IsLocalMax (Φ t₀) x₀ := by
        filter_upwards [Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2] with z hz
        exact @hp₀_max (t₀, z) ⟨hp₀K.1, Ioo_subset_Icc_self hz⟩
      have hdxx_bound : E_t t₀ * deriv (deriv (W t₀)) x₀ ≤ 2 * η := by
        linarith [TauCeti.deriv_deriv_nonpos_of_isLocalMax (hΦ_y1 x₀).continuousAt hloc_x, hdxx_Φ]
      have hpde := continuousMildSolution_pde_norm hm hs hq hμ hfi ht₀_pos x₀
      have hF_le : (∑' k : ℕ, reactionTerm s qPos qNeg μ (u t₀ x₀) k) ≤ L * (W t₀ x₀ - 1) :=
        ((tsum_reactionTerm_le_mul_sub hs hq hμ
          (continuousMildSolution_nonneg hm hs hq hμ hfi ht₀_pos.le x₀)).trans_eq
          (hQ_eval _).symm).trans (hQ_lip (W t₀ x₀) hW_mem)
      change deriv (fun τ ↦ W τ x₀) t₀ = (m / 2) * deriv (deriv (W t₀)) x₀ +
        ∑' k : ℕ, reactionTerm s qPos qNeg μ (u t₀ x₀) k at hpde
      have hdiff_term : E_t t₀ * ((m / 2) * deriv (deriv (W t₀)) x₀) ≤ η * m := by
        linarith [mul_le_mul_of_nonneg_left hdxx_bound (show 0 ≤ m / 2 by positivity)]
      have hreac_term : E_t t₀ * (∑' k : ℕ, reactionTerm s qPos qNeg μ (u t₀ x₀) k) ≤
          L * E_t t₀ * (W t₀ x₀ - 1) := by
        linarith [mul_le_mul_of_nonneg_left hF_le hEt₀_pos.le]
      have hEdt : E_t t₀ * deriv (fun τ ↦ W τ x₀) t₀ ≤ η * m + L * E_t t₀ * (W t₀ x₀ - 1) := by
        rw [hpde, mul_add]; linarith
      linarith
    by_cases hy : y ∈ Icc (-R) R
    · exact (@hp₀_max (T, y) ⟨⟨hδ.2.le, le_rfl⟩, hy⟩).trans hp₀_nonpos
    · have hy_abs : R ≤ |y| := by
        by_contra hlt; exact hy (Ioo_subset_Icc_self (abs_lt.mp (lt_of_not_ge hlt)))
      exact (h_far ⟨hδ.2.le, le_rfl⟩ hy_abs).le
  have hδ_bound {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) T) :
      exp (-(L + 1) * (T - δ)) * (W T x - 1) ≤ K₀ * δ := by
    by_contra hgt; push Not at hgt
    let gap : ℝ := exp (-(L + 1) * (T - δ)) * (W T x - 1) - K₀ * δ
    have hgap_pos : 0 < gap := sub_pos.mpr hgt
    let ε : ℝ := gap / 3
    have hε : 0 < ε := by dsimp [ε]; positivity
    let D : ℝ := x ^ 2 + m * (T - δ) + 1
    have hD_pos : 0 < D := by
      have : 0 ≤ m * (T - δ) := mul_nonneg hm.le (sub_nonneg.mpr hδ.2.le)
      dsimp [D]; positivity
    have hη : 0 < ε / D := div_pos hε hD_pos
    have hbar := hbarrier hδ hε hη x
    have hη_le : (ε / D) * (x ^ 2 + m * (T - δ)) ≤ ε :=
      (mul_le_mul_of_nonneg_left (by dsimp [D]; linarith) hη.le).trans_eq
        (div_mul_cancel₀ ε hD_pos.ne')
    dsimp [gap, ε] at hbar hη_le hgap_pos; linarith
  let δSeq (n : ℕ) : ℝ := T / ((n : ℝ) + 2)
  have hδSeq_mem (n : ℕ) : δSeq n ∈ Ioo (0 : ℝ) T := by
    have hn_pos : 0 < (n : ℝ) + 2 := by positivity
    exact ⟨div_pos hT hn_pos,
      (div_lt_iff₀ hn_pos).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hδSeq_lim : Tendsto δSeq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hlhs_lim : Tendsto (fun n : ℕ ↦ exp (-(L + 1) * (T - δSeq n)) * (W T x - 1))
      atTop (𝓝 (exp (-(L + 1) * (T - 0)) * (W T x - 1))) :=
    ((Real.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds.sub hδSeq_lim).const_mul (-(L + 1)))).mul_const (W T x - 1)
  have hlim_le := le_of_tendsto_of_tendsto hlhs_lim (hδSeq_lim.const_mul K₀)
    (Filter.Eventually.of_forall fun n ↦ hδ_bound (hδSeq_mem n))
  rw [sub_zero, mul_zero] at hlim_le
  linarith [nonpos_of_mul_nonpos_right hlim_le (exp_pos (-(L + 1) * T))]

/-- Uniform total-mass bound $\sup_{T \ge 0} \|u(T, \cdot)\|_{L_\infty(\mathbb{R}; \ell_1)} \le 1$
for `continuousMildSolution` under a monostable reaction term and controlled initial profile. -/
theorem uniform_bound_total_mass {m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ)
    {f : ℝ → ℓ¹(ℕ, ℝ)} (hf : IsControlledInitialProfile f) :
    (⨆ T ∈ Ici (0 : ℝ), eLpNorm (continuousMildSolution m s qPos qNeg μ f T) ⊤ volume) ≤ 1 := by
  have hs := hmono.fitness; have hq := hmono.poly
  have hμ : μ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmono.mu_mem
  have hfi := hf.initial
  refine iSup₂_le fun T (hT : 0 ≤ T) ↦ ?_
  rcases hT.eq_or_lt with rfl | hT_pos
  · rw [show continuousMildSolution m s qPos qNeg μ f 0 = f from
      funext (continuousMildSolution_zero hm hs hq hμ hfi)]
    exact hf.eLpNorm_le_one
  · have huT_meas : AEStronglyMeasurable
        (continuousMildSolution m s qPos qNeg μ f T) volume :=
      ((continuousMildSolution_continuousOn hm hs hq hμ hfi).comp_continuous
        (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨hT_pos, mem_univ x⟩).stronglyMeasurable.aestronglyMeasurable
    rw [eLpNorm_exponent_top huT_meas]
    simpa using eLpNormEssSup_le_of_ae_bound (C := 1) (Filter.Eventually.of_forall fun x ↦
      continuousMildSolution_norm_le_one hm hmono hf hT_pos x)

end Papers.arxiv_2607_12864
