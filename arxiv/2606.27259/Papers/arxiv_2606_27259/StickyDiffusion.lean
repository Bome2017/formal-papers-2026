module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenqi Jiang, Miranda Holmes-Cerfon, "A
   modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion",
   arXiv:2606.27259v1, https://arxiv.org/abs/2606.27259. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_27259.Operators
public import Papers.arxiv_2606_27259.ForwardBackward
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Process.StochasticInterval

/-!
# Sticky Diffusion Feynman-Kac Representation and Wiener-Space Witnesses

This module completes the formalization of Section 2 of Chenqi Jiang and Miranda Holmes-Cerfon,
*"A modified Euler-Maruyama method to simulate a one-dimensional sticky diffusion"*
(`arXiv:2606.27259v1`), in Lean under standard Lean axioms, re-exporting
`Papers.arxiv_2606_27259.Operators` and `Papers.arxiv_2606_27259.ForwardBackward`:

1. **Proposition 2.1 (`prop_backward_feynman_kac`)**: proved for any sticky diffusion `(X, L)`
   and classical bounded solution `u` to the backward Kolmogorov equation on `[0, T] × [0, ∞)`
   by extending `u(τ_i, ·)` to `C²(ℝ)` via `hestenesExt`, applying `IsItoProcess.comp_contDiff`
   on refining time partitions of `[t, T]`, applying FTC in time, passing to `L²` Itô-isometry
   limits along a subsequence, and applying pathwise dominated convergence.
2. **Domain-authentic witnesses on Wiener space (`stdWienerInfinitePi`)**:
   * `exists_stickyDiffusion_gbm_witness`: geometric Brownian motion `exp(W_t - t / 2)` solving
     `IsStickyDiffusion`, paired with the constant backward solution `u = 1` and its Feynman-Kac
     conditional expectation.
   * `exists_nontrivial_backwardPDESolution_witness`: explicit nontrivial solution
     `u(t, x) = exp(t / 2 - x)` satisfying the backward PDE and sticky boundary condition.
   * `exists_not_isStickyDiffusion_wrong_drift`: separation showing `exp(W_t)` without `-t / 2`
     is not a sticky diffusion.
   * `exists_not_isBackwardPDESolution_wrong_kappa`: separation showing `κ = 2` fails the
     sticky boundary condition for `u(t, x) = exp(t / 2 - x)`.

## Source correspondence

* `main.tex`, Section 2.2 (Proposition 2.1, `\eqref{eq:back}`,
  `\eqref{eq:BC}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Interval

namespace Papers.arxiv_2606_27259

section FeynmanKac

private lemma sum_fin_sub {n : ℕ} (f : ℕ → ℝ) :
    (∑ i : Fin n, (f (i.1 + 1) - f i.1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; ring

private lemma brownianIntegrable_finset_sum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {ι : Type*}
    (s : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ) (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa [Finset.sum_empty] using
      (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, MemLp.zero⟩
  | @insert a s' ha ih =>
    have hsum_eq : (fun t ω ↦ ∑ i ∈ insert a s', H i t ω) =
        H a + fun t ω ↦ ∑ i ∈ s', H i t ω := by
      ext t ω; simp [Finset.sum_insert ha]
    rw [hsum_eq]
    exact (hH a (mem_insert_self a s')).add (ih fun i hi ↦ hH i (mem_insert_of_mem hi))

private lemma itoIntegral_finset_sum_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ι : Type*} (s : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ) (hH : ∀ i ∈ s, BrownianIntegrable ℱ P (H i)) :
    (fun t ω ↦ ∑ i ∈ s, hW.itoIntegral (H i) t ω) ≡ᵐ[P]
      hW.itoIntegral (fun t ω ↦ ∑ i ∈ s, H i t ω) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction s using Finset.induction with
  | empty =>
    have h0 : (fun _ _ ↦ (0 : ℝ)) ≡ᵐ[P] hW.itoIntegral (fun _ _ ↦ (0 : ℝ)) :=
      (hW.itoIntegral_zero_indist hc).symm
    simpa [Finset.sum_empty] using h0
  | @insert a s ha ih =>
    have ha_bi : BrownianIntegrable ℱ P (H a) := hH a (mem_insert_self a s)
    have hH_s : ∀ i ∈ s, BrownianIntegrable ℱ P (H i) := fun i hi ↦ hH i (mem_insert_of_mem hi)
    have hs_bi : BrownianIntegrable ℱ P (fun t ω ↦ ∑ i ∈ s, H i t ω) :=
      brownianIntegrable_finset_sum s H hH_s
    have hadd := hW.itoIntegral_add_indist hc ha_bi hs_bi
    have hsum_eq : (H a + fun t ω ↦ ∑ i ∈ s, H i t ω) =
        fun t ω ↦ ∑ i ∈ insert a s, H i t ω := by
      ext t ω; simp [Finset.sum_insert ha]
    rw [hsum_eq] at hadd
    filter_upwards [ih hH_s, hadd] with ω h1 h2 t
    simp only [Finset.sum_insert ha, h1 t, Pi.add_apply] at h2 ⊢
    exact (h2 t).symm

private lemma itoIntegral_Ioc_eq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    {s₀ s₁ T : ℝ≥0} (hs₀ : s₀ ≤ s₁) (hs₁ : s₁ ≤ T) :
    (fun ω ↦ hW.itoIntegral H s₁ ω - hW.itoIntegral H s₀ ω) =ᵐ[P] fun ω ↦
      hW.itoIntegral (fun r ω' ↦ if r ∈ Set.Ioc s₀ s₁ then H r ω' else 0) T ω := by
  have h1 := (hW.itoIntegral_indicator_Iic_indist hc hH s₁).ae_eq_eval T
  have h0 := (hW.itoIntegral_indicator_Iic_indist hc hH s₀).ae_eq_eval T
  have hsub := (hW.itoIntegral_sub_indist hc (hH.ite_le_const s₁) (hH.ite_le_const s₀)).ae_eq_eval T
  have hfn : ((fun r ω' ↦ if r ≤ s₁ then H r ω' else 0) -
      fun r ω' ↦ if r ≤ s₀ then H r ω' else 0) =
      fun r ω' ↦ if r ∈ Set.Ioc s₀ s₁ then H r ω' else 0 := by
    ext r ω'; simp only [Pi.sub_apply, Set.mem_Ioc]
    by_cases h1r : r ≤ s₁ <;> by_cases h0r : r ≤ s₀
    · simp [h1r, h0r, not_lt.mpr h0r]
    · simp [h1r, h0r, lt_of_not_ge h0r]
    · exact absurd (h0r.trans hs₀) h1r
    · simp [h1r, h0r]
  rw [hfn] at hsub
  filter_upwards [h1, h0, hsub] with ω he1 he0 hesub
  have he1' : hW.itoIntegral (fun r ω' ↦ if r ≤ s₁ then H r ω' else 0) T ω =
      hW.itoIntegral H (min T s₁) ω := he1
  have he0' : hW.itoIntegral (fun r ω' ↦ if r ≤ s₀ then H r ω' else 0) T ω =
      hW.itoIntegral H (min T s₀) ω := he0
  have hesub' : hW.itoIntegral (fun r ω' ↦ if r ∈ Set.Ioc s₀ s₁ then H r ω' else 0) T ω =
      hW.itoIntegral (fun r ω' ↦ if r ≤ s₁ then H r ω' else 0) T ω -
      hW.itoIntegral (fun r ω' ↦ if r ≤ s₀ then H r ω' else 0) T ω := hesub
  rw [min_eq_right hs₁] at he1'
  rw [min_eq_right (hs₀.trans hs₁)] at he0'
  rw [hesub', he1', he0']

private lemma existsUnique_Ioc_partition {t T : ℝ≥0} (ht : t < T) (m : ℕ) {r : ℝ≥0}
    (hr : r ∈ Set.Ioc t T) :
    let τ : ℕ → ℝ≥0 := fun i ↦ t + (i : ℝ≥0) * (T - t) / (m + 1 : ℝ≥0)
    ∃ i : Fin (m + 1), r ∈ Set.Ioc (τ i.1) (τ (i.1 + 1)) ∧
      ∀ j : Fin (m + 1), r ∈ Set.Ioc (τ j.1) (τ (j.1 + 1)) → j = i := by
  intro τ
  have hτ_mono : Monotone τ := fun i j hij ↦
    add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le) t
  have hτ0 : τ 0 = t := by simp [τ]
  have hτN : τ (m + 1) = T := by
    dsimp [τ]; push_cast
    rw [mul_div_cancel_left₀ _ (by positivity), add_tsub_cancel_of_le ht.le]
  have hex : ∃ i < m + 1, r ∈ Set.Ioc (τ i) (τ (i + 1)) := by
    by_contra hnone; push Not at hnone
    have hlt (k : ℕ) (hk : k ≤ m + 1) : τ k < r := by
      induction k with
      | zero => exact hτ0 ▸ hr.1
      | succ p ih =>
        exact lt_of_not_ge fun hge ↦ hnone p hk ⟨ih (Nat.le_of_succ_le hk), hge⟩
    exact not_lt_of_ge (hτN ▸ hr.2) (hlt (m + 1) le_rfl)
  obtain ⟨i, hi, hri⟩ := hex
  refine ⟨⟨i, hi⟩, hri, fun j hj ↦ ?_⟩
  by_contra hne
  have hne' : j.1 ≠ i := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact not_lt_of_ge (hj.2.trans (hτ_mono (Nat.succ_le_of_lt hlt))) hri.1
  · exact not_lt_of_ge (hri.2.trans (hτ_mono (Nat.succ_le_of_lt hgt))) hj.1

private lemma integral_Ioc_nnvolume_eq_interval {u v : ℝ≥0} (huv : u ≤ v) {f : ℝ → ℝ} :
    ∫ r in Set.Ioc u v, f (r : ℝ) ∂nnvolume = ∫ r in (u : ℝ)..v, f r := by
  have hmap : (nnvolume.restrict (Set.Ioc u v)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Set.Ioc (u : ℝ) v) := by
    have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Set.Ioc (u : ℝ) v) = Set.Ioc u v := by
      ext s; simp [Set.mem_Ioc]
    rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
      map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr u.coe_nonneg)))]
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr huv), ← hmap,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]

private lemma prop_backward_feynman_kac_ito {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b σ : ℝ → ℝ} {κ : ℝ} {X L : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {φ : ℝ → ℝ} {u u_t u_x u_xx : ℝ → ℝ → ℝ}
    (hX : IsStickyDiffusion ℱ W P b σ κ X L)
    (hsol : IsBackwardPDESolution b σ κ (T : ℝ) φ u u_t u_x u_xx)
    {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω ↦ u (T : ℝ) (X T ω) - u (t : ℝ) (X t ω)) =ᵐ[P] fun ω ↦
      hX.isItoProcess.isFilteredPreBrownian.itoIntegral
        (fun s ω' ↦ if t < s ∧ s ≤ T ∧ 0 < X s ω' then
          σ (X s ω') * u_x (s : ℝ) (X s ω') else 0) T ω := by
  classical
  let hW := hX.isItoProcess.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hcW := hX.isItoProcess.ae_continuous_W
  let μ_X : ℝ≥0 → Ω → ℝ := fun s ω ↦
    (if 0 < X s ω then b (X s ω) else 0) + (if X s ω = 0 then (σ (X s ω) ^ 2 / 2) / κ else 0)
  let σ_X : ℝ≥0 → Ω → ℝ := fun s ω ↦ if 0 < X s ω then σ (X s ω) else 0
  let ux_ext : ℝ × ℝ → ℝ := fun p ↦ u_x (min (max p.1 0) (T : ℝ)) (max p.2 0)
  have hux_ext_cont : Continuous ux_ext :=
    hsol.continuousOn_u_x.comp_continuous
      (((continuous_fst.max continuous_const).min continuous_const).prodMk
        (continuous_snd.max continuous_const))
      fun p ↦ ⟨⟨le_min (le_max_right p.1 0) hsol.pos_T.le, min_le_right _ _⟩,
        le_max_right p.2 0⟩
  let H_lim : ℝ≥0 → Ω → ℝ := fun s ω' ↦
    if t < s ∧ s ≤ T ∧ 0 < X s ω' then σ (X s ω') * u_x (s : ℝ) (X s ω') else 0
  have hH_lim_eq : H_lim = fun s ω' ↦
      if s ∈ Set.Ioc t T then ux_ext ((s : ℝ), X s ω') * σ_X s ω' else 0 := by
    ext s ω'
    by_cases hs : s ∈ Set.Ioc t T
    · by_cases hx : 0 < X s ω'
      · have hext : ux_ext ((s : ℝ), X s ω') = u_x (s : ℝ) (X s ω') := by
          dsimp [ux_ext]
          rw [max_eq_left s.coe_nonneg, min_eq_left (NNReal.coe_le_coe.mpr hs.2),
            max_eq_left hx.le]
        simp [H_lim, hs, hs.1, hs.2, hx, σ_X, hext, mul_comm]
      · simp [H_lim, hs, hx, σ_X]
    · have hnot : ¬ (t < s ∧ s ≤ T ∧ 0 < X s ω') := fun h ↦ hs ⟨h.1, h.2.1⟩
      simp [H_lim, hs, hnot]
  obtain ⟨C₀, hC₀⟩ := hsol.bdd_sigma_mul_u_x
  let C' : ℝ := max C₀ 0
  have hC'_nn : 0 ≤ C' := le_max_right C₀ 0
  have hH_lim_pred : IsStronglyPredictable ℱ H_lim := by
    rw [hH_lim_eq]
    have hux_pred : IsStronglyPredictable ℱ (fun s ω ↦ ux_ext ((s : ℝ), X s ω)) :=
      ((hux_ext_cont.measurable.comp ((NNReal.continuous_coe.measurable.comp
        ℱ.measurable_fst_predictable).prodMk
        hX.isItoProcess.isStronglyPredictable_X.measurable)).stronglyMeasurable)
    have hmul : IsStronglyPredictable ℱ (fun s ω ↦ ux_ext ((s : ℝ), X s ω) * σ_X s ω) :=
      hux_pred.mul hX.isItoProcess.locallyBrownianIntegrable_diff.isStronglyPredictable
    simpa only [Set.mem_Ioc, Function.const_apply, WithTop.coe_lt_coe, WithTop.coe_le_coe] using
      hmul.ite_Ioc (isStoppingTime_const ℱ t) (isStoppingTime_const ℱ T)
  have hH_lim_bdd (s : ℝ≥0) (ω : Ω) : |H_lim s ω| ≤ C' := by
    dsimp [H_lim]; split_ifs with h
    · exact (hC₀ (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr h.2.1⟩ (X s ω)
        h.2.2.le).trans (le_max_left _ _)
    · simpa [abs_zero] using hC'_nn
  have hH_lim_bi : BrownianIntegrable ℱ P H_lim :=
    ⟨hH_lim_pred, fun _ ↦ MemLp.of_bound
      (hH_lim_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable C'
      (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hH_lim_bdd p.1 p.2)⟩
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · have hzero : Function.uncurry H_lim = 0 := by
      ext ⟨s, ω⟩; dsimp [Function.uncurry, H_lim]
      rw [ite_eq_right]; rintro ⟨h1, h2, _⟩; exact not_lt_of_ge h2 h1
    have hI0 : hW.itoIntegral H_lim t =ᵐ[P] 0 := by
      refine (eLpNorm_eq_zero_iff two_ne_zero).mp ?_
      rw [hW.eLpNorm_itoIntegral_eq hcW hH_lim_bi t, hzero, eLpNorm_zero]
    filter_upwards [hI0] with ω hω
    have hω' : hW.itoIntegral H_lim t ω = 0 := hω
    rw [hω', sub_self]
  · obtain ⟨Cut, hCut⟩ := hsol.bdd_u_t
    obtain ⟨Cux, hCux⟩ := hsol.bdd_u_x
    obtain ⟨Cuxx, hCuxx⟩ := hsol.bdd_u_xx
    let Cut' := max Cut 0
    let Cux' := max Cux 0
    let Cuxx' := max Cuxx 0
    let τ (m i : ℕ) : ℝ≥0 := t + (i : ℝ≥0) * (T - t) / (m + 1 : ℝ≥0)
    have hτ_mono (m : ℕ) : Monotone (τ m) := fun i j hij ↦
      add_le_add_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le) zero_le) t
    have hτ0 (m : ℕ) : τ m 0 = t := by simp [τ]
    have hτN (m : ℕ) : τ m (m + 1) = T := by
      dsimp [τ]; push_cast
      rw [mul_div_cancel_left₀ _ (by positivity), add_tsub_cancel_of_le ht]
    have hτ_le_T (m : ℕ) {i : ℕ} (hi : i ≤ m + 1) : τ m i ≤ T := hτN m ▸ hτ_mono m hi
    have hτ_mem (m : ℕ) {i : ℕ} (hi : i ≤ m + 1) : (τ m i : ℝ) ∈ Set.Icc 0 (T : ℝ) :=
      ⟨(τ m i).coe_nonneg, NNReal.coe_le_coe.mpr (hτ_le_T m hi)⟩
    let G (m : ℕ) (i : Fin (m + 1)) : ℝ → ℝ := hestenesExt (u (τ m i.1 : ℝ))
    have hG_props (m : ℕ) (i : Fin (m + 1)) : ContDiff ℝ 2 (G m i) ∧
        ∀ x ∈ Set.Ici (0 : ℝ), G m i x = u (τ m i.1 : ℝ) x ∧
          deriv (G m i) x = u_x (τ m i.1 : ℝ) x ∧
          deriv (deriv (G m i)) x = u_xx (τ m i.1 : ℝ) x := by
      have hi_mem := hτ_mem m i.isLt.le
      exact contDiff_hestenesExt (hsol.hasDerivWithinAt_x _ hi_mem)
        (hsol.hasDerivWithinAt_xx _ hi_mem)
        (hsol.continuousOn_u_xx.comp (continuousOn_const.prodMk continuousOn_id)
          fun x hx ↦ ⟨hi_mem, hx⟩)
    let H_piece (m : ℕ) (i : Fin (m + 1)) (s : ℝ≥0) (ω : Ω) : ℝ :=
      if s ∈ Set.Ioc (τ m i.1) (τ m (i.1 + 1)) then
        u_x (τ m i.1 : ℝ) (X s ω) * σ_X s ω else 0
    have hH_piece_bi (m : ℕ) (i : Fin (m + 1)) : BrownianIntegrable ℱ P (H_piece m i) := by
      have hi_mem := hτ_mem m i.isLt.le
      have hG_cd := (hG_props m i).1
      have hcomp := hX.isItoProcess.comp_contDiff hG_cd
      have heq_fn : H_piece m i = fun s ω ↦
          if s ≤ τ m (i.1 + 1) then (if s ≤ τ m i.1 then 0 else
            deriv (G m i) (X s ω) * σ_X s ω) else 0 := by
        ext s ω; dsimp [H_piece]
        by_cases h1 : s ≤ τ m (i.1 + 1) <;> by_cases h0 : s ≤ τ m i.1
        · have hnot : s ∉ Set.Ioc (τ m i.1) (τ m (i.1 + 1)) := fun h ↦ not_lt.mpr h0 h.1
          rw [ite_eq_right hnot, ite_eq_left h1, ite_eq_left h0]
        · have hmem : s ∈ Set.Ioc (τ m i.1) (τ m (i.1 + 1)) := ⟨lt_of_not_ge h0, h1⟩
          rw [ite_eq_left hmem, ite_eq_left h1, ite_eq_right h0]
          by_cases hx : 0 < X s ω
          · rw [((hG_props m i).2 (X s ω) hx.le).2.1]
          · simp [σ_X, hx]
        · have hnot : s ∉ Set.Ioc (τ m i.1) (τ m (i.1 + 1)) := fun h ↦ h1 h.2
          rw [ite_eq_right hnot, ite_eq_right h1]
        · have hnot : s ∉ Set.Ioc (τ m i.1) (τ m (i.1 + 1)) := fun h ↦ h1 h.2
          rw [ite_eq_right hnot, ite_eq_right h1]
      have hsub_fn : (fun s ω ↦ if s ≤ τ m (i.1 + 1) then
            deriv (G m i) (X s ω) * σ_X s ω else 0) -
          (fun s ω ↦ if s ≤ τ m i.1 then deriv (G m i) (X s ω) * σ_X s ω else 0) =
          H_piece m i := by
        rw [heq_fn]; ext s ω; simp only [Pi.sub_apply]
        by_cases h1 : s ≤ τ m (i.1 + 1) <;> by_cases h0 : s ≤ τ m i.1
        · simp [h1, h0]
        · simp [h1, h0]
        · exact absurd (h0.trans (hτ_mono m (Nat.le_succ i.1))) h1
        · simp [h1, h0]
      have hfull_pred : IsStronglyPredictable ℱ
          (fun s ω ↦ deriv (G m i) (X s ω) * σ_X s ω) :=
        hcomp.locallyBrownianIntegrable_diff.isStronglyPredictable
      have hfull_bdd (s : ℝ≥0) (ω : Ω) : |deriv (G m i) (X s ω) * σ_X s ω| ≤ C' := by
        by_cases hx : 0 < X s ω
        · dsimp [σ_X]
          rw [ite_eq_left hx, ((hG_props m i).2 (X s ω) hx.le).2.1, mul_comm]
          exact (hC₀ (τ m i.1 : ℝ) hi_mem (X s ω) hx.le).trans (le_max_left C₀ 0)
        · simp [σ_X, hx, hC'_nn]
      have hfull_bi : BrownianIntegrable ℱ P (fun s ω ↦ deriv (G m i) (X s ω) * σ_X s ω) :=
        ⟨hfull_pred, fun _ ↦ MemLp.of_bound
          (hfull_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable C'
          (.of_forall fun p ↦ by
            simpa [Real.norm_eq_abs, Function.uncurry] using hfull_bdd p.1 p.2)⟩
      rw [← hsub_fn]
      exact (hfull_bi.ite_le_const (τ m (i.1 + 1))).sub (hfull_bi.ite_le_const (τ m i.1))
    let H_m (m : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := ∑ i : Fin (m + 1), H_piece m i s ω
    have hH_m_bi (m : ℕ) : BrownianIntegrable ℱ P (H_m m) :=
      brownianIntegrable_finset_sum Finset.univ (H_piece m) fun i _ ↦ hH_piece_bi m i
    have hH_m_bdd (m : ℕ) (s : ℝ≥0) (ω : Ω) : |H_m m s ω| ≤ C' := by
      by_cases hs : s ∈ Set.Ioc t T
      · obtain ⟨i₀, hi₀_mem, hi₀_uniq⟩ := existsUnique_Ioc_partition ht_lt m hs
        dsimp [H_m]
        rw [Finset.sum_eq_single i₀ (fun j _ hne ↦ by
          dsimp [H_piece]; exact ite_eq_right fun hj ↦ hne (hi₀_uniq j hj))
          (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
        dsimp [H_piece]; rw [ite_eq_left hi₀_mem]
        by_cases hx : 0 < X s ω
        · simp only [σ_X, hx, ↓reduceIte]; rw [mul_comm]
          exact (hC₀ (τ m i₀.1 : ℝ) (hτ_mem m i₀.isLt.le) (X s ω) hx.le).trans
            (le_max_left _ _)
        · simp [σ_X, hx, hC'_nn]
      · have hzero : H_m m s ω = 0 := by
          dsimp [H_m]; refine Finset.sum_eq_zero fun i _ ↦ ?_
          dsimp [H_piece]; refine ite_eq_right fun hi ↦ hs ?_
          exact ⟨(hτ0 m ▸ hτ_mono m (Nat.zero_le i.1)).trans_lt hi.1,
            hi.2.trans (hτ_le_T m (Nat.succ_le_of_lt i.isLt))⟩
        rw [hzero, abs_zero]; exact hC'_nn
    have hH_m_L2 : Tendsto (fun m ↦ ∫ p, (H_m m p.1 p.2 - H_lim p.1 p.2) ^ 2
        ∂((timeMeasure T).prod P)) atTop (𝓝 0) := by
      rw [← integral_zero (μ := (timeMeasure T).prod P) (ℝ≥0 × Ω) ℝ]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * C') ^ 2)
        (fun m ↦ (((hH_m_bi m).memLp_timeMeasure T).sub
          (hH_lim_bi.memLp_timeMeasure T)).aestronglyMeasurable.pow 2)
        (integrable_const _) (fun m ↦ .of_forall fun p ↦ ?_) (.of_forall fun ⟨s, ω⟩ ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |H_m m p.1 p.2 - H_lim p.1 p.2| ≤ 2 * C' :=
          (abs_sub _ _).trans (by linarith [hH_m_bdd m p.1 p.2, hH_lim_bdd p.1 p.2])
        rw [← sq_abs (H_m m p.1 p.2 - H_lim p.1 p.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      · by_cases hs : s ∈ Set.Ioc t T
        · by_cases hx : 0 < X s ω
          · have h_tend : Tendsto (fun m ↦ H_m m s ω) atTop (𝓝 (H_lim s ω)) := by
              choose idx hidx_mem hidx_uniq using fun m ↦ existsUnique_Ioc_partition ht_lt m hs
              have hτ_tend : Tendsto (fun m ↦ (τ m (idx m).1 : ℝ)) atTop (𝓝 (s : ℝ)) := by
                refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
                  (g := fun m : ℕ ↦ ((T - t : ℝ≥0) : ℝ) / ((m : ℝ) + 1))
                  (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_)
                · rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg
                    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hidx_mem m).1.le))]
                  have hstep : (τ m ((idx m).1 + 1) : ℝ) - (τ m (idx m).1 : ℝ) =
                      ((T - t : ℝ≥0) : ℝ) / ((m : ℝ) + 1) := by
                    dsimp [τ]; push_cast; ring
                  linarith [NNReal.coe_le_coe.mpr (hidx_mem m).2]
                · exact tendsto_const_nhds.div_atTop
                    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              have hcont_slice : ContinuousWithinAt (fun r : ℝ ↦ u_x r (X s ω))
                  (Set.Icc 0 (T : ℝ)) (s : ℝ) :=
                (hsol.continuousOn_u_x.comp (continuousOn_id.prodMk continuousOn_const)
                  fun r hr ↦ ⟨hr, hx.le⟩) (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
              have hux_tend : Tendsto (fun m ↦ u_x (τ m (idx m).1 : ℝ) (X s ω)) atTop
                  (𝓝 (u_x (s : ℝ) (X s ω))) :=
                hcont_slice.tendsto.comp <|
                  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                    hτ_tend (.of_forall fun m ↦ hτ_mem m (idx m).isLt.le)
              have hH_val : H_lim s ω = u_x (s : ℝ) (X s ω) * σ_X s ω := by
                simp [H_lim, σ_X, hs.1, hs.2, hx, mul_comm]
              rw [hH_val]
              refine (hux_tend.mul_const (σ_X s ω)).congr fun m ↦ ?_
              dsimp [H_m]
              rw [Finset.sum_eq_single (idx m) (fun j _ hne ↦ by
                dsimp [H_piece]; exact ite_eq_right fun hj ↦ hne (hidx_uniq m j hj))
                (fun hm ↦ absurd (Finset.mem_univ (idx m)) hm)]
              dsimp [H_piece]; rw [ite_eq_left (hidx_mem m)]
            simpa only [sub_self, zero_pow two_ne_zero] using
              (h_tend.sub (tendsto_const_nhds (x := H_lim s ω))).pow 2
          · refine tendsto_const_nhds.congr fun m ↦ ?_
            have h1 : H_m m s ω = 0 := by
              dsimp [H_m]; exact Finset.sum_eq_zero fun i _ ↦ by simp [H_piece, σ_X, hx]
            have h2 : H_lim s ω = 0 := by simp [H_lim, hx]
            rw [h1, h2, sub_self, zero_pow two_ne_zero]
        · refine tendsto_const_nhds.congr fun m ↦ ?_
          have h1 : H_m m s ω = 0 := by
            dsimp [H_m]; refine Finset.sum_eq_zero fun i _ ↦ ?_
            dsimp [H_piece]; refine ite_eq_right fun hi ↦ hs ?_
            exact ⟨(hτ0 m ▸ hτ_mono m (Nat.zero_le i.1)).trans_lt hi.1,
              hi.2.trans (hτ_le_T m (Nat.succ_le_of_lt i.isLt))⟩
          have h2 : H_lim s ω = 0 := by
            have hnot : ¬ (t < s ∧ s ≤ T ∧ 0 < X s ω) := fun h ↦ hs ⟨h.1, h.2.1⟩
            simp [H_lim, hnot]
          rw [h1, h2, sub_self, zero_pow two_ne_zero]
    have hIto_L2 : Tendsto (fun m ↦ eLpNorm (hW.itoIntegral (H_m m) T - hW.itoIntegral H_lim T)
        2 P) atTop (𝓝 0) := by
      refine tendsto_eLpNorm_two_zero_of_tendsto_integral_sq
        (fun m ↦ (hW.memLp_itoIntegral hcW (hH_m_bi m) T).sub
          (hW.memLp_itoIntegral hcW hH_lim_bi T)) ?_
      refine hH_m_L2.congr fun m ↦ ?_
      change ∫ p, ((H_m m - H_lim) p.1 p.2) ^ 2 ∂((timeMeasure T).prod P) = _
      rw [← hW.integral_sq_itoIntegral hcW ((hH_m_bi m).sub hH_lim_bi) T]
      exact integral_congr_ae <| (hW.itoIntegral_sub_indist hcW (hH_m_bi m) hH_lim_bi).mono
        fun ω hω ↦ by dsimp only [Pi.sub_apply]; rw [hω T]; rfl
    obtain ⟨ψ, hψ, hIto_ae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hIto_L2).exists_seq_tendsto_ae
    have hpiece_eq (m : ℕ) (i : Fin (m + 1)) :
        (fun ω ↦ u (τ m i.1 : ℝ) (X (τ m (i.1 + 1)) ω) - u (τ m i.1 : ℝ) (X (τ m i.1) ω))
        =ᵐ[P] fun ω ↦
          (∫ q in Set.Ioc (τ m i.1) (τ m (i.1 + 1)),
            (u_x (τ m i.1 : ℝ) (X q ω) * μ_X q ω +
              (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X q ω) * (σ_X q ω) ^ 2) ∂nnvolume) +
          hW.itoIntegral (H_piece m i) T ω := by
      have hi_mem := hτ_mem m i.isLt.le
      have hG_cd := (hG_props m i).1
      have hcomp := hX.isItoProcess.comp_contDiff hG_cd
      have hG_loc := hcomp.locallyBrownianIntegrable_diff
      have hG_bi : BrownianIntegrable ℱ P (fun s ω ↦ deriv (G m i) (X s ω) * σ_X s ω) :=
        ⟨hG_loc.isStronglyPredictable, fun _ ↦ MemLp.of_bound
          (hG_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable C'
          (.of_forall fun p ↦ by
            rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
            by_cases hx : 0 < X p.1 p.2
            · dsimp [σ_X]
              rw [ite_eq_left hx, ((hG_props m i).2 (X p.1 p.2) hx.le).2.1, mul_comm]
              exact (hC₀ (τ m i.1 : ℝ) hi_mem (X p.1 p.2) hx.le).trans (le_max_left C₀ 0)
            · simp [σ_X, hx, hC'_nn])⟩
      have hito_sub := itoIntegral_Ioc_eq_sub hW hcW hG_bi
        (hτ_mono m (Nat.le_succ i.1)) (hτ_le_T m (Nat.succ_le_of_lt i.isLt))
      have hpiece_eq_fn : (fun r ω' ↦ if r ∈ Set.Ioc (τ m i.1) (τ m (i.1 + 1)) then
            deriv (G m i) (X r ω') * σ_X r ω' else 0) = H_piece m i := by
        ext r ω'; dsimp [H_piece]; split_ifs with hr
        · by_cases hx : 0 < X r ω'
          · rw [((hG_props m i).2 (X r ω') hx.le).2.1]
          · simp [σ_X, hx]
        · rfl
      rw [hpiece_eq_fn] at hito_sub
      filter_upwards [hcomp.eq_indist, hcomp.ae_integrableOn_drift, hX.ae_nonneg_X,
        (hW.localItoIntegral_eq_itoIntegral_indist hcW hG_bi).ae_eq_eval (τ m (i.1 + 1)),
        (hW.localItoIntegral_eq_itoIntegral_indist hcW hG_bi).ae_eq_eval (τ m i.1),
        hito_sub] with ω hcompω hcomp_int hnnω hloc1 hloc0 hisub
      have hs0 := hcompω (τ m i.1)
      have hs1 := hcompω (τ m (i.1 + 1))
      have hdiff_G : G m i (X (τ m (i.1 + 1)) ω) - G m i (X (τ m i.1) ω) =
          u (τ m i.1 : ℝ) (X (τ m (i.1 + 1)) ω) - u (τ m i.1 : ℝ) (X (τ m i.1) ω) := by
        rw [((hG_props m i).2 _ (hnnω _)).1, ((hG_props m i).2 _ (hnnω _)).1]
      have hint_split : (∫ q in Set.Ioc 0 (τ m (i.1 + 1)), (deriv (G m i) (X q ω) * μ_X q ω +
              (1 / 2) * deriv (deriv (G m i)) (X q ω) * (σ_X q ω) ^ 2) ∂nnvolume) -
            (∫ q in Set.Ioc 0 (τ m i.1), (deriv (G m i) (X q ω) * μ_X q ω +
              (1 / 2) * deriv (deriv (G m i)) (X q ω) * (σ_X q ω) ^ 2) ∂nnvolume) =
          ∫ q in Set.Ioc (τ m i.1) (τ m (i.1 + 1)), (u_x (τ m i.1 : ℝ) (X q ω) * μ_X q ω +
            (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X q ω) * (σ_X q ω) ^ 2) ∂nnvolume := by
        have hadd := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          ((hcomp_int (τ m (i.1 + 1))).mono_set (Set.Ioc_subset_Ioc_right
            (hτ_mono m (Nat.le_succ i.1))))
          ((hcomp_int (τ m (i.1 + 1))).mono_set (Set.Ioc_subset_Ioc_left zero_le))
        rw [Set.Ioc_union_Ioc_eq_Ioc zero_le (hτ_mono m (Nat.le_succ i.1))] at hadd
        rw [hadd, add_sub_cancel_left]
        refine setIntegral_congr_fun measurableSet_Ioc fun q _ ↦ ?_
        have hq := (hG_props m i).2 (X q ω) (hnnω q)
        rw [hq.2.1, hq.2.2]
      have hloc1' : hW.localItoIntegral (fun s ω' ↦ deriv (G m i) (X s ω') * σ_X s ω')
          (τ m (i.1 + 1)) ω =
          hW.itoIntegral (fun s ω' ↦ deriv (G m i) (X s ω') * σ_X s ω')
            (τ m (i.1 + 1)) ω := hloc1
      have hloc0' : hW.localItoIntegral (fun s ω' ↦ deriv (G m i) (X s ω') * σ_X s ω')
          (τ m i.1) ω =
          hW.itoIntegral (fun s ω' ↦ deriv (G m i) (X s ω') * σ_X s ω') (τ m i.1) ω := hloc0
      rw [← hdiff_G, hs1, hs0]
      change (G m i (X 0 ω) + ∫ (q : ℝ≥0) in Set.Ioc 0 (τ m (i.1 + 1)), _ ∂nnvolume +
          hW.localItoIntegral _ (τ m (i.1 + 1)) ω) -
        (G m i (X 0 ω) + ∫ (q : ℝ≥0) in Set.Ioc 0 (τ m i.1), _ ∂nnvolume +
          hW.localItoIntegral _ (τ m i.1) ω) = _
      rw [hloc1', hloc0']
      linarith [hint_split, hisub]
    have hsum_eq (m : ℕ) : (fun ω ↦ u (T : ℝ) (X T ω) - u (t : ℝ) (X t ω)) =ᵐ[P] fun ω ↦
        (∫ q in Set.Ioc t T, (∑ i : Fin (m + 1), (Set.Ioc (τ m i.1) (τ m (i.1 + 1))).indicator
          (fun r ↦ u_t (r : ℝ) (X (τ m (i.1 + 1)) ω) +
            u_x (τ m i.1 : ℝ) (X r ω) * μ_X r ω +
            (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X r ω) * (σ_X r ω) ^ 2) q) ∂nnvolume) +
        hW.itoIntegral (H_m m) T ω := by
      filter_upwards [ae_all_iff.mpr (hpiece_eq m),
        (itoIntegral_finset_sum_indist hW hcW Finset.univ (H_piece m)
          (fun i _ ↦ hH_piece_bi m i)).ae_eq_eval T,
        hX.ae_nonneg_X, hX.isItoProcess.ae_continuous_X,
        hX.isItoProcess.ae_integrableOn_drift,
        hX.isItoProcess.locallyBrownianIntegrable_diff.ae_integrableOn_sq]
        with ω hpi hito_sum hnnω hcX hμω hσsqω
      have htele : u (T : ℝ) (X T ω) - u (t : ℝ) (X t ω) =
          ∑ i : Fin (m + 1), ((u (τ m (i.1 + 1) : ℝ) (X (τ m (i.1 + 1)) ω) -
              u (τ m i.1 : ℝ) (X (τ m (i.1 + 1)) ω)) +
            (u (τ m i.1 : ℝ) (X (τ m (i.1 + 1)) ω) - u (τ m i.1 : ℝ) (X (τ m i.1) ω))) := by
        have h := sum_fin_sub (n := m + 1) (fun i ↦ u (τ m i : ℝ) (X (τ m i) ω))
        rw [hτ0 m, hτN m] at h; rw [← h]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hftc (i : Fin (m + 1)) :
          u (τ m (i.1 + 1) : ℝ) (X (τ m (i.1 + 1)) ω) -
            u (τ m i.1 : ℝ) (X (τ m (i.1 + 1)) ω) =
          ∫ q in Set.Ioc (τ m i.1) (τ m (i.1 + 1)),
            u_t (q : ℝ) (X (τ m (i.1 + 1)) ω) ∂nnvolume := by
        have hle : (τ m i.1 : ℝ) ≤ (τ m (i.1 + 1) : ℝ) :=
          NNReal.coe_le_coe.mpr (hτ_mono m (Nat.le_succ i.1))
        have hsub_icc : Set.Icc (τ m i.1 : ℝ) (τ m (i.1 + 1) : ℝ) ⊆ Set.Icc 0 (T : ℝ) :=
          Set.Icc_subset_Icc (τ m i.1).coe_nonneg (NNReal.coe_le_coe.mpr (hτ_le_T m i.isLt))
        have hx1 := hnnω (τ m (i.1 + 1))
        have hcont_u : ContinuousOn (fun r ↦ u r (X (τ m (i.1 + 1)) ω))
            (Set.Icc (τ m i.1 : ℝ) (τ m (i.1 + 1) : ℝ)) :=
          (hsol.continuousOn_u.comp (continuousOn_id.prodMk continuousOn_const)
            fun r hr ↦ ⟨hsub_icc hr, hx1⟩).mono Subset.rfl
        have hcont_ut : ContinuousOn (fun r ↦ u_t r (X (τ m (i.1 + 1)) ω))
            (Set.Icc (τ m i.1 : ℝ) (τ m (i.1 + 1) : ℝ)) :=
          (hsol.continuousOn_u_t.comp (continuousOn_id.prodMk continuousOn_const)
            fun r hr ↦ ⟨hsub_icc hr, hx1⟩).mono Subset.rfl
        have hderiv : ∀ r ∈ Set.Ioo (τ m i.1 : ℝ) (τ m (i.1 + 1) : ℝ),
            HasDerivAt (fun s ↦ u s (X (τ m (i.1 + 1)) ω))
              (u_t r (X (τ m (i.1 + 1)) ω)) r := by
          intro r hr
          have hr_oo : r ∈ Set.Ioo (0 : ℝ) (T : ℝ) :=
            ⟨(τ m i.1).coe_nonneg.trans_lt hr.1,
              hr.2.trans_le (NNReal.coe_le_coe.mpr (hτ_le_T m i.isLt))⟩
          exact (hsol.hasDerivWithinAt_t r (Set.Ioo_subset_Icc_self hr_oo) _ hx1).hasDerivAt
            (Filter.mem_of_superset (Ioo_mem_nhds hr_oo.1 hr_oo.2) Set.Ioo_subset_Icc_self)
        rw [integral_Ioc_nnvolume_eq_interval (hτ_mono m (Nat.le_succ i.1))
          (f := fun r ↦ u_t r (X (τ m (i.1 + 1)) ω))]
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont_u hderiv
          (hcont_ut.intervalIntegrable_of_Icc hle)).symm
      have hint_ut_only (i : Fin (m + 1)) :
          IntegrableOn (fun r : ℝ≥0 ↦ u_t (r : ℝ) (X (τ m (i.1 + 1)) ω))
            (Set.Ioc (τ m i.1) (τ m (i.1 + 1))) nnvolume := by
        have hsub_t : Set.Ioc (τ m i.1) (τ m (i.1 + 1)) ⊆ Set.Ioc 0 T :=
          Set.Ioc_subset_Ioc zero_le (hτ_le_T m i.isLt)
        have hcont_ut : Continuous (fun r : ℝ≥0 ↦ u_t (min (max (r : ℝ) 0) T)
            (X (τ m (i.1 + 1)) ω)) :=
          hsol.continuousOn_u_t.comp_continuous
            (((NNReal.continuous_coe.max continuous_const).min continuous_const).prodMk
              continuous_const)
            fun r ↦ ⟨⟨le_min (le_max_right (r : ℝ) 0) hsol.pos_T.le, min_le_right _ _⟩, hnnω _⟩
        exact (hcont_ut.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
          (fun r hr ↦ by
            have hrT : (r : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (hsub_t hr).2
            dsimp only; rw [max_eq_left r.coe_nonneg, min_eq_left hrT]) measurableSet_Ioc
      have hint_term (i : Fin (m + 1)) : IntegrableOn
          (fun r : ℝ≥0 ↦ u_t (r : ℝ) (X (τ m (i.1 + 1)) ω) + u_x (τ m i.1 : ℝ) (X r ω) * μ_X r ω +
            (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X r ω) * (σ_X r ω) ^ 2)
          (Set.Ioc (τ m i.1) (τ m (i.1 + 1))) nnvolume := by
        have hsub_t : Set.Ioc (τ m i.1) (τ m (i.1 + 1)) ⊆ Set.Ioc 0 T :=
          Set.Ioc_subset_Ioc zero_le (hτ_le_T m i.isLt)
        have hi_mem := hτ_mem m i.isLt.le
        have hint_ux : IntegrableOn (fun r : ℝ≥0 ↦ u_x (τ m i.1 : ℝ) (X r ω) * μ_X r ω)
            (Set.Ioc (τ m i.1) (τ m (i.1 + 1))) nnvolume := by
          have hcont_ux : Continuous (fun r : ℝ≥0 ↦ u_x (τ m i.1 : ℝ) (max (X r ω) 0)) :=
            hsol.continuousOn_u_x.comp_continuous
              (continuous_const.prodMk (hcX.max continuous_const))
              fun r ↦ ⟨hi_mem, le_max_right _ _⟩
          refine ((hμω T).mono_set hsub_t |>.norm.const_mul Cux').mono'
            (((hcont_ux.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
              ((hμω T).aestronglyMeasurable.mono_measure
                (Measure.restrict_mono hsub_t le_rfl))).congr
              (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ by
                change u_x (τ m i.1 : ℝ) (max (X r ω) 0) * μ_X r ω = _
                rw [max_eq_left (hnnω r)]))
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right
                ((hCux _ hi_mem _ (hnnω r)).trans (le_max_left _ _)) (abs_nonneg _))
        have hint_uxx : IntegrableOn
            (fun r : ℝ≥0 ↦ (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X r ω) * (σ_X r ω) ^ 2)
            (Set.Ioc (τ m i.1) (τ m (i.1 + 1))) nnvolume := by
          have hcont_uxx : Continuous (fun r : ℝ≥0 ↦ u_xx (τ m i.1 : ℝ) (max (X r ω) 0)) :=
            hsol.continuousOn_u_xx.comp_continuous
              (continuous_const.prodMk (hcX.max continuous_const))
              fun r ↦ ⟨hi_mem, le_max_right _ _⟩
          refine ((hσsqω T).mono_set hsub_t |>.const_mul ((1 / 2 : ℝ) * Cuxx')).mono'
            ((((hcont_uxx.aestronglyMeasurable.mono_measure Measure.restrict_le_self).const_mul
              (1 / 2)).mul ((hσsqω T).aestronglyMeasurable.mono_measure
                (Measure.restrict_mono hsub_t le_rfl))).congr
              (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ by
                change (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (max (X r ω) 0) * (σ_X r ω) ^ 2 = _
                rw [max_eq_left (hnnω r)]))
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
                abs_of_nonneg (sq_nonneg (σ_X r ω))]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ((hCuxx _ hi_mem _ (hnnω r)).trans (le_max_left _ _))
                  (by norm_num))
                (sq_nonneg _))
        exact ((hint_ut_only i).add hint_ux).add hint_uxx
      have hint_ind (i : Fin (m + 1)) : IntegrableOn
          ((Set.Ioc (τ m i.1) (τ m (i.1 + 1))).indicator fun r : ℝ≥0 ↦
            u_t (r : ℝ) (X (τ m (i.1 + 1)) ω) + u_x (τ m i.1 : ℝ) (X r ω) * μ_X r ω +
            (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X r ω) * (σ_X r ω) ^ 2)
          (Set.Ioc t T) nnvolume := by
        rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
          Measure.restrict_restrict measurableSet_Ioc]
        exact (hint_term i).mono_set Set.inter_subset_left
      rw [htele]
      simp_rw [hpi, hftc]
      have hsum_add : (∑ i : Fin (m + 1),
          ((∫ q in Set.Ioc (τ m i.1) (τ m (i.1 + 1)),
              u_t (q : ℝ) (X (τ m (i.1 + 1)) ω) ∂nnvolume) +
            ((∫ q in Set.Ioc (τ m i.1) (τ m (i.1 + 1)),
              (u_x (τ m i.1 : ℝ) (X q ω) * μ_X q ω +
                (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X q ω) * (σ_X q ω) ^ 2) ∂nnvolume) +
              hW.itoIntegral (H_piece m i) T ω))) =
          (∑ i : Fin (m + 1), ∫ q in Set.Ioc t T,
            (Set.Ioc (τ m i.1) (τ m (i.1 + 1))).indicator
              (fun r ↦ u_t (r : ℝ) (X (τ m (i.1 + 1)) ω) +
                u_x (τ m i.1 : ℝ) (X r ω) * μ_X r ω +
                (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X r ω) * (σ_X r ω) ^ 2) q ∂nnvolume) +
          ∑ i : Fin (m + 1), hW.itoIntegral (H_piece m i) T ω := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hadd1 : (∫ q in Set.Ioc (τ m i.1) (τ m (i.1 + 1)),
              u_t (q : ℝ) (X (τ m (i.1 + 1)) ω) ∂nnvolume) +
            (∫ q in Set.Ioc (τ m i.1) (τ m (i.1 + 1)),
              (u_x (τ m i.1 : ℝ) (X q ω) * μ_X q ω +
                (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X q ω) * (σ_X q ω) ^ 2) ∂nnvolume) =
            ∫ q in Set.Ioc (τ m i.1) (τ m (i.1 + 1)),
              (u_t (q : ℝ) (X (τ m (i.1 + 1)) ω) + u_x (τ m i.1 : ℝ) (X q ω) * μ_X q ω +
                (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X q ω) * (σ_X q ω) ^ 2) ∂nnvolume := by
          have hint2 : IntegrableOn (fun q ↦ u_x (τ m i.1 : ℝ) (X q ω) * μ_X q ω +
              (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X q ω) * (σ_X q ω) ^ 2)
              (Set.Ioc (τ m i.1) (τ m (i.1 + 1))) nnvolume := by
            have heq := (hint_term i).sub (hint_ut_only i)
            exact heq.congr_fun (fun q _ ↦ by dsimp; ring) measurableSet_Ioc
          rw [← integral_add (hint_ut_only i) hint2]
          exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
        have hind_eq : ∫ q in Set.Ioc (τ m i.1) (τ m (i.1 + 1)),
              (u_t (q : ℝ) (X (τ m (i.1 + 1)) ω) + u_x (τ m i.1 : ℝ) (X q ω) * μ_X q ω +
                (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X q ω) * (σ_X q ω) ^ 2) ∂nnvolume =
            ∫ q in Set.Ioc t T, (Set.Ioc (τ m i.1) (τ m (i.1 + 1))).indicator
              (fun r ↦ u_t (r : ℝ) (X (τ m (i.1 + 1)) ω) + u_x (τ m i.1 : ℝ) (X r ω) * μ_X r ω +
                (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X r ω) * (σ_X r ω) ^ 2) q ∂nnvolume := by
          have hsub_tT : Set.Ioc (τ m i.1) (τ m (i.1 + 1)) ⊆ Set.Ioc t T :=
            Set.Ioc_subset_Ioc (hτ0 m ▸ hτ_mono m (Nat.zero_le i.1))
              (hτ_le_T m (Nat.succ_le_of_lt i.isLt))
          rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub_tT]
        rw [← add_assoc, hadd1, hind_eq]
      rw [hsum_add, ← integral_finsetSum _ (fun i _ ↦ hint_ind i)]
      have hito_sum' : ∑ i : Fin (m + 1), hW.itoIntegral (H_piece m i) T ω =
          hW.itoIntegral (H_m m) T ω := hito_sum
      rw [hito_sum']
    filter_upwards [ae_all_iff.mpr hsum_eq, hIto_ae, hX.ae_nonneg_X,
      hX.isItoProcess.ae_continuous_X, hX.isItoProcess.ae_integrableOn_drift,
      hX.isItoProcess.locallyBrownianIntegrable_diff.ae_integrableOn_sq]
      with ω hsumω hItoω hnnω hcX hμω hσsqω
    let drift_m (m : ℕ) (r : ℝ≥0) : ℝ :=
      ∑ i : Fin (m + 1), (Set.Ioc (τ m i.1) (τ m (i.1 + 1))).indicator
        (fun q ↦ u_t (q : ℝ) (X (τ m (i.1 + 1)) ω) + u_x (τ m i.1 : ℝ) (X q ω) * μ_X q ω +
          (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X q ω) * (σ_X q ω) ^ 2) r
    have hdrift_lim : Tendsto (fun m ↦ ∫ r in Set.Ioc t T, drift_m m r ∂nnvolume) atTop (𝓝 0) := by
      have hdom_int : IntegrableOn (fun r ↦ Cut' + Cux' * |μ_X r ω| +
          (1 / 2 : ℝ) * Cuxx' * (σ_X r ω) ^ 2) (Set.Ioc t T) nnvolume :=
        ((integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).add
          ((((hμω T).mono_set (Set.Ioc_subset_Ioc_left zero_le)).norm.const_mul Cux').congr
            (.of_forall fun _ ↦ rfl))).add
          (((hσsqω T).mono_set (Set.Ioc_subset_Ioc_left zero_le)).const_mul
            ((1 / 2 : ℝ) * Cuxx'))
      have haesm (m : ℕ) : AEStronglyMeasurable (drift_m m)
          (nnvolume.restrict (Set.Ioc t T)) := by
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
        have hsub_t : Set.Ioc (τ m i.1) (τ m (i.1 + 1)) ⊆ Set.Ioc 0 T :=
          Set.Ioc_subset_Ioc zero_le (hτ_le_T m i.isLt)
        have hi_mem := hτ_mem m i.isLt.le
        have hcont_ut : Continuous (fun r : ℝ≥0 ↦ u_t (min (max (r : ℝ) 0) T)
            (X (τ m (i.1 + 1)) ω)) :=
          hsol.continuousOn_u_t.comp_continuous
            (((NNReal.continuous_coe.max continuous_const).min continuous_const).prodMk
              continuous_const)
            fun r ↦ ⟨⟨le_min (le_max_right (r : ℝ) 0) hsol.pos_T.le, min_le_right _ _⟩, hnnω _⟩
        have hcont_ux : Continuous (fun r : ℝ≥0 ↦ u_x (τ m i.1 : ℝ) (max (X r ω) 0)) :=
          hsol.continuousOn_u_x.comp_continuous
            (continuous_const.prodMk (hcX.max continuous_const))
            fun r ↦ ⟨hi_mem, le_max_right _ _⟩
        have hcont_uxx : Continuous (fun r : ℝ≥0 ↦ u_xx (τ m i.1 : ℝ) (max (X r ω) 0)) :=
          hsol.continuousOn_u_xx.comp_continuous
            (continuous_const.prodMk (hcX.max continuous_const))
            fun r ↦ ⟨hi_mem, le_max_right _ _⟩
        have hm_fn : AEStronglyMeasurable (fun r : ℝ≥0 ↦ u_t (r : ℝ) (X (τ m (i.1 + 1)) ω) +
            u_x (τ m i.1 : ℝ) (X r ω) * μ_X r ω +
            (1 / 2 : ℝ) * u_xx (τ m i.1 : ℝ) (X r ω) * (σ_X r ω) ^ 2)
            (nnvolume.restrict (Set.Ioc (τ m i.1) (τ m (i.1 + 1)))) :=
          (((hcont_ut.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr
              (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
                dsimp only; rw [max_eq_left r.coe_nonneg,
                  min_eq_left (NNReal.coe_le_coe.mpr (hsub_t hr).2)])).add
            (((hcont_ux.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr
                (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ by
                  dsimp only; rw [max_eq_left (hnnω r)])).mul
              ((hμω T).aestronglyMeasurable.mono_measure
                (Measure.restrict_mono hsub_t le_rfl)))).add
            ((((hcont_uxx.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr
                (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ by
                  dsimp only; rw [max_eq_left (hnnω r)])).const_mul (1 / 2)).mul
              ((hσsqω T).aestronglyMeasurable.mono_measure
                (Measure.restrict_mono hsub_t le_rfl)))
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc, Measure.restrict_restrict
          measurableSet_Ioc]
        exact hm_fn.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
      rw [← integral_zero (μ := nnvolume.restrict (Set.Ioc t T)) ℝ≥0 ℝ]
      refine tendsto_integral_of_dominated_convergence
        (fun r ↦ Cut' + Cux' * |μ_X r ω| + (1 / 2 : ℝ) * Cuxx' * (σ_X r ω) ^ 2)
        haesm hdom_int (fun m ↦ (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_)
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_)
      · obtain ⟨i₀, hi₀_mem, hi₀_uniq⟩ := existsUnique_Ioc_partition ht_lt m hr
        have hval : drift_m m r = u_t (r : ℝ) (X (τ m (i₀.1 + 1)) ω) +
            u_x (τ m i₀.1 : ℝ) (X r ω) * μ_X r ω +
            (1 / 2 : ℝ) * u_xx (τ m i₀.1 : ℝ) (X r ω) * (σ_X r ω) ^ 2 := by
          dsimp [drift_m]
          rw [Finset.sum_eq_single i₀ (fun j _ hne ↦ Set.indicator_of_notMem
            (fun hj ↦ hne (hi₀_uniq j hj)) _)
            (fun hm ↦ absurd (Finset.mem_univ i₀) hm), Set.indicator_of_mem hi₀_mem]
        rw [hval, Real.norm_eq_abs]
        have hr_mem : (r : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr hr.2⟩
        have hi_mem := hτ_mem m i₀.isLt.le
        have h1 : |u_t (r : ℝ) (X (τ m (i₀.1 + 1)) ω)| ≤ Cut' :=
          (hCut _ hr_mem _ (hnnω _)).trans (le_max_left _ _)
        have h2 : |u_x (τ m i₀.1 : ℝ) (X r ω) * μ_X r ω| ≤ Cux' * |μ_X r ω| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right
            ((hCux _ hi_mem _ (hnnω r)).trans (le_max_left _ _)) (abs_nonneg _)
        have h3 : |(1 / 2 : ℝ) * u_xx (τ m i₀.1 : ℝ) (X r ω) * (σ_X r ω) ^ 2| ≤
            (1 / 2 : ℝ) * Cuxx' * (σ_X r ω) ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg (σ_X r ω))]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((hCuxx _ hi_mem _ (hnnω r)).trans (le_max_left _ _)) (by norm_num)) (sq_nonneg _)
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
      · choose idx hidx_mem hidx_uniq using fun m ↦ existsUnique_Ioc_partition ht_lt m hr
        have hval (m : ℕ) : drift_m m r = u_t (r : ℝ) (X (τ m ((idx m).1 + 1)) ω) +
            u_x (τ m (idx m).1 : ℝ) (X r ω) * μ_X r ω +
            (1 / 2 : ℝ) * u_xx (τ m (idx m).1 : ℝ) (X r ω) * (σ_X r ω) ^ 2 := by
          dsimp [drift_m]
          rw [Finset.sum_eq_single (idx m) (fun j _ hne ↦ Set.indicator_of_notMem
            (fun hj ↦ hne (hidx_uniq m j hj)) _)
            (fun hm ↦ absurd (Finset.mem_univ (idx m)) hm), Set.indicator_of_mem (hidx_mem m)]
        simp_rw [hval]
        have hstep (m : ℕ) : (τ m ((idx m).1 + 1) : ℝ) - (τ m (idx m).1 : ℝ) =
            ((T - t : ℝ≥0) : ℝ) / ((m : ℝ) + 1) := by
          dsimp [τ]; push_cast; ring
        have hδ : Tendsto (fun m : ℕ ↦ ((T - t : ℝ≥0) : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hτ0_tend : Tendsto (fun m ↦ (τ m (idx m).1 : ℝ)) atTop (𝓝 (r : ℝ)) := by
          refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun m ↦ ?_) hδ)
          rw [Real.norm_eq_abs, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hidx_mem m).1.le))]
          linarith [NNReal.coe_le_coe.mpr (hidx_mem m).2, hstep m]
        have hτ1_tend : Tendsto (fun m ↦ τ m ((idx m).1 + 1)) atTop (𝓝 r) := by
          rw [← NNReal.tendsto_coe]
          refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun m ↦ ?_) hδ)
          rw [Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hidx_mem m).2))]
          linarith [NNReal.coe_le_coe.mpr (hidx_mem m).1.le, hstep m]
        have hX1_tend : Tendsto (fun m ↦ X (τ m ((idx m).1 + 1)) ω) atTop (𝓝 (X r ω)) :=
          (hcX.tendsto r).comp hτ1_tend
        have hr_mem : (r : ℝ) ∈ Set.Icc 0 (T : ℝ) := ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr hr.2⟩
        have hut_tend : Tendsto (fun m ↦ u_t (r : ℝ) (X (τ m ((idx m).1 + 1)) ω)) atTop
            (𝓝 (u_t (r : ℝ) (X r ω))) :=
          ((hsol.continuousOn_u_t.comp (continuousOn_const.prodMk continuousOn_id)
            fun x hx ↦ ⟨hr_mem, hx⟩) (X r ω) (hnnω r)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hX1_tend
              (.of_forall fun m ↦ (hnnω (τ m ((idx m).1 + 1)))))
        have hux_tend : Tendsto (fun m ↦ u_x (τ m (idx m).1 : ℝ) (X r ω)) atTop
            (𝓝 (u_x (r : ℝ) (X r ω))) :=
          ((hsol.continuousOn_u_x.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, hnnω r⟩) (r : ℝ) hr_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ0_tend
              (.of_forall fun m ↦ hτ_mem m (idx m).isLt.le))
        have huxx_tend : Tendsto (fun m ↦ u_xx (τ m (idx m).1 : ℝ) (X r ω)) atTop
            (𝓝 (u_xx (r : ℝ) (X r ω))) :=
          ((hsol.continuousOn_u_xx.comp (continuousOn_id.prodMk continuousOn_const)
            fun s hs ↦ ⟨hs, hnnω r⟩) (r : ℝ) hr_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ0_tend
              (.of_forall fun m ↦ hτ_mem m (idx m).isLt.le))
        have hlim0 : u_t (r : ℝ) (X r ω) + u_x (r : ℝ) (X r ω) * μ_X r ω +
            (1 / 2 : ℝ) * u_xx (r : ℝ) (X r ω) * (σ_X r ω) ^ 2 = 0 := by
          rcases eq_or_lt_of_le (hnnω r) with hXr0 | hXrpos
          · simp only [μ_X, σ_X, ← hXr0, lt_self_iff_false, ↓reduceIte, zero_add,
              ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
            have hpde0 := hsol.pde (r : ℝ) hr_mem 0 self_mem_Ici
            have hbc0 := hsol.sticky_bc (r : ℝ) hr_mem
            have hκne : κ ≠ 0 := hX.pos_κ.ne'
            have hdiv : b 0 * u_x (r : ℝ) 0 + (1 / 2 : ℝ) * (σ 0) ^ 2 * u_xx (r : ℝ) 0 =
                u_x (r : ℝ) 0 * ((σ 0 ^ 2 / 2) / κ) := by
              field_simp [hκne]; linarith
            linarith
          · have hpde := hsol.pde (r : ℝ) hr_mem (X r ω) hXrpos.le
            dsimp [μ_X, σ_X]
            simp only [hXrpos, hXrpos.ne', ↓reduceIte, add_zero]
            linear_combination hpde
        rw [← hlim0]
        exact (hut_tend.add (hux_tend.mul_const _)).add
          ((huxx_tend.const_mul (1 / 2 : ℝ)).mul_const _)
    have hlim_rhs : Tendsto (fun _ : ℕ ↦ u (T : ℝ) (X T ω) - u (t : ℝ) (X t ω)) atTop
        (𝓝 (hW.itoIntegral H_lim T ω)) := by
      have h := ((hdrift_lim.comp hψ.tendsto_atTop).add hItoω).congr fun k ↦ (hsumω (ψ k)).symm
      simpa only [zero_add] using h
    exact tendsto_nhds_unique tendsto_const_nhds hlim_rhs

/-- **Backward Kolmogorov / Feynman-Kac formula for sticky diffusions**:
if `(X, L)` is a sticky diffusion and `u` solves the backward equation with terminal datum `φ`
on `[0, T] × [0, ∞)` (with `u, u_t, u_x, u_xx` and `σ u_x` continuous/bounded), then for every
`t ≤ T`:
1. `u(T, X_T) - u(t, X_t) = ∫_{(t, T]} σ(X_s) u_x(s, X_s) 1_{(0, ∞)}(X_s) dW_s` a.s.,
2. `E[φ(X_T) | ℱ_t] = u(t, X_t)` a.s., and
3. `E[φ(X_T) | σ(X_t)] = u(t, X_t)` a.s. -/
theorem prop_backward_feynman_kac {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b σ : ℝ → ℝ} {κ : ℝ} {X L : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {φ : ℝ → ℝ} {u u_t u_x u_xx : ℝ → ℝ → ℝ}
    (hX : IsStickyDiffusion ℱ W P b σ κ X L)
    (hsol : IsBackwardPDESolution b σ κ (T : ℝ) φ u u_t u_x u_xx)
    {t : ℝ≥0} (ht : t ≤ T) :
    ((fun ω ↦ u (T : ℝ) (X T ω) - u (t : ℝ) (X t ω)) =ᵐ[P] fun ω ↦
      hX.isItoProcess.isFilteredPreBrownian.itoIntegral
        (fun s ω' ↦ if t < s ∧ s ≤ T ∧ 0 < X s ω' then
          σ (X s ω') * u_x (s : ℝ) (X s ω') else 0) T ω) ∧
    (P[fun ω ↦ φ (X T ω) | ℱ t] =ᵐ[P] fun ω ↦ u (t : ℝ) (X t ω)) ∧
    (P[fun ω ↦ φ (X T ω) | MeasurableSpace.comap (X t) inferInstance] =ᵐ[P]
      fun ω ↦ u (t : ℝ) (X t ω)) := by
  let hW := hX.isItoProcess.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hcW := hX.isItoProcess.ae_continuous_W
  have hito_eq := prop_backward_feynman_kac_ito hX hsol ht
  refine ⟨hito_eq, ?_⟩
  let H : ℝ≥0 → Ω → ℝ := fun s ω' ↦
    if t < s ∧ s ≤ T ∧ 0 < X s ω' then σ (X s ω') * u_x (s : ℝ) (X s ω') else 0
  let ux_ext : ℝ × ℝ → ℝ := fun p ↦ u_x (min (max p.1 0) (T : ℝ)) (max p.2 0)
  have hux_ext_cont : Continuous ux_ext :=
    hsol.continuousOn_u_x.comp_continuous
      (((continuous_fst.max continuous_const).min continuous_const).prodMk
        (continuous_snd.max continuous_const))
      fun p ↦ ⟨⟨le_min (le_max_right p.1 0) hsol.pos_T.le, min_le_right _ _⟩,
        le_max_right p.2 0⟩
  let σ_X : ℝ≥0 → Ω → ℝ := fun s ω ↦ if 0 < X s ω then σ (X s ω) else 0
  have hH_eq : H = fun s ω' ↦
      if s ∈ Set.Ioc t T then ux_ext ((s : ℝ), X s ω') * σ_X s ω' else 0 := by
    ext s ω'; by_cases hs : s ∈ Set.Ioc t T
    · by_cases hx : 0 < X s ω'
      · have hext : ux_ext ((s : ℝ), X s ω') = u_x (s : ℝ) (X s ω') := by
          dsimp [ux_ext]
          rw [max_eq_left s.coe_nonneg, min_eq_left (NNReal.coe_le_coe.mpr hs.2),
            max_eq_left hx.le]
        simp [H, hs, hs.1, hs.2, hx, σ_X, hext, mul_comm]
      · simp [H, hs, hx, σ_X]
    · have hnot : ¬ (t < s ∧ s ≤ T ∧ 0 < X s ω') := fun h ↦ hs ⟨h.1, h.2.1⟩
      simp [H, hs, hnot]
  obtain ⟨C₀, hC₀⟩ := hsol.bdd_sigma_mul_u_x
  let C' := max C₀ 0
  have hH_pred : IsStronglyPredictable ℱ H := by
    rw [hH_eq]
    have hux_pred : IsStronglyPredictable ℱ (fun s ω ↦ ux_ext ((s : ℝ), X s ω)) :=
      ((hux_ext_cont.measurable.comp ((NNReal.continuous_coe.measurable.comp
        ℱ.measurable_fst_predictable).prodMk
        hX.isItoProcess.isStronglyPredictable_X.measurable)).stronglyMeasurable)
    have hmul : IsStronglyPredictable ℱ (fun s ω ↦ ux_ext ((s : ℝ), X s ω) * σ_X s ω) :=
      hux_pred.mul hX.isItoProcess.locallyBrownianIntegrable_diff.isStronglyPredictable
    simpa only [Set.mem_Ioc, Function.const_apply, WithTop.coe_lt_coe, WithTop.coe_le_coe] using
      hmul.ite_Ioc (isStoppingTime_const ℱ t) (isStoppingTime_const ℱ T)
  have hH_bi : BrownianIntegrable ℱ P H :=
    ⟨hH_pred, fun _ ↦ MemLp.of_bound
      (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable C'
      (.of_forall fun p ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
        dsimp [H]; split_ifs with h
        · exact (hC₀ (p.1 : ℝ) ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr h.2.1⟩ (X p.1 p.2)
            h.2.2.le).trans (le_max_left _ _)
        · simpa only [abs_zero] using (le_max_right C₀ 0 : 0 ≤ C'))⟩
  have hI_t0 : hW.itoIntegral H t =ᵐ[P] 0 := by
    refine (eLpNorm_eq_zero_iff two_ne_zero).mp ?_
    rw [hW.eLpNorm_itoIntegral_eq hcW hH_bi t]
    have hae0 : Function.uncurry H =ᵐ[(timeMeasure t).prod P] 0 := by
      have hfst : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure t).prod P), p.1 ≤ t :=
        (Measure.quasiMeasurePreserving_fst (μ := timeMeasure t) (ν := P)).ae (by
          rw [timeMeasure_def]; exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦ hu.2)
      filter_upwards [hfst] with ⟨s, ω⟩ hs
      change H s ω = 0
      dsimp [H]; exact ite_eq_right fun h ↦ absurd h.1 (not_lt.mpr hs)
    rw [eLpNorm_congr_ae hae0, eLpNorm_zero]
  have hcond_I : P[hW.itoIntegral H T | ℱ t] =ᵐ[P] 0 :=
    ((hW.martingale_itoIntegral hcW hH_bi).condExp_ae_eq ht).trans hI_t0
  obtain ⟨Cu, hCu⟩ := hsol.bdd_u
  let ut_clamp (ω : Ω) : ℝ := u (t : ℝ) (max (X t ω) 0)
  have hut_cont : Continuous (fun x : ℝ ↦ u (t : ℝ) (max x 0)) :=
    (hsol.continuousOn_u.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩, hx⟩).comp_continuous
      (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have hut_sm_F : StronglyMeasurable[ℱ t] ut_clamp :=
    (hut_cont.measurable.comp (hX.isItoProcess.stronglyAdapted_X t).measurable).stronglyMeasurable
  have hut_sm_X : StronglyMeasurable[MeasurableSpace.comap (X t) inferInstance] ut_clamp :=
    (hut_cont.measurable.comp (comap_measurable (X t))).stronglyMeasurable
  have hut_int : Integrable ut_clamp P :=
    (MemLp.of_bound (hut_sm_F.mono (ℱ.le t)).aestronglyMeasurable (max Cu 0)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (hCu (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩ (max (X t ω) 0)
          (le_max_right _ _)).trans (le_max_left _ _))).integrable one_le_two
  have hut_ae : (fun ω ↦ u (t : ℝ) (X t ω)) =ᵐ[P] ut_clamp :=
    hX.ae_nonneg_X.mono fun ω hω ↦ by dsimp [ut_clamp]; rw [max_eq_left (hω t)]
  have hφ_ae : (fun ω ↦ φ (X T ω)) =ᵐ[P] (ut_clamp + hW.itoIntegral H T) := by
    filter_upwards [hito_eq, hut_ae, hX.ae_nonneg_X] with ω hito hut hnn
    have hterm := hsol.terminal (X T ω) (hnn T)
    simp only [Pi.add_apply]; linarith
  have hcond_F : P[fun ω ↦ φ (X T ω) | ℱ t] =ᵐ[P] fun ω ↦ u (t : ℝ) (X t ω) := by
    have h1 := condExp_congr_ae hφ_ae (m := ℱ t)
    have h2 := condExp_add hut_int ((hW.memLp_itoIntegral hcW hH_bi T).integrable one_le_two) (ℱ t)
    have h3 : P[ut_clamp | ℱ t] = ut_clamp :=
      condExp_of_stronglyMeasurable (ℱ.le t) hut_sm_F hut_int
    filter_upwards [h1, h2, hcond_I, hut_ae] with ω h1ω h2ω hIω hutω
    rw [h1ω, h2ω, Pi.add_apply, h3, hIω, Pi.zero_apply, add_zero, hutω]
  refine ⟨hcond_F, ?_⟩
  have hcomap_le : MeasurableSpace.comap (X t) inferInstance ≤ ℱ t :=
    (hX.isItoProcess.stronglyAdapted_X t).measurable.comap_le
  have htower := condExp_condExp_of_le (μ := P) hcomap_le (ℱ.le t)
    (f := fun ω ↦ φ (X T ω))
  have hcongr_comap := condExp_congr_ae hcond_F (m := MeasurableSpace.comap (X t) inferInstance)
  have hcongr_clamp := condExp_congr_ae hut_ae (m := MeasurableSpace.comap (X t) inferInstance)
  have hut_comap : P[ut_clamp | MeasurableSpace.comap (X t) inferInstance] = ut_clamp :=
    condExp_of_stronglyMeasurable (hcomap_le.trans (ℱ.le t)) hut_sm_X hut_int
  filter_upwards [htower, hcongr_comap, hcongr_clamp, hut_ae] with ω ht1 hc1 hc2 hutω
  rw [← ht1, hc1, hc2, hut_comap, hutω]

end FeynmanKac

/-! ### Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

private theorem exists_wiener_space :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      IsStronglyPredictable ℱ W ∧ (∀ ω, W 0 ω = 0) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hcW : ∀ ω, Continuous (fun t ↦ gluedWienerProcess t ω) := continuous_gluedWienerProcess
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    ℱ, gluedWienerProcess,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm, hcW,
    (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous hcW,
    gluedWienerProcess_zero⟩

/-- **Positive witness on Wiener space**: geometric Brownian motion `X_t = exp(W_t - t / 2)`
on `stdWienerInfinitePi` solves `IsStickyDiffusion` with `b = 0`, `σ = id`, `κ = 1`, `L = 0`,
and constant backward solution `u = 1` satisfies `IsBackwardPDESolution` and the Feynman-Kac
representation `prop_backward_feynman_kac`. -/
theorem exists_stickyDiffusion_gbm_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W X L : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧
      IsStickyDiffusion ℱ W P 0 id 1 X L ∧
      IsBackwardPDESolution 0 id 1 (1 : ℝ) (fun _ ↦ 1)
        (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      (∀ t ≤ (1 : ℝ≥0), P[fun _ ↦ (1 : ℝ) | ℱ t] =ᵐ[P] fun _ ↦ 1) := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW, hWp, hW0⟩ := exists_wiener_space
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (W t ω - (t : ℝ) / 2)
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hcW
  have hX_pred : IsStronglyPredictable ℱ X :=
    Real.continuous_exp.comp_stronglyMeasurable
      (hWp.sub ((NNReal.continuous_coe.measurable.comp
        ℱ.measurable_fst_predictable).div_const 2).stronglyMeasurable)
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun ω ↦
    Real.continuous_exp.comp ((hcW ω).sub (NNReal.continuous_coe.div_const 2))
  have hX_pos (t : ℝ≥0) (ω : Ω) : 0 < X t ω := Real.exp_pos _
  have hX_eq_exp : X = exponentialMartingale 1 W := by
    ext t ω; simp [X, exponentialMartingale_def]
  have h1_loc : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hX_loc : LocallyBrownianIntegrable ℱ P X := by
    refine ⟨hX_pred, .of_forall fun ω T ↦ ?_⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hX_cont ω).continuousOn (s := Set.Icc (0 : ℝ≥0) T)
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact MemLp.of_bound ((hX_cont ω).aestronglyMeasurable.restrict) M
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hM s (Set.Ioc_subset_Icc_self hs))
  have hsto_eq : hW.stochasticExp (fun _ _ ↦ (1 : ℝ)) ≡ᵐ[P] X := by
    rw [hX_eq_exp]; exact hW.stochasticExp_const_indist hc 1
  have hmul_eq : (fun s ω ↦ hW.stochasticExp (fun _ _ ↦ (1 : ℝ)) s ω * (1 : ℝ)) ≡ᵐ[P] X :=
    hsto_eq.mono fun ω hω t ↦ by simpa using hω t
  have hito_eq : hW.localItoIntegral
      (fun s ω ↦ hW.stochasticExp (fun _ _ ↦ (1 : ℝ)) s ω * (1 : ℝ)) ≡ᵐ[P]
      hW.localItoIntegral X :=
    hW.localItoIntegral_congr_indist hc
      (hW.locallyBrownianIntegrable_stochasticExp_mul hc h1_loc) hX_pred
      fun _ ↦ hmul_eq.mono fun _ hω ↦ .of_forall fun s ↦ hω s
  have hX_ito : IsItoProcess ℱ W P X
      (fun s ω ↦ (if 0 < X s ω then (0 : ℝ → ℝ) (X s ω) else 0) +
        (if X s ω = 0 then (id (X s ω) ^ 2 / 2) / 1 else 0))
      (fun s ω ↦ if 0 < X s ω then id (X s ω) else 0) := by
    have hdrift0 : (fun s ω ↦ (if 0 < X s ω then (0 : ℝ → ℝ) (X s ω) else 0) +
        (if X s ω = 0 then (id (X s ω) ^ 2 / 2) / 1 else 0)) = 0 := by
      ext s ω; simp [(hX_pos s ω).ne']
    have hdiff_eq : (fun s ω ↦ if 0 < X s ω then id (X s ω) else 0) = X := by
      ext s ω; simp [hX_pos s ω]
    rw [hdrift0, hdiff_eq]
    refine ⟨hW, hc, hX_pred, .of_forall hX_cont, stronglyMeasurable_zero,
      .of_forall fun _ _ ↦ integrableOn_zero, hX_loc, ?_⟩
    filter_upwards [hsto_eq, hW.stochasticExp_eq_one_add_localItoIntegral_indist hc h1_loc,
      hito_eq] with ω hsde1 hsde2 hloc t
    have hX0' : X 0 ω = 1 := by simp [X, hW0 ω]
    rw [hX0']; simp only [Pi.zero_apply, integral_zero, add_zero]
    rw [← hloc t, ← hsde2 t, hsde1 t]
  have hsticky : IsStickyDiffusion ℱ W P 0 id 1 X 0 :=
    ⟨zero_lt_one, .of_forall fun _ _ ↦ (hX_pos _ _).le, stronglyMeasurable_zero,
      .of_forall fun _ ↦ continuous_const, .of_forall fun _ _ _ _ ↦ le_rfl,
      .of_forall fun _ ↦ rfl,
      .of_forall fun ω t ↦ by simp [(hX_pos _ _).ne'], hX_ito⟩
  have hsol : IsBackwardPDESolution 0 id 1 ((1 : ℝ≥0) : ℝ) (fun _ ↦ 1)
      (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
    ⟨zero_lt_one, continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
      ⟨1, fun _ _ _ _ ↦ by norm_num⟩, ⟨0, fun _ _ _ _ ↦ by norm_num⟩,
      ⟨0, fun _ _ _ _ ↦ by norm_num⟩, ⟨0, fun _ _ _ _ ↦ by norm_num⟩,
      fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _,
      fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _,
      fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _,
      fun _ _ _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ rfl,
      ⟨0, fun _ _ _ _ ↦ by norm_num⟩⟩
  refine ⟨Ω, mΩ, P, hP, ℱ, W, X, 0, hnt, hsticky, hsol, fun t ht ↦ ?_⟩
  exact (prop_backward_feynman_kac (T := (1 : ℝ≥0)) hsticky hsol ht).2.1

/-- **Nontrivial positive PDE witness**: the explicit function `u(t, x) = exp (t / 2 - x)` solves
the backward Kolmogorov equation with `b = 1`, `σ = 1`, `κ = 1`, `T = 1`, and terminal datum
`φ(x) = exp (1 / 2 - x)`, satisfying the sticky boundary condition nontrivially at `x = 0`. -/
theorem exists_nontrivial_backwardPDESolution_witness :
    let b : ℝ → ℝ := fun _ ↦ 1
    let σ : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (t / 2 - x)
    let u_t : ℝ → ℝ → ℝ := fun t x ↦ (1 / 2 : ℝ) * Real.exp (t / 2 - x)
    let u_x : ℝ → ℝ → ℝ := fun t x ↦ -Real.exp (t / 2 - x)
    let u_xx : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (t / 2 - x)
    IsBackwardPDESolution b σ 1 1 (fun x ↦ Real.exp (1 / 2 - x)) u u_t u_x u_xx := by
  intro b σ u u_t u_x u_xx
  have hcont : Continuous (Function.uncurry u) :=
    Real.continuous_exp.comp ((continuous_fst.div_const 2).sub continuous_snd)
  have hbd (s : ℝ) (hs : s ∈ Set.Icc 0 (1 : ℝ)) (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) :
      |Real.exp (s / 2 - x)| ≤ Real.exp (1 / 2) := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [hs.2, show (0 : ℝ) ≤ x from hx])
  refine ⟨zero_lt_one, hcont.continuousOn, (continuous_const.mul hcont).continuousOn,
    hcont.neg.continuousOn, hcont.continuousOn,
    ⟨Real.exp (1 / 2), hbd⟩,
    ⟨(1 / 2) * Real.exp (1 / 2), fun s hs x hx ↦ by
      dsimp [u_t]; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (hbd s hs x hx) (by norm_num)⟩,
    ⟨Real.exp (1 / 2), fun s hs x hx ↦ by simpa [u_x, abs_neg] using hbd s hs x hx⟩,
    ⟨Real.exp (1 / 2), hbd⟩,
    fun s _ x _ ↦ ?_, fun s _ x _ ↦ ?_, fun s _ x _ ↦ ?_,
    fun s _ x _ ↦ by dsimp [u_t, u_x, u_xx, b, σ]; ring,
    fun s _ ↦ by dsimp [u_x, u_xx, b, σ]; ring,
    fun _ _ ↦ rfl,
    ⟨Real.exp (1 / 2), fun s hs x hx ↦ by
      dsimp [σ, u_x]; simpa [abs_neg] using hbd s hs x hx⟩⟩
  · have hd : HasDerivAt (fun r ↦ Real.exp (r / 2 - x))
        (Real.exp (s / 2 - x) * (1 / 2)) s :=
      (((hasDerivAt_id s).div_const 2).sub_const x).exp
    exact (hd.congr_deriv (by dsimp [u_t]; ring)).hasDerivWithinAt
  · have hd : HasDerivAt (fun y ↦ Real.exp (s / 2 - y))
        (Real.exp (s / 2 - x) * (-1)) x :=
      ((hasDerivAt_id x).const_sub (s / 2)).exp
    exact (hd.congr_deriv (by dsimp [u_x]; ring)).hasDerivWithinAt
  · have hd : HasDerivAt (fun y ↦ -Real.exp (s / 2 - y))
        (-(Real.exp (s / 2 - x) * (-1))) x :=
      (((hasDerivAt_id x).const_sub (s / 2)).exp).neg
    exact (hd.congr_deriv (by dsimp [u_xx]; ring)).hasDerivWithinAt

/-- **Negative separation witness for `IsStickyDiffusion`**: omitting the Itô drift correction
`-t / 2` causes `X_t = exp(W_t)` to fail `IsStickyDiffusion ℱ W P 0 id 1 X 0`. -/
theorem exists_not_isStickyDiffusion_wrong_drift :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W X : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ W P ∧ (∀ ω, Continuous (fun t ↦ W t ω)) ∧
      ¬ IsStickyDiffusion ℱ W P 0 id 1 X 0 := by
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, hnt, hW, hcW, hWp, hW0⟩ := exists_wiener_space
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (W t ω)
  refine ⟨Ω, mΩ, P, hP, ℱ, W, X, hnt, hW, hcW, fun hbad ↦ ?_⟩
  have h1 : IsItoProcess ℱ W P X 0 X := by
    have heq1 : (fun s ω ↦ (if 0 < X s ω then (0 : ℝ → ℝ) (X s ω) else 0) +
        (if X s ω = 0 then (id (X s ω) ^ 2 / 2) / 1 else 0)) = 0 := by
      ext s ω; simp [X, (Real.exp_pos _).ne']
    have heq2 : (fun s ω ↦ if 0 < X s ω then id (X s ω) else 0) = X := by
      ext s ω; simp [X, Real.exp_pos _]
    have hi := hbad.isItoProcess
    rwa [heq1, heq2] at hi
  have hgood := (IsItoProcess.of_brownian hW (.of_forall hcW) hWp).comp_contDiff Real.contDiff_exp
  have hderiv_exp : deriv Real.exp = Real.exp := by ext x; simp
  have hgood' : IsItoProcess ℱ W P X (fun t ω ↦ (1 / 2 : ℝ) * X t ω) X := by
    have hμ : (fun t ω ↦ deriv Real.exp (W t ω) * (0 : ℝ≥0 → Ω → ℝ) t ω +
        (1 / 2) * deriv (deriv Real.exp) (W t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω ^ 2) =
        fun t ω ↦ (1 / 2 : ℝ) * X t ω := by
      ext t ω; simp [X, hderiv_exp]
    have hσ : (fun t ω ↦ deriv Real.exp (W t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω) = X := by
      ext t ω; simp [X, hderiv_exp]
    rwa [hμ, hσ] at hgood
  have hdiff_ind := hgood'.eq_indist.symm.trans h1.eq_indist
  obtain ⟨ω, hω⟩ := hdiff_ind.exists
  have h1ω := hω 1
  simp only [Pi.zero_apply, integral_zero, add_zero] at h1ω
  have hint0 : ∫ s in Set.Ioc (0 : ℝ≥0) 1, (1 / 2 : ℝ) * X s ω ∂nnvolume = 0 := by linarith
  have hcont_f : Continuous (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * X s ω) :=
    continuous_const.mul (Real.continuous_exp.comp (hcW ω))
  obtain ⟨sm, _, hsm_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨(0 : ℝ≥0), ⟨le_rfl, zero_le_one⟩⟩ hcont_f.continuousOn
  let m := (1 / 2 : ℝ) * X sm ω
  have hm_pos : 0 < m := mul_pos (by norm_num) (Real.exp_pos _)
  have hint_ge : m ≤ ∫ s in Set.Ioc (0 : ℝ≥0) 1, (1 / 2 : ℝ) * X s ω ∂nnvolume := by
    have hconst : ∫ _ in Set.Ioc (0 : ℝ≥0) 1, m ∂nnvolume = m := by
      simp [Measure.real, nnvolume_Ioc]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
      (hcont_f.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc fun s hs ↦ hsm_min (Set.Ioc_subset_Icc_self hs)
  linarith

/-- **Negative separation witness for `IsBackwardPDESolution`**: changing `κ` from `1` to `2`
violates the sticky boundary condition for `u(t, x) = exp(t / 2 - x)` with `b = 1, σ = 1`. -/
theorem exists_not_isBackwardPDESolution_wrong_kappa :
    ¬ IsBackwardPDESolution (fun _ ↦ 1) (fun _ ↦ 1) 2 1 (fun x ↦ Real.exp (1 / 2 - x))
      (fun t x ↦ Real.exp (t / 2 - x)) (fun t x ↦ (1 / 2 : ℝ) * Real.exp (t / 2 - x))
      (fun t x ↦ -Real.exp (t / 2 - x)) (fun t x ↦ Real.exp (t / 2 - x)) := by
  intro hbad
  have hbc := hbad.sticky_bc 0 ⟨le_rfl, zero_le_one⟩
  simp at hbc
  have hexp : (0 : ℝ) < Real.exp 0 := Real.exp_pos 0
  linarith

end Witnesses

end Papers.arxiv_2606_27259

end
end
