module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Giulio Malavolta, "The
   Grothendieck Constant is Strictly Larger than Davie-Reeds' Bound", arXiv:2603.30039v2,
   https://arxiv.org/abs/2603.30039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_30039.DavieReedsOptimizers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stability of Near-Optimizers of the Davie–Reeds Game

This file formalizes Lemma 4.2 from Section 4 of `arXiv:2603.30039v2`:

* `Papers.arxiv_2603_30039.dr_robust` (Lemma 4.2): if `f, g : ℝ^n → {±1}`
  satisfy `val_{A_{DR}}(f, g) ≥ val(A_{DR}) - η` with `0 ≤ η`, then there exist Davie–Reeds
  strip functions `f_{DR}, g_{DR} : ℝ^n → {±1}` (`IsDrStripPair`) with
  `‖f - f_{DR}‖_2 ≤ 6 η^{1/4}` and `‖g - g_{DR}‖_2 ≤ 6 η^{1/4}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2603_30039

section DrRobust

/-- Constructed first Davie–Reeds strip function `f_{DR}` in aligned coordinates from the
proof of Lemma 4.2. -/
noncomputable def drRepairF (m : ℕ)
    (f₁ g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if cStar ≤ x 0 then 1
  else if x 0 ≤ -cStar then -1
  else if f₁ x = g₁ x then -f₁ x else f₁ x

/-- Constructed second Davie–Reeds strip function `g_{DR}` in aligned coordinates from the
proof of Lemma 4.2. -/
noncomputable def drRepairG (m : ℕ)
    (g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if cStar ≤ x 0 then 1
  else if x 0 ≤ -cStar then -1
  else g₁ x

private theorem isSignFunction_drRepairF (m : ℕ)
    {f₁ g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf₁ : IsSignFunction (m + 1) f₁) (hg₁ : IsSignFunction (m + 1) g₁) :
    IsSignFunction (m + 1) (drRepairF m f₁ g₁) := by
  have hx0 : Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable
  refine ⟨?_, fun x ↦ ?_⟩
  · unfold drRepairF
    exact Measurable.ite (measurableSet_Ici.preimage hx0) measurable_const
      (Measurable.ite (measurableSet_Iic.preimage hx0) measurable_const
        (Measurable.ite (measurableSet_eq_fun hf₁.1 hg₁.1) hf₁.1.neg hf₁.1))
  · unfold drRepairF
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases hf₁.2 x with hfx | hfx <;> simp [hfx]
    · exact hf₁.2 x

private theorem isSignFunction_drRepairG (m : ℕ)
    {g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg₁ : IsSignFunction (m + 1) g₁) :
    IsSignFunction (m + 1) (drRepairG m g₁) := by
  have hx0 : Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable
  refine ⟨?_, fun x ↦ ?_⟩
  · unfold drRepairG
    exact Measurable.ite (measurableSet_Ici.preimage hx0) measurable_const
      (Measurable.ite (measurableSet_Iic.preimage hx0) measurable_const hg₁.1)
  · unfold drRepairG
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact hg₁.2 x

private theorem isDrAlignedStripPair_drRepair (m : ℕ)
    {f₁ g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf₁ : IsSignFunction (m + 1) f₁) (hg₁ : IsSignFunction (m + 1) g₁) :
    IsDrAlignedStripPair (m + 1) (drRepairF m f₁ g₁) (drRepairG m g₁) := by
  refine ⟨isSignFunction_drRepairF m hf₁ hg₁, isSignFunction_drRepairG m hg₁,
    ae_of_all _ fun x ↦ ?_⟩
  have hc : 0 < cStar := cStar_pos
  unfold drRepairF drRepairG
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 h4 ↦ ?_⟩
  · simp [h1]
  · have hnot1 : ¬(cStar ≤ x 0) := not_le.2 (by linarith only [h2, hc])
    simp [hnot1, h2]
  · have hnot1 : ¬(cStar ≤ x 0) := not_le.2 h4
    have hnot2 : ¬(x 0 ≤ -cStar) := not_le.2 h3
    simp only [hnot1, hnot2, ↓reduceIte]
    split_ifs with heq
    · rw [heq]
    · rcases hf₁.2 x with hfx | hfx <;> rcases hg₁.2 x with hgx | hgx
      · exact absurd (hfx.trans hgx.symm) heq
      · rw [hfx, hgx]; norm_num
      · rw [hfx, hgx]
      · exact absurd (hfx.trans hgx.symm) heq

private theorem l2_norm_sub_sq_le_of_isSignFunction (n : ℕ)
    {f h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSignFunction n f) (hh : IsSignFunction n h)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE_meas : MeasurableSet E)
    (hdiff : ∀ x, f x ≠ h x → x ∈ E) :
    ‖boundedMeasurableToLpTwo n f hf.1 hf.abs_le_one -
        boundedMeasurableToLpTwo n h hh.1 hh.abs_le_one‖ ^ 2 ≤
      4 * (stdGaussian (EuclideanSpace ℝ (Fin n))).real E := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let fLp := boundedMeasurableToLpTwo n f hf.1 hf.abs_le_one
  let hLp := boundedMeasurableToLpTwo n h hh.1 hh.abs_le_one
  have hnorm_sq : ‖fLp - hLp‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin n), (f x - h x) ^ 2 ∂γ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub fLp hLp,
      coeFn_boundedMeasurableToLpTwo n f hf.1 hf.abs_le_one,
      coeFn_boundedMeasurableToLpTwo n h hh.1 hh.abs_le_one] with x hsub hfx hhg
    rw [hsub, Pi.sub_apply, hfx, hhg, RCLike.inner_apply, conj_trivial]
    ring
  rw [hnorm_sq]
  have hi_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (f x - h x) ^ 2) γ := by
    refine (integrable_const (4 : ℝ)).mono'
      (Measurable.pow_const (hf.1.sub hh.1) 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    rcases hf.2 x with hfx | hfx <;> rcases hh.2 x with hhx | hhx <;>
      simp [hfx, hhx] <;> norm_num
  have hi_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      E.indicator (fun _ ↦ (4 : ℝ)) x) γ :=
    (integrable_const (4 : ℝ)).indicator hE_meas
  have hmono := integral_mono hi_lhs hi_rhs fun x ↦ ?_
  · rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul] at hmono
    linarith
  · by_cases hx : x ∈ E
    · simp only [hx, Set.indicator_of_mem]
      rcases hf.2 x with hfx | hfx <;> rcases hh.2 x with hhx | hhx <;>
        simp [hfx, hhx] <;> norm_num
    · have heq : f x = h x := by_contra fun hne ↦ hx (hdiff x hne)
      simp [hx, heq]

private theorem drRepair_diff_subset (m : ℕ)
    {f₁ g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf₁ : IsSignFunction (m + 1) f₁)
    (x : EuclideanSpace ℝ (Fin (m + 1)))
    (hx_ne : f₁ x ≠ drRepairF m f₁ g₁ x ∨ g₁ x ≠ drRepairG m g₁ x) :
    x ∈ symmDiff {y | f₁ y = g₁ y} (drStripSet (m + 1) cStar) ∪
      ({y | f₁ y = g₁ y ∧ y 0 * f₁ y < 0} ∩ drStripSet (m + 1) cStar) := by
  have hc : 0 < cStar := cStar_pos
  by_cases hstrip : x ∈ drStripSet (m + 1) cStar
  · rw [mem_drStripSet] at hstrip
    by_cases hS : f₁ x = g₁ x
    · refine Or.inr ⟨⟨hS, ?_⟩, (mem_drStripSet (m + 1) cStar x).2 hstrip⟩
      rcases le_abs.1 hstrip with hpos | hneg
      · have hnot_pos : ¬(0 ≤ x 0 * f₁ x) := by
          intro hnn
          have hfx1 : f₁ x = 1 := by
            rcases hf₁.2 x with hfx | hfx
            · exact hfx
            · rw [hfx] at hnn; linarith only [hpos, hc, hnn]
          apply hx_ne.elim
          · intro hne; apply hne; unfold drRepairF; simp [hpos, hfx1]
          · intro hne; apply hne; unfold drRepairG; simp [hpos, ← hS, hfx1]
        exact lt_of_not_ge hnot_pos
      · have hneg' : x 0 ≤ -cStar := by linarith only [hneg]
        have hnot1 : ¬(cStar ≤ x 0) := not_le.2 (by linarith only [hneg', hc])
        have hnot_pos : ¬(0 ≤ x 0 * f₁ x) := by
          intro hnn
          have hfxm1 : f₁ x = -1 := by
            rcases hf₁.2 x with hfx | hfx
            · rw [hfx] at hnn; linarith only [hneg', hc, hnn]
            · exact hfx
          apply hx_ne.elim
          · intro hne; apply hne; unfold drRepairF; simp [hnot1, hneg', hfxm1]
          · intro hne; apply hne; unfold drRepairG; simp [hnot1, hneg', ← hS, hfxm1]
        exact lt_of_not_ge hnot_pos
    · exact Or.inl (Set.mem_symmDiff.2
        (Or.inr ⟨(mem_drStripSet (m + 1) cStar x).2 hstrip, hS⟩))
  · have hnot_abs : ¬(cStar ≤ |x 0|) := fun h ↦ hstrip ((mem_drStripSet (m + 1) cStar x).2 h)
    have hlt := abs_lt.1 (lt_of_not_ge hnot_abs)
    have hnot1 : ¬(cStar ≤ x 0) := not_le.2 hlt.2
    have hnot2 : ¬(x 0 ≤ -cStar) := not_le.2 hlt.1
    have hS : f₁ x = g₁ x := by
      by_contra hne
      apply hx_ne.elim
      · intro hfne; apply hfne; unfold drRepairF; simp [hnot1, hnot2, hne]
      · intro hgne; apply hgne; unfold drRepairG; simp [hnot1, hnot2]
    exact Or.inl (Set.mem_symmDiff.2 (Or.inl ⟨hS, hstrip⟩))

private theorem sqrt_two_pi_gt : (2506628 / 1000000 : ℝ) < √(2 * Real.pi) := by
  have h1 : (2506628 / 1000000 : ℝ) ^ 2 < 2 * (3.141592 : ℝ) := by norm_num
  have h2 : 2 * (3.141592 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_d6]
  have hlt : √((2506628 / 1000000 : ℝ) ^ 2) < √(2 * Real.pi) :=
    Real.sqrt_lt_sqrt (by positivity) (h1.trans h2)
  rwa [Real.sqrt_sq (by norm_num)] at hlt

private theorem two_mul_phi_ge_three_fifths {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 3 / 5) :
    3 / 5 ≤ 2 * phi C := by
  have h1 : C ^ 2 / 2 ≤ 9 / 50 := by nlinarith
  have hexp : 41 / 50 ≤ Real.exp (-C ^ 2 / 2) := by
    have h := Real.add_one_le_exp (-C ^ 2 / 2)
    linarith
  have hphi : (41 / 50) / √(2 * Real.pi) ≤ phi C := by
    rw [phi_def, one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)
  have hpi : √(2 * Real.pi) ≤ 250663 / 100000 := by
    have h1 : 2 * Real.pi < 2 * (3.141593 : ℝ) := by linarith [Real.pi_lt_d6]
    have h2 : 2 * (3.141593 : ℝ) < (250663 / 100000 : ℝ) ^ 2 := by norm_num
    have hlt : √(2 * Real.pi) < √((250663 / 100000 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) (h1.trans h2)
    rw [Real.sqrt_sq (by norm_num)] at hlt
    exact hlt.le
  have hdiv : (41 / 50) / (250663 / 100000 : ℝ) ≤ (41 / 50) / √(2 * Real.pi) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by positivity)) hpi
  linarith

private theorem phi_le_two_fifths (t : ℝ) : phi t ≤ 2 / 5 := by
  have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
  have hphi : phi t ≤ 1 / √(2 * Real.pi) := by
    rw [phi_def]
    exact mul_le_of_le_one_right (by positivity) hexp
  have hdiv : 1 / √(2 * Real.pi) < 1 / (2506628 / 1000000 : ℝ) :=
    div_lt_div_of_pos_left zero_lt_one (by norm_num) sqrt_two_pi_gt
  linarith

private theorem abs_Phi_sub_Phi_le {a b : ℝ} (hab : a ≤ b) :
    |Phi b - Phi a| ≤ (2 / 5) * |b - a| := by
  have hdiff : ∀ x ∈ Set.Icc a b, HasDerivAt Phi (phi x) x := fun x _ ↦ hasDerivAt_Phi x
  have hbound : ∀ x ∈ Set.Ico a b, ‖phi x‖ ≤ 2 / 5 := fun x _ ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (phi_pos x)]
    exact phi_le_two_fifths x
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx ↦ (hdiff x hx).hasDerivWithinAt) hbound b (Set.right_mem_Icc.2 hab)
  rwa [abs_of_nonneg (sub_nonneg.2 hab)]

private theorem sign_partition_product_le (m : ℕ)
    {f₁ g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf₁ : IsSignFunction (m + 1) f₁) (hg₁ : IsSignFunction (m + 1) g₁)
    (horth₁ : ∀ i : Fin m, hermiteOneCoeff (m + 1)
      (boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one) i.succ = 0)
    {η : ℝ}
    (hval₁ : operatorBilin (davieReedsOp (m + 1)) f₁ g₁ hf₁.1 hf₁.abs_le_one ≥
      davieReedsVal - η) :
    let S₁ := {x : EuclideanSpace ℝ (Fin (m + 1)) | f₁ x = g₁ x}
    let Spos := S₁ ∩ {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ x 0 * f₁ x}
    let Sneg := S₁ ∩ {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 * f₁ x < 0}
    let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
    4 * (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Spos.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) *
        (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Sneg.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) ≤
      η ∧
    (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) ^ 2 -
        lambdaStar * (2 * γ.real S₁ - 1) ≥ davieReedsVal - η := by
  intro S₁ Spos Sneg γ
  obtain ⟨h1, h2, _⟩ := davieReeds_quad_chain m hf₁ hg₁ horth₁
  let f₁Lp := boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one
  let g₁Lp := boundedMeasurableToLpTwo (m + 1) g₁ hg₁.1 hg₁.abs_le_one
  let σ₁ := hermiteOneCoeff (m + 1) f₁Lp 0
  let μ₁ := hermiteOneCoeff (m + 1) g₁Lp 0
  have hx0_meas : Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable
  have hS₁_meas : MeasurableSet S₁ := measurableSet_eq_fun hf₁.1 hg₁.1
  have hSpos_meas : MeasurableSet Spos :=
    hS₁_meas.inter (measurableSet_Ici.preimage (hx0_meas.mul hf₁.1))
  have hSneg_meas : MeasurableSet Sneg :=
    hS₁_meas.inter (measurableSet_Iio.preimage (hx0_meas.mul hf₁.1))
  have hi0 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ |x 0|) γ :=
    (measurePreserving_coord_zero m).integrable_comp_of_integrable
      (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1 :
        Integrable (fun u : ℝ ↦ u) (gaussianReal 0 1)).abs
  have hi_f : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0 * f₁ x) γ :=
    hi0.mono' ((hx0_meas.mul hf₁.1).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf₁.abs_le_one x))
  have hi_g : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0 * g₁ x) γ :=
    hi0.mono' ((hx0_meas.mul hg₁.1).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg₁.abs_le_one x))
  have hi_pos : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      |x 0| * Spos.indicator (fun _ ↦ (1 : ℝ)) x) γ := by
    have hcomp : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        |x 0| * Spos.indicator (fun _ ↦ (1 : ℝ)) x) =
        Spos.indicator (fun x ↦ |x 0|) := by ext x; simp [Set.indicator_apply]
    rw [hcomp]; exact hi0.indicator hSpos_meas
  have hi_neg : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
      |x 0| * Sneg.indicator (fun _ ↦ (1 : ℝ)) x) γ := by
    have hcomp : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        |x 0| * Sneg.indicator (fun _ ↦ (1 : ℝ)) x) =
        Sneg.indicator (fun x ↦ |x 0|) := by ext x; simp [Set.indicator_apply]
    rw [hcomp]; exact hi0.indicator hSneg_meas
  have hσ_int : σ₁ = ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * f₁ x ∂γ := by
    dsimp only [σ₁, f₁Lp]; rw [hermiteOneCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one] with x hfx
    rw [hfx]
  have hμ_int : μ₁ = ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * g₁ x ∂γ := by
    dsimp only [μ₁, g₁Lp]; rw [hermiteOneCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) g₁ hg₁.1 hg₁.abs_le_one] with x hgx
    rw [hgx]
  have havg_eq : (σ₁ + μ₁) / 2 =
      (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Spos.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) -
      (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Sneg.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) := by
    rw [hσ_int, hμ_int, ← integral_add hi_f hi_g, ← integral_div, ← integral_sub hi_pos hi_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rcases hf₁.2 x with hfx | hfx <;> rcases hg₁.2 x with hgx | hgx
    · have hS : x ∈ S₁ := hfx.trans hgx.symm
      by_cases h0 : 0 ≤ x 0
      · have hp : x ∈ Spos := ⟨hS, show 0 ≤ x 0 * f₁ x by rw [hfx]; linarith⟩
        have hn : x ∉ Sneg := fun h ↦ by
          have h2 : x 0 * f₁ x < 0 := h.2
          rw [hfx] at h2; linarith
        simp [hp, hn, hfx, hgx, abs_of_nonneg h0]
      · have h0' : x 0 < 0 := lt_of_not_ge h0
        have hp : x ∉ Spos := fun h ↦ by
          have h2 : 0 ≤ x 0 * f₁ x := h.2
          rw [hfx] at h2; linarith
        have hn : x ∈ Sneg := ⟨hS, show x 0 * f₁ x < 0 by rw [hfx]; linarith⟩
        simp [hp, hn, hfx, hgx, abs_of_neg h0']
    · have hS : x ∉ S₁ := by
        intro h
        have heq : f₁ x = g₁ x := h
        rw [hfx, hgx] at heq; norm_num at heq
      have hp : x ∉ Spos := fun h ↦ hS h.1
      have hn : x ∉ Sneg := fun h ↦ hS h.1
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hn, hfx, hgx]; ring
    · have hS : x ∉ S₁ := by
        intro h
        have heq : f₁ x = g₁ x := h
        rw [hfx, hgx] at heq; norm_num at heq
      have hp : x ∉ Spos := fun h ↦ hS h.1
      have hn : x ∉ Sneg := fun h ↦ hS h.1
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hn, hfx, hgx]; ring
    · have hS : x ∈ S₁ := hfx.trans hgx.symm
      by_cases h0 : x 0 ≤ 0
      · have hp : x ∈ Spos := ⟨hS, show 0 ≤ x 0 * f₁ x by rw [hfx]; linarith⟩
        have hn : x ∉ Sneg := fun h ↦ by
          have h2 : x 0 * f₁ x < 0 := h.2
          rw [hfx] at h2; linarith
        simp [hp, hn, hfx, hgx, abs_of_nonpos h0]
      · have h0' : 0 < x 0 := lt_of_not_ge h0
        have hp : x ∉ Spos := fun h ↦ by
          have h2 : 0 ≤ x 0 * f₁ x := h.2
          rw [hfx] at h2; linarith
        have hn : x ∈ Sneg := ⟨hS, show x 0 * f₁ x < 0 by rw [hfx]; linarith⟩
        simp [hp, hn, hfx, hgx, abs_of_pos h0']
  have hsum_eq :
      (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) =
      (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Spos.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) +
      (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Sneg.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) := by
    rw [← integral_add hi_pos hi_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hS : x ∈ S₁
    · by_cases hp0 : 0 ≤ x 0 * f₁ x
      · have hp : x ∈ Spos := ⟨hS, hp0⟩
        have hn : x ∉ Sneg := fun h ↦ not_lt.2 hp0 h.2
        simp [hS, hp, hn]
      · have hp : x ∉ Spos := fun h ↦ hp0 h.2
        have hn : x ∈ Sneg := ⟨hS, lt_of_not_ge hp0⟩
        simp [hS, hp, hn]
    · have hp : x ∉ Spos := fun h ↦ hS h.1
      have hn : x ∉ Sneg := fun h ↦ hS h.1
      simp [hS, hp, hn]
  have hup :
      (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) ^ 2 -
        lambdaStar * (2 * γ.real S₁ - 1) ≤ davieReedsVal := by
    have hγ0 : 0 ≤ γ.real S₁ := measureReal_nonneg
    have hγ1 : γ.real S₁ ≤ 1 := by
      have h := measureReal_mono (μ := γ) (Set.subset_univ S₁) (measure_ne_top γ _)
      simpa [Measure.real_def, measure_univ] using h
    rcases eq_or_lt_of_le hγ0 with hzero | hpos
    · have hS_null : γ S₁ = 0 := (measureReal_eq_zero_iff (measure_ne_top γ S₁)).1 hzero.symm
      have hint0 : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ = 0 := by
        have hae0 : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
            |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x) =ᵐ[γ] 0 := by
          have hnot : ∀ᵐ x ∂γ, x ∉ S₁ := ae_iff.2 (by simpa using hS_null)
          filter_upwards [hnot] with x hx; simp [hx]
        rw [integral_congr_ae hae0]; simp
      rw [hint0, ← hzero]
      linarith [lambdaStar_le, davieReedsVal_ge]
    · obtain ⟨C, hC0, hC_eq⟩ := exists_nonneg_two_mul_Phi_neg_eq hpos hγ1
      have hmeas_eq : γ.real S₁ = γ.real (drStripSet (m + 1) C) := by
        rw [stdGaussian_real_drStripSet m hC0, hC_eq]
      have hexp_le : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ ≤ 2 * phi C := by
        have hbt := bathtub_identity m C hS₁_meas
        have hnonneg : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            |C - (|x 0|)| * (symmDiff S₁ (drStripSet (m + 1) C)).indicator
              (fun _ ↦ (1 : ℝ)) x ∂γ :=
          integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
            (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        rw [hmeas_eq, integral_abs_coord_zero_mul_drStripSet m hC0] at hbt
        linarith
      have hint_nonneg : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ :=
        integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      have hsq : (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) ^ 2 ≤ (2 * phi C) ^ 2 := by nlinarith
      have hF : (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) ^ 2 -
          lambdaStar * (2 * γ.real S₁ - 1) ≤ drOptFn C := by
        rw [← hC_eq, drOptFn_def]; linarith
      exact hF.trans (drOptFn_le_davieReedsVal hC0)
  have hlow : davieReedsVal - η ≤ ((σ₁ + μ₁) / 2) ^ 2 - lambdaStar * (2 * γ.real S₁ - 1) := by
    have h1' : operatorBilin (davieReedsOp (m + 1)) f₁ g₁ hf₁.1 hf₁.abs_le_one =
        σ₁ * μ₁ - lambdaStar * (2 * γ.real S₁ - 1) := h1
    linarith
  have hquad_id : ((σ₁ + μ₁) / 2) ^ 2 =
      (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) ^ 2 -
      4 * (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Spos.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) *
        (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Sneg.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) := by
    rw [havg_eq, hsum_eq]; ring
  have hprod_nonneg : 0 ≤
      4 * (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Spos.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) *
        (∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Sneg.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) := by
    have hp : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        |x 0| * Spos.indicator (fun _ ↦ (1 : ℝ)) x ∂γ :=
      integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have hn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        |x 0| * Sneg.indicator (fun _ ↦ (1 : ℝ)) x ∂γ :=
      integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    positivity
  refine ⟨?_, ?_⟩ <;> linarith

private theorem dr_robust_aligned_of_sneg_small (m : ℕ)
    {f₁ g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf₁ : IsSignFunction (m + 1) f₁) (hg₁ : IsSignFunction (m + 1) g₁)
    {η : ℝ} (hη0 : 0 ≤ η) (hη_lt : η < 1 / 81)
    (hSneg_small : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * ({y | f₁ y = g₁ y} ∩ {y | y 0 * f₁ y < 0}).indicator (fun _ ↦ (1 : ℝ)) x
      ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) ≤ √η / 2)
    (hlower : (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        |x 0| * {y | f₁ y = g₁ y}.indicator (fun _ ↦ (1 : ℝ)) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) ^ 2 -
      lambdaStar * (2 * (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real
        {y | f₁ y = g₁ y} - 1) ≥ davieReedsVal - η) :
    ‖boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one -
      boundedMeasurableToLpTwo (m + 1) (drRepairF m f₁ g₁)
        (isSignFunction_drRepairF m hf₁ hg₁).1
        (isSignFunction_drRepairF m hf₁ hg₁).abs_le_one‖ ≤ 6 * η ^ ((1 : ℝ) / 4) ∧
    ‖boundedMeasurableToLpTwo (m + 1) g₁ hg₁.1 hg₁.abs_le_one -
      boundedMeasurableToLpTwo (m + 1) (drRepairG m g₁)
        (isSignFunction_drRepairG m hg₁).1
        (isSignFunction_drRepairG m hg₁).abs_le_one‖ ≤ 6 * η ^ ((1 : ℝ) / 4) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
  let S₁ := {x : EuclideanSpace ℝ (Fin (m + 1)) | f₁ x = g₁ x}
  let Sneg := S₁ ∩ {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 * f₁ x < 0}
  let Sstar := drStripSet (m + 1) cStar
  have hx0_meas : Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable
  have hS₁_meas : MeasurableSet S₁ := measurableSet_eq_fun hf₁.1 hg₁.1
  have hSneg_meas : MeasurableSet Sneg :=
    hS₁_meas.inter (measurableSet_Iio.preimage (hx0_meas.mul hf₁.1))
  have hSstar_meas : MeasurableSet Sstar := measurableSet_drStripSet (m + 1) cStar
  have hi0 : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ |x 0|) γ :=
    (measurePreserving_coord_zero m).integrable_comp_of_integrable
      (by simpa using TauCeti.integrable_pow_gaussianReal 0 1 1 :
        Integrable (fun u : ℝ ↦ u) (gaussianReal 0 1)).abs
  have hSneg_star_bound : γ.real (Sneg ∩ Sstar) ≤ √η / (2 * cStar) := by
    have hi_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        cStar * (Sneg ∩ Sstar).indicator (fun _ ↦ (1 : ℝ)) x) γ :=
      ((integrable_const (1 : ℝ)).indicator (hSneg_meas.inter hSstar_meas)).const_mul cStar
    have hi_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        |x 0| * Sneg.indicator (fun _ ↦ (1 : ℝ)) x) γ := by
      have hcomp : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          |x 0| * Sneg.indicator (fun _ ↦ (1 : ℝ)) x) =
          Sneg.indicator (fun x ↦ |x 0|) := by ext x; simp [Set.indicator_apply]
      rw [hcomp]; exact hi0.indicator hSneg_meas
    have hmono := integral_mono hi_lhs hi_rhs fun x ↦ ?_
    · rw [integral_const_mul, integral_indicator (hSneg_meas.inter hSstar_meas),
        setIntegral_const, smul_eq_mul, mul_one] at hmono
      rw [le_div_iff₀ (mul_pos two_pos cStar_pos)]
      linarith [hmono.trans hSneg_small]
    · by_cases hx : x ∈ Sneg ∩ Sstar
      · have habs : cStar ≤ |x 0| := (mem_drStripSet (m + 1) cStar x).1 hx.2
        simp [hx, hx.1, habs]
      · by_cases hxS : x ∈ Sneg <;> simp [hx, hxS, abs_nonneg]
  have hγS₁_pos : 0 < γ.real S₁ := by
    by_contra hle
    have hzero : γ.real S₁ = 0 := le_antisymm (not_lt.1 hle) measureReal_nonneg
    have hS₁_null : γ S₁ = 0 := (measureReal_eq_zero_iff (measure_ne_top γ S₁)).1 hzero
    have hint0 : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ = 0 := by
      have hae0 : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x) =ᵐ[γ] 0 := by
        have hnot : ∀ᵐ x ∂γ, x ∉ S₁ := ae_iff.2 (by simpa using hS₁_null)
        filter_upwards [hnot] with x hx
        simp [hx]
      rw [integral_congr_ae hae0]; simp
    rw [hint0, hzero] at hlower
    linarith [lambdaStar_le, davieReedsVal_ge]
  have hγS₁_le1 : γ.real S₁ ≤ 1 := by
    have h := measureReal_mono (μ := γ) (Set.subset_univ S₁) (measure_ne_top γ _)
    simpa [Measure.real_def, measure_univ] using h
  obtain ⟨C, hC0, hC_eq⟩ := exists_nonneg_two_mul_Phi_neg_eq hγS₁_pos hγS₁_le1
  have h4Phi : 4 * Phi (-C) = 2 * γ.real S₁ := by linarith [hC_eq]
  let SC := drStripSet (m + 1) C
  have hSC_meas : MeasurableSet SC := measurableSet_drStripSet (m + 1) C
  have hmeas_eq : γ.real S₁ = γ.real SC := by
    rw [stdGaussian_real_drStripSet m hC0, hC_eq]
  have hexp_le : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ ≤ 2 * phi C := by
    have hbt := bathtub_identity m C hS₁_meas
    have hnonneg : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        |C - (|x 0|)| * (symmDiff S₁ SC).indicator (fun _ ↦ (1 : ℝ)) x ∂γ :=
      integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    rw [hmeas_eq, integral_abs_coord_zero_mul_drStripSet m hC0] at hbt
    linarith
  have hF_lower : drOptFn C ≥ drOptFn cStar - η := by
    have hsq : (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) ^ 2 ≤ (2 * phi C) ^ 2 := by
      have hn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ :=
        integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      nlinarith
    rw [drOptFn_cStar, drOptFn_def, h4Phi]
    linarith
  have hη_lt' : η < 0.02 := by linarith
  have hC_diff : |C - cStar| ≤ 3 * √η := calculus_stability hC0 hη0 hη_lt' hF_lower
  have hC_le_35 : C ≤ 3 / 5 := by
    have hsqrt_lt : √η < 1 / 9 := by
      have h : √η < √((1 / 9 : ℝ) ^ 2) := Real.sqrt_lt_sqrt hη0 (by linarith)
      rwa [Real.sqrt_sq (by norm_num)] at h
    have hle := (abs_le.1 hC_diff).2
    linarith [cStar_le]
  have h2phi_ge : 3 / 5 ≤ 2 * phi C := two_mul_phi_ge_three_fifths hC0 hC_le_35
  have hexp_gap : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
      |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ ≥ 2 * phi C - (5 / 3) * η := by
    have hsq_gap : (2 * phi C) ^ 2 - (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) ^ 2 ≤ η := by
      have hub : (2 * phi C) ^ 2 - lambdaStar * (2 * γ.real S₁ - 1) ≤ davieReedsVal := by
        have h := drOptFn_le_davieReedsVal hC0
        rw [drOptFn_def, h4Phi] at h
        linarith
      linarith
    have hn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ :=
      integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    nlinarith
  have hsymm_SC : γ.real (symmDiff S₁ SC) ≤ 4 * √η := by
    have hbt := bathtub_stability_three m hC0 (by positivity) hS₁_meas hmeas_eq hexp_gap
    have hsq_le : √((5 / 3) * η) ≤ (4 / 3) * √η := by
      rw [Real.sqrt_mul (by norm_num)]
      have h53 : √(5 / 3 : ℝ) ≤ 4 / 3 := by
        have h : √(5 / 3 : ℝ) ≤ √((4 / 3 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by norm_num)
        rwa [Real.sqrt_sq (by norm_num)] at h
      nlinarith [Real.sqrt_nonneg η]
    linarith
  have hsymm_SC_star : γ.real (symmDiff SC Sstar) ≤ 3 * √η := by
    have hsymm_eq : γ.real (symmDiff SC Sstar) = 2 * |Phi (-C) - Phi (-cStar)| := by
      rcases le_total C cStar with hle | hge
      · have hsub : Sstar ⊆ SC := fun x hx ↦
          (mem_drStripSet (m + 1) C x).2 (hle.trans ((mem_drStripSet (m + 1) cStar x).1 hx))
        have hsd : symmDiff SC Sstar = SC \ Sstar := by
          ext x
          simp only [Set.mem_symmDiff, Set.mem_sdiff]
          exact ⟨fun h ↦ h.elim id (fun h2 ↦ absurd (hsub h2.1) h2.2), fun h ↦ Or.inl h⟩
        rw [hsd, measureReal_sdiff (μ := γ) hsub hSstar_meas,
          stdGaussian_real_drStripSet m hC0, stdGaussian_real_drStripSet m cStar_pos.le,
          abs_of_nonneg (by
            have hmono := monotone_Phi (neg_le_neg hle)
            linarith)]
        ring
      · have hsub : SC ⊆ Sstar := fun x hx ↦
          (mem_drStripSet (m + 1) cStar x).2 (hge.trans ((mem_drStripSet (m + 1) C x).1 hx))
        have hsd : symmDiff SC Sstar = Sstar \ SC := by
          ext x
          simp only [Set.mem_symmDiff, Set.mem_sdiff]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (hsub h1.1) h1.2) id, fun h ↦ Or.inr h⟩
        rw [hsd, measureReal_sdiff (μ := γ) hsub hSC_meas,
          stdGaussian_real_drStripSet m cStar_pos.le, stdGaussian_real_drStripSet m hC0,
          abs_of_nonpos (by
            have hmono := monotone_Phi (neg_le_neg hge)
            linarith)]
        ring
    rw [hsymm_eq]
    have hphi_bd : |Phi (-C) - Phi (-cStar)| ≤ (2 / 5) * |C - cStar| := by
      rcases le_total C cStar with hle | hge
      · have h := abs_Phi_sub_Phi_le (neg_le_neg hle)
        have heq : |-C - -cStar| = |C - cStar| := by
          rw [show -C - -cStar = -(C - cStar) by ring, abs_neg]
        linarith
      · have h := abs_Phi_sub_Phi_le (neg_le_neg hge)
        rw [abs_sub_comm] at h
        have heq : |-cStar - -C| = |C - cStar| := by
          rw [show -cStar - -C = C - cStar by ring]
        linarith
    linarith [Real.sqrt_nonneg η]
  have hsymm_star : γ.real (symmDiff S₁ Sstar) ≤ 7 * √η := by
    have hsub : symmDiff S₁ Sstar ⊆ symmDiff S₁ SC ∪ symmDiff SC Sstar := by
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
      by_cases hxSC : x ∈ SC
      · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨hxSC, h2⟩)
        · exact Or.inl (Or.inr ⟨hxSC, h2⟩)
      · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Or.inl ⟨h1, hxSC⟩)
        · exact Or.inr (Or.inr ⟨h1, hxSC⟩)
    have hm1 := measureReal_mono hsub (measure_ne_top γ _)
    have hm2 := measureReal_union_le (μ := γ) (symmDiff S₁ SC) (symmDiff SC Sstar)
    linarith
  let E := symmDiff S₁ Sstar ∪ (Sneg ∩ Sstar)
  have hE_meas : MeasurableSet E :=
    (hS₁_meas.symmDiff hSstar_meas).union (hSneg_meas.inter hSstar_meas)
  have hE_bound : 4 * γ.real E ≤ (6 * η ^ ((1 : ℝ) / 4)) ^ 2 := by
    have hm_union := measureReal_union_le (μ := γ) (symmDiff S₁ Sstar) (Sneg ∩ Sstar)
    have hc_inv : √η / (2 * cStar) ≤ 2 * √η := by
      rw [div_le_iff₀ (mul_pos two_pos cStar_pos)]
      nlinarith [cStar_ge, Real.sqrt_nonneg η]
    have h4th : √η = (η ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hη0]
      norm_num
    have hE_le : γ.real E ≤ 9 * √η := by linarith
    calc 4 * γ.real E ≤ 4 * (9 * √η) := by linarith
      _ = 36 * (η ^ ((1 : ℝ) / 4)) ^ 2 := by rw [h4th]; ring
      _ = (6 * η ^ ((1 : ℝ) / 4)) ^ 2 := by ring
  have hnorm_bound : ∀ {u v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
      (hu : IsSignFunction (m + 1) u) (hv : IsSignFunction (m + 1) v),
      (∀ x, u x ≠ v x → x ∈ E) →
      ‖boundedMeasurableToLpTwo (m + 1) u hu.1 hu.abs_le_one -
        boundedMeasurableToLpTwo (m + 1) v hv.1 hv.abs_le_one‖ ≤ 6 * η ^ ((1 : ℝ) / 4) := by
    intro u v hu hv hsub
    have hsq := (l2_norm_sub_sq_le_of_isSignFunction (m + 1) hu hv hE_meas hsub).trans hE_bound
    have hr : 0 ≤ 6 * η ^ ((1 : ℝ) / 4) := mul_nonneg (by norm_num) (Real.rpow_nonneg hη0 _)
    have hl : 0 ≤ ‖boundedMeasurableToLpTwo (m + 1) u hu.1 hu.abs_le_one -
        boundedMeasurableToLpTwo (m + 1) v hv.1 hv.abs_le_one‖ := norm_nonneg _
    nlinarith
  exact ⟨hnorm_bound hf₁ (isSignFunction_drRepairF m hf₁ hg₁)
      (fun x hx ↦ drRepair_diff_subset m hf₁ x (Or.inl hx)),
    hnorm_bound hg₁ (isSignFunction_drRepairG m hg₁)
      (fun x hx ↦ drRepair_diff_subset m hf₁ x (Or.inr hx))⟩

/-- **Lemma 4.2**:
Assume `f, g : ℝ^n → {±1}` satisfy `val_{A_{DR}}(f, g) ≥ val(A_{DR}) - η` with `0 ≤ η`.
Then there exist Davie–Reeds strip functions `f_{DR}, g_{DR} : ℝ^n → {±1}` such that
`‖f - f_{DR}‖_2 ≤ 6 η^{1/4}` and `‖g - g_{DR}‖_2 ≤ 6 η^{1/4}`. -/
theorem dr_robust (n : ℕ) [NeZero n]
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSignFunction n f) (hg : IsSignFunction n g)
    {η : ℝ} (hη0 : 0 ≤ η)
    (hval : operatorBilin (davieReedsOp n) f g hf.1 hf.abs_le_one ≥
      operatorVal (davieReedsOp n) - η) :
    ∃ (fDR gDR : EuclideanSpace ℝ (Fin n) → ℝ)
      (hfDR : IsSignFunction n fDR) (hgDR : IsSignFunction n gDR),
      IsDrStripPair n fDR gDR ∧
      ‖boundedMeasurableToLpTwo n f hf.1 hf.abs_le_one -
        boundedMeasurableToLpTwo n fDR hfDR.1 hfDR.abs_le_one‖ ≤ 6 * η ^ ((1 : ℝ) / 4) ∧
      ‖boundedMeasurableToLpTwo n g hg.1 hg.abs_le_one -
        boundedMeasurableToLpTwo n gDR hgDR.1 hgDR.abs_le_one‖ ≤ 6 * η ^ ((1 : ℝ) / 4) := by
  by_cases hη_large : 1 / 81 ≤ η
  · have h4th : 1 / 3 ≤ η ^ ((1 : ℝ) / 4) := by
      have hpow : (1 / 3 : ℝ) ^ (4 : ℕ) ≤ η :=
        (by norm_num : (1 / 3 : ℝ) ^ (4 : ℕ) ≤ 1 / 81).trans hη_large
      have h := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h
    refine ⟨drSquareWaveF n, drSquareWaveG n,
      isSignFunction_drSquareWaveF n, isSignFunction_drSquareWaveG n,
      (isDrAlignedStripPair_drSquareWave n).isDrStripPair, ?_, ?_⟩
    · have h1 := norm_boundedMeasurableToLpTwo_le_one n hf.1 hf.abs_le_one
      have h2 := norm_boundedMeasurableToLpTwo_le_one n
        (isSignFunction_drSquareWaveF n).1 (isSignFunction_drSquareWaveF n).abs_le_one
      exact (norm_sub_le _ _).trans (by linarith)
    · have h1 := norm_boundedMeasurableToLpTwo_le_one n hg.1 hg.abs_le_one
      have h2 := norm_boundedMeasurableToLpTwo_le_one n
        (isSignFunction_drSquareWaveG n).1 (isSignFunction_drSquareWaveG n).abs_le_one
      exact (norm_sub_le _ _).trans (by linarith)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    have hη_lt : η < 1 / 81 := lt_of_not_ge hη_large
    rw [operatorVal_davieReedsOp_eq (m + 1)] at hval
    let fLp := boundedMeasurableToLpTwo (m + 1) f hf.1 hf.abs_le_one
    obtain ⟨T₁, hT₁⟩ := exists_orthogonal_hermiteProj_one_eq_smul_coord (m + 1) fLp
    let f₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ f (orthogonalToLinearIsometryEquiv T₁ x)
    let g₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ g (orthogonalToLinearIsometryEquiv T₁ x)
    have hf₁ : IsSignFunction (m + 1) f₁ := hf.comp_orthogonal T₁
    have hg₁ : IsSignFunction (m + 1) g₁ := hg.comp_orthogonal T₁
    have hrot_f₁ : boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one =
        rotateLp (orthogonalToLinearIsometryEquiv T₁) fLp :=
      (rotateLp_boundedMeasurableToLpTwo (m + 1) (orthogonalToLinearIsometryEquiv T₁)
        hf.1 hf.abs_le_one).symm
    have horth₁ : ∀ i : Fin m, hermiteOneCoeff (m + 1)
        (boundedMeasurableToLpTwo (m + 1) f₁ hf₁.1 hf₁.abs_le_one) i.succ = 0 := by
      intro i; rw [hrot_f₁]; exact hT₁.2 i.succ (Fin.succ_ne_zero i)
    have hval₁ : operatorBilin (davieReedsOp (m + 1)) f₁ g₁ hf₁.1 hf₁.abs_le_one ≥
        davieReedsVal - η := by
      have heq : operatorBilin (davieReedsOp (m + 1)) f₁ g₁ hf₁.1 hf₁.abs_le_one =
          operatorBilin (davieReedsOp (m + 1)) f g hf.1 hf.abs_le_one := by
        rw [davieReedsOp_def,
          operatorBilin_hermiteGameOp_eq_hermiteGameVal (m + 1) drCoeffs bddAbove_abs_drCoeffs
            hf₁.1 hf₁.abs_le_one hg₁.1 hg₁.abs_le_one,
          operatorBilin_hermiteGameOp_eq_hermiteGameVal (m + 1) drCoeffs bddAbove_abs_drCoeffs
            hf.1 hf.abs_le_one hg.1 hg.abs_le_one]
        exact hermiteGameVal_comp_orthogonal_fn (m + 1) drCoeffs bddAbove_abs_drCoeffs T₁
          hf.1 hf.abs_le_one hg.1 hg.abs_le_one
      linarith
    obtain ⟨hprod, hlower⟩ := sign_partition_product_le m hf₁ hg₁ horth₁ hval₁
    let γ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
    let S₁ := {x : EuclideanSpace ℝ (Fin (m + 1)) | f₁ x = g₁ x}
    let Spos := S₁ ∩ {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ x 0 * f₁ x}
    let Sneg := S₁ ∩ {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 * f₁ x < 0}
    let Epos := ∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Spos.indicator (fun _ ↦ (1 : ℝ)) x ∂γ
    let Eneg := ∫ x : EuclideanSpace ℝ (Fin (m + 1)), |x 0| * Sneg.indicator (fun _ ↦ (1 : ℝ)) x ∂γ
    have hEpos0 : 0 ≤ Epos := integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have hEneg0 : 0 ≤ Eneg := integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have hsplit_small : Epos ≤ √η / 2 ∨ Eneg ≤ √η / 2 := by
      by_contra hboth
      push Not at hboth
      have h1 : √η / 2 < Epos := hboth.1
      have h2 : √η / 2 < Eneg := hboth.2
      have h0 : 0 ≤ √η / 2 := by positivity
      have hmul : (√η / 2) * (√η / 2) < Epos * Eneg := by nlinarith
      have hsq : (√η / 2) * (√η / 2) = η / 4 := by
        calc (√η / 2) * (√η / 2) = (√η * √η) / 4 := by ring
          _ = η / 4 := by rw [Real.mul_self_sqrt hη0]
      have hprod' : 4 * (Epos * Eneg) ≤ η := by
        have hp : 4 * Epos * Eneg ≤ η := hprod
        linarith only [hp, show 4 * (Epos * Eneg) = 4 * Epos * Eneg by ring]
      linarith only [hmul, hsq, hprod']
    have halign_rot : ∀ (T : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
        (u' v' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        (hu' : IsSignFunction (m + 1) u') (hv' : IsSignFunction (m + 1) v'),
        (∀ x, f (orthogonalToLinearIsometryEquiv T x) = u' x) →
        (∀ x, g (orthogonalToLinearIsometryEquiv T x) = v' x) →
        ‖boundedMeasurableToLpTwo (m + 1) u' hu'.1 hu'.abs_le_one -
          boundedMeasurableToLpTwo (m + 1) (drRepairF m u' v')
            (isSignFunction_drRepairF m hu' hv').1
            (isSignFunction_drRepairF m hu' hv').abs_le_one‖ ≤ 6 * η ^ ((1 : ℝ) / 4) →
        ‖boundedMeasurableToLpTwo (m + 1) v' hv'.1 hv'.abs_le_one -
          boundedMeasurableToLpTwo (m + 1) (drRepairG m v')
            (isSignFunction_drRepairG m hv').1
            (isSignFunction_drRepairG m hv').abs_le_one‖ ≤ 6 * η ^ ((1 : ℝ) / 4) →
        ∃ (fDR gDR : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (hfDR : IsSignFunction (m + 1) fDR) (hgDR : IsSignFunction (m + 1) gDR),
          IsDrStripPair (m + 1) fDR gDR ∧
          ‖boundedMeasurableToLpTwo (m + 1) f hf.1 hf.abs_le_one -
            boundedMeasurableToLpTwo (m + 1) fDR hfDR.1 hfDR.abs_le_one‖ ≤ 6 * η ^ ((1 : ℝ) / 4) ∧
          ‖boundedMeasurableToLpTwo (m + 1) g hg.1 hg.abs_le_one -
            boundedMeasurableToLpTwo (m + 1) gDR hgDR.1 hgDR.abs_le_one‖ ≤
            6 * η ^ ((1 : ℝ) / 4) := by
      intro T u' v' hu' hv' hfu hgv hnb_u hnb_v
      let fDR : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
        fun x ↦ drRepairF m u' v' (orthogonalToLinearIsometryEquiv T⁻¹ x)
      let gDR : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
        fun x ↦ drRepairG m v' (orthogonalToLinearIsometryEquiv T⁻¹ x)
      have hfDR : IsSignFunction (m + 1) fDR :=
        (isSignFunction_drRepairF m hu' hv').comp_orthogonal T⁻¹
      have hgDR : IsSignFunction (m + 1) gDR :=
        (isSignFunction_drRepairG m hv').comp_orthogonal T⁻¹
      have hinv_TT : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
          orthogonalToLinearIsometryEquiv T⁻¹ (orthogonalToLinearIsometryEquiv T x) = x := by
        intro x
        rw [← orthogonalToLinearIsometryEquiv_mul, inv_mul_cancel]
        ext i; simp [orthogonalToLinearIsometryEquiv_apply, Matrix.one_apply]
      have hinv_TT' : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
          orthogonalToLinearIsometryEquiv T (orthogonalToLinearIsometryEquiv T⁻¹ x) = x := by
        intro x
        rw [← orthogonalToLinearIsometryEquiv_mul, mul_inv_cancel]
        ext i; simp [orthogonalToLinearIsometryEquiv_apply, Matrix.one_apply]
      refine ⟨fDR, gDR, hfDR, hgDR, ⟨T, ?_⟩, ?_, ?_⟩
      · have hcomp_eq :
            (fun x ↦ fDR (orthogonalToLinearIsometryEquiv T x)) = drRepairF m u' v' ∧
            (fun x ↦ gDR (orthogonalToLinearIsometryEquiv T x)) = drRepairG m v' :=
          ⟨funext fun x ↦ by dsimp only [fDR]; rw [hinv_TT],
           funext fun x ↦ by dsimp only [gDR]; rw [hinv_TT]⟩
        rw [hcomp_eq.1, hcomp_eq.2]
        exact isDrAlignedStripPair_drRepair m hu' hv'
      · have hrot_eq : boundedMeasurableToLpTwo (m + 1) f hf.1 hf.abs_le_one -
            boundedMeasurableToLpTwo (m + 1) fDR hfDR.1 hfDR.abs_le_one =
            rotateLp (orthogonalToLinearIsometryEquiv T⁻¹)
              (boundedMeasurableToLpTwo (m + 1) u' hu'.1 hu'.abs_le_one -
                boundedMeasurableToLpTwo (m + 1) (drRepairF m u' v')
                  (isSignFunction_drRepairF m hu' hv').1
                  (isSignFunction_drRepairF m hu' hv').abs_le_one) := by
          rw [map_sub, rotateLp_boundedMeasurableToLpTwo, rotateLp_boundedMeasurableToLpTwo]
          congr 1
          · refine Lp.ext ?_
            filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f hf.1 hf.abs_le_one,
              coeFn_boundedMeasurableToLpTwo (m + 1)
                (u' ∘ orthogonalToLinearIsometryEquiv T⁻¹)
                (hu'.1.comp (orthogonalToLinearIsometryEquiv T⁻¹).continuous.measurable)
                (fun x ↦ hu'.abs_le_one _)] with x ha hb
            rw [ha, hb, Function.comp_apply, ← hfu, hinv_TT']
        rw [hrot_eq, LinearIsometryEquiv.norm_map]
        exact hnb_u
      · have hrot_eq : boundedMeasurableToLpTwo (m + 1) g hg.1 hg.abs_le_one -
            boundedMeasurableToLpTwo (m + 1) gDR hgDR.1 hgDR.abs_le_one =
            rotateLp (orthogonalToLinearIsometryEquiv T⁻¹)
              (boundedMeasurableToLpTwo (m + 1) v' hv'.1 hv'.abs_le_one -
                boundedMeasurableToLpTwo (m + 1) (drRepairG m v')
                  (isSignFunction_drRepairG m hv').1
                  (isSignFunction_drRepairG m hv').abs_le_one) := by
          rw [map_sub, rotateLp_boundedMeasurableToLpTwo, rotateLp_boundedMeasurableToLpTwo]
          congr 1
          · refine Lp.ext ?_
            filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) g hg.1 hg.abs_le_one,
              coeFn_boundedMeasurableToLpTwo (m + 1)
                (v' ∘ orthogonalToLinearIsometryEquiv T⁻¹)
                (hv'.1.comp (orthogonalToLinearIsometryEquiv T⁻¹).continuous.measurable)
                (fun x ↦ hv'.abs_le_one _)] with x ha hb
            rw [ha, hb, Function.comp_apply, ← hgv, hinv_TT']
        rw [hrot_eq, LinearIsometryEquiv.norm_map]
        exact hnb_v
    rcases hsplit_small with hpos_small | hneg_small
    · let R := reflectZeroOrthogonal m
      let T₂ := T₁ * R
      let f₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
        fun x ↦ f (orthogonalToLinearIsometryEquiv T₂ x)
      let g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
        fun x ↦ g (orthogonalToLinearIsometryEquiv T₂ x)
      have hf₂ : IsSignFunction (m + 1) f₂ := hf.comp_orthogonal T₂
      have hg₂ : IsSignFunction (m + 1) g₂ := hg.comp_orthogonal T₂
      have hf₂_eq : ∀ x, f₂ x = f₁ (orthogonalToLinearIsometryEquiv R x) := fun x ↦ by
        simp [f₂, T₂, f₁, orthogonalToLinearIsometryEquiv_mul]
      have hg₂_eq : ∀ x, g₂ x = g₁ (orthogonalToLinearIsometryEquiv R x) := fun x ↦ by
        simp [g₂, T₂, g₁, orthogonalToLinearIsometryEquiv_mul]
      have hrefl_mp := measurePreserving_stdGaussian_equiv (orthogonalToLinearIsometryEquiv R)
      have hinv_R : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
          orthogonalToLinearIsometryEquiv R (orthogonalToLinearIsometryEquiv R x) = x := by
        intro x; ext j
        cases j using Fin.cases with
        | zero => rw [reflectZeroOrthogonal_apply_zero, reflectZeroOrthogonal_apply_zero, neg_neg]
        | succ k => rw [reflectZeroOrthogonal_apply_succ, reflectZeroOrthogonal_apply_succ]
      have hSneg₂_small : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          |x 0| * ({y | f₂ y = g₂ y} ∩ {y | y 0 * f₂ y < 0}).indicator (fun _ ↦ (1 : ℝ)) x ∂γ ≤
          √η / 2 := by
        have hcomp_int : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            |x 0| * ({y | f₂ y = g₂ y} ∩ {y | y 0 * f₂ y < 0}).indicator (fun _ ↦ (1 : ℝ)) x ∂γ =
            Epos := by
          dsimp only [Epos]
          rw [← hrefl_mp.integral_comp
            (orthogonalToLinearIsometryEquiv R).toHomeomorph.measurableEmbedding
            (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ |z 0| * Spos.indicator (fun _ ↦ (1 : ℝ)) z)]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          have hy0 : (orthogonalToLinearIsometryEquiv R x) 0 = -(x 0) :=
            reflectZeroOrthogonal_apply_zero m x
          simp only [Spos, S₁, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.indicator_apply,
            hf₂_eq, hg₂_eq, hy0, abs_neg]
          by_cases h1 : f₁ (orthogonalToLinearIsometryEquiv R x) =
              g₁ (orthogonalToLinearIsometryEquiv R x)
          · rw [← h1]
            by_cases h2 : 0 ≤ -(x 0) * f₁ (orthogonalToLinearIsometryEquiv R x)
            · by_cases h3 : 0 ≤ x 0 * f₁ (orthogonalToLinearIsometryEquiv R x)
              · have hx0 : x 0 = 0 := by
                  rcases hf₁.2 (orthogonalToLinearIsometryEquiv R x) with hfx | hfx <;>
                    rw [hfx] at h2 h3 <;> linarith
                simp [hx0]
              · have hlt : x 0 * f₁ (orthogonalToLinearIsometryEquiv R x) < 0 := lt_of_not_ge h3
                simp [hlt, hlt.le]
            · have hgt : 0 < x 0 * f₁ (orthogonalToLinearIsometryEquiv R x) := by linarith
              simp [not_lt.2 hgt.le, not_le.2 hgt]
          · simp [h1]
        linarith
      have hlower₂ : (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          |x 0| * {y | f₂ y = g₂ y}.indicator (fun _ ↦ (1 : ℝ)) x ∂γ) ^ 2 -
          lambdaStar * (2 * γ.real {y | f₂ y = g₂ y} - 1) ≥ davieReedsVal - η := by
        have hint_eq : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            |x 0| * {y | f₂ y = g₂ y}.indicator (fun _ ↦ (1 : ℝ)) x ∂γ =
            ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
              |x 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) x ∂γ := by
          rw [← hrefl_mp.integral_comp
            (orthogonalToLinearIsometryEquiv R).toHomeomorph.measurableEmbedding
            (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ |z 0| * S₁.indicator (fun _ ↦ (1 : ℝ)) z)]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp only [S₁, Set.mem_ofPred_eq, Set.indicator_apply, hf₂_eq, hg₂_eq]
          rw [reflectZeroOrthogonal_apply_zero, abs_neg]
        have hmeas_eq : γ.real {y | f₂ y = g₂ y} = γ.real S₁ := by
          have hpre : {y | f₂ y = g₂ y} = (orthogonalToLinearIsometryEquiv R) ⁻¹' S₁ := by
            ext x; simp [S₁, hf₂_eq, hg₂_eq]
          rw [hpre, Measure.real_def,
            hrefl_mp.measure_preimage (measurableSet_eq_fun hf₁.1 hg₁.1).nullMeasurableSet,
            ← Measure.real_def]
        rw [hint_eq, hmeas_eq]
        exact hlower
      obtain ⟨hnb_f₂, hnb_g₂⟩ :=
        dr_robust_aligned_of_sneg_small m hf₂ hg₂ hη0 hη_lt hSneg₂_small hlower₂
      exact halign_rot T₂ f₂ g₂ hf₂ hg₂ (fun _ ↦ rfl) (fun _ ↦ rfl) hnb_f₂ hnb_g₂
    · obtain ⟨hnb_f₁, hnb_g₁⟩ :=
        dr_robust_aligned_of_sneg_small m hf₁ hg₁ hη0 hη_lt hneg_small hlower
      exact halign_rot T₁ f₁ g₁ hf₁ hg₁ (fun _ ↦ rfl) (fun _ ↦ rfl) hnb_f₁ hnb_g₁

end DrRobust

end Papers.arxiv_2603_30039
