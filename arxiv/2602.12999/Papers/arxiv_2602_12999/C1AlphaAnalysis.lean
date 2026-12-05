module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Borrelli, Jean-Baptiste Follet,
   Boris Thibert, "Submanifolds of class $C^{1,α}$ and sets with positive $μ$-reach",
   arXiv:2602.12999 (v1), https://arxiv.org/abs/2602.12999v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12999.Defs

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Basic Facts of $C^{1,\alpha}$ Analysis

This module formalizes Section 4.1 of Borrelli–Follet–Thibert (*Submanifolds of class $C^{1,\alpha}$
and sets with positive $\mu$-reach*, arXiv:2602.12999v1) under standard Lean axioms:

- Sharp repaired Lemma 4.2 (`lem_carac_c1alpha_forward`, `lem_carac_c1alpha_backward`,
  `lem_carac_c1alpha_backward_six`, `lem_carac_c1alpha_univ`, `lem_carac_c1alpha_locally`) and both
  Formalization Notes §1 counterexamples (`counterexample_lem_carac_c1alpha_global`,
  `counterexample_lem_carac_c1alpha_const_swap`);
- Quantitative local inverse Hölder estimate (Lemma 4.6:
  `lem_constant_holder_inversion_local_sharp`, `lem_constant_holder_inversion_local`);
- $C^{1,\alpha}$ Inverse Function Theorem (Theorem 4.5: `theo_inverse_function_c1alpha`);
- Composition and closure lemmas for $\alpha$-Hölder and $C^{1,\alpha}$ maps.
-/

public section

namespace Papers.arxiv_2602_12999

open Set Metric Topology Filter
open scoped NNReal

/-! ### Auxiliary Hölder and $C^{1,\alpha}$ helpers -/

section HolderAndC1AlphaHelpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Monotonicity of `IsHolderOnWith` with respect to the domain and the Hölder constant. -/
lemma IsHolderOnWith.mono {C₁ C₂ α : ℝ} {f : E → F} {X Y : Set E}
    (hf : IsHolderOnWith C₁ α f Y) (hXY : X ⊆ Y) (hC : C₁ ≤ C₂) :
    IsHolderOnWith C₂ α f X := by
  rw [isHolderOnWith_iff] at hf ⊢
  exact ⟨hf.1.trans hC, fun x hx y hy ↦ (hf.2 x (hXY hx) y (hXY hy)).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (norm_nonneg _) _))⟩

/-- Restricting a locally $\alpha$-Hölder map to an open subset preserves local $\alpha$-Hölder
regularity. -/
lemma IsLocallyHolderOn.mono {α : ℝ} {f : E → F} {U V : Set E} (hf : IsLocallyHolderOn α f U)
    (hVU : V ⊆ U) (hV : IsOpen V) : IsLocallyHolderOn α f V := by
  rw [isLocallyHolderOn_iff] at hf ⊢
  intro x hx
  obtain ⟨W, hW_nhds, _, hHold⟩ := hf x (hVU hx)
  obtain ⟨C, hC_pos, hC⟩ := isHolderOn_iff.mp hHold
  exact ⟨W ∩ V, Filter.inter_mem hW_nhds (hV.mem_nhds hx), Set.inter_subset_right,
    isHolderOn_iff.mpr ⟨C, hC_pos, fun y hy z hz ↦ hC y hy.1 z hz.1⟩⟩

/-- Composition of an $\alpha$-Hölder map with a Lipschitz map is $\alpha$-Hölder. -/
theorem IsHolderOnWith.comp_lipschitzOnWith {G : Type*} [NormedAddCommGroup G]
    {C α : ℝ} {K : ℝ≥0} {g : F → G} {f : E → F} {X : Set E} {Y : Set F}
    (hα : 0 ≤ α) (hg : IsHolderOnWith C α g Y) (hf : LipschitzOnWith K f X)
    (hmap : Set.MapsTo f X Y) :
    IsHolderOnWith (C * (K : ℝ) ^ α) α (g ∘ f) X := by
  rw [isHolderOnWith_iff] at hg ⊢
  refine ⟨mul_nonneg hg.1 (Real.rpow_nonneg K.coe_nonneg _), fun x hx y hy ↦ ?_⟩
  have hlip : ‖f x - f y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hf.dist_le_mul x hx y hy
  calc ‖(g ∘ f) x - (g ∘ f) y‖ ≤ C * ‖f x - f y‖ ^ α := hg.2 (f x) (hmap hx) (f y) (hmap hy)
    _ ≤ C * ((K : ℝ) * ‖x - y‖) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hlip hα) hg.1
    _ = C * (K : ℝ) ^ α * ‖x - y‖ ^ α := by rw [Real.mul_rpow K.coe_nonneg (norm_nonneg _)]; ring

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Every continuous linear map is of class $C^{1,\alpha}$ on any open set. -/
theorem isC1AlphaOn_continuousLinearMap {U : Set E} (hU : IsOpen U) (α : ℝ) (L : E →L[ℝ] F) :
    IsC1AlphaOn α L U := by
  rw [isC1AlphaOn_iff, isLocallyHolderOn_iff]
  refine ⟨L.contDiff.contDiffOn, fun x hx ↦
    ⟨U, hU.mem_nhds hx, Set.Subset.rfl, isHolderOn_iff.mpr ⟨1, one_pos, fun y _ z _ ↦ ?_⟩⟩⟩
  rw [L.fderiv, L.fderiv, sub_self, norm_zero, one_mul]
  exact Real.rpow_nonneg (norm_nonneg _) _

/-- Every constant map is of class $C^{1,\alpha}$ on any open set. -/
theorem isC1AlphaOn_const {U : Set E} (hU : IsOpen U) (α : ℝ) (c : F) :
    IsC1AlphaOn α (fun _ : E ↦ c) U := by
  rw [isC1AlphaOn_iff, isLocallyHolderOn_iff]
  refine ⟨contDiffOn_const, fun x hx ↦
    ⟨U, hU.mem_nhds hx, Set.Subset.rfl, isHolderOn_iff.mpr ⟨1, one_pos, fun y _ z _ ↦ ?_⟩⟩⟩
  rw [fderiv_const_apply, fderiv_const_apply, sub_self, norm_zero, one_mul]
  exact Real.rpow_nonneg (norm_nonneg _) _

/-- The identity map is of class $C^{1,\alpha}$ on any open set. -/
theorem isC1AlphaOn_id {U : Set E} (hU : IsOpen U) (α : ℝ) :
    IsC1AlphaOn α (fun x : E ↦ x) U :=
  isC1AlphaOn_continuousLinearMap hU α (ContinuousLinearMap.id ℝ E)

/-- The sum of two $C^{1,\alpha}$ maps on an open set is $C^{1,\alpha}$. -/
theorem isC1AlphaOn_add {U : Set E} (hU : IsOpen U) {α : ℝ} {f g : E → F}
    (hf : IsC1AlphaOn α f U) (hg : IsC1AlphaOn α g U) :
    IsC1AlphaOn α (fun x ↦ f x + g x) U := by
  rw [isC1AlphaOn_iff] at hf hg ⊢
  refine ⟨hf.1.add hg.1, isLocallyHolderOn_iff.mpr fun a ha ↦ ?_⟩
  obtain ⟨V₁, hV₁_nhds, hV₁U, hHold₁⟩ := (isLocallyHolderOn_iff.mp hf.2) a ha
  obtain ⟨V₂, hV₂_nhds, hV₂U, hHold₂⟩ := (isLocallyHolderOn_iff.mp hg.2) a ha
  obtain ⟨C₁, hC₁, hH₁⟩ := isHolderOn_iff.mp hHold₁
  obtain ⟨C₂, hC₂, hH₂⟩ := isHolderOn_iff.mp hHold₂
  refine ⟨V₁ ∩ V₂, Filter.inter_mem hV₁_nhds hV₂_nhds, Set.inter_subset_left.trans hV₁U,
    isHolderOn_iff.mpr ⟨C₁ + C₂, add_pos hC₁ hC₂, fun x hx y hy ↦ ?_⟩⟩
  have hfx := (hf.1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hV₁U hx.1))
  have hgx := (hg.1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hV₂U hx.2))
  have hfy := (hf.1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hV₁U hy.1))
  have hgy := (hg.1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hV₂U hy.2))
  rw [fderiv_fun_add hfx hgx, fderiv_fun_add hfy hgy,
    show fderiv ℝ f x + fderiv ℝ g x - (fderiv ℝ f y + fderiv ℝ g y) =
      (fderiv ℝ f x - fderiv ℝ f y) + (fderiv ℝ g x - fderiv ℝ g y) by abel]
  linarith [norm_add_le (fderiv ℝ f x - fderiv ℝ f y) (fderiv ℝ g x - fderiv ℝ g y),
    hH₁ x hx.1 y hy.1, hH₂ x hx.2 y hy.2]

/-- The composition of two $C^{1,\alpha}$ maps on open sets is $C^{1,\alpha}$. -/
theorem isC1AlphaOn_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {f : E → F} {g : F → G}
    (hf : IsC1AlphaOn α f U) (hg : IsC1AlphaOn α g V) (hmap : Set.MapsTo f U V) :
    IsC1AlphaOn α (g ∘ f) U := by
  rw [isC1AlphaOn_iff] at hf hg ⊢
  refine ⟨hg.1.comp hf.1 hmap, isLocallyHolderOn_iff.mpr fun a ha ↦ ?_⟩
  obtain ⟨W₁, hW₁_nhds, hW₁U, hHold₁⟩ := (isLocallyHolderOn_iff.mp hf.2) a ha
  obtain ⟨W₂, hW₂_nhds, _, hHold₂⟩ := (isLocallyHolderOn_iff.mp hg.2) (f a) (hmap ha)
  obtain ⟨C₁, hC₁, hH₁⟩ := isHolderOn_iff.mp hHold₁
  obtain ⟨C₂, hC₂, hH₂⟩ := isHolderOn_iff.mp hHold₂
  have hf_cont : ContinuousAt f a := hf.1.continuousOn.continuousAt (hU.mem_nhds ha)
  have hdf_cont := (hf.1.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds ha)
  have hdg_cont :=
    (hg.1.continuousOn_fderiv_of_isOpen hV le_rfl).continuousAt (hV.mem_nhds (hmap ha))
  set M₁ : ℝ := ‖fderiv ℝ f a‖ + 1
  set M₂ : ℝ := ‖fderiv ℝ g (f a)‖ + 1
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  have hbd₁ : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ f x‖ ≤ M₁ :=
    ((continuous_norm.continuousAt.comp hdf_cont).eventually
      (gt_mem_nhds (by simp [M₁]))).mono fun _ h ↦ h.le
  have hbd₂ : ∀ᶠ x in 𝓝 a, ‖fderiv ℝ g (f x)‖ ≤ M₂ :=
    ((continuous_norm.continuousAt.comp (hdg_cont.comp hf_cont)).eventually
      (gt_mem_nhds (by simp [M₂]))).mono fun _ h ↦ h.le
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (Filter.inter_mem (Filter.inter_mem hW₁_nhds (hf_cont.preimage_mem_nhds hW₂_nhds)) hbd₁) hbd₂)
  set B : Set E := Metric.ball a r
  have hB_U : B ⊆ U := (hr_sub.trans fun _ h ↦ h.1.1.1).trans hW₁U
  have hfd : ∀ z ∈ B, DifferentiableAt ℝ f z := fun z hz ↦
    (hf.1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hB_U hz))
  have hgd : ∀ z ∈ B, DifferentiableAt ℝ g (f z) := fun z hz ↦
    (hg.1.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hmap (hB_U hz)))
  have hf_lip : ∀ x ∈ B, ∀ y ∈ B, ‖f x - f y‖ ≤ M₁ * ‖x - y‖ := fun x hx y hy ↦
    (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le hfd (fun z hz ↦ (hr_sub hz).1.2) hy hx
  refine ⟨B, Metric.ball_mem_nhds a hr_pos, hB_U,
    isHolderOn_iff.mpr ⟨C₂ * M₁ ^ (1 + α) + M₂ * C₁, by positivity, fun x hx y hy ↦ ?_⟩⟩
  rw [fderiv_comp x (hgd x hx) (hfd x hx), fderiv_comp y (hgd y hy) (hfd y hy),
    show (fderiv ℝ g (f x)).comp (fderiv ℝ f x) - (fderiv ℝ g (f y)).comp (fderiv ℝ f y) =
      (fderiv ℝ g (f x) - fderiv ℝ g (f y)).comp (fderiv ℝ f x) +
        (fderiv ℝ g (f y)).comp (fderiv ℝ f x - fderiv ℝ f y) by
      ext v; simp [sub_eq_add_neg, add_assoc]]
  have h2 : ‖f x - f y‖ ^ α ≤ M₁ ^ α * ‖x - y‖ ^ α := by
    rw [← Real.mul_rpow hM₁_pos.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hf_lip x hx y hy) hα.1
  have hterm1 :
      ‖(fderiv ℝ g (f x) - fderiv ℝ g (f y)).comp (fderiv ℝ f x)‖ ≤
        C₂ * M₁ ^ (1 + α) * ‖x - y‖ ^ α := by
    calc ‖(fderiv ℝ g (f x) - fderiv ℝ g (f y)).comp (fderiv ℝ f x)‖
        ≤ ‖fderiv ℝ g (f x) - fderiv ℝ g (f y)‖ * ‖fderiv ℝ f x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C₂ * ‖f x - f y‖ ^ α) * M₁ :=
          mul_le_mul (hH₂ (f x) (hr_sub hx).1.1.2 (f y) (hr_sub hy).1.1.2)
            (hr_sub hx).1.2 (norm_nonneg _) (by positivity)
      _ ≤ (C₂ * (M₁ ^ α * ‖x - y‖ ^ α)) * M₁ := by gcongr
      _ = C₂ * M₁ ^ (1 + α) * ‖x - y‖ ^ α := by
          rw [Real.rpow_add hM₁_pos, Real.rpow_one]; ring
  have hterm2 :
      ‖(fderiv ℝ g (f y)).comp (fderiv ℝ f x - fderiv ℝ f y)‖ ≤ M₂ * C₁ * ‖x - y‖ ^ α :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul (hr_sub hy).2 (hH₁ x (hr_sub hx).1.1.1 y (hr_sub hy).1.1.1)
        (norm_nonneg _) hM₂_pos.le).trans_eq (by ring)
  calc ‖(fderiv ℝ g (f x) - fderiv ℝ g (f y)).comp (fderiv ℝ f x) +
          (fderiv ℝ g (f y)).comp (fderiv ℝ f x - fderiv ℝ f y)‖
      ≤ _ := norm_add_le _ _
    _ ≤ (C₂ * M₁ ^ (1 + α) + M₂ * C₁) * ‖x - y‖ ^ α := by linarith

end HolderAndC1AlphaHelpers

/-! ### Sharp Repaired $C^{1,\alpha}$ Characterization (Lemma 4.2) and Formalization Notes §1 -/

section CaracC1Alpha

private lemma rpow_add_le_two_rpow_mul {α a b : ℝ} (hα : 0 ≤ α) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (1 + α) ≤ (2 : ℝ) ^ α * (a ^ (1 + α) + b ^ (1 + α)) := by
  have hmid := (convexOn_rpow (p := 1 + α) (by linarith)).2 ha hb
    (by positivity : (0 : ℝ) ≤ 2⁻¹) (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show 2⁻¹ * a + 2⁻¹ * b = (a + b) / 2 by ring,
    Real.div_rpow (add_nonneg ha hb) (by positivity)] at hmid
  have hmul := (div_le_iff₀ (Real.rpow_pos_of_pos two_pos (1 + α))).mp hmid
  rw [Real.rpow_add two_pos, Real.rpow_one] at hmul
  linarith

section GeneralBanach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Forward Taylor remainder bound for $C^1$ maps with $\alpha$-Hölder derivative on a convex open
set: if $\|\mathrm{d}g_x - \mathrm{d}g_y\| \le C \|x - y\|^\alpha$ on $U$, then
$\|g(y) - g(x) - \mathrm{d}g_x(y - x)\| \le \frac{C}{1+\alpha} \|y - x\|^{1+\alpha}$. -/
theorem lem_carac_c1alpha_forward {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {g : E → F} (hg : ContDiffOn ℝ 1 g U) {α C : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hHold : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ C * ‖x - y‖ ^ α) :
    ∀ x ∈ U, ∀ y ∈ U,
      ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ (C / (1 + α)) * ‖y - x‖ ^ (1 + α) := by
  intro x hx y hy
  by_cases hxy : y = x
  · subst hxy; simp [Real.zero_rpow (by linarith [hα.1] : (1 + α) ≠ 0)]
  have h1α_pos : 0 < 1 + α := by linarith [hα.1]
  set φ : ℝ → F := fun t ↦ g (x + t • (y - x)) - g x - t • fderiv ℝ g x (y - x)
  set φ' : ℝ → F := fun t ↦ (fderiv ℝ g (x + t • (y - x)) - fderiv ℝ g x) (y - x)
  set B : ℝ → ℝ := fun t ↦ (C / (1 + α)) * ‖y - x‖ ^ (1 + α) * t ^ (1 + α)
  set B' : ℝ → ℝ := fun t ↦ C * ‖y - x‖ ^ (1 + α) * t ^ α
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ U := fun t ht ↦ by
    rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
    exact hU_conv hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hg_at := ((hg.differentiableOn one_ne_zero).differentiableAt
      (hU_open.mem_nhds (hseg t ht))).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hlin : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ g x (y - x)) (fderiv ℝ g x (y - x)) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ g x (y - x))
    exact ((hg_at.comp_hasDerivAt t hline).sub_const (g x)).sub hlin
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hmul := (Real.hasDerivAt_rpow_const (x := t) (p := 1 + α)
      (Or.inr (by linarith [hα.1]))).const_mul ((C / (1 + α)) * ‖y - x‖ ^ (1 + α))
    have heq : (C / (1 + α)) * ‖y - x‖ ^ (1 + α) * ((1 + α) * t ^ (1 + α - 1)) = B' t := by
      simp only [B', add_sub_cancel_left]; field_simp [h1α_pos.ne']
    rw [← heq]; exact hmul
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B' t := fun t ht ↦ by
    calc ‖φ' t‖ ≤ ‖fderiv ℝ g (x + t • (y - x)) - fderiv ℝ g x‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * ‖x + t • (y - x) - x‖ ^ α) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (hHold _ (hseg t ⟨ht.1, ht.2.le⟩) x hx) (norm_nonneg _)
      _ = C * (t * ‖y - x‖) ^ α * ‖y - x‖ := by
          rw [show x + t • (y - x) - x = t • (y - x) by abel, norm_smul, Real.norm_of_nonneg ht.1]
      _ = C * (‖y - x‖ * ‖y - x‖ ^ α) * t ^ α := by rw [Real.mul_rpow ht.1 (norm_nonneg _)]; ring
      _ = B' t := by rw [← Real.rpow_one_add' (norm_nonneg _) h1α_pos.ne']
  have h0 : ‖φ 0‖ ≤ B 0 := by simp [φ, B, Real.zero_rpow h1α_pos.ne']
  simpa [φ, B] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) h0 hB_deriv hbound
    (Set.right_mem_Icc.mpr zero_le_one)

/-- Backward Hölder derivative bound from a $(1+\alpha)$-order Taylor remainder estimate on a ball
around $x$ of radius $\|x - y\|$: if
$\|g(v) - g(u) - \mathrm{d}g_u(v - u)\| \le C' \|v - u\|^{1+\alpha}$ on $U$ and
$B(x, \|x - y\|) \subseteq U$, then
$\|\mathrm{d}g_x - \mathrm{d}g_y\| \le 2 (1 + 2^\alpha) C' \|x - y\|^\alpha$. -/
theorem lem_carac_c1alpha_backward {U : Set E} {g : E → F} {α C' : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hC' : 0 ≤ C')
    (hRem : ∀ u ∈ U, ∀ v ∈ U, ‖g v - g u - fderiv ℝ g u (v - u)‖ ≤ C' * ‖v - u‖ ^ (1 + α))
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (hball : Metric.ball x ‖x - y‖ ⊆ U) :
    ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ 2 * (1 + (2 : ℝ) ^ α) * C' * ‖x - y‖ ^ α := by
  have hM_nonneg : 0 ≤ 2 * (1 + (2 : ℝ) ^ α) * C' * ‖x - y‖ ^ α := by positivity
  by_cases hxy : x = y
  · subst hxy; simpa using hM_nonneg
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  refine ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set h : E := ‖v‖⁻¹ • v
  have hh_norm : ‖h‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hstep : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t * ‖(fderiv ℝ g x - fderiv ℝ g y) h‖ ≤ 2 * (1 + (2 : ℝ) ^ α) * C' * ‖x - y‖ ^ α := by
    intro t ht
    set z : E := x + (t * ‖x - y‖) • h
    have hzx_norm : ‖z - x‖ = t * ‖x - y‖ := by
      rw [show z - x = (t * ‖x - y‖) • h by simp [z], norm_smul, hh_norm, mul_one,
        Real.norm_of_nonneg (mul_nonneg ht.1.le hxy_pos.le)]
    have hz_mem : z ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, hzx_norm]; nlinarith [ht.2, hxy_pos])
    have hid :
        (fderiv ℝ g x - fderiv ℝ g y) (x - z) =
          (g z - g x - fderiv ℝ g x (z - x)) + (g x - g y - fderiv ℝ g y (x - y)) -
            (g z - g y - fderiv ℝ g y (z - y)) := by
      have h1 : fderiv ℝ g x (x - z) = -fderiv ℝ g x (z - x) := by
        rw [show x - z = -(z - x) by abel, map_neg]
      have h2 : fderiv ℝ g y (x - z) = fderiv ℝ g y (x - y) - fderiv ℝ g y (z - y) := by
        rw [show x - z = (x - y) - (z - y) by abel, map_sub]
      simp only [sub_apply]; rw [h1, h2]; abel
    have htri :
        ‖(fderiv ℝ g x - fderiv ℝ g y) (x - z)‖ ≤
          C' * ‖z - x‖ ^ (1 + α) + C' * ‖x - y‖ ^ (1 + α) + C' * ‖z - y‖ ^ (1 + α) := by
      rw [hid]
      have hn1 := norm_sub_le ((g z - g x - fderiv ℝ g x (z - x)) +
        (g x - g y - fderiv ℝ g y (x - y))) (g z - g y - fderiv ℝ g y (z - y))
      have hn2 := norm_add_le (g z - g x - fderiv ℝ g x (z - x)) (g x - g y - fderiv ℝ g y (x - y))
      linarith [hRem x hx z hz_mem, hRem y hy x hx, hRem y hy z hz_mem]
    have hzy : ‖z - y‖ ^ (1 + α) ≤ (2 : ℝ) ^ α * (‖z - x‖ ^ (1 + α) + ‖x - y‖ ^ (1 + α)) :=
      (Real.rpow_le_rpow (norm_nonneg _)
        (by simpa [sub_add_sub_cancel] using norm_add_le (z - x) (x - y))
        (by linarith [hα.1])).trans (rpow_add_le_two_rpow_mul hα.1 (norm_nonneg _) (norm_nonneg _))
    have hzx_le : ‖z - x‖ ^ (1 + α) ≤ ‖x - y‖ ^ (1 + α) :=
      Real.rpow_le_rpow (norm_nonneg _) (by rw [hzx_norm]; nlinarith [ht.2, hxy_pos])
        (by linarith [hα.1])
    have hlhs : ‖(fderiv ℝ g x - fderiv ℝ g y) (x - z)‖ =
        (t * ‖x - y‖) * ‖(fderiv ℝ g x - fderiv ℝ g y) h‖ := by
      rw [show x - z = -(t * ‖x - y‖) • h by simp [z], map_smul, norm_smul, norm_neg,
        Real.norm_of_nonneg (mul_nonneg ht.1.le hxy_pos.le)]
    have hcomb : (t * ‖x - y‖) * ‖(fderiv ℝ g x - fderiv ℝ g y) h‖ ≤
        2 * (1 + (2 : ℝ) ^ α) * C' * (‖x - y‖ * ‖x - y‖ ^ α) := by
      rw [← Real.rpow_one_add' (norm_nonneg _) (by linarith [hα.1]), ← hlhs]
      linarith [mul_le_mul_of_nonneg_left hzy hC',
        mul_le_mul_of_nonneg_left hzx_le (by positivity : 0 ≤ (1 + (2 : ℝ) ^ α) * C')]
    exact le_of_mul_le_mul_left (by linarith) hxy_pos
  have hh_le : ‖(fderiv ℝ g x - fderiv ℝ g y) h‖ ≤ 2 * (1 + (2 : ℝ) ^ α) * C' * ‖x - y‖ ^ α := by
    by_contra hlt; push Not at hlt
    set A : ℝ := ‖(fderiv ℝ g x - fderiv ℝ g y) h‖
    set B : ℝ := 2 * (1 + (2 : ℝ) ^ α) * C' * ‖x - y‖ ^ α
    have hA_pos : 0 < A := hM_nonneg.trans_lt hlt
    have hcontra := hstep ((B + A) / (2 * A))
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hmul : (B + A) / (2 * A) * A = (B + A) / 2 := by field_simp [hA_pos.ne']
    linarith
  have hv_eq : ‖(fderiv ℝ g x - fderiv ℝ g y) v‖ = ‖v‖ * ‖(fderiv ℝ g x - fderiv ℝ g y) h‖ := by
    conv_lhs => rw [show v = ‖v‖ • h by simp [h, smul_smul, mul_inv_cancel₀ hv_pos.ne']]
    rw [map_smul, norm_smul, Real.norm_of_nonneg hv_pos.le]
  rw [hv_eq]
  nlinarith [mul_le_mul_of_nonneg_left hh_le hv_pos.le]

/-- Simplified backward bound with constant $6 C'$ (since $2(1 + 2^\alpha) \le 6$ for
$\alpha \in [0, 1]$). -/
theorem lem_carac_c1alpha_backward_six {U : Set E} {g : E → F} {α C' : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hC' : 0 ≤ C')
    (hRem : ∀ u ∈ U, ∀ v ∈ U, ‖g v - g u - fderiv ℝ g u (v - u)‖ ≤ C' * ‖v - u‖ ^ (1 + α))
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (hball : Metric.ball x ‖x - y‖ ⊆ U) :
    ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ 6 * C' * ‖x - y‖ ^ α := by
  have h2α : (2 : ℝ) ^ α ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two hα.2).trans_eq (Real.rpow_one 2)
  have hbase := lem_carac_c1alpha_backward hα hC' hRem hx hy hball
  have hnonneg : 0 ≤ C' * ‖x - y‖ ^ α := mul_nonneg hC' (Real.rpow_nonneg (norm_nonneg _) _)
  nlinarith

/-- Global equivalence between $\alpha$-Hölder continuity of $\mathrm{d}g$ and the
$(1+\alpha)$-order Taylor remainder bound on $U = E$, with $C' = C / (1 + \alpha)$ and
$C = 6 C'$. -/
theorem lem_carac_c1alpha_univ {g : E → F} (hg : ContDiff ℝ 1 g) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (∃ C > 0, ∀ x y : E, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ C * ‖x - y‖ ^ α) ↔
      (∃ C' > 0, ∀ x y : E,
        ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ C' * ‖y - x‖ ^ (1 + α)) := by
  constructor
  · rintro ⟨C, hC, hHold⟩
    exact ⟨C / (1 + α), div_pos hC (by linarith [hα.1]), fun x y ↦
      lem_carac_c1alpha_forward isOpen_univ convex_univ hg.contDiffOn hα
        (fun u _ v _ ↦ hHold u v) x (Set.mem_univ x) y (Set.mem_univ y)⟩
  · rintro ⟨C', hC', hRem⟩
    exact ⟨6 * C', by linarith, fun x y ↦
      lem_carac_c1alpha_backward_six hα hC'.le (fun u _ v _ ↦ hRem u v)
        (Set.mem_univ x) (Set.mem_univ y) (Set.subset_univ _)⟩

/-- Local characterization of $\alpha$-Hölder continuity of $\mathrm{d}g$ on $U$: $\mathrm{d}g$ is
locally $\alpha$-Hölder on $U$ iff every $a \in U$ has a neighborhood with the $(1+\alpha)$-order
Taylor remainder bound. -/
theorem lem_carac_c1alpha_locally {U : Set E} {g : E → F} (hg : ContDiffOn ℝ 1 g U)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsLocallyHolderOn α (fderiv ℝ g) U ↔
      ∀ a ∈ U, ∃ V ∈ 𝓝 a, V ⊆ U ∧
        ∃ C' > 0, ∀ x ∈ V, ∀ y ∈ V,
          ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ C' * ‖y - x‖ ^ (1 + α) := by
  rw [isLocallyHolderOn_iff]
  constructor
  · intro hLoc a ha
    obtain ⟨V, hV_nhds, hVU, hHold⟩ := hLoc a ha
    obtain ⟨C, hC, hH⟩ := isHolderOn_iff.mp hHold
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    exact ⟨Metric.ball a r, Metric.ball_mem_nhds a hr_pos, hr_sub.trans hVU,
      C / (1 + α), div_pos hC (by linarith [hα.1]),
      lem_carac_c1alpha_forward Metric.isOpen_ball (convex_ball a r)
        (hg.mono (hr_sub.trans hVU)) hα (fun x hx y hy ↦ hH x (hr_sub hx) y (hr_sub hy))⟩
  · intro hLoc a ha
    obtain ⟨V, hV_nhds, hVU, C', hC', hRem⟩ := hLoc a ha
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    set r : ℝ := R / 3
    have hball_sub : Metric.ball a r ⊆ V :=
      (Metric.ball_subset_ball (by simp only [r]; linarith : r ≤ R)).trans hR_sub
    refine ⟨Metric.ball a r, Metric.ball_mem_nhds a (by positivity), hball_sub.trans hVU,
      isHolderOn_iff.mpr ⟨6 * C', by linarith, fun x hx y hy ↦ ?_⟩⟩
    have hxy_ball : Metric.ball x ‖x - y‖ ⊆ V := fun z hz ↦ by
      apply hR_sub; rw [Metric.mem_ball] at hx hy hz ⊢
      have hxy_lt : ‖x - y‖ < 2 * r := by
        rw [← dist_eq_norm]; linarith [dist_triangle x a y, dist_comm a y]
      linarith [dist_triangle z x a, show 3 * r = R by simp only [r]; ring]
    exact lem_carac_c1alpha_backward_six hα hC'.le hRem (hball_sub hx) (hball_sub hy) hxy_ball

end GeneralBanach

/-- Counterexample to the global implication $(2) \implies (1)$ on an unbounded convex open strip:
on $U = \{p \in \mathbb{E}^2 \mid |p_1| < 1\}$ with $\alpha = 1/2$, $g(p) = p_0 p_1$ satisfies the
global Taylor remainder estimate with $C' = \sqrt{2}$, yet $\mathrm{d}g$ is not globally
$(1/2)$-Hölder on $U$. -/
theorem counterexample_lem_carac_c1alpha_global :
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {p | |p 1| < 1}
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p 0 * p 1
    (IsOpen U ∧ Convex ℝ U ∧ ContDiffOn ℝ 1 g U) ∧
      (∃ C' > 0, ∀ x ∈ U, ∀ y ∈ U,
        ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ C' * ‖y - x‖ ^ (1 + (1 / 2 : ℝ))) ∧
      ¬ ∃ C > 0, ∀ x ∈ U, ∀ y ∈ U,
        ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ C * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  intro U g
  have hU_open : IsOpen U :=
    isOpen_Iio.preimage (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    change |(a • x + b • y) 1| < 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hx' : |x 1| < 1 := hx; have hy' : |y 1| < 1 := hy
    have htri : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| := by
      simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x 1) (b * y 1)
    rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith
  set p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  set p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hg_fderiv : ∀ p : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ g p = p 0 • p₁ + p 1 • p₀ := fun p ↦ (p₀.hasFDerivAt.mul p₁.hasFDerivAt).fderiv
  refine ⟨⟨hU_open, hU_conv, (p₀.contDiff.mul p₁.contDiff).contDiffOn⟩, ?_, ?_⟩
  · refine ⟨Real.sqrt 2, Real.sqrt_pos.mpr two_pos, fun x hx y hy ↦ ?_⟩
    rw [show g y - g x - fderiv ℝ g x (y - x) = (y 0 - x 0) * (y 1 - x 1) by
      rw [hg_fderiv x]; simp [g, p₀, p₁]; ring, Real.norm_eq_abs, abs_mul]
    have h0_le : |y 0 - x 0| ≤ ‖y - x‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
    have h1_le : |y 1 - x 1| ≤ ‖y - x‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 1
    have h1_lt2 : |y 1 - x 1| ≤ 2 := by
      have hx' : |x 1| < 1 := hx; have hy' : |y 1| < 1 := hy; linarith [abs_sub (y 1) (x 1)]
    have h1_split : |y 1 - x 1| = |y 1 - x 1| ^ (1 / 2 : ℝ) * |y 1 - x 1| ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add' (abs_nonneg _) (by norm_num)]; norm_num
    have h1_half := Real.rpow_le_rpow (abs_nonneg _) h1_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h1_sqrt2 : |y 1 - x 1| ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow (abs_nonneg _) h1_lt2 (by norm_num)
    rw [Real.rpow_one_add' (norm_nonneg _) (by norm_num), h1_split]
    calc |y 0 - x 0| * (|y 1 - x 1| ^ (1 / 2 : ℝ) * |y 1 - x 1| ^ (1 / 2 : ℝ))
        ≤ ‖y - x‖ * (Real.sqrt 2 * ‖y - x‖ ^ (1 / 2 : ℝ)) :=
          mul_le_mul h0_le (mul_le_mul h1_sqrt2 h1_half (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.sqrt_nonneg _)) (by positivity) (norm_nonneg _)
      _ = Real.sqrt 2 * (‖y - x‖ * ‖y - x‖ ^ (1 / 2 : ℝ)) := by ring
  · rintro ⟨C, hC, hHold⟩
    set R : ℝ := (C + 1) ^ 2
    have hR_pos : 0 < R := by positivity
    set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hxU : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U := by
      change |(0 : EuclideanSpace ℝ (Fin 2)) 1| < 1; simp
    have hyU : R • e₀ ∈ U := by change |(R • e₀) 1| < 1; simp [e₀]
    have hR_le : R ≤ ‖fderiv ℝ g 0 - fderiv ℝ g (R • e₀)‖ := by
      have heval : (fderiv ℝ g 0 - fderiv ℝ g (R • e₀)) e₁ = -R := by
        rw [sub_apply, hg_fderiv 0, hg_fderiv (R • e₀)]; simp [p₀, p₁, e₀, e₁]
      calc R = ‖(fderiv ℝ g 0 - fderiv ℝ g (R • e₀)) e₁‖ := by
            rw [heval, norm_neg, Real.norm_of_nonneg hR_pos.le]
        _ ≤ ‖fderiv ℝ g 0 - fderiv ℝ g (R • e₀)‖ * ‖e₁‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ g 0 - fderiv ℝ g (R • e₀)‖ := by simp [e₁]
    have hbd := hHold 0 hxU (R • e₀) hyU
    rw [show ‖(0 : EuclideanSpace ℝ (Fin 2)) - R • e₀‖ = R by
      simp [e₀, norm_smul, abs_of_pos hR_pos], ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by linarith : 0 ≤ C + 1)] at hbd
    nlinarith [hR_le.trans hbd]

/-- Counterexample to the swapped constant inequality $(1 + \alpha) C \le C'$: on $U = \mathbb{R}$
with $\alpha = 1$, $g(x) = x^2 / 2$ has sharp derivative Lipschitz constant $C = 1$ and sharp
Taylor remainder constant $C' = 1 / 2$, so $(1 + \alpha) C \le C'$ fails for every valid derivative
Hölder constant $C$. -/
theorem counterexample_lem_carac_c1alpha_const_swap :
    let g : ℝ → ℝ := fun x ↦ x ^ 2 / 2
    ContDiff ℝ 1 g ∧
      (∀ x y : ℝ, ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ (1 + (1 : ℝ))) ∧
      (∀ C : ℝ, (∀ x y : ℝ, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ C * ‖x - y‖ ^ (1 : ℝ)) →
        1 ≤ C ∧ ¬ ((1 + (1 : ℝ)) * C ≤ 1 / 2)) := by
  intro g
  have hg_cd : ContDiff ℝ 1 g := (contDiff_id.pow 2).div_const 2
  have hg_deriv : ∀ x : ℝ, HasDerivAt g x x := fun x ↦ by
    have h : HasDerivAt (fun y : ℝ ↦ y * y / 2) ((1 * x + x * 1) / 2) x :=
      ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2
    rw [show (fun y : ℝ ↦ y * y / 2) = g by ext y; simp [g, sq]] at h
    convert h using 1; ring
  have hg_fderiv : ∀ x : ℝ, fderiv ℝ g x = x • ContinuousLinearMap.id ℝ ℝ := fun x ↦ by
    ext; rw [(hg_deriv x).hasFDerivAt.fderiv]; simp
  refine ⟨hg_cd, fun x y ↦ ?_, fun C hC ↦ ?_⟩
  · rw [hg_fderiv x]
    have hrem : y ^ 2 / 2 - x ^ 2 / 2 - x * (y - x) = (y - x) ^ 2 / 2 := by ring
    simp only [g, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hrem]
    rw [Real.norm_eq_abs, abs_div, abs_sq, show |(2 : ℝ)| = 2 by norm_num,
      show (1 + (1 : ℝ)) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
    linarith
  · have h10 := hC 1 0
    rw [hg_fderiv 1, hg_fderiv 0] at h10
    simp only [one_smul, zero_smul, sub_zero, ContinuousLinearMap.norm_id, norm_one,
      Real.one_rpow, mul_one] at h10
    exact ⟨h10, by linarith⟩

end CaracC1Alpha

/-! ### Local Inverse Hölder Estimate (Lemma 4.6) and $C^{1,\alpha}$ IFT (Theorem 4.5) -/

section InverseFunctionC1Alpha

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Chain-rule inverse identities for the Fréchet derivatives of a $C^1$ local diffeomorphism. -/
private lemma fderiv_symm_comp_fderiv {e : OpenPartialHomeomorph E F}
    (he : ContDiffOn ℝ 1 e e.source) (hesymm : ContDiffOn ℝ 1 e.symm e.target)
    {x : E} (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ F := by
  have hfe := ((he.differentiableOn one_ne_zero).differentiableAt
    (e.open_source.mem_nhds hx)).hasFDerivAt
  have hfs := ((hesymm.differentiableOn one_ne_zero).differentiableAt
    (e.open_target.mem_nhds (e.mapsTo hx))).hasFDerivAt
  have hleft_eq : (e.symm ∘ e) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) fun z hz ↦ e.left_inv hz
  have hleft := ((hfs.comp x hfe).congr_of_eventuallyEq hleft_eq.symm).unique (hasFDerivAt_id x)
  have hfe' : HasFDerivAt e (fderiv ℝ e (e.symm (e x))) (e.symm (e x)) := by
    simpa [e.left_inv hx] using hfe
  have hcomp_right :
      HasFDerivAt (e ∘ e.symm) ((fderiv ℝ e x).comp (fderiv ℝ e.symm (e x))) (e x) := by
    simpa [e.left_inv hx] using hfe'.comp (e x) hfs
  have hright_eq : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds (e.mapsTo hx)) fun z hz ↦ e.right_inv hz
  exact ⟨hleft, (hcomp_right.congr_of_eventuallyEq hright_eq.symm).unique (hasFDerivAt_id (e x))⟩

/-- Sharper quantitative local inverse Hölder estimate: on a convex $W \subseteq e.\mathrm{source}$
with $\mathrm{d}e$ $\alpha$-Hölder of constant $C$,
$\|\mathrm{d}e^{-1}_{e(x)}\| \le 2 \|\mathrm{d}e^{-1}_{e(a)}\|$, and
$\|\mathrm{d}e^{-1}_{e(a)} \circ \mathrm{d}e_x - \mathrm{id}_E\| \le 1/2$, the derivative
$\mathrm{d}e^{-1}$ is $\alpha$-Hölder on $e(W)$ with constant
$2^{2+\alpha} \|\mathrm{d}e^{-1}_{e(a)}\|^{2+\alpha} C$. -/
theorem lem_constant_holder_inversion_local_sharp {e : OpenPartialHomeomorph E F}
    (he : ContDiffOn ℝ 1 e e.source) (hesymm : ContDiffOn ℝ 1 e.symm e.target)
    {W : Set E} (hW_conv : Convex ℝ W) (hW_sub : W ⊆ e.source)
    {a : E} {α C : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hHold : IsHolderOnWith C α (fderiv ℝ e) W)
    (hnorm : ∀ x ∈ W, ‖fderiv ℝ e.symm (e x)‖ ≤ 2 * ‖fderiv ℝ e.symm (e a)‖)
    (hcomp : ∀ x ∈ W,
      ‖(fderiv ℝ e.symm (e a)).comp (fderiv ℝ e x) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    IsHolderOnWith ((2 : ℝ) ^ (2 + α) * ‖fderiv ℝ e.symm (e a)‖ ^ (2 + α) * C) α
      (fderiv ℝ e.symm) (e '' W) := by
  have hC : 0 ≤ C := (isHolderOnWith_iff.mp hHold).1
  have hHold' := (isHolderOnWith_iff.mp hHold).2
  set M : ℝ := ‖fderiv ℝ e.symm (e a)‖
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  rw [isHolderOnWith_iff]; refine ⟨by positivity, ?_⟩
  set L₀ : F →L[ℝ] E := fderiv ℝ e.symm (e a)
  set φ : E → E := fun x ↦ L₀ (e x - e a) - (x - a)
  have hφ_deriv : ∀ x ∈ W,
      HasFDerivWithinAt φ (L₀.comp (fderiv ℝ e x) - ContinuousLinearMap.id ℝ E) W x :=
    fun x hx ↦ ((L₀.hasFDerivAt.comp x (((he.differentiableOn one_ne_zero).differentiableAt
      (e.open_source.mem_nhds (hW_sub hx))).hasFDerivAt.sub_const (e a))).sub
      ((hasFDerivAt_id x).sub_const a)).hasFDerivWithinAt
  have hlip : ∀ x₁ ∈ W, ∀ x₂ ∈ W, ‖x₂ - x₁‖ ≤ 2 * M * ‖e x₂ - e x₁‖ := fun x₁ hx₁ x₂ hx₂ ↦ by
    have hmvt := hW_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le hφ_deriv hcomp hx₁ hx₂
    rw [show φ x₂ - φ x₁ = L₀ (e x₂ - e x₁) - (x₂ - x₁) by simp only [φ, map_sub]; abel] at hmvt
    have hrev : ‖x₂ - x₁‖ - ‖L₀ (e x₂ - e x₁)‖ ≤ ‖L₀ (e x₂ - e x₁) - (x₂ - x₁)‖ := by
      simpa [norm_sub_rev] using
        (le_abs_self _).trans (abs_norm_sub_norm_le (x₂ - x₁) (L₀ (e x₂ - e x₁)))
    linarith [ContinuousLinearMap.le_opNorm L₀ (e x₂ - e x₁)]
  rintro y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩
  have hid₁ := fderiv_symm_comp_fderiv he hesymm (hW_sub hx₁)
  have hid₂ := fderiv_symm_comp_fderiv he hesymm (hW_sub hx₂)
  have hres :
      fderiv ℝ e.symm (e x₁) - fderiv ℝ e.symm (e x₂) =
        (fderiv ℝ e.symm (e x₁)).comp
          ((fderiv ℝ e x₂ - fderiv ℝ e x₁).comp (fderiv ℝ e.symm (e x₂))) := by
    ext v
    have h1 : (fderiv ℝ e x₂) ((fderiv ℝ e.symm (e x₂)) v) = v := by
      simpa using congrArg (fun L : F →L[ℝ] F ↦ L v) hid₂.2
    have h2 : (fderiv ℝ e.symm (e x₁)) ((fderiv ℝ e x₁) ((fderiv ℝ e.symm (e x₂)) v)) =
        (fderiv ℝ e.symm (e x₂)) v := by
      simpa using congrArg (fun L : E →L[ℝ] E ↦ L ((fderiv ℝ e.symm (e x₂)) v)) hid₁.1
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, h1, h2]
  rw [hres]
  have hdx_pow : ‖x₂ - x₁‖ ^ α ≤ (2 : ℝ) ^ α * M ^ α * ‖e x₁ - e x₂‖ ^ α := by
    calc ‖x₂ - x₁‖ ^ α ≤ (2 * M * ‖e x₂ - e x₁‖) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) (hlip x₁ hx₁ x₂ hx₂) hα.1
      _ = (2 : ℝ) ^ α * M ^ α * ‖e x₁ - e x₂‖ ^ α := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.mul_rpow zero_le_two hM_nonneg,
            norm_sub_rev]
  have h2pow : (2 : ℝ) ^ (2 + α) = 4 * (2 : ℝ) ^ α := by rw [Real.rpow_add two_pos]; norm_num
  have hMpow : M ^ (2 + α) = M ^ 2 * M ^ α := by
    by_cases hM0 : M = 0
    · rw [hM0, Real.zero_rpow (by linarith [hα.1] : (2 + α) ≠ 0)]; simp
    · rw [Real.rpow_add (lt_of_le_of_ne hM_nonneg (Ne.symm hM0)),
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  calc ‖(fderiv ℝ e.symm (e x₁)).comp
          ((fderiv ℝ e x₂ - fderiv ℝ e x₁).comp (fderiv ℝ e.symm (e x₂)))‖
      ≤ ‖fderiv ℝ e.symm (e x₁)‖ *
          (‖fderiv ℝ e x₂ - fderiv ℝ e x₁‖ * ‖fderiv ℝ e.symm (e x₂)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ (2 * M) * ((C * ‖x₂ - x₁‖ ^ α) * (2 * M)) := by
        have := hnorm x₁ hx₁; have := hnorm x₂ hx₂; have := hHold' x₂ hx₂ x₁ hx₁; gcongr
    _ ≤ 4 * M ^ 2 * C * ((2 : ℝ) ^ α * M ^ α * ‖e x₁ - e x₂‖ ^ α) := by
        rw [show (2 * M) * (C * ‖x₂ - x₁‖ ^ α * (2 * M)) = 4 * M ^ 2 * C * ‖x₂ - x₁‖ ^ α by ring]
        exact mul_le_mul_of_nonneg_left hdx_pow (by positivity)
    _ = (2 : ℝ) ^ (2 + α) * M ^ (2 + α) * C * ‖e x₁ - e x₂‖ ^ α := by
        rw [h2pow, hMpow]; ring

/-- Quantitative local inverse Hölder estimate with the constant
$\frac{3 \cdot 2^{3 + \alpha} \|\mathrm{d}e^{-1}_{e(a)}\|^{2 + \alpha}}{1 + \alpha} C$. -/
theorem lem_constant_holder_inversion_local {e : OpenPartialHomeomorph E F}
    (he : ContDiffOn ℝ 1 e e.source) (hesymm : ContDiffOn ℝ 1 e.symm e.target)
    {W : Set E} (hW_conv : Convex ℝ W) (hW_sub : W ⊆ e.source)
    {a : E} {α C : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hHold : IsHolderOnWith C α (fderiv ℝ e) W)
    (hnorm : ∀ x ∈ W, ‖fderiv ℝ e.symm (e x)‖ ≤ 2 * ‖fderiv ℝ e.symm (e a)‖)
    (hcomp : ∀ x ∈ W,
      ‖(fderiv ℝ e.symm (e a)).comp (fderiv ℝ e x) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    IsHolderOnWith
      (((3 * (2 : ℝ) ^ (3 + α) * ‖fderiv ℝ e.symm (e a)‖ ^ (2 + α)) / (1 + α)) * C)
      α (fderiv ℝ e.symm) (e '' W) := by
  have hsharp :=
    lem_constant_holder_inversion_local_sharp he hesymm hW_conv hW_sub hα hHold hnorm hcomp
  have h2pow : (2 : ℝ) ^ (3 + α) = 2 * (2 : ℝ) ^ (2 + α) := by
    rw [show (3 + α : ℝ) = 1 + (2 + α) by ring, Real.rpow_add two_pos, Real.rpow_one]
  have hconst : (2 : ℝ) ^ (2 + α) ≤ (3 * (2 : ℝ) ^ (3 + α)) / (1 + α) := by
    rw [le_div_iff₀ (by linarith [hα.1]), h2pow]
    nlinarith [hα.2, Real.rpow_nonneg zero_le_two (2 + α)]
  refine hsharp.mono Set.Subset.rfl ?_
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hconst
      (Real.rpow_nonneg (norm_nonneg (fderiv ℝ e.symm (e a))) (2 + α)))
    (isHolderOnWith_iff.mp hHold).1
  linarith [show (3 * (2 : ℝ) ^ (3 + α)) / (1 + α) * ‖fderiv ℝ e.symm (e a)‖ ^ (2 + α) * C =
    ((3 * (2 : ℝ) ^ (3 + α) * ‖fderiv ℝ e.symm (e a)‖ ^ (2 + α)) / (1 + α)) * C by ring]

/-- $C^{1,\alpha}$ Inverse Function Theorem on Banach spaces: if $f : U \to F$ is $C^{1,\alpha}$
on an open set $U \subseteq E$, $a \in U$, and $\mathrm{d}f_a$ is a continuous linear equivalence,
then $f$ restricts on an open neighborhood of $a$ in $U$ to a $C^{1,\alpha}$-diffeomorphism. -/
theorem theo_inverse_function_c1alpha [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {f : E → F} (hf : IsC1AlphaOn α f U) {a : E} (ha : a ∈ U)
    {L : E ≃L[ℝ] F} (hL : fderiv ℝ f a = (L : E →L[ℝ] F)) :
    ∃ e : OpenPartialHomeomorph E F,
      a ∈ e.source ∧ e.source ⊆ U ∧ Set.EqOn e f e.source ∧ IsC1AlphaDiffeoOn α e := by
  have hcd := (isC1AlphaOn_iff.mp hf).1
  have hloc := (isC1AlphaOn_iff.mp hf).2
  have hcd_at : ContDiffAt ℝ 1 f a := hcd.contDiffAt (hU.mem_nhds ha)
  have hfderiv_a : HasFDerivAt f (L : E →L[ℝ] F) a :=
    hL ▸ ((hcd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ha)).hasFDerivAt
  have hstrict := hcd_at.hasStrictFDerivAt hfderiv_a one_ne_zero
  set e₀ : OpenPartialHomeomorph E F := hstrict.toOpenPartialHomeomorph f
  have he₀_coe : (e₀ : E → F) = f := hstrict.toOpenPartialHomeomorph_coe
  have hinv_cd_at : ContDiffAt ℝ 1 e₀.symm (f a) := by
    have h : ContDiffAt ℝ 1 (hstrict.localInverse f L a) (f a) :=
      hcd_at.to_localInverse hfderiv_a one_ne_zero
    rwa [HasStrictFDerivAt.localInverse_def hstrict] at h
  obtain ⟨O, hO_sub, hO_open, hfa_O⟩ :=
    _root_.eventually_nhds_iff.mp (hinv_cd_at.eventually (by decide))
  set S : Set E := e₀.source ∩ U ∩ e₀ ⁻¹' O
  have hS_open : IsOpen S := by
    rw [show S = (e₀.source ∩ e₀ ⁻¹' O) ∩ U by ext x; simp [S]; tauto]
    exact (e₀.continuousOn.isOpen_inter_preimage e₀.open_source hO_open).inter hU
  set e : OpenPartialHomeomorph E F := e₀.restrOpen S hS_open
  have he_source : e.source = S := by
    rw [OpenPartialHomeomorph.restrOpen_source]; ext x; simp [S]; tauto
  have he_coe : (e : E → F) = f := by rw [OpenPartialHomeomorph.coe_restrOpen, he₀_coe]
  have he_source_sub_U : e.source ⊆ U := by rw [he_source]; exact fun _ h ↦ h.1.2
  have he_target_sub_O : e.target ⊆ O := fun y hy ↦ by
    have hx : e.symm y ∈ S := he_source ▸ e.map_target hy
    have hinv : e₀ (e.symm y) = y := by
      have h1 : e (e.symm y) = y := e.right_inv hy
      rwa [OpenPartialHomeomorph.coe_restrOpen] at h1
    exact hinv ▸ hx.2
  have he_cd : ContDiffOn ℝ 1 e e.source := he_coe ▸ hcd.mono he_source_sub_U
  have he_loc : IsLocallyHolderOn α (fderiv ℝ e) e.source :=
    he_coe ▸ hloc.mono he_source_sub_U e.open_source
  have he_symm_cd : ContDiffOn ℝ 1 e.symm e.target := fun y hy ↦
    (hO_sub y (he_target_sub_O hy)).contDiffWithinAt
  have he_symm_loc : IsLocallyHolderOn α (fderiv ℝ e.symm) e.target := by
    rw [isLocallyHolderOn_iff]
    intro y₀ hy₀
    set x₀ : E := e.symm y₀
    have hx₀ : x₀ ∈ e.source := e.map_target hy₀
    have hex₀ : e x₀ = y₀ := e.right_inv hy₀
    by_cases hM0 : ‖fderiv ℝ e.symm (e x₀)‖ = 0
    · have hid0 := (fderiv_symm_comp_fderiv he_cd he_symm_cd hx₀).1
      rw [norm_eq_zero.mp hM0, ContinuousLinearMap.zero_comp] at hid0
      have hsub_E : ∀ v : E, v = 0 := fun v ↦ by
        simpa using (congrArg (fun T : E →L[ℝ] E ↦ T v) hid0).symm
      refine ⟨e.target, e.open_target.mem_nhds hy₀, Set.Subset.rfl,
        isHolderOn_iff.mpr ⟨1, one_pos, fun y₁ _ y₂ _ ↦ ?_⟩⟩
      rw [show fderiv ℝ e.symm y₁ - fderiv ℝ e.symm y₂ = 0 by ext v; simp [hsub_E],
        norm_zero, one_mul]
      exact Real.rpow_nonneg (norm_nonneg _) _
    · have hM_pos : 0 < ‖fderiv ℝ e.symm (e x₀)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hM0)
      obtain ⟨V₀, hV₀_nhds, hV₀_sub, hV₀_Hold⟩ := (isLocallyHolderOn_iff.mp he_loc) x₀ hx₀
      obtain ⟨C, hC_pos, hHold⟩ := isHolderOn_iff.mp hV₀_Hold
      have hde_cont := (he_cd.continuousOn_fderiv_of_isOpen e.open_source le_rfl).continuousAt
        (e.open_source.mem_nhds hx₀)
      have hds_cont : ContinuousAt (fun x ↦ fderiv ℝ e.symm (e x)) x₀ :=
        ((he_symm_cd.continuousOn_fderiv_of_isOpen e.open_target le_rfl).continuousAt
          (e.open_target.mem_nhds (e.mapsTo hx₀))).comp
          (he_cd.continuousOn.continuousAt (e.open_source.mem_nhds hx₀))
      have hnorm_ev : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ e.symm (e x)‖ ≤ 2 * ‖fderiv ℝ e.symm (e x₀)‖ :=
        ((continuous_norm.continuousAt.comp hds_cont).eventually
          (gt_mem_nhds (by dsimp; linarith))).mono fun _ h ↦ h.le
      have hcomp_ev : ∀ᶠ x in 𝓝 x₀,
          ‖(fderiv ℝ e.symm (e x₀)).comp (fderiv ℝ e x) - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 := by
        have hcont := ((ContinuousLinearMap.compL ℝ E F E
          (fderiv ℝ e.symm (e x₀))).continuous.continuousAt.comp hde_cont).sub
          (continuousAt_const (y := ContinuousLinearMap.id ℝ E))
        have h0 : ‖(fderiv ℝ e.symm (e x₀)).comp (fderiv ℝ e x₀) - ContinuousLinearMap.id ℝ E‖ <
            1 / 2 := by
          rw [(fderiv_symm_comp_fderiv he_cd he_symm_cd hx₀).1, sub_self, norm_zero]; norm_num
        exact ((continuous_norm.continuousAt.comp hcont).eventually
          (gt_mem_nhds h0)).mono fun _ h ↦ h.le
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
        (Filter.inter_mem (Filter.inter_mem hV₀_nhds hnorm_ev) hcomp_ev)
      set W : Set E := Metric.ball x₀ r
      have hW_V₀ : W ⊆ V₀ := hr_sub.trans fun _ h ↦ h.1.1
      have hW_src : W ⊆ e.source := hW_V₀.trans hV₀_sub
      have hW_Hold : IsHolderOnWith C α (fderiv ℝ e) W :=
        isHolderOnWith_iff.mpr ⟨hC_pos.le, fun x₁ hx₁ x₂ hx₂ ↦ hHold x₁ (hW_V₀ hx₁) x₂ (hW_V₀ hx₂)⟩
      have hinv_Hold := lem_constant_holder_inversion_local_sharp he_cd he_symm_cd
        (convex_ball x₀ r) hW_src hα hW_Hold
        (fun x hx ↦ (hr_sub hx).1.2) (fun x hx ↦ (hr_sub hx).2)
      refine ⟨e '' W,
        ((e.isOpen_image_iff_of_subset_source hW_src).mpr Metric.isOpen_ball).mem_nhds
          ⟨x₀, Metric.mem_ball_self hr_pos, hex₀⟩,
        Set.image_subset_iff.mpr fun x hx ↦ e.mapsTo (hW_src hx),
        isHolderOn_iff.mpr ⟨(2 : ℝ) ^ (2 + α) * ‖fderiv ℝ e.symm (e x₀)‖ ^ (2 + α) * C,
          by positivity, (isHolderOnWith_iff.mp hinv_Hold).2⟩⟩
  refine ⟨e, by rw [he_source]; exact ⟨⟨hstrict.mem_toOpenPartialHomeomorph_source, ha⟩,
    by rwa [he₀_coe]⟩, he_source_sub_U, fun x _ ↦ congrFun he_coe x, ?_⟩
  rw [isC1AlphaDiffeoOn_iff, isC1AlphaOn_iff, isC1AlphaOn_iff]
  exact ⟨⟨he_cd, he_loc⟩, ⟨he_symm_cd, he_symm_loc⟩⟩

end InverseFunctionC1Alpha

end Papers.arxiv_2602_12999
