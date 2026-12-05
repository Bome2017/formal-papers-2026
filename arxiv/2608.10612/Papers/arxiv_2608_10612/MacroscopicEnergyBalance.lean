module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_10612.MacroscopicBalance

import PaperLib.Analysis.CompressibleEuler.RadialEquations
import PaperLib.Analysis.QuantitativeRectifiability.HeatKernel
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Particle Hierarchy, Potential-Energy Balance, and Symmetrization Errata

Formalization of the two-particle local BBGKY hierarchy `(2.16)`, macroscopic potential-energy
balance `(2.17)`, and concrete errata counterexamples for `(2.13)`, `(2.15)`, and `(2.18)` of
*Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern Exposition*
(`arXiv:2608.10612`, Section 2.2, lines 611–762) under standard Lean axioms. The total-energy
balance `(2.18)` follows in `MacroscopicTotalEnergy.lean`.

## Main declarations

* `Papers.«arxiv-2608.10612».errata_2_13_2_15_counterexample`: smooth symmetric 2-particle
  phase-space density refuting printed `(2.13)` (`u^β`), `(2.15)` line 669 (`u' = u + v₁`), and
  `(2.18)` with either `u' = u - v₁` or `u' = u + v₁`, while confirming repaired `(2.18)` with
  `u' = u`.
* `Papers.«arxiv-2608.10612».bbgky_phi2_local_hierarchy`: `l = 2` local BBGKY hierarchy
  `(2.16)` with exact `ε⁻¹` scaling and `v₁^α ∂_{ξ₁^α} φ_{N2}` transport.
* `Papers.«arxiv-2608.10612».hasDerivAt_macroPotentialEnergy`,
  `Papers.«arxiv-2608.10612».hasFDerivAt_macroPotentialEnergyFlux`,
  `Papers.«arxiv-2608.10612».macroPotentialEnergy_balance_eq`: potential-energy regularity and
  macroscopic potential-energy balance `(2.17)` with repaired `K / (D * ε)` factor on the RHS.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`, Section 2.2, lines 611–762):
  - `(2.12)`–`(2.15)` and `(2.18)` errata counterexamples: `errata_2_13_2_15_counterexample`.
  - `(2.16)` (lines 677–688): `bbgky_phi2_local_hierarchy`.
  - `(2.17)` (lines 692–715): `macroPotentialEnergy_balance_eq`.

## Formalization notes

* Equation `(2.13)` (line 628) prints `u^β` on the RHS instead of `u'^β = (u + v₁)^β`.
* The derivation below `(2.15)` (line 669) writes `u - v₁`, whereas line 623 defined `u' = u + v₁`.
* Equation `(2.16)` (lines 682–684) prints `v₁^β φ_{N2, v₁^β}` instead of `v₁^α φ_{N2, ξ₁^α}`,
  places `-2K Φ'(|ξ₁|)(ξ₁^α/|ξ₁|) φ_{N2, u^α}` outside `ε⁻¹ [...]` instead of inside on
  `φ_{N2, v₁^α}`, and omits `ε⁻¹` in `(2.17)` (line 707).
* Equation `(2.18)` (line 729) uses `u'` referencing `(2.15)`, whereas symmetrizing
  `(u + ½ v₁) φ₂` requires `u' = u` (`phi2 (x - ε • ξ₁) u ξ₁ v₁`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset MeasureTheory Metric Real Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

section

local instance instSigmaFiniteSpace3MacE : SigmaFinite (volume : Measure Space3) := inferInstance

/-! ### 1. Measure-Preserving Symmetrization Maps and Errata Counterexamples -/

private def pairShiftLeft (d : Space3) : Space3 × Space3 ≃ᵐ Space3 × Space3 where
  toFun p := (p.1 + d, p.2)
  invFun p := (p.1 - d, p.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  measurable_toFun := (measurable_fst.add measurable_const).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub measurable_const).prodMk measurable_snd

private lemma mp_pairShiftLeft (d : Space3) :
    MeasurePreserving (pairShiftLeft d) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_right (volume : Measure Space3) d).prod (MeasurePreserving.id _)

private def pairShiftRight (d : Space3) : Space3 × Space3 ≃ᵐ Space3 × Space3 where
  toFun p := (p.1, p.2 + d)
  invFun p := (p.1, p.2 - d)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add measurable_const)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_const)

private lemma mp_pairShiftRight (d : Space3) :
    MeasurePreserving (pairShiftRight d) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id _).prod (measurePreserving_add_right (volume : Measure Space3) d)

private def pairShearLeft (c : ℝ) : Space3 × Space3 ≃ᵐ Space3 × Space3 where
  toFun p := (p.1 + c • p.2, p.2)
  invFun p := (p.1 - c • p.2, p.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  measurable_toFun := (measurable_fst.add (measurable_snd.const_smul c)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub (measurable_snd.const_smul c)).prodMk measurable_snd

private lemma mp_pairShearLeft (c : ℝ) : MeasurePreserving (pairShearLeft c) volume volume := by
  refine ⟨(pairShearLeft c).measurable, ?_⟩
  rw [Measure.volume_eq_prod]; refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (pairShearLeft c).measurable hs,
    Measure.prod_apply_symm ((pairShearLeft c).measurable hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun b ↦ ?_
  have hpre : (fun a : Space3 ↦ (a, b)) ⁻¹' (pairShearLeft c ⁻¹' s) =
      (fun a : Space3 ↦ a + c • b) ⁻¹' ((fun a : Space3 ↦ (a, b)) ⁻¹' s) := rfl
  rw [hpre, measure_preimage_add_right]

private def pairShearRight (c : ℝ) : Space3 × Space3 ≃ᵐ Space3 × Space3 where
  toFun p := (p.1, p.2 + c • p.1)
  invFun p := (p.1, p.2 - c • p.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (measurable_fst.const_smul c))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (measurable_fst.const_smul c))

private lemma mp_pairShearRight (c : ℝ) : MeasurePreserving (pairShearRight c) volume volume := by
  refine ⟨(pairShearRight c).measurable, ?_⟩
  rw [Measure.volume_eq_prod]; refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (pairShearRight c).measurable hs,
    Measure.prod_apply ((pairShearRight c).measurable hs), Measure.prod_apply hs]
  refine lintegral_congr fun a ↦ ?_
  have hpre : (fun b : Space3 ↦ (a, b)) ⁻¹' (pairShearRight c ⁻¹' s) =
      (fun b : Space3 ↦ b + c • a) ⁻¹' ((fun b : Space3 ↦ (a, b)) ⁻¹' s) := rfl
  rw [hpre, measure_preimage_add_right]

private def pairNegRight : Space3 × Space3 ≃ᵐ Space3 × Space3 :=
  (MeasurableEquiv.refl Space3).prodCongr
    { toFun := fun x : Space3 ↦ -x
      invFun := fun x : Space3 ↦ -x
      left_inv := neg_neg
      right_inv := neg_neg
      measurable_toFun := measurable_neg
      measurable_invFun := measurable_neg }

private lemma mp_pairNegRight : MeasurePreserving pairNegRight volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id _).prod (Measure.measurePreserving_neg (volume : Measure Space3))

private lemma integral_fderiv_eq_zero_E {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {g : E → ℝ} {v : E}
    (hg_int : Integrable g volume) (hg'_int : Integrable (fun x ↦ fderiv ℝ g x v) volume)
    (hg_diff : ∀ x : E, DifferentiableAt ℝ g x) : ∫ x : E, fderiv ℝ g x v = 0 := by
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E ↦ (1 : ℝ)) (g := g) (v := v) (by simp) (by simpa using hg'_int)
    (by simpa using hg_int) (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hg_diff x)

private lemma hasDerivAt_integral_mul_E {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {w : Y → ℝ} {g : ℝ → Y → ℝ} {t₀ rt : ℝ} (hrt : 0 < rt)
    (hMeas : ∀ τ ∈ ball t₀ rt, AEStronglyMeasurable (fun y ↦ w y * g τ y) μ)
    (hInt : Integrable (fun y ↦ w y * g t₀ y) μ)
    (hMeas_d : AEStronglyMeasurable (fun y ↦ w y * deriv (fun τ ↦ g τ y) t₀) μ)
    (hdiff : ∀ᵐ y ∂μ, ∀ τ ∈ ball t₀ rt, DifferentiableAt ℝ (fun τ' ↦ g τ' y) τ)
    {bound : Y → ℝ} (hb_int : Integrable bound μ)
    (hb : ∀ᵐ y ∂μ, ∀ τ ∈ ball t₀ rt, ‖w y * deriv (fun τ' ↦ g τ' y) τ‖ ≤ bound y) :
    Integrable (fun y ↦ w y * deriv (fun τ ↦ g τ y) t₀) μ ∧
      HasDerivAt (fun τ ↦ ∫ y, w y * g τ y ∂μ) (∫ y, w y * deriv (fun τ ↦ g τ y) t₀ ∂μ) t₀ :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t₀ hrt)
    (Eventually.mono (ball_mem_nhds t₀ hrt) hMeas) hInt hMeas_d hb hb_int
    (hdiff.mono fun y hy τ hτ ↦ (hy τ hτ).hasDerivAt.const_mul (w y))

private lemma hasFDerivAt_integral_mul_apply_E {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Y] {μ : Measure Y} {w : Y → ℝ} {g : E → Y → ℝ}
    {p₀ : E} (v : E) {rp : ℝ} (hrp : 0 < rp)
    (hMeas : ∀ p ∈ ball p₀ rp, AEStronglyMeasurable (fun y ↦ w y * g p y) μ)
    (hInt : Integrable (fun y ↦ w y * g p₀ y) μ)
    (hMeas_d : AEStronglyMeasurable (fun y ↦ (w y) • fderiv ℝ (fun p ↦ g p y) p₀) μ)
    (hdiff : ∀ᵐ y ∂μ, ∀ p ∈ ball p₀ rp, DifferentiableAt ℝ (fun p' ↦ g p' y) p)
    {bound : Y → ℝ} (hb_int : Integrable bound μ)
    (hb : ∀ᵐ y ∂μ, ∀ p ∈ ball p₀ rp, ‖(w y) • fderiv ℝ (fun p' ↦ g p' y) p‖ ≤ bound y) :
    Integrable (fun y ↦ w y * fderiv ℝ (fun p ↦ g p y) p₀ v) μ ∧
      HasFDerivAt (fun p ↦ ∫ y, w y * g p y ∂μ)
        (∫ y, (w y) • fderiv ℝ (fun p ↦ g p y) p₀ ∂μ) p₀ ∧
      fderiv ℝ (fun p ↦ ∫ y, w y * g p y ∂μ) p₀ v =
        ∫ y, w y * fderiv ℝ (fun p ↦ g p y) p₀ v ∂μ := by
  have hs := ball_mem_nhds p₀ hrp
  have hMeas_d' : AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun p ↦ w y * g p y) p₀) μ :=
    hMeas_d.congr (hdiff.mono fun y hy ↦ (((hy p₀ (mem_ball_self hrp)).hasFDerivAt.const_mul
      _).fderiv.trans (by ext u; simp [smul_eq_mul])).symm)
  have hb' : ∀ᵐ y ∂μ, ∀ p ∈ ball p₀ rp, ‖fderiv ℝ (fun p' ↦ w y * g p' y) p‖ ≤ bound y := by
    filter_upwards [hdiff, hb] with y hy hbd p hp
    have hfe : fderiv ℝ (fun p' ↦ w y * g p' y) p = (w y) • fderiv ℝ (fun p' ↦ g p' y) p :=
      ((hy p hp).hasFDerivAt.const_mul _).fderiv.trans (by ext u; simp [smul_eq_mul])
    rw [hfe]; exact hbd p hp
  have hd0 := hasFDerivAt_integral_of_dominated_of_fderiv_le hs (Eventually.mono hs hMeas)
    hInt hMeas_d' hb' hb_int (hdiff.mono fun y hy p hp ↦ ((hy p hp).const_mul _).hasFDerivAt)
  have hcongr : ∫ y, fderiv ℝ (fun p ↦ w y * g p y) p₀ ∂μ =
      ∫ y, (w y) • fderiv ℝ (fun p ↦ g p y) p₀ ∂μ := integral_congr_ae (hdiff.mono fun y hy ↦
    ((hy p₀ (mem_ball_self hrp)).hasFDerivAt.const_mul _).fderiv.trans
      (by ext u; simp [smul_eq_mul]))
  rw [hcongr] at hd0
  have hInt_clm : Integrable (fun y ↦ (w y) • fderiv ℝ (fun p ↦ g p y) p₀) μ :=
    hb_int.mono' hMeas_d (hb.mono fun y hbd ↦ hbd p₀ (mem_ball_self hrp))
  exact ⟨(ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hInt_clm, hd0,
    by rw [hd0.fderiv, ContinuousLinearMap.integral_apply hInt_clm]; rfl⟩

private def errata213Pi (p : Phase3 2) : ℝ :=
  (1 / 2 : ℝ) *
    Real.exp (-(‖p.1 0‖ ^ 2 + ‖p.1 1‖ ^ 2 + ‖p.2 0 - p.1 0‖ ^ 2 + ‖p.2 1 - p.1 1‖ ^ 2))

private lemma errata213Pi_symm : IsSymmetricParticles errata213Pi := fun σ p ↦ by
  dsimp only [errata213Pi]
  have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    have h1 := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
    rcases hfin (σ 0) with h0 | h0 <;> rcases hfin (σ 1) with h1v | h1v
    · exact False.elim (h1 (h1v.trans h0.symm))
    · left; ext i; fin_cases i <;> simp [h0, h1v]
    · right; ext i; fin_cases i <;> simp [h0, h1v]
    · exact False.elim (h1 (h1v.trans h0.symm))
  rcases hσ with rfl | rfl
  · rfl
  · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    congr 2; ring

private lemma integrable_exp_neg_norm_sq_E : Integrable (fun a : Space3 ↦ Real.exp (-‖a‖ ^ 2)) := by
  simpa [neg_mul] using (integrable_exp_neg_mul_norm_sq (n := 3) zero_lt_one)

private lemma integrable_coord_exp_neg_norm_sq_E (α : Fin 3) :
    Integrable (fun a : Space3 ↦ a α * Real.exp (-‖a‖ ^ 2)) := by
  have hpow := integrable_norm_pow_mul_exp_neg_mul_sq (n := 3) 1 zero_lt_one
  simp only [one_mul, neg_mul, pow_one] at hpow
  refine hpow.mono' ((EuclideanSpace.proj (𝕜 := ℝ) α).continuous.aestronglyMeasurable.mul
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_norm.pow 2))).aestronglyMeasurable)
    (Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a α) (Real.exp_pos _).le

private lemma integral_coord_exp_neg_sq_eq_zero_E (α : Fin 3) :
    ∫ a : Space3, a α * Real.exp (-‖a‖ ^ 2) = 0 := by
  have hneg : ∫ a : Space3, (-a) α * Real.exp (-‖-a‖ ^ 2) =
      ∫ a : Space3, a α * Real.exp (-‖a‖ ^ 2) :=
    integral_neg_eq_self (fun a : Space3 ↦ a α * Real.exp (-‖a‖ ^ 2)) volume
  have hodd : (∫ a : Space3, (-a) α * Real.exp (-‖-a‖ ^ 2)) =
      -(∫ a : Space3, a α * Real.exp (-‖a‖ ^ 2)) := by
    rw [← integral_neg]; congr 1; ext a; simp [PiLp.neg_apply, norm_neg]
  linarith

private lemma integrable_sq_coord_exp_neg_two_norm_sq_E :
    Integrable (fun ξ : Space3 ↦ (ξ 0) ^ 2 * Real.exp (-(2 : ℝ) * ‖ξ‖ ^ 2)) := by
  have hpow := integrable_norm_pow_mul_exp_neg_mul_sq (n := 3) 2 (by norm_num : (0 : ℝ) < 2)
  refine hpow.mono' (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.pow
    2).aestronglyMeasurable.mul
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2))).aestronglyMeasurable))
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
  have hle : |ξ 0| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ 0
  have hsq : (ξ 0) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
  exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le

private lemma integral_exp_neg_norm_sq_pos : 0 < ∫ a : Space3, Real.exp (-‖a‖ ^ 2) := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun a ↦ (Real.exp_pos _).le) integrable_exp_neg_norm_sq_E]
  have hsupp : Function.support (fun a : Space3 ↦ Real.exp (-‖a‖ ^ 2)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun a ↦ (Real.exp_pos _).ne'
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

private lemma integral_sq_coord_exp_neg_two_norm_sq_pos :
    0 < ∫ ξ : Space3, (ξ 0) ^ 2 * Real.exp (-(2 : ℝ) * ‖ξ‖ ^ 2) := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun ξ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    integrable_sq_coord_exp_neg_two_norm_sq_E]
  have hsupp : Function.support (fun ξ : Space3 ↦ (ξ 0) ^ 2 * Real.exp (-(2 : ℝ) * ‖ξ‖ ^ 2)) =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) ⁻¹' {(0 : ℝ)}ᶜ := by
    ext ξ; simp [Real.exp_ne_zero]
  rw [hsupp]
  exact (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measure_pos
    volume ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩

private lemma piMarginal_le_refl_two (pi : Phase3 2 → ℝ) (p : Phase3 2) :
    piMarginal (le_refl 2) pi p = pi p := by
  rw [piMarginal_def]
  have heq : ∀ rest : Phase3 (2 - 2), joinPhase (le_refl 2) p rest = p := fun rest ↦ by
    dsimp only [joinPhase_def]
    exact Prod.ext (funext fun i ↦ by simp [i.isLt]) (funext fun i ↦ by simp [i.isLt])
  simp_rw [heq]
  rw [integral_const, smul_eq_mul]
  have hvol : (volume : Measure (Phase3 (2 - 2))).real Set.univ = 1 := by
    change (volume : Measure (Config3 0 × Config3 0)).real Set.univ = 1
    have hc : (volume : Measure (Config3 0)) Set.univ = 1 :=
      Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure Space3))
    rw [Measure.volume_eq_prod, measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod,
      hc, mul_one, ENNReal.toReal_one]
  rw [hvol, one_mul]

private lemma phi2_errata213_0 (u ξ v : Space3) :
    phi2 (le_refl 2) 1 1 errata213Pi 0 u ξ v =
      Real.exp (-‖ξ‖ ^ 2) * (Real.exp (-‖u‖ ^ 2) * Real.exp (-‖u + v - ξ‖ ^ 2)) := by
  have heq : (localToEulerian 1 0 u ![ξ] ![v]).1 0 = 0 ∧
      (localToEulerian 1 0 u ![ξ] ![v]).1 1 = ξ ∧
      (localToEulerian 1 0 u ![ξ] ![v]).2 0 = u ∧
      (localToEulerian 1 0 u ![ξ] ![v]).2 1 = u + v := by
    refine ⟨by simp, ?_, by simp, ?_⟩
    · rw [show (1 : Fin 2) = Fin.succ 0 from rfl, localToEulerian_fst_succ]; simp
    · rw [show (1 : Fin 2) = Fin.succ 0 from rfl, localToEulerian_snd_succ]; simp
  rw [phi2_def, phiMarginal_def, pMarginal_def, piMarginal_le_refl_two]
  simp only [Nat.sub_self, Nat.factorial_two, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one,
    one_pow, one_mul, div_one, errata213Pi, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2, norm_zero,
    sq (0 : ℝ), zero_mul, sub_zero, zero_add]
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
    ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma phi2_errata213_neg (u' ξ v : Space3) :
    phi2 (le_refl 2) 1 1 errata213Pi (-ξ) u' ξ v =
      Real.exp (-‖ξ‖ ^ 2) * (Real.exp (-‖u' + ξ‖ ^ 2) * Real.exp (-‖u' + v‖ ^ 2)) := by
  have heq : (localToEulerian 1 (-ξ) u' ![ξ] ![v]).1 0 = -ξ ∧
      (localToEulerian 1 (-ξ) u' ![ξ] ![v]).1 1 = 0 ∧
      (localToEulerian 1 (-ξ) u' ![ξ] ![v]).2 0 = u' ∧
      (localToEulerian 1 (-ξ) u' ![ξ] ![v]).2 1 = u' + v := by
    refine ⟨by simp, ?_, by simp, ?_⟩
    · rw [show (1 : Fin 2) = Fin.succ 0 from rfl, localToEulerian_fst_succ]; simp
    · rw [show (1 : Fin 2) = Fin.succ 0 from rfl, localToEulerian_snd_succ]; simp
  rw [phi2_def, phiMarginal_def, pMarginal_def, piMarginal_le_refl_two]
  simp only [Nat.sub_self, Nat.factorial_two, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one,
    one_pow, one_mul, div_one, errata213Pi, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2, norm_zero,
    norm_neg, sq (0 : ℝ), zero_mul, sub_zero, add_zero, sub_neg_eq_add]
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul,
    ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma integrable_prod_gauss_moment_ab (c₁ c₂ c₃ : ℝ) (ξ : Space3) :
    Integrable (fun ab : Space3 × Space3 ↦
      (c₁ * ab.1 0 + c₂ * ab.2 0 + c₃ * ξ 0) *
        (Real.exp (-‖ab.1‖ ^ 2) * Real.exp (-‖ab.2‖ ^ 2))) volume := by
  rw [Measure.volume_eq_prod]
  have hI0 := integrable_exp_neg_norm_sq_E
  have hIa := integrable_coord_exp_neg_norm_sq_E 0
  have h1 : Integrable (fun p : Space3 × Space3 ↦
      c₁ * (p.1 0 * Real.exp (-‖p.1‖ ^ 2)) * Real.exp (-‖p.2‖ ^ 2)) (volume.prod volume) :=
    ((hIa.const_mul c₁).mul_prod hI0).congr (Eventually.of_forall fun p ↦ by ring)
  have h2 : Integrable (fun p : Space3 × Space3 ↦
      Real.exp (-‖p.1‖ ^ 2) * (c₂ * (p.2 0 * Real.exp (-‖p.2‖ ^ 2)))) (volume.prod volume) :=
    (hI0.mul_prod (hIa.const_mul c₂)).congr (Eventually.of_forall fun p ↦ by ring)
  have h3 : Integrable (fun p : Space3 × Space3 ↦
      (c₃ * ξ 0) * (Real.exp (-‖p.1‖ ^ 2) * Real.exp (-‖p.2‖ ^ 2))) (volume.prod volume) :=
    (hI0.mul_prod hI0).const_mul _
  exact ((h1.fun_add h2).fun_add h3).congr (Eventually.of_forall fun p ↦ by ring)

private lemma prod_gauss_moment_ab (c₁ c₂ c₃ : ℝ) (ξ : Space3) :
    ∫ ab : Space3 × Space3,
      (c₁ * ab.1 0 + c₂ * ab.2 0 + c₃ * ξ 0) *
        (Real.exp (-‖ab.1‖ ^ 2) * Real.exp (-‖ab.2‖ ^ 2)) =
      c₃ * ξ 0 * (∫ a : Space3, Real.exp (-‖a‖ ^ 2)) ^ 2 := by
  rw [Measure.volume_eq_prod]
  have hI0 := integrable_exp_neg_norm_sq_E
  have hIa := integrable_coord_exp_neg_norm_sq_E 0
  let f1 : Space3 × Space3 → ℝ := fun p ↦
    c₁ * (p.1 0 * Real.exp (-‖p.1‖ ^ 2)) * Real.exp (-‖p.2‖ ^ 2)
  let f2 : Space3 × Space3 → ℝ := fun p ↦
    Real.exp (-‖p.1‖ ^ 2) * (c₂ * (p.2 0 * Real.exp (-‖p.2‖ ^ 2)))
  let f3 : Space3 × Space3 → ℝ := fun p ↦
    (c₃ * ξ 0) * (Real.exp (-‖p.1‖ ^ 2) * Real.exp (-‖p.2‖ ^ 2))
  have h1 : Integrable f1 (volume.prod volume) :=
    ((hIa.const_mul c₁).mul_prod hI0).congr (Eventually.of_forall fun p ↦ by ring)
  have h2 : Integrable f2 (volume.prod volume) :=
    (hI0.mul_prod (hIa.const_mul c₂)).congr (Eventually.of_forall fun p ↦ by ring)
  have h3 : Integrable f3 (volume.prod volume) := (hI0.mul_prod hI0).const_mul _
  have hcongr : (fun p : Space3 × Space3 ↦
      (c₁ * p.1 0 + c₂ * p.2 0 + c₃ * ξ 0) * (Real.exp (-‖p.1‖ ^ 2) * Real.exp (-‖p.2‖ ^ 2))) =
      fun p ↦ (f1 p + f2 p) + f3 p := by
    ext p; dsimp [f1, f2, f3]; ring
  rw [hcongr, integral_add (f := fun p ↦ f1 p + f2 p) (g := f3) (h1.add h2) h3,
    integral_add (f := f1) (g := f2) h1 h2]
  have hi1 : ∫ p : Space3 × Space3, f1 p ∂(volume.prod volume) = 0 := by
    rw [show f1 = fun p : Space3 × Space3 ↦
        (c₁ * (p.1 0 * Real.exp (-‖p.1‖ ^ 2))) * Real.exp (-‖p.2‖ ^ 2) from rfl,
      integral_prod_mul (f := fun x : Space3 ↦ c₁ * (x 0 * Real.exp (-‖x‖ ^ 2)))
        (g := fun y : Space3 ↦ Real.exp (-‖y‖ ^ 2)),
      integral_const_mul, integral_coord_exp_neg_sq_eq_zero_E 0]
    ring
  have hi2 : ∫ p : Space3 × Space3, f2 p ∂(volume.prod volume) = 0 := by
    rw [show f2 = fun p : Space3 × Space3 ↦
        Real.exp (-‖p.1‖ ^ 2) * (c₂ * (p.2 0 * Real.exp (-‖p.2‖ ^ 2))) from rfl,
      integral_prod_mul (f := fun x : Space3 ↦ Real.exp (-‖x‖ ^ 2))
        (g := fun y : Space3 ↦ c₂ * (y 0 * Real.exp (-‖y‖ ^ 2))),
      integral_const_mul, integral_coord_exp_neg_sq_eq_zero_E 0]
    ring
  have hi3 : ∫ p : Space3 × Space3, f3 p ∂(volume.prod volume) =
      c₃ * ξ 0 * (∫ a : Space3, Real.exp (-‖a‖ ^ 2)) ^ 2 := by
    rw [show f3 = fun p : Space3 × Space3 ↦
        (c₃ * ξ 0) * (Real.exp (-‖p.1‖ ^ 2) * Real.exp (-‖p.2‖ ^ 2)) from rfl,
      integral_const_mul, integral_prod_mul (f := fun x : Space3 ↦ Real.exp (-‖x‖ ^ 2))
        (g := fun y : Space3 ↦ Real.exp (-‖y‖ ^ 2)), sq]
  rw [hi1, hi2, hi3]; ring

/-- Concrete counterexamples for `(2.13)`, `(2.15)` line 669, and `(2.18)` with `u' = u - v₁`
or `u' = u + v₁` using the smooth symmetric 2-particle Gaussian density `errata213Pi` and
`Φ(r) = exp (-r²)`. -/
theorem errata_2_13_2_15_counterexample :
    ∃ (pi : Phase3 2 → ℝ) (Φ Φ' : ℝ → ℝ),
      IsSymmetricParticles pi ∧
      (∀ r, HasDerivAt Φ (Φ' r) r) ∧
      let e0 : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      let x₀ : Space3 := 0
      let u₀ : Space3 := 0
      let ξ₀ : Space3 := e0
      let v₀ : Space3 := e0
      ((u₀ 0 + (1 / 2 : ℝ) * v₀ 0) * phi2 (le_refl 2) 1 1 pi x₀ u₀ ξ₀ v₀ ≠
        (u₀ 0 + (1 / 2 : ℝ) * (-v₀ 0)) * phi2 (le_refl 2) 1 1 pi (x₀ + ξ₀) u₀ (-ξ₀) (-v₀)) ∧
      (phi2 (le_refl 2) 1 1 pi x₀ u₀ (-ξ₀) (-v₀) ≠
        phi2 (le_refl 2) 1 1 pi (x₀ - ξ₀) (u₀ + v₀) ξ₀ v₀) ∧
      (let rhsOf (u' : Space3 → Space3 → Space3) : ℝ :=
        (1 / 2 : ℝ) * ∫ ξ : Space3, ∫ uv : Space3 × Space3,
          Φ' ‖ξ‖ * (ξ 0 / ‖ξ‖) * (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
            (phi2 (le_refl 2) 1 1 pi x₀ uv.1 ξ uv.2 -
              phi2 (le_refl 2) 1 1 pi (x₀ - ξ) (u' uv.1 uv.2) ξ uv.2)
      rhsOf (fun u _ ↦ u) < 0 ∧
        rhsOf (fun u v ↦ u - v) = 0 ∧
        rhsOf (fun u v ↦ u - v) ≠ rhsOf (fun u _ ↦ u) ∧
        rhsOf (fun u v ↦ u + v) ≠ rhsOf (fun u _ ↦ u)) := by
  let Φ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2)
  let Φ' : ℝ → ℝ := fun r ↦ -2 * r * Real.exp (-r ^ 2)
  refine ⟨errata213Pi, Φ, Φ', errata213Pi_symm, fun r ↦ ?_, ?_⟩
  · have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).fun_neg
    simpa [Φ, Φ', mul_comm, mul_assoc, mul_left_comm] using hd.exp
  · dsimp only
    let e0 : Space3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let I₀ : ℝ := ∫ a : Space3, Real.exp (-‖a‖ ^ 2)
    let J₀ : ℝ := ∫ ξ : Space3, (ξ 0) ^ 2 * Real.exp (-(2 : ℝ) * ‖ξ‖ ^ 2)
    have hI0 : 0 < I₀ := integral_exp_neg_norm_sq_pos
    have hJ0 : 0 < J₀ := integral_sq_coord_exp_neg_two_norm_sq_pos
    refine ⟨?_, ?_, ?_⟩
    · have hp1 : 0 < phi2 (le_refl 2) 1 1 errata213Pi 0 0 e0 e0 := by
        rw [phi2_errata213_0]; positivity
      have hp2 : 0 < phi2 (le_refl 2) 1 1 errata213Pi (0 + e0) 0 (-e0) (-e0) := by
        rw [zero_add, phi2_def, phiMarginal_def, pMarginal_def, piMarginal_le_refl_two]
        simp only [Nat.sub_self, Nat.factorial_two, Nat.factorial_zero, Nat.cast_ofNat,
          Nat.cast_one, one_pow, one_mul, div_one, errata213Pi]
        positivity
      have he0_0 : e0 0 = 1 := by simp [e0]
      simp only [PiLp.zero_apply, zero_add, mul_neg]
      intro h; dsimp only [e0] at hp1 hp2; rw [zero_add] at hp2; rw [he0_0] at h; linarith
    · rw [phi2_exchange_symmetry_neg (le_refl 2) 1 1 errata213Pi_symm 0 0 e0 e0, one_smul,
        zero_sub, phi2_errata213_neg, phi2_errata213_neg]
      simp only [zero_add, neg_add_cancel, norm_zero, sq (0 : ℝ), zero_mul, neg_zero,
        Real.exp_zero, mul_one]
      intro h; dsimp only [e0] at h
      have hne : (1 : ℝ) ≠
          Real.exp (-‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
            EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2) *
          Real.exp (-‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
            EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2) := by
        have he : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
        have he2 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 2 := by
          rw [← two_smul ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)), norm_smul,
            Real.norm_of_nonneg (by norm_num), he, mul_one]
        rw [he2, ← Real.exp_add]; norm_num
        exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne.symm
      exact hne (mul_left_cancel₀ (Real.exp_pos (-1)).ne' (by
        have he : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
        rw [mul_one]; simpa [he] using h))
    · have hΦ'_ae : ∀ ξ : Space3, ξ ≠ 0 →
          Φ' ‖ξ‖ * (ξ 0 / ‖ξ‖) = -2 * ξ 0 * Real.exp (-‖ξ‖ ^ 2) := fun ξ hξ ↦ by
        dsimp only [Φ']; have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ; field_simp [hn]
      have hcalc_eval : ∀ (u' : Space3 → Space3 → Space3) (c_diff : ℝ),
          (∀ ξ : Space3,
            Integrable (fun uv : Space3 × Space3 ↦ (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
              phi2 (le_refl 2) 1 1 errata213Pi (-ξ) (u' uv.1 uv.2) ξ uv.2) ∧
            ∫ uv : Space3 × Space3, (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
              phi2 (le_refl 2) 1 1 errata213Pi (-ξ) (u' uv.1 uv.2) ξ uv.2 =
              ((1 / 2 : ℝ) - c_diff) * ξ 0 * (I₀ ^ 2 * Real.exp (-‖ξ‖ ^ 2))) →
          (1 / 2 : ℝ) * ∫ ξ : Space3, ∫ uv : Space3 × Space3,
            Φ' ‖ξ‖ * (ξ 0 / ‖ξ‖) * (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
              (phi2 (le_refl 2) 1 1 errata213Pi 0 uv.1 ξ uv.2 -
                phi2 (le_refl 2) 1 1 errata213Pi (-ξ) (u' uv.1 uv.2) ξ uv.2) =
            -c_diff * I₀ ^ 2 * J₀ := fun u' c_diff hu' ↦ by
        have hint0_fn : ∀ ξ : Space3,
            Integrable (fun uv : Space3 × Space3 ↦ (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
              phi2 (le_refl 2) 1 1 errata213Pi 0 uv.1 ξ uv.2) ∧
            ∫ uv : Space3 × Space3, (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
              phi2 (le_refl 2) 1 1 errata213Pi 0 uv.1 ξ uv.2 =
              (1 / 2 : ℝ) * ξ 0 * (I₀ ^ 2 * Real.exp (-‖ξ‖ ^ 2)) := fun ξ ↦ by
          let T := ((pairShearLeft 0).trans (pairShearRight 1)).trans (pairShiftRight (-ξ))
          have hmp : MeasurePreserving T volume volume :=
            (mp_pairShiftRight (-ξ)).comp ((mp_pairShearRight 1).comp (mp_pairShearLeft 0))
          have hcongr : (fun uv : Space3 × Space3 ↦ (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
              phi2 (le_refl 2) 1 1 errata213Pi 0 uv.1 ξ uv.2) =
              fun uv ↦ Real.exp (-‖ξ‖ ^ 2) *
                (((1 / 2 : ℝ) * (T uv).1 0 + (1 / 2 : ℝ) * (T uv).2 0 + (1 / 2 : ℝ) * ξ 0) *
                  (Real.exp (-‖(T uv).1‖ ^ 2) * Real.exp (-‖(T uv).2‖ ^ 2))) := by
            ext uv; rw [phi2_errata213_0]
            have hn1 : (T uv).1 = uv.1 := by
              ext α; dsimp [T, pairShearLeft, pairShearRight, pairShiftRight]; simp
            have hn2 : (T uv).2 = uv.1 + uv.2 - ξ := by
              ext α; dsimp [T, pairShearLeft, pairShearRight, pairShiftRight]
              simp [PiLp.add_apply]; ring
            have h0 : (1 / 2 : ℝ) * (T uv).1 0 + (1 / 2 : ℝ) * (T uv).2 0 + (1 / 2 : ℝ) * ξ 0 =
                uv.1 0 + (1 / 2 : ℝ) * uv.2 0 := by
              rw [hn1, hn2]; simp [PiLp.add_apply, PiLp.sub_apply]; ring
            rw [h0, hn1, hn2]; ring
          have hint_ab := (integrable_prod_gauss_moment_ab (1 / 2) (1 / 2) (1 / 2) ξ).const_mul
            (Real.exp (-‖ξ‖ ^ 2))
          refine ⟨by rw [hcongr]; exact (hmp.integrable_comp_emb T.measurableEmbedding).mpr hint_ab,
            ?_⟩
          rw [hcongr, integral_const_mul, hmp.integral_comp' (fun ab : Space3 × Space3 ↦
            ((1 / 2 : ℝ) * ab.1 0 + (1 / 2 : ℝ) * ab.2 0 + (1 / 2 : ℝ) * ξ 0) *
              (Real.exp (-‖ab.1‖ ^ 2) * Real.exp (-‖ab.2‖ ^ 2))),
            prod_gauss_moment_ab (1 / 2) (1 / 2) (1 / 2) ξ]; dsimp [I₀]; ring
        have houter : ∀ ξ : Space3,
            ∫ uv : Space3 × Space3,
              Φ' ‖ξ‖ * (ξ 0 / ‖ξ‖) * (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
                (phi2 (le_refl 2) 1 1 errata213Pi 0 uv.1 ξ uv.2 -
                  phi2 (le_refl 2) 1 1 errata213Pi (-ξ) (u' uv.1 uv.2) ξ uv.2) =
              Φ' ‖ξ‖ * (ξ 0 / ‖ξ‖) *
                ((c_diff * ξ 0) * (I₀ ^ 2 * Real.exp (-‖ξ‖ ^ 2))) := fun ξ ↦ by
          have hsub : (fun uv : Space3 × Space3 ↦
              Φ' ‖ξ‖ * (ξ 0 / ‖ξ‖) * (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
                (phi2 (le_refl 2) 1 1 errata213Pi 0 uv.1 ξ uv.2 -
                  phi2 (le_refl 2) 1 1 errata213Pi (-ξ) (u' uv.1 uv.2) ξ uv.2)) =
              fun uv ↦ (Φ' ‖ξ‖ * (ξ 0 / ‖ξ‖)) *
                ((uv.1 0 + (1 / 2 : ℝ) * uv.2 0) * phi2 (le_refl 2) 1 1 errata213Pi 0 uv.1 ξ uv.2 -
                  (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
                    phi2 (le_refl 2) 1 1 errata213Pi (-ξ) (u' uv.1 uv.2) ξ uv.2) := by
            ext uv; ring
          rw [hsub, integral_const_mul, integral_sub (hint0_fn ξ).1 (hu' ξ).1,
            (hint0_fn ξ).2, (hu' ξ).2]
          ring
        simp_rw [houter]
        have hae : (fun ξ : Space3 ↦ Φ' ‖ξ‖ * (ξ 0 / ‖ξ‖) *
              ((c_diff * ξ 0) * (I₀ ^ 2 * Real.exp (-‖ξ‖ ^ 2)))) =ᵐ[volume]
            fun ξ : Space3 ↦ (-2 * c_diff * I₀ ^ 2) *
              ((ξ 0) ^ 2 * Real.exp (-(2 : ℝ) * ‖ξ‖ ^ 2)) := by
          filter_upwards [show ∀ᵐ ξ : Space3 ∂volume, ξ ≠ 0 from by rw [ae_iff]; simp] with ξ hξ
          rw [hΦ'_ae ξ hξ]
          have hexp : Real.exp (-‖ξ‖ ^ 2) * Real.exp (-‖ξ‖ ^ 2) =
              Real.exp (-(2 : ℝ) * ‖ξ‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (-2 * ξ 0 * Real.exp (-‖ξ‖ ^ 2)) * (c_diff * ξ 0 * (I₀ ^ 2 * Real.exp (-‖ξ‖ ^ 2)))
              = (-2 * c_diff * I₀ ^ 2) *
                  ((ξ 0) ^ 2 * (Real.exp (-‖ξ‖ ^ 2) * Real.exp (-‖ξ‖ ^ 2))) := by ring
            _ = (-2 * c_diff * I₀ ^ 2) * ((ξ 0) ^ 2 * Real.exp (-(2 : ℝ) * ‖ξ‖ ^ 2)) := by
              rw [hexp]
        rw [integral_congr_ae hae, integral_const_mul]; dsimp [J₀]; ring
      have hu_eq := hcalc_eval (fun u _ ↦ u) 1 fun ξ ↦ by
        let T := ((pairShearLeft 0).trans (pairShearRight 1)).trans (pairShiftLeft ξ)
        have hmp : MeasurePreserving T volume volume :=
          (mp_pairShiftLeft ξ).comp ((mp_pairShearRight 1).comp (mp_pairShearLeft 0))
        have hcongr : (fun uv : Space3 × Space3 ↦ (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
            phi2 (le_refl 2) 1 1 errata213Pi (-ξ) uv.1 ξ uv.2) =
            fun uv ↦ Real.exp (-‖ξ‖ ^ 2) *
              (((1 / 2 : ℝ) * (T uv).1 0 + (1 / 2 : ℝ) * (T uv).2 0 + -(1 / 2 : ℝ) * ξ 0) *
                (Real.exp (-‖(T uv).1‖ ^ 2) * Real.exp (-‖(T uv).2‖ ^ 2))) := by
          ext uv; rw [phi2_errata213_neg]
          have hn1 : (T uv).1 = uv.1 + ξ := by
            ext α; dsimp [T, pairShearLeft, pairShearRight, pairShiftLeft]
            simp [PiLp.add_apply]
          have hn2 : (T uv).2 = uv.1 + uv.2 := by
            ext α; dsimp [T, pairShearLeft, pairShearRight, pairShiftLeft]
            simp [PiLp.add_apply]; ring
          have h0 : (1 / 2 : ℝ) * (T uv).1 0 + (1 / 2 : ℝ) * (T uv).2 0 + -(1 / 2 : ℝ) * ξ 0 =
              uv.1 0 + (1 / 2 : ℝ) * uv.2 0 := by
            rw [hn1, hn2]; simp [PiLp.add_apply]; ring
          rw [h0, hn1, hn2]; ring
        have hi :=
          (integrable_prod_gauss_moment_ab (1 / 2) (1 / 2) (-(1 / 2)) ξ).const_mul
            (Real.exp (-‖ξ‖ ^ 2))
        refine ⟨by rw [hcongr]; exact (hmp.integrable_comp_emb T.measurableEmbedding).mpr hi, ?_⟩
        rw [hcongr, integral_const_mul, hmp.integral_comp' (fun ab : Space3 × Space3 ↦
          ((1 / 2 : ℝ) * ab.1 0 + (1 / 2 : ℝ) * ab.2 0 + -(1 / 2 : ℝ) * ξ 0) *
            (Real.exp (-‖ab.1‖ ^ 2) * Real.exp (-‖ab.2‖ ^ 2))),
          prod_gauss_moment_ab (1 / 2) (1 / 2) (-(1 / 2)) ξ]; dsimp [I₀]; ring
      have hsub_eq := hcalc_eval (fun u v ↦ u - v) 0 fun ξ ↦ by
        let T := ((pairNegRight.trans (pairShearLeft 0)).trans (pairShearRight 1)).trans
          (pairShiftRight ξ)
        have hmp : MeasurePreserving T volume volume :=
          (mp_pairShiftRight ξ).comp ((mp_pairShearRight 1).comp
            ((mp_pairShearLeft 0).comp mp_pairNegRight))
        have hcongr : (fun uv : Space3 × Space3 ↦ (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
            phi2 (le_refl 2) 1 1 errata213Pi (-ξ) (uv.1 - uv.2) ξ uv.2) =
            fun uv ↦ Real.exp (-‖ξ‖ ^ 2) *
              (((3 / 2 : ℝ) * (T uv).1 0 + (-(1 / 2 : ℝ)) * (T uv).2 0 + (1 / 2 : ℝ) * ξ 0) *
                (Real.exp (-‖(T uv).1‖ ^ 2) * Real.exp (-‖(T uv).2‖ ^ 2))) := by
          ext uv; rw [phi2_errata213_neg, sub_add_cancel]
          have hneg : pairNegRight uv = (uv.1, -uv.2) := rfl
          have hn1 : (T uv).1 = uv.1 := by
            ext α; simp [T, hneg, pairShearLeft, pairShearRight, pairShiftRight]
          have hn2 : (T uv).2 = uv.1 - uv.2 + ξ := by
            ext α; simp [T, hneg, pairShearLeft, pairShearRight, pairShiftRight]; ring
          have h0 : (3 / 2 : ℝ) * (T uv).1 0 + (-(1 / 2 : ℝ)) * (T uv).2 0 + (1 / 2 : ℝ) * ξ 0 =
              uv.1 0 + (1 / 2 : ℝ) * uv.2 0 := by
            rw [hn1, hn2]; simp [PiLp.add_apply]; ring
          rw [h0, hn1, hn2]; ring
        have hi :=
          (integrable_prod_gauss_moment_ab (3 / 2) (-(1 / 2)) (1 / 2) ξ).const_mul
            (Real.exp (-‖ξ‖ ^ 2))
        refine ⟨by rw [hcongr]; exact (hmp.integrable_comp_emb T.measurableEmbedding).mpr hi, ?_⟩
        rw [hcongr, integral_const_mul, hmp.integral_comp' (fun ab : Space3 × Space3 ↦
          ((3 / 2 : ℝ) * ab.1 0 + (-(1 / 2 : ℝ)) * ab.2 0 + (1 / 2 : ℝ) * ξ 0) *
            (Real.exp (-‖ab.1‖ ^ 2) * Real.exp (-‖ab.2‖ ^ 2))),
          prod_gauss_moment_ab (3 / 2) (-(1 / 2)) (1 / 2) ξ]; dsimp [I₀]; ring
      have hadd_eq := hcalc_eval (fun u v ↦ u + v) 2 fun ξ ↦ by
        let T := (((pairShearLeft 1).trans (pairShearRight 1)).trans (pairShiftLeft ξ))
        have hmp : MeasurePreserving T volume volume :=
          (mp_pairShiftLeft ξ).comp ((mp_pairShearRight 1).comp (mp_pairShearLeft 1))
        have hcongr : (fun uv : Space3 × Space3 ↦ (uv.1 0 + (1 / 2 : ℝ) * uv.2 0) *
            phi2 (le_refl 2) 1 1 errata213Pi (-ξ) (uv.1 + uv.2) ξ uv.2) =
            fun uv ↦ Real.exp (-‖ξ‖ ^ 2) *
              (((3 / 2 : ℝ) * (T uv).1 0 + (-(1 / 2 : ℝ)) * (T uv).2 0 + -(3 / 2 : ℝ) * ξ 0) *
                (Real.exp (-‖(T uv).1‖ ^ 2) * Real.exp (-‖(T uv).2‖ ^ 2))) := by
          ext uv; rw [phi2_errata213_neg]
          have hn1 : (T uv).1 = uv.1 + uv.2 + ξ := by
            ext α; dsimp [T, pairShearLeft, pairShearRight, pairShiftLeft]
            simp [PiLp.add_apply]
          have hn2 : (T uv).2 = uv.1 + uv.2 + uv.2 := by
            ext α; dsimp [T, pairShearLeft, pairShearRight, pairShiftLeft]
            simp [PiLp.add_apply]; ring
          have h0 : (3 / 2 : ℝ) * (T uv).1 0 + (-(1 / 2 : ℝ)) * (T uv).2 0 + -(3 / 2 : ℝ) * ξ 0 =
              uv.1 0 + (1 / 2 : ℝ) * uv.2 0 := by
            rw [hn1, hn2]; simp [PiLp.add_apply]; ring
          rw [h0, hn1, hn2]; ring
        have hi :=
          (integrable_prod_gauss_moment_ab (3 / 2) (-(1 / 2)) (-(3 / 2)) ξ).const_mul
            (Real.exp (-‖ξ‖ ^ 2))
        refine ⟨by rw [hcongr]; exact (hmp.integrable_comp_emb T.measurableEmbedding).mpr hi, ?_⟩
        rw [hcongr, integral_const_mul, hmp.integral_comp' (fun ab : Space3 × Space3 ↦
          ((3 / 2 : ℝ) * ab.1 0 + (-(1 / 2 : ℝ)) * ab.2 0 + -(3 / 2 : ℝ) * ξ 0) *
            (Real.exp (-‖ab.1‖ ^ 2) * Real.exp (-‖ab.2‖ ^ 2))),
          prod_gauss_moment_ab (3 / 2) (-(1 / 2)) (-(3 / 2)) ξ]; dsimp [I₀]; ring
      simp only [zero_sub]
      rw [hu_eq, hsub_eq, hadd_eq]
      have hpos : 0 < I₀ ^ 2 * J₀ := mul_pos (sq_pos_of_pos hI0) hJ0
      refine ⟨by nlinarith, by ring, by nlinarith, by nlinarith⟩

/-! ### 2. Two-Particle Local BBGKY Hierarchy `(2.16)` -/

private def singletonVecCLM : Space3 →L[ℝ] (Fin 1 → Space3) :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ Space3

private lemma singletonVecCLM_apply (η : Space3) : singletonVecCLM η = ![η] :=
  funext fun i ↦ by fin_cases i; rfl

private lemma fderiv_singleton_eq {g : (Fin 1 → Space3) → ℝ} {η : Space3}
    (hg : DifferentiableAt ℝ g ![η]) (α : Fin 3) :
    fderiv ℝ (fun η' ↦ g ![η']) η (EuclideanSpace.single α (1 : ℝ)) =
      fderiv ℝ g ![η] (Pi.single (0 : Fin 1) (EuclideanSpace.single α (1 : ℝ))) := by
  rw [← singletonVecCLM_apply] at hg
  have hcomp : HasFDerivAt (fun η' ↦ g (singletonVecCLM η'))
      ((fderiv ℝ g (singletonVecCLM η)).comp singletonVecCLM) η :=
    hg.hasFDerivAt.comp η singletonVecCLM.hasFDerivAt
  have hfun : (fun η' ↦ g (singletonVecCLM η')) = fun η' ↦ g ![η'] := by
    ext η'; rw [singletonVecCLM_apply]
  rw [hfun] at hcomp
  rw [hcomp.fderiv]; simp only [ContinuousLinearMap.comp_apply, singletonVecCLM_apply]
  congr 1; ext i; fin_cases i; simp

/-- Two-particle (`l = 2`, i.e., `m = 1`) local BBGKY hierarchy `(2.16)` with repaired `ε⁻¹`
scaling and `v₁^α ∂_{ξ₁^α} φ_{N2}` transport. -/
theorem bbgky_phi2_local_hierarchy {N : ℕ} (hl : 2 < N) {I : Set ℝ} {D K ε mN : ℝ}
    {Φ' : ℝ → ℝ} (hmN : mN = D * ε ^ 3) (hD : D ≠ 0) (hε : 0 < ε)
    {pi : ℝ → Phase3 N → ℝ} (hpi : IsLiouvilleEquationSolution I K ε Φ' pi)
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (hsym : IsSymmetricParticles (pi t))
    (x u ξ₁ v₁ : Space3)
    (hInt_pi : Integrable (fun rest : Phase3 (N - 2) ↦
      pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u ![ξ₁] ![v₁]) rest)) volume)
    (hMeas_d : AEStronglyMeasurable (fun rest : Phase3 (N - 2) ↦
      fderiv ℝ (fun tp : ℝ × Phase3 2 ↦
        pi tp.1 (joinPhase (le_of_lt hl) tp.2 rest))
        (t, localToEulerian ε x u ![ξ₁] ![v₁])) volume)
    {bound : Phase3 (N - 2) → ℝ} (hb_int : Integrable bound volume)
    (hb : ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, localToEulerian ε x u ![ξ₁] ![v₁]) r,
      ‖fderiv ℝ (fun tp' : ℝ × Phase3 2 ↦
        pi tp'.1 (joinPhase (le_of_lt hl) tp'.2 rest)) tp‖ ≤ bound rest)
    (hInt_tail_x : ∀ k : Fin (N - 2), Integrable (fun rest : Phase3 (N - 2) ↦
      fderiv ℝ (fun r' ↦ pi t (joinPhase (le_of_lt hl)
        (localToEulerian ε x u ![ξ₁] ![v₁]) (r', rest.2))) rest.1 (Pi.single k (rest.2 k)))
      volume)
    (hInt_tail_u : ∀ k : Fin (N - 2), Integrable (fun rest : Phase3 (N - 2) ↦
      fderiv ℝ (fun w ↦ pi t (joinPhase (le_of_lt hl)
        (localToEulerian ε x u ![ξ₁] ![v₁]) (rest.1, w)))
        rest.2 (Pi.single k (pairForce K ε Φ'
          (joinPhase (le_of_lt hl) (localToEulerian ε x u ![ξ₁] ![v₁]) rest).1
          ⟨2 + k.1, by omega⟩))) volume)
    (hInt_cross : ∀ (j : Fin 2) (α : Fin 3), Integrable (fun rest : Phase3 (N - 2) ↦
      (K / ε) * (Φ' (‖(localToEulerian ε x u ![ξ₁] ![v₁]).1 j - rest.1 ⟨0, by omega⟩‖ / ε) /
          ‖(localToEulerian ε x u ![ξ₁] ![v₁]).1 j - rest.1 ⟨0, by omega⟩‖) *
        (rest.1 ⟨0, by omega⟩ α - (localToEulerian ε x u ![ξ₁] ![v₁]).1 j α) *
        fderiv ℝ (fun vel ↦ pi t (joinPhase (le_of_lt hl)
          ((localToEulerian ε x u ![ξ₁] ![v₁]).1, vel) rest))
          (localToEulerian ε x u ![ξ₁] ![v₁]).2 (Pi.single j (EuclideanSpace.single α (1 : ℝ))))
      volume)
    (hdiff_succ : ∀ ηw : Space3 × Space3, DifferentiableAt ℝ (piMarginal hl (pi t))
      (localToEulerian ε x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)))
    (hInt_succ_w : ∀ α : Fin 3, Integrable (fun ηw : Space3 × Space3 ↦
      Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) volume)
    (hInt_succ_dw : ∀ α : Fin 3, Integrable (fun ηw : Space3 × Space3 ↦
      Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1)
          (Fin.snoc ![v₁] w')) ηw.2 (EuclideanSpace.single α (1 : ℝ))) volume)
    (hInt_rhs : Integrable (fun ηw : Space3 × Space3 ↦
      ∑ α : Fin 3, (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
          fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
            (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) u (EuclideanSpace.single α (1 : ℝ)) +
        (Φ' ‖ηw.1 - ξ₁‖ * ((ηw.1 α - ξ₁ α) / ‖ηw.1 - ξ₁‖) -
            Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
          fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x u
            (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![w'] ηw.2)) v₁ (EuclideanSpace.single α (1 : ℝ))))
      volume)
    (hdiff_xi : DifferentiableAt ℝ
      (fun ξ' : Fin 1 → Space3 ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ξ' ![v₁]) ![ξ₁])
    (hdiff_v : DifferentiableAt ℝ
      (fun v' : Fin 1 → Space3 ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ![ξ₁] v') ![v₁])
    (hdiff_v3 : ∀ ηw : Space3 × Space3, DifferentiableAt ℝ (fun v' : Fin 1 → Space3 ↦
      phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc v' ηw.2)) ![v₁]) :
    ε * (deriv (fun τ ↦ phi2 (le_of_lt hl) mN ε (pi τ) x u ξ₁ v₁) t +
        ∑ α : Fin 3, u α *
          fderiv ℝ (fun x' ↦ phi2 (le_of_lt hl) mN ε (pi t) x' u ξ₁ v₁) x
            (EuclideanSpace.single α (1 : ℝ))) +
      ∑ α : Fin 3,
        (K * Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖) *
            fderiv ℝ (fun u' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u' ξ₁ v₁) u
              (EuclideanSpace.single α (1 : ℝ)) +
          v₁ α *
            fderiv ℝ (fun ξ' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ' v₁) ξ₁
              (EuclideanSpace.single α (1 : ℝ)) -
          2 * K * Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖) *
            fderiv ℝ (fun v' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v') v₁
              (EuclideanSpace.single α (1 : ℝ))) =
      -(K / D) * ∫ ηw : Space3 × Space3,
        ∑ α : Fin 3, (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
            fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
              (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) u (EuclideanSpace.single α (1 : ℝ)) +
          (Φ' ‖ηw.1 - ξ₁‖ * ((ηw.1 α - ξ₁ α) / ‖ηw.1 - ξ₁‖) -
              Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
            fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x u
              (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![w'] ηw.2)) v₁
              (EuclideanSpace.single α (1 : ℝ))) := by
  have hInt_rhs' : Integrable (fun ηw : Space3 × Space3 ↦
      ∑ α : Fin 3, (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
          fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
            (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) u (EuclideanSpace.single α (1 : ℝ)) +
        ∑ i : Fin 1, (Φ' ‖ηw.1 - (![ξ₁] : Fin 1 → Space3) i‖ *
              ((ηw.1 α - (![ξ₁] : Fin 1 → Space3) i α) /
                ‖ηw.1 - (![ξ₁] : Fin 1 → Space3) i‖) -
            Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
          fderiv ℝ (fun v' ↦ phiMarginal hl mN ε (pi t) x u
            (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc v' ηw.2)) ![v₁]
            (Pi.single i (EuclideanSpace.single α (1 : ℝ))))) volume := by
    refine hInt_rhs.congr (Eventually.of_forall fun ηw ↦ Finset.sum_congr rfl fun α _ ↦ ?_)
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero]
    rw [fderiv_singleton_eq (hdiff_v3 ηw) α]
  have hraw := bbgky_phi_local_hierarchy (m := 1) hl hmN hD hε hpi hr hI hsym x u ![ξ₁] ![v₁]
    hInt_pi hMeas_d hb_int hb hInt_tail_x hInt_tail_u hInt_cross hdiff_succ hInt_succ_w
    hInt_succ_dw hInt_rhs'
  have hB0 (α : Fin 3) : B_l0 K Φ' ![ξ₁] α = K * Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖) := by
    simp [B_l0_def, mul_assoc]
  have hBi (α : Fin 3) : B_li K Φ' ![ξ₁] 0 α - B_l0 K Φ' ![ξ₁] α =
      -2 * K * Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖) := by
    rw [B_li_def, B_l0_def]; simp only [Fin.isValue, Matrix.cons_val_zero,
      Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton, Finset.sum_empty, add_zero,
      Finset.sum_singleton]
    ring
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero] at hraw
  have hderiv_xi : ∀ α : Fin 3,
      fderiv ℝ (fun ξ' ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ξ' ![v₁]) ![ξ₁]
          (Pi.single 0 (EuclideanSpace.single α (1 : ℝ))) =
        fderiv ℝ (fun ξ' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ' v₁) ξ₁
          (EuclideanSpace.single α (1 : ℝ)) := fun α ↦ by
    simpa [phi2_def] using (fderiv_singleton_eq hdiff_xi α).symm
  have hderiv_v : ∀ α : Fin 3,
      fderiv ℝ (fun v' ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ![ξ₁] v') ![v₁]
          (Pi.single 0 (EuclideanSpace.single α (1 : ℝ))) =
        fderiv ℝ (fun v' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v') v₁
          (EuclideanSpace.single α (1 : ℝ)) := fun α ↦ by
    simpa [phi2_def] using (fderiv_singleton_eq hdiff_v α).symm
  have hlhs_eq :
      ε * (deriv (fun τ ↦ phi2 (le_of_lt hl) mN ε (pi τ) x u ξ₁ v₁) t +
          ∑ α : Fin 3, u α *
            fderiv ℝ (fun x' ↦ phi2 (le_of_lt hl) mN ε (pi t) x' u ξ₁ v₁) x
              (EuclideanSpace.single α (1 : ℝ))) +
        ∑ α : Fin 3, (K * Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖) *
            fderiv ℝ (fun u' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u' ξ₁ v₁) u
              (EuclideanSpace.single α (1 : ℝ)) +
          v₁ α * fderiv ℝ (fun ξ' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ' v₁) ξ₁
            (EuclideanSpace.single α (1 : ℝ)) -
          2 * K * Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖) *
            fderiv ℝ (fun v' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v') v₁
              (EuclideanSpace.single α (1 : ℝ))) =
      ε * (deriv (fun τ ↦ phiMarginal (le_of_lt hl) mN ε (pi τ) x u ![ξ₁] ![v₁]) t +
          ∑ α : Fin 3, u α *
            fderiv ℝ (fun x' ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x' u ![ξ₁] ![v₁]) x
              (EuclideanSpace.single α (1 : ℝ))) +
        (∑ α : Fin 3, B_l0 K Φ' ![ξ₁] α *
          fderiv ℝ (fun u' ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u' ![ξ₁] ![v₁]) u
            (EuclideanSpace.single α (1 : ℝ))) +
        ∑ α : Fin 3, (v₁ α *
            fderiv ℝ (fun ξ' ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ξ' ![v₁]) ![ξ₁]
              (Pi.single 0 (EuclideanSpace.single α (1 : ℝ))) +
          (B_li K Φ' ![ξ₁] 0 α - B_l0 K Φ' ![ξ₁] α) *
            fderiv ℝ (fun v' ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ![ξ₁] v') ![v₁]
              (Pi.single 0 (EuclideanSpace.single α (1 : ℝ)))) := by
    simp_rw [← phi2_def, hBi, hB0, hderiv_xi, hderiv_v]
    rw [add_assoc, ← Finset.sum_add_distrib]; congr 1; apply Finset.sum_congr rfl; intro α _; ring
  rw [hlhs_eq, hraw]; congr 1; apply integral_congr_ae; refine Eventually.of_forall fun ηw ↦ ?_
  apply Finset.sum_congr rfl; intro α _
  simp only [Fin.isValue]
  rw [fderiv_singleton_eq (hdiff_v3 ηw) α]

/-! ### 3. Macroscopic Potential-Energy Balance `(2.17)` and Total-Energy Balance `(2.18)` -/

private lemma integral_space3_triple_eq (f : Space3 × (Space3 × Space3) → ℝ)
    (hf : Integrable f volume) :
    ∫ uξv : Space3 × (Space3 × Space3), f uξv =
      ∫ u : Space3, ∫ ξv : Space3 × Space3, f (u, ξv) := by
  have hv : (volume : Measure (Space3 × (Space3 × Space3))) = volume.prod volume :=
    Measure.volume_eq_prod _ _
  have hf_p : Integrable f (volume.prod volume) := by rwa [← hv]
  conv_lhs => rw [hv]
  exact integral_prod f hf_p

private lemma integral_space3_pair_symm_eq (f : Space3 × Space3 → ℝ)
    (hf : Integrable f volume) :
    ∫ ξv : Space3 × Space3, f ξv = ∫ v : Space3, ∫ ξ : Space3, f (ξ, v) := by
  have hv : (volume : Measure (Space3 × Space3)) = volume.prod volume :=
    Measure.volume_eq_prod _ _
  have hf_p : Integrable f (volume.prod volume) := by rwa [← hv]
  conv_lhs => rw [hv]
  exact integral_prod_symm f hf_p

private lemma integral_uv_swap_eq_zero {f : Space3 → Space3 → Space3 → ℝ}
    (hf : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ f uξv.1 uξv.2.1 uξv.2.2) volume)
    (h_inner : ∀ ξ v : Space3, ∫ u : Space3, f u ξ v = 0) :
    ∫ u : Space3, ∫ ξv : Space3 × Space3, f u ξv.1 ξv.2 = 0 := by
  have hv : (volume : Measure (Space3 × (Space3 × Space3))) = volume.prod volume :=
    Measure.volume_eq_prod _ _
  have hf_p : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ f uξv.1 uξv.2.1 uξv.2.2)
      (volume.prod volume) := by rwa [← hv]
  rw [← integral_space3_triple_eq _ hf]
  conv_lhs => rw [hv]
  rw [integral_prod_symm _ hf_p]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun ξv ↦ h_inner ξv.1 ξv.2)

private lemma integral_v_swap_eq_zero {f : Space3 → Space3 → Space3 → ℝ}
    (hf : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ f uξv.1 uξv.2.1 uξv.2.2) volume)
    (h_inner : ∀ u ξ : Space3, ∫ v : Space3, f u ξ v = 0) :
    ∫ u : Space3, ∫ ξv : Space3 × Space3, f u ξv.1 ξv.2 = 0 := by
  have hv : (volume : Measure (Space3 × (Space3 × Space3))) = volume.prod volume :=
    Measure.volume_eq_prod _ _
  have hf_p : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ f uξv.1 uξv.2.1 uξv.2.2)
      (volume.prod volume) := by rwa [← hv]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf_p.prod_right_ae] with u hu
  have hv2 : (volume : Measure (Space3 × Space3)) = volume.prod volume :=
    Measure.volume_eq_prod _ _
  have hu_p : Integrable (fun ξv : Space3 × Space3 ↦ f u ξv.1 ξv.2) (volume.prod volume) := by
    rwa [← hv2]
  conv_lhs => rw [hv2]
  rw [integral_prod _ hu_p]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ h_inner u ξ)

private lemma integral_fderiv_radial_mul_ibp {Φ Φ' : ℝ → ℝ}
    (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r) {g : Space3 → ℝ} (α : Fin 3)
    (hg_diff : ∀ ξ : Space3, DifferentiableAt ℝ g ξ)
    (hPhi_g_diff : ∀ ξ : Space3, DifferentiableAt ℝ (fun η ↦ Φ ‖η‖ * g η) ξ)
    (hPhi_g_int : Integrable (fun ξ : Space3 ↦ Φ ‖ξ‖ * g ξ) volume)
    (hd1_int : Integrable (fun ξ : Space3 ↦ Φ ‖ξ‖ *
      fderiv ℝ g ξ (EuclideanSpace.single α (1 : ℝ))) volume)
    (hd2_int : Integrable (fun ξ : Space3 ↦ Φ' ‖ξ‖ * (ξ α / ‖ξ‖) * g ξ) volume) :
    ∫ ξ : Space3, Φ ‖ξ‖ * fderiv ℝ g ξ (EuclideanSpace.single α (1 : ℝ)) =
      -∫ ξ : Space3, Φ' ‖ξ‖ * (ξ α / ‖ξ‖) * g ξ := by
  let e := EuclideanSpace.single α (1 : ℝ)
  have hsum_int : Integrable (fun ξ : Space3 ↦
      Φ ‖ξ‖ * fderiv ℝ g ξ e + Φ' ‖ξ‖ * (ξ α / ‖ξ‖) * g ξ) volume := hd1_int.add hd2_int
  have hae : (fun ξ : Space3 ↦ fderiv ℝ (fun η ↦ Φ ‖η‖ * g η) ξ e) =ᵐ[volume]
      fun ξ ↦ Φ ‖ξ‖ * fderiv ℝ g ξ e + Φ' ‖ξ‖ * (ξ α / ‖ξ‖) * g ξ := by
    filter_upwards [show ∀ᵐ ξ : Space3 ∂volume, ξ ≠ 0 from by rw [ae_iff]; simp] with ξ hξ
    have hrad : HasFDerivAt (fun η : Space3 ↦ Φ ‖η‖)
        (Φ' ‖ξ‖ • innerSL ℝ (CompressibleEuler.radialUnitDir ξ)) ξ :=
      (CompressibleEuler.hasFDerivAt_radialScalarField hξ
        (hΦ ‖ξ‖ (norm_pos_iff.mpr hξ))).congr_of_eventuallyEq
        (Eventually.of_forall fun η ↦ CompressibleEuler.radialScalarField_def Φ η)
    have hm := (hrad.mul (hg_diff ξ).hasFDerivAt).fderiv
    have hev := congrFun (congrArg DFunLike.coe hm) e
    simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply] at hev
    rw [show (fun η : Space3 ↦ Φ ‖η‖ * g η) = (fun η ↦ Φ ‖η‖) * g from rfl, hev]
    have hinner : inner ℝ (CompressibleEuler.radialUnitDir ξ) e = ξ α / ‖ξ‖ := by
      rw [CompressibleEuler.radialUnitDir_def, real_inner_smul_left,
        PiLp.inner_apply, Finset.sum_eq_single α]
      · simp [e, div_eq_inv_mul]
      · intro β _ hβα; simp [e, hβα.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
    rw [hinner]; ring
  have hz := integral_fderiv_eq_zero_E hPhi_g_int (hsum_int.congr hae.symm) hPhi_g_diff
  rw [integral_congr_ae hae, integral_add hd1_int hd2_int] at hz
  linarith

/-- Time differentiability and derivative of `macroPotentialEnergy` by dominated convergence. -/
theorem hasDerivAt_macroPotentialEnergy {N : ℕ} (hl₂ : 2 ≤ N) {D K mN ε : ℝ} (Φ : ℝ → ℝ)
    {pi : ℝ → Phase3 N → ℝ} {x : Space3} {t rt : ℝ} (hrt : 0 < rt)
    (hInt_pot_t : ∀ τ ∈ ball t rt, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * phi2 hl₂ mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) volume)
    (hMeas_dphi2_t : AEStronglyMeasurable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * deriv (fun τ ↦ phi2 hl₂ mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) t) volume)
    (hdiff_phi2_t : ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ τ ∈ ball t rt,
      DifferentiableAt ℝ (fun τ' ↦ phi2 hl₂ mN ε (pi τ') x uξv.1 uξv.2.1 uξv.2.2) τ)
    {bound_pot_t : Space3 × (Space3 × Space3) → ℝ} (hb_pot_t_int : Integrable bound_pot_t volume)
    (hb_pot_t : ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ τ ∈ ball t rt,
      ‖Φ ‖uξv.2.1‖ * deriv (fun τ' ↦ phi2 hl₂ mN ε (pi τ') x uξv.1 uξv.2.1 uξv.2.2) τ‖
        ≤ bound_pot_t uξv) :
    HasDerivAt (fun τ ↦ macroPotentialEnergy hl₂ K D mN ε Φ (pi τ) x)
      ((K / (2 * D)) * ∫ uξv : Space3 × (Space3 × Space3),
        Φ ‖uξv.2.1‖ * deriv (fun τ ↦ phi2 hl₂ mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) t) t := by
  have hdt0 := hasDerivAt_integral_mul_E (μ := (volume : Measure (Space3 × (Space3 × Space3))))
    (w := fun uξv ↦ Φ ‖uξv.2.1‖)
    (g := fun τ uξv ↦ phi2 hl₂ mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) hrt
    (fun τ hτ ↦ (hInt_pot_t τ hτ).aestronglyMeasurable) (hInt_pot_t t (mem_ball_self hrt))
    hMeas_dphi2_t hdiff_phi2_t hb_pot_t_int hb_pot_t
  have hpot_ev : (fun τ ↦ macroPotentialEnergy hl₂ K D mN ε Φ (pi τ) x) =ᶠ[𝓝 t]
      fun τ ↦ (K / (2 * D)) * ∫ uξv : Space3 × (Space3 × Space3),
        Φ ‖uξv.2.1‖ * phi2 hl₂ mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2 := by
    refine Eventually.mono (ball_mem_nhds t hrt) fun τ hτ ↦ ?_
    dsimp only; rw [macroPotentialEnergy_def]; congr 1
    exact (integral_space3_triple_eq _ (hInt_pot_t τ hτ)).symm
  exact (hdt0.2.const_mul (K / (2 * D))).congr_of_eventuallyEq hpot_ev

/-- Spatial differentiability of the potential-energy advection flux by dominated convergence. -/
theorem hasFDerivAt_macroPotentialEnergyFlux {N : ℕ} (hl₂ : 2 ≤ N) {D K mN ε : ℝ} (Φ : ℝ → ℝ)
    (pi_t : Phase3 N → ℝ) {x : Space3} (α : Fin 3) {rx : ℝ} (hrx : 0 < rx)
    (hInt_pot_x : ∀ x' ∈ ball x rx, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      uξv.1 α * Φ ‖uξv.2.1‖ * phi2 hl₂ mN ε pi_t x' uξv.1 uξv.2.1 uξv.2.2) volume)
    (hMeas_dphi2_x : AEStronglyMeasurable (fun uξv : Space3 × (Space3 × Space3) ↦
      (uξv.1 α * Φ ‖uξv.2.1‖) •
        fderiv ℝ (fun x' ↦ phi2 hl₂ mN ε pi_t x' uξv.1 uξv.2.1 uξv.2.2) x) volume)
    (hdiff_phi2_x : ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ x' ∈ ball x rx,
      DifferentiableAt ℝ (fun x'' ↦ phi2 hl₂ mN ε pi_t x'' uξv.1 uξv.2.1 uξv.2.2) x')
    {bound_pot_x : Space3 × (Space3 × Space3) → ℝ} (hb_pot_x_int : Integrable bound_pot_x volume)
    (hb_pot_x : ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ x' ∈ ball x rx,
      ‖(uξv.1 α * Φ ‖uξv.2.1‖) •
        fderiv ℝ (fun x'' ↦ phi2 hl₂ mN ε pi_t x'' uξv.1 uξv.2.1 uξv.2.2) x'‖
        ≤ bound_pot_x uξv) :
    HasFDerivAt (fun x' ↦ (K / (2 * D)) * ∫ u : Space3,
        ∫ ξv : Space3 × Space3, u α * Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x' u ξv.1 ξv.2)
      ((K / (2 * D)) • ∫ uξv : Space3 × (Space3 × Space3),
        (uξv.1 α * Φ ‖uξv.2.1‖) •
          fderiv ℝ (fun x' ↦ phi2 hl₂ mN ε pi_t x' uξv.1 uξv.2.1 uξv.2.2) x) x := by
  have hdx0 := hasFDerivAt_integral_mul_apply_E
    (μ := (volume : Measure (Space3 × (Space3 × Space3))))
    (w := fun uξv ↦ uξv.1 α * Φ ‖uξv.2.1‖)
    (g := fun x' uξv ↦ phi2 hl₂ mN ε pi_t x' uξv.1 uξv.2.1 uξv.2.2)
    (EuclideanSpace.single α (1 : ℝ)) hrx
    (fun x' hx' ↦ ((hInt_pot_x x' hx').congr (Eventually.of_forall fun uξv ↦ by ring))
      |>.aestronglyMeasurable)
    ((hInt_pot_x x (mem_ball_self hrx)).congr (Eventually.of_forall fun uξv ↦ by ring))
    hMeas_dphi2_x hdiff_phi2_x hb_pot_x_int hb_pot_x
  have hflux_ev : (fun x' ↦ (K / (2 * D)) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
        u α * Φ ‖ξv.1‖ * phi2 hl₂ mN ε pi_t x' u ξv.1 ξv.2) =ᶠ[𝓝 x]
      fun x' ↦ (K / (2 * D)) * ∫ uξv : Space3 × (Space3 × Space3),
        (uξv.1 α * Φ ‖uξv.2.1‖) * phi2 hl₂ mN ε pi_t x' uξv.1 uξv.2.1 uξv.2.2 := by
    refine Eventually.mono (ball_mem_nhds x hrx) fun x' hx' ↦ ?_
    dsimp only; congr 1
    exact (integral_space3_triple_eq _ (hInt_pot_x x' hx')).symm
  exact (hdx0.2.1.const_mul (K / (2 * D))).congr_of_eventuallyEq hflux_ev

/-- Macroscopic potential-energy balance equation `(2.17)` with repaired `K / (D * ε)` RHS. -/
theorem macroPotentialEnergy_balance_eq {N : ℕ} (hl : 2 < N) {I : Set ℝ}
    {D K ε mN : ℝ} {Φ Φ' : ℝ → ℝ} (hmN : mN = D * ε ^ 3) (hD : D ≠ 0) (hε : 0 < ε)
    (hΦ : ∀ r > 0, HasDerivAt Φ (Φ' r) r)
    {pi : ℝ → Phase3 N → ℝ} (hpi : IsLiouvilleEquationSolution I K ε Φ' pi)
    {t r : ℝ} (hr : 0 < r) (hI : ball t r ⊆ I) (hsym : IsSymmetricParticles (pi t)) (x : Space3)
    (hInt_pi : ∀ u ξ₁ v₁, Integrable (fun rest : Phase3 (N - 2) ↦
      pi t (joinPhase (le_of_lt hl) (localToEulerian ε x u ![ξ₁] ![v₁]) rest)) volume)
    (hMeas_d : ∀ u ξ₁ v₁, AEStronglyMeasurable (fun rest : Phase3 (N - 2) ↦
      fderiv ℝ (fun tp : ℝ × Phase3 2 ↦
        pi tp.1 (joinPhase (le_of_lt hl) tp.2 rest))
        (t, localToEulerian ε x u ![ξ₁] ![v₁])) volume)
    (bound : Space3 → Space3 → Space3 → Phase3 (N - 2) → ℝ)
    (hb_int : ∀ u ξ₁ v₁, Integrable (bound u ξ₁ v₁) volume)
    (hb : ∀ u ξ₁ v₁, ∀ᵐ rest ∂volume, ∀ tp ∈ ball (t, localToEulerian ε x u ![ξ₁] ![v₁]) r,
      ‖fderiv ℝ (fun tp' : ℝ × Phase3 2 ↦
        pi tp'.1 (joinPhase (le_of_lt hl) tp'.2 rest)) tp‖ ≤ bound u ξ₁ v₁ rest)
    (hInt_tail_x : ∀ u ξ₁ v₁, ∀ k : Fin (N - 2), Integrable (fun rest : Phase3 (N - 2) ↦
      fderiv ℝ (fun r' ↦ pi t (joinPhase (le_of_lt hl)
        (localToEulerian ε x u ![ξ₁] ![v₁]) (r', rest.2))) rest.1 (Pi.single k (rest.2 k)))
      volume)
    (hInt_tail_u : ∀ u ξ₁ v₁, ∀ k : Fin (N - 2), Integrable (fun rest : Phase3 (N - 2) ↦
      fderiv ℝ (fun w ↦ pi t (joinPhase (le_of_lt hl)
        (localToEulerian ε x u ![ξ₁] ![v₁]) (rest.1, w)))
        rest.2 (Pi.single k (pairForce K ε Φ'
          (joinPhase (le_of_lt hl) (localToEulerian ε x u ![ξ₁] ![v₁]) rest).1
          ⟨2 + k.1, by omega⟩))) volume)
    (hInt_cross : ∀ u ξ₁ v₁, ∀ (j : Fin 2) (α : Fin 3), Integrable (fun rest : Phase3 (N - 2) ↦
      (K / ε) * (Φ' (‖(localToEulerian ε x u ![ξ₁] ![v₁]).1 j - rest.1 ⟨0, by omega⟩‖ / ε) /
          ‖(localToEulerian ε x u ![ξ₁] ![v₁]).1 j - rest.1 ⟨0, by omega⟩‖) *
        (rest.1 ⟨0, by omega⟩ α - (localToEulerian ε x u ![ξ₁] ![v₁]).1 j α) *
        fderiv ℝ (fun vel ↦ pi t (joinPhase (le_of_lt hl)
          ((localToEulerian ε x u ![ξ₁] ![v₁]).1, vel) rest))
          (localToEulerian ε x u ![ξ₁] ![v₁]).2 (Pi.single j (EuclideanSpace.single α (1 : ℝ))))
      volume)
    (hdiff_succ : ∀ u ξ₁ v₁, ∀ ηw : Space3 × Space3, DifferentiableAt ℝ (piMarginal hl (pi t))
      (localToEulerian ε x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)))
    (hInt_succ_w : ∀ u ξ₁ v₁, ∀ α : Fin 3, Integrable (fun ηw : Space3 × Space3 ↦
      Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) volume)
    (hInt_succ_dw : ∀ u ξ₁ v₁, ∀ α : Fin 3, Integrable (fun ηw : Space3 × Space3 ↦
      Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1)
          (Fin.snoc ![v₁] w')) ηw.2 (EuclideanSpace.single α (1 : ℝ))) volume)
    (hInt_rhs : ∀ u ξ₁ v₁, Integrable (fun ηw : Space3 × Space3 ↦
      ∑ α : Fin 3, (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
          fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
            (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) u (EuclideanSpace.single α (1 : ℝ)) +
        (Φ' ‖ηw.1 - ξ₁‖ * ((ηw.1 α - ξ₁ α) / ‖ηw.1 - ξ₁‖) -
            Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
          fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x u
            (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![w'] ηw.2)) v₁ (EuclideanSpace.single α (1 : ℝ))))
      volume)
    (hdiff_xi : ∀ u ξ₁ v₁, DifferentiableAt ℝ
      (fun ξ' : Fin 1 → Space3 ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ξ' ![v₁]) ![ξ₁])
    (hdiff_v : ∀ u ξ₁ v₁, DifferentiableAt ℝ
      (fun v' : Fin 1 → Space3 ↦ phiMarginal (le_of_lt hl) mN ε (pi t) x u ![ξ₁] v') ![v₁])
    (hdiff_v3 : ∀ u ξ₁ v₁, ∀ ηw : Space3 × Space3, DifferentiableAt ℝ (fun v' : Fin 1 → Space3 ↦
      phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc v' ηw.2)) ![v₁])
    {rt rx : ℝ} (hrt : 0 < rt) (hrx : 0 < rx)
    (hInt_pot_t : ∀ τ ∈ ball t rt, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * phi2 (le_of_lt hl) mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) volume)
    (hMeas_dphi2_t : AEStronglyMeasurable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * deriv (fun τ ↦ phi2 (le_of_lt hl) mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) t)
      volume)
    (hdiff_phi2_t : ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ τ ∈ ball t rt,
      DifferentiableAt ℝ (fun τ' ↦ phi2 (le_of_lt hl) mN ε (pi τ') x uξv.1 uξv.2.1 uξv.2.2) τ)
    {bound_pot_t : Space3 × (Space3 × Space3) → ℝ} (hb_pot_t_int : Integrable bound_pot_t volume)
    (hb_pot_t : ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ τ ∈ ball t rt,
      ‖Φ ‖uξv.2.1‖ * deriv (fun τ' ↦ phi2 (le_of_lt hl) mN ε (pi τ') x uξv.1 uξv.2.1 uξv.2.2) τ‖
        ≤ bound_pot_t uξv)
    (hInt_pot_x : ∀ x' ∈ ball x rx, ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      uξv.1 α * Φ ‖uξv.2.1‖ * phi2 (le_of_lt hl) mN ε (pi t) x' uξv.1 uξv.2.1 uξv.2.2) volume)
    (hMeas_dphi2_x : ∀ α : Fin 3, AEStronglyMeasurable (fun uξv : Space3 × (Space3 × Space3) ↦
      (uξv.1 α * Φ ‖uξv.2.1‖) •
        fderiv ℝ (fun x' ↦ phi2 (le_of_lt hl) mN ε (pi t) x' uξv.1 uξv.2.1 uξv.2.2) x) volume)
    (hdiff_phi2_x : ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ x' ∈ ball x rx,
      DifferentiableAt ℝ (fun x'' ↦ phi2 (le_of_lt hl) mN ε (pi t) x'' uξv.1 uξv.2.1 uξv.2.2) x')
    {bound_pot_x : Space3 × (Space3 × Space3) → ℝ} (hb_pot_x_int : Integrable bound_pot_x volume)
    (hb_pot_x : ∀ α : Fin 3, ∀ᵐ uξv : Space3 × (Space3 × Space3) ∂volume, ∀ x' ∈ ball x rx,
      ‖(uξv.1 α * Φ ‖uξv.2.1‖) •
        fderiv ℝ (fun x'' ↦ phi2 (le_of_lt hl) mN ε (pi t) x'' uξv.1 uξv.2.1 uξv.2.2) x'‖
        ≤ bound_pot_x uξv)
    (hInt_pot_du : ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * (K * Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) *
        fderiv ℝ (fun u' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u' uξv.2.1 uξv.2.2) uξv.1
          (EuclideanSpace.single α (1 : ℝ)))) volume)
    (hdiff_u_phi2 : ∀ u ξ₁ v₁, DifferentiableAt ℝ (fun u' ↦
      phi2 (le_of_lt hl) mN ε (pi t) x u' ξ₁ v₁) u)
    (hInt_u_phi2 : ∀ ξ₁ v₁, Integrable (fun u ↦
      phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v₁) volume)
    (hInt_u_dphi2 : ∀ ξ₁ v₁ (α : Fin 3), Integrable (fun u ↦
      fderiv ℝ (fun u' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u' ξ₁ v₁) u
        (EuclideanSpace.single α (1 : ℝ))) volume)
    (hInt_pot_dξ : ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * (uξv.2.2 α *
        fderiv ℝ (fun ξ' ↦ phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 ξ' uξv.2.2) uξv.2.1
          (EuclideanSpace.single α (1 : ℝ)))) volume)
    (hdiff_xi_phi2 : ∀ u ξ₁ v₁, DifferentiableAt ℝ (fun ξ' ↦
      phi2 (le_of_lt hl) mN ε (pi t) x u ξ' v₁) ξ₁)
    (hPhi_phi2_diff : ∀ u v₁ ξ₁, DifferentiableAt ℝ (fun η ↦
      Φ ‖η‖ * phi2 (le_of_lt hl) mN ε (pi t) x u η v₁) ξ₁)
    (hInt_ξ_Phi_phi2 : ∀ u v₁, Integrable (fun ξ₁ ↦
      Φ ‖ξ₁‖ * phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v₁) volume)
    (hInt_ξ_Phi_dphi2 : ∀ u v₁ (α : Fin 3), Integrable (fun ξ₁ ↦
      Φ ‖ξ₁‖ * fderiv ℝ (fun ξ' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ' v₁) ξ₁
        (EuclideanSpace.single α (1 : ℝ))) volume)
    (hInt_ξ_Phi'_phi2 : ∀ u v₁ (α : Fin 3), Integrable (fun ξ₁ ↦
      Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖) * phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v₁) volume)
    (hInt_vir_v1 : ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.2.2 α *
        phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) volume)
    (hInt_pot_dv : ∀ α : Fin 3, Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
      Φ ‖uξv.2.1‖ * (2 * K * Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) *
        fderiv ℝ (fun v' ↦ phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 v') uξv.2.2
          (EuclideanSpace.single α (1 : ℝ)))) volume)
    (hdiff_v_phi2 : ∀ u ξ₁ v₁, DifferentiableAt ℝ (fun v' ↦
      phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v') v₁)
    (hInt_v_phi2 : ∀ u ξ₁, Integrable (fun v₁ ↦
      phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v₁) volume)
    (hInt_v_dphi2 : ∀ u ξ₁ (α : Fin 3), Integrable (fun v₁ ↦
      fderiv ℝ (fun v' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v') v₁
        (EuclideanSpace.single α (1 : ℝ))) volume)
    (hInt_phi3_rhsA : ∀ α : Fin 3, Integrable (fun p : (Space3 × (Space3 × Space3)) ×
        (Space3 × Space3) ↦
      Φ ‖p.1.2.1‖ * (Φ' ‖p.2.1‖ * (p.2.1 α / ‖p.2.1‖) *
        fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
          (Fin.snoc ![p.1.2.1] p.2.1) (Fin.snoc ![p.1.2.2] p.2.2)) p.1.1
          (EuclideanSpace.single α (1 : ℝ)))) volume)
    (hInt_phi3_rhsB : ∀ α : Fin 3, Integrable (fun p : (Space3 × (Space3 × Space3)) ×
        (Space3 × Space3) ↦
      Φ ‖p.1.2.1‖ * ((Φ' ‖p.2.1 - p.1.2.1‖ * ((p.2.1 α - p.1.2.1 α) / ‖p.2.1 - p.1.2.1‖) -
          Φ' ‖p.2.1‖ * (p.2.1 α / ‖p.2.1‖)) *
        fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x p.1.1
          (Fin.snoc ![p.1.2.1] p.2.1) (Fin.snoc ![w'] p.2.2)) p.1.2.2
          (EuclideanSpace.single α (1 : ℝ)))) volume)
    (hdiff_u_phi3 : ∀ u ξ₁ v₁ (ηw : Space3 × Space3), DifferentiableAt ℝ (fun u' ↦
      phiMarginal hl mN ε (pi t) x u' (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) u)
    (hInt_u_phi3 : ∀ ξ₁ v₁ (ηw : Space3 × Space3), Integrable (fun u ↦
      phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) volume)
    (hInt_u_dphi3 : ∀ ξ₁ v₁ (ηw : Space3 × Space3) (α : Fin 3), Integrable (fun u ↦
      fderiv ℝ (fun u' ↦
        phiMarginal hl mN ε (pi t) x u' (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) u
        (EuclideanSpace.single α (1 : ℝ))) volume)
    (hdiff_v_phi3 : ∀ u ξ₁ v₁ (ηw : Space3 × Space3), DifferentiableAt ℝ (fun w' ↦
      phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![w'] ηw.2)) v₁)
    (hInt_v_phi3 : ∀ u ξ₁ (ηw : Space3 × Space3), Integrable (fun v₁ ↦
      phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) volume)
    (hInt_v_dphi3 : ∀ u ξ₁ (ηw : Space3 × Space3) (α : Fin 3), Integrable (fun v₁ ↦
      fderiv ℝ (fun w' ↦
        phiMarginal hl mN ε (pi t) x u (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![w'] ηw.2)) v₁
        (EuclideanSpace.single α (1 : ℝ))) volume) :
    deriv (fun τ ↦ macroPotentialEnergy (le_of_lt hl) K D mN ε Φ (pi τ) x) t +
        ∑ α : Fin 3, fderiv ℝ (fun x' ↦ (K / (2 * D)) * ∫ u : Space3,
          ∫ ξv : Space3 × Space3, u α * Φ ‖ξv.1‖ *
            phi2 (le_of_lt hl) mN ε (pi t) x' u ξv.1 ξv.2) x
          (EuclideanSpace.single α (1 : ℝ)) =
      (K / (D * ε)) * ∫ u : Space3, ∫ ξv : Space3 × Space3, ∑ α : Fin 3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * ((1 / 2 : ℝ) * ξv.2 α) *
          phi2 (le_of_lt hl) mN ε (pi t) x u ξv.1 ξv.2 := by
  have hdt0 := hasDerivAt_integral_mul_E (μ := (volume : Measure (Space3 × (Space3 × Space3))))
    (w := fun uξv ↦ Φ ‖uξv.2.1‖)
    (g := fun τ uξv ↦ phi2 (le_of_lt hl) mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) hrt
    (fun τ hτ ↦ (hInt_pot_t τ hτ).aestronglyMeasurable) (hInt_pot_t t (mem_ball_self hrt))
    hMeas_dphi2_t hdiff_phi2_t hb_pot_t_int hb_pot_t
  have hpot_ev : (fun τ ↦ macroPotentialEnergy (le_of_lt hl) K D mN ε Φ (pi τ) x) =ᶠ[𝓝 t]
      fun τ ↦ (K / (2 * D)) * ∫ uξv : Space3 × (Space3 × Space3),
        Φ ‖uξv.2.1‖ * phi2 (le_of_lt hl) mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2 := by
    refine Eventually.mono (ball_mem_nhds t hrt) fun τ hτ ↦ ?_
    dsimp only; rw [macroPotentialEnergy_def]; congr 1
    exact (integral_space3_triple_eq _ (hInt_pot_t τ hτ)).symm
  have hdt_pot : HasDerivAt (fun τ ↦ macroPotentialEnergy (le_of_lt hl) K D mN ε Φ (pi τ) x)
      ((K / (2 * D)) * ∫ uξv : Space3 × (Space3 × Space3),
        Φ ‖uξv.2.1‖ * deriv (fun τ ↦ phi2 (le_of_lt hl) mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) t)
      t := (hdt0.2.const_mul (K / (2 * D))).congr_of_eventuallyEq hpot_ev
  have hdx0 (α : Fin 3) := hasFDerivAt_integral_mul_apply_E
    (μ := (volume : Measure (Space3 × (Space3 × Space3))))
    (w := fun uξv ↦ uξv.1 α * Φ ‖uξv.2.1‖)
    (g := fun x' uξv ↦ phi2 (le_of_lt hl) mN ε (pi t) x' uξv.1 uξv.2.1 uξv.2.2)
    (EuclideanSpace.single α (1 : ℝ)) hrx
    (fun x' hx' ↦ ((hInt_pot_x x' hx' α).congr (Eventually.of_forall fun uξv ↦ by ring))
      |>.aestronglyMeasurable)
    ((hInt_pot_x x (mem_ball_self hrx) α).congr (Eventually.of_forall fun uξv ↦ by ring))
    (hMeas_dphi2_x α) hdiff_phi2_x hb_pot_x_int (hb_pot_x α)
  have hflux_ev (α : Fin 3) : (fun x' ↦ (K / (2 * D)) * ∫ u : Space3, ∫ ξv : Space3 × Space3,
        u α * Φ ‖ξv.1‖ * phi2 (le_of_lt hl) mN ε (pi t) x' u ξv.1 ξv.2) =ᶠ[𝓝 x]
      fun x' ↦ (K / (2 * D)) * ∫ uξv : Space3 × (Space3 × Space3),
        (uξv.1 α * Φ ‖uξv.2.1‖) * phi2 (le_of_lt hl) mN ε (pi t) x' uξv.1 uξv.2.1 uξv.2.2 := by
    refine Eventually.mono (ball_mem_nhds x hrx) fun x' hx' ↦ ?_
    dsimp only; congr 1
    exact (integral_space3_triple_eq _ (hInt_pot_x x' hx' α)).symm
  have hdx_val (α : Fin 3) : fderiv ℝ (fun x' ↦ (K / (2 * D)) * ∫ u : Space3,
        ∫ ξv : Space3 × Space3, u α * Φ ‖ξv.1‖ * phi2 (le_of_lt hl) mN ε (pi t) x' u ξv.1 ξv.2)
      x (EuclideanSpace.single α (1 : ℝ)) = (K / (2 * D)) * ∫ uξv : Space3 × (Space3 × Space3),
        (uξv.1 α * Φ ‖uξv.2.1‖) *
          fderiv ℝ (fun x' ↦ phi2 (le_of_lt hl) mN ε (pi t) x' uξv.1 uξv.2.1 uξv.2.2) x
            (EuclideanSpace.single α (1 : ℝ)) := by
    rw [(hflux_ev α).fderiv_eq]
    have hc := ((hdx0 α).2.1.const_mul (K / (2 * D))).fderiv
    have hev := congrFun (congrArg DFunLike.coe hc) (EuclideanSpace.single α (1 : ℝ))
    simp only [smul_apply, smul_eq_mul] at hev
    rw [hev, ← (hdx0 α).2.1.fderiv, (hdx0 α).2.2]
  let A_t (uξv : Space3 × (Space3 × Space3)) : ℝ :=
    Φ ‖uξv.2.1‖ * deriv (fun τ ↦ phi2 (le_of_lt hl) mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) t
  let A_x (α : Fin 3) (uξv : Space3 × (Space3 × Space3)) : ℝ :=
    (uξv.1 α * Φ ‖uξv.2.1‖) *
      fderiv ℝ (fun x' ↦ phi2 (le_of_lt hl) mN ε (pi t) x' uξv.1 uξv.2.1 uξv.2.2) x
        (EuclideanSpace.single α (1 : ℝ))
  let A_u (α : Fin 3) (uξv : Space3 × (Space3 × Space3)) : ℝ :=
    Φ ‖uξv.2.1‖ * (K * Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) *
      fderiv ℝ (fun u' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u' uξv.2.1 uξv.2.2) uξv.1
        (EuclideanSpace.single α (1 : ℝ)))
  let A_xi (α : Fin 3) (uξv : Space3 × (Space3 × Space3)) : ℝ :=
    Φ ‖uξv.2.1‖ * (uξv.2.2 α *
      fderiv ℝ (fun ξ' ↦ phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 ξ' uξv.2.2) uξv.2.1
        (EuclideanSpace.single α (1 : ℝ)))
  let A_v (α : Fin 3) (uξv : Space3 × (Space3 × Space3)) : ℝ :=
    Φ ‖uξv.2.1‖ * (2 * K * Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) *
      fderiv ℝ (fun v' ↦ phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 v') uξv.2.2
        (EuclideanSpace.single α (1 : ℝ)))
  have hi_t : Integrable A_t volume := hdt0.1
  have hi_x (α : Fin 3) : Integrable (A_x α) volume := (hdx0 α).1
  have hi_u : Integrable (fun uξv ↦ ∑ α : Fin 3, A_u α uξv) volume :=
    integrable_finsetSum Finset.univ fun α _ ↦ hInt_pot_du α
  have hi_xi : Integrable (fun uξv ↦ ∑ α : Fin 3, A_xi α uξv) volume :=
    integrable_finsetSum Finset.univ fun α _ ↦ hInt_pot_dξ α
  have hi_v : Integrable (fun uξv ↦ ∑ α : Fin 3, A_v α uξv) volume :=
    integrable_finsetSum Finset.univ fun α _ ↦ hInt_pot_dv α
  have hzero_u (α : Fin 3) : ∫ uξv : Space3 × (Space3 × Space3), A_u α uξv = 0 := by
    have hInt_Au : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ A_u α uξv) volume :=
      hInt_pot_du α
    rw [integral_space3_triple_eq _ hInt_Au]
    refine integral_uv_swap_eq_zero (f := fun u ξ₁ v₁ ↦ A_u α (u, (ξ₁, v₁))) hInt_Au fun ξ₁ v₁ ↦ ?_
    have hc : (fun u : Space3 ↦ A_u α (u, (ξ₁, v₁))) = fun u ↦
        (Φ ‖ξ₁‖ * K * Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖)) *
          fderiv ℝ (fun u' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u' ξ₁ v₁) u
            (EuclideanSpace.single α (1 : ℝ)) := by ext u; dsimp [A_u]; ring
    rw [hc, integral_const_mul,
      integral_fderiv_eq_zero_E (hInt_u_phi2 ξ₁ v₁) (hInt_u_dphi2 ξ₁ v₁ α) (fun u ↦
        hdiff_u_phi2 u ξ₁ v₁), mul_zero]
  have hzero_v (α : Fin 3) : ∫ uξv : Space3 × (Space3 × Space3), A_v α uξv = 0 := by
    have hInt_Av : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ A_v α uξv) volume :=
      hInt_pot_dv α
    rw [integral_space3_triple_eq _ hInt_Av]
    refine integral_v_swap_eq_zero (f := fun u ξ₁ v₁ ↦ A_v α (u, (ξ₁, v₁))) hInt_Av fun u ξ₁ ↦ ?_
    have hc : (fun v₁ : Space3 ↦ A_v α (u, (ξ₁, v₁))) = fun v₁ ↦
        (Φ ‖ξ₁‖ * (2 * K) * Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖)) *
          fderiv ℝ (fun v' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v') v₁
            (EuclideanSpace.single α (1 : ℝ)) := by ext v₁; dsimp [A_v]; ring
    rw [hc, integral_const_mul,
      integral_fderiv_eq_zero_E (hInt_v_phi2 u ξ₁) (hInt_v_dphi2 u ξ₁ α) (fun v₁ ↦
        hdiff_v_phi2 u ξ₁ v₁), mul_zero]
  have hibp_xi (α : Fin 3) : ∫ uξv : Space3 × (Space3 × Space3), A_xi α uξv =
      -∫ uξv : Space3 × (Space3 × Space3),
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.2.2 α *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2 := by
    have hv : (volume : Measure (Space3 × (Space3 × Space3))) = volume.prod volume :=
      Measure.volume_eq_prod _ _
    have hp1 : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ A_xi α uξv)
        (volume.prod volume) := by rw [← hv]; exact hInt_pot_dξ α
    have hp2 : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.2.2 α *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) (volume.prod volume) := by
      rw [← hv]; exact hInt_vir_v1 α
    rw [integral_space3_triple_eq _ (hInt_pot_dξ α), integral_space3_triple_eq _ (hInt_vir_v1 α),
      ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hp1.prod_right_ae, hp2.prod_right_ae] with u hu1 hu2
    rw [integral_space3_pair_symm_eq _ hu1, integral_space3_pair_symm_eq _ hu2, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun v₁ ↦ ?_)
    dsimp only
    have hc1 : (fun ξ₁ : Space3 ↦ A_xi α (u, (ξ₁, v₁))) = fun ξ₁ ↦ v₁ α * (Φ ‖ξ₁‖ *
        fderiv ℝ (fun ξ' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u ξ' v₁) ξ₁
          (EuclideanSpace.single α (1 : ℝ))) := by ext ξ₁; dsimp [A_xi]; ring
    have hc2 : (fun ξ₁ : Space3 ↦ -(Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖) * v₁ α *
        phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v₁)) = fun ξ₁ ↦ (-v₁ α) *
        (Φ' ‖ξ₁‖ * (ξ₁ α / ‖ξ₁‖) * phi2 (le_of_lt hl) mN ε (pi t) x u ξ₁ v₁) := by ext ξ₁; ring
    rw [← integral_neg, hc1, hc2, integral_const_mul, integral_const_mul,
      integral_fderiv_radial_mul_ibp hΦ α (fun ξ₁ ↦ hdiff_xi_phi2 u ξ₁ v₁)
        (hPhi_phi2_diff u v₁) (hInt_ξ_Phi_phi2 u v₁) (hInt_ξ_Phi_dphi2 u v₁ α)
        (hInt_ξ_Phi'_phi2 u v₁ α)]
    ring
  have hzero_rhs : ∫ uξv : Space3 × (Space3 × Space3), Φ ‖uξv.2.1‖ * (-(K / D) *
      ∫ ηw : Space3 × Space3, ∑ α : Fin 3, (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
          fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
            (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![uξv.2.2] ηw.2)) uξv.1
            (EuclideanSpace.single α (1 : ℝ)) +
        (Φ' ‖ηw.1 - uξv.2.1‖ * ((ηw.1 α - uξv.2.1 α) / ‖ηw.1 - uξv.2.1‖) -
            Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
          fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x uξv.1
            (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![w'] ηw.2)) uξv.2.2
            (EuclideanSpace.single α (1 : ℝ)))) = 0 := by
    let tA (α : Fin 3) (uξv : Space3 × (Space3 × Space3)) (ηw : Space3 × Space3) : ℝ :=
      Φ ‖uξv.2.1‖ * (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
        fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
          (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![uξv.2.2] ηw.2)) uξv.1
          (EuclideanSpace.single α (1 : ℝ)))
    let tB (α : Fin 3) (uξv : Space3 × (Space3 × Space3)) (ηw : Space3 × Space3) : ℝ :=
      Φ ‖uξv.2.1‖ * ((Φ' ‖ηw.1 - uξv.2.1‖ * ((ηw.1 α - uξv.2.1 α) / ‖ηw.1 - uξv.2.1‖) -
          Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
        fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x uξv.1
          (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![w'] ηw.2)) uξv.2.2
          (EuclideanSpace.single α (1 : ℝ)))
    have hpA (α : Fin 3) : Integrable (fun p : (Space3 × (Space3 × Space3)) × (Space3 × Space3) ↦
        tA α p.1 p.2) (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using hInt_phi3_rhsA α
    have hpB (α : Fin 3) : Integrable (fun p : (Space3 × (Space3 × Space3)) × (Space3 × Space3) ↦
        tB α p.1 p.2) (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod] using hInt_phi3_rhsB α
    have hiA_left (α : Fin 3) : Integrable (fun uξv ↦ ∫ ηw : Space3 × Space3, tA α uξv ηw)
        volume := (hpA α).integral_prod_left
    have hiB_left (α : Fin 3) : Integrable (fun uξv ↦ ∫ ηw : Space3 × Space3, tB α uξv ηw)
        volume := (hpB α).integral_prod_left
    have hae_sum : (fun uξv : Space3 × (Space3 × Space3) ↦ Φ ‖uξv.2.1‖ * (-(K / D) *
          ∫ ηw : Space3 × Space3, ∑ α : Fin 3, (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
              fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
                (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![uξv.2.2] ηw.2)) uξv.1
                (EuclideanSpace.single α (1 : ℝ)) +
            (Φ' ‖ηw.1 - uξv.2.1‖ * ((ηw.1 α - uξv.2.1 α) / ‖ηw.1 - uξv.2.1‖) -
                Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
              fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x uξv.1
                (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![w'] ηw.2)) uξv.2.2
                (EuclideanSpace.single α (1 : ℝ))))) =ᵐ[volume]
        fun uξv ↦ -(K / D) * ∑ α : Fin 3, ((∫ ηw : Space3 × Space3, tA α uξv ηw) +
          ∫ ηw : Space3 × Space3, tB α uξv ηw) := by
      have haeA : ∀ α : Fin 3, ∀ᵐ uξv ∂volume,
          Integrable (fun ηw : Space3 × Space3 ↦ tA α uξv ηw) volume := fun α ↦ by
        simpa only [Measure.volume_eq_prod] using (hpA α).prod_right_ae
      have haeB : ∀ α : Fin 3, ∀ᵐ uξv ∂volume,
          Integrable (fun ηw : Space3 × Space3 ↦ tB α uξv ηw) volume := fun α ↦ by
        simpa only [Measure.volume_eq_prod] using (hpB α).prod_right_ae
      filter_upwards [ae_all_iff.mpr haeA, ae_all_iff.mpr haeB] with uξv huA huB
      rw [mul_left_comm, ← integral_const_mul]
      have hcongr : (fun ηw : Space3 × Space3 ↦ Φ ‖uξv.2.1‖ * ∑ α : Fin 3,
            (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
                fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
                  (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![uξv.2.2] ηw.2)) uξv.1
                  (EuclideanSpace.single α (1 : ℝ)) +
              (Φ' ‖ηw.1 - uξv.2.1‖ * ((ηw.1 α - uξv.2.1 α) / ‖ηw.1 - uξv.2.1‖) -
                  Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
                fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x uξv.1
                  (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![w'] ηw.2)) uξv.2.2
                  (EuclideanSpace.single α (1 : ℝ)))) =
          fun ηw ↦ ∑ α : Fin 3, (tA α uξv ηw + tB α uξv ηw) := by
        ext ηw; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ by
          dsimp [tA, tB]; ring
      rw [hcongr, integral_finsetSum (f := fun α ηw ↦ tA α uξv ηw + tB α uξv ηw)
        Finset.univ fun α _ ↦ (huA α).add (huB α)]
      congr 1; refine Finset.sum_congr rfl fun α _ ↦ integral_add (huA α) (huB α)
    have hzeroA (α : Fin 3) : ∫ uξv : Space3 × (Space3 × Space3),
        ∫ ηw : Space3 × Space3, tA α uξv ηw = 0 := by
      rw [← integral_prod _ (hpA α), integral_prod_symm _ (hpA α)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(hpA α).prod_left_ae] with ηw hηw
      rw [integral_space3_triple_eq _ hηw]
      refine integral_uv_swap_eq_zero (f := fun u ξ₁ v₁ ↦ tA α (u, (ξ₁, v₁)) ηw) hηw
        fun ξ₁ v₁ ↦ ?_
      have hc : (fun u : Space3 ↦ tA α (u, (ξ₁, v₁)) ηw) = fun u ↦
          (Φ ‖ξ₁‖ * Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
            fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
              (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![v₁] ηw.2)) u
              (EuclideanSpace.single α (1 : ℝ)) := by ext u; dsimp [tA]; ring
      rw [hc, integral_const_mul,
        integral_fderiv_eq_zero_E (hInt_u_phi3 ξ₁ v₁ ηw) (hInt_u_dphi3 ξ₁ v₁ ηw α)
          (fun u ↦ hdiff_u_phi3 u ξ₁ v₁ ηw), mul_zero]
    have hzeroB (α : Fin 3) : ∫ uξv : Space3 × (Space3 × Space3),
        ∫ ηw : Space3 × Space3, tB α uξv ηw = 0 := by
      rw [← integral_prod _ (hpB α), integral_prod_symm _ (hpB α)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(hpB α).prod_left_ae] with ηw hηw
      rw [integral_space3_triple_eq _ hηw]
      refine integral_v_swap_eq_zero (f := fun u ξ₁ v₁ ↦ tB α (u, (ξ₁, v₁)) ηw) hηw
        fun u ξ₁ ↦ ?_
      have hc : (fun v₁ : Space3 ↦ tB α (u, (ξ₁, v₁)) ηw) = fun v₁ ↦
          (Φ ‖ξ₁‖ * (Φ' ‖ηw.1 - ξ₁‖ * ((ηw.1 α - ξ₁ α) / ‖ηw.1 - ξ₁‖) -
            Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖))) *
            fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x u
              (Fin.snoc ![ξ₁] ηw.1) (Fin.snoc ![w'] ηw.2)) v₁
              (EuclideanSpace.single α (1 : ℝ)) := by ext v₁; dsimp [tB]; ring
      rw [hc, integral_const_mul,
        integral_fderiv_eq_zero_E (hInt_v_phi3 u ξ₁ ηw) (hInt_v_dphi3 u ξ₁ ηw α)
          (fun v₁ ↦ hdiff_v_phi3 u ξ₁ v₁ ηw), mul_zero]
    rw [integral_congr_ae hae_sum, integral_const_mul,
      integral_finsetSum (f := fun α uξv ↦
        (∫ ηw : Space3 × Space3, tA α uξv ηw) + ∫ ηw : Space3 × Space3, tB α uξv ηw)
        Finset.univ fun α _ ↦ (hiA_left α).fun_add (hiB_left α)]
    simp_rw [fun α ↦ integral_add (hiA_left α) (hiB_left α), hzeroA, hzeroB]
    simp
  have hlhs_eq : (fun uξv : Space3 × (Space3 × Space3) ↦
        ε * A_t uξv + ε * ∑ α : Fin 3, A_x α uξv +
          (∑ α : Fin 3, A_u α uξv + ∑ α : Fin 3, A_xi α uξv - ∑ α : Fin 3, A_v α uξv)) =
      fun uξv ↦ Φ ‖uξv.2.1‖ * (-(K / D) * ∫ ηw : Space3 × Space3, ∑ α : Fin 3,
        (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
            fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
              (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![uξv.2.2] ηw.2)) uξv.1
              (EuclideanSpace.single α (1 : ℝ)) +
          (Φ' ‖ηw.1 - uξv.2.1‖ * ((ηw.1 α - uξv.2.1 α) / ‖ηw.1 - uξv.2.1‖) -
              Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
            fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x uξv.1
              (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![w'] ηw.2)) uξv.2.2
              (EuclideanSpace.single α (1 : ℝ)))) := by
    ext uξv
    have h16 := bbgky_phi2_local_hierarchy hl hmN hD hε hpi hr hI hsym x uξv.1 uξv.2.1 uξv.2.2
      (hInt_pi uξv.1 uξv.2.1 uξv.2.2) (hMeas_d uξv.1 uξv.2.1 uξv.2.2)
      (hb_int uξv.1 uξv.2.1 uξv.2.2) (hb uξv.1 uξv.2.1 uξv.2.2)
      (hInt_tail_x uξv.1 uξv.2.1 uξv.2.2) (hInt_tail_u uξv.1 uξv.2.1 uξv.2.2)
      (hInt_cross uξv.1 uξv.2.1 uξv.2.2) (hdiff_succ uξv.1 uξv.2.1 uξv.2.2)
      (hInt_succ_w uξv.1 uξv.2.1 uξv.2.2) (hInt_succ_dw uξv.1 uξv.2.1 uξv.2.2)
      (hInt_rhs uξv.1 uξv.2.1 uξv.2.2) (hdiff_xi uξv.1 uξv.2.1 uξv.2.2)
      (hdiff_v uξv.1 uξv.2.1 uξv.2.2) (hdiff_v3 uξv.1 uξv.2.1 uξv.2.2)
    have hmul := congrArg (Φ ‖uξv.2.1‖ * ·) h16
    dsimp only at hmul
    have hx : ε * ∑ α : Fin 3, A_x α uξv =
        Φ ‖uξv.2.1‖ * (ε * ∑ α : Fin 3, uξv.1 α *
          fderiv ℝ (fun x' ↦ phi2 (le_of_lt hl) mN ε (pi t) x' uξv.1 uξv.2.1 uξv.2.2) x
            (EuclideanSpace.single α (1 : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by dsimp [A_x]; ring
    have huxv : (∑ α : Fin 3, A_u α uξv + ∑ α : Fin 3, A_xi α uξv - ∑ α : Fin 3, A_v α uξv) =
        Φ ‖uξv.2.1‖ * ∑ α : Fin 3,
          (K * Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) *
              fderiv ℝ (fun u' ↦ phi2 (le_of_lt hl) mN ε (pi t) x u' uξv.2.1 uξv.2.2) uξv.1
                (EuclideanSpace.single α (1 : ℝ)) +
            uξv.2.2 α *
              fderiv ℝ (fun ξ' ↦ phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 ξ' uξv.2.2) uξv.2.1
                (EuclideanSpace.single α (1 : ℝ)) -
            2 * K * Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) *
              fderiv ℝ (fun v' ↦ phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 v') uξv.2.2
                (EuclideanSpace.single α (1 : ℝ))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by dsimp [A_u, A_xi, A_v]; ring
    rw [hx, huxv, show ε * A_t uξv = Φ ‖uξv.2.1‖ * (ε * deriv (fun τ ↦
        phi2 (le_of_lt hl) mN ε (pi τ) x uξv.1 uξv.2.1 uξv.2.2) t) from by dsimp [A_t]; ring,
      ← mul_add, ← mul_add, ← mul_add]; exact hmul
  have hint_eq : (∫ uξv : Space3 × (Space3 × Space3),
        ε * A_t uξv + ε * ∑ α : Fin 3, A_x α uξv +
          (∑ α : Fin 3, A_u α uξv + ∑ α : Fin 3, A_xi α uξv - ∑ α : Fin 3, A_v α uξv)) =
      ∫ uξv : Space3 × (Space3 × Space3),
        Φ ‖uξv.2.1‖ * (-(K / D) * ∫ ηw : Space3 × Space3, ∑ α : Fin 3,
          (Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖) *
              fderiv ℝ (fun u' ↦ phiMarginal hl mN ε (pi t) x u'
                (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![uξv.2.2] ηw.2)) uξv.1
                (EuclideanSpace.single α (1 : ℝ)) +
            (Φ' ‖ηw.1 - uξv.2.1‖ * ((ηw.1 α - uξv.2.1 α) / ‖ηw.1 - uξv.2.1‖) -
                Φ' ‖ηw.1‖ * (ηw.1 α / ‖ηw.1‖)) *
              fderiv ℝ (fun w' ↦ phiMarginal hl mN ε (pi t) x uξv.1
                (Fin.snoc ![uξv.2.1] ηw.1) (Fin.snoc ![w'] ηw.2)) uξv.2.2
                (EuclideanSpace.single α (1 : ℝ)))) := by rw [hlhs_eq]
  have hi_x_sum : Integrable (fun uξv ↦ ε * ∑ α : Fin 3, A_x α uξv) volume :=
    (integrable_finsetSum Finset.univ fun α _ ↦ hi_x α).const_mul ε
  have hi_tx : Integrable (fun uξv ↦ ε * A_t uξv + ε * ∑ α : Fin 3, A_x α uξv) volume :=
    (hi_t.const_mul ε).fun_add hi_x_sum
  have hi_uxi : Integrable (fun uξv ↦ ∑ α : Fin 3, A_u α uξv + ∑ α : Fin 3, A_xi α uξv)
      volume := hi_u.fun_add hi_xi
  have hi_uxiv : Integrable (fun uξv ↦
      ∑ α : Fin 3, A_u α uξv + ∑ α : Fin 3, A_xi α uξv - ∑ α : Fin 3, A_v α uξv) volume :=
    hi_uxi.sub hi_v
  rw [hzero_rhs, integral_add hi_tx hi_uxiv, integral_add (hi_t.const_mul ε) hi_x_sum,
    integral_sub hi_uxi hi_v, integral_add hi_u hi_xi,
    integral_const_mul, integral_const_mul,
    integral_finsetSum (f := fun α uξv ↦ A_x α uξv) Finset.univ fun α _ ↦ hi_x α,
    integral_finsetSum (f := fun α uξv ↦ A_u α uξv) Finset.univ fun α _ ↦ hInt_pot_du α,
    integral_finsetSum (f := fun α uξv ↦ A_xi α uξv) Finset.univ fun α _ ↦ hInt_pot_dξ α,
    integral_finsetSum (f := fun α uξv ↦ A_v α uξv) Finset.univ fun α _ ↦ hInt_pot_dv α]
    at hint_eq
  simp_rw [hzero_u, hzero_v, Finset.sum_const_zero, hibp_xi, Finset.sum_neg_distrib] at hint_eq
  have hvir_eq : (∫ u : Space3, ∫ ξv : Space3 × Space3, ∑ α : Fin 3,
        Φ' ‖ξv.1‖ * (ξv.1 α / ‖ξv.1‖) * ((1 / 2 : ℝ) * ξv.2 α) *
          phi2 (le_of_lt hl) mN ε (pi t) x u ξv.1 ξv.2) =
      (1 / 2 : ℝ) * ∑ α : Fin 3, ∫ uξv : Space3 × (Space3 × Space3),
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.2.2 α *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2 := by
    have hp_sum : Integrable (fun uξv : Space3 × (Space3 × Space3) ↦ ∑ α : Fin 3,
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * ((1 / 2 : ℝ) * uξv.2.2 α) *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) volume :=
      integrable_finsetSum Finset.univ fun α _ ↦
        ((hInt_vir_v1 α).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun uξv ↦ by ring)
    rw [← integral_space3_triple_eq _ hp_sum,
      integral_finsetSum (f := fun α uξv ↦
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * ((1 / 2 : ℝ) * uξv.2.2 α) *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2)
        Finset.univ fun α _ ↦
          ((hInt_vir_v1 α).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun uξv ↦ by ring),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun uξv ↦ by ring)
  rw [hdt_pot.deriv]; simp_rw [hdx_val, ← Finset.mul_sum, hvir_eq]
  have heps_mul : ε * ((∫ uξv : Space3 × (Space3 × Space3), A_t uξv) +
        ∑ α : Fin 3, ∫ uξv : Space3 × (Space3 × Space3), A_x α uξv) =
      ∑ α : Fin 3, ∫ uξv : Space3 × (Space3 × Space3),
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.2.2 α *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2 := by
    linarith
  have hdiv := congrArg ((K / (2 * D * ε)) * ·) heps_mul
  have hl_simp : (K / (2 * D * ε)) * (ε * ((∫ uξv : Space3 × (Space3 × Space3), A_t uξv) +
        ∑ α : Fin 3, ∫ uξv : Space3 × (Space3 × Space3), A_x α uξv)) =
      (K / (2 * D)) * (∫ uξv : Space3 × (Space3 × Space3), A_t uξv) +
        (K / (2 * D)) * ∑ α : Fin 3, ∫ uξv : Space3 × (Space3 × Space3), A_x α uξv := by
    field_simp [hε.ne', hD]
  have hr_simp : (K / (2 * D * ε)) * ∑ α : Fin 3, ∫ uξv : Space3 × (Space3 × Space3),
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.2.2 α *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2 =
      (K / (D * ε)) * ((1 / 2 : ℝ) * ∑ α : Fin 3, ∫ uξv : Space3 × (Space3 × Space3),
        Φ' ‖uξv.2.1‖ * (uξv.2.1 α / ‖uξv.2.1‖) * uξv.2.2 α *
          phi2 (le_of_lt hl) mN ε (pi t) x uξv.1 uξv.2.1 uξv.2.2) := by
    ring
  dsimp only [A_t, A_x] at hl_simp
  rw [← hl_simp, ← hr_simp, hdiv]

end

end Papers.arxiv_2608_10612
