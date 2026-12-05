module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karolína Sehnalová, "On the Peak
   Estimation of Scalar Polynomial Systems via Integrability", arXiv:2610.26132,
   https://arxiv.org/abs/2610.26132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2610_26132.AngleFlow

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.ODE.SmoothParameter

/-!
# Smooth Angle Chart and Extended Artificial-Time Flow

This module constructs the `C^∞` angle-coordinate chart between `[0, T] × [-π / 2, π / 2]` and
`𝒦 = [0, T] × ℬ_q`, extends the artificial-time vector field smoothly with compact angular
support, establishes global `C^∞` existence, uniqueness, non-return, and uniform finite exit
time (`eq:superposition_uniform_exit`), and proves injectivity and invertibility of the
Fréchet derivative along characteristics (`prop:compactified_superposition`).

## Main declarations

- `Papers.«arxiv-2610.26132».angleChartMap`, `Papers.«arxiv-2610.26132».angleChartInv`,
  `Papers.«arxiv-2610.26132».hasDerivAt_angleChartMap_of_artODE`:
  chart between `[0, T] × [-π / 2, π / 2]` and `compactSpaceTime q T`, and ODE pushforward.
- `Papers.«arxiv-2610.26132».angleCutoff`, `Papers.«arxiv-2610.26132».extArtField`,
  `Papers.«arxiv-2610.26132».artFlow`, `Papers.«arxiv-2610.26132».contDiff_artFlow`:
  smooth cutoff, extended artificial-time vector field, and global `C^∞` flow.
- `Papers.«arxiv-2610.26132».artFlow_nonreturn`,
  `Papers.«arxiv-2610.26132».exists_uniform_exit_time`,
  `Papers.«arxiv-2610.26132».artFlow_characteristic_injective`,
  `Papers.«arxiv-2610.26132».artFlow_characteristic_fderiv_bijective`:
  non-return, uniform exit time, and characteristic diffeomorphism properties.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2610.26132`, Section 4,
`\label{eq:compactified_artificial_time_system}` through `\label{eq:superposition_uniform_exit}`
and characteristic coordinates in Proposition 1 `\label{prop:compactified_superposition}`).
-/

public section

open Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff

namespace Papers.arxiv_2610_26132

/-! ### Smooth Angle-Coordinate Chart on `𝒦 = [0, T] × ℬ_q` -/

/-- Smooth coordinate chart mapping `[0, T] × [-π / 2, π / 2]` onto `𝒦 = [0, T] × ℬ_q`. -/
noncomputable def angleChartMap (q : ℕ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, angleParam q p.2)

/-- Definitional formula for `angleChartMap`. -/
theorem angleChartMap_def (q : ℕ) (p : ℝ × ℝ) :
    angleChartMap q p = (p.1, angleParam q p.2) := by
  unfold angleChartMap; rfl

/-- First coordinate of `angleChartMap`. -/
@[simp] theorem angleChartMap_fst (q : ℕ) (p : ℝ × ℝ) :
    (angleChartMap q p).1 = p.1 := by
  unfold angleChartMap; rfl

/-- Second coordinate of `angleChartMap`. -/
@[simp] theorem angleChartMap_snd (q : ℕ) (p : ℝ × ℝ) :
    (angleChartMap q p).2 = angleParam q p.2 := by
  unfold angleChartMap; rfl

/-- Measurable inverse chart mapping `𝒦 = [0, T] × ℬ_q` onto `[0, T] × [-π / 2, π / 2]`. -/
noncomputable def angleChartInv (Y : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (Y.1, angleOfPoint Y.2)

/-- Definitional formula for `angleChartInv`. -/
theorem angleChartInv_def (Y : ℝ × ℝ × ℝ) :
    angleChartInv Y = (Y.1, angleOfPoint Y.2) := by
  unfold angleChartInv; rfl

/-- First coordinate of `angleChartInv`. -/
@[simp] theorem angleChartInv_fst (Y : ℝ × ℝ × ℝ) :
    (angleChartInv Y).1 = Y.1 := by
  unfold angleChartInv; rfl

/-- Second coordinate of `angleChartInv`. -/
@[simp] theorem angleChartInv_snd (Y : ℝ × ℝ × ℝ) :
    (angleChartInv Y).2 = angleOfPoint Y.2 := by
  unfold angleChartInv; rfl

/-- Smoothness of `angleChartMap`. -/
theorem contDiff_angleChartMap {q : ℕ} (hq : Even q) (hq0 : 0 < q) :
    ContDiff ℝ ∞ (angleChartMap q) := by
  unfold angleChartMap
  exact contDiff_fst.prodMk (((contDiff_angleParam hq hq0).of_le le_top).comp contDiff_snd)

/-- Right inverse property `angleChartMap q (angleChartInv Y) = Y` on `compactSpaceTime q T`. -/
theorem angleChartMap_angleChartInv {q : ℕ} (hq : Even q) (hq0 : 0 < q) {T : ℝ}
    {Y : ℝ × ℝ × ℝ} (hY : Y ∈ compactSpaceTime q T) :
    angleChartMap q (angleChartInv Y) = Y := by
  rw [mem_compactSpaceTime_iff] at hY
  ext <;> simp [angleChartMap, angleChartInv, angleParam_angleOfPoint hq hq0 hY.2]

/-- Left inverse property `angleChartInv (angleChartMap q p) = p` on `[0, T] × [-π / 2, π / 2]`. -/
theorem angleChartInv_angleChartMap {q : ℕ} (hq : Even q) (hq0 : 0 < q) {T : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    angleChartInv (angleChartMap q p) = p := by
  ext <;> simp [angleChartMap, angleChartInv, angleOfPoint_angleParam hq hq0 hp.2]

/-- `angleChartMap q` maps `[0, T] × [-π / 2, π / 2]` into `compactSpaceTime q T`. -/
theorem angleChartMap_mem_compactSpaceTime {q : ℕ} (hq : Even q) (hq0 : 0 < q) {T : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    angleChartMap q p ∈ compactSpaceTime q T := by
  rw [mem_compactSpaceTime_iff]
  exact ⟨hp.1, angleParam_mem_compactStateSpace hq hq0 hp.2⟩

/-- `angleChartInv` maps `compactSpaceTime q T` into `[0, T] × [-π / 2, π / 2]`. -/
theorem angleChartInv_mem {q : ℕ} {T : ℝ} {Y : ℝ × ℝ × ℝ} (hY : Y ∈ compactSpaceTime q T) :
    angleChartInv Y ∈ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [mem_compactSpaceTime_iff] at hY
  exact ⟨hY.1, angleOfPoint_mem_Icc Y.2⟩

/-- Borel measurability of `angleChartInv`. -/
theorem measurable_angleChartInv : Measurable angleChartInv := by
  have h1 : Measurable (fun p : ℝ × ℝ ↦ angleOfPoint p) := by
    have heq : (fun p : ℝ × ℝ ↦ angleOfPoint p) =
        fun p ↦ if 0 < p.2 then Real.arctan (p.1 / p.2)
          else if 0 ≤ p.1 then Real.pi / 2 else -(Real.pi / 2) := funext fun _ ↦ rfl
    rw [heq]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (Real.continuous_arctan.measurable.comp (measurable_fst.div measurable_snd)) ?_
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      measurable_const measurable_const
  exact measurable_fst.prodMk (h1.comp measurable_snd)

/-- Pushforward of the artificial-time angle ODE along `angleChartMap q` solves
`eq:compactified_artificial_time_system`. -/
theorem hasDerivAt_angleChartMap_of_artODE (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {t α : ℝ → ℝ} {θ : ℝ}
    (ht : HasDerivAt t ((angleParam q (α θ)).2 ^ integrabilityExponent f.natDegree) θ)
    (hα : HasDerivAt α (angularVelocity f q (α θ)) θ) :
    HasDerivAt (fun s ↦ angleChartMap q (t s, α s))
      ((angleParam q (α θ)).2 ^ integrabilityExponent f.natDegree,
       MvPolynomial.eval ![(angleParam q (α θ)).1, (angleParam q (α θ)).2]
         (compactVectorFieldZ f q),
       MvPolynomial.eval ![(angleParam q (α θ)).1, (angleParam q (α θ)).2]
         (compactVectorFieldW f q)) θ := by
  have hZ_cd : ContDiff ℝ ⊤ (fun r ↦ (angleParam q r).1) :=
    contDiff_fst.comp (contDiff_angleParam hq hq0)
  have hW_cd : ContDiff ℝ ⊤ (fun r ↦ (angleParam q r).2) :=
    contDiff_snd.comp (contDiff_angleParam hq hq0)
  have hZ_d : HasDerivAt (fun r ↦ (angleParam q r).1)
      (deriv (fun r ↦ (angleParam q r).1) (α θ)) (α θ) :=
    ((hZ_cd.differentiable (by decide)).differentiableAt).hasDerivAt
  have hW_d : HasDerivAt (fun r ↦ (angleParam q r).2)
      (deriv (fun r ↦ (angleParam q r).2) (α θ)) (α θ) :=
    ((hW_cd.differentiable (by decide)).differentiableAt).hasDerivAt
  obtain ⟨hvZ, hvW⟩ := angleParam_vectorField_eq f hq hq0 (α θ)
  have hcompZ := (hZ_d.comp θ hα).congr_deriv hvZ
  have hcompW := (hW_d.comp θ hα).congr_deriv hvW
  exact ht.prodMk (hcompZ.prodMk hcompW)

/-! ### Smooth Cutoff and Compactly Supported Extended Vector Field -/

private lemma exists_angleCutoff :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ α, 0 ≤ ψ α ∧ ψ α ≤ 1) ∧
      (∀ α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ψ α = 1) ∧
      (∀ α, Real.pi / 2 + 1 ≤ |α| → ψ α = 0) := by
  have hsub : Icc (-(Real.pi / 2)) (Real.pi / 2) ⊆
      Ioo (-(Real.pi / 2 + 1)) (Real.pi / 2 + 1) :=
    fun α hα ↦ ⟨by linarith [hα.1], by linarith [hα.2]⟩
  obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, -, hψ_tsupp⟩ :=
    isCompact_Icc.exists_contDiff_cutoff isOpen_Ioo hsub
  refine ⟨ψ, hψ_cd, fun α ↦ hψ_rng ⟨α, rfl⟩,
    fun α hα ↦ interior_subset (hψ_one hα), fun α hα ↦ ?_⟩
  by_contra hne
  have hmem : α ∈ Ioo (-(Real.pi / 2 + 1)) (Real.pi / 2 + 1) :=
    hψ_tsupp (subset_tsupport ψ (Function.mem_support.mpr hne))
  have habs : |α| < Real.pi / 2 + 1 := abs_lt.mpr ⟨by linarith [hmem.1], hmem.2⟩
  linarith

/-- Smooth cutoff equal to `1` on `[-π / 2, π / 2]` and `0` outside `(-π / 2 - 1, π / 2 + 1)`. -/
noncomputable def angleCutoff : ℝ → ℝ :=
  exists_angleCutoff.choose

/-- Smoothness of `angleCutoff`. -/
theorem contDiff_angleCutoff : ContDiff ℝ ∞ angleCutoff :=
  exists_angleCutoff.choose_spec.1

/-- `angleCutoff` takes values in `[0, 1]`. -/
theorem angleCutoff_mem_Icc (α : ℝ) : 0 ≤ angleCutoff α ∧ angleCutoff α ≤ 1 :=
  exists_angleCutoff.choose_spec.2.1 α

/-- `angleCutoff` equals `1` on `[-π / 2, π / 2]`. -/
theorem angleCutoff_eq_one {α : ℝ} (hα : α ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    angleCutoff α = 1 :=
  exists_angleCutoff.choose_spec.2.2.1 α hα

/-- `angleCutoff` vanishes when `|α| ≥ π / 2 + 1`. -/
theorem angleCutoff_eq_zero {α : ℝ} (hα : Real.pi / 2 + 1 ≤ |α|) :
    angleCutoff α = 0 :=
  exists_angleCutoff.choose_spec.2.2.2 α hα

/-- Smooth compactly supported extension of the artificial-time vector field on `ℝ × ℝ`. -/
noncomputable def extArtField (f : ℝ[X]) (q : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (angleCutoff p.2 * (angleParam q p.2).2 ^ integrabilityExponent f.natDegree,
   angleCutoff p.2 * angularVelocity f q p.2)

/-- Definitional formula for `extArtField`. -/
theorem extArtField_def (f : ℝ[X]) (q : ℕ) (p : ℝ × ℝ) :
    extArtField f q p =
      (angleCutoff p.2 * (angleParam q p.2).2 ^ integrabilityExponent f.natDegree,
       angleCutoff p.2 * angularVelocity f q p.2) := by
  unfold extArtField; rfl

/-- First component of `extArtField`. -/
@[simp] theorem extArtField_fst (f : ℝ[X]) (q : ℕ) (p : ℝ × ℝ) :
    (extArtField f q p).1 =
      angleCutoff p.2 * (angleParam q p.2).2 ^ integrabilityExponent f.natDegree := by
  unfold extArtField; rfl

/-- Second component of `extArtField`. -/
@[simp] theorem extArtField_snd (f : ℝ[X]) (q : ℕ) (p : ℝ × ℝ) :
    (extArtField f q p).2 = angleCutoff p.2 * angularVelocity f q p.2 := by
  unfold extArtField; rfl

/-- Smoothness of `extArtField`. -/
theorem contDiff_extArtField (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q) :
    ContDiff ℝ ∞ (extArtField f q) := by
  unfold extArtField
  have hcut : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ angleCutoff p.2) :=
    contDiff_angleCutoff.comp contDiff_snd
  have hW : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (angleParam q p.2).2) :=
    ((contDiff_snd.comp (contDiff_angleParam hq hq0)).of_le le_top).comp contDiff_snd
  have hG : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ angularVelocity f q p.2) :=
    ((contDiff_angularVelocity f hq hq0).of_le le_top).comp contDiff_snd
  exact (hcut.mul (hW.pow _)).prodMk (hcut.mul hG)

private lemma extArtField_bounded (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, ‖extArtField f q p‖ ≤ M := by
  let R := Real.pi / 2 + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hcont : Continuous (fun α : ℝ ↦ ‖extArtField f q (0, α)‖) :=
    ((contDiff_extArtField f hq hq0).continuous.comp (continuous_const.prodMk continuous_id)).norm
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R) (b := R)).image_of_continuousOn
    hcont.continuousOn |>.bddAbove
  refine ⟨max M₀ 0, le_max_right _ _, fun p ↦ ?_⟩
  have heq : extArtField f q p = extArtField f q (0, p.2) := rfl
  rw [heq]
  by_cases hmem : p.2 ∈ Icc (-R) R
  · exact (hM₀ ⟨p.2, hmem, rfl⟩).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at hmem
    have habs : R ≤ |p.2| := by
      rcases hmem with hlt | hgt
      · have hneg : p.2 < 0 := hlt.trans (neg_lt_zero.mpr hR_pos)
        rw [abs_of_neg hneg]; linarith
      · have hpos : 0 < p.2 := hR_pos.trans hgt
        rw [abs_of_pos hpos]; linarith
    have hzero : extArtField f q (0, p.2) = 0 := by
      simp [extArtField, angleCutoff_eq_zero habs]
    rw [hzero, norm_zero]
    exact le_max_right _ _

/-! ### Global Existence, Uniqueness, and `C^∞` Flow for Bounded Smooth Fields -/

private lemma mvt_sub_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Icc a b, f' x ≤ C) :
    f b - f a ≤ C * (b - a) :=
  (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
    (fun x hx ↦ (hf x hx).differentiableAt.continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf x (interior_subset hx)).deriv]; exact hb x (interior_subset hx))
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab

private lemma hasDerivAt_comp_real {γ : ℝ → ℝ × ℝ} {γ' : ℝ × ℝ} {h : ℝ → ℝ} {h' x : ℝ}
    (hh : HasDerivAt h h' x) (hγ : HasDerivAt γ γ' (h x)) :
    HasDerivAt (fun s ↦ γ (h s)) (h' • γ') x := by
  convert hγ.scomp x hh using 1
  ext t <;> rfl

private lemma ode_unique_global {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ ∞ V)
    {γ₁ γ₂ : ℝ → ℝ × ℝ} (h0 : γ₁ 0 = γ₂ 0)
    (hγ₁ : ∀ θ, HasDerivAt γ₁ (V (γ₁ θ)) θ)
    (hγ₂ : ∀ θ, HasDerivAt γ₂ (V (γ₂ θ)) θ) :
    ∀ θ, γ₁ θ = γ₂ θ := by
  obtain ⟨_, _, -, -, -, -, -, huniq_open, -, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ
      (hV.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn (mem_univ (γ₁ 0))
  have h1 := huniq_open univ γ₁ isOpen_univ ordConnected_univ (mem_univ 0) rfl
    (fun θ _ ↦ ⟨mem_univ _, hγ₁ θ⟩)
  have h2 := huniq_open univ γ₂ isOpen_univ ordConnected_univ (mem_univ 0) h0.symm
    (fun θ _ ↦ ⟨mem_univ _, hγ₂ θ⟩)
  intro θ
  exact (h1.2 (mem_univ θ)).trans (h2.2 (mem_univ θ)).symm

private lemma ode_forward_global_of_bounded {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ ∞ V)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖V x‖ ≤ M) (p : ℝ × ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, γ 0 = p ∧ ∀ θ ∈ Ici (0 : ℝ), HasDerivAt γ (V (γ θ)) θ := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ
      (hV.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn (mem_univ p)
  have hunb : ¬ BddAbove J := by
    intro hbdd
    have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    have hb_pos : 0 < sSup J :=
      lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
    have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
      obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
      exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
    have hball_mem : ∀ t ∈ Ico 0 (sSup J), γ t ∈ Metric.closedBall p (M * sSup J) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_eq_norm, ← hγ0]
      have hIcc_sub : Icc 0 t ⊆ J := fun s hs ↦ hIco_sub ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have hmv := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ (hγ_sol s (hIcc_sub hs)).2.hasDerivWithinAt)
        (fun s _ ↦ hM (γ s)) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmv
      exact hmv.trans (mul_le_mul_of_nonneg_left ht.2.le hM0)
    obtain ⟨t, ht1, ht2⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
        (hescape hbdd _ (isCompact_closedBall p (M * sSup J)) (subset_univ _))).exists
    exact ht2 (hball_mem t ⟨ht1.1.le, ht1.2⟩)
  refine ⟨γ, hγ0, fun θ hθ ↦ ?_⟩
  obtain ⟨s, hs, hθs⟩ := not_bddAbove_iff.mp hunb θ
  exact (hγ_sol θ (hJ_ord.out h0J hs ⟨hθ, hθs.le⟩)).2

private lemma exists_global_ode_flow {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ ∞ V)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, ‖V x‖ ≤ M) :
    ∃ Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ),
      (∀ p, Φ 0 p = p) ∧
      (∀ θ p, HasDerivAt (fun s ↦ Φ s p) (V (Φ θ p)) θ) ∧
      (∀ θ₁ θ₂ p, Φ (θ₁ + θ₂) p = Φ θ₁ (Φ θ₂ p)) := by
  have hpos : ∀ p, ∃ γ : ℝ → ℝ × ℝ, γ 0 = p ∧ ∀ θ ∈ Ici (0 : ℝ), HasDerivAt γ (V (γ θ)) θ :=
    ode_forward_global_of_bounded hV hM0 hM
  have hneg : ∀ p, ∃ γ : ℝ → ℝ × ℝ, γ 0 = p ∧ ∀ θ ∈ Ici (0 : ℝ), HasDerivAt γ (-V (γ θ)) θ :=
    ode_forward_global_of_bounded hV.neg hM0 (fun x ↦ by rw [norm_neg]; exact hM x)
  let Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun θ p ↦
    if 0 ≤ θ then (hpos p).choose θ else (hneg p).choose (-θ)
  have hΦ0 : ∀ p, Φ 0 p = p := fun p ↦ by
    dsimp [Φ]; rw [ite_eq_left le_rfl]; exact (hpos p).choose_spec.1
  have hΦ_deriv : ∀ θ p, HasDerivAt (fun s ↦ Φ s p) (V (Φ θ p)) θ := by
    intro θ p
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · have hev : (fun s ↦ Φ s p) =ᶠ[𝓝 θ] (fun s ↦ (hneg p).choose (-s)) := by
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 0)
        dsimp [Φ]; exact ite_eq_right (not_le.mpr hs)
      have hd : HasDerivAt (fun s ↦ (hneg p).choose (-s)) (V ((hneg p).choose (-θ))) θ := by
        have h1 := (hneg p).choose_spec.2 (-θ) (neg_nonneg.mpr hlt.le)
        have h2 := h1.scomp θ (hasDerivAt_id θ).neg
        exact h2.congr_deriv (by simp)
      have hval : Φ θ p = (hneg p).choose (-θ) := by
        dsimp [Φ]; exact ite_eq_right (not_le.mpr hlt)
      rw [hval]
      exact hd.congr_of_eventuallyEq hev
    · have h1 := (hpos p).choose_spec.2 0 le_rfl
      have h2 := (hneg p).choose_spec.2 0 le_rfl
      have h0p : (hpos p).choose 0 = p := (hpos p).choose_spec.1
      have h0n : (hneg p).choose 0 = p := (hneg p).choose_spec.1
      rw [hasDerivAt_iff_tendsto_slope, hΦ0, tendsto_iff_forall_eventually_mem]
      intro W hW
      have hlt_lim : Tendsto (fun s ↦ (s - 0)⁻¹ • ((hneg p).choose (-s) - p))
          (𝓝[<] 0) (𝓝 (V p)) := by
        have hd0 : HasDerivAt (fun s ↦ (hneg p).choose (-s)) (V p) 0 := by
          have h2' : HasDerivAt (fun t ↦ (hneg p).choose t) (-V p) (-0) := by
            convert h2 using 1 <;> simp [h0n]
          have hcomp : HasDerivAt (fun s ↦ (hneg p).choose (-s)) ((-1 : ℝ) • (-V p)) 0 :=
            HasDerivAt.scomp (0 : ℝ) h2' (hasDerivAt_id (0 : ℝ)).neg
          simpa [neg_one_smul, neg_neg] using hcomp
        have hs0 := (hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
          (nhdsWithin_mono 0 fun s (hs : s ∈ Iio 0) ↦ ne_of_lt hs)
        refine hs0.congr fun s ↦ ?_
        rw [slope_def_module, show (-0 : ℝ) = 0 by ring, h0n, sub_zero]
      have hgt_lim : Tendsto (fun s ↦ (s - 0)⁻¹ • ((hpos p).choose s - p))
          (𝓝[>] 0) (𝓝 (V p)) := by
        have h1' : HasDerivAt (hpos p).choose (V p) 0 := by simpa [h0p] using h1
        have hs0 := (hasDerivAt_iff_tendsto_slope.mp h1').mono_left
          (nhdsWithin_mono 0 fun s (hs : s ∈ Ioi 0) ↦ ne_of_gt hs)
        refine hs0.congr fun s ↦ ?_
        rw [slope_def_module, h0p, sub_zero]
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp (hlt_lim hW)
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp (hgt_lim hW)
      refine mem_nhdsWithin.mpr ⟨Metric.ball 0 (min δ₁ δ₂), Metric.isOpen_ball,
        Metric.mem_ball_self (lt_min hδ₁ hδ₂), fun s hs ↦ ?_⟩
      change slope (fun r ↦ Φ r p) 0 s ∈ W
      rw [slope_def_module, hΦ0]
      rcases lt_trichotomy s 0 with hslt | rfl | hsgt
      · have hstep := hball₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hs.1, hslt⟩
        dsimp only [Φ]
        rw [ite_eq_right (not_le.mpr hslt)]
        exact hstep
      · exact absurd rfl hs.2
      · have hstep := hball₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hs.1, hsgt⟩
        dsimp only [Φ]
        rw [ite_eq_left hsgt.le]
        exact hstep
    · have hev : (fun s ↦ Φ s p) =ᶠ[𝓝 θ] (fun s ↦ (hpos p).choose s) := by
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : 0 < s)
        dsimp [Φ]; exact ite_eq_left hs.le
      have hval : Φ θ p = (hpos p).choose θ := by
        dsimp [Φ]; exact ite_eq_left hgt.le
      rw [hval]
      exact ((hpos p).choose_spec.2 θ hgt.le).congr_of_eventuallyEq hev
  refine ⟨Φ, hΦ0, hΦ_deriv, fun θ₁ θ₂ p ↦ ?_⟩
  exact ode_unique_global hV (γ₁ := fun s ↦ Φ (s + θ₂) p) (γ₂ := fun s ↦ Φ s (Φ θ₂ p))
    (by simp [hΦ0])
    (fun s ↦ by
      have hg : HasDerivAt (fun y : ℝ ↦ y + θ₂) 1 s := (hasDerivAt_id s).add_const θ₂
      simpa using hasDerivAt_comp_real hg (hΦ_deriv (s + θ₂) p))
    (fun s ↦ hΦ_deriv s (Φ θ₂ p)) θ₁

private lemma lipschitzOn_closedBall_of_contDiff {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ ∞ V)
    (R : ℝ) : ∃ K : NNReal, LipschitzOnWith K V (Metric.closedBall 0 R) := by
  have hf_cont : Continuous (fun x : ℝ × ℝ ↦ ‖fderiv ℝ V x‖₊) :=
    (hV.continuous_fderiv (by simp)).nnNorm
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).image_of_continuousOn
    hf_cont.continuousOn |>.bddAbove
  refine ⟨max K 0, (convex_closedBall (0 : ℝ × ℝ) R).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x _ ↦ (hV.differentiable (by simp)).differentiableAt)
    (fun x hx ↦ (hK ⟨x, hx, rfl⟩).trans (le_max_left _ _))⟩

private lemma radialProj_lipschitz {R : ℝ} (hR : 0 < R) :
    LipschitzWith 2 (fun z : ℝ × ℝ ↦ if ‖z‖ ≤ R then z else (R / ‖z‖) • z) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · split_ifs; linarith [norm_nonneg (x - y)]
  · have hy_pos : 0 < ‖y‖ := by linarith
    split_ifs
    calc ‖x - (R / ‖y‖) • y‖
        = ‖(x - y) + (1 - R / ‖y‖) • y‖ := by congr 1; rw [sub_smul, one_smul]; abel
      _ ≤ ‖x - y‖ + ‖(1 - R / ‖y‖) • y‖ := norm_add_le _ _
      _ = ‖x - y‖ + (‖y‖ - R) := by
          rw [norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hy_pos).mpr (le_of_not_ge hy))),
            sub_mul, one_mul, div_mul_cancel₀ _ hy_pos.ne']
      _ ≤ ‖x - y‖ + (‖y‖ - ‖x‖) := by linarith
      _ ≤ ‖x - y‖ + ‖y - x‖ := by linarith [norm_sub_norm_le y x]
      _ = 2 * ‖x - y‖ := by rw [norm_sub_rev]; ring
  · have hx_pos : 0 < ‖x‖ := by linarith
    split_ifs
    calc ‖(R / ‖x‖) • x - y‖
        = ‖(x - y) - (1 - R / ‖x‖) • x‖ := by congr 1; rw [sub_smul, one_smul]; abel
      _ ≤ ‖x - y‖ + ‖(1 - R / ‖x‖) • x‖ := norm_sub_le _ _
      _ = ‖x - y‖ + (‖x‖ - R) := by
          rw [norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hx_pos).mpr (le_of_not_ge hx))),
            sub_mul, one_mul, div_mul_cancel₀ _ hx_pos.ne']
      _ ≤ ‖x - y‖ + (‖x‖ - ‖y‖) := by linarith
      _ ≤ ‖x - y‖ + ‖x - y‖ := by linarith [norm_sub_norm_le x y]
      _ = 2 * ‖x - y‖ := by ring
  · have hx_pos : 0 < ‖x‖ := by linarith
    have hy_pos : 0 < ‖y‖ := by linarith
    split_ifs
    have hsplit : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + (R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y := by
      ext <;> simp <;> field_simp [hx_pos.ne', hy_pos.ne'] <;> ring
    calc ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖
        ≤ ‖(R / ‖x‖) • (x - y)‖ + ‖(R * (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = (R / ‖x‖) * ‖x - y‖ + (R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖)) * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hx_pos.le),
            Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hR, abs_of_pos (mul_pos hx_pos hy_pos)]
      _ ≤ 1 * ‖x - y‖ + (1 * ‖y - x‖) := by
          have h1 : R / ‖x‖ ≤ 1 := (div_le_one hx_pos).mpr (le_of_not_ge hx)
          have h2 : (R * |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖)) * ‖y‖ = (R / ‖x‖) * |‖y‖ - ‖x‖| := by
            field_simp [hx_pos.ne', hy_pos.ne']
          rw [h2]; gcongr; exact abs_norm_sub_norm_le y x
      _ = 2 * ‖x - y‖ := by rw [norm_sub_rev]; ring

private lemma contDiffOn_zero_nhds_global_ode_flow {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ ∞ V)
    {Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hΦ0 : ∀ p, Φ 0 p = p)
    (hΦ_deriv : ∀ θ p, HasDerivAt (fun s ↦ Φ s p) (V (Φ θ p)) θ)
    (x₀ : ℝ × ℝ) :
    ∃ U : Set (ℝ × (ℝ × ℝ)), IsOpen U ∧ (0, x₀) ∈ U ∧
      ContDiffOn ℝ ∞ (fun u : ℝ × (ℝ × ℝ) ↦ Φ u.1 u.2) U := by
  let g : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ q.1.1 • V (q.1.2 + q.2)
  have hg : ContDiff ℝ ∞ g := by
    unfold g
    exact (contDiff_fst.comp contDiff_fst).smul
      (hV.comp ((contDiff_snd.comp contDiff_fst).add contDiff_snd))
  have hg' : ContDiffOn ℝ (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) g univ := by
    have heq : (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) = ∞ := by simp [top_add]
    rw [heq]
    exact hg.contDiffOn
  have hzero : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), g ((0, x₀), z) = 0 :=
    Filter.Eventually.of_forall fun z ↦ by simp [g]
  obtain ⟨γ, U, hU, hp₀U, hγU, -, hprop⟩ :=
    ODE.exists_contDiffOn_picard_solution (n := (⊤ : ℕ∞)) g (0, x₀) 0 isOpen_univ (mem_univ _)
      hg' hzero
  have heq_on : EqOn (fun u : ℝ × (ℝ × ℝ) ↦ Φ u.1 u.2)
      (fun u : ℝ × (ℝ × ℝ) ↦ u.2 + γ u ⟨1, zero_le_one, le_rfl⟩) U := by
    intro u hu
    obtain ⟨-, hpicard, -, -⟩ := hprop u hu
    let ψ : ℝ → ℝ × ℝ := fun r ↦ u.2 + γ u (projIcc 0 1 zero_le_one r)
    let η : ℝ → ℝ × ℝ := fun r ↦ Φ (r * u.1) u.2
    have hψ_cont : Continuous ψ := by unfold ψ; fun_prop
    have hη_deriv_all : ∀ r : ℝ, HasDerivAt η (u.1 • V (η r)) r := fun r ↦ by
      have hg_d : HasDerivAt (fun x : ℝ ↦ x * u.1) (1 * u.1) r := (hasDerivAt_id r).mul_const u.1
      simpa [η] using hasDerivAt_comp_real hg_d (hΦ_deriv (r * u.1) u.2)
    have hη_cont : Continuous η :=
      continuous_iff_continuousAt.mpr fun r ↦ (hη_deriv_all r).continuousAt
    have hψ_int : EqOn ψ (fun r ↦ u.2 + ∫ s in (0 : ℝ)..r, u.1 • V (ψ s)) (Icc 0 1) := by
      intro r hr
      dsimp [ψ, g]
      rw [projIcc_of_mem zero_le_one hr, hpicard ⟨r, hr⟩, zero_add]
    have hψ_deriv : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivWithinAt ψ (u.1 • V (ψ r)) (Ici r) r := by
      intro r hr
      have hint : HasDerivAt (fun t ↦ u.2 + ∫ s in (0 : ℝ)..t, u.1 • V (ψ s))
          (u.1 • V (ψ r)) r := by
        have hc : Continuous (fun s ↦ u.1 • V (ψ s)) :=
          (hV.continuous.comp hψ_cont).const_smul u.1
        exact (hc.integral_hasStrictDerivAt 0 r).hasDerivAt.const_add u.2
      exact hint.hasDerivWithinAt.congr_of_eventuallyEq
        ((hψ_int.mono (Icc_subset_Icc_left hr.1)).eventuallyEq_of_mem (Icc_mem_nhdsGE hr.2))
        (hψ_int ⟨hr.1, hr.2.le⟩)
    have hη_deriv : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivWithinAt η (u.1 • V (η r)) (Ici r) r :=
      fun r _ ↦ (hη_deriv_all r).hasDerivWithinAt
    obtain ⟨M₁, hM₁⟩ :=
      (isCompact_Icc.image_of_continuousOn hψ_cont.norm.continuousOn).bddAbove
    obtain ⟨M₂, hM₂⟩ :=
      (isCompact_Icc.image_of_continuousOn hη_cont.norm.continuousOn).bddAbove
    let R : ℝ := max (max M₁ M₂) 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨KV, hKV⟩ := lipschitzOn_closedBall_of_contDiff hV R
    let π : ℝ × ℝ → ℝ × ℝ := fun z ↦ if ‖z‖ ≤ R then z else (R / ‖z‖) • z
    have hπ_mem : ∀ z, π z ∈ Metric.closedBall (0 : ℝ × ℝ) R := fun z ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [π]; split_ifs with hz
      · exact hz
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le (norm_nonneg z)),
          div_mul_cancel₀ _ (by linarith [norm_nonneg z])]
    have hπ_eq : ∀ z, ‖z‖ ≤ R → π z = z := fun z hz ↦ by dsimp [π]; split_ifs; rfl
    let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ z ↦ u.1 • V (π z)
    have hv_lip : ∀ t, LipschitzWith (‖u.1‖₊ * (KV * 2)) (v t) := fun _ ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        have h1 : dist (u.1 • V (π x)) (u.1 • V (π y)) ≤
            ‖u.1‖₊ * dist (V (π x)) (V (π y)) := by
          rw [dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]; rfl
        have h2 := hKV.dist_le_mul (π x) (hπ_mem x) (π y) (hπ_mem y)
        have h3 := (radialProj_lipschitz hR).dist_le_mul x y
        push_cast at h2 h3 ⊢
        calc dist (u.1 • V (π x)) (u.1 • V (π y))
            ≤ ‖u.1‖ * dist (V (π x)) (V (π y)) := h1
          _ ≤ ‖u.1‖ * (KV * dist (π x) (π y)) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ ≤ ‖u.1‖ * (KV * (2 * dist x y)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 KV.coe_nonneg)
                (norm_nonneg _)
          _ = (‖u.1‖ * (KV * 2)) * dist x y := by ring
    have huniq := ODE_solution_unique (a := 0) (b := 1) hv_lip hψ_cont.continuousOn
      (fun r hr ↦ by
        have hnr : ‖ψ r‖ ≤ R := (hM₁ ⟨r, ⟨hr.1, hr.2.le⟩, rfl⟩).trans
          ((le_max_left _ _).trans (le_max_left _ _))
        simpa [v, hπ_eq (ψ r) hnr] using hψ_deriv r hr)
      hη_cont.continuousOn
      (fun r hr ↦ by
        have hnr : ‖η r‖ ≤ R := (hM₂ ⟨r, ⟨hr.1, hr.2.le⟩, rfl⟩).trans
          ((le_max_right _ _).trans (le_max_left _ _))
        simpa [v, hπ_eq (η r) hnr] using hη_deriv r hr)
      (by
        have h0ψ : ψ 0 = u.2 := by rw [hψ_int ⟨le_rfl, zero_le_one⟩]; simp
        have h0η : η 0 = u.2 := by simp [η, hΦ0]
        exact h0ψ.trans h0η.symm)
    have heq1 := huniq ⟨zero_le_one, le_rfl⟩
    have hψ1 : ψ 1 = u.2 + γ u ⟨1, zero_le_one, le_rfl⟩ := by
      dsimp [ψ]; rw [projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩]; rfl
    change Φ u.1 u.2 = u.2 + γ u ⟨1, zero_le_one, le_rfl⟩
    rw [← hψ1, heq1]
    simp [η]
  have hγU' : ContDiffOn ℝ ∞ γ U := by
    have heq : (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) = ∞ := by simp [top_add]
    rwa [← heq]
  let ev1 : C(Icc (0 : ℝ) 1, ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1)
  have hcd : ContDiffOn ℝ ∞ (fun u : ℝ × (ℝ × ℝ) ↦ u.2 + γ u ⟨1, zero_le_one, le_rfl⟩) U :=
    contDiffOn_snd.add (ev1.contDiff.comp_contDiffOn hγU')
  exact ⟨U, hU, hp₀U, hcd.congr (fun _ hu ↦ heq_on hu)⟩

private lemma contDiff_global_ode_flow {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ ∞ V)
    {Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hΦ0 : ∀ p, Φ 0 p = p)
    (hΦ_deriv : ∀ θ p, HasDerivAt (fun s ↦ Φ s p) (V (Φ θ p)) θ)
    (hΦ_add : ∀ θ₁ θ₂ p, Φ (θ₁ + θ₂) p = Φ θ₁ (Φ θ₂ p)) :
    ContDiff ℝ ∞ (fun u : ℝ × ℝ × ℝ ↦ Φ u.1 (u.2.1, u.2.2)) := by
  have hzero : ∀ y₀ : ℝ × ℝ, ∃ U : Set (ℝ × (ℝ × ℝ)), IsOpen U ∧ (0, y₀) ∈ U ∧
      ContDiffOn ℝ ∞ (fun u : ℝ × (ℝ × ℝ) ↦ Φ u.1 u.2) U :=
    contDiffOn_zero_nhds_global_ode_flow hV hΦ0 hΦ_deriv
  have hstep : ∀ (t₀ : ℝ) (x₀ : ℝ × ℝ), ContDiffAt ℝ ∞ (Φ t₀) x₀ := by
    intro t₀ x₀
    let a := min 0 t₀
    let b := max 0 t₀
    have hab : a ≤ b := min_le_max
    have hcont_seg : Continuous (fun s : ℝ ↦ Φ s x₀) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hΦ_deriv s x₀).continuousAt
    have hopen : ∀ s ∈ Icc a b, ∃ r > 0,
        ∀ τ, |τ| < r → ∀ y ∈ Metric.ball (Φ s x₀) r, ContDiffAt ℝ ∞ (Φ τ) y := by
      intro s _
      obtain ⟨U, hU_open, hU0, hU_cd⟩ := hzero (Φ s x₀)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open (0, Φ s x₀) hU0
      refine ⟨r, hr, fun τ hτ y hy ↦ ?_⟩
      have hmem : (τ, y) ∈ U := hball (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨?_, Metric.mem_ball.mp hy⟩
        simpa [Real.dist_eq] using hτ)
      exact (hU_cd.contDiffAt (hU_open.mem_nhds hmem)).comp y
        (contDiffAt_const.prodMk contDiffAt_id)
    choose r hr_pos hr_prop using hopen
    let cov : ℝ → Set ℝ := fun s₀ ↦
      if hs₀ : s₀ ∈ Icc a b then {s | Φ s x₀ ∈ Metric.ball (Φ s₀ x₀) (r s₀ hs₀ / 2)} else ∅
    have hcov_open : ∀ s₀ ∈ Icc a b, IsOpen (cov s₀) := by
      intro s₀ hs₀; dsimp only [cov]; rw [dite_eq_left hs₀]
      exact Metric.isOpen_ball.preimage hcont_seg
    have hcov_sub : Icc a b ⊆ ⋃ s₀ ∈ Icc a b, cov s₀ := by
      intro s hs; refine mem_iUnion₂.mpr ⟨s, hs, ?_⟩
      dsimp only [cov]; rw [dite_eq_left hs]; exact Metric.mem_ball_self (half_pos (hr_pos s hs))
    obtain ⟨F_set, hF_sub, hF_fin, hF_cov⟩ :=
      isCompact_Icc.elim_finite_subcover_image hcov_open hcov_sub
    let F : Finset ℝ := hF_fin.toFinset
    have hF_mem_sub : ∀ s₀ ∈ F, s₀ ∈ Icc a b := fun s₀ hs₀ ↦ hF_sub (hF_fin.mem_toFinset.mp hs₀)
    have h0_mem : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    have hF_ne : F.Nonempty := by
      obtain ⟨s₀, hs₀F, -⟩ := mem_iUnion₂.mp (hF_cov h0_mem)
      exact ⟨s₀, hF_fin.mem_toFinset.mpr hs₀F⟩
    let r_min : ℝ := F.inf' hF_ne fun s₀ ↦ if hs₀ : s₀ ∈ Icc a b then r s₀ hs₀ / 2 else 1
    have hr_min_pos : 0 < r_min := by
      rw [Finset.lt_inf'_iff]; intro s₀ hs₀F
      have hs₀ := hF_mem_sub s₀ hs₀F
      rw [dite_eq_left hs₀]; exact half_pos (hr_pos s₀ hs₀)
    obtain ⟨N, hN⟩ := exists_nat_gt (|t₀| / r_min)
    have hN_pos : 0 < N := by
      by_contra h0; have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      subst hN0; simp at hN; linarith [div_nonneg (abs_nonneg t₀) hr_min_pos.le]
    let h := t₀ / (N : ℝ)
    have hh_lt : |h| < r_min := by
      dsimp [h]; rw [abs_div, Nat.abs_cast, div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      linarith [(div_lt_iff₀ hr_min_pos).mp hN, mul_comm r_min (N : ℝ)]
    have hind : ∀ k : ℕ, k ≤ N → ContDiffAt ℝ ∞ (Φ ((k : ℝ) * h)) x₀ := by
      intro k hk
      induction k with
      | zero =>
        have heq : Φ ((0 : ℕ) * h) = id := funext fun y ↦ by simp [hΦ0]
        rw [heq]; exact contDiff_id.contDiffAt
      | succ k ih =>
        have hk_le : k ≤ N := Nat.le_of_succ_le hk
        have hs_mem : (k : ℝ) * h ∈ Icc a b := by
          dsimp [h, a, b]
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hkN : (k : ℝ) ≤ N := Nat.cast_le.mpr hk_le
          have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
          rcases le_total 0 t₀ with ht0 | ht0
          · rw [min_eq_left ht0, max_eq_right ht0]
            refine ⟨mul_nonneg hk0 (div_nonneg ht0 hN0.le), ?_⟩
            rw [mul_div_assoc', div_le_iff₀ hN0, mul_comm t₀]
            exact mul_le_mul_of_nonneg_right hkN ht0
          · rw [min_eq_right ht0, max_eq_left ht0]
            refine ⟨?_, mul_nonpos_of_nonneg_of_nonpos hk0
              (div_nonpos_of_nonpos_of_nonneg ht0 hN0.le)⟩
            rw [mul_div_assoc', le_div_iff₀ hN0]; nlinarith
        obtain ⟨s₀, hs₀_set, hs₀_mem⟩ := mem_iUnion₂.mp (hF_cov hs_mem)
        have hs₀F : s₀ ∈ F := hF_fin.mem_toFinset.mpr hs₀_set
        have hs₀ := hF_sub hs₀_set
        dsimp only [cov] at hs₀_mem; rw [dite_eq_left hs₀] at hs₀_mem
        have hr_le : r_min ≤ r s₀ hs₀ / 2 := by
          have hle := Finset.inf'_le (f := fun z ↦
            if hz : z ∈ Icc a b then r z hz / 2 else 1) hs₀F
          rw [dite_eq_left hs₀] at hle; exact hle
        have hstep_cd : ContDiffAt ℝ ∞ (Φ h) (Φ ((k : ℝ) * h) x₀) :=
          hr_prop s₀ hs₀ h (lt_of_lt_of_le hh_lt (by linarith [hr_pos s₀ hs₀])) _
            (Metric.ball_subset_ball (by linarith [hr_pos s₀ hs₀]) hs₀_mem)
        have heq_fn : Φ (((k + 1 : ℕ) : ℝ) * h) = Φ h ∘ Φ ((k : ℝ) * h) :=
          funext fun y ↦ by push_cast; rw [add_mul, one_mul, add_comm, hΦ_add]; rfl
        rw [heq_fn]
        exact hstep_cd.comp x₀ (ih hk_le)
    have hN_eq : (N : ℝ) * h = t₀ := mul_div_cancel₀ t₀ (Nat.cast_ne_zero.mpr hN_pos.ne')
    simpa [hN_eq] using hind N le_rfl
  rw [contDiff_iff_contDiffAt]
  intro u
  let t₀ := u.1
  let x₀ : ℝ × ℝ := (u.2.1, u.2.2)
  obtain ⟨U, hU_open, hU0, hU_cd⟩ := hzero (Φ t₀ x₀)
  have h0_at : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ Φ q.1 q.2) (0, Φ t₀ x₀) :=
    hU_cd.contDiffAt (hU_open.mem_nhds hU0)
  have hmap : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ × ℝ ↦ (v.1 - t₀, Φ t₀ (v.2.1, v.2.2))) u := by
    have hp : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ × ℝ ↦ (v.2.1, v.2.2)) u :=
      ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd)).contDiffAt
    exact (contDiffAt_fst.sub contDiffAt_const).prodMk ((hstep t₀ x₀).comp u hp)
  have heq : (fun v : ℝ × ℝ × ℝ ↦ Φ v.1 (v.2.1, v.2.2)) =
      (fun q : ℝ × (ℝ × ℝ) ↦ Φ q.1 q.2) ∘
        (fun v : ℝ × ℝ × ℝ ↦ (v.1 - t₀, Φ t₀ (v.2.1, v.2.2))) :=
    funext fun v ↦ by dsimp; rw [← hΦ_add, sub_add_cancel]
  rw [heq]
  have h0_at' : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ) ↦ Φ q.1 q.2)
      (u.1 - t₀, Φ t₀ (u.2.1, u.2.2)) := by
    convert h0_at using 1
    exact Prod.ext (sub_self u.1) rfl
  exact h0_at'.comp u hmap

private lemma exists_artFlow_data (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q) :
    ∃ Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ),
      (∀ p, Φ 0 p = p) ∧
      (∀ θ p, HasDerivAt (fun s ↦ Φ s p) (extArtField f q (Φ θ p)) θ) ∧
      (∀ θ₁ θ₂ p, Φ (θ₁ + θ₂) p = Φ θ₁ (Φ θ₂ p)) ∧
      ContDiff ℝ ∞ (fun u : ℝ × ℝ × ℝ ↦ Φ u.1 (u.2.1, u.2.2)) := by
  obtain ⟨M, hM0, hM⟩ := extArtField_bounded f hq hq0
  obtain ⟨Φ, h0, hd, hadd⟩ := exists_global_ode_flow (contDiff_extArtField f hq hq0) hM0 hM
  exact ⟨Φ, h0, hd, hadd, contDiff_global_ode_flow (contDiff_extArtField f hq hq0) h0 hd hadd⟩

/-- Global `C^∞` forward and backward artificial-time flow `Φ_θ(p)` on `ℝ × ℝ`. -/
noncomputable def artFlow (f : ℝ[X]) (q : ℕ) (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if h : Even q ∧ 0 < q then (exists_artFlow_data f h.1 h.2).choose θ p else p

/-- Initial-time identity `artFlow f q 0 p = p`. -/
theorem artFlow_zero (f : ℝ[X]) (q : ℕ) (p : ℝ × ℝ) :
    artFlow f q 0 p = p := by
  unfold artFlow; split_ifs with h
  · exact (exists_artFlow_data f h.1 h.2).choose_spec.1 p
  · rfl

/-- Time derivative of `artFlow f q · p` along `extArtField f q`. -/
theorem hasDerivAt_artFlow (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    (θ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ artFlow f q s p) (extArtField f q (artFlow f q θ p)) θ := by
  have h : Even q ∧ 0 < q := ⟨hq, hq0⟩
  have heq : (fun s ↦ artFlow f q s p) = (fun s ↦ (exists_artFlow_data f hq hq0).choose s p) :=
    funext fun s ↦ by unfold artFlow; rw [dite_eq_left h]
  have heqv : artFlow f q θ p = (exists_artFlow_data f hq hq0).choose θ p := by
    unfold artFlow; rw [dite_eq_left h]
  rw [heq, heqv]; exact (exists_artFlow_data f hq hq0).choose_spec.2.1 θ p

/-- Flow group property `artFlow f q (θ₁ + θ₂) p = artFlow f q θ₁ (artFlow f q θ₂ p)`. -/
theorem artFlow_add (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) :
    artFlow f q (θ₁ + θ₂) p = artFlow f q θ₁ (artFlow f q θ₂ p) := by
  have h : Even q ∧ 0 < q := ⟨hq, hq0⟩
  have heq1 : artFlow f q (θ₁ + θ₂) p = (exists_artFlow_data f hq hq0).choose (θ₁ + θ₂) p := by
    unfold artFlow; rw [dite_eq_left h]
  have heq2 : artFlow f q θ₂ p = (exists_artFlow_data f hq hq0).choose θ₂ p := by
    unfold artFlow; rw [dite_eq_left h]
  have heq3 : artFlow f q θ₁ (artFlow f q θ₂ p) =
      (exists_artFlow_data f hq hq0).choose θ₁ ((exists_artFlow_data f hq hq0).choose θ₂ p) := by
    rw [heq2]
    unfold artFlow; rw [dite_eq_left h]
  rw [heq1, heq3]
  exact (exists_artFlow_data f hq hq0).choose_spec.2.2.1 θ₁ θ₂ p

/-- Joint `C^∞` smoothness of `artFlow` in `(θ, t, α)`. -/
theorem contDiff_artFlow (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q) :
    ContDiff ℝ ∞ (fun u : ℝ × ℝ × ℝ ↦ artFlow f q u.1 (u.2.1, u.2.2)) := by
  have h : Even q ∧ 0 < q := ⟨hq, hq0⟩
  have heq : (fun u : ℝ × ℝ × ℝ ↦ artFlow f q u.1 (u.2.1, u.2.2)) =
      (fun u : ℝ × ℝ × ℝ ↦ (exists_artFlow_data f hq hq0).choose u.1 (u.2.1, u.2.2)) :=
    funext fun u ↦ by unfold artFlow; rw [dite_eq_left h]
  rw [heq]; exact (exists_artFlow_data f hq hq0).choose_spec.2.2.2

/-- Inside `[0, T] × [-π / 2, π / 2]`, `extArtField` agrees with the unclipped vector field. -/
theorem artFlow_snd_eq_of_mem_Icc (f : ℝ[X]) {q : ℕ} {T θ : ℝ} {p : ℝ × ℝ}
    (hmem : artFlow f q θ p ∈ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    extArtField f q (artFlow f q θ p) =
      ((angleParam q (artFlow f q θ p).2).2 ^ integrabilityExponent f.natDegree,
       angularVelocity f q (artFlow f q θ p).2) := by
  unfold extArtField
  rw [angleCutoff_eq_one hmem.2, one_mul, one_mul]

/-! ### Non-Return, Uniform Exit Time, and Characteristic Diffeomorphism -/

private lemma barrier_nonreentry_right {χ G : ℝ → ℝ} (hχ : ∀ x, 0 ≤ χ x)
    (hG_cont : Continuous G) {c : ℝ} (hGc : G c ≠ 0)
    {α : ℝ → ℝ} (hα : ∀ s : ℝ, HasDerivAt α (χ (α s) * G (α s)) s)
    {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (h0 : α 0 ≤ c) (h1 : c < α θ₁) :
    0 < G c ∧ ∀ θ₂ : ℝ, θ₁ ≤ θ₂ → c < α θ₂ := by
  have hα_cont : Continuous α := continuous_iff_continuousAt.mpr fun s ↦ (hα s).continuousAt
  have hGc_pos : 0 < G c := by
    by_contra hle
    have hGc_neg : G c < 0 := lt_of_le_of_ne (not_lt.mp hle) hGc
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hG_cont continuous_const) c hGc_neg
    let S : Set ℝ := {s ∈ Icc 0 θ₁ | α s ≤ c}
    have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, hθ₁⟩, h0⟩
    have hS_bdd : BddAbove S := ⟨θ₁, fun s hs ↦ hs.1.2⟩
    let s₀ := sSup S
    have hs₀_mem : s₀ ∈ S := (isClosed_Icc.inter (isClosed_le hα_cont continuous_const)).csSup_mem
      hS_ne hS_bdd
    have hs₀_eq : α s₀ = c := by
      refine le_antisymm hs₀_mem.2 ?_
      by_contra hlt
      obtain ⟨ε, hε, hball_s⟩ := Metric.isOpen_iff.mp
        (isOpen_lt hα_cont continuous_const) s₀ (not_le.mp hlt)
      have hs₀_lt : s₀ < θ₁ := lt_of_le_of_ne hs₀_mem.1.2 fun h ↦ by rw [h] at hlt; exact hlt h1.le
      let s' := min θ₁ (s₀ + ε / 2)
      have hs'_mem : s' ∈ S := by
        refine ⟨⟨le_trans hs₀_mem.1.1 (le_min hs₀_lt.le (by linarith)), min_le_left _ _⟩, ?_⟩
        have hb : s' ∈ Metric.ball s₀ ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by
            have : s₀ ≤ min θ₁ (s₀ + ε / 2) := le_min hs₀_lt.le (by linarith)
            dsimp [s']; linarith)]
          have : min θ₁ (s₀ + ε / 2) ≤ s₀ + ε / 2 := min_le_right _ _
          dsimp [s']; linarith
        exact (hball_s hb).le
      have hle_s₀ : s' ≤ s₀ := le_csSup hS_bdd hs'_mem
      dsimp [s'] at hle_s₀
      have : s₀ < min θ₁ (s₀ + ε / 2) := lt_min hs₀_lt (by linarith)
      linarith
    have hs₀_lt : s₀ < θ₁ := lt_of_le_of_ne hs₀_mem.1.2 fun h ↦ by
      rw [h] at hs₀_eq; linarith
    obtain ⟨ε, hε, hball_α⟩ := Metric.isOpen_iff.mp
      (Metric.isOpen_ball.preimage hα_cont) s₀ (by
        change α s₀ ∈ Metric.ball c δ; rw [hs₀_eq]; exact Metric.mem_ball_self hδ)
    let s₁ := min θ₁ (s₀ + ε / 2)
    have hs₀_s₁ : s₀ < s₁ := lt_min hs₀_lt (by linarith)
    have hmv := mvt_sub_le (C := 0) hs₀_s₁.le (fun s _ ↦ hα s) fun s hs ↦ by
      have hsb : s ∈ Metric.ball s₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        have : min θ₁ (s₀ + ε / 2) ≤ s₀ + ε / 2 := min_le_right _ _
        dsimp [s₁] at hs; linarith [hs.2]
      exact mul_nonpos_of_nonneg_of_nonpos (hχ _) (hball (hball_α hsb)).le
    rw [zero_mul, hs₀_eq] at hmv
    have hs₁_mem : s₁ ∈ S := ⟨⟨le_trans hs₀_mem.1.1 hs₀_s₁.le, min_le_left _ _⟩, by linarith⟩
    linarith [le_csSup hS_bdd hs₁_mem]
  refine ⟨hGc_pos, fun θ₂ hθ ↦ ?_⟩
  by_contra hle2
  have hθ_lt : θ₁ < θ₂ := lt_of_le_of_ne hθ fun h ↦ by rw [h] at h1; exact hle2 h1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hG_cont) c hGc_pos
  let S' : Set ℝ := {s ∈ Icc θ₁ θ₂ | α s ≤ c}
  have hS'_ne : S'.Nonempty := ⟨θ₂, ⟨hθ_lt.le, le_rfl⟩, not_lt.mp hle2⟩
  have hS'_bdd : BddBelow S' := ⟨θ₁, fun s hs ↦ hs.1.1⟩
  let sStar := sInf S'
  have hsStar_mem : sStar ∈ S' :=
    (isClosed_Icc.inter (isClosed_le hα_cont continuous_const)).csInf_mem hS'_ne hS'_bdd
  have hθ₁_lt : θ₁ < sStar := lt_of_le_of_ne hsStar_mem.1.1 fun h ↦ by
    rw [← h] at hsStar_mem; linarith [hsStar_mem.2]
  have hsStar_eq : α sStar = c := by
    refine le_antisymm hsStar_mem.2 ?_
    by_contra hlt
    obtain ⟨η, hη, hball_s⟩ := Metric.isOpen_iff.mp
      (isOpen_lt hα_cont continuous_const) sStar (not_le.mp hlt)
    let s' := max θ₁ (sStar - η / 2)
    have hs'_mem : s' ∈ S' := by
      refine ⟨⟨le_max_left _ _, max_le hθ_lt.le (by linarith [hsStar_mem.1.2, hη])⟩, ?_⟩
      have hb : s' ∈ Metric.ball sStar η := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by
          have : max θ₁ (sStar - η / 2) ≤ sStar := max_le hθ₁_lt.le (by linarith)
          dsimp [s']; linarith)]
        have : sStar - η / 2 ≤ max θ₁ (sStar - η / 2) := le_max_right _ _
        dsimp [s']; linarith
      exact (hball_s hb).le
    have hle_sStar : sStar ≤ s' := csInf_le hS'_bdd hs'_mem
    dsimp [s'] at hle_sStar
    have : max θ₁ (sStar - η / 2) < sStar := max_lt hθ₁_lt (by linarith)
    linarith
  obtain ⟨ε, hε, hball_α⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.preimage hα_cont) sStar (by
      change α sStar ∈ Metric.ball c δ; rw [hsStar_eq]; exact Metric.mem_ball_self hδ)
  let s₀ := max θ₁ (sStar - ε / 2)
  have hs₀_lt : s₀ < sStar := max_lt hθ₁_lt (by linarith)
  have hmv := mvt_sub_le (C := 0) hs₀_lt.le (fun s _ ↦ (hα s).neg) fun s hs ↦ by
    have hsb : s ∈ Metric.ball sStar ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      have : sStar - ε / 2 ≤ max θ₁ (sStar - ε / 2) := le_max_right _ _
      dsimp [s₀] at hs; linarith [hs.1]
    have hneg : -(χ (α s) * G (α s)) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (hχ (α s)) (hball (hball_α hsb)).le)
    exact hneg
  have hmv' : -α sStar - -α s₀ ≤ 0 := by simpa using hmv
  have hs₀_not : s₀ ∉ S' := notMem_of_lt_csInf hs₀_lt hS'_bdd
  have hlt_c : c < α s₀ := by
    by_contra! hle
    exact hs₀_not ⟨⟨le_max_left _ _, le_trans hs₀_lt.le hsStar_mem.1.2⟩, hle⟩
  linarith [hsStar_eq]

private lemma barrier_nonreentry_left {G : ℝ → ℝ} (hG_cont : Continuous G) {c : ℝ} (hGc : G c ≠ 0)
    {α : ℝ → ℝ} (hα : ∀ s : ℝ, HasDerivAt α (angleCutoff (α s) * G (α s)) s)
    {θ₁ : ℝ} (hθ₁ : 0 ≤ θ₁) (h0 : c ≤ α 0) (h1 : α θ₁ < c) :
    G c < 0 ∧ ∀ θ₂ : ℝ, θ₁ ≤ θ₂ → α θ₂ < c := by
  have hneg_α : ∀ s : ℝ, HasDerivAt (fun x ↦ -α x) (angleCutoff (-(-α s)) * (-G (-(-α s)))) s :=
    fun s ↦ by
      have hn : HasDerivAt (fun x ↦ -α x) (-(angleCutoff (α s) * G (α s))) s :=
        (hasDerivAt_neg (α s)).scomp s (hα s) |>.congr_deriv (by ring)
      exact hn.congr_deriv (by simp [mul_neg])
  obtain ⟨hpos, hstay⟩ := barrier_nonreentry_right (χ := fun x ↦ angleCutoff (-x))
    (G := fun x ↦ -G (-x)) (fun x ↦ (angleCutoff_mem_Icc (-x)).1)
    (hG_cont.comp continuous_neg).neg (by simpa only [neg_neg, neg_ne_zero] using hGc)
    (α := fun x ↦ -α x) hneg_α hθ₁ (neg_le_neg h0) (neg_lt_neg h1)
  have hpos' : 0 < -G c := by simpa only [neg_neg] using hpos
  refine ⟨by linarith, fun θ₂ hθ ↦ ?_⟩
  have h2 := hstay θ₂ hθ
  linarith

private lemma hasDerivAt_artFlow_fst (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    (θ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ (artFlow f q s p).1) (extArtField f q (artFlow f q θ p)).1 θ := by
  have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_artFlow f hq hq0 θ p)
  exact h.congr_deriv rfl

private lemma hasDerivAt_artFlow_snd (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    (θ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ (artFlow f q s p).2) (extArtField f q (artFlow f q θ p)).2 θ := by
  have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_artFlow f hq hq0 θ p)
  exact h.congr_deriv rfl

/-- Physical-time derivative of the first coordinate of `artFlow` inside `[-π / 2, π / 2]`. -/
theorem hasDerivAt_artFlow_fst_of_mem_Icc (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {θ : ℝ} {p : ℝ × ℝ} (hband : (artFlow f q θ p).2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun s ↦ (artFlow f q s p).1)
      ((angleParam q (artFlow f q θ p).2).2 ^ integrabilityExponent f.natDegree) θ := by
  have hd := hasDerivAt_artFlow_fst f hq hq0 θ p
  rwa [extArtField_fst, angleCutoff_eq_one hband, one_mul] at hd

/-- Angular derivative of the second coordinate of `artFlow` inside `[-π / 2, π / 2]`. -/
theorem hasDerivAt_artFlow_snd_of_mem_Icc (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {θ : ℝ} {p : ℝ × ℝ} (hband : (artFlow f q θ p).2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun s ↦ (artFlow f q s p).2) (angularVelocity f q (artFlow f q θ p).2) θ := by
  have hd := hasDerivAt_artFlow_snd f hq hq0 θ p
  rwa [extArtField_snd, angleCutoff_eq_one hband, one_mul] at hd

private lemma artFlow_snd_eq_const_of_angularVelocity_zero (f : ℝ[X]) {q : ℕ} (hq : Even q)
    (hq0 : 0 < q) (p : ℝ × ℝ) {s₀ : ℝ}
    (hs₀ : (artFlow f q s₀ p).2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hGs₀ : angularVelocity f q (artFlow f q s₀ p).2 = 0) :
    ∀ s : ℝ, (artFlow f q s p).2 = (artFlow f q s₀ p).2 := by
  intro s
  let t₀ := (artFlow f q s₀ p).1
  let α₀ := (artFlow f q s₀ p).2
  let W₀ := (angleParam q α₀).2 ^ integrabilityExponent f.natDegree
  have hc1 : angleCutoff α₀ = 1 := angleCutoff_eq_one hs₀
  have hconst : ∀ τ : ℝ, artFlow f q τ (artFlow f q s₀ p) = (t₀ + W₀ * τ, α₀) := by
    refine ode_unique_global (contDiff_extArtField f hq hq0)
      (by ext <;> simp [t₀, α₀, artFlow_zero]) (fun τ ↦ ?_) (fun τ ↦ ?_)
    · have hg : HasDerivAt (fun u : ℝ ↦ u + s₀) 1 τ := (hasDerivAt_id τ).add_const s₀
      have hc : HasDerivAt (fun u ↦ artFlow f q (u + s₀) p)
          (extArtField f q (artFlow f q (τ + s₀) p)) τ := by
        simpa using hasDerivAt_comp_real hg (hasDerivAt_artFlow f hq hq0 (τ + s₀) p)
      have hev : (fun u ↦ artFlow f q (u + s₀) p) =
          (fun u ↦ artFlow f q u (artFlow f q s₀ p)) :=
        funext fun u ↦ artFlow_add f hq hq0 u s₀ p
      rw [hev, artFlow_add f hq hq0] at hc
      exact hc
    · have hd1' : HasDerivAt (fun u ↦ t₀ + W₀ * u)
          (extArtField f q (t₀ + W₀ * τ, α₀)).1 τ := by
        rw [extArtField_fst, hc1, one_mul]
        simpa using ((hasDerivAt_id τ).const_mul W₀).const_add t₀
      have hd2' : HasDerivAt (fun _ : ℝ ↦ α₀) (extArtField f q (t₀ + W₀ * τ, α₀)).2 τ := by
        rw [extArtField_snd, hGs₀, mul_zero]
        exact hasDerivAt_const τ _
      exact hd1'.prodMk hd2'
  have heq := hconst (s - s₀)
  rw [← artFlow_add f hq hq0, sub_add_cancel] at heq
  exact (congrArg Prod.snd heq : (artFlow f q s p).2 = (t₀ + W₀ * (s - s₀), α₀).2)

/-- Along a trajectory starting in `(-π / 2, π / 2)` and remaining in `[0, T] × [-π / 2, π / 2]`
on `[0, θ_stop]`, the angle coordinate stays strictly inside `(-π / 2, π / 2)` on `[0, θ_stop)`. -/
theorem artFlow_snd_mem_Ioo_of_init (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T θ_stop v : ℝ} {p : ℝ × ℝ}
    (hp : p.2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hbox : ∀ s ∈ Icc 0 θ_stop,
      artFlow f q s p ∈ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hv : v ∈ Ico 0 θ_stop) :
    (artFlow f q v p).2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hband := (hbox v ⟨hv.1, hv.2.le⟩).2
  rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
  · simpa [artFlow_zero] using hp
  · refine ⟨lt_of_le_of_ne hband.1 ?_, lt_of_le_of_ne hband.2 ?_⟩
    · intro hlo
      rcases le_or_gt f.natDegree 1 with hd1 | hd2
      · have hG := (angularVelocity_eq_zero_at_endpoints_of_deg_le_one hd1 q).2
        have h0 := artFlow_snd_eq_const_of_angularVelocity_zero f hq hq0 p hband
          (by rw [← hlo]; exact hG) 0
        rw [artFlow_zero, ← hlo] at h0
        linarith [hp.1]
      · have hG := (angularVelocity_ne_zero_at_endpoints hd2 hq hq0).2
        have hmin : IsLocalMin (fun s ↦ (artFlow f q s p).2) v :=
          Filter.mem_of_superset (Ioo_mem_nhds hv_pos hv.2) fun s hs ↦ by
            change (artFlow f q v p).2 ≤ (artFlow f q s p).2
            rw [← hlo]; exact (hbox s ⟨hs.1.le, hs.2.le⟩).2.1
        have hd0 := hmin.hasDerivAt_eq_zero (hasDerivAt_artFlow_snd_of_mem_Icc f hq hq0 hband)
        rw [← hlo] at hd0
        exact hG hd0
    · intro hhi
      rcases le_or_gt f.natDegree 1 with hd1 | hd2
      · have hG := (angularVelocity_eq_zero_at_endpoints_of_deg_le_one hd1 q).1
        have h0 := artFlow_snd_eq_const_of_angularVelocity_zero f hq hq0 p hband
          (by rw [hhi]; exact hG) 0
        rw [artFlow_zero, hhi] at h0
        linarith [hp.2]
      · have hG := (angularVelocity_ne_zero_at_endpoints hd2 hq hq0).1
        have hmax : IsLocalMax (fun s ↦ (artFlow f q s p).2) v :=
          Filter.mem_of_superset (Ioo_mem_nhds hv_pos hv.2) fun s hs ↦ by
            change (artFlow f q s p).2 ≤ (artFlow f q v p).2
            rw [hhi]; exact (hbox s ⟨hs.1.le, hs.2.le⟩).2.2
        have hd0 := hmax.hasDerivAt_eq_zero (hasDerivAt_artFlow_snd_of_mem_Icc f hq hq0 hband)
        rw [hhi] at hd0
        exact hG hd0

/-- Once a trajectory starting in `[0, T] × [-π / 2, π / 2]` leaves it, it never returns. -/
theorem artFlow_nonreturn (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q) {T : ℝ} (_hT : 0 < T)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2))
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ : θ₁ ≤ θ₂)
    (hout : artFlow f q θ₁ p ∉ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    artFlow f q θ₂ p ∉ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  let t : ℝ → ℝ := fun s ↦ (artFlow f q s p).1
  let α : ℝ → ℝ := fun s ↦ (artFlow f q s p).2
  have ht_deriv : ∀ s : ℝ, HasDerivAt t
      (angleCutoff (α s) * (angleParam q (α s)).2 ^ integrabilityExponent f.natDegree) s :=
    fun s ↦ (hasDerivAt_artFlow_fst f hq hq0 s p).congr_deriv rfl
  have hα_deriv : ∀ s : ℝ, HasDerivAt α (angleCutoff (α s) * angularVelocity f q (α s)) s :=
    fun s ↦ (hasDerivAt_artFlow_snd f hq hq0 s p).congr_deriv rfl
  have ht0 : t 0 = p.1 := by simp [t, artFlow_zero]
  have hα0 : α 0 = p.2 := by simp [α, artFlow_zero]
  have hα_cont : Continuous α := continuous_iff_continuousAt.mpr fun s ↦ (hα_deriv s).continuousAt
  rcases le_or_gt f.natDegree 1 with hd1 | hd2
  · have hρ : integrabilityExponent f.natDegree = 0 := by rw [integrabilityExponent_def]; omega
    obtain ⟨hG_pos, hG_neg⟩ := angularVelocity_eq_zero_at_endpoints_of_deg_le_one hd1 q
    have hinv_band : ∀ s : ℝ, 0 ≤ s → α s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      intro s hs
      refine ⟨?_, ?_⟩
      · by_contra hlt
        obtain ⟨s₀, -, hαs₀⟩ := intermediate_value_Icc' hs hα_cont.continuousOn
          ⟨(not_le.mp hlt).le, hα0 ▸ hp.2.1⟩
        have hs₀_band : (artFlow f q s₀ p).2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          change α s₀ ∈ _; rw [hαs₀]; exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
        have hαs := artFlow_snd_eq_const_of_angularVelocity_zero f hq hq0 p hs₀_band
          (by change angularVelocity f q (α s₀) = 0; rwa [hαs₀]) s
        change α s = α s₀ at hαs
        linarith
      · by_contra hgt
        obtain ⟨s₀, -, hαs₀⟩ := intermediate_value_Icc hs hα_cont.continuousOn
          ⟨hα0 ▸ hp.2.2, (not_le.mp hgt).le⟩
        have hs₀_band : (artFlow f q s₀ p).2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          change α s₀ ∈ _; rw [hαs₀]; exact ⟨by linarith [Real.pi_pos], le_rfl⟩
        have hαs := artFlow_snd_eq_const_of_angularVelocity_zero f hq hq0 p hs₀_band
          (by change angularVelocity f q (α s₀) = 0; rwa [hαs₀]) s
        change α s = α s₀ at hαs
        linarith
    have ht_lin : ∀ s : ℝ, 0 ≤ s → t s = p.1 + s := by
      intro s hs
      have hderiv_one : ∀ r ∈ Icc 0 s, HasDerivAt t 1 r := fun r hr ↦ by
        have h1 := ht_deriv r
        rwa [angleCutoff_eq_one (hinv_band r hr.1), hρ, pow_zero, mul_one] at h1
      have hmv := mvt_sub_le (C := 1) hs hderiv_one fun _ _ ↦ le_rfl
      have hmv' : -t s - -t 0 ≤ -1 * (s - 0) :=
        mvt_sub_le (C := -1) hs (fun r hr ↦ (hderiv_one r hr).neg) fun _ _ ↦ le_rfl
      linarith
    have hT_lt : T < t θ₁ := by
      by_contra hle
      refine hout ⟨⟨?_, not_lt.mp hle⟩, hinv_band θ₁ hθ₁⟩
      change 0 ≤ t θ₁; rw [ht_lin θ₁ hθ₁]; linarith [hp.1.1]
    intro hmem2
    have hle2 : t θ₂ ≤ T := hmem2.1.2
    rw [ht_lin θ₁ hθ₁] at hT_lt
    rw [ht_lin θ₂ (hθ₁.trans hθ)] at hle2
    linarith
  · obtain ⟨hG_pos, hG_neg⟩ := angularVelocity_ne_zero_at_endpoints hd2 hq hq0
    have hG_cont : Continuous (angularVelocity f q) :=
      (contDiff_angularVelocity f hq hq0).continuous
    have hcut_nn : ∀ x, 0 ≤ angleCutoff x := fun x ↦ (angleCutoff_mem_Icc x).1
    by_cases hgt_hi : Real.pi / 2 < α θ₁
    · have hgt2 := (barrier_nonreentry_right hcut_nn hG_cont hG_pos hα_deriv hθ₁
        (hα0 ▸ hp.2.2) hgt_hi).2 θ₂ hθ
      intro hmem2; exact absurd hmem2.2.2 (not_le.mpr hgt2)
    · by_cases hlt_lo : α θ₁ < -(Real.pi / 2)
      · have hlt2 := (barrier_nonreentry_left hG_cont hG_neg hα_deriv hθ₁
          (hα0 ▸ hp.2.1) hlt_lo).2 θ₂ hθ
        intro hmem2; exact absurd hmem2.2.1 (not_le.mpr hlt2)
      · have hband1 : ∀ s ∈ Icc 0 θ₁, α s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          intro s hs
          refine ⟨?_, ?_⟩
          · by_contra hlt
            have := (barrier_nonreentry_left hG_cont hG_neg hα_deriv hs.1
              (hα0 ▸ hp.2.1) (not_le.mp hlt)).2 θ₁ hs.2
            linarith [not_lt.mp hlt_lo]
          · by_contra hgt
            have := (barrier_nonreentry_right hcut_nn hG_cont hG_pos hα_deriv hs.1
              (hα0 ▸ hp.2.2) (not_le.mp hgt)).2 θ₁ hs.2
            linarith [not_lt.mp hgt_hi]
        have ht_nondec1 : t 0 ≤ t θ₁ := by
          have hmv : -t θ₁ - -t 0 ≤ 0 := by
            simpa using mvt_sub_le (C := 0) hθ₁ (fun s _ ↦ (ht_deriv s).neg) fun s hs ↦ by
              have hm := angleParam_mem_compactStateSpace hq hq0 (hband1 s hs)
              rw [mem_compactStateSpace_iff] at hm
              exact neg_nonpos.mpr (mul_nonneg (angleCutoff_mem_Icc (α s)).1
                (pow_nonneg hm.2 (integrabilityExponent f.natDegree)))
          linarith
        have hT_lt : T < t θ₁ := by
          by_contra hle
          exact hout ⟨⟨by change 0 ≤ t θ₁; linarith [hp.1.1], not_lt.mp hle⟩,
            ⟨not_lt.mp hlt_lo, not_lt.mp hgt_hi⟩⟩
        intro hmem2
        have hband2 : ∀ s ∈ Icc 0 θ₂, α s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          intro s hs
          refine ⟨?_, ?_⟩
          · by_contra hlt
            have := (barrier_nonreentry_left hG_cont hG_neg hα_deriv hs.1
              (hα0 ▸ hp.2.1) (not_le.mp hlt)).2 θ₂ hs.2
            linarith [hmem2.2.1]
          · by_contra hgt
            have := (barrier_nonreentry_right hcut_nn hG_cont hG_pos hα_deriv hs.1
              (hα0 ▸ hp.2.2) (not_le.mp hgt)).2 θ₂ hs.2
            linarith [hmem2.2.2]
        have ht_nondec2 : t θ₁ ≤ t θ₂ := by
          have hmv : -t θ₂ - -t θ₁ ≤ 0 := by
            simpa using mvt_sub_le (C := 0) hθ (fun s _ ↦ (ht_deriv s).neg) fun s hs ↦ by
              have hm := angleParam_mem_compactStateSpace hq hq0
                (hband2 s ⟨hθ₁.trans hs.1, hs.2⟩)
              rw [mem_compactStateSpace_iff] at hm
              exact neg_nonpos.mpr (mul_nonneg (angleCutoff_mem_Icc (α s)).1
                (pow_nonneg hm.2 (integrabilityExponent f.natDegree)))
          linarith
        linarith [hmem2.1.2]

private lemma exists_pointwise_exit_time (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T : ℝ} (_hT : 0 < T) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    ∃ θ : ℝ, 0 < θ ∧
      artFlow f q θ p ∉ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  by_contra hstay
  push Not at hstay
  let t : ℝ → ℝ := fun s ↦ (artFlow f q s p).1
  let α : ℝ → ℝ := fun s ↦ (artFlow f q s p).2
  have hmem_all : ∀ s : ℝ, 0 ≤ s → artFlow f q s p ∈
      Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hpos
    · simpa [artFlow_zero] using hp
    · exact hstay s hpos
  have ht_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt t ((angleParam q (α s)).2 ^ integrabilityExponent f.natDegree) s :=
    fun s hs ↦ hasDerivAt_artFlow_fst_of_mem_Icc f hq hq0 (hmem_all s hs).2
  have hα_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivAt α (angularVelocity f q (α s)) s :=
    fun s hs ↦ hasDerivAt_artFlow_snd_of_mem_Icc f hq hq0 (hmem_all s hs).2
  rcases le_or_gt f.natDegree 2 with hd2 | hd3
  · have hρ : integrabilityExponent f.natDegree = 0 := by rw [integrabilityExponent_def]; omega
    have hT0 : 0 ≤ T + 1 := by linarith [hp.1.1, hp.1.2]
    have hmv : -t (T + 1) - -t 0 ≤ -1 * (T + 1 - 0) :=
      mvt_sub_le (C := -1) hT0 (fun s hs ↦ (ht_deriv s hs.1).neg) fun _ _ ↦ by simp [hρ]
    have ht0 : t 0 = p.1 := by simp [t, artFlow_zero]
    have htT : t (T + 1) ≤ T := (hmem_all (T + 1) hT0).1.2
    linarith [hp.1.1]
  · have hd2' : 2 ≤ f.natDegree := by omega
    obtain ⟨hG_pos, hG_neg⟩ := angularVelocity_ne_zero_at_endpoints hd2' hq hq0
    have hG_cont : Continuous (angularVelocity f q) :=
      (contDiff_angularVelocity f hq hq0).continuous
    have heq_of_zero : ∀ s₀ : ℝ, 0 ≤ s₀ → angularVelocity f q (α s₀) = 0 →
        ∀ s : ℝ, α s = α s₀ :=
      fun s₀ hs₀ hGs₀ s ↦ artFlow_snd_eq_const_of_angularVelocity_zero f hq hq0 p
        (hmem_all s₀ hs₀).2 hGs₀ s
    have hα_cont : Continuous α :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_artFlow_snd f hq hq0 s p).continuousAt
    have hlim : ∃ L ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
        Tendsto α atTop (𝓝 L) ∧ angularVelocity f q L = 0 := by
      rcases lt_trichotomy (angularVelocity f q (α 0)) 0 with hneg | hzero | hpos
      · have hG_neg_all : ∀ s ≥ 0, angularVelocity f q (α s) < 0 := fun s hs ↦ by
          by_contra! hge
          have hge' : angularVelocity f q (α 0) ≤ 0 ∧ 0 ≤ angularVelocity f q (α s) :=
            ⟨hneg.le, hge⟩
          obtain ⟨s₀, hs₀_mem, hGs₀⟩ := intermediate_value_Icc hs
            (hG_cont.comp hα_cont).continuousOn hge'
          dsimp at hGs₀
          have heq := heq_of_zero s₀ hs₀_mem.1 hGs₀ 0
          rw [heq, hGs₀] at hneg; exact lt_irrefl 0 hneg
        have hα_anti : AntitoneOn α (Ici 0) := by
          intro s₁ hs₁ s₂ hs₂ h12
          have hmv := mvt_sub_le (C := 0) h12 (fun s hs ↦ hα_deriv s (hs₁.trans hs.1))
            fun s hs ↦ (hG_neg_all s (hs₁.trans hs.1)).le
          rw [zero_mul] at hmv; linarith
        let L := sInf (α '' Ici 0)
        have hbdd : BddBelow (α '' Ici 0) :=
          ⟨-(Real.pi / 2), by rintro _ ⟨s, hs, rfl⟩; exact (hmem_all s hs).2.1⟩
        have hne : (α '' Ici 0).Nonempty := ⟨α 0, 0, le_rfl, rfl⟩
        have hL_mem : L ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨le_csInf hne (by rintro _ ⟨s, hs, rfl⟩; exact (hmem_all s hs).2.1),
           (csInf_le hbdd ⟨0, le_rfl, rfl⟩).trans (hmem_all 0 le_rfl).2.2⟩
        have htend : Tendsto α atTop (𝓝 L) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨_, ⟨S₀, hS₀, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : L < L + ε)
          refine ⟨S₀, fun s hs ↦ ?_⟩
          have hle1 : L ≤ α s := csInf_le hbdd ⟨s, hS₀.trans hs, rfl⟩
          have hle2 : α s ≤ α S₀ := hα_anti hS₀ (hS₀.trans hs) hs
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        refine ⟨L, hL_mem, htend, ?_⟩
        by_contra hGL_ne
        set c := angularVelocity f q L
        have hG_lim : Tendsto (fun s ↦ angularVelocity f q (α s)) atTop (𝓝 c) :=
          hG_cont.continuousAt.tendsto.comp htend
        have hc_le : c ≤ 0 :=
          le_of_tendsto hG_lim ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ (hG_neg_all s hs).le)
        have hc_neg : c < 0 := lt_of_le_of_ne hc_le hGL_ne
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hG_lim (Iio_mem_nhds (by linarith : c < c / 2)))
        let a := max N 0
        let D := -2 * (Real.pi + 1) / c
        have hD_pos : 0 < D := div_pos_of_neg_of_neg (by linarith [Real.pi_pos]) hc_neg
        have ha0 : 0 ≤ a := le_max_right N 0
        have hmv := mvt_sub_le (C := c / 2) (by linarith : a ≤ a + D)
          (fun s hs ↦ hα_deriv s (ha0.trans hs.1))
          fun s hs ↦ (hN s ((le_max_left N 0).trans hs.1)).le
        have hmul : c / 2 * (a + D - a) = -(Real.pi + 1) := by
          rw [add_sub_cancel_left]
          dsimp [D]
          field_simp [hc_neg.ne]
        have hlo : -(Real.pi / 2) ≤ α (a + D) := (hmem_all (a + D) (by linarith)).2.1
        have hhi : α a ≤ Real.pi / 2 := (hmem_all a ha0).2.2
        linarith
      · exact ⟨α 0, (hmem_all 0 le_rfl).2,
          tendsto_const_nhds.congr fun s ↦ (heq_of_zero 0 le_rfl hzero s).symm, hzero⟩
      · have hG_pos_all : ∀ s ≥ 0, 0 < angularVelocity f q (α s) := fun s hs ↦ by
          by_contra! hle
          have hle' : angularVelocity f q (α s) ≤ 0 ∧ 0 ≤ angularVelocity f q (α 0) :=
            ⟨hle, hpos.le⟩
          obtain ⟨s₀, hs₀_mem, hGs₀⟩ := intermediate_value_Icc' hs
            (hG_cont.comp hα_cont).continuousOn hle'
          dsimp at hGs₀
          have heq := heq_of_zero s₀ hs₀_mem.1 hGs₀ 0
          rw [heq, hGs₀] at hpos; exact lt_irrefl 0 hpos
        have hα_mono : MonotoneOn α (Ici 0) := by
          intro s₁ hs₁ s₂ hs₂ h12
          have hmv : -α s₂ - -α s₁ ≤ 0 := by
            simpa using mvt_sub_le (C := 0) h12 (fun s hs ↦ (hα_deriv s (hs₁.trans hs.1)).neg)
              fun s hs ↦ neg_nonpos.mpr (hG_pos_all s (hs₁.trans hs.1)).le
          linarith
        let L := sSup (α '' Ici 0)
        have hbdd : BddAbove (α '' Ici 0) :=
          ⟨Real.pi / 2, by rintro _ ⟨s, hs, rfl⟩; exact (hmem_all s hs).2.2⟩
        have hne : (α '' Ici 0).Nonempty := ⟨α 0, 0, le_rfl, rfl⟩
        have hL_mem : L ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨(hmem_all 0 le_rfl).2.1.trans (le_csSup hbdd ⟨0, le_rfl, rfl⟩),
           csSup_le hne (by rintro _ ⟨s, hs, rfl⟩; exact (hmem_all s hs).2.2)⟩
        have htend : Tendsto α atTop (𝓝 L) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨_, ⟨S₀, hS₀, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hne (by linarith : L - ε < L)
          refine ⟨S₀, fun s hs ↦ ?_⟩
          have hle1 : α S₀ ≤ α s := hα_mono hS₀ (hS₀.trans hs) hs
          have hle2 : α s ≤ L := le_csSup hbdd ⟨s, hS₀.trans hs, rfl⟩
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
        refine ⟨L, hL_mem, htend, ?_⟩
        by_contra hGL_ne
        set c := angularVelocity f q L
        have hG_lim : Tendsto (fun s ↦ angularVelocity f q (α s)) atTop (𝓝 c) :=
          hG_cont.continuousAt.tendsto.comp htend
        have hc_ge : 0 ≤ c :=
          ge_of_tendsto hG_lim ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ (hG_pos_all s hs).le)
        have hc_pos : 0 < c := lt_of_le_of_ne hc_ge (Ne.symm hGL_ne)
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hG_lim (Ioi_mem_nhds (by linarith : c / 2 < c)))
        let a := max N 0
        let D := 2 * (Real.pi + 1) / c
        have hD_pos : 0 < D := div_pos (by linarith [Real.pi_pos]) hc_pos
        have ha0 : 0 ≤ a := le_max_right N 0
        have hmv : -α (a + D) - -α a ≤ -(c / 2) * (a + D - a) :=
          mvt_sub_le (C := -(c / 2)) (by linarith : a ≤ a + D)
            (fun s hs ↦ (hα_deriv s (ha0.trans hs.1)).neg)
            fun s hs ↦ neg_le_neg (hN s ((le_max_left N 0).trans hs.1)).le
        have hmul : -(c / 2) * (a + D - a) = -(Real.pi + 1) := by
          rw [add_sub_cancel_left]
          dsimp [D]
          field_simp [hc_pos.ne']
        have hlo : -(Real.pi / 2) ≤ α a := (hmem_all a ha0).2.1
        have hhi : α (a + D) ≤ Real.pi / 2 := (hmem_all (a + D) (by linarith)).2.2
        linarith
    obtain ⟨L, hL_mem, htend, hGL⟩ := hlim
    have hL_ne_hi : L ≠ Real.pi / 2 := fun h ↦ hG_pos (h ▸ hGL)
    have hL_ne_lo : L ≠ -(Real.pi / 2) := fun h ↦ hG_neg (h ▸ hGL)
    have hL_ioo : L ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨lt_of_le_of_ne hL_mem.1 hL_ne_lo.symm, lt_of_le_of_ne hL_mem.2 hL_ne_hi⟩
    let wL := (angleParam q L).2 ^ integrabilityExponent f.natDegree
    have hwL_pos : 0 < wL := pow_pos (angleParam_snd_pos hq hq0 hL_ioo) _
    have hW_cont : Continuous (fun r : ℝ ↦
        (angleParam q r).2 ^ integrabilityExponent f.natDegree) :=
      ((contDiff_snd.comp (contDiff_angleParam hq hq0)).continuous).pow _
    have hW_lim : Tendsto (fun s ↦
        (angleParam q (α s)).2 ^ integrabilityExponent f.natDegree) atTop (𝓝 wL) :=
      hW_cont.continuousAt.tendsto.comp htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hW_lim (Ioi_mem_nhds (half_lt_self hwL_pos)))
    let a := max N 0
    let D := 2 * (T + 1) / wL
    have hD_pos : 0 < D := div_pos (by linarith [hp.1.1, hp.1.2]) hwL_pos
    have ha0 : 0 ≤ a := le_max_right N 0
    have hmv : -t (a + D) - -t a ≤ -(wL / 2) * (a + D - a) :=
      mvt_sub_le (C := -(wL / 2)) (by linarith : a ≤ a + D)
        (fun s hs ↦ (ht_deriv s (ha0.trans hs.1)).neg)
        fun s hs ↦ neg_le_neg (hN s ((le_max_left N 0).trans hs.1)).le
    have hmul : -(wL / 2) * (a + D - a) = -(T + 1) := by
      rw [add_sub_cancel_left]
      dsimp [D]
      field_simp [hwL_pos.ne']
    have ht_lo : 0 ≤ t a := (hmem_all a ha0).1.1
    have ht_hi : t (a + D) ≤ T := (hmem_all (a + D) (by linarith)).1.2
    linarith

/-- **Equation (13) (`eq:superposition_uniform_exit`)**: for any `C ≥ 0`, there exists `S > C`
such that the artificial-time flow pushes `[0, T] × [-π / 2, π / 2]` completely out of itself by
artificial time `S`. -/
theorem exists_uniform_exit_time (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T C : ℝ} (hT : 0 < T) (_hC : 0 ≤ C) :
    ∃ S : ℝ, C < S ∧ ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2),
      artFlow f q S p ∉ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  let Rbox := Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)
  have hRbox_comp : IsCompact Rbox := isCompact_Icc.prod isCompact_Icc
  have hcov_open : ∀ θ : ℝ, IsOpen {p : ℝ × ℝ | artFlow f q θ p ∉ Rbox} := fun θ ↦ by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ artFlow f q θ p) :=
      (contDiff_artFlow f hq hq0).continuous.comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    exact (isCompact_Icc.prod isCompact_Icc).isClosed.isOpen_compl.preimage hcont
  have hcov_sub : Rbox ⊆ ⋃ θ ∈ Ioi (0 : ℝ), {p : ℝ × ℝ | artFlow f q θ p ∉ Rbox} := by
    intro p hp
    obtain ⟨θ, hθ_pos, hout⟩ := exists_pointwise_exit_time f hq hq0 hT hp
    exact mem_iUnion₂.mpr ⟨θ, hθ_pos, hout⟩
  obtain ⟨F_set, hF_sub, hF_fin, hF_cov⟩ :=
    hRbox_comp.elim_finite_subcover_image (fun θ _ ↦ hcov_open θ) hcov_sub
  let F : Finset ℝ := hF_fin.toFinset
  have hF_ne : F.Nonempty := by
    have hmem0 : ((0 : ℝ), (0 : ℝ)) ∈ Rbox :=
      ⟨⟨le_rfl, hT.le⟩, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
    obtain ⟨θ, hθF, -⟩ := mem_iUnion₂.mp (hF_cov hmem0)
    exact ⟨θ, hF_fin.mem_toFinset.mpr hθF⟩
  let S : ℝ := max (C + 1) (F.sup' hF_ne id)
  refine ⟨S, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun p hp ↦ ?_⟩
  obtain ⟨θ, hθ_set, hout⟩ := mem_iUnion₂.mp (hF_cov hp)
  have hθ_pos : 0 < θ := hF_sub hθ_set
  have hθ_le : θ ≤ S :=
    (Finset.le_sup' id (hF_fin.mem_toFinset.mpr hθ_set)).trans (le_max_right _ _)
  exact artFlow_nonreturn f hq hq0 hT hp hθ_pos.le hθ_le hout

/-- **Characteristic injectivity** (`prop:compactified_superposition`): the map
`(α₀, θ) ↦ artFlow f q θ (0, α₀)` is injective on pairs in `[-π / 2, π / 2] × [0, ∞)` whose
image lies in `[0, T] × [-π / 2, π / 2]` (for `α₀ ∈ (-π / 2, π / 2)`). -/
theorem artFlow_characteristic_injective (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {T : ℝ} (_hT : 0 < T)
    {α₁ α₂ θ₁ θ₂ : ℝ}
    (hα₁ : α₁ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hα₂ : α₂ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (_hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (hmem₁ : ∀ s ∈ Icc 0 θ₁,
      artFlow f q s (0, α₁) ∈ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hmem₂ : ∀ s ∈ Icc 0 θ₂,
      artFlow f q s (0, α₂) ∈ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (heq : artFlow f q θ₁ (0, α₁) = artFlow f q θ₂ (0, α₂)) :
    α₁ = α₂ ∧ θ₁ = θ₂ := by
  have hst : ∀ {α θ : ℝ}, α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) → 0 < θ →
      (∀ s ∈ Icc 0 θ,
        artFlow f q s (0, α) ∈ Icc (0 : ℝ) T ×ˢ Icc (-(Real.pi / 2)) (Real.pi / 2)) →
      0 < (artFlow f q θ (0, α)).1 := by
    intro α θ hα hθ hmem
    have ht_deriv : ∀ s ∈ Icc 0 θ, HasDerivAt (fun r ↦ (artFlow f q r (0, α)).1)
        ((angleParam q (artFlow f q s (0, α)).2).2 ^ integrabilityExponent f.natDegree) s := by
      intro s hs
      have hd := hasDerivAt_artFlow_fst f hq hq0 s (0, α)
      have heq1 : angleCutoff (artFlow f q s (0, α)).2 = 1 := angleCutoff_eq_one (hmem s hs).2
      exact hd.congr_deriv (by simp [extArtField, heq1])
    have hcont : Continuous (fun s ↦ (artFlow f q s (0, α)).2) :=
      continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_artFlow_snd f hq hq0 s (0, α)).continuousAt
    have h0_mem : (artFlow f q 0 (0, α)).2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      simpa [artFlow_zero] using hα
    obtain ⟨η, hη_pos, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_Ioo.preimage hcont) 0 h0_mem
    let u := min θ (η / 2)
    have hu_pos : 0 < u := lt_min hθ (half_pos hη_pos)
    have hderiv_ge : ∀ s ∈ Icc 0 u, (angleParam q (artFlow f q s (0, α)).2).2 ^
        integrabilityExponent f.natDegree > 0 := fun s hs ↦ by
      have hsb : s ∈ Metric.ball 0 η := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact lt_of_le_of_lt (hs.2.trans (min_le_right _ _)) (half_lt_self hη_pos)
      exact pow_pos (angleParam_snd_pos hq hq0 (hball hsb)) _
    have hstrict : (artFlow f q 0 (0, α)).1 < (artFlow f q u (0, α)).1 :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 u)
        (fun s hs ↦
          (ht_deriv s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ by
          have hm := interior_subset hs
          rw [(ht_deriv s ⟨hm.1, hm.2.trans (min_le_left _ _)⟩).deriv]
          exact hderiv_ge s hm)
        (left_mem_Icc.mpr hu_pos.le) (right_mem_Icc.mpr hu_pos.le) hu_pos
    have hmono : (artFlow f q u (0, α)).1 ≤ (artFlow f q θ (0, α)).1 := by
      have hmv : -(artFlow f q θ (0, α)).1 - -(artFlow f q u (0, α)).1 ≤ 0 := by
        simpa using mvt_sub_le (C := 0) (min_le_left θ (η / 2))
          (fun s hs ↦ (ht_deriv s ⟨hu_pos.le.trans hs.1, hs.2⟩).neg) fun s hs ↦ by
          have h2 := (hmem s ⟨hu_pos.le.trans hs.1, hs.2⟩).2
          have hm := angleParam_mem_compactStateSpace hq hq0 h2
          rw [mem_compactStateSpace_iff] at hm
          exact neg_nonpos.mpr (pow_nonneg hm.2 (integrabilityExponent f.natDegree))
      linarith
    have ht0 : (artFlow f q 0 (0, α)).1 = 0 := by simp [artFlow_zero]
    linarith
  wlog hle : θ₂ ≤ θ₁ generalizing α₁ α₂ θ₁ θ₂
  · obtain ⟨ha, ht⟩ := this hα₂ hα₁ hθ₂ _hθ₁ hmem₂ hmem₁ heq.symm (le_of_not_ge hle)
    exact ⟨ha.symm, ht.symm⟩
  have hsame : artFlow f q (θ₁ - θ₂) (0, α₁) = (0, α₂) := by
    have h1 := congrArg (artFlow f q (-θ₂)) heq
    rw [← artFlow_add f hq hq0, ← artFlow_add f hq hq0, neg_add_cancel, artFlow_zero,
      neg_add_eq_sub] at h1
    exact h1
  have hsub_nn : 0 ≤ θ₁ - θ₂ := sub_nonneg.mpr hle
  rcases eq_or_lt_of_le hsub_nn with h0 | hpos
  · have hθ_eq : θ₁ = θ₂ := sub_eq_zero.mp h0.symm
    rw [← h0, artFlow_zero] at hsame
    have hα_eq : α₁ = α₂ := by simpa using congrArg Prod.snd hsame
    exact ⟨hα_eq, hθ_eq⟩
  · have hpos_t := hst hα₁ hpos (fun s hs ↦ hmem₁ s ⟨hs.1, hs.2.trans (sub_le_self θ₁ hθ₂)⟩)
    rw [hsame] at hpos_t
    simp at hpos_t

/-- **Characteristic Jacobian invertibility** (`prop:compactified_superposition`): for
`(α₀, θ)` with `α₀ ∈ (-π / 2, π / 2)` and `0 ≤ θ`, the Fréchet derivative of
`(α, s) ↦ artFlow f q s (0, α)` has trivial kernel and is bijective on `ℝ × ℝ`. -/
theorem artFlow_characteristic_fderiv_bijective (f : ℝ[X]) {q : ℕ} (hq : Even q) (hq0 : 0 < q)
    {α₀ θ : ℝ} (hα₀ : α₀ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Function.Bijective (fderiv ℝ (fun p : ℝ × ℝ ↦ artFlow f q p.2 (0, p.1)) (α₀, θ)) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ artFlow f q p.2 (0, p.1)
  let G : ℝ × ℝ → ℝ × ℝ := fun q' ↦ artFlow f q (-θ) q'
  have hF_cd : ContDiff ℝ ∞ F :=
    (contDiff_artFlow f hq hq0).comp
      (contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst))
  have hG_cd : ContDiff ℝ ∞ G :=
    (contDiff_artFlow f hq hq0).comp
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hF_diff : DifferentiableAt ℝ F (α₀, θ) := (hF_cd.differentiable (by simp)).differentiableAt
  have hG_diff : DifferentiableAt ℝ G (F (α₀, θ)) :=
    (hG_cd.differentiable (by simp)).differentiableAt
  let H : ℝ × ℝ → ℝ × ℝ := fun p ↦ G (F p)
  have hH_eq : H = fun p ↦ artFlow f q (p.2 - θ) (0, p.1) := by
    ext p <;> dsimp [H, G, F] <;> rw [← artFlow_add f hq hq0, neg_add_eq_sub]
  have hH_diff : HasFDerivAt H
      ((fderiv ℝ G (F (α₀, θ))).comp (fderiv ℝ F (α₀, θ))) (α₀, θ) :=
    hG_diff.hasFDerivAt.comp (α₀, θ) hF_diff.hasFDerivAt
  have hH_v1 : HasDerivAt (fun α ↦ H (α, θ)) (0, 1) α₀ := by
    have hfun : (fun α ↦ H (α, θ)) = fun α ↦ (0, α) := funext fun α ↦ by
      rw [hH_eq]; simp [artFlow_zero]
    rw [hfun]
    exact (hasDerivAt_const α₀ (0 : ℝ)).prodMk (hasDerivAt_id α₀)
  have hH_v2 : HasDerivAt (fun s ↦ H (α₀, s)) (extArtField f q (0, α₀)) θ := by
    have hfun : (fun s ↦ H (α₀, s)) = fun s ↦ artFlow f q (s - θ) (0, α₀) := funext fun s ↦ by
      rw [hH_eq]
    rw [hfun]
    have hg : HasDerivAt (fun s : ℝ ↦ s - θ) 1 θ := (hasDerivAt_id θ).sub_const θ
    have h1 := hasDerivAt_comp_real hg (hasDerivAt_artFlow f hq hq0 (θ - θ) (0, α₀))
    simpa [sub_self, artFlow_zero] using h1
  have himg1 : fderiv ℝ H (α₀, θ) (1, 0) = (0, 1) := by
    have ha : HasDerivAt (fun α : ℝ ↦ (α, θ)) (1, 0) α₀ :=
      (hasDerivAt_id α₀).prodMk (hasDerivAt_const α₀ θ)
    have hcomp := (hH_diff.comp_hasDerivAt α₀ ha).unique (by simpa [Function.comp_def] using hH_v1)
    simpa [hH_diff.fderiv] using hcomp
  have himg2 : fderiv ℝ H (α₀, θ) (0, 1) = extArtField f q (0, α₀) := by
    have ha : HasDerivAt (fun s : ℝ ↦ (α₀, s)) (0, 1) θ :=
      (hasDerivAt_const θ α₀).prodMk (hasDerivAt_id θ)
    have hcomp := (hH_diff.comp_hasDerivAt θ ha).unique (by simpa [Function.comp_def] using hH_v2)
    simpa [hH_diff.fderiv] using hcomp
  have hlin_inj : Function.Injective (fderiv ℝ F (α₀, θ)) := by
    intro v₁ v₂ hv
    have hvsub : fderiv ℝ F (α₀, θ) (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    set v := v₁ - v₂
    have hvH : fderiv ℝ H (α₀, θ) v = 0 := by
      rw [hH_diff.fderiv, ContinuousLinearMap.comp_apply, hvsub, map_zero]
    have hv_split : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv_split, map_add, map_smul, map_smul, himg1, himg2] at hvH
    have hv1 : (extArtField f q (0, α₀)).1 ≠ 0 := by
      have hc1 : angleCutoff α₀ = 1 := angleCutoff_eq_one ⟨hα₀.1.le, hα₀.2.le⟩
      have hw : 0 < (angleParam q α₀).2 := angleParam_snd_pos hq hq0 hα₀
      dsimp [extArtField]
      rw [hc1, one_mul]
      exact (pow_pos hw _).ne'
    have hfst : v.2 * (extArtField f q (0, α₀)).1 = 0 := by
      have := congrArg Prod.fst hvH
      simpa [smul_eq_mul] using this
    have hv2_0 : v.2 = 0 := (mul_eq_zero.mp hfst).resolve_right hv1
    have hsnd : v.1 + v.2 * (extArtField f q (0, α₀)).2 = 0 := by
      have := congrArg Prod.snd hvH
      simpa [smul_eq_mul] using this
    rw [hv2_0, zero_mul, add_zero] at hsnd
    have hv0 : v = 0 := by ext <;> simp [hsnd, hv2_0]
    exact sub_eq_zero.mp hv0
  have hlin_bij : Function.Bijective (fderiv ℝ F (α₀, θ)).toLinearMap :=
    ⟨hlin_inj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ F (α₀, θ)).toLinearMap)).mp
      hlin_inj⟩
  exact hlin_bij

end Papers.arxiv_2610_26132
