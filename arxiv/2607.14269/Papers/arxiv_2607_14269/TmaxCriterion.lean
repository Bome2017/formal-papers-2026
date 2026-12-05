module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Graf, Ioannis G. Kevrekidis, Alex
   Townsend, "Blow-up Parameter Landscapes for Polynomial Dynamical Systems", arXiv:2607.14269
   (v1), https://arxiv.org/abs/2607.14269. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14269.BlowupDirection

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# The `t_max` Integral Criterion and Non-Blow-Up for Linear Systems

This module formalizes the extended-real `t_max` integral equivalence (`eq:tmax`) between
finite-time blow-up and convergence of `∫₀^∞ y(τ)^{n-1} dτ`, together with the `n ≤ 1`
non-blow-up clause of Proposition `prop:decomp`, for Graf, Kevrekidis, and Townsend,
*Blow-up Parameter Landscapes for Polynomial Dynamical Systems* (`arXiv:2607.14269v1`).

## Main declarations

* `Papers.«arxiv-2607.14269».poincareFactor_poincareInv_zpow_eq_rad_of_sphere`: identification of
  the `t_max` integrand with `y ^ ((n : ℤ) - 1)` on the upper hemisphere.
* `Papers.«arxiv-2607.14269».tmaxIntegral_reparam_Ico_eq`,
  `Papers.«arxiv-2607.14269».tmaxIntegral_reparam_Ici_eq_top`: exact `tmaxIntegral` values along
  blow-up and global reparametrized trajectories.
* `Papers.«arxiv-2607.14269».tmaxIntegral_lt_top_of_exp_decay`: finiteness of `tmaxIntegral n z`
  from exponential decay `y(τ) ≤ C e^{-α τ}` (`1 < n`, `α > 0`).
* `Papers.«arxiv-2607.14269».exists_directional_blowup_of_compactified_tmax_lt_top`,
  `Papers.«arxiv-2607.14269».hasFiniteTimeBlowup_of_tmaxIntegral_lt_top`,
  `Papers.«arxiv-2607.14269».hasFiniteTimeBlowup_iff_tmaxIntegral_lt_top`: lifting and iff
  equivalence for `eq:tmax`.
* `Papers.«arxiv-2607.14269».no_blowup_of_polyFieldDeg_le_one`,
  `Papers.«arxiv-2607.14269».no_blowup_of_polyFieldDeg_eq_one`: Proposition `prop:decomp` for
  degree `n ≤ 1`.

## Source correspondence

* `BlowupLandscapesarxiv.tex`: `eq:tmax` (lines `235–238`), Proposition `prop:decomp` (`n = 1`
  clause, lines `274–275`), and Supplementary Material Sections 2 and `subsec:decompproof` (lines
  `652–656`, `855–868`, `898–899`).
-/

public section

open Filter Function Metric MeasureTheory Set
open scoped RealInnerProductSpace Topology ContDiff ENNReal intervalIntegral

namespace Papers.arxiv_2607_14269

/-! ### 1. Equation `eq:tmax`: Integral Equivalence for Finite-Time Blow-Up -/

section TmaxEquivalence

private lemma poincareFactor_poincareInv_eq_inv_of_sphere {d : ℕ}
    {z : EuclideanSpace ℝ (Fin d)} {y : ℝ} (hsph : ‖z‖ ^ 2 + y ^ 2 = 1) (hy : 0 < y) :
    ODE.poincareFactor (ODE.poincareInv z) = y⁻¹ := by
  have hz : ‖z‖ < 1 := by
    have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hy]
    nlinarith [norm_nonneg z]
  rw [ODE.poincareFactor_poincareInv hz]
  have h1 : 1 - ‖z‖ ^ 2 = y ^ 2 := by linarith
  rw [h1, Real.sqrt_sq hy.le]

/-- On the open upper hemisphere `‖z‖ ^ 2 + y ^ 2 = 1` with `y > 0`, the `t_max` integrand equals
`y ^ ((n : ℤ) - 1)` (and `y ^ (n - 1)` when `1 ≤ n`). -/
theorem poincareFactor_poincareInv_zpow_eq_rad_of_sphere {d : ℕ} (n : ℕ)
    {z : EuclideanSpace ℝ (Fin d)} {y : ℝ} (hsph : ‖z‖ ^ 2 + y ^ 2 = 1) (hy : 0 < y) :
    ODE.poincareFactor (ODE.poincareInv z) ^ (1 - (n : ℤ)) = y ^ ((n : ℤ) - 1) := by
  rw [poincareFactor_poincareInv_eq_inv_of_sphere hsph hy, inv_zpow, ← zpow_neg, neg_sub]

private lemma aecover_Ioc_nat_Ioi :
    AECover (volume.restrict (Ioi (0 : ℝ))) atTop (fun N : ℕ ↦ Ioc (0 : ℝ) (N : ℝ)) where
  ae_eventually_mem := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    filter_upwards [eventually_ge_atTop (⌈x⌉₊ + 1)] with N hN
    refine ⟨hx, (Nat.le_ceil x).trans ?_⟩
    exact_mod_cast hN.trans' (Nat.le_succ _)
  measurableSet _ := measurableSet_Ioc

private lemma lintegral_Ioi_ofReal_eq_iSup_intervalIntegral {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_nn : ∀ τ ≥ 0, 0 ≤ g τ) :
    (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (g τ)) =
      ⨆ N : ℕ, ENNReal.ofReal (∫ τ in (0 : ℝ)..(N : ℝ), g τ) := by
  have htend : Tendsto (fun N : ℕ ↦ ∫⁻ τ in Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (g τ)) atTop
      (𝓝 (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (g τ))) := by
    simpa [Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioi, min_self] using
      aecover_Ioc_nat_Ioi.lintegral_tendsto_of_countably_generated
        (f := fun τ ↦ ENNReal.ofReal (g τ))
        (by
          have hm : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))) :=
            ((hg_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable
              measurableSet_Ioi).aemeasurable
          exact hm.ennreal_ofReal)
  have hmono : Monotone (fun N : ℕ ↦ ENNReal.ofReal (∫ τ in (0 : ℝ)..(N : ℝ), g τ)) := by
    intro m n hmn
    refine ENNReal.ofReal_le_ofReal ?_
    refine intervalIntegral.integral_mono_interval (le_rfl : (0 : ℝ) ≤ 0) (Nat.cast_nonneg m)
      (Nat.cast_le.mpr hmn)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ (hτ : τ ∈ Ioc (0 : ℝ) (n : ℝ)) ↦
        hg_nn τ hτ.1.le) ?_
    exact (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (Nat.cast_nonneg n)
  have heq : ∀ N : ℕ, (∫⁻ τ in Ioc (0 : ℝ) (N : ℝ), ENNReal.ofReal (g τ)) =
      ENNReal.ofReal (∫ τ in (0 : ℝ)..(N : ℝ), g τ) := fun N ↦ by
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hint : IntegrableOn g (Ioc 0 (N : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hN).mp
        ((hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hN)
    rw [intervalIntegral.integral_of_le hN,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ hg_nn τ hτ.1.le)]
  simp_rw [heq] at htend
  exact tendsto_nhds_unique htend (tendsto_atTop_iSup hmono)

/-- Along a finite-time blow-up solution on `[t₀, b)`, `tmaxIntegral` along the reparametrized
trajectory equals `ENNReal.ofReal (b - t₀) < ⊤` (`eq:tmax`). -/
theorem tmaxIntegral_reparam_Ico_eq {d n : ℕ} {f : PolyField d}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ b : ℝ}
    (hsol : IsSolutionOn f x (Ico t₀ b))
    {tInv : ℝ → ℝ} (h0 : tInv 0 = t₀) (hmaps : MapsTo tInv (Ici 0) (Ico t₀ b))
    (hcont : ContinuousOn tInv (Ici 0)) (htend : Tendsto tInv atTop (𝓝[<] b))
    (hd : ∀ τ ∈ Ici 0, HasDerivWithinAt tInv
      (ODE.poincareFactor (x (tInv τ)) ^ (1 - (n : ℤ))) (Ici 0) τ) :
    tmaxIntegral n (fun τ ↦ ODE.poincareDir (x (tInv τ))) = ENNReal.ofReal (b - t₀) ∧
      tmaxIntegral n (fun τ ↦ ODE.poincareDir (x (tInv τ))) < ⊤ := by
  let g : ℝ → ℝ := fun τ ↦ ODE.poincareFactor (x (tInv τ)) ^ (1 - (n : ℤ))
  have hx_cont : ContinuousOn x (Ico t₀ b) :=
    fun t ht ↦ (((isSolutionOn_iff _ _ _).mp hsol) t ht).continuousWithinAt
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((ODE.contDiff_poincareFactor (k := 0)).continuous.comp_continuousOn
      (hx_cont.comp hcont hmaps)).zpow₀ _
      fun τ _ ↦ Or.inl (ODE.poincareFactor_ne_zero (x (tInv τ)))
  have hval : tmaxIntegral n (fun τ ↦ ODE.poincareDir (x (tInv τ))) = ENNReal.ofReal (b - t₀) := by
    rw [tmaxIntegral_def]
    simp_rw [ODE.poincareInv_poincareDir]
    rw [lintegral_Ioi_ofReal_eq_iSup_intervalIntegral hg_cont
      (fun τ _ ↦ zpow_nonneg (ODE.poincareFactor_pos (x (tInv τ))).le _)]
    have hftc : ∀ N : ℕ, ∫ τ in (0 : ℝ)..(N : ℝ), g τ = tInv N - t₀ := fun N ↦ by
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hN (hcont.mono Icc_subset_Ici_self)
        (fun τ hτ ↦ (hd τ hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1))
        ((hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hN), h0]
    simp_rw [hftc]
    have htend_sub : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (tInv N - t₀)) atTop
        (𝓝 (ENNReal.ofReal (b - t₀))) :=
      (ENNReal.continuous_ofReal.tendsto (b - t₀)).comp
        ((tendsto_nhdsWithin_iff.mp htend).1.sub_const t₀ |>.comp tendsto_natCast_atTop_atTop)
    have hmono : Monotone (fun N : ℕ ↦ ENNReal.ofReal (tInv N - t₀)) := fun m n hmn ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      have hsub := hftc n
      have hsub' := hftc m
      have hpos : 0 ≤ ∫ τ in (m : ℝ)..(n : ℝ), g τ :=
        intervalIntegral.integral_nonneg hle fun τ _ ↦
          zpow_nonneg (ODE.poincareFactor_pos (x (tInv τ))).le _
      have h1 : IntervalIntegrable g volume 0 (m : ℝ) :=
        (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (Nat.cast_nonneg m)
      have h2 : IntervalIntegrable g volume (m : ℝ) (n : ℝ) :=
        (hg_cont.mono fun _ (hu : _ ∈ Icc (m : ℝ) (n : ℝ)) ↦
          (Nat.cast_nonneg m).trans hu.1).intervalIntegrable_of_Icc hle
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      linarith
    exact (tendsto_nhds_unique htend_sub (tendsto_atTop_iSup hmono)).symm
  exact ⟨hval, hval ▸ ENNReal.ofReal_lt_top⟩

/-- Along a global solution on `[t₀, ∞)`, `tmaxIntegral` along the reparametrized trajectory
equals `⊤` (`eq:tmax`). -/
theorem tmaxIntegral_reparam_Ici_eq_top {d n : ℕ} {f : PolyField d}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} (hsol : IsSolutionOn f x (Ici t₀))
    {tInv : ℝ → ℝ} (h0 : tInv 0 = t₀) (hmaps : MapsTo tInv (Ici 0) (Ici t₀))
    (hcont : ContinuousOn tInv (Ici 0)) (htend : Tendsto tInv atTop atTop)
    (hd : ∀ τ ∈ Ici 0, HasDerivWithinAt tInv
      (ODE.poincareFactor (x (tInv τ)) ^ (1 - (n : ℤ))) (Ici 0) τ) :
    tmaxIntegral n (fun τ ↦ ODE.poincareDir (x (tInv τ))) = ⊤ := by
  let g : ℝ → ℝ := fun τ ↦ ODE.poincareFactor (x (tInv τ)) ^ (1 - (n : ℤ))
  have hx_cont : ContinuousOn x (Ici t₀) :=
    fun t ht ↦ (((isSolutionOn_iff _ _ _).mp hsol) t ht).continuousWithinAt
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((ODE.contDiff_poincareFactor (k := 0)).continuous.comp_continuousOn
      (hx_cont.comp hcont hmaps)).zpow₀ _
      fun τ _ ↦ Or.inl (ODE.poincareFactor_ne_zero (x (tInv τ)))
  rw [tmaxIntegral_def]
  simp_rw [ODE.poincareInv_poincareDir]
  rw [lintegral_Ioi_ofReal_eq_iSup_intervalIntegral hg_cont
    (fun τ _ ↦ zpow_nonneg (ODE.poincareFactor_pos (x (tInv τ))).le _)]
  have hftc : ∀ N : ℕ, ∫ τ in (0 : ℝ)..(N : ℝ), g τ = tInv N - t₀ := fun N ↦ by
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hN (hcont.mono Icc_subset_Ici_self)
      (fun τ hτ ↦ (hd τ hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1))
      ((hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hN), h0]
  simp_rw [hftc]
  have hmono : Monotone (fun N : ℕ ↦ ENNReal.ofReal (tInv N - t₀)) := fun m n hmn ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hsub := hftc n
    have hsub' := hftc m
    have hpos : 0 ≤ ∫ τ in (m : ℝ)..(n : ℝ), g τ :=
      intervalIntegral.integral_nonneg hle fun τ _ ↦
        zpow_nonneg (ODE.poincareFactor_pos (x (tInv τ))).le _
    have h1 : IntervalIntegrable g volume 0 (m : ℝ) :=
      (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (Nat.cast_nonneg m)
    have h2 : IntervalIntegrable g volume (m : ℝ) (n : ℝ) :=
      (hg_cont.mono fun _ (hu : _ ∈ Icc (m : ℝ) (n : ℝ)) ↦
        (Nat.cast_nonneg m).trans hu.1).intervalIntegrable_of_Icc hle
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have htend_top : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (tInv N - t₀)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp
      ((htend.atTop_add (tendsto_const_nhds (x := -t₀))).comp tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) htend_top

/-- Exponential decay `y(τ) ≤ C e^{-α τ}` (`α > 0`, `n > 1`) implies `tmaxIntegral n z < ⊤`. -/
theorem tmaxIntegral_lt_top_of_exp_decay {d n : ℕ} (hn : 1 < n)
    {z : ℝ → EuclideanSpace ℝ (Fin d)} {y : ℝ → ℝ} {C α : ℝ} (hα : 0 < α)
    (hsph : ∀ τ ≥ 0, ‖z τ‖ ^ 2 + y τ ^ 2 = 1) (hy_pos : ∀ τ ≥ 0, 0 < y τ)
    (hdecay : ∀ τ ≥ 0, y τ ≤ C * Real.exp (-α * τ)) :
    tmaxIntegral n z < ⊤ := by
  let a : ℝ := -(α * ((n - 1 : ℕ) : ℝ))
  have ha : a < 0 := by
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
    dsimp [a]
    nlinarith
  have hC : 0 ≤ C := by
    have h0 := hdecay 0 le_rfl
    have hy0 := hy_pos 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    linarith
  have hint : IntegrableOn (fun τ : ℝ ↦ C ^ (n - 1) * Real.exp (a * τ)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul (C ^ (n - 1))
  rw [tmaxIntegral_def]
  have hle : (∫⁻ τ in Ioi (0 : ℝ),
      ENNReal.ofReal (ODE.poincareFactor (ODE.poincareInv (z τ)) ^ (1 - (n : ℤ)))) ≤
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (C ^ (n - 1) * Real.exp (a * τ)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun τ hτ ↦ ENNReal.ofReal_le_ofReal ?_
    have hτ0 : 0 ≤ τ := hτ.le
    rw [poincareFactor_poincareInv_zpow_eq_rad_of_sphere n (hsph τ hτ0) (hy_pos τ hτ0)]
    have hz : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
    rw [hz, zpow_natCast]
    calc
      y τ ^ (n - 1) ≤ (C * Real.exp (-α * τ)) ^ (n - 1) :=
        pow_le_pow_left₀ (hy_pos τ hτ0).le (hdecay τ hτ0) (n - 1)
      _ = C ^ (n - 1) * Real.exp (a * τ) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 1; congr 1
        dsimp [a]
        ring
  refine lt_of_le_of_lt hle ?_
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun τ ↦ mul_nonneg (pow_nonneg hC _) (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

/-- **Converse of `eq:tmax` (with directional and positive-orthant extraction)**: a compactified
trajectory `(z, y)` in the upper hemisphere solving `compactifiedField f n` on `[0, ∞)` with
`y(τ) → 0` and `tmaxIntegral n z < ⊤` lifts back to a finite-time blow-up solution starting at
`ODE.poincareInv (z 0)`, preserving directional convergence and eventual positive-orthant entry. -/
theorem exists_directional_blowup_of_compactified_tmax_lt_top {d n : ℕ} {f : PolyField d}
    (hn : 1 ≤ n) (hdeg : polyFieldDeg f ≤ n)
    {z : ℝ → EuclideanSpace ℝ (Fin d)} {y : ℝ → ℝ}
    (hsol : ∀ τ ∈ Ici 0, HasDerivWithinAt (fun s ↦ (z s, y s))
      (compactifiedField f n (z τ, y τ)) (Ici 0) τ)
    (hsph : ∀ τ ≥ 0, ‖z τ‖ ^ 2 + y τ ^ 2 = 1) (hy_pos : ∀ τ ≥ 0, 0 < y τ)
    (hy_zero : Tendsto y atTop (𝓝 0)) (htmax : tmaxIntegral n z < ⊤) :
    ∃ tStar : ℝ, 0 < tStar ∧ ∃ x : ℝ → EuclideanSpace ℝ (Fin d),
      x 0 = ODE.poincareInv (z 0) ∧ IsSolutionOn f x (Ico 0 tStar) ∧
        Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop ∧
        ∃ τInv : ℝ → ℝ, MapsTo τInv (Ico 0 tStar) (Ici 0) ∧
          Tendsto τInv (𝓝[<] tStar) atTop ∧
          ∀ t ∈ Ico 0 tStar, x t = ODE.poincareInv (z (τInv t)) := by
  let g : ℝ → ℝ := fun τ ↦ y τ ^ (n - 1)
  have hz_cont : ContinuousOn z (Ici 0) := fun τ hτ ↦ by
    have h1 := hasFDerivAt_fst.comp_hasDerivWithinAt τ (hsol τ hτ)
    dsimp only [Function.comp_def] at h1
    exact h1.continuousWithinAt
  have hy_cont : ContinuousOn y (Ici 0) := fun τ hτ ↦ by
    have h1 := hasFDerivAt_snd.comp_hasDerivWithinAt τ (hsol τ hτ)
    dsimp only [Function.comp_def] at h1
    exact h1.continuousWithinAt
  have hg_cont : ContinuousOn g (Ici 0) := hy_cont.pow (n - 1)
  let tPhys : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, g s
  have htPhys_deriv : ∀ τ ∈ Ici 0, HasDerivWithinAt tPhys (g τ) (Ici 0) τ := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ with rfl | hlt
    · have hint : IntervalIntegrable g volume 0 0 := IntervalIntegrable.refl
      have hIoo : Ioo (0 : ℝ) 1 ⊆ Ici 0 := Ioo_subset_Ico_self.trans Ico_subset_Ici_self
      have hmeas : StronglyMeasurableAtFilter g (𝓝[Ioi 0] 0) :=
        ⟨Ioo 0 1, Ioo_mem_nhdsGT zero_lt_one,
          (hg_cont.mono hIoo).aestronglyMeasurable measurableSet_Ioo⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas
        ((hg_cont 0 le_rfl).mono Ioi_subset_Ici_self)
    · have hint : IntervalIntegrable g volume 0 τ :=
        (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hlt.le
      have hnhds : Ici (0 : ℝ) ∈ 𝓝 τ := Ici_mem_nhds hlt
      have hmeas : StronglyMeasurableAtFilter g (𝓝 τ) :=
        ⟨Ici 0, hnhds, hg_cont.aestronglyMeasurable measurableSet_Ici⟩
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
        ((hg_cont τ hτ).continuousAt hnhds)).hasDerivWithinAt
  have htPhys_cont : ContinuousOn tPhys (Ici 0) := fun τ hτ ↦
    (htPhys_deriv τ hτ).continuousWithinAt
  have htPhys_mono : StrictMonoOn tPhys (Ici 0) := by
    intro τ₁ hτ₁ τ₂ hτ₂ h12
    have hIcc : Icc τ₁ τ₂ ⊆ Ici 0 := fun u hu ↦ hτ₁.trans hu.1
    have h1 : IntervalIntegrable g volume 0 τ₁ :=
      (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hτ₁
    have h2 : IntervalIntegrable g volume τ₁ τ₂ :=
      (hg_cont.mono hIcc).intervalIntegrable_of_Icc h12.le
    have hpos : 0 < ∫ s in τ₁..τ₂, g s :=
      intervalIntegral.integral_pos h12 (hg_cont.mono hIcc)
        (fun u hu ↦ pow_nonneg (hy_pos u (hIcc ⟨hu.1.le, hu.2⟩)).le _)
        ⟨τ₁, left_mem_Icc.mpr h12.le, pow_pos (hy_pos τ₁ hτ₁) _⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    simp only [tPhys] at *
    linarith
  have htmax_eq : tmaxIntegral n z = ⨆ N : ℕ, ENNReal.ofReal (tPhys N) := by
    rw [tmaxIntegral_def]
    have hrewrite : (∫⁻ τ in Ioi (0 : ℝ),
        ENNReal.ofReal (ODE.poincareFactor (ODE.poincareInv (z τ)) ^ (1 - (n : ℤ)))) =
        ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (g τ) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      rw [poincareFactor_poincareInv_zpow_eq_rad_of_sphere n (hsph τ hτ.le) (hy_pos τ hτ.le)]
      have hz : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
      rw [hz, zpow_natCast]
    rw [hrewrite, lintegral_Ioi_ofReal_eq_iSup_intervalIntegral hg_cont
      (fun τ hτ ↦ pow_nonneg (hy_pos τ hτ).le _)]
  let b : ℝ := (tmaxIntegral n z).toReal
  have hb_pos : 0 < b := by
    have h01 : (0 : ℝ) < tPhys ((1 : ℕ) : ℝ) := by
      simpa [tPhys, intervalIntegral.integral_same] using htPhys_mono le_rfl zero_le_one zero_lt_one
    have hle : ENNReal.ofReal (tPhys ((1 : ℕ) : ℝ)) ≤ tmaxIntegral n z := by
      rw [htmax_eq]
      exact le_iSup (fun N : ℕ ↦ ENNReal.ofReal (tPhys N)) 1
    exact lt_of_lt_of_le h01 ((ENNReal.ofReal_le_iff_le_toReal htmax.ne).mp hle)
  have htPhys_lt_b : ∀ τ ≥ 0, tPhys τ < b := fun τ hτ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt τ
    have hlt : tPhys τ < tPhys N := htPhys_mono hτ (Nat.cast_nonneg N) hN
    have hle : ENNReal.ofReal (tPhys N) ≤ tmaxIntegral n z := by
      rw [htmax_eq]
      exact le_iSup (fun M : ℕ ↦ ENNReal.ofReal (tPhys M)) N
    exact lt_of_lt_of_le hlt ((ENNReal.ofReal_le_iff_le_toReal htmax.ne).mp hle)
  have htPhys_top : Tendsto tPhys atTop (𝓝 b) := by
    have hle_b : ∀ N : ℕ, tPhys N ≤ b := fun N ↦ (htPhys_lt_b N (Nat.cast_nonneg N)).le
    have hmono : Monotone (fun N : ℕ ↦ tPhys N) := fun m n hmn ↦
      htPhys_mono.monotoneOn (Nat.cast_nonneg m) (Nat.cast_nonneg n) (Nat.cast_le.mpr hmn)
    have hsup_nn : 0 ≤ ⨆ N : ℕ, tPhys N :=
      le_trans (by simp [tPhys]) (le_ciSup ⟨b, Set.forall_mem_range.mpr hle_b⟩ 0)
    have hsup_eq : (⨆ N : ℕ, tPhys N) = b := by
      rw [← ENNReal.ofReal_eq_ofReal_iff hsup_nn ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal htmax.ne, htmax_eq]
      have hconv : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (tPhys N)) atTop
          (𝓝 (ENNReal.ofReal (⨆ N : ℕ, tPhys N))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_atTop_ciSup hmono ⟨b, Set.forall_mem_range.mpr hle_b⟩)
      exact tendsto_nhds_unique hconv (tendsto_atTop_iSup fun m n hmn ↦
        ENNReal.ofReal_le_ofReal (hmono hmn))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, b - ε < tPhys N := by
      have hlt : b - ε < ⨆ N : ℕ, tPhys N := by linarith
      exact exists_lt_of_lt_ciSup hlt
    refine ⟨N, fun τ hτ ↦ ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (htPhys_lt_b τ ((Nat.cast_nonneg N).trans hτ)))]
    have hle := htPhys_mono.monotoneOn (Nat.cast_nonneg N) ((Nat.cast_nonneg N).trans hτ) hτ
    linarith
  classical
  have hex : ∀ t ∈ Ico 0 b, ∃ τ ∈ Ici 0, tPhys τ = t := fun t ht ↦ by
    obtain ⟨M, hM0, hMt⟩ := (Filter.Eventually.and (eventually_ge_atTop (0 : ℝ))
      (htPhys_top.eventually (lt_mem_nhds ht.2))).exists
    obtain ⟨τ, hτ, hτ_eq⟩ := intermediate_value_Icc hM0 (htPhys_cont.mono fun u hu ↦ hu.1)
      ⟨by simpa [tPhys] using ht.1, hMt.le⟩
    exact ⟨τ, hτ.1, hτ_eq⟩
  let τInv : ℝ → ℝ := fun t ↦ if ht : t ∈ Ico 0 b then Classical.choose (hex t ht) else 0
  have hτInv_mem : MapsTo τInv (Ico 0 b) (Ici 0) := fun t ht ↦ by
    dsimp only [τInv]; split_ifs
    exact (Classical.choose_spec (hex t ht)).1
  have hτInv_right : ∀ t ∈ Ico 0 b, tPhys (τInv t) = t := fun t ht ↦ by
    dsimp only [τInv]; split_ifs
    exact (Classical.choose_spec (hex t ht)).2
  have hτInv_zero : τInv 0 = 0 := by
    have h0 : (0 : ℝ) ∈ Ico 0 b := ⟨le_rfl, hb_pos⟩
    exact htPhys_mono.injOn (hτInv_mem h0) le_rfl (by simpa [tPhys] using hτInv_right 0 h0)
  have hτInv_cont : ContinuousOn τInv (Ico 0 b) :=
    continuousOn_inv_of_strictMonoOn (0 : ℝ) (fun _ (ht : _ ∈ Ici 0) ↦ ht)
      (fun t (ht : t ∈ Ici 0) ε hε ↦ ⟨t + ε / 2, le_trans (mem_Ici.mp ht) (by linarith),
        by linarith, by linarith⟩)
      (fun t (ht : t ∈ Ici 0) hta ε hε ↦ ⟨(t + max 0 (t - ε)) / 2,
        mem_Ici.mpr (by linarith [le_max_left (0 : ℝ) (t - ε), mem_Ici.mp ht]),
        by linarith [le_max_right (0 : ℝ) (t - ε), max_lt hta (sub_lt_self t hε)],
        by linarith [max_lt hta (sub_lt_self t hε)]⟩)
      htPhys_mono hτInv_mem hτInv_right
  have hτInv_deriv : ∀ t ∈ Ico 0 b, HasDerivWithinAt τInv (g (τInv t))⁻¹ (Ico 0 b) t :=
    fun t ht ↦ hasDerivWithinAt_of_leftInverse ht (htPhys_deriv (τInv t) (hτInv_mem ht))
      (pow_ne_zero _ (hy_pos _ (hτInv_mem ht)).ne') hτInv_mem hτInv_right (hτInv_cont t ht)
  have hτInv_top : Tendsto τInv (𝓝[<] b) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    let M' := max M 0
    have hlt := htPhys_lt_b M' (le_max_right M 0)
    filter_upwards [Ioo_mem_nhdsLT (max_lt hlt hb_pos)] with t ht
    have ht_mem : t ∈ Ico 0 b := ⟨(le_of_lt (by
      have h0 : 0 ≤ tPhys M' := by
        simpa [tPhys] using htPhys_mono.monotoneOn le_rfl (le_max_right M 0) (le_max_right M 0)
      exact lt_of_le_of_lt (le_max_of_le_left h0) ht.1)), ht.2⟩
    have hlt_phys : tPhys M' < tPhys (τInv t) := by
      rw [hτInv_right t ht_mem]
      exact lt_of_le_of_lt (le_max_left _ _) ht.1
    have hM_lt : M' < τInv t := by
      by_contra hle
      rw [not_lt] at hle
      have h := htPhys_mono.monotoneOn (hτInv_mem ht_mem) (le_max_right M 0) hle
      linarith
    exact (le_max_left M 0).trans hM_lt.le
  let xComp : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ (y τ)⁻¹ • z τ
  have hxComp_eq : ∀ τ ≥ 0, xComp τ = ODE.poincareInv (z τ) := fun τ hτ ↦ by
    have hz_lt : ‖z τ‖ < 1 := by
      have hsq : ‖z τ‖ ^ 2 < 1 := by nlinarith [hsph τ hτ, sq_pos_of_pos (hy_pos τ hτ)]
      nlinarith [norm_nonneg (z τ)]
    have h1 : √(1 - ‖z τ‖ ^ 2) = y τ := by
      rw [show 1 - ‖z τ‖ ^ 2 = y τ ^ 2 by linarith [hsph τ hτ], Real.sqrt_sq (hy_pos τ hτ).le]
    rw [ODE.poincareInv_apply, h1]
  have hxComp_dir : ∀ τ ≥ 0, ODE.poincareDir (xComp τ) = z τ := fun τ hτ ↦ by
    have hz_lt : ‖z τ‖ < 1 := by
      have hsq : ‖z τ‖ ^ 2 < 1 := by nlinarith [hsph τ hτ, sq_pos_of_pos (hy_pos τ hτ)]
      nlinarith [norm_nonneg (z τ)]
    rw [hxComp_eq τ hτ, ODE.poincareDir_poincareInv hz_lt]
  have hxComp_rad : ∀ τ ≥ 0, ODE.poincareRad (xComp τ) = y τ := fun τ hτ ↦ by
    have hz_lt : ‖z τ‖ < 1 := by
      have hsq : ‖z τ‖ ^ 2 < 1 := by nlinarith [hsph τ hτ, sq_pos_of_pos (hy_pos τ hτ)]
      nlinarith [norm_nonneg (z τ)]
    rw [hxComp_eq τ hτ, ODE.poincareRad_poincareInv hz_lt,
      show 1 - ‖z τ‖ ^ 2 = y τ ^ 2 by linarith [hsph τ hτ], Real.sqrt_sq (hy_pos τ hτ).le]
  have hxComp_deriv : ∀ τ ∈ Ici 0,
      HasDerivWithinAt xComp (g τ • evalPolyField f (xComp τ)) (Ici 0) τ := by
    intro τ hτ
    have hz' : HasDerivWithinAt z (tangentialField f n (z τ, y τ)) (Ici 0) τ := by
      have h1 := hasFDerivAt_fst.comp_hasDerivWithinAt τ (hsol τ hτ)
      dsimp only [Function.comp_def] at h1
      change HasDerivWithinAt z (compactifiedField f n (z τ, y τ)).1 (Ici 0) τ at h1
      rwa [compactifiedField_fst] at h1
    have hy' : HasDerivWithinAt y (-y τ * ⟪z τ, rescaledField f n (z τ, y τ)⟫) (Ici 0) τ := by
      have h1 := hasFDerivAt_snd.comp_hasDerivWithinAt τ (hsol τ hτ)
      dsimp only [Function.comp_def] at h1
      change HasDerivWithinAt y (compactifiedField f n (z τ, y τ)).2 (Ici 0) τ at h1
      rwa [compactifiedField_snd] at h1
    have hy_inv' := hy'.inv (hy_pos τ hτ).ne'
    have hsmul := hy_inv'.smul hz'
    refine hsmul.congr_deriv ?_
    have hyne : y τ ≠ 0 := (hy_pos τ hτ).ne'
    have htang : tangentialField f n (z τ, y τ) =
        rescaledField f n (z τ, y τ) - ⟪z τ, rescaledField f n (z τ, y τ)⟫ • z τ := by
      rw [tangentialField_apply, ODE.sphereProject_apply]
    have hf : rescaledField f n (z τ, y τ) = y τ ^ n • evalPolyField f (xComp τ) := by
      have h := poincareRad_pow_smul_evalPolyField hdeg (xComp τ)
      rw [hxComp_dir τ hτ, hxComp_rad τ hτ] at h
      exact h.symm
    have hc : -(-y τ * ⟪z τ, rescaledField f n (z τ, y τ)⟫) / y τ ^ 2 =
        (y τ)⁻¹ * ⟪z τ, rescaledField f n (z τ, y τ)⟫ := by field_simp [hyne]
    dsimp only [Pi.inv_apply]
    rw [htang, hc, smul_sub, hf, smul_smul, smul_smul, sub_add_cancel]
    congr 1
    dsimp [g]
    have hpow : y τ ^ n = y τ * y τ ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    rw [hpow]
    field_simp [hyne]
  let x : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ xComp (τInv t)
  refine ⟨b, hb_pos, x, ?_, (isSolutionOn_iff _ _ _).mpr fun t ht ↦ ?_, ?_,
    τInv, hτInv_mem, hτInv_top, fun t ht ↦ hxComp_eq (τInv t) (hτInv_mem ht)⟩
  · simp [x, hτInv_zero, hxComp_eq 0 le_rfl]
  · have hd := (hxComp_deriv (τInv t) (hτInv_mem ht)).scomp t (hτInv_deriv t ht) hτInv_mem
    refine hd.congr_deriv ?_
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (hy_pos _ (hτInv_mem ht)).ne'), one_smul]
  · rw [← ODE.tendsto_poincareRad_zero_iff_tendsto_norm_atTop]
    refine (hy_zero.comp hτInv_top).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hb_pos] with t ht
    have ht_mem : t ∈ Ico 0 b := ⟨ht.1.le, ht.2⟩
    exact (hxComp_rad (τInv t) (hτInv_mem ht_mem)).symm

/-- Direct `eq:tmax` converse: `HasFiniteTimeBlowup f (ODE.poincareInv (z 0))`. -/
theorem hasFiniteTimeBlowup_of_tmaxIntegral_lt_top {d n : ℕ} {f : PolyField d}
    (hn : 1 ≤ n) (hdeg : polyFieldDeg f ≤ n)
    {z : ℝ → EuclideanSpace ℝ (Fin d)} {y : ℝ → ℝ}
    (hsol : ∀ τ ∈ Ici 0, HasDerivWithinAt (fun s ↦ (z s, y s))
      (compactifiedField f n (z τ, y τ)) (Ici 0) τ)
    (hsph : ∀ τ ≥ 0, ‖z τ‖ ^ 2 + y τ ^ 2 = 1) (hy_pos : ∀ τ ≥ 0, 0 < y τ)
    (hy_zero : Tendsto y atTop (𝓝 0)) (htmax : tmaxIntegral n z < ⊤) :
    HasFiniteTimeBlowup f (ODE.poincareInv (z 0)) := by
  obtain ⟨tStar, htStar, x, hx0, hx_sol, hx_blow, _⟩ :=
    exists_directional_blowup_of_compactified_tmax_lt_top hn hdeg hsol hsph hy_pos hy_zero htmax
  exact (hasFiniteTimeBlowup_iff _ _).mpr ⟨tStar, htStar, x, hx0, hx_sol, hx_blow⟩

/-- **Equation `eq:tmax` integral equivalence**: along the canonical maximal forward trajectory
starting at `x₀` (`1 ≤ n`, `deg f ≤ n`), `HasFiniteTimeBlowup f x₀` holds if and only if
`tmaxIntegral n z_τ < ⊤` along the reparametrized compactified trajectory. -/
theorem hasFiniteTimeBlowup_iff_tmaxIntegral_lt_top {d n : ℕ} {f : PolyField d}
    (hn : 1 ≤ n) (hdeg : polyFieldDeg f ≤ n) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (z : ℝ → EuclideanSpace ℝ (Fin d)) (y : ℝ → ℝ),
      z 0 = ODE.poincareDir x₀ ∧ y 0 = ODE.poincareRad x₀ ∧
      (∀ τ ≥ 0, ‖z τ‖ ^ 2 + y τ ^ 2 = 1 ∧ 0 < y τ) ∧
      (∀ τ ∈ Ici 0, HasDerivWithinAt (fun s ↦ (z s, y s))
        (compactifiedField f n (z τ, y τ)) (Ici 0) τ) ∧
      (HasFiniteTimeBlowup f x₀ ↔ tmaxIntegral n z < ⊤) := by
  have hv_lip : LocallyLipschitzOn univ (evalPolyField f) := fun _ hx ↦
    (contDiff_evalPolyField f (k := 1)).locallyLipschitz.locallyLipschitzOn hx
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ x₀) with
    ⟨x, hx_glob, _⟩ | ⟨tStar, htStar, x, _, hx_ico, _, hexit⟩
  · have hsol : IsSolutionOn f x (Ici 0) :=
      (isSolutionOn_iff _ _ _).mpr fun t ht ↦ hx_glob.hasDerivWithinAt ht
    obtain ⟨tInv, h0, hmaps, _, _, _, _, htend, hd, hc⟩ :=
      exists_compactified_reparam_Ici hn hdeg hsol
    let z : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ ODE.poincareDir (x (tInv τ))
    let y : ℝ → ℝ := fun τ ↦ ODE.poincareRad (x (tInv τ))
    have htmax_top : tmaxIntegral n z = ⊤ :=
      tmaxIntegral_reparam_Ici_eq_top hsol h0 hmaps
        (fun τ hτ ↦ (hd τ hτ).continuousWithinAt) htend hd
    have hno : ¬ HasFiniteTimeBlowup f x₀ := by
      rw [hasFiniteTimeBlowup_iff]
      rintro ⟨b, hb, x', hx'0, hx'sol, hx'blow⟩
      have heq : EqOn x' x (Ico 0 b) := ODE.eqOn_Ico_of_locallyLipschitzOn hv_lip
        ⟨hb, hx'0, fun _ _ ↦ trivial, (isSolutionOn_iff _ _ _).mp hx'sol⟩ (hx_glob.restrict_Ico hb)
      have hx_lim : Tendsto (fun t ↦ ‖x t‖) (𝓝[<] b) (𝓝 ‖x b‖) :=
        ((hx_glob.continuousOn b hb.le).continuousAt (Ici_mem_nhds hb)).norm.tendsto.mono_left
          nhdsWithin_le_nhds
      have hx'_lim : Tendsto (fun t ↦ ‖x' t‖) (𝓝[<] b) (𝓝 ‖x b‖) :=
        hx_lim.congr' (by
          filter_upwards [Ioo_mem_nhdsLT hb] with t ht
          exact congr_arg _ (heq ⟨ht.1.le, ht.2⟩).symm)
      exact not_tendsto_atTop_of_tendsto_nhds hx'_lim hx'blow
    refine ⟨z, y, ?_, ?_, fun τ _ ↦ ?_, hc, ?_⟩
    · simp [z, h0, hx_glob.apply_zero]
    · simp [y, h0, hx_glob.apply_zero]
    · exact ⟨ODE.norm_poincareDir_sq_add_poincareRad_sq _, ODE.poincareRad_pos _⟩
    · simp [hno, htmax_top]
  · have hsol : IsSolutionOn f x (Ico 0 tStar) :=
      (isSolutionOn_iff _ _ _).mpr fun t ht ↦ hx_ico.hasDerivWithinAt ht
    have hblow : Tendsto (fun t ↦ ‖x t‖) (𝓝[<] tStar) atTop :=
      ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ K)
    obtain ⟨tInv, h0, hmaps, _, _, _, _, htend, hd, hc⟩ :=
      exists_compactified_reparam_Ico hdeg htStar hsol hblow
    let z : ℝ → EuclideanSpace ℝ (Fin d) := fun τ ↦ ODE.poincareDir (x (tInv τ))
    let y : ℝ → ℝ := fun τ ↦ ODE.poincareRad (x (tInv τ))
    have htmax_lt : tmaxIntegral n z < ⊤ :=
      (tmaxIntegral_reparam_Ico_eq hsol h0 hmaps
        (fun τ hτ ↦ (hd τ hτ).continuousWithinAt) htend hd).2
    have hyes : HasFiniteTimeBlowup f x₀ :=
      (hasFiniteTimeBlowup_iff _ _).mpr ⟨tStar, htStar, x, hx_ico.apply_zero, hsol, hblow⟩
    refine ⟨z, y, ?_, ?_, fun τ _ ↦ ?_, hc, ?_⟩
    · simp [z, h0, hx_ico.apply_zero]
    · simp [y, h0, hx_ico.apply_zero]
    · exact ⟨ODE.norm_poincareDir_sq_add_poincareRad_sq _, ODE.poincareRad_pos _⟩
    · simp [hyes, htmax_lt]

end TmaxEquivalence

/-! ### 2. Proposition `prop:decomp` (`n ≤ 1`): Linear Systems Never Blow Up -/

section LinearNoBlowup

/-- Any polynomial vector field of degree `≤ 1` has at most affine-linear growth
`‖f(x)‖ ≤ C₁ * ‖x‖ + C₀`. -/
theorem exists_linear_bound_of_polyFieldDeg_le_one {d : ℕ} {f : PolyField d}
    (hdeg : polyFieldDeg f ≤ 1) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ‖evalPolyField f x‖ ≤ C₁ * ‖x‖ + C₀ := by
  have hcont : ContinuousOn (evalPolyField (homogTerm f 1)) (closedBall 0 1) :=
    (contDiff_evalPolyField (homogTerm f 1) (k := 0)).continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn hcont
  let C₀ := ‖evalPolyField (homogTerm f 0) 0‖
  refine ⟨C₀, max C₁ 0, norm_nonneg _, le_max_right _ _, fun x ↦ ?_⟩
  have hsum := sum_evalPolyField_homogTerm hdeg x
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have h0 : evalPolyField (homogTerm f 0) x = evalPolyField (homogTerm f 0) 0 := by
    have hsmul := evalPolyField_homogTerm_smul f 0 0 x
    simpa only [zero_smul, pow_zero, one_smul] using hsmul.symm
  have h1 : ‖evalPolyField (homogTerm f 1) x‖ ≤ max C₁ 0 * ‖x‖ := by
    by_cases hx : x = 0
    · have hsmul := evalPolyField_homogTerm_smul f 1 0 0
      simp only [hx, zero_smul, pow_one] at hsmul ⊢
      rw [hsmul, norm_zero, mul_zero]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
      have hsmul := evalPolyField_homogTerm_smul f 1 ‖x‖ (‖x‖⁻¹ • x)
      rw [smul_inv_smul₀ hnx.ne', pow_one] at hsmul
      rw [hsmul, norm_smul, Real.norm_of_nonneg hnx.le]
      have hb := hC₁ (‖x‖⁻¹ • x) (mem_closedBall_zero_iff.mpr hunit)
      calc
        ‖x‖ * ‖evalPolyField (homogTerm f 1) (‖x‖⁻¹ • x)‖ ≤ ‖x‖ * C₁ :=
          mul_le_mul_of_nonneg_left hb hnx.le
        _ ≤ ‖x‖ * max C₁ 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hnx.le
        _ = max C₁ 0 * ‖x‖ := mul_comm _ _
  calc
    ‖evalPolyField f x‖ = ‖evalPolyField (homogTerm f 0) x + evalPolyField (homogTerm f 1) x‖ := by
      rw [hsum]
    _ ≤ ‖evalPolyField (homogTerm f 0) x‖ + ‖evalPolyField (homogTerm f 1) x‖ := norm_add_le _ _
    _ ≤ C₀ + max C₁ 0 * ‖x‖ := by rw [h0]; exact add_le_add le_rfl h1
    _ = max C₁ 0 * ‖x‖ + C₀ := add_comm _ _

/-- **Proposition `prop:decomp` (`n ≤ 1`)**: if `deg f ≤ 1`, then the system `ẋ = f(x)` admits no
finite-time blow-up for any initial condition. -/
theorem no_blowup_of_polyFieldDeg_le_one {d : ℕ} {f : PolyField d} (hdeg : polyFieldDeg f ≤ 1) :
    ¬ SystemHasBlowup f := by
  rw [systemHasBlowup_iff]
  rintro ⟨x₀, hx₀⟩
  rcases (hasFiniteTimeBlowup_iff _ _).mp hx₀ with ⟨tStar, htStar, x, _, hsol, hblow⟩
  have hsol' := (isSolutionOn_iff _ _ _).mp hsol
  obtain ⟨C₀, C₁, hC₀, hC₁, hlin⟩ := exists_linear_bound_of_polyFieldDeg_le_one hdeg
  let K : ℝ := 2 * C₁ + C₀
  have hK : 0 ≤ K := by positivity
  let φ : ℝ → ℝ := fun t ↦ 1 + ‖x t‖ ^ 2
  have hbound : ∀ b ∈ Ioo 0 tStar, φ b ≤ φ 0 * Real.exp (K * tStar) := by
    intro b hb
    have hIcc : Icc 0 b ⊆ Ico 0 tStar := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hb.2⟩
    have hx_cont : ContinuousOn x (Icc 0 b) := fun t ht ↦
      ((hsol' t (hIcc ht)).mono hIcc).continuousWithinAt
    have hcont : ContinuousOn φ (Icc 0 b) :=
      continuousOn_const.add (hx_cont.norm.pow 2)
    have hderiv : ∀ t ∈ Ioo 0 b, HasDerivAt φ (2 * ⟪x t, evalPolyField f (x t)⟫) t := fun t ht ↦ by
      have hx : HasDerivAt x (evalPolyField f (x t)) t :=
        (hsol' t (hIcc (Ioo_subset_Icc_self ht))).hasDerivAt (Ico_mem_nhds ht.1 (ht.2.trans hb.2))
      have hsq : HasDerivAt (fun s ↦ ‖x s‖ ^ 2) (2 * ⟪x t, evalPolyField f (x t)⟫) t := by
        have h1 := (hasStrictFDerivAt_norm_sq (x t)).hasFDerivAt.comp_hasDerivAt t hx
        dsimp only [Function.comp_def] at h1
        exact h1.congr_deriv (by simp [two_smul, two_mul])
      exact ((hasDerivAt_const t (1 : ℝ)).add hsq).congr_deriv (zero_add _)
    have hineq : ∀ t ∈ Ioo 0 b, 2 * ⟪x t, evalPolyField f (x t)⟫ ≤ K * φ t := fun t _ ↦ by
      have hcs : |⟪x t, evalPolyField f (x t)⟫| ≤ ‖x t‖ * ‖evalPolyField f (x t)‖ :=
        abs_real_inner_le_norm _ _
      have h1 : ‖x t‖ * ‖evalPolyField f (x t)‖ ≤ C₁ * ‖x t‖ ^ 2 + C₀ * ‖x t‖ := by
        calc
          ‖x t‖ * ‖evalPolyField f (x t)‖ ≤ ‖x t‖ * (C₁ * ‖x t‖ + C₀) :=
            mul_le_mul_of_nonneg_left (hlin (x t)) (norm_nonneg _)
          _ = C₁ * ‖x t‖ ^ 2 + C₀ * ‖x t‖ := by ring
      have h2 : 2 * ‖x t‖ ≤ 1 + ‖x t‖ ^ 2 := by nlinarith [sq_nonneg (‖x t‖ - 1)]
      have h3 := (le_abs_self _).trans hcs
      dsimp [K, φ]
      nlinarith
    have hcmp := TauCeti.le_mul_exp_integral_of_deriv_le_mul hb.1.le hcont continuousOn_const
      intervalIntegrable_const hderiv hineq
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcmp
    refine hcmp.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by dsimp [φ]; positivity))
    linarith [mul_le_mul_of_nonneg_right hb.2.le hK]
  have hnorm_top : Tendsto φ (𝓝[<] tStar) atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hblow)
  obtain ⟨b, hb_mem, hb_gt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT htStar)
    (hnorm_top.eventually (eventually_gt_atTop (φ 0 * Real.exp (K * tStar))))).exists
  exact absurd (hbound b hb_mem) (not_le.mpr hb_gt)

/-- **Proposition `prop:decomp` (`n = 1`)**: linear systems (`deg f = 1`) admit no finite-time
blow-up for any initial condition. -/
theorem no_blowup_of_polyFieldDeg_eq_one {d : ℕ} {f : PolyField d} (hdeg : polyFieldDeg f = 1) :
    ¬ SystemHasBlowup f :=
  no_blowup_of_polyFieldDeg_le_one hdeg.le

end LinearNoBlowup

end Papers.arxiv_2607_14269
