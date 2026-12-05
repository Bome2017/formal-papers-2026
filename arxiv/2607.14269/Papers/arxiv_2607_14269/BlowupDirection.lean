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

public import Papers.arxiv_2607_14269.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Poincaré Rescaled Dynamics and Directional Equilibrium Convergence

This module formalizes the Poincaré rescaled ODE derivatives, time-reparametrization equivalence
on finite `[t₀, b)` and infinite `[t₀, ∞)` intervals (`eq:ftilde`–`eq:ytausys`), and the
directional convergence theorem (`prop:infconv`) for Graf, Kevrekidis, and Townsend, *Blow-up
Parameter Landscapes for Polynomial Dynamical Systems* (`arXiv:2607.14269v1`).

## Main declarations

* `Papers.arxiv_2607_14269.hasDerivWithinAt_poincareRad_of_isSolutionOn`,
  `Papers.arxiv_2607_14269.hasDerivWithinAt_poincareDir_of_isSolutionOn`,
  `Papers.arxiv_2607_14269.hasDerivWithinAt_poincarePair_of_isSolutionOn`: exact physical-time
  derivatives along solutions of `ẋ = f(x)`.
* `Papers.arxiv_2607_14269.hasDerivWithinAt_poincareRescaledTime_Ico`,
  `Papers.arxiv_2607_14269.hasDerivWithinAt_poincareRescaledTime_Ici`,
  `Papers.arxiv_2607_14269.strictMonoOn_poincareRescaledTime_Ico`,
  `Papers.arxiv_2607_14269.strictMonoOn_poincareRescaledTime_Ici`,
  `Papers.arxiv_2607_14269.exists_compactified_reparam_Ico`,
  `Papers.arxiv_2607_14269.exists_compactified_reparam_Ici`: rescaled time `τ(t)` monotonicity
  and exact forward-time reparametrization onto `compactifiedField f n`.
* `Papers.arxiv_2607_14269.isEquilibriumAtInf_of_directional_blowup`,
  `Papers.arxiv_2607_14269.isEquilibriumAtInf_of_directional_blowup_Ioo`,
  `Papers.arxiv_2607_14269.isEquilibriumAtInf_of_directional_growup`: Proposition `prop:infconv`
  for finite-time blow-up (`[t₀, b)`, `(a, b)`) and infinite-time grow-up (`[t₀, ∞)`).

## Source correspondence

* `BlowupLandscapesarxiv.tex`: Sections `subsec:eqinf` (`eq:ftilde`–`eq:ytausys`, `prop:infconv`,
  lines `183–234`) and Supplementary Material Section 2 (lines `606–652`).
-/

public section

open Filter Function Metric MeasureTheory Set
open scoped RealInnerProductSpace Topology ContDiff intervalIntegral

namespace Papers.arxiv_2607_14269

/-! ### 1. Poincaré Rescaled ODE Equivalence and Time Reparametrization -/

section RescaledODE

private lemma evalPolyField_eq_poincareRad_neg_zpow_smul_rescaledField {d : ℕ}
    {f : PolyField d} {n : ℕ} (hdeg : polyFieldDeg f ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalPolyField f x =
      ODE.poincareFactor x ^ (n : ℤ) •
        rescaledField f n (ODE.poincareDir x, ODE.poincareRad x) := by
  have h := poincareRad_pow_smul_evalPolyField hdeg x
  have hpow : ODE.poincareRad x ^ n ≠ 0 := pow_ne_zero n (ODE.poincareRad_ne_zero x)
  calc
    evalPolyField f x
        = (ODE.poincareRad x ^ n)⁻¹ • (ODE.poincareRad x ^ n • evalPolyField f x) :=
          (inv_smul_smul₀ hpow _).symm
    _ = ODE.poincareFactor x ^ (n : ℤ) •
          rescaledField f n (ODE.poincareDir x, ODE.poincareRad x) := by
        rw [h, ODE.poincareRad_apply, inv_pow, inv_inv, zpow_natCast]

/-- Physical-time derivative of `y(t) = poincareRad (x t)` in both the `-y^{n+2} ⟪x, f(x)⟫` and
`compactifiedField` forms (`eq:ytausys`). -/
theorem hasDerivWithinAt_poincareRad_of_isSolutionOn {d n : ℕ} {f : PolyField d}
    (hdeg : polyFieldDeg f ≤ n) {x : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ}
    (hsol : IsSolutionOn f x s) (ht : t ∈ s) :
    HasDerivWithinAt (fun u ↦ ODE.poincareRad (x u))
        (ODE.poincareFactor (x t) ^ ((n : ℤ) - 1) *
          (-(ODE.poincareRad (x t) ^ (n + 2) * ⟪x t, evalPolyField f (x t)⟫))) s t ∧
      HasDerivWithinAt (fun u ↦ ODE.poincareRad (x u))
        (ODE.poincareFactor (x t) ^ ((n : ℤ) - 1) *
          (compactifiedField f n (ODE.poincareDir (x t), ODE.poincareRad (x t))).2) s t := by
  have hsol' := (isSolutionOn_iff f x s).mp hsol
  have hd := ODE.hasDerivWithinAt_poincareRad (hsol' t ht)
  have hκ : ODE.poincareFactor (x t) ≠ 0 := ODE.poincareFactor_ne_zero (x t)
  have hy : ODE.poincareRad (x t) = (ODE.poincareFactor (x t))⁻¹ := ODE.poincareRad_apply (x t)
  have h1 : -ODE.poincareRad (x t) ^ 3 * ⟪x t, evalPolyField f (x t)⟫ =
      ODE.poincareFactor (x t) ^ ((n : ℤ) - 1) *
        (-(ODE.poincareRad (x t) ^ (n + 2) * ⟪x t, evalPolyField f (x t)⟫)) := by
    simp only [hy, zpow_sub₀ hκ, zpow_natCast, zpow_one, inv_pow]
    field_simp [hκ]
    ring
  have h2 : -(ODE.poincareRad (x t) ^ (n + 2) * ⟪x t, evalPolyField f (x t)⟫) =
      (compactifiedField f n (ODE.poincareDir (x t), ODE.poincareRad (x t))).2 := by
    rw [compactifiedField_snd]
    have hf := poincareRad_pow_smul_evalPolyField hdeg (x t)
    have hpow : ODE.poincareRad (x t) ^ (n + 2) =
        ODE.poincareRad (x t) * ODE.poincareRad (x t) * ODE.poincareRad (x t) ^ n := by ring
    calc
      -(ODE.poincareRad (x t) ^ (n + 2) * ⟪x t, evalPolyField f (x t)⟫)
          = -ODE.poincareRad (x t) *
              ⟪ODE.poincareRad (x t) • x t,
                ODE.poincareRad (x t) ^ n • evalPolyField f (x t)⟫ := by
            rw [hpow, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
            ring
      _ = -ODE.poincareRad (x t) *
            ⟪ODE.poincareDir (x t),
              rescaledField f n (ODE.poincareDir (x t), ODE.poincareRad (x t))⟫ := by
          rw [← ODE.poincareDir_eq_poincareRad_smul, hf]
  exact ⟨hd.congr_deriv h1, hd.congr_deriv (h1.trans (by rw [h2]))⟩

/-- Physical-time derivative of `z(t) = poincareDir (x t)` (`eq:zsys`). -/
theorem hasDerivWithinAt_poincareDir_of_isSolutionOn {d n : ℕ} {f : PolyField d}
    (hdeg : polyFieldDeg f ≤ n) {x : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ}
    (hsol : IsSolutionOn f x s) (ht : t ∈ s) :
    HasDerivWithinAt (fun u ↦ ODE.poincareDir (x u))
      (ODE.poincareFactor (x t) ^ ((n : ℤ) - 1) •
        tangentialField f n (ODE.poincareDir (x t), ODE.poincareRad (x t))) s t := by
  have hd := ODE.hasDerivWithinAt_poincareDir (((isSolutionOn_iff f x s).mp hsol) t ht)
  refine hd.congr_deriv ?_
  have hf := evalPolyField_eq_poincareRad_neg_zpow_smul_rescaledField hdeg (x t)
  rw [hf, ODE.sphereProject_smul_right, smul_smul, tangentialField_apply]
  congr 1
  have hκ : ODE.poincareFactor (x t) ≠ 0 := ODE.poincareFactor_ne_zero (x t)
  rw [ODE.poincareRad_apply, zpow_sub₀ hκ, zpow_natCast, zpow_one]
  field_simp [hκ]

/-- Combined physical-time derivative of `(z(t), y(t))` as `κ(x(t))^{n-1} • compactifiedField`. -/
theorem hasDerivWithinAt_poincarePair_of_isSolutionOn {d n : ℕ} {f : PolyField d}
    (hdeg : polyFieldDeg f ≤ n) {x : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ} {t : ℝ}
    (hsol : IsSolutionOn f x s) (ht : t ∈ s) :
    HasDerivWithinAt (fun u ↦ (ODE.poincareDir (x u), ODE.poincareRad (x u)))
      (ODE.poincareFactor (x t) ^ ((n : ℤ) - 1) •
        compactifiedField f n (ODE.poincareDir (x t), ODE.poincareRad (x t))) s t := by
  have h1 := hasDerivWithinAt_poincareDir_of_isSolutionOn hdeg hsol ht
  have h2 := (hasDerivWithinAt_poincareRad_of_isSolutionOn hdeg hsol ht).2
  have heq :
      (ContinuousLinearMap.toSpanSingleton ℝ
          (ODE.poincareFactor (x t) ^ ((n : ℤ) - 1) •
            tangentialField f n (ODE.poincareDir (x t), ODE.poincareRad (x t)))).prod
        (ContinuousLinearMap.toSpanSingleton ℝ
          (ODE.poincareFactor (x t) ^ ((n : ℤ) - 1) *
            (compactifiedField f n (ODE.poincareDir (x t), ODE.poincareRad (x t))).2)) =
      ContinuousLinearMap.toSpanSingleton ℝ
        (ODE.poincareFactor (x t) ^ ((n : ℤ) - 1) •
          compactifiedField f n (ODE.poincareDir (x t), ODE.poincareRad (x t))) := by
    apply ContinuousLinearMap.ext_ring
    ext1 <;> simp [compactifiedField_fst, smul_eq_mul]
  change HasFDerivWithinAt _ _ s t
  rw [← heq]
  exact h1.prodMk h2

private lemma continuousOn_poincareFactor_zpow_of_isSolutionOn {d : ℕ} {f : PolyField d}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {s : Set ℝ} (hsol : IsSolutionOn f x s) (n : ℕ) :
    ContinuousOn (fun u ↦ ODE.poincareFactor (x u) ^ ((n : ℤ) - 1)) s := by
  have hsol' := (isSolutionOn_iff f x s).mp hsol
  have hx : ContinuousOn x s := fun t ht ↦ (hsol' t ht).continuousWithinAt
  exact ((ODE.contDiff_poincareFactor (k := 0)).continuous.comp_continuousOn hx).zpow₀ _
    fun t _ ↦ Or.inl (ODE.poincareFactor_ne_zero (x t))

/-- Derivative of the rescaled time `τ(t) = ∫_{t₀}^t κ(x(s))^{n-1} ds` (`eq:taudef`) along a
solution on `[t₀, b)`. -/
theorem hasDerivWithinAt_poincareRescaledTime_Ico {d : ℕ} {f : PolyField d}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ b : ℝ} (hsol : IsSolutionOn f x (Ico t₀ b))
    (n : ℕ) {t : ℝ} (ht : t ∈ Ico t₀ b) :
    HasDerivWithinAt (ODE.poincareRescaledTime n x t₀)
      (ODE.poincareFactor (x t) ^ ((n : ℤ) - 1)) (Ico t₀ b) t := by
  let g : ℝ → ℝ := fun s ↦ ODE.poincareFactor (x s) ^ ((n : ℤ) - 1)
  have hg_cont : ContinuousOn g (Ico t₀ b) :=
    continuousOn_poincareFactor_zpow_of_isSolutionOn hsol n
  have hfn : ODE.poincareRescaledTime n x t₀ = fun u ↦ ∫ s in t₀..u, g s := by
    ext u
    exact ODE.poincareRescaledTime_def n x t₀ u
  rw [hfn]
  rcases eq_or_lt_of_le ht.1 with h_eq | hlt
  · subst t₀
    have ht_mid : t < (t + b) / 2 := by linarith [ht.2]
    have hIcc : Icc t ((t + b) / 2) ⊆ Ico t b := fun u hu ↦
      ⟨hu.1, hu.2.trans_lt (by linarith [ht.2])⟩
    have hg_Ioi : ContinuousWithinAt g (Ioi t) t :=
      (hg_cont t ⟨le_rfl, ht.2⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (Ioi t) (Iio_mem_nhds ht_mid)) fun u hu ↦
          ⟨hu.1.le, hu.2.trans (by linarith [ht.2])⟩)
    have hmeas : StronglyMeasurableAtFilter g (𝓝[Ioi t] t) := by
      refine ⟨Ioo t ((t + b) / 2), ?_, ?_⟩
      · exact mem_of_superset (inter_mem_nhdsWithin (Ioi t) (Iio_mem_nhds ht_mid))
          fun u hu ↦ ⟨hu.1, hu.2⟩
      · exact (hg_cont.mono (Ioo_subset_Icc_self.trans hIcc)).aestronglyMeasurable
          measurableSet_Ioo
    have hd : HasDerivWithinAt (fun u ↦ ∫ s in t..u, g s) (g t) (Ici t) t :=
      intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl hmeas hg_Ioi
    exact hd.mono Ico_subset_Ici_self
  · have hIcc : Icc t₀ t ⊆ Ico t₀ b := fun u hu ↦ ⟨hu.1, hu.2.trans_lt ht.2⟩
    have hint : IntervalIntegrable g volume t₀ t :=
      (hg_cont.mono hIcc).intervalIntegrable_of_Icc ht.1
    have hnhds : Ico t₀ b ∈ 𝓝 t := Ico_mem_nhds hlt ht.2
    have hmeas : StronglyMeasurableAtFilter g (𝓝 t) :=
      ⟨Ico t₀ b, hnhds, hg_cont.aestronglyMeasurable measurableSet_Ico⟩
    have hcont : ContinuousAt g t := (hg_cont t ht).continuousAt hnhds
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).hasDerivWithinAt

/-- Derivative of the rescaled time `τ(t) = ∫_{t₀}^t κ(x(s))^{n-1} ds` along a global solution on
`[t₀, ∞)`. -/
theorem hasDerivWithinAt_poincareRescaledTime_Ici {d : ℕ} {f : PolyField d}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} (hsol : IsSolutionOn f x (Ici t₀))
    (n : ℕ) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (ODE.poincareRescaledTime n x t₀)
      (ODE.poincareFactor (x t) ^ ((n : ℤ) - 1)) (Ici t₀) t := by
  have hsol' : IsSolutionOn f x (Ico t₀ (t + 1)) := (isSolutionOn_iff _ _ _).mpr fun s hs ↦
    (((isSolutionOn_iff _ _ _).mp hsol) s hs.1).mono Ico_subset_Ici_self
  have hd := hasDerivWithinAt_poincareRescaledTime_Ico hsol' n ⟨ht, lt_add_one t⟩
  exact hd.mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds (lt_add_one t)))
      fun u hu ↦ ⟨hu.1, hu.2⟩)

/-- Strict monotonicity of the rescaled time `τ(t)` on `Ico t₀ b`. -/
theorem strictMonoOn_poincareRescaledTime_Ico {d : ℕ} {f : PolyField d}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ b : ℝ} (hsol : IsSolutionOn f x (Ico t₀ b))
    (n : ℕ) : StrictMonoOn (ODE.poincareRescaledTime n x t₀) (Ico t₀ b) := by
  have hg_cont : ContinuousOn (fun s ↦ ODE.poincareFactor (x s) ^ ((n : ℤ) - 1)) (Ico t₀ b) :=
    continuousOn_poincareFactor_zpow_of_isSolutionOn hsol n
  intro t₁ ht₁ t₂ ht₂ h12
  have hIcc1 : Icc t₀ t₁ ⊆ Ico t₀ b := fun u hu ↦ ⟨hu.1, hu.2.trans_lt ht₁.2⟩
  have hIcc : Icc t₁ t₂ ⊆ Ico t₀ b := fun u hu ↦ ⟨ht₁.1.trans hu.1, hu.2.trans_lt ht₂.2⟩
  have h1 : IntervalIntegrable (fun s ↦ ODE.poincareFactor (x s) ^ ((n : ℤ) - 1)) volume t₀ t₁ :=
    (hg_cont.mono hIcc1).intervalIntegrable_of_Icc ht₁.1
  have h2 : IntervalIntegrable (fun s ↦ ODE.poincareFactor (x s) ^ ((n : ℤ) - 1)) volume t₁ t₂ :=
    (hg_cont.mono hIcc).intervalIntegrable_of_Icc h12.le
  have hpos : 0 < ∫ s in t₁..t₂, ODE.poincareFactor (x s) ^ ((n : ℤ) - 1) :=
    intervalIntegral.integral_pos h12 (hg_cont.mono hIcc)
      (fun u _ ↦ (zpow_pos (ODE.poincareFactor_pos (x u)) _).le)
      ⟨t₁, left_mem_Icc.mpr h12.le, zpow_pos (ODE.poincareFactor_pos (x t₁)) _⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  simp only [ODE.poincareRescaledTime_def] at *
  linarith

/-- Strict monotonicity of the rescaled time `τ(t)` on `Ici t₀`. -/
theorem strictMonoOn_poincareRescaledTime_Ici {d : ℕ} {f : PolyField d}
    {x : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} (hsol : IsSolutionOn f x (Ici t₀))
    (n : ℕ) : StrictMonoOn (ODE.poincareRescaledTime n x t₀) (Ici t₀) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have hsol' : IsSolutionOn f x (Ico t₀ (t₂ + 1)) := (isSolutionOn_iff _ _ _).mpr fun s hs ↦
    (((isSolutionOn_iff _ _ _).mp hsol) s hs.1).mono Ico_subset_Ici_self
  exact strictMonoOn_poincareRescaledTime_Ico hsol' n
    ⟨ht₁, h12.trans (lt_add_one t₂)⟩ ⟨ht₂, lt_add_one t₂⟩ h12

/-- Left-inverse derivative on intervals for time reparametrization. -/
theorem hasDerivWithinAt_of_leftInverse {f g : ℝ → ℝ} {s u : Set ℝ} {y₀ f' : ℝ}
    (hy₀ : y₀ ∈ u) (hf : HasDerivWithinAt f f' s (g y₀)) (hf' : f' ≠ 0)
    (hmaps : MapsTo g u s) (hfg : ∀ y ∈ u, f (g y) = y)
    (hg_cont : ContinuousWithinAt g u y₀) :
    HasDerivWithinAt g f'⁻¹ u y₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hf_slope : Tendsto (slope f (g y₀)) (𝓝[s \ {g y₀}] (g y₀)) (𝓝 f') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hf
  have hg_tend : Tendsto g (𝓝[u \ {y₀}] y₀) (𝓝[s \ {g y₀}] (g y₀)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hg_cont.mono_left (nhdsWithin_mono y₀ Set.sdiff_subset), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine ⟨hmaps hy.1, fun heq ↦ hy.2 ?_⟩
    have h0 := congr_arg f heq
    rwa [hfg y hy.1, hfg y₀ hy₀] at h0
  have hcomp := (hf_slope.inv₀ hf').comp hg_tend
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Function.comp_def, slope, vsub_eq_sub, smul_eq_mul, inv_mul_eq_div]
  rw [hfg y hy.1, hfg y₀ hy₀, inv_div]

/-- Continuity of the inverse of a strictly monotone surjection between real intervals. -/
theorem continuousOn_inv_of_strictMonoOn {τ g : ℝ → ℝ} {I J : Set ℝ} (a : ℝ)
    (hIa : ∀ t ∈ I, a ≤ t)
    (hI_right : ∀ t ∈ I, ∀ ε > 0, ∃ t' ∈ I, t < t' ∧ t' < t + ε)
    (hI_left : ∀ t ∈ I, a < t → ∀ ε > 0, ∃ t' ∈ I, t - ε < t' ∧ t' < t)
    (hτ_mono : StrictMonoOn τ I) (hg_maps : MapsTo g J I) (hfg : ∀ y ∈ J, τ (g y) = y) :
    ContinuousOn g J := by
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let t₀ := g y₀
  have ht₀ : t₀ ∈ I := hg_maps hy₀
  obtain ⟨t_hi, ht_hi_mem, ht₀_hi, ht_hi_lt⟩ := hI_right t₀ ht₀ ε hε
  have hτ_hi : y₀ < τ t_hi := by
    rw [← hfg y₀ hy₀]
    exact hτ_mono ht₀ ht_hi_mem ht₀_hi
  have hJ_mem_hi : ∀ y ∈ J, y < τ t_hi → g y < t_hi := by
    intro y hy hy_lt
    by_contra hle
    rw [not_lt] at hle
    have h1 := hτ_mono.monotoneOn ht_hi_mem (hg_maps hy) hle
    rw [hfg y hy] at h1
    linarith
  rcases eq_or_lt_of_le (hIa t₀ ht₀) with hta | hta
  · refine ⟨τ t_hi - y₀, sub_pos.mpr hτ_hi, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlt_hi : g y < t_hi := hJ_mem_hi y hy (by linarith [(abs_lt.mp hdist).2])
    have hle_lo : a ≤ g y := hIa (g y) (hg_maps hy)
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨t_lo, ht_lo_mem, ht_lo_gt, ht_lo_lt⟩ := hI_left t₀ ht₀ hta ε hε
    have hτ_lo : τ t_lo < y₀ := by
      rw [← hfg y₀ hy₀]
      exact hτ_mono ht_lo_mem ht₀ ht_lo_lt
    refine ⟨min (y₀ - τ t_lo) (τ t_hi - y₀), lt_min (sub_pos.mpr hτ_lo) (sub_pos.mpr hτ_hi),
      fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlt_hi : g y < t_hi := hJ_mem_hi y hy
      (by linarith [(abs_lt.mp hdist).2, min_le_right (y₀ - τ t_lo) (τ t_hi - y₀)])
    have hgt_lo : t_lo < g y := by
      by_contra hle
      rw [not_lt] at hle
      have h1 := hτ_mono.monotoneOn (hg_maps hy) ht_lo_mem hle
      rw [hfg y hy] at h1
      linarith [(abs_lt.mp hdist).1, min_le_left (y₀ - τ t_lo) (τ t_hi - y₀)]
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩

private lemma exists_inverse_of_Ico_to_Ici {τ τ' : ℝ → ℝ} {t₀ b : ℝ} (ht₀b : t₀ < b)
    (hτ0 : τ t₀ = 0) (hτ_cont : ContinuousOn τ (Ico t₀ b))
    (hτ_mono : StrictMonoOn τ (Ico t₀ b))
    (hτ_deriv : ∀ t ∈ Ico t₀ b, HasDerivWithinAt τ (τ' t) (Ico t₀ b) t)
    (hτ'_pos : ∀ t ∈ Ico t₀ b, 0 < τ' t)
    (hτ_top : Tendsto τ (𝓝[<] b) atTop) :
    ∃ tInv : ℝ → ℝ, tInv 0 = t₀ ∧ MapsTo tInv (Ici 0) (Ico t₀ b) ∧
      StrictMonoOn tInv (Ici 0) ∧ ContinuousOn tInv (Ici 0) ∧
      (∀ s ∈ Ici 0, τ (tInv s) = s) ∧ (∀ t ∈ Ico t₀ b, tInv (τ t) = t) ∧
      Tendsto tInv atTop (𝓝[<] b) ∧
      ∀ s ∈ Ici 0, HasDerivWithinAt tInv (τ' (tInv s))⁻¹ (Ici 0) s := by
  classical
  have hex : ∀ s ∈ Ici (0 : ℝ), ∃ t ∈ Ico t₀ b, τ t = s := by
    intro s hs
    obtain ⟨t₁, ht₁_ico, hts⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ht₀b)
      (hτ_top.eventually (eventually_ge_atTop s))).exists
    have hIcc : Icc t₀ t₁ ⊆ Ico t₀ b := fun u hu ↦ ⟨hu.1, hu.2.trans_lt ht₁_ico.2⟩
    have him := intermediate_value_Icc ht₁_ico.1.le (hτ_cont.mono hIcc)
      ⟨by rwa [hτ0], hts⟩
    rcases him with ⟨t, ht, hτt⟩
    exact ⟨t, hIcc ht, hτt⟩
  let tInv : ℝ → ℝ := fun s ↦ if hs : s ∈ Ici 0 then Classical.choose (hex s hs) else t₀
  have htInv_mem : MapsTo tInv (Ici 0) (Ico t₀ b) := fun s hs ↦ by
    dsimp only [tInv]; split_ifs
    exact (Classical.choose_spec (hex s hs)).1
  have htInv_right : ∀ s ∈ Ici 0, τ (tInv s) = s := fun s hs ↦ by
    dsimp only [tInv]; split_ifs
    exact (Classical.choose_spec (hex s hs)).2
  have htInv_left : ∀ t ∈ Ico t₀ b, tInv (τ t) = t := fun t ht ↦ by
    have hs : τ t ∈ Ici 0 := by rw [← hτ0]; exact hτ_mono.monotoneOn ⟨le_rfl, ht₀b⟩ ht ht.1
    exact hτ_mono.injOn (htInv_mem hs) ht (htInv_right (τ t) hs)
  have htInv_mono : StrictMonoOn tInv (Ici 0) := by
    intro s₁ hs₁ s₂ hs₂ h12
    by_contra hle
    rw [not_lt] at hle
    have h := hτ_mono.monotoneOn (htInv_mem hs₂) (htInv_mem hs₁) hle
    rw [htInv_right s₁ hs₁, htInv_right s₂ hs₂] at h
    linarith
  have htInv_cont : ContinuousOn tInv (Ici 0) :=
    continuousOn_inv_of_strictMonoOn t₀
      (fun _ (ht : _ ∈ Ico t₀ b) ↦ ht.1)
      (fun t (ht : t ∈ Ico t₀ b) ε hε ↦ ⟨(t + min (t + ε) b) / 2,
        ⟨by linarith [ht.1, le_min (by linarith : t ≤ t + ε) ht.2.le],
          by linarith [ht.2, min_le_right (t + ε) b]⟩,
        by linarith [lt_min (lt_add_of_pos_right t hε) ht.2],
        by linarith [min_le_left (t + ε) b]⟩)
      (fun t (ht : t ∈ Ico t₀ b) hta ε hε ↦ ⟨(t + max t₀ (t - ε)) / 2,
        ⟨by linarith [le_max_left t₀ (t - ε), ht.1],
          by linarith [ht.2, max_lt hta (sub_lt_self t hε)]⟩,
        by linarith [le_max_right t₀ (t - ε), max_lt hta (sub_lt_self t hε)],
        by linarith [max_lt hta (sub_lt_self t hε)]⟩)
      hτ_mono htInv_mem htInv_right
  have htInv_tend : Tendsto tInv atTop (𝓝[<] b) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_ge_atTop 0 |>.mono fun s hs ↦ (htInv_mem hs).2⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    let t₁ := max t₀ (b - ε / 2)
    have ht₁ : t₁ ∈ Ico t₀ b := ⟨le_max_left _ _, max_lt ht₀b (by linarith)⟩
    refine ⟨max (τ t₁) 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right _ _).trans hs
    have hlt : t₁ ≤ tInv s := by
      by_contra hlt'
      rw [not_le] at hlt'
      have h := hτ_mono (htInv_mem hs0) ht₁ hlt'
      rw [htInv_right s hs0] at h
      linarith [le_max_left (τ t₁) 0]
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (htInv_mem hs0).2)]
    linarith [le_max_right t₀ (b - ε / 2)]
  refine ⟨tInv, ?_, htInv_mem, htInv_mono, htInv_cont, htInv_right, htInv_left, htInv_tend, ?_⟩
  · simpa [hτ0] using htInv_left t₀ ⟨le_rfl, ht₀b⟩
  · intro s hs
    exact hasDerivWithinAt_of_leftInverse hs (hτ_deriv (tInv s) (htInv_mem hs))
      (hτ'_pos (tInv s) (htInv_mem hs)).ne' htInv_mem htInv_right (htInv_cont s hs)

private lemma exists_inverse_of_Ici_to_Ici {τ τ' : ℝ → ℝ} {t₀ : ℝ}
    (hτ0 : τ t₀ = 0) (hτ_cont : ContinuousOn τ (Ici t₀))
    (hτ_mono : StrictMonoOn τ (Ici t₀))
    (hτ_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt τ (τ' t) (Ici t₀) t)
    (hτ'_pos : ∀ t ∈ Ici t₀, 0 < τ' t)
    (hτ_top : Tendsto τ atTop atTop) :
    ∃ tInv : ℝ → ℝ, tInv 0 = t₀ ∧ MapsTo tInv (Ici 0) (Ici t₀) ∧
      StrictMonoOn tInv (Ici 0) ∧ ContinuousOn tInv (Ici 0) ∧
      (∀ s ∈ Ici 0, τ (tInv s) = s) ∧ (∀ t ∈ Ici t₀, tInv (τ t) = t) ∧
      Tendsto tInv atTop atTop ∧
      ∀ s ∈ Ici 0, HasDerivWithinAt tInv (τ' (tInv s))⁻¹ (Ici 0) s := by
  classical
  have hex : ∀ s ∈ Ici (0 : ℝ), ∃ t ∈ Ici t₀, τ t = s := by
    intro s hs
    obtain ⟨t₁, ht₁, hts⟩ := (Filter.Eventually.and (eventually_ge_atTop t₀)
      (hτ_top.eventually (eventually_ge_atTop s))).exists
    have hIcc : Icc t₀ t₁ ⊆ Ici t₀ := fun u hu ↦ hu.1
    obtain ⟨t, ht, hτt⟩ := intermediate_value_Icc ht₁ (hτ_cont.mono hIcc) ⟨by rwa [hτ0], hts⟩
    exact ⟨t, hIcc ht, hτt⟩
  let tInv : ℝ → ℝ := fun s ↦ if hs : s ∈ Ici 0 then Classical.choose (hex s hs) else t₀
  have htInv_mem : MapsTo tInv (Ici 0) (Ici t₀) := fun s hs ↦ by
    dsimp only [tInv]; split_ifs
    exact (Classical.choose_spec (hex s hs)).1
  have htInv_right : ∀ s ∈ Ici 0, τ (tInv s) = s := fun s hs ↦ by
    dsimp only [tInv]; split_ifs
    exact (Classical.choose_spec (hex s hs)).2
  have htInv_left : ∀ t ∈ Ici t₀, tInv (τ t) = t := fun t ht ↦ by
    have hs : τ t ∈ Ici 0 := by rw [← hτ0]; exact hτ_mono.monotoneOn le_rfl ht ht
    exact hτ_mono.injOn (htInv_mem hs) ht (htInv_right (τ t) hs)
  have htInv_mono : StrictMonoOn tInv (Ici 0) := by
    intro s₁ hs₁ s₂ hs₂ h12
    by_contra hle
    rw [not_lt] at hle
    have h := hτ_mono.monotoneOn (htInv_mem hs₂) (htInv_mem hs₁) hle
    rw [htInv_right s₁ hs₁, htInv_right s₂ hs₂] at h
    linarith
  have htInv_cont : ContinuousOn tInv (Ici 0) :=
    continuousOn_inv_of_strictMonoOn t₀ (fun _ (ht : _ ∈ Ici t₀) ↦ ht)
      (fun t (ht : t ∈ Ici t₀) ε hε ↦ ⟨t + ε / 2, le_trans (mem_Ici.mp ht) (by linarith),
        by linarith, by linarith⟩)
      (fun t (ht : t ∈ Ici t₀) hta ε hε ↦ ⟨(t + max t₀ (t - ε)) / 2,
        mem_Ici.mpr (by linarith [le_max_left t₀ (t - ε), mem_Ici.mp ht]),
        by linarith [le_max_right t₀ (t - ε), max_lt hta (sub_lt_self t hε)],
        by linarith [max_lt hta (sub_lt_self t hε)]⟩)
      hτ_mono htInv_mem htInv_right
  have htInv_tend : Tendsto tInv atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    rw [eventually_atTop]
    let t₁ := max B t₀
    refine ⟨max (τ t₁) 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right _ _).trans hs
    by_contra hlt
    rw [not_le] at hlt
    have h := hτ_mono (htInv_mem hs0) (le_max_right B t₀) (lt_of_lt_of_le hlt (le_max_left B t₀))
    rw [htInv_right s hs0] at h
    linarith [le_max_left (τ t₁) 0]
  refine ⟨tInv, ?_, htInv_mem, htInv_mono, htInv_cont, htInv_right, htInv_left, htInv_tend, ?_⟩
  · simpa [hτ0] using htInv_left t₀ le_rfl
  · intro s hs
    exact hasDerivWithinAt_of_leftInverse hs (hτ_deriv (tInv s) (htInv_mem hs))
      (hτ'_pos (tInv s) (htInv_mem hs)).ne' htInv_mem htInv_right (htInv_cont s hs)

/-- Reparametrization of a finite-time blow-up solution on `[t₀, b)` into a global solution on
`[0, ∞)` of `compactifiedField f n` (`eq:tausys`, `eq:ytausys`). -/
theorem exists_compactified_reparam_Ico {d n : ℕ} {f : PolyField d}
    (hdeg : polyFieldDeg f ≤ n) {x : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ b : ℝ} (ht₀b : t₀ < b)
    (hsol : IsSolutionOn f x (Ico t₀ b))
    (hblow : Tendsto (fun t ↦ ‖x t‖) (𝓝[<] b) atTop) :
    ∃ tInv : ℝ → ℝ, tInv 0 = t₀ ∧ MapsTo tInv (Ici 0) (Ico t₀ b) ∧
      StrictMonoOn tInv (Ici 0) ∧ ContinuousOn tInv (Ici 0) ∧
      (∀ τ ∈ Ici 0, ODE.poincareRescaledTime n x t₀ (tInv τ) = τ) ∧
      (∀ t ∈ Ico t₀ b, tInv (ODE.poincareRescaledTime n x t₀ t) = t) ∧
      Tendsto tInv atTop (𝓝[<] b) ∧
      (∀ τ ∈ Ici 0, HasDerivWithinAt tInv
        (ODE.poincareFactor (x (tInv τ)) ^ (1 - (n : ℤ))) (Ici 0) τ) ∧
      (∀ τ ∈ Ici 0, HasDerivWithinAt
        (fun s ↦ (ODE.poincareDir (x (tInv s)), ODE.poincareRad (x (tInv s))))
        (compactifiedField f n
          (ODE.poincareDir (x (tInv τ)), ODE.poincareRad (x (tInv τ)))) (Ici 0) τ) := by
  have hτ_deriv : ∀ t ∈ Ico t₀ b, HasDerivWithinAt (ODE.poincareRescaledTime n x t₀)
      (ODE.poincareFactor (x t) ^ ((n : ℤ) - 1)) (Ico t₀ b) t :=
    fun _ ht ↦ hasDerivWithinAt_poincareRescaledTime_Ico hsol n ht
  have hτ_cont : ContinuousOn (ODE.poincareRescaledTime n x t₀) (Ico t₀ b) :=
    fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  have hτ_top : Tendsto (ODE.poincareRescaledTime n x t₀) (𝓝[<] b) atTop :=
    ODE.tendsto_poincareRescaledTime_atTop_of_blowup
      (poincareRad_pow_smul_evalPolyField hdeg) (exists_bound_inner_rescaledField f n)
      ht₀b ((isSolutionOn_iff _ _ _).mp hsol) hblow
  obtain ⟨tInv, h0, hmaps, hmono, hcont, hr, hl, htend, hd⟩ := exists_inverse_of_Ico_to_Ici ht₀b
    (ODE.poincareRescaledTime_same n x t₀) hτ_cont (strictMonoOn_poincareRescaledTime_Ico hsol n)
    hτ_deriv (fun t _ ↦ zpow_pos (ODE.poincareFactor_pos (x t)) _) hτ_top
  refine ⟨tInv, h0, hmaps, hmono, hcont, hr, hl, htend, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · refine (hd τ hτ).congr_deriv ?_
    rw [← zpow_neg, neg_sub]
  · have hdt := (hasDerivWithinAt_poincarePair_of_isSolutionOn hdeg hsol (hmaps hτ)).scomp τ
      (hd τ hτ) hmaps
    refine hdt.congr_deriv ?_
    exact inv_smul_smul₀ (zpow_ne_zero _ (ODE.poincareFactor_ne_zero (x (tInv τ)))) _

/-- Reparametrization of a global solution on `[t₀, ∞)` into a global solution on `[0, ∞)` of
`compactifiedField f n` when `1 ≤ n` (`eq:tausys`, `eq:ytausys`). -/
theorem exists_compactified_reparam_Ici {d n : ℕ} {f : PolyField d}
    (hn : 1 ≤ n) (hdeg : polyFieldDeg f ≤ n) {x : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hsol : IsSolutionOn f x (Ici t₀)) :
    ∃ tInv : ℝ → ℝ, tInv 0 = t₀ ∧ MapsTo tInv (Ici 0) (Ici t₀) ∧
      StrictMonoOn tInv (Ici 0) ∧ ContinuousOn tInv (Ici 0) ∧
      (∀ τ ∈ Ici 0, ODE.poincareRescaledTime n x t₀ (tInv τ) = τ) ∧
      (∀ t ∈ Ici t₀, tInv (ODE.poincareRescaledTime n x t₀ t) = t) ∧
      Tendsto tInv atTop atTop ∧
      (∀ τ ∈ Ici 0, HasDerivWithinAt tInv
        (ODE.poincareFactor (x (tInv τ)) ^ (1 - (n : ℤ))) (Ici 0) τ) ∧
      (∀ τ ∈ Ici 0, HasDerivWithinAt
        (fun s ↦ (ODE.poincareDir (x (tInv s)), ODE.poincareRad (x (tInv s))))
        (compactifiedField f n
          (ODE.poincareDir (x (tInv τ)), ODE.poincareRad (x (tInv τ)))) (Ici 0) τ) := by
  have hτ_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt (ODE.poincareRescaledTime n x t₀)
      (ODE.poincareFactor (x t) ^ ((n : ℤ) - 1)) (Ici t₀) t :=
    fun _ ht ↦ hasDerivWithinAt_poincareRescaledTime_Ici hsol n ht
  have hτ_cont : ContinuousOn (ODE.poincareRescaledTime n x t₀) (Ici t₀) :=
    fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  have hτ_top : Tendsto (ODE.poincareRescaledTime n x t₀) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-t₀) tendsto_id)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [ODE.poincareRescaledTime_of_one_le hn]
    have hle : ∫ _ in t₀..t, (1 : ℝ) ≤ ∫ s in t₀..t, ODE.poincareFactor (x s) ^ (n - 1) := by
      refine intervalIntegral.integral_mono_on ht intervalIntegrable_const ?_ fun s _ ↦ ?_
      · exact ((continuousOn_poincareFactor_zpow_of_isSolutionOn hsol n).mono
          Icc_subset_Ici_self).congr (fun s _ ↦ by
            have hz : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
            rw [← zpow_natCast, ← hz]) |>.intervalIntegrable_of_Icc ht
      · exact one_le_pow₀ (ODE.one_le_poincareFactor (x s))
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle
    change id t + -t₀ ≤ ∫ s in t₀..t, ODE.poincareFactor (x s) ^ (n - 1)
    linarith [show id t = t from rfl]
  obtain ⟨tInv, h0, hmaps, hmono, hcont, hr, hl, htend, hd⟩ := exists_inverse_of_Ici_to_Ici
    (ODE.poincareRescaledTime_same n x t₀) hτ_cont (strictMonoOn_poincareRescaledTime_Ici hsol n)
    hτ_deriv (fun t _ ↦ zpow_pos (ODE.poincareFactor_pos (x t)) _) hτ_top
  refine ⟨tInv, h0, hmaps, hmono, hcont, hr, hl, htend, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · refine (hd τ hτ).congr_deriv ?_
    rw [← zpow_neg, neg_sub]
  · have hdt := (hasDerivWithinAt_poincarePair_of_isSolutionOn hdeg hsol (hmaps hτ)).scomp τ
      (hd τ hτ) hmaps
    refine hdt.congr_deriv ?_
    exact inv_smul_smul₀ (zpow_ne_zero _ (ODE.poincareFactor_ne_zero (x (tInv τ)))) _

end RescaledODE

/-! ### 2. Proposition `prop:infconv`: Directional Convergence to Equilibria at Infinity -/

section PropInfConv

/-- **Proposition `prop:infconv` (finite-time half-open interval)**: if `deg f ≤ n` and a solution
`x` on `[t₀, b)` satisfies `‖x t‖ → +∞` and `‖x t‖⁻¹ • x t → zStar` as `t ↑ b`, then `zStar` is
an equilibrium at infinity. -/
theorem isEquilibriumAtInf_of_directional_blowup {d n : ℕ} {f : PolyField d}
    (hdeg : polyFieldDeg f ≤ n) {x : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ b : ℝ} (ht₀b : t₀ < b)
    (hsol : IsSolutionOn f x (Ico t₀ b))
    (hblow : Tendsto (fun t ↦ ‖x t‖) (𝓝[<] b) atTop)
    {zStar : EuclideanSpace ℝ (Fin d)}
    (hdir : Tendsto (fun t ↦ ‖x t‖⁻¹ • x t) (𝓝[<] b) (𝓝 zStar)) :
    IsEquilibriumAtInf f n zStar := by
  have hres := ODE.sphereProject_eq_zero_of_directional_blowup
    ((contDiff_rescaledField f n (k := 0)).continuous.continuousOn)
    (poincareRad_pow_smul_evalPolyField hdeg) (exists_bound_inner_rescaledField f n)
    ht₀b ((isSolutionOn_iff _ _ _).mp hsol) hblow hdir
  exact (isEquilibriumAtInf_iff f n zStar).mpr
    ⟨hres.1, by simpa [infTangentialField_apply] using hres.2⟩

/-- **Proposition `prop:infconv` (open interval `(a, b)`)**: if `x` solves `f` on `(a, b)` (`a < b`)
with `‖x t‖ → +∞` and `‖x t‖⁻¹ • x t → zStar` as `t ↑ b`, then `zStar` is an equilibrium at
infinity. -/
theorem isEquilibriumAtInf_of_directional_blowup_Ioo {d n : ℕ} {f : PolyField d}
    (hdeg : polyFieldDeg f ≤ n) {x : ℝ → EuclideanSpace ℝ (Fin d)} {a b : ℝ} (hab : a < b)
    (hsol : IsSolutionOn f x (Ioo a b))
    (hblow : Tendsto (fun t ↦ ‖x t‖) (𝓝[<] b) atTop)
    {zStar : EuclideanSpace ℝ (Fin d)}
    (hdir : Tendsto (fun t ↦ ‖x t‖⁻¹ • x t) (𝓝[<] b) (𝓝 zStar)) :
    IsEquilibriumAtInf f n zStar := by
  let t₀ := (a + b) / 2
  have ht₀ : t₀ = (a + b) / 2 := rfl
  have hIco : Ico t₀ b ⊆ Ioo a b := fun t ht ↦ ⟨by linarith [ht₀, ht.1, hab], ht.2⟩
  have hsol_ico : IsSolutionOn f x (Ico t₀ b) := (isSolutionOn_iff _ _ _).mpr fun t ht ↦
    (((isSolutionOn_iff _ _ _).mp hsol) t (hIco ht)).mono hIco
  exact isEquilibriumAtInf_of_directional_blowup hdeg (by linarith [ht₀, hab]) hsol_ico hblow hdir

/-- **Proposition `prop:infconv` (grow-up trajectory on `[t₀, ∞)`)**: if `deg f ≤ n` and a global
solution `x` on `[t₀, ∞)` satisfies `‖x t‖ → +∞` and `‖x t‖⁻¹ • x t → zStar` as `t → +∞`, then
`zStar` is an equilibrium at infinity. -/
theorem isEquilibriumAtInf_of_directional_growup {d n : ℕ} {f : PolyField d}
    (hdeg : polyFieldDeg f ≤ n) {x : ℝ → EuclideanSpace ℝ (Fin d)} {t₀ : ℝ}
    (hgrow : HasGrowUp f t₀ x)
    {zStar : EuclideanSpace ℝ (Fin d)}
    (hdir : Tendsto (fun t ↦ ‖x t‖⁻¹ • x t) atTop (𝓝 zStar)) :
    IsEquilibriumAtInf f n zStar := by
  have hgrow' := (hasGrowUp_iff _ _ _).mp hgrow
  have hres := ODE.sphereProject_eq_zero_of_directional_growup
    ((contDiff_rescaledField f n (k := 0)).continuous.continuousOn)
    (poincareRad_pow_smul_evalPolyField hdeg) (exists_bound_inner_rescaledField f n)
    ((isSolutionOn_iff _ _ _).mp hgrow'.1) hgrow'.2 hdir
  exact (isEquilibriumAtInf_iff f n zStar).mpr
    ⟨hres.1, by simpa [infTangentialField_apply] using hres.2⟩

end PropInfConv

end Papers.arxiv_2607_14269
