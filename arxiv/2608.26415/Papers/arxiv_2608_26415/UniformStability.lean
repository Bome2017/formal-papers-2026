module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau, Hansol Park, "Stability
   of equilibria of an aggregation-diffusion energy on sphere", arXiv:2608.26415v1,
   https://arxiv.org/abs/2608.26415v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26415.FirstOrderStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Directional Stability of the Uniform Equilibrium (`S^d`)

Parseval/Bessel first-harmonic remainder identity and complete directional stability and instability
classification of the uniform density `uniformDensity d` across all `d : ℕ`, `m > 1`, and
`κ : ℝ` (including the fourth-order threshold sign at `κ = kappa1 d m`), under standard Lean
axioms.

## Main declarations

* **First-harmonic Parseval remainder**: `integral_sub_firstHarmonic_sq`,
  `norm_firstMoment_sq_le_integral_sq`, `norm_firstMoment_sq_eq_iff`.
* **Uniform equilibrium stability classification**: `uniformDensity_isStrictlyStable_of_lt_kappa1`,
  `uniformDensity_isStable_of_lt_kappa1`, `uniformDensity_isUnstable_of_kappa1_lt`,
  `uniformDensity_isStrictlyStable_at_kappa1_of_lt_two`,
  `uniformDensity_isUnstable_at_kappa1_of_two_lt_lt_three`,
  `uniformDensity_isStable_at_kappa1_of_le_two`, `uniformDensity_isStable_at_kappa1_of_three_le`,
  `uniformDensity_isStrictlyStable_at_kappa1_of_three_lt`, `uniformDensity_isStable_iff`,
  `uniformDensity_isUnstable_iff`.

## Source correspondence

* `main.tex` (`arXiv:2608.26415v1`), Subsection 2.2: Proposition 2.1.

## Formalization Notes

* In `arXiv:2608.26415v1`, Proposition 2.1 (`main.tex` lines 322–330,
  restating Fetecau–Park–Vaidya 2025, Prop. 3.1) claims stability of `uniformDensity d` for all
  `κ ≤ κ₁`. At `κ = κ₁`, first-harmonic perturbations have vanishing second and third variations
  and fourth-order sign `m (m - 1) (m - 2) (m - 3)`: stable for `1 < m ≤ 2` or `3 ≤ m`, unstable
  for `2 < m < 3` (`uniformDensity_isUnstable_at_kappa1_of_two_lt_lt_three`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2608_26415

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Calculus Helpers and Parseval First-Harmonic Remainder -/

private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ f' t) : 0 ≤ f T := by
  simpa [hf0] using monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hnn t (interior_subset ht)) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT

private theorem pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf0 : f 0 = 0)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Ioo 0 T, 0 < f' t) : 0 < f T := by
  simpa [hf0] using strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hpos t (by rwa [interior_Icc] at ht)) ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT

private theorem pos_of_hasDerivAt_four {g₀ g₁ g₂ g₃ g₄ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hz : g₀ 0 = 0 ∧ g₁ 0 = 0 ∧ g₂ 0 = 0 ∧ g₃ 0 = 0)
    (hd : ∀ s ∈ Icc 0 T, HasDerivAt g₀ (g₁ s) s ∧ HasDerivAt g₁ (g₂ s) s ∧
      HasDerivAt g₂ (g₃ s) s ∧ HasDerivAt g₃ (g₄ s) s)
    (h4 : ∀ s ∈ Icc 0 T, 0 < g₄ s) : 0 < g₀ T := by
  have step {f f' : ℝ → ℝ} (hf0 : f 0 = 0) (hdf : ∀ s ∈ Icc 0 T, HasDerivAt f (f' s) s)
      (hfp : ∀ s ∈ Ioo 0 T, 0 < f' s) : ∀ s ∈ Ioo 0 T, 0 < f s := fun s hs ↦
    pos_of_hasDerivAt_pos hs.1 hf0 (fun r hr ↦ hdf r ⟨hr.1, hr.2.trans hs.2.le⟩)
      (fun r hr ↦ hfp r ⟨hr.1, hr.2.trans_le hs.2.le⟩)
  exact pos_of_hasDerivAt_pos hT hz.1 (fun r hr ↦ (hd r hr).1) <|
    step hz.2.1 (fun r hr ↦ (hd r hr).2.1) <| step hz.2.2.1 (fun r hr ↦ (hd r hr).2.2.1) <|
      step hz.2.2.2 (fun r hr ↦ (hd r hr).2.2.2) fun r hr ↦ h4 r ⟨hr.1.le, hr.2.le⟩

private theorem rpow_sub_ge_deriv_mul {m r s : ℝ} (hm : 1 < m) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (m / (m - 1)) * r ^ (m - 1) * (s - r) ≤ (1 / (m - 1)) * (s ^ m - r ^ m) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm; have hm0 : 0 < m / (m - 1) := div_pos (by linarith) hm1
  let f : ℝ → ℝ := fun t ↦ (1 / (m - 1)) * (t ^ m - r ^ m) - (m / (m - 1)) * r ^ (m - 1) * (t - r)
  let f' : ℝ → ℝ := fun t ↦ (m / (m - 1)) * (t ^ (m - 1) - r ^ (m - 1))
  have hdf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
    ((((Real.hasDerivAt_rpow_const (x := t) (p := m) (Or.inr hm.le)).sub_const
      (r ^ m)).const_mul (1 / (m - 1))).sub (((hasDerivAt_id t).sub_const r).const_mul
      ((m / (m - 1)) * r ^ (m - 1)))).congr_deriv (by simp only [f']; ring)
  suffices 0 ≤ f s by simp only [f] at this; linarith
  have hfr : f r = 0 := by simp [f]
  rcases le_total r s with hrs | hsr
  · simpa [hfr] using monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r s)
      (fun t _ ↦ (hdf t).continuousAt.continuousWithinAt) (fun t _ ↦ (hdf t).hasDerivWithinAt)
      (fun t ht ↦ mul_nonneg hm0.le (sub_nonneg.mpr
        (Real.rpow_le_rpow hr (interior_subset ht).1 hm1.le))) ⟨le_rfl, hrs⟩ ⟨hrs, le_rfl⟩ hrs
  · have hle : (-f) s ≤ (-f) r := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s r)
      (fun t _ ↦ (hdf t).neg.continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdf t).neg.hasDerivWithinAt)
      (fun t ht ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hm0.le (sub_nonpos.mpr
        (Real.rpow_le_rpow (hs.trans (interior_subset ht).1) (interior_subset ht).2 hm1.le))))
      ⟨le_rfl, hsr⟩ ⟨hsr, le_rfl⟩ hsr
    change -f s ≤ -f r at hle; linarith

private theorem integrable_of_integrable_sq {d : ℕ} {ψ : UnitSphere d → ℝ}
    (hψ : AEStronglyMeasurable ψ (sphereMeasure d))
    (hψ2 : Integrable (fun x ↦ ψ x ^ 2) (sphereMeasure d)) : Integrable ψ (sphereMeasure d) :=
  (hψ2.add (integrable_const 1)).mono' hψ (ae_of_all _ fun x ↦ by
    change |ψ x| ≤ ψ x ^ 2 + 1; nlinarith [sq_abs (ψ x), sq_nonneg (|ψ x| - 1)])

private theorem integral_sq_pos_of_not_ae_zero {d : ℕ} {ψ : UnitSphere d → ℝ}
    (hψ2 : Integrable (fun x ↦ ψ x ^ 2) (sphereMeasure d)) (hne : ¬ (ψ =ᵐ[sphereMeasure d] 0)) :
    0 < ∫ x, ψ x ^ 2 ∂sphereMeasure d := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hψ2,
    pos_iff_ne_zero]
  intro hnull; apply hne; rw [EventuallyEq, ae_iff]
  exact measure_mono_null (fun _ hx ↦ pow_ne_zero 2 hx) hnull

/-- Spherical first-harmonic Bessel/Parseval remainder identity on `UnitSphere d`. -/
theorem integral_sub_firstHarmonic_sq {d : ℕ} {ψ : UnitSphere d → ℝ}
    (hψ : AEStronglyMeasurable ψ (sphereMeasure d))
    (hψ2 : Integrable (fun x ↦ ψ x ^ 2) (sphereMeasure d)) :
    ∫ x, (ψ x - (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) *
        ⟪firstMoment d ψ, (x : AmbientSpace d)⟫) ^ 2 ∂sphereMeasure d =
      (∫ x, ψ x ^ 2 ∂sphereMeasure d) -
        (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) * ‖firstMoment d ψ‖ ^ 2 := by
  have hint_ψ := integrable_of_integrable_sq hψ hψ2
  let c : ℝ := ((d : ℝ) + 1) / TauCeti.roundSphereVolume d; let v := firstMoment d ψ
  have hint_cross : Integrable (fun x : UnitSphere d ↦ ψ x * ⟪v, x.1⟫) (sphereMeasure d) := by
    simpa [mul_comm] using
      integrable_continuous_mul (continuous_const.inner continuous_subtype_val) hint_ψ
  have hint_sub1 : Integrable (fun x : UnitSphere d ↦ ψ x ^ 2 - (2 * c) * (ψ x * ⟪v, x.1⟫))
      (sphereMeasure d) := hψ2.sub (hint_cross.const_mul (2 * c))
  have hint_lin2 : Integrable (fun x : UnitSphere d ↦ c ^ 2 * ⟪v, x.1⟫ ^ 2) (sphereMeasure d) :=
    (integrable_of_continuous_sphere
      ((continuous_const.inner continuous_subtype_val).pow 2)).const_mul (c ^ 2)
  change ∫ x, (ψ x - c * ⟪v, x.1⟫) ^ 2 ∂sphereMeasure d =
    (∫ x, ψ x ^ 2 ∂sphereMeasure d) - c * ‖v‖ ^ 2
  rw [show (fun x : UnitSphere d ↦ (ψ x - c * ⟪v, x.1⟫) ^ 2) =
      fun x ↦ (ψ x ^ 2 - (2 * c) * (ψ x * ⟪v, x.1⟫)) + c ^ 2 * ⟪v, x.1⟫ ^ 2 by ext x; ring,
    integral_add hint_sub1 hint_lin2,
    integral_sub hψ2 (hint_cross.const_mul (2 * c)), integral_const_mul, integral_const_mul,
    ← inner_firstMoment_left v hint_ψ, show firstMoment d ψ = v from rfl,
    real_inner_self_eq_norm_sq, integral_sphereMeasure_inner_vec_sq d v]
  have hvol := (TauCeti.roundSphereVolume_pos d).ne'; have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  simp only [c]; field_simp [hvol, hd1]; ring

/-- Sharp Cauchy–Schwarz / Bessel inequality bounding `‖firstMoment d ψ‖ ^ 2` by `∫ ψ ^ 2`. -/
theorem norm_firstMoment_sq_le_integral_sq {d : ℕ} {ψ : UnitSphere d → ℝ}
    (hψ : AEStronglyMeasurable ψ (sphereMeasure d))
    (hψ2 : Integrable (fun x ↦ ψ x ^ 2) (sphereMeasure d)) :
    ‖firstMoment d ψ‖ ^ 2 ≤
      (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) * ∫ x, ψ x ^ 2 ∂sphereMeasure d := by
  have hnn : 0 ≤ ∫ x, (ψ x - (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) *
      ⟪firstMoment d ψ, x.1⟫) ^ 2 ∂sphereMeasure d := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sub_firstHarmonic_sq hψ hψ2] at hnn
  have hvol := TauCeti.roundSphereVolume_pos d; have hd1 : 0 < (d : ℝ) + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hnn) (div_nonneg hvol.le hd1.le)
  rwa [show (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) *
    ((((d : ℝ) + 1) / TauCeti.roundSphereVolume d) * ‖firstMoment d ψ‖ ^ 2) =
    ‖firstMoment d ψ‖ ^ 2 by field_simp [hvol.ne', hd1.ne']] at hmul

/-- Equality holds in `norm_firstMoment_sq_le_integral_sq` iff `ψ` agrees almost everywhere with
its first-harmonic projection `x ↦ ((d + 1) / |S^d|) ⟪firstMoment d ψ, x⟫`. -/
theorem norm_firstMoment_sq_eq_iff {d : ℕ} {ψ : UnitSphere d → ℝ}
    (hψ : AEStronglyMeasurable ψ (sphereMeasure d))
    (hψ2 : Integrable (fun x ↦ ψ x ^ 2) (sphereMeasure d)) :
    ‖firstMoment d ψ‖ ^ 2 =
        (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) * ∫ x, ψ x ^ 2 ∂sphereMeasure d ↔
      ψ =ᵐ[sphereMeasure d] fun x ↦
        (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) *
          ⟪firstMoment d ψ, (x : AmbientSpace d)⟫ := by
  let c : ℝ := ((d : ℝ) + 1) / TauCeti.roundSphereVolume d
  let ℓ : UnitSphere d → ℝ := fun x ↦ c * ⟪firstMoment d ψ, x.1⟫
  have hint_ψ := integrable_of_integrable_sq hψ hψ2
  have hℓ_cont : Continuous ℓ :=
    continuous_const.mul (continuous_const.inner continuous_subtype_val)
  have hint_sq : Integrable (fun x ↦ (ψ x - ℓ x) ^ 2) (sphereMeasure d) := by
    rw [show (fun x ↦ (ψ x - ℓ x) ^ 2) = fun x ↦ ψ x ^ 2 - 2 * (ℓ x * ψ x) + ℓ x ^ 2 by
      ext x; ring]
    exact (hψ2.sub ((integrable_continuous_mul hℓ_cont hint_ψ).const_mul 2)).add
      (integrable_of_continuous_sphere (hℓ_cont.pow 2))
  have hvol := TauCeti.roundSphereVolume_pos d; have hd1 : 0 < (d : ℝ) + 1 := by positivity
  have heq_int : (‖firstMoment d ψ‖ ^ 2 =
      (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) * ∫ x, ψ x ^ 2 ∂sphereMeasure d) ↔
      ∫ x, (ψ x - ℓ x) ^ 2 ∂sphereMeasure d = 0 := by
    rw [show ℓ = _ from rfl, integral_sub_firstHarmonic_sq hψ hψ2]
    exact ⟨fun h ↦ by rw [h]; field_simp [hvol.ne', hd1.ne']; ring,
      fun h ↦ by rw [sub_eq_zero.mp h]; field_simp [hvol.ne', hd1.ne']⟩
  rw [heq_int, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq]
  exact ⟨fun hae ↦ hae.mono fun _ hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx),
    fun hae ↦ hae.mono fun _ hx ↦ by simp [ℓ, c, hx]⟩

/-! ### 2. Subcritical Stability of `uniformDensity d` -/

private theorem tendsto_bregmanQuotient {u m : ℝ} (hu : 0 < u) (hm : 1 < m) (a : ℝ) :
    Tendsto (fun t : ℝ ↦ ((1 / (m - 1)) * ((u + t * a) ^ m - u ^ m) -
        (m / (m - 1)) * u ^ (m - 1) * (t * a)) / t ^ 2)
      (𝓝[>] 0) (𝓝 ((m / 2) * u ^ (m - 2) * a ^ 2)) := by
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let f := fun t ↦
    (1 / (m - 1)) * ((u + t * a) ^ m - u ^ m) - (m / (m - 1)) * u ^ (m - 1) * (t * a)
  let f' := fun t ↦ (m / (m - 1)) * ((u + t * a) ^ (m - 1) - u ^ (m - 1)) * a
  let g : ℝ → ℝ := fun t ↦ t ^ 2; let g' : ℝ → ℝ := fun t ↦ 2 * t
  have hdf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦
    (((((hasDerivAt_id t).mul_const a).const_add u).rpow_const (p := m) (Or.inr hm.le)
      |>.sub_const (u ^ m)).const_mul (1 / (m - 1)) |>.sub
      (((hasDerivAt_id t).mul_const a).const_mul ((m / (m - 1)) * u ^ (m - 1)))).congr_deriv
      (by dsimp only [id_eq, f']; field_simp [hm1.ne'])
  have hdg : ∀ t : ℝ, HasDerivAt g (g' t) t :=
    fun t ↦ (hasDerivAt_pow 2 t).congr_deriv (by simp [g'])
  have hslope : Tendsto (fun t ↦ f' t / g' t) (𝓝[>] 0) (𝓝 ((m / 2) * u ^ (m - 2) * a ^ 2)) := by
    have hd_sub : HasDerivAt (fun t : ℝ ↦ (u + t * a) ^ (m - 1)) ((m - 1) * u ^ (m - 2) * a) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add u).rpow_const
        (p := m - 1) (Or.inl (by simp [hu.ne']))).congr_deriv (by
          dsimp only [id_eq]; rw [zero_mul, add_zero, show m - 1 - 1 = m - 2 by ring]; ring)
    have hmul := hd_sub.tendsto_slope_zero_right.const_mul ((m / (2 * (m - 1))) * a)
    rw [show (m / (2 * (m - 1))) * a * ((m - 1) * u ^ (m - 2) * a) =
      (m / 2) * u ^ (m - 2) * a ^ 2 by field_simp [hm1.ne']] at hmul
    refine hmul.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [f', g', smul_eq_mul, zero_add, zero_mul, add_zero]
    rw [eq_div_iff (mul_ne_zero two_ne_zero ht.ne')]; field_simp [ht.ne', hm1.ne']
  exact HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall hdf) (Eventually.of_forall hdg)
    (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact mul_ne_zero two_ne_zero ht.ne')
    ((hdf 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp [f]))
    ((hdg 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans_eq (by simp [g])) hslope

private theorem exists_energy_gt_uniformDensity_of_strict_gap {d : ℕ} {m κ ε₀ : ℝ} (hm : 1 < m)
    {ψ : UnitSphere d → ℝ} (hψ : IsFiniteEnergyPerturbation d m (uniformDensity d) ε₀ ψ)
    (hgap : Integrable (fun x ↦ ψ x ^ 2) (sphereMeasure d) → (κ / 2) * ‖firstMoment d ψ‖ ^ 2 <
      (m / 2) * (1 / TauCeti.roundSphereVolume d) ^ (m - 2) * ∫ x, ψ x ^ 2 ∂sphereMeasure d) :
    ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ,
      energy d m κ (uniformDensity d) < energy d m κ (fun x ↦ uniformDensity d x + ε * ψ x) := by
  let u : ℝ := 1 / TauCeti.roundSphereVolume d
  have hu : 0 < u := one_div_pos.mpr (TauCeti.roundSphereVolume_pos d)
  have hm_pos : 0 < (m / 2) * u ^ (m - 2) := mul_pos (by linarith) (Real.rpow_pos_of_pos hu _)
  have hadm := hψ.isAdmissiblePerturbation
  let q : ℝ → UnitSphere d → ℝ := fun ε x ↦ ((1 / (m - 1)) * ((u + ε * ψ x) ^ m - u ^ m) -
    (m / (m - 1)) * u ^ (m - 1) * (ε * ψ x)) / ε ^ 2
  have hq_nn : ∀ ε ∈ Ioo 0 ε₀, ∀ x, 0 ≤ q ε x := fun ε hε x ↦ by
    have hnn := hadm.add_mul_nonneg (isProbDensity_uniformDensity d).nonneg ⟨hε.1.le, hε.2.le⟩ x
    rw [uniformDensity_apply] at hnn; refine div_nonneg ?_ (sq_nonneg ε)
    linarith [rpow_sub_ge_deriv_mul hm hu.le hnn,
      show (m / (m - 1)) * u ^ (m - 1) * (u + ε * ψ x - u) =
        (m / (m - 1)) * u ^ (m - 1) * (ε * ψ x) by ring]
  have h1_int : ∀ ε ∈ Ioo 0 ε₀,
      Integrable (fun x ↦ (1 / (m - 1)) * ((u + ε * ψ x) ^ m - u ^ m)) (sphereMeasure d) :=
    fun ε hε ↦ ((hψ.integrable_rpow ⟨hε.1.le, hε.2.le⟩).sub (integrable_const _)).const_mul _
  have h2_int : ∀ ε : ℝ,
      Integrable (fun x ↦ (m / (m - 1)) * u ^ (m - 1) * (ε * ψ x)) (sphereMeasure d) := fun ε ↦ by
    simpa [mul_assoc] using hadm.integrable.const_mul ((m / (m - 1)) * u ^ (m - 1) * ε)
  have hq_int : ∀ ε ∈ Ioo 0 ε₀, Integrable (q ε) (sphereMeasure d) :=
    fun ε hε ↦ ((h1_int ε hε).sub (h2_int ε)).div_const (ε ^ 2)
  have henergy_q : ∀ ε ∈ Ioo 0 ε₀,
      energy d m κ (fun x ↦ uniformDensity d x + ε * ψ x) - energy d m κ (uniformDensity d) =
      ε ^ 2 * ((∫ x, q ε x ∂sphereMeasure d) - (κ / 2) * ‖firstMoment d ψ‖ ^ 2) := fun ε hε ↦ by
    rw [energy_add_mul_sub (isFiniteEnergyDensity_uniformDensity d m) hψ ⟨hε.1.le, hε.2.le⟩,
      centerOfMass_uniformDensity, inner_zero_left, mul_zero, mul_zero, sub_zero]
    have hq_eq : ε ^ 2 * (∫ x, q ε x ∂sphereMeasure d) =
        (1 / (m - 1)) * ∫ x, ((u + ε * ψ x) ^ m - u ^ m) ∂sphereMeasure d := by
      simp only [q]; rw [integral_div, mul_div_cancel₀ _ (pow_ne_zero 2 hε.1.ne'),
        integral_sub (h1_int ε hε) (h2_int ε), show (fun x : UnitSphere d ↦
          (m / (m - 1)) * u ^ (m - 1) * (ε * ψ x)) =
          fun x ↦ ((m / (m - 1)) * u ^ (m - 1) * ε) * ψ x by ext x; ring,
        integral_const_mul ((m / (m - 1)) * u ^ (m - 1) * ε),
        hadm.integral_eq_zero, mul_zero, sub_zero, integral_const_mul]
    simp_rw [uniformDensity_apply]
    change (1 / (m - 1)) * (∫ x, ((u + ε * ψ x) ^ m - u ^ m) ∂sphereMeasure d) -
      (κ / 2) * ε ^ 2 * ‖firstMoment d ψ‖ ^ 2 = _; rw [← hq_eq]; ring
  by_contra hnot; push Not at hnot
  have hex_seq : ∀ n : ℕ, ∃ ε ∈ Ioo 0 (min (ε₀ / 2) (1 / ((n : ℝ) + 1))),
      ∫ x, q ε x ∂sphereMeasure d ≤ (κ / 2) * ‖firstMoment d ψ‖ ^ 2 := fun n ↦ by
    have hδn_le : min (ε₀ / 2) (1 / ((n : ℝ) + 1)) ≤ ε₀ :=
      (min_le_left _ _).trans (half_lt_self hadm.eps_pos).le
    obtain ⟨ε, hε, hle⟩ := hnot (min (ε₀ / 2) (1 / ((n : ℝ) + 1)))
      ⟨lt_min (half_pos hadm.eps_pos) (by positivity), hδn_le⟩
    have hsub := sub_nonpos.mpr hle; rw [henergy_q ε ⟨hε.1, hε.2.trans_le hδn_le⟩] at hsub
    exact ⟨ε, hε, by linarith [nonpos_of_mul_nonpos_right hsub (sq_pos_of_pos hε.1)]⟩
  choose εseq hεseq_mem hεseq_le using hex_seq
  have hε_Ioo : ∀ n, εseq n ∈ Ioo 0 ε₀ := fun n ↦ ⟨(hεseq_mem n).1,
    (hεseq_mem n).2.trans_le ((min_le_left _ _).trans (half_lt_self hadm.eps_pos).le)⟩
  have hε_lim : Tendsto εseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n ↦ (hεseq_mem n).1.le)
      (fun n ↦ (hεseq_mem n).2.le.trans (min_le_right _ _))
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
      Eventually.of_forall fun n ↦ (hεseq_mem n).1⟩
  let B : ℝ := max ((κ / 2) * ‖firstMoment d ψ‖ ^ 2) 0
  have hlint_le : ∀ n, ∫⁻ x, ENNReal.ofReal (q (εseq n) x) ∂sphereMeasure d ≤ ENNReal.ofReal B :=
    fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hq_int _ (hε_Ioo n))
        (ae_of_all _ (hq_nn _ (hε_Ioo n)))]
      exact ENNReal.ofReal_le_ofReal ((hεseq_le n).trans (le_max_left _ _))
  have hfatou : ∫⁻ x, ENNReal.ofReal ((m / 2) * u ^ (m - 2) * ψ x ^ 2) ∂sphereMeasure d ≤
      ENNReal.ofReal B :=
    calc ∫⁻ x, ENNReal.ofReal ((m / 2) * u ^ (m - 2) * ψ x ^ 2) ∂sphereMeasure d
        = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (q (εseq n) x)) atTop ∂sphereMeasure d :=
          lintegral_congr fun x ↦ (((ENNReal.continuous_ofReal.tendsto _).comp
            ((tendsto_bregmanQuotient hu hm (ψ x)).comp hε_lim)).liminf_eq).symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (q (εseq n) x) ∂sphereMeasure d) atTop :=
          lintegral_liminf_le' fun n ↦
            (hq_int _ (hε_Ioo n)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal B := liminf_le_of_frequently_le' (Frequently.of_forall hlint_le)
  have hψ2_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (ψ x ^ 2)) (sphereMeasure d) :=
    (hadm.integrable.aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
  rw [show (fun x ↦ ENNReal.ofReal ((m / 2) * u ^ (m - 2) * ψ x ^ 2)) =
      fun x ↦ ENNReal.ofReal ((m / 2) * u ^ (m - 2)) * ENNReal.ofReal (ψ x ^ 2) from
      funext fun _ ↦ ENNReal.ofReal_mul hm_pos.le, lintegral_const_mul'' _ hψ2_aem] at hfatou
  have hψ2_fin : ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) ∂sphereMeasure d < ⊤ := by
    by_contra htop; rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hm_pos).ne', top_le_iff] at hfatou
    exact ENNReal.ofReal_ne_top hfatou
  have hψ2_int : Integrable (fun x ↦ ψ x ^ 2) (sphereMeasure d) :=
    ⟨hadm.integrable.aestronglyMeasurable.pow 2, hasFiniteIntegral_iff_eNorm.mpr
      ((lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (sq_nonneg (ψ x))).trans_lt hψ2_fin)⟩
  have hpos_rhs := mul_pos hm_pos (integral_sq_pos_of_not_ae_zero hψ2_int hadm.not_ae_eq_zero)
  have hB_lt : B < (m / 2) * u ^ (m - 2) * ∫ x, ψ x ^ 2 ∂sphereMeasure d := by
    rcases max_choice ((κ / 2) * ‖firstMoment d ψ‖ ^ 2) 0 with hB | hB <;>
      (change B = _ at hB; linarith [hgap hψ2_int])
  rw [← ofReal_integral_eq_lintegral_ofReal hψ2_int (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_mul hm_pos.le] at hfatou
  linarith [(ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).mp hfatou]

private theorem kappa1_mul_ratio_eq {d : ℕ} (m : ℝ) :
    (kappa1 d m / 2) * (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) =
      (m / 2) * (1 / TauCeti.roundSphereVolume d) ^ (m - 2) := by
  have hvol := TauCeti.roundSphereVolume_pos d; have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [kappa1_def, Real.div_rpow zero_le_one hvol.le, Real.one_rpow,
    show TauCeti.roundSphereVolume d ^ (m - 1) =
      TauCeti.roundSphereVolume d ^ (m - 2) * TauCeti.roundSphereVolume d by
      rw [← Real.rpow_add_one hvol.ne']; congr 1; ring]
  field_simp [hvol.ne', hd1, (Real.rpow_pos_of_pos hvol (m - 2)).ne']

/-- For `1 < m` and `κ < kappa1 d m`, `uniformDensity d` is strictly directionally stable. -/
theorem uniformDensity_isStrictlyStable_of_lt_kappa1 {d : ℕ} {m κ : ℝ} (hm : 1 < m)
    (hκ : κ < kappa1 d m) : IsStrictlyStable d m κ (uniformDensity d) := by
  refine ⟨isFiniteEnergyDensity_uniformDensity d m, fun ε₀ ψ hψ ↦
    exists_energy_gt_uniformDensity_of_strict_gap hm hψ fun hψ2 ↦ ?_⟩
  have hsq_pos := integral_sq_pos_of_not_ae_zero hψ2 hψ.isAdmissiblePerturbation.not_ae_eq_zero
  have hbessel := norm_firstMoment_sq_le_integral_sq
    hψ.isAdmissiblePerturbation.integrable.aestronglyMeasurable hψ2
  rcases eq_or_lt_of_le (sq_nonneg ‖firstMoment d ψ‖) with h0 | hpos
  · rw [← h0, mul_zero]; exact mul_pos (mul_pos (by linarith)
      (Real.rpow_pos_of_pos (one_div_pos.mpr (TauCeti.roundSphereVolume_pos d)) _)) hsq_pos
  · calc (κ / 2) * ‖firstMoment d ψ‖ ^ 2
        < (kappa1 d m / 2) * ‖firstMoment d ψ‖ ^ 2 := mul_lt_mul_of_pos_right (by linarith) hpos
      _ ≤ (kappa1 d m / 2) * ((TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) *
            ∫ x, ψ x ^ 2 ∂sphereMeasure d) :=
          mul_le_mul_of_nonneg_left hbessel (half_pos (kappa1_pos d hm)).le
      _ = (m / 2) * (1 / TauCeti.roundSphereVolume d) ^ (m - 2) *
            ∫ x, ψ x ^ 2 ∂sphereMeasure d := by rw [← mul_assoc, kappa1_mul_ratio_eq]

/-- For `1 < m` and `κ < kappa1 d m`, `uniformDensity d` is directionally stable. -/
theorem uniformDensity_isStable_of_lt_kappa1 {d : ℕ} {m κ : ℝ} (hm : 1 < m)
    (hκ : κ < kappa1 d m) : IsStable d m κ (uniformDensity d) :=
  (uniformDensity_isStrictlyStable_of_lt_kappa1 hm hκ).isStable

/-! ### 3. Symmetrized First-Harmonic Variation and Critical / Supercritical Regimes -/

private def evenBregman (u m t : ℝ) : ℝ :=
  (u + t) ^ m + (u - t) ^ m - 2 * u ^ m - m * (m - 1) * u ^ (m - 2) * t ^ 2

private theorem evenBregman_zero (u m : ℝ) : evenBregman u m 0 = 0 := by
  simp only [evenBregman, add_zero, sub_zero, sq, mul_zero]; ring

private theorem evenBregman_neg (u m t : ℝ) : evenBregman u m (-t) = evenBregman u m t := by
  simp only [evenBregman, sub_neg_eq_add, even_two.neg_pow]
  rw [show u + -t = u - t by ring]; ring

private theorem evenBregman_abs_eq (u m t : ℝ) : evenBregman u m |t| = evenBregman u m t := by
  rcases le_total 0 t with h0 | h0; · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0, evenBregman_neg]

private theorem continuous_evenBregman (u : ℝ) {m : ℝ} (hm : 1 < m) :
    Continuous (evenBregman u m) :=
  ((((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).add
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith))).sub
      continuous_const).sub (continuous_const.mul (continuous_id.pow 2))

private def eb1 (u m t : ℝ) : ℝ :=
  m * ((u + t) ^ (m - 1) - (u - t) ^ (m - 1)) - 2 * m * (m - 1) * u ^ (m - 2) * t
private def eb2 (u m t : ℝ) : ℝ :=
  m * (m - 1) * ((u + t) ^ (m - 2) + (u - t) ^ (m - 2) - 2 * u ^ (m - 2))
private def eb3 (u m t : ℝ) : ℝ := m * (m - 1) * (m - 2) * ((u + t) ^ (m - 3) - (u - t) ^ (m - 3))
private def eb4 (u m t : ℝ) : ℝ :=
  m * (m - 1) * (m - 2) * (m - 3) * ((u + t) ^ (m - 4) + (u - t) ^ (m - 4))

private theorem evenBregman_zeros (u m : ℝ) :
    evenBregman u m 0 = 0 ∧ eb1 u m 0 = 0 ∧ eb2 u m 0 = 0 ∧ eb3 u m 0 = 0 :=
  ⟨evenBregman_zero u m, by simp only [eb1, add_zero, sub_zero]; ring,
    by simp only [eb2, add_zero, sub_zero]; ring, by simp only [eb3, add_zero, sub_zero]; ring⟩

private theorem hasDerivAt_evenBregman_chain (u m t : ℝ) (hpos1 : 0 < u + t) (hpos2 : 0 < u - t) :
    HasDerivAt (evenBregman u m) (eb1 u m t) t ∧ HasDerivAt (eb1 u m) (eb2 u m t) t ∧
      HasDerivAt (eb2 u m) (eb3 u m t) t ∧ HasDerivAt (eb3 u m) (eb4 u m t) t := by
  have hadd (p : ℝ) : HasDerivAt (fun s ↦ (u + s) ^ p) (p * (u + t) ^ (p - 1)) t :=
    (((hasDerivAt_id t).const_add u).rpow_const (Or.inl hpos1.ne')).congr_deriv (by simp)
  have hsub (p : ℝ) : HasDerivAt (fun s ↦ (u - s) ^ p) (-(p * (u - t) ^ (p - 1))) t :=
    (((hasDerivAt_id t).const_sub u).rpow_const (Or.inl hpos2.ne')).congr_deriv (by simp)
  exact ⟨((((hadd m).add (hsub m)).sub_const (2 * u ^ m)).sub
      ((hasDerivAt_pow 2 t).const_mul (m * (m - 1) * u ^ (m - 2)))).congr_deriv
      (by simp only [eb1]; ring),
    ((((hadd (m - 1)).sub (hsub (m - 1))).const_mul m).sub
      ((hasDerivAt_id t).const_mul (2 * m * (m - 1) * u ^ (m - 2)))).congr_deriv
      (by simp only [eb2, show m - 1 - 1 = m - 2 by ring]; ring),
    ((((hadd (m - 2)).add (hsub (m - 2))).sub_const (2 * u ^ (m - 2))).const_mul
      (m * (m - 1))).congr_deriv (by simp only [eb3, show m - 2 - 1 = m - 3 by ring]; ring),
    (((hadd (m - 3)).sub (hsub (m - 3))).const_mul (m * (m - 1) * (m - 2))).congr_deriv
      (by simp only [eb4, show m - 3 - 1 = m - 4 by ring]; ring)⟩

private theorem evenBregman_mul_pos {σ u m t : ℝ}
    (hfac : 0 < σ * (m * (m - 1) * (m - 2) * (m - 3))) (ht : |t| < u) (hne : t ≠ 0) :
    0 < σ * evenBregman u m t := by
  have hu : 0 < u := (abs_nonneg t).trans_lt ht; rw [← evenBregman_abs_eq]
  obtain ⟨hz0, hz1, hz2, hz3⟩ := evenBregman_zeros u m
  refine pos_of_hasDerivAt_four (g₀ := fun r ↦ σ * evenBregman u m r)
    (g₁ := fun r ↦ σ * eb1 u m r) (g₂ := fun r ↦ σ * eb2 u m r) (g₃ := fun r ↦ σ * eb3 u m r)
    (g₄ := fun r ↦ σ * eb4 u m r) (abs_pos.mpr hne)
    ⟨by simp [hz0], by simp [hz1], by simp [hz2], by simp [hz3]⟩
    (fun s hs ↦ by
      obtain ⟨d1, d2, d3, d4⟩ := hasDerivAt_evenBregman_chain u m s (by linarith [hs.1, hu])
        (by linarith [hs.2, ht])
      exact ⟨d1.const_mul σ, d2.const_mul σ, d3.const_mul σ, d4.const_mul σ⟩) fun s hs ↦ ?_
  rw [eb4, ← mul_assoc]
  exact mul_pos hfac (add_pos (Real.rpow_pos_of_pos (by linarith [hs.1, hu]) _)
    (Real.rpow_pos_of_pos (by linarith [hs.2, ht]) _))

private theorem evenBregman_pos {u m t : ℝ} (hm : 1 < m)
    (hsign : 0 < (m - 2) * (m - 3)) (ht : |t| < u) (hne : t ≠ 0) : 0 < evenBregman u m t := by
  have hfac : 0 < (1 : ℝ) * (m * (m - 1) * (m - 2) * (m - 3)) := by
    rw [one_mul, show m * (m - 1) * (m - 2) * (m - 3) = (m * (m - 1)) * ((m - 2) * (m - 3))
      by ring]
    exact mul_pos (mul_pos (by linarith) (by linarith)) hsign
  simpa using evenBregman_mul_pos hfac ht hne

private theorem evenBregman_neg_of_two_lt_lt_three {u m t : ℝ} (hm2 : 2 < m) (hm3 : m < 3)
    (ht : |t| < u) (hne : t ≠ 0) : evenBregman u m t < 0 := by
  have hfac : 0 < (-1 : ℝ) * (m * (m - 1) * (m - 2) * (m - 3)) := by
    rw [show (-1 : ℝ) * (m * (m - 1) * (m - 2) * (m - 3)) = (m * (m - 1)) * ((m - 2) * (3 - m)) by
      ring]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  linarith [evenBregman_mul_pos hfac ht hne]

private theorem evenBregman_nonneg {u m t : ℝ} (hm : 1 < m)
    (hsign : 0 ≤ (m - 2) * (m - 3)) (ht : |t| < u) : 0 ≤ evenBregman u m t := by
  rcases eq_or_ne t 0 with rfl | hne; · simp [evenBregman_zero]
  rcases eq_or_ne m 2 with rfl | hm2
  · suffices evenBregman u 2 t = 0 by rw [this]
    simp only [evenBregman, show (2 : ℝ) - 2 = 0 by ring, Real.rpow_two, Real.rpow_zero]; ring
  rcases eq_or_ne m 3 with rfl | hm3
  · suffices evenBregman u 3 t = 0 by rw [this]
    have h3 : ∀ x : ℝ, x ^ (3 : ℝ) = x ^ 3 := fun x ↦ by exact_mod_cast Real.rpow_natCast x 3
    rw [evenBregman, show (3 : ℝ) - 2 = 1 by ring, Real.rpow_one, h3, h3, h3]; ring
  exact (evenBregman_pos hm (hsign.lt_of_ne' (mul_ne_zero (sub_ne_zero.mpr hm2)
    (sub_ne_zero.mpr hm3))) ht hne).le

private theorem exists_evenBregman_le_mul_sq {u m η : ℝ} (hu : 0 < u) (hη : 0 < η) :
    ∃ δ ∈ Ioo 0 u, ∀ t, |t| ≤ δ → evenBregman u m t ≤ η * t ^ 2 := by
  have hc : ContinuousAt (eb2 u m) 0 :=
    (hasDerivAt_evenBregman_chain u m 0 (by linarith) (by linarith)).2.2.1.continuousAt
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.mp hc (2 * η) (by linarith)
  refine ⟨min (u / 2) (r / 2), ⟨lt_min (half_pos hu) (half_pos hr_pos),
    (min_le_left _ _).trans_lt (half_lt_self hu)⟩, fun t ht ↦ ?_⟩
  rw [← evenBregman_abs_eq, ← sq_abs]
  suffices 0 ≤ η * |t| ^ 2 - evenBregman u m |t| by linarith
  obtain ⟨hz0, hz1, hz2, _⟩ := evenBregman_zeros u m
  have hd : ∀ s ∈ Icc 0 |t|,
      HasDerivAt (fun x ↦ η * x ^ 2 - evenBregman u m x) (2 * η * s - eb1 u m s) s ∧
        HasDerivAt (fun x ↦ 2 * η * x - eb1 u m x) (2 * η - eb2 u m s) s := fun s hs ↦ by
    obtain ⟨d1, d2, _, _⟩ := hasDerivAt_evenBregman_chain u m s (by linarith [hs.1, hu])
      (by linarith [hs.2, ht, min_le_left (u / 2) (r / 2), hu])
    exact ⟨(((hasDerivAt_pow 2 s).const_mul η).sub d1).congr_deriv (by ring),
      (((hasDerivAt_id s).const_mul (2 * η)).sub d2).congr_deriv (by ring)⟩
  have h2 : ∀ s ∈ Icc 0 |t|, 0 ≤ 2 * η - eb2 u m s := fun s hs ↦ by
    have hdist : dist s 0 < r := by
      rw [Real.dist_0_eq_abs, abs_of_nonneg hs.1]
      linarith [hs.2, ht, min_le_right (u / 2) (r / 2), hr_pos]
    have hlt := hr hdist; rw [hz2, Real.dist_0_eq_abs] at hlt; linarith [(abs_lt.mp hlt).2]
  exact nonneg_of_hasDerivAt_nonneg (f := fun x ↦ η * x ^ 2 - evenBregman u m x)
    (abs_nonneg t) (by rw [hz0]; ring) (fun s hs ↦ (hd s hs).1)
    fun s hs ↦ nonneg_of_hasDerivAt_nonneg (f := fun x ↦ 2 * η * x - eb1 u m x)
      hs.1 (by rw [hz1]; ring) (fun x hx ↦ (hd x ⟨hx.1, hx.2.trans hs.2⟩).2)
      (fun x hx ↦ h2 x ⟨hx.1, hx.2.trans hs.2⟩)

private theorem integral_pos_of_continuous_nonneg {d : ℕ} {φ : UnitSphere d → ℝ}
    (hc : Continuous φ) (hnn : ∀ x, 0 ≤ φ x) {x₀ : UnitSphere d} (hx₀ : 0 < φ x₀) :
    0 < ∫ x, φ x ∂sphereMeasure d := by
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnn)
    (integrable_of_continuous_sphere hc)]
  exact hc.isOpen_support.measure_pos (sphereMeasure d) ⟨x₀, hx₀.ne'⟩

private theorem abs_mul_inner_lt {d : ℕ} {ε u : ℝ} {w : AmbientSpace d} (hε : 0 ≤ ε)
    (hεw : ε * ‖w‖ < u) (x : UnitSphere d) : |ε * ⟪w, x.1⟫| < u := by
  rw [abs_mul, abs_of_nonneg hε]
  exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm w x.1).trans_eq
    (by rw [norm_coe_unitSphere, mul_one])) hε).trans_lt hεw

private theorem firstMoment_inner_vec (d : ℕ) (w : AmbientSpace d) :
    firstMoment d (fun x ↦ ⟪w, x.1⟫) = (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) • w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [inner_zero_left, smul_zero]; exact firstMoment_zero d
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u : UnitSphere d := ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hn.le,
      inv_mul_cancel₀ hn.ne']⟩
  have hw_eq : w = ‖w‖ • u.1 := by simp [u, smul_inv_smul₀ hn.ne']
  have hiz := firstMoment_zonal u (g := id)
    (integrable_of_continuous_sphere (continuous_const.inner continuous_subtype_val))
  simp only [id_eq, ← sq, integral_sphereMeasure_inner_sq] at hiz
  rw [show (fun x : UnitSphere d ↦ ⟪w, x.1⟫) = fun x ↦ ‖w‖ * ⟪u.1, x.1⟫ by
      ext x; conv_lhs => rw [hw_eq]
      exact real_inner_smul_left _ _ _, firstMoment_smul, hiz]
  dsimp only [u]; rw [smul_smul, smul_smul,
    show ‖w‖ * (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) * ‖w‖⁻¹ =
      TauCeti.roundSphereVolume d / ((d : ℝ) + 1) by field_simp [hn.ne']]

private theorem integral_sphereMeasure_inner_vec_eq_zero (d : ℕ) (w : AmbientSpace d) :
    ∫ x : UnitSphere d, ⟪w, x.1⟫ ∂sphereMeasure d = 0 := by
  have h1 := inner_firstMoment_left w (integrable_const (1 : ℝ) (μ := sphereMeasure d))
  simp only [one_mul, firstMoment_def, one_smul, integral_sphereMeasure_coe,
    inner_zero_right] at h1
  exact h1.symm

private theorem isProbDensity_uniformDensity_add_inner {d : ℕ} {ε : ℝ} (w : AmbientSpace d)
    (hε0 : 0 ≤ ε) (hεw : ε * ‖w‖ < 1 / TauCeti.roundSphereVolume d) :
    IsProbDensity d (fun x ↦ uniformDensity d x + ε * ⟪w, x.1⟫) := by
  have hvol := TauCeti.roundSphereVolume_pos d
  refine isProbDensity_of_continuous
    (continuous_const.add (continuous_const.mul (continuous_const.inner continuous_subtype_val)))
    (fun x ↦ by
      rw [uniformDensity_apply]; linarith [(abs_lt.mp (abs_mul_inner_lt hε0 hεw x)).1]) ?_
  simp_rw [uniformDensity_apply]
  rw [integral_add (integrable_const _) ((integrable_of_continuous_sphere
      (continuous_const.inner continuous_subtype_val)).const_mul ε),
    integral_const, smul_eq_mul, sphereMeasure_real_univ, integral_const_mul,
    integral_sphereMeasure_inner_vec_eq_zero, mul_zero, add_zero]; field_simp [hvol.ne']

private theorem energy_uniformDensity_add_inner_sub {d : ℕ} {m κ ε : ℝ} (hm : 1 < m)
    (w : AmbientSpace d) (hε0 : 0 ≤ ε) (hεw : ε * ‖w‖ < 1 / TauCeti.roundSphereVolume d) :
    energy d m κ (fun x ↦ uniformDensity d x + ε * ⟪w, x.1⟫) - energy d m κ (uniformDensity d) =
      (1 / (2 * (m - 1))) *
          (∫ x, evenBregman (1 / TauCeti.roundSphereVolume d) m (ε * ⟪w, x.1⟫) ∂sphereMeasure d) +
        ((kappa1 d m - κ) / 2) * ε ^ 2 *
          (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) ^ 2 * ‖w‖ ^ 2 := by
  let V : ℝ := TauCeti.roundSphereVolume d; let u : ℝ := 1 / V
  have hd1 : 0 < (d : ℝ) + 1 := by positivity
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hprob := isProbDensity_uniformDensity_add_inner w hε0 hεw
  have hcm : ‖centerOfMass d (fun x ↦ u + ε * ⟪w, x.1⟫)‖ ^ 2 =
      ε ^ 2 * (V / ((d : ℝ) + 1)) ^ 2 * ‖w‖ ^ 2 := by
    have hcm_eq : centerOfMass d (fun x ↦ u + ε * ⟪w, x.1⟫) = (ε * (V / ((d : ℝ) + 1))) • w := by
      rw [centerOfMass_def, firstMoment_add (integrable_const u) ((integrable_of_continuous_sphere
          (continuous_const.inner continuous_subtype_val)).const_mul ε),
        show firstMoment d (fun _ ↦ u) = centerOfMass d (uniformDensity d) from rfl,
        centerOfMass_uniformDensity, zero_add, firstMoment_smul, firstMoment_inner_vec, smul_smul]
    rw [hcm_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  let R : AmbientSpace d ≃ₗᵢ[ℝ] AmbientSpace d := LinearIsometryEquiv.neg ℝ
  have hantipodal : ∫ x : UnitSphere d, (u + ε * ⟪w, x.1⟫) ^ m ∂sphereMeasure d =
      ∫ x : UnitSphere d, (u - ε * ⟪w, x.1⟫) ^ m ∂sphereMeasure d := by
    rw [← (measurePreserving_sphereEquiv R).integral_comp (measurableEmbedding_sphereEquiv R)
      (fun y : UnitSphere d ↦ (u + ε * ⟪w, y.1⟫) ^ m)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    change (u + ε * ⟪w, (R.sphereEquiv 1 x).1⟫) ^ m = (u - ε * ⟪w, x.1⟫) ^ m
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_neg, inner_neg_right,
      mul_neg, ← sub_eq_add_neg]
  have hint_pm (s : ℝ) :
      Integrable (fun x : UnitSphere d ↦ (u + s * ⟪w, x.1⟫) ^ m) (sphereMeasure d) :=
    integrable_of_continuous_sphere ((continuous_const.add
      (continuous_const.mul (continuous_const.inner continuous_subtype_val))).rpow_const
      fun _ ↦ Or.inr (by linarith))
  have hint_neg : Integrable (fun x : UnitSphere d ↦ (u - ε * ⟪w, x.1⟫) ^ m)
      (sphereMeasure d) := by simpa [sub_eq_add_neg, neg_mul] using hint_pm (-ε)
  have hint_sum : Integrable (fun x : UnitSphere d ↦
      (u + ε * ⟪w, x.1⟫) ^ m + (u - ε * ⟪w, x.1⟫) ^ m) (sphereMeasure d) :=
    (hint_pm ε).add hint_neg
  have hint_s2 : Integrable (fun x : UnitSphere d ↦
      ((u + ε * ⟪w, x.1⟫) ^ m + (u - ε * ⟪w, x.1⟫) ^ m) - 2 * u ^ m) (sphereMeasure d) :=
    hint_sum.sub (integrable_const _)
  have hint_q : Integrable (fun x : UnitSphere d ↦
      (m * (m - 1) * u ^ (m - 2) * ε ^ 2) * ⟪w, x.1⟫ ^ 2) (sphereMeasure d) :=
    (integrable_of_continuous_sphere
      ((continuous_const.inner continuous_subtype_val).pow 2)).const_mul _
  let I₁ : ℝ := ∫ x, (u + ε * ⟪w, x.1⟫) ^ m ∂sphereMeasure d
  let I₀ : ℝ := ∫ _ : UnitSphere d, u ^ m ∂sphereMeasure d
  let Q : ℝ := m * (m - 1) * u ^ (m - 2) * ε ^ 2 * (‖w‖ ^ 2 * V / ((d : ℝ) + 1))
  have hint_eb : ∫ x : UnitSphere d, evenBregman u m (ε * ⟪w, x.1⟫) ∂sphereMeasure d =
      2 * I₁ - 2 * I₀ - Q := by
    rw [show (fun x : UnitSphere d ↦ evenBregman u m (ε * ⟪w, x.1⟫)) = fun x ↦
          (((u + ε * ⟪w, x.1⟫) ^ m + (u - ε * ⟪w, x.1⟫) ^ m) - 2 * u ^ m) -
            (m * (m - 1) * u ^ (m - 2) * ε ^ 2) * ⟪w, x.1⟫ ^ 2 by
          ext x; simp only [evenBregman]; ring,
      integral_sub hint_s2 hint_q,
      integral_sub hint_sum (integrable_const _), integral_add (hint_pm ε) hint_neg, ← hantipodal,
      integral_const_mul (m * (m - 1) * u ^ (m - 2) * ε ^ 2),
      integral_sphereMeasure_inner_vec_sq d w,
      show ∫ _ : UnitSphere d, 2 * u ^ m ∂sphereMeasure d = 2 * I₀ by
        dsimp only [I₀]; rw [integral_const, integral_const, smul_eq_mul, smul_eq_mul]; ring]
    dsimp only [I₁, Q, V]; ring
  have hk_id : (1 / (2 * (m - 1))) * Q =
      (kappa1 d m / 2) * ε ^ 2 * (V / ((d : ℝ) + 1)) ^ 2 * ‖w‖ ^ 2 := by
    have hk := kappa1_mul_ratio_eq (d := d) m; dsimp only [Q, u, V] at hk ⊢
    rw [show (1 / (2 * (m - 1))) * (m * (m - 1) * (1 / TauCeti.roundSphereVolume d) ^ (m - 2) *
          ε ^ 2 * (‖w‖ ^ 2 * TauCeti.roundSphereVolume d / ((d : ℝ) + 1))) =
        ((m / 2) * (1 / TauCeti.roundSphereVolume d) ^ (m - 2)) *
          (ε ^ 2 * (TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) * ‖w‖ ^ 2) by
        field_simp [hm1.ne', hd1.ne'], ← hk]; ring
  simp_rw [uniformDensity_apply] at hprob ⊢
  change energy d m κ (fun x ↦ u + ε * ⟪w, x.1⟫) - energy d m κ (uniformDensity d) =
    (1 / (2 * (m - 1))) * (∫ x, evenBregman u m (ε * ⟪w, x.1⟫) ∂sphereMeasure d) +
      ((kappa1 d m - κ) / 2) * ε ^ 2 * (V / ((d : ℝ) + 1)) ^ 2 * ‖w‖ ^ 2
  rw [energy_eq_entropy_sub_centerOfMass_sq m κ hprob,
    energy_eq_entropy_sub_centerOfMass_sq m κ (isProbDensity_uniformDensity d),
    centerOfMass_uniformDensity, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, hcm,
    hint_eb]; simp_rw [uniformDensity_apply]
  change (1 / (m - 1)) * I₁ - (κ / 2) * (ε ^ 2 * (V / ((d : ℝ) + 1)) ^ 2 * ‖w‖ ^ 2) + κ / 2 -
      ((1 / (m - 1)) * I₀ + κ / 2) = _
  linarith [hk_id, show (1 / (2 * (m - 1))) * (2 * I₁ - 2 * I₀ - Q) =
    (1 / (m - 1)) * I₁ - (1 / (m - 1)) * I₀ - (1 / (2 * (m - 1))) * Q by field_simp [hm1.ne']]

private theorem isFiniteEnergyPerturbation_northPole {d : ℕ} {m : ℝ} (hm : 1 < m) :
    IsFiniteEnergyPerturbation d m (uniformDensity d) (1 / (2 * TauCeti.roundSphereVolume d))
      (fun x ↦ ⟪(northPole d).1, x.1⟫) := by
  have hvol := TauCeti.roundSphereVolume_pos d
  let ε₀ : ℝ := 1 / (2 * TauCeti.roundSphereVolume d)
  let ψ : UnitSphere d → ℝ := fun x ↦ ⟪(northPole d).1, x.1⟫
  have hadm : IsAdmissiblePerturbation d (uniformDensity d) ε₀ ψ := by
    refine ⟨div_pos zero_lt_one (mul_pos two_pos hvol),
      integrable_of_continuous_sphere (continuous_const.inner continuous_subtype_val),
      fun hae ↦ ?_, integral_sphereMeasure_inner_vec_eq_zero d (northPole d).1, fun x _ ↦ ?_,
      fun x hx ↦ ?_⟩
    · refine absurd ((integral_congr_ae (f := fun x ↦ ψ x ^ 2) (g := fun _ ↦ (0 : ℝ))
        (hae.mono fun _ hx ↦ by change ψ _ = 0 at hx; dsimp only; rw [hx, sq, mul_zero])).trans
        (integral_zero _ _)) ?_
      change ∫ x, ⟪(northPole d).1, x.1⟫ ^ 2 ∂sphereMeasure d ≠ 0
      rw [integral_sphereMeasure_inner_sq]; exact (div_pos hvol (by positivity)).ne'
    · rw [uniformDensity_apply, show (1 / ε₀) * (1 / TauCeti.roundSphereVolume d) = 2 by
        simp only [ε₀]; field_simp [hvol.ne']]
      linarith [(inner_unitSphere_mem_Icc (northPole d) x).1]
    · rw [tsupport_uniformDensity] at hx; exact (hx (mem_univ x)).elim
  exact hadm.isFiniteEnergyPerturbation_of_bdd (by linarith)
    (isFiniteEnergyDensity_uniformDensity d m)
    ⟨1, fun x ↦ abs_inner_unitSphere_le_one (northPole d) x⟩

/-- For `1 < m` and `kappa1 d m < κ`, `uniformDensity d` is directionally unstable. -/
theorem uniformDensity_isUnstable_of_kappa1_lt {d : ℕ} {m κ : ℝ} (hm : 1 < m)
    (hκ : kappa1 d m < κ) : IsUnstable d m κ (uniformDensity d) := by
  let V : ℝ := TauCeti.roundSphereVolume d; have hvol : 0 < V := TauCeti.roundSphereVolume_pos d
  let u : ℝ := 1 / V; have hu : 0 < u := one_div_pos.mpr hvol
  let ε₀ : ℝ := 1 / (2 * V); have hε₀ : 0 < ε₀ := div_pos zero_lt_one (mul_pos two_pos hvol)
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  let C₂ : ℝ := ((κ - kappa1 d m) / 2) * (V / ((d : ℝ) + 1)) ^ 2
  have hC₂ : 0 < C₂ :=
    mul_pos (div_pos (sub_pos.mpr hκ) two_pos) (sq_pos_of_pos (div_pos hvol (by positivity)))
  let η : ℝ := (m - 1) * C₂ / V; have hη : 0 < η := div_pos (mul_pos hm1 hC₂) hvol
  obtain ⟨δ, ⟨hδ_pos, hδ_lt_u⟩, hδ_eb⟩ := exists_evenBregman_le_mul_sq (m := m) hu hη
  refine isUnstable_of_exists_energy_lt (isFiniteEnergyDensity_uniformDensity d m)
    ⟨ε₀, _, isFiniteEnergyPerturbation_northPole hm, min ε₀ δ,
      ⟨lt_min hε₀ hδ_pos, min_le_left _ _⟩, fun ε hε ↦ ?_⟩
  have hε_δ : ε ≤ δ := (hε.2.trans_le (min_le_right _ _)).le
  have hdiff := energy_uniformDensity_add_inner_sub (d := d) (κ := κ) hm (northPole d).1 hε.1.le
    (by rw [norm_coe_unitSphere, mul_one]; exact hε_δ.trans_lt hδ_lt_u)
  rw [norm_coe_unitSphere, one_pow, mul_one] at hdiff
  have hint_le : ∫ x : UnitSphere d, evenBregman u m (ε * ⟪(northPole d).1, x.1⟫)
      ∂sphereMeasure d ≤ V * (η * ε ^ 2) := by
    refine (integral_mono (integrable_of_continuous_sphere ((continuous_evenBregman u hm).comp
      (continuous_const.mul (continuous_const.inner continuous_subtype_val))))
      (integrable_const (η * ε ^ 2)) fun x ↦ ?_).trans_eq ?_
    · have h1 : |ε * ⟪(northPole d).1, x.1⟫| ≤ ε := by
        rw [abs_mul, abs_of_nonneg hε.1.le]
        exact mul_le_of_le_one_right hε.1.le (abs_inner_unitSphere_le_one (northPole d) x)
      exact (hδ_eb _ (h1.trans hε_δ)).trans (mul_le_mul_of_nonneg_left
        (sq_le_sq.mpr (by rwa [abs_of_nonneg hε.1.le])) hη.le)
    · rw [integral_const, smul_eq_mul, sphereMeasure_real_univ]
  have hmul := mul_le_mul_of_nonneg_left hint_le
    (div_nonneg zero_le_one (mul_nonneg zero_le_two hm1.le))
  have hη_eq : (1 / (2 * (m - 1))) * (V * (η * ε ^ 2)) = (C₂ * ε ^ 2) / 2 := by
    simp only [η]; field_simp [hm1.ne', hvol.ne']
  have hneg : ((kappa1 d m - κ) / 2) * ε ^ 2 * (V / ((d : ℝ) + 1)) ^ 2 = -(C₂ * ε ^ 2) := by
    simp only [C₂]; ring
  dsimp only [u, V] at hmul hη_eq hneg; linarith [mul_pos hC₂ (sq_pos_of_pos hε.1)]

/-- At `κ = kappa1 d m` with `2 < m < 3`, `uniformDensity d` is directionally unstable. -/
theorem uniformDensity_isUnstable_at_kappa1_of_two_lt_lt_three {d : ℕ} {m : ℝ}
    (hm2 : 2 < m) (hm3 : m < 3) : IsUnstable d m (kappa1 d m) (uniformDensity d) := by
  have hm : 1 < m := by linarith
  let u : ℝ := 1 / TauCeti.roundSphereVolume d; have hvol := TauCeti.roundSphereVolume_pos d
  let ε₀ : ℝ := 1 / (2 * TauCeti.roundSphereVolume d)
  have hε₀ : 0 < ε₀ := div_pos zero_lt_one (mul_pos two_pos hvol)
  have hε₀_lt : ε₀ < u := by
    rw [show ε₀ = u / 2 by simp only [ε₀, u]; ring]; exact half_lt_self (one_div_pos.mpr hvol)
  refine isUnstable_of_exists_energy_lt (isFiniteEnergyDensity_uniformDensity d m)
    ⟨ε₀, _, isFiniteEnergyPerturbation_northPole hm, ε₀, ⟨hε₀, le_rfl⟩, fun ε hε ↦ ?_⟩
  have hεw : ε * ‖(northPole d).1‖ < u := by
    rw [norm_coe_unitSphere, mul_one]; exact hε.2.trans hε₀_lt
  have hdiff := energy_uniformDensity_add_inner_sub (d := d) (κ := kappa1 d m) hm
    (northPole d).1 hε.1.le hεw
  rw [sub_self, zero_div, zero_mul, zero_mul, zero_mul, add_zero] at hdiff
  have hint_pos : 0 < ∫ x : UnitSphere d,
      -evenBregman u m (ε * ⟪(northPole d).1, x.1⟫) ∂sphereMeasure d :=
    integral_pos_of_continuous_nonneg
      (((continuous_evenBregman u hm).comp
        (continuous_const.mul (continuous_const.inner continuous_subtype_val))).neg)
      (fun x ↦ by
        by_cases h0 : ε * ⟪(northPole d).1, x.1⟫ = 0; · simp [h0, evenBregman_zero]
        exact neg_nonneg.mpr
          (evenBregman_neg_of_two_lt_lt_three hm2 hm3 (abs_mul_inner_lt hε.1.le hεw x) h0).le)
      (x₀ := northPole d) (by
        simp only [inner_self_unitSphere, mul_one, neg_pos]
        exact evenBregman_neg_of_two_lt_lt_three hm2 hm3
          (by rwa [abs_of_pos hε.1, ← mul_one ε, ← norm_coe_unitSphere (northPole d)]) hε.1.ne')
  rw [integral_neg] at hint_pos; dsimp only [u] at hint_pos
  linarith [mul_neg_of_pos_of_neg
    (div_pos zero_lt_one (mul_pos two_pos (sub_pos.mpr hm))) (neg_pos.mp hint_pos)]

private theorem energy_congr_ae_of_isProbDensity {d : ℕ} {m κ : ℝ} {ρ₁ ρ₂ : UnitSphere d → ℝ}
    (h1 : IsProbDensity d ρ₁) (h2 : IsProbDensity d ρ₂) (hae : ρ₁ =ᵐ[sphereMeasure d] ρ₂) :
    energy d m κ ρ₁ = energy d m κ ρ₂ := by
  rw [energy_eq_entropy_sub_centerOfMass_sq m κ h1, energy_eq_entropy_sub_centerOfMass_sq m κ h2,
    show ∫ x, ρ₁ x ^ m ∂sphereMeasure d = ∫ x, ρ₂ x ^ m ∂sphereMeasure d from
      integral_congr_ae (hae.mono fun _ hx ↦ by dsimp only; rw [hx]),
    show centerOfMass d ρ₁ = centerOfMass d ρ₂ from
      integral_congr_ae (hae.mono fun _ hx ↦ by dsimp only; rw [hx])]

private theorem energy_kappa1_eq_of_ae_firstHarmonic {d : ℕ} {m ε₀ : ℝ} (hm : 1 < m)
    {ψ : UnitSphere d → ℝ} (hψ : IsFiniteEnergyPerturbation d m (uniformDensity d) ε₀ ψ)
    (hae : ψ =ᵐ[sphereMeasure d] fun x ↦
      (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) * ⟪firstMoment d ψ, x.1⟫) :
    ∃ w : AmbientSpace d, w ≠ 0 ∧ ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ,
      ε * ‖w‖ < 1 / TauCeti.roundSphereVolume d ∧
      energy d m (kappa1 d m) (fun x ↦ uniformDensity d x + ε * ψ x) -
          energy d m (kappa1 d m) (uniformDensity d) =
        (1 / (2 * (m - 1))) * ∫ x,
          evenBregman (1 / TauCeti.roundSphereVolume d) m (ε * ⟪w, x.1⟫) ∂sphereMeasure d := by
  let c : ℝ := ((d : ℝ) + 1) / TauCeti.roundSphereVolume d; let w := c • firstMoment d ψ
  have hw_ne : w ≠ 0 := fun hw0 ↦ hψ.isAdmissiblePerturbation.not_ae_eq_zero <|
    hae.trans <| ae_of_all _ fun x ↦ by
      change c * ⟪firstMoment d ψ, x.1⟫ = 0
      rw [← real_inner_smul_left, show c • firstMoment d ψ = w from rfl, hw0, inner_zero_left]
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne; let u : ℝ := 1 / TauCeti.roundSphereVolume d
  have hu : 0 < u := one_div_pos.mpr (TauCeti.roundSphereVolume_pos d)
  refine ⟨w, hw_ne, min ε₀ (u / (2 * ‖w‖)), ⟨lt_min hψ.isAdmissiblePerturbation.eps_pos
    (div_pos hu (mul_pos two_pos hnw)), min_le_left _ _⟩, fun ε hε ↦ ?_⟩
  have hεw : ε * ‖w‖ < u :=
    (mul_lt_mul_of_pos_right (hε.2.trans_le (min_le_right _ _)) hnw).trans
      (by rw [show (u / (2 * ‖w‖)) * ‖w‖ = u / 2 by field_simp [hnw.ne']]; exact half_lt_self hu)
  refine ⟨hεw, ?_⟩
  have heq_en := energy_congr_ae_of_isProbDensity (m := m) (κ := kappa1 d m)
    (hψ.isAdmissiblePerturbation.isProbDensity_add_mul (isProbDensity_uniformDensity d)
      ⟨hε.1.le, (hε.2.trans_le (min_le_left _ _)).le⟩)
    (isProbDensity_uniformDensity_add_inner w hε.1.le hεw)
    (hae.mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx, show c * ⟪firstMoment d ψ, x.1⟫ = ⟪w, x.1⟫ from (real_inner_smul_left _ _ _).symm])
  have hdiff := energy_uniformDensity_add_inner_sub (d := d) (κ := kappa1 d m) hm w hε.1.le hεw
  rw [sub_self, zero_div, zero_mul, zero_mul, zero_mul, add_zero] at hdiff; rwa [heq_en]

private theorem exists_energy_gt_kappa1_of_not_ae {d : ℕ} {m ε₀ : ℝ} (hm : 1 < m)
    {ψ : UnitSphere d → ℝ} (hψ : IsFiniteEnergyPerturbation d m (uniformDensity d) ε₀ ψ)
    (hnot_ae : ¬ (ψ =ᵐ[sphereMeasure d] fun x ↦
      (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) * ⟪firstMoment d ψ, x.1⟫)) :
    ∃ δ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 δ, energy d m (kappa1 d m) (uniformDensity d) <
      energy d m (kappa1 d m) (fun x ↦ uniformDensity d x + ε * ψ x) :=
  exists_energy_gt_uniformDensity_of_strict_gap hm hψ fun hψ2 ↦ by
    have hadm := hψ.isAdmissiblePerturbation.integrable.aestronglyMeasurable
    have hle := norm_firstMoment_sq_le_integral_sq hadm hψ2
    have hne_eq := mt (norm_firstMoment_sq_eq_iff hadm hψ2).mp hnot_ae
    calc (kappa1 d m / 2) * ‖firstMoment d ψ‖ ^ 2
        < (kappa1 d m / 2) * ((TauCeti.roundSphereVolume d / ((d : ℝ) + 1)) *
            ∫ x, ψ x ^ 2 ∂sphereMeasure d) :=
          mul_lt_mul_of_pos_left (lt_of_le_of_ne hle hne_eq) (half_pos (kappa1_pos d hm))
      _ = (m / 2) * (1 / TauCeti.roundSphereVolume d) ^ (m - 2) *
            ∫ x, ψ x ^ 2 ∂sphereMeasure d := by rw [← mul_assoc, kappa1_mul_ratio_eq]

private theorem uniformDensity_stable_at_kappa1_aux {d : ℕ} {m : ℝ} (hm : 1 < m)
    (hsign : 0 ≤ (m - 2) * (m - 3)) : IsStable d m (kappa1 d m) (uniformDensity d) := by
  refine ⟨isFiniteEnergyDensity_uniformDensity d m, fun ε₀ ψ hψ ↦ ?_⟩
  by_cases hae : ψ =ᵐ[sphereMeasure d] fun x ↦
      (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) * ⟪firstMoment d ψ, x.1⟫
  · obtain ⟨w, _, δ, hδ, hdiff⟩ := energy_kappa1_eq_of_ae_firstHarmonic hm hψ hae
    refine ⟨δ, hδ, fun ε hε ↦ ?_⟩; obtain ⟨hεw, heq⟩ := hdiff ε hε
    have hnn : 0 ≤ ∫ x,
        evenBregman (1 / TauCeti.roundSphereVolume d) m (ε * ⟪w, x.1⟫) ∂sphereMeasure d :=
      integral_nonneg fun x ↦ evenBregman_nonneg hm hsign (abs_mul_inner_lt hε.1.le hεw x)
    have hc : 0 ≤ 1 / (2 * (m - 1)) :=
      div_nonneg zero_le_one (mul_nonneg zero_le_two (sub_pos.mpr hm).le)
    linarith [mul_nonneg hc hnn]
  · obtain ⟨δ, hδ, hlt⟩ := exists_energy_gt_kappa1_of_not_ae hm hψ hae
    exact ⟨δ, hδ, fun ε hε ↦ (hlt ε hε).le⟩

private theorem uniformDensity_strictlyStable_at_kappa1_aux {d : ℕ} {m : ℝ} (hm : 1 < m)
    (hsign : 0 < (m - 2) * (m - 3)) : IsStrictlyStable d m (kappa1 d m) (uniformDensity d) := by
  refine ⟨isFiniteEnergyDensity_uniformDensity d m, fun ε₀ ψ hψ ↦ ?_⟩
  by_cases hae : ψ =ᵐ[sphereMeasure d] fun x ↦
      (((d : ℝ) + 1) / TauCeti.roundSphereVolume d) * ⟪firstMoment d ψ, x.1⟫
  · obtain ⟨w, hw_ne, δ, hδ, hdiff⟩ := energy_kappa1_eq_of_ae_firstHarmonic hm hψ hae
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let x₁ : UnitSphere d := ⟨‖w‖⁻¹ • w, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hnw.le,
        inv_mul_cancel₀ hnw.ne']⟩
    refine ⟨δ, hδ, fun ε hε ↦ ?_⟩; obtain ⟨hεw, heq⟩ := hdiff ε hε
    have hint_pos : 0 < ∫ x : UnitSphere d,
        evenBregman (1 / TauCeti.roundSphereVolume d) m (ε * ⟪w, x.1⟫) ∂sphereMeasure d :=
      integral_pos_of_continuous_nonneg
        ((continuous_evenBregman _ hm).comp
          (continuous_const.mul (continuous_const.inner continuous_subtype_val)))
        (fun x ↦ evenBregman_nonneg hm hsign.le (abs_mul_inner_lt hε.1.le hεw x))
        (x₀ := x₁) (by
          have hin : ⟪w, x₁.1⟫ = ‖w‖ := by
            change ⟪w, ‖w‖⁻¹ • w⟫ = ‖w‖
            rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hnw.ne']
          rw [hin]; exact evenBregman_pos hm hsign (by rwa [abs_of_pos (mul_pos hε.1 hnw)])
            (mul_pos hε.1 hnw).ne')
    linarith [mul_pos (div_pos zero_lt_one (mul_pos two_pos (sub_pos.mpr hm))) hint_pos]
  · exact exists_energy_gt_kappa1_of_not_ae hm hψ hae

/-- At `κ = kappa1 d m` with `1 < m < 2`, `uniformDensity d` is strictly directionally stable. -/
theorem uniformDensity_isStrictlyStable_at_kappa1_of_lt_two {d : ℕ} {m : ℝ}
    (hm1 : 1 < m) (hm2 : m < 2) : IsStrictlyStable d m (kappa1 d m) (uniformDensity d) :=
  uniformDensity_strictlyStable_at_kappa1_aux hm1
    (mul_pos_of_neg_of_neg (by linarith) (by linarith))

/-- At `κ = kappa1 d m` with `1 < m ≤ 2`, `uniformDensity d` is directionally stable. -/
theorem uniformDensity_isStable_at_kappa1_of_le_two {d : ℕ} {m : ℝ} (hm1 : 1 < m) (hm2 : m ≤ 2) :
    IsStable d m (kappa1 d m) (uniformDensity d) :=
  uniformDensity_stable_at_kappa1_aux hm1
    (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))

/-- At `κ = kappa1 d m` with `3 < m`, `uniformDensity d` is strictly directionally stable. -/
theorem uniformDensity_isStrictlyStable_at_kappa1_of_three_lt {d : ℕ} {m : ℝ} (hm : 3 < m) :
    IsStrictlyStable d m (kappa1 d m) (uniformDensity d) :=
  uniformDensity_strictlyStable_at_kappa1_aux (by linarith) (mul_pos (by linarith) (by linarith))

/-- At `κ = kappa1 d m` with `3 ≤ m`, `uniformDensity d` is directionally stable. -/
theorem uniformDensity_isStable_at_kappa1_of_three_le {d : ℕ} {m : ℝ} (hm : 3 ≤ m) :
    IsStable d m (kappa1 d m) (uniformDensity d) :=
  uniformDensity_stable_at_kappa1_aux (by linarith) (mul_nonneg (by linarith) (by linarith))

/-- Necessary and sufficient condition for directional stability of `uniformDensity d`. -/
theorem uniformDensity_isStable_iff {d : ℕ} {m : ℝ} (hm : 1 < m) (κ : ℝ) :
    IsStable d m κ (uniformDensity d) ↔ κ < kappa1 d m ∨ (κ = kappa1 d m ∧ (m ≤ 2 ∨ 3 ≤ m)) := by
  refine ⟨fun hstab ↦ ?_, fun hcond ↦ ?_⟩
  · rcases lt_trichotomy κ (kappa1 d m) with hlt | rfl | hgt
    · exact Or.inl hlt
    · refine Or.inr ⟨rfl, ?_⟩; by_contra hmid; push Not at hmid
      exact not_isStable_and_isUnstable
        ⟨hstab, uniformDensity_isUnstable_at_kappa1_of_two_lt_lt_three hmid.1 hmid.2⟩
    · exact (not_isStable_and_isUnstable
        ⟨hstab, uniformDensity_isUnstable_of_kappa1_lt hm hgt⟩).elim
  · rcases hcond with hlt | ⟨rfl, hm2 | hm3⟩
    · exact uniformDensity_isStable_of_lt_kappa1 hm hlt
    · exact uniformDensity_isStable_at_kappa1_of_le_two hm hm2
    · exact uniformDensity_isStable_at_kappa1_of_three_le hm3

/-- Necessary and sufficient condition for directional instability of `uniformDensity d`. -/
theorem uniformDensity_isUnstable_iff {d : ℕ} {m : ℝ} (hm : 1 < m) (κ : ℝ) :
    IsUnstable d m κ (uniformDensity d) ↔ kappa1 d m < κ ∨ (κ = kappa1 d m ∧ 2 < m ∧ m < 3) := by
  rw [isUnstable_iff, and_iff_right (isFiniteEnergyDensity_uniformDensity d m),
    uniformDensity_isStable_iff hm κ]
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · rcases lt_trichotomy κ (kappa1 d m) with hlt | rfl | hgt
    · exact (hnot (Or.inl hlt)).elim
    · refine Or.inr ⟨rfl, ?_⟩; by_contra hle
      exact hnot (Or.inr ⟨rfl, if h2 : m ≤ 2 then Or.inl h2 else
        Or.inr (le_of_not_gt fun h3 ↦ hle ⟨lt_of_not_ge h2, h3⟩)⟩)
    · exact Or.inl hgt
  · rintro (hgt | ⟨rfl, hm2, hm3⟩) (hlt | ⟨heq, hm_le | hm_ge⟩) <;> linarith

end Papers.arxiv_2608_26415
