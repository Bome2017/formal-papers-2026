module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya, Caglar Oskay, "A
   Variational Quantum Algorithm for Nonlinear Finite Element Analysis of Hyperelastic
   Materials", arXiv:2605.29181 (v2), https://arxiv.org/abs/2605.29181, DOI:
   https://doi.org/10.13140/RG.2.2.21331.75040. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29181.ApproximationAndFEM
public import Papers.arxiv_2605_29181.ExactSolution1D

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constitutive Approximation Errors and Displacement Error Propagation

Loading criterion for Taylor validity, refined remainder and stress-error bounds, strong
monotonicity error propagation, and geometric convergence corollaries (`arXiv:2605.29181v2`,
Appendix `\ref{app:constitutive_error}`) under standard Lean axioms. Finite-penalty IHT
convergence, the Section 7 log-ODE formulation, and joint non-vacuity witnesses reside in
`Papers.arxiv_2605_29181.PenaltyConvergence`.

## Main declarations

- Loading criterion & remainders:
  `Papers.arxiv_2605_29181.exactStretch1D_lt_two_iff_normalizedStressIntegral_lt`,
  `forall_exactStretch1D_lt_two_iff_sSup_lt`, `log_one_add_sub_logTaylorPoly_eq_integral`,
  `abs_log_one_add_sub_logTaylorPoly_le_of_nonneg`,
  `abs_log_one_add_sub_logTaylorPoly_le_piecewise`, `tendsto_logTaylorPoly_one`, `ihtRatio_one`.
- Stress errors & displacement propagation: `Papers.arxiv_2605_29181.taylorStress1D`,
  `neoHookeanIhtDensity`, `ihtStress1D`, `hasDerivAt_neoHookeanTaylorDensity`,
  `hasDerivAt_neoHookeanIhtDensity`, `taylorStressError_eq`, `ihtStressError_eq`,
  `piolaStress1D_strong_monotone`, `abs_deriv_sub_le_of_stress_eq`,
  `abs_deriv_sub_le_taylorStressError`, `abs_deriv_sub_le_ihtStressError`,
  `abs_disp_sub_le_integral_stressError`, `abs_disp_sub_le_integral_taylorStressError`,
  `abs_disp_sub_le_integral_ihtStressError`, `abs_disp_sub_le_taylor_geom`,
  `tendsto_disp_sub_taylor_zero`, `abs_disp_sub_le_iht_geom`, `tendsto_disp_sub_iht_zero`.

## Source correspondence

- `arXiv:2605.29181v2`, `main.tex`: Section `\ref{sec:energy_approximations}` and Appendix
  `\ref{app:constitutive_error}`.

## Formalization notes

- None.
-/

public section
namespace Papers.arxiv_2605_29181
open Filter MeasureTheory Set
open scoped ContDiff Topology

private lemma hasDerivAt_congr {f g : ℝ → ℝ} {d₁ d₂ x : ℝ} (h : HasDerivAt f d₁ x)
    (hf : ∀ s, g s = f s) (hd : d₁ = d₂) : HasDerivAt g d₂ x :=
  hd ▸ h.congr_of_eventuallyEq (Eventually.of_forall hf)
private lemma hasDerivAt_fun_pow {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun s ↦ f s ^ n) (n * f x ^ (n - 1) * f') x :=
  (h.pow n).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
private lemma ae_ne (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by rw [ae_iff]; simp
private lemma hasDerivAt_of_contDiff {a b x : ℝ} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hx : x ∈ Ioo a b) : HasDerivAt u (deriv u x) x :=
  have h := (hu.differentiableOn one_ne_zero x (Ioo_subset_Icc_self
    hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  h.deriv ▸ h
private lemma ae_derivWithin_eq {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    ∀ᵐ x ∂volume, x ∈ uIoc a b → derivWithin u (Icc a b) x = deriv u x := by
  filter_upwards [ae_ne b] with x hxb hx; rw [uIoc_of_le hab.le] at hx
  have h := (hu.differentiableOn one_ne_zero x (Ioc_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 (hx.2.lt_of_ne hxb))
  rw [← h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x (Ioc_subset_Icc_self hx)), h.deriv]
private lemma integral_deriv_of_contDiff {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    IntervalIntegrable (deriv u) volume a b ∧ (∫ x in a..b, deriv u x) = u b - u a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hd := (hu.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).intervalIntegrable_of_Icc
      (μ := volume) hab
    have hi := hd.congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mpr (ae_derivWithin_eq hlt hu))
    exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hu.continuousOn
      (fun _ hx ↦ hasDerivAt_of_contDiff hu hx) hi⟩
private lemma intervalIntegrable_comp_deriv {a b c : ℝ} (hab : a ≤ b) {u F : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hF : ContinuousOn F (Ici c))
    (hstr : ∀ x ∈ Ioo a b, c ≤ deriv u x) :
    IntervalIntegrable (fun x ↦ F (deriv u x)) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · have hud := uniqueDiffOn_Icc hlt; have hd_cont := hu.continuousOn_derivWithin hud le_rfl
    have hge : ∀ x ∈ Icc a b, c ≤ derivWithin u (Icc a b) x := fun x hx ↦ by
      have hne : (𝓝[Ioo a b] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hlt.ne]; exact hx)
      refine (isClosed_Ici (a := c)).mem_of_tendsto
        ((hd_cont x hx).tendsto.mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)) ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [mem_Ici, (hasDerivAt_of_contDiff hu hy).hasDerivWithinAt.derivWithin
        (hud y (Ioo_subset_Icc_self hy))]; exact hstr y hy
    refine ((hF.comp hd_cont fun x hx ↦ hge x hx).intervalIntegrable_of_Icc hab).congr_ae
      (ae_restrict_iff' measurableSet_uIoc |>.mpr ?_)
    filter_upwards [ae_derivWithin_eq hlt hu] with x hdx hmem; exact congrArg F (hdx hmem)

/-! ### 1. Exact Loading Criterion for Taylor Series Validity -/

/-- Exact stretch threshold `exactStretch1D < 2` equals `normalizedStressIntegral < 3/2`. -/
theorem exactStretch1D_lt_two_iff_normalizedStressIntegral_lt (L μ pBar : ℝ) (B : ℝ → ℝ) (x : ℝ) :
    exactStretch1D L μ pBar B x < 2 ↔ normalizedStressIntegral L μ pBar B x < 3 / 2 := by
  rw [exactStretch1D_apply]; set H := normalizedStressIntegral L μ pBar B x
  have hsqrt_pos : 0 < Real.sqrt (H ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : H ^ 2 + 4 < (4 - H) ^ 2 :=
      (Real.sq_sqrt (by positivity : 0 ≤ H ^ 2 + 4)) ▸ sq_lt_sq' (by linarith) (by linarith)
    linarith
  · have : Real.sqrt (H ^ 2 + 4) < 4 - H :=
      (Real.sqrt_sq (by linarith : 0 ≤ 4 - H)) ▸ Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    linarith

/-- Uniform Taylor-validity criterion `λ < 2` on `[0, L]` in terms of `sSup H` and loading. -/
theorem forall_exactStretch1D_lt_two_iff_sSup_lt {L μ pBar : ℝ} {B : ℝ → ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hB : ContinuousOn B (Icc 0 L)) :
    ((∀ x ∈ Icc 0 L, exactStretch1D L μ pBar B x < 2) ↔
      sSup (normalizedStressIntegral L μ pBar B '' Icc 0 L) < 3 / 2) ∧
    ((∀ x ∈ Icc 0 L, exactStretch1D L μ pBar B x < 2) ↔
      pBar + sSup ((fun x ↦ ∫ s in x..L, B s) '' Icc 0 L) < (3 / 2) * μ) := by
  let I : ℝ → ℝ := fun x ↦ ∫ s in x..L, B s
  have hI_c : ContinuousOn I (Icc 0 L) := by
    have hP : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, B s) (Icc 0 L) := by
      simpa only [uIcc_of_le hL] using
        intervalIntegral.continuousOn_primitive_interval'
          (hB.intervalIntegrable_of_Icc hL) left_mem_uIcc
    exact (continuousOn_const.sub hP).congr fun x hx ↦
      (intervalIntegral.integral_interval_sub_left (hB.intervalIntegrable_of_Icc hL)
        ((hB.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)).symm
  obtain ⟨x₀, hx₀, hmaxI⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL) hI_c
  have hH_c : ContinuousOn (normalizedStressIntegral L μ pBar B) (Icc 0 L) := by
    rw [normalizedStressIntegral_def]; exact (continuousOn_const.mul hI_c).add continuousOn_const
  have hmaxH : IsMaxOn (normalizedStressIntegral L μ pBar B) (Icc 0 L) x₀ := fun x hx ↦ by
    simp only [normalizedStressIntegral_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmaxI hx) (one_div_nonneg.mpr hμ.le)) le_rfl
  have sSup_eq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) (hm : IsMaxOn f (Icc 0 L) x₀) :
      sSup (f '' Icc 0 L) = f x₀ := le_antisymm
    (csSup_le ⟨f x₀, mem_image_of_mem f hx₀⟩ fun _ ⟨_, hx, hy⟩ ↦ hy ▸ hm hx)
    (le_csSup (isCompact_Icc.image_of_continuousOn hf).bddAbove (mem_image_of_mem f hx₀))
  have h1 : (∀ x ∈ Icc 0 L, exactStretch1D L μ pBar B x < 2) ↔
      normalizedStressIntegral L μ pBar B x₀ < 3 / 2 :=
    ⟨fun h ↦ (exactStretch1D_lt_two_iff_normalizedStressIntegral_lt L μ pBar B x₀).mp (h x₀ hx₀),
     fun h x hx ↦ (exactStretch1D_lt_two_iff_normalizedStressIntegral_lt L μ pBar B x).mpr
       (lt_of_le_of_lt (hmaxH hx) h)⟩
  have h2 : normalizedStressIntegral L μ pBar B x₀ < 3 / 2 ↔ pBar + I x₀ < (3 / 2) * μ := by
    rw [normalizedStressIntegral_apply, show (1 / μ) * I x₀ + pBar / μ = (pBar + I x₀) / μ by ring,
      div_lt_iff₀ hμ, mul_comm (3 / 2 : ℝ) μ]
  exact ⟨h1.trans (by rw [sSup_eq hH_c hmaxH]),
    (h1.trans h2).trans (by rw [sSup_eq hI_c hmaxI])⟩

/-! ### 2. Refined Taylor Remainder Bounds and Conditional Convergence at `ξ = 1` -/

private lemma logTaylorPoly_eq_sum_neg_one (n : ℕ) (ξ : ℝ) :
    logTaylorPoly n ξ = ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (ξ ^ (k + 1) / (k + 1 : ℝ)) := by
  induction n with
  | zero => simp [logTaylorPoly_apply]
  | succ n ih =>
    rw [logTaylorPoly_apply, show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega, Finset.sum_insert (by simp),
      ← logTaylorPoly_apply, ih, Finset.sum_range_succ]; push_cast; rw [pow_succ, pow_succ]; ring

/-- Integral remainder identity for `Real.log (1 + ξ) - logTaylorPoly n ξ` on `(-1, ∞)`. -/
theorem log_one_add_sub_logTaylorPoly_eq_integral {ξ : ℝ} (hξ : -1 < ξ) (n : ℕ) :
    Real.log (1 + ξ) - logTaylorPoly n ξ = (-1 : ℝ) ^ n * ∫ t in (0 : ℝ)..ξ, t ^ n / (1 + t) := by
  have hpos : ∀ t ∈ uIcc (0 : ℝ) ξ, 0 < 1 + t :=
    fun t ht ↦ by linarith [ht.1, lt_min (by norm_num : (-1 : ℝ) < 0) hξ]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (1 + t)⁻¹) volume 0 ξ :=
    ContinuousOn.intervalIntegrable (μ := volume) fun t ht ↦
      (continuousWithinAt_const.add continuousWithinAt_id).inv₀ (hpos t ht).ne'
  have hlog : (∫ t in (0 : ℝ)..ξ, (1 + t)⁻¹) = Real.log (1 + ξ) := by
    simpa [Real.log_one] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
      hasDerivAt_congr ((Real.hasDerivAt_log (hpos t ht).ne').comp t ((hasDerivAt_id' t).const_add
        1)) (fun _ ↦ rfl) (by simp)) hi1
  have hpoly : IntervalIntegrable (fun t ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k) volume 0 ξ ∧
      (∫ t in (0 : ℝ)..ξ, ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k) = logTaylorPoly n ξ := by
    induction n with
    | zero => simp [logTaylorPoly_apply]
    | succ k ih =>
      have hk : IntervalIntegrable (fun t : ℝ ↦ (-1 : ℝ) ^ k * t ^ k) volume 0 ξ :=
        (by fun_prop : Continuous fun t : ℝ ↦ (-1 : ℝ) ^ k * t ^ k).intervalIntegrable 0 ξ
      refine ⟨(ih.1.add hk).congr fun _ _ ↦ (Finset.sum_range_succ _ _).symm, ?_⟩
      simp_rw [Finset.sum_range_succ, intervalIntegral.integral_add ih.1 hk, ih.2,
        intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
        logTaylorPoly_eq_sum_neg_one, Finset.sum_range_succ]
  rw [← hlog, ← hpoly.2, ← intervalIntegral.integral_sub hi1 hpoly.1,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hgeom : (1 + t) * ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k = 1 - (-t) ^ n := by
    simp_rw [← mul_pow, ← neg_eq_neg_one_mul t]
    rw [show 1 + t = 1 - (-t) by ring, mul_comm, geom_sum_mul_neg]
  rw [neg_eq_neg_one_mul t, mul_pow] at hgeom; field_simp [(hpos t ht).ne']; linarith

/-- Alternating-series remainder bound `|ξ|^(n+1)/(n+1)` for `0 ≤ ξ`. -/
theorem abs_log_one_add_sub_logTaylorPoly_le_of_nonneg {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (n : ℕ) : |Real.log (1 + ξ) - logTaylorPoly n ξ| ≤ |ξ| ^ (n + 1) / (n + 1 : ℝ) := by
  rw [log_one_add_sub_logTaylorPoly_eq_integral (by linarith) n, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul]
  have hpos : ∀ t ∈ Icc (0 : ℝ) ξ, 0 < 1 + t := fun t ht ↦ by linarith [ht.1]
  have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ n / (1 + t)) volume 0 ξ := (ContinuousOn.div
    (continuousOn_pow n) (continuousOn_const.add continuousOn_id)
    fun t ht ↦ (hpos t ht).ne').intervalIntegrable_of_Icc hξ0
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg hξ0
    fun t ht ↦ div_nonneg (pow_nonneg ht.1 n) (hpos t ht).le)]
  exact (intervalIntegral.integral_mono_on hξ0 hi ((continuous_pow n).intervalIntegrable 0 ξ)
    fun t ht ↦ div_le_self (pow_nonneg ht.1 n) (by linarith [ht.1])).trans_eq
    (by simp [integral_pow, zero_pow (Nat.succ_ne_zero n), abs_of_nonneg hξ0])

/-- Unified piecewise Taylor remainder bound on `(-1, ∞)`. -/
theorem abs_log_one_add_sub_logTaylorPoly_le_piecewise {ξ : ℝ} (hξ0 : -1 < ξ)
    (n : ℕ) : |Real.log (1 + ξ) - logTaylorPoly n ξ| ≤ if 0 ≤ ξ then
      |ξ| ^ (n + 1) / (n + 1 : ℝ) else |ξ| ^ (n + 1) / ((n + 1 : ℝ) * (1 - |ξ|)) := by
  split_ifs with h0
  · exact abs_log_one_add_sub_logTaylorPoly_le_of_nonneg h0 n
  · exact abs_log_one_add_sub_logTaylorPoly_le (abs_lt.mpr ⟨hξ0, by linarith⟩) n

/-- Conditional convergence of the alternating harmonic series `logTaylorPoly n 1 → log 2`. -/
theorem tendsto_logTaylorPoly_one :
    Filter.Tendsto (fun n ↦ logTaylorPoly n 1) Filter.atTop (𝓝 (Real.log 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  have hb := abs_log_one_add_sub_logTaylorPoly_le_of_nonneg (ξ := 1) zero_le_one n
  rw [show (1 : ℝ) + 1 = 2 by norm_num, abs_of_nonneg zero_le_one, one_pow, one_div] at hb
  simpa only [Real.norm_eq_abs, abs_sub_comm, Function.comp_def] using hb

/-- At the Taylor transition point `ξ = 1`, the IHT argument `ihtRatio 1` equals `1 / 3`. -/
theorem ihtRatio_one : ihtRatio 1 = 1 / 3 := by
  rw [ihtRatio_apply]; norm_num

/-! ### 3. Exact Taylor and IHT Stress Functions and Constitutive Stress Errors -/

/-- Order-`n` Taylor-series constitutive stress function `P̃_n^T(ξ)`. -/
noncomputable def taylorStress1D (n : ℕ) (μ ξ : ℝ) : ℝ :=
  μ * (1 + ξ - ∑ k ∈ Finset.range n, (-ξ) ^ k)
theorem taylorStress1D_def (n : ℕ) (μ : ℝ) :
    taylorStress1D n μ = fun ξ ↦ μ * (1 + ξ - ∑ k ∈ Finset.range n, (-ξ) ^ k) := by rfl
@[simp, grind =] theorem taylorStress1D_apply (n : ℕ) (μ ξ : ℝ) :
    taylorStress1D n μ ξ = μ * (1 + ξ - ∑ k ∈ Finset.range n, (-ξ) ^ k) := by rfl
/-- Order-`n` inverse-hyperbolic-tangent (IHT) Neo-Hookean strain energy density. -/
noncomputable def neoHookeanIhtDensity (n : ℕ) (μ ξ : ℝ) : ℝ :=
  μ * (ξ + (1 / 2) * ξ ^ 2 - logIhtPoly n ξ)
theorem neoHookeanIhtDensity_def (n : ℕ) (μ : ℝ) :
    neoHookeanIhtDensity n μ = fun ξ ↦ μ * (ξ + (1 / 2) * ξ ^ 2 - logIhtPoly n ξ) := by rfl
@[simp, grind =] theorem neoHookeanIhtDensity_apply (n : ℕ) (μ ξ : ℝ) :
    neoHookeanIhtDensity n μ ξ = μ * (ξ + (1 / 2) * ξ ^ 2 - logIhtPoly n ξ) := by rfl
/-- Order-`n` IHT constitutive stress function `P̃_n^H(ξ)`. -/
noncomputable def ihtStress1D (n : ℕ) (μ ξ : ℝ) : ℝ :=
  μ * (1 + ξ - (4 / (ξ + 2) ^ 2) * ∑ k ∈ Finset.range n, ihtRatio ξ ^ (2 * k))
theorem ihtStress1D_def (n : ℕ) (μ : ℝ) : ihtStress1D n μ = fun ξ ↦
    μ * (1 + ξ - (4 / (ξ + 2) ^ 2) * ∑ k ∈ Finset.range n, ihtRatio ξ ^ (2 * k)) := by rfl
@[simp, grind =] theorem ihtStress1D_apply (n : ℕ) (μ ξ : ℝ) : ihtStress1D n μ ξ =
    μ * (1 + ξ - (4 / (ξ + 2) ^ 2) * ∑ k ∈ Finset.range n, ihtRatio ξ ^ (2 * k)) := by rfl

/-- Derivative of `neoHookeanTaylorDensity n μ` equals `taylorStress1D n μ`. -/
theorem hasDerivAt_neoHookeanTaylorDensity (n : ℕ) (μ ξ : ℝ) :
    HasDerivAt (neoHookeanTaylorDensity n μ) (taylorStress1D n μ ξ) ξ := by
  have hsum : HasDerivAt (fun s ↦ ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (s ^ (k + 1) / (k + 1 : ℝ)))
      (∑ k ∈ Finset.range n, (-ξ) ^ k) ξ := HasDerivAt.fun_sum (u := Finset.range n) fun k _ ↦ by
    refine hasDerivAt_congr (((hasDerivAt_pow (k + 1) ξ).div_const (k + 1 : ℝ)).const_mul _)
      (fun _ ↦ rfl) ?_
    push_cast; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; rw [neg_eq_neg_one_mul ξ, mul_pow]
  have hq := ((hasDerivAt_id' ξ).fun_add ((hasDerivAt_pow 2 ξ).const_mul (1 / 2 : ℝ))).congr_deriv
    (by norm_num; ring : 1 + 1 / 2 * (↑2 * ξ ^ (2 - 1)) = 1 + ξ)
  exact hasDerivAt_congr ((hq.fun_sub (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    logTaylorPoly_eq_sum_neg_one n s))).const_mul μ)
    (fun s ↦ by rw [neoHookeanTaylorDensity_apply]) (taylorStress1D_apply n μ ξ).symm

/-- Derivative of `neoHookeanIhtDensity n μ` equals `ihtStress1D n μ` for `-1 < ξ`. -/
theorem hasDerivAt_neoHookeanIhtDensity (n : ℕ) (μ : ℝ) {ξ : ℝ} (hξ : -1 < ξ) :
    HasDerivAt (neoHookeanIhtDensity n μ) (ihtStress1D n μ ξ) ξ := by
  have hden : ξ + 2 ≠ 0 := by linarith
  have hr : HasDerivAt ihtRatio (2 / (ξ + 2) ^ 2) ξ := hasDerivAt_congr
    ((hasDerivAt_id' ξ).fun_div ((hasDerivAt_id' ξ).add_const 2) hden)
    (fun s ↦ by rw [ihtRatio_apply]) (by field_simp [hden]; ring)
  have hd : HasDerivAt (fun s ↦ 2 * ∑ k ∈ Finset.range n, ihtRatio s ^ (2 * k + 1) /
      (2 * (k : ℝ) + 1)) (2 * ∑ k ∈ Finset.range n, ihtRatio ξ ^ (2 * k) * (2 / (ξ + 2) ^ 2))
      ξ := by
    refine HasDerivAt.const_mul 2 (HasDerivAt.fun_sum fun k _ ↦ ?_)
    refine ((hasDerivAt_fun_pow hr (2 * k + 1)).div_const (2 * (k : ℝ) + 1)).congr_deriv ?_
    push_cast; field_simp [(by positivity : 2 * (k : ℝ) + 1 ≠ 0)]
  have hsum : HasDerivAt (logIhtPoly n)
      ((4 / (ξ + 2) ^ 2) * ∑ k ∈ Finset.range n, ihtRatio ξ ^ (2 * k)) ξ := by
    refine hasDerivAt_congr hd (fun s ↦ by simp [logIhtPoly_apply, div_eq_inv_mul]) ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hq := ((hasDerivAt_id' ξ).fun_add ((hasDerivAt_pow 2 ξ).const_mul (1 / 2 : ℝ))).congr_deriv
    (by norm_num; ring : 1 + 1 / 2 * (↑2 * ξ ^ (2 - 1)) = 1 + ξ)
  exact hasDerivAt_congr ((hq.fun_sub hsum).const_mul μ)
    (fun s ↦ by rw [neoHookeanIhtDensity_apply]) (ihtStress1D_apply n μ ξ).symm

/-- Exact Taylor constitutive stress error `\varepsilon_T(ξ, n) = \mu |ξ|^n / (1 + ξ)`. -/
theorem taylorStressError_eq (n : ℕ) {μ ξ : ℝ} (hμ : 0 ≤ μ) (hξ : -1 < ξ) :
    |piolaStress1D μ (1 + ξ) - taylorStress1D n μ ξ| = μ * |ξ| ^ n / (1 + ξ) := by
  have h1 : 0 < 1 + ξ := by linarith
  have hgeom : (∑ k ∈ Finset.range n, (-ξ) ^ k) * (1 + ξ) = 1 - (-ξ) ^ n := by
    rw [show 1 + ξ = 1 - (-ξ) by ring, geom_sum_mul_neg]
  rw [show piolaStress1D μ (1 + ξ) - taylorStress1D n μ ξ = -μ * (-ξ) ^ n / (1 + ξ) by
    rw [piolaStress1D_apply, taylorStress1D_apply]; field_simp [h1.ne']; nlinarith [hgeom],
    abs_div, abs_mul, abs_neg, abs_of_nonneg hμ, abs_pow, abs_neg, abs_of_pos h1]

/-- Exact IHT constitutive stress error `\varepsilon_H(ξ, n) = (\mu/(1+ξ)) |ihtRatio ξ|^{2n}`. -/
theorem ihtStressError_eq (n : ℕ) {μ ξ : ℝ} (hμ : 0 ≤ μ) (hξ : -1 < ξ) :
    |piolaStress1D μ (1 + ξ) - ihtStress1D n μ ξ| = (μ / (1 + ξ)) * |ihtRatio ξ| ^ (2 * n) := by
  have ⟨h1, h2⟩ : 0 < 1 + ξ ∧ ξ + 2 ≠ 0 := ⟨by linarith, by linarith⟩
  have h1mr : 1 - ihtRatio ξ ^ 2 = 4 * (1 + ξ) / (ξ + 2) ^ 2 := by
    rw [ihtRatio_apply]; field_simp [h2]; ring
  have hgeom : (1 - ihtRatio ξ ^ 2) * ∑ k ∈ Finset.range n, ihtRatio ξ ^ (2 * k) =
      1 - ihtRatio ξ ^ (2 * n) := by simp_rw [pow_mul]; rw [mul_comm, geom_sum_mul_neg]
  have hmul : (4 / (ξ + 2) ^ 2) * ∑ k ∈ Finset.range n, ihtRatio ξ ^ (2 * k) =
      (1 - ihtRatio ξ ^ (2 * n)) / (1 + ξ) := by
    rw [h1mr] at hgeom; field_simp [h1.ne', h2] at hgeom ⊢; linarith
  rw [show piolaStress1D μ (1 + ξ) - ihtStress1D n μ ξ = -(μ / (1 + ξ)) * ihtRatio ξ ^ (2 * n) by
    rw [piolaStress1D_apply, ihtStress1D_apply, hmul]; field_simp [h1.ne']; ring,
    abs_mul, abs_neg, abs_div, abs_of_nonneg hμ, abs_of_pos h1, abs_pow]

/-! ### 4. Strong Monotonicity, Displacement Error Propagation, and Geometric Convergence -/

/-- Strong monotonicity of the exact Neo-Hookean stress `P` on `(0, ∞)`. -/
theorem piolaStress1D_strong_monotone {μ lam₁ lam₂ : ℝ} (hμ : 0 < μ) (h1 : 0 < lam₁)
    (h2 : 0 < lam₂) : μ * |lam₁ - lam₂| ≤ |piolaStress1D μ lam₁ - piolaStress1D μ lam₂| := by
  rw [show piolaStress1D μ lam₁ - piolaStress1D μ lam₂ = μ * (lam₁ - lam₂) * (1 + (lam₁ * lam₂)⁻¹)
    by rw [piolaStress1D_apply, piolaStress1D_apply]; field_simp [h1.ne', h2.ne']; ring,
    abs_mul, abs_mul, abs_of_pos hμ, abs_of_pos (by positivity : 0 < 1 + (lam₁ * lam₂)⁻¹)]
  exact le_mul_of_one_le_right (by positivity) (by linarith [(inv_pos.mpr (mul_pos h1 h2)).le])

/-- Displacement-gradient error bound from equilibrium equality against an approximate stress. -/
theorem abs_deriv_sub_le_of_stress_eq {μ ξ₁ ξ₂ : ℝ} {Papprox : ℝ → ℝ} (hμ : 0 < μ)
    (h1 : -1 < ξ₁) (h2 : -1 < ξ₂) (heq : piolaStress1D μ (1 + ξ₁) = Papprox ξ₂) :
    |ξ₂ - ξ₁| ≤ (1 / μ) * |piolaStress1D μ (1 + ξ₂) - Papprox ξ₂| := by
  have hm := piolaStress1D_strong_monotone hμ (by linarith : 0 < 1 + ξ₂) (by linarith : 0 < 1 + ξ₁)
  rw [show (1 + ξ₂) - (1 + ξ₁) = ξ₂ - ξ₁ by ring, heq] at hm
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hμ, mul_comm]; exact hm

/-- Displacement-gradient error bound for the order-`n` Taylor approximation. -/
theorem abs_deriv_sub_le_taylorStressError (n : ℕ) {μ ξ₁ ξ₂ : ℝ} (hμ : 0 < μ) (h1 : -1 < ξ₁)
    (h2 : -1 < ξ₂) (heq : piolaStress1D μ (1 + ξ₁) = taylorStress1D n μ ξ₂) :
    |ξ₂ - ξ₁| ≤ |ξ₂| ^ n / (1 + ξ₂) := by
  have hb := abs_deriv_sub_le_of_stress_eq hμ h1 h2 heq
  rwa [taylorStressError_eq n hμ.le h2,
    show (1 / μ) * (μ * |ξ₂| ^ n / (1 + ξ₂)) = |ξ₂| ^ n / (1 + ξ₂) by field_simp [hμ.ne']] at hb

/-- Displacement-gradient error bound for the order-`n` IHT approximation. -/
theorem abs_deriv_sub_le_ihtStressError (n : ℕ) {μ ξ₁ ξ₂ : ℝ} (hμ : 0 < μ) (h1 : -1 < ξ₁)
    (h2 : -1 < ξ₂) (heq : piolaStress1D μ (1 + ξ₁) = ihtStress1D n μ ξ₂) :
    |ξ₂ - ξ₁| ≤ |ihtRatio ξ₂| ^ (2 * n) / (1 + ξ₂) := by
  have hb := abs_deriv_sub_le_of_stress_eq hμ h1 h2 heq
  rwa [ihtStressError_eq n hμ.le h2, show (1 / μ) * ((μ / (1 + ξ₂)) * |ihtRatio ξ₂| ^ (2 * n)) =
    |ihtRatio ξ₂| ^ (2 * n) / (1 + ξ₂) by field_simp [hμ.ne']] at hb

/-- Pointwise displacement error bound by integrating a derivative bound on `[0, x]`. -/
theorem abs_disp_sub_le_integral_stressError {μ x : ℝ} {uApprox uStar eps : ℝ → ℝ} (hx : 0 ≤ x)
    (h0 : uApprox 0 = uStar 0) (huA : ContDiffOn ℝ 1 uApprox (Icc 0 x))
    (huS : ContDiffOn ℝ 1 uStar (Icc 0 x)) (heps_int : IntervalIntegrable eps volume 0 x)
    (hderiv : ∀ s ∈ Icc 0 x, |deriv uApprox s - deriv uStar s| ≤ (1 / μ) * eps s) :
    |uApprox x - uStar x| ≤ (1 / μ) * ∫ s in (0 : ℝ)..x, eps s := by
  obtain ⟨hiA, hftcA⟩ := integral_deriv_of_contDiff hx huA
  obtain ⟨hiS, hftcS⟩ := integral_deriv_of_contDiff hx huS
  rw [show uApprox x - uStar x = ∫ s in (0 : ℝ)..x, (deriv uApprox s - deriv uStar s) by
    rw [intervalIntegral.integral_sub hiA hiS, hftcA, hftcS, h0]; ring]
  have hm := intervalIntegral.integral_mono_on hx (hiA.sub hiS).abs (heps_int.const_mul _) hderiv
  rw [intervalIntegral.integral_const_mul] at hm
  exact (intervalIntegral.abs_integral_le_integral_abs hx).trans hm

private lemma abs_disp_sub_le_integral_of_deriv_bound {x c : ℝ} {uApprox uStar F : ℝ → ℝ}
    (hx : 0 ≤ x) (h0 : uApprox 0 = uStar 0) (huA : ContDiffOn ℝ 1 uApprox (Icc 0 x))
    (huS : ContDiffOn ℝ 1 uStar (Icc 0 x)) (hF : ContinuousOn F (Ici c))
    (hc : ∀ s ∈ Ioo 0 x, c ≤ deriv uApprox s)
    (hb : ∀ s ∈ Ioo 0 x, |deriv uApprox s - deriv uStar s| ≤ F (deriv uApprox s)) :
    |uApprox x - uStar x| ≤ ∫ s in (0 : ℝ)..x, F (deriv uApprox s) := by
  rcases hx.eq_or_lt with rfl | _
  · simp [h0]
  · obtain ⟨hiA, hftcA⟩ := integral_deriv_of_contDiff hx huA
    obtain ⟨hiS, hftcS⟩ := integral_deriv_of_contDiff hx huS
    have hiF := intervalIntegrable_comp_deriv hx huA hF hc
    rw [show uApprox x - uStar x = ∫ s in (0 : ℝ)..x, (deriv uApprox s - deriv uStar s) by
      rw [intervalIntegral.integral_sub hiA hiS, hftcA, hftcS, h0]; ring]
    refine (intervalIntegral.abs_integral_le_integral_abs hx).trans
      (intervalIntegral.integral_mono_ae_restrict hx (hiA.sub hiS).abs hiF ?_)
    change ∀ᵐ s ∂volume.restrict (Icc 0 x), _
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne 0, ae_ne x] with s hs0 hsx hs
    exact hb s ⟨hs.1.lt_of_ne' hs0, hs.2.lt_of_ne hsx⟩

/-- Pointwise displacement error bound for the order-`n` Taylor approximation on `[0, x]`. -/
theorem abs_disp_sub_le_integral_taylorStressError (n : ℕ) {μ x : ℝ} {uApprox uStar : ℝ → ℝ}
    (hx : 0 ≤ x) (hμ : 0 < μ) (h0 : uApprox 0 = uStar 0)
    (huA : ContDiffOn ℝ 1 uApprox (Icc 0 x)) (huS : ContDiffOn ℝ 1 uStar (Icc 0 x))
    (hA : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo 0 x, δ ≤ 1 + deriv uApprox s)
    (hS : ∀ s ∈ Ioo 0 x, -1 < deriv uStar s)
    (heq : ∀ s ∈ Ioo 0 x,
      piolaStress1D μ (1 + deriv uStar s) = taylorStress1D n μ (deriv uApprox s)) :
    |uApprox x - uStar x| ≤ ∫ s in (0 : ℝ)..x, |deriv uApprox s| ^ n / (1 + deriv uApprox s) := by
  obtain ⟨δ, hδ, hAδ⟩ := hA
  have hF : ContinuousOn (fun ξ : ℝ ↦ |ξ| ^ n / (1 + ξ)) (Ici (δ - 1)) :=
    ContinuousOn.div (continuous_abs.pow n).continuousOn
      (continuousOn_const.add continuousOn_id) fun ξ hξ ↦ by linarith [mem_Ici.mp hξ]
  exact abs_disp_sub_le_integral_of_deriv_bound hx h0 huA huS hF
    (fun s hs ↦ by linarith [hAδ s hs])
    fun s hs ↦ abs_deriv_sub_le_taylorStressError n hμ (hS s hs)
      (by linarith [hAδ s hs]) (heq s hs)

/-- Pointwise displacement error bound for the order-`n` IHT approximation on `[0, x]`. -/
theorem abs_disp_sub_le_integral_ihtStressError (n : ℕ) {μ x : ℝ} {uApprox uStar : ℝ → ℝ}
    (hx : 0 ≤ x) (hμ : 0 < μ) (h0 : uApprox 0 = uStar 0)
    (huA : ContDiffOn ℝ 1 uApprox (Icc 0 x)) (huS : ContDiffOn ℝ 1 uStar (Icc 0 x))
    (hA : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo 0 x, δ ≤ 1 + deriv uApprox s)
    (hS : ∀ s ∈ Ioo 0 x, -1 < deriv uStar s)
    (heq : ∀ s ∈ Ioo 0 x,
      piolaStress1D μ (1 + deriv uStar s) = ihtStress1D n μ (deriv uApprox s)) :
    |uApprox x - uStar x| ≤
      ∫ s in (0 : ℝ)..x, |ihtRatio (deriv uApprox s)| ^ (2 * n) / (1 + deriv uApprox s) := by
  obtain ⟨δ, hδ, hAδ⟩ := hA
  have hF : ContinuousOn (fun ξ : ℝ ↦ |ihtRatio ξ| ^ (2 * n) / (1 + ξ)) (Ici (δ - 1)) := by
    have hr : ContinuousOn ihtRatio (Ici (δ - 1)) := by
      rw [ihtRatio_def]
      exact continuousOn_id.div (continuousOn_id.add continuousOn_const)
        fun ξ hξ ↦ by linarith [mem_Ici.mp hξ]
    exact ContinuousOn.div (hr.abs.pow (2 * n)) (continuousOn_const.add continuousOn_id)
      fun ξ hξ ↦ by linarith [mem_Ici.mp hξ]
  exact abs_disp_sub_le_integral_of_deriv_bound hx h0 huA huS hF
    (fun s hs ↦ by linarith [hAδ s hs])
    fun s hs ↦ abs_deriv_sub_le_ihtStressError n hμ (hS s hs)
      (by linarith [hAδ s hs]) (heq s hs)

/-- Geometric displacement-error bound for the order-`n` Taylor approximation on `[0, x]`. -/
theorem abs_disp_sub_le_taylor_geom (n : ℕ) {μ x δ q : ℝ} {uApprox uStar : ℝ → ℝ}
    (hx : 0 ≤ x) (hμ : 0 < μ) (hδ : 0 < δ) (h0 : uApprox 0 = uStar 0)
    (huA : ContDiffOn ℝ 1 uApprox (Icc 0 x)) (huS : ContDiffOn ℝ 1 uStar (Icc 0 x))
    (hA : ∀ s ∈ Ioo 0 x, δ ≤ 1 + deriv uApprox s)
    (hq : ∀ s ∈ Ioo 0 x, |deriv uApprox s| ≤ q)
    (hS : ∀ s ∈ Ioo 0 x, -1 < deriv uStar s)
    (heq : ∀ s ∈ Ioo 0 x,
      piolaStress1D μ (1 + deriv uStar s) = taylorStress1D n μ (deriv uApprox s)) :
    |uApprox x - uStar x| ≤ (x / δ) * q ^ n := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [h0]
  · have hq0 : 0 ≤ q := (abs_nonneg _).trans (hq (x / 2) ⟨half_pos hx_pos, half_lt_self hx_pos⟩)
    have hF : ContinuousOn (fun ξ : ℝ ↦ |ξ| ^ n / (1 + ξ)) (Ici (δ - 1)) :=
      ContinuousOn.div (continuous_abs.pow n).continuousOn
        (continuousOn_const.add continuousOn_id) fun ξ hξ ↦ by linarith [mem_Ici.mp hξ]
    have hiF := intervalIntegrable_comp_deriv hx huA hF (fun s hs ↦ by linarith [hA s hs])
    have hint_le : (∫ s in (0 : ℝ)..x, |deriv uApprox s| ^ n / (1 + deriv uApprox s)) ≤
        ∫ _ in (0 : ℝ)..x, q ^ n / δ := by
      refine intervalIntegral.integral_mono_ae_restrict hx hiF intervalIntegrable_const ?_
      change ∀ᵐ s ∂volume.restrict (Icc 0 x), _
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne 0, ae_ne x] with s hs0 hsx hs
      have hs' : s ∈ Ioo 0 x := ⟨hs.1.lt_of_ne' hs0, hs.2.lt_of_ne hsx⟩
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hq s hs') n)
        hδ (hA s hs')
    have hbase := abs_disp_sub_le_integral_taylorStressError n hx hμ h0 huA huS
      ⟨δ, hδ, hA⟩ hS heq
    refine hbase.trans (hint_le.trans_eq ?_)
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring

/-- Geometric convergence `uApprox n x - uStar x → 0` as `n → ∞` for Taylor approximations. -/
theorem tendsto_disp_sub_taylor_zero {μ x : ℝ} {uApprox : ℕ → ℝ → ℝ} {uStar : ℝ → ℝ}
    (hx : 0 ≤ x) (hμ : 0 < μ) (h0 : ∀ n : ℕ, uApprox n 0 = uStar 0)
    (huA : ∀ n : ℕ, ContDiffOn ℝ 1 (uApprox n) (Icc 0 x))
    (huS : ContDiffOn ℝ 1 uStar (Icc 0 x))
    (hA : ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ s ∈ Ioo 0 x, δ ≤ 1 + deriv (uApprox n) s)
    (hq : ∃ q : ℝ, q < 1 ∧ ∀ n : ℕ, ∀ s ∈ Ioo 0 x, |deriv (uApprox n) s| ≤ q)
    (hS : ∀ s ∈ Ioo 0 x, -1 < deriv uStar s)
    (heq : ∀ n : ℕ, ∀ s ∈ Ioo 0 x,
      piolaStress1D μ (1 + deriv uStar s) = taylorStress1D n μ (deriv (uApprox n) s)) :
    Filter.Tendsto (fun n : ℕ ↦ uApprox n x - uStar x) Filter.atTop (𝓝 0) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [h0]
  · obtain ⟨δ, hδ, hA'⟩ := hA
    obtain ⟨q, hq1, hq'⟩ := hq
    have hq0 : 0 ≤ q := (abs_nonneg _).trans (hq' 0 (x / 2) ⟨half_pos hx_pos, half_lt_self hx_pos⟩)
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (x / δ))
    rw [Real.norm_eq_abs]
    exact abs_disp_sub_le_taylor_geom n hx hμ hδ (h0 n) (huA n) huS (hA' n) (hq' n) hS (heq n)

private lemma abs_ihtRatio_le_of_bounds {δ M ξ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1 + ξ) (h2 : ξ ≤ M) :
    let q := max ((1 - min δ 1) / (1 + min δ 1)) (max M 0 / (max M 0 + 2))
    0 ≤ q ∧ q < 1 ∧ |ihtRatio ξ| ≤ q := by
  set δ₀ := min δ 1; set M₀ := max M 0
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀_le : δ₀ ≤ 1 := min_le_right _ _
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hqL_nn : 0 ≤ (1 - δ₀) / (1 + δ₀) := div_nonneg (by linarith) (by linarith)
  have hqL_lt : (1 - δ₀) / (1 + δ₀) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hqR_lt : M₀ / (M₀ + 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨le_max_of_le_left hqL_nn, max_lt hqL_lt hqR_lt, ?_⟩
  have hden : 0 < ξ + 2 := by linarith
  rw [ihtRatio_apply]
  by_cases hξ0 : 0 ≤ ξ
  · refine le_max_of_le_right ?_
    rw [abs_of_nonneg (div_nonneg hξ0 hden.le), div_le_div_iff₀ hden (by linarith)]
    nlinarith [le_max_left M 0]
  · refine le_max_of_le_left ?_
    have hξ_neg : ξ < 0 := lt_of_not_ge hξ0
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hξ_neg.le hden.le), ← neg_div,
      div_le_div_iff₀ hden (by linarith)]
    nlinarith [min_le_left δ 1]

/-- Geometric displacement-error bound for the order-`n` IHT approximation on `[0, x]`. -/
theorem abs_disp_sub_le_iht_geom (n : ℕ) {μ x δ M : ℝ} {uApprox uStar : ℝ → ℝ}
    (hx : 0 ≤ x) (hμ : 0 < μ) (hδ : 0 < δ) (h0 : uApprox 0 = uStar 0)
    (huA : ContDiffOn ℝ 1 uApprox (Icc 0 x)) (huS : ContDiffOn ℝ 1 uStar (Icc 0 x))
    (hA : ∀ s ∈ Ioo 0 x, δ ≤ 1 + deriv uApprox s)
    (hM : ∀ s ∈ Ioo 0 x, deriv uApprox s ≤ M)
    (hS : ∀ s ∈ Ioo 0 x, -1 < deriv uStar s)
    (heq : ∀ s ∈ Ioo 0 x,
      piolaStress1D μ (1 + deriv uStar s) = ihtStress1D n μ (deriv uApprox s)) :
    let q := max ((1 - min δ 1) / (1 + min δ 1)) (max M 0 / (max M 0 + 2))
    0 ≤ q ∧ q < 1 ∧ |uApprox x - uStar x| ≤ (x / δ) * q ^ (2 * n) := by
  set q := max ((1 - min δ 1) / (1 + min δ 1)) (max M 0 / (max M 0 + 2))
  have hqL_nn : 0 ≤ (1 - min δ 1) / (1 + min δ 1) :=
    div_nonneg (sub_nonneg.mpr (min_le_right _ _)) (by linarith [lt_min hδ zero_lt_one])
  have hqL_lt : (1 - min δ 1) / (1 + min δ 1) < 1 :=
    (div_lt_one (by linarith [lt_min hδ zero_lt_one])).mpr (by linarith [lt_min hδ zero_lt_one])
  have hqR_lt : max M 0 / (max M 0 + 2) < 1 :=
    (div_lt_one (by linarith [le_max_right M 0])).mpr (by linarith [le_max_right M 0])
  refine ⟨le_max_of_le_left hqL_nn, max_lt hqL_lt hqR_lt, ?_⟩
  rcases hx.eq_or_lt with rfl | _
  · simp [h0]
  · have hF : ContinuousOn (fun ξ : ℝ ↦ |ihtRatio ξ| ^ (2 * n) / (1 + ξ)) (Ici (δ - 1)) := by
      have hr : ContinuousOn ihtRatio (Ici (δ - 1)) := by
        rw [ihtRatio_def]
        exact continuousOn_id.div (continuousOn_id.add continuousOn_const)
          fun ξ hξ ↦ by linarith [mem_Ici.mp hξ]
      exact ContinuousOn.div (hr.abs.pow (2 * n)) (continuousOn_const.add continuousOn_id)
        fun ξ hξ ↦ by linarith [mem_Ici.mp hξ]
    have hiF := intervalIntegrable_comp_deriv hx huA hF (fun s hs ↦ by linarith [hA s hs])
    have hint_le : (∫ s in (0 : ℝ)..x,
        |ihtRatio (deriv uApprox s)| ^ (2 * n) / (1 + deriv uApprox s)) ≤
        ∫ _ in (0 : ℝ)..x, q ^ (2 * n) / δ := by
      refine intervalIntegral.integral_mono_ae_restrict hx hiF intervalIntegrable_const ?_
      change ∀ᵐ s ∂volume.restrict (Icc 0 x), _
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne 0, ae_ne x] with s hs0 hsx hs
      have hs' : s ∈ Ioo 0 x := ⟨hs.1.lt_of_ne' hs0, hs.2.lt_of_ne hsx⟩
      have hbd := (abs_ihtRatio_le_of_bounds hδ (hA s hs') (hM s hs')).2.2
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hbd (2 * n))
        hδ (hA s hs')
    have hbase := abs_disp_sub_le_integral_ihtStressError n hx hμ h0 huA huS
      ⟨δ, hδ, hA⟩ hS heq
    refine hbase.trans (hint_le.trans_eq ?_)
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring

/-- Geometric convergence `uApprox n x - uStar x → 0` as `n → ∞` for IHT approximations. -/
theorem tendsto_disp_sub_iht_zero {μ x : ℝ} {uApprox : ℕ → ℝ → ℝ} {uStar : ℝ → ℝ}
    (hx : 0 ≤ x) (hμ : 0 < μ) (h0 : ∀ n : ℕ, uApprox n 0 = uStar 0)
    (huA : ∀ n : ℕ, ContDiffOn ℝ 1 (uApprox n) (Icc 0 x))
    (huS : ContDiffOn ℝ 1 uStar (Icc 0 x))
    (hA : ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ s ∈ Ioo 0 x, δ ≤ 1 + deriv (uApprox n) s)
    (hM : ∃ M : ℝ, ∀ n : ℕ, ∀ s ∈ Ioo 0 x, deriv (uApprox n) s ≤ M)
    (hS : ∀ s ∈ Ioo 0 x, -1 < deriv uStar s)
    (heq : ∀ n : ℕ, ∀ s ∈ Ioo 0 x,
      piolaStress1D μ (1 + deriv uStar s) = ihtStress1D n μ (deriv (uApprox n) s)) :
    Filter.Tendsto (fun n : ℕ ↦ uApprox n x - uStar x) Filter.atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hA'⟩ := hA
  obtain ⟨M, hM'⟩ := hM
  set q := max ((1 - min δ 1) / (1 + min δ 1)) (max M 0 / (max M 0 + 2))
  have h0b := abs_disp_sub_le_iht_geom 0 hx hμ hδ (h0 0) (huA 0) huS (hA' 0) (hM' 0) hS (heq 0)
  have hq0 : 0 ≤ q := h0b.1
  have hq1 : q < 1 := h0b.2.1
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  refine squeeze_zero_norm (fun n ↦ ?_)
    (by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq2_nn hq2_lt).const_mul (x / δ))
  rw [Real.norm_eq_abs]
  simpa only [pow_mul] using
    (abs_disp_sub_le_iht_geom n hx hμ hδ (h0 n) (huA n) huS (hA' n) (hM' n) hS (heq n)).2.2

end Papers.arxiv_2605_29181
