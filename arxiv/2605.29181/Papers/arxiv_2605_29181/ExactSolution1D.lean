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

public import Papers.arxiv_2605_29181.ContinuumTheory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Form Exact Solution and Linear-Body-Force Strain Threshold

Verification and uniqueness of the closed-form analytical stretch and displacement for the
one-dimensional Neo-Hookean boundary-value problem, together with the exact `κ = 3` linear
body-force strain threshold for Taylor-series validity under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_29181.exactStretch1D_pos`, `exactStretch1D_sub_inv`,
  `piolaStress1D_exactStretch1D`, `minus_branch_stretch_neg`,
  `eq_exactStretch1D_of_pos_of_piolaStress1D`: positivity, equilibrium identity, and branch
  uniqueness of the closed-form axial stretch.
- `Papers.arxiv_2605_29181.hasDerivAt_exactDisplacement1D`, `deriv_exactDisplacement1D`,
  `isStrongSolution1D_exactDisplacement1D`, `eqOn_exactDisplacement1D_of_isStrongSolution1D`,
  `isWeakSolution1D_and_strictMin_exactDisplacement1D`: verification and uniqueness of the
  closed-form exact displacement in both strong and `H¹(0, L)` weak forms.
- `Papers.arxiv_2605_29181.abs_deriv_exactDisplacement1D_linearBodyForce_lt_one`,
  `deriv_exactDisplacement1D_linearBodyForce_three_zero`,
  `one_lt_deriv_exactDisplacement1D_linearBodyForce_zero`: exact `κ = 3` Taylor-convergence
  threshold for linear body-force loading.

## Source correspondence

- `arXiv:2605.29181v2`, `main.tex`: Sections `\ref{sec:math_model}`,
  `\ref{sec:NeoHookean_developement}`, and `\ref{sec:examples}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_29181

open Filter MeasureTheory Set
open scoped Topology

private theorem hasDerivAt_congr {f g : ℝ → ℝ} {d₁ d₂ x : ℝ} (h : HasDerivAt f d₁ x)
    (hf : ∀ s, g s = f s) (hd : d₁ = d₂) : HasDerivAt g d₂ x :=
  hd ▸ h.congr_of_eventuallyEq (Eventually.of_forall hf)

private theorem continuousOn_neg_fn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (fun x ↦ -f x) (Icc a b) :=
  hf.neg.congr fun _ _ ↦ by simp

private theorem hasDerivAt_of_contDiffOn_Icc {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt u (derivWithin u (Icc a b) x) x :=
  (hu.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

private theorem deriv_eq_derivWithin_Ioo {a b : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    deriv u x = derivWithin u (Icc a b) x :=
  (hasDerivAt_of_contDiffOn_Icc hu hx).deriv

/-- Strict positivity of the physically admissible stretch branch `exactStretch1D` everywhere. -/
theorem exactStretch1D_pos (L μ pBar : ℝ) (B : ℝ → ℝ) (x : ℝ) :
    0 < exactStretch1D L μ pBar B x := by
  rw [exactStretch1D_apply]
  set H := normalizedStressIntegral L μ pBar B x
  have hlt : |H| < Real.sqrt (H ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs H]; exact Real.sqrt_lt_sqrt (sq_nonneg H) (by linarith)
  linarith [neg_le_abs H]

/-- The closed-form stretch `exactStretch1D` satisfies
`lam - lam⁻¹ = normalizedStressIntegral`. -/
theorem exactStretch1D_sub_inv (L μ pBar : ℝ) (B : ℝ → ℝ) (x : ℝ) :
    exactStretch1D L μ pBar B x - (exactStretch1D L μ pBar B x)⁻¹ =
      normalizedStressIntegral L μ pBar B x := by
  set H := normalizedStressIntegral L μ pBar B x
  set S := Real.sqrt (H ^ 2 + 4)
  have hS2 : S ^ 2 = H ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hlam : exactStretch1D L μ pBar B x = (1 / 2) * (H + S) := exactStretch1D_apply L μ pBar B x
  have hinv : (exactStretch1D L μ pBar B x)⁻¹ = (1 / 2) * (S - H) := by
    apply inv_eq_of_mul_eq_one_right
    rw [hlam]
    calc (1 / 2 : ℝ) * (H + S) * ((1 / 2) * (S - H))
        = (S ^ 2 - H ^ 2) / 4 := by ring
      _ = 1 := by rw [hS2]; ring
  rw [hinv, hlam]; ring

/-- For nonzero shear modulus `μ ≠ 0`, `piolaStress1D μ` evaluated at `exactStretch1D` equals
the integrated axial force `(∫ s in x..L, B s) + pBar`. -/
theorem piolaStress1D_exactStretch1D {L μ pBar : ℝ} (hμ : μ ≠ 0) (B : ℝ → ℝ) (x : ℝ) :
    piolaStress1D μ (exactStretch1D L μ pBar B x) = (∫ s in x..L, B s) + pBar := by
  rw [piolaStress1D_apply, exactStretch1D_sub_inv, normalizedStressIntegral_apply]
  field_simp [hμ]

/-- The negative quadratic branch `(H - √(H^2 + 4)) / 2` is strictly negative for every `H : ℝ`
and is therefore kinematically inadmissible. -/
theorem minus_branch_stretch_neg (H : ℝ) :
    (1 / 2 : ℝ) * (H - Real.sqrt (H ^ 2 + 4)) < 0 := by
  have hlt : |H| < Real.sqrt (H ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs H]; exact Real.sqrt_lt_sqrt (sq_nonneg H) (by linarith)
  linarith [le_abs_self H]

/-- Any positive stretch `lam > 0` satisfying `piolaStress1D μ lam = (∫ s in x..L, B s) + pBar`
for `μ > 0` coincides with `exactStretch1D L μ pBar B x`. -/
theorem eq_exactStretch1D_of_pos_of_piolaStress1D {L μ pBar lam x : ℝ} {B : ℝ → ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam)
    (hP : piolaStress1D μ lam = (∫ s in x..L, B s) + pBar) :
    lam = exactStretch1D L μ pBar B x := by
  have hH : lam - lam⁻¹ = normalizedStressIntegral L μ pBar B x := by
    rw [piolaStress1D_eq_iff_div hμ.ne'] at hP
    rw [hP, normalizedStressIntegral_apply]; ring
  have hsq : normalizedStressIntegral L μ pBar B x ^ 2 + 4 = (lam + lam⁻¹) ^ 2 := by
    rw [← hH]
    calc (lam - lam⁻¹) ^ 2 + 4
        = (lam - lam⁻¹) ^ 2 + 4 * (lam * lam⁻¹) := by rw [mul_inv_cancel₀ hlam.ne', mul_one]
      _ = (lam + lam⁻¹) ^ 2 := by ring
  rw [exactStretch1D_apply, hsq, Real.sqrt_sq (by positivity), ← hH]; ring

private theorem hasDerivAt_integral_to_upper (L : ℝ) {B : ℝ → ℝ} (hB : Continuous B) (x : ℝ) :
    HasDerivAt (fun s ↦ ∫ t in s..L, B t) (-B x) x := by
  have hint := (intervalIntegral.integral_hasStrictDerivAt_right (hB.intervalIntegrable L x)
    (hB.stronglyMeasurableAtFilter volume (𝓝 x)) hB.continuousAt).hasDerivAt.neg
  exact hasDerivAt_congr hint (fun s ↦ intervalIntegral.integral_symm L s) rfl

private theorem continuous_exactStretch1D (L μ pBar : ℝ) {B : ℝ → ℝ} (hB : Continuous B) :
    Continuous (exactStretch1D L μ pBar B) := by
  have hInt : Continuous (fun x ↦ ∫ s in x..L, B s) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_integral_to_upper L hB x).continuousAt
  have hH : Continuous (normalizedStressIntegral L μ pBar B) := by
    rw [normalizedStressIntegral_def]; exact (continuous_const.mul hInt).add continuous_const
  rw [exactStretch1D_def]
  exact continuous_const.mul (hH.add (((hH.pow 2).add continuous_const).sqrt))

/-- For continuous body force `B`, `exactDisplacement1D` has derivative `exactStretch1D - 1` at
every point `x : ℝ`. -/
theorem hasDerivAt_exactDisplacement1D (L μ uBar pBar : ℝ) {B : ℝ → ℝ} (hB : Continuous B)
    (x : ℝ) :
    HasDerivAt (exactDisplacement1D L μ uBar pBar B)
      (exactStretch1D L μ pBar B x - 1) x := by
  rw [exactDisplacement1D_def]
  have hf : Continuous (fun s ↦ exactStretch1D L μ pBar B s - 1) :=
    (continuous_exactStretch1D L μ pBar hB).sub continuous_const
  have hint := (intervalIntegral.integral_hasStrictDerivAt_right (hf.intervalIntegrable 0 x)
    (hf.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuousAt).hasDerivAt
  exact hasDerivAt_congr ((hasDerivAt_const x uBar).add hint) (fun _ ↦ rfl) (zero_add _)

/-- Pointwise derivative formula for `exactDisplacement1D` when `B` is continuous. -/
theorem deriv_exactDisplacement1D (L μ uBar pBar : ℝ) {B : ℝ → ℝ} (hB : Continuous B) (x : ℝ) :
    deriv (exactDisplacement1D L μ uBar pBar B) x = exactStretch1D L μ pBar B x - 1 :=
  (hasDerivAt_exactDisplacement1D L μ uBar pBar hB x).deriv

/-- For `L > 0`, `μ > 0`, and continuous body force `B`, `exactDisplacement1D` is a strong solution
of the one-dimensional Neo-Hookean boundary-value problem on `[0, L]`. -/
theorem isStrongSolution1D_exactDisplacement1D {L μ uBar pBar : ℝ} {B : ℝ → ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hB : Continuous B) :
    IsStrongSolution1D L μ uBar pBar B (exactDisplacement1D L μ uBar pBar B) := by
  let u := exactDisplacement1D L μ uBar pBar B
  have hud := uniqueDiffOn_Icc hL
  have hdu : ∀ x : ℝ, HasDerivAt u (exactStretch1D L μ pBar B x - 1) x :=
    hasDerivAt_exactDisplacement1D L μ uBar pBar hB
  have hderiv_u : deriv u = fun x ↦ exactStretch1D L μ pBar B x - 1 := by
    funext x; exact (hdu x).deriv
  have hu_c1 : ContDiff ℝ 1 u := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hdu x).differentiableAt,
    by rw [hderiv_u]; exact (continuous_exactStretch1D L μ pBar hB).sub continuous_const⟩
  have hdw_eq : ∀ x ∈ Icc 0 L,
      derivWithin u (Icc 0 L) x = exactStretch1D L μ pBar B x - 1 := fun x hx ↦
    (hdu x).hasDerivWithinAt.derivWithin (hud x hx)
  have hlam : ∀ x ∈ Icc 0 L,
      1 + derivWithin u (Icc 0 L) x = exactStretch1D L μ pBar B x := fun x hx ↦ by
    rw [hdw_eq x hx]; ring
  have hP_eq_on : EqOn (fun x ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) x))
      (fun x ↦ (∫ s in x..L, B s) + pBar) (Icc 0 L) := fun x hx ↦ by
    dsimp only; rw [hlam x hx, piolaStress1D_exactStretch1D hμ.ne' B x]
  have hdP : ∀ x : ℝ, HasDerivAt (fun s ↦ (∫ t in s..L, B t) + pBar) (-B x) x := fun x ↦
    hasDerivAt_congr ((hasDerivAt_integral_to_upper L hB x).add (hasDerivAt_const x pBar))
      (fun _ ↦ rfl) (add_zero _)
  have hP_c1 : ContDiff ℝ 1 (fun s ↦ (∫ t in s..L, B t) + pBar) :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hdP x).differentiableAt, by
      have heq_d : deriv (fun s ↦ (∫ t in s..L, B t) + pBar) = fun x ↦ -B x := by
        funext x; exact (hdP x).deriv
      rw [heq_d]; exact hB.neg⟩
  have hlam_min : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc 0 L, δ ≤ exactStretch1D L μ pBar B x := by
    obtain ⟨x₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le)
      (continuous_exactStretch1D L μ pBar hB).continuousOn
    exact ⟨exactStretch1D L μ pBar B x₀, exactStretch1D_pos L μ pBar B x₀, fun x hx ↦ hmin hx⟩
  obtain ⟨δ, hδ, hlam_ge⟩ := hlam_min
  rw [isStrongSolution1D_iff]
  refine ⟨?_, hu_c1.contDiffOn, hP_c1.contDiffOn.congr hP_eq_on, ?_, ?_⟩
  · rw [isAdmissibleDisplacement_iff]
    refine ⟨TauCeti.isInH1Interval_of_contDiffOn (Complex.ofRealCLM.contDiff.comp hu_c1).contDiffOn,
      by simp [exactDisplacement1D_apply], δ, hδ, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [(hdu x).deriv]
    simpa [sub_add_cancel] using hlam_ge x (Ioo_subset_Icc_self hx)
  · intro x hx
    have hloc : (fun s ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) s)) =ᶠ[𝓝 x]
        fun s ↦ (∫ t in s..L, B t) + pBar :=
      Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) fun y hy ↦ hP_eq_on hy
    rw [hloc.deriv_eq, (hdP x).deriv]; ring
  · simpa [u] using hP_eq_on (right_mem_Icc.mpr hL.le)

/-- Every strong solution `u` on `[0, L]` (`0 < μ`) with `B` continuous on `[0, L]` agrees with
`exactDisplacement1D` at every point of `[0, L]`. -/
theorem eqOn_exactDisplacement1D_of_isStrongSolution1D {L μ uBar pBar : ℝ} {B u : ℝ → ℝ}
    (hμ : 0 < μ) (hB : ContinuousOn B (Icc 0 L))
    (hu : IsStrongSolution1D L μ uBar pBar B u) :
    EqOn u (exactDisplacement1D L μ uBar pBar B) (Icc 0 L) := by
  intro x hx
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hL0 | hL
  · have hx0 : x = 0 := by linarith [hx.1, hx.2, hL0]
    subst hx0
    rcases (isStrongSolution1D_iff L μ uBar pBar B u).mp hu with ⟨hu_adm, _, _, _, _⟩
    rcases (isAdmissibleDisplacement_iff L uBar u).mp hu_adm with ⟨_, hu0, _⟩
    simp [hu0, exactDisplacement1D_apply]
  · rcases (isStrongSolution1D_iff L μ uBar pBar B u).mp hu with
      ⟨hu_adm, hu_c1, hP_c1, heq, hPL⟩
    rcases (isAdmissibleDisplacement_iff L uBar u).mp hu_adm with ⟨_, hu0, δ, hδ, hu_ae⟩
    have hu_pos : ∀ y ∈ Icc 0 L, 0 < 1 + derivWithin u (Icc 0 L) y := fun y hy ↦ by
      refine hδ.trans_le ?_
      by_contra hlt
      push Not at hlt
      have hud := uniqueDiffOn_Icc hL
      have hcont : ContinuousOn (fun z ↦ 1 + derivWithin u (Icc 0 L) z) (Icc 0 L) :=
        continuousOn_const.add (hu_c1.continuousOn_derivWithin hud le_rfl)
      obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont y hy)
        (δ - (1 + derivWithin u (Icc 0 L) y)) (by linarith)
      set c := max (0 : ℝ) (y - r / 2)
      set d := min L (y + r / 2)
      have hcd : c < d := by
        simp only [c, d, lt_min_iff, max_lt_iff]
        exact ⟨⟨hL, by linarith [hy.1, hy.2]⟩, ⟨by linarith [hy.1, hy.2], by linarith⟩⟩
      have hsub_Ioo : Ioo c d ⊆ Ioo 0 L :=
        fun z hz ↦ ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩
      have hbad : ∀ z ∈ Ioo c d, ¬ δ ≤ 1 + deriv u z := fun z hz hge ↦ by
        have hz_Ioo := hsub_Ioo hz
        have hdist : dist (1 + derivWithin u (Icc 0 L) z) (1 + derivWithin u (Icc 0 L) y) <
            δ - (1 + derivWithin u (Icc 0 L) y) := by
          apply hball (Ioo_subset_Icc_self hz_Ioo)
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [(le_max_right (0 : ℝ) (y - r / 2)).trans_lt hz.1],
            by linarith [hz.2.trans_le (min_le_right L (y + r / 2))]⟩
        rw [Real.dist_eq, abs_lt] at hdist
        rw [deriv_eq_derivWithin_Ioo hu_c1 hz_Ioo] at hge
        linarith
      have hnull : volume (Ioo c d) = 0 := by
        have hae := hu_ae
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae
        have hsub : Ioo c d ⊆ {z | ¬ δ ≤ 1 + deriv u z} ∩ Ioo 0 L :=
          fun z hz ↦ ⟨hbad z hz, hsub_Ioo hz⟩
        exact measure_mono_null hsub hae
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
      linarith
    have hP_val : ∀ y ∈ Icc 0 L,
        piolaStress1D μ (1 + derivWithin u (Icc 0 L) y) = (∫ s in y..L, B s) + pBar :=
      fun y hy ↦ by
        have hsub : Icc y L ⊆ Icc 0 L := Icc_subset_Icc_left hy.1
        have hd : ∀ s ∈ Ioo y L,
            HasDerivAt (fun t ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) t)) (-B s) s :=
          fun s hs ↦ by
            have hs' : s ∈ Ioo 0 L := ⟨hy.1.trans_lt hs.1, hs.2⟩
            have hd0 := hasDerivAt_of_contDiffOn_Icc hP_c1 hs'
            have hd_eq :
                derivWithin (fun t ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) t))
                  (Icc 0 L) s = -B s := by
              rw [← deriv_eq_derivWithin_Ioo hP_c1 hs']; linarith [heq s hs']
            rwa [hd_eq] at hd0
        have hnegB : ContinuousOn (fun s ↦ -B s) (Icc y L) :=
          (continuousOn_neg_fn hB).mono hsub
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2
          (hP_c1.continuousOn.mono hsub) hd (hnegB.intervalIntegrable_of_Icc hy.2)
        rw [intervalIntegral.integral_neg, hPL] at hftc; linarith
    have hstr_eq : ∀ y ∈ Icc 0 L,
        derivWithin u (Icc 0 L) y = exactStretch1D L μ pBar B y - 1 := fun y hy ↦ by
      linarith [eq_exactStretch1D_of_pos_of_piolaStress1D hμ (hu_pos y hy) (hP_val y hy)]
    have hInt_cont : ContinuousOn (fun s ↦ ∫ t in s..L, B t) (Icc 0 L) :=
      (show ContinuousOn
          (fun s ↦ piolaStress1D μ (1 + derivWithin u (Icc 0 L) s) - pBar) (Icc 0 L) from
        fun s hs ↦ (hP_c1.continuousOn s hs).sub continuousWithinAt_const).congr
        fun s hs ↦ by linarith [hP_val s hs]
    have hex_cont : ContinuousOn (fun s ↦ exactStretch1D L μ pBar B s - 1) (Icc 0 L) :=
      fun s hs ↦ by
        have hH_c : ContinuousWithinAt (normalizedStressIntegral L μ pBar B) (Icc 0 L) s := by
          rw [normalizedStressIntegral_def]
          exact (continuousWithinAt_const.mul (hInt_cont s hs)).add continuousWithinAt_const
        rw [exactStretch1D_def]
        exact (continuousWithinAt_const.mul
          (hH_c.add (((hH_c.pow 2).add continuousWithinAt_const).sqrt))).sub
          continuousWithinAt_const
    have hsub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
    have hdu_Ioo : ∀ s ∈ Ioo 0 x, HasDerivAt u (exactStretch1D L μ pBar B s - 1) s := fun s hs ↦ by
      have hs' : s ∈ Ioo 0 L := ⟨hs.1, hs.2.trans_le hx.2⟩
      have hd0 := hasDerivAt_of_contDiffOn_Icc hu_c1 hs'
      rwa [hstr_eq s (Ioo_subset_Icc_self hs')] at hd0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hu_c1.continuousOn.mono hsub) hdu_Ioo ((hex_cont.mono hsub).intervalIntegrable_of_Icc hx.1)
    rw [exactDisplacement1D_apply, hu0] at *; linarith

/-- For `L > 0`, `μ > 0`, and continuous body force `B`, `exactDisplacement1D` is a weak solution
and strictly minimizes `potentialEnergy1D` over all distinct admissible displacements on
`[0, L]`. -/
theorem isWeakSolution1D_and_strictMin_exactDisplacement1D {L μ uBar pBar : ℝ} {B : ℝ → ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hB : Continuous B) :
    IsWeakSolution1D L μ uBar pBar B (exactDisplacement1D L μ uBar pBar B) ∧
      ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
        (∃ x ∈ Icc 0 L, w x ≠ exactDisplacement1D L μ uBar pBar B x) →
        potentialEnergy1D L μ pBar B (exactDisplacement1D L μ uBar pBar B) <
          potentialEnergy1D L μ pBar B w := by
  have hstrong := isStrongSolution1D_exactDisplacement1D (uBar := uBar) (pBar := pBar) hL hμ hB
  have hweak := hstrong.isWeakSolution1D hL hB.continuousOn
  exact ⟨hweak, fun w hw hne ↦
    potentialEnergy1D_lt_of_isWeakSolution1D hL hμ hB.continuousOn hweak hw hne⟩

/-- Closed-form axial displacement gradient for unit bar length `L = 1`, unit modulus `μ = 1`,
traction-free right end `pBar = 0`, and linear body force `B(x) = κ * x`. -/
theorem deriv_exactDisplacement1D_linearBodyForce (uBar κ x : ℝ) :
    deriv (exactDisplacement1D 1 1 uBar 0 (fun s ↦ κ * s)) x =
      (1 / 2) * ((κ / 2) * (1 - x ^ 2) + Real.sqrt (((κ / 2) * (1 - x ^ 2)) ^ 2 + 4)) - 1 := by
  have hB : Continuous (fun s : ℝ ↦ κ * s) := continuous_const.mul continuous_id
  rw [deriv_exactDisplacement1D 1 1 uBar 0 hB x, exactStretch1D_apply,
    normalizedStressIntegral_apply]
  have hint : (∫ s in x..(1 : ℝ), κ * s) = (κ / 2) * (1 - x ^ 2) := by
    have hd : ∀ s ∈ uIcc x (1 : ℝ), HasDerivAt (fun t : ℝ ↦ (κ / 2) * t ^ 2) (κ * s) s :=
      fun s _ ↦ hasDerivAt_congr ((hasDerivAt_pow 2 s).const_mul (κ / 2)) (fun _ ↦ rfl)
        (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hB.intervalIntegrable x 1)]; ring
  rw [hint]; ring_nf

/-- For `0 ≤ κ < 3`, the exact displacement gradient under linear body force `B(x) = κ * x`
satisfies `|u'(x)| < 1` at every `x ∈ [0, 1]`, guaranteeing Taylor-series convergence of
`\ln(1 + u'(x))` throughout `[0, 1]`. -/
theorem abs_deriv_exactDisplacement1D_linearBodyForce_lt_one {κ : ℝ} (uBar : ℝ) (hκ0 : 0 ≤ κ)
    (hκ3 : κ < 3) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |deriv (exactDisplacement1D 1 1 uBar 0 (fun s ↦ κ * s)) x| < 1 := by
  rw [deriv_exactDisplacement1D_linearBodyForce]
  let H := (κ / 2) * (1 - x ^ 2)
  have hx2_le : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have hH_nn : 0 ≤ H := mul_nonneg (by positivity) (by linarith)
  have hH_lt : H < 3 / 2 := by
    have hle : H ≤ (κ / 2) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg x]) (by positivity)
    linarith
  have hsqrt_ge : 2 ≤ Real.sqrt (H ^ 2 + 4) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg H])
  have hsqrt_lt : Real.sqrt (H ^ 2 + 4) < 4 - H := by
    rw [← Real.sqrt_sq (show 0 ≤ 4 - H by linarith)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  change |(1 / 2) * (H + Real.sqrt (H ^ 2 + 4)) - 1| < 1
  rw [abs_lt]; exact ⟨by linarith, by linarith⟩

/-- At the critical loading `κ = 3`, the exact axial strain at the fixed end `x = 0` reaches the
Taylor radius-of-convergence boundary `u'(0) = 1`. -/
theorem deriv_exactDisplacement1D_linearBodyForce_three_zero (uBar : ℝ) :
    deriv (exactDisplacement1D 1 1 uBar 0 (fun s ↦ 3 * s)) 0 = 1 := by
  rw [deriv_exactDisplacement1D_linearBodyForce]
  have hsq : (((3 : ℝ) / 2) * (1 - (0 : ℝ) ^ 2)) ^ 2 + 4 = (5 / 2) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]; norm_num

/-- For `κ > 3`, the exact axial strain at `x = 0` strictly exceeds `1`, taking `\ln(1 + u')`
outside the radius of convergence of its Maclaurin series. -/
theorem one_lt_deriv_exactDisplacement1D_linearBodyForce_zero {κ : ℝ} (uBar : ℝ) (hκ : 3 < κ) :
    1 < deriv (exactDisplacement1D 1 1 uBar 0 (fun s ↦ κ * s)) 0 := by
  rw [deriv_exactDisplacement1D_linearBodyForce]
  have h0 : (κ / 2) * (1 - (0 : ℝ) ^ 2) = κ / 2 := by ring
  rw [h0]
  have hsqrt : (5 / 2 : ℝ) < Real.sqrt ((κ / 2) ^ 2 + 4) := by
    rw [show (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  linarith

end Papers.arxiv_2605_29181
