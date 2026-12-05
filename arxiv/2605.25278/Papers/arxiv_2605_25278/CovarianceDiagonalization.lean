module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivang Rawat, Flaviano Morone, David J.
   Heeger, Stefano Martiniani, "Exact Variance and Fano Factor for Arbitrary Level Crossings in
   Stationary Gaussian Processes", arXiv:2605.25278, https://arxiv.org/abs/2605.25278. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2605_25278.SpectralRepresentation

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Correlation Positivity, 4-Jet Covariance Diagonalization, and Integrability Bounds

Strict positivity of the correlation parameters `α(t)` and `β(t)` away from `t = 0` (Theorem E.1),
orthogonal block-diagonalization and completing the square for the `4 × 4` two-time 1-jet
covariance matrix `Σ_Q(t)` (`covMatQ`), and local Geman and long-time Piterbarg integrability
criteria for stationary centered Gaussian processes.

## Main declarations

- `Papers.arxiv_2605_25278.corrAlpha`, `corrBeta`, `corrGamma`, `corrDelta`: correlation
  parameters for the diagonalized two-time velocity Gaussian density.
- `Papers.arxiv_2605_25278.positivity_of_correlation_term`,
  `positivity_of_correlation_term_of_pos`, `corrAlpha_and_corrBeta_at_zero`: Theorem E.1 strict
  positivity for `t ≠ 0` and exact `t = 0` vanishing discrepancy.
- `Papers.arxiv_2605_25278.orthoBlockMat`, `orthoBlockMat_orthogonal`,
  `isUnit_orthoBlockMat`, `covMatQPlusBlock`, `covMatQMinusBlock`,
  `orthoBlockMat_mul_covMatQ_mul_transpose`, `det_covMatQ`, `det_covMatQ_eq_div_alpha_beta`,
  `posDef_covMatQ`, `covMatQ_quadForm_complete_square`, `covMatQ_quadForm_neg_lag`: orthogonal
  diagonalization, positive definiteness, completing the square, and lag sign symmetry of
  `covMatQ`.
- `Papers.arxiv_2605_25278.IsGemanIntegrable`, `IsPiterbargIntegrable`,
  `tendsto_zero_of_piterbarg`, `integrableOn_components_of_piterbarg`,
  `asymptotic_covariance_bounds`: local Geman and tail Piterbarg criteria, Barbalat decay, and
  uniform asymptotic covariance bounds.

## Source correspondence

- `arxiv.tex` (`arXiv:2605.25278`):
  `eq:geman_condition`, `section:variance_derivation1`, `eq:pieterbarg_condition`,
  `section:proof_theorem_upcrossing`, `eq:determinant_expr`, `eq:defn_alpha_beta_gamma_delta`,
  `eq:expression_for_f_Q`, `thrm:positivity_of_correlation_term`.

## Formalization Notes

- At $t = 0$, the theorem labelled `thrm:positivity_of_correlation_term` in `arXiv:2605.25278`
  quantifies over $t \ge 0$, whereas for every smooth stationary process with $r'(0) = 0$ both
  denominators $2(p^2 + (q - q_0)(r + r_0))$ and $2(p^2 + (q + q_0)(r - r_0))$ vanish at $t = 0$
  (`corrAlpha_and_corrBeta_at_zero`); strict positivity holds for all $t \neq 0$
  (`positivity_of_correlation_term`) and in particular for all $t > 0$
  (`positivity_of_correlation_term_of_pos`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology Matrix

namespace Papers.arxiv_2605_25278

/-! ### 1. Correlation Parameters -/

/-- First correlation parameter
`α(t) = -(r(t) + r(0)) / (2 (r'(t)² + (-r''(t) - (-r''(0))) (r(t) + r(0))))`. -/
def corrAlpha (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(r t + r 0) / (2 * ((deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0)))

theorem corrAlpha_def (r : ℝ → ℝ) (t : ℝ) :
    corrAlpha r t = -(r t + r 0) /
      (2 * ((deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0))) := by rfl

/-- Second correlation parameter
`β(t) = -(r(0) - r(t)) / (2 (r'(t)² + (-r''(t) + (-r''(0))) (r(t) - r(0))))`. -/
def corrBeta (r : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(r 0 - r t) / (2 * ((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0)))

theorem corrBeta_def (r : ℝ → ℝ) (t : ℝ) :
    corrBeta r t = -(r 0 - r t) /
      (2 * ((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0))) := by rfl

/-- Threshold asymmetry parameter `γ(u, t) = (√2 r'(t) / (r(t) + r(0))) u`. -/
def corrGamma (r : ℝ → ℝ) (u t : ℝ) : ℝ := (√2 * deriv r t / (r t + r 0)) * u

theorem corrGamma_def (r : ℝ → ℝ) (u t : ℝ) :
    corrGamma r u t = (√2 * deriv r t / (r t + r 0)) * u := by rfl

/-- Level scaling parameter `δ(t) = 1 / (r(t) + r(0))`. -/
def corrDelta (r : ℝ → ℝ) (t : ℝ) : ℝ := 1 / (r t + r 0)

theorem corrDelta_def (r : ℝ → ℝ) (t : ℝ) : corrDelta r t = 1 / (r t + r 0) := by rfl

/-! ### 2. Strict Positivity of `α(t)` and `β(t)` Away from `t = 0`, and `t = 0` Discrepancy -/

private lemma one_sub_cos_eq (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h1 : Real.cos x = Real.cos (x / 2 + x / 2) := by ring_nf
  have h2 := Real.cos_sq_add_sin_sq (x / 2); rw [h1, Real.cos_add]; nlinarith

private lemma one_add_cos_eq (x : ℝ) : 1 + Real.cos x = 2 * Real.cos (x / 2) ^ 2 := by
  have h1 : Real.cos x = Real.cos (x / 2 + x / 2) := by ring_nf
  have h2 := Real.cos_sq_add_sin_sq (x / 2); rw [h1, Real.cos_add]; nlinarith

private lemma sin_eq_two_mul_half (x : ℝ) :
    Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
  have h1 : Real.sin x = Real.sin (x / 2 + x / 2) := by ring_nf
  rw [h1, Real.sin_add]; ring

private lemma exists_zero_of_integral_sq_eq_zero {F : Measure ℝ}
    {g : ℝ → ℝ} (hg_int : Integrable (fun ω ↦ g ω ^ 2) F) (hint : ∫ ω, g ω ^ 2 ∂F = 0)
    (hnull : ∀ ω₀ : ℝ, F {ω₀} = 0) (hcountable : {ω : ℝ | g ω = 0}.Countable)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hF_univ : ∫ _ : ℝ, (1 : ℝ) ∂F = r₀) : False := by
  have hae : (fun ω : ℝ ↦ g ω ^ 2) =ᶠ[ae F] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg (g ω)) hg_int).mp
      hint
  have hzero_set : F {ω : ℝ | g ω = 0}ᶜ = 0 :=
    ae_iff.mp (hae.mono fun ω hω ↦ sq_eq_zero_iff.mp hω)
  have : NullSingletonClass F := ⟨hnull⟩
  have huniv0 : F Set.univ = 0 := by
    rw [← Set.union_compl_self {ω : ℝ | g ω = 0},
      measure_union_null (hcountable.measure_zero F) hzero_set]
  have hr₀_eq : r₀ = 0 := by
    rw [← hF_univ, integral_const, smul_eq_mul, mul_one, Measure.real_def, huniv0,
      ENNReal.toReal_zero]
  linarith

private lemma countable_cos_branch_roots {t lam : ℝ} (ht_pos : 0 < t) :
    {ω : ℝ | ω * Real.sin (ω * t / 2) - lam * Real.cos (ω * t / 2) = 0}.Countable := by
  let S : Set ℝ := {ω : ℝ | ω * Real.sin (ω * t / 2) - lam * Real.cos (ω * t / 2) = 0}
  let Zc : Set ℝ := {ω : ℝ | Real.cos (ω * t / 2) = 0}
  have hZc_ct : Zc.Countable := by
    refine (Set.countable_range fun k : ℤ ↦ ((2 * (k : ℝ) + 1) * Real.pi) / t).mono fun ω hω ↦ ?_
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hω
    exact ⟨k, by field_simp [ht_pos.ne']; linarith⟩
  let J : ℤ → Set ℝ := fun k ↦
    Set.Ioo (((2 * (k : ℝ) - 1) * Real.pi) / t) (((2 * (k : ℝ) + 1) * Real.pi) / t)
  have hcos_J : ∀ k : ℤ, ∀ ω ∈ J k, Real.cos (ω * t / 2) ≠ 0 := fun k ω hω hc ↦ by
    obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp hc
    have h1m : (2 * (k : ℝ) - 1) * Real.pi / 2 < (2 * (m : ℝ) + 1) * Real.pi / 2 := by
      rw [← hm]; have := (div_lt_iff₀ ht_pos).mp hω.1; linarith
    have h2m : (2 * (m : ℝ) + 1) * Real.pi / 2 < (2 * (k : ℝ) + 1) * Real.pi / 2 := by
      rw [← hm]; have := (lt_div_iff₀ ht_pos).mp hω.2; linarith
    have : k - 1 < m := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) - 1 < (m : ℝ))
    have : m < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) < (k : ℝ))
    omega
  have hsub_half : ∀ (k : ℤ) (P : ℝ → Prop), (∀ ω, P ω → ω ≠ 0) →
      (∀ a b c, P a → P c → a < b → b < c → P b) →
      (S ∩ (J k ∩ {ω | P ω})).Subsingleton := by
    intro k P hne0 hconv ω₁ h1 ω₂ h2
    by_contra hne
    suffices h : ∀ a b : ℝ, a ∈ S ∩ (J k ∩ {ω | P ω}) →
        b ∈ S ∩ (J k ∩ {ω | P ω}) → a < b → False by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h ω₁ ω₂ h1 h2 hlt
      · exact h ω₂ ω₁ h2 h1 hgt
    clear! ω₁ ω₂; intro ω₁ ω₂ h1 h2 hlt
    let f : ℝ → ℝ := fun ω ↦ ω * Real.tan (ω * t / 2) - lam
    have hsubJ : Set.Icc ω₁ ω₂ ⊆ J k :=
      fun ω hω ↦ ⟨h1.2.1.1.trans_le hω.1, hω.2.trans_lt h2.2.1.2⟩
    have hf_cont : ContinuousOn f (Set.Icc ω₁ ω₂) := fun ω hω ↦
      ((continuousAt_id.mul ((Real.continuousAt_tan.mpr (hcos_J k ω (hsubJ hω))).comp
        (f := fun x : ℝ ↦ x * t / 2) (by fun_prop))).sub continuousAt_const).continuousWithinAt
    have hf_deriv : ∀ ω ∈ Set.Ioo ω₁ ω₂,
        HasDerivAt f ((Real.sin (ω * t) + ω * t) / (2 * Real.cos (ω * t / 2) ^ 2)) ω :=
      fun ω hω ↦ by
        have hcc := hcos_J k ω (hsubJ ⟨hω.1.le, hω.2.le⟩)
        have hlin : HasDerivAt (fun x : ℝ ↦ x * t / 2) (t / 2) ω := by
          simpa using ((hasDerivAt_id ω).mul_const t).div_const 2
        have hmul := (hasDerivAt_id ω).mul (HasDerivAt.comp (h := fun x : ℝ ↦ x * t / 2) ω
          (Real.hasDerivAt_tan hcc) hlin)
        have hsub : HasDerivAt f (1 * Real.tan (ω * t / 2) +
            ω * ((1 / Real.cos (ω * t / 2) ^ 2) * (t / 2)) - 0) ω :=
          hmul.sub (hasDerivAt_const ω lam)
        convert hsub using 1
        have hs := sin_eq_two_mul_half (ω * t)
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcc]; rw [hs]; ring
    have hf_eq0 : ∀ ω ∈ Set.Icc ω₁ ω₂, ω ∈ S → f ω = 0 := fun ω hω hS ↦ by
      have hc := hcos_J k ω (hsubJ hω); dsimp only [f]
      rw [Real.tan_eq_sin_div_cos, mul_div_assoc', sub_eq_zero, div_eq_iff hc]
      linarith [show ω * Real.sin (ω * t / 2) - lam * Real.cos (ω * t / 2) = 0 from hS]
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_zero hlt hf_cont
      ((hf_eq0 ω₁ ⟨le_rfl, hlt.le⟩ h1.1).trans (hf_eq0 ω₂ ⟨hlt.le, le_rfl⟩ h2.1).symm) hf_deriv
    have hcc := hcos_J k c (hsubJ ⟨hc.1.le, hc.2.le⟩)
    have hnum0 : Real.sin (c * t) + c * t = 0 := by
      have := congrArg (· * (2 * Real.cos (c * t / 2) ^ 2)) hcd
      rwa [div_mul_cancel₀ _ (by positivity), zero_mul] at this
    rcases lt_or_gt_of_ne (hne0 c (hconv ω₁ c ω₂ h1.2.2 h2.2.2 hc.1 hc.2)) with hneg | hpos
    · have h1' := Real.abs_sin_lt_abs (by nlinarith : -(c * t) ≠ 0)
      rw [abs_of_pos (by nlinarith : 0 < -(c * t)), abs_lt, Real.sin_neg] at h1'; linarith [h1'.2]
    · have h1' := Real.abs_sin_lt_abs (mul_pos hpos ht_pos).ne'
      rw [abs_of_pos (mul_pos hpos ht_pos), abs_lt] at h1'; linarith [h1'.1]
  have hcover : S \ (Zc ∪ {0}) ⊆
      ⋃ k : ℤ, ((S ∩ (J k ∩ {ω | 0 < ω})) ∪ (S ∩ (J k ∩ {ω | ω < 0}))) := by
    intro ω ⟨hωS, hωZ⟩
    let u : ℝ := ω * t / 2; let k : ℤ := ⌊u / Real.pi + 1 / 2⌋
    have hlo : (2 * (k : ℝ) - 1) * Real.pi / 2 ≤ u := by
      have hk := mul_le_mul_of_nonneg_right
        (show (k : ℝ) - 1 / 2 ≤ u / Real.pi by linarith [Int.floor_le (u / Real.pi + 1 / 2)])
        Real.pi_pos.le
      rw [div_mul_cancel₀ _ Real.pi_ne_zero] at hk; linarith
    have hhi : u < (2 * (k : ℝ) + 1) * Real.pi / 2 := by
      have hk := mul_lt_mul_of_pos_right (show u / Real.pi < (k : ℝ) + 1 / 2 by
        linarith [Int.lt_floor_add_one (u / Real.pi + 1 / 2)]) Real.pi_pos
      rw [div_mul_cancel₀ _ Real.pi_ne_zero] at hk; linarith
    have hne_lo : (2 * (k : ℝ) - 1) * Real.pi / 2 ≠ u := fun heq ↦ hωZ (Or.inl <| by
      change Real.cos u = 0
      rw [← heq, show (2 * (k : ℝ) - 1) * Real.pi / 2 =
        (2 * ((k - 1 : ℤ) : ℝ) + 1) * Real.pi / 2 by push_cast; ring, Real.cos_eq_zero_iff]
      exact ⟨k - 1, rfl⟩)
    have hωJ : ω ∈ J k := ⟨by
      have hgt := lt_of_le_of_ne hlo hne_lo; dsimp only [u] at hgt
      rw [div_lt_iff₀ ht_pos]; linarith,
      by dsimp only [u] at hhi; rw [lt_div_iff₀ ht_pos]; linarith⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rcases lt_or_gt_of_ne (fun h ↦ hωZ (Or.inr h)) with hneg | hpos
    · exact Or.inr ⟨hωS, hωJ, hneg⟩
    · exact Or.inl ⟨hωS, hωJ, hpos⟩
  refine ((hZc_ct.union (Set.countable_singleton 0)).union
      (Set.countable_iUnion fun k ↦ ?_)).mono
    (fun ω hω ↦ if hm : ω ∈ Zc ∪ {0} then Or.inl hm else Or.inr (hcover ⟨hω, hm⟩))
  exact ((hsub_half k (fun ω ↦ 0 < ω) (fun _ h ↦ h.ne')
      fun _ _ _ ha _ hab _ ↦ ha.trans hab).countable).union
    ((hsub_half k (fun ω ↦ ω < 0) (fun _ h ↦ h.ne)
      fun _ _ _ _ hc _ hbc ↦ hbc.trans hc).countable)

private lemma countable_sin_branch_roots {t lam : ℝ} (ht_pos : 0 < t) :
    {ω : ℝ | ω * Real.cos (ω * t / 2) - lam * Real.sin (ω * t / 2) = 0}.Countable := by
  let S : Set ℝ := {ω : ℝ | ω * Real.cos (ω * t / 2) - lam * Real.sin (ω * t / 2) = 0}
  let Zs : Set ℝ := {ω : ℝ | Real.sin (ω * t / 2) = 0}
  have hZs_ct : Zs.Countable := by
    refine (Set.countable_range fun k : ℤ ↦ (2 * (k : ℝ) * Real.pi) / t).mono fun ω hω ↦ ?_
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hω
    exact ⟨k, by field_simp [ht_pos.ne']; linarith⟩
  let J : ℤ → Set ℝ := fun k ↦
    Set.Ioo ((2 * (k : ℝ) * Real.pi) / t) ((2 * ((k : ℝ) + 1) * Real.pi) / t)
  have hJ_subsingleton : ∀ k : ℤ, (S ∩ J k).Subsingleton := by
    intro k ω₁ h1 ω₂ h2
    by_contra hne
    suffices h : ∀ a b : ℝ, a ∈ S ∩ J k → b ∈ S ∩ J k → a < b → False by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h ω₁ ω₂ h1 h2 hlt
      · exact h ω₂ ω₁ h2 h1 hgt
    clear! ω₁ ω₂; intro ω₁ ω₂ h1 h2 hlt
    have hsin_ne : ∀ ω ∈ Set.Icc ω₁ ω₂, Real.sin (ω * t / 2) ≠ 0 := fun ω hω hs ↦ by
      have hωJ : ω ∈ J k := ⟨h1.2.1.trans_le hω.1, hω.2.trans_lt h2.2.2⟩
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
      have h1m : (k : ℝ) * Real.pi < (m : ℝ) * Real.pi := by
        rw [hm]; have := (div_lt_iff₀ ht_pos).mp hωJ.1; linarith
      have h2m : (m : ℝ) * Real.pi < ((k : ℝ) + 1) * Real.pi := by
        rw [hm]; have := (lt_div_iff₀ ht_pos).mp hωJ.2; linarith
      have : k < m := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < (m : ℝ))
      have : m < k + 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : (m : ℝ) < (k : ℝ) + 1)
      omega
    let f : ℝ → ℝ := fun ω ↦ ω * (Real.cos (ω * t / 2) / Real.sin (ω * t / 2)) - lam
    have hf_cont : ContinuousOn f (Set.Icc ω₁ ω₂) := fun ω hω ↦ by
      have hlin : Continuous (fun x : ℝ ↦ x * t / 2) := by fun_prop
      exact ((continuousAt_id.mul (((Real.continuous_cos.comp hlin).continuousAt).div
        ((Real.continuous_sin.comp hlin).continuousAt) (hsin_ne ω hω))).sub
        continuousAt_const).continuousWithinAt
    have hf_deriv : ∀ ω ∈ Set.Ioo ω₁ ω₂,
        HasDerivAt f ((Real.sin (ω * t) - ω * t) / (2 * Real.sin (ω * t / 2) ^ 2)) ω :=
      fun ω hω ↦ by
        have hss := hsin_ne ω ⟨hω.1.le, hω.2.le⟩
        have hlin : HasDerivAt (fun x : ℝ ↦ x * t / 2) (t / 2) ω := by
          simpa using ((hasDerivAt_id ω).mul_const t).div_const 2
        have hd1 : HasDerivAt (fun x ↦ Real.cos (x * t / 2))
            (-Real.sin (ω * t / 2) * (t / 2)) ω := hlin.cos
        have hd2 : HasDerivAt (fun x ↦ Real.sin (x * t / 2))
            (Real.cos (ω * t / 2) * (t / 2)) ω := hlin.sin
        have hmul := (hasDerivAt_id ω).mul (hd1.div hd2 hss)
        have hsub : HasDerivAt f (1 * (Real.cos (ω * t / 2) / Real.sin (ω * t / 2)) +
            ω * ((-Real.sin (ω * t / 2) * (t / 2) * Real.sin (ω * t / 2) -
              Real.cos (ω * t / 2) * (Real.cos (ω * t / 2) * (t / 2))) /
              Real.sin (ω * t / 2) ^ 2) - 0) ω := hmul.sub (hasDerivAt_const ω lam)
        convert hsub using 1
        have hsc := sin_eq_two_mul_half (ω * t)
        have hsq := Real.cos_sq_add_sin_sq (ω * t / 2)
        have hnum_eq : Real.sin (ω * t) - ω * t =
            2 * Real.cos (ω * t / 2) * Real.sin (ω * t / 2) -
              ω * t * (Real.cos (ω * t / 2) ^ 2 + Real.sin (ω * t / 2) ^ 2) := by
          rw [hsc, hsq]; ring
        rw [hnum_eq]; field_simp [hss]; ring
    have hf_eq0 : ∀ ω ∈ Set.Icc ω₁ ω₂, ω ∈ S → f ω = 0 := fun ω hω hS ↦ by
      have hs := hsin_ne ω hω; dsimp only [f]; rw [mul_div_assoc', sub_eq_zero, div_eq_iff hs]
      linarith [show ω * Real.cos (ω * t / 2) - lam * Real.sin (ω * t / 2) = 0 from hS]
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_zero hlt hf_cont
      ((hf_eq0 ω₁ ⟨le_rfl, hlt.le⟩ h1.1).trans (hf_eq0 ω₂ ⟨hlt.le, le_rfl⟩ h2.1).symm) hf_deriv
    have hss := hsin_ne c ⟨hc.1.le, hc.2.le⟩
    have hnum0 : Real.sin (c * t) - c * t = 0 := by
      have := congrArg (· * (2 * Real.sin (c * t / 2) ^ 2)) hcd
      rwa [div_mul_cancel₀ _ (by positivity), zero_mul] at this
    have hc_ne : c ≠ 0 := fun hc0 ↦ hss (by rw [hc0]; simp)
    rcases lt_or_gt_of_ne hc_ne with hneg | hpos
    · have hlt' := Real.sin_lt (by nlinarith : 0 < -(c * t))
      rw [Real.sin_neg] at hlt'; linarith
    · have hlt' := Real.sin_lt (mul_pos hpos ht_pos); linarith
  have hcover : S \ Zs ⊆ ⋃ k : ℤ, (S ∩ J k) := by
    intro ω ⟨hωS, hωZ⟩
    let u : ℝ := ω * t / 2; let k : ℤ := ⌊u / Real.pi⌋
    have hlo : (k : ℝ) * Real.pi ≤ u := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    have hhi : u < ((k : ℝ) + 1) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    have hne_lo : (k : ℝ) * Real.pi ≠ u := fun heq ↦ hωZ <| by
      change Real.sin u = 0; rw [← heq, Real.sin_eq_zero_iff]; exact ⟨k, rfl⟩
    refine Set.mem_iUnion.mpr ⟨k, hωS, ?_, ?_⟩
    · have hgt := lt_of_le_of_ne hlo hne_lo; dsimp only [u] at hgt
      rw [div_lt_iff₀ ht_pos]; linarith
    · dsimp only [u] at hhi; rw [lt_div_iff₀ ht_pos]; linarith
  exact (hZs_ct.union (Set.countable_iUnion fun k ↦ (hJ_subsingleton k).countable)).mono
    (fun ω hω ↦ if hm : ω ∈ Zs then Or.inl hm else Or.inr (hcover ⟨hω, hm⟩))

/-- **Theorem E.1 (Positivity of correlation terms)** for `t ≠ 0`: if `X` is a `C²` stationary
centered Gaussian process with `0 < r 0`, `|r t| < r 0` for `t ≠ 0`, and `r t → 0` as `t → +∞`,
then for every `t ≠ 0`, both denominators in `corrAlpha r t` and `corrBeta r t` are strictly
negative and `0 < corrAlpha r t` and `0 < corrBeta r t`. -/
theorem positivity_of_correlation_term {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ t ≠ 0, |r t| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : t ≠ 0) :
    ((deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0) < 0) ∧
      ((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0) < 0) ∧
      0 < corrAlpha r t ∧ 0 < corrBeta r t := by
  have habs_lt : |r t| < r 0 := hr_lt t ht
  have hr_sum_pos : 0 < r t + r 0 := by linarith [(abs_lt.mp habs_lt).1]
  have hr_diff_pos : 0 < r 0 - r t := by linarith [(abs_lt.mp habs_lt).2]
  obtain ⟨F, hF_fin, hr_rep, hω2_int, hdr_eq, hd2r_eq, hnull⟩ :=
    exists_spectralMeasure hX hr_smooth
  have hnull' : ∀ ω₀ : ℝ, F {ω₀} = 0 := hnull hr_tendsto
  have hF_univ : ∫ _ : ℝ, (1 : ℝ) ∂F = r 0 := by simpa using (hr_rep 0).symm
  have hpos_case : ∀ {s : ℝ}, 0 < s →
      ((deriv r s) ^ 2 + (-deriv^[2] r s - (-deriv^[2] r 0)) * (r s + r 0) < 0) ∧
        ((deriv r s) ^ 2 + (-deriv^[2] r s + (-deriv^[2] r 0)) * (r s - r 0) < 0) := by
    intro s hs_pos
    have habs_s : |r s| < r 0 := hr_lt s hs_pos.ne'
    have hs_sum : 0 < r s + r 0 := by linarith [(abs_lt.mp habs_s).1]
    have hs_diff : 0 < r 0 - r s := by linarith [(abs_lt.mp habs_s).2]
    have hω2cos_s : Integrable (fun ω ↦ ω ^ 2 * Real.cos (ω * s)) F :=
      hω2_int.mono' (by fun_prop) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ω)]
        exact mul_le_of_le_one_right (sq_nonneg ω) (Real.abs_cos_le_one _))
    have hcos_s : Integrable (fun ω ↦ Real.cos (ω * s)) F :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop)
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hωsin_s : Integrable (fun ω ↦ ω * Real.sin (ω * s)) F := by
      have hω_le : ∀ ω : ℝ, |ω| ≤ 1 + ω ^ 2 := fun ω ↦ by nlinarith [sq_nonneg (|ω| - 1), sq_abs ω]
      exact ((integrable_const (1 : ℝ)).add hω2_int).mono' (by fun_prop)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg ω) (Real.abs_sin_le_one _)).trans (hω_le ω))
    have hA_int : Integrable (fun ω ↦ ω ^ 2 * (1 - Real.cos (ω * s))) F :=
      (hω2_int.sub hω2cos_s).congr (Eventually.of_forall fun ω ↦ by simp [mul_sub])
    have hB_int : Integrable (fun ω ↦ 1 + Real.cos (ω * s)) F := (integrable_const 1).add hcos_s
    have hC_int : Integrable (fun ω ↦ ω ^ 2 * (1 + Real.cos (ω * s))) F :=
      (hω2_int.add hω2cos_s).congr (Eventually.of_forall fun ω ↦ by simp [mul_add])
    have hD_int : Integrable (fun ω ↦ 1 - Real.cos (ω * s)) F := (integrable_const 1).sub hcos_s
    have hA_val : ∫ ω, ω ^ 2 * (1 - Real.cos (ω * s)) ∂F = -deriv^[2] r 0 - (-deriv^[2] r s) := by
      simp_rw [mul_sub, mul_one]; rw [integral_sub hω2_int hω2cos_s, hd2r_eq 0, hd2r_eq s]; simp
    have hB_val : ∫ ω, 1 + Real.cos (ω * s) ∂F = r 0 + r s := by
      rw [integral_add (integrable_const 1) hcos_s, hr_rep 0, hr_rep s]; simp
    have hC_val : ∫ ω, ω ^ 2 * (1 + Real.cos (ω * s)) ∂F = -deriv^[2] r 0 + (-deriv^[2] r s) := by
      simp_rw [mul_add, mul_one]; rw [integral_add hω2_int hω2cos_s, hd2r_eq 0, hd2r_eq s]; simp
    have hD_val : ∫ ω, 1 - Real.cos (ω * s) ∂F = r 0 - r s := by
      rw [integral_sub (integrable_const 1) hcos_s, hr_rep 0, hr_rep s]; simp
    have hsin_eq : ∫ ω, ω * Real.sin (ω * s) ∂F = -deriv r s := by linarith [hdr_eq s]
    let lam1 : ℝ := -(deriv r s) / (r s + r 0)
    let g1 : ℝ → ℝ := fun ω ↦ ω * Real.sin (ω * s / 2) - lam1 * Real.cos (ω * s / 2)
    have hg1_sq : ∀ ω, g1 ω ^ 2 = (1 / 2) * (ω ^ 2 * (1 - Real.cos (ω * s))) -
        lam1 * (ω * Real.sin (ω * s)) + (lam1 ^ 2 / 2) * (1 + Real.cos (ω * s)) := fun ω ↦ by
      dsimp only [g1]
      rw [one_sub_cos_eq (ω * s), one_add_cos_eq (ω * s), sin_eq_two_mul_half (ω * s)]; ring
    have hg1_int : Integrable (fun ω ↦ g1 ω ^ 2) F := by
      simp_rw [hg1_sq]
      exact ((hA_int.const_mul (1 / 2)).sub (hωsin_s.const_mul lam1)).add
        (hB_int.const_mul (lam1 ^ 2 / 2))
    have hg1_val : ∫ ω, g1 ω ^ 2 ∂F =
        (((-deriv^[2] r 0 - (-deriv^[2] r s)) * (r s + r 0)) - (deriv r s) ^ 2) /
          (2 * (r s + r 0)) := by
      simp_rw [hg1_sq]
      have h12 : Integrable (fun ω ↦ 1 / 2 * (ω ^ 2 * (1 - Real.cos (ω * s))) -
          lam1 * (ω * Real.sin (ω * s))) F :=
        (hA_int.const_mul (1 / 2)).sub (hωsin_s.const_mul lam1)
      have h3 : Integrable (fun ω ↦ lam1 ^ 2 / 2 * (1 + Real.cos (ω * s))) F :=
        hB_int.const_mul (lam1 ^ 2 / 2)
      rw [integral_add h12 h3, integral_sub (hA_int.const_mul _) (hωsin_s.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hA_val, hB_val, hsin_eq]
      dsimp only [lam1]; field_simp [hs_sum.ne']; ring
    have hg1_pos : 0 < ∫ ω, g1 ω ^ 2 ∂F := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
      fun h0 ↦ exists_zero_of_integral_sq_eq_zero hg1_int h0.symm hnull'
        (countable_cos_branch_roots hs_pos) hr_pos hF_univ
    have hden1 : (deriv r s) ^ 2 + (-deriv^[2] r s - (-deriv^[2] r 0)) * (r s + r 0) < 0 := by
      rw [hg1_val, div_pos_iff_of_pos_right (by positivity)] at hg1_pos; linarith
    let lam2 : ℝ := -(deriv r s) / (r 0 - r s)
    let g2 : ℝ → ℝ := fun ω ↦ ω * Real.cos (ω * s / 2) - lam2 * Real.sin (ω * s / 2)
    have hg2_sq : ∀ ω, g2 ω ^ 2 = (1 / 2) * (ω ^ 2 * (1 + Real.cos (ω * s))) -
        lam2 * (ω * Real.sin (ω * s)) + (lam2 ^ 2 / 2) * (1 - Real.cos (ω * s)) := fun ω ↦ by
      dsimp only [g2]
      rw [one_sub_cos_eq (ω * s), one_add_cos_eq (ω * s), sin_eq_two_mul_half (ω * s)]; ring
    have hg2_int : Integrable (fun ω ↦ g2 ω ^ 2) F := by
      simp_rw [hg2_sq]
      exact ((hC_int.const_mul (1 / 2)).sub (hωsin_s.const_mul lam2)).add
        (hD_int.const_mul (lam2 ^ 2 / 2))
    have hg2_val : ∫ ω, g2 ω ^ 2 ∂F =
        (((-deriv^[2] r 0 + (-deriv^[2] r s)) * (r 0 - r s)) - (deriv r s) ^ 2) /
          (2 * (r 0 - r s)) := by
      simp_rw [hg2_sq]
      have h12 : Integrable (fun ω ↦ 1 / 2 * (ω ^ 2 * (1 + Real.cos (ω * s))) -
          lam2 * (ω * Real.sin (ω * s))) F :=
        (hC_int.const_mul (1 / 2)).sub (hωsin_s.const_mul lam2)
      have h3 : Integrable (fun ω ↦ lam2 ^ 2 / 2 * (1 - Real.cos (ω * s))) F :=
        hD_int.const_mul (lam2 ^ 2 / 2)
      rw [integral_add h12 h3, integral_sub (hC_int.const_mul _) (hωsin_s.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hC_val, hD_val, hsin_eq]
      dsimp only [lam2]; field_simp [hs_diff.ne']; ring
    have hg2_pos : 0 < ∫ ω, g2 ω ^ 2 ∂F := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
      fun h0 ↦ exists_zero_of_integral_sq_eq_zero hg2_int h0.symm hnull'
        (countable_sin_branch_roots hs_pos) hr_pos hF_univ
    have hden2 : (deriv r s) ^ 2 + (-deriv^[2] r s + (-deriv^[2] r 0)) * (r s - r 0) < 0 := by
      rw [hg2_val, div_pos_iff_of_pos_right (by positivity)] at hg2_pos; linarith
    exact ⟨hden1, hden2⟩
  have hdens : ((deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0) < 0) ∧
      ((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0) < 0) := by
    rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
    · obtain ⟨h1, h2⟩ := hpos_case (neg_pos.mpr ht_neg)
      rw [r_even hX t, deriv_r_odd hX t, deriv2_r_even hX t, neg_sq] at h1 h2
      exact ⟨h1, h2⟩
    · exact hpos_case ht_pos
  refine ⟨hdens.1, hdens.2, ?_, ?_⟩
  · rw [corrAlpha_def]
    exact div_pos_of_neg_of_neg (neg_neg_iff_pos.mpr hr_sum_pos) (by linarith [hdens.1])
  · rw [corrBeta_def]
    exact div_pos_of_neg_of_neg (neg_neg_iff_pos.mpr hr_diff_pos) (by linarith [hdens.2])

/-- Positive-lag specialization (`0 < t`) of `positivity_of_correlation_term`. -/
theorem positivity_of_correlation_term_of_pos {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ t ≠ 0, |r t| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    ((deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0) < 0) ∧
      ((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0) < 0) ∧
      0 < corrAlpha r t ∧ 0 < corrBeta r t :=
  positivity_of_correlation_term hX hr_smooth hr_pos hr_lt hr_tendsto ht.ne'

/-- **At `t = 0` discrepancy witness**: for any function `r : ℝ → ℝ` with `deriv r 0 = 0`, at
`t = 0` both denominators in `corrAlpha r 0` and `corrBeta r 0` vanish, `r 0 - r 0 = 0`, and under
Lean's totalized division both `corrAlpha r 0` and `corrBeta r 0` equal `0` (not `> 0`). -/
theorem corrAlpha_and_corrBeta_at_zero {r : ℝ → ℝ} (hdr0 : deriv r 0 = 0) :
    2 * ((deriv r 0) ^ 2 + (-deriv^[2] r 0 - (-deriv^[2] r 0)) * (r 0 + r 0)) = 0 ∧
      2 * ((deriv r 0) ^ 2 + (-deriv^[2] r 0 + (-deriv^[2] r 0)) * (r 0 - r 0)) = 0 ∧
      r 0 - r 0 = 0 ∧ corrAlpha r 0 = 0 ∧ corrBeta r 0 = 0 := by
  simp [corrAlpha_def, corrBeta_def, hdr0]

/-! ### 3. Orthogonal Diagonalization of `covMatQ` and Gaussian Density `f_Q` -/

/-- The `4 × 4` orthogonal block-diagonalizing matrix `U` mapping `[x₁, x₂, y₁, y₂]` to
`[(x₁ + x₂)/√2, (y₂ - y₁)/√2, (x₁ - x₂)/√2, (y₁ + y₂)/√2]`. -/
def orthoBlockMat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.of fun a b ↦
    let invs := (√2)⁻¹
    match a, b with
    | .inl 0, .inl 0 => invs | .inl 0, .inl 1 => invs
    | .inl 1, .inr 0 => -invs | .inl 1, .inr 1 => invs
    | .inr 0, .inl 0 => invs | .inr 0, .inl 1 => -invs
    | .inr 1, .inr 0 => invs | .inr 1, .inr 1 => invs
    | _, _ => 0

theorem orthoBlockMat_def :
    orthoBlockMat = Matrix.of fun a b ↦
      let invs := (√2)⁻¹
      match a, b with
      | .inl 0, .inl 0 => invs | .inl 0, .inl 1 => invs
      | .inl 1, .inr 0 => -invs | .inl 1, .inr 1 => invs
      | .inr 0, .inl 0 => invs | .inr 0, .inl 1 => -invs
      | .inr 1, .inr 0 => invs | .inr 1, .inr 1 => invs
      | _, _ => 0 := by rfl

private lemma orthoBlockMat_mul_transpose : orthoBlockMat * orthoBlockMatᵀ = 1 := by
  have hs2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext a b; rw [Matrix.mul_apply]
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [orthoBlockMat_def, Fin.sum_univ_two, hs2] <;> ring

private lemma orthoBlockMat_transpose_mul : orthoBlockMatᵀ * orthoBlockMat = 1 := by
  have hs2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext a b; rw [Matrix.mul_apply]
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [orthoBlockMat_def, Fin.sum_univ_two, hs2] <;> ring

/-- Orthogonality of `orthoBlockMat`: `U * Uᵀ = 1` and `Uᵀ * U = 1`, hence `det U ^ 2 = 1`. -/
theorem orthoBlockMat_orthogonal :
    orthoBlockMat * orthoBlockMatᵀ = 1 ∧ orthoBlockMatᵀ * orthoBlockMat = 1 ∧
      orthoBlockMat.det ^ 2 = 1 := by
  refine ⟨orthoBlockMat_mul_transpose, orthoBlockMat_transpose_mul, ?_⟩
  have h := congrArg Matrix.det orthoBlockMat_mul_transpose
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h

/-- `orthoBlockMat` is a unit (`IsUnit orthoBlockMat`). -/
theorem isUnit_orthoBlockMat : IsUnit orthoBlockMat :=
  (orthoBlockMat.isUnit_iff_isUnit_det).mpr (Ne.isUnit fun h0 ↦ by
    have hsq := orthoBlockMat_orthogonal.2.2; rw [h0, zero_pow two_ne_zero] at hsq
    norm_num at hsq)

/-- Symmetric `2 × 2` block `B₊(t)` from orthogonal diagonalization of `covMatQ r t`. -/
def covMatQPlusBlock (r : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => r 0 + r t | 0, 1 => deriv r t
    | 1, 0 => deriv r t | 1, 1 => -deriv^[2] r 0 - (-deriv^[2] r t)

theorem covMatQPlusBlock_def (r : ℝ → ℝ) (t : ℝ) :
    covMatQPlusBlock r t = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => r 0 + r t | 0, 1 => deriv r t
      | 1, 0 => deriv r t | 1, 1 => -deriv^[2] r 0 - (-deriv^[2] r t) := by rfl

@[simp, grind =]
theorem covMatQPlusBlock_zero_zero (r : ℝ → ℝ) (t : ℝ) :
    covMatQPlusBlock r t 0 0 = r 0 + r t := by rfl

@[simp, grind =]
theorem covMatQPlusBlock_zero_one (r : ℝ → ℝ) (t : ℝ) :
    covMatQPlusBlock r t 0 1 = deriv r t := by rfl

@[simp, grind =]
theorem covMatQPlusBlock_one_zero (r : ℝ → ℝ) (t : ℝ) :
    covMatQPlusBlock r t 1 0 = deriv r t := by rfl

@[simp, grind =]
theorem covMatQPlusBlock_one_one (r : ℝ → ℝ) (t : ℝ) :
    covMatQPlusBlock r t 1 1 = -deriv^[2] r 0 - (-deriv^[2] r t) := by rfl

/-- Symmetric `2 × 2` block `B₋(t)` from orthogonal diagonalization of `covMatQ r t`. -/
def covMatQMinusBlock (r : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => r 0 - r t | 0, 1 => deriv r t
    | 1, 0 => deriv r t | 1, 1 => -deriv^[2] r 0 + (-deriv^[2] r t)

theorem covMatQMinusBlock_def (r : ℝ → ℝ) (t : ℝ) :
    covMatQMinusBlock r t = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => r 0 - r t | 0, 1 => deriv r t
      | 1, 0 => deriv r t | 1, 1 => -deriv^[2] r 0 + (-deriv^[2] r t) := by rfl

@[simp, grind =]
theorem covMatQMinusBlock_zero_zero (r : ℝ → ℝ) (t : ℝ) :
    covMatQMinusBlock r t 0 0 = r 0 - r t := by rfl

@[simp, grind =]
theorem covMatQMinusBlock_zero_one (r : ℝ → ℝ) (t : ℝ) :
    covMatQMinusBlock r t 0 1 = deriv r t := by rfl

@[simp, grind =]
theorem covMatQMinusBlock_one_zero (r : ℝ → ℝ) (t : ℝ) :
    covMatQMinusBlock r t 1 0 = deriv r t := by rfl

@[simp, grind =]
theorem covMatQMinusBlock_one_one (r : ℝ → ℝ) (t : ℝ) :
    covMatQMinusBlock r t 1 1 = -deriv^[2] r 0 + (-deriv^[2] r t) := by rfl

/-- Orthogonal block-diagonalization `U * Σ_Q(t) * Uᵀ = fromBlocks B₊(t) 0 0 B₋(t)`. -/
theorem orthoBlockMat_mul_covMatQ_mul_transpose {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} {r : ℝ → ℝ}
    (hX : IsStationaryCenteredGaussianProcess X P r) (t : ℝ) :
    orthoBlockMat * covMatQ r t * orthoBlockMatᵀ =
      Matrix.fromBlocks (covMatQPlusBlock r t) 0 0 (covMatQMinusBlock r t) := by
  have hr0 : deriv r 0 = 0 := deriv_r_zero hX; have hre : r (-t) = r t := r_even hX t
  have hdro : deriv r (-t) = -deriv r t := deriv_r_odd hX t
  have hd2re : deriv^[2] r (-t) = deriv^[2] r t := deriv2_r_even hX t
  have hs2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h1 : covMatQ r t = Matrix.fromBlocks !![r 0, r t; r t, r 0] !![0, deriv r t; -deriv r t, 0]
      !![0, -deriv r t; deriv r t, 0]
      !![-deriv^[2] r 0, -deriv^[2] r t; -deriv^[2] r t, -deriv^[2] r 0] := by
    ext a b; rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [covMatQ_def, kacCovQuad_def, kacCovBlock11_def, kacCovBlock12_def, kacCovBlock22_def,
        hr0, hre, hdro, hd2re]
  have hU_eq : orthoBlockMat =
      Matrix.fromBlocks !![(√2)⁻¹, (√2)⁻¹; 0, 0] !![0, 0; -(√2)⁻¹, (√2)⁻¹]
        !![(√2)⁻¹, -(√2)⁻¹; 0, 0] !![0, 0; (√2)⁻¹, (√2)⁻¹] := by
    ext a b; rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [orthoBlockMat_def]
  have hUt_eq : orthoBlockMatᵀ =
      Matrix.fromBlocks !![(√2)⁻¹, 0; (√2)⁻¹, 0] !![(√2)⁻¹, 0; -(√2)⁻¹, 0]
        !![0, -(√2)⁻¹; 0, (√2)⁻¹] !![0, (√2)⁻¹; 0, (√2)⁻¹] := by
    rw [hU_eq, Matrix.fromBlocks_transpose]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  rw [hU_eq, h1]
  rw [show (Matrix.fromBlocks !![(√2)⁻¹, (√2)⁻¹; 0, 0] !![0, 0; -(√2)⁻¹, (√2)⁻¹]
        !![(√2)⁻¹, -(√2)⁻¹; 0, 0] !![0, 0; (√2)⁻¹, (√2)⁻¹])ᵀ =
      Matrix.fromBlocks !![(√2)⁻¹, 0; (√2)⁻¹, 0] !![(√2)⁻¹, 0; -(√2)⁻¹, 0]
        !![0, -(√2)⁻¹; 0, (√2)⁻¹] !![0, (√2)⁻¹; 0, (√2)⁻¹] from by
    rw [← hU_eq]; exact hUt_eq]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  have hsq2 : (√2)⁻¹ ^ 2 = 1 / 2 := by rw [sq, hs2]
  congr 1
  all_goals
    ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> ring_nf <;> simp only [hsq2] <;> ring

/-- Exact determinant formula `|Σ_Q(t)| = (p² + (q - q₀)(r + r₀))(p² + (q + q₀)(r - r₀))`. -/
theorem det_covMatQ {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r) (t : ℝ) :
    (covMatQ r t).det =
      ((deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0)) *
        ((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0)) := by
  have hblock := congrArg Matrix.det (orthoBlockMat_mul_covMatQ_mul_transpose hX t)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    mul_comm (orthoBlockMat.det * (covMatQ r t).det), ← mul_assoc, ← sq,
    orthoBlockMat_orthogonal.2.2, one_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_fin_two] at hblock
  rw [hblock]; simp; ring

/-- Determinant factorized in terms of `corrAlpha`, `corrBeta`, and `r 0 ^ 2 - r t ^ 2`. -/
theorem det_covMatQ_eq_div_alpha_beta {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : t ≠ 0) :
    (covMatQ r t).det = (r 0 ^ 2 - r t ^ 2) / (4 * corrAlpha r t * corrBeta r t) := by
  obtain ⟨hden1, hden2, _, _⟩ :=
    positivity_of_correlation_term hX hr_smooth hr_pos hr_lt hr_tendsto ht
  have habs := hr_lt t ht
  rw [det_covMatQ hX t, corrAlpha_def, corrBeta_def]
  field_simp [hden1.ne, hden2.ne, (by linarith [(abs_lt.mp habs).1] : r t + r 0 ≠ 0),
    (by linarith [(abs_lt.mp habs).2] : r 0 - r t ≠ 0)]
  ring

/-- Strict positivity `(covMatQ r t).PosDef` of the `4 × 4` two-time 1-jet covariance matrix
`Σ_Q(t)` for every `t ≠ 0`. -/
theorem posDef_covMatQ {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ} {P : Measure Ω}
    {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : t ≠ 0) :
    (covMatQ r t).PosDef := by
  obtain ⟨hden1, hden2, _, _⟩ :=
    positivity_of_correlation_term hX hr_smooth hr_pos hr_lt hr_tendsto ht
  have habs_lt : |r t| < r 0 := hr_lt t ht
  have hr_sum_pos : 0 < r t + r 0 := by linarith [(abs_lt.mp habs_lt).1]
  have hr_diff_pos : 0 < r 0 - r t := by linarith [(abs_lt.mp habs_lt).2]
  have htwo_pd : ∀ (a b c : ℝ), 0 < a → b ^ 2 - a * c < 0 → !![a, b; b, c].PosDef := by
    intro a b c ha hdet; rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv ↦ ?_⟩
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h0; push Not at h0; exact hv (funext fun i ↦ by fin_cases i <;> tauto)
    rw [show star v ⬝ᵥ (!![a, b; b, c] *ᵥ v) =
        a * (v 0 + (b / a) * v 1) ^ 2 + ((a * c - b ^ 2) / a) * v 1 ^ 2 from by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; field_simp [ha.ne']; ring]
    have hc2_pos : 0 < (a * c - b ^ 2) / a := div_pos (by linarith) ha
    rcases hv_ne with hv0 | hv1
    · by_cases h1 : v 1 = 0
      · simp [h1, ha, sq_pos_of_ne_zero hv0]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
          (mul_pos hc2_pos (sq_pos_of_ne_zero h1))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
        (mul_pos hc2_pos (sq_pos_of_ne_zero hv1))
  have hBplus_pd : (covMatQPlusBlock r t).PosDef := by
    have hpd := htwo_pd (r 0 + r t) (deriv r t) (-deriv^[2] r 0 - (-deriv^[2] r t))
      (by linarith) (by linarith)
    rwa [show !![r 0 + r t, deriv r t; deriv r t, -deriv^[2] r 0 - (-deriv^[2] r t)] =
        covMatQPlusBlock r t from by
      ext i j; fin_cases i <;> fin_cases j <;> simp] at hpd
  have hBminus_pd : (covMatQMinusBlock r t).PosDef := by
    have hpd := htwo_pd (r 0 - r t) (deriv r t) (-deriv^[2] r 0 + (-deriv^[2] r t))
      hr_diff_pos (by linarith)
    rwa [show !![r 0 - r t, deriv r t; deriv r t, -deriv^[2] r 0 + (-deriv^[2] r t)] =
        covMatQMinusBlock r t from by
      ext i j; fin_cases i <;> fin_cases j <;> simp] at hpd
  have hdiag_pd :
      (Matrix.fromBlocks (covMatQPlusBlock r t) 0 0 (covMatQMinusBlock r t)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext a b; rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
        simp
    · let v₁ : Fin 2 → ℝ := fun i ↦ v (.inl i); let v₂ : Fin 2 → ℝ := fun i ↦ v (.inr i)
      rw [show star v ⬝ᵥ
          ((Matrix.fromBlocks (covMatQPlusBlock r t) 0 0 (covMatQMinusBlock r t)) *ᵥ v) =
          star v₁ ⬝ᵥ ((covMatQPlusBlock r t) *ᵥ v₁) +
            star v₂ ⬝ᵥ ((covMatQMinusBlock r t) *ᵥ v₂) from by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, v₁, v₂]]
      have hne : v₁ ≠ 0 ∨ v₂ ≠ 0 := by
        by_contra h0; push Not at h0; apply hv; ext a
        rcases a with i | i
        · exact congrFun h0.1 i
        · exact congrFun h0.2 i
      rcases hne with h1 | h2
      · exact add_pos_of_pos_of_nonneg (hBplus_pd.dotProduct_mulVec_pos h1)
          (hBminus_pd.posSemidef.dotProduct_mulVec_nonneg v₂)
      · exact add_pos_of_nonneg_of_pos (hBplus_pd.posSemidef.dotProduct_mulVec_nonneg v₁)
          (hBminus_pd.dotProduct_mulVec_pos h2)
  rw [show covMatQ r t = orthoBlockMatᵀ *
      Matrix.fromBlocks (covMatQPlusBlock r t) 0 0 (covMatQMinusBlock r t) * orthoBlockMat from by
    rw [← orthoBlockMat_mul_covMatQ_mul_transpose hX t]
    simp only [← Matrix.mul_assoc, orthoBlockMat_orthogonal.2.1, Matrix.one_mul]
    rw [Matrix.mul_assoc, orthoBlockMat_orthogonal.2.1, Matrix.mul_one]]
  refine hdiag_pd.conjTranspose_mul_mul_same fun v w hvw ↦ ?_
  have h1 : orthoBlockMatᵀ *ᵥ (orthoBlockMat *ᵥ v) = orthoBlockMatᵀ *ᵥ (orthoBlockMat *ᵥ w) :=
    congrArg (orthoBlockMatᵀ *ᵥ ·) hvw
  have h2 : (orthoBlockMatᵀ * orthoBlockMat) *ᵥ v = (orthoBlockMatᵀ * orthoBlockMat) *ᵥ w := by
    simpa [Matrix.mulVec_mulVec] using h1
  simpa [orthoBlockMat_orthogonal.2.1] using h2

/-- **Completing-the-square quadratic-form identity** for `[u, u, y₁, y₂]` in the rotated
coordinates `z₁ = (y₂ - y₁) / √2`, `z₂ = (y₂ + y₁) / √2`. -/
theorem covMatQ_quadForm_complete_square {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ s ≠ 0, |r s| < r 0)
    (hr_tendsto : Tendsto r atTop (𝓝 0)) {t : ℝ} (ht : t ≠ 0) (u y₁ y₂ : ℝ) :
    -(1 / 2 : ℝ) * (Sum.elim ![u, u] ![y₁, y₂] ⬝ᵥ
        ((covMatQ r t)⁻¹ *ᵥ Sum.elim ![u, u] ![y₁, y₂])) =
      -corrDelta r t * u ^ 2 - corrAlpha r t * ((y₂ - y₁) / √2 - corrGamma r u t) ^ 2 -
        corrBeta r t * ((y₂ + y₁) / √2) ^ 2 := by
  let z₁ : ℝ := (y₂ - y₁) / √2; let z₂ : ℝ := (y₂ + y₁) / √2
  let q : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![u, u] ![y₁, y₂]
  change -(1 / 2 : ℝ) * (q ⬝ᵥ ((covMatQ r t)⁻¹ *ᵥ q)) =
    -corrDelta r t * u ^ 2 - corrAlpha r t * (z₁ - corrGamma r u t) ^ 2 - corrBeta r t * z₂ ^ 2
  obtain ⟨hden1, hden2, _, _⟩ :=
    positivity_of_correlation_term hX hr_smooth hr_pos hr_lt hr_tendsto ht
  have hr_sum_pos : 0 < r t + r 0 := by linarith [(abs_lt.mp (hr_lt t ht)).1]
  let qtilde : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![√2 * u, z₁] ![0, z₂]
  have hUq : orthoBlockMat *ᵥ q = qtilde := by
    have hs2 : 2 * (√2)⁻¹ = √2 := by
      have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc 2 * (√2)⁻¹ = (√2 * √2) * (√2)⁻¹ := by rw [hsq]
        _ = √2 * (√2 * (√2)⁻¹) := mul_assoc _ _ _
        _ = √2 := by rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), mul_one]
    ext a; rw [Matrix.mulVec]
    rcases a with i | i <;> fin_cases i <;>
      simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, orthoBlockMat_def,
        q, qtilde, z₁, z₂]
    · linear_combination u * hs2
    · ring
    · ring
  have hB1_det : (covMatQPlusBlock r t).det =
      -((deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0)) := by
    rw [Matrix.det_fin_two]; simp; ring
  have hB2_det : (covMatQMinusBlock r t).det =
      -((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0)) := by
    rw [Matrix.det_fin_two]; simp; ring
  have hD_inv : (orthoBlockMat * covMatQ r t * orthoBlockMatᵀ)⁻¹ =
      Matrix.fromBlocks (covMatQPlusBlock r t)⁻¹ 0 0 (covMatQMinusBlock r t)⁻¹ := by
    rw [orthoBlockMat_mul_covMatQ_mul_transpose hX t]
    refine Matrix.inv_eq_right_inv ?_
    simp [Matrix.fromBlocks_multiply,
      Matrix.mul_nonsing_inv _ (by rw [hB1_det]; exact (neg_ne_zero.mpr hden1.ne).isUnit),
      Matrix.mul_nonsing_inv _ (by rw [hB2_det]; exact (neg_ne_zero.mpr hden2.ne).isUnit),
      Matrix.fromBlocks_one]
  have hQinv : (covMatQ r t)⁻¹ = orthoBlockMatᵀ *
      Matrix.fromBlocks (covMatQPlusBlock r t)⁻¹ 0 0 (covMatQMinusBlock r t)⁻¹ * orthoBlockMat := by
    have hmul : (orthoBlockMat * covMatQ r t * orthoBlockMatᵀ)⁻¹ =
        (orthoBlockMatᵀ)⁻¹ * (covMatQ r t)⁻¹ * orthoBlockMat⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    rw [hD_inv, Matrix.inv_eq_right_inv orthoBlockMat_orthogonal.1,
      Matrix.inv_eq_right_inv orthoBlockMat_orthogonal.2.1] at hmul
    calc (covMatQ r t)⁻¹
        = (orthoBlockMatᵀ * orthoBlockMat) * (covMatQ r t)⁻¹ *
            (orthoBlockMatᵀ * orthoBlockMat) := by
          rw [orthoBlockMat_orthogonal.2.1, Matrix.one_mul, Matrix.mul_one]
      _ = orthoBlockMatᵀ * (orthoBlockMat * (covMatQ r t)⁻¹ * orthoBlockMatᵀ) *
            orthoBlockMat := by
          simp only [Matrix.mul_assoc]
      _ = orthoBlockMatᵀ *
            Matrix.fromBlocks (covMatQPlusBlock r t)⁻¹ 0 0 (covMatQMinusBlock r t)⁻¹ *
            orthoBlockMat := by rw [← hmul]
  have hquad : q ⬝ᵥ ((covMatQ r t)⁻¹ *ᵥ q) =
      ![√2 * u, z₁] ⬝ᵥ ((covMatQPlusBlock r t)⁻¹ *ᵥ ![√2 * u, z₁]) +
        ![0, z₂] ⬝ᵥ ((covMatQMinusBlock r t)⁻¹ *ᵥ ![0, z₂]) := by
    have hmulv :
        Matrix.fromBlocks (covMatQPlusBlock r t)⁻¹ 0 0 (covMatQMinusBlock r t)⁻¹ *ᵥ qtilde =
          Sum.elim ((covMatQPlusBlock r t)⁻¹ *ᵥ ![√2 * u, z₁])
            ((covMatQMinusBlock r t)⁻¹ *ᵥ ![0, z₂]) := by
      ext a; rcases a with i | i <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, qtilde]
    rw [hQinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec (M := orthoBlockMatᵀ),
      ← Matrix.mulVec_mulVec (M := Matrix.fromBlocks _ 0 0 _) (N := orthoBlockMat), hUq, hmulv,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hUq]
    simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, qtilde]
  have hB1_inv : (covMatQPlusBlock r t)⁻¹ = (covMatQPlusBlock r t).det⁻¹ •
      !![-deriv^[2] r 0 - (-deriv^[2] r t), -deriv r t; -deriv r t, r 0 + r t] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]; simp
  have hB2_inv : (covMatQMinusBlock r t)⁻¹ = (covMatQMinusBlock r t).det⁻¹ •
      !![-deriv^[2] r 0 + (-deriv^[2] r t), -deriv r t; -deriv r t, r 0 - r t] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]; simp
  rw [hquad, hB1_inv, hB2_inv, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, hB1_det, hB2_det]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, corrDelta_def, corrAlpha_def, corrBeta_def,
    corrGamma_def]
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set d₁ : ℝ := (deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0)
  set d₂ : ℝ := (deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0)
  dsimp only [z₁, z₂]
  field_simp [hden1.ne, hden2.ne, hr_sum_pos.ne', Real.sqrt_ne_zero'.mpr two_pos]
  simp only [hs2]; dsimp only [d₁, d₂]; ring

/-- Lag sign-reversal symmetry `f_Q(u, u, y₁, y₂; -t) = f_Q(u, u, y₂, y₁; t)` for the Gaussian
quadratic form of `covMatQ`. -/
theorem covMatQ_quadForm_neg_lag {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (t u y₁ y₂ : ℝ) :
    let q₁ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![u, u] ![y₁, y₂]
    let q₂ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![u, u] ![y₂, y₁]
    (covMatQ r (-t)).det = (covMatQ r t).det ∧
      q₁ ⬝ᵥ ((covMatQ r (-t))⁻¹ *ᵥ q₁) = q₂ ⬝ᵥ ((covMatQ r t)⁻¹ *ᵥ q₂) := by
  intro q₁ q₂
  let Pswap : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.of fun a b ↦ match a, b with
    | .inl 0, .inl 1 => 1 | .inl 1, .inl 0 => 1
    | .inr 0, .inr 1 => 1 | .inr 1, .inr 0 => 1 | _, _ => 0
  have hP_sq : Pswap * Pswap = 1 := by
    ext a b; rw [Matrix.mul_apply]; simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> simp [Pswap]
  have hP_symm : Pswapᵀ = Pswap := by
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> simp [Pswap]
  have hP_det : Pswap.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hP_sq; rwa [Matrix.det_mul, Matrix.det_one, ← sq] at h
  have hneg : covMatQ r (-t) = Pswap * covMatQ r t * Pswap := by
    have hr0 := deriv_r_zero hX; have hre := r_even hX t
    have hdro := deriv_r_odd hX t; have hd2re := deriv2_r_even hX t
    ext a b; rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Pswap, covMatQ_def, kacCovQuad_def, kacCovBlock11_def, kacCovBlock12_def,
        kacCovBlock22_def, hr0, hre, hdro, hd2re]
  have hdet_eq : (covMatQ r (-t)).det = (covMatQ r t).det := by
    rw [hneg, Matrix.det_mul, Matrix.det_mul, mul_assoc Pswap.det,
      mul_comm (covMatQ r t).det, ← mul_assoc, ← sq, hP_det, one_mul]
  refine ⟨hdet_eq, ?_⟩
  have hP_q1 : Pswap *ᵥ q₁ = q₂ := by
    ext a; rw [Matrix.mulVec]; rcases a with i | i <;> fin_cases i <;>
      simp [Pswap, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, q₁, q₂]
  by_cases hdet : IsUnit (covMatQ r t).det
  · have hQneg_inv : (covMatQ r (-t))⁻¹ = Pswap * (covMatQ r t)⁻¹ * Pswap := by
      rw [hneg, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hP_sq,
        Matrix.mul_assoc]
    have hstep : (Pswap * (covMatQ r t)⁻¹ * Pswap) *ᵥ q₁ = Pswap *ᵥ ((covMatQ r t)⁻¹ *ᵥ q₂) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_q1]
    rw [hQneg_inv, hstep, Matrix.dotProduct_mulVec, ← hP_symm, Matrix.vecMul_transpose, hP_q1]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rwa [hdet_eq]),
      Matrix.nonsing_inv_apply_not_isUnit _ hdet]; simp

/-! ### 4. Local Geman Condition and Long-Time Piterbarg Integrability Criteria -/

/-- **Local Geman integrability condition**: `∫_{0}^{T} (r''(t) - r''(0)) / t dt < ∞`. -/
def IsGemanIntegrable (r : ℝ → ℝ) (T : ℝ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ (deriv^[2] r t - deriv^[2] r 0) / t) (Set.Ioc 0 T) volume

theorem isGemanIntegrable_def (r : ℝ → ℝ) (T : ℝ) : IsGemanIntegrable r T =
    IntegrableOn (fun t : ℝ ↦ (deriv^[2] r t - deriv^[2] r 0) / t) (Set.Ioc 0 T) volume := by
  rfl

@[simp, grind =]
theorem isGemanIntegrable_iff (r : ℝ → ℝ) (T : ℝ) : IsGemanIntegrable r T ↔
    IntegrableOn (fun t : ℝ ↦ (deriv^[2] r t - deriv^[2] r 0) / t) (Set.Ioc 0 T) volume := by
  exact Iff.rfl

/-- **Piterbarg tail integrability condition**:
`∫_{0}^{∞} t (|r(t)| + |r'(t)| + |r''(t)|) dt < ∞`. -/
def IsPiterbargIntegrable (r : ℝ → ℝ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ t * (|r t| + |deriv r t| + |deriv^[2] r t|)) (Set.Ioi 0) volume

theorem isPiterbargIntegrable_def (r : ℝ → ℝ) : IsPiterbargIntegrable r =
    IntegrableOn (fun t : ℝ ↦ t * (|r t| + |deriv r t| + |deriv^[2] r t|))
      (Set.Ioi 0) volume := by rfl

@[simp, grind =]
theorem isPiterbargIntegrable_iff (r : ℝ → ℝ) : IsPiterbargIntegrable r ↔
    IntegrableOn (fun t : ℝ ↦ t * (|r t| + |deriv r t| + |deriv^[2] r t|))
      (Set.Ioi 0) volume := by exact Iff.rfl

private lemma contDiff_r_props {r : ℝ → ℝ} (hr_smooth : ContDiff ℝ 2 r) :
    Differentiable ℝ r ∧ Differentiable ℝ (deriv r) ∧ Continuous (deriv^[2] r) := by
  have hdr_cd : ContDiff ℝ 1 (deriv r) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) r from hr_smooth)).2.2
  refine ⟨hr_smooth.differentiable (by norm_num), hdr_cd.differentiable one_ne_zero, ?_⟩
  simpa [iteratedDeriv_eq_iterate] using hr_smooth.continuous_iteratedDeriv' 2

/-- **Barbalat decay under `IsPiterbargIntegrable`**: `r(t) → 0`, `r'(t) → 0`, `r''(t) → 0`. -/
theorem tendsto_zero_of_piterbarg {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hpit : IsPiterbargIntegrable r) :
    Tendsto r atTop (𝓝 0) ∧ Tendsto (deriv r) atTop (𝓝 0) ∧
      Tendsto (deriv^[2] r) atTop (𝓝 0) := by
  have hpit_ici1 : IntegrableOn (fun t : ℝ ↦ t * (|r t| + |deriv r t| + |deriv^[2] r t|))
      (Set.Ici 1) volume := by
    rw [isPiterbargIntegrable_iff] at hpit
    exact hpit.mono_set (fun _ ht ↦ zero_lt_one.trans_le ht)
  have hle : ∀ (g : ℝ → ℝ), Continuous g →
      (∀ t ∈ Set.Ici (1 : ℝ), ‖g t‖ ≤ t * (|r t| + |deriv r t| + |deriv^[2] r t|)) →
      IntegrableOn g (Set.Ici 1) volume := fun g hg hbd ↦
    hpit_ici1.mono' hg.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ici hbd)
  obtain ⟨_, hdr_diff, hd2r_cont⟩ := contDiff_r_props hr_smooth
  have hbd : ∀ g : ℝ → ℝ, (∀ t, |g t| ≤ |r t| + |deriv r t| + |deriv^[2] r t|) →
      ∀ t ∈ Set.Ici (1 : ℝ), ‖g t‖ ≤ t * (|r t| + |deriv r t| + |deriv^[2] r t|) :=
    fun g hg t ht ↦ by
      rw [Real.norm_eq_abs]; exact (hg t).trans (le_mul_of_one_le_left (by positivity) ht)
  refine ⟨ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn
      (hle r hr_smooth.continuous (hbd r fun t ↦ by
        linarith [abs_nonneg (deriv r t), abs_nonneg (deriv^[2] r t)]))
      (uniformContinuous_r hX hr_smooth).uniformContinuousOn,
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn
      (hle (deriv r) hdr_diff.continuous (hbd (deriv r) fun t ↦ by
        linarith [abs_nonneg (r t), abs_nonneg (deriv^[2] r t)]))
      (uniformContinuous_deriv_r hX hr_smooth).uniformContinuousOn,
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn
      (hle (deriv^[2] r) hd2r_cont (hbd (deriv^[2] r) fun t ↦ by
        linarith [abs_nonneg (r t), abs_nonneg (deriv r t)]))
      (uniformContinuous_deriv2_r hX hr_smooth).uniformContinuousOn⟩

/-- **Tail integrability on `(T₀, ∞)`** for `r`, `deriv r`, and `deriv^[2] r` under
Piterbarg. -/
theorem integrableOn_components_of_piterbarg {r : ℝ → ℝ} (hr_smooth : ContDiff ℝ 2 r)
    (hpit : IsPiterbargIntegrable r) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    IntegrableOn r (Set.Ioi T₀) volume ∧ IntegrableOn (deriv r) (Set.Ioi T₀) volume ∧
      IntegrableOn (deriv^[2] r) (Set.Ioi T₀) volume := by
  obtain ⟨_, hdr_diff, hd2r_cont⟩ := contDiff_r_props hr_smooth
  have hpit_T₀ : IntegrableOn (fun t : ℝ ↦ t * (|r t| + |deriv r t| + |deriv^[2] r t|))
      (Set.Ioi T₀) volume := by
    rw [isPiterbargIntegrable_iff] at hpit
    exact hpit.mono_set (Set.Ioi_subset_Ioi hT₀.le)
  have hle : ∀ (g : ℝ → ℝ), Continuous g →
      (∀ t, |g t| ≤ |r t| + |deriv r t| + |deriv^[2] r t|) →
      IntegrableOn g (Set.Ioi T₀) volume := fun g hg hbd ↦
    (hpit_T₀.const_mul T₀⁻¹).mono' hg.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have h1 : (1 : ℝ) ≤ T₀⁻¹ * t := by
          rw [← inv_mul_cancel₀ hT₀.ne']
          exact mul_le_mul_of_nonneg_left (le_of_lt ht) (inv_nonneg.mpr hT₀.le)
        have hsum : (0 : ℝ) ≤ |r t| + |deriv r t| + |deriv^[2] r t| := by positivity
        rw [Real.norm_eq_abs]; exact (hbd t).trans (by nlinarith))
  exact ⟨hle r hr_smooth.continuous fun t ↦ by
      linarith [abs_nonneg (deriv r t), abs_nonneg (deriv^[2] r t)],
    hle (deriv r) hdr_diff.continuous fun t ↦ by
      linarith [abs_nonneg (r t), abs_nonneg (deriv^[2] r t)],
    hle (deriv^[2] r) hd2r_cont fun t ↦ by linarith [abs_nonneg (r t), abs_nonneg (deriv r t)]⟩

/-- Uniform tail bounds on `[T₀, ∞)` for `r`, `det(Σ_Q)`, `corrAlpha`, `corrBeta`, `corrDelta`. -/
theorem asymptotic_covariance_bounds {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} {r : ℝ → ℝ} (hX : IsStationaryCenteredGaussianProcess X P r)
    (hr_smooth : ContDiff ℝ 2 r) (hr_pos : 0 < r 0) (hr_lt : ∀ t ≠ 0, |r t| < r 0)
    (hpit : IsPiterbargIntegrable r) :
    ∃ T₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ t ≥ T₀,
      |r t| ≤ r 0 / 2 ∧
        c₁ ≤ (covMatQ r t).det ∧
        corrAlpha r t ≤ (2 * r 0) / (r 0 * (-deriv^[2] r 0) / 2) ∧
        c₂ ≤ corrAlpha r t ∧ c₂ ≤ corrBeta r t ∧
        corrDelta r t ≤ 2 / r 0 := by
  obtain ⟨hr_lim, hdr_lim, hd2r_lim⟩ := tendsto_zero_of_piterbarg hX hr_smooth hpit
  have hq0_pos : 0 < -deriv^[2] r 0 := neg_deriv2_r_zero_pos hX hr_smooth hr_pos hr_lt
  let c₀ : ℝ := r 0 * (-deriv^[2] r 0); have hc₀_pos : 0 < c₀ := mul_pos hr_pos hq0_pos
  have hlim_det1 : Tendsto (fun t ↦ (deriv r t) ^ 2 +
      (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0)) atTop (𝓝 (-c₀)) := by
    convert (hdr_lim.pow 2).add ((hd2r_lim.neg.sub (tendsto_const_nhds (x := -deriv^[2] r 0))).mul
      (hr_lim.add (tendsto_const_nhds (x := r 0)))) using 2; dsimp [c₀]; ring
  have hlim_det2 : Tendsto (fun t ↦ (deriv r t) ^ 2 +
      (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0)) atTop (𝓝 (-c₀)) := by
    convert (hdr_lim.pow 2).add ((hd2r_lim.neg.add (tendsto_const_nhds (x := -deriv^[2] r 0))).mul
      (hr_lim.sub (tendsto_const_nhds (x := r 0)))) using 2; dsimp [c₀]; ring
  let L : ℝ := 1 / (2 * (-deriv^[2] r 0)); have hL_pos : 0 < L := div_pos one_pos (by positivity)
  have hlim_alpha : Tendsto (corrAlpha r) atTop (𝓝 L) := by
    have hdiv := (by simpa using (hr_lim.add (tendsto_const_nhds (x := r 0))).neg :
      Tendsto (fun t ↦ -(r t + r 0)) atTop (𝓝 (-r 0))).div (hlim_det1.const_mul 2) (by linarith)
    rw [show (-r 0) / (2 * (-c₀)) = L from by
      dsimp [c₀, L]; field_simp [hr_pos.ne', hq0_pos.ne']] at hdiv
    exact hdiv.congr fun t ↦ (corrAlpha_def r t).symm
  have hlim_beta : Tendsto (corrBeta r) atTop (𝓝 L) := by
    have hdiv := (by simpa using ((tendsto_const_nhds (x := r 0)).sub hr_lim).neg :
      Tendsto (fun t ↦ -(r 0 - r t)) atTop (𝓝 (-r 0))).div (hlim_det2.const_mul 2) (by linarith)
    rw [show (-r 0) / (2 * (-c₀)) = L from by
      dsimp [c₀, L]; field_simp [hr_pos.ne', hq0_pos.ne']] at hdiv
    exact hdiv.congr fun t ↦ (corrBeta_def r t).symm
  obtain ⟨T_r, hT_r⟩ := Metric.tendsto_atTop.mp hr_lim (r 0 / 2) (half_pos hr_pos)
  obtain ⟨T_d1, hT_d1⟩ := Metric.tendsto_atTop.mp hlim_det1 (c₀ / 2) (half_pos hc₀_pos)
  obtain ⟨T_d2, hT_d2⟩ := Metric.tendsto_atTop.mp hlim_det2 (c₀ / 2) (half_pos hc₀_pos)
  obtain ⟨T_a, hT_a⟩ := Metric.tendsto_atTop.mp hlim_alpha (L / 2) (half_pos hL_pos)
  obtain ⟨T_b, hT_b⟩ := Metric.tendsto_atTop.mp hlim_beta (L / 2) (half_pos hL_pos)
  let T₀ : ℝ := max 1 (max T_r (max T_d1 (max T_d2 (max T_a T_b))))
  refine ⟨T₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    (c₀ / 2) ^ 2, by positivity, L / 2, half_pos hL_pos, fun t ht ↦ ?_⟩
  have ht_le : ∀ a b c : ℝ, max a b ≤ c → a ≤ c ∧ b ≤ c := fun _ _ _ h ↦
    ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  obtain ⟨_, ht1⟩ := ht_le _ _ _ ht; obtain ⟨ht_r, ht2⟩ := ht_le _ _ _ ht1
  obtain ⟨ht_d1, ht3⟩ := ht_le _ _ _ ht2; obtain ⟨ht_d2, ht4⟩ := ht_le _ _ _ ht3
  obtain ⟨ht_a, ht_b⟩ := ht_le _ _ _ ht4
  have hr_bd : |r t| ≤ r 0 / 2 := by simpa [Real.dist_eq] using (hT_r t ht_r).le
  have hdt : ∀ {a b c : ℝ}, dist a b < c → a - b < c ∧ -(a - b) < c := by
    intro a b c h; rw [Real.dist_eq, abs_lt] at h; exact ⟨h.2, by linarith [h.1]⟩
  have hd1_bd : (deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0) ≤ -c₀ / 2 :=
    by linarith [(hdt (hT_d1 t ht_d1)).1]
  have hd2_bd : (deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0) ≤ -c₀ / 2 :=
    by linarith [(hdt (hT_d2 t ht_d2)).1]
  have ha_bd : L / 2 ≤ corrAlpha r t := by linarith [(hdt (hT_a t ht_a)).2]
  have hb_bd : L / 2 ≤ corrBeta r t := by linarith [(hdt (hT_b t ht_b)).2]
  have hsum_pos : r 0 / 2 ≤ r t + r 0 := by linarith [(abs_le.mp hr_bd).1]
  have hsum_le : r t + r 0 ≤ 2 * r 0 := by linarith [(abs_le.mp hr_bd).2]
  refine ⟨hr_bd, ?_, ?_, ha_bd, hb_bd, ?_⟩
  · rw [det_covMatQ hX t]
    have hmul := mul_le_mul (show c₀ / 2 ≤ -((deriv r t) ^ 2 +
        (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0)) by linarith)
      (show c₀ / 2 ≤ -((deriv r t) ^ 2 +
        (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0)) by linarith)
      (div_pos hc₀_pos two_pos).le (by linarith)
    nlinarith [show (-((deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0))) *
        (-((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0))) =
        ((deriv r t) ^ 2 + (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0)) *
          ((deriv r t) ^ 2 + (-deriv^[2] r t + (-deriv^[2] r 0)) * (r t - r 0)) by ring]
  · rw [corrAlpha_def]
    have hden_neg : 2 * ((deriv r t) ^ 2 +
        (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0)) < 0 := by linarith
    rw [show -(r t + r 0) / (2 * ((deriv r t) ^ 2 +
        (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0))) =
        (r t + r 0) / (-(2 * ((deriv r t) ^ 2 +
          (-deriv^[2] r t - (-deriv^[2] r 0)) * (r t + r 0)))) from by field_simp [hden_neg.ne]]
    exact div_le_div₀ (by positivity) hsum_le (div_pos hc₀_pos two_pos) (by linarith)
  · rw [corrDelta_def, div_le_div_iff₀ (lt_of_lt_of_le (half_pos hr_pos) hsum_pos) hr_pos]
    linarith

end Papers.arxiv_2605_25278
