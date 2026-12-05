module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Debouchage, Xiaozhen Wang, Zhenjie
   Ren, Francois Buet-Golfouse, "Generative Transfer for Entropic Optimal Transport with Unknown
   Costs", arXiv:2605.11944, https://arxiv.org/abs/2605.11944. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.11944/README.md.
-/

public import Papers.arxiv_2605_11944.OperatorStability
public import Papers.arxiv_2605_11944.ScoreRegularity

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Canonical Tilting Rates, Temporal Stability, and Spatiotemporal Regularity

This module formalizes in Lean with standard Lean axioms the canonical infinitesimal tilting rates,
uniform `L^∞` bounds via Doeblin minorization, temporal `L^∞` Lipschitz stability, and joint
spatiotemporal Lipschitz regularity from Appendix F.2 of `arXiv:2605.11944`:
1. Canonical tilting rates `tiltingRateA`, `tiltingRateB`, `jointTiltingRate`, normal equations
   `tiltingRate_solves_normal_eq`, uniform `L^∞` bounds (`tiltingRateB_supNormOn_le_div_alpha`,
   `tiltingRateA_supNormOn_le`), and temporal continuity `continuousOn_jointTiltingRate_time`.
2. Temporal `L^∞` Lipschitz stability `abStabilityConst` / `ab_stability` and joint
   spatiotemporal Lipschitz regularity `joint_tilting_rate_regularity` under
   `HasLipschitzDivGrad`.

## Main declarations

- `Papers.«arxiv-2605.11944».tiltingRateA`, `Papers.«arxiv-2605.11944».tiltingRateB`,
  `Papers.«arxiv-2605.11944».jointTiltingRate`,
  `Papers.«arxiv-2605.11944».tiltingRate_solves_normal_eq`,
  `Papers.«arxiv-2605.11944».tiltingRateB_supNormOn_le_div_alpha`,
  `Papers.«arxiv-2605.11944».continuousOn_jointTiltingRate_time`.
- `Papers.«arxiv-2605.11944».abStabilityConst`, `Papers.«arxiv-2605.11944».ab_stability`,
  `Papers.«arxiv-2605.11944».joint_tilting_rate_regularity`.

## Source correspondence

- `main.tex`: Appendix F.2 (`\label{prop:ab_stability}`,
  `\label{cor:F_regularity}`).

## Formalization notes

- `main.tex`, Appendix F.2 (`\label{prop:ab_stability}`,
  `\label{cor:F_regularity}`): depends on `HasLipschitzDivGrad` via `forcing_regularity`
  (see `Papers/arxiv-2605.11944/README.md` and `Papers/arxiv-2605.11944/Counterexamples.lean`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11944

private lemma abs_exp_sub_one_le_ts (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu]
    have h2 : (1 - u) * Real.exp u ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-u)] :
        1 - u ≤ Real.exp (-u)) (Real.exp_pos u).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu)), neg_sub, abs_of_nonpos hu]
    exact (by linarith [Real.add_one_le_exp u] : 1 - Real.exp u ≤ -u).trans
      (le_mul_of_one_le_right (neg_nonneg.mpr hu) (Real.one_le_exp (neg_nonneg.mpr hu)))

private lemma projCarrier_eq_self_stab {d : ℕ} (Ω : CompactStateSpace d) {x : Euclid d}
    (hx : x ∈ Ω.carrier) : (projCarrier Ω x : Euclid d) = x := by
  have hspec := (Classical.choose_spec
    (exists_norm_eq_iInf_of_complete_convex Ω.nonempty Ω.isCompact.isComplete Ω.convex x)).2
  have hle : (⨅ w : Ω.carrier, ‖x - w‖) ≤ 0 := by
    have : Nonempty Ω.carrier := Ω.nonempty.to_subtype
    exact (ciInf_le ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨x, hx⟩).trans_eq (by simp)
  have h0 : ‖x - (projCarrier Ω x : Euclid d)‖ = 0 :=
    le_antisymm (hspec.trans_le hle) (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

private lemma setIntegral_sub_eq {d : ℕ} (Ω : CompactStateSpace d) {f g : Euclid d → ℝ}
    (hf : Integrable f Ω.vol) (hg : Integrable g Ω.vol) :
    ∫ x in Ω.carrier, (f x - g x) = (∫ x in Ω.carrier, f x) - ∫ x in Ω.carrier, g x := by
  have hsub := integral_sub hf hg
  change (∫ x in Ω.carrier, (f x - g x)) =
      (∫ x in Ω.carrier, f x) - ∫ x in Ω.carrier, g x at hsub
  exact hsub

/-! ### 1. Canonical tilting rates, normal equations, and continuity in time -/

/-- Canonical source tilting rate `a_t` solving the normal equations with gauge
`∫ b_t ν_t = 0` at `clamp01 t`. -/
def tiltingRateA {d : ℕ} (A : TransferAssumptions d) (t : ℝ) : Euclid d → ℝ :=
  canonicalRateA (eotPositiveCoupling A (clamp01_mem t))
    (forcingZeta A (clamp01 t)) (forcingEta A (clamp01 t))

/-- Unfolding identity for `tiltingRateA`. -/
theorem tiltingRateA_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    tiltingRateA A t =
      canonicalRateA (eotPositiveCoupling A (clamp01_mem t))
        (forcingZeta A (clamp01 t)) (forcingEta A (clamp01 t)) := by rfl

/-- Canonical `ν_t`-centered target tilting rate `b_t` solving the normal equations at
`clamp01 t`. -/
def tiltingRateB {d : ℕ} (A : TransferAssumptions d) (t : ℝ) : Euclid d → ℝ :=
  canonicalRateB (eotPositiveCoupling A (clamp01_mem t))
    (forcingZeta A (clamp01 t)) (forcingEta A (clamp01 t))

/-- Unfolding identity for `tiltingRateB`. -/
theorem tiltingRateB_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    tiltingRateB A t =
      canonicalRateB (eotPositiveCoupling A (clamp01_mem t))
        (forcingZeta A (clamp01 t)) (forcingEta A (clamp01 t)) := by rfl

/-- Identification of `tiltingRateA A t` with `canonicalRateA (eotPositiveCoupling A ht)` when
`t ∈ [0, 1]`. -/
theorem tiltingRateA_eq_of_mem {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    tiltingRateA A t =
      canonicalRateA (eotPositiveCoupling A ht) (forcingZeta A t) (forcingEta A t) := by
  have h : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1), s = t →
      canonicalRateA (eotPositiveCoupling A hs) (forcingZeta A s) (forcingEta A s) =
        canonicalRateA (eotPositiveCoupling A ht) (forcingZeta A t) (forcingEta A t) := by
    intro s hs hst; subst hst; rfl
  exact h (clamp01 t) (clamp01_mem t) (clamp01_eq_self ht)

/-- Identification of `tiltingRateB A t` with `canonicalRateB (eotPositiveCoupling A ht)` when
`t ∈ [0, 1]`. -/
theorem tiltingRateB_eq_of_mem {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    tiltingRateB A t =
      canonicalRateB (eotPositiveCoupling A ht) (forcingZeta A t) (forcingEta A t) := by
  have h : ∀ (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1), s = t →
      canonicalRateB (eotPositiveCoupling A hs) (forcingZeta A s) (forcingEta A s) =
        canonicalRateB (eotPositiveCoupling A ht) (forcingZeta A t) (forcingEta A t) := by
    intro s hs hst; subst hst; rfl
  exact h (clamp01 t) (clamp01_mem t) (clamp01_eq_self ht)

/-- Clamping invariance of `tiltingRateA A`. -/
theorem tiltingRateA_clamp {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    tiltingRateA A t = tiltingRateA A (clamp01 t) := by
  rw [tiltingRateA_eq_of_mem A (clamp01_mem t), tiltingRateA_def]

/-- Clamping invariance of `tiltingRateB A`. -/
theorem tiltingRateB_clamp {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    tiltingRateB A t = tiltingRateB A (clamp01 t) := by
  rw [tiltingRateB_eq_of_mem A (clamp01_mem t), tiltingRateB_def]

/-- Joint tilting rate `F_t(x, y) = a_t(x) + b_t(y)`. -/
def jointTiltingRate {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (z : Euclid d × Euclid d) :
    ℝ :=
  tiltingRateA A t z.1 + tiltingRateB A t z.2

/-- Unfolding identity for `jointTiltingRate`. -/
theorem jointTiltingRate_def {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    jointTiltingRate A t = fun z ↦ tiltingRateA A t z.1 + tiltingRateB A t z.2 := by rfl

/-- Evaluation formula for `jointTiltingRate`. -/
@[simp] theorem jointTiltingRate_apply {d : ℕ} (A : TransferAssumptions d) (t : ℝ)
    (z : Euclid d × Euclid d) :
    jointTiltingRate A t z = tiltingRateA A t z.1 + tiltingRateB A t z.2 := by rfl

/-- Clamping invariance of `jointTiltingRate A`. -/
theorem jointTiltingRate_clamp {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    jointTiltingRate A t = jointTiltingRate A (clamp01 t) := by
  ext z; rw [jointTiltingRate_apply, jointTiltingRate_apply,
    tiltingRateA_clamp A t, tiltingRateB_clamp A t]

/-- Projection invariance of `tiltingRateA A t`. -/
theorem tiltingRateA_projCarrier {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (x : Euclid d) :
    tiltingRateA A t (projCarrier A.Ω x) = tiltingRateA A t x := by
  rw [tiltingRateA_def, canonicalRateA_def, canonicalRateA_def]
  have hp : (projCarrier A.Ω (projCarrier A.Ω x : Euclid d)) = projCarrier A.Ω x :=
    Subtype.ext (projCarrier_eq_self_stab A.Ω (projCarrier A.Ω x).2)
  rw [hp]

/-- Projection invariance of `tiltingRateB A t`. -/
theorem tiltingRateB_projCarrier {d : ℕ} (A : TransferAssumptions d) (t : ℝ) (y : Euclid d) :
    tiltingRateB A t (projCarrier A.Ω y) = tiltingRateB A t y := by
  rw [tiltingRateB_def, canonicalRateB_def, canonicalRateB_def]
  have hp : (projCarrier A.Ω (projCarrier A.Ω y : Euclid d)) = projCarrier A.Ω y :=
    Subtype.ext (projCarrier_eq_self_stab A.Ω (projCarrier A.Ω y).2)
  rw [hp]

/-- Global spatial continuity of `tiltingRateA A t`. -/
theorem continuous_tiltingRateA {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    Continuous (tiltingRateA A t) := by
  rw [tiltingRateA_def]
  refine continuous_canonicalRateA _ ?_
  exact (continuousOn_forcingZeta A).comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hx ↦ ⟨clamp01_mem t, hx⟩

/-- Global spatial continuity of `tiltingRateB A t`. -/
theorem continuous_tiltingRateB {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    Continuous (tiltingRateB A t) := by
  rw [tiltingRateB_def]; exact continuous_canonicalRateB _ _ _

/-- Global spatial continuity of `jointTiltingRate A t`. -/
theorem continuous_jointTiltingRate {d : ℕ} (A : TransferAssumptions d) (t : ℝ) :
    Continuous (jointTiltingRate A t) :=
  ((continuous_tiltingRateA A t).comp continuous_fst).add
    ((continuous_tiltingRateB A t).comp continuous_snd)

private lemma forcing_marginal_integral_zero {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x in A.Ω.carrier, forcingZeta A t x * μDensity A t x = 0) ∧
      (∫ y in A.Ω.carrier, forcingEta A t y * νDensity A t y = 0) := by
  have ha1 := integration_by_parts_c1 A.Ω (contDiff_one_μDensity A ht)
    ((A.vel.u_contDiff t ht).of_le (by norm_num)) (A.vel.u_tangent t ht)
    (contDiff_const (c := (1 : ℝ)))
  have hb1 := integration_by_parts_c1 A.Ω (contDiff_one_νDensity A ht)
    ((A.vel.v_contDiff t ht).of_le (by norm_num)) (A.vel.v_tangent t ht)
    (contDiff_const (c := (1 : ℝ)))
  simp only [gradient_fun_const', inner_zero_left, zero_mul, integral_zero] at ha1 hb1
  have hlhs : ∫ x in A.Ω.carrier, forcingZeta A t x * μDensity A t x =
      ∫ x in A.Ω.carrier,
        (1 : ℝ) * (-divergence (fun z ↦ μDensity A t z • A.vel.u t z) x) :=
    setIntegral_congr_fun A.Ω.measurableSet fun x _ ↦ by
      rw [forcingZeta_eq_neg_divergence_div A ht x, one_mul]
      exact div_mul_cancel₀ _ (μDensity_pos A t x).ne'
  have hrhs : ∫ y in A.Ω.carrier, forcingEta A t y * νDensity A t y =
      ∫ y in A.Ω.carrier,
        (1 : ℝ) * (-divergence (fun z ↦ νDensity A t z • A.vel.v t z) y) :=
    setIntegral_congr_fun A.Ω.measurableSet fun y _ ↦ by
      rw [forcingEta_eq_neg_divergence_div A ht y, one_mul]
      exact div_mul_cancel₀ _ (νDensity_pos A t y).ne'
  exact ⟨hlhs.trans ha1, hrhs.trans hb1⟩

/-- Normal equations and `ν_t`-centering for `(tiltingRateA A t, tiltingRateB A t)` when
`t ∈ [0, 1]`. -/
theorem tiltingRate_solves_normal_eq {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ y in A.Ω.carrier, tiltingRateB A t y * νDensity A t y = 0) ∧
      (∀ x ∈ A.Ω.carrier,
        tiltingRateA A t x + tiltingOpT (eotPositiveCoupling A ht) (tiltingRateB A t) x =
          forcingZeta A t x) ∧
      (∀ y ∈ A.Ω.carrier,
        tiltingRateB A t y + tiltingOpS (eotPositiveCoupling A ht) (tiltingRateA A t) y =
          forcingEta A t y) := by
  have hc := forcing_marginal_integral_zero A ht
  have hcompat : ∫ x in A.Ω.carrier, forcingZeta A t x * (eotPositiveCoupling A ht).μ x =
      ∫ y in A.Ω.carrier, forcingEta A t y * (eotPositiveCoupling A ht).ν y := by
    rw [eotPositiveCoupling_μ, eotPositiveCoupling_ν, hc.1, hc.2]
  have hζ_c : ContinuousOn (forcingZeta A t) A.Ω.carrier :=
    (continuousOn_forcingZeta A).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨ht, hx⟩
  have hη_c : ContinuousOn (forcingEta A t) A.Ω.carrier :=
    (continuousOn_forcingEta A).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy ↦ ⟨ht, hy⟩
  have hcan := canonicalRate_solves_normal_eq (eotPositiveCoupling A ht) hζ_c hη_c hcompat
  rw [← tiltingRateA_eq_of_mem A ht, ← tiltingRateB_eq_of_mem A ht, eotPositiveCoupling_ν] at hcan
  exact hcan

/-- Uniform `L^∞` bound `‖b_t‖_{L^∞(Ω)} ≤ 2 C_force / α` via Doeblin contraction. -/
theorem tiltingRateB_supNormOn_le_div_alpha {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    supNormOn A.Ω.carrier (tiltingRateB A t) ≤ 2 * forcingSupBound A / doeblinAlpha A := by
  obtain ⟨hcent, hnormA, hnormB⟩ := tiltingRate_solves_normal_eq A ht
  set C := eotPositiveCoupling A ht
  set b := tiltingRateB A t
  set a := tiltingRateA A t
  have hb_cont : ContinuousOn b A.Ω.carrier := (continuous_tiltingRateB A t).continuousOn
  obtain ⟨Mb, hMb⟩ := A.Ω.isCompact.exists_bound_of_continuousOn hb_cont
  have hdoeb := (doeblin_centered_linfty A ht).2.1 b Mb
    (hb_cont.aestronglyMeasurable A.Ω.measurableSet)
    (fun y hy ↦ by rw [← Real.norm_eq_abs]; exact hMb y hy) hcent
  have hζ_cont : ContinuousOn (forcingZeta A t) A.Ω.carrier :=
    (continuousOn_forcingZeta A).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨ht, hx⟩
  have hSζ : supNormOn A.Ω.carrier (tiltingOpS C (forcingZeta A t)) ≤ forcingSupBound A := by
    refine (supNormOn_tiltingOpS_le C (hζ_cont.aestronglyMeasurable A.Ω.measurableSet)
      fun x hx ↦ (abs_forcing_le A ht hx).1).trans ?_
    exact supNormOn_le_of_forall_le (forcingSupBound_nonneg A) fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact (abs_forcing_le A ht hx).1
  have hS_split : ∀ y ∈ A.Ω.carrier,
      b y = (forcingEta A t y - tiltingOpS C (forcingZeta A t) y) +
        tiltingOpS C (tiltingOpT C b) y := fun y hy ↦ by
    have hc_cond : ContinuousOn (fun x ↦ condXGivenY C x y) A.Ω.carrier :=
      continuousOn_condYGivenX_snd C.symm hy
    have hi_ζ : IntegrableOn (fun x ↦ forcingZeta A t x * condXGivenY C x y)
        A.Ω.carrier volume := (hζ_cont.mul hc_cond).integrableOn_compact A.Ω.isCompact
    have hi_Tb : IntegrableOn (fun x ↦ tiltingOpT C b x * condXGivenY C x y)
        A.Ω.carrier volume :=
      ((continuousOn_tiltingOpT C hb_cont).mul hc_cond).integrableOn_compact A.Ω.isCompact
    have hSa : tiltingOpS C a y = tiltingOpS C (forcingZeta A t) y -
        tiltingOpS C (tiltingOpT C b) y := by
      rw [tiltingOpS_def, tiltingOpS_def, tiltingOpS_def, ← setIntegral_sub_eq A.Ω hi_ζ hi_Tb]
      refine setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ ?_
      have hxA := hnormA x hx
      have hax : a x = forcingZeta A t x - tiltingOpT C b x := by linarith
      rw [hax, sub_mul]
    linarith [hnormB y hy]
  have hsup_b : supNormOn A.Ω.carrier b ≤
      2 * forcingSupBound A + (1 - doeblinAlpha A) * supNormOn A.Ω.carrier b := by
    refine supNormOn_le_of_forall_le (by
      have := forcingSupBound_nonneg A; have := (doeblinAlpha_mem_Ioc A).2
      have := supNormOn_nonneg A.Ω.carrier b; positivity) fun y hy ↦ ?_
    rw [Real.norm_eq_abs, hS_split y hy]
    have h1 : |forcingEta A t y| ≤ forcingSupBound A := (abs_forcing_le A ht hy).2
    have h2 : |tiltingOpS C (forcingZeta A t) y| ≤ forcingSupBound A := by
      have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
        (continuousOn_tiltingOpS C hζ_cont) hy
      rw [Real.norm_eq_abs] at hn; exact hn.trans hSζ
    have h3 : |tiltingOpS C (tiltingOpT C b) y| ≤
        (1 - doeblinAlpha A) * supNormOn A.Ω.carrier b := by
      have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
        (continuousOn_tiltingOpS C (continuousOn_tiltingOpT C hb_cont)) hy
      rw [Real.norm_eq_abs] at hn; exact hn.trans hdoeb.2
    calc |forcingEta A t y - tiltingOpS C (forcingZeta A t) y + tiltingOpS C (tiltingOpT C b) y|
        ≤ |forcingEta A t y - tiltingOpS C (forcingZeta A t) y| +
            |tiltingOpS C (tiltingOpT C b) y| := abs_add_le _ _
      _ ≤ (|forcingEta A t y| + |tiltingOpS C (forcingZeta A t) y|) +
            (1 - doeblinAlpha A) * supNormOn A.Ω.carrier b := add_le_add (abs_sub _ _) h3
      _ ≤ 2 * forcingSupBound A + (1 - doeblinAlpha A) * supNormOn A.Ω.carrier b := by linarith
  have hmul : doeblinAlpha A * supNormOn A.Ω.carrier b ≤ 2 * forcingSupBound A := by linarith
  exact (le_div_iff₀' (doeblinAlpha_pos A)).mpr hmul

private lemma tiltingRate_diff_bound {d : ℕ} (A : TransferAssumptions d) {r t : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    {M_b ε_ζ ε_η : ℝ} (hMb : supNormOn A.Ω.carrier (tiltingRateB A t) ≤ M_b)
    (hεζ : supNormOn A.Ω.carrier (fun x ↦ forcingZeta A r x - forcingZeta A t x) ≤ ε_ζ)
    (hεη : supNormOn A.Ω.carrier (fun y ↦ forcingEta A r y - forcingEta A t y) ≤ ε_η) :
    supNormOn A.Ω.carrier (fun y ↦ tiltingRateB A r y - tiltingRateB A t y) ≤
        (doeblinAlpha A)⁻¹ * (ε_η + ε_ζ + (opStabilityConst A * forcingSupBound A +
          2 * opStabilityConst A * M_b) * |r - t|) +
          M_b * (forcingSupBound A * Real.exp (forcingSupBound A)) * |r - t| ∧
      supNormOn A.Ω.carrier (fun x ↦ tiltingRateA A r x - tiltingRateA A t x) ≤
        ε_ζ + opStabilityConst A * M_b * |r - t| +
          supNormOn A.Ω.carrier (fun y ↦ tiltingRateB A r y - tiltingRateB A t y) := by
  have hMb0 : 0 ≤ M_b := (supNormOn_nonneg _ _).trans hMb
  have hεζ0 : 0 ≤ ε_ζ := (supNormOn_nonneg _ _).trans hεζ
  have hεη0 : 0 ≤ ε_η := (supNormOn_nonneg _ _).trans hεη
  obtain ⟨hcent_r, hnormA_r, hnormB_r⟩ := tiltingRate_solves_normal_eq A hr
  obtain ⟨hcent_t, hnormA_t, hnormB_t⟩ := tiltingRate_solves_normal_eq A ht
  set Cr := eotPositiveCoupling A hr
  set Ct := eotPositiveCoupling A ht
  set br := tiltingRateB A r
  set bt := tiltingRateB A t
  set ar := tiltingRateA A r
  set at_ := tiltingRateA A t
  have hbr_c : ContinuousOn br A.Ω.carrier := (continuous_tiltingRateB A r).continuousOn
  have hbt_c : ContinuousOn bt A.Ω.carrier := (continuous_tiltingRateB A t).continuousOn
  have hζr_c : ContinuousOn (forcingZeta A r) A.Ω.carrier :=
    (continuousOn_forcingZeta A).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨hr, hx⟩
  have hζt_c : ContinuousOn (forcingZeta A t) A.Ω.carrier :=
    (continuousOn_forcingZeta A).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hx ↦ ⟨ht, hx⟩
  have hbt_bdd : ∀ y ∈ A.Ω.carrier, |bt y| ≤ M_b := fun y hy ↦ by
    have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hbt_c hy
    rw [Real.norm_eq_abs] at h; exact h.trans hMb
  have hζt_bdd : ∀ x ∈ A.Ω.carrier, |forcingZeta A t x| ≤ forcingSupBound A := fun x hx ↦
    (abs_forcing_le A ht hx).1
  have hζt_sup : supNormOn A.Ω.carrier (forcingZeta A t) ≤ forcingSupBound A :=
    supNormOn_le_of_forall_le (forcingSupBound_nonneg A) fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hζt_bdd x hx
  have hTb_c : ContinuousOn (tiltingOpT Ct bt) A.Ω.carrier := continuousOn_tiltingOpT Ct hbt_c
  have hTb_sup : supNormOn A.Ω.carrier (tiltingOpT Ct bt) ≤ M_b :=
    (supNormOn_tiltingOpT_le Ct (hbt_c.aestronglyMeasurable A.Ω.measurableSet) hbt_bdd).trans hMb
  have hTb_bdd : ∀ x ∈ A.Ω.carrier, |tiltingOpT Ct bt x| ≤ M_b := fun x hx ↦ by
    have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hTb_c hx
    rw [Real.norm_eq_abs] at h; exact h.trans hTb_sup
  have hpert : ∀ y ∈ A.Ω.carrier,
      (br y - bt y) - tiltingOpS Cr (tiltingOpT Cr (fun z ↦ br z - bt z)) y =
        (forcingEta A r y - forcingEta A t y) -
        tiltingOpS Cr (fun x ↦ forcingZeta A r x - forcingZeta A t x) y -
        (tiltingOpS Cr (forcingZeta A t) y - tiltingOpS Ct (forcingZeta A t) y) +
        tiltingOpS Cr (fun x ↦ tiltingOpT Cr bt x - tiltingOpT Ct bt x) y +
        (tiltingOpS Cr (tiltingOpT Ct bt) y - tiltingOpS Ct (tiltingOpT Ct bt) y) :=
    fun y hy ↦ by
      have hT_sub (x : Euclid d) (hx : x ∈ A.Ω.carrier) :
          tiltingOpT Cr (fun z ↦ br z - bt z) x = tiltingOpT Cr br x - tiltingOpT Cr bt x := by
        have i1 := integrable_mul_contOn (hbr_c.aestronglyMeasurable A.Ω.measurableSet)
          (fun z hz ↦ by
            have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hbr_c hz
            rw [Real.norm_eq_abs] at h; exact h) (continuousOn_condYGivenX_snd Cr hx)
        have i2 := integrable_mul_contOn (hbt_c.aestronglyMeasurable A.Ω.measurableSet) hbt_bdd
          (continuousOn_condYGivenX_snd Cr hx)
        rw [tiltingOpT_def, tiltingOpT_def, tiltingOpT_def, ← setIntegral_sub_eq A.Ω i1 i2]
        exact setIntegral_congr_fun A.Ω.measurableSet fun z _ ↦ by ring
      have hc_cond : ContinuousOn (fun x ↦ condXGivenY Cr x y) A.Ω.carrier :=
        continuousOn_condYGivenX_snd Cr.symm hy
      have hi_ζr := integrable_mul_contOn (hζr_c.aestronglyMeasurable A.Ω.measurableSet)
        (fun x hx ↦ (abs_forcing_le A hr hx).1) hc_cond
      have hi_ζt := integrable_mul_contOn (hζt_c.aestronglyMeasurable A.Ω.measurableSet)
        hζt_bdd hc_cond
      have hi_Tbr := integrable_mul_contOn
        ((continuousOn_tiltingOpT Cr hbr_c).aestronglyMeasurable A.Ω.measurableSet)
        (fun x hx ↦ by
          have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
            (continuousOn_tiltingOpT Cr hbr_c) hx
          rw [Real.norm_eq_abs] at h; exact h) hc_cond
      have hi_Tbt_r := integrable_mul_contOn
        ((continuousOn_tiltingOpT Cr hbt_c).aestronglyMeasurable A.Ω.measurableSet)
        (fun x hx ↦ by
          have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
            (continuousOn_tiltingOpT Cr hbt_c) hx
          rw [Real.norm_eq_abs] at h; exact h) hc_cond
      have hi_Tbt_t := integrable_mul_contOn (hTb_c.aestronglyMeasurable A.Ω.measurableSet)
        hTb_bdd hc_cond
      have hSr_ar : tiltingOpS Cr ar y =
          tiltingOpS Cr (forcingZeta A r) y - tiltingOpS Cr (tiltingOpT Cr br) y := by
        rw [tiltingOpS_def, tiltingOpS_def, tiltingOpS_def, ← setIntegral_sub_eq A.Ω hi_ζr hi_Tbr]
        exact setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by
          have := hnormA_r x hx
          rw [show ar x = forcingZeta A r x - tiltingOpT Cr br x by linarith, sub_mul]
      have hSt_at : tiltingOpS Ct at_ y =
          tiltingOpS Ct (forcingZeta A t) y - tiltingOpS Ct (tiltingOpT Ct bt) y := by
        have hc_t : ContinuousOn (fun x ↦ condXGivenY Ct x y) A.Ω.carrier :=
          continuousOn_condYGivenX_snd Ct.symm hy
        have j1 := integrable_mul_contOn (hζt_c.aestronglyMeasurable A.Ω.measurableSet)
          hζt_bdd hc_t
        have j2 := integrable_mul_contOn (hTb_c.aestronglyMeasurable A.Ω.measurableSet)
          hTb_bdd hc_t
        rw [tiltingOpS_def, tiltingOpS_def, tiltingOpS_def, ← setIntegral_sub_eq A.Ω j1 j2]
        exact setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by
          have := hnormA_t x hx
          rw [show at_ x = forcingZeta A t x - tiltingOpT Ct bt x by linarith, sub_mul]
      have hSr_diff_ζ : tiltingOpS Cr (fun x ↦ forcingZeta A r x - forcingZeta A t x) y =
          tiltingOpS Cr (forcingZeta A r) y - tiltingOpS Cr (forcingZeta A t) y := by
        rw [tiltingOpS_def, tiltingOpS_def, tiltingOpS_def, ← setIntegral_sub_eq A.Ω hi_ζr hi_ζt]
        exact setIntegral_congr_fun A.Ω.measurableSet fun x _ ↦ by ring
      have hSr_diff_T : tiltingOpS Cr (fun x ↦ tiltingOpT Cr bt x - tiltingOpT Ct bt x) y =
          tiltingOpS Cr (tiltingOpT Cr bt) y - tiltingOpS Cr (tiltingOpT Ct bt) y := by
        rw [tiltingOpS_def, tiltingOpS_def, tiltingOpS_def,
          ← setIntegral_sub_eq A.Ω hi_Tbt_r hi_Tbt_t]
        exact setIntegral_congr_fun A.Ω.measurableSet fun x _ ↦ by ring
      have hSr_ST : tiltingOpS Cr (tiltingOpT Cr (fun z ↦ br z - bt z)) y =
          tiltingOpS Cr (tiltingOpT Cr br) y - tiltingOpS Cr (tiltingOpT Cr bt) y := by
        rw [tiltingOpS_def, tiltingOpS_def, tiltingOpS_def,
          ← setIntegral_sub_eq A.Ω hi_Tbr hi_Tbt_r]
        exact setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by rw [hT_sub x hx, sub_mul]
      have hb_r_eq := hnormB_r y hy
      have hb_t_eq := hnormB_t y hy
      rw [hSr_ST, hSr_diff_ζ, hSr_diff_T]
      linarith [hSr_ar, hSt_at, hb_r_eq, hb_t_eq]
  have hS_ζ := supNormOn_tiltingOpS_le Cr
    ((hζr_c.sub hζt_c).aestronglyMeasurable A.Ω.measurableSet)
    fun x hx ↦ (abs_sub _ _).trans (add_le_add (abs_forcing_le A hr hx).1
      (abs_forcing_le A ht hx).1)
  have hStab_ζ := (operator_stability_linfty A hr ht
    (hζt_c.aestronglyMeasurable A.Ω.measurableSet) hζt_bdd).2
  have hStab_Tb := (operator_stability_linfty A hr ht
    (hTb_c.aestronglyMeasurable A.Ω.measurableSet) hTb_bdd).2
  have hStab_bt := (operator_stability_linfty A hr ht
    (hbt_c.aestronglyMeasurable A.Ω.measurableSet) hbt_bdd).1
  have hS_Tb : supNormOn A.Ω.carrier
      (tiltingOpS Cr (fun x ↦ tiltingOpT Cr bt x - tiltingOpT Ct bt x)) ≤
      supNormOn A.Ω.carrier (fun x ↦ tiltingOpT Cr bt x - tiltingOpT Ct bt x) :=
    supNormOn_tiltingOpS_le Cr
      (((continuousOn_tiltingOpT Cr hbt_c).sub hTb_c).aestronglyMeasurable A.Ω.measurableSet)
      fun x hx ↦ (abs_sub _ _).trans (add_le_add (by
        have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
          (continuousOn_tiltingOpT Cr hbt_c) hx
        rw [Real.norm_eq_abs] at h; exact h) (hTb_bdd x hx))
  set rhs_B := ε_η + ε_ζ + (opStabilityConst A * forcingSupBound A +
    2 * opStabilityConst A * M_b) * |r - t|
  have hrhs_B : 0 ≤ rhs_B := by
    have := opStabilityConst_nonneg A; have := forcingSupBound_nonneg A; positivity
  have hpert_sup : supNormOn A.Ω.carrier
      (fun y ↦ (br y - bt y) - tiltingOpS Cr (tiltingOpT Cr (fun z ↦ br z - bt z)) y) ≤
      rhs_B := by
    refine supNormOn_le_of_forall_le hrhs_B fun y hy ↦ ?_
    rw [Real.norm_eq_abs, hpert y hy]
    have e1 : |forcingEta A r y - forcingEta A t y| ≤ ε_η := by
      have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
        ((continuousOn_forcingEta A).comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ hz ↦ ⟨hr, hz⟩) |>.sub
          ((continuousOn_forcingEta A).comp (continuousOn_const.prodMk continuousOn_id)
            (fun _ hz ↦ ⟨ht, hz⟩))) hy
      rw [Real.norm_eq_abs] at h; exact h.trans hεη
    have e2 : |tiltingOpS Cr (fun x ↦ forcingZeta A r x - forcingZeta A t x) y| ≤ ε_ζ := by
      have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
        (continuousOn_tiltingOpS Cr (hζr_c.sub hζt_c)) hy
      rw [Real.norm_eq_abs] at h; exact h.trans (hS_ζ.trans hεζ)
    have e3 : |tiltingOpS Cr (forcingZeta A t) y - tiltingOpS Ct (forcingZeta A t) y| ≤
        opStabilityConst A * forcingSupBound A * |r - t| := by
      have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
        ((continuousOn_tiltingOpS Cr hζt_c).sub (continuousOn_tiltingOpS Ct hζt_c)) hy
      rw [Real.norm_eq_abs] at h
      exact h.trans (hStab_ζ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hζt_sup (opStabilityConst_nonneg A)) (abs_nonneg _)))
    have e4 : |tiltingOpS Cr (fun x ↦ tiltingOpT Cr bt x - tiltingOpT Ct bt x) y| ≤
        opStabilityConst A * M_b * |r - t| := by
      have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
        (continuousOn_tiltingOpS Cr ((continuousOn_tiltingOpT Cr hbt_c).sub hTb_c)) hy
      rw [Real.norm_eq_abs] at h
      exact h.trans (hS_Tb.trans (hStab_bt.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMb (opStabilityConst_nonneg A)) (abs_nonneg _))))
    have e5 : |tiltingOpS Cr (tiltingOpT Ct bt) y - tiltingOpS Ct (tiltingOpT Ct bt) y| ≤
        opStabilityConst A * M_b * |r - t| := by
      have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
        ((continuousOn_tiltingOpS Cr hTb_c).sub (continuousOn_tiltingOpS Ct hTb_c)) hy
      rw [Real.norm_eq_abs] at h
      exact h.trans (hStab_Tb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTb_sup (opStabilityConst_nonneg A)) (abs_nonneg _)))
    have htri := abs_add_le
      ((forcingEta A r y - forcingEta A t y) -
        tiltingOpS Cr (fun x ↦ forcingZeta A r x - forcingZeta A t x) y -
        (tiltingOpS Cr (forcingZeta A t) y - tiltingOpS Ct (forcingZeta A t) y) +
        tiltingOpS Cr (fun x ↦ tiltingOpT Cr bt x - tiltingOpT Ct bt x) y)
      (tiltingOpS Cr (tiltingOpT Ct bt) y - tiltingOpS Ct (tiltingOpT Ct bt) y)
    have htri2 := abs_add_le
      ((forcingEta A r y - forcingEta A t y) -
        tiltingOpS Cr (fun x ↦ forcingZeta A r x - forcingZeta A t x) y -
        (tiltingOpS Cr (forcingZeta A t) y - tiltingOpS Ct (forcingZeta A t) y))
      (tiltingOpS Cr (fun x ↦ tiltingOpT Cr bt x - tiltingOpT Ct bt x) y)
    have htri3 := abs_sub
      ((forcingEta A r y - forcingEta A t y) -
        tiltingOpS Cr (fun x ↦ forcingZeta A r x - forcingZeta A t x) y)
      (tiltingOpS Cr (forcingZeta A t) y - tiltingOpS Ct (forcingZeta A t) y)
    have htri4 := abs_sub (forcingEta A r y - forcingEta A t y)
      (tiltingOpS Cr (fun x ↦ forcingZeta A r x - forcingZeta A t x) y)
    dsimp only [rhs_B]; linarith
  set m : ℝ := ∫ y in A.Ω.carrier, (br y - bt y) * νDensity A r y
  let w : Euclid d → ℝ := fun y ↦ (br y - bt y) - m
  have hw_c : ContinuousOn w A.Ω.carrier := (hbr_c.sub hbt_c).sub continuousOn_const
  obtain ⟨Mw, hMw⟩ := A.Ω.isCompact.exists_bound_of_continuousOn hw_c
  have hνr_c : ContinuousOn (νDensity A r) A.Ω.carrier :=
    (contDiff_one_νDensity A hr).continuous.continuousOn
  have hνt_c : ContinuousOn (νDensity A t) A.Ω.carrier :=
    (contDiff_one_νDensity A ht).continuous.continuousOn
  have hw_cent : ∫ y in A.Ω.carrier, w y * νDensity A r y = 0 := by
    have hi1 : IntegrableOn (fun y ↦ (br y - bt y) * νDensity A r y) A.Ω.carrier volume :=
      ((hbr_c.sub hbt_c).mul hνr_c).integrableOn_compact A.Ω.isCompact
    have hi2 : IntegrableOn (fun y ↦ m * νDensity A r y) A.Ω.carrier volume :=
      (hνr_c.integrableOn_compact A.Ω.isCompact).const_mul m
    rw [show (fun y ↦ w y * νDensity A r y) = fun y ↦ (br y - bt y) * νDensity A r y -
      m * νDensity A r y by ext y; dsimp [w]; ring, setIntegral_sub_eq A.Ω hi1 hi2,
      MeasureTheory.integral_const_mul, νDensity_mass_one A hr, mul_one,
      show ∫ y in A.Ω.carrier, (br y - bt y) * νDensity A r y = m from rfl, sub_self]
  have hST_w : ∀ y ∈ A.Ω.carrier,
      w y - tiltingOpS Cr (tiltingOpT Cr w) y =
        (br y - bt y) - tiltingOpS Cr (tiltingOpT Cr (fun z ↦ br z - bt z)) y := fun y hy ↦ by
    have hbrbt_c : ContinuousOn (fun z ↦ br z - bt z) A.Ω.carrier := hbr_c.sub hbt_c
    have hT_w : ∀ x ∈ A.Ω.carrier,
        tiltingOpT Cr w x = tiltingOpT Cr (fun z ↦ br z - bt z) x - m := fun x hx ↦ by
      have i1 : IntegrableOn (fun z ↦ (br z - bt z) * condYGivenX Cr x z)
          A.Ω.carrier volume :=
        (hbrbt_c.mul (continuousOn_condYGivenX_snd Cr hx)).integrableOn_compact A.Ω.isCompact
      have i2 : IntegrableOn (fun z ↦ m * condYGivenX Cr x z) A.Ω.carrier volume :=
        ((continuousOn_condYGivenX_snd Cr hx).integrableOn_compact A.Ω.isCompact).const_mul m
      rw [tiltingOpT_def, tiltingOpT_def,
        show (fun z ↦ w z * condYGivenX Cr x z) = fun z ↦ (br z - bt z) * condYGivenX Cr x z -
          m * condYGivenX Cr x z by ext z; dsimp [w]; ring,
        setIntegral_sub_eq A.Ω i1 i2, MeasureTheory.integral_const_mul,
        integral_condYGivenX_eq_one Cr hx, mul_one]
    have iS1 : IntegrableOn
        (fun x ↦ tiltingOpT Cr (fun z ↦ br z - bt z) x * condXGivenY Cr x y)
        A.Ω.carrier volume :=
      ((continuousOn_tiltingOpT Cr hbrbt_c).mul
        (continuousOn_condYGivenX_snd Cr.symm hy)).integrableOn_compact A.Ω.isCompact
    have iS2 : IntegrableOn (fun x ↦ m * condXGivenY Cr x y) A.Ω.carrier volume :=
      ((continuousOn_condYGivenX_snd Cr.symm hy).integrableOn_compact A.Ω.isCompact).const_mul m
    have hS_w : tiltingOpS Cr (tiltingOpT Cr w) y =
        tiltingOpS Cr (tiltingOpT Cr (fun z ↦ br z - bt z)) y - m := by
      rw [tiltingOpS_def, tiltingOpS_def,
        setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ by rw [hT_w x hx, sub_mul],
        setIntegral_sub_eq A.Ω iS1 iS2, MeasureTheory.integral_const_mul,
        integral_condXGivenY_eq_one Cr hy, mul_one]
    rw [hS_w]; dsimp [w]; ring
  have hdoeb_w := (doeblin_centered_linfty A hr).2.1 w Mw
    (hw_c.aestronglyMeasurable A.Ω.measurableSet)
    (fun y hy ↦ by rw [← Real.norm_eq_abs]; exact hMw y hy) hw_cent
  have hsup_w_le : supNormOn A.Ω.carrier w ≤
      rhs_B + (1 - doeblinAlpha A) * supNormOn A.Ω.carrier w := by
    refine supNormOn_le_of_forall_le (by
      have := (doeblinAlpha_mem_Ioc A).2; have := supNormOn_nonneg A.Ω.carrier w; positivity)
      fun y hy ↦ ?_
    rw [Real.norm_eq_abs, show w y = (w y - tiltingOpS Cr (tiltingOpT Cr w) y) +
      tiltingOpS Cr (tiltingOpT Cr w) y by ring]
    have h1 : |w y - tiltingOpS Cr (tiltingOpT Cr w) y| ≤ rhs_B := by
      rw [hST_w y hy]
      have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
        ((hbr_c.sub hbt_c).sub (continuousOn_tiltingOpS Cr
          (continuousOn_tiltingOpT Cr (hbr_c.sub hbt_c)))) hy
      rw [Real.norm_eq_abs] at hn; exact hn.trans hpert_sup
    have h2 : |tiltingOpS Cr (tiltingOpT Cr w) y| ≤
        (1 - doeblinAlpha A) * supNormOn A.Ω.carrier w := by
      have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
        (continuousOn_tiltingOpS Cr (continuousOn_tiltingOpT Cr hw_c)) hy
      rw [Real.norm_eq_abs] at hn; exact hn.trans hdoeb_w.2
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hsup_w : supNormOn A.Ω.carrier w ≤ (doeblinAlpha A)⁻¹ * rhs_B := by
    have hmul : doeblinAlpha A * supNormOn A.Ω.carrier w ≤ rhs_B := by linarith
    exact (le_div_iff₀' (doeblinAlpha_pos A)).mpr hmul |>.trans_eq (div_eq_inv_mul _ _)
  have hB : 0 ≤ forcingSupBound A := forcingSupBound_nonneg A
  have hm_abs : |m| ≤ M_b * (forcingSupBound A * Real.exp (forcingSupBound A)) * |r - t| := by
    have hir : IntegrableOn (fun y ↦ br y * νDensity A r y) A.Ω.carrier volume :=
      (hbr_c.mul hνr_c).integrableOn_compact A.Ω.isCompact
    have hit_r : IntegrableOn (fun y ↦ bt y * νDensity A r y) A.Ω.carrier volume :=
      (hbt_c.mul hνr_c).integrableOn_compact A.Ω.isCompact
    have hit_t : IntegrableOn (fun y ↦ bt y * νDensity A t y) A.Ω.carrier volume :=
      (hbt_c.mul hνt_c).integrableOn_compact A.Ω.isCompact
    have hm_eq : m = ∫ y in A.Ω.carrier, bt y * (νDensity A t y - νDensity A r y) := by
      have hm1 : m = (∫ y in A.Ω.carrier, bt y * νDensity A t y) -
          ∫ y in A.Ω.carrier, bt y * νDensity A r y := by
        dsimp [m]
        rw [show (fun y ↦ (br y - bt y) * νDensity A r y) =
          fun y ↦ br y * νDensity A r y - bt y * νDensity A r y by ext y; ring,
          setIntegral_sub_eq A.Ω hir hit_r, hcent_r, zero_sub, hcent_t, zero_sub]
      rw [hm1, ← setIntegral_sub_eq A.Ω hit_t hit_r]
      exact setIntegral_congr_fun A.Ω.measurableSet fun y _ ↦ by ring
    have hrt1 : |r - t| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1, ht.2], by linarith [hr.2, ht.1]⟩
    have hlog_sub (y : Euclid d) (hy : y ∈ A.Ω.carrier) :
        |logνDensity A r y - logνDensity A t y| ≤ forcingSupBound A * |r - t| := by
      simpa [Real.norm_eq_abs] using
        (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun s hs ↦ (hasDerivWithinAt_logνDensity A hs y).hasFDerivWithinAt)
        (fun s hs ↦ (ContinuousLinearMap.opNorm_le_bound _ hB fun u ↦ by
          simpa [Real.norm_eq_abs, abs_mul, mul_comm] using
            mul_le_mul_of_nonneg_right (abs_forcing_le A hs hy).2 (abs_nonneg u))) ht hr
    have hi_diff : IntegrableOn (fun y ↦ bt y * (νDensity A t y - νDensity A r y))
        A.Ω.carrier volume := by
      have heq : (fun y ↦ bt y * (νDensity A t y - νDensity A r y)) =
          fun y ↦ bt y * νDensity A t y - bt y * νDensity A r y := by ext y; ring
      rw [heq]; exact hit_t.sub hit_r
    rw [hm_eq]
    calc |∫ y in A.Ω.carrier, bt y * (νDensity A t y - νDensity A r y)|
        ≤ ∫ y in A.Ω.carrier, |bt y * (νDensity A t y - νDensity A r y)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in A.Ω.carrier,
            (M_b * (forcingSupBound A * Real.exp (forcingSupBound A)) * |r - t|) *
              νDensity A t y := by
          refine setIntegral_mono_on hi_diff.abs
            ((hνt_c.integrableOn_compact A.Ω.isCompact).const_mul _)
            A.Ω.measurableSet fun y hy ↦ ?_
          have hν_fac : νDensity A t y - νDensity A r y =
              νDensity A t y * (1 - Real.exp (logνDensity A r y - logνDensity A t y)) := by
            rw [νDensity_def, νDensity_def, mul_sub, mul_one, ← Real.exp_add]
            congr 2; ring
          have hu : |logνDensity A r y - logνDensity A t y| ≤ forcingSupBound A :=
            (hlog_sub y hy).trans (mul_le_of_le_one_right hB hrt1)
          have hexp : |1 - Real.exp (logνDensity A r y - logνDensity A t y)| ≤
              forcingSupBound A * Real.exp (forcingSupBound A) * |r - t| := by
            rw [abs_sub_comm]
            exact (abs_exp_sub_one_le_ts _).trans ((mul_le_mul (hlog_sub y hy)
              (Real.exp_le_exp.mpr hu) (Real.exp_pos _).le (by positivity)).trans_eq (by ring))
          rw [hν_fac, abs_mul, abs_mul, abs_of_pos (νDensity_pos A t y)]
          calc |bt y| * (νDensity A t y * |1 - Real.exp (logνDensity A r y - logνDensity A t y)|)
              ≤ M_b * (νDensity A t y *
                  (forcingSupBound A * Real.exp (forcingSupBound A) * |r - t|)) :=
                mul_le_mul (hbt_bdd y hy) (mul_le_mul_of_nonneg_left hexp (νDensity_pos A t y).le)
                  (mul_nonneg (νDensity_pos A t y).le (abs_nonneg _)) hMb0
            _ = _ := by ring
      _ = M_b * (forcingSupBound A * Real.exp (forcingSupBound A)) * |r - t| := by
          rw [MeasureTheory.integral_const_mul, νDensity_mass_one A ht, mul_one]
  have hsup_B : supNormOn A.Ω.carrier (fun y ↦ br y - bt y) ≤
      (doeblinAlpha A)⁻¹ * rhs_B +
        M_b * (forcingSupBound A * Real.exp (forcingSupBound A)) * |r - t| := by
    refine supNormOn_le_of_forall_le (by
      have := (doeblinAlpha_pos A).le; positivity) fun y hy ↦ ?_
    rw [Real.norm_eq_abs, show br y - bt y = w y + m by dsimp [w]; ring]
    have hw_y : |w y| ≤ (doeblinAlpha A)⁻¹ * rhs_B := by
      have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hw_c hy
      rw [Real.norm_eq_abs] at hn; exact hn.trans hsup_w
    exact (abs_add_le _ _).trans (add_le_add hw_y hm_abs)
  refine ⟨hsup_B, ?_⟩
  have hTr_diff : supNormOn A.Ω.carrier (tiltingOpT Cr (fun z ↦ br z - bt z)) ≤
      supNormOn A.Ω.carrier (fun z ↦ br z - bt z) :=
    supNormOn_tiltingOpT_le Cr ((hbr_c.sub hbt_c).aestronglyMeasurable A.Ω.measurableSet)
      fun z hz ↦ (abs_sub _ _).trans (add_le_add (by
        have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hbr_c hz
        rw [Real.norm_eq_abs] at h; exact h) (hbt_bdd z hz))
  refine supNormOn_le_of_forall_le (by
    have := opStabilityConst_nonneg A
    have := supNormOn_nonneg A.Ω.carrier (fun y ↦ br y - bt y)
    positivity) fun x hx ↦ ?_
  rw [Real.norm_eq_abs]
  have hA_eq : ar x - at_ x = (forcingZeta A r x - forcingZeta A t x) -
      tiltingOpT Cr (fun z ↦ br z - bt z) x - (tiltingOpT Cr bt x - tiltingOpT Ct bt x) := by
    have i1 := integrable_mul_contOn (hbr_c.aestronglyMeasurable A.Ω.measurableSet)
      (fun z hz ↦ by
        have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact hbr_c hz
        rw [Real.norm_eq_abs] at h; exact h) (continuousOn_condYGivenX_snd Cr hx)
    have i2 := integrable_mul_contOn (hbt_c.aestronglyMeasurable A.Ω.measurableSet) hbt_bdd
      (continuousOn_condYGivenX_snd Cr hx)
    have hT_sub : tiltingOpT Cr (fun z ↦ br z - bt z) x =
        tiltingOpT Cr br x - tiltingOpT Cr bt x := by
      rw [tiltingOpT_def, tiltingOpT_def, tiltingOpT_def, ← setIntegral_sub_eq A.Ω i1 i2]
      exact setIntegral_congr_fun A.Ω.measurableSet fun z _ ↦ by ring
    rw [hT_sub]; linarith [hnormA_r x hx, hnormA_t x hx]
  rw [hA_eq]
  have eζ : |forcingZeta A r x - forcingZeta A t x| ≤ ε_ζ := by
    have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      ((continuousOn_forcingZeta A).comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hz ↦ ⟨hr, hz⟩) |>.sub
        ((continuousOn_forcingZeta A).comp (continuousOn_const.prodMk continuousOn_id)
          (fun _ hz ↦ ⟨ht, hz⟩))) hx
    rw [Real.norm_eq_abs] at h; exact h.trans hεζ
  have eT1 : |tiltingOpT Cr (fun z ↦ br z - bt z) x| ≤
      supNormOn A.Ω.carrier (fun z ↦ br z - bt z) := by
    have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      (continuousOn_tiltingOpT Cr (hbr_c.sub hbt_c)) hx
    rw [Real.norm_eq_abs] at h; exact h.trans hTr_diff
  have eT2 : |tiltingOpT Cr bt x - tiltingOpT Ct bt x| ≤ opStabilityConst A * M_b * |r - t| := by
    have h := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      ((continuousOn_tiltingOpT Cr hbt_c).sub hTb_c) hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (hStab_bt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMb (opStabilityConst_nonneg A)) (abs_nonneg _)))
  have t1 := abs_sub ((forcingZeta A r x - forcingZeta A t x) -
    tiltingOpT Cr (fun z ↦ br z - bt z) x) (tiltingOpT Cr bt x - tiltingOpT Ct bt x)
  have t2 := abs_sub (forcingZeta A r x - forcingZeta A t x) (tiltingOpT Cr (fun z ↦ br z - bt z) x)
  linarith

/-- Uniform temporal continuity modulus of `forcingZeta` and `forcingEta` on `[0, 1] × Ω`. -/
theorem forcing_unif_time_close {d : ℕ} (A : TransferAssumptions d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |r - t| < δ →
      (∀ x ∈ A.Ω.carrier, |forcingZeta A r x - forcingZeta A t x| ≤ ε) ∧
      (∀ y ∈ A.Ω.carrier, |forcingEta A r y - forcingEta A t y| ≤ ε) := by
  have hS : IsCompact (Icc (0 : ℝ) 1 ×ˢ A.Ω.carrier) := isCompact_Icc.prod A.Ω.isCompact
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous (continuousOn_forcingZeta A)) ε hε
  obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous (continuousOn_forcingEta A)) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr t ht hrt ↦ ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · have hdist : dist (r, x) (t, x) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
      exact hrt.trans_le (min_le_left _ _)
    rw [← Real.dist_eq]; exact (huc₁ (r, x) ⟨hr, hx⟩ (t, x) ⟨ht, hx⟩ hdist).le
  · have hdist : dist (r, y) (t, y) < δ₂ := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
      exact hrt.trans_le (min_le_right _ _)
    rw [← Real.dist_eq]; exact (huc₂ (r, y) ⟨hr, hy⟩ (t, y) ⟨ht, hy⟩ hdist).le

/-- Temporal continuity `ContinuousOn (fun t ↦ jointTiltingRate A t z) (Set.Icc 0 1)` for every
`z : Euclid d × Euclid d`. -/
theorem continuousOn_jointTiltingRate_time {d : ℕ} (A : TransferAssumptions d)
    (z : Euclid d × Euclid d) :
    ContinuousOn (fun t ↦ jointTiltingRate A t z) (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  set M_b : ℝ := 2 * forcingSupBound A / doeblinAlpha A
  have hB : 0 ≤ forcingSupBound A := forcingSupBound_nonneg A
  have hα : 0 < doeblinAlpha A := doeblinAlpha_pos A
  have hMb0 : 0 ≤ M_b := div_nonneg (mul_nonneg zero_le_two hB) hα.le
  set K_t : ℝ := (doeblinAlpha A)⁻¹ * (opStabilityConst A * forcingSupBound A +
    2 * opStabilityConst A * M_b) + M_b * (forcingSupBound A * Real.exp (forcingSupBound A)) +
    opStabilityConst A * M_b +
    (doeblinAlpha A)⁻¹ * (opStabilityConst A * forcingSupBound A +
      2 * opStabilityConst A * M_b) + M_b * (forcingSupBound A * Real.exp (forcingSupBound A))
  have hKt0 : 0 ≤ K_t := by have := opStabilityConst_nonneg A; positivity
  set C_f : ℝ := 1 + 4 * (doeblinAlpha A)⁻¹
  have hCf0 : 0 < C_f := by positivity
  obtain ⟨δ₁, hδ₁, huc⟩ := forcing_unif_time_close A (ε := ε / (2 * C_f)) (by positivity)
  set δ := min δ₁ (ε / (2 * (K_t + 1)))
  refine ⟨δ, lt_min hδ₁ (by positivity), fun r hr hdr ↦ ?_⟩
  rw [Real.dist_eq] at hdr ⊢
  have hr₁ : |r - t₀| < δ₁ := hdr.trans_le (min_le_left _ _)
  have hr₂ : |r - t₀| < ε / (2 * (K_t + 1)) := hdr.trans_le (min_le_right _ _)
  have hdiff := tiltingRate_diff_bound A hr ht₀ (tiltingRateB_supNormOn_le_div_alpha A ht₀)
    (ε_ζ := ε / (2 * C_f)) (ε_η := ε / (2 * C_f))
    (supNormOn_le_of_forall_le (by positivity) fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact (huc r hr t₀ ht₀ hr₁).1 x hx)
    (supNormOn_le_of_forall_le (by positivity) fun y hy ↦ by
      rw [Real.norm_eq_abs]; exact (huc r hr t₀ ht₀ hr₁).2 y hy)
  set px := (projCarrier A.Ω z.1 : Euclid d); set py := (projCarrier A.Ω z.2 : Euclid d)
  have hpx : px ∈ A.Ω.carrier := (projCarrier A.Ω z.1).2
  have hpy : py ∈ A.Ω.carrier := (projCarrier A.Ω z.2).2
  have ha_sub : |tiltingRateA A r z.1 - tiltingRateA A t₀ z.1| ≤
      supNormOn A.Ω.carrier (fun x ↦ tiltingRateA A r x - tiltingRateA A t₀ x) := by
    rw [← tiltingRateA_projCarrier A r z.1, ← tiltingRateA_projCarrier A t₀ z.1]
    have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      ((continuous_tiltingRateA A r).sub (continuous_tiltingRateA A t₀)).continuousOn hpx
    rwa [Real.norm_eq_abs] at hn
  have hb_sub : |tiltingRateB A r z.2 - tiltingRateB A t₀ z.2| ≤
      supNormOn A.Ω.carrier (fun y ↦ tiltingRateB A r y - tiltingRateB A t₀ y) := by
    rw [← tiltingRateB_projCarrier A r z.2, ← tiltingRateB_projCarrier A t₀ z.2]
    have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      ((continuous_tiltingRateB A r).sub (continuous_tiltingRateB A t₀)).continuousOn hpy
    rwa [Real.norm_eq_abs] at hn
  have hcomb : |jointTiltingRate A r z - jointTiltingRate A t₀ z| ≤
      C_f * (ε / (2 * C_f)) + K_t * |r - t₀| := by
    rw [jointTiltingRate_apply, jointTiltingRate_apply,
      show (tiltingRateA A r z.1 + tiltingRateB A r z.2) -
        (tiltingRateA A t₀ z.1 + tiltingRateB A t₀ z.2) =
        (tiltingRateA A r z.1 - tiltingRateA A t₀ z.1) +
        (tiltingRateB A r z.2 - tiltingRateB A t₀ z.2) by ring]
    have hB_le := hdiff.1
    have hA_le := hdiff.2
    have htri := abs_add_le (tiltingRateA A r z.1 - tiltingRateA A t₀ z.1)
      (tiltingRateB A r z.2 - tiltingRateB A t₀ z.2)
    dsimp only [C_f, K_t, M_b] at hB_le hA_le ⊢
    linarith [hA_le, hB_le, ha_sub, hb_sub, htri]
  have hKlt : K_t * |r - t₀| < ε / 2 := by
    calc K_t * |r - t₀| ≤ (K_t + 1) * |r - t₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (K_t + 1) * (ε / (2 * (K_t + 1))) := mul_lt_mul_of_pos_left hr₂ (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : 0 < K_t + 1).ne']
  have h1 : C_f * (ε / (2 * C_f)) = ε / 2 := by field_simp [hCf0.ne']
  linarith

/-! ### 2. Temporal `L^∞` stability and joint spatiotemporal Lipschitz regularity -/

/-- Explicit temporal Lipschitz constant `L_ab(A, L_force)` from Proposition `prop:ab_stability`,
depending only on `doeblinAlpha A`, `opStabilityConst A`, `forcingSupBound A`, and `L_force`. -/
def abStabilityConst {d : ℕ} (A : TransferAssumptions d) (L_force : ℝ) : ℝ :=
  let M_b := 2 * forcingSupBound A / doeblinAlpha A
  let L_b := (doeblinAlpha A)⁻¹ * (L_force + opStabilityConst A * forcingSupBound A +
    2 * opStabilityConst A * M_b) + M_b * (forcingSupBound A * Real.exp (forcingSupBound A))
  (L_force + opStabilityConst A * M_b) + 2 * L_b

/-- Unfolding identity for `abStabilityConst`. -/
theorem abStabilityConst_def {d : ℕ} (A : TransferAssumptions d) (L_force : ℝ) :
    abStabilityConst A L_force =
      (L_force + opStabilityConst A * (2 * forcingSupBound A / doeblinAlpha A)) +
        2 * ((doeblinAlpha A)⁻¹ * (L_force + opStabilityConst A * forcingSupBound A +
          2 * opStabilityConst A * (2 * forcingSupBound A / doeblinAlpha A)) +
          (2 * forcingSupBound A / doeblinAlpha A) *
            (forcingSupBound A * Real.exp (forcingSupBound A))) := by rfl

/-- Nonnegativity of `abStabilityConst A L_force` when `0 ≤ L_force`. -/
theorem abStabilityConst_nonneg {d : ℕ} (A : TransferAssumptions d) {L_force : ℝ}
    (hLf : 0 ≤ L_force) : 0 ≤ abStabilityConst A L_force := by
  rw [abStabilityConst_def]
  have := forcingSupBound_nonneg A
  have := doeblinAlpha_pos A
  have := opStabilityConst_nonneg A
  positivity

/-- Uniform `L^∞` bound on `tiltingRateA A t` for `t ∈ [0, 1]`. -/
theorem tiltingRateA_supNormOn_le {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    supNormOn A.Ω.carrier (tiltingRateA A t) ≤
      forcingSupBound A + 2 * forcingSupBound A / doeblinAlpha A := by
  obtain ⟨-, hnormA, -⟩ := tiltingRate_solves_normal_eq A ht
  set C := eotPositiveCoupling A ht
  have hb_c : ContinuousOn (tiltingRateB A t) A.Ω.carrier :=
    (continuous_tiltingRateB A t).continuousOn
  obtain ⟨Mb, hMb⟩ := A.Ω.isCompact.exists_bound_of_continuousOn hb_c
  have hTb : supNormOn A.Ω.carrier (tiltingOpT C (tiltingRateB A t)) ≤
      2 * forcingSupBound A / doeblinAlpha A :=
    (supNormOn_tiltingOpT_le C (hb_c.aestronglyMeasurable A.Ω.measurableSet) fun y hy ↦ by
      rw [← Real.norm_eq_abs]; exact hMb y hy).trans (tiltingRateB_supNormOn_le_div_alpha A ht)
  have hB := forcingSupBound_nonneg A
  have hα := doeblinAlpha_pos A
  refine supNormOn_le_of_forall_le (by positivity) fun x hx ↦ ?_
  rw [Real.norm_eq_abs, show tiltingRateA A t x =
    forcingZeta A t x - tiltingOpT C (tiltingRateB A t) x by linarith [hnormA x hx]]
  have hTb_x :
      |tiltingOpT C (tiltingRateB A t) x| ≤ 2 * forcingSupBound A / doeblinAlpha A := by
    have hn := norm_le_supNormOn_of_continuousOn A.Ω.isCompact (continuousOn_tiltingOpT C hb_c) hx
    rw [Real.norm_eq_abs] at hn; exact hn.trans hTb
  exact (abs_sub _ _).trans (add_le_add (abs_forcing_le A ht hx).1 hTb_x)

/-- **Temporal `L^∞` Lipschitz stability of `(a_t, b_t)`** (`prop:ab_stability`): under
`TransferAssumptions` and `HasLipschitzDivGrad A.vel`,
`supNormOn A.Ω.carrier (a_r - a_t) + supNormOn A.Ω.carrier (b_r - b_t) ≤ L_ab * |r - t|` for all
`r, t ∈ [0, 1]`. -/
theorem ab_stability {d : ℕ} (A : TransferAssumptions d) (hdiv : HasLipschitzDivGrad A.vel) :
    ∃ L_ab : ℝ, 0 ≤ L_ab ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      supNormOn A.Ω.carrier (fun x ↦ tiltingRateA A r x - tiltingRateA A t x) +
        supNormOn A.Ω.carrier (fun y ↦ tiltingRateB A r y - tiltingRateB A t y) ≤
        L_ab * |r - t| := by
  obtain ⟨C_force, L_force, -, hLf0, -, hfl⟩ := forcing_regularity A hdiv
  refine ⟨abStabilityConst A L_force, abStabilityConst_nonneg A hLf0, fun r hr t ht ↦ ?_⟩
  set ε_ζ := supNormOn A.Ω.carrier (fun x ↦ forcingZeta A r x - forcingZeta A t x)
  set ε_η := supNormOn A.Ω.carrier (fun y ↦ forcingEta A r y - forcingEta A t y)
  have hdiff := tiltingRate_diff_bound A hr ht (tiltingRateB_supNormOn_le_div_alpha A ht)
    (ε_ζ := ε_ζ) (ε_η := ε_η) le_rfl le_rfl
  have hadd : ε_ζ + ε_η ≤ L_force * |r - t| := hfl r hr t ht
  have hεζ_le : ε_ζ ≤ L_force * |r - t| :=
    le_trans (le_add_of_nonneg_right (supNormOn_nonneg _ _)) hadd
  have hB := hdiff.1
  have hA := hdiff.2
  have hα_inv : 0 ≤ (doeblinAlpha A)⁻¹ := (inv_pos.mpr (doeblinAlpha_pos A)).le
  have h1 : (doeblinAlpha A)⁻¹ * (ε_η + ε_ζ) ≤ (doeblinAlpha A)⁻¹ * (L_force * |r - t|) :=
    mul_le_mul_of_nonneg_left (by rw [add_comm]; exact hadd) hα_inv
  rw [abStabilityConst_def]
  linarith

private lemma tiltingRate_kernel_spatial_bound {d : ℕ} (A : TransferAssumptions d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {L_force : ℝ}
    (hLsp : ∀ x ∈ A.Ω.carrier, ∀ y ∈ A.Ω.carrier,
      |forcingZeta A t x - forcingZeta A t y| ≤ L_force * ‖x - y‖ ∧
      |forcingEta A t x - forcingEta A t y| ≤ L_force * ‖x - y‖) :
    let K_T := 2 * A.ref.C_OT * Real.exp (2 * A.ref.C_OT * A.Ω.diam)
    let M_b := 2 * forcingSupBound A / doeblinAlpha A
    let M_a := forcingSupBound A + M_b
    (∀ x₁ ∈ A.Ω.carrier, ∀ x₂ ∈ A.Ω.carrier,
      |tiltingRateA A t x₁ - tiltingRateA A t x₂| ≤ (L_force + K_T * M_b) * ‖x₁ - x₂‖) ∧
    (∀ y₁ ∈ A.Ω.carrier, ∀ y₂ ∈ A.Ω.carrier,
      |tiltingRateB A t y₁ - tiltingRateB A t y₂| ≤ (L_force + K_T * M_a) * ‖y₁ - y₂‖) := by
  intro K_T M_b M_a
  obtain ⟨-, hnormA, hnormB⟩ := tiltingRate_solves_normal_eq A ht
  set C := eotPositiveCoupling A ht
  have hb_c : ContinuousOn (tiltingRateB A t) A.Ω.carrier :=
    (continuous_tiltingRateB A t).continuousOn
  have ha_c : ContinuousOn (tiltingRateA A t) A.Ω.carrier :=
    (continuous_tiltingRateA A t).continuousOn
  obtain ⟨Mb, hMb⟩ := A.Ω.isCompact.exists_bound_of_continuousOn hb_c
  obtain ⟨Ma, hMa⟩ := A.Ω.isCompact.exists_bound_of_continuousOn ha_c
  have hMb_le : supNormOn A.Ω.carrier (tiltingRateB A t) ≤ M_b :=
    tiltingRateB_supNormOn_le_div_alpha A ht
  have hMa_le : supNormOn A.Ω.carrier (tiltingRateA A t) ≤ M_a :=
    tiltingRateA_supNormOn_le A ht
  have hK_cont : ∀ x ∈ A.Ω.carrier, ContinuousOn (fun (_ : Euclid d) ↦ (1 : ℝ)) A.Ω.carrier :=
    fun _ _ ↦ continuousOn_const
  have hK_pos : ∀ x ∈ A.Ω.carrier, ∀ y ∈ A.Ω.carrier, (0 : ℝ) < 1 := fun _ _ _ _ ↦ one_pos
  obtain ⟨x₀, hx₀⟩ := A.Ω.nonempty
  have hCOT0 : 0 ≤ A.ref.C_OT := A.ref.hC_OT_nonneg
  have hKT_op (x₁ x₂ : Euclid d) (hx₁ : x₁ ∈ A.Ω.carrier) (hx₂ : x₂ ∈ A.Ω.carrier) :
      2 * (A.ref.C_OT * ‖x₁ - x₂‖) * Real.exp (2 * (A.ref.C_OT * ‖x₁ - x₂‖)) ≤
        K_T * ‖x₁ - x₂‖ := by
    have hdist : ‖x₁ - x₂‖ ≤ A.Ω.diam := by
      rw [← dist_eq_norm]; exact A.Ω.dist_le_diam hx₁ hx₂
    have hexp : Real.exp (2 * (A.ref.C_OT * ‖x₁ - x₂‖)) ≤
        Real.exp (2 * A.ref.C_OT * A.Ω.diam) :=
      Real.exp_le_exp.mpr
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hdist (by positivity))
    calc 2 * (A.ref.C_OT * ‖x₁ - x₂‖) * Real.exp (2 * (A.ref.C_OT * ‖x₁ - x₂‖))
        ≤ 2 * (A.ref.C_OT * ‖x₁ - x₂‖) * Real.exp (2 * A.ref.C_OT * A.Ω.diam) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = K_T * ‖x₁ - x₂‖ := by dsimp only [K_T]; ring
  have hKT0 : 0 ≤ K_T := by dsimp only [K_T]; positivity
  refine ⟨fun x₁ hx₁ x₂ hx₂ ↦ ?_, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  · have hT_eq (x : Euclid d) (hx : x ∈ A.Ω.carrier) :
        tiltingOpT C (tiltingRateB A t) x =
          ∫ y in A.Ω.carrier, tiltingRateB A t y *
            (1 * Real.exp (Real.log (A.ref.π0Density (x, projCarrier A.Ω y)) +
              relPotPsi A t y) /
            ∫ z in A.Ω.carrier, 1 * Real.exp
              (Real.log (A.ref.π0Density (x, projCarrier A.Ω z)) + relPotPsi A t z)) := by
      have hden_eq : ∫ z in A.Ω.carrier, 1 * Real.exp
          (Real.log (A.ref.π0Density (x, projCarrier A.Ω z)) + relPotPsi A t z) =
          Real.exp (-relPotPhi A t x) * μDensity A t x := by
        have hI : ∫ z in A.Ω.carrier, A.ref.π0Density (x, z) * Real.exp (relPotPsi A t z) =
            Real.exp (-relPotPhi A t x) *
              ∫ z in A.Ω.carrier, eotCouplingDensity A t (x, z) := by
          rw [← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun A.Ω.measurableSet fun z _ ↦ ?_
          rw [eotCouplingDensity_apply, Real.exp_add]
          calc A.ref.π0Density (x, z) * Real.exp (relPotPsi A t z)
              = Real.exp (-relPotPhi A t x) * (Real.exp (relPotPhi A t x) *
                  (A.ref.π0Density (x, z) * Real.exp (relPotPsi A t z))) := by
                rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            _ = _ := by ring
        rw [← eotCouplingDensity_marginal_fst A ht hx, ← hI]
        refine setIntegral_congr_fun A.Ω.measurableSet fun z hz ↦ ?_
        rw [one_mul, Real.exp_add, projCarrier_eq_self_stab A.Ω hz,
          Real.exp_log (A.ref.π0_pos x hx z hz)]
      rw [tiltingOpT_def]
      refine setIntegral_congr_fun A.Ω.measurableSet fun y hy ↦ ?_
      rw [condYGivenX_def, eotPositiveCoupling_π, eotPositiveCoupling_μ, hden_eq, one_mul,
        Real.exp_add, projCarrier_eq_self_stab A.Ω hy, Real.exp_log (A.ref.π0_pos x hx y hy),
        eotCouplingDensity_apply, Real.exp_add, Real.exp_neg]
      have hexp_ne : Real.exp (relPotPhi A t x) ≠ 0 := (Real.exp_pos _).ne'
      have hμ_ne : μDensity A t x ≠ 0 := (μDensity_pos A t x).ne'
      congr 1; field_simp [hexp_ne, hμ_ne]
    have hw_cont (x : Euclid d) (hx : x ∈ A.Ω.carrier) :
        Continuous (fun y ↦ Real.log (A.ref.π0Density (x, projCarrier A.Ω y)) +
          relPotPsi A t y) := by
      have hπ_c : Continuous (fun y ↦ A.ref.π0Density (x, (projCarrier A.Ω y : Euclid d))) :=
        A.ref.continuousOn_π0.comp_continuous (continuous_const.prodMk
          (lipschitzWith_projCarrier A.Ω).continuous)
          fun y ↦ ⟨hx, (projCarrier A.Ω y).2⟩
      exact (hπ_c.log fun y ↦ (A.ref.π0_pos x hx _ (projCarrier A.Ω y).2).ne').add
        (continuous_relPotPsi A t)
    have hT_bd := tilting_kernel_diff_bound A.Ω hK_cont hK_pos (hw_cont x₁ hx₁) (hw_cont x₂ hx₂)
      (hb_c.aestronglyMeasurable A.Ω.measurableSet)
      (fun y hy ↦ by rw [← Real.norm_eq_abs]; exact hMb y hy)
      (mul_nonneg hCOT0 (norm_nonneg _))
      (fun y hy ↦ by
        rw [projCarrier_eq_self_stab A.Ω hy]
        have hsub : (Real.log (A.ref.π0Density (x₁, y)) + relPotPsi A t y) -
            (Real.log (A.ref.π0Density (x₂, y)) + relPotPsi A t y) =
            Real.log (A.ref.π0Density (x₁, y)) - Real.log (A.ref.π0Density (x₂, y)) := by ring
        rw [hsub]
        have hlip := A.ref.abs_log_π0_sub_le (z₁ := (x₁, y)) (z₂ := (x₂, y)) ⟨hx₁, hy⟩ ⟨hx₂, hy⟩
        simpa [Prod.dist_eq, dist_eq_norm] using hlip)
      (hKT_op x₁ x₂ hx₁ hx₂) hx₀
    rw [← hT_eq x₁ hx₁, ← hT_eq x₂ hx₂] at hT_bd
    have hT_le : |tiltingOpT C (tiltingRateB A t) x₁ - tiltingOpT C (tiltingRateB A t) x₂| ≤
        K_T * M_b * ‖x₁ - x₂‖ :=
      hT_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMb_le hKT0) (norm_nonneg _))
    rw [show tiltingRateA A t x₁ - tiltingRateA A t x₂ =
      (forcingZeta A t x₁ - forcingZeta A t x₂) -
      (tiltingOpT C (tiltingRateB A t) x₁ - tiltingOpT C (tiltingRateB A t) x₂) by
        linarith [hnormA x₁ hx₁, hnormA x₂ hx₂]]
    exact (abs_sub _ _).trans ((add_le_add (hLsp x₁ hx₁ x₂ hx₂).1 hT_le).trans_eq (by ring))
  · have hS_eq (y : Euclid d) (hy : y ∈ A.Ω.carrier) :
        tiltingOpS C (tiltingRateA A t) y =
          ∫ x in A.Ω.carrier, tiltingRateA A t x *
            (1 * Real.exp (Real.log (A.ref.π0Density (projCarrier A.Ω x, y)) +
              relPotPhi A t x) /
            ∫ z in A.Ω.carrier, 1 * Real.exp
              (Real.log (A.ref.π0Density (projCarrier A.Ω z, y)) + relPotPhi A t z)) := by
      have hden_eq : ∫ z in A.Ω.carrier, 1 * Real.exp
          (Real.log (A.ref.π0Density (projCarrier A.Ω z, y)) + relPotPhi A t z) =
          Real.exp (-relPotPsi A t y) * νDensity A t y := by
        have hI : ∫ z in A.Ω.carrier, A.ref.π0Density (z, y) * Real.exp (relPotPhi A t z) =
            Real.exp (-relPotPsi A t y) *
              ∫ z in A.Ω.carrier, eotCouplingDensity A t (z, y) := by
          rw [← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun A.Ω.measurableSet fun z _ ↦ ?_
          rw [eotCouplingDensity_apply, Real.exp_add]
          calc A.ref.π0Density (z, y) * Real.exp (relPotPhi A t z)
              = Real.exp (-relPotPsi A t y) * (Real.exp (relPotPsi A t y) *
                  (A.ref.π0Density (z, y) * Real.exp (relPotPhi A t z))) := by
                rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            _ = _ := by ring
        rw [← eotCouplingDensity_marginal_snd A ht hy, ← hI]
        refine setIntegral_congr_fun A.Ω.measurableSet fun z hz ↦ ?_
        rw [one_mul, Real.exp_add, projCarrier_eq_self_stab A.Ω hz,
          Real.exp_log (A.ref.π0_pos z hz y hy)]
      rw [tiltingOpS_def]
      refine setIntegral_congr_fun A.Ω.measurableSet fun x hx ↦ ?_
      rw [condXGivenY_def, eotPositiveCoupling_π, eotPositiveCoupling_ν, hden_eq, one_mul,
        Real.exp_add, projCarrier_eq_self_stab A.Ω hx, Real.exp_log (A.ref.π0_pos x hx y hy),
        eotCouplingDensity_apply, Real.exp_add, Real.exp_neg]
      have hexp_ne : Real.exp (relPotPsi A t y) ≠ 0 := (Real.exp_pos _).ne'
      have hν_ne : νDensity A t y ≠ 0 := (νDensity_pos A t y).ne'
      congr 1; field_simp [hexp_ne, hν_ne]
    have hw_cont (y : Euclid d) (hy : y ∈ A.Ω.carrier) :
        Continuous (fun x ↦ Real.log (A.ref.π0Density (projCarrier A.Ω x, y)) +
          relPotPhi A t x) := by
      have hπ_c : Continuous (fun x ↦ A.ref.π0Density ((projCarrier A.Ω x : Euclid d), y)) :=
        A.ref.continuousOn_π0.comp_continuous
          ((lipschitzWith_projCarrier A.Ω).continuous.prodMk continuous_const)
          fun x ↦ ⟨(projCarrier A.Ω x).2, hy⟩
      exact (hπ_c.log fun x ↦ (A.ref.π0_pos _ (projCarrier A.Ω x).2 y hy).ne').add
        (continuous_relPotPhi A t)
    have hS_bd := tilting_kernel_diff_bound A.Ω hK_cont hK_pos (hw_cont y₁ hy₁) (hw_cont y₂ hy₂)
      (ha_c.aestronglyMeasurable A.Ω.measurableSet)
      (fun x hx ↦ by rw [← Real.norm_eq_abs]; exact hMa x hx)
      (mul_nonneg hCOT0 (norm_nonneg _))
      (fun x hx ↦ by
        rw [projCarrier_eq_self_stab A.Ω hx]
        have hsub : (Real.log (A.ref.π0Density (x, y₁)) + relPotPhi A t x) -
            (Real.log (A.ref.π0Density (x, y₂)) + relPotPhi A t x) =
            Real.log (A.ref.π0Density (x, y₁)) - Real.log (A.ref.π0Density (x, y₂)) := by ring
        rw [hsub]
        have hlip := A.ref.abs_log_π0_sub_le (z₁ := (x, y₁)) (z₂ := (x, y₂)) ⟨hx, hy₁⟩ ⟨hx, hy₂⟩
        simpa [Prod.dist_eq, dist_eq_norm] using hlip)
      (hKT_op y₁ y₂ hy₁ hy₂) hx₀
    rw [← hS_eq y₁ hy₁, ← hS_eq y₂ hy₂] at hS_bd
    have hS_le : |tiltingOpS C (tiltingRateA A t) y₁ - tiltingOpS C (tiltingRateA A t) y₂| ≤
        K_T * M_a * ‖y₁ - y₂‖ :=
      hS_bd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMa_le hKT0) (norm_nonneg _))
    rw [show tiltingRateB A t y₁ - tiltingRateB A t y₂ =
      (forcingEta A t y₁ - forcingEta A t y₂) -
      (tiltingOpS C (tiltingRateA A t) y₁ - tiltingOpS C (tiltingRateA A t) y₂) by
        linarith [hnormB y₁ hy₁, hnormB y₂ hy₂]]
    exact (abs_sub _ _).trans ((add_le_add (hLsp y₁ hy₁ y₂ hy₂).2 hS_le).trans_eq (by ring))

/-- **Joint spatiotemporal Lipschitz regularity of `jointTiltingRate`** (`cor:F_regularity`):
under `TransferAssumptions` and `HasLipschitzDivGrad A.vel`:
1. `F_t` is uniformly `L^∞`-Lipschitz in time:
   `supNormOn (A.Ω.carrier ×ˢ A.Ω.carrier) (F_r - F_t) ≤ L_ab * |r - t|` for `r, t ∈ [0, 1]`.
2. `F_t` is uniformly spatially Lipschitz on `A.Ω.carrier ×ˢ A.Ω.carrier` for `t ∈ [0, 1]`. -/
theorem joint_tilting_rate_regularity {d : ℕ} (A : TransferAssumptions d)
    (hdiv : HasLipschitzDivGrad A.vel) :
    (∃ L_ab : ℝ, 0 ≤ L_ab ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      supNormOn (A.Ω.carrier ×ˢ A.Ω.carrier)
        (fun z ↦ jointTiltingRate A r z - jointTiltingRate A t z) ≤ L_ab * |r - t|) ∧
    (∃ L_X : ℝ, 0 ≤ L_X ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∀ z₁ ∈ A.Ω.carrier ×ˢ A.Ω.carrier, ∀ z₂ ∈ A.Ω.carrier ×ˢ A.Ω.carrier,
        |jointTiltingRate A t z₁ - jointTiltingRate A t z₂| ≤ L_X * dist z₁ z₂) ∧
      lipConstOn (A.Ω.carrier ×ˢ A.Ω.carrier) (jointTiltingRate A t) ≤ L_X) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L_ab, hLab0, hLab⟩ := ab_stability A hdiv
    refine ⟨L_ab, hLab0, fun r hr t ht ↦ ?_⟩
    refine supNormOn_le_of_forall_le (mul_nonneg hLab0 (abs_nonneg _)) fun z hz ↦ ?_
    rw [Real.norm_eq_abs, jointTiltingRate_apply, jointTiltingRate_apply,
      show (tiltingRateA A r z.1 + tiltingRateB A r z.2) -
        (tiltingRateA A t z.1 + tiltingRateB A t z.2) =
        (tiltingRateA A r z.1 - tiltingRateA A t z.1) +
        (tiltingRateB A r z.2 - tiltingRateB A t z.2) by ring]
    have ha := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      ((continuous_tiltingRateA A r).sub (continuous_tiltingRateA A t)).continuousOn hz.1
    have hb := norm_le_supNormOn_of_continuousOn A.Ω.isCompact
      ((continuous_tiltingRateB A r).sub (continuous_tiltingRateB A t)).continuousOn hz.2
    rw [Real.norm_eq_abs] at ha hb
    exact (abs_add_le _ _).trans ((add_le_add ha hb).trans (hLab r hr t ht))
  · obtain ⟨L_sp, hLsp0, hsp⟩ := forcing_spatial_lipschitz A hdiv
    set K_T := 2 * A.ref.C_OT * Real.exp (2 * A.ref.C_OT * A.Ω.diam)
    set M_b := 2 * forcingSupBound A / doeblinAlpha A
    set M_a := forcingSupBound A + M_b
    set L_X := (L_sp + K_T * M_b) + (L_sp + K_T * M_a)
    have hCOT0 := A.ref.hC_OT_nonneg
    have hB := forcingSupBound_nonneg A
    have hα := doeblinAlpha_pos A
    have hLX0 : 0 ≤ L_X := by dsimp only [L_X, M_a, M_b, K_T]; positivity
    refine ⟨L_X, hLX0, fun t ht ↦ ?_⟩
    have hpt :
        ∀ z₁ ∈ A.Ω.carrier ×ˢ A.Ω.carrier, ∀ z₂ ∈ A.Ω.carrier ×ˢ A.Ω.carrier,
          |jointTiltingRate A t z₁ - jointTiltingRate A t z₂| ≤ L_X * dist z₁ z₂ := by
      intro z₁ hz₁ z₂ hz₂
      have hsp_ab := tiltingRate_kernel_spatial_bound A ht (hsp t ht)
      have ha_lip := (hsp_ab.1 z₁.1 hz₁.1 z₂.1 hz₂.1)
      have hb_lip := (hsp_ab.2 z₁.2 hz₁.2 z₂.2 hz₂.2)
      have hd1 : ‖z₁.1 - z₂.1‖ ≤ dist z₁ z₂ := by
        rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
      have hd2 : ‖z₁.2 - z₂.2‖ ≤ dist z₁ z₂ := by
        rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
      have hLa0 : 0 ≤ L_sp + K_T * M_b := by dsimp only [M_b, K_T]; positivity
      have hLb0 : 0 ≤ L_sp + K_T * M_a := by dsimp only [M_a, M_b, K_T]; positivity
      rw [jointTiltingRate_apply, jointTiltingRate_apply,
        show (tiltingRateA A t z₁.1 + tiltingRateB A t z₁.2) -
          (tiltingRateA A t z₂.1 + tiltingRateB A t z₂.2) =
          (tiltingRateA A t z₁.1 - tiltingRateA A t z₂.1) +
          (tiltingRateB A t z₁.2 - tiltingRateB A t z₂.2) by ring]
      calc |tiltingRateA A t z₁.1 - tiltingRateA A t z₂.1 +
            (tiltingRateB A t z₁.2 - tiltingRateB A t z₂.2)|
          ≤ |tiltingRateA A t z₁.1 - tiltingRateA A t z₂.1| +
              |tiltingRateB A t z₁.2 - tiltingRateB A t z₂.2| := abs_add_le _ _
        _ ≤ (L_sp + K_T * M_b) * ‖z₁.1 - z₂.1‖ + (L_sp + K_T * M_a) * ‖z₁.2 - z₂.2‖ :=
            add_le_add ha_lip hb_lip
        _ ≤ (L_sp + K_T * M_b) * dist z₁ z₂ +
              (L_sp + K_T * M_a) * dist z₁ z₂ :=
            add_le_add (mul_le_mul_of_nonneg_left hd1 hLa0) (mul_le_mul_of_nonneg_left hd2 hLb0)
        _ = L_X * dist z₁ z₂ := by dsimp only [L_X]; ring
    exact ⟨hpt, (bddAbove_and_lipConstOn_le hLX0 fun z₁ hz₁ z₂ hz₂ ↦ by
      simpa only [Real.dist_eq] using hpt z₁ hz₁ z₂ hz₂).2⟩

end Papers.arxiv_2605_11944
