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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_29181.ConstitutiveError

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite-Penalty IHT Convergence and Section 7 Log-ODE Formulation

Asymptotic and uniform `O(P⁻¹)` / `O(P⁻²)` finite-penalty IHT density, energy, stress, and
`H¹₀`/`L^∞` minimizer displacement convergence bounds, Section 7 log-ODE penalty formulation
(`arXiv:2605.29181v2`, Appendix `\ref{app:constitutive_error}`), and
joint non-vacuity witnesses under standard Lean axioms. Source correspondence: `main.tex`
Section 7 and Appendix `\ref{app:constitutive_error}`. Formalization notes: None.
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
private lemma sq_lt_one_of_abs_lt {y : ℝ} (h : |y| < 1) : y ^ 2 < 1 := by
  rw [← sq_abs]; nlinarith [abs_nonneg y]
private lemma hasDerivAt_of_contDiff {a b x : ℝ} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hx : x ∈ Ioo a b) : HasDerivAt u (deriv u x) x :=
  have h := (hu.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  h.deriv ▸ h
private lemma ae_derivWithin_eq {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    ∀ᵐ x ∂volume, x ∈ uIoc a b → derivWithin u (Icc a b) x = deriv u x :=
  (ae_ne b).mono fun x hxb hx ↦ by
    rw [uIoc_of_le hab.le] at hx
    have h := (hu.differentiableOn one_ne_zero x
      (Ioc_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 (hx.2.lt_of_ne hxb))
    rw [← h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x (Ioc_subset_Icc_self hx)), h.deriv]
private lemma deriv_eq_derivWithin_Ioo {L : ℝ} (hL : 0 < L) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc 0 L)) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    deriv u x = derivWithin u (Icc 0 L) x :=
  ((hasDerivAt_of_contDiff hu hx).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hL x (Ioo_subset_Icc_self hx))).symm
private lemma integral_deriv_of_contDiff {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    IntervalIntegrable (deriv u) volume a b ∧ (∫ x in a..b, deriv u x) = u b - u a := by
  rcases hab.eq_or_lt with rfl | hlt; · simp
  have hi := ((hu.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).intervalIntegrable_of_Icc
    (μ := volume) hab).congr_ae
      (ae_restrict_iff' measurableSet_uIoc |>.mpr (ae_derivWithin_eq hlt hu))
  exact ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hu.continuousOn
    (fun _ hx ↦ hasDerivAt_of_contDiff hu hx) hi⟩
private lemma intervalIntegrable_deriv_sq {a b : ℝ} (hab : a ≤ b) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc a b)) :
    IntervalIntegrable (fun s ↦ (deriv v s) ^ 2) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt; · exact IntervalIntegrable.refl
  exact (((hv.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).pow
    2).intervalIntegrable_of_Icc hab).congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mpr
    ((ae_derivWithin_eq hlt hv).mono fun _ hs hm ↦ congrArg (· ^ 2) (hs hm)))
private lemma intervalIntegrable_comp_deriv {a b c : ℝ} (hab : a ≤ b) {u F : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hF : ContinuousOn F (Ici c))
    (hstr : ∀ x ∈ Ioo a b, c ≤ deriv u x) :
    IntervalIntegrable (fun x ↦ F (deriv u x)) volume a b := by
  rcases hab.eq_or_lt with rfl | hlt; · exact IntervalIntegrable.refl
  have hud := uniqueDiffOn_Icc hlt; have hdc := hu.continuousOn_derivWithin hud le_rfl
  refine ((hF.comp hdc fun x hx ↦
    have : (𝓝[Ioo a b] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hlt.ne]; exact hx)
    (isClosed_Ici (a := c)).mem_of_tendsto ((hdc x hx).tendsto.mono_left
      (nhdsWithin_mono x Ioo_subset_Icc_self)) (eventually_nhdsWithin_iff.mpr (Eventually.of_forall
      fun y hy ↦ by rw [mem_Ici, (hasDerivAt_of_contDiff hu hy).hasDerivWithinAt.derivWithin
        (hud y (Ioo_subset_Icc_self hy))]; exact hstr y hy))).intervalIntegrable_of_Icc
    hab).congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mpr
      ((ae_derivWithin_eq hlt hu).mono fun _ hdx hm ↦ congrArg F (hdx hm)))
private lemma intervalIntegrable_comp_deriv_mul {L c : ℝ} (hL : 0 < L) {u v F : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc 0 L)) (hv : ContDiffOn ℝ 1 v (Icc 0 L))
    (hF : ContinuousOn F (Ioi c)) (hge : ∀ x ∈ Icc 0 L, c < derivWithin u (Icc 0 L) x) :
    IntervalIntegrable (fun x ↦ F (deriv u x) * deriv v x) volume 0 L := by
  have hud := uniqueDiffOn_Icc hL
  refine (((hF.comp (hu.continuousOn_derivWithin hud le_rfl) fun x hx ↦ mem_Ioi.mpr
    (hge x hx)).mul (hv.continuousOn_derivWithin hud le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) hL.le).congr_ae (ae_restrict_iff' measurableSet_uIoc |>.mpr ?_)
  filter_upwards [ae_derivWithin_eq hL hu, ae_derivWithin_eq hL hv] with x hdu hdv hm
  simp [hdu hm, hdv hm]
private lemma memLp_deriv_of_isInH1Interval {L : ℝ} (hL : 0 ≤ L) {w : ℝ → ℝ}
    (hw : TauCeti.IsInH1Interval 0 L (fun t ↦ (w t : ℂ))) :
    MemLp (deriv w) 2 (volume.restrict (Ioo 0 L)) :=
  (Complex.reCLM.comp_memLp' hw.memLp_deriv).ae_eq (Filter.EventuallyEq.symm <| by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact (hw.ae_hasDerivAt hL).mono fun x hx hm ↦ (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hx (by rw [uIoc_of_le hL]; exact Ioo_subset_Ioc_self hm))).deriv)
private lemma aeSM_Ioc_of_contOn {L : ℝ} {f g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 L))
    (h : g =ᵐ[volume.restrict (Ioc 0 L)] f) : AEStronglyMeasurable f (volume.restrict (Ioc 0 L)) :=
  ((hg.aestronglyMeasurable measurableSet_Icc).mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).congr h
private lemma ae_Icc_of_Ioo {L : ℝ} {P : ℝ → Prop} (h : ∀ x ∈ Ioo 0 L, P x) :
    ∀ᵐ x ∂volume.restrict (Icc 0 L), P x :=
  (ae_restrict_iff' measurableSet_Icc).mpr ((ae_ne 0).and (ae_ne L) |>.mono fun _ ⟨hx0, hxL⟩ hx ↦
    h _ ⟨hx.1.lt_of_ne' hx0, hx.2.lt_of_ne hxL⟩)

/-! ### 5. Finite-Penalty IHT Error Analysis and `H¹₀`/`L^∞` Bounds -/

/-- Penalized two-term IHT strain energy density `W̃(ξ, y)`. -/
noncomputable def ihtPenaltyDensity (μ pen ξ y : ℝ) : ℝ :=
  μ * (ξ + (1 / 2) * ξ ^ 2 - 2 * (y + (1 / 3) * y ^ 3)) + (pen / 2) * (ξ * y + 2 * y - ξ) ^ 2
theorem ihtPenaltyDensity_def (μ pen ξ : ℝ) : ihtPenaltyDensity μ pen ξ = fun y ↦
    μ * (ξ + (1 / 2) * ξ ^ 2 - 2 * (y + (1 / 3) * y ^ 3)) +
      (pen / 2) * (ξ * y + 2 * y - ξ) ^ 2 := by rfl
@[simp, grind =] theorem ihtPenaltyDensity_apply (μ pen ξ y : ℝ) : ihtPenaltyDensity μ pen ξ y =
    μ * (ξ + (1 / 2) * ξ ^ 2 - 2 * (y + (1 / 3) * y ^ 3)) +
      (pen / 2) * (ξ * y + 2 * y - ξ) ^ 2 := by rfl
/-- Minimizing auxiliary root `y_P(ξ)` for the quadratic penalty stationarity equation. -/
noncomputable def ihtPenaltyRoot (μ pen ξ : ℝ) : ℝ := 2 * (pen * (ξ + 2) * ξ + 2 * μ) /
  (pen * (ξ + 2) ^ 2 + Real.sqrt (pen ^ 2 * (ξ + 2) ^ 4 - 8 * μ * pen * (ξ + 2) * ξ - 16 * μ ^ 2))
theorem ihtPenaltyRoot_def (μ pen : ℝ) : ihtPenaltyRoot μ pen = fun ξ ↦
    2 * (pen * (ξ + 2) * ξ + 2 * μ) / (pen * (ξ + 2) ^ 2 +
      Real.sqrt (pen ^ 2 * (ξ + 2) ^ 4 - 8 * μ * pen * (ξ + 2) * ξ - 16 * μ ^ 2)) := by rfl
@[simp, grind =] theorem ihtPenaltyRoot_apply (μ pen ξ : ℝ) : ihtPenaltyRoot μ pen ξ =
    2 * (pen * (ξ + 2) * ξ + 2 * μ) / (pen * (ξ + 2) ^ 2 +
      Real.sqrt (pen ^ 2 * (ξ + 2) ^ 4 - 8 * μ * pen * (ξ + 2) * ξ - 16 * μ ^ 2)) := by rfl
/-- Reduced finite-penalty strain energy density `W^P(ξ; pen) = W̃(ξ, y_P(ξ))`. -/
noncomputable def ihtPenaltyReducedDensity (μ pen ξ : ℝ) : ℝ :=
  ihtPenaltyDensity μ pen ξ (ihtPenaltyRoot μ pen ξ)
theorem ihtPenaltyReducedDensity_def (μ pen : ℝ) : ihtPenaltyReducedDensity μ pen = fun ξ ↦
    ihtPenaltyDensity μ pen ξ (ihtPenaltyRoot μ pen ξ) := by rfl
@[simp, grind =] theorem ihtPenaltyReducedDensity_apply (μ pen ξ : ℝ) :
    ihtPenaltyReducedDensity μ pen ξ =
      ihtPenaltyDensity μ pen ξ (ihtPenaltyRoot μ pen ξ) := by rfl
/-- Exact-constraint two-term (cubic) IHT strain energy density `W^N(ξ)`. -/
noncomputable def ihtCubicDensity (μ ξ : ℝ) : ℝ := neoHookeanIhtDensity 2 μ ξ
theorem ihtCubicDensity_def (μ : ℝ) : ihtCubicDensity μ = neoHookeanIhtDensity 2 μ := by rfl
@[simp, grind =] theorem ihtCubicDensity_apply (μ ξ : ℝ) :
    ihtCubicDensity μ ξ = neoHookeanIhtDensity 2 μ ξ := by rfl
/-- Exact-constraint two-term (cubic) IHT constitutive stress `P^N(ξ) = dW^N / dξ`. -/
noncomputable def ihtCubicStress (μ ξ : ℝ) : ℝ := ihtStress1D 2 μ ξ
theorem ihtCubicStress_def (μ : ℝ) : ihtCubicStress μ = ihtStress1D 2 μ := by rfl
@[simp, grind =] theorem ihtCubicStress_apply (μ ξ : ℝ) :
    ihtCubicStress μ ξ = ihtStress1D 2 μ ξ := by rfl
/-- Reduced finite-penalty IHT constitutive stress `P^P(ξ) = dW^P / dξ`. -/
noncomputable def ihtPenaltyStress (μ pen ξ : ℝ) : ℝ := μ * (1 + ξ) +
  pen * (ξ * ihtPenaltyRoot μ pen ξ + 2 * ihtPenaltyRoot μ pen ξ - ξ) * (ihtPenaltyRoot μ pen ξ - 1)
theorem ihtPenaltyStress_def (μ pen : ℝ) : ihtPenaltyStress μ pen = fun ξ ↦ μ * (1 + ξ) +
    pen * (ξ * ihtPenaltyRoot μ pen ξ + 2 * ihtPenaltyRoot μ pen ξ - ξ) *
      (ihtPenaltyRoot μ pen ξ - 1) := by rfl
@[simp, grind =] theorem ihtPenaltyStress_apply (μ pen ξ : ℝ) : ihtPenaltyStress μ pen ξ =
    μ * (1 + ξ) + pen * (ξ * ihtPenaltyRoot μ pen ξ + 2 * ihtPenaltyRoot μ pen ξ - ξ) *
      (ihtPenaltyRoot μ pen ξ - 1) := by rfl
/-- Total reduced finite-penalty IHT potential energy functional `\tilde{\mathcal{E}}^P`. -/
noncomputable def ihtPenaltyReducedEnergy1D (L μ pBar pen : ℝ) (B u : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, (ihtPenaltyReducedDensity μ pen (deriv u x) - B x * u x)) - pBar * u L
theorem ihtPenaltyReducedEnergy1D_def (L μ pBar pen : ℝ) (B : ℝ → ℝ) :
    ihtPenaltyReducedEnergy1D L μ pBar pen B = fun u ↦ (∫ x in (0 : ℝ)..L,
      (ihtPenaltyReducedDensity μ pen (deriv u x) - B x * u x)) - pBar * u L := by rfl
@[simp, grind =] theorem ihtPenaltyReducedEnergy1D_apply (L μ pBar pen : ℝ) (B u : ℝ → ℝ) :
    ihtPenaltyReducedEnergy1D L μ pBar pen B u = (∫ x in (0 : ℝ)..L,
      (ihtPenaltyReducedDensity μ pen (deriv u x) - B x * u x)) - pBar * u L := by rfl
/-- Total exact-constraint two-term (cubic) IHT potential energy `\tilde{\mathcal{E}}^N`. -/
noncomputable def ihtCubicEnergy1D (L μ pBar : ℝ) (B u : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, (ihtCubicDensity μ (deriv u x) - B x * u x)) - pBar * u L
theorem ihtCubicEnergy1D_def (L μ pBar : ℝ) (B : ℝ → ℝ) : ihtCubicEnergy1D L μ pBar B = fun u ↦
    (∫ x in (0 : ℝ)..L, (ihtCubicDensity μ (deriv u x) - B x * u x)) - pBar * u L := by rfl
@[simp, grind =] theorem ihtCubicEnergy1D_apply (L μ pBar : ℝ) (B u : ℝ → ℝ) :
    ihtCubicEnergy1D L μ pBar B u =
      (∫ x in (0 : ℝ)..L, (ihtCubicDensity μ (deriv u x) - B x * u x)) - pBar * u L := by rfl
/-- One-dimensional `H¹₀(0, L)` seminorm `‖v'‖_{L²(0, L)}`. -/
noncomputable def h10SemiNorm (L : ℝ) (v : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2)
theorem h10SemiNorm_def (L : ℝ) : h10SemiNorm L = fun v ↦
    Real.sqrt (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2) := by rfl
@[simp, grind =] theorem h10SemiNorm_apply (L : ℝ) (v : ℝ → ℝ) :
    h10SemiNorm L v = Real.sqrt (∫ x in (0 : ℝ)..L, (deriv v x) ^ 2) := by rfl

/-- Partial derivative of `ihtPenaltyDensity μ pen ξ` with respect to `y`. -/
theorem hasDerivAt_ihtPenaltyDensity_y (μ pen ξ y : ℝ) : HasDerivAt (ihtPenaltyDensity μ pen ξ)
    (-(2 * μ * y ^ 2 - pen * (ξ + 2) ^ 2 * y + (2 * μ + pen * (ξ + 2) * ξ))) y := by
  have hy1 := ((hasDerivAt_const y (ξ + 1 / 2 * ξ ^ 2)).fun_sub (((hasDerivAt_id' y).fun_add
    ((hasDerivAt_pow 3 y).const_mul (1 / 3))).const_mul 2)).congr_deriv
    (by norm_num; ring : 0 - 2 * (1 + 1 / 3 * (↑3 * y ^ (3 - 1))) = -2 * (1 + y ^ 2))
  have hy2 := (((hasDerivAt_id' y).const_mul ξ).fun_add ((hasDerivAt_id' y).const_mul 2)).fun_sub
    (hasDerivAt_const y ξ)
  exact hasDerivAt_congr ((hy1.const_mul μ).fun_add ((hasDerivAt_fun_pow hy2 2).const_mul
    (pen / 2))) (fun _ ↦ rfl) (by norm_num; ring)

/-- Stationarity equivalence `∂W̃/∂y = 0` for the finite-penalty IHT density. -/
theorem ihtPenaltyDensity_y_stationary_iff (μ pen ξ y : ℝ) :
    deriv (ihtPenaltyDensity μ pen ξ) y = 0 ↔
      2 * μ * y ^ 2 - pen * (ξ + 2) ^ 2 * y + (2 * μ + pen * (ξ + 2) * ξ) = 0 := by
  rw [(hasDerivAt_ihtPenaltyDensity_y μ pen ξ y).deriv, neg_eq_zero]

private lemma ihtPenalty_root_props {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 ≤ ξ) (hpen : 12 * μ ≤ pen) :
    let D := pen ^ 2 * (ξ + 2) ^ 4 - 8 * μ * pen * (ξ + 2) * ξ - 16 * μ ^ 2
    0 < D ∧ 0 < pen * (ξ + 2) ^ 2 + Real.sqrt D ∧
    ihtPenaltyRoot μ pen ξ = (pen * (ξ + 2) ^ 2 - Real.sqrt D) / (4 * μ) ∧
    (2 * μ * ihtPenaltyRoot μ pen ξ ^ 2 - pen * (ξ + 2) ^ 2 * ihtPenaltyRoot μ pen ξ +
      (2 * μ + pen * (ξ + 2) * ξ) = 0) ∧
    0 < pen * (ξ + 2) ^ 2 - 4 * μ * ihtPenaltyRoot μ pen ξ ∧
    (-1 < ihtPenaltyRoot μ pen ξ ∧ ihtPenaltyRoot μ pen ξ < 1) := by
  have ⟨ha, hξ1, hp⟩ : 1 ≤ ξ + 2 ∧ 0 ≤ ξ + 1 ∧ 0 < pen := ⟨by linarith, by linarith, by linarith⟩
  have hlin : 0 ≤ pen * (ξ + 2) ^ 2 - 4 * μ := by nlinarith [show 1 ≤ (ξ + 2) ^ 2 by nlinarith]
  have hdisc : (pen * (ξ + 2) ^ 2 - 4 * μ) ^ 2 <
      pen ^ 2 * (ξ + 2) ^ 4 - 8 * μ * pen * (ξ + 2) * ξ - 16 * μ ^ 2 := by
    have : 0 < 16 * μ * (pen * (ξ + 2) - 2 * μ) := mul_pos (by positivity) (by nlinarith)
    linarith [show pen ^ 2 * (ξ + 2) ^ 4 - 8 * μ * pen * (ξ + 2) * ξ - 16 * μ ^ 2 -
      (pen * (ξ + 2) ^ 2 - 4 * μ) ^ 2 = 16 * μ * (pen * (ξ + 2) - 2 * μ) by ring]
  have hdp := lt_of_le_of_lt (sq_nonneg _) hdisc
  set S := Real.sqrt (pen ^ 2 * (ξ + 2) ^ 4 - 8 * μ * pen * (ξ + 2) * ξ - 16 * μ ^ 2)
  have hS2 := Real.sq_sqrt hdp.le
  have hden : 0 < pen * (ξ + 2) ^ 2 + S := by nlinarith [Real.sqrt_pos.mpr hdp]
  have hlo : pen * (ξ + 2) ^ 2 - 4 * μ < S :=
    Real.sqrt_sq hlin ▸ Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  have hup : S < pen * (ξ + 2) ^ 2 + 4 * μ :=
    (Real.sqrt_sq (by nlinarith : 0 ≤ pen * (ξ + 2) ^ 2 + 4 * μ)) ▸ Real.sqrt_lt_sqrt hdp.le
      (by linarith [show (pen * (ξ + 2) ^ 2 + 4 * μ) ^ 2 - S ^ 2 = 8 * μ * pen * (ξ + 2) *
        (2 * (ξ + 1)) + 32 * μ ^ 2 by rw [hS2]; ring, show 0 < 8 * μ * pen * (ξ + 2) *
        (2 * (ξ + 1)) + 32 * μ ^ 2 by positivity])
  have hroot : ihtPenaltyRoot μ pen ξ = (pen * (ξ + 2) ^ 2 - S) / (4 * μ) := by
    rw [ihtPenaltyRoot_apply, div_eq_div_iff hden.ne' (by positivity), show (pen * (ξ +
      2) ^ 2 - S) *
      (pen * (ξ + 2) ^ 2 + S) = (pen * (ξ + 2) ^ 2) ^ 2 - S ^ 2 by ring, hS2]; ring
  refine ⟨hdp, hden, hroot, ?_, ?_, ?_⟩ <;> rw [hroot]
  · field_simp [hμ.ne']; ring_nf; rw [hS2]; ring
  · rw [show pen * (ξ + 2) ^ 2 - 4 * μ * ((pen * (ξ + 2) ^ 2 - S) / (4 * μ)) = S by
      field_simp [hμ.ne']; ring]; exact Real.sqrt_pos.mpr hdp
  · exact ⟨by rw [lt_div_iff₀ (by positivity)]; linarith,
    by rw [div_lt_one (by positivity)]; linarith⟩

/-- `ihtPenaltyRoot` solves the stationarity quadratic and gives a strict local minimum in `y`. -/
theorem ihtPenaltyRoot_solves_quadratic {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ)
    (hpen : 12 * μ ≤ pen) : (2 * μ * ihtPenaltyRoot μ pen ξ ^ 2 -
      pen * (ξ + 2) ^ 2 * ihtPenaltyRoot μ pen ξ + (2 * μ + pen * (ξ + 2) * ξ) = 0) ∧
    0 < pen * (ξ + 2) ^ 2 - 4 * μ * ihtPenaltyRoot μ pen ξ :=
  let h := ihtPenalty_root_props hμ hξ.le hpen; ⟨h.2.2.2.1, h.2.2.2.2.1⟩

private lemma differentiableAt_ihtPenaltyRoot {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 ≤ ξ)
    (hpen : 12 * μ ≤ pen) : DifferentiableAt ℝ (ihtPenaltyRoot μ pen) ξ := by
  obtain ⟨hdp, hden, _, _, _, _⟩ := ihtPenalty_root_props hμ hξ hpen; rw [ihtPenaltyRoot_def]
  exact (by fun_prop : DifferentiableAt ℝ (fun x ↦ 2 * (pen * (x + 2) * x + 2 * μ)) ξ).div
    ((by fun_prop : DifferentiableAt ℝ (fun x ↦ pen * (x + 2) ^ 2) ξ).add ((by fun_prop :
      DifferentiableAt ℝ (fun x ↦ pen ^ 2 * (x + 2) ^ 4 -
        8 * μ * pen * (x + 2) * x - 16 * μ ^ 2) ξ).sqrt hdp.ne')) hden.ne'

private lemma ihtPenaltyRoot_sub_ihtRatio_eq {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ)
    (hpen : 12 * μ ≤ pen) : ihtPenaltyRoot μ pen ξ - ihtRatio ξ =
      2 * μ * (1 + ihtPenaltyRoot μ pen ξ ^ 2) / (pen * (ξ + 2) ^ 2) := by
  have hq := (ihtPenaltyRoot_solves_quadratic hμ hξ hpen).1
  have ⟨ha, hp⟩ : ξ + 2 ≠ 0 ∧ 0 < pen := ⟨by linarith, by linarith⟩
  rw [ihtRatio_apply]; field_simp [ha, hp.ne']; linarith

private lemma abs_ihtPenaltyRoot_sub_ihtRatio_le {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ)
    (hpen : 12 * μ ≤ pen) : |ihtPenaltyRoot μ pen ξ - ihtRatio ξ| ≤ 4 * μ * pen⁻¹ := by
  have hyP := sq_lt_one_of_abs_lt (abs_lt.mpr (ihtPenalty_root_props hμ hξ.le hpen).2.2.2.2.2)
  have ⟨ha, hp⟩ : 1 ≤ (ξ + 2) ^ 2 ∧ 0 < pen := ⟨by nlinarith, by linarith⟩
  rw [ihtPenaltyRoot_sub_ihtRatio_eq hμ hξ hpen, abs_div, abs_of_pos (by positivity),
    abs_of_pos (by positivity), show 4 * μ * pen⁻¹ = (4 * μ) / pen by ring]
  exact div_le_div₀ (by positivity) (by nlinarith) hp (by nlinarith)

private lemma penalty_term_eq {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ) (hpen : 12 * μ ≤ pen) :
    (pen / 2) * (ξ * ihtPenaltyRoot μ pen ξ + 2 * ihtPenaltyRoot μ pen ξ - ξ) ^ 2 =
      μ * (1 + ihtPenaltyRoot μ pen ξ ^ 2) * (ihtPenaltyRoot μ pen ξ - ihtRatio ξ) := by
  set yP := ihtPenaltyRoot μ pen ξ
  have ⟨hp, ha⟩ : 0 < pen ∧ ξ + 2 ≠ 0 := ⟨by linarith, by linarith⟩
  rw [show ξ * yP + 2 * yP - ξ = (ξ + 2) * (yP - ihtRatio ξ) by
      rw [ihtRatio_apply]; field_simp [ha],
    show (pen / 2) * ((ξ + 2) * (yP - ihtRatio ξ)) ^ 2 =
      (1 / 2) * (pen * (ξ + 2) ^ 2 * (yP - ihtRatio ξ)) * (yP - ihtRatio ξ) by ring,
    ihtPenaltyRoot_sub_ihtRatio_eq hμ hξ hpen]; dsimp only [yP]; field_simp [hp.ne', ha]

private lemma penalty_term_le {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ) (hpen : 12 * μ ≤ pen) :
    |(pen / 2) * (ξ * ihtPenaltyRoot μ pen ξ + 2 * ihtPenaltyRoot μ pen ξ - ξ) ^ 2| ≤
      8 * μ ^ 2 / pen := by
  set yP := ihtPenaltyRoot μ pen ξ
  have hyP := sq_lt_one_of_abs_lt (abs_lt.mpr (ihtPenalty_root_props hμ hξ.le hpen).2.2.2.2.2)
  rw [penalty_term_eq hμ hξ hpen, abs_mul, abs_mul, abs_of_pos hμ,
    abs_of_pos (by positivity : 0 < 1 + yP ^ 2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hyP] : 1 + yP ^ 2 ≤ 2) hμ.le)
    (abs_ihtPenaltyRoot_sub_ihtRatio_le hμ hξ hpen) (abs_nonneg _) (by positivity)).trans_eq
    (by rw [div_eq_mul_inv]; ring)

/-- Uniform `O(pen⁻¹ ^ 2)` asymptotic remainder bound for `ihtPenaltyRoot μ pen ξ - ihtRatio ξ`. -/
theorem ihtPenaltyRoot_sub_ihtRatio_bound {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ)
    (hpen : 12 * μ ≤ pen) : |ihtPenaltyRoot μ pen ξ - ihtRatio ξ -
      2 * μ * (1 + ihtRatio ξ ^ 2) / (pen * (ξ + 2) ^ 2)| ≤ 16 * μ ^ 2 * pen⁻¹ ^ 2 := by
  set yP := ihtPenaltyRoot μ pen ξ; set yS := ihtRatio ξ
  have hyP := (ihtPenalty_root_props hμ hξ.le hpen).2.2.2.2.2; have hyS := abs_ihtRatio_lt_one hξ
  have ⟨ha, hp⟩ : 1 < ξ + 2 ∧ 0 < pen := ⟨by linarith, by linarith⟩
  have h1 := ihtPenaltyRoot_sub_ihtRatio_eq hμ hξ hpen
  rw [show yP - yS - 2 * μ * (1 + yS ^ 2) / (pen * (ξ + 2) ^ 2) =
      4 * μ ^ 2 * (yP + yS) * (1 + yP ^ 2) / (pen ^ 2 * (ξ + 2) ^ 4) by
    rw [h1, show 2 * μ * (1 + yP ^ 2) / (pen * (ξ + 2) ^ 2) - 2 * μ * (1 + yS ^ 2) /
      (pen * (ξ + 2) ^ 2) = 2 * μ * ((yP + yS) * (yP - yS)) / (pen * (ξ + 2) ^ 2) by ring, h1]
    field_simp [hp.ne', ha.ne']; ring, abs_div,
    abs_of_pos (by positivity : 0 < pen ^ 2 * (ξ + 2) ^ 4),
    show 16 * μ ^ 2 * pen⁻¹ ^ 2 = (16 * μ ^ 2) / pen ^ 2 by ring]
  have hyP2 := sq_lt_one_of_abs_lt (abs_lt.mpr hyP)
  have hnum : |4 * μ ^ 2 * (yP + yS) * (1 + yP ^ 2)| ≤ 16 * μ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * μ ^ 2),
      abs_of_pos (by positivity : 0 < 1 + yP ^ 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((abs_add_le yP yS).trans
      (by linarith [abs_lt.mpr hyP, hyS]) : |yP + yS| ≤ 2) (by positivity))
      (by linarith [hyP2] : 1 + yP ^ 2 ≤ 2) (by positivity) (by positivity)).trans_eq (by ring)
  exact div_le_div₀ (by positivity) hnum (by positivity)
    (by nlinarith [one_le_pow₀ (n := 4) ha.le, sq_nonneg pen])

/-- Asymptotic `O(pen⁻¹ ^ 2)` statement for the first-order root expansion. -/
theorem ihtPenaltyRoot_sub_ihtRatio_isBigO {μ ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ) :
    (fun pen ↦ ihtPenaltyRoot μ pen ξ - ihtRatio ξ -
      2 * μ * (1 + ihtRatio ξ ^ 2) / (pen * (ξ + 2) ^ 2)) =O[Filter.atTop]
        (fun pen : ℝ ↦ pen⁻¹ ^ 2) :=
  Asymptotics.IsBigO.of_bound (16 * μ ^ 2) (Filter.eventually_ge_atTop (12 * μ) |>.mono fun pen hp ↦
    by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (pen⁻¹))] using
      ihtPenaltyRoot_sub_ihtRatio_bound hμ hξ hp)

private lemma ihtCubicDensity_eq (μ ξ : ℝ) : ihtCubicDensity μ ξ =
    μ * (ξ + (1 / 2) * ξ ^ 2 - 2 * (ihtRatio ξ + (1 / 3) * ihtRatio ξ ^ 3)) := by
  rw [ihtCubicDensity_apply, neoHookeanIhtDensity_apply, logIhtPoly_apply,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

/-- Exact algebraic decomposition of `ihtPenaltyReducedDensity - ihtCubicDensity`. -/
theorem ihtPenaltyReducedDensity_sub_ihtCubicDensity_eq {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ)
    (hpen : 12 * μ ≤ pen) : ihtPenaltyReducedDensity μ pen ξ - ihtCubicDensity μ ξ =
      -μ * (1 + ihtRatio ξ ^ 2) * (ihtPenaltyRoot μ pen ξ - ihtRatio ξ) +
        (1 / 3) * μ * (ihtPenaltyRoot μ pen ξ - ihtRatio ξ) ^ 3 := by
  rw [ihtPenaltyReducedDensity_apply, ihtPenaltyDensity_apply, ihtCubicDensity_eq,
    penalty_term_eq hμ hξ hpen]; ring

/-- Uniform `O(pen⁻¹ ^ 2)` error bound for `ihtPenaltyReducedDensity - ihtCubicDensity`. -/
theorem ihtPenaltyReducedDensity_sub_ihtCubicDensity_bound {μ pen ξ : ℝ} (hμ : 0 < μ)
    (hξ : -1 < ξ) (hpen : 12 * μ ≤ pen) : |ihtPenaltyReducedDensity μ pen ξ - ihtCubicDensity μ ξ +
      2 * μ ^ 2 * (1 + ihtRatio ξ ^ 2) ^ 2 / (pen * (ξ + 2) ^ 2)| ≤ 34 * μ ^ 3 * pen⁻¹ ^ 2 := by
  set yP := ihtPenaltyRoot μ pen ξ; set yS := ihtRatio ξ
  have hyS := sq_lt_one_of_abs_lt (abs_ihtRatio_lt_one hξ); have hp : 0 < pen := by linarith
  rw [show ihtPenaltyReducedDensity μ pen ξ - ihtCubicDensity μ ξ +
      2 * μ ^ 2 * (1 + yS ^ 2) ^ 2 / (pen * (ξ + 2) ^ 2) =
      -μ * (1 + yS ^ 2) * (yP - yS - 2 * μ * (1 + yS ^ 2) / (pen * (ξ + 2) ^ 2)) +
        (1 / 3) * μ * (yP - yS) ^ 3 by
      rw [ihtPenaltyReducedDensity_sub_ihtCubicDensity_eq hμ hξ hpen]; ring]
  have hmu_pen : μ * pen⁻¹ ≤ 1 / 12 := by rw [← div_eq_mul_inv, div_le_iff₀ hp]; linarith
  have ha : |-μ * (1 + yS ^ 2) * (yP - yS - 2 * μ * (1 + yS ^ 2) / (pen * (ξ + 2) ^ 2))| ≤
      32 * μ ^ 3 * pen⁻¹ ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hμ, abs_of_pos (by positivity : 0 < 1 + yS ^ 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hyS] : 1 + yS ^ 2 ≤ 2) hμ.le)
      (ihtPenaltyRoot_sub_ihtRatio_bound hμ hξ hpen) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hb : |(1 / 3) * μ * (yP - yS) ^ 3| ≤ 2 * μ ^ 3 * pen⁻¹ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_of_pos hμ, abs_pow]
    have hpow := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (abs_ihtPenaltyRoot_sub_ihtRatio_le hμ hξ hpen) 3)
      (by positivity : 0 ≤ (1 / 3 : ℝ) * μ)).trans_eq (by ring :
      (1 / 3) * μ * (4 * μ * pen⁻¹) ^ 3 = (64 / 3) * (μ * pen⁻¹) * (μ ^ 3 * pen⁻¹ ^ 2))
    nlinarith [show (0 : ℝ) ≤ μ ^ 3 * pen⁻¹ ^ 2 by positivity]
  exact (abs_add_le _ _).trans (by linarith)

/-- Asymptotic `O(pen⁻¹ ^ 2)` statement for the reduced density expansion. -/
theorem ihtPenaltyReducedDensity_sub_ihtCubicDensity_isBigO {μ ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ) :
    (fun pen ↦ ihtPenaltyReducedDensity μ pen ξ - ihtCubicDensity μ ξ +
      2 * μ ^ 2 * (1 + ihtRatio ξ ^ 2) ^ 2 / (pen * (ξ + 2) ^ 2)) =O[Filter.atTop]
        (fun pen : ℝ ↦ pen⁻¹ ^ 2) :=
  Asymptotics.IsBigO.of_bound (34 * μ ^ 3) (Filter.eventually_ge_atTop (12 * μ) |>.mono fun pen hp ↦
    by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (pen⁻¹))] using
      ihtPenaltyReducedDensity_sub_ihtCubicDensity_bound hμ hξ hp)

/-- Uniform `O(pen⁻¹)` error bound between `ihtPenaltyReducedEnergy1D` and `ihtCubicEnergy1D`. -/
theorem ihtPenaltyReducedEnergy_sub_ihtCubicEnergy_bound {L μ pBar pen : ℝ} {B u : ℝ → ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hpen : 12 * μ ≤ pen) (hB : ContinuousOn B (Icc 0 L))
    (hu : ContDiffOn ℝ 1 u (Icc 0 L)) (hstr : ∀ x ∈ Ioo 0 L, -1 < deriv u x) :
    |ihtPenaltyReducedEnergy1D L μ pBar pen B u - ihtCubicEnergy1D L μ pBar B u| ≤
      11 * L * μ ^ 2 * pen⁻¹ := by
  rcases hL.eq_or_lt with rfl | _
  · simp [ihtPenaltyReducedEnergy1D_apply, ihtCubicEnergy1D_apply]
  · have hcP : ContinuousOn (ihtPenaltyReducedDensity μ pen) (Ici (-1 : ℝ)) := fun ξ hξ ↦ by
      have hr := (differentiableAt_ihtPenaltyRoot hμ (mem_Ici.mp hξ) hpen).continuousAt
      simp_rw [ihtPenaltyReducedDensity_def, ihtPenaltyDensity_def]
      exact (by fun_prop : ContinuousAt (fun x ↦ μ * (x + (1 / 2) * x ^ 2 -
        2 * (ihtPenaltyRoot μ pen x + (1 / 3) * ihtPenaltyRoot μ pen x ^ 3)) +
        (pen / 2) * (x * ihtPenaltyRoot μ pen x + 2 * ihtPenaltyRoot μ pen x - x) ^ 2)
        ξ).continuousWithinAt
    have hcN : ContinuousOn (ihtCubicDensity μ) (Ici (-1 : ℝ)) := fun ξ hξ ↦ by
      have hratio : ContinuousAt ihtRatio ξ := by
        rw [ihtRatio_def]; exact continuousAt_id.div (continuousAt_id.add continuousAt_const)
          (by linarith [mem_Ici.mp hξ])
      rw [show ihtCubicDensity μ = fun s ↦ μ * (s + (1 / 2) * s ^ 2 -
          2 * (ihtRatio s + (1 / 3) * ihtRatio s ^ 3)) from funext (ihtCubicDensity_eq μ)]
      exact (by fun_prop : ContinuousAt (fun s ↦ μ * (s + (1 / 2) * s ^ 2 -
        2 * (ihtRatio s + (1 / 3) * ihtRatio s ^ 3))) ξ).continuousWithinAt
    have hiBu : IntervalIntegrable (fun x ↦ B x * u x) volume 0 L :=
      (hB.mul hu.continuousOn).intervalIntegrable_of_Icc hL
    have hiWP := intervalIntegrable_comp_deriv hL hu hcP fun x hx ↦ (hstr x hx).le
    have hiWN := intervalIntegrable_comp_deriv hL hu hcN fun x hx ↦ (hstr x hx).le
    rw [show ihtPenaltyReducedEnergy1D L μ pBar pen B u - ihtCubicEnergy1D L μ pBar B u =
        ∫ x in (0 : ℝ)..L, (ihtPenaltyReducedDensity μ pen (deriv u x) -
          ihtCubicDensity μ (deriv u x)) by
      rw [ihtPenaltyReducedEnergy1D_apply, ihtCubicEnergy1D_apply,
        intervalIntegral.integral_sub hiWP hiBu, intervalIntegral.integral_sub hiWN hiBu,
        sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
          ← intervalIntegral.integral_sub hiWP hiWN]]
    have hnorm := (intervalIntegral.integral_mono_ae_restrict hL (hiWP.sub hiWN).abs
      intervalIntegrable_const (ae_Icc_of_Ioo fun x hx ↦ by
        have hξ := hstr x hx; have hp : 0 < pen := by linarith
        have hb := abs_le.mp (ihtPenaltyReducedDensity_sub_ihtCubicDensity_bound hμ hξ hpen)
        have hyS := sq_lt_one_of_abs_lt (abs_ihtRatio_lt_one hξ)
        have hmu_pen : μ * pen⁻¹ ≤ 1 / 12 := by rw [← div_eq_mul_inv, div_le_iff₀ hp]; linarith
        have hsq : (1 + ihtRatio (deriv u x) ^ 2) ^ 2 ≤ 4 := by
          nlinarith [hyS, sq_nonneg (ihtRatio (deriv u x))]
        have ht_le : 2 * μ ^ 2 * (1 + ihtRatio (deriv u x) ^ 2) ^ 2 /
            (pen * (deriv u x + 2) ^ 2) ≤ 8 * μ ^ 2 * pen⁻¹ :=
          (div_le_div₀ (by positivity)
            (by nlinarith [sq_nonneg μ, hsq] : 2 * μ ^ 2 * (1 + ihtRatio (deriv u x) ^ 2) ^ 2 ≤
              8 * μ ^ 2) hp (by nlinarith [show 1 ≤ (deriv u x + 2) ^ 2 by nlinarith])).trans_eq
            (by rw [div_eq_mul_inv])
        have hrem : 34 * μ ^ 3 * pen⁻¹ ^ 2 ≤ 3 * μ ^ 2 * pen⁻¹ := by
          nlinarith [mul_le_mul_of_nonneg_right hmu_pen (by positivity : 0 ≤ 34 * (μ ^ 2 * pen⁻¹)),
            show 34 * μ ^ 3 * pen⁻¹ ^ 2 = 34 * (μ * pen⁻¹) * (μ ^ 2 * pen⁻¹) by ring]
        dsimp only; exact abs_le.mpr ⟨by linarith, by linarith [show (0 : ℝ) ≤ 2 * μ ^ 2 *
          (1 + ihtRatio (deriv u x) ^ 2) ^ 2 / (pen * (deriv u x + 2) ^ 2) by positivity]⟩) :
      (∫ x in (0 : ℝ)..L, |ihtPenaltyReducedDensity μ pen (deriv u x) -
        ihtCubicDensity μ (deriv u x)|) ≤ ∫ _ in (0 : ℝ)..L, (11 * μ ^ 2 * pen⁻¹))
    exact (intervalIntegral.abs_integral_le_integral_abs hL).trans (hnorm.trans_eq (by
      simp [intervalIntegral.integral_const]; ring))

/-- Asymptotic `O(pen⁻¹)` convergence of `ihtPenaltyReducedEnergy1D` to `ihtCubicEnergy1D`. -/
theorem ihtPenaltyReducedEnergy_sub_ihtCubicEnergy_isBigO {L μ pBar : ℝ} {B u : ℝ → ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hB : ContinuousOn B (Icc 0 L)) (hu : ContDiffOn ℝ 1 u (Icc 0 L))
    (hstr : ∀ x ∈ Ioo 0 L, -1 < deriv u x) :
    (fun pen ↦ ihtPenaltyReducedEnergy1D L μ pBar pen B u - ihtCubicEnergy1D L μ pBar B u)
      =O[Filter.atTop] (fun pen : ℝ ↦ pen⁻¹) :=
  Asymptotics.IsBigO.of_bound (11 * L * μ ^ 2) ((Filter.eventually_ge_atTop (12 * μ)).and
    (Filter.eventually_gt_atTop 0) |>.mono fun pen ⟨hp, hp0⟩ ↦ by
      simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0)] using
        ihtPenaltyReducedEnergy_sub_ihtCubicEnergy_bound hL hμ hp hB hu hstr)

private lemma strictConvexOn_Ioi_of_deriv_pos {W P : ℝ → ℝ}
    (hW : ∀ ξ, -1 < ξ → HasDerivAt W (P ξ) ξ)
    (hP : ∀ ξ, -1 < ξ → 0 < deriv P ξ ∧ DifferentiableAt ℝ P ξ) :
    StrictConvexOn ℝ (Ioi (-1 : ℝ)) W := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (-1))
    (fun ξ hξ ↦ (hW ξ (mem_Ioi.mp hξ)).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioi.interior_eq]
  have hm := strictMonoOn_of_deriv_pos (convex_Ioi (-1))
    (fun ξ hξ ↦ (hP ξ (mem_Ioi.mp hξ)).2.continuousAt.continuousWithinAt)
    (by rw [isOpen_Ioi.interior_eq]; exact fun ξ hξ ↦ (hP ξ (mem_Ioi.mp hξ)).1)
  exact fun a ha b hb hab ↦ by
    rw [(hW a (mem_Ioi.mp ha)).deriv, (hW b (mem_Ioi.mp hb)).deriv]; exact hm ha hb hab

/-- Derivative of `ihtCubicDensity μ` equals `ihtCubicStress μ` on `(-1, ∞)`. -/
theorem hasDerivAt_ihtCubicDensity (μ : ℝ) {ξ : ℝ} (hξ : -1 < ξ) :
    HasDerivAt (ihtCubicDensity μ) (ihtCubicStress μ ξ) ξ :=
  hasDerivAt_congr (hasDerivAt_neoHookeanIhtDensity 2 μ hξ) (fun _ ↦ rfl)
    (ihtCubicStress_apply μ ξ).symm

/-- Second derivative of `ihtCubicDensity μ` (first derivative of `ihtCubicStress μ`). -/
theorem hasDerivAt_ihtCubicStress (μ : ℝ) {ξ : ℝ} (hξ : -1 < ξ) :
    HasDerivAt (ihtCubicStress μ) (μ * (1 + 16 * (ξ ^ 2 + ξ + 2) / (ξ + 2) ^ 5)) ξ := by
  have ha : ξ + 2 ≠ 0 := by linarith
  have hadd : HasDerivAt (fun s : ℝ ↦ s + 2) 1 ξ := (hasDerivAt_id' ξ).add_const 2
  refine hasDerivAt_congr ((((hasDerivAt_id' ξ).const_add 1).fun_sub ((hasDerivAt_const ξ
    (4 : ℝ)).fun_div (hasDerivAt_fun_pow hadd 2) (pow_ne_zero 2 ha))).fun_sub
    (((hasDerivAt_fun_pow (hasDerivAt_id' ξ) 2).const_mul (4 : ℝ)).fun_div
    (hasDerivAt_fun_pow hadd 4) (pow_ne_zero 4 ha)) |>.const_mul μ) (fun s ↦ ?_)
    (by simp only [Nat.add_one_sub_one]; field_simp [ha]; ring)
  simp only [ihtCubicStress_apply, ihtStress1D_apply, Finset.sum_range_succ,
    Finset.sum_range_zero, ihtRatio_apply, zero_add, mul_zero, pow_zero, mul_one]
  by_cases hs : s + 2 = 0 <;> [simp [hs]; (field_simp [hs]; ring)]

/-- On `(-1, ∞)` for `0 < μ`, the tangent modulus of `ihtCubicDensity μ` strictly exceeds `μ`. -/
theorem lt_deriv_ihtCubicStress {μ ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ) :
    μ < μ * (1 + 16 * (ξ ^ 2 + ξ + 2) / (ξ + 2) ^ 5) := by
  have : 0 < 16 * (ξ ^ 2 + ξ + 2) / (ξ + 2) ^ 5 := div_pos
    (mul_pos (by norm_num) (by nlinarith [sq_nonneg (ξ + 1 / 2)])) (pow_pos (by linarith) 5)
  nlinarith

/-- For `0 < μ`, `ihtCubicDensity μ` is strictly convex on `(-1, ∞)`. -/
theorem strictConvexOn_ihtCubicDensity {μ : ℝ} (hμ : 0 < μ) :
    StrictConvexOn ℝ (Ioi (-1 : ℝ)) (ihtCubicDensity μ) :=
  strictConvexOn_Ioi_of_deriv_pos (fun _ hξ ↦ hasDerivAt_ihtCubicDensity μ hξ) fun ξ hξ ↦
    ⟨by rw [(hasDerivAt_ihtCubicStress μ hξ).deriv]; exact hμ.trans (lt_deriv_ihtCubicStress hμ hξ),
      (hasDerivAt_ihtCubicStress μ hξ).differentiableAt⟩

/-- Strong monotonicity of `ihtCubicStress μ` on `(-1, ∞)`. -/
theorem ihtCubicStress_strong_monotone {μ ξ₁ ξ₂ : ℝ} (hμ : 0 < μ) (h1 : -1 < ξ₁) (h2 : -1 < ξ₂) :
    μ * |ξ₁ - ξ₂| ≤ |ihtCubicStress μ ξ₁ - ihtCubicStress μ ξ₂| := by
  wlog hle : ξ₁ ≤ ξ₂ with hsymm
  · rw [abs_sub_comm ξ₁ ξ₂, abs_sub_comm (ihtCubicStress μ ξ₁) (ihtCubicStress μ ξ₂)]
    exact hsymm hμ h2 h1 (le_of_not_ge hle)
  rcases hle.eq_or_lt with rfl | hlt; · simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (ihtCubicStress μ)
    (fun ξ ↦ μ * (1 + 16 * (ξ ^ 2 + ξ + 2) / (ξ + 2) ^ 5)) hlt
    (fun ξ hξ ↦ (hasDerivAt_ihtCubicStress μ (by linarith [hξ.1])).continuousAt.continuousWithinAt)
    (fun ξ hξ ↦ hasDerivAt_ihtCubicStress μ (by linarith [hξ.1]))
  have hdiff : ihtCubicStress μ ξ₂ - ihtCubicStress μ ξ₁ =
      μ * (1 + 16 * (c ^ 2 + c + 2) / (c + 2) ^ 5) * (ξ₂ - ξ₁) := by
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope; linarith
  rw [abs_sub_comm ξ₁ ξ₂, abs_sub_comm (ihtCubicStress μ ξ₁) (ihtCubicStress μ ξ₂), hdiff,
    abs_mul, abs_of_pos (hμ.trans (lt_deriv_ihtCubicStress hμ (by linarith [hc.1])))]
  exact mul_le_mul_of_nonneg_right (lt_deriv_ihtCubicStress hμ (by linarith [hc.1])).le
    (abs_nonneg _)

/-- Envelope theorem for `ihtPenaltyReducedDensity`: derivative in `ξ` is `ihtPenaltyStress`. -/
theorem hasDerivAt_ihtPenaltyReducedDensity {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ)
    (hpen : 12 * μ ≤ pen) :
    HasDerivAt (ihtPenaltyReducedDensity μ pen) (ihtPenaltyStress μ pen ξ) ξ := by
  have hq := (ihtPenaltyRoot_solves_quadratic hμ hξ hpen).1
  set yP := ihtPenaltyRoot μ pen ξ; set y' := deriv (ihtPenaltyRoot μ pen) ξ
  have hy := (differentiableAt_ihtPenaltyRoot hμ hξ.le hpen).hasDerivAt
  have h1 := (((hasDerivAt_id' ξ).fun_add ((hasDerivAt_pow 2 ξ).const_mul (1 / 2 : ℝ))).fun_sub
    ((hy.fun_add ((hasDerivAt_fun_pow hy 3).const_mul (1 / 3 : ℝ))).const_mul 2)).congr_deriv
    (by norm_num; ring : 1 + 1 / 2 * (↑2 * ξ ^ (2 - 1)) -
      2 * (y' + 1 / 3 * (↑3 * yP ^ (3 - 1) * y')) = 1 + ξ - 2 * (1 + yP ^ 2) * y')
  have h2 := ((((hasDerivAt_id' ξ).fun_mul hy).fun_add (hy.const_mul 2)).fun_sub
    (hasDerivAt_id' ξ)).congr_deriv (by ring : 1 * yP + ξ * y' + 2 * y' - 1 =
      (yP - 1) + (ξ + 2) * y')
  refine hasDerivAt_congr ((h1.const_mul μ).fun_add ((hasDerivAt_fun_pow h2 2).const_mul (pen / 2)))
    (fun _ ↦ rfl) (sub_eq_zero.mp ?_)
  rw [ihtPenaltyStress_apply]
  exact (by norm_num; ring : μ * (1 + ξ - 2 * (1 + yP ^ 2) * y') + pen / 2 *
    (↑2 * (ξ * yP + 2 * yP - ξ) ^ (2 - 1) * (yP - 1 + (ξ + 2) * y')) - (μ * (1 + ξ) +
    pen * (ξ * yP + 2 * yP - ξ) * (yP - 1)) = -y' * (2 * μ * yP ^ 2 -
    pen * (ξ + 2) ^ 2 * yP + (2 * μ + pen * (ξ + 2) * ξ))).trans (by rw [hq, mul_zero])

/-- Second derivative of `ihtPenaltyReducedDensity` (first derivative of `ihtPenaltyStress`). -/
theorem hasDerivAt_ihtPenaltyStress {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ)
    (hpen : 12 * μ ≤ pen) : HasDerivAt (ihtPenaltyStress μ pen) (μ + 4 * μ *
      (pen * (ξ + 2) ^ 2 * (1 - ihtPenaltyRoot μ pen ξ) *
        (2 * ihtPenaltyRoot μ pen ξ ^ 2 - ihtPenaltyRoot μ pen ξ + 1) -
        μ * (1 + ihtPenaltyRoot μ pen ξ ^ 2) ^ 2) /
      ((ξ + 2) ^ 2 * (pen * (ξ + 2) ^ 2 - 4 * μ * ihtPenaltyRoot μ pen ξ))) ξ := by
  have hWyy := (ihtPenaltyRoot_solves_quadratic hμ hξ hpen).2
  set yP := ihtPenaltyRoot μ pen ξ; set y' := deriv (ihtPenaltyRoot μ pen) ξ
  have hy := (differentiableAt_ihtPenaltyRoot hμ hξ.le hpen).hasDerivAt
  have ha : HasDerivAt (fun s : ℝ ↦ s + 2) 1 ξ := (hasDerivAt_id' ξ).add_const 2
  have hQ_deriv0 := ((((hasDerivAt_fun_pow hy 2).const_mul (2 * μ)).fun_sub
    (((hasDerivAt_fun_pow ha 2).const_mul pen).fun_mul hy)).fun_add
    ((hasDerivAt_const ξ (2 * μ)).fun_add ((ha.const_mul pen).fun_mul (hasDerivAt_id' ξ)))).unique
    ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
      (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hξ)) fun s hs ↦
      (ihtPenalty_root_props hμ (mem_Ioi.mp hs).le hpen).2.2.2.1))
  have hy'_eq : (pen * (ξ + 2) ^ 2 - 4 * μ * yP) * y' = -pen * (2 * (ξ + 2) * yP - 2 * ξ - 2) := by
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat, mul_one, zero_add] at hQ_deriv0
    change 2 * μ * (2 * yP * y') - (pen * (2 * (ξ + 2)) * yP + pen * (ξ + 2) ^ 2 * y') +
      (pen * ξ + pen * (ξ + 2)) = 0 at hQ_deriv0; linarith
  have hP := (((hasDerivAt_id' ξ).const_add 1).const_mul μ).fun_add
    ((((((hasDerivAt_id' ξ).fun_mul hy).fun_add (hy.const_mul 2)).fun_sub
      (hasDerivAt_id' ξ)).const_mul pen).fun_mul (hy.sub_const 1))
  refine hasDerivAt_congr hP (fun s ↦ by simp [ihtPenaltyStress_apply]) ?_
  have ⟨ha0, hp⟩ : ξ + 2 ≠ 0 ∧ 0 < pen := ⟨by linarith, by linarith⟩
  have hpen_ay : pen * (ξ + 2) * (ξ * yP + 2 * yP - ξ) = 2 * μ * (1 + yP ^ 2) := by
    rw [show ξ * yP + 2 * yP - ξ = (ξ + 2) * (yP - ihtRatio ξ) by
      simp [ihtRatio_apply]; field_simp [ha0], ihtPenaltyRoot_sub_ihtRatio_eq hμ hξ hpen]
    dsimp only [yP]; field_simp [hp.ne', ha0]
  dsimp only [yP] at hP ⊢
  rw [mul_one, add_right_inj, eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha0) hWyy.ne')]
  have hWxy : pen * (2 * (ξ + 2) * yP - 2 * ξ - 2) * (ξ + 2) =
      pen * (ξ + 2) ^ 2 * (yP - 1) + 2 * μ * (1 + yP ^ 2) := by linear_combination hpen_ay
  rw [show (pen * (1 * yP + ξ * y' + 2 * y' - 1) * (yP - 1) +
        pen * (ξ * yP + 2 * yP - ξ) * y') * ((ξ + 2) ^ 2 * (pen * (ξ + 2) ^ 2 - 4 * μ * yP)) =
      pen * (ξ + 2) ^ 2 * (yP - 1) ^ 2 * (pen * (ξ + 2) ^ 2 - 4 * μ * yP) +
        (ξ + 2) * (pen * (ξ + 2) ^ 2 * (yP - 1) + pen * (ξ + 2) * (ξ * yP + 2 * yP - ξ)) *
          ((pen * (ξ + 2) ^ 2 - 4 * μ * yP) * y') by ring, hy'_eq, hpen_ay]
  linear_combination -(pen * (ξ + 2) ^ 2 * (yP - 1) + 2 * μ * (1 + yP ^ 2)) * hWxy

/-- Tangent modulus of `ihtPenaltyReducedDensity` strictly exceeds `μ` on `(-1, ∞)` for
`12 * μ ≤ pen`. -/
theorem lt_deriv_ihtPenaltyStress {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ)
    (hpen : 12 * μ ≤ pen) : μ < deriv (ihtPenaltyStress μ pen) ξ := by
  rw [(hasDerivAt_ihtPenaltyStress hμ hξ hpen).deriv]
  obtain ⟨_, _, _, _, hWyy, hyP⟩ := ihtPenalty_root_props hμ hξ.le hpen
  set yP := ihtPenaltyRoot μ pen ξ; have ⟨ha, hp⟩ : 1 < ξ + 2 ∧ 0 < pen :=
    ⟨by linarith, by linarith⟩
  have hy_sq : yP ^ 2 < 1 := sq_lt_one_of_abs_lt (abs_lt.mpr hyP)
  have h1my : 5 / 3 < (ξ + 2) * (1 - yP) := by
    have hrem : 2 * μ * (1 + yP ^ 2) / (pen * (ξ + 2)) < 1 / 3 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left ha.le hp.le]
    have hp_ay : (ξ + 2) * (yP - ihtRatio ξ) = 2 * μ * (1 + yP ^ 2) / (pen * (ξ + 2)) := by
      rw [ihtPenaltyRoot_sub_ihtRatio_eq hμ hξ hpen]; dsimp only [yP]; field_simp [ha.ne', hp.ne']
    linarith [show (ξ + 2) * (1 - yP) = 2 - (ξ + 2) * (yP - ihtRatio ξ) by
      rw [ihtRatio_apply]; field_simp [ha.ne']; ring]
  have hq_ge : 7 / 8 ≤ 2 * yP ^ 2 - yP + 1 := by nlinarith [sq_nonneg (yP - 1 / 4)]
  have h1 : 20 * μ < (pen * (ξ + 2)) * ((ξ + 2) * (1 - yP)) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left hq_ge (by positivity :
    0 ≤ pen * (ξ + 2) * ((ξ + 2) * (1 - yP)))
  have hlt4 : (1 + yP ^ 2) ^ 2 < 4 := by nlinarith
  linarith [div_pos (mul_pos (by positivity : 0 < 4 * μ) (by nlinarith : 0 <
    pen * (ξ + 2) ^ 2 * (1 - yP) * (2 * yP ^ 2 - yP + 1) - μ * (1 + yP ^ 2) ^ 2))
    (by positivity : 0 < (ξ + 2) ^ 2 * (pen * (ξ + 2) ^ 2 - 4 * μ * yP))]

private lemma density_sub_ge_of_deriv_gt {W P : ℝ → ℝ} {μ ξ₁ ξ₂ : ℝ}
    (h1 : -1 < ξ₁) (h2 : -1 < ξ₂) (hW : ∀ ξ, -1 < ξ → HasDerivAt W (P ξ) ξ)
    (hP : ∀ ξ, -1 < ξ → μ < deriv P ξ ∧ DifferentiableAt ℝ P ξ) :
    W ξ₁ + P ξ₁ * (ξ₂ - ξ₁) + (μ / 2) * (ξ₂ - ξ₁) ^ 2 ≤ W ξ₂ := by
  let g : ℝ → ℝ := fun ξ ↦ W ξ - (μ / 2) * ξ ^ 2; let g' : ℝ → ℝ := fun ξ ↦ P ξ - μ * ξ
  have hg : ∀ ξ, -1 < ξ → HasDerivAt g (g' ξ) ξ := fun ξ hξ ↦
    hasDerivAt_congr ((hW ξ hξ).fun_sub ((hasDerivAt_pow 2 ξ).const_mul (μ / 2)))
      (fun _ ↦ rfl) (by norm_num; ring)
  have hconv := strictConvexOn_Ioi_of_deriv_pos hg fun ξ hξ ↦ by
    obtain ⟨hgt, hdiff⟩ := hP ξ hξ
    have hd := hasDerivAt_congr (hdiff.hasDerivAt.fun_sub ((hasDerivAt_id' ξ).const_mul μ))
      (fun _ ↦ rfl) (by simp : deriv P ξ - μ * 1 = deriv P ξ - μ)
    exact ⟨by rw [hd.deriv]; linarith, hd.differentiableAt⟩
  rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
  · have hsl := hconv.lt_slope_of_hasDerivAt (mem_Ioi.mpr h1) (mem_Ioi.mpr h2) hlt (hg ξ₁ h1)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hsl; dsimp only [g, g'] at hsl
    linarith [sq_nonneg (ξ₂ - ξ₁)]
  · simp
  · have hsl := hconv.slope_lt_of_hasDerivAt (mem_Ioi.mpr h2) (mem_Ioi.mpr h1) hgt (hg ξ₁ h1)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hsl; dsimp only [g, g'] at hsl
    linarith [sq_nonneg (ξ₂ - ξ₁)]

/-- Strong convexity of `ihtPenaltyReducedDensity` on `(-1, ∞)` for `0 < μ` and `12 * μ ≤ pen`. -/
theorem strictConvexOn_ihtPenaltyReducedDensity {μ pen : ℝ} (hμ : 0 < μ) (hpen : 12 * μ ≤ pen) :
    StrictConvexOn ℝ (Ioi (-1 : ℝ)) (ihtPenaltyReducedDensity μ pen) :=
  strictConvexOn_Ioi_of_deriv_pos (fun _ hξ ↦ hasDerivAt_ihtPenaltyReducedDensity hμ hξ hpen)
    fun _ hξ ↦ ⟨hμ.trans (lt_deriv_ihtPenaltyStress hμ hξ hpen),
      (hasDerivAt_ihtPenaltyStress hμ hξ hpen).differentiableAt⟩

/-- Quadratic strong-convexity lower bound for `ihtPenaltyReducedDensity` on `(-1, ∞)`. -/
theorem ihtPenaltyReducedDensity_sub_ge {μ pen ξ₁ ξ₂ : ℝ} (hμ : 0 < μ) (h1 : -1 < ξ₁)
    (h2 : -1 < ξ₂) (hpen : 12 * μ ≤ pen) :
    ihtPenaltyReducedDensity μ pen ξ₁ + ihtPenaltyStress μ pen ξ₁ * (ξ₂ - ξ₁) +
      (μ / 2) * (ξ₂ - ξ₁) ^ 2 ≤ ihtPenaltyReducedDensity μ pen ξ₂ :=
  density_sub_ge_of_deriv_gt h1 h2 (fun _ hξ ↦ hasDerivAt_ihtPenaltyReducedDensity hμ hξ hpen)
    fun _ hξ ↦ ⟨lt_deriv_ihtPenaltyStress hμ hξ hpen,
      (hasDerivAt_ihtPenaltyStress hμ hξ hpen).differentiableAt⟩

/-- Quadratic strong-convexity lower bound for `ihtCubicDensity` on `(-1, ∞)`. -/
theorem ihtCubicDensity_sub_ge {μ ξ₁ ξ₂ : ℝ} (hμ : 0 < μ) (h1 : -1 < ξ₁) (h2 : -1 < ξ₂) :
    ihtCubicDensity μ ξ₁ + ihtCubicStress μ ξ₁ * (ξ₂ - ξ₁) + (μ / 2) * (ξ₂ - ξ₁) ^ 2 ≤
      ihtCubicDensity μ ξ₂ :=
  density_sub_ge_of_deriv_gt h1 h2 (fun _ hξ ↦ hasDerivAt_ihtCubicDensity μ hξ)
    fun ξ hξ ↦ ⟨by rw [(hasDerivAt_ihtCubicStress μ hξ).deriv]; exact lt_deriv_ihtCubicStress hμ hξ,
      (hasDerivAt_ihtCubicStress μ hξ).differentiableAt⟩

/-- Uniform `O(pen⁻¹)` stress error `|ihtPenaltyStress - ihtCubicStress| ≤ 48 μ² / pen`. -/
theorem abs_ihtPenaltyStress_sub_ihtCubicStress_le {μ pen ξ : ℝ} (hμ : 0 < μ) (hξ : -1 < ξ)
    (hpen : 12 * μ ≤ pen) : |ihtPenaltyStress μ pen ξ - ihtCubicStress μ ξ| ≤ 48 * μ ^ 2 / pen := by
  set yP := ihtPenaltyRoot μ pen ξ; set yS := ihtRatio ξ
  have hyP := (ihtPenalty_root_props hμ hξ.le hpen).2.2.2.2.2; have hyS := abs_lt.mp
    (abs_ihtRatio_lt_one hξ)
  have ⟨ha, hp, ha0⟩ : 1 < ξ + 2 ∧ 0 < pen ∧ ξ + 2 ≠ 0 := ⟨by linarith, by linarith, by linarith⟩
  have hpen_rel : pen * (ξ * yP + 2 * yP - ξ) = 2 * μ * (1 + yP ^ 2) / (ξ + 2) := by
    rw [show ξ * yP + 2 * yP - ξ = (ξ + 2) * (yP - yS) by simp [yS, ihtRatio_apply]; field_simp
      [ha0], ihtPenaltyRoot_sub_ihtRatio_eq hμ hξ hpen]; dsimp only [yP]; field_simp [hp.ne', ha0]
  have hdiv : 4 / (ξ + 2) ^ 2 * (1 + (ξ / (ξ + 2)) ^ 2) =
      -(2 * (1 + (ξ / (ξ + 2)) ^ 2) * (ξ / (ξ + 2) - 1) / (ξ + 2)) := by field_simp [ha0]; ring
  have hc_eq : ihtCubicStress μ ξ = μ * (1 + ξ) + 2 * μ * (1 + yS ^ 2) * (yS - 1) / (ξ + 2) := by
    rw [ihtCubicStress_apply, ihtStress1D_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, show ihtRatio ξ = ξ / (ξ + 2) from ihtRatio_apply ξ]
    change μ * (1 + ξ - 4 / (ξ + 2) ^ 2 *
      (0 + (ξ / (ξ + 2)) ^ (2 * 0) + (ξ / (ξ + 2)) ^ (2 * 1))) = _
    dsimp only [yS]; rw [ihtRatio_apply]; linear_combination -μ * hdiv
  rw [show ihtPenaltyStress μ pen ξ - ihtCubicStress μ ξ =
      (2 * μ / (ξ + 2)) * (yP - yS) * (yP ^ 2 + yP * yS + yS ^ 2 - yP - yS + 1) by
    rw [ihtPenaltyStress_apply, hpen_rel, hc_eq]; ring,
    abs_mul, abs_mul, abs_div, abs_of_pos (by positivity), abs_of_pos (by linarith : 0 < ξ + 2)]
  exact (mul_le_mul (mul_le_mul (div_le_self (by positivity) ha.le)
    (abs_ihtPenaltyRoot_sub_ihtRatio_le hμ hξ hpen) (abs_nonneg _) (by positivity)) (abs_le.mpr
    ⟨by nlinarith [hyP.1, hyP.2, hyS.1, hyS.2], by nlinarith [hyP.1, hyP.2, hyS.1, hyS.2]⟩ :
    |yP ^ 2 + yP * yS + yS ^ 2 - yP - yS + 1| ≤ 6) (abs_nonneg _) (by positivity)).trans_eq
    (by rw [div_eq_mul_inv]; ring)

/-- Every `C¹` function on `[0, L]` with `u 0 = uBar` and uniform stretch lower bound
`δ ≤ 1 + deriv u` on `(0, L)` is an admissible `H¹(0, L)` displacement. -/
theorem isAdmissibleDisplacement_of_contDiffOn {L uBar : ℝ} {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc 0 L)) (hu0 : u 0 = uBar)
    (hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ioo 0 L, δ ≤ 1 + deriv u x) :
    IsAdmissibleDisplacement L uBar u := by
  obtain ⟨δ, hδ, hpos'⟩ := hpos; refine (isAdmissibleDisplacement_iff L uBar u).mpr
    ⟨TauCeti.isInH1Interval_of_contDiffOn (Complex.ofRealCLM.contDiff.comp_contDiffOn hu),
      hu0, δ, hδ, by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; exact hpos' x hx⟩

private lemma exists_stretch_lower_of_adm_contDiffOn {L uBar : ℝ} {u : ℝ → ℝ} (hL : 0 < L)
    (hu_adm : IsAdmissibleDisplacement L uBar u) (hu : ContDiffOn ℝ 1 u (Icc 0 L)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc 0 L, δ ≤ 1 + derivWithin u (Icc 0 L) x := by
  rcases (isAdmissibleDisplacement_iff L uBar u).mp hu_adm with ⟨_, _, δ, hδ, hu_ae⟩
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩; by_contra hlt; push Not at hlt
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (((continuousOn_const (c :=
    (1 : ℝ))).add (hu.continuousOn_derivWithin (uniqueDiffOn_Icc hL) le_rfl)) y hy)
    (δ - (1 + derivWithin u (Icc 0 L) y)) (by linarith)
  set c := max (0 : ℝ) (y - r / 2); set d := min L (y + r / 2)
  have hcd : c < d := by simp only [c, d, lt_min_iff, max_lt_iff]; exact
    ⟨⟨hL, by linarith [hy.1, hy.2]⟩, ⟨by linarith [hy.1, hy.2], by linarith⟩⟩
  have hsub : Ioo c d ⊆ Ioo 0 L :=
    fun z hz ↦ ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩
  have h_empty : ∀ᵐ z ∂volume, z ∉ Ioo c d :=
    ((ae_restrict_iff' measurableSet_Ioo).mp hu_ae).mono fun z hz hzm ↦ by
      have hz' := hsub hzm; have hge := hz hz'; rw [deriv_eq_derivWithin_Ioo hL hu hz'] at hge
      have hdist := hball (Ioo_subset_Icc_self hz') (by rw [Real.dist_eq, abs_lt]; exact
        ⟨by linarith [(le_max_right (0 : ℝ) (y - r / 2)).trans_lt hzm.1],
          by linarith [hzm.2.trans_le (min_le_right L (y + r / 2))]⟩)
      rw [Real.dist_eq, abs_lt] at hdist; dsimp only [Pi.add_apply] at hdist; linarith
  have hnull : volume (Ioo c d) = 0 := by rw [ae_iff] at h_empty; convert h_empty using 2; ext; simp
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull; linarith

private lemma integral_stress_mul_deriv_eq_of_isMinimizer {L uBar pBar : ℝ} {B u v W P : ℝ → ℝ}
    (hL : 0 ≤ L) (hB : ContinuousOn B (Icc 0 L)) (hu_adm : IsAdmissibleDisplacement L uBar u)
    (hu : ContDiffOn ℝ 1 u (Icc 0 L)) (hv : ContDiffOn ℝ 1 v (Icc 0 L)) (hv0 : v 0 = 0)
    (hW : ∀ ξ, -1 < ξ → HasDerivAt W (P ξ) ξ) (hP : ContinuousOn P (Ioi (-1 : ℝ)))
    (hmin : ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
      (∫ x in (0 : ℝ)..L, (W (deriv u x) - B x * u x)) - pBar * u L ≤
        (∫ x in (0 : ℝ)..L, (W (deriv w x) - B x * w x)) - pBar * w L) :
    (∫ x in (0 : ℝ)..L, P (deriv u x) * deriv v x) =
      (∫ x in (0 : ℝ)..L, B x * v x) + pBar * v L := by
  rcases hL.eq_or_lt with rfl | hL_pos; · simp [hv0]
  obtain ⟨δ, hδ, hu_ge⟩ := exists_stretch_lower_of_adm_contDiffOn hL_pos hu_adm hu
  have hu_dc := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hL_pos) le_rfl
  have hv_dc := hv.continuousOn_derivWithin (uniqueDiffOn_Icc hL_pos) le_rfl
  obtain ⟨xv, _, hmax_v⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL) hv_dc.abs
  obtain ⟨xu, _, hmax_u⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL) hu_dc.abs
  set M := max |derivWithin v (Icc 0 L) xv| 0; set Mu := max |derivWithin u (Icc 0 L) xu| 0
  set r := δ / (2 * (M + 1)); have hr : 0 < r := by positivity
  have hprod_le (t) (ht : t ∈ Icc (-r) r) (x) (hx : x ∈ Icc 0 L) :
      |t * derivWithin v (Icc 0 L) x| ≤ δ / 2 := by
    have hv_le : |derivWithin v (Icc 0 L) x| ≤ M + 1 :=
      ((hmax_v hx).trans (le_max_left _ _)).trans (le_add_of_nonneg_right zero_le_one)
    calc |t * derivWithin v (Icc 0 L) x| = |t| * |derivWithin v (Icc 0 L) x| := abs_mul _ _
      _ ≤ r * (M + 1) := mul_le_mul (abs_le.mpr ht) hv_le (abs_nonneg _) hr.le
      _ = δ / 2 := by dsimp [r]; field_simp [show M + 1 ≠ 0 by positivity]
  have hloc_min : IsLocalMin (fun t : ℝ ↦ (∫ x in (0 : ℝ)..L,
      (W (deriv (fun s ↦ u s + t * v s) x) - B x * (u x + t * v x))) -
        pBar * (u L + t * v L)) 0 :=
    eventually_of_mem (Icc_mem_nhds (show -r < 0 by linarith) hr) fun t ht ↦ by
      simpa only [zero_mul, add_zero] using hmin (fun s ↦ u s + t * v s)
        (isAdmissibleDisplacement_of_contDiffOn (hu.add (contDiffOn_const.mul hv))
          (by simp [((isAdmissibleDisplacement_iff L uBar u).mp hu_adm).2.1, hv0])
          ⟨δ / 2, half_pos hδ, fun x hx ↦ by
            rw [((hasDerivAt_of_contDiff hu hx).fun_add
                ((hasDerivAt_of_contDiff hv hx).const_mul t)).deriv,
              deriv_eq_derivWithin_Ioo hL_pos hu hx, deriv_eq_derivWithin_Ioo hL_pos hv hx]
            linarith [hu_ge x (Ioo_subset_Icc_self hx),
              (abs_le.mp (hprod_le t ht x (Ioo_subset_Icc_self hx))).1]⟩)
  have hW_c : ContinuousOn W (Ioi (-1 : ℝ)) :=
    fun ξ hξ ↦ (hW ξ (mem_Ioi.mp hξ)).continuousAt.continuousWithinAt
  let F (t x : ℝ) := W (deriv u x + t * deriv v x) - B x * (u x + t * v x)
  let F' (t x : ℝ) := P (deriv u x + t * deriv v x) * deriv v x - B x * v x
  have hmem (t) (ht : t ∈ Icc (-r) r) (x) (hx : x ∈ Icc 0 L) :
      derivWithin u (Icc 0 L) x + t * derivWithin v (Icc 0 L) x ∈ Ioi (-1 : ℝ) :=
    mem_Ioi.mpr (by linarith [hu_ge x hx, (abs_le.mp (hprod_le t ht x hx)).1])
  have hu_I (x) (hx : x ∈ Icc 0 L) : derivWithin u (Icc 0 L) x ∈ Ioi (-1 : ℝ) :=
    mem_Ioi.mpr (by linarith [hu_ge x hx])
  have hae : ∀ᵐ x ∂volume.restrict (Ioc 0 L), x ∈ Ioo 0 L :=
    (ae_restrict_iff' measurableSet_Ioc).mpr ((ae_ne L).mono fun _ hL hx ↦ ⟨hx.1, hx.2.lt_of_ne hL⟩)
  obtain ⟨ξP, _, hmax_P⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by
    linarith [le_max_right |derivWithin u (Icc 0 L) xu| 0] : δ / 2 - 1 ≤ Mu + δ / 2))
    (hP.mono fun ξ hξ ↦ by rw [mem_Ioi]; linarith [hξ.1]).abs
  obtain ⟨xB, _, hmax_B⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL)
    (hB.mul hv.continuousOn).abs
  let C : ℝ := max |P ξP| 0 * M + max |B xB * v xB| 0
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioc 0 L))
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Icc (-r) r) (bound := fun _ ↦ C)
    (Icc_mem_nhds (by linarith) hr) (eventually_of_mem (Icc_mem_nhds (show -r < 0 by linarith) hr)
      fun t ht ↦ aeSM_Ioc_of_contOn ((hW_c.comp (hu_dc.add (continuousOn_const.mul hv_dc))
        (hmem t ht)).sub (hB.mul (hu.continuousOn.add ((continuousOn_const : ContinuousOn
          (fun _ ↦ t) (Icc 0 L)).mul hv.continuousOn)))) (hae.mono fun x hx ↦ by
        simp [F, deriv_eq_derivWithin_Ioo hL_pos hu hx, deriv_eq_derivWithin_Ioo hL_pos hv hx]))
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp (((hW_c.comp hu_dc hu_I).sub
      (hB.mul hu.continuousOn)).intervalIntegrable_of_Icc (μ := volume) hL)).congr
      (hae.mono fun x hx ↦ by simp [F, deriv_eq_derivWithin_Ioo hL_pos hu hx]))
    (aeSM_Ioc_of_contOn (((hP.comp hu_dc hu_I).mul hv_dc).sub (hB.mul hv.continuousOn))
      (hae.mono fun x hx ↦ by
        simp [F', deriv_eq_derivWithin_Ioo hL_pos hu hx, deriv_eq_derivWithin_Ioo hL_pos hv hx]))
    (hae.mono fun x hx t ht ↦ by
      have hx' := Ioo_subset_Icc_self hx; have hdu := deriv_eq_derivWithin_Ioo hL_pos hu hx
      have hdv := deriv_eq_derivWithin_Ioo hL_pos hv hx
      have hp_le := abs_le.mp (hprod_le t ht x hx')
      have hu_le := abs_le.mp ((hmax_u hx').trans (le_max_left _ (0 : ℝ)))
      have hP_le : |P (deriv u x + t * deriv v x)| ≤ max |P ξP| 0 := (hmax_P (by
        rw [hdu, hdv]; exact ⟨by linarith [hu_ge x hx'], by linarith⟩)).trans (le_max_left _ _)
      have hv_le : |deriv v x| ≤ M := hdv.symm ▸ (hmax_v hx').trans (le_max_left _ _)
      have hBv_le : |B x * v x| ≤ max |B xB * v xB| 0 := by
        simpa only [Pi.mul_apply] using (hmax_B hx').trans (le_max_left _ (0 : ℝ))
      exact (norm_sub_le _ _).trans (add_le_add (by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hP_le hv_le (abs_nonneg _) (le_max_right _ _))
        (by simpa only [Real.norm_eq_abs] using hBv_le)))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hae.mono fun x hx t ht ↦ by
      have hpos : -1 < deriv u x + t * deriv v x := by
        rw [deriv_eq_derivWithin_Ioo hL_pos hu hx, deriv_eq_derivWithin_Ioo hL_pos hv hx]
        exact hmem t ht x (Ioo_subset_Icc_self hx)
      exact (((hW _ hpos).comp t (((hasDerivAt_const t (deriv u x)).add
        ((hasDerivAt_id' t).mul_const (deriv v x))).congr_deriv (by ring))).sub
        ((((hasDerivAt_const t (u x)).add ((hasDerivAt_id' t).mul_const (v x))).const_mul
          (B x)).congr_deriv (by ring))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))).2
  have hmain_int : HasDerivAt (fun t : ℝ ↦ (∫ x in (0 : ℝ)..L,
      (W (deriv (fun s ↦ u s + t * v s) x) - B x * (u x + t * v x))) - pBar * (u L + t * v L))
      ((∫ x in (0 : ℝ)..L, F' 0 x) - pBar * v L) 0 :=
    ((hmain.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      rw [intervalIntegral.integral_of_le hL]
      exact integral_congr_ae (hae.mono fun x hx ↦ by simp [F, ((hasDerivAt_of_contDiff hu hx
        ).fun_add ((hasDerivAt_of_contDiff hv hx).const_mul t)).deriv]))).congr_deriv
      (intervalIntegral.integral_of_le hL).symm).sub ((((hasDerivAt_const (0 : ℝ) (u L)).add
        ((hasDerivAt_id' 0).mul_const (v L))).const_mul pBar).congr_deriv (by ring))
  have hF'0_eq : (∫ x in (0 : ℝ)..L, F' 0 x) =
      (∫ x in (0 : ℝ)..L, P (deriv u x) * deriv v x) - ∫ x in (0 : ℝ)..L, B x * v x := by
    simp only [F', zero_mul, add_zero]
    exact intervalIntegral.integral_sub (intervalIntegrable_comp_deriv_mul hL_pos hu hv hP
      fun x hx ↦ by linarith [hu_ge x hx]) ((hB.mul hv.continuousOn).intervalIntegrable_of_Icc hL)
  linarith [hloc_min.hasDerivAt_eq_zero hmain_int, hF'0_eq]

/-- First-variation equilibrium identity at any `C¹` admissible minimizer of
`ihtPenaltyReducedEnergy1D`. -/
theorem integral_ihtPenaltyStress_mul_deriv_eq_of_isMinimizer {L μ pBar uBar pen : ℝ}
    {B u v : ℝ → ℝ} (hL : 0 ≤ L) (hμ : 0 < μ) (hpen : 12 * μ ≤ pen)
    (hB : ContinuousOn B (Icc 0 L)) (hu_adm : IsAdmissibleDisplacement L uBar u)
    (hu : ContDiffOn ℝ 1 u (Icc 0 L)) (hv : ContDiffOn ℝ 1 v (Icc 0 L)) (hv0 : v 0 = 0)
    (hmin : ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
      ihtPenaltyReducedEnergy1D L μ pBar pen B u ≤ ihtPenaltyReducedEnergy1D L μ pBar pen B w) :
    (∫ x in (0 : ℝ)..L, ihtPenaltyStress μ pen (deriv u x) * deriv v x) =
      (∫ x in (0 : ℝ)..L, B x * v x) + pBar * v L :=
  integral_stress_mul_deriv_eq_of_isMinimizer hL hB hu_adm hu hv hv0
    (fun _ hξ ↦ hasDerivAt_ihtPenaltyReducedDensity hμ hξ hpen) (fun ξ hξ ↦
      (hasDerivAt_ihtPenaltyStress hμ (mem_Ioi.mp hξ) hpen).continuousAt.continuousWithinAt)
    fun w hw ↦ by simpa only [ihtPenaltyReducedEnergy1D_apply] using hmin w hw

/-- First-variation equilibrium identity at any `C¹` admissible minimizer of `ihtCubicEnergy1D`. -/
theorem integral_ihtCubicStress_mul_deriv_eq_of_isMinimizer {L μ pBar uBar : ℝ}
    {B u v : ℝ → ℝ} (hL : 0 ≤ L) (hB : ContinuousOn B (Icc 0 L))
    (hu_adm : IsAdmissibleDisplacement L uBar u) (hu : ContDiffOn ℝ 1 u (Icc 0 L))
    (hv : ContDiffOn ℝ 1 v (Icc 0 L)) (hv0 : v 0 = 0)
    (hmin : ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
      ihtCubicEnergy1D L μ pBar B u ≤ ihtCubicEnergy1D L μ pBar B w) :
    (∫ x in (0 : ℝ)..L, ihtCubicStress μ (deriv u x) * deriv v x) =
      (∫ x in (0 : ℝ)..L, B x * v x) + pBar * v L :=
  integral_stress_mul_deriv_eq_of_isMinimizer hL hB hu_adm hu hv hv0
    (fun _ hξ ↦ hasDerivAt_ihtCubicDensity μ hξ)
    (fun ξ hξ ↦ (hasDerivAt_ihtCubicStress μ (mem_Ioi.mp hξ)).continuousAt.continuousWithinAt)
    fun w hw ↦ by simpa only [ihtCubicEnergy1D_apply] using hmin w hw

private lemma integral_abs_deriv_le_sqrt_mul_h10SemiNorm {L x : ℝ} (hL : 0 ≤ L) {v : ℝ → ℝ}
    (hx : 0 ≤ x) (hxL : x ≤ L) (hv : ContDiffOn ℝ 1 v (Icc 0 L)) :
    ∫ s in (0 : ℝ)..x, |deriv v s| ≤ Real.sqrt L * h10SemiNorm L v := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [intervalIntegral.integral_same, h10SemiNorm_apply]; positivity
  have hi_x := intervalIntegrable_deriv_sq hx (hv.mono (Icc_subset_Icc_right hxL))
  obtain ⟨hi_v, _⟩ := integral_deriv_of_contDiff hx (hv.mono (Icc_subset_Icc_right hxL))
  have hsq_mono : (∫ s in (0 : ℝ)..x, (deriv v s) ^ 2) ≤ ∫ s in (0 : ℝ)..L, (deriv v s) ^ 2 := by
    linarith [intervalIntegral.integral_add_adjacent_intervals hi_x
      (intervalIntegrable_deriv_sq hxL (hv.mono (Icc_subset_Icc_left hx))),
      intervalIntegral.integral_nonneg (μ := volume) hxL (f := fun s ↦ (deriv v s) ^ 2)
        fun s _ ↦ sq_nonneg (deriv v s)]
  set M := ∫ s in (0 : ℝ)..x, |deriv v s|; set C := ∫ s in (0 : ℝ)..x, (deriv v s) ^ 2
  have hnn := intervalIntegral.integral_nonneg (μ := volume) hx
    (f := fun s ↦ (M / x - |deriv v s|) ^ 2) fun _ _ ↦ sq_nonneg _
  rw [show (fun s ↦ (M / x - |deriv v s|) ^ 2) = fun s ↦ (M / x) ^ 2 -
      2 * (M / x) * |deriv v s| + (deriv v s) ^ 2 by funext s; ring_nf; simp [sq_abs],
    intervalIntegral.integral_add (intervalIntegrable_const.sub (hi_v.abs.const_mul _)) hi_x,
    intervalIntegral.integral_sub intervalIntegrable_const (hi_v.abs.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul] at hnn
  have hq := mul_nonneg (by linarith only [hnn] : 0 ≤ (M / x) ^ 2 * x - 2 * (M / x) * M + C)
    hx_pos.le
  rw [show ((M / x) ^ 2 * x - 2 * (M / x) * M + C) * x = x * C - M ^ 2 by
    field_simp [hx_pos.ne']; ring] at hq
  have hsq : M ^ 2 ≤ (Real.sqrt L * h10SemiNorm L v) ^ 2 :=
    (mul_le_mul hxL hsq_mono (intervalIntegral.integral_nonneg hx fun _ _ ↦ sq_nonneg _) hL
      |>.trans' (by linarith)).trans_eq (by rw [h10SemiNorm_apply, mul_pow, Real.sq_sqrt hL,
        Real.sq_sqrt (intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _)])
  exact (abs_le_of_sq_le_sq' hsq (by rw [h10SemiNorm_apply]; positivity)).2

private lemma isBigO_inv_of_le {C : ℝ} {f : ℝ → ℝ}
    (h : ∀ᶠ pen in Filter.atTop, |f pen| ≤ C / pen) :
    f =O[Filter.atTop] (fun pen : ℝ ↦ pen⁻¹) := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_gt_atTop 0, h] with pen hp0 hle
  simpa only [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp0), div_eq_mul_inv] using hle

/-- `H¹₀` displacement-gradient error bound between penalized and exact-constraint IHT minimizers
over `IsAdmissibleDisplacement L uBar`. -/
theorem h10SemiNorm_sub_le_of_isMinimizer {L μ pBar uBar pen : ℝ} {B uP uN : ℝ → ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hpen : 12 * μ ≤ pen) (hB : ContinuousOn B (Icc 0 L))
    (huP_adm : IsAdmissibleDisplacement L uBar uP)
    (huN_adm : IsAdmissibleDisplacement L uBar uN)
    (huP : ContDiffOn ℝ 1 uP (Icc 0 L)) (huN : ContDiffOn ℝ 1 uN (Icc 0 L))
    (hminP : ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
      ihtPenaltyReducedEnergy1D L μ pBar pen B uP ≤ ihtPenaltyReducedEnergy1D L μ pBar pen B w)
    (hminN : ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
      ihtCubicEnergy1D L μ pBar B uN ≤ ihtCubicEnergy1D L μ pBar B w) :
    h10SemiNorm L (fun x ↦ uP x - uN x) ≤ Real.sqrt L * (48 * μ / pen) := by
  rcases hL.eq_or_lt with rfl | hL_pos; · simp [h10SemiNorm_apply]
  obtain ⟨_, _, huP_ge⟩ := exists_stretch_lower_of_adm_contDiffOn hL_pos huP_adm huP
  obtain ⟨_, _, huN_ge⟩ := exists_stretch_lower_of_adm_contDiffOn hL_pos huN_adm huN
  let v : ℝ → ℝ := fun x ↦ uP x - uN x; have hv := huP.sub huN
  have hv0 : v 0 = 0 := sub_eq_zero.mpr (((isAdmissibleDisplacement_iff _ _ _).mp huP_adm).2.1.trans
    ((isAdmissibleDisplacement_iff _ _ _).mp huN_adm).2.1.symm)
  have hfvP := integral_ihtPenaltyStress_mul_deriv_eq_of_isMinimizer hL hμ hpen hB huP_adm huP hv
    hv0 hminP
  have hfvN := integral_ihtCubicStress_mul_deriv_eq_of_isMinimizer hL hB huN_adm huN hv hv0 hminN
  have hP_str (x) (hx : x ∈ Ioo 0 L) : -1 < deriv uP x := by
    rw [deriv_eq_derivWithin_Ioo hL_pos huP hx]; linarith [huP_ge x (Ioo_subset_Icc_self hx)]
  have hN_str (x) (hx : x ∈ Ioo 0 L) : -1 < deriv uN x := by
    rw [deriv_eq_derivWithin_Ioo hL_pos huN hx]; linarith [huN_ge x (Ioo_subset_Icc_self hx)]
  have hCC : ContinuousOn (ihtCubicStress μ) (Ioi (-1 : ℝ)) := fun ξ hξ ↦
    (hasDerivAt_ihtCubicStress μ (mem_Ioi.mp hξ)).continuousAt.continuousWithinAt
  have hi_PP := intervalIntegrable_comp_deriv_mul hL_pos huP hv (fun ξ hξ ↦
    (hasDerivAt_ihtPenaltyStress hμ (mem_Ioi.mp hξ) hpen).continuousAt.continuousWithinAt)
    fun x hx ↦ by linarith [huP_ge x hx]
  have hi_CP := intervalIntegrable_comp_deriv_mul hL_pos huP hv hCC fun x hx ↦ by
    linarith [huP_ge x hx]
  have hi_CN := intervalIntegrable_comp_deriv_mul hL_pos huN hv hCC fun x hx ↦ by
    linarith [huN_ge x hx]
  have hmono_int : (∫ x in (0 : ℝ)..L,
      (ihtCubicStress μ (deriv uP x) - ihtCubicStress μ (deriv uN x)) * deriv v x) =
      ∫ x in (0 : ℝ)..L,
        (ihtCubicStress μ (deriv uP x) - ihtPenaltyStress μ pen (deriv uP x)) * deriv v x := by
    simp_rw [sub_mul]; rw [intervalIntegral.integral_sub hi_CP hi_CN,
      intervalIntegral.integral_sub hi_CP hi_PP, hfvP, hfvN]
  have hlo_int : μ * ∫ x in (0 : ℝ)..L, (deriv v x) ^ 2 ≤ ∫ x in (0 : ℝ)..L,
      (ihtCubicStress μ (deriv uP x) - ihtCubicStress μ (deriv uN x)) * deriv v x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_ae_restrict hL ((intervalIntegrable_deriv_sq hL
      hv).const_mul μ) (by simpa only [sub_mul] using hi_CP.sub hi_CN) (ae_Icc_of_Ioo fun x hx ↦ ?_)
    dsimp only [v]
    rw [((hasDerivAt_of_contDiff huP hx).fun_sub (hasDerivAt_of_contDiff huN hx)).deriv]
    nlinarith [ihtCubicDensity_sub_ge hμ (hP_str x hx) (hN_str x hx),
      ihtCubicDensity_sub_ge hμ (hN_str x hx) (hP_str x hx)]
  obtain ⟨hi_v, _⟩ := integral_deriv_of_contDiff hL hv
  have hhi_int : (∫ x in (0 : ℝ)..L, (ihtCubicStress μ (deriv uP x) -
      ihtPenaltyStress μ pen (deriv uP x)) * deriv v x) ≤ (48 * μ ^ 2 / pen) *
      ∫ x in (0 : ℝ)..L, |deriv v x| := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_ae_restrict hL
      (by simpa only [sub_mul] using hi_CP.sub hi_PP) (hi_v.abs.const_mul _)
      (ae_Icc_of_Ioo fun x hx ↦ (le_abs_self _).trans (by
        rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_right
          (abs_ihtPenaltyStress_sub_ihtCubicStress_le hμ (hP_str x hx) hpen) (abs_nonneg _)))
  have hp : 0 < pen := by linarith
  have hsq_eq : (h10SemiNorm L v) ^ 2 = ∫ x in (0 : ℝ)..L, (deriv v x) ^ 2 := by
    rw [h10SemiNorm_apply, Real.sq_sqrt (intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _)]
  have hmain : μ * (h10SemiNorm L v) ^ 2 ≤ (48 * μ ^ 2 / pen) * (Real.sqrt L * h10SemiNorm L v) :=
    (hsq_eq ▸ hlo_int.trans (hmono_int ▸ hhi_int)).trans (mul_le_mul_of_nonneg_left
      (integral_abs_deriv_le_sqrt_mul_h10SemiNorm hL hL le_rfl hv) (by positivity))
  rcases (by rw [h10SemiNorm_apply]; exact Real.sqrt_nonneg _ : 0 ≤ h10SemiNorm L v).eq_or_lt with
    h0 | hpos
  · dsimp only [v] at h0; rw [← h0]; positivity
  · rw [sq] at hmain; exact le_of_mul_le_mul_right (le_of_mul_le_mul_left
      (hmain.trans_eq (by ring)) hμ) hpos

/-- Asymptotic `O(pen⁻¹)` `H¹₀` displacement-gradient convergence for minimizers as `pen → ∞`. -/
theorem h10SemiNorm_sub_isBigO_of_isMinimizer {L μ pBar uBar : ℝ} {B : ℝ → ℝ}
    {uP : ℝ → ℝ → ℝ} {uN : ℝ → ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hB : ContinuousOn B (Icc 0 L))
    (huP_adm : ∀ᶠ pen in Filter.atTop, IsAdmissibleDisplacement L uBar (uP pen))
    (huN_adm : IsAdmissibleDisplacement L uBar uN)
    (huP : ∀ᶠ pen in Filter.atTop, ContDiffOn ℝ 1 (uP pen) (Icc 0 L))
    (huN : ContDiffOn ℝ 1 uN (Icc 0 L))
    (hminP : ∀ᶠ pen in Filter.atTop, ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
      ihtPenaltyReducedEnergy1D L μ pBar pen B (uP pen) ≤
        ihtPenaltyReducedEnergy1D L μ pBar pen B w)
    (hminN : ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
      ihtCubicEnergy1D L μ pBar B uN ≤ ihtCubicEnergy1D L μ pBar B w) :
    (fun pen ↦ h10SemiNorm L (fun x ↦ uP pen x - uN x)) =O[Filter.atTop] (fun pen : ℝ ↦ pen⁻¹) :=
  isBigO_inv_of_le (C := Real.sqrt L * (48 * μ)) <| (Filter.eventually_ge_atTop (12 * μ)).and
    (huP_adm.and (huP.and hminP)) |>.mono fun _ ⟨hp, h1, h2, h3⟩ ↦ by
      rw [abs_of_nonneg (by rw [h10SemiNorm_apply]; exact Real.sqrt_nonneg _)]
      exact (h10SemiNorm_sub_le_of_isMinimizer hL hμ hp hB h1 huN_adm h2 huN h3 hminN).trans_eq
        (by ring)

/-- `H¹₀` displacement-gradient error bound between penalized and exact-constraint IHT solutions
assuming pointwise constitutive stress equality. -/
theorem h10SemiNorm_sub_le_of_ihtPenalty_stress_eq {L μ pen : ℝ} {uP uN : ℝ → ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hpen : 12 * μ ≤ pen)
    (huP : ContDiffOn ℝ 1 uP (Icc 0 L)) (huN : ContDiffOn ℝ 1 uN (Icc 0 L))
    (hP : ∀ x ∈ Ioo 0 L, -1 < deriv uP x) (hN : ∀ x ∈ Ioo 0 L, -1 < deriv uN x)
    (heq : ∀ x ∈ Ioo 0 L, ihtPenaltyStress μ pen (deriv uP x) = ihtCubicStress μ (deriv uN x)) :
    h10SemiNorm L (fun x ↦ uP x - uN x) ≤ Real.sqrt L * (48 * μ / pen) := by
  rw [h10SemiNorm_apply]; have hp : 0 < pen := by linarith
  rcases hL.eq_or_lt with rfl | _; · simp
  have hle := intervalIntegral.integral_mono_ae_restrict hL (intervalIntegrable_deriv_sq hL
    (huP.sub huN)) (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (48 * μ / pen) ^ 2)
    volume 0 L) (ae_Icc_of_Ioo fun x hx ↦ by
      have hm := ihtCubicStress_strong_monotone hμ (hP x hx) (hN x hx)
      rw [← heq x hx, abs_sub_comm (ihtCubicStress μ (deriv uP x))] at hm
      have habs := le_of_mul_le_mul_left (hm.trans ((abs_ihtPenaltyStress_sub_ihtCubicStress_le
        hμ (hP x hx) hpen).trans_eq (by ring : 48 * μ ^ 2 / pen = μ * (48 * μ / pen)))) hμ
      dsimp only
      rw [((hasDerivAt_of_contDiff huP hx).fun_sub (hasDerivAt_of_contDiff huN hx)).deriv, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt L * (48 * μ / pen))]
  exact Real.sqrt_le_sqrt (hle.trans_eq (by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_pow, Real.sq_sqrt hL]))

/-- Asymptotic `O(pen⁻¹)` `H¹₀` displacement-gradient convergence as `pen → ∞`. -/
theorem h10SemiNorm_sub_isBigO_of_ihtPenalty_stress_eq {L μ : ℝ} {uP : ℝ → ℝ → ℝ} {uN : ℝ → ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ)
    (huP : ∀ᶠ pen in Filter.atTop, ContDiffOn ℝ 1 (uP pen) (Icc 0 L))
    (huN : ContDiffOn ℝ 1 uN (Icc 0 L))
    (hP : ∀ᶠ pen in Filter.atTop, ∀ x ∈ Ioo 0 L, -1 < deriv (uP pen) x)
    (hN : ∀ x ∈ Ioo 0 L, -1 < deriv uN x)
    (heq : ∀ᶠ pen in Filter.atTop,
      ∀ x ∈ Ioo 0 L, ihtPenaltyStress μ pen (deriv (uP pen) x) = ihtCubicStress μ (deriv uN x)) :
    (fun pen ↦ h10SemiNorm L (fun x ↦ uP pen x - uN x)) =O[Filter.atTop] (fun pen : ℝ ↦ pen⁻¹) :=
  isBigO_inv_of_le (C := Real.sqrt L * (48 * μ)) <| (Filter.eventually_ge_atTop (12 * μ)).and
    (huP.and (hP.and heq)) |>.mono fun _ ⟨hp, h1, h2, h3⟩ ↦ by
      rw [abs_of_nonneg (by rw [h10SemiNorm_apply]; exact Real.sqrt_nonneg _)]
      exact (h10SemiNorm_sub_le_of_ihtPenalty_stress_eq hL hμ hp h1 huN h2 hN h3).trans_eq (by ring)

/-- One-dimensional Poincaré inequality `|v x| ≤ √L * ‖v'‖_{L²(0, L)}` for `v 0 = 0`, `v ∈ C¹`. -/
theorem abs_le_sqrt_mul_h10SemiNorm {L x : ℝ} {v : ℝ → ℝ} (hL : 0 ≤ L) (hx : x ∈ Icc 0 L)
    (hv0 : v 0 = 0) (hv : ContDiffOn ℝ 1 v (Icc 0 L)) :
    |v x| ≤ Real.sqrt L * h10SemiNorm L v := by
  rcases hx.1.eq_or_lt with rfl | _; · rw [hv0, abs_zero, h10SemiNorm_apply]; positivity
  obtain ⟨_, hftc⟩ := integral_deriv_of_contDiff hx.1 (hv.mono (Icc_subset_Icc_right hx.2))
  exact ((show |v x| ≤ ∫ s in (0 : ℝ)..x, |deriv v s| by
    rw [show v x = ∫ s in (0 : ℝ)..x, deriv v s by rw [hftc, hv0, sub_zero]]
    exact intervalIntegral.abs_integral_le_integral_abs hx.1)).trans
    (integral_abs_deriv_le_sqrt_mul_h10SemiNorm hL hx.1 hx.2 hv)

private lemma abs_sub_le_of_h10_bound {L C x : ℝ} {uP uN : ℝ → ℝ} (hL : 0 ≤ L)
    (hx : x ∈ Icc 0 L) (h0 : uP 0 = uN 0) (huP : ContDiffOn ℝ 1 uP (Icc 0 L))
    (huN : ContDiffOn ℝ 1 uN (Icc 0 L))
    (hh10 : h10SemiNorm L (fun s ↦ uP s - uN s) ≤ Real.sqrt L * C) : |uP x - uN x| ≤ L * C :=
  ((abs_le_sqrt_mul_h10SemiNorm hL hx (by simp [h0]) (huP.sub huN)).trans
    (mul_le_mul_of_nonneg_left hh10 (Real.sqrt_nonneg _))).trans_eq
    (by rw [← mul_assoc, ← sq, Real.sq_sqrt hL])

/-- `L^∞` `O(pen⁻¹)` displacement error bound for IHT minimizers combining `h10SemiNorm` and the
1D Poincaré bound. -/
theorem abs_sub_le_of_isMinimizer {L μ pBar uBar pen x : ℝ} {B uP uN : ℝ → ℝ}
    (hL : 0 ≤ L) (hx : x ∈ Icc 0 L) (hμ : 0 < μ) (hpen : 12 * μ ≤ pen)
    (hB : ContinuousOn B (Icc 0 L)) (huP_adm : IsAdmissibleDisplacement L uBar uP)
    (huN_adm : IsAdmissibleDisplacement L uBar uN)
    (huP : ContDiffOn ℝ 1 uP (Icc 0 L)) (huN : ContDiffOn ℝ 1 uN (Icc 0 L))
    (hminP : ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
      ihtPenaltyReducedEnergy1D L μ pBar pen B uP ≤ ihtPenaltyReducedEnergy1D L μ pBar pen B w)
    (hminN : ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
      ihtCubicEnergy1D L μ pBar B uN ≤ ihtCubicEnergy1D L μ pBar B w) :
    |uP x - uN x| ≤ L * (48 * μ / pen) :=
  abs_sub_le_of_h10_bound hL hx (((isAdmissibleDisplacement_iff _ _ _).mp huP_adm).2.1.trans
    ((isAdmissibleDisplacement_iff _ _ _).mp huN_adm).2.1.symm) huP huN
    (h10SemiNorm_sub_le_of_isMinimizer hL hμ hpen hB huP_adm huN_adm huP huN hminP hminN)

/-- Asymptotic `O(pen⁻¹)` pointwise (`L^∞`) displacement convergence for minimizers as
`pen → ∞`. -/
theorem abs_sub_isBigO_of_isMinimizer {L μ pBar uBar x : ℝ} {B : ℝ → ℝ}
    {uP : ℝ → ℝ → ℝ} {uN : ℝ → ℝ}
    (hL : 0 ≤ L) (hx : x ∈ Icc 0 L) (hμ : 0 < μ) (hB : ContinuousOn B (Icc 0 L))
    (huP_adm : ∀ᶠ pen in Filter.atTop, IsAdmissibleDisplacement L uBar (uP pen))
    (huN_adm : IsAdmissibleDisplacement L uBar uN)
    (huP : ∀ᶠ pen in Filter.atTop, ContDiffOn ℝ 1 (uP pen) (Icc 0 L))
    (huN : ContDiffOn ℝ 1 uN (Icc 0 L))
    (hminP : ∀ᶠ pen in Filter.atTop, ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
      ihtPenaltyReducedEnergy1D L μ pBar pen B (uP pen) ≤
        ihtPenaltyReducedEnergy1D L μ pBar pen B w)
    (hminN : ∀ w : ℝ → ℝ, IsAdmissibleDisplacement L uBar w →
      ihtCubicEnergy1D L μ pBar B uN ≤ ihtCubicEnergy1D L μ pBar B w) :
    (fun pen ↦ uP pen x - uN x) =O[Filter.atTop] (fun pen : ℝ ↦ pen⁻¹) :=
  isBigO_inv_of_le (C := L * (48 * μ)) <| (Filter.eventually_ge_atTop (12 * μ)).and
    (huP_adm.and (huP.and hminP)) |>.mono fun _ ⟨hp, h1, h2, h3⟩ ↦
      (abs_sub_le_of_isMinimizer hL hx hμ hp hB h1 huN_adm h2 huN h3 hminN).trans_eq (by ring)

/-- `L^∞` `O(pen⁻¹)` displacement error bound combining `h10SemiNorm` and the 1D Poincaré bound. -/
theorem abs_sub_le_of_ihtPenalty_stress_eq {L μ pen x : ℝ} {uP uN : ℝ → ℝ}
    (hL : 0 ≤ L) (hx : x ∈ Icc 0 L) (hμ : 0 < μ) (hpen : 12 * μ ≤ pen) (h0 : uP 0 = uN 0)
    (huP : ContDiffOn ℝ 1 uP (Icc 0 L)) (huN : ContDiffOn ℝ 1 uN (Icc 0 L))
    (hP : ∀ s ∈ Ioo 0 L, -1 < deriv uP s) (hN : ∀ s ∈ Ioo 0 L, -1 < deriv uN s)
    (heq : ∀ s ∈ Ioo 0 L, ihtPenaltyStress μ pen (deriv uP s) = ihtCubicStress μ (deriv uN s)) :
    |uP x - uN x| ≤ L * (48 * μ / pen) :=
  abs_sub_le_of_h10_bound hL hx h0 huP huN
    (h10SemiNorm_sub_le_of_ihtPenalty_stress_eq hL hμ hpen huP huN hP hN heq)

/-- Asymptotic `O(pen⁻¹)` pointwise (`L^∞`) displacement convergence as `pen → ∞`. -/
theorem abs_sub_isBigO_of_ihtPenalty_stress_eq {L μ x : ℝ} {uP : ℝ → ℝ → ℝ} {uN : ℝ → ℝ}
    (hL : 0 ≤ L) (hx : x ∈ Icc 0 L) (hμ : 0 < μ)
    (h0 : ∀ᶠ pen in Filter.atTop, uP pen 0 = uN 0)
    (huP : ∀ᶠ pen in Filter.atTop, ContDiffOn ℝ 1 (uP pen) (Icc 0 L))
    (huN : ContDiffOn ℝ 1 uN (Icc 0 L))
    (hP : ∀ᶠ pen in Filter.atTop, ∀ s ∈ Ioo 0 L, -1 < deriv (uP pen) s)
    (hN : ∀ s ∈ Ioo 0 L, -1 < deriv uN s)
    (heq : ∀ᶠ pen in Filter.atTop,
      ∀ s ∈ Ioo 0 L, ihtPenaltyStress μ pen (deriv (uP pen) s) = ihtCubicStress μ (deriv uN s)) :
    (fun pen ↦ uP pen x - uN x) =O[Filter.atTop] (fun pen : ℝ ↦ pen⁻¹) :=
  isBigO_inv_of_le (C := L * (48 * μ)) <| (Filter.eventually_ge_atTop (12 * μ)).and
    (h0.and (huP.and (hP.and heq))) |>.mono fun _ ⟨hp, h0p, h1, h2, h3⟩ ↦
      (abs_sub_le_of_ihtPenalty_stress_eq hL hx hμ hp h0p h1 huN h2 hN h3).trans_eq (by ring)

/-! ### 6. Section 7 Log-ODE Penalty Formulation -/

/-- Differential constraint residual `c(u, z) = u'' - (1 + u') z'` for the Section 7 log-ODE. -/
noncomputable def logOdeConstraint (u z : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv u) x - (1 + deriv u x) * deriv z x
theorem logOdeConstraint_def (u z : ℝ → ℝ) :
    logOdeConstraint u z = fun x ↦ deriv (deriv u) x - (1 + deriv u x) * deriv z x := by rfl
@[simp, grind =] theorem logOdeConstraint_apply (u z : ℝ → ℝ) (x : ℝ) :
    logOdeConstraint u z x = deriv (deriv u) x - (1 + deriv u x) * deriv z x := by rfl
/-- Modified quadratic-penalty potential energy `\mathcal{E}[u, z]`. -/
noncomputable def logOdePenaltyEnergy1D (L μ pBar pen : ℝ) (B u z : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, (μ * (deriv u x + (1 / 2) * (deriv u x) ^ 2 - z x) - B x * u x +
    (pen / 2) * (logOdeConstraint u z x) ^ 2)) - pBar * u L
theorem logOdePenaltyEnergy1D_def (L μ pBar pen : ℝ) (B : ℝ → ℝ) :
    logOdePenaltyEnergy1D L μ pBar pen B = fun u z ↦ (∫ x in (0 : ℝ)..L,
      (μ * (deriv u x + (1 / 2) * (deriv u x) ^ 2 - z x) - B x * u x +
        (pen / 2) * (logOdeConstraint u z x) ^ 2)) - pBar * u L := by rfl
@[simp, grind =] theorem logOdePenaltyEnergy1D_apply (L μ pBar pen : ℝ) (B u z : ℝ → ℝ) :
    logOdePenaltyEnergy1D L μ pBar pen B u z = (∫ x in (0 : ℝ)..L,
      (μ * (deriv u x + (1 / 2) * (deriv u x) ^ 2 - z x) - B x * u x +
        (pen / 2) * (logOdeConstraint u z x) ^ 2)) - pBar * u L := by rfl

private lemma hasDerivAt_log_one_add_deriv {u : ℝ → ℝ} {x : ℝ}
    (hdu : DifferentiableAt ℝ (deriv u) x) (hpos : -1 < deriv u x) :
    HasDerivAt (fun s ↦ Real.log (1 + deriv u s)) (deriv (deriv u) x / (1 + deriv u x)) x :=
  (((hasDerivAt_const x (1 : ℝ)).fun_add hdu.hasDerivAt).log (by linarith)).congr_deriv (by ring)

/-- Choosing `z(s) = log(1 + u'(s))` annihilates `logOdeConstraint u z x = 0`. -/
theorem logOdeConstraint_eq_zero_of_log {u z : ℝ → ℝ} {x : ℝ}
    (hdu : DifferentiableAt ℝ (deriv u) x) (hpos : -1 < deriv u x)
    (hz : ∀ s, z s = Real.log (1 + deriv u s)) : logOdeConstraint u z x = 0 := by
  rw [logOdeConstraint_apply,
    ((hasDerivAt_log_one_add_deriv hdu hpos).congr_of_eventuallyEq (Eventually.of_forall hz)).deriv]
  have : 1 + deriv u x ≠ 0 := by linarith
  field_simp [this]; ring

/-- Vanishing of `logOdeConstraint u z` on `(0, L)` forces `z = log(1 + u') + const` on `[0, L]`. -/
theorem eq_log_add_const_of_logOdeConstraint_eq_zero {L : ℝ} {u z : ℝ → ℝ}
    (hu : ∀ x ∈ Icc 0 L, ContDiffAt ℝ 2 u x) (hz : ContDiffOn ℝ 1 z (Icc 0 L))
    (hpos : ∀ x ∈ Icc 0 L, -1 < deriv u x) (hc : ∀ x ∈ Ioo 0 L, logOdeConstraint u z x = 0) :
    ∀ x ∈ Icc 0 L, z x = Real.log (1 + deriv u x) + (z 0 - Real.log (1 + deriv u 0)) := by
  have hu_d : ∀ x ∈ Icc 0 L, ContDiffAt ℝ 1 (deriv u) x :=
    fun x hx ↦ (hu x hx).derivWithin (m := 1) (by norm_num)
  have hlog_c : ContinuousOn (fun x ↦ z x - Real.log (1 + deriv u x)) (Icc 0 L) :=
    hz.continuousOn.sub fun x hx ↦ ((continuousWithinAt_const.add
      (hu_d x hx).continuousAt.continuousWithinAt).log (by dsimp; linarith [hpos x hx]))
  intro x hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ ↦ (0 : ℝ)) hx.1
    (hlog_c.mono (Icc_subset_Icc_right hx.2)) (fun s hs ↦ by
      have hsI : s ∈ Ioo 0 L := ⟨hs.1, hs.2.trans_le hx.2⟩
      have hdz := (hz.differentiableOn one_ne_zero s
        (Ioo_subset_Icc_self hsI)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hsI.1 hsI.2)
      have h1 : 1 + deriv u s ≠ 0 := by linarith [hpos s (Ioo_subset_Icc_self hsI)]
      have hcx := hc s hsI; rw [logOdeConstraint_apply] at hcx
      refine (hdz.fun_sub (hasDerivAt_log_one_add_deriv
        ((hu_d s (Ioo_subset_Icc_self hsI)).differentiableAt one_ne_zero)
        (hpos s (Ioo_subset_Icc_self hsI)))).congr_deriv ?_
      rw [← hdz.deriv]; field_simp [h1]; linarith) (intervalIntegrable_const (c := (0 : ℝ)))
  rw [intervalIntegral.integral_zero] at hftc; linarith

/-- Consistency of `logOdePenaltyEnergy1D` with `potentialEnergy1D` under exact constraint. -/
theorem logOdePenaltyEnergy1D_eq_potentialEnergy1D_of_constraint {L μ pBar pen : ℝ}
    {B u z : ℝ → ℝ} (hL : 0 ≤ L) (hu : ∀ x ∈ Icc 0 L, ContDiffAt ℝ 2 u x)
    (hz : ContDiffOn ℝ 1 z (Icc 0 L)) (hpos : ∀ x ∈ Icc 0 L, -1 < deriv u x)
    (hc : ∀ x ∈ Ioo 0 L, logOdeConstraint u z x = 0) (hz0 : z 0 = Real.log (1 + deriv u 0)) :
    logOdePenaltyEnergy1D L μ pBar pen B u z = potentialEnergy1D L μ pBar B u := by
  have heq := eq_log_add_const_of_logOdeConstraint_eq_zero hu hz hpos hc
  rw [logOdePenaltyEnergy1D_apply, potentialEnergy1D_apply]; congr 1
  refine intervalIntegral.integral_congr_ae ?_; filter_upwards [ae_ne L] with x hxL hx
  rcases hL.eq_or_lt with rfl | _; · simp at hx
  rw [uIoc_of_le hL] at hx; have hxIoo : x ∈ Ioo 0 L := ⟨hx.1, hx.2.lt_of_ne hxL⟩
  have hzx := heq x (Ioo_subset_Icc_self hxIoo); rw [hz0, sub_self, add_zero] at hzx
  rw [hzx, hc x hxIoo, neoHookeanGradDensity_apply]; ring

/-! ### 7. Joint Non-Vacuity Witness -/

private lemma integrableOn_ihtPenaltyReducedDensity_of_adm {L μ pen uBar : ℝ} (hL : 0 ≤ L)
    (hμ : 0 < μ) (hpen : 12 * μ ≤ pen) {w : ℝ → ℝ} (hw : IsAdmissibleDisplacement L uBar w) :
    IntegrableOn (fun x ↦ ihtPenaltyReducedDensity μ pen (deriv w x)) (Ioo 0 L) volume := by
  rcases (isAdmissibleDisplacement_iff L uBar w).mp hw with ⟨hw_h1, _, _, _, hw_ae⟩
  have hlp := memLp_deriv_of_isInH1Interval hL hw_h1
  have hm_w : Measurable (ihtPenaltyReducedDensity μ pen) := by
    simp only [ihtPenaltyReducedDensity_def, ihtPenaltyDensity_def, ihtPenaltyRoot_def]; fun_prop
  refine ((((hlp.integrable one_le_two).norm.add (hlp.integrable_sq.const_mul (1 / 2 : ℝ))).add
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))).const_mul μ |>.add (integrableOn_const
    (hs := measure_Ioo_lt_top.ne)) : Integrable (fun x ↦ μ * (|deriv w x| +
    (1 / 2) * deriv w x ^ 2 + 8 / 3) + 8 * μ ^ 2 / pen) (volume.restrict (Ioo 0 L))).mono'
    ((hm_w.comp hlp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      ).stronglyMeasurable.aestronglyMeasurable.congr
      (hlp.aestronglyMeasurable.ae_eq_mk.symm.fun_comp _)) (hw_ae.mono fun x hwx ↦ ?_)
  have hξ : -1 < deriv w x := by linarith
  set yP := ihtPenaltyRoot μ pen (deriv w x)
  have hyP := (ihtPenalty_root_props hμ hξ.le hpen).2.2.2.2.2
  have hbase : |deriv w x + (1 / 2) * deriv w x ^ 2 - 2 * (yP + (1 / 3) * yP ^ 3)| ≤
      |deriv w x| + (1 / 2) * deriv w x ^ 2 + 8 / 3 := by
    have h1 := (abs_add_le (deriv w x) ((1 / 2) * deriv w x ^ 2)).trans_eq
      (by rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * deriv w x ^ 2)])
    linarith [abs_sub (deriv w x + (1 / 2) * deriv w x ^ 2) (2 * (yP + (1 / 3) * yP ^ 3)),
      (abs_le.mpr ⟨by nlinarith [hyP.1, hyP.2, sq_nonneg yP],
        by nlinarith [hyP.1, hyP.2, sq_nonneg yP]⟩ : |2 * (yP + (1 / 3) * yP ^ 3)| ≤ 8 / 3)]
  rw [Real.norm_eq_abs, ihtPenaltyReducedDensity_apply, ihtPenaltyDensity_apply]
  exact (abs_add_le _ _).trans (add_le_add (by
    rw [abs_mul, abs_of_pos hμ]
    exact mul_le_mul_of_nonneg_left hbase hμ.le) (penalty_term_le hμ hξ hpen))

private lemma ihtCubicEnergy_zero_force_nonneg_of_adm {w : ℝ → ℝ}
    (hw : IsAdmissibleDisplacement 1 0 w) : 0 ≤ ihtCubicEnergy1D 1 1 0 (fun _ ↦ 0) w := by
  rcases (isAdmissibleDisplacement_iff 1 0 w).mp hw with ⟨_, _, _, _, hw_ae⟩
  rw [ihtCubicEnergy1D_apply]; simp only [zero_mul, sub_zero,
    intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine MeasureTheory.integral_nonneg_of_ae (hw_ae.mono fun x hwx ↦ ?_)
  have hsub := ihtCubicDensity_sub_ge (μ := 1) (ξ₁ := 0) (ξ₂ := deriv w x) one_pos
    (by norm_num) (by linarith)
  simp only [ihtCubicDensity_apply, neoHookeanIhtDensity_apply, logIhtPoly_apply,
    ihtCubicStress_apply, ihtStress1D_apply, ihtRatio_apply, Finset.sum_range_succ,
    Finset.sum_range_zero,
      Pi.zero_apply] at hsub ⊢; norm_num at hsub; linarith [sq_nonneg (deriv w x)]

private lemma deriv_const_mul_id (c x : ℝ) : deriv (fun s ↦ c * s) x = c :=
  ((hasDerivAt_id' x).const_mul c).deriv.trans (by ring)

private lemma ihtPenaltyReducedEnergy_zero_force_min {pen ξP : ℝ} (hpen : 24 ≤ pen)
    (hξP_lo : -3 / 4 ≤ ξP) (hξP_eq : ihtPenaltyStress 1 pen ξP = 0) : ∀ w : ℝ → ℝ,
    IsAdmissibleDisplacement 1 0 w → ihtPenaltyReducedEnergy1D 1 1 0 pen (fun _ ↦ 0)
      (fun x ↦ ξP * x) ≤ ihtPenaltyReducedEnergy1D 1 1 0 pen (fun _ ↦ 0) w := by
  intro w hw; rcases (isAdmissibleDisplacement_iff 1 0 w).mp hw with ⟨_, _, _, _, hw_ae⟩
  have h12 : 12 * (1 : ℝ) ≤ pen := by linarith
  rw [ihtPenaltyReducedEnergy1D_apply, ihtPenaltyReducedEnergy1D_apply]
  simp only [zero_mul, sub_zero, deriv_const_mul_id, intervalIntegral.integral_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  simpa only [integral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_one, smul_eq_mul, one_mul] using
    MeasureTheory.integral_mono_ae (integrableOn_const (hs := measure_Ioo_lt_top.ne) :
      Integrable (fun _ : ℝ ↦ ihtPenaltyReducedDensity 1 pen ξP) (volume.restrict (Ioo 0 1)))
      (integrableOn_ihtPenaltyReducedDensity_of_adm zero_le_one one_pos h12 hw)
      (hw_ae.mono fun x hwx ↦ by
        have hsub := ihtPenaltyReducedDensity_sub_ge (μ := 1) (pen := pen) (ξ₁ := ξP)
          (ξ₂ := deriv w x) one_pos (by linarith) (by linarith) h12
        rw [hξP_eq] at hsub; nlinarith [sq_nonneg (deriv w x - ξP)])

private lemma ihtPenaltyStress_zero_pos {pen : ℝ} (h12 : 12 * (1 : ℝ) ≤ pen) :
    0 < ihtPenaltyStress 1 pen 0 := by
  set y₀ := ihtPenaltyRoot 1 pen 0
  have hd := ihtPenaltyRoot_sub_ihtRatio_eq one_pos (by norm_num : (-1 : ℝ) < 0) h12
  have hy₀ : 0 < y₀ := by rw [show ihtRatio 0 = 0 by simp [ihtRatio_apply]] at hd; linarith
    [show 0 < 2 * 1 * (1 + y₀ ^ 2) / (pen * ((0 : ℝ) + 2) ^ 2) by positivity]
  have hq := (ihtPenaltyRoot_solves_quadratic one_pos (by norm_num : (-1 : ℝ) < 0) h12).1
  rw [show ihtPenaltyStress 1 pen 0 = y₀ * (y₀ ^ 2 - y₀ + 1) by
    rw [ihtPenaltyStress_apply]; dsimp only [y₀] at *; nlinarith [hq]]
  exact mul_pos hy₀ (by nlinarith [sq_nonneg (y₀ - 1 / 2)])

private lemma witness_disp_const_p {p : ℝ} (hp : p ≠ 5 / 6) : ∃ uStar : ℝ → ℝ,
    let uApprox : ℝ → ℝ := fun s ↦ (1 / 2) * s
    uApprox 0 = uStar 0 ∧ uApprox 1 ≠ uStar 1 ∧ ContDiffOn ℝ 1 uApprox (Icc 0 1) ∧
    ContDiffOn ℝ 1 uStar (Icc 0 1) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
      δ ≤ 1 + deriv uApprox s) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, -1 < deriv uStar s) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, piolaStress1D 1 (1 + deriv uStar s) = p) := by
  let ξ : ℝ := exactStretch1D 1 1 p (fun _ ↦ 0) 0 - 1
  have hP : piolaStress1D 1 (1 + ξ) = p := by
    rw [show (1 : ℝ) + ξ = exactStretch1D 1 1 p (fun _ ↦ 0) 0 by dsimp [ξ]; ring,
      piolaStress1D_exactStretch1D one_ne_zero (fun _ ↦ 0) 0, intervalIntegral.integral_zero,
      zero_add]
  refine ⟨fun s ↦ ξ * s, by simp, fun h1 ↦ hp ?_, (contDiff_const.mul contDiff_id).contDiffOn,
    (contDiff_const.mul contDiff_id).contDiffOn, ⟨3 / 2, by norm_num, fun _ _ ↦ by
      rw [deriv_const_mul_id]; norm_num⟩, fun _ _ ↦ by
        rw [deriv_const_mul_id]; linarith [exactStretch1D_pos 1 1 p (fun _ ↦ 0) 0],
    fun _ _ ↦ by rw [deriv_const_mul_id, hP]⟩
  have hξ12 : ξ = 1 / 2 := by dsimp at h1; linarith
  rw [← hP, hξ12, piolaStress1D_apply]; norm_num

/-- Joint non-vacuity witness on `L = 1`, `μ = 1`, `B(x) = x`, `pBar = 0`, together with
joint-hypothesis witnesses for Taylor/IHT integral displacement propagation and full
`IsAdmissibleDisplacement 1 0` global minimizer convergence. -/
theorem constitutiveError_nonvacuity :
    let B : ℝ → ℝ := fun x ↦ x; let uStar := exactDisplacement1D 1 1 0 0 B
    let zStar : ℝ → ℝ := fun x ↦ Real.log (1 + deriv uStar x)
    0 < uStar 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, exactStretch1D 1 1 0 B x < 2) ∧
      sSup (normalizedStressIntegral 1 1 0 B '' Icc 0 1) < 3 / 2 ∧
      0 + sSup ((fun x ↦ ∫ s in x..(1 : ℝ), B s) '' Icc 0 1) < (3 / 2) * 1 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |deriv uStar x| < 1) ∧
      |piolaStress1D 1 (1 + deriv uStar 0) - taylorStress1D 2 1 (deriv uStar 0)| =
        1 * |deriv uStar 0| ^ 2 / (1 + deriv uStar 0) ∧
      |piolaStress1D 1 (1 + deriv uStar 0) - ihtStress1D 2 1 (deriv uStar 0)| =
        (1 / (1 + deriv uStar 0)) * |ihtRatio (deriv uStar 0)| ^ 4 ∧
      (∃ uStarT : ℝ → ℝ, let uApprox : ℝ → ℝ := fun s ↦ (1 / 2) * s
        uApprox 0 = uStarT 0 ∧ uApprox 1 ≠ uStarT 1 ∧
        ContDiffOn ℝ 1 uApprox (Icc 0 1) ∧ ContDiffOn ℝ 1 uStarT (Icc 0 1) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (0 : ℝ) 1, δ ≤ 1 + deriv uApprox s) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, -1 < deriv uStarT s) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1,
          piolaStress1D 1 (1 + deriv uStarT s) = taylorStress1D 2 1 (deriv uApprox s)) ∧
        |uApprox 1 - uStarT 1| ≤
          ∫ s in (0 : ℝ)..1, |deriv uApprox s| ^ 2 / (1 + deriv uApprox s)) ∧
      (∃ uStarH : ℝ → ℝ, let uApprox : ℝ → ℝ := fun s ↦ (1 / 2) * s
        uApprox 0 = uStarH 0 ∧ uApprox 1 ≠ uStarH 1 ∧
        ContDiffOn ℝ 1 uApprox (Icc 0 1) ∧ ContDiffOn ℝ 1 uStarH (Icc 0 1) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (0 : ℝ) 1, δ ≤ 1 + deriv uApprox s) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1, -1 < deriv uStarH s) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1,
          piolaStress1D 1 (1 + deriv uStarH s) = ihtStress1D 2 1 (deriv uApprox s)) ∧
        |uApprox 1 - uStarH 1| ≤
          ∫ s in (0 : ℝ)..1, |ihtRatio (deriv uApprox s)| ^ 4 / (1 + deriv uApprox s)) ∧
      (2 * 1 * ihtPenaltyRoot 1 24 (deriv uStar 0) ^ 2 -
          24 * (deriv uStar 0 + 2) ^ 2 * ihtPenaltyRoot 1 24 (deriv uStar 0) +
          (2 * 1 + 24 * (deriv uStar 0 + 2) * deriv uStar 0) = 0 ∧
        0 < 24 * (deriv uStar 0 + 2) ^ 2 - 4 * 1 * ihtPenaltyRoot 1 24 (deriv uStar 0)) ∧
      |ihtPenaltyReducedEnergy1D 1 1 0 24 B uStar - ihtCubicEnergy1D 1 1 0 B uStar| ≤
        11 * 1 * 1 ^ 2 * (24 : ℝ)⁻¹ ∧
      (∃ (uP : ℝ → ℝ → ℝ) (uN : ℝ → ℝ),
        IsAdmissibleDisplacement 1 0 uN ∧ ContDiffOn ℝ 1 uN (Icc 0 1) ∧
        (∀ w : ℝ → ℝ, IsAdmissibleDisplacement 1 0 w →
          ihtCubicEnergy1D 1 1 0 (fun _ ↦ 0) uN ≤ ihtCubicEnergy1D 1 1 0 (fun _ ↦ 0) w) ∧
        (∀ pen : ℝ, 24 ≤ pen →
          IsAdmissibleDisplacement 1 0 (uP pen) ∧ ContDiffOn ℝ 1 (uP pen) (Icc 0 1) ∧
          (∀ w : ℝ → ℝ, IsAdmissibleDisplacement 1 0 w →
            ihtPenaltyReducedEnergy1D 1 1 0 pen (fun _ ↦ 0) (uP pen) ≤
              ihtPenaltyReducedEnergy1D 1 1 0 pen (fun _ ↦ 0) w) ∧
          h10SemiNorm 1 (fun x ↦ uP pen x - uN x) ≤ Real.sqrt 1 * (48 * 1 / pen) ∧
          |uP pen 1 - uN 1| ≤ 1 * (48 * 1 / pen)) ∧
        0 < h10SemiNorm 1 (fun x ↦ uP 24 x - uN x) ∧
        (fun pen ↦ h10SemiNorm 1 (fun x ↦ uP pen x - uN x)) =O[Filter.atTop]
          (fun pen : ℝ ↦ pen⁻¹) ∧
        (fun pen ↦ uP pen 1 - uN 1) =O[Filter.atTop] (fun pen : ℝ ↦ pen⁻¹)) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, logOdeConstraint uStar zStar x = 0) ∧
      logOdePenaltyEnergy1D 1 1 0 24 B uStar zStar = potentialEnergy1D 1 1 0 B uStar := by
  dsimp only; let B : ℝ → ℝ := fun x ↦ x; let uStar := exactDisplacement1D 1 1 0 0 B
  let zStar : ℝ → ℝ := fun x ↦ Real.log (1 + deriv uStar x)
  have hB_lin : B = fun s ↦ 1 * s := funext fun s ↦ (one_mul s).symm
  have hd_eq := deriv_exactDisplacement1D 1 1 0 0 (B := B) continuous_id
  have habs : ∀ x ∈ Icc (0 : ℝ) 1, |deriv uStar x| < 1 := fun x hx ↦ by
    rw [show uStar = exactDisplacement1D 1 1 0 0 (fun s ↦ 1 * s) by simp [uStar, hB_lin]]
    exact abs_deriv_exactDisplacement1D_linearBodyForce_lt_one 0 zero_le_one (by norm_num) hx
  have hstr_lt (x) (hx : x ∈ Icc (0 : ℝ) 1) : exactStretch1D 1 1 0 B x < 2 := by
    linarith [(abs_lt.mp (habs x hx)).2, hd_eq x]
  have hsSup := forall_exactStretch1D_lt_two_iff_sSup_lt zero_le_one zero_lt_one continuousOn_id
    (pBar := 0)
  have hd0 : -1 < deriv uStar 0 := (abs_lt.mp (habs 0 ⟨le_rfl, zero_le_one⟩)).1
  have hdu_c1 : ContDiff ℝ 1 (deriv uStar) := by
    rw [show deriv uStar = fun s ↦ (1 / 2) * ((1 / 2) * (1 - s ^ 2) +
      Real.sqrt (((1 / 2) * (1 - s ^ 2)) ^ 2 + 4)) - 1 from funext fun s ↦ by
        rw [show uStar = exactDisplacement1D 1 1 0 0 (fun t ↦ 1 * t) by simp [uStar, hB_lin]]
        exact deriv_exactDisplacement1D_linearBodyForce 0 1 s]
    exact (contDiff_const.mul ((by fun_prop : ContDiff ℝ 1 fun s ↦ (1 / 2 : ℝ) * (1 - s ^ 2)).add
      (ContDiff.sqrt (by fun_prop) fun s ↦ by positivity))).sub contDiff_const
  have hu_c2 : ContDiff ℝ 2 uStar := contDiff_succ_iff_deriv.mpr
    ⟨fun x ↦ (hasDerivAt_exactDisplacement1D 1 1 0 0 (B := B) continuous_id x).differentiableAt,
      fun h ↦ by simp at h, hdu_c1⟩
  have hpos_all (x : ℝ) : 0 < 1 + deriv uStar x := by
    rw [hd_eq x]; linarith [exactStretch1D_pos 1 1 0 B x]
  have hu1_pos : 0 < uStar 1 := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - s ^ 2) / 4).intervalIntegrable 0 1)
      ((show (fun s ↦ exactStretch1D 1 1 0 B s - 1) = deriv uStar from funext fun s ↦
        (hd_eq s).symm) ▸ hdu_c1.continuous.intervalIntegrable 0 1) fun s hs ↦ by
        rw [exactStretch1D_apply, normalizedStressIntegral_apply,
          show (∫ t in s..(1 : ℝ), B t) = (1 - s ^ 2) / 2 by dsimp [B]; rw [integral_id]; ring]
        have hsq : (2 : ℝ) ≤ Real.sqrt ((1 / 1 * ((1 - s ^ 2) / 2) + 0 / 1) ^ 2 + 4) :=
          (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm ▸ Real.sqrt_le_sqrt
            (by nlinarith [hs.1, hs.2])
        linarith [show (0 : ℝ) ≤ (1 - s ^ 2) / 2 by nlinarith [hs.1, hs.2]]
    have hint : (∫ s in (0 : ℝ)..1, (1 - s ^ 2) / 4) = 1 / 6 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable 0 1), intervalIntegral.integral_const, integral_pow]
      norm_num
    dsimp only [uStar]; rw [exactDisplacement1D_apply]; linarith
  have hc_log : ∀ x ∈ Ioo (0 : ℝ) 1, logOdeConstraint uStar zStar x = 0 := fun x _ ↦
    logOdeConstraint_eq_zero_of_log (hdu_c1.differentiable one_ne_zero x) (by linarith [hpos_all x])
      fun _ ↦ rfl
  refine ⟨hu1_pos, hstr_lt, hsSup.1.mp hstr_lt, hsSup.2.mp hstr_lt, habs,
    taylorStressError_eq 2 zero_le_one hd0, ihtStressError_eq 2 zero_le_one hd0, ?_, ?_,
    ihtPenaltyRoot_solves_quadratic one_pos hd0 (by norm_num),
    ihtPenaltyReducedEnergy_sub_ihtCubicEnergy_bound zero_le_one one_pos (by norm_num)
      continuous_id.continuousOn (hu_c2.of_le (by norm_num)).contDiffOn
      (fun x _ ↦ by linarith [hpos_all x]), ?_, hc_log,
    logOdePenaltyEnergy1D_eq_potentialEnergy1D_of_constraint zero_le_one
      (fun x _ ↦ hu_c2.contDiffAt) ((contDiff_const.add hdu_c1).log
        fun x ↦ (hpos_all x).ne').contDiffOn (fun x _ ↦ by linarith [hpos_all x]) hc_log rfl⟩
  · obtain ⟨uStarT, h0, hne, huA, huT, hA, hS, hP⟩ := witness_disp_const_p (p := 1) (by norm_num)
    have heq : ∀ s ∈ Ioo (0 : ℝ) 1, piolaStress1D 1 (1 + deriv uStarT s) =
        taylorStress1D 2 1 (deriv (fun s ↦ 1 / 2 * s) s) := fun s hs ↦ by
      rw [hP s hs, deriv_const_mul_id, taylorStress1D_apply, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact ⟨uStarT, h0, hne, huA, huT, hA, hS, heq,
      abs_disp_sub_le_integral_taylorStressError 2 zero_le_one one_pos h0 huA huT hA hS heq⟩
  · obtain ⟨uStarH, h0, hne, huA, huH, hA, hS, hP⟩ := witness_disp_const_p
      (p := ihtStress1D 2 1 (1 / 2)) (by
        simp [ihtStress1D_apply, ihtRatio_apply, Finset.sum_range_succ]; norm_num)
    have heq : ∀ s ∈ Ioo (0 : ℝ) 1, piolaStress1D 1 (1 + deriv uStarH s) =
        ihtStress1D 2 1 (deriv (fun s ↦ 1 / 2 * s) s) := fun s hs ↦ by
      rw [hP s hs, deriv_const_mul_id]
    exact ⟨uStarH, h0, hne, huA, huH, hA, hS, heq, (by
      simpa only [show (2 * 2 : ℕ) = 4 by norm_num] using
        abs_disp_sub_le_integral_ihtStressError 2 zero_le_one one_pos h0 huA huH hA hS heq)⟩
  · have hξP_ex (pen : ℝ) (hpen : 24 ≤ pen) :
        ∃ ξ ∈ Icc (-3 / 4 : ℝ) 0, ihtPenaltyStress 1 pen ξ = 0 := by
      have h12 : 12 * (1 : ℝ) ≤ pen := by linarith
      have herr := (abs_ihtPenaltyStress_sub_ihtCubicStress_le one_pos
        (by norm_num : (-1 : ℝ) < -3 / 4) h12).trans
        (by rw [div_le_iff₀ (by linarith)]; norm_num; linarith : 48 * (1 : ℝ) ^ 2 / pen ≤ 2)
      have hc_lo : ihtCubicStress 1 (-3 / 4) = -8079 / 2500 := by
        simp [ihtCubicStress_apply, ihtStress1D_apply, ihtRatio_apply, Finset.sum_range_succ]
        norm_num
      exact intermediate_value_Icc (by norm_num) (fun ξ hξ ↦ (hasDerivAt_ihtPenaltyStress one_pos
        (by linarith [hξ.1]) h12).continuousAt.continuousWithinAt)
        ⟨by linarith [(abs_le.mp herr).2], (ihtPenaltyStress_zero_pos h12).le⟩
    classical
    let ξP (pen : ℝ) : ℝ := if h : 24 ≤ pen then (hξP_ex pen h).choose else 0
    have hξP_s {pen : ℝ} (hpen : 24 ≤ pen) : ξP pen ∈ Icc (-3 / 4 : ℝ) 0 ∧
        ihtPenaltyStress 1 pen (ξP pen) = 0 := by
      dsimp only [ξP]; split_ifs; exact (hξP_ex pen hpen).choose_spec
    let uN : ℝ → ℝ := fun _ ↦ 0; let uP : ℝ → ℝ → ℝ := fun pen x ↦ ξP pen * x
    have huN_adm := isAdmissibleDisplacement_of_contDiffOn (L := 1) (uBar := 0) (u := uN)
      contDiffOn_const rfl ⟨1, one_pos, fun _ _ ↦ by simp [uN]⟩
    have huN_min (w : ℝ → ℝ) (hw : IsAdmissibleDisplacement 1 0 w) :
        ihtCubicEnergy1D 1 1 0 (fun _ ↦ 0) uN ≤ ihtCubicEnergy1D 1 1 0 (fun _ ↦ 0) w := by
      rw [show ihtCubicEnergy1D 1 1 0 (fun _ ↦ 0) uN = 0 by simp [uN, ihtCubicEnergy1D_apply,
        ihtCubicDensity_apply, neoHookeanIhtDensity_apply, logIhtPoly_apply]]
      exact ihtCubicEnergy_zero_force_nonneg_of_adm hw
    have huP_c1 (pen : ℝ) : ContDiffOn ℝ 1 (uP pen) (Icc 0 1) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    have huP_adm {pen : ℝ} (hpen : 24 ≤ pen) := isAdmissibleDisplacement_of_contDiffOn
      (huP_c1 pen) (uBar := 0) (mul_zero _) ⟨1 / 4, by norm_num, fun x _ ↦ by
        rw [deriv_const_mul_id]; linarith [(hξP_s hpen).1.1]⟩
    have huP_min {pen : ℝ} (hpen : 24 ≤ pen) :=
      ihtPenaltyReducedEnergy_zero_force_min hpen (hξP_s hpen).1.1 (hξP_s hpen).2
    have hpos_24 : 0 < h10SemiNorm 1 (fun x ↦ uP 24 x - uN x) := by
      rw [h10SemiNorm_apply]; simp_rw [show ∀ x, deriv (fun s ↦ uP 24 s - uN s) x = ξP 24 by
        intro x; simp [uP, uN], intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
        Real.sqrt_sq_eq_abs]
      exact abs_pos.mpr fun h0 ↦ (ihtPenaltyStress_zero_pos
        (by norm_num : 12 * (1 : ℝ) ≤ 24)).ne' (h0 ▸ (hξP_s le_rfl).2)
    have hEv := Filter.eventually_ge_atTop (24 : ℝ)
    exact ⟨uP, uN, huN_adm, contDiffOn_const, huN_min, fun pen hp ↦ ⟨huP_adm hp, huP_c1 pen,
      huP_min hp, h10SemiNorm_sub_le_of_isMinimizer zero_le_one one_pos (by linarith)
        continuousOn_const (huP_adm hp) huN_adm (huP_c1 pen) contDiffOn_const (huP_min hp) huN_min,
      abs_sub_le_of_isMinimizer zero_le_one ⟨zero_le_one, le_rfl⟩ one_pos (by linarith)
        continuousOn_const (huP_adm hp) huN_adm (huP_c1 pen) contDiffOn_const (huP_min hp)
        huN_min⟩, hpos_24, h10SemiNorm_sub_isBigO_of_isMinimizer zero_le_one one_pos
        continuousOn_const (hEv.mono fun _ hp ↦ huP_adm hp) huN_adm
        (hEv.mono fun pen _ ↦ huP_c1 pen) contDiffOn_const (hEv.mono fun _ hp ↦ huP_min hp)
        huN_min,
      abs_sub_isBigO_of_isMinimizer zero_le_one ⟨zero_le_one, le_rfl⟩ one_pos continuousOn_const
        (hEv.mono fun _ hp ↦ huP_adm hp) huN_adm (hEv.mono fun pen _ ↦ huP_c1 pen)
        contDiffOn_const (hEv.mono fun _ hp ↦ huP_min hp) huN_min⟩

end Papers.arxiv_2605_29181
