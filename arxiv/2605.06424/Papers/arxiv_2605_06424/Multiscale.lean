module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Henry Alston, Thibault
   Bertrand, "Finite-Time Optimal Control by Noisy Traps", arXiv:2605.06424 (v1),
   https://arxiv.org/abs/2605.06424v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2605_06424.Defs
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Fast-Switching Multiscale Homogenization for Noisy Harmonic Traps

This module formalizes the fast-switching multiscale perturbation expansion (`M ↦ ε⁻¹ • M` as
`ε → 0⁺`) of `arXiv:2605.06424v1` ("Finite-Time Optimal Control by Noisy Traps" by Luca Cocconi,
Henry Alston, and Thibault Bertrand):

1. The multiscale joint density `multiscaleDensity` expanding `P_i(u, w)` around the product
   ansatz `π_i P₀(u, w)`, and the order-`ε⁰` Fokker-Planck balance condition
   `MultiscaleOrderZeroBalance`.
2. Derivation of the homogenized Fokker-Planck equation for `P₀` with effective stiffness
   `meanStiffness k π` by summing `MultiscaleOrderZeroBalance` over all Markov modes.
3. Genuine 2D integration by parts on `ℝ × ℝ` proving both the exact order-`ε⁰` jump-rate work
   identity `stiffnessRateExpectation_multiscale_orderZero` (when the `O(ε²)` remainder vanishes)
   and the `O(ε)` asymptotic reductions on `𝓝[>] 0` for `stiffnessWeightedExpectation` and
   `stiffnessRateExpectation` in both the translating-trap and stiffening-trap protocols, backed
   by a joint non-vacuity witness on a concrete 2D Gaussian product density.

## Main declarations

* `Papers.arxiv_2605_06424.multiscaleDensity`
* `Papers.arxiv_2605_06424.MultiscaleOrderZeroBalance`
* `Papers.arxiv_2605_06424.homogenizedFPOp_of_multiscaleOrderZeroBalance`
* `Papers.arxiv_2605_06424.integral_quadraticDisplacement_driftDiff`
* `Papers.arxiv_2605_06424.stiffnessRateExpectation_multiscale_orderZero`
* `Papers.arxiv_2605_06424.stiffnessWeightedExpectation_fst_isBigO`
* `Papers.arxiv_2605_06424.stiffnessRateExpectation_quadraticDisplacement_isBigO`
* `Papers.arxiv_2605_06424.stiffnessRateExpectation_snd_isBigO`
* `Papers.arxiv_2605_06424.stiffening_stiffnessRateExpectation_snd_isBigO`
* `Papers.arxiv_2605_06424.exists_gaussianProd_multiscaleExpansion`

## Source correspondence

* `main_rework.tex` (`arXiv:2605.06424v1`), Section 2.2
  (fast-switching multiscale expansion at lines 196–214) and Section 3 (stiffening/softening
  trap multiscale
  jump-rate expectation at lines 352–355).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2605_06424

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Matrix BigOperators
open scoped NNReal

/-! ### Multiscale density ansatz and homogenized Fokker-Planck equation -/

private lemma integrable_sum_real {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Integrable (f b) μ) :
    Integrable (fun a ↦ ∑ b ∈ s, f b a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    have h1 := hf b (Finset.mem_insert_self b s)
    have h2 := ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have h12 : Integrable (fun a ↦ f b a + ∑ c ∈ s, f c a) μ := h1.add h2
    simpa [Finset.sum_insert hbs] using h12

private lemma integral_sum_real {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Integrable (f b) μ) :
    (∫ a, ∑ b ∈ s, f b a ∂μ) = ∑ b ∈ s, ∫ a, f b a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    have h1 := hf b (Finset.mem_insert_self b s)
    have h2 : Integrable (fun a ↦ ∑ c ∈ s, f c a) μ :=
      integrable_sum_real s fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have heq : (fun a ↦ ∑ c ∈ insert b s, f c a) = fun a ↦ f b a + ∑ c ∈ s, f c a := by
      ext a; exact Finset.sum_insert hbs
    rw [heq, integral_add h1 h2, Finset.sum_insert hbs,
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)]

section MultiscaleAnsatz

variable {ι : Type*}

/-- Multiscale expansion `P_i^ε(u, w) = π_i P₀(u, w) + ε P₁_i(u, w) + ε² R_i^ε(u, w)` of the
joint moment-stiffness probability density in the fast-switching regime `M ↦ ε⁻¹ • M`. -/
def multiscaleDensity (π : ι → ℝ) (P₀ : ℝ × ℝ → ℝ) (P₁ : ι → ℝ × ℝ → ℝ)
    (R : ℝ → ι → ℝ × ℝ → ℝ) (ε : ℝ) (i : ι) (uw : ℝ × ℝ) : ℝ :=
  π i * P₀ uw + ε * P₁ i uw + ε ^ 2 * R ε i uw

lemma multiscaleDensity_def (π : ι → ℝ) (P₀ : ℝ × ℝ → ℝ) (P₁ : ι → ℝ × ℝ → ℝ)
    (R : ℝ → ι → ℝ × ℝ → ℝ) (ε : ℝ) (i : ι) (uw : ℝ × ℝ) :
    multiscaleDensity π P₀ P₁ R ε i uw =
      π i * P₀ uw + ε * P₁ i uw + ε ^ 2 * R ε i uw := by rfl

@[simp]
lemma multiscaleDensity_apply (π : ι → ℝ) (P₀ : ℝ × ℝ → ℝ) (P₁ : ι → ℝ × ℝ → ℝ)
    (R : ℝ → ι → ℝ × ℝ → ℝ) (ε : ℝ) (i : ι) (uw : ℝ × ℝ) :
    multiscaleDensity π P₀ P₁ R ε i uw =
      π i * P₀ uw + ε * P₁ i uw + ε ^ 2 * R ε i uw := by rfl

end MultiscaleAnsatz

/-- Scaling linearity of the Fokker-Planck drift operator `transportMomentDriftFPOp`. -/
theorem transportMomentDriftFPOp_const_mul (ki D lam c : ℝ) (P₀ : ℝ × ℝ → ℝ) (uw : ℝ × ℝ) :
    transportMomentDriftFPOp ki D lam (fun z ↦ c * P₀ z) uw =
      c * transportMomentDriftFPOp ki D lam P₀ uw := by
  rw [transportMomentDriftFPOp_def, transportMomentDriftFPOp_def]
  have hu : (fun u ↦ -ki * (u - lam) * (c * P₀ (u, uw.2))) =
      fun u ↦ c * (-ki * (u - lam) * P₀ (u, uw.2)) := by ext u; ring
  have hw : (fun w ↦ (2 * ki * (lam * uw.1 - w) + 2 * D) * (c * P₀ (uw.1, w))) =
      fun w ↦ c * ((2 * ki * (lam * uw.1 - w) + 2 * D) * P₀ (uw.1, w)) := by ext w; ring
  rw [hu, hw, deriv_const_mul_field, deriv_const_mul_field]
  ring

private lemma transportMomentDriftFPOp_decomp (ki D lam : ℝ) {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : Differentiable ℝ P₀) (uw : ℝ × ℝ) :
    transportMomentDriftFPOp ki D lam P₀ uw =
      ki * deriv (fun u ↦ (u - lam) * P₀ (u, uw.2)) uw.1 -
        2 * ki * deriv (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w)) uw.2 -
        2 * D * deriv (fun w ↦ P₀ (uw.1, w)) uw.2 := by
  rw [transportMomentDriftFPOp_def]
  have hu : (fun u ↦ -ki * (u - lam) * P₀ (u, uw.2)) =
      fun u ↦ (-ki) * ((u - lam) * P₀ (u, uw.2)) := by ext u; ring
  have hw_diff : Differentiable ℝ (fun w ↦ P₀ (uw.1, w)) :=
    hP₀.comp ((differentiable_const uw.1).prodMk differentiable_id)
  have hw1 : HasDerivAt (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w))
      (deriv (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w)) uw.2) uw.2 :=
    (((differentiable_const (lam * uw.1)).sub differentiable_id).mul
      hw_diff).differentiableAt.hasDerivAt
  have hw2 : HasDerivAt (fun w ↦ P₀ (uw.1, w)) (deriv (fun w ↦ P₀ (uw.1, w)) uw.2) uw.2 :=
    hw_diff.differentiableAt.hasDerivAt
  have hw_sum : HasDerivAt (fun w ↦ (2 * ki * (lam * uw.1 - w) + 2 * D) * P₀ (uw.1, w))
      (2 * ki * deriv (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w)) uw.2 +
        2 * D * deriv (fun w ↦ P₀ (uw.1, w)) uw.2) uw.2 :=
    ((hw1.const_mul (2 * ki)).add (hw2.const_mul (2 * D))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by dsimp; ring)
  rw [hu, deriv_const_mul_field, hw_sum.deriv]
  ring

private lemma integrable_quadratic_mul (lam : ℝ) {P₀ : ℝ × ℝ → ℝ}
    (hP₀_int : Integrable P₀)
    (hP₀_u : Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₀ uw))
    (hP₀_w : Integrable (fun uw : ℝ × ℝ ↦ uw.2 * P₀ uw)) :
    Integrable (fun uw : ℝ × ℝ ↦ (lam ^ 2 + uw.2 - 2 * lam * uw.1) * P₀ uw) := by
  have h1 : Integrable (fun uw : ℝ × ℝ ↦ (lam ^ 2 * P₀ uw + uw.2 * P₀ uw) +
      (-2 * lam) * (uw.1 * P₀ uw)) :=
    ((hP₀_int.const_mul (lam ^ 2)).add hP₀_w).add (hP₀_u.const_mul (-2 * lam))
  exact h1.congr (Filter.Eventually.of_forall fun uw ↦ by ring)

private lemma integrable_quadratic_mul_driftPartials (lam : ℝ) {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : Differentiable ℝ P₀)
    (hP₀_int : Integrable P₀)
    (hP₀_u : Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₀ uw))
    (hP₀_w : Integrable (fun uw : ℝ × ℝ ↦ uw.2 * P₀ uw))
    (hP₀_du : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun u ↦ P₀ (u, uw.2)) uw.1))
    (hP₀_dw : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun w ↦ P₀ (uw.1, w)) uw.2)) :
    Integrable (fun uw : ℝ × ℝ ↦ (lam ^ 2 + uw.2 - 2 * lam * uw.1) *
        deriv (fun u ↦ (u - lam) * P₀ (u, uw.2)) uw.1) ∧
      Integrable (fun uw : ℝ × ℝ ↦ (lam ^ 2 + uw.2 - 2 * lam * uw.1) *
        deriv (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w)) uw.2) := by
  let g : ℝ × ℝ → ℝ := fun uw ↦ lam ^ 2 + uw.2 - 2 * lam * uw.1
  have hgP₀_int : Integrable (fun uw ↦ g uw * P₀ uw) :=
    integrable_quadratic_mul lam hP₀_int hP₀_u hP₀_w
  have hu_diff : ∀ w, Differentiable ℝ (fun u ↦ P₀ (u, w)) :=
    fun w ↦ hP₀.comp (differentiable_id.prodMk (differentiable_const w))
  have hw_diff : ∀ u, Differentiable ℝ (fun w ↦ P₀ (u, w)) :=
    fun u ↦ hP₀.comp ((differentiable_const u).prodMk differentiable_id)
  refine ⟨?_, ?_⟩
  · let du : ℝ × ℝ → ℝ := fun uw ↦ deriv (fun u ↦ P₀ (u, uw.2)) uw.1
    have hsum : Integrable (fun uw : ℝ × ℝ ↦
        ((g uw * P₀ uw + (-lam ^ 3) * (uw.1 ^ 0 * uw.2 ^ 0 * du uw)) +
          ((3 * lam ^ 2) * (uw.1 ^ 1 * uw.2 ^ 0 * du uw) +
            (-lam) * (uw.1 ^ 0 * uw.2 ^ 1 * du uw))) +
          (1 * (uw.1 ^ 1 * uw.2 ^ 1 * du uw) + (-2 * lam) * (uw.1 ^ 2 * uw.2 ^ 0 * du uw))) :=
      ((hgP₀_int.add ((hP₀_du 0 0 (by decide)).const_mul (-lam ^ 3))).add
        (((hP₀_du 1 0 (by decide)).const_mul (3 * lam ^ 2)).add
          ((hP₀_du 0 1 (by decide)).const_mul (-lam)))).add
        (((hP₀_du 1 1 (by decide)).const_mul 1).add
          ((hP₀_du 2 0 (by decide)).const_mul (-2 * lam)))
    refine hsum.congr (Filter.Eventually.of_forall fun uw ↦ ?_)
    have hd : deriv (fun u ↦ (u - lam) * P₀ (u, uw.2)) uw.1 =
        (1 - 0) * P₀ uw + (uw.1 - lam) * du uw :=
      (((hasDerivAt_id uw.1).sub (hasDerivAt_const uw.1 lam)).mul
        (hu_diff uw.2).differentiableAt.hasDerivAt).deriv
    dsimp [g, du] at hd ⊢; rw [hd]; ring
  · let dw : ℝ × ℝ → ℝ := fun uw ↦ deriv (fun w ↦ P₀ (uw.1, w)) uw.2
    have hsum : Integrable (fun uw : ℝ × ℝ ↦
        (((-1) * (g uw * P₀ uw) + (lam ^ 3) * (uw.1 ^ 1 * uw.2 ^ 0 * dw uw)) +
          ((-lam ^ 2) * (uw.1 ^ 0 * uw.2 ^ 1 * dw uw) +
            (-2 * lam ^ 2) * (uw.1 ^ 2 * uw.2 ^ 0 * dw uw))) +
          ((3 * lam) * (uw.1 ^ 1 * uw.2 ^ 1 * dw uw) +
            (-1) * (uw.1 ^ 0 * uw.2 ^ 2 * dw uw))) :=
      (((hgP₀_int.const_mul (-1)).add ((hP₀_dw 1 0 (by decide)).const_mul (lam ^ 3))).add
        (((hP₀_dw 0 1 (by decide)).const_mul (-lam ^ 2)).add
          ((hP₀_dw 2 0 (by decide)).const_mul (-2 * lam ^ 2)))).add
        (((hP₀_dw 1 1 (by decide)).const_mul (3 * lam)).add
          ((hP₀_dw 0 2 (by decide)).const_mul (-1)))
    refine hsum.congr (Filter.Eventually.of_forall fun uw ↦ ?_)
    have hd : deriv (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w)) uw.2 =
        (0 - 1) * P₀ uw + (lam * uw.1 - uw.2) * dw uw :=
      (((hasDerivAt_const uw.2 (lam * uw.1)).sub (hasDerivAt_id uw.2)).mul
        (hw_diff uw.1).differentiableAt.hasDerivAt).deriv
    dsimp [g, dw] at hd ⊢; rw [hd]; ring

/-- Genuine 2D integration by parts on `ℝ × ℝ` evaluating the integral of the quadratic
displacement `(λ² + w - 2 λ u)` against the Fokker-Planck drift difference
`L_{k̄} P₀ - L_{k_i} P₀`. -/
theorem integral_quadraticDisplacement_driftDiff (kbar ki D lam : ℝ) {P₀ : ℝ × ℝ → ℝ}
    (hP₀ : Differentiable ℝ P₀)
    (hP₀_int : Integrable P₀)
    (hP₀_u : Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₀ uw))
    (hP₀_w : Integrable (fun uw : ℝ × ℝ ↦ uw.2 * P₀ uw))
    (hP₀_du : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun u ↦ P₀ (u, uw.2)) uw.1))
    (hP₀_dw : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun w ↦ P₀ (uw.1, w)) uw.2))
    (hdec_u : ∀ (w : ℝ) (m : ℕ), m ≤ 2 →
      Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
        Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atTop (𝓝 0))
    (hdec_w : ∀ (u : ℝ) (m : ℕ), m ≤ 2 →
      Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
        Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atTop (𝓝 0)) :
    ∫ uw, (lam ^ 2 + uw.2 - 2 * lam * uw.1) *
        (transportMomentDriftFPOp kbar D lam P₀ uw -
          transportMomentDriftFPOp ki D lam P₀ uw) =
      2 * (ki - kbar) * ∫ uw, (lam ^ 2 + uw.2 - 2 * lam * uw.1) * P₀ uw := by
  let g : ℝ × ℝ → ℝ := fun uw ↦ lam ^ 2 + uw.2 - 2 * lam * uw.1
  let Fu : ℝ × ℝ → ℝ := fun uw ↦ g uw * deriv (fun u ↦ (u - lam) * P₀ (u, uw.2)) uw.1
  let Fw : ℝ × ℝ → ℝ := fun uw ↦ g uw * deriv (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w)) uw.2
  obtain ⟨hFu_int, hFw_int⟩ := integrable_quadratic_mul_driftPartials lam hP₀
    hP₀_int hP₀_u hP₀_w hP₀_du hP₀_dw
  have hu_diff : ∀ w, Differentiable ℝ (fun u ↦ P₀ (u, w)) :=
    fun w ↦ hP₀.comp (differentiable_id.prodMk (differentiable_const w))
  have hw_diff : ∀ u, Differentiable ℝ (fun w ↦ P₀ (u, w)) :=
    fun u ↦ hP₀.comp ((differentiable_const u).prodMk differentiable_id)
  let Gu : ℝ × ℝ → ℝ := fun uw ↦ (uw.1 - lam) * P₀ uw
  let Gw : ℝ × ℝ → ℝ := fun uw ↦ (uw.2 - lam * uw.1) * P₀ uw
  have hGu_int : Integrable Gu :=
    (hP₀_u.sub (hP₀_int.const_mul lam)).congr
      (Filter.Eventually.of_forall fun uw ↦ by dsimp [Gu]; ring)
  have hGw_int : Integrable Gw :=
    (hP₀_w.sub (hP₀_u.const_mul lam)).congr
      (Filter.Eventually.of_forall fun uw ↦ by dsimp [Gw]; ring)
  have hFu_eval : ∫ uw, Fu uw = 2 * lam * ∫ uw, Gu uw := by
    change (∫ uw, Fu uw ∂volume.prod volume) = 2 * lam * ∫ uw, Gu uw ∂volume.prod volume
    rw [integral_prod_symm Fu hFu_int, integral_prod_symm Gu hGu_int, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hFu_int.prod_left_ae, hGu_int.prod_left_ae] with w hFu_w hGu_w
    let Φu : ℝ → ℝ := fun u ↦ (lam ^ 2 + w - 2 * lam * u) * ((u - lam) * P₀ (u, w))
    have hΦu_deriv : ∀ u, HasDerivAt Φu ((-2 * lam) * Gu (u, w) + Fu (u, w)) u := by
      intro u
      have h1 : HasDerivAt (fun u' ↦ lam ^ 2 + w - 2 * lam * u') (0 - 2 * lam * 1) u :=
        (hasDerivAt_const u (lam ^ 2 + w)).sub ((hasDerivAt_id u).const_mul (2 * lam))
      have h2 : HasDerivAt (fun u' ↦ (u' - lam) * P₀ (u', w))
          (deriv (fun u' ↦ (u' - lam) * P₀ (u', w)) u) u :=
        (((differentiable_id.sub (differentiable_const lam)).mul
          (hu_diff w)).differentiableAt).hasDerivAt
      exact (h1.mul h2).congr_deriv (by dsimp [Gu, Fu, g]; ring)
    have hΦu_poly : Φu = fun u ↦
        (-lam ^ 3 - lam * w) * (u ^ 0 * P₀ (u, w)) +
          (3 * lam ^ 2 + w) * (u ^ 1 * P₀ (u, w)) +
          (-2 * lam) * (u ^ 2 * P₀ (u, w)) := by ext u; dsimp [Φu]; ring
    have hbot : Tendsto Φu atBot (𝓝 0) := by
      rw [hΦu_poly]
      simpa using (((hdec_u w 0 (by decide)).1.const_mul (-lam ^ 3 - lam * w)).add
        ((hdec_u w 1 (by decide)).1.const_mul (3 * lam ^ 2 + w))).add
        ((hdec_u w 2 (by decide)).1.const_mul (-2 * lam))
    have htop : Tendsto Φu atTop (𝓝 0) := by
      rw [hΦu_poly]
      simpa using (((hdec_u w 0 (by decide)).2.const_mul (-lam ^ 3 - lam * w)).add
        ((hdec_u w 1 (by decide)).2.const_mul (3 * lam ^ 2 + w))).add
        ((hdec_u w 2 (by decide)).2.const_mul (-2 * lam))
    have h1a : Integrable (fun u ↦ (-2 * lam) * Gu (u, w)) := hGu_w.const_mul (-2 * lam)
    have hzero := integral_of_hasDerivAt_of_tendsto hΦu_deriv (h1a.add hFu_w) hbot htop
    rw [integral_add h1a hFu_w, integral_const_mul, sub_zero] at hzero
    linarith
  have hFw_eval : ∫ uw, Fw uw = ∫ uw, Gw uw := by
    change (∫ uw, Fw uw ∂volume.prod volume) = ∫ uw, Gw uw ∂volume.prod volume
    rw [integral_prod Fw hFw_int, integral_prod Gw hGw_int]
    refine integral_congr_ae ?_
    filter_upwards [hFw_int.prod_right_ae, hGw_int.prod_right_ae] with u hFw_u hGw_u
    let Φw : ℝ → ℝ := fun w ↦ (lam ^ 2 + w - 2 * lam * u) * ((lam * u - w) * P₀ (u, w))
    have hΦw_deriv : ∀ w, HasDerivAt Φw ((-1) * Gw (u, w) + Fw (u, w)) w := by
      intro w
      have h1 : HasDerivAt (fun w' ↦ lam ^ 2 + w' - 2 * lam * u) (0 + 1 - 0) w :=
        ((hasDerivAt_const w (lam ^ 2)).add (hasDerivAt_id w)).sub
          (hasDerivAt_const w (2 * lam * u))
      have h2 : HasDerivAt (fun w' ↦ (lam * u - w') * P₀ (u, w'))
          (deriv (fun w' ↦ (lam * u - w') * P₀ (u, w')) w) w :=
        ((((differentiable_const (lam * u)).sub differentiable_id).mul
          (hw_diff u)).differentiableAt).hasDerivAt
      exact (h1.mul h2).congr_deriv (by dsimp [Gw, Fw, g]; ring)
    have hΦw_poly : Φw = fun w ↦
        (lam ^ 3 * u - 2 * lam ^ 2 * u ^ 2) * (w ^ 0 * P₀ (u, w)) +
          (-lam ^ 2 + 3 * lam * u) * (w ^ 1 * P₀ (u, w)) +
          (-1) * (w ^ 2 * P₀ (u, w)) := by ext w; dsimp [Φw]; ring
    have hbot : Tendsto Φw atBot (𝓝 0) := by
      rw [hΦw_poly]
      simpa using (((hdec_w u 0 (by decide)).1.const_mul (lam ^ 3 * u - 2 * lam ^ 2 * u ^ 2)).add
        ((hdec_w u 1 (by decide)).1.const_mul (-lam ^ 2 + 3 * lam * u))).add
        ((hdec_w u 2 (by decide)).1.const_mul (-1))
    have htop : Tendsto Φw atTop (𝓝 0) := by
      rw [hΦw_poly]
      simpa using (((hdec_w u 0 (by decide)).2.const_mul (lam ^ 3 * u - 2 * lam ^ 2 * u ^ 2)).add
        ((hdec_w u 1 (by decide)).2.const_mul (-lam ^ 2 + 3 * lam * u))).add
        ((hdec_w u 2 (by decide)).2.const_mul (-1))
    have h1a : Integrable (fun w ↦ (-1 : ℝ) * Gw (u, w)) := hGw_u.const_mul (-1)
    have hzero := integral_of_hasDerivAt_of_tendsto hΦw_deriv (h1a.add hFw_u) hbot htop
    rw [integral_add h1a hFw_u, integral_const_mul, sub_zero] at hzero
    linarith
  have hpt : (fun uw ↦ g uw * (transportMomentDriftFPOp kbar D lam P₀ uw -
        transportMomentDriftFPOp ki D lam P₀ uw)) =
      fun uw ↦ (-(ki - kbar)) * Fu uw + (2 * (ki - kbar)) * Fw uw := by
    ext uw
    rw [transportMomentDriftFPOp_decomp kbar D lam hP₀ uw,
      transportMomentDriftFPOp_decomp ki D lam hP₀ uw]
    dsimp [Fu, Fw]; ring
  have h1 : Integrable (fun uw ↦ (-(ki - kbar)) * Fu uw) := hFu_int.const_mul (-(ki - kbar))
  have h2 : Integrable (fun uw ↦ (2 * (ki - kbar)) * Fw uw) := hFw_int.const_mul (2 * (ki - kbar))
  rw [hpt, integral_add h1 h2, integral_const_mul, integral_const_mul, hFu_eval, hFw_eval]
  have hcomb : (2 * (ki - kbar)) * (∫ uw, g uw * P₀ uw) =
      (-(ki - kbar)) * (2 * lam * ∫ uw, Gu uw) + (2 * (ki - kbar)) * ∫ uw, Gw uw := by
    have hlin : (fun uw ↦ (2 * (ki - kbar)) * (g uw * P₀ uw)) =
        fun uw ↦ (-(ki - kbar) * (2 * lam)) * Gu uw + (2 * (ki - kbar)) * Gw uw := by
      ext uw; dsimp [g, Gu, Gw]; ring
    have ha : Integrable (fun uw ↦ (-(ki - kbar) * (2 * lam)) * Gu uw) :=
      hGu_int.const_mul _
    have hb : Integrable (fun uw ↦ (2 * (ki - kbar)) * Gw uw) := hGw_int.const_mul _
    have hint := congrArg (fun f : ℝ × ℝ → ℝ ↦ ∫ uw, f uw) hlin
    rw [integral_const_mul, integral_add ha hb, integral_const_mul, integral_const_mul] at hint
    linarith
  linarith

section Homogenization

variable {ι : Type*} [Fintype ι]

/-- Order-`ε⁰` Fokker-Planck balance condition in the fast-switching expansion `M ↦ ε⁻¹ • M`,
matching `π_i ∂_t P₀` (`dP₀`) against mode drift on `π_i P₀` plus transitions `∑_j M_{ij} P₁_j`. -/
def MultiscaleOrderZeroBalance (M : Matrix ι ι ℝ) (k π : ι → ℝ) (D lam : ℝ)
    (P₀ dP₀ : ℝ × ℝ → ℝ) (P₁ : ι → ℝ × ℝ → ℝ) : Prop :=
  ∀ i uw, π i * dP₀ uw =
    transportMomentDriftFPOp (k i) D lam (fun z ↦ π i * P₀ z) uw + ∑ j, M i j * P₁ j uw

lemma multiscaleOrderZeroBalance_def (M : Matrix ι ι ℝ) (k π : ι → ℝ) (D lam : ℝ)
    (P₀ dP₀ : ℝ × ℝ → ℝ) (P₁ : ι → ℝ × ℝ → ℝ) :
    MultiscaleOrderZeroBalance M k π D lam P₀ dP₀ P₁ ↔
      ∀ i uw, π i * dP₀ uw =
        transportMomentDriftFPOp (k i) D lam (fun z ↦ π i * P₀ z) uw + ∑ j, M i j * P₁ j uw := by
  rfl

@[simp]
lemma multiscaleOrderZeroBalance_iff {M : Matrix ι ι ℝ} {k π : ι → ℝ} {D lam : ℝ}
    {P₀ dP₀ : ℝ × ℝ → ℝ} {P₁ : ι → ℝ × ℝ → ℝ} :
    MultiscaleOrderZeroBalance M k π D lam P₀ dP₀ P₁ ↔
      ∀ i uw, π i * dP₀ uw =
        transportMomentDriftFPOp (k i) D lam (fun z ↦ π i * P₀ z) uw + ∑ j, M i j * P₁ j uw := by
  rfl

/-- Summing `MultiscaleOrderZeroBalance` over all modes eliminates `P₁` by column-sum conservation
and shows that `P₀` obeys the homogenized Fokker-Planck equation with effective stiffness
`meanStiffness k π`. -/
theorem homogenizedFPOp_of_multiscaleOrderZeroBalance {M : Matrix ι ι ℝ}
    (hM : IsMasterRateMatrix M) {k π : ι → ℝ} (hπ : IsStationaryDist M π)
    {D lam : ℝ} {P₀ dP₀ : ℝ × ℝ → ℝ} {P₁ : ι → ℝ × ℝ → ℝ}
    (hP₀ : Differentiable ℝ P₀)
    (hBal : MultiscaleOrderZeroBalance M k π D lam P₀ dP₀ P₁) (uw : ℝ × ℝ) :
    dP₀ uw = transportMomentDriftFPOp (meanStiffness k π) D lam P₀ uw := by
  have hsum : ∑ i, π i * dP₀ uw =
      ∑ i, (transportMomentDriftFPOp (k i) D lam (fun z ↦ π i * P₀ z) uw +
        ∑ j, M i j * P₁ j uw) :=
    Finset.sum_congr rfl fun i _ ↦ multiscaleOrderZeroBalance_iff.mp hBal i uw
  have hLHS : ∑ i, π i * dP₀ uw = dP₀ uw := by
    rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]
  have hMsum : ∑ i, ∑ j, M i j * P₁ j uw = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul, hM.col_sum_eq_zero j, zero_mul]
  rw [hLHS, Finset.sum_add_distrib, hMsum, add_zero] at hsum
  rw [hsum, transportMomentDriftFPOp_decomp (meanStiffness k π) D lam hP₀ uw]
  have hterm : ∀ i, transportMomentDriftFPOp (k i) D lam (fun z ↦ π i * P₀ z) uw =
      (k i * π i) * deriv (fun u ↦ (u - lam) * P₀ (u, uw.2)) uw.1 -
        2 * (k i * π i) * deriv (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w)) uw.2 -
        2 * D * π i * deriv (fun w ↦ P₀ (uw.1, w)) uw.2 := fun i ↦ by
    rw [transportMomentDriftFPOp_const_mul, transportMomentDriftFPOp_decomp (k i) D lam hP₀ uw]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h1k : ∑ i, (k i * π i) * deriv (fun u ↦ (u - lam) * P₀ (u, uw.2)) uw.1 =
      (∑ i, k i * π i) * deriv (fun u ↦ (u - lam) * P₀ (u, uw.2)) uw.1 :=
    (Finset.sum_mul ..).symm
  have h2k : ∑ i, 2 * (k i * π i) * deriv (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w)) uw.2 =
      2 * (∑ i, k i * π i) * deriv (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w)) uw.2 := by
    rw [← Finset.sum_mul, Finset.mul_sum]
  have h2D : ∑ i, 2 * D * π i * deriv (fun w ↦ P₀ (uw.1, w)) uw.2 =
      2 * D * (∑ i, π i) * deriv (fun w ↦ P₀ (uw.1, w)) uw.2 := by
    rw [← Finset.sum_mul, Finset.mul_sum]
  rw [h1k, h2k, h2D, hπ.sum_eq_one, ← meanStiffness_def]
  ring

/-! ### Multiscale jump-rate and stiffness-weighted expectations -/

/-- Scaling linearity of `stiffnessRateExpectation` with respect to the rate matrix `M`. -/
theorem stiffnessRateExpectation_smul (c : ℝ) (M : Matrix ι ι ℝ) (k : ι → ℝ)
    (P : ι → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    stiffnessRateExpectation (c • M) k P f = c * stiffnessRateExpectation M k P f := by
  rw [stiffnessRateExpectation_def, stiffnessRateExpectation_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun uw ↦ f uw * (k i - k j) * (c • M) i j * P j uw) =
      fun uw ↦ c * (f uw * (k i - k j) * M i j * P j uw) := by
    ext uw; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [heq, integral_const_mul]

/-- Exact order-`ε⁰` identity: for any nonzero `ε`, the jump-rate expectation of `λ² + w - 2 λ u`
under the first-order multiscale expansion `π_i P₀ + ε P₁_i` with rescaled generator `ε⁻¹ • M`
equals `2 σ_k² ∫ (λ² + w - 2 λ u) P₀`. -/
theorem stiffnessRateExpectation_multiscale_orderZero {M : Matrix ι ι ℝ}
    (hM : IsMasterRateMatrix M) {k π : ι → ℝ} (hπ : IsStationaryDist M π)
    {D lam : ℝ} {P₀ dP₀ : ℝ × ℝ → ℝ} {P₁ : ι → ℝ × ℝ → ℝ}
    (hP₀ : Differentiable ℝ P₀)
    (hBal : MultiscaleOrderZeroBalance M k π D lam P₀ dP₀ P₁)
    (hP₀_int : Integrable P₀)
    (hP₀_u : Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₀ uw))
    (hP₀_w : Integrable (fun uw : ℝ × ℝ ↦ uw.2 * P₀ uw))
    (hP₀_du : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun u ↦ P₀ (u, uw.2)) uw.1))
    (hP₀_dw : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun w ↦ P₀ (uw.1, w)) uw.2))
    (hdec_u : ∀ (w : ℝ) (m : ℕ), m ≤ 2 →
      Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
        Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atTop (𝓝 0))
    (hdec_w : ∀ (u : ℝ) (m : ℕ), m ≤ 2 →
      Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
        Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atTop (𝓝 0))
    (hP₁_int : ∀ j, Integrable (fun uw : ℝ × ℝ ↦ (lam ^ 2 + uw.2 - 2 * lam * uw.1) * P₁ j uw))
    {ε : ℝ} (hε : ε ≠ 0) :
    stiffnessRateExpectation (ε⁻¹ • M) k (fun i uw ↦ π i * P₀ uw + ε * P₁ i uw)
        (fun uw ↦ lam ^ 2 + uw.2 - 2 * lam * uw.1) =
      2 * stiffnessVar k π * ∫ uw, (lam ^ 2 + uw.2 - 2 * lam * uw.1) * P₀ uw := by
  let g : ℝ × ℝ → ℝ := fun uw ↦ lam ^ 2 + uw.2 - 2 * lam * uw.1
  have hgP₀_int : Integrable (fun uw ↦ g uw * P₀ uw) :=
    integrable_quadratic_mul lam hP₀_int hP₀_u hP₀_w
  rw [stiffnessRateExpectation_smul, stiffnessRateExpectation_eq_sum_modeExpectation hM k]
  have hmode : ∀ j, modeExpectation (fun i uw ↦ π i * P₀ uw + ε * P₁ i uw) g j =
      π j * (∫ uw, g uw * P₀ uw) + ε * (∫ uw, g uw * P₁ j uw) := by
    intro j
    rw [modeExpectation_apply]
    have ha : Integrable (fun uw ↦ π j * (g uw * P₀ uw)) := hgP₀_int.const_mul (π j)
    have hb : Integrable (fun uw ↦ ε * (g uw * P₁ j uw)) := (hP₁_int j).const_mul ε
    have heq : (fun uw ↦ g uw * (π j * P₀ uw + ε * P₁ j uw)) =
        fun uw ↦ π j * (g uw * P₀ uw) + ε * (g uw * P₁ j uw) := by ext uw; ring
    rw [heq, integral_add ha hb, integral_const_mul, integral_const_mul]
  have hrow : ∀ i, ∑ j, k i * M i j *
        modeExpectation (fun l uw ↦ π l * P₀ uw + ε * P₁ l uw) g j =
      ε * (k i * ∫ uw, g uw * ∑ j, M i j * P₁ j uw) := by
    intro i
    have hm_sum : ∑ j, k i * M i j *
          modeExpectation (fun l uw ↦ π l * P₀ uw + ε * P₁ l uw) g j =
        ∑ j, k i * M i j * (π j * (∫ uw, g uw * P₀ uw) + ε * (∫ uw, g uw * P₁ j uw)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hmode j]
    rw [hm_sum]
    have hsplit : ∑ j, k i * M i j * (π j * (∫ uw, g uw * P₀ uw) + ε * (∫ uw, g uw * P₁ j uw)) =
        k i * (∑ j, M i j * π j) * (∫ uw, g uw * P₀ uw) +
          ε * (k i * ∑ j, M i j * ∫ uw, g uw * P₁ j uw) := by
      calc
        ∑ j, k i * M i j * (π j * (∫ uw, g uw * P₀ uw) + ε * (∫ uw, g uw * P₁ j uw))
            = ∑ j, ((k i * (∫ uw, g uw * P₀ uw)) * (M i j * π j) +
                (ε * k i) * (M i j * ∫ uw, g uw * P₁ j uw)) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (k i * (∫ uw, g uw * P₀ uw)) * (∑ j, M i j * π j) +
              (ε * k i) * ∑ j, M i j * ∫ uw, g uw * P₁ j uw := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = k i * (∑ j, M i j * π j) * (∫ uw, g uw * P₀ uw) +
              ε * (k i * ∑ j, M i j * ∫ uw, g uw * P₁ j uw) := by ring
    rw [hsplit, hπ.sum_mul_eq_zero i, mul_zero, zero_mul, zero_add]
    congr 2
    have hsum_int : (∫ uw, g uw * ∑ j, M i j * P₁ j uw) =
        ∑ j, M i j * ∫ uw, g uw * P₁ j uw := by
      have heq : (fun uw ↦ g uw * ∑ j, M i j * P₁ j uw) =
          fun uw ↦ ∑ j, M i j * (g uw * P₁ j uw) := by
        ext uw; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq, integral_sum_real Finset.univ fun j _ ↦ (hP₁_int j).const_mul (M i j)]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    exact hsum_int.symm
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, ← Finset.mul_sum, inv_mul_cancel_left₀ hε]
  have hP₁_sub : ∀ i uw, ∑ j, M i j * P₁ j uw =
      π i * (transportMomentDriftFPOp (meanStiffness k π) D lam P₀ uw -
        transportMomentDriftFPOp (k i) D lam P₀ uw) := by
    intro i uw
    have hb := multiscaleOrderZeroBalance_iff.mp hBal i uw
    have hh := homogenizedFPOp_of_multiscaleOrderZeroBalance hM hπ hP₀ hBal uw
    rw [hh, transportMomentDriftFPOp_const_mul] at hb
    linarith
  have hi_eval : ∀ i, k i * ∫ uw, g uw * ∑ j, M i j * P₁ j uw =
      k i * (2 * (k i - meanStiffness k π) * π i * ∫ uw, g uw * P₀ uw) := by
    intro i
    congr 1
    have heq : (fun uw ↦ g uw * ∑ j, M i j * P₁ j uw) =
        fun uw ↦ π i * (g uw * (transportMomentDriftFPOp (meanStiffness k π) D lam P₀ uw -
          transportMomentDriftFPOp (k i) D lam P₀ uw)) := by
      ext uw; rw [hP₁_sub i uw]; ring
    rw [heq, integral_const_mul,
      integral_quadraticDisplacement_driftDiff (meanStiffness k π) (k i) D lam hP₀
        hP₀_int hP₀_u hP₀_w hP₀_du hP₀_dw hdec_u hdec_w]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ hi_eval i]
  calc
    ∑ i, k i * (2 * (k i - meanStiffness k π) * π i * ∫ uw, g uw * P₀ uw)
        = (2 * ∫ uw, g uw * P₀ uw) * ∑ i, k i * (k i - meanStiffness k π) * π i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 2 * stiffnessVar k π * ∫ uw, g uw * P₀ uw := by
          rw [sum_mul_sub_meanStiffness_eq_stiffnessVar k hπ.sum_eq_one]; ring

/-- First-order fast-switching asymptotics `⟨k u⟩ = k̄ ⟨u⟩₀ + O(ε)` as `ε → 0⁺`. -/
theorem stiffnessWeightedExpectation_fst_isBigO (k π : ι → ℝ)
    {P₀ : ℝ × ℝ → ℝ} {P₁ : ι → ℝ × ℝ → ℝ} {R : ℝ → ι → ℝ × ℝ → ℝ}
    (hP₀_u : Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₀ uw))
    (hP₁_u : ∀ i, Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₁ i uw))
    {C : ℝ}
    (hR_u : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ i, Integrable (fun uw : ℝ × ℝ ↦ uw.1 * R ε i uw)) ∧
      ∀ i, |∫ uw, uw.1 * R ε i uw| ≤ C) :
    (fun ε ↦ stiffnessWeightedExpectation k (multiscaleDensity π P₀ P₁ R ε) Prod.fst -
        meanStiffness k π * ∫ uw, uw.1 * P₀ uw) =O[𝓝[>] (0 : ℝ)] id := by
  let B : ℝ := (∑ i, |k i * ∫ uw, uw.1 * P₁ i uw|) + ∑ i, |k i| * max C 0
  refine IsBigO.of_bound B ?_
  have hlt1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
  filter_upwards [hlt1, hR_u] with ε ⟨hε0, hε1⟩ ⟨hR_int, hR_bd⟩
  have hexp : stiffnessWeightedExpectation k (multiscaleDensity π P₀ P₁ R ε) Prod.fst -
      meanStiffness k π * (∫ uw, uw.1 * P₀ uw) =
      ε * ((∑ i, k i * ∫ uw, uw.1 * P₁ i uw) +
        ε * ∑ i, k i * ∫ uw, uw.1 * R ε i uw) := by
    rw [stiffnessWeightedExpectation_def, meanStiffness_def]
    have hi : ∀ i, (∫ uw, k i * uw.1 * multiscaleDensity π P₀ P₁ R ε i uw) =
        (k i * π i) * (∫ uw, uw.1 * P₀ uw) + ε * (k i * ∫ uw, uw.1 * P₁ i uw) +
          ε ^ 2 * (k i * ∫ uw, uw.1 * R ε i uw) := by
      intro i
      have ha : Integrable (fun uw : ℝ × ℝ ↦ (k i * π i) * (uw.1 * P₀ uw)) :=
        hP₀_u.const_mul _
      have hb : Integrable (fun uw : ℝ × ℝ ↦ (ε * k i) * (uw.1 * P₁ i uw)) :=
        (hP₁_u i).const_mul _
      have hab : Integrable (fun uw : ℝ × ℝ ↦
          (k i * π i) * (uw.1 * P₀ uw) + (ε * k i) * (uw.1 * P₁ i uw)) := ha.add hb
      have hc : Integrable (fun uw : ℝ × ℝ ↦ (ε ^ 2 * k i) * (uw.1 * R ε i uw)) :=
        (hR_int i).const_mul _
      have heq : (fun uw : ℝ × ℝ ↦ k i * uw.1 * multiscaleDensity π P₀ P₁ R ε i uw) =
          fun uw ↦ ((k i * π i) * (uw.1 * P₀ uw) + (ε * k i) * (uw.1 * P₁ i uw)) +
            (ε ^ 2 * k i) * (uw.1 * R ε i uw) := by
        ext uw; rw [multiscaleDensity_apply]; ring
      rw [heq, integral_add hab hc, integral_add ha hb, integral_const_mul,
        integral_const_mul, integral_const_mul]
      ring
    simp_rw [hi]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hexp, Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_mul, abs_of_pos hε0, mul_comm B ε]
  refine mul_le_mul_of_nonneg_left ?_ hε0.le
  have htri1 : |(∑ i, k i * ∫ uw, uw.1 * P₁ i uw) + ε * ∑ i, k i * ∫ uw, uw.1 * R ε i uw| ≤
      |∑ i, k i * ∫ uw, uw.1 * P₁ i uw| + |ε| * |∑ i, k i * ∫ uw, uw.1 * R ε i uw| := by
    simpa [abs_mul] using abs_add_le (∑ i, k i * ∫ uw, uw.1 * P₁ i uw)
      (ε * ∑ i, k i * ∫ uw, uw.1 * R ε i uw)
  have h1 : |∑ i, k i * ∫ uw, uw.1 * P₁ i uw| ≤ ∑ i, |k i * ∫ uw, uw.1 * P₁ i uw| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ i, k i * ∫ uw, uw.1 * R ε i uw| ≤ ∑ i, |k i| * max C 0 := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (le_trans (hR_bd i) (le_max_left C 0)) (abs_nonneg _)
  have hε_le : |ε| * |∑ i, k i * ∫ uw, uw.1 * R ε i uw| ≤ ∑ i, |k i| * max C 0 := by
    rw [abs_of_pos hε0]
    calc
      ε * |∑ i, k i * ∫ uw, uw.1 * R ε i uw| ≤ 1 * (∑ i, |k i| * max C 0) :=
        mul_le_mul hε1.le h2 (abs_nonneg _) zero_le_one
      _ = ∑ i, |k i| * max C 0 := one_mul _
  dsimp [B]; linarith

/-- Fast-switching multiscale jump-rate expectation
`⟨k̇ (λ² + w - 2 λ u)⟩ = 2 σ_k² ∫ (λ² + w - 2 λ u) P₀ + O(ε)` as `ε → 0⁺`. -/
theorem stiffnessRateExpectation_quadraticDisplacement_isBigO {M : Matrix ι ι ℝ}
    (hM : IsMasterRateMatrix M) {k π : ι → ℝ} (hπ : IsStationaryDist M π)
    {D lam : ℝ} {P₀ dP₀ : ℝ × ℝ → ℝ} {P₁ : ι → ℝ × ℝ → ℝ} {R : ℝ → ι → ℝ × ℝ → ℝ}
    (hP₀ : Differentiable ℝ P₀)
    (hBal : MultiscaleOrderZeroBalance M k π D lam P₀ dP₀ P₁)
    (hP₀_int : Integrable P₀)
    (hP₀_u : Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₀ uw))
    (hP₀_w : Integrable (fun uw : ℝ × ℝ ↦ uw.2 * P₀ uw))
    (hP₀_du : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun u ↦ P₀ (u, uw.2)) uw.1))
    (hP₀_dw : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun w ↦ P₀ (uw.1, w)) uw.2))
    (hdec_u : ∀ (w : ℝ) (m : ℕ), m ≤ 2 →
      Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
        Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atTop (𝓝 0))
    (hdec_w : ∀ (u : ℝ) (m : ℕ), m ≤ 2 →
      Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
        Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atTop (𝓝 0))
    (hP₁_int : ∀ j, Integrable (fun uw : ℝ × ℝ ↦ (lam ^ 2 + uw.2 - 2 * lam * uw.1) * P₁ j uw))
    {C : ℝ}
    (hR_int : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ j, Integrable (fun uw : ℝ × ℝ ↦ (lam ^ 2 + uw.2 - 2 * lam * uw.1) * R ε j uw)) ∧
        ∀ j, |∫ uw, (lam ^ 2 + uw.2 - 2 * lam * uw.1) * R ε j uw| ≤ C) :
    (fun ε ↦ stiffnessRateExpectation (ε⁻¹ • M) k (multiscaleDensity π P₀ P₁ R ε)
          (fun uw ↦ lam ^ 2 + uw.2 - 2 * lam * uw.1) -
        2 * stiffnessVar k π * ∫ uw, (lam ^ 2 + uw.2 - 2 * lam * uw.1) * P₀ uw) =O[𝓝[>] (0 : ℝ)]
      id := by
  let g : ℝ × ℝ → ℝ := fun uw ↦ lam ^ 2 + uw.2 - 2 * lam * uw.1
  let B : ℝ := ∑ i, ∑ j, |(k i - k j) * M i j| * max C 0
  refine IsBigO.of_bound B ?_
  have hgP₀_int : Integrable (fun uw ↦ g uw * P₀ uw) :=
    integrable_quadratic_mul lam hP₀_int hP₀_u hP₀_w
  filter_upwards [self_mem_nhdsWithin, hR_int] with ε (hε0 : 0 < ε) ⟨hR_i, hR_bd⟩
  have hsplit : stiffnessRateExpectation (ε⁻¹ • M) k (multiscaleDensity π P₀ P₁ R ε) g =
      stiffnessRateExpectation (ε⁻¹ • M) k (fun i uw ↦ π i * P₀ uw + ε * P₁ i uw) g +
        ε * ∑ i, ∑ j, (k i - k j) * M i j * ∫ uw, g uw * R ε j uw := by
    rw [stiffnessRateExpectation_def, stiffnessRateExpectation_def]
    have hij : ∀ i j, (∫ uw, g uw * (k i - k j) * (ε⁻¹ • M) i j *
          multiscaleDensity π P₀ P₁ R ε j uw) =
        (∫ uw, g uw * (k i - k j) * (ε⁻¹ • M) i j * (π j * P₀ uw + ε * P₁ j uw)) +
          ε * ((k i - k j) * M i j * ∫ uw, g uw * R ε j uw) := by
      intro i j
      have ha_base : Integrable (fun uw ↦ g uw * (π j * P₀ uw + ε * P₁ j uw)) := by
        have h1 : Integrable (fun uw ↦ π j * (g uw * P₀ uw) + ε * (g uw * P₁ j uw)) :=
          (hgP₀_int.const_mul (π j)).add ((hP₁_int j).const_mul ε)
        exact h1.congr (Filter.Eventually.of_forall fun uw ↦ by ring)
      have ha : Integrable (fun uw ↦
          ((k i - k j) * (ε⁻¹ • M) i j) * (g uw * (π j * P₀ uw + ε * P₁ j uw))) :=
        ha_base.const_mul _
      have hb : Integrable (fun uw ↦ (ε * ((k i - k j) * M i j)) * (g uw * R ε j uw)) :=
        (hR_i j).const_mul _
      have heq : (fun uw ↦ g uw * (k i - k j) * (ε⁻¹ • M) i j *
            multiscaleDensity π P₀ P₁ R ε j uw) =
          fun uw ↦ ((k i - k j) * (ε⁻¹ • M) i j) * (g uw * (π j * P₀ uw + ε * P₁ j uw)) +
            (ε * ((k i - k j) * M i j)) * (g uw * R ε j uw) := by
        ext uw
        simp only [multiscaleDensity_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hε0.ne']
      have ha_eq : (∫ uw, ((k i - k j) * (ε⁻¹ • M) i j) *
            (g uw * (π j * P₀ uw + ε * P₁ j uw))) =
          ∫ uw, g uw * (k i - k j) * (ε⁻¹ • M) i j * (π j * P₀ uw + ε * P₁ j uw) :=
        integral_congr_ae (Filter.Eventually.of_forall fun uw ↦ by ring)
      rw [heq, integral_add ha hb, ha_eq, integral_const_mul]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hij i j]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hexact := stiffnessRateExpectation_multiscale_orderZero hM hπ hP₀ hBal
    hP₀_int hP₀_u hP₀_w hP₀_du hP₀_dw hdec_u hdec_w hP₁_int hε0.ne'
  rw [hsplit, hexact, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, id_eq,
    abs_mul, abs_of_pos hε0, mul_comm B ε]
  refine mul_le_mul_of_nonneg_left ?_ hε0.le
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (le_trans (hR_bd j) (le_max_left C 0)) (abs_nonneg _)

/-- Specialization of `stiffnessRateExpectation_quadraticDisplacement_isBigO` to fixed trap
center `λ = 0`, giving `⟨k̇ w⟩ = 2 σ_k² ⟨w⟩₀ + O(ε)` as `ε → 0⁺`. -/
theorem stiffnessRateExpectation_snd_isBigO {M : Matrix ι ι ℝ}
    (hM : IsMasterRateMatrix M) {k π : ι → ℝ} (hπ : IsStationaryDist M π)
    {D : ℝ} {P₀ dP₀ : ℝ × ℝ → ℝ} {P₁ : ι → ℝ × ℝ → ℝ} {R : ℝ → ι → ℝ × ℝ → ℝ}
    (hP₀ : Differentiable ℝ P₀)
    (hBal : MultiscaleOrderZeroBalance M k π D 0 P₀ dP₀ P₁)
    (hP₀_int : Integrable P₀)
    (hP₀_u : Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₀ uw))
    (hP₀_w : Integrable (fun uw : ℝ × ℝ ↦ uw.2 * P₀ uw))
    (hP₀_du : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun u ↦ P₀ (u, uw.2)) uw.1))
    (hP₀_dw : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun w ↦ P₀ (uw.1, w)) uw.2))
    (hdec_u : ∀ (w : ℝ) (m : ℕ), m ≤ 2 →
      Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
        Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atTop (𝓝 0))
    (hdec_w : ∀ (u : ℝ) (m : ℕ), m ≤ 2 →
      Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
        Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atTop (𝓝 0))
    (hP₁_w : ∀ j, Integrable (fun uw : ℝ × ℝ ↦ uw.2 * P₁ j uw))
    {C : ℝ}
    (hR_w : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ j, Integrable (fun uw : ℝ × ℝ ↦ uw.2 * R ε j uw)) ∧
        ∀ j, |∫ uw, uw.2 * R ε j uw| ≤ C) :
    (fun ε ↦ stiffnessRateExpectation (ε⁻¹ • M) k (multiscaleDensity π P₀ P₁ R ε) Prod.snd -
        2 * stiffnessVar k π * ∫ uw, uw.2 * P₀ uw) =O[𝓝[>] (0 : ℝ)] id := by
  have hg : (fun uw : ℝ × ℝ ↦ (0 : ℝ) ^ 2 + uw.2 - 2 * 0 * uw.1) = Prod.snd := by
    ext uw; simp
  simpa [hg] using stiffnessRateExpectation_quadraticDisplacement_isBigO hM hπ hP₀ hBal
    hP₀_int hP₀_u hP₀_w hP₀_du hP₀_dw hdec_u hdec_w (by simpa [hg] using hP₁_w)
    (by simpa [hg] using hR_w)

/-- Stiffening/softening trap multiscale reduction: for driven stiffness `λ_stiff + k_i` with
zero-mean fluctuations (`meanStiffness k π = 0`) and fixed trap center `0`, the homogenized
effective stiffness equals `λ_stiff` while `⟨k̇ w⟩ = 2 (∑_i k_i² π_i) ⟨w⟩₀ + O(ε)`. -/
theorem stiffening_stiffnessRateExpectation_snd_isBigO {M : Matrix ι ι ℝ}
    (hM : IsMasterRateMatrix M) {k π : ι → ℝ} (hπ : IsStationaryDist M π)
    (hk0 : meanStiffness k π = 0)
    {D lamStiff : ℝ} {P₀ dP₀ : ℝ × ℝ → ℝ} {P₁ : ι → ℝ × ℝ → ℝ} {R : ℝ → ι → ℝ × ℝ → ℝ}
    (hP₀ : Differentiable ℝ P₀)
    (hBal : MultiscaleOrderZeroBalance M (fun i ↦ lamStiff + k i) π D 0 P₀ dP₀ P₁)
    (hP₀_int : Integrable P₀)
    (hP₀_u : Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₀ uw))
    (hP₀_w : Integrable (fun uw : ℝ × ℝ ↦ uw.2 * P₀ uw))
    (hP₀_du : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun u ↦ P₀ (u, uw.2)) uw.1))
    (hP₀_dw : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun w ↦ P₀ (uw.1, w)) uw.2))
    (hdec_u : ∀ (w : ℝ) (m : ℕ), m ≤ 2 →
      Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
        Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atTop (𝓝 0))
    (hdec_w : ∀ (u : ℝ) (m : ℕ), m ≤ 2 →
      Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
        Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atTop (𝓝 0))
    (hP₁_w : ∀ j, Integrable (fun uw : ℝ × ℝ ↦ uw.2 * P₁ j uw))
    {C : ℝ}
    (hR_w : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ j, Integrable (fun uw : ℝ × ℝ ↦ uw.2 * R ε j uw)) ∧
        ∀ j, |∫ uw, uw.2 * R ε j uw| ≤ C) :
    (∀ uw, dP₀ uw = transportMomentDriftFPOp lamStiff D 0 P₀ uw) ∧
      ((fun ε ↦ stiffnessRateExpectation (ε⁻¹ • M) k (multiscaleDensity π P₀ P₁ R ε) Prod.snd -
          2 * (∑ i, k i ^ 2 * π i) * ∫ uw, uw.2 * P₀ uw) =O[𝓝[>] (0 : ℝ)] id) := by
  have hmean : meanStiffness (fun i ↦ lamStiff + k i) π = lamStiff := by
    rw [meanStiffness_def]
    have h1 : ∑ i, (lamStiff + k i) * π i = lamStiff * (∑ i, π i) + meanStiffness k π := by
      rw [meanStiffness_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, hπ.sum_eq_one, hk0]; ring
  have hvar : stiffnessVar (fun i ↦ lamStiff + k i) π = ∑ i, k i ^ 2 * π i := by
    rw [stiffnessVar_def, hmean, ← stiffnessVar_of_meanStiffness_eq_zero hk0, stiffnessVar_def,
      hk0]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hrate : ∀ ε, stiffnessRateExpectation (ε⁻¹ • M) (fun i ↦ lamStiff + k i)
      (multiscaleDensity π P₀ P₁ R ε) Prod.snd =
      stiffnessRateExpectation (ε⁻¹ • M) k (multiscaleDensity π P₀ P₁ R ε) Prod.snd := by
    intro ε
    rw [stiffnessRateExpectation_def, stiffnessRateExpectation_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; ext uw; ring
  refine ⟨fun uw ↦ ?_, ?_⟩
  · have hh := homogenizedFPOp_of_multiscaleOrderZeroBalance hM hπ hP₀ hBal uw
    rwa [hmean] at hh
  · have hO := stiffnessRateExpectation_snd_isBigO hM hπ hP₀ hBal hP₀_int hP₀_u hP₀_w
      hP₀_du hP₀_dw hdec_u hdec_w hP₁_w hR_w
    simpa [hrate, hvar] using hO

end Homogenization

/-! ### Joint non-vacuity witness on a 2D Gaussian product density -/

private lemma integrable_pow_mul_stdGaussian (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m * gaussianPDFReal 0 1 x) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using integrable_gaussianPDFReal 0 1
  · have hnorm : Integrable (fun x : ℝ ↦ ‖x‖ ^ m) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) m).integrable_norm_pow hm
    have hsmul := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero (g := fun x : ℝ ↦ ‖x‖ ^ m)).mp hnorm
    refine hsmul.mono'
      (((measurable_id.pow_const m).mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul, mul_comm, Real.norm_eq_abs]

private lemma tendsto_pow_mul_stdGaussian_atTop (m : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ m * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ ↦ x ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (pow_nonneg hx m) (Real.exp_nonneg _)
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have hx0 : 0 ≤ x := by linarith
      have hx2 : x ≤ (1 / 2 : ℝ) * x ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (pow_nonneg hx0 m)
  have heq : (fun x : ℝ ↦ x ^ m * gaussianPDFReal 0 1 x) =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ m * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    ext x
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : -(x ^ 2 / 2) = -(1 / 2 : ℝ) * x ^ 2 := by ring
    rw [hexp]; ring
  rw [heq]
  simpa using hbase.const_mul (Real.sqrt (2 * Real.pi))⁻¹

private lemma tendsto_pow_mul_stdGaussian_atBot (m : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ m * gaussianPDFReal 0 1 x) atBot (𝓝 0) := by
  have h := (tendsto_pow_mul_stdGaussian_atTop m).comp tendsto_neg_atBot_atTop
  have heq : (fun x : ℝ ↦ x ^ m * gaussianPDFReal 0 1 x) =
      fun x ↦ (-1 : ℝ) ^ m * ((-x) ^ m * gaussianPDFReal 0 1 (-x)) := by
    ext x
    rw [TauCeti.Probability.gaussianPDFReal_zero_neg]
    have hneg : (-x) ^ m = (-1 : ℝ) ^ m * x ^ m := by rw [neg_eq_neg_one_mul, mul_pow]
    have h1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [hneg]
    linear_combination -(x ^ m * gaussianPDFReal 0 1 x) * h1
  rw [heq]
  simpa using h.const_mul ((-1 : ℝ) ^ m)

/-- Joint non-vacuity witness on `ℝ × ℝ`: for the symmetric two-state intermittent trap
`intermittentRateMatrix r r` (`0 < r`, `0 < κ`) and the normalized 2D Gaussian product density
`P₀(u, w) = N(0, 1)(u) N(0, 1)(w)`, there exist explicit `dP₀`, first-order correction `P₁`,
and nonzero remainder `R` satisfying `MultiscaleOrderZeroBalance` and all regularity, moment,
decay, and remainder hypotheses of the multiscale averaging theorems simultaneously. -/
theorem exists_gaussianProd_multiscaleExpansion {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (D lam : ℝ) :
    let M := intermittentRateMatrix r r
    let k := intermittentStiffness κ
    let π := uniformDistFinTwo
    let P₀ : ℝ × ℝ → ℝ := fun uw ↦ gaussianPDFReal 0 1 uw.1 * gaussianPDFReal 0 1 uw.2
    ∃ (dP₀ : ℝ × ℝ → ℝ) (P₁ : Fin 2 → ℝ × ℝ → ℝ) (R : ℝ → Fin 2 → ℝ × ℝ → ℝ) (C : ℝ),
      IsMasterRateMatrix M ∧
      IsStationaryDist M π ∧
      0 < stiffnessVar k π ∧
      Differentiable ℝ P₀ ∧
      (∫ uw, P₀ uw = 1) ∧
      (R 1 0 (0, 0) ≠ 0) ∧
      MultiscaleOrderZeroBalance M k π D lam P₀ dP₀ P₁ ∧
      Integrable P₀ ∧
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₀ uw) ∧
      Integrable (fun uw : ℝ × ℝ ↦ uw.2 * P₀ uw) ∧
      (∀ m n : ℕ, m + n ≤ 2 →
        Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun u ↦ P₀ (u, uw.2)) uw.1)) ∧
      (∀ m n : ℕ, m + n ≤ 2 →
        Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun w ↦ P₀ (uw.1, w)) uw.2)) ∧
      (∀ (w : ℝ) (m : ℕ), m ≤ 2 →
        Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
          Tendsto (fun u ↦ u ^ m * P₀ (u, w)) atTop (𝓝 0)) ∧
      (∀ (u : ℝ) (m : ℕ), m ≤ 2 →
        Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atBot (𝓝 0) ∧
          Tendsto (fun w ↦ w ^ m * P₀ (u, w)) atTop (𝓝 0)) ∧
      (∀ j, Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₁ j uw)) ∧
      (∀ j, Integrable (fun uw : ℝ × ℝ ↦ (lam ^ 2 + uw.2 - 2 * lam * uw.1) * P₁ j uw)) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∀ j, Integrable (fun uw : ℝ × ℝ ↦ uw.1 * R ε j uw)) ∧
          (∀ j, |∫ uw, uw.1 * R ε j uw| ≤ C) ∧
          (∀ j, Integrable (fun uw : ℝ × ℝ ↦ (lam ^ 2 + uw.2 - 2 * lam * uw.1) * R ε j uw)) ∧
          ∀ j, |∫ uw, (lam ^ 2 + uw.2 - 2 * lam * uw.1) * R ε j uw| ≤ C) := by
  dsimp only
  let g₁ : ℝ → ℝ := gaussianPDFReal 0 1
  let P₀ : ℝ × ℝ → ℝ := fun uw ↦ g₁ uw.1 * g₁ uw.2
  have hg₁_diff : Differentiable ℝ g₁ :=
    fun x ↦ (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).differentiableAt
  have hg₁_deriv : ∀ x, deriv g₁ x = -x * g₁ x := fun x ↦ by
    have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).deriv
    simpa [g₁] using hd
  have hP₀_diff : Differentiable ℝ P₀ :=
    (hg₁_diff.comp differentiable_fst).mul (hg₁_diff.comp differentiable_snd)
  have hpow_prod : ∀ m n : ℕ, Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * P₀ uw) := by
    intro m n
    have h := (integrable_pow_mul_stdGaussian m).mul_prod (integrable_pow_mul_stdGaussian n)
    exact h.congr (Filter.Eventually.of_forall fun uw ↦ by dsimp [P₀, g₁]; ring)
  have hdu_eq : ∀ uw : ℝ × ℝ, deriv (fun u ↦ P₀ (u, uw.2)) uw.1 = -uw.1 * P₀ uw := by
    intro uw; dsimp [P₀]; rw [deriv_mul_const_field, hg₁_deriv uw.1]; ring
  have hdw_eq : ∀ uw : ℝ × ℝ, deriv (fun w ↦ P₀ (uw.1, w)) uw.2 = -uw.2 * P₀ uw := by
    intro uw; dsimp [P₀]; rw [deriv_const_mul_field, hg₁_deriv uw.2]; ring
  let dP₀ : ℝ × ℝ → ℝ := transportMomentDriftFPOp (κ / 2) D lam P₀
  let P₁ : Fin 2 → ℝ × ℝ → ℝ :=
    ![0, fun uw ↦ (1 / (2 * r)) * (dP₀ uw - transportMomentDriftFPOp 0 D lam P₀ uw)]
  let R : ℝ → Fin 2 → ℝ × ℝ → ℝ := fun _ _ uw ↦ P₀ uw
  have hP₀_int : Integrable P₀ := by simpa using hpow_prod 0 0
  have hP₀_u : Integrable (fun uw : ℝ × ℝ ↦ uw.1 * P₀ uw) := by simpa using hpow_prod 1 0
  have hP₀_w : Integrable (fun uw : ℝ × ℝ ↦ uw.2 * P₀ uw) := by simpa using hpow_prod 0 1
  have hP₀_du : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun u ↦ P₀ (u, uw.2)) uw.1) := by
    intro m n _
    refine (hpow_prod (m + 1) n).neg.congr (Filter.Eventually.of_forall fun uw ↦ ?_)
    simp only [Pi.neg_apply]; rw [hdu_eq uw]; ring
  have hP₀_dw : ∀ m n : ℕ, m + n ≤ 2 →
      Integrable (fun uw : ℝ × ℝ ↦ uw.1 ^ m * uw.2 ^ n * deriv (fun w ↦ P₀ (uw.1, w)) uw.2) := by
    intro m n _
    refine (hpow_prod m (n + 1)).neg.congr (Filter.Eventually.of_forall fun uw ↦ ?_)
    simp only [Pi.neg_apply]; rw [hdw_eq uw]; ring
  have hgP₀_int : Integrable (fun uw : ℝ × ℝ ↦ (lam ^ 2 + uw.2 - 2 * lam * uw.1) * P₀ uw) :=
    integrable_quadratic_mul lam hP₀_int hP₀_u hP₀_w
  let C : ℝ := max (|∫ uw, uw.1 * P₀ uw|) (|∫ uw, (lam ^ 2 + uw.2 - 2 * lam * uw.1) * P₀ uw|)
  have hp1_one : ∀ uw, P₁ 1 uw = (κ / (4 * r)) *
      (deriv (fun u ↦ (u - lam) * P₀ (u, uw.2)) uw.1 -
        2 * deriv (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w)) uw.2) := by
    intro uw
    simp only [P₁, Matrix.cons_val_one, Matrix.cons_val_fin_one, dP₀]
    rw [transportMomentDriftFPOp_decomp (κ / 2) D lam hP₀_diff uw,
      transportMomentDriftFPOp_decomp 0 D lam hP₀_diff uw]
    ring
  refine ⟨dP₀, P₁, R, C, isMasterRateMatrix_intermittentRateMatrix hr.le hr.le,
    isStationaryDist_intermittentRateMatrix_symm r,
    by rw [stiffnessVar_intermittent_symm]; positivity,
    hP₀_diff, ?_, ?_, ?_, hP₀_int, hP₀_u, hP₀_w, hP₀_du, hP₀_dw, ?_, ?_, ?_, ?_, ?_⟩
  · change (∫ uw, g₁ uw.1 * g₁ uw.2 ∂volume.prod volume) = 1
    rw [integral_prod_mul (μ := volume) (ν := volume) g₁ g₁,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
  · dsimp [R, P₀, g₁]
    exact mul_ne_zero (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'
      (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'
  · rw [multiscaleOrderZeroBalance_iff]
    intro i uw
    rw [transportMomentDriftFPOp_const_mul]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, uniformDistFinTwo_apply, intermittentStiffness_zero,
        Fin.sum_univ_two, intermittentRateMatrix_zero_zero, Matrix.cons_val_zero, Pi.zero_apply,
        mul_zero, intermittentRateMatrix_zero_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_add, P₁]
      change (1 / 2 : ℝ) * dP₀ uw = (1 / 2 : ℝ) * transportMomentDriftFPOp 0 D lam P₀ uw +
        r * ((1 / (2 * r)) * (dP₀ uw - transportMomentDriftFPOp 0 D lam P₀ uw))
      field_simp [hr.ne']; ring
    · simp only [Fin.mk_one, Fin.isValue, uniformDistFinTwo_apply, intermittentStiffness_one,
        Fin.sum_univ_two, intermittentRateMatrix_one_zero, Matrix.cons_val_zero, Pi.zero_apply,
        mul_zero, intermittentRateMatrix_one_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_add, P₁, dP₀]
      change (1 / 2 : ℝ) * transportMomentDriftFPOp (κ / 2) D lam P₀ uw =
        (1 / 2 : ℝ) * transportMomentDriftFPOp κ D lam P₀ uw +
          (-r) * ((1 / (2 * r)) * (transportMomentDriftFPOp (κ / 2) D lam P₀ uw -
            transportMomentDriftFPOp 0 D lam P₀ uw))
      rw [transportMomentDriftFPOp_decomp (κ / 2) D lam hP₀_diff uw,
        transportMomentDriftFPOp_decomp 0 D lam hP₀_diff uw,
        transportMomentDriftFPOp_decomp κ D lam hP₀_diff uw]
      field_simp [hr.ne']; ring
  · intro w m _
    have heq : (fun u ↦ u ^ m * P₀ (u, w)) = fun u ↦ g₁ w * (u ^ m * g₁ u) := by
      ext u; dsimp [P₀]; ring
    rw [heq]
    exact ⟨by simpa using (tendsto_pow_mul_stdGaussian_atBot m).const_mul (g₁ w),
      by simpa using (tendsto_pow_mul_stdGaussian_atTop m).const_mul (g₁ w)⟩
  · intro u m _
    have heq : (fun w ↦ w ^ m * P₀ (u, w)) = fun w ↦ g₁ u * (w ^ m * g₁ w) := by
      ext w; dsimp [P₀]; ring
    rw [heq]
    exact ⟨by simpa using (tendsto_pow_mul_stdGaussian_atBot m).const_mul (g₁ u),
      by simpa using (tendsto_pow_mul_stdGaussian_atTop m).const_mul (g₁ u)⟩
  · intro j
    fin_cases j
    · simp [P₁]
    · have hpoly : Integrable (fun uw : ℝ × ℝ ↦
          ((3 * (uw.1 ^ 1 * uw.2 ^ 0 * P₀ uw) + lam * (uw.1 ^ 2 * uw.2 ^ 0 * P₀ uw)) +
            ((-1) * (uw.1 ^ 3 * uw.2 ^ 0 * P₀ uw) +
              (2 * lam) * (uw.1 ^ 2 * uw.2 ^ 1 * P₀ uw))) +
            (-2) * (uw.1 ^ 1 * uw.2 ^ 2 * P₀ uw)) :=
        ((((hpow_prod 1 0).const_mul 3).add ((hpow_prod 2 0).const_mul lam)).add
          (((hpow_prod 3 0).const_mul (-1)).add ((hpow_prod 2 1).const_mul (2 * lam)))).add
          ((hpow_prod 1 2).const_mul (-2))
      refine (hpoly.const_mul (κ / (4 * r))).congr (Filter.Eventually.of_forall fun uw ↦ ?_)
      change _ = uw.1 * P₁ 1 uw
      rw [hp1_one uw]
      have hdu1 : deriv (fun u ↦ (u - lam) * P₀ (u, uw.2)) uw.1 =
          (1 - 0) * P₀ uw + (uw.1 - lam) * (-uw.1 * P₀ uw) := by
        rw [← hdu_eq uw]
        exact (((hasDerivAt_id uw.1).sub (hasDerivAt_const uw.1 lam)).mul
          (hP₀_diff.comp (differentiable_id.prodMk
            (differentiable_const uw.2))).differentiableAt.hasDerivAt).deriv
      have hdw1 : deriv (fun w ↦ (lam * uw.1 - w) * P₀ (uw.1, w)) uw.2 =
          (0 - 1) * P₀ uw + (lam * uw.1 - uw.2) * (-uw.2 * P₀ uw) := by
        rw [← hdw_eq uw]
        exact (((hasDerivAt_const uw.2 (lam * uw.1)).sub (hasDerivAt_id uw.2)).mul
          (hP₀_diff.comp ((differentiable_const uw.1).prodMk
            differentiable_id)).differentiableAt.hasDerivAt).deriv
      dsimp only; rw [hdu1, hdw1]; ring
  · intro j
    obtain ⟨hFu, hFw⟩ := integrable_quadratic_mul_driftPartials lam hP₀_diff
      hP₀_int hP₀_u hP₀_w hP₀_du hP₀_dw
    fin_cases j
    · simp [P₁]
    · refine ((hFu.sub (hFw.const_mul 2)).const_mul (κ / (4 * r))).congr
        (Filter.Eventually.of_forall fun uw ↦ ?_)
      change _ = (lam ^ 2 + uw.2 - 2 * lam * uw.1) * P₁ 1 uw
      rw [hp1_one uw]; simp only [Pi.sub_apply]; ring
  · exact Filter.Eventually.of_forall fun ε ↦
      ⟨fun _ ↦ hP₀_u, fun _ ↦ le_max_left _ _, fun _ ↦ hgP₀_int, fun _ ↦ le_max_right _ _⟩

end Papers.arxiv_2605_06424
