module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.ContinuousPoisson
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Continuous-Time Derivative Reduction and Uniform Affine Laplace Structure

This module formalizes the continuous-time Derivative Reduction Principle (`Theorem 5.3`),
boundary sign comparison with the discrete DRP (`Remark`),
raw-moment `(k - 1)`-jet invariance under Poisson resetting, and uniform affine Laplace structure
(`Definition 5.5`) with normalization coefficient matching at `λ = 0` under standard Lean axioms
(`arXiv:2609.16566`, §§5.3–5.4).

## Main declarations

* `Papers.arxiv_2609_16566.contJet`, `contLaplaceNum`, `contLaplaceDen`, `contDrpDelta` —
  base Laplace derivatives at `r` and numerator-denominator jet difference at `0`.
* `Papers.arxiv_2609_16566.contDrpDelta_one`, `contDrpDelta_of_two_le`, `contDrpDelta_eq` —
  Theorem 5.3.
* `Papers.arxiv_2609_16566.integrable_pow_poissonCompletionLaw`,
  `integral_pow_poissonCompletionLaw_eq_iteratedDeriv`,
  `deriv_contLaplace_poissonCompletionLaw_zero`,
  `integral_pow_poissonCompletionLaw_eq_of_contJet_eq` — raw moments, boundary slope sign, and
  `(k - 1)`-jet raw-moment invariance.
* `Papers.arxiv_2609_16566.HasUniformAffineLaplace`,
  `hasUniformAffineLaplace_poissonCompletionLaw`, `affineLaplace_coeff_match_at_zero` —
  Definition 5.5 and `\label{eq:ct-coeff-match}`.

## Source correspondence

* `arXiv:2609.16566`, §5.3 Theorem 5.3, Remark; §5.4 Definition 5.5,
  `\label{eq:ct-coeff-match}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Continuous-Time Derivative Reduction and Raw-Moment Jet Invariance (§5.3) -/

private lemma measure_Iio_zero_of_measure_Iic_zero {μ₀ : Measure ℝ} (hμ₀ : μ₀ (Iic 0) = 0) :
    μ₀ (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hμ₀

/-- `k`-th derivative `D_k = f̂₀^{(k)}(r)` of the base Laplace transform at `r`. -/
def contJet (μ₀ : Measure ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k (contLaplace μ₀) r

/-- Unapplied defining equation for `contJet`. -/
theorem contJet_def :
    contJet = fun (μ₀ : Measure ℝ) (r : ℝ) (k : ℕ) ↦ iteratedDeriv k (contLaplace μ₀) r := by rfl

/-- Evaluation of `contJet μ₀ r k` as `iteratedDeriv k (contLaplace μ₀) r`. -/
@[simp]
theorem contJet_apply (μ₀ : Measure ℝ) (r : ℝ) (k : ℕ) :
    contJet μ₀ r k = iteratedDeriv k (contLaplace μ₀) r := by rfl

/-- Zeroth jet entry `D₀ = f̂₀(r) = poissonSuccessProb μ₀ r`. -/
theorem contJet_zero (μ₀ : Measure ℝ) (r : ℝ) :
    contJet μ₀ r 0 = poissonSuccessProb μ₀ r := by simp

/-- Numerator `N(λ) = (λ + r) * f̂₀(λ + r)` of the completion-time Laplace transform under Poisson
resetting. -/
def contLaplaceNum (μ₀ : Measure ℝ) (r lam : ℝ) : ℝ :=
  (lam + r) * contLaplace μ₀ (lam + r)

/-- Unapplied defining equation for `contLaplaceNum`. -/
theorem contLaplaceNum_def :
    contLaplaceNum = fun (μ₀ : Measure ℝ) (r lam : ℝ) ↦
      (lam + r) * contLaplace μ₀ (lam + r) := by rfl

/-- Pointwise formula for `contLaplaceNum`. -/
@[simp]
theorem contLaplaceNum_apply (μ₀ : Measure ℝ) (r lam : ℝ) :
    contLaplaceNum μ₀ r lam = (lam + r) * contLaplace μ₀ (lam + r) := by rfl

/-- Denominator `D(λ) = λ + r * f̂₀(λ + r)` of the completion-time Laplace transform under Poisson
resetting. -/
def contLaplaceDen (μ₀ : Measure ℝ) (r lam : ℝ) : ℝ :=
  lam + r * contLaplace μ₀ (lam + r)

/-- Unapplied defining equation for `contLaplaceDen`. -/
theorem contLaplaceDen_def :
    contLaplaceDen = fun (μ₀ : Measure ℝ) (r lam : ℝ) ↦
      lam + r * contLaplace μ₀ (lam + r) := by rfl

/-- Pointwise formula for `contLaplaceDen`. -/
@[simp]
theorem contLaplaceDen_apply (μ₀ : Measure ℝ) (r lam : ℝ) :
    contLaplaceDen μ₀ r lam = lam + r * contLaplace μ₀ (lam + r) := by rfl

/-- Derivative difference `Δ_k = N^{(k)}(0) - D^{(k)}(0)` between numerator and denominator of the
Poisson completion-time Laplace transform at `λ = 0`. -/
def contDrpDelta (μ₀ : Measure ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k (contLaplaceNum μ₀ r) 0 - iteratedDeriv k (contLaplaceDen μ₀ r) 0

/-- Unapplied defining equation for `contDrpDelta`. -/
theorem contDrpDelta_def :
    contDrpDelta = fun (μ₀ : Measure ℝ) (r : ℝ) (k : ℕ) ↦
      iteratedDeriv k (contLaplaceNum μ₀ r) 0 - iteratedDeriv k (contLaplaceDen μ₀ r) 0 := by rfl

/-- Pointwise formula for `contDrpDelta`. -/
@[simp]
theorem contDrpDelta_apply (μ₀ : Measure ℝ) (r : ℝ) (k : ℕ) :
    contDrpDelta μ₀ r k =
      iteratedDeriv k (contLaplaceNum μ₀ r) 0 - iteratedDeriv k (contLaplaceDen μ₀ r) 0 := by rfl

/-- Identification of `contLaplaceNum` with `affineNum` at `u₀ = r`, `κ = 1`, `z₀ = 0`. -/
theorem contLaplaceNum_eq_affineNum (μ₀ : Measure ℝ) (r : ℝ) :
    contLaplaceNum μ₀ r = affineNum (fun lam ↦ lam + r) 0 (contLaplace μ₀) r 1 0 := by
  ext lam
  simp only [contLaplaceNum_apply, affineNum_apply, Pi.zero_apply, add_zero, sub_zero, one_mul,
    add_comm r lam]

/-- Identification of `contLaplaceDen` with `affineDen` at `u₀ = r`, `κ = 1`, `z₀ = 0`. -/
theorem contLaplaceDen_eq_affineDen (μ₀ : Measure ℝ) (r : ℝ) :
    contLaplaceDen μ₀ r = affineDen (fun _ ↦ r) id (contLaplace μ₀) r 1 0 := by
  ext lam
  simp only [contLaplaceDen_apply, affineDen_apply, id_eq, sub_zero, one_mul, add_comm r lam]
  ring

/-- Identification of `contDrpDelta` with `affineDrpDelta` at `u₀ = r`, `κ = 1`, `z₀ = 0`. -/
theorem contDrpDelta_eq_affineDrpDelta (μ₀ : Measure ℝ) (r : ℝ) (k : ℕ) :
    contDrpDelta μ₀ r k =
      affineDrpDelta (fun lam ↦ lam + r) 0 (fun _ ↦ r) id (contLaplace μ₀) r 1 0 k := by
  rw [contDrpDelta_apply, affineDrpDelta_apply, contLaplaceNum_eq_affineNum,
    contLaplaceDen_eq_affineDen]

/-- Value of `contLaplaceNum μ₀ r` at `λ = 0`. -/
theorem contLaplaceNum_zero (μ₀ : Measure ℝ) (r : ℝ) :
    contLaplaceNum μ₀ r 0 = r * poissonSuccessProb μ₀ r := by simp

/-- Value of `contLaplaceDen μ₀ r` at `λ = 0`. -/
theorem contLaplaceDen_zero (μ₀ : Measure ℝ) (r : ℝ) :
    contLaplaceDen μ₀ r 0 = r * poissonSuccessProb μ₀ r := by simp

private lemma iteratedDeriv_id_one (x : ℝ) : iteratedDeriv 1 (id : ℝ → ℝ) x = 1 := by
  rw [iteratedDeriv_one, deriv_id]

private lemma iteratedDeriv_id_eq_zero_of_two_le {i : ℕ} (hi : 2 ≤ i) (x : ℝ) :
    iteratedDeriv i (id : ℝ → ℝ) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hd2 : deriv (deriv (id : ℝ → ℝ)) = 0 := by
    rw [deriv_id']; ext w; exact deriv_const w 1
  rw [show m + 2 = m + 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_succ', hd2]; simp

private lemma iteratedDeriv_id_mul_zero {g : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hg : ContDiffAt ℝ k g 0) :
    iteratedDeriv k ((id : ℝ → ℝ) * g) 0 = (k : ℝ) * iteratedDeriv (k - 1) g 0 := by
  rw [iteratedDeriv_mul contDiffAt_id hg,
    Finset.sum_eq_single 1 (fun i hi hne ↦ ?_)
      (fun h1 ↦ absurd (Finset.mem_range.mpr (by omega)) h1)]
  · rw [Nat.choose_one_right, iteratedDeriv_id_one, mul_one]
  · rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · rw [iteratedDeriv_id_eq_zero_of_two_le (by omega), mul_zero, zero_mul]

/-- Smoothness of the shifted base Laplace transform `λ ↦ contLaplace μ₀ (λ + r)` at `λ = 0`. -/
theorem contDiffAt_contLaplace_shift {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun lam : ℝ ↦ contLaplace μ₀ (lam + r)) 0 := by
  have ha : ContDiffAt ℝ n (contLaplace μ₀) (0 + r) := by
    simpa only [zero_add] using
      (analyticAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr).contDiffAt
  exact ha.comp 0 (contDiffAt_id.add contDiffAt_const)

private lemma iteratedDeriv_contLaplace_shift_zero (μ₀ : Measure ℝ) (r : ℝ) (j : ℕ) :
    iteratedDeriv j (fun lam : ℝ ↦ contLaplace μ₀ (lam + r)) 0 = contJet μ₀ r j := by
  have hfn : (fun lam : ℝ ↦ contLaplace μ₀ (lam + r)) =
      fun lam : ℝ ↦ contLaplace μ₀ (r + 1 * (lam - 0)) := by ext lam; congr 1; ring
  rw [hfn, iteratedDeriv_comp_affineLinearShift_self, one_pow, one_mul, contJet_apply]

/-- Leibniz formula for the `k`-th derivative of `contLaplaceNum μ₀ r` at `λ = 0` (`k ≥ 1`):
`N^{(k)}(0) = r * D_k + k * D_{k - 1}`. -/
theorem iteratedDeriv_contLaplaceNum_zero {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (contLaplaceNum μ₀ r) 0 =
      r * contJet μ₀ r k + (k : ℝ) * contJet μ₀ r (k - 1) := by
  have hg := contDiffAt_contLaplace_shift hμ₀ hr k
  have hid_mul : ContDiffAt ℝ k ((id : ℝ → ℝ) * fun lam ↦ contLaplace μ₀ (lam + r)) 0 :=
    contDiffAt_id.mul hg
  have hsplit : contLaplaceNum μ₀ r =
      (fun lam ↦ r * contLaplace μ₀ (lam + r)) +
        ((id : ℝ → ℝ) * fun lam ↦ contLaplace μ₀ (lam + r)) := by
    ext lam; simp [contLaplaceNum_apply]; ring
  rw [hsplit, iteratedDeriv_add (contDiffAt_const.mul hg) hid_mul,
    iteratedDeriv_const_mul r hg, iteratedDeriv_contLaplace_shift_zero,
    iteratedDeriv_id_mul_zero hk hg, iteratedDeriv_contLaplace_shift_zero]

/-- First derivative of `contLaplaceDen μ₀ r` at `λ = 0`: `D^{(1)}(0) = 1 + r * D_1`. -/
theorem iteratedDeriv_contLaplaceDen_zero_one {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv 1 (contLaplaceDen μ₀ r) 0 = 1 + r * contJet μ₀ r 1 := by
  have hg := contDiffAt_contLaplace_shift hμ₀ hr (1 : ℕ)
  have hsplit : contLaplaceDen μ₀ r =
      (id : ℝ → ℝ) + (fun lam ↦ r * contLaplace μ₀ (lam + r)) := by
    ext lam; simp [contLaplaceDen_apply]
  rw [hsplit, iteratedDeriv_add contDiffAt_id (contDiffAt_const.mul hg), iteratedDeriv_id_one,
    iteratedDeriv_const_mul r hg, iteratedDeriv_contLaplace_shift_zero]

/-- Higher derivatives of `contLaplaceDen μ₀ r` at `λ = 0` (`k ≥ 2`): `D^{(k)}(0) = r * D_k`. -/
theorem iteratedDeriv_contLaplaceDen_zero_of_two_le {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 2 ≤ k) :
    iteratedDeriv k (contLaplaceDen μ₀ r) 0 = r * contJet μ₀ r k := by
  have hg := contDiffAt_contLaplace_shift hμ₀ hr k
  have hsplit : contLaplaceDen μ₀ r =
      (id : ℝ → ℝ) + (fun lam ↦ r * contLaplace μ₀ (lam + r)) := by
    ext lam; simp [contLaplaceDen_apply]
  rw [hsplit, iteratedDeriv_add contDiffAt_id (contDiffAt_const.mul hg),
    iteratedDeriv_id_eq_zero_of_two_le hk, zero_add, iteratedDeriv_const_mul r hg,
    iteratedDeriv_contLaplace_shift_zero]

/-- **Theorem 5.3 (`k = 1`)**: at `k = 1`,
`Δ_1 = -(1 - p)`. -/
theorem contDrpDelta_one {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    contDrpDelta μ₀ r 1 = -(1 - poissonSuccessProb μ₀ r) := by
  rw [contDrpDelta_apply, iteratedDeriv_contLaplaceNum_zero hμ₀ hr le_rfl,
    iteratedDeriv_contLaplaceDen_zero_one hμ₀ hr, Nat.sub_self, contJet_zero]
  ring

/-- **Theorem 5.3 (`k ≥ 2`)**: for `k ≥ 2`,
`Δ_k = k * D_{k - 1}`, which does not contain `D_k`. -/
theorem contDrpDelta_of_two_le {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 2 ≤ k) :
    contDrpDelta μ₀ r k = (k : ℝ) * contJet μ₀ r (k - 1) := by
  rw [contDrpDelta_apply, iteratedDeriv_contLaplaceNum_zero hμ₀ hr (by omega),
    iteratedDeriv_contLaplaceDen_zero_of_two_le hμ₀ hr hk]
  ring

/-- **Theorem 5.3**: unified formula for `Δ_k` across
all `k ≥ 1`. -/
theorem contDrpDelta_eq {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    contDrpDelta μ₀ r k =
      if k = 1 then -(1 - poissonSuccessProb μ₀ r) else (k : ℝ) * contJet μ₀ r (k - 1) := by
  split_ifs with hk1
  · subst hk1; exact contDrpDelta_one hμ₀ hr
  · exact contDrpDelta_of_two_le hμ₀ hr (by omega)

/-- Smoothness of `affineRatio a b c d h u₀ κ z₀` at `z₀` when `a, b, c, d` are `C^n` at `z₀`,
`h` is `C^n` at `u₀`, and `c z₀ * h u₀ + d z₀ ≠ 0`. -/
theorem contDiffAt_affineRatio {a b c d h : ℝ → ℝ} {u₀ κ z₀ : ℝ} {n : WithTop ℕ∞}
    (ha : ContDiffAt ℝ n a z₀) (hb : ContDiffAt ℝ n b z₀)
    (hc : ContDiffAt ℝ n c z₀) (hd : ContDiffAt ℝ n d z₀)
    (hh : ContDiffAt ℝ n h u₀) (hden : c z₀ * h u₀ + d z₀ ≠ 0) :
    ContDiffAt ℝ n (affineRatio a b c d h u₀ κ z₀) z₀ := by
  have hfn : affineRatio a b c d h u₀ κ z₀ =
      fun z ↦ (a z * h (u₀ + κ * (z - z₀)) + b z) / (c z * h (u₀ + κ * (z - z₀)) + d z) :=
    funext (affineRatio_apply a b c d h u₀ κ z₀)
  rw [hfn]
  have h0 : u₀ + κ * (z₀ - z₀) = u₀ := by ring
  have hh' := hh; rw [← h0] at hh'
  have hg : ContDiffAt ℝ n (fun z ↦ h (u₀ + κ * (z - z₀))) z₀ :=
    hh'.comp z₀ (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)))
  exact ((ha.mul hg).add hb).div ((hc.mul hg).add hd) (by simpa only [h0] using hden)

/-- Boundary moment extraction at `0` from local right-sided `[0, δ]` agreement of `contLaplace ν`
with a smooth function `R`. -/
theorem moments_of_contLaplace_eq_Icc {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Iio 0) = 0) {R : ℝ → ℝ} (hR : ContDiffAt ℝ (⊤ : ℕ∞) R 0)
    {δ : ℝ} (hδ : 0 < δ) (hlap : ∀ lam ∈ Icc 0 δ, contLaplace ν lam = R lam) (k : ℕ) :
    ∫⁻ t, ENNReal.ofReal (t ^ k) ∂ν = ENNReal.ofReal ((-1 : ℝ) ^ k * iteratedDeriv k R 0) ∧
      Integrable (fun t ↦ t ^ k) ν ∧
      ∫ t, t ^ k ∂ν = (-1 : ℝ) ^ k * iteratedDeriv k R 0 := by
  let R_ext : ℝ → ℝ := fun lam ↦ if lam ≤ δ / 2 then R lam else contLaplace ν lam
  have heq : R_ext =ᶠ[𝓝 0] R := by
    filter_upwards [Iio_mem_nhds (by linarith : (0 : ℝ) < δ / 2)] with lam hlam
    exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp hlam).le h
  have hR_ext : ContDiffAt ℝ (⊤ : ℕ∞) R_ext 0 := hR.congr_of_eventuallyEq heq
  have hlap_ext : ∀ lam ≥ 0, contLaplace ν lam = R_ext lam := fun lam hlam ↦ by
    dsimp only [R_ext]; split_ifs with hle
    · exact hlap lam ⟨hlam, by linarith⟩
    · rfl
  simpa only [heq.iteratedDeriv_eq k] using
    moments_of_contLaplace_eq_contDiffAt hν hR_ext hlap_ext k

/-- Smoothness of the Poisson completion-time affine ratio at `λ = 0`. -/
theorem contDiffAt_poissonAffineRatio {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (affineRatio (fun lam ↦ lam + r) 0 (fun _ ↦ r) id (contLaplace μ₀) r 1 0) 0 := by
  have hp := (poissonSuccessProb_mem_Ioo hμ₀ hr).1
  refine contDiffAt_affineRatio (contDiffAt_id.add contDiffAt_const) contDiffAt_const
    contDiffAt_const contDiffAt_id
    (analyticAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₀) hr).contDiffAt ?_
  simp only [id_eq, add_zero, ← poissonSuccessProb_apply]
  exact mul_ne_zero hr.ne' hp.ne'

/-- Unconditional integrability of all polynomial raw moments `t ^ k` under
`poissonCompletionLaw μ₀ r`. -/
theorem integrable_pow_poissonCompletionLaw {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Integrable (fun t ↦ t ^ k) (poissonCompletionLaw μ₀ r) := by
  let _ := isProbabilityMeasure_poissonCompletionLaw hμ₀ hr
  exact (moments_of_contLaplace_eq_contDiffAt
    (measure_Iio_zero_of_measure_Iic_zero (poissonCompletionLaw_Iic_zero hμ₀ hr))
    (contDiffAt_poissonAffineRatio hμ₀ hr)
    (contLaplace_poissonCompletionLaw_eq_affineRatio hμ₀ hr).1 k).2.1

/-- Raw moment identity `E[T^k] = (-1)^k f̂_T^{(k)}(0)` under `poissonCompletionLaw μ₀ r`. -/
theorem integral_pow_poissonCompletionLaw_eq_iteratedDeriv {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∫ t, t ^ k ∂(poissonCompletionLaw μ₀ r) =
      (-1 : ℝ) ^ k * iteratedDeriv k (contLaplace (poissonCompletionLaw μ₀ r)) 0 := by
  let _ := isProbabilityMeasure_poissonCompletionLaw hμ₀ hr
  have hm := (moments_of_contLaplace_eq_contDiffAt
    (measure_Iio_zero_of_measure_Iic_zero (poissonCompletionLaw_Iic_zero hμ₀ hr))
    (contDiffAt_poissonAffineRatio hμ₀ hr)
    (contLaplace_poissonCompletionLaw_eq_affineRatio hμ₀ hr).1 k).2.2
  obtain ⟨δ, hδ, _, _, hlap⟩ := exists_pos_exp_moment_poissonCompletionLaw hμ₀ hr
  have heq : contLaplace (poissonCompletionLaw μ₀ r) =ᶠ[𝓝 0]
      affineRatio (fun lam ↦ lam + r) 0 (fun _ ↦ r) id (contLaplace μ₀) r 1 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds (neg_lt_zero.mpr hδ.1)] with lam hlam
    rw [hlap lam hlam, affineRatio_apply]
    simp only [sub_zero, one_mul, Pi.zero_apply, add_zero, id_eq]
    rw [add_comm r lam]; ring
  rw [hm, heq.iteratedDeriv_eq k]

/-- Remark: `f̂_T'(0) = -E[T] < 0`, explaining the opposite sign of
the continuous DRP relative to the discrete PGF formula `G_T'(1) = E[T] > 0`. -/
theorem deriv_contLaplace_poissonCompletionLaw_zero {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) :
    deriv (contLaplace (poissonCompletionLaw μ₀ r)) 0 =
        -∫ t, t ∂(poissonCompletionLaw μ₀ r) ∧
      deriv (contLaplace (poissonCompletionLaw μ₀ r)) 0 < 0 := by
  have hp := poissonSuccessProb_mem_Ioo hμ₀ hr
  have h1 := integral_pow_poissonCompletionLaw_eq_iteratedDeriv hμ₀ hr 1
  simp only [pow_one, iteratedDeriv_one] at h1
  have hd : deriv (contLaplace (poissonCompletionLaw μ₀ r)) 0 =
      -∫ t, t ∂(poissonCompletionLaw μ₀ r) := by linarith
  refine ⟨hd, ?_⟩
  rw [hd, integral_id_poissonCompletionLaw hμ₀ hr, Left.neg_neg_iff]
  exact div_pos (by linarith [hp.2]) (mul_pos hr hp.1)

/-- **`(k - 1)`-Jet Raw-Moment Invariance under Poisson Resetting**: for
every `k ≥ 1`, `E[T^k]` under `poissonCompletionLaw μ₀ r` depends on `μ₀` solely through the
`(k - 1)`-jet `{f̂₀^{(j)}(r)}_{j = 0}^{k - 1}`. -/
theorem integral_pow_poissonCompletionLaw_eq_of_contJet_eq {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : μ₁ (Iic 0) = 0) (hμ₂ : μ₂ (Iic 0) = 0) {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k)
    (hjet : ∀ j < k, contJet μ₁ r j = contJet μ₂ r j) :
    ∫ t, t ^ k ∂(poissonCompletionLaw μ₁ r) = ∫ t, t ^ k ∂(poissonCompletionLaw μ₂ r) := by
  let _ := isProbabilityMeasure_poissonCompletionLaw hμ₁ hr
  let _ := isProbabilityMeasure_poissonCompletionLaw hμ₂ hr
  have hp₁ := (poissonSuccessProb_mem_Ioo hμ₁ hr).1
  have hm₁ := (moments_of_contLaplace_eq_contDiffAt
    (measure_Iio_zero_of_measure_Iic_zero (poissonCompletionLaw_Iic_zero hμ₁ hr))
    (contDiffAt_poissonAffineRatio hμ₁ hr)
    (contLaplace_poissonCompletionLaw_eq_affineRatio hμ₁ hr).1 k).2.2
  have hm₂ := (moments_of_contLaplace_eq_contDiffAt
    (measure_Iio_zero_of_measure_Iic_zero (poissonCompletionLaw_Iic_zero hμ₂ hr))
    (contDiffAt_poissonAffineRatio hμ₂ hr)
    (contLaplace_poissonCompletionLaw_eq_affineRatio hμ₂ hr).1 k).2.2
  rw [hm₁, hm₂]
  congr 1
  refine iteratedDeriv_affineRatio_eq_of_jet_eq hk
    (contDiffAt_id.add contDiffAt_const) contDiffAt_const contDiffAt_const contDiffAt_id
    (analyticAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₁) hr).contDiffAt
    (analyticAt_contLaplace (measure_Iio_zero_of_measure_Iic_zero hμ₂) hr).contDiffAt
    (by ring) rfl ?_ (fun j hj ↦ by simpa only [contJet_apply] using hjet j hj)
  simp only [affineDen_apply, sub_self, mul_zero, add_zero, id_eq, ← poissonSuccessProb_apply]
  exact mul_ne_zero hr.ne' hp₁.ne'

/-! ### 2. Uniform Affine Laplace Structure and Normalization Matching (§5.4) -/

/-- **Definition 5.5**: a continuous-time completion-law operator
`M : Measure ℝ → Measure ℝ` has *uniform affine Laplace structure* if there exist functions
`a, b, c, d` analytic at `0` (with `a` and `c` not identically zero near `0`) and a rate `r₀ > 0`
such that for every positive base probability law `μ₀`, `c 0 * f̂₀(r₀) + d 0 ≠ 0` and
`contLaplace (M μ₀)` agrees on `[0, δ]` (`δ > 0`) with
`(a λ * f̂₀(λ + r₀) + b λ) / (c λ * f̂₀(λ + r₀) + d λ)`. -/
def HasUniformAffineLaplace (M : Measure ℝ → Measure ℝ) : Prop :=
  ∃ (a b c d : ℝ → ℝ) (r₀ : ℝ),
    0 < r₀ ∧
    AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧ AnalyticAt ℝ c 0 ∧ AnalyticAt ℝ d 0 ∧
    ¬ (a =ᶠ[𝓝 0] 0) ∧ ¬ (c =ᶠ[𝓝 0] 0) ∧
    ∀ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ → μ₀ (Iic 0) = 0 →
      c 0 * contLaplace μ₀ r₀ + d 0 ≠ 0 ∧
      ∃ δ > 0, ∀ lam ∈ Icc 0 δ,
        contLaplace (M μ₀) lam = affineRatio a b c d (contLaplace μ₀) r₀ 1 0 lam

/-- Unapplied defining equation for `HasUniformAffineLaplace`. -/
theorem hasUniformAffineLaplace_def :
    HasUniformAffineLaplace = fun M : Measure ℝ → Measure ℝ ↦
      ∃ (a b c d : ℝ → ℝ) (r₀ : ℝ),
        0 < r₀ ∧
        AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧ AnalyticAt ℝ c 0 ∧ AnalyticAt ℝ d 0 ∧
        ¬ (a =ᶠ[𝓝 0] 0) ∧ ¬ (c =ᶠ[𝓝 0] 0) ∧
        ∀ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ → μ₀ (Iic 0) = 0 →
          c 0 * contLaplace μ₀ r₀ + d 0 ≠ 0 ∧
          ∃ δ > 0, ∀ lam ∈ Icc 0 δ,
            contLaplace (M μ₀) lam = affineRatio a b c d (contLaplace μ₀) r₀ 1 0 lam := by rfl

/-- Characterization equivalence for `HasUniformAffineLaplace`. -/
@[simp]
theorem hasUniformAffineLaplace_iff (M : Measure ℝ → Measure ℝ) :
    HasUniformAffineLaplace M ↔
      ∃ (a b c d : ℝ → ℝ) (r₀ : ℝ),
        0 < r₀ ∧
        AnalyticAt ℝ a 0 ∧ AnalyticAt ℝ b 0 ∧ AnalyticAt ℝ c 0 ∧ AnalyticAt ℝ d 0 ∧
        ¬ (a =ᶠ[𝓝 0] 0) ∧ ¬ (c =ᶠ[𝓝 0] 0) ∧
        ∀ μ₀ : Measure ℝ, IsProbabilityMeasure μ₀ → μ₀ (Iic 0) = 0 →
          c 0 * contLaplace μ₀ r₀ + d 0 ≠ 0 ∧
          ∃ δ > 0, ∀ lam ∈ Icc 0 δ,
            contLaplace (M μ₀) lam = affineRatio a b c d (contLaplace μ₀) r₀ 1 0 lam := by rfl

/-- `poissonCompletionLaw · r` satisfies `HasUniformAffineLaplace` for every `r > 0`. -/
theorem hasUniformAffineLaplace_poissonCompletionLaw {r : ℝ} (hr : 0 < r) :
    HasUniformAffineLaplace (fun μ₀ ↦ poissonCompletionLaw μ₀ r) := by
  refine ⟨fun lam ↦ lam + r, 0, fun _ ↦ r, id, r, hr,
    analyticAt_id.add analyticAt_const, analyticAt_const, analyticAt_const, analyticAt_id,
    fun ha ↦ ?_, fun hc ↦ ?_, fun μ₀ _ hμ₀ ↦ ?_⟩
  · have h0 : (0 : ℝ) + r = 0 := ha.eq_of_nhds
    linarith
  · have h0 : r = 0 := hc.eq_of_nhds
    linarith
  · have hp := (poissonSuccessProb_mem_Ioo hμ₀ hr).1
    refine ⟨?_, 1, zero_lt_one, fun lam hlam ↦
      (contLaplace_poissonCompletionLaw_eq_affineRatio hμ₀ hr).1 lam hlam.1⟩
    simp only [id_eq, add_zero, ← poissonSuccessProb_apply]
    exact mul_ne_zero hr.ne' hp.ne'

/-- Normalization coefficient matching at `λ = 0` (`\label{eq:ct-coeff-match}`, used in Theorem
5.7): if an affine Laplace representation evaluates to `1` at `λ = 0` for all Dirac base laws `δ_x`
(`x > 0`), then `b 0 = d 0` and `a 0 = c 0`. -/
theorem affineLaplace_coeff_match_at_zero {a b c d : ℝ → ℝ} {r₀ κ : ℝ} (hr₀ : 0 < r₀)
    (hnondeg : ∀ x > 0, c 0 * contLaplace (Measure.dirac x) r₀ + d 0 ≠ 0)
    (hnorm : ∀ x > 0, affineRatio a b c d (contLaplace (Measure.dirac x)) r₀ κ 0 0 = 1) :
    b 0 = d 0 ∧ a 0 = c 0 := by
  have hlin : ∀ x > 0, (a 0 - c 0) * Real.exp (-r₀ * x) + (b 0 - d 0) = 0 := fun x hx ↦ by
    have h1 := hnorm x hx
    have hden := hnondeg x hx
    simp only [affineRatio_apply, sub_self, mul_zero, add_zero] at h1
    rw [div_eq_one_iff_eq hden, contLaplace_dirac] at h1
    linarith
  have h1 := hlin 1 zero_lt_one
  have h2 := hlin 2 zero_lt_two
  have hne : Real.exp (-r₀ * 1) - Real.exp (-r₀ * 2) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by linarith)).ne'
  have hdiff : (a 0 - c 0) * (Real.exp (-r₀ * 1) - Real.exp (-r₀ * 2)) = 0 := by linarith
  have hac : a 0 = c 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hne)
  rw [hac, sub_self, zero_mul, zero_add] at h1
  exact ⟨sub_eq_zero.mp h1, hac⟩

end Papers.arxiv_2609_16566
