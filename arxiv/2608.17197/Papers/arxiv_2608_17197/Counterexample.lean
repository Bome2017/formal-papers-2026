module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Reno S. Cantuba, "Sufficient
   Conditions for Strong Natural Boundaries involving Lacunary Sequences", arXiv:2608.17197,
   https://arxiv.org/abs/2608.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17197.Defs
public import Papers.arxiv_2608_17197.CircleMeasure

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Counterexamples and Refutations for Sections 3 and 4

Provides a standing-hypothesis non-vacuity witness together with explicit counterexamples and
formal refutations for the literal statements in Sections 3 and 4 of `arXiv:2608.17197`:

* `standingHypotheses_nonempty`: non-vacuity of the standing hypotheses (`StrictMono n`,
  `∀ k, 0 < n k`, `HasUnitDiscConvergence a n`, and `∀ k, a k ≠ 0`).
* `coeffCor_literal_counterexample` and `coeffCor_literal_refuted`: counterexample to the literal
  inequality in Section 3 where the factor `r ^ (-n k)` is omitted from the right-hand side.
* `turanLem_refuted`: formal refutation of the literal Nazarov–Turán inequality with exponent
  `K - 1`, failing already at `K = 1`.
* `nTuranLem_refuted`: formal refutation of the literal localized arc inequality uniform in
  `r ∈ (0, 1)`, witnessed by $f(z) = z / (1 + i z)^2$.

## Source correspondence

* `main.tex` (`arXiv:2608.17197`):
  * Section 2 & Section 6: standing hypotheses and
    $a_k = k = n_k$ example (`standingHypotheses_nonempty`).
  * Section 3: `coeffCor_literal_counterexample`,
    `coeffCor_literal_refuted`.
  * Section 4: `turanLem_refuted`.
  * Section 4: `nTuranLem_refuted`.

## Formalization Notes

See `README.md#formalization-notes` for full details on these counterexamples and refutations.
-/

public section

namespace Papers.arxiv_2608_17197

open MeasureTheory Filter Set
open scoped Topology Real

noncomputable section

/-! ### Elementary power series and continuity helpers -/

private theorem hasSum_succ_mul_pow {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * w ^ k) (1 / (1 - w) ^ 2) := by
  have hw0 : HasSum (fun m : ℕ ↦ (m : ℂ) * w ^ m) (w / (1 - w) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hw
  have hshift :
      HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * w ^ (k + 1)) (w / (1 - w) ^ 2) := by
    have hs := (hasSum_nat_add_iff' 1).mpr hw0
    simpa using hs
  rcases eq_or_ne w 0 with rfl | hw_ne
  · simp only [sub_zero, one_pow, div_one]
    have h0 : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * (0 : ℂ) ^ k) =
        fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0 := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp
    rw [h0]
    exact hasSum_ite_eq 0 (1 : ℂ)
  · have hdiv := hshift.div_const w
    have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * w ^ (k + 1) / w) =
        fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * w ^ k := by
      ext k
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hw_ne]
    have hval : (w / (1 - w) ^ 2) / w = 1 / (1 - w) ^ 2 := by
      field_simp [hw_ne]
    rw [heq, hval] at hdiv
    exact hdiv

private theorem summable_succ_mul_pow {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * w ^ k :=
  (hasSum_succ_mul_pow hw).summable

private theorem continuous_norm_seriesEval_circle {a : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Continuous fun θ : ℝ ↦ ‖seriesEval a n ((r : ℂ) * (Circle.exp θ : ℂ))‖ := by
  refine ((continuousOn_seriesEval hn hconv).comp_continuous ?_ ?_).norm
  · exact continuous_const.mul (continuous_subtype_val.comp Circle.exp.continuous)
  · intro θ
    simp only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
    exact hr1

/-! ### Standing-hypothesis non-vacuity -/

/-- The standing hypotheses (`StrictMono n`, positive exponents `0 < n k`, unit-disc
convergence, and nonvanishing coefficients `a k ≠ 0`) are jointly satisfied by a concrete
non-degenerate series. -/
theorem standingHypotheses_nonempty :
    ∃ (a : ℕ → ℂ) (n : ℕ → ℕ),
      StrictMono n ∧ (∀ k, 0 < n k) ∧ HasUnitDiscConvergence a n ∧ (∀ k, a k ≠ 0) := by
  let a : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ)
  let n : ℕ → ℕ := fun k ↦ k + 1
  refine ⟨a, n, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ h ↦ Nat.add_lt_add_right h 1
  · exact fun k ↦ Nat.succ_pos k
  · rw [hasUnitDiscConvergence_iff]
    intro z hz
    have hsum : Summable fun k : ℕ ↦ z * (((k + 1 : ℕ) : ℂ) * z ^ k) :=
      (summable_succ_mul_pow hz).mul_left z
    refine hsum.congr fun k ↦ ?_
    simp only [a, n, pow_succ']
    ring
  · intro k
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)

/-! ### Case 1 counterexample to literal `CoeffCor` -/

private theorem hasSum_single_coeff_zero (z : ℂ) :
    HasSum (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else 0) * z ^ (k + 1)) z := by
  have heq : (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else 0) * z ^ (k + 1)) =
      fun k : ℕ ↦ if k = 0 then z else 0 := by
    ext k
    cases k with
    | zero => simp
    | succ k => simp
  rw [heq]
  exact hasSum_ite_eq 0 z

private theorem seriesEval_single_coeff_zero (z : ℂ) :
    seriesEval (fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0) (fun k ↦ k + 1) z = z := by
  rw [seriesEval_def]
  exact (hasSum_single_coeff_zero z).tsum_eq

private theorem norm_iotaMeasure_single_coeff_zero
    (hn : StrictMono (fun k : ℕ ↦ k + 1))
    (hconv : HasUnitDiscConvergence (fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0)
      (fun k : ℕ ↦ k + 1))
    (hr0 : (0 : ℝ) < 1 / 2) (hr1 : (1 / 2 : ℝ) < 1) (x : Circle) :
    ‖iotaMeasure hn hconv hr0 hr1 (-(Real.pi / 2)) (Real.pi / 2) x‖ = 1 / 4 := by
  rw [norm_iotaMeasure_eq]
  have hd : ∀ w : Circle,
      ‖iotaDensity (fun k : ℕ ↦ if k = 0 then (1 : ℂ) else 0) (fun k : ℕ ↦ k + 1)
          (1 / 2) (-(Real.pi / 2)) (Real.pi / 2) x w‖ =
        (Circle.exp '' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)).indicator
          (fun _ : Circle ↦ (1 / 2 : ℝ)) w := by
    intro w
    rw [iotaDensity_def, norm_indicator_eq_indicator_norm]
    congr 1 with u
    rw [seriesEval_single_coeff_zero, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe,
      mul_one, mul_one]
    norm_num
  simp_rw [hd]
  rw [integral_indicator (measurableSet_exp_image_Ioo (-(Real.pi / 2)) (Real.pi / 2)),
    setIntegral_haarProb_circle_exp_image (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (fun _ : Circle ↦ (1 / 2 : ℝ))]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Counterexample showing that the literal coefficient inequality without the factor `r ^ (-n k)`
fails even for `f(z) = z` (`a 0 = 1`, `a k = 0` for `k ≥ 1`), `r = 1 / 2`, and
`(a₀, b₀) = (-π / 2, π / 2)`. -/
theorem coeffCor_literal_counterexample :
    ∃ (a : ℕ → ℂ) (n : ℕ → ℕ) (r a₀ b₀ : ℝ)
      (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
      (hr0 : 0 < r) (hr1 : r < 1),
      (∀ k, 0 < n k) ∧
      IsWeakRegularPoint a n 1 ∧
      a₀ < b₀ ∧
      Set.Ioo a₀ b₀ ⊆ Set.Ioo (-Real.pi) Real.pi ∧
      ((2 * Real.pi) / (b₀ - a₀)) *
        sSup { M : ℝ | ∃ x : Circle,
          M = ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖ } < ‖a 0‖ := by
  let a : ℕ → ℂ := fun k ↦ if k = 0 then (1 : ℂ) else 0
  let n : ℕ → ℕ := fun k ↦ k + 1
  let r : ℝ := 1 / 2
  let a₀ : ℝ := -(Real.pi / 2)
  let b₀ : ℝ := Real.pi / 2
  have hn : StrictMono n := fun _ _ h ↦ Nat.add_lt_add_right h 1
  have hconv : HasUnitDiscConvergence a n :=
    hasUnitDiscConvergence_iff.mpr fun z _ ↦ (hasSum_single_coeff_zero z).summable
  have hr0 : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  refine ⟨a, n, r, a₀, b₀, hn, hconv, hr0, hr1, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun k ↦ Nat.succ_pos k
  · rw [isWeakRegularPoint_iff]
    refine ⟨1, one_pos, 1, fun ρ hρ0 hρ1 ↦ ?_⟩
    have hint :
        (∫ w in circleArc (1 : Circle) 1, ‖seriesEval a n ((ρ : ℂ) * (w : ℂ))‖
            ∂(TauCeti.haarProb Circle)) =
          ∫ _w in circleArc (1 : Circle) 1, ρ ∂(TauCeti.haarProb Circle) := by
      refine setIntegral_congr_fun (isOpen_circleArc 1 1).measurableSet fun w _ ↦ ?_
      rw [seriesEval_single_coeff_zero, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ0.le, Circle.norm_coe, mul_one]
    rw [hint, setIntegral_const, smul_eq_mul]
    have hmeas_le : (TauCeti.haarProb Circle).real (circleArc (1 : Circle) 1) ≤ 1 :=
      measureReal_le_one
    nlinarith only [hmeas_le, hρ0, hρ1]
  · dsimp only [a₀, b₀]
    linarith [Real.pi_pos]
  · intro θ hθ
    dsimp only [a₀, b₀] at hθ
    exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  · have hset :
        { M : ℝ | ∃ x : Circle, M = ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖ } = {1 / 4} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl⟩
        exact norm_iotaMeasure_single_coeff_zero hn hconv hr0 hr1 x
      · rintro rfl
        exact ⟨1, (norm_iotaMeasure_single_coeff_zero hn hconv hr0 hr1 1).symm⟩
    rw [hset, csSup_singleton]
    have hnorm0 : ‖a 0‖ = 1 := by simp [a]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [hnorm0]
    have hlhs : ((2 * Real.pi) / (b₀ - a₀)) * (1 / 4 : ℝ) = 1 / 2 := by
      dsimp only [a₀, b₀]
      field_simp [hpi]
      ring
    linarith only [hlhs]

/-- Negation of the literal `∀`-quantified form of the coefficient bound without `r ^ (-n k)`. -/
theorem coeffCor_literal_refuted :
    ¬ (∀ (a : ℕ → ℂ) (n : ℕ → ℕ) (r a₀ b₀ : ℝ)
      (hn : StrictMono n) (hconv : HasUnitDiscConvergence a n)
      (hr0 : 0 < r) (hr1 : r < 1),
      (∀ k, 0 < n k) →
      IsWeakRegularPoint a n 1 →
      a₀ < b₀ →
      Set.Ioo a₀ b₀ ⊆ Set.Ioo (-Real.pi) Real.pi →
      ∀ k : ℕ, ‖a k‖ ≤
        ((2 * Real.pi) / (b₀ - a₀)) *
          sSup { M : ℝ | ∃ x : Circle,
            M = ‖iotaMeasure hn hconv hr0 hr1 a₀ b₀ x‖ }) := by
  intro h
  obtain ⟨a, n, r, a₀, b₀, hn, hconv, hr0, hr1, hpos, hweak, hab, hsub, hlt⟩ :=
    coeffCor_literal_counterexample
  have hle := h a n r a₀ b₀ hn hconv hr0 hr1 hpos hweak hab hsub 0
  linarith only [hle, hlt]

/-! ### Case 2 refutation of literal `TuranLem` -/

/-- Formal refutation of the literal Nazarov–Turán integral inequality with exponent `K - 1`.
Under all standing hypotheses (`StrictMono n`, `∀ k, 0 < n k`, `HasUnitDiscConvergence a n`,
and `∀ k, a k ≠ 0`) and `0 < δ < π`, the inequality fails at `K = 1` for
`a k = (1 / 2 : ℂ) ^ k`, `n k = k + 1`, `δ = π / 2`, `r = 1 / 2`. -/
theorem turanLem_refuted :
    ¬ (∀ (a : ℕ → ℂ) (n : ℕ → ℕ),
      StrictMono n → (∀ k, 0 < n k) → HasUnitDiscConvergence a n → (∀ k, a k ≠ 0) →
      ∀ δ : ℝ, 0 < δ → δ < Real.pi →
        ∃ A : ℝ, 0 < A ∧ ∀ K : ℕ, 0 < K → ∀ r : ℝ, 0 < r → r < 1 →
          (2 * Real.pi)⁻¹ *
            ∫ θ in (-Real.pi)..Real.pi,
              ‖partialSum a n K ((r : ℂ) * (Circle.exp θ : ℂ))‖ ≤
          (A * Real.pi / δ) ^ (K - 1) *
            ((2 * Real.pi)⁻¹ *
              ∫ θ in (-δ)..δ,
                ‖partialSum a n K ((r : ℂ) * (Circle.exp θ : ℂ))‖)) := by
  intro h
  let a : ℕ → ℂ := fun k ↦ (1 / 2 : ℂ) ^ k
  let n : ℕ → ℕ := fun k ↦ k + 1
  have hn : StrictMono n := fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1
  have hpos : ∀ k, 0 < n k := fun k ↦ Nat.succ_pos k
  have hne : ∀ k, a k ≠ 0 := fun k ↦ pow_ne_zero k (by norm_num)
  have hconv : HasUnitDiscConvergence a n := by
    rw [hasUnitDiscConvergence_iff]
    intro z hz
    have hnorm : ‖(1 / 2 : ℂ) * z‖ < 1 := by
      rw [norm_mul]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf]
      linarith [norm_nonneg z]
    have hsum : Summable fun k : ℕ ↦ z * ((1 / 2 : ℂ) * z) ^ k :=
      (summable_geometric_of_norm_lt_one hnorm).mul_left z
    refine hsum.congr fun k ↦ ?_
    simp only [a, n, mul_pow, pow_succ']
    ring
  obtain ⟨A, _, hA⟩ :=
    h a n hn hpos hconv hne (Real.pi / 2) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hineq := hA 1 one_pos (1 / 2) (by norm_num) (by norm_num)
  have hps : ∀ θ : ℝ,
      ‖partialSum a n 1 (((1 / 2 : ℝ) : ℂ) * (Circle.exp θ : ℂ))‖ = (1 / 2 : ℝ) := by
    intro θ
    rw [partialSum_apply, Finset.range_one, Finset.sum_singleton]
    dsimp only [a, n]
    simp only [pow_zero, one_mul, zero_add, pow_one, norm_mul, Complex.norm_real, Circle.norm_coe,
      mul_one]
    norm_num
  simp_rw [hps, intervalIntegral.integral_const, smul_eq_mul] at hineq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlhs : (2 * Real.pi)⁻¹ * ((Real.pi - -Real.pi) * (1 / 2 : ℝ)) = 1 / 2 := by
    field_simp [hpi]
    ring
  have hrhs :
      (A * Real.pi / (Real.pi / 2)) ^ (1 - 1 : ℕ) *
        ((2 * Real.pi)⁻¹ * ((Real.pi / 2 - -(Real.pi / 2)) * (1 / 2 : ℝ))) = 1 / 4 := by
    rw [Nat.sub_self, pow_zero, one_mul]
    field_simp [hpi]
    ring
  rw [hlhs, hrhs] at hineq
  linarith only [hineq]

/-! ### Case 2 refutation of literal `NTuranLem` -/

private def nTuranCoeff (k : ℕ) : ℂ :=
  ((k + 1 : ℕ) : ℂ) * (-Complex.I) ^ k

private theorem hasSum_nTuran_series {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ nTuranCoeff k * z ^ (k + 1)) (z / (1 + Complex.I * z) ^ 2) := by
  have hw : ‖-Complex.I * z‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact hz
  have hsum := hasSum_succ_mul_pow hw
  have hmul := hsum.mul_left z
  have heq : (fun k : ℕ ↦ z * (((k + 1 : ℕ) : ℂ) * (-Complex.I * z) ^ k)) =
      fun k : ℕ ↦ nTuranCoeff k * z ^ (k + 1) := by
    ext k
    simp only [nTuranCoeff, mul_pow, pow_succ']
    ring
  have hval : z * (1 / (1 - -Complex.I * z) ^ 2) = z / (1 + Complex.I * z) ^ 2 := by
    ring
  rw [heq, hval] at hmul
  exact hmul

private theorem seriesEval_nTuran_eq {z : ℂ} (hz : ‖z‖ < 1) :
    seriesEval nTuranCoeff (fun k ↦ k + 1) z = z / (1 + Complex.I * z) ^ 2 := by
  rw [seriesEval_def]
  exact (hasSum_nTuran_series hz).tsum_eq

private theorem norm_sq_one_add_I_mul_circleExp (r θ φ : ℝ) (hθ : θ = φ + Real.pi / 2) :
    ‖1 + Complex.I * ((r : ℂ) * (Circle.exp θ : ℂ))‖ ^ 2 =
      (1 - r) ^ 2 + 2 * r * (1 - Real.cos φ) := by
  rw [Complex.sq_norm, Complex.normSq_apply, hθ, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi_div_two,
    Real.sin_add_pi_div_two]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ

private theorem nTuran_smallArc_pointwise_le {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ1 : -(Real.pi / 4) ≤ θ) (hθ2 : θ ≤ Real.pi / 4) :
    r / ‖1 + Complex.I * ((r : ℂ) * (Circle.exp θ : ℂ))‖ ^ 2 ≤ 16 := by
  have hsqrt_lt : √2 / 2 < (3 / 4 : ℝ) := by
    have hsq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ √2 := Real.sqrt_nonneg 2
    nlinarith only [hsq, hnn]
  have hθ_icc : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ1, Real.pi_pos], by linarith [hθ2, Real.pi_pos]⟩
  have hpi4_icc : Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_le : Real.sin θ ≤ 3 / 4 := by
    have hmono := Real.strictMonoOn_sin.monotoneOn hθ_icc hpi4_icc hθ2
    rw [Real.sin_pi_div_four] at hmono
    linarith only [hmono, hsqrt_lt]
  have hre : (1 / 4 : ℝ) ≤ (1 + Complex.I * ((r : ℂ) * (Circle.exp θ : ℂ))).re := by
    rw [Circle.coe_exp, Complex.exp_mul_I]
    have hre_eq :
        (1 + Complex.I * ((r : ℂ) * (Complex.cos (θ : ℂ) +
            Complex.sin (θ : ℂ) * Complex.I))).re =
          1 - r * Real.sin θ := by
      simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im]
      ring
    rw [hre_eq]
    rcases le_or_gt 0 (Real.sin θ) with hsin_nn | hsin_neg
    · nlinarith only [hr0, hr1, hsin_nn, hsin_le]
    · have hprod : r * Real.sin θ < 0 := mul_neg_of_pos_of_neg hr0 hsin_neg
      linarith only [hprod]
  have hnorm_ge : (1 / 4 : ℝ) ≤ ‖1 + Complex.I * ((r : ℂ) * (Circle.exp θ : ℂ))‖ :=
    hre.trans (Complex.re_le_norm _)
  have hsq_ge : (1 / 16 : ℝ) ≤ ‖1 + Complex.I * ((r : ℂ) * (Circle.exp θ : ℂ))‖ ^ 2 := by
    nlinarith only [hnorm_ge]
  rw [div_le_iff₀ (by linarith only [hsq_ge])]
  linarith only [hr1, hsq_ge]

private theorem nTuran_largeArc_pointwise_ge {r θ : ℝ} (hrhalf : 1 / 2 ≤ r) (hr1 : r < 1)
    (hθ1 : Real.pi / 2 - (1 - r) ≤ θ) (hθ2 : θ ≤ Real.pi / 2 + (1 - r)) :
    1 / (4 * (1 - r) ^ 2) ≤ r / ‖1 + Complex.I * ((r : ℂ) * (Circle.exp θ : ℂ))‖ ^ 2 := by
  have hr0 : 0 < r := by linarith only [hrhalf]
  set h : ℝ := 1 - r
  have hh_def : h = 1 - r := rfl
  have hh0 : 0 < h := by linarith only [hr1, hh_def]
  set φ : ℝ := θ - Real.pi / 2
  have hφ_def : φ = θ - Real.pi / 2 := rfl
  have hφ_abs : |φ| ≤ h :=
    abs_le.mpr ⟨by linarith only [hθ1, hφ_def, hh_def], by linarith only [hθ2, hφ_def, hh_def]⟩
  have hθ_eq : θ = φ + Real.pi / 2 := by dsimp only [φ]; ring
  have hnorm_sq := norm_sq_one_add_I_mul_circleExp r θ φ hθ_eq
  have hcos_id : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h2
    linarith only [h2, Real.sin_sq_add_cos_sq (φ / 2)]
  have hsin_half : |Real.sin (φ / 2)| ≤ h / 2 := by
    refine (Real.abs_sin_le_abs).trans ?_
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hφ_abs (by norm_num)
  have hsin_sq : Real.sin (φ / 2) ^ 2 ≤ (h / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (φ / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_half 2
  have hcos_le : 1 - Real.cos φ ≤ h ^ 2 / 2 := by
    rw [hcos_id]
    linarith only [hsin_sq]
  have hcos_nn : 0 ≤ 1 - Real.cos φ := by linarith only [Real.cos_le_one φ]
  have hden_le : ‖1 + Complex.I * ((r : ℂ) * (Circle.exp θ : ℂ))‖ ^ 2 ≤ 2 * h ^ 2 := by
    rw [hnorm_sq, ← hh_def]
    nlinarith only [hr0, hr1, hcos_le, hcos_nn]
  have hden_pos : 0 < ‖1 + Complex.I * ((r : ℂ) * (Circle.exp θ : ℂ))‖ ^ 2 := by
    rw [hnorm_sq, ← hh_def]
    nlinarith only [hr0, hh0, hcos_nn]
  have hdiv : (1 / 2 : ℝ) / (2 * h ^ 2) ≤
      (1 / 2 : ℝ) / ‖1 + Complex.I * ((r : ℂ) * (Circle.exp θ : ℂ))‖ ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
  have hfrac : (1 / 2 : ℝ) / (2 * h ^ 2) = 1 / (4 * h ^ 2) := by ring
  have hnum : (1 / 2 : ℝ) / ‖1 + Complex.I * ((r : ℂ) * (Circle.exp θ : ℂ))‖ ^ 2 ≤
      r / ‖1 + Complex.I * ((r : ℂ) * (Circle.exp θ : ℂ))‖ ^ 2 :=
    div_le_div_of_nonneg_right hrhalf hden_pos.le
  linarith only [hfrac, hdiv, hnum]

private theorem nTuran_smallArc_integral_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (-(Real.pi / 4))..(Real.pi / 4),
        ‖seriesEval nTuranCoeff (fun k ↦ k + 1) ((r : ℂ) * (Circle.exp θ : ℂ))‖ ≤ 25 := by
  have hn : StrictMono (fun k : ℕ ↦ k + 1) := fun _ _ h ↦ Nat.add_lt_add_right h 1
  have hconv : HasUnitDiscConvergence nTuranCoeff (fun k ↦ k + 1) :=
    hasUnitDiscConvergence_iff.mpr fun _ hz ↦ (hasSum_nTuran_series hz).summable
  have hcont : Continuous fun θ : ℝ ↦
      ‖seriesEval nTuranCoeff (fun k ↦ k + 1) ((r : ℂ) * (Circle.exp θ : ℂ))‖ :=
    continuous_norm_seriesEval_circle hn hconv hr0 hr1
  have hbound : ∀ θ ∈ Set.Icc (-(Real.pi / 4)) (Real.pi / 4),
      ‖seriesEval nTuranCoeff (fun k ↦ k + 1) ((r : ℂ) * (Circle.exp θ : ℂ))‖ ≤ 16 := by
    intro θ hθ
    have hz : ‖(r : ℂ) * (Circle.exp θ : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
      exact hr1
    rw [seriesEval_nTuran_eq hz, norm_div, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
    exact nTuran_smallArc_pointwise_le hr0 hr1 hθ.1 hθ.2
  have hint_le :
      ∫ θ in (-(Real.pi / 4))..(Real.pi / 4),
          ‖seriesEval nTuranCoeff (fun k ↦ k + 1) ((r : ℂ) * (Circle.exp θ : ℂ))‖ ≤
        ∫ _θ in (-(Real.pi / 4))..(Real.pi / 4), (16 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      hcont.continuousOn.intervalIntegrable intervalIntegrable_const hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le
    (inv_nonneg.mpr (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi))
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hval : (2 * Real.pi)⁻¹ * ((Real.pi / 4 - -(Real.pi / 4)) * (16 : ℝ)) = 4 := by
    field_simp [hpi]
    ring
  linarith only [hmul, hval]

private theorem nTuran_largeArc_integral_ge {r : ℝ} (hrhalf : 1 / 2 ≤ r) (hr1 : r < 1) :
    1 / (4 * Real.pi * (1 - r)) ≤
      (2 * Real.pi)⁻¹ *
        ∫ θ in (Real.pi / 2 - 3 * Real.pi / 4)..(Real.pi / 2 + 3 * Real.pi / 4),
          ‖seriesEval nTuranCoeff (fun k ↦ k + 1) ((r : ℂ) * (Circle.exp θ : ℂ))‖ := by
  have hr0 : 0 < r := by linarith only [hrhalf]
  set h : ℝ := 1 - r
  have hh0 : 0 < h := by linarith only [hr1]
  have hhle : h ≤ 1 / 2 := by linarith only [hrhalf]
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hn : StrictMono (fun k : ℕ ↦ k + 1) := fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1
  have hconv : HasUnitDiscConvergence nTuranCoeff (fun k ↦ k + 1) :=
    hasUnitDiscConvergence_iff.mpr fun _ hz ↦ (hasSum_nTuran_series hz).summable
  have hcont : Continuous fun θ : ℝ ↦
      ‖seriesEval nTuranCoeff (fun k ↦ k + 1) ((r : ℂ) * (Circle.exp θ : ℂ))‖ :=
    continuous_norm_seriesEval_circle hn hconv hr0 hr1
  have hmono_int :
      ∫ θ in (Real.pi / 2 - h)..(Real.pi / 2 + h),
          ‖seriesEval nTuranCoeff (fun k ↦ k + 1) ((r : ℂ) * (Circle.exp θ : ℂ))‖ ≤
        ∫ θ in (Real.pi / 2 - 3 * Real.pi / 4)..(Real.pi / 2 + 3 * Real.pi / 4),
          ‖seriesEval nTuranCoeff (fun k ↦ k + 1) ((r : ℂ) * (Circle.exp θ : ℂ))‖ := by
    refine intervalIntegral.integral_mono_interval
      (by linarith only [hhle, hpi2]) (by linarith only [hh0]) (by linarith only [hhle, hpi2])
      (ae_of_all _ fun θ ↦ norm_nonneg _) hcont.continuousOn.intervalIntegrable
  have hpoint : ∀ θ ∈ Set.Icc (Real.pi / 2 - h) (Real.pi / 2 + h),
      1 / (4 * h ^ 2) ≤
        ‖seriesEval nTuranCoeff (fun k ↦ k + 1) ((r : ℂ) * (Circle.exp θ : ℂ))‖ := by
    intro θ hθ
    have hz : ‖(r : ℂ) * (Circle.exp θ : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
      exact hr1
    rw [seriesEval_nTuran_eq hz, norm_div, norm_pow, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
    exact nTuran_largeArc_pointwise_ge hrhalf hr1 hθ.1 hθ.2
  have hint_ge :
      ∫ _θ in (Real.pi / 2 - h)..(Real.pi / 2 + h), (1 / (4 * h ^ 2) : ℝ) ≤
        ∫ θ in (Real.pi / 2 - h)..(Real.pi / 2 + h),
          ‖seriesEval nTuranCoeff (fun k ↦ k + 1) ((r : ℂ) * (Circle.exp θ : ℂ))‖ := by
    refine intervalIntegral.integral_mono_on (by linarith only [hh0]) intervalIntegrable_const
      hcont.continuousOn.intervalIntegrable hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_ge
  have hcomb := hint_ge.trans hmono_int
  have hmul := mul_le_mul_of_nonneg_left hcomb
    (inv_nonneg.mpr (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi))
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hh_ne : h ≠ 0 := hh0.ne'
  have heval :
      (2 * Real.pi)⁻¹ * ((Real.pi / 2 + h - (Real.pi / 2 - h)) * (1 / (4 * h ^ 2))) =
        1 / (4 * Real.pi * h) := by
    field_simp [hpi, hh_ne]
    ring
  rw [heval] at hmul
  exact hmul

/-- Formal refutation of the literal localized Nazarov–Turán arc inequality uniform in
`r ∈ (0, 1)`. Under all standing hypotheses (`StrictMono n`, `∀ k, 0 < n k`,
`HasUnitDiscConvergence a n`, `∀ k, a k ≠ 0`) and `0 < lam`, `t ∈ (-lam, lam) ⊆ [-π, π)`,
`0 < δ < π`, the inequality fails for `f(z) = z / (1 + i z)^2` (`a k = (k + 1) (-i)^k`,
`n k = k + 1`) at `t = π / 2`, `lam = 3 π / 4`, `δ = π / 4` as `r → 1^-`. -/
theorem nTuranLem_refuted :
    ¬ (∀ (a : ℕ → ℂ) (n : ℕ → ℕ),
      StrictMono n → (∀ k, 0 < n k) → HasUnitDiscConvergence a n → (∀ k, a k ≠ 0) →
      ∀ t lam δ : ℝ,
        0 < lam → t ∈ Set.Ioo (-lam) lam →
        Set.Ioo (-lam) lam ⊆ Set.Ico (-Real.pi) Real.pi →
        0 < δ → δ < Real.pi →
        ∃ A : ℝ, 0 < A ∧ ∀ Γ : ℝ, 0 < Γ →
          ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K : ℕ, K₀ ≤ K → ∀ r : ℝ, 0 < r → r < 1 →
            (2 * Real.pi)⁻¹ *
              ∫ θ in (t - lam)..(t + lam),
                ‖seriesEval a n ((r : ℂ) * (Circle.exp θ : ℂ))‖ ≤
            1 + (A * Real.pi / δ) ^ Nat.floor (Γ * (K : ℝ)) *
              (1 + (2 * Real.pi)⁻¹ *
                ∫ θ in (-δ)..δ,
                  ‖seriesEval a n ((r : ℂ) * (Circle.exp θ : ℂ))‖)) := by
  intro h
  let n : ℕ → ℕ := fun k ↦ k + 1
  let t : ℝ := Real.pi / 2
  let lam : ℝ := 3 * Real.pi / 4
  let δ : ℝ := Real.pi / 4
  have hn : StrictMono n := fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1
  have hpos : ∀ k, 0 < n k := fun k ↦ Nat.succ_pos k
  have hne : ∀ k, nTuranCoeff k ≠ 0 := by
    intro k
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
      (pow_ne_zero k (neg_ne_zero.mpr Complex.I_ne_zero))
  have hconv : HasUnitDiscConvergence nTuranCoeff n :=
    hasUnitDiscConvergence_iff.mpr fun _ hz ↦ (hasSum_nTuran_series hz).summable
  have hlam : 0 < lam := by dsimp only [lam]; linarith [Real.pi_pos]
  have ht_mem : t ∈ Set.Ioo (-lam) lam := by
    dsimp only [t, lam]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsub : Set.Ioo (-lam) lam ⊆ Set.Ico (-Real.pi) Real.pi := by
    intro θ hθ
    dsimp only [lam] at hθ
    exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith [Real.pi_pos]
  have hδpi : δ < Real.pi := by dsimp only [δ]; linarith [Real.pi_pos]
  obtain ⟨A, hA0, hA⟩ := h nTuranCoeff n hn hpos hconv hne t lam δ hlam ht_mem hsub hδ0 hδpi
  obtain ⟨K₀, _, hK₀⟩ := hA 1 one_pos
  set M : ℝ := 1 + (A * Real.pi / δ) ^ Nat.floor ((1 : ℝ) * (K₀ : ℝ)) * (1 + 25)
  have hbase_pos : 0 < A * Real.pi / δ := by positivity
  have hM_ge : 1 ≤ M := by
    have hpow_nn : 0 ≤ (A * Real.pi / δ) ^ Nat.floor ((1 : ℝ) * (K₀ : ℝ)) :=
      pow_nonneg hbase_pos.le _
    have : 0 ≤ (A * Real.pi / δ) ^ Nat.floor ((1 : ℝ) * (K₀ : ℝ)) * (1 + 25) := by positivity
    dsimp only [M]
    linarith only [this]
  have hM_pos : 0 < M := by linarith only [hM_ge]
  set h_step : ℝ := min (1 / 2 : ℝ) (1 / (8 * Real.pi * M))
  have hh_pos : 0 < h_step := lt_min (by norm_num) (by positivity)
  have hh_half : h_step ≤ 1 / 2 := min_le_left _ _
  have hh_M : h_step ≤ 1 / (8 * Real.pi * M) := min_le_right _ _
  let r : ℝ := 1 - h_step
  have hrhalf : 1 / 2 ≤ r := by dsimp only [r]; linarith only [hh_half]
  have hr0 : 0 < r := by linarith only [hrhalf]
  have hr1 : r < 1 := by dsimp only [r]; linarith only [hh_pos]
  have hineq := hK₀ K₀ le_rfl r hr0 hr1
  have hsmall := nTuran_smallArc_integral_le hr0 hr1
  have hlarge := nTuran_largeArc_integral_ge hrhalf hr1
  have hrhs_le :
      1 + (A * Real.pi / δ) ^ Nat.floor ((1 : ℝ) * (K₀ : ℝ)) *
        (1 + (2 * Real.pi)⁻¹ *
          ∫ θ in (-δ)..δ,
            ‖seriesEval nTuranCoeff n ((r : ℂ) * (Circle.exp θ : ℂ))‖) ≤ M := by
    have hpow_nn : 0 ≤ (A * Real.pi / δ) ^ Nat.floor ((1 : ℝ) * (K₀ : ℝ)) :=
      pow_nonneg hbase_pos.le _
    have hsmall' :
        (2 * Real.pi)⁻¹ *
          ∫ θ in (-δ)..δ,
            ‖seriesEval nTuranCoeff n ((r : ℂ) * (Circle.exp θ : ℂ))‖ ≤ 25 := by
      simpa [δ, n] using hsmall
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [hsmall'] :
      1 + (2 * Real.pi)⁻¹ * ∫ θ in (-δ)..δ,
        ‖seriesEval nTuranCoeff n ((r : ℂ) * (Circle.exp θ : ℂ))‖ ≤ 1 + 25) hpow_nn
    dsimp only [M]
    linarith only [hmul]
  have hlhs_ge :
      2 * M ≤
        (2 * Real.pi)⁻¹ *
          ∫ θ in (t - lam)..(t + lam),
            ‖seriesEval nTuranCoeff n ((r : ℂ) * (Circle.exp θ : ℂ))‖ := by
    have hprod_le : 4 * Real.pi * h_step ≤ 1 / (2 * M) := by
      have h1 : 4 * Real.pi * h_step ≤ 4 * Real.pi * (1 / (8 * Real.pi * M)) :=
        mul_le_mul_of_nonneg_left hh_M (by positivity)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hMne : M ≠ 0 := hM_pos.ne'
      have h2 : 4 * Real.pi * (1 / (8 * Real.pi * M)) = 1 / (2 * M) := by
        field_simp [hpi, hMne]
        ring
      linarith only [h1, h2]
    have hinv_ge : 2 * M ≤ 1 / (4 * Real.pi * (1 - r)) := by
      have hrw : 1 - r = h_step := by dsimp only [r]; ring
      rw [hrw]
      have hpos1 : 0 < 4 * Real.pi * h_step := by positivity
      rw [le_div_iff₀ hpos1]
      have hpos2 : 0 < 2 * M := by linarith only [hM_pos]
      have hmul := mul_le_mul_of_nonneg_left hprod_le hpos2.le
      rw [mul_div_cancel₀ _ hpos2.ne'] at hmul
      exact hmul
    have hlarge' :
        1 / (4 * Real.pi * (1 - r)) ≤
          (2 * Real.pi)⁻¹ *
            ∫ θ in (t - lam)..(t + lam),
              ‖seriesEval nTuranCoeff n ((r : ℂ) * (Circle.exp θ : ℂ))‖ := by
      simpa [t, lam, n] using hlarge
    exact hinv_ge.trans hlarge'
  linarith only [hineq, hrhs_le, hlhs_ge, hM_pos]

end

end Papers.arxiv_2608_17197
