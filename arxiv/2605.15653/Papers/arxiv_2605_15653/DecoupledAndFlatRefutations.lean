module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Hamblin, Victor Calo, Klaus
   Regenauer-Lieb, "Thermodynamic Invariants of Coupled Channels: A Many-Channel
   Tolman-Ehrenfest Effect", arXiv:2605.15653 (v1), https://arxiv.org/abs/2605.15653v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15653.LevelSetFlow
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Decoupled and Flat-Metric Case-2 Refutations

Constructs the decoupled quadratic entropy surface `decoupledQuadEntropy` on `Metric.ball 0 1`
(constant diagonal Ruppeiner metric $g = \mathrm{diag}(2, 2)$) and proves two Case-2
refutations under standard Lean axioms only.

## Main declarations
- `Papers.arxiv_2605_15653.decoupledQuadEntropy`,
  `Papers.arxiv_2605_15653.isConcaveEntropyOn_decoupledQuadEntropy`: Explicit concave entropy
  surface with constant diagonal Ruppeiner metric `diag(2, 2)`.
- `Papers.arxiv_2605_15653.injOn_cos_sin_Ico`: Injectivity of `(cos t, sin t)` on `[0, 2π)`.
- `Papers.arxiv_2605_15653.decoupled_constDiag_levelSet_witness`,
  `Papers.arxiv_2605_15653.refute_decoupled_constDiag_zeta_const_and_temp_const`: Refutes
  `main.tex:77` ($g_{ij}=0$, constant $g_{ii}$ does not force $\zeta_i = \lambda_i$ or constant
  $T_i$ along entropy level sets).
- `Papers.arxiv_2605_15653.decoupled_flat_loop_witness`,
  `Papers.arxiv_2605_15653.refute_loop_integral_zero_of_decoupled_flat`: Refutes `main.tex:79`
  and SM S3 (flat decoupled metric can have $\oint \omega_i \neq 0$ and $d\omega_i \neq 0$).

## Source correspondence
- `main.tex:77`: decoupled constant-diagonal limit (refuted).
- `main.tex:79`, SM S3: vanishing loop integral for flat/decoupled metrics (refuted).
-/

namespace Papers.arxiv_2605_15653

public section

noncomputable section

open Matrix MeasureTheory
open scoped RealInnerProductSpace

/-- Decoupled quadratic entropy surface $S_{\mathrm{dec}}(q_0, q_1) = 10 q_0 + 10 q_1 - q_0^2 -
q_1^2$ with constant diagonal Ruppeiner metric $g = \mathrm{diag}(2, 2)$. -/
def decoupledQuadEntropy (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 * q 0 + 10 * q 1 - (q 0) ^ 2 - (q 1) ^ 2

theorem decoupledQuadEntropy_def (q : EuclideanSpace ℝ (Fin 2)) :
    decoupledQuadEntropy q = 10 * q 0 + 10 * q 1 - (q 0) ^ 2 - (q 1) ^ 2 := by
  rw [decoupledQuadEntropy]

private lemma decoupledQuadEntropy_hasFDerivAt (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt decoupledQuadEntropy
      ((10 - 2 * q 0) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (10 - 2 * q 1) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have hS : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      10 * x 0 + 10 * x 1 - (x 0) ^ 2 - (x 1) ^ 2)
      (((10 : ℝ) • p0 + (10 : ℝ) • p1 - (2 * q 0) • p0) - (2 * q 1) • p1) q := by
    have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2) ((2 * q 0) • p0) q := by
      simpa [mul_comm, smul_smul] using h0.pow 2
    have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2) ((2 * q 1) • p1) q := by
      simpa [mul_comm, smul_smul] using h1.pow 2
    exact (((h0.const_mul 10).add (h1.const_mul 10)).sub hp0).sub hp1
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      10 * x 0 + 10 * x 1 - (x 0) ^ 2 - (x 1) ^ 2) = decoupledQuadEntropy := by
    ext x
    rw [decoupledQuadEntropy_def]
  rw [heq] at hS
  convert hS using 1
  ext v
  simp [p0, p1]
  ring

private lemma decoupledQuadEntropy_contDiff : ContDiff ℝ 2 decoupledQuadEntropy := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    simpa [p0] using p0.contDiff (𝕜 := ℝ) (n := 2)
  have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by
    simpa [p1] using p1.contDiff (𝕜 := ℝ) (n := 2)
  have hfun : decoupledQuadEntropy = fun x : EuclideanSpace ℝ (Fin 2) ↦
      10 * x 0 + 10 * x 1 - (x 0) ^ 2 - (x 1) ^ 2 := by
    ext x; rw [decoupledQuadEntropy_def]
  rw [hfun]
  exact (((contDiff_const.mul hc0).add (contDiff_const.mul hc1)).sub (hc0.pow 2)).sub (hc1.pow 2)

@[simp]
theorem beta_decoupledQuadEntropy_zero (q : EuclideanSpace ℝ (Fin 2)) :
    beta decoupledQuadEntropy 0 q = 10 - 2 * q 0 := by
  rw [beta_def, (decoupledQuadEntropy_hasFDerivAt q).fderiv]
  simp

@[simp]
theorem beta_decoupledQuadEntropy_one (q : EuclideanSpace ℝ (Fin 2)) :
    beta decoupledQuadEntropy 1 q = 10 - 2 * q 1 := by
  rw [beta_def, (decoupledQuadEntropy_hasFDerivAt q).fderiv]
  simp

theorem ruppeinerMetric_decoupledQuadEntropy (q : EuclideanSpace ℝ (Fin 2)) :
    ruppeinerMetric decoupledQuadEntropy q = Matrix.diagonal ![(2 : ℝ), 2] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hfd : fderiv ℝ decoupledQuadEntropy = fun x ↦
      (10 - 2 * x 0) • p0 + (10 - 2 * x 1) • p1 := by
    ext x v
    rw [(decoupledQuadEntropy_hasFDerivAt x).fderiv]
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 10 - 2 * x 0) ((-2 : ℝ) • p0) q := by
    convert (hasFDerivAt_const (10 : ℝ) q).sub (hp0.const_mul 2) using 1
    ext v; simp
  have hf1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 10 - 2 * x 1) ((-2 : ℝ) • p1) q := by
    convert (hasFDerivAt_const (10 : ℝ) q).sub (hp1.const_mul 2) using 1
    ext v; simp
  have hfd2 : HasFDerivAt (fderiv ℝ decoupledQuadEntropy)
      (((-2 : ℝ) • p0).smulRight p0 + ((-2 : ℝ) • p1).smulRight p1) q := by
    rw [hfd]
    exact (hf0.smul_const p0).add (hf1.smul_const p1)
  ext i j
  rw [ruppeinerMetric_apply, hfd2.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [p0, p1, ContinuousLinearMap.smulRight_apply]

theorem isConcaveEntropyOn_decoupledQuadEntropy :
    IsConcaveEntropyOn decoupledQuadEntropy (Metric.ball 0 1) := by
  rw [isConcaveEntropyOn_iff]
  refine ⟨Metric.isOpen_ball, decoupledQuadEntropy_contDiff.contDiffOn, fun q hq ↦ ⟨?_, ?_⟩⟩
  · have hnorm0 : |q 0| < 1 := by
      have h := PiLp.norm_apply_le (p := (2 : ENNReal)) q 0
      rw [Real.norm_eq_abs] at h
      exact lt_of_le_of_lt h (by simpa [Metric.mem_ball, dist_zero_right] using hq)
    have hnorm1 : |q 1| < 1 := by
      have h := PiLp.norm_apply_le (p := (2 : ENNReal)) q 1
      rw [Real.norm_eq_abs] at h
      exact lt_of_le_of_lt h (by simpa [Metric.mem_ball, dist_zero_right] using hq)
    have hb0 := abs_lt.mp hnorm0
    have hb1 := abs_lt.mp hnorm1
    intro i
    fin_cases i <;> dsimp
    · rw [beta_decoupledQuadEntropy_zero]; linarith [hb0.2]
    · rw [beta_decoupledQuadEntropy_one]; linarith [hb1.2]
  · rw [ruppeinerMetric_decoupledQuadEntropy]
    refine Matrix.PosDef.diagonal (fun i ↦ by fin_cases i <;> norm_num)

/-! #### Refutation 1: Decoupled constant-diagonal metric does not force constant $\zeta_i$ or $T_i$
(`main.tex:77`) -/

private def decoupledLevelCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (5 - 5 * Real.cos t + 5 * Real.sin t) •
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
    (5 - 5 * Real.sin t - 5 * Real.cos t) •
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

private lemma decoupledLevelCurve_apply_zero (t : ℝ) :
    decoupledLevelCurve t 0 = 5 - 5 * Real.cos t + 5 * Real.sin t := by
  simp [decoupledLevelCurve]

private lemma decoupledLevelCurve_apply_one (t : ℝ) :
    decoupledLevelCurve t 1 = 5 - 5 * Real.sin t - 5 * Real.cos t := by
  simp [decoupledLevelCurve]

private lemma decoupledLevelCurve_hasDerivAt (t : ℝ) :
    HasDerivAt decoupledLevelCurve
      ((5 * Real.sin t + 5 * Real.cos t) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (-5 * Real.cos t + 5 * Real.sin t) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) t := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h0 : HasDerivAt (fun s : ℝ ↦ (5 - 5 * Real.cos s + 5 * Real.sin s) • e0)
      ((5 * Real.sin t + 5 * Real.cos t) • e0) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ 5 - 5 * Real.cos s + 5 * Real.sin s)
        (5 * Real.sin t + 5 * Real.cos t) t := by
      convert (((hasDerivAt_const t (5 : ℝ)).sub ((Real.hasDerivAt_cos t).const_mul 5)).add
        ((Real.hasDerivAt_sin t).const_mul 5)) using 1
      ring
    exact hd.smul_const e0
  have h1 : HasDerivAt (fun s : ℝ ↦ (5 - 5 * Real.sin s - 5 * Real.cos s) • e1)
      ((-5 * Real.cos t + 5 * Real.sin t) • e1) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ 5 - 5 * Real.sin s - 5 * Real.cos s)
        (-5 * Real.cos t + 5 * Real.sin t) t := by
      convert (((hasDerivAt_const t (5 : ℝ)).sub ((Real.hasDerivAt_sin t).const_mul 5)).sub
        ((Real.hasDerivAt_cos t).const_mul 5)) using 1
      ring
    exact hd.smul_const e1
  exact show HasDerivAt decoupledLevelCurve _ t from h0.add h1

private lemma decoupledLevelCurve_contDeriv : Continuous (deriv decoupledLevelCurve) := by
  have hd : deriv decoupledLevelCurve = fun t : ℝ ↦
      (5 * Real.sin t + 5 * Real.cos t) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (-5 * Real.cos t + 5 * Real.sin t) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
    funext t
    exact (decoupledLevelCurve_hasDerivAt t).deriv
  rw [hd]
  continuity

private lemma decoupledLevelCurve_entropy_zero (t : ℝ) :
    decoupledQuadEntropy (decoupledLevelCurve t) = 0 := by
  rw [decoupledQuadEntropy_def, decoupledLevelCurve_apply_zero, decoupledLevelCurve_apply_one]
  have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  nlinarith [htrig]

private lemma norm_sq_euclideanSpace_two (q : EuclideanSpace ℝ (Fin 2)) :
    ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma decoupledLevelCurve_mem_ball {s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) (1 / 20)) :
    decoupledLevelCurve s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 20)] at hs
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖decoupledLevelCurve s‖ ^ 2 = 100 * (1 - Real.cos s) := by
    rw [norm_sq_euclideanSpace_two, decoupledLevelCurve_apply_zero, decoupledLevelCurve_apply_one]
    nlinarith [Real.cos_sq_add_sin_sq s]
  have hcos : 1 - Real.cos s ≤ s ^ 2 / 2 := by
    have h2 : Real.cos (2 * (s / 2)) = Real.cos s := by ring_nf
    have hhalf : 1 - Real.cos s = 2 * (Real.sin (s / 2)) ^ 2 := by
      have hmul := Real.cos_two_mul (s / 2)
      rw [h2] at hmul
      nlinarith [Real.cos_sq_add_sin_sq (s / 2), hmul]
    have hsin_le : |Real.sin (s / 2)| ≤ |s / 2| := Real.abs_sin_le_abs
    have hsq_le : (Real.sin (s / 2)) ^ 2 ≤ (s / 2) ^ 2 := by
      nlinarith [sq_abs (Real.sin (s / 2)), sq_abs (s / 2), hsin_le,
        abs_nonneg (Real.sin (s / 2)), abs_nonneg (s / 2)]
    linarith
  have hssq : s ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [hs.1, hs.2]
  have hnorm_sq_lt : ‖decoupledLevelCurve s‖ ^ 2 < 1 := by rw [hsq]; linarith
  nlinarith [norm_nonneg (decoupledLevelCurve s)]

/-- Explicit counterexample witness to `main.tex:77`: on `decoupledQuadEntropy` over
`Metric.ball 0 1`, the Ruppeiner metric is constant and diagonal `diag(2, 2)`, yet along the
level-set arc `decoupledLevelCurve` on `[0, 1/20]`, both `zetaAlongPath` and `temp` fail to be
constant. -/
theorem decoupled_constDiag_levelSet_witness :
    ∃ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a t : ℝ),
      IsConcaveEntropyOn S Ω ∧
      (∀ q ∈ Ω, ruppeinerMetric S q = Matrix.diagonal ![(2 : ℝ), 2]) ∧
      (∀ s ∈ Set.uIcc a t, γ s ∈ Ω) ∧
      (∀ s ∈ Set.uIcc a t, DifferentiableAt ℝ γ s) ∧
      ContinuousOn (deriv γ) (Set.uIcc a t) ∧
      (∀ s ∈ Set.uIcc a t, HasDerivAt (fun u ↦ S (γ u)) 0 s) ∧
      zetaAlongPath S 0 1 γ a t ≠ 1 ∧
      temp S 0 (γ t) ≠ temp S 0 (γ a) := by
  have hlev : ∀ s ∈ Set.uIcc (0 : ℝ) (1 / 20),
      HasDerivAt (fun u ↦ decoupledQuadEntropy (decoupledLevelCurve u)) 0 s := by
    intro s _
    have hconst : (fun u ↦ decoupledQuadEntropy (decoupledLevelCurve u)) = fun _ ↦ 0 := by
      ext u; exact decoupledLevelCurve_entropy_zero u
    rw [hconst]
    exact hasDerivAt_const s 0
  have hb0 : beta decoupledQuadEntropy 0 (decoupledLevelCurve 0) = 10 := by
    rw [beta_decoupledQuadEntropy_zero, decoupledLevelCurve_apply_zero]
    simp
  have hb1 : beta decoupledQuadEntropy 0 (decoupledLevelCurve (1 / 20)) =
      10 * (Real.cos (1 / 20) - Real.sin (1 / 20)) := by
    rw [beta_decoupledQuadEntropy_zero, decoupledLevelCurve_apply_zero]
    ring
  have hcos_le : Real.cos (1 / 20) ≤ 1 := Real.cos_le_one _
  have hsin_pos : 0 < Real.sin (1 / 20) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  refine ⟨decoupledQuadEntropy, Metric.ball 0 1, decoupledLevelCurve, 0, (1 / 20 : ℝ),
    isConcaveEntropyOn_decoupledQuadEntropy, fun q _ ↦ ruppeinerMetric_decoupledQuadEntropy q,
    fun _ hs ↦ decoupledLevelCurve_mem_ball hs,
    fun s _ ↦ (decoupledLevelCurve_hasDerivAt s).differentiableAt,
    decoupledLevelCurve_contDeriv.continuousOn, hlev, ?_, ?_⟩
  · have hratio := zetaAlongPath_eq_ratio isConcaveEntropyOn_decoupledQuadEntropy
      (fun _ hs ↦ decoupledLevelCurve_mem_ball hs)
      (fun s _ ↦ (decoupledLevelCurve_hasDerivAt s).differentiableAt)
      decoupledLevelCurve_contDeriv.continuousOn hlev (i := 0) (lam := 1)
    rw [hratio, hb0, hb1]
    linarith
  · have hne : beta decoupledQuadEntropy 0 (decoupledLevelCurve (1 / 20)) ≠
        beta decoupledQuadEntropy 0 (decoupledLevelCurve 0) := by
      rw [hb0, hb1]; linarith
    rw [temp_def, temp_def]
    exact fun h ↦ hne (inv_injective h)

/-- Case-2 refutation of `main.tex:77`: assuming $g_{ij} = 0$ ($i \neq j$) and position-independent
diagonal entries $g_{ii}$ on $\Omega$ does NOT force $\zeta_i = \lambda_i$ or $T_i = \mathrm{const}$
along entropy level sets. -/
theorem refute_decoupled_constDiag_zeta_const_and_temp_const :
    ¬ (∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a t : ℝ) (i : Fin 2) (lam : ℝ),
        IsConcaveEntropyOn S Ω →
        (∀ q₁ ∈ Ω, ∀ q₂ ∈ Ω, ∀ k : Fin 2, ruppeinerMetric S q₁ k k = ruppeinerMetric S q₂ k k) →
        (∀ q ∈ Ω, ∀ k l : Fin 2, k ≠ l → ruppeinerMetric S q k l = 0) →
        (∀ s ∈ Set.uIcc a t, γ s ∈ Ω) →
        (∀ s ∈ Set.uIcc a t, DifferentiableAt ℝ γ s) →
        ContinuousOn (deriv γ) (Set.uIcc a t) →
        (∀ s ∈ Set.uIcc a t, HasDerivAt (fun u ↦ S (γ u)) 0 s) →
        zetaAlongPath S i lam γ a t = lam ∧ temp S i (γ t) = temp S i (γ a)) := by
  intro h
  obtain ⟨S, Ω, γ, a, t, hS, hdiag, hγΩ, hγd, hγc, hlev, hζ, _⟩ :=
    decoupled_constDiag_levelSet_witness
  have hres := h S Ω γ a t 0 1 hS
    (fun q₁ hq₁ q₂ hq₂ k ↦ by rw [hdiag q₁ hq₁, hdiag q₂ hq₂])
    (fun q hq k l hkl ↦ by rw [hdiag q hq, Matrix.diagonal_apply_ne _ hkl])
    hγΩ hγd hγc hlev
  exact hζ hres.1

/-! #### Refutation 2: Flat decoupled metric can have $\oint \omega_i \neq 0$ and $d\omega_i \neq 0$
(`main.tex:79`, SM S3) -/

private def flatCircleLoop (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 2 : ℝ) * Real.cos t) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
    ((1 / 2 : ℝ) * Real.sin t) • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

private lemma flatCircleLoop_apply_zero (t : ℝ) :
    flatCircleLoop t 0 = (1 / 2 : ℝ) * Real.cos t := by
  simp [flatCircleLoop]

private lemma flatCircleLoop_apply_one (t : ℝ) :
    flatCircleLoop t 1 = (1 / 2 : ℝ) * Real.sin t := by
  simp [flatCircleLoop]

private lemma flatCircleLoop_hasDerivAt (t : ℝ) :
    HasDerivAt flatCircleLoop
      ((-(1 / 2 : ℝ) * Real.sin t) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        ((1 / 2 : ℝ) * Real.cos t) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) t := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h0 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * Real.cos s) • e0)
      ((-(1 / 2 : ℝ) * Real.sin t) • e0) t := by
    convert (((Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ)).smul_const e0) using 1
    ring_nf
  have h1 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * Real.sin s) • e1)
      (((1 / 2 : ℝ) * Real.cos t) • e1) t :=
    ((Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)).smul_const e1
  exact show HasDerivAt flatCircleLoop _ t from h0.add h1

private lemma flatCircleLoop_mem_ball (t : ℝ) :
    flatCircleLoop t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖flatCircleLoop t‖ ^ 2 = 1 / 4 := by
    rw [norm_sq_euclideanSpace_two, flatCircleLoop_apply_zero, flatCircleLoop_apply_one]
    nlinarith [Real.cos_sq_add_sin_sq t]
  nlinarith [norm_nonneg (flatCircleLoop t)]

/-- Injectivity of the unit circle parameterization `t ↦ (cos t, sin t)` on `[0, 2π)`. -/
theorem injOn_cos_sin_Ico :
    Set.InjOn (fun t : ℝ ↦ (Real.cos t, Real.sin t)) (Set.Ico 0 (2 * Real.pi)) := by
  intro s hs t ht hst
  simp only [Prod.mk.injEq] at hst
  rcases hst with ⟨hcos, hsin⟩
  rcases le_or_gt s Real.pi with hs_le | hs_gt <;>
    rcases le_or_gt t Real.pi with ht_le | ht_gt
  · exact Real.injOn_cos ⟨hs.1, hs_le⟩ ⟨ht.1, ht_le⟩ hcos
  · have hs_nn : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs_le
    have ht_neg : Real.sin t < 0 := by
      have ht' : Real.sin (t - 2 * Real.pi) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht_gt])
      simpa [Real.sin_sub_two_pi] using ht'
    linarith
  · have ht_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht_le
    have hs_neg : Real.sin s < 0 := by
      have hs' : Real.sin (s - 2 * Real.pi) < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2]) (by linarith [hs_gt])
      simpa [Real.sin_sub_two_pi] using hs'
    linarith
  · have hcos' : Real.cos (2 * Real.pi - s) = Real.cos (2 * Real.pi - t) := by
      simpa [Real.cos_two_pi_sub] using hcos
    have heq := Real.injOn_cos ⟨by linarith [hs.2], by linarith [hs_gt]⟩
      ⟨by linarith [ht.2], by linarith [ht_gt]⟩ hcos'
    linarith

/-- Explicit witness to the failure of holonomy vanishing on a flat decoupled metric
(`main.tex:79`, SM S3): `decoupledQuadEntropy` has constant diagonal metric `diag(2, 2)`,
yet along the embedded circle `flatCircleLoop`, $\oint \omega_0 > 0$ and $(d\omega_0)_0 \neq 0$. -/
theorem decoupled_flat_loop_witness :
    ∃ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsConcaveEntropyOn S Ω ∧
      (∀ q ∈ Ω, ruppeinerMetric S q = Matrix.diagonal ![(2 : ℝ), 2]) ∧
      (∀ t : ℝ, γ t ∈ Ω) ∧
      γ 0 = γ (2 * Real.pi) ∧
      Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧
      (∀ t : ℝ, DifferentiableAt ℝ γ t) ∧
      Continuous (deriv γ) ∧
      0 < (∫ t in (0 : ℝ)..(2 * Real.pi), omegaPullback S 0 γ t) ∧
      extDeriv (omegaAltForm S 0) 0 ≠ 0 := by
  refine ⟨decoupledQuadEntropy, Metric.ball 0 1, flatCircleLoop,
    isConcaveEntropyOn_decoupledQuadEntropy, fun q _ ↦ ruppeinerMetric_decoupledQuadEntropy q,
    flatCircleLoop_mem_ball, ?_, ?_, fun t ↦ (flatCircleLoop_hasDerivAt t).differentiableAt,
    ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [flatCircleLoop_apply_zero, flatCircleLoop_apply_one]
  · intro s hs t ht hst
    apply injOn_cos_sin_Ico hs ht
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hst
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst
    rw [flatCircleLoop_apply_zero, flatCircleLoop_apply_zero] at h0
    rw [flatCircleLoop_apply_one, flatCircleLoop_apply_one] at h1
    exact Prod.ext (by linarith) (by linarith)
  · have hder : deriv flatCircleLoop = fun t : ℝ ↦
        (-(1 / 2 : ℝ) * Real.sin t) •
            (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
          ((1 / 2 : ℝ) * Real.cos t) •
            (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
      funext t; exact (flatCircleLoop_hasDerivAt t).deriv
    rw [hder]
    continuity
  · have hpb : ∀ t : ℝ, omegaPullback decoupledQuadEntropy 0 flatCircleLoop t =
        10 * Real.cos t / (10 - Real.cos t) ^ 2 -
          Real.sin t * Real.cos t / (10 - Real.cos t) ^ 2 := by
      intro t
      rw [omegaPullback_def, omegaOneForm_apply, Fin.sum_univ_two, omegaCoeff_self, zero_mul,
        zero_add, omegaCoeff_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
        ruppeinerMetric_decoupledQuadEntropy, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        beta_decoupledQuadEntropy_zero, beta_decoupledQuadEntropy_one,
        flatCircleLoop_apply_zero, flatCircleLoop_apply_one,
        (flatCircleLoop_hasDerivAt t).deriv]
      have hne : 10 - Real.cos t ≠ 0 := by linarith [Real.cos_le_one t]
      simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, cons_val_zero, one_div, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, mul_inv_cancel_left₀, zero_mul, sub_zero, neg_mul,
        neg_smul, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, one_ne_zero,
        PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, neg_zero, PiLp.single_eq_same, mul_one,
        zero_add]
      field_simp [hne]
    let f1 : ℝ → ℝ := fun t ↦ 10 * Real.cos t / (10 - Real.cos t) ^ 2
    let f2 : ℝ → ℝ := fun t ↦ Real.sin t * Real.cos t / (10 - Real.cos t) ^ 2
    have hf1_cont : Continuous f1 := by
      refine Continuous.div (continuous_const.mul Real.continuous_cos)
        ((continuous_const.sub Real.continuous_cos).pow 2) fun t ↦ ?_
      exact pow_ne_zero 2 (by linarith [Real.cos_le_one t])
    have hf2_cont : Continuous f2 := by
      refine Continuous.div (Real.continuous_sin.mul Real.continuous_cos)
        ((continuous_const.sub Real.continuous_cos).pow 2) fun t ↦ ?_
      exact pow_ne_zero 2 (by linarith [Real.cos_le_one t])
    have hf2_zero : ∫ t in (0 : ℝ)..(2 * Real.pi), f2 t = 0 := by
      have hsym : ∫ t in (0 : ℝ)..(2 * Real.pi), f2 (2 * Real.pi - t) =
          ∫ t in (0 : ℝ)..(2 * Real.pi), f2 t := by
        simp [intervalIntegral.integral_comp_sub_left f2 (2 * Real.pi)
          (a := 0) (b := 2 * Real.pi)]
      have hneg : ∫ t in (0 : ℝ)..(2 * Real.pi), f2 (2 * Real.pi - t) =
          -∫ t in (0 : ℝ)..(2 * Real.pi), f2 t := by
        have hpt : ∀ t, f2 (2 * Real.pi - t) = -f2 t := by
          intro t
          simp only [f2, Real.sin_two_pi_sub, Real.cos_two_pi_sub]
          ring
        simp_rw [hpt, intervalIntegral.integral_neg]
      linarith
    have hf1_fold1 : ∫ t in (0 : ℝ)..(2 * Real.pi), f1 t =
        2 * ∫ t in (0 : ℝ)..Real.pi, f1 t := by
      have hsplit : ∫ t in (0 : ℝ)..(2 * Real.pi), f1 t =
          (∫ t in (0 : ℝ)..Real.pi, f1 t) + (∫ t in Real.pi..(2 * Real.pi), f1 t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hf1_cont.intervalIntegrable 0 Real.pi)
          (hf1_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
      have hrefl : ∫ t in Real.pi..(2 * Real.pi), f1 t = ∫ t in (0 : ℝ)..Real.pi, f1 t := by
        have hcomp := intervalIntegral.integral_comp_sub_left f1 (2 * Real.pi)
          (a := Real.pi) (b := 2 * Real.pi)
        have hpt : ∀ t, f1 (2 * Real.pi - t) = f1 t := by
          intro t; simp [f1, Real.cos_two_pi_sub]
        simp_rw [hpt] at hcomp
        have hring1 : 2 * Real.pi - 2 * Real.pi = 0 := by ring
        have hring2 : 2 * Real.pi - Real.pi = Real.pi := by ring
        rw [hring1, hring2] at hcomp
        exact hcomp
      linarith
    have hf1_fold2 : ∫ t in (0 : ℝ)..Real.pi, f1 t =
        ∫ t in (0 : ℝ)..(Real.pi / 2), (f1 t + f1 (Real.pi - t)) := by
      have hsplit : ∫ t in (0 : ℝ)..Real.pi, f1 t =
          (∫ t in (0 : ℝ)..(Real.pi / 2), f1 t) +
            (∫ t in (Real.pi / 2)..Real.pi, f1 t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hf1_cont.intervalIntegrable 0 (Real.pi / 2))
          (hf1_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
      have hrefl : ∫ t in (Real.pi / 2)..Real.pi, f1 t =
          ∫ t in (0 : ℝ)..(Real.pi / 2), f1 (Real.pi - t) := by
        have hcomp := intervalIntegral.integral_comp_sub_left (fun t ↦ f1 (Real.pi - t)) Real.pi
          (a := Real.pi / 2) (b := Real.pi)
        have hring1 : Real.pi - Real.pi = 0 := by ring
        have hring2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
        simp only [sub_sub_cancel] at hcomp
        rw [hring1, hring2] at hcomp
        exact hcomp
      have hadd : ∫ t in (0 : ℝ)..(Real.pi / 2), (f1 t + f1 (Real.pi - t)) =
          (∫ t in (0 : ℝ)..(Real.pi / 2), f1 t) +
            ∫ t in (0 : ℝ)..(Real.pi / 2), f1 (Real.pi - t) :=
        intervalIntegral.integral_add
          (hf1_cont.intervalIntegrable 0 (Real.pi / 2))
          ((hf1_cont.comp ((continuous_const (y := Real.pi)).sub continuous_id)).intervalIntegrable
            0 (Real.pi / 2))
      rw [hsplit, hrefl, ← hadd]
    have hpos_half : 0 < ∫ t in (0 : ℝ)..(Real.pi / 2), (f1 t + f1 (Real.pi - t)) := by
      have hcont_sum : Continuous (fun t ↦ f1 t + f1 (Real.pi - t)) :=
        hf1_cont.add (hf1_cont.comp (continuous_const.sub continuous_id))
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hcont_sum.intervalIntegrable 0 (Real.pi / 2))
        (fun t ht ↦ ?_) (by positivity [Real.pi_pos])
      have hsimp : f1 t + f1 (Real.pi - t) =
          400 * (Real.cos t) ^ 2 / ((10 - Real.cos t) ^ 2 * (10 + Real.cos t) ^ 2) := by
        simp only [f1, Real.cos_pi_sub, sub_neg_eq_add]
        have h1 : 10 - Real.cos t ≠ 0 := by linarith [Real.cos_le_one t]
        have h2 : 10 + Real.cos t ≠ 0 := by linarith [Real.neg_one_le_cos t]
        field_simp [h1, h2]
        ring
      rw [hsimp]
      have hcos_pos : 0 < Real.cos t :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      have h1pos : 0 < 10 - Real.cos t := by linarith [Real.cos_le_one t]
      have h2pos : 0 < 10 + Real.cos t := by linarith [Real.neg_one_le_cos t]
      positivity
    have hfull : ∫ t in (0 : ℝ)..(2 * Real.pi),
        omegaPullback decoupledQuadEntropy 0 flatCircleLoop t =
        2 * ∫ t in (0 : ℝ)..(Real.pi / 2), (f1 t + f1 (Real.pi - t)) := by
      have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi),
          omegaPullback decoupledQuadEntropy 0 flatCircleLoop t =
          ∫ t in (0 : ℝ)..(2 * Real.pi), (f1 t - f2 t) :=
        intervalIntegral.integral_congr fun t _ ↦ hpb t
      rw [hcongr, intervalIntegral.integral_sub
        (hf1_cont.intervalIntegrable 0 (2 * Real.pi))
        (hf2_cont.intervalIntegrable 0 (2 * Real.pi)), hf2_zero, sub_zero, hf1_fold1, hf1_fold2]
    rw [hfull]
    linarith
  · let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hcoeff0_diff : DifferentiableAt ℝ (fun q ↦ omegaCoeff decoupledQuadEntropy q 0 0) 0 := by
      have h0 : (fun q ↦ omegaCoeff decoupledQuadEntropy q 0 0) = fun _ ↦ (0 : ℝ) := by
        ext q; rw [omegaCoeff_self]
      rw [h0]; exact differentiableAt_const 0
    have hcoeff1_diff : DifferentiableAt ℝ (fun q ↦ omegaCoeff decoupledQuadEntropy q 0 1) 0 := by
      have h1 : (fun q ↦ omegaCoeff decoupledQuadEntropy q 0 1) =
          fun q ↦ (2 * (10 - 2 * q 1)) * ((10 - 2 * q 0) ^ 2)⁻¹ := by
        ext q
        rw [omegaCoeff_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
          ruppeinerMetric_decoupledQuadEntropy, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          beta_decoupledQuadEntropy_zero, beta_decoupledQuadEntropy_one]
        simp [Matrix.cons_val_zero, div_eq_mul_inv]
      rw [h1]
      have hp0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) 0 :=
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
      have hp1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) 0 :=
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
      have hnum : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 * (10 - 2 * q 1)) 0 :=
        ((differentiableAt_const (10 : ℝ)).sub (hp1.const_mul 2)).const_mul 2
      have hden : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ (10 - 2 * q 0) ^ 2) 0 :=
        ((differentiableAt_const (10 : ℝ)).sub (hp0.const_mul 2)).pow 2
      have hden0 : (10 - 2 * (0 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 ≠ 0 := by norm_num
      exact hnum.mul (hden.inv hden0)
    have h_alt_diff : DifferentiableAt ℝ (omegaAltForm decoupledQuadEntropy 0) 0 := by
      let A0 := ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
        (0 : Fin 1) (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0)
      let A1 := ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
        (0 : Fin 1) (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1)
      have heq : omegaAltForm decoupledQuadEntropy 0 = fun q ↦
          omegaCoeff decoupledQuadEntropy q 0 0 • A0 +
            omegaCoeff decoupledQuadEntropy q 0 1 • A1 := by
        ext q v
        rw [omegaAltForm_apply, omegaOneForm_apply, Fin.sum_univ_two]
        simp [A0, A1]
      rw [heq]
      exact (hcoeff0_diff.smul_const A0).add (hcoeff1_diff.smul_const A1)
    have hext := TauCeti.extDeriv_apply_pair_of_differentiableAt h_alt_diff e0 e1
    have hterm2 : fderiv ℝ (fun y ↦ omegaAltForm decoupledQuadEntropy 0 y (fun _ ↦ e0)) 0 e1 =
        0 := by
      have h0 : (fun y ↦ omegaAltForm decoupledQuadEntropy 0 y (fun _ ↦ e0)) =
          fun _ ↦ (0 : ℝ) := by
        ext y
        rw [omegaAltForm_apply, omegaOneForm_apply, Fin.sum_univ_two, omegaCoeff_self, zero_mul,
          zero_add]
        simp [e0, EuclideanSpace.single]
      rw [h0]
      simp
    have hterm1 : fderiv ℝ (fun y ↦ omegaAltForm decoupledQuadEntropy 0 y (fun _ ↦ e1)) 0 e0 =
        2 / 25 := by
      have hline : HasDerivAt (fun t : ℝ ↦ t • e0) e0 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0
      have hg_diff : DifferentiableAt ℝ
          (fun y ↦ omegaAltForm decoupledQuadEntropy 0 y (fun _ ↦ e1)) 0 := by
        have heq : (fun y ↦ omegaAltForm decoupledQuadEntropy 0 y (fun _ ↦ e1)) =
            fun y ↦ omegaCoeff decoupledQuadEntropy y 0 1 := by
          ext y
          rw [omegaAltForm_apply, omegaOneForm_apply, Fin.sum_univ_two, omegaCoeff_self, zero_mul,
            zero_add]
          simp [e1, EuclideanSpace.single]
        rw [heq]
        exact hcoeff1_diff
      have hcomp := (hg_diff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).deriv
      have hline_val : (fun t : ℝ ↦
          omegaAltForm decoupledQuadEntropy 0 (t • e0) (fun _ ↦ e1)) =
          fun t : ℝ ↦ 20 / (10 - 2 * t) ^ 2 := by
        ext t
        rw [omegaAltForm_apply, omegaOneForm_apply, Fin.sum_univ_two, omegaCoeff_self, zero_mul,
          zero_add, omegaCoeff_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
          ruppeinerMetric_decoupledQuadEntropy, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          beta_decoupledQuadEntropy_zero, beta_decoupledQuadEntropy_one]
        simp [e0, e1, Matrix.cons_val_zero]
        ring
      have hd_explicit : HasDerivAt (fun t : ℝ ↦ 20 / (10 - 2 * t) ^ 2) (2 / 25) 0 := by
        have hden : HasDerivAt (fun t : ℝ ↦ (10 - 2 * t) ^ 2) (-40) 0 := by
          have hlin : HasDerivAt (fun t : ℝ ↦ 10 - 2 * t) (-2) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_sub (10 : ℝ)
          convert hlin.pow 2 using 1
          ring
        convert (hasDerivAt_const (0 : ℝ) (20 : ℝ)).div hden (by norm_num) using 1
        norm_num
      change deriv (fun t : ℝ ↦ omegaAltForm decoupledQuadEntropy 0 (t • e0) (fun _ ↦ e1)) 0 = _
        at hcomp
      rw [hline_val, hd_explicit.deriv] at hcomp
      exact hcomp.symm
    intro hzero
    have heval : extDeriv (omegaAltForm decoupledQuadEntropy 0) 0 ![e0, e1] = 0 := by
      rw [hzero]; simp
    rw [hext, hterm1, hterm2, sub_zero] at heval
    norm_num at heval

/-- Case-2 refutation of `main.tex:79` and SM S3: a flat, decoupled concave entropy surface
can still exhibit both a non-zero closed-loop integral $\oint \omega_i \neq 0$ and a non-closed
connection form $d\omega_i \neq 0$. -/
theorem refute_loop_integral_zero_of_decoupled_flat :
    ¬ (∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (i : Fin 2),
        IsConcaveEntropyOn S Ω →
        (∀ q₁ ∈ Ω, ∀ q₂ ∈ Ω, ruppeinerMetric S q₁ = ruppeinerMetric S q₂) →
        (∀ q ∈ Ω, ∀ k l : Fin 2, k ≠ l → ruppeinerMetric S q k l = 0) →
        (∀ t : ℝ, γ t ∈ Ω) → γ a = γ b → Set.InjOn γ (Set.Ico a b) →
        (∀ t : ℝ, DifferentiableAt ℝ γ t) → Continuous (deriv γ) →
        (∫ t in a..b, omegaPullback S i γ t = 0) ∧
          (∀ q ∈ Ω, extDeriv (omegaAltForm S i) q = 0)) := by
  intro h
  obtain ⟨S, Ω, γ, hS, hdiag, hγΩ, hloop, hinj, hγd, hγc, hpos, _⟩ :=
    decoupled_flat_loop_witness
  have hres := h S Ω γ 0 (2 * Real.pi) 0 hS
    (fun q₁ hq₁ q₂ hq₂ ↦ by rw [hdiag q₁ hq₁, hdiag q₂ hq₂])
    (fun q hq k l hkl ↦ by rw [hdiag q hq, Matrix.diagonal_apply_ne _ hkl])
    hγΩ hloop hinj hγd hγc
  linarith [hres.1]

end

end

end Papers.arxiv_2605_15653
