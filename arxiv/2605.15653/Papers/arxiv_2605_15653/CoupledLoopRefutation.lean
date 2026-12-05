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

public import Papers.arxiv_2605_15653.DecoupledAndFlatRefutations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Coupled Entropy Surface with Vanishing Closed-Loop Holonomy

Constructs the three-channel coupled quadratic entropy surface `coupledThreeEntropy` with all
off-diagonal Ruppeiner entries equal to $-1/2 \neq 0$, yet along a nontrivial embedded closed
level-set circle $\gamma$, $\oint_\gamma \omega_i = 0$ for every channel `i` — providing the Case-2
refutation of `main.tex:79, 121, 157` and SM S3.

## Main declarations
- `Papers.arxiv_2605_15653.coupledThreeEntropy`,
  `Papers.arxiv_2605_15653.isConcaveEntropyOn_coupledThreeEntropy`: Coupled three-channel
  concave entropy surface on `Metric.ball 0 1` with $g_{ij} = -1/2 \neq 0$ ($i \neq j$).
- `Papers.arxiv_2605_15653.coupled_loop_integral_zero_witness`,
  `Papers.arxiv_2605_15653.refute_loop_integral_nonzero_of_coupled`: Case-2 refutation showing
  nonzero inter-channel coupling does not guarantee $\oint \omega_i \neq 0$.

## Source correspondence
- `main.tex:79, 121, 157`, SM S3: claim that inter-channel coupling ($g_{ij} \neq 0$) makes the
  holonomy $\oint \omega_i$ non-zero (refuted).
-/

namespace Papers.arxiv_2605_15653

public section

noncomputable section

open Matrix MeasureTheory
open scoped RealInnerProductSpace

/-- Three-channel coupled quadratic entropy surface
$S_3(q) = 10(q_0+q_1+q_2) - (q_0^2+q_1^2+q_2^2) + \frac{1}{2}(q_0 q_1 + q_1 q_2 + q_2 q_0)$
on `EuclideanSpace ℝ (Fin 3)` with all off-diagonal Ruppeiner entries equal to $-1/2 \neq 0$. -/
def coupledThreeEntropy (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  10 * (q 0 + q 1 + q 2) - ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) +
    (1 / 2 : ℝ) * (q 0 * q 1 + q 1 * q 2 + q 2 * q 0)

theorem coupledThreeEntropy_def (q : EuclideanSpace ℝ (Fin 3)) :
    coupledThreeEntropy q =
      10 * (q 0 + q 1 + q 2) - ((q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2) +
        (1 / 2 : ℝ) * (q 0 * q 1 + q 1 * q 2 + q 2 * q 0) := by
  rw [coupledThreeEntropy]

private lemma coupledThreeEntropy_hasFDerivAt (q : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt coupledThreeEntropy
      ((10 - 2 * q 0 + (1 / 2 : ℝ) * (q 1 + q 2)) •
          (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (10 - 2 * q 1 + (1 / 2 : ℝ) * (q 0 + q 2)) •
          (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        (10 - 2 * q 2 + (1 / 2 : ℝ) * (q 0 + q 1)) •
          (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) q := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) p2 q := by
    simpa [p2] using p2.hasFDerivAt
  have hlin := ((h0.add h1).add h2).const_mul 10
  have hsq := (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2))
  have hcross := (((h0.mul h1).add (h1.mul h2)).add (h2.mul h0)).const_mul (1 / 2 : ℝ)
  have hS := (hlin.sub hsq).add hcross
  have hS' : HasFDerivAt coupledThreeEntropy _ q :=
    hS.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      rw [coupledThreeEntropy_def]; simp)
  convert hS' using 1
  ext v
  simp [p0, p1, p2]
  ring

private lemma coupledThreeEntropy_contDiff : ContDiff ℝ 2 coupledThreeEntropy := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) := by
    simpa [p0] using p0.contDiff (𝕜 := ℝ) (n := 2)
  have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) := by
    simpa [p1] using p1.contDiff (𝕜 := ℝ) (n := 2)
  have hc2 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) := by
    simpa [p2] using p2.contDiff (𝕜 := ℝ) (n := 2)
  have hfun : coupledThreeEntropy = fun x : EuclideanSpace ℝ (Fin 3) ↦
      10 * (x 0 + x 1 + x 2) - ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) +
        (1 / 2 : ℝ) * (x 0 * x 1 + x 1 * x 2 + x 2 * x 0) := by
    ext x; rw [coupledThreeEntropy_def]
  rw [hfun]
  exact ((contDiff_const.mul ((hc0.add hc1).add hc2)).sub
    (((hc0.pow 2).add (hc1.pow 2)).add (hc2.pow 2))).add
    (contDiff_const.mul (((hc0.mul hc1).add (hc1.mul hc2)).add (hc2.mul hc0)))

@[simp]
theorem beta_coupledThreeEntropy_zero (q : EuclideanSpace ℝ (Fin 3)) :
    beta coupledThreeEntropy 0 q = 10 - 2 * q 0 + (1 / 2 : ℝ) * (q 1 + q 2) := by
  rw [beta_def, (coupledThreeEntropy_hasFDerivAt q).fderiv]
  simp

@[simp]
theorem beta_coupledThreeEntropy_one (q : EuclideanSpace ℝ (Fin 3)) :
    beta coupledThreeEntropy 1 q = 10 - 2 * q 1 + (1 / 2 : ℝ) * (q 0 + q 2) := by
  rw [beta_def, (coupledThreeEntropy_hasFDerivAt q).fderiv]
  simp

@[simp]
theorem beta_coupledThreeEntropy_two (q : EuclideanSpace ℝ (Fin 3)) :
    beta coupledThreeEntropy 2 q = 10 - 2 * q 2 + (1 / 2 : ℝ) * (q 0 + q 1) := by
  rw [beta_def, (coupledThreeEntropy_hasFDerivAt q).fderiv]
  simp

theorem ruppeinerMetric_coupledThreeEntropy (q : EuclideanSpace ℝ (Fin 3)) :
    ruppeinerMetric coupledThreeEntropy q =
      Matrix.of (fun i j : Fin 3 ↦ if i = j then (2 : ℝ) else -(1 / 2 : ℝ)) := by
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hfd : fderiv ℝ coupledThreeEntropy = fun x ↦
      (10 - 2 * x 0 + (1 / 2 : ℝ) * (x 1 + x 2)) • p0 +
        (10 - 2 * x 1 + (1 / 2 : ℝ) * (x 0 + x 2)) • p1 +
        (10 - 2 * x 2 + (1 / 2 : ℝ) * (x 0 + x 1)) • p2 := by
    ext x v
    rw [(coupledThreeEntropy_hasFDerivAt x).fderiv]
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) p2 q := by
    simpa [p2] using p2.hasFDerivAt
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
      10 - 2 * x 0 + (1 / 2 : ℝ) * (x 1 + x 2))
      ((-2 : ℝ) • p0 + (1 / 2 : ℝ) • p1 + (1 / 2 : ℝ) • p2) q := by
    convert (((hasFDerivAt_const (10 : ℝ) q).sub (hp0.const_mul 2)).add
      ((hp1.add hp2).const_mul (1 / 2 : ℝ))) using 1
    ext v; simp [sub_eq_add_neg]; ring
  have hf1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
      10 - 2 * x 1 + (1 / 2 : ℝ) * (x 0 + x 2))
      ((-2 : ℝ) • p1 + (1 / 2 : ℝ) • p0 + (1 / 2 : ℝ) • p2) q := by
    convert (((hasFDerivAt_const (10 : ℝ) q).sub (hp1.const_mul 2)).add
      ((hp0.add hp2).const_mul (1 / 2 : ℝ))) using 1
    ext v; simp [sub_eq_add_neg]; ring
  have hf2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦
      10 - 2 * x 2 + (1 / 2 : ℝ) * (x 0 + x 1))
      ((-2 : ℝ) • p2 + (1 / 2 : ℝ) • p0 + (1 / 2 : ℝ) • p1) q := by
    convert (((hasFDerivAt_const (10 : ℝ) q).sub (hp2.const_mul 2)).add
      ((hp0.add hp1).const_mul (1 / 2 : ℝ))) using 1
    ext v; simp [sub_eq_add_neg]; ring
  have hfd2 : HasFDerivAt (fderiv ℝ coupledThreeEntropy)
      (((-2 : ℝ) • p0 + (1 / 2 : ℝ) • p1 + (1 / 2 : ℝ) • p2).smulRight p0 +
        ((-2 : ℝ) • p1 + (1 / 2 : ℝ) • p0 + (1 / 2 : ℝ) • p2).smulRight p1 +
        ((-2 : ℝ) • p2 + (1 / 2 : ℝ) • p0 + (1 / 2 : ℝ) • p1).smulRight p2) q := by
    rw [hfd]
    exact ((hf0.smul_const p0).add (hf1.smul_const p1)).add (hf2.smul_const p2)
  ext i j
  rw [ruppeinerMetric_apply, hfd2.fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [p0, p1, p2, ContinuousLinearMap.smulRight_apply]

theorem isConcaveEntropyOn_coupledThreeEntropy :
    IsConcaveEntropyOn coupledThreeEntropy (Metric.ball 0 1) := by
  rw [isConcaveEntropyOn_iff]
  refine ⟨Metric.isOpen_ball, coupledThreeEntropy_contDiff.contDiffOn, fun q hq ↦ ⟨?_, ?_⟩⟩
  · have hnorm : ∀ k : Fin 3, |q k| < 1 := by
      intro k
      have h := PiLp.norm_apply_le (p := (2 : ENNReal)) q k
      rw [Real.norm_eq_abs] at h
      exact lt_of_le_of_lt h (by simpa [Metric.mem_ball, dist_zero_right] using hq)
    have hb0 := abs_lt.mp (hnorm 0)
    have hb1 := abs_lt.mp (hnorm 1)
    have hb2 := abs_lt.mp (hnorm 2)
    intro i
    fin_cases i <;> dsimp
    · rw [beta_coupledThreeEntropy_zero]; linarith [hb0.2, hb1.1, hb2.1]
    · rw [beta_coupledThreeEntropy_one]; linarith [hb1.2, hb0.1, hb2.1]
    · rw [beta_coupledThreeEntropy_two]; linarith [hb2.2, hb0.1, hb1.1]
  · rw [ruppeinerMetric_coupledThreeEntropy]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro x hx
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
      have hdot : star x ⬝ᵥ
          (Matrix.of (fun i j : Fin 3 ↦ if i = j then (2 : ℝ) else -(1 / 2 : ℝ)) *ᵥ x) =
          ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) +
            (1 / 2 : ℝ) * ((x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2 - x 0) ^ 2) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
        ring
      rw [hdot]
      rcases hne with h0 | h1 | h2
      · have := sq_pos_of_ne_zero h0; positivity
      · have := sq_pos_of_ne_zero h1; positivity
      · have := sq_pos_of_ne_zero h2; positivity

private def coupledCircleLoop (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let u : EuclideanSpace ℝ (Fin 3) :=
    (1 / Real.sqrt 2) • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)
  let v : EuclideanSpace ℝ (Fin 3) :=
    (1 / Real.sqrt 6) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 -
      (2 : ℝ) • EuclideanSpace.single 2 1)
  ((1 / 2 : ℝ) * Real.cos t) • u + ((1 / 2 : ℝ) * Real.sin t) • v

private lemma coupledCircleLoop_coords (t : ℝ) :
    coupledCircleLoop t 0 = (1 / 2 : ℝ) * Real.cos t / Real.sqrt 2 +
      (1 / 2 : ℝ) * Real.sin t / Real.sqrt 6 ∧
    coupledCircleLoop t 1 = -(1 / 2 : ℝ) * Real.cos t / Real.sqrt 2 +
      (1 / 2 : ℝ) * Real.sin t / Real.sqrt 6 ∧
    coupledCircleLoop t 2 = -(Real.sin t / Real.sqrt 6) := by
  simp only [coupledCircleLoop, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.single_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

private lemma coupledCircleLoop_hasDerivAt (t : ℝ) :
    HasDerivAt coupledCircleLoop
      ((-(1 / 2 : ℝ) * Real.sin t) •
          ((1 / Real.sqrt 2) • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)) +
        ((1 / 2 : ℝ) * Real.cos t) •
          ((1 / Real.sqrt 6) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 -
            (2 : ℝ) • EuclideanSpace.single 2 1))) t := by
  let u : EuclideanSpace ℝ (Fin 3) :=
    (1 / Real.sqrt 2) • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)
  let v : EuclideanSpace ℝ (Fin 3) :=
    (1 / Real.sqrt 6) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 -
      (2 : ℝ) • EuclideanSpace.single 2 1)
  have h0 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * Real.cos s) • u)
      ((-(1 / 2 : ℝ) * Real.sin t) • u) t := by
    convert (((Real.hasDerivAt_cos t).const_mul (1 / 2 : ℝ)).smul_const u) using 1
    ring_nf
  have h1 : HasDerivAt (fun s : ℝ ↦ ((1 / 2 : ℝ) * Real.sin s) • v)
      (((1 / 2 : ℝ) * Real.cos t) • v) t :=
    ((Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)).smul_const v
  exact h0.add h1

private lemma coupledCircleLoop_mem_ball (t : ℝ) :
    coupledCircleLoop t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  have ⟨hc0, hc1, hc2⟩ := coupledCircleLoop_coords t
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hnorm_sq : ‖coupledCircleLoop t‖ ^ 2 = 1 / 4 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, hc0, hc1, hc2]
    have h0 : (1 / 2 * Real.cos t / Real.sqrt 2 + 1 / 2 * Real.sin t / Real.sqrt 6) ^ 2 +
        (-(1 / 2) * Real.cos t / Real.sqrt 2 + 1 / 2 * Real.sin t / Real.sqrt 6) ^ 2 +
        (-(Real.sin t / Real.sqrt 6)) ^ 2 =
        (1 / 2 : ℝ) * (Real.cos t) ^ 2 / (Real.sqrt 2) ^ 2 +
          (3 / 2 : ℝ) * (Real.sin t) ^ 2 / (Real.sqrt 6) ^ 2 := by ring
    rw [h0, hsq2, hsq6]
    nlinarith [Real.cos_sq_add_sin_sq t]
  nlinarith [norm_nonneg (coupledCircleLoop t)]

private lemma coupledCircleLoop_entropy_eq (t : ℝ) :
    coupledThreeEntropy (coupledCircleLoop t) = -(5 / 16 : ℝ) := by
  rw [coupledThreeEntropy_def]
  have ⟨hc0, hc1, hc2⟩ := coupledCircleLoop_coords t
  rw [hc0, hc1, hc2]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsum_zero : (1 / 2 * Real.cos t / Real.sqrt 2 + 1 / 2 * Real.sin t / Real.sqrt 6) +
      (-(1 / 2) * Real.cos t / Real.sqrt 2 + 1 / 2 * Real.sin t / Real.sqrt 6) +
      -(Real.sin t / Real.sqrt 6) = 0 := by ring
  have hq_sq : (1 / 2 * Real.cos t / Real.sqrt 2 + 1 / 2 * Real.sin t / Real.sqrt 6) ^ 2 +
      (-(1 / 2) * Real.cos t / Real.sqrt 2 + 1 / 2 * Real.sin t / Real.sqrt 6) ^ 2 +
      (-(Real.sin t / Real.sqrt 6)) ^ 2 = 1 / 4 := by
    have h0 : (1 / 2 * Real.cos t / Real.sqrt 2 + 1 / 2 * Real.sin t / Real.sqrt 6) ^ 2 +
        (-(1 / 2) * Real.cos t / Real.sqrt 2 + 1 / 2 * Real.sin t / Real.sqrt 6) ^ 2 +
        (-(Real.sin t / Real.sqrt 6)) ^ 2 =
        (1 / 2 : ℝ) * (Real.cos t) ^ 2 / (Real.sqrt 2) ^ 2 +
          (3 / 2 : ℝ) * (Real.sin t) ^ 2 / (Real.sqrt 6) ^ 2 := by ring
    rw [h0, hsq2, hsq6]
    nlinarith [Real.cos_sq_add_sin_sq t]
  nlinarith [hsum_zero, hq_sq]

/-- Explicit witness to the failure of holonomy non-vanishing on a coupled concave entropy surface
(`main.tex:79, 121, 157`, SM S3): `coupledThreeEntropy` has nonzero off-diagonal coupling
`g_{ij} = -1/2 ≠ 0` everywhere on `Metric.ball 0 1`, yet along the embedded circle
`coupledCircleLoop` on the level set $S_3 = -5/16$, $\oint \omega_i = 0$ for all $i$. -/
theorem coupled_loop_integral_zero_witness :
    ∃ (S : EuclideanSpace ℝ (Fin 3) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
      (γ : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsConcaveEntropyOn S Ω ∧
      (∀ q ∈ Ω, ∀ i j : Fin 3, i ≠ j → ruppeinerMetric S q i j ≠ 0) ∧
      (∀ t : ℝ, γ t ∈ Ω) ∧
      γ 0 = γ (2 * Real.pi) ∧
      Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧
      (∀ t : ℝ, DifferentiableAt ℝ γ t) ∧
      Continuous (deriv γ) ∧
      (∀ t : ℝ, S (γ t) = -(5 / 16 : ℝ)) ∧
      (∀ i : Fin 3, ∫ t in (0 : ℝ)..(2 * Real.pi), omegaPullback S i γ t = 0) := by
  have hder_cont : Continuous (deriv coupledCircleLoop) := by
    have hder : deriv coupledCircleLoop = fun t : ℝ ↦
        (-(1 / 2 : ℝ) * Real.sin t) •
            ((1 / Real.sqrt 2) • (EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1)) +
          ((1 / 2 : ℝ) * Real.cos t) •
            ((1 / Real.sqrt 6) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 -
              (2 : ℝ) • EuclideanSpace.single 2 1)) := by
      funext t; exact (coupledCircleLoop_hasDerivAt t).deriv
    rw [hder]; continuity
  have hloop : coupledCircleLoop 0 = coupledCircleLoop (2 * Real.pi) := by
    ext j; fin_cases j <;> simp [coupledCircleLoop_coords]
  refine ⟨coupledThreeEntropy, Metric.ball 0 1, coupledCircleLoop,
    isConcaveEntropyOn_coupledThreeEntropy, ?_, coupledCircleLoop_mem_ball, hloop, ?_,
    fun t ↦ (coupledCircleLoop_hasDerivAt t).differentiableAt, hder_cont,
    coupledCircleLoop_entropy_eq, ?_⟩
  · intro q _ i j hij
    rw [ruppeinerMetric_coupledThreeEntropy]
    simp [hij]
  · intro s hs t ht hst
    apply injOn_cos_sin_Ico hs ht
    have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hst
    have h01 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 - v 1) hst
    have hs_c := coupledCircleLoop_coords s
    have ht_c := coupledCircleLoop_coords t
    rw [hs_c.2.2, ht_c.2.2] at h2
    rw [hs_c.1, hs_c.2.1, ht_c.1, ht_c.2.1] at h01
    have hsin : Real.sin s = Real.sin t := by
      have hsq6 : Real.sqrt 6 ≠ 0 := by positivity
      have hmul : Real.sin s * (Real.sqrt 6)⁻¹ = Real.sin t * (Real.sqrt 6)⁻¹ := by
        calc Real.sin s * (Real.sqrt 6)⁻¹
            = -(-(Real.sin s / Real.sqrt 6)) := by ring
          _ = -(-(Real.sin t / Real.sqrt 6)) := congr_arg Neg.neg h2
          _ = Real.sin t * (Real.sqrt 6)⁻¹ := by ring
      exact mul_right_cancel₀ (inv_ne_zero hsq6) hmul
    have hcos : Real.cos s = Real.cos t := by
      have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
      have hmul : Real.cos s * (Real.sqrt 2)⁻¹ = Real.cos t * (Real.sqrt 2)⁻¹ := by
        calc Real.cos s * (Real.sqrt 2)⁻¹
            = 1 / 2 * Real.cos s / Real.sqrt 2 + 1 / 2 * Real.sin s / Real.sqrt 6 -
                (-(1 / 2) * Real.cos s / Real.sqrt 2 + 1 / 2 * Real.sin s / Real.sqrt 6) := by
              ring
          _ = 1 / 2 * Real.cos t / Real.sqrt 2 + 1 / 2 * Real.sin t / Real.sqrt 6 -
                (-(1 / 2) * Real.cos t / Real.sqrt 2 + 1 / 2 * Real.sin t / Real.sqrt 6) := h01
          _ = Real.cos t * (Real.sqrt 2)⁻¹ := by ring
      exact mul_right_cancel₀ (inv_ne_zero hsq2) hmul
    exact Prod.ext hcos hsin
  · intro i
    have hcl := omegaPullback_closedLoop_eq
      isConcaveEntropyOn_coupledThreeEntropy.isOpen
      isConcaveEntropyOn_coupledThreeEntropy.contDiffOn
      (fun s _ ↦ (isConcaveEntropyOn_coupledThreeEntropy.beta_pos
        (coupledCircleLoop_mem_ball s) i).ne')
      (fun s _ ↦ coupledCircleLoop_mem_ball s)
      (fun s _ ↦ (coupledCircleLoop_hasDerivAt s).differentiableAt)
      hder_cont.continuousOn hloop (i := i)
    rw [hcl]
    have hderiv_S : ∀ s : ℝ, deriv (fun u ↦ coupledThreeEntropy (coupledCircleLoop u)) s = 0 := by
      intro s
      have hconst : (fun u ↦ coupledThreeEntropy (coupledCircleLoop u)) =
          fun _ ↦ -(5 / 16 : ℝ) := by
        ext u; exact coupledCircleLoop_entropy_eq u
      rw [hconst]; simp
    simp_rw [hderiv_S, mul_zero, intervalIntegral.integral_zero]

/-- Case-2 refutation of `main.tex:79, 121, 157` and SM S3: inter-channel coupling
($g_{ij} \neq 0$ for all $i \neq j$) does NOT guarantee $\oint_\gamma \omega_i \neq 0$ along an
embedded closed loop in $\Omega$ (even a level-set loop). -/
theorem refute_loop_integral_nonzero_of_coupled :
    ¬ (∀ (S : EuclideanSpace ℝ (Fin 3) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
        (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : ℝ),
        IsConcaveEntropyOn S Ω →
        (∀ q ∈ Ω, ∀ i j : Fin 3, i ≠ j → ruppeinerMetric S q i j ≠ 0) →
        (∀ t : ℝ, γ t ∈ Ω) → γ a = γ b → Set.InjOn γ (Set.Ico a b) →
        (∀ t : ℝ, DifferentiableAt ℝ γ t) → Continuous (deriv γ) →
        ∃ i : Fin 3, ∫ t in a..b, omegaPullback S i γ t ≠ 0) := by
  intro h
  obtain ⟨S, Ω, γ, hS, hcoup, hγΩ, hloop, hinj, hγd, hγc, _, hzero⟩ :=
    coupled_loop_integral_zero_witness
  obtain ⟨i, hi⟩ := h S Ω γ 0 (2 * Real.pi) hS hcoup hγΩ hloop hinj hγd hγc
  exact hi (hzero i)

end

end

end Papers.arxiv_2605_15653
