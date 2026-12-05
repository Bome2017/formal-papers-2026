module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew X. Burns, Jiaming Liang, "Improved
   Analysis of Restarted Accelerated Gradient and Augmented Lagrangian Methods via Inexact
   Proximal Point Frameworks", arXiv:2602.17878v1, https://arxiv.org/abs/2602.17878. Original
   paper copyright (c) 2026 Matthew X. Burns, Jiaming Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrongConvexComposite

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Fast Lower Oracle Approximation (FLOrA) Framework: Scalars and Trajectories

Scalar acceleration sequences, absolute-error series bounds, and step/prefix/trajectory relations
for the accelerated inexact proximal point framework (FLOrA) on real inner product spaces, proved
under standard Lean axioms:

1. **Acceleration scalar sequences and absolute-error series**: step weights `floraBStep`,
   cumulative weights `floraBCum`, strong-convexity multipliers `floraTau`, quadratic and
   exponential growth bounds, monotonicity and continuity in the strong-convexity modulus,
   summability and explicit upper bound for `floraConstC`, and exact representation of the
   accumulated tolerance sequence `floraDelta`.
2. **FLOrA step, finite prefix, and infinite trajectory**: momentum center `floraTildeX`, auxiliary
   subgradients `floraHatU` and `floraU`, momentum update `floraNextX`, single-step relation
   `IsFloraStep`, finite `K`-step prefix `IsFloraPrefix` (supporting outer loops with finite
   stopping rules), and infinite trajectory `IsFloraTrajectory`.

## Main declarations

- **Scalar sequences and accumulated error**:
  `floraBCum`, `floraTau`, `floraBStep`, `floraBStep_sq`, `floraTau_eq`, `floraBCum_ge_quad`,
  `floraBCum_ge_exp`, `floraBCum_ge_max`, `floraBCum_mono_mu`, `continuous_floraBCum_left`,
  `floraConstC`, `summable_floraBCum_mul_pow`, `floraConstC_le`, `continuousOn_floraConstC_left`,
  `floraDelta`, `floraDelta_eq_sum`, `floraDelta_le`.
- **FLOrA step, prefix, and trajectory**:
  `floraTildeX`, `floraHatU`, `floraU`, `floraNextX`, `IsFloraStep`,
  `IsFloraStep.floraHatU_mem_subdifferential`, `IsFloraStep.floraU_mem_subdifferential`,
  `IsFloraPrefix`, `IsFloraTrajectory`, `IsFloraTrajectory.isFloraPrefix`.

## Source correspondence

Read against `arXiv:2602.17878v1` (`cleaned_arxiv_2.19.26.tex`):

- Subsection 4.2:
  `floraBCum`, `floraTau`, `floraBStep`, `floraTildeX`, `floraHatU`, `floraU`, `floraNextX`,
  `IsFloraStep`, `IsFloraPrefix`, `IsFloraTrajectory`.
- Appendix C.2:
  `floraBStep_sq`, `floraTau_eq`, `floraBCum_ge_quad`, `floraBCum_ge_exp`, `floraBCum_ge_max`,
  `floraConstC`, `summable_floraBCum_mul_pow`, `floraConstC_le`, `floraDelta`,
  `floraDelta_eq_sum`, `floraDelta_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology Optimization Optimization.ProxMoreau
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_17878

/-! ### 1. Scalar sequences and accumulated tolerance bounds -/

section FloraScalars

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hprod : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
  calc a + b = Real.sqrt a ^ 2 + Real.sqrt b ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by linarith

private def floraScalarPair (μ_F lam_F : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 =>
    let p := floraScalarPair μ_F lam_F k
    let B_k := p.1
    let τ_k := p.2
    let b_k := (lam_F * τ_k + Real.sqrt (lam_F ^ 2 * τ_k ^ 2 + 4 * lam_F * τ_k * B_k)) / 2
    (B_k + b_k, τ_k + b_k * μ_F)

/-- Cumulative acceleration weight `B_k` in the FLOrA framework (`B_0 = 0`,
`B_{k + 1} = B_k + b_k`). -/
def floraBCum (μ_F lam_F : ℝ) (k : ℕ) : ℝ :=
  (floraScalarPair μ_F lam_F k).1

/-- Strong-convexity momentum multiplier `τ_k` in the FLOrA framework (`τ_0 = 1`,
`τ_{k + 1} = τ_k + b_k * μ_F`). -/
def floraTau (μ_F lam_F : ℝ) (k : ℕ) : ℝ :=
  (floraScalarPair μ_F lam_F k).2

/-- Step weight `b_k = (lam_F * τ_k + √(lam_F ^ 2 * τ_k ^ 2 + 4 * lam_F * τ_k * B_k)) / 2` in the
FLOrA framework. -/
def floraBStep (μ_F lam_F : ℝ) (k : ℕ) : ℝ :=
  (lam_F * floraTau μ_F lam_F k +
    Real.sqrt (lam_F ^ 2 * (floraTau μ_F lam_F k) ^ 2 +
      4 * lam_F * floraTau μ_F lam_F k * floraBCum μ_F lam_F k)) / 2

/-- Definitional formula for `floraBStep`. -/
theorem floraBStep_def (μ_F lam_F : ℝ) (k : ℕ) :
    floraBStep μ_F lam_F k =
      (lam_F * floraTau μ_F lam_F k +
        Real.sqrt (lam_F ^ 2 * (floraTau μ_F lam_F k) ^ 2 +
          4 * lam_F * floraTau μ_F lam_F k * floraBCum μ_F lam_F k)) / 2 := by
  rfl

@[simp, grind =]
theorem floraBCum_zero (μ_F lam_F : ℝ) : floraBCum μ_F lam_F 0 = 0 := by
  rfl

@[simp, grind =]
theorem floraTau_zero (μ_F lam_F : ℝ) : floraTau μ_F lam_F 0 = 1 := by
  rfl

@[simp, grind =]
theorem floraBCum_succ (μ_F lam_F : ℝ) (k : ℕ) :
    floraBCum μ_F lam_F (k + 1) = floraBCum μ_F lam_F k + floraBStep μ_F lam_F k := by
  rfl

@[simp, grind =]
theorem floraTau_succ (μ_F lam_F : ℝ) (k : ℕ) :
    floraTau μ_F lam_F (k + 1) = floraTau μ_F lam_F k + floraBStep μ_F lam_F k * μ_F := by
  rfl

/-- Difference identity `floraBStep μ_F lam_F k = floraBCum μ_F lam_F (k + 1) - floraBCum ... k`. -/
theorem floraBStep_eq (μ_F lam_F : ℝ) (k : ℕ) :
    floraBStep μ_F lam_F k = floraBCum μ_F lam_F (k + 1) - floraBCum μ_F lam_F k := by
  rw [floraBCum_succ]; ring

/-- Closed-form affine relation `τ_k = 1 + μ_F * B_k` between `floraTau` and `floraBCum`. -/
theorem floraTau_eq (μ_F lam_F : ℝ) (k : ℕ) :
    floraTau μ_F lam_F k = 1 + μ_F * floraBCum μ_F lam_F k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [floraTau_succ, floraBCum_succ, ih]
    ring

/-- At `k = 0`, `floraBStep μ_F lam_F 0 = lam_F` whenever `0 ≤ lam_F`. -/
theorem floraBStep_zero {lam_F : ℝ} (hlam : 0 ≤ lam_F) (μ_F : ℝ) :
    floraBStep μ_F lam_F 0 = lam_F := by
  rw [floraBStep_def, floraTau_zero, floraBCum_zero]
  simp only [mul_one, one_pow, mul_zero, add_zero, Real.sqrt_sq hlam]
  ring

/-- At `k = 1`, `floraBCum μ_F lam_F 1 = lam_F` whenever `0 ≤ lam_F`. -/
theorem floraBCum_one {lam_F : ℝ} (hlam : 0 ≤ lam_F) (μ_F : ℝ) :
    floraBCum μ_F lam_F 1 = lam_F := by
  rw [floraBCum_succ, floraBCum_zero, zero_add, floraBStep_zero hlam]

private lemma floraBCum_nonneg_and_tau_ge_one {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) :
    ∀ k : ℕ, 0 ≤ floraBCum μ_F lam_F k ∧ 1 ≤ floraTau μ_F lam_F k
  | 0 => ⟨by simp, by simp⟩
  | k + 1 => by
    obtain ⟨hB, hτ⟩ := floraBCum_nonneg_and_tau_ge_one hμ hlam k
    have hτ_pos : 0 < floraTau μ_F lam_F k := lt_of_lt_of_le zero_lt_one hτ
    have hb : 0 < floraBStep μ_F lam_F k := by
      rw [floraBStep_def]
      have h1 : 0 < lam_F * floraTau μ_F lam_F k := mul_pos hlam hτ_pos
      have h2 := Real.sqrt_nonneg
        (lam_F ^ 2 * (floraTau μ_F lam_F k) ^ 2 +
          4 * lam_F * floraTau μ_F lam_F k * floraBCum μ_F lam_F k)
      linarith
    exact ⟨by rw [floraBCum_succ]; linarith,
      by rw [floraTau_succ]; nlinarith [mul_nonneg hb.le hμ]⟩

/-- Nonnegativity `0 ≤ floraBCum μ_F lam_F k` when `0 ≤ μ_F` and `0 < lam_F`. -/
theorem floraBCum_nonneg {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (k : ℕ) :
    0 ≤ floraBCum μ_F lam_F k :=
  (floraBCum_nonneg_and_tau_ge_one hμ hlam k).1

/-- Lower bound `1 ≤ floraTau μ_F lam_F k` when `0 ≤ μ_F` and `0 < lam_F`. -/
theorem floraTau_ge_one {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (k : ℕ) :
    1 ≤ floraTau μ_F lam_F k :=
  (floraBCum_nonneg_and_tau_ge_one hμ hlam k).2

/-- Strict positivity `0 < floraTau μ_F lam_F k` when `0 ≤ μ_F` and `0 < lam_F`. -/
theorem floraTau_pos {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (k : ℕ) :
    0 < floraTau μ_F lam_F k :=
  lt_of_lt_of_le zero_lt_one (floraTau_ge_one hμ hlam k)

/-- Strict positivity `0 < floraBStep μ_F lam_F k` when `0 ≤ μ_F` and `0 < lam_F`. -/
theorem floraBStep_pos {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (k : ℕ) :
    0 < floraBStep μ_F lam_F k := by
  rw [floraBStep_def]
  have h1 : 0 < lam_F * floraTau μ_F lam_F k := mul_pos hlam (floraTau_pos hμ hlam k)
  have h2 := Real.sqrt_nonneg
    (lam_F ^ 2 * (floraTau μ_F lam_F k) ^ 2 +
      4 * lam_F * floraTau μ_F lam_F k * floraBCum μ_F lam_F k)
  linarith

/-- Strict positivity `0 < floraBCum μ_F lam_F (k + 1)` when `0 ≤ μ_F` and `0 < lam_F`. -/
theorem floraBCum_succ_pos {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (k : ℕ) :
    0 < floraBCum μ_F lam_F (k + 1) := by
  rw [floraBCum_succ]
  linarith [floraBCum_nonneg hμ hlam k, floraBStep_pos hμ hlam k]

/-- Strict monotonicity of `k ↦ floraBCum μ_F lam_F k` when `0 ≤ μ_F` and `0 < lam_F`. -/
theorem floraBCum_strictMono {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) :
    StrictMono (floraBCum μ_F lam_F) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [floraBCum_succ]; linarith [floraBStep_pos hμ hlam k]

/-- Monotonicity of `k ↦ floraBCum μ_F lam_F k` when `0 ≤ μ_F` and `0 < lam_F`. -/
theorem floraBCum_mono {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) :
    Monotone (floraBCum μ_F lam_F) :=
  (floraBCum_strictMono hμ hlam).monotone

/-- Quadratic identity `b_k ^ 2 = τ_k * lam_F * B_{k + 1}` for the FLOrA step weights. -/
theorem floraBStep_sq {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (k : ℕ) :
    (floraBStep μ_F lam_F k) ^ 2 =
      floraTau μ_F lam_F k * lam_F * floraBCum μ_F lam_F (k + 1) := by
  set τ_k := floraTau μ_F lam_F k
  set B_k := floraBCum μ_F lam_F k
  set b_k := floraBStep μ_F lam_F k
  have hτ : 0 < τ_k := floraTau_pos hμ hlam k
  have hB : 0 ≤ B_k := floraBCum_nonneg hμ hlam k
  have hrad_nn : 0 ≤ lam_F ^ 2 * τ_k ^ 2 + 4 * lam_F * τ_k * B_k := by positivity
  have h2b : 2 * b_k - lam_F * τ_k = Real.sqrt (lam_F ^ 2 * τ_k ^ 2 + 4 * lam_F * τ_k * B_k) := by
    dsimp only [b_k]; rw [floraBStep_def]; ring
  have hsq : (2 * b_k - lam_F * τ_k) ^ 2 = lam_F ^ 2 * τ_k ^ 2 + 4 * lam_F * τ_k * B_k := by
    rw [h2b, Real.sq_sqrt hrad_nn]
  rw [floraBCum_succ]
  change b_k ^ 2 = τ_k * lam_F * (B_k + b_k)
  linarith

/-- Quadratic lower bound `lam_F * ((k + 1) ^ 2 / 4) ≤ B_{k + 1}` when `0 ≤ μ_F` and `0 < lam_F`.
-/
theorem floraBCum_ge_quad {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (k : ℕ) :
    lam_F * (((k : ℝ) + 1) ^ 2 / 4) ≤ floraBCum μ_F lam_F (k + 1) := by
  induction k with
  | zero =>
    rw [floraBCum_one hlam.le]
    norm_num
    linarith
  | succ k ih =>
    have hτ : 1 ≤ floraTau μ_F lam_F (k + 1) := floraTau_ge_one hμ hlam (k + 1)
    have hlam_τ : lam_F ≤ lam_F * floraTau μ_F lam_F (k + 1) := le_mul_of_one_le_right hlam.le hτ
    have hk1_nn : 0 ≤ lam_F * ((k : ℝ) + 1) := by positivity
    have hrad : (lam_F * ((k : ℝ) + 1)) ^ 2 ≤
        lam_F ^ 2 * (floraTau μ_F lam_F (k + 1)) ^ 2 +
          4 * lam_F * floraTau μ_F lam_F (k + 1) * floraBCum μ_F lam_F (k + 1) := by
      have hB_nn : 0 ≤ floraBCum μ_F lam_F (k + 1) := floraBCum_nonneg hμ hlam (k + 1)
      have h1 : 4 * lam_F * (lam_F * (((k : ℝ) + 1) ^ 2 / 4)) ≤
          4 * lam_F * floraTau μ_F lam_F (k + 1) * floraBCum μ_F lam_F (k + 1) := by
        calc 4 * lam_F * (lam_F * (((k : ℝ) + 1) ^ 2 / 4))
            ≤ 4 * lam_F * floraBCum μ_F lam_F (k + 1) := by nlinarith
          _ ≤ 4 * (lam_F * floraTau μ_F lam_F (k + 1)) * floraBCum μ_F lam_F (k + 1) :=
              mul_le_mul_of_nonneg_right (by linarith) hB_nn
          _ = 4 * lam_F * floraTau μ_F lam_F (k + 1) * floraBCum μ_F lam_F (k + 1) := by ring
      have hsq_nn : 0 ≤ lam_F ^ 2 * (floraTau μ_F lam_F (k + 1)) ^ 2 := by positivity
      nlinarith
    have hsqrt : lam_F * ((k : ℝ) + 1) ≤
        Real.sqrt (lam_F ^ 2 * (floraTau μ_F lam_F (k + 1)) ^ 2 +
          4 * lam_F * floraTau μ_F lam_F (k + 1) * floraBCum μ_F lam_F (k + 1)) := by
      rw [← Real.sqrt_sq hk1_nn]
      exact Real.sqrt_le_sqrt hrad
    have hb : lam_F * (((k : ℝ) + 2) / 2) ≤ floraBStep μ_F lam_F (k + 1) := by
      rw [floraBStep_def]
      linarith
    rw [floraBCum_succ, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Exponential lower bound `lam_F * (1 + √(lam_F * μ_F) / 2) ^ (2 * k) ≤ B_{k + 1}` when
`0 ≤ μ_F` and `0 < lam_F`. -/
theorem floraBCum_ge_exp {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (k : ℕ) :
    lam_F * (1 + Real.sqrt (lam_F * μ_F) / 2) ^ (2 * k) ≤ floraBCum μ_F lam_F (k + 1) := by
  set s := Real.sqrt (lam_F * μ_F)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = lam_F * μ_F := Real.sq_sqrt (mul_nonneg hlam.le hμ)
  induction k with
  | zero =>
    rw [mul_zero, pow_zero, mul_one, floraBCum_one hlam.le]
  | succ k ih =>
    set B := floraBCum μ_F lam_F (k + 1)
    have hB_nn : 0 ≤ B := floraBCum_nonneg hμ hlam (k + 1)
    have hτ_ge : μ_F * B ≤ floraTau μ_F lam_F (k + 1) := by
      rw [floraTau_eq]; linarith
    have hlam_τ : s ^ 2 * B ≤ lam_F * floraTau μ_F lam_F (k + 1) := by
      calc s ^ 2 * B = lam_F * (μ_F * B) := by rw [hs_sq]; ring
        _ ≤ lam_F * floraTau μ_F lam_F (k + 1) := mul_le_mul_of_nonneg_left hτ_ge hlam.le
    have h2sB_nn : 0 ≤ 2 * s * B := by positivity
    have hrad : (2 * s * B) ^ 2 ≤
        lam_F ^ 2 * (floraTau μ_F lam_F (k + 1)) ^ 2 +
          4 * lam_F * floraTau μ_F lam_F (k + 1) * B := by
      have hsq_nn : 0 ≤ lam_F ^ 2 * (floraTau μ_F lam_F (k + 1)) ^ 2 := by positivity
      have hmul : 4 * (s ^ 2 * B) * B ≤ 4 * (lam_F * floraTau μ_F lam_F (k + 1)) * B :=
        mul_le_mul_of_nonneg_right (by linarith) hB_nn
      nlinarith
    have hsqrt : 2 * s * B ≤
        Real.sqrt (lam_F ^ 2 * (floraTau μ_F lam_F (k + 1)) ^ 2 +
          4 * lam_F * floraTau μ_F lam_F (k + 1) * B) := by
      rw [← Real.sqrt_sq h2sB_nn]
      exact Real.sqrt_le_sqrt hrad
    have hb : (s + s ^ 2 / 2) * B ≤ floraBStep μ_F lam_F (k + 1) := by
      rw [floraBStep_def]; linarith
    have hstep_growth : (1 + s / 2) ^ 2 * B ≤ floraBCum μ_F lam_F (k + 2) := by
      rw [floraBCum_succ]
      change (1 + s / 2) ^ 2 * B ≤ B + floraBStep μ_F lam_F (k + 1)
      nlinarith [sq_nonneg s]
    calc lam_F * (1 + s / 2) ^ (2 * (k + 1))
        = (1 + s / 2) ^ 2 * (lam_F * (1 + s / 2) ^ (2 * k)) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      _ ≤ (1 + s / 2) ^ 2 * B := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ ≤ floraBCum μ_F lam_F (k + 2) := hstep_growth

/-- Combined quadratic and exponential lower bound on `floraBCum μ_F lam_F (k + 1)`. -/
theorem floraBCum_ge_max {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (k : ℕ) :
    lam_F * max (((k : ℝ) + 1) ^ 2 / 4)
        ((1 + Real.sqrt (lam_F * μ_F) / 2) ^ (2 * k)) ≤
      floraBCum μ_F lam_F (k + 1) := by
  rw [mul_max_of_nonneg _ _ hlam.le]
  exact max_le (floraBCum_ge_quad hμ hlam k) (floraBCum_ge_exp hμ hlam k)

/-- Infinite series constant `C_F = ∑' i : ℕ, B_{i + 1} * α_F ^ i` governing accumulated absolute
inexactness in the FLOrA framework. -/
def floraConstC (μ_F lam_F α_F : ℝ) : ℝ :=
  ∑' i : ℕ, floraBCum μ_F lam_F (i + 1) * α_F ^ i

/-- Definitional formula for `floraConstC`. -/
theorem floraConstC_def (μ_F lam_F α_F : ℝ) :
    floraConstC μ_F lam_F α_F = ∑' i : ℕ, floraBCum μ_F lam_F (i + 1) * α_F ^ i := by
  rfl

/-- At `α_F = 0`, `floraConstC μ_F lam_F 0 = floraBCum μ_F lam_F 1`. -/
theorem floraConstC_zero_right (μ_F lam_F : ℝ) :
    floraConstC μ_F lam_F 0 = floraBCum μ_F lam_F 1 := by
  rw [floraConstC_def, tsum_eq_single 0]
  · simp
  · intro i hi; simp [zero_pow hi]

private lemma sqrt_floraBCum_succ_le {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (k : ℕ) :
    Real.sqrt (floraBCum μ_F lam_F (k + 1)) ≤
      (1 + Real.sqrt (lam_F * μ_F)) * Real.sqrt (floraBCum μ_F lam_F k) + Real.sqrt lam_F := by
  set B_k := floraBCum μ_F lam_F k
  set τ_k := floraTau μ_F lam_F k
  have hB : 0 ≤ B_k := floraBCum_nonneg hμ hlam k
  have hτ : 0 < τ_k := floraTau_pos hμ hlam k
  have hX : 0 ≤ lam_F * τ_k := mul_nonneg hlam.le hτ.le
  have hY : 0 ≤ lam_F * τ_k * B_k := mul_nonneg hX hB
  have hrad_le : Real.sqrt ((lam_F * τ_k) ^ 2 + 4 * (lam_F * τ_k * B_k)) ≤
      lam_F * τ_k + 2 * Real.sqrt (lam_F * τ_k * B_k) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hprod : 0 ≤ lam_F * τ_k * Real.sqrt (lam_F * τ_k * B_k) := by positivity
    calc (lam_F * τ_k) ^ 2 + 4 * (lam_F * τ_k * B_k)
        = (lam_F * τ_k) ^ 2 + 4 * (Real.sqrt (lam_F * τ_k * B_k)) ^ 2 := by
            rw [Real.sq_sqrt hY]
      _ ≤ (lam_F * τ_k + 2 * Real.sqrt (lam_F * τ_k * B_k)) ^ 2 := by linarith
  have hb_le : floraBStep μ_F lam_F k ≤ lam_F * τ_k + Real.sqrt (lam_F * τ_k * B_k) := by
    rw [floraBStep_def]
    have hrew : lam_F ^ 2 * τ_k ^ 2 + 4 * lam_F * τ_k * B_k =
        (lam_F * τ_k) ^ 2 + 4 * (lam_F * τ_k * B_k) := by ring
    change (lam_F * τ_k + Real.sqrt (lam_F ^ 2 * τ_k ^ 2 + 4 * lam_F * τ_k * B_k)) / 2 ≤ _
    rw [hrew]
    linarith
  have hB_next_le :
      floraBCum μ_F lam_F (k + 1) ≤ (Real.sqrt B_k + Real.sqrt (lam_F * τ_k)) ^ 2 := by
    rw [floraBCum_succ]
    change B_k + floraBStep μ_F lam_F k ≤ _
    have hmul_sqrt : Real.sqrt (lam_F * τ_k * B_k) = Real.sqrt (lam_F * τ_k) * Real.sqrt B_k :=
      Real.sqrt_mul hX B_k
    have hprod_nn : 0 ≤ Real.sqrt (lam_F * τ_k) * Real.sqrt B_k := by positivity
    calc B_k + floraBStep μ_F lam_F k
        ≤ B_k + lam_F * τ_k + Real.sqrt (lam_F * τ_k) * Real.sqrt B_k := by
            linarith [hb_le, hmul_sqrt]
      _ = (Real.sqrt B_k) ^ 2 + (Real.sqrt (lam_F * τ_k)) ^ 2 +
            Real.sqrt (lam_F * τ_k) * Real.sqrt B_k := by rw [Real.sq_sqrt hB, Real.sq_sqrt hX]
      _ ≤ (Real.sqrt B_k + Real.sqrt (lam_F * τ_k)) ^ 2 := by linarith
  have hsqrt_step : Real.sqrt (floraBCum μ_F lam_F (k + 1)) ≤
      Real.sqrt B_k + Real.sqrt (lam_F * τ_k) := by
    refine (Real.sqrt_le_sqrt hB_next_le).trans_eq (Real.sqrt_sq ?_)
    positivity
  have hτ_split : lam_F * τ_k = lam_F + (lam_F * μ_F) * B_k := by
    dsimp only [τ_k, B_k]; rw [floraTau_eq]; ring
  have hsqrt_τ : Real.sqrt (lam_F * τ_k) ≤
      Real.sqrt lam_F + Real.sqrt (lam_F * μ_F) * Real.sqrt B_k := by
    rw [hτ_split]
    exact (sqrt_add_le hlam.le (by positivity)).trans_eq
      (by rw [Real.sqrt_mul (mul_nonneg hlam.le hμ)])
  linarith

private lemma sum_sq_le_sq_sum {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (N : ℕ) :
    (∑ k ∈ Finset.range N, (u k) ^ 2) ≤ (∑ k ∈ Finset.range N, u k) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, u k := Finset.sum_nonneg fun k _ ↦ hu k
    have hprod_nn : 0 ≤ (∑ k ∈ Finset.range N, u k) * u N := mul_nonneg hsum_nn (hu N)
    nlinarith

private lemma sum_floraBCum_mul_pow_le_bound {μ_F lam_F α_F : ℝ}
    (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (hα : 0 ≤ α_F)
    (hα_lt : α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2) (N : ℕ) :
    (∑ i ∈ Finset.range N, floraBCum μ_F lam_F (i + 1) * α_F ^ i) ≤
      lam_F / (1 - Real.sqrt α_F * (1 + Real.sqrt (lam_F * μ_F))) ^ 4 := by
  set s := Real.sqrt (lam_F * μ_F)
  set r := Real.sqrt α_F
  set β := r * (1 + s)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have h1s_pos : 0 < 1 + s := by linarith
  have hinv_nn : 0 ≤ (1 + s)⁻¹ := inv_nonneg.2 h1s_pos.le
  have hr_lt_inv : r < (1 + s)⁻¹ := by
    rw [← Real.sqrt_sq hinv_nn]
    exact Real.sqrt_lt_sqrt hα hα_lt
  have hβ_lt_one : β < 1 := by
    dsimp only [β]
    exact (mul_lt_mul_of_pos_right hr_lt_inv h1s_pos).trans_eq (inv_mul_cancel₀ h1s_pos.ne')
  have hβ_nn : 0 ≤ β := by positivity
  have hr_le_β : r ≤ β := by dsimp only [β]; nlinarith
  have hr_lt_one : r < 1 := hr_le_β.trans_lt hβ_lt_one
  have h1r_pos : 0 < 1 - r := sub_pos.2 hr_lt_one
  have h1β_pos : 0 < 1 - β := sub_pos.2 hβ_lt_one
  let u : ℕ → ℝ := fun k ↦ Real.sqrt (floraBCum μ_F lam_F (k + 1)) * r ^ k
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hr_nn k)
  have hu0 : u 0 = Real.sqrt lam_F := by
    simp only [u, zero_add, pow_zero, mul_one, floraBCum_one hlam.le]
  have hu_step : ∀ k, u (k + 1) ≤ β * u k + Real.sqrt lam_F * r ^ (k + 1) := fun k ↦ by
    dsimp only [u, β]
    have hrec := mul_le_mul_of_nonneg_right (sqrt_floraBCum_succ_le hμ hlam (k + 1))
      (pow_nonneg hr_nn (k + 1))
    calc Real.sqrt (floraBCum μ_F lam_F (k + 2)) * r ^ (k + 1)
        ≤ ((1 + s) * Real.sqrt (floraBCum μ_F lam_F (k + 1)) + Real.sqrt lam_F) * r ^ (k + 1) :=
            hrec
      _ = r * (1 + s) * (Real.sqrt (floraBCum μ_F lam_F (k + 1)) * r ^ k) +
            Real.sqrt lam_F * r ^ (k + 1) := by rw [pow_succ]; ring
  have hsum_rec : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), u k) ≤
        β * (∑ k ∈ Finset.range m, u k) +
          Real.sqrt lam_F * (∑ k ∈ Finset.range (m + 1), r ^ k) := by
    intro m
    induction m with
    | zero => simp [hu0]
    | succ m ih =>
      have hstep := hu_step m
      have h1 : ∑ k ∈ Finset.range (m + 2), u k =
          (∑ k ∈ Finset.range (m + 1), u k) + u (m + 1) := Finset.sum_range_succ _ (m + 1)
      have h2 : ∑ k ∈ Finset.range (m + 1), u k =
          (∑ k ∈ Finset.range m, u k) + u m := Finset.sum_range_succ _ m
      have h3 : ∑ k ∈ Finset.range (m + 2), r ^ k =
          (∑ k ∈ Finset.range (m + 1), r ^ k) + r ^ (m + 1) := Finset.sum_range_succ _ (m + 1)
      rw [h1, h3]
      nlinarith
  have hgeom_eq : ∀ m : ℕ, (1 - r) * (∑ k ∈ Finset.range m, r ^ k) = 1 - r ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hgeom_le : ∀ m : ℕ, (∑ k ∈ Finset.range m, r ^ k) ≤ 1 / (1 - r) := fun m ↦ by
    rw [le_div_iff₀ h1r_pos, mul_comm, hgeom_eq m]
    linarith [pow_nonneg hr_nn m]
  have hsum_u_le : (∑ k ∈ Finset.range N, u k) ≤ Real.sqrt lam_F / ((1 - r) * (1 - β)) := by
    rcases N with _ | m
    · simp only [Finset.range_zero, Finset.sum_empty]; positivity
    · have hrec := hsum_rec m
      have hsub_sum : β * (∑ k ∈ Finset.range m, u k) ≤ β * (∑ k ∈ Finset.range (m + 1), u k) := by
        rw [Finset.sum_range_succ]
        nlinarith [hu_nn m]
      have h1β_mul : (1 - β) * (∑ k ∈ Finset.range (m + 1), u k) ≤ Real.sqrt lam_F / (1 - r) := by
        have hg := mul_le_mul_of_nonneg_left (hgeom_le (m + 1)) (Real.sqrt_nonneg lam_F)
        rw [mul_one_div] at hg
        linarith
      rw [le_div_iff₀ (mul_pos h1r_pos h1β_pos)]
      calc (∑ k ∈ Finset.range (m + 1), u k) * ((1 - r) * (1 - β))
          = ((1 - β) * (∑ k ∈ Finset.range (m + 1), u k)) * (1 - r) := by ring
        _ ≤ (Real.sqrt lam_F / (1 - r)) * (1 - r) := mul_le_mul_of_nonneg_right h1β_mul h1r_pos.le
        _ = Real.sqrt lam_F := div_mul_cancel₀ _ h1r_pos.ne'
  have hu_sq : ∀ k, (u k) ^ 2 = floraBCum μ_F lam_F (k + 1) * α_F ^ k := fun k ↦ by
    dsimp only [u]
    rw [mul_pow, Real.sq_sqrt (floraBCum_nonneg hμ hlam (k + 1)), ← pow_mul, mul_comm k 2,
      pow_mul, Real.sq_sqrt hα]
  have hsum_sq : (∑ i ∈ Finset.range N, floraBCum μ_F lam_F (i + 1) * α_F ^ i) ≤
      (Real.sqrt lam_F / ((1 - r) * (1 - β))) ^ 2 := by
    calc (∑ i ∈ Finset.range N, floraBCum μ_F lam_F (i + 1) * α_F ^ i)
        = ∑ i ∈ Finset.range N, (u i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ (hu_sq i).symm
      _ ≤ (∑ i ∈ Finset.range N, u i) ^ 2 := sum_sq_le_sq_sum hu_nn N
      _ ≤ (Real.sqrt lam_F / ((1 - r) * (1 - β))) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hu_nn i) hsum_u_le 2
  refine hsum_sq.trans ?_
  rw [div_pow, Real.sq_sqrt hlam.le, mul_pow]
  have h1β_le_1r : 1 - β ≤ 1 - r := by linarith
  have hpow_le : (1 - β) ^ 4 ≤ (1 - r) ^ 2 * (1 - β) ^ 2 := by
    have hsq_le : (1 - β) ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ h1β_pos.le h1β_le_1r 2
    calc (1 - β) ^ 4 = (1 - β) ^ 2 * (1 - β) ^ 2 := by ring
      _ ≤ (1 - r) ^ 2 * (1 - β) ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  exact div_le_div_of_nonneg_left hlam.le (pow_pos h1β_pos 4) hpow_le

/-- Monotonicity of `floraBCum` in the strong-convexity parameter `μ_F` on `[0, ∞)` when
`0 < lam_F`. -/
theorem floraBCum_mono_mu {μ₁ μ₂ lam_F : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂) (hlam : 0 < lam_F) :
    ∀ k : ℕ, floraBCum μ₁ lam_F k ≤ floraBCum μ₂ lam_F k := by
  have hμ₂ : 0 ≤ μ₂ := hμ₁.trans hμ
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hB₁ : 0 ≤ floraBCum μ₁ lam_F k := floraBCum_nonneg hμ₁ hlam k
    have hτ₁ : 0 < floraTau μ₁ lam_F k := floraTau_pos hμ₁ hlam k
    have hτ₂ : 0 < floraTau μ₂ lam_F k := floraTau_pos hμ₂ hlam k
    have hτ_le : floraTau μ₁ lam_F k ≤ floraTau μ₂ lam_F k := by
      rw [floraTau_eq, floraTau_eq]
      nlinarith
    have hlam_τ : lam_F * floraTau μ₁ lam_F k ≤ lam_F * floraTau μ₂ lam_F k :=
      mul_le_mul_of_nonneg_left hτ_le hlam.le
    have hrad_le :
        lam_F ^ 2 * (floraTau μ₁ lam_F k) ^ 2 +
          4 * lam_F * floraTau μ₁ lam_F k * floraBCum μ₁ lam_F k ≤
        lam_F ^ 2 * (floraTau μ₂ lam_F k) ^ 2 +
          4 * lam_F * floraTau μ₂ lam_F k * floraBCum μ₂ lam_F k := by
      have hsq : (lam_F * floraTau μ₁ lam_F k) ^ 2 ≤ (lam_F * floraTau μ₂ lam_F k) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlam_τ 2
      have hprod : (lam_F * floraTau μ₁ lam_F k) * floraBCum μ₁ lam_F k ≤
          (lam_F * floraTau μ₂ lam_F k) * floraBCum μ₂ lam_F k :=
        mul_le_mul hlam_τ ih hB₁ (by positivity)
      linarith
    have hb_le : floraBStep μ₁ lam_F k ≤ floraBStep μ₂ lam_F k := by
      rw [floraBStep_def, floraBStep_def]
      linarith [Real.sqrt_le_sqrt hrad_le]
    rw [floraBCum_succ, floraBCum_succ]
    linarith

private lemma continuous_floraBCum_and_tau_left (lam_F : ℝ) :
    ∀ k : ℕ, Continuous (fun μ_F : ℝ ↦ floraBCum μ_F lam_F k) ∧
      Continuous (fun μ_F : ℝ ↦ floraTau μ_F lam_F k)
  | 0 => ⟨by simpa [floraBCum_zero] using continuous_const,
      by simpa [floraTau_zero] using continuous_const⟩
  | k + 1 => by
    obtain ⟨hcB, hcτ⟩ := continuous_floraBCum_and_tau_left lam_F k
    have hcb : Continuous (fun μ_F : ℝ ↦ floraBStep μ_F lam_F k) := by
      simp only [floraBStep_def]
      fun_prop
    refine ⟨?_, ?_⟩
    · have h1 : Continuous (fun μ_F : ℝ ↦ floraBCum μ_F lam_F k + floraBStep μ_F lam_F k) :=
        hcB.add hcb
      simpa only [floraBCum_succ] using h1
    · have h2 : Continuous (fun μ_F : ℝ ↦ floraTau μ_F lam_F k + floraBStep μ_F lam_F k * μ_F) :=
        hcτ.add (hcb.mul continuous_id)
      simpa only [floraTau_succ] using h2

/-- Continuity of `μ_F ↦ floraBCum μ_F lam_F k` for every `k : ℕ`. -/
theorem continuous_floraBCum_left (lam_F : ℝ) (k : ℕ) :
    Continuous (fun μ_F : ℝ ↦ floraBCum μ_F lam_F k) :=
  (continuous_floraBCum_and_tau_left lam_F k).1

/-- Summability of `i ↦ floraBCum μ_F lam_F (i + 1) * α_F ^ i` when `0 ≤ μ_F`, `0 < lam_F`,
`0 ≤ α_F`, and `α_F < (1 + √(lam_F * μ_F))⁻¹ ^ 2`. -/
theorem summable_floraBCum_mul_pow {μ_F lam_F α_F : ℝ}
    (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (hα : 0 ≤ α_F)
    (hα_lt : α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2) :
    Summable (fun i : ℕ ↦ floraBCum μ_F lam_F (i + 1) * α_F ^ i) :=
  summable_of_sum_range_le
    (fun i ↦ mul_nonneg (floraBCum_nonneg hμ hlam (i + 1)) (pow_nonneg hα i))
    (sum_floraBCum_mul_pow_le_bound hμ hlam hα hα_lt)

/-- Continuity of `μ_F ↦ floraConstC μ_F lam_F α_F` on `[0, μ_max]` when `0 < lam_F`,
`0 ≤ μ_max`, `0 ≤ α_F`, and `α_F < (1 + √(lam_F * μ_max))⁻¹ ^ 2`. -/
theorem continuousOn_floraConstC_left {lam_F μ_max α_F : ℝ}
    (hlam : 0 < lam_F) (hμ_max : 0 ≤ μ_max) (hα : 0 ≤ α_F)
    (hα_lt : α_F < (1 + Real.sqrt (lam_F * μ_max))⁻¹ ^ 2) :
    ContinuousOn (fun μ_F : ℝ ↦ floraConstC μ_F lam_F α_F) (Icc 0 μ_max) := by
  refine continuousOn_tsum
    (fun i ↦ ((continuous_floraBCum_left lam_F (i + 1)).mul continuous_const).continuousOn)
    (summable_floraBCum_mul_pow hμ_max hlam hα hα_lt) fun i μ_F hμ_mem ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (floraBCum_nonneg hμ_mem.1 hlam (i + 1)) (pow_nonneg hα i))]
  exact mul_le_mul_of_nonneg_right (floraBCum_mono_mu hμ_mem.1 hμ_mem.2 hlam (i + 1))
    (pow_nonneg hα i)

/-- Nonnegativity `0 ≤ floraConstC μ_F lam_F α_F` when `0 ≤ μ_F`, `0 < lam_F`, and `0 ≤ α_F`. -/
theorem floraConstC_nonneg {μ_F lam_F α_F : ℝ}
    (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (hα : 0 ≤ α_F) :
    0 ≤ floraConstC μ_F lam_F α_F := by
  rw [floraConstC_def]
  exact tsum_nonneg fun i ↦ mul_nonneg (floraBCum_nonneg hμ hlam (i + 1)) (pow_nonneg hα i)

/-- Explicit upper bound `floraConstC μ_F lam_F α_F ≤ lam_F / (1 - √α_F * (1 + √(lam_F * μ_F))) ^ 4`
under the FLOrA decay condition `α_F < (1 + √(lam_F * μ_F))⁻¹ ^ 2`. -/
theorem floraConstC_le {μ_F lam_F α_F : ℝ}
    (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (hα : 0 ≤ α_F)
    (hα_lt : α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2) :
    floraConstC μ_F lam_F α_F ≤
      lam_F / (1 - Real.sqrt α_F * (1 + Real.sqrt (lam_F * μ_F))) ^ 4 := by
  rw [floraConstC_def]
  exact (summable_floraBCum_mul_pow hμ hlam hα hα_lt).tsum_le_of_sum_range_le
    (sum_floraBCum_mul_pow_le_bound hμ hlam hα hα_lt)

/-- Partial sums of `B_{i + 1} * α_F ^ i` are bounded by `floraConstC μ_F lam_F α_F`. -/
theorem sum_floraBCum_mul_pow_le_floraConstC {μ_F lam_F α_F : ℝ}
    (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (hα : 0 ≤ α_F)
    (hα_lt : α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2) (N : ℕ) :
    (∑ i ∈ Finset.range N, floraBCum μ_F lam_F (i + 1) * α_F ^ i) ≤
      floraConstC μ_F lam_F α_F := by
  rw [floraConstC_def]
  exact (summable_floraBCum_mul_pow hμ hlam hα hα_lt).sum_le_tsum (Finset.range N) fun i _ ↦
    mul_nonneg (floraBCum_nonneg hμ hlam (i + 1)) (pow_nonneg hα i)

/-- Accumulated absolute error sequence `Δ_k` in the FLOrA framework (`Δ_0 = δ0`,
`Δ_{k + 1} = (B_{k + 1} / B_{k + 2}) * Δ_k + δ0 * α_F ^ (k + 1)`). -/
def floraDelta (μ_F lam_F δ0 α_F : ℝ) : ℕ → ℝ
  | 0 => δ0
  | k + 1 =>
    floraBCum μ_F lam_F (k + 1) / floraBCum μ_F lam_F (k + 2) *
      floraDelta μ_F lam_F δ0 α_F k + δ0 * α_F ^ (k + 1)

@[simp, grind =]
theorem floraDelta_zero (μ_F lam_F δ0 α_F : ℝ) :
    floraDelta μ_F lam_F δ0 α_F 0 = δ0 := by
  rfl

@[simp, grind =]
theorem floraDelta_succ (μ_F lam_F δ0 α_F : ℝ) (k : ℕ) :
    floraDelta μ_F lam_F δ0 α_F (k + 1) =
      floraBCum μ_F lam_F (k + 1) / floraBCum μ_F lam_F (k + 2) *
        floraDelta μ_F lam_F δ0 α_F k + δ0 * α_F ^ (k + 1) := by
  rfl

@[simp, grind =]
theorem floraDelta_zero_delta (μ_F lam_F α_F : ℝ) (k : ℕ) :
    floraDelta μ_F lam_F 0 α_F k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Exact telescoping identity `B_{k + 1} * Δ_k = δ0 * ∑_{i = 0}^k B_{i + 1} * α_F ^ i`. -/
theorem mul_floraDelta_eq_sum {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F)
    (δ0 α_F : ℝ) (k : ℕ) :
    floraBCum μ_F lam_F (k + 1) * floraDelta μ_F lam_F δ0 α_F k =
      δ0 * ∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) * α_F ^ i := by
  induction k with
  | zero =>
    rw [floraDelta_zero, Finset.sum_range_one, pow_zero, mul_one]
    ring
  | succ k ih =>
    have hB2 : floraBCum μ_F lam_F (k + 2) ≠ 0 := (floraBCum_succ_pos hμ hlam (k + 1)).ne'
    have hcancel : floraBCum μ_F lam_F (k + 2) *
        (floraBCum μ_F lam_F (k + 1) / floraBCum μ_F lam_F (k + 2) *
          floraDelta μ_F lam_F δ0 α_F k) =
        floraBCum μ_F lam_F (k + 1) * floraDelta μ_F lam_F δ0 α_F k := by
      field_simp
    rw [floraDelta_succ, mul_add, hcancel, ih, Finset.sum_range_succ (n := k + 1)]
    ring

/-- Exact closed-form representation `Δ_k = (δ0 / B_{k + 1}) * ∑_{i = 0}^k B_{i + 1} * α_F ^ i`. -/
theorem floraDelta_eq_sum {μ_F lam_F : ℝ} (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F)
    (δ0 α_F : ℝ) (k : ℕ) :
    floraDelta μ_F lam_F δ0 α_F k =
      δ0 / floraBCum μ_F lam_F (k + 1) *
        ∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) * α_F ^ i := by
  have hB : floraBCum μ_F lam_F (k + 1) ≠ 0 := (floraBCum_succ_pos hμ hlam k).ne'
  have hmul := mul_floraDelta_eq_sum hμ hlam δ0 α_F k
  calc floraDelta μ_F lam_F δ0 α_F k
      = (floraBCum μ_F lam_F (k + 1) * floraDelta μ_F lam_F δ0 α_F k) /
          floraBCum μ_F lam_F (k + 1) := (mul_div_cancel_left₀ _ hB).symm
    _ = δ0 / floraBCum μ_F lam_F (k + 1) *
          ∑ i ∈ Finset.range (k + 1), floraBCum μ_F lam_F (i + 1) * α_F ^ i := by
        rw [hmul]; ring

/-- Upper bound `Δ_k ≤ δ0 * C_F / B_{k + 1}` on the accumulated error sequence `floraDelta`. -/
theorem floraDelta_le {μ_F lam_F δ0 α_F : ℝ}
    (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F) (hδ0 : 0 ≤ δ0) (hα : 0 ≤ α_F)
    (hα_lt : α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2) (k : ℕ) :
    floraDelta μ_F lam_F δ0 α_F k ≤
      δ0 * floraConstC μ_F lam_F α_F / floraBCum μ_F lam_F (k + 1) := by
  have hB_pos : 0 < floraBCum μ_F lam_F (k + 1) := floraBCum_succ_pos hμ hlam k
  rw [floraDelta_eq_sum hμ hlam, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_floraBCum_mul_pow_le_floraConstC hμ hlam hα hα_lt (k + 1)) hδ0)
    hB_pos.le

end FloraScalars

/-! ### 2. FLOrA step, finite prefix, and infinite trajectory -/

section FloraDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Proximal momentum center `tx_k = (B_k / B_{k + 1}) • y_k + (b_k / B_{k + 1}) • x_k` in Step 1
of the FLOrA framework. -/
def floraTildeX (μ_F lam_F : ℝ) (k : ℕ) (x_k y_k : H) : H :=
  (floraBCum μ_F lam_F k / floraBCum μ_F lam_F (k + 1)) • y_k +
    (floraBStep μ_F lam_F k / floraBCum μ_F lam_F (k + 1)) • x_k

/-- Definitional formula for `floraTildeX`. -/
theorem floraTildeX_def (μ_F lam_F : ℝ) (k : ℕ) (x_k y_k : H) :
    floraTildeX μ_F lam_F k x_k y_k =
      (floraBCum μ_F lam_F k / floraBCum μ_F lam_F (k + 1)) • y_k +
        (floraBStep μ_F lam_F k / floraBCum μ_F lam_F (k + 1)) • x_k := by
  rfl

/-- At `k = 0` (`0 < lam_F`), `floraTildeX μ_F lam_F 0 x_0 y_0 = x_0`. -/
theorem floraTildeX_zero {lam_F : ℝ} (hlam : 0 < lam_F) (μ_F : ℝ) (x_0 y_0 : H) :
    floraTildeX μ_F lam_F 0 x_0 y_0 = x_0 := by
  rw [floraTildeX_def, floraBCum_zero, zero_div, zero_smul, zero_add,
    floraBStep_zero hlam.le, floraBCum_one hlam.le, div_self hlam.ne', one_smul]

/-- Scaled auxiliary subgradient `(A_k⁻¹).toReal • (tx_k - z_next)` in Step 2 of FLOrA (`0` when
`A_k = ⊤`). -/
def floraHatU (A_k : ℝ≥0∞) (tx_k z_next : H) : H :=
  (A_k⁻¹).toReal • (tx_k - z_next)

/-- Definitional formula for `floraHatU`. -/
theorem floraHatU_def (A_k : ℝ≥0∞) (tx_k z_next : H) :
    floraHatU A_k tx_k z_next = (A_k⁻¹).toReal • (tx_k - z_next) := by
  rfl

@[simp, grind =]
theorem floraHatU_top (tx_k z_next : H) : floraHatU (⊤ : ℝ≥0∞) tx_k z_next = 0 := by
  simp [floraHatU_def]

/-- For finite `0 < a`, `floraHatU (ENNReal.ofReal a) tx_k z_next = a⁻¹ • (tx_k - z_next)`. -/
theorem floraHatU_ofReal {a : ℝ} (ha : 0 < a) (tx_k z_next : H) :
    floraHatU (ENNReal.ofReal a) tx_k z_next = a⁻¹ • (tx_k - z_next) := by
  rw [floraHatU_def, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le]

/-- Combined lower-model subgradient `u_{k + 1} = hatU_{k + 1} + lam_F⁻¹ • (tx_k - z_next)` in Step
3 of FLOrA. -/
def floraU (lam_F : ℝ) (A_k : ℝ≥0∞) (tx_k z_next : H) : H :=
  floraHatU A_k tx_k z_next + lam_F⁻¹ • (tx_k - z_next)

/-- Definitional formula for `floraU`. -/
theorem floraU_def (lam_F : ℝ) (A_k : ℝ≥0∞) (tx_k z_next : H) :
    floraU lam_F A_k tx_k z_next = floraHatU A_k tx_k z_next + lam_F⁻¹ • (tx_k - z_next) := by
  rfl

@[simp, grind =]
theorem floraU_top (lam_F : ℝ) (tx_k z_next : H) :
    floraU lam_F (⊤ : ℝ≥0∞) tx_k z_next = lam_F⁻¹ • (tx_k - z_next) := by
  simp [floraU_def]

/-- Momentum auxiliary update
`x_{k + 1} = τ_{k + 1}⁻¹ • (τ_k • x_k + (b_k * μ_F) • z_{k + 1} - b_k • u_{k + 1})` in Step 3 of
FLOrA. -/
def floraNextX (μ_F lam_F : ℝ) (k : ℕ) (x_k z_next u_next : H) : H :=
  (floraTau μ_F lam_F (k + 1))⁻¹ •
    (floraTau μ_F lam_F k • x_k + (floraBStep μ_F lam_F k * μ_F) • z_next -
      floraBStep μ_F lam_F k • u_next)

/-- Definitional formula for `floraNextX`. -/
theorem floraNextX_def (μ_F lam_F : ℝ) (k : ℕ) (x_k z_next u_next : H) :
    floraNextX μ_F lam_F k x_k z_next u_next =
      (floraTau μ_F lam_F (k + 1))⁻¹ •
        (floraTau μ_F lam_F k • x_k + (floraBStep μ_F lam_F k * μ_F) • z_next -
          floraBStep μ_F lam_F k • u_next) := by
  rfl

/-- Single-step relation of the Fast Lower Oracle Approximation (FLOrA) framework at iteration `k`
for objective `Φ : H → EReal`. -/
def IsFloraStep (Φ : H → EReal) (μ_F σ_F lam_F : ℝ) (k : ℕ)
    (x_k y_k tx_k ty_next z_next y_next x_next : H)
    (Γ_k : H → EReal) (A_k : ℝ≥0∞) (δ_k : ℝ) : Prop :=
  tx_k = floraTildeX μ_F lam_F k x_k y_k ∧
    0 < A_k ∧
    Φ ty_next ≠ ⊤ ∧
    IsClosedProperStrongConvex (μ_F + lam_F⁻¹) Γ_k ∧
    (∀ v : H, Γ_k v ≤ Φ v + (((2 * lam_F)⁻¹ * ‖v - tx_k‖ ^ 2 : ℝ) : EReal)) ∧
    (Γ_k z_next ≠ ⊤ ∧ ∀ v : H,
      Γ_k z_next + (((A_k⁻¹).toReal / 2 * ‖z_next - tx_k‖ ^ 2 : ℝ) : EReal) ≤
        Γ_k v + (((A_k⁻¹).toReal / 2 * ‖v - tx_k‖ ^ 2 : ℝ) : EReal)) ∧
    ‖lam_F • floraHatU A_k tx_k z_next‖ ^ 2 +
      2 * lam_F * ((Φ ty_next).toReal + (2 * lam_F)⁻¹ * ‖ty_next - tx_k‖ ^ 2 -
        (Γ_k z_next).toReal) ≤
      σ_F * ‖ty_next - tx_k‖ ^ 2 + 2 * lam_F * δ_k ∧
    Φ y_next ≤ Φ ty_next ∧
    x_next = floraNextX μ_F lam_F k x_k z_next (floraU lam_F A_k tx_k z_next)

/-- Definitional unfolding of `IsFloraStep`. -/
theorem isFloraStep_def (Φ : H → EReal) (μ_F σ_F lam_F : ℝ) (k : ℕ)
    (x_k y_k tx_k ty_next z_next y_next x_next : H)
    (Γ_k : H → EReal) (A_k : ℝ≥0∞) (δ_k : ℝ) :
    IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k =
      (tx_k = floraTildeX μ_F lam_F k x_k y_k ∧
        0 < A_k ∧
        Φ ty_next ≠ ⊤ ∧
        IsClosedProperStrongConvex (μ_F + lam_F⁻¹) Γ_k ∧
        (∀ v : H, Γ_k v ≤ Φ v + (((2 * lam_F)⁻¹ * ‖v - tx_k‖ ^ 2 : ℝ) : EReal)) ∧
        (Γ_k z_next ≠ ⊤ ∧ ∀ v : H,
          Γ_k z_next + (((A_k⁻¹).toReal / 2 * ‖z_next - tx_k‖ ^ 2 : ℝ) : EReal) ≤
            Γ_k v + (((A_k⁻¹).toReal / 2 * ‖v - tx_k‖ ^ 2 : ℝ) : EReal)) ∧
        ‖lam_F • floraHatU A_k tx_k z_next‖ ^ 2 +
          2 * lam_F * ((Φ ty_next).toReal + (2 * lam_F)⁻¹ * ‖ty_next - tx_k‖ ^ 2 -
            (Γ_k z_next).toReal) ≤
          σ_F * ‖ty_next - tx_k‖ ^ 2 + 2 * lam_F * δ_k ∧
        Φ y_next ≤ Φ ty_next ∧
        x_next = floraNextX μ_F lam_F k x_k z_next (floraU lam_F A_k tx_k z_next)) := by
  rfl

@[simp, grind =]
theorem isFloraStep_iff {Φ : H → EReal} {μ_F σ_F lam_F : ℝ} {k : ℕ}
    {x_k y_k tx_k ty_next z_next y_next x_next : H}
    {Γ_k : H → EReal} {A_k : ℝ≥0∞} {δ_k : ℝ} :
    IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k ↔
      tx_k = floraTildeX μ_F lam_F k x_k y_k ∧
        0 < A_k ∧
        Φ ty_next ≠ ⊤ ∧
        IsClosedProperStrongConvex (μ_F + lam_F⁻¹) Γ_k ∧
        (∀ v : H, Γ_k v ≤ Φ v + (((2 * lam_F)⁻¹ * ‖v - tx_k‖ ^ 2 : ℝ) : EReal)) ∧
        (Γ_k z_next ≠ ⊤ ∧ ∀ v : H,
          Γ_k z_next + (((A_k⁻¹).toReal / 2 * ‖z_next - tx_k‖ ^ 2 : ℝ) : EReal) ≤
            Γ_k v + (((A_k⁻¹).toReal / 2 * ‖v - tx_k‖ ^ 2 : ℝ) : EReal)) ∧
        ‖lam_F • floraHatU A_k tx_k z_next‖ ^ 2 +
          2 * lam_F * ((Φ ty_next).toReal + (2 * lam_F)⁻¹ * ‖ty_next - tx_k‖ ^ 2 -
            (Γ_k z_next).toReal) ≤
          σ_F * ‖ty_next - tx_k‖ ^ 2 + 2 * lam_F * δ_k ∧
        Φ y_next ≤ Φ ty_next ∧
        x_next = floraNextX μ_F lam_F k x_k z_next (floraU lam_F A_k tx_k z_next) := by
  rfl

namespace IsFloraStep

variable {Φ : H → EReal} {μ_F σ_F lam_F : ℝ} {k : ℕ}
  {x_k y_k tx_k ty_next z_next y_next x_next : H}
  {Γ_k : H → EReal} {A_k : ℝ≥0∞} {δ_k : ℝ}

/-- Momentum center identity `tx_k = floraTildeX μ_F lam_F k x_k y_k`. -/
theorem tildeX_eq
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k) :
    tx_k = floraTildeX μ_F lam_F k x_k y_k := h.1

/-- Strict positivity `0 < A_k` of the regularization parameter. -/
theorem A_pos
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k) :
    0 < A_k := h.2.1

/-- Membership `ty_next ∈ dom Φ`. -/
theorem apply_ty_ne_top
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k) :
    Φ ty_next ≠ ⊤ := h.2.2.1

/-- Closed proper `(μ_F + lam_F⁻¹)`-strong convexity of the surrogate model `Γ_k`. -/
theorem strongConvex_gamma
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k) :
    IsClosedProperStrongConvex (μ_F + lam_F⁻¹) Γ_k := h.2.2.2.1

/-- Lower-model inequality `Γ_k v ≤ Φ v + (2 * lam_F)⁻¹ * ‖v - tx_k‖ ^ 2`. -/
theorem gamma_le
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k)
    (v : H) :
    Γ_k v ≤ Φ v + (((2 * lam_F)⁻¹ * ‖v - tx_k‖ ^ 2 : ℝ) : EReal) := h.2.2.2.2.1 v

/-- Membership `z_next ∈ dom Γ_k`. -/
theorem apply_z_ne_top
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k) :
    Γ_k z_next ≠ ⊤ := h.2.2.2.2.2.1.1

/-- Global optimality of `z_next` for `v ↦ Γ_k v + (A_k⁻¹).toReal / 2 * ‖v - tx_k‖ ^ 2`. -/
theorem isMin_gamma_add_quad
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k)
    (v : H) :
    Γ_k z_next + (((A_k⁻¹).toReal / 2 * ‖z_next - tx_k‖ ^ 2 : ℝ) : EReal) ≤
      Γ_k v + (((A_k⁻¹).toReal / 2 * ‖v - tx_k‖ ^ 2 : ℝ) : EReal) := h.2.2.2.2.2.1.2 v

/-- Combined relative and absolute inexactness inequality of a FLOrA step. -/
theorem inexact_le
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k) :
    ‖lam_F • floraHatU A_k tx_k z_next‖ ^ 2 +
      2 * lam_F * ((Φ ty_next).toReal + (2 * lam_F)⁻¹ * ‖ty_next - tx_k‖ ^ 2 -
        (Γ_k z_next).toReal) ≤
      σ_F * ‖ty_next - tx_k‖ ^ 2 + 2 * lam_F * δ_k := h.2.2.2.2.2.2.1

/-- Objective-monotonicity choice `Φ y_next ≤ Φ ty_next` in Step 3 of FLOrA. -/
theorem apply_y_le_ty
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k) :
    Φ y_next ≤ Φ ty_next := h.2.2.2.2.2.2.2.1

/-- Momentum update formula `x_next = floraNextX ...` in Step 3 of FLOrA. -/
theorem nextX_eq
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k) :
    x_next = floraNextX μ_F lam_F k x_k z_next (floraU lam_F A_k tx_k z_next) :=
  h.2.2.2.2.2.2.2.2

/-- Membership `y_next ∈ dom Φ` deduced from `Φ y_next ≤ Φ ty_next` and `Φ ty_next ≠ ⊤`. -/
theorem apply_y_ne_top
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k) :
    Φ y_next ≠ ⊤ :=
  ne_top_of_le_ne_top h.apply_ty_ne_top h.apply_y_le_ty

/-- Because `Γ_k` is proper and lower bounds `Φ + (2 * lam_F)⁻¹ * ‖· - tx_k‖ ^ 2`, `Φ` never takes
`⊥`. -/
theorem ne_bot
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k)
    (v : H) : Φ v ≠ ⊥ := by
  intro hbot
  have hle := h.gamma_le v
  rw [hbot, EReal.bot_add] at hle
  exact h.strongConvex_gamma.isClosedProperConvex.ne_bot v (le_bot_iff.1 hle)

/-- Subdifferential optimality `floraHatU A_k tx_k z_next ∈ ∂Γ_k(z_next)` in Step 2 of FLOrA. -/
theorem floraHatU_mem_subdifferential
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k) :
    floraHatU A_k tx_k z_next ∈ TauCeti.subdifferential (innerₗ H) Γ_k z_next := by
  rw [floraHatU_def, ← isMinOn_add_quad_iff_mem_subdifferential
    h.strongConvex_gamma.isClosedProperConvex ENNReal.toReal_nonneg tx_k z_next]
  exact h.isMin_gamma_add_quad

/-- Subgradient membership `floraU lam_F A_k tx_k z_next ∈ ∂(Γ_k - (2 * lam_F)⁻¹ ‖· - tx_k‖²)` at
`z_next`. -/
theorem floraU_mem_subdifferential (hμ : 0 ≤ μ_F) (hlam : 0 < lam_F)
    (h : IsFloraStep Φ μ_F σ_F lam_F k x_k y_k tx_k ty_next z_next y_next x_next Γ_k A_k δ_k) :
    floraU lam_F A_k tx_k z_next ∈
      TauCeti.subdifferential (innerₗ H)
        (fun v ↦ Γ_k v - (((2 * lam_F)⁻¹ * ‖v - tx_k‖ ^ 2 : ℝ) : EReal)) z_next := by
  set Ψ : H → EReal := fun v ↦ Γ_k v - ((lam_F⁻¹ / 2 * ‖v - tx_k‖ ^ 2 : ℝ) : EReal)
  have hΨ_sc : IsClosedProperStrongConvex μ_F Ψ :=
    IsClosedProperStrongConvex.sub_quad hμ tx_k h.strongConvex_gamma
  have hΓ_eq : (fun v ↦ Ψ v + ((lam_F⁻¹ / 2 * ‖v - tx_k‖ ^ 2 : ℝ) : EReal)) = Γ_k := by
    ext v
    rcases eq_or_ne (Γ_k v) ⊤ with hvt | hvt
    · simp only [Ψ, hvt, EReal.top_sub_coe, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · dsimp only [Ψ]
      rw [← EReal.coe_toReal hvt (h.strongConvex_gamma.isClosedProperConvex.ne_bot v),
        ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
  have hmem : floraHatU A_k tx_k z_next ∈
      TauCeti.subdifferential (innerₗ H)
        (fun v ↦ Ψ v + ((lam_F⁻¹ / 2 * ‖v - tx_k‖ ^ 2 : ℝ) : EReal)) z_next :=
    hΓ_eq.symm ▸ h.floraHatU_mem_subdifferential
  rw [mem_subdifferential_add_quad_iff (inv_nonneg.2 hlam.le) hΨ_sc.isClosedProperConvex
    tx_k z_next] at hmem
  have hu_eq : floraHatU A_k tx_k z_next - lam_F⁻¹ • (z_next - tx_k) =
      floraU lam_F A_k tx_k z_next := by
    rw [floraU_def, ← neg_sub tx_k z_next, smul_neg, sub_neg_eq_add]
  have hfun_eq : Ψ = fun v ↦ Γ_k v - (((2 * lam_F)⁻¹ * ‖v - tx_k‖ ^ 2 : ℝ) : EReal) := by
    ext v; dsimp only [Ψ]; congr 3; ring
  rwa [hu_eq, hfun_eq] at hmem

end IsFloraStep

/-- Finite `K`-step prefix of the FLOrA framework (`IsClosedProperStrongConvex μ_F Φ`,
`0 ≤ σ_F ≤ 1`, `0 < lam_F`, `0 ≤ δ0`, `0 ≤ α_F < (1 + √(lam_F * μ_F))⁻¹ ^ 2`, `Φ (x 0) ≠ ⊤`,
`y 0 = x 0`, and `IsFloraStep` for every `k < K`). -/
def IsFloraPrefix (Φ : H → EReal) (μ_F σ_F lam_F δ0 α_F : ℝ)
    (x y tx ty z : ℕ → H) (Γ : ℕ → H → EReal) (A : ℕ → ℝ≥0∞) (K : ℕ) : Prop :=
  IsClosedProperStrongConvex μ_F Φ ∧ 0 ≤ σ_F ∧ σ_F ≤ 1 ∧ 0 < lam_F ∧ 0 ≤ δ0 ∧
    0 ≤ α_F ∧ α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2 ∧
    Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
    ∀ k < K, IsFloraStep Φ μ_F σ_F lam_F k (x k) (y k) (tx k)
      (ty (k + 1)) (z (k + 1)) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ0 * α_F ^ k)

/-- Definitional unfolding of `IsFloraPrefix`. -/
theorem isFloraPrefix_def (Φ : H → EReal) (μ_F σ_F lam_F δ0 α_F : ℝ)
    (x y tx ty z : ℕ → H) (Γ : ℕ → H → EReal) (A : ℕ → ℝ≥0∞) (K : ℕ) :
    IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K =
      (IsClosedProperStrongConvex μ_F Φ ∧ 0 ≤ σ_F ∧ σ_F ≤ 1 ∧ 0 < lam_F ∧ 0 ≤ δ0 ∧
        0 ≤ α_F ∧ α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2 ∧
        Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
        ∀ k < K, IsFloraStep Φ μ_F σ_F lam_F k (x k) (y k) (tx k)
          (ty (k + 1)) (z (k + 1)) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ0 * α_F ^ k)) := by
  rfl

@[simp, grind =]
theorem isFloraPrefix_iff {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K : ℕ} :
    IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K ↔
      IsClosedProperStrongConvex μ_F Φ ∧ 0 ≤ σ_F ∧ σ_F ≤ 1 ∧ 0 < lam_F ∧ 0 ≤ δ0 ∧
        0 ≤ α_F ∧ α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2 ∧
        Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
        ∀ k < K, IsFloraStep Φ μ_F σ_F lam_F k (x k) (y k) (tx k)
          (ty (k + 1)) (z (k + 1)) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ0 * α_F ^ k) := by
  rfl

namespace IsFloraPrefix

variable {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
  {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} {K : ℕ}

/-- Closed proper `μ_F`-strong convexity of `Φ` along a FLOrA prefix. -/
theorem strongConvex_phi (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) :
    IsClosedProperStrongConvex μ_F Φ := h.1

/-- Nonnegativity `0 ≤ μ_F` of the strong convexity parameter. -/
theorem mu_nonneg (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) : 0 ≤ μ_F :=
  h.1.nonneg

/-- Nonnegativity `0 ≤ σ_F` of the relative tolerance parameter. -/
theorem sigma_nonneg (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) : 0 ≤ σ_F :=
  h.2.1

/-- Upper bound `σ_F ≤ 1` on the relative tolerance parameter. -/
theorem sigma_le_one (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) : σ_F ≤ 1 :=
  h.2.2.1

/-- Strict positivity `0 < lam_F` of the proximal stepsize parameter. -/
theorem lam_pos (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) : 0 < lam_F :=
  h.2.2.2.1

/-- Nonnegativity `0 ≤ δ0` of the initial absolute error tolerance. -/
theorem delta0_nonneg (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) : 0 ≤ δ0 :=
  h.2.2.2.2.1

/-- Nonnegativity `0 ≤ α_F` of the error decay factor. -/
theorem alpha_nonneg (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) : 0 ≤ α_F :=
  h.2.2.2.2.2.1

/-- Decay bound `α_F < (1 + √(lam_F * μ_F))⁻¹ ^ 2` ensuring summability of `floraConstC`. -/
theorem alpha_lt (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) :
    α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2 := h.2.2.2.2.2.2.1

/-- Initial point membership `x 0 ∈ dom Φ`. -/
theorem x0_ne_top (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) : Φ (x 0) ≠ ⊤ :=
  h.2.2.2.2.2.2.2.1

/-- Initial iterate agreement `y 0 = x 0`. -/
theorem y0_eq_x0 (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) : y 0 = x 0 :=
  h.2.2.2.2.2.2.2.2.1

/-- Extraction of the `k`-th `IsFloraStep` (`k < K`). -/
theorem step (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) {k : ℕ} (hk : k < K) :
    IsFloraStep Φ μ_F σ_F lam_F k (x k) (y k) (tx k)
      (ty (k + 1)) (z (k + 1)) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ0 * α_F ^ k) :=
  h.2.2.2.2.2.2.2.2.2 k hk

/-- Restriction of a `K`-step FLOrA prefix to an `M`-step prefix (`M ≤ K`). -/
theorem mono (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K) {M : ℕ} (hMK : M ≤ K) :
    IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A M :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, fun _ hk ↦ h.step (hk.trans_le hMK)⟩

/-- Every iterate `y k` (`k ≤ K`) along a FLOrA prefix lies in `dom Φ`. -/
theorem apply_y_ne_top (h : IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K)
    {k : ℕ} (hk : k ≤ K) : Φ (y k) ≠ ⊤ := by
  rcases k with _ | m
  · rw [h.y0_eq_x0]; exact h.x0_ne_top
  · exact (h.step (Nat.lt_of_succ_le hk)).apply_y_ne_top

end IsFloraPrefix

/-- Infinite trajectory of the FLOrA framework (`IsFloraStep` holds at every iteration `k : ℕ`). -/
def IsFloraTrajectory (Φ : H → EReal) (μ_F σ_F lam_F δ0 α_F : ℝ)
    (x y tx ty z : ℕ → H) (Γ : ℕ → H → EReal) (A : ℕ → ℝ≥0∞) : Prop :=
  IsClosedProperStrongConvex μ_F Φ ∧ 0 ≤ σ_F ∧ σ_F ≤ 1 ∧ 0 < lam_F ∧ 0 ≤ δ0 ∧
    0 ≤ α_F ∧ α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2 ∧
    Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
    ∀ k : ℕ, IsFloraStep Φ μ_F σ_F lam_F k (x k) (y k) (tx k)
      (ty (k + 1)) (z (k + 1)) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ0 * α_F ^ k)

/-- Definitional unfolding of `IsFloraTrajectory`. -/
theorem isFloraTrajectory_def (Φ : H → EReal) (μ_F σ_F lam_F δ0 α_F : ℝ)
    (x y tx ty z : ℕ → H) (Γ : ℕ → H → EReal) (A : ℕ → ℝ≥0∞) :
    IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A =
      (IsClosedProperStrongConvex μ_F Φ ∧ 0 ≤ σ_F ∧ σ_F ≤ 1 ∧ 0 < lam_F ∧ 0 ≤ δ0 ∧
        0 ≤ α_F ∧ α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2 ∧
        Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
        ∀ k : ℕ, IsFloraStep Φ μ_F σ_F lam_F k (x k) (y k) (tx k)
          (ty (k + 1)) (z (k + 1)) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ0 * α_F ^ k)) := by
  rfl

@[simp, grind =]
theorem isFloraTrajectory_iff {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞} :
    IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A ↔
      IsClosedProperStrongConvex μ_F Φ ∧ 0 ≤ σ_F ∧ σ_F ≤ 1 ∧ 0 < lam_F ∧ 0 ≤ δ0 ∧
        0 ≤ α_F ∧ α_F < (1 + Real.sqrt (lam_F * μ_F))⁻¹ ^ 2 ∧
        Φ (x 0) ≠ ⊤ ∧ y 0 = x 0 ∧
        ∀ k : ℕ, IsFloraStep Φ μ_F σ_F lam_F k (x k) (y k) (tx k)
          (ty (k + 1)) (z (k + 1)) (y (k + 1)) (x (k + 1)) (Γ k) (A k) (δ0 * α_F ^ k) := by
  rfl

/-- Every infinite `IsFloraTrajectory` restricts to an `IsFloraPrefix` of any length `K : ℕ`. -/
theorem IsFloraTrajectory.isFloraPrefix {Φ : H → EReal} {μ_F σ_F lam_F δ0 α_F : ℝ}
    {x y tx ty z : ℕ → H} {Γ : ℕ → H → EReal} {A : ℕ → ℝ≥0∞}
    (h : IsFloraTrajectory Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A) (K : ℕ) :
    IsFloraPrefix Φ μ_F σ_F lam_F δ0 α_F x y tx ty z Γ A K :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, fun k _ ↦ h.2.2.2.2.2.2.2.2.2 k⟩

end FloraDefs

end Papers.arxiv_2602_17878

end
