module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Will Asness, Brendan Keith, Boyan Lazarov,
   Anton Malandii, Stan Uryasev, "Exponential Adaptive Smoothing and Importance Sampling for
   Optimization of the Conditional Value-at-Risk", arXiv:2606.11515,
   https://arxiv.org/abs/2606.11515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11515.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.InfinitePi


/-!
# Refuted Outer Block-Proximal Convergence Claims (`arXiv:2606.11515`, Section 3.3)

This module formalizes concrete counterexamples and disproofs under standard Lean axioms for the
outer block-proximal convergence theorems in Section 3.3 of Will Asness, Brendan Keith, Boyan
Lazarov, Anton Malandii, and Stan Uryasev, *"Exponential Adaptive Smoothing and Importance Sampling
for Optimization of the Conditional Value-at-Risk"* (`arXiv:2606.11515`):

1. **Counterexample 1 (3-scenario affine-loss stalling instance)**: With $n = 3$, $d = 1$,
   $p = (1/3, 1/3, 1/3)$, $\alpha = 1/3$, $\mathcal{X} = [0, 1]$, affine losses
   $F(x, \cdot) = (2 - 3x, 3x - 1, -1)$, $q^0 = (1/3, 1/3, 1/3) \in \mathrm{int}\,\mathcal{Q}$,
   and unique dual minimizer $q^\star = (1/2, 1/2, 0)$ ($\varphi(q^0) = 0 > -1/2 =
   \varphi(q^\star)$), on every 2-element block $\mathcal{B} \subset \{0, 1, 2\}$ and for every
   $\gamma > 0$, $q^0$ is the unique variational block-proximal minimizer and an exact primal-dual
   block update fixed point:
   - `refuted_block_prox_standing_hypotheses_nonvacuous`: simultaneous non-vacuity of all standing
     and local hypotheses on an i.i.d. uniform-without-replacement random-block probability space;
   - `disproof_blockproxcovfvalues_rate`, `disproof_blockproxcovfvalues_limit`, and
     `disproof_blockproxcovfvalues`: disproofs of the claimed function-value rate and limit;
   - `disproof_blockproxconvergence`: disproof of almost-sure $\ell_1$ iterate convergence.

2. **Counterexample 2 (smooth linear-$\varphi$ counterexamples)**: Even when $F$ is constant in
   $x$ so $\varphi$ is linear and $C^\infty$-smooth:
   - `smooth_linear_block_prox_rate_fails`: the 1-step rate bound fails at $k = 1$;
   - `smooth_linear_block_prox_fejer_fails`: the 1-step Bregman Fejér descent inequality fails
     strictly because a single 2-coordinate block step strictly increases $D_\psi(q^\star, q^1)$
     above $D_\psi(q^\star, q^0)$.
-/

public section

namespace Papers.arxiv_2606_11515

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal

/-! ### Shared 3-Scenario CVaR Counterexample Infrastructure -/

/-- Uniform 3-scenario probability vector $p = (1/3, 1/3, 1/3)$. -/
noncomputable def refutedProbVec : Fin 3 → ℝ :=
  fun _ ↦ 1 / 3

/-- Definitional unfolding of `refutedProbVec`. -/
theorem refutedProbVec_def : refutedProbVec = fun _ : Fin 3 ↦ (1 / 3 : ℝ) := by rfl

/-- Coordinate evaluation of `refutedProbVec`. -/
@[simp] theorem refutedProbVec_apply (i : Fin 3) : refutedProbVec i = 1 / 3 := by rfl

/-- CVaR confidence level $\alpha = 1/3$ for the 3-scenario counterexamples. -/
noncomputable def refutedAlpha : ℝ :=
  1 / 3

/-- Definitional unfolding of `refutedAlpha`. -/
theorem refutedAlpha_def : refutedAlpha = 1 / 3 := by rfl

/-- Compact convex primal domain $\mathcal{X} = \{x \in \mathbb{R}^1 : 0 \le x_0 \le 1\}$. -/
def refutedDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

/-- Definitional unfolding of `refutedDomain`. -/
theorem refutedDomain_def :
    refutedDomain = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} := by rfl

/-- Membership characterization of `refutedDomain`. -/
@[simp] theorem mem_refutedDomain_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ refutedDomain ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by exact Iff.rfl

/-- Initial interior dual iterate $q^0 = (1/3, 1/3, 1/3) \in \mathrm{int}\,\mathcal{Q}$. -/
noncomputable def refutedQ0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 3 : ℝ))

/-- Definitional unfolding of `refutedQ0`. -/
theorem refutedQ0_def : refutedQ0 = WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by rfl

/-- Coordinate evaluation of `refutedQ0`. -/
@[simp] theorem refutedQ0_apply (i : Fin 3) : refutedQ0 i = 1 / 3 := by rfl

/-- Optimal dual point $q^\star = (1/2, 1/2, 0) \in \mathcal{Q}$. -/
noncomputable def refutedQStar : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ)

/-- Definitional unfolding of `refutedQStar`. -/
theorem refutedQStar_def :
    refutedQStar = WithLp.toLp 2 (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) := by rfl

/-- Zero-coordinate evaluation of `refutedQStar`. -/
@[simp] theorem refutedQStar_apply_zero : refutedQStar 0 = 1 / 2 := by rfl

/-- First-coordinate evaluation of `refutedQStar`. -/
@[simp] theorem refutedQStar_apply_one : refutedQStar 1 = 1 / 2 := by rfl

/-- Second-coordinate evaluation of `refutedQStar`. -/
@[simp] theorem refutedQStar_apply_two : refutedQStar 2 = 0 := by rfl

/-- `refutedProbVec` is a strictly positive probability vector. -/
theorem refutedProbVec_isPositiveProbVec : IsPositiveProbVec refutedProbVec := by
  rw [isPositiveProbVec_iff]
  exact ⟨fun _ ↦ by norm_num [refutedProbVec_apply], by simp⟩

/-- `refutedAlpha` lies in `(0, 1)`. -/
theorem refutedAlpha_mem_Ioo : refutedAlpha ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [refutedAlpha_def]
  constructor <;> norm_num

private theorem refuted_upper_bound (i : Fin 3) :
    refutedProbVec i / (1 - refutedAlpha) = 1 / 2 := by
  rw [refutedProbVec_apply, refutedAlpha_def]
  norm_num

/-- `refutedDomain` is nonempty. -/
theorem refutedDomain_nonempty : refutedDomain.Nonempty :=
  ⟨0, by simp [mem_refutedDomain_iff]⟩

/-- `refutedDomain` is closed. -/
theorem isClosed_refutedDomain : IsClosed refutedDomain := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have h : refutedDomain =
      {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} ∩
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ 1} := by
    ext x; simp [mem_refutedDomain_iff]
  rw [h]
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- `refutedDomain` is compact. -/
theorem isCompact_refutedDomain : IsCompact refutedDomain := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ (Fin 1 → ℝ) :=
    { toFun := WithLp.ofLp
      invFun := WithLp.toLp 2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ)
      continuous_invFun := PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ) }
  have hpre : refutedDomain = e ⁻¹' Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies,
      mem_refutedDomain_iff, e]
    exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
  rw [hpre]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- `refutedDomain` is convex. -/
theorem convex_refutedDomain : Convex ℝ refutedDomain := by
  intro x hx y hy a b ha hb hab
  rw [mem_refutedDomain_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

/-- `refutedQ0` lies in the interior of the CVaR risk envelope. -/
theorem refutedQ0_mem_cvarEnvelopeInt :
    refutedQ0 ∈ cvarEnvelopeInt refutedProbVec refutedAlpha := by
  rw [mem_cvarEnvelopeInt_iff]
  refine ⟨fun i ↦ ?_, by simp⟩
  rw [refutedQ0_apply, refuted_upper_bound]
  constructor <;> norm_num

/-- `refutedQStar` lies in the CVaR risk envelope. -/
theorem refutedQStar_mem_cvarEnvelope :
    refutedQStar ∈ cvarEnvelope refutedProbVec refutedAlpha := by
  rw [mem_cvarEnvelope_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [refuted_upper_bound]
    fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
    norm_num

/-! ### Elementary Properties of the Generalized Fermi–Dirac Divergence -/

private theorem mul_log_div_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | hpos
  · simp; linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb hpos)
    have hinv : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div hb.ne' hpos.ne', Real.log_div hpos.ne' hb.ne']; ring
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    have hsimp : a * (b / a - 1) = b - a := by field_simp [hpos.ne']
    linarith

private theorem mul_log_div_gt_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | hpos
  · simp; linarith
  · have hne1 : b / a ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hpos.ne').mp h).symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hb hpos) hne1
    have hinv : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div hb.ne' hpos.ne', Real.log_div hpos.ne' hb.ne']; ring
    rw [hinv] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog hpos
    have hsimp : a * (b / a - 1) = b - a := by field_simp [hpos.ne']
    linarith

private theorem fermiDiracDivComp_nonneg {u q r : ℝ}
    (hq0 : 0 ≤ q) (hqu : q ≤ u) (hr0 : 0 < r) (hru : r < u) :
    0 ≤ fermiDiracDivComp u q r := by
  rw [fermiDiracDivComp_apply]
  linarith [mul_log_div_ge_sub hq0 hr0, mul_log_div_ge_sub (sub_nonneg.mpr hqu) (sub_pos.mpr hru)]

private theorem fermiDiracDivComp_pos {u q r : ℝ}
    (hq0 : 0 ≤ q) (hqu : q ≤ u) (hr0 : 0 < r) (hru : r < u) (hne : q ≠ r) :
    0 < fermiDiracDivComp u q r := by
  rw [fermiDiracDivComp_apply]
  linarith [mul_log_div_gt_sub hq0 hr0 hne,
    mul_log_div_ge_sub (sub_nonneg.mpr hqu) (sub_pos.mpr hru)]

private theorem fermiDiracDiv_self {n : ℕ} (p : Fin n → ℝ) (α : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (hr0 : ∀ i, 0 < r i) (hru : ∀ i, r i < p i / (1 - α)) :
    fermiDiracDiv p α r r = 0 := by
  rw [fermiDiracDiv_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [fermiDiracDivComp_apply, div_self (hr0 i).ne', div_self (sub_pos.mpr (hru i)).ne',
    Real.log_one]
  ring

private theorem fermiDiracDiv_pos_of_ne {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {q r : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarEnvelope p α)
    (hr : r ∈ cvarEnvelopeInt p α) (hne : q ≠ r) :
    0 < fermiDiracDiv p α q r := by
  have hqb := (mem_cvarEnvelope_iff.mp hq).1
  rw [mem_cvarEnvelopeInt_iff] at hr
  have hex : ∃ i : Fin n, q i ≠ r i := by
    by_contra h
    push Not at h
    exact hne (by ext i; exact h i)
  rcases hex with ⟨i0, hi0⟩
  rw [fermiDiracDiv_def]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i0, Finset.mem_univ _, ?_⟩
  · exact fermiDiracDivComp_nonneg (hqb i).1 (hqb i).2 (hr.1 i).1 (hr.1 i).2
  · exact fermiDiracDivComp_pos (hqb i0).1 (hqb i0).2 (hr.1 i0).1 (hr.1 i0).2 hi0

private theorem fermiDiracDivComp_three_point {u q s r : ℝ}
    (hq0 : 0 ≤ q) (hqu : q ≤ u) (hs0 : 0 < s) (hsu : s < u) (hr0 : 0 < r) (hru : r < u) :
    fermiDiracDivComp u q r - fermiDiracDivComp u s r =
      fermiDiracDivComp u q s +
        (Real.log (s / (u - s)) - Real.log (r / (u - r))) * (q - s) := by
  have hus : 0 < u - s := sub_pos.mpr hsu
  have hur : 0 < u - r := sub_pos.mpr hru
  have hlog1 : q * Real.log (q / r) - q * Real.log (q / s) = q * Real.log (s / r) := by
    rcases hq0.eq_or_lt with rfl | hqpos
    · simp
    · rw [Real.log_div hqpos.ne' hr0.ne', Real.log_div hqpos.ne' hs0.ne',
        Real.log_div hs0.ne' hr0.ne']; ring
  have hlog2 : (u - q) * Real.log ((u - q) / (u - r)) -
      (u - q) * Real.log ((u - q) / (u - s)) = (u - q) * Real.log ((u - s) / (u - r)) := by
    rcases (sub_nonneg.mpr hqu).eq_or_lt with hzero | hupos
    · rw [← hzero]; simp
    · rw [Real.log_div hupos.ne' hur.ne', Real.log_div hupos.ne' hus.ne',
        Real.log_div hus.ne' hur.ne']; ring
  have hgrad : Real.log (s / (u - s)) - Real.log (r / (u - r)) =
      Real.log (s / r) - Real.log ((u - s) / (u - r)) := by
    rw [Real.log_div hs0.ne' hus.ne', Real.log_div hr0.ne' hur.ne',
      Real.log_div hs0.ne' hr0.ne', Real.log_div hus.ne' hur.ne']; ring
  rw [fermiDiracDivComp_apply, fermiDiracDivComp_apply, fermiDiracDivComp_apply, hgrad]
  linarith

private theorem refutedQ0_fermiDiracGrad (i : Fin 3) :
    fermiDiracGrad refutedProbVec refutedAlpha refutedQ0 i = Real.log 2 := by
  rw [fermiDiracGrad_apply, refutedQ0_apply, refuted_upper_bound]
  congr 1; norm_num

private theorem refutedQ0_fermiDiracDiv_self :
    fermiDiracDiv refutedProbVec refutedAlpha refutedQ0 refutedQ0 = 0 :=
  fermiDiracDiv_self _ _ _ (fun _ ↦ by norm_num [refutedQ0_apply])
    (fun i ↦ by rw [refutedQ0_apply, refuted_upper_bound]; norm_num)

private theorem fermiDiracDiv_refutedQStar_refutedQ0_lt_one :
    fermiDiracDiv refutedProbVec refutedAlpha refutedQStar refutedQ0 < 1 := by
  have heq : fermiDiracDiv refutedProbVec refutedAlpha refutedQStar refutedQ0 =
      (1 / 2 : ℝ) * Real.log (27 / 4) := by
    rw [fermiDiracDiv_def, Fin.sum_univ_three]
    simp only [fermiDiracDivComp_apply, refuted_upper_bound, refutedQStar_apply_zero,
      refutedQStar_apply_one, refutedQStar_apply_two, refutedQ0_apply]
    rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, show (1 / 2 : ℝ) / (1 / 3) = 3 / 2 by norm_num,
      show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num, show (1 / 2 : ℝ) / (1 / 2 - 1 / 3) = 3 by norm_num]
    simp only [zero_mul, add_zero, zero_add]
    have hlog : Real.log (27 / 4 : ℝ) = Real.log (3 / 2) + Real.log (3 / 2) + Real.log 3 := by
      rw [show (27 / 4 : ℝ) = (3 / 2) * (3 / 2) * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    rw [hlog]; ring
  rw [heq]
  have hexp : (27 / 4 : ℝ) < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 5
    have hval : ∑ i ∈ Finset.range 5, (2 : ℝ) ^ i / (i.factorial : ℝ) = 7 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hlog : Real.log (27 / 4 : ℝ) < 2 := by
    have h := Real.log_lt_log (by norm_num) hexp
    rwa [Real.log_exp] at h
  linarith

private theorem log_one_add_two_exp_ge (u : ℝ) :
    Real.log 3 + (2 / 3 : ℝ) * u ≤ Real.log (1 + 2 * Real.exp u) := by
  set v : ℝ := Real.exp (u / 3)
  have hv : 0 < v := Real.exp_pos _
  have hv3 : v ^ 3 = Real.exp u := by
    rw [show v = Real.exp (u / 3) from rfl, ← Real.exp_nat_mul]; congr 1; ring
  have hv2 : v ^ 2 = Real.exp ((2 / 3 : ℝ) * u) := by
    rw [show v = Real.exp (u / 3) from rfl, ← Real.exp_nat_mul]; congr 1; ring
  have hpoly : 0 ≤ 1 + 2 * v ^ 3 - 3 * v ^ 2 := by
    rw [show 1 + 2 * v ^ 3 - 3 * v ^ 2 = (v - 1) ^ 2 * (2 * v + 1) by ring]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hineq : 3 * Real.exp ((2 / 3 : ℝ) * u) ≤ 1 + 2 * Real.exp u := by
    rw [← hv2, ← hv3]; linarith
  have hlog := Real.log_le_log (by positivity) hineq
  rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog

/-! ### Independent Uniform 2-Element Block Sampling Probability Space -/

/-- Uniform probability measure on `Fin 3`, assigning mass $1/3$ to each coordinate. -/
noncomputable def refutedUniformFin3 : Measure (Fin 3) :=
  (3 : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `refutedUniformFin3`. -/
theorem refutedUniformFin3_def :
    refutedUniformFin3 = (3 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin 3)) := by rfl

/-- `refutedUniformFin3` is a probability measure. -/
theorem isProbabilityMeasure_refutedUniformFin3 :
    IsProbabilityMeasure refutedUniformFin3 := by
  refine ⟨?_⟩
  rw [refutedUniformFin3_def, smul_apply, smul_eq_mul, Measure.count_univ]
  simp [ENNReal.inv_mul_cancel]

/-- Product probability measure on `ℕ → Fin 3` generating i.i.d. uniform 2-element blocks. -/
noncomputable def refutedBlockMeasure : Measure (ℕ → Fin 3) :=
  let _ : IsProbabilityMeasure refutedUniformFin3 := isProbabilityMeasure_refutedUniformFin3
  Measure.infinitePi (fun _ : ℕ ↦ refutedUniformFin3)

/-- Definitional unfolding of `refutedBlockMeasure`. -/
theorem refutedBlockMeasure_def :
    refutedBlockMeasure =
      let _ : IsProbabilityMeasure refutedUniformFin3 := isProbabilityMeasure_refutedUniformFin3
      Measure.infinitePi (fun _ : ℕ ↦ refutedUniformFin3) := by rfl

/-- `refutedBlockMeasure` is a probability measure. -/
theorem isProbabilityMeasure_refutedBlockMeasure :
    IsProbabilityMeasure refutedBlockMeasure := by
  let : IsProbabilityMeasure refutedUniformFin3 := isProbabilityMeasure_refutedUniformFin3
  rw [refutedBlockMeasure_def]
  infer_instance

/-- Random 2-element block process $\mathcal{B}_k(\omega) = \{0, 1, 2\} \setminus \{\omega_k\}$,
matching without-replacement sampling of $m_k = 2$ indices under $\pi^k = q^0 = (1/3, 1/3, 1/3)$. -/
def refutedBlockProcess (k : ℕ) (ω : ℕ → Fin 3) : Finset (Fin 3) :=
  ({ω k} : Finset (Fin 3))ᶜ

/-- Definitional unfolding of `refutedBlockProcess`. -/
theorem refutedBlockProcess_def (k : ℕ) (ω : ℕ → Fin 3) :
    refutedBlockProcess k ω = ({ω k} : Finset (Fin 3))ᶜ := by rfl

/-- Coordinate membership in `refutedBlockProcess`. -/
@[simp] theorem mem_refutedBlockProcess_iff (k : ℕ) (ω : ℕ → Fin 3) (i : Fin 3) :
    i ∈ refutedBlockProcess k ω ↔ i ≠ ω k := by
  rw [refutedBlockProcess_def, Finset.mem_compl, Finset.mem_singleton]

/-- Every sampled block `refutedBlockProcess k ω` has cardinality 2. -/
theorem card_refutedBlockProcess (k : ℕ) (ω : ℕ → Fin 3) :
    (refutedBlockProcess k ω).card = 2 := by
  rw [refutedBlockProcess_def, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- The random blocks `refutedBlockProcess k` are mutually independent under
`refutedBlockMeasure`. -/
theorem iIndepFun_refutedBlockProcess :
    iIndepFun refutedBlockProcess refutedBlockMeasure := by
  let : IsProbabilityMeasure refutedUniformFin3 := isProbabilityMeasure_refutedUniformFin3
  have hfn : refutedBlockProcess = fun k ω ↦ ({ω k} : Finset (Fin 3))ᶜ :=
    funext fun k ↦ funext fun ω ↦ refutedBlockProcess_def k ω
  rw [refutedBlockMeasure_def, hfn]
  have hmeas : ∀ k : ℕ, Measurable (fun a : Fin 3 ↦ ({a} : Finset (Fin 3))ᶜ) :=
    fun _ ↦ measurable_of_finite _
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ refutedUniformFin3) hmeas

/-- Every coordinate `i : Fin 3` is sampled into `refutedBlockProcess k` with probability
$2/3 > 0$. -/
theorem refutedBlockMeasure_mem_eq (k : ℕ) (i : Fin 3) :
    refutedBlockMeasure {ω | i ∈ refutedBlockProcess k ω} = 2 / 3 := by
  let : IsProbabilityMeasure refutedUniformFin3 := isProbabilityMeasure_refutedUniformFin3
  have hpre : {ω : ℕ → Fin 3 | i ∈ refutedBlockProcess k ω} =
      (fun ω : ℕ → Fin 3 ↦ ω k) ⁻¹' {a : Fin 3 | a ≠ i} := by
    ext ω; simp [mem_refutedBlockProcess_iff, ne_comm]
  rw [hpre, refutedBlockMeasure_def]
  have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ refutedUniformFin3) k
  have heval :
      (Measure.infinitePi (fun _ : ℕ ↦ refutedUniformFin3))
        ((fun ω : ℕ → Fin 3 ↦ ω k) ⁻¹' {a : Fin 3 | a ≠ i}) =
      refutedUniformFin3 {a : Fin 3 | a ≠ i} := by
    rw [← Measure.map_apply (measurable_pi_apply k) MeasurableSet.of_discrete, hmap]
  rw [heval, refutedUniformFin3_def, smul_apply, smul_eq_mul]
  have hset : ({a : Fin 3 | a ≠ i} : Set (Fin 3)) = ↑(({i} : Finset (Fin 3))ᶜ) := by
    ext a; simp
  rw [hset, Measure.count_apply_finset, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  norm_num
  rw [div_eq_mul_inv, mul_comm]

/-- Positive sampling probability for every coordinate and iteration. -/
theorem refutedBlockMeasure_mem_pos (k : ℕ) (i : Fin 3) :
    0 < refutedBlockMeasure {ω | i ∈ refutedBlockProcess k ω} := by
  rw [refutedBlockMeasure_mem_eq]
  norm_num

/-! ### Counterexample 1: 3-Scenario Affine-Loss Stalling Instance -/

/-- Affine 3-scenario loss $F(x, 0) = 2 - 3 x_0$, $F(x, 1) = 3 x_0 - 1$, $F(x, 2) = -1$. -/
noncomputable def refutedLossF (x : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  ![2 - 3 * x 0, 3 * x 0 - 1, -1]

/-- Definitional unfolding of `refutedLossF`. -/
theorem refutedLossF_def (x : EuclideanSpace ℝ (Fin 1)) :
    refutedLossF x = ![2 - 3 * x 0, 3 * x 0 - 1, -1] := by rfl

/-- Zero-scenario evaluation of `refutedLossF`. -/
@[simp] theorem refutedLossF_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    refutedLossF x 0 = 2 - 3 * x 0 := by rfl

/-- First-scenario evaluation of `refutedLossF`. -/
@[simp] theorem refutedLossF_apply_one (x : EuclideanSpace ℝ (Fin 1)) :
    refutedLossF x 1 = 3 * x 0 - 1 := by rfl

/-- Second-scenario evaluation of `refutedLossF`. -/
@[simp] theorem refutedLossF_apply_two (x : EuclideanSpace ℝ (Fin 1)) :
    refutedLossF x 2 = -1 := by rfl

/-- Each scenario loss `x ↦ refutedLossF x i` is $C^\infty$-smooth. -/
theorem contDiff_refutedLossF (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ refutedLossF x i) := by
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  fin_cases i
  · simpa using contDiff_const.sub (contDiff_const.mul hproj)
  · simpa using (contDiff_const.mul hproj).sub contDiff_const
  · simpa using contDiff_const

/-- Each scenario loss `x ↦ refutedLossF x i` is convex on `refutedDomain`. -/
theorem convexOn_refutedLossF (i : Fin 3) :
    ConvexOn ℝ refutedDomain (fun x : EuclideanSpace ℝ (Fin 1) ↦ refutedLossF x i) := by
  refine ⟨convex_refutedDomain, fun x _ y _ a b _ _ hab ↦ ?_⟩
  fin_cases i <;> simp <;> nlinarith

/-- Each scenario loss `x ↦ refutedLossF x i` is 3-Lipschitz. -/
theorem lipschitzWith_refutedLossF (i : Fin 3) :
    LipschitzWith 3 (fun x : EuclideanSpace ℝ (Fin 1) ↦ refutedLossF x i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hcoord : |x 0 - y 0| ≤ dist x y := by
    rw [← Real.dist_eq]; exact PiLp.dist_apply_le x y 0
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, refutedLossF_apply_zero, Real.dist_eq, NNReal.coe_ofNat]
    rw [show 2 - 3 * x 0 - (2 - 3 * y 0) = -3 * (x 0 - y 0) by ring, abs_mul]
    norm_num; linarith
  · simp only [Fin.mk_one, Fin.isValue, refutedLossF_apply_one, Real.dist_eq, NNReal.coe_ofNat]
    rw [show 3 * x 0 - 1 - (3 * y 0 - 1) = 3 * (x 0 - y 0) by ring, abs_mul]
    norm_num; linarith
  · simp [NNReal.coe_ofNat]

/-- Closed-form dual objective for `refutedLossF` on `cvarEnvelope refutedProbVec refutedAlpha`. -/
theorem dualObjective_refutedLossF_eq {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ cvarEnvelope refutedProbVec refutedAlpha) :
    dualObjective refutedDomain refutedLossF q =
      ((max (q 0 - 2 * q 1 + q 2) (-2 * q 0 + q 1 + q 2) : ℝ) : EReal) := by
  rw [mem_cvarEnvelope_iff] at hq
  rw [dualObjective_def, ite_eq_left_iff.mpr fun h ↦ absurd hq.2 h]
  have hexp : ∀ x : EuclideanSpace ℝ (Fin 1),
      discreteExpectation q (refutedLossF x) =
        (1 - x 0) * (2 * q 0 - q 1 - q 2) + x 0 * (-q 0 + 2 * q 1 - q 2) := by
    intro x
    rw [discreteExpectation_apply, Fin.sum_univ_three]
    simp only [refutedLossF_apply_zero, refutedLossF_apply_one, refutedLossF_apply_two]
    ring
  have hsInf :
      sInf ((fun x ↦ (discreteExpectation q (refutedLossF x) : EReal)) '' refutedDomain) =
        ((min (2 * q 0 - q 1 - q 2) (-q 0 + 2 * q 1 - q 2) : ℝ) : EReal) := by
    apply le_antisymm
    · by_cases hle : 2 * q 0 - q 1 - q 2 ≤ -q 0 + 2 * q 1 - q 2
      · rw [min_eq_left hle]
        refine sInf_le ⟨0, by simp [mem_refutedDomain_iff], ?_⟩
        dsimp only; rw [hexp]; norm_num
      · rw [min_eq_right (le_of_not_ge hle)]
        refine sInf_le ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
          by simp [mem_refutedDomain_iff], ?_⟩
        dsimp only; rw [hexp]; norm_num
    · refine le_sInf ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_refutedDomain_iff] at hx
      dsimp only
      rw [hexp, EReal.coe_le_coe_iff]
      have hm1 : min (2 * q 0 - q 1 - q 2) (-q 0 + 2 * q 1 - q 2) ≤ 2 * q 0 - q 1 - q 2 :=
        min_le_left _ _
      have hm2 : min (2 * q 0 - q 1 - q 2) (-q 0 + 2 * q 1 - q 2) ≤ -q 0 + 2 * q 1 - q 2 :=
        min_le_right _ _
      nlinarith
  rw [hsInf, ← EReal.coe_neg]
  congr 1
  rcases le_total (2 * q 0 - q 1 - q 2) (-q 0 + 2 * q 1 - q 2) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- Dual objective value at `refutedQ0` is `0`. -/
theorem dualObjective_refutedLossF_q0 :
    dualObjective refutedDomain refutedLossF refutedQ0 = (0 : EReal) := by
  rw [dualObjective_refutedLossF_eq
    (cvarEnvelopeInt_subset_cvarEnvelope _ _ refutedQ0_mem_cvarEnvelopeInt)]
  simp only [refutedQ0_apply]; norm_num

/-- Dual objective value at `refutedQStar` is `-1/2`. -/
theorem dualObjective_refutedLossF_qStar :
    dualObjective refutedDomain refutedLossF refutedQStar = ((-1 / 2 : ℝ) : EReal) := by
  rw [dualObjective_refutedLossF_eq refutedQStar_mem_cvarEnvelope]
  simp only [refutedQStar_apply_zero, refutedQStar_apply_one, refutedQStar_apply_two]; norm_num

/-- `refutedQStar` is the unique global minimizer of `dualObjective refutedDomain refutedLossF`
on `cvarEnvelope refutedProbVec refutedAlpha`. -/
theorem refutedQStar_unique_min_dualObjective :
    IsMinOn (dualObjective refutedDomain refutedLossF)
        (cvarEnvelope refutedProbVec refutedAlpha) refutedQStar ∧
      ∀ q ∈ cvarEnvelope refutedProbVec refutedAlpha,
        dualObjective refutedDomain refutedLossF q =
          dualObjective refutedDomain refutedLossF refutedQStar → q = refutedQStar := by
  constructor
  · intro q hq
    rw [Set.mem_ofPred_eq, dualObjective_refutedLossF_eq hq, dualObjective_refutedLossF_qStar,
      EReal.coe_le_coe_iff]
    rw [mem_cvarEnvelope_iff] at hq
    have hsum : q 0 + q 1 + q 2 = 1 := by simpa [Fin.sum_univ_three] using hq.2
    have hq2 : 0 ≤ q 2 := (hq.1 2).1
    linarith [le_max_left (q 0 - 2 * q 1 + q 2) (-2 * q 0 + q 1 + q 2),
      le_max_right (q 0 - 2 * q 1 + q 2) (-2 * q 0 + q 1 + q 2)]
  · intro q hq heq
    rw [dualObjective_refutedLossF_eq hq, dualObjective_refutedLossF_qStar,
      EReal.coe_eq_coe_iff] at heq
    rw [mem_cvarEnvelope_iff] at hq
    have hsum : q 0 + q 1 + q 2 = 1 := by simpa [Fin.sum_univ_three] using hq.2
    have hq2 : 0 ≤ q 2 := (hq.1 2).1
    have hm1 : q 0 - 2 * q 1 + q 2 ≤ -1 / 2 := by rw [← heq]; exact le_max_left _ _
    have hm2 : -2 * q 0 + q 1 + q 2 ≤ -1 / 2 := by rw [← heq]; exact le_max_right _ _
    ext i
    fin_cases i <;> simp <;> linarith

private theorem exists_notMem_of_card_two {B : Finset (Fin 3)} (hB : B.card = 2) :
    ∃ k : Fin 3, k ∉ B ∧ B = ({k} : Finset (Fin 3))ᶜ := by
  rcases Finset.card_eq_one.mp (by rw [Finset.card_compl, Fintype.card_fin, hB] : Bᶜ.card = 1)
    with ⟨k, hk⟩
  refine ⟨k, Finset.mem_compl.mp (by rw [hk]; exact Finset.mem_singleton_self k), ?_⟩
  rw [← compl_compl B, hk]

private theorem dualObjective_refutedLossF_ge_zero_on_block {B : Finset (Fin 3)}
    (hB : B.card = 2) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ cvarBlockSlice refutedProbVec refutedAlpha refutedQ0 B) :
    (0 : EReal) ≤ dualObjective refutedDomain refutedLossF q := by
  rw [mem_cvarBlockSlice_iff] at hq
  rw [dualObjective_refutedLossF_eq hq.1, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
    EReal.coe_le_coe_iff]
  have hsum : q 0 + q 1 + q 2 = 1 := by
    simpa [Fin.sum_univ_three] using (mem_cvarEnvelope_iff.mp hq.1).2
  rcases exists_notMem_of_card_two hB with ⟨k, hk, _⟩
  have hqk := hq.2 k hk
  rw [refutedQ0_apply] at hqk
  fin_cases k <;> simp at hqk
  · exact le_trans (by linarith) (le_max_right _ _)
  · exact le_trans (by linarith) (le_max_left _ _)
  · linarith [le_max_left (q 0 - 2 * q 1 + q 2) (-2 * q 0 + q 1 + q 2),
      le_max_right (q 0 - 2 * q 1 + q 2) (-2 * q 0 + q 1 + q 2)]

/-- Variational block-proximal stalling: for every 2-element block `B` and every step size
$\gamma > 0$, `refutedQ0` is the unique minimizer of $\gamma \varphi(q) + D_\psi(q, q^0)$ over
the block slice $\mathcal{Q}_{\mathcal{B}}(q^0)$. -/
theorem refutedQ0_unique_block_prox_min {B : Finset (Fin 3)} (hB : B.card = 2)
    {γ : ℝ} (hγ : 0 < γ) :
    IsMinOn
        (fun q ↦ (γ : EReal) * dualObjective refutedDomain refutedLossF q +
          (fermiDiracDiv refutedProbVec refutedAlpha q refutedQ0 : EReal))
        (cvarBlockSlice refutedProbVec refutedAlpha refutedQ0 B) refutedQ0 ∧
      ∀ q ∈ cvarBlockSlice refutedProbVec refutedAlpha refutedQ0 B, q ≠ refutedQ0 →
        (γ : EReal) * dualObjective refutedDomain refutedLossF refutedQ0 +
            (fermiDiracDiv refutedProbVec refutedAlpha refutedQ0 refutedQ0 : EReal) <
          (γ : EReal) * dualObjective refutedDomain refutedLossF q +
            (fermiDiracDiv refutedProbVec refutedAlpha q refutedQ0 : EReal) := by
  have hval0 :
      (γ : EReal) * dualObjective refutedDomain refutedLossF refutedQ0 +
        (fermiDiracDiv refutedProbVec refutedAlpha refutedQ0 refutedQ0 : EReal) = 0 := by
    rw [dualObjective_refutedLossF_q0, refutedQ0_fermiDiracDiv_self]; simp
  have hstrict :
      ∀ q ∈ cvarBlockSlice refutedProbVec refutedAlpha refutedQ0 B, q ≠ refutedQ0 →
        (0 : EReal) <
          (γ : EReal) * dualObjective refutedDomain refutedLossF q +
            (fermiDiracDiv refutedProbVec refutedAlpha q refutedQ0 : EReal) := by
    intro q hq hne
    have hphi := dualObjective_refutedLossF_ge_zero_on_block hB hq
    have hDpos := fermiDiracDiv_pos_of_ne (mem_cvarBlockSlice_iff.mp hq).1
      refutedQ0_mem_cvarEnvelopeInt hne
    rw [dualObjective_refutedLossF_eq (mem_cvarBlockSlice_iff.mp hq).1] at hphi ⊢
    rw [← EReal.coe_mul, ← EReal.coe_add, show (0 : EReal) = ((0 : ℝ) : EReal) from rfl,
      EReal.coe_lt_coe_iff]
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff] at hphi
    nlinarith
  refine ⟨fun q hq ↦ ?_, fun q hq hne ↦ by rw [hval0]; exact hstrict q hq hne⟩
  rw [Set.mem_ofPred_eq]; dsimp only
  rw [hval0]
  by_cases hne : q = refutedQ0
  · rw [hne, hval0]
  · exact (hstrict q hq hne).le

/-- Primal-dual block-proximal consistency: for every 2-element block `B` and every $\gamma > 0$,
there exists an exact global minimizer $(\hat{x}, \hat{t}) \in \mathcal{X} \times \mathbb{R}$ of
`blockSubproblemObj` whose block dual update `qBlockUpdateMap` returns `refutedQ0`. -/
theorem refutedQ0_block_subproblem_fixed_point {B : Finset (Fin 3)} (hB : B.card = 2)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ xHat ∈ refutedDomain, ∃ tHat : ℝ,
      (∀ x ∈ refutedDomain, ∀ t : ℝ,
        blockSubproblemObj refutedProbVec refutedAlpha γ refutedQ0 B refutedLossF xHat tHat ≤
          blockSubproblemObj refutedProbVec refutedAlpha γ refutedQ0 B refutedLossF x t) ∧
      qBlockUpdateMap refutedProbVec refutedAlpha γ refutedQ0 B refutedLossF xHat tHat =
        refutedQ0 := by
  have hr_ne : ∀ i : Fin 3, refutedQ0 i ≠ 0 := fun _ ↦ by norm_num [refutedQ0_apply]
  have hlb : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ t : ℝ,
      (1 / γ) * Real.log 3 ≤
        blockSubproblemObj refutedProbVec refutedAlpha γ refutedQ0 B refutedLossF x t := by
    intro x t
    rw [blockSubproblemObj_eq_sum hr_ne]
    have hB_ge :
        ∑ i ∈ B, ((1 / (2 * γ)) * Real.log 3 + (1 / 3 : ℝ) * (refutedLossF x i - t)) ≤
          (1 / (γ * (1 - refutedAlpha))) *
            ∑ i ∈ B, refutedProbVec i *
              logexpComp refutedProbVec refutedAlpha γ refutedQ0 refutedLossF x t i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [logexpComp_def, refutedQ0_fermiDiracGrad i, Real.exp_add,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), refutedProbVec_apply, refutedAlpha_def]
      have hcoeff : 1 / (γ * (1 - 1 / 3)) * (1 / 3) = 1 / (2 * γ) := by
        field_simp [hγ.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left (log_one_add_two_exp_ge (γ * (refutedLossF x i - t)))
        (by positivity : (0 : ℝ) ≤ 1 / (2 * γ))
      have hring : (1 / (2 * γ)) * (Real.log 3 + (2 / 3) * (γ * (refutedLossF x i - t))) =
          (1 / (2 * γ)) * Real.log 3 + (1 / 3) * (refutedLossF x i - t) := by
        field_simp [hγ.ne']
      rw [hring] at hmul
      rwa [← mul_assoc, hcoeff]
    have hsumB :
        ∑ i ∈ B, ((1 / (2 * γ)) * Real.log 3 + (1 / 3 : ℝ) * (refutedLossF x i - t)) =
          (1 / γ) * Real.log 3 + ∑ i ∈ B, (1 / 3 : ℝ) * (refutedLossF x i - t) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hB, nsmul_eq_mul]; ring
    have htotal :
        t + (∑ i ∈ Bᶜ, refutedQ0 i * (refutedLossF x i - t)) +
            ∑ i ∈ B, (1 / 3 : ℝ) * (refutedLossF x i - t) = 0 := by
      have hcompl :
          (∑ i ∈ Bᶜ, (1 / 3 : ℝ) * (refutedLossF x i - t)) +
            ∑ i ∈ B, (1 / 3 : ℝ) * (refutedLossF x i - t) =
            ∑ i : Fin 3, (1 / 3 : ℝ) * (refutedLossF x i - t) := by
        rw [add_comm]; exact Finset.sum_add_sum_compl B _
      simp only [refutedQ0_apply]
      rw [add_assoc, hcompl, Fin.sum_univ_three]
      simp only [refutedLossF_apply_zero, refutedLossF_apply_one, refutedLossF_apply_two]; ring
    linarith
  have hfix : ∀ (xHat : EuclideanSpace ℝ (Fin 1)) (tHat : ℝ),
      (∀ i ∈ B, refutedLossF xHat i = tHat) →
      (blockSubproblemObj refutedProbVec refutedAlpha γ refutedQ0 B refutedLossF xHat tHat =
          (1 / γ) * Real.log 3) ∧
        qBlockUpdateMap refutedProbVec refutedAlpha γ refutedQ0 B refutedLossF xHat tHat =
          refutedQ0 := by
    intro xHat tHat hmatch
    constructor
    · rw [blockSubproblemObj_eq_sum hr_ne]
      have hterm : ∀ i ∈ B,
          refutedProbVec i *
            logexpComp refutedProbVec refutedAlpha γ refutedQ0 refutedLossF xHat tHat i =
          (1 / 3 : ℝ) * Real.log 3 := by
        intro i hi
        rw [refutedProbVec_apply, logexpComp_def, refutedQ0_fermiDiracGrad i, hmatch i hi, sub_self,
          mul_zero, add_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hsumB :
          (1 / (γ * (1 - refutedAlpha))) *
              ∑ i ∈ B, refutedProbVec i *
                logexpComp refutedProbVec refutedAlpha γ refutedQ0 refutedLossF xHat tHat i =
            (1 / γ) * Real.log 3 := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hB, nsmul_eq_mul, refutedAlpha_def]
        field_simp [hγ.ne']; ring
      have hsumBc : tHat + ∑ i ∈ Bᶜ, refutedQ0 i * (refutedLossF xHat i - tHat) = 0 := by
        have hcompl := Finset.sum_add_sum_compl B
          (fun i : Fin 3 ↦ (1 / 3 : ℝ) * (refutedLossF xHat i - tHat))
        have hzeroB : ∑ i ∈ B, (1 / 3 : ℝ) * (refutedLossF xHat i - tHat) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rw [hmatch i hi, sub_self, mul_zero]
        rw [hzeroB, zero_add] at hcompl
        simp only [refutedQ0_apply]
        rw [hcompl, Fin.sum_univ_three]
        simp only [refutedLossF_apply_zero, refutedLossF_apply_one, refutedLossF_apply_two]; ring
      linarith
    · ext i
      rw [qBlockUpdateMap_apply]
      split_ifs with hi
      · rw [qUpdateMap_apply, hmatch i hi, sub_self, mul_zero, add_zero]
        have hcomp := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
          (fermiDiracSigmoid_comp_grad (p := refutedProbVec) (α := refutedAlpha)
            (r := refutedQ0) (by
              rw [interior_cvarBox]
              intro j; rw [refutedQ0_apply, refuted_upper_bound]; constructor <;> norm_num))
        simpa [fermiDiracSigmoid_apply] using hcomp
      · rfl
  rcases exists_notMem_of_card_two hB with ⟨k, _, hBeq⟩
  fin_cases k
  · refine ⟨0, by simp [mem_refutedDomain_iff], -1, ?_⟩
    obtain ⟨hval, hupd⟩ := hfix 0 (-1) fun i hi ↦ by
      rw [hBeq, Finset.mem_compl, Finset.mem_singleton] at hi
      fin_cases i <;> simp_all
    exact ⟨fun x _ t ↦ by rw [hval]; exact hlb x t, hupd⟩
  · let x1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    refine ⟨x1, by simp [x1, mem_refutedDomain_iff], -1, ?_⟩
    obtain ⟨hval, hupd⟩ := hfix x1 (-1) fun i hi ↦ by
      rw [hBeq, Finset.mem_compl, Finset.mem_singleton] at hi
      fin_cases i <;> simp_all [x1]; norm_num
    exact ⟨fun x _ t ↦ by rw [hval]; exact hlb x t, hupd⟩
  · let xHalf : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    refine ⟨xHalf, by simp [xHalf, mem_refutedDomain_iff]; norm_num, 1 / 2, ?_⟩
    obtain ⟨hval, hupd⟩ := hfix xHalf (1 / 2) fun i hi ↦ by
      rw [hBeq, Finset.mem_compl, Finset.mem_singleton] at hi
      fin_cases i <;> simp_all [xHalf] <;> norm_num
    exact ⟨fun x _ t ↦ by rw [hval]; exact hlb x t, hupd⟩

/-! ### Non-Vacuity and Formal Disproofs of Section 3.3 Convergence Theorems -/

private theorem refuted_exact_subprob_step (k : ℕ) (ω : ℕ → Fin 3) :
    ∃ xHat ∈ refutedDomain, ∃ tHat : ℝ,
      (∀ x ∈ refutedDomain, ∀ t : ℝ,
        blockSubproblemObj refutedProbVec refutedAlpha 1 refutedQ0
            (refutedBlockProcess k ω) refutedLossF xHat tHat ≤
          blockSubproblemObj refutedProbVec refutedAlpha 1 refutedQ0
            (refutedBlockProcess k ω) refutedLossF x t) ∧
      refutedQ0 = qBlockUpdateMap refutedProbVec refutedAlpha 1 refutedQ0
        (refutedBlockProcess k ω) refutedLossF xHat tHat := by
  rcases refutedQ0_block_subproblem_fixed_point (card_refutedBlockProcess k ω) zero_lt_one with
    ⟨xHat, hxHat, tHat, hmin, hupd⟩
  exact ⟨xHat, hxHat, tHat, hmin, hupd.symm⟩

private theorem refuted_sum_one_tendsto :
    Tendsto (fun k ↦ ∑ _ ∈ Finset.range k, (1 : ℝ)) atTop atTop := by
  simpa using tendsto_natCast_atTop_atTop (R := ℝ)

/-- Non-vacuity witness showing that all standing and local hypotheses of the Section 3.3
block-proximal convergence theorems hold simultaneously on a genuine i.i.d. random-block
probability space with smooth affine losses and exact subproblem solves. -/
theorem refuted_block_prox_standing_hypotheses_nonvacuous :
    ∃ (p : Fin 3 → ℝ) (α : ℝ) (X_set : Set (EuclideanSpace ℝ (Fin 1)))
      (F : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ)
      (q0 qStar : EuclideanSpace ℝ (Fin 3))
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (B : ℕ → Ω → Finset (Fin 3)) (γ : ℕ → ℝ) (q : ℕ → Ω → EuclideanSpace ℝ (Fin 3)),
      IsPositiveProbVec p ∧
      α ∈ Set.Ioo (0 : ℝ) 1 ∧
      X_set.Nonempty ∧ IsClosed X_set ∧ IsCompact X_set ∧ Convex ℝ X_set ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ F x i) ∧ ConvexOn ℝ X_set (fun x ↦ F x i) ∧
        LipschitzWith 3 (fun x ↦ F x i)) ∧
      q0 ∈ cvarEnvelopeInt p α ∧
      qStar ∈ cvarEnvelope p α ∧ IsMinOn (dualObjective X_set F) (cvarEnvelope p α) qStar ∧
      IsProbabilityMeasure μ ∧
      iIndepFun B μ ∧
      (∀ k ω, (B k ω).card = 2) ∧
      (∀ k i, 0 < μ {ω | i ∈ B k ω}) ∧
      (∀ k, 0 < γ k) ∧
      Tendsto (fun k ↦ ∑ j ∈ Finset.range k, γ j) atTop atTop ∧
      (∀ ω, q 0 ω = q0) ∧
      (∀ k ω, q k ω ∈ cvarEnvelopeInt p α) ∧
      (∀ k ω,
        IsMinOn (fun z ↦ (γ k : EReal) * dualObjective X_set F z +
          (fermiDiracDiv p α z (q k ω) : EReal))
          (cvarBlockSlice p α (q k ω) (B k ω)) (q (k + 1) ω)) ∧
      (∀ k ω, ∃ xHat ∈ X_set, ∃ tHat : ℝ,
        (∀ x ∈ X_set, ∀ t : ℝ,
          blockSubproblemObj p α (γ k) (q k ω) (B k ω) F xHat tHat ≤
            blockSubproblemObj p α (γ k) (q k ω) (B k ω) F x t) ∧
        q (k + 1) ω = qBlockUpdateMap p α (γ k) (q k ω) (B k ω) F xHat tHat) :=
  ⟨refutedProbVec, refutedAlpha, refutedDomain, refutedLossF, refutedQ0, refutedQStar,
    ℕ → Fin 3, inferInstance, refutedBlockMeasure, refutedBlockProcess,
    fun _ ↦ (1 : ℝ), fun _ _ ↦ refutedQ0,
    refutedProbVec_isPositiveProbVec, refutedAlpha_mem_Ioo, refutedDomain_nonempty,
    isClosed_refutedDomain, isCompact_refutedDomain, convex_refutedDomain,
    fun i ↦ ⟨contDiff_refutedLossF i, convexOn_refutedLossF i, lipschitzWith_refutedLossF i⟩,
    refutedQ0_mem_cvarEnvelopeInt, refutedQStar_mem_cvarEnvelope,
    refutedQStar_unique_min_dualObjective.1, isProbabilityMeasure_refutedBlockMeasure,
    iIndepFun_refutedBlockProcess, card_refutedBlockProcess, refutedBlockMeasure_mem_pos,
    fun _ ↦ zero_lt_one, refuted_sum_one_tendsto, fun _ ↦ rfl,
    fun _ _ ↦ refutedQ0_mem_cvarEnvelopeInt,
    fun k ω ↦ (refutedQ0_unique_block_prox_min (card_refutedBlockProcess k ω) zero_lt_one).1,
    refuted_exact_subprob_step⟩

/-- Formal disproof of the claimed function-value convergence rate in Section 3.3
(`th:blockproxcovfvalues`, eq. `eq:BregmanConvergence_Block`) under all standing and local
hypotheses. -/
theorem disproof_blockproxcovfvalues_rate :
    ¬ (∀ (n d : ℕ) (p : Fin n → ℝ) (α : ℝ) (X_set : Set (EuclideanSpace ℝ (Fin d)))
        (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
        (q0 qStar : EuclideanSpace ℝ (Fin n))
        (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℕ → Ω → Finset (Fin n)) (γ : ℕ → ℝ) (q : ℕ → Ω → EuclideanSpace ℝ (Fin n)),
        IsPositiveProbVec p →
        α ∈ Set.Ioo (0 : ℝ) 1 →
        X_set.Nonempty → IsClosed X_set → IsCompact X_set → Convex ℝ X_set →
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ F x i) ∧ ConvexOn ℝ X_set (fun x ↦ F x i)) →
        q0 ∈ cvarEnvelopeInt p α →
        qStar ∈ cvarEnvelope p α →
        IsMinOn (dualObjective X_set F) (cvarEnvelope p α) qStar →
        iIndepFun B μ →
        (∀ k ω, 2 ≤ (B k ω).card) →
        (∀ k i, 0 < μ {ω | i ∈ B k ω}) →
        (∀ k, 0 < γ k) →
        Tendsto (fun k ↦ ∑ j ∈ Finset.range k, γ j) atTop atTop →
        (∀ ω, q 0 ω = q0) →
        (∀ k ω, q k ω ∈ cvarEnvelopeInt p α) →
        (∀ k ω,
          IsMinOn (fun z ↦ (γ k : EReal) * dualObjective X_set F z +
            (fermiDiracDiv p α z (q k ω) : EReal))
            (cvarBlockSlice p α (q k ω) (B k ω)) (q (k + 1) ω)) →
        (∀ k ω, ∃ xHat ∈ X_set, ∃ tHat : ℝ,
          (∀ x ∈ X_set, ∀ t : ℝ,
            blockSubproblemObj p α (γ k) (q k ω) (B k ω) F xHat tHat ≤
              blockSubproblemObj p α (γ k) (q k ω) (B k ω) F x t) ∧
          q (k + 1) ω = qBlockUpdateMap p α (γ k) (q k ω) (B k ω) F xHat tHat) →
        ∀ k, 1 ≤ k → ∀ᵐ ω ∂μ,
          (dualObjective X_set F (q k ω)).toReal - (dualObjective X_set F qStar).toReal ≤
            fermiDiracDiv p α qStar q0 / ∑ j ∈ Finset.range k, γ j) := by
  intro hclaim
  let : IsProbabilityMeasure refutedBlockMeasure := isProbabilityMeasure_refutedBlockMeasure
  have hrate := hclaim 3 1 refutedProbVec refutedAlpha refutedDomain refutedLossF
    refutedQ0 refutedQStar (ℕ → Fin 3) refutedBlockMeasure refutedBlockProcess
    (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ refutedQ0)
    refutedProbVec_isPositiveProbVec refutedAlpha_mem_Ioo
    refutedDomain_nonempty isClosed_refutedDomain isCompact_refutedDomain convex_refutedDomain
    (fun i ↦ ⟨contDiff_refutedLossF i, convexOn_refutedLossF i⟩)
    refutedQ0_mem_cvarEnvelopeInt refutedQStar_mem_cvarEnvelope
    refutedQStar_unique_min_dualObjective.1 iIndepFun_refutedBlockProcess
    (fun k ω ↦ (card_refutedBlockProcess k ω).ge) refutedBlockMeasure_mem_pos
    (fun _ ↦ zero_lt_one) refuted_sum_one_tendsto
    (fun _ ↦ rfl) (fun _ _ ↦ refutedQ0_mem_cvarEnvelopeInt)
    (fun k ω ↦ (refutedQ0_unique_block_prox_min (card_refutedBlockProcess k ω) zero_lt_one).1)
    refuted_exact_subprob_step 2 (by omega)
  rcases hrate.exists with ⟨_, hle⟩
  rw [dualObjective_refutedLossF_q0, dualObjective_refutedLossF_qStar] at hle
  simp only [EReal.toReal_zero, EReal.toReal_coe, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hle
  linarith [fermiDiracDiv_refutedQStar_refutedQ0_lt_one]

/-- Formal disproof of the claimed function-value convergence limit in Section 3.3
(`th:blockproxcovfvalues`) under all standing and local hypotheses. -/
theorem disproof_blockproxcovfvalues_limit :
    ¬ (∀ (n d : ℕ) (p : Fin n → ℝ) (α : ℝ) (X_set : Set (EuclideanSpace ℝ (Fin d)))
        (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
        (q0 qStar : EuclideanSpace ℝ (Fin n))
        (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℕ → Ω → Finset (Fin n)) (γ : ℕ → ℝ) (q : ℕ → Ω → EuclideanSpace ℝ (Fin n)),
        IsPositiveProbVec p →
        α ∈ Set.Ioo (0 : ℝ) 1 →
        X_set.Nonempty → IsClosed X_set → IsCompact X_set → Convex ℝ X_set →
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ F x i) ∧ ConvexOn ℝ X_set (fun x ↦ F x i)) →
        q0 ∈ cvarEnvelopeInt p α →
        qStar ∈ cvarEnvelope p α →
        IsMinOn (dualObjective X_set F) (cvarEnvelope p α) qStar →
        iIndepFun B μ →
        (∀ k ω, 2 ≤ (B k ω).card) →
        (∀ k i, 0 < μ {ω | i ∈ B k ω}) →
        (∀ k, 0 < γ k) →
        Tendsto (fun k ↦ ∑ j ∈ Finset.range k, γ j) atTop atTop →
        (∀ ω, q 0 ω = q0) →
        (∀ k ω, q k ω ∈ cvarEnvelopeInt p α) →
        (∀ k ω,
          IsMinOn (fun z ↦ (γ k : EReal) * dualObjective X_set F z +
            (fermiDiracDiv p α z (q k ω) : EReal))
            (cvarBlockSlice p α (q k ω) (B k ω)) (q (k + 1) ω)) →
        (∀ k ω, ∃ xHat ∈ X_set, ∃ tHat : ℝ,
          (∀ x ∈ X_set, ∀ t : ℝ,
            blockSubproblemObj p α (γ k) (q k ω) (B k ω) F xHat tHat ≤
              blockSubproblemObj p α (γ k) (q k ω) (B k ω) F x t) ∧
          q (k + 1) ω = qBlockUpdateMap p α (γ k) (q k ω) (B k ω) F xHat tHat) →
        ∀ᵐ ω ∂μ,
          Tendsto (fun k ↦ (dualObjective X_set F (q k ω)).toReal) atTop
            (𝓝 (dualObjective X_set F qStar).toReal)) := by
  intro hclaim
  let : IsProbabilityMeasure refutedBlockMeasure := isProbabilityMeasure_refutedBlockMeasure
  have hlim := hclaim 3 1 refutedProbVec refutedAlpha refutedDomain refutedLossF
    refutedQ0 refutedQStar (ℕ → Fin 3) refutedBlockMeasure refutedBlockProcess
    (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ refutedQ0)
    refutedProbVec_isPositiveProbVec refutedAlpha_mem_Ioo
    refutedDomain_nonempty isClosed_refutedDomain isCompact_refutedDomain convex_refutedDomain
    (fun i ↦ ⟨contDiff_refutedLossF i, convexOn_refutedLossF i⟩)
    refutedQ0_mem_cvarEnvelopeInt refutedQStar_mem_cvarEnvelope
    refutedQStar_unique_min_dualObjective.1 iIndepFun_refutedBlockProcess
    (fun k ω ↦ (card_refutedBlockProcess k ω).ge) refutedBlockMeasure_mem_pos
    (fun _ ↦ zero_lt_one) refuted_sum_one_tendsto
    (fun _ ↦ rfl) (fun _ _ ↦ refutedQ0_mem_cvarEnvelopeInt)
    (fun k ω ↦ (refutedQ0_unique_block_prox_min (card_refutedBlockProcess k ω) zero_lt_one).1)
    refuted_exact_subprob_step
  rcases hlim.exists with ⟨_, htend⟩
  rw [dualObjective_refutedLossF_q0, dualObjective_refutedLossF_qStar] at htend
  simp only [EReal.toReal_zero, EReal.toReal_coe] at htend
  have heq : (0 : ℝ) = -1 / 2 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at heq

/-- Combined formal disproof of `th:blockproxcovfvalues` (both the rate inequality and the
function-value convergence limit fail simultaneously under all standing and local hypotheses). -/
theorem disproof_blockproxcovfvalues :
    ¬ (∀ (n d : ℕ) (p : Fin n → ℝ) (α : ℝ) (X_set : Set (EuclideanSpace ℝ (Fin d)))
        (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
        (q0 qStar : EuclideanSpace ℝ (Fin n))
        (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℕ → Ω → Finset (Fin n)) (γ : ℕ → ℝ) (q : ℕ → Ω → EuclideanSpace ℝ (Fin n)),
        IsPositiveProbVec p →
        α ∈ Set.Ioo (0 : ℝ) 1 →
        X_set.Nonempty → IsClosed X_set → IsCompact X_set → Convex ℝ X_set →
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ F x i) ∧ ConvexOn ℝ X_set (fun x ↦ F x i)) →
        q0 ∈ cvarEnvelopeInt p α →
        qStar ∈ cvarEnvelope p α →
        IsMinOn (dualObjective X_set F) (cvarEnvelope p α) qStar →
        iIndepFun B μ →
        (∀ k ω, 2 ≤ (B k ω).card) →
        (∀ k i, 0 < μ {ω | i ∈ B k ω}) →
        (∀ k, 0 < γ k) →
        Tendsto (fun k ↦ ∑ j ∈ Finset.range k, γ j) atTop atTop →
        (∀ ω, q 0 ω = q0) →
        (∀ k ω, q k ω ∈ cvarEnvelopeInt p α) →
        (∀ k ω,
          IsMinOn (fun z ↦ (γ k : EReal) * dualObjective X_set F z +
            (fermiDiracDiv p α z (q k ω) : EReal))
            (cvarBlockSlice p α (q k ω) (B k ω)) (q (k + 1) ω)) →
        (∀ k ω, ∃ xHat ∈ X_set, ∃ tHat : ℝ,
          (∀ x ∈ X_set, ∀ t : ℝ,
            blockSubproblemObj p α (γ k) (q k ω) (B k ω) F xHat tHat ≤
              blockSubproblemObj p α (γ k) (q k ω) (B k ω) F x t) ∧
          q (k + 1) ω = qBlockUpdateMap p α (γ k) (q k ω) (B k ω) F xHat tHat) →
        (∀ k, 1 ≤ k → ∀ᵐ ω ∂μ,
          (dualObjective X_set F (q k ω)).toReal - (dualObjective X_set F qStar).toReal ≤
            fermiDiracDiv p α qStar q0 / ∑ j ∈ Finset.range k, γ j) ∧
        (∀ᵐ ω ∂μ,
          Tendsto (fun k ↦ (dualObjective X_set F (q k ω)).toReal) atTop
            (𝓝 (dualObjective X_set F qStar).toReal))) :=
  fun h ↦ disproof_blockproxcovfvalues_limit fun n d p α X_set F q0 qStar Ω _ μ _ B γ q
      hp hα hne hcl hcp hcv hF hq0 hqS hmin hind hcard hpos hγ hdiv h0 hint hvar hpd ↦
    (h n d p α X_set F q0 qStar Ω μ B γ q hp hα hne hcl hcp hcv hF hq0 hqS hmin hind hcard
      hpos hγ hdiv h0 hint hvar hpd).2

/-- Formal disproof of `th:blockproxconvergence` (almost-sure $\ell_1$ convergence of the iterates
to a random dual minimizer) under all standing and local hypotheses. -/
theorem disproof_blockproxconvergence :
    ¬ (∀ (n d : ℕ) (p : Fin n → ℝ) (α : ℝ) (X_set : Set (EuclideanSpace ℝ (Fin d)))
        (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
        (q0 : EuclideanSpace ℝ (Fin n))
        (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (B : ℕ → Ω → Finset (Fin n)) (γ : ℕ → ℝ) (q : ℕ → Ω → EuclideanSpace ℝ (Fin n)),
        IsPositiveProbVec p →
        α ∈ Set.Ioo (0 : ℝ) 1 →
        X_set.Nonempty → IsClosed X_set → IsCompact X_set → Convex ℝ X_set →
        (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ F x i) ∧ ConvexOn ℝ X_set (fun x ↦ F x i)) →
        q0 ∈ cvarEnvelopeInt p α →
        iIndepFun B μ →
        (∀ k ω, 2 ≤ (B k ω).card) →
        (∀ k i, 0 < μ {ω | i ∈ B k ω}) →
        (∀ k, 0 < γ k) →
        Tendsto (fun k ↦ ∑ j ∈ Finset.range k, γ j) atTop atTop →
        (∀ ω, q 0 ω = q0) →
        (∀ k ω, q k ω ∈ cvarEnvelopeInt p α) →
        (∀ k ω,
          IsMinOn (fun z ↦ (γ k : EReal) * dualObjective X_set F z +
            (fermiDiracDiv p α z (q k ω) : EReal))
            (cvarBlockSlice p α (q k ω) (B k ω)) (q (k + 1) ω)) →
        (∀ k ω, ∃ xHat ∈ X_set, ∃ tHat : ℝ,
          (∀ x ∈ X_set, ∀ t : ℝ,
            blockSubproblemObj p α (γ k) (q k ω) (B k ω) F xHat tHat ≤
              blockSubproblemObj p α (γ k) (q k ω) (B k ω) F x t) ∧
          q (k + 1) ω = qBlockUpdateMap p α (γ k) (q k ω) (B k ω) F xHat tHat) →
        ∃ qLim : Ω → EuclideanSpace ℝ (Fin n),
          ∀ᵐ ω ∂μ,
            qLim ω ∈ cvarEnvelope p α ∧
            IsMinOn (dualObjective X_set F) (cvarEnvelope p α) (qLim ω) ∧
            Tendsto (fun k ↦ l1Norm (q k ω - qLim ω)) atTop (𝓝 0)) := by
  intro hclaim
  let : IsProbabilityMeasure refutedBlockMeasure := isProbabilityMeasure_refutedBlockMeasure
  rcases hclaim 3 1 refutedProbVec refutedAlpha refutedDomain refutedLossF
    refutedQ0 (ℕ → Fin 3) refutedBlockMeasure refutedBlockProcess
    (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ refutedQ0)
    refutedProbVec_isPositiveProbVec refutedAlpha_mem_Ioo
    refutedDomain_nonempty isClosed_refutedDomain isCompact_refutedDomain convex_refutedDomain
    (fun i ↦ ⟨contDiff_refutedLossF i, convexOn_refutedLossF i⟩)
    refutedQ0_mem_cvarEnvelopeInt iIndepFun_refutedBlockProcess
    (fun k ω ↦ (card_refutedBlockProcess k ω).ge) refutedBlockMeasure_mem_pos
    (fun _ ↦ zero_lt_one) refuted_sum_one_tendsto
    (fun _ ↦ rfl) (fun _ _ ↦ refutedQ0_mem_cvarEnvelopeInt)
    (fun k ω ↦ (refutedQ0_unique_block_prox_min (card_refutedBlockProcess k ω) zero_lt_one).1)
    refuted_exact_subprob_step with ⟨qLim, hae⟩
  rcases hae.exists with ⟨ω, hmem, hmin, htend⟩
  have hval : dualObjective refutedDomain refutedLossF (qLim ω) =
      dualObjective refutedDomain refutedLossF refutedQStar :=
    le_antisymm (hmin refutedQStar_mem_cvarEnvelope)
      (refutedQStar_unique_min_dualObjective.1 hmem)
  rw [refutedQStar_unique_min_dualObjective.2 (qLim ω) hmem hval] at htend
  have hl1 : l1Norm (refutedQ0 - refutedQStar) = 2 / 3 := by
    rw [l1Norm_apply, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, refutedQ0_apply, refutedQStar_apply_zero, refutedQStar_apply_one,
      refutedQStar_apply_two]
    norm_num
  simp only [hl1] at htend
  have hzero : (2 / 3 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at hzero

/-! ### Counterexample 2: Smooth (Linear $\varphi$) Failure of Rate and 1-Step Fejér Descent -/

private theorem dualObjective_const_loss_eq {c : Fin 3 → ℝ}
    {F : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ} (hF : ∀ x, F x = c)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ cvarEnvelope refutedProbVec refutedAlpha) :
    dualObjective refutedDomain F q = ((-∑ i : Fin 3, q i * c i : ℝ) : EReal) := by
  rw [mem_cvarEnvelope_iff] at hq
  rw [dualObjective_def, ite_eq_left_iff.mpr fun h ↦ absurd hq.2 h]
  have hexp : ∀ x, discreteExpectation q (F x) = ∑ i : Fin 3, q i * c i := by
    intro x; rw [discreteExpectation_apply, hF x]
  have himg : (fun x ↦ (discreteExpectation q (F x) : EReal)) '' refutedDomain =
      {((∑ i : Fin 3, q i * c i : ℝ) : EReal)} := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩; simp only [Set.mem_singleton_iff]; rw [hexp x]
    · intro hy; rw [Set.mem_singleton_iff] at hy
      exact ⟨0, by simp [mem_refutedDomain_iff], by dsimp only; rw [hexp, hy]⟩
  rw [himg, csInf_singleton, ← EReal.coe_neg]

private theorem contDiff_convexOn_const_loss {c : Fin 3 → ℝ}
    {F : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ} (hF : ∀ x, F x = c) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ F x i) ∧ ConvexOn ℝ refutedDomain (fun x ↦ F x i) := by
  have heq : (fun x ↦ F x i) = fun _ ↦ c i := by ext x; rw [hF x]
  rw [heq]
  exact ⟨contDiff_const, convexOn_const _ convex_refutedDomain⟩

/-- Constant-in-$x$ loss $F(x, \cdot) = (1, 0, 0)$ giving the linear $C^\infty$ dual objective
$\varphi(q) = -q_0$. -/
noncomputable def smoothRateLossF (_ : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  ![1, 0, 0]

/-- Definitional unfolding of `smoothRateLossF`. -/
theorem smoothRateLossF_def (x : EuclideanSpace ℝ (Fin 1)) :
    smoothRateLossF x = ![1, 0, 0] := by rfl

/-- Zero-scenario evaluation of `smoothRateLossF`. -/
@[simp] theorem smoothRateLossF_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    smoothRateLossF x 0 = 1 := by rfl

/-- First-scenario evaluation of `smoothRateLossF`. -/
@[simp] theorem smoothRateLossF_apply_one (x : EuclideanSpace ℝ (Fin 1)) :
    smoothRateLossF x 1 = 0 := by rfl

/-- Second-scenario evaluation of `smoothRateLossF`. -/
@[simp] theorem smoothRateLossF_apply_two (x : EuclideanSpace ℝ (Fin 1)) :
    smoothRateLossF x 2 = 0 := by rfl

/-- Closed-form linear dual objective $\varphi(q) = -q_0$ for `smoothRateLossF`. -/
theorem dualObjective_smoothRateLossF_eq {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ cvarEnvelope refutedProbVec refutedAlpha) :
    dualObjective refutedDomain smoothRateLossF q = ((-q 0 : ℝ) : EReal) := by
  rw [dualObjective_const_loss_eq (F := smoothRateLossF) (c := ![1, 0, 0]) (fun _ ↦ rfl) hq,
    Fin.sum_univ_three]
  simp

/-- Even when $F$ is constant in $x$ and $\varphi(q) = -q_0$ is linear and $C^\infty$-smooth, the
1-step function-value rate inequality (`eq:BregmanConvergence_Block`) fails at $k = 1$ on the
2-element block $\mathcal{B}_0 = \{1, 2\}$ with $\gamma_0 = 6$. -/
theorem smooth_linear_block_prox_rate_fails :
    let B : Finset (Fin 3) := {1, 2}
    let γ : ℝ := 6
    B.card = 2 ∧
    0 < γ ∧
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ smoothRateLossF x i) ∧
      ConvexOn ℝ refutedDomain (fun x ↦ smoothRateLossF x i)) ∧
    IsMinOn (dualObjective refutedDomain smoothRateLossF)
      (cvarEnvelope refutedProbVec refutedAlpha) refutedQStar ∧
    IsMinOn (fun z ↦ (γ : EReal) * dualObjective refutedDomain smoothRateLossF z +
      (fermiDiracDiv refutedProbVec refutedAlpha z refutedQ0 : EReal))
      (cvarBlockSlice refutedProbVec refutedAlpha refutedQ0 B) refutedQ0 ∧
    (∃ xHat ∈ refutedDomain, ∃ tHat : ℝ,
      (∀ x ∈ refutedDomain, ∀ t : ℝ,
        blockSubproblemObj refutedProbVec refutedAlpha γ refutedQ0 B smoothRateLossF xHat tHat ≤
          blockSubproblemObj refutedProbVec refutedAlpha γ refutedQ0 B smoothRateLossF x t) ∧
      qBlockUpdateMap refutedProbVec refutedAlpha γ refutedQ0 B smoothRateLossF xHat tHat =
        refutedQ0) ∧
    fermiDiracDiv refutedProbVec refutedAlpha refutedQStar refutedQ0 / γ <
      (dualObjective refutedDomain smoothRateLossF refutedQ0).toReal -
        (dualObjective refutedDomain smoothRateLossF refutedQStar).toReal := by
  dsimp only
  have hBcard : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  refine ⟨hBcard, by norm_num, fun i ↦ contDiff_convexOn_const_loss (fun _ ↦ rfl) i,
    ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [Set.mem_ofPred_eq, dualObjective_smoothRateLossF_eq hq,
      dualObjective_smoothRateLossF_eq refutedQStar_mem_cvarEnvelope, EReal.coe_le_coe_iff]
    have hq0 := ((mem_cvarEnvelope_iff.mp hq).1 0).2
    rw [refuted_upper_bound] at hq0
    simp only [refutedQStar_apply_zero]; linarith
  · intro q hq
    have hq0eq : q 0 = 1 / 3 := by
      simpa [refutedQ0_apply] using (mem_cvarBlockSlice_iff.mp hq).2 0 (by decide)
    rw [Set.mem_ofPred_eq]; dsimp only
    rw [dualObjective_smoothRateLossF_eq (mem_cvarBlockSlice_iff.mp hq).1,
      dualObjective_smoothRateLossF_eq
        (cvarEnvelopeInt_subset_cvarEnvelope _ _ refutedQ0_mem_cvarEnvelopeInt),
      refutedQ0_fermiDiracDiv_self, hq0eq, refutedQ0_apply]
    have hDnn : 0 ≤ fermiDiracDiv refutedProbVec refutedAlpha q refutedQ0 := by
      by_cases hne : q = refutedQ0
      · subst hne; rw [refutedQ0_fermiDiracDiv_self]
      · exact (fermiDiracDiv_pos_of_ne (mem_cvarBlockSlice_iff.mp hq).1
          refutedQ0_mem_cvarEnvelopeInt hne).le
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · refine ⟨0, by simp [mem_refutedDomain_iff], 0, ?_, ?_⟩
    · have hr_ne : ∀ i : Fin 3, refutedQ0 i ≠ 0 := fun _ ↦ by norm_num [refutedQ0_apply]
      intro x _ t
      rw [blockSubproblemObj_eq_sum hr_ne, blockSubproblemObj_eq_sum hr_ne]
      have hcompl : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
      rw [hcompl]
      simp only [Finset.sum_singleton, refutedQ0_apply, smoothRateLossF_apply_zero, sub_zero,
        mul_one, zero_add]
      have hB0 :
          (1 / (6 * (1 - refutedAlpha))) *
              ∑ i ∈ ({1, 2} : Finset (Fin 3)), refutedProbVec i *
                logexpComp refutedProbVec refutedAlpha 6 refutedQ0 smoothRateLossF 0 0 i =
            (1 / 6 : ℝ) * Real.log 3 := by
        have hterm : ∀ i ∈ ({1, 2} : Finset (Fin 3)),
            refutedProbVec i *
              logexpComp refutedProbVec refutedAlpha 6 refutedQ0 smoothRateLossF 0 0 i =
            (1 / 3 : ℝ) * Real.log 3 := by
          intro i hi
          have hFi : smoothRateLossF 0 i = 0 := by fin_cases i <;> simp_all
          rw [refutedProbVec_apply, logexpComp_def, refutedQ0_fermiDiracGrad i, hFi, sub_self,
            mul_zero, add_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hBcard, nsmul_eq_mul, refutedAlpha_def]
        ring
      have hBt :
          (1 / 6 : ℝ) * Real.log 3 - (2 / 3 : ℝ) * t ≤
            (1 / (6 * (1 - refutedAlpha))) *
              ∑ i ∈ ({1, 2} : Finset (Fin 3)), refutedProbVec i *
                logexpComp refutedProbVec refutedAlpha 6 refutedQ0 smoothRateLossF x t i := by
        have hsum :
            ∑ i ∈ ({1, 2} : Finset (Fin 3)), ((1 / 12 : ℝ) * Real.log 3 - (1 / 3 : ℝ) * t) ≤
              (1 / (6 * (1 - refutedAlpha))) *
                ∑ i ∈ ({1, 2} : Finset (Fin 3)), refutedProbVec i *
                  logexpComp refutedProbVec refutedAlpha 6 refutedQ0 smoothRateLossF x t i := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hFi : smoothRateLossF x i = 0 := by fin_cases i <;> simp_all
          rw [logexpComp_def, refutedQ0_fermiDiracGrad i, hFi, zero_sub, Real.exp_add,
            Real.exp_log (by norm_num : (0 : ℝ) < 2), refutedProbVec_apply, refutedAlpha_def]
          have hmul := mul_le_mul_of_nonneg_left (log_one_add_two_exp_ge (6 * (-t)))
            (by norm_num : (0 : ℝ) ≤ 1 / 12)
          rw [← mul_assoc, show 1 / (6 * (1 - (1 / 3 : ℝ))) * (1 / 3) = 1 / 12 by norm_num]
          linarith
        rw [Finset.sum_const, hBcard, nsmul_eq_mul] at hsum
        linarith
      rw [hB0]; linarith
    · ext i
      rw [qBlockUpdateMap_apply]
      split_ifs with hi
      · have hFi : smoothRateLossF 0 i = 0 := by fin_cases i <;> simp_all
        rw [qUpdateMap_apply, hFi, sub_self, mul_zero, add_zero]
        have hcomp := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
          (fermiDiracSigmoid_comp_grad (p := refutedProbVec) (α := refutedAlpha)
            (r := refutedQ0) (by
              rw [interior_cvarBox]; intro j
              rw [refutedQ0_apply, refuted_upper_bound]; constructor <;> norm_num))
        simpa [fermiDiracSigmoid_apply] using hcomp
      · rfl
  · rw [dualObjective_smoothRateLossF_eq
        (cvarEnvelopeInt_subset_cvarEnvelope _ _ refutedQ0_mem_cvarEnvelopeInt),
      dualObjective_smoothRateLossF_eq refutedQStar_mem_cvarEnvelope]
    simp only [EReal.toReal_coe, refutedQ0_apply, refutedQStar_apply_zero]
    linarith [fermiDiracDiv_refutedQStar_refutedQ0_lt_one]

/-- Constant-in-$x$ loss $F(x, \cdot) = (2, 1, 0)$ giving the linear $C^\infty$ dual objective
$\varphi(q) = -(2 q_0 + q_1)$. -/
noncomputable def smoothFejerLossF (_ : EuclideanSpace ℝ (Fin 1)) : Fin 3 → ℝ :=
  ![2, 1, 0]

/-- Definitional unfolding of `smoothFejerLossF`. -/
theorem smoothFejerLossF_def (x : EuclideanSpace ℝ (Fin 1)) :
    smoothFejerLossF x = ![2, 1, 0] := by rfl

/-- Zero-scenario evaluation of `smoothFejerLossF`. -/
@[simp] theorem smoothFejerLossF_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    smoothFejerLossF x 0 = 2 := by rfl

/-- First-scenario evaluation of `smoothFejerLossF`. -/
@[simp] theorem smoothFejerLossF_apply_one (x : EuclideanSpace ℝ (Fin 1)) :
    smoothFejerLossF x 1 = 1 := by rfl

/-- Second-scenario evaluation of `smoothFejerLossF`. -/
@[simp] theorem smoothFejerLossF_apply_two (x : EuclideanSpace ℝ (Fin 1)) :
    smoothFejerLossF x 2 = 0 := by rfl

/-- Exact 1-step block-proximal iterate $q^1 = (5/12, 1/4, 1/3) \in \mathrm{int}\,\mathcal{Q}$
for `smoothFejerLossF` on block $\mathcal{B} = \{0, 1\}$ with $\gamma = \ln 5$. -/
noncomputable def smoothFejerQ1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (![5 / 12, 1 / 4, 1 / 3] : Fin 3 → ℝ)

/-- Definitional unfolding of `smoothFejerQ1`. -/
theorem smoothFejerQ1_def :
    smoothFejerQ1 = WithLp.toLp 2 (![5 / 12, 1 / 4, 1 / 3] : Fin 3 → ℝ) := by rfl

/-- Zero-coordinate evaluation of `smoothFejerQ1`. -/
@[simp] theorem smoothFejerQ1_apply_zero : smoothFejerQ1 0 = 5 / 12 := by rfl

/-- First-coordinate evaluation of `smoothFejerQ1`. -/
@[simp] theorem smoothFejerQ1_apply_one : smoothFejerQ1 1 = 1 / 4 := by rfl

/-- Second-coordinate evaluation of `smoothFejerQ1`. -/
@[simp] theorem smoothFejerQ1_apply_two : smoothFejerQ1 2 = 1 / 3 := by rfl

/-- Closed-form linear dual objective $\varphi(q) = -(2 q_0 + q_1)$ for `smoothFejerLossF`. -/
theorem dualObjective_smoothFejerLossF_eq {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ cvarEnvelope refutedProbVec refutedAlpha) :
    dualObjective refutedDomain smoothFejerLossF q = ((-(2 * q 0 + q 1) : ℝ) : EReal) := by
  rw [dualObjective_const_loss_eq (F := smoothFejerLossF) (c := ![2, 1, 0]) (fun _ ↦ rfl) hq,
    Fin.sum_univ_three]
  congr 1; simp; ring

private theorem log_one_add_five_exp_ge (s : ℝ) :
    Real.log 6 + (5 / 6 : ℝ) * s ≤ Real.log (1 + 5 * Real.exp s) := by
  set v : ℝ := Real.exp (s / 6)
  have hv : 0 < v := Real.exp_pos _
  have hv6 : v ^ 6 = Real.exp s := by
    rw [show v = Real.exp (s / 6) from rfl, ← Real.exp_nat_mul]; congr 1; ring
  have hv5 : v ^ 5 = Real.exp ((5 / 6 : ℝ) * s) := by
    rw [show v = Real.exp (s / 6) from rfl, ← Real.exp_nat_mul]; congr 1; ring
  have hpoly : 0 ≤ 1 + 5 * v ^ 6 - 6 * v ^ 5 := by
    rw [show 1 + 5 * v ^ 6 - 6 * v ^ 5 =
        (v - 1) ^ 2 * (5 * v ^ 4 + 4 * v ^ 3 + 3 * v ^ 2 + 2 * v + 1) by ring]
    exact mul_nonneg (sq_nonneg _) (by positivity)
  have hineq : 6 * Real.exp ((5 / 6 : ℝ) * s) ≤ 1 + 5 * Real.exp s := by
    rw [← hv5, ← hv6]; linarith
  have hlog := Real.log_le_log (by positivity) hineq
  rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog

private theorem log_one_add_exp_ge (s : ℝ) :
    Real.log 2 + (1 / 2 : ℝ) * s ≤ Real.log (1 + Real.exp s) := by
  set w : ℝ := Real.exp (s / 2)
  have hw2 : w ^ 2 = Real.exp s := by
    rw [show w = Real.exp (s / 2) from rfl, ← Real.exp_nat_mul]; congr 1; ring
  have hineq : 2 * Real.exp ((1 / 2 : ℝ) * s) ≤ 1 + Real.exp s := by
    have hsq : 0 ≤ (w - 1) ^ 2 := sq_nonneg _
    have hw : w = Real.exp ((1 / 2 : ℝ) * s) := by
      rw [show w = Real.exp (s / 2) from rfl]; congr 1; ring
    rw [← hw2, ← hw]; nlinarith
  have hlog := Real.log_le_log (by positivity) hineq
  rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog

/-- Even when $F$ is constant in $x$ and $\varphi(q) = -(2 q_0 + q_1)$ is linear and
$C^\infty$-smooth with unique global minimizer $q^\star = (1/2, 1/2, 0)$, the 1-step Bregman
Fejér descent inequality (`eq:1stepdescent`, `Sections/2_Algorithm_new.tex:904`) fails strictly
on block $\mathcal{B} = \{0, 1\}$ with $\gamma = \ln 5$: the exact block-proximal step
$q^1 = (5/12, 1/4, 1/3)$ strictly *increases* $D_\psi(q^\star, q^1)$ above
$D_\psi(q^\star, q^0)$. -/
theorem smooth_linear_block_prox_fejer_fails :
    let B : Finset (Fin 3) := {0, 1}
    let γ : ℝ := Real.log 5
    B.card = 2 ∧
    0 < γ ∧
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) ↦ smoothFejerLossF x i) ∧
      ConvexOn ℝ refutedDomain (fun x ↦ smoothFejerLossF x i)) ∧
    IsMinOn (dualObjective refutedDomain smoothFejerLossF)
      (cvarEnvelope refutedProbVec refutedAlpha) refutedQStar ∧
    (∀ q ∈ cvarEnvelope refutedProbVec refutedAlpha,
      dualObjective refutedDomain smoothFejerLossF q =
        dualObjective refutedDomain smoothFejerLossF refutedQStar → q = refutedQStar) ∧
    smoothFejerQ1 ∈ cvarEnvelopeInt refutedProbVec refutedAlpha ∧
    smoothFejerQ1 ∈ cvarBlockSlice refutedProbVec refutedAlpha refutedQ0 B ∧
    IsMinOn (fun z ↦ (γ : EReal) * dualObjective refutedDomain smoothFejerLossF z +
      (fermiDiracDiv refutedProbVec refutedAlpha z refutedQ0 : EReal))
      (cvarBlockSlice refutedProbVec refutedAlpha refutedQ0 B) smoothFejerQ1 ∧
    (∃ xHat ∈ refutedDomain, ∃ tHat : ℝ,
      (∀ x ∈ refutedDomain, ∀ t : ℝ,
        blockSubproblemObj refutedProbVec refutedAlpha γ refutedQ0 B smoothFejerLossF xHat tHat ≤
          blockSubproblemObj refutedProbVec refutedAlpha γ refutedQ0 B smoothFejerLossF x t) ∧
      qBlockUpdateMap refutedProbVec refutedAlpha γ refutedQ0 B smoothFejerLossF xHat tHat =
        smoothFejerQ1) ∧
    fermiDiracDiv refutedProbVec refutedAlpha refutedQStar refutedQ0 <
      fermiDiracDiv refutedProbVec refutedAlpha refutedQStar smoothFejerQ1 ∧
    ¬ (fermiDiracDiv refutedProbVec refutedAlpha refutedQStar smoothFejerQ1 ≤
      fermiDiracDiv refutedProbVec refutedAlpha refutedQStar refutedQ0 -
        fermiDiracDiv refutedProbVec refutedAlpha smoothFejerQ1 refutedQ0) := by
  dsimp only
  have hγ : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hq1_int : smoothFejerQ1 ∈ cvarEnvelopeInt refutedProbVec refutedAlpha := by
    rw [mem_cvarEnvelopeInt_iff]
    refine ⟨fun i ↦ ?_, by simp [Fin.sum_univ_three]; norm_num⟩
    rw [refuted_upper_bound]
    fin_cases i <;> simp <;> norm_num
  have hq1_slice : smoothFejerQ1 ∈ cvarBlockSlice refutedProbVec refutedAlpha refutedQ0 {0, 1} := by
    rw [mem_cvarBlockSlice_iff]
    refine ⟨cvarEnvelopeInt_subset_cvarEnvelope _ _ hq1_int, fun i hi ↦ ?_⟩
    fin_cases i <;> simp_all
  have hDinc : fermiDiracDiv refutedProbVec refutedAlpha refutedQStar refutedQ0 <
      fermiDiracDiv refutedProbVec refutedAlpha refutedQStar smoothFejerQ1 := by
    rw [fermiDiracDiv_def, fermiDiracDiv_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [fermiDiracDivComp_apply, refuted_upper_bound, refutedQStar_apply_zero,
      refutedQStar_apply_one, refutedQStar_apply_two, refutedQ0_apply, smoothFejerQ1_apply_zero,
      smoothFejerQ1_apply_one, smoothFejerQ1_apply_two]
    rw [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num]
    simp only [zero_mul, add_zero]
    rw [show (1 / 2 : ℝ) / (1 / 3) = 3 / 2 by norm_num,
      show (1 / 2 : ℝ) / (5 / 12) = 6 / 5 by norm_num, show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num]
    have hlog_lt : Real.log (3 / 2 : ℝ) + Real.log (3 / 2) < Real.log (6 / 5) + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have hD10 : 0 < fermiDiracDiv refutedProbVec refutedAlpha smoothFejerQ1 refutedQ0 := by
    refine fermiDiracDiv_pos_of_ne (cvarEnvelopeInt_subset_cvarEnvelope _ _ hq1_int)
      refutedQ0_mem_cvarEnvelopeInt ?_
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp only [smoothFejerQ1_apply_zero, refutedQ0_apply] at h0; norm_num at h0
  refine ⟨by decide, hγ, fun i ↦ contDiff_convexOn_const_loss (fun _ ↦ rfl) i,
    ?_, ?_, hq1_int, hq1_slice, ?_, ?_, hDinc, by linarith⟩
  · intro q hq
    rw [Set.mem_ofPred_eq, dualObjective_smoothFejerLossF_eq hq,
      dualObjective_smoothFejerLossF_eq refutedQStar_mem_cvarEnvelope, EReal.coe_le_coe_iff]
    have h0 := ((mem_cvarEnvelope_iff.mp hq).1 0).2
    have h1 := ((mem_cvarEnvelope_iff.mp hq).1 1).2
    rw [refuted_upper_bound] at h0 h1
    simp only [refutedQStar_apply_zero, refutedQStar_apply_one]; linarith
  · intro q hq heq
    rw [dualObjective_smoothFejerLossF_eq hq,
      dualObjective_smoothFejerLossF_eq refutedQStar_mem_cvarEnvelope,
      EReal.coe_eq_coe_iff] at heq
    have h0 := ((mem_cvarEnvelope_iff.mp hq).1 0).2
    have h1 := ((mem_cvarEnvelope_iff.mp hq).1 1).2
    have hsum : q 0 + q 1 + q 2 = 1 := by
      simpa [Fin.sum_univ_three] using (mem_cvarEnvelope_iff.mp hq).2
    rw [refuted_upper_bound] at h0 h1
    simp only [refutedQStar_apply_zero, refutedQStar_apply_one] at heq
    ext i; fin_cases i <;> simp <;> linarith
  · intro q hq
    rw [Set.mem_ofPred_eq]; dsimp only
    rw [dualObjective_smoothFejerLossF_eq (mem_cvarBlockSlice_iff.mp hq).1,
      dualObjective_smoothFejerLossF_eq (cvarEnvelopeInt_subset_cvarEnvelope _ _ hq1_int),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hq_box := (mem_cvarEnvelope_iff.mp (mem_cvarBlockSlice_iff.mp hq).1).1
    have hq_sum : q 0 + q 1 + q 2 = 1 := by
      simpa [Fin.sum_univ_three] using (mem_cvarEnvelope_iff.mp (mem_cvarBlockSlice_iff.mp hq).1).2
    have hq2 : q 2 = 1 / 3 := by
      simpa [refutedQ0_apply] using (mem_cvarBlockSlice_iff.mp hq).2 2 (by decide)
    have h3pt : fermiDiracDiv refutedProbVec refutedAlpha q refutedQ0 -
        fermiDiracDiv refutedProbVec refutedAlpha smoothFejerQ1 refutedQ0 =
        fermiDiracDiv refutedProbVec refutedAlpha q smoothFejerQ1 +
          Real.log 5 * (q 0 - 5 / 12) := by
      rw [fermiDiracDiv_def, fermiDiracDiv_def, fermiDiracDiv_def, Fin.sum_univ_three,
        Fin.sum_univ_three, Fin.sum_univ_three]
      have htp0 := fermiDiracDivComp_three_point (u := 1 / 2) (q := q 0) (s := 5 / 12)
        (r := 1 / 3) (hq_box 0).1 (by rw [← refuted_upper_bound 0]; exact (hq_box 0).2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have htp1 := fermiDiracDivComp_three_point (u := 1 / 2) (q := q 1) (s := 1 / 4)
        (r := 1 / 3) (hq_box 1).1 (by rw [← refuted_upper_bound 1]; exact (hq_box 1).2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hl0 : Real.log ((5 / 12 : ℝ) / (1 / 2 - 5 / 12)) -
          Real.log ((1 / 3 : ℝ) / (1 / 2 - 1 / 3)) = Real.log 5 - Real.log 2 := by
        congr 1 <;> [norm_num; norm_num]
      have hl1 : Real.log ((1 / 4 : ℝ) / (1 / 2 - 1 / 4)) -
          Real.log ((1 / 3 : ℝ) / (1 / 2 - 1 / 3)) = -Real.log 2 := by
        rw [show (1 / 4 : ℝ) / (1 / 2 - 1 / 4) = 1 by norm_num, Real.log_one, zero_sub]
        congr 1; norm_num
      rw [hl0] at htp0; rw [hl1] at htp1
      simp only [refuted_upper_bound, refutedQ0_apply, smoothFejerQ1_apply_zero,
        smoothFejerQ1_apply_one, smoothFejerQ1_apply_two]
      have h2eq : fermiDiracDivComp (1 / 2) (q 2) (1 / 3) = 0 := by
        rw [hq2, fermiDiracDivComp_apply, show (1 / 3 : ℝ) / (1 / 3) = 1 by norm_num,
          show ((1 / 2 : ℝ) - 1 / 3) / (1 / 2 - 1 / 3) = 1 by norm_num, Real.log_one]; ring
      have h2s : fermiDiracDivComp (1 / 2) (1 / 3) (1 / 3) = 0 := by
        rw [fermiDiracDivComp_apply, show (1 / 3 : ℝ) / (1 / 3) = 1 by norm_num,
          show ((1 / 2 : ℝ) - 1 / 3) / (1 / 2 - 1 / 3) = 1 by norm_num, Real.log_one]; ring
      rw [h2eq, h2s]
      have hlog_cancel :
          (Real.log 5 - Real.log 2) * (q 0 - 5 / 12) + -Real.log 2 * (q 1 - 1 / 4) =
            Real.log 5 * (q 0 - 5 / 12) := by
        rw [show q 1 - 1 / 4 = -(q 0 - 5 / 12) by linarith]; ring
      linarith
    have hDnn : 0 ≤ fermiDiracDiv refutedProbVec refutedAlpha q smoothFejerQ1 := by
      by_cases hne : q = smoothFejerQ1
      · subst hne
        rw [fermiDiracDiv_self _ _ _ (fun i ↦ ((mem_cvarEnvelopeInt_iff.mp hq1_int).1 i).1)
          (fun i ↦ ((mem_cvarEnvelopeInt_iff.mp hq1_int).1 i).2)]
      · exact (fermiDiracDiv_pos_of_ne (mem_cvarBlockSlice_iff.mp hq).1 hq1_int hne).le
    simp only [smoothFejerQ1_apply_zero, smoothFejerQ1_apply_one]
    have hlin : -(2 * q 0 + q 1) - (-(2 * (5 / 12 : ℝ) + 1 / 4)) = -(q 0 - 5 / 12) := by linarith
    nlinarith
  · set tHat : ℝ := 1 + Real.log 2 / Real.log 5
    have ht0 : Real.log 5 * (2 - tHat) = Real.log 5 - Real.log 2 := by
      simp only [tHat]; field_simp [hγ.ne']; ring
    have ht1 : Real.log 5 * (1 - tHat) = -Real.log 2 := by
      simp only [tHat]; field_simp [hγ.ne']; ring
    refine ⟨0, by simp [mem_refutedDomain_iff], tHat, ?_, ?_⟩
    · have hr_ne : ∀ i : Fin 3, refutedQ0 i ≠ 0 := fun _ ↦ by norm_num [refutedQ0_apply]
      intro x _ t
      rw [blockSubproblemObj_eq_sum hr_ne, blockSubproblemObj_eq_sum hr_ne,
        show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide]
      simp only [Finset.sum_singleton, refutedQ0_apply, smoothFejerLossF_apply_two, zero_sub]
      have hsum_pair : ∀ f : Fin 3 → ℝ, ∑ i ∈ ({0, 1} : Finset (Fin 3)), f i = f 0 + f 1 :=
        fun f ↦ Finset.sum_pair (by decide)
      rw [hsum_pair, hsum_pair]
      simp only [logexpComp_def, refutedQ0_fermiDiracGrad, refutedProbVec_apply,
        smoothFejerLossF_apply_zero, smoothFejerLossF_apply_one]
      rw [refutedAlpha_def]
      have hval0 : Real.exp (Real.log 2 + Real.log 5 * (2 - tHat)) = 5 := by
        rw [ht0, show Real.log 2 + (Real.log 5 - Real.log 2) = Real.log 5 by ring,
          Real.exp_log (by norm_num)]
      have hval1 : Real.exp (Real.log 2 + Real.log 5 * (1 - tHat)) = 1 := by
        rw [ht1, add_neg_cancel, Real.exp_zero]
      rw [hval0, hval1]
      set s : ℝ := Real.log 5 * (tHat - t)
      have hexp0 : Real.exp (Real.log 2 + Real.log 5 * (2 - t)) = 5 * Real.exp s := by
        rw [show Real.log 2 + Real.log 5 * (2 - t) = Real.log 5 + s by
          simp only [s]; linarith [ht0], Real.exp_add, Real.exp_log (by norm_num)]
      have hexp1 : Real.exp (Real.log 2 + Real.log 5 * (1 - t)) = Real.exp s := by
        rw [show Real.log 2 + Real.log 5 * (1 - t) = s by simp only [s]; linarith [ht1]]
      rw [hexp0, hexp1, show (1 : ℝ) + 5 = 6 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
      have hcoeff : 1 / (Real.log 5 * (1 - (1 / 3 : ℝ))) * (1 / 3) = 1 / (2 * Real.log 5) := by
        field_simp [hγ.ne']; ring
      have hposc : 0 < 1 / (2 * Real.log 5) := by positivity
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add (log_one_add_five_exp_ge s) (log_one_add_exp_ge s)) hposc.le
      have hlhs :
          (1 / (2 * Real.log 5)) * (Real.log 6 + 5 / 6 * s + (Real.log 2 + 1 / 2 * s)) =
            (1 / (2 * Real.log 5)) * (Real.log 6 + Real.log 2) + (2 / 3 : ℝ) * (tHat - t) := by
        simp only [s]; field_simp [hγ.ne']; ring
      have hf1 : 1 / (Real.log 5 * (1 - (1 / 3 : ℝ))) *
          ((1 / 3) * Real.log 6 + (1 / 3) * Real.log 2) =
          (1 / (2 * Real.log 5)) * (Real.log 6 + Real.log 2) := by
        rw [← mul_add, ← mul_assoc, hcoeff]
      have hf2 : 1 / (Real.log 5 * (1 - (1 / 3 : ℝ))) *
          ((1 / 3) * Real.log (1 + 5 * Real.exp s) + (1 / 3) * Real.log (1 + Real.exp s)) =
          (1 / (2 * Real.log 5)) * (Real.log (1 + 5 * Real.exp s) + Real.log (1 + Real.exp s)) := by
        rw [← mul_add, ← mul_assoc, hcoeff]
      rw [hf1, hf2]; linarith
    · ext i
      rw [qBlockUpdateMap_apply]
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · rw [ite_eq_left_iff.mpr (by decide), qUpdateMap_apply, refuted_upper_bound,
          refutedQ0_fermiDiracGrad 0, smoothFejerLossF_apply_zero, smoothFejerQ1_apply_zero, ht0,
          show Real.log 2 + (Real.log 5 - Real.log 2) = Real.log 5 by ring,
          Real.exp_log (by norm_num)]
        norm_num
      · rw [ite_eq_left_iff.mpr (by decide), qUpdateMap_apply, refuted_upper_bound,
          refutedQ0_fermiDiracGrad 1, smoothFejerLossF_apply_one, smoothFejerQ1_apply_one, ht1,
          add_neg_cancel, Real.exp_zero]
        norm_num
      · rw [ite_eq_right_iff.mpr (by decide), refutedQ0_apply, smoothFejerQ1_apply_two]

end Papers.arxiv_2606_11515

end
