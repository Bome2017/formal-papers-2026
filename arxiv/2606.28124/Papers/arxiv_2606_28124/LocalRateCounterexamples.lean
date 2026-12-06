module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Shima Shabani, Michael
   Breuss, "Reservoir Zero-Coordinatewise Projected Subspace Search for Minimization Over Sparse
   Symmetric Sets in Machine Learning", arXiv:2606.28124, https://arxiv.org/abs/2606.28124.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28124.LocalLinearRate

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Linear Convergence Errata Counterexamples

Compiling counterexamples on genuine smooth `C²` objectives, symmetric constraints, and
safeguarded iterate trajectories establishing the necessity of the repaired hypotheses and
stabilization shift in Section 4.2 of `arXiv:2606.28124` (`RZCW-PSS.tex`):

1. **Proposition 2 (`RZCW-PSS.tex` lines 2651–2669)**:
   `counterexample_inexact_descent_without_convex` exhibits a smooth `C²` polynomial-plus-quadratic
   objective `inexactErrataObj` on compact `C = Metric.closedBall 0 10` and a disconnected open
   neighborhood `inexactErrataN` containing both `x* = (1, 0)` (with `I_1(x*) = {0} = T*` and
   local optimality on `Ω = C ∩ C_1`) and `x^k = (5, 0)` (with `restrictedPGTrial = (1, 0)`),
   where `LipschitzGradOnBounded`, bounded/bounded-below sublevel sets,
   `HasRestrictedStrongConvexity` (`μ = 1, L = 2`), `HasRestrictedPGErrorBound` (`μ_pg = 1 / 2`),
   `HasLocalCandidateRichness`, exact candidate acceptance, and the safeguard all hold, yet
   `Convex ℝ inexactErrataN` fails and actual decrease `0` falls strictly below
   `((1 - η) / (2 * L)) * ‖G‖² = 8`.
2. **Theorem 4 without trial-point invariance (`RZCW-PSS.tex` lines 2798–2839)**:
   `counterexample_local_linear_without_trial_invariance` exhibits a smooth `C²` quartic-perturbed
   quadratic `trialErrataObj` on a convex open neighborhood `trialErrataN` of the minimizer
   `x* = (2, 2)`, where `HasRestrictedStrongConvexity` (`μ = 1, L = 9`), `HasRestrictedPGErrorBound`
   (`μ_pg = 1`), `HasLocalCandidateRichness`, exact acceptance, and the safeguard all hold on
   `x k = (3, 5 / 2) ∈ trialErrataN`, yet `restrictedPGTrial ∉ trialErrataN` and the objective gap
   remains strictly positive without contraction.
3. **Theorem 4 before support stabilization (`RZCW-PSS.tex` line 2828)**:
   `counterexample_local_linear_at_k0_before_stabilization` exhibits a smooth quadratic objective
   `k0ErrataObj` on `Metric.ball k0ErrataStar 12` (`N` both convex and trial-invariant), where every
   hypothesis of `local_linear_rate_under_safeguard_ball` holds starting from `k₀ = 0`, yet
   `x 0 = x 1 = (1, 0)` (prior to support stabilization at `K = 2`) violates contraction at `k = 0`
   for every `ρ ∈ (0, 1)`.

## Main declarations

- `Papers.arxiv_2606_28124.inexactErrataObj`, `Papers.arxiv_2606_28124.inexactErrataGrad`,
  `Papers.arxiv_2606_28124.inexactErrataN`,
  `Papers.arxiv_2606_28124.counterexample_inexact_descent_without_convex`.
- `Papers.arxiv_2606_28124.trialErrataObj`, `Papers.arxiv_2606_28124.trialErrataGrad`,
  `Papers.arxiv_2606_28124.trialErrataN`,
  `Papers.arxiv_2606_28124.counterexample_local_linear_without_trial_invariance`.
- `Papers.arxiv_2606_28124.k0ErrataObj`, `Papers.arxiv_2606_28124.k0ErrataGrad`,
  `Papers.arxiv_2606_28124.k0ErrataStar`,
  `Papers.arxiv_2606_28124.counterexample_local_linear_at_k0_before_stabilization`.

## Source correspondence

- Proposition 2 (`RZCW-PSS.tex` L2651–2669):
  `counterexample_inexact_descent_without_convex`.
- Theorem 4 (`RZCW-PSS.tex` L2798–2839):
  `counterexample_local_linear_without_trial_invariance`,
  `counterexample_local_linear_at_k0_before_stabilization`.

## Formalization Notes

See `README.md#formalization-notes` (Sections 3 and 4).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2606_28124

section CounterexampleHelpers

private lemma fin2_cases_eq {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private noncomputable def proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0

private noncomputable def proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1

private lemma restrictedSet_univ {n : ℕ} (T : Finset (Fin n)) :
    restrictedSet (Set.univ : Set (EuclideanSpace ℝ (Fin n))) T = Set.univ := by
  ext w; simp [mem_restrictedSet_iff]

private lemma metricProj_univ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (y : E) : Optimization.metricProj (Set.univ : Set E) y = y :=
  Optimization.metricProj_eq_self (Set.mem_univ y)

private lemma hasFDerivAt_quadTerm (a b : ℝ) (j : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ a * (w j - b) ^ 2)
      ((2 * a * (z j - b)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) z := by
  let hp : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j
  have hd := (((hp.hasFDerivAt (x := z)).sub_const b).pow 2).const_mul a
  refine hd.congr_fderiv ?_
  ext h
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  change a * (2 * (z j - b) ^ 1 * hp h) = 2 * a * (z j - b) * hp h
  ring

end CounterexampleHelpers

/-! ### 1. Non-convex neighborhood counterexample for Proposition 2 -/

section InexactDescentCounterexample

private noncomputable def poly1 (t : ℝ) : ℝ :=
  (3 / 4 : ℝ) * t ^ 2 - (125 / 24 : ℝ) * t ^ 3 + (127 / 64 : ℝ) * t ^ 4 - (1 / 5 : ℝ) * t ^ 5

private noncomputable def poly1Deriv (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * t - (125 / 8 : ℝ) * t ^ 2 + (127 / 16 : ℝ) * t ^ 3 - t ^ 4

private noncomputable def poly1Deriv2 (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) - (125 / 4 : ℝ) * t + (381 / 16 : ℝ) * t ^ 2 - 4 * t ^ 3

private lemma contDiff_poly1 : ContDiff ℝ 2 poly1 := by
  unfold poly1
  exact (((contDiff_const.mul (contDiff_id.pow 2)).sub
    (contDiff_const.mul (contDiff_id.pow 3))).add
    (contDiff_const.mul (contDiff_id.pow 4))).sub
    (contDiff_const.mul (contDiff_id.pow 5))

private lemma hasDerivAt_poly1 (t : ℝ) : HasDerivAt poly1 (poly1Deriv t) t := by
  have h2 := (hasDerivAt_pow 2 t).const_mul (3 / 4 : ℝ)
  have h3 := (hasDerivAt_pow 3 t).const_mul (125 / 24 : ℝ)
  have h4 := (hasDerivAt_pow 4 t).const_mul (127 / 64 : ℝ)
  have h5 := (hasDerivAt_pow 5 t).const_mul (1 / 5 : ℝ)
  have hsum := ((h2.sub h3).add h4).sub h5
  change HasDerivAt poly1 _ t at hsum
  refine hsum.congr_deriv ?_
  unfold poly1Deriv
  ring

private lemma hasDerivAt_poly1Deriv (t : ℝ) : HasDerivAt poly1Deriv (poly1Deriv2 t) t := by
  have h1 := (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
  have h2 := (hasDerivAt_pow 2 t).const_mul (125 / 8 : ℝ)
  have h3 := (hasDerivAt_pow 3 t).const_mul (127 / 16 : ℝ)
  have h4 := hasDerivAt_pow 4 t
  have hsum := ((h1.sub h2).add h3).sub h4
  change HasDerivAt poly1Deriv _ t at hsum
  refine hsum.congr_deriv ?_
  unfold poly1Deriv2
  ring

private lemma abs_pow_le_of_lt {x r : ℝ} (hx : |x| < r) (k : ℕ) : |x ^ k| ≤ r ^ k := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) hx.le k

private lemma poly1Deriv2_bounds {t : ℝ} (ht : |t| < 1 / 200 ∨ |t - 4| < 1 / 200) :
    1 ≤ poly1Deriv2 t ∧ poly1Deriv2 t ≤ 2 := by
  rcases ht with h0 | h4
  · have ht1 := abs_le.mp h0.le
    have ht2 := abs_le.mp (show |t ^ 2| ≤ 1 / 40000 from
      (abs_pow_le_of_lt h0 2).trans_eq (by norm_num))
    have ht3 := abs_le.mp (show |t ^ 3| ≤ 1 / 8000000 from
      (abs_pow_le_of_lt h0 3).trans_eq (by norm_num))
    unfold poly1Deriv2
    constructor <;> linarith
  · set u : ℝ := t - 4
    have hu1 := abs_le.mp h4.le
    have hu2 := abs_le.mp (show |u ^ 2| ≤ 1 / 40000 from
      (abs_pow_le_of_lt h4 2).trans_eq (by norm_num))
    have hu3 := abs_le.mp (show |u ^ 3| ≤ 1 / 8000000 from
      (abs_pow_le_of_lt h4 3).trans_eq (by norm_num))
    have hid : poly1Deriv2 t = 3 / 2 - (131 / 4) * u - (387 / 16) * u ^ 2 - 4 * u ^ 3 := by
      rw [show t = u + 4 by dsimp only [u]; ring]
      unfold poly1Deriv2
      ring
    rw [hid]
    constructor <;> linarith

/-- Smooth `C²` objective
`(3/4) (z₀ - 1)² - (125/24) (z₀ - 1)³ + (127/64) (z₀ - 1)⁴ - (1/5) (z₀ - 1)⁵ + z₁²` on
`EuclideanSpace ℝ (Fin 2)` refuting Proposition 2 on disconnected open
neighborhoods. -/
@[nolint defsWithUnderscore]
noncomputable def inexactErrataObj (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (3 / 4 : ℝ) * (z 0 - 1) ^ 2 - (125 / 24 : ℝ) * (z 0 - 1) ^ 3 +
    (127 / 64 : ℝ) * (z 0 - 1) ^ 4 - (1 / 5 : ℝ) * (z 0 - 1) ^ 5 + (z 1) ^ 2

/-- Exact gradient of `inexactErrataObj`. -/
@[nolint defsWithUnderscore]
noncomputable def inexactErrataGrad (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(3 / 2 : ℝ) * (z 0 - 1) - (125 / 8 : ℝ) * (z 0 - 1) ^ 2 +
        (127 / 16 : ℝ) * (z 0 - 1) ^ 3 - (z 0 - 1) ^ 4,
      2 * z 1]

/-- Disconnected open neighborhood `{z | |z 0 - 1| < 1 / 200 ∨ |z 0 - 5| < 1 / 200}` containing
both `(1, 0)` and `(5, 0)`. -/
@[nolint defsWithUnderscore]
def inexactErrataN : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 0 - 1| < 1 / 200 ∨ |z 0 - 5| < 1 / 200}

private lemma inexactErrataObj_eq (z : EuclideanSpace ℝ (Fin 2)) :
    inexactErrataObj z = poly1 (z 0 - 1) + (z 1) ^ 2 := rfl

private lemma inexactErrataGrad_0 (z : EuclideanSpace ℝ (Fin 2)) :
    inexactErrataGrad z 0 = poly1Deriv (z 0 - 1) := rfl

private lemma inexactErrataGrad_1 (z : EuclideanSpace ℝ (Fin 2)) :
    inexactErrataGrad z 1 = 2 * z 1 := rfl

private lemma inexactErrataObj_contDiff : ContDiff ℝ 2 inexactErrataObj := by
  have heq : inexactErrataObj = fun z : EuclideanSpace ℝ (Fin 2) ↦
      poly1 (proj0 z - 1) + (proj1 z) ^ 2 := rfl
  rw [heq]
  exact (contDiff_poly1.comp (proj0.contDiff.sub contDiff_const)).add (proj1.contDiff.pow 2)

private lemma inexactErrataObj_hasFDerivAt (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt inexactErrataObj (innerSL ℝ (inexactErrataGrad z)) z := by
  have h0 := (hasDerivAt_poly1 (z 0 - 1)).comp_hasFDerivAt z
    ((proj0.hasFDerivAt (x := z)).sub_const 1)
  have h1 := (proj1.hasFDerivAt (x := z)).pow 2
  have hsum : HasFDerivAt inexactErrataObj
      ((poly1Deriv (z 0 - 1)) • proj0 + (2 • proj1 z ^ (2 - 1)) • proj1) z := h0.add h1
  refine hsum.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  rw [inexactErrataGrad_0, inexactErrataGrad_1]
  change poly1Deriv (z 0 - 1) * h 0 + 2 * (z 1) ^ (2 - 1) * h 1 =
    h 0 * poly1Deriv (z 0 - 1) + h 1 * (2 * z 1)
  ring

private lemma inexactErrataObj_hess_apply (z h₁ h₂ : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ inexactErrataObj) z h₁ h₂ =
      poly1Deriv2 (z 0 - 1) * h₁ 0 * h₂ 0 + 2 * h₁ 1 * h₂ 1 := by
  have hf : fderiv ℝ inexactErrataObj =
      (fun w ↦ poly1Deriv (w 0 - 1) • proj0) + (fun w ↦ (2 * w 1) • proj1) := by
    ext w h
    rw [(inexactErrataObj_hasFDerivAt w).fderiv]
    simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, Pi.add_apply, add_apply, smul_apply, smul_eq_mul]
    rw [inexactErrataGrad_0, inexactErrataGrad_1]
    change h 0 * poly1Deriv (w 0 - 1) + h 1 * (2 * w 1) =
      poly1Deriv (w 0 - 1) * h 0 + 2 * w 1 * h 1
    ring
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ poly1Deriv (w 0 - 1))
      ((poly1Deriv2 (z 0 - 1)) • proj0) z := by
    change HasFDerivAt (poly1Deriv ∘ fun w ↦ proj0 w - 1)
      ((poly1Deriv2 (z 0 - 1)) • proj0) z
    exact (hasDerivAt_poly1Deriv (z 0 - 1)).comp_hasFDerivAt z
      ((proj0.hasFDerivAt (x := z)).sub_const 1)
  have hd0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ poly1Deriv (w 0 - 1) • proj0)
      (((poly1Deriv2 (z 0 - 1)) • proj0).smulRight proj0) z := h0.smul_const proj0
  have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (2 * w 1) • proj1)
      (((2 : ℝ) • proj1).smulRight proj1) z :=
    ((proj1.hasFDerivAt (x := z)).const_mul 2).smul_const proj1
  rw [hf, (hd0.add hd1).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  rfl

private lemma poly1Deriv_sub_sq_le {a b : ℝ} (ha : |a| ≤ 11) (hb : |b| ≤ 11) :
    (poly1Deriv a - poly1Deriv b) ^ 2 ≤ 10000 ^ 2 * (a - b) ^ 2 := by
  have ha2 : a ^ 2 ≤ 121 :=
    (sq_abs a).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg a) ha 2).trans_eq (by norm_num))
  have hb2 : b ^ 2 ≤ 121 :=
    (sq_abs b).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg b) hb 2).trans_eq (by norm_num))
  have hab : |a * b| ≤ 121 := by
    rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg b) (by norm_num)).trans_eq (by norm_num)
  have hab_sum : |a + b| ≤ 22 := (abs_add_le a b).trans (by linarith)
  have hab_sq : 0 ≤ a ^ 2 + b ^ 2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
  have h3 : |(a + b) * (a ^ 2 + b ^ 2)| ≤ 5324 := by
    rw [abs_mul, abs_of_nonneg hab_sq]
    exact (mul_le_mul hab_sum (by linarith : a ^ 2 + b ^ 2 ≤ 242)
      hab_sq (by norm_num)).trans_eq (by norm_num)
  have hfact : poly1Deriv a - poly1Deriv b = (a - b) *
      ((3 / 2 : ℝ) - (125 / 8 : ℝ) * (a + b) + (127 / 16 : ℝ) * (a ^ 2 + a * b + b ^ 2) -
        (a + b) * (a ^ 2 + b ^ 2)) := by unfold poly1Deriv; ring
  have hQ : |(3 / 2 : ℝ) - (125 / 8 : ℝ) * (a + b) +
      (127 / 16 : ℝ) * (a ^ 2 + a * b + b ^ 2) - (a + b) * (a ^ 2 + b ^ 2)| ≤ 10000 := by
    rw [abs_le] at hab hab_sum h3 ⊢
    constructor <;> linarith [sq_nonneg a, sq_nonneg b]
  have hQ_sq : ((3 / 2 : ℝ) - (125 / 8 : ℝ) * (a + b) +
      (127 / 16 : ℝ) * (a ^ 2 + a * b + b ^ 2) - (a + b) * (a ^ 2 + b ^ 2)) ^ 2 ≤
        10000 ^ 2 := sq_le_sq.mpr (by simpa using hQ)
  rw [hfact, mul_pow, mul_comm (10000 ^ 2)]
  exact mul_le_mul_of_nonneg_left hQ_sq (sq_nonneg _)

private lemma inexactErrata_lipGrad :
    LipschitzGradOnBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10)
      inexactErrataObj inexactErrataGrad := by
  refine ⟨inexactErrataObj_hasFDerivAt, fun B hBC _ ↦ ⟨10000, by norm_num, fun u hu v hv ↦ ?_⟩⟩
  have huC : ‖u‖ ≤ 10 := by simpa [Metric.mem_closedBall, dist_zero_right] using hBC hu
  have hvC : ‖v‖ ≤ 10 := by simpa [Metric.mem_closedBall, dist_zero_right] using hBC hv
  have hu0 : |u 0| ≤ 10 := ((EuclideanSpace.abs_apply_le_pi_norm u 0).trans
    (EuclideanSpace.pi_norm_le_norm u)).trans huC
  have hv0 : |v 0| ≤ 10 := ((EuclideanSpace.abs_apply_le_pi_norm v 0).trans
    (EuclideanSpace.pi_norm_le_norm v)).trans hvC
  have ha : |u 0 - 1| ≤ 11 := by rw [abs_le] at hu0 ⊢; constructor <;> linarith
  have hb : |v 0 - 1| ≤ 11 := by rw [abs_le] at hv0 ⊢; constructor <;> linarith
  have h0_le := poly1Deriv_sub_sq_le ha hb
  rw [show (u 0 - 1) - (v 0 - 1) = u 0 - v 0 by ring] at h0_le
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, inexactErrataGrad_0, inexactErrataGrad_1]
  change (poly1Deriv (u 0 - 1) - poly1Deriv (v 0 - 1)) ^ 2 + (2 * u 1 - 2 * v 1) ^ 2 ≤
    10000 ^ 2 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2)
  have h1_eq : (2 * u 1 - 2 * v 1) ^ 2 = 4 * (u 1 - v 1) ^ 2 := by ring
  linarith [sq_nonneg (u 1 - v 1)]

private lemma inexactErrata_metricProj_step_eq {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ inexactErrataN) :
    Optimization.metricProj
      (restrictedSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10) {0})
      (restrictSupport ({0} : Finset (Fin 2)) z -
        (1 / 2 : ℝ) • restrictSupport ({0} : Finset (Fin 2)) (inexactErrataGrad z)) =
    restrictSupport ({0} : Finset (Fin 2)) z -
      (1 / 2 : ℝ) • restrictSupport ({0} : Finset (Fin 2)) (inexactErrataGrad z) := by
  refine Optimization.metricProj_eq_self ?_
  rw [mem_restrictedSet_iff, Metric.mem_closedBall, dist_zero_right,
    ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, embedSupport_apply_mem _ (by simp),
    embedSupport_apply_notMem _ (by simp)]
  simp only [PiLp.sub_apply, PiLp.smul_apply, restrictSupport_apply, smul_eq_mul,
    inexactErrataGrad_0]
  have habs : |z 0 - 1 / 2 * poly1Deriv (z 0 - 1)| ≤ 10 := by
    rcases hz with h1 | h5
    · set t := z 0 - 1
      have ht1 := abs_le.mp h1.le
      have ht2 := abs_le.mp (show |t ^ 2| ≤ 1 / 40000 from
        (abs_pow_le_of_lt h1 2).trans_eq (by norm_num))
      have ht3 := abs_le.mp (show |t ^ 3| ≤ 1 / 8000000 from
        (abs_pow_le_of_lt h1 3).trans_eq (by norm_num))
      have ht4 := abs_le.mp (show |t ^ 4| ≤ 1 / 1600000000 from
        (abs_pow_le_of_lt h1 4).trans_eq (by norm_num))
      have hz0 : z 0 = t + 1 := by dsimp only [t]; ring
      rw [hz0]
      unfold poly1Deriv
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · set u := z 0 - 5
      have hu1 := abs_le.mp h5.le
      have hu2 := abs_le.mp (show |u ^ 2| ≤ 1 / 40000 from
        (abs_pow_le_of_lt h5 2).trans_eq (by norm_num))
      have hu3 := abs_le.mp (show |u ^ 3| ≤ 1 / 8000000 from
        (abs_pow_le_of_lt h5 3).trans_eq (by norm_num))
      have hu4 := abs_le.mp (show |u ^ 4| ≤ 1 / 1600000000 from
        (abs_pow_le_of_lt h5 4).trans_eq (by norm_num))
      have hid : z 0 - 1 / 2 * poly1Deriv (z 0 - 1) =
          1 + (1 / 4 : ℝ) * u + (131 / 16 : ℝ) * u ^ 2 +
            (129 / 32 : ℝ) * u ^ 3 + (1 / 2 : ℝ) * u ^ 4 := by
        rw [show z 0 - 1 = u + 4 by dsimp only [u]; ring,
          show z 0 = u + 5 by dsimp only [u]; ring]
        unfold poly1Deriv
        ring
      rw [hid]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq := sq_le_sq.mpr (by simpa using habs :
    |z 0 - 1 / 2 * poly1Deriv (z 0 - 1)| ≤ |10|)
  linarith

private lemma inexactErrata_hasRSC :
    HasRestrictedStrongConvexity inexactErrataObj ({0} : Finset (Fin 2)) inexactErrataN 1 2 := by
  refine ⟨inexactErrataObj_contDiff, by norm_num, by norm_num, fun x hxN _ v ↦ ?_⟩
  rw [inexactErrataObj_hess_apply]
  have hv1 : embedSupport ({0} : Finset (Fin 2)) v 1 = 0 :=
    embedSupport_apply_notMem _ (by simp)
  have hnv : ‖v‖ ^ 2 = (embedSupport ({0} : Finset (Fin 2)) v 0) ^ 2 := by
    rw [← LinearIsometry.norm_map (embedSupport ({0} : Finset (Fin 2))) v,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hv1]
    ring
  have ht : |x 0 - 1| < 1 / 200 ∨ |(x 0 - 1) - 4| < 1 / 200 := by
    rcases hxN with h1 | h5
    · exact Or.inl h1
    · exact Or.inr (by rwa [show (x 0 - 1) - 4 = x 0 - 5 by ring])
  obtain ⟨hlo, hhi⟩ := poly1Deriv2_bounds ht
  rw [hv1, hnv]
  have hsq : 0 ≤ (embedSupport ({0} : Finset (Fin 2)) v 0) ^ 2 := sq_nonneg _
  constructor <;> nlinarith

private lemma inexactErrata_hasPG :
    HasRestrictedPGErrorBound (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10)
      inexactErrataObj inexactErrataGrad (WithLp.toLp 2 ![1, 0]) {0}
      inexactErrataN 2 (1 / 2) := by
  refine ⟨by norm_num, fun z hzN hz_supp ↦ ?_⟩
  have hz1 : z 1 = 0 := by
    by_contra hne
    have hm := hz_supp (mem_activeSupport_iff.mpr hne)
    simp at hm
  have hnorm_sq :
      ‖restrictedProjGradMap (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10) {0} 2
        inexactErrataGrad z‖ ^ 2 = (poly1Deriv (z 0 - 1)) ^ 2 := by
    rw [restrictedProjGradMap_def, inexactErrata_metricProj_step_eq hzN,
      show restrictSupport ({0} : Finset (Fin 2)) z -
        (restrictSupport ({0} : Finset (Fin 2)) z -
          (1 / 2 : ℝ) • restrictSupport ({0} : Finset (Fin 2)) (inexactErrataGrad z)) =
        (1 / 2 : ℝ) • restrictSupport ({0} : Finset (Fin 2)) (inexactErrataGrad z) by abel,
      smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
      EuclideanSpace.real_norm_sq_eq]
    have hsum :
        (∑ j : ({0} : Finset (Fin 2)),
          (restrictSupport ({0} : Finset (Fin 2)) (inexactErrataGrad z) j) ^ 2) =
          (inexactErrataGrad z 0) ^ 2 := by
      change (∑ j : ({0} : Finset (Fin 2)), (inexactErrataGrad z j.1) ^ 2) = _
      rw [Finset.sum_coe_sort ({0} : Finset (Fin 2)) fun i ↦ (inexactErrataGrad z i) ^ 2,
        Finset.sum_singleton]
    rw [hsum, inexactErrataGrad_0]
  have hf_star : inexactErrataObj (WithLp.toLp 2 ![1, 0]) = 0 := by
    rw [inexactErrataObj_eq]
    change poly1 (1 - 1) + 0 ^ 2 = 0
    unfold poly1; norm_num
  rw [hnorm_sq, hf_star, sub_zero, inexactErrataObj_eq, hz1, zero_pow two_ne_zero, add_zero,
    show 2 * (1 / 2 : ℝ) * poly1 (z 0 - 1) = poly1 (z 0 - 1) by ring]
  rcases hzN with h1 | h5
  · set t := z 0 - 1
    have ht1 := abs_le.mp h1.le
    have ht2 := abs_le.mp (show |t ^ 2| ≤ 1 / 40000 from
      (abs_pow_le_of_lt h1 2).trans_eq (by norm_num))
    have ht3 := abs_le.mp (show |t ^ 3| ≤ 1 / 8000000 from
      (abs_pow_le_of_lt h1 3).trans_eq (by norm_num))
    have hp_fact : poly1 t =
        t ^ 2 * ((3 / 4 : ℝ) - (125 / 24 : ℝ) * t + (127 / 64 : ℝ) * t ^ 2 -
          (1 / 5 : ℝ) * t ^ 3) := by
      unfold poly1; ring
    have hd_fact : poly1Deriv t =
        t * ((3 / 2 : ℝ) - (125 / 8 : ℝ) * t + (127 / 16 : ℝ) * t ^ 2 - t ^ 3) := by
      unfold poly1Deriv; ring
    have hc1 : (3 / 4 : ℝ) - (125 / 24 : ℝ) * t + (127 / 64 : ℝ) * t ^ 2 -
        (1 / 5 : ℝ) * t ^ 3 ≤ 1 := by linarith
    have hc2 : 1 ≤ (3 / 2 : ℝ) - (125 / 8 : ℝ) * t + (127 / 16 : ℝ) * t ^ 2 - t ^ 3 := by
      linarith
    have hp_le : poly1 t ≤ t ^ 2 := by
      rw [hp_fact]
      nlinarith [sq_nonneg t]
    have hd_ge : t ^ 2 ≤ (poly1Deriv t) ^ 2 := by
      rw [hd_fact, mul_pow]
      nlinarith [sq_nonneg t]
    exact hp_le.trans hd_ge
  · set u := z 0 - 5
    have hu1 := abs_le.mp h5.le
    have hu2 := abs_le.mp (show |u ^ 2| ≤ 1 / 40000 from
      (abs_pow_le_of_lt h5 2).trans_eq (by norm_num))
    have hu3 := abs_le.mp (show |u ^ 3| ≤ 1 / 8000000 from
      (abs_pow_le_of_lt h5 3).trans_eq (by norm_num))
    have hu4 := abs_le.mp (show |u ^ 4| ≤ 1 / 1600000000 from
      (abs_pow_le_of_lt h5 4).trans_eq (by norm_num))
    have hu5 := abs_le.mp (show |u ^ 5| ≤ 1 / 320000000000 from
      (abs_pow_le_of_lt h5 5).trans_eq (by norm_num))
    have hid : poly1 (z 0 - 1) = -272 / 15 + 8 * u + (3 / 4 : ℝ) * u ^ 2 -
        (131 / 24 : ℝ) * u ^ 3 - (129 / 64 : ℝ) * u ^ 4 - (1 / 5 : ℝ) * u ^ 5 := by
      rw [show z 0 - 1 = u + 4 by dsimp only [u]; ring]
      unfold poly1
      ring
    have hp_neg : poly1 (z 0 - 1) ≤ 0 := by rw [hid]; linarith
    exact hp_neg.trans (sq_nonneg _)

/-- **Counterexample to unguarded Proposition 2 (`RZCW-PSS.tex` L2651–2669)**:
on `n = 2, s = 1, C = Metric.closedBall 0 10`, full-support local minimizer `x* = (1, 0)` with
`T* = I_1(x*) = {0}`, smooth `C²` objective `inexactErrataObj`, disconnected open neighborhood
`inexactErrataN` containing both `x* = (1, 0)` and `(5, 0)`, constant trajectory `x k = (5, 0)`
with `restrictedPGTrial = (1, 0) ∈ inexactErrataN`, candidate sets `Ω k = {(5, 0), (1, 0)}`,
`ξ k = 0`, `η = 1 / 2`, and safeguard `(α, δ_supp) = (1, 1)`, every standing and local hypothesis
holds (including `LipschitzGradOnBounded`, bounded/bounded-below sublevel sets, and
`HasRestrictedPGErrorBound`), except `Convex ℝ inexactErrataN`. Yet the actual decrease
`f(x k) - f(x (k+1)) = 0` is strictly less than `((1 - η) / (2 * L)) * ‖G_L^{T*}(x k)‖² = 8` for
every `k`. -/
theorem counterexample_inexact_descent_without_convex :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x5 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5, 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x5
    let cand : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {x5, xStar}
    IsSymmetricConstraint .type2 C ∧
      IsCompact C ∧
      xStar ∈ C ∩ sparseSet 2 1 ∧
      activeSupport xStar = {0} ∧
      IsFullSupport 1 xStar ∧
      (∀ z ∈ Metric.ball xStar (1 / 200) ∩ (C ∩ sparseSet 2 1),
        inexactErrataObj xStar ≤ inexactErrataObj z) ∧
      (∀ z ∈ Metric.ball xStar (1 / 200) ∩ liftedFixedSupport C {0},
        inexactErrataObj xStar ≤ inexactErrataObj z) ∧
      IsOpen inexactErrataN ∧
      xStar ∈ inexactErrataN ∧
      x5 ∈ inexactErrataN ∧
      ¬ Convex ℝ inexactErrataN ∧
      LipschitzGradOnBounded C inexactErrataObj inexactErrataGrad ∧
      Bornology.IsBounded (feasibleSublevel C 1 inexactErrataObj (x 0)) ∧
      BddBelow (inexactErrataObj '' feasibleSublevel C 1 inexactErrataObj (x 0)) ∧
      (∀ k, x k ∈ feasibleSublevel C 1 inexactErrataObj (x 0)) ∧
      (∀ k, inexactErrataObj (x (k + 1)) ≤ inexactErrataObj (x k)) ∧
      (∀ T : Finset (Fin 2), (∀ᶠ k in atTop, activeSupport (x k) = T) → T = {0}) ∧
      HasRestrictedStrongConvexity inexactErrataObj ({0} : Finset (Fin 2)) inexactErrataN 1 2 ∧
      HasRestrictedPGErrorBound C inexactErrataObj inexactErrataGrad xStar {0}
        inexactErrataN 2 (1 / 2) ∧
      (∀ k, x k ∈ liftedFixedSupport C {0} ∧ x k ∈ inexactErrataN ∧
        restrictedPGTrial C {0} 2 inexactErrataGrad (x k) ∈ inexactErrataN) ∧
      (∀ k, (cand k).Finite ∧ cand k ⊆ C ∩ sparseSet 2 1 ∧ x k ∈ cand k ∧ x (k + 1) ∈ cand k) ∧
      HasLocalCandidateRichness C cand inexactErrataObj inexactErrataGrad x {0} 2 0 ∧
      (∀ k, inexactErrataObj (x (k + 1)) ≤ candMin inexactErrataObj (cand k) + 0 ∧
        0 ≤ (1 / 2 : ℝ) * candGap inexactErrataObj (x k) (cand k)) ∧
      IsFullSupport 1 (x 0) ∧
      (∀ i ∈ activeSupport (x 0), (1 : ℝ) ≤ |x 0 i|) ∧
      (∀ k, x (k + 1) ∈ safeguardAdmissible 1 inexactErrataObj (x k) (cand k) 1 1) ∧
      ¬ ∃ k₀ : ℕ, ∀ k ≥ k₀, ((1 - (1 / 2 : ℝ)) / (2 * 2)) *
          ‖restrictedProjGradMap C {0} 2 inexactErrataGrad (x k)‖ ^ 2 ≤
        inexactErrataObj (x k) - inexactErrataObj (x (k + 1)) := by
  intro C xStar x5 x cand
  have hN_open : IsOpen inexactErrataN :=
    (isOpen_lt (continuous_abs.comp (proj0.continuous.sub continuous_const))
      continuous_const).union
      (isOpen_lt (continuous_abs.comp (proj0.continuous.sub continuous_const)) continuous_const)
  have hxStar_C : xStar ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 : ℝ) ^ 2 + 0 ^ 2 ≤ 10 ^ 2; norm_num
  have hx5_C : x5 ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (5 : ℝ) ^ 2 + 0 ^ 2 ≤ 10 ^ 2; norm_num
  have hxStar_supp : activeSupport xStar = {0} := by
    ext i; fin_cases i <;> simp [xStar]
  have hx5_supp : activeSupport x5 = {0} := by
    ext i; fin_cases i <;> simp [x5]
  have hxStar_sparse : xStar ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm, hxStar_supp]; simp
  have hx5_sparse : x5 ∈ sparseSet 2 1 := by
    rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm, hx5_supp]; simp
  have hxStar_full : IsFullSupport 1 xStar := by
    rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, hxStar_supp]; simp
  have hx5_full : IsFullSupport 1 x5 := by
    rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, hx5_supp]; simp
  have hxStar_N : xStar ∈ inexactErrataN := Or.inl (by simp [xStar])
  have hx5_N : x5 ∈ inexactErrataN := Or.inr (by simp [x5])
  have hnot_conv : ¬ Convex ℝ inexactErrataN := by
    intro hc
    have hmid : (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • x5 ∈ inexactErrataN :=
      hc hxStar_N hx5_N (by norm_num) (by norm_num) (by norm_num)
    have hmid0 : ((1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • x5) 0 = 3 := by
      simp [xStar, x5]; norm_num
    rcases hmid with h | h <;> rw [hmid0] at h <;> norm_num at h
  have hxStar_locmin : ∀ z ∈ Metric.ball xStar (1 / 200) ∩ (C ∩ sparseSet 2 1),
      inexactErrataObj xStar ≤ inexactErrataObj z := by
    intro z hz
    have hdist : ‖z - xStar‖ < 1 / 200 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz.1
    have ht_lt : |z 0 - 1| < 1 / 200 := by
      have hc := (EuclideanSpace.abs_apply_le_pi_norm (z - xStar) 0).trans
        (EuclideanSpace.pi_norm_le_norm (z - xStar))
      simpa [xStar] using hc.trans_lt hdist
    have hz0_ne : z 0 ≠ 0 := by
      intro h0; rw [h0] at ht_lt; norm_num at ht_lt
    have hz1 : z 1 = 0 := by
      by_contra h1
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ activeSupport z := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi1
        · exact mem_activeSupport_iff.mpr hz0_ne
        · rw [Finset.mem_singleton.mp hi1]; exact mem_activeSupport_iff.mpr h1
      have hcard : 2 ≤ (activeSupport z).card := by
        simpa using Finset.card_le_card hsub
      have hle1 : (activeSupport z).card ≤ 1 := by
        rw [card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp hz.2.2
      omega
    set t := z 0 - 1
    have ht1 := abs_le.mp ht_lt.le
    have ht2 := abs_le.mp (show |t ^ 2| ≤ 1 / 40000 from
      (abs_pow_le_of_lt ht_lt 2).trans_eq (by norm_num))
    have ht3 := abs_le.mp (show |t ^ 3| ≤ 1 / 8000000 from
      (abs_pow_le_of_lt ht_lt 3).trans_eq (by norm_num))
    have hp_fact : poly1 t =
        t ^ 2 * ((3 / 4 : ℝ) - (125 / 24 : ℝ) * t + (127 / 64 : ℝ) * t ^ 2 -
          (1 / 5 : ℝ) * t ^ 3) := by unfold poly1; ring
    have hc_pos : 0 ≤ (3 / 4 : ℝ) - (125 / 24 : ℝ) * t + (127 / 64 : ℝ) * t ^ 2 -
        (1 / 5 : ℝ) * t ^ 3 := by linarith
    have hp_nn : 0 ≤ poly1 t := by rw [hp_fact]; exact mul_nonneg (sq_nonneg t) hc_pos
    have hf_star : inexactErrataObj xStar = 0 := by
      rw [inexactErrataObj_eq]; change poly1 (1 - 1) + 0 ^ 2 = 0; unfold poly1; norm_num
    rw [hf_star, inexactErrataObj_eq, hz1, zero_pow two_ne_zero, add_zero]
    exact hp_nn
  have hbdd_sub : Bornology.IsBounded (feasibleSublevel C 1 inexactErrataObj (x 0)) :=
    Metric.isBounded_closedBall.subset fun _ hz ↦ hz.1.1
  have htrial_star : restrictedPGTrial C ({0} : Finset (Fin 2)) 2 inexactErrataGrad x5 = xStar := by
    rw [restrictedPGTrial_def, inexactErrata_metricProj_step_eq hx5_N]
    refine fin2_cases_eq ?_ ?_
    · rw [embedSupport_apply_mem _ (by simp)]
      simp only [PiLp.sub_apply, PiLp.smul_apply, restrictSupport_apply, smul_eq_mul]
      rw [inexactErrataGrad_0]
      change (5 : ℝ) - (1 / 2 : ℝ) * poly1Deriv (5 - 1) = 1
      unfold poly1Deriv; norm_num
    · exact embedSupport_apply_notMem _ (by simp)
  have hx5_lt_star : inexactErrataObj x5 < inexactErrataObj xStar := by
    rw [inexactErrataObj_eq, inexactErrataObj_eq]
    change poly1 (5 - 1) + 0 ^ 2 < poly1 (1 - 1) + 0 ^ 2
    unfold poly1; norm_num
  have hnorm_G :
      ‖restrictedProjGradMap C ({0} : Finset (Fin 2)) 2 inexactErrataGrad x5‖ ^ 2 = 64 := by
    rw [restrictedProjGradMap_def, inexactErrata_metricProj_step_eq hx5_N,
      show restrictSupport ({0} : Finset (Fin 2)) x5 -
        (restrictSupport ({0} : Finset (Fin 2)) x5 -
          (1 / 2 : ℝ) • restrictSupport ({0} : Finset (Fin 2)) (inexactErrataGrad x5)) =
        (1 / 2 : ℝ) • restrictSupport ({0} : Finset (Fin 2)) (inexactErrataGrad x5) by abel,
      smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
      EuclideanSpace.real_norm_sq_eq]
    have hsum :
        (∑ j : ({0} : Finset (Fin 2)),
          (restrictSupport ({0} : Finset (Fin 2)) (inexactErrataGrad x5) j) ^ 2) =
          (inexactErrataGrad x5 0) ^ 2 := by
      change (∑ j : ({0} : Finset (Fin 2)), (inexactErrataGrad x5 j.1) ^ 2) = _
      rw [Finset.sum_coe_sort ({0} : Finset (Fin 2)) fun i ↦ (inexactErrataGrad x5 i) ^ 2,
        Finset.sum_singleton]
    rw [hsum, inexactErrataGrad_0]
    change (poly1Deriv (5 - 1)) ^ 2 = 64
    unfold poly1Deriv; norm_num
  refine ⟨isSymmetricConstraint_closedBall, isCompact_closedBall 2 10,
    ⟨hxStar_C, hxStar_sparse⟩, hxStar_supp, hxStar_full, hxStar_locmin,
    fun z hz ↦ hxStar_locmin z ⟨hz.1, hz.2.1, ?_⟩,
    hN_open, hxStar_N, hx5_N, hnot_conv, inexactErrata_lipGrad, hbdd_sub,
    bddBelow_feasibleSublevel Metric.isClosed_closedBall 1 inexactErrataObj_contDiff.continuous
      hbdd_sub,
    fun _ ↦ ⟨⟨hx5_C, hx5_sparse⟩, le_rfl⟩, fun _ ↦ le_rfl, fun T hT ↦ ?_,
    inexactErrata_hasRSC, inexactErrata_hasPG,
    fun k ↦ ⟨⟨hx5_C, hx5_supp.le⟩, hx5_N, ?_⟩,
    fun k ↦ ⟨by simp [cand], ?_, by simp [cand, x], by simp [cand, x]⟩,
    fun k _ ↦ ⟨xStar, by simp [cand], by dsimp only [x]; rw [htrial_star]⟩,
    fun k ↦ ⟨?_, mul_nonneg (by norm_num) (candGap_nonneg _ (by simp [cand]) (by simp [cand, x]))⟩,
    hx5_full, fun i hi ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
    exact (Finset.card_le_card hz.2.2).trans (by simp)
  · obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hT
    have hK' := hK K (le_refl K); dsimp only [x] at hK'; rw [hx5_supp] at hK'; exact hK'.symm
  · dsimp only [x]; rw [htrial_star]; exact hxStar_N
  · rintro z (rfl | rfl)
    · exact ⟨hx5_C, hx5_sparse⟩
    · exact ⟨hxStar_C, hxStar_sparse⟩
  · rw [add_zero, candMin_def]
    refine le_csInf ⟨inexactErrataObj x5, x5, by simp [cand], rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | rfl
    · exact le_rfl
    · exact hx5_lt_star.le
  · dsimp only [x] at hi; rw [hx5_supp, Finset.mem_singleton] at hi; subst hi
    change (1 : ℝ) ≤ |(5 : ℝ)|; norm_num
  · refine mem_safeguardAdmissible_iff.mpr ⟨by simp [cand, x], hx5_full, fun i hi ↦ ?_, Or.inl rfl⟩
    dsimp only [x] at hi; rw [hx5_supp, Finset.mem_singleton] at hi; subst hi
    change (1 : ℝ) ≤ |(5 : ℝ)|; norm_num
  · rintro ⟨k₀, h⟩
    have hk₀ := h k₀ (le_refl k₀)
    dsimp only [x] at hk₀
    rw [hnorm_G, sub_self] at hk₀
    norm_num at hk₀

end InexactDescentCounterexample

/-! ### 2. Missing trial-point invariance counterexample for Theorem 4 -/

section TrialInvarianceCounterexample

/-- Smooth `C²` quartic-perturbed quadratic on `EuclideanSpace ℝ (Fin 2)` refuting
Theorem 4 without `htrial_N`. -/
@[nolint defsWithUnderscore]
noncomputable def trialErrataObj (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * (z 0 - 2) ^ 2 + (1 / 2 : ℝ) * (z 1 - 2) ^ 2 +
    10000 * ((z 1 - 2) - (1 / 2 : ℝ) * (z 0 - 2)) ^ 4

/-- Exact gradient of `trialErrataObj`. -/
@[nolint defsWithUnderscore]
noncomputable def trialErrataGrad (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let d := (z 1 - 2) - (1 / 2 : ℝ) * (z 0 - 2)
  WithLp.toLp 2 ![8 * (z 0 - 2) - 20000 * d ^ 3, (z 1 - 2) + 40000 * d ^ 3]

/-- Convex open neighborhood around `(2, 2)` satisfying `HasRestrictedStrongConvexity`
(`μ = 1, L = 9`) for `trialErrataObj` without trial-point invariance. -/
@[nolint defsWithUnderscore]
def trialErrataN : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 0 - 2| < 2 ∧ |(z 1 - 2) - (1 / 2 : ℝ) * (z 0 - 2)| < 1 / 1000}

private noncomputable def dAff (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (z 1 - 2) - (1 / 2 : ℝ) * (z 0 - 2)

private noncomputable def dLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  proj1 - (1 / 2 : ℝ) • proj0

private lemma hasFDerivAt_dAff (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt dAff dLin z := by
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 - 2) proj1 z :=
    (proj1.hasFDerivAt (x := z)).sub_const 2
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w 0 - 2))
      ((1 / 2 : ℝ) • proj0) z := ((proj0.hasFDerivAt (x := z)).sub_const 2).const_mul (1 / 2 : ℝ)
  exact h1.sub h0

private lemma trialErrataGrad_0 (z : EuclideanSpace ℝ (Fin 2)) :
    trialErrataGrad z 0 = 8 * (z 0 - 2) - 20000 * (dAff z) ^ 3 := rfl

private lemma trialErrataGrad_1 (z : EuclideanSpace ℝ (Fin 2)) :
    trialErrataGrad z 1 = (z 1 - 2) + 40000 * (dAff z) ^ 3 := rfl

private lemma trialErrataObj_contDiff : ContDiff ℝ 2 trialErrataObj := by
  have hd : ContDiff ℝ 2 dAff :=
    (proj1.contDiff.sub contDiff_const).sub
      (contDiff_const.mul (proj0.contDiff.sub contDiff_const))
  have heq : trialErrataObj = fun z : EuclideanSpace ℝ (Fin 2) ↦
      4 * (proj0 z - 2) ^ 2 + (1 / 2 : ℝ) * (proj1 z - 2) ^ 2 + 10000 * (dAff z) ^ 4 := rfl
  rw [heq]
  exact ((contDiff_const.mul ((proj0.contDiff.sub contDiff_const).pow 2)).add
    (contDiff_const.mul ((proj1.contDiff.sub contDiff_const).pow 2))).add
    (contDiff_const.mul (hd.pow 4))

private lemma trialErrataObj_hasFDerivAt (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt trialErrataObj (innerSL ℝ (trialErrataGrad z)) z := by
  have h0 := hasFDerivAt_quadTerm 4 2 0 z
  have h1 := hasFDerivAt_quadTerm (1 / 2 : ℝ) 2 1 z
  have h4 := (((hasFDerivAt_dAff z).pow 4).const_mul (10000 : ℝ))
  have hsum : HasFDerivAt trialErrataObj
      (((2 * 4 * (z 0 - 2)) • proj0 + (2 * (1 / 2 : ℝ) * (z 1 - 2)) • proj1) +
        (10000 : ℝ) • ((4 • dAff z ^ (4 - 1)) • dLin)) z := (h0.add h1).add h4
  refine hsum.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, sub_apply,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, dLin]
  rw [trialErrataGrad_0, trialErrataGrad_1]
  change (2 * 4 * (z 0 - 2) * h 0 + 2 * (1 / 2) * (z 1 - 2) * h 1) +
      10000 * (4 * (dAff z) ^ (4 - 1) * (h 1 - 1 / 2 * h 0)) =
    h 0 * (8 * (z 0 - 2) - 20000 * (dAff z) ^ 3) + h 1 * ((z 1 - 2) + 40000 * (dAff z) ^ 3)
  ring

private lemma trialErrataObj_hess_apply (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ trialErrataObj) z v v =
      8 * (v 0) ^ 2 + (v 1) ^ 2 + 120000 * (dAff z) ^ 2 * (v 1 - (1 / 2 : ℝ) * v 0) ^ 2 := by
  have hf : fderiv ℝ trialErrataObj =
      ((fun w ↦ (8 * (w 0 - 2)) • proj0) + (fun w ↦ (w 1 - 2) • proj1)) +
        (fun w ↦ (40000 * (dAff w) ^ 3) • dLin) := by
    ext w h
    rw [(trialErrataObj_hasFDerivAt w).fderiv]
    simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, Pi.add_apply, add_apply, smul_apply, sub_apply, smul_eq_mul, dLin]
    rw [trialErrataGrad_0, trialErrataGrad_1]
    change h 0 * (8 * (w 0 - 2) - 20000 * (dAff w) ^ 3) + h 1 * ((w 1 - 2) + 40000 * (dAff w) ^ 3) =
      (8 * (w 0 - 2) * h 0 + (w 1 - 2) * h 1) + 40000 * (dAff w) ^ 3 * (h 1 - 1 / 2 * h 0)
    ring
  have hd0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (8 * (w 0 - 2)) • proj0)
      (((8 : ℝ) • proj0).smulRight proj0) z :=
    (((proj0.hasFDerivAt (x := z)).sub_const 2).const_mul 8).smul_const proj0
  have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1 - 2) • proj1)
      (proj1.smulRight proj1) z :=
    ((proj1.hasFDerivAt (x := z)).sub_const 2).smul_const proj1
  have hdAff3 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 40000 * (dAff w) ^ 3)
      ((120000 * (dAff z) ^ 2) • dLin) z := by
    refine (((hasFDerivAt_dAff z).pow 3).const_mul 40000).congr_fderiv ?_
    ext h
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hd2 := hdAff3.smul_const dLin
  rw [hf, ((hd0.add hd1).add hd2).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, sub_apply, smul_eq_mul,
    dLin]
  change ((8 * v 0 * v 0) + (v 1 * v 1)) +
      (120000 * (dAff z) ^ 2 * (v 1 - 1 / 2 * v 0)) * (v 1 - 1 / 2 * v 0) =
    8 * (v 0) ^ 2 + (v 1) ^ 2 + 120000 * (dAff z) ^ 2 * (v 1 - (1 / 2 : ℝ) * v 0) ^ 2
  ring

private lemma trialErrata_hasRSC :
    HasRestrictedStrongConvexity trialErrataObj ({0, 1} : Finset (Fin 2)) trialErrataN 1 9 := by
  refine ⟨trialErrataObj_contDiff, by norm_num, by norm_num, fun x hxN _ v ↦ ?_⟩
  set e := embedSupport ({0, 1} : Finset (Fin 2)) v
  rw [trialErrataObj_hess_apply]
  have hnv : ‖v‖ ^ 2 = (e 0) ^ 2 + (e 1) ^ 2 := by
    rw [← LinearIsometry.norm_map (embedSupport ({0, 1} : Finset (Fin 2))) v,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hd_sq : (dAff x) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    have hx : |dAff x| < 1 / 1000 := hxN.2
    rw [← sq_abs (dAff x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx.le 2
  have hw_sq : (e 1 - (1 / 2 : ℝ) * e 0) ^ 2 ≤ 2 * (e 1) ^ 2 + (1 / 2 : ℝ) * (e 0) ^ 2 := by
    nlinarith [sq_nonneg (e 1 + (1 / 2 : ℝ) * e 0)]
  have hlo : 1 * ‖v‖ ^ 2 ≤ 8 * (e 0) ^ 2 + (e 1) ^ 2 := by
    rw [hnv]; nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
  have hnonneg : 0 ≤ 120000 * (dAff x) ^ 2 * (e 1 - (1 / 2 : ℝ) * e 0) ^ 2 := by positivity
  have hhi_term : 120000 * (dAff x) ^ 2 * (e 1 - (1 / 2 : ℝ) * e 0) ^ 2 ≤
      (3 / 25 : ℝ) * (2 * (e 1) ^ 2 + (1 / 2 : ℝ) * (e 0) ^ 2) := by
    have hcoeff : (120000 : ℝ) * (1 / 1000 : ℝ) ^ 2 = 3 / 25 := by norm_num
    rw [← hcoeff]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd_sq (by norm_num)) hw_sq (sq_nonneg _)
      (by positivity)
  rw [hnv]
  constructor <;> nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]

private lemma trialErrata_convexN : Convex ℝ trialErrataN := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
  simp only [trialErrataN, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · calc |c₁ * x 0 + c₂ * y 0 - 2|
        = |c₁ * (x 0 - 2) + c₂ * (y 0 - 2)| := by
          congr 1; linear_combination 2 * hsum
      _ ≤ |c₁ * (x 0 - 2)| + |c₂ * (y 0 - 2)| := abs_add_le _ _
      _ = c₁ * |x 0 - 2| + c₂ * |y 0 - 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
      _ < c₁ * 2 + c₂ * 2 := by
          rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
          · rw [zero_add] at hsum; subst hsum; simpa using hy.1
          · have h1 : c₁ * |x 0 - 2| < c₁ * 2 := mul_lt_mul_of_pos_left hx.1 hc₁_pos
            have h2 : c₂ * |y 0 - 2| ≤ c₂ * 2 := mul_le_mul_of_nonneg_left hy.1.le hc₂
            linarith
      _ = 2 := by rw [← add_mul, hsum, one_mul]
  · calc |(c₁ * x 1 + c₂ * y 1 - 2) - (1 / 2 : ℝ) * (c₁ * x 0 + c₂ * y 0 - 2)|
        = |c₁ * ((x 1 - 2) - (1 / 2 : ℝ) * (x 0 - 2)) +
            c₂ * ((y 1 - 2) - (1 / 2 : ℝ) * (y 0 - 2))| := by
          congr 1; linear_combination hsum
      _ ≤ |c₁ * ((x 1 - 2) - (1 / 2 : ℝ) * (x 0 - 2))| +
            |c₂ * ((y 1 - 2) - (1 / 2 : ℝ) * (y 0 - 2))| := abs_add_le _ _
      _ = c₁ * |(x 1 - 2) - (1 / 2 : ℝ) * (x 0 - 2)| +
            c₂ * |(y 1 - 2) - (1 / 2 : ℝ) * (y 0 - 2)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
      _ < c₁ * (1 / 1000) + c₂ * (1 / 1000) := by
          rcases eq_or_lt_of_le hc₁ with rfl | hc₁_pos
          · rw [zero_add] at hsum; subst hsum; simpa using hy.2
          · have h1 : c₁ * |(x 1 - 2) - (1 / 2 : ℝ) * (x 0 - 2)| < c₁ * (1 / 1000) :=
              mul_lt_mul_of_pos_left hx.2 hc₁_pos
            have h2 : c₂ * |(y 1 - 2) - (1 / 2 : ℝ) * (y 0 - 2)| ≤ c₂ * (1 / 1000) :=
              mul_le_mul_of_nonneg_left hy.2.le hc₂
            linarith
      _ = 1 / 1000 := by rw [← add_mul, hsum, one_mul]

/-- **Counterexample to unguarded Theorem 4 without `htrial_N`
(`RZCW-PSS.tex` L2798–2839)**: on `n = 2, s = 2, C = Set.univ, T* = {0, 1}, x* = (2, 2)`,
smooth `C²` objective `trialErrataObj` on convex open `trialErrataN` satisfying
`HasRestrictedStrongConvexity` (`μ = 1, L = 9`) and `HasRestrictedPGErrorBound` (`μ_pg = 1`),
constant trajectory `x k = (3, 5 / 2) ∈ trialErrataN` satisfies `HasLocalCandidateRichness`, exact
acceptance, bounded sublevel sets, and the safeguard, while `restrictedPGTrial ∉ trialErrataN`. Yet
the objective gap `33 / 8` never contracts for any `K ≥ 0` and any `ρ ∈ (0, 1)`. -/
theorem counterexample_local_linear_without_trial_invariance :
    let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    let x0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 5 / 2]
    let TStar : Finset (Fin 2) := {0, 1}
    let trial : EuclideanSpace ℝ (Fin 2) := restrictedPGTrial Set.univ TStar 9 trialErrataGrad x0
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x0
    let cand : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {x0, trial}
    IsSymmetricConstraint .type2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsOpen trialErrataN ∧
      Convex ℝ trialErrataN ∧
      xStar ∈ liftedFixedSupport Set.univ TStar ∧
      xStar ∈ trialErrataN ∧
      HasRestrictedStrongConvexity trialErrataObj TStar trialErrataN 1 9 ∧
      (∀ z ∈ trialErrataN, activeSupport z ⊆ TStar →
        HasFDerivAt trialErrataObj (innerSL ℝ (trialErrataGrad z)) z) ∧
      HasRestrictedPGErrorBound Set.univ trialErrataObj trialErrataGrad xStar TStar
        trialErrataN 9 1 ∧
      (∀ z ∈ trialErrataN ∩ liftedFixedSupport Set.univ TStar,
        trialErrataObj xStar ≤ trialErrataObj z) ∧
      Bornology.IsBounded (feasibleSublevel Set.univ 2 trialErrataObj (x 0)) ∧
      x 0 ∈ Set.univ ∩ sparseSet 2 2 ∧
      IsFullSupport 2 (x 0) ∧
      (∀ i ∈ activeSupport (x 0), (1 : ℝ) ≤ |x 0 i|) ∧
      (∀ k, x (k + 1) ∈ safeguardAdmissible 2 trialErrataObj (x k) (cand k) 1 1) ∧
      (∀ k, (cand k).Finite ∧ x k ∈ cand k ∧ x (k + 1) ∈ cand k) ∧
      (∀ k, trialErrataObj (x (k + 1)) ≤ candMin trialErrataObj (cand k) + 0 ∧
        0 ≤ (1 / 2 : ℝ) * candGap trialErrataObj (x k) (cand k)) ∧
      (∀ T : Finset (Fin 2), (∀ᶠ k in atTop, activeSupport (x k) = T) → T = TStar) ∧
      (∀ k ≥ 0, x k ∈ trialErrataN) ∧
      HasLocalCandidateRichness Set.univ cand trialErrataObj trialErrataGrad x TStar 9 0 ∧
      trial ∉ trialErrataN ∧
      ¬ ∃ K ≥ 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ k ≥ K,
        trialErrataObj (x (k + 1)) - trialErrataObj xStar ≤
          (1 - ρ) * (trialErrataObj (x k) - trialErrataObj xStar) := by
  intro xStar x0 TStar trial x cand
  have hN_open : IsOpen trialErrataN :=
    (isOpen_lt (continuous_abs.comp (proj0.continuous.sub continuous_const))
      continuous_const).inter
      (isOpen_lt (continuous_abs.comp ((proj1.continuous.sub continuous_const).sub
        (continuous_const.mul (proj0.continuous.sub continuous_const)))) continuous_const)
  have hxStar_mem : xStar ∈ trialErrataN := by simp [trialErrataN, xStar]
  have hx0_mem : x0 ∈ trialErrataN := by simp [trialErrataN, x0]; norm_num
  have hx0_supp : activeSupport x0 = TStar := by
    ext i; fin_cases i <;> simp [x0, TStar]
  have hpg : HasRestrictedPGErrorBound Set.univ trialErrataObj trialErrataGrad xStar TStar
      trialErrataN 9 1 := by
    refine ⟨by norm_num, fun z hzN _ ↦ ?_⟩
    let w := restrictSupport TStar z; let wStar := restrictSupport TStar xStar
    have ht := restrictedObj_strongConvex_tangent_le_of_rsc trialErrata_hasRSC
      (fun w _ _ ↦ trialErrataObj_hasFDerivAt w)
      (trialErrata_convexN.linear_preimage (embedSupport TStar).toLinearMap)
      (Set.image_preimage_subset _ _) (show w ∈ embedSupport TStar ⁻¹' trialErrataN by
        rw [Set.mem_preimage, embedSupport_restrictSupport_of_subset (by
          intro i _; fin_cases i <;> simp [TStar])]
        exact hzN)
      (show wStar ∈ embedSupport TStar ⁻¹' trialErrataN by
        rw [Set.mem_preimage, embedSupport_restrictSupport_of_subset (by
          intro i _; fin_cases i <;> simp [TStar])]
        exact hxStar_mem)
    have heq_z : embedSupport TStar w = z := embedSupport_restrictSupport_of_subset (by
      intro i _; fin_cases i <;> simp [TStar])
    have heq_s : embedSupport TStar wStar = xStar := embedSupport_restrictSupport_of_subset (by
      intro i _; fin_cases i <;> simp [TStar])
    rw [heq_z, heq_s] at ht
    set gT := restrictSupport TStar (trialErrataGrad z)
    have hnorm_G : ‖restrictedProjGradMap Set.univ TStar 9 trialErrataGrad z‖ ^ 2 = ‖gT‖ ^ 2 := by
      rw [restrictedProjGradMap_def, restrictedSet_univ, metricProj_univ,
        show w - (w - (1 / 9 : ℝ) • gT) = (1 / 9 : ℝ) • gT by abel,
        smul_smul, show (9 : ℝ) * (1 / 9) = 1 by norm_num, one_smul]
    have hcs : 0 ≤ (1 / 2 : ℝ) * ‖gT - (w - wStar)‖ ^ 2 := by positivity
    rw [norm_sub_sq_real] at hcs
    rw [show wStar - w = -(w - wStar) by abel, inner_neg_right, norm_neg] at ht
    rw [hnorm_G]
    linarith
  have htrial_eq : trial = WithLp.toLp 2 ![2 + 1 / 9, 2 + 4 / 9] := by
    dsimp only [trial]
    rw [restrictedPGTrial_def, restrictedSet_univ, metricProj_univ]
    refine fin2_cases_eq ?_ ?_
    · rw [embedSupport_apply_mem _ (by simp [TStar])]
      simp only [PiLp.sub_apply, PiLp.smul_apply, restrictSupport_apply, smul_eq_mul]
      rw [trialErrataGrad_0]
      change 3 - (1 / 9 : ℝ) * (8 * (3 - 2) - 20000 * (dAff x0) ^ 3) = 2 + 1 / 9
      change 3 - (1 / 9 : ℝ) * (8 * (3 - 2) - 20000 * ((5 / 2 - 2) - 1 / 2 * (3 - 2)) ^ 3) =
        2 + 1 / 9
      norm_num
    · rw [embedSupport_apply_mem _ (by simp [TStar])]
      simp only [PiLp.sub_apply, PiLp.smul_apply, restrictSupport_apply, smul_eq_mul]
      rw [trialErrataGrad_1]
      change 5 / 2 - (1 / 9 : ℝ) * ((5 / 2 - 2) + 40000 * (dAff x0) ^ 3) = 2 + 4 / 9
      change 5 / 2 - (1 / 9 : ℝ) * ((5 / 2 - 2) + 40000 * ((5 / 2 - 2) - 1 / 2 * (3 - 2)) ^ 3) =
        2 + 4 / 9
      norm_num
  have htrial_notN : trial ∉ trialErrataN := by
    rw [htrial_eq]
    intro h
    have h2 : |(2 + 4 / 9 - 2 : ℝ) - (1 / 2 : ℝ) * (2 + 1 / 9 - 2)| < 1 / 1000 := h.2
    norm_num at h2
  have hx0_lt_trial : trialErrataObj x0 ≤ trialErrataObj trial := by
    rw [htrial_eq]
    change 4 * (3 - 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * (5 / 2 - 2) ^ 2 +
        10000 * ((5 / 2 - 2) - (1 / 2 : ℝ) * (3 - 2)) ^ 4 ≤
      4 * (2 + 1 / 9 - 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * (2 + 4 / 9 - 2) ^ 2 +
        10000 * ((2 + 4 / 9 - 2) - (1 / 2 : ℝ) * (2 + 1 / 9 - 2)) ^ 4
    norm_num
  refine ⟨isSymmetricConstraint_univ, hN_open, trialErrata_convexN,
    ⟨trivial, fun i _ ↦ by fin_cases i <;> simp [TStar]⟩, hxStar_mem, trialErrata_hasRSC,
    fun z _ _ ↦ trialErrataObj_hasFDerivAt z, hpg, fun z _ ↦ ?_, ?_, ⟨trivial, ?_⟩, ?_,
    fun i hi ↦ ?_, fun k ↦ ?_, fun k ↦ ⟨by simp [cand], by simp [cand, x], by simp [cand, x]⟩,
    fun k ↦ ⟨?_, mul_nonneg (by norm_num) (candGap_nonneg _ (by simp [cand]) (by simp [cand, x]))⟩,
    fun T hT ↦ ?_, fun k _ ↦ hx0_mem, fun k _ ↦ ⟨trial, by simp [cand], le_rfl⟩, htrial_notN, ?_⟩
  · change 4 * (2 - 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * (2 - 2) ^ 2 +
        10000 * ((2 - 2) - (1 / 2 : ℝ) * (2 - 2)) ^ 4 ≤
      4 * (z 0 - 2) ^ 2 + (1 / 2 : ℝ) * (z 1 - 2) ^ 2 +
        10000 * ((z 1 - 2) - (1 / 2 : ℝ) * (z 0 - 2)) ^ 4
    have hnonneg :
        0 ≤ 4 * (z 0 - 2) ^ 2 + (1 / 2 : ℝ) * (z 1 - 2) ^ 2 +
          10000 * ((z 1 - 2) - (1 / 2 : ℝ) * (z 0 - 2)) ^ 4 := by positivity
    linarith
  · rw [Metric.isBounded_iff_subset_closedBall xStar]
    refine ⟨3, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hf : trialErrataObj z ≤ trialErrataObj x0 := hz.2
    have h0 : 0 ≤ ((z 1 - 2) - (1 / 2 : ℝ) * (z 0 - 2)) ^ 4 := by positivity
    have hx0v : trialErrataObj x0 = 33 / 8 := by
      change 4 * (3 - 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * (5 / 2 - 2) ^ 2 +
        10000 * ((5 / 2 - 2) - (1 / 2 : ℝ) * (3 - 2)) ^ 4 = 33 / 8; norm_num
    rw [hx0v] at hf
    change 4 * (z 0 - 2) ^ 2 + (1 / 2 : ℝ) * (z 1 - 2) ^ 2 +
        10000 * ((z 1 - 2) - (1 / 2 : ℝ) * (z 0 - 2)) ^ 4 ≤ 33 / 8 at hf
    change (z 0 - 2) ^ 2 + (z 1 - 2) ^ 2 ≤ 3 ^ 2
    linarith [sq_nonneg (z 0 - 2), sq_nonneg (z 1 - 2)]
  · rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm, hx0_supp]; simp [TStar]
  · rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm]; dsimp only [x]; rw [hx0_supp]
    simp [TStar]
  · dsimp only [x] at hi ⊢; rw [hx0_supp] at hi; fin_cases i <;> simp [x0]; norm_num
  · refine mem_safeguardAdmissible_iff.mpr ⟨by simp [cand, x], ?_, fun i hi ↦ ?_, Or.inl rfl⟩
    · rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm]; dsimp only [x]; rw [hx0_supp]
      simp [TStar]
    · dsimp only [x] at hi ⊢; rw [hx0_supp] at hi; fin_cases i <;> simp [x0]; norm_num
  · rw [add_zero, candMin_def]
    refine le_csInf ⟨trialErrataObj x0, x0, by simp [cand], rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | rfl
    · exact le_rfl
    · exact hx0_lt_trial
  · obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hT
    have hK' := hK K (le_refl K); dsimp only [x] at hK'; rw [hx0_supp] at hK'; exact hK'.symm
  · rintro ⟨K, _, ρ, hρ, hrate⟩
    have hK := hrate K (le_refl K)
    dsimp only [x] at hK
    have hgap_pos : 0 < trialErrataObj x0 - trialErrataObj xStar := by
      change 0 < (4 * (3 - 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * (5 / 2 - 2) ^ 2 +
          10000 * ((5 / 2 - 2) - (1 / 2 : ℝ) * (3 - 2)) ^ 4) -
        (4 * (2 - 2 : ℝ) ^ 2 + (1 / 2 : ℝ) * (2 - 2) ^ 2 +
          10000 * ((2 - 2) - (1 / 2 : ℝ) * (2 - 2)) ^ 4)
      norm_num
    nlinarith [hρ.1]

end TrialInvarianceCounterexample

/-! ### 3. Counterexample to literal `∀ k ≥ k₀` prior to support stabilization -/

section BeforeStabilizationCounterexample

/-- Smooth quadratic `10 * (z 0 - 1)² + (z 1 - 10)²` on `EuclideanSpace ℝ (Fin 2)` refuting
literal `∀ k ≥ k₀` in Theorem 4 before support stabilization. -/
@[nolint defsWithUnderscore]
def k0ErrataObj (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 * (z 0 - 1) ^ 2 + (z 1 - 10) ^ 2

/-- Gradient of `k0ErrataObj`. -/
@[nolint defsWithUnderscore]
def k0ErrataGrad (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![20 * (z 0 - 1), 2 * (z 1 - 10)]

/-- Local minimizer `(0, 10)` on `{z | activeSupport z ⊆ {1}}`. -/
@[nolint defsWithUnderscore]
def k0ErrataStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 10]

private lemma k0ErrataGrad_0 (z : EuclideanSpace ℝ (Fin 2)) :
    k0ErrataGrad z 0 = 20 * (z 0 - 1) := rfl

private lemma k0ErrataGrad_1 (z : EuclideanSpace ℝ (Fin 2)) :
    k0ErrataGrad z 1 = 2 * (z 1 - 10) := rfl

private lemma k0ErrataObj_contDiff : ContDiff ℝ 2 k0ErrataObj := by
  have heq : k0ErrataObj = fun z : EuclideanSpace ℝ (Fin 2) ↦
      10 * (proj0 z - 1) ^ 2 + (proj1 z - 10) ^ 2 := rfl
  rw [heq]
  exact (contDiff_const.mul ((proj0.contDiff.sub contDiff_const).pow 2)).add
    ((proj1.contDiff.sub contDiff_const).pow 2)

private lemma k0ErrataObj_hasFDerivAt (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt k0ErrataObj (innerSL ℝ (k0ErrataGrad z)) z := by
  have h0 := hasFDerivAt_quadTerm 10 1 0 z
  have h1 := ((proj1.hasFDerivAt (x := z)).sub_const 10).pow 2
  have hsum : HasFDerivAt k0ErrataObj
      ((2 * 10 * (z 0 - 1)) • proj0 + (2 • (proj1 z - 10) ^ (2 - 1)) • proj1) z := h0.add h1
  refine hsum.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  rw [k0ErrataGrad_0, k0ErrataGrad_1]
  change 2 * 10 * (z 0 - 1) * h 0 + 2 * (z 1 - 10) ^ (2 - 1) * h 1 =
    h 0 * (20 * (z 0 - 1)) + h 1 * (2 * (z 1 - 10))
  ring

private lemma k0ErrataObj_hess_apply (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ k0ErrataObj) z v v = 20 * (v 0) ^ 2 + 2 * (v 1) ^ 2 := by
  have hf : fderiv ℝ k0ErrataObj =
      (fun w ↦ (20 * (w 0 - 1)) • proj0) + (fun w ↦ (2 * (w 1 - 10)) • proj1) := by
    ext w h
    rw [(k0ErrataObj_hasFDerivAt w).fderiv]
    simp only [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, Pi.add_apply, add_apply, smul_apply, smul_eq_mul]
    rw [k0ErrataGrad_0, k0ErrataGrad_1]
    change h 0 * (20 * (w 0 - 1)) + h 1 * (2 * (w 1 - 10)) =
      20 * (w 0 - 1) * h 0 + 2 * (w 1 - 10) * h 1
    ring
  have hd0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (20 * (w 0 - 1)) • proj0)
      (((20 : ℝ) • proj0).smulRight proj0) z :=
    (((proj0.hasFDerivAt (x := z)).sub_const 1).const_mul 20).smul_const proj0
  have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (2 * (w 1 - 10)) • proj1)
      (((2 : ℝ) • proj1).smulRight proj1) z :=
    (((proj1.hasFDerivAt (x := z)).sub_const 10).const_mul 2).smul_const proj1
  rw [hf, (hd0.add hd1).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  change 20 * v 0 * v 0 + 2 * v 1 * v 1 = 20 * (v 0) ^ 2 + 2 * (v 1) ^ 2
  ring

/-- **Counterexample to literal `∀ k ≥ k₀` in Theorem 4
(`RZCW-PSS.tex` L2798–2839)**: on `n = 2, s = 1, C = Set.univ`, smooth quadratic `k0ErrataObj`,
`T* = {1}`, ball neighborhood `N = Metric.ball k0ErrataStar 12` (convex and trial-invariant),
`k₀ = 0`, `x 0 = x 1 = (1, 0) ∈ N`, and `x (k + 2) = k0ErrataStar = (0, 10)`, every hypothesis of
`local_linear_rate_under_safeguard_ball` holds starting from `k₀ = 0` (so contraction holds from
`K = 2`), yet `f (x 1) - f x* = 90 = f (x 0) - f x*`, falsifying contraction at `k = k₀ = 0` for
every `ρ ∈ (0, 1)`. -/
theorem counterexample_local_linear_at_k0_before_stabilization :
    let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let pTrial : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 5]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ match k with
      | 0 => p0
      | 1 => p0
      | _ + 2 => k0ErrataStar
    let cand : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ match k with
      | 0 => {p0, pTrial}
      | 1 => {p0, pTrial, k0ErrataStar}
      | _ + 2 => {k0ErrataStar}
    IsSymmetricConstraint .type2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (0 : ℝ) < 12 ∧
      k0ErrataStar ∈ liftedFixedSupport Set.univ {1} ∧
      HasRestrictedStrongConvexity k0ErrataObj ({1} : Finset (Fin 2))
        (Metric.ball k0ErrataStar 12) 2 100 ∧
      (∀ z ∈ Metric.ball k0ErrataStar 12, activeSupport z ⊆ {1} →
        HasFDerivAt k0ErrataObj (innerSL ℝ (k0ErrataGrad z)) z) ∧
      HasRestrictedPGErrorBound Set.univ k0ErrataObj k0ErrataGrad k0ErrataStar {1}
        (Metric.ball k0ErrataStar 12) 100 2 ∧
      (∀ z ∈ Metric.ball k0ErrataStar 12 ∩ liftedFixedSupport Set.univ {1},
        k0ErrataObj k0ErrataStar ≤ k0ErrataObj z) ∧
      Bornology.IsBounded (feasibleSublevel Set.univ 1 k0ErrataObj (x 0)) ∧
      x 0 ∈ Set.univ ∩ sparseSet 2 1 ∧
      IsFullSupport 1 (x 0) ∧
      (∀ i ∈ activeSupport (x 0), (1 : ℝ) ≤ |x 0 i|) ∧
      (∀ k, x (k + 1) ∈ safeguardAdmissible 1 k0ErrataObj (x k) (cand k) 1 1) ∧
      (∀ k, (cand k).Finite ∧ x k ∈ cand k ∧ x (k + 1) ∈ cand k) ∧
      (∀ k, k0ErrataObj (x (k + 1)) ≤ candMin k0ErrataObj (cand k) + 0 ∧
        0 ≤ (1 / 2 : ℝ) * candGap k0ErrataObj (x k) (cand k)) ∧
      (∀ T : Finset (Fin 2), (∀ᶠ k in atTop, activeSupport (x k) = T) → T = {1}) ∧
      (∀ k ≥ 0, x k ∈ Metric.ball k0ErrataStar 12) ∧
      HasLocalCandidateRichness Set.univ cand k0ErrataObj k0ErrataGrad x {1} 100 0 ∧
      ¬ ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ k ≥ 0,
        k0ErrataObj (x (k + 1)) - k0ErrataObj k0ErrataStar ≤
          (1 - ρ) * (k0ErrataObj (x k) - k0ErrataObj k0ErrataStar) := by
  intro p0 pTrial x cand
  have hrsc : HasRestrictedStrongConvexity k0ErrataObj ({1} : Finset (Fin 2))
      (Metric.ball k0ErrataStar 12) 2 100 := by
    refine ⟨k0ErrataObj_contDiff, by norm_num, by norm_num, fun _ _ _ v ↦ ?_⟩
    rw [k0ErrataObj_hess_apply]
    have hv0 : embedSupport ({1} : Finset (Fin 2)) v 0 = 0 :=
      embedSupport_apply_notMem _ (by simp)
    have hnv : ‖v‖ ^ 2 = (embedSupport ({1} : Finset (Fin 2)) v 1) ^ 2 := by
      rw [← LinearIsometry.norm_map (embedSupport ({1} : Finset (Fin 2))) v,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hv0]
      ring
    rw [hv0, hnv]
    constructor <;> nlinarith [sq_nonneg (embedSupport ({1} : Finset (Fin 2)) v 1)]
  have hpg : HasRestrictedPGErrorBound Set.univ k0ErrataObj k0ErrataGrad k0ErrataStar {1}
      (Metric.ball k0ErrataStar 12) 100 2 := by
    refine ⟨by norm_num, fun z _ hz_supp ↦ ?_⟩
    have hz0 : z 0 = 0 := by
      by_contra hne
      have hm := hz_supp (mem_activeSupport_iff.mpr hne)
      simp at hm
    have hnorm_sq :
        ‖restrictedProjGradMap Set.univ {1} 100 k0ErrataGrad z‖ ^ 2 =
          (2 * (z 1 - 10)) ^ 2 := by
      rw [restrictedProjGradMap_def, restrictedSet_univ, metricProj_univ,
        show restrictSupport ({1} : Finset (Fin 2)) z -
          (restrictSupport ({1} : Finset (Fin 2)) z -
            (1 / 100 : ℝ) • restrictSupport ({1} : Finset (Fin 2)) (k0ErrataGrad z)) =
          (1 / 100 : ℝ) • restrictSupport ({1} : Finset (Fin 2)) (k0ErrataGrad z) by abel,
        smul_smul, show (100 : ℝ) * (1 / 100) = 1 by norm_num, one_smul,
        EuclideanSpace.real_norm_sq_eq]
      have hsum :
          (∑ j : ({1} : Finset (Fin 2)),
            (restrictSupport ({1} : Finset (Fin 2)) (k0ErrataGrad z) j) ^ 2) =
            (k0ErrataGrad z 1) ^ 2 := by
        change (∑ j : ({1} : Finset (Fin 2)), (k0ErrataGrad z j.1) ^ 2) = _
        rw [Finset.sum_coe_sort ({1} : Finset (Fin 2)) fun i ↦ (k0ErrataGrad z i) ^ 2,
          Finset.sum_singleton]
      rw [hsum, k0ErrataGrad_1]
    rw [hnorm_sq]
    change 2 * 2 * (10 * (z 0 - 1) ^ 2 + (z 1 - 10) ^ 2 -
        (10 * (0 - 1 : ℝ) ^ 2 + (10 - 10) ^ 2)) ≤ (2 * (z 1 - 10)) ^ 2
    rw [hz0]
    ring_nf
    exact le_rfl
  have hp0_ball : p0 ∈ Metric.ball k0ErrataStar 12 := by
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 - 0 : ℝ) ^ 2 + (0 - 10) ^ 2 < 12 ^ 2
    norm_num
  have hp0_supp : activeSupport p0 = {0} := by
    ext i; fin_cases i <;> simp [p0]
  have hstar_supp : activeSupport k0ErrataStar = {1} := by
    ext i; fin_cases i <;> simp [k0ErrataStar]
  have htrial_p0 : restrictedPGTrial Set.univ {1} 100 k0ErrataGrad p0 = pTrial := by
    rw [restrictedPGTrial_def, restrictedSet_univ, metricProj_univ]
    refine fin2_cases_eq (embedSupport_apply_notMem _ (by simp)) ?_
    rw [embedSupport_apply_mem _ (by simp)]
    simp only [PiLp.sub_apply, PiLp.smul_apply, restrictSupport_apply, smul_eq_mul]
    rw [k0ErrataGrad_1]
    change (0 : ℝ) - (1 / 100 : ℝ) * (2 * (0 - 10)) = 1 / 5
    norm_num
  have htrial_star :
      restrictedPGTrial Set.univ {1} 100 k0ErrataGrad k0ErrataStar = k0ErrataStar := by
    rw [restrictedPGTrial_def, restrictedSet_univ, metricProj_univ]
    refine fin2_cases_eq (embedSupport_apply_notMem _ (by simp)) ?_
    rw [embedSupport_apply_mem _ (by simp)]
    simp only [PiLp.sub_apply, PiLp.smul_apply, restrictSupport_apply, smul_eq_mul]
    rw [k0ErrataGrad_1]
    change (10 : ℝ) - (1 / 100 : ℝ) * (2 * (10 - 10)) = 10
    norm_num
  have hp0_le_trial : k0ErrataObj p0 ≤ k0ErrataObj pTrial := by
    change 10 * (1 - 1 : ℝ) ^ 2 + (0 - 10) ^ 2 ≤ 10 * (0 - 1) ^ 2 + (1 / 5 - 10) ^ 2
    norm_num
  have hstar_le_p0 : k0ErrataObj k0ErrataStar ≤ k0ErrataObj p0 := by
    change 10 * (0 - 1 : ℝ) ^ 2 + (10 - 10) ^ 2 ≤ 10 * (1 - 1) ^ 2 + (0 - 10) ^ 2
    norm_num
  have hstar_le_trial : k0ErrataObj k0ErrataStar ≤ k0ErrataObj pTrial := by
    change 10 * (0 - 1 : ℝ) ^ 2 + (10 - 10) ^ 2 ≤ 10 * (0 - 1) ^ 2 + (1 / 5 - 10) ^ 2
    norm_num
  refine ⟨isSymmetricConstraint_univ, by norm_num, ⟨trivial, hstar_supp.le⟩, hrsc,
    fun z _ _ ↦ k0ErrataObj_hasFDerivAt z, hpg, fun z hz ↦ ?_, ?_, ⟨trivial, ?_⟩, ?_,
    fun i hi ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun T hT ↦ ?_, fun k _ ↦ ?_,
    fun k _ ↦ ?_, ?_⟩
  · have hz0 : z 0 = 0 := by
      by_contra hne; have hm := hz.2.2 (mem_activeSupport_iff.mpr hne); simp at hm
    change 10 * (0 - 1 : ℝ) ^ 2 + (10 - 10) ^ 2 ≤ 10 * (z 0 - 1) ^ 2 + (z 1 - 10) ^ 2
    rw [hz0]; nlinarith [sq_nonneg (z 1 - 10)]
  · rw [Metric.isBounded_iff_subset_closedBall (WithLp.toLp 2 ![1, 10])]
    refine ⟨10, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hf : k0ErrataObj z ≤ k0ErrataObj (x 0) := hz.2
    have hx0v : k0ErrataObj (x 0) = 100 := by
      change 10 * (1 - 1 : ℝ) ^ 2 + (0 - 10) ^ 2 = 100; norm_num
    change 10 * (z 0 - 1) ^ 2 + (z 1 - 10) ^ 2 ≤ _ at hf
    change (z 0 - 1) ^ 2 + (z 1 - 10) ^ 2 ≤ 10 ^ 2
    linarith [sq_nonneg (z 0 - 1)]
  · rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]; dsimp only [x]; rw [hp0_supp]; simp
  · rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm]; dsimp only [x]; rw [hp0_supp]; simp
  · dsimp only [x] at hi; rw [hp0_supp, Finset.mem_singleton] at hi; subst hi
    change (1 : ℝ) ≤ |(1 : ℝ)|; norm_num
  · rcases k with _ | _ | k
    · refine mem_safeguardAdmissible_iff.mpr ⟨by simp [x, cand], ?_, fun i hi ↦ ?_, Or.inl rfl⟩
      · rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, hp0_supp]; simp
      · rw [hp0_supp, Finset.mem_singleton] at hi; subst hi; change (1 : ℝ) ≤ |(1 : ℝ)|; norm_num
    · refine mem_safeguardAdmissible_iff.mpr ⟨by simp [x, cand], ?_, fun i hi ↦ ?_, Or.inr ?_⟩
      · rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, hstar_supp]; simp
      · rw [hstar_supp, Finset.mem_singleton] at hi; subst hi
        change (1 : ℝ) ≤ |(10 : ℝ)|; norm_num
      · change (1 : ℝ) ≤ (10 * (1 - 1 : ℝ) ^ 2 + (0 - 10) ^ 2) -
          (10 * (0 - 1 : ℝ) ^ 2 + (10 - 10) ^ 2); norm_num
    · refine mem_safeguardAdmissible_iff.mpr ⟨?_, ?_, fun i hi ↦ ?_, Or.inl rfl⟩
      · exact Set.mem_singleton k0ErrataStar
      · rw [isFullSupport_iff, ← card_activeSupport_eq_l0Norm, hstar_supp]; simp
      · rw [hstar_supp, Finset.mem_singleton] at hi; subst hi
        change (1 : ℝ) ≤ |(10 : ℝ)|; norm_num
  · rcases k with _ | _ | k
    · exact ⟨by simp [cand], by simp [cand, x], by simp [cand, x]⟩
    · exact ⟨by simp [cand], by simp [cand, x], by simp [cand, x]⟩
    · refine ⟨by simp [cand], ?_, ?_⟩ <;> exact Set.mem_singleton_iff.mpr rfl
  · have hcand_fin : (cand k).Finite := by rcases k with _ | _ | k <;> simp [cand]
    have hx_mem : x k ∈ cand k := by rcases k with _ | _ | k <;> simp [cand, x]
    refine ⟨?_, mul_nonneg (by norm_num) (candGap_nonneg _ hcand_fin hx_mem)⟩
    rw [add_zero, candMin_def]
    rcases k with _ | _ | k
    · refine le_csInf ⟨k0ErrataObj p0, p0, by simp [cand], rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl
      · exact le_rfl
      · exact hp0_le_trial
    · refine le_csInf ⟨k0ErrataObj k0ErrataStar, k0ErrataStar, by simp [cand], rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl | rfl
      · exact hstar_le_p0
      · exact hstar_le_trial
      · exact le_rfl
    · refine le_csInf ⟨k0ErrataObj k0ErrataStar, k0ErrataStar, by simp [cand], rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [Set.mem_singleton_iff.mp hz]
  · obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hT
    have hK' := hK (K + 2) (by omega)
    have hx_eq : x (K + 2) = k0ErrataStar := rfl
    rw [hx_eq, hstar_supp] at hK'; exact hK'.symm
  · rcases k with _ | _ | k
    · exact hp0_ball
    · exact hp0_ball
    · exact Metric.mem_ball_self (by norm_num)
  · rcases k with _ | _ | k
    · refine ⟨pTrial, by simp [cand], ?_⟩; dsimp only [x]; rw [htrial_p0]
    · refine ⟨pTrial, by simp [cand], ?_⟩; dsimp only [x]; rw [htrial_p0]
    · refine ⟨k0ErrataStar, by simp [cand], ?_⟩; dsimp only [x]; rw [htrial_star]
  · rintro ⟨ρ, hρ, hrate⟩
    have h0 := hrate 0 (le_refl 0)
    have hval0 : k0ErrataObj (x 0) - k0ErrataObj k0ErrataStar = 90 := by
      change (10 * (1 - 1 : ℝ) ^ 2 + (0 - 10) ^ 2) -
        (10 * (0 - 1 : ℝ) ^ 2 + (10 - 10) ^ 2) = 90
      norm_num
    have hval1 : k0ErrataObj (x 1) - k0ErrataObj k0ErrataStar = 90 := hval0
    rw [hval0] at h0
    nlinarith [hρ.1]

end BeforeStabilizationCounterexample

end Papers.arxiv_2606_28124
