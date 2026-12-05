module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Neel Patel, Meisam
   Razaviyayn, Vahab Mirrokni, "Less is More: Convergence Benefits of Fewer Data Weight Updates
   over Longer Horizon", arXiv:2602.19510 (v1), https://arxiv.org/abs/2602.19510. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19510.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Motivating One-Dimensional Quadratic Example and Failure of Greedy Unrolling

This module formalizes the one-dimensional two-domain quadratic bilevel example, its exact
unrolled dynamics, and the formal horizon dichotomy from Section 5 and Appendix A of Das, Patel,
Razaviyayn, and Mirrokni, `arXiv:2602.19510v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_19510.ofScalar`, `quadDomainLoss`, `quadValLoss`, `pairWeight`,
  `thetaStar_quadDomainLoss`, `outerObj_quad`, `isMinOn_outerObj_quad_iff`, `outerOptVal_quad` —
  two-domain quadratic problem and unique simplex optimum `pairWeight 1 = ![1, 0]`.
* `Papers.arxiv_2602_19510.alg1Weights_quad_mem_simplexSet_and_pos`, `alg1Theta_quad_succ_zero`,
  `unrolledHypergrad_quad_sub`, `alg1Weights_quad_succ_zero` — exact specialization of Algorithm 1
  to the scalar parameter, hypergradient, and multiplicative-weights recursions.
* `Papers.arxiv_2602_19510.quadThresholdR`, `quadHorizonT`, `quadBeta`,
  `alg1Weights_quadHorizonT_ge`, `alg1Weights_quad_one_lt_half`,
  `tendsto_alg1Weights_quad_one_atTop`, `isTheta_quadHorizonT_log`,
  `quad_greedy_failure_and_horizon_recovery` — failure of `T = 1` vs. recovery under `T = Θ(log R)`.

## Source correspondence

* Section 5 (`\label{lin:reg-example}`, `main.tex:306-325`):
  `ofScalar`, `quadDomainLoss`, `quadValLoss`, `pairWeight`, `thetaStar_quadDomainLoss`,
  `outerObj_quad`, `isMinOn_outerObj_quad_iff`, `outerOptVal_quad`, `isTheta_quadHorizonT_log`,
  `quad_greedy_failure_and_horizon_recovery`.
* Appendix A (`\label{eq:39}`, Theorem A.1,
  `main.tex:675-808`): `alg1Weights_quad_mem_simplexSet_and_pos`, `alg1Theta_quad_succ_zero`,
  `unrolledHypergrad_quad_sub`, `alg1Weights_quad_succ_zero`, `quadThresholdR`, `quadHorizonT`,
  `quadBeta`, `alg1Weights_quadHorizonT_ge`, `alg1Weights_quad_one_lt_half`,
  `tendsto_alg1Weights_quad_one_atTop`, `quad_horizon_dichotomy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_19510

open Set Filter Asymptotics
open scoped Gradient BigOperators InnerProductSpace

/-! ### Two-Domain Quadratic Bilevel Problem -/

/-- Canonical embedding of $x \in \mathbb{R}$ into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def ofScalar (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x)

lemma ofScalar_def (x : ℝ) :
    ofScalar x = (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ x) := by rfl
@[simp] lemma ofScalar_apply (x : ℝ) (i : Fin 1) : ofScalar x i = x := by rfl
@[simp] lemma ofScalar_zero : ofScalar 0 = 0 := by ext i; simp

private lemma eq_ofScalar (θ : EuclideanSpace ℝ (Fin 1)) : θ = ofScalar (θ 0) := by
  ext i; rw [Subsingleton.elim i 0, ofScalar_apply]

/-- Per-domain quadratic training losses $\ell_1(\theta) = \theta^2 / 2$ and
$\ell_2(\theta) = (\theta - 1)^2 / 2$ on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def quadDomainLoss : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  ![fun θ ↦ (θ 0) ^ 2 / 2, fun θ ↦ (θ 0 - 1) ^ 2 / 2]

lemma quadDomainLoss_def :
    quadDomainLoss = ![fun θ ↦ (θ 0) ^ 2 / 2, fun θ ↦ (θ 0 - 1) ^ 2 / 2] := by rfl
@[simp] lemma quadDomainLoss_zero (θ : EuclideanSpace ℝ (Fin 1)) :
    quadDomainLoss 0 θ = (θ 0) ^ 2 / 2 := by rfl
@[simp] lemma quadDomainLoss_one (θ : EuclideanSpace ℝ (Fin 1)) :
    quadDomainLoss 1 θ = (θ 0 - 1) ^ 2 / 2 := by rfl

/-- Quadratic validation loss $\mathcal{L}_{\mathrm{V}}(\theta) = \theta^2 / 2$. -/
noncomputable def quadValLoss (θ : EuclideanSpace ℝ (Fin 1)) : ℝ := (θ 0) ^ 2 / 2

lemma quadValLoss_def (θ : EuclideanSpace ℝ (Fin 1)) : quadValLoss θ = (θ 0) ^ 2 / 2 := by rfl
@[simp] lemma quadValLoss_apply (θ : EuclideanSpace ℝ (Fin 1)) :
    quadValLoss θ = (θ 0) ^ 2 / 2 := by rfl

/-- Two-domain mixture weight vector $(w, 1 - w)$ parameterized by $w \in \mathbb{R}$. -/
def pairWeight (w : ℝ) : Fin 2 → ℝ := ![w, 1 - w]

lemma pairWeight_def (w : ℝ) : pairWeight w = ![w, 1 - w] := by rfl
@[simp] lemma pairWeight_zero (w : ℝ) : pairWeight w 0 = w := by rfl
@[simp] lemma pairWeight_one (w : ℝ) : pairWeight w 1 = 1 - w := by rfl

private lemma mem_simplexSet_two_iff {w : Fin 2 → ℝ} :
    w ∈ simplexSet 2 ↔ 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 + w 1 = 1 := by
  rw [mem_simplexSet_iff, Fin.forall_fin_two, Fin.sum_univ_two]; tauto

/-- `pairWeight w` belongs to `simplexSet 2` iff $w \in [0, 1]$. -/
theorem pairWeight_mem_simplexSet_iff {w : ℝ} :
    pairWeight w ∈ simplexSet 2 ↔ w ∈ Icc (0 : ℝ) 1 := by
  rw [mem_simplexSet_two_iff, mem_Icc]; simp only [pairWeight_zero, pairWeight_one]
  exact ⟨fun ⟨h0, h1, _⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith, by ring⟩⟩

private lemma pairWeight_fst_eq_of_sum_eq_one {w : Fin 2 → ℝ} (hsum : w 0 + w 1 = 1) :
    pairWeight (w 0) = w := by ext i; fin_cases i <;> simp; linarith

private lemma trainLoss_quadDomainLoss_apply (w : Fin 2 → ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    trainLoss quadDomainLoss w θ = w 0 * ((θ 0) ^ 2 / 2) + w 1 * ((θ 0 - 1) ^ 2 / 2) := by
  rw [trainLoss_apply, Fin.sum_univ_two, quadDomainLoss_zero, quadDomainLoss_one]

private lemma trainLoss_quadDomainLoss_eq_sq_of_sum_eq_one {w : Fin 2 → ℝ} (hsum : w 0 + w 1 = 1)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    trainLoss quadDomainLoss w θ = (θ 0 - (1 - w 0)) ^ 2 / 2 + w 0 * (1 - w 0) / 2 := by
  rw [trainLoss_quadDomainLoss_apply, show w 1 = 1 - w 0 by linarith]; ring

/-- On `simplexSet 2`, the unique global inner minimizer is $\theta^*(w) = 1 - w^{(0)}$. -/
theorem thetaStar_quadDomainLoss {w : Fin 2 → ℝ} (hw : w ∈ simplexSet 2) :
    thetaStar quadDomainLoss w = ofScalar (1 - w 0) := by
  obtain ⟨_, _, hsum⟩ := mem_simplexSet_two_iff.mp hw
  refine thetaStar_eq_of_isMinOn_of_unique (isMinOn_iff.mpr fun θ _ ↦ ?_) fun θ' hmin ↦ ?_
  · rw [trainLoss_quadDomainLoss_eq_sq_of_sum_eq_one hsum θ,
      trainLoss_quadDomainLoss_eq_sq_of_sum_eq_one hsum (ofScalar (1 - w 0))]
    simp only [ofScalar_apply, sub_self]; linarith [sq_nonneg (θ 0 - (1 - w 0))]
  · have hle := isMinOn_iff.mp hmin (ofScalar (1 - w 0)) (mem_univ _)
    rw [trainLoss_quadDomainLoss_eq_sq_of_sum_eq_one hsum θ',
      trainLoss_quadDomainLoss_eq_sq_of_sum_eq_one hsum (ofScalar (1 - w 0))] at hle
    simp only [ofScalar_apply, sub_self] at hle
    have hsq : (θ' 0 - (1 - w 0)) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    rw [eq_ofScalar θ', sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)]

/-- On `simplexSet 2`, the bilevel outer objective is $F(w) = (1 - w^{(0)})^2 / 2$. -/
theorem outerObj_quad {w : Fin 2 → ℝ} (hw : w ∈ simplexSet 2) :
    outerObj quadDomainLoss quadValLoss w = (1 - w 0) ^ 2 / 2 := by
  rw [outerObj_apply, thetaStar_quadDomainLoss hw, quadValLoss_apply, ofScalar_apply]

/-- At the pure first-domain weight `pairWeight 1 = ![1, 0]`, the inner minimizer is `0`. -/
@[simp]
theorem thetaStar_quadDomainLoss_pairWeight_one :
    thetaStar quadDomainLoss (pairWeight 1) = 0 := by
  rw [thetaStar_quadDomainLoss (by simp), pairWeight_zero, sub_self, ofScalar_zero]

/-- On `simplexSet 2`, `w` minimizes `outerObj quadDomainLoss quadValLoss` iff
`w = pairWeight 1`. -/
theorem isMinOn_outerObj_quad_iff {w : Fin 2 → ℝ} (hw : w ∈ simplexSet 2) :
    IsMinOn (outerObj quadDomainLoss quadValLoss) (simplexSet 2) w ↔ w = pairWeight 1 := by
  have h1 : pairWeight 1 ∈ simplexSet 2 := by simp
  rw [isMinOn_iff]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle := hmin _ h1
    rw [outerObj_quad hw, outerObj_quad h1, pairWeight_zero, sub_self] at hle
    have h0 : 1 - w 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    rw [← pairWeight_fst_eq_of_sum_eq_one (mem_simplexSet_two_iff.mp hw).2.2,
      show w 0 = 1 by linarith]
  · rintro rfl w' hw'
    rw [outerObj_quad h1, outerObj_quad hw', pairWeight_zero, sub_self]
    linarith [sq_nonneg (1 - w' 0)]

/-- The optimal outer value $F^* = \inf_{w \in \Delta^2} F(w)$ for the quadratic example is `0`. -/
@[simp]
theorem outerOptVal_quad : outerOptVal quadDomainLoss quadValLoss = 0 := by
  rw [outerOptVal_def]
  have h1 : pairWeight 1 ∈ simplexSet 2 := by simp
  have h0 : (0 : ℝ) ∈ outerObj quadDomainLoss quadValLoss '' simplexSet 2 :=
    ⟨pairWeight 1, h1, by rw [outerObj_quad h1, pairWeight_zero]; ring⟩
  have hnn : ∀ y ∈ outerObj quadDomainLoss quadValLoss '' simplexSet 2, 0 ≤ y := by
    rintro y ⟨w, hw, rfl⟩; rw [outerObj_quad hw]; positivity
  exact le_antisymm (csInf_le ⟨0, hnn⟩ h0) (le_csInf ⟨0, h0⟩ hnn)

/-! ### Exact Specialization of Unrolled Data Mixing to the Scalar Quadratic System -/

private lemma gradient_comp_eval_zero (φ : ℝ → ℝ) {θ : EuclideanSpace ℝ (Fin 1)} {d : ℝ}
    (hd : HasDerivAt φ d (θ 0)) :
    ∇ (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0)) θ = ofScalar d := by
  have hproj_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = ⇑(innerSL ℝ (ofScalar 1)) := by
    ext x; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)
      (innerSL ℝ (ofScalar 1)) θ := hproj_eq ▸ (innerSL ℝ (ofScalar 1)).hasFDerivAt
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ φ (x 0))
      (innerSL ℝ (ofScalar d)) θ := by
    refine (hd.comp_hasFDerivAt θ hproj).congr_fderiv ?_
    ext v; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

private lemma gradient_trainLoss_quadDomainLoss (w : Fin 2 → ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    ∇ (trainLoss quadDomainLoss w) θ = ofScalar ((w 0 + w 1) * θ 0 - w 1) := by
  rw [funext (trainLoss_quadDomainLoss_apply w)]
  refine gradient_comp_eval_zero (fun r : ℝ ↦ w 0 * (r ^ 2 / 2) + w 1 * ((r - 1) ^ 2 / 2)) ?_
  have hd0 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) (θ 0) (θ 0) :=
    (((hasDerivAt_id' (θ 0)).pow 2).div_const (2 : ℝ)).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun r : ℝ ↦ (r - 1) ^ 2 / 2) (θ 0 - 1) (θ 0) :=
    ((((hasDerivAt_id' (θ 0)).sub_const (1 : ℝ)).pow 2).div_const (2 : ℝ)).congr_deriv (by ring)
  exact ((hd0.const_mul (w 0)).add (hd1.const_mul (w 1))).congr_deriv (by ring)

private lemma innerTraj_quad_succ_zero (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 1)) (w : Fin 2 → ℝ)
    (t : ℕ) :
    (innerTraj quadDomainLoss η θ₀ w (t + 1)) 0 =
      (1 - η * (w 0 + w 1)) * (innerTraj quadDomainLoss η θ₀ w t) 0 + η * w 1 := by
  rw [innerTraj_succ, gradient_trainLoss_quadDomainLoss]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ofScalar_apply]; ring

private lemma differentiable_innerTraj_quad_zero (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 1)) (t : ℕ) :
    Differentiable ℝ (fun w : Fin 2 → ℝ ↦ (innerTraj quadDomainLoss η θ₀ w t) 0) := by
  induction t with
  | zero => simp [differentiable_const]
  | succ t ih =>
    rw [funext (innerTraj_quad_succ_zero η θ₀ · t)]
    have hw0 : Differentiable ℝ (fun w : Fin 2 → ℝ ↦ w 0) := differentiable_apply 0
    have hw1 : Differentiable ℝ (fun w : Fin 2 → ℝ ↦ w 1) := differentiable_apply 1
    exact (((differentiable_const 1).sub ((hw0.add hw1).const_mul η)).mul ih).add
      (hw1.const_mul η)

/-- Closed-form evolution of the inner gradient-descent trajectory on `quadDomainLoss` for any
weight vector whose coordinates sum to `1`. -/
theorem innerTraj_quadDomainLoss_zero (η : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 1)) {w : Fin 2 → ℝ}
    (hsum : w 0 + w 1 = 1) (t : ℕ) :
    (innerTraj quadDomainLoss η θ₀ w t) 0 =
      (1 - η) ^ t * θ₀ 0 + (1 - w 0) * (1 - (1 - η) ^ t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [innerTraj_quad_succ_zero, hsum, ih, show w 1 = 1 - w 0 by linarith]; ring

private lemma unrolledHypergrad_quad_sub_of_sum_eq_one (η : ℝ) (T : ℕ)
    (θ₀ : EuclideanSpace ℝ (Fin 1)) {w : Fin 2 → ℝ} (hsum : w 0 + w 1 = 1) :
    unrolledHypergrad quadDomainLoss quadValLoss η T θ₀ w 0 -
        unrolledHypergrad quadDomainLoss quadValLoss η T θ₀ w 1 =
      -((innerTraj quadDomainLoss η θ₀ w T) 0) * (1 - (1 - η) ^ T) := by
  let FT : (Fin 2 → ℝ) → ℝ := fun w' ↦ quadValLoss (innerTraj quadDomainLoss η θ₀ w' T)
  have hFT_diff : DifferentiableAt ℝ FT w := by
    have hFT_eq : FT = fun w' ↦ (1 / 2 : ℝ) * ((innerTraj quadDomainLoss η θ₀ w' T) 0) ^ 2 := by
      ext w'; simp only [FT, quadValLoss_apply]; ring
    rw [hFT_eq]
    exact ((differentiable_innerTraj_quad_zero η θ₀ T w).pow 2).const_mul (1 / 2 : ℝ)
  let dir : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ) - Pi.single (1 : Fin 2) (1 : ℝ)
  have hpair_eq : pairWeight = fun p : ℝ ↦ p • dir + Pi.single (1 : Fin 2) (1 : ℝ) := by
    ext p i; fin_cases i <;> simp [dir]; ring
  have hpair : HasDerivAt pairWeight dir (w 0) := by
    rw [hpair_eq]
    simpa [one_smul] using
      (((hasDerivAt_id' (w 0)).smul_const dir).add_const (Pi.single (1 : Fin 2) (1 : ℝ)))
  have hcomp1 : HasDerivAt (FT ∘ pairWeight) (fderiv ℝ FT w dir) (w 0) := by
    have hf : HasFDerivAt FT (fderiv ℝ FT w) (pairWeight (w 0)) := by
      rw [pairWeight_fst_eq_of_sum_eq_one hsum]; exact hFT_diff.hasFDerivAt
    exact hf.comp_hasDerivAt (w 0) hpair
  have hFT_pair : FT ∘ pairWeight =
      fun p : ℝ ↦ ((1 - η) ^ T * θ₀ 0 + (1 - p) * (1 - (1 - η) ^ T)) ^ 2 / 2 := by
    ext p
    simp only [Function.comp_apply, FT, quadValLoss_apply,
      innerTraj_quadDomainLoss_zero η θ₀ (by simp : pairWeight p 0 + pairWeight p 1 = 1) T,
      pairWeight_zero]
  have hcomp2 : HasDerivAt (FT ∘ pairWeight)
      (-((innerTraj quadDomainLoss η θ₀ w T) 0) * (1 - (1 - η) ^ T)) (w 0) := by
    rw [hFT_pair, innerTraj_quadDomainLoss_zero η θ₀ hsum T]
    have hsub : HasDerivAt (fun p : ℝ ↦ 1 - p) (-1) (w 0) :=
      ((hasDerivAt_const (w 0) (1 : ℝ)).sub (hasDerivAt_id' (w 0))).congr_deriv (by ring)
    have hlin : HasDerivAt (fun p : ℝ ↦ (1 - η) ^ T * θ₀ 0 + (1 - p) * (1 - (1 - η) ^ T))
        (-(1 - (1 - η) ^ T)) (w 0) :=
      ((hasDerivAt_const (w 0) ((1 - η) ^ T * θ₀ 0)).add
        (hsub.mul_const (1 - (1 - η) ^ T))).congr_deriv (by ring)
    exact ((hlin.pow 2).div_const (2 : ℝ)).congr_deriv (by ring)
  rw [unrolledHypergrad_apply, unrolledHypergrad_apply, ← (fderiv ℝ FT w).map_sub]
  exact hcomp1.unique hcomp2

private lemma mirrorStep_two_zero (α : ℝ) (w g : Fin 2 → ℝ) :
    mirrorStep α w g 0 = w 0 / (w 0 + w 1 * Real.exp (α * (g 0 - g 1))) := by
  rw [mirrorStep_apply, Fin.sum_univ_two]
  have hexp : Real.exp (-α * g 1) = Real.exp (α * (g 0 - g 1)) * Real.exp (-α * g 0) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp, show w 0 * Real.exp (-α * g 0) +
      w 1 * (Real.exp (α * (g 0 - g 1)) * Real.exp (-α * g 0)) =
      (w 0 + w 1 * Real.exp (α * (g 0 - g 1))) * Real.exp (-α * g 0) by ring]
  exact mul_div_mul_right (w 0) (w 0 + w 1 * Real.exp (α * (g 0 - g 1))) (Real.exp_ne_zero _)

/-- Starting from any interior first-domain weight $w_0 \in (0, 1)$, all weight iterates of
Algorithm 1 on the quadratic example remain in the open interior of `simplexSet 2` and satisfy
$w_k^{(1)} = 1 - w_k^{(0)}$. -/
theorem alg1Weights_quad_mem_simplexSet_and_pos (η α : ℝ) (T : ℕ) (θ₀ : ℝ) {w₀ : ℝ}
    (hw₀ : w₀ ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k ∈ simplexSet 2 ∧
      0 < alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0 ∧
      0 < alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 1 ∧
      alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 1 =
        1 - alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0 := by
  induction k with
  | zero =>
    obtain ⟨h0, h1⟩ := mem_Ioo.mp hw₀
    exact ⟨by simp [h0.le, h1.le], by simpa using h0, by simp; linarith, by simp⟩
  | succ k ih =>
    obtain ⟨hmem, hpos0, hpos1, _⟩ := ih
    rw [alg1Weights_succ]
    set wk := alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k
    set gk := unrolledHypergrad quadDomainLoss quadValLoss η T
      (alg1Theta quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0) wk
    have hmem' : mirrorStep α wk gk ∈ simplexSet 2 := mirrorStep_mem_simplexSet α hmem gk
    obtain ⟨_, _, hsum'⟩ := mem_simplexSet_two_iff.mp hmem'
    have hden : 0 < ∑ s : Fin 2, wk s * Real.exp (-α * gk s) := by
      rw [Fin.sum_univ_two]
      exact add_pos (mul_pos hpos0 (Real.exp_pos _)) (mul_pos hpos1 (Real.exp_pos _))
    refine ⟨hmem', ?_, ?_, by linarith⟩ <;> rw [mirrorStep_apply]
    · exact div_pos (mul_pos hpos0 (Real.exp_pos _)) hden
    · exact div_pos (mul_pos hpos1 (Real.exp_pos _)) hden

/-- Exact parameter round recursion on the quadratic example:
$\theta_{k+1, 0} = (1 - \eta)^T \theta_{k, 0} + (1 - w_k^{(0)})(1 - (1 - \eta)^T)$. -/
theorem alg1Theta_quad_succ_zero (η α : ℝ) (T : ℕ) (θ₀ : ℝ) {w₀ : ℝ}
    (hw₀ : w₀ ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    (alg1Theta quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) (k + 1) 0) 0 =
      (1 - η) ^ T *
        (alg1Theta quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0) 0 +
      (1 - alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0) *
        (1 - (1 - η) ^ T) := by
  obtain ⟨_, _, hsum⟩ :=
    mem_simplexSet_two_iff.mp (alg1Weights_quad_mem_simplexSet_and_pos η α T θ₀ hw₀ k).1
  rw [alg1Theta_succ_zero, alg1Theta_eq_innerTraj _ _ _ _ _ _ _ k T,
    innerTraj_quadDomainLoss_zero η _ hsum T]

/-- Exact unrolled hypergradient coordinate difference on round $k$ of the quadratic example:
$\bar{g}_{k, T}^{(0)} - \bar{g}_{k, T}^{(1)} = -\theta_{k+1, 0}(1 - (1 - \eta)^T)$. -/
theorem unrolledHypergrad_quad_sub (η α : ℝ) (T : ℕ) (θ₀ : ℝ) {w₀ : ℝ}
    (hw₀ : w₀ ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    unrolledHypergrad quadDomainLoss quadValLoss η T
        (alg1Theta quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0)
        (alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k) 0 -
      unrolledHypergrad quadDomainLoss quadValLoss η T
        (alg1Theta quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0)
        (alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k) 1 =
      -((alg1Theta quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) (k + 1) 0) 0) *
        (1 - (1 - η) ^ T) := by
  obtain ⟨_, _, hsum⟩ :=
    mem_simplexSet_two_iff.mp (alg1Weights_quad_mem_simplexSet_and_pos η α T θ₀ hw₀ k).1
  rw [unrolledHypergrad_quad_sub_of_sum_eq_one η T _ hsum, alg1Theta_succ_zero,
    alg1Theta_eq_innerTraj _ _ _ _ _ _ _ k T]

/-- Exact multiplicative-weights update for the first-domain weight on the quadratic example:
$w_{k+1}^{(0)} = w_k^{(0)} / (w_k^{(0)} + (1 - w_k^{(0)}) \exp(-\alpha \theta_{k+1, 0}
(1 - (1 - \eta)^T)))$. -/
theorem alg1Weights_quad_succ_zero (η α : ℝ) (T : ℕ) (θ₀ : ℝ) {w₀ : ℝ}
    (hw₀ : w₀ ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) (k + 1) 0 =
      alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0 /
        (alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0 +
          (1 - alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0) *
            Real.exp (-α *
              ((alg1Theta quadDomainLoss quadValLoss η α T (ofScalar θ₀)
                (pairWeight w₀) (k + 1) 0) 0) * (1 - (1 - η) ^ T))) := by
  rw [alg1Weights_succ, mirrorStep_two_zero,
    (alg1Weights_quad_mem_simplexSet_and_pos η α T θ₀ hw₀ k).2.2.2,
    unrolledHypergrad_quad_sub η α T θ₀ hw₀ k]
  congr 2; congr 2; ring_nf

/-! ### Formal Horizon Dichotomy and Failure of `T = 1` -/

/-- Critical initialization distance $\overline{R} =
\frac{\eta N}{(1 - \eta)(1 - (1 - \eta)^N)}$ above which greedy single-step unrolling (`T = 1`)
moves the mixture weight away from the optimal domain. -/
noncomputable def quadThresholdR (η : ℝ) (N : ℕ) : ℝ :=
  η * (N : ℝ) / ((1 - η) * (1 - (1 - η) ^ N))

lemma quadThresholdR_def (η : ℝ) (N : ℕ) :
    quadThresholdR η N = η * (N : ℝ) / ((1 - η) * (1 - (1 - η) ^ N)) := by rfl

/-- Logarithmic inner horizon $\overline{T} =
\lceil \frac{(c + 1) \log(2 R + 1)}{\log(1 / (1 - \eta))} \rceil$ ensuring contraction past the
origin in the first outer round. -/
noncomputable def quadHorizonT (η c R : ℝ) : ℕ :=
  Nat.ceil ((c + 1) * Real.log (2 * R + 1) / Real.log (1 / (1 - η)))

lemma quadHorizonT_def (η c R : ℝ) :
    quadHorizonT η c R =
      Nat.ceil ((c + 1) * Real.log (2 * R + 1) / Real.log (1 / (1 - η))) := by rfl

/-- Log-odds amplification factor $\beta = (1 - (2 R + 1)^{-c})(1 - (2 R + 1)^{-K(c + 1)})$ after
$K$ outer rounds under horizon `quadHorizonT η c R`. -/
noncomputable def quadBeta (c R : ℝ) (K : ℕ) : ℝ :=
  (1 - 1 / (2 * R + 1) ^ c) * (1 - 1 / (2 * R + 1) ^ ((K : ℝ) * (c + 1)))

lemma quadBeta_def (c R : ℝ) (K : ℕ) :
    quadBeta c R K =
      (1 - 1 / (2 * R + 1) ^ c) * (1 - 1 / (2 * R + 1) ^ ((K : ℝ) * (c + 1))) := by rfl

/-- For $\eta \in (0, 1)$ and $N > 0$, `quadThresholdR η N` is strictly positive. -/
theorem quadThresholdR_pos {η : ℝ} {N : ℕ} (hη₀ : 0 < η) (hη₁ : η < 1) (hN : 0 < N) :
    0 < quadThresholdR η N := by
  rw [quadThresholdR_def]
  have h1m : 0 < 1 - η := by linarith
  exact div_pos (mul_pos hη₀ (Nat.cast_pos.mpr hN))
    (mul_pos h1m (sub_pos.mpr (pow_lt_one₀ h1m.le (by linarith) hN.ne')))

private noncomputable def logOdds (p : ℝ) : ℝ := Real.log (p / (1 - p))

private lemma sigmoid_logOdds {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Real.exp (logOdds p) / (1 + Real.exp (logOdds p)) = p := by
  have h1p : 0 < 1 - p := by linarith
  rw [logOdds, Real.exp_log (div_pos hp₀ h1p)]; field_simp [h1p.ne']; ring

private lemma sigmoid_le_sigmoid {x y : ℝ} (hxy : x ≤ y) :
    Real.exp x / (1 + Real.exp x) ≤ Real.exp y / (1 + Real.exp y) := by
  rw [div_le_div_iff₀ (by linarith [Real.exp_pos x]) (by linarith [Real.exp_pos y])]
  nlinarith [Real.exp_le_exp.mpr hxy, Real.exp_pos x, Real.exp_pos y]

private lemma sigmoid_lt_half_of_neg {x : ℝ} (hx : x < 0) :
    Real.exp x / (1 + Real.exp x) < 1 / 2 := by
  rw [div_lt_div_iff₀ (by linarith [Real.exp_pos x]) zero_lt_two]
  linarith [Real.exp_lt_one_iff.mpr hx]

private lemma logOdds_alg1Weights_quad_succ (η α : ℝ) (T : ℕ) (θ₀ : ℝ) {w₀ : ℝ}
    (hw₀ : w₀ ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    logOdds (alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀)
        (k + 1) 0) =
      logOdds (alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0) +
        α * ((alg1Theta quadDomainLoss quadValLoss η α T (ofScalar θ₀)
          (pairWeight w₀) (k + 1) 0) 0) * (1 - (1 - η) ^ T) := by
  set wk := alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀) (pairWeight w₀) k 0
  set θk1 := (alg1Theta quadDomainLoss quadValLoss η α T (ofScalar θ₀)
    (pairWeight w₀) (k + 1) 0) 0
  set E := Real.exp (-α * θk1 * (1 - (1 - η) ^ T))
  obtain ⟨_, hwk0, hwk1_raw, hwk1_eq⟩ := alg1Weights_quad_mem_simplexSet_and_pos η α T θ₀ hw₀ k
  have h1wk : 0 < 1 - wk := by linarith
  have hE : 0 < E := Real.exp_pos _
  have hden : 0 < wk + (1 - wk) * E := add_pos hwk0 (mul_pos h1wk hE)
  have hratio : (wk / (wk + (1 - wk) * E)) / (1 - wk / (wk + (1 - wk) * E)) =
      (wk / (1 - wk)) * Real.exp (α * θk1 * (1 - (1 - η) ^ T)) := by
    have hE_inv : E⁻¹ = Real.exp (α * θk1 * (1 - (1 - η) ^ T)) := by
      simp only [E, ← Real.exp_neg]; ring_nf
    rw [← hE_inv]; field_simp [hden.ne', h1wk.ne', hE.ne']; ring
  simp only [logOdds]
  rw [alg1Weights_quad_succ_zero η α T θ₀ hw₀ k, hratio,
    Real.log_mul (div_pos hwk0 h1wk).ne' (Real.exp_pos _).ne', Real.log_exp]

private lemma logOdds_alg1Weights_quad_eq_sum (η α : ℝ) (T : ℕ) (θ₀ : ℝ) (K : ℕ) :
    logOdds (alg1Weights quadDomainLoss quadValLoss η α T (ofScalar θ₀)
        (pairWeight (1 / 2)) K 0) =
      α * (1 - (1 - η) ^ T) * ∑ l ∈ Finset.range K,
        (alg1Theta quadDomainLoss quadValLoss η α T (ofScalar θ₀)
          (pairWeight (1 / 2)) (l + 1) 0) 0 := by
  have hw0 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  induction K with
  | zero => simp [logOdds]; norm_num
  | succ k ih =>
    rw [logOdds_alg1Weights_quad_succ η α T θ₀ hw0 k, ih, Finset.sum_range_succ]; ring

private lemma one_sub_eta_pow_quadHorizonT_le {η R : ℝ} (c : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hR : 0 < R) :
    (1 - η) ^ quadHorizonT η c R ≤ 1 / (2 * R + 1) ^ (c + 1) := by
  have h1m : 0 < 1 - η := by linarith
  have h2R1_pos : 0 < 2 * R + 1 := by linarith
  have hlog_den : 0 < Real.log (1 / (1 - η)) :=
    Real.log_pos ((one_lt_div h1m).mpr (by linarith))
  have hmul : (c + 1) * Real.log (2 * R + 1) ≤
      (quadHorizonT η c R : ℝ) * (-Real.log (1 - η)) := by
    rw [← Real.log_inv, ← one_div]
    exact (div_le_iff₀ hlog_den).mp (Nat.le_ceil _)
  have hlhs : (1 - η) ^ quadHorizonT η c R =
      Real.exp ((quadHorizonT η c R : ℝ) * Real.log (1 - η)) := by
    rw [Real.exp_nat_mul, Real.exp_log h1m]
  have hrhs : 1 / (2 * R + 1) ^ (c + 1) = Real.exp (-((c + 1) * Real.log (2 * R + 1))) := by
    rw [one_div, Real.rpow_def_of_pos h2R1_pos, ← Real.exp_neg]; ring_nf
  rw [hlhs, hrhs]; exact Real.exp_le_exp.mpr (by linarith)

/-- Under logarithmic inner horizon `T = quadHorizonT η c R`, starting from $w_0 = 1/2$ and
$\theta_0 = -R$, the first-domain mixture weight after $K$ outer rounds satisfies
$w_K^{(0)} \ge \frac{\exp(\beta \alpha / 2)}{1 + \exp(\beta \alpha / 2)}$. -/
theorem alg1Weights_quadHorizonT_ge {η α c R : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hα : 0 ≤ α)
    (hc : 0 < c) (hR : 0 < R) (K : ℕ) :
    Real.exp (quadBeta c R K * (α / 2)) / (1 + Real.exp (quadBeta c R K * (α / 2))) ≤
      alg1Weights quadDomainLoss quadValLoss η α (quadHorizonT η c R)
        (ofScalar (-R)) (pairWeight (1 / 2)) K 0 := by
  set T := quadHorizonT η c R
  let θSeq : ℕ → ℝ := fun k ↦
    (alg1Theta quadDomainLoss quadValLoss η α T (ofScalar (-R)) (pairWeight (1 / 2)) k 0) 0
  let wSeq : ℕ → Fin 2 → ℝ := fun k ↦
    alg1Weights quadDomainLoss quadValLoss η α T (ofScalar (-R)) (pairWeight (1 / 2)) k
  have hw0 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1m_nn : 0 ≤ 1 - η := by linarith
  have hpowT_le1 : (1 - η) ^ T ≤ 1 := pow_le_one₀ h1m_nn (by linarith)
  have hpowT_bd : (1 - η) ^ T ≤ 1 / (2 * R + 1) ^ (c + 1) :=
    one_sub_eta_pow_quadHorizonT_le c hη₀ hη₁ hR
  have h2R1_gt : 1 < 2 * R + 1 := by linarith
  have h2R1_pos : 0 < 2 * R + 1 := by linarith
  have hθ1 : (1 - 1 / (2 * R + 1) ^ c) / 2 ≤ θSeq 1 := by
    have hstep0 : θSeq 1 = (1 - η) ^ T * (-R) + (1 - 1 / 2) * (1 - (1 - η) ^ T) := by
      simpa [θSeq] using alg1Theta_quad_succ_zero η α T (-R) hw0 0
    have hmul : (2 * R + 1) * (1 - η) ^ T ≤ 1 / (2 * R + 1) ^ c := by
      calc
        (2 * R + 1) * (1 - η) ^ T ≤ (2 * R + 1) * (1 / (2 * R + 1) ^ (c + 1)) :=
          mul_le_mul_of_nonneg_left hpowT_bd h2R1_pos.le
        _ = 1 / (2 * R + 1) ^ c := by
          rw [Real.rpow_add_one h2R1_pos.ne' c]; field_simp [h2R1_pos.ne']
    linarith
  have hθ1_nn : 0 ≤ (1 - 1 / (2 * R + 1) ^ c) / 2 := by
    linarith [div_le_one_of_le₀ (Real.one_le_rpow h2R1_gt.le hc.le) (by positivity)]
  have hθ_rec : ∀ l : ℕ, ((1 - η) ^ T) ^ l * θSeq 1 ≤ θSeq (l + 1) := by
    intro l; induction l with
    | zero => simp
    | succ l ih =>
      have hstep : θSeq (l + 2) =
          (1 - η) ^ T * θSeq (l + 1) + (1 - wSeq (l + 1) 0) * (1 - (1 - η) ^ T) :=
        alg1Theta_quad_succ_zero η α T (-R) hw0 (l + 1)
      obtain ⟨_, hwl1, hwl_sum⟩ := mem_simplexSet_two_iff.mp
        (alg1Weights_quad_mem_simplexSet_and_pos η α T (-R) hw0 (l + 1)).1
      have hextra : 0 ≤ (1 - wSeq (l + 1) 0) * (1 - (1 - η) ^ T) :=
        mul_nonneg (by linarith) (by linarith)
      have hprod := mul_le_mul_of_nonneg_left ih (pow_nonneg h1m_nn T)
      rw [hstep, pow_succ']; linarith
  have hsum_ge : (∑ l ∈ Finset.range K, ((1 - η) ^ T) ^ l) * θSeq 1 ≤
      ∑ l ∈ Finset.range K, θSeq (l + 1) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun l _ ↦ hθ_rec l
  have hpowKT : ((1 - η) ^ T) ^ K ≤ 1 / (2 * R + 1) ^ ((K : ℝ) * (c + 1)) := by
    calc
      ((1 - η) ^ T) ^ K ≤ (1 / (2 * R + 1) ^ (c + 1)) ^ K :=
        pow_le_pow_left₀ (pow_nonneg h1m_nn T) hpowT_bd K
      _ = 1 / (2 * R + 1) ^ ((K : ℝ) * (c + 1)) := by
        rw [one_div_pow, ← Real.rpow_natCast ((2 * R + 1) ^ (c + 1)) K,
          ← Real.rpow_mul h2R1_pos.le, mul_comm (c + 1)]
  have hpowKT_le1 : ((1 - η) ^ T) ^ K ≤ 1 := pow_le_one₀ (pow_nonneg h1m_nn T) hpowT_le1
  have hφK : quadBeta c R K * (α / 2) ≤ logOdds (wSeq K 0) := by
    have hsum_eq : logOdds (wSeq K 0) =
        α * (1 - (1 - η) ^ T) * ∑ l ∈ Finset.range K, θSeq (l + 1) :=
      logOdds_alg1Weights_quad_eq_sum η α T (-R) K
    rw [hsum_eq]
    have h1 := mul_le_mul_of_nonneg_left hsum_ge (mul_nonneg hα (sub_nonneg.mpr hpowT_le1))
    have hgeom : (1 - (1 - η) ^ T) * (∑ l ∈ Finset.range K, ((1 - η) ^ T) ^ l) =
        1 - ((1 - η) ^ T) ^ K := by rw [mul_comm, geom_sum_mul_neg]
    have h2 : α * (1 - ((1 - η) ^ T) ^ K) * θSeq 1 =
        α * (1 - (1 - η) ^ T) * ((∑ l ∈ Finset.range K, ((1 - η) ^ T) ^ l) * θSeq 1) := by
      rw [← hgeom]; ring
    have hKT_le : 1 - 1 / (2 * R + 1) ^ ((K : ℝ) * (c + 1)) ≤ 1 - ((1 - η) ^ T) ^ K := by linarith
    have hprod := mul_le_mul hKT_le hθ1 hθ1_nn (sub_nonneg.mpr hpowKT_le1)
    have h3 := mul_le_mul_of_nonneg_left hprod hα
    rw [quadBeta_def]; linarith
  obtain ⟨_, hwk0, hwk1, _⟩ := alg1Weights_quad_mem_simplexSet_and_pos η α T (-R) hw0 K
  exact le_trans (sigmoid_le_sigmoid hφK) (sigmoid_logOdds hwk0 (by linarith)).le

private lemma logOdds_alg1Weights_quad_one_le {η α : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1)
    (hα : 0 ≤ α) (R : ℝ) (N : ℕ) :
    logOdds (alg1Weights quadDomainLoss quadValLoss η α 1 (ofScalar (-R))
        (pairWeight (1 / 2)) N 0) ≤
      α * (η * (N : ℝ) - (R + 1) * (1 - η) * (1 - (1 - η) ^ N)) := by
  let θSeq : ℕ → ℝ := fun k ↦
    (alg1Theta quadDomainLoss quadValLoss η α 1 (ofScalar (-R)) (pairWeight (1 / 2)) k 0) 0
  let wSeq : ℕ → Fin 2 → ℝ := fun k ↦
    alg1Weights quadDomainLoss quadValLoss η α 1 (ofScalar (-R)) (pairWeight (1 / 2)) k
  have hw0 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1m : 0 ≤ 1 - η := by linarith
  have hθ_le : ∀ k : ℕ, θSeq k ≤ 1 - (R + 1) * (1 - η) ^ k := by
    intro k; induction k with
    | zero => simp [θSeq]
    | succ k ih =>
      have hstep := alg1Theta_quad_succ_zero η α 1 (-R) hw0 k
      obtain ⟨hwk0, _, _⟩ := mem_simplexSet_two_iff.mp
        (alg1Weights_quad_mem_simplexSet_and_pos η α 1 (-R) hw0 k).1
      have hmul1 := mul_le_mul_of_nonneg_left ih h1m
      have hmul2 : (1 - wSeq k 0) * η ≤ η := by nlinarith
      linarith [show θSeq (k + 1) = (1 - η) * θSeq k + (1 - wSeq k 0) * η by
        dsimp only [θSeq, wSeq]; rw [hstep]; ring,
        show (1 - η) * (1 - (R + 1) * (1 - η) ^ k) + η = 1 - (R + 1) * (1 - η) ^ (k + 1) by ring]
  have hsum_eq : logOdds (wSeq N 0) = α * (1 - (1 - η) ^ 1) * ∑ l ∈ Finset.range N, θSeq (l + 1) :=
    logOdds_alg1Weights_quad_eq_sum η α 1 (-R) N
  have hsum_le : ∑ l ∈ Finset.range N, θSeq (l + 1) ≤
      ∑ l ∈ Finset.range N, (1 - (R + 1) * (1 - η) ^ (l + 1)) :=
    Finset.sum_le_sum fun l _ ↦ hθ_le (l + 1)
  have hgeom : η * ∑ l ∈ Finset.range N, (1 - (R + 1) * (1 - η) ^ (l + 1)) =
      η * (N : ℝ) - (R + 1) * (1 - η) * (1 - (1 - η) ^ N) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hfactor : ∑ x ∈ Finset.range N, (R + 1) * (1 - η) ^ (x + 1) =
        (R + 1) * (1 - η) * ∑ x ∈ Finset.range N, (1 - η) ^ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have hg : (∑ x ∈ Finset.range N, (1 - η) ^ x) * η = 1 - (1 - η) ^ N := by
      simpa [show 1 - (1 - η) = η by ring] using geom_sum_mul_neg (1 - η) N
    rw [hfactor, show η * ((N : ℝ) - (R + 1) * (1 - η) * ∑ x ∈ Finset.range N, (1 - η) ^ x) =
      η * (N : ℝ) - (R + 1) * (1 - η) * ((∑ x ∈ Finset.range N, (1 - η) ^ x) * η) by ring, hg]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hα hη₀.le)
  change logOdds (wSeq N 0) ≤ _
  rw [hsum_eq, show 1 - (1 - η) ^ 1 = η by ring, ← hgeom]
  linarith [show α * η * ∑ l ∈ Finset.range N, (1 - (R + 1) * (1 - η) ^ (l + 1)) =
    α * (η * ∑ l ∈ Finset.range N, (1 - (R + 1) * (1 - η) ^ (l + 1))) by ring]

/-- Under greedy single-step unrolling (`T = 1`), whenever $R > \overline{R}$, the first-domain
weight after $N$ outer rounds drops strictly below its initial value $1/2$. -/
theorem alg1Weights_quad_one_lt_half {N : ℕ} {η α R : ℝ} (hN : 0 < N) (hη₀ : 0 < η)
    (hη₁ : η < 1) (hα : 0 < α) (hR : quadThresholdR η N < R) :
    alg1Weights quadDomainLoss quadValLoss η α 1 (ofScalar (-R)) (pairWeight (1 / 2)) N 0 <
      1 / 2 := by
  have hw0 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1m : 0 < 1 - η := by linarith
  have hD : 0 < (1 - η) * (1 - (1 - η) ^ N) :=
    mul_pos h1m (sub_pos.mpr (pow_lt_one₀ h1m.le (by linarith) hN.ne'))
  rw [quadThresholdR_def, div_lt_iff₀ hD] at hR
  have hneg := mul_neg_of_pos_of_neg hα
    (by nlinarith : η * (N : ℝ) - (R + 1) * (1 - η) * (1 - (1 - η) ^ N) < 0)
  have hφ_neg := lt_of_le_of_lt (logOdds_alg1Weights_quad_one_le hη₀ hη₁ hα.le R N) hneg
  obtain ⟨_, hwk0, hwk1, _⟩ := alg1Weights_quad_mem_simplexSet_and_pos η α 1 (-R) hw0 N
  rw [← sigmoid_logOdds hwk0 (by linarith)]; exact sigmoid_lt_half_of_neg hφ_neg

/-- Under greedy single-step unrolling (`T = 1`) with fixed budget $N > 0$, as $R \to \infty$,
the first-domain weight $w_N^{(0)}$ converges to `0` (opposite to the optimum `1`). -/
theorem tendsto_alg1Weights_quad_one_atTop {N : ℕ} {η α : ℝ} (hN : 0 < N) (hη₀ : 0 < η)
    (hη₁ : η < 1) (hα : 0 < α) :
    Tendsto (fun R : ℝ ↦
        alg1Weights quadDomainLoss quadValLoss η α 1 (ofScalar (-R)) (pairWeight (1 / 2)) N 0)
      atTop (nhds 0) := by
  have hw0 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h1m : 0 < 1 - η := by linarith
  set slope := α * ((1 - η) * (1 - (1 - η) ^ N))
  have hslope : 0 < slope :=
    mul_pos hα (mul_pos h1m (sub_pos.mpr (pow_lt_one₀ h1m.le (by linarith) hN.ne')))
  have h_upper : Tendsto
      (fun R : ℝ ↦ Real.exp (α * η * (N : ℝ) - slope) * Real.exp (-(slope * R)))
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hslope tendsto_id)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
    (fun R ↦ (alg1Weights_quad_mem_simplexSet_and_pos η α 1 (-R) hw0 N).2.1.le) fun R ↦ ?_
  dsimp only
  obtain ⟨_, hwk0, hwk1, _⟩ := alg1Weights_quad_mem_simplexSet_and_pos η α 1 (-R) hw0 N
  set wR := alg1Weights quadDomainLoss quadValLoss η α 1 (ofScalar (-R)) (pairWeight (1 / 2)) N 0
  have hφ := logOdds_alg1Weights_quad_one_le hη₀ hη₁ hα.le R N
  have hφ' : logOdds wR ≤ (α * η * (N : ℝ) - slope) + -(slope * R) := by
    linarith [show α * (η * (N : ℝ) - (R + 1) * (1 - η) * (1 - (1 - η) ^ N)) =
      (α * η * (N : ℝ) - slope) + -(slope * R) by ring]
  rw [← sigmoid_logOdds hwk0 (by linarith : wR < 1), ← Real.exp_add]
  exact le_trans (div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (logOdds wR)]))
    (Real.exp_le_exp.mpr hφ')

/-- Combined formal statement of the quadratic horizon dichotomy for $R > \overline{R}$:
under $T = \overline{T}$, $w_K^{(0)} \ge \frac{\exp(\beta \alpha / 2)}{1 + \exp(\beta \alpha / 2)}$,
whereas under $T = 1$, $w_N^{(0)} < 1/2$. -/
theorem quad_horizon_dichotomy {N : ℕ} {η α c R : ℝ} (hN : 0 < N) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hα : 0 < α) (hc : 0 < c) (hR : quadThresholdR η N < R) (K : ℕ) :
    Real.exp (quadBeta c R K * (α / 2)) / (1 + Real.exp (quadBeta c R K * (α / 2))) ≤
      alg1Weights quadDomainLoss quadValLoss η α (quadHorizonT η c R)
        (ofScalar (-R)) (pairWeight (1 / 2)) K 0 ∧
    alg1Weights quadDomainLoss quadValLoss η α 1 (ofScalar (-R)) (pairWeight (1 / 2)) N 0 <
      1 / 2 :=
  ⟨alg1Weights_quadHorizonT_ge hη₀ hη₁ hα.le hc
      (lt_trans (quadThresholdR_pos hη₀ hη₁ hN) hR) K,
    alg1Weights_quad_one_lt_half hN hη₀ hη₁ hα hR⟩

/-- The logarithmic horizon `quadHorizonT η c R` scales as $\Theta(\log R)$ as $R \to \infty$. -/
theorem isTheta_quadHorizonT_log {η c : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) (hc : 0 < c) :
    (fun R : ℝ ↦ (quadHorizonT η c R : ℝ)) =Θ[atTop] Real.log := by
  have hlog_den : 0 < Real.log (1 / (1 - η)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  set A := (c + 1) / Real.log (1 / (1 - η))
  have hA : 0 < A := div_pos (by linarith) hlog_den
  constructor
  · refine IsBigO.of_bound (2 * A + 1) ?_
    filter_upwards [eventually_ge_atTop (max 3 (Real.exp 1))] with R hR
    have hR3 : 3 ≤ R := le_trans (le_max_left _ _) hR
    have hlogR_ge1 : 1 ≤ Real.log R := by
      simpa using Real.log_le_log (Real.exp_pos 1) (le_trans (le_max_right _ _) hR)
    have hlog_2R1_le : Real.log (2 * R + 1) ≤ 2 * Real.log R := by
      simpa [Real.log_pow] using Real.log_le_log (by linarith) (by nlinarith : 2 * R + 1 ≤ R ^ 2)
    have harg_nn : 0 ≤ A * Real.log (2 * R + 1) :=
      mul_nonneg hA.le (Real.log_nonneg (by linarith))
    have hceil_le : (quadHorizonT η c R : ℝ) ≤ A * Real.log (2 * R + 1) + 1 := by
      rw [quadHorizonT_def, show (c + 1) * Real.log (2 * R + 1) / Real.log (1 / (1 - η)) =
        A * Real.log (2 * R + 1) by simp only [A]; ring]
      exact (Nat.ceil_lt_add_one harg_nn).le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]; nlinarith
  · refine IsBigO.of_bound A⁻¹ ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    have hceil_ge : A * Real.log R ≤ (quadHorizonT η c R : ℝ) := by
      calc
        A * Real.log R ≤ A * Real.log (2 * R + 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) hA.le
        _ = (c + 1) * Real.log (2 * R + 1) / Real.log (1 / (1 - η)) := by simp only [A]; ring
        _ ≤ (quadHorizonT η c R : ℝ) := Nat.le_ceil _
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (le_inv_mul_iff₀ hA).mpr (by linarith)

/-- Paired failure-versus-recovery theorem for the motivating quadratic example:
(1) for $T = 1$ and any fixed budget $N > 0$, $w_N^{(0)} \to 0$ as $R \to \infty$ even though
`pairWeight 1` (`w^* = 1`) is the unique outer minimizer;
(2) for $T = \text{quadHorizonT } \eta\ c\ R = \Theta(\log R)$, for every $\varepsilon > 0$ there
exists $\alpha > 0$ such that for all $K \ge 1$ and all sufficiently large $R$,
$1 - \varepsilon \le w_K^{(0)}$. -/
theorem quad_greedy_failure_and_horizon_recovery {N : ℕ} {η c : ℝ} (hN : 0 < N) (hη₀ : 0 < η)
    (hη₁ : η < 1) (hc : 0 < c) :
    (∀ w ∈ simplexSet 2,
        IsMinOn (outerObj quadDomainLoss quadValLoss) (simplexSet 2) w ↔ w = pairWeight 1) ∧
    (∀ α > 0, Tendsto (fun R : ℝ ↦
        alg1Weights quadDomainLoss quadValLoss η α 1 (ofScalar (-R)) (pairWeight (1 / 2)) N 0)
      atTop (nhds 0)) ∧
    ((fun R : ℝ ↦ (quadHorizonT η c R : ℝ)) =Θ[atTop] Real.log) ∧
    (∀ ε > 0, ∃ α > 0, ∀ K : ℕ, 1 ≤ K → ∀ᶠ R : ℝ in atTop,
      1 - ε ≤ alg1Weights quadDomainLoss quadValLoss η α (quadHorizonT η c R)
        (ofScalar (-R)) (pairWeight (1 / 2)) K 0) := by
  refine ⟨fun w hw ↦ isMinOn_outerObj_quad_iff hw,
    fun α hα ↦ tendsto_alg1Weights_quad_one_atTop hN hη₀ hη₁ hα,
    isTheta_quadHorizonT_log hη₀ hη₁ hc, fun ε hε ↦ ⟨8 / ε, div_pos (by norm_num) hε, ?_⟩⟩
  intro K hK
  have hR0_pos : 0 < (2 : ℝ) ^ (1 / c) := Real.rpow_pos_of_pos zero_lt_two _
  filter_upwards [eventually_ge_atTop ((2 : ℝ) ^ (1 / c))] with R hR
  have hR_pos : 0 < R := lt_of_lt_of_le hR0_pos hR
  have hpowc_ge2 : (2 : ℝ) ≤ (2 * R + 1) ^ c := by
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (1 / c)) ^ c := by
        rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hc.ne', Real.rpow_one]
      _ ≤ (2 * R + 1) ^ c := Real.rpow_le_rpow hR0_pos.le (by linarith) hc.le
  have hfac1 : 1 / 2 ≤ 1 - 1 / (2 * R + 1) ^ c := by
    linarith [one_div_le_one_div_of_le zero_lt_two hpowc_ge2]
  have hpowK_ge2 : (2 : ℝ) ≤ (2 * R + 1) ^ ((K : ℝ) * (c + 1)) := by
    have hK_real : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
    exact le_trans hpowc_ge2 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
  have hfac2 : 1 / 2 ≤ 1 - 1 / (2 * R + 1) ^ ((K : ℝ) * (c + 1)) := by
    linarith [one_div_le_one_div_of_le zero_lt_two hpowK_ge2]
  have hbeta : 1 / 4 ≤ quadBeta c R K := by rw [quadBeta_def]; nlinarith
  set x := quadBeta c R K * ((8 / ε) / 2)
  have hx_ge : 1 / ε ≤ x := by
    have hmul := mul_le_mul_of_nonneg_right hbeta (by positivity : 0 ≤ 4 / ε)
    linarith [hmul, show (1 / 4 : ℝ) * (4 / ε) = 1 / ε by ring,
      show x = quadBeta c R K * (4 / ε) by simp only [x]; ring]
  have hsig : 1 - ε ≤ Real.exp x / (1 + Real.exp x) := by
    have hexp_ge : 1 / ε ≤ 1 + Real.exp x := by linarith [Real.add_one_le_exp x]
    have hden_pos : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
    have hinv_le : 1 / (1 + Real.exp x) ≤ ε := by
      simpa [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hε) hexp_ge
    have hrew : Real.exp x / (1 + Real.exp x) = 1 - 1 / (1 + Real.exp x) := by
      field_simp [hden_pos.ne']; ring
    linarith
  exact le_trans hsig (alg1Weights_quadHorizonT_ge hη₀ hη₁ (by positivity) hc hR_pos K)

end Papers.arxiv_2602_19510
