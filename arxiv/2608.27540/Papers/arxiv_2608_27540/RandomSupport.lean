module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Ivanitskiy, John Jasper, Emily
   J. King, Dustin G. Mixon, "Towards a mathematical theory of superposition", arXiv:2608.27540
   (v1), https://arxiv.org/abs/2608.27540v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2608_27540.Defs

import PaperLib.Probability.Concentration.Bennett
import Mathlib.Probability.Independence.Basic

/-!
# Random Support Model for Superposition

High-probability support recovery and `ℓ^∞` approximation guarantees for the random support model
of superposition in `arXiv:2608.27540v1` ("Towards a mathematical theory of superposition"),
where `x ∈ {0, 1}^n` has independent Bernoulli(`p`) entries and the estimator is
`x̂ = 2 • ReLU(Wᵀ W x + b)` with centered bias `b`.

## Main declarations

- `Papers.arxiv_2608_27540.bernoulliVecMeasure`: i.i.d. Bernoulli(`p`) product measure on
  `Fin n → ℝ`.
- `Papers.arxiv_2608_27540.randSupportBias`, `Papers.arxiv_2608_27540.randSupportEst`: the
  random-support bias vector `b` and estimator `x̂ = 2 • ReLU(Wᵀ W x + b)`.
- `Papers.arxiv_2608_27540.gram_mulVec_add_randSupportBias_apply`: coordinate decomposition of
  `Wᵀ W x + b` into signal and centered cross-talk terms.
- `Papers.arxiv_2608_27540.support_randSupportEst_eq_of_abs_sum_lt`,
  `Papers.arxiv_2608_27540.support_and_norm_sub_le_of_abs_sum_lt`: deterministic cross-talk
  conditions guaranteeing exact support recovery and `ℓ^∞` approximation.
- `Papers.arxiv_2608_27540.measureReal_abs_sum_centered_ge_le`: per-coordinate Bernstein tail
  bound on the cross-talk sum under `bernoulliVecMeasure`.
- `Papers.arxiv_2608_27540.thm_randvec_support`,
  `Papers.arxiv_2608_27540.thm_randvec_support_and_linf`: high-probability support recovery and
  simultaneous `ℓ^∞` approximation bounds.
- `Papers.arxiv_2608_27540.unit_tightFrame_params`,
  `Papers.arxiv_2608_27540.randSupportBias_of_isCentered`: spectral norm, minimum squared norm,
  and constant-bias specialization for unit-norm (centered) tight frames.
- `Papers.arxiv_2608_27540.exists_randvec_nonvacuity_witness`,
  `Papers.arxiv_2608_27540.exists_centered_unit_tightFrame_witness`: concrete joint
  satisfiability witnesses under standard Lean axioms.

## Source correspondence

From `superposition.tex` (`arXiv:2608.27540v1`), Section 3
(lines 380–483):
- Model definitions (lines 387–405): `bernoulliVecMeasure`, `randSupportBias`, `randSupportEst`.
- Theorem 1 (`\label{thm:randvec}`, lines 387–421 & 441–482): `thm_randvec_support` (Part (a))
  and `thm_randvec_support_and_linf` (Part (b)), via coordinate decomposition, deterministic
  cross-talk bounds, variance sum bound, and Bernstein's inequality with union bound.
- Remark 2 (`\label{rem.interpretation}`, lines 423–439): `unit_tightFrame_params` and
  `randSupportBias_of_isCentered`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_27540

open Matrix MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

/-! ### Random-Support Model Definitions -/

section ModelDefs

/-- Product of `n` independent Bernoulli(`p`) probability measures on `Fin n → ℝ`, each taking
value `1` with probability `p` and `0` with probability `1 - p`. -/
noncomputable def bernoulliVecMeasure (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩

/-- Definitional unfolding of `bernoulliVecMeasure`. -/
theorem bernoulliVecMeasure_def (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliVecMeasure n p hp0 hp1 =
      Measure.pi fun _ : Fin n ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩ := by
  rfl

/-- `bernoulliVecMeasure n p hp0 hp1` is a probability measure on `Fin n → ℝ`. -/
instance instIsProbabilityMeasureBernoulliVecMeasure (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliVecMeasure n p hp0 hp1) := by
  rw [bernoulliVecMeasure_def]
  infer_instance

/-- Random-support bias vector `b ∈ ℝ^n` with coordinates
`b_i = -(1 / 2) * ‖w_i‖^2 - p * ∑_{j ≠ i} ⟨w_i, w_j⟩`. -/
noncomputable def randSupportBias {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (p : ℝ) : Fin n → ℝ :=
  fun i ↦ -(1 / 2) * ‖Matrix.frameCol W i‖ ^ 2 -
    p * ∑ j ∈ Finset.univ.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ

/-- Definitional unfolding of `randSupportBias`. -/
theorem randSupportBias_def {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (p : ℝ) :
    randSupportBias W p = fun i ↦ -(1 / 2) * ‖Matrix.frameCol W i‖ ^ 2 -
      p * ∑ j ∈ Finset.univ.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ := by rfl

/-- Coordinate formula for `randSupportBias`. -/
@[simp]
theorem randSupportBias_apply {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (p : ℝ) (i : Fin n) :
    randSupportBias W p i = -(1 / 2) * ‖Matrix.frameCol W i‖ ^ 2 -
      p * ∑ j ∈ Finset.univ.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ := by rfl

/-- Random-support estimator `x̂ = 2 • ReLU(Wᵀ W x + b)` on `Fin n → ℝ`. -/
noncomputable def randSupportEst {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (p : ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  (2 : ℝ) • reluVec ((Wᵀ * W) *ᵥ x + randSupportBias W p)

/-- Definitional unfolding of `randSupportEst`. -/
theorem randSupportEst_def {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (p : ℝ) (x : Fin n → ℝ) :
    randSupportEst W p x = (2 : ℝ) • reluVec ((Wᵀ * W) *ᵥ x + randSupportBias W p) := by rfl

/-- Coordinate formula for `randSupportEst`. -/
@[simp]
theorem randSupportEst_apply {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (p : ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    randSupportEst W p x i = 2 * Real.relu (((Wᵀ * W) *ᵥ x + randSupportBias W p) i) := by
  rw [randSupportEst_def, Pi.smul_apply, smul_eq_mul, reluVec_apply]

end ModelDefs

/-! ### Coordinate Decomposition and Deterministic Recovery Conditions -/

section Deterministic

/-- Coordinate decomposition of `Wᵀ W x + b` into the diagonal signal term
`‖w_i‖^2 * (x_i - 1 / 2)` and the centered off-diagonal cross-talk sum
`∑_{j ≠ i} ⟨w_i, w_j⟩ * (x_j - p)`. -/
theorem gram_mulVec_add_randSupportBias_apply {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (p : ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    ((Wᵀ * W) *ᵥ x + randSupportBias W p) i =
      ‖Matrix.frameCol W i‖ ^ 2 * (x i - 1 / 2) +
        ∑ j ∈ Finset.univ.erase i,
          ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p) := by
  have hgram : ((Wᵀ * W) *ᵥ x) i =
      ∑ j : Fin n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * x j := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := Matrix.inner_frameCol_eq_conjTranspose_mul W i j
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hij
    rw [hij]
  rw [Pi.add_apply, hgram, randSupportBias_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq,
    Finset.mul_sum]
  have hsub :
      ∑ j ∈ Finset.univ.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p) =
        (∑ j ∈ Finset.univ.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * x j) -
          ∑ j ∈ Finset.univ.erase i, p * ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsub]
  ring

/-- Deterministic support-recovery guarantee: if `x ∈ {0, 1}^n` and the centered cross-talk at
each coordinate `i` has magnitude strictly less than `(1 / 2) * ‖w_i‖^2`, then
`randSupportEst W p x` has the same support as `x`. -/
theorem support_randSupportEst_eq_of_abs_sum_lt {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} {p : ℝ}
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i = 0 ∨ x i = 1)
    (hbound : ∀ i : Fin n,
      |∑ j ∈ Finset.univ.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p)| <
        (1 / 2) * ‖Matrix.frameCol W i‖ ^ 2) :
    Function.support (randSupportEst W p x) = Function.support x := by
  ext i
  simp only [Function.mem_support, randSupportEst_apply]
  have hdecomp := gram_mulVec_add_randSupportBias_apply W p x i
  have ⟨hlo, hhi⟩ := abs_lt.mp (hbound i)
  rcases hx i with h0 | h1
  · have hneg : ((Wᵀ * W) *ᵥ x + randSupportBias W p) i < 0 := by rw [hdecomp, h0]; linarith
    rw [h0, Real.relu_of_nonpos hneg.le]; simp
  · have hpos : 0 < ((Wᵀ * W) *ᵥ x + randSupportBias W p) i := by rw [hdecomp, h1]; linarith
    rw [h1, Real.relu_of_nonneg hpos.le]
    exact ⟨fun _ ↦ one_ne_zero, fun _ ↦ by linarith⟩

/-- Deterministic support-recovery and `ℓ^∞` approximation guarantee for unit-norm dictionaries:
if every column has unit norm, `δ ∈ (0, 1)`, `x ∈ {0, 1}^n`, and the centered cross-talk at each
coordinate has magnitude strictly less than `δ / 2`, then `randSupportEst W p x` recovers both
the support of `x` and `x` itself within `ℓ^∞` error `δ`. -/
theorem support_and_norm_sub_le_of_abs_sum_lt {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ}
    (hunit : ∀ i : Fin n, ‖Matrix.frameCol W i‖ = 1) {p δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {x : Fin n → ℝ} (hx : ∀ i : Fin n, x i = 0 ∨ x i = 1)
    (hbound : ∀ i : Fin n,
      |∑ j ∈ Finset.univ.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p)| <
        δ / 2) :
    Function.support (randSupportEst W p x) = Function.support x ∧
      ‖randSupportEst W p x - x‖ ≤ δ := by
  refine ⟨support_randSupportEst_eq_of_abs_sum_lt hx fun i ↦ ?_, ?_⟩
  · rw [hunit i, one_pow, mul_one]; exact (hbound i).trans (by linarith)
  · rw [pi_norm_le_iff_of_nonneg hδ0.le]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, randSupportEst_apply]
    have hdecomp := gram_mulVec_add_randSupportBias_apply W p x i
    rw [hunit i, one_pow, one_mul] at hdecomp
    have hbi := hbound i
    have ⟨hlo, hhi⟩ := abs_lt.mp hbi
    rcases hx i with h0 | h1
    · have hneg : ((Wᵀ * W) *ᵥ x + randSupportBias W p) i < 0 := by rw [hdecomp, h0]; linarith
      rw [h0, Real.relu_of_nonpos hneg.le]; simpa using hδ0.le
    · have hpos : 0 < ((Wᵀ * W) *ᵥ x + randSupportBias W p) i := by rw [hdecomp, h1]; linarith
      rw [h1, Real.relu_of_nonneg hpos.le, hdecomp, h1]
      have heq :
          2 * (1 - 1 / 2 + ∑ j ∈ Finset.univ.erase i,
              ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p)) - 1 =
            2 * ∑ j ∈ Finset.univ.erase i,
              ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith

end Deterministic

/-! ### Moments, Variance Sum Bound, and Per-Coordinate Bernstein Concentration -/

section Concentration

private lemma ae_zero_or_one_bernoulliMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ u ∂(ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩), u = 0 ∨ u = 1 := by
  rw [ae_iff]
  have hs : MeasurableSet {u : ℝ | ¬ (u = 0 ∨ u = 1)} := by
    have heq : {u : ℝ | ¬ (u = 0 ∨ u = 1)} = ({(0 : ℝ)} ∪ {(1 : ℝ)})ᶜ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union,
        Set.mem_singleton_iff]
    rw [heq]
    exact ((MeasurableSet.singleton (0 : ℝ)).union (MeasurableSet.singleton (1 : ℝ))).compl
  exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem ⟨p, hp0, hp1⟩ hs
    (by simp) (by simp)

/-- Almost surely under `bernoulliVecMeasure n p hp0 hp1`, every coordinate lies in `{0, 1}`. -/
theorem ae_coord_zero_or_one_bernoulliVecMeasure (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂(bernoulliVecMeasure n p hp0 hp1), ∀ j : Fin n, x j = 0 ∨ x j = 1 := by
  rw [ae_all_iff]
  intro j
  rw [bernoulliVecMeasure_def]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin n ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩)
    j).quasiMeasurePreserving.ae (ae_zero_or_one_bernoulliMeasure p hp0 hp1)

private lemma iIndepFun_centered_bernoulliVecMeasure {n : ℕ} (c : Fin n → ℝ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iIndepFun (fun j (x : Fin n → ℝ) ↦ c j * (x j - p)) (bernoulliVecMeasure n p hp0 hp1) := by
  rw [bernoulliVecMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi fun j ↦
    ((continuous_const.mul (continuous_id.sub continuous_const)).measurable).aemeasurable

private lemma integral_comp_eval_bernoulliVecMeasure {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin n) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f (x j) ∂(bernoulliVecMeasure n p hp0 hp1) =
      ∫ u, f u ∂(ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) := by
  have hmp : MeasurePreserving (Function.eval j) (bernoulliVecMeasure n p hp0 hp1)
      (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) := by
    rw [bernoulliVecMeasure_def]; exact MeasureTheory.measurePreserving_eval _ j
  calc ∫ x, f (x j) ∂(bernoulliVecMeasure n p hp0 hp1)
      = ∫ u, f u ∂((bernoulliVecMeasure n p hp0 hp1).map (Function.eval j)) :=
        (MeasureTheory.integral_map (measurable_pi_apply j).aemeasurable
          hf.aestronglyMeasurable).symm
    _ = ∫ u, f u ∂(ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, hp1⟩) := by
        rw [hmp.map_eq]

private lemma integral_centered_bernoulliVecMeasure {n : ℕ} (c p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (j : Fin n) :
    ∫ x, c * (x j - p) ∂(bernoulliVecMeasure n p hp0 hp1) = 0 := by
  have hf : Continuous (fun u : ℝ ↦ c * (u - p)) := by fun_prop
  rw [integral_comp_eval_bernoulliVecMeasure p hp0 hp1 j hf,
    ProbabilityTheory.integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

private lemma integral_sq_centered_bernoulliVecMeasure {n : ℕ} (c p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (j : Fin n) :
    ∫ x, (c * (x j - p)) ^ 2 ∂(bernoulliVecMeasure n p hp0 hp1) = p * (1 - p) * c ^ 2 := by
  have hf : Continuous (fun u : ℝ ↦ (c * (u - p)) ^ 2) := by fun_prop
  rw [integral_comp_eval_bernoulliVecMeasure p hp0 hp1 j hf,
    ProbabilityTheory.integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

/-- Operator-norm bound on squared column inner products:
`∑ j, ⟨w_i, w_j⟩^2 ≤ ‖W‖_{2→2}^2 * ‖w_i‖^2`. -/
theorem sum_sq_inner_frameCol_le_l2OpNorm {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 ≤
      Matrix.l2OpNorm W ^ 2 * ‖Matrix.frameCol W i‖ ^ 2 := by
  let u : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanRectCLM Wᵀ (Matrix.frameCol W i)
  have hu_eq : ∑ j : Fin n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : u.ofLp j = ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ := by
      change (Wᵀ *ᵥ (Matrix.frameCol W i).ofLp) j = ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Matrix.frameCol_apply]
    rw [hj, Real.norm_eq_abs, sq_abs]
  have hu_le : ‖u‖ ≤ Matrix.l2OpNorm W * ‖Matrix.frameCol W i‖ := by
    calc ‖u‖ ≤ ‖Matrix.toEuclideanRectCLM Wᵀ‖ * ‖Matrix.frameCol W i‖ :=
          (Matrix.toEuclideanRectCLM Wᵀ).le_opNorm (Matrix.frameCol W i)
      _ = Matrix.l2OpNorm Wᵀ * ‖Matrix.frameCol W i‖ := by rw [Matrix.l2OpNorm_def]
      _ = Matrix.l2OpNorm W * ‖Matrix.frameCol W i‖ := by rw [Matrix.l2OpNorm_transpose]
  rw [hu_eq, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg u) (mul_nonneg (Matrix.l2OpNorm_nonneg W) (norm_nonneg _))).mpr
    hu_le

/-- Variance sum bound for the centered cross-talk summands at coordinate `i`:
`∑_{j ≠ i} 𝔼[(⟨w_i, w_j⟩ (x_j - p))^2] ≤ p * ‖W‖_{2→2}^2 * ‖w_i‖^2`. -/
theorem sum_integral_sq_centered_le {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i,
        ∫ x, (⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p)) ^ 2
          ∂(bernoulliVecMeasure n p hp0 hp1) ≤
      p * Matrix.l2OpNorm W ^ 2 * ‖Matrix.frameCol W i‖ ^ 2 := by
  have hterm : ∀ j ∈ Finset.univ.erase i,
      ∫ x, (⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p)) ^ 2
          ∂(bernoulliVecMeasure n p hp0 hp1) =
        p * (1 - p) * ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 := fun j _ ↦
    integral_sq_centered_bernoulliVecMeasure _ p hp0 hp1 j
  rw [Finset.sum_congr rfl hterm]
  have hp1_le : p * (1 - p) ≤ p := by nlinarith
  calc ∑ j ∈ Finset.univ.erase i, p * (1 - p) * ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2
      ≤ ∑ j ∈ Finset.univ.erase i, p * ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right hp1_le (sq_nonneg _)
    _ = p * ∑ j ∈ Finset.univ.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ p * ∑ j : Fin n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
            fun _ _ _ ↦ sq_nonneg _) hp0
    _ ≤ p * (Matrix.l2OpNorm W ^ 2 * ‖Matrix.frameCol W i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_sq_inner_frameCol_le_l2OpNorm W i) hp0
    _ = p * Matrix.l2OpNorm W ^ 2 * ‖Matrix.frameCol W i‖ ^ 2 := by ring

/-- Per-coordinate Bernstein tail bound on the centered cross-talk sum: for every `t > 0`,
`ℙ{|∑_{j ≠ i} ⟨w_i, w_j⟩ (x_j - p)| ≥ t}` is bounded by
`2 * exp (-(t^2 / 2) / (p * ‖W‖_{2→2}^2 * ‖w_i‖^2 + μ(W) * t / 3))`. -/
theorem measureReal_abs_sum_centered_ge_le {d n : ℕ} (W : Matrix (Fin d) (Fin n) ℝ) {p t : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) (i : Fin n) :
    (bernoulliVecMeasure n p hp0 hp1).real
        {x | t ≤ |∑ j ∈ Finset.univ.erase i,
          ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p)|} ≤
      2 * Real.exp
        (-(t ^ 2 / 2) / (p * Matrix.l2OpNorm W ^ 2 * ‖Matrix.frameCol W i‖ ^ 2 +
          coherence W * t / 3)) := by
  let μ := bernoulliVecMeasure n p hp0 hp1
  let Z : Fin n → (Fin n → ℝ) → ℝ :=
    fun j x ↦ ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p)
  let s : Finset (Fin n) := Finset.univ.erase i
  let v : ℝ := ∑ j ∈ s, ∫ x, Z j x ^ 2 ∂μ
  let V : ℝ := p * Matrix.l2OpNorm W ^ 2 * ‖Matrix.frameCol W i‖ ^ 2
  have hindep : iIndepFun Z μ :=
    iIndepFun_centered_bernoulliVecMeasure
      (fun j ↦ ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ) p hp0 hp1
  have hZ_meas : ∀ j ∈ s, AEMeasurable (Z j) μ := fun j _ ↦
    ((continuous_const.mul ((continuous_apply j).sub continuous_const)).measurable).aemeasurable
  have hZ_mean : ∀ j ∈ s, μ[Z j] = 0 := fun j _ ↦
    integral_centered_bernoulliVecMeasure _ p hp0 hp1 j
  have hZ_bound : ∀ j ∈ s, ∀ᵐ x ∂μ, |Z j x| ≤ coherence W := by
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    filter_upwards [ae_coord_zero_or_one_bernoulliVecMeasure n p hp0 hp1] with x hx
    have hxj : |x j - p| ≤ 1 := by
      rcases hx j with h0 | h1
      · rw [h0, zero_sub, abs_neg, abs_of_nonneg hp0]; exact hp1
      · rw [h1, abs_of_nonneg (sub_nonneg.mpr hp1)]; linarith
    calc |Z j x|
        = |⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ| * |x j - p| := abs_mul _ _
      _ ≤ coherence W * 1 :=
          mul_le_mul (abs_inner_frameCol_le_coherence W hij) hxj (abs_nonneg _)
            (coherence_nonneg W)
      _ = coherence W := mul_one _
  have hv_nonneg : 0 ≤ v :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun x ↦ sq_nonneg (Z j x)
  rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
  · have hL2 : ∀ j ∈ s, MemLp (Z j) 2 μ := fun j hj ↦
      MemLp.of_bound (hZ_meas j hj).aestronglyMeasurable (coherence W)
        (by simpa [Real.norm_eq_abs] using hZ_bound j hj)
    have hneg_indep : iIndepFun (fun j x ↦ -Z j x) μ :=
      hindep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
    have hup : μ.real {x | t ≤ ∑ j ∈ s, Z j x} = 0 :=
      hindep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hL2 hv0.symm ht
    have hlo : μ.real {x | t ≤ -∑ j ∈ s, Z j x} = 0 := by
      have h := hneg_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
        (fun j hj ↦ (hL2 j hj).neg) (by simpa only [neg_sq] using hv0.symm) ht
      simpa only [Finset.sum_neg_distrib] using h
    have hsub : {x | t ≤ |∑ j ∈ s, Z j x|} ⊆
        {x | t ≤ ∑ j ∈ s, Z j x} ∪ {x | t ≤ -∑ j ∈ s, Z j x} := by
      intro x hx; simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢; exact le_abs.mp hx
    have hzero : μ.real {x | t ≤ |∑ j ∈ s, Z j x|} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      calc μ.real {x | t ≤ |∑ j ∈ s, Z j x|}
          ≤ μ.real ({x | t ≤ ∑ j ∈ s, Z j x} ∪ {x | t ≤ -∑ j ∈ s, Z j x}) :=
            measureReal_mono hsub
        _ ≤ μ.real {x | t ≤ ∑ j ∈ s, Z j x} + μ.real {x | t ≤ -∑ j ∈ s, Z j x} :=
            measureReal_union_le _ _
        _ = 0 := by rw [hup, hlo, add_zero]
    change μ.real {x | t ≤ |∑ j ∈ s, Z j x|} ≤ _
    rw [hzero]; positivity
  · have hb_pos : 0 < coherence W := by
      refine lt_of_le_of_ne (coherence_nonneg W) fun h0 ↦ hv_pos.ne' ?_
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hinner : ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ = 0 :=
        abs_nonpos_iff.mp ((abs_inner_frameCol_le_coherence W hij).trans_eq h0.symm)
      simp [Z, hinner]
    have hv_le_V : v ≤ V := sum_integral_sq_centered_le W hp0 hp1 i
    have hbennett := hindep.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate
      hZ_meas hZ_mean hZ_bound hb_pos hv_pos ht.le
    have hbern := ProbabilityTheory.exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos ht.le
    have hden_pos : 0 < v + coherence W * t / 3 := by positivity
    have hden_le : v + coherence W * t / 3 ≤ V + coherence W * t / 3 := by linarith
    have hexp_le : -t ^ 2 / (2 * (v + coherence W * t / 3)) ≤
        -(t ^ 2 / 2) / (V + coherence W * t / 3) := by
      have hdiv : (t ^ 2 / 2) / (V + coherence W * t / 3) ≤
          (t ^ 2 / 2) / (v + coherence W * t / 3) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      have hrew : -t ^ 2 / (2 * (v + coherence W * t / 3)) =
          -((t ^ 2 / 2) / (v + coherence W * t / 3)) := by
        field_simp [hden_pos.ne']
      rw [hrew, neg_div]
      linarith
    calc (bernoulliVecMeasure n p hp0 hp1).real {x | t ≤ |∑ j ∈ s, Z j x|}
        ≤ 2 * Real.exp (-(v / coherence W ^ 2) *
            ProbabilityTheory.bennettRate (coherence W * t / v)) := hbennett
      _ ≤ 2 * Real.exp (-t ^ 2 / (2 * (v + coherence W * t / 3))) :=
          mul_le_mul_of_nonneg_left hbern (by norm_num)
      _ ≤ 2 * Real.exp (-(t ^ 2 / 2) / (V + coherence W * t / 3)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)

end Concentration

/-! ### High-Probability Support Recovery and `ℓ^∞` Approximation -/

section MainTheorems

private lemma l2OpNorm_pos_of_ne_zero {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ} (hW : W ≠ 0) :
    0 < Matrix.l2OpNorm W :=
  lt_of_le_of_ne (Matrix.l2OpNorm_nonneg W) fun h0 ↦
    hW ((Matrix.l2OpNorm_eq_zero_iff W).mp h0.symm)

private lemma two_mul_exp_bernstein_le_div {n : ℕ} (hn : 0 < n) {ε t D : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 2 * (n : ℝ)) (hD_pos : 0 < D)
    (hD_le : D ≤ t ^ 2 / (2 * Real.log (2 * (n : ℝ) / ε))) :
    2 * Real.exp (-(t ^ 2 / 2) / D) ≤ ε / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL_pos : 0 < Real.log (2 * (n : ℝ) / ε) := Real.log_pos ((one_lt_div hε).mpr hε_lt)
  have hexp_le : -(t ^ 2 / 2) / D ≤ -Real.log (2 * (n : ℝ) / ε) := by
    have hge : Real.log (2 * (n : ℝ) / ε) ≤ (t ^ 2 / 2) / D := by
      rw [le_div_iff₀ hD_pos]
      have hmul := mul_le_mul_of_nonneg_left hD_le hL_pos.le
      have hsimpl : Real.log (2 * (n : ℝ) / ε) * (t ^ 2 / (2 * Real.log (2 * (n : ℝ) / ε))) =
          t ^ 2 / 2 := by field_simp [hL_pos.ne']
      linarith
    rw [neg_div]; linarith
  calc 2 * Real.exp (-(t ^ 2 / 2) / D)
      ≤ 2 * Real.exp (-Real.log (2 * (n : ℝ) / ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
    _ = 2 * (2 * (n : ℝ) / ε)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hε)]
    _ = ε / (n : ℝ) := by field_simp [hn_pos.ne', hε.ne']

private lemma probReal_good_of_tail_bound {d n : ℕ} (hn : 0 < n) (W : Matrix (Fin d) (Fin n) ℝ)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : Fin n → ℝ) (ht : ∀ i : Fin n, 0 < t i)
    {G : Set (Fin n → ℝ)}
    (hdet : ∀ x : Fin n → ℝ, (∀ i : Fin n, x i = 0 ∨ x i = 1) →
      (∀ i : Fin n, |∑ j ∈ Finset.univ.erase i,
        ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p)| < t i) → x ∈ G)
    (htail : ∀ i : Fin n,
      2 * Real.exp (-(t i ^ 2 / 2) / (p * Matrix.l2OpNorm W ^ 2 * ‖Matrix.frameCol W i‖ ^ 2 +
        coherence W * t i / 3)) ≤ ε / (n : ℝ)) :
    1 - ε ≤ (bernoulliVecMeasure n p hp0 hp1).real G := by
  let μ := bernoulliVecMeasure n p hp0 hp1
  let Bbin : Set (Fin n → ℝ) := {x | ¬ ∀ i : Fin n, x i = 0 ∨ x i = 1}
  let B : Fin n → Set (Fin n → ℝ) := fun i ↦
    {x | t i ≤ |∑ j ∈ Finset.univ.erase i,
      ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p)|}
  let Bad : Set (Fin n → ℝ) := Bbin ∪ ⋃ i : Fin n, B i
  have hBbin_meas : MeasurableSet Bbin := by
    have heq : Bbin = (⋂ i : Fin n, (Function.eval i) ⁻¹' ({(0 : ℝ)} ∪ {(1 : ℝ)}))ᶜ := by
      ext x; simp only [Bbin, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter,
        Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff, Function.eval]
    rw [heq]
    exact (MeasurableSet.iInter fun i ↦
      ((MeasurableSet.singleton (0 : ℝ)).union (MeasurableSet.singleton (1 : ℝ))).preimage
        (measurable_pi_apply i)).compl
  have hB_meas : ∀ i : Fin n, MeasurableSet (B i) := fun i ↦ by
    have hcont : Continuous fun x : Fin n → ℝ ↦
        |∑ j ∈ Finset.univ.erase i,
          ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ * (x j - p)| := by fun_prop
    exact measurableSet_Ici.preimage hcont.measurable
  have hBad_meas : MeasurableSet Bad := hBbin_meas.union (MeasurableSet.iUnion hB_meas)
  have hcompl_sub : Badᶜ ⊆ G := by
    intro x hx
    simp only [Bad, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hx
    exact hdet x (not_not.mp hx.1) fun i ↦ lt_of_not_ge (hx.2 i)
  have hBbin_zero : μ.real Bbin = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp (ae_coord_zero_or_one_bernoulliVecMeasure n p hp0 hp1)
  have hBad_le : μ.real Bad ≤ ε := by
    have hunion : (⋃ i : Fin n, B i) = ⋃ i ∈ (Finset.univ : Finset (Fin n)), B i := by
      ext x; simp
    calc μ.real Bad
        ≤ μ.real Bbin + μ.real (⋃ i : Fin n, B i) := measureReal_union_le _ _
      _ = μ.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), B i) := by
          rw [hBbin_zero, zero_add, hunion]
      _ ≤ ∑ i : Fin n, μ.real (B i) := measureReal_biUnion_finset_le Finset.univ B
      _ ≤ ∑ _i : Fin n, (ε / (n : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦
            (measureReal_abs_sum_centered_ge_le W hp0 hp1 (ht i) i).trans (htail i)
      _ = (n : ℝ) * (ε / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ε := mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hn.ne')
  calc 1 - ε ≤ 1 - μ.real Bad := by linarith
    _ = μ.real Badᶜ := (probReal_compl_eq_one_sub hBad_meas).symm
    _ ≤ μ.real G := measureReal_mono hcompl_sub

/-- High-probability support recovery in the random support model: for a nonzero dictionary `W`,
`p ∈ (0, 1)`, and `0 < ε < 2 * n`, if
`p ≤ (1 / ‖W‖_{2→2}^2) * (minSqNorm W / (8 * log (2 * n / ε)) - coherence W / 6)`, then
`randSupportEst W p x` recovers the support of `x` with probability at least `1 - ε`. -/
theorem thm_randvec_support {d n : ℕ} (hn : 0 < n) {W : Matrix (Fin d) (Fin n) ℝ} (hW : W ≠ 0)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) (hε_lt : ε < 2 * (n : ℝ))
    (hp_bound : p ≤ (1 / Matrix.l2OpNorm W ^ 2) *
      (minSqNorm W / (8 * Real.log (2 * (n : ℝ) / ε)) - coherence W / 6)) :
    1 - ε ≤ (bernoulliVecMeasure n p hp0.le hp1.le).real
      {x | Function.support (randSupportEst W p x) = Function.support x} := by
  have hM_pos : 0 < Matrix.l2OpNorm W ^ 2 := sq_pos_of_pos (l2OpNorm_pos_of_ne_zero hW)
  have hL_pos : 0 < Real.log (2 * (n : ℝ) / ε) := Real.log_pos ((one_lt_div hε).mpr hε_lt)
  have hpM_le : p * Matrix.l2OpNorm W ^ 2 ≤
      minSqNorm W / (8 * Real.log (2 * (n : ℝ) / ε)) - coherence W / 6 := by
    have hmul := mul_le_mul_of_nonneg_left hp_bound hM_pos.le
    rw [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul] at hmul
    linarith
  have hα_pos : 0 < minSqNorm W := by
    have hdiv_pos : 0 < minSqNorm W / (8 * Real.log (2 * (n : ℝ) / ε)) := by
      have : 0 ≤ coherence W / 6 := by linarith [coherence_nonneg W]
      nlinarith
    exact (div_pos_iff_of_pos_right (by positivity)).mp hdiv_pos
  refine probReal_good_of_tail_bound hn W hp0.le hp1.le
    (fun i ↦ (1 / 2) * ‖Matrix.frameCol W i‖ ^ 2)
    (fun i ↦ by linarith [hα_pos.trans_le (minSqNorm_le_norm_sq W i)])
    (fun x hx hlt ↦ support_randSupportEst_eq_of_abs_sum_lt hx hlt) (fun i ↦ ?_)
  set a : ℝ := ‖Matrix.frameCol W i‖ ^ 2
  set L : ℝ := Real.log (2 * (n : ℝ) / ε)
  have ha_ge : minSqNorm W ≤ a := minSqNorm_le_norm_sq W i
  have ha_pos : 0 < a := hα_pos.trans_le ha_ge
  refine two_mul_exp_bernstein_le_div hn hε hε_lt ?_ ?_
  · have : 0 ≤ coherence W * ((1 / 2) * a) / 3 := by have := coherence_nonneg W; positivity
    nlinarith [mul_pos (mul_pos hp0 hM_pos) ha_pos]
  · have h1 : p * Matrix.l2OpNorm W ^ 2 + coherence W / 6 ≤ a / (8 * L) := by
      have h2 : minSqNorm W / (8 * L) ≤ a / (8 * L) :=
        div_le_div_of_nonneg_right ha_ge (by positivity)
      linarith
    calc p * Matrix.l2OpNorm W ^ 2 * a + coherence W * ((1 / 2) * a) / 3
        = (p * Matrix.l2OpNorm W ^ 2 + coherence W / 6) * a := by ring
      _ ≤ a / (8 * L) * a := mul_le_mul_of_nonneg_right h1 ha_pos.le
      _ = ((1 / 2) * a) ^ 2 / (2 * L) := by ring

/-- High-probability support recovery and `ℓ^∞` approximation in the random support model for
unit-norm dictionaries: if every column of `W` has unit norm, `p ∈ (0, 1)`, `0 < ε < 2 * n`,
`δ ∈ (0, 1)`, and
`p ≤ (1 / ‖W‖_{2→2}^2) * (δ^2 / (8 * log (2 * n / ε)) - δ * coherence W / 6)`, then with
probability at least `1 - ε`, `randSupportEst W p x` recovers the support of `x` and satisfies
`‖randSupportEst W p x - x‖ ≤ δ`. -/
theorem thm_randvec_support_and_linf {d n : ℕ} (hn : 0 < n) {W : Matrix (Fin d) (Fin n) ℝ}
    (hunit : ∀ i : Fin n, ‖Matrix.frameCol W i‖ = 1) {p ε δ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hε : 0 < ε) (hε_lt : ε < 2 * (n : ℝ)) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hp_bound : p ≤ (1 / Matrix.l2OpNorm W ^ 2) *
      (δ ^ 2 / (8 * Real.log (2 * (n : ℝ) / ε)) - δ * coherence W / 6)) :
    1 - ε ≤ (bernoulliVecMeasure n p hp0.le hp1.le).real
      {x | Function.support (randSupportEst W p x) = Function.support x ∧
        ‖randSupportEst W p x - x‖ ≤ δ} := by
  have hW_ne : W ≠ 0 := by
    intro h0
    have h1 := hunit ⟨0, hn⟩
    have hcol : Matrix.frameCol W ⟨0, hn⟩ = 0 := by ext r; simp [Matrix.frameCol_apply, h0]
    rw [hcol, norm_zero] at h1; norm_num at h1
  have hM_pos : 0 < Matrix.l2OpNorm W ^ 2 := sq_pos_of_pos (l2OpNorm_pos_of_ne_zero hW_ne)
  have hpM_le : p * Matrix.l2OpNorm W ^ 2 ≤
      δ ^ 2 / (8 * Real.log (2 * (n : ℝ) / ε)) - δ * coherence W / 6 := by
    have hmul := mul_le_mul_of_nonneg_left hp_bound hM_pos.le
    rw [← mul_assoc, mul_one_div_cancel hM_pos.ne', one_mul] at hmul
    linarith
  refine probReal_good_of_tail_bound hn W hp0.le hp1.le (fun _ ↦ δ / 2)
    (fun _ ↦ half_pos hδ0)
    (fun x hx hlt ↦ support_and_norm_sub_le_of_abs_sum_lt hunit hδ0 hδ1 hx hlt) (fun i ↦ ?_)
  rw [hunit i, one_pow, mul_one]
  refine two_mul_exp_bernstein_le_div hn hε hε_lt ?_ ?_
  · have : 0 ≤ coherence W * (δ / 2) / 3 := by have := coherence_nonneg W; positivity
    linarith [mul_pos hp0 hM_pos]
  · calc p * Matrix.l2OpNorm W ^ 2 + coherence W * (δ / 2) / 3
        ≤ δ ^ 2 / (8 * Real.log (2 * (n : ℝ) / ε)) := by linarith
      _ = (δ / 2) ^ 2 / (2 * Real.log (2 * (n : ℝ) / ε)) := by ring

end MainTheorems

/-! ### Unit-Norm Tight Frame Interpretation and Centered Bias -/

section Interpretation

/-- For a unit-norm tight frame `W : Matrix (Fin d) (Fin n) ℝ` with `0 < d`, `0 < n`, and
tight-frame constant `n / d`, the squared operator norm equals `n / d` and the minimum squared
column norm equals `1`. -/
theorem unit_tightFrame_params {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {W : Matrix (Fin d) (Fin n) ℝ} (hTF : Matrix.IsTightFrameMatrix W ((n : ℝ) / d))
    (hunit : ∀ i : Fin n, ‖Matrix.frameCol W i‖ = 1) :
    Matrix.l2OpNorm W ^ 2 = (n : ℝ) / d ∧ minSqNorm W = 1 := by
  have hA_pos : 0 < (n : ℝ) / d := div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hd)
  have hWWT : W * Wᵀ = ((n : ℝ) / d) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isTightFrameMatrix_iff.mp hTF).2
  have hnorm_WT : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖Matrix.toEuclideanRectCLM Wᵀ v‖ = √((n : ℝ) / d) * ‖v‖ := by
    intro v
    have hsq : ‖Matrix.toEuclideanRectCLM Wᵀ v‖ ^ 2 = ((n : ℝ) / d) * ‖v‖ ^ 2 := by
      have hlhs : ‖Matrix.toEuclideanRectCLM Wᵀ v‖ ^ 2 =
          (Wᵀ *ᵥ v.ofLp) ⬝ᵥ (Wᵀ *ᵥ v.ofLp) := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ‖(Wᵀ *ᵥ v.ofLp) j‖ ^ 2 = (Wᵀ *ᵥ v.ofLp) j * (Wᵀ *ᵥ v.ofLp) j
        rw [Real.norm_eq_abs, sq_abs, sq]
      have hrhs : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      rw [hlhs, hrhs, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
        hWWT, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp (by
      rw [hsq, mul_pow, Real.sq_sqrt hA_pos.le])
  have hop : Matrix.l2OpNorm W = √((n : ℝ) / d) := by
    rw [← Matrix.l2OpNorm_transpose W, Matrix.l2OpNorm_def]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
      rw [hnorm_WT v]
    · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have hle := (Matrix.toEuclideanRectCLM Wᵀ).le_opNorm e₀
      rw [hnorm_WT e₀, he₀, mul_one, mul_one] at hle
      exact hle
  refine ⟨by rw [hop, Real.sq_sqrt hA_pos.le], ?_⟩
  rw [minSqNorm_def]
  split_ifs
  simp_rw [hunit, one_pow]
  exact Finset.inf'_const _ _

/-- If a unit-norm dictionary `W` is centered (`∑ j, w_j = 0`), then the random-support bias
vector reduces to the constant vector `fun _ ↦ -(1 / 2) + p`. -/
theorem randSupportBias_of_isCentered {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ}
    (hc : IsCentered W) (hunit : ∀ i : Fin n, ‖Matrix.frameCol W i‖ = 1) (p : ℝ) :
    randSupportBias W p = fun _ ↦ -(1 / 2) + p := by
  ext i
  rw [randSupportBias_apply, hunit i, one_pow, mul_one]
  have hsum_zero : ∑ j : Fin n, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ = 0 := by
    rw [← inner_sum, isCentered_iff.mp hc, inner_zero_right]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq,
    hunit i, one_pow] at hsum_zero
  have hoff : ∑ j ∈ Finset.univ.erase i, ⟪Matrix.frameCol W i, Matrix.frameCol W j⟫_ℝ = -1 := by
    linarith
  rw [hoff]
  ring

/-- Specialization of `randSupportBias_of_isCentered` to `p = k / n`, yielding the constant bias
vector `fun _ ↦ -(1 / 2) + k / n`. -/
theorem randSupportBias_of_isCentered_div {d n : ℕ} {W : Matrix (Fin d) (Fin n) ℝ}
    (hc : IsCentered W) (hunit : ∀ i : Fin n, ‖Matrix.frameCol W i‖ = 1) (k : ℝ) :
    randSupportBias W (k / (n : ℝ)) = fun _ ↦ -(1 / 2) + k / (n : ℝ) :=
  randSupportBias_of_isCentered hc hunit (k / (n : ℝ))

end Interpretation

/-! ### Concrete Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity witness showing that all hypotheses of `thm_randvec_support`,
`thm_randvec_support_and_linf`, and `unit_tightFrame_params` are jointly satisfiable on a
non-degenerate dictionary (`d = 2`, `n = 2`, `W = 1`, `p = 1 / 2000`, `ε = 1 / 10`, `δ = 1 / 2`),
yielding recovery probability at least `9 / 10`. -/
theorem exists_randvec_nonvacuity_witness :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (p ε δ : ℝ) (hp0 : 0 < p) (hp1 : p < 1),
      W ≠ 0 ∧ Matrix.IsTightFrameMatrix W ((2 : ℝ) / 2) ∧
        (∀ i : Fin 2, ‖Matrix.frameCol W i‖ = 1) ∧
        0 < ε ∧ ε < 2 * (2 : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
        p ≤ (1 / Matrix.l2OpNorm W ^ 2) *
          (minSqNorm W / (8 * Real.log (2 * (2 : ℝ) / ε)) - coherence W / 6) ∧
        p ≤ (1 / Matrix.l2OpNorm W ^ 2) *
          (δ ^ 2 / (8 * Real.log (2 * (2 : ℝ) / ε)) - δ * coherence W / 6) ∧
        (9 : ℝ) / 10 ≤ (bernoulliVecMeasure 2 p hp0.le hp1.le).real
          {x | Function.support (randSupportEst W p x) = Function.support x} ∧
        (9 : ℝ) / 10 ≤ (bernoulliVecMeasure 2 p hp0.le hp1.le).real
          {x | Function.support (randSupportEst W p x) = Function.support x ∧
            ‖randSupportEst W p x - x‖ ≤ δ} := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hW_ne : W ≠ 0 := one_ne_zero
  have hTF : Matrix.IsTightFrameMatrix W ((2 : ℝ) / 2) := by
    rw [Matrix.isTightFrameMatrix_iff]; refine ⟨by norm_num, ?_⟩; simp [W]
  have hunit : ∀ i : Fin 2, ‖Matrix.frameCol W i‖ = 1 := by
    intro i
    have hsq : ‖Matrix.frameCol W i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.inner_frameCol_eq_conjTranspose_mul]; simp [W]
    nlinarith [norm_nonneg (Matrix.frameCol W i)]
  have hparams := unit_tightFrame_params (d := 2) (n := 2) (by norm_num) (by norm_num) hTF hunit
  have hop_sq : Matrix.l2OpNorm W ^ 2 = 1 := by linarith [hparams.1]
  have hmin : minSqNorm W = 1 := hparams.2
  have hcoh : coherence W = 0 := by
    refine le_antisymm ?_ (coherence_nonneg W)
    obtain ⟨i, j, hij, heq⟩ := exists_ne_abs_inner_eq_coherence W (by norm_num)
    rw [← heq, Matrix.inner_frameCol_eq_conjTranspose_mul]
    simp [W, Matrix.one_apply_ne hij]
  have hlog_pos : 0 < Real.log (2 * (2 : ℝ) / (1 / 10 : ℝ)) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (2 * (2 : ℝ) / (1 / 10 : ℝ)) ≤ 39 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 * (2 : ℝ) / (1 / 10 : ℝ))
    linarith
  have hp_a : (1 / 2000 : ℝ) ≤ (1 / Matrix.l2OpNorm W ^ 2) *
      (minSqNorm W / (8 * Real.log (2 * (2 : ℝ) / (1 / 10 : ℝ))) - coherence W / 6) := by
    rw [hop_sq, hmin, hcoh]
    have h1 : (1 : ℝ) / (8 * 39) ≤ 1 / (8 * Real.log (2 * (2 : ℝ) / (1 / 10 : ℝ))) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hp_b : (1 / 2000 : ℝ) ≤ (1 / Matrix.l2OpNorm W ^ 2) *
      ((1 / 2 : ℝ) ^ 2 / (8 * Real.log (2 * (2 : ℝ) / (1 / 10 : ℝ))) -
        (1 / 2 : ℝ) * coherence W / 6) := by
    rw [hop_sq, hcoh]
    have h1 : (1 / 2 : ℝ) ^ 2 / (8 * 39) ≤
        (1 / 2 : ℝ) ^ 2 / (8 * Real.log (2 * (2 : ℝ) / (1 / 10 : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hprob_a := thm_randvec_support (hn := by norm_num) hW_ne
    (hp0 := (by norm_num : (0 : ℝ) < 1 / 2000)) (hp1 := (by norm_num : (1 / 2000 : ℝ) < 1))
    (hε := (by norm_num : (0 : ℝ) < 1 / 10)) (hε_lt := (by norm_num : (1 / 10 : ℝ) < 2 * (2 : ℝ)))
    hp_a
  have hprob_b := thm_randvec_support_and_linf (hn := by norm_num) hunit
    (hp0 := (by norm_num : (0 : ℝ) < 1 / 2000)) (hp1 := (by norm_num : (1 / 2000 : ℝ) < 1))
    (hε := (by norm_num : (0 : ℝ) < 1 / 10)) (hε_lt := (by norm_num : (1 / 10 : ℝ) < 2 * (2 : ℝ)))
    (hδ0 := (by norm_num : (0 : ℝ) < 1 / 2)) (hδ1 := (by norm_num : (1 / 2 : ℝ) < 1)) hp_b
  refine ⟨W, 1 / 2000, 1 / 10, 1 / 2, by norm_num, by norm_num, hW_ne, hTF, hunit,
    by norm_num, by norm_num, by norm_num, by norm_num, hp_a, hp_b, by linarith, by linarith⟩

/-- Non-vacuity witness on a centered overcomplete unit-norm tight frame (`d = 2`, `n = 4`)
exercising `unit_tightFrame_params` and `randSupportBias_of_isCentered`. -/
theorem exists_centered_unit_tightFrame_witness :
    ∃ W : Matrix (Fin 2) (Fin 4) ℝ,
      IsCentered W ∧ Matrix.IsTightFrameMatrix W ((4 : ℝ) / 2) ∧
        (∀ i : Fin 4, ‖Matrix.frameCol W i‖ = 1) ∧
        Matrix.l2OpNorm W ^ 2 = 2 ∧ minSqNorm W = 1 ∧
        ∀ p : ℝ, randSupportBias W p = fun _ ↦ -(1 / 2) + p := by
  let W : Matrix (Fin 2) (Fin 4) ℝ := ![![1, -1, 0, 0], ![0, 0, 1, -1]]
  have hc : IsCentered W := by
    rw [isCentered_iff]
    simp_rw [Matrix.frameCol_def]
    ext r
    fin_cases r <;> simp [W, Fin.sum_univ_four]
  have hTF : Matrix.IsTightFrameMatrix W ((4 : ℝ) / 2) := by
    rw [Matrix.isTightFrameMatrix_iff]
    refine ⟨by norm_num, ?_⟩
    ext r s
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    fin_cases r <;> fin_cases s <;> simp [W, Fin.sum_univ_four] <;> norm_num
  have hunit : ∀ i : Fin 4, ‖Matrix.frameCol W i‖ = 1 := by
    intro i
    have hsq : ‖Matrix.frameCol W i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.inner_frameCol_eq_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      fin_cases i <;> simp [W, Fin.sum_univ_two]
    nlinarith [norm_nonneg (Matrix.frameCol W i)]
  have hparams := unit_tightFrame_params (d := 2) (n := 4) (by norm_num) (by norm_num) hTF hunit
  refine ⟨W, hc, hTF, hunit, by linarith [hparams.1], hparams.2,
    fun p ↦ randSupportBias_of_isCentered hc hunit p⟩

end NonVacuity

end Papers.arxiv_2608_27540
