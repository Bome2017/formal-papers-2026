module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohit Sinha, "Finite-Precision Symmetric Krylov Methods: Exact Rounding Examples, Block Paige
Identities, and a Variable-Block Lanczos Model", arXiv:2609.08066,
https://arxiv.org/abs/2609.08066. Original paper copyright (c) 2026 Mohit Sinha, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2609_08066.KrylovRecurrences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Conjugate Gradient Trajectory, True-Residual Stopping Test, and Error Constants

This module formalizes the exact Hestenes–Stiefel conjugate gradient trajectory, its variational
equivalence with `Matrix.cgIterate` (including exact finite termination within $n$ steps and
trajectory magnitude / denominator bounds), the error and conditioning constants, the
independently evaluated true-residual stopping test, Algorithm 2 (`testedCgRun`), and the finite
range assumption for scaled conjugate gradient in `arXiv:2609.08066`.

## Main declarations

- `Papers.«arxiv-2609.08066».norm_toLp_sq_eq_dotProduct_self`,
  `Papers.«arxiv-2609.08066».abs_apply_le_norm_toLp`,
  `Papers.«arxiv-2609.08066».exactHscgAlpha`, `Papers.«arxiv-2609.08066».exactHscgBeta`,
  `Papers.«arxiv-2609.08066».exactHscgStepRaw`, `Papers.«arxiv-2609.08066».exactHscgStep`,
  `Papers.«arxiv-2609.08066».exactHscgIter`,
  `Papers.«arxiv-2609.08066».hscgIter_id_eq_exactHscgIter`,
  `Papers.«arxiv-2609.08066».toLp_exactHscgIter_fst_eq_cgIterate`,
  `Papers.«arxiv-2609.08066».exactHscgIter_res_eq_zero_of_le`.
- `Papers.«arxiv-2609.08066».cgChi`, `Papers.«arxiv-2609.08066».cgDyadicTol`,
  `Papers.«arxiv-2609.08066».cgParamQ`, `Papers.«arxiv-2609.08066».cgParamD`,
  `Papers.«arxiv-2609.08066».cgParamG`, `Papers.«arxiv-2609.08066».cgParamR`,
  `Papers.«arxiv-2609.08066».cgParamP`, `Papers.«arxiv-2609.08066».cgParamU`,
  `Papers.«arxiv-2609.08066».cgParamC`, `Papers.«arxiv-2609.08066».cgOpCount`,
  `Papers.«arxiv-2609.08066».cgParamDelta`.
- `Papers.«arxiv-2609.08066».cgSelectorX`, `Papers.«arxiv-2609.08066».cgSelectorV`,
  `Papers.«arxiv-2609.08066».cgSelectorCs`, `Papers.«arxiv-2609.08066».cgSelectorOpCount`,
  `Papers.«arxiv-2609.08066».cgSelectorRho`, `Papers.«arxiv-2609.08066».cgSelectorError`,
  `Papers.«arxiv-2609.08066».cgRangeBound`.
- `Papers.«arxiv-2609.08066».testedCgPhi`, `Papers.«arxiv-2609.08066».testedCgPhiHat`,
  `Papers.«arxiv-2609.08066».TestedCgOutcome`, `Papers.«arxiv-2609.08066».testedCgRun`,
  `Papers.«arxiv-2609.08066».CgRangeAssumption`,
  `Papers.«arxiv-2609.08066».cgRangeAssumption_rnBinade`.

## Source correspondence

- `main.tex` (`arXiv:2609.08066`):
  - Section 5.1 (`\label{eq:dyadic-tolerance}`, `\label{eq:cg-scaling-map}`,
    `\label{eq:cg-qdg}`–`\label{eq:cg-CNdelta}`, `\label{eq:selector-scales}`–
    `\label{eq:selector-error}`, `\label{eq:raw-range}`, `\label{eq:selector-phi}`,
    `\label{eq:selector-test}`, `\label{alg:tested-cg}`, `\label{ass:cg-range}`):
    `cgChi`, `cgDyadicTol`, `cgParamQ`–`cgParamDelta`, `cgSelectorX`–`cgRangeBound`,
    `testedCgPhi`, `testedCgPhiHat`, `testedCgRun`, `CgRangeAssumption`.
  - Section 5.2 (`\label{eq:first-good-exact}`–`\label{eq:divisor-floor}`):
    `toLp_exactHscgIter_fst_eq_cgIterate`, `exactHscgIter_res_eq_zero_of_le`,
    `exists_exactHscgIter_good_le`, `cgParamQ_lt_norm_exactHscgIter_res`,
    `norm_exactHscgIter_res_le_cgParamR`, `norm_exactHscgIter_x_le`,
    `norm_exactHscgIter_p_le_cgParamP`, `exactHscgAlpha_bounds`, `exactHscgBeta_bounds`,
    `cgParamD_le_dotProduct_mulVec_p`, `cgParamD_le_dotProduct_res`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_08066

open FloatingPoint
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Exact `id` reductions of floating-point vector operations and Euclidean bridges -/

section ExactOpBridges

/-- Under exact arithmetic (`fl = id`), `flSumOp` coincides with `Finset.sum`. -/
theorem flSumOp_id : ∀ {n : ℕ} (x : Fin n → ℝ), flSumOp id x = ∑ i : Fin n, x i
  | 0, _ => by simp
  | 1, x => by simp
  | n + 2, x => by
    rw [flSumOp_succ_succ, id_eq, flSumOp_id (Fin.init x),
      Fin.sum_univ_castSucc (n := n + 1) x]
    rfl

/-- Under exact arithmetic (`fl = id`), `flDotOp` coincides with `dotProduct`. -/
@[simp, grind =] theorem flDotOp_id {n : ℕ} (x y : Fin n → ℝ) :
    flDotOp id x y = x ⬝ᵥ y := by
  rw [flDotOp_def, flSumOp_id, dotProduct]
  rfl

/-- Under exact arithmetic (`fl = id`), `flMulVecOp` coincides with `Matrix.mulVec`. -/
@[simp, grind =] theorem flMulVecOp_id {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    flMulVecOp id A x = A *ᵥ x := by
  ext i; simp [Matrix.mulVec]

/-- Under exact arithmetic (`fl = id`), `flAxpyOp` coincides with `x + a • y`. -/
@[simp, grind =] theorem flAxpyOp_id {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    flAxpyOp id a x y = x + a • y := by
  ext i; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Under exact arithmetic (`fl = id`), `flSubAxpyOp` coincides with `x - a • y`. -/
@[simp, grind =] theorem flSubAxpyOp_id {n : ℕ} (a : ℝ) (x y : Fin n → ℝ) :
    flSubAxpyOp id a x y = x - a • y := by
  ext i; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Under exact arithmetic (`fl = id`), `flSubVecOp` coincides with vector subtraction. -/
@[simp, grind =] theorem flSubVecOp_id {n : ℕ} (x y : Fin n → ℝ) :
    flSubVecOp id x y = x - y := by
  ext i; simp

/-- Euclidean inner product on `WithLp.toLp 2` equals `dotProduct`. -/
theorem inner_toLp_eq_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)),
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))⟫_ℝ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Squared Euclidean norm on `WithLp.toLp 2` equals `u ⬝ᵥ u`. -/
theorem norm_toLp_sq_eq_dotProduct_self {n : ℕ} (u : Fin n → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ ^ 2 = u ⬝ᵥ u := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dotProduct]

/-- Each component of `u : Fin n → ℝ` has absolute value at most `‖WithLp.toLp 2 u‖`. -/
theorem abs_apply_le_norm_toLp {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    |u i| ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)) i

/-- Euclidean norm of row `r` of a matrix is bounded by its `ℓ²` operator norm `‖A‖`. -/
theorem norm_row_le_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    ‖(WithLp.toLp 2 (A r) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖A‖ := by
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A r)
  by_cases hu : ‖u‖ = 0
  · rw [hu]; exact norm_nonneg A
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have hsq : ‖u‖ ^ 2 ≤ ‖A‖ * ‖u‖ := by
      have hid : ‖u‖ ^ 2 = (A *ᵥ A r) r := by
        rw [norm_toLp_sq_eq_dotProduct_self, Matrix.mulVec]
      have hcoord : (A *ᵥ A r) r ≤ ‖(WithLp.toLp 2 (A *ᵥ A r) : EuclideanSpace ℝ (Fin m))‖ :=
        (le_abs_self _).trans (abs_apply_le_norm_toLp (A *ᵥ A r) r)
      have hop := A.l2_opNorm_mulVec u
      have heq : (EuclideanSpace.equiv (Fin m) ℝ).symm (A *ᵥ u.ofLp) =
          WithLp.toLp 2 (A *ᵥ A r) := rfl
      rw [heq] at hop
      exact hid.trans_le (hcoord.trans hop)
    nlinarith

/-- Every entry of `A` has absolute value at most `‖A‖`. -/
theorem abs_entry_le_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) (c : Fin n) :
    |A r c| ≤ ‖A‖ :=
  (abs_apply_le_norm_toLp (A r) c).trans (norm_row_le_opNorm A r)

end ExactOpBridges

/-! ### Exact Hestenes–Stiefel CG trajectory and `Matrix.cgIterate` equivalence -/

section ExactHscg

/-- Exact Hestenes–Stiefel CG step length `(r ⬝ᵥ r) / ((A *ᵥ p) ⬝ᵥ p)`. -/
noncomputable def exactHscgAlpha {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r p : Fin n → ℝ) : ℝ :=
  (r ⬝ᵥ r) / ((A *ᵥ p) ⬝ᵥ p)

theorem exactHscgAlpha_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r p : Fin n → ℝ) :
    exactHscgAlpha A r p = (r ⬝ᵥ r) / ((A *ᵥ p) ⬝ᵥ p) := by rfl

/-- Exact Hestenes–Stiefel CG direction scalar `(r⁺ ⬝ᵥ r⁺) / (r ⬝ᵥ r)`. -/
noncomputable def exactHscgBeta {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r p : Fin n → ℝ) : ℝ :=
  let rNext := r - exactHscgAlpha A r p • (A *ᵥ p)
  (rNext ⬝ᵥ rNext) / (r ⬝ᵥ r)

theorem exactHscgBeta_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r p : Fin n → ℝ) :
    exactHscgBeta A r p =
      ((r - exactHscgAlpha A r p • (A *ᵥ p)) ⬝ᵥ (r - exactHscgAlpha A r p • (A *ᵥ p))) /
        (r ⬝ᵥ r) := by rfl

/-- One unguarded exact Hestenes–Stiefel CG update `(x⁺, r⁺, p⁺)`. -/
noncomputable def exactHscgStepRaw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x r p : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  let a := exactHscgAlpha A r p
  let rNext := r - a • (A *ᵥ p)
  let bNext := (rNext ⬝ᵥ rNext) / (r ⬝ᵥ r)
  (x + a • p, rNext, rNext + bNext • p)

theorem exactHscgStepRaw_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x r p : Fin n → ℝ) :
    exactHscgStepRaw A x r p =
      (x + exactHscgAlpha A r p • p,
        r - exactHscgAlpha A r p • (A *ᵥ p),
        (r - exactHscgAlpha A r p • (A *ᵥ p)) + exactHscgBeta A r p • p) := by rfl

@[simp, grind =] theorem exactHscgStepRaw_fst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x r p : Fin n → ℝ) :
    (exactHscgStepRaw A x r p).1 = x + exactHscgAlpha A r p • p := by rfl

@[simp, grind =] theorem exactHscgStepRaw_snd_fst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x r p : Fin n → ℝ) :
    (exactHscgStepRaw A x r p).2.1 = r - exactHscgAlpha A r p • (A *ᵥ p) := by rfl

@[simp, grind =] theorem exactHscgStepRaw_snd_snd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x r p : Fin n → ℝ) :
    (exactHscgStepRaw A x r p).2.2 =
      (r - exactHscgAlpha A r p • (A *ᵥ p)) + exactHscgBeta A r p • p := by rfl

/-- One step of exact Hestenes–Stiefel CG, terminating when `r = 0`. -/
noncomputable def exactHscgStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x r p : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  if r = 0 then (x, 0, p) else exactHscgStepRaw A x r p

theorem exactHscgStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x r p : Fin n → ℝ) :
    exactHscgStep A x r p = if r = 0 then (x, 0, p) else exactHscgStepRaw A x r p := by rfl

@[simp, grind =] theorem exactHscgStep_zero_res {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x p : Fin n → ℝ) : exactHscgStep A x 0 p = (x, 0, p) := by
  simp [exactHscgStep_def]

theorem exactHscgStep_of_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    {r : Fin n → ℝ} (p : Fin n → ℝ) (hr : r ≠ 0) :
    exactHscgStep A x r p = exactHscgStepRaw A x r p := by
  simp [exactHscgStep_def, hr]

/-- Exact Hestenes–Stiefel CG trajectory `(x_i, r_i, p_i)` from `x0`, `r0 = b - A *ᵥ x0`,
`p0 = r0`. -/
noncomputable def exactHscgIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    ℕ → (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (x0, b - A *ᵥ x0, b - A *ᵥ x0)
  | i + 1 =>
    let s := exactHscgIter A b x0 i
    exactHscgStep A s.1 s.2.1 s.2.2

@[simp, grind =] theorem exactHscgIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) :
    exactHscgIter A b x0 0 = (x0, b - A *ᵥ x0, b - A *ᵥ x0) := by rfl

@[simp, grind =] theorem exactHscgIter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) (i : ℕ) :
    exactHscgIter A b x0 (i + 1) =
      exactHscgStep A (exactHscgIter A b x0 i).1
        (exactHscgIter A b x0 i).2.1 (exactHscgIter A b x0 i).2.2 := by rfl

/-- Exact Hestenes–Stiefel CG coincides with `hscgIter id (Equiv.refl (Fin n))`. -/
theorem hscgIter_id_eq_exactHscgIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    ∀ i : ℕ, hscgIter id (Equiv.refl (Fin n)) A b x0 i = exactHscgIter A b x0 i
  | 0 => by simp [hscgInitRes_def]
  | i + 1 => by
    rw [hscgIter_succ, hscgIter_id_eq_exactHscgIter A b x0 i, exactHscgIter_succ]
    simp [hscgStep_def, exactHscgStep_def, hscgStepRaw_def, exactHscgStepRaw_def,
      hscgAlpha_def, exactHscgAlpha_def, hscgBeta_def, exactHscgBeta_def]

/-- Exact residual identity `r_i = b - A *ᵥ x_i` at every step of `exactHscgIter`. -/
theorem exactHscgIter_res_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    ∀ i : ℕ, (exactHscgIter A b x0 i).2.1 = b - A *ᵥ (exactHscgIter A b x0 i).1
  | 0 => rfl
  | i + 1 => by
    have ih := exactHscgIter_res_eq A b x0 i
    rw [exactHscgIter_succ, exactHscgStep_def]
    by_cases hr : (exactHscgIter A b x0 i).2.1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hr)]
      exact hr ▸ ih
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)]
      simp only [exactHscgStepRaw_snd_fst, exactHscgStepRaw_fst, ih, Matrix.mulVec_add,
        Matrix.mulVec_smul]
      abel

private lemma dotProduct_mulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (u v : Fin n → ℝ) : (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := by
  rw [← inner_toLp_eq_dotProduct, ← inner_toLp_eq_dotProduct]
  change ⟪A.toEuclideanLin (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℝ =
    ⟪WithLp.toLp 2 u, A.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

/-- Inductive orthogonality, $A$-conjugacy, and Krylov-subspace invariants of exact Hestenes–Stiefel
CG through any step `k` with `∀ i < k, r_i ≠ 0`. -/
theorem exactHscgIter_invariants {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x0 : Fin n → ℝ) :
    ∀ k : ℕ, (∀ i < k, (exactHscgIter A b x0 i).2.1 ≠ 0) →
      (∀ i j, i < j → j ≤ k →
        (exactHscgIter A b x0 i).2.1 ⬝ᵥ (exactHscgIter A b x0 j).2.1 = 0) ∧
      (∀ i j, i < j → j ≤ k →
        (exactHscgIter A b x0 i).2.2 ⬝ᵥ (A *ᵥ (exactHscgIter A b x0 j).2.2) = 0) ∧
      (∀ i ≤ k,
        (exactHscgIter A b x0 i).2.2 ⬝ᵥ (exactHscgIter A b x0 i).2.1 =
          (exactHscgIter A b x0 i).2.1 ⬝ᵥ (exactHscgIter A b x0 i).2.1) ∧
      (∀ i j, i < j → j ≤ k →
        (exactHscgIter A b x0 i).2.2 ⬝ᵥ (exactHscgIter A b x0 j).2.1 = 0) ∧
      (∀ i ≤ k,
        (WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n)) ∈
          Module.End.krylovSubspace A.toEuclideanLin
            (WithLp.toLp 2 (b - A *ᵥ x0)) (i + 1) ∧
        (WithLp.toLp 2 (exactHscgIter A b x0 i).2.2 : EuclideanSpace ℝ (Fin n)) ∈
          Module.End.krylovSubspace A.toEuclideanLin
            (WithLp.toLp 2 (b - A *ᵥ x0)) (i + 1)) ∧
      (WithLp.toLp 2 ((exactHscgIter A b x0 k).1 - x0) : EuclideanSpace ℝ (Fin n)) ∈
        Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 (b - A *ᵥ x0)) k ∧
      (∀ m ≤ k, Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 (b - A *ᵥ x0)) m ≤
        Submodule.span ℝ ((fun i : ℕ ↦
          (WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n))) ''
            Set.Iio m)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ _ _ _ ↦ by omega, fun _ _ _ _ ↦ by omega, ?_, fun _ _ _ _ ↦ by omega,
      ?_, ?_, ?_⟩
    · intro i hi; obtain rfl : i = 0 := by omega
      rfl
    · intro i hi; obtain rfl : i = 0 := by omega
      have hmem := Module.End.mem_krylovSubspace_self
        (f := A.toEuclideanLin) (v := WithLp.toLp 2 (b - A *ᵥ x0)) (by omega : 1 ≤ 1)
      exact ⟨hmem, hmem⟩
    · simp [Module.End.krylovSubspace_zero]
    · intro m hm; obtain rfl : m = 0 := by omega
      simp [Module.End.krylovSubspace_zero]
  | succ k ih =>
    intro hne
    have hne_k : ∀ i < k, (exactHscgIter A b x0 i).2.1 ≠ 0 :=
      fun i hi ↦ hne i (Nat.lt_succ_of_lt hi)
    have hrk_ne : (exactHscgIter A b x0 k).2.1 ≠ 0 := hne k (Nat.lt_succ_self k)
    obtain ⟨horth_r, hconj_p, hpr_diag, hpr_lt, hmem_rp, hx_mem, hspan⟩ := ih hne_k
    set xk := (exactHscgIter A b x0 k).1
    set rk := (exactHscgIter A b x0 k).2.1
    set pk := (exactHscgIter A b x0 k).2.2
    have hrr_pos : 0 < rk ⬝ᵥ rk := by
      rw [← norm_toLp_sq_eq_dotProduct_self]
      have hne_lp : (WithLp.toLp 2 rk : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
        fun h0 ↦ hrk_ne (congrArg WithLp.ofLp h0)
      exact sq_pos_of_pos (norm_pos_iff.mpr hne_lp)
    have hpk_rk : pk ⬝ᵥ rk = rk ⬝ᵥ rk := hpr_diag k le_rfl
    have hpk_ne : pk ≠ 0 := by
      intro hp0; rw [hp0, zero_dotProduct] at hpk_rk; linarith
    have hpAp_pos : 0 < (A *ᵥ pk) ⬝ᵥ pk := by
      rw [dotProduct_comm]
      simpa using hA.dotProduct_mulVec_pos hpk_ne
    set ak := exactHscgAlpha A rk pk
    have hak_pos : 0 < ak := div_pos hrr_pos hpAp_pos
    have hstep : exactHscgIter A b x0 (k + 1) = exactHscgStepRaw A xk rk pk := by
      rw [exactHscgIter_succ, exactHscgStep_of_ne_zero A xk pk hrk_ne]
    set rk1 := (exactHscgIter A b x0 (k + 1)).2.1
    set pk1 := (exactHscgIter A b x0 (k + 1)).2.2
    have hrk1_eq : rk1 = rk - ak • (A *ᵥ pk) := by
      change (exactHscgIter A b x0 (k + 1)).2.1 = _
      rw [hstep, exactHscgStepRaw_snd_fst]
    set bk1 := exactHscgBeta A rk pk
    have hpk1_eq : pk1 = rk1 + bk1 • pk := by
      change (exactHscgIter A b x0 (k + 1)).2.2 = _
      rw [hstep, exactHscgStepRaw_snd_snd, ← hrk1_eq]
    have hbk1_eq : bk1 = (rk1 ⬝ᵥ rk1) / (rk ⬝ᵥ rk) := by
      change exactHscgBeta A rk pk = _
      rw [exactHscgBeta_def, ← hrk1_eq]
    have hpr_new : ∀ i ≤ k, (exactHscgIter A b x0 i).2.2 ⬝ᵥ rk1 = 0 := by
      intro i hi
      rw [hrk1_eq, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      rcases eq_or_lt_of_le hi with hik | hlt
      · subst i
        change pk ⬝ᵥ rk - exactHscgAlpha A rk pk * (pk ⬝ᵥ (A *ᵥ pk)) = 0
        rw [hpk_rk, ← dotProduct_mulVec_symm hA.isHermitian, exactHscgAlpha_def]
        rw [div_mul_cancel₀ _ hpAp_pos.ne', sub_self]
      · rw [hpr_lt i k hlt le_rfl, hconj_p i k hlt le_rfl, mul_zero, sub_zero]
    have horth_r_new : ∀ i ≤ k, (exactHscgIter A b x0 i).2.1 ⬝ᵥ rk1 = 0 := by
      intro i hi
      cases i with
      | zero =>
        change (b - A *ᵥ x0) ⬝ᵥ rk1 = 0
        exact hpr_new 0 (Nat.zero_le k)
      | succ m =>
        have hm_lt : m < k := by omega
        have hrm_ne : (exactHscgIter A b x0 m).2.1 ≠ 0 := hne_k m hm_lt
        have hpm1 : (exactHscgIter A b x0 (m + 1)).2.2 =
            (exactHscgIter A b x0 (m + 1)).2.1 +
              exactHscgBeta A (exactHscgIter A b x0 m).2.1 (exactHscgIter A b x0 m).2.2 •
                (exactHscgIter A b x0 m).2.2 := by
          rw [exactHscgIter_succ, exactHscgStep_of_ne_zero _ _ _ hrm_ne, exactHscgStepRaw_snd_snd]
          rw [← exactHscgStepRaw_snd_fst, ← exactHscgStep_of_ne_zero _ _ _ hrm_ne,
            ← exactHscgIter_succ]
        have h1 := hpr_new (m + 1) hi
        have h2 := hpr_new m hm_lt.le
        rw [hpm1, add_dotProduct, smul_dotProduct, smul_eq_mul, h2, mul_zero, add_zero] at h1
        exact h1
    have hpr_diag_k1 : pk1 ⬝ᵥ rk1 = rk1 ⬝ᵥ rk1 := by
      rw [hpk1_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, hpr_new k le_rfl,
        mul_zero, add_zero]
    have hconj_new : ∀ i ≤ k, (exactHscgIter A b x0 i).2.2 ⬝ᵥ (A *ᵥ pk1) = 0 := by
      intro i hi
      rw [← dotProduct_mulVec_symm hA.isHermitian, hpk1_eq, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      have hri_ne : (exactHscgIter A b x0 i).2.1 ≠ 0 := hne i (Nat.lt_succ_of_le hi)
      have hri_pos : 0 < (exactHscgIter A b x0 i).2.1 ⬝ᵥ (exactHscgIter A b x0 i).2.1 := by
        rw [← norm_toLp_sq_eq_dotProduct_self]
        exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hri_ne (congrArg WithLp.ofLp h0))
      have hpAp_i : 0 < (A *ᵥ (exactHscgIter A b x0 i).2.2) ⬝ᵥ (exactHscgIter A b x0 i).2.2 := by
        have hpi_ri := hpr_diag i hi
        have hpi_ne : (exactHscgIter A b x0 i).2.2 ≠ 0 := by
          intro h0; rw [h0, zero_dotProduct] at hpi_ri; linarith
        rw [dotProduct_comm]; simpa using hA.dotProduct_mulVec_pos hpi_ne
      set ai := exactHscgAlpha A (exactHscgIter A b x0 i).2.1 (exactHscgIter A b x0 i).2.2
      have hai_pos : 0 < ai := div_pos hri_pos hpAp_i
      have hApi : ai • (A *ᵥ (exactHscgIter A b x0 i).2.2) =
          (exactHscgIter A b x0 i).2.1 - (exactHscgIter A b x0 (i + 1)).2.1 := by
        rw [exactHscgIter_succ, exactHscgStep_of_ne_zero _ _ _ hri_ne, exactHscgStepRaw_snd_fst]
        abel
      have hterm1 : (A *ᵥ (exactHscgIter A b x0 i).2.2) ⬝ᵥ rk1 =
          ai⁻¹ * (((exactHscgIter A b x0 i).2.1 - (exactHscgIter A b x0 (i + 1)).2.1) ⬝ᵥ rk1) := by
        rw [← hApi, smul_dotProduct, smul_eq_mul, inv_mul_cancel_left₀ hai_pos.ne']
      rcases eq_or_lt_of_le hi with hik | hlt
      · subst i
        rw [hterm1, sub_dotProduct, horth_r_new k le_rfl, zero_sub]
        change ai⁻¹ * -(rk1 ⬝ᵥ rk1) + bk1 * ((A *ᵥ pk) ⬝ᵥ pk) = 0
        have hai_eq : ai = (rk ⬝ᵥ rk) / ((A *ᵥ pk) ⬝ᵥ pk) := rfl
        rw [hai_eq, hbk1_eq]
        field_simp [hrr_pos.ne', hpAp_pos.ne']
        ring
      · have hi1_le : i + 1 ≤ k := hlt
        rw [hterm1, sub_dotProduct, horth_r_new i hi, horth_r_new (i + 1) hi1_le, sub_zero,
          mul_zero, zero_add, dotProduct_mulVec_symm hA.isHermitian, hconj_p i k hlt le_rfl,
          mul_zero]
    have hAp_mem : (WithLp.toLp 2 (A *ᵥ pk) : EuclideanSpace ℝ (Fin n)) ∈
        Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 (b - A *ᵥ x0)) (k + 2) := by
      have hpk_mem := (hmem_rp k le_rfl).2
      rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT] at hpk_mem ⊢
      obtain ⟨q, hq_deg, hq_eq⟩ := hpk_mem
      refine ⟨Polynomial.X * q, ?_, ?_⟩
      · rw [Polynomial.mem_degreeLT] at hq_deg ⊢
        calc (Polynomial.X * q).degree
            ≤ Polynomial.X.degree + q.degree := Polynomial.degree_mul_le _ _
          _ < 1 + (k + 1 : ℕ) := by
              rw [Polynomial.degree_X]
              exact WithBot.add_lt_add_left (by decide) hq_deg
          _ = ((k + 2 : ℕ) : WithBot ℕ) := by push_cast; ring
      · have hmul : A.toEuclideanLin (WithLp.toLp 2 pk) = WithLp.toLp 2 (A *ᵥ pk) := rfl
        rw [map_mul, Polynomial.aeval_X, mul_apply_eq_comp, hq_eq, hmul]
    have hrk1_mem : (WithLp.toLp 2 rk1 : EuclideanSpace ℝ (Fin n)) ∈
        Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 (b - A *ᵥ x0)) (k + 2) := by
      have hrk_mem : (WithLp.toLp 2 rk : EuclideanSpace ℝ (Fin n)) ∈
          Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 (b - A *ᵥ x0)) (k + 2) :=
        Module.End.krylovSubspace_mono _ _ (by omega : k + 1 ≤ k + 2) (hmem_rp k le_rfl).1
      have hlin : (WithLp.toLp 2 rk1 : EuclideanSpace ℝ (Fin n)) =
          WithLp.toLp 2 rk - ak • WithLp.toLp 2 (A *ᵥ pk) := by
        apply WithLp.ofLp_injective 2; exact hrk1_eq
      rw [hlin]
      exact Submodule.sub_mem _ hrk_mem (Submodule.smul_mem _ ak hAp_mem)
    have hpk1_mem : (WithLp.toLp 2 pk1 : EuclideanSpace ℝ (Fin n)) ∈
        Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 (b - A *ᵥ x0)) (k + 2) := by
      have hpk_mem : (WithLp.toLp 2 pk : EuclideanSpace ℝ (Fin n)) ∈
          Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 (b - A *ᵥ x0)) (k + 2) :=
        Module.End.krylovSubspace_mono _ _ (by omega : k + 1 ≤ k + 2) (hmem_rp k le_rfl).2
      have hlin : (WithLp.toLp 2 pk1 : EuclideanSpace ℝ (Fin n)) =
          WithLp.toLp 2 rk1 + bk1 • WithLp.toLp 2 pk := by
        apply WithLp.ofLp_injective 2; exact hpk1_eq
      rw [hlin]
      exact Submodule.add_mem _ hrk1_mem (Submodule.smul_mem _ bk1 hpk_mem)
    have hxk1_mem : (WithLp.toLp 2 ((exactHscgIter A b x0 (k + 1)).1 - x0) :
          EuclideanSpace ℝ (Fin n)) ∈
        Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 (b - A *ᵥ x0)) (k + 1) := by
      have hlin : (WithLp.toLp 2 ((exactHscgIter A b x0 (k + 1)).1 - x0) :
            EuclideanSpace ℝ (Fin n)) =
          WithLp.toLp 2 (xk - x0) + ak • WithLp.toLp 2 pk := by
        apply WithLp.ofLp_injective 2
        change (exactHscgIter A b x0 (k + 1)).1 - x0 = xk - x0 + ak • pk
        rw [hstep, exactHscgStepRaw_fst, sub_add_eq_add_sub]
      rw [hlin]
      exact Submodule.add_mem _
        (Module.End.krylovSubspace_mono _ _ (Nat.le_succ k) hx_mem)
        (Submodule.smul_mem _ ak (hmem_rp k le_rfl).2)
    have hspan_k1 : Module.End.krylovSubspace A.toEuclideanLin
          (WithLp.toLp 2 (b - A *ᵥ x0)) (k + 1) ≤
        Submodule.span ℝ ((fun i : ℕ ↦
          (WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n))) ''
            Set.Iio (k + 1)) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [Module.End.krylovSubspace_one, Submodule.span_singleton_le_iff_mem]
        exact Submodule.subset_span ⟨0, by simp, rfl⟩
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        rw [Module.End.krylovSubspace_def, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        rw [SetLike.mem_coe]
        simp only [Set.mem_Iio] at ht
        cases t with
        | zero =>
          dsimp only
          rw [pow_zero, one_apply_eq_self]
          exact Submodule.subset_span ⟨0, by simp, rfl⟩
        | succ s =>
          have hs_lt : s < k' + 1 := by omega
          have hs_mem : (A.toEuclideanLin ^ s) (WithLp.toLp 2 (b - A *ᵥ x0)) ∈
              Submodule.span ℝ ((fun i : ℕ ↦
                (WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n))) ''
                  Set.Iio (k' + 1)) :=
            hspan (k' + 1) (Nat.le_refl _)
              (Module.End.pow_apply_mem_krylovSubspace _ _ hs_lt)
          dsimp only
          rw [pow_succ', mul_apply_eq_comp]
          refine Submodule.span_induction (p := fun w _ ↦ A.toEuclideanLin w ∈
            Submodule.span ℝ ((fun i : ℕ ↦
              (WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n))) ''
                Set.Iio (k' + 2))) ?_ (by simp)
            (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
            (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hs_mem
          rintro _ ⟨j, hj, rfl⟩
          simp only [Set.mem_Iio] at hj
          have hj_le : j ≤ k' := by omega
          have hApj_mem : ∀ m ≤ k',
              A.toEuclideanLin (WithLp.toLp 2 (exactHscgIter A b x0 m).2.2) ∈
                Submodule.span ℝ ((fun i : ℕ ↦
                  (WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n))) ''
                    Set.Iio (k' + 2)) := by
            intro m hm
            have hrm_ne : (exactHscgIter A b x0 m).2.1 ≠ 0 := hne_k m (by omega)
            have hrm_pos : 0 < (exactHscgIter A b x0 m).2.1 ⬝ᵥ
                (exactHscgIter A b x0 m).2.1 := by
              rw [← norm_toLp_sq_eq_dotProduct_self]
              exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hrm_ne (congrArg WithLp.ofLp h0))
            have hpm_pos : 0 < (A *ᵥ (exactHscgIter A b x0 m).2.2) ⬝ᵥ
                (exactHscgIter A b x0 m).2.2 := by
              have hpm_rm := hpr_diag m (by omega)
              have hpm_ne : (exactHscgIter A b x0 m).2.2 ≠ 0 := by
                intro h0; rw [h0, zero_dotProduct] at hpm_rm; linarith
              rw [dotProduct_comm]; simpa using hA.dotProduct_mulVec_pos hpm_ne
            set am := exactHscgAlpha A (exactHscgIter A b x0 m).2.1 (exactHscgIter A b x0 m).2.2
            have ham_pos : 0 < am := div_pos hrm_pos hpm_pos
            have hApm : A.toEuclideanLin (WithLp.toLp 2 (exactHscgIter A b x0 m).2.2) =
                am⁻¹ • (WithLp.toLp 2 (exactHscgIter A b x0 m).2.1 -
                  WithLp.toLp 2 (exactHscgIter A b x0 (m + 1)).2.1) := by
              apply WithLp.ofLp_injective 2
              change A *ᵥ (exactHscgIter A b x0 m).2.2 =
                am⁻¹ • ((exactHscgIter A b x0 m).2.1 - (exactHscgIter A b x0 (m + 1)).2.1)
              rw [exactHscgIter_succ, exactHscgStep_of_ne_zero _ _ _ hrm_ne,
                exactHscgStepRaw_snd_fst]
              simp [am, sub_sub_cancel, inv_smul_smul₀ ham_pos.ne']
            rw [hApm]
            refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
            · exact Submodule.subset_span ⟨m, by simp; omega, rfl⟩
            · exact Submodule.subset_span ⟨m + 1, by simp; omega, rfl⟩
          cases j with
          | zero => exact hApj_mem 0 (Nat.zero_le k')
          | succ m =>
            have hm_le : m ≤ k' := by omega
            have hrm_ne : (exactHscgIter A b x0 m).2.1 ≠ 0 := hne_k m (by omega)
            have hr_eq : (WithLp.toLp 2 (exactHscgIter A b x0 (m + 1)).2.1 :
                  EuclideanSpace ℝ (Fin n)) =
                WithLp.toLp 2 (exactHscgIter A b x0 (m + 1)).2.2 -
                  exactHscgBeta A (exactHscgIter A b x0 m).2.1 (exactHscgIter A b x0 m).2.2 •
                    WithLp.toLp 2 (exactHscgIter A b x0 m).2.2 := by
              apply WithLp.ofLp_injective 2
              change (exactHscgIter A b x0 (m + 1)).2.1 =
                (exactHscgIter A b x0 (m + 1)).2.2 -
                  exactHscgBeta A (exactHscgIter A b x0 m).2.1 (exactHscgIter A b x0 m).2.2 •
                    (exactHscgIter A b x0 m).2.2
              rw [exactHscgIter_succ, exactHscgStep_of_ne_zero _ _ _ hrm_ne,
                exactHscgStepRaw_snd_snd]
              rw [← exactHscgStepRaw_snd_fst, ← exactHscgStep_of_ne_zero _ _ _ hrm_ne,
                ← exactHscgIter_succ, add_sub_cancel_right]
            dsimp only
            rw [hr_eq, map_sub, map_smul]
            exact Submodule.sub_mem _ (hApj_mem (m + 1) hj_le)
              (Submodule.smul_mem _ _ (hApj_mem m hm_le))
    refine ⟨?_, ?_, ?_, ?_, ?_, hxk1_mem, ?_⟩
    · intro i j hij hjk
      rcases hjk.eq_or_lt with rfl | hjlt
      · exact horth_r_new i (by omega)
      · exact horth_r i j hij (by omega)
    · intro i j hij hjk
      rcases hjk.eq_or_lt with rfl | hjlt
      · exact hconj_new i (by omega)
      · exact hconj_p i j hij (by omega)
    · intro i hi
      rcases hi.eq_or_lt with rfl | hilt
      · exact hpr_diag_k1
      · exact hpr_diag i (by omega)
    · intro i j hij hjk
      rcases hjk.eq_or_lt with rfl | hjlt
      · exact hpr_new i (by omega)
      · exact hpr_lt i j hij (by omega)
    · intro i hi
      rcases hi.eq_or_lt with rfl | hilt
      · exact ⟨hrk1_mem, hpk1_mem⟩
      · exact hmem_rp i (by omega)
    · intro m hm
      rcases hm.eq_or_lt with rfl | hmlt
      · exact hspan_k1
      · exact hspan m (by omega)

private lemma exactHscgIter_eq_of_res_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) {m : ℕ} (hm : (exactHscgIter A b x0 m).2.1 = 0) :
    ∀ k ≥ m, exactHscgIter A b x0 k =
      ((exactHscgIter A b x0 m).1, 0, (exactHscgIter A b x0 m).2.2) := by
  intro k hkm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction t with
  | zero =>
    rcases hp : exactHscgIter A b x0 m with ⟨x, r, p⟩
    have hr0 : r = 0 := by simpa [hp] using hm
    subst hr0; simp
  | succ t iht =>
    rw [Nat.add_succ, exactHscgIter_succ, iht (Nat.le_add_right m t), exactHscgStep_zero_res]

private lemma mulVec_inv_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (v : Fin n → ℝ) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
    Matrix.one_mulVec]

/-- Exact equivalence between `exactHscgIter` and `Matrix.cgIterate` at every iteration `k`. -/
theorem toLp_exactHscgIter_fst_eq_cgIterate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b x0 : Fin n → ℝ) (k : ℕ) :
    (WithLp.toLp 2 (exactHscgIter A b x0 k).1 : EuclideanSpace ℝ (Fin n)) =
      A.cgIterate (WithLp.toLp 2 b) (WithLp.toLp 2 x0) k := by
  classical
  set bE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  set x0E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x0
  have hr0_eq : bE - A.toEuclideanLin x0E = WithLp.toLp 2 (b - A *ᵥ x0) := rfl
  by_cases hall : ∀ i < k, (exactHscgIter A b x0 i).2.1 ≠ 0
  · obtain ⟨horth_r, -, -, -, -, hx_mem, hspan⟩ := exactHscgIter_invariants hA b x0 k hall
    have hx_sub : (WithLp.toLp 2 (exactHscgIter A b x0 k).1 : EuclideanSpace ℝ (Fin n)) - x0E ∈
        Module.End.krylovSubspace A.toEuclideanLin (bE - A.toEuclideanLin x0E) k := by
      simpa [hr0_eq] using hx_mem
    refine (((A.existsUnique_cgIterate_orthog hA bE x0E k).2 _ hx_sub).2).mp ?_
    intro w hw
    have hw_span := hspan k le_rfl (by simpa [hr0_eq] using hw)
    have hres_eq : bE - A.toEuclideanLin (WithLp.toLp 2 (exactHscgIter A b x0 k).1) =
        WithLp.toLp 2 (exactHscgIter A b x0 k).2.1 := by
      apply WithLp.ofLp_injective 2
      exact (exactHscgIter_res_eq A b x0 k).symm
    rw [hres_eq]
    refine Submodule.span_induction (p := fun w _ ↦
      ⟪(WithLp.toLp 2 (exactHscgIter A b x0 k).2.1 : EuclideanSpace ℝ (Fin n)), w⟫_ℝ = 0)
      ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hw_span
    rintro _ ⟨i, hi, rfl⟩
    simp only [Set.mem_Iio] at hi
    rw [inner_toLp_eq_dotProduct, dotProduct_comm]
    exact horth_r i k hi le_rfl
  · push Not at hall
    let m := Nat.find hall
    have hm_spec : m < k ∧ (exactHscgIter A b x0 m).2.1 = 0 := Nat.find_spec hall
    have hm_min : ∀ i < m, (exactHscgIter A b x0 i).2.1 ≠ 0 := by
      intro i hi h0
      exact Nat.find_min hall hi ⟨hi.trans hm_spec.1, h0⟩
    obtain ⟨-, -, -, -, -, hx_mem_m, -⟩ := exactHscgIter_invariants hA b x0 m hm_min
    have hstay := exactHscgIter_eq_of_res_zero A b x0 hm_spec.2 k hm_spec.1.le
    have hxk_eq : (exactHscgIter A b x0 k).1 = (exactHscgIter A b x0 m).1 := by
      rw [hstay]
    have hx_sub : (WithLp.toLp 2 (exactHscgIter A b x0 k).1 : EuclideanSpace ℝ (Fin n)) - x0E ∈
        Module.End.krylovSubspace A.toEuclideanLin (bE - A.toEuclideanLin x0E) k := by
      rw [hxk_eq]
      exact Module.End.krylovSubspace_mono _ _ hm_spec.1.le (by simpa [hr0_eq] using hx_mem_m)
    refine (((A.existsUnique_cgIterate_orthog hA bE x0E k).2 _ hx_sub).2).mp ?_
    intro w _
    have hres_zero : bE - A.toEuclideanLin (WithLp.toLp 2 (exactHscgIter A b x0 k).1) = 0 := by
      apply WithLp.ofLp_injective 2
      change b - A *ᵥ (exactHscgIter A b x0 k).1 = 0
      rw [← exactHscgIter_res_eq, hstay]
    rw [hres_zero, inner_zero_left]

/-- Exact finite termination of Hestenes–Stiefel CG in at most `n` steps: for `n ≤ k`,
`r_k = 0` and `A *ᵥ x_k = b`. -/
theorem exactHscgIter_res_eq_zero_of_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b x0 : Fin n → ℝ) {k : ℕ} (hk : n ≤ k) :
    (exactHscgIter A b x0 k).2.1 = 0 ∧ A *ᵥ (exactHscgIter A b x0 k).1 = b := by
  have hcg := toLp_exactHscgIter_fst_eq_cgIterate hA b x0 k
  have hfin := A.cgIterate_eq_of_card_le hA (WithLp.toLp 2 b) (WithLp.toLp 2 x0)
    (by simpa [Fintype.card_fin] using hk)
  rw [hfin] at hcg
  have hAx : A *ᵥ (exactHscgIter A b x0 k).1 = b := by
    have hlin := congrArg A.toEuclideanLin hcg
    have hinv : A.toEuclideanLin (A⁻¹.toEuclideanLin (WithLp.toLp 2 b)) = WithLp.toLp 2 b := by
      apply WithLp.ofLp_injective 2
      exact mulVec_inv_mulVec hA b
    rw [hinv] at hlin
    exact congrArg WithLp.ofLp hlin
  exact ⟨by rw [exactHscgIter_res_eq, hAx, sub_self], hAx⟩

/-- Monotonicity of the $A^{-1}$-energy norm of the exact CG residual:
`invEnergyNorm A (toLp r_j) ≤ invEnergyNorm A (toLp r_i)` whenever `i ≤ j`. -/
theorem invEnergyNorm_exactHscgIter_res_anti {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b x0 : Fin n → ℝ) {i j : ℕ} (hij : i ≤ j) :
    invEnergyNorm A (WithLp.toLp 2 (exactHscgIter A b x0 j).2.1) ≤
      invEnergyNorm A (WithLp.toLp 2 (exactHscgIter A b x0 i).2.1) := by
  set bE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  set x0E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x0
  set xStar : EuclideanSpace ℝ (Fin n) := A⁻¹.toEuclideanLin bE
  have herr : ∀ m : ℕ, invEnergyNorm A (WithLp.toLp 2 (exactHscgIter A b x0 m).2.1) =
      A.energyNorm (A.cgIterate bE x0E m - xStar) := by
    intro m
    have hres : (WithLp.toLp 2 (exactHscgIter A b x0 m).2.1 : EuclideanSpace ℝ (Fin n)) =
        A.toEuclideanLin (xStar - A.cgIterate bE x0E m) := by
      rw [map_sub, ← toLp_exactHscgIter_fst_eq_cgIterate hA b x0 m]
      apply WithLp.ofLp_injective 2
      change (exactHscgIter A b x0 m).2.1 = A *ᵥ (A⁻¹ *ᵥ b) - A *ᵥ (exactHscgIter A b x0 m).1
      rw [mulVec_inv_mulVec hA b, exactHscgIter_res_eq]
    rw [hres, invEnergyNorm_toEuclideanLin hA, ← A.energyNorm_neg, neg_sub]
  rw [herr j, herr i]
  have hmem_i : A.cgIterate bE x0E i - x0E ∈
      Module.End.krylovSubspace A.toEuclideanLin (bE - A.toEuclideanLin x0E) j :=
    Module.End.krylovSubspace_mono _ _ hij (A.cgIterate_sub_mem_krylovSubspace hA bE x0E i)
  exact (((A.existsUnique_cgIterate_orthog hA bE x0E j).2 (A.cgIterate bE x0E j)
    (A.cgIterate_sub_mem_krylovSubspace hA bE x0E j)).1.mpr
      (fun _ hw ↦ A.cgIterate_orthog hA bE x0E j hw)) (A.cgIterate bE x0E i) hmem_i

end ExactHscg

/-! ### Scaling parameters, error constants, and trajectory bounds -/

section ParametersAndBounds

/-- Initial residual ratio `χ = max 1 (‖b - A x0‖₂ / ‖b‖₂)`. -/
noncomputable def cgChi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) : ℝ :=
  max 1 (‖(WithLp.toLp 2 (b - A *ᵥ x0) : EuclideanSpace ℝ (Fin n))‖ /
    ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖)

theorem cgChi_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    cgChi A b x0 = max 1 (‖(WithLp.toLp 2 (b - A *ᵥ x0) : EuclideanSpace ℝ (Fin n))‖ /
      ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖) := by rfl

theorem one_le_cgChi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    1 ≤ cgChi A b x0 := le_max_left _ _

@[simp, grind =] theorem cgChi_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {b : Fin n → ℝ} (hb : b ≠ 0) : cgChi A b 0 = 1 := by
  have hb_lp : (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    fun h0 ↦ hb (congrArg WithLp.ofLp h0)
  simp [cgChi_def, div_self (norm_ne_zero_iff.mpr hb_lp)]

/-- Dyadic tolerance `ε0 = 2 ^ ⌊log₂ ε⌋`. -/
noncomputable def cgDyadicTol (ε : ℝ) : ℝ := (2 : ℝ) ^ ⌊Real.logb 2 ε⌋

theorem cgDyadicTol_def (ε : ℝ) : cgDyadicTol ε = (2 : ℝ) ^ ⌊Real.logb 2 ε⌋ := by rfl

theorem cgDyadicTol_pos (ε : ℝ) : 0 < cgDyadicTol ε := by
  rw [cgDyadicTol_def]; positivity

/-- For `0 < ε`, `ε / 2 < cgDyadicTol ε ∧ cgDyadicTol ε ≤ ε`. -/
theorem cgDyadicTol_bounds {ε : ℝ} (hε : 0 < ε) :
    ε / 2 < cgDyadicTol ε ∧ cgDyadicTol ε ≤ ε := by
  have hexp : binadeExponent ε = ⌊Real.logb 2 ε⌋ := by
    rw [binadeExponent_def, abs_of_pos hε]
  have hlo := zpow_binadeExponent_le_abs hε.ne'
  have hhi := abs_lt_zpow_binadeExponent_add_one hε.ne'
  rw [hexp, abs_of_pos hε] at hlo hhi
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hhi
  rw [cgDyadicTol_def]
  exact ⟨by linarith, hlo⟩

theorem cgDyadicTol_le_one {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) : cgDyadicTol ε ≤ 1 :=
  (cgDyadicTol_bounds hε_pos).2.trans hε_le

/-- Residual lower-bound constant `q = ε0 / 10`. -/
noncomputable def cgParamQ (ε : ℝ) : ℝ := cgDyadicTol ε / 10

theorem cgParamQ_def (ε : ℝ) : cgParamQ ε = cgDyadicTol ε / 10 := by rfl

/-- Divisor lower-bound constant `d = ε0 ^ 2 / (200 * κ₂(A))`. -/
noncomputable def cgParamD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : ℝ :=
  cgDyadicTol ε ^ 2 / (200 * Matrix.l2CondNumber A)

theorem cgParamD_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    cgParamD A ε = cgDyadicTol ε ^ 2 / (200 * Matrix.l2CondNumber A) := by rfl

/-- Direction-ratio upper bound `G = κ₂(A)`. -/
noncomputable def cgParamG {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.l2CondNumber A

theorem cgParamG_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    cgParamG A = Matrix.l2CondNumber A := by rfl

/-- Exact residual norm ceiling `R = √(κ₂(A)) * χ`. -/
noncomputable def cgParamR {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) : ℝ :=
  Real.sqrt (Matrix.l2CondNumber A) * cgChi A b x0

theorem cgParamR_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    cgParamR A b x0 = Real.sqrt (Matrix.l2CondNumber A) * cgChi A b x0 := by rfl

/-- Exact search-direction norm ceiling `P = κ₂(A) * χ`. -/
noncomputable def cgParamP {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) : ℝ :=
  Matrix.l2CondNumber A * cgChi A b x0

theorem cgParamP_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    cgParamP A b x0 = Matrix.l2CondNumber A * cgChi A b x0 := by rfl

/-- Uniform magnitude ceiling `U` for exact CG intermediates before the first accurate iterate. -/
noncomputable def cgParamU {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ)
    (ε : ℝ) : ℝ :=
  2 + (cgParamD A ε)⁻¹ + Matrix.l2CondNumber A * cgChi A b x0 ^ 2 +
    2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) + cgParamP A b x0 ^ 2 +
    (2 * Matrix.l2CondNumber A + cgParamG A + 2) * cgParamP A b x0

theorem cgParamU_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (ε : ℝ) :
    cgParamU A b x0 ε =
      2 + (cgParamD A ε)⁻¹ + Matrix.l2CondNumber A * cgChi A b x0 ^ 2 +
        2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) + cgParamP A b x0 ^ 2 +
        (2 * Matrix.l2CondNumber A + cgParamG A + 2) * cgParamP A b x0 := by rfl

/-- Single-operation error amplification factor `C = 8 * U ^ 2 / d ^ 2`. -/
noncomputable def cgParamC {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ)
    (ε : ℝ) : ℝ :=
  8 * cgParamU A b x0 ε ^ 2 / cgParamD A ε ^ 2

theorem cgParamC_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (ε : ℝ) :
    cgParamC A b x0 ε = 8 * cgParamU A b x0 ε ^ 2 / cgParamD A ε ^ 2 := by rfl

/-- Operation-count bound `N = 2 n^3 + 13 n^2 - n` through `n` CG steps. -/
def cgOpCount (n : ℕ) : ℕ := 2 * n ^ 3 + 13 * n ^ 2 - n

theorem cgOpCount_def (n : ℕ) : cgOpCount n = 2 * n ^ 3 + 13 * n ^ 2 - n := by rfl

/-- Forward scalar error tolerance `δ = min {1, d / 2, ε0 / (20 √n)}`. -/
noncomputable def cgParamDelta {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (ε : ℝ) : ℝ :=
  min 1 (min (cgParamD A ε / 2) (cgDyadicTol ε / (20 * Real.sqrt n)))

theorem cgParamDelta_def {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (ε : ℝ) :
    cgParamDelta n A ε =
      min 1 (min (cgParamD A ε / 2) (cgDyadicTol ε / (20 * Real.sqrt n))) := by rfl

/-- Stored iterate norm bound `X = 2 * κ₂(A) * (1 + χ) + 1` for the stopping calculation. -/
noncomputable def cgSelectorX {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) : ℝ :=
  2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) + 1

theorem cgSelectorX_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    cgSelectorX A b x0 = 2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) + 1 := by rfl

/-- Intermediate magnitude ceiling `V = 4 * (2 + X) ^ 2` for the stopping calculation. -/
noncomputable def cgSelectorV {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) : ℝ :=
  4 * (2 + cgSelectorX A b x0) ^ 2

theorem cgSelectorV_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    cgSelectorV A b x0 = 4 * (2 + cgSelectorX A b x0) ^ 2 := by rfl

/-- Amplification factor `C_s = 8 * V ^ 2` for the stopping calculation. -/
noncomputable def cgSelectorCs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) : ℝ :=
  8 * cgSelectorV A b x0 ^ 2

theorem cgSelectorCs_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) :
    cgSelectorCs A b x0 = 8 * cgSelectorV A b x0 ^ 2 := by rfl

/-- Operation-count bound `N_s = 2 n^2 + 4 n + 2` for one stopping evaluation. -/
def cgSelectorOpCount (n : ℕ) : ℕ := 2 * n ^ 2 + 4 * n + 2

theorem cgSelectorOpCount_def (n : ℕ) : cgSelectorOpCount n = 2 * n ^ 2 + 4 * n + 2 := by rfl

/-- Per-operation rounding bound `ρ_s = 2 u (V + 1)^2 + ω` for the stopping calculation. -/
noncomputable def cgSelectorRho {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ)
    (u ω : ℝ) : ℝ :=
  2 * u * (cgSelectorV A b x0 + 1) ^ 2 + ω

theorem cgSelectorRho_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (u ω : ℝ) :
    cgSelectorRho A b x0 u ω = 2 * u * (cgSelectorV A b x0 + 1) ^ 2 + ω := by rfl

/-- Accumulated error bound `E_s = 2 * ρ_s * C_s ^ N_s` for one stopping evaluation. -/
noncomputable def cgSelectorError {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℝ)
    (b x0 : Fin m → ℝ) (u ω : ℝ) : ℝ :=
  2 * cgSelectorRho A b x0 u ω * cgSelectorCs A b x0 ^ cgSelectorOpCount n

theorem cgSelectorError_def {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℝ) (b x0 : Fin m → ℝ)
    (u ω : ℝ) :
    cgSelectorError n A b x0 u ω =
      2 * cgSelectorRho A b x0 u ω * cgSelectorCs A b x0 ^ cgSelectorOpCount n := by rfl

/-- Unrounded scalar range ceiling
`H = max {2(U + 1), (U + 1)^2 + (U + 1), 2(U + 1) / d, 2(V + 1)^2}`. -/
noncomputable def cgRangeBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ)
    (ε : ℝ) : ℝ :=
  max (max (2 * (cgParamU A b x0 ε + 1)) ((cgParamU A b x0 ε + 1) ^ 2 + (cgParamU A b x0 ε + 1)))
    (max (2 * (cgParamU A b x0 ε + 1) / cgParamD A ε) (2 * (cgSelectorV A b x0 + 1) ^ 2))

theorem cgRangeBound_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (ε : ℝ) :
    cgRangeBound A b x0 ε =
      max (max (2 * (cgParamU A b x0 ε + 1))
          ((cgParamU A b x0 ε + 1) ^ 2 + (cgParamU A b x0 ε + 1)))
        (max (2 * (cgParamU A b x0 ε + 1) / cgParamD A ε)
          (2 * (cgSelectorV A b x0 + 1) ^ 2)) := by rfl

/-- Existence of an exact CG iterate `j ≤ n` satisfying the exact residual bound
`‖r_j‖₂ ≤ (ε0 / 4) * ‖A‖ * ‖x_j‖₂`. -/
theorem exists_exactHscgIter_good_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b x0 : Fin n → ℝ) (ε : ℝ) :
    ∃ j ≤ n,
      ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).2.1 : EuclideanSpace ℝ (Fin n))‖ ≤
        (cgDyadicTol ε / 4) * ‖A‖ *
          ‖(WithLp.toLp 2 (exactHscgIter A b x0 j).1 : EuclideanSpace ℝ (Fin n))‖ := by
  refine ⟨n, le_rfl, ?_⟩
  rw [(exactHscgIter_res_eq_zero_of_le hA b x0 le_rfl).1]
  have h0 : ‖(WithLp.toLp 2 (0 : Fin n → ℝ) : EuclideanSpace ℝ (Fin n))‖ = 0 := by simp
  rw [h0]
  have hpos := cgDyadicTol_pos ε
  positivity

/-- Residual floor before the first accurate exact iterate: if
`(ε0 / 4) * ‖A‖ * ‖x_i‖₂ < ‖r_i‖₂`, `1 / 2 ≤ ‖b‖₂`, and `0 < ε ≤ 1`, then `q < ‖r_i‖₂`. -/
theorem cgParamQ_lt_norm_exactHscgIter_res {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b x0 : Fin n → ℝ} {ε : ℝ} (hb_lo : 1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {i : ℕ}
    (hbad : (cgDyadicTol ε / 4) * ‖A‖ *
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).1 : EuclideanSpace ℝ (Fin n))‖ <
      ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n))‖) :
    cgParamQ ε < ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n))‖ := by
  set bE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  set xiE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (exactHscgIter A b x0 i).1
  set riE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (exactHscgIter A b x0 i).2.1
  have hε0_pos : 0 < cgDyadicTol ε := cgDyadicTol_pos ε
  have hε0_le : cgDyadicTol ε ≤ 1 := cgDyadicTol_le_one hε_pos hε_le
  have hdecomp : bE = A.toEuclideanLin xiE + riE := by
    apply WithLp.ofLp_injective 2
    change b = A *ᵥ (exactHscgIter A b x0 i).1 + (exactHscgIter A b x0 i).2.1
    rw [exactHscgIter_res_eq, add_sub_cancel]
  have hAx_le : ‖A.toEuclideanLin xiE‖ ≤ ‖A‖ * ‖xiE‖ := by
    have hm := A.l2_opNorm_mulVec xiE
    have heq : (EuclideanSpace.equiv (Fin n) ℝ).symm (A *ᵥ xiE.ofLp) = A.toEuclideanLin xiE := rfl
    rwa [heq] at hm
  have htri : ‖bE‖ ≤ ‖A‖ * ‖xiE‖ + ‖riE‖ := by
    have h1 : ‖bE‖ ≤ ‖A.toEuclideanLin xiE‖ + ‖riE‖ :=
      (congrArg norm hdecomp).trans_le (norm_add_le _ _)
    linarith
  have hmul_bad : cgDyadicTol ε * (‖A‖ * ‖xiE‖) < 4 * ‖riE‖ := by linarith
  have hfloor : cgDyadicTol ε * ‖bE‖ < (4 + cgDyadicTol ε) * ‖riE‖ := by nlinarith
  rw [cgParamQ_def]
  have hhalf : cgDyadicTol ε * (1 / 2) ≤ cgDyadicTol ε * ‖bE‖ :=
    mul_le_mul_of_nonneg_left hb_lo hε0_pos.le
  have hfive : (4 + cgDyadicTol ε) * ‖riE‖ ≤ 5 * ‖riE‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  linarith

/-- Exact residual ceiling `‖r_i‖₂ ≤ R = √(κ₂(A)) * χ` when `‖b‖₂ ≤ 1`. -/
theorem norm_exactHscgIter_res_le_cgParamR {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b : Fin n → ℝ} (hb : b ≠ 0)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1) (x0 : Fin n → ℝ) (i : ℕ) :
    ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n))‖ ≤
      cgParamR A b x0 := by
  have hn : Nonempty (Fin n) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hb (Subsingleton.elim b 0)
  set riE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (exactHscgIter A b x0 i).2.1
  set r0E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (b - A *ᵥ x0)
  set bE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  have hbE_pos : 0 < ‖bE‖ := norm_pos_iff.mpr fun h0 ↦ hb (congrArg WithLp.ofLp h0)
  have h1 := norm_le_sqrt_maxEigenvalue_mul_invEnergyNorm hA riE
  have h2 := invEnergyNorm_exactHscgIter_res_anti hA b x0 (Nat.zero_le i)
  have h3 := invEnergyNorm_le_inv_sqrt_minEigenvalue_mul_norm hA r0E
  have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hmax_pos : 0 ≤ hA.isHermitian.maxEigenvalue :=
    hmin_pos.le.trans hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hkap : Real.sqrt hA.isHermitian.maxEigenvalue *
      (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ = Real.sqrt (Matrix.l2CondNumber A) := by
    rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA, Real.sqrt_div hmax_pos, div_eq_mul_inv]
  have hr0_le : ‖r0E‖ ≤ cgChi A b x0 := by
    have hdiv : ‖r0E‖ / ‖bE‖ ≤ cgChi A b x0 := le_max_right _ _
    have hmul := (div_le_iff₀ hbE_pos).mp hdiv
    exact hmul.trans (mul_le_of_le_one_right (by linarith [one_le_cgChi A b x0]) hb_hi)
  calc ‖riE‖
      ≤ Real.sqrt hA.isHermitian.maxEigenvalue * invEnergyNorm A riE := h1
    _ ≤ Real.sqrt hA.isHermitian.maxEigenvalue * invEnergyNorm A r0E :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt hA.isHermitian.maxEigenvalue *
          ((Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ * ‖r0E‖) :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = Real.sqrt (Matrix.l2CondNumber A) * ‖r0E‖ := by rw [← mul_assoc, hkap]
    _ ≤ cgParamR A b x0 := by
        rw [cgParamR_def]
        exact mul_le_mul_of_nonneg_left hr0_le (Real.sqrt_nonneg _)

/-- Exact iterate norm ceiling `‖x_i‖₂ ≤ 2 * κ₂(A) * (1 + χ)` when `1 / 2 ≤ ‖A‖` and `‖b‖₂ ≤ 1`. -/
theorem norm_exactHscgIter_x_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : Fin n → ℝ} (hb : b ≠ 0) (hA_lo : 1 / 2 ≤ ‖A‖)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1) (x0 : Fin n → ℝ) (i : ℕ) :
    ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).1 : EuclideanSpace ℝ (Fin n))‖ ≤
      2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) := by
  have hn : Nonempty (Fin n) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hb (Subsingleton.elim b 0)
  set bE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  set xiE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (exactHscgIter A b x0 i).1
  set riE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (exactHscgIter A b x0 i).2.1
  set r0E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (b - A *ᵥ x0)
  set xStar : EuclideanSpace ℝ (Fin n) := A⁻¹.toEuclideanLin bE
  have hbE_pos : 0 < ‖bE‖ := norm_pos_iff.mpr fun h0 ↦ hb (congrArg WithLp.ofLp h0)
  have hkap_ge : 1 ≤ Matrix.l2CondNumber A := Matrix.one_le_l2CondNumber hA.isUnit
  have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hinv_le : hA.isHermitian.minEigenvalue⁻¹ ≤ 2 * Matrix.l2CondNumber A := by
    have hmax_eq : ‖A‖ = hA.isHermitian.maxEigenvalue := hA.posSemidef.l2_opNorm_eq_maxEigenvalue
    rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA, ← hmax_eq, inv_eq_one_div,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hmin_pos.le
  have hxStar_le : ‖xStar‖ ≤ 2 * Matrix.l2CondNumber A := by
    calc ‖xStar‖ ≤ hA.isHermitian.minEigenvalue⁻¹ * ‖bE‖ := hA.norm_toEuclideanLin_inv_le bE
      _ ≤ (2 * Matrix.l2CondNumber A) * 1 :=
          mul_le_mul hinv_le hb_hi (norm_nonneg _) (by linarith)
      _ = 2 * Matrix.l2CondNumber A := mul_one _
  have hei_eq : A.energyNorm (xStar - xiE) = invEnergyNorm A riE := by
    have hres : riE = A.toEuclideanLin (xStar - xiE) := by
      rw [map_sub]
      apply WithLp.ofLp_injective 2
      change (exactHscgIter A b x0 i).2.1 = A *ᵥ (A⁻¹ *ᵥ b) - A *ᵥ (exactHscgIter A b x0 i).1
      rw [mulVec_inv_mulVec hA b, exactHscgIter_res_eq]
    rw [hres, invEnergyNorm_toEuclideanLin hA]
  have hr0_le : ‖r0E‖ ≤ cgChi A b x0 := by
    have hdiv : ‖r0E‖ / ‖bE‖ ≤ cgChi A b x0 := le_max_right _ _
    exact ((div_le_iff₀ hbE_pos).mp hdiv).trans
      (mul_le_of_le_one_right (by linarith [one_le_cgChi A b x0]) hb_hi)
  have hei_le : ‖xStar - xiE‖ ≤ 2 * Matrix.l2CondNumber A * cgChi A b x0 := by
    have h1 := norm_le_inv_sqrt_minEigenvalue_mul_energyNorm hA (xStar - xiE)
    rw [hei_eq] at h1
    have h2 := invEnergyNorm_exactHscgIter_res_anti hA b x0 (Nat.zero_le i)
    have h3 := invEnergyNorm_le_inv_sqrt_minEigenvalue_mul_norm hA r0E
    have hsq_inv : (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ *
        (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ = hA.isHermitian.minEigenvalue⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hmin_pos.le]
    calc ‖xStar - xiE‖
        ≤ (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ * invEnergyNorm A riE := h1
      _ ≤ (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ * invEnergyNorm A r0E :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ *
            ((Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ * ‖r0E‖) :=
          mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = hA.isHermitian.minEigenvalue⁻¹ * ‖r0E‖ := by rw [← mul_assoc, hsq_inv]
      _ ≤ (2 * Matrix.l2CondNumber A) * cgChi A b x0 :=
          mul_le_mul hinv_le hr0_le (norm_nonneg _) (by linarith)
  calc ‖xiE‖ = ‖xStar - (xStar - xiE)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖xStar‖ + ‖xStar - xiE‖ := norm_sub_le _ _
    _ ≤ 2 * Matrix.l2CondNumber A + 2 * Matrix.l2CondNumber A * cgChi A b x0 :=
        add_le_add hxStar_le hei_le
    _ = 2 * Matrix.l2CondNumber A * (1 + cgChi A b x0) := by ring

/-- Along active CG steps (`∀ m < i, r_m ≠ 0`), `‖r_i‖₂ ≤ ‖p_i‖₂ ≤ √(κ₂(A)) * ‖r_i‖₂ ≤ P`. -/
theorem norm_exactHscgIter_p_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {b : Fin n → ℝ} (hb : b ≠ 0)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1) (x0 : Fin n → ℝ)
    {i : ℕ} (hne : ∀ m < i, (exactHscgIter A b x0 m).2.1 ≠ 0) :
    ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).2.2 : EuclideanSpace ℝ (Fin n))‖ ∧
    ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).2.2 : EuclideanSpace ℝ (Fin n))‖ ≤
      Real.sqrt (Matrix.l2CondNumber A) *
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).2.1 : EuclideanSpace ℝ (Fin n))‖ ∧
    ‖(WithLp.toLp 2 (exactHscgIter A b x0 i).2.2 : EuclideanSpace ℝ (Fin n))‖ ≤
      cgParamP A b x0 := by
  have hn : Nonempty (Fin n) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hb (Subsingleton.elim b 0)
  have hkap_ge : 1 ≤ Matrix.l2CondNumber A := Matrix.one_le_l2CondNumber hA.isUnit
  have hsqrt_ge : 1 ≤ Real.sqrt (Matrix.l2CondNumber A) := by
    simpa using Real.sqrt_le_sqrt hkap_ge
  have hres_R := norm_exactHscgIter_res_le_cgParamR hA hb hb_hi x0 i
  have hmul_P : Real.sqrt (Matrix.l2CondNumber A) * cgParamR A b x0 = cgParamP A b x0 := by
    rw [cgParamR_def, cgParamP_def, ← mul_assoc, Real.mul_self_sqrt (by linarith)]
  cases i with
  | zero =>
    have heq : (exactHscgIter A b x0 0).2.2 = (exactHscgIter A b x0 0).2.1 := rfl
    rw [heq]
    refine ⟨le_rfl, ?_, ?_⟩
    · exact le_mul_of_one_le_left (norm_nonneg _) hsqrt_ge
    · calc ‖(WithLp.toLp 2 (exactHscgIter A b x0 0).2.1 : EuclideanSpace ℝ (Fin n))‖
          ≤ Real.sqrt (Matrix.l2CondNumber A) *
              ‖(WithLp.toLp 2 (exactHscgIter A b x0 0).2.1 : EuclideanSpace ℝ (Fin n))‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hsqrt_ge
        _ ≤ Real.sqrt (Matrix.l2CondNumber A) * cgParamR A b x0 :=
            mul_le_mul_of_nonneg_left hres_R (Real.sqrt_nonneg _)
        _ = cgParamP A b x0 := hmul_P
  | succ m =>
    obtain ⟨-, hconj_p, -, hpr_lt, -, -, -⟩ := exactHscgIter_invariants hA b x0 (m + 1) hne
    have hrm_ne : (exactHscgIter A b x0 m).2.1 ≠ 0 := hne m (Nat.lt_succ_self m)
    set ri := (exactHscgIter A b x0 (m + 1)).2.1
    set pi := (exactHscgIter A b x0 (m + 1)).2.2
    set pm := (exactHscgIter A b x0 m).2.2
    set bm1 := exactHscgBeta A (exactHscgIter A b x0 m).2.1 pm
    have hpi_eq : pi = ri + bm1 • pm := by
      change (exactHscgIter A b x0 (m + 1)).2.2 = _
      rw [exactHscgIter_succ, exactHscgStep_of_ne_zero _ _ _ hrm_ne, exactHscgStepRaw_snd_snd]
      rw [← exactHscgStepRaw_snd_fst, ← exactHscgStep_of_ne_zero _ _ _ hrm_ne,
        ← exactHscgIter_succ]
    have horth_pm_ri : pm ⬝ᵥ ri = 0 := hpr_lt m (m + 1) (Nat.lt_succ_self m) le_rfl
    have hlo_sq : ‖(WithLp.toLp 2 ri : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        ‖(WithLp.toLp 2 pi : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      rw [norm_toLp_sq_eq_dotProduct_self, norm_toLp_sq_eq_dotProduct_self, hpi_eq]
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, horth_pm_ri, dotProduct_comm ri pm, mul_zero, add_zero, zero_add]
      have hnn : 0 ≤ bm1 * (bm1 * (pm ⬝ᵥ pm)) := by
        rw [← norm_toLp_sq_eq_dotProduct_self, ← mul_assoc]
        exact mul_nonneg (mul_self_nonneg bm1) (sq_nonneg _)
      linarith
    have hlo : ‖(WithLp.toLp 2 ri : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(WithLp.toLp 2 pi : EuclideanSpace ℝ (Fin n))‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hlo_sq
    have hconj_m : pm ⬝ᵥ (A *ᵥ pi) = 0 := hconj_p m (m + 1) (Nat.lt_succ_self m) le_rfl
    have hpi_Api : pi ⬝ᵥ (A *ᵥ pi) = ri ⬝ᵥ (A *ᵥ pi) := by
      nth_rw 1 [hpi_eq]
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hconj_m, mul_zero, add_zero]
    have hcs_A : (ri ⬝ᵥ (A *ᵥ pi)) ^ 2 ≤ (ri ⬝ᵥ (A *ᵥ ri)) * (pi ⬝ᵥ (A *ᵥ pi)) := by
      have hpsd : ∀ t : ℝ, 0 ≤ (ri - t • pi) ⬝ᵥ (A *ᵥ (ri - t • pi)) := fun t ↦ by
        simpa using hA.posSemidef.dotProduct_mulVec_nonneg (ri - t • pi)
      by_cases hpAp : pi ⬝ᵥ (A *ᵥ pi) = 0
      · rw [hpAp, mul_zero]
        have hpi0 : pi = 0 := by
          by_contra hne_pi
          have hp := hA.dotProduct_mulVec_pos hne_pi
          simp only [star_trivial] at hp
          linarith
        rw [hpi0, Matrix.mulVec_zero, dotProduct_zero]
        norm_num
      · have hpAp_pos : 0 < pi ⬝ᵥ (A *ᵥ pi) :=
          lt_of_le_of_ne (by simpa using hA.posSemidef.dotProduct_mulVec_nonneg pi)
            (Ne.symm hpAp)
        have hspec := hpsd ((ri ⬝ᵥ (A *ᵥ pi)) / (pi ⬝ᵥ (A *ᵥ pi)))
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
          dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          ← dotProduct_mulVec_symm hA.isHermitian pi ri, dotProduct_comm (A *ᵥ pi) ri] at hspec
        simp only [smul_eq_mul] at hspec
        have hclear := mul_nonneg hspec hpAp_pos.le
        field_simp [hpAp_pos.ne'] at hclear
        nlinarith
    have hpAp_nn : 0 ≤ pi ⬝ᵥ (A *ᵥ pi) := by
      simpa using hA.posSemidef.dotProduct_mulVec_nonneg pi
    have hpAp_le_rAr : pi ⬝ᵥ (A *ᵥ pi) ≤ ri ⬝ᵥ (A *ᵥ ri) := by
      rw [← hpi_Api] at hcs_A
      by_cases hp0 : pi ⬝ᵥ (A *ᵥ pi) = 0
      · rw [hp0]; simpa using hA.posSemidef.dotProduct_mulVec_nonneg ri
      · have hp_pos : 0 < pi ⬝ᵥ (A *ᵥ pi) := lt_of_le_of_ne hpAp_nn (Ne.symm hp0)
        nlinarith
    have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
    have hray_lo := hA.isHermitian.minEigenvalue_mul_dotProduct_le pi
    have hray_hi := hA.isHermitian.dotProduct_le_maxEigenvalue_mul ri
    have hsq_hi : ‖(WithLp.toLp 2 pi : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        (Real.sqrt (Matrix.l2CondNumber A) *
          ‖(WithLp.toLp 2 ri : EuclideanSpace ℝ (Fin n))‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith),
        l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA,
        norm_toLp_sq_eq_dotProduct_self, norm_toLp_sq_eq_dotProduct_self,
        div_mul_eq_mul_div, le_div_iff₀' hmin_pos]
      linarith
    have hhi : ‖(WithLp.toLp 2 pi : EuclideanSpace ℝ (Fin n))‖ ≤
        Real.sqrt (Matrix.l2CondNumber A) *
          ‖(WithLp.toLp 2 ri : EuclideanSpace ℝ (Fin n))‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_hi
    refine ⟨hlo, hhi, ?_⟩
    calc ‖(WithLp.toLp 2 pi : EuclideanSpace ℝ (Fin n))‖
        ≤ Real.sqrt (Matrix.l2CondNumber A) * cgParamR A b x0 :=
          hhi.trans (mul_le_mul_of_nonneg_left hres_R (Real.sqrt_nonneg _))
      _ = cgParamP A b x0 := hmul_P

/-- Exact step-length, direction-coefficient, and divisor bounds before the first accurate exact
iterate. -/
theorem exactHscgIter_step_and_divisor_bounds {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b x0 : Fin n → ℝ} (hb : b ≠ 0) (hA_lo : 1 / 2 ≤ ‖A‖)
    (hb_lo : 1 / 2 ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖)
    (hb_hi : ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n))‖ ≤ 1)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) {i : ℕ}
    (hbad : ∀ m ≤ i,
      (cgDyadicTol ε / 4) * ‖A‖ *
        ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).1 : EuclideanSpace ℝ (Fin n))‖ <
      ‖(WithLp.toLp 2 (exactHscgIter A b x0 m).2.1 : EuclideanSpace ℝ (Fin n))‖) :
    let ri := (exactHscgIter A b x0 i).2.1
    let pi := (exactHscgIter A b x0 i).2.2
    0 < exactHscgAlpha A ri pi ∧
    exactHscgAlpha A ri pi ≤ 2 * Matrix.l2CondNumber A ∧
    0 ≤ exactHscgBeta A ri pi ∧
    exactHscgBeta A ri pi ≤ cgParamG A ∧
    cgParamD A ε ≤ (A *ᵥ pi) ⬝ᵥ pi ∧
    cgParamD A ε ≤ ri ⬝ᵥ ri := by
  dsimp only
  have hn : Nonempty (Fin n) := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hb (Subsingleton.elim b 0)
  have hne : ∀ m ≤ i, (exactHscgIter A b x0 m).2.1 ≠ 0 := by
    intro m hm h0
    have hq := cgParamQ_lt_norm_exactHscgIter_res hb_lo hε_pos hε_le (hbad m hm)
    rw [h0] at hq
    simp [cgParamQ_def] at hq
    linarith [cgDyadicTol_pos ε]
  set ri := (exactHscgIter A b x0 i).2.1
  set pi := (exactHscgIter A b x0 i).2.2
  have hq_lt : cgParamQ ε < ‖(WithLp.toLp 2 ri : EuclideanSpace ℝ (Fin n))‖ :=
    cgParamQ_lt_norm_exactHscgIter_res hb_lo hε_pos hε_le (hbad i le_rfl)
  have hq_pos : 0 < cgParamQ ε := by rw [cgParamQ_def]; positivity [cgDyadicTol_pos ε]
  obtain ⟨hr_le_p, -, -⟩ := norm_exactHscgIter_p_bounds hA hb hb_hi x0
    (fun m hm ↦ hne m hm.le)
  have hkap_ge : 1 ≤ Matrix.l2CondNumber A := Matrix.one_le_l2CondNumber hA.isUnit
  have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  have hmin_lo : (2 * Matrix.l2CondNumber A)⁻¹ ≤ hA.isHermitian.minEigenvalue := by
    have hmax_eq : ‖A‖ = hA.isHermitian.maxEigenvalue := hA.posSemidef.l2_opNorm_eq_maxEigenvalue
    rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA, ← hmax_eq,
      ← mul_div_assoc, inv_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hrr_ge_q2 : cgParamQ ε ^ 2 ≤ ri ⬝ᵥ ri := by
    rw [← norm_toLp_sq_eq_dotProduct_self]
    exact pow_le_pow_left₀ hq_pos.le hq_lt.le 2
  have hd_le_q2 : cgParamD A ε ≤ cgParamQ ε ^ 2 := by
    rw [cgParamD_def, cgParamQ_def, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  have hd_le_rr : cgParamD A ε ≤ ri ⬝ᵥ ri := hd_le_q2.trans hrr_ge_q2
  have hpp_ge_rr : ri ⬝ᵥ ri ≤ pi ⬝ᵥ pi := by
    rw [← norm_toLp_sq_eq_dotProduct_self, ← norm_toLp_sq_eq_dotProduct_self]
    exact pow_le_pow_left₀ (norm_nonneg _) hr_le_p 2
  have hpAp_lo : hA.isHermitian.minEigenvalue * (ri ⬝ᵥ ri) ≤ (A *ᵥ pi) ⬝ᵥ pi := by
    rw [dotProduct_comm (A *ᵥ pi) pi]
    calc hA.isHermitian.minEigenvalue * (ri ⬝ᵥ ri)
        ≤ hA.isHermitian.minEigenvalue * (pi ⬝ᵥ pi) :=
          mul_le_mul_of_nonneg_left hpp_ge_rr hmin_pos.le
      _ ≤ pi ⬝ᵥ (A *ᵥ pi) := hA.isHermitian.minEigenvalue_mul_dotProduct_le pi
  have hd_le_pAp : cgParamD A ε ≤ (A *ᵥ pi) ⬝ᵥ pi := by
    calc cgParamD A ε = (2 * Matrix.l2CondNumber A)⁻¹ * cgParamQ ε ^ 2 := by
            rw [cgParamD_def, cgParamQ_def]; ring
      _ ≤ hA.isHermitian.minEigenvalue * (ri ⬝ᵥ ri) :=
          mul_le_mul hmin_lo hrr_ge_q2 (sq_nonneg _) hmin_pos.le
      _ ≤ (A *ᵥ pi) ⬝ᵥ pi := hpAp_lo
  have hrr_pos : 0 < ri ⬝ᵥ ri := lt_of_lt_of_le (sq_pos_of_pos hq_pos) hrr_ge_q2
  have hpAp_pos : 0 < (A *ᵥ pi) ⬝ᵥ pi :=
    lt_of_lt_of_le (mul_pos hmin_pos hrr_pos) hpAp_lo
  have halpha_pos : 0 < exactHscgAlpha A ri pi := div_pos hrr_pos hpAp_pos
  have halpha_le : exactHscgAlpha A ri pi ≤ 2 * Matrix.l2CondNumber A := by
    rw [exactHscgAlpha_def, div_le_iff₀ hpAp_pos]
    calc ri ⬝ᵥ ri = (2 * Matrix.l2CondNumber A) * ((2 * Matrix.l2CondNumber A)⁻¹ * (ri ⬝ᵥ ri)) := by
            field_simp [show (2 * Matrix.l2CondNumber A) ≠ 0 by linarith]
      _ ≤ (2 * Matrix.l2CondNumber A) * (hA.isHermitian.minEigenvalue * (ri ⬝ᵥ ri)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin_lo hrr_pos.le) (by linarith)
      _ ≤ (2 * Matrix.l2CondNumber A) * ((A *ᵥ pi) ⬝ᵥ pi) :=
          mul_le_mul_of_nonneg_left hpAp_lo (by linarith)
  have hrNext_eq : ri - exactHscgAlpha A ri pi • (A *ᵥ pi) =
      (exactHscgIter A b x0 (i + 1)).2.1 := by
    rw [exactHscgIter_succ, exactHscgStep_of_ne_zero _ _ _ (hne i le_rfl), exactHscgStepRaw_snd_fst]
  have hbeta_nn : 0 ≤ exactHscgBeta A ri pi := by
    rw [exactHscgBeta_def, hrNext_eq, ← norm_toLp_sq_eq_dotProduct_self]
    exact div_nonneg (sq_nonneg _) hrr_pos.le
  have hbeta_le : exactHscgBeta A ri pi ≤ cgParamG A := by
    rw [exactHscgBeta_def, hrNext_eq, cgParamG_def, div_le_iff₀ hrr_pos,
      ← norm_toLp_sq_eq_dotProduct_self, ← norm_toLp_sq_eq_dotProduct_self]
    set ri1E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (exactHscgIter A b x0 (i + 1)).2.1
    set riE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ri
    have h1 := norm_le_sqrt_maxEigenvalue_mul_invEnergyNorm hA ri1E
    have h2 := invEnergyNorm_exactHscgIter_res_anti hA b x0 (Nat.le_succ i)
    have h3 := invEnergyNorm_le_inv_sqrt_minEigenvalue_mul_norm hA riE
    have hmax_nn : 0 ≤ hA.isHermitian.maxEigenvalue :=
      hmin_pos.le.trans hA.isHermitian.minEigenvalue_le_maxEigenvalue
    have hkap : Real.sqrt hA.isHermitian.maxEigenvalue *
        (Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ = Real.sqrt (Matrix.l2CondNumber A) := by
      rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA, Real.sqrt_div hmax_nn,
        div_eq_mul_inv]
    have hnorm_le : ‖ri1E‖ ≤ Real.sqrt (Matrix.l2CondNumber A) * ‖riE‖ := by
      calc ‖ri1E‖ ≤ Real.sqrt hA.isHermitian.maxEigenvalue * invEnergyNorm A ri1E := h1
        _ ≤ Real.sqrt hA.isHermitian.maxEigenvalue * invEnergyNorm A riE :=
            mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt hA.isHermitian.maxEigenvalue *
              ((Real.sqrt hA.isHermitian.minEigenvalue)⁻¹ * ‖riE‖) :=
            mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = Real.sqrt (Matrix.l2CondNumber A) * ‖riE‖ := by rw [← mul_assoc, hkap]
    calc ‖ri1E‖ ^ 2 ≤ (Real.sqrt (Matrix.l2CondNumber A) * ‖riE‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = Matrix.l2CondNumber A * ‖riE‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]
  exact ⟨halpha_pos, halpha_le, hbeta_nn, hbeta_le, hd_le_pAp, hd_le_rr⟩

end ParametersAndBounds

/-! ### True-residual stopping test, Algorithm 2 (`testedCgRun`), and range assumption -/

section TestedCgAndRange

/-- Exact true-residual stopping functional `Φ(x) = ‖b - A x‖₂² - (ε0² / 4) ‖x‖₂²`. -/
noncomputable def testedCgPhi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (ε0 : ℝ) (x : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin n))‖ ^ 2 -
    (ε0 ^ 2 / 4) * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2

theorem testedCgPhi_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (ε0 : ℝ) (x : Fin n → ℝ) :
    testedCgPhi A b ε0 x =
      ‖(WithLp.toLp 2 (b - A *ᵥ x) : EuclideanSpace ℝ (Fin n))‖ ^ 2 -
        (ε0 ^ 2 / 4) * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by rfl

/-- Stored floating-point evaluation `Φ̂(x)` of `testedCgPhi` without modifying the CG state. -/
noncomputable def testedCgPhiHat (fl : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (ε0 : ℝ) (x : Fin n → ℝ) : ℝ :=
  let wHat := flSubVecOp fl b (flMulVecOp fl A x)
  fl (flDotOp fl wHat wHat - fl ((ε0 ^ 2 / 4) * flDotOp fl x x))

theorem testedCgPhiHat_def (fl : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (ε0 : ℝ) (x : Fin n → ℝ) :
    testedCgPhiHat fl A b ε0 x =
      fl (flDotOp fl (flSubVecOp fl b (flMulVecOp fl A x))
            (flSubVecOp fl b (flMulVecOp fl A x)) -
          fl ((ε0 ^ 2 / 4) * flDotOp fl x x)) := by rfl

@[simp, grind =] theorem testedCgPhiHat_id {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (ε0 : ℝ) (x : Fin n → ℝ) :
    testedCgPhiHat id A b ε0 x = testedCgPhi A b ε0 x := by
  rw [testedCgPhiHat_def, testedCgPhi_def]
  simp only [id_eq, flMulVecOp_id, flSubVecOp_id, flDotOp_id, norm_toLp_sq_eq_dotProduct_self]

/-- Outcome of running Algorithm 2 up to a step budget:
`returned step x` when `Φ̂_step ≤ -ε0^2 / 256`, `zeroResidual step x` when `r_step = 0` prior to
acceptance, and `running x r p` otherwise. -/
inductive TestedCgOutcome (n : ℕ) where
  | returned (step : ℕ) (x : Fin n → ℝ)
  | zeroResidual (step : ℕ) (x : Fin n → ℝ)
  | running (x r p : Fin n → ℝ)

/-- Auxiliary loop of Algorithm 2 starting at step index `i` from stored state `(x, r, p)`. -/
noncomputable def testedCgRunAux (fl : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (ε0 : ℝ) (i : ℕ) (x r p : Fin n → ℝ) : ℕ → TestedCgOutcome n
  | 0 =>
    if testedCgPhiHat fl A b ε0 x ≤ -(ε0 ^ 2 / 256) then .returned i x
    else if r = 0 then .zeroResidual i x
    else .running x r p
  | k + 1 =>
    if testedCgPhiHat fl A b ε0 x ≤ -(ε0 ^ 2 / 256) then .returned i x
    else if r = 0 then .zeroResidual i x
    else
      let s := hscgStepRaw fl (Equiv.refl (Fin n)) A x r p
      testedCgRunAux fl A b ε0 (i + 1) s.1 s.2.1 s.2.2 k

@[simp, grind =] theorem testedCgRunAux_zero (fl : ℝ → ℝ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (ε0 : ℝ) (i : ℕ) (x r p : Fin n → ℝ) :
    testedCgRunAux fl A b ε0 i x r p 0 =
      if testedCgPhiHat fl A b ε0 x ≤ -(ε0 ^ 2 / 256) then .returned i x
      else if r = 0 then .zeroResidual i x
      else .running x r p := by rfl

@[simp, grind =] theorem testedCgRunAux_succ (fl : ℝ → ℝ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (ε0 : ℝ) (i : ℕ) (x r p : Fin n → ℝ)
    (k : ℕ) :
    testedCgRunAux fl A b ε0 i x r p (k + 1) =
      if testedCgPhiHat fl A b ε0 x ≤ -(ε0 ^ 2 / 256) then .returned i x
      else if r = 0 then .zeroResidual i x
      else
        let s := hscgStepRaw fl (Equiv.refl (Fin n)) A x r p
        testedCgRunAux fl A b ε0 (i + 1) s.1 s.2.1 s.2.2 k := by rfl

/-- Execution of Algorithm 2 (Hestenes–Stiefel CG with a true-residual stopping test) with step
budget `maxSteps`. -/
noncomputable def testedCgRun (fl : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) (ε0 : ℝ) (maxSteps : ℕ) : TestedCgOutcome n :=
  let r0 := hscgInitRes fl (Equiv.refl (Fin n)) A b x0
  testedCgRunAux fl A b ε0 0 x0 r0 r0 maxSteps

theorem testedCgRun_def (fl : ℝ → ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) (ε0 : ℝ) (maxSteps : ℕ) :
    testedCgRun fl A b x0 ε0 maxSteps =
      testedCgRunAux fl A b ε0 0 x0
        (hscgInitRes fl (Equiv.refl (Fin n)) A b x0)
        (hscgInitRes fl (Equiv.refl (Fin n)) A b x0) maxSteps := by rfl

/-- Finite-range and exact-input assumption for the scaled CG calculation:
`ε0`, `ε0^2 / 4`, and `ε0^2 / 256` are represented exactly, `A`, `b`, and `x0` are stored
floating-point values, and every unrounded scalar result with `|z| ≤ H` satisfies
`|fl z - z| ≤ u * |z| + ω` without overflow. -/
def CgRangeAssumption (fl : ℝ → ℝ) (u ω : ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) (ε : ℝ) : Prop :=
  let ε0 := cgDyadicTol ε
  fl ε0 = ε0 ∧
  fl (ε0 ^ 2 / 4) = ε0 ^ 2 / 4 ∧
  fl (ε0 ^ 2 / 256) = ε0 ^ 2 / 256 ∧
  (∀ i j, fl (A i j) = A i j) ∧
  (∀ i, fl (b i) = b i) ∧
  (∀ i, fl (x0 i) = x0 i) ∧
  (∀ z : ℝ, |z| ≤ cgRangeBound A b x0 ε → |fl z - z| ≤ u * |z| + ω)

theorem cgRangeAssumption_def (fl : ℝ → ℝ) (u ω : ℝ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x0 : Fin n → ℝ) (ε : ℝ) :
    CgRangeAssumption fl u ω A b x0 ε =
      (fl (cgDyadicTol ε) = cgDyadicTol ε ∧
        fl (cgDyadicTol ε ^ 2 / 4) = cgDyadicTol ε ^ 2 / 4 ∧
        fl (cgDyadicTol ε ^ 2 / 256) = cgDyadicTol ε ^ 2 / 256 ∧
        (∀ i j, fl (A i j) = A i j) ∧
        (∀ i, fl (b i) = b i) ∧
        (∀ i, fl (x0 i) = x0 i) ∧
        (∀ z : ℝ, |z| ≤ cgRangeBound A b x0 ε → |fl z - z| ≤ u * |z| + ω)) := by rfl

@[simp, grind =] theorem cgRangeAssumption_iff (fl : ℝ → ℝ) (u ω : ℝ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b x0 : Fin n → ℝ) (ε : ℝ) :
    CgRangeAssumption fl u ω A b x0 ε ↔
      (fl (cgDyadicTol ε) = cgDyadicTol ε ∧
        fl (cgDyadicTol ε ^ 2 / 4) = cgDyadicTol ε ^ 2 / 4 ∧
        fl (cgDyadicTol ε ^ 2 / 256) = cgDyadicTol ε ^ 2 / 256 ∧
        (∀ i j, fl (A i j) = A i j) ∧
        (∀ i, fl (b i) = b i) ∧
        (∀ i, fl (x0 i) = x0 i) ∧
        (∀ z : ℝ, |z| ≤ cgRangeBound A b x0 ε → |fl z - z| ≤ u * |z| + ω)) := by rfl

/-- Unbounded-range binary round-to-nearest ties-to-even (`rnBinade p`, `1 ≤ p`) with
`u = unitRoundoff p` and `ω = 0` automatically satisfies `CgRangeAssumption` on precision-`p`
inputs. -/
theorem cgRangeAssumption_rnBinade {p : ℕ} (hp : 1 ≤ p) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b x0 : Fin n → ℝ} (ε : ℝ)
    (hA : ∀ i j, IsBinaryFloat p (A i j))
    (hb : ∀ i, IsBinaryFloat p (b i))
    (hx0 : ∀ i, IsBinaryFloat p (x0 i)) :
    CgRangeAssumption (rnBinade p) (unitRoundoff p) 0 A b x0 ε := by
  rw [cgRangeAssumption_iff]
  set k := ⌊Real.logb 2 ε⌋
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hsq4 : cgDyadicTol ε ^ 2 / 4 = (2 : ℝ) ^ (2 * k - 2) := by
    rw [cgDyadicTol_def, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, pow_two,
      ← zpow_add₀ h2ne, ← two_mul, ← zpow_sub₀ h2ne]
  have hsq256 : cgDyadicTol ε ^ 2 / 256 = (2 : ℝ) ^ (2 * k - 8) := by
    rw [cgDyadicTol_def, show (256 : ℝ) = (2 : ℝ) ^ (8 : ℤ) by norm_num, pow_two,
      ← zpow_add₀ h2ne, ← two_mul, ← zpow_sub₀ h2ne]
  refine ⟨rnBinade_zpow_two hp k, ?_, ?_,
    fun i j ↦ rnBinade_eq_self_of_isBinaryFloat hp (hA i j),
    fun i ↦ rnBinade_eq_self_of_isBinaryFloat hp (hb i),
    fun i ↦ rnBinade_eq_self_of_isBinaryFloat hp (hx0 i), ?_⟩
  · rw [hsq4, rnBinade_zpow_two hp]
  · rw [hsq256, rnBinade_zpow_two hp]
  · intro z _
    rw [add_zero]
    exact (abs_rnBinade_sub_le_half_ulp p z).trans (half_binadeUlp_le_unitRoundoff_mul_abs p z)

end TestedCgAndRange

end Papers.arxiv_2609_08066
