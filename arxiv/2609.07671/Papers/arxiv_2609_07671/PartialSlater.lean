module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.PartialSlater
public import Papers.arxiv_2609_07671.Defs

import Mathlib.Tactic.Positivity

/-!
# Coercive Gradient Combinations and Strict Partial-Slater Dual PEP Certificates

Coercive gradient combinations for fixed-step first-order methods and strict positive-definite
partial-Slater certificates for the compact dual semidefinite Performance Estimation Programs
(PEPs) of `arXiv:2609.07671` under standard Lean axioms:

1. **Coercive gradient combination in real inner product spaces**: `gradDiff`, `stepCombination`,
   `diffCoordEquiv`, `coerciveRowSum`, `coerciveKappa`, `coerciveWeight`, `coerciveHeadWeight`,
   `coerciveForm`, `coerciveForm_ge`, `exists_pos_coercive_combination`, and
   `coerciveForm_ge_sum_norm_sq`.
2. **Matrix representation, Schur complements, and compact dual PEP certificates**:
   `coerciveMultiplier`, `coerciveMatrix`, `posDef_coerciveMatrix`,
   `exists_pos_forall_posDef_smul_add`, `exists_pos_forall_posDef_scalarTopLeftBlock`, and strict
   partial-Slater positive-definiteness certificates `exists_distance_dual_posDef_certificate`,
   `exists_gradient_dual_posDef_certificate`, and `exists_lemni_dual_posDef_certificate` for all
   three performance criteria.

## Main declarations

* `Papers.arxiv_2609_07671.gradDiff`, `Papers.arxiv_2609_07671.stepCombination`,
  `Papers.arxiv_2609_07671.diffCoordEquiv`, `Papers.arxiv_2609_07671.coerciveRowSum`,
  `Papers.arxiv_2609_07671.coerciveKappa`, `Papers.arxiv_2609_07671.coerciveWeight`,
  `Papers.arxiv_2609_07671.coerciveHeadWeight`, `Papers.arxiv_2609_07671.coerciveForm`,
  `Papers.arxiv_2609_07671.coerciveForm_ge`,
  `Papers.arxiv_2609_07671.exists_pos_coercive_combination`,
  `Papers.arxiv_2609_07671.coerciveForm_ge_sum_norm_sq`.
* `Papers.arxiv_2609_07671.coerciveMultiplier`, `Papers.arxiv_2609_07671.coerciveMatrix`,
  `Papers.arxiv_2609_07671.posDef_coerciveMatrix`,
  `Papers.arxiv_2609_07671.exists_pos_forall_posDef_smul_add`,
  `Papers.arxiv_2609_07671.exists_pos_forall_posDef_scalarTopLeftBlock`,
  `Papers.arxiv_2609_07671.distanceDualMultiplier`,
  `Papers.arxiv_2609_07671.exists_distance_dual_posDef_certificate`,
  `Papers.arxiv_2609_07671.gradientDualMultiplier`,
  `Papers.arxiv_2609_07671.exists_gradient_dual_posDef_certificate`,
  `Papers.arxiv_2609_07671.lemniDualMultiplier`,
  `Papers.arxiv_2609_07671.exists_lemni_dual_posDef_certificate`.

## Source correspondence

Formalizes results from `appendix/strong_duality.tex`
(`arXiv:2609.07671`):
* `\label{lem:app-coercive-combination}`, `\label{eq:app-positive-form}`: `gradDiff`,
  `stepCombination`, `diffCoordEquiv`, `coerciveWeight`, `coerciveHeadWeight`, `coerciveForm`,
  `coerciveForm_ge`, `exists_pos_coercive_combination`, `coerciveForm_ge_sum_norm_sq`,
  `posDef_coerciveMatrix`.
* `\label{app:distance-duality}`, `\label{eq:app-distance-slack}`:
  `distanceDualMultiplier`, `exists_distance_dual_posDef_certificate`.
* `\label{app:gradient-duality}`:
  `gradientDualMultiplier`, `exists_gradient_dual_posDef_certificate`.
* `\label{app:lemni-duality}`, `\label{eq:app-lemni-slack}`:
  `lemniDualMultiplier`, `exists_lemni_dual_posDef_certificate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Matrix

/-! ### 1. Coercive gradient combination in real inner product spaces -/

section CoerciveCombination

/-- Difference vector `d_i = g_{i+1} - g_0` for `i : Fin N` and `g : Fin (N + 1) → H`. -/
def gradDiff {N : ℕ} {H : Type*} [AddCommGroup H] (g : Fin (N + 1) → H) (i : Fin N) : H :=
  g i.succ - g 0

theorem gradDiff_def {N : ℕ} {H : Type*} [AddCommGroup H] (g : Fin (N + 1) → H) :
    gradDiff g = fun i ↦ g i.succ - g 0 := by rfl

@[simp, grind =]
theorem gradDiff_apply {N : ℕ} {H : Type*} [AddCommGroup H]
    (g : Fin (N + 1) → H) (i : Fin N) : gradDiff g i = g i.succ - g 0 := by rfl

/-- Strictly causal linear combination `h_i = ∑_{j < i+1} W_{i+1, j} g_j` of previous vectors. -/
def stepCombination {N : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (g : Fin (N + 1) → H) (i : Fin N) : H :=
  ∑ j ∈ Finset.Iio i.succ, W i.succ j • g j

theorem stepCombination_def {N : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (g : Fin (N + 1) → H) :
    stepCombination W g = fun i ↦ ∑ j ∈ Finset.Iio i.succ, W i.succ j • g j := by rfl

@[simp, grind =]
theorem stepCombination_apply {N : ℕ} {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (g : Fin (N + 1) → H) (i : Fin N) :
    stepCombination W g i = ∑ j ∈ Finset.Iio i.succ, W i.succ j • g j := by rfl

/-- Invertible linear change of coordinates `(g_0, …, g_N) ↦ (g_0, g_1 - g_0, …, g_N - g_0)`. -/
def diffCoordEquiv (N : ℕ) (H : Type*) [AddCommGroup H] [Module ℝ H] :
    (Fin (N + 1) → H) ≃ₗ[ℝ] H × (Fin N → H) where
  toFun g := (g 0, gradDiff g)
  map_add' _ _ := Prod.ext rfl (funext fun _ ↦ by
    simp only [Prod.snd_add, Pi.add_apply, gradDiff_apply]; abel)
  map_smul' _ _ := Prod.ext rfl (funext fun _ ↦ by
    simp only [Prod.smul_snd, Pi.smul_apply, gradDiff_apply, RingHom.id_apply, smul_sub])
  invFun p := Fin.cases p.1 (fun i ↦ p.1 + p.2 i)
  left_inv _ := funext fun k ↦ Fin.cases rfl (fun _ ↦ by
    simp only [Fin.cases_succ, gradDiff_apply, add_sub_cancel]) k
  right_inv _ := Prod.ext rfl (funext fun _ ↦ by
    simp only [gradDiff_apply, Fin.cases_succ, Fin.cases_zero, add_sub_cancel_left])

@[simp]
theorem diffCoordEquiv_apply {N : ℕ} {H : Type*} [AddCommGroup H] [Module ℝ H]
    (g : Fin (N + 1) → H) : diffCoordEquiv N H g = (g 0, gradDiff g) := by rfl

@[simp]
theorem diffCoordEquiv_symm_apply_zero {N : ℕ} {H : Type*} [AddCommGroup H] [Module ℝ H]
    (p : H × (Fin N → H)) : (diffCoordEquiv N H).symm p 0 = p.1 := by rfl

@[simp]
theorem diffCoordEquiv_symm_apply_succ {N : ℕ} {H : Type*} [AddCommGroup H] [Module ℝ H]
    (p : H × (Fin N → H)) (i : Fin N) :
    (diffCoordEquiv N H).symm p i.succ = p.1 + p.2 i := by rfl

/-- Strictly subdiagonal row sum `\alpha_i = \sum_{j < i+1} W_{i+1, j}` for `i : Fin N`. -/
def coerciveRowSum {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.Iio i.succ, W i.succ j

theorem coerciveRowSum_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i : Fin N) :
    coerciveRowSum W i = ∑ j ∈ Finset.Iio i.succ, W i.succ j := by rfl

/-- Cauchy–Schwarz row factor `\kappa_i = \alpha_i^2 + \sum_{1 \le j < i+1} W_{i+1, j}^2`. -/
def coerciveKappa {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i : Fin N) : ℝ :=
  coerciveRowSum W i ^ 2 + ∑ j ∈ Finset.Iio i, W i.succ j.succ ^ 2

theorem coerciveKappa_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i : Fin N) :
    coerciveKappa W i =
      coerciveRowSum W i ^ 2 + ∑ j ∈ Finset.Iio i, W i.succ j.succ ^ 2 := by rfl

/-- Every `coerciveKappa W i` is nonnegative. -/
theorem coerciveKappa_nonneg {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (i : Fin N) :
    0 ≤ coerciveKappa W i :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Backward positive weights `c_j = 1 + ∑_{i > j} c_i κ_i` for `j : Fin N`. -/
noncomputable def coerciveWeight {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin N) : ℝ :=
  1 + ∑ i ∈ (Finset.Ioi j).attach, coerciveWeight W i.1 * coerciveKappa W i.1
termination_by N - (j : ℕ)
decreasing_by exact Nat.sub_lt_sub_left j.isLt (Fin.lt_def.mp (Finset.mem_Ioi.mp i.2))

/-- Backward recurrence equation `c_j = 1 + ∑_{i > j} c_i κ_i` for `coerciveWeight`. -/
theorem coerciveWeight_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin N) :
    coerciveWeight W j = 1 + ∑ i ∈ Finset.Ioi j, coerciveWeight W i * coerciveKappa W i := by
  conv_lhs => rw [coerciveWeight]
  exact congrArg (1 + ·)
    (Finset.sum_attach (Finset.Ioi j) (fun i ↦ coerciveWeight W i * coerciveKappa W i))

/-- Every backward weight `coerciveWeight W j` is at least `1`. -/
theorem one_le_coerciveWeight {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin N) :
    1 ≤ coerciveWeight W j := by
  suffices ∀ (k : ℕ) (j : Fin N), N - (j : ℕ) = k → 1 ≤ coerciveWeight W j from this _ j rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j hk; rw [coerciveWeight_def]
    have hnn : 0 ≤ ∑ i ∈ Finset.Ioi j, coerciveWeight W i * coerciveKappa W i :=
      Finset.sum_nonneg fun i hi ↦
        have hlt : N - (i : ℕ) < k :=
          hk ▸ Nat.sub_lt_sub_left j.isLt (Fin.lt_def.mp (Finset.mem_Ioi.mp hi))
        mul_nonneg (zero_le_one.trans (ih _ hlt i rfl)) (coerciveKappa_nonneg W i)
    linarith

/-- Every backward weight `coerciveWeight W j` is strictly positive. -/
theorem coerciveWeight_pos {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j : Fin N) :
    0 < coerciveWeight W j := zero_lt_one.trans_le (one_le_coerciveWeight W j)

/-- Head weight `a = 1 + \frac{1}{2} \sum_i c_i \kappa_i` of the coercive combination. -/
noncomputable def coerciveHeadWeight {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * ∑ i : Fin N, coerciveWeight W i * coerciveKappa W i

theorem coerciveHeadWeight_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    coerciveHeadWeight W =
      1 + (1 / 2 : ℝ) * ∑ i : Fin N, coerciveWeight W i * coerciveKappa W i := by rfl

/-- The head weight `coerciveHeadWeight W` is at least `1`. -/
theorem one_le_coerciveHeadWeight {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    1 ≤ coerciveHeadWeight W := by
  rw [coerciveHeadWeight_def]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (coerciveWeight_pos W i).le (coerciveKappa_nonneg W i)]

/-- The head weight `coerciveHeadWeight W` is strictly positive. -/
theorem coerciveHeadWeight_pos {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    0 < coerciveHeadWeight W := zero_lt_one.trans_le (one_le_coerciveHeadWeight W)

/-- Coercive quadratic form `\mathcal{B}_W(g) = a ‖g_0‖^2 + \sum_i c_i (‖d_i‖^2 + ⟪d_i, h_i⟫)`. -/
noncomputable def coerciveForm {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (g : Fin (N + 1) → H) : ℝ :=
  coerciveHeadWeight W * ‖g 0‖ ^ 2 +
    ∑ i : Fin N, coerciveWeight W i *
      (‖gradDiff g i‖ ^ 2 + inner ℝ (gradDiff g i) (stepCombination W g i))

theorem coerciveForm_def {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (g : Fin (N + 1) → H) :
    coerciveForm W g = coerciveHeadWeight W * ‖g 0‖ ^ 2 +
      ∑ i : Fin N, coerciveWeight W i *
        (‖gradDiff g i‖ ^ 2 + inner ℝ (gradDiff g i) (stepCombination W g i)) := by rfl

@[simp]
theorem coerciveForm_zero {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : coerciveForm W (0 : Fin (N + 1) → H) = 0 := by
  simp [coerciveForm_def, gradDiff_apply]

private theorem sum_Iio_succ {M : Type*} [AddCommMonoid M] {N : ℕ}
    (f : Fin (N + 1) → M) (i : Fin N) :
    ∑ k ∈ Finset.Iio i.succ, f k = f 0 + ∑ j ∈ Finset.Iio i, f j.succ := by
  rw [show Finset.Iio i.succ = Finset.univ.filter (· < i.succ) by ext; simp,
    show Finset.Iio i = Finset.univ.filter (· < i) by ext; simp,
    Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff]

/-- Decomposition `h_i = \alpha_i g_0 + \sum_{j < i} W_{i+1, j+1} d_j`. -/
theorem stepCombination_eq_smul_add_sum {N : ℕ} {H : Type*} [AddCommGroup H] [Module ℝ H]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (g : Fin (N + 1) → H) (i : Fin N) :
    stepCombination W g i =
      coerciveRowSum W i • g 0 + ∑ j ∈ Finset.Iio i, W i.succ j.succ • gradDiff g j := by
  rw [stepCombination_apply, sum_Iio_succ, coerciveRowSum_def, sum_Iio_succ, add_smul,
    Finset.sum_smul, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [gradDiff_apply, smul_sub, add_sub_cancel]

/-- Squared-norm Cauchy–Schwarz bound `‖h_i‖^2 ≤ \kappa_i (‖g_0‖^2 + \sum_{j < i} ‖d_j‖^2)`. -/
theorem norm_stepCombination_sq_le {N : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (g : Fin (N + 1) → H)
    (i : Fin N) :
    ‖stepCombination W g i‖ ^ 2 ≤
      coerciveKappa W i * (‖g 0‖ ^ 2 + ∑ j ∈ Finset.Iio i, ‖gradDiff g j‖ ^ 2) := by
  let u : Fin (N + 1) → ℝ := Fin.cases |coerciveRowSum W i| (fun j ↦ |W i.succ j.succ|)
  let v : Fin (N + 1) → ℝ := Fin.cases ‖g 0‖ (fun j ↦ ‖gradDiff g j‖)
  have hnorm_le : ‖stepCombination W g i‖ ≤ ∑ k ∈ Finset.Iio i.succ, u k * v k := by
    rw [stepCombination_eq_smul_add_sum, sum_Iio_succ]
    simp only [u, v, Fin.cases_zero, Fin.cases_succ]
    refine (norm_add_le _ _).trans (add_le_add (by rw [norm_smul, Real.norm_eq_abs]) ?_)
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Iio i.succ) u v
  have hu : ∑ k ∈ Finset.Iio i.succ, u k ^ 2 = coerciveKappa W i := by
    rw [sum_Iio_succ, coerciveKappa_def]; simp only [u, Fin.cases_zero, Fin.cases_succ, sq_abs]
  have hv : ∑ k ∈ Finset.Iio i.succ, v k ^ 2 =
      ‖g 0‖ ^ 2 + ∑ j ∈ Finset.Iio i, ‖gradDiff g j‖ ^ 2 := by
    rw [sum_Iio_succ]; simp only [v, Fin.cases_zero, Fin.cases_succ]
  exact hsq.trans (by simpa only [hu, hv] using hcs)

/-- **Coercive gradient combination inequality**: in any real inner product space `H`,
`\mathcal{B}_W(g) ≥ ‖g_0‖^2 + \frac{1}{2} \sum_i ‖g_{i+1} - g_0‖^2`. -/
theorem coerciveForm_ge {N : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (g : Fin (N + 1) → H) :
    ‖g 0‖ ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin N, ‖gradDiff g i‖ ^ 2 ≤ coerciveForm W g := by
  have hyoung : ∀ i : Fin N,
      (1 / 2 : ℝ) * ‖gradDiff g i‖ ^ 2 -
        (1 / 2 : ℝ) * coerciveKappa W i *
          (‖g 0‖ ^ 2 + ∑ j ∈ Finset.Iio i, ‖gradDiff g j‖ ^ 2) ≤
      ‖gradDiff g i‖ ^ 2 + inner ℝ (gradDiff g i) (stepCombination W g i) := fun i ↦ by
    have h₁ : 0 ≤ ‖gradDiff g i + stepCombination W g i‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at h₁; linarith [norm_stepCombination_sq_le W g i]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hyoung i) (coerciveWeight_pos W i).le
  have hswap : ∑ i : Fin N, coerciveWeight W i * coerciveKappa W i *
        (∑ j ∈ Finset.Iio i, ‖gradDiff g j‖ ^ 2) =
      ∑ j : Fin N, (∑ i ∈ Finset.Ioi j, coerciveWeight W i * coerciveKappa W i) *
        ‖gradDiff g j‖ ^ 2 := calc
    ∑ i : Fin N, coerciveWeight W i * coerciveKappa W i *
        (∑ j ∈ Finset.Iio i, ‖gradDiff g j‖ ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N,
        if j < i then coerciveWeight W i * coerciveKappa W i * ‖gradDiff g j‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [show Finset.Iio i = Finset.univ.filter (· < i) by ext; simp,
              Finset.mul_sum, Finset.sum_filter]
    _ = ∑ j : Fin N, ∑ i : Fin N,
        if j < i then coerciveWeight W i * coerciveKappa W i * ‖gradDiff g j‖ ^ 2 else 0 :=
          Finset.sum_comm
    _ = ∑ j : Fin N, (∑ i ∈ Finset.Ioi j, coerciveWeight W i * coerciveKappa W i) *
        ‖gradDiff g j‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [show Finset.Ioi j = Finset.univ.filter (j < ·) by ext; simp,
              Finset.sum_mul, Finset.sum_filter]
  have hsplit : ∑ i : Fin N, coerciveWeight W i *
        ((1 / 2 : ℝ) * ‖gradDiff g i‖ ^ 2 -
          (1 / 2 : ℝ) * coerciveKappa W i *
            (‖g 0‖ ^ 2 + ∑ j ∈ Finset.Iio i, ‖gradDiff g j‖ ^ 2)) =
      (1 / 2 : ℝ) * (∑ j : Fin N, coerciveWeight W j * ‖gradDiff g j‖ ^ 2) -
        ((1 / 2 : ℝ) * ∑ i : Fin N, coerciveWeight W i * coerciveKappa W i) * ‖g 0‖ ^ 2 -
        (1 / 2 : ℝ) * ∑ j : Fin N,
          (∑ i ∈ Finset.Ioi j, coerciveWeight W i * coerciveKappa W i) * ‖gradDiff g j‖ ^ 2 := by
    rw [← hswap, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcdiff : (∑ j : Fin N, coerciveWeight W j * ‖gradDiff g j‖ ^ 2) -
      ∑ j : Fin N, (∑ i ∈ Finset.Ioi j, coerciveWeight W i * coerciveKappa W i) *
        ‖gradDiff g j‖ ^ 2 = ∑ j : Fin N, ‖gradDiff g j‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      linear_combination ‖gradDiff g j‖ ^ 2 * coerciveWeight_def W j
  have hcdiff' := congrArg ((1 / 2 : ℝ) * ·) hcdiff
  rw [mul_sub] at hcdiff'
  rw [coerciveForm_def, coerciveHeadWeight_def]; linarith

/-- Existential statement of the coercive combination bound: for every `W`, there exist positive
constants `a > 0` and `c_1, …, c_N > 0` depending only on `W` certifying coercivity. -/
theorem exists_pos_coercive_combination {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    ∃ (a : ℝ) (c : Fin N → ℝ), 0 < a ∧ (∀ i, 0 < c i) ∧
      ∀ g : Fin (N + 1) → H,
        ‖g 0‖ ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin N, ‖gradDiff g i‖ ^ 2 ≤
          a * ‖g 0‖ ^ 2 + ∑ i : Fin N, c i *
            (‖gradDiff g i‖ ^ 2 + inner ℝ (gradDiff g i) (stepCombination W g i)) :=
  ⟨coerciveHeadWeight W, coerciveWeight W, coerciveHeadWeight_pos W, coerciveWeight_pos W,
    coerciveForm_ge W⟩

/-- Explicit norm-square comparison between `(g_0, …, g_N)` and `(g_0, d_1, …, d_N)`:
`∑_k ‖g_k‖^2 ≤ 4 (N + 1) (‖g_0‖^2 + (1/2) ∑_i ‖d_i‖^2)`. -/
theorem sum_norm_sq_le_four_mul_diff_form {N : ℕ} {H : Type*} [SeminormedAddCommGroup H]
    (g : Fin (N + 1) → H) :
    ∑ k : Fin (N + 1), ‖g k‖ ^ 2 ≤
      4 * ((N : ℝ) + 1) * (‖g 0‖ ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin N, ‖gradDiff g i‖ ^ 2) := by
  have hstep : ∀ i : Fin N, ‖g i.succ‖ ^ 2 ≤ 2 * ‖g 0‖ ^ 2 + 2 * ‖gradDiff g i‖ ^ 2 := fun i ↦ by
    have hle : ‖g i.succ‖ ≤ ‖g 0‖ + ‖gradDiff g i‖ := by
      rw [show g i.succ = g 0 + gradDiff g i by simp [gradDiff_apply]]
      exact norm_add_le _ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2, sq_nonneg (‖g 0‖ - ‖gradDiff g i‖)]
  rw [Fin.sum_univ_succ]
  have hsum : ∑ i : Fin N, ‖g i.succ‖ ^ 2 ≤
      (2 * (N : ℝ)) * ‖g 0‖ ^ 2 + 2 * ∑ i : Fin N, ‖gradDiff g i‖ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ hstep i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; ring
  nlinarith [Nat.cast_nonneg (α := ℝ) N, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    sq_nonneg ‖gradDiff g i‖, sq_nonneg ‖g 0‖]

/-- Coercivity of `coerciveForm W` in the original coordinates `(g_0, …, g_N)`:
`(4 (N + 1))⁻¹ ∑_k ‖g_k‖^2 ≤ coerciveForm W g`. -/
theorem coerciveForm_ge_sum_norm_sq {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (g : Fin (N + 1) → H) :
    (1 / (4 * ((N : ℝ) + 1))) * ∑ k : Fin (N + 1), ‖g k‖ ^ 2 ≤ coerciveForm W g := by
  have hpos : 0 < 4 * ((N : ℝ) + 1) := by positivity
  refine ((div_mul_eq_mul_div _ _ _).trans_le ?_).trans (coerciveForm_ge W g)
  rw [one_mul, div_le_iff₀ hpos, mul_comm]; exact sum_norm_sq_le_four_mul_diff_form g

end CoerciveCombination

/-! ### 2. Matrix representation, Schur complements, and compact dual PEP certificates -/

section MatrixAndCertificates

private theorem isSymm_vecMulVec_self {m : Type*} (u : m → ℝ) : (vecMulVec u u).IsSymm := by
  ext i j; simp [vecMulVec_apply, mul_comm]

private theorem vecMulVec_mulVec_eq {m : Type*} [Fintype m] (u v y : m → ℝ) :
    (vecMulVec u v).mulVec y = (dotProduct v y) • u := by
  ext j
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum]
  exact mul_comm _ _

private theorem dotProduct_vecMulVec_mulVec {m : Type*} [Fintype m] (u v x y : m → ℝ) :
    dotProduct x ((vecMulVec u v).mulVec y) = (dotProduct x u) * (dotProduct v y) := by
  rw [vecMulVec_mulVec_eq, dotProduct_smul, smul_eq_mul, mul_comm]

private theorem vecMulVec_stdBasis_mulVec_onesVec {N : ℕ} (k : Fin (N + 1)) :
    (vecMulVec (stdBasis k) (stdBasis k)).mulVec (onesVec (Fin (N + 1))) = stdBasis k := by
  rw [vecMulVec_mulVec_eq, dotProduct_stdBasis_left, onesVec_apply, one_smul]

private theorem stdBasis_nonneg {N : ℕ} (k i : Fin (N + 1)) : 0 ≤ stdBasis k i := by
  by_cases h : i = k <;> simp [h]

private theorem stdBasis_mul_stdBasis_of_ne {N : ℕ} (k : Fin (N + 1)) {i j : Fin (N + 1)}
    (hij : i ≠ j) : stdBasis k i * stdBasis k j = 0 := by
  by_cases hi : i = k
  · subst hi; rw [stdBasis_apply_ne hij.symm, mul_zero]
  · rw [stdBasis_apply_ne hi, zero_mul]

/-- Symmetric dual multiplier block
`\Lambda_0(W) = -a e_0 e_0^\top - \sum_{i=1}^N c_i (e_i - e_0)(e_i - e_0)^\top`. -/
noncomputable def coerciveMultiplier {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  -coerciveHeadWeight W • vecMulVec (stdBasis 0) (stdBasis 0) -
    ∑ i : Fin N, coerciveWeight W i •
      vecMulVec (stdBasis i.succ - stdBasis 0) (stdBasis i.succ - stdBasis 0)

theorem coerciveMultiplier_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    coerciveMultiplier W = -coerciveHeadWeight W • vecMulVec (stdBasis 0) (stdBasis 0) -
      ∑ i : Fin N, coerciveWeight W i •
        vecMulVec (stdBasis i.succ - stdBasis 0) (stdBasis i.succ - stdBasis 0) := by rfl

@[simp]
theorem coerciveMultiplier_apply {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (j k : Fin (N + 1)) :
    coerciveMultiplier W j k = -coerciveHeadWeight W * (stdBasis 0 j * stdBasis 0 k) -
      ∑ i : Fin N, coerciveWeight W i *
        ((stdBasis i.succ j - stdBasis 0 j) * (stdBasis i.succ k - stdBasis 0 k)) := by
  rw [coerciveMultiplier_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply, smul_eq_mul]

/-- `coerciveMultiplier W` is symmetric. -/
theorem coerciveMultiplier_isSymm {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    (coerciveMultiplier W).IsSymm := by
  ext j k; simp only [transpose_apply, coerciveMultiplier_apply]
  exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp]
theorem coerciveMultiplier_transpose {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    (coerciveMultiplier W)ᵀ = coerciveMultiplier W := coerciveMultiplier_isSymm W

/-- All off-diagonal entries of `coerciveMultiplier W` are nonnegative. -/
theorem coerciveMultiplier_offDiag_nonneg {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {j k : Fin (N + 1)} (hjk : j ≠ k) : 0 ≤ coerciveMultiplier W j k := by
  rw [coerciveMultiplier_apply, stdBasis_mul_stdBasis_of_ne 0 hjk, mul_zero, zero_sub,
    neg_nonneg]
  refine Finset.sum_nonpos fun i _ ↦
    mul_nonpos_of_nonneg_of_nonpos (coerciveWeight_pos W i).le ?_
  by_cases hj0 : j = 0
  · subst hj0
    rw [stdBasis_apply_ne (Fin.succ_ne_zero i).symm, stdBasis_apply_same,
      stdBasis_apply_ne hjk.symm, sub_zero]
    linarith [stdBasis_nonneg i.succ k]
  · rw [stdBasis_apply_ne hj0, sub_zero]
    by_cases hji : j = i.succ
    · subst hji
      rw [stdBasis_apply_same, stdBasis_apply_ne hjk.symm, zero_sub, one_mul, neg_nonpos]
      exact stdBasis_nonneg 0 k
    · rw [stdBasis_apply_ne hji, zero_mul]

private theorem sum_mulVec_eq {N : ℕ}
    (f : Fin N → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (z : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, f i).mulVec z = ∑ i : Fin N, (f i).mulVec z := by
  ext k; simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Row-sum identity `coerciveMultiplier W *ᵥ 1 = -a e_0`. -/
theorem coerciveMultiplier_mulVec_onesVec {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    (coerciveMultiplier W).mulVec (onesVec (Fin (N + 1))) =
      -coerciveHeadWeight W • stdBasis 0 := by
  rw [coerciveMultiplier_def, sub_mulVec, smul_mulVec, vecMulVec_stdBasis_mulVec_onesVec,
    sum_mulVec_eq]
  have hzero : ∑ i : Fin N, (coerciveWeight W i •
      vecMulVec (stdBasis i.succ - stdBasis 0) (stdBasis i.succ - stdBasis 0)).mulVec
        (onesVec (Fin (N + 1))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [smul_mulVec, vecMulVec_mulVec_eq, sub_dotProduct, dotProduct_stdBasis_left,
        dotProduct_stdBasis_left, onesVec_apply, onesVec_apply, sub_self, zero_smul, smul_zero]
  rw [hzero, sub_zero]

/-- Column-sum identity `(coerciveMultiplier W)ᵀ *ᵥ 1 = -a e_0`. -/
theorem coerciveMultiplier_transpose_mulVec_onesVec {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    (coerciveMultiplier W)ᵀ.mulVec (onesVec (Fin (N + 1))) =
      -coerciveHeadWeight W • stdBasis 0 := by
  rw [coerciveMultiplier_transpose, coerciveMultiplier_mulVec_onesVec]

/-- Symmetric matrix `-\mathrm{sym}(\Lambda_0(W)^\top W)` representing `\mathcal{B}_W`. -/
noncomputable def coerciveMatrix {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := -symMatrix ((coerciveMultiplier W)ᵀ * W)

theorem coerciveMatrix_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    coerciveMatrix W = -symMatrix ((coerciveMultiplier W)ᵀ * W) := by rfl

/-- `coerciveMatrix W` is symmetric. -/
theorem coerciveMatrix_isSymm {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    (coerciveMatrix W).IsSymm := (symMatrix_isSymm _).neg

private theorem mulVec_apply_zero_of_isUnitLowerTriangular {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular)
    (x : Fin (N + 1) → ℝ) : (W.mulVec x) 0 = x 0 := by
  rw [mulVec, dotProduct, Fin.sum_univ_succ, hW.apply_diag 0, one_mul]
  have hzero : ∑ i : Fin N, W 0 i.succ * x i.succ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hW.apply_of_lt (Fin.succ_pos i), zero_mul]
  rw [hzero, add_zero]

private theorem mulVec_apply_succ_of_isUnitLowerTriangular {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular)
    (x : Fin (N + 1) → ℝ) (i : Fin N) :
    (W.mulVec x) i.succ = x i.succ + stepCombination W x i := by
  rw [mulVec, dotProduct, stepCombination_apply]
  have hsplit : (Finset.univ : Finset (Fin (N + 1))) =
      Finset.Iio i.succ ∪ insert i.succ (Finset.Ioi i.succ) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_insert,
      Finset.mem_Ioi, true_iff]; exact lt_trichotomy k i.succ
  have hdisj : Disjoint (Finset.Iio i.succ) (insert i.succ (Finset.Ioi i.succ)) := by
    rw [Finset.disjoint_left]; intro k hk₁ hk₂
    rcases Finset.mem_insert.mp hk₂ with rfl | hk₃
    · exact lt_irrefl _ (Finset.mem_Iio.mp hk₁)
    · exact lt_asymm (Finset.mem_Iio.mp hk₁) (Finset.mem_Ioi.mp hk₃)
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp), hW.apply_diag i.succ, one_mul]
  have hgt : ∑ k ∈ Finset.Ioi i.succ, W i.succ k * x k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hW.apply_of_lt (Finset.mem_Ioi.mp hk), zero_mul]
  rw [hgt, add_zero, add_comm]; rfl

/-- When `W` is unit lower triangular, the quadratic form of `coerciveMatrix W` on `ℝ^{N+1}`
equals `coerciveForm W x`. -/
theorem dotProduct_coerciveMatrix_mulVec {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular)
    (x : Fin (N + 1) → ℝ) :
    dotProduct x ((coerciveMatrix W).mulVec x) = coerciveForm W x := by
  rw [coerciveMatrix_def, neg_mulVec, dotProduct_neg, dotProduct_symMatrix_mulVec,
    coerciveMultiplier_transpose, ← mulVec_mulVec]
  have hy0 : (W.mulVec x) 0 = x 0 := mulVec_apply_zero_of_isUnitLowerTriangular hW x
  have hysucc : ∀ i : Fin N,
      (W.mulVec x) i.succ - (W.mulVec x) 0 = gradDiff x i + stepCombination W x i := fun i ↦ by
    rw [hy0, mulVec_apply_succ_of_isUnitLowerTriangular hW x i, gradDiff_apply]; ring
  rw [coerciveMultiplier_def, sub_mulVec, dotProduct_sub, neg_sub]
  have hhead : dotProduct x
        ((-coerciveHeadWeight W • vecMulVec (stdBasis 0) (stdBasis 0)).mulVec (W.mulVec x)) =
      -(coerciveHeadWeight W * ‖x 0‖ ^ 2) := by
    rw [neg_smul, neg_mulVec, smul_mulVec, dotProduct_neg, dotProduct_smul,
      dotProduct_vecMulVec_mulVec, dotProduct_stdBasis_right, dotProduct_stdBasis_left, hy0]
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring
  rw [sum_mulVec_eq, dotProduct_sum, hhead, coerciveForm_def]
  have hbody : ∑ i : Fin N, dotProduct x ((coerciveWeight W i •
        vecMulVec (stdBasis i.succ - stdBasis 0) (stdBasis i.succ - stdBasis 0)).mulVec
          (W.mulVec x)) =
      ∑ i : Fin N, coerciveWeight W i *
        (‖gradDiff x i‖ ^ 2 + inner ℝ (gradDiff x i) (stepCombination W x i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_mulVec, dotProduct_smul, dotProduct_vecMulVec_mulVec, dotProduct_sub,
        sub_dotProduct, dotProduct_stdBasis_right, dotProduct_stdBasis_right,
        dotProduct_stdBasis_left, dotProduct_stdBasis_left, hysucc i]
      simp only [smul_eq_mul, gradDiff_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply,
        conj_trivial]; ring
  rw [hbody]; ring

/-- For any unit lower triangular `W`, `coerciveMatrix W` is strictly positive definite. -/
theorem posDef_coerciveMatrix {N : ℕ} {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hW : W.IsUnitLowerTriangular) : (coerciveMatrix W).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (coerciveMatrix_isSymm W)) fun x hx ↦ ?_
  rw [star_trivial, dotProduct_coerciveMatrix_mulVec hW]
  have hex : ∃ k : Fin (N + 1), x k ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨k₀, hk₀⟩ := hex
  have hsum_pos : 0 < ∑ k : Fin (N + 1), ‖x k‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos (norm_pos_iff.mpr hk₀)⟩
  exact (mul_pos (by positivity) hsum_pos).trans_le (coerciveForm_ge_sum_norm_sq W x)

/-- Scaling a positive definite matrix `M` dominates any symmetric matrix perturbation `P`:
there exists `t₀ > 0` such that `(t • M + P).PosDef` holds for every `t ≥ t₀`. -/
theorem exists_pos_forall_posDef_smul_add {m : Type*} [Finite m]
    {M P : Matrix m m ℝ} (hM : M.PosDef) (hP : P.IsSymm) :
    ∃ t₀ > 0, ∀ t : ℝ, t₀ ≤ t → (t • M + P).PosDef := by
  cases nonempty_fintype m
  let S : SymmFrobenius m := SymmFrobenius.ofIsSymm M (isHermitian_iff_isSymm.mp hM.isHermitian)
  let Q : SymmFrobenius m := SymmFrobenius.ofIsSymm P hP
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior S
    (ProperCone.mem_interior_psdCone_iff.mpr hM)
  let t₀ : ℝ := 2 * (‖Q‖ + 1) / r
  have ht₀_pos : 0 < t₀ := by positivity
  refine ⟨t₀, ht₀_pos, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht₀_pos.trans_le ht
  have hball : S + t⁻¹ • Q ∈ Metric.ball S r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_lt_iff₀ ht_pos]
    have htr : 2 * (‖Q‖ + 1) ≤ t * r := by
      have hm := mul_le_mul_of_nonneg_right ht hr_pos.le
      rwa [div_mul_cancel₀ _ hr_pos.ne'] at hm
    linarith [norm_nonneg Q]
  have hpd := (ProperCone.mem_interior_psdCone_iff.mp (hr_sub hball)).smul ht_pos
  simpa only [S, Q, map_add, map_smul, SymmFrobenius.toMatrix_ofIsSymm, smul_add,
    smul_inv_smul₀ ht_pos.ne'] using hpd

/-- Schur-complement positive definiteness for a top-left scalar border: when `D.PosDef`, there
exists `R₀ > 0` such that `(scalarTopLeftBlock (R / 2) b D).PosDef` holds for every `R ≥ R₀`. -/
theorem exists_pos_forall_posDef_scalarTopLeftBlock {m : Type*} [Finite m]
    (b : m → ℝ) {D : Matrix m m ℝ} (hD : D.PosDef) :
    ∃ R₀ > 0, ∀ R : ℝ, R₀ ≤ R → (scalarTopLeftBlock (R / 2) b D).PosDef := by
  classical
  cases nonempty_fintype m
  have hDsymm : D.IsSymm := isHermitian_iff_isSymm.mp hD.isHermitian
  have hDdet : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD.isUnit
  let q : m → ℝ := D⁻¹.mulVec b
  have hDq : D.mulVec q = b := by rw [mulVec_mulVec, mul_nonsing_inv D hDdet, one_mulVec]
  let B : ℝ := dotProduct b q
  let R₀ : ℝ := max 1 (2 * |B| + 2)
  refine ⟨R₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun R hR ↦ ?_⟩
  have hB_lt : B < R / 2 := by linarith [(le_max_right 1 (2 * |B| + 2)).trans hR, le_abs_self B]
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_scalarTopLeftBlock_iff.mpr hDsymm)) fun w hw ↦ ?_
  rw [star_trivial]
  set α : ℝ := w (.inl ())
  set x : m → ℝ := fun i ↦ w (.inr i)
  have hqx : dotProduct q (D.mulVec x) = dotProduct b x := by
    rw [dotProduct_mulVec, ← hDsymm.eq, vecMul_transpose, hDq]
  have hrhs : dotProduct (x + α • q) (D.mulVec (x + α • q)) + (R / 2 - B) * α ^ 2 =
      (R / 2) * α ^ 2 + 2 * α * dotProduct b x + dotProduct x (D.mulVec x) := by
    rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, hqx, hDq, dotProduct_comm x b,
      dotProduct_comm q b]
    simp only [smul_eq_mul, B]; ring
  have hlhs : dotProduct w ((scalarTopLeftBlock (R / 2) b D).mulVec w) =
      (R / 2) * α ^ 2 + 2 * α * dotProduct b x + dotProduct x (D.mulVec x) := by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, scalarTopLeftBlock_inl_inl,
      scalarTopLeftBlock_inl_inr, scalarTopLeftBlock_inr_inl, scalarTopLeftBlock_inr_inr]
    change α * ((R / 2) * α + ∑ i : m, b i * x i) +
      ∑ i : m, x i * (b i * α + ∑ j : m, D i j * x j) =
      (R / 2) * α ^ 2 + 2 * α * (∑ i : m, b i * x i) + ∑ i : m, x i * ∑ j : m, D i j * x j
    have hbx : ∑ i : m, x i * (b i * α + ∑ j : m, D i j * x j) =
        α * (∑ i : m, b i * x i) + ∑ i : m, x i * ∑ j : m, D i j * x j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hbx]; ring
  rw [hlhs, ← hrhs]
  by_cases hα : α = 0
  · have hx : x ≠ 0 := fun hx0 ↦ hw <| funext fun k ↦ match k with
      | .inl () => hα
      | .inr i => congrFun hx0 i
    rw [hα, zero_smul, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    simpa only [star_trivial] using hD.dotProduct_mulVec_pos hx
  · have h₁ : 0 ≤ dotProduct (x + α • q) (D.mulVec (x + α • q)) := by
      simpa only [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg (x + α • q)
    linarith [mul_pos (sub_pos.mpr hB_lt) (sq_pos_of_ne_zero hα)]

/-- Multiplier family `\Lambda_t = t \Lambda_0(W) - e_N e_N^\top` for the
distance-to-suboptimality compact dual PEP. -/
noncomputable def distanceDualMultiplier {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  t • coerciveMultiplier W - vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))

theorem distanceDualMultiplier_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (t : ℝ) :
    distanceDualMultiplier W t =
      t • coerciveMultiplier W -
        vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)) := by rfl

/-- Strict partial-Slater dual certificate for the distance-to-suboptimality compact dual PEP. -/
theorem exists_distance_dual_posDef_certificate {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    ∃ t > 0, ∃ R > 0,
      let Λ := distanceDualMultiplier W t
      (∀ i j, i ≠ j → 0 ≤ Λ i j) ∧
      (∀ i, (Λᵀ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
      (∀ i, (Λ.mulVec (onesVec (Fin (N + 1)))) i ≤ -stdBasis (Fin.last N) i) ∧
      (scalarTopLeftBlock (R / 2) ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosDef := by
  let eN : Fin (N + 1) → ℝ := stdBasis (Fin.last N)
  let P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    symMatrix (vecMulVec eN eN * W) - (1 / 2 : ℝ) • vecMulVec eN eN
  have hPsymm : P.IsSymm := (symMatrix_isSymm _).sub ((isSymm_vecMulVec_self eN).smul _)
  obtain ⟨t, ht, hD_pd⟩ := exists_pos_forall_posDef_smul_add (posDef_coerciveMatrix hW) hPsymm
  have hΛ_symm : (distanceDualMultiplier W t)ᵀ = distanceDualMultiplier W t :=
    ((coerciveMultiplier_isSymm W).smul t).sub (isSymm_vecMulVec_self eN)
  have hD_eq : -symMatrix ((distanceDualMultiplier W t)ᵀ * W) - (1 / 2 : ℝ) • vecMulVec eN eN =
      t • coerciveMatrix W + P := by
    rw [hΛ_symm, distanceDualMultiplier_def, sub_mul, smul_mul_assoc]; ext i j
    simp only [coerciveMatrix_def, coerciveMultiplier_transpose, P, eN, Matrix.sub_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, symMatrix_apply, smul_eq_mul]; ring
  have hblock_pd :
      (-symMatrix ((distanceDualMultiplier W t)ᵀ * W) - (1 / 2 : ℝ) • vecMulVec eN eN).PosDef :=
    hD_eq ▸ hD_pd t le_rfl
  obtain ⟨R, hR, hR_pd⟩ := exists_pos_forall_posDef_scalarTopLeftBlock
    ((1 / 2 : ℝ) • ((distanceDualMultiplier W t)ᵀ.mulVec (onesVec (Fin (N + 1))))) hblock_pd
  have hrow : (distanceDualMultiplier W t).mulVec (onesVec (Fin (N + 1))) =
      -(t * coerciveHeadWeight W) • stdBasis 0 - eN := by
    rw [distanceDualMultiplier_def, sub_mulVec, smul_mulVec, coerciveMultiplier_mulVec_onesVec,
      vecMulVec_stdBasis_mulVec_onesVec]
    ext i; simp only [eN, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨t, ht, R, hR, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, hR_pd R le_rfl⟩
  · rw [distanceDualMultiplier_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, stdBasis_mul_stdBasis_of_ne (Fin.last N) hij, sub_zero]
    exact mul_nonneg ht.le (coerciveMultiplier_offDiag_nonneg W hij)
  · rw [hΛ_symm, hrow]; simp only [eN, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_nonneg (mul_nonneg ht.le (coerciveHeadWeight_pos W).le) (stdBasis_nonneg 0 i),
      stdBasis_nonneg (Fin.last N) i]
  · rw [hrow]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eN]
    linarith [mul_nonneg (mul_nonneg ht.le (coerciveHeadWeight_pos W).le) (stdBasis_nonneg 0 i)]

/-- Multiplier family `\Lambda_t = t \Lambda_0(W) - t a e_0 e_0^\top` for the
suboptimality-to-gradient compact dual PEP. -/
noncomputable def gradientDualMultiplier {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  t • coerciveMultiplier W - (t * coerciveHeadWeight W) • vecMulVec (stdBasis 0) (stdBasis 0)

theorem gradientDualMultiplier_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (t : ℝ) :
    gradientDualMultiplier W t = t • coerciveMultiplier W -
      (t * coerciveHeadWeight W) • vecMulVec (stdBasis 0) (stdBasis 0) := by rfl

/-- Strict partial-Slater dual certificate for the suboptimality-to-gradient compact dual PEP. -/
theorem exists_gradient_dual_posDef_certificate {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    ∃ t > 0,
      let R := 2 * t * coerciveHeadWeight W
      let Λ := gradientDualMultiplier W t
      0 < R ∧ (∀ i j, i ≠ j → 0 ≤ Λ i j) ∧
      (∀ i, (Λ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
      Λᵀ.mulVec (onesVec (Fin (N + 1))) = -R • stdBasis 0 ∧
      (-symMatrix (Λᵀ * W) - (R / 2) • vecMulVec (stdBasis 0) (stdBasis 0) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))).PosDef := by
  let e0 : Fin (N + 1) → ℝ := stdBasis 0
  let eN : Fin (N + 1) → ℝ := stdBasis (Fin.last N)
  let P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := (-(1 / 2 : ℝ)) • vecMulVec eN eN
  have hPsymm : P.IsSymm := (isSymm_vecMulVec_self eN).smul _
  obtain ⟨t, ht, hD_pd⟩ := exists_pos_forall_posDef_smul_add (posDef_coerciveMatrix hW) hPsymm
  let R : ℝ := 2 * t * coerciveHeadWeight W
  have hR_pos : 0 < R := mul_pos (mul_pos zero_lt_two ht) (coerciveHeadWeight_pos W)
  have he0W : vecMulVec e0 e0 * W = vecMulVec e0 e0 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have htail : ∑ k : Fin N, vecMulVec e0 e0 i k.succ * W k.succ j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [vecMulVec_apply, e0]
    rw [htail, add_zero]; dsimp [e0]
    rw [vecMulVec_apply, stdBasis_apply_same, mul_one, vecMulVec_apply]
    by_cases hj : j = 0
    · subst hj; simp [hW.apply_diag 0]
    · simp [hW.apply_of_lt (Fin.pos_iff_ne_zero.mpr hj), stdBasis_apply_ne hj]
  have hΛ_symm : (gradientDualMultiplier W t)ᵀ = gradientDualMultiplier W t :=
    ((coerciveMultiplier_isSymm W).smul t).sub ((isSymm_vecMulVec_self e0).smul _)
  have hD_eq : -symMatrix ((gradientDualMultiplier W t)ᵀ * W) -
      (R / 2) • vecMulVec e0 e0 - (1 / 2 : ℝ) • vecMulVec eN eN =
        t • coerciveMatrix W + P := by
    rw [hΛ_symm, gradientDualMultiplier_def, sub_mul, smul_mul_assoc, smul_mul_assoc, he0W]
    ext i j
    simp only [coerciveMatrix_def, coerciveMultiplier_transpose, R, P, e0, eN, Matrix.sub_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, symMatrix_apply, vecMulVec_apply,
      smul_eq_mul]; ring
  have hrow : (gradientDualMultiplier W t).mulVec (onesVec (Fin (N + 1))) = -R • e0 := by
    rw [gradientDualMultiplier_def, sub_mulVec, smul_mulVec, coerciveMultiplier_mulVec_onesVec,
      smul_mulVec, vecMulVec_stdBasis_mulVec_onesVec]
    ext i; simp only [R, e0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨t, ht, hR_pos, fun i j hij ↦ ?_, fun i ↦ ?_, hΛ_symm.symm ▸ hrow ▸ rfl,
    hD_eq ▸ hD_pd t le_rfl⟩
  · rw [gradientDualMultiplier_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, vecMulVec_apply, stdBasis_mul_stdBasis_of_ne 0 hij, mul_zero,
      sub_zero]
    exact mul_nonneg ht.le (coerciveMultiplier_offDiag_nonneg W hij)
  · rw [hrow]; simp only [e0, Pi.smul_apply, smul_eq_mul]
    linarith [mul_nonneg hR_pos.le (stdBasis_nonneg 0 i)]

/-- Multiplier family `\Lambda_t = t \Lambda_0(W)` for the distance-to-gradient compact dual PEP. -/
noncomputable def lemniDualMultiplier {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := t • coerciveMultiplier W

theorem lemniDualMultiplier_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (t : ℝ) :
    lemniDualMultiplier W t = t • coerciveMultiplier W := by rfl

/-- Strict partial-Slater dual certificate for the distance-to-gradient compact dual PEP. -/
theorem exists_lemni_dual_posDef_certificate {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    ∃ t > 0, ∃ R > 0,
      let Λ := lemniDualMultiplier W t
      (∀ i j, i ≠ j → 0 ≤ Λ i j) ∧
      (∀ i, (Λᵀ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
      (∀ i, (Λ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0) ∧
      (scalarTopLeftBlock (R / 2) ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))).PosDef := by
  let eN : Fin (N + 1) → ℝ := stdBasis (Fin.last N)
  let P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := (-(1 / 2 : ℝ)) • vecMulVec eN eN
  have hPsymm : P.IsSymm := (isSymm_vecMulVec_self eN).smul _
  obtain ⟨t, ht, hD_pd⟩ := exists_pos_forall_posDef_smul_add (posDef_coerciveMatrix hW) hPsymm
  have hΛ_symm : (lemniDualMultiplier W t)ᵀ = lemniDualMultiplier W t := by
    rw [lemniDualMultiplier_def, transpose_smul, coerciveMultiplier_transpose]
  have hD_eq : -symMatrix ((lemniDualMultiplier W t)ᵀ * W) - (1 / 2 : ℝ) • vecMulVec eN eN =
      t • coerciveMatrix W + P := by
    rw [lemniDualMultiplier_def, transpose_smul, smul_mul_assoc]; ext i j
    simp only [coerciveMatrix_def, P, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, symMatrix_apply, smul_eq_mul]; ring
  have hblock_pd :
      (-symMatrix ((lemniDualMultiplier W t)ᵀ * W) - (1 / 2 : ℝ) • vecMulVec eN eN).PosDef :=
    hD_eq ▸ hD_pd t le_rfl
  obtain ⟨R, hR, hR_pd⟩ := exists_pos_forall_posDef_scalarTopLeftBlock
    ((1 / 2 : ℝ) • ((lemniDualMultiplier W t)ᵀ.mulVec (onesVec (Fin (N + 1))))) hblock_pd
  have hrow : (lemniDualMultiplier W t).mulVec (onesVec (Fin (N + 1))) =
      -(t * coerciveHeadWeight W) • stdBasis 0 := by
    rw [lemniDualMultiplier_def, smul_mulVec, coerciveMultiplier_mulVec_onesVec]
    ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hrow_le : ∀ i, ((lemniDualMultiplier W t).mulVec (onesVec (Fin (N + 1)))) i ≤ 0 :=
    fun i ↦ by
      rw [hrow]; simp only [Pi.smul_apply, smul_eq_mul]
      linarith [mul_nonneg (mul_nonneg ht.le (coerciveHeadWeight_pos W).le) (stdBasis_nonneg 0 i)]
  refine ⟨t, ht, R, hR, fun i j hij ↦ ?_, fun i ↦ hΛ_symm.symm ▸ hrow_le i, hrow_le,
    hR_pd R le_rfl⟩
  rw [lemniDualMultiplier_def, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg ht.le (coerciveMultiplier_offDiag_nonneg W hij)

end MatrixAndCertificates

end Papers.arxiv_2609_07671
