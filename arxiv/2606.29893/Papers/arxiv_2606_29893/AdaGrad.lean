module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matia Bojović, Saverio Salzo, and
   Massimiliano Pontil, "AdaGrad does not adapt to Hölder-smoothness for composite objectives",
   arXiv:2606.29893 (v1), https://arxiv.org/abs/2606.29893. Original paper copyright (c) 2026
   Matia Bojović, Saverio Salzo, and Massimiliano Pontil, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# One-Dimensional Composite AdaGrad, Gradient Mapping, and AdaGrad-Diff

Formalization of the scalar composite AdaGrad recursion, closed-form proximal evaluation on
affine regularizers, and the alternative accumulator analyses (gradient-mapping accumulation and
successive gradient-difference accumulation).

## Main declarations

- **Affine proximal evaluations and unscaled proximal witness**:
  `Papers.arxiv_2606_29893.proximalMap_affine_coe`, `Papers.arxiv_2606_29893.proximalMap_id_coe`,
  `Papers.arxiv_2606_29893.isMinOn_unscaled_prox_linear_id`,
  `Papers.arxiv_2606_29893.unscaled_prox_linear_id_ne_sub`.
- **Scalar composite AdaGrad weights, stepsizes, and iterates**:
  `Papers.arxiv_2606_29893.adaGradWeight`, `Papers.arxiv_2606_29893.adaGradWeight_def`,
  `Papers.arxiv_2606_29893.adaGradWeight_nonneg`,
  `Papers.arxiv_2606_29893.adaGradWeight_pos_of_pos`,
  `Papers.arxiv_2606_29893.adaGradWeight_pos_of_abs_deriv_pos`,
  `Papers.arxiv_2606_29893.adaGradWeight_mono`,
  `Papers.arxiv_2606_29893.adaGradWeight_ge_of_abs_deriv_ge`,
  `Papers.arxiv_2606_29893.adaGradWeight_le_of_abs_deriv_le`,
  `Papers.arxiv_2606_29893.adaGradStepSize`, `Papers.arxiv_2606_29893.adaGradStepSize_def`,
  `Papers.arxiv_2606_29893.adaGradStepSize_nonneg`, `Papers.arxiv_2606_29893.adaGradStepSize_pos`,
  `Papers.arxiv_2606_29893.adaGradStepSize_antitone`,
  `Papers.arxiv_2606_29893.adaGradIter`, `Papers.arxiv_2606_29893.adaGradIter_def`,
  `Papers.arxiv_2606_29893.adaGradIter_zero`, `Papers.arxiv_2606_29893.adaGradIter_succ`,
  `Papers.arxiv_2606_29893.adaGradIter_succ_eq_proximalMap`,
  `Papers.arxiv_2606_29893.adaGradIter_succ_linear_id`.
- **Gradient mapping and stationary-trajectory contrast**:
  `Papers.arxiv_2606_29893.gradMapping_real_eq`,
  `Papers.arxiv_2606_29893.gradMapping_eq_zero_iff_forall_erealCompositeObj_le`,
  `Papers.arxiv_2606_29893.stationary_gradMapping_sum_eq_zero_and_adaGradWeight_eq`,
  `Papers.arxiv_2606_29893.stationary_gradMapping_contrast`.
- **Successive gradient-difference accumulator (`AdaGrad-Diff`)**:
  `Papers.arxiv_2606_29893.adaGradDiffTerm`, `Papers.arxiv_2606_29893.adaGradDiffTerm_def`,
  `Papers.arxiv_2606_29893.adaGradDiffTerm_zero`, `Papers.arxiv_2606_29893.adaGradDiffTerm_succ`,
  `Papers.arxiv_2606_29893.adaGradDiffWeight`, `Papers.arxiv_2606_29893.adaGradDiffWeight_def`,
  `Papers.arxiv_2606_29893.adaGradDiffWeight_nonneg`,
  `Papers.arxiv_2606_29893.adaGradDiffWeight_mono`,
  `Papers.arxiv_2606_29893.adaGradDiffWeight_le_of_lipschitz`,
  `Papers.arxiv_2606_29893.adaGradDiffWeight_bddAbove_of_summable`,
  `Papers.arxiv_2606_29893.adaGradDiffWeight_le_of_holder`,
  `Papers.arxiv_2606_29893.exists_adaGradDiffWeight_le_mul_rpow_of_holder`,
  `Papers.arxiv_2606_29893.exists_adaGradDiffWeight_le_mul_rpow_of_summable`.

## Source correspondence

Read against `adagrad_holder.tex` (`arXiv:2606.29893v1`):

- Section 1 (Eq. (2), `lines 115–127`, `159–163`):
  `Papers.arxiv_2606_29893.adaGradWeight`, `Papers.arxiv_2606_29893.adaGradStepSize`,
  `Papers.arxiv_2606_29893.adaGradIter`, `Papers.arxiv_2606_29893.adaGradIter_succ_eq_proximalMap`,
  `Papers.arxiv_2606_29893.isMinOn_unscaled_prox_linear_id`.
- Section 3 (`lines 364–398`): `Papers.arxiv_2606_29893.proximalMap_id_coe`,
  `Papers.arxiv_2606_29893.adaGradIter_succ_linear_id`,
  `Papers.arxiv_2606_29893.adaGradWeight_ge_of_abs_deriv_ge`,
  `Papers.arxiv_2606_29893.adaGradWeight_le_of_abs_deriv_le`.
- Section 4 (`lines 687–741`):
  `Papers.arxiv_2606_29893.gradMapping_real_eq`,
  `Papers.arxiv_2606_29893.gradMapping_eq_zero_iff_forall_erealCompositeObj_le`,
  `Papers.arxiv_2606_29893.stationary_gradMapping_contrast`,
  `Papers.arxiv_2606_29893.adaGradDiffTerm`, `Papers.arxiv_2606_29893.adaGradDiffWeight`,
  `Papers.arxiv_2606_29893.adaGradDiffWeight_le_of_lipschitz`,
  `Papers.arxiv_2606_29893.adaGradDiffWeight_bddAbove_of_summable`,
  `Papers.arxiv_2606_29893.adaGradDiffWeight_le_of_holder`,
  `Papers.arxiv_2606_29893.exists_adaGradDiffWeight_le_mul_rpow_of_holder`,
  `Papers.arxiv_2606_29893.exists_adaGradDiffWeight_le_mul_rpow_of_summable`.
-/

@[expose] public section

noncomputable section

open Set BigOperators
open scoped NNReal

namespace Papers.arxiv_2606_29893

/-! ### Proximal operators of affine functionals and unscaled penalty comparison -/

section ProximalAffine

/-- Explicit evaluation of `TauCeti.proximalMap` on the extended-real coercion of an affine
function `y ↦ a * y + b` on `ℝ`: `prox_{γ (a·+b)}(v) = v - γ * a`. -/
theorem proximalMap_affine_coe (a b : ℝ) (γ : ℝ≥0) (v : ℝ) :
    TauCeti.proximalMap (fun y : ℝ ↦ ((a * y + b : ℝ) : EReal)) γ v = v - (γ : ℝ) * a := by
  let φ : ℝ → EReal := fun y ↦ ((a * y + b : ℝ) : EReal)
  rcases eq_or_ne γ 0 with rfl | hγ_ne
  · rw [NNReal.coe_zero, zero_mul, sub_zero]
    rw [← TauCeti.proxGradStep_zero_grad φ 0 v]
    exact TauCeti.proxGradStep_zero_step 0 (fun y ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  · have hγ : 0 < γ := pos_iff_ne_zero.2 hγ_ne
    have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe _
    have hlsc : LowerSemicontinuous φ :=
      (continuous_coe_real_ereal.comp
        ((continuous_const.mul continuous_id).add continuous_const)).lowerSemicontinuous
    have haff : ConvexOn ℝ univ (fun y : ℝ ↦ a * y + b) := by
      refine ⟨convex_univ, fun x _ y _ t s _ _ hts ↦ ?_⟩
      simp only [smul_eq_mul]
      refine le_of_eq ?_
      calc a * (t * x + s * y) + b
          = a * (t * x + s * y) + (t + s) * b := by rw [hts, one_mul]
        _ = t * (a * x + b) + s * (a * y + b) := by ring
    have hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} := by
      have hepi := convexOn_iff_convex_epigraph.1 haff
      simpa only [φ, mem_univ, true_and, EReal.coe_le_coe_iff] using hepi
    refine ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hγ).2 ?_).symm
    refine (TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hγ).2 ?_
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x'
    have hstep : (γ : ℝ)⁻¹ • (v - (v - (γ : ℝ) * a)) = a := by
      rw [smul_eq_mul, sub_sub_cancel, inv_mul_cancel_left₀ (NNReal.coe_pos.2 hγ).ne']
    rw [hstep]
    simp [innerₗ_apply_apply]
    linarith

/-- Explicit evaluation of `TauCeti.proximalMap` on the identity regularizer `y ↦ (y : EReal)`:
`prox_{γ id}(v) = v - γ`. -/
theorem proximalMap_id_coe (γ : ℝ≥0) (v : ℝ) :
    TauCeti.proximalMap (fun y : ℝ ↦ (y : EReal)) γ v = v - (γ : ℝ) := by
  simpa only [one_mul, add_zero, mul_one] using proximalMap_affine_coe 1 0 γ v

/-- For `α > 0`, the unscaled quadratic penalty `y ↦ y + α * (y - x) ^ 2` attains its unique
global minimum on `ℝ` at `x - 1 / (2 * α)`. -/
theorem isMinOn_unscaled_prox_linear_id {α : ℝ} (hα : 0 < α) (x : ℝ) :
    IsMinOn (fun y : ℝ ↦ y + α * (y - x) ^ 2) univ (x - 1 / (2 * α)) ∧
      ∀ y : ℝ, IsMinOn (fun z : ℝ ↦ z + α * (z - x) ^ 2) univ y → y = x - 1 / (2 * α) := by
  have hid : ∀ y : ℝ, y + α * (y - x) ^ 2 =
      (x - 1 / (4 * α)) + α * (y - (x - 1 / (2 * α))) ^ 2 := fun y ↦ by
    field_simp [hα.ne']
    ring
  have hmin : IsMinOn (fun y : ℝ ↦ y + α * (y - x) ^ 2) univ (x - 1 / (2 * α)) := by
    rw [isMinOn_univ_iff]
    intro y
    rw [hid y, hid (x - 1 / (2 * α)), sub_self, zero_pow two_ne_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hα.le (sq_nonneg _))
  refine ⟨hmin, fun y hy ↦ ?_⟩
  have hle : y + α * (y - x) ^ 2 ≤ (x - 1 / (2 * α)) + α * ((x - 1 / (2 * α)) - x) ^ 2 :=
    hy (mem_univ (x - 1 / (2 * α)))
  rw [hid y, hid (x - 1 / (2 * α)), sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hle
  have hsq : α * (y - (x - 1 / (2 * α))) ^ 2 = 0 :=
    le_antisymm (by linarith) (mul_nonneg hα.le (sq_nonneg _))
  have hzero : (y - (x - 1 / (2 * α))) ^ 2 = 0 := (mul_eq_zero.1 hsq).resolve_left hα.ne'
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 hzero)

/-- For `α > 0` with `α ≠ 1 / Real.sqrt 2`, the minimizer `x - 1 / (2 * α)` of
`y ↦ y + α * (y - x) ^ 2` differs from `x - α`. -/
theorem unscaled_prox_linear_id_ne_sub {α : ℝ} (hα : 0 < α) (hne : α ≠ 1 / Real.sqrt 2) (x : ℝ) :
    x - 1 / (2 * α) ≠ x - α := by
  intro heq
  have hrec : 1 / (2 * α) = α := by linarith
  have hmul : α * (2 * α) = 1 := (div_eq_iff (mul_pos two_pos hα).ne').1 hrec |>.symm
  have hsq : α ^ 2 = 1 / 2 := by linarith
  have hsqrt : α = Real.sqrt (1 / 2) := by
    rw [← hsq, Real.sqrt_sq hα.le]
  apply hne
  rw [hsqrt, one_div, Real.sqrt_inv, one_div]

end ProximalAffine

/-! ### One-dimensional composite AdaGrad weights, stepsizes, and iterates -/

section AdaGradCore

/-- Cumulative AdaGrad denominator weight
`w_n = ε + √(∑ k ∈ Finset.range (n + 1), |deriv f (x k)| ^ 2)`. -/
def adaGradWeight (f : ℝ → ℝ) (x : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  ε + Real.sqrt (∑ k ∈ Finset.range (n + 1), |deriv f (x k)| ^ 2)

/-- Definitional formula for `Papers.arxiv_2606_29893.adaGradWeight`. -/
theorem adaGradWeight_def (f : ℝ → ℝ) (x : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    adaGradWeight f x ε n = ε + Real.sqrt (∑ k ∈ Finset.range (n + 1), |deriv f (x k)| ^ 2) :=
  rfl

/-- Nonnegativity of `adaGradWeight f x ε n` when `0 ≤ ε`. -/
theorem adaGradWeight_nonneg {f : ℝ → ℝ} {x : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    0 ≤ adaGradWeight f x ε n :=
  add_nonneg hε (Real.sqrt_nonneg _)

/-- Strict positivity of `adaGradWeight f x ε n` when `0 < ε`. -/
theorem adaGradWeight_pos_of_pos {f : ℝ → ℝ} {x : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    0 < adaGradWeight f x ε n :=
  add_pos_of_pos_of_nonneg hε (Real.sqrt_nonneg _)

/-- Strict positivity of `adaGradWeight f x ε n` when `0 ≤ ε` and `0 < |deriv f (x k)|` for some
`k ≤ n`. -/
theorem adaGradWeight_pos_of_abs_deriv_pos {f : ℝ → ℝ} {x : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {k n : ℕ}
    (hk : k ≤ n) (hpos : 0 < |deriv f (x k)|) : 0 < adaGradWeight f x ε n := by
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
  have hsingle : |deriv f (x k)| ^ 2 ≤ ∑ j ∈ Finset.range (n + 1), |deriv f (x j)| ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg |deriv f (x j)|) hmem
  have hsum_pos : 0 < ∑ j ∈ Finset.range (n + 1), |deriv f (x j)| ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos hpos) hsingle
  exact add_pos_of_nonneg_of_pos hε (Real.sqrt_pos.2 hsum_pos)

/-- Monotonicity of `adaGradWeight f x ε` in the iteration index `n`. -/
theorem adaGradWeight_mono (f : ℝ → ℝ) (x : ℕ → ℝ) (ε : ℝ) :
    Monotone (adaGradWeight f x ε) := by
  intro m n hmn
  rw [adaGradWeight_def, adaGradWeight_def]
  refine add_le_add_right (Real.sqrt_le_sqrt ?_) ε
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hmn 1)) (fun _ _ _ ↦ sq_nonneg _)

/-- Lower bound `ε + m * √(n + 1) ≤ adaGradWeight f x ε n` when `0 ≤ m` and `m ≤ |deriv f (x k)|`
for all `k ≤ n`. -/
theorem adaGradWeight_ge_of_abs_deriv_ge {f : ℝ → ℝ} {x : ℕ → ℝ} {ε m : ℝ} {n : ℕ}
    (hm : 0 ≤ m) (hbd : ∀ k ≤ n, m ≤ |deriv f (x k)|) :
    ε + m * Real.sqrt ((n : ℝ) + 1) ≤ adaGradWeight f x ε n := by
  rw [adaGradWeight_def]
  refine add_le_add_right ?_ ε
  have hsum : ((n : ℝ) + 1) * m ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), |deriv f (x k)| ^ 2 := by
    have hconst : ∑ _k ∈ Finset.range (n + 1), m ^ 2 = ((n : ℝ) + 1) * m ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [← hconst]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact pow_le_pow_left₀ hm (hbd k hk_le) 2
  have hsqrt : Real.sqrt (((n : ℝ) + 1) * m ^ 2) = m * Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hm, mul_comm]
  exact hsqrt ▸ Real.sqrt_le_sqrt hsum

/-- Upper bound `adaGradWeight f x ε n ≤ ε + M * √(n + 1)` when `|deriv f (x k)| ≤ M` for all
`k ≤ n`. -/
theorem adaGradWeight_le_of_abs_deriv_le {f : ℝ → ℝ} {x : ℕ → ℝ} {ε M : ℝ} {n : ℕ}
    (hbd : ∀ k ≤ n, |deriv f (x k)| ≤ M) :
    adaGradWeight f x ε n ≤ ε + M * Real.sqrt ((n : ℝ) + 1) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hbd 0 (Nat.zero_le n))
  rw [adaGradWeight_def]
  refine add_le_add_right ?_ ε
  have hsum : ∑ k ∈ Finset.range (n + 1), |deriv f (x k)| ^ 2 ≤ ((n : ℝ) + 1) * M ^ 2 := by
    have hconst : ∑ _k ∈ Finset.range (n + 1), M ^ 2 = ((n : ℝ) + 1) * M ^ 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [← hconst]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd k hk_le) 2
  have hsqrt : Real.sqrt (((n : ℝ) + 1) * M ^ 2) = M * Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM, mul_comm]
  exact hsqrt ▸ Real.sqrt_le_sqrt hsum

/-- Effective AdaGrad stepsize `γ_n = η / adaGradWeight f x ε n`. -/
def adaGradStepSize (f : ℝ → ℝ) (x : ℕ → ℝ) (ε η : ℝ) (n : ℕ) : ℝ :=
  η / adaGradWeight f x ε n

/-- Definitional formula for `Papers.arxiv_2606_29893.adaGradStepSize`. -/
theorem adaGradStepSize_def (f : ℝ → ℝ) (x : ℕ → ℝ) (ε η : ℝ) (n : ℕ) :
    adaGradStepSize f x ε η n = η / adaGradWeight f x ε n :=
  rfl

/-- Nonnegativity of `adaGradStepSize f x ε η n` when `0 ≤ ε` and `0 ≤ η`. -/
theorem adaGradStepSize_nonneg {f : ℝ → ℝ} {x : ℕ → ℝ} {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (n : ℕ) : 0 ≤ adaGradStepSize f x ε η n :=
  div_nonneg hη (adaGradWeight_nonneg hε n)

/-- Strict positivity of `adaGradStepSize f x ε η n` when `0 < η` and
`0 < adaGradWeight f x ε n`. -/
theorem adaGradStepSize_pos {f : ℝ → ℝ} {x : ℕ → ℝ} {ε η : ℝ} {n : ℕ} (hη : 0 < η)
    (hw : 0 < adaGradWeight f x ε n) : 0 < adaGradStepSize f x ε η n :=
  div_pos hη hw

/-- Antitonicity of `adaGradStepSize f x ε η` in the iteration index when `0 ≤ η` and the
earlier weight is positive. -/
theorem adaGradStepSize_antitone {f : ℝ → ℝ} {x : ℕ → ℝ} {ε η : ℝ} {m n : ℕ} (hη : 0 ≤ η)
    (hwm : 0 < adaGradWeight f x ε m) (hmn : m ≤ n) :
    adaGradStepSize f x ε η n ≤ adaGradStepSize f x ε η m := by
  rw [adaGradStepSize_def, adaGradStepSize_def]
  exact div_le_div_of_nonneg_left hη hwm (adaGradWeight_mono f x ε hmn)

/-- One-dimensional composite AdaGrad iterate sequence `x_n` starting at `x₀` with base
stepsize `η`, initial stabilizer `ε`, smooth part `f`, and extended-real regularizer `φ`. -/
def adaGradIter (f : ℝ → ℝ) (φ : ℝ → EReal) (ε η x₀ : ℝ) (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ x₀)
    (fun m prev k ↦
      if k ≤ m then prev k else
        TauCeti.proxGradStep (deriv f) φ
          (Real.toNNReal
            (η / (ε + Real.sqrt (∑ j ∈ Finset.range (m + 1), |deriv f (prev j)| ^ 2))))
          (prev m))
    n n

private lemma adaGradIter_rec_eq_of_le (f : ℝ → ℝ) (φ : ℝ → EReal) (ε η x₀ : ℝ) :
    ∀ {m k : ℕ}, k ≤ m →
      Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ x₀)
        (fun j prev i ↦
          if i ≤ j then prev i else
            TauCeti.proxGradStep (deriv f) φ
              (Real.toNNReal
                (η / (ε + Real.sqrt (∑ r ∈ Finset.range (j + 1), |deriv f (prev r)| ^ 2))))
              (prev j))
        m k = adaGradIter f φ ε η x₀ k
  | 0, k, hk => by rw [Nat.le_zero.1 hk]; rfl
  | m + 1, k, hk => by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hkm : k ≤ m := Nat.lt_succ_iff.1 hlt
      have hite :
          Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ x₀)
            (fun j prev i ↦
              if i ≤ j then prev i else
                TauCeti.proxGradStep (deriv f) φ
                  (Real.toNNReal
                    (η / (ε + Real.sqrt (∑ r ∈ Finset.range (j + 1), |deriv f (prev r)| ^ 2))))
                  (prev j))
            (m + 1) k =
          Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ x₀)
            (fun j prev i ↦
              if i ≤ j then prev i else
                TauCeti.proxGradStep (deriv f) φ
                  (Real.toNNReal
                    (η / (ε + Real.sqrt (∑ r ∈ Finset.range (j + 1), |deriv f (prev r)| ^ 2))))
                  (prev j))
            m k := by
        change (if k ≤ m then _ else _) = _
        exact ite_eq_left_iff.2 fun h ↦ absurd hkm h
      rw [hite]
      exact adaGradIter_rec_eq_of_le f φ ε η x₀ hkm

/-- Initial AdaGrad iterate `adaGradIter f φ ε η x₀ 0 = x₀`. -/
@[simp, grind =]
theorem adaGradIter_zero (f : ℝ → ℝ) (φ : ℝ → EReal) (ε η x₀ : ℝ) :
    adaGradIter f φ ε η x₀ 0 = x₀ :=
  rfl

/-- AdaGrad recursion step:
`x_{n + 1} = TauCeti.proxGradStep (deriv f) φ (Real.toNNReal (adaGradStepSize ... n)) x_n`. -/
@[simp]
theorem adaGradIter_succ (f : ℝ → ℝ) (φ : ℝ → EReal) (ε η x₀ : ℝ) (n : ℕ) :
    adaGradIter f φ ε η x₀ (n + 1) =
      TauCeti.proxGradStep (deriv f) φ
        (Real.toNNReal (adaGradStepSize f (adaGradIter f φ ε η x₀) ε η n))
        (adaGradIter f φ ε η x₀ n) := by
  have hsum :
      ∑ j ∈ Finset.range (n + 1),
        |deriv f
          (Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ x₀)
            (fun m prev k ↦
              if k ≤ m then prev k else
                TauCeti.proxGradStep (deriv f) φ
                  (Real.toNNReal
                    (η / (ε + Real.sqrt
                      (∑ r ∈ Finset.range (m + 1), |deriv f (prev r)| ^ 2))))
                  (prev m))
            n j)| ^ 2 =
      ∑ j ∈ Finset.range (n + 1), |deriv f (adaGradIter f φ ε η x₀ j)| ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [adaGradIter_rec_eq_of_le f φ ε η x₀ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have hstep :
      adaGradIter f φ ε η x₀ (n + 1) =
        TauCeti.proxGradStep (deriv f) φ
          (Real.toNNReal
            (η / (ε + Real.sqrt
              (∑ j ∈ Finset.range (n + 1),
                |deriv f
                  (Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ x₀)
                    (fun m prev k ↦
                      if k ≤ m then prev k else
                        TauCeti.proxGradStep (deriv f) φ
                          (Real.toNNReal
                            (η / (ε + Real.sqrt
                              (∑ r ∈ Finset.range (m + 1), |deriv f (prev r)| ^ 2))))
                          (prev m))
                    n j)| ^ 2))))
          (Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ x₀)
            (fun m prev k ↦
              if k ≤ m then prev k else
                TauCeti.proxGradStep (deriv f) φ
                  (Real.toNNReal
                    (η / (ε + Real.sqrt
                      (∑ r ∈ Finset.range (m + 1), |deriv f (prev r)| ^ 2))))
                  (prev m))
            n n) := by
    change (if n + 1 ≤ n then _ else _) = _
    exact ite_eq_right_iff.2 fun h ↦ absurd h (Nat.not_succ_le_self n)
  rw [hstep, hsum]
  rfl

/-- Piecewise recursive characterization of `Papers.arxiv_2606_29893.adaGradIter`. -/
theorem adaGradIter_def (f : ℝ → ℝ) (φ : ℝ → EReal) (ε η x₀ : ℝ) (n : ℕ) :
    adaGradIter f φ ε η x₀ n =
      Nat.casesOn n x₀ (fun k ↦
        TauCeti.proxGradStep (deriv f) φ
          (Real.toNNReal (adaGradStepSize f (adaGradIter f φ ε η x₀) ε η k))
          (adaGradIter f φ ε η x₀ k)) := by
  cases n with
  | zero => exact adaGradIter_zero f φ ε η x₀
  | succ k => exact adaGradIter_succ f φ ε η x₀ k

/-- Proximal-operator form of the AdaGrad update when the stepsize `adaGradStepSize ... n` is
nonnegative. -/
theorem adaGradIter_succ_eq_proximalMap {f : ℝ → ℝ} {φ : ℝ → EReal} {ε η x₀ : ℝ} {n : ℕ}
    (hstep : 0 ≤ adaGradStepSize f (adaGradIter f φ ε η x₀) ε η n) :
    adaGradIter f φ ε η x₀ (n + 1) =
      TauCeti.proximalMap φ (Real.toNNReal (adaGradStepSize f (adaGradIter f φ ε η x₀) ε η n))
        (adaGradIter f φ ε η x₀ n -
          adaGradStepSize f (adaGradIter f φ ε η x₀) ε η n *
            deriv f (adaGradIter f φ ε η x₀ n)) := by
  rw [adaGradIter_succ, TauCeti.proxGradStep_def, smul_eq_mul, Real.coe_toNNReal _ hstep]

/-- Explicit AdaGrad update for the linear regularizer `φ(y) = y`:
`x_{n + 1} = x_n - γ_n * (f'(x_n) + 1)` whenever `0 ≤ ε` and `0 ≤ η`. -/
theorem adaGradIter_succ_linear_id {f : ℝ → ℝ} {ε η x₀ : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) (n : ℕ) :
    adaGradIter f (fun y : ℝ ↦ (y : EReal)) ε η x₀ (n + 1) =
      adaGradIter f (fun y : ℝ ↦ (y : EReal)) ε η x₀ n -
        adaGradStepSize f (adaGradIter f (fun y : ℝ ↦ (y : EReal)) ε η x₀) ε η n *
          (deriv f (adaGradIter f (fun y : ℝ ↦ (y : EReal)) ε η x₀ n) + 1) := by
  have hstep := adaGradStepSize_nonneg (f := f)
    (x := adaGradIter f (fun y : ℝ ↦ (y : EReal)) ε η x₀) hε hη n
  rw [adaGradIter_succ_eq_proximalMap hstep, proximalMap_id_coe, Real.coe_toNNReal _ hstep]
  ring

end AdaGradCore

/-! ### Gradient mapping, stationary-point contrast, and AdaGrad-Diff bounds -/

section AlternativeAccumulators

/-- Scalar formula for the proximal-gradient mapping `TauCeti.gradMapping` at `0 < γ`:
`G_γ(x) = γ⁻¹ * (x - prox_{γ φ}(x - γ * deriv f x))`. -/
theorem gradMapping_real_eq (f : ℝ → ℝ) (φ : ℝ → EReal) {γ : ℝ≥0} (hγ : 0 < γ) (x : ℝ) :
    TauCeti.gradMapping (deriv f) φ γ x =
      (γ : ℝ)⁻¹ * (x - TauCeti.proximalMap φ γ (x - (γ : ℝ) * deriv f x)) := by
  rw [TauCeti.gradMapping_of_pos _ _ hγ, TauCeti.proxGradStep_def, smul_eq_mul, smul_eq_mul]

/-- Characterization of composite global optimality via vanishing of the gradient mapping: for
convex differentiable `f : ℝ → ℝ`, proper lower semicontinuous convex `φ : ℝ → EReal`, and
`0 < γ`, `TauCeti.gradMapping (deriv f) φ γ xStar = 0` iff `xStar` globally minimizes
`TauCeti.erealCompositeObj f φ`. -/
theorem gradMapping_eq_zero_iff_forall_erealCompositeObj_le {f : ℝ → ℝ} {φ : ℝ → EReal} {γ : ℝ≥0}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f)
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconvφ : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) (hγ : 0 < γ) (xStar : ℝ) :
    TauCeti.gradMapping (deriv f) φ γ xStar = 0 ↔
      ∀ z : ℝ, TauCeti.erealCompositeObj f φ xStar ≤ TauCeti.erealCompositeObj f φ z := by
  have hf_fderiv : ∀ x : ℝ, HasFDerivAt f (innerSL ℝ (deriv f x)) x := fun x ↦ by
    refine (hf_diff x).hasDerivAt.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [innerSL_apply_apply]
  have htfae := TauCeti.proxGradStep_fixedPoint_tfae hφ hlsc hconvφ hγ hf_conv hf_fderiv xStar
  exact htfae.out 2 4

/-- At a composite minimizer `xStar` with any stepsize sequence `γ : ℕ → ℝ≥0`, the squared
gradient-mapping accumulator vanishes identically while `adaGradWeight` grows as
`ε + |deriv f xStar| * √(n + 1)`. -/
theorem stationary_gradMapping_sum_eq_zero_and_adaGradWeight_eq {f : ℝ → ℝ} {φ : ℝ → EReal}
    (hf_conv : ConvexOn ℝ univ f) (hf_diff : Differentiable ℝ f) (hφ : TauCeti.IsProper φ)
    (hlsc : LowerSemicontinuous φ) (hconvφ : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2})
    {xStar : ℝ} (hmin : ∀ z : ℝ, TauCeti.erealCompositeObj f φ xStar ≤
      TauCeti.erealCompositeObj f φ z) (γ : ℕ → ℝ≥0) (ε : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), |TauCeti.gradMapping (deriv f) φ (γ k) xStar| ^ 2 = 0) ∧
      adaGradWeight f (fun _ ↦ xStar) ε n = ε + |deriv f xStar| * Real.sqrt ((n : ℝ) + 1) := by
  refine ⟨Finset.sum_eq_zero fun k _ ↦ ?_, ?_⟩
  · rcases eq_or_ne (γ k) 0 with h0 | hne
    · rw [h0, TauCeti.gradMapping_zero, abs_zero, zero_pow two_ne_zero]
    · have hz := (gradMapping_eq_zero_iff_forall_erealCompositeObj_le hf_conv hf_diff hφ hlsc
        hconvφ (pos_iff_ne_zero.2 hne) xStar).2 hmin
      rw [hz, abs_zero, zero_pow two_ne_zero]
  · rw [adaGradWeight_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg _), Nat.cast_add, Nat.cast_one,
      mul_comm]

/-- Stationary-point contrast: at a composite minimizer `xStar` where `deriv f xStar ≠ 0`, the
gradient-mapping accumulator vanishes identically while `adaGradWeight` strictly exceeds `ε`
and equals `ε + |deriv f xStar| * √(n + 1)`. -/
theorem stationary_gradMapping_contrast {f : ℝ → ℝ} {φ : ℝ → EReal} (hf_conv : ConvexOn ℝ univ f)
    (hf_diff : Differentiable ℝ f) (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hconvφ : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2}) {xStar : ℝ}
    (hmin : ∀ z : ℝ, TauCeti.erealCompositeObj f φ xStar ≤ TauCeti.erealCompositeObj f φ z)
    (hderiv : deriv f xStar ≠ 0) (γ : ℕ → ℝ≥0) (ε : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), |TauCeti.gradMapping (deriv f) φ (γ k) xStar| ^ 2 = 0) ∧
      adaGradWeight f (fun _ ↦ xStar) ε n = ε + |deriv f xStar| * Real.sqrt ((n : ℝ) + 1) ∧
      ε < adaGradWeight f (fun _ ↦ xStar) ε n := by
  obtain ⟨hsum, hwt⟩ := stationary_gradMapping_sum_eq_zero_and_adaGradWeight_eq hf_conv hf_diff hφ
    hlsc hconvφ hmin γ ε n
  refine ⟨hsum, hwt, ?_⟩
  rw [hwt]
  have hpos : 0 < |deriv f xStar| * Real.sqrt ((n : ℝ) + 1) :=
    mul_pos (abs_pos.2 hderiv) (Real.sqrt_pos.2 (by positivity))
  linarith

/-- Successive gradient-difference increment at step `k`: `f'(x_0)` at `k = 0` and
`f'(x_{k + 1}) - f'(x_k)` for `k + 1`. -/
def adaGradDiffTerm (f : ℝ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => deriv f (x 0)
  | k + 1 => deriv f (x (k + 1)) - deriv f (x k)

/-- Piecewise recursive characterization of `Papers.arxiv_2606_29893.adaGradDiffTerm`. -/
theorem adaGradDiffTerm_def (f : ℝ → ℝ) (x : ℕ → ℝ) (k : ℕ) :
    adaGradDiffTerm f x k =
      Nat.casesOn k (deriv f (x 0)) (fun m ↦ deriv f (x (m + 1)) - deriv f (x m)) := by
  cases k <;> rfl

/-- Initial gradient-difference term `adaGradDiffTerm f x 0 = deriv f (x 0)`. -/
@[simp, grind =]
theorem adaGradDiffTerm_zero (f : ℝ → ℝ) (x : ℕ → ℝ) :
    adaGradDiffTerm f x 0 = deriv f (x 0) :=
  rfl

/-- Successor gradient-difference term
`adaGradDiffTerm f x (k + 1) = deriv f (x (k + 1)) - deriv f (x k)`. -/
@[simp, grind =]
theorem adaGradDiffTerm_succ (f : ℝ → ℝ) (x : ℕ → ℝ) (k : ℕ) :
    adaGradDiffTerm f x (k + 1) = deriv f (x (k + 1)) - deriv f (x k) :=
  rfl

/-- Successive gradient-difference weight
`w_n^{diff} = ε + √(∑ k ∈ Finset.range (n + 1), |adaGradDiffTerm f x k| ^ 2)`. -/
def adaGradDiffWeight (f : ℝ → ℝ) (x : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  ε + Real.sqrt (∑ k ∈ Finset.range (n + 1), |adaGradDiffTerm f x k| ^ 2)

/-- Definitional formula for `Papers.arxiv_2606_29893.adaGradDiffWeight`. -/
theorem adaGradDiffWeight_def (f : ℝ → ℝ) (x : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    adaGradDiffWeight f x ε n =
      ε + Real.sqrt (∑ k ∈ Finset.range (n + 1), |adaGradDiffTerm f x k| ^ 2) :=
  rfl

/-- Nonnegativity of `adaGradDiffWeight f x ε n` when `0 ≤ ε`. -/
theorem adaGradDiffWeight_nonneg {f : ℝ → ℝ} {x : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    0 ≤ adaGradDiffWeight f x ε n :=
  add_nonneg hε (Real.sqrt_nonneg _)

/-- Monotonicity of `adaGradDiffWeight f x ε` in the iteration index `n`. -/
theorem adaGradDiffWeight_mono (f : ℝ → ℝ) (x : ℕ → ℝ) (ε : ℝ) :
    Monotone (adaGradDiffWeight f x ε) := by
  intro m n hmn
  rw [adaGradDiffWeight_def, adaGradDiffWeight_def]
  refine add_le_add_right (Real.sqrt_le_sqrt ?_) ε
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hmn 1)) (fun _ _ _ ↦ sq_nonneg _)

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * Real.sqrt a * Real.sqrt b := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    ring
  rw [hsq]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg a)) (Real.sqrt_nonneg b)]

private lemma sum_range_rpow_le_mul_sum_rpow {a : ℕ → ℝ} {ν : ℝ} {n : ℕ}
    (ha : ∀ k, 0 ≤ a k) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, a k ^ ν ≤ (n : ℝ) ^ (1 - ν) * (∑ k ∈ Finset.range n, a k) ^ ν := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn))
  have hw0 : ∀ k ∈ Finset.range n, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw1 : ∑ _k ∈ Finset.range n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
  have hmem : ∀ k ∈ Finset.range n, a k ∈ Ici (0 : ℝ) := fun k _ ↦ ha k
  have hjensen := (Real.concaveOn_rpow hν₀ hν₁).le_map_sum hw0 hw1 hmem
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, a k := Finset.sum_nonneg fun k _ ↦ ha k
  rw [Real.mul_rpow (by positivity) hsum_nn] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  have hpow : (n : ℝ) * (n : ℝ)⁻¹ ^ ν = (n : ℝ) ^ (1 - ν) := by
    rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
    calc (n : ℝ) * (n : ℝ) ^ (-ν) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-ν) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 - ν) := by rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
  rwa [← mul_assoc, hpow] at hmul

/-- Uniform bound on `adaGradDiffWeight f x ε n` when `deriv f` is `L`-Lipschitz and
`∑ k ∈ Finset.range n, (x (k + 1) - x k) ^ 2 ≤ S`. -/
theorem adaGradDiffWeight_le_of_lipschitz {f : ℝ → ℝ} {x : ℕ → ℝ} {L S : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u v : ℝ, |deriv f u - deriv f v| ≤ L * |u - v|) {n : ℕ}
    (hsum : ∑ k ∈ Finset.range n, (x (k + 1) - x k) ^ 2 ≤ S) (ε : ℝ) :
    adaGradDiffWeight f x ε n ≤ ε + |deriv f (x 0)| + L * Real.sqrt S := by
  have hS : 0 ≤ S := (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).trans hsum
  rw [adaGradDiffWeight_def, Finset.sum_range_succ']
  simp only [adaGradDiffTerm_zero, adaGradDiffTerm_succ]
  have hdiff_sum :
      ∑ k ∈ Finset.range n, |deriv f (x (k + 1)) - deriv f (x k)| ^ 2 ≤ L ^ 2 * S := by
    calc
      ∑ k ∈ Finset.range n, |deriv f (x (k + 1)) - deriv f (x k)| ^ 2
        ≤ ∑ k ∈ Finset.range n, (L * |x (k + 1) - x k|) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hlip (x (k + 1)) (x k)) 2
      _ = L ^ 2 * ∑ k ∈ Finset.range n, (x (k + 1) - x k) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow, sq_abs]
      _ ≤ L ^ 2 * S := mul_le_mul_of_nonneg_left hsum (sq_nonneg L)
  have htot :
      (∑ k ∈ Finset.range n, |deriv f (x (k + 1)) - deriv f (x k)| ^ 2) + |deriv f (x 0)| ^ 2 ≤
        |deriv f (x 0)| ^ 2 + L ^ 2 * S := by
    linarith
  have hsq :
      Real.sqrt ((∑ k ∈ Finset.range n, |deriv f (x (k + 1)) - deriv f (x k)| ^ 2) +
        |deriv f (x 0)| ^ 2) ≤ |deriv f (x 0)| + L * Real.sqrt S := by
    refine (Real.sqrt_le_sqrt htot).trans ?_
    refine (sqrt_add_le_sqrt_add_sqrt (sq_nonneg _) (mul_nonneg (sq_nonneg _) hS)).trans_eq ?_
    rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL]
  linarith

/-- Uniform boundedness of `adaGradDiffWeight f x ε` when `deriv f` is `L`-Lipschitz and
`∑' k, (x (k + 1) - x k) ^ 2` is summable. -/
theorem adaGradDiffWeight_bddAbove_of_summable {f : ℝ → ℝ} {x : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ u v : ℝ, |deriv f u - deriv f v| ≤ L * |u - v|)
    (hsumm : Summable (fun k ↦ (x (k + 1) - x k) ^ 2)) (ε : ℝ) :
    BddAbove (range (adaGradDiffWeight f x ε)) := by
  refine ⟨ε + |deriv f (x 0)| + L * Real.sqrt (∑' k, (x (k + 1) - x k) ^ 2), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsum : ∑ k ∈ Finset.range n, (x (k + 1) - x k) ^ 2 ≤ ∑' k, (x (k + 1) - x k) ^ 2 :=
    hsumm.sum_le_tsum (Finset.range n) (fun k _ ↦ sq_nonneg _)
  exact adaGradDiffWeight_le_of_lipschitz hL hlip hsum ε

/-- Sublinear Hölder growth bound for `adaGradDiffWeight f x ε n` (`n ≥ 1`): if `0 ≤ ν ≤ 1`,
`0 ≤ L`, `|deriv f u - deriv f v| ≤ L * |u - v| ^ ν`, and
`∑ k ∈ Finset.range n, (x (k + 1) - x k) ^ 2 ≤ S`, then
`adaGradDiffWeight f x ε n ≤ ε + |deriv f (x 0)| + L * S ^ (ν / 2) * (n : ℝ) ^ ((1 - ν) / 2)`. -/
theorem adaGradDiffWeight_le_of_holder {f : ℝ → ℝ} {x : ℕ → ℝ} {ν L S : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν ≤ 1) (hL : 0 ≤ L) (hholder : ∀ u v : ℝ, |deriv f u - deriv f v| ≤ L * |u - v| ^ ν)
    {n : ℕ} (hn : 1 ≤ n) (hsum : ∑ k ∈ Finset.range n, (x (k + 1) - x k) ^ 2 ≤ S) (ε : ℝ) :
    adaGradDiffWeight f x ε n ≤
      ε + |deriv f (x 0)| + L * S ^ (ν / 2) * (n : ℝ) ^ ((1 - ν) / 2) := by
  have hS : 0 ≤ S := (Finset.sum_nonneg fun k _ ↦ sq_nonneg _).trans hsum
  rw [adaGradDiffWeight_def, Finset.sum_range_succ']
  simp only [adaGradDiffTerm_zero, adaGradDiffTerm_succ]
  have hrpow_sq : ∀ d : ℝ, (|d| ^ ν) ^ 2 = ((d ^ 2) ^ ν) := fun d ↦ by
    rw [← sq_abs d, ← Real.rpow_two |d|, ← Real.rpow_two (|d| ^ ν),
      ← Real.rpow_mul (abs_nonneg d), ← Real.rpow_mul (abs_nonneg d), mul_comm ν 2]
  have hdiff_sum :
      ∑ k ∈ Finset.range n, |deriv f (x (k + 1)) - deriv f (x k)| ^ 2 ≤
        L ^ 2 * ((n : ℝ) ^ (1 - ν) * S ^ ν) := by
    calc
      ∑ k ∈ Finset.range n, |deriv f (x (k + 1)) - deriv f (x k)| ^ 2
        ≤ ∑ k ∈ Finset.range n, (L * |x (k + 1) - x k| ^ ν) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) (hholder (x (k + 1)) (x k)) 2
      _ = L ^ 2 * ∑ k ∈ Finset.range n, ((x (k + 1) - x k) ^ 2) ^ ν := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow, hrpow_sq]
      _ ≤ L ^ 2 * ((n : ℝ) ^ (1 - ν) * (∑ k ∈ Finset.range n, (x (k + 1) - x k) ^ 2) ^ ν) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
          exact sum_range_rpow_le_mul_sum_rpow (fun k ↦ sq_nonneg _) hν₀ hν₁ hn
      _ ≤ L ^ 2 * ((n : ℝ) ^ (1 - ν) * S ^ ν) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          exact Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) hsum hν₀
  have htot :
      (∑ k ∈ Finset.range n, |deriv f (x (k + 1)) - deriv f (x k)| ^ 2) + |deriv f (x 0)| ^ 2 ≤
        |deriv f (x 0)| ^ 2 + L ^ 2 * ((n : ℝ) ^ (1 - ν) * S ^ ν) := by
    linarith
  have hsqrt_rpow : ∀ t e : ℝ, 0 ≤ t → Real.sqrt (t ^ e) = t ^ (e / 2) := fun t e ht ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht, mul_one_div]
  have hsq :
      Real.sqrt ((∑ k ∈ Finset.range n, |deriv f (x (k + 1)) - deriv f (x k)| ^ 2) +
        |deriv f (x 0)| ^ 2) ≤
          |deriv f (x 0)| + L * S ^ (ν / 2) * (n : ℝ) ^ ((1 - ν) / 2) := by
    refine (Real.sqrt_le_sqrt htot).trans ?_
    have hrhs_nn : 0 ≤ L ^ 2 * ((n : ℝ) ^ (1 - ν) * S ^ ν) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg hS _))
    refine (sqrt_add_le_sqrt_add_sqrt (sq_nonneg _) hrhs_nn).trans_eq ?_
    rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL,
      Real.sqrt_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      hsqrt_rpow (n : ℝ) (1 - ν) (Nat.cast_nonneg _), hsqrt_rpow S ν hS]
    ring
  linarith

/-- Big-O growth bound `adaGradDiffWeight f x ε n ≤ C * (n : ℝ) ^ ((1 - ν) / 2)` for all `n ≥ 1`
under `0 ≤ ν ≤ 1`, `0 ≤ L`, `0 ≤ ε`, and a uniform bound on `∑ k ∈ Finset.range n,
(x (k + 1) - x k) ^ 2`. -/
theorem exists_adaGradDiffWeight_le_mul_rpow_of_holder {f : ℝ → ℝ} {x : ℕ → ℝ} {ν L S ε : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hholder : ∀ u v : ℝ, |deriv f u - deriv f v| ≤ L * |u - v| ^ ν) (hS : 0 ≤ S)
    (hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, (x (k + 1) - x k) ^ 2 ≤ S) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → adaGradDiffWeight f x ε n ≤ C * (n : ℝ) ^ ((1 - ν) / 2) := by
  refine ⟨ε + |deriv f (x 0)| + L * S ^ (ν / 2) + 1, by
    have h1 : 0 ≤ ε + |deriv f (x 0)| + L * S ^ (ν / 2) :=
      add_nonneg (add_nonneg hε (abs_nonneg _)) (mul_nonneg hL (Real.rpow_nonneg hS _))
    linarith, fun n hn ↦ ?_⟩
  have hstep := adaGradDiffWeight_le_of_holder hν₀ hν₁ hL hholder hn (hsum n) ε
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 - ν) / 2) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
  have hconst : ε + |deriv f (x 0)| ≤
      (ε + |deriv f (x 0)| + 1) * (n : ℝ) ^ ((1 - ν) / 2) := by
    calc ε + |deriv f (x 0)| ≤ ε + |deriv f (x 0)| + 1 := by linarith
      _ = (ε + |deriv f (x 0)| + 1) * 1 := (mul_one _).symm
      _ ≤ (ε + |deriv f (x 0)| + 1) * (n : ℝ) ^ ((1 - ν) / 2) :=
          mul_le_mul_of_nonneg_left hpow1 (by linarith [abs_nonneg (deriv f (x 0))])
  calc adaGradDiffWeight f x ε n
      ≤ (ε + |deriv f (x 0)|) + L * S ^ (ν / 2) * (n : ℝ) ^ ((1 - ν) / 2) := hstep
    _ ≤ (ε + |deriv f (x 0)| + 1) * (n : ℝ) ^ ((1 - ν) / 2) +
          L * S ^ (ν / 2) * (n : ℝ) ^ ((1 - ν) / 2) := by linarith
    _ = (ε + |deriv f (x 0)| + L * S ^ (ν / 2) + 1) * (n : ℝ) ^ ((1 - ν) / 2) := by ring

/-- Big-O growth bound `adaGradDiffWeight f x ε n ≤ C * (n : ℝ) ^ ((1 - ν) / 2)` for all `n ≥ 1`
when `deriv f` is `(ν, L)`-Hölder continuous and `∑' k, (x (k + 1) - x k) ^ 2` is summable. -/
theorem exists_adaGradDiffWeight_le_mul_rpow_of_summable {f : ℝ → ℝ} {x : ℕ → ℝ} {ν L ε : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hholder : ∀ u v : ℝ, |deriv f u - deriv f v| ≤ L * |u - v| ^ ν)
    (hsumm : Summable (fun k ↦ (x (k + 1) - x k) ^ 2)) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → adaGradDiffWeight f x ε n ≤ C * (n : ℝ) ^ ((1 - ν) / 2) :=
  exists_adaGradDiffWeight_le_mul_rpow_of_holder hν₀ hν₁ hL hε hholder
    (tsum_nonneg fun _ ↦ sq_nonneg _)
    (fun n ↦ hsumm.sum_le_tsum (Finset.range n) (fun _ _ ↦ sq_nonneg _))

end AlternativeAccumulators

end Papers.arxiv_2606_29893

end
