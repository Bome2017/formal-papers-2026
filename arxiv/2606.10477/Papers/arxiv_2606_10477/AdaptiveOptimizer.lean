module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Soo Park, Hyunmin Choi, Hyoungshick
   Kim, Mun-Kyu Lee, "HE-DAP: Homomorphic Encryption-based Dynamic Adaptive Parameter
   Optimization for Statistical Computation", arXiv:2606.10477,
   https://arxiv.org/abs/2606.10477, DOI: https://doi.org/10.1145/3748522.3779981. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10477.CKKSLevels
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HE-DAP Adaptive Parameter Optimizer: `linspace`, `MRE`, `GetOptIter`, and `OptimizeParams`

This module formalizes the core parameter-selection algorithms of HE-DAP from Section 4.2
(Algorithm 2 `alg:optimizing_iteration` and Algorithm 3 `alg:optimizing_params`),
Section 4.3, and Section 6 of Park, Choi, Kim, and Lee, *HE-DAP: Homomorphic
Encryption-based Dynamic Adaptive Parameter Optimization for Statistical Computation*
(`arXiv:2606.10477`, `main.tex`).

## Main definitions

* `Papers.arxiv_2606_10477.linspace`, `Papers.arxiv_2606_10477.invSqrtGrid`:
  uniformly spaced evaluation grid on `[A, B]` and exact inverse square root targets
  (`main.tex:427, 468`).
* `Papers.arxiv_2606_10477.mre`: Mean Relative Error `GetMRE` (`main.tex:134, 382`).
* `Papers.arxiv_2606_10477.mantissaExp`, `Papers.arxiv_2606_10477.mantissa`,
  `Papers.arxiv_2606_10477.mreThreshold`: base-10 mantissa-exponent threshold
  `(⌊α⌋ + η) * 10^ℓ` (`main.tex:387-389, 447-449`).
* `Papers.arxiv_2606_10477.getOptIter`: Algorithm 2 (`GetOptIter`, `main.tex:360-393`).
* `Papers.arxiv_2606_10477.candidatesAtLevel`,
  `Papers.arxiv_2606_10477.selectLevelParams`,
  `Papers.arxiv_2606_10477.optimizeParams`: Algorithm 3 (`main.tex:410-463`).

## Main results

* `Papers.arxiv_2606_10477.le_mreThreshold_iff`,
  `Papers.arxiv_2606_10477.lt_mreThreshold_of_one_le`,
  `Papers.arxiv_2606_10477.exists_mreThreshold_lt_of_lt_one`: exact feasibility
  characterization, multiplicative bound `(1 + η) * x`, and sharpness counterexample for
  `η < 1`.
* `Papers.arxiv_2606_10477.getOptIter_spec`,
  `Papers.arxiv_2606_10477.getOptIter_time_optimal`,
  `Papers.arxiv_2606_10477.getOptIter_antitone_delta`: feasibility, minimal iteration
  index, runtime optimality under monotone elapsed time, and `δ`-monotonicity of
  Algorithm 2.
* `Papers.arxiv_2606_10477.selectLevelParams_spec`,
  `Papers.arxiv_2606_10477.u2_runtime_le_u1_runtime`,
  `Papers.arxiv_2606_10477.u1_mre_lt_u2_mre_of_strict_speedup`,
  `Papers.arxiv_2606_10477.hedap_dominates_fixed_baseline`: optimality, accuracy–speed
  trade-off, and dominance over static baselines for Algorithm 3.
* `Papers.arxiv_2606_10477.hedap_level7_tradeoff_witness`: concrete non-degenerate
  witness on `lattigoConfig` at level `7` exhibiting the `c = 0` vs. `c = 1` trade-off
  (`main.tex:557-558`).
-/

public section

namespace Papers.arxiv_2606_10477

/-! ### Uniformly spaced grid `linspace` and Mean Relative Error `GetMRE` -/

/-- `m` evenly spaced grid points between `A` and `B` (`main.tex:427, 468`). -/
noncomputable def linspace (A B : ℝ) (m : ℕ) (k : Fin m) : ℝ :=
  if m ≤ 1 then A else A + (k.val : ℝ) * (B - A) / ((m : ℝ) - 1)

/-- The first grid point of `linspace A B m` is `A`. -/
theorem linspace_zero {A B : ℝ} {m : ℕ} (hm : 0 < m) :
    linspace A B m ⟨0, hm⟩ = A := by
  unfold linspace
  split_ifs <;> simp

/-- The last grid point of `linspace A B m` (`m ≥ 2`) is `B`. -/
theorem linspace_last {A B : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    linspace A B m ⟨m - 1, by omega⟩ = B := by
  unfold linspace
  simp only [show ¬ m ≤ 1 by omega, ↓reduceIte]
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast, mul_comm, mul_div_cancel_right₀ _ hm1]
  ring

/-- Consecutive grid points of `linspace A B m` (`m ≥ 2`) have uniform step
`(B - A) / (m - 1)`. -/
theorem linspace_step {A B : ℝ} {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : k + 1 < m) :
    linspace A B m ⟨k + 1, hk⟩ - linspace A B m ⟨k, by omega⟩ =
      (B - A) / ((m : ℝ) - 1) := by
  unfold linspace
  simp only [show ¬ m ≤ 1 by omega, ↓reduceIte]
  push_cast
  ring

/-- When `A ≤ B`, every point of `linspace A B m` lies in `[A, B]`. -/
theorem linspace_mem_Icc {A B : ℝ} (hAB : A ≤ B) {m : ℕ} (k : Fin m) :
    linspace A B m k ∈ Set.Icc A B := by
  unfold linspace
  split_ifs with hm
  · exact ⟨le_refl A, hAB⟩
  · have hm2 : 2 ≤ m := by omega
    have hden : 0 < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hk_le : (k.val : ℝ) ≤ (m : ℝ) - 1 := by
      have h1 : k.val + 1 ≤ m := k.isLt
      have h2 : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hdiff : 0 ≤ B - A := sub_nonneg.2 hAB
    constructor
    · have hfrac : 0 ≤ (k.val : ℝ) * (B - A) / ((m : ℝ) - 1) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) hdiff) (le_of_lt hden)
      linarith
    · have hfrac : (k.val : ℝ) * (B - A) / ((m : ℝ) - 1) ≤ B - A := by
        rw [div_le_iff₀ hden]
        nlinarith
      linarith

/-- When `0 < A ≤ B`, every point of `linspace A B m` is strictly positive. -/
theorem linspace_pos {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) {m : ℕ} (k : Fin m) :
    0 < linspace A B m k :=
  lt_of_lt_of_le hA (linspace_mem_Icc hAB k).1

/-- When `A < B` and `m ≥ 2`, `linspace A B m` is strictly increasing. -/
theorem linspace_strictMono {A B : ℝ} (hAB : A < B) {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (linspace A B m) := by
  intro i j hij
  unfold linspace
  simp only [show ¬ m ≤ 1 by omega, ↓reduceIte]
  have hden : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hdiff : 0 < B - A := sub_pos.2 hAB
  have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  have hmul : (i.val : ℝ) * (B - A) < (j.val : ℝ) * (B - A) :=
    mul_lt_mul_of_pos_right hij' hdiff
  have hdiv : (i.val : ℝ) * (B - A) / ((m : ℝ) - 1) < (j.val : ℝ) * (B - A) / ((m : ℝ) - 1) :=
    div_lt_div_of_pos_right hmul hden
  linarith

/-- Elementwise inverse square root array `ans` on `linspace A B m` (Algorithm 3 line 3,
`main.tex:427, 469-471`). -/
noncomputable def invSqrtGrid (A B : ℝ) (m : ℕ) (k : Fin m) : ℝ :=
  (Real.sqrt (linspace A B m k))⁻¹

/-- Every target entry of `invSqrtGrid A B m` is strictly positive when `0 < A ≤ B`. -/
theorem invSqrtGrid_pos {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) {m : ℕ} (k : Fin m) :
    0 < invSqrtGrid A B m k :=
  inv_pos.2 (Real.sqrt_pos.2 (linspace_pos hA hAB k))

/-- Mean Relative Error (`GetMRE`, `main.tex:134, 340, 382`) of `approx` against exact
target values `exact`. -/
noncomputable def mre {m : ℕ} (approx exact : Fin m → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ k : Fin m, |approx k - exact k| / |exact k|

/-- `mre` is always nonnegative. -/
theorem mre_nonneg {m : ℕ} (approx exact : Fin m → ℝ) :
    0 ≤ mre approx exact := by
  unfold mre
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) ?_
  exact Finset.sum_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- For `m > 0` and everywhere-nonzero exact targets, `mre approx exact = 0` holds if and
only if `approx = exact`. -/
theorem mre_eq_zero_iff {m : ℕ} (hm : 0 < m) {approx exact : Fin m → ℝ}
    (hex : ∀ k, exact k ≠ 0) :
    mre approx exact = 0 ↔ approx = exact := by
  unfold mre
  have hm_ne : ((m : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (ne_of_gt hm))
  rw [mul_eq_zero, or_iff_right hm_ne,
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)]
  constructor
  · intro h
    funext k
    have hk := h k (Finset.mem_univ k)
    have hden : |exact k| ≠ 0 := abs_ne_zero.2 (hex k)
    have hnum : |approx k - exact k| = 0 := (div_eq_zero_iff.1 hk).resolve_right hden
    exact sub_eq_zero.1 (abs_eq_zero.1 hnum)
  · intro h k _
    rw [h, sub_self, abs_zero, zero_div]

/-- Any non-exact approximation on nonzero targets has strictly positive MRE. -/
theorem mre_pos_of_ne {m : ℕ} (hm : 0 < m) {approx exact : Fin m → ℝ}
    (hex : ∀ k, exact k ≠ 0) (hne : approx ≠ exact) :
    0 < mre approx exact := by
  have h0 := mre_nonneg approx exact
  have hne0 : mre approx exact ≠ 0 := fun h ↦ hne ((mre_eq_zero_iff hm hex).1 h)
  exact lt_of_le_of_ne h0 (Ne.symm hne0)

/-- `mre` is invariant under nonzero uniform rescaling of both vectors (`main.tex:240, 614`). -/
theorem mre_scale {m : ℕ} {c : ℝ} (hc : c ≠ 0) (approx exact : Fin m → ℝ) :
    mre (fun k ↦ c * approx k) (fun k ↦ c * exact k) = mre approx exact := by
  unfold mre
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_sub, abs_mul, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.2 hc)]

/-- Uniform pointwise relative error `≤ ε` implies `mre ≤ ε`. -/
theorem mre_le_of_pointwise {m : ℕ} (hm : 0 < m) {approx exact : Fin m → ℝ} {ε : ℝ}
    (h : ∀ k, |approx k - exact k| / |exact k| ≤ ε) :
    mre approx exact ≤ ε := by
  unfold mre
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsum : ∑ k : Fin m, |approx k - exact k| / |exact k| ≤ (m : ℝ) * ε := by
    calc ∑ k : Fin m, |approx k - exact k| / |exact k|
        ≤ ∑ _k : Fin m, ε := Finset.sum_le_sum fun k _ ↦ h k
      _ = (m : ℝ) * ε := by simp
  calc (m : ℝ)⁻¹ * ∑ k : Fin m, |approx k - exact k| / |exact k|
      ≤ (m : ℝ)⁻¹ * ((m : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (le_of_lt hm_pos))
    _ = ε := inv_mul_cancel_left₀ (ne_of_gt hm_pos) ε

/-! ### Base-10 mantissa-exponent threshold (`main.tex:387-389, 447-449`) -/

/-- Base-10 exponent `ℓ = ⌊log₁₀ x⌋` (Algorithm 2 line 12, Algorithm 3 line 20). -/
noncomputable def mantissaExp (x : ℝ) : ℤ :=
  ⌊Real.logb 10 x⌋

/-- Base-10 mantissa `α = x / 10^ℓ` (Algorithm 2 line 13, Algorithm 3 line 21). -/
noncomputable def mantissa (x : ℝ) : ℝ :=
  x / (10 : ℝ) ^ mantissaExp x

/-- Mantissa-based MRE threshold `(⌊α⌋ + η) * 10^ℓ` with hyperparameter `η`
(`δ` in Algorithm 2 line 14, `θ` in Algorithm 3 line 22, `main.tex:389, 449`). -/
noncomputable def mreThreshold (η x : ℝ) : ℝ :=
  ((⌊mantissa x⌋ : ℝ) + η) * (10 : ℝ) ^ mantissaExp x

/-- Scientific-notation reconstruction `α * 10^ℓ = x` (`main.tex:404`). -/
theorem mantissa_mul_zpow_eq (x : ℝ) :
    mantissa x * (10 : ℝ) ^ mantissaExp x = x := by
  unfold mantissa
  exact div_mul_cancel₀ x (ne_of_gt (zpow_pos (by norm_num : (0 : ℝ) < 10) _))

/-- For every `x > 0`, the mantissa `α = x / 10^⌊log₁₀ x⌋` satisfies `1 ≤ α < 10`
(`main.tex:404`). -/
theorem one_le_mantissa_and_lt_ten {x : ℝ} (hx : 0 < x) :
    1 ≤ mantissa x ∧ mantissa x < 10 := by
  have h10_pos : (0 : ℝ) < 10 := by norm_num
  have h10_gt1 : (1 : ℝ) < 10 := by norm_num
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ mantissaExp x := zpow_pos h10_pos _
  have hrpow : (10 : ℝ) ^ Real.logb 10 x = x :=
    Real.rpow_logb h10_pos (by norm_num) hx
  have hle : (10 : ℝ) ^ mantissaExp x ≤ x := by
    conv_rhs => rw [← hrpow]
    rw [← Real.rpow_intCast]
    exact (Real.rpow_le_rpow_left_iff h10_gt1).2 (Int.floor_le (Real.logb 10 x))
  have hlt : x < (10 : ℝ) ^ (mantissaExp x + 1) := by
    conv_lhs => rw [← hrpow]
    rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one]
    exact (Real.rpow_lt_rpow_left_iff h10_gt1).2 (Int.lt_floor_add_one (Real.logb 10 x))
  unfold mantissa
  constructor
  · exact (one_le_div hpow_pos).2 hle
  · rw [div_lt_iff₀ hpow_pos]
    have hmul : (10 : ℝ) * (10 : ℝ) ^ mantissaExp x = (10 : ℝ) ^ (mantissaExp x + 1) := by
      rw [zpow_add_one₀ (by norm_num), mul_comm]
    linarith

/-- For every `x > 0`, the integer leading digit satisfies `1 ≤ ⌊α⌋ ≤ 9`. -/
theorem floor_mantissa_bounds {x : ℝ} (hx : 0 < x) :
    1 ≤ ⌊mantissa x⌋ ∧ ⌊mantissa x⌋ ≤ 9 := by
  have h := one_le_mantissa_and_lt_ten hx
  constructor
  · exact Int.le_floor.2 (by exact_mod_cast h.1)
  · have hlt : ⌊mantissa x⌋ < 10 := Int.floor_lt.2 (by exact_mod_cast h.2)
    omega

/-- Exact feasibility characterization for `mreThreshold`:
`x ≤ mreThreshold η x` holds if and only if `Int.fract (mantissa x) ≤ η`. -/
theorem le_mreThreshold_iff (x η : ℝ) :
    x ≤ mreThreshold η x ↔ Int.fract (mantissa x) ≤ η := by
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ mantissaExp x := zpow_pos (by norm_num) _
  unfold mreThreshold
  have hiff : x ≤ ((⌊mantissa x⌋ : ℝ) + η) * (10 : ℝ) ^ mantissaExp x ↔
      mantissa x ≤ (⌊mantissa x⌋ : ℝ) + η := by
    constructor
    · intro h
      have h' : mantissa x * (10 : ℝ) ^ mantissaExp x ≤
          ((⌊mantissa x⌋ : ℝ) + η) * (10 : ℝ) ^ mantissaExp x := by
        rwa [mantissa_mul_zpow_eq]
      exact (mul_le_mul_iff_left₀ hpow_pos).1 h'
    · intro h
      have h' := mul_le_mul_of_nonneg_right h (le_of_lt hpow_pos)
      rwa [mantissa_mul_zpow_eq] at h'
  rw [hiff, Int.fract]
  constructor <;> intro h <;> linarith

/-- Whenever `1 ≤ η` (including the paper's setting `δ = θ = 1`, `main.tex:509`),
`x < mreThreshold η x` holds strictly, guaranteeing a nonempty feasible set. -/
theorem lt_mreThreshold_of_one_le (x : ℝ) {η : ℝ} (hη : 1 ≤ η) :
    x < mreThreshold η x := by
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ mantissaExp x := zpow_pos (by norm_num) _
  have hlt : mantissa x < (⌊mantissa x⌋ : ℝ) + η := by
    have := Int.lt_floor_add_one (mantissa x)
    linarith
  calc x = mantissa x * (10 : ℝ) ^ mantissaExp x := (mantissa_mul_zpow_eq x).symm
    _ < ((⌊mantissa x⌋ : ℝ) + η) * (10 : ℝ) ^ mantissaExp x :=
      mul_lt_mul_of_pos_right hlt hpow_pos

/-- Multiplicative upper bound: for `x > 0` and `η ≥ 0`,
`mreThreshold η x ≤ x + η * 10^ℓ ≤ (1 + η) * x`. -/
theorem mreThreshold_le_mul {x : ℝ} (hx : 0 < x) {η : ℝ} (hη : 0 ≤ η) :
    mreThreshold η x ≤ (1 + η) * x := by
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ mantissaExp x := zpow_pos (by norm_num) _
  have hα := one_le_mantissa_and_lt_ten hx
  have hfl : (⌊mantissa x⌋ : ℝ) ≤ mantissa x := Int.floor_le _
  have hpow_le : (10 : ℝ) ^ mantissaExp x ≤ x := by
    calc (10 : ℝ) ^ mantissaExp x = 1 * (10 : ℝ) ^ mantissaExp x := (one_mul _).symm
      _ ≤ mantissa x * (10 : ℝ) ^ mantissaExp x :=
        mul_le_mul_of_nonneg_right hα.1 (le_of_lt hpow_pos)
      _ = x := mantissa_mul_zpow_eq x
  unfold mreThreshold
  calc ((⌊mantissa x⌋ : ℝ) + η) * (10 : ℝ) ^ mantissaExp x
      ≤ (mantissa x + η) * (10 : ℝ) ^ mantissaExp x :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hpow_pos)
    _ = x + η * (10 : ℝ) ^ mantissaExp x := by
        rw [add_mul, mantissa_mul_zpow_eq]
    _ ≤ x + η * x := by nlinarith
    _ = (1 + η) * x := by ring

/-- Under the paper's default `η = 1` (`main.tex:509`), `mreThreshold 1 x` lies strictly above
`x` and is bounded by both `2 * x` and `10^(ℓ + 1)`. -/
theorem mreThreshold_one_bounds {x : ℝ} (hx : 0 < x) :
    x < mreThreshold 1 x ∧ mreThreshold 1 x ≤ 2 * x ∧
      mreThreshold 1 x ≤ (10 : ℝ) ^ (mantissaExp x + 1) := by
  refine ⟨lt_mreThreshold_of_one_le x (le_refl 1), ?_, ?_⟩
  · simpa [one_add_one_eq_two] using mreThreshold_le_mul hx (by norm_num : (0 : ℝ) ≤ 1)
  · have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ mantissaExp x := zpow_pos (by norm_num) _
    have hfl : (⌊mantissa x⌋ : ℝ) ≤ 9 := by exact_mod_cast (floor_mantissa_bounds hx).2
    unfold mreThreshold
    calc ((⌊mantissa x⌋ : ℝ) + 1) * (10 : ℝ) ^ mantissaExp x
        ≤ 10 * (10 : ℝ) ^ mantissaExp x :=
          mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hpow_pos)
      _ = (10 : ℝ) ^ (mantissaExp x + 1) := by
          rw [zpow_add_one₀ (by norm_num), mul_comm]

/-- `mreThreshold η x` is monotone in the hyperparameter `η`. -/
theorem mreThreshold_mono_param (x : ℝ) {η₁ η₂ : ℝ} (h : η₁ ≤ η₂) :
    mreThreshold η₁ x ≤ mreThreshold η₂ x := by
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ mantissaExp x := zpow_pos (by norm_num) _
  unfold mreThreshold
  exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hpow_pos)

/-- Decade scaling equivariance of `mreThreshold`: scaling `x > 0` by `10^k` scales the
threshold by `10^k`. -/
theorem mreThreshold_mul_zpow_ten {x : ℝ} (hx : 0 < x) (k : ℤ) (η : ℝ) :
    mreThreshold η ((10 : ℝ) ^ k * x) = (10 : ℝ) ^ k * mreThreshold η x := by
  have h10k_pos : (0 : ℝ) < (10 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hlog : Real.logb 10 ((10 : ℝ) ^ k * x) = (k : ℝ) + Real.logb 10 x := by
    rw [Real.logb_mul (ne_of_gt h10k_pos) (ne_of_gt hx), ← Real.rpow_intCast,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hexp : mantissaExp ((10 : ℝ) ^ k * x) = k + mantissaExp x := by
    unfold mantissaExp
    rw [hlog, Int.floor_intCast_add]
  have hman : mantissa ((10 : ℝ) ^ k * x) = mantissa x := by
    unfold mantissa
    rw [hexp, zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0),
      mul_div_mul_left _ _ (ne_of_gt h10k_pos)]
  unfold mreThreshold
  rw [hexp, hman, zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]
  ring

/-- Sharpness of the condition `1 ≤ η` for threshold feasibility: for every `η < 1`, there
exists `x > 0` (in the realistic MRE range `(10⁻⁸, 2·10⁻⁸)`) with `mreThreshold η x < x`. -/
theorem exists_mreThreshold_lt_of_lt_one {η : ℝ} (hη : η < 1) :
    ∃ x : ℝ, 0 < x ∧ mreThreshold η x < x := by
  set t : ℝ := max (1 / 2) ((η + 1) / 2)
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht_lt1 : t < 1 := max_lt (by norm_num) (by linarith)
  have hη_lt : η < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set x : ℝ := (1 + t) * (10 : ℝ) ^ (-8 : ℤ)
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ (-8 : ℤ) := zpow_pos (by norm_num) (-8)
  have hx : 0 < x := mul_pos (by linarith) hpow_pos
  have h1t_ge1 : 1 ≤ 1 + t := by linarith
  have h1t_lt10 : 1 + t < 10 := by linarith
  have hlog1t_ge0 : 0 ≤ Real.logb 10 (1 + t) :=
    Real.logb_nonneg (by norm_num) h1t_ge1
  have hlog1t_lt1 : Real.logb 10 (1 + t) < 1 := by
    have hlt :=
      (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 10) (by linarith) (by norm_num)).2 h1t_lt10
    rwa [Real.logb_self_eq_one (by norm_num)] at hlt
  have hexp : mantissaExp x = -8 := by
    unfold mantissaExp
    have hlogx : Real.logb 10 x = Real.logb 10 (1 + t) + (-8 : ℤ) := by
      dsimp only [x]
      rw [Real.logb_mul (by linarith) (ne_of_gt hpow_pos), ← Real.rpow_intCast,
        Real.logb_rpow (by norm_num) (by norm_num)]
    rw [hlogx, Int.floor_add_intCast]
    have hfl0 : ⌊Real.logb 10 (1 + t)⌋ = 0 :=
      Int.floor_eq_iff.2 ⟨by simpa using hlog1t_ge0, by simpa using hlog1t_lt1⟩
    omega
  have hman : mantissa x = 1 + t := by
    unfold mantissa
    rw [hexp]
    exact mul_div_cancel_right₀ (1 + t) (ne_of_gt hpow_pos)
  have hfl : ⌊mantissa x⌋ = 1 := by
    rw [hman]
    exact Int.floor_eq_iff.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  refine ⟨x, hx, ?_⟩
  unfold mreThreshold
  rw [hexp, hfl]
  dsimp only [x]
  have : ((1 : ℤ) : ℝ) + η < 1 + t := by push_cast; linarith
  exact mul_lt_mul_of_pos_right this hpow_pos

/-! ### Algorithm 2: `GetOptIter` (`alg:optimizing_iteration`, `main.tex:360-393`) -/

/-- Output triple `(I, M[I], T[I])` returned by Algorithm 2 (`GetOptIter`,
`main.tex:371-374, 391`). `iter : Fin iMax` indexes iterations `1, ..., iMax` via
`iterCount := iter.val + 1`. -/
@[ext]
structure OptIterResult (iMax : ℕ) where
  /-- Zero-based optimal iteration index in `Fin iMax`. -/
  iter : Fin iMax
  /-- MRE achieved at iteration `iter`. -/
  mreVal : ℝ
  /-- Accumulated runtime at iteration `iter`. -/
  runtime : ℝ

/-- One-based Newton iteration count `I = iter.val + 1 ∈ {1, ..., iMax}` (`main.tex:380`). -/
def OptIterResult.iterCount {iMax : ℕ} (r : OptIterResult iMax) : ℕ :=
  r.iter.val + 1

/-- Minimum MRE `MRE_min = min(M)` over `1, ..., iMax` (Algorithm 2 line 11,
`main.tex:386`). -/
noncomputable def mreMin {iMax : ℕ} [NeZero iMax] (M : Fin iMax → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty M

/-- `mreMin M` is a lower bound on every entry `M i`. -/
theorem mreMin_le {iMax : ℕ} [NeZero iMax] (M : Fin iMax → ℝ) (i : Fin iMax) :
    mreMin M ≤ M i :=
  Finset.inf'_le M (Finset.mem_univ i)

/-- Some iteration index attains `mreMin M`. -/
theorem exists_mreMin_eq {iMax : ℕ} [NeZero iMax] (M : Fin iMax → ℝ) :
    ∃ i : Fin iMax, M i = mreMin M := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M
  exact ⟨i, hi.symm⟩

/-- `mreMin M > 0` holds if and only if every recorded MRE is strictly positive. -/
theorem mreMin_pos_iff {iMax : ℕ} [NeZero iMax] (M : Fin iMax → ℝ) :
    0 < mreMin M ↔ ∀ i : Fin iMax, 0 < M i := by
  constructor
  · intro h i
    exact lt_of_lt_of_le h (mreMin_le M i)
  · intro h
    obtain ⟨i, hi⟩ := exists_mreMin_eq M
    rw [← hi]
    exact h i

/-- Set of iterations satisfying the mantissa MRE threshold `M[i] ≤ MRE_δ`
(Algorithm 2 line 15, `main.tex:390`). -/
noncomputable def feasibleIters {iMax : ℕ} [NeZero iMax] (M : Fin iMax → ℝ) (δ : ℝ) :
    Finset (Fin iMax) := by
  classical
  exact Finset.univ.filter fun i ↦ M i ≤ mreThreshold δ (mreMin M)

/-- Membership characterization for `feasibleIters`. -/
theorem mem_feasibleIters_iff {iMax : ℕ} [NeZero iMax] (M : Fin iMax → ℝ) (δ : ℝ)
    (i : Fin iMax) :
    i ∈ feasibleIters M δ ↔ M i ≤ mreThreshold δ (mreMin M) := by
  classical
  simp [feasibleIters]

/-- Under `1 ≤ δ`, `feasibleIters M δ` is nonempty (containing every minimizer of `M`). -/
theorem feasibleIters_nonempty {iMax : ℕ} [NeZero iMax] (M : Fin iMax → ℝ)
    {δ : ℝ} (hδ : 1 ≤ δ) :
    (feasibleIters M δ).Nonempty := by
  obtain ⟨i, hi⟩ := exists_mreMin_eq M
  refine ⟨i, (mem_feasibleIters_iff M δ i).2 ?_⟩
  rw [hi]
  exact le_of_lt (lt_mreThreshold_of_one_le (mreMin M) hδ)

/-- Algorithm 2 (`GetOptIter`, lines 11–16, `main.tex:386-391`): returns the smallest
iteration index `I` satisfying `M[I] ≤ MRE_δ`, together with `(M[I], T[I])`, or `none`
when the threshold set is empty. -/
noncomputable def getOptIter {iMax : ℕ} [NeZero iMax] (M T : Fin iMax → ℝ) (δ : ℝ) :
    Option (OptIterResult iMax) := by
  classical
  exact if h : (feasibleIters M δ).Nonempty then
    let i := (feasibleIters M δ).min' h
    some ⟨i, M i, T i⟩
  else
    none

/-- Full correctness and minimality specification of Algorithm 2 (`GetOptIter`,
`main.tex:360-393`): whenever all recorded MREs are positive and `1 ≤ δ`, `getOptIter`
succeeds and returns the unique smallest threshold-feasible iteration `I`, with
`M[I] ≤ MRE_δ ≤ (1 + δ) * MRE_min` and `I ≤ iStar` for every global MRE minimizer `iStar`. -/
theorem getOptIter_spec {iMax : ℕ} [NeZero iMax] {M T : Fin iMax → ℝ}
    (hpos : ∀ i, 0 < M i) {δ : ℝ} (hδ : 1 ≤ δ) :
    ∃ res : OptIterResult iMax,
      getOptIter M T δ = some res ∧
      res.mreVal = M res.iter ∧
      res.runtime = T res.iter ∧
      M res.iter ≤ mreThreshold δ (mreMin M) ∧
      M res.iter ≤ (1 + δ) * mreMin M ∧
      (∀ j : Fin iMax, j < res.iter → mreThreshold δ (mreMin M) < M j) ∧
      (∀ iStar : Fin iMax, M iStar = mreMin M → res.iter ≤ iStar) := by
  have hmpos : 0 < mreMin M := (mreMin_pos_iff M).2 hpos
  have hne : (feasibleIters M δ).Nonempty := feasibleIters_nonempty M hδ
  classical
  set i := (feasibleIters M δ).min' hne
  refine ⟨⟨i, M i, T i⟩, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [getOptIter, hne, i]
  · exact (mem_feasibleIters_iff M δ i).1 (Finset.min'_mem _ hne)
  · exact le_trans ((mem_feasibleIters_iff M δ i).1 (Finset.min'_mem _ hne))
      (mreThreshold_le_mul hmpos (by linarith))
  · intro j hj
    by_contra hle
    push Not at hle
    have hjmem : j ∈ feasibleIters M δ := (mem_feasibleIters_iff M δ j).2 hle
    exact not_le_of_gt hj (Finset.min'_le _ j hjmem)
  · intro iStar hiStar
    have hmem : iStar ∈ feasibleIters M δ := by
      rw [mem_feasibleIters_iff, hiStar]
      exact le_of_lt (lt_mreThreshold_of_one_le (mreMin M) hδ)
    exact Finset.min'_le _ iStar hmem

/-- Runtime optimality of Algorithm 2 (`GetOptIter`): because accumulated elapsed time
`T[i] = Since(Start)` (`main.tex:383`) is monotone nondecreasing in `i`, the returned
iteration `I` minimizes runtime among all threshold-feasible iterations. -/
theorem getOptIter_time_optimal {iMax : ℕ} [NeZero iMax] {M T : Fin iMax → ℝ}
    {δ : ℝ} {res : OptIterResult iMax} (hres : getOptIter M T δ = some res)
    (hT : Monotone T) :
    ∀ j : Fin iMax, M j ≤ mreThreshold δ (mreMin M) → res.runtime ≤ T j := by
  classical
  unfold getOptIter at hres
  split_ifs at hres with hne
  injection hres with hEq
  subst hEq
  intro j hj
  exact hT (Finset.min'_le _ j ((mem_feasibleIters_iff M δ j).2 hj))

/-- Hyperparameter monotonicity of Algorithm 2: loosening `δ` (`1 ≤ δ₁ ≤ δ₂`) weakly
reduces both the selected iteration count `I` and (under monotone `T`) the runtime `T[I]`. -/
theorem getOptIter_antitone_delta {iMax : ℕ} [NeZero iMax] {M T : Fin iMax → ℝ}
    {δ₁ δ₂ : ℝ} {res₁ res₂ : OptIterResult iMax}
    (h1 : getOptIter M T δ₁ = some res₁) (h2 : getOptIter M T δ₂ = some res₂)
    (hδ : δ₁ ≤ δ₂) :
    res₂.iter ≤ res₁.iter ∧ (Monotone T → res₂.runtime ≤ res₁.runtime) := by
  classical
  unfold getOptIter at h1 h2
  split_ifs at h1 with hne1
  split_ifs at h2 with hne2
  injection h1 with hEq1
  injection h2 with hEq2
  subst hEq1
  subst hEq2
  have hsub : feasibleIters M δ₁ ⊆ feasibleIters M δ₂ := by
    intro i hi
    rw [mem_feasibleIters_iff] at hi ⊢
    exact le_trans hi (mreThreshold_mono_param (mreMin M) hδ)
  have hle : (feasibleIters M δ₂).min' hne2 ≤ (feasibleIters M δ₁).min' hne1 :=
    Finset.min'_le _ _ (hsub (Finset.min'_mem _ hne1))
  exact ⟨hle, fun hT ↦ hT hle⟩

/-- Concrete sharpness witness showing that Algorithm 2's feasible set can be empty when
`δ < 1`: for `M = ![1.75e-8, 2.0e-8, 3.0e-8]` and `δ = 1 / 2`, `getOptIter` returns
`none`. -/
theorem getOptIter_none_sharpness :
    ∃ (M T : Fin 3 → ℝ), (∀ i, 0 < M i) ∧ getOptIter M T (1 / 2) = none := by
  set x : ℝ := (7 / 4 : ℝ) * (10 : ℝ) ^ (-8 : ℤ)
  have hpow : (0 : ℝ) < (10 : ℝ) ^ (-8 : ℤ) := zpow_pos (by norm_num) (-8)
  have hx : 0 < x := mul_pos (by norm_num) hpow
  let M : Fin 3 → ℝ := ![x, 2 * x, 3 * x]
  let T : Fin 3 → ℝ := ![1, 2, 3]
  have hMpos : ∀ i : Fin 3, 0 < M i := by
    intro i
    fin_cases i <;> simp [M] <;> linarith
  have hmin : mreMin M = x := by
    apply le_antisymm
    · exact mreMin_le M 0
    · obtain ⟨i, hi⟩ := exists_mreMin_eq M
      rw [← hi]
      fin_cases i <;> simp [M] <;> linarith
  have hexp : mantissaExp x = -8 := by
    unfold mantissaExp
    have hlogx : Real.logb 10 x = Real.logb 10 (7 / 4) + (-8 : ℤ) := by
      dsimp only [x]
      rw [Real.logb_mul (by norm_num) (ne_of_gt hpow), ← Real.rpow_intCast,
        Real.logb_rpow (by norm_num) (by norm_num)]
    have hge0 : 0 ≤ Real.logb 10 (7 / 4) := Real.logb_nonneg (by norm_num) (by norm_num)
    have hlt1 : Real.logb 10 (7 / 4) < 1 := by
      have h :=
        (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 10) (by norm_num) (by norm_num)).2
          (by norm_num : (7 / 4 : ℝ) < 10)
      rwa [Real.logb_self_eq_one (by norm_num)] at h
    rw [hlogx, Int.floor_add_intCast]
    have hfl0 : ⌊Real.logb 10 (7 / 4)⌋ = 0 :=
      Int.floor_eq_iff.2 ⟨by simpa using hge0, by simpa using hlt1⟩
    omega
  have hman : mantissa x = 7 / 4 := by
    unfold mantissa
    rw [hexp]
    exact mul_div_cancel_right₀ (7 / 4) (ne_of_gt hpow)
  have hfl : ⌊mantissa x⌋ = 1 := by
    rw [hman]
    exact Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩
  have hthresh : mreThreshold (1 / 2) (mreMin M) < x := by
    rw [hmin]
    unfold mreThreshold
    rw [hexp, hfl]
    dsimp only [x]
    have : ((1 : ℤ) : ℝ) + 1 / 2 < 7 / 4 := by norm_num
    exact mul_lt_mul_of_pos_right this hpow
  refine ⟨M, T, hMpos, ?_⟩
  classical
  have hempty : ¬ (feasibleIters M (1 / 2)).Nonempty := by
    rintro ⟨i, hi⟩
    rw [mem_feasibleIters_iff] at hi
    have hle : x ≤ M i := hmin ▸ mreMin_le M i
    exact lt_irrefl x (lt_of_le_of_lt (le_trans hle hi) hthresh)
  unfold getOptIter
  simp only [hempty, ↓reduceDIte]

/-! ### Algorithm 3: `OptimizeParams` (`alg:optimizing_params`, `main.tex:410-463`) -/

/-- Candidate entry `(d, c, i, m, t)` stored in `D[l]` by Algorithm 3 lines 11 & 16
(`main.tex:430, 438, 443`). -/
@[ext]
structure ParamCandidate where
  /-- Chebyshev degree exponent `d_e` (polynomial degree is `2^{d_e} - 2`). -/
  degExp : ℕ
  /-- Pre-BTS indicator `c` (`false` = `c = 0`, `true` = `c = 1`). -/
  preBTS : Bool
  /-- Optimal Newton iteration count `i` returned by `GetOptIter`. -/
  iter : ℕ
  /-- Mean Relative Error `m` achieved by `(2^{d_e} - 2, c, i)`. -/
  mreVal : ℝ
  /-- Execution time `t` achieved by `(2^{d_e} - 2, c, i)`. -/
  runtime : ℝ

/-- Chebyshev polynomial degree `2^{degExp} - 2` of a candidate (`main.tex:437`). -/
def ParamCandidate.degree (e : ParamCandidate) : ℕ :=
  chebDegree e.degExp

/-- Minimum MRE `m_min = min { m | (d, c, i, m, t) ∈ D[l] }` over a nonempty candidate list
(Algorithm 3 line 19, `main.tex:446`). -/
noncomputable def listMinMRE : (D : List ParamCandidate) → D ≠ [] → ℝ
  | [e], _ => e.mreVal
  | e :: e' :: rest, _ => min e.mreVal (listMinMRE (e' :: rest) (List.cons_ne_nil _ _))

/-- `listMinMRE` is at most the MRE of every candidate in `D`. -/
theorem listMinMRE_le :
    ∀ (D : List ParamCandidate) (hD : D ≠ []) {e : ParamCandidate},
      e ∈ D → listMinMRE D hD ≤ e.mreVal
  | [a], _, e, he => by
    have h : e = a := List.mem_singleton.1 he
    subst h
    exact le_refl _
  | a :: b :: rest, _, e, he => by
    simp only [listMinMRE]
    rcases List.mem_cons.1 he with rfl | htail
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _)
        (listMinMRE_le (b :: rest) (List.cons_ne_nil _ _) htail)

/-- Some candidate in `D` attains `listMinMRE D hD`. -/
theorem exists_listMinMRE_eq :
    ∀ (D : List ParamCandidate) (hD : D ≠ []),
      ∃ e ∈ D, e.mreVal = listMinMRE D hD
  | [a], _ => ⟨a, List.mem_singleton_self a, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨e, he, hEq⟩ := exists_listMinMRE_eq (b :: rest) (List.cons_ne_nil _ _)
    simp only [listMinMRE]
    by_cases hle : a.mreVal ≤ listMinMRE (b :: rest) (List.cons_ne_nil _ _)
    · exact ⟨a, List.mem_cons_self, (min_eq_left hle).symm⟩
    · exact ⟨e, List.mem_cons_of_mem a he, by rw [hEq, min_eq_right (le_of_not_ge hle)]⟩

/-- `listMinMRE D hD > 0` when every candidate in `D` has strictly positive MRE. -/
theorem listMinMRE_pos {D : List ParamCandidate} (hD : D ≠ [])
    (hpos : ∀ e ∈ D, 0 < e.mreVal) :
    0 < listMinMRE D hD := by
  obtain ⟨e, he, hEq⟩ := exists_listMinMRE_eq D hD
  rw [← hEq]
  exact hpos e he

/-- Deterministic left-to-right runtime minimizer (`argmin_t`) over a candidate list
(Algorithm 3 lines 23 & 25, `main.tex:451, 455`). -/
noncomputable def selectMinRuntime : List ParamCandidate → Option ParamCandidate
  | [] => none
  | e :: rest =>
    match selectMinRuntime rest with
    | none => some e
    | some best => if e.runtime ≤ best.runtime then some e else some best

/-- Every nonempty candidate list yields a runtime-optimal member under `selectMinRuntime`. -/
theorem selectMinRuntime_spec :
    ∀ (D : List ParamCandidate), D ≠ [] →
      ∃ best ∈ D, selectMinRuntime D = some best ∧ ∀ e ∈ D, best.runtime ≤ e.runtime
  | [], hD => absurd rfl hD
  | [a], _ =>
    ⟨a, List.mem_singleton_self a, rfl, fun e he ↦ by
      rw [List.mem_singleton.1 he]⟩
  | a :: b :: rest, _ => by
    obtain ⟨best, hbest_mem, hbest_eq, hbest_min⟩ :=
      selectMinRuntime_spec (b :: rest) (List.cons_ne_nil _ _)
    by_cases hle : a.runtime ≤ best.runtime
    · refine ⟨a, List.mem_cons_self, ?_, fun e he ↦ ?_⟩
      · rw [selectMinRuntime, hbest_eq]
        simp only [hle, ↓reduceIte]
      · rcases List.mem_cons.1 he with rfl | htail
        · exact le_refl _
        · exact le_trans hle (hbest_min e htail)
    · refine ⟨best, List.mem_cons_of_mem a hbest_mem, ?_, fun e he ↦ ?_⟩
      · rw [selectMinRuntime, hbest_eq]
        simp only [hle, ↓reduceIte]
      · rcases List.mem_cons.1 he with rfl | htail
        · exact le_of_not_ge hle
        · exact hbest_min e htail

/-- Candidate list `D[l]` constructed by Algorithm 3 lines 7–17 (`main.tex:434-445`) at
input ciphertext level `l`, given degree exponent range `[dMin, dMax]` and a profiling
oracle `profile l dExp preBTS = (i, m, t)` representing `GetOptIter`. -/
def candidatesAtLevel (cfg : CKKSLevelConfig) (dMin dMax : ℕ)
    (profile : ℕ → ℕ → Bool → ℕ × ℝ × ℝ) (l : ℕ) : List ParamCandidate :=
  (List.range' dMin (if dMin ≤ dMax then dMax - dMin + 1 else 0)).flatMap fun dExp ↦
    let c0 : List ParamCandidate :=
      if noPreBTSAllowed cfg l then
        let res := profile l dExp false
        [⟨dExp, false, res.1, res.2.1, res.2.2⟩]
      else []
    let c1 : List ParamCandidate :=
      if preBTSAllowed cfg l then
        let res := profile l dExp true
        [⟨dExp, true, res.1, res.2.1, res.2.2⟩]
      else []
    c0 ++ c1

/-- Exact candidate count at level `l` in Algorithm 3 (`main.tex:434-445`). -/
theorem candidatesAtLevel_length (cfg : CKKSLevelConfig) (dMin dMax : ℕ)
    (profile : ℕ → ℕ → Bool → ℕ × ℝ × ℝ) (l : ℕ) :
    (candidatesAtLevel cfg dMin dMax profile l).length =
      (if dMin ≤ dMax then dMax - dMin + 1 else 0) *
        ((if noPreBTSAllowed cfg l then 1 else 0) +
          (if preBTSAllowed cfg l then 1 else 0)) := by
  unfold candidatesAtLevel
  rw [List.length_flatMap]
  have hconst : ∀ dExp ∈ List.range' dMin (if dMin ≤ dMax then dMax - dMin + 1 else 0),
      ((if noPreBTSAllowed cfg l then
          let res := profile l dExp false
          [ParamCandidate.mk dExp false res.1 res.2.1 res.2.2]
        else []) ++
       (if preBTSAllowed cfg l then
          let res := profile l dExp true
          [ParamCandidate.mk dExp true res.1 res.2.1 res.2.2]
        else [])).length =
      (if noPreBTSAllowed cfg l then 1 else 0) + (if preBTSAllowed cfg l then 1 else 0) := by
    intro dExp _
    rw [List.length_append]
    split_ifs <;> simp
  rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, List.length_range',
    smul_eq_mul]

/-- Under a well-formed CKKS configuration (`l_{BTS} + 4 ≤ l_{afterBTS}`) and
`dMin ≤ dMax`, Algorithm 3 produces a nonempty candidate set `D[l]` at every profiled
ciphertext level `l ∈ [l_{BTS} + 1, l_{max}]` (`main.tex:478`). -/
theorem candidatesAtLevel_nonempty {cfg : CKKSLevelConfig} (hcfg : cfg.WellFormed)
    {dMin dMax : ℕ} (hd : dMin ≤ dMax) (profile : ℕ → ℕ → Bool → ℕ × ℝ × ℝ)
    {l : ℕ} (hl : l ∈ profiledLevels cfg) :
    candidatesAtLevel cfg dMin dMax profile l ≠ [] := by
  intro hempty
  have hlen := candidatesAtLevel_length cfg dMin dMax profile l
  rw [hempty, List.length_nil] at hlen
  simp only [hd, ↓reduceIte] at hlen
  have hcov := (profiledLevels_covered_iff hcfg.lBTS_add_two_le_lMax).2 hcfg.coverage l hl
  have hpos_deg : 0 < dMax - dMin + 1 := by omega
  have hpos_mode : 0 < (if noPreBTSAllowed cfg l then 1 else 0) +
      (if preBTSAllowed cfg l then 1 else 0) := by
    rcases hcov with h0 | h1
    · simp [h0]
    · simp [h1]
  have hprod : 0 < (dMax - dMin + 1) *
      ((if noPreBTSAllowed cfg l then 1 else 0) + (if preBTSAllowed cfg l then 1 else 0)) :=
    Nat.mul_pos hpos_deg hpos_mode
  omega

/-- Every candidate generated by `candidatesAtLevel` at a high-only level has `preBTS = false`
(`c = 0`, `main.tex:510`). -/
theorem candidatesAtLevel_preBTS_false_of_highOnly {cfg : CKKSLevelConfig}
    {dMin dMax : ℕ} {profile : ℕ → ℕ → Bool → ℕ × ℝ × ℝ} {l : ℕ}
    (hl : l ∈ highOnlyLevels cfg) {e : ParamCandidate}
    (he : e ∈ candidatesAtLevel cfg dMin dMax profile l) :
    e.preBTS = false := by
  have hnot1 : ¬ preBTSAllowed cfg l := (mem_highOnlyLevels_iff.1 hl).2.2
  unfold candidatesAtLevel at he
  rw [List.mem_flatMap] at he
  obtain ⟨dExp, _, hmem⟩ := he
  simp only [hnot1, ↓reduceIte, List.append_nil] at hmem
  split_ifs at hmem with h0
  · rw [List.mem_singleton] at hmem
    rw [hmem]
  · simp at hmem

/-- Every candidate generated by `candidatesAtLevel` at a low-only level has `preBTS = true`
(`c = 1`, `main.tex:510`). -/
theorem candidatesAtLevel_preBTS_true_of_lowOnly {cfg : CKKSLevelConfig}
    {dMin dMax : ℕ} {profile : ℕ → ℕ → Bool → ℕ × ℝ × ℝ} {l : ℕ}
    (hl : l ∈ lowOnlyLevels cfg) {e : ParamCandidate}
    (he : e ∈ candidatesAtLevel cfg dMin dMax profile l) :
    e.preBTS = true := by
  have hnot0 : ¬ noPreBTSAllowed cfg l := (mem_lowOnlyLevels_iff.1 hl).2.1
  unfold candidatesAtLevel at he
  rw [List.mem_flatMap] at he
  obtain ⟨dExp, _, hmem⟩ := he
  simp only [hnot0, ↓reduceIte, List.nil_append] at hmem
  split_ifs at hmem with h1
  · rw [List.mem_singleton] at hmem
    rw [hmem]
  · simp at hmem

/-- Total number of `GetOptIter` invocations executed by Algorithm 3 across all profiled
ciphertext levels (`main.tex:433-445, 942`). -/
theorem totalEvaluations_eq (cfg : CKKSLevelConfig) {dMin dMax : ℕ} (hd : dMin ≤ dMax)
    (profile : ℕ → ℕ → Bool → ℕ × ℝ × ℝ) :
    (∑ l ∈ profiledLevels cfg, (candidatesAtLevel cfg dMin dMax profile l).length) =
      (dMax - dMin + 1) * modePairCount cfg := by
  simp only [candidatesAtLevel_length, hd, ↓reduceIte, modePairCount_eq_sum, Finset.mul_sum]

/-- Exact total `GetOptIter` evaluations for `d_e ∈ {4, ..., 9}` (`main.tex:495, 942`):
`108` on Lattigo (`11` levels, `18` mode pairs) and `84` on HEaaN FGb (`9` levels, `14`
mode pairs). -/
theorem totalEvaluations_lattigo_and_heaanFGb (profile : ℕ → ℕ → Bool → ℕ × ℝ × ℝ) :
    (∑ l ∈ profiledLevels lattigoConfig,
      (candidatesAtLevel lattigoConfig 4 9 profile l).length) = 108 ∧
    (∑ l ∈ profiledLevels heaanFGbConfig,
      (candidatesAtLevel heaanFGbConfig 4 9 profile l).length) = 84 := by
  rw [totalEvaluations_eq lattigoConfig (by omega), totalEvaluations_eq heaanFGbConfig (by omega),
    lattigo_mode_counts.2.2.2.2, heaanFGb_mode_counts.2.2.2.2]
  exact ⟨by decide, by decide⟩

/-- Selection step (Algorithm 3 lines 19–27, `main.tex:446-457`): given candidate list `D`
at level `l` and threshold hyperparameter `θ`, returns `(u₁, u₂)` where `u₁` minimizes
runtime subject to `m ≤ m_θ` (accuracy-prioritized) and `u₂` minimizes runtime globally
(speed-prioritized). -/
noncomputable def selectLevelParams (D : List ParamCandidate) (θ : ℝ) :
    Option (ParamCandidate × ParamCandidate) := by
  classical
  exact if hD : D ≠ [] then
    let mMin := listMinMRE D hD
    let mTheta := mreThreshold θ mMin
    let constrained := D.filter fun e ↦ decide (e.mreVal ≤ mTheta)
    match selectMinRuntime constrained, selectMinRuntime D with
    | some u₁, some u₂ => some (u₁, u₂)
    | _, _ => none
  else
    none

/-- End-to-end Algorithm 3 (`alg:optimizing_params`, `main.tex:410-463`) returning the
accuracy-prioritized and speed-prioritized pair `R[l] = [u₁, u₂]` at level `l`. -/
noncomputable def optimizeParams (cfg : CKKSLevelConfig) (dMin dMax : ℕ)
    (profile : ℕ → ℕ → Bool → ℕ × ℝ × ℝ) (θ : ℝ) (l : ℕ) :
    Option (ParamCandidate × ParamCandidate) :=
  selectLevelParams (candidatesAtLevel cfg dMin dMax profile l) θ

/-- Full optimality specification of Algorithm 3's level selection (`main.tex:446-457,
480-489`): whenever `D ≠ []`, all candidate MREs are strictly positive, and `1 ≤ θ`,
`selectLevelParams D θ` returns `some (u₁, u₂)` such that:
1. `u₁ ∈ D` and `u₂ ∈ D`;
2. `u₁.mreVal ≤ mreThreshold θ m_min ≤ (1 + θ) * m_min`;
3. `u₁` minimizes runtime among all candidates in `D` with `m ≤ mreThreshold θ m_min`;
4. `u₂` minimizes runtime globally over all candidates in `D`. -/
theorem selectLevelParams_spec {D : List ParamCandidate} (hD : D ≠ [])
    (hpos : ∀ e ∈ D, 0 < e.mreVal) {θ : ℝ} (hθ : 1 ≤ θ) :
    ∃ u₁ u₂ : ParamCandidate,
      selectLevelParams D θ = some (u₁, u₂) ∧
      u₁ ∈ D ∧ u₂ ∈ D ∧
      u₁.mreVal ≤ mreThreshold θ (listMinMRE D hD) ∧
      u₁.mreVal ≤ (1 + θ) * listMinMRE D hD ∧
      (∀ e ∈ D, e.mreVal ≤ mreThreshold θ (listMinMRE D hD) → u₁.runtime ≤ e.runtime) ∧
      (∀ e ∈ D, u₂.runtime ≤ e.runtime) := by
  classical
  set mMin := listMinMRE D hD
  set mTheta := mreThreshold θ mMin
  set constrained := D.filter fun e ↦ decide (e.mreVal ≤ mTheta)
  have hmpos : 0 < mMin := listMinMRE_pos hD hpos
  have hcon_ne : constrained ≠ [] := by
    obtain ⟨eMin, heMin, hEq⟩ := exists_listMinMRE_eq D hD
    have hlt : eMin.mreVal ≤ mTheta := by
      rw [hEq]
      exact le_of_lt (lt_mreThreshold_of_one_le mMin hθ)
    intro hempty
    have hmem : eMin ∈ constrained := List.mem_filter.2 ⟨heMin, by simp [hlt]⟩
    rw [hempty] at hmem
    simp at hmem
  obtain ⟨u₁, hu₁_mem, hu₁_eq, hu₁_min⟩ := selectMinRuntime_spec constrained hcon_ne
  obtain ⟨u₂, hu₂_mem, hu₂_eq, hu₂_min⟩ := selectMinRuntime_spec D hD
  have hu₁_in : u₁ ∈ D ∧ u₁.mreVal ≤ mTheta := by
    have h := List.mem_filter.1 hu₁_mem
    exact ⟨h.1, by simpa using h.2⟩
  refine ⟨u₁, u₂, ?_, hu₁_in.1, hu₂_mem, hu₁_in.2,
    le_trans hu₁_in.2 (mreThreshold_le_mul hmpos (by linarith)), ?_, hu₂_min⟩
  · unfold selectLevelParams
    simp [hD, mMin, mTheta, constrained, hu₁_eq, hu₂_eq]
  · intro e he hemre
    have hmem : e ∈ constrained := List.mem_filter.2 ⟨he, by simp [hemre]⟩
    exact hu₁_min e hmem

/-- Accuracy–speed trade-off theorem for Algorithm 3 (`main.tex:341-344, 488-489`):
1. `u₂.runtime ≤ u₁.runtime` (speed-prioritized is always at least as fast);
2. If `u₂.mreVal ≤ m_θ`, then `u₁.runtime = u₂.runtime` (zero speed overhead for accuracy);
3. If `u₂.runtime < u₁.runtime`, then `u₁.mreVal ≤ m_θ < u₂.mreVal` (strict speedup
   requires crossing the MRE threshold `m_θ`). -/
theorem accuracy_speed_tradeoff {D : List ParamCandidate} (hD : D ≠ [])
    (hpos : ∀ e ∈ D, 0 < e.mreVal) {θ : ℝ} (hθ : 1 ≤ θ)
    {u₁ u₂ : ParamCandidate} (hsel : selectLevelParams D θ = some (u₁, u₂)) :
    u₂.runtime ≤ u₁.runtime ∧
      (u₂.mreVal ≤ mreThreshold θ (listMinMRE D hD) → u₁.runtime = u₂.runtime) ∧
      (u₂.runtime < u₁.runtime →
        u₁.mreVal ≤ mreThreshold θ (listMinMRE D hD) ∧
          mreThreshold θ (listMinMRE D hD) < u₂.mreVal) := by
  obtain ⟨u₁', u₂', hsel', hu₁_in, hu₂_in, hu₁_mre, _, hu₁_min, hu₂_min⟩ :=
    selectLevelParams_spec hD hpos hθ
  rw [hsel] at hsel'
  injection hsel' with hpair
  cases hpair
  refine ⟨hu₂_min u₁ hu₁_in, ?_, ?_⟩
  · intro hfeas
    exact le_antisymm (hu₁_min u₂ hu₂_in hfeas) (hu₂_min u₁ hu₁_in)
  · intro hlt
    refine ⟨hu₁_mre, ?_⟩
    by_contra hle
    push Not at hle
    have := hu₁_min u₂ hu₂_in hle
    linarith

/-- Dominance over any static fixed-parameter baseline (such as PP-STAT's fixed
`d = 2^9 - 2, c = 0`, `main.tex:190, 278`): if `base ∈ D`, then `u₂` is never slower than
`base`, and whenever `base` satisfies the accuracy threshold `m_θ`, `u₁` is also never
slower than `base`. -/
theorem hedap_dominates_fixed_baseline {D : List ParamCandidate} (hD : D ≠ [])
    (hpos : ∀ e ∈ D, 0 < e.mreVal) {θ : ℝ} (hθ : 1 ≤ θ)
    {u₁ u₂ base : ParamCandidate} (hsel : selectLevelParams D θ = some (u₁, u₂))
    (hbase : base ∈ D) :
    u₂.runtime ≤ base.runtime ∧
      (base.mreVal ≤ mreThreshold θ (listMinMRE D hD) → u₁.runtime ≤ base.runtime) := by
  obtain ⟨u₁', u₂', hsel', _, _, _, _, hu₁_min, hu₂_min⟩ :=
    selectLevelParams_spec hD hpos hθ
  rw [hsel] at hsel'
  injection hsel' with hpair
  cases hpair
  exact ⟨hu₂_min base hbase, fun hfeas ↦ hu₁_min base hbase hfeas⟩

/-- Hyperparameter monotonicity of Algorithm 3: increasing `θ` (`1 ≤ θ₁ ≤ θ₂`) weakly
decreases the runtime of the accuracy-prioritized solution `u₁`. -/
theorem selectLevelParams_u1_antitone_theta {D : List ParamCandidate} (hD : D ≠ [])
    (hpos : ∀ e ∈ D, 0 < e.mreVal) {θ₁ θ₂ : ℝ} (hθ₁ : 1 ≤ θ₁) (hθ : θ₁ ≤ θ₂)
    {u₁ u₂ v₁ v₂ : ParamCandidate}
    (h1 : selectLevelParams D θ₁ = some (u₁, u₂))
    (h2 : selectLevelParams D θ₂ = some (v₁, v₂)) :
    v₁.runtime ≤ u₁.runtime := by
  obtain ⟨u₁', u₂', h1', hu₁_in, _, hu₁_mre, _, _, _⟩ := selectLevelParams_spec hD hpos hθ₁
  rw [h1] at h1'
  injection h1' with hp1
  cases hp1
  obtain ⟨v₁', v₂', h2', _, _, _, _, hv₁_min, _⟩ :=
    selectLevelParams_spec hD hpos (le_trans hθ₁ hθ)
  rw [h2] at h2'
  injection h2' with hp2
  cases hp2
  exact hv₁_min u₁ hu₁_in (le_trans hu₁_mre (mreThreshold_mono_param _ hθ))

/-- End-to-end well-definedness of `optimizeParams` across every profiled level `l` of a
well-formed CKKS configuration (`main.tex:410-463, 478`). -/
theorem optimizeParams_isSome {cfg : CKKSLevelConfig} (hcfg : cfg.WellFormed)
    {dMin dMax : ℕ} (hd : dMin ≤ dMax) {profile : ℕ → ℕ → Bool → ℕ × ℝ × ℝ}
    (hpos : ∀ l dExp c, 0 < (profile l dExp c).2.1) {θ : ℝ} (hθ : 1 ≤ θ)
    {l : ℕ} (hl : l ∈ profiledLevels cfg) :
    ∃ u₁ u₂ : ParamCandidate, optimizeParams cfg dMin dMax profile θ l = some (u₁, u₂) := by
  have hne := candidatesAtLevel_nonempty hcfg hd profile hl
  have hDpos : ∀ e ∈ candidatesAtLevel cfg dMin dMax profile l, 0 < e.mreVal := by
    intro e he
    unfold candidatesAtLevel at he
    rw [List.mem_flatMap] at he
    obtain ⟨dExp, _, hmem⟩ := he
    rcases List.mem_append.1 hmem with h0 | h1
    · split_ifs at h0 with hc0
      · rw [List.mem_singleton] at h0
        rw [h0]
        exact hpos l dExp false
      · simp at h0
    · split_ifs at h1 with hc1
      · rw [List.mem_singleton] at h1
        rw [h1]
        exact hpos l dExp true
      · simp at h1
  obtain ⟨u₁, u₂, hsel, _⟩ := selectLevelParams_spec hne hDpos hθ
  exact ⟨u₁, u₂, hsel⟩

/-- Concrete non-degenerate witness reproducing the Lattigo level-7 accuracy–speed trade-off
from Table 2 (`main.tex:557-558`) with `d_e ∈ {4, ..., 9}` and `θ = 1`: Algorithm 3 returns
`u₁` (`d = 2^6 - 2, c = 0, i = 8`) for accuracy and `u₂` (`d = 2^5 - 2, c = 1, i = 5`) for
speed, with strictly lower runtime `u₂.runtime < u₁.runtime` and strictly lower MRE
`u₁.mreVal < u₂.mreVal`. -/
theorem hedap_level7_tradeoff_witness :
    ∃ (profile : ℕ → ℕ → Bool → ℕ × ℝ × ℝ) (u₁ u₂ : ParamCandidate),
      (∀ l dExp c, 0 < (profile l dExp c).2.1) ∧
      optimizeParams lattigoConfig 4 9 profile 1 7 = some (u₁, u₂) ∧
      u₁.degExp = 6 ∧ u₁.preBTS = false ∧ u₁.iter = 8 ∧
      u₂.degExp = 5 ∧ u₂.preBTS = true ∧ u₂.iter = 5 ∧
      u₂.runtime < u₁.runtime ∧ u₁.mreVal < u₂.mreVal := by
  let profile : ℕ → ℕ → Bool → ℕ × ℝ × ℝ := fun _ dExp preBTS ↦
    if !preBTS then
      if dExp = 6 then (8, (681 / 100 : ℝ) * (10 : ℝ) ^ (-9 : ℤ), 13614 / 100)
      else (6, (690 / 100 : ℝ) * (10 : ℝ) ^ (-9 : ℤ), 14500 / 100)
    else
      if dExp = 5 then (5, (273 / 100 : ℝ) * (10 : ℝ) ^ (-4 : ℤ), 9030 / 100)
      else (4, (280 / 100 : ℝ) * (10 : ℝ) ^ (-4 : ℤ), 9500 / 100)
  have hpow9 : (0 : ℝ) < (10 : ℝ) ^ (-9 : ℤ) := zpow_pos (by norm_num) (-9)
  have hpow4 : (0 : ℝ) < (10 : ℝ) ^ (-4 : ℤ) := zpow_pos (by norm_num) (-4)
  have hpos : ∀ l dExp c, 0 < (profile l dExp c).2.1 := by
    intro _ dExp c
    cases c <;> simp only [profile, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true]
    · split_ifs <;> positivity
    · split_ifs <;> positivity
  have hl7 : 7 ∈ profiledLevels lattigoConfig := mem_profiledLevels_iff.2 (by decide)
  obtain ⟨u₁, u₂, hopt⟩ :=
    optimizeParams_isSome lattigoConfig_wellFormed (by omega : 4 ≤ 9) hpos (le_refl 1) hl7
  set D := candidatesAtLevel lattigoConfig 4 9 profile 7
  have hDne : D ≠ [] :=
    candidatesAtLevel_nonempty lattigoConfig_wellFormed (by omega : 4 ≤ 9) profile hl7
  have hDpos : ∀ e ∈ D, 0 < e.mreVal := by
    intro e he
    unfold D candidatesAtLevel at he
    rw [List.mem_flatMap] at he
    obtain ⟨dExp, _, hmem⟩ := he
    rcases List.mem_append.1 hmem with h0 | h1
    · split_ifs at h0
      · rw [List.mem_singleton] at h0; rw [h0]; exact hpos 7 dExp false
      · simp at h0
    · split_ifs at h1
      · rw [List.mem_singleton] at h1; rw [h1]; exact hpos 7 dExp true
      · simp at h1
  obtain ⟨u₁', u₂', hsel', hu₁_in, hu₂_in, hu₁_mre, _, hu₁_min, hu₂_min⟩ :=
    selectLevelParams_spec hDne hDpos (le_refl 1)
  have hopt' : selectLevelParams D 1 = some (u₁, u₂) := hopt
  rw [hopt'] at hsel'
  injection hsel' with hpair
  cases hpair
  have hno0 : noPreBTSAllowed lattigoConfig 7 := (noPreBTSAllowed_iff lattigoConfig 7).2 (by decide)
  have hpre1 : preBTSAllowed lattigoConfig 7 := (preBTSAllowed_iff lattigoConfig 7).2 (by decide)
  have he6 : ParamCandidate.mk 6 false 8
      ((681 / 100 : ℝ) * (10 : ℝ) ^ (-9 : ℤ)) (13614 / 100) ∈ D := by
    unfold D candidatesAtLevel
    rw [List.mem_flatMap]
    refine ⟨6, by decide, ?_⟩
    simp [hno0, hpre1, profile]
  have he5 : ParamCandidate.mk 5 true 5
      ((273 / 100 : ℝ) * (10 : ℝ) ^ (-4 : ℤ)) (9030 / 100) ∈ D := by
    unfold D candidatesAtLevel
    rw [List.mem_flatMap]
    refine ⟨5, by decide, ?_⟩
    simp [hno0, hpre1, profile]
  have hmin_eq : listMinMRE D hDne = (681 / 100 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
    apply le_antisymm
    · exact listMinMRE_le D hDne he6
    · obtain ⟨e, he, hEq⟩ := exists_listMinMRE_eq D hDne
      rw [← hEq]
      unfold D candidatesAtLevel at he
      rw [List.mem_flatMap] at he
      obtain ⟨dExp, _, hmem⟩ := he
      simp only [hno0, hpre1, ↓reduceIte] at hmem
      rcases List.mem_append.1 hmem with h0 | h1
      · rw [List.mem_singleton] at h0
        rw [h0]
        simp only [profile, Bool.not_false, ↓reduceIte]
        split_ifs
        · exact le_refl _
        · exact mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hpow9)
      · rw [List.mem_singleton] at h1
        rw [h1]
        simp only [profile, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hrel : (10 : ℝ) ^ (-9 : ℤ) ≤ (10 : ℝ) ^ (-4 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hstep : (681 / 100 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) ≤
            (273 / 100 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) := by
          have : (10 : ℝ) ^ (-4 : ℤ) = (100000 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
            have h5 : (-4 : ℤ) = 5 + (-9) := by omega
            rw [h5, zpow_add₀ (by norm_num)]
            norm_num
          rw [this]
          nlinarith
        split_ifs
        · exact hstep
        · exact le_trans hstep (mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hpow4))
  have h681_pos : (0 : ℝ) < (681 / 100 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := mul_pos (by norm_num) hpow9
  have hthresh_bounds := mreThreshold_one_bounds h681_pos
  have hthresh_lt_c1 : mreThreshold 1 (listMinMRE D hDne) <
      (273 / 100 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) := by
    rw [hmin_eq]
    have h2 : mreThreshold 1 ((681 / 100 : ℝ) * (10 : ℝ) ^ (-9 : ℤ)) ≤
        2 * ((681 / 100 : ℝ) * (10 : ℝ) ^ (-9 : ℤ)) := hthresh_bounds.2.1
    have h5 : (10 : ℝ) ^ (-4 : ℤ) = (100000 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
      have : (-4 : ℤ) = 5 + (-9) := by omega
      rw [this, zpow_add₀ (by norm_num)]
      norm_num
    rw [h5]
    nlinarith
  have hu₁_eq : u₁ = ParamCandidate.mk 6 false 8
      ((681 / 100 : ℝ) * (10 : ℝ) ^ (-9 : ℤ)) (13614 / 100) := by
    have hle6 : u₁.runtime ≤ 13614 / 100 := by
      refine hu₁_min _ he6 ?_
      rw [hmin_eq]
      exact le_of_lt hthresh_bounds.1
    unfold D candidatesAtLevel at hu₁_in
    rw [List.mem_flatMap] at hu₁_in
    obtain ⟨dExp, _, hmem⟩ := hu₁_in
    simp only [hno0, hpre1, ↓reduceIte] at hmem
    rcases List.mem_append.1 hmem with h0 | h1
    · rw [List.mem_singleton] at h0
      rw [h0] at hle6 ⊢
      simp only [profile, Bool.not_false, ↓reduceIte] at hle6 ⊢
      split_ifs at hle6 ⊢ with hd6
      · subst hd6; rfl
      · exfalso; norm_num at hle6
    · exfalso
      rw [List.mem_singleton] at h1
      rw [h1] at hu₁_mre
      simp only [profile, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hu₁_mre
      split_ifs at hu₁_mre
      · linarith
      · have : (273 / 100 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) ≤
            (280 / 100 : ℝ) * (10 : ℝ) ^ (-4 : ℤ) :=
          mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt hpow4)
        linarith
  have hu₂_eq : u₂ = ParamCandidate.mk 5 true 5
      ((273 / 100 : ℝ) * (10 : ℝ) ^ (-4 : ℤ)) (9030 / 100) := by
    have hle5 : u₂.runtime ≤ 9030 / 100 := hu₂_min _ he5
    unfold D candidatesAtLevel at hu₂_in
    rw [List.mem_flatMap] at hu₂_in
    obtain ⟨dExp, _, hmem⟩ := hu₂_in
    simp only [hno0, hpre1, ↓reduceIte] at hmem
    rcases List.mem_append.1 hmem with h0 | h1
    · exfalso
      rw [List.mem_singleton] at h0
      rw [h0] at hle5
      simp only [profile, Bool.not_false, ↓reduceIte] at hle5
      split_ifs at hle5 <;> norm_num at hle5
    · rw [List.mem_singleton] at h1
      rw [h1] at hle5 ⊢
      simp only [profile, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hle5 ⊢
      split_ifs at hle5 ⊢ with hd5
      · subst hd5; rfl
      · exfalso; norm_num at hle5
  refine ⟨profile, u₁, u₂, hpos, hopt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu₁_eq]
  · rw [hu₁_eq]
  · rw [hu₁_eq]
  · rw [hu₂_eq]
  · rw [hu₂_eq]
  · rw [hu₂_eq]
  · rw [hu₁_eq, hu₂_eq]; norm_num
  · rw [hu₁_eq, hu₂_eq]
    have h5 : (10 : ℝ) ^ (-4 : ℤ) = (100000 : ℝ) * (10 : ℝ) ^ (-9 : ℤ) := by
      have : (-4 : ℤ) = 5 + (-9) := by omega
      rw [this, zpow_add₀ (by norm_num)]
      norm_num
    simp only
    rw [h5]
    nlinarith

end Papers.arxiv_2606_10477

end
