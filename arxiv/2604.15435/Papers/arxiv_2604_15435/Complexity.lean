module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Burke, Ciaran McGoldrick, "Quantum
   Search without Global Diffusion", arXiv:2604.15435, https://arxiv.org/abs/2604.15435.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15435.Defs
public import Papers.arxiv_2604_15435.BlockAlgebra
public import Papers.arxiv_2604_15435.SpectralCollapse
public import Papers.arxiv_2604_15435.Dynamics
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle Complexity, Unstructured Search, Asymptotics, and Section 4 Benchmarks

This module derives the general oracle query complexity of the recursive local-diffusion search
protocol, specializes the theory to unstructured single-target search (including a direct bridge
to `Cslib.Quantum.grover`), proves the `n_i ≥ log₂(log₂ N)` asymptotic regime where both failure
probability and multiplicative oracle overhead vanish, and verifies concrete non-degenerate
witnesses (`[2, 2]`, `[1, 1]` sharpness) and the 18-qubit Section 4 benchmarks (`[6, 6, 6]` and
`[9, 9]`).

## Main definitions

- `uniformRegState`: the `d`-dimensional uniform superposition `(1 / √d) ∑ |a⟩` on `Fin d`.

## Main results

- `overallSuccessProb_optimal_ge_prod_cos_sq`, `overallSuccessProb_optimal_ge_one_sub_sum_sin_sq`:
  unconditional overall success probability bounds `∏ cos² θ_i` and `1 - ∑ sin² θ_i`.
- `stage_oracleCalls_ones_le`, `totalOracleCalls_ones_le_of_ratio`, `totalOracleCalls_ones_le`:
  exact `O(1 / ((∏ sin θ_i)(∏ cos θ_i)))` oracle query complexity bounds (`main.tex:94,189,211`).
- `unstructured_search_bounds`: complete unstructured single-target search guarantees.
- `single_register_stage_eq_grover`: 1:1 equivalence with `Cslib.Quantum.grover` when `m = 1`.
- `unstructured_search_log_log_bounds`, `unstructured_search_log_log_asymptotic`: retention of
  `O(√N)` oracle complexity with vanishing failure rate and overhead converging to `1` when
  `n_i ≥ log₂(log₂ N)` (`main.tex:81,96,213`).
- `witness_two_by_two_nonvacuous`, `witness_one_by_one_sharpness`, `benchmark_six_six_six`,
  `benchmark_nine_nine`: concrete non-degenerate witnesses and Section 4 simulation benchmarks
  (`main.tex:96,123,125,127,215`).

## References

- John Burke and Ciaran McGoldrick, *Quantum Search without Global Diffusion*, `arXiv:2604.15435`.
-/

public section

namespace Papers.arxiv_2604_15435

open scoped InnerProductSpace

/-! ### Overall success probability bounds (`main.tex:127,205`) -/

section OverallSuccess

/-- Bernoulli / union-bound product inequality: for `a i ∈ [0, 1]`,
`1 - ∑ i, a i ≤ ∏ i, (1 - a i)`. -/
public theorem one_sub_sum_le_prod_one_sub {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) :
    1 - ∑ i : ι, a i ≤ ∏ i : ι, (1 - a i) := by
  classical
  have hfin : ∀ s : Finset ι, 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.prod_insert hx]
        have hx0 := h0 x
        have hx1 := h1 x
        have hsum_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ ↦ h0 i
        have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - a i) := Finset.prod_nonneg fun i _ ↦ by linarith [h1 i]
        nlinarith
  exact hfin Finset.univ

/-- **Overall Optimal Success Probability Lower Bound** (`main.tex:127,205`):
Running each stage `j` for `optimalStageIters (γ_j)` iterations with `θ_j ∈ (0, π / 4)` and
`γ_j > 0` yields `overallSuccessProb ≥ ∏ j, cos² θ_j`. -/
public theorem overallSuccessProb_optimal_ge_prod_cos_sq {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) (ts : Fin m → ℕ)
    (hγpos : ∀ j : Fin m, 0 < recursiveAngle θ ts j.1 j.2) :
    ∏ j : Fin m, Real.cos (θ j) ^ 2 ≤
      overallSuccessProb θ ts (fun j ↦ optimalStageIters (recursiveAngle θ ts j.1 j.2)) := by
  rw [overallSuccessProb_eq]
  refine Finset.prod_le_prod₀ (fun j _ ↦ sq_nonneg _) fun j _ ↦ ?_
  have hmem := (recursiveAngle_bounds hθ ts j.1 j.2).1
  exact stageProbFormula_optimal_ge_cos_sq ⟨hγpos j, hmem.2⟩ (hθ j)

/-- **Overall Optimal Success Union Bound**:
With optimal per-stage iterations, `overallSuccessProb ≥ 1 - ∑ j, sin² θ_j`. -/
public theorem overallSuccessProb_optimal_ge_one_sub_sum_sin_sq {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) (ts : Fin m → ℕ)
    (hγpos : ∀ j : Fin m, 0 < recursiveAngle θ ts j.1 j.2) :
    1 - ∑ j : Fin m, Real.sin (θ j) ^ 2 ≤
      overallSuccessProb θ ts (fun j ↦ optimalStageIters (recursiveAngle θ ts j.1 j.2)) := by
  calc 1 - ∑ j : Fin m, Real.sin (θ j) ^ 2
      ≤ ∏ j : Fin m, (1 - Real.sin (θ j) ^ 2) :=
        one_sub_sum_le_prod_one_sub (fun j ↦ sq_nonneg _)
          (fun j ↦ by nlinarith [Real.sin_sq_add_cos_sq (θ j), sq_nonneg (Real.cos (θ j))])
    _ = ∏ j : Fin m, Real.cos (θ j) ^ 2 := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        linarith [Real.sin_sq_add_cos_sq (θ j)]
    _ ≤ overallSuccessProb θ ts (fun j ↦ optimalStageIters (recursiveAngle θ ts j.1 j.2)) :=
        overallSuccessProb_optimal_ge_prod_cos_sq hθ ts hγpos

/-- Overall success probability lower bound for the canonical unit-amplification schedule
`ts = fun _ ↦ 1`, where strict positivity of every `γ_j` is automatic. -/
public theorem overallSuccessProb_optimal_ones_ge_prod_cos_sq {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) :
    ∏ j : Fin m, Real.cos (θ j) ^ 2 ≤
      overallSuccessProb θ (fun _ ↦ 1)
        (fun j ↦ optimalStageIters (recursiveAngle θ (fun _ ↦ 1) j.1 j.2)) :=
  overallSuccessProb_optimal_ge_prod_cos_sq hθ (fun _ ↦ 1)
    fun j ↦ recursiveAngle_ones_pos hθ j.1 j.2

end OverallSuccess

/-! ### General oracle query complexity for `ts = fun _ ↦ 1` (`main.tex:94,189,211`) -/

section GeneralOracleComplexity

/-- Per-stage oracle query bound for fixed intermediate amplification `ts = fun _ ↦ 1`:
stage `k` uses at most `(π / 4) / (∏_{j ≤ k} (sin θ_j * cos θ_j))` global oracle calls. -/
public theorem stage_oracleCalls_ones_le {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) (k : ℕ) (hk : k < m) :
    ((optimalStageIters (recursiveAngle θ (fun _ ↦ 1) k hk) *
        oracleCalls (fun _ : Fin m ↦ 1) k hk : ℕ) : ℝ) ≤
      (Real.pi / 4) /
        ∏ j : Fin (k + 1),
          (Real.sin (θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) *
            Real.cos (θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := by
  let γ := recursiveAngle θ (fun _ ↦ 1) k hk
  have hγpos : 0 < γ := recursiveAngle_ones_pos hθ k hk
  have hγ_le : (optimalStageIters γ : ℝ) ≤ Real.pi / (4 * γ) := by
    rw [optimalStageIters_eq]
    exact Nat.floor_le (div_nonneg Real.pi_pos.le (by linarith))
  have hsin_le : Real.sin (2 * γ) ≤ 2 * γ := Real.sin_le (by linarith)
  have hsin_eq : Real.sin (2 * γ) =
      (2 : ℝ) ^ (k + 1) *
        ∏ j : Fin (k + 1),
          (Real.sin (θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) *
            Real.cos (θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := by
    rw [sin_two_recursiveAngle_ones hθ k hk]
    have hmul : ∀ j : Fin (k + 1),
        Real.sin (2 * θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) =
          2 * (Real.sin (θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) *
            Real.cos (θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := fun j ↦ by
      rw [Real.sin_two_mul]; ring
    simp_rw [hmul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_pos : 0 < ∏ j : Fin (k + 1),
      (Real.sin (θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) *
        Real.cos (θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := by
    refine Finset.prod_pos fun j _ ↦ ?_
    have hj := hθ ⟨j.1, lt_of_lt_of_le j.2 hk⟩
    exact mul_pos
      (Real.sin_pos_of_pos_of_lt_pi hj.1 (by linarith [hj.2, Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hj.1, Real.pi_pos], by linarith [hj.2, Real.pi_pos]⟩)
  have hsin_pos : 0 < Real.sin (2 * γ) := by rw [hsin_eq]; positivity
  rw [Nat.cast_mul, oracleCalls_ones]
  have h2k_nn : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by positivity
  calc (optimalStageIters γ : ℝ) * ((2 ^ k : ℕ) : ℝ)
      ≤ (Real.pi / (4 * γ)) * ((2 ^ k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hγ_le h2k_nn
    _ ≤ (Real.pi / (2 * Real.sin (2 * γ))) * ((2 ^ k : ℕ) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ h2k_nn
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by linarith)
    _ = (Real.pi / 4) /
          ∏ j : Fin (k + 1),
            (Real.sin (θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) *
              Real.cos (θ ⟨j.1, lt_of_lt_of_le j.2 hk⟩)) := by
        rw [hsin_eq, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hp_ne := hprod_pos.ne'
        field_simp [h2k_ne, hp_ne]
        norm_num

/-- Elementary geometric series bound: for `0 ≤ r < 1` and every `m : ℕ`,
`∑ j : Fin m, r ^ (m - 1 - j.1) ≤ (1 - r)⁻¹`. -/
private lemma sum_fin_pow_rev_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j : Fin m, r ^ (m - 1 - j.1) ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := by linarith
  have hrev : ∀ n : ℕ, (∑ j : Fin n, r ^ j.1) * (1 - r) = 1 - r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [add_mul, ih]
        ring
  have hperm : ∑ j : Fin m, r ^ (m - 1 - j.1) = ∑ j : Fin m, r ^ j.1 := by
    refine Fintype.sum_equiv (Fin.revPerm (n := m)) _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [hperm, ← one_div, le_div_iff₀ h1r]
  have hpow_nn : 0 ≤ r ^ m := pow_nonneg hr0 m
  linarith [hrev m]

/-- **Sharp Ratio-Bounded Total Oracle Complexity Theorem** (`main.tex:94,189,211`):
If `θ i ∈ (0, π / 4)` and `sin θ_i * cos θ_i ≤ r < 1` (`0 ≤ r`), then the total oracle calls
across all `m` sequential stages under `ts = fun _ ↦ 1` satisfy
`totalOracleCalls ≤ ((π / 4) / (1 - r)) / ((∏ sin θ_i) * (∏ cos θ_i))`. -/
public theorem totalOracleCalls_ones_le_of_ratio {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr : ∀ i : Fin m, Real.sin (θ i) * Real.cos (θ i) ≤ r) :
    (totalOracleCalls (fun _ : Fin m ↦ 1)
        (fun j ↦ optimalStageIters (recursiveAngle θ (fun _ ↦ 1) j.1 j.2)) : ℝ) ≤
      ((Real.pi / 4) / (1 - r)) /
        ((∏ i : Fin m, Real.sin (θ i)) * (∏ i : Fin m, Real.cos (θ i))) := by
  let p : Fin m → ℝ := fun i ↦ Real.sin (θ i) * Real.cos (θ i)
  have hp_pos : ∀ i : Fin m, 0 < p i := fun i ↦ by
    have hi := hθ i
    exact mul_pos
      (Real.sin_pos_of_pos_of_lt_pi hi.1 (by linarith [hi.2, Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hi.1, Real.pi_pos], by linarith [hi.2, Real.pi_pos]⟩)
  have hP_pos : 0 < ∏ i : Fin m, p i := Finset.prod_pos fun i _ ↦ hp_pos i
  have hP_eq : ∏ i : Fin m, p i =
      (∏ i : Fin m, Real.sin (θ i)) * (∏ i : Fin m, Real.cos (θ i)) :=
    Finset.prod_mul_distrib
  rw [← hP_eq, totalOracleCalls_eq, Nat.cast_sum]
  have hstage : ∀ k : Fin m,
      ((optimalStageIters (recursiveAngle θ (fun _ ↦ 1) k.1 k.2) *
          oracleCalls (fun _ : Fin m ↦ 1) k.1 k.2 : ℕ) : ℝ) ≤
        ((Real.pi / 4) / (∏ i : Fin m, p i)) * r ^ (m - 1 - k.1) := by
    intro k
    have h1 := stage_oracleCalls_ones_le hθ k.1 k.2
    let sLe : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 ≤ k.1
    let sGt : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ k.1 < i.1
    have hsplit : ∏ i : Fin m, p i = (∏ i ∈ sLe, p i) * (∏ i ∈ sGt, p i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m ↦ i.1 ≤ k.1) p]
      congr 2
      ext i
      simp [sGt, not_le]
    have hle_eq : ∏ j : Fin (k.1 + 1), p ⟨j.1, lt_of_lt_of_le j.2 k.2⟩ = ∏ i ∈ sLe, p i := by
      refine Finset.prod_bij (fun (j : Fin (k.1 + 1)) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 k.2⟩ : Fin m))
        ?_ ?_ ?_ ?_
      · intro j _
        simp only [sLe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.lt_succ_iff.mp j.2
      · intro j₁ _ j₂ _ h
        exact Fin.ext (congrArg (Fin.val (n := m)) h)
      · intro i hi
        simp only [sLe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨⟨i.1, Nat.lt_succ_of_le hi⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro j _; rfl
    have hcard_gt : sGt.card = m - 1 - k.1 := by
      have hdisj : Disjoint sLe sGt := by
        rw [Finset.disjoint_filter]
        intro i _ hle hgt; omega
      have hunion : sLe ∪ sGt = Finset.univ := by
        ext i; simp only [sLe, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (le_or_gt i.1 k.1)
      have hcard_le : sLe.card = k.1 + 1 := by
        have hbij : Finset.card (Finset.univ : Finset (Fin (k.1 + 1))) = sLe.card := by
          refine Finset.card_bij
            (fun (j : Fin (k.1 + 1)) _ ↦ (⟨j.1, lt_of_lt_of_le j.2 k.2⟩ : Fin m)) ?_ ?_ ?_
          · intro j _
            simp only [sLe, Finset.mem_filter, Finset.mem_univ, true_and]
            exact Nat.lt_succ_iff.mp j.2
          · intro j₁ _ j₂ _ h
            exact Fin.ext (congrArg (Fin.val (n := m)) h)
          · intro i hi
            simp only [sLe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.1, Nat.lt_succ_of_le hi⟩, Finset.mem_univ _, by ext; rfl⟩
        simpa using hbij.symm
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_le] at htot
      omega
    have hgt_le : ∏ i ∈ sGt, p i ≤ r ^ (m - 1 - k.1) := by
      calc ∏ i ∈ sGt, p i ≤ ∏ _i ∈ sGt, r :=
            Finset.prod_le_prod₀ (fun i _ ↦ (hp_pos i).le) fun i _ ↦ hr i
        _ = r ^ sGt.card := Finset.prod_const r
        _ = r ^ (m - 1 - k.1) := by rw [hcard_gt]
    have hle_pos : 0 < ∏ i ∈ sLe, p i := Finset.prod_pos fun i _ ↦ hp_pos i
    have hinv : (∏ i ∈ sLe, p i)⁻¹ ≤ r ^ (m - 1 - k.1) / ∏ i : Fin m, p i := by
      rw [le_div_iff₀ hP_pos, hsplit, ← mul_assoc, inv_mul_cancel₀ hle_pos.ne', one_mul]
      exact hgt_le
    calc ((optimalStageIters (recursiveAngle θ (fun _ ↦ 1) k.1 k.2) *
            oracleCalls (fun _ : Fin m ↦ 1) k.1 k.2 : ℕ) : ℝ)
        ≤ (Real.pi / 4) / (∏ i ∈ sLe, p i) := by simpa only [← hle_eq] using h1
      _ = (Real.pi / 4) * (∏ i ∈ sLe, p i)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (Real.pi / 4) * (r ^ (m - 1 - k.1) / ∏ i : Fin m, p i) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((Real.pi / 4) / (∏ i : Fin m, p i)) * r ^ (m - 1 - k.1) := by ring
  calc ∑ k : Fin m,
        ((optimalStageIters (recursiveAngle θ (fun _ ↦ 1) k.1 k.2) *
          oracleCalls (fun _ : Fin m ↦ 1) k.1 k.2 : ℕ) : ℝ)
      ≤ ∑ k : Fin m, ((Real.pi / 4) / (∏ i : Fin m, p i)) * r ^ (m - 1 - k.1) :=
        Finset.sum_le_sum fun k _ ↦ hstage k
    _ = ((Real.pi / 4) / (∏ i : Fin m, p i)) * ∑ k : Fin m, r ^ (m - 1 - k.1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((Real.pi / 4) / (∏ i : Fin m, p i)) * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_fin_pow_rev_le hr0 hr1 m) (by positivity)
    _ = ((Real.pi / 4) / (1 - r)) / (∏ i : Fin m, p i) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- **Universal Oracle Complexity Theorem** (`main.tex:94,189,211`):
For ANY `m` partitioned registers with local angles `θ i ∈ (0, π / 4)`, the total oracle calls
across all `m` sequential stages under `ts = fun _ ↦ 1` satisfy
`totalOracleCalls ≤ (π / 2) / ((∏ sin θ_i) * (∏ cos θ_i))`, i.e., an oracle overhead of
`O(1 / ∏ cos θ_i)` relative to standard amplitude amplification (`(π / 4) / ∏ sin θ_i`). -/
public theorem totalOracleCalls_ones_le {m : ℕ} {θ : Fin m → ℝ}
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4)) :
    (totalOracleCalls (fun _ : Fin m ↦ 1)
        (fun j ↦ optimalStageIters (recursiveAngle θ (fun _ ↦ 1) j.1 j.2)) : ℝ) ≤
      (Real.pi / 2) /
        ((∏ i : Fin m, Real.sin (θ i)) * (∏ i : Fin m, Real.cos (θ i))) := by
  have hhalf : ∀ i : Fin m, Real.sin (θ i) * Real.cos (θ i) ≤ (1 / 2 : ℝ) := fun i ↦ by
    have h2 : Real.sin (2 * θ i) = 2 * Real.sin (θ i) * Real.cos (θ i) := Real.sin_two_mul (θ i)
    linarith [Real.sin_le_one (2 * θ i)]
  have h := totalOracleCalls_ones_le_of_ratio hθ (r := 1 / 2) (by norm_num) (by norm_num) hhalf
  have hnum : (Real.pi / 4) / (1 - (1 / 2 : ℝ)) = Real.pi / 2 := by ring
  simpa only [hnum] using h

end GeneralOracleComplexity

/-! ### Unstructured single-target search and bridge to `Cslib.Quantum.grover` -/

section UnstructuredSearch

/-- Uniform superposition `(1 / √d) ∑_{a : Fin d} |a⟩` on a `d`-dimensional register. -/
public noncomputable def uniformRegState (d : ℕ) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ)

@[simp]
public theorem uniformRegState_apply (d : ℕ) (a : Fin d) :
    (uniformRegState d).ofLp a = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) := by rfl

/-- `uniformRegState d` has unit norm for every `d > 0`. -/
public theorem norm_uniformRegState {d : ℕ} (hd : 0 < d) :
    ‖uniformRegState d‖ = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq : ‖uniformRegState d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformRegState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hd_pos.le]
    exact mul_inv_cancel₀ hd_pos.ne'
  have hnn := norm_nonneg (uniformRegState d)
  nlinarith

/-- Inner product `⟪|t⟩, uniformRegState d⟫_ℂ = 1 / √d`. -/
public theorem inner_ket_uniformRegState (d : ℕ) (t : Fin d) :
    ⟪Cslib.Quantum.ket t, uniformRegState d⟫_ℂ = (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    Cslib.Quantum.ket_apply, uniformRegState_apply]
  rw [Finset.sum_eq_single t]
  · simp
  · intro a _ hat; simp [hat]
  · intro ht; exact absurd (Finset.mem_univ t) ht

/-- Unstructured single-target search on a qubit partition `n : Fin m → ℕ` with `n i ≥ 1`
satisfies `RegisterSetup` (with `x i = |t i⟩` and `ψ i = uniformRegState (2 ^ n i)`). -/
public theorem registerSetup_unstructured {m : ℕ} {n : Fin m → ℕ}
    (hn : ∀ i, 1 ≤ n i) (t : ∀ i : Fin m, Fin (2 ^ n i)) :
    RegisterSetup (fun i ↦ Cslib.Quantum.ket (t i))
      (fun i ↦ uniformRegState (2 ^ n i)) where
  norm_x i := Cslib.Quantum.norm_ket (t i)
  norm_psi i := norm_uniformRegState (Nat.two_pow_pos (n i))
  overlap_pos i := by
    rw [inner_ket_uniformRegState, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hpos : (0 : ℝ) < ((2 ^ n i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos (n i))
    exact inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  overlap_lt_one i := by
    rw [inner_ket_uniformRegState, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have h2 : (2 : ℝ) ≤ ((2 ^ n i : ℕ) : ℝ) := by
      have hne : n i ≠ 0 := by have := hn i; omega
      exact_mod_cast (Nat.le_self_pow hne 2)
    have hsq : (1 : ℝ) < Real.sqrt ((2 ^ n i : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    exact inv_lt_one_of_one_lt₀ hsq

/-- Exact local angle `localAngle` on register `i` for unstructured search:
`localAngle = arcsin (1 / √(2 ^ n i))`. -/
public theorem localAngle_unstructured_eq {m : ℕ} (n : Fin m → ℕ)
    (t : ∀ i : Fin m, Fin (2 ^ n i)) (i : Fin m) :
    localAngle (fun j ↦ Cslib.Quantum.ket (t j))
        (fun j ↦ uniformRegState (2 ^ n j)) i =
      Real.arcsin ((Real.sqrt ((2 ^ n i : ℕ) : ℝ))⁻¹) := by
  rw [localAngle_eq, inner_ket_uniformRegState, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

/-- Exact sine of the local angle for unstructured search: `sin θ_i = 1 / √(2 ^ n i)`. -/
public theorem sin_localAngle_unstructured {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i)
    (t : ∀ i : Fin m, Fin (2 ^ n i)) (i : Fin m) :
    Real.sin (localAngle (fun j ↦ Cslib.Quantum.ket (t j))
        (fun j ↦ uniformRegState (2 ^ n j)) i) =
      (Real.sqrt ((2 ^ n i : ℕ) : ℝ))⁻¹ := by
  rw [sin_localAngle (registerSetup_unstructured hn t) i, inner_ket_uniformRegState,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

/-- Exact squared cosine of the local angle for unstructured search:
`cos² θ_i = 1 - 1 / 2 ^ n i`. -/
public theorem cos_sq_localAngle_unstructured {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i)
    (t : ∀ i : Fin m, Fin (2 ^ n i)) (i : Fin m) :
    Real.cos (localAngle (fun j ↦ Cslib.Quantum.ket (t j))
        (fun j ↦ uniformRegState (2 ^ n j)) i) ^ 2 =
      1 - ((2 ^ n i : ℕ) : ℝ)⁻¹ := by
  have hsc := Real.sin_sq_add_cos_sq
    (localAngle (fun j ↦ Cslib.Quantum.ket (t j)) (fun j ↦ uniformRegState (2 ^ n j)) i)
  rw [sin_localAngle_unstructured hn t i, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg (2 ^ n i))] at hsc
  linarith

/-- Whenever every partition has `n i ≥ 2` qubits (`main.tex:96,215`), every local angle
satisfies `θ i ∈ (0, π / 6] ⊂ (0, π / 4)`. -/
public theorem localAngle_unstructured_mem {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 2 ≤ n i)
    (t : ∀ i : Fin m, Fin (2 ^ n i)) (i : Fin m) :
    localAngle (fun j ↦ Cslib.Quantum.ket (t j))
        (fun j ↦ uniformRegState (2 ^ n j)) i ∈ Set.Ioo 0 (Real.pi / 4) := by
  have hn1 : ∀ j, 1 ≤ n j := fun j ↦ le_trans (by decide) (hn j)
  have hpos := (localAngle_mem_Ioo (registerSetup_unstructured hn1 t) i).1
  have h4 : (4 : ℝ) ≤ ((2 ^ n i : ℕ) : ℝ) := by
    have hnat : 4 ≤ 2 ^ n i :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (hn i))
    exact_mod_cast hnat
  have hsqrt : (2 : ℝ) ≤ Real.sqrt ((2 ^ n i : ℕ) : ℝ) := by
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hsq4]
    exact Real.sqrt_le_sqrt h4
  have hinv_le : (Real.sqrt ((2 ^ n i : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hsqrt
  have hle_pi6 : localAngle (fun j ↦ Cslib.Quantum.ket (t j))
      (fun j ↦ uniformRegState (2 ^ n j)) i ≤ Real.pi / 6 := by
    rw [localAngle_unstructured_eq, Real.arcsin_le_iff_le_sin
      ⟨by linarith [inv_nonneg.mpr (Real.sqrt_nonneg ((2 ^ n i : ℕ) : ℝ))], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, Real.sin_pi_div_six]
    exact hinv_le
  exact ⟨hpos, lt_of_le_of_lt hle_pi6 (by linarith [Real.pi_pos])⟩

/-- Product of `Real.sqrt` over a finite set of nonnegative reals. -/
private lemma prod_sqrt_eq_sqrt_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ← Real.sqrt_mul (hf a (Finset.mem_insert_self a s))]

/-- Product of local sines in unstructured search equals `1 / √N` where `N = 2 ^ (∑ n_i)`. -/
public theorem prod_sin_unstructured {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i)
    (t : ∀ i : Fin m, Fin (2 ^ n i)) :
    ∏ i : Fin m, Real.sin (localAngle (fun j ↦ Cslib.Quantum.ket (t j))
        (fun j ↦ uniformRegState (2 ^ n j)) i) =
      (Real.sqrt ((2 ^ (∑ i : Fin m, n i) : ℕ) : ℝ))⁻¹ := by
  simp_rw [sin_localAngle_unstructured hn t]
  rw [Finset.prod_inv_distrib, prod_sqrt_eq_sqrt_prod _ (fun i _ ↦ Nat.cast_nonneg _)]
  congr 2
  have hcast : ∏ i : Fin m, ((2 ^ n i : ℕ) : ℝ) = ((∏ i : Fin m, 2 ^ n i : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
  rw [hcast, Finset.prod_pow_eq_pow_sum]

/-- Product of local cosines in unstructured search equals `∏ √(1 - 1 / 2 ^ n_i)`. -/
public theorem prod_cos_unstructured {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i)
    (t : ∀ i : Fin m, Fin (2 ^ n i)) :
    ∏ i : Fin m, Real.cos (localAngle (fun j ↦ Cslib.Quantum.ket (t j))
        (fun j ↦ uniformRegState (2 ^ n j)) i) =
      ∏ i : Fin m, Real.sqrt (1 - ((2 ^ n i : ℕ) : ℝ)⁻¹) := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmem := localAngle_mem_Ioo (registerSetup_unstructured hn t) i
  have hcos_nn : 0 ≤ Real.cos (localAngle (fun j ↦ Cslib.Quantum.ket (t j))
      (fun j ↦ uniformRegState (2 ^ n j)) i) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩).le
  rw [← cos_sq_localAngle_unstructured hn t i, Real.sqrt_sq hcos_nn]

/-- **Unstructured Single-Target Search Theorem** (`main.tex:81,96,211,215`):
For any partition `n : Fin m → ℕ` with `n i ≥ 2` qubits per register, target state `t`, and
unit intermediate amplification `ts = fun _ ↦ 1`, running each stage `j` for
`optimalStageIters (γ_j)` iterations guarantees:
1. `overallSuccessProb ≥ ∏ i, (1 - 2 ^ (-n i))`,
2. `overallSuccessProb ≥ 1 - ∑ i, 2 ^ (-n i)`,
3. `totalOracleCalls ≤ (π / 2) * √N / ∏ i, √(1 - 2 ^ (-n i))`, where `N = 2 ^ (∑ i, n i)`. -/
public theorem unstructured_search_bounds {m : ℕ} {n : Fin m → ℕ} (hn : ∀ i, 2 ≤ n i)
    (t : ∀ i : Fin m, Fin (2 ^ n i)) :
    let θ := localAngle (fun j ↦ Cslib.Quantum.ket (t j)) (fun j ↦ uniformRegState (2 ^ n j))
    let ts : Fin m → ℕ := fun _ ↦ 1
    let iters : Fin m → ℕ := fun j ↦ optimalStageIters (recursiveAngle θ ts j.1 j.2)
    let N : ℕ := 2 ^ (∑ i : Fin m, n i)
    (∏ i : Fin m, (1 - ((2 ^ n i : ℕ) : ℝ)⁻¹) ≤ overallSuccessProb θ ts iters) ∧
    (1 - ∑ i : Fin m, ((2 ^ n i : ℕ) : ℝ)⁻¹ ≤ overallSuccessProb θ ts iters) ∧
    ((totalOracleCalls ts iters : ℝ) ≤
      (Real.pi / 2) * Real.sqrt (N : ℝ) /
        ∏ i : Fin m, Real.sqrt (1 - ((2 ^ n i : ℕ) : ℝ)⁻¹)) := by
  intro θ ts iters N
  have hn1 : ∀ i, 1 ≤ n i := fun i ↦ le_trans (by decide) (hn i)
  have hθ : ∀ i, θ i ∈ Set.Ioo 0 (Real.pi / 4) := localAngle_unstructured_mem hn t
  have hγpos : ∀ j : Fin m, 0 < recursiveAngle θ ts j.1 j.2 :=
    fun j ↦ recursiveAngle_ones_pos hθ j.1 j.2
  refine ⟨?_, ?_, ?_⟩
  · have h := overallSuccessProb_optimal_ge_prod_cos_sq hθ ts hγpos
    have hprod : ∏ j : Fin m, Real.cos (θ j) ^ 2 = ∏ i : Fin m, (1 - ((2 ^ n i : ℕ) : ℝ)⁻¹) :=
      Finset.prod_congr rfl fun i _ ↦ cos_sq_localAngle_unstructured hn1 t i
    exact hprod ▸ h
  · have h := overallSuccessProb_optimal_ge_one_sub_sum_sin_sq hθ ts hγpos
    have hsin2 : ∀ i : Fin m, Real.sin (θ i) ^ 2 = ((2 ^ n i : ℕ) : ℝ)⁻¹ := fun i ↦ by
      rw [sin_localAngle_unstructured hn1 t i, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simpa only [hsin2] using h
  · have h := totalOracleCalls_ones_le hθ
    rw [prod_sin_unstructured hn1 t, prod_cos_unstructured hn1 t] at h
    have hEq : (Real.pi / 2) /
        ((Real.sqrt (N : ℝ))⁻¹ * ∏ i : Fin m, Real.sqrt (1 - ((2 ^ n i : ℕ) : ℝ)⁻¹)) =
        (Real.pi / 2) * Real.sqrt (N : ℝ) /
          ∏ i : Fin m, Real.sqrt (1 - ((2 ^ n i : ℕ) : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, mul_inv, inv_inv, div_eq_mul_inv]
      ring
    exact hEq ▸ h

/-- **Bridge to `Cslib.Quantum.grover`**: on a single register (`m = 1`), the local overlap angle
`localAngle` coincides identically with `Cslib.Quantum.groverAngle (2 ^ n 0)`. -/
public theorem localAngle_unstructured_eq_groverAngle (n : Fin 1 → ℕ)
    (t : ∀ i : Fin 1, Fin (2 ^ n i)) :
    localAngle (fun j ↦ Cslib.Quantum.ket (t j)) (fun j ↦ uniformRegState (2 ^ n j)) 0 =
      Cslib.Quantum.groverAngle (2 ^ n 0) := by
  rw [localAngle_unstructured_eq, Cslib.Quantum.groverAngle]

/-- **Single-Register Equivalence with Standard Grover Search**:
For `m = 1` register of `n 0 ≥ 2` qubits, the `k`-iteration target probability of `stageIterate`
equals `Cslib.Quantum.regProb` of `Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n 0))` from
`CslibFrontier` (`Cslib.Quantum.regProb_run_grover`). -/
public theorem single_register_stage_eq_grover {n : Fin 1 → ℕ} (hn : ∀ i, 2 ≤ n i)
    (t : ∀ i : Fin 1, Fin (2 ^ n i)) (ts : Fin 1 → ℕ) (k : ℕ) :
    regTargetProb 0 (Cslib.Quantum.ket (t 0))
        (((stageIterate (fun j ↦ Cslib.Quantum.ket (t j))
            (fun j ↦ uniformRegState (2 ^ n j)) ts 0 (Nat.lt_succ_self 0)) ^ k)
          (tensorState (fun j ↦ uniformRegState (2 ^ n j)))) =
      Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n 0))
          (Cslib.Quantum.uniform (2 ^ n 0)) (Cslib.Quantum.marked (t 0)) k)
        (t 0) := by
  have hn1 : ∀ i, 1 ≤ n i := fun i ↦ le_trans (by decide) (hn i)
  have hsetup := registerSetup_unstructured hn1 t
  have hθ := localAngle_unstructured_mem hn t
  have hγpos : 0 < recursiveAngle
      (localAngle (fun j ↦ Cslib.Quantum.ket (t j)) (fun j ↦ uniformRegState (2 ^ n j)))
      ts 0 (Nat.lt_succ_self 0) := by
    rw [recursiveAngle_zero]
    exact (hθ 0).1
  have hstage := stage_success_prob_eq (k := 0) hsetup hθ ts hγpos k
  rw [Fin.last_zero, recursiveAngle_zero, Fin.mk_zero] at hstage
  have hcos_ne : Real.cos (2 * localAngle (fun j ↦ Cslib.Quantum.ket (t j))
      (fun j ↦ uniformRegState (2 ^ n j)) 0) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ 0).1, Real.pi_pos], by linarith [(hθ 0).2]⟩).ne'
  have h2le : 2 ≤ 2 ^ n 0 := le_trans (by decide : 2 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by decide) (hn 0))
  rw [hstage, stageProbFormula_self hcos_ne k, localAngle_unstructured_eq_groverAngle,
    Cslib.Quantum.regProb_run_grover h2le (t 0) k]

end UnstructuredSearch

/-! ### `n_i ≥ log₂(log₂ N)` asymptotic regime (`main.tex:81,96,213`) -/

section LogLogAsymptotics

/-- Helper: `log₂ (2 ^ k) = k` in `ℝ`. -/
private lemma logb_two_pow_nat (k : ℕ) : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- **Explicit `n_i ≥ log₂(log₂ N)` Regime Theorem** (`main.tex:81,96,213`):
Let `n : Fin m → ℕ` partition `n_tot = ∑ i, n i ≥ 4` qubits (`N = 2 ^ n_tot`) so that every
register satisfies `n i ≥ log₂(log₂ N) = log₂ n_tot`. Then automatically `n i ≥ 2` for every `i`,
and running the recursive local-diffusion search protocol with `ts = fun _ ↦ 1` guarantees:
1. `1 - (log₂ n_tot)⁻¹ ≤ overallSuccessProb` (hence `1 / 2 ≤ overallSuccessProb`),
2. sharp multiplicative overhead bound
   `totalOracleCalls ≤ ((π / 4) * √N) / ((1 - (√n_tot)⁻¹) * √(1 - (log₂ n_tot)⁻¹))`,
3. explicit `O(√N)` oracle bound `totalOracleCalls ≤ (π / √2) * √N`. -/
public theorem unstructured_search_log_log_bounds {m : ℕ} {n : Fin m → ℕ}
    (hN : 4 ≤ ∑ i : Fin m, n i)
    (hlog : ∀ i : Fin m,
      Real.logb 2 (Real.logb 2 ((2 ^ (∑ j : Fin m, n j) : ℕ) : ℝ)) ≤ (n i : ℝ))
    (t : ∀ i : Fin m, Fin (2 ^ n i)) :
    let n_tot : ℕ := ∑ i : Fin m, n i
    let N : ℕ := 2 ^ n_tot
    let θ := localAngle (fun j ↦ Cslib.Quantum.ket (t j)) (fun j ↦ uniformRegState (2 ^ n j))
    let ts : Fin m → ℕ := fun _ ↦ 1
    let iters : Fin m → ℕ := fun j ↦ optimalStageIters (recursiveAngle θ ts j.1 j.2)
    (∀ i, 2 ≤ n i) ∧
    (1 - (Real.logb 2 (n_tot : ℝ))⁻¹ ≤ overallSuccessProb θ ts iters) ∧
    ((1 / 2 : ℝ) ≤ overallSuccessProb θ ts iters) ∧
    ((totalOracleCalls ts iters : ℝ) ≤
      ((Real.pi / 4) * Real.sqrt (N : ℝ)) /
        ((1 - (Real.sqrt (n_tot : ℝ))⁻¹) *
          Real.sqrt (1 - (Real.logb 2 (n_tot : ℝ))⁻¹))) ∧
    ((totalOracleCalls ts iters : ℝ) ≤ (Real.pi / Real.sqrt 2) * Real.sqrt (N : ℝ)) := by
  intro n_tot N θ ts iters
  have hlog' : ∀ i : Fin m, Real.logb 2 (n_tot : ℝ) ≤ (n i : ℝ) := fun i ↦ by
    have h := hlog i
    rwa [logb_two_pow_nat n_tot] at h
  have hntot_ge4 : (4 : ℝ) ≤ (n_tot : ℝ) := by exact_mod_cast hN
  have hntot_pos : (0 : ℝ) < (n_tot : ℝ) := by linarith
  have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 (n_tot : ℝ) := by
    have h2eq : (2 : ℝ) = Real.logb 2 (4 : ℝ) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, Real.logb_rpow (by norm_num) (by norm_num)]
    calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := h2eq
      _ ≤ Real.logb 2 (n_tot : ℝ) :=
          Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hntot_ge4
  have hlog_pos : 0 < Real.logb 2 (n_tot : ℝ) := by linarith
  have hn2 : ∀ i : Fin m, 2 ≤ n i := fun i ↦ by
    have hreal : (2 : ℝ) ≤ (n i : ℝ) := le_trans hlog_ge2 (hlog' i)
    exact_mod_cast hreal
  have hn1 : ∀ i : Fin m, 1 ≤ n i := fun i ↦ le_trans (by decide) (hn2 i)
  have hpow_ge : ∀ i : Fin m, (n_tot : ℝ) ≤ ((2 ^ n i : ℕ) : ℝ) := fun i ↦ by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (hlog' i)
    rw [Real.rpow_logb (by norm_num) (by norm_num) hntot_pos, Real.rpow_natCast] at h
    exact_mod_cast h
  have hm_bound : (m : ℝ) * Real.logb 2 (n_tot : ℝ) ≤ (n_tot : ℝ) := by
    calc (m : ℝ) * Real.logb 2 (n_tot : ℝ)
        = ∑ _i : Fin m, Real.logb 2 (n_tot : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, (n i : ℝ) := Finset.sum_le_sum fun i _ ↦ hlog' i
      _ = (n_tot : ℝ) := by rw [← Nat.cast_sum]
  have hsum_inv_le : ∑ i : Fin m, ((2 ^ n i : ℕ) : ℝ)⁻¹ ≤ (Real.logb 2 (n_tot : ℝ))⁻¹ := by
    calc ∑ i : Fin m, ((2 ^ n i : ℕ) : ℝ)⁻¹
        ≤ ∑ _i : Fin m, ((n_tot : ℝ))⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ inv_anti₀ hntot_pos (hpow_ge i)
      _ = (m : ℝ) * (n_tot : ℝ)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (Real.logb 2 (n_tot : ℝ))⁻¹ := by
          rw [← one_div (Real.logb 2 (n_tot : ℝ)), le_div_iff₀ hlog_pos]
          have h1 : (m : ℝ) * (n_tot : ℝ)⁻¹ * Real.logb 2 (n_tot : ℝ) =
              ((m : ℝ) * Real.logb 2 (n_tot : ℝ)) / (n_tot : ℝ) := by ring
          rw [h1, div_le_one hntot_pos]
          exact hm_bound
  have hinv_log_le : (Real.logb 2 (n_tot : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hlog_ge2
  have hbase := unstructured_search_bounds hn2 t
  have hsucc_log : 1 - (Real.logb 2 (n_tot : ℝ))⁻¹ ≤ overallSuccessProb θ ts iters :=
    le_trans (by linarith) hbase.2.1
  have hsucc_half : (1 / 2 : ℝ) ≤ overallSuccessProb θ ts iters := by linarith
  -- Lower bound on `∏ cos θ_i`
  have hprod_cos_sq : 1 - (Real.logb 2 (n_tot : ℝ))⁻¹ ≤
      (∏ i : Fin m, Real.cos (θ i)) ^ 2 := by
    rw [← Finset.prod_pow]
    have hcos_eq : ∀ i : Fin m, Real.cos (θ i) ^ 2 = 1 - ((2 ^ n i : ℕ) : ℝ)⁻¹ :=
      cos_sq_localAngle_unstructured hn1 t
    simp_rw [hcos_eq]
    have hber := one_sub_sum_le_prod_one_sub
      (a := fun i : Fin m ↦ ((2 ^ n i : ℕ) : ℝ)⁻¹)
      (fun i ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (fun i ↦ inv_le_one_of_one_le₀ (by linarith [hpow_ge i]))
    linarith
  have hcos_prod_nn : 0 ≤ ∏ i : Fin m, Real.cos (θ i) := by
    refine Finset.prod_nonneg fun i _ ↦ ?_
    have hi := localAngle_unstructured_mem hn2 t i
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hi.1, Real.pi_pos],
      by linarith [hi.2, Real.pi_pos]⟩).le
  have hprod_cos_ge : Real.sqrt (1 - (Real.logb 2 (n_tot : ℝ))⁻¹) ≤
      ∏ i : Fin m, Real.cos (θ i) := by
    rw [← Real.sqrt_sq hcos_prod_nn]
    exact Real.sqrt_le_sqrt hprod_cos_sq
  have hsqrt_ntot_ge2 : (2 : ℝ) ≤ Real.sqrt (n_tot : ℝ) := by
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hsq4]
    exact Real.sqrt_le_sqrt hntot_ge4
  have hr_le_half : (Real.sqrt (n_tot : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt_ntot_ge2
  have hr_ratio : ∀ i : Fin m, Real.sin (θ i) * Real.cos (θ i) ≤ (Real.sqrt (n_tot : ℝ))⁻¹ := by
    intro i
    have hsin_le : Real.sin (θ i) ≤ (Real.sqrt (n_tot : ℝ))⁻¹ := by
      rw [sin_localAngle_unstructured hn1 t i]
      exact inv_anti₀ (Real.sqrt_pos.mpr hntot_pos) (Real.sqrt_le_sqrt (hpow_ge i))
    have hsin_nn : 0 ≤ Real.sin (θ i) := by
      rw [sin_localAngle_unstructured hn1 t i]; positivity
    calc Real.sin (θ i) * Real.cos (θ i)
        ≤ Real.sin (θ i) * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one _) hsin_nn
      _ = Real.sin (θ i) := mul_one _
      _ ≤ (Real.sqrt (n_tot : ℝ))⁻¹ := hsin_le
  have hcalls_sharp : (totalOracleCalls ts iters : ℝ) ≤
      ((Real.pi / 4) * Real.sqrt (N : ℝ)) /
        ((1 - (Real.sqrt (n_tot : ℝ))⁻¹) *
          Real.sqrt (1 - (Real.logb 2 (n_tot : ℝ))⁻¹)) := by
    have h := totalOracleCalls_ones_le_of_ratio (localAngle_unstructured_mem hn2 t)
      (r := (Real.sqrt (n_tot : ℝ))⁻¹) (by positivity) (by linarith) hr_ratio
    rw [prod_sin_unstructured hn1 t] at h
    have hden_pos : 0 < (1 - (Real.sqrt (n_tot : ℝ))⁻¹) *
        Real.sqrt (1 - (Real.logb 2 (n_tot : ℝ))⁻¹) :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    have hcos_pos : 0 < ∏ i : Fin m, Real.cos (θ i) :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) hprod_cos_ge
    have h1m_pos : 0 < 1 - (Real.sqrt (n_tot : ℝ))⁻¹ := by linarith
    have hrewrite : ((Real.pi / 4) / (1 - (Real.sqrt (n_tot : ℝ))⁻¹)) /
        ((Real.sqrt (N : ℝ))⁻¹ * ∏ i : Fin m, Real.cos (θ i)) =
        ((Real.pi / 4) * Real.sqrt (N : ℝ)) /
          ((1 - (Real.sqrt (n_tot : ℝ))⁻¹) * ∏ i : Fin m, Real.cos (θ i)) := by
      have hsN : Real.sqrt (N : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.two_pow_pos n_tot))).ne'
      have h1m := h1m_pos.ne'
      have hc := hcos_pos.ne'
      field_simp [hsN, h1m, hc]
    rw [hrewrite] at h
    exact le_trans h (div_le_div_of_nonneg_left (by positivity) hden_pos
      (mul_le_mul_of_nonneg_left hprod_cos_ge h1m_pos.le))
  have hcalls_sqrtN : (totalOracleCalls ts iters : ℝ) ≤
      (Real.pi / Real.sqrt 2) * Real.sqrt (N : ℝ) := by
    have hden_ge : (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) ≤
        (1 - (Real.sqrt (n_tot : ℝ))⁻¹) * Real.sqrt (1 - (Real.logb 2 (n_tot : ℝ))⁻¹) := by
      refine mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by linarith))
        (Real.sqrt_nonneg _) (by linarith)
    have hconst : ((Real.pi / 4) * Real.sqrt (N : ℝ)) / ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) =
        (Real.pi / Real.sqrt 2) * Real.sqrt (N : ℝ) := by
      have hs2 : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div]
      rw [hs2]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h2ne]
      rw [Real.sq_sqrt (by norm_num)]
      ring
    calc (totalOracleCalls ts iters : ℝ)
        ≤ ((Real.pi / 4) * Real.sqrt (N : ℝ)) /
            ((1 - (Real.sqrt (n_tot : ℝ))⁻¹) *
              Real.sqrt (1 - (Real.logb 2 (n_tot : ℝ))⁻¹)) := hcalls_sharp
      _ ≤ ((Real.pi / 4) * Real.sqrt (N : ℝ)) / ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (Real.pi / Real.sqrt 2) * Real.sqrt (N : ℝ) := hconst
  exact ⟨hn2, hsucc_log, hsucc_half, hcalls_sharp, hcalls_sqrtN⟩

/-- `(log₂ n)⁻¹ → 0` as `n → ∞`. -/
public theorem tendsto_inv_logb_two :
    Filter.Tendsto (fun n : ℕ ↦ (Real.logb 2 (n : ℝ))⁻¹) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log 2)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hlog2_pos h1
    simpa only [Real.logb, Function.comp_def] using h2
  exact hlog.inv_tendsto_atTop

/-- The multiplicative oracle overhead factor `((1 - (√n)⁻¹) * √(1 - (log₂ n)⁻¹))⁻¹ → 1`
as `n → ∞` (`main.tex:81,96,213`). -/
public theorem tendsto_unstructured_log_log_overhead_one :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((1 - (Real.sqrt (n : ℝ))⁻¹) * Real.sqrt (1 - (Real.logb 2 (n : ℝ))⁻¹))⁻¹)
      Filter.atTop (nhds 1) := by
  have hsqrt_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max b 0 ^ 2)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hle : max b 0 ^ 2 ≤ (n : ℝ) := le_trans hN₀.le (by exact_mod_cast hn)
    have hsq := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (le_max_right b 0)] at hsq
    exact le_trans (le_max_left b 0) hsq
  have hinv_sqrt : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    hsqrt_atTop.inv_tendsto_atTop
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv_sqrt
  have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 - (Real.logb 2 (n : ℝ))⁻¹))
      Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ 1 - (Real.logb 2 (n : ℝ))⁻¹)
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub tendsto_inv_logb_two
    have hc := (Real.continuous_sqrt.tendsto 1).comp hsub
    rw [Real.sqrt_one] at hc
    exact hc
  have hprod : Filter.Tendsto
      (fun n : ℕ ↦ (1 - (Real.sqrt (n : ℝ))⁻¹) * Real.sqrt (1 - (Real.logb 2 (n : ℝ))⁻¹))
      Filter.atTop (nhds 1) := by
    simpa using h1.mul h2
  simpa using hprod.inv₀ one_ne_zero

/-- **Asymptotic Vanishing-Overhead Theorem** (`main.tex:81,96,213`):
For every `ε > 0`, there exists a threshold `N₀ : ℕ` such that for ANY partition `n : Fin m → ℕ`
with `N₀ ≤ ∑ i, n i` and `∀ i, log₂(log₂ N) ≤ n i` (`N = 2 ^ ∑ i, n i`), the recursive
local-diffusion search protocol achieves:
1. `overallSuccessProb ≥ 1 - ε`, and
2. `totalOracleCalls ≤ (1 + ε) * ((π / 4) * √N)` (asymptotically matching Grover search). -/
public theorem unstructured_search_log_log_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {m : ℕ} (n : Fin m → ℕ),
      N₀ ≤ ∑ i : Fin m, n i →
      (∀ i : Fin m,
        Real.logb 2 (Real.logb 2 ((2 ^ (∑ j : Fin m, n j) : ℕ) : ℝ)) ≤ (n i : ℝ)) →
      ∀ (t : ∀ i : Fin m, Fin (2 ^ n i)),
        let θ := localAngle (fun j ↦ Cslib.Quantum.ket (t j))
          (fun j ↦ uniformRegState (2 ^ n j))
        let ts : Fin m → ℕ := fun _ ↦ 1
        let iters : Fin m → ℕ := fun j ↦ optimalStageIters (recursiveAngle θ ts j.1 j.2)
        1 - ε ≤ overallSuccessProb θ ts iters ∧
        (totalOracleCalls ts iters : ℝ) ≤
          (1 + ε) * ((Real.pi / 4) * Real.sqrt ((2 ^ (∑ i : Fin m, n i) : ℕ) : ℝ)) := by
  have hev1 : ∀ᶠ k : ℕ in Filter.atTop, (Real.logb 2 (k : ℝ))⁻¹ < ε :=
    tendsto_inv_logb_two.eventually (gt_mem_nhds hε)
  have hev2 : ∀ᶠ k : ℕ in Filter.atTop,
      ((1 - (Real.sqrt (k : ℝ))⁻¹) * Real.sqrt (1 - (Real.logb 2 (k : ℝ))⁻¹))⁻¹ < 1 + ε :=
    tendsto_unstructured_log_log_overhead_one.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev1
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev2
  refine ⟨max 4 (max N₁ N₂), fun {m} n hsum hlog t ↦ ?_⟩
  have h4 : 4 ≤ ∑ i : Fin m, n i := le_trans (le_max_left _ _) hsum
  have h1 : N₁ ≤ ∑ i : Fin m, n i := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsum
  have h2 : N₂ ≤ ∑ i : Fin m, n i := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hsum
  have hb := unstructured_search_log_log_bounds h4 hlog t
  have hlt1 := hN₁ _ h1
  have hlt2 := hN₂ _ h2
  refine ⟨by linarith [hb.2.1], ?_⟩
  have hmul := hb.2.2.2.1
  rw [div_eq_mul_inv, mul_comm] at hmul
  exact le_trans hmul (mul_le_mul_of_nonneg_right hlt2.le (by positivity))

end LogLogAsymptotics

/-! ### Non-degenerate witnesses and Section 4 benchmarks (`main.tex:96,123,125,127,215`) -/

section WitnessesAndBenchmarks

/-- Helper: `y ≤ Real.arcsin y` for `y ∈ [0, 1]`. -/
private lemma le_arcsin_of_mem {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y ≤ Real.arcsin y := by
  have h1 : Real.sin (Real.arcsin y) ≤ Real.arcsin y :=
    Real.sin_le (Real.arcsin_nonneg.mpr hy0)
  rwa [Real.sin_arcsin (by linarith) hy1] at h1

/-- Helper: if `0 < u ≤ π / 2` and `y ≤ u - u ^ 3 / 6` with `y ∈ [-1, 1]`, then
`Real.arcsin y < u`. -/
private lemma arcsin_lt_of_sub_cube {y u : ℝ} (hu0 : 0 < u) (hu_pi : u ≤ Real.pi / 2)
    (hy0 : -1 ≤ y) (hy1 : y ≤ 1) (h : y ≤ u - u ^ 3 / 6) :
    Real.arcsin y < u := by
  have hsin : y < Real.sin u := lt_of_le_of_lt h (Real.sin_gt_sub_cube hu0)
  have hsin_arcsin : Real.sin (Real.arcsin y) < Real.sin u := by
    rwa [Real.sin_arcsin hy0 hy1]
  by_contra hge
  push Not at hge
  have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two y) hge
  linarith

/-- Helper: `optimalStageIters γ = k` from rational bounds `a < γ < b` satisfying
`k ≤ 3.141592 / (4 b)` and `3.141593 / (4 a) ≤ k + 1`. -/
private lemma optimalStageIters_eq_of_bounds {γ a b : ℝ} {k : ℕ}
    (ha : 0 < a) (hlo : a ≤ γ) (hhi : γ ≤ b)
    (hle : (k : ℝ) ≤ 3.141592 / (4 * b)) (hlt : 3.141593 / (4 * a) ≤ (k : ℝ) + 1) :
    optimalStageIters γ = k := by
  have hγpos : 0 < γ := lt_of_lt_of_le ha hlo
  have hb : 0 < b := lt_of_lt_of_le hγpos hhi
  rw [optimalStageIters_eq, Nat.floor_eq_iff (div_nonneg Real.pi_pos.le (by linarith))]
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  constructor
  · exact le_of_lt <|
      calc (k : ℝ) ≤ 3.141592 / (4 * b) := hle
        _ < Real.pi / (4 * b) := div_lt_div_of_pos_right hpi_lo (by linarith)
        _ ≤ Real.pi / (4 * γ) :=
            div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by linarith)
  · calc Real.pi / (4 * γ)
        ≤ Real.pi / (4 * a) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by linarith : 0 < 4 * a) (by linarith)
      _ < 3.141593 / (4 * a) := div_lt_div_of_pos_right hpi_hi (by linarith)
      _ ≤ (k : ℝ) + 1 := hlt

/-- **Joint Non-Vacuity Witness on `[2, 2]`** (`m = 2`, 4 qubits, strictly 2-qubit local
diffusers; `main.tex:96,215`):
Jointly inhabits `RegisterSetup`, `principalAngles_collapse` (eigenspace dimensions `2`,
collapsed principal angles `π / 2 - γ₁` and `γ₁`, each with multiplicity `1`),
`stage_success_prob_eq`, exact `optimalStageIters = (1, 1)`, exact `totalOracleCalls = 3`, and
exact `overallSuccessProb = 13 / 16`! -/
public theorem witness_two_by_two_nonvacuous :
    let n : Fin 2 → ℕ := ![2, 2]
    let t : ∀ i : Fin 2, Fin (2 ^ n i) := fun i ↦ ⟨0, Nat.two_pow_pos (n i)⟩
    let x : ∀ i : Fin 2, EuclideanSpace ℂ (Fin (2 ^ n i)) := fun i ↦ Cslib.Quantum.ket (t i)
    let ψ : ∀ i : Fin 2, EuclideanSpace ℂ (Fin (2 ^ n i)) := fun i ↦ uniformRegState (2 ^ n i)
    let θ := localAngle x ψ
    let ts : Fin 2 → ℕ := fun _ ↦ 1
    let iters : Fin 2 → ℕ := fun j ↦ optimalStageIters (recursiveAngle θ ts j.1 j.2)
    ∃ h : RegisterSetup x ψ,
      (∀ i, θ i = Real.pi / 6) ∧
      Module.finrank ℂ (eigenspaceW h ts) = 2 ∧
      Module.finrank ℂ (eigenspaceS h) = 2 ∧
      ((eigenspaceW h ts).principalAngles (eigenspaceS h) 0 =
        Real.pi / 2 - recursiveAngle θ ts 1 (by decide)) ∧
      ((eigenspaceW h ts).principalAngles (eigenspaceS h) 1 =
        recursiveAngle θ ts 1 (by decide)) ∧
      iters 0 = 1 ∧ iters 1 = 1 ∧
      totalOracleCalls ts iters = 3 ∧
      regTargetProb 1 (x 1) (((stageIterate x ψ ts 1 (by decide)) ^ 1) (tensorState ψ)) =
        13 / 16 ∧
      overallSuccessProb θ ts iters = 13 / 16 := by
  intro n t x ψ θ ts iters
  have hn2 : ∀ i : Fin 2, 2 ≤ n i := fun i ↦ by fin_cases i <;> decide
  have hn1 : ∀ i : Fin 2, 1 ≤ n i := fun i ↦ le_trans (by decide) (hn2 i)
  have hsetup : RegisterSetup x ψ := registerSetup_unstructured hn1 t
  have hθ_eq : ∀ i : Fin 2, θ i = Real.pi / 6 := fun i ↦ by
    have hni : n i = 2 := by fin_cases i <;> rfl
    change localAngle x ψ i = Real.pi / 6
    rw [localAngle_unstructured_eq, hni]
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4 : (Real.sqrt ((2 ^ 2 : ℕ) : ℝ))⁻¹ = 1 / 2 := by
      rw [show ((2 ^ 2 : ℕ) : ℝ) = 4 by norm_num, hsq4]; norm_num
    rw [h4, ← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  have hθ_mem : ∀ i : Fin 2, θ i ∈ Set.Ioo 0 (Real.pi / 4) := localAngle_unstructured_mem hn2 t
  have hγ1_pos : 0 < recursiveAngle θ ts 1 (by decide) :=
    recursiveAngle_ones_pos hθ_mem 1 (by decide)
  have hpa := principalAngles_collapse (k := 0) hsetup hθ_mem ts hγ1_pos
  have hsin2γ1 : Real.sin (2 * recursiveAngle θ ts 1 (by decide)) = 3 / 4 := by
    rw [sin_two_recursiveAngle_ones hθ_mem 1 (by decide), Fin.prod_univ_two]
    simp only [hθ_eq]
    have hpi3 : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
    rw [hpi3, Real.sin_pi_div_three]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination h3 / 4
  have hcos2γ1_sq : Real.cos (2 * recursiveAngle θ ts 1 (by decide)) ^ 2 = 7 / 16 := by
    have hsc := Real.sin_sq_add_cos_sq (2 * recursiveAngle θ ts 1 (by decide))
    rw [hsin2γ1] at hsc
    linarith
  have hγ1_mem := (recursiveAngle_bounds hθ_mem ts 1 (by decide)).1
  have hcos2γ1_ne : Real.cos (2 * recursiveAngle θ ts 1 (by decide)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hγ1_pos, Real.pi_pos], by linarith [hγ1_mem.2]⟩).ne'
  have hiter0 : iters 0 = 1 := by
    change optimalStageIters (recursiveAngle θ ts 0 (by decide)) = 1
    rw [recursiveAngle_zero, Fin.mk_zero, hθ_eq 0, optimalStageIters_eq]
    have hq : Real.pi / (4 * (Real.pi / 6)) = 3 / 2 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
      norm_num
    rw [hq, Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hiter1 : iters 1 = 1 := by
    change optimalStageIters (recursiveAngle θ ts 1 (by decide)) = 1
    have h2γ1 : 2 * recursiveAngle θ ts 1 (by decide) = Real.arcsin (3 / 4) := by
      rw [← hsin2γ1, Real.arcsin_sin (by linarith [hγ1_pos, Real.pi_pos])
        (by linarith [hγ1_mem.2])]
    have hlo : (2 / 5 : ℝ) ≤ recursiveAngle θ ts 1 (by decide) := by
      have hsin_le : Real.sin (4 / 5 : ℝ) ≤ 3 / 4 := by
        have hcos_ge : (17 / 25 : ℝ) ≤ Real.cos (4 / 5 : ℝ) := by
          have h2 : Real.cos (4 / 5 : ℝ) = 1 - 2 * Real.sin (2 / 5 : ℝ) ^ 2 := by
            have h := Real.cos_two_mul' (2 / 5 : ℝ)
            have hsc := Real.sin_sq_add_cos_sq (2 / 5 : ℝ)
            rw [show 2 * (2 / 5 : ℝ) = 4 / 5 by norm_num] at h
            linarith
          have hs : Real.sin (2 / 5 : ℝ) ≤ 2 / 5 := Real.sin_le (by norm_num)
          have hsnn : 0 ≤ Real.sin (2 / 5 : ℝ) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_d6])
          nlinarith
        have hsc := Real.sin_sq_add_cos_sq (4 / 5 : ℝ)
        have hsnn : 0 ≤ Real.sin (4 / 5 : ℝ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_d6])
        nlinarith
      have harc : (4 / 5 : ℝ) ≤ Real.arcsin (3 / 4) :=
        (Real.le_arcsin_iff_sin_le ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_gt_d6]⟩
          ⟨by norm_num, by norm_num⟩).mpr hsin_le
      linarith
    have hhi : recursiveAngle θ ts 1 (by decide) ≤ 43 / 100 := by
      have h := arcsin_lt_of_sub_cube (y := 3 / 4) (u := 86 / 100) (by norm_num)
        (by linarith [Real.pi_gt_d6]) (by norm_num) (by norm_num) (by norm_num)
      linarith
    exact optimalStageIters_eq_of_bounds (a := 2 / 5) (b := 43 / 100) (by norm_num) hlo hhi
      (by norm_num) (by norm_num)
  have hcalls : totalOracleCalls ts iters = 3 := by
    rw [totalOracleCalls_eq, Fin.sum_univ_two, oracleCalls_ones, oracleCalls_ones, hiter0, hiter1]
    norm_num
  have hP1 : stageProbFormula (recursiveAngle θ ts 1 (by decide)) (θ 1) 1 = 13 / 16 := by
    rw [stageProbFormula_eq, hθ_eq 1]
    have hpi3 : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
    have hcos3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have harg : 2 * (2 * (1 : ℕ) + 1) * recursiveAngle θ ts 1 (by decide) =
        3 * (2 * recursiveAngle θ ts 1 (by decide)) := by push_cast; ring
    have hcos_three : Real.cos (3 * (2 * recursiveAngle θ ts 1 (by decide))) =
        (4 * Real.cos (2 * recursiveAngle θ ts 1 (by decide)) ^ 2 - 3) *
          Real.cos (2 * recursiveAngle θ ts 1 (by decide)) := by
      have h := Real.cos_three_mul (2 * recursiveAngle θ ts 1 (by decide))
      linarith
    rw [hpi3, hcos3, harg, hcos_three]
    field_simp [hcos2γ1_ne]
    linarith [hcos2γ1_sq]
  have hP0 : stageProbFormula (recursiveAngle θ ts 0 (by decide)) (θ 0) 1 = 1 := by
    rw [recursiveAngle_zero, Fin.mk_zero]
    have hcos0_ne : Real.cos (2 * θ 0) ≠ 0 := by
      rw [hθ_eq 0, show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.cos_pi_div_three]
      norm_num
    rw [stageProbFormula_self hcos0_ne 1, hθ_eq 0]
    have harg : (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 := by push_cast; ring
    rw [harg, Real.sin_pi_div_two]
    norm_num
  have hstage1 : regTargetProb 1 (x 1)
      (((stageIterate x ψ ts 1 (by decide)) ^ 1) (tensorState ψ)) = 13 / 16 := by
    have hs := stage_success_prob_eq (k := 1) hsetup hθ_mem ts hγ1_pos 1
    have hlast : Fin.last 1 = (1 : Fin 2) := rfl
    rw [hlast] at hs
    exact hs.trans hP1
  have hoverall : overallSuccessProb θ ts iters = 13 / 16 := by
    rw [overallSuccessProb_eq, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    rw [hiter0, hiter1, hP0, hP1, one_mul]
  refine ⟨hsetup, hθ_eq, by simpa using hpa.1, by simpa using hpa.2.1, ?_, ?_,
    hiter0, hiter1, hcalls, hstage1, hoverall⟩
  · simpa using hpa.2.2 0
  · simpa using hpa.2.2 1

/-- **Sharpness Boundary Witness on `[1, 1]`** (`main.tex:96,215`):
For 1-qubit partitions (`n_i = 1`), the local angle is `θ_i = π / 4`, and `stageProbFormula` is
identically `1 / 2` for every effective angle `γ` and iteration count `t` (zero amplification),
confirming sharpness of the `n_i ≥ 2` minimum register size. -/
public theorem witness_one_by_one_sharpness :
    let n : Fin 2 → ℕ := ![1, 1]
    let t : ∀ i : Fin 2, Fin (2 ^ n i) := fun i ↦ ⟨0, Nat.two_pow_pos (n i)⟩
    let x : ∀ i : Fin 2, EuclideanSpace ℂ (Fin (2 ^ n i)) := fun i ↦ Cslib.Quantum.ket (t i)
    let ψ : ∀ i : Fin 2, EuclideanSpace ℂ (Fin (2 ^ n i)) := fun i ↦ uniformRegState (2 ^ n i)
    (∀ i : Fin 2, localAngle x ψ i = Real.pi / 4) ∧
    (∀ (γ : ℝ) (k : ℕ), stageProbFormula γ (localAngle x ψ 1) k = 1 / 2) := by
  intro n t x ψ
  have hθ : ∀ i : Fin 2, localAngle x ψ i = Real.pi / 4 := fun i ↦ by
    have hni : n i = 1 := by fin_cases i <;> rfl
    rw [localAngle_unstructured_eq, hni]
    have h2 : (Real.sqrt ((2 ^ 1 : ℕ) : ℝ))⁻¹ = Real.sqrt 2 / 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      simp only [pow_one, Nat.cast_ofNat]
      field_simp [hne]
      linarith
    rw [h2, ← Real.sin_pi_div_four, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  refine ⟨hθ, fun γ k ↦ ?_⟩
  rw [hθ 1, stageProbFormula_pi_div_four]

/-- **Section 4 Benchmark: 3-Stage `[6, 6, 6]` on 18 Qubits** (`main.tex:123,125,127`):
Verifies the exact optimal iteration counts `(6, 25, 102)` (ordered inner-to-outer; reported as
`(102, 25, 6)` outer-to-inner in `main.tex:123`), exact total oracle calls `464`, and rigorous
probability lower bounds matching `main.tex:125,127`:
- First 6 bits (outermost stage): `≥ 63 / 64 > 984 / 1000` (`98.4%`),
- First 12 bits (2-stage prefix): `≥ (63 / 64)² > 968 / 1000` (`≈ 97.0%`),
- All 18 bits (overall): `> 965 / 1000` (`≈ 96.7%`). -/
public theorem benchmark_six_six_six :
    let n : Fin 3 → ℕ := ![6, 6, 6]
    let t : ∀ i : Fin 3, Fin (2 ^ n i) := fun i ↦ ⟨0, Nat.two_pow_pos (n i)⟩
    let θ := localAngle (fun i ↦ Cslib.Quantum.ket (t i)) (fun i ↦ uniformRegState (2 ^ n i))
    let ts : Fin 3 → ℕ := fun _ ↦ 1
    let iters : Fin 3 → ℕ := fun j ↦ optimalStageIters (recursiveAngle θ ts j.1 j.2)
    iters 0 = 6 ∧ iters 1 = 25 ∧ iters 2 = 102 ∧
    totalOracleCalls ts iters = 464 ∧
    (984 / 1000 : ℝ) < prefixSuccessProb θ ts iters 1 ∧
    (968 / 1000 : ℝ) < prefixSuccessProb θ ts iters 2 ∧
    (965 / 1000 : ℝ) < overallSuccessProb θ ts iters := by
  intro n t θ ts iters
  have hn2 : ∀ i : Fin 3, 2 ≤ n i := fun i ↦ by fin_cases i <;> decide
  have hn1 : ∀ i : Fin 3, 1 ≤ n i := fun i ↦ le_trans (by decide) (hn2 i)
  have hθ_mem : ∀ i : Fin 3, θ i ∈ Set.Ioo 0 (Real.pi / 4) := localAngle_unstructured_mem hn2 t
  have hsq64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsin_i : ∀ i : Fin 3, Real.sin (θ i) = 1 / 8 := fun i ↦ by
    have hni : n i = 6 := by fin_cases i <;> rfl
    rw [sin_localAngle_unstructured hn1 t i, hni, show ((2 ^ 6 : ℕ) : ℝ) = 64 by norm_num, hsq64]
    norm_num
  have hcos_sq_i : ∀ i : Fin 3, Real.cos (θ i) ^ 2 = 63 / 64 := fun i ↦ by
    have hni : n i = 6 := by fin_cases i <;> rfl
    rw [cos_sq_localAngle_unstructured hn1 t i, hni]
    norm_num
  have hcos_i : ∀ i : Fin 3, Real.cos (θ i) = Real.sqrt 63 / 8 := fun i ↦ by
    have hnn : 0 ≤ Real.cos (θ i) :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ_mem i).1, Real.pi_pos],
        by linarith [(hθ_mem i).2, Real.pi_pos]⟩).le
    rw [← Real.sqrt_sq hnn, hcos_sq_i i, Real.sqrt_div (by norm_num), hsq64]
  have hsin2_i : ∀ i : Fin 3, Real.sin (2 * θ i) = Real.sqrt 63 / 32 := fun i ↦ by
    rw [Real.sin_two_mul, hsin_i i, hcos_i i]; ring
  -- Bounds on `γ_0 = θ 0 = arcsin(1/8)`
  have hγ0_lo : (1 / 8 : ℝ) ≤ recursiveAngle θ ts 0 (by decide) := by
    rw [recursiveAngle_zero, Fin.mk_zero]
    have h := le_arcsin_of_mem (y := 1 / 8) (by norm_num) (by norm_num)
    have heq : Real.arcsin (1 / 8) = θ 0 := by
      rw [← hsin_i 0, Real.arcsin_sin (by linarith [(hθ_mem 0).1, Real.pi_pos])
        (by linarith [(hθ_mem 0).2, Real.pi_pos])]
    linarith
  have hγ0_hi : recursiveAngle θ ts 0 (by decide) ≤ 1254 / 10000 := by
    rw [recursiveAngle_zero, Fin.mk_zero]
    have h := arcsin_lt_of_sub_cube (y := 1 / 8) (u := 1254 / 10000) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by norm_num) (by norm_num) (by norm_num)
    have heq : Real.arcsin (1 / 8) = θ 0 := by
      rw [← hsin_i 0, Real.arcsin_sin (by linarith [(hθ_mem 0).1, Real.pi_pos])
        (by linarith [(hθ_mem 0).2, Real.pi_pos])]
    linarith
  have hiter0 : iters 0 = 6 :=
    optimalStageIters_eq_of_bounds (a := 1 / 8) (b := 1254 / 10000) (by norm_num) hγ0_lo hγ0_hi
      (by norm_num) (by norm_num)
  -- Bounds on `γ_1`: `sin(2 γ_1) = 63 / 1024`
  have hsin2γ1 : Real.sin (2 * recursiveAngle θ ts 1 (by decide)) = 63 / 1024 := by
    rw [sin_two_recursiveAngle_ones hθ_mem 1 (by decide), Fin.prod_univ_two]
    simp only [hsin2_i]
    have h63 : Real.sqrt 63 * Real.sqrt 63 = 63 := Real.mul_self_sqrt (by norm_num)
    linear_combination h63 / 1024
  have hγ1_mem := (recursiveAngle_bounds hθ_mem ts 1 (by decide)).1
  have h2γ1_eq : 2 * recursiveAngle θ ts 1 (by decide) = Real.arcsin (63 / 1024) := by
    rw [← hsin2γ1, Real.arcsin_sin (by linarith [hγ1_mem.1, Real.pi_pos])
      (by linarith [hγ1_mem.2])]
  have hγ1_lo : (63 / 2048 : ℝ) ≤ recursiveAngle θ ts 1 (by decide) := by
    have h := le_arcsin_of_mem (y := 63 / 1024) (by norm_num) (by norm_num)
    linarith
  have hγ1_hi : recursiveAngle θ ts 1 (by decide) ≤ 308 / 10000 := by
    have h := arcsin_lt_of_sub_cube (y := 63 / 1024) (u := 616 / 10000) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hiter1 : iters 1 = 25 :=
    optimalStageIters_eq_of_bounds (a := 63 / 2048) (b := 308 / 10000) (by norm_num) hγ1_lo hγ1_hi
      (by norm_num) (by norm_num)
  -- Bounds on `γ_2`: `sin(2 γ_2) = 63 * √63 / 32768`
  have hsin2γ2 : Real.sin (2 * recursiveAngle θ ts 2 (by decide)) = 63 * Real.sqrt 63 / 32768 := by
    rw [sin_two_recursiveAngle_ones hθ_mem 2 (by decide), Fin.prod_univ_three]
    simp only [hsin2_i]
    have h63 : Real.sqrt 63 * Real.sqrt 63 = 63 := Real.mul_self_sqrt (by norm_num)
    linear_combination (Real.sqrt 63 / 32768) * h63
  have hsqrt63_lo : (7937 / 1000 : ℝ) < Real.sqrt 63 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt63_hi : Real.sqrt 63 < (7938 / 1000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hγ2_mem := (recursiveAngle_bounds hθ_mem ts 2 (by decide)).1
  have h2γ2_eq : 2 * recursiveAngle θ ts 2 (by decide) =
      Real.arcsin (63 * Real.sqrt 63 / 32768) := by
    rw [← hsin2γ2, Real.arcsin_sin (by linarith [hγ2_mem.1, Real.pi_pos])
      (by linarith [hγ2_mem.2])]
  have hy2_lo : (15259 / 1000000 : ℝ) ≤ 63 * Real.sqrt 63 / 32768 := by linarith
  have hy2_hi : 63 * Real.sqrt 63 / 32768 ≤ 15262 / 1000000 := by linarith
  have hγ2_lo : (15259 / 2000000 : ℝ) ≤ recursiveAngle θ ts 2 (by decide) := by
    have h := le_arcsin_of_mem (y := 63 * Real.sqrt 63 / 32768) (by linarith) (by linarith)
    linarith
  have hγ2_hi : recursiveAngle θ ts 2 (by decide) ≤ 15263 / 2000000 := by
    have h := arcsin_lt_of_sub_cube (y := 63 * Real.sqrt 63 / 32768) (u := 15263 / 1000000)
      (by norm_num) (by linarith [Real.pi_gt_d6]) (by linarith) (by linarith) (by linarith)
    linarith
  have hiter2 : iters 2 = 102 :=
    optimalStageIters_eq_of_bounds (a := 15259 / 2000000) (b := 15263 / 2000000)
      (by norm_num) hγ2_lo hγ2_hi (by norm_num) (by norm_num)
  have hcalls : totalOracleCalls ts iters = 464 := by
    rw [totalOracleCalls_eq, Fin.sum_univ_three, oracleCalls_ones, oracleCalls_ones,
      oracleCalls_ones, hiter0, hiter1, hiter2]
    norm_num
  -- Probability bounds
  have hP2_ge : (63 / 64 : ℝ) ≤
      stageProbFormula (recursiveAngle θ ts 2 (by decide)) (θ 2) (iters 2) := by
    rw [← hcos_sq_i 2]
    exact stageProbFormula_optimal_ge_cos_sq
      ⟨recursiveAngle_ones_pos hθ_mem 2 (by decide), hγ2_mem.2⟩ (hθ_mem 2)
  have hP1_ge : (63 / 64 : ℝ) ≤
      stageProbFormula (recursiveAngle θ ts 1 (by decide)) (θ 1) (iters 1) := by
    rw [← hcos_sq_i 1]
    exact stageProbFormula_optimal_ge_cos_sq
      ⟨recursiveAngle_ones_pos hθ_mem 1 (by decide), hγ1_mem.2⟩ (hθ_mem 1)
  have hP0_ge : (996 / 1000 : ℝ) <
      stageProbFormula (recursiveAngle θ ts 0 (by decide)) (θ 0) (iters 0) := by
    rw [recursiveAngle_zero, Fin.mk_zero, hiter0]
    have hcos0_ne : Real.cos (2 * θ 0) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ_mem 0).1, Real.pi_pos],
        by linarith [(hθ_mem 0).2]⟩).ne'
    rw [stageProbFormula_self hcos0_ne 6]
    have h13_lo : Real.pi / 2 < 13 * θ 0 := by
      have h0 : (1 / 8 : ℝ) ≤ θ 0 := by simpa [recursiveAngle_zero] using hγ0_lo
      linarith [Real.pi_lt_d6]
    have h13_hi : 13 * θ 0 - Real.pi / 2 < 6 / 100 := by
      have h0 : θ 0 ≤ 1254 / 10000 := by simpa [recursiveAngle_zero] using hγ0_hi
      linarith [Real.pi_gt_d6]
    have hcos_abs : |Real.cos (13 * θ 0)| ≤ 6 / 100 := by
      have hshift : Real.cos (13 * θ 0) = -Real.sin (13 * θ 0 - Real.pi / 2) := by
        rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
      rw [hshift, abs_neg, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_d6]))]
      exact le_trans (Real.sin_le (by linarith)) h13_hi.le
    have hcos_sq : Real.cos (13 * θ 0) ^ 2 ≤ (6 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos (13 * θ 0))]
    have harg : (2 * ((6 : ℕ) : ℝ) + 1) * θ 0 = 13 * θ 0 := by push_cast; ring
    rw [harg]
    have hsc := Real.sin_sq_add_cos_sq (13 * θ 0)
    linarith
  have hv2 : (2 : Fin 3).1 = 2 := rfl
  have hpref1 : (984 / 1000 : ℝ) < prefixSuccessProb θ ts iters 1 := by
    rw [prefixSuccessProb_eq, Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, hv2, show ¬(3 - 1 ≤ 0) by decide,
      show ¬(3 - 1 ≤ 1) by decide, show (3 - 1 ≤ 2) by decide, ↓reduceIte, one_mul]
    linarith
  have hpref2 : (968 / 1000 : ℝ) < prefixSuccessProb θ ts iters 2 := by
    rw [prefixSuccessProb_eq, Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, hv2, show ¬(3 - 2 ≤ 0) by decide,
      show (3 - 2 ≤ 1) by decide, show (3 - 2 ≤ 2) by decide, ↓reduceIte, one_mul]
    nlinarith
  have hoverall : (965 / 1000 : ℝ) < overallSuccessProb θ ts iters := by
    rw [overallSuccessProb_eq, Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, hv2]
    have h12 : (3969 / 4096 : ℝ) ≤
        stageProbFormula (recursiveAngle θ ts 1 (by decide)) (θ 1) (iters 1) *
          stageProbFormula (recursiveAngle θ ts 2 (by decide)) (θ 2) (iters 2) := by
      nlinarith
    nlinarith
  exact ⟨hiter0, hiter1, hiter2, hcalls, hpref1, hpref2, hoverall⟩

/-- **Section 4 Benchmark: 2-Stage `[9, 9]` on 18 Qubits** (`main.tex:123,125`):
Verifies the exact optimal iteration counts `(17, 201)` (reported as `(201, 17)` outer-to-inner
in `main.tex:123`), exact total oracle calls `419`, and rigorous probability lower bounds matching
`main.tex:125`:
- First 9 bits (outermost stage): `≥ 511 / 512 > 998 / 1000` (`99.8%`),
- All 18 bits (overall): `> 997 / 1000` (`≈ 99.8%`). -/
public theorem benchmark_nine_nine :
    let n : Fin 2 → ℕ := ![9, 9]
    let t : ∀ i : Fin 2, Fin (2 ^ n i) := fun i ↦ ⟨0, Nat.two_pow_pos (n i)⟩
    let θ := localAngle (fun i ↦ Cslib.Quantum.ket (t i)) (fun i ↦ uniformRegState (2 ^ n i))
    let ts : Fin 2 → ℕ := fun _ ↦ 1
    let iters : Fin 2 → ℕ := fun j ↦ optimalStageIters (recursiveAngle θ ts j.1 j.2)
    iters 0 = 17 ∧ iters 1 = 201 ∧
    totalOracleCalls ts iters = 419 ∧
    (998 / 1000 : ℝ) < prefixSuccessProb θ ts iters 1 ∧
    (997 / 1000 : ℝ) < overallSuccessProb θ ts iters := by
  intro n t θ ts iters
  have hn2 : ∀ i : Fin 2, 2 ≤ n i := fun i ↦ by fin_cases i <;> decide
  have hn1 : ∀ i : Fin 2, 1 ≤ n i := fun i ↦ le_trans (by decide) (hn2 i)
  have hθ_mem : ∀ i : Fin 2, θ i ∈ Set.Ioo 0 (Real.pi / 4) := localAngle_unstructured_mem hn2 t
  have hsin_sq_i : ∀ i : Fin 2, Real.sin (θ i) ^ 2 = 1 / 512 := fun i ↦ by
    have hni : n i = 9 := by fin_cases i <;> rfl
    rw [sin_localAngle_unstructured hn1 t i, hni, inv_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hcos_sq_i : ∀ i : Fin 2, Real.cos (θ i) ^ 2 = 511 / 512 := fun i ↦ by
    have hni : n i = 9 := by fin_cases i <;> rfl
    rw [cos_sq_localAngle_unstructured hn1 t i, hni]
    norm_num
  have hsin2_sq_i : ∀ i : Fin 2, Real.sin (2 * θ i) ^ 2 = 511 / 65536 := fun i ↦ by
    rw [Real.sin_two_mul]
    have h1 : (2 * Real.sin (θ i) * Real.cos (θ i)) ^ 2 =
        4 * (Real.sin (θ i) ^ 2) * (Real.cos (θ i) ^ 2) := by ring
    rw [h1, hsin_sq_i i, hcos_sq_i i]
    norm_num
  have hsin_i_nn : ∀ i : Fin 2, 0 ≤ Real.sin (θ i) := fun i ↦
    (Real.sin_pos_of_pos_of_lt_pi (hθ_mem i).1 (by linarith [(hθ_mem i).2, Real.pi_pos])).le
  have hsin2_i_nn : ∀ i : Fin 2, 0 ≤ Real.sin (2 * θ i) := fun i ↦
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [(hθ_mem i).1])
      (by linarith [(hθ_mem i).2, Real.pi_pos])).le
  -- Bounds on `γ_0 = θ 0 = arcsin(1 / √512)`
  have hsin0_lo : (4419 / 100000 : ℝ) < Real.sin (θ 0) := by
    have hsq : (4419 / 100000 : ℝ) ^ 2 < Real.sin (θ 0) ^ 2 := by rw [hsin_sq_i 0]; norm_num
    nlinarith [hsin_i_nn 0]
  have hsin0_hi : Real.sin (θ 0) < (4420 / 100000 : ℝ) := by
    have hsq : Real.sin (θ 0) ^ 2 < (4420 / 100000 : ℝ) ^ 2 := by rw [hsin_sq_i 0]; norm_num
    nlinarith [hsin_i_nn 0]
  have hθ0_arcsin : Real.arcsin (Real.sin (θ 0)) = θ 0 :=
    Real.arcsin_sin (by linarith [(hθ_mem 0).1, Real.pi_pos])
      (by linarith [(hθ_mem 0).2, Real.pi_pos])
  have hγ0_lo : (4419 / 100000 : ℝ) ≤ recursiveAngle θ ts 0 (by decide) := by
    rw [recursiveAngle_zero, Fin.mk_zero]
    have h := le_arcsin_of_mem (y := Real.sin (θ 0)) (hsin_i_nn 0) (Real.sin_le_one _)
    linarith [hθ0_arcsin]
  have hγ0_hi : recursiveAngle θ ts 0 (by decide) ≤ 4422 / 100000 := by
    rw [recursiveAngle_zero, Fin.mk_zero]
    have h := arcsin_lt_of_sub_cube (y := Real.sin (θ 0)) (u := 4422 / 100000) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by linarith [hsin_i_nn 0]) (Real.sin_le_one _) (by linarith)
    linarith [hθ0_arcsin]
  have hiter0 : iters 0 = 17 :=
    optimalStageIters_eq_of_bounds (a := 4419 / 100000) (b := 4422 / 100000)
      (by norm_num) hγ0_lo hγ0_hi (by norm_num) (by norm_num)
  -- Bounds on `γ_1`: `sin(2 γ_1) = 511 / 65536`
  have hsin2γ1 : Real.sin (2 * recursiveAngle θ ts 1 (by decide)) = 511 / 65536 := by
    rw [sin_two_recursiveAngle_ones hθ_mem 1 (by decide), Fin.prod_univ_two]
    have heq : Real.sin (2 * θ 0) = Real.sin (2 * θ 1) := by
      have hsq : Real.sin (2 * θ 0) ^ 2 = Real.sin (2 * θ 1) ^ 2 := by
        rw [hsin2_sq_i 0, hsin2_sq_i 1]
      nlinarith [hsin2_i_nn 0, hsin2_i_nn 1]
    rw [← heq, ← sq, hsin2_sq_i 0]
  have hγ1_mem := (recursiveAngle_bounds hθ_mem ts 1 (by decide)).1
  have h2γ1_eq : 2 * recursiveAngle θ ts 1 (by decide) = Real.arcsin (511 / 65536) := by
    rw [← hsin2γ1, Real.arcsin_sin (by linarith [hγ1_mem.1, Real.pi_pos])
      (by linarith [hγ1_mem.2])]
  have hγ1_lo : (511 / 131072 : ℝ) ≤ recursiveAngle θ ts 1 (by decide) := by
    have h := le_arcsin_of_mem (y := 511 / 65536) (by norm_num) (by norm_num)
    linarith
  have hγ1_hi : recursiveAngle θ ts 1 (by decide) ≤ 3899 / 1000000 := by
    have h := arcsin_lt_of_sub_cube (y := 511 / 65536) (u := 7798 / 1000000) (by norm_num)
      (by linarith [Real.pi_gt_d6]) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hiter1 : iters 1 = 201 :=
    optimalStageIters_eq_of_bounds (a := 511 / 131072) (b := 3899 / 1000000)
      (by norm_num) hγ1_lo hγ1_hi (by norm_num) (by norm_num)
  have hcalls : totalOracleCalls ts iters = 419 := by
    rw [totalOracleCalls_eq, Fin.sum_univ_two, oracleCalls_ones, oracleCalls_ones, hiter0, hiter1]
    norm_num
  -- Probability bounds
  have hP1_ge : (511 / 512 : ℝ) ≤
      stageProbFormula (recursiveAngle θ ts 1 (by decide)) (θ 1) (iters 1) := by
    rw [← hcos_sq_i 1]
    exact stageProbFormula_optimal_ge_cos_sq
      ⟨recursiveAngle_ones_pos hθ_mem 1 (by decide), hγ1_mem.2⟩ (hθ_mem 1)
  have hP0_ge : (999 / 1000 : ℝ) <
      stageProbFormula (recursiveAngle θ ts 0 (by decide)) (θ 0) (iters 0) := by
    rw [recursiveAngle_zero, Fin.mk_zero, hiter0]
    have hcos0_ne : Real.cos (2 * θ 0) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ_mem 0).1, Real.pi_pos],
        by linarith [(hθ_mem 0).2]⟩).ne'
    rw [stageProbFormula_self hcos0_ne 17]
    have h35_hi : 35 * θ 0 < Real.pi / 2 := by
      have h0 : θ 0 ≤ 4422 / 100000 := by simpa [recursiveAngle_zero] using hγ0_hi
      linarith [Real.pi_gt_d6]
    have h35_lo : Real.pi / 2 - 35 * θ 0 < 3 / 100 := by
      have h0 : (4419 / 100000 : ℝ) ≤ θ 0 := by simpa [recursiveAngle_zero] using hγ0_lo
      linarith [Real.pi_lt_d6]
    have hcos_abs : |Real.cos (35 * θ 0)| ≤ 3 / 100 := by
      have hshift : Real.cos (35 * θ 0) = Real.sin (Real.pi / 2 - 35 * θ 0) :=
        (Real.sin_pi_div_two_sub (35 * θ 0)).symm
      rw [hshift, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_d6]))]
      exact le_trans (Real.sin_le (by linarith)) h35_lo.le
    have hcos_sq : Real.cos (35 * θ 0) ^ 2 ≤ (3 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos (35 * θ 0))]
    have harg : (2 * ((17 : ℕ) : ℝ) + 1) * θ 0 = 35 * θ 0 := by push_cast; ring
    rw [harg]
    have hsc := Real.sin_sq_add_cos_sq (35 * θ 0)
    linarith
  have hpref1 : (998 / 1000 : ℝ) < prefixSuccessProb θ ts iters 1 := by
    rw [prefixSuccessProb_eq, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, show ¬(2 - 1 ≤ 0) by decide,
      show (2 - 1 ≤ 1) by decide, ↓reduceIte, one_mul]
    linarith
  have hoverall : (997 / 1000 : ℝ) < overallSuccessProb θ ts iters := by
    rw [overallSuccessProb_eq, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    nlinarith
  exact ⟨hiter0, hiter1, hcalls, hpref1, hoverall⟩

end WitnessesAndBenchmarks

end Papers.arxiv_2604_15435
