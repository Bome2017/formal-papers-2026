module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, S. Sadigova, "The lower
   envelope of ultraspherical polynomials", arXiv:2609.15473, https://arxiv.org/abs/2609.15473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_15473/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiInterlacing
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Auxiliary Solutions and Positive Connection Formula for Ultraspherical Lower Envelopes

Formalizes Section 2 of K. Castillo and S. Sadigova, *"The lower envelope of ultraspherical
polynomials"* (`arXiv:2609.15473`):

* Normalized ultraspherical polynomials `U α n x = R_n^{(α, α)}(x)`, neighbouring Jacobi
  polynomials `Q α n x = R_n^{(α + 1, α)}(x)`, and the breakpoint sequence `xi α k` given by
  `xi α 0 = -1` and the largest zero of `Q α k` for `k ≥ 1`.
* Contiguous difference and representation identities (`contiguous_difference`,
  `contiguous_representation`) and the normalized ultraspherical three-term recurrence
  (`ultraspherical_recurrence`).
* Auxiliary recurrence polynomials `auxWPoly c lam` and `auxW c lam r x`, the higher-degree
  representation formula (`representation_lemma`, `U_sub_eq_representation`), cell sign and
  initial-descent estimates, and the reduction criteria `U_ge_of_auxW_le_one` and
  `U_lt_of_auxW_lt_one`.
* The non-negative convex connection formula `positive_connection` expressing `auxW c lam N` as
  a convex combination of `auxW (c / (2 * lam)) (1 / 2) j` (`0 ≤ j ≤ N`) for `1 / 2 ≤ lam`,
  with strictly positive weight on `j = 1` when `1 / 2 < lam` and `3 ≤ N`.
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2609_15473

section Helpers

private lemma succ_mul_choose_real (a : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose a (k + 1) = a * Ring.choose (a - 1) k := by
  simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
    Ring.choose_smul_choose a (show 1 ≤ k + 1 by omega)

private lemma succ_mul_choose_eq_sub_real (a : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose a (k + 1) = (a - k) * Ring.choose a k := by
  have h := Ring.choose_smul_choose a (show k ≤ k + 1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
    Ring.choose_one_right] at h
  push_cast at h
  linear_combination h

private lemma ring_choose_add_pos_real {a : ℝ} (ha : -1 < a) (n : ℕ) :
    0 < Ring.choose (a + n) n := by
  simpa [eval_one_jacobiPoly] using eval_one_jacobiPoly_pos ha a n

end Helpers

section CoreDefinitions

/-- Endpoint-normalized ultraspherical polynomial `U_n(x) = R_n^{(α, α)}(x)`. -/
noncomputable def U (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.normJacobiPoly ℝ α α n).eval x

/-- Definitional expansion of `U`. -/
theorem U_def (α : ℝ) (n : ℕ) (x : ℝ) :
    U α n x = (Polynomial.normJacobiPoly ℝ α α n).eval x :=
  (rfl)

/-- Degree-zero normalized ultraspherical polynomial `U α 0 x = 1`. -/
@[simp, grind =]
theorem U_zero (α : ℝ) (x : ℝ) : U α 0 x = 1 := by
  simp [U_def]

/-- Degree-one normalized ultraspherical polynomial `U α 1 x = x` for `0 ≤ α`. -/
@[simp, grind =]
theorem U_one {α : ℝ} (hα : 0 ≤ α) (x : ℝ) : U α 1 x = x := by
  rw [U_def, Polynomial.eval_normJacobiPoly_eq, Polynomial.eval_one_jacobiPoly,
    Polynomial.jacobiPoly_one]
  have h1 : α + ((1 : ℕ) : ℝ) = α + 1 := by push_cast; ring
  have hne : α + 1 ≠ 0 := by linarith
  simp only [eval_add, eval_mul, eval_C, eval_X, h1, Ring.choose_one_right]
  field_simp [hne]
  ring

/-- Right-endpoint normalization `U α n 1 = 1` for `0 ≤ α`. -/
@[simp, grind =]
theorem U_eval_one {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : U α n 1 = 1 := by
  rw [U_def, Polynomial.eval_one_normJacobiPoly (by linarith) n]

/-- Left-endpoint value `U α n (-1) = (-1) ^ n` for `0 ≤ α`. -/
@[simp, grind =]
theorem U_eval_neg_one {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : U α n (-1) = (-1 : ℝ) ^ n := by
  rw [U_def, Polynomial.eval_neg_one_normJacobiPoly_symm (by linarith) n]

/-- Parity symmetry `U α n (-x) = (-1) ^ n * U α n x` for `0 ≤ α`. -/
theorem U_eval_neg {α : ℝ} (hα : 0 ≤ α) (n : ℕ) (x : ℝ) :
    U α n (-x) = (-1 : ℝ) ^ n * U α n x := by
  rw [U_def, U_def, Polynomial.eval_neg_normJacobiPoly_symm (by linarith) n x]

/-- Endpoint-normalized neighbouring Jacobi polynomial `Q_n(x) = R_n^{(α + 1, α)}(x)`. -/
noncomputable def Q (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.normJacobiPoly ℝ (α + 1) α n).eval x

/-- Definitional expansion of `Q`. -/
theorem Q_def (α : ℝ) (n : ℕ) (x : ℝ) :
    Q α n x = (Polynomial.normJacobiPoly ℝ (α + 1) α n).eval x :=
  (rfl)

/-- Degree-zero neighbouring Jacobi polynomial `Q α 0 x = 1`. -/
@[simp, grind =]
theorem Q_zero (α : ℝ) (x : ℝ) : Q α 0 x = 1 := by
  simp [Q_def]

/-- Degree-one neighbouring Jacobi polynomial `Q α 1 x = ((2 * α + 3) * x + 1) / (2 * (α + 2))`
for `0 ≤ α`. -/
@[simp, grind =]
theorem Q_one {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    Q α 1 x = ((2 * α + 3) * x + 1) / (2 * (α + 2)) := by
  rw [Q_def, Polynomial.eval_normJacobiPoly_eq, Polynomial.eval_one_jacobiPoly,
    Polynomial.jacobiPoly_one]
  have h1 : α + 1 + ((1 : ℕ) : ℝ) = α + 2 := by push_cast; ring
  have hne : α + 2 ≠ 0 := by linarith
  simp only [eval_add, eval_mul, eval_C, eval_X, h1, Ring.choose_one_right]
  field_simp [hne]
  ring

/-- Right-endpoint normalization `Q α n 1 = 1` for `0 ≤ α`. -/
@[simp, grind =]
theorem Q_eval_one {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : Q α n 1 = 1 := by
  rw [Q_def, Polynomial.eval_one_normJacobiPoly (by linarith) n]

private lemma choose_add_one_rel (α : ℝ) (n : ℕ) :
    (α + 1) * Ring.choose (α + 1 + (n : ℝ)) n =
      ((n : ℝ) + α + 1) * Ring.choose (α + (n : ℝ)) n := by
  have h1 := succ_mul_choose_eq_sub_real (α + 1 + (n : ℝ)) n
  have h2 := succ_mul_choose_real (α + 1 + (n : ℝ)) n
  rw [show α + 1 + (n : ℝ) - (n : ℝ) = α + 1 by ring] at h1
  rw [show α + 1 + (n : ℝ) - 1 = α + (n : ℝ) by ring] at h2
  linear_combination -h1 + h2

/-- Left-endpoint value `Q α n (-1) = (-1) ^ n * (α + 1) / (n + α + 1)` for `0 ≤ α`. -/
@[simp, grind =]
theorem Q_eval_neg_one {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    Q α n (-1) = (-1 : ℝ) ^ n * (α + 1) / (n + α + 1) := by
  rw [Q_def, Polynomial.eval_neg_one_normJacobiPoly (by linarith) (by linarith) n,
    mul_div_assoc, mul_div_assoc]
  congr 1
  have h1 : Ring.choose (α + 1 + (n : ℝ)) n ≠ 0 :=
    (ring_choose_add_pos_real (by linarith) n).ne'
  have h2 : (n : ℝ) + α + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [div_eq_div_iff h1 h2]
  linarith [choose_add_one_rel α n]

end CoreDefinitions

section Breakpoints

/-- Breakpoint sequence `xi α k` for `k : ℕ`: `xi α 0 = -1` and `xi α (k + 1)` is the largest
zero of `Q α k` (i.e., `jacobiLargestZero (α + 1) α (k + 1)`). -/
noncomputable def xi (α : ℝ) : ℕ → ℝ
  | 0 => -1
  | n + 1 => Polynomial.jacobiLargestZero (α + 1) α (n + 1)

/-- Left endpoint `xi α 0 = -1`. -/
@[simp, grind =]
theorem xi_zero (α : ℝ) : xi α 0 = -1 :=
  (rfl)

/-- Positive-index breakpoint `xi α (n + 1) = jacobiLargestZero (α + 1) α (n + 1)`. -/
@[simp, grind =]
theorem xi_succ (α : ℝ) (n : ℕ) :
    xi α (n + 1) = Polynomial.jacobiLargestZero (α + 1) α (n + 1) :=
  (rfl)

/-- Explicit formula `xi α 1 = -1 / (2 * α + 3)` for `0 ≤ α`. -/
theorem xi_one {α : ℝ} (hα : 0 ≤ α) : xi α 1 = -1 / (2 * α + 3) := by
  rw [xi_succ, Polynomial.jacobiLargestZero_one (by linarith) (by linarith)]
  ring

private lemma jacobiPoly_alpha_add_one_two_eval (α x : ℝ) :
    (Polynomial.jacobiPoly ℝ (α + 1) α 2).eval x =
      (α + 2) / 4 * ((2 * α + 5) * x ^ 2 + 2 * x - 1) := by
  rw [Polynomial.jacobiPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hc3 : Ring.choose (α + 1 + 2) 2 = (α + 3) * (α + 2) / 2 := by
    have h := succ_mul_choose_real (α + 1 + 2) 1
    rw [show α + 1 + 2 - 1 = α + 2 by ring, Ring.choose_one_right] at h
    norm_num at h ⊢
    linear_combination (2 : ℝ)⁻¹ * h
  have hc2 : Ring.choose (α + 2) 2 = (α + 2) * (α + 1) / 2 := by
    have h := succ_mul_choose_real (α + 2) 1
    rw [show α + 2 - 1 = α + 1 by ring, Ring.choose_one_right] at h
    norm_num at h ⊢
    linear_combination (2 : ℝ)⁻¹ * h
  simp only [Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl,
    Ring.choose_zero_right, Ring.choose_one_right, one_mul, mul_one, pow_zero, pow_one,
    eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
  rw [hc3, hc2]
  have harg1 : α + 1 + 2 = α + 3 := by ring
  rw [harg1]
  ring

/-- Explicit formula `xi α 2 = 1 / (1 + Real.sqrt (2 * α + 6))` for `0 ≤ α`. -/
theorem xi_two {α : ℝ} (hα : 0 ≤ α) :
    xi α 2 = 1 / (1 + Real.sqrt (2 * α + 6)) := by
  set s : ℝ := Real.sqrt (2 * α + 6)
  have hs2 : s ^ 2 = 2 * α + 6 := Real.sq_sqrt (by linarith)
  have hs_gt : 1 < s := by
    have h1 : Real.sqrt 1 < s := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    simpa using h1
  let f : Fin 2 → ℝ := fun i ↦
    if i.val = 0 then (-1 - s) / (2 * α + 5) else 1 / (1 + s)
  have hf_mono : StrictMono f := by
    intro i j hij
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 1 := Fin.ext (by omega)
    subst hi hj
    change (-1 - s) / (2 * α + 5) < 1 / (1 + s)
    have hneg : (-1 - s) / (2 * α + 5) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hpos : 0 < 1 / (1 + s) := div_pos one_pos (by linarith)
    exact lt_trans hneg hpos
  have hf_mem : ∀ i : Fin 2, f i ∈ (Polynomial.jacobiPoly ℝ (α + 1) α 2).roots.toFinset := by
    intro i
    rw [Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by linarith) α 2),
      Polynomial.IsRoot.def, jacobiPoly_alpha_add_one_two_eval]
    have h25 : 2 * α + 5 ≠ 0 := by linarith
    have h1s : 1 + s ≠ 0 := by linarith
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · change (α + 2) / 4 * ((2 * α + 5) * ((-1 - s) / (2 * α + 5)) ^ 2 +
        2 * ((-1 - s) / (2 * α + 5)) - 1) = 0
      rw [show (2 * α + 5) * ((-1 - s) / (2 * α + 5)) ^ 2 +
        2 * ((-1 - s) / (2 * α + 5)) - 1 = 0 by
        field_simp [h25]; ring_nf; rw [hs2]; ring, mul_zero]
    · have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      change (α + 2) / 4 * ((2 * α + 5) * (1 / (1 + s)) ^ 2 + 2 * (1 / (1 + s)) - 1) = 0
      rw [show (2 * α + 5) * (1 / (1 + s)) ^ 2 + 2 * (1 / (1 + s)) - 1 = 0 by
        field_simp [h1s]; ring_nf; rw [hs2]; ring, mul_zero]
  have huniq := Finset.orderEmbOfFin_unique
    (Polynomial.card_roots_toFinset_jacobiPoly (by linarith : -1 < α + 1)
      (by linarith : -1 < α) 2)
    hf_mem hf_mono
  have h1 := congrFun huniq ⟨1, by omega⟩
  rw [xi_succ, Polynomial.jacobiLargestZero_def,
    dite_eq_left (by omega : 0 < 2), Polynomial.jacobiZero_def,
    dite_eq_left (Polynomial.card_roots_toFinset_jacobiPoly (by linarith : -1 < α + 1)
      (by linarith : -1 < α) 2)]
  exact h1.symm

/-- Each positive-index breakpoint `xi α n` (`1 ≤ n`) is a root of `Q α n`. -/
@[simp, grind =]
theorem eval_Q_xi {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) :
    Q α n (xi α n) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Q_def, xi_succ]
  exact Polynomial.eval_jacobiLargestZero_normJacobiPoly (by linarith) (by linarith) hn

/-- Strict monotonicity of the breakpoint sequence `xi α` for `0 ≤ α`. -/
theorem strictMono_xi {α : ℝ} (hα : 0 ≤ α) : StrictMono (xi α) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero =>
    rw [xi_zero, xi_succ]
    exact (Polynomial.jacobiLargestZero_mem_Ioo (by linarith) (by linarith)
      (by omega : 0 < 1)).1
  | succ m =>
    rw [xi_succ, xi_succ]
    exact Polynomial.jacobiLargestZero_strictMono (a := α + 1) (b := α)
      (by linarith) (by linarith) (Nat.lt_succ_self m)

/-- Strict positivity `0 < xi α n` for all `2 ≤ n` and `0 ≤ α`. -/
theorem xi_pos_of_two_le {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 2 ≤ n) : 0 < xi α n := by
  have h2 : 0 < xi α 2 := by
    rw [xi_two hα]
    exact div_pos one_pos (by linarith [Real.sqrt_nonneg (2 * α + 6)])
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact h2
  · exact lt_trans h2 (strictMono_xi hα hlt)

/-- For `1 ≤ n` and `0 ≤ α`, `xi α n` lies in `(-1, 1)`. -/
theorem xi_mem_Ioo_of_pos {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) :
    xi α n ∈ Set.Ioo (-1 : ℝ) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [xi_succ]
  exact Polynomial.jacobiLargestZero_mem_Ioo (by linarith) (by linarith) hn

/-- Upper bound `xi α n < 1` for all `n : ℕ` and `0 ≤ α`. -/
theorem xi_lt_one {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : xi α n < 1 := by
  cases n with
  | zero => rw [xi_zero]; norm_num
  | succ m => exact (xi_mem_Ioo_of_pos hα (by omega : 1 ≤ m + 1)).2

/-- Lower bound `-1 ≤ xi α n` for all `n : ℕ` and `0 ≤ α`. -/
theorem neg_one_le_xi {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : -1 ≤ xi α n := by
  cases n with
  | zero => rw [xi_zero]
  | succ m => exact (xi_mem_Ioo_of_pos hα (by omega : 1 ≤ m + 1)).1.le

/-- Convergence `xi α n → 1` as `n → ∞` for `0 ≤ α`. -/
theorem tendsto_xi_one {α : ℝ} (hα : 0 ≤ α) :
    Filter.Tendsto (xi α) Filter.atTop (nhds 1) := by
  have h := Polynomial.tendsto_jacobiLargestZero_one (a := α + 1) (b := α)
    (by linarith) (by linarith)
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa [xi_succ, Function.comp_def] using h.comp (tendsto_add_atTop_nat 1)

/-- Every `x ∈ [-1, 1)` belongs to `[xi α (k - 1), xi α k]` for some `k ≥ 1`. -/
theorem exists_cell_of_mem_Ico {α x : ℝ} (hα : 0 ≤ α) (hx : x ∈ Set.Ico (-1 : ℝ) 1) :
    ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Icc (xi α (k - 1)) (xi α k) := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop, x < xi α n :=
    (tendsto_xi_one hα).eventually (Ioi_mem_nhds hx.2)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  let S : Finset ℕ := (Finset.range (N + 2)).filter fun k ↦ 1 ≤ k ∧ x ≤ xi α k
  have hN1 : N + 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, (hN (N + 1) (by omega)).le⟩
  let k : ℕ := S.min' ⟨N + 1, hN1⟩
  have hk_mem : k ∈ S := Finset.min'_mem S ⟨N + 1, hN1⟩
  rw [Finset.mem_filter, Finset.mem_range] at hk_mem
  refine ⟨k, hk_mem.2.1, ?_, hk_mem.2.2⟩
  rcases eq_or_lt_of_le hk_mem.2.1 with hk1 | hk2
  · rw [← hk1, Nat.sub_self, xi_zero]
    exact hx.1
  · by_contra hlt
    push Not at hlt
    have hk_pred : k - 1 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega, hlt.le⟩
    have hle := Finset.min'_le S (k - 1) hk_pred
    change k ≤ k - 1 at hle
    omega

end Breakpoints

section ContiguousRelations

/-- Contiguous difference identity:
`(n + α + 1) * (1 - x) * Q α n x = (α + 1) * (U α n x - U α (n + 1) x)`. -/
theorem contiguous_difference {α : ℝ} (hα : 0 ≤ α) (n : ℕ) (x : ℝ) :
    (n + α + 1) * (1 - x) * Q α n x = (α + 1) * (U α n x - U α (n + 1) x) := by
  have hpoly := congrArg (fun P : ℝ[X] ↦ P.comp (-X))
    (Polynomial.one_add_X_mul_jacobiPoly_cleared ℝ α α n)
  simp only [add_comp, mul_comp, C_comp, X_comp, one_comp,
    Polynomial.jacobiPoly_comp_neg_X] at hpoly
  have hev := congrArg (Polynomial.eval x) hpoly
  simp only [eval_add, eval_mul, eval_C, eval_neg, eval_X, eval_one] at hev
  have hsign1 : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by rw [pow_succ]; ring
  have hneg : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hhalf : (2 * (n : ℝ) + α + α + 2) * ((2 : ℝ)⁻¹ * (-x + 1)) =
      ((n : ℝ) + α + 1) * (1 - x) := by ring
  have hcle : ((n : ℝ) + α + 1) * (1 - x) *
        (Polynomial.jacobiPoly ℝ (α + 1) α n).eval x =
      ((n : ℝ) + α + 1) * (Polynomial.jacobiPoly ℝ α α n).eval x -
        ((n : ℝ) + 1) * (Polynomial.jacobiPoly ℝ α α (n + 1)).eval x := by
    apply mul_left_cancel₀ hneg
    rw [hsign1] at hev
    linear_combination hev +
      (-1 : ℝ) ^ n * (Polynomial.jacobiPoly ℝ (α + 1) α n).eval x * hhalf
  set Jn : ℝ := (Polynomial.jacobiPoly ℝ α α n).eval 1
  set Jn1 : ℝ := (Polynomial.jacobiPoly ℝ α α (n + 1)).eval 1
  set JQ : ℝ := (Polynomial.jacobiPoly ℝ (α + 1) α n).eval 1
  have hJn_pos : 0 < Jn := Polynomial.eval_one_jacobiPoly_pos (by linarith) α n
  have hα1 : α + 1 ≠ 0 := by linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hna1 : (n : ℝ) + α + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hJQ : JQ = ((n : ℝ) + α + 1) / (α + 1) * Jn := by
    have h := choose_add_one_rel α n
    dsimp [JQ, Jn]
    rw [Polynomial.eval_one_jacobiPoly, Polynomial.eval_one_jacobiPoly]
    field_simp [hα1]
    linarith
  have hJn1 : Jn1 = ((n : ℝ) + α + 1) / ((n : ℝ) + 1) * Jn := by
    have h := succ_mul_choose_real (α + ((n + 1 : ℕ) : ℝ)) n
    rw [show α + ((n + 1 : ℕ) : ℝ) - 1 = α + (n : ℝ) by push_cast; ring] at h
    dsimp [Jn1, Jn]
    rw [Polynomial.eval_one_jacobiPoly, Polynomial.eval_one_jacobiPoly]
    push_cast at h ⊢
    field_simp [hn1]
    linarith
  rw [U_def, U_def, Q_def, Polynomial.eval_normJacobiPoly_eq,
    Polynomial.eval_normJacobiPoly_eq, Polynomial.eval_normJacobiPoly_eq]
  change ((n : ℝ) + α + 1) * (1 - x) *
      ((Polynomial.jacobiPoly ℝ (α + 1) α n).eval x / JQ) =
    (α + 1) * ((Polynomial.jacobiPoly ℝ α α n).eval x / Jn -
      (Polynomial.jacobiPoly ℝ α α (n + 1)).eval x / Jn1)
  rw [hJQ, hJn1]
  field_simp [hJn_pos.ne', hα1, hn1, hna1]
  linear_combination hcle

/-- Contiguous representation identity for `1 ≤ n` and `0 ≤ α`:
`U α n x = ((n + α + 1) * (n + 2 * α + 1) * Q α n x - n * (n + α) * Q α (n - 1) x) /
  ((α + 1) * (2 * n + 2 * α + 1))`. -/
theorem contiguous_representation {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    U α n x = ((n + α + 1) * (n + 2 * α + 1) * Q α n x -
      n * (n + α) * Q α (n - 1) x) / ((α + 1) * (2 * n + 2 * α + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hpoly := congrArg (fun P : ℝ[X] ↦ P.comp (-X))
    (Polynomial.jacobiPoly_param_shift_beta_cleared ℝ α (α + 1) m)
  simp only [add_sub_cancel_right, mul_comp, add_comp, C_comp,
    Polynomial.jacobiPoly_comp_neg_X] at hpoly
  have hev := congrArg (Polynomial.eval x) hpoly
  simp only [eval_add, eval_mul, eval_C] at hev
  have hsign1 : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
  have hneg : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  have hcle : (2 * ((m + 1 : ℕ) : ℝ) + 2 * α + 1) *
        (Polynomial.jacobiPoly ℝ α α (m + 1)).eval x =
      (((m + 1 : ℕ) : ℝ) + 2 * α + 1) *
        (Polynomial.jacobiPoly ℝ (α + 1) α (m + 1)).eval x -
      (((m + 1 : ℕ) : ℝ) + α) *
        (Polynomial.jacobiPoly ℝ (α + 1) α m).eval x := by
    apply mul_left_cancel₀ hneg
    rw [hsign1] at hev
    push_cast at hev ⊢
    linear_combination -hev
  set Jn : ℝ := (Polynomial.jacobiPoly ℝ α α (m + 1)).eval 1
  set JQ1 : ℝ := (Polynomial.jacobiPoly ℝ (α + 1) α (m + 1)).eval 1
  set JQ0 : ℝ := (Polynomial.jacobiPoly ℝ (α + 1) α m).eval 1
  have hJn_pos : 0 < Jn := Polynomial.eval_one_jacobiPoly_pos (by linarith) α (m + 1)
  have hα1 : α + 1 ≠ 0 := by linarith
  have hna1 : ((m + 1 : ℕ) : ℝ) + α + 1 ≠ 0 := by positivity
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hden : 2 * ((m + 1 : ℕ) : ℝ) + 2 * α + 1 ≠ 0 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hJQ1 : JQ1 = (((m + 1 : ℕ) : ℝ) + α + 1) / (α + 1) * Jn := by
    have h := choose_add_one_rel α (m + 1)
    dsimp [JQ1, Jn]
    rw [Polynomial.eval_one_jacobiPoly, Polynomial.eval_one_jacobiPoly]
    field_simp [hα1]
    linarith
  have hJQ0 : JQ0 = ((m + 1 : ℕ) : ℝ) / (α + 1) * Jn := by
    have h := succ_mul_choose_eq_sub_real (α + ((m + 1 : ℕ) : ℝ)) m
    rw [show α + ((m + 1 : ℕ) : ℝ) - (m : ℝ) = α + 1 by push_cast; ring,
      show α + ((m + 1 : ℕ) : ℝ) = α + 1 + (m : ℝ) by push_cast; ring] at h
    dsimp [JQ0, Jn]
    rw [Polynomial.eval_one_jacobiPoly, Polynomial.eval_one_jacobiPoly,
      show α + ((m + 1 : ℕ) : ℝ) = α + 1 + (m : ℝ) by push_cast; ring]
    push_cast at h ⊢
    field_simp [hα1]
    linarith
  rw [U_def, Q_def, Q_def, Polynomial.eval_normJacobiPoly_eq,
    Polynomial.eval_normJacobiPoly_eq, Polynomial.eval_normJacobiPoly_eq]
  change (Polynomial.jacobiPoly ℝ α α (m + 1)).eval x / Jn =
    ((((m + 1 : ℕ) : ℝ) + α + 1) * (((m + 1 : ℕ) : ℝ) + 2 * α + 1) *
        ((Polynomial.jacobiPoly ℝ (α + 1) α (m + 1)).eval x / JQ1) -
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + α) *
        ((Polynomial.jacobiPoly ℝ (α + 1) α m).eval x / JQ0)) /
    ((α + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 2 * α + 1))
  rw [hJQ1, hJQ0]
  field_simp [hJn_pos.ne', hα1, hna1, hm1, hden]
  linear_combination hcle

/-- Normalized ultraspherical three-term recurrence for `1 ≤ n` and `0 ≤ α`:
`(n + 2 * (α + 1 / 2)) * U α (n + 1) x =
  2 * (n + (α + 1 / 2)) * x * U α n x - n * U α (n - 1) x`. -/
theorem ultraspherical_recurrence {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n + 2 * (α + 1 / 2)) * U α (n + 1) x =
      2 * (n + (α + 1 / 2)) * x * U α n x - n * U α (n - 1) x := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set lam : ℝ := α + 1 / 2
  have hlam : 0 < lam := by dsimp [lam]; linarith
  have ha : lam - 2⁻¹ = α := by dsimp [lam]; norm_num
  have hrec := Polynomial.eval_gegenbauerPoly_recurrence ℝ lam k x
  set C0 : ℝ := (Polynomial.gegenbauerPoly ℝ lam k).eval 1
  set C1 : ℝ := (Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval 1
  set C2 : ℝ := (Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval 1
  have hC1 : 0 < C1 := Polynomial.eval_one_gegenbauerPoly_pos hlam (k + 1)
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk2l : (k : ℝ) + 2 * lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hC2 : C2 = ((k : ℝ) + 1 + 2 * lam) / ((k : ℝ) + 2) * C1 := by
    have h := succ_mul_choose_real ((k : ℝ) + 2 * lam + 1) (k + 1)
    dsimp [C2, C1]
    rw [Polynomial.eval_one_gegenbauerPoly, Polynomial.eval_one_gegenbauerPoly,
      show ((k + 2 : ℕ) : ℝ) + 2 * lam - 1 = (k : ℝ) + 2 * lam + 1 by push_cast; ring,
      show ((k + 1 : ℕ) : ℝ) + 2 * lam - 1 = (k : ℝ) + 2 * lam + 1 - 1 by push_cast; ring]
    push_cast at h ⊢
    field_simp [hk2]
    linarith
  have hC0 : C0 = ((k : ℝ) + 1) / ((k : ℝ) + 2 * lam) * C1 := by
    have h := succ_mul_choose_real ((k : ℝ) + 2 * lam) k
    dsimp [C1, C0]
    rw [Polynomial.eval_one_gegenbauerPoly, Polynomial.eval_one_gegenbauerPoly,
      show ((k + 1 : ℕ) : ℝ) + 2 * lam - 1 = (k : ℝ) + 2 * lam by push_cast; ring]
    field_simp [hk2l]
    linarith
  rw [U_def, U_def, U_def, ← ha,
    Polynomial.eval_normJacobiPoly_symm_eq_gegenbauerPoly hlam (k + 2) x,
    Polynomial.eval_normJacobiPoly_symm_eq_gegenbauerPoly hlam (k + 1) x,
    Polynomial.eval_normJacobiPoly_symm_eq_gegenbauerPoly hlam k x]
  change (((k + 1 : ℕ) : ℝ) + 2 * lam) * ((Polynomial.gegenbauerPoly ℝ lam (k + 2)).eval x / C2) =
    2 * (((k + 1 : ℕ) : ℝ) + lam) * x * ((Polynomial.gegenbauerPoly ℝ lam (k + 1)).eval x / C1) -
    ((k + 1 : ℕ) : ℝ) * ((Polynomial.gegenbauerPoly ℝ lam k).eval x / C0)
  rw [hC2, hC0]
  have hnum2 : (k : ℝ) + 1 + 2 * lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hC1.ne', hk2, hk2l, hnum2, hk1]
  push_cast
  linear_combination -((k : ℝ) + 1 + 2 * lam) * ((k : ℝ) + 1) * hrec

end ContiguousRelations

section AuxiliaryPolynomials

/-- Auxiliary recurrence polynomial `auxWPoly c lam n` in `ℝ[X]`, indexed so that
`auxWPoly c lam 0 = W_{-1} = 1`, `auxWPoly c lam 1 = W_0 = 1`, and for `r : ℕ`,
`auxWPoly c lam (r + 2) = W_{r + 1}`. -/
noncomputable def auxWPoly (c lam : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | r + 2 =>
      Polynomial.C (2 * (c + r + lam) / (c + r + 2 * lam)) * Polynomial.X *
        auxWPoly c lam (r + 1) -
      Polynomial.C ((c + r) / (c + r + 2 * lam)) * auxWPoly c lam r

/-- Definitional case split of `auxWPoly`. -/
theorem auxWPoly_def (c lam : ℝ) (n : ℕ) :
    auxWPoly c lam n =
      match n with
      | 0 => 1
      | 1 => 1
      | r + 2 =>
          Polynomial.C (2 * (c + r + lam) / (c + r + 2 * lam)) * Polynomial.X *
            auxWPoly c lam (r + 1) -
          Polynomial.C ((c + r) / (c + r + 2 * lam)) * auxWPoly c lam r := by
  rcases n with _ | _ | r <;> rfl

/-- Base value `auxWPoly c lam 0 = 1` (`W_{-1} = 1`). -/
@[simp, grind =]
theorem auxWPoly_zero (c lam : ℝ) : auxWPoly c lam 0 = 1 :=
  (rfl)

/-- Base value `auxWPoly c lam 1 = 1` (`W_0 = 1`). -/
@[simp, grind =]
theorem auxWPoly_one (c lam : ℝ) : auxWPoly c lam 1 = 1 :=
  (rfl)

/-- Three-term recurrence step `auxWPoly c lam (r + 2)`. -/
theorem auxWPoly_add_two (c lam : ℝ) (r : ℕ) :
    auxWPoly c lam (r + 2) =
      Polynomial.C (2 * (c + r + lam) / (c + r + 2 * lam)) * Polynomial.X *
        auxWPoly c lam (r + 1) -
      Polynomial.C ((c + r) / (c + r + 2 * lam)) * auxWPoly c lam r :=
  (rfl)

/-- Auxiliary recurrence solution `auxW c lam r x = W_r^{(c, lam)}(x)` for integer index
`r : ℤ`, defaulting to `0` for `r < -1`. -/
noncomputable def auxW (c lam : ℝ) (r : ℤ) (x : ℝ) : ℝ :=
  if r < -1 then 0 else (auxWPoly c lam (r + 1).toNat).eval x

/-- Definitional expansion of `auxW`. -/
theorem auxW_def (c lam : ℝ) (r : ℤ) (x : ℝ) :
    auxW c lam r x = if r < -1 then 0 else (auxWPoly c lam (r + 1).toNat).eval x :=
  (rfl)

/-- Initial value `auxW c lam (-1) x = 1`. -/
@[simp, grind =]
theorem auxW_neg_one (c lam x : ℝ) : auxW c lam (-1) x = 1 := by
  simp [auxW_def]

/-- Initial value `auxW c lam 0 x = 1`. -/
@[simp, grind =]
theorem auxW_zero (c lam x : ℝ) : auxW c lam 0 x = 1 := by
  simp [auxW_def]

/-- Degree-one auxiliary value `auxW c lam 1 x = (2 * (c + lam) * x - c) / (c + 2 * lam)`. -/
theorem auxW_one (c lam x : ℝ) :
    auxW c lam 1 x = (2 * (c + lam) * x - c) / (c + 2 * lam) := by
  simp [auxW_def, auxWPoly_add_two]
  ring

private lemma auxW_natCast (c lam : ℝ) (n : ℕ) (x : ℝ) :
    auxW c lam (n : ℤ) x = (auxWPoly c lam (n + 1)).eval x := by
  rw [auxW_def, ite_eq_right (by omega), show ((n : ℤ) + 1).toNat = n + 1 by omega]

private lemma auxW_int_sub_one (c lam : ℝ) (n : ℕ) (x : ℝ) :
    auxW c lam ((n : ℤ) - 1) x = (auxWPoly c lam n).eval x := by
  rw [auxW_def, ite_eq_right (by omega), show (((n : ℤ) - 1) + 1).toNat = n by omega]

/-- Three-term recurrence for `auxW` at `r : ℕ`, `0 < c`, `0 < lam`:
`(c + r + 2 * lam) * auxW c lam (r + 1) x =
  2 * (c + r + lam) * x * auxW c lam r x - (c + r) * auxW c lam (r - 1) x`. -/
theorem auxW_recurrence {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (r : ℕ) (x : ℝ) :
    (c + r + 2 * lam) * auxW c lam (r + 1) x =
      2 * (c + r + lam) * x * auxW c lam r x - (c + r) * auxW c lam (r - 1) x := by
  have hden : c + (r : ℝ) + 2 * lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  rw [show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl,
    auxW_natCast, auxW_natCast, auxW_int_sub_one, auxWPoly_add_two]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  field_simp [hden]

private lemma auxWPoly_eval_one {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (n : ℕ) :
    (auxWPoly c lam n).eval 1 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | r + 2 =>
      rw [auxWPoly_add_two, eval_sub, eval_mul, eval_mul, eval_mul, eval_C, eval_C, eval_X,
        ih (r + 1) (by omega), ih r (by omega), mul_one, mul_one]
      have hden : c + (r : ℝ) + 2 * lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      field_simp [hden]; ring

/-- Right-endpoint normalization `auxW c lam r 1 = 1` for all `-1 ≤ r : ℤ`, `0 < c`, `0 < lam`. -/
theorem auxW_eval_one {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (r : ℤ) (hr : -1 ≤ r) :
    auxW c lam r 1 = 1 := by
  rw [auxW_def, ite_eq_right (by omega)]
  exact auxWPoly_eval_one hc hlam (r + 1).toNat

private lemma natDegree_and_leadingCoeff_auxWPoly {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (n : ℕ) :
    (auxWPoly c lam n).natDegree = n - 1 ∧ 0 < (auxWPoly c lam n).leadingCoeff := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | r + 2 =>
      rcases ih (r + 1) (by omega) with ⟨hdeg1, hlc1⟩
      rcases ih r (by omega) with ⟨hdeg0, _⟩
      have hdeg1' : (auxWPoly c lam (r + 1)).natDegree = r := by omega
      rw [Polynomial.leadingCoeff, hdeg1'] at hlc1
      have hne1 : auxWPoly c lam (r + 1) ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.coeff_zero] at hlc1; exact lt_irrefl 0 hlc1
      have hden_pos : 0 < c + (r : ℝ) + 2 * lam := by linarith [Nat.cast_nonneg (α := ℝ) r]
      have ha_pos : 0 < 2 * (c + (r : ℝ) + lam) / (c + (r : ℝ) + 2 * lam) :=
        div_pos (by linarith [Nat.cast_nonneg (α := ℝ) r]) hden_pos
      set a : ℝ := 2 * (c + (r : ℝ) + lam) / (c + (r : ℝ) + 2 * lam)
      set P₁ : ℝ[X] := Polynomial.C a * Polynomial.X * auxWPoly c lam (r + 1)
      set P₂ : ℝ[X] :=
        Polynomial.C ((c + (r : ℝ)) / (c + (r : ℝ) + 2 * lam)) * auxWPoly c lam r
      have hP₁_eq : P₁ = Polynomial.C a * (Polynomial.X * auxWPoly c lam (r + 1)) := by
        dsimp [P₁]; ring
      have hXne : Polynomial.X * auxWPoly c lam (r + 1) ≠ 0 :=
        mul_ne_zero Polynomial.X_ne_zero hne1
      have hP₁_deg : P₁.natDegree = r + 1 := by
        rw [hP₁_eq, Polynomial.natDegree_C_mul ha_pos.ne', Polynomial.natDegree_X_mul hne1, hdeg1']
      have hP₁_ne : P₁ ≠ 0 := by
        rw [hP₁_eq]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr ha_pos.ne') hXne
      have hP₂_le : P₂.natDegree ≤ r - 1 := (Polynomial.natDegree_C_mul_le _ _).trans hdeg0.le
      have hlt_deg : P₂.degree < P₁.degree := by
        rw [Polynomial.degree_eq_natDegree hP₁_ne, hP₁_deg]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree
          (WithBot.coe_lt_coe.mpr (by omega : P₂.natDegree < r + 1))
      rw [auxWPoly_add_two]
      change (P₁ - P₂).natDegree = r + 2 - 1 ∧ 0 < (P₁ - P₂).leadingCoeff
      refine ⟨?_, ?_⟩
      · have hlt_nat : P₂.natDegree < P₁.natDegree := by omega
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt_nat, hP₁_deg]; omega
      · rw [Polynomial.leadingCoeff_sub_of_degree_lt hlt_deg, Polynomial.leadingCoeff, hP₁_deg,
          hP₁_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        exact mul_pos ha_pos hlc1

/-- Exact natural degree `natDegree (auxWPoly c lam n) = n - 1` for `0 < c`, `0 < lam`. -/
theorem natDegree_auxWPoly {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (n : ℕ) :
    (auxWPoly c lam n).natDegree = n - 1 :=
  (natDegree_and_leadingCoeff_auxWPoly hc hlam n).1

/-- Strict positivity `0 < (auxWPoly c lam n).leadingCoeff` for `0 < c`, `0 < lam`. -/
theorem leadingCoeff_auxWPoly_pos {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (n : ℕ) :
    0 < (auxWPoly c lam n).leadingCoeff :=
  (natDegree_and_leadingCoeff_auxWPoly hc hlam n).2

/-- Representation coefficient `a_k = (k + α + 1) * (k + 2 * α + 1) /
((α + 1) * (2 * k + 2 * α + 1))`. -/
noncomputable def repA (α : ℝ) (k : ℕ) : ℝ :=
  (k + α + 1) * (k + 2 * α + 1) / ((α + 1) * (2 * k + 2 * α + 1))

/-- Definitional expansion of `repA`. -/
theorem repA_def (α : ℝ) (k : ℕ) :
    repA α k = (k + α + 1) * (k + 2 * α + 1) / ((α + 1) * (2 * k + 2 * α + 1)) :=
  (rfl)

/-- Representation coefficient `b_k = k * (k + α) / ((α + 1) * (2 * k + 2 * α + 1))`. -/
noncomputable def repB (α : ℝ) (k : ℕ) : ℝ :=
  k * (k + α) / ((α + 1) * (2 * k + 2 * α + 1))

/-- Definitional expansion of `repB`. -/
theorem repB_def (α : ℝ) (k : ℕ) :
    repB α k = k * (k + α) / ((α + 1) * (2 * k + 2 * α + 1)) :=
  (rfl)

/-- Strict positivity `0 < repA α k` for `0 ≤ α`. -/
theorem repA_pos {α : ℝ} (hα : 0 ≤ α) (k : ℕ) : 0 < repA α k := by
  rw [repA_def]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

/-- Strict positivity `0 < repB α k` for `0 ≤ α` and `1 ≤ k`. -/
theorem repB_pos {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) : 0 < repB α k := by
  rw [repB_def]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

/-- First-difference identity `auxW c lam 1 x - 1 = -(2 * (c + lam) / (c + 2 * lam)) * (1 - x)`
for `0 < c` and `0 < lam`. -/
theorem W_one_sub_one {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (x : ℝ) :
    auxW c lam 1 x - 1 = -(2 * (c + lam) / (c + 2 * lam)) * (1 - x) := by
  rw [auxW_one]
  field_simp [(by linarith : c + 2 * lam ≠ 0)]
  ring

/-- **Higher-degree representation lemma**: for `0 ≤ α`, `1 ≤ k ≤ m`, and all `x : ℝ`,
`U α m x = repA α k * auxW k (α + 1 / 2) (m - k) x * Q α k x -
  repB α k * auxW (k + 1) (α + 1 / 2) (m - k - 1) x * Q α (k - 1) x`. -/
theorem representation_lemma {α : ℝ} (hα : 0 ≤ α) {k m : ℕ} (hk : 1 ≤ k) (hm : k ≤ m)
    (x : ℝ) :
    U α m x =
      repA α k * auxW k (α + 1 / 2) (m - k) x * Q α k x -
        repB α k * auxW (k + 1) (α + 1 / 2) (m - k - 1) x * Q α (k - 1) x := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = k + r := ⟨m - k, by omega⟩
  rw [show ((k + r : ℕ) : ℤ) - (k : ℤ) = (r : ℤ) by push_cast; ring]
  set lam : ℝ := α + 1 / 2
  have hlam : 0 < lam := by dsimp [lam]; linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 =>
      rw [add_zero, Nat.cast_zero, show (0 : ℤ) - 1 = -1 by norm_num,
        auxW_zero, auxW_neg_one, mul_one, mul_one, repA_def, repB_def,
        contiguous_representation hα hk x]
      ring
    | 1 =>
      rw [Nat.cast_one, show (1 : ℤ) - 1 = 0 by norm_num, auxW_zero, mul_one]
      have hrep := contiguous_representation hα hk x
      have hdiff := contiguous_difference hα k x
      have hW1 := W_one_sub_one hk_pos hlam x
      have hterm : repA α k * (auxW k lam 1 x - 1) * Q α k x =
          U α (k + 1) x - U α k x := by
        rw [hW1, show 2 * ((k : ℝ) + lam) = 2 * (k : ℝ) + 2 * α + 1 by dsimp [lam]; ring,
          show (k : ℝ) + 2 * lam = (k : ℝ) + 2 * α + 1 by dsimp [lam]; ring, repA_def]
        field_simp [(by linarith : α + 1 ≠ 0), (by linarith : (k : ℝ) + 2 * α + 1 ≠ 0),
          (by linarith : 2 * (k : ℝ) + 2 * α + 1 ≠ 0)]
        linear_combination -hdiff
      have h1 : U α (k + 1) x = U α k x + repA α k * (auxW k lam 1 x - 1) * Q α k x := by
        linarith [hterm]
      rw [h1, hrep, repA_def, repB_def]; ring
    | s + 2 =>
      have hrecU := ultraspherical_recurrence hα (by omega : 1 ≤ k + s + 1) x
      rw [show k + s + 1 - 1 = k + s by omega] at hrecU
      have ih1 := ih (s + 1) (by omega) (by omega)
      have ih0 := ih s (by omega) (by omega)
      have hU1 : U α (k + s + 1) x =
          repA α k * auxW k lam (s + 1) x * Q α k x -
            repB α k * auxW (k + 1) lam (((s + 1 : ℕ) : ℤ) - 1) x * Q α (k - 1) x := by
        simpa [add_assoc] using ih1
      have hrecW1 := auxW_recurrence hk_pos hlam (s + 1) x
      have hrecW2 := auxW_recurrence hk1_pos hlam s x
      have hdenU : ((k + s + 1 : ℕ) : ℝ) + 2 * lam ≠ 0 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) s]
      have hsub1 : auxW k lam (((s + 1 : ℕ) : ℤ) - 1) x = auxW k lam s x := by
        rw [auxW_int_sub_one, auxW_natCast]
      have hsub3 : auxW ((k : ℝ) + 1) lam ((s : ℤ) + 1) x =
          auxW (k + 1) lam (((s + 2 : ℕ) : ℤ) - 1) x := by
        rw [show ((s : ℤ) + 1) = (((s + 2 : ℕ) : ℤ) - 1) by push_cast; ring]
      have hsub4 : auxW ((k : ℝ) + 1) lam (s : ℤ) x =
          auxW (k + 1) lam (((s + 1 : ℕ) : ℤ) - 1) x := by
        rw [show (s : ℤ) = (((s + 1 : ℕ) : ℤ) - 1) by push_cast; ring]
      rw [hsub1, show ((s + 1 : ℕ) : ℤ) + 1 = ((s + 2 : ℕ) : ℤ) by push_cast; rfl] at hrecW1
      rw [hsub3, hsub4] at hrecW2
      push_cast at hrecW1 hrecW2 hrecU ⊢
      have hscale : ((k : ℝ) + s + 1 + 2 * lam) * U α (k + s + 2) x =
          ((k : ℝ) + s + 1 + 2 * lam) *
            (repA α k * auxW k lam (s + 2) x * Q α k x -
              repB α k * auxW (k + 1) lam ((s : ℤ) + 2 - 1) x * Q α (k - 1) x) := by
        calc ((k : ℝ) + s + 1 + 2 * lam) * U α (k + s + 2) x
            = 2 * ((k : ℝ) + s + 1 + lam) * x * U α (k + s + 1) x -
                ((k : ℝ) + s + 1) * U α (k + s) x := by simpa [lam, add_assoc] using hrecU
          _ = repA α k * (2 * ((k : ℝ) + s + 1 + lam) * x * auxW k lam (s + 1) x -
                  ((k : ℝ) + s + 1) * auxW k lam s x) * Q α k x -
                repB α k * (2 * ((k : ℝ) + s + 1 + lam) * x *
                    auxW (k + 1) lam ((s : ℤ) + 1 - 1) x -
                  ((k : ℝ) + s + 1) * auxW (k + 1) lam ((s : ℤ) - 1) x) *
                  Q α (k - 1) x := by rw [hU1, ih0]; push_cast; ring
          _ = ((k : ℝ) + s + 1 + 2 * lam) *
                (repA α k * auxW k lam (s + 2) x * Q α k x -
                  repB α k * auxW (k + 1) lam ((s : ℤ) + 2 - 1) x * Q α (k - 1) x) := by
              have hw1 : ((k : ℝ) + s + 1 + 2 * lam) * auxW k lam (s + 2) x =
                  2 * ((k : ℝ) + s + 1 + lam) * x * auxW k lam (s + 1) x -
                    ((k : ℝ) + s + 1) * auxW k lam s x := by
                linear_combination hrecW1
              have hw2 : ((k : ℝ) + s + 1 + 2 * lam) *
                    auxW (k + 1) lam ((s : ℤ) + 2 - 1) x =
                  2 * ((k : ℝ) + s + 1 + lam) * x *
                      auxW (k + 1) lam ((s : ℤ) + 1 - 1) x -
                    ((k : ℝ) + s + 1) * auxW (k + 1) lam ((s : ℤ) - 1) x := by
                linear_combination hrecW2
              rw [← hw1, ← hw2]; ring
      rw [← add_assoc]
      exact mul_left_cancel₀ (by push_cast at hdenU; exact hdenU)
        (by simpa [add_assoc] using hscale)

/-- Difference form of the representation lemma for `0 ≤ α` and `1 ≤ k ≤ m`:
`U α m x - U α k x = repA α k * (auxW k (α + 1 / 2) (m - k) x - 1) * Q α k x -
  repB α k * (auxW (k + 1) (α + 1 / 2) (m - k - 1) x - 1) * Q α (k - 1) x`. -/
theorem U_sub_eq_representation {α : ℝ} (hα : 0 ≤ α) {k m : ℕ} (hk : 1 ≤ k) (hm : k ≤ m)
    (x : ℝ) :
    U α m x - U α k x =
      repA α k * (auxW k (α + 1 / 2) (m - k) x - 1) * Q α k x -
        repB α k * (auxW (k + 1) (α + 1 / 2) (m - k - 1) x - 1) * Q α (k - 1) x := by
  have hm' := representation_lemma hα hk hm x
  have hk' := representation_lemma hα hk le_rfl x
  rw [sub_self, show (0 : ℤ) - 1 = -1 by norm_num, auxW_zero, auxW_neg_one, mul_one,
    mul_one] at hk'
  linear_combination hm' - hk'

end AuxiliaryPolynomials

section CellEstimates

/-- On `[xi α (k - 1), xi α k]`, `0 ≤ Q α j x` for every `0 ≤ j ≤ k - 1`. -/
theorem Q_nonneg_of_le_pred_on_cell {α : ℝ} (hα : 0 ≤ α) {k j : ℕ}
    (hj : j ≤ k - 1) {x : ℝ} (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) :
    0 ≤ Q α j x := by
  cases j with
  | zero => simp
  | succ m =>
    have hxi : xi α (m + 1) ≤ x := le_trans ((strictMono_xi hα).monotone hj) hx.1
    rw [Q_def]
    exact Polynomial.eval_normJacobiPoly_nonneg_of_ge_jacobiLargestZero
      (by linarith) (by linarith) (m + 1) (fun _ ↦ by simpa [xi_succ] using hxi)

/-- For `xi α (k - 1) < x`, `0 < Q α j x` for every `0 ≤ j ≤ k - 1`. -/
theorem Q_pos_of_le_pred_on_cell_of_pos {α : ℝ} (hα : 0 ≤ α) {k j : ℕ}
    (hj : j ≤ k - 1) {x : ℝ} (hgt : xi α (k - 1) < x) :
    0 < Q α j x := by
  cases j with
  | zero => simp
  | succ m =>
    have hxi : xi α (m + 1) < x := lt_of_le_of_lt ((strictMono_xi hα).monotone hj) hgt
    rw [Q_def]
    exact Polynomial.eval_normJacobiPoly_pos_of_gt_jacobiLargestZero
      (by linarith) (by linarith) (by omega : 1 ≤ m + 1) (by simpa [xi_succ] using hxi)

/-- On `[xi α (k - 1), xi α k]`, `Q α k x ≤ 0`. -/
theorem Q_nonpos_on_cell {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) :
    Q α k x ≤ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Q_def]
  refine Polynomial.eval_normJacobiPoly_nonpos_of_Icc_jacobiLargestZero
    (by linarith) (by linarith) hk ?_ (by simpa [xi_succ] using hx.2)
  intro hk2
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  have hlo := hx.1
  rw [Nat.add_sub_cancel, xi_succ] at hlo
  simpa using hlo

/-- On `[xi α (k - 1), xi α k)`, `Q α k x < 0`. -/
theorem Q_neg_on_cell_of_lt_right {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) (hlt : x < xi α k) :
    Q α k x < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Q_def]
  refine Polynomial.eval_normJacobiPoly_neg_of_Ico_jacobiLargestZero
    (by linarith) (by linarith) hk ?_ (by simpa [xi_succ] using hlt)
  intro hk2
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  have hlo := hx.1
  rw [Nat.add_sub_cancel, xi_succ] at hlo
  simpa using hlo

/-- Initial descent on a cell: for `x ∈ [xi α (k - 1), xi α k]`, the sequence `j ↦ U α j x`
is non-increasing on `{0, ..., k}`. -/
theorem U_antitone_on_cell {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) :
    AntitoneOn (fun j : ℕ ↦ U α j x) (Set.Iic k) := by
  intro i hi j hj hij
  change i ≤ k at hi; change j ≤ k at hj
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + d := ⟨j - i, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ?_ (ih (by omega) (by omega))
    have hdiff := contiguous_difference hα (i + d) x
    have hQ := Q_nonneg_of_le_pred_on_cell hα (by omega : i + d ≤ k - 1) hx
    have hx1 : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 (xi_lt_one hα k))
    have hcoef : 0 < ((i + d : ℕ) : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (i + d)]
    have hrhs : 0 ≤ (α + 1) * (U α (i + d) x - U α (i + d + 1) x) := by
      rw [← hdiff]; exact mul_nonneg (mul_nonneg hcoef.le hx1.le) hQ
    have hsub := nonneg_of_mul_nonneg_right hrhs (by linarith)
    change U α (i + d + 1) x ≤ U α (i + d) x; linarith

/-- Strict initial descent on `(xi α (k - 1), xi α k]`: for `x ∈ (xi α (k - 1), xi α k]`,
the sequence `j ↦ U α j x` is strictly decreasing on `{0, ..., k}`. -/
theorem U_strictAnti_on_cell {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) (hgt : xi α (k - 1) < x) :
    StrictAntiOn (fun j : ℕ ↦ U α j x) (Set.Iic k) := by
  intro i hi j hj hij
  change i ≤ k at hi; change j ≤ k at hj
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  induction d with
  | zero =>
    have hdiff := contiguous_difference hα i x
    have hQ := Q_pos_of_le_pred_on_cell_of_pos hα (by omega : i ≤ k - 1) hgt
    have hx1 : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 (xi_lt_one hα k))
    have hcoef : 0 < (i : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hrhs : 0 < (α + 1) * (U α i x - U α (i + 1) x) := by
      rw [← hdiff]; exact mul_pos (mul_pos hcoef hx1) hQ
    have hsub := pos_of_mul_pos_right hrhs (by linarith)
    change U α (i + (0 + 1)) x < U α i x; linarith
  | succ d ih =>
    have h1 := U_antitone_on_cell hα hk hx (by change i + (d + 1) ≤ k; omega)
      (by change i + (d + 1) + 1 ≤ k; omega) (by omega)
    exact lt_of_le_of_lt h1 (ih (by omega) (by omega))

/-- One-step upward comparison on a cell: for `x ∈ [xi α (k - 1), xi α k]`,
`U α k x ≤ U α (k + 1) x`. -/
theorem U_le_succ_on_cell {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) :
    U α k x ≤ U α (k + 1) x := by
  have hdiff := contiguous_difference hα k x
  have hQ := Q_nonpos_on_cell hα hk hx
  have hx1 : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 (xi_lt_one hα k))
  have hcoef : 0 < (k : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrhs : (α + 1) * (U α k x - U α (k + 1) x) ≤ 0 := by
    rw [← hdiff]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hcoef.le hx1.le) hQ
  linarith [nonpos_of_mul_nonpos_right hrhs (by linarith)]

/-- Strict one-step upward comparison on `[xi α (k - 1), xi α k)`: for
`x ∈ [xi α (k - 1), xi α k)`, `U α k x < U α (k + 1) x`. -/
theorem U_lt_succ_on_cell {α : ℝ} (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k)) (hlt : x < xi α k) :
    U α k x < U α (k + 1) x := by
  have hdiff := contiguous_difference hα k x
  have hQ := Q_neg_on_cell_of_lt_right hα hk hx hlt
  have hx1 : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_lt hx.2 (xi_lt_one hα k))
  have hcoef : 0 < (k : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hrhs : (α + 1) * (U α k x - U α (k + 1) x) < 0 := by
    rw [← hdiff]; exact mul_neg_of_pos_of_neg (mul_pos hcoef hx1) hQ
  linarith [neg_of_mul_neg_right hrhs (by linarith)]

/-- Reduction criterion for `U α k x ≤ U α m x` (`k ≤ m`) on `[xi α (k - 1), xi α k]` from
`auxW ≤ 1`. -/
theorem U_ge_of_auxW_le_one {α : ℝ} (hα : 0 ≤ α) {k m : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) {x : ℝ}
    (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k))
    (hW1 : auxW k (α + 1 / 2) (m - k) x ≤ 1)
    (hW2 : auxW (k + 1) (α + 1 / 2) (m - k - 1) x ≤ 1) :
    U α k x ≤ U α m x := by
  have hsub := U_sub_eq_representation hα hk hm x
  have ha : 0 < repA α k := repA_pos hα k
  have hb : 0 < repB α k := repB_pos hα hk
  have hQk : Q α k x ≤ 0 := Q_nonpos_on_cell hα hk hx
  have hQk1 : 0 ≤ Q α (k - 1) x := Q_nonneg_of_le_pred_on_cell hα le_rfl hx
  have ht1 : 0 ≤ repA α k * (auxW k (α + 1 / 2) (m - k) x - 1) * Q α k x :=
    mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hW1)) hQk
  have ht2 : repB α k * (auxW (k + 1) (α + 1 / 2) (m - k - 1) x - 1) * Q α (k - 1) x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr hW2)) hQk1
  linarith

/-- Strict reduction criterion for `U α k x < U α m x` (`k + 2 ≤ m`) on
`[xi α (k - 1), xi α k]` from `auxW < 1`. -/
theorem U_lt_of_auxW_lt_one {α : ℝ} (hα : 0 ≤ α) {k m : ℕ} (hk : 1 ≤ k) (hm : k + 2 ≤ m)
    {x : ℝ} (hx : x ∈ Set.Icc (xi α (k - 1)) (xi α k))
    (hW1 : auxW k (α + 1 / 2) (m - k) x < 1)
    (hW2 : auxW (k + 1) (α + 1 / 2) (m - k - 1) x < 1) :
    U α k x < U α m x := by
  have hsub := U_sub_eq_representation hα hk (by omega : k ≤ m) x
  have ha : 0 < repA α k := repA_pos hα k
  have hb : 0 < repB α k := repB_pos hα hk
  have hQk : Q α k x ≤ 0 := Q_nonpos_on_cell hα hk hx
  have hQk1 : 0 ≤ Q α (k - 1) x := Q_nonneg_of_le_pred_on_cell hα le_rfl hx
  have ht1_nonneg : 0 ≤ repA α k * (auxW k (α + 1 / 2) (m - k) x - 1) * Q α k x :=
    mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hW1.le)) hQk
  have ht2_nonpos :
      repB α k * (auxW (k + 1) (α + 1 / 2) (m - k - 1) x - 1) * Q α (k - 1) x ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr hW2.le)) hQk1
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hgt : xi α (k - 1) < xi α k := strictMono_xi hα (by omega : k - 1 < k)
    have hQk1_pos : 0 < Q α (k - 1) (xi α k) :=
      Q_pos_of_le_pred_on_cell_of_pos hα le_rfl hgt
    have ht2_neg :
        repB α k * (auxW (k + 1) (α + 1 / 2) (m - k - 1) (xi α k) - 1) *
          Q α (k - 1) (xi α k) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb (sub_neg.mpr hW2)) hQk1_pos
    linarith
  · have hQk_neg : Q α k x < 0 := Q_neg_on_cell_of_lt_right hα hk hx hlt
    have ht1_pos : 0 < repA α k * (auxW k (α + 1 / 2) (m - k) x - 1) * Q α k x :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha (sub_neg.mpr hW1)) hQk_neg
    linarith

end CellEstimates

section PositiveConnection

private def leadW (h a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 * (a * (h + 1) + n) / (a * (h + 2) + n)) * leadW h a n

private lemma leadW_pos {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (n : ℕ) :
    0 < leadW h a n := by
  induction n with
  | zero => simp [leadW]
  | succ n ih =>
    rw [leadW]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact mul_pos (div_pos (by nlinarith) (by nlinarith)) ih

private noncomputable def etaW (h a : ℝ) (n : ℕ) : ℝ :=
  ((a * h + n) * (a * (h + 2) + ((n : ℝ) - 1))) /
    (4 * (a * (h + 1) + ((n : ℝ) - 1)) * (a * (h + 1) + n))

private noncomputable def monicW (h a : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C (h / (2 * (h + 1)))
  | n + 2 =>
      Polynomial.X * monicW h a (n + 1) -
        Polynomial.C (etaW h a (n + 1)) * monicW h a n

private lemma auxWPoly_eq_leadW_mul_monicW {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (n : ℕ) :
    auxWPoly (a * h) a (n + 1) = Polynomial.C (leadW h a n) * monicW h a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [leadW, monicW]
    | 1 =>
      rw [auxWPoly_add_two, auxWPoly_one, auxWPoly_zero, mul_one, mul_one, leadW, leadW,
        monicW, mul_one, mul_sub, ← Polynomial.C_mul]
      simp only [Nat.cast_zero, add_zero]
      have h1 : 2 * (a * h + a) / (a * h + 2 * a) =
          2 * (a * (h + 1)) / (a * (h + 2)) := by ring
      have h2 : a * h / (a * h + 2 * a) =
          2 * (a * (h + 1)) / (a * (h + 2)) * (h / (2 * (h + 1))) := by
        field_simp [ha.ne', (by linarith : h + 1 ≠ 0), (by linarith : h + 2 ≠ 0)]
      rw [h1, h2]
    | m + 2 =>
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [auxWPoly_add_two, ih1, ih0, monicW, mul_sub]
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg (m + 1)
      have hd1 : a * (h + 2) + ((m + 1 : ℕ) : ℝ) ≠ 0 := by nlinarith
      have hd2 : a * (h + 2) + (m : ℝ) ≠ 0 := by nlinarith
      have hd3 : a * (h + 1) + (m : ℝ) ≠ 0 := by nlinarith
      have hd4 : a * (h + 1) + ((m + 1 : ℕ) : ℝ) ≠ 0 := by nlinarith
      have hc1 : (2 * (a * h + ((m + 1 : ℕ) : ℝ) + a) /
            (a * h + ((m + 1 : ℕ) : ℝ) + 2 * a)) *
          leadW h a (m + 1) = leadW h a (m + 2) := by
        change _ = (2 * (a * (h + 1) + ((m + 1 : ℕ) : ℝ)) /
          (a * (h + 2) + ((m + 1 : ℕ) : ℝ))) * leadW h a (m + 1)
        ring
      have hc2 : ((a * h + ((m + 1 : ℕ) : ℝ)) / (a * h + ((m + 1 : ℕ) : ℝ) + 2 * a)) *
          leadW h a m = leadW h a (m + 2) * etaW h a (m + 1) := by
        change _ = ((2 * (a * (h + 1) + ((m + 1 : ℕ) : ℝ)) /
            (a * (h + 2) + ((m + 1 : ℕ) : ℝ))) *
          ((2 * (a * (h + 1) + (m : ℝ)) / (a * (h + 2) + (m : ℝ))) * leadW h a m)) *
          etaW h a (m + 1)
        rw [etaW,
          show a * h + ((m + 1 : ℕ) : ℝ) + 2 * a = a * (h + 2) + ((m + 1 : ℕ) : ℝ) by ring]
        field_simp [hd1, hd2, hd3, hd4]; push_cast; ring
      have hp1 : Polynomial.C (2 * (a * h + ((m + 1 : ℕ) : ℝ) + a) /
            (a * h + ((m + 1 : ℕ) : ℝ) + 2 * a)) * Polynomial.X *
          (Polynomial.C (leadW h a (m + 1)) * monicW h a (m + 1)) =
          Polynomial.C (leadW h a (m + 2)) * (Polynomial.X * monicW h a (m + 1)) := by
        rw [← hc1, Polynomial.C_mul]; ring
      have hp2 : Polynomial.C ((a * h + ((m + 1 : ℕ) : ℝ)) /
            (a * h + ((m + 1 : ℕ) : ℝ) + 2 * a)) *
          (Polynomial.C (leadW h a m) * monicW h a m) =
          Polynomial.C (leadW h a (m + 2)) * (Polynomial.C (etaW h a (m + 1)) * monicW h a m) := by
        rw [← mul_assoc, ← Polynomial.C_mul, hc2, Polynomial.C_mul]; ring
      rw [hp1, hp2]

private def betaZ (h : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then h / (2 * (h + 1)) else 0

private lemma betaZ_nonneg {h : ℝ} (hh : 0 < h) (j : ℤ) : 0 ≤ betaZ h j := by
  rw [betaZ]; split_ifs <;> positivity

private noncomputable def etaZ (h a : ℝ) (j : ℤ) : ℝ :=
  if 1 ≤ j then etaW h a j.toNat else 0

private noncomputable def monicWZ (h a : ℝ) (j : ℤ) : ℝ[X] :=
  if 0 ≤ j then monicW h a j.toNat else 0

private lemma X_mul_monicWZ (h a : ℝ) {j : ℤ} (hj : 0 ≤ j) :
    Polynomial.X * monicWZ h a j =
      monicWZ h a (j + 1) + Polynomial.C (betaZ h j) * monicWZ h a j +
        Polynomial.C (etaZ h a j) * monicWZ h a (j - 1) := by
  rcases eq_or_lt_of_le hj with rfl | hj1
  · simp [monicWZ, betaZ, etaZ, monicW]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = (m + 1 : ℕ) := ⟨(j - 1).toNat, by omega⟩
    have h1 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; rfl
    have h2 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    have hnot : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hge : (1 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := by omega
    rw [h1, h2]
    simp only [monicWZ, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, betaZ, hnot,
      Polynomial.C_0, zero_mul, add_zero, etaZ, hge, monicW]
    ring

private lemma etaW_identity {h a : ℝ} (hh : 0 < h) (ha : 1 / 2 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    etaW h a n =
      1 / 4 - a * (a - 1) / (4 * (a * (h + 1) + ((n : ℝ) - 1)) * (a * (h + 1) + n)) := by
  rw [etaW]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  field_simp [(by nlinarith : a * (h + 1) + ((n : ℝ) - 1) ≠ 0),
    (by nlinarith : a * (h + 1) + (n : ℝ) ≠ 0)]
  ring

private lemma etaW_pos {h a : ℝ} (hh : 0 < h) (ha : 1 / 2 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    0 < etaW h a n := by
  rw [etaW]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < a * h + (n : ℝ) := by nlinarith
  have h2 : 0 < a * (h + 2) + ((n : ℝ) - 1) := by nlinarith
  have h3 : 0 < a * (h + 1) + ((n : ℝ) - 1) := by nlinarith
  have h4 : 0 < a * (h + 1) + (n : ℝ) := by nlinarith
  positivity

private lemma etaW_sub_etaW_half_bound {h lam : ℝ} (hh : 0 < h) (hlam : 1 / 2 ≤ lam) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    0 ≤ etaW h (1 / 2) m - etaW h lam n ∧
      (1 / 2 < lam → m = 1 → n = 1 → 0 < etaW h (1 / 2) m - etaW h lam n) := by
  rw [etaW_identity hh hlam (le_trans hm hmn), etaW_identity hh le_rfl hm]
  set t1 : ℝ := (1 / 2 : ℝ) * (h + 1) + m
  set t2 : ℝ := lam * (h + 1) + n
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have ht1_gt : 1 < t1 := by dsimp [t1]; nlinarith
  have ht12 : t1 ≤ t2 := by dsimp [t1, t2]; nlinarith
  have hp1 : 0 < 4 * (t1 - 1) * t1 := mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hp2 : 0 < 4 * (t2 - 1) * t2 := mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hp12 : 4 * (t1 - 1) * t1 ≤ 4 * (t2 - 1) * t2 := by nlinarith
  rw [show (1 / 2 : ℝ) * (h + 1) + ((m : ℝ) - 1) = t1 - 1 by dsimp [t1]; ring,
    show lam * (h + 1) + ((n : ℝ) - 1) = t2 - 1 by dsimp [t2]; ring,
    show 1 / 4 - (1 / 2 : ℝ) * (1 / 2 - 1) / (4 * (t1 - 1) * t1) =
      1 / 4 + (1 / 4) / (4 * (t1 - 1) * t1) by ring]
  rcases le_or_gt 1 lam with hlam1 | hlam1
  · have h1 := div_nonneg (mul_nonneg (by linarith : 0 ≤ lam) (by linarith : 0 ≤ lam - 1)) hp2.le
    have h2 : 0 < (1 / 4 : ℝ) / (4 * (t1 - 1) * t1) := div_pos (by norm_num) hp1
    exact ⟨by linarith, fun _ _ _ ↦ by linarith⟩
  · have hu : lam * (1 - lam) ≤ 1 / 4 := by have := sq_nonneg (lam - 1 / 2); linarith
    have hd1 := div_le_div_of_nonneg_right hu hp2.le
    have hd2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 4) hp1 hp12
    have hrew : 1 / 4 - lam * (lam - 1) / (4 * (t2 - 1) * t2) =
        1 / 4 + lam * (1 - lam) / (4 * (t2 - 1) * t2) := by ring
    refine ⟨by linarith, fun hlt _ _ ↦ ?_⟩
    have hu' : lam * (1 - lam) < 1 / 4 := by have := sq_pos_of_pos (sub_pos.mpr hlt); linarith
    have hd1' := div_lt_div_of_pos_right hu' hp2
    linarith

private noncomputable def connCoeff (h lam : ℝ) : ℕ → ℤ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | 1, j => if j = 1 then 1 else 0
  | n + 2, j =>
      connCoeff h lam (n + 1) (j - 1) +
        (betaZ h j - betaZ h (n + 1 : ℤ)) * connCoeff h lam (n + 1) j +
        etaZ h (1 / 2) (j + 1) * connCoeff h lam (n + 1) (j + 1) -
        etaW h lam (n + 1) * connCoeff h lam n j

private lemma connCoeff_outside (h lam : ℝ) (n : ℕ) (j : ℤ)
    (hj : j < 0 ∨ (n : ℤ) < j) :
    connCoeff h lam n j = 0 := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    match n with
    | 0 => rw [connCoeff, ite_eq_right (by omega)]
    | 1 => rw [connCoeff, ite_eq_right (by omega)]
    | m + 2 =>
      rw [connCoeff, ih (m + 1) (by omega) (j - 1) (by omega),
        ih (m + 1) (by omega) j (by omega), ih m (by omega) j (by omega)]
      have h3 : etaZ h (1 / 2) (j + 1) * connCoeff h lam (m + 1) (j + 1) = 0 := by
        rcases le_or_gt (j + 1) 0 with hj1 | hj1
        · rw [etaZ, ite_eq_right (by omega), zero_mul]
        · rw [ih (m + 1) (by omega) (j + 1) (by omega), mul_zero]
      rw [h3]; ring

private lemma connCoeff_nonneg_and_mono {h lam : ℝ} (hh : 0 < h) (hlam : 1 / 2 ≤ lam) (n : ℕ) :
    (∀ j : ℤ, 0 ≤ connCoeff h lam n j) ∧
      (1 ≤ n → ∀ j : ℤ, connCoeff h lam (n - 1) (j - 1) ≤ connCoeff h lam n j) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨fun j ↦ ?_, fun h0 ↦ absurd h0 (by omega)⟩
      rw [connCoeff]; split_ifs <;> norm_num
    | 1 =>
      refine ⟨fun j ↦ by rw [connCoeff]; split_ifs <;> norm_num, fun _ j ↦ ?_⟩
      rw [Nat.sub_self, connCoeff, connCoeff]
      split_ifs <;> try omega
      · exact le_rfl
      · exact le_rfl
    | m + 2 =>
      rcases ih (m + 1) (by omega) with ⟨hnn1, hmono1⟩
      have hmono1' := hmono1 (by omega)
      have hstep : ∀ j : ℤ, connCoeff h lam (m + 1) (j - 1) ≤ connCoeff h lam (m + 2) j := by
        intro j
        rcases lt_or_ge j 0 with hj0 | hj0
        · rw [connCoeff_outside h lam (m + 2) j (Or.inl hj0),
            connCoeff_outside h lam (m + 1) (j - 1) (Or.inl (by omega))]
        · rcases lt_or_ge ((m + 2 : ℕ) : ℤ) j with hjm | hjm
          · rw [connCoeff_outside h lam (m + 2) j (Or.inr hjm),
              connCoeff_outside h lam (m + 1) (j - 1) (Or.inr (by omega))]
          · rcases eq_or_lt_of_le hjm with rfl | hjm1
            · rw [connCoeff]
              have h2 := connCoeff_outside h lam (m + 1) ((m + 2 : ℕ) : ℤ)
                (Or.inr (by exact_mod_cast Nat.lt_succ_self (m + 1)))
              have h3 := connCoeff_outside h lam (m + 1) (((m + 2 : ℕ) : ℤ) + 1)
                (Or.inr (by omega))
              have h4 := connCoeff_outside h lam m ((m + 2 : ℕ) : ℤ) (Or.inr (by omega))
              rw [h2, h3, h4]; ring_nf; exact le_rfl
            · rcases eq_or_lt_of_le (by omega : j ≤ ((m + 1 : ℕ) : ℤ)) with hjm2 | hjm3
              · rw [hjm2, connCoeff]
                have h3 := connCoeff_outside h lam (m + 1) (((m + 1 : ℕ) : ℤ) + 1)
                  (Or.inr (by omega))
                have h4 := connCoeff_outside h lam m ((m + 1 : ℕ) : ℤ)
                  (Or.inr (by exact_mod_cast Nat.lt_succ_self m))
                push_cast at h3 h4 ⊢
                rw [sub_self, zero_mul, add_zero, h3, mul_zero, add_zero, h4, mul_zero, sub_zero]
              · rw [connCoeff]
                have hbm : betaZ h ((m : ℤ) + 1) = 0 := by rw [betaZ, ite_eq_right (by omega)]
                have heta : etaZ h (1 / 2) (j + 1) = etaW h (1 / 2) (j.toNat + 1) := by
                  rw [etaZ, ite_eq_left (by omega), show (j + 1).toNat = j.toNat + 1 by omega]
                rw [hbm, sub_zero, heta]
                have ht1 := mul_nonneg (betaZ_nonneg hh j) (hnn1 j)
                have ht2 := mul_nonneg (etaW_sub_etaW_half_bound hh hlam
                  (by omega : 1 ≤ j.toNat + 1) (by omega : j.toNat + 1 ≤ m + 1)).1 (hnn1 (j + 1))
                have ht3 := mul_nonneg (etaW_pos hh hlam (by omega : 1 ≤ m + 1)).le
                  (sub_nonneg.mpr (by simpa using hmono1' (j + 1)))
                linarith
      exact ⟨fun j ↦ le_trans (hnn1 (j - 1)) (hstep j), fun _ j ↦ by simpa using hstep j⟩

private lemma connCoeff_ge_two_zero_pos {h lam : ℝ} (hh : 0 < h) (hlam : 1 / 2 < lam)
    {n : ℕ} (hn : 2 ≤ n) :
    0 < connCoeff h lam n 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero =>
    rw [connCoeff]
    have h1 : connCoeff h lam 1 (0 - 1 : ℤ) = 0 := by simp [connCoeff]
    have h2 : connCoeff h lam 1 (0 : ℤ) = 0 := by simp [connCoeff]
    have h3 : connCoeff h lam 1 (0 + 1 : ℤ) = 1 := by simp [connCoeff]
    have h4 : connCoeff h lam 0 (0 : ℤ) = 1 := by simp [connCoeff]
    have heta : etaZ h (1 / 2) (0 + 1 : ℤ) = etaW h (1 / 2) 1 := by
      rw [etaZ, ite_eq_left (by omega)]; rfl
    rw [h1, h2, h3, h4, heta]
    linarith [(etaW_sub_etaW_half_bound hh hlam.le le_rfl le_rfl).2 hlam rfl rfl]
  | succ m ih =>
    have ih' := ih (by omega)
    rw [connCoeff]
    have h1 := connCoeff_outside h lam (m + 2) (-1) (Or.inl (by omega))
    have hb0 : betaZ h (0 : ℤ) = h / (2 * (h + 1)) := by simp [betaZ]
    have hbm : betaZ h (((m + 1 : ℕ) : ℤ) + 1) = 0 := by rw [betaZ, ite_eq_right (by omega)]
    have heta : etaZ h (1 / 2) (1 : ℤ) = etaW h (1 / 2) 1 := by
      rw [etaZ, ite_eq_left (by omega)]; rfl
    rcases connCoeff_nonneg_and_mono hh hlam.le (m + 2) with ⟨hnn2, hmono2⟩
    have hmono2' := hmono2 (by omega) 1
    rw [show (1 : ℤ) - 1 = 0 by norm_num, show m + 2 - 1 = m + 1 by omega] at hmono2'
    push_cast at h1 hbm hmono2' ⊢
    rw [h1, hb0, hbm, sub_zero, heta]
    have ht1 := mul_pos (by positivity : 0 < h / (2 * (h + 1))) ih'
    have ht2 := mul_nonneg (etaW_sub_etaW_half_bound hh hlam.le le_rfl
      (by omega : 1 ≤ m + 2)).1 (hnn2 1)
    have ht3 := mul_nonneg (etaW_pos hh hlam.le (by omega : 1 ≤ m + 2)).le
      (sub_nonneg.mpr hmono2')
    linarith

private lemma sum_Icc_shift_add {R : Type*} [AddCommMonoid R] (f : ℤ → R) (M : ℤ)
    (hf_left : f (-2) = 0) (hf_right : f M = 0) :
    (∑ x ∈ Finset.Icc (-1 : ℤ) M, f x) = ∑ j ∈ Finset.Icc (-1 : ℤ) M, f (j - 1) := by
  have h1 : (∑ x ∈ Finset.Icc (-1 : ℤ) M, f x) =
      ∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), f (j - 1) :=
    Finset.sum_nbij (· + 1) (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
      (fun _ _ _ _ h ↦ add_right_cancel h)
      (fun j hj ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image] at hj ⊢
        exact ⟨j - 1, by omega, by omega⟩)
      (fun x _ ↦ by rw [add_sub_cancel_right])
  have hleft : (∑ j ∈ Finset.Icc (0 : ℤ) (M + 1), f (j - 1)) =
      ∑ j ∈ Finset.Icc (-1 : ℤ) (M + 1), f (j - 1) :=
    Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun j hj hnj ↦ by
      simp only [Finset.mem_Icc] at hj hnj; rw [show j - 1 = -2 by omega, hf_left]
  have hright : (∑ j ∈ Finset.Icc (-1 : ℤ) M, f (j - 1)) =
      ∑ j ∈ Finset.Icc (-1 : ℤ) (M + 1), f (j - 1) :=
    Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hnj ↦ by
      simp only [Finset.mem_Icc] at hj hnj; rw [show j - 1 = M by omega, hf_right]
  rw [h1, hleft, hright]

private lemma sum_Icc_shift_sub {R : Type*} [AddCommMonoid R] (f : ℤ → R) (M : ℤ)
    (hf_left : f (-1) = 0) (hf_right : f (M + 1) = 0) :
    (∑ x ∈ Finset.Icc (-1 : ℤ) M, f x) = ∑ j ∈ Finset.Icc (-1 : ℤ) M, f (j + 1) := by
  have h1 : (∑ x ∈ Finset.Icc (-1 : ℤ) M, f x) =
      ∑ j ∈ Finset.Icc (-2 : ℤ) (M - 1), f (j + 1) :=
    Finset.sum_nbij (· - 1) (fun x hx ↦ by simp only [Finset.mem_Icc] at hx ⊢; omega)
      (fun a _ b _ (h : a - 1 = b - 1) ↦ by omega)
      (fun j hj ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image] at hj ⊢
        exact ⟨j + 1, by omega, by omega⟩)
      (fun x _ ↦ by rw [sub_add_cancel])
  have hleft : (∑ j ∈ Finset.Icc (-1 : ℤ) (M - 1), f (j + 1)) =
      ∑ j ∈ Finset.Icc (-2 : ℤ) (M - 1), f (j + 1) :=
    Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun j hj hnj ↦ by
      simp only [Finset.mem_Icc] at hj hnj; rw [show j + 1 = -1 by omega, hf_left]
  have hright : (∑ j ∈ Finset.Icc (-1 : ℤ) (M - 1), f (j + 1)) =
      ∑ j ∈ Finset.Icc (-1 : ℤ) M, f (j + 1) :=
    Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hnj ↦ by
      simp only [Finset.mem_Icc] at hj hnj; rw [show j + 1 = M + 1 by omega, hf_right]
  rw [h1, ← hleft, hright]

private lemma monicW_eq_sum_connCoeff (h lam : ℝ) (n : ℕ) :
    monicW h lam n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (connCoeff h lam n j) * monicW h (1 / 2) j := by
  have hsum_Icc : ∀ (k : ℕ) (M : ℤ), (k : ℤ) ≤ M →
      (∑ j ∈ Finset.Icc (-1 : ℤ) M,
        Polynomial.C (connCoeff h lam k j) * monicWZ h (1 / 2) j) =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (connCoeff h lam k j) * monicW h (1 / 2) j := by
    intro k M hkM
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hkM |>.trans'
      (Finset.Icc_subset_Icc_left (by omega : (-1 : ℤ) ≤ 0)))]
    · refine Finset.sum_nbij Int.toNat
        (fun x hx ↦ by simp only [Finset.mem_Icc] at hx; simp only [Finset.mem_range]; omega)
        (fun a ha b hb hab ↦ by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega)
        (fun j hj ↦ by
          simp only [Finset.mem_coe, Finset.mem_range, Set.mem_image, Finset.mem_Icc] at hj ⊢
          exact ⟨j, ⟨by omega, by omega⟩, Int.toNat_natCast j⟩)
        (fun x hx ↦ by
          simp only [Finset.mem_Icc] at hx
          rw [monicWZ, ite_eq_left hx.1, Int.toNat_of_nonneg hx.1])
    · intro x hx hnx
      simp only [Finset.mem_Icc] at hx hnx
      rw [connCoeff_outside h lam k x (by omega), Polynomial.C_0, zero_mul]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [monicW, connCoeff]
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, Nat.cast_one]
      rw [show connCoeff h lam 1 0 = 0 by simp [connCoeff],
        show connCoeff h lam 1 1 = 1 by simp [connCoeff]]
      simp [monicW]
    | m + 2 =>
      let M : ℤ := ((m + 3 : ℕ) : ℤ)
      rw [← hsum_Icc (m + 2) M (by omega)]
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      rw [← hsum_Icc (m + 1) M (by omega)] at ih1
      rw [← hsum_Icc m M (by omega)] at ih0
      rw [monicW, ih1, ih0, Finset.mul_sum, Finset.mul_sum]
      have hX : ∑ x ∈ Finset.Icc (-1 : ℤ) M,
            Polynomial.X * (Polynomial.C (connCoeff h lam (m + 1) x) *
              monicWZ h (1 / 2) x) =
          ∑ x ∈ Finset.Icc (-1 : ℤ) M,
            (Polynomial.C (connCoeff h lam (m + 1) x) * monicWZ h (1 / 2) (x + 1) +
              Polynomial.C (betaZ h x * connCoeff h lam (m + 1) x) *
                monicWZ h (1 / 2) x +
              Polynomial.C (etaZ h (1 / 2) x * connCoeff h lam (m + 1) x) *
                monicWZ h (1 / 2) (x - 1)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rcases lt_or_ge x 0 with hx0 | hx0
        · rw [connCoeff_outside h lam (m + 1) x (Or.inl hx0)]; simp
        · rw [mul_left_comm, X_mul_monicWZ h (1 / 2) hx0]
          simp only [Polynomial.C_mul]; ring
      have hshift1 := sum_Icc_shift_add
        (fun x ↦ Polynomial.C (connCoeff h lam (m + 1) x) * monicWZ h (1 / 2) (x + 1)) M
        (by rw [connCoeff_outside h lam (m + 1) (-2) (Or.inl (by omega)), Polynomial.C_0, zero_mul])
        (by rw [connCoeff_outside h lam (m + 1) M (Or.inr (by dsimp [M]; omega)),
          Polynomial.C_0, zero_mul])
      have hshift2 := sum_Icc_shift_sub
        (fun x ↦ Polynomial.C (etaZ h (1 / 2) x * connCoeff h lam (m + 1) x) *
          monicWZ h (1 / 2) (x - 1)) M
        (by rw [connCoeff_outside h lam (m + 1) (-1) (Or.inl (by omega)),
          mul_zero, Polynomial.C_0, zero_mul])
        (by rw [connCoeff_outside h lam (m + 1) (M + 1) (Or.inr (by dsimp [M]; omega)),
          mul_zero, Polynomial.C_0, zero_mul])
      simp only [sub_add_cancel, add_sub_cancel_right] at hshift1 hshift2
      rw [hX, Finset.sum_add_distrib, Finset.sum_add_distrib, hshift1, hshift2]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbetam : betaZ h ((m : ℤ) + 1) = 0 := by rw [betaZ, ite_eq_right (by omega)]
      rw [connCoeff, hbetam, sub_zero]
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
      ring

private lemma eval_sum_C_mul (s : Finset ℕ) (c : ℕ → ℝ) (p : ℕ → ℝ[X]) (x : ℝ) :
    (∑ j ∈ s, Polynomial.C (c j) * p j).eval x = ∑ j ∈ s, c j * (p j).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_add, eval_mul, eval_C, ih]

/-- **Positive connection formula**: for `1 / 2 ≤ lam`, `0 < c`, `K = c / (2 * lam)`, and
`N : ℕ`, there exists `d : ℕ → ℝ` such that:
1. `0 ≤ d j` for all `j ≤ N`;
2. `∑ j ∈ Finset.range (N + 1), d j = 1`;
3. `auxW c lam N x = ∑ j ∈ Finset.range (N + 1), d j * auxW K (1 / 2) j x` for all `x : ℝ`;
4. if `1 / 2 < lam` and `3 ≤ N`, then `0 < d 1`. -/
theorem positive_connection {lam c K : ℝ} (hlam : 1 / 2 ≤ lam) (hc : 0 < c)
    (hK : K = c / (2 * lam)) (N : ℕ) :
    ∃ d : ℕ → ℝ,
      (∀ j ≤ N, 0 ≤ d j) ∧
      (∑ j ∈ Finset.range (N + 1), d j = 1) ∧
      (∀ x : ℝ, auxW c lam N x = ∑ j ∈ Finset.range (N + 1), d j * auxW K (1 / 2) j x) ∧
      (1 / 2 < lam → 3 ≤ N → 0 < d 1) := by
  set h : ℝ := c / lam
  have hlam_pos : 0 < lam := by linarith
  have hh_pos : 0 < h := div_pos hc hlam_pos
  have hK_pos : 0 < K := by rw [hK]; positivity
  have hc_eq : c = lam * h := by dsimp [h]; field_simp [hlam_pos.ne']
  have hK_eq : K = (1 / 2) * h := by rw [hK]; dsimp [h]; ring
  let d : ℕ → ℝ := fun j ↦ (leadW h lam N / leadW h (1 / 2) j) * connCoeff h lam N j
  have hd_nonneg : ∀ j ≤ N, 0 ≤ d j := fun j _ ↦ mul_nonneg
    (div_nonneg (leadW_pos hh_pos hlam_pos N).le (leadW_pos hh_pos (by norm_num) j).le)
    ((connCoeff_nonneg_and_mono hh_pos hlam N).1 j)
  have hd_eval : ∀ x : ℝ,
      auxW c lam N x = ∑ j ∈ Finset.range (N + 1), d j * auxW K (1 / 2) j x := by
    intro x
    rw [auxW_natCast, hc_eq, auxWPoly_eq_leadW_mul_monicW hh_pos hlam_pos N,
      monicW_eq_sum_connCoeff h lam N, eval_mul, eval_C, eval_sum_C_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [auxW_natCast, hK_eq, auxWPoly_eq_leadW_mul_monicW hh_pos (by norm_num) j,
      eval_mul, eval_C]
    have hlj : leadW h (1 / 2) j ≠ 0 := (leadW_pos hh_pos (by norm_num) j).ne'
    dsimp [d]; field_simp [hlj]
  have hd_sum : ∑ j ∈ Finset.range (N + 1), d j = 1 := by
    have h1 := hd_eval 1
    rw [auxW_eval_one hc hlam_pos (N : ℤ) (by omega)] at h1
    have hsum : (∑ j ∈ Finset.range (N + 1), d j * auxW K (1 / 2) (j : ℤ) 1) =
        ∑ j ∈ Finset.range (N + 1), d j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [auxW_eval_one hK_pos (by norm_num) (j : ℤ) (by omega), mul_one]
    linarith
  have hd_one : 1 / 2 < lam → 3 ≤ N → 0 < d 1 := by
    intro hlam_lt hN3
    have hmono := (connCoeff_nonneg_and_mono hh_pos hlam N).2 (by omega : 1 ≤ N) 1
    rw [show (1 : ℤ) - 1 = 0 by norm_num] at hmono
    have hpos0 := connCoeff_ge_two_zero_pos hh_pos hlam_lt (by omega : 2 ≤ N - 1)
    exact mul_pos (div_pos (leadW_pos hh_pos hlam_pos N) (leadW_pos hh_pos (by norm_num) 1))
      (lt_of_lt_of_le hpos0 hmono)
  exact ⟨d, hd_nonneg, hd_sum, hd_eval, hd_one⟩

end PositiveConnection

section BenchmarkVerification

/-- Concrete non-vacuity sanity check verifying cell membership, explicit polynomial values,
strict upward step `U 1 1 (-1 / 2) < U 1 2 (-1 / 2)`, and non-degenerate convex weights
from `positive_connection` at `α = 1`, `lam = 1`, `c = 2`, `K = 1`, `N = 3`. -/
theorem benchmark_auxiliary_connection :
    (-1 / 2 : ℝ) ∈ Set.Icc (xi 1 0) (xi 1 1) ∧
      U 1 1 (-1 / 2) < U 1 2 (-1 / 2) ∧
      ∃ d : ℕ → ℝ,
        (∀ j ≤ 3, 0 ≤ d j) ∧
        (∑ j ∈ Finset.range 4, d j = 1) ∧
        (∀ x : ℝ, auxW 2 1 3 x = ∑ j ∈ Finset.range 4, d j * auxW 1 (1 / 2) j x) ∧
        0 < d 1 := by
  have hx : (-1 / 2 : ℝ) ∈ Set.Icc (xi 1 0) (xi 1 1) := by
    rw [xi_zero, xi_one (by norm_num)]; norm_num
  have hlt : (-1 / 2 : ℝ) < xi 1 1 := by rw [xi_one (by norm_num)]; norm_num
  rcases positive_connection (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (1 : ℝ) = 2 / (2 * 1)) 3 with ⟨d, h1, h2, h3, h4⟩
  exact ⟨hx, U_lt_succ_on_cell (by norm_num) le_rfl hx hlt,
    ⟨d, h1, h2, h3, h4 (by norm_num) le_rfl⟩⟩

end BenchmarkVerification

end Papers.arxiv_2609_15473
