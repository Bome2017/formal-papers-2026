module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang,
   "Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows",
   arXiv:2608.26599 (v1), https://arxiv.org/abs/2608.26599. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26599.BipartiteMatchings
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.List

/-!
# Matrix Scaling and Accelerated Cooling Schedule for the Permanent

Deterministic bipartite potential matrix-scaling preprocessing for nonnegative matrices with
positive permanent and the accelerated simulated-annealing cooling schedule for bipartite matching
partition functions under standard Lean axioms.

## Main declarations

* `IsUnitScaledMatrix`, `isUnitScaledMatrix_of_zero_one`,
  `one_le_perfectPartFn_of_isUnitScaledMatrix`: `[0, 1]`-valued matrices with a weight-`1` matching.
* `scalingPerm`, `walkPot`, `rowScale`, `colScale`, `scaledMatrix`,
  `isUnitScaledMatrix_scaledMatrix`, `permanent_eq_mul_scaledMatrix`: Bellman–Ford scaling.
* `coolingFloor`, `truncMatrix`, `coolingHorizon`, `coolingActivity`, `coolingCap`, `coolingDelta`:
  floored target matrix, continuous cooling trajectory, and step-stability bounds.
* `coolingRawTime`, `coolingLen`, `coolingTime`, `coolingMatrix`, `coolingLen_le_mul_log_sq`,
  `perfectPartFn_truncMatrix_eq_prod_coolingMatrix_ratios`: discrete $O(n (\log n)^2)$ schedule.

## Source correspondence

* `arXiv:2608.26599v1` (`main.tex`, ,
  , , lines 242–382), invoking
  Bezáková, Štefankovič, Vazirani, and Vigoda (2008).

## Formalization Notes

None.
-/

public section

open Finset Equiv

namespace Papers.arxiv_2608_26599

variable {n : ℕ}

/-! ### 1. Unit-Scaled Matrices and Multiplicative Bellman–Ford Potential Scaling -/

/-- A real `n × n` matrix `B` is unit-scaled if all entries lie in `[0, 1]` and some perfect
matching consists solely of edges of weight `1`. -/
def IsUnitScaledMatrix (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, B i j ∈ Set.Icc 0 1) ∧ ∃ M : PerfectMatching n, ∀ e ∈ M.1, B e.1 e.2 = 1

theorem isUnitScaledMatrix_def (B : Matrix (Fin n) (Fin n) ℝ) : IsUnitScaledMatrix B ↔
    (∀ i j : Fin n, B i j ∈ Set.Icc 0 1) ∧ ∃ M : PerfectMatching n, ∀ e ∈ M.1, B e.1 e.2 = 1 :=
  Iff.rfl
@[simp] theorem isUnitScaledMatrix_iff (B : Matrix (Fin n) (Fin n) ℝ) : IsUnitScaledMatrix B ↔
    (∀ i j : Fin n, B i j ∈ Set.Icc 0 1) ∧ ∃ M : PerfectMatching n, ∀ e ∈ M.1, B e.1 e.2 = 1 :=
  Iff.rfl

theorem one_le_perfectPartFn_of_isUnitScaledMatrix {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) : 1 ≤ perfectPartFn B := by
  rcases hB.2 with ⟨M, hM⟩
  have hMw : matchingWeight B M.1 = 1 := by
    rw [matchingWeight_def]; exact Finset.prod_eq_one fun e he ↦ hM e he
  rw [perfectPartFn_def, ← hMw]
  exact Finset.single_le_sum (fun N _ ↦ matchingWeight_nonneg (fun i j ↦ (hB.1 i j).1) N.1)
    (mem_univ M)

theorem isUnitScaledMatrix_of_zero_one {A : Matrix (Fin n) (Fin n) ℝ}
    (h01 : ∀ i j : Fin n, A i j = 0 ∨ A i j = 1) (hper : 0 < A.permanent) :
    IsUnitScaledMatrix A := by
  rw [isUnitScaledMatrix_def]; refine ⟨fun i j ↦ by rcases h01 i j with h | h <;> simp [h], ?_⟩
  have hpos : 0 < ∑ M : PerfectMatching n, matchingWeight A M.1 := by
    rwa [← perfectPartFn_def, perfectPartFn_eq_permanent]
  obtain ⟨M, _, hM⟩ := Finset.exists_lt_of_sum_lt (s := (Finset.univ : Finset (PerfectMatching n)))
    (f := fun _ ↦ (0 : ℝ)) (by simpa using hpos)
  refine ⟨M, fun e he ↦ (h01 e.1 e.2).resolve_left fun h0 ↦ ?_⟩
  rw [matchingWeight_def, Finset.prod_eq_zero he h0] at hM; exact lt_irrefl 0 hM

/-- Permutation maximizing $\prod_i A_{i, \sigma(i)}$ over `Equiv.Perm (Fin n)`. -/
noncomputable def scalingPerm (A : Matrix (Fin n) (Fin n) ℝ) : Equiv.Perm (Fin n) :=
  (Finset.exists_max_image Finset.univ (fun σ : Equiv.Perm (Fin n) ↦ ∏ i : Fin n, A i (σ i))
    ⟨1, Finset.mem_univ 1⟩).choose

theorem scalingPerm_def (A : Matrix (Fin n) (Fin n) ℝ) : scalingPerm A =
    (Finset.exists_max_image Finset.univ (fun σ : Equiv.Perm (Fin n) ↦ ∏ i : Fin n, A i (σ i))
      ⟨1, Finset.mem_univ 1⟩).choose := by rfl

private theorem prod_le_prod_scalingPerm (A : Matrix (Fin n) (Fin n) ℝ) (π : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, A i (π i) ≤ ∏ i : Fin n, A i (scalingPerm A i) :=
  (Finset.exists_max_image Finset.univ (fun σ : Equiv.Perm (Fin n) ↦ ∏ i : Fin n, A i (σ i))
    ⟨1, Finset.mem_univ 1⟩).choose_spec.2 π (Finset.mem_univ π)

private theorem permanent_eq_sum_perm_row (A : Matrix (Fin n) (Fin n) ℝ) :
    A.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]; rfl

private theorem prod_scalingPerm_pos {A : Matrix (Fin n) (Fin n) ℝ} (hper : 0 < A.permanent) :
    0 < ∏ i : Fin n, A i (scalingPerm A i) := by
  rw [permanent_eq_sum_perm_row] at hper
  obtain ⟨σ, _, hσ⟩ := Finset.exists_lt_of_sum_lt (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (f := fun _ ↦ (0 : ℝ)) (by simpa using hper)
  exact hσ.trans_le (prod_le_prod_scalingPerm A σ)

theorem entry_scalingPerm_pos {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (hper : 0 < A.permanent) (i : Fin n) :
    0 < A i (scalingPerm A i) :=
  lt_of_le_of_ne (hA i (scalingPerm A i)) fun hz ↦
    (prod_scalingPerm_pos hper).ne' (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm)

/-- Multiplicative walk weight along a vertex list under unit-diagonal normalization by `σ`. -/
noncomputable def scalingWalkWeight (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : Fin n → List (Fin n) → ℝ
  | _, [] => 1
  | i, k :: rest => (A i (σ i))⁻¹ * A i (σ k) * scalingWalkWeight A σ k rest

theorem scalingWalkWeight_def (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (l : List (Fin n)) : scalingWalkWeight A σ i l = match l with
      | [] => 1
      | k :: rest => (A i (σ i))⁻¹ * A i (σ k) * scalingWalkWeight A σ k rest := by cases l <;> rfl
@[simp] theorem scalingWalkWeight_nil (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : scalingWalkWeight A σ i [] = 1 := by rfl
@[simp] theorem scalingWalkWeight_cons (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (i k : Fin n) (rest : List (Fin n)) : scalingWalkWeight A σ i (k :: rest) =
      (A i (σ i))⁻¹ * A i (σ k) * scalingWalkWeight A σ k rest := by rfl

private theorem scalingWalkWeight_append_cons (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : ∀ (as : List (Fin n)) (i k : Fin n) (bs : List (Fin n)),
      scalingWalkWeight A σ i (as ++ k :: bs) =
        scalingWalkWeight A σ i (as ++ [k]) * scalingWalkWeight A σ k bs
  | [], _, _, _ => by simp
  | x :: xs, _, k, bs => by
      simp only [List.cons_append, scalingWalkWeight_cons,
        scalingWalkWeight_append_cons A σ xs x k bs, mul_assoc]

private theorem scalingWalkWeight_snoc_eq_prod (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : ∀ (xs : List (Fin n)) (u v : Fin n),
      scalingWalkWeight A σ u (xs ++ [v]) = ∏ r : Fin (xs.length + 1),
        (A (u :: xs)[r.1] (σ (u :: xs)[r.1]))⁻¹ * A (u :: xs)[r.1] (σ (xs ++ [v])[r.1])
  | [], _, _ => by simp
  | y :: ys, u, v => by
      change (A u (σ u))⁻¹ * A u (σ y) * scalingWalkWeight A σ y (ys ++ [v]) = _
      rw [scalingWalkWeight_snoc_eq_prod A σ ys y v]
      exact (Fin.prod_univ_succ fun r ↦ (A (u :: y :: ys)[r.1] (σ (u :: y :: ys)[r.1]))⁻¹ *
        A (u :: y :: ys)[r.1] (σ (y :: ys ++ [v])[r.1])).symm

private theorem scalingWalkWeight_cycle_le_one {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (hper : 0 < A.permanent)
    {i : Fin n} {as : List (Fin n)} (hnd : (i :: as).Nodup) :
    scalingWalkWeight A (scalingPerm A) i (as ++ [i]) ≤ 1 := by
  set σ := scalingPerm A; set c : List (Fin n) := i :: as
  let f : Fin n → ℝ := fun x ↦ (A x (σ x))⁻¹ * A x (σ (c.formPerm x))
  have hstep : scalingWalkWeight A σ i (as ++ [i]) = ∏ r : Fin c.length, f c[r.1] := by
    rw [scalingWalkWeight_snoc_eq_prod]; refine Finset.prod_congr rfl fun ⟨rv, hrv⟩ _ ↦ ?_
    dsimp only [f]; congr 2; by_cases hr : rv < as.length
    · rw [List.formPerm_apply_lt_getElem c hnd rv (by simp [c]; omega),
        List.getElem_append_left hr]; rfl
    · have hreq : rv = as.length := by have : c.length = as.length + 1 := rfl; omega
      subst hreq; rw [List.getElem_append_right (le_refl _), List.getElem_singleton]
      exact congrArg σ (List.formPerm_apply_getElem_length i as).symm
  have hmap : (c.map f).prod = ∏ r : Fin c.length, f c[r.1] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := c), List.map_ofFn]
    exact List.prod_ofFn
  have huniv : ∏ x ∈ c.toFinset, f x = ∏ x : Fin n, f x :=
    Finset.prod_subset (Finset.subset_univ _) fun x _ hx ↦ by
      dsimp only [f]; rw [List.formPerm_apply_of_notMem (mt List.mem_toFinset.mpr hx),
        inv_mul_cancel₀ (entry_scalingPerm_pos hA hper x).ne']
  rw [hstep, ← hmap, ← List.prod_toFinset f hnd, huniv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]
  exact (inv_mul_le_iff₀ (prod_scalingPerm_pos hper)).mpr
    (by simpa using prod_le_prod_scalingPerm A (c.formPerm.trans σ))

/-- Bellman–Ford maximum simple-walk potential starting from left vertex `i`. -/
noncomputable def walkPot (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (Finset.univ.filter fun w : Σ m : Fin n, (Fin m.1 → Fin n) ↦
    (i :: List.ofFn w.2).Nodup).sup' ⟨⟨⟨0, i.pos⟩, Fin.elim0⟩, by simp⟩
    fun w ↦ scalingWalkWeight A (scalingPerm A) i (List.ofFn w.2)

theorem walkPot_def (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : walkPot A i =
    (Finset.univ.filter fun w : Σ m : Fin n, (Fin m.1 → Fin n) ↦
      (i :: List.ofFn w.2).Nodup).sup' ⟨⟨⟨0, i.pos⟩, Fin.elim0⟩, by simp⟩
      (fun w ↦ scalingWalkWeight A (scalingPerm A) i (List.ofFn w.2)) := by rfl

private theorem scalingWalkWeight_nonneg {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (σ : Equiv.Perm (Fin n)) :
    ∀ (l : List (Fin n)) (i : Fin n), 0 ≤ scalingWalkWeight A σ i l
  | [], _ => zero_le_one
  | k :: rest, i => mul_nonneg (mul_nonneg (inv_nonneg.mpr (hA i (σ i))) (hA i (σ k)))
      (scalingWalkWeight_nonneg hA σ rest k)

theorem one_le_walkPot (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : 1 ≤ walkPot A i := by
  let w₀ : Σ m : Fin n, (Fin m.1 → Fin n) := ⟨⟨0, i.pos⟩, Fin.elim0⟩
  have hw₀ : scalingWalkWeight A (scalingPerm A) i (List.ofFn w₀.2) = 1 := by simp [w₀]
  rw [walkPot_def, ← hw₀]
  exact Finset.le_sup' (s := Finset.univ.filter fun w : Σ m : Fin n, (Fin m.1 → Fin n) ↦
      (i :: List.ofFn w.2).Nodup)
    (fun w ↦ scalingWalkWeight A (scalingPerm A) i (List.ofFn w.2))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, by simp [w₀]⟩)

theorem walkPot_pos (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : 0 < walkPot A i :=
  zero_lt_one.trans_le (one_le_walkPot A i)

private theorem le_walkPot_of_nodup (A : Matrix (Fin n) (Fin n) ℝ) {i : Fin n} {l : List (Fin n)}
    (hnd : (i :: l).Nodup) : scalingWalkWeight A (scalingPerm A) i l ≤ walkPot A i := by
  have hlen : (i :: l).length ≤ n := by simpa [Fintype.card_fin] using hnd.length_le_card
  let w : Σ m : Fin n, (Fin m.1 → Fin n) := ⟨⟨l.length, by simp at hlen; omega⟩, fun r ↦ l[r.1]⟩
  have hof : List.ofFn w.2 = l := List.ofFn_getElem
  rw [walkPot_def, ← hof]
  exact Finset.le_sup' (s := Finset.univ.filter fun w' : Σ m : Fin n, (Fin m.1 → Fin n) ↦
      (i :: List.ofFn w'.2).Nodup)
    (fun w' ↦ scalingWalkWeight A (scalingPerm A) i (List.ofFn w'.2))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by rwa [hof]⟩)

/-- Row scaling factors normalizing a maximum-weight matching and Bellman–Ford potentials. -/
noncomputable def rowScale (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (walkPot A i * A i (scalingPerm A i))⁻¹
theorem rowScale_def (A : Matrix (Fin n) (Fin n) ℝ) :
    rowScale A = fun i ↦ (walkPot A i * A i (scalingPerm A i))⁻¹ := by rfl

/-- Column scaling factors derived from Bellman–Ford potentials along `scalingPerm A`. -/
noncomputable def colScale (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  walkPot A ((scalingPerm A).symm j)
theorem colScale_def (A : Matrix (Fin n) (Fin n) ℝ) :
    colScale A = fun j ↦ walkPot A ((scalingPerm A).symm j) := by rfl

/-- Diagonally rescaled matrix `rowScale A i * A i j * colScale A j`. -/
noncomputable def scaledMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ rowScale A i * A i j * colScale A j
theorem scaledMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) :
    scaledMatrix A = Matrix.of fun i j ↦ rowScale A i * A i j * colScale A j := by rfl
@[simp] theorem scaledMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    scaledMatrix A i j = rowScale A i * A i j * colScale A j := by rfl

theorem rowScale_pos {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (hper : 0 < A.permanent) (i : Fin n) : 0 < rowScale A i :=
  inv_pos.mpr (mul_pos (walkPot_pos A i) (entry_scalingPerm_pos hA hper i))
theorem colScale_pos (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : 0 < colScale A j :=
  walkPot_pos A ((scalingPerm A).symm j)

/-- Bellman–Ford potential scaling maps any nonnegative matrix with positive permanent to a
unit-scaled matrix in `[0, 1]` with weight `1` along `scalingPerm A`. -/
theorem isUnitScaledMatrix_scaledMatrix {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (hper : 0 < A.permanent) :
    IsUnitScaledMatrix (scaledMatrix A) := by
  have hdiag : ∀ i : Fin n, scaledMatrix A i (scalingPerm A i) = 1 := fun i ↦ by
    change (walkPot A i * A i (scalingPerm A i))⁻¹ * A i (scalingPerm A i) *
      walkPot A ((scalingPerm A).symm (scalingPerm A i)) = 1
    rw [Equiv.symm_apply_apply]
    have := (walkPot_pos A i).ne'; have := (entry_scalingPerm_pos hA hper i).ne'; field_simp
  rw [isUnitScaledMatrix_def]
  refine ⟨fun i j ↦ ⟨mul_nonneg (mul_nonneg (rowScale_pos hA hper i).le (hA i j))
    (colScale_pos A j).le, ?_⟩, ⟨(perfectMatchingEquivPerm n).symm (scalingPerm A), fun e he ↦ ?_⟩⟩
  · set k := (scalingPerm A).symm j
    rw [show j = scalingPerm A k from ((scalingPerm A).apply_symm_apply j).symm]
    change (walkPot A i * A i (scalingPerm A i))⁻¹ * A i (scalingPerm A k) *
      walkPot A ((scalingPerm A).symm (scalingPerm A k)) ≤ 1
    rw [Equiv.symm_apply_apply, mul_inv]
    rcases Finset.exists_mem_eq_sup' ⟨⟨⟨0, k.pos⟩, Fin.elim0⟩, by simp⟩
      (s := Finset.univ.filter fun w : Σ m : Fin n, (Fin m.1 → Fin n) ↦
        (k :: List.ofFn w.2).Nodup)
      (fun w ↦ scalingWalkWeight A (scalingPerm A) k (List.ofFn w.2)) with ⟨w, hw_mem, hw⟩
    have hkl : (k :: List.ofFn w.2).Nodup := (Finset.mem_filter.mp hw_mem).2
    have hstep : (A i (scalingPerm A i))⁻¹ * A i (scalingPerm A k) * walkPot A k ≤ walkPot A i := by
      rw [walkPot_def, hw, ← scalingWalkWeight_cons]
      by_cases hi : i ∈ k :: List.ofFn w.2
      · rcases List.append_of_mem hi with ⟨as, bs, habs⟩; rw [habs] at hkl ⊢
        rw [List.nodup_append] at hkl; rw [scalingWalkWeight_append_cons]
        have hc := scalingWalkWeight_cycle_le_one hA hper
          (List.nodup_cons.mpr ⟨fun hm ↦ hkl.2.2 i hm i List.mem_cons_self rfl, hkl.1⟩)
        exact (mul_le_of_le_one_left (scalingWalkWeight_nonneg hA (scalingPerm A) bs i) hc).trans
          (le_walkPot_of_nodup A hkl.2.1)
      · exact le_walkPot_of_nodup A (List.nodup_cons.mpr ⟨hi, hkl⟩)
    rw [show (walkPot A i)⁻¹ * (A i (scalingPerm A i))⁻¹ * A i (scalingPerm A k) * walkPot A k =
      (walkPot A i)⁻¹ * ((A i (scalingPerm A i))⁻¹ * A i (scalingPerm A k) * walkPot A k) by ring]
    exact (inv_mul_le_iff₀ (walkPot_pos A i)).mpr (by linarith)
  · have heq : scalingPerm A e.1 = e.2 := by
      simpa using (mem_iff_perfectMatchingEquivPerm_eq _ e.1 e.2).mp he
    rw [← heq]; exact hdiag e.1

theorem permanent_scaledMatrix (A : Matrix (Fin n) (Fin n) ℝ) : (scaledMatrix A).permanent =
    (∏ i : Fin n, rowScale A i) * (∏ j : Fin n, colScale A j) * A.permanent := by
  rw [permanent_eq_sum_perm_row, permanent_eq_sum_perm_row, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [scaledMatrix_apply, Finset.prod_mul_distrib]; rw [Equiv.prod_comp π (colScale A)]; ring

theorem permanent_eq_inv_scale_mul_scaledMatrix {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (hper : 0 < A.permanent) :
    A.permanent = (∏ i : Fin n, rowScale A i)⁻¹ * (∏ j : Fin n, colScale A j)⁻¹ *
      (scaledMatrix A).permanent := by
  have hr := (Finset.prod_pos (s := Finset.univ) fun i _ ↦ rowScale_pos hA hper i).ne'
  have hc := (Finset.prod_pos (s := Finset.univ) fun j _ ↦ colScale_pos A j).ne'
  rw [permanent_scaledMatrix]; field_simp

theorem permanent_eq_mul_scaledMatrix {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j : Fin n, 0 ≤ A i j) (hper : 0 < A.permanent) :
    A.permanent = (∏ i : Fin n, A i (scalingPerm A i)) * (scaledMatrix A).permanent := by
  rw [permanent_eq_inv_scale_mul_scaledMatrix hA hper]; congr 1
  have hcol : (∏ j : Fin n, colScale A j) = ∏ i : Fin n, walkPot A i :=
    Equiv.prod_comp (scalingPerm A).symm (walkPot A)
  have hrow : (∏ i : Fin n, rowScale A i) =
      (∏ i : Fin n, walkPot A i)⁻¹ * (∏ i : Fin n, A i (scalingPerm A i))⁻¹ := by
    simp only [rowScale_def, mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hw := (Finset.prod_pos (s := Finset.univ) fun i _ ↦ walkPot_pos A i).ne'
  have ha := (prod_scalingPerm_pos hper).ne'; rw [hrow, hcol]; field_simp

/-! ### 2. Truncated Target Matrix and Interpolated Cooling Activities -/

/-- Minimum activity floor `1 / (4 n!)` applied to small entries before simulated annealing. -/
noncomputable def coolingFloor (n : ℕ) : ℝ := 1 / (4 * (n.factorial : ℝ))
theorem coolingFloor_def (n : ℕ) : coolingFloor n = 1 / (4 * (n.factorial : ℝ)) := by rfl
theorem coolingFloor_pos (n : ℕ) : 0 < coolingFloor n :=
  div_pos zero_lt_one (by positivity [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)])
theorem coolingFloor_le_quarter (n : ℕ) : coolingFloor n ≤ 1 / 4 :=
  one_div_le_one_div_of_le (by norm_num)
    (by linarith [Nat.one_le_cast (α := ℝ).mpr (Nat.factorial_pos n)])

/-- Entrywise floored matrix `max (B i j) (1 / (4 n!))`. -/
noncomputable def truncMatrix (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ max (B i j) (coolingFloor n)
theorem truncMatrix_def (B : Matrix (Fin n) (Fin n) ℝ) :
    truncMatrix B = Matrix.of fun i j ↦ max (B i j) (coolingFloor n) := by rfl
@[simp] theorem truncMatrix_apply (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    truncMatrix B i j = max (B i j) (coolingFloor n) := by rfl
theorem coolingFloor_le_truncMatrix (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    coolingFloor n ≤ truncMatrix B i j := le_max_right _ _
theorem truncMatrix_pos (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 < truncMatrix B i j := (coolingFloor_pos n).trans_le (coolingFloor_le_truncMatrix B i j)
theorem truncMatrix_le_one {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) (i j : Fin n) : truncMatrix B i j ≤ 1 :=
  max_le (hB.1 i j).2 ((coolingFloor_le_quarter n).trans (by norm_num))

theorem matchingWeight_truncMatrix_sub_mem_Icc {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) (M : PerfectMatching n) :
    matchingWeight (truncMatrix B) M.1 - matchingWeight B M.1 ∈ Set.Icc 0 (coolingFloor n) := by
  refine ⟨sub_nonneg.mpr (by
    rw [matchingWeight_def, matchingWeight_def]
    exact Finset.prod_le_prod₀ (fun e _ ↦ (hB.1 e.1 e.2).1) fun e _ ↦ le_max_left _ _), ?_⟩
  by_cases hall : ∀ e ∈ M.1, coolingFloor n ≤ B e.1 e.2
  · rw [show matchingWeight (truncMatrix B) M.1 = matchingWeight B M.1 by
      rw [matchingWeight_def, matchingWeight_def]
      exact Finset.prod_congr rfl fun e he ↦ max_eq_left (hall e he), sub_self]
    exact (coolingFloor_pos n).le
  · push Not at hall; rcases hall with ⟨e₀, he₀, hlt⟩
    have herase : matchingWeight (truncMatrix B) (M.1.erase e₀) ≤ 1 := by
      rw [matchingWeight_def]; exact Finset.prod_le_one₀
        (fun e _ ↦ (truncMatrix_pos B e.1 e.2).le) fun e _ ↦ truncMatrix_le_one hB e.1 e.2
    rw [← matchingWeight_erase (truncMatrix B) he₀, truncMatrix_apply, max_eq_right hlt.le]
    nlinarith [coolingFloor_pos n, matchingWeight_nonneg (fun i j ↦ (hB.1 i j).1) M.1]

theorem perfectPartFn_le_perfectPartFn_truncMatrix {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) : perfectPartFn B ≤ perfectPartFn (truncMatrix B) := by
  rw [perfectPartFn_def, perfectPartFn_def]
  exact Finset.sum_le_sum fun M _ ↦ sub_nonneg.mp (matchingWeight_truncMatrix_sub_mem_Icc hB M).1

theorem perfectPartFn_truncMatrix_le_add_quarter {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) : perfectPartFn (truncMatrix B) ≤ perfectPartFn B + 1 / 4 := by
  have hsub : perfectPartFn (truncMatrix B) - perfectPartFn B ≤ 1 / 4 := by
    rw [perfectPartFn_def, perfectPartFn_def, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun M _ ↦ (matchingWeight_truncMatrix_sub_mem_Icc hB M).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, card_perfectMatching, nsmul_eq_mul, coolingFloor_def]
    have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n); field_simp
  linarith

theorem perfectPartFn_truncMatrix_le_mul {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) :
    perfectPartFn (truncMatrix B) ≤ (5 / 4 : ℝ) * perfectPartFn B := by
  linarith [one_le_perfectPartFn_of_isUnitScaledMatrix hB,
    perfectPartFn_truncMatrix_le_add_quarter hB]

/-- Continuous-time inverse-temperature horizon $\ln(4 n!)$ at which $e^{-t} = 1 / (4 n!)$. -/
noncomputable def coolingHorizon (n : ℕ) : ℝ := Real.log (4 * (n.factorial : ℝ))
theorem coolingHorizon_def (n : ℕ) : coolingHorizon n = Real.log (4 * (n.factorial : ℝ)) := by rfl
theorem coolingHorizon_pos (n : ℕ) : 0 < coolingHorizon n :=
  Real.log_pos (by linarith [Nat.one_le_cast (α := ℝ).mpr (Nat.factorial_pos n)])
theorem exp_neg_coolingHorizon (n : ℕ) : Real.exp (-coolingHorizon n) = coolingFloor n := by
  rw [coolingHorizon_def, Real.exp_neg, coolingFloor_def, one_div,
    Real.exp_log (by positivity [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)])]

/-- Continuous-time annealed activity matrix `max (truncMatrix B i j) (exp (-t))`. -/
noncomputable def coolingActivity (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ max (truncMatrix B i j) (Real.exp (-t))
theorem coolingActivity_def (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    coolingActivity B t = Matrix.of fun i j ↦ max (truncMatrix B i j) (Real.exp (-t)) := by rfl
@[simp] theorem coolingActivity_apply (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : Fin n) :
    coolingActivity B t i j = max (truncMatrix B i j) (Real.exp (-t)) := by rfl
theorem coolingActivity_pos (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : Fin n) :
    0 < coolingActivity B t i j := (Real.exp_pos (-t)).trans_le (le_max_right _ _)
theorem coolingActivity_le_one {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnitScaledMatrix B)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) : coolingActivity B t i j ≤ 1 :=
  max_le (truncMatrix_le_one hB i j) (Real.exp_le_one_iff.mpr (by linarith))
theorem coolingActivity_anti (B : Matrix (Fin n) (Fin n) ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (i j : Fin n) : coolingActivity B t₂ i j ≤ coolingActivity B t₁ i j :=
  max_le_max_left _ (Real.exp_le_exp.mpr (by linarith))

theorem coolingActivity_zero {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnitScaledMatrix B) :
    coolingActivity B 0 = Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp only [coolingActivity_apply, neg_zero, Real.exp_zero, Matrix.of_apply]
  exact max_eq_right (truncMatrix_le_one hB i j)
theorem perfectPartFn_coolingActivity_zero {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) : perfectPartFn (coolingActivity B 0) = (n.factorial : ℝ) := by
  rw [coolingActivity_zero hB, perfectPartFn_def]; simp [matchingWeight_def]
theorem nearPerfectPartFn_coolingActivity_zero {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) (u z : Fin n) :
    nearPerfectPartFn (coolingActivity B 0) u z = ((n - 1).factorial : ℝ) := by
  rw [coolingActivity_zero hB, nearPerfectPartFn_def]; simp [matchingWeight_def]
theorem idealHoleWeight_coolingActivity_zero {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) (u z : Fin n) : idealHoleWeight (coolingActivity B 0) u z = n := by
  rw [idealHoleWeight_def, perfectPartFn_coolingActivity_zero hB,
    nearPerfectPartFn_coolingActivity_zero hB u z,
    show n.factorial = n * (n - 1).factorial from (Nat.mul_factorial_pred u.pos.ne').symm,
    Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)))]
theorem coolingActivity_at_horizon (B : Matrix (Fin n) (Fin n) ℝ) {t : ℝ}
    (ht : coolingHorizon n ≤ t) : coolingActivity B t = truncMatrix B := by
  ext i j; exact max_eq_left ((Real.exp_le_exp.mpr (neg_le_neg ht)).trans
    ((exp_neg_coolingHorizon n).le.trans (coolingFloor_le_truncMatrix B i j)))

/-! ### 3. Step-Size Stability and Explicit $O(n (\log n)^2)$ Cooling Schedule -/

/-- Effective active-edge cap governing the accelerated cooling step size at time `t`. -/
noncomputable def coolingCap (n : ℕ) (t : ℝ) : ℕ :=
  let := Classical.propDecidable
  if t ≤ 0 then n else min n (2 + ⌊Real.log (8 * (n.factorial : ℝ)) / t⌋₊)
theorem coolingCap_def (n : ℕ) (t : ℝ) : coolingCap n t = (let := Classical.propDecidable;
    if t ≤ 0 then n else min n (2 + ⌊Real.log (8 * (n.factorial : ℝ)) / t⌋₊)) := by rfl

/-- Adaptive inverse-temperature step size `(1 / 8) / coolingCap n t`. -/
noncomputable def coolingDelta (n : ℕ) (t : ℝ) : ℝ := (1 / 8 : ℝ) / (coolingCap n t : ℝ)
theorem coolingDelta_def (n : ℕ) (t : ℝ) :
    coolingDelta n t = (1 / 8 : ℝ) / (coolingCap n t : ℝ) := by rfl
theorem coolingCap_le (n : ℕ) (t : ℝ) : coolingCap n t ≤ n := by
  classical rw [coolingCap_def]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
theorem one_le_coolingCap (hn : 1 ≤ n) (t : ℝ) : 1 ≤ coolingCap n t := by
  classical rw [coolingCap_def]; split_ifs <;> [exact hn; exact le_min hn (by omega)]
theorem coolingDelta_pos (hn : 1 ≤ n) (t : ℝ) : 0 < coolingDelta n t :=
  div_pos (by norm_num) (Nat.cast_pos.mpr (one_le_coolingCap hn t))
theorem coolingDelta_le_eighth (hn : 1 ≤ n) (t : ℝ) : coolingDelta n t ≤ 1 / 8 :=
  div_le_self (by norm_num) (Nat.one_le_cast.mpr (one_le_coolingCap hn t))
theorem inv_eight_mul_le_coolingDelta (hn : 1 ≤ n) (t : ℝ) :
    1 / (8 * (n : ℝ)) ≤ coolingDelta n t := by
  rw [coolingDelta_def, show 1 / (8 * (n : ℝ)) = (1 / 8 : ℝ) / (n : ℝ) by ring]
  exact div_le_div_of_nonneg_left (by norm_num)
    (Nat.cast_pos.mpr (one_le_coolingCap hn t)) (Nat.cast_le.mpr (coolingCap_le n t))

private theorem coolingActivity_eq_one_of_eq_one {B : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (ht : 0 ≤ t) {i j : Fin n} (h : B i j = 1) : coolingActivity B t i j = 1 := by
  rw [coolingActivity_apply, truncMatrix_apply, h,
    max_eq_left ((coolingFloor_le_quarter n).trans (by norm_num)),
    max_eq_left (Real.exp_le_one_iff.mpr (by linarith))]

private theorem exp_neg_le_perfectPartFn_coolingActivity {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ perfectPartFn (coolingActivity B t) := by
  rcases hB.2 with ⟨M, hM⟩; rw [perfectPartFn_def]
  refine ((Real.exp_le_one_iff.mpr (by linarith)).trans_eq ?_).trans (Finset.single_le_sum
    (fun N _ ↦ matchingWeight_nonneg (fun i j ↦ (coolingActivity_pos B t i j).le) N.1) (mem_univ M))
  rw [matchingWeight_def]
  exact (Finset.prod_eq_one fun e he ↦ coolingActivity_eq_one_of_eq_one ht (hM e he)).symm

private theorem exp_neg_le_nearPerfectPartFn_coolingActivity {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) {t : ℝ} (ht : 0 ≤ t) (u z : Fin n) :
    Real.exp (-t) ≤ nearPerfectPartFn (coolingActivity B t) u z := by
  rcases hB.2 with ⟨M, hM⟩; rw [nearPerfectPartFn_def]
  have hnn := fun K : NearPerfectMatching n u z ↦
    matchingWeight_nonneg (fun i j ↦ (coolingActivity_pos B t i j).le) K.1
  by_cases huz : (u, z) ∈ M.1
  · refine ((Real.exp_le_one_iff.mpr (by linarith)).trans_eq ?_).trans
      (Finset.single_le_sum (fun K _ ↦ hnn K) (mem_univ (M.eraseEdge huz)))
    rw [matchingWeight_def, M.eraseEdge_edges]
    exact (Finset.prod_eq_one fun e he ↦
      coolingActivity_eq_one_of_eq_one ht (hM e (Finset.mem_of_mem_erase he))).symm
  · set σ := perfectMatchingEquivPerm n M; set u₁ := σ.symm z
    have hu₁_ne : u₁ ≠ u := fun heq ↦ huz (heq ▸ perfectMatchingEquivPerm_symm_apply_mem M z)
    set τ : Equiv.Perm (Fin n) := (Equiv.swap u u₁).trans σ
    let Mτ : PerfectMatching n := (perfectMatchingEquivPerm n).symm τ
    have huz_τ : (u, z) ∈ Mτ.1 := by
      simp [Mτ, τ, u₁, Equiv.swap_apply_left]
    let N : NearPerfectMatching n u z := Mτ.eraseEdge huz_τ
    have hu₁z₁_N : (u₁, σ u) ∈ N.1 := by
      simp [N, Mτ, τ, Equiv.swap_apply_right, hu₁_ne]
    refine (?_ : Real.exp (-t) ≤ matchingWeight (coolingActivity B t) N.1).trans
      (Finset.single_le_sum (fun K _ ↦ hnn K) (mem_univ N))
    rw [← matchingWeight_erase (coolingActivity B t) hu₁z₁_N, show
      matchingWeight (coolingActivity B t) (N.1.erase (u₁, σ u)) = 1 by
        rw [matchingWeight_def, Mτ.eraseEdge_edges]
        refine Finset.prod_eq_one fun e he ↦ coolingActivity_eq_one_of_eq_one ht (hM e ?_)
        rcases Finset.mem_erase.mp he with ⟨hne₁, heN⟩
        rcases Finset.mem_erase.mp heN with ⟨hne_uz, heMτ⟩
        have hτe : τ e.1 = e.2 := by
          simpa [Mτ] using (mem_iff_perfectMatchingEquivPerm_eq Mτ e.1 e.2).mp heMτ
        have he_u : e.1 ≠ u := fun h ↦ hne_uz (Prod.ext h (by simp [← hτe, h, τ, u₁]))
        have he_u₁ : e.1 ≠ u₁ := fun h ↦ hne₁ (Prod.ext h (by simp [← hτe, h, τ]))
        exact (mem_iff_perfectMatchingEquivPerm_eq M e.1 e.2).mpr
          (by simpa [τ, Equiv.swap_apply_of_ne_of_ne he_u he_u₁] using hτe),
      mul_one, coolingActivity_apply]
    exact le_max_right _ _

private theorem matching_sum_cooling_step_stability {ι : Type*} [Fintype ι]
    {B : Matrix (Fin n) (Fin n) ℝ} (hn : 1 ≤ n) (hB : IsUnitScaledMatrix B)
    (E : ι → Finset (Fin n × Fin n)) (hcard_ι : Fintype.card ι ≤ n.factorial)
    (hcard_E : ∀ s : ι, (E s).card ≤ n) {t δ : ℝ} (ht : 0 ≤ t) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ coolingDelta n t)
    (hexp : Real.exp (-t) ≤ ∑ s : ι, matchingWeight (coolingActivity B t) (E s)) :
    (∑ s : ι, matchingWeight (coolingActivity B (t + δ)) (E s)) ∈
      Set.Icc ((49 / 64 : ℝ) * ∑ s : ι, matchingWeight (coolingActivity B t) (E s))
        (∑ s : ι, matchingWeight (coolingActivity B t) (E s)) := by
  classical
  refine ⟨?_, Finset.sum_le_sum fun s _ ↦ by
    rw [matchingWeight_def, matchingWeight_def]
    exact Finset.prod_le_prod₀ (fun e _ ↦ (coolingActivity_pos B (t + δ) e.1 e.2).le)
      fun e _ ↦ coolingActivity_anti B (by linarith) e.1 e.2⟩
  let k : ι → ℕ := fun s ↦ ((E s).filter fun e ↦ truncMatrix B e.1 e.2 < Real.exp (-t)).card
  have hexp_prod : ∀ (s : ι) (a : ℝ), Real.exp (-a * (k s : ℝ)) =
      ∏ e ∈ E s, if truncMatrix B e.1 e.2 < Real.exp (-t) then Real.exp (-a) else 1 := fun s a ↦ by
    rw [← Finset.prod_filter, Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
  have hstep_lb : ∀ s : ι, Real.exp (-δ * (k s : ℝ)) * matchingWeight (coolingActivity B t) (E s) ≤
      matchingWeight (coolingActivity B (t + δ)) (E s) := fun s ↦ by
    rw [hexp_prod s δ, matchingWeight_def, matchingWeight_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀
      (fun e _ ↦ mul_nonneg (by split_ifs <;> positivity) (coolingActivity_pos B t e.1 e.2).le)
      fun e _ ↦ ?_
    split_ifs with hlt
    · rw [coolingActivity_apply, max_eq_right hlt.le, ← Real.exp_add, coolingActivity_apply,
        show -δ + -t = -(t + δ) by ring]; exact le_max_right _ _
    · push Not at hlt; rw [one_mul, coolingActivity_apply, coolingActivity_apply, max_eq_left hlt,
        max_eq_left ((Real.exp_le_exp.mpr (by linarith)).trans hlt)]
  have hwt_ub : ∀ s : ι,
      matchingWeight (coolingActivity B t) (E s) ≤ Real.exp (-t * (k s : ℝ)) := fun s ↦ by
    rw [hexp_prod s t, matchingWeight_def]
    refine Finset.prod_le_prod₀ (fun e _ ↦ (coolingActivity_pos B t e.1 e.2).le) fun e _ ↦ ?_
    split_ifs with hlt <;> [rw [coolingActivity_apply, max_eq_right hlt.le];
      exact coolingActivity_le_one hB ht e.1 e.2]
  set Zt := ∑ s : ι, matchingWeight (coolingActivity B t) (E s)
  let light := Finset.univ.filter fun s : ι ↦ k s ≤ coolingCap n t
  let heavy := Finset.univ.filter fun s : ι ↦ ¬ k s ≤ coolingCap n t
  have hterm : ∀ s ∈ heavy, matchingWeight (coolingActivity B t) (E s) ≤
      Real.exp (-t) / (8 * (n.factorial : ℝ)) := fun s hs ↦ by
    have hk_le_n : k s ≤ n := (Finset.card_filter_le _ _).trans (hcard_E s)
    have hcap_lt : coolingCap n t < k s := not_le.mp (Finset.mem_filter.mp hs).2
    have ht_pos : 0 < t := by
      by_contra hle; push Not at hle; simp [coolingCap_def, hle] at hcap_lt; omega
    set L := Real.log (8 * (n.factorial : ℝ))
    have h8f_pos : 0 < 8 * (n.factorial : ℝ) := by
      positivity [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)]
    have hmin_lt : min n (2 + ⌊L / t⌋₊) < k s := by
      simpa [coolingCap_def, ht_pos.not_ge] using hcap_lt
    have hks : (3 : ℝ) + (⌊L / t⌋₊ : ℝ) ≤ (k s : ℝ) := by
      exact_mod_cast (by have := (min_lt_iff.mp hmin_lt).resolve_left (by omega); omega :
        3 + ⌊L / t⌋₊ ≤ k s)
    have hmul_t : L ≤ t * ((k s : ℝ) - 1) := by
      have := mul_le_mul_of_nonneg_left
        (by linarith [Nat.lt_floor_add_one (L / t)] : L / t + 1 ≤ (k s : ℝ) - 1) ht_pos.le
      linarith [show t * (L / t + 1) = L + t by field_simp]
    refine (hwt_ub s).trans ?_
    rw [show -t * (k s : ℝ) = -t + -(t * ((k s : ℝ) - 1)) by ring, Real.exp_add]
    have hexp_L : Real.exp (-(t * ((k s : ℝ) - 1))) ≤ Real.exp (-L) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hexp_L (Real.exp_pos (-t)).le).trans_eq
      (by rw [Real.exp_neg L, Real.exp_log h8f_pos, div_eq_mul_inv])
  have hf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hheavy : ∑ s ∈ heavy, matchingWeight (coolingActivity B t) (E s) ≤ (1 / 8 : ℝ) * Zt :=
    ((Finset.sum_le_sum hterm).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast heavy.card_le_univ.trans hcard_ι)
        (by positivity))).trans ((by have := hf_pos.ne'; field_simp :
          (n.factorial : ℝ) * (Real.exp (-t) / (8 * (n.factorial : ℝ))) =
            (1 / 8 : ℝ) * Real.exp (-t)).le.trans (mul_le_mul_of_nonneg_left hexp (by norm_num)))
  have hsplit : (∑ s ∈ light, matchingWeight (coolingActivity B t) (E s)) +
      (∑ s ∈ heavy, matchingWeight (coolingActivity B t) (E s)) = Zt :=
    Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : ι ↦ k s ≤ coolingCap n t) (fun s ↦ matchingWeight (coolingActivity B t) (E s))
  have hcap_ne : (coolingCap n t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (one_le_coolingCap hn t))
  have hlight : ∀ s ∈ light, (7 / 8 : ℝ) * matchingWeight (coolingActivity B t) (E s) ≤
      matchingWeight (coolingActivity B (t + δ)) (E s) := fun s hs ↦ by
    have hδk : δ * (k s : ℝ) ≤ 1 / 8 :=
      (mul_le_mul hδ (Nat.cast_le.mpr (Finset.mem_filter.mp hs).2) (Nat.cast_nonneg _)
        (coolingDelta_pos hn t).le).trans_eq (div_mul_cancel₀ _ hcap_ne)
    have hexp_lb : (7 / 8 : ℝ) ≤ Real.exp (-δ * (k s : ℝ)) := by
      have h1 := Real.add_one_le_exp (-(1 / 8 : ℝ))
      have h2 : Real.exp (-(1 / 8 : ℝ)) ≤ Real.exp (-δ * (k s : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    exact (mul_le_mul_of_nonneg_right hexp_lb
      (matchingWeight_nonneg (fun i j ↦ (coolingActivity_pos B t i j).le) (E s))).trans (hstep_lb s)
  exact ((by linarith : (49 / 64 : ℝ) * Zt ≤
      (7 / 8 : ℝ) * ∑ s ∈ light, matchingWeight (coolingActivity B t) (E s)).trans_eq
    (Finset.mul_sum _ _ _)).trans ((Finset.sum_le_sum hlight).trans
      (Finset.sum_le_univ_sum_of_nonneg fun s ↦
        matchingWeight_nonneg (fun i j ↦ (coolingActivity_pos B (t + δ) i j).le) (E s)))

/-- Stability of `perfectPartFn` across any step `0 ≤ δ ≤ coolingDelta n t`. -/
theorem perfectPartFn_coolingActivity_add_mem_Icc {B : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hB : IsUnitScaledMatrix B) {t δ : ℝ}
    (ht : 0 ≤ t) (hδ0 : 0 ≤ δ) (hδ : δ ≤ coolingDelta n t) :
    perfectPartFn (coolingActivity B (t + δ)) ∈
      Set.Icc ((49 / 64 : ℝ) * perfectPartFn (coolingActivity B t))
        (perfectPartFn (coolingActivity B t)) := by
  have hexp := exp_neg_le_perfectPartFn_coolingActivity hB ht
  rw [perfectPartFn_def] at hexp ⊢; rw [perfectPartFn_def]
  exact matching_sum_cooling_step_stability hn hB (fun M : PerfectMatching n ↦ M.1)
    (by simp) (fun M ↦ M.card_eq.le) ht hδ0 hδ hexp

/-- Stability of `nearPerfectPartFn` across any step `0 ≤ δ ≤ coolingDelta n t`. -/
theorem nearPerfectPartFn_coolingActivity_add_mem_Icc {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) {t δ : ℝ}
    (ht : 0 ≤ t) (hδ0 : 0 ≤ δ) (hδ : δ ≤ coolingDelta n t) (u z : Fin n) :
    nearPerfectPartFn (coolingActivity B (t + δ)) u z ∈
      Set.Icc ((49 / 64 : ℝ) * nearPerfectPartFn (coolingActivity B t) u z)
        (nearPerfectPartFn (coolingActivity B t) u z) := by
  have hc : Fintype.card (NearPerfectMatching n u z) ≤ n.factorial := by
    rw [card_nearPerfectMatching]; exact Nat.factorial_le (Nat.sub_le n 1)
  have hexp := exp_neg_le_nearPerfectPartFn_coolingActivity hB ht u z
  rw [nearPerfectPartFn_def] at hexp ⊢; rw [nearPerfectPartFn_def]
  exact matching_sum_cooling_step_stability u.pos hB (fun M : NearPerfectMatching n u z ↦ M.1)
    hc (fun M ↦ M.card_eq.le.trans (Nat.sub_le n 1)) ht hδ0 hδ hexp

theorem idealHoleWeight_coolingActivity_ratio_mem_Icc {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) {t δ : ℝ}
    (ht : 0 ≤ t) (hδ0 : 0 ≤ δ) (hδ : δ ≤ coolingDelta n t) (u z : Fin n) :
    idealHoleWeight (coolingActivity B (t + δ)) u z /
      idealHoleWeight (coolingActivity B t) u z ∈ Set.Icc (49 / 64 : ℝ) (64 / 49) := by
  have hp := perfectPartFn_coolingActivity_add_mem_Icc u.pos hB ht hδ0 hδ
  have hn := nearPerfectPartFn_coolingActivity_add_mem_Icc hB ht hδ0 hδ u z
  have hp1 := perfectPartFn_pos (coolingActivity_pos B t)
  have hn2 := nearPerfectPartFn_pos (coolingActivity_pos B (t + δ)) u z
  have hr1_lb := (le_div_iff₀ hp1).mpr hp.1; have hr1_ub := (div_le_one hp1).mpr hp.2
  have hr2_lb := (one_le_div hn2).mpr hn.2
  have hr2_ub : nearPerfectPartFn (coolingActivity B t) u z /
      nearPerfectPartFn (coolingActivity B (t + δ)) u z ≤ 64 / 49 :=
    (div_le_iff₀ hn2).mpr (by linarith [hn.1])
  rw [show idealHoleWeight (coolingActivity B (t + δ)) u z /
      idealHoleWeight (coolingActivity B t) u z =
      (perfectPartFn (coolingActivity B (t + δ)) / perfectPartFn (coolingActivity B t)) *
        (nearPerfectPartFn (coolingActivity B t) u z /
          nearPerfectPartFn (coolingActivity B (t + δ)) u z) by
    rw [idealHoleWeight_def, idealHoleWeight_def]; field_simp]
  exact ⟨by nlinarith [mul_le_mul hr1_lb hr2_lb zero_le_one (by linarith)],
    by nlinarith [mul_le_mul hr1_ub hr2_ub (by linarith) zero_le_one]⟩

theorem idealHoleWeight_coolingActivity_ratio_sqrt_two {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) {t δ : ℝ}
    (ht : 0 ≤ t) (hδ0 : 0 ≤ δ) (hδ : δ ≤ coolingDelta n t) (u z : Fin n) :
    idealHoleWeight (coolingActivity B (t + δ)) u z /
      idealHoleWeight (coolingActivity B t) u z ∈ Set.Icc (1 / Real.sqrt 2) (Real.sqrt 2) := by
  have h := idealHoleWeight_coolingActivity_ratio_mem_Icc hB ht hδ0 hδ u z
  have hlb : 1 / Real.sqrt 2 ≤ (49 / 64 : ℝ) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (1 : ℝ) ^ 2 ≤ ((49 / 64 : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨hlb.trans h.1, h.2.trans ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))⟩

/-- Unclamped greedy inverse-temperature sequence advancing by `coolingDelta n` at each step. -/
noncomputable def coolingRawTime (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => coolingRawTime n k + coolingDelta n (coolingRawTime n k)
theorem coolingRawTime_def (n k : ℕ) : coolingRawTime n k = match k with
    | 0 => 0
    | m + 1 => coolingRawTime n m + coolingDelta n (coolingRawTime n m) := by cases k <;> rfl
@[simp] theorem coolingRawTime_zero (n : ℕ) : coolingRawTime n 0 = 0 := by rfl
@[simp] theorem coolingRawTime_succ (n k : ℕ) :
    coolingRawTime n (k + 1) = coolingRawTime n k + coolingDelta n (coolingRawTime n k) := by rfl
theorem coolingRawTime_strictMono (hn : 1 ≤ n) : StrictMono (coolingRawTime n) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    linarith [coolingRawTime_succ n k, coolingDelta_pos hn (coolingRawTime n k)]
theorem coolingRawTime_nonneg (hn : 1 ≤ n) (k : ℕ) : 0 ≤ coolingRawTime n k := by
  rcases k.eq_zero_or_pos with rfl | hk <;> [simp; exact (coolingRawTime_strictMono hn hk).le]
theorem div_eight_mul_le_coolingRawTime (hn : 1 ≤ n) :
    ∀ k : ℕ, (k : ℝ) / (8 * (n : ℝ)) ≤ coolingRawTime n k
  | 0 => by simp
  | k + 1 => by
      rw [coolingRawTime_succ, Nat.cast_add, Nat.cast_one, add_div]
      exact add_le_add (div_eight_mul_le_coolingRawTime hn k)
        (inv_eight_mul_le_coolingDelta hn (coolingRawTime n k))

theorem exists_coolingHorizon_le_coolingRawTime (hn : 1 ≤ n) :
    ∃ k : ℕ, coolingHorizon n ≤ coolingRawTime n k := by
  let k := ⌈8 * (n : ℝ) * coolingHorizon n⌉₊
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact ⟨k, ((le_div_iff₀ (by positivity)).mpr
    (by linarith [Nat.le_ceil (8 * (n : ℝ) * coolingHorizon n)])).trans
      (div_eight_mul_le_coolingRawTime hn k)⟩

/-- Number of cooling steps required for `coolingRawTime n` to reach `coolingHorizon n`. -/
noncomputable def coolingLen (n : ℕ) : ℕ :=
  let := Classical.decPred (fun k ↦ coolingHorizon n ≤ coolingRawTime n k)
  if hn : 1 ≤ n then Nat.find (exists_coolingHorizon_le_coolingRawTime hn) else 0
theorem coolingLen_def (n : ℕ) : coolingLen n =
    (let := Classical.decPred (fun k ↦ coolingHorizon n ≤ coolingRawTime n k)
     if hn : 1 ≤ n then Nat.find (exists_coolingHorizon_le_coolingRawTime hn) else 0) := by rfl
theorem coolingHorizon_le_coolingRawTime_coolingLen (hn : 1 ≤ n) :
    coolingHorizon n ≤ coolingRawTime n (coolingLen n) := by
  classical rw [coolingLen_def]; split_ifs
  exact Nat.find_spec (exists_coolingHorizon_le_coolingRawTime hn)
theorem coolingLen_le_of_coolingHorizon_le (hn : 1 ≤ n) {k : ℕ}
    (hk : coolingHorizon n ≤ coolingRawTime n k) : coolingLen n ≤ k := by
  classical rw [coolingLen_def]; split_ifs; exact Nat.find_le hk

/-- The accelerated cooling schedule reaches `coolingHorizon n` in $O(n (\log n)^2)$ steps:
for all `2 ≤ n`, `(coolingLen n : ℝ) ≤ 350 * n * (Real.log n) ^ 2`. -/
theorem coolingLen_le_mul_log_sq (hn : 2 ≤ n) :
    (coolingLen n : ℝ) ≤ 350 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  classical
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h1
    have h2 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by linarith
    simpa using Real.log_le_log (Real.exp_pos (1 / 2))
      (((le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h2).trans_eq (by norm_num))
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  set L := Real.log (8 * (n.factorial : ℝ))
  have h8f_pos : 0 < 8 * (n.factorial : ℝ) := by
    positivity [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)]
  have hL_pos : 1 / 2 ≤ L := hlog2.trans (Real.log_le_log (by norm_num)
    (by linarith [Nat.one_le_cast (α := ℝ).mpr (Nat.factorial_pos n)]))
  have hL_ub : L ≤ 3 * (n : ℝ) * Real.log (n : ℝ) := by
    have hnat : 8 * n.factorial ≤ n ^ (3 * n) :=
      (Nat.mul_le_mul (by have := Nat.pow_le_pow_left hn 3; omega) (Nat.factorial_le_pow n)).trans
        ((Nat.pow_add n 3 n).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    calc L ≤ Real.log ((n : ℝ) ^ (3 * n)) := Real.log_le_log h8f_pos (by exact_mod_cast hnat)
      _ = 3 * (n : ℝ) * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; ring
  let k₁ : ℕ := ⌈8 * L⌉₊; let m : ℕ := ⌈24 * L⌉₊; let d : ℕ := Nat.log 2 n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (show (0 : ℝ) < 24 * L by linarith))
  have hk₁_lb : L / (n : ℝ) ≤ coolingRawTime n k₁ :=
    ((by field_simp : L / (n : ℝ) = (8 * L) / (8 * (n : ℝ))).le.trans
      (div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity))).trans
      (div_eight_mul_le_coolingRawTime hn1 k₁)
  have hL_reach : L ≤ coolingRawTime n (k₁ + m * d) := by
    by_contra hlt; rw [not_le] at hlt
    have hiter : ∀ s ≤ m * d,
        (L / (n : ℝ)) * (1 + 1 / (m : ℝ)) ^ s ≤ coolingRawTime n (k₁ + s) := by
      intro s hs; induction s with
      | zero => simpa using hk₁_lb
      | succ s ih =>
          set t := coolingRawTime n (k₁ + s)
          have htp : 0 < t := (div_pos (by linarith) hn_pos).trans_le (hk₁_lb.trans
            ((coolingRawTime_strictMono hn1).monotone (Nat.le_add_right k₁ s)))
          have ht_lt : t < L :=
            (coolingRawTime_strictMono hn1 (show k₁ + s < k₁ + m * d by omega)).trans hlt
          have hc_r : (coolingCap n t : ℝ) ≤ 2 + (⌊L / t⌋₊ : ℝ) := by
            exact_mod_cast (by rw [coolingCap_def]; split_ifs <;> [linarith; exact min_le_right _ _]
              : coolingCap n t ≤ 2 + ⌊L / t⌋₊)
          have hcap_le : (coolingCap n t : ℝ) ≤ 3 * (L / t) := by
            have hfl : (⌊L / t⌋₊ : ℝ) ≤ L / t := Nat.floor_le (div_nonneg (by linarith) htp.le)
            linarith [(one_lt_div htp).mpr ht_lt]
          have hdel : t / (m : ℝ) ≤ coolingDelta n t := by
            rw [coolingDelta_def]
            exact ((div_le_div_of_nonneg_left htp.le (by linarith) (Nat.le_ceil _)).trans_eq
              (by field_simp; ring)).trans (div_le_div_of_nonneg_left (by norm_num)
              (Nat.cast_pos.mpr (one_le_coolingCap hn1 t)) hcap_le)
          refine ((by ring : (L / (n : ℝ)) * (1 + 1 / (m : ℝ)) ^ (s + 1) =
              ((L / (n : ℝ)) * (1 + 1 / (m : ℝ)) ^ s) * (1 + 1 / (m : ℝ))).le.trans
            (mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hs)) (by positivity))).trans ?_
          rw [← Nat.add_assoc, coolingRawTime_succ]
          linarith [show t * (1 + 1 / (m : ℝ)) = t + t / (m : ℝ) by ring]
    have hm_nn : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    have hbern : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m := by
      have := hm_pos.ne'; linarith [one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (m : ℝ) by linarith) m,
        show 1 + (m : ℝ) * (1 / (m : ℝ)) = 2 by field_simp; norm_num]
    have h2d : (n : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ (m * d) := by
      rw [pow_mul]; exact ((by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le :
        (n : ℝ) ≤ (2 : ℝ) ^ d)).trans (pow_le_pow_left₀ (by norm_num) hbern d)
    have hL_le : L ≤ (L / (n : ℝ)) * (1 + 1 / (m : ℝ)) ^ (m * d) :=
      (div_mul_cancel₀ L hn_pos.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left h2d (div_nonneg (by linarith) hn_pos.le))
    exact not_le_of_gt hlt (hL_le.trans (hiter (m * d) le_rfl))
  have hhor_le_K : coolingHorizon n ≤ coolingRawTime n (k₁ + m * d) :=
    (Real.log_le_log (by positivity [Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos n)])
      (by linarith)).trans hL_reach
  have hlogn_lb : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk₁_ub : (k₁ : ℝ) ≤ 52 * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    have hc : (k₁ : ℝ) ≤ 8 * L + 1 := (Nat.ceil_lt_add_one (by linarith)).le; nlinarith
  have hm_ub : (m : ℝ) ≤ 74 * (n : ℝ) * Real.log (n : ℝ) := by
    have hc : (m : ℝ) ≤ 24 * L + 1 := (Nat.ceil_lt_add_one (by linarith)).le; nlinarith
  have hd_ub : (d : ℝ) ≤ 4 * Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlogp : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
    have : (d : ℝ) = (Nat.log 2 n : ℝ) + 1 := by simp [d]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  refine (Nat.cast_le.mpr (coolingLen_le_of_coolingHorizon_le hn1 hhor_le_K)).trans ?_
  push_cast; nlinarith [mul_le_mul hm_ub hd_ub (Nat.cast_nonneg _) (by linarith)]

/-- Clamped discrete inverse-temperature schedule `min (coolingRawTime n k) (coolingHorizon n)`. -/
noncomputable def coolingTime (n k : ℕ) : ℝ := min (coolingRawTime n k) (coolingHorizon n)
theorem coolingTime_def (n k : ℕ) :
    coolingTime n k = min (coolingRawTime n k) (coolingHorizon n) := by rfl
@[simp] theorem coolingTime_zero (n : ℕ) : coolingTime n 0 = 0 := by
  rw [coolingTime_def, coolingRawTime_zero, min_eq_left (coolingHorizon_pos n).le]
theorem coolingTime_at_coolingLen (hn : 1 ≤ n) : coolingTime n (coolingLen n) = coolingHorizon n :=
  min_eq_right (coolingHorizon_le_coolingRawTime_coolingLen hn)
theorem coolingTime_nonneg (hn : 1 ≤ n) (k : ℕ) : 0 ≤ coolingTime n k :=
  le_min (coolingRawTime_nonneg hn k) (coolingHorizon_pos n).le

theorem coolingTime_step_mem_Icc (hn : 1 ≤ n) (k : ℕ) :
    coolingTime n (k + 1) - coolingTime n k ∈ Set.Icc 0 (coolingDelta n (coolingTime n k)) := by
  refine ⟨sub_nonneg.mpr (min_le_min_right _
    ((coolingRawTime_strictMono hn).monotone (Nat.le_succ k))), ?_⟩
  by_cases hlt : coolingRawTime n k < coolingHorizon n
  · rw [show coolingTime n k = coolingRawTime n k from min_eq_left hlt.le, coolingTime_def]
    linarith [min_le_left (coolingRawTime n (k + 1)) (coolingHorizon n), coolingRawTime_succ n k]
  · push Not at hlt
    rw [show coolingTime n k = coolingHorizon n from min_eq_right hlt, show coolingTime n (k + 1) =
      coolingHorizon n from min_eq_right (hlt.trans ((coolingRawTime_strictMono hn).monotone
        (Nat.le_succ k))), sub_self]
    exact (coolingDelta_pos hn _).le

/-- Discrete cooling activity matrix sequence from the all-ones matrix at `k = 0` to
`truncMatrix B` at `k = coolingLen n`. -/
noncomputable def coolingMatrix (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  coolingActivity B (coolingTime n k)
theorem coolingMatrix_def (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    coolingMatrix B k = coolingActivity B (coolingTime n k) := by rfl
@[simp] theorem coolingMatrix_apply (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i j : Fin n) :
    coolingMatrix B k i j = max (truncMatrix B i j) (Real.exp (-coolingTime n k)) := by rfl
theorem coolingMatrix_pos (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i j : Fin n) :
    0 < coolingMatrix B k i j := coolingActivity_pos B (coolingTime n k) i j
theorem coolingMatrix_le_one {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) (k : ℕ) (i j : Fin n) : coolingMatrix B k i j ≤ 1 :=
  coolingActivity_le_one hB (coolingTime_nonneg i.pos k) i j
theorem coolingMatrix_zero {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnitScaledMatrix B) :
    coolingMatrix B 0 = Matrix.of fun _ _ ↦ 1 := by
  rw [coolingMatrix_def, coolingTime_zero, coolingActivity_zero hB]
theorem coolingMatrix_coolingLen (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) :
    coolingMatrix B (coolingLen n) = truncMatrix B := by
  rw [coolingMatrix_def, coolingTime_at_coolingLen hn, coolingActivity_at_horizon B le_rfl]

private theorem coolingTime_succ_eq_add_sub (n k : ℕ) :
    coolingTime n (k + 1) = coolingTime n k + (coolingTime n (k + 1) - coolingTime n k) := by ring

theorem perfectPartFn_coolingMatrix_succ_mem_Icc {B : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hB : IsUnitScaledMatrix B) (k : ℕ) :
    perfectPartFn (coolingMatrix B (k + 1)) ∈
      Set.Icc ((49 / 64 : ℝ) * perfectPartFn (coolingMatrix B k))
        (perfectPartFn (coolingMatrix B k)) := by
  have hstep := coolingTime_step_mem_Icc hn k
  rw [coolingMatrix_def, coolingMatrix_def, coolingTime_succ_eq_add_sub]
  exact perfectPartFn_coolingActivity_add_mem_Icc hn hB (coolingTime_nonneg hn k) hstep.1 hstep.2

theorem nearPerfectPartFn_coolingMatrix_succ_mem_Icc {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) (k : ℕ) (u z : Fin n) :
    nearPerfectPartFn (coolingMatrix B (k + 1)) u z ∈
      Set.Icc ((49 / 64 : ℝ) * nearPerfectPartFn (coolingMatrix B k) u z)
        (nearPerfectPartFn (coolingMatrix B k) u z) := by
  have hstep := coolingTime_step_mem_Icc u.pos k
  rw [coolingMatrix_def, coolingMatrix_def, coolingTime_succ_eq_add_sub]
  exact nearPerfectPartFn_coolingActivity_add_mem_Icc hB (coolingTime_nonneg u.pos k)
    hstep.1 hstep.2 u z

theorem idealHoleWeight_coolingMatrix_ratio_sqrt_two {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) (k : ℕ) (u z : Fin n) :
    idealHoleWeight (coolingMatrix B (k + 1)) u z /
      idealHoleWeight (coolingMatrix B k) u z ∈ Set.Icc (1 / Real.sqrt 2) (Real.sqrt 2) := by
  have hstep := coolingTime_step_mem_Icc u.pos k
  rw [coolingMatrix_def, coolingMatrix_def, coolingTime_succ_eq_add_sub]
  exact idealHoleWeight_coolingActivity_ratio_sqrt_two hB (coolingTime_nonneg u.pos k)
    hstep.1 hstep.2 u z

theorem idealHoleWeight_coolingMatrix_inv_ratio_sqrt_two {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : IsUnitScaledMatrix B) (k : ℕ) (u z : Fin n) :
    idealHoleWeight (coolingMatrix B k) u z /
      idealHoleWeight (coolingMatrix B (k + 1)) u z ∈ Set.Icc (1 / Real.sqrt 2) (Real.sqrt 2) := by
  have h := idealHoleWeight_coolingMatrix_ratio_sqrt_two hB k u z
  have hr_pos := div_pos (idealHoleWeight_pos (coolingMatrix_pos B (k + 1)) u z)
    (idealHoleWeight_pos (coolingMatrix_pos B k) u z)
  have hs_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  rw [show idealHoleWeight (coolingMatrix B k) u z / idealHoleWeight (coolingMatrix B (k + 1)) u z =
    1 / (idealHoleWeight (coolingMatrix B (k + 1)) u z / idealHoleWeight (coolingMatrix B k) u z)
      by rw [one_div_div]]
  exact ⟨one_div_le_one_div_of_le hr_pos h.2, by simpa using one_div_le_one_div_of_le hs_pos h.1⟩

/-- Annealing telescoping identity: `perfectPartFn (truncMatrix B)` equals `n!` times the
product of consecutive perfect-matching partition-function ratios along `coolingMatrix B`. -/
theorem perfectPartFn_truncMatrix_eq_prod_coolingMatrix_ratios {B : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hB : IsUnitScaledMatrix B) :
    perfectPartFn (truncMatrix B) = (n.factorial : ℝ) *
      ∏ k ∈ Finset.range (coolingLen n),
        (perfectPartFn (coolingMatrix B (k + 1)) / perfectPartFn (coolingMatrix B k)) := by
  have htel : ∀ m : ℕ, perfectPartFn (coolingMatrix B m) = perfectPartFn (coolingMatrix B 0) *
      ∏ k ∈ Finset.range m,
        (perfectPartFn (coolingMatrix B (k + 1)) / perfectPartFn (coolingMatrix B k)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
        exact (mul_div_cancel₀ _ (perfectPartFn_pos (coolingMatrix_pos B m)).ne').symm
  rw [← coolingMatrix_coolingLen hn B, htel (coolingLen n), coolingMatrix_zero hB,
    ← coolingActivity_zero hB, perfectPartFn_coolingActivity_zero hB]

end Papers.arxiv_2608_26599
