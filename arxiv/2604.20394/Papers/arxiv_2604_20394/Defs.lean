module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Ta, Hoa T. Vu, "Nearly Optimal Bounds
   for Computing Decision Tree Splits in Data Streams", arXiv:2604.20394,
   https://arxiv.org/abs/2604.20394. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decision Tree Split Objectives and Core Algebraic Lemmas

Core definitions and algebraic identities for decision tree split selection in data streams
from Hoang Ta and Hoa T. Vu, *Nearly Optimal Bounds for Computing Decision Tree Splits in Data
Streams* (`arXiv:2604.20394`, Sections 1, 2.1, 2.2, 3.1, and Appendix A).

Feature values in `[N] = {1, ..., N}` are indexed canonically by `Fin N` (via `x ↦ x.val + 1`),
and split thresholds in `{0, 1, ..., N}` are indexed by `Fin (N + 1)`:
- left side `L_j = [1, j]` corresponds to `x.val < j.val`,
- right side `R_j = [j + 1, N]` corresponds to `j.val ≤ x.val`,
- half-open intervals `(a, b] ⊆ [N]` correspond to `a ≤ x.val ∧ x.val < b`.
Binary classification labels `{-1, +1}` are represented by `ℤˣ`.

## Main definitions

* `rangeCount`, `rangeFirstMoment`, `rangeSecondMoment`, `rangeMean`, `rangeSSE`:
  range statistics and sum of squared errors `SSE(R)`.
* `regressionLoss`, `regressionOpt`: mean squared error split objective `L(j)` and `OPT`.
* `posCount`, `negCount`, `misclassLoss`, `misclassOpt`: binary misclassification split loss.
* `giniImpurity`, `giniLoss`, `giniOpt`: Gini impurity and weighted Gini split loss.
* `reencodeLabel`, `reencodeStream`: binary label re-encoding `y ↦ (y + 1) / 2`.

## Main results

* `rangeSSE_eq_secondMoment_sub_sq_div`: `SSE(R) = q_R - s_R² / n_R` (Section 2.1).
* `mul_regressionLoss_eq_sse_add_sse`: `m * L(j) = SSE(L_j) + SSE(R_j)` (`eq:sse-identity`).
* `sum_sq_sub_eq_add_mul_sq`, `sum_sq_sub_mean_le`: mean minimizes squared error (`lem:mean-min`).
* `sse_add_uniform_block`: SSE change upon appending a uniform block (`lem:add-block`).
* `abs_regressionLoss_sub_le`: Lipschitz bound for regression loss (`lem:split-shift`).
* `giniLoss_eq_two_mul_regressionLoss`: `L_Gini(j) = 2 * L_MSE(j)` (Section 2.2).
* `abs_giniLoss_sub_le`: Lipschitz bound for Gini loss (`lem:gini-shift`).
-/

public section

namespace Papers.arxiv_2604_20394

open Finset

/-! ### List-level SSE and Lemma `lem:mean-min` / `lem:add-block` -/

/-- Sum of elements of a list of real labels. -/
def listSum (ys : List ℝ) : ℝ := ys.sum

/-- Arithmetic mean of a list of real labels, returning `0` on the empty list. -/
noncomputable def listMean (ys : List ℝ) : ℝ := ys.sum / (ys.length : ℝ)

/-- Sum of squared deviations of a list of real labels from its arithmetic mean (`SSE(D)`). -/
noncomputable def listSSE (ys : List ℝ) : ℝ :=
  (ys.map fun y ↦ (y - listMean ys) ^ 2).sum

@[simp] theorem listSum_nil : listSum [] = 0 := by simp [listSum]

@[simp] theorem listMean_nil : listMean [] = 0 := by simp [listMean]

@[simp] theorem listSSE_nil : listSSE [] = 0 := by simp [listSSE]

theorem listSum_append (ys zs : List ℝ) : listSum (ys ++ zs) = listSum ys + listSum zs := by
  simp [listSum]

/-- Sum of deviations from the mean vanishes for any list of reals. -/
theorem list_sum_sub_mean (ys : List ℝ) : (ys.map fun y ↦ y - listMean ys).sum = 0 := by
  have hlen : ∀ l : List ℝ, ∀ c : ℝ, (l.map fun y ↦ y - c).sum = l.sum - (l.length : ℝ) * c := by
    intro l c
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring
  rw [hlen ys (listMean ys), listMean]
  rcases Nat.eq_zero_or_pos ys.length with h0 | hpos
  · have hnil : ys = [] := List.eq_nil_of_length_eq_zero h0
    simp [hnil]
  · have hne : (ys.length : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp [hne]
    ring

/-- Expansion of `∑ (y - a)²` around the mean (`lem:mean-min`, list form). -/
theorem list_sum_sq_sub_eq_add_mul_sq (ys : List ℝ) (a : ℝ) :
    (ys.map fun y ↦ (y - a) ^ 2).sum =
      listSSE ys + (ys.length : ℝ) * (a - listMean ys) ^ 2 := by
  set μ := listMean ys
  have hexp : ∀ l : List ℝ,
      (l.map fun y ↦ (y - a) ^ 2).sum =
        (l.map fun y ↦ (y - μ) ^ 2).sum +
        2 * (μ - a) * (l.map fun y ↦ y - μ).sum +
        (l.length : ℝ) * (a - μ) ^ 2 := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring
  rw [hexp ys, list_sum_sub_mean ys]
  simp only [listSSE, μ, mul_zero, add_zero]

/-- **Lemma `lem:mean-min` (arXiv:2604.20394, Section 3.1 / Appendix A)**:
For any `y₁, …, yₖ ∈ ℝ` with mean `ȳ = (1/k) ∑ yₜ`, and any `a ∈ ℝ`,
`∑ (yₜ - a)² = ∑ (yₜ - ȳ)² + k (a - ȳ)²`. -/
theorem sum_sq_sub_eq_add_mul_sq {k : ℕ} (y : Fin k → ℝ) (a : ℝ) :
    let ybar : ℝ := (∑ t : Fin k, y t) / (k : ℝ)
    ∑ t : Fin k, (y t - a) ^ 2 =
      (∑ t : Fin k, (y t - ybar) ^ 2) + (k : ℝ) * (a - ybar) ^ 2 := by
  intro ybar
  have hdev : ∑ t : Fin k, (y t - ybar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      simp only [ybar]
      field_simp [hk']
      ring
  calc ∑ t : Fin k, (y t - a) ^ 2
      = ∑ t : Fin k, ((y t - ybar) ^ 2 + 2 * (ybar - a) * (y t - ybar) + (a - ybar) ^ 2) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        ring
    _ = (∑ t : Fin k, (y t - ybar) ^ 2) +
          2 * (ybar - a) * (∑ t : Fin k, (y t - ybar)) +
          ∑ _t : Fin k, (a - ybar) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∑ t : Fin k, (y t - ybar) ^ 2) + (k : ℝ) * (a - ybar) ^ 2 := by
        rw [hdev, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

/-- **Lemma `lem:mean-min` (minimality corollary)**:
The mean minimizes the sum of squared deviations. -/
theorem sum_sq_sub_mean_le {k : ℕ} (y : Fin k → ℝ) (a : ℝ) :
    let ybar : ℝ := (∑ t : Fin k, y t) / (k : ℝ)
    ∑ t : Fin k, (y t - ybar) ^ 2 ≤ ∑ t : Fin k, (y t - a) ^ 2 := by
  intro ybar
  have h := sum_sq_sub_eq_add_mul_sq y a
  dsimp only at h
  have hnn : 0 ≤ (k : ℝ) * (a - ybar) ^ 2 := by positivity
  linarith

/-- List form of minimality: `listSSE ys ≤ ∑_{y ∈ ys} (y - a)²`. -/
theorem listSSE_le_sum_sq_sub (ys : List ℝ) (a : ℝ) :
    listSSE ys ≤ (ys.map fun y ↦ (y - a) ^ 2).sum := by
  rw [list_sum_sq_sub_eq_add_mul_sq ys a]
  have hnn : 0 ≤ (ys.length : ℝ) * (a - listMean ys) ^ 2 := by positivity
  linarith

/-- Sum of squared errors is nonnegative. -/
theorem listSSE_nonneg (ys : List ℝ) : 0 ≤ listSSE ys :=
  List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
    exact sq_nonneg _

/-- `listMean` is invariant under list permutation. -/
theorem listMean_perm {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) : listMean l₁ = listMean l₂ := by
  simp only [listMean, h.sum_eq, h.length_eq]

/-- `listSSE` is invariant under list permutation. -/
theorem listSSE_perm {l₁ l₂ : List ℝ} (h : l₁.Perm l₂) : listSSE l₁ = listSSE l₂ := by
  simp only [listSSE, listMean_perm h]
  exact (h.map _).sum_eq

/-- Lower bound on `listSSE`: if `l` is a permutation of `rest ++ block`, then `listSSE l` is at
least the squared deviations of `block` around `listMean l`. -/
theorem listSSE_ge_block_of_perm {l rest block : List ℝ} (h : l.Perm (rest ++ block)) :
    (block.map fun y ↦ (y - listMean l) ^ 2).sum ≤ listSSE l := by
  rw [listSSE_perm h, listSSE, listMean_perm h.symm, List.map_append, List.sum_append]
  have hnn : 0 ≤ (rest.map fun y ↦ (y - listMean l) ^ 2).sum :=
    List.sum_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact sq_nonneg _
  linarith

/-- Lower bound on `listMean` from sum and length bounds. -/
theorem listMean_eq_sum_div (ys : List ℝ) : listMean ys = ys.sum / (ys.length : ℝ) := by
  simp [listMean]

/-- Exact formula `listSSE ys = ∑ y² - (∑ y)² / |ys|`. -/
theorem listSSE_eq_sum_sq_sub_sq_div (ys : List ℝ) :
    listSSE ys = (ys.map fun y ↦ y ^ 2).sum - (ys.sum) ^ 2 / (ys.length : ℝ) := by
  have h0 := list_sum_sq_sub_eq_add_mul_sq ys 0
  simp only [sub_zero, zero_sub, neg_sq] at h0
  rcases Nat.eq_zero_or_pos ys.length with hlen | hpos
  · have hnil : ys = [] := List.eq_nil_of_length_eq_zero hlen
    simp [hnil]
  · have hne : (ys.length : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hsq : (ys.length : ℝ) * (listMean ys) ^ 2 = (ys.sum) ^ 2 / (ys.length : ℝ) := by
      simp only [listMean]
      field_simp [hne]
    linarith

/-- **Lemma `lem:add-block` (arXiv:2604.20394, Section 3.1)**:
Appending a uniform block of `B` copies of value `v` to a list `D` of size `a` and mean `μ`
increases `SSE` by `a * B / (a + B) * (μ - v)²`. -/
theorem sse_add_uniform_block (D : List ℝ) (B : ℕ) (v : ℝ) :
    listSSE (D ++ List.replicate B v) =
      listSSE D +
        ((D.length : ℝ) * (B : ℝ) / ((D.length : ℝ) + (B : ℝ))) * (listMean D - v) ^ 2 := by
  set a : ℕ := D.length
  set μ : ℝ := listMean D
  rcases Nat.eq_zero_or_pos a with ha | ha
  · have hnil : D = [] := List.eq_nil_of_length_eq_zero ha
    subst hnil
    have hmean : listMean (List.replicate B v) = if B = 0 then 0 else v := by
      simp only [listMean, List.sum_replicate, nsmul_eq_mul, List.length_replicate]
      split_ifs with hB
      · simp [hB]
      · have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB
        field_simp [hB']
    have hsse : listSSE (List.replicate B v) = 0 := by
      simp only [listSSE, hmean, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
      split_ifs with hB
      · simp [hB]
      · ring
    simp [a, hsse]
  · rcases Nat.eq_zero_or_pos B with rfl | hB
    · simp
    · have ha' : (0 : ℝ) < a := by exact_mod_cast ha
      have hB' : (0 : ℝ) < B := by exact_mod_cast hB
      have hab : (a : ℝ) + B ≠ 0 := by linarith
      set μ' : ℝ := ((a : ℝ) * μ + (B : ℝ) * v) / ((a : ℝ) + (B : ℝ))
      have hsumD : D.sum = (a : ℝ) * μ := by
        simp only [μ, listMean, a]
        have hne : (D.length : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
        rw [mul_div_cancel₀ _ hne]
      have hmean' : listMean (D ++ List.replicate B v) = μ' := by
        simp only [listMean, List.sum_append, List.sum_replicate, nsmul_eq_mul,
          List.length_append, List.length_replicate, Nat.cast_add, hsumD, a, μ']
      have hdecomp : listSSE (D ++ List.replicate B v) =
          (D.map fun y ↦ (y - μ') ^ 2).sum + (B : ℝ) * (v - μ') ^ 2 := by
        simp only [listSSE, hmean', List.map_append, List.sum_append, List.map_replicate,
          List.sum_replicate, nsmul_eq_mul]
      rw [hdecomp, list_sum_sq_sub_eq_add_mul_sq D μ']
      have hdiff1 : μ' - μ = (B : ℝ) * (v - μ) / ((a : ℝ) + B) := by
        simp only [μ']
        field_simp [hab]
        ring
      have hdiff2 : v - μ' = (a : ℝ) * (v - μ) / ((a : ℝ) + B) := by
        simp only [μ']
        field_simp [hab]
        ring
      rw [show listMean D = μ from rfl, hdiff1, hdiff2]
      field_simp [hab]
      ring

/-! ### Regression Range Statistics and Loss -/

/-- Number of stream points whose feature value lies in `(a, b]` (0-indexed: `a ≤ x < b`). -/
def rangeCount {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) : ℕ :=
  (s.filter fun p ↦ decide (a ≤ p.1.val ∧ p.1.val < b)).length

/-- Sum of labels of stream points in `(a, b]`. -/
def rangeFirstMoment {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) : ℝ :=
  (s.map fun p ↦ if a ≤ p.1.val ∧ p.1.val < b then p.2 else 0).sum

/-- Sum of squared labels of stream points in `(a, b]`. -/
def rangeSecondMoment {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) : ℝ :=
  (s.map fun p ↦ if a ≤ p.1.val ∧ p.1.val < b then p.2 ^ 2 else 0).sum

/-- List of labels of stream points whose feature value lies in `(a, b]`. -/
def rangeLabels {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) : List ℝ :=
  (s.filter fun p ↦ decide (a ≤ p.1.val ∧ p.1.val < b)).map Prod.snd

/-- Mean label of stream points in `(a, b]` (`ȳ_R`, returning `0` if empty). -/
noncomputable def rangeMean {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) : ℝ :=
  rangeFirstMoment s a b / (rangeCount s a b : ℝ)

/-- Sum of squared errors `SSE(R)` for stream points in `(a, b]`. -/
noncomputable def rangeSSE {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) : ℝ :=
  (s.map fun p ↦ if a ≤ p.1.val ∧ p.1.val < b then (p.2 - rangeMean s a b) ^ 2 else 0).sum

/-- Regression mean squared loss `L(j)` at split `j ∈ {0, …, N}` (Eq. `eq:mse-loss`). -/
noncomputable def regressionLoss {N : ℕ} (s : List (Fin N × ℝ)) (j : Fin (N + 1)) : ℝ :=
  (rangeSSE s 0 j.val + rangeSSE s j.val N) / (s.length : ℝ)

/-- Optimal regression loss `OPT = min_{0 ≤ j ≤ N} L(j)`. -/
noncomputable def regressionOpt {N : ℕ} (s : List (Fin N × ℝ)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (regressionLoss s)

/-- Lift an integer-labeled stream `(x, y) ∈ Fin N × Fin (M + 1)` to real labels. -/
def liftNatStream {N M : ℕ} (s : List (Fin N × Fin (M + 1))) : List (Fin N × ℝ) :=
  s.map fun p ↦ (p.1, (p.2.val : ℝ))

/-- Lift a `[0, M]`-labeled stream `(x, y) ∈ Fin N × Set.Icc 0 M` to real labels. -/
def liftIccStream {N : ℕ} {M : ℝ} (s : List (Fin N × Set.Icc (0 : ℝ) M)) : List (Fin N × ℝ) :=
  s.map fun p ↦ (p.1, p.2.val)

@[simp] theorem liftNatStream_nil {N M : ℕ} :
    liftNatStream ([] : List (Fin N × Fin (M + 1))) = [] := by simp [liftNatStream]

theorem liftNatStream_cons {N M : ℕ} (p : Fin N × Fin (M + 1))
    (ps : List (Fin N × Fin (M + 1))) :
    liftNatStream (p :: ps) = (p.1, (p.2.val : ℝ)) :: liftNatStream ps := by
  simp [liftNatStream]

@[simp] theorem liftNatStream_length {N M : ℕ} (s : List (Fin N × Fin (M + 1))) :
    (liftNatStream s).length = s.length := by simp [liftNatStream]

theorem liftNatStream_mem_Icc {N M : ℕ} (s : List (Fin N × Fin (M + 1))) :
    ∀ p ∈ liftNatStream s, (0 : ℝ) ≤ p.2 ∧ p.2 ≤ (M : ℝ) := by
  intro p hp
  simp only [liftNatStream, List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  dsimp only
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ q.2.isLt⟩

@[simp] theorem liftIccStream_nil {N : ℕ} {M : ℝ} :
    liftIccStream ([] : List (Fin N × Set.Icc (0 : ℝ) M)) = [] := by simp [liftIccStream]

theorem liftIccStream_cons {N : ℕ} {M : ℝ} (p : Fin N × Set.Icc (0 : ℝ) M)
    (ps : List (Fin N × Set.Icc (0 : ℝ) M)) :
    liftIccStream (p :: ps) = (p.1, p.2.val) :: liftIccStream ps := by
  simp [liftIccStream]

@[simp] theorem liftIccStream_length {N : ℕ} {M : ℝ}
    (s : List (Fin N × Set.Icc (0 : ℝ) M)) :
    (liftIccStream s).length = s.length := by simp [liftIccStream]

theorem liftIccStream_mem_Icc {N : ℕ} {M : ℝ} (s : List (Fin N × Set.Icc (0 : ℝ) M)) :
    ∀ p ∈ liftIccStream s, (0 : ℝ) ≤ p.2 ∧ p.2 ≤ M := by
  intro p hp
  simp only [liftIccStream, List.mem_map] at hp
  rcases hp with ⟨q, _, rfl⟩
  exact q.2.2

@[simp] theorem rangeCount_nil {N : ℕ} (a b : ℕ) : rangeCount ([] : List (Fin N × ℝ)) a b = 0 := by
  simp [rangeCount]

theorem rangeCount_cons {N : ℕ} (p : Fin N × ℝ) (ps : List (Fin N × ℝ)) (a b : ℕ) :
    rangeCount (p :: ps) a b =
      (if a ≤ p.1.val ∧ p.1.val < b then 1 else 0) + rangeCount ps a b := by
  simp only [rangeCount, List.filter_cons]
  by_cases h : a ≤ p.1.val ∧ p.1.val < b
  · simp [h, Nat.add_comm]
  · simp [h]

@[simp] theorem rangeFirstMoment_nil {N : ℕ} (a b : ℕ) :
    rangeFirstMoment ([] : List (Fin N × ℝ)) a b = 0 := by
  simp [rangeFirstMoment]

theorem rangeFirstMoment_cons {N : ℕ} (p : Fin N × ℝ) (ps : List (Fin N × ℝ)) (a b : ℕ) :
    rangeFirstMoment (p :: ps) a b =
      (if a ≤ p.1.val ∧ p.1.val < b then p.2 else 0) + rangeFirstMoment ps a b := by
  simp [rangeFirstMoment]

@[simp] theorem rangeSecondMoment_nil {N : ℕ} (a b : ℕ) :
    rangeSecondMoment ([] : List (Fin N × ℝ)) a b = 0 := by
  simp [rangeSecondMoment]

theorem rangeSecondMoment_cons {N : ℕ} (p : Fin N × ℝ) (ps : List (Fin N × ℝ)) (a b : ℕ) :
    rangeSecondMoment (p :: ps) a b =
      (if a ≤ p.1.val ∧ p.1.val < b then p.2 ^ 2 else 0) + rangeSecondMoment ps a b := by
  simp [rangeSecondMoment]

@[simp] theorem rangeLabels_nil {N : ℕ} (a b : ℕ) :
    rangeLabels ([] : List (Fin N × ℝ)) a b = [] := by
  simp [rangeLabels]

theorem rangeLabels_cons {N : ℕ} (p : Fin N × ℝ) (ps : List (Fin N × ℝ)) (a b : ℕ) :
    rangeLabels (p :: ps) a b =
      if a ≤ p.1.val ∧ p.1.val < b then p.2 :: rangeLabels ps a b else rangeLabels ps a b := by
  simp only [rangeLabels, List.filter_cons]
  by_cases h : a ≤ p.1.val ∧ p.1.val < b <;> simp [h]

theorem rangeLabels_append {N : ℕ} (s₁ s₂ : List (Fin N × ℝ)) (a b : ℕ) :
    rangeLabels (s₁ ++ s₂) a b = rangeLabels s₁ a b ++ rangeLabels s₂ a b := by
  simp [rangeLabels, List.filter_append]

theorem rangeLabels_replicate {N : ℕ} (k : ℕ) (p : Fin N × ℝ) (a b : ℕ) :
    rangeLabels (List.replicate k p) a b =
      if a ≤ p.1.val ∧ p.1.val < b then List.replicate k p.2 else [] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, rangeLabels_cons, ih]
    by_cases h : a ≤ p.1.val ∧ p.1.val < b <;> simp [h, List.replicate_succ]

/-- Splitting `[a, b)` at `c ∈ [a, b]` partitions `rangeLabels s a b` up to permutation. -/
theorem rangeLabels_perm_split {N : ℕ} (s : List (Fin N × ℝ)) {a c b : ℕ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    (rangeLabels s a b).Perm (rangeLabels s a c ++ rangeLabels s c b) := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    rw [rangeLabels_cons, rangeLabels_cons, rangeLabels_cons]
    by_cases h1 : a ≤ p.1.val ∧ p.1.val < c
    · have h0 : a ≤ p.1.val ∧ p.1.val < b := ⟨h1.1, lt_of_lt_of_le h1.2 hcb⟩
      have h2 : ¬(c ≤ p.1.val ∧ p.1.val < b) := by omega
      rw [ite_eq_left h0, ite_eq_left h1, ite_eq_right h2, List.cons_append]
      exact ih.cons p.2
    · by_cases h2 : c ≤ p.1.val ∧ p.1.val < b
      · have h0 : a ≤ p.1.val ∧ p.1.val < b := ⟨le_trans hac h2.1, h2.2⟩
        rw [ite_eq_left h0, ite_eq_right h1, ite_eq_left h2]
        exact (ih.cons p.2).trans List.perm_middle.symm
      · have h0 : ¬(a ≤ p.1.val ∧ p.1.val < b) := by omega
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
        exact ih

theorem liftNatStream_append {N M : ℕ} (s₁ s₂ : List (Fin N × Fin (M + 1))) :
    liftNatStream (s₁ ++ s₂) = liftNatStream s₁ ++ liftNatStream s₂ := by
  simp [liftNatStream]

theorem liftIccStream_append {N : ℕ} {M : ℝ} (s₁ s₂ : List (Fin N × Set.Icc (0 : ℝ) M)) :
    liftIccStream (s₁ ++ s₂) = liftIccStream s₁ ++ liftIccStream s₂ := by
  simp [liftIccStream]

theorem rangeCount_map_snd {N : ℕ} {α : Type*} (s : List (Fin N × α)) (f : α → ℝ) (a b : ℕ) :
    rangeCount (s.map fun p ↦ (p.1, f p.2)) a b =
      (s.filter fun p ↦ decide (a ≤ p.1.val ∧ p.1.val < b)).length := by
  induction s with
  | nil => simp [rangeCount]
  | cons p ps ih =>
    rw [List.map_cons, rangeCount_cons, List.filter_cons]
    by_cases h : a ≤ p.1.val ∧ p.1.val < b
    · simp [h, ih, Nat.add_comm]
    · simp [h, ih]

theorem rangeLabels_length {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) :
    (rangeLabels s a b).length = rangeCount s a b := by
  simp [rangeLabels, rangeCount]

theorem rangeLabels_sum {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) :
    (rangeLabels s a b).sum = rangeFirstMoment s a b := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    rw [rangeLabels_cons, rangeFirstMoment_cons]
    by_cases h : a ≤ p.1.val ∧ p.1.val < b <;> simp [h, ih]

theorem rangeLabels_map_sq_sum {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) :
    ((rangeLabels s a b).map fun y ↦ y ^ 2).sum = rangeSecondMoment s a b := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    rw [rangeLabels_cons, rangeSecondMoment_cons]
    by_cases h : a ≤ p.1.val ∧ p.1.val < b <;> simp [h, ih]

theorem rangeLabels_map_sq_sub_sum {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) (c : ℝ) :
    ((rangeLabels s a b).map fun y ↦ (y - c) ^ 2).sum =
      (s.map fun p ↦ if a ≤ p.1.val ∧ p.1.val < b then (p.2 - c) ^ 2 else 0).sum := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    rw [rangeLabels_cons, List.map_cons, List.sum_cons]
    by_cases h : a ≤ p.1.val ∧ p.1.val < b <;> simp [h, ih]

theorem rangeMean_eq_listMean {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) :
    rangeMean s a b = listMean (rangeLabels s a b) := by
  simp [rangeMean, listMean, rangeLabels_sum, rangeLabels_length]

theorem rangeSSE_eq_listSSE {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) :
    rangeSSE s a b = listSSE (rangeLabels s a b) := by
  rw [rangeSSE, ← rangeLabels_map_sq_sub_sum, rangeMean_eq_listMean, listSSE]

/-- Exact moment identity for `SSE(R)` (Section 2.1):
`SSE(R) = q_R - s_R² / n_R` when `n_R > 0`, and `0` when `n_R = 0`. -/
theorem rangeSSE_eq_secondMoment_sub_sq_div {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) :
    rangeSSE s a b =
      if 0 < rangeCount s a b then
        rangeSecondMoment s a b - (rangeFirstMoment s a b) ^ 2 / (rangeCount s a b : ℝ)
      else 0 := by
  rw [rangeSSE_eq_listSSE, listSSE_eq_sum_sq_sub_sq_div, rangeLabels_map_sq_sum,
    rangeLabels_sum, rangeLabels_length]
  split_ifs with h
  · rfl
  · have h0 : rangeCount s a b = 0 := Nat.eq_zero_of_not_pos h
    have hnil : rangeLabels s a b = [] :=
      List.eq_nil_of_length_eq_zero (by rw [rangeLabels_length, h0])
    have h1 : rangeFirstMoment s a b = 0 := by rw [← rangeLabels_sum, hnil]; rfl
    have h2 : rangeSecondMoment s a b = 0 := by rw [← rangeLabels_map_sq_sum, hnil]; rfl
    simp [h0, h1, h2]

/-- Empty stream has zero regression loss at every split. -/
@[simp] theorem regressionLoss_nil {N : ℕ} (j : Fin (N + 1)) :
    regressionLoss ([] : List (Fin N × ℝ)) j = 0 := by
  simp [regressionLoss]

/-- Equation `eq:sse-identity` (`m * L(j) = SSE(L_j) + SSE(R_j)`). -/
theorem mul_regressionLoss_eq_sse_add_sse {N : ℕ} {s : List (Fin N × ℝ)} (hs : 0 < s.length)
    (j : Fin (N + 1)) :
    (s.length : ℝ) * regressionLoss s j = rangeSSE s 0 j.val + rangeSSE s j.val N := by
  have hm : (s.length : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [regressionLoss, mul_div_cancel₀ _ hm]

/-- `regressionOpt s` is bounded above by every split's loss. -/
theorem regressionOpt_le {N : ℕ} (s : List (Fin N × ℝ)) (j : Fin (N + 1)) :
    regressionOpt s ≤ regressionLoss s j :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- There exists an optimal split `j⋆` attaining `regressionOpt s`. -/
theorem exists_regressionOpt_split {N : ℕ} (s : List (Fin N × ℝ)) :
    ∃ j : Fin (N + 1), regressionLoss s j = regressionOpt s := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (regressionLoss s)
  exact ⟨j, hj.symm⟩

/-- `rangeSSE` is nonnegative. -/
theorem rangeSSE_nonneg {N : ℕ} (s : List (Fin N × ℝ)) (a b : ℕ) : 0 ≤ rangeSSE s a b := by
  rw [rangeSSE_eq_listSSE]
  exact listSSE_nonneg _

/-- `regressionLoss` is nonnegative. -/
theorem regressionLoss_nonneg {N : ℕ} (s : List (Fin N × ℝ)) (j : Fin (N + 1)) :
    0 ≤ regressionLoss s j :=
  div_nonneg (add_nonneg (rangeSSE_nonneg s 0 j.val) (rangeSSE_nonneg s j.val N))
    (Nat.cast_nonneg _)

/-- `regressionOpt` is nonnegative. -/
theorem regressionOpt_nonneg {N : ℕ} (s : List (Fin N × ℝ)) : 0 ≤ regressionOpt s := by
  obtain ⟨j, hj⟩ := exists_regressionOpt_split s
  rw [← hj]
  exact regressionLoss_nonneg s j

/-- If all labels lie in `[0, M]`, then `0 ≤ rangeFirstMoment s a b ≤ M * rangeCount s a b`. -/
theorem rangeFirstMoment_le_mul_count {N : ℕ} {M : ℝ} (s : List (Fin N × ℝ))
    (hy : ∀ p ∈ s, 0 ≤ p.2 ∧ p.2 ≤ M) (a b : ℕ) :
    0 ≤ rangeFirstMoment s a b ∧ rangeFirstMoment s a b ≤ M * (rangeCount s a b : ℝ) := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    have hp := hy p List.mem_cons_self
    have hps := ih fun q hq ↦ hy q (List.mem_cons_of_mem p hq)
    rw [rangeFirstMoment_cons, rangeCount_cons]
    by_cases h : a ≤ p.1.val ∧ p.1.val < b
    · simp only [h, and_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
    · simp only [h, ↓reduceIte, zero_add]
      exact hps

/-- If all labels lie in `[0, M]`, then `rangeMean s a b ∈ [0, M]` (for `0 ≤ M`). -/
theorem rangeMean_mem_Icc {N : ℕ} {M : ℝ} (hM : 0 ≤ M) (s : List (Fin N × ℝ))
    (hy : ∀ p ∈ s, 0 ≤ p.2 ∧ p.2 ≤ M) (a b : ℕ) :
    0 ≤ rangeMean s a b ∧ rangeMean s a b ≤ M := by
  have ⟨h0, hle⟩ := rangeFirstMoment_le_mul_count s hy a b
  rw [rangeMean]
  rcases Nat.eq_zero_or_pos (rangeCount s a b) with hc | hc
  · simp [hc, hM]
  · have hc' : (0 : ℝ) < rangeCount s a b := by exact_mod_cast hc
    exact ⟨div_nonneg h0 hc'.le, (div_le_iff₀ hc').mpr hle⟩

/-- If all labels lie in `[0, M]`, then `regressionLoss s j ≤ M ^ 2` for every split `j`. -/
theorem regressionLoss_le_sq {N : ℕ} {M : ℝ} (hM : 0 ≤ M) (s : List (Fin N × ℝ))
    (hy : ∀ p ∈ s, 0 ≤ p.2 ∧ p.2 ≤ M) (j : Fin (N + 1)) :
    regressionLoss s j ≤ M ^ 2 := by
  have hbound : ∀ a b : ℕ, rangeSSE s a b ≤ (rangeCount s a b : ℝ) * M ^ 2 := by
    intro a b
    have hμ := rangeMean_mem_Icc hM s hy a b
    rw [rangeSSE_eq_listSSE, listSSE, ← rangeMean_eq_listMean]
    have hmem : ∀ y ∈ rangeLabels s a b, (y - rangeMean s a b) ^ 2 ≤ M ^ 2 := by
      intro y hy'
      simp only [rangeLabels, List.mem_map, List.mem_filter] at hy'
      rcases hy' with ⟨p, ⟨hp, _⟩, rfl⟩
      have hpy := hy p hp
      nlinarith
    calc ((rangeLabels s a b).map fun y ↦ (y - rangeMean s a b) ^ 2).sum
        ≤ ((rangeLabels s a b).map fun _ ↦ M ^ 2).sum := List.sum_le_sum hmem
      _ = (rangeCount s a b : ℝ) * M ^ 2 := by
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul, rangeLabels_length]
  have hcnt : ∀ l : List (Fin N × ℝ), rangeCount l 0 j.val + rangeCount l j.val N = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [rangeCount_cons, rangeCount_cons, List.length_cons]
      have hlt : p.1.val < N := p.1.isLt
      by_cases h : p.1.val < j.val
      · have h1 : 0 ≤ p.1.val ∧ p.1.val < j.val := ⟨Nat.zero_le _, h⟩
        have h2 : ¬(j.val ≤ p.1.val ∧ p.1.val < N) := by omega
        rw [ite_eq_left h1, ite_eq_right h2]
        omega
      · have h1 : ¬(0 ≤ p.1.val ∧ p.1.val < j.val) := by omega
        have h2 : j.val ≤ p.1.val ∧ p.1.val < N := ⟨by omega, hlt⟩
        rw [ite_eq_right h1, ite_eq_left h2]
        omega
  rw [regressionLoss]
  rcases Nat.eq_zero_or_pos s.length with h0 | hpos
  · simp only [h0, Nat.cast_zero, div_zero]
    positivity
  · have hm : (0 : ℝ) < s.length := by exact_mod_cast hpos
    rw [div_le_iff₀ hm]
    have hcntR : (rangeCount s 0 j.val : ℝ) + (rangeCount s j.val N : ℝ) = (s.length : ℝ) := by
      exact_mod_cast hcnt s
    nlinarith [hbound 0 j.val, hbound j.val N]

/-- Scaling all labels by a factor `c` scales `regressionLoss` by `c²` (Section 3.1, L715). -/
theorem regressionLoss_scale {N : ℕ} (s : List (Fin N × ℝ)) (c : ℝ) (j : Fin (N + 1)) :
    regressionLoss (s.map fun p ↦ (p.1, c * p.2)) j = c ^ 2 * regressionLoss s j := by
  have hcnt : ∀ a b, rangeCount (s.map fun p ↦ (p.1, c * p.2)) a b = rangeCount s a b :=
    fun a b ↦ rangeCount_map_snd s (c * ·) a b
  have hfst : ∀ l : List (Fin N × ℝ), ∀ a b,
      rangeFirstMoment (l.map fun p ↦ (p.1, c * p.2)) a b = c * rangeFirstMoment l a b := by
    intro l a b
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, rangeFirstMoment_cons, rangeFirstMoment_cons, ih]
      by_cases h : a ≤ p.1.val ∧ p.1.val < b
      · simp only [h, and_self, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte, zero_add]
  have hsnd : ∀ l : List (Fin N × ℝ), ∀ a b,
      rangeSecondMoment (l.map fun p ↦ (p.1, c * p.2)) a b = c ^ 2 * rangeSecondMoment l a b := by
    intro l a b
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, rangeSecondMoment_cons, rangeSecondMoment_cons, ih]
      by_cases h : a ≤ p.1.val ∧ p.1.val < b
      · simp only [h, and_self, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte, zero_add]
  have hsse : ∀ a b, rangeSSE (s.map fun p ↦ (p.1, c * p.2)) a b = c ^ 2 * rangeSSE s a b := by
    intro a b
    rw [rangeSSE_eq_secondMoment_sub_sq_div, rangeSSE_eq_secondMoment_sub_sq_div,
      hcnt, hfst s, hsnd s]
    split_ifs <;> ring
  simp only [regressionLoss, List.length_map, hsse]
  ring

/-- Scaling all labels by `c` scales `regressionOpt` by `c²`. -/
theorem regressionOpt_scale {N : ℕ} (s : List (Fin N × ℝ)) (c : ℝ) :
    regressionOpt (s.map fun p ↦ (p.1, c * p.2)) = c ^ 2 * regressionOpt s := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_regressionOpt_split s
    calc regressionOpt (s.map fun p ↦ (p.1, c * p.2))
        ≤ regressionLoss (s.map fun p ↦ (p.1, c * p.2)) j := regressionOpt_le _ j
      _ = c ^ 2 * regressionLoss s j := regressionLoss_scale s c j
      _ = c ^ 2 * regressionOpt s := by rw [hj]
  · obtain ⟨j, hj⟩ := exists_regressionOpt_split (s.map fun p ↦ (p.1, c * p.2))
    rw [← hj, regressionLoss_scale]
    exact mul_le_mul_of_nonneg_left (regressionOpt_le s j) (sq_nonneg c)

/-! ### Lemma `lem:split-shift` (Lipschitz Property of Regression Loss) -/

/-- Helper: directional bound `L(j') - L(j) ≤ b * M² / m` when `j ≤ j'`. -/
private theorem regressionLoss_sub_le_of_le {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (s : List (Fin N × ℝ)) (hy : ∀ p ∈ s, 0 ≤ p.2 ∧ p.2 ≤ M)
    {j j' : Fin (N + 1)} (hjj' : j.val ≤ j'.val) :
    regressionLoss s j' - regressionLoss s j ≤
      (rangeCount s j.val j'.val : ℝ) * M ^ 2 / (s.length : ℝ) := by
  rcases Nat.eq_zero_or_pos s.length with h0 | hpos
  · simp [regressionLoss, h0]
  · have hm : (0 : ℝ) < s.length := by exact_mod_cast hpos
    set α : ℝ := rangeMean s 0 j.val
    set β : ℝ := rangeMean s j.val N
    have hα : 0 ≤ α ∧ α ≤ M := rangeMean_mem_Icc hM s hy 0 j.val
    have hβ : 0 ≤ β ∧ β ≤ M := rangeMean_mem_Icc hM s hy j.val N
    have hL' : rangeSSE s 0 j'.val ≤
        (s.map fun p ↦ if p.1.val < j'.val then (p.2 - α) ^ 2 else 0).sum := by
      rw [rangeSSE_eq_listSSE]
      refine (listSSE_le_sum_sq_sub _ α).trans_eq ?_
      rw [rangeLabels_map_sq_sub_sum]
      congr 1
      refine List.map_congr_left fun p _ ↦ by simp
    have hR' : rangeSSE s j'.val N ≤
        (s.map fun p ↦ if j'.val ≤ p.1.val then (p.2 - β) ^ 2 else 0).sum := by
      rw [rangeSSE_eq_listSSE]
      refine (listSSE_le_sum_sq_sub _ β).trans_eq ?_
      rw [rangeLabels_map_sq_sub_sum]
      congr 1
      refine List.map_congr_left fun p _ ↦ by simp [p.1.isLt]
    have hL : rangeSSE s 0 j.val =
        (s.map fun p ↦ if p.1.val < j.val then (p.2 - α) ^ 2 else 0).sum := by
      rw [rangeSSE]
      congr 1
      refine List.map_congr_left fun p _ ↦ by simp [α]
    have hR : rangeSSE s j.val N =
        (s.map fun p ↦ if j.val ≤ p.1.val then (p.2 - β) ^ 2 else 0).sum := by
      rw [rangeSSE]
      congr 1
      refine List.map_congr_left fun p _ ↦ by simp [p.1.isLt, β]
    have hdiff_list : ∀ l : List (Fin N × ℝ), (∀ p ∈ l, 0 ≤ p.2 ∧ p.2 ≤ M) →
        ((l.map fun p ↦ if p.1.val < j'.val then (p.2 - α) ^ 2 else 0).sum +
         (l.map fun p ↦ if j'.val ≤ p.1.val then (p.2 - β) ^ 2 else 0).sum) -
        ((l.map fun p ↦ if p.1.val < j.val then (p.2 - α) ^ 2 else 0).sum +
         (l.map fun p ↦ if j.val ≤ p.1.val then (p.2 - β) ^ 2 else 0).sum) ≤
        (rangeCount l j.val j'.val : ℝ) * M ^ 2 := by
      intro l hl
      induction l with
      | nil => simp
      | cons p ps ih =>
        have hp := hl p List.mem_cons_self
        have hps := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, List.map_cons, List.sum_cons, rangeCount_cons]
        by_cases h1 : p.1.val < j.val
        · have h2 : p.1.val < j'.val := lt_of_lt_of_le h1 hjj'
          have h3 : ¬(j.val ≤ p.1.val ∧ p.1.val < j'.val) := by omega
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (not_le.mpr h1),
            ite_eq_right (not_le.mpr h2), ite_eq_right h3]
          simp only [zero_add]
          linarith
        · by_cases h2 : p.1.val < j'.val
          · have h3 : j.val ≤ p.1.val ∧ p.1.val < j'.val := ⟨by omega, h2⟩
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (not_lt.mp h1),
              ite_eq_right (not_le.mpr h2), ite_eq_left h3]
            simp only [Nat.cast_add, Nat.cast_one]
            have hterm : (p.2 - α) ^ 2 - (p.2 - β) ^ 2 ≤ M ^ 2 := by nlinarith
            linarith
          · have h3 : ¬(j.val ≤ p.1.val ∧ p.1.val < j'.val) := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (not_lt.mp h1),
              ite_eq_left (not_lt.mp h2), ite_eq_right h3]
            simp only [zero_add]
            linarith
    have hnum : (rangeSSE s 0 j'.val + rangeSSE s j'.val N) -
        (rangeSSE s 0 j.val + rangeSSE s j.val N) ≤
        (rangeCount s j.val j'.val : ℝ) * M ^ 2 := by
      linarith [hdiff_list s hy]
    rw [regressionLoss, regressionLoss, ← sub_div]
    exact div_le_div_of_nonneg_right hnum hm.le

/-- Helper: reverse directional bound `L(j) - L(j') ≤ b * M² / m` when `j ≤ j'`. -/
private theorem regressionLoss_rev_sub_le_of_le {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (s : List (Fin N × ℝ)) (hy : ∀ p ∈ s, 0 ≤ p.2 ∧ p.2 ≤ M)
    {j j' : Fin (N + 1)} (hjj' : j.val ≤ j'.val) :
    regressionLoss s j - regressionLoss s j' ≤
      (rangeCount s j.val j'.val : ℝ) * M ^ 2 / (s.length : ℝ) := by
  rcases Nat.eq_zero_or_pos s.length with h0 | hpos
  · simp [regressionLoss, h0]
  · have hm : (0 : ℝ) < s.length := by exact_mod_cast hpos
    set α' : ℝ := rangeMean s 0 j'.val
    set β' : ℝ := rangeMean s j'.val N
    have hα' : 0 ≤ α' ∧ α' ≤ M := rangeMean_mem_Icc hM s hy 0 j'.val
    have hβ' : 0 ≤ β' ∧ β' ≤ M := rangeMean_mem_Icc hM s hy j'.val N
    have hL : rangeSSE s 0 j.val ≤
        (s.map fun p ↦ if p.1.val < j.val then (p.2 - α') ^ 2 else 0).sum := by
      rw [rangeSSE_eq_listSSE]
      refine (listSSE_le_sum_sq_sub _ α').trans_eq ?_
      rw [rangeLabels_map_sq_sub_sum]
      congr 1
      refine List.map_congr_left fun p _ ↦ by simp
    have hR : rangeSSE s j.val N ≤
        (s.map fun p ↦ if j.val ≤ p.1.val then (p.2 - β') ^ 2 else 0).sum := by
      rw [rangeSSE_eq_listSSE]
      refine (listSSE_le_sum_sq_sub _ β').trans_eq ?_
      rw [rangeLabels_map_sq_sub_sum]
      congr 1
      refine List.map_congr_left fun p _ ↦ by simp [p.1.isLt]
    have hL' : rangeSSE s 0 j'.val =
        (s.map fun p ↦ if p.1.val < j'.val then (p.2 - α') ^ 2 else 0).sum := by
      rw [rangeSSE]
      congr 1
      refine List.map_congr_left fun p _ ↦ by simp [α']
    have hR' : rangeSSE s j'.val N =
        (s.map fun p ↦ if j'.val ≤ p.1.val then (p.2 - β') ^ 2 else 0).sum := by
      rw [rangeSSE]
      congr 1
      refine List.map_congr_left fun p _ ↦ by simp [p.1.isLt, β']
    have hdiff_list : ∀ l : List (Fin N × ℝ), (∀ p ∈ l, 0 ≤ p.2 ∧ p.2 ≤ M) →
        ((l.map fun p ↦ if p.1.val < j.val then (p.2 - α') ^ 2 else 0).sum +
         (l.map fun p ↦ if j.val ≤ p.1.val then (p.2 - β') ^ 2 else 0).sum) -
        ((l.map fun p ↦ if p.1.val < j'.val then (p.2 - α') ^ 2 else 0).sum +
         (l.map fun p ↦ if j'.val ≤ p.1.val then (p.2 - β') ^ 2 else 0).sum) ≤
        (rangeCount l j.val j'.val : ℝ) * M ^ 2 := by
      intro l hl
      induction l with
      | nil => simp
      | cons p ps ih =>
        have hp := hl p List.mem_cons_self
        have hps := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, List.map_cons, List.sum_cons, rangeCount_cons]
        by_cases h1 : p.1.val < j.val
        · have h2 : p.1.val < j'.val := lt_of_lt_of_le h1 hjj'
          have h3 : ¬(j.val ≤ p.1.val ∧ p.1.val < j'.val) := by omega
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (not_le.mpr h1),
            ite_eq_right (not_le.mpr h2), ite_eq_right h3]
          simp only [zero_add]
          linarith
        · by_cases h2 : p.1.val < j'.val
          · have h3 : j.val ≤ p.1.val ∧ p.1.val < j'.val := ⟨by omega, h2⟩
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (not_lt.mp h1),
              ite_eq_right (not_le.mpr h2), ite_eq_left h3]
            simp only [Nat.cast_add, Nat.cast_one]
            have hterm : (p.2 - β') ^ 2 - (p.2 - α') ^ 2 ≤ M ^ 2 := by nlinarith
            linarith
          · have h3 : ¬(j.val ≤ p.1.val ∧ p.1.val < j'.val) := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (not_lt.mp h1),
              ite_eq_left (not_lt.mp h2), ite_eq_right h3]
            simp only [zero_add]
            linarith
    have hnum : (rangeSSE s 0 j.val + rangeSSE s j.val N) -
        (rangeSSE s 0 j'.val + rangeSSE s j'.val N) ≤
        (rangeCount s j.val j'.val : ℝ) * M ^ 2 := by
      linarith [hdiff_list s hy]
    rw [regressionLoss, regressionLoss, ← sub_div]
    exact div_le_div_of_nonneg_right hnum hm.le

/-- **Lemma `lem:split-shift` (arXiv:2604.20394, Section 2.1 / Appendix A)**:
For splits `0 ≤ j ≤ j' ≤ N`, if `b = |{i : j < x_i ≤ j'}|` and all labels lie in `[0, M]`,
then `|L(j') - L(j)| ≤ b * M² / m`. -/
theorem abs_regressionLoss_sub_le {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (s : List (Fin N × ℝ)) (hy : ∀ p ∈ s, 0 ≤ p.2 ∧ p.2 ≤ M)
    {j j' : Fin (N + 1)} (hjj' : j.val ≤ j'.val) :
    |regressionLoss s j' - regressionLoss s j| ≤
      (rangeCount s j.val j'.val : ℝ) * M ^ 2 / (s.length : ℝ) := by
  rw [abs_le]
  refine ⟨?_, regressionLoss_sub_le_of_le hM s hy hjj'⟩
  have hrev := regressionLoss_rev_sub_le_of_le hM s hy hjj'
  linarith

/-! ### Classification Losses (Misclassification and Gini Impurity) -/

/-- Number of `+1`-labeled points in `(a, b]`. -/
def posCount {N : ℕ} (s : List (Fin N × ℤˣ)) (a b : ℕ) : ℕ :=
  (s.filter fun p ↦ decide (a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1)).length

/-- Number of `-1`-labeled points in `(a, b]`. -/
def negCount {N : ℕ} (s : List (Fin N × ℤˣ)) (a b : ℕ) : ℕ :=
  (s.filter fun p ↦ decide (a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1)).length

@[simp] theorem posCount_nil {N : ℕ} (a b : ℕ) : posCount ([] : List (Fin N × ℤˣ)) a b = 0 := by
  simp [posCount]

theorem posCount_cons {N : ℕ} (p : Fin N × ℤˣ) (ps : List (Fin N × ℤˣ)) (a b : ℕ) :
    posCount (p :: ps) a b =
      (if a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1 then 1 else 0) + posCount ps a b := by
  simp only [posCount, List.filter_cons]
  by_cases h : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1
  · simp [h, Nat.add_comm]
  · simp [h]

@[simp] theorem negCount_nil {N : ℕ} (a b : ℕ) : negCount ([] : List (Fin N × ℤˣ)) a b = 0 := by
  simp [negCount]

theorem negCount_cons {N : ℕ} (p : Fin N × ℤˣ) (ps : List (Fin N × ℤˣ)) (a b : ℕ) :
    negCount (p :: ps) a b =
      (if a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1 then 1 else 0) + negCount ps a b := by
  simp only [negCount, List.filter_cons]
  by_cases h : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1
  · simp [h, Nat.add_comm]
  · simp [h]

theorem posCount_append {N : ℕ} (s₁ s₂ : List (Fin N × ℤˣ)) (a b : ℕ) :
    posCount (s₁ ++ s₂) a b = posCount s₁ a b + posCount s₂ a b := by
  simp [posCount, List.filter_append]

theorem negCount_append {N : ℕ} (s₁ s₂ : List (Fin N × ℤˣ)) (a b : ℕ) :
    negCount (s₁ ++ s₂) a b = negCount s₁ a b + negCount s₂ a b := by
  simp [negCount, List.filter_append]

theorem posCount_replicate {N : ℕ} (k : ℕ) (p : Fin N × ℤˣ) (a b : ℕ) :
    posCount (List.replicate k p) a b =
      if a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1 then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, posCount_cons, ih]
    by_cases h : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1 <;> simp [h, Nat.add_comm]

theorem negCount_replicate {N : ℕ} (k : ℕ) (p : Fin N × ℤˣ) (a b : ℕ) :
    negCount (List.replicate k p) a b =
      if a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1 then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, negCount_cons, ih]
    by_cases h : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1 <;> simp [h, Nat.add_comm]

theorem posCount_le_length {N : ℕ} (s : List (Fin N × ℤˣ)) (a b : ℕ) :
    posCount s a b ≤ s.length :=
  List.length_filter_le _ _

theorem negCount_le_length {N : ℕ} (s : List (Fin N × ℤˣ)) (a b : ℕ) :
    negCount s a b ≤ s.length :=
  List.length_filter_le _ _

theorem posCount_add_negCount_le_length {N : ℕ} (s : List (Fin N × ℤˣ)) (a b : ℕ) :
    posCount s a b + negCount s a b ≤ s.length := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    rw [posCount_cons, negCount_cons, List.length_cons]
    have hne : (1 : ℤˣ) ≠ -1 := by decide
    by_cases h1 : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1
    · have h2 : ¬(a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1) := fun h ↦ hne (h1.2.2.symm.trans h.2.2)
      rw [ite_eq_left h1, ite_eq_right h2]; omega
    · by_cases h2 : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1
      · rw [ite_eq_right h1, ite_eq_left h2]; omega
      · rw [ite_eq_right h1, ite_eq_right h2]; omega

theorem posCount_split {N : ℕ} (s : List (Fin N × ℤˣ)) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    posCount s a b = posCount s a c + posCount s c b := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    rw [posCount_cons, posCount_cons, posCount_cons, ih]
    by_cases h1 : a ≤ p.1.val ∧ p.1.val < c ∧ p.2 = 1
    · have h0 : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1 := ⟨h1.1, lt_of_lt_of_le h1.2.1 hcb, h1.2.2⟩
      have h2 : ¬(c ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1) := by omega
      rw [ite_eq_left h0, ite_eq_left h1, ite_eq_right h2]; omega
    · by_cases h2 : c ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1
      · have h0 : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1 := ⟨le_trans hac h2.1, h2.2.1, h2.2.2⟩
        rw [ite_eq_left h0, ite_eq_right h1, ite_eq_left h2]; omega
      · have h0 : ¬(a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1) := by
          rintro ⟨ha, hb, hy⟩
          by_cases hc : p.1.val < c
          · exact h1 ⟨ha, hc, hy⟩
          · exact h2 ⟨by omega, hb, hy⟩
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; omega

theorem negCount_split {N : ℕ} (s : List (Fin N × ℤˣ)) {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    negCount s a b = negCount s a c + negCount s c b := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    rw [negCount_cons, negCount_cons, negCount_cons, ih]
    by_cases h1 : a ≤ p.1.val ∧ p.1.val < c ∧ p.2 = -1
    · have h0 : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1 := ⟨h1.1, lt_of_lt_of_le h1.2.1 hcb, h1.2.2⟩
      have h2 : ¬(c ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1) := by omega
      rw [ite_eq_left h0, ite_eq_left h1, ite_eq_right h2]; omega
    · by_cases h2 : c ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1
      · have h0 : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1 := ⟨le_trans hac h2.1, h2.2.1, h2.2.2⟩
        rw [ite_eq_left h0, ite_eq_right h1, ite_eq_left h2]; omega
      · have h0 : ¬(a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1) := by
          rintro ⟨ha, hb, hy⟩
          by_cases hc : p.1.val < c
          · exact h1 ⟨ha, hc, hy⟩
          · exact h2 ⟨by omega, hb, hy⟩
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; omega

/-- Misclassification loss `L_mis(j)` at split `j` (Section 1 & Section 3.2). -/
noncomputable def misclassLoss {N : ℕ} (s : List (Fin N × ℤˣ)) (j : Fin (N + 1)) : ℝ :=
  (((min (negCount s 0 j.val) (posCount s 0 j.val) +
     min (negCount s j.val N) (posCount s j.val N) : ℕ) : ℝ)) / (s.length : ℝ)

/-- Formula for `misclassLoss` in terms of `negCount` and `posCount`. -/
theorem misclassLoss_eq {N : ℕ} (s : List (Fin N × ℤˣ)) (j : Fin (N + 1)) :
    misclassLoss s j =
      (((min (negCount s 0 j.val) (posCount s 0 j.val) +
         min (negCount s j.val N) (posCount s j.val N) : ℕ) : ℝ)) / (s.length : ℝ) := by
  simp [misclassLoss]

/-- Optimal misclassification loss `OPT_mis = min_{0 ≤ j ≤ N} L_mis(j)`. -/
noncomputable def misclassOpt {N : ℕ} (s : List (Fin N × ℤˣ)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (misclassLoss s)

/-- `misclassOpt s` is bounded above by every split's misclassification loss. -/
theorem misclassOpt_le {N : ℕ} (s : List (Fin N × ℤˣ)) (j : Fin (N + 1)) :
    misclassOpt s ≤ misclassLoss s j :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- There exists an optimal split `j⋆` attaining `misclassOpt s`. -/
theorem exists_misclassOpt_split {N : ℕ} (s : List (Fin N × ℤˣ)) :
    ∃ j : Fin (N + 1), misclassLoss s j = misclassOpt s := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (misclassLoss s)
  exact ⟨j, hj.symm⟩

/-- Gini impurity `1 - ∑_{y ∈ {-1, +1}} (|S_y| / |S|)²` of a list of binary labels,
with `giniImpurity [] = 0` (Section 2.2). -/
noncomputable def giniImpurity (ls : List ℤˣ) : ℝ :=
  if ls.length = 0 then 0
  else 1 - (((ls.count 1 : ℝ) / (ls.length : ℝ)) ^ 2 +
            ((ls.count (-1) : ℝ) / (ls.length : ℝ)) ^ 2)

/-- Weighted Gini loss `L_Gini(j)` at split `j` (Section 1 & Section 2.2). -/
noncomputable def giniLoss {N : ℕ} (s : List (Fin N × ℤˣ)) (j : Fin (N + 1)) : ℝ :=
  let L := (s.filter fun p ↦ decide (p.1.val < j.val)).map Prod.snd
  let R := (s.filter fun p ↦ decide (j.val ≤ p.1.val)).map Prod.snd
  ((L.length : ℝ) / (s.length : ℝ)) * giniImpurity L +
    ((R.length : ℝ) / (s.length : ℝ)) * giniImpurity R

/-- Optimal Gini loss `OPT_Gini = min_{0 ≤ j ≤ N} L_Gini(j)`. -/
noncomputable def giniOpt {N : ℕ} (s : List (Fin N × ℤˣ)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (giniLoss s)

/-- `giniOpt s` is bounded above by every split's Gini loss. -/
theorem giniOpt_le {N : ℕ} (s : List (Fin N × ℤˣ)) (j : Fin (N + 1)) :
    giniOpt s ≤ giniLoss s j :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- Re-encode a binary label `y ∈ {-1, +1}` as `z = (y + 1) / 2 ∈ {0, 1}` (Section 2.2). -/
def reencodeLabel (y : ℤˣ) : Fin 2 :=
  if y = 1 then 1 else 0

/-- Re-encode a binary classification stream into a `{0, 1}`-labeled regression stream. -/
def reencodeStream {N : ℕ} (s : List (Fin N × ℤˣ)) : List (Fin N × Fin 2) :=
  s.map fun p ↦ (p.1, reencodeLabel p.2)

/-- The re-encoded label satisfies `(reencodeLabel y : ℝ) = ((y : ℤ) + 1) / 2`. -/
theorem reencodeLabel_val_eq (y : ℤˣ) :
    ((reencodeLabel y).val : ℝ) = (((y : ℤ) : ℝ) + 1) / 2 := by
  rcases Int.units_eq_one_or y with rfl | rfl
  · norm_num [reencodeLabel]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [reencodeLabel, ite_eq_right hne, Fin.val_zero, Nat.cast_zero, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one]
    norm_num

/-- Count of `+1` plus count of `-1` equals the length of any `List ℤˣ`. -/
theorem count_pos_add_count_neg (ls : List ℤˣ) :
    ls.count 1 + ls.count (-1) = ls.length := by
  induction ls with
  | nil => simp
  | cons y ys ih =>
    rcases Int.units_eq_one_or y with rfl | rfl
    · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
      have hne : ((1 : ℤˣ) == (-1 : ℤˣ)) = false := by decide
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
      have hne : ((-1 : ℤˣ) == (1 : ℤˣ)) = false := by decide
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

/-- Binary Gini impurity equals `2 p q / (p + q)²` (Section 2.2, L581). -/
theorem giniImpurity_eq_two_mul_div_sq (ls : List ℤˣ) :
    giniImpurity ls =
      2 * (ls.count 1 : ℝ) * (ls.count (-1) : ℝ) / ((ls.length : ℝ) ^ 2) := by
  rw [giniImpurity]
  split_ifs with h0
  · simp [h0]
  · have hlen : (ls.count 1 : ℝ) + (ls.count (-1) : ℝ) = (ls.length : ℝ) := by
      exact_mod_cast count_pos_add_count_neg ls
    have hne : (ls.length : ℝ) ≠ 0 := by exact_mod_cast h0
    field_simp [hne]
    nlinarith

/-- Helper relating filtered label counts to `posCount` and `negCount`. -/
private theorem count_filtered_eq {N : ℕ} (s : List (Fin N × ℤˣ)) (a b : ℕ) :
    let ls := (s.filter fun p ↦ decide (a ≤ p.1.val ∧ p.1.val < b)).map Prod.snd
    ls.count 1 = posCount s a b ∧ ls.count (-1) = negCount s a b ∧
      ls.length = posCount s a b + negCount s a b := by
  have h1 : ∀ l : List (Fin N × ℤˣ),
      ((l.filter fun p ↦ decide (a ≤ p.1.val ∧ p.1.val < b)).map Prod.snd).count 1 =
        posCount l a b := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [List.filter_cons, posCount_cons]
      by_cases h : a ≤ p.1.val ∧ p.1.val < b
      · rw [ite_eq_left (decide_eq_true h), List.map_cons, List.count_cons, ih]
        by_cases hy : p.2 = 1
        · have h3 : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1 := ⟨h.1, h.2, hy⟩
          rw [ite_eq_left h3, beq_iff_eq.mpr hy, ite_eq_left rfl, Nat.add_comm]
        · have h3 : ¬(a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1) := by tauto
          rw [ite_eq_right h3, beq_false_of_ne hy, ite_eq_right Bool.false_ne_true,
            Nat.zero_add, Nat.add_zero]
      · have h3 : ¬(a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1) := by tauto
        rw [ite_eq_right (by simp [h]), ite_eq_right h3, Nat.zero_add, ih]
  have h2 : ∀ l : List (Fin N × ℤˣ),
      ((l.filter fun p ↦ decide (a ≤ p.1.val ∧ p.1.val < b)).map Prod.snd).count (-1) =
        negCount l a b := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih =>
      rw [List.filter_cons, negCount_cons]
      by_cases h : a ≤ p.1.val ∧ p.1.val < b
      · rw [ite_eq_left (decide_eq_true h), List.map_cons, List.count_cons, ih]
        by_cases hy : p.2 = -1
        · have h3 : a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1 := ⟨h.1, h.2, hy⟩
          rw [ite_eq_left h3, beq_iff_eq.mpr hy, ite_eq_left rfl, Nat.add_comm]
        · have h3 : ¬(a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1) := by tauto
          rw [ite_eq_right h3, beq_false_of_ne hy, ite_eq_right Bool.false_ne_true,
            Nat.zero_add, Nat.add_zero]
      · have h3 : ¬(a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1) := by tauto
        rw [ite_eq_right (by simp [h]), ite_eq_right h3, Nat.zero_add, ih]
  refine ⟨h1 s, h2 s, ?_⟩
  rw [← h1 s, ← h2 s, count_pos_add_count_neg]

/-- Weighted Gini loss closed form `2ab / (m(a+b)) + 2cd / (m(c+d))` (Section 2.2, L584–585). -/
theorem giniLoss_eq_two_mul_frac {N : ℕ} (s : List (Fin N × ℤˣ)) (j : Fin (N + 1)) :
    giniLoss s j =
      (2 * (posCount s 0 j.val : ℝ) * (negCount s 0 j.val : ℝ)) /
        ((s.length : ℝ) * ((posCount s 0 j.val + negCount s 0 j.val : ℕ) : ℝ)) +
      (2 * (posCount s j.val N : ℝ) * (negCount s j.val N : ℝ)) /
        ((s.length : ℝ) * ((posCount s j.val N + negCount s j.val N : ℕ) : ℝ)) := by
  have hLpred : (fun p : Fin N × ℤˣ ↦ decide (p.1.val < j.val)) =
      (fun p ↦ decide (0 ≤ p.1.val ∧ p.1.val < j.val)) := by
    funext p; simp
  have hRpred : (fun p : Fin N × ℤˣ ↦ decide (j.val ≤ p.1.val)) =
      (fun p ↦ decide (j.val ≤ p.1.val ∧ p.1.val < N)) := by
    funext p; simp [p.1.isLt]
  have hL := count_filtered_eq s 0 j.val
  have hR := count_filtered_eq s j.val N
  dsimp only at hL hR
  simp only [giniLoss, hLpred, hRpred, giniImpurity_eq_two_mul_div_sq, hL.1, hL.2.1, hL.2.2,
    hR.1, hR.2.1, hR.2.2]
  congr 1
  · rcases Nat.eq_zero_or_pos (posCount s 0 j.val + negCount s 0 j.val) with h0 | hpos
    · simp [h0]
    · have hne : ((posCount s 0 j.val + negCount s 0 j.val : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast hpos.ne'
      rcases Nat.eq_zero_or_pos s.length with hm0 | hmpos
      · simp [hm0]
      · have hm : (s.length : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
        field_simp [hne, hm]
  · rcases Nat.eq_zero_or_pos (posCount s j.val N + negCount s j.val N) with h0 | hpos
    · simp [h0]
    · have hne : ((posCount s j.val N + negCount s j.val N : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast hpos.ne'
      rcases Nat.eq_zero_or_pos s.length with hm0 | hmpos
      · simp [hm0]
      · have hm : (s.length : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
        field_simp [hne, hm]

/-- Range moments of the re-encoded `{0, 1}` stream equal `posCount` and `posCount + negCount`. -/
private theorem reencode_range_stats {N : ℕ} (s : List (Fin N × ℤˣ)) (a b : ℕ) :
    let s' := liftNatStream (reencodeStream s)
    rangeCount s' a b = posCount s a b + negCount s a b ∧
    rangeFirstMoment s' a b = (posCount s a b : ℝ) ∧
    rangeSecondMoment s' a b = (posCount s a b : ℝ) := by
  induction s with
  | nil => simp [liftNatStream, reencodeStream]
  | cons p ps ih =>
    rcases ih with ⟨hc, hf, hs⟩
    dsimp only at hc hf hs ⊢
    have hmap : liftNatStream (reencodeStream (p :: ps)) =
        (p.1, ((reencodeLabel p.2).val : ℝ)) :: liftNatStream (reencodeStream ps) := rfl
    rw [hmap, rangeCount_cons, rangeFirstMoment_cons, rangeSecondMoment_cons, posCount_cons,
      negCount_cons, hc, hf, hs]
    by_cases h : a ≤ p.1.val ∧ p.1.val < b
    · rcases Int.units_eq_one_or p.2 with hp | hp
      · have hne : (1 : ℤˣ) ≠ -1 := by decide
        have hre : ((reencodeLabel p.2).val : ℝ) = 1 := by simp [reencodeLabel, hp]
        refine ⟨?_, ?_, ?_⟩
        · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, hp⟩,
            ite_eq_right (by rw [hp]; intro ⟨_, _, h1⟩; exact hne h1)]
          omega
        · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, hp⟩, hre]
          push_cast; ring
        · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2, hp⟩, hre]
          push_cast; ring
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        have hre : ((reencodeLabel p.2).val : ℝ) = 0 := by simp [reencodeLabel, hp, hne]
        refine ⟨?_, ?_, ?_⟩
        · rw [ite_eq_left h, ite_eq_right (by rw [hp]; intro ⟨_, _, h1⟩; exact hne h1),
            ite_eq_left ⟨h.1, h.2, hp⟩]
          omega
        · rw [ite_eq_left h, ite_eq_right (by rw [hp]; intro ⟨_, _, h1⟩; exact hne h1), hre]
          norm_num
        · rw [ite_eq_left h, ite_eq_right (by rw [hp]; intro ⟨_, _, h1⟩; exact hne h1), hre]
          norm_num
    · have hpos : ¬(a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = 1) := by tauto
      have hneg : ¬(a ≤ p.1.val ∧ p.1.val < b ∧ p.2 = -1) := by tauto
      refine ⟨?_, ?_, ?_⟩
      · rw [ite_eq_right h, ite_eq_right hpos, ite_eq_right hneg]
        omega
      · rw [ite_eq_right h, ite_eq_right hpos]
        norm_num
      · rw [ite_eq_right h, ite_eq_right hpos]
        norm_num

/-- Re-encoding a stream applies `reencodeLabel` pointwise. -/
theorem reencodeStream_eq_map {N : ℕ} (s : List (Fin N × ℤˣ)) :
    reencodeStream s = s.map fun p ↦ (p.1, reencodeLabel p.2) := by
  simp [reencodeStream]

@[simp] theorem reencodeLabel_one : reencodeLabel (1 : ℤˣ) = 1 := by
  simp [reencodeLabel]

@[simp] theorem reencodeLabel_neg_one : reencodeLabel (-1 : ℤˣ) = 0 := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp [reencodeLabel, hne]

/-- **Fundamental Gini–MSE Identity (arXiv:2604.20394, Section 2.2 / Appendix A)**:
Re-encoding `y_i ∈ {-1, +1}` as `z_i = (y_i + 1) / 2 ∈ {0, 1}` gives
`L_Gini(j) = 2 * L_MSE(j)` for every split `j`. -/
theorem giniLoss_eq_two_mul_regressionLoss {N : ℕ} (s : List (Fin N × ℤˣ)) (j : Fin (N + 1)) :
    giniLoss s j = 2 * regressionLoss (liftNatStream (reencodeStream s)) j := by
  have hsse_eq : ∀ a b : ℕ,
      rangeSSE (liftNatStream (reencodeStream s)) a b =
        ((posCount s a b : ℝ) * (negCount s a b : ℝ)) /
          ((posCount s a b + negCount s a b : ℕ) : ℝ) := by
    intro a b
    have ⟨hc, hf, hs⟩ := reencode_range_stats s a b
    rw [rangeSSE_eq_secondMoment_sub_sq_div, hc, hf, hs]
    split_ifs with hpos
    · have hne : (posCount s a b : ℝ) + (negCount s a b : ℝ) ≠ 0 := by
        exact_mod_cast hpos.ne'
      rw [Nat.cast_add]
      field_simp [hne]
      ring
    · have h0 : posCount s a b + negCount s a b = 0 := Nat.eq_zero_of_not_pos hpos
      simp [h0]
  rw [giniLoss_eq_two_mul_frac, regressionLoss, hsse_eq 0 j.val, hsse_eq j.val N]
  have hlen : (liftNatStream (reencodeStream s)).length = s.length := by
    simp [liftNatStream, reencodeStream]
  rw [hlen]
  ring

/-- The optimal Gini loss equals twice the optimal re-encoded regression loss (Section 2.2). -/
theorem giniOpt_eq_two_mul_regressionOpt {N : ℕ} (s : List (Fin N × ℤˣ)) :
    giniOpt s = 2 * regressionOpt (liftNatStream (reencodeStream s)) := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_regressionOpt_split (liftNatStream (reencodeStream s))
    calc giniOpt s
        ≤ giniLoss s j := giniOpt_le s j
      _ = 2 * regressionLoss (liftNatStream (reencodeStream s)) j :=
          giniLoss_eq_two_mul_regressionLoss s j
      _ = 2 * regressionOpt (liftNatStream (reencodeStream s)) := by rw [hj]
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (giniLoss s)
    rw [giniOpt, hj, giniLoss_eq_two_mul_regressionLoss]
    exact mul_le_mul_of_nonneg_left (regressionOpt_le _ j) (by norm_num)

/-- **Lemma `lem:gini-shift` (arXiv:2604.20394, Section 2.2 / Appendix A)**:
For any splits `j ≤ j'` with `ℓ = |{i : j < x_i ≤ j'}|`,
`|L_Gini(j) - L_Gini(j')| ≤ 2 * ℓ / m`. -/
theorem abs_giniLoss_sub_le {N : ℕ} (s : List (Fin N × ℤˣ))
    {j j' : Fin (N + 1)} (hjj' : j.val ≤ j'.val) :
    |giniLoss s j - giniLoss s j'| ≤
      2 * ((s.filter fun p ↦ decide (j.val ≤ p.1.val ∧ p.1.val < j'.val)).length : ℝ) /
        (s.length : ℝ) := by
  have hcomp : liftNatStream (reencodeStream s) =
      s.map fun p ↦ (p.1, ((reencodeLabel p.2).val : ℝ)) := by
    simp [liftNatStream, reencodeStream, List.map_map, Function.comp_def]
  have hy : ∀ p ∈ liftNatStream (reencodeStream s), (0 : ℝ) ≤ p.2 ∧ p.2 ≤ 1 := by
    intro p hp
    rw [hcomp, List.mem_map] at hp
    rcases hp with ⟨⟨x, y⟩, _, rfl⟩
    dsimp only
    have hle : (reencodeLabel y).val ≤ 1 := Nat.le_of_lt_succ (reencodeLabel y).isLt
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hle⟩
  have hshift := abs_regressionLoss_sub_le (M := 1) zero_le_one
    (liftNatStream (reencodeStream s)) hy hjj'
  have hcnt : rangeCount (liftNatStream (reencodeStream s)) j.val j'.val =
      (s.filter fun p ↦ decide (j.val ≤ p.1.val ∧ p.1.val < j'.val)).length := by
    rw [hcomp]
    exact rangeCount_map_snd s (fun y ↦ ((reencodeLabel y).val : ℝ)) j.val j'.val
  have hlen : (liftNatStream (reencodeStream s)).length = s.length := by
    simp [liftNatStream, reencodeStream]
  rw [giniLoss_eq_two_mul_regressionLoss s j, giniLoss_eq_two_mul_regressionLoss s j',
    ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm]
  rw [hcnt, hlen, one_pow, mul_one] at hshift
  set c : ℝ := ((s.filter fun p ↦ decide (j.val ≤ p.1.val ∧ p.1.val < j'.val)).length : ℝ)
  linarith [mul_le_mul_of_nonneg_left hshift (by norm_num : (0 : ℝ) ≤ 2),
    mul_div_assoc (2 : ℝ) c (s.length : ℝ)]

end Papers.arxiv_2604_20394
