module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balagopal Komarath, Harshil Mittal, and
   Jayalal Sarma, "VP, VNP and Algebraic Branching Programs over Min-Plus Semirings",
   lipics-icalp-2026-132, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.132. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_132.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# Non-Universality of Width-2 ABPs over Min-Plus Semirings (`§4`)

This module formalizes **Theorem 3** and **Lemma 1** of `lipics-icalp-2026-132` over min-plus
semirings `MinTropical (WithTop R)` (specializing to `R = MinPlusReal` and `R⁺ = MinPlusNNReal`).

Specifically, no weakest width-2 ABP over `MinPlusReal` or `MinPlusNNReal` can functionally
compute the 6-variable polynomial `(x₁ ⊗ y₁) ⊕ (x₂ ⊗ y₂) ⊕ (x₃ ⊗ y₃)`.

## Main definitions

* `xVar`, `yVar`: the 6 variable indices (`x₁, y₁, x₂, y₂, x₃, y₃`).
* `targetMatchingPoly`: the polynomial `(x₁ * y₁) + (x₂ * y₂) + (x₃ * y₃)`.
* `ABPPath`: a source-to-sink path of vertex choices in a `WeakestABP`.
* `pathWeight`, `pathConst`, `pathVarCount`: weight, constant factor, and variable counts.

## Main results

* `targetMatchingPoly_exists_path`: **Lemma 1** — for each `i ∈ {0, 1, 2}`, any ABP
  computing `targetMatchingPoly` has a finite-weight source-to-sink path containing `x_i` once,
  `y_i` once, and none of the other four variables.
* `no_width2_abp_matching_real`: **Theorem 3** over `R` (`MinPlusReal`).
* `no_width2_abp_matching_nnreal`: **Theorem 3** over `R⁺` (`MinPlusNNReal`).
-/

public section

namespace Papers.lipics_icalp_2026_132

open MvPolynomial

/-! ### Target polynomial `(x₁ ⊗ y₁) ⊕ (x₂ ⊗ y₂) ⊕ (x₃ ⊗ y₃)` -/

/-- Variable index `x_i` (`i ∈ Fin 3`) in `Fin 6`: `0 ↦ 0, 1 ↦ 2, 2 ↦ 4`. -/
@[expose] def xVar (i : Fin 3) : Fin 6 := ⟨2 * i.val, by omega⟩

/-- Variable index `y_i` (`i ∈ Fin 3`) in `Fin 6`: `0 ↦ 1, 1 ↦ 3, 2 ↦ 5`. -/
@[expose] def yVar (i : Fin 3) : Fin 6 := ⟨2 * i.val + 1, by omega⟩

theorem xVar_injective : Function.Injective xVar := by
  intro i j h
  ext
  have : 2 * i.val = 2 * j.val := Fin.val_eq_of_eq h
  omega

theorem yVar_injective : Function.Injective yVar := by
  intro i j h
  ext
  have : 2 * i.val + 1 = 2 * j.val + 1 := Fin.val_eq_of_eq h
  omega

theorem xVar_ne_yVar (i j : Fin 3) : xVar i ≠ yVar j := by
  intro h
  have : 2 * i.val = 2 * j.val + 1 := Fin.val_eq_of_eq h
  omega

/-- The target polynomial `(x₁ ⊗ y₁) ⊕ (x₂ ⊗ y₂) ⊕ (x₃ ⊗ y₃)`. -/
@[expose] noncomputable def targetMatchingPoly (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 6) K :=
  X (xVar 0) * X (yVar 0) + X (xVar 1) * X (yVar 1) + X (xVar 2) * X (yVar 2)

@[simp] theorem eval_targetMatchingPoly {K : Type*} [CommSemiring K] (v : Fin 6 → K) :
    MvPolynomial.eval v (targetMatchingPoly K) =
      v (xVar 0) * v (yVar 0) + v (xVar 1) * v (yVar 1) + v (xVar 2) * v (yVar 2) := by
  simp [targetMatchingPoly]

theorem eval_targetMatchingPoly_eq_sum {K : Type*} [CommSemiring K] (v : Fin 6 → K) :
    MvPolynomial.eval v (targetMatchingPoly K) =
      ∑ i : Fin 3, v (xVar i) * v (yVar i) := by
  simp [Fin.sum_univ_three, add_assoc]

/-! ### Path abstractions and weight characterizations -/

/-- A source-to-sink path in a weakest ABP `Γ`. -/
@[expose] def ABPPath {K : Type*} {n w : ℕ} (Γ : WeakestABP K n w) : Type :=
  {p : Fin (Γ.layers + 1) → Fin w // p 0 = Γ.src ∧ p (Fin.last Γ.layers) = Γ.snk}

/-- Weight (product of edge labels) of path `p` at `x`. -/
def pathWeight {K : Type*} [CommSemiring K] {n w : ℕ} (Γ : WeakestABP K n w)
    (p : Fin (Γ.layers + 1) → Fin w) (x : Fin n → K) : K :=
  ∏ k : Fin Γ.layers, (Γ.edge k (p k.castSucc) (p k.succ)).eval x

/-- Number of edges in path `p` labelled by variable `v`. -/
noncomputable def pathVarCount {K : Type*} {n w : ℕ} (Γ : WeakestABP K n w)
    (p : Fin (Γ.layers + 1) → Fin w) (v : Fin n) : ℕ := by
  classical
  exact ∑ k : Fin Γ.layers, if Γ.edge k (p k.castSucc) (p k.succ) = .var v then 1 else 0

/-- Constant factor (product of constant edge labels) along path `p`. -/
def pathConst {K : Type*} [CommSemiring K] {n w : ℕ} (Γ : WeakestABP K n w)
    (p : Fin (Γ.layers + 1) → Fin w) : K :=
  ∏ k : Fin Γ.layers, match Γ.edge k (p k.castSucc) (p k.succ) with
    | .const c => c
    | .var _ => 1

/-- Weight of a subpath over layers `k ∈ [a, b)` (for `a ≤ b ≤ Γ.layers`). -/
def subpathWeight {K : Type*} [CommSemiring K] {n w : ℕ} (Γ : WeakestABP K n w)
    (p : Fin (Γ.layers + 1) → Fin w) (x : Fin n → K) (a b : ℕ) : K :=
  ∏ k : Fin Γ.layers, if a ≤ k.val ∧ k.val < b then
    (Γ.edge k (p k.castSucc) (p k.succ)).eval x else 1

/-- Constant factor of a subpath over layers `k ∈ [a, b)`. -/
def subpathConst {K : Type*} [CommSemiring K] {n w : ℕ} (Γ : WeakestABP K n w)
    (p : Fin (Γ.layers + 1) → Fin w) (a b : ℕ) : K :=
  ∏ k : Fin Γ.layers, if a ≤ k.val ∧ k.val < b then
    (match Γ.edge k (p k.castSucc) (p k.succ) with | .const c => c | .var _ => 1) else 1

/-- Variable count in a subpath over layers `k ∈ [a, b)`. -/
noncomputable def subpathVarCount {K : Type*} {n w : ℕ} (Γ : WeakestABP K n w)
    (p : Fin (Γ.layers + 1) → Fin w) (a b : ℕ) (v : Fin n) : ℕ := by
  classical
  exact ∑ k : Fin Γ.layers, if a ≤ k.val ∧ k.val < b then
    (if Γ.edge k (p k.castSucc) (p k.succ) = .var v then 1 else 0) else 0

theorem pathWeight_eq_const_mul_prod_vars {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (p : Fin (Γ.layers + 1) → Fin w) (x : Fin n → K) :
    pathWeight Γ p x =
      pathConst Γ p * ∏ v : Fin n, x v ^ pathVarCount Γ p v := by
  classical
  unfold pathWeight pathConst pathVarCount
  have h1 : ∀ k : Fin Γ.layers,
      (Γ.edge k (p k.castSucc) (p k.succ)).eval x =
        (match Γ.edge k (p k.castSucc) (p k.succ) with | .const c => c | .var _ => 1) *
          ∏ v : Fin n, x v ^ (if Γ.edge k (p k.castSucc) (p k.succ) = .var v then 1 else 0) := by
    intro k
    cases h : Γ.edge k (p k.castSucc) (p k.succ) with
    | const c => simp
    | var u =>
      simp only [WeakestLabel.eval_var, one_mul, WeakestLabel.var.injEq]
      rw [Finset.prod_eq_single u]
      · simp
      · intro v _ hv
        simp [hv.symm]
      · simp
  simp_rw [h1, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]

theorem subpathWeight_eq_const_mul_prod_vars {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (p : Fin (Γ.layers + 1) → Fin w) (x : Fin n → K) (a b : ℕ) :
    subpathWeight Γ p x a b =
      subpathConst Γ p a b * ∏ v : Fin n, x v ^ subpathVarCount Γ p a b v := by
  classical
  unfold subpathWeight subpathConst subpathVarCount
  have h1 : ∀ k : Fin Γ.layers,
      (if a ≤ k.val ∧ k.val < b then (Γ.edge k (p k.castSucc) (p k.succ)).eval x else 1) =
        (if a ≤ k.val ∧ k.val < b then
          (match Γ.edge k (p k.castSucc) (p k.succ) with | .const c => c | .var _ => 1) else 1) *
          ∏ v : Fin n, x v ^ (if a ≤ k.val ∧ k.val < b then
            (if Γ.edge k (p k.castSucc) (p k.succ) = .var v then 1 else 0) else 0) := by
    intro k
    split_ifs with hk
    · cases h : Γ.edge k (p k.castSucc) (p k.succ) with
      | const c => simp
      | var u =>
        simp only [WeakestLabel.eval_var, one_mul, WeakestLabel.var.injEq]
        rw [Finset.prod_eq_single u]
        · simp
        · intro v _ hv
          simp [hv.symm]
        · simp
    · simp
  simp_rw [h1, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]

/-- Splicing `p₁` up to layer `m` with `p₂` from layer `m` when `p₁ m = p₂ m`. -/
def splicePath {L w : ℕ} (p₁ p₂ : Fin (L + 1) → Fin w) (m : Fin (L + 1)) :
    Fin (L + 1) → Fin w :=
  fun i => if i.val ≤ m.val then p₁ i else p₂ i

theorem splicePath_zero {L w : ℕ} (p₁ p₂ : Fin (L + 1) → Fin w) (m : Fin (L + 1)) :
    splicePath p₁ p₂ m 0 = p₁ 0 := by
  simp [splicePath]

theorem splicePath_last {L w : ℕ} (p₁ p₂ : Fin (L + 1) → Fin w) (m : Fin (L + 1))
    (hm : p₁ m = p₂ m) :
    splicePath p₁ p₂ m (Fin.last L) = p₂ (Fin.last L) := by
  simp only [splicePath, Fin.val_last]
  split_ifs with h
  · have hm' : Fin.last L = m := Fin.ext (Nat.le_antisymm h (Nat.le_of_lt_succ m.isLt))
    rw [hm', hm]
  · rfl

private theorem splicePath_edge_lt {K : Type*} {n w : ℕ}
    (Γ : WeakestABP K n w) (p₁ p₂ : Fin (Γ.layers + 1) → Fin w) (m : Fin (Γ.layers + 1))
    (k : Fin Γ.layers) (hlt : k.val < m.val) :
    Γ.edge k (splicePath p₁ p₂ m k.castSucc) (splicePath p₁ p₂ m k.succ) =
      Γ.edge k (p₁ k.castSucc) (p₁ k.succ) := by
  have h1 : k.castSucc.val ≤ m.val := by simp only [Fin.val_castSucc]; omega
  have h2 : k.succ.val ≤ m.val := by simp only [Fin.val_succ]; omega
  simp only [splicePath, h1, h2, ↓reduceIte]

private theorem splicePath_edge_ge {K : Type*} {n w : ℕ}
    (Γ : WeakestABP K n w) (p₁ p₂ : Fin (Γ.layers + 1) → Fin w) (m : Fin (Γ.layers + 1))
    (hm : p₁ m = p₂ m) (k : Fin Γ.layers) (hge : m.val ≤ k.val) :
    Γ.edge k (splicePath p₁ p₂ m k.castSucc) (splicePath p₁ p₂ m k.succ) =
      Γ.edge k (p₂ k.castSucc) (p₂ k.succ) := by
  rcases eq_or_lt_of_le hge with heq | hgt
  · have h1 : m.val ≤ m.val := le_rfl
    have h2 : ¬ k.succ.val ≤ m.val := by simp only [Fin.val_succ]; omega
    have hk_eq : k.castSucc = m := Fin.ext heq.symm
    simp only [splicePath, hk_eq, h1, h2, ↓reduceIte, hm]
  · have h1 : ¬ k.castSucc.val ≤ m.val := by simp only [Fin.val_castSucc]; omega
    have h2 : ¬ k.succ.val ≤ m.val := by simp only [Fin.val_succ]; omega
    simp only [splicePath, h1, h2, ↓reduceIte]

theorem pathWeight_splicePath {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (p₁ p₂ : Fin (Γ.layers + 1) → Fin w) (m : Fin (Γ.layers + 1))
    (hm : p₁ m = p₂ m) (x : Fin n → K) :
    pathWeight Γ (splicePath p₁ p₂ m) x =
      subpathWeight Γ p₁ x 0 m.val * subpathWeight Γ p₂ x m.val Γ.layers := by
  unfold pathWeight subpathWeight
  have hsplit : ∀ k : Fin Γ.layers,
      (Γ.edge k (splicePath p₁ p₂ m k.castSucc) (splicePath p₁ p₂ m k.succ)).eval x =
        (if 0 ≤ k.val ∧ k.val < m.val then
          (Γ.edge k (p₁ k.castSucc) (p₁ k.succ)).eval x else 1) *
        (if m.val ≤ k.val ∧ k.val < Γ.layers then
          (Γ.edge k (p₂ k.castSucc) (p₂ k.succ)).eval x else 1) := by
    intro k
    by_cases hlt : k.val < m.val
    · rw [splicePath_edge_lt Γ p₁ p₂ m k hlt]
      simp [hlt, not_le.mpr hlt]
    · have hmle : m.val ≤ k.val := Nat.le_of_not_lt hlt
      rw [splicePath_edge_ge Γ p₁ p₂ m hm k hmle]
      simp [hlt, hmle, k.isLt]
  simp_rw [hsplit, Finset.prod_mul_distrib]

theorem subpathVarCount_splicePath {K : Type*} {n w : ℕ}
    (Γ : WeakestABP K n w) (p₁ p₂ : Fin (Γ.layers + 1) → Fin w) (m : Fin (Γ.layers + 1))
    (hm : p₁ m = p₂ m) (v : Fin n) :
    pathVarCount Γ (splicePath p₁ p₂ m) v =
      subpathVarCount Γ p₁ 0 m.val v + subpathVarCount Γ p₂ m.val Γ.layers v := by
  classical
  unfold pathVarCount subpathVarCount
  have hsplit : ∀ k : Fin Γ.layers,
      (if Γ.edge k (splicePath p₁ p₂ m k.castSucc) (splicePath p₁ p₂ m k.succ) = .var v
        then 1 else 0) =
      (if 0 ≤ k.val ∧ k.val < m.val then
        (if Γ.edge k (p₁ k.castSucc) (p₁ k.succ) = .var v then 1 else 0) else 0) +
      (if m.val ≤ k.val ∧ k.val < Γ.layers then
        (if Γ.edge k (p₂ k.castSucc) (p₂ k.succ) = .var v then 1 else 0) else 0) := by
    intro k
    by_cases hlt : k.val < m.val
    · rw [splicePath_edge_lt Γ p₁ p₂ m k hlt]
      simp [hlt, not_le.mpr hlt]
    · have hmle : m.val ≤ k.val := Nat.le_of_not_lt hlt
      rw [splicePath_edge_ge Γ p₁ p₂ m hm k hmle]
      simp [hlt, hmle, k.isLt]
  simp_rw [hsplit, Finset.sum_add_distrib]

theorem subpathConst_splicePath {K : Type*} [CommSemiring K] {n w : ℕ}
    (Γ : WeakestABP K n w) (p₁ p₂ : Fin (Γ.layers + 1) → Fin w) (m : Fin (Γ.layers + 1))
    (hm : p₁ m = p₂ m) :
    pathConst Γ (splicePath p₁ p₂ m) =
      subpathConst Γ p₁ 0 m.val * subpathConst Γ p₂ m.val Γ.layers := by
  unfold pathConst subpathConst
  have hsplit : ∀ k : Fin Γ.layers,
      (match Γ.edge k (splicePath p₁ p₂ m k.castSucc) (splicePath p₁ p₂ m k.succ) with
        | .const c => c | .var _ => 1) =
      (if 0 ≤ k.val ∧ k.val < m.val then
        (match Γ.edge k (p₁ k.castSucc) (p₁ k.succ) with | .const c => c | .var _ => 1)
        else 1) *
      (if m.val ≤ k.val ∧ k.val < Γ.layers then
        (match Γ.edge k (p₂ k.castSucc) (p₂ k.succ) with | .const c => c | .var _ => 1)
        else 1) := by
    intro k
    by_cases hlt : k.val < m.val
    · rw [splicePath_edge_lt Γ p₁ p₂ m k hlt]
      simp [hlt, not_le.mpr hlt]
    · have hmle : m.val ≤ k.val := Nat.le_of_not_lt hlt
      rw [splicePath_edge_ge Γ p₁ p₂ m hm k hmle]
      simp [hlt, hmle, k.isLt]
  simp_rw [hsplit, Finset.prod_mul_distrib]

theorem subpathVarCount_split {K : Type*} {n w : ℕ}
    (Γ : WeakestABP K n w) (p : Fin (Γ.layers + 1) → Fin w) (m : ℕ) (v : Fin n) :
    subpathVarCount Γ p 0 m v + subpathVarCount Γ p m Γ.layers v = pathVarCount Γ p v := by
  classical
  unfold subpathVarCount pathVarCount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hlt : k.val < m
  · simp [hlt, not_le.mpr hlt]
  · have hmle : m ≤ k.val := Nat.le_of_not_lt hlt
    simp [hlt, hmle, k.isLt]

theorem subpathVarCount_le_pathVarCount {K : Type*} {n w : ℕ}
    (Γ : WeakestABP K n w) (p : Fin (Γ.layers + 1) → Fin w) (a b : ℕ) (v : Fin n) :
    subpathVarCount Γ p a b v ≤ pathVarCount Γ p v := by
  classical
  unfold subpathVarCount pathVarCount
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs <;> omega

theorem exists_layer_of_pathVarCount_pos {K : Type*} {n w : ℕ}
    (Γ : WeakestABP K n w) (p : Fin (Γ.layers + 1) → Fin w) {v : Fin n}
    (hv : 0 < pathVarCount Γ p v) :
    ∃ k : Fin Γ.layers, Γ.edge k (p k.castSucc) (p k.succ) = .var v := by
  classical
  by_contra hnone
  push Not at hnone
  have h0 : pathVarCount Γ p v = 0 := by
    unfold pathVarCount
    exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr (fun h => absurd h (hnone k))
  omega

theorem edge_var_eq_subpathVarCount_ge_one {K : Type*} {n w : ℕ}
    (Γ : WeakestABP K n w) (p : Fin (Γ.layers + 1) → Fin w) {k : Fin Γ.layers} {v : Fin n}
    (hk : Γ.edge k (p k.castSucc) (p k.succ) = .var v) {a b : ℕ} (ha : a ≤ k.val)
    (hb : k.val < b) : 1 ≤ subpathVarCount Γ p a b v := by
  classical
  unfold subpathVarCount
  let f : Fin Γ.layers → ℕ := fun j =>
    if a ≤ j.val ∧ j.val < b then
      (if Γ.edge j (p j.castSucc) (p j.succ) = .var v then 1 else 0) else 0
  change 1 ≤ ∑ j : Fin Γ.layers, f j
  have hfk : f k = 1 := by simp [f, ha, hb, hk]
  calc 1 = f k := hfk.symm
    _ ≤ ∑ j : Fin Γ.layers, f j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

/-! ### Tropical minimum attainment and Lemma 1 -/

/-- In `MinTropical R`, a finite sum over a nonempty `Finset` attains its value at some
element. -/
theorem exists_mem_finset_sum_eq {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → MinTropical R) :
    ∃ i ∈ s, ∑ j ∈ s, f j = f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨a, Finset.mem_singleton_self a, by simp⟩
    · obtain ⟨b, hb, hsum⟩ := ih hs'
      rw [hsum]
      rcases le_total (f a) (f b) with h | h
      · exact ⟨a, Finset.mem_insert_self a s, MinTropical.add_eq_left h⟩
      · exact ⟨b, Finset.mem_insert_of_mem hb, MinTropical.add_eq_right h⟩

/-- In `MinTropical R`, any member of a finite sum bounds the sum from above. -/
theorem minTropical_finset_sum_le {R : Type*} [LinearOrderedAddCommMonoidWithTop R] {ι : Type*}
    (s : Finset ι) (f : ι → MinTropical R) {i : ι} (hi : i ∈ s) :
    ∑ j ∈ s, f j ≤ f i := by
  classical
  rw [← Finset.add_sum_erase s f hi]
  exact min_le_left _ _

/-- Every path in a weakest ABP over `MinTropical (WithTop R)` whose constant factor is `0` (`∞`)
contributes `0` (`∞`) everywhere. If `pathConst Γ p ≠ 0`, every edge constant along `p` is `< ⊤`. -/
theorem pathConst_ne_zero_iff {R : Type*} [AddCancelCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n w : ℕ} (Γ : WeakestABP (MinTropical (WithTop R)) n w)
    (p : Fin (Γ.layers + 1) → Fin w) :
    pathConst Γ p ≠ 0 ↔
      ∀ k : Fin Γ.layers, Γ.edge k (p k.castSucc) (p k.succ) ≠ .const 0 := by
  classical
  unfold pathConst
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h k hk
    have := h k (Finset.mem_univ k)
    rw [hk] at this
    exact this rfl
  · intro h k _
    cases hk : Γ.edge k (p k.castSucc) (p k.succ) with
    | const c =>
      intro hc
      subst hc
      exact h k hk
    | var _ => exact one_ne_zero

theorem subpathConst_ne_zero_of_pathConst {R : Type*} [AddCancelCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n w : ℕ} (Γ : WeakestABP (MinTropical (WithTop R)) n w)
    (p : Fin (Γ.layers + 1) → Fin w) (hp : pathConst Γ p ≠ 0) (a b : ℕ) :
    subpathConst Γ p a b ≠ 0 := by
  classical
  unfold subpathConst
  rw [Finset.prod_ne_zero_iff]
  intro k _
  split_ifs
  · have h := (pathConst_ne_zero_iff Γ p).mp hp k
    cases hk : Γ.edge k (p k.castSucc) (p k.succ) with
    | const c => intro hc; subst hc; exact h hk
    | var _ => exact one_ne_zero
  · exact one_ne_zero

/-- Any element `x : MinTropical (WithTop R)` with `x ≠ 0` (i.e. `x ≠ ∞`) is
`MinTropical.trop (r : WithTop R)` for some `r : R`. -/
theorem eq_trop_coe_of_ne_zero {R : Type*} {x : MinTropical (WithTop R)}
    (hx : x ≠ 0) : ∃ r : R, x = MinTropical.trop (r : WithTop R) := by
  have hx' : x.untrop ≠ ⊤ := fun h => hx (MinTropical.untrop_injective h)
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hx'
  exact ⟨r, MinTropical.untrop_injective hr.symm⟩

/-- Any element `x : MinTropical (WithTop R)` with `x ≠ 0` unwraps cleanly when coerced. -/
theorem pow_trop_coe {R : Type*} [AddCancelCommMonoid R]
    (r : R) (k : ℕ) :
    (MinTropical.trop (r : WithTop R)) ^ k = MinTropical.trop ((k • r : R) : WithTop R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    apply MinTropical.untrop_injective
    simp only [MinTropical.untrop_mul, MinTropical.untrop_trop, ← WithTop.coe_add, succ_nsmul]

theorem prod_pow_trop_coe {R : Type*} [AddCancelCommMonoid R]
    {ι : Type*} (s : Finset ι) (w : ι → R) (c : ι → ℕ) :
    ∏ v ∈ s, (MinTropical.trop (w v : WithTop R)) ^ c v =
      MinTropical.trop ((∑ v ∈ s, c v • w v : R) : WithTop R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_trop_coe]
    apply MinTropical.untrop_injective
    simp only [MinTropical.untrop_mul, MinTropical.untrop_trop, ← WithTop.coe_add]

/-- If `p₁` and `p₂` are spliced at layer `m`, and both have non-zero constant factor, then the
spliced path also has non-zero constant factor. -/
theorem pathConst_splicePath_ne_zero {R : Type*} [AddCancelCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n w : ℕ} (Γ : WeakestABP (MinTropical (WithTop R)) n w)
    (p₁ p₂ : Fin (Γ.layers + 1) → Fin w) (m : Fin (Γ.layers + 1)) (hm : p₁ m = p₂ m)
    (hp₁ : pathConst Γ p₁ ≠ 0) (hp₂ : pathConst Γ p₂ ≠ 0) :
    pathConst Γ (splicePath p₁ p₂ m) ≠ 0 := by
  rw [subpathConst_splicePath Γ p₁ p₂ m hm]
  exact mul_ne_zero (subpathConst_ne_zero_of_pathConst Γ p₁ hp₁ 0 m.val)
    (subpathConst_ne_zero_of_pathConst Γ p₂ hp₂ m.val Γ.layers)

theorem one_le_pathConst_of_computesFun {R : Type*} [AddCancelCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] {w : ℕ} (Γ : WeakestABP (MinTropical (WithTop R)) 6 w)
    (hΓ : Γ.ComputesFun (targetMatchingPoly (MinTropical (WithTop R))))
    (p : Fin (Γ.layers + 1) → Fin w) (hp : p 0 = Γ.src ∧ p (Fin.last Γ.layers) = Γ.snk) :
    (1 : MinTropical (WithTop R)) ≤ pathConst Γ p := by
  classical
  have hev : Γ.eval (fun _ => 1) =
      MvPolynomial.eval (fun _ => 1) (targetMatchingPoly (MinTropical (WithTop R))) :=
    hΓ (fun _ => 1)
  have htarget : MvPolynomial.eval (fun _ => (1 : MinTropical (WithTop R)))
      (targetMatchingPoly (MinTropical (WithTop R))) = 1 := by
    simp [targetMatchingPoly, MinTropical.add_eq_left (le_refl (1 : MinTropical (WithTop R)))]
  have hle : Γ.eval (fun _ => 1) ≤ pathWeight Γ p (fun _ => 1) := by
    rw [WeakestABP.eval_eq_sum_paths]
    exact minTropical_finset_sum_le Finset.univ
      (fun q : {p : Fin (Γ.layers + 1) → Fin w // p 0 = Γ.src ∧ p (Fin.last Γ.layers) = Γ.snk} =>
        pathWeight Γ q.1 (fun _ => 1))
      (Finset.mem_univ ⟨p, hp⟩)
  have hpw : pathWeight Γ p (fun _ => 1) = pathConst Γ p := by
    rw [pathWeight_eq_const_mul_prod_vars]
    simp
  rw [hev, htarget, hpw] at hle
  exact hle

/-- **Lemma 1** (`lipics-icalp-2026-132`, `§4`): over `MinTropical (WithTop R)` (where small
strictly positive `δ` avoiding finite sets of positive constants exist), if a weakest ABP `Γ`
functionally computes `(x₁ ⊗ y₁) ⊕ (x₂ ⊗ y₂) ⊕ (x₃ ⊗ y₃)`, then for each `i ∈ Fin 3` there
exists an `s`-`t` path `p` in `Γ` with `pathConst Γ p = 1` (`0` in `R`), one edge labelled `x_i`,
one edge labelled `y_i`, and zero edges labelled by the remaining four variables. -/
theorem targetMatchingPoly_exists_path {R : Type*} [AddCancelCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R]
    (hsmall : ∀ S : Finset R, (∀ s ∈ S, (0 : R) < s) →
      ∃ δ : R, 0 < δ ∧ ∀ s ∈ S, (10 : ℕ) • δ < s)
    {w : ℕ} (Γ : WeakestABP (MinTropical (WithTop R)) 6 w)
    (hΓ : Γ.ComputesFun (targetMatchingPoly (MinTropical (WithTop R)))) (i : Fin 3) :
    ∃ p : ABPPath Γ, pathConst Γ p.1 = 1 ∧
      pathVarCount Γ p.1 (xVar i) = 1 ∧ pathVarCount Γ p.1 (yVar i) = 1 ∧
      ∀ v : Fin 6, v ≠ xVar i → v ≠ yVar i → pathVarCount Γ p.1 v = 0 := by
  classical
  let extractPos : {p : Fin (Γ.layers + 1) → Fin w //
      p 0 = Γ.src ∧ p (Fin.last Γ.layers) = Γ.snk} → R := fun q =>
    match (pathConst Γ q.1).untrop with
    | ⊤ => 0
    | (c : R) => c
  let S : Finset R := (Finset.univ.image extractPos).filter (0 < ·)
  obtain ⟨δ, hδpos, hδsmall⟩ := hsmall S (fun s hs => (Finset.mem_filter.mp hs).2)
  let weightFun : Fin 6 → R := fun v =>
    if v = xVar i then (4 : ℕ) • δ else if v = yVar i then (5 : ℕ) • δ else (10 : ℕ) • δ
  let x : Fin 6 → MinTropical (WithTop R) := fun v => MinTropical.trop (weightFun v : WithTop R)
  have hwx : weightFun (xVar i) = (4 : ℕ) • δ := ite_eq_left_iff.mpr (fun h => absurd rfl h)
  have hwy : weightFun (yVar i) = (5 : ℕ) • δ := by
    simp only [weightFun, (xVar_ne_yVar i i).symm, ↓reduceIte]
  have hwother : ∀ v : Fin 6, v ≠ xVar i → v ≠ yVar i → weightFun v = (10 : ℕ) • δ := by
    intro v hvx hvy
    simp [weightFun, hvx, hvy]
  have heval_target : MvPolynomial.eval x (targetMatchingPoly (MinTropical (WithTop R))) =
      MinTropical.trop (((9 : ℕ) • δ : R) : WithTop R) := by
    rw [eval_targetMatchingPoly_eq_sum]
    have hterm_i : x (xVar i) * x (yVar i) = MinTropical.trop (((9 : ℕ) • δ : R) : WithTop R) := by
      apply MinTropical.untrop_injective
      simp only [x, hwx, hwy, MinTropical.untrop_mul, MinTropical.untrop_trop, ← WithTop.coe_add,
        ← add_nsmul]
    have hle_j : ∀ j : Fin 3, x (xVar i) * x (yVar i) ≤ x (xVar j) * x (yVar j) := by
      intro j
      by_cases hji : j = i
      · subst hji; exact le_rfl
      · have hxj : xVar j ≠ xVar i := fun h => hji (xVar_injective h)
        have hxj' : xVar j ≠ yVar i := xVar_ne_yVar j i
        have hyj : yVar j ≠ xVar i := (xVar_ne_yVar i j).symm
        have hyj' : yVar j ≠ yVar i := fun h => hji (yVar_injective h)
        have hwxj : weightFun (xVar j) = (10 : ℕ) • δ := hwother _ hxj hxj'
        have hwyj : weightFun (yVar j) = (10 : ℕ) • δ := hwother _ hyj hyj'
        rw [hterm_i]
        apply MinTropical.untrop_le_iff.mp
        simp only [x, hwxj, hwyj, MinTropical.untrop_mul, MinTropical.untrop_trop,
          ← WithTop.coe_add, ← add_nsmul, WithTop.coe_le_coe]
        exact nsmul_le_nsmul_left hδpos.le (by omega)
    have hsum_ge : x (xVar i) * x (yVar i) ≤ ∑ j : Fin 3, x (xVar j) * x (yVar j) := by
      have h3 : ∑ j : Fin 3, x (xVar j) * x (yVar j) =
          (x (xVar 0) * x (yVar 0)) + (x (xVar 1) * x (yVar 1)) + (x (xVar 2) * x (yVar 2)) := by
        simp [Fin.sum_univ_three, add_assoc]
      change x (xVar i) * x (yVar i) ≤ ∑ j : Fin 3, x (xVar j) * x (yVar j)
      rw [h3]
      change x (xVar i) * x (yVar i) ≤
        min (min (x (xVar 0) * x (yVar 0)) (x (xVar 1) * x (yVar 1))) (x (xVar 2) * x (yVar 2))
      exact le_min (le_min (hle_j 0) (hle_j 1)) (hle_j 2)
    have hsum_le : ∑ j : Fin 3, x (xVar j) * x (yVar j) ≤ x (xVar i) * x (yVar i) :=
      minTropical_finset_sum_le Finset.univ (fun j => x (xVar j) * x (yVar j)) (Finset.mem_univ i)
    exact le_antisymm (hsum_le.trans_eq hterm_i) (hterm_i.symm.trans_le hsum_ge)
  have hev_Γ : ∑ q : {p : Fin (Γ.layers + 1) → Fin w //
      p 0 = Γ.src ∧ p (Fin.last Γ.layers) = Γ.snk}, pathWeight Γ q.1 x =
      MinTropical.trop (((9 : ℕ) • δ : R) : WithTop R) := by
    change ∑ q : {p : Fin (Γ.layers + 1) → Fin w //
        p 0 = Γ.src ∧ p (Fin.last Γ.layers) = Γ.snk},
        ∏ k : Fin Γ.layers, (Γ.edge k (q.1 k.castSucc) (q.1 k.succ)).eval x =
      MinTropical.trop (((9 : ℕ) • δ : R) : WithTop R)
    rw [← WeakestABP.eval_eq_sum_paths Γ x, hΓ x, heval_target]
  have hne : (Finset.univ : Finset {p : Fin (Γ.layers + 1) → Fin w //
      p 0 = Γ.src ∧ p (Fin.last Γ.layers) = Γ.snk}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.sum_empty] at hev_Γ
    exact MinTropical.zero_ne_trop_coe _ hev_Γ
  obtain ⟨p, _, hp_eq⟩ := exists_mem_finset_sum_eq
    (Finset.univ : Finset {p : Fin (Γ.layers + 1) → Fin w //
      p 0 = Γ.src ∧ p (Fin.last Γ.layers) = Γ.snk}) hne (fun q => pathWeight Γ q.1 x)
  rw [hev_Γ] at hp_eq
  have hpw_ne0 : pathWeight Γ p.1 x ≠ 0 := by
    rw [← hp_eq]
    exact MinTropical.trop_coe_ne_zero _
  have hc_ne0 : pathConst Γ p.1 ≠ 0 := by
    rw [pathWeight_eq_const_mul_prod_vars] at hpw_ne0
    exact left_ne_zero_of_mul hpw_ne0
  have h1c : (1 : MinTropical (WithTop R)) ≤ pathConst Γ p.1 :=
    one_le_pathConst_of_computesFun Γ hΓ p.1 p.2
  obtain ⟨c, hc_eq⟩ := eq_trop_coe_of_ne_zero hc_ne0
  have hc_nonneg : (0 : R) ≤ c := by
    have h1' : (1 : MinTropical (WithTop R)) ≤ MinTropical.trop (c : WithTop R) := hc_eq ▸ h1c
    exact WithTop.coe_le_coe.mp h1'
  have hsum_val : c + ∑ v : Fin 6, pathVarCount Γ p.1 v • weightFun v = (9 : ℕ) • δ := by
    have heq' : MinTropical.trop (c : WithTop R) *
        MinTropical.trop ((∑ v : Fin 6, pathVarCount Γ p.1 v • weightFun v : R) : WithTop R) =
        MinTropical.trop (((9 : ℕ) • δ : R) : WithTop R) := by
      rw [← hc_eq, ← prod_pow_trop_coe, ← pathWeight_eq_const_mul_prod_vars]
      exact hp_eq.symm
    have heq'' := MinTropical.untrop_injective.eq_iff.mpr heq'
    simp only [MinTropical.untrop_mul, MinTropical.untrop_trop, ← WithTop.coe_add,
      WithTop.coe_inj] at heq''
    exact heq''
  have hw_nonneg : ∀ v : Fin 6, (0 : R) ≤ pathVarCount Γ p.1 v • weightFun v := by
    intro v
    have hpos_w : (0 : R) ≤ weightFun v := by
      dsimp only [weightFun]
      split_ifs <;> exact nsmul_nonneg hδpos.le _
    exact nsmul_nonneg hpos_w _
  have hsum_nonneg : (0 : R) ≤ ∑ v : Fin 6, pathVarCount Γ p.1 v • weightFun v :=
    Finset.sum_nonneg fun v _ => hw_nonneg v
  have hc_le : c ≤ (9 : ℕ) • δ := by
    calc c = c + 0 := (add_zero c).symm
      _ ≤ c + ∑ v : Fin 6, pathVarCount Γ p.1 v • weightFun v := add_le_add_right hsum_nonneg c
      _ = (9 : ℕ) • δ := hsum_val
  have hc_eq0 : c = 0 := by
    by_contra hne0
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hne0)
    have hcinS : c ∈ S := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨p, Finset.mem_univ p, ?_⟩, hc_pos⟩
      simp [extractPos, hc_eq]
    have h10 : (10 : ℕ) • δ < c := hδsmall c hcinS
    have h910 : (9 : ℕ) • δ < (10 : ℕ) • δ := nsmul_lt_nsmul_left hδpos (by omega)
    exact absurd (h910.trans h10) (not_lt.mpr hc_le)
  have hc_one : pathConst Γ p.1 = 1 := by
    rw [hc_eq, hc_eq0]
    rfl
  rw [hc_eq0, zero_add] at hsum_val
  have hother : ∀ v : Fin 6, v ≠ xVar i → v ≠ yVar i → pathVarCount Γ p.1 v = 0 := by
    intro v hvx hvy
    by_contra hnz
    have hge1 : 1 ≤ pathVarCount Γ p.1 v := Nat.pos_of_ne_zero hnz
    have hv_le : weightFun v ≤ (9 : ℕ) • δ := by
      calc weightFun v = (1 : ℕ) • weightFun v := (one_nsmul _).symm
        _ ≤ pathVarCount Γ p.1 v • weightFun v := nsmul_le_nsmul_left (by
              rw [hwother v hvx hvy]; exact nsmul_nonneg hδpos.le _) hge1
        _ ≤ ∑ u : Fin 6, pathVarCount Γ p.1 u • weightFun u :=
            Finset.single_le_sum (fun u _ => hw_nonneg u) (Finset.mem_univ v)
        _ = (9 : ℕ) • δ := hsum_val
    rw [hwother v hvx hvy] at hv_le
    exact absurd (nsmul_lt_nsmul_left hδpos (by omega : 9 < 10)) (not_lt.mpr hv_le)
  have hxy_sum : (pathVarCount Γ p.1 (xVar i) * 4 + pathVarCount Γ p.1 (yVar i) * 5) • δ =
      (9 : ℕ) • δ := by
    have hsub : ∑ v : Fin 6, pathVarCount Γ p.1 v • weightFun v =
        pathVarCount Γ p.1 (xVar i) • weightFun (xVar i) +
        pathVarCount Γ p.1 (yVar i) • weightFun (yVar i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (xVar i))]
      have hy_mem : yVar i ∈ Finset.univ.erase (xVar i) :=
        Finset.mem_erase.mpr ⟨(xVar_ne_yVar i i).symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase (xVar i)) _ hy_mem]
      have hrest : ∑ v ∈ (Finset.univ.erase (xVar i)).erase (yVar i),
          pathVarCount Γ p.1 v • weightFun v = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvy : v ≠ yVar i := (Finset.mem_erase.mp hv).1
        have hvx : v ≠ xVar i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        rw [hother v hvx hvy, zero_nsmul]
      rw [hrest, add_zero]
    rw [hsub, hwx, hwy] at hsum_val
    rw [add_nsmul, mul_nsmul', mul_nsmul']
    exact hsum_val
  have hnat : pathVarCount Γ p.1 (xVar i) * 4 + pathVarCount Γ p.1 (yVar i) * 5 = 9 := by
    by_contra hne9
    rcases lt_or_gt_of_ne hne9 with hlt | hgt
    · exact absurd hxy_sum (ne_of_lt (nsmul_lt_nsmul_left hδpos hlt))
    · exact absurd hxy_sum (ne_of_gt (nsmul_lt_nsmul_left hδpos hgt))
  refine ⟨p, hc_one, ?_, ?_, hother⟩
  · omega
  · omega

/-! ### Theorem 3: Non-universality of width-2 ABPs -/

private theorem not_computesFun_of_bad_splice {R : Type*} [AddCancelCommMonoid R]
    [LinearOrder R] [IsOrderedAddMonoid R] (hpos : ∃ δ : R, 0 < δ) {w : ℕ}
    (Γ : WeakestABP (MinTropical (WithTop R)) 6 w)
    (hΓ : Γ.ComputesFun (targetMatchingPoly (MinTropical (WithTop R))))
    (q : Fin (Γ.layers + 1) → Fin w) (hq0 : q 0 = Γ.src) (hql : q (Fin.last Γ.layers) = Γ.snk)
    (hqc : pathConst Γ q ≠ 0)
    (hqmiss : ∀ i : Fin 3, pathVarCount Γ q (xVar i) = 0 ∨ pathVarCount Γ q (yVar i) = 0) :
    False := by
  classical
  obtain ⟨δ, hδpos⟩ := hpos
  obtain ⟨c_q, hcq⟩ := eq_trop_coe_of_ne_zero hqc
  let B : R := c_q + δ
  let BT : MinTropical (WithTop R) := MinTropical.trop (B : WithTop R)
  let missingVar : Fin 3 → Fin 6 := fun i =>
    if pathVarCount Γ q (xVar i) = 0 then xVar i else yVar i
  have hmissing_zero : ∀ i : Fin 3, pathVarCount Γ q (missingVar i) = 0 := by
    intro i
    dsimp only [missingVar]
    split_ifs with hx
    · exact hx
    · exact (hqmiss i).resolve_left hx
  have hmissing_mem : ∀ i : Fin 3, missingVar i = xVar i ∨ missingVar i = yVar i := by
    intro i
    dsimp only [missingVar]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  let val : Fin 6 → MinTropical (WithTop R) := fun v =>
    if ∃ i : Fin 3, v = missingVar i then BT else 1
  have hval_pair : ∀ i : Fin 3, val (xVar i) * val (yVar i) = BT := by
    intro i
    have hdisj : ∀ j : Fin 3, j ≠ i → xVar i ≠ missingVar j ∧ yVar i ≠ missingVar j := by
      intro j hji
      rcases hmissing_mem j with hj | hj <;> rw [hj]
      · exact ⟨fun h => hji (xVar_injective h).symm, fun h => xVar_ne_yVar j i h.symm⟩
      · exact ⟨xVar_ne_yVar i j, fun h => hji (yVar_injective h).symm⟩
    by_cases hxi : pathVarCount Γ q (xVar i) = 0
    · have hvalx : val (xVar i) = BT := by
        simp only [val]
        exact ite_eq_left_iff.mpr fun h => absurd ⟨i, by simp [missingVar, hxi]⟩ h
      have hvaly : val (yVar i) = 1 := by
        simp only [val]
        refine ite_eq_right_iff.mpr ?_
        rintro ⟨j, hj⟩
        by_cases hji : j = i
        · rw [hji] at hj
          simp only [missingVar, hxi, ↓reduceIte] at hj
          exact False.elim (xVar_ne_yVar i i hj.symm)
        · exact False.elim ((hdisj j hji).2 hj)
      rw [hvalx, hvaly, mul_one]
    · have hvaly : val (yVar i) = BT := by
        simp only [val]
        exact ite_eq_left_iff.mpr fun h => absurd ⟨i, by simp [missingVar, hxi]⟩ h
      have hvalx : val (xVar i) = 1 := by
        simp only [val]
        refine ite_eq_right_iff.mpr ?_
        rintro ⟨j, hj⟩
        by_cases hji : j = i
        · rw [hji] at hj
          simp only [missingVar, hxi, ↓reduceIte] at hj
          exact False.elim (xVar_ne_yVar i i hj)
        · exact False.elim ((hdisj j hji).1 hj)
      rw [hvalx, hvaly, one_mul]
  have htarget_val : MvPolynomial.eval val (targetMatchingPoly (MinTropical (WithTop R))) = BT := by
    rw [eval_targetMatchingPoly_eq_sum]
    simp_rw [hval_pair]
    rw [Fin.sum_univ_three, MinTropical.add_eq_left (le_refl BT),
      MinTropical.add_eq_left (le_refl BT)]
  have hpw_val : pathWeight Γ q val = pathConst Γ q := by
    rw [pathWeight_eq_const_mul_prod_vars]
    have hprod : ∏ v : Fin 6, val v ^ pathVarCount Γ q v = 1 := by
      refine Finset.prod_eq_one fun v _ => ?_
      by_cases hex : ∃ i : Fin 3, v = missingVar i
      · obtain ⟨i, hi⟩ := hex
        rw [hi, hmissing_zero i, pow_zero]
      · have hval1 : val v = 1 := by simp [val, hex]
        rw [hval1, one_pow]
    rw [hprod, mul_one]
  have hle : Γ.eval val ≤ pathWeight Γ q val := by
    rw [WeakestABP.eval_eq_sum_paths]
    exact minTropical_finset_sum_le Finset.univ
      (fun p : {p : Fin (Γ.layers + 1) → Fin w //
        p 0 = Γ.src ∧ p (Fin.last Γ.layers) = Γ.snk} => pathWeight Γ p.1 val)
      (Finset.mem_univ ⟨q, hq0, hql⟩)
  rw [hΓ val, htarget_val, hpw_val, hcq] at hle
  have hle' : c_q + δ ≤ c_q := WithTop.coe_le_coe.mp hle
  exact absurd (lt_add_of_pos_right c_q hδpos) (not_lt.mpr hle')

private theorem subpathVarCount_miss_of_min_lt {K : Type*} {w : ℕ}
    (Γ : WeakestABP K 6 w) (p : Fin (Γ.layers + 1) → Fin w) {i : Fin 3}
    (hx1 : pathVarCount Γ p (xVar i) = 1) (hy1 : pathVarCount Γ p (yVar i) = 1)
    {ux uy : Fin Γ.layers}
    (hux : Γ.edge ux (p ux.castSucc) (p ux.succ) = .var (xVar i))
    (huy : Γ.edge uy (p uy.castSucc) (p uy.succ) = .var (yVar i))
    {m : ℕ} (hm : min ux.val uy.val < m) :
    subpathVarCount Γ p m Γ.layers (xVar i) = 0 ∨
      subpathVarCount Γ p m Γ.layers (yVar i) = 0 := by
  rcases min_cases ux.val uy.val with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · left
    have hge1 : 1 ≤ subpathVarCount Γ p 0 m (xVar i) :=
      edge_var_eq_subpathVarCount_ge_one Γ p hux (Nat.zero_le _) (hmin ▸ hm)
    have hsplit := subpathVarCount_split Γ p m (xVar i)
    omega
  · right
    have hge1 : 1 ≤ subpathVarCount Γ p 0 m (yVar i) :=
      edge_var_eq_subpathVarCount_ge_one Γ p huy (Nat.zero_le _) (hmin ▸ hm)
    have hsplit := subpathVarCount_split Γ p m (yVar i)
    omega

private theorem subpathVarCount_miss_of_le_max {K : Type*} {w : ℕ}
    (Γ : WeakestABP K 6 w) (p : Fin (Γ.layers + 1) → Fin w) {i : Fin 3}
    (hx1 : pathVarCount Γ p (xVar i) = 1) (hy1 : pathVarCount Γ p (yVar i) = 1)
    {ux uy : Fin Γ.layers}
    (hux : Γ.edge ux (p ux.castSucc) (p ux.succ) = .var (xVar i))
    (huy : Γ.edge uy (p uy.castSucc) (p uy.succ) = .var (yVar i))
    {m : ℕ} (hm : m ≤ max ux.val uy.val) :
    subpathVarCount Γ p 0 m (xVar i) = 0 ∨
      subpathVarCount Γ p 0 m (yVar i) = 0 := by
  rcases max_cases ux.val uy.val with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · left
    have hge1 : 1 ≤ subpathVarCount Γ p m Γ.layers (xVar i) :=
      edge_var_eq_subpathVarCount_ge_one Γ p hux (hmax ▸ hm) ux.isLt
    have hsplit := subpathVarCount_split Γ p m (xVar i)
    omega
  · right
    have hge1 : 1 ≤ subpathVarCount Γ p m Γ.layers (yVar i) :=
      edge_var_eq_subpathVarCount_ge_one Γ p huy (hmax ▸ hm) uy.isLt
    have hsplit := subpathVarCount_split Γ p m (yVar i)
    omega

/-- **Theorem 3** (generic form, `§4`): no weakest width-2 ABP over `MinTropical (WithTop R)`
(where small positive scalars exist) can functionally compute `(x₁ ⊗ y₁) ⊕ (x₂ ⊗ y₂) ⊕ (x₃ ⊗ y₃)`.
-/
theorem no_width2_abp_matching {R : Type*} [AddCancelCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R]
    (hsmall : ∀ S : Finset R, (∀ s ∈ S, (0 : R) < s) →
      ∃ δ : R, 0 < δ ∧ ∀ s ∈ S, (10 : ℕ) • δ < s)
    (Γ : WeakestABP (MinTropical (WithTop R)) 6 2) :
    ¬ Γ.ComputesFun (targetMatchingPoly (MinTropical (WithTop R))) := by
  intro hΓ
  have hpos : ∃ δ : R, 0 < δ := by
    obtain ⟨δ, hδ, _⟩ := hsmall ∅ (fun _ h => absurd h (Finset.notMem_empty _))
    exact ⟨δ, hδ⟩
  choose p hpc hpx hpy hpother using fun i => targetMatchingPoly_exists_path hsmall Γ hΓ i
  choose ux hux using fun i =>
    exists_layer_of_pathVarCount_pos Γ (p i).1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpx i).ge)
  choose uy huy using fun i =>
    exists_layer_of_pathVarCount_pos Γ (p i).1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpy i).ge)
  have hux_ne_uy : ∀ i : Fin 3, ux i ≠ uy i := by
    intro i heq
    have h1 := hux i
    rw [heq, huy i] at h1
    exact xVar_ne_yVar i i (WeakestLabel.var.inj h1).symm
  let kmin : Fin 3 → ℕ := fun i => min (ux i).val (uy i).val
  let kmax : Fin 3 → ℕ := fun i => max (ux i).val (uy i).val
  have hkmin_lt_kmax : ∀ i : Fin 3, kmin i < kmax i := by
    intro i
    have hne : (ux i).val ≠ (uy i).val := fun h => hux_ne_uy i (Fin.ext h)
    dsimp only [kmin, kmax]
    omega
  have hkmax_lt : ∀ i : Fin 3, kmax i < Γ.layers := by
    intro i
    dsimp only [kmax]
    exact max_lt (ux i).isLt (uy i).isLt
  have hex_abc : ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ kmin a ≤ kmin b ∧ kmin b ≤ kmin c := by
    rcases le_total (kmin 0) (kmin 1) with h01 | h10 <;>
      rcases le_total (kmin 1) (kmin 2) with h12 | h21 <;>
      rcases le_total (kmin 0) (kmin 2) with h02 | h20
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h01⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h21⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h01⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, h10, h02⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, h20⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, h10, h02⟩
    · exact ⟨2, 1, 0, by decide, by decide, by decide, h21, h10⟩
  obtain ⟨a, b, c, hab, hac, hbc, hkab, hkbc⟩ := hex_abc
  have hm_lt : kmin b + 1 < Γ.layers + 1 := by
    have := hkmin_lt_kmax b
    have := hkmax_lt b
    omega
  let m : Fin (Γ.layers + 1) := ⟨kmin b + 1, hm_lt⟩
  have hma : kmin a < m.val := Nat.lt_succ_of_le hkab
  have hmb : kmin b < m.val := Nat.lt_succ_self (kmin b)
  have hmb_le : m.val ≤ kmax b := hkmin_lt_kmax b
  have hmc_le : m.val ≤ kmax c := Nat.le_trans (Nat.succ_le_succ hkbc) (hkmin_lt_kmax c)
  have hp_miss_after_a :=
    subpathVarCount_miss_of_min_lt Γ (p a).1 (hpx a) (hpy a) (hux a) (huy a) hma
  have hp_miss_after_b :=
    subpathVarCount_miss_of_min_lt Γ (p b).1 (hpx b) (hpy b) (hux b) (huy b) hmb
  have hp_miss_before_b :=
    subpathVarCount_miss_of_le_max Γ (p b).1 (hpx b) (hpy b) (hux b) (huy b) hmb_le
  have hp_miss_before_c :=
    subpathVarCount_miss_of_le_max Γ (p c).1 (hpx c) (hpy c) (hux c) (huy c) hmc_le
  have hpc_ne0 : ∀ i : Fin 3, pathConst Γ (p i).1 ≠ 0 := by
    intro i; rw [hpc i]; exact one_ne_zero
  have hother_sub : ∀ i j : Fin 3, j ≠ i → ∀ s e : ℕ,
      subpathVarCount Γ (p i).1 s e (xVar j) = 0 ∧
      subpathVarCount Γ (p i).1 s e (yVar j) = 0 := by
    intro i j hji s e
    refine ⟨Nat.eq_zero_of_le_zero ?_, Nat.eq_zero_of_le_zero ?_⟩
    · calc subpathVarCount Γ (p i).1 s e (xVar j)
          ≤ pathVarCount Γ (p i).1 (xVar j) := subpathVarCount_le_pathVarCount _ _ _ _ _
        _ = 0 := hpother i (xVar j) (fun h => hji (xVar_injective h)) (xVar_ne_yVar j i)
    · calc subpathVarCount Γ (p i).1 s e (yVar j)
          ≤ pathVarCount Γ (p i).1 (yVar j) := subpathVarCount_le_pathVarCount _ _ _ _ _
        _ = 0 := hpother i (yVar j) (xVar_ne_yVar i j).symm (fun h => hji (yVar_injective h))
  have splice_refute : ∀ i j : Fin 3, (p i).1 m = (p j).1 m →
      (∀ t : Fin 3,
        (subpathVarCount Γ (p i).1 0 m.val (xVar t) = 0 ∧
          subpathVarCount Γ (p j).1 m.val Γ.layers (xVar t) = 0) ∨
        (subpathVarCount Γ (p i).1 0 m.val (yVar t) = 0 ∧
          subpathVarCount Γ (p j).1 m.val Γ.layers (yVar t) = 0)) →
      False := by
    intro i j hm_eq hmiss
    let q := splicePath (p i).1 (p j).1 m
    have hq0 : q 0 = Γ.src := by
      dsimp only [q]
      rw [splicePath_zero, (p i).2.1]
    have hql : q (Fin.last Γ.layers) = Γ.snk := by
      dsimp only [q]
      rw [splicePath_last _ _ _ hm_eq, (p j).2.2]
    have hqc : pathConst Γ q ≠ 0 :=
      pathConst_splicePath_ne_zero Γ (p i).1 (p j).1 m hm_eq (hpc_ne0 i) (hpc_ne0 j)
    refine not_computesFun_of_bad_splice hpos Γ hΓ q hq0 hql hqc fun t => ?_
    rcases hmiss t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [subpathVarCount_splicePath Γ (p i).1 (p j).1 m hm_eq, h1, h2]
    · right; rw [subpathVarCount_splicePath Γ (p i).1 (p j).1 m hm_eq, h1, h2]
  have hpig : (p a).1 m = (p b).1 m ∨ (p a).1 m = (p c).1 m ∨ (p b).1 m = (p c).1 m := by
    have ha2 : ((p a).1 m).val < 2 := ((p a).1 m).isLt
    have hb2 : ((p b).1 m).val < 2 := ((p b).1 m).isLt
    have hc2 : ((p c).1 m).val < 2 := ((p c).1 m).isLt
    rcases eq_or_ne ((p a).1 m).val ((p b).1 m).val with h | h1
    · exact Or.inl (Fin.ext h)
    · rcases eq_or_ne ((p a).1 m).val ((p c).1 m).val with h | h2
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  rcases hpig with hab_m | hac_m | hbc_m
  · rcases eq_or_ne (subpathVarCount Γ (p a).1 0 m.val (xVar a)) 0 with hxa0 | hxa_nz
    · refine splice_refute a b hab_m fun t => ?_
      by_cases hta : t = a
      · rw [hta]
        exact Or.inl ⟨hxa0, (hother_sub b a hab m.val Γ.layers).1⟩
      · by_cases htb : t = b
        · rw [htb]
          rcases hp_miss_after_b with hxb | hyb
          · exact Or.inl ⟨(hother_sub a b hab.symm 0 m.val).1, hxb⟩
          · exact Or.inr ⟨(hother_sub a b hab.symm 0 m.val).2, hyb⟩
        · exact Or.inl ⟨(hother_sub a t hta 0 m.val).1, (hother_sub b t htb m.val Γ.layers).1⟩
    · have hxa_ge1 : 1 ≤ subpathVarCount Γ (p a).1 0 m.val (xVar a) := Nat.pos_of_ne_zero hxa_nz
      have hsplit_xa := subpathVarCount_split Γ (p a).1 m.val (xVar a)
      have hxa1 := hpx a
      have hxa_after0 : subpathVarCount Γ (p a).1 m.val Γ.layers (xVar a) = 0 := by omega
      refine splice_refute b a hab_m.symm fun t => ?_
      by_cases hta : t = a
      · rw [hta]
        exact Or.inl ⟨(hother_sub b a hab 0 m.val).1, hxa_after0⟩
      · by_cases htb : t = b
        · rw [htb]
          rcases hp_miss_before_b with hxb | hyb
          · exact Or.inl ⟨hxb, (hother_sub a b hab.symm m.val Γ.layers).1⟩
          · exact Or.inr ⟨hyb, (hother_sub a b hab.symm m.val Γ.layers).2⟩
        · exact Or.inl ⟨(hother_sub b t htb 0 m.val).1, (hother_sub a t hta m.val Γ.layers).1⟩
  · refine splice_refute c a hac_m.symm fun t => ?_
    by_cases hta : t = a
    · rw [hta]
      rcases hp_miss_after_a with hxa | hya
      · exact Or.inl ⟨(hother_sub c a hac 0 m.val).1, hxa⟩
      · exact Or.inr ⟨(hother_sub c a hac 0 m.val).2, hya⟩
    · by_cases htc : t = c
      · rw [htc]
        rcases hp_miss_before_c with hxc | hyc
        · exact Or.inl ⟨hxc, (hother_sub a c hac.symm m.val Γ.layers).1⟩
        · exact Or.inr ⟨hyc, (hother_sub a c hac.symm m.val Γ.layers).2⟩
      · exact Or.inl ⟨(hother_sub c t htc 0 m.val).1, (hother_sub a t hta m.val Γ.layers).1⟩
  · refine splice_refute c b hbc_m.symm fun t => ?_
    by_cases htb : t = b
    · rw [htb]
      rcases hp_miss_after_b with hxb | hyb
      · exact Or.inl ⟨(hother_sub c b hbc 0 m.val).1, hxb⟩
      · exact Or.inr ⟨(hother_sub c b hbc 0 m.val).2, hyb⟩
    · by_cases htc : t = c
      · rw [htc]
        rcases hp_miss_before_c with hxc | hyc
        · exact Or.inl ⟨hxc, (hother_sub b c hbc.symm m.val Γ.layers).1⟩
        · exact Or.inr ⟨hyc, (hother_sub b c hbc.symm m.val Γ.layers).2⟩
      · exact Or.inl ⟨(hother_sub c t htc 0 m.val).1, (hother_sub b t htb m.val Γ.layers).1⟩

private theorem finset_small_pos_real (S : Finset ℝ) (hS : ∀ s ∈ S, (0 : ℝ) < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ S, (10 : ℕ) • δ < s := by
  by_cases hne : S.Nonempty
  · refine ⟨S.min' hne / 11, by positivity [hS _ (Finset.min'_mem S hne)], fun s hs => ?_⟩
    have hm : 0 < S.min' hne := hS _ (Finset.min'_mem S hne)
    have hms : S.min' hne ≤ s := Finset.min'_le S s hs
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, zero_lt_one, fun _ h => absurd h (Finset.notMem_empty _)⟩

private theorem finset_small_pos_nnreal (S : Finset NNReal) (hS : ∀ s ∈ S, (0 : NNReal) < s) :
    ∃ δ : NNReal, 0 < δ ∧ ∀ s ∈ S, (10 : ℕ) • δ < s := by
  by_cases hne : S.Nonempty
  · refine ⟨S.min' hne / 11, ?_, fun s hs => ?_⟩
    · exact div_pos (hS _ (Finset.min'_mem S hne)) (by norm_num)
    · have hm : 0 < S.min' hne := hS _ (Finset.min'_mem S hne)
      have hms : S.min' hne ≤ s := Finset.min'_le S s hs
      have h10 : ((10 : ℕ) • (S.min' hne / 11) : ℝ) < (s : ℝ) := by
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
        have hm' : (0 : ℝ) < S.min' hne := hm
        have hms' : (S.min' hne : ℝ) ≤ s := hms
        linarith
      exact NNReal.coe_lt_coe.mp h10
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, zero_lt_one, fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- **Theorem 3** over `R` (`MinPlusReal`, `§4`): no weakest width-2 ABP over `R` functionally
computes `(x₁ ⊗ y₁) ⊕ (x₂ ⊗ y₂) ⊕ (x₃ ⊗ y₃)`. -/
theorem no_width2_abp_matching_real (Γ : WeakestABP MinPlusReal 6 2) :
    ¬ Γ.ComputesFun (targetMatchingPoly MinPlusReal) :=
  no_width2_abp_matching finset_small_pos_real Γ

/-- **Theorem 3** over `R⁺` (`MinPlusNNReal`, `§4`): no weakest width-2 ABP over `R⁺` functionally
computes `(x₁ ⊗ y₁) ⊕ (x₂ ⊗ y₂) ⊕ (x₃ ⊗ y₃)`. -/
theorem no_width2_abp_matching_nnreal (Γ : WeakestABP MinPlusNNReal 6 2) :
    ¬ Γ.ComputesFun (targetMatchingPoly MinPlusNNReal) :=
  no_width2_abp_matching finset_small_pos_nnreal Γ

end Papers.lipics_icalp_2026_132
