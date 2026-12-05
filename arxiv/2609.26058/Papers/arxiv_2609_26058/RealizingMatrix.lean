module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brecht F. Verbeken, Vincent Ginis, "A proof
   of the Karpelevič theorem via invariant polygons", arXiv:2609.26058,
   https://arxiv.org/abs/2609.26058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2609_26058.Defs

import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Johnson–Paparella Realizing Matrix Family and Support Predicates

Construction and basic properties of the Johnson–Paparella realizing matrix family
`realizingMatrix m q s β` (`thm:independent-realization`) from Section 5.1 of *A proof of the
Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* **Realizing matrix**: `realizingNextTarget`, `realizingMatrix`,
  `realizingMatrix_mem_rowStochastic`, `continuous_realizingMatrix`, and
  `realizingMatrix_entry_mem`.
* **Cycle-support predicates**: `IsArrow`, `IsAllowed`, `charmatrix_eq_zero_of_not_isArrow`,
  `prod_charmatrix_eq_zero_of_not_isAllowed`, `isArrow_extra_target`, and
  `charpoly_permMatrix_finRotate`.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

@[expose] public section

open scoped ComplexConjugate Polynomial
open Matrix

namespace Papers.arxiv_2609_26058

/-! ### Johnson–Paparella Realizing Matrix Family -/

/-- Target vertex index in `Fin (max (m * q) s)` for the `1 - β j` edge leaving the end of
block `j`. -/
def realizingNextTarget (m q s j : ℕ) : ℕ :=
  if j + 1 < m then (j + 1) * q else if s ≤ m * q then m * q - s else m * q

/-- Definitional unfolding of `realizingNextTarget`. -/
theorem realizingNextTarget_def (m q s j : ℕ) :
    realizingNextTarget m q s j =
      if j + 1 < m then (j + 1) * q else if s ≤ m * q then m * q - s else m * q :=
  rfl

/-- Bound ensuring `realizingNextTarget m q s j < max (m * q) s` when `0 < q`, `(m - 1) * q < s`,
and `j < m`. -/
theorem realizingNextTarget_lt {m q s j : ℕ} (hq : 0 < q) (hs : (m - 1) * q < s)
    (hj : j < m) : realizingNextTarget m q s j < max (m * q) s := by
  rw [realizingNextTarget_def]
  split_ifs with hjm hsm
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hjm hq) (le_max_left _ _)
  · have hjeq : j = m - 1 := by omega
    have hmqs : m * q - s < q := by
      have h1 : m * q = (m - 1) * q + q := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      omega
    have hqm : q ≤ m * q := Nat.le_mul_of_pos_left q (by omega)
    exact lt_of_lt_of_le (lt_of_lt_of_le hmqs hqm) (le_max_left _ _)
  · exact lt_of_lt_of_le (not_le.mp hsm) (le_max_right _ _)

/-- The Johnson–Paparella realizing matrix $A(\boldsymbol{\beta})$ of order $n_0 = \max\{mq, s\}$
with independent parameters $\beta_0, \dots, \beta_{m-1} \in \mathbb{R}$. -/
def realizingMatrix (m q s : ℕ) (β : Fin m → ℝ) :
    Matrix (Fin (max (m * q) s)) (Fin (max (m * q) s)) ℝ :=
  Matrix.of fun u v ↦
    if hu : u.val < m * q then
      if u.val % q + 1 < q then
        if v.val = u.val + 1 then 1 else 0
      else
        have hpos : 0 < m * q := lt_of_le_of_lt (Nat.zero_le _) hu
        have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at hpos; exact Nat.not_lt_zero _ hpos
        let j : Fin m := ⟨u.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hu⟩
        (if v.val = j.val * q then β j else 0) +
          (if v.val = realizingNextTarget m q s j.val then 1 - β j else 0)
    else
      if v.val = (if u.val + 1 < s then u.val + 1 else 0) then 1 else 0

/-- Definitional unfolding of `realizingMatrix`. -/
theorem realizingMatrix_def (m q s : ℕ) (β : Fin m → ℝ) :
    realizingMatrix m q s β = Matrix.of fun u v ↦
      if hu : u.val < m * q then
        if u.val % q + 1 < q then
          if v.val = u.val + 1 then 1 else 0
        else
          have hpos : 0 < m * q := lt_of_le_of_lt (Nat.zero_le _) hu
          have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0, mul_zero] at hpos; exact Nat.not_lt_zero _ hpos
          let j : Fin m := ⟨u.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hu⟩
          (if v.val = j.val * q then β j else 0) +
            (if v.val = realizingNextTarget m q s j.val then 1 - β j else 0)
      else
        if v.val = (if u.val + 1 < s then u.val + 1 else 0) then 1 else 0 :=
  rfl

/-- Entry evaluation lemma for `realizingMatrix`. -/
theorem realizingMatrix_apply (m q s : ℕ) (β : Fin m → ℝ) (u v : Fin (max (m * q) s)) :
    realizingMatrix m q s β u v =
      if hu : u.val < m * q then
        if u.val % q + 1 < q then
          if v.val = u.val + 1 then 1 else 0
        else
          have hpos : 0 < m * q := lt_of_le_of_lt (Nat.zero_le _) hu
          have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0, mul_zero] at hpos; exact Nat.not_lt_zero _ hpos
          let j : Fin m := ⟨u.val / q, (Nat.div_lt_iff_lt_mul hq).mpr hu⟩
          (if v.val = j.val * q then β j else 0) +
            (if v.val = realizingNextTarget m q s j.val then 1 - β j else 0)
      else
        if v.val = (if u.val + 1 < s then u.val + 1 else 0) then 1 else 0 :=
  rfl

/-- Entry formula for `realizingMatrix` on an interior vertex of a block (`u % q + 1 < q`). -/
theorem realizingMatrix_apply_inner {m q s : ℕ} {β : Fin m → ℝ}
    {u v : Fin (max (m * q) s)} (hu : u.val < m * q) (hk : u.val % q + 1 < q) :
    realizingMatrix m q s β u v = if v.val = u.val + 1 then 1 else 0 := by
  rw [realizingMatrix_apply, dite_eq_left hu, ite_eq_left hk]

/-- Entry formula for `realizingMatrix` at the final vertex of a block (`¬ u % q + 1 < q`). -/
theorem realizingMatrix_apply_tail {m q s : ℕ} {β : Fin m → ℝ}
    {u v : Fin (max (m * q) s)} (hu : u.val < m * q) (hk : ¬ u.val % q + 1 < q)
    (hj : u.val / q < m) :
    realizingMatrix m q s β u v =
      (if v.val = (u.val / q) * q then β ⟨u.val / q, hj⟩ else 0) +
        (if v.val = realizingNextTarget m q s (u.val / q) then
          1 - β ⟨u.val / q, hj⟩ else 0) := by
  rw [realizingMatrix_apply, dite_eq_left hu, ite_eq_right hk]

/-- Entry formula for `realizingMatrix` on an extra vertex (`m * q ≤ u`). -/
theorem realizingMatrix_apply_extra {m q s : ℕ} {β : Fin m → ℝ}
    {u v : Fin (max (m * q) s)} (hu : m * q ≤ u.val) :
    realizingMatrix m q s β u v =
      if v.val = (if u.val + 1 < s then u.val + 1 else 0) then 1 else 0 := by
  rw [realizingMatrix_apply, dite_eq_right (not_lt.mpr hu)]

private lemma sum_ite_val_eq {N : ℕ} (t : ℕ) (ht : t < N) (c : ℝ) :
    ∑ v : Fin N, (if v.val = t then c else 0) = c := by
  rw [Finset.sum_eq_single ⟨t, ht⟩]
  · simp
  · intro v _ hv
    have hv' : v.val ≠ t := fun h ↦ hv (Fin.ext h)
    simp [hv']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- For `0 < q`, `(m - 1) * q < s`, and every `β : Fin m → [0, 1]`,
`realizingMatrix m q s β` is row-stochastic. -/
theorem realizingMatrix_mem_rowStochastic {m q s : ℕ} (hq : 0 < q)
    (hs : (m - 1) * q < s) {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Icc (0 : ℝ) 1) :
    realizingMatrix m q s β ∈ Matrix.rowStochastic ℝ (Fin (max (m * q) s)) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · by_cases hu : u.val < m * q
    · by_cases hk : u.val % q + 1 < q
      · rw [realizingMatrix_apply_inner hu hk]; split_ifs <;> norm_num
      · have hj : u.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
        rw [realizingMatrix_apply_tail hu hk hj]
        have hb := hβ ⟨u.val / q, hj⟩
        refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith [hb.1, hb.2]
    · rw [realizingMatrix_apply_extra (not_lt.mp hu)]; split_ifs <;> norm_num
  · by_cases hu : u.val < m * q
    · by_cases hk : u.val % q + 1 < q
      · have hj : u.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
        have hlt : u.val + 1 < max (m * q) s := by
          have hdiv := Nat.div_add_mod u.val q
          rw [mul_comm q _] at hdiv
          have hmul : (u.val / q + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
          rw [Nat.add_mul, one_mul] at hmul
          exact lt_of_lt_of_le (by omega) (le_max_left _ _)
        simp_rw [realizingMatrix_apply_inner hu hk]
        exact sum_ite_val_eq (u.val + 1) hlt 1
      · have hj : u.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
        have ht1 : (u.val / q) * q < max (m * q) s :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj hq) (le_max_left _ _)
        have ht2 : realizingNextTarget m q s (u.val / q) < max (m * q) s :=
          realizingNextTarget_lt hq hs hj
        simp_rw [realizingMatrix_apply_tail hu hk hj, Finset.sum_add_distrib,
          sum_ite_val_eq _ ht1, sum_ite_val_eq _ ht2]
        ring
    · have hu_le : m * q ≤ u.val := not_lt.mp hu
      have hus : u.val < s := by have := u.isLt; omega
      have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hus
      have ht : (if u.val + 1 < s then u.val + 1 else 0) < max (m * q) s := by
        split_ifs with h <;> exact lt_of_lt_of_le (by omega) (le_max_right _ _)
      simp_rw [realizingMatrix_apply_extra hu_le]
      exact sum_ite_val_eq _ ht 1

/-- Every entry of `realizingMatrix m q s β` varies continuously with `β : Fin m → ℝ`. -/
theorem continuous_realizingMatrix (m q s : ℕ) :
    Continuous (realizingMatrix m q s) := by
  refine continuous_matrix fun u v ↦ ?_
  by_cases hu : u.val < m * q
  · have hpos : 0 < m * q := lt_of_le_of_lt (Nat.zero_le _) hu
    have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hpos; exact Nat.not_lt_zero _ hpos
    have hj : u.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
    by_cases hk : u.val % q + 1 < q
    · simp_rw [realizingMatrix_apply_inner hu hk]; exact continuous_const
    · simp_rw [realizingMatrix_apply_tail hu hk hj]
      have h1 : Continuous fun β : Fin m → ℝ ↦
          if v.val = (u.val / q) * q then β ⟨u.val / q, hj⟩ else 0 := by
        by_cases hv : v.val = (u.val / q) * q
        · simpa [hv] using continuous_apply (⟨u.val / q, hj⟩ : Fin m)
        · simpa [hv] using (continuous_const : Continuous fun _ : Fin m → ℝ ↦ (0 : ℝ))
      have h2 : Continuous fun β : Fin m → ℝ ↦
          if v.val = realizingNextTarget m q s (u.val / q) then
            1 - β ⟨u.val / q, hj⟩ else 0 := by
        by_cases hv : v.val = realizingNextTarget m q s (u.val / q)
        · simpa [hv] using (by fun_prop :
            Continuous fun β : Fin m → ℝ ↦ 1 - β ⟨u.val / q, hj⟩)
        · simpa [hv] using (continuous_const : Continuous fun _ : Fin m → ℝ ↦ (0 : ℝ))
      exact h1.add h2
  · simp_rw [realizingMatrix_apply_extra (not_lt.mp hu)]; exact continuous_const

/-- Entry-value dichotomy: every entry of `realizingMatrix m q s β` equals `0`, `1`, `β j`, or
`1 - β j` for some `j : Fin m`. -/
theorem realizingMatrix_entry_mem {m q s : ℕ} (hq : 0 < q) (β : Fin m → ℝ)
    (u v : Fin (max (m * q) s)) :
    realizingMatrix m q s β u v = 0 ∨ realizingMatrix m q s β u v = 1 ∨
      ∃ j : Fin m, realizingMatrix m q s β u v = β j ∨
        realizingMatrix m q s β u v = 1 - β j := by
  by_cases hu : u.val < m * q
  · by_cases hk : u.val % q + 1 < q
    · rw [realizingMatrix_apply_inner hu hk]
      split_ifs <;> simp
    · have hj : u.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
      rw [realizingMatrix_apply_tail hu hk hj]
      by_cases h1 : v.val = (u.val / q) * q <;>
        by_cases h2 : v.val = realizingNextTarget m q s (u.val / q)
      · right; left; rw [ite_eq_left h1, ite_eq_left h2]; ring
      · right; right
        exact ⟨⟨u.val / q, hj⟩, Or.inl (by rw [ite_eq_left h1, ite_eq_right h2]; ring)⟩
      · right; right
        exact ⟨⟨u.val / q, hj⟩, Or.inr (by rw [ite_eq_right h1, ite_eq_left h2]; ring)⟩
      · left; rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  · rw [realizingMatrix_apply_extra (not_lt.mp hu)]
    split_ifs <;> simp

/-! ### Cycle Permutation Matrix and Support Predicates -/

/-- Characteristic polynomial of the `q`-cycle permutation matrix `(finRotate q).permMatrix ℝ`. -/
theorem charpoly_permMatrix_finRotate (q : ℕ) (hq : 0 < q) :
    ((finRotate q).permMatrix ℝ).charpoly = Polynomial.X ^ q - 1 := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq2
  · have h1 : (finRotate 1).permMatrix ℝ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp
    rw [h1, Matrix.charpoly_one]; simp
  · have : NeZero q := ⟨hq.ne'⟩
    have h1_val : ((1 : Fin q) : ℕ) = 1 := by
      rw [Fin.val_one' q, Nat.mod_eq_of_lt hq2]
    let P : Matrix (Fin q) (Fin q) ℝ := (finRotate q).permMatrix ℝ
    have hP : ∀ i j : Fin q, P i j = if finRotate q i = j then 1 else 0 := fun i j ↦ by
      simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    have hrot_ne : ∀ i : Fin q, finRotate q i ≠ i := fun i h ↦ by
      rw [finRotate_apply] at h
      have h10 : (1 : Fin q) = 0 := add_left_cancel (h.trans (add_zero i).symm)
      have hv := congrArg Fin.val h10
      rw [h1_val, Fin.val_zero] at hv
      exact Nat.one_ne_zero hv
    have hdet : P.charpoly =
        ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) *
          ∏ i : Fin q, P.charmatrix i (σ i) := by
      rw [Matrix.charpoly, ← Matrix.det_transpose, Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [Matrix.transpose_apply]
    have hkill : ∀ σ : Equiv.Perm (Fin q),
        σ ∉ ({1, finRotate q} : Finset (Equiv.Perm (Fin q))) →
        ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i : Fin q, P.charmatrix i (σ i) = 0 := by
      intro σ hmem
      have hneq1 : σ ≠ 1 := fun h ↦ hmem (by simp [h])
      have hneqR : σ ≠ finRotate q := fun h ↦ hmem (by simp [h])
      by_cases hall : ∀ i : Fin q, σ i = i ∨ σ i = finRotate q i
      · exfalso
        have hstep_id : ∀ k : ℕ, (hk : k < q) → σ 0 = 0 → σ ⟨k, hk⟩ = ⟨k, hk⟩ := by
          intro k
          induction k with
          | zero => intro _ h0; exact h0
          | succ k ih =>
            intro hk h0
            have hkp : k < q := by omega
            have ihk := ih hkp h0
            let y : Fin q := ⟨k + 1, hk⟩
            have hy_inv : (finRotate q).symm y = ⟨k, hkp⟩ := by
              rw [Equiv.symm_apply_eq, finRotate_apply]
              exact Fin.ext (by rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hk])
            rcases hall (σ.symm y) with h | h
            · rw [Equiv.apply_symm_apply] at h
              exact (congrArg σ h).trans (Equiv.apply_symm_apply σ y)
            · rw [Equiv.apply_symm_apply] at h
              have hpre : σ.symm y = ⟨k, hkp⟩ :=
                ((finRotate q).symm_apply_apply (σ.symm y)).symm.trans
                  ((congrArg (finRotate q).symm h.symm).trans hy_inv)
              have this := congrArg σ hpre
              rw [Equiv.apply_symm_apply, ihk] at this
              exact absurd (congrArg Fin.val this) (by simp [y])
        have hstep_rot : ∀ k : ℕ, (hk : k < q) → σ 0 ≠ 0 →
            σ ⟨k, hk⟩ = finRotate q ⟨k, hk⟩ := by
          intro k
          induction k with
          | zero =>
            intro hk h0
            exact (hall ⟨0, hk⟩).resolve_left h0
          | succ k ih =>
            intro hk h0
            have hkp : k < q := by omega
            have ihk := ih hkp h0
            have hrotk : finRotate q ⟨k, hkp⟩ = ⟨k + 1, hk⟩ := by
              rw [finRotate_apply]
              exact Fin.ext (by rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hk])
            rw [hrotk] at ihk
            have hne : σ ⟨k + 1, hk⟩ ≠ ⟨k + 1, hk⟩ := fun heq ↦ by
              have this := σ.injective (heq.trans ihk.symm)
              exact absurd (congrArg Fin.val this) (by simp)
            exact (hall ⟨k + 1, hk⟩).resolve_left hne
        by_cases h0 : σ 0 = 0
        · exact hneq1 (Equiv.ext fun i ↦ hstep_id i.val i.isLt h0)
        · exact hneqR (Equiv.ext fun i ↦ hstep_rot i.val i.isLt h0)
      · push Not at hall
        obtain ⟨i₀, hi1, hi2⟩ := hall
        have h0 : P.charmatrix i₀ (σ i₀) = 0 := by
          rw [Matrix.charmatrix_apply_ne _ _ _ hi1.symm, hP, ite_eq_right (Ne.symm hi2),
            Polynomial.C_0, neg_zero]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, mul_zero]
    rw [hdet, ← Finset.sum_subset (Finset.subset_univ ({1, finRotate q} : Finset _))
      fun σ _ hmem ↦ hkill σ hmem]
    have hne : (1 : Equiv.Perm (Fin q)) ≠ finRotate q := fun h ↦
      hrot_ne 0 (by simpa using congrArg (fun f : Equiv.Perm (Fin q) ↦ f 0) h.symm)
    rw [Finset.sum_pair hne]
    have ht1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin q)) : ℤ) : ℝ[X]) *
        ∏ i : Fin q, P.charmatrix i ((1 : Equiv.Perm (Fin q)) i) = Polynomial.X ^ q := by
      simp [Matrix.charmatrix_apply_eq, hP, hq2.ne']
    have ht2 : ((Equiv.Perm.sign (finRotate q) : ℤ) : ℝ[X]) *
        ∏ i : Fin q, P.charmatrix i (finRotate q i) = -1 := by
      have hprod : ∏ i : Fin q, P.charmatrix i (finRotate q i) = (-1 : ℝ[X]) ^ q := by
        calc ∏ i : Fin q, P.charmatrix i (finRotate q i)
            = ∏ _i : Fin q, (-1 : ℝ[X]) := Finset.prod_congr rfl fun i _ ↦ by
                rw [Matrix.charmatrix_apply_ne _ _ _ (hrot_ne i).symm, hP, ite_eq_left rfl,
                  Polynomial.C_1]
          _ = (-1 : ℝ[X]) ^ q := by simp
      rw [sign_finRotate, hprod]
      push_cast
      rw [← pow_add, show q - 1 + q = 2 * (q - 1) + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [ht1, ht2, sub_eq_add_neg]

/-- Directed graph edge predicate for `realizingMatrix m q s`. -/
def IsArrow (m q s : ℕ) (u v : Fin (max (m * q) s)) : Prop :=
  if u.val < m * q then
    if u.val % q + 1 < q then v.val = u.val + 1
    else v.val = (u.val / q) * q ∨ v.val = realizingNextTarget m q s (u.val / q)
  else
    v.val = if u.val + 1 < s then u.val + 1 else 0

/-- Definitional unfolding of `IsArrow`. -/
theorem isArrow_def (m q s : ℕ) (u v : Fin (max (m * q) s)) :
    IsArrow m q s u v ↔
      if u.val < m * q then
        if u.val % q + 1 < q then v.val = u.val + 1
        else v.val = (u.val / q) * q ∨ v.val = realizingNextTarget m q s (u.val / q)
      else
        v.val = if u.val + 1 < s then u.val + 1 else 0 :=
  Iff.rfl

/-- Permutation support predicate: every non-fixed vertex moves along an arrow of
`realizingMatrix m q s`. -/
def IsAllowed (m q s : ℕ) (σ : Equiv.Perm (Fin (max (m * q) s))) : Prop :=
  ∀ i : Fin (max (m * q) s), σ i ≠ i → IsArrow m q s i (σ i)

/-- Definitional unfolding of `IsAllowed`. -/
theorem isAllowed_def (m q s : ℕ) (σ : Equiv.Perm (Fin (max (m * q) s))) :
    IsAllowed m q s σ ↔ ∀ i : Fin (max (m * q) s), σ i ≠ i → IsArrow m q s i (σ i) :=
  Iff.rfl

/-- Off-diagonal entries of `(realizingMatrix m q s β).charmatrix` vanish off `IsArrow`. -/
theorem charmatrix_eq_zero_of_not_isArrow {m q s : ℕ} (β : Fin m → ℝ)
    {u v : Fin (max (m * q) s)} (hne : v ≠ u) (hnot : ¬ IsArrow m q s u v) :
    (realizingMatrix m q s β).charmatrix u v = 0 := by
  rw [Matrix.charmatrix_apply_ne _ _ _ hne.symm]
  have h0 : realizingMatrix m q s β u v = 0 := by
    by_cases hu : u.val < m * q
    · by_cases hk : u.val % q + 1 < q
      · rw [realizingMatrix_apply_inner hu hk]
        have hnv : v.val ≠ u.val + 1 := by
          simpa [isArrow_def, hu, hk] using hnot
        simp [hnv]
      · have hpos : 0 < m * q := lt_of_le_of_lt (Nat.zero_le _) hu
        have hq : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, mul_zero] at hpos; exact Nat.not_lt_zero _ hpos
        have hj : u.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
        rw [realizingMatrix_apply_tail hu hk hj]
        have hnv : v.val ≠ (u.val / q) * q ∧ v.val ≠ realizingNextTarget m q s (u.val / q) := by
          simpa [isArrow_def, hu, hk, not_or] using hnot
        simp [hnv.1, hnv.2]
    · rw [realizingMatrix_apply_extra (not_lt.mp hu)]
      have hnv : v.val ≠ if u.val + 1 < s then u.val + 1 else 0 := by
        simpa [isArrow_def, hu] using hnot
      simp [hnv]
  rw [h0, Polynomial.C_0, neg_zero]

/-- Determinant product term vanishes for any permutation violating `IsAllowed`. -/
theorem prod_charmatrix_eq_zero_of_not_isAllowed {m q s : ℕ} (β : Fin m → ℝ)
    {σ : Equiv.Perm (Fin (max (m * q) s))} (hnot : ¬ IsAllowed m q s σ) :
    ∏ i : Fin (max (m * q) s), (realizingMatrix m q s β).charmatrix i (σ i) = 0 := by
  rw [isAllowed_def] at hnot; push Not at hnot
  obtain ⟨i, hne, hna⟩ := hnot
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (charmatrix_eq_zero_of_not_isArrow β hne hna)

/-- Preimage classification for arrows entering the extra-vertex region `m * q ≤ v`. -/
theorem isArrow_extra_target {m q s : ℕ} (hm : 0 < m) (hq : 0 < q) (hs : (m - 1) * q < s)
    {u v : Fin (max (m * q) s)} (harr : IsArrow m q s u v) (hv : m * q ≤ v.val) :
    v.val = m * q ∧ u.val = m * q - 1 ∨ m * q < v.val ∧ u.val + 1 = v.val := by
  by_cases hu : u.val < m * q
  · by_cases hk : u.val % q + 1 < q
    · have : v.val = u.val + 1 := by simpa [isArrow_def, hu, hk] using harr
      have : u.val + 1 < m * q := by
        have hdiv := Nat.div_add_mod u.val q
        rw [mul_comm q _] at hdiv
        have hj := (Nat.div_lt_iff_lt_mul hq).mpr hu
        have hmul : (u.val / q + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
        rw [Nat.add_mul, one_mul] at hmul; omega
      omega
    · have h1 : v.val = (u.val / q) * q ∨ v.val = realizingNextTarget m q s (u.val / q) := by
        simpa [isArrow_def, hu, hk] using harr
      have hj := (Nat.div_lt_iff_lt_mul hq).mpr hu
      rcases h1 with h1 | h1
      · have : (u.val / q) * q < m * q := Nat.mul_lt_mul_of_pos_right hj hq
        omega
      · rw [realizingNextTarget_def] at h1
        split_ifs at h1 with hjm hsm
        · have : (u.val / q + 1) * q < m * q := Nat.mul_lt_mul_of_pos_right hjm hq
          omega
        · have : m * q - s < m * q := by
            have := Nat.mul_pos hm hq
            have : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
            omega
          omega
        · have hdiv := Nat.div_add_mod u.val q
          have hmod := Nat.mod_lt u.val hq
          have : u.val / q = m - 1 := by omega
          have hum : u.val = m * q - 1 := by
            have hmul : m * q = (m - 1) * q + q := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
            have hmod_eq : u.val % q = q - 1 := by omega
            have hu_eq : u.val = (m - 1) * q + (q - 1) := by nlinarith
            omega
          left; exact ⟨h1, hum⟩
  · have hu_le : m * q ≤ u.val := not_lt.mp hu
    have harr' : v.val = if u.val + 1 < s then u.val + 1 else 0 := by
      simpa [isArrow_def, hu] using harr
    have hmq_pos : 0 < m * q := Nat.mul_pos hm hq
    split_ifs at harr' with hus
    · right; exact ⟨by omega, harr'.symm⟩
    · omega

end Papers.arxiv_2609_26058
