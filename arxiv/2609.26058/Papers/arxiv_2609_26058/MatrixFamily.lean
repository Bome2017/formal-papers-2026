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
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2609_26058.Defs
public import Papers.arxiv_2609_26058.ModulusBound
public import Papers.arxiv_2609_26058.BranchMonotonicity
public import Papers.arxiv_2609_26058.RealizingMatrix
public import Papers.arxiv_2609_26058.StochasticRealization

import Papers.arxiv_2609_26058.RealizingPermutations
import Mathlib.Data.Int.GCD
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Properties and Equality Conditions of the Realizing Matrix Family

Formalization of Appendix B ("Matrices with independently varying parameters", `app:matrix-family`)
from *A proof of the Karpelevič theorem via invariant polygons* (`arXiv:2609.26058`):

* **Structure of the family (`prop:family-structure`)**: `isIrreducible_realizingMatrix`,
  `card_pos_entries_realizingMatrix`, `isPrimitive_realizingMatrix`, and the block-diagonal
  extension `realizingMatrixExt` (`realizingMatrixExt_mem_rowStochastic`,
  `charpoly_realizingMatrixExt`, `isRoot_charpoly_realizingMatrixExt`).
* **Endpoint characteristic polynomials and nonzero roots**: `charpoly_realizingMatrix_one`,
  `charpoly_realizingMatrix_zero`, `isRoot_charpoly_realizingMatrix_one_iff`, and
  `isRoot_charpoly_realizingMatrix_zero_iff`.
* **Equality condition (`cor:family-equality`)**: `family_equality`, characterizing when a root
  satisfying the real argument identity attains `candidateModulus n θ` and proving the converse.
* **Endpoint matrix limits**: `tendsto_realizingMatrix_beta_endpoints`.

All declarations live under `namespace Papers.arxiv_2609_26058` and hold under standard Lean
axioms.
-/

public section

open scoped ComplexConjugate Polynomial Topology
open Matrix

namespace Papers.arxiv_2609_26058

/-! ### Graph Structure, Irreducibility, Positive Entries, and Primitivity -/

private lemma pos_of_realizingMatrix_tail_self {m q s : ℕ} (hq : 0 < q)
    {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Ioo (0 : ℝ) 1)
    {u v : Fin (max (m * q) s)} (hu : u.val < m * q) (hk : ¬ u.val % q + 1 < q)
    (hv : v.val = (u.val / q) * q) : 0 < realizingMatrix m q s β u v := by
  have hj : u.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
  rw [realizingMatrix_apply_tail hu hk hj, hv, ite_eq_left rfl]
  have hb := hβ ⟨u.val / q, hj⟩
  have h2 : 0 ≤ if (u.val / q) * q = realizingNextTarget m q s (u.val / q) then
      1 - β ⟨u.val / q, hj⟩ else 0 := by
    split_ifs <;> linarith [hb.2]
  linarith [hb.1]

private lemma pos_of_realizingMatrix_tail_next {m q s : ℕ} (hq : 0 < q)
    {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Ioo (0 : ℝ) 1)
    {u v : Fin (max (m * q) s)} (hu : u.val < m * q) (hk : ¬ u.val % q + 1 < q)
    (hv : v.val = realizingNextTarget m q s (u.val / q)) :
    0 < realizingMatrix m q s β u v := by
  have hj : u.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
  rw [realizingMatrix_apply_tail hu hk hj, hv, ite_eq_left rfl]
  have hb := hβ ⟨u.val / q, hj⟩
  have h1 : 0 ≤ if realizingNextTarget m q s (u.val / q) = (u.val / q) * q then
      β ⟨u.val / q, hj⟩ else 0 := by
    split_ifs <;> linarith [hb.1]
  linarith [hb.2]

private lemma realizingNextTarget_ne_block_start {m q s j : ℕ} (hq : 0 < q) (hqs : q < s)
    (hs : (m - 1) * q < s) (hj : j < m) :
    realizingNextTarget m q s j ≠ j * q := by
  rw [realizingNextTarget_def]
  split_ifs with hjm hsm
  · intro heq
    have hmul : j * q < (j + 1) * q := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) hq
    omega
  · have hjeq : j = m - 1 := by omega
    have hmq_eq : m * q = (m - 1) * q + q := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hm_ge2 : 2 ≤ m := by
      by_contra hm1
      have : m = 1 := by omega
      rw [this, one_mul] at hsm
      omega
    have hj_ge1 : 1 ≤ j := by omega
    have hq_le : q ≤ j * q := Nat.le_mul_of_pos_left q hj_ge1
    omega
  · have hmq_gt : j * q < m * q := Nat.mul_lt_mul_of_pos_right hj hq
    omega

private lemma realizingMatrix_pos_qStep {m q s : ℕ} (hm : 0 < m) (hq : 0 < q)
    {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Ioo (0 : ℝ) 1)
    (x : Fin (max (m * q) s)) (hx : x.val < q) :
    let y : Fin (max (m * q) s) :=
      ⟨if x.val + 1 < q then x.val + 1 else 0,
        lt_of_lt_of_le (by split_ifs <;> omega)
          (Nat.le_mul_of_pos_left q hm |>.trans (le_max_left _ _))⟩
    y.val < q ∧ 0 < realizingMatrix m q s β x y := by
  have hx_mq : x.val < m * q := lt_of_lt_of_le hx (Nat.le_mul_of_pos_left q hm)
  have hx_mod : x.val % q = x.val := Nat.mod_eq_of_lt hx
  have hx_div : x.val / q = 0 := Nat.div_eq_of_lt hx
  dsimp only
  refine ⟨by split_ifs <;> omega, ?_⟩
  by_cases h1 : x.val + 1 < q
  · have hk : x.val % q + 1 < q := by rw [hx_mod]; exact h1
    rw [realizingMatrix_apply_inner hx_mq hk, ite_eq_left (by simp [h1])]
    exact zero_lt_one
  · have hk : ¬ x.val % q + 1 < q := by rw [hx_mod]; exact h1
    exact pos_of_realizingMatrix_tail_self hq hβ hx_mq hk (by simp [h1, hx_div])

private lemma realizingMatrix_pos_sCycle {m q s : ℕ} (hq : 0 < q)
    (hs : (m - 1) * q < s) {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Ioo (0 : ℝ) 1)
    (x : Fin (max (m * q) s)) (hx : max (m * q) s - s ≤ x.val) :
    max (m * q) s - s ≤ (sCycle m q s hs x).val ∧
      0 < realizingMatrix m q s β x (sCycle m q s hs x) := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
  have hs_le : s ≤ max (m * q) s := le_max_right _ _
  have hs_apply := sCycle_apply hs x
  rw [ite_eq_right (not_lt.mpr hx)] at hs_apply
  refine ⟨by rw [hs_apply]; split_ifs <;> omega, ?_⟩
  by_cases hu : x.val < m * q
  · by_cases hk : x.val % q + 1 < q
    · have hj : x.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
      have hx1 : x.val + 1 < m * q := by
        have hdiv := Nat.div_add_mod x.val q
        rw [mul_comm q _] at hdiv
        have hmul : (x.val / q + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
        rw [Nat.add_mul, one_mul] at hmul
        omega
      have hx1_n0 : x.val + 1 < max (m * q) s := lt_of_lt_of_le hx1 (le_max_left _ _)
      rw [realizingMatrix_apply_inner hu hk, ite_eq_left (by rw [hs_apply, ite_eq_left hx1_n0])]
      exact zero_lt_one
    · have hj : x.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
      have hdiv := Nat.div_add_mod x.val q
      rw [mul_comm q _] at hdiv
      have hmod_lt : x.val % q < q := Nat.mod_lt x.val hq
      have hmod_eq : x.val % q = q - 1 := by omega
      have hx1_eq : x.val + 1 = (x.val / q + 1) * q := by
        rw [Nat.add_mul, one_mul]; omega
      refine pos_of_realizingMatrix_tail_next hq hβ hu hk ?_
      rw [hs_apply, realizingNextTarget_def]
      by_cases hjm : x.val / q + 1 < m
      · have hx1_mq : x.val + 1 < m * q := by
          rw [hx1_eq]; exact Nat.mul_lt_mul_of_pos_right hjm hq
        have hx1_n0 : x.val + 1 < max (m * q) s := lt_of_lt_of_le hx1_mq (le_max_left _ _)
        rw [ite_eq_left hx1_n0, ite_eq_left hjm, hx1_eq]
      · have hjeq : x.val / q + 1 = m := by omega
        have hx1_mq : x.val + 1 = m * q := by rw [hx1_eq, hjeq]
        rw [ite_eq_right hjm]
        by_cases hsm : s ≤ m * q
        · have hn0 : max (m * q) s = m * q := max_eq_left hsm
          rw [ite_eq_right (by omega), ite_eq_left hsm, hn0]
        · have hn0 : max (m * q) s = s := max_eq_right (not_le.mp hsm).le
          rw [ite_eq_left (by omega), ite_eq_right hsm, hx1_mq]
  · have hu_le : m * q ≤ x.val := not_lt.mp hu
    have hm_lt : m * q < s := by
      have := x.isLt
      omega
    rw [realizingMatrix_apply_extra hu_le, ite_eq_left (sCycle_apply_gt hs hm_lt x)]
    exact zero_lt_one

private def pathCast {V : Type*} (q : Quiver V) {u v v' : V} (h : v = v')
    (p : @Quiver.Path V q u v) : @Quiver.Path V q u v' := by
  subst h; exact p

private lemma pathCast_length {V : Type*} (q : Quiver V) {u v v' : V} (h : v = v')
    (p : @Quiver.Path V q u v) : (pathCast q h p).length = p.length := by
  subst h; rfl

private lemma path_of_step {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (S : Fin N → Prop)
    (f : Fin N → Fin N) (hf : ∀ x, S x → S (f x) ∧ 0 < A x (f x)) :
    ∀ k : ℕ, ∀ x, S x →
      let : Quiver (Fin N) := A.toQuiver
      ∃ p : Quiver.Path x (f^[k] x), p.length = k := by
  have hS_iter : ∀ k : ℕ, ∀ x, S x → S (f^[k] x) := by
    intro k
    induction k with
    | zero => exact fun _ hx ↦ hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      exact ih (f x) (hf x hx).1
  intro k
  let : Quiver (Fin N) := A.toQuiver
  induction k with
  | zero =>
    intro x _
    exact ⟨Quiver.Path.nil, rfl⟩
  | succ k ih =>
    intro x hx
    obtain ⟨p, hp⟩ := ih x hx
    have hedge : (f^[k] x ⟶ f (f^[k] x)) := PLift.up (hf (f^[k] x) (hS_iter k x hx)).2
    refine ⟨pathCast _ (Function.iterate_succ_apply' f k x).symm (p.cons hedge), ?_⟩
    rw [pathCast_length, Quiver.Path.length_cons, hp]

private lemma qStep_iter_val {N q : ℕ} (hq : 0 < q) (hqN : q ≤ N) :
    let qStep : Fin N → Fin N := fun x ↦
      ⟨if x.val + 1 < q then x.val + 1 else 0, by split_ifs <;> omega⟩
    ∀ k : ℕ, ∀ x : Fin N, x.val < q → (qStep^[k] x).val = (x.val + k) % q := by
  intro qStep k
  induction k with
  | zero =>
    intro x hx
    simp [Nat.mod_eq_of_lt hx]
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    have hy : (qStep^[k] x).val = (x.val + k) % q := ih x hx
    have hy_lt : (qStep^[k] x).val < q := by rw [hy]; exact Nat.mod_lt _ hq
    dsimp only [qStep]
    by_cases h1 : (qStep^[k] x).val + 1 < q
    · rw [ite_eq_left h1, hy]
      have hmod : ((x.val + k) % q + 1) % q = (x.val + k) % q + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [← hmod, Nat.mod_add_mod, Nat.add_assoc]
    · rw [ite_eq_right h1]
      have heq : (qStep^[k] x).val + 1 = q := by omega
      have hzero : (x.val + (k + 1)) % q = 0 := by
        rw [← Nat.add_assoc, ← Nat.mod_add_mod, ← hy, heq, Nat.mod_self]
      exact hzero.symm

private lemma sCycle_iter_val {m q s : ℕ} (hs : (m - 1) * q < s) :
    ∀ k : ℕ, ∀ x : Fin (max (m * q) s), max (m * q) s - s ≤ x.val →
      ((sCycle m q s hs)^[k] x).val =
        max (m * q) s - s + (x.val - (max (m * q) s - s) + k) % s := by
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
  have hs_le : s ≤ max (m * q) s := le_max_right _ _
  intro k
  induction k with
  | zero =>
    intro x hx
    have hlt : x.val - (max (m * q) s - s) < s := by have := x.isLt; omega
    simp [Nat.mod_eq_of_lt hlt]; omega
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    have hy := ih x hx
    have hy_ge : max (m * q) s - s ≤ ((sCycle m q s hs)^[k] x).val := by rw [hy]; omega
    have hy_lt : ((sCycle m q s hs)^[k] x).val < max (m * q) s :=
      ((sCycle m q s hs)^[k] x).isLt
    have hr_lt : ((sCycle m q s hs)^[k] x).val - (max (m * q) s - s) < s := by omega
    rw [sCycle_apply hs, ite_eq_right (not_lt.mpr hy_ge)]
    by_cases h1 : ((sCycle m q s hs)^[k] x).val + 1 < max (m * q) s
    · rw [ite_eq_left h1]
      have hr1_lt : ((sCycle m q s hs)^[k] x).val - (max (m * q) s - s) + 1 < s := by omega
      have hmod : (((sCycle m q s hs)^[k] x).val - (max (m * q) s - s) + 1) % s =
          ((sCycle m q s hs)^[k] x).val - (max (m * q) s - s) + 1 := Nat.mod_eq_of_lt hr1_lt
      have heq_sub : ((sCycle m q s hs)^[k] x).val - (max (m * q) s - s) =
          (x.val - (max (m * q) s - s) + k) % s := by omega
      rw [show ((sCycle m q s hs)^[k] x).val + 1 =
          max (m * q) s - s + (((sCycle m q s hs)^[k] x).val - (max (m * q) s - s) + 1) by
            omega,
        ← hmod, heq_sub, Nat.mod_add_mod, Nat.add_assoc]
    · rw [ite_eq_right h1]
      have hr1_eq : ((sCycle m q s hs)^[k] x).val - (max (m * q) s - s) + 1 = s := by omega
      have heq_sub : ((sCycle m q s hs)^[k] x).val - (max (m * q) s - s) =
          (x.val - (max (m * q) s - s) + k) % s := by omega
      have hzero : ((x.val - (max (m * q) s - s) + (k + 1)) % s) = 0 := by
        rw [← Nat.add_assoc, ← Nat.mod_add_mod, ← heq_sub, hr1_eq, Nat.mod_self]
      rw [hzero, add_zero]

private lemma loop_iter_path {V : Type*} [Quiver V] {w : V} {L : ℕ}
    (loop : Quiver.Path w w) (hL : loop.length = L) (a : ℕ) :
    ∃ p : Quiver.Path w w, p.length = a * L := by
  induction a with
  | zero => exact ⟨Quiver.Path.nil, by simp⟩
  | succ a ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p.comp loop, by simp [hp, hL, Nat.succ_mul]⟩

private lemma realizingMatrix_paths_via_pivot {m q s : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hs : (m - 1) * q < s) {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Ioo (0 : ℝ) 1) :
    let n₀ := max (m * q) s
    let A := realizingMatrix m q s β
    let : Quiver (Fin n₀) := A.toQuiver
    ∃ w₀ : Fin n₀,
      (∃ lq : Quiver.Path w₀ w₀, lq.length = q) ∧
      (∃ ls : Quiver.Path w₀ w₀, ls.length = s) ∧
      (∀ u : Fin n₀, ∃ p : Quiver.Path u w₀, 0 < p.length ∧ p.length ≤ max q s) ∧
      (∀ v : Fin n₀, ∃ p : Quiver.Path w₀ v, 0 < p.length ∧ p.length ≤ max q s) := by
  let n₀ := max (m * q) s
  let A := realizingMatrix m q s β
  let : Quiver (Fin n₀) := A.toQuiver
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
  have hq_le_n0 : q ≤ n₀ := (Nat.le_mul_of_pos_left q hm).trans (le_max_left _ _)
  have hs_le_n0 : s ≤ n₀ := le_max_right _ _
  have hsub_lt_q : n₀ - s < q := by
    have hmq_eq : m * q = (m - 1) * q + q := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
    dsimp only [n₀]
    by_cases hsm : s ≤ m * q <;> simp [hsm] <;> omega
  let w₀ : Fin n₀ := ⟨q - 1, by omega⟩
  have hw₀_q : w₀.val < q := by dsimp [w₀]; omega
  have hw₀_s : n₀ - s ≤ w₀.val := by dsimp [w₀]; omega
  let qStep : Fin n₀ → Fin n₀ := fun x ↦
    ⟨if x.val + 1 < q then x.val + 1 else 0, by split_ifs <;> omega⟩
  have hq_path := path_of_step (A := A) (fun x : Fin n₀ ↦ x.val < q) qStep
    (realizingMatrix_pos_qStep hm hq hβ)
  have hs_path := path_of_step (A := A) (fun x : Fin n₀ ↦ n₀ - s ≤ x.val) (sCycle m q s hs)
    (realizingMatrix_pos_sCycle hq hs hβ)
  refine ⟨w₀, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hq_path q w₀ hw₀_q
    have hval := qStep_iter_val hq hq_le_n0 q w₀ hw₀_q
    have heq : qStep^[q] w₀ = w₀ := Fin.ext (by
      rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt hw₀_q])
    exact ⟨pathCast A.toQuiver heq p, by rw [pathCast_length, hp]⟩
  · obtain ⟨p, hp⟩ := hs_path s w₀ hw₀_s
    have hval := sCycle_iter_val hs s w₀ hw₀_s
    have hr_lt : w₀.val - (n₀ - s) < s := by have := w₀.isLt; omega
    have heq : (sCycle m q s hs)^[s] w₀ = w₀ := Fin.ext (by
      rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]; omega)
    exact ⟨pathCast A.toQuiver heq p, by rw [pathCast_length, hp]⟩
  · intro u
    by_cases hu : u.val < n₀ - s
    · have hu_q : u.val < q := lt_trans hu hsub_lt_q
      let k := q - 1 - u.val
      have hk_pos : 0 < k := by dsimp [k]; omega
      have hk_le : k ≤ max q s := le_trans (by dsimp [k]; omega) (le_max_left _ _)
      obtain ⟨p, hp⟩ := hq_path k u hu_q
      have hval := qStep_iter_val hq hq_le_n0 k u hu_q
      have heq : qStep^[k] u = w₀ := Fin.ext (by
        rw [hval, show u.val + k = q - 1 by dsimp [k]; omega, Nat.mod_eq_of_lt hw₀_q])
      exact ⟨pathCast A.toQuiver heq p, by rw [pathCast_length, hp]; exact hk_pos,
        by rw [pathCast_length, hp]; exact hk_le⟩
    · have hu_s : n₀ - s ≤ u.val := not_lt.mp hu
      let r₁ := u.val - (n₀ - s)
      let r₀ := w₀.val - (n₀ - s)
      have hr₁ : r₁ < s := by have := u.isLt; omega
      have hr₀ : r₀ < s := by have := w₀.isLt; omega
      let k := if r₁ < r₀ then r₀ - r₁ else s + r₀ - r₁
      have hk_pos : 0 < k := by dsimp [k]; split_ifs <;> omega
      have hk_le : k ≤ max q s := le_trans (by dsimp [k]; split_ifs <;> omega) (le_max_right _ _)
      obtain ⟨p, hp⟩ := hs_path k u hu_s
      have hval := sCycle_iter_val hs k u hu_s
      have hmod : (r₁ + k) % s = r₀ := by
        dsimp [k]
        split_ifs with hlt
        · rw [show r₁ + (r₀ - r₁) = r₀ by omega, Nat.mod_eq_of_lt hr₀]
        · rw [show r₁ + (s + r₀ - r₁) = r₀ + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr₀]
      have heq : (sCycle m q s hs)^[k] u = w₀ := Fin.ext (by
        rw [hval]; dsimp [r₁] at hmod; rw [hmod]; dsimp [r₀]; omega)
      exact ⟨pathCast A.toQuiver heq p, by rw [pathCast_length, hp]; exact hk_pos,
        by rw [pathCast_length, hp]; exact hk_le⟩
  · intro v
    by_cases hv : v.val < n₀ - s
    · have hv_q : v.val < q := lt_trans hv hsub_lt_q
      let k := v.val + 1
      have hk_pos : 0 < k := Nat.succ_pos _
      have hk_le : k ≤ max q s := le_trans (by dsimp [k]; omega) (le_max_left _ _)
      obtain ⟨p, hp⟩ := hq_path k w₀ hw₀_q
      have hval := qStep_iter_val hq hq_le_n0 k w₀ hw₀_q
      have heq : qStep^[k] w₀ = v := Fin.ext (by
        rw [hval, show w₀.val + k = q + v.val by dsimp [w₀, k]; omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hv_q])
      exact ⟨pathCast A.toQuiver heq p, by rw [pathCast_length, hp]; exact hk_pos,
        by rw [pathCast_length, hp]; exact hk_le⟩
    · have hv_s : n₀ - s ≤ v.val := not_lt.mp hv
      let r₀ := w₀.val - (n₀ - s)
      let r₂ := v.val - (n₀ - s)
      have hr₀ : r₀ < s := by have := w₀.isLt; omega
      have hr₂ : r₂ < s := by have := v.isLt; omega
      let k := if r₀ < r₂ then r₂ - r₀ else s + r₂ - r₀
      have hk_pos : 0 < k := by dsimp [k]; split_ifs <;> omega
      have hk_le : k ≤ max q s := le_trans (by dsimp [k]; split_ifs <;> omega) (le_max_right _ _)
      obtain ⟨p, hp⟩ := hs_path k w₀ hw₀_s
      have hval := sCycle_iter_val hs k w₀ hw₀_s
      have hmod : (r₀ + k) % s = r₂ := by
        dsimp [k]
        split_ifs with hlt
        · rw [show r₀ + (r₂ - r₀) = r₂ by omega, Nat.mod_eq_of_lt hr₂]
        · rw [show r₀ + (s + r₂ - r₀) = r₂ + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr₂]
      have heq : (sCycle m q s hs)^[k] w₀ = v := Fin.ext (by
        rw [hval]; dsimp [r₀] at hmod; rw [hmod]; dsimp [r₂]; omega)
      exact ⟨pathCast A.toQuiver heq p, by rw [pathCast_length, hp]; exact hk_pos,
        by rw [pathCast_length, hp]; exact hk_le⟩

private lemma frobenius_coin_pair {q s L : ℕ} (hq : 0 < q) (hcop : Nat.Coprime q s)
    (hL : (q - 1) * s ≤ L) : ∃ a b : ℕ, a * q + b * s = L := by
  by_cases hq1 : q = 1
  · subst hq1; exact ⟨L, 0, by ring⟩
  · have hq_gt : 1 < q := by omega
    obtain ⟨inv, _, hinv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm hq_gt
    let b := (L * inv) % q
    have hb_lt : b < q := Nat.mod_lt _ hq
    have hbs_le : b * s ≤ L := le_trans (Nat.mul_le_mul_right s (by omega)) hL
    have hb_mod : b * s ≡ L [MOD q] := by
      change (b * s) % q = L % q
      calc ((L * inv) % q * s) % q = (L * inv * s) % q := Nat.mod_mul_mod _ _ _
        _ = (L * (s * inv)) % q := by ring_nf
        _ = (L * ((s * inv) % q)) % q := (Nat.mul_mod_mod _ _ _).symm
        _ = L % q := by rw [hinv, mul_one]
    have hdvd : q ∣ L - b * s := (Nat.modEq_iff_dvd' hbs_le).mp hb_mod
    obtain ⟨a, ha⟩ := hdvd
    exact ⟨a, b, by rw [mul_comm a q, ← ha, Nat.sub_add_cancel hbs_le]⟩

/-- **Irreducibility (`prop:family-structure`)**: when `0 < m`, `0 < q`, `q < s`, `(m - 1) * q < s`,
and `β j ∈ (0, 1)` for every `j`, `realizingMatrix m q s β` is irreducible. -/
theorem isIrreducible_realizingMatrix {m q s : ℕ} (hm : 0 < m) (hq : 0 < q) (_hqs : q < s)
    (hs : (m - 1) * q < s) {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Ioo (0 : ℝ) 1) :
    (realizingMatrix m q s β).IsIrreducible := by
  let : Quiver (Fin (max (m * q) s)) := (realizingMatrix m q s β).toQuiver
  have hstoch := realizingMatrix_mem_rowStochastic hq hs fun j ↦ ⟨(hβ j).1.le, (hβ j).2.le⟩
  refine ⟨fun i j ↦ nonneg_of_mem_rowStochastic hstoch, ?_⟩
  obtain ⟨_, _, _, hto, hfrom⟩ := realizingMatrix_paths_via_pivot hm hq hs hβ
  intro u v
  obtain ⟨p₁, hp₁, _⟩ := hto u
  obtain ⟨p₂, _, _⟩ := hfrom v
  exact ⟨p₁.comp p₂, by simp only [Quiver.Path.length_comp]; omega⟩

/-- **Positive entry count (`prop:family-structure`)**: when `0 < m`, `0 < q`, `q < s`,
`(m - 1) * q < s`, and `β j ∈ (0, 1)` for every `j`, `realizingMatrix m q s β` has exactly
`n₀ + m` strictly positive entries (`m` tail rows have two each; the remaining `n₀ - m` rows have
one each). -/
theorem card_pos_entries_realizingMatrix {m q s : ℕ} (_hm : 0 < m) (hq : 0 < q) (hqs : q < s)
    (hs : (m - 1) * q < s) {β : Fin m → ℝ} (hβ : ∀ j : Fin m, β j ∈ Set.Ioo (0 : ℝ) 1) :
    let n₀ := max (m * q) s
    let A := realizingMatrix m q s β
    ((Finset.univ : Finset (Fin n₀ × Fin n₀)).filter fun p ↦ 0 < A p.1 p.2).card = n₀ + m := by
  dsimp only
  have hsum_single : ∀ t : ℕ, t < max (m * q) s →
      (∑ v : Fin (max (m * q) s), if v.val = t then 1 else 0) = 1 := fun t ht ↦ by
    rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp
    · intro v _ hv
      have hne : v.val ≠ t := fun h ↦ hv (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hrow : ∀ u : Fin (max (m * q) s),
      (∑ v : Fin (max (m * q) s), if 0 < realizingMatrix m q s β u v then 1 else 0) =
        1 + if u.val < m * q ∧ ¬ u.val % q + 1 < q then 1 else 0 := fun u ↦ by
    by_cases hu : u.val < m * q
    · by_cases hk : u.val % q + 1 < q
      · have hj : u.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
        have hu1_lt : u.val + 1 < max (m * q) s := by
          have hdiv := Nat.div_add_mod u.val q
          rw [mul_comm q _] at hdiv
          have hmul : (u.val / q + 1) * q ≤ m * q := Nat.mul_le_mul_right q hj
          rw [Nat.add_mul, one_mul] at hmul
          exact lt_of_lt_of_le (by omega) (le_max_left _ _)
        have hiff : ∀ v : Fin (max (m * q) s),
            (0 < realizingMatrix m q s β u v) ↔ v.val = u.val + 1 := fun v ↦ by
          rw [realizingMatrix_apply_inner hu hk]
          split_ifs with hv <;> simp [hv]
        simp_rw [hiff, hsum_single (u.val + 1) hu1_lt]
        simp [hu, hk]
      · have hj : u.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu
        let v₁ := (u.val / q) * q
        let v₂ := realizingNextTarget m q s (u.val / q)
        have hv₁_lt : v₁ < max (m * q) s :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj hq) (le_max_left _ _)
        have hv₂_lt : v₂ < max (m * q) s := realizingNextTarget_lt hq hs hj
        have hv_ne : v₂ ≠ v₁ := realizingNextTarget_ne_block_start hq hqs hs hj
        have hiff : ∀ v : Fin (max (m * q) s),
            0 < realizingMatrix m q s β u v ↔ v.val = v₁ ∨ v.val = v₂ := fun v ↦ by
          rw [realizingMatrix_apply_tail hu hk hj]
          have hb := hβ ⟨u.val / q, hj⟩
          dsimp only [v₁, v₂]
          by_cases h1 : v.val = (u.val / q) * q <;>
            by_cases h2 : v.val = realizingNextTarget m q s (u.val / q)
          · exfalso; exact hv_ne (h2.symm.trans h1)
          · rw [ite_eq_left h1, ite_eq_right h2, add_zero]
            exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ hb.1⟩
          · rw [ite_eq_right h1, ite_eq_left h2, zero_add]
            exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ sub_pos.mpr hb.2⟩
          · rw [ite_eq_right h1, ite_eq_right h2, add_zero]
            simp [h1, h2]
        have hite_split : ∀ v : Fin (max (m * q) s),
            (if 0 < realizingMatrix m q s β u v then 1 else 0) =
              (if v.val = v₁ then 1 else 0) + (if v.val = v₂ then 1 else 0) := fun v ↦ by
          by_cases h1 : v.val = v₁ <;> by_cases h2 : v.val = v₂
          · exfalso; exact hv_ne (h2.symm.trans h1)
          · have hpos : 0 < realizingMatrix m q s β u v := (hiff v).mpr (Or.inl h1)
            rw [ite_eq_left hpos, ite_eq_left h1, ite_eq_right h2, add_zero]
          · have hpos : 0 < realizingMatrix m q s β u v := (hiff v).mpr (Or.inr h2)
            rw [ite_eq_left hpos, ite_eq_right h1, ite_eq_left h2, zero_add]
          · have hneg : ¬ 0 < realizingMatrix m q s β u v := mt (hiff v).mp (not_or.mpr ⟨h1, h2⟩)
            rw [ite_eq_right hneg, ite_eq_right h1, ite_eq_right h2, add_zero]
        simp_rw [hite_split, Finset.sum_add_distrib, hsum_single v₁ hv₁_lt, hsum_single v₂ hv₂_lt]
        simp [hu, hk]
    · have hus : u.val < s := by have := u.isLt; omega
      let t := if u.val + 1 < s then u.val + 1 else 0
      have ht_lt : t < max (m * q) s := by
        dsimp only [t]; split_ifs <;> exact lt_of_lt_of_le (by omega) (le_max_right _ _)
      have hiff : ∀ v : Fin (max (m * q) s),
          0 < realizingMatrix m q s β u v ↔ v.val = t := fun v ↦ by
        rw [realizingMatrix_apply_extra (not_lt.mp hu)]
        dsimp only [t]
        by_cases hv : v.val = if u.val + 1 < s then u.val + 1 else 0
        · rw [ite_eq_left hv]; exact ⟨fun _ ↦ hv, fun _ ↦ zero_lt_one⟩
        · rw [ite_eq_right hv]
          exact ⟨fun h ↦ (lt_irrefl (0 : ℝ) h).elim, fun h ↦ (hv h).elim⟩
      simp_rw [hiff, hsum_single t ht_lt]
      simp [hu]
  have htail_card :
      ((Finset.univ : Finset (Fin (max (m * q) s))).filter
        fun u ↦ u.val < m * q ∧ ¬ u.val % q + 1 < q).card = m := by
    symm
    conv_lhs => rw [← Fintype.card_fin m]
    refine Finset.card_bij (fun j _ ↦ ⟨j.val * q + (q - 1), by
      have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
      rw [Nat.add_mul, one_mul] at hmul
      exact lt_of_lt_of_le (by omega) (le_max_left _ _)⟩) ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hmul : (j.val + 1) * q ≤ m * q := Nat.mul_le_mul_right q j.isLt
        rw [Nat.add_mul, one_mul] at hmul; dsimp only; omega
      · rw [mul_add_mod_eq (Nat.sub_lt hq one_pos)]; omega
    · intro j₁ _ j₂ _ heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      have hmul : j₁.val * q = j₂.val * q := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq hmul)
    · intro u hu
      rw [Finset.mem_filter] at hu
      have hj : u.val / q < m := (Nat.div_lt_iff_lt_mul hq).mpr hu.2.1
      refine ⟨⟨u.val / q, hj⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have hdiv := Nat.div_add_mod u.val q
      rw [mul_comm q _] at hdiv
      have hmod_lt : u.val % q < q := Nat.mod_lt u.val hq
      have hmod_eq : u.val % q = q - 1 := by have := hu.2.2; omega
      dsimp only; omega
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← Finset.card_filter, htail_card]

/-- **Primitivity (`prop:family-structure`)**: when `0 < m`, `0 < q`, `q < s`, `(m - 1) * q < s`,
`Nat.Coprime q s`, and `β j ∈ (0, 1)` for every `j`, `realizingMatrix m q s β` is primitive. -/
theorem isPrimitive_realizingMatrix {m q s : ℕ} (hm : 0 < m) (hq : 0 < q) (_hqs : q < s)
    (hs : (m - 1) * q < s) (hcop : Nat.Coprime q s) {β : Fin m → ℝ}
    (hβ : ∀ j : Fin m, β j ∈ Set.Ioo (0 : ℝ) 1) :
    (realizingMatrix m q s β).IsPrimitive := by
  let : Quiver (Fin (max (m * q) s)) := (realizingMatrix m q s β).toQuiver
  have hstoch := realizingMatrix_mem_rowStochastic hq hs fun j ↦ ⟨(hβ j).1.le, (hβ j).2.le⟩
  have hnn : ∀ i j : Fin (max (m * q) s), 0 ≤ realizingMatrix m q s β i j :=
    fun i j ↦ nonneg_of_mem_rowStochastic hstoch
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs
  let K : ℕ := 2 * max q s + (q - 1) * s
  have hK_pos : 0 < K := by dsimp [K]; have := le_max_right q s; omega
  refine ⟨hnn, K, hK_pos, fun u v ↦ ?_⟩
  obtain ⟨_, ⟨lq, hlq⟩, ⟨ls, hls⟩, hto, hfrom⟩ := realizingMatrix_paths_via_pivot hm hq hs hβ
  obtain ⟨p₁, hp₁_pos, hp₁_le⟩ := hto u
  obtain ⟨p₂, hp₂_pos, hp₂_le⟩ := hfrom v
  let L := K - (p₁.length + p₂.length)
  have hL_ge : (q - 1) * s ≤ L := by dsimp [L, K]; omega
  obtain ⟨a, b, hab⟩ := frobenius_coin_pair hq hcop hL_ge
  obtain ⟨pa, hpa⟩ := loop_iter_path lq hlq a
  obtain ⟨pb, hpb⟩ := loop_iter_path ls hls b
  let p : Quiver.Path u v := ((p₁.comp pa).comp pb).comp p₂
  have hp_len : p.length = K := by
    dsimp [p]
    simp only [Quiver.Path.length_comp, hpa, hpb]
    omega
  exact (Matrix.pow_apply_pos_iff_nonempty_path hnn K u v).mpr ⟨p, hp_len⟩

/-! ### Block-Diagonal Extension to Order `n ≥ n₀` -/

/-- Block-diagonal extension $A(\boldsymbol\beta) \oplus I_{n - n_0}$ of `realizingMatrix m q s β`
to matrix order `n ≥ max (m * q) s`. -/
def realizingMatrixExt (m q s : ℕ) {n : ℕ} (hn₀ : max (m * q) s ≤ n) (β : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let e : Fin (max (m * q) s) ⊕ Fin (n - max (m * q) s) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn₀))
  Matrix.reindex e e
    (Matrix.fromBlocks (realizingMatrix m q s β) 0 0
      (1 : Matrix (Fin (n - max (m * q) s)) (Fin (n - max (m * q) s)) ℝ))

/-- Definitional unfolding of `realizingMatrixExt`. -/
theorem realizingMatrixExt_def (m q s : ℕ) {n : ℕ} (hn₀ : max (m * q) s ≤ n) (β : Fin m → ℝ) :
    realizingMatrixExt m q s hn₀ β =
      let e : Fin (max (m * q) s) ⊕ Fin (n - max (m * q) s) ≃ Fin n :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn₀))
      Matrix.reindex e e
        (Matrix.fromBlocks (realizingMatrix m q s β) 0 0
          (1 : Matrix (Fin (n - max (m * q) s)) (Fin (n - max (m * q) s)) ℝ)) := by
  rfl

/-- Entry formula for `realizingMatrixExt`. -/
@[simp]
theorem realizingMatrixExt_apply (m q s : ℕ) {n : ℕ} (hn₀ : max (m * q) s ≤ n) (β : Fin m → ℝ)
    (i j : Fin n) :
    realizingMatrixExt m q s hn₀ β i j =
      if hi : i.val < max (m * q) s then
        if hj : j.val < max (m * q) s then
          realizingMatrix m q s β ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else 0
      else if j.val < max (m * q) s then 0
      else if i = j then 1 else 0 := by
  let e : Fin (max (m * q) s) ⊕ Fin (n - max (m * q) s) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn₀))
  have he_symm_lt : ∀ x : Fin n, (hx : x.val < max (m * q) s) →
      e.symm x = Sum.inl ⟨x.val, hx⟩ := fun x hx ↦ by
    apply e.injective
    simp only [Equiv.apply_symm_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left]
    exact Fin.ext rfl
  have he_symm_ge : ∀ x : Fin n, (hx : max (m * q) s ≤ x.val) →
      e.symm x = Sum.inr ⟨x.val - max (m * q) s, by omega⟩ := fun x hx ↦ by
    apply e.injective
    simp only [Equiv.apply_symm_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_right]
    exact Fin.ext (by simp [Nat.add_sub_cancel' hx])
  rw [realizingMatrixExt_def]
  change Matrix.fromBlocks (realizingMatrix m q s β) 0 0
      (1 : Matrix (Fin (n - max (m * q) s)) (Fin (n - max (m * q) s)) ℝ)
      (e.symm i) (e.symm j) = _
  by_cases hi : i.val < max (m * q) s <;> by_cases hj : j.val < max (m * q) s
  · rw [he_symm_lt i hi, he_symm_lt j hj, fromBlocks_apply₁₁, dite_eq_left hi, dite_eq_left hj]
  · rw [he_symm_lt i hi, he_symm_ge j (not_lt.mp hj), fromBlocks_apply₁₂, Matrix.zero_apply,
      dite_eq_left hi, dite_eq_right hj]
  · rw [he_symm_ge i (not_lt.mp hi), he_symm_lt j hj, fromBlocks_apply₂₁, Matrix.zero_apply,
      dite_eq_right hi, ite_eq_left hj]
  · rw [he_symm_ge i (not_lt.mp hi), he_symm_ge j (not_lt.mp hj), fromBlocks_apply₂₂,
      Matrix.one_apply, dite_eq_right hi, ite_eq_right hj]
    have hiff : (⟨i.val - max (m * q) s, by have := i.isLt; omega⟩ :
          Fin (n - max (m * q) s)) =
        ⟨j.val - max (m * q) s, by have := j.isLt; omega⟩ ↔ i = j := by
      simp only [Fin.ext_iff]
      have hi_le : max (m * q) s ≤ i.val := not_lt.mp hi
      have hj_le : max (m * q) s ≤ j.val := not_lt.mp hj
      omega
    simp only [hiff]

/-- For `0 < q`, `(m - 1) * q < s`, `max (m * q) s ≤ n`, and `β : Fin m → [0, 1]`, the block
extension `realizingMatrixExt m q s hn₀ β` is row-stochastic of order `n`. -/
theorem realizingMatrixExt_mem_rowStochastic {m q s n : ℕ} (hq : 0 < q)
    (hs : (m - 1) * q < s) (hn₀ : max (m * q) s ≤ n) {β : Fin m → ℝ}
    (hβ : ∀ j : Fin m, β j ∈ Set.Icc (0 : ℝ) 1) :
    realizingMatrixExt m q s hn₀ β ∈ Matrix.rowStochastic ℝ (Fin n) := by
  let n₀ := max (m * q) s
  let e : Fin n₀ ⊕ Fin (n - n₀) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn₀))
  have hA : realizingMatrix m q s β ∈ Matrix.rowStochastic ℝ (Fin n₀) :=
    realizingMatrix_mem_rowStochastic hq hs hβ
  have hI : (1 : Matrix (Fin (n - n₀)) (Fin (n - n₀)) ℝ) ∈
      Matrix.rowStochastic ℝ (Fin (n - n₀)) :=
    (Matrix.rowStochastic ℝ (Fin (n - n₀))).one_mem
  have hblk : Matrix.fromBlocks (realizingMatrix m q s β) 0 0
      (1 : Matrix (Fin (n - n₀)) (Fin (n - n₀)) ℝ) ∈
      Matrix.rowStochastic ℝ (Fin n₀ ⊕ Fin (n - n₀)) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨?_, ?_⟩
    · rintro (i | i) (j | j) <;>
        simp [nonneg_of_mem_rowStochastic hA, nonneg_of_mem_rowStochastic hI]
    · rintro (i | i) <;>
        simp [Fintype.sum_sum_type, sum_row_of_mem_rowStochastic hA,
          sum_row_of_mem_rowStochastic hI]
  rw [realizingMatrixExt_def]
  exact Matrix.reindex_mem_rowStochastic hblk

/-- **Block-extension characteristic polynomial (`prop:family-structure`)**:
`(realizingMatrixExt m q s hn₀ β).charpoly =
  (X - 1) ^ (n - n₀) * (realizingMatrix m q s β).charpoly`. -/
theorem charpoly_realizingMatrixExt (m q s : ℕ) {n : ℕ} (hn₀ : max (m * q) s ≤ n)
    (β : Fin m → ℝ) :
    (realizingMatrixExt m q s hn₀ β).charpoly =
      (Polynomial.X - 1) ^ (n - max (m * q) s) * (realizingMatrix m q s β).charpoly := by
  let e : Fin (max (m * q) s) ⊕ Fin (n - max (m * q) s) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn₀))
  rw [realizingMatrixExt_def]
  change (Matrix.reindex e e (Matrix.fromBlocks (realizingMatrix m q s β) 0 0
    (1 : Matrix (Fin (n - max (m * q) s)) (Fin (n - max (m * q) s)) ℝ))).charpoly = _
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_one,
    Fintype.card_fin, mul_comm]

/-- Every complex characteristic-polynomial root of `realizingMatrix m q s β` is retained by
`realizingMatrixExt m q s hn₀ β`. -/
theorem isRoot_charpoly_realizingMatrixExt {m q s n : ℕ} (hn₀ : max (m * q) s ≤ n)
    {β : Fin m → ℝ} {μ : ℂ}
    (hμ : ((realizingMatrix m q s β).map Complex.ofReal).charpoly.IsRoot μ) :
    ((realizingMatrixExt m q s hn₀ β).map Complex.ofReal).charpoly.IsRoot μ := by
  have hmap1 : (realizingMatrixExt m q s hn₀ β).map Complex.ofReal =
      (realizingMatrixExt m q s hn₀ β).map Complex.ofRealHom := by ext i j; rfl
  have hmap2 : (realizingMatrix m q s β).map Complex.ofReal =
      (realizingMatrix m q s β).map Complex.ofRealHom := by ext i j; rfl
  rw [hmap1, Matrix.charpoly_map, charpoly_realizingMatrixExt, Polynomial.map_mul,
    Polynomial.IsRoot, Polynomial.eval_mul, mul_eq_zero, ← Matrix.charpoly_map, ← hmap2]
  exact Or.inr hμ

/-! ### Endpoint Characteristic Polynomials and Nonzero Roots -/

/-- Characteristic polynomial at the upper endpoint `β = (1, …, 1)`:
`det(tI - A(1)) = t^{n₀ - mq} (t^q - 1)^m`. -/
theorem charpoly_realizingMatrix_one {m q s : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hs : (m - 1) * q < s) :
    let n₀ := max (m * q) s
    (realizingMatrix m q s (fun _ ↦ 1)).charpoly =
      Polynomial.X ^ (n₀ - m * q) * (Polynomial.X ^ q - 1) ^ m := by
  rw [charpoly_realizingMatrix_const hm hq hs 1]
  simp [zero_pow hm.ne']

/-- Characteristic polynomial at the lower endpoint `β = (0, …, 0)`:
`det(tI - A(0)) = t^{n₀ - s} (t^s - 1)`. -/
theorem charpoly_realizingMatrix_zero {m q s : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hs : (m - 1) * q < s) :
    let n₀ := max (m * q) s
    (realizingMatrix m q s (fun _ ↦ 0)).charpoly =
      Polynomial.X ^ (n₀ - s) * (Polynomial.X ^ s - 1) := by
  let n₀ := max (m * q) s
  have hmq_le : m * q ≤ n₀ := le_max_left _ _
  have hs_le : s ≤ n₀ := le_max_right _ _
  rw [charpoly_realizingMatrix_const hm hq hs 0]
  simp only [Polynomial.C_0, sub_zero, ← pow_mul, one_pow, Polynomial.C_1, mul_one]
  rw [← pow_add, show n₀ - m * q + q * m = n₀ by rw [mul_comm q m]; omega]
  rw [mul_sub, ← pow_add, show n₀ - s + s = n₀ by omega, mul_one]

/-- The nonzero complex roots of `A(1)` are precisely the `q`-th roots of unity. -/
theorem isRoot_charpoly_realizingMatrix_one_iff {m q s : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hs : (m - 1) * q < s) {μ : ℂ} (hμ : μ ≠ 0) :
    ((realizingMatrix m q s (fun _ ↦ 1)).map Complex.ofReal).charpoly.IsRoot μ ↔ μ ^ q = 1 := by
  have hmap : (realizingMatrix m q s (fun _ ↦ 1)).map Complex.ofReal =
      (realizingMatrix m q s (fun _ ↦ 1)).map Complex.ofRealHom := by ext i j; rfl
  rw [Polynomial.IsRoot, hmap, Matrix.charpoly_map, charpoly_realizingMatrix_one hm hq hs,
    Polynomial.eval_map]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_one, mul_eq_zero, pow_eq_zero_iff', hμ, false_and, false_or, hm.ne', ne_eq,
    not_false_eq_true, and_true, sub_eq_zero]

/-- The nonzero complex roots of `A(0)` are precisely the `s`-th roots of unity. -/
theorem isRoot_charpoly_realizingMatrix_zero_iff {m q s : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hs : (m - 1) * q < s) {μ : ℂ} (hμ : μ ≠ 0) :
    ((realizingMatrix m q s (fun _ ↦ 0)).map Complex.ofReal).charpoly.IsRoot μ ↔ μ ^ s = 1 := by
  have hmap : (realizingMatrix m q s (fun _ ↦ 0)).map Complex.ofReal =
      (realizingMatrix m q s (fun _ ↦ 0)).map Complex.ofRealHom := by ext i j; rfl
  rw [Polynomial.IsRoot, hmap, Matrix.charpoly_map, charpoly_realizingMatrix_zero hm hq hs,
    Polynomial.eval_map]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
    Polynomial.eval₂_one, mul_eq_zero, pow_eq_zero_iff', hμ, false_and, false_or, sub_eq_zero]

/-! ### Equality Condition in the Independent Family (`cor:family-equality`) -/

private lemma farey_theta_properties {n : ℕ} (hn : 3 ≤ n) {f g : ℚ}
    (hcons : IsConsecutiveFareyPos n f g) {ϑ : ℝ}
    (hϑ_lo : ((orientFareyPair f g 0).1 : ℝ) / (orientFareyPair f g 0).2.1 <
      ϑ / (2 * Real.pi))
    (hϑ_hi : ϑ / (2 * Real.pi) <
      ((orientFareyPair f g 0).2.2.1 : ℝ) / (orientFareyPair f g 0).2.2.2.1) :
    let d := orientFareyPair f g 0
    let p := d.1; let q := d.2.1; let r := d.2.2.1; let s := d.2.2.2.1
    let m := arcM n q
    let θ := min ϑ (2 * Real.pi - ϑ)
    θ ∈ Set.Ioo 0 Real.pi ∧
      (f : ℝ) < θ / (2 * Real.pi) ∧ θ / (2 * Real.pi) < (g : ℝ) ∧
      candidateModulus n θ = candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ) ∧
      0 < arcA q p ϑ ∧ 0 < arcB m s r ϑ ∧ arcA q p ϑ + arcB m s r ϑ < Real.pi := by
  have hpi_pos := Real.pi_pos
  have h2pi_pos := Real.two_pi_pos
  have hf_nn : (0 : ℝ) ≤ (f : ℝ) := by
    exact_mod_cast (Rat.mem_fareyFinset.mp hcons.1.left_mem).1.1
  have hg_half : (g : ℝ) ≤ 1 / 2 := by
    have : (g : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hcons.2.2
    simpa [Rat.cast_div] using this
  have hrat_eq : ∀ q₀ : ℚ, (q₀ : ℝ) = (q₀.num : ℝ) / (q₀.den : ℝ) := fun q₀ ↦ by
    simpa [Rat.cast_div] using congrArg (Rat.cast (K := ℝ)) q₀.num_div_den.symm
  by_cases hle : f.den ≤ g.den
  · simp only [orientFareyPair_of_le hle] at hϑ_lo hϑ_hi ⊢
    rw [← hrat_eq f] at hϑ_lo
    rw [← hrat_eq g] at hϑ_hi
    have hx_pos : 0 < ϑ / (2 * Real.pi) := lt_of_le_of_lt hf_nn hϑ_lo
    have hx_half : ϑ / (2 * Real.pi) < 1 / 2 := lt_of_lt_of_le hϑ_hi hg_half
    have hϑ_pos : 0 < ϑ := (div_pos_iff_of_pos_right h2pi_pos).mp hx_pos
    have hϑ_pi : ϑ < Real.pi := by
      have := (div_lt_iff₀ h2pi_pos).mp hx_half; linarith
    have hθ_eq : min ϑ (2 * Real.pi - ϑ) = ϑ := min_eq_left (by linarith)
    have hθ_lo : (f : ℝ) < min ϑ (2 * Real.pi - ϑ) / (2 * Real.pi) := by rwa [hθ_eq]
    have hθ_hi : min ϑ (2 * Real.pi - ϑ) / (2 * Real.pi) < (g : ℝ) := by rwa [hθ_eq]
    have hmod := candidateModulus_eq_of_between hn hcons hθ_lo hθ_hi
    have hbud := angle_budget hn hcons hθ_lo hθ_hi
    simp only [orientFareyPair_of_le hle] at hmod hbud
    have hmul : 2 * Real.pi * (min ϑ (2 * Real.pi - ϑ) / (2 * Real.pi)) = ϑ := by
      rw [hθ_eq]; field_simp
    rw [hmul] at hmod hbud
    exact ⟨by rw [hθ_eq]; exact ⟨hϑ_pos, hϑ_pi⟩, hθ_lo, hθ_hi,
      hmod, hbud.2.2.2.1, hbud.2.2.2.2.1, hbud.2.2.2.2.2.1⟩
  · have hlt : g.den < f.den := lt_of_not_ge hle
    simp only [orientFareyPair_of_lt hlt] at hϑ_lo hϑ_hi ⊢
    rw [← hrat_eq (1 - g), Rat.cast_sub, Rat.cast_one] at hϑ_lo
    rw [← hrat_eq (1 - f), Rat.cast_sub, Rat.cast_one] at hϑ_hi
    have hx_gt_half : 1 / 2 < ϑ / (2 * Real.pi) := by linarith
    have hx_lt_one : ϑ / (2 * Real.pi) < 1 := by linarith
    have hϑ_gt_pi : Real.pi < ϑ := by
      have := (lt_div_iff₀ h2pi_pos).mp hx_gt_half; linarith
    have hϑ_lt_2pi : ϑ < 2 * Real.pi := by
      have := (div_lt_iff₀ h2pi_pos).mp hx_lt_one; linarith
    have hθ_eq : min ϑ (2 * Real.pi - ϑ) = 2 * Real.pi - ϑ := min_eq_right (by linarith)
    have hf_lt : (f : ℝ) < min ϑ (2 * Real.pi - ϑ) / (2 * Real.pi) := by
      rw [hθ_eq, show (2 * Real.pi - ϑ) / (2 * Real.pi) = 1 - ϑ / (2 * Real.pi) by field_simp]
      linarith
    have hg_gt : min ϑ (2 * Real.pi - ϑ) / (2 * Real.pi) < (g : ℝ) := by
      rw [hθ_eq, show (2 * Real.pi - ϑ) / (2 * Real.pi) = 1 - ϑ / (2 * Real.pi) by field_simp]
      linarith
    have hmod := candidateModulus_eq_of_between hn hcons hf_lt hg_gt
    have hbud := angle_budget hn hcons hf_lt hg_gt
    simp only [orientFareyPair_of_lt hlt] at hmod hbud
    have hmul : 2 * Real.pi * (1 - min ϑ (2 * Real.pi - ϑ) / (2 * Real.pi)) = ϑ := by
      rw [hθ_eq]; field_simp; ring
    rw [hmul] at hmod hbud
    exact ⟨by rw [hθ_eq]; exact ⟨by linarith, by linarith⟩, hf_lt, hg_gt,
      hmod, hbud.2.2.2.1, hbud.2.2.2.2.1, hbud.2.2.2.2.2.1⟩

private lemma product_eq_of_isRoot_realizingMatrix {m q s : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hs : (m - 1) * q < s) {β : Fin m → ℝ} {ω : ℂ} (hω : ω ≠ 0)
    (hroot : ((realizingMatrix m q s β).map Complex.ofReal).charpoly.IsRoot ω) :
    ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) * ∏ j : Fin m, (ω ^ q - (β j : ℂ)) =
      ∏ j : Fin m, ((1 - β j : ℝ) : ℂ) := by
  let n₀ := max (m * q) s
  have hmap : (realizingMatrix m q s β).map Complex.ofReal =
      (realizingMatrix m q s β).map Complex.ofRealHom := by ext i j; rfl
  have heval : ω ^ (n₀ - m * q) * (∏ j : Fin m, (ω ^ q - (β j : ℂ))) -
      ω ^ (n₀ - s) * ∏ j : Fin m, ((1 - β j : ℝ) : ℂ) = 0 := by
    have hr := hroot
    rw [Polynomial.IsRoot, hmap, Matrix.charpoly_map, charpoly_realizingMatrix hm hq hs β] at hr
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod,
      Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_prod, Polynomial.eval_X,
      Polynomial.eval_C] at hr
    rw [Complex.ofReal_prod] at hr
    dsimp only [n₀]
    exact hr
  have hmq_le : m * q ≤ n₀ := le_max_left _ _
  have hs_le : s ≤ n₀ := le_max_right _ _
  have h1 : ω ^ ((s : ℤ) - (n₀ : ℤ)) * ω ^ (n₀ - m * q) =
      ω ^ ((s : ℤ) - (m : ℤ) * (q : ℤ)) := by
    rw [← zpow_natCast ω (n₀ - m * q), ← zpow_add₀ hω]
    congr 1
    zify [hmq_le]
    ring
  have h2 : ω ^ ((s : ℤ) - (n₀ : ℤ)) * ω ^ (n₀ - s) = 1 := by
    rw [← zpow_natCast ω (n₀ - s), ← zpow_add₀ hω]
    have hexp : (s : ℤ) - (n₀ : ℤ) + ((n₀ - s : ℕ) : ℤ) = 0 := by
      zify [hs_le]; ring
    rw [hexp, zpow_zero]
  have hmul := congrArg (ω ^ ((s : ℤ) - (n₀ : ℤ)) * ·) heval
  rw [mul_zero, mul_sub, ← mul_assoc, h1, ← mul_assoc, h2, one_mul, sub_eq_zero] at hmul
  exact hmul

/-- **Equality condition in the independent family (`cor:family-equality`)**: for `4 ≤ n` and
consecutive `f < g` in `fareyPos n` oriented via `orientFareyPair`, any root `ω = ρ e^{iϑ}`
(`0 < ρ < 1`, `p/q < ϑ/(2π) < r/s`) of `realizingMatrix m q s β` (`β_j ∈ [0, 1)`) satisfying the
real argument identity satisfies `ρ ≤ K_n(θ)` (`θ = min ϑ (2π - ϑ)`), with equality iff all
`β_j` are equal, in which case every `β_j = β_*`. Conversely, setting every `β_j = β_*` gives a
tuple in `(0, 1)^m` whose matrix has `K_n(θ) e^{iϑ}` as a root and satisfies the real argument
identity. -/
theorem family_equality {n : ℕ} (hn : 4 ≤ n) {f g : ℚ}
    (hcons : IsConsecutiveFareyPos n f g) :
    let d := orientFareyPair f g 0
    let p := d.1; let q := d.2.1; let r := d.2.2.1; let s := d.2.2.2.1
    let m := arcM n q
    (∀ {β : Fin m → ℝ}, (∀ j : Fin m, β j ∈ Set.Ico (0 : ℝ) 1) →
      ∀ {ρ ϑ : ℝ}, 0 < ρ → ρ < 1 →
      (p : ℝ) / q < ϑ / (2 * Real.pi) → ϑ / (2 * Real.pi) < (r : ℝ) / s →
      let ω : ℂ := (ρ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)
      let θ : ℝ := min ϑ (2 * Real.pi - ϑ)
      ((realizingMatrix m q s β).map Complex.ofReal).charpoly.IsRoot ω →
      ((s : ℝ) - (m : ℝ) * q) * ϑ + ∑ j : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) =
        2 * Real.pi * ((r : ℝ) - (m : ℝ) * p) →
      θ ∈ Set.Ioo 0 Real.pi ∧
        ρ ≤ candidateModulus n θ ∧
        (ρ = candidateModulus n θ ↔ ∀ j k : Fin m, β j = β k) ∧
        (ρ = candidateModulus n θ → ∀ j : Fin m,
          β j = branchBeta q (arcA q p ϑ) (arcB m s r ϑ) (candidateModulus n θ))) ∧
    (∀ {ϑ : ℝ},
      (p : ℝ) / q < ϑ / (2 * Real.pi) → ϑ / (2 * Real.pi) < (r : ℝ) / s →
      let θ : ℝ := min ϑ (2 * Real.pi - ϑ)
      let βstar : ℝ := branchBeta q (arcA q p ϑ) (arcB m s r ϑ) (candidateModulus n θ)
      let β : Fin m → ℝ := fun _ ↦ βstar
      let ω : ℂ := (candidateModulus n θ : ℂ) * Complex.exp ((ϑ : ℂ) * Complex.I)
      (∀ j : Fin m, β j ∈ Set.Ioo (0 : ℝ) 1) ∧
        ((realizingMatrix m q s β).map Complex.ofReal).charpoly.IsRoot ω ∧
        ((s : ℝ) - (m : ℝ) * q) * ϑ + ∑ j : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) =
          2 * Real.pi * ((r : ℝ) - (m : ℝ) * p)) := by
  have hlt_mid : (f : ℝ) < ((f : ℝ) + (g : ℝ)) / 2 := by
    linarith [Rat.cast_lt (K := ℝ).mpr hcons.1.lt]
  have hgt_mid : ((f : ℝ) + (g : ℝ)) / 2 < (g : ℝ) := by
    linarith [Rat.cast_lt (K := ℝ).mpr hcons.1.lt]
  have hspec := orientFareyPair_spec (by omega) hcons hlt_mid hgt_mid
  dsimp only at hspec
  have hor_eq : (orientFareyPair f g 0).1 =
        (orientFareyPair f g (((f : ℝ) + (g : ℝ)) / 2)).1 ∧
      (orientFareyPair f g 0).2.1 =
        (orientFareyPair f g (((f : ℝ) + (g : ℝ)) / 2)).2.1 ∧
      (orientFareyPair f g 0).2.2.1 =
        (orientFareyPair f g (((f : ℝ) + (g : ℝ)) / 2)).2.2.1 ∧
      (orientFareyPair f g 0).2.2.2.1 =
        (orientFareyPair f g (((f : ℝ) + (g : ℝ)) / 2)).2.2.2.1 := by
    by_cases hle : f.den ≤ g.den
    · simp [orientFareyPair_of_le hle]
    · simp [orientFareyPair_of_lt (lt_of_not_ge hle)]
  rcases hspec with ⟨hq_pos, hqs, _, _, _, hdet, _, _, _, _, _, _, hm_pos, hms⟩
  rw [← hor_eq.2.1] at hq_pos hqs hm_pos hms
  rw [← hor_eq.2.2.2] at hqs hms
  rw [← hor_eq.1, ← hor_eq.2.1, ← hor_eq.2.2.1, ← hor_eq.2.2.2] at hdet
  set d := orientFareyPair f g 0
  set p := d.1; set q := d.2.1; set r := d.2.2.1; set s := d.2.2.2.1
  set m := arcM n q
  have hs_pos : 0 < s := lt_trans hq_pos hqs
  constructor
  · intro β hβ ρ ϑ hρ0 hρ1 hϑ_lo hϑ_hi ω θ hroot hphase
    obtain ⟨hθ_mem, _, _, hmod, hA_pos, hB_pos, hAB⟩ :=
      farey_theta_properties (by omega) hcons hϑ_lo hϑ_hi
    have hω_ne : ω ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne') (Complex.exp_ne_zero _)
    have hprod := product_eq_of_isRoot_realizingMatrix hm_pos hq_pos hms hω_ne hroot
    have hbound := modulus_bound_of_product_phase hq_pos hqs hm_pos hdet hϑ_lo hϑ_hi hAB
      hρ0 hρ1 rfl hβ hprod hphase
    dsimp only at hbound
    have hroot_eq_iff := candidateRoot_eq_iff hq_pos hs_pos hm_pos hA_pos hB_pos hAB hρ0.le
    have hρ_eq_iff : ρ = candidateModulus n θ ↔ ∀ j k : Fin m, β j = β k := by
      rw [hmod, eq_comm, hroot_eq_iff, hbound.2.1]
    refine ⟨hθ_mem, by rw [hmod]; exact hbound.2.2, hρ_eq_iff, fun hρ_eq j ↦ ?_⟩
    have hconst : ∀ k : Fin m, β k = β j := fun k ↦ (hρ_eq_iff.mp hρ_eq) k j
    have hsum_arg : ∑ k : Fin m, Complex.arg (ω ^ q - (β k : ℂ)) =
        (m : ℝ) * Complex.arg (ω ^ q - (β j : ℂ)) := by
      calc ∑ k : Fin m, Complex.arg (ω ^ q - (β k : ℂ))
          = ∑ _k : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hconst k]
        _ = (m : ℝ) * Complex.arg (ω ^ q - (β j : ℂ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    set A := arcA q p ϑ; set B := arcB m s r ϑ
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : m ≠ 0)
    have hu_eq : Complex.arg (ω ^ q - (β j : ℂ)) = A + B := by
      have h1 : (m : ℝ) * (A + B) = 2 * Real.pi * ((r : ℝ) - (m : ℝ) * p) -
          ((s : ℝ) - (m : ℝ) * q) * ϑ := by
        dsimp only [A, B]; rw [arcA_def, arcB_def]; field_simp; ring
      have h2 : (m : ℝ) * Complex.arg (ω ^ q - (β j : ℂ)) =
          2 * Real.pi * ((r : ℝ) - (m : ℝ) * p) - ((s : ℝ) - (m : ℝ) * q) * ϑ := by
        linarith [hphase, hsum_arg]
      exact mul_left_cancel₀ hmR (h2.trans h1.symm)
    obtain ⟨_, hw_re, hw_im, hw_im_pos, _⟩ :=
      omega_pow_q_props (p := p) (q := q) hρ0 hA_pos (by linarith)
    set R : ℝ := ‖ω ^ q - (β j : ℂ)‖
    have hfac : ω ^ q - (β j : ℂ) =
        (R : ℂ) * Complex.exp (((A + B : ℝ) : ℂ) * Complex.I) := by
      rw [← hu_eq]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
    have him_eq : ρ ^ q * Real.sin A = R * Real.sin (A + B) := by
      have him := congrArg Complex.im hfac
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im] at him
      simpa [ω, A, hw_im] using him
    have hre_eq : ρ ^ q * Real.cos A - β j = R * Real.cos (A + B) := by
      have hre := congrArg Complex.re hfac
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re] at hre
      simpa [ω, A, hw_re] using hre
    have hsAB_pos := Real.sin_pos_of_pos_of_lt_pi (add_pos hA_pos hB_pos) hAB
    have hR_eq : R = ρ ^ q * Real.sin A / Real.sin (A + B) :=
      (eq_div_iff hsAB_pos.ne').mpr him_eq.symm
    have hsinB : Real.sin B =
        Real.sin (A + B) * Real.cos A - Real.cos (A + B) * Real.sin A := by
      nth_rw 1 [show B = (A + B) - A by ring, Real.sin_sub]
    rw [← hρ_eq, branchBeta_def]
    calc β j = ρ ^ q * Real.cos A - R * Real.cos (A + B) := by linarith
      _ = ρ ^ q * Real.cos A - (ρ ^ q * Real.sin A / Real.sin (A + B)) * Real.cos (A + B) := by
          rw [hR_eq]
      _ = ρ ^ q * (Real.sin (A + B) * Real.cos A - Real.cos (A + B) * Real.sin A) /
            Real.sin (A + B) := by field_simp [hsAB_pos.ne']
      _ = ρ ^ q * Real.sin B / Real.sin (A + B) := by rw [hsinB]
  · intro ϑ hϑ_lo hϑ_hi θ βstar β ω
    obtain ⟨_, _, _, hmod, hA_pos, hB_pos, hAB⟩ :=
      farey_theta_properties (by omega) hcons hϑ_lo hϑ_hi
    have hres := equal_parameters_factor_resolution hq_pos hs_pos hm_pos hA_pos hB_pos hAB
    dsimp only at hres
    have hρ_mem := candidateRoot_mem_Ioo hq_pos hs_pos hm_pos hA_pos hB_pos hAB
    have hω_eq : ω = (candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ) : ℂ) *
        Complex.exp ((ϑ : ℂ) * Complex.I) := by
      dsimp only [ω]; rw [hmod]
    have hβ_eq : βstar = branchBeta q (arcA q p ϑ) (arcB m s r ϑ)
        (candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ)) := by
      dsimp only [βstar]; rw [hmod]
    have hω_ne : ω ≠ 0 := by
      rw [hω_eq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ_mem.1.ne') (Complex.exp_ne_zero _)
    have hβ_mem : βstar ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hβ_eq]; exact hres.2.1
    have hα_eq : (branchAlpha s m (arcA q p ϑ) (arcB m s r ϑ)
        (candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ)) : ℂ) = ((1 - βstar : ℝ) : ℂ) := by
      congr 1; rw [hβ_eq]; linarith [hres.2.2.1]
    have hito : ω ^ s * (ω ^ q - (βstar : ℂ)) ^ m =
        ((1 - βstar : ℝ) : ℂ) ^ m * ω ^ (m * q) := by
      rw [hω_eq, ← hα_eq, hβ_eq]; exact hres.2.2.2.2.2.1
    have hsparse := (sparse_realization hm_pos hq_pos hms hβ_mem).2 ω hω_ne hito
    have hsum_arg : ∑ j : Fin m, Complex.arg (ω ^ q - (β j : ℂ)) =
        (m : ℝ) * Complex.arg (ω ^ q - (βstar : ℂ)) := by
      dsimp only [β]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine ⟨fun _ ↦ hβ_mem, hsparse.1, ?_⟩
    rw [hsum_arg, hω_eq, hβ_eq]
    exact hres.2.2.2.2.2.2.2

/-! ### Endpoint Matrix Limits -/

/-- Endpoint limits of the equal-parameter matrix branch (`TeX L2786–2801`): when `3 ≤ s` and
`3 ≤ m * q`, `A(β_*(ϑ) 1)` converges entrywise to `A(1)` as `ϑ ↓ 2π p / q` and to `A(0)` as
`ϑ ↑ 2π r / s`. -/
theorem tendsto_realizingMatrix_beta_endpoints {p r : ℤ} {q s m : ℕ}
    (hq : 0 < q) (hqs : q < s) (hm : 0 < m) (hdet : r * (q : ℤ) - p * (s : ℤ) = 1)
    (hs3 : 3 ≤ s) (hmq3 : 3 ≤ m * q) :
    let a := 2 * Real.pi * (p : ℝ) / q
    let b := 2 * Real.pi * (r : ℝ) / s
    let β : ℝ → ℝ := fun ϑ ↦
      branchBeta q (arcA q p ϑ) (arcB m s r ϑ)
        (candidateRoot q s m (arcA q p ϑ) (arcB m s r ϑ))
    Filter.Tendsto (fun ϑ ↦ realizingMatrix m q s (fun _ ↦ β ϑ)) (𝓝[>] a)
        (𝓝 (realizingMatrix m q s (fun _ ↦ 1))) ∧
      Filter.Tendsto (fun ϑ ↦ realizingMatrix m q s (fun _ ↦ β ϑ)) (𝓝[<] b)
        (𝓝 (realizingMatrix m q s (fun _ ↦ 0))) := by
  obtain ⟨hleft, hright⟩ := tendsto_beta_branch_endpoints hq hqs hm hdet hs3 hmq3
  have hcont : Continuous fun c : ℝ ↦ realizingMatrix m q s (fun _ ↦ c) :=
    (continuous_realizingMatrix m q s).comp (continuous_pi fun _ ↦ continuous_id)
  exact ⟨(hcont.continuousAt (x := (1 : ℝ))).tendsto.comp hleft,
    (hcont.continuousAt (x := (0 : ℝ))).tendsto.comp hright⟩

end Papers.arxiv_2609_26058
