module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danny Hermelin, Dvir Shabtay, "Fast
   Makespan Minimization via Short ILPs", arXiv:2602.06514, https://arxiv.org/abs/2602.06514.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_06514/README.md.
-/

public import Papers.arxiv_2602_06514.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sound Results for Short ILP Formulations (`ILP_1` – `ILP_6`)

This module proves all mathematically sound statements from Sections 3–6 of Danny Hermelin and
Dvir Shabtay, *Fast Makespan Minimization via Short ILPs* (`arXiv:2602.06514`), including:

* Forward soundness of `ILP_1`, `ILP_2`, `ILP_3`, `ILP_4`, and `ILP_5`.
* Base-`n` equality uniqueness (`ilpObjective x = 0 ↔ ∀ j, ∑ i, x i j = 1`, `main.tex:296-298`).
* The first exchange-step inequality of Lemma 1 (`j₁ < j₂`, `main.tex:317-321`) and exact
  sharpness showing Lemma 1 holds for all `n ≤ 3` (whereas `n = 4` fails in `Refutations.lean`).
* The Earliest Release Date (ERD) scheduling characterization (`main.tex:372`) with the exact
  speed-scaled bound `q_i (C - r^{(k)})`, together with a concrete counterexample to the literal
  unscaled RHS `q_i C - r^{(k)}` printed at `main.tex:394,411` when `q_i ≠ 1`.
* The restricted-assignment type-count bound `t_# ≤ 2^m - 1` (`main.tex:470`).
* Bidirectional equivalence between `R2 || C_max` and `ILP_6`, explicit reduction of `ILP_6` to
  `ILP-bounded` with `M = 2` rows and `a_max ≤ max 1 p_max` (`main.tex:501-512`), and a witness
  showing binary constraints cannot be relaxed (`main.tex:509`).
-/

public section

namespace Papers.arxiv_2602_06514

open Finset

/-! ## Forward Soundness of `ILP_1` – `ILP_5` -/

/-- Any unit-column matrix has `ilpObjective x = 0`. -/
theorem ilpObjective_eq_zero_of_unit_cols {M n : ℕ} {x : Fin M → Fin n → ℕ}
    (hassign : ∀ j : Fin n, ∑ i : Fin M, x i j = 1) :
    ilpObjective x = 0 := by
  rw [ilpObjective_eq_zero_iff_nat]
  simp [hassign]

/-- Forward soundness of `ILP_1`: any feasible `ILP_0` solution yields an `ILP_1` solution with
`Z(x) = 0`. -/
theorem ilp1_of_ilp0Related {m n : ℕ} {p : Fin n → ℕ} {q : Fin m → ℕ} {C : ℕ}
    {x : Fin m → Fin n → ℕ} (hx : ILP0RelatedFeasible p q C x) :
    ∃ s : Fin m → ℕ, ILP1Feasible p q C x s ∧ ilpObjective x = 0 := by
  refine ⟨fun i => q i * C - ∑ j : Fin n, p j * x i j, ⟨?_, fun i => ?_⟩,
    ilpObjective_eq_zero_of_unit_cols hx.assign⟩
  · rw [Finset.sum_comm]
    simp [hx.assign]
  · exact Nat.add_sub_of_le (hx.machineLoad i)

/-- Forward soundness of `ILP_2`: any capacity-feasible schedule yields an `ILP_2` solution with
`Z(x) = 0`. -/
theorem ilp2_of_capFeasible {m n : ℕ} {p : Fin n → ℕ} {q b : Fin m → ℕ} {C : ℕ}
    {σ : Fin n → Fin m} (hσ : capFeasible p q b C σ) :
    ∃ x s sCap, ILP2Feasible p q b C x s sCap ∧ ilpObjective x = 0 := by
  obtain ⟨hrel, hcap⟩ := (capFeasible_iff p q b C σ).1 hσ
  have hx0 : ILP0RelatedFeasible p q C (scheduleIndicator σ) :=
    ⟨scheduleIndicator_le_one σ, sum_scheduleIndicator_eq_one σ,
      fun i => by rw [sum_mul_scheduleIndicator_eq_relatedLoad]; exact hrel i⟩
  obtain ⟨s, h1, hobj⟩ := ilp1_of_ilp0Related hx0
  refine ⟨scheduleIndicator σ, s, fun i => b i - ∑ j : Fin n, scheduleIndicator σ i j,
    ⟨h1, fun i => ?_⟩, hobj⟩
  rw [sum_scheduleIndicator_eq_card]
  exact Nat.add_sub_of_le (hcap i)

/-- Forward soundness of `ILP_3`: any feasible `ILP_0` solution with rejection yields an `ILP_3`
solution with `Z(x) = 0`. -/
theorem ilp3_of_ilp0Rej {m n : ℕ} {p w : Fin n → ℕ} {q : Fin m → ℕ} {C W : ℕ}
    {x : Fin (m + 1) → Fin n → ℕ} (hx : ILP0RejFeasible p w q C W x) :
    ∃ s : Fin (m + 1) → ℕ, ILP3Feasible p w q C W x s ∧ ilpObjective x = 0 := by
  let s : Fin (m + 1) → ℕ :=
    Fin.cons (W - ∑ j : Fin n, w j * x 0 j)
      (fun i => q i * C - ∑ j : Fin n, p j * x i.succ j)
  refine ⟨s, ⟨hx.binary, ?_, ?_, fun i => ?_⟩, ilpObjective_eq_zero_of_unit_cols hx.assign⟩
  · rw [Finset.sum_comm]
    simp [hx.assign]
  · exact Nat.add_sub_of_le hx.rejWeight
  · exact Nat.add_sub_of_le (hx.machineLoad i)

/-- Forward soundness of `ILP_5`: any eligible-machine schedule yields an `ILP_5` solution with
`Z(x) = 0`. -/
theorem ilp5_of_eligibleFeasible {m n tNum : ℕ} {p : Fin n → ℕ}
    {elig : Fin n → Finset (Fin m)} {tVals : Fin tNum → Finset (Fin m)} {C : ℕ}
    {σ : Fin n → Fin m} (hσ : eligibleFeasible p elig C σ) :
    ∃ x s, ILP5Feasible p elig tVals C x s ∧ ilpObjective x = 0 := by
  obtain ⟨helig, hload⟩ := (eligibleFeasible_iff p elig C σ).1 hσ
  let x := scheduleIndicator σ
  refine ⟨x, fun i => C - ∑ j : Fin n with i ∈ elig j, p j * x i j,
    ⟨fun i j hi => ?_, fun k => ?_, fun i => ?_⟩,
    ilpObjective_eq_zero_of_unit_cols (sum_scheduleIndicator_eq_one σ)⟩
  · have hne : σ j ≠ i := fun h => hi (h ▸ helig j)
    exact scheduleIndicator_of_ne σ hne
  · have hinner : ∀ j : Fin n, ∑ i ∈ elig j, x i j = 1 := fun j =>
      sum_scheduleIndicator_mem σ (helig j)
    simp [hinner]
  · have hle : ∑ j : Fin n with i ∈ elig j, p j * x i j ≤ relatedLoad p σ i := by
      rw [← sum_mul_scheduleIndicator_eq_relatedLoad p σ i]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact Nat.add_sub_of_le (hle.trans (hload i))

/-! ## Base-`n` Equality Uniqueness and First Exchange Step of Lemma 1 -/

private lemma geom_sum_lt_two_mul_pow {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), n ^ (j + 1) < 2 * n ^ (k + 1) := by
  induction k with
  | zero =>
    simp
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hmul : 2 * n ^ (k + 1) ≤ n * n ^ (k + 1) := Nat.mul_le_mul_right _ hn
    have hpow : n ^ (k + 1 + 1) = n * n ^ (k + 1) := by rw [pow_succ, mul_comm]
    omega

/-- Helper: weighted sum over `j < j₀` with integer multiplicities bounded in sum by `n` is
strictly smaller than `∑_{j ≤ j₀} n^(j+1)`. -/
private lemma prefix_weighted_lt_all_ones {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℕ)
    (hy_sum : ∑ j : Fin n, y j = n) (j₀ : Fin n) (hj₀ : y j₀ = 0)
    (hgt : ∀ j : Fin n, j₀ < j → y j = 1) :
    ∑ j : Fin n, n ^ (j.val + 1) * y j < ∑ j : Fin n, n ^ (j.val + 1) := by
  have hsplit_lhs :
      ∑ j : Fin n, n ^ (j.val + 1) * y j =
        (∑ j : Fin n with j < j₀, n ^ (j.val + 1) * y j) +
        (∑ j : Fin n with j₀ < j, n ^ (j.val + 1) * y j) := by
    have hpart :
        ∑ j : Fin n, n ^ (j.val + 1) * y j =
          (∑ j : Fin n with j < j₀, n ^ (j.val + 1) * y j) +
          ∑ j : Fin n with ¬ j < j₀, n ^ (j.val + 1) * y j :=
      (Finset.sum_filter_add_sum_filter_not univ (fun j => j < j₀) _).symm
    rw [hpart]
    congr 1
    have herase :
        (univ.filter fun j : Fin n => ¬ j < j₀) =
          insert j₀ (univ.filter fun j : Fin n => j₀ < j) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      omega
    rw [herase, Finset.sum_insert (by simp), hj₀, mul_zero, zero_add]
  have hsplit_rhs :
      ∑ j : Fin n, n ^ (j.val + 1) =
        (∑ j : Fin n with j < j₀, n ^ (j.val + 1)) + n ^ (j₀.val + 1) +
        (∑ j : Fin n with j₀ < j, n ^ (j.val + 1)) := by
    have hpart :
        ∑ j : Fin n, n ^ (j.val + 1) =
          (∑ j : Fin n with j < j₀, n ^ (j.val + 1)) +
          ∑ j : Fin n with ¬ j < j₀, n ^ (j.val + 1) :=
      (Finset.sum_filter_add_sum_filter_not univ (fun j => j < j₀) _).symm
    rw [hpart, add_assoc]
    congr 1
    have herase :
        (univ.filter fun j : Fin n => ¬ j < j₀) =
          insert j₀ (univ.filter fun j : Fin n => j₀ < j) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      omega
    rw [herase, Finset.sum_insert (by simp)]
  have htail :
      ∑ j : Fin n with j₀ < j, n ^ (j.val + 1) * y j =
        ∑ j : Fin n with j₀ < j, n ^ (j.val + 1) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hgt j (mem_filter.mp hj).2, mul_one]
  rw [hsplit_lhs, hsplit_rhs, htail]
  suffices hlt :
      ∑ j : Fin n with j < j₀, n ^ (j.val + 1) * y j <
        (∑ j : Fin n with j < j₀, n ^ (j.val + 1)) + n ^ (j₀.val + 1) by omega
  by_cases hj0 : j₀.val = 0
  · have hemp : (univ.filter fun j : Fin n => j < j₀) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hlt
      exact absurd (Nat.lt_of_lt_of_eq hlt hj0) (Nat.not_lt_zero _)
    rw [hemp, Finset.sum_empty, Finset.sum_empty, zero_add]
    exact Nat.pow_pos (by omega)
  · have hpos0 : (⟨0, by omega⟩ : Fin n) ∈ univ.filter (fun j : Fin n => j < j₀) := by
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
      omega
    have hrhs_pos : 0 < ∑ j : Fin n with j < j₀, n ^ (j.val + 1) := by
      have h1 : n ^ 1 ≤ ∑ j : Fin n with j < j₀, n ^ (j.val + 1) :=
        Finset.single_le_sum (f := fun j : Fin n => n ^ (j.val + 1))
          (fun _ _ => Nat.zero_le _) hpos0
      have : 0 < n ^ 1 := Nat.pow_pos (by omega)
      omega
    have hbound : ∑ j : Fin n with j < j₀, n ^ (j.val + 1) * y j ≤ n ^ (j₀.val + 1) := by
      calc ∑ j : Fin n with j < j₀, n ^ (j.val + 1) * y j
          ≤ ∑ j : Fin n with j < j₀, n ^ j₀.val * y j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt : j.val + 1 ≤ j₀.val := (mem_filter.mp hj).2
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hlt)
        _ = n ^ j₀.val * ∑ j : Fin n with j < j₀, y j := (Finset.mul_sum _ _ _).symm
        _ ≤ n ^ j₀.val * n := by
            refine Nat.mul_le_mul_left _ ?_
            calc ∑ j : Fin n with j < j₀, y j ≤ ∑ j : Fin n, y j :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
              _ = n := hy_sum
        _ = n ^ (j₀.val + 1) := by rw [pow_succ]
    omega

/-- Base-`n` equality uniqueness (`main.tex:296-298`): under `∑_i ∑_j x_{i,j} = n`, the
objective `Z(x) = 0` holds if and only if `∑_i x_{i,j} = 1` for every job `j`. -/
theorem ilpObjective_eq_zero_iff {m n : ℕ} {x : Fin m → Fin n → ℕ}
    (htotal : ∑ i : Fin m, ∑ j : Fin n, x i j = n) :
    ilpObjective x = 0 ↔ ∀ j : Fin n, ∑ i : Fin m, x i j = 1 := by
  constructor
  · intro hobj
    let y : Fin n → ℕ := fun j => ∑ i : Fin m, x i j
    have hy_sum : ∑ j : Fin n, y j = n := by
      simpa only [y] using (Finset.sum_comm.symm.trans htotal)
    have hnat : ∑ j : Fin n, n ^ (j.val + 1) * y j = ∑ j : Fin n, n ^ (j.val + 1) :=
      (ilpObjective_eq_zero_iff_nat x).1 hobj
    by_cases hn2 : n < 2
    · intro j
      have hjlt := j.isLt
      have hn1 : n = 1 := by omega
      subst hn1
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      simpa [y] using hy_sum
    · have hn : 2 ≤ n := by omega
      by_contra hnot
      push Not at hnot
      let bad : Finset (Fin n) := univ.filter fun j => y j ≠ 1
      have hbad : bad.Nonempty := by
        obtain ⟨j, hj⟩ := hnot
        exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
      let j₀ := bad.max' hbad
      have hj₀_mem : j₀ ∈ bad := Finset.max'_mem bad hbad
      have hj₀_ne : y j₀ ≠ 1 := (mem_filter.mp hj₀_mem).2
      have hgt : ∀ j : Fin n, j₀ < j → y j = 1 := by
        intro j hj
        by_contra hne
        have hle : j ≤ j₀ := Finset.le_max' bad j (mem_filter.mpr ⟨mem_univ j, hne⟩)
        exact not_lt_of_ge hle hj
      by_cases hj₀0 : y j₀ = 0
      · have hlt := prefix_weighted_lt_all_ones hn y hy_sum j₀ hj₀0 hgt
        omega
      · have hj₀2 : 2 ≤ y j₀ := by omega
        have htail_eq :
            ∑ j : Fin n with j₀ < j, n ^ (j.val + 1) * y j =
              ∑ j : Fin n with j₀ < j, n ^ (j.val + 1) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hgt j (mem_filter.mp hj).2, mul_one]
        have hlhs_ge :
            2 * n ^ (j₀.val + 1) + (∑ j : Fin n with j₀ < j, n ^ (j.val + 1)) ≤
              ∑ j : Fin n, n ^ (j.val + 1) * y j := by
          have hsub :
              insert j₀ (univ.filter fun j : Fin n => j₀ < j) ⊆ univ := subset_univ _
          calc 2 * n ^ (j₀.val + 1) + ∑ j : Fin n with j₀ < j, n ^ (j.val + 1)
              ≤ n ^ (j₀.val + 1) * y j₀ +
                  ∑ j : Fin n with j₀ < j, n ^ (j.val + 1) * y j := by
                rw [htail_eq]
                have := Nat.mul_le_mul_left (n ^ (j₀.val + 1)) hj₀2
                linarith
            _ = ∑ j ∈ insert j₀ (univ.filter fun j : Fin n => j₀ < j),
                  n ^ (j.val + 1) * y j := by
                rw [Finset.sum_insert (by simp)]
            _ ≤ ∑ j : Fin n, n ^ (j.val + 1) * y j :=
                Finset.sum_le_sum_of_subset hsub
        have hrhs_lt :
            ∑ j : Fin n, n ^ (j.val + 1) <
              2 * n ^ (j₀.val + 1) + ∑ j : Fin n with j₀ < j, n ^ (j.val + 1) := by
          have hpart :
              ∑ j : Fin n, n ^ (j.val + 1) =
                (∑ j : Fin n with j ≤ j₀, n ^ (j.val + 1)) +
                ∑ j : Fin n with j₀ < j, n ^ (j.val + 1) := by
            have h := (Finset.sum_filter_add_sum_filter_not univ (fun j => j ≤ j₀)
              (fun j : Fin n => n ^ (j.val + 1))).symm
            rw [h]
            congr 1
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext j
            simp [not_le]
          rw [hpart]
          have hpref :
              ∑ j : Fin n with j ≤ j₀, n ^ (j.val + 1) =
                ∑ k ∈ Finset.range (j₀.val + 1), n ^ (k + 1) := by
            refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
            · intro j hj
              simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hj
              simp only [mem_range]
              omega
            · intro a _ b _ hab
              exact Fin.ext hab
            · intro k hk
              simp only [mem_range] at hk
              refine ⟨⟨k, by omega⟩, ?_, rfl⟩
              simp only [mem_filter, mem_univ, true_and, Fin.le_def]
              omega
            · intro _ _
              rfl
          rw [hpref]
          have hgeom := geom_sum_lt_two_mul_pow hn j₀.val
          omega
        omega
  · exact ilpObjective_eq_zero_of_unit_cols

/-- Sound first step of Lemma 1 (`main.tex:317-321`): whenever `∑_i ∑_j x_{i,j} = n`,
`Z(x) ≥ 0`, and some column sum differs from `1`, there exist a largest zero column `j₁` and a
largest `> 1` column `j₂`, and they necessarily satisfy `j₁ < j₂`. -/
theorem ilp1_largest_zero_lt_largest_gt_one {m n : ℕ} {x : Fin m → Fin n → ℕ}
    (htotal : ∑ i : Fin m, ∑ j : Fin n, x i j = n)
    (hobj : 0 ≤ ilpObjective x)
    (hnot : ∃ j : Fin n, ∑ i : Fin m, x i j ≠ 1) :
    ∃ j₁ j₂ : Fin n,
      (∑ i : Fin m, x i j₁ = 0) ∧ (1 < ∑ i : Fin m, x i j₂) ∧
      (∀ j : Fin n, j₁ < j → ∑ i : Fin m, x i j ≠ 0) ∧
      (∀ j : Fin n, j₂ < j → ∑ i : Fin m, x i j ≤ 1) ∧
      j₁ < j₂ := by
  let y : Fin n → ℕ := fun j => ∑ i : Fin m, x i j
  have hy_sum : ∑ j : Fin n, y j = n := by
    simpa only [y] using (Finset.sum_comm.symm.trans htotal)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := hnot
    have hjlt := j.isLt
    have hn1 : n = 1 := by omega
    subst hn1
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    exact hj (by simpa [y] using hy_sum)
  have hzero_ex : ∃ j : Fin n, y j = 0 := by
    by_contra hall
    push Not at hall
    have hge1 : ∀ j : Fin n, 1 ≤ y j := fun j => Nat.pos_of_ne_zero (hall j)
    obtain ⟨j₀, hj₀⟩ := hnot
    have hj₀' : y j₀ ≠ 1 := hj₀
    have hgt1 : 2 ≤ y j₀ := by have := hge1 j₀; omega
    have hsum_gt : n < ∑ j : Fin n, y j := by
      have h1 : ∑ j ∈ univ.erase j₀, 1 ≤ ∑ j ∈ univ.erase j₀, y j :=
        Finset.sum_le_sum fun j _ => hge1 j
      have h2 := Finset.add_sum_erase univ y (mem_univ j₀)
      simp only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ j₀), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at h1
      omega
    omega
  have hgt1_ex : ∃ j : Fin n, 1 < y j := by
    by_contra hall
    push Not at hall
    have hle1 : ∀ j : Fin n, y j ≤ 1 := fun j => hall j
    obtain ⟨j₀, hj₀⟩ := hnot
    have hj₀' : y j₀ ≠ 1 := hj₀
    have h0 : y j₀ = 0 := by have := hle1 j₀; omega
    have hsum_lt : ∑ j : Fin n, y j < n := by
      have h1 : ∑ j ∈ univ.erase j₀, y j ≤ ∑ j ∈ univ.erase j₀, 1 :=
        Finset.sum_le_sum fun j _ => hle1 j
      have h2 := Finset.add_sum_erase univ y (mem_univ j₀)
      simp only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ j₀), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at h1
      omega
    omega
  let S0 : Finset (Fin n) := univ.filter fun j => y j = 0
  let S2 : Finset (Fin n) := univ.filter fun j => 1 < y j
  have hS0 : S0.Nonempty := by
    obtain ⟨j, hj⟩ := hzero_ex
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  have hS2 : S2.Nonempty := by
    obtain ⟨j, hj⟩ := hgt1_ex
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  let j₁ := S0.max' hS0
  let j₂ := S2.max' hS2
  have hj₁ : y j₁ = 0 := (mem_filter.mp (Finset.max'_mem S0 hS0)).2
  have hj₂ : 1 < y j₂ := (mem_filter.mp (Finset.max'_mem S2 hS2)).2
  have hmax1 : ∀ j : Fin n, j₁ < j → y j ≠ 0 := by
    intro j hj h0
    exact not_lt_of_ge (Finset.le_max' S0 j (mem_filter.mpr ⟨mem_univ j, h0⟩)) hj
  have hmax2 : ∀ j : Fin n, j₂ < j → y j ≤ 1 := by
    intro j hj
    by_contra hgt
    push Not at hgt
    exact not_lt_of_ge (Finset.le_max' S2 j (mem_filter.mpr ⟨mem_univ j, hgt⟩)) hj
  have hne : j₁ ≠ j₂ := by
    intro heq
    rw [heq] at hj₁
    omega
  have hlt : j₁ < j₂ := by
    by_contra hge
    have hj₂_lt : j₂ < j₁ := lt_of_le_of_ne (not_lt.mp hge) hne.symm
    have hall1 : ∀ j : Fin n, j₁ < j → y j = 1 := by
      intro j hj
      have h1 := hmax1 j hj
      have h2 := hmax2 j (hj₂_lt.trans hj)
      omega
    have hlt_nat := prefix_weighted_lt_all_ones hn2 y hy_sum j₁ hj₁ hall1
    have hge_nat : ∑ j : Fin n, n ^ (j.val + 1) ≤ ∑ j : Fin n, n ^ (j.val + 1) * y j :=
      (ilpObjective_nonneg_iff_nat x).1 hobj
    omega
  exact ⟨j₁, j₂, hj₁, hj₂, hmax1, hmax2, hlt⟩

/-! ## Sharpness of `n = 4`: Lemma 1 Holds for All `n ≤ 3` -/

/-- One SPT exchange step decreases `x i j₂` by 1 and increases `x i j₁` by 1 on a machine `i`
with `x i j₂ ≥ 1`, preserving `ILP1Feasible` whenever `j₁ ≤ j₂` and `Monotone p`. -/
private lemma ilp1_exchange_step {m n : ℕ} {p : Fin n → ℕ} {q : Fin m → ℕ} {C : ℕ}
    (hp : Monotone p) {x : Fin m → Fin n → ℕ} {s : Fin m → ℕ}
    (hx : ILP1Feasible p q C x s) (i₀ : Fin m) {j₁ j₂ : Fin n}
    (hlt : j₁ < j₂) (hpos : 1 ≤ x i₀ j₂) :
    let x' : Fin m → Fin n → ℕ := fun i j =>
      if i = i₀ then
        if j = j₁ then x i j + 1 else if j = j₂ then x i j - 1 else x i j
      else x i j
    ∃ s' : Fin m → ℕ, ILP1Feasible p q C x' s' ∧
      (∀ j, ∑ i, x' i j =
        if j = j₁ then (∑ i, x i j) + 1
        else if j = j₂ then (∑ i, x i j) - 1
        else ∑ i, x i j) := by
  intro x'
  have hne : j₁ ≠ j₂ := ne_of_lt hlt
  have hcol : ∀ j : Fin n, ∑ i : Fin m, x' i j =
      if j = j₁ then (∑ i, x i j) + 1
      else if j = j₂ then (∑ i, x i j) - 1
      else ∑ i, x i j := by
    intro j
    rw [← Finset.add_sum_erase _ _ (mem_univ i₀)]
    have her : ∑ i ∈ univ.erase i₀, x' i j = ∑ i ∈ univ.erase i₀, x i j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [x', (mem_erase.mp hi).1]
    rw [her]
    have hsplit := Finset.add_sum_erase univ (fun i => x i j) (mem_univ i₀)
    by_cases hj1 : j = j₁
    · subst hj1
      simp only [x', ↓reduceIte]
      omega
    · by_cases hj2 : j = j₂
      · subst hj2
        simp only [x', ↓reduceIte, hj1]
        omega
      · simp only [x', ↓reduceIte, hj1, hj2]
        exact hsplit
  have hload_le : ∀ i : Fin m, ∑ j : Fin n, p j * x' i j ≤ q i * C := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      have hpair : ({j₁, j₂} : Finset (Fin n)) ⊆ univ := subset_univ _
      have hsum_x :
          ∑ j : Fin n, p j * x i j =
            p j₁ * x i j₁ + p j₂ * x i j₂ + ∑ j ∈ univ \ {j₁, j₂}, p j * x i j := by
        rw [← Finset.sum_sdiff hpair, Finset.sum_pair hne]
        omega
      have hsum_x' :
          ∑ j : Fin n, p j * x' i j =
            p j₁ * (x i j₁ + 1) + p j₂ * (x i j₂ - 1) +
              ∑ j ∈ univ \ {j₁, j₂}, p j * x i j := by
        rw [← Finset.sum_sdiff hpair, Finset.sum_pair hne]
        have hsdiff :
            ∑ j ∈ univ \ {j₁, j₂}, p j * x' i j = ∑ j ∈ univ \ {j₁, j₂}, p j * x i j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := (mem_sdiff.mp hj).2
          simp only [mem_insert, mem_singleton, not_or] at hj'
          simp [x', hj'.1, hj'.2]
        rw [hsdiff]
        simp only [x', ↓reduceIte, hne.symm]
        omega
      have hp_le : p j₁ ≤ p j₂ := hp (le_of_lt hlt)
      have horig : ∑ j : Fin n, p j * x i j ≤ q i * C := by
        have := hx.machineLoad i
        omega
      have hstep : p j₁ * (x i j₁ + 1) + p j₂ * (x i j₂ - 1) ≤
          p j₁ * x i j₁ + p j₂ * x i j₂ := by
        have h1 : p j₂ * x i j₂ = p j₂ * (x i j₂ - 1) + p j₂ := by
          have := Nat.sub_add_cancel hpos
          calc p j₂ * x i j₂ = p j₂ * (x i j₂ - 1 + 1) := by rw [this]
            _ = p j₂ * (x i j₂ - 1) + p j₂ := by ring
        linarith
      omega
    · have heq : ∑ j : Fin n, p j * x' i j = ∑ j : Fin n, p j * x i j :=
        Finset.sum_congr rfl fun j _ => by simp [x', hi]
      have := hx.machineLoad i
      omega
  refine ⟨fun i => q i * C - ∑ j : Fin n, p j * x' i j,
    ⟨?_, fun i => Nat.add_sub_of_le (hload_le i)⟩, hcol⟩
  rw [Finset.sum_comm]
  have hsum_y : ∑ j : Fin n, ∑ i : Fin m, x i j = n := Finset.sum_comm.symm.trans hx.totalJobs
  have hpair : ({j₁, j₂} : Finset (Fin n)) ⊆ univ := subset_univ _
  rw [← Finset.sum_sdiff hpair, Finset.sum_pair hne]
  have hsdiff :
      ∑ j ∈ univ \ {j₁, j₂}, ∑ i : Fin m, x' i j =
        ∑ j ∈ univ \ {j₁, j₂}, ∑ i : Fin m, x i j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (mem_sdiff.mp hj).2
    simp only [mem_insert, mem_singleton, not_or] at hj'
    rw [hcol j]
    simp [hj'.1, hj'.2]
  rw [hsdiff, hcol j₁, hcol j₂]
  simp only [↓reduceIte, hne.symm]
  have hsplit := (Finset.sum_sdiff hpair (f := fun j => ∑ i : Fin m, x i j)).symm
  rw [Finset.sum_pair hne] at hsplit
  have hge1 : 1 ≤ ∑ i : Fin m, x i j₂ :=
    hpos.trans (Finset.single_le_sum (f := fun i => x i j₂)
      (fun _ _ => Nat.zero_le _) (mem_univ i₀))
  omega

/-- Helper: if a `ℕ`-matrix has `∑_i x_{i,j} = 1` for all `j`, it is binary and satisfies
`ILP0RelatedFeasible`. -/
private lemma ilp0Related_of_ilp1_unit_cols {m n : ℕ} {p : Fin n → ℕ} {q : Fin m → ℕ} {C : ℕ}
    {x : Fin m → Fin n → ℕ} {s : Fin m → ℕ} (hx : ILP1Feasible p q C x s)
    (hunit : ∀ j : Fin n, ∑ i : Fin m, x i j = 1) :
    ILP0RelatedFeasible p q C x :=
  ⟨fun i j => by
      have hle : x i j ≤ ∑ k : Fin m, x k j :=
        Finset.single_le_sum (f := fun k => x k j) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have hu := hunit j
      omega,
    hunit,
    fun i => by have := hx.machineLoad i; omega⟩

/-- Suffix dominance on `Fin n` suffices to reduce any `ILP1Feasible` solution to `ILP0` under
SPT ordering `Monotone p`. -/
theorem ilp0Related_of_ilp1_suffix_dom {m n : ℕ} {p : Fin n → ℕ} {q : Fin m → ℕ} {C : ℕ}
    (hp : Monotone p) {x : Fin m → Fin n → ℕ} {s : Fin m → ℕ}
    (hx : ILP1Feasible p q C x s)
    (hdom : ∀ k : Fin n, n - k.val ≤ ∑ j : Fin n with k ≤ j, ∑ i : Fin m, x i j) :
    ∃ x', ILP0RelatedFeasible p q C x' := by
  let excess (z : Fin m → Fin n → ℕ) : ℕ := ∑ j : Fin n, ((∑ i : Fin m, z i j) - 1)
  suffices ∀ d : ℕ, ∀ (z : Fin m → Fin n → ℕ) (sz : Fin m → ℕ),
      excess z = d → ILP1Feasible p q C z sz →
      (∀ k : Fin n, n - k.val ≤ ∑ j : Fin n with k ≤ j, ∑ i : Fin m, z i j) →
      ∃ x', ILP0RelatedFeasible p q C x' from
    this (excess x) x s rfl hx hdom
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro z sz hd hz hzd
    let y : Fin n → ℕ := fun j => ∑ i : Fin m, z i j
    have hy_sum : ∑ j : Fin n, y j = n := Finset.sum_comm.symm.trans hz.totalJobs
    by_cases hall : ∀ j : Fin n, y j = 1
    · exact ⟨z, ilp0Related_of_ilp1_unit_cols hz hall⟩
    · have hzero : ∃ j : Fin n, y j = 0 := by
        by_contra hno
        push Not at hno
        have hge : ∀ j, 1 ≤ y j := fun j => Nat.pos_of_ne_zero (hno j)
        have hsum_eq : ∀ j, y j = 1 := by
          intro j
          by_contra hne
          have h2 : 2 ≤ y j := by have := hge j; omega
          have h1 : ∑ k ∈ univ.erase j, 1 ≤ ∑ k ∈ univ.erase j, y k :=
            Finset.sum_le_sum fun k _ => hge k
          have hadd := Finset.add_sum_erase univ y (mem_univ j)
          simp only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ j), Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one] at h1
          omega
        exact hall hsum_eq
      let S0 := univ.filter fun j : Fin n => y j = 0
      have hS0 : S0.Nonempty := by
        obtain ⟨j, hj⟩ := hzero
        exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
      let j₁ := S0.max' hS0
      have hj₁0 : y j₁ = 0 := (mem_filter.mp (Finset.max'_mem S0 hS0)).2
      have hgt1_ex : ∃ j₂ : Fin n, j₁ < j₂ ∧ 1 < y j₂ := by
        by_contra hno
        push Not at hno
        have hle1 : ∀ j : Fin n, j₁ < j → y j ≤ 1 := hno
        have hcard : (univ.filter fun j : Fin n => j₁ < j).card = n - j₁.val - 1 := by
          have hbij :
              (univ.filter fun j : Fin n => j₁ < j).card = (Finset.Ioo j₁.val n).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj
              simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hj
              exact Finset.mem_Ioo.mpr ⟨hj, j.isLt⟩
            · intro a _ b _ hab
              exact Fin.ext hab
            · intro k hk
              have hk' := Finset.mem_Ioo.mp hk
              exact ⟨⟨k, hk'.2⟩, mem_filter.mpr ⟨mem_univ _, hk'.1⟩, rfl⟩
          rw [hbij, Nat.card_Ioo]
        have hsum_le : ∑ j : Fin n with j₁ ≤ j, y j ≤ n - j₁.val - 1 := by
          have hins :
              (univ.filter fun j : Fin n => j₁ ≤ j) =
                insert j₁ (univ.filter fun j : Fin n => j₁ < j) := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_insert]
            omega
          rw [hins, Finset.sum_insert (by simp), hj₁0, zero_add]
          calc ∑ j : Fin n with j₁ < j, y j
              ≤ ∑ j : Fin n with j₁ < j, 1 :=
                Finset.sum_le_sum fun j hj => hle1 j (mem_filter.mp hj).2
            _ = (univ.filter fun j : Fin n => j₁ < j).card := by simp
            _ = n - j₁.val - 1 := hcard
        have hdom1 : n - j₁.val ≤ ∑ j : Fin n with j₁ ≤ j, y j := hzd j₁
        have hjlt := j₁.isLt
        omega
      obtain ⟨j₂, hjlt, hj₂⟩ := hgt1_ex
      have hi0_ex : ∃ i₀ : Fin m, 1 ≤ z i₀ j₂ := by
        by_contra hno
        push Not at hno
        have h0 : ∀ i : Fin m, z i j₂ = 0 := fun i => by have := hno i; omega
        have : y j₂ = 0 := Finset.sum_eq_zero fun i _ => h0 i
        omega
      obtain ⟨i₀, hi₀⟩ := hi0_ex
      obtain ⟨sz', hz', hcol'⟩ := ilp1_exchange_step hp hz i₀ hjlt hi₀
      set z' : Fin m → Fin n → ℕ := fun i j =>
        if i = i₀ then
          if j = j₁ then z i j + 1 else if j = j₂ then z i j - 1 else z i j
        else z i j
      have hne : j₁ ≠ j₂ := ne_of_lt hjlt
      have hex_lt : excess z' < d := by
        rw [← hd]
        dsimp only [excess]
        have hpair : ({j₁, j₂} : Finset (Fin n)) ⊆ univ := subset_univ _
        rw [← Finset.sum_sdiff hpair, Finset.sum_pair hne]
        have h2 := (Finset.sum_sdiff hpair (f := fun j => (∑ i : Fin m, z i j) - 1)).symm
        rw [Finset.sum_pair hne] at h2
        have hsdiff :
            ∑ j ∈ univ \ {j₁, j₂}, ((∑ i : Fin m, z' i j) - 1) =
              ∑ j ∈ univ \ {j₁, j₂}, ((∑ i : Fin m, z i j) - 1) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := (mem_sdiff.mp hj).2
          simp only [mem_insert, mem_singleton, not_or] at hj'
          rw [hcol' j]
          simp [hj'.1, hj'.2]
        rw [hsdiff, hcol' j₁, hcol' j₂]
        simp only [↓reduceIte, hne.symm]
        have hy1 : ∑ i : Fin m, z i j₁ = 0 := hj₁0
        have hy2 : 1 < ∑ i : Fin m, z i j₂ := hj₂
        omega
      have hdom' : ∀ k : Fin n, n - k.val ≤ ∑ j : Fin n with k ≤ j, ∑ i : Fin m, z' i j := by
        intro k
        have hmem_change : ∀ j : Fin n, j ≠ j₁ → j ≠ j₂ →
            ∑ i : Fin m, z' i j = ∑ i : Fin m, z i j := fun j h1 h2 => by
          rw [hcol' j]; simp [h1, h2]
        by_cases hk1 : k ≤ j₁
        · have hk2 : k ≤ j₂ := hk1.trans (le_of_lt hjlt)
          have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ univ.filter (fun j => k ≤ j) := by
            intro j hj
            simp only [mem_insert, mem_singleton] at hj
            rcases hj with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
          have heq : ∑ j : Fin n with k ≤ j, ∑ i : Fin m, z' i j =
              ∑ j : Fin n with k ≤ j, ∑ i : Fin m, z i j := by
            rw [← Finset.sum_sdiff hsub, Finset.sum_pair hne,
              ← Finset.sum_sdiff hsub (f := fun j => ∑ i : Fin m, z i j), Finset.sum_pair hne]
            have hs : ∑ j ∈ (univ.filter fun j => k ≤ j) \ {j₁, j₂}, ∑ i : Fin m, z' i j =
                ∑ j ∈ (univ.filter fun j => k ≤ j) \ {j₁, j₂}, ∑ i : Fin m, z i j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj' := (mem_sdiff.mp hj).2
              simp only [mem_insert, mem_singleton, not_or] at hj'
              exact hmem_change j hj'.1 hj'.2
            rw [hs, hcol' j₁, hcol' j₂]
            simp only [↓reduceIte, hne.symm]
            have : 1 ≤ ∑ i : Fin m, z i j₂ := le_of_lt hj₂
            omega
          rw [heq]
          exact hzd k
        · have hall_ge1 : ∀ j : Fin n, k ≤ j → 1 ≤ ∑ i : Fin m, z' i j := by
            intro j hkj
            have hjgt : j₁ < j := lt_of_not_ge hk1 |>.trans_le hkj
            have hj_ne1 : j ≠ j₁ := ne_of_gt hjgt
            by_cases hj2' : j = j₂
            · subst hj2'
              rw [hcol' j]
              simp only [↓reduceIte, hj_ne1]
              exact Nat.le_sub_of_add_le hj₂
            · rw [hmem_change j hj_ne1 hj2']
              have hne0 : y j ≠ 0 := fun h0 =>
                not_lt_of_ge (Finset.le_max' S0 j (mem_filter.mpr ⟨mem_univ j, h0⟩)) hjgt
              exact Nat.pos_of_ne_zero hne0
          have hcard : (univ.filter fun j : Fin n => k ≤ j).card = n - k.val := by
            have hbij :
                (univ.filter fun j : Fin n => k ≤ j).card = (Finset.Ico k.val n).card := by
              refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
              · intro j hj
                exact Finset.mem_Ico.mpr ⟨(mem_filter.mp hj).2, j.isLt⟩
              · intro a _ b _ hab
                exact Fin.ext hab
              · intro t ht
                have ht' := Finset.mem_Ico.mp ht
                exact ⟨⟨t, ht'.2⟩, mem_filter.mpr ⟨mem_univ _, ht'.1⟩, rfl⟩
            rw [hbij, Nat.card_Ico]
          calc n - k.val = (univ.filter fun j : Fin n => k ≤ j).card := hcard.symm
            _ = ∑ j : Fin n with k ≤ j, 1 := by simp
            _ ≤ ∑ j : Fin n with k ≤ j, ∑ i : Fin m, z' i j :=
                Finset.sum_le_sum fun j hj => hall_ge1 j (mem_filter.mp hj).2
      exact ih (excess z') hex_lt z' sz' rfl hz' hdom'

/-- Sharpness of `n = 4`: Lemma 1 (`lem:ILP1`) actually holds for all `n ≤ 3` under SPT ordering
`Monotone p`. -/
theorem lemma_ilp1_of_le_three {m n : ℕ} (hn : n ≤ 3) {p : Fin n → ℕ} {q : Fin m → ℕ} {C : ℕ}
    (hp : Monotone p) {x : Fin m → Fin n → ℕ} {s : Fin m → ℕ}
    (hx : ILP1Feasible p q C x s) (hobj : 0 ≤ ilpObjective x) :
    ∃ x', ILP0RelatedFeasible p q C x' := by
  apply ilp0Related_of_ilp1_suffix_dom hp hx
  let y : Fin n → ℕ := fun j => ∑ i : Fin m, x i j
  have hy_sum : ∑ j : Fin n, y j = n := Finset.sum_comm.symm.trans hx.totalJobs
  have hge_nat : ∑ j : Fin n, n ^ (j.val + 1) ≤ ∑ j : Fin n, n ^ (j.val + 1) * y j :=
    (ilpObjective_nonneg_iff_nat x).1 hobj
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · intro k; exact Fin.elim0 k
  · intro k
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    simpa [y] using hy_sum.ge
  · intro k
    have hsum2 : y 0 + y 1 = 2 := by simpa [Fin.sum_univ_two] using hy_sum
    have hobj2 : 2 + 4 ≤ 2 * y 0 + 4 * y 1 := by simpa [Fin.sum_univ_two] using hge_nat
    by_cases hk0 : k = 0
    · subst hk0
      have h : ∑ j : Fin 2 with (0 : Fin 2) ≤ j, y j = y 0 + y 1 := by
        simp [Fin.sum_univ_two]
      change 2 - 0 ≤ ∑ j : Fin 2 with (0 : Fin 2) ≤ j, y j
      omega
    · have hk1 : k = 1 := by omega
      subst hk1
      have h : ∑ j : Fin 2 with (1 : Fin 2) ≤ j, y j = y 1 := by
        rw [Finset.sum_filter, Fin.sum_univ_two]
        simp
      change 2 - 1 ≤ ∑ j : Fin 2 with (1 : Fin 2) ≤ j, y j
      omega
  · intro k
    have hsum3 : y 0 + y 1 + y 2 = 3 := by simpa [Fin.sum_univ_three] using hy_sum
    have hobj3 : 3 + 9 + 27 ≤ 3 * y 0 + 9 * y 1 + 27 * y 2 := by
      simpa [Fin.sum_univ_three] using hge_nat
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have h : ∑ j : Fin 3 with (0 : Fin 3) ≤ j, y j = y 0 + y 1 + y 2 := by
        simp [Fin.sum_univ_three]
      change 3 - 0 ≤ ∑ j : Fin 3 with (0 : Fin 3) ≤ j, y j
      omega
    · have h : ∑ j : Fin 3 with (1 : Fin 3) ≤ j, y j = y 1 + y 2 := by
        rw [Finset.sum_filter, Fin.sum_univ_three]
        simp
      change 3 - 1 ≤ ∑ j : Fin 3 with (1 : Fin 3) ≤ j, y j
      omega
    · have h : ∑ j : Fin 3 with (2 : Fin 3) ≤ j, y j = y 2 := by
        rw [Finset.sum_filter, Fin.sum_univ_three]
        simp
      change 3 - 2 ≤ ∑ j : Fin 3 with (2 : Fin 3) ≤ j, y j
      omega

/-! ## Section 5: ERD Release-Date Characterization & Speed-Scaling Discrepancy -/

/-- Packing bound for non-overlapping intervals on a single machine: if jobs in `S` all start at
least at `a`, finish by `b`, and are pairwise non-overlapping, then the sum of their durations is
at most `b - a`. -/
private lemma sum_dur_le_of_nonoverlap {n : ℕ} (S : Finset (Fin n)) (start dur : Fin n → ℝ)
    (a b : ℝ) (hdur : ∀ j ∈ S, 0 ≤ dur j) (hge : ∀ j ∈ S, a ≤ start j)
    (hle : ∀ j ∈ S, start j + dur j ≤ b)
    (hno : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ →
      start j₁ + dur j₁ ≤ start j₂ ∨ start j₂ + dur j₂ ≤ start j₁) :
    S.Nonempty → ∑ j ∈ S, dur j ≤ b - a := by
  induction S using Finset.strongInduction generalizing a with
  | H S ih =>
    intro hSne
    obtain ⟨j₀, hj₀S, hj₀min⟩ :=
      Finset.exists_min_image S (fun j => 2 * start j + dur j) hSne
    have hrest : S = insert j₀ (S.erase j₀) := (Finset.insert_erase hj₀S).symm
    rw [hrest, Finset.sum_insert (Finset.notMem_erase j₀ S)]
    by_cases hemp : (S.erase j₀).Nonempty
    · have hsub : S.erase j₀ ⊂ S := Finset.erase_ssubset hj₀S
      have hge' : ∀ j ∈ S.erase j₀, start j₀ + dur j₀ ≤ start j := by
        intro j hj
        have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
        have hmin : 2 * start j₀ + dur j₀ ≤ 2 * start j + dur j := hj₀min j hjS
        rcases hno j₀ hj₀S j hjS hne.symm with h1 | h2
        · exact h1
        · have hd0 : 0 ≤ dur j₀ := hdur j₀ hj₀S
          have hdj : 0 ≤ dur j := hdur j hjS
          linarith
      have hih := ih (S.erase j₀) hsub (start j₀ + dur j₀)
        (fun j hj => hdur j (Finset.mem_of_mem_erase hj))
        hge'
        (fun j hj => hle j (Finset.mem_of_mem_erase hj))
        (fun j₁ h₁ j₂ h₂ => hno j₁ (Finset.mem_of_mem_erase h₁) j₂ (Finset.mem_of_mem_erase h₂))
        hemp
      have hga : a ≤ start j₀ := hge j₀ hj₀S
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, add_zero]
      have h1 := hge j₀ hj₀S
      have h2 := hle j₀ hj₀S
      linarith

/-- Earliest Release Date (ERD) characterization for `Qm | r_j ≥ 0 | C_max` (`main.tex:372`):
a valid non-preemptive release-date schedule of makespan at most `C` exists on related machines
with positive speeds `q` if and only if some assignment `σ` satisfies the speed-scaled suffix
load bound `∑_{k' ≥ k} ∑_{σ(j)=i, r(j)=r^{(k')}} p_j ≤ q_i (C - r^{(k)})` for every machine `i`
and release-date class `k`. -/
theorem releaseSchedule_iff_suffix_bound {m n rNum : ℕ}
    (p r : Fin n → ℕ) (rVals : Fin rNum → ℕ) (q : Fin m → ℕ) (C : ℕ)
    (hq : ∀ i, 0 < q i) (hrMono : StrictMono rVals)
    (hrRange : Set.range r = Set.range rVals) :
    Nonempty (ReleaseSchedule p r q C) ↔
      ∃ σ : Fin n → Fin m, ∀ (i : Fin m) (k : Fin rNum),
        ((∑ k' : Fin rNum with k ≤ k',
            ∑ j : Fin n with σ j = i ∧ r j = rVals k', p j : ℕ) : ℤ) ≤
          (q i : ℤ) * ((C : ℤ) - (rVals k : ℤ)) := by
  have hr_mem : ∀ j : Fin n, ∃ k : Fin rNum, r j = rVals k := by
    intro j
    have : r j ∈ Set.range rVals := hrRange ▸ Set.mem_range_self j
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hk.symm⟩
  have hrv_mem : ∀ k : Fin rNum, ∃ j : Fin n, r j = rVals k := by
    intro k
    have : rVals k ∈ Set.range r := hrRange.symm ▸ Set.mem_range_self k
    exact this
  constructor
  · rintro ⟨S⟩
    refine ⟨S.assign, fun i k => ?_⟩
    have hqi : (0 : ℝ) < (q i : ℝ) := Nat.cast_pos.mpr (hq i)
    have hrk_le : (rVals k : ℝ) ≤ (C : ℝ) := by
      obtain ⟨j₀, hj₀⟩ := hrv_mem k
      have h1 := S.ge_release j₀
      have h2 := S.finish_le j₀
      have h3 : 0 ≤ (p j₀ : ℝ) / (q (S.assign j₀) : ℝ) :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [hj₀] at h1
      linarith
    let Jik : Finset (Fin n) := univ.filter fun j => S.assign j = i ∧ rVals k ≤ r j
    have hsum_eq :
        (∑ k' : Fin rNum with k ≤ k',
            ∑ j : Fin n with S.assign j = i ∧ r j = rVals k', p j) =
          ∑ j ∈ Jik, p j := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [mem_biUnion, mem_filter, mem_univ, true_and, Jik]
        constructor
        · rintro ⟨k', hkk', ha, hrj⟩
          exact ⟨ha, hrj ▸ hrMono.monotone hkk'⟩
        · rintro ⟨ha, hle⟩
          obtain ⟨k', hk'⟩ := hr_mem j
          refine ⟨k', ?_, ha, hk'⟩
          rw [hk'] at hle
          exact hrMono.le_iff_le.mp hle
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro j h₁ h₂
        have hr1 := (mem_filter.mp h₁).2.2
        have hr2 := (mem_filter.mp h₂).2.2
        exact hne (hrMono.injective (hr1.symm.trans hr2))
    rw [hsum_eq]
    suffices hreal : ((∑ j ∈ Jik, p j : ℕ) : ℝ) ≤ (q i : ℝ) * ((C : ℝ) - (rVals k : ℝ)) by
      exact_mod_cast hreal
    by_cases hne : Jik.Nonempty
    · have hpack := sum_dur_le_of_nonoverlap Jik S.start
        (fun j => (p j : ℝ) / (q i : ℝ)) (rVals k : ℝ) (C : ℝ)
        (fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (fun j hj => by
          have hle : (rVals k : ℝ) ≤ (r j : ℝ) := Nat.cast_le.mpr (mem_filter.mp hj).2.2
          exact hle.trans (S.ge_release j))
        (fun j hj => by
          have ha : S.assign j = i := (mem_filter.mp hj).2.1
          simpa [ha] using S.finish_le j)
        (fun j₁ h₁ j₂ h₂ hne' => by
          have ha1 : S.assign j₁ = i := (mem_filter.mp h₁).2.1
          have ha2 : S.assign j₂ = i := (mem_filter.mp h₂).2.1
          simpa [ha1, ha2] using S.nonoverlap j₁ j₂ hne' (ha1.trans ha2.symm))
        hne
      have hdiv : ∑ j ∈ Jik, (p j : ℝ) / (q i : ℝ) = ((∑ j ∈ Jik, p j : ℕ) : ℝ) / (q i : ℝ) := by
        rw [← Finset.sum_div]
        simp
      rw [hdiv, div_le_iff₀ hqi] at hpack
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      simp only [Nat.cast_zero]
      exact mul_nonneg (le_of_lt hqi) (sub_nonneg.mpr hrk_le)
  · rintro ⟨σ, hbound⟩
    let later (j : Fin n) : Finset (Fin n) :=
      univ.filter fun j' => σ j' = σ j ∧ (r j < r j' ∨ (r j = r j' ∧ j ≤ j'))
    let start : Fin n → ℝ := fun j =>
      (C : ℝ) - ((∑ j' ∈ later j, p j' : ℕ) : ℝ) / (q (σ j) : ℝ)
    refine ⟨⟨σ, start, ?_, ?_, ?_⟩⟩
    · intro j
      obtain ⟨k, hk⟩ := hr_mem j
      have hqi : (0 : ℝ) < (q (σ j) : ℝ) := Nat.cast_pos.mpr (hq (σ j))
      have hsub : later j ⊆
          (univ.filter fun k' : Fin rNum => k ≤ k').biUnion
            (fun k' => univ.filter fun j' : Fin n => σ j' = σ j ∧ r j' = rVals k') := by
        intro j' hj'
        have h' := (mem_filter.mp hj').2
        obtain ⟨k', hk'⟩ := hr_mem j'
        refine mem_biUnion.mpr ⟨k', mem_filter.mpr ⟨mem_univ _, ?_⟩,
          mem_filter.mpr ⟨mem_univ _, h'.1, hk'⟩⟩
        have hle : rVals k ≤ rVals k' := by
          rw [← hk, ← hk']
          rcases h'.2 with hlt | ⟨heq, _⟩
          · exact le_of_lt hlt
          · exact le_of_eq heq
        exact hrMono.le_iff_le.mp hle
      have hsum_le : ∑ j' ∈ later j, p j' ≤
          ∑ k' : Fin rNum with k ≤ k',
            ∑ j' : Fin n with σ j' = σ j ∧ r j' = rVals k', p j' := by
        calc ∑ j' ∈ later j, p j'
            ≤ ∑ j' ∈ (univ.filter fun k' : Fin rNum => k ≤ k').biUnion
                (fun k' => univ.filter fun j' : Fin n => σ j' = σ j ∧ r j' = rVals k'), p j' :=
              Finset.sum_le_sum_of_subset hsub
          _ = ∑ k' : Fin rNum with k ≤ k',
                ∑ j' : Fin n with σ j' = σ j ∧ r j' = rVals k', p j' := by
              rw [Finset.sum_biUnion]
              intro k₁ _ k₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro j' h₁ h₂
              exact hne (hrMono.injective
                ((mem_filter.mp h₁).2.2.symm.trans (mem_filter.mp h₂).2.2))
      have hb_int := (Int.ofNat_le.mpr hsum_le).trans (hbound (σ j) k)
      have hb_real : ((∑ j' ∈ later j, p j' : ℕ) : ℝ) ≤
          (q (σ j) : ℝ) * ((C : ℝ) - (rVals k : ℝ)) := by
        exact_mod_cast hb_int
      have hdiv : ((∑ j' ∈ later j, p j' : ℕ) : ℝ) / (q (σ j) : ℝ) ≤ (C : ℝ) - (rVals k : ℝ) := by
        rw [div_le_iff₀ hqi]
        linarith
      simp only [start, hk]
      linarith
    · intro j
      have hj_mem : j ∈ later j := mem_filter.mpr ⟨mem_univ j, rfl, Or.inr ⟨rfl, le_rfl⟩⟩
      have hle : p j ≤ ∑ j' ∈ later j, p j' :=
        Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) hj_mem
      have hqi : (0 : ℝ) < (q (σ j) : ℝ) := Nat.cast_pos.mpr (hq (σ j))
      have hdiv : (p j : ℝ) / (q (σ j) : ℝ) ≤
          ((∑ j' ∈ later j, p j' : ℕ) : ℝ) / (q (σ j) : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (le_of_lt hqi)
      simp only [start]
      linarith
    · intro j₁ j₂ hne hσ
      have hcase : (r j₁ < r j₂ ∨ (r j₁ = r j₂ ∧ j₁ < j₂)) ∨
          (r j₂ < r j₁ ∨ (r j₂ = r j₁ ∧ j₂ < j₁)) := by
        rcases lt_trichotomy (r j₁) (r j₂) with hlt | heq | hgt
        · exact Or.inl (Or.inl hlt)
        · rcases lt_trichotomy j₁ j₂ with hjlt | hjeq | hjgt
          · exact Or.inl (Or.inr ⟨heq, hjlt⟩)
          · exact absurd hjeq hne
          · exact Or.inr (Or.inr ⟨heq.symm, hjgt⟩)
        · exact Or.inr (Or.inl hgt)
      have hstep : ∀ a b : Fin n, σ a = σ b → (r a < r b ∨ (r a = r b ∧ a < b)) →
          start a + (p a : ℝ) / (q (σ a) : ℝ) ≤ start b := by
        intro a b hab hord
        have hsub : insert a (later b) ⊆ later a := by
          intro j' hj'
          rcases mem_insert.mp hj' with rfl | hj'
          · exact mem_filter.mpr ⟨mem_univ j', rfl, Or.inr ⟨rfl, le_rfl⟩⟩
          · have h' := (mem_filter.mp hj').2
            refine mem_filter.mpr ⟨mem_univ j', h'.1.trans hab.symm, ?_⟩
            rcases hord with hlt | ⟨heq, hjlt⟩
            · rcases h'.2 with hlt' | ⟨heq', _⟩
              · exact Or.inl (hlt.trans hlt')
              · exact Or.inl (heq' ▸ hlt)
            · rcases h'.2 with hlt' | ⟨heq', hle'⟩
              · exact Or.inl (heq.symm ▸ hlt')
              · exact Or.inr ⟨heq.trans heq', le_of_lt (lt_of_lt_of_le hjlt hle')⟩
        have hnotmem : a ∉ later b := by
          intro ha
          have h' := (mem_filter.mp ha).2.2
          rcases hord with hlt | ⟨heq, hjlt⟩
          · rcases h' with hlt' | ⟨heq', _⟩ <;> omega
          · rcases h' with hlt' | ⟨_, hle'⟩
            · omega
            · exact not_lt_of_ge hle' hjlt
        have hle_sum : p a + ∑ j' ∈ later b, p j' ≤ ∑ j' ∈ later a, p j' := by
          rw [← Finset.sum_insert hnotmem]
          exact Finset.sum_le_sum_of_subset hsub
        have hqa : (0 : ℝ) < (q (σ a) : ℝ) := Nat.cast_pos.mpr (hq (σ a))
        have hcast : ((p a : ℝ) + ((∑ j' ∈ later b, p j' : ℕ) : ℝ)) / (q (σ a) : ℝ) ≤
            ((∑ j' ∈ later a, p j' : ℕ) : ℝ) / (q (σ a) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hqa)
          exact_mod_cast hle_sum
        rw [add_div] at hcast
        simp only [start]
        rw [← hab]
        linarith
      rcases hcase with h1 | h2
      · exact Or.inl (hstep j₁ j₂ hσ h1)
      · exact Or.inr (hstep j₂ j₁ hσ.symm h2)

/-- Forward soundness of speed-scaled `ILP_4`: any valid `ReleaseSchedule` yields an
`ILP4ScaledFeasible` solution with `Z(x) = 0`. -/
theorem ilp4Scaled_of_releaseSchedule {m n rNum : ℕ}
    {p r : Fin n → ℕ} {rVals : Fin rNum → ℕ} {q : Fin m → ℕ} {C : ℕ}
    (hq : ∀ i, 0 < q i) (hrMono : StrictMono rVals)
    (hrRange : Set.range r = Set.range rVals)
    (hS : Nonempty (ReleaseSchedule p r q C)) :
    ∃ x s, ILP4ScaledFeasible p r rVals q C x s ∧ ilpObjective x = 0 := by
  obtain ⟨σ, hbound⟩ := (releaseSchedule_iff_suffix_bound p r rVals q C hq hrMono hrRange).1 hS
  let x := scheduleIndicator σ
  let s : Fin m → Fin rNum → ℕ := fun i k =>
    ((q i : ℤ) * ((C : ℤ) - (rVals k : ℤ)) -
      ((∑ k' : Fin rNum with k ≤ k',
          ∑ j : Fin n with r j = rVals k', p j * x i j : ℕ) : ℤ)).toNat
  have hsum_eq : ∀ (i : Fin m) (k' : Fin rNum),
      ∑ j : Fin n with r j = rVals k', p j * x i j =
        ∑ j : Fin n with σ j = i ∧ r j = rVals k', p j := by
    intro i k'
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : σ j = i
    · by_cases h2 : r j = rVals k'
      · simp [x, scheduleIndicator_of_eq σ h1, h1, h2]
      · simp [h2]
    · by_cases h2 : r j = rVals k'
      · simp [x, scheduleIndicator_of_ne σ h1, h1, h2]
      · simp [h2]
  refine ⟨x, s, ⟨fun k => ?_, fun i k => ?_⟩,
    ilpObjective_eq_zero_of_unit_cols (sum_scheduleIndicator_eq_one σ)⟩
  · rw [Finset.sum_comm]
    simp [x, sum_scheduleIndicator_eq_one σ]
  · have hle := hbound i k
    have heq :
        ∑ k' : Fin rNum with k ≤ k', ∑ j : Fin n with r j = rVals k', p j * x i j =
          ∑ k' : Fin rNum with k ≤ k', ∑ j : Fin n with σ j = i ∧ r j = rVals k', p j :=
      Finset.sum_congr rfl fun k' _ => hsum_eq i k'
    simp only [s, heq, Nat.cast_add]
    have hnonneg :
        0 ≤ (q i : ℤ) * ((C : ℤ) - (rVals k : ℤ)) -
          ((∑ k' : Fin rNum with k ≤ k',
              ∑ j : Fin n with σ j = i ∧ r j = rVals k', p j : ℕ) : ℤ) := by omega
    rw [Int.toNat_of_nonneg hnonneg]
    ring

/-- Speed-scaling discrepancy witness for `ILP_4` (`main.tex:394,411`): with a single machine of
speed `q_1 = 2`, a single job with `p_1 = 4`, release date `r_1 = 10`, and target makespan
`C = 11`, the literal printed constraint `p_1 x_{1,1} + s_{1,1} = q_1 C - r_1 = 12` admits a
unit-assignment solution even though no valid release-date schedule finishes by `C = 11` (the job
cannot finish before `10 + 4 / 2 = 12`). -/
theorem ilp4_literal_vs_scaled_discrepancy :
    let p : Fin 1 → ℕ := fun _ => 4
    let r : Fin 1 → ℕ := fun _ => 10
    let rVals : Fin 1 → ℕ := fun _ => 10
    let q : Fin 1 → ℕ := fun _ => 2
    let C : ℕ := 11
    (∃ x s, ILP4LiteralFeasible p r rVals q C x s ∧ (∀ j, ∑ i, x i j = 1)) ∧
      IsEmpty (ReleaseSchedule p r q C) := by
  intro p r rVals q C
  constructor
  · refine ⟨fun _ _ => 1, fun _ _ => 8, ⟨fun k => ?_, fun i k => ?_⟩, fun j => ?_⟩
    · have hk : k = 0 := Subsingleton.elim k 0
      subst hk; decide
    · have hi : i = 0 := Subsingleton.elim i 0
      have hk : k = 0 := Subsingleton.elim k 0
      subst hi; subst hk; decide
    · simp
  · refine ⟨fun S => ?_⟩
    have h1 := S.ge_release 0
    have h2 := S.finish_le 0
    have ha : S.assign 0 = 0 := Subsingleton.elim _ _
    rw [ha] at h2
    norm_num [p, r, q, C] at h1 h2
    linarith

/-! ## Section 6: Eligible-Machine Type Count Bound & `ILP_6` Equivalence -/

/-- Upper bound `t_# ≤ 2^m - 1` on the number of distinct nonempty eligible-machine subsets
(`main.tex:470`). -/
theorem eligible_type_card_le {m n : ℕ} (elig : Fin n → Finset (Fin m))
    (hne : ∀ j : Fin n, (elig j).Nonempty) :
    (univ.image elig).card ≤ 2 ^ m - 1 := by
  have hsub : univ.image elig ⊆ (univ : Finset (Finset (Fin m))).erase ∅ := by
    intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    exact mem_erase.mpr ⟨(hne j).ne_empty, mem_univ _⟩
  calc (univ.image elig).card
      ≤ ((univ : Finset (Finset (Fin m))).erase ∅).card := Finset.card_le_card hsub
    _ = (univ : Finset (Finset (Fin m))).card - 1 := Finset.card_erase_of_mem (mem_univ ∅)
    _ = 2 ^ m - 1 := by simp [Fintype.card_finset]

/-- Bidirectional equivalence between `ILP_6` and `R2 || C_max` (`main.tex:501-508`). -/
theorem ilp6Feasible_iff_exists_schedule {n : ℕ} (p₁ p₂ : Fin n → ℕ) (C : ℕ) :
    (∃ x s₁ s₂, ILP6Feasible p₁ p₂ C x s₁ s₂) ↔
      ∃ σ : Fin n → Fin 2, makespanR2 p₁ p₂ σ ≤ C := by
  constructor
  · rintro ⟨x, s₁, s₂, hx⟩
    let σ : Fin n → Fin 2 := fun j => if x j = 1 then 0 else 1
    refine ⟨σ, (makespanR2_le_iff p₁ p₂ σ).2 ⟨?_, ?_⟩⟩
    · have heq : ∑ j : Fin n with σ j = 0, p₁ j = ∑ j : Fin n, p₁ j * x j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hbin := hx.binary j
        by_cases h1 : x j = 1
        · simp [σ, h1]
        · have h0 : x j = 0 := by omega
          simp [σ, h0]
      have := hx.machine1
      omega
    · have heq : ∑ j : Fin n with σ j = 1, p₂ j = ∑ j : Fin n, p₂ j * (1 - x j) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hbin := hx.binary j
        by_cases h1 : x j = 1
        · simp [σ, h1]
        · have h0 : x j = 0 := by omega
          simp [σ, h0]
      have := hx.machine2
      omega
  · rintro ⟨σ, hσ⟩
    obtain ⟨h1, h2⟩ := (makespanR2_le_iff p₁ p₂ σ).1 hσ
    let x : Fin n → ℕ := fun j => if σ j = 0 then 1 else 0
    have heq1 : ∑ j : Fin n, p₁ j * x j = ∑ j : Fin n with σ j = 0, p₁ j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : σ j = 0 <;> simp [x, h0]
    have heq2 : ∑ j : Fin n, p₂ j * (1 - x j) = ∑ j : Fin n with σ j = 1, p₂ j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : σ j = 0
      · simp [x, h0]
      · have h1' : σ j = 1 := by omega
        simp [x, h1']
    refine ⟨x, C - ∑ j : Fin n, p₁ j * x j, C - ∑ j : Fin n, p₂ j * (1 - x j),
      ⟨fun j => by dsimp only [x]; split_ifs <;> omega,
        Nat.add_sub_of_le (heq1 ▸ h1), Nat.add_sub_of_le (heq2 ▸ h2)⟩⟩

/-- Constraint matrix `A ∈ ℤ^{2 × (n+2)}` expressing `ILP_6` in `ILP-bounded` standard form
(`main.tex:502-510`): columns `0..n-1` are `x_j`, column `n` is `s_1`, column `n+1` is `s_2`. -/
def ilp6Matrix {n : ℕ} (p₁ p₂ : Fin n → ℕ) : Matrix (Fin 2) (Fin (n + 2)) ℤ :=
  Matrix.of fun i k =>
    if i = 0 then
      if hk : k.val < n then (p₁ ⟨k.val, hk⟩ : ℤ)
      else if k.val = n then 1 else 0
    else
      if hk : k.val < n then -(p₂ ⟨k.val, hk⟩ : ℤ)
      else if k.val = n + 1 then 1 else 0

/-- Right-hand side `b ∈ ℤ^2` of `ILP_6` in `ILP-bounded` standard form. -/
def ilp6Rhs {n : ℕ} (p₂ : Fin n → ℕ) (C : ℕ) : Fin 2 → ℤ :=
  fun i => if i = 0 then (C : ℤ) else (C : ℤ) - ∑ j : Fin n, (p₂ j : ℤ)

/-- Finite variable upper bounds `u ∈ ℕ^{n+2}` for `ILP_6` (`x_j ≤ 1`, `s_1, s_2 ≤ C`). -/
def ilp6Upper {n : ℕ} (C : ℕ) : Fin (n + 2) → ℕ :=
  fun k => if k.val < n then 1 else C

/-- Every entry of `ilp6Matrix p₁ p₂` has absolute value at most `max 1 (pMaxR2 p₁ p₂)`. -/
theorem ilp6Matrix_abs_le {n : ℕ} (p₁ p₂ : Fin n → ℕ) (i : Fin 2) (k : Fin (n + 2)) :
    |ilp6Matrix p₁ p₂ i k| ≤ (max 1 (pMaxR2 p₁ p₂) : ℤ) := by
  unfold ilp6Matrix
  simp only [Matrix.of_apply]
  split_ifs with hi hk hkn hk2 hkn2
  · have hle : p₁ ⟨k.val, hk⟩ ≤ max 1 (pMaxR2 p₁ p₂) :=
      (le_pMaxR2_left p₁ p₂ ⟨k.val, hk⟩).trans (le_max_right _ _)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle
  · norm_num
  · simp
  · have hle : p₂ ⟨k.val, hk2⟩ ≤ max 1 (pMaxR2 p₁ p₂) :=
      (le_pMaxR2_right p₁ p₂ ⟨k.val, hk2⟩).trans (le_max_right _ _)
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hle
  · norm_num
  · simp

/-- Exact reduction of `ILP_6` to a 2-constraint `ILP-bounded` instance (`main.tex:502-512`). -/
theorem ilp6_reduces_to_ilpBounded {n : ℕ} (p₁ p₂ : Fin n → ℕ) (C : ℕ) :
    (∃ x s₁ s₂, ILP6Feasible p₁ p₂ C x s₁ s₂) ↔
      ∃ z, ILPBoundedFeasible (ilp6Matrix p₁ p₂) (ilp6Rhs p₂ C) (ilp6Upper C) z := by
  have hrow0 : ∀ z : Fin (n + 2) → ℕ,
      (ilp6Matrix p₁ p₂).mulVec (fun k => (z k : ℤ)) 0 =
        (∑ j : Fin n, (p₁ j : ℤ) * (z ⟨j.val, by omega⟩ : ℤ)) + (z ⟨n, by omega⟩ : ℤ) := by
    intro z
    simp only [Matrix.mulVec, dotProduct, ilp6Matrix, Matrix.of_apply, ↓reduceIte]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hpref :
        ∑ x : Fin n,
            (if hk : x.val < n then (p₁ ⟨x.val, hk⟩ : ℤ) else if x.val = n then 1 else 0) *
              (z x.castSucc.castSucc : ℤ) =
          ∑ j : Fin n, (p₁ j : ℤ) * (z ⟨j.val, by omega⟩ : ℤ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : j.castSucc.castSucc = (⟨j.val, by omega⟩ : Fin (n + 2)) := rfl
      simp [j.isLt, hidx]
    have hmid : (Fin.last n).castSucc = (⟨n, by omega⟩ : Fin (n + 2)) := rfl
    have hnot1 : ¬(n + 1 < n) := by omega
    have hne1 : n + 1 ≠ n := by omega
    simp only [Fin.val_castSucc, Fin.val_last, hpref, hmid, lt_self_iff_false, hnot1, hne1,
      ↓reduceDIte, ↓reduceIte, one_mul, zero_mul, add_zero]
  have hrow1 : ∀ z : Fin (n + 2) → ℕ,
      (ilp6Matrix p₁ p₂).mulVec (fun k => (z k : ℤ)) 1 =
        (∑ j : Fin n, -(p₂ j : ℤ) * (z ⟨j.val, by omega⟩ : ℤ)) +
          (z ⟨n + 1, by omega⟩ : ℤ) := by
    intro z
    simp only [Matrix.mulVec, dotProduct, ilp6Matrix, Matrix.of_apply, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, ↓reduceIte]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hpref :
        ∑ x : Fin n,
            (if hk : x.val < n then -(p₂ ⟨x.val, hk⟩ : ℤ) else if x.val = n + 1 then 1 else 0) *
              (z x.castSucc.castSucc : ℤ) =
          ∑ j : Fin n, -(p₂ j : ℤ) * (z ⟨j.val, by omega⟩ : ℤ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : j.castSucc.castSucc = (⟨j.val, by omega⟩ : Fin (n + 2)) := rfl
      simp [j.isLt, hidx]
    have hlast : Fin.last (n + 1) = (⟨n + 1, by omega⟩ : Fin (n + 2)) := rfl
    have hnot1 : ¬(n + 1 < n) := by omega
    have hne0 : n ≠ n + 1 := by omega
    simp only [Fin.val_castSucc, Fin.val_last, hpref, hlast, lt_self_iff_false, hnot1, hne0,
      ↓reduceDIte, ↓reduceIte, one_mul, zero_mul, add_zero]
  constructor
  · rintro ⟨x, s₁, s₂, hx⟩
    let z : Fin (n + 2) → ℕ := fun k =>
      if hk : k.val < n then x ⟨k.val, hk⟩ else if k.val = n then s₁ else s₂
    refine ⟨z, ⟨fun k => ?_, funext fun i => ?_⟩⟩
    · dsimp only [z, ilp6Upper]
      split_ifs with hk hkn
      · exact hx.binary ⟨k.val, hk⟩
      · have := hx.machine1; omega
      · have := hx.machine2; omega
    · by_cases hi : i = 0
      · subst hi
        rw [hrow0]
        simp only [ilp6Rhs, ↓reduceIte, z]
        have hpref :
            ∑ j : Fin n, (p₁ j : ℤ) * ((if hk : j.val < n then x ⟨j.val, hk⟩
                else if j.val = n then s₁ else s₂ : ℕ) : ℤ) =
              ∑ j : Fin n, (p₁ j : ℤ) * (x j : ℤ) :=
          Finset.sum_congr rfl fun j _ => by simp [j.isLt]
        rw [hpref]
        simp only [lt_self_iff_false, ↓reduceDIte]
        have hm1 := hx.machine1
        exact_mod_cast hm1
      · have hi1 : i = 1 := by omega
        subst hi1
        rw [hrow1]
        simp only [ilp6Rhs, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, z]
        have hpref :
            ∑ j : Fin n, -(p₂ j : ℤ) * ((if hk : j.val < n then x ⟨j.val, hk⟩
                else if j.val = n then s₁ else s₂ : ℕ) : ℤ) =
              ∑ j : Fin n, -(p₂ j : ℤ) * (x j : ℤ) :=
          Finset.sum_congr rfl fun j _ => by simp [j.isLt]
        rw [hpref]
        simp only [show ¬(n + 1 < n) by omega, ↓reduceDIte, show n + 1 ≠ n by omega, ↓reduceIte]
        have hbin2 : ∀ j : Fin n, ((p₂ j * (1 - x j) : ℕ) : ℤ) =
            (p₂ j : ℤ) - (p₂ j : ℤ) * (x j : ℤ) := fun j => by
          have hb := hx.binary j
          push_cast [Nat.cast_sub hb]
          ring
        have hm2 : ((∑ j : Fin n, p₂ j * (1 - x j) + s₂ : ℕ) : ℤ) = (C : ℤ) := by
          exact_mod_cast hx.machine2
        simp only [Nat.cast_add, Nat.cast_sum, hbin2, Finset.sum_sub_distrib] at hm2
        have hneg : ∑ j : Fin n, -(p₂ j : ℤ) * (x j : ℤ) =
            -(∑ j : Fin n, (p₂ j : ℤ) * (x j : ℤ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
  · rintro ⟨z, hz⟩
    let x : Fin n → ℕ := fun j => z ⟨j.val, by omega⟩
    let s₁ : ℕ := z ⟨n, by omega⟩
    let s₂ : ℕ := z ⟨n + 1, by omega⟩
    have hbin : ∀ j : Fin n, x j ≤ 1 := fun j => by
      have h := hz.le_upper ⟨j.val, by omega⟩
      simpa [ilp6Upper, j.isLt, x] using h
    have heq0 := congrFun hz.eq_rhs 0
    rw [hrow0] at heq0
    simp only [ilp6Rhs, ↓reduceIte] at heq0
    have heq1 := congrFun hz.eq_rhs 1
    rw [hrow1] at heq1
    simp only [ilp6Rhs, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte] at heq1
    refine ⟨x, s₁, s₂, ⟨hbin, ?_, ?_⟩⟩
    · have hm1 : ((∑ j : Fin n, p₁ j * x j + s₁ : ℕ) : ℤ) = (C : ℤ) := by
        simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, x, s₁] using heq0
      exact Nat.cast_injective hm1
    · have hbin2 : ∀ j : Fin n, ((p₂ j * (1 - x j) : ℕ) : ℤ) =
          (p₂ j : ℤ) - (p₂ j : ℤ) * (x j : ℤ) := fun j => by
        have hb := hbin j
        push_cast [Nat.cast_sub hb]
        ring
      have hneg : ∑ j : Fin n, -(p₂ j : ℤ) * (x j : ℤ) =
          -(∑ j : Fin n, (p₂ j : ℤ) * (x j : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hm2 : ((∑ j : Fin n, p₂ j * (1 - x j) + s₂ : ℕ) : ℤ) = (C : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_sum, hbin2, Finset.sum_sub_distrib]
        change (∑ j : Fin n, (p₂ j : ℤ)) - (∑ j : Fin n, (p₂ j : ℤ) * (x j : ℤ)) + (s₂ : ℤ) = _
        have heq1' : (∑ j : Fin n, -(p₂ j : ℤ) * (x j : ℤ)) + (s₂ : ℤ) =
            (C : ℤ) - ∑ j : Fin n, (p₂ j : ℤ) := heq1
        linarith
      exact Nat.cast_injective hm2

/-- Non-relaxability of binary constraints in `ILP_6` (`main.tex:509`): relaxing `x_j ∈ {0, 1}`
to `x_j ∈ ℕ` creates a false positive where `x_1 = 2, x_2 = 0` satisfies the integer equality
constraints for `C = 2` while no schedule has makespan at most `2`. -/
theorem ilp6_binary_relaxation_unsound :
    let p₁ : Fin 2 → ℕ := fun j => if j = 0 then 1 else 10
    let p₂ : Fin 2 → ℕ := fun _ => 10
    let C : ℕ := 2
    (∃ z : Fin 4 → ℕ, ILPUnboundedFeasible (ilp6Matrix p₁ p₂) (ilp6Rhs p₂ C) z) ∧
      ∀ σ : Fin 2 → Fin 2, C < makespanR2 p₁ p₂ σ := by
  intro p₁ p₂ C
  constructor
  · refine ⟨fun k => if k.val = 0 then 2 else if k.val = 3 then 2 else 0, ?_⟩
    rw [ilpUnboundedFeasible_iff]
    ext i
    by_cases hi : i = 0
    · subst hi; decide
    · have hi1 : i = 1 := by omega
      subst hi1; decide
  · intro σ
    by_contra hle
    push Not at hle
    obtain ⟨h1, h2⟩ := (makespanR2_le_iff p₁ p₂ σ).1 hle
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := by omega
    have h1' : σ 1 = 0 ∨ σ 1 = 1 := by omega
    rw [Finset.sum_filter, Fin.sum_univ_two] at h1 h2
    rcases h0 with h0 | h0 <;> rcases h1' with h1' | h1' <;>
      simp [h0, h1', p₁, p₂, C] at h1 h2

end Papers.arxiv_2602_06514
