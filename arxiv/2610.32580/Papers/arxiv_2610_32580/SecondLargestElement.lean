module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Hasratyan, Miklós Ruszinkó, "New
   approaches to the Erdős Distinct Subset Sums Problem", arXiv:2610.32580 (v1),
   https://arxiv.org/abs/2610.32580v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2610_32580.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative and Asymptotic Lower Bounds on the Second-Largest Element

This module formalizes Section 3 (*Some remarks on the second largest element*) of Aren Hasratyan
and Miklós Ruszinkó, *New approaches to the Erdős Distinct Subset Sums Problem*
(`arXiv:2610.32580v1`, `main-3.tex`, lines 321–458):

1. **Prefix subset-sum moment identities and pairwise-difference variance identity**:
   first and second moments of `ha.sortedInitSubsetSum` and the exact identity relating
   $\sum_{i > j} (t_i - t_j)^2$ to $\frac{2^{2(n-1)}}{4} \sum_{j=1}^{n-1} a_j^2$ in both `ℝ` (for
   all `n : ℕ`) and `ℕ` (for `2 ≤ n`).
2. **Quantitative floor-square sum and unconditional non-asymptotic bounds**:
   definition of `pairFloorSqSum`, unconditional polynomial lower bound on
   `4 * d ^ 2 * pairFloorSqSum N d`, and explicit non-asymptotic lower bounds on
   $\sum_{j=1}^{n-1} a_j^2$, $(n - 1) a_{n-1}^2$, and $a_{n-1}$ parameterized by $a_n / 2^n$.
3. **Subexponential asymptotic lower bounds and constant comparison**:
   asymptotic $(2 / \sqrt{3} - o(1)) 2^{n-1} / \sqrt{n - 1}$ and
   $(1 / \sqrt{3} - o(1)) 2^n / \sqrt{n - 1}$ lower bounds under $a_n = o(2^n)$, uniform
   $(\varepsilon, \eta)$ formulations on both `Fin n → ℕ` and `Finset ℕ`, and the strict inequality
   $\sqrt{2 / \pi} < 2 / \sqrt{3}$.
4. **Statement discrepancy witnesses and logical equivalence**:
   evaluation of `shiftedTwoPowSeq` showing that the intermediate bound
   $\sum_{i=1}^{n-1} a_i^2 \ge (1 - o(1)) 2^{2n} / 3$ requires the omitted subexponential
   hypothesis $a_n = o(2^n)$, and logical equivalence between any unconditional asymptotic lower
   bound on the second-largest element $a_{n-1}$ and the corresponding universal lower bound on the
   largest element $b_m$.

## Main declarations

- **Prefix subset-sum moments and pairwise-difference identity**:
  - `IsPosSumDistinctSeq.two_mul_sum_sortedInitSubsetSum`,
    `IsPosSumDistinctSeq.sum_sortedInitSubsetSum`.
  - `IsPosSumDistinctSeq.four_mul_sum_sortedInitSubsetSum_sq`,
    `IsPosSumDistinctSeq.eight_mul_sum_sortedInitSubsetSum_sq`,
    `IsPosSumDistinctSeq.sum_sortedInitSubsetSum_sq`.
  - `IsPosSumDistinctSeq.two_pow_div_four_mul_sum_sq_eq_sum_pair_diff_sq`,
    `IsPosSumDistinctSeq.two_pow_sub_four_mul_sum_sq_eq_sum_pair_diff_sq_nat`.
- **Pairwise floor-square sum and unconditional non-asymptotic bounds**:
  - `pairFloorSqSum`, `pairFloorSqSum_def`, `pairFloorSqSum_eq_sum_range`,
    `pairFloorSqSum_eq_sum_Ico`, `pairFloorSqSum_mono_left`,
    `sub_div_three_le_four_mul_sq_mul_pairFloorSqSum`.
  - `IsPosSumDistinctSeq.four_mul_last_sq_mul_pairFloorSqSum_le`,
    `IsPosSumDistinctSeq.sum_sq_init_ge`,
    `IsPosSumDistinctSeq.mul_sq_second_last_ge`,
    `IsPosSumDistinctSeq.second_last_ge_of_last_le`.
- **Subexponential asymptotics, `Finset ℕ` formulation, and constant comparison**:
  - `exists_tendsto_zero_sum_sq_init_ge_of_subexponential`,
    `exists_tendsto_zero_second_last_ge_of_subexponential`,
    `exists_tendsto_zero_second_last_ge_two_pow_of_subexponential`.
  - `exists_pos_second_last_ge`, `orderEmbOfFin_sub_two_eq_max'_erase_max'`,
    `exists_pos_second_largest_ge_of_isPosSumDistinct`.
  - `sqrt_two_div_pi_lt_two_div_sqrt_three`.
- **Statement discrepancy witnesses and equivalence**:
  - `pairFloorSqSum_shiftedTwoPowSeq_eq_zero`,
    `three_mul_sum_sq_init_shiftedTwoPowSeq_add_one`,
    `sum_sq_init_shiftedTwoPowSeq_lt_div_twelve`,
    `not_exists_tendsto_zero_forall_sum_sq_init_ge_div_three`.
  - `IsPosSumDistinctSeq.init`,
    `eventually_second_last_ge_iff_eventually_last_ge`.

## Source correspondence

- `main-3.tex` (`arXiv:2610.32580v1`):
  - Section 3, Lemma 4 and moment identities (lines 342–401):
    `IsPosSumDistinctSeq.two_mul_sum_sortedInitSubsetSum`,
    `IsPosSumDistinctSeq.sum_sortedInitSubsetSum`,
    `IsPosSumDistinctSeq.four_mul_sum_sortedInitSubsetSum_sq`,
    `IsPosSumDistinctSeq.eight_mul_sum_sortedInitSubsetSum_sq`,
    `IsPosSumDistinctSeq.sum_sortedInitSubsetSum_sq`,
    `IsPosSumDistinctSeq.two_pow_div_four_mul_sum_sq_eq_sum_pair_diff_sq`,
    `IsPosSumDistinctSeq.two_pow_sub_four_mul_sum_sq_eq_sum_pair_diff_sq_nat`.
  - Section 3, floor-sum derivation and non-asymptotic bounds (lines 410–447):
    `pairFloorSqSum`, `sub_div_three_le_four_mul_sq_mul_pairFloorSqSum`,
    `IsPosSumDistinctSeq.four_mul_last_sq_mul_pairFloorSqSum_le`,
    `IsPosSumDistinctSeq.sum_sq_init_ge`,
    `IsPosSumDistinctSeq.mul_sq_second_last_ge`,
    `IsPosSumDistinctSeq.second_last_ge_of_last_le`.
  - Section 3, Theorem 2 and constant comparison (lines 330–339, 450–457):
    `exists_tendsto_zero_sum_sq_init_ge_of_subexponential`,
    `exists_tendsto_zero_second_last_ge_of_subexponential`,
    `exists_tendsto_zero_second_last_ge_two_pow_of_subexponential`,
    `exists_pos_second_last_ge`,
    `exists_pos_second_largest_ge_of_isPosSumDistinct`,
    `sqrt_two_div_pi_lt_two_div_sqrt_three`.

## Formalization Notes

In `arXiv:2610.32580v1` (`main-3.tex`, lines 330–339 and 416–436), the standing reduction
$a_n = o(2^n)$ noted in Section 2 (line 126) is not repeated in the statement of Theorem 2 or in
the intermediate step $\sum_{i=1}^{n-1} a_i^2 \ge (1 - o(1)) 2^{2n} / 3$ (line 434). When
$a_n \ge 2^{n-1}$ (as realized by `shiftedTwoPowSeq n = (1, 2, \ldots, 2^{n-2}, 2^n)`), the
upper limit $\lfloor 2^{n-1} / a_n \rfloor$ on line 417 is $0$
(`pairFloorSqSum_shiftedTwoPowSeq_eq_zero`), and
$\sum_{i=1}^{n-1} a_i^2 = (2^{2n-2} - 1) / 3 < 2^{2n} / 12$
(`sum_sq_init_shiftedTwoPowSeq_lt_div_twelve`,
`not_exists_tendsto_zero_forall_sum_sq_init_ge_div_three`). Moreover, an unconditional
asymptotic bound $a_{n-1} \ge (c - o(1)) 2^{n-1} / \sqrt{n - 1}$ is logically equivalent to the
universal largest-element bound $b_m \ge (c - o(1)) 2^m / \sqrt{m}$
(`eventually_second_last_ge_iff_eventually_last_ge`). Making the $a_n = o(2^n)$ regime explicit
yields the sharp quantitative and asymptotic bounds proved above.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2610_32580

/-! ### 1. Prefix Subset-Sum Moments and Pairwise-Difference Identity -/

private def finsetFinSuccEquiv (m : ℕ) : Bool × Finset (Fin m) ≃ Finset (Fin (m + 1)) where
  toFun p :=
    bif p.1 then insert (Fin.last m) (p.2.map Fin.castSuccEmb) else p.2.map Fin.castSuccEmb
  invFun U := (decide (Fin.last m ∈ U), Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ U)
  left_inv := by
    rintro ⟨b, S⟩
    have hnotMem : Fin.last m ∉ S.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply]
      rintro ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    cases b
    · simp only [Bool.cond_false, decide_eq_false hnotMem, Prod.mk.injEq, true_and]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
    · simp only [Bool.cond_true, Finset.mem_insert_self, decide_true, Prod.mk.injEq, true_and]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_ne_last, false_or, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
        exists_eq_right]
  right_inv U := by
    by_cases hU : Fin.last m ∈ U
    · simp only [decide_eq_true hU, Bool.cond_true]
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp only [Finset.mem_insert_self, hU]
      · simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
          Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSuccEmb_apply, Fin.castSucc_inj,
          exists_eq_right]
    · simp only [decide_eq_false hU, Bool.cond_false]
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp only [Finset.mem_map, Fin.castSuccEmb_apply, hU, iff_false]
        rintro ⟨i, _, hi⟩
        exact Fin.castSucc_ne_last i hi
      · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]

private lemma sum_finset_fin_succ {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : Finset (Fin (m + 1)) → M) :
    ∑ U : Finset (Fin (m + 1)), f U =
      (∑ S : Finset (Fin m), f (S.map Fin.castSuccEmb)) +
        ∑ S : Finset (Fin m), f (insert (Fin.last m) (S.map Fin.castSuccEmb)) := by
  rw [← Equiv.sum_comp (finsetFinSuccEquiv m) f, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [finsetFinSuccEquiv, Equiv.coe_fn_mk, Bool.cond_true, Bool.cond_false, add_comm]

private lemma two_mul_sum_finset_sum_real {m : ℕ} (b : Fin m → ℝ) :
    2 * ∑ S : Finset (Fin m), (∑ j ∈ S, b j) = (2 : ℝ) ^ m * ∑ j : Fin m, b j := by
  induction m with
  | zero =>
    have h0 : ∀ S : Finset (Fin 0), ∑ j ∈ S, b j = 0 := fun S ↦ by
      rw [Finset.eq_empty_of_isEmpty S]; simp
    simp [h0]
  | succ m ih =>
    rw [sum_finset_fin_succ, Fin.sum_univ_castSucc]
    let b' : Fin m → ℝ := fun j ↦ b j.castSucc
    have hnotMem : ∀ S : Finset (Fin m), Fin.last m ∉ S.map Fin.castSuccEmb := by
      intro S
      simp only [Finset.mem_map, Fin.castSuccEmb_apply]
      rintro ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    have hmap : ∀ S : Finset (Fin m), ∑ j ∈ S.map Fin.castSuccEmb, b j = ∑ j ∈ S, b' j := by
      intro S; simp [b']
    have hins : ∀ S : Finset (Fin m),
        ∑ j ∈ insert (Fin.last m) (S.map Fin.castSuccEmb), b j =
          b (Fin.last m) + ∑ j ∈ S, b' j := by
      intro S; rw [Finset.sum_insert (hnotMem S), hmap]
    simp only [hmap, hins, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hih := ih b'
    rw [pow_succ]
    linarith

private lemma four_mul_sum_finset_sum_sq_real {m : ℕ} (b : Fin m → ℝ) :
    4 * ∑ S : Finset (Fin m), (∑ j ∈ S, b j) ^ 2 =
      (2 : ℝ) ^ m * ((∑ j : Fin m, (b j) ^ 2) + (∑ j : Fin m, b j) ^ 2) := by
  induction m with
  | zero =>
    have h0 : ∀ S : Finset (Fin 0), ∑ j ∈ S, b j = 0 := fun S ↦ by
      rw [Finset.eq_empty_of_isEmpty S]; simp
    simp [h0]
  | succ m ih =>
    rw [sum_finset_fin_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    let b' : Fin m → ℝ := fun j ↦ b j.castSucc
    have hnotMem : ∀ S : Finset (Fin m), Fin.last m ∉ S.map Fin.castSuccEmb := by
      intro S
      simp only [Finset.mem_map, Fin.castSuccEmb_apply]
      rintro ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    have hmap : ∀ S : Finset (Fin m), ∑ j ∈ S.map Fin.castSuccEmb, b j = ∑ j ∈ S, b' j := by
      intro S; simp [b']
    have hins : ∀ S : Finset (Fin m),
        (∑ j ∈ insert (Fin.last m) (S.map Fin.castSuccEmb), b j) ^ 2 =
          (b (Fin.last m)) ^ 2 + 2 * b (Fin.last m) * (∑ j ∈ S, b' j) + (∑ j ∈ S, b' j) ^ 2 := by
      intro S
      rw [Finset.sum_insert (hnotMem S), hmap]
      ring
    simp only [hmap, hins, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have hih := ih b'
    have hlin := two_mul_sum_finset_sum_real b'
    have hlhs :
        4 * ((∑ S : Finset (Fin m), (∑ j ∈ S, b' j) ^ 2) +
            ((2 : ℝ) ^ m * b (Fin.last m) ^ 2 +
              2 * b (Fin.last m) * (∑ S : Finset (Fin m), ∑ j ∈ S, b' j) +
              ∑ S : Finset (Fin m), (∑ j ∈ S, b' j) ^ 2)) =
          2 * (4 * ∑ S : Finset (Fin m), (∑ j ∈ S, b' j) ^ 2) +
            4 * b (Fin.last m) * (2 * ∑ S : Finset (Fin m), ∑ j ∈ S, b' j) +
            4 * (2 : ℝ) ^ m * b (Fin.last m) ^ 2 := by ring
    rw [hlhs, hih, hlin, pow_succ]
    dsimp only [b']
    ring

namespace IsPosSumDistinctSeq

/-- Scaled first-moment identity for `ha.sortedInitSubsetSum`, valid for all `n : ℕ`:
`2 * ∑ i, t_i = 2 ^ (n - 1) * initSum a`. -/
theorem two_mul_sum_sortedInitSubsetSum {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    2 * ∑ i : Fin (2 ^ (n - 1)), ha.sortedInitSubsetSum i = 2 ^ (n - 1) * initSum a := by
  have hrev :
      (∑ i : Fin (2 ^ (n - 1)), ha.sortedInitSubsetSum i.rev) =
        ∑ i : Fin (2 ^ (n - 1)), ha.sortedInitSubsetSum i :=
    Equiv.sum_comp Fin.revPerm fun i ↦ ha.sortedInitSubsetSum i
  calc
    2 * ∑ i : Fin (2 ^ (n - 1)), ha.sortedInitSubsetSum i
      = (∑ i : Fin (2 ^ (n - 1)), ha.sortedInitSubsetSum i) +
          ∑ i : Fin (2 ^ (n - 1)), ha.sortedInitSubsetSum i.rev := by omega
    _ = ∑ i : Fin (2 ^ (n - 1)),
          (ha.sortedInitSubsetSum i + ha.sortedInitSubsetSum i.rev) := Finset.sum_add_distrib.symm
    _ = ∑ _i : Fin (2 ^ (n - 1)), initSum a := by
          simp only [ha.sortedInitSubsetSum_add_rev]
    _ = 2 ^ (n - 1) * initSum a := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- First-moment identity for `ha.sortedInitSubsetSum` when `2 ≤ n`:
`∑ i, t_i = 2 ^ (n - 2) * initSum a`. -/
theorem sum_sortedInitSubsetSum {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    ∑ i : Fin (2 ^ (n - 1)), ha.sortedInitSubsetSum i = 2 ^ (n - 2) * initSum a := by
  have htwo := ha.two_mul_sum_sortedInitSubsetSum
  have hrhs : 2 ^ (n - 1) * initSum a = 2 * (2 ^ (n - 2) * initSum a) := by
    have hexp : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [hexp, Nat.pow_succ]
    ring
  rw [hrhs] at htwo
  omega

/-- Scaled second-moment identity for `ha.sortedInitSubsetSum`, valid for all `n : ℕ`:
`4 * ∑ i, t_i ^ 2 = 2 ^ (n - 1) * ((∑ j, a_j ^ 2) + (initSum a) ^ 2)`. -/
theorem four_mul_sum_sortedInitSubsetSum_sq {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    4 * ∑ i : Fin (2 ^ (n - 1)), (ha.sortedInitSubsetSum i) ^ 2 =
      2 ^ (n - 1) * ((∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩) ^ 2) + (initSum a) ^ 2) := by
  rw [← @Nat.cast_inj ℝ]
  push_cast
  rw [ha.sum_sortedInitSubsetSum_comp (fun x : ℕ ↦ (x : ℝ) ^ 2)]
  simpa only [initSubsetSum_def, initSum_def, Nat.cast_sum] using
    four_mul_sum_finset_sum_sq_real (fun j : Fin (n - 1) ↦ (a ⟨j.1, by omega⟩ : ℝ))

/-- Scaled second-moment identity with factor `8` and `2 ^ n` for `1 ≤ n`. -/
theorem eight_mul_sum_sortedInitSubsetSum_sq {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    8 * ∑ i : Fin (2 ^ (n - 1)), (ha.sortedInitSubsetSum i) ^ 2 =
      2 ^ n * ((∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩) ^ 2) + (initSum a) ^ 2) := by
  have hfour := ha.four_mul_sum_sortedInitSubsetSum_sq
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hexp : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hexp, Nat.pow_succ]
    rw [Nat.mul_comm]
  calc
    8 * ∑ i : Fin (2 ^ (n - 1)), (ha.sortedInitSubsetSum i) ^ 2
      = 2 * (4 * ∑ i : Fin (2 ^ (n - 1)), (ha.sortedInitSubsetSum i) ^ 2) := by ring
    _ = 2 * (2 ^ (n - 1) * ((∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩) ^ 2) + (initSum a) ^ 2)) := by
          rw [hfour]
    _ = 2 ^ n * ((∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩) ^ 2) + (initSum a) ^ 2) := by
          rw [← Nat.mul_assoc, ← hpow]

/-- Second-moment identity for `ha.sortedInitSubsetSum` when `3 ≤ n`:
`∑ i, t_i ^ 2 = 2 ^ (n - 3) * ((∑ j, a_j ^ 2) + (initSum a) ^ 2)`. -/
theorem sum_sortedInitSubsetSum_sq {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    ∑ i : Fin (2 ^ (n - 1)), (ha.sortedInitSubsetSum i) ^ 2 =
      2 ^ (n - 3) * ((∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩) ^ 2) + (initSum a) ^ 2) := by
  have hfour := ha.four_mul_sum_sortedInitSubsetSum_sq
  have hpow : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    have hexp : n - 1 = (n - 3) + 2 := by omega
    conv_lhs => rw [hexp, Nat.pow_add]
    ring
  have hrhs :
      2 ^ (n - 1) * ((∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩) ^ 2) + (initSum a) ^ 2) =
        4 * (2 ^ (n - 3) * ((∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩) ^ 2) + (initSum a) ^ 2)) := by
    rw [hpow, Nat.mul_assoc]
  rw [hrhs] at hfour
  omega

/-- Real-valued pairwise-difference square identity, valid for all `n : ℕ`:
`(2 ^ (2 * (n - 1)) / 4) * ∑ j, a_j ^ 2 = ∑_{p.2 < p.1} (t_{p.1} - t_{p.2}) ^ 2`. -/
theorem two_pow_div_four_mul_sum_sq_eq_sum_pair_diff_sq {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    ((2 : ℝ) ^ (2 * (n - 1)) / 4) * ∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩ : ℝ) ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ (n - 1)) × Fin (2 ^ (n - 1)) ↦ p.2 < p.1),
        ((ha.sortedInitSubsetSum p.1 : ℝ) - (ha.sortedInitSubsetSum p.2 : ℝ)) ^ 2 := by
  set m := n - 1
  let t : Fin (2 ^ m) → ℝ := fun i ↦ (ha.sortedInitSubsetSum i : ℝ)
  let lower := Finset.univ.filter (fun p : Fin (2 ^ m) × Fin (2 ^ m) ↦ p.2 < p.1)
  let upper := Finset.univ.filter (fun p : Fin (2 ^ m) × Fin (2 ^ m) ↦ p.1 < p.2)
  have hswap :
      (∑ p ∈ upper, (t p.1 - t p.2) ^ 2) = ∑ p ∈ lower, (t p.1 - t p.2) ^ 2 := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_ ?_
    · intro p hp
      simp only [upper, lower, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact hp
    · intro p hp
      simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨p.swap, hp, Prod.swap_swap p⟩
    · intro p _
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
  have hfull :
      (∑ p : Fin (2 ^ m) × Fin (2 ^ m), (t p.1 - t p.2) ^ 2) =
        2 * ∑ p ∈ lower, (t p.1 - t p.2) ^ 2 := by
    have hdisj : Disjoint lower upper := by
      rw [Finset.disjoint_filter]
      intro p _ hp₁ hp₂
      exact lt_asymm hp₁ hp₂
    have hrest :
        (∑ p ∈ (lower ∪ upper)ᶜ, (t p.1 - t p.2) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [lower, upper, Finset.mem_compl, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or, not_lt] at hp
      have heq : p.1 = p.2 := le_antisymm hp.1 hp.2
      simp [heq]
    have htotal := (Finset.sum_add_sum_compl (lower ∪ upper) fun p ↦ (t p.1 - t p.2) ^ 2).symm
    rw [hrest, add_zero, Finset.sum_union hdisj, hswap] at htotal
    linarith
  have hexpand :
      (∑ p : Fin (2 ^ m) × Fin (2 ^ m), (t p.1 - t p.2) ^ 2) =
        2 * (2 : ℝ) ^ m * (∑ i : Fin (2 ^ m), (t i) ^ 2) - 2 * (∑ i : Fin (2 ^ m), t i) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin (2 ^ m),
        (∑ j : Fin (2 ^ m), (t i - t j) ^ 2) =
          (2 : ℝ) ^ m * (t i) ^ 2 + (∑ j : Fin (2 ^ m), (t j) ^ 2) -
            2 * t i * ∑ j : Fin (2 ^ m), t j := by
      intro i
      have hsq : ∀ j : Fin (2 ^ m),
          (t i - t j) ^ 2 = (t i) ^ 2 + (t j) ^ 2 - (2 * t i) * t j := fun j ↦ by ring
      simp only [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
    simp only [hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have hmul_sum :
        (∑ x : Fin (2 ^ m), 2 * t x * ∑ j : Fin (2 ^ m), t j) =
          2 * (∑ i : Fin (2 ^ m), t i) ^ 2 := by
      calc
        (∑ x : Fin (2 ^ m), 2 * t x * ∑ j : Fin (2 ^ m), t j)
          = (∑ x : Fin (2 ^ m), t x * (2 * ∑ j : Fin (2 ^ m), t j)) := by
              refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (∑ x : Fin (2 ^ m), t x) * (2 * ∑ j : Fin (2 ^ m), t j) := (Finset.sum_mul _ _ _).symm
        _ = 2 * (∑ i : Fin (2 ^ m), t i) ^ 2 := by ring
    rw [hmul_sum]
    ring
  have hm1 : 2 * ∑ i : Fin (2 ^ m), t i = (2 : ℝ) ^ m * (initSum a : ℝ) := by
    dsimp only [t, m]
    exact_mod_cast ha.two_mul_sum_sortedInitSubsetSum
  have hm2 :
      4 * ∑ i : Fin (2 ^ m), (t i) ^ 2 =
        (2 : ℝ) ^ m * ((∑ j : Fin m, (a ⟨j.1, by omega⟩ : ℝ) ^ 2) + (initSum a : ℝ) ^ 2) := by
    dsimp only [t, m]
    have hnat :
        ((4 * ∑ i : Fin (2 ^ (n - 1)), (ha.sortedInitSubsetSum i) ^ 2 : ℕ) : ℝ) =
          ((2 ^ (n - 1) *
            ((∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩) ^ 2) + (initSum a) ^ 2) : ℕ) : ℝ) :=
      congr_arg Nat.cast ha.four_mul_sum_sortedInitSubsetSum_sq
    push_cast at hnat
    exact hnat
  have hpow2 : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
  have hm1_sq : (2 * ∑ i : Fin (2 ^ m), t i) ^ 2 = ((2 : ℝ) ^ m * (initSum a : ℝ)) ^ 2 := by
    rw [hm1]
  have hm2_mul :
      (2 : ℝ) ^ m * (4 * ∑ i : Fin (2 ^ m), (t i) ^ 2) =
        (2 : ℝ) ^ m * ((2 : ℝ) ^ m *
          ((∑ j : Fin m, (a ⟨j.1, by omega⟩ : ℝ) ^ 2) + (initSum a : ℝ) ^ 2)) :=
    congr_arg ((2 : ℝ) ^ m * ·) hm2
  rw [hpow2]
  linarith [hfull, hexpand, hm1_sq, hm2_mul]

/-- Natural-number pairwise-difference square identity for `2 ≤ n`:
`2 ^ (2 * n - 4) * ∑ j, a_j ^ 2 = ∑_{p.2 < p.1} (t_{p.1} - t_{p.2}) ^ 2`. -/
theorem two_pow_sub_four_mul_sum_sq_eq_sum_pair_diff_sq_nat {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    2 ^ (2 * n - 4) * ∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩) ^ 2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ (n - 1)) × Fin (2 ^ (n - 1)) ↦ p.2 < p.1),
        (ha.sortedInitSubsetSum p.1 - ha.sortedInitSubsetSum p.2) ^ 2 := by
  rw [← @Nat.cast_inj ℝ]
  push_cast
  have hpow : ((2 : ℝ) ^ (2 * n - 4)) = (2 : ℝ) ^ (2 * (n - 1)) / 4 := by
    have hexp : 2 * (n - 1) = (2 * n - 4) + 2 := by omega
    rw [hexp, pow_add]
    ring
  have hrhs :
      (∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ (n - 1)) × Fin (2 ^ (n - 1)) ↦ p.2 < p.1),
        (((ha.sortedInitSubsetSum p.1 - ha.sortedInitSubsetSum p.2 : ℕ) : ℝ) ^ 2)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ (n - 1)) × Fin (2 ^ (n - 1)) ↦ p.2 < p.1),
        ((ha.sortedInitSubsetSum p.1 : ℝ) - (ha.sortedInitSubsetSum p.2 : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Nat.cast_sub (ha.sortedInitSubsetSum_mono (le_of_lt hp))]
  rw [hpow, hrhs]
  exact ha.two_pow_div_four_mul_sum_sq_eq_sum_pair_diff_sq

end IsPosSumDistinctSeq

/-! ### 2. Quantitative Floor-Square Bound and Non-Asymptotic Second-Largest Bounds -/

/-- Sum $\sum_{0 \le j < i < N} \lfloor (i - j) / d \rfloor^2$ of squared floor quotients over all
strictly ordered index pairs in `Fin N`. -/
def pairFloorSqSum (N d : ℕ) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), ((p.1.1 - p.2.1) / d) ^ 2

/-- Definitional equality for `pairFloorSqSum`. -/
theorem pairFloorSqSum_def (N d : ℕ) :
    pairFloorSqSum N d =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1), ((p.1.1 - p.2.1) / d) ^ 2 :=
  rfl

/-- At `N = 0`, `pairFloorSqSum 0 d = 0`. -/
@[simp]
theorem pairFloorSqSum_zero_left (d : ℕ) : pairFloorSqSum 0 d = 0 := rfl

/-- Grouping strictly ordered pairs `(i, j)` in `Fin N` by their difference `m = i - j` over
`Finset.range N`. -/
theorem pairFloorSqSum_eq_sum_range (N d : ℕ) :
    pairFloorSqSum N d = ∑ m ∈ Finset.range N, (N - m) * (m / d) ^ 2 := by
  have hunfiltered : ∀ K : ℕ,
      pairFloorSqSum K d = ∑ i : Fin K, ∑ j : Fin K, ((i.1 - j.1) / d) ^ 2 := by
    intro K
    rw [pairFloorSqSum_def,
      ← Fintype.sum_prod_type (fun p : Fin K × Fin K ↦ ((p.1.1 - p.2.1) / d) ^ 2)]
    have hrest :
        (∑ p ∈ (Finset.univ.filter fun p : Fin K × Fin K ↦ p.2 < p.1)ᶜ,
          ((p.1.1 - p.2.1) / d) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
      have hsub : p.1.1 - p.2.1 = 0 := Nat.sub_eq_zero_of_le hp
      simp [hsub]
    have htot := Finset.sum_add_sum_compl
      (Finset.univ.filter fun p : Fin K × Fin K ↦ p.2 < p.1)
      (fun p : Fin K × Fin K ↦ ((p.1.1 - p.2.1) / d) ^ 2)
    omega
  rw [hunfiltered]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev :
        (∑ i : Fin N, ∑ j : Fin (N + 1), (((i.castSucc : ℕ) - j.1) / d) ^ 2) =
          ∑ i : Fin N, ∑ j : Fin N, ((i.1 - j.1) / d) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp
    have htop :
        (∑ j : Fin (N + 1), (((Fin.last N : ℕ) - j.1) / d) ^ 2) =
          ∑ m ∈ Finset.range (N + 1), (m / d) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc, Nat.sub_self, Nat.zero_div, sq, mul_zero, add_zero]
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), Nat.zero_div, mul_zero, zero_add]
      refine Finset.sum_bij (fun j _ ↦ N - j.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j _; simp only [Finset.mem_Ico]; have := j.2; omega
      · intro j₁ _ j₂ _ h; have := j₁.2; have := j₂.2; exact Fin.ext (by omega)
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        exact ⟨⟨N - m, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
    have hstep_rhs :
        (∑ m ∈ Finset.range N, (N - m) * (m / d) ^ 2) +
            ∑ m ∈ Finset.range (N + 1), (m / d) ^ 2 =
          ∑ m ∈ Finset.range (N + 1), (N + 1 - m) * (m / d) ^ 2 := by
      rw [Finset.sum_range_succ (fun m ↦ (m / d) ^ 2) N,
        Finset.sum_range_succ (fun m ↦ (N + 1 - m) * (m / d) ^ 2) N,
        ← add_assoc, ← Finset.sum_add_distrib]
      have hterm : ∀ m ∈ Finset.range N,
          (N - m) * (m / d) ^ 2 + (m / d) ^ 2 = (N + 1 - m) * (m / d) ^ 2 := by
        intro m hm
        have hm_lt : m < N := Finset.mem_range.mp hm
        have hsub : N + 1 - m = (N - m) + 1 := by omega
        rw [hsub, Nat.succ_mul]
      rw [Finset.sum_congr rfl hterm]
      have hlast : N + 1 - N = 1 := by omega
      rw [hlast, one_mul]
    rw [hprev, htop, ih, hstep_rhs]

/-- Grouping `pairFloorSqSum N d` over positive differences `m ∈ Finset.Ico 1 N`. -/
theorem pairFloorSqSum_eq_sum_Ico (N d : ℕ) :
    pairFloorSqSum N d = ∑ m ∈ Finset.Ico 1 N, (N - m) * (m / d) ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [pairFloorSqSum_eq_sum_range, Finset.sum_range_eq_add_Ico _ hN]
    simp

/-- Monotonicity of `pairFloorSqSum N d` in the first argument `N`. -/
theorem pairFloorSqSum_mono_left {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (d : ℕ) :
    pairFloorSqSum N₁ d ≤ pairFloorSqSum N₂ d := by
  rw [pairFloorSqSum_eq_sum_range, pairFloorSqSum_eq_sum_range]
  calc
    ∑ m ∈ Finset.range N₁, (N₁ - m) * (m / d) ^ 2
      ≤ ∑ m ∈ Finset.range N₁, (N₂ - m) * (m / d) ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hN m)
    _ ≤ ∑ m ∈ Finset.range N₂, (N₂ - m) * (m / d) ^ 2 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hN)

private lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (K d : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.range (K * d), f m =
      ∑ k ∈ Finset.range K, ∑ r ∈ Finset.range d, f (k * d + r) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma two_mul_sum_range_real (d : ℕ) :
    2 * ∑ r ∈ Finset.range d, (r : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma six_mul_sum_range_sq_real (M : ℕ) :
    6 * ∑ k ∈ Finset.range M, (k : ℝ) ^ 2 =
      (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma six_mul_sum_weighted_sq_real (M : ℕ) :
    6 * ∑ k ∈ Finset.range M, (2 * ((M : ℝ) - (k : ℝ)) - 1) * (k : ℝ) ^ 2 =
      (M : ℝ) ^ 4 - 2 * (M : ℝ) ^ 3 + 2 * (M : ℝ) ^ 2 - (M : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        (∑ k ∈ Finset.range M, (2 * (((M + 1 : ℕ) : ℝ) - (k : ℝ)) - 1) * (k : ℝ) ^ 2) =
          (∑ k ∈ Finset.range M, (2 * ((M : ℝ) - (k : ℝ)) - 1) * (k : ℝ) ^ 2) +
            2 * ∑ k ∈ Finset.range M, (k : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [hsplit]
    have hsq := six_mul_sum_range_sq_real M
    push_cast at ih ⊢
    linarith [ih, hsq]

/-- Unconditional algebraic lower bound on `pairFloorSqSum N d` for all `N : ℕ` and `1 ≤ d`:
`((N : ℝ) ^ 4 - 7 * (N : ℝ) ^ 3 * (d : ℝ)) / 3 ≤ 4 * (d : ℝ) ^ 2 * (pairFloorSqSum N d : ℝ)`. -/
theorem sub_div_three_le_four_mul_sq_mul_pairFloorSqSum (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((N : ℝ) ^ 4 - 7 * (N : ℝ) ^ 3 * (d : ℝ)) / 3 ≤
      4 * (d : ℝ) ^ 2 * (pairFloorSqSum N d : ℝ) := by
  by_cases hsmall : (N : ℝ) ≤ 7 * (d : ℝ)
  · have hnonpos : (N : ℝ) ^ 4 - 7 * (N : ℝ) ^ 3 * (d : ℝ) ≤ 0 := by
      have hfac : (N : ℝ) ^ 4 - 7 * (N : ℝ) ^ 3 * (d : ℝ) =
          (N : ℝ) ^ 3 * ((N : ℝ) - 7 * (d : ℝ)) := by ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hrhs_nonneg : 0 ≤ 4 * (d : ℝ) ^ 2 * (pairFloorSqSum N d : ℝ) := by positivity
    linarith
  · push Not at hsmall
    let M : ℕ := N / d
    have hd_pos : 0 < d := by omega
    have hMd_le : M * d ≤ N := Nat.div_mul_le_self N d
    have hN_lt : N < (M + 1) * d := by
      dsimp only [M]
      have hdiv := (Nat.div_add_mod N d).symm
      have hmod := Nat.mod_lt N hd_pos
      have hmul : (N / d + 1) * d = d * (N / d) + d := by ring
      omega
    have hmono : (pairFloorSqSum (M * d) d : ℝ) ≤ (pairFloorSqSum N d : ℝ) :=
      Nat.cast_le.mpr (pairFloorSqSum_mono_left hMd_le d)
    have hMd_exact :
        (d : ℝ) ^ 2 * ((M : ℝ) ^ 4 - 2 * (M : ℝ) ^ 3 + 2 * (M : ℝ) ^ 2 - (M : ℝ)) ≤
          12 * (pairFloorSqSum (M * d) d : ℝ) := by
      rw [pairFloorSqSum_eq_sum_range, sum_range_mul_split]
      push_cast
      have hblock : ∀ k ∈ Finset.range M,
          (d : ℝ) ^ 2 * ((2 * ((M : ℝ) - (k : ℝ)) - 1) * (k : ℝ) ^ 2) ≤
            2 * ∑ r ∈ Finset.range d,
              ((((M * d - (k * d + r) : ℕ) : ℝ)) * (((k * d + r) / d : ℕ) : ℝ) ^ 2) := by
        intro k hk
        have hk_lt : k < M := Finset.mem_range.mp hk
        have hterm : ∀ r ∈ Finset.range d,
            ((((M * d - (k * d + r) : ℕ) : ℝ)) * (((k * d + r) / d : ℕ) : ℝ) ^ 2) =
              ((M : ℝ) * (d : ℝ) - ((k : ℝ) * (d : ℝ) + (r : ℝ))) * (k : ℝ) ^ 2 := by
          intro r hr
          have hr_lt : r < d := Finset.mem_range.mp hr
          have hle_Md : k * d + r ≤ M * d := by
            have hk1 : (k + 1) * d ≤ M * d := Nat.mul_le_mul_right d hk_lt
            have hkr : k * d + r < (k + 1) * d := by rw [Nat.succ_mul]; omega
            omega
          have hdiv_eq : (k * d + r) / d = k := by
            rw [Nat.mul_comm k d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hr_lt, add_zero]
          rw [Nat.cast_sub hle_Md, hdiv_eq]
          push_cast
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        have hr_sum := two_mul_sum_range_real d
        have hd_nonneg : 0 ≤ (d : ℝ) * (k : ℝ) ^ 2 := by positivity
        nlinarith [hr_sum, hd_nonneg]
      have hsum_blocks := Finset.sum_le_sum hblock
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_blocks
      have hweighted := six_mul_sum_weighted_sq_real M
      linarith [mul_le_mul_of_nonneg_left hsum_blocks (by norm_num : (0 : ℝ) ≤ 6),
        congr_arg ((d : ℝ) ^ 2 * ·) hweighted]
    have hY_ge_N : (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * (d : ℝ) := by
      exact_mod_cast le_of_lt hN_lt
    have hpoly_step :
        (N : ℝ) ^ 4 - 7 * (N : ℝ) ^ 3 * (d : ℝ) ≤
          (((M + 1 : ℕ) : ℝ) * (d : ℝ)) ^ 4 -
            7 * (((M + 1 : ℕ) : ℝ) * (d : ℝ)) ^ 3 * (d : ℝ) := by
      set Y : ℝ := ((M + 1 : ℕ) : ℝ) * (d : ℝ)
      have h1 : (N : ℝ) ^ 3 ≤ Y ^ 3 :=
        pow_le_pow_left₀ (by positivity) hY_ge_N 3
      have h2 : (N : ℝ) - 7 * (d : ℝ) ≤ Y - 7 * (d : ℝ) := by linarith
      have hmul : (N : ℝ) ^ 3 * ((N : ℝ) - 7 * (d : ℝ)) ≤ Y ^ 3 * (Y - 7 * (d : ℝ)) :=
        mul_le_mul h1 h2 (by linarith) (by positivity)
      linarith [show (N : ℝ) ^ 4 - 7 * (N : ℝ) ^ 3 * (d : ℝ) =
          (N : ℝ) ^ 3 * ((N : ℝ) - 7 * (d : ℝ)) by ring,
        show Y ^ 4 - 7 * Y ^ 3 * (d : ℝ) = Y ^ 3 * (Y - 7 * (d : ℝ)) by ring]
    have hgap :
        (((M + 1 : ℕ) : ℝ) * (d : ℝ)) ^ 4 -
            7 * (((M + 1 : ℕ) : ℝ) * (d : ℝ)) ^ 3 * (d : ℝ) ≤
          (d : ℝ) ^ 4 * ((M : ℝ) ^ 4 - 2 * (M : ℝ) ^ 3 + 2 * (M : ℝ) ^ 2 - (M : ℝ)) := by
      have hdiff :
          (d : ℝ) ^ 4 * ((M : ℝ) ^ 4 - 2 * (M : ℝ) ^ 3 + 2 * (M : ℝ) ^ 2 - (M : ℝ)) -
              ((((M + 1 : ℕ) : ℝ) * (d : ℝ)) ^ 4 -
                7 * (((M + 1 : ℕ) : ℝ) * (d : ℝ)) ^ 3 * (d : ℝ)) =
            (d : ℝ) ^ 4 * ((M : ℝ) ^ 3 + 17 * (M : ℝ) ^ 2 + 16 * (M : ℝ) + 6) := by
        push_cast
        ring
      have hpos : 0 ≤ (d : ℝ) ^ 4 * ((M : ℝ) ^ 3 + 17 * (M : ℝ) ^ 2 + 16 * (M : ℝ) + 6) := by
        positivity
      linarith
    have hscale := mul_le_mul_of_nonneg_left hMd_exact (show 0 ≤ (d : ℝ) ^ 2 by positivity)
    have hmono_scale :=
      mul_le_mul_of_nonneg_left hmono (show 0 ≤ 12 * (d : ℝ) ^ 2 by positivity)
    linarith

namespace IsPosSumDistinctSeq

/-- Combining the pairwise-difference square identity with the iterated floor bound yields
`4 * a_n ^ 2 * pairFloorSqSum (2 ^ (n - 1)) a_n ≤ (2 ^ (2 * (n - 1)) / 4) * ∑ j, a_j ^ 2`. -/
theorem four_mul_last_sq_mul_pairFloorSqSum_le {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    4 * (a ⟨n - 1, by omega⟩ : ℝ) ^ 2 *
        (pairFloorSqSum (2 ^ (n - 1)) (a ⟨n - 1, by omega⟩) : ℝ) ≤
      ((2 : ℝ) ^ (2 * (n - 1)) / 4) * ∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩ : ℝ) ^ 2 := by
  rw [ha.two_pow_div_four_mul_sum_sq_eq_sum_pair_diff_sq, pairFloorSqSum_def]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hstep := ha.two_mul_last_mul_div_le_sortedInitSubsetSum_sub hn (le_of_lt hp)
  have hsq :
      (2 * a ⟨n - 1, by omega⟩ * ((p.1.1 - p.2.1) / a ⟨n - 1, by omega⟩)) ^ 2 ≤
        (ha.sortedInitSubsetSum p.1 - ha.sortedInitSubsetSum p.2) ^ 2 :=
    Nat.pow_le_pow_left hstep 2
  have hcast : ((((2 * a ⟨n - 1, by omega⟩ *
      ((p.1.1 - p.2.1) / a ⟨n - 1, by omega⟩)) ^ 2 : ℕ) : ℝ)) ≤
        (((ha.sortedInitSubsetSum p.1 - ha.sortedInitSubsetSum p.2) ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hsq
  simp only [Nat.cast_pow, Nat.cast_sub (ha.sortedInitSubsetSum_mono (le_of_lt hp))] at hcast
  push_cast at hcast
  linarith

/-- Unconditional quantitative lower bound on $\sum_{j=0}^{n-2} a_j^2$ for all `1 ≤ n`:
`(1 - 14 * a_n / 2 ^ n) * (2 ^ (2 * n) / 3) ≤ ∑ j, a_j ^ 2`. -/
theorem sum_sq_init_ge {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    (1 - 14 * (a ⟨n - 1, by omega⟩ : ℝ) / (2 : ℝ) ^ n) * ((2 : ℝ) ^ (2 * n) / 3) ≤
      ∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩ : ℝ) ^ 2 := by
  let N : ℕ := 2 ^ (n - 1)
  let d : ℕ := a ⟨n - 1, by omega⟩
  have hd : 1 ≤ d := ha.pos ⟨n - 1, by omega⟩
  have hfloor := sub_div_three_le_four_mul_sq_mul_pairFloorSqSum N hd
  have hupper := ha.four_mul_last_sq_mul_pairFloorSqSum_le hn
  have hcomb :
      (((N : ℝ) ^ 4 - 7 * (N : ℝ) ^ 3 * (d : ℝ)) / 3) ≤
        ((2 : ℝ) ^ (2 * (n - 1)) / 4) * ∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩ : ℝ) ^ 2 :=
    le_trans hfloor hupper
  have hN_eq : (N : ℝ) = (2 : ℝ) ^ (n - 1) := by simp [N]
  have hpow_n : (2 : ℝ) ^ n = 2 * (N : ℝ) := by
    have hexp : n = (n - 1) + 1 := by omega
    rw [hexp, pow_succ, hN_eq]; ring
  have hpow_2m : (2 : ℝ) ^ (2 * (n - 1)) = (N : ℝ) ^ 2 := by
    rw [hN_eq, mul_comm 2 (n - 1), pow_mul]
  have hpow_2n : (2 : ℝ) ^ (2 * n) = 4 * (N : ℝ) ^ 2 := by
    have h2 : 2 * n = (n - 1) * 2 + 2 := by omega
    rw [h2, pow_add, pow_mul, hN_eq]; ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_eq]; positivity
  have hN_sq_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [hpow_2m] at hcomb
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ 4 / (N : ℝ) ^ 2 by positivity)
  have hlhs_eq :
      (4 / (N : ℝ) ^ 2) * (((N : ℝ) ^ 4 - 7 * (N : ℝ) ^ 3 * (d : ℝ)) / 3) =
        (1 - 14 * (d : ℝ) / (2 : ℝ) ^ n) * ((2 : ℝ) ^ (2 * n) / 3) := by
    rw [hpow_n, hpow_2n]
    field_simp [hN_pos.ne']
    ring
  have hrhs_eq :
      (4 / (N : ℝ) ^ 2) * (((N : ℝ) ^ 2 / 4) *
          ∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩ : ℝ) ^ 2) =
        ∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩ : ℝ) ^ 2 := by
    field_simp [hN_sq_pos.ne']
  rwa [hlhs_eq, hrhs_eq] at hmul

/-- Unconditional quantitative lower bound on `(n - 1) * a_{n-1} ^ 2` for all `2 ≤ n`. -/
theorem mul_sq_second_last_ge {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) :
    (1 - 14 * (a ⟨n - 1, by omega⟩ : ℝ) / (2 : ℝ) ^ n) * ((2 : ℝ) ^ (2 * n) / 3) ≤
      ((n - 1 : ℕ) : ℝ) * (a ⟨n - 2, by omega⟩ : ℝ) ^ 2 := by
  refine le_trans (ha.sum_sq_init_ge (by omega)) ?_
  calc
    ∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩ : ℝ) ^ 2
      ≤ ∑ _j : Fin (n - 1), (a ⟨n - 2, by omega⟩ : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle : (a ⟨j.1, by omega⟩ : ℝ) ≤ (a ⟨n - 2, by omega⟩ : ℝ) :=
          Nat.cast_le.mpr (ha.entry_le_second_last hn j)
        exact pow_le_pow_left₀ (by positivity) hle 2
    _ = ((n - 1 : ℕ) : ℝ) * (a ⟨n - 2, by omega⟩ : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Explicit non-asymptotic lower bound on the second-largest entry `a ⟨n - 2, _⟩` whenever
`2 ≤ n` and `14 * a ⟨n - 1, _⟩ ≤ 2 ^ n`. -/
theorem second_last_ge_of_last_le {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : IsPosSumDistinctSeq a) (hsub : 14 * (a ⟨n - 1, by omega⟩ : ℝ) ≤ (2 : ℝ) ^ n) :
    Real.sqrt (1 - 14 * (a ⟨n - 1, by omega⟩ : ℝ) / (2 : ℝ) ^ n) * (2 / Real.sqrt 3) *
        ((2 : ℝ) ^ (n - 1) / Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
      (a ⟨n - 2, by omega⟩ : ℝ) := by
  let c : ℝ := 1 - 14 * (a ⟨n - 1, by omega⟩ : ℝ) / (2 : ℝ) ^ n
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c]
    rw [sub_nonneg, div_le_one hpow_pos]
    exact hsub
  have hm_pos_nat : 0 < n - 1 := by omega
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hsq_bound := ha.mul_sq_second_last_ge hn
  have hdiv :
      c * ((2 : ℝ) ^ (2 * n) / 3) / ((n - 1 : ℕ) : ℝ) ≤ (a ⟨n - 2, by omega⟩ : ℝ) ^ 2 := by
    rw [div_le_iff₀ hm_pos]
    linarith
  have hpow_2n : (2 : ℝ) ^ (2 * n) = 4 * ((2 : ℝ) ^ (n - 1)) ^ 2 := by
    have h2 : 2 * n = (n - 1) * 2 + 2 := by omega
    rw [h2, pow_add, pow_mul]; ring
  have hlhs_sq :
      (Real.sqrt c * (2 / Real.sqrt 3) *
          ((2 : ℝ) ^ (n - 1) / Real.sqrt ((n - 1 : ℕ) : ℝ))) ^ 2 =
        c * ((2 : ℝ) ^ (2 * n) / 3) / ((n - 1 : ℕ) : ℝ) := by
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
    have hsqrtm_ne : Real.sqrt ((n - 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt hc_nonneg,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hm_pos.le, hpow_2n]
    field_simp [hm_pos.ne']
    ring
  rw [← hlhs_sq] at hdiv
  have hlhs_nonneg :
      0 ≤ Real.sqrt c * (2 / Real.sqrt 3) *
        ((2 : ℝ) ^ (n - 1) / Real.sqrt ((n - 1 : ℕ) : ℝ)) := by positivity
  nlinarith [sq_nonneg ((a ⟨n - 2, by omega⟩ : ℝ) -
    Real.sqrt c * (2 / Real.sqrt 3) * ((2 : ℝ) ^ (n - 1) / Real.sqrt ((n - 1 : ℕ) : ℝ)))]

end IsPosSumDistinctSeq

/-! ### 3. Subexponential Asymptotic Lower Bounds and Constant Comparison -/

/-- Under the subexponential hypothesis $a_n / 2^n \to 0$ along a sequence of sum-distinct tuples,
$\sum_{j=0}^{n-2} a_j^2 \ge (1 - o(1)) 2^{2n} / 3$. -/
theorem exists_tendsto_zero_sum_sq_init_ge_of_subexponential {nSeq : ℕ → ℕ}
    (hn : ∀ k, 2 ≤ nSeq k) {aSeq : ∀ k, Fin (nSeq k) → ℕ}
    (ha : ∀ k, IsPosSumDistinctSeq (aSeq k))
    (h_subexp :
      Filter.Tendsto
        (fun k ↦ (aSeq k ⟨nSeq k - 1, by have := hn k; omega⟩ : ℝ) / (2 : ℝ) ^ (nSeq k))
        Filter.atTop (nhds 0)) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ k, (1 - δ k) * ((2 : ℝ) ^ (2 * nSeq k) / 3) ≤
        ∑ j : Fin (nSeq k - 1), (aSeq k ⟨j.1, by have := hn k; omega⟩ : ℝ) ^ 2 := by
  refine ⟨fun k ↦ 14 * ((aSeq k ⟨nSeq k - 1, by have := hn k; omega⟩ : ℝ) / (2 : ℝ) ^ (nSeq k)),
    ?_, fun k ↦ ?_⟩
  · simpa only [mul_zero] using h_subexp.const_mul 14
  · simpa only [mul_div_assoc] using (ha k).sum_sq_init_ge (by have := hn k; omega)

/-- Under the subexponential hypothesis $a_n / 2^n \to 0$ along a sequence of sum-distinct tuples,
$a_{n-1} \ge (2 / \sqrt{3} - o(1)) 2^{n-1} / \sqrt{n - 1}$. -/
theorem exists_tendsto_zero_second_last_ge_of_subexponential {nSeq : ℕ → ℕ}
    (hn : ∀ k, 2 ≤ nSeq k) {aSeq : ∀ k, Fin (nSeq k) → ℕ}
    (ha : ∀ k, IsPosSumDistinctSeq (aSeq k))
    (h_subexp :
      Filter.Tendsto
        (fun k ↦ (aSeq k ⟨nSeq k - 1, by have := hn k; omega⟩ : ℝ) / (2 : ℝ) ^ (nSeq k))
        Filter.atTop (nhds 0)) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ k, (2 / Real.sqrt 3 - ε k) *
          ((2 : ℝ) ^ (nSeq k - 1) / Real.sqrt ((nSeq k - 1 : ℕ) : ℝ)) ≤
        (aSeq k ⟨nSeq k - 2, by have := hn k; omega⟩ : ℝ) := by
  let r : ℕ → ℝ := fun k ↦
    (aSeq k ⟨nSeq k - 1, by have := hn k; omega⟩ : ℝ) / (2 : ℝ) ^ (nSeq k)
  let Φ : ℝ → ℝ := fun u ↦ (2 / Real.sqrt 3) * (1 - Real.sqrt (1 - 14 * u))
  refine ⟨fun k ↦ Φ (r k), ?_, fun k ↦ ?_⟩
  · have hcont : Continuous Φ :=
      continuous_const.mul (continuous_const.sub
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul continuous_id))))
    have h0 : (0 : ℝ) = Φ 0 := by simp [Φ]
    rw [h0]
    exact (hcont.tendsto 0).comp h_subexp
  · have hnk := hn k
    by_cases hle : 14 * (aSeq k ⟨nSeq k - 1, by omega⟩ : ℝ) ≤ (2 : ℝ) ^ (nSeq k)
    · have hcoef :
          2 / Real.sqrt 3 - Φ (r k) =
            Real.sqrt (1 - 14 * (aSeq k ⟨nSeq k - 1, by omega⟩ : ℝ) / (2 : ℝ) ^ (nSeq k)) *
              (2 / Real.sqrt 3) := by
        dsimp only [Φ, r]
        rw [← mul_div_assoc]
        ring
      rw [hcoef]
      exact (ha k).second_last_ge_of_last_le hnk hle
    · push Not at hle
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (nSeq k) := by positivity
      have hneg : 1 - 14 * r k ≤ 0 := by
        dsimp only [r]
        have hgt : 1 < 14 * ((aSeq k ⟨nSeq k - 1, by omega⟩ : ℝ) / (2 : ℝ) ^ (nSeq k)) := by
          rwa [← mul_div_assoc, one_lt_div hpow_pos]
        linarith
      have hsqrt0 : Real.sqrt (1 - 14 * r k) = 0 := Real.sqrt_eq_zero_of_nonpos hneg
      have hzero : 2 / Real.sqrt 3 - Φ (r k) = 0 := by
        dsimp only [Φ]
        rw [hsqrt0]
        ring
      rw [hzero, zero_mul]
      positivity

/-- Equivalent $2^n$-normalized subexponential lower bound
$a_{n-1} \ge (1 / \sqrt{3} - o(1)) 2^n / \sqrt{n - 1}$. -/
theorem exists_tendsto_zero_second_last_ge_two_pow_of_subexponential {nSeq : ℕ → ℕ}
    (hn : ∀ k, 2 ≤ nSeq k) {aSeq : ∀ k, Fin (nSeq k) → ℕ}
    (ha : ∀ k, IsPosSumDistinctSeq (aSeq k))
    (h_subexp :
      Filter.Tendsto
        (fun k ↦ (aSeq k ⟨nSeq k - 1, by have := hn k; omega⟩ : ℝ) / (2 : ℝ) ^ (nSeq k))
        Filter.atTop (nhds 0)) :
    ∃ ε' : ℕ → ℝ, Filter.Tendsto ε' Filter.atTop (nhds 0) ∧
      ∀ k, (1 / Real.sqrt 3 - ε' k) *
          ((2 : ℝ) ^ (nSeq k) / Real.sqrt ((nSeq k - 1 : ℕ) : ℝ)) ≤
        (aSeq k ⟨nSeq k - 2, by have := hn k; omega⟩ : ℝ) := by
  obtain ⟨ε, hε, hbound⟩ :=
    exists_tendsto_zero_second_last_ge_of_subexponential hn ha h_subexp
  refine ⟨fun k ↦ ε k / 2, ?_, fun k ↦ ?_⟩
  · simpa only [zero_div] using hε.div_const 2
  · have hpow : (2 : ℝ) ^ (nSeq k) = 2 * (2 : ℝ) ^ (nSeq k - 1) := by
      have hexp : nSeq k = (nSeq k - 1) + 1 := by have := hn k; omega
      conv_lhs => rw [hexp, pow_succ]
      ring
    have heq :
        (1 / Real.sqrt 3 - ε k / 2) *
            ((2 : ℝ) ^ (nSeq k) / Real.sqrt ((nSeq k - 1 : ℕ) : ℝ)) =
          (2 / Real.sqrt 3 - ε k) *
            ((2 : ℝ) ^ (nSeq k - 1) / Real.sqrt ((nSeq k - 1 : ℕ) : ℝ)) := by
      rw [hpow]; ring
    rw [heq]
    exact hbound k

/-- Uniform $(\varepsilon, \eta)$ lower bound on the second-largest entry across all sum-distinct
sequences satisfying $a_n \le \eta 2^n$. -/
theorem exists_pos_second_last_ge (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ ⦃n : ℕ⦄ (hn : 2 ≤ n) ⦃a : Fin n → ℕ⦄,
      IsPosSumDistinctSeq a → (a ⟨n - 1, by omega⟩ : ℝ) ≤ η * (2 : ℝ) ^ n →
        (2 / Real.sqrt 3 - ε) * ((2 : ℝ) ^ (n - 1) / Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
          (a ⟨n - 2, by omega⟩ : ℝ) := by
  let η : ℝ := min (1 / 28) (ε * Real.sqrt 3 / 28)
  have hη_pos : 0 < η := by
    dsimp only [η]
    exact lt_min (by norm_num) (by positivity)
  refine ⟨η, hη_pos, fun n hn a ha hlast ↦ ?_⟩
  have hη_le1 : η ≤ 1 / 28 := min_le_left _ _
  have hη_le2 : η ≤ ε * Real.sqrt 3 / 28 := min_le_right _ _
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsub : 14 * (a ⟨n - 1, by omega⟩ : ℝ) ≤ (2 : ℝ) ^ n := by
    nlinarith [hlast, hη_le1, hpow_pos]
  let u : ℝ := 14 * (a ⟨n - 1, by omega⟩ : ℝ) / (2 : ℝ) ^ n
  have hu_nonneg : 0 ≤ u := by positivity
  have hu_le1 : u ≤ 1 := by
    dsimp only [u]
    rwa [div_le_one hpow_pos]
  have h1mu_le_sqrt : 1 - u ≤ Real.sqrt (1 - u) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have hu_le_eta : u ≤ 14 * η := by
    dsimp only [u]
    rw [div_le_iff₀ hpow_pos]
    linarith
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hcoef_le : 2 / Real.sqrt 3 - ε ≤ Real.sqrt (1 - u) * (2 / Real.sqrt 3) := by
    have hprod : (2 / Real.sqrt 3) * (14 * η) ≤ ε := by
      calc
        (2 / Real.sqrt 3) * (14 * η)
          ≤ (2 / Real.sqrt 3) * (14 * (ε * Real.sqrt 3 / 28)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε := by field_simp [hsqrt3_pos.ne']; ring
    have hstep1 : 2 / Real.sqrt 3 - ε ≤ (1 - u) * (2 / Real.sqrt 3) := by
      have hmul_u : (2 / Real.sqrt 3) * u ≤ (2 / Real.sqrt 3) * (14 * η) :=
        mul_le_mul_of_nonneg_left hu_le_eta (by positivity)
      linarith
    have hstep2 : (1 - u) * (2 / Real.sqrt 3) ≤ Real.sqrt (1 - u) * (2 / Real.sqrt 3) :=
      mul_le_mul_of_nonneg_right h1mu_le_sqrt (by positivity)
    exact le_trans hstep1 hstep2
  have hfac_nonneg : 0 ≤ (2 : ℝ) ^ (n - 1) / Real.sqrt ((n - 1 : ℕ) : ℝ) := by positivity
  exact le_trans (mul_le_mul_of_nonneg_right hcoef_le hfac_nonneg)
    (ha.second_last_ge_of_last_le hn hsub)

section FinsetFormulation

open Finset

/-- For any finite set `A` of cardinality `n` with `2 ≤ n`, `A.orderEmbOfFin` maps `n - 2` to the
second-largest element `(A.erase (A.max' _)).max' _`. -/
theorem orderEmbOfFin_sub_two_eq_max'_erase_max' {α : Type*} [LinearOrder α] {A : Finset α}
    {n : ℕ} (hn : #A = n) (hn2 : 2 ≤ n)
    (hne : A.Nonempty := card_pos.mp (by omega))
    (herase : (A.erase (A.max' hne)).Nonempty := by
      classical
      exact card_pos.mp (by rw [card_erase_of_mem (max'_mem A hne), hn]; omega)) :
    A.orderEmbOfFin hn ⟨n - 2, by omega⟩ = (A.erase (A.max' hne)).max' herase := by
  classical
  let e := A.orderEmbOfFin hn
  have hmax : e ⟨n - 1, by omega⟩ = A.max' hne := orderEmbOfFin_sub_one_eq_max' hn (by omega) hne
  have hmem_erase : e ⟨n - 2, by omega⟩ ∈ A.erase (A.max' hne) := by
    refine mem_erase.mpr ⟨?_, A.orderEmbOfFin_mem hn _⟩
    rw [← hmax]
    exact e.injective.ne (by simp only [ne_eq, Fin.ext_iff]; omega)
  refine le_antisymm (le_max' _ _ hmem_erase) (max'_le _ _ _ fun x hx ↦ ?_)
  rcases mem_erase.mp hx with ⟨hx_ne, hx_mem⟩
  rw [← A.image_orderEmbOfFin_univ hn] at hx_mem
  rcases mem_image.mp hx_mem with ⟨i, _, rfl⟩
  have hi_ne : i ≠ ⟨n - 1, by omega⟩ := fun hi ↦ hx_ne (hi ▸ hmax)
  have hi_le : i ≤ ⟨n - 2, by omega⟩ := by
    simp only [Fin.le_def]
    have hi_val_ne : i.1 ≠ n - 1 := fun hv ↦ hi_ne (Fin.ext hv)
    have hi_lt := i.2
    omega
  exact e.monotone hi_le

/-- Uniform $(\varepsilon, \eta)$ lower bound on the second-largest element of any finite set
`A : Finset ℕ` with distinct positive subset sums, `2 ≤ #A`, and `A.max' ≤ η * 2 ^ #A`. -/
theorem exists_pos_second_largest_ge_of_isPosSumDistinct (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ ⦃A : Finset ℕ⦄, IsPosSumDistinct A → ∀ (hcard : 2 ≤ #A),
      let hne : A.Nonempty := card_pos.mp (by omega)
      let herase : (A.erase (A.max' hne)).Nonempty :=
        card_pos.mp (by rw [card_erase_of_mem (max'_mem A hne)]; omega)
      (A.max' hne : ℝ) ≤ η * (2 : ℝ) ^ #A →
        (2 / Real.sqrt 3 - ε) * ((2 : ℝ) ^ (#A - 1) / Real.sqrt ((#A - 1 : ℕ) : ℝ)) ≤
          ((A.erase (A.max' hne)).max' herase : ℝ) := by
  obtain ⟨η, hη_pos, hbound⟩ := exists_pos_second_last_ge ε hε
  refine ⟨η, hη_pos, fun A hA hcard hmax_le ↦ ?_⟩
  let hne : A.Nonempty := card_pos.mp (by omega)
  let herase : (A.erase (A.max' hne)).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem (max'_mem A hne)]; omega)
  have hseq := hA.isPosSumDistinctSeq_orderEmbOfFin rfl
  have hlast_eq : A.orderEmbOfFin rfl ⟨#A - 1, by omega⟩ = A.max' hne :=
    orderEmbOfFin_sub_one_eq_max' rfl (by omega) hne
  have hsec_eq : A.orderEmbOfFin rfl ⟨#A - 2, by omega⟩ = (A.erase (A.max' hne)).max' herase :=
    orderEmbOfFin_sub_two_eq_max'_erase_max' rfl hcard hne herase
  change (2 / Real.sqrt 3 - ε) * ((2 : ℝ) ^ (#A - 1) / Real.sqrt ((#A - 1 : ℕ) : ℝ)) ≤
    ((A.erase (A.max' hne)).max' herase : ℝ)
  rw [← hsec_eq]
  refine hbound hcard hseq ?_
  rw [hlast_eq]
  exact hmax_le

end FinsetFormulation

/-- Comparison of asymptotic constants: $\sqrt{2 / \pi} < 2 / \sqrt{3}$. -/
theorem sqrt_two_div_pi_lt_two_div_sqrt_three :
    Real.sqrt (2 / Real.pi) < 2 / Real.sqrt 3 := by
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hdiv_lt : 2 / Real.pi < 4 / 3 := by
    rw [div_lt_div_iff₀ hpi_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hsq_lhs : Real.sqrt (2 / Real.pi) ^ 2 = 2 / Real.pi :=
    Real.sq_sqrt (by positivity)
  have hsq_rhs : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)

/-! ### 4. Statement Discrepancy Witnesses and Logical Equivalence -/

/-- On `shiftedTwoPowSeq n` (`1 ≤ n`), the largest entry is `2 ^ n > 2 ^ (n - 1)`, so
`pairFloorSqSum (2 ^ (n - 1)) (shiftedTwoPowSeq n ⟨n - 1, _⟩) = 0`. -/
theorem pairFloorSqSum_shiftedTwoPowSeq_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    pairFloorSqSum (2 ^ (n - 1)) (shiftedTwoPowSeq n ⟨n - 1, by omega⟩) = 0 := by
  have hlast : shiftedTwoPowSeq n ⟨n - 1, by omega⟩ = 2 ^ n := by
    rw [shiftedTwoPowSeq_apply]
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    simp [hnot]
  rw [hlast, pairFloorSqSum_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hpow : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt : p.1.1 - p.2.1 < 2 ^ n :=
    lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.2) hpow
  simp [Nat.div_eq_of_lt hlt]

private lemma three_mul_sum_four_pow_add_one (m : ℕ) :
    3 * (∑ j : Fin m, (2 ^ j.1) ^ 2) + 1 = 2 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : (∑ j : Fin m, (2 ^ (j.castSucc : ℕ)) ^ 2) = ∑ j : Fin m, (2 ^ j.1) ^ 2 := rfl
    have hlast : (2 ^ (Fin.last m : ℕ)) ^ 2 = 2 ^ (2 * m) := by
      simp only [Fin.val_last]
      rw [← Nat.pow_mul, Nat.mul_comm]
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      have hexp : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hexp, Nat.pow_add, Nat.mul_comm]
    rw [hcast, hlast, hpow]
    omega

/-- Exact closed form for the sum of squares of the first `n - 1` entries of `shiftedTwoPowSeq`:
`3 * (∑ j, a_j ^ 2) + 1 = 2 ^ (2 * n - 2)` for `2 ≤ n`. -/
theorem three_mul_sum_sq_init_shiftedTwoPowSeq_add_one {n : ℕ} (hn : 2 ≤ n) :
    3 * (∑ j : Fin (n - 1), (shiftedTwoPowSeq n ⟨j.1, by omega⟩) ^ 2) + 1 = 2 ^ (2 * n - 2) := by
  have hcongr :
      (∑ j : Fin (n - 1), (shiftedTwoPowSeq n ⟨j.1, by omega⟩) ^ 2) =
        ∑ j : Fin (n - 1), (2 ^ j.1) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt : j.1 + 1 < n := by have := j.2; omega
    simp [shiftedTwoPowSeq_apply, hj_lt]
  have hexp : 2 * (n - 1) = 2 * n - 2 := by omega
  rw [hcongr, ← hexp]
  exact three_mul_sum_four_pow_add_one (n - 1)

/-- For `2 ≤ n`, the sum of squares of the first `n - 1` entries of `shiftedTwoPowSeq n` is
strictly less than `2 ^ (2 * n) / 12` (four times smaller than `2 ^ (2 * n) / 3`). -/
theorem sum_sq_init_shiftedTwoPowSeq_lt_div_twelve {n : ℕ} (hn : 2 ≤ n) :
    ∑ j : Fin (n - 1), (shiftedTwoPowSeq n ⟨j.1, by omega⟩ : ℝ) ^ 2 <
      (2 : ℝ) ^ (2 * n) / 12 := by
  have hexact :
      3 * (∑ j : Fin (n - 1), (shiftedTwoPowSeq n ⟨j.1, by omega⟩ : ℝ) ^ 2) + 1 =
        (2 : ℝ) ^ (2 * n - 2) := by
    exact_mod_cast three_mul_sum_sq_init_shiftedTwoPowSeq_add_one hn
  have hpow : (2 : ℝ) ^ (2 * n) = 4 * (2 : ℝ) ^ (2 * n - 2) := by
    have hexp : 2 * n = (2 * n - 2) + 2 := by omega
    conv_lhs => rw [hexp, pow_add]
    ring
  linarith

/-- Refutation of the unconditional uniform bound
$\sum_{j=0}^{n-2} a_j^2 \ge (1 - o(1)) 2^{2n} / 3$ when the subexponential assumption
$a_n = o(2^n)$ is omitted. -/
theorem not_exists_tendsto_zero_forall_sum_sq_init_ge_div_three :
    ¬ ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, 2 ≤ n → ∀ a : Fin n → ℕ, IsPosSumDistinctSeq a →
        (1 - δ n) * ((2 : ℝ) ^ (2 * n) / 3) ≤
          ∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩ : ℝ) ^ 2 := by
  rintro ⟨δ, hδ_tendsto, hbound⟩
  have hev : ∀ᶠ n in Filter.atTop, δ n < 1 / 2 ∧ 2 ≤ n :=
    (hδ_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (Filter.eventually_ge_atTop 2)
  obtain ⟨n, hδ_lt, hn2⟩ := hev.exists
  have hlow :=
    hbound n hn2 (shiftedTwoPowSeq n) (isPosSumDistinctSeq_shiftedTwoPowSeq (by omega))
  have hhigh := sum_sq_init_shiftedTwoPowSeq_lt_div_twelve hn2
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  nlinarith

/-- Restricting an `IsPosSumDistinctSeq` tuple `a : Fin n → ℕ` to its first `n - 1` entries
yields an `IsPosSumDistinctSeq` tuple. -/
theorem IsPosSumDistinctSeq.init {n : ℕ} {a : Fin n → ℕ} (ha : IsPosSumDistinctSeq a) :
    IsPosSumDistinctSeq (fun j : Fin (n - 1) ↦ a ⟨j.1, by omega⟩) := by
  rw [isPosSumDistinctSeq_iff]
  refine ⟨fun j₁ j₂ hj ↦ ha.strictMono (Fin.mk_lt_mk.mpr hj), fun j ↦ ha.pos ⟨j.1, by omega⟩, ?_⟩
  simpa only [← initSubsetSum_def] using ha.injective_initSubsetSum

/-- Logical equivalence between an unconditional asymptotic lower bound on the second-largest entry
`a ⟨n - 2, _⟩` across all sum-distinct tuples and the universal asymptotic lower bound with the
same constant `c` on the largest entry `b ⟨m - 1, _⟩`. -/
theorem eventually_second_last_ge_iff_eventually_last_ge (c : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ (hn : 2 ≤ n) (a : Fin n → ℕ),
      IsPosSumDistinctSeq a →
        (c - ε) * ((2 : ℝ) ^ (n - 1) / Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤
          (a ⟨n - 2, by omega⟩ : ℝ)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m in Filter.atTop, ∀ (hm : 1 ≤ m) (b : Fin m → ℕ),
      IsPosSumDistinctSeq b →
        (c - ε) * ((2 : ℝ) ^ m / Real.sqrt (m : ℝ)) ≤
          (b ⟨m - 1, by omega⟩ : ℝ)) := by
  refine ⟨fun hsec ε hε ↦ ?_, fun hlast ε hε ↦ ?_⟩
  · obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hsec ε hε)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun m hm_ge hm1 b hb ↦ ?_⟩
    let a : Fin (m + 1) → ℕ := Fin.snoc b ((∑ i : Fin m, b i) + 1)
    have ha : IsPosSumDistinctSeq a := hb.snoc_of_gt_sum (Nat.lt_succ_self _)
    have hstep := hN₀ (m + 1) (by omega) (by omega) a ha
    have hcast_eq :
        (⟨(m + 1) - 2, by omega⟩ : Fin (m + 1)) = (⟨m - 1, by omega⟩ : Fin m).castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    have hidx : a ⟨(m + 1) - 2, by omega⟩ = b ⟨m - 1, by omega⟩ := by
      rw [hcast_eq]
      exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) _ _ _
    simpa only [Nat.add_sub_cancel, hidx] using hstep
  · obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hlast ε hε)
    refine Filter.eventually_atTop.mpr ⟨M₀ + 1, fun n hn_ge hn2 a ha ↦ ?_⟩
    let b : Fin (n - 1) → ℕ := fun j ↦ a ⟨j.1, by omega⟩
    have hstep := hM₀ (n - 1) (by omega) (by omega) b ha.init
    have hidx : b ⟨(n - 1) - 1, by omega⟩ = a ⟨n - 2, by omega⟩ := by
      dsimp only [b]
      exact congr_arg a (Fin.ext (by simp only; omega))
    rwa [hidx] at hstep

end Papers.arxiv_2610_32580
