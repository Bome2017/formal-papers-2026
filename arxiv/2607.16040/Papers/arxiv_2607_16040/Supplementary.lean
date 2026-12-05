module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El'mira Yu. Kalimulina, "A gap theorem for
   non-trivial maximal intersecting families and an exact weighted asymptotic",
   arXiv:2607.16040, https://arxiv.org/abs/2607.16040v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16040.PartitionFunction
public import PaperLib.Combinatorics.SetFamily.Shifting
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import PaperLib.Combinatorics.SetFamily.HiltonMilner
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parity Obstruction and Cross-Layer Constraint

This module formalizes Appendix D (`sec:supplementary`) of El'mira Yu. Kalimulina, *A gap theorem
for non-trivial maximal intersecting families and an exact weighted asymptotic*
(`arXiv:2607.16040`):

1. **Appendix D.1 (`sec:supplementary`, `rem:parity`)**: the layer-by-layer Hilton--Milner
   bound `E_HM`, small-$n$ parity thresholds at $n = 29$ (odd) and $n = 46$ (even), the exact
   Pascal decomposition of `(E_HM n : ℤ) - (3 ^ (n - 1) : ℤ)`, and the asymptotic failure
   `∀ᶠ n in Filter.atTop, 3 ^ (n - 1) < E_HM n`.
2. **Appendix D.2 (`prop:cross-layer`)**: the cross-layer size forcing `n - 2 ≤ #T` and strict
   exponent upper bound `Lambda n ℱ < 3 ^ (n - 1)` when layer `3` is a maximum star.

## Main declarations

- **Appendix D.1**: `hiltonMilnerNum`, `hiltonMilnerNum_def`, `E_HM`, `E_HM_def`,
  `Lambda_le_E_HM`, `three_pow_lt_E_HM_29`, `E_HM_29_sub`, `three_pow_lt_E_HM_46`,
  `E_HM_46_sub`, `E_HM_lt_three_pow_of_odd_lt_29`, `E_HM_lt_three_pow_of_even_lt_46`,
  `E_HM_sub_three_pow_eq`, `eventually_three_pow_lt_E_HM`.
- **Appendix D.2**: `mem_card_ge_sub_two_of_star_three`, `Lambda_le_of_star_three`,
  `Lambda_lt_three_pow_of_star_three`.

## Source correspondence

- Appendix D.1: `hiltonMilnerNum`, `E_HM`,
  `Lambda_le_E_HM`, `three_pow_lt_E_HM_29`, `three_pow_lt_E_HM_46`,
  `E_HM_lt_three_pow_of_odd_lt_29`, `E_HM_lt_three_pow_of_even_lt_46`, `E_HM_sub_three_pow_eq`,
  `eventually_three_pow_lt_E_HM`.
- Appendix D.2: `mem_card_ge_sub_two_of_star_three`,
  `Lambda_le_of_star_three`, `Lambda_lt_three_pow_of_star_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16040

open scoped Finset

section HiltonMilnerBoundParity

/-! ### Appendix D.1: Layer-by-layer Hilton--Milner bound and parity obstruction -/

/-- The extremal layer-$k$ bound $\binom{n - 1}{k - 1} - \binom{n - k - 1}{k - 1} + 1$. -/
def hiltonMilnerNum (n k : ℕ) : ℕ :=
  (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1

/-- Definitional unfolding of `hiltonMilnerNum`. -/
lemma hiltonMilnerNum_def (n k : ℕ) :
    hiltonMilnerNum n k = (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := rfl

/-- The layer-by-layer bound $E_{\mathrm{HM}}(n)$ for kernel-free intersecting families
supported on layers $|S| \ge 3$ whose lower layers $3 \le k \le \lfloor n / 2 \rfloor$ are
non-star. -/
def E_HM (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 3 (n / 2), hiltonMilnerNum n k * 2 ^ (n - k)) +
    ∑ k ∈ Finset.Ioc (n / 2) n, n.choose k * 2 ^ (n - k)

/-- Definitional unfolding of `E_HM`. -/
lemma E_HM_def (n : ℕ) :
    E_HM n =
      (∑ k ∈ Finset.Icc 3 (n / 2), hiltonMilnerNum n k * 2 ^ (n - k)) +
        ∑ k ∈ Finset.Ioc (n / 2) n, n.choose k * 2 ^ (n - k) := rfl

/-- If $\mathcal{F} \in \mathrm{Int}_n$ is supported on $|S| \ge 3$ and none of its lower layers
$3 \le k \le \lfloor n / 2 \rfloor$ is a star, then $\Lambda(\mathcal{F}) \le E_{\mathrm{HM}}(n)$.
-/
theorem Lambda_le_E_HM {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ ∈ intFam n) (hmin : ∀ S ∈ ℱ, 3 ≤ #S)
    (hnonstar : ∀ k ∈ Finset.Icc 3 (n / 2),
      ¬ Set.IsStarFamily ((ℱ.filter fun S ↦ #S = k) : Set (Finset (Fin n)))) :
    Lambda n ℱ ≤ E_HM n := by
  have hmaps : ∀ S ∈ ℱ, #S ∈ Finset.Icc 3 n := fun S hS ↦
    Finset.mem_Icc.mpr ⟨hmin S hS, by simpa using S.card_le_univ⟩
  have hL : Lambda n ℱ = ∑ k ∈ Finset.Icc 3 n, #(ℱ.filter fun S ↦ #S = k) * 2 ^ (n - k) := by
    rw [Lambda_eq_sum, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
      Finset.sum_const, smul_eq_mul]
  rw [hL, E_HM_def]
  by_cases hn : n < 3
  · simp [Finset.Icc_eq_empty_of_lt hn]
  · have hsub : Finset.Icc 3 n ⊆ Finset.Icc 3 (n / 2) ∪ Finset.Ioc (n / 2) n := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 3 (n / 2)) (Finset.Ioc (n / 2) n) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1; rw [Finset.mem_Ioc] at hk2; omega
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_union hdisj]
    refine add_le_add (Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_right _ ?_)
      (Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ ?_)
    · have hk_b := Finset.mem_Icc.mp hk
      rcases lt_or_eq_of_le (by omega : 2 * k ≤ n) with h2k | h2k
      · have hsz : ((ℱ.filter fun S ↦ #S = k : Finset (Finset (Fin n))) :
            Set (Finset (Fin n))).Sized k := fun _ hS ↦
          (Finset.mem_filter.mp (Finset.mem_coe.mp hS)).2
        have hint : ((ℱ.filter fun S ↦ #S = k : Finset (Finset (Fin n))) :
            Set (Finset (Fin n))).Intersecting :=
          (mem_intFam_iff.mp hℱ).2.mono (Finset.filter_subset _ _)
        simpa [hiltonMilnerNum] using
          Finset.card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily_fin
            (by omega) h2k hsz hint (hnonstar k hk)
      · have h1 : (n - k - 1).choose (k - 1) = 1 := by
          rw [show n - k - 1 = k - 1 by omega, Nat.choose_self]
        rw [hiltonMilnerNum, h1, Nat.sub_add_cancel (Nat.choose_pos (by omega))]
        simpa [layerCount_def] using
          layerCount_le_choose_pred_of_intersecting (by omega : 1 ≤ k) (by omega : 2 * k ≤ n) hℱ
    · have hsub_k : ℱ.filter (fun S ↦ #S = k) ⊆ Finset.univ.powersetCard k := fun S hS ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩
      simpa using Finset.card_le_card hsub_k

private def fastChoose (n k : ℕ) : ℕ := n.descFactorial k / Nat.factorial k

private lemma fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  rw [fastChoose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

private def fastSumRange (lo len : ℕ) (f : ℕ → ℕ) (acc : ℕ) : ℕ :=
  match len with | 0 => acc | m + 1 => fastSumRange (lo + 1) m f (acc + f lo)

private lemma fastSumRange_eq (lo len : ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    fastSumRange lo len f acc = acc + ∑ i ∈ Finset.range len, f (lo + i) := by
  induction len generalizing lo acc with
  | zero => simp [fastSumRange]
  | succ m ih =>
    rw [fastSumRange, ih (lo + 1) (acc + f lo), Finset.sum_range_succ',
      Finset.sum_congr rfl fun i _ ↦ show f (lo + (i + 1)) = f (lo + 1 + i) by ring_nf,
      add_zero]
    omega

private def fastEHM (n : ℕ) : ℕ :=
  fastSumRange 3 (n / 2 + 1 - 3)
    (fun k ↦ (fastChoose (n - 1) (k - 1) - fastChoose (n - k - 1) (k - 1) + 1) * 2 ^ (n - k)) 0 +
  fastSumRange (n / 2 + 1) (n - n / 2)
    (fun k ↦ fastChoose n k * 2 ^ (n - k)) 0

private lemma fastEHM_eq (n : ℕ) : fastEHM n = E_HM n := by
  rw [fastEHM, fastSumRange_eq, fastSumRange_eq, zero_add, zero_add, E_HM_def]
  have hIcc : Finset.Icc 3 (n / 2) = Finset.Ico 3 (3 + (n / 2 + 1 - 3)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hIoc : Finset.Ioc (n / 2) n = Finset.Ico (n / 2 + 1) (n / 2 + 1 + (n - n / 2)) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  rw [hIcc, hIoc, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · simp only [fastChoose_eq, hiltonMilnerNum]
  · simp only [fastChoose_eq]

/-- $3^{28} < E_{\mathrm{HM}}(29)$. -/
theorem three_pow_lt_E_HM_29 : 3 ^ 28 < E_HM 29 := by rw [← fastEHM_eq]; decide

/-- $E_{\mathrm{HM}}(29) - 3^{28} = 24500797026$. -/
theorem E_HM_29_sub : E_HM 29 - 3 ^ 28 = 24500797026 := by rw [← fastEHM_eq]; decide

/-- $3^{45} < E_{\mathrm{HM}}(46)$. -/
theorem three_pow_lt_E_HM_46 : 3 ^ 45 < E_HM 46 := by rw [← fastEHM_eq]; decide

/-- $E_{\mathrm{HM}}(46) - 3^{45} = 1017162116090736294$. -/
theorem E_HM_46_sub : E_HM 46 - 3 ^ 45 = 1017162116090736294 := by rw [← fastEHM_eq]; decide

/-- For every odd $n$ with $3 \le n < 29$, $E_{\mathrm{HM}}(n) < 3^{n - 1}$. -/
theorem E_HM_lt_three_pow_of_odd_lt_29 {n : ℕ} (hn : 3 ≤ n) (hlt : n < 29) (hodd : Odd n) :
    E_HM n < 3 ^ (n - 1) := by
  have hcheck : ∀ m ∈ Finset.range 13, fastEHM (2 * m + 3) < 3 ^ (2 * m + 2) := by decide
  obtain ⟨k, rfl⟩ := hodd; have hk1 : 1 ≤ k := by linarith [hn]
  rw [← fastEHM_eq, show 2 * k + 1 - 1 = 2 * (k - 1) + 2 by omega,
    show 2 * k + 1 = 2 * (k - 1) + 3 by omega]
  exact hcheck (k - 1) (Finset.mem_range.mpr (by omega))

/-- For every even $n$ with $2 \le n < 46$, $E_{\mathrm{HM}}(n) < 3^{n - 1}$. -/
theorem E_HM_lt_three_pow_of_even_lt_46 {n : ℕ} (hn : 2 ≤ n) (hlt : n < 46) (heven : Even n) :
    E_HM n < 3 ^ (n - 1) := by
  have hcheck : ∀ m ∈ Finset.range 22, fastEHM (2 * m + 2) < 3 ^ (2 * m + 1) := by decide
  obtain ⟨k, rfl⟩ := heven; have hk1 : 1 ≤ k := by linarith [hn]
  rw [← fastEHM_eq, show k + k - 1 = 2 * (k - 1) + 1 by omega,
    show k + k = 2 * (k - 1) + 2 by omega]
  exact hcheck (k - 1) (Finset.mem_range.mpr (by omega))

/-- Exact Pascal decomposition of $E_{\mathrm{HM}}(n) - 3^{n - 1}$ in $\mathbb{Z}$ for $n \ge 4$. -/
theorem E_HM_sub_three_pow_eq {n : ℕ} (hn : 4 ≤ n) :
    (E_HM n : ℤ) - (3 ^ (n - 1) : ℤ) =
      (∑ k ∈ Finset.Ioc (n / 2) n, ((n - 1).choose k : ℤ) * 2 ^ (n - k)) -
        (∑ k ∈ Finset.Icc 3 (n / 2), (((n - k - 1).choose (k - 1) : ℤ) - 1) * 2 ^ (n - k)) -
        (2 ^ (n - 1) + ((n - 1 : ℕ) : ℤ) * 2 ^ (n - 2)) := by
  have h3_sum : (3 ^ (n - 1) : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, ((n - 1).choose (k - 1) : ℤ) * 2 ^ (n - k) := by
    have h3_add := add_pow (1 : ℤ) 2 (n - 1)
    rw [show (1 : ℤ) + 2 = 3 by norm_num] at h3_add
    rw [h3_add]; symm
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun _ hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun _ ha _ hb h ↦ by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega,
        by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
      (fun k hk ↦ by
        have := Finset.mem_Icc.mp hk
        rw [one_pow, one_mul, show n - 1 - (k - 1) = n - k by omega, mul_comm])
  have hsplit : Finset.Icc 1 n =
      insert 1 (insert 2 (Finset.Icc 3 (n / 2))) ∪ Finset.Ioc (n / 2) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union, Finset.mem_insert]; omega
  have hdisj : Disjoint (insert 1 (insert 2 (Finset.Icc 3 (n / 2)))) (Finset.Ioc (n / 2) n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_Icc] at hk1; rw [Finset.mem_Ioc] at hk2; omega
  have h3_split : (3 ^ (n - 1) : ℤ) =
      (2 ^ (n - 1) + ((n - 1 : ℕ) : ℤ) * 2 ^ (n - 2)) +
        (∑ k ∈ Finset.Icc 3 (n / 2), ((n - 1).choose (k - 1) : ℤ) * 2 ^ (n - k)) +
        (∑ k ∈ Finset.Ioc (n / 2) n, ((n - 1).choose (k - 1) : ℤ) * 2 ^ (n - k)) := by
    rw [h3_sum, hsplit, Finset.sum_union hdisj,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp), Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
      show 2 - 1 = 1 by decide, Nat.choose_one_right]; ring
  have hHM_cast : (E_HM n : ℤ) =
      (∑ k ∈ Finset.Icc 3 (n / 2),
        (((n - 1).choose (k - 1) : ℤ) - ((n - k - 1).choose (k - 1) : ℤ) + 1) * 2 ^ (n - k)) +
      (∑ k ∈ Finset.Ioc (n / 2) n,
        (((n - 1).choose (k - 1) : ℤ) + ((n - 1).choose k : ℤ)) * 2 ^ (n - k)) := by
    rw [E_HM_def]; push_cast; congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_Icc.mp hk
      have hle : (n - k - 1).choose (k - 1) ≤ (n - 1).choose (k - 1) :=
        Nat.choose_le_choose _ (by omega)
      rw [hiltonMilnerNum, Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := Finset.mem_Ioc.mp hk
      have hch := Nat.choose_succ_succ (n - 1) (k - 1)
      simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n),
        Nat.sub_add_cancel (by omega : 1 ≤ k)] at hch
      rw [hch]; push_cast; ring
  rw [hHM_cast, h3_split]
  have hS1 : (∑ k ∈ Finset.Icc 3 (n / 2),
        (((n - 1).choose (k - 1) : ℤ) - ((n - k - 1).choose (k - 1) : ℤ) + 1) * 2 ^ (n - k)) -
      (∑ k ∈ Finset.Icc 3 (n / 2), ((n - 1).choose (k - 1) : ℤ) * 2 ^ (n - k)) =
      - ∑ k ∈ Finset.Icc 3 (n / 2), (((n - k - 1).choose (k - 1) : ℤ) - 1) * 2 ^ (n - k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hS2 : (∑ k ∈ Finset.Ioc (n / 2) n,
        (((n - 1).choose (k - 1) : ℤ) + ((n - 1).choose k : ℤ)) * 2 ^ (n - k)) -
      (∑ k ∈ Finset.Ioc (n / 2) n, ((n - 1).choose (k - 1) : ℤ) * 2 ^ (n - k)) =
      ∑ k ∈ Finset.Ioc (n / 2) n, ((n - 1).choose k : ℤ) * 2 ^ (n - k) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

private def hmSeq (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (n - k - 1).choose (k - 1) * 2 ^ (n - k)

private lemma hmSeq_rec {n : ℕ} (hn : 4 ≤ n) :
    hmSeq n = 2 * hmSeq (n - 1) + 2 * hmSeq (n - 2) := by
  have hn1 : 1 ≤ n := by linarith [hn]
  have hn_split : Finset.Icc 1 n = insert 1 (insert n (Finset.Icc 2 (n - 1))) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_split : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp only [hmSeq]
  rw [hn_split, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    h1_split, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hsum2 : ∑ k ∈ Finset.Icc 1 (n - 2),
        ((n - 2) - k - 1).choose (k - 1) * 2 ^ ((n - 2) - k) =
      ∑ k ∈ Finset.Icc 2 (n - 1), (n - k - 2).choose (k - 2) * 2 ^ (n - 1 - k) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun _ hk ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
        by have := (Finset.mem_Icc.mp hk).2; omega⟩, by have := (Finset.mem_Icc.mp hk).1; omega⟩)
      (fun k hk ↦ by have := Finset.mem_Icc.mp hk; rw [show n - 2 - k - 1 = n - (k + 1) - 2 by
        omega, show k + 1 - 2 = k - 1 by omega, show n - 1 - (k + 1) = n - 2 - k by omega])
  rw [hsum2, Finset.mul_sum]
  have htop : (n - n - 1).choose (n - 1) * 2 ^ (n - n) = 0 := by
    rw [Nat.sub_self, Nat.zero_sub, Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have hbot : (n - 1 - 1).choose (1 - 1) * 2 ^ (n - 1) =
      2 * ((n - 1 - 1 - 1).choose (1 - 1) * 2 ^ (n - 1 - 1)) := by
    simp [Nat.choose_zero_right, show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm]
  have hmid : ∑ k ∈ Finset.Icc 2 (n - 1), (n - k - 1).choose (k - 1) * 2 ^ (n - k) =
      (∑ k ∈ Finset.Icc 2 (n - 1), 2 * ((n - 1 - k - 1).choose (k - 1) * 2 ^ (n - 1 - k))) +
        ∑ k ∈ Finset.Icc 2 (n - 1), 2 * ((n - k - 2).choose (k - 2) * 2 ^ (n - 1 - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkb := Finset.mem_Icc.mp hk
    rw [show (2 : ℕ) ^ (n - k) = 2 * 2 ^ (n - 1 - k) by
      rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ, mul_comm]]
    rcases lt_or_eq_of_le hkb.2 with hklt | rfl
    · have hpas := Nat.choose_succ_succ (n - k - 2) (k - 2)
      simp only [Nat.succ_eq_add_one, show n - k - 2 + 1 = n - k - 1 by omega,
        show k - 2 + 1 = k - 1 by omega, show n - 1 - k - 1 = n - k - 2 by omega] at hpas ⊢
      rw [hpas]; ring
    · have h1 : n - (n - 1) - 1 = 0 := by omega
      have h2 : n - 1 - (n - 1) - 1 = 0 := by omega
      have h3 : n - (n - 1) - 2 = 0 := by omega
      rw [h1, h2, h3, Nat.choose_eq_zero_of_lt (by omega : 0 < n - 1 - 1),
        Nat.choose_eq_zero_of_lt (by omega : 0 < n - 1 - 2)]
      ring
  rw [htop, zero_add, hbot, hmid, mul_add, Finset.mul_sum]; ring

private lemma hmSeq_le_phi_pow (n : ℕ) : (hmSeq n : ℝ) ≤ (1 + Real.sqrt 3) ^ n := by
  set φ : ℝ := 1 + Real.sqrt 3
  have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi_pos : 0 < φ := by linarith
  have hphi_sq : φ ^ 2 = 2 * φ + 2 := by
    dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with
      rfl | rfl | rfl | rfl | hn4
    · simp [hmSeq]
    · have h1 : hmSeq 1 = 1 := by simp [hmSeq]
      rw [h1, Nat.cast_one, pow_one]; linarith
    · have h2 : hmSeq 2 = 2 := by
        rw [hmSeq, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]; decide
      rw [h2]; norm_num; nlinarith
    · have h3 : hmSeq 3 = 4 := by
        rw [hmSeq, show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
          Finset.sum_pair (by decide)]; decide
      rw [h3]; norm_num; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · rw [hmSeq_rec hn4]; push_cast
      have h1 := ih (n - 1) (by omega); have h2 := ih (n - 2) (by omega)
      have hpow : φ ^ n = φ ^ 2 * φ ^ (n - 2) := by
        rw [← pow_add, show 2 + (n - 2) = n by omega]
      have hpow1 : φ ^ (n - 1) = φ * φ ^ (n - 2) := by
        rw [show n - 1 = 1 + (n - 2) by omega, pow_add, pow_one]
      nlinarith

private lemma tail_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    (2 * Real.sqrt 2) ^ n / (12 * Real.sqrt (Real.pi * ((n : ℝ) + 1))) <
      ∑ k ∈ Finset.Ioc (n / 2) n, ((n - 1).choose k : ℝ) * 2 ^ (n - k) := by
  have hm2 : 2 ≤ n / 2 := by omega
  set m := n / 2
  refine lt_of_lt_of_le ?_
    (Finset.single_le_sum (f := fun k ↦ ((n - 1).choose k : ℝ) * 2 ^ (n - k))
      (fun _ _ ↦ by positivity)
      (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩ : m + 1 ∈ Finset.Ioc (n / 2) n))
  have hcb := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose m
  have hden_le : Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) ≤ Real.sqrt (Real.pi * ((n : ℝ) + 1)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega); linarith) Real.pi_pos.le)
  have hden_pos1 : 0 < Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity))
  have h2s2_sq : (2 * Real.sqrt 2) ^ 2 = (8 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h8m : (8 : ℝ) ^ m = 4 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hrm : m = r := by omega
    subst hrm; have hn_eq : n = 2 * m := by omega
    have h1 := Nat.choose_succ_right_eq (2 * m - 1) m
    have h2 := Nat.add_one_mul_choose_eq (2 * m - 1) (m - 1)
    rw [show 2 * m - 1 - m = m - 1 by omega] at h1
    rw [show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega] at h2
    rw [show (2 * m - 1).choose (m - 1) = (2 * m - 1).choose m by
      simpa [show 2 * m - 1 - m = m - 1 by omega] using
        Nat.choose_symm (by omega : m ≤ 2 * m - 1)] at h2
    have hnat : 2 * (m + 1) * (2 * m - 1).choose (m + 1) = (m - 1) * (2 * m).choose m :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (calc
        m * (2 * (m + 1) * (2 * m - 1).choose (m + 1))
            = 2 * m * ((2 * m - 1).choose (m + 1) * (m + 1)) := by ring
          _ = (2 * m * (2 * m - 1).choose m) * (m - 1) := by rw [h1]; ring
          _ = m * ((m - 1) * (2 * m).choose m) := by rw [h2]; ring)
    have hreal : (2 : ℝ) * ((m : ℝ) + 1) * ((n - 1).choose (m + 1) : ℝ) =
        ((m : ℝ) - 1) * ((2 * m).choose m : ℝ) := by
      have hc := congrArg (Nat.cast : ℕ → ℝ) hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at hc
      rw [hn_eq]; exact hc
    have hpow_eq : (2 * Real.sqrt 2) ^ n = 4 ^ m * 2 ^ m := by rw [hn_eq, pow_mul, h2s2_sq, h8m]
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hge16 : (1 : ℝ) / 6 ≤ ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hdiv_le : (2 * Real.sqrt 2) ^ n / (12 * Real.sqrt (Real.pi * ((n : ℝ) + 1))) ≤
        (4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) * (2 ^ m / 12) := by
      rw [hpow_eq, show 4 ^ m * 2 ^ m / (12 * Real.sqrt (Real.pi * ((n : ℝ) + 1))) =
        (4 ^ m * (2 ^ m / 12)) / Real.sqrt (Real.pi * ((n : ℝ) + 1)) by ring,
        show (4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) * (2 ^ m / 12) =
          (4 ^ m * (2 ^ m / 12)) / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2)) by ring]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos1 hden_le
    refine lt_of_le_of_lt hdiv_le
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right hcb (by positivity : (0 : ℝ) < 2 ^ m / 12)) ?_)
    rw [show n - (m + 1) = m - 1 by rw [hn_eq]; omega,
      show ((n - 1).choose (m + 1) : ℝ) * 2 ^ (m - 1) =
        (((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) * ((2 * m).choose m : ℝ) * 2 ^ (m - 1) by
        have hne : (2 : ℝ) * ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]; linarith [hreal]]
    calc ((2 * m).choose m : ℝ) * (2 ^ m / 12)
        = (1 : ℝ) / 6 * ((2 * m).choose m : ℝ) * 2 ^ (m - 1) := by rw [h2m]; ring
      _ ≤ (((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) * ((2 * m).choose m : ℝ) * 2 ^ (m - 1) := by
        gcongr
  · have hrm : m = r := by omega
    subst hrm; have hn_eq : n = 2 * m + 1 := by omega
    have h1 := Nat.choose_succ_right_eq (2 * m) m
    rw [show 2 * m - m = m by omega] at h1
    have hreal : ((m : ℝ) + 1) * ((n - 1).choose (m + 1) : ℝ) =
        (m : ℝ) * ((2 * m).choose m : ℝ) := by
      have h1R : ((2 * m).choose (m + 1) : ℝ) * ((m : ℝ) + 1) =
          ((2 * m).choose m : ℝ) * (m : ℝ) := by exact_mod_cast h1
      rw [show n - 1 = 2 * m by omega]; linarith
    have hpow_eq : (2 * Real.sqrt 2) ^ n = (2 * Real.sqrt 2) * (4 ^ m * 2 ^ m) := by
      rw [hn_eq, pow_succ, mul_comm _ (2 * Real.sqrt 2), pow_mul, h2s2_sq, h8m]
    have h2s2_lt3 : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2s2_le8 : (2 * Real.sqrt 2) / 12 ≤ 2 / 3 := by linarith
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hge23 : (2 : ℝ) / 3 ≤ (m : ℝ) / ((m : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hdiv_le : (2 * Real.sqrt 2) ^ n / (12 * Real.sqrt (Real.pi * ((n : ℝ) + 1))) ≤
        (4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) * ((2 : ℝ) / 3 * 2 ^ m) := by
      rw [hpow_eq]
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hden_le (by norm_num))).trans ?_
      have hsplit : (2 * Real.sqrt 2) * (4 ^ m * 2 ^ m) /
            (12 * Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) =
          (4 ^ m / Real.sqrt (Real.pi * ((m : ℝ) + 1 / 2))) *
            (((2 * Real.sqrt 2) / 12) * 2 ^ m) := by ring
      rw [hsplit]; gcongr
    refine lt_of_le_of_lt hdiv_le (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hcb (by positivity : (0 : ℝ) < (2 : ℝ) / 3 * 2 ^ m)) ?_)
    rw [show n - (m + 1) = m by rw [hn_eq]; omega,
      show ((n - 1).choose (m + 1) : ℝ) * 2 ^ m =
        ((m : ℝ) / ((m : ℝ) + 1)) * ((2 * m).choose m : ℝ) * 2 ^ m by
        have hne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; linarith [hreal]]
    calc ((2 * m).choose m : ℝ) * ((2 : ℝ) / 3 * 2 ^ m)
        = (2 : ℝ) / 3 * ((2 * m).choose m : ℝ) * 2 ^ m := by ring
      _ ≤ ((m : ℝ) / ((m : ℝ) + 1)) * ((2 * m).choose m : ℝ) * 2 ^ m := by gcongr

/-- Asymptotically, $3^{n - 1} < E_{\mathrm{HM}}(n)$ (`∀ᶠ n in Filter.atTop, 3 ^ (n - 1) < E_HM n`).
-/
theorem eventually_three_pow_lt_E_HM : ∀ᶠ n in Filter.atTop, 3 ^ (n - 1) < E_HM n := by
  set φ : ℝ := 1 + Real.sqrt 3
  set q : ℝ := (2 * Real.sqrt 2) / φ
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi_gt2 : 2 < φ := by
    have : (1 : ℝ) < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hphi_pos : 0 < φ := by linarith
  have hq_gt1 : 1 < q := by
    rw [one_lt_div hphi_pos]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by
      dsimp [φ]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  set δ : ℝ := q - 1; have hδ_pos : 0 < δ := by linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((2304 : ℝ) / δ ^ 3)
  rw [Filter.eventually_atTop]
  refine ⟨max N0 10, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := by omega
  have hn10 : 10 ≤ n := by omega
  have hN0_le : N0 ≤ n := by omega
  have hcast_diff : (0 : ℝ) < (E_HM n : ℝ) - (3 ^ (n - 1) : ℝ) := by
    have hsubR : (E_HM n : ℝ) - (3 ^ (n - 1) : ℝ) =
        (∑ k ∈ Finset.Ioc (n / 2) n, ((n - 1).choose k : ℝ) * 2 ^ (n - k)) -
          (∑ k ∈ Finset.Icc 3 (n / 2), (((n - k - 1).choose (k - 1) : ℝ) - 1) * 2 ^ (n - k)) -
          (2 ^ (n - 1) + ((n - 1 : ℕ) : ℝ) * 2 ^ (n - 2)) := by
      exact_mod_cast E_HM_sub_three_pow_eq hn4
    rw [hsubR]
    have hsav : ∑ k ∈ Finset.Icc 3 (n / 2), (((n - k - 1).choose (k - 1) : ℝ) - 1) * 2 ^ (n - k) ≤
        (hmSeq n : ℝ) := by
      refine (Finset.sum_le_sum fun k _ ↦
        show (((n - k - 1).choose (k - 1) : ℝ) - 1) * 2 ^ (n - k) ≤
          ((n - k - 1).choose (k - 1) : ℝ) * 2 ^ (n - k) by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n - k)]).trans ?_
      simpa [hmSeq] using Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega : Finset.Icc 3 (n / 2) ⊆ Finset.Icc 1 n)
        (fun _ _ _ ↦ by positivity : ∀ k ∈ Finset.Icc 1 n, k ∉ Finset.Icc 3 (n / 2) →
          (0 : ℝ) ≤ ((n - k - 1).choose (k - 1) : ℝ) * 2 ^ (n - k))
    have hpow_lin : (2 : ℝ) ^ (n - 1) + ((n - 1 : ℕ) : ℝ) * 2 ^ (n - 2) ≤
        ((n : ℝ) + 1) * φ ^ n := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        show n - 1 = (n - 2) + 1 by omega, pow_succ, mul_comm _ 2]
      have h2n : (2 : ℝ) ^ (n - 2) ≤ φ ^ n :=
        (pow_le_pow_left₀ (by norm_num) hphi_gt2.le (n - 2)).trans
          (pow_le_pow_right₀ (by linarith : 1 ≤ φ) (by omega : n - 2 ≤ n))
      nlinarith
    have hupper : (∑ k ∈ Finset.Icc 3 (n / 2),
          (((n - k - 1).choose (k - 1) : ℝ) - 1) * 2 ^ (n - k)) +
        (2 ^ (n - 1) + ((n - 1 : ℕ) : ℝ) * 2 ^ (n - 2)) ≤ ((n : ℝ) + 2) * φ ^ n := by
      linarith [hmSeq_le_phi_pow n]
    have htail := tail_lower_bound hn4
    have hpi_lt : Real.sqrt (Real.pi * ((n : ℝ) + 1)) ≤ 2 * ((n : ℝ) + 2) :=
      (Real.sqrt_le_sqrt (by
        nlinarith [Real.pi_lt_four, (by positivity : (0 : ℝ) ≤ n)])).trans_eq
        (Real.sqrt_sq (by positivity))
    have hlower_alg : ((n : ℝ) + 2) * φ ^ n ≤
        (2 * Real.sqrt 2) ^ n / (12 * Real.sqrt (Real.pi * ((n : ℝ) + 1))) := by
      have h24 : ((n : ℝ) + 2) * (12 * Real.sqrt (Real.pi * ((n : ℝ) + 1))) ≤
          24 * ((n : ℝ) + 2) ^ 2 := by nlinarith [(by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)]
      have hq_pow : 24 * ((n : ℝ) + 2) ^ 2 ≤ q ^ n := by
        have hadd := add_pow δ (1 : ℝ) n; rw [show δ + (1 : ℝ) = q by ring] at hadd
        have hsingle : δ ^ 3 * (n.choose 3 : ℝ) ≤ q ^ n := by
          rw [hadd]; simpa using
            Finset.single_le_sum (f := fun m ↦ δ ^ m * (1 : ℝ) ^ (n - m) * (n.choose m : ℝ))
              (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 3 < n + 1))
        have hch3 : ((n : ℝ) ^ 3 / 24) ≤ (n.choose 3 : ℝ) := by
          have hnat : n * (n - 1) * (n - 2) = 6 * n.choose 3 := by
            have hdf := Nat.descFactorial_eq_factorial_mul_choose n 3
            simp [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at hdf
            linarith
          have hreal : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) = 6 * (n.choose 3 : ℝ) := by
            have hcast : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) = ((6 * n.choose 3 : ℕ) : ℝ) :=
              congrArg Nat.cast hnat
            push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hcast
            exact hcast
          have hnR : (10 : ℝ) ≤ n := by exact_mod_cast hn10
          have h4n : (n : ℝ) ^ 3 / 4 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
            have : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
            have : (n : ℝ) / 2 ≤ (n : ℝ) - 2 := by linarith
            nlinarith
          linarith
        have hnR : (10 : ℝ) ≤ n := by exact_mod_cast hn10
        have h24_ub : 24 * ((n : ℝ) + 2) ^ 2 ≤ 96 * (n : ℝ) ^ 2 := by nlinarith
        have h96 : 96 * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 3 / 24) * δ ^ 3 := by
          have hmul := (div_lt_iff₀ (pow_pos hδ_pos 3)).mp
            (lt_of_lt_of_le hN0 (Nat.cast_le.mpr hN0_le))
          nlinarith [(by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)]
        have hprod := mul_le_mul_of_nonneg_left hch3 (by positivity : 0 ≤ δ ^ 3)
        exact h24_ub.trans (h96.trans (by linarith [hprod, hsingle]))
      have hdiv_pow : q ^ n = (2 * Real.sqrt 2) ^ n / φ ^ n := by dsimp [q]; rw [div_pow]
      rw [hdiv_pow] at hq_pow
      have hmul_phi : 24 * ((n : ℝ) + 2) ^ 2 * φ ^ n ≤ (2 * Real.sqrt 2) ^ n := by
        rwa [le_div_iff₀ (pow_pos hphi_pos n)] at hq_pow
      have hsqrt_pos : 0 < 12 * Real.sqrt (Real.pi * ((n : ℝ) + 1)) :=
        mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity)))
      rw [le_div_iff₀ hsqrt_pos]
      calc ((n : ℝ) + 2) * φ ^ n * (12 * Real.sqrt (Real.pi * ((n : ℝ) + 1)))
          = ((n : ℝ) + 2) * (12 * Real.sqrt (Real.pi * ((n : ℝ) + 1))) * φ ^ n := by ring
        _ ≤ 24 * ((n : ℝ) + 2) ^ 2 * φ ^ n :=
            mul_le_mul_of_nonneg_right h24 (pow_nonneg hphi_pos.le n)
        _ ≤ (2 * Real.sqrt 2) ^ n := hmul_phi
    linarith
  exact_mod_cast show (3 ^ (n - 1) : ℝ) < (E_HM n : ℝ) by linarith

end HiltonMilnerBoundParity

section CrossLayerConstraint

/-! ### Appendix D.2: Cross-layer constraint when layer 3 is a maximum star -/

/-- If $\mathcal{F} \in \mathrm{Int}_n$ ($n \ge 4$) is supported on $|S| \ge 3$ and its $3$-layer
equals $\binom{[n] \setminus \{a\}}{2}$ attached to $a$, then every $T \in \mathcal{F}$ with
$a \notin T$ satisfies $|T| \ge n - 2$. -/
theorem mem_card_ge_sub_two_of_star_three {n : ℕ} (hn : 4 ≤ n) (a : Fin n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) (hmin : ∀ S ∈ ℱ, 3 ≤ #S)
    (hstar : (ℱ.filter fun S ↦ #S = 3) ⊆ Star n a)
    (hcard : #(ℱ.filter fun S ↦ #S = 3) = (n - 1).choose 2)
    {T : Finset (Fin n)} (hT : T ∈ ℱ) (ha : a ∉ T) : n - 2 ≤ #T := by
  by_cases hn4 : n = 4
  · subst hn4; have := hmin T hT; omega
  · have hn5 : 5 ≤ n := by omega
    let L3 := ℱ.filter fun S ↦ #S = 3
    let all3 := ((Finset.univ.erase a).powersetCard 2).image (fun P ↦ insert a P)
    have hL3_sub : L3 ⊆ all3 := fun S hS ↦ by
      have haS : a ∈ S := mem_star_iff.mp (hstar hS)
      exact Finset.mem_image.mpr ⟨S.erase a, Finset.mem_powersetCard.mpr ⟨fun x hx ↦
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ _⟩,
        by rw [Finset.card_erase_of_mem haS, (Finset.mem_filter.mp hS).2]⟩,
        Finset.insert_erase haS⟩
    have hall3_card : #all3 = (n - 1).choose 2 := by
      rw [Finset.card_image_of_injOn, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      intro P₁ hP₁ P₂ hP₂ hEq
      have h1 : a ∉ P₁ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP₁).1 h)).1 rfl
      have h2 : a ∉ P₂ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP₂).1 h)).1 rfl
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun S ↦ S.erase a) hEq
    have hL3_eq : L3 = all3 := Finset.eq_of_subset_of_card_le hL3_sub (by rw [hcard, hall3_card])
    by_contra! hlt
    have hU_card : 2 ≤ #((Finset.univ : Finset (Fin n)).erase a \ T) := by
      rw [Finset.card_sdiff_of_subset fun _ hx ↦ Finset.mem_erase.mpr
          ⟨fun h : _ = a ↦ ha (h ▸ hx), Finset.mem_univ _⟩,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨P, hP⟩ := Finset.exists_subset_card_eq hU_card
    have hmem_L3 : insert a P ∈ L3 := by
      rw [hL3_eq]
      exact Finset.mem_image.mpr ⟨P, Finset.mem_powersetCard.mpr
        ⟨hP.1.trans Finset.sdiff_subset, hP.2⟩, rfl⟩
    exact (mem_intFam_iff.mp hℱ).2 (Finset.mem_filter.mp hmem_L3).1 hT
      (Finset.disjoint_insert_left.mpr ⟨ha, Finset.disjoint_left.mpr
        fun _ hxP hxT ↦ (Finset.mem_sdiff.mp (hP.1 hxP)).2 hxT⟩)

private lemma Lambda_star_split_ge3 {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    Lambda n ((Star n a).filter fun S ↦ 3 ≤ #S) =
        3 ^ (n - 1) - 2 ^ (n - 1) - (n - 1) * 2 ^ (n - 2) ∧
      2 ^ (n - 1) + (n - 1) * 2 ^ (n - 2) ≤ 3 ^ (n - 1) := by
  have hStar_L : Lambda n (Star n a) = 3 ^ (n - 1) := by
    have hpow3 : (3 : ℝ) ^ n = (3 : ℝ) * (3 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hr : (Lambda n (Star n a) : ℝ) = (3 ^ (n - 1) : ℝ) := by
      rw [Lambda_eq_cast_mul_mu_p, mu_p_star, hpow3]
      ring
    exact_mod_cast hr
  let S1 : Finset (Finset (Fin n)) := {{a}}
  let S2 : Finset (Finset (Fin n)) :=
    ((Finset.univ.erase a).powersetCard 1).image (fun P ↦ insert a P)
  let S3 : Finset (Finset (Fin n)) := (Star n a).filter fun S ↦ 3 ≤ #S
  have hStar_part : Star n a = S1 ∪ S2 ∪ S3 := by
    ext S
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_powersetCard, Finset.mem_filter, mem_star_iff]
    constructor
    · intro haS
      have h1 : 1 ≤ #S := Finset.card_pos.mpr ⟨a, haS⟩
      rcases (by omega : #S = 1 ∨ #S = 2 ∨ 3 ≤ #S) with hs | hs | hs
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
        have hax : a = x := by simpa [hx] using haS
        exact Or.inl (Or.inl (hx.trans (congrArg singleton hax.symm)))
      · exact Or.inl (Or.inr ⟨S.erase a, ⟨fun x hx ↦ Finset.mem_erase.mpr
          ⟨Finset.ne_of_mem_erase hx, Finset.mem_univ _⟩, by rw [Finset.card_erase_of_mem haS, hs]⟩,
          Finset.insert_erase haS⟩)
      · exact Or.inr ⟨haS, hs⟩
    · rintro ((rfl | ⟨_, _, rfl⟩) | ⟨haS, _⟩)
      · exact Finset.mem_singleton_self a
      · exact Finset.mem_insert_self a _
      · exact haS
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun S h1 h2 ↦ by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp h2
    have haP : a ∉ P := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP).1 h)).1 rfl
    have hc := congrArg Finset.card (Finset.mem_singleton.mp h1)
    rw [Finset.card_insert_of_notMem haP, (Finset.mem_powersetCard.mp hP).2,
      Finset.card_singleton] at hc; omega
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun S h12 h3 ↦ by
    have h3c := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · rw [Finset.mem_singleton.mp h1, Finset.card_singleton] at h3c; omega
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp h2
      have haP : a ∉ P := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP).1 h)).1 rfl
      rw [Finset.card_insert_of_notMem haP, (Finset.mem_powersetCard.mp hP).2] at h3c; omega
  have hS1_L : Lambda n S1 = 2 ^ (n - 1) := by
    dsimp only [S1]; rw [Lambda_eq_sum, Finset.sum_singleton, Finset.card_singleton]
  have hS2_L : Lambda n S2 = (n - 1) * 2 ^ (n - 2) := by
    rw [Lambda_eq_sum]
    have hconst : ∀ S ∈ S2, 2 ^ (n - #S) = 2 ^ (n - 2) := fun S hS ↦ by
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hS
      have haP : a ∉ P := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP).1 h)).1 rfl
      rw [Finset.card_insert_of_notMem haP, (Finset.mem_powersetCard.mp hP).2]
    have hS2_card : #S2 = n - 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
        Nat.choose_one_right]
      intro P₁ hP₁ P₂ hP₂ hEq
      have h1 : a ∉ P₁ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP₁).1 h)).1 rfl
      have h2 : a ∉ P₂ := fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP₂).1 h)).1 rfl
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun S ↦ S.erase a) hEq
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hS2_card]
  have hsum : Lambda n S1 + Lambda n S2 + Lambda n S3 = 3 ^ (n - 1) := by
    rw [← Lambda_union_of_disjoint n hd12, ← Lambda_union_of_disjoint n hd12_3, ← hStar_part,
      hStar_L]
  rw [hS1_L, hS2_L] at hsum
  dsimp only [S3] at hsum
  generalize 3 ^ (n - 1) = X, 2 ^ (n - 1) = A, (n - 1) * 2 ^ (n - 2) = B at hsum ⊢
  exact ⟨by omega, by omega⟩

private lemma Lambda_filter_erase_le {n : ℕ} (a : Fin n) (k : ℕ)
    (G : Finset (Finset (Fin n))) (hG : ∀ T ∈ G, a ∉ T ∧ #T = k) :
    Lambda n G ≤ (n - 1).choose k * 2 ^ (n - k) := by
  rw [Lambda_eq_sum]
  have hsub : G ⊆ (Finset.univ.erase a).powersetCard k := fun T hT ↦
    Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (hG T hT).1 (h ▸ hx), Finset.mem_univ _⟩, (hG T hT).2⟩
  have hcard : #G ≤ (n - 1).choose k := by
    simpa [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsub
  calc ∑ T ∈ G, 2 ^ (n - #T) = ∑ _ ∈ G, 2 ^ (n - k) :=
        Finset.sum_congr rfl fun T hT ↦ by rw [(hG T hT).2]
    _ = #G * 2 ^ (n - k) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n - 1).choose k * 2 ^ (n - k) := Nat.mul_le_mul_right _ hcard

/-- Under the hypotheses of `mem_card_ge_sub_two_of_star_three`,
$\Lambda(\mathcal{F}) \le (3^{n - 1} - 2^{n - 1} - (n - 1) 2^{n - 2}) + (4(n - 1) + 2)$. -/
theorem Lambda_le_of_star_three {n : ℕ} (hn : 4 ≤ n) (a : Fin n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) (hmin : ∀ S ∈ ℱ, 3 ≤ #S)
    (hstar : (ℱ.filter fun S ↦ #S = 3) ⊆ Star n a)
    (hcard : #(ℱ.filter fun S ↦ #S = 3) = (n - 1).choose 2) :
    Lambda n ℱ ≤ (3 ^ (n - 1) - 2 ^ (n - 1) - (n - 1) * 2 ^ (n - 2)) + ((n - 1) * 4 + 2) := by
  let ℱin := ℱ.filter fun T ↦ a ∈ T; let ℱout := ℱ.filter fun T ↦ a ∉ T
  have hL_split : Lambda n ℱ = Lambda n ℱin + Lambda n ℱout := by
    rw [show ℱ = ℱin ∪ ℱout by
        ext T; simp only [ℱin, ℱout, Finset.mem_union, Finset.mem_filter]; tauto,
      Lambda_union_of_disjoint n (Finset.disjoint_left.mpr fun T h1 h2 ↦ by
        have h1' : a ∈ T := (Finset.mem_filter.mp h1).2
        have h2' : a ∉ T := (Finset.mem_filter.mp h2).2
        exact h2' h1')]
  have hFin_le : Lambda n ℱin ≤ 3 ^ (n - 1) - 2 ^ (n - 1) - (n - 1) * 2 ^ (n - 2) :=
    (Lambda_mono n fun T hT ↦ by
      obtain ⟨hTF, haT⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨mem_star_iff.mpr haT, hmin T hTF⟩).trans
      (le_of_eq (Lambda_star_split_ge3 (by omega) a).1)
  let ℱ2 := ℱout.filter fun T ↦ #T = n - 2; let ℱ1 := ℱout.filter fun T ↦ #T = n - 1
  have hout_eq : ℱout = ℱ2 ∪ ℱ1 := by
    ext T; simp only [ℱ2, ℱ1, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hT ↦ ?_, fun hT ↦ by rcases hT with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
    have hge := mem_card_ge_sub_two_of_star_three hn a hℱ hmin hstar hcard
      (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT).2
    have hsub : T ⊆ (Finset.univ : Finset (Fin n)).erase a := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hT).2 (h ▸ hx), Finset.mem_univ _⟩
    have hle : #T ≤ n - 1 := by
      simpa [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
        using Finset.card_le_card hsub
    rcases (by omega : #T = n - 2 ∨ #T = n - 1) with hs | hs
    · exact Or.inl ⟨hT, hs⟩
    · exact Or.inr ⟨hT, hs⟩
  have hℱ2_le : Lambda n ℱ2 ≤ (n - 1) * 4 := by
    have hle := Lambda_filter_erase_le a (n - 2) ℱ2 fun T hT ↦
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2, (Finset.mem_filter.mp hT).2⟩
    rw [← Nat.choose_symm (by omega : n - 2 ≤ n - 1), show n - 1 - (n - 2) = 1 by omega,
      Nat.choose_one_right, show n - (n - 2) = 2 by omega] at hle
    simpa using hle
  have hℱ1_le : Lambda n ℱ1 ≤ 2 := by
    have hle := Lambda_filter_erase_le a (n - 1) ℱ1 fun T hT ↦
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2, (Finset.mem_filter.mp hT).2⟩
    rw [Nat.choose_self, show n - (n - 1) = 1 by omega] at hle; simpa using hle
  have hFout_le : Lambda n ℱout ≤ (n - 1) * 4 + 2 := by
    rw [hout_eq, Lambda_union_of_disjoint n (Finset.disjoint_left.mpr fun _ h2 h1 ↦ by
      have h2c := (Finset.mem_filter.mp h2).2; have h1c := (Finset.mem_filter.mp h1).2; omega)]
    exact add_le_add hℱ2_le hℱ1_le
  rw [hL_split]; exact add_le_add hFin_le hFout_le

/-- Under the hypotheses of `mem_card_ge_sub_two_of_star_three`,
$\Lambda(\mathcal{F}) < 3^{n - 1}$. -/
theorem Lambda_lt_three_pow_of_star_three {n : ℕ} (hn : 4 ≤ n) (a : Fin n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) (hmin : ∀ S ∈ ℱ, 3 ≤ #S)
    (hstar : (ℱ.filter fun S ↦ #S = 3) ⊆ Star n a)
    (hcard : #(ℱ.filter fun S ↦ #S = 3) = (n - 1).choose 2) :
    Lambda n ℱ < 3 ^ (n - 1) := by
  have hle := Lambda_le_of_star_three hn a hℱ hmin hstar hcard
  have hpow_le := (Lambda_star_split_ge3 (by omega) a).2
  have hlt_small : (n - 1) * 4 + 2 < 2 ^ (n - 1) + (n - 1) * 2 ^ (n - 2) := by
    by_cases hn4 : n = 4
    · subst hn4; decide
    · have hn5 : 5 ≤ n := by omega
      have h2n1 : 16 ≤ 2 ^ (n - 1) :=
        (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h2n2 : 8 ≤ 2 ^ (n - 2) :=
        (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hmul : (n - 1) * 4 < (n - 1) * 2 ^ (n - 2) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      linarith
  set X := 3 ^ (n - 1); set A := 2 ^ (n - 1)
  set B := (n - 1) * 2 ^ (n - 2); set C := (n - 1) * 4 + 2
  omega

end CrossLayerConstraint

end Papers.arxiv_2607_16040
