module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Rusu, Gabriela Ileana Sebe,
   "Hausdorff Dimension of Growth Rate Level Sets in $\theta$-expansions",
   arXiv:2604.00587 (arXiv:2604.00587v1), https://arxiv.org/abs/2604.00587v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Jarnik
public import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Metric
public import Papers.arxiv_2604_00587.HolderMap
public import Papers.arxiv_2604_00587.SparseSequence

import PaperLib.NumberTheory.DiophantineApproximation.ThetaExpansion.Convergents
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Papers.arxiv_2604_00587.Preliminaries

/-!
# Dimension Preservation and Full Hausdorff Dimension of Growth Rate Level Sets

This module formalizes the explicit sparse digit-insertion map $\Phi$, its bijection and Lipschitz
continuity properties on bounded-digit sets, the Hausdorff dimension preservation identity
$\dim_{\mathrm{H}} E_{M,\theta}(\alpha) = \dim_{\mathrm{H}} X_M$, and the main theorem proving
$\dim_{\mathrm{H}} E_\theta(\alpha) = 1$ for all $\alpha \ge 0$ under standard Lean axioms, from
Andreas Rusu and Gabriela Ileana Sebe, "Hausdorff Dimension of Growth Rate Level Sets in
$\theta$-expansions" (`arXiv:2604.00587v1`, `Rusu_Sebe_DCDS-S_v4.tex`).

## Main declarations

* `insertionDigits`, `insertionMap`: deterministic sparse digit-insertion sequence transformation
  and real coding map $\Phi$ inserting $\lfloor \alpha S_{n_k - 1} / (\log n_k \log \log n_k)
  \rfloor$ at positions $\{n_k\}_{k \ge N_0}$ while preserving all seed digits in order.
* `insertionMap_mem_rawConstructedSubset`, `seedMap_insertionMap`, `insertionMap_seedMap`: mutual
  inverse bijection between `ThetaExpansion.unrestrictedBoundedDigitsSet θ m M` and
  `rawConstructedSubset θ m M N₀ α`.
* `insertionMap_lipschitz_on_unrestrictedBoundedDigitsSet`,
  `insertionMap_lipschitz_on_boundedDigitsSet`: explicit Lipschitz continuity of `insertionMap` on
  bounded-digit sets.
* `dimH_constructedSubset_eq_raw`, `dimH_rawConstructedSubset_eq_boundedDigitsSet`,
  `lem_dimension_preservation`: Hausdorff dimension preservation
  $\dim_{\mathrm{H}} E_{M,\theta}(\alpha) = \dim_{\mathrm{H}} X_M$.
* `thm_main`, `not_countable_levelSet`, `levelSet_nonempty`,
  `lem_dimension_preservation_nonvacuous_sqrt_two`, `thm_main_nonvacuous_sqrt_two`: full Hausdorff
  dimension $\dim_{\mathrm{H}} E_\theta(\alpha) = 1$ for every $\alpha \ge 0$, uncountability and
  nonemptiness of $E_\theta(\alpha)$, and concrete joint non-vacuity instantiations at $m = 2$,
  $\theta = 1 / \sqrt{2}$.

## Source correspondence

* `Rusu_Sebe_DCDS-S_v4.tex`:
  - Section 3.3.1, Lemma 3.10: `insertionDigits`,
    `insertionMap`, `insertionMap_lipschitz_on_unrestrictedBoundedDigitsSet`,
    `insertionMap_lipschitz_on_boundedDigitsSet`, `dimH_constructedSubset_eq_raw`,
    `dimH_rawConstructedSubset_eq_boundedDigitsSet`, `lem_dimension_preservation`.
  - Section 1 & Section 3.4, Theorem 1.1: `thm_main`,
    `not_countable_levelSet`, `levelSet_nonempty`, `thm_main_nonvacuous_sqrt_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_00587

/-! ### Explicit Sparse Digit-Insertion Map $\Phi$ -/

/-- Digit sequence obtained from a seed sequence `a₀ : ℕ → ℕ` by inserting
$\lfloor \alpha (\sum_{j=1}^{n_k - 1} w_j) / (\log n_k \log \log n_k) \rfloor$ at each sparse
position $n_k$ ($k \ge N_0$) and placing `a₀ (deletedIdx N₀ i)` at non-inserted positions
`i ≥ 1` (with `0` at index `0`). -/
noncomputable def insertionDigits (N₀ : ℕ) (α : ℝ) (a₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      @ite _ (IsInsertedIndex N₀ (n + 1)) (Classical.propDecidable _)
        (Nat.floor (α * (((Finset.range n).attach.sum fun j ↦
            have : j.1 + 1 < n + 1 := Nat.succ_lt_succ (Finset.mem_range.mp j.2)
            insertionDigits N₀ α a₀ (j.1 + 1) : ℕ) : ℝ) /
          (Real.log ((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ)))))
        (a₀ (deletedIdx N₀ (n + 1)))

/-- At index `0`, `insertionDigits N₀ α a₀ 0` equals `0`. -/
@[simp] theorem insertionDigits_zero (N₀ : ℕ) (α : ℝ) (a₀ : ℕ → ℕ) :
    insertionDigits N₀ α a₀ 0 = 0 := by
  rw [insertionDigits]

/-- Unfolding characterization of `insertionDigits` at any index `i : ℕ`. -/
theorem insertionDigits_def (N₀ : ℕ) (α : ℝ) (a₀ : ℕ → ℕ) (i : ℕ) :
    insertionDigits N₀ α a₀ i =
      if i = 0 then 0
      else @ite _ (IsInsertedIndex N₀ i) (Classical.propDecidable _)
        (Nat.floor (α * ((∑ j ∈ Finset.range (i - 1), insertionDigits N₀ α a₀ (j + 1) : ℕ) : ℝ) /
          (Real.log (i : ℝ) * Real.log (Real.log (i : ℝ)))))
        (a₀ (deletedIdx N₀ i)) := by
  rcases i with _ | n
  · simp
  · conv_lhs => rw [insertionDigits]
    have hsum : ((Finset.range n).attach.sum fun j ↦ insertionDigits N₀ α a₀ (j.1 + 1)) =
        ∑ j ∈ Finset.range n, insertionDigits N₀ α a₀ (j + 1) :=
      Finset.sum_attach (Finset.range n) fun j ↦ insertionDigits N₀ α a₀ (j + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsum]

/-- At an inserted index `sparseSeq k` (`N₀ ≤ k`), `insertionDigits` evaluates the deterministic
growth-rate floor formula in terms of the preceding digits. -/
theorem insertionDigits_of_inserted {N₀ k : ℕ} (hk : N₀ ≤ k) (α : ℝ) (a₀ : ℕ → ℕ) :
    insertionDigits N₀ α a₀ (sparseSeq k) =
      Nat.floor (α * ((∑ j ∈ Finset.range (sparseSeq k - 1),
          insertionDigits N₀ α a₀ (j + 1) : ℕ) : ℝ) /
        (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))) := by
  classical
  have hpos : sparseSeq k ≠ 0 := (sparseSeq_pos k).ne'
  have hins : IsInsertedIndex N₀ (sparseSeq k) := by
    rw [isInsertedIndex_def]
    exact ⟨k, hk, rfl⟩
  rw [insertionDigits_def, ite_eq_right_iff.mpr fun h ↦ absurd h hpos,
    ite_eq_left_iff.mpr fun h ↦ absurd hins h]

/-- At a positive non-inserted index `i`, `insertionDigits N₀ α a₀ i` equals
`a₀ (deletedIdx N₀ i)`. -/
theorem insertionDigits_of_not_inserted {N₀ i : ℕ} (hi : 1 ≤ i)
    (hnot : ¬ IsInsertedIndex N₀ i) (α : ℝ) (a₀ : ℕ → ℕ) :
    insertionDigits N₀ α a₀ i = a₀ (deletedIdx N₀ i) := by
  classical
  have hne : i ≠ 0 := by omega
  rw [insertionDigits_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Explicit real digit-insertion coding map $\Phi(x)$ sending `x` to the $\theta$-expansion value
of `insertionDigits N₀ α (ThetaExpansion.natDigit θ x)`. -/
noncomputable def insertionMap (θ : ℝ) (N₀ : ℕ) (α : ℝ) (x : ℝ) : ℝ :=
  ThetaExpansion.evalSeq θ (insertionDigits N₀ α (ThetaExpansion.natDigit θ x))

/-- Definitional unfolding of `insertionMap`. -/
theorem insertionMap_def (θ : ℝ) (N₀ : ℕ) (α : ℝ) (x : ℝ) :
    insertionMap θ N₀ α x =
      ThetaExpansion.evalSeq θ (insertionDigits N₀ α (ThetaExpansion.natDigit θ x)) := by rfl

/-! ### Index, Threshold, and Bijection Properties -/

private lemma deletedIdx_succ_of_inserted {N₀ i : ℕ} (h : IsInsertedIndex N₀ (i + 1)) :
    deletedIdx N₀ (i + 1) = deletedIdx N₀ i := by
  rw [deletedIdx_def, deletedIdx_def, insertedCount_succ_of_inserted h]
  omega

private lemma deletedIdx_succ_of_not_inserted {N₀ i : ℕ} (h : ¬ IsInsertedIndex N₀ (i + 1)) :
    deletedIdx N₀ (i + 1) = deletedIdx N₀ i + 1 := by
  have hle : insertedCount N₀ i ≤ i := (insertedCount_le_sub N₀ i).trans (Nat.sub_le i N₀)
  rw [deletedIdx_def, deletedIdx_def, insertedCount_succ_of_not_inserted h]
  omega

private lemma monotone_deletedIdx (N₀ : ℕ) : Monotone (deletedIdx N₀) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  by_cases h : IsInsertedIndex N₀ (i + 1)
  · rw [deletedIdx_succ_of_inserted h]
  · rw [deletedIdx_succ_of_not_inserted h]
    omega

private lemma deletedIdx_pos_of_not_inserted {N₀ i : ℕ} (hi : 1 ≤ i)
    (hnot : ¬ IsInsertedIndex N₀ i) : 1 ≤ deletedIdx N₀ i := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
  rw [deletedIdx_succ_of_not_inserted hnot]
  omega

private lemma log_sparseSeq_gt_one {k : ℕ} (hk : 2 ≤ k) : 1 < Real.log (sparseSeq k) := by
  have h3 : (3 : ℝ) ≤ (sparseSeq k : ℝ) := Nat.cast_le.mpr (three_le_sparseSeq hk)
  have hexp : Real.exp 1 < (sparseSeq k : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) hexp

private lemma log_mul_log_log_sparseSeq_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)) := by
  have h1 := log_sparseSeq_gt_one hk
  exact mul_pos (lt_trans zero_lt_one h1) (Real.log_pos h1)

private lemma alpha_pos_of_condA {m M N₀ k : ℕ} (hN₀ : 2 ≤ N₀) (hk : N₀ ≤ k)
    {α : ℝ} (hA : CondA m M α k) : 0 < α := by
  have hk2 : 2 ≤ k := hN₀.trans hk
  have hD_pos := log_mul_log_log_sparseSeq_pos hk2
  rw [condA_def] at hA
  by_contra hle
  push Not at hle
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h3 : (3 : ℝ) ≤ (sparseSeq k : ℝ) := Nat.cast_le.mpr (three_le_sparseSeq hk2)
  have hnum_np : α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hm_nn) (by linarith)
  have hdiv_np := div_nonpos_of_nonpos_of_nonneg hnum_np hD_pos.le
  linarith [show (0 : ℝ) < (M : ℝ) + 1 by positivity]

private lemma floor_ge_of_condA {m M N₀ k : ℕ} (hN₀ : 2 ≤ N₀) (hk : N₀ ≤ k)
    {α : ℝ} (hA : CondA m M α k) {S : ℕ} (hS : (sparseSeq k - 1) * m ≤ S) :
    M + 1 ≤ Nat.floor (α * (S : ℝ) /
      (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k)))) := by
  have hk2 : 2 ≤ k := hN₀.trans hk
  have hD_pos := log_mul_log_log_sparseSeq_pos hk2
  have hα_pos := alpha_pos_of_condA hN₀ hk hA
  rw [condA_def] at hA
  have hS_real : ((sparseSeq k - 1 : ℕ) : ℝ) * (m : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hcast : ((sparseSeq k - 1 : ℕ) : ℝ) = (sparseSeq k : ℝ) - 1 := by
    rw [Nat.cast_sub (sparseSeq_pos k)]
    simp
  have hmul : α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) ≤ α * (S : ℝ) := by
    rw [← hcast]
    nlinarith
  have hdiv : α * (m : ℝ) * ((sparseSeq k : ℝ) - 1) /
      (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))) ≤
      α * (S : ℝ) / (Real.log (sparseSeq k) * Real.log (Real.log (sparseSeq k))) := by
    gcongr
  refine Nat.le_floor ?_
  push_cast
  linarith

private lemma natDigit_bounds_of_mem_unrestricted {θ : ℝ} {m M : ℕ} {x : ℝ}
    (hx : x ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M) :
    (0 ≤ x ∧ x ≤ θ) ∧ ThetaExpansion.InfiniteExpansion θ x ∧
      ∀ n : ℕ, 1 ≤ n →
        m ≤ ThetaExpansion.natDigit θ x n ∧ ThetaExpansion.natDigit θ x n ≤ M := by
  rw [ThetaExpansion.mem_unrestrictedBoundedDigitsSet_iff] at hx
  have hinf : ThetaExpansion.InfiniteExpansion θ x := by
    rw [ThetaExpansion.infiniteExpansion_def]
    intro n hn
    exact WithTop.lt_top_iff_ne_top.mp ((hx.2.2 n hn).2.trans_lt (WithTop.coe_lt_top M))
  refine ⟨⟨hx.1, hx.2.1⟩, hinf, fun n hn ↦ ?_⟩
  have h1 := hx.2.2 n hn
  rwa [← ThetaExpansion.coe_natDigit_eq_digit hinf hn, Nat.cast_le, Nat.cast_le] at h1

private lemma insertionDigits_ge_m {m M N₀ : ℕ} (hN₀ : 2 ≤ N₀) {α : ℝ}
    (hA : ∀ k, N₀ ≤ k → CondA m M α k) {a₀ : ℕ → ℕ}
    (ha₀ : ∀ j, 1 ≤ j → m ≤ a₀ j ∧ a₀ j ≤ M) :
    ∀ i, 1 ≤ i → m ≤ insertionDigits N₀ α a₀ i := by
  have hmM : m ≤ M := (ha₀ 1 le_rfl).1.trans (ha₀ 1 le_rfl).2
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi1
    by_cases hins : IsInsertedIndex N₀ i
    · rw [isInsertedIndex_def] at hins
      obtain ⟨k, hkN, rfl⟩ := hins
      rw [insertionDigits_of_inserted hkN]
      have hsum_ge : (sparseSeq k - 1) * m ≤
          ∑ j ∈ Finset.range (sparseSeq k - 1), insertionDigits N₀ α a₀ (j + 1) := by
        calc (sparseSeq k - 1) * m = ∑ _j ∈ Finset.range (sparseSeq k - 1), m := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range (sparseSeq k - 1), insertionDigits N₀ α a₀ (j + 1) :=
              Finset.sum_le_sum fun j hj ↦
                ih (j + 1) (by have := Finset.mem_range.mp hj; omega) (Nat.succ_pos j)
      exact (hmM.trans (Nat.le_succ M)).trans (floor_ge_of_condA hN₀ hkN (hA k hkN) hsum_ge)
    · rw [insertionDigits_of_not_inserted hi1 hins]
      exact (ha₀ _ (deletedIdx_pos_of_not_inserted hi1 hins)).1

private lemma insertionDigits_congr_prefix {N₀ : ℕ} {α : ℝ} {a₁ a₂ : ℕ → ℕ} {n : ℕ}
    (h_agree : ∀ j, 1 ≤ j → j ≤ n → a₁ j = a₂ j) :
    ∀ i, 1 ≤ i → i ≤ expandIdx N₀ n →
      insertionDigits N₀ α a₁ i = insertionDigits N₀ α a₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi1 hiN
    by_cases hins : IsInsertedIndex N₀ i
    · rw [isInsertedIndex_def] at hins
      obtain ⟨k, hkN, rfl⟩ := hins
      rw [insertionDigits_of_inserted hkN, insertionDigits_of_inserted hkN]
      have hsum : (∑ j ∈ Finset.range (sparseSeq k - 1), insertionDigits N₀ α a₁ (j + 1)) =
          ∑ j ∈ Finset.range (sparseSeq k - 1), insertionDigits N₀ α a₂ (j + 1) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j + 1 < sparseSeq k := by
          have := Finset.mem_range.mp hj
          omega
        exact ih (j + 1) hlt (Nat.succ_pos j) (hlt.le.trans hiN)
      rw [hsum]
    · rw [insertionDigits_of_not_inserted hi1 hins, insertionDigits_of_not_inserted hi1 hins]
      have hj1 : 1 ≤ deletedIdx N₀ i := deletedIdx_pos_of_not_inserted hi1 hins
      have hjn : deletedIdx N₀ i ≤ n :=
        (monotone_deletedIdx N₀ hiN).trans_eq (deletedIdx_expandIdx N₀ n)
      exact h_agree _ hj1 hjn

/-- Under threshold condition `CondA` from `N₀ ≥ 2`, `insertionMap θ N₀ α` maps
`ThetaExpansion.unrestrictedBoundedDigitsSet θ m M` into `rawConstructedSubset θ m M N₀ α`. -/
theorem insertionMap_mem_rawConstructedSubset {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀) {α : ℝ}
    (hA : ∀ k, N₀ ≤ k → CondA m M α k) {x : ℝ}
    (hx : x ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M) :
    insertionMap θ N₀ α x ∈ rawConstructedSubset θ m M N₀ α := by
  obtain ⟨_, _, ha₀⟩ := natDigit_bounds_of_mem_unrestricted hx
  set w := insertionDigits N₀ α (ThetaExpansion.natDigit θ x)
  have hw_ge : ∀ i, 1 ≤ i → m ≤ w i := insertionDigits_ge_m hN₀ hA ha₀
  have hioo := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw_ge
  have hinf := ThetaExpansion.infiniteExpansion_evalSeq hθ0 hm0 hθm hw_ge
  rw [rawConstructedSubset_def, insertionMap_def]
  refine ⟨⟨hioo.1.le, hioo.2.le⟩, hinf, ?_, ?_⟩
  · intro k hk
    rw [ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hw_ge (sparseSeq_pos k),
      insertedFormula_def, sumDigits_def]
    have hsum : (∑ j ∈ Finset.range (sparseSeq k - 1),
        ThetaExpansion.natDigit θ (ThetaExpansion.evalSeq θ w) (j + 1)) =
        ∑ j ∈ Finset.range (sparseSeq k - 1), w (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦
        ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hw_ge (Nat.succ_pos j)
    rw [hsum]
    exact insertionDigits_of_inserted hk α (ThetaExpansion.natDigit θ x)
  · intro i hi1 hnot
    rw [ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hw_ge hi1]
    dsimp only [w]
    rw [insertionDigits_of_not_inserted hi1 hnot]
    exact ha₀ _ (deletedIdx_pos_of_not_inserted hi1 hnot)

/-- Left inverse identity: deleting the inserted digits of `insertionMap θ N₀ α x` via
`seedMap θ N₀` recovers `x` on `ThetaExpansion.unrestrictedBoundedDigitsSet θ m M`. -/
theorem seedMap_insertionMap {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀) {α : ℝ}
    (hA : ∀ k, N₀ ≤ k → CondA m M α k) {x : ℝ}
    (hx : x ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M) :
    seedMap θ N₀ (insertionMap θ N₀ α x) = x := by
  obtain ⟨hx_icc, hx_inf, ha₀⟩ := natDigit_bounds_of_mem_unrestricted hx
  set w := insertionDigits N₀ α (ThetaExpansion.natDigit θ x)
  have hw_ge : ∀ i, 1 ≤ i → m ≤ w i := insertionDigits_ge_m hN₀ hA ha₀
  conv_rhs => rw [← ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hx_icc hx_inf]
  rw [seedMap_def]
  refine ThetaExpansion.evalSeq_congr fun j hj ↦ ?_
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
  rw [seedDigit_succ, insertionMap_def,
    ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hw_ge (expandIdx_pos hj)]
  dsimp only [w]
  rw [insertionDigits_of_not_inserted (expandIdx_pos hj) (not_isInsertedIndex_expandIdx N₀ _),
    deletedIdx_expandIdx]

/-- Right inverse identity: applying `insertionMap θ N₀ α` to `seedMap θ N₀ y` recovers `y` on
`rawConstructedSubset θ m M N₀ α`. -/
theorem insertionMap_seedMap {θ : ℝ} (hθ0 : 0 < θ) {m M N₀ : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {α y : ℝ}
    (hy : y ∈ rawConstructedSubset θ m M N₀ α) :
    insertionMap θ N₀ α (seedMap θ N₀ y) = y := by
  have hy_raw := hy
  rw [rawConstructedSubset_def] at hy
  conv_rhs => rw [← ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hy.1 hy.2.1]
  rw [insertionMap_def]
  refine ThetaExpansion.evalSeq_congr fun i hi ↦ ?_
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hins : IsInsertedIndex N₀ i
    · rw [isInsertedIndex_def] at hins
      obtain ⟨k, hkN, rfl⟩ := hins
      rw [insertionDigits_of_inserted hkN, hy.2.2.1 k hkN, insertedFormula_def, sumDigits_def]
      have hsum : (∑ j ∈ Finset.range (sparseSeq k - 1),
          insertionDigits N₀ α (ThetaExpansion.natDigit θ (seedMap θ N₀ y)) (j + 1)) =
          ∑ j ∈ Finset.range (sparseSeq k - 1), ThetaExpansion.natDigit θ y (j + 1) :=
        Finset.sum_congr rfl fun j hj ↦
          ih (j + 1) (by have := Finset.mem_range.mp hj; omega) (Nat.succ_pos j)
      rw [hsum]
    · rw [insertionDigits_of_not_inserted hi hins]
      have hj1 : 1 ≤ deletedIdx N₀ i := deletedIdx_pos_of_not_inserted hi hins
      rw [natDigit_seedMap hθ0 hm0 hθm hy_raw hj1]
      obtain ⟨r, hr⟩ : ∃ r, deletedIdx N₀ i = r + 1 :=
        ⟨deletedIdx N₀ i - 1, (Nat.sub_add_cancel hj1).symm⟩
      rw [hr, seedDigit_succ, ← hr, expandIdx_deletedIdx hins]

/-! ### Explicit Lipschitz Continuity of `insertionMap` -/

private lemma evalSeq_dist_le_of_agree {θ : ℝ} (hθ0 : 0 < θ) {m : ℕ} (hm0 : 0 < m)
    (hθm : θ ^ 2 = 1 / (m : ℝ)) {w₁ w₂ : ℕ → ℕ}
    (hw₁ : ∀ i, 1 ≤ i → m ≤ w₁ i) (hw₂ : ∀ i, 1 ≤ i → m ≤ w₂ i)
    {n : ℕ} (h_agree : ∀ i, 1 ≤ i → i ≤ n → w₁ i = w₂ i) :
    |ThetaExpansion.evalSeq θ w₁ - ThetaExpansion.evalSeq θ w₂| ≤
      θ / ThetaExpansion.convDen θ w₂ n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ThetaExpansion.convDen_zero, one_pow, div_one, abs_sub_le_iff]
    have h1 := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw₁
    have h2 := ThetaExpansion.evalSeq_mem_Ioo hθ0 hm0 hθm hw₂
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hc₁ : ThetaExpansion.evalSeq θ w₁ ∈ ThetaExpansion.fullCylinder θ n w₂ := by
      rw [← ThetaExpansion.fullCylinder_congr θ h_agree]
      exact ThetaExpansion.evalSeq_mem_fullCylinder hθ0 hm0 hθm hw₁ n
    exact ThetaExpansion.dist_le_of_mem_fullCylinder hθ0 hm0 hθm hn (fun i hi _ ↦ hw₂ i hi) hc₁
      (ThetaExpansion.evalSeq_mem_fullCylinder hθ0 hm0 hθm hw₂ n)

/-- The digit-insertion map `insertionMap θ N₀ α` is Lipschitz continuous on
`ThetaExpansion.unrestrictedBoundedDigitsSet θ m M`. -/
theorem insertionMap_lipschitz_on_unrestrictedBoundedDigitsSet {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {m M N₀ : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hA : ∀ k, N₀ ≤ k → CondA m M α k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x₁ ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M,
        ∀ x₂ ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M,
          |insertionMap θ N₀ α x₁ - insertionMap θ N₀ α x₂| ≤ C * |x₁ - x₂| := by
  have hm2 : 2 ≤ m := ThetaExpansion.two_le_of_sq_eq_inv hθ0 hθ1 hθm
  have hα : 0 < α := alpha_pos_of_condA hN₀ le_rfl (hA N₀ le_rfl)
  obtain ⟨_, _, _, _, hconv⟩ := convDen_deleted_le_and_mul_bound hθ0 hm2 hθm hN₀ hα
  set C : ℝ := θ ^ 2 * (1 + θ ^ 2) ^ 2 * ((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2)
  have hC_pos : 0 < C := by positivity
  suffices h_ord : ∀ x₁ ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M,
      ∀ x₂ ∈ ThetaExpansion.unrestrictedBoundedDigitsSet θ m M, ∀ n : ℕ,
        (∀ j, 1 ≤ j → j ≤ n →
          ThetaExpansion.natDigit θ x₁ j = ThetaExpansion.natDigit θ x₂ j) →
        ThetaExpansion.natDigit θ x₁ (n + 1) < ThetaExpansion.natDigit θ x₂ (n + 1) →
        |insertionMap θ N₀ α x₁ - insertionMap θ N₀ α x₂| ≤ C * |x₁ - x₂| by
    refine ⟨C, hC_pos, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    by_cases heq : x₁ = x₂
    · subst heq
      simp
    have hdiff : ∃ k : ℕ,
        ThetaExpansion.natDigit θ x₁ (k + 1) ≠ ThetaExpansion.natDigit θ x₂ (k + 1) := by
      by_contra hall
      push Not at hall
      apply heq
      obtain ⟨hx₁_icc, hx₁_inf, _⟩ := natDigit_bounds_of_mem_unrestricted hx₁
      obtain ⟨hx₂_icc, hx₂_inf, _⟩ := natDigit_bounds_of_mem_unrestricted hx₂
      rw [← ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hx₁_icc hx₁_inf,
        ← ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hx₂_icc hx₂_inf]
      refine ThetaExpansion.evalSeq_congr fun j hj ↦ ?_
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj).symm⟩
      exact hall k
    classical
    set n := Nat.find hdiff
    have hagree : ∀ j, 1 ≤ j → j ≤ n →
        ThetaExpansion.natDigit θ x₁ j = ThetaExpansion.natDigit θ x₂ j := fun j hj1 hjn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
      exact Decidable.not_not.mp (Nat.find_min hdiff (by omega : k < n))
    rcases lt_or_gt_of_ne (Nat.find_spec hdiff) with hlt | hgt
    · exact h_ord x₁ hx₁ x₂ hx₂ n hagree hlt
    · rw [abs_sub_comm (insertionMap θ N₀ α x₁), abs_sub_comm x₁]
      exact h_ord x₂ hx₂ x₁ hx₁ n (fun j hj1 hjn ↦ (hagree j hj1 hjn).symm) hgt
  intro x₁ hx₁ x₂ hx₂ n hagree hlt
  obtain ⟨hx₁_icc, hx₁_inf, ha₁⟩ := natDigit_bounds_of_mem_unrestricted hx₁
  obtain ⟨hx₂_icc, hx₂_inf, ha₂⟩ := natDigit_bounds_of_mem_unrestricted hx₂
  set a₁ := ThetaExpansion.natDigit θ x₁
  set a₂ := ThetaExpansion.natDigit θ x₂
  have hev₁ := ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hx₁_icc hx₁_inf
  have hev₂ := ThetaExpansion.evalSeq_natDigit_eq hθ0 hm0 hθm hx₂_icc hx₂_inf
  have hdist_x := (evalSeq_dist_bounds hθ0 hθ1 hm0 hθm
    (fun j hj ↦ (ha₁ j hj).1) (fun j hj ↦ (ha₂ j hj).1) hagree hlt).1
  rw [hev₁, hev₂] at hdist_x
  set Qx := ThetaExpansion.convDen θ a₂ n
  have hQx_pos : 0 < Qx :=
    ThetaExpansion.convDen_pos hθ0 fun j hj _ ↦ hm0.trans_le (ha₂ j hj).1
  have hd₁_le : (a₁ (n + 1) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (ha₁ (n + 1) (Nat.succ_pos n)).2
  have hd₂_le : (a₂ (n + 2) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (ha₂ (n + 2) (by omega)).2
  have hden_x_le : (1 + θ ^ 2) ^ 2 * θ * ((a₁ (n + 1) : ℝ) + 1) * ((a₁ (n + 1) : ℝ) + 2) *
      ((a₂ (n + 2) : ℝ) + 1) * Qx ^ 2 ≤
      (1 + θ ^ 2) ^ 2 * θ * ((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2) * Qx ^ 2 := by
    have h1 : ((a₁ (n + 1) : ℝ) + 1) * ((a₁ (n + 1) : ℝ) + 2) * ((a₂ (n + 2) : ℝ) + 1) ≤
        ((M : ℝ) + 1) * ((M : ℝ) + 2) * ((M : ℝ) + 1) := by
      gcongr
    exact (mul_le_mul_of_nonneg_right
      (by
        calc (1 + θ ^ 2) ^ 2 * θ * ((a₁ (n + 1) : ℝ) + 1) * ((a₁ (n + 1) : ℝ) + 2) *
              ((a₂ (n + 2) : ℝ) + 1)
            = (1 + θ ^ 2) ^ 2 * θ *
                (((a₁ (n + 1) : ℝ) + 1) * ((a₁ (n + 1) : ℝ) + 2) * ((a₂ (n + 2) : ℝ) + 1)) := by
              ring
          _ ≤ (1 + θ ^ 2) ^ 2 * θ * (((M : ℝ) + 1) * ((M : ℝ) + 2) * ((M : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (1 + θ ^ 2) ^ 2 * θ * ((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2) := by ring)
      (by positivity))
  have hx_lower : 1 / ((1 + θ ^ 2) ^ 2 * θ * ((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2) * Qx ^ 2) ≤
      |x₁ - x₂| :=
    (one_div_le_one_div_of_le (by positivity) hden_x_le).trans hdist_x
  set w₁ := insertionDigits N₀ α a₁
  set w₂ := insertionDigits N₀ α a₂
  have hw₁_ge : ∀ i, 1 ≤ i → m ≤ w₁ i := insertionDigits_ge_m hN₀ hA ha₁
  have hw₂_ge : ∀ i, 1 ≤ i → m ≤ w₂ i := insertionDigits_ge_m hN₀ hA ha₂
  set N := expandIdx N₀ n
  have hy_upper : |insertionMap θ N₀ α x₁ - insertionMap θ N₀ α x₂| ≤
      θ / ThetaExpansion.convDen θ w₂ N ^ 2 := by
    rw [insertionMap_def, insertionMap_def]
    exact evalSeq_dist_le_of_agree hθ0 hm0 hθm hw₁_ge hw₂_ge (insertionDigits_congr_prefix hagree)
  set y₂ := insertionMap θ N₀ α x₂
  have hy₂_mem : y₂ ∈ rawConstructedSubset θ m M N₀ α :=
    insertionMap_mem_rawConstructedSubset hθ0 hm0 hθm hN₀ hA hx₂
  have hQ_y₂_eq : ThetaExpansion.convDen θ (ThetaExpansion.natDigit θ y₂) N =
      ThetaExpansion.convDen θ w₂ N := by
    refine ThetaExpansion.convDen_congr θ fun i hi1 _ ↦ ?_
    dsimp only [y₂]
    rw [insertionMap_def]
    exact ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hw₂_ge hi1
  have hQ_seed_eq : ThetaExpansion.convDen θ (seedDigit θ N₀ y₂) (deletedIdx N₀ N) = Qx := by
    rw [deletedIdx_expandIdx]
    refine ThetaExpansion.convDen_congr θ fun j hj1 _ ↦ ?_
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, (Nat.sub_add_cancel hj1).symm⟩
    rw [seedDigit_succ]
    dsimp only [y₂]
    rw [insertionMap_def, ThetaExpansion.natDigit_evalSeq hθ0 hm0 hθm hw₂_ge (expandIdx_pos hj1)]
    dsimp only [w₂]
    rw [insertionDigits_of_not_inserted (expandIdx_pos hj1) (not_isInsertedIndex_expandIdx N₀ _),
      deletedIdx_expandIdx]
  have hQx_le_Qw : Qx ≤ ThetaExpansion.convDen θ w₂ N := by
    have hle := (hconv y₂ hy₂_mem N).1
    rwa [hQ_seed_eq, hQ_y₂_eq] at hle
  have hQx_sq_le : Qx ^ 2 ≤ ThetaExpansion.convDen θ w₂ N ^ 2 :=
    pow_le_pow_left₀ hQx_pos.le hQx_le_Qw 2
  calc |insertionMap θ N₀ α x₁ - insertionMap θ N₀ α x₂|
      ≤ θ / ThetaExpansion.convDen θ w₂ N ^ 2 := hy_upper
    _ ≤ θ / Qx ^ 2 := div_le_div_of_nonneg_left hθ0.le (by positivity) hQx_sq_le
    _ = C * (1 / ((1 + θ ^ 2) ^ 2 * θ * ((M : ℝ) + 1) ^ 2 * ((M : ℝ) + 2) * Qx ^ 2)) := by
        dsimp only [C]
        have hθ_ne : θ ≠ 0 := hθ0.ne'
        have hQx_ne : Qx ≠ 0 := hQx_pos.ne'
        field_simp
    _ ≤ C * |x₁ - x₂| := mul_le_mul_of_nonneg_left hx_lower hC_pos.le

/-- The digit-insertion map `insertionMap θ N₀ α` is Lipschitz continuous on the irrational
bounded-digit set `ThetaExpansion.boundedDigitsSet θ m M`. -/
theorem insertionMap_lipschitz_on_boundedDigitsSet {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {m M N₀ : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hA : ∀ k, N₀ ≤ k → CondA m M α k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x₁ ∈ ThetaExpansion.boundedDigitsSet θ m M,
        ∀ x₂ ∈ ThetaExpansion.boundedDigitsSet θ m M,
          |insertionMap θ N₀ α x₁ - insertionMap θ N₀ α x₂| ≤ C * |x₁ - x₂| := by
  obtain ⟨C, hC_pos, hC⟩ :=
    insertionMap_lipschitz_on_unrestrictedBoundedDigitsSet hθ0 hθ1 hm0 hθm hN₀ hA
  refine ⟨C, hC_pos, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  exact hC x₁ (ThetaExpansion.boundedDigitsSet_subset_unrestricted θ m M hx₁)
    x₂ (ThetaExpansion.boundedDigitsSet_subset_unrestricted θ m M hx₂)

/-! ### Dimension Preservation -/

/-- Intersecting `rawConstructedSubset θ m M N₀ α` with the irrational numbers preserves
Hausdorff dimension. -/
theorem dimH_constructedSubset_eq_raw (θ : ℝ) (m M N₀ : ℕ) (α : ℝ) :
    dimH (constructedSubset θ m M N₀ α) = dimH (rawConstructedSubset θ m M N₀ α) := by
  have hsub_le : constructedSubset θ m M N₀ α ⊆ rawConstructedSubset θ m M N₀ α := fun _ hx ↦
    (mem_constructedSubset_iff.mp hx).1
  refine le_antisymm (dimH_mono hsub_le) ?_
  have hsub_union : rawConstructedSubset θ m M N₀ α ⊆
      constructedSubset θ m M N₀ α ∪ Set.range ((↑) : ℚ → ℝ) := by
    intro x hx
    by_cases hirr : Irrational x
    · exact Or.inl (mem_constructedSubset_iff.mpr ⟨hx, hirr⟩)
    · rw [Irrational, not_not] at hirr
      exact Or.inr hirr
  have hq : dimH (Set.range ((↑) : ℚ → ℝ)) = 0 :=
    (Set.countable_range ((↑) : ℚ → ℝ)).dimH_zero
  calc dimH (rawConstructedSubset θ m M N₀ α)
      ≤ dimH (constructedSubset θ m M N₀ α ∪ Set.range ((↑) : ℚ → ℝ)) := dimH_mono hsub_union
    _ = max (dimH (constructedSubset θ m M N₀ α)) (dimH (Set.range ((↑) : ℚ → ℝ))) :=
        dimH_union _ _
    _ = dimH (constructedSubset θ m M N₀ α) := by simp [hq]

/-- Under threshold condition `CondA` from `N₀ ≥ 2`, `rawConstructedSubset θ m M N₀ α` and
`ThetaExpansion.boundedDigitsSet θ m M` have equal Hausdorff dimension. -/
theorem dimH_rawConstructedSubset_eq_boundedDigitsSet {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M N₀ : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hA : ∀ k, N₀ ≤ k → CondA m M α k) :
    dimH (rawConstructedSubset θ m M N₀ α) = dimH (ThetaExpansion.boundedDigitsSet θ m M) := by
  rw [ThetaExpansion.dimH_boundedDigitsSet_eq_unrestricted]
  set U := ThetaExpansion.unrestrictedBoundedDigitsSet θ m M
  set R := rawConstructedSubset θ m M N₀ α
  refine le_antisymm ?_ ?_
  · have hR_sub : R ⊆ insertionMap θ N₀ α '' U := fun y hy ↦
      ⟨seedMap θ N₀ y, seedMap_mem_unrestrictedBoundedDigitsSet hθ0 hm0 hθm hy,
        insertionMap_seedMap hθ0 hm0 hθm hy⟩
    obtain ⟨C, hC_pos, hC_lip⟩ :=
      insertionMap_lipschitz_on_unrestrictedBoundedDigitsSet hθ0 hθ1 hm0 hθm hN₀ hA
    have hholder := lem_holder hC_pos one_pos le_rfl (F := U) (f := insertionMap θ N₀ α)
      fun x₁ hx₁ x₂ hx₂ ↦ by simpa only [Real.rpow_one] using hC_lip x₁ hx₁ x₂ hx₂
    calc dimH R ≤ dimH (insertionMap θ N₀ α '' U) := dimH_mono hR_sub
      _ ≤ ENNReal.ofReal (1 / 1) * dimH U := hholder
      _ = dimH U := by simp
  · have hU_sub : U ⊆ seedMap θ N₀ '' R := fun x hx ↦
      ⟨insertionMap θ N₀ α x, insertionMap_mem_rawConstructedSubset hθ0 hm0 hθm hN₀ hA hx,
        seedMap_insertionMap hθ0 hm0 hθm hN₀ hA hx⟩
    have hα_pos : 0 < α := alpha_pos_of_condA hN₀ le_rfl (hA N₀ le_rfl)
    have hU_le_one : dimH U ≤ 1 := Dynamics.dimH_le_one U
    have hR_le_one : dimH R ≤ 1 := Dynamics.dimH_le_one R
    have hU_ne_top : dimH U ≠ ⊤ := (hU_le_one.trans_lt ENNReal.one_lt_top).ne
    have hR_ne_top : dimH R ≠ ⊤ := (hR_le_one.trans_lt ENNReal.one_lt_top).ne
    have htoReal_le : (dimH U).toReal ≤ (dimH R).toReal := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set ε : ℝ := min (1 / 2) (δ / 2)
      have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ)
      have hε_half : ε ≤ 1 / 2 := min_le_left _ _
      have hε_δ : ε ≤ δ / 2 := min_le_right _ _
      have h1ε_pos : 0 < 1 - ε := by linarith
      obtain ⟨c, hc_pos, hc_hol⟩ :=
        seedMap_holder_on_rawConstructedSubset hθ0 hθ1 hm0 hθm hN₀ hα_pos hε_pos
      have hdim_le : dimH U ≤ ENNReal.ofReal (1 / (1 - ε)) * dimH R :=
        (dimH_mono hU_sub).trans (lem_holder hc_pos h1ε_pos (by linarith) hc_hol)
      have hrhs_ne_top : ENNReal.ofReal (1 / (1 - ε)) * dimH R ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR_ne_top
      have hreal := ENNReal.toReal_mono hrhs_ne_top hdim_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
      have hinv_le : 1 / (1 - ε) ≤ 1 + δ := by
        rw [div_le_iff₀ h1ε_pos]
        nlinarith
      have hR_real_le_one : (dimH R).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hR_le_one
      have hR_real_nn : 0 ≤ (dimH R).toReal := ENNReal.toReal_nonneg
      nlinarith
    exact (ENNReal.toReal_le_toReal hU_ne_top hR_ne_top).mp htoReal_le

/-- Hausdorff dimension preservation between the constructed subset $E_{M,\theta}(\alpha)$ and the
irrational bounded-digit set $X_M$. -/
theorem lem_dimension_preservation {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m M N₀ : ℕ} (hm0 : 0 < m) (hθm : θ ^ 2 = 1 / (m : ℝ)) (hN₀ : 2 ≤ N₀)
    {α : ℝ} (hA : ∀ k, N₀ ≤ k → CondA m M α k) :
    dimH (constructedSubset θ m M N₀ α) = dimH (ThetaExpansion.boundedDigitsSet θ m M) := by
  rw [dimH_constructedSubset_eq_raw,
    dimH_rawConstructedSubset_eq_boundedDigitsSet hθ0 hθ1 hm0 hθm hN₀ hA]

/-! ### Main Theorem and Intended-Domain Non-Vacuity -/

private lemma one_le_of_forall_ofReal_lt {d : ENNReal}
    (h : ∀ r : ℝ, 0 < r → r < 1 → ENNReal.ofReal r ≤ d) : 1 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hd_ne_top : d ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
  set s : ℝ := d.toReal
  have hs_lt_one : s < 1 := by
    have h1 := (ENNReal.toReal_lt_toReal hd_ne_top ENNReal.one_ne_top).mpr hlt
    simpa [s] using h1
  set r : ℝ := max (1 / 2) ((s + 1) / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt_one : r < 1 := max_lt (by norm_num) (by linarith)
  have hsr : s < r := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hle := ENNReal.toReal_mono hd_ne_top (h r hr_pos hr_lt_one)
  rw [ENNReal.toReal_ofReal hr_pos.le] at hle
  linarith

/-- For every $\theta \in (0, 1)$ with $\theta^2 = 1 / m$ for a non-square positive integer $m$
and every $\alpha \ge 0$, the growth rate level set $E_\theta(\alpha)$ has Hausdorff dimension
`1`. -/
theorem thm_main {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {m : ℕ} (hm0 : 0 < m)
    (hm_nsq : ¬ IsSquare m) (hθm : θ ^ 2 = 1 / (m : ℝ)) {α : ℝ} (hα : 0 ≤ α) :
    dimH (levelSet θ α) = 1 := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · exact lem_alpha0 hθ0 hθ1 hm0 hm_nsq hθm
  · refine le_antisymm (Dynamics.dimH_le_one _) (one_le_of_forall_ofReal_lt fun r _ hr1 ↦ ?_)
    have hm2 : 2 ≤ m := ThetaExpansion.two_le_of_sq_eq_inv hθ0 hθ1 hθm
    have hm3 : (3 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ m + 1)
    have hlog_gt : 1 < Real.log ((m : ℝ) + 1) := by
      have hexp : Real.exp 1 < (m : ℝ) + 1 := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
      conv_lhs => rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((m : ℝ) + 1) / (1 - r))
    set M : ℕ := max K (2 * m + 2)
    have hmM : 2 * m + 1 < M := by omega
    have hKM : (K : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have hdiv1 : 2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) < 1 - r :=
      (div_lt_comm₀ (sub_pos.mpr hr1) (by positivity)).mp (by linarith)
    have hdiv2 : 2 * ((m : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((m : ℝ) + 1)) ≤
        2 * ((m : ℝ) + 1) / ((M : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_right (by positivity) hlog_gt.le)
    obtain ⟨N₀, hN₀, hcond⟩ := exists_technical_threshold hm0 M hα_pos
    calc ENNReal.ofReal r
        ≤ ENNReal.ofReal
            (1 - 2 * ((m : ℝ) + 1) / (((M : ℝ) + 1) * Real.log ((m : ℝ) + 1))) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ dimH (ThetaExpansion.boundedDigitsSet θ m M) :=
          (thm_jarnik_bounds hθ0 hθ1 hm0 hθm hmM).1
      _ = dimH (constructedSubset θ m M N₀ α) :=
          (lem_dimension_preservation hθ0 hθ1 hm0 hθm hN₀ (fun k hk ↦ (hcond k hk).1)).symm
      _ ≤ dimH (levelSet θ α) :=
          dimH_mono (lem_inclusion hθ0 hm0 hθm hN₀ hα_pos hcond)

/-- Every growth rate level set `levelSet θ α` (`α ≥ 0`) for valid $\theta$-expansion parameters
is uncountable. -/
theorem not_countable_levelSet {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {m : ℕ} (hm0 : 0 < m)
    (hm_nsq : ¬ IsSquare m) (hθm : θ ^ 2 = 1 / (m : ℝ)) {α : ℝ} (hα : 0 ≤ α) :
    ¬ (levelSet θ α).Countable := by
  intro hcnt
  have h0 : dimH (levelSet θ α) = 0 := hcnt.dimH_zero
  rw [thm_main hθ0 hθ1 hm0 hm_nsq hθm hα] at h0
  exact one_ne_zero h0

/-- Every growth rate level set `levelSet θ α` (`α ≥ 0`) for valid $\theta$-expansion parameters
is nonempty. -/
theorem levelSet_nonempty {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {m : ℕ} (hm0 : 0 < m)
    (hm_nsq : ¬ IsSquare m) (hθm : θ ^ 2 = 1 / (m : ℝ)) {α : ℝ} (hα : 0 ≤ α) :
    (levelSet θ α).Nonempty := by
  by_contra hemp
  exact not_countable_levelSet hθ0 hθ1 hm0 hm_nsq hθm hα
    (Set.not_nonempty_iff_eq_empty.mp hemp ▸ Set.countable_empty)

/-- Concrete non-vacuity witness for dimension preservation at $m = 2$, $M = 6$,
$\theta = 1 / \sqrt{2}$, and $\alpha = 1$, exhibiting a threshold $N_0 \ge 2$ where
`constructedSubset` is nonempty and has strictly positive Hausdorff dimension equal to that of
`boundedDigitsSet`. -/
theorem lem_dimension_preservation_nonvacuous_sqrt_two :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      dimH (constructedSubset (1 / Real.sqrt 2) 2 6 N₀ 1) =
        dimH (ThetaExpansion.boundedDigitsSet (1 / Real.sqrt 2) 2 6) ∧
      0 < dimH (constructedSubset (1 / Real.sqrt 2) 2 6 N₀ 1) ∧
      (constructedSubset (1 / Real.sqrt 2) 2 6 N₀ 1).Nonempty := by
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hθ0 : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have hθ1 : (1 / Real.sqrt 2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr hsqrt2_gt1
  have hθm : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / ((2 : ℕ) : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  obtain ⟨N₀, hN₀, hcond⟩ := exists_technical_threshold (m := 2) (by decide) 6 one_pos
  have hdim_eq := lem_dimension_preservation hθ0 hθ1 (by decide) hθm hN₀
    (fun k hk ↦ (hcond k hk).1)
  have hlog3_gt1 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hjarnik := (thm_jarnik_bounds hθ0 hθ1 (m := 2) (M := 6) (by decide) hθm (by decide)).1
  have hpos_real : 0 < 1 - 2 * (((2 : ℕ) : ℝ) + 1) / ((((6 : ℕ) : ℝ) + 1) *
      Real.log (((2 : ℕ) : ℝ) + 1)) := by
    norm_num
    rw [div_lt_one (by positivity)]
    linarith
  have hdim_pos : 0 < dimH (constructedSubset (1 / Real.sqrt 2) 2 6 N₀ 1) := by
    rw [hdim_eq]
    exact (ENNReal.ofReal_pos.mpr hpos_real).trans_le hjarnik
  have hne : (constructedSubset (1 / Real.sqrt 2) 2 6 N₀ 1).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, dimH_empty] at hdim_pos
    exact lt_irrefl 0 hdim_pos
  exact ⟨N₀, hN₀, hdim_eq, hdim_pos, hne⟩

/-- Concrete intended-domain joint non-vacuity check at $m = 2$, $\theta = 1 / \sqrt{2}$: all
standing hypotheses hold jointly and every growth rate level set `levelSet (1 / Real.sqrt 2) α`
(`α ≥ 0`) is nonempty with Hausdorff dimension `1`. -/
theorem thm_main_nonvacuous_sqrt_two :
    0 < (1 / Real.sqrt 2 : ℝ) ∧
    (1 / Real.sqrt 2 : ℝ) < 1 ∧
    0 < (2 : ℕ) ∧
    ¬ IsSquare (2 : ℕ) ∧
    (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / ((2 : ℕ) : ℝ) ∧
    Irrational (1 / Real.sqrt 2 : ℝ) ∧
    ∀ α : ℝ, 0 ≤ α →
      dimH (levelSet (1 / Real.sqrt 2) α) = 1 ∧
      (levelSet (1 / Real.sqrt 2) α).Nonempty := by
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hθ0 : 0 < (1 / Real.sqrt 2 : ℝ) := by positivity
  have hθ1 : (1 / Real.sqrt 2 : ℝ) < 1 := (div_lt_one (by positivity)).mpr hsqrt2_gt1
  have hm0 : 0 < (2 : ℕ) := by decide
  have hm_nsq : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨k, hk⟩
    have hk1 : k ≤ 1 := by nlinarith
    interval_cases k <;> omega
  have hθm : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / ((2 : ℕ) : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hθ_irr : Irrational (1 / Real.sqrt 2 : ℝ) :=
    ThetaExpansion.irrational_of_sq_eq_inv_not_isSquare hθ0 hm_nsq hθm
  exact ⟨hθ0, hθ1, hm0, hm_nsq, hθm, hθ_irr, fun α hα ↦
    ⟨thm_main hθ0 hθ1 hm0 hm_nsq hθm hα, levelSet_nonempty hθ0 hθ1 hm0 hm_nsq hθm hα⟩⟩

end Papers.arxiv_2604_00587

end
