module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ma\l{}gorzata Nowak-K\k{e}pczyk, "Stack
   Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras",
   arXiv:2605.01387 (v4), https://arxiv.org/abs/2605.01387v4. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2605_01387/README.md.
-/

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_01387.LoewyForm

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Algebra.Subalgebra.Centralizer

/-!
# Local Dimension Bounds, Laffey Profile, and Direct-Sum Globalization

Formalizes Laffey's signature bound, the numerical Laffey profile `L_3(n)`, degree `≤ 2` and
degree `3` local dimension bounds, the `n ≤ 13` and `L_3(14) = 13` threshold analysis, Laffey-type
asymptotics, and the `n ≤ 13` global bound for maximal commutative algebras with cube-zero Jacobson
radical, from Ma\l{}gorzata Nowak-K\k{e}pczyk's preprint
*Stack Constructions and Equality Cases for Laffey's Bound for Maximal Commutative Matrix Algebras*
(`arXiv:2605.01387v4`, `Stack_simplified.tex`, Section 2.4, lines 578--674).

## Main declarations

- `Subalgebra.boundF`, `Subalgebra.boundF_def`, `Subalgebra.boundF_three`,
  `Subalgebra.IsAdmissibleLoewySig`, `Subalgebra.isAdmissibleLoewySig_def`,
  `Subalgebra.isAdmissibleLoewySig_iff`, `Subalgebra.sigFreeBound`, `Subalgebra.sigFreeBound_def`,
  `Subalgebra.sigFreeBound_le`, `Subalgebra.le_sigFreeBound`,
  `Subalgebra.admissibleLoewySig_nonempty`, `Subalgebra.le_boundF_three_of_eq_one`,
  `Subalgebra.sigFreeBound_three_le_self`, `Subalgebra.le_boundF_three_of_lt`,
  `Subalgebra.sigFreeBound_three_fourteen`, `Subalgebra.unique_admissible_three_fourteen_lt`.
- `Subalgebra.laffeyExpr`, `Subalgebra.laffeyExpr_def`, `Subalgebra.laffeyExpr_eq_boundF`,
  `Subalgebra.laffeyExpr_eq_ceil`, `Subalgebra.laffeyExpr_eq_of_eq_one`,
  `Subalgebra.laffeyProfile`, `Subalgebra.laffeyProfile_def`, `Subalgebra.laffeyProfile_le`,
  `Subalgebra.le_laffeyProfile`, `Subalgebra.exists_attaining_laffeyProfile`,
  `Subalgebra.laffeyProfile_eq_self_of_le_thirteen`, `Subalgebra.laffeyProfile_fourteen`,
  `Subalgebra.laffeyProfile_eq_sigFreeBound_of_fourteen_le`.
- `Subalgebra.finrank_eq_one_add_mul_of_nilpotencyDegree_two`,
  `Subalgebra.finrank_ge_of_nilpotencyDegree_le_two_of_bijective`,
  `Subalgebra.finrank_ge_of_nilpotencyDegree_le_two`.
- `Subalgebra.strictlyLowerBlockSubmodule`, `Subalgebra.threeLayerAmbientSubmodule`,
  `Subalgebra.mem_threeLayerAmbientSubmodule_iff`, `Subalgebra.finrank_threeLayerAmbientSubmodule`,
  `Subalgebra.threeLayer_comm_socle`, `Subalgebra.threeLayer_comm_mem_socle`,
  `Subalgebra.centralizer_estimate_nil3_of_isInLoewyForm`,
  `Subalgebra.centralizer_estimate_nil3_of_isMaximalCommutative`,
  `Subalgebra.centralizer_estimate_nil3_of_bijective`, `Subalgebra.centralizer_estimate_nil3`,
  `Subalgebra.finrank_ge_boundF_of_nilpotencyDegree_three`,
  `Subalgebra.laffeyProfile_le_finrank_of_nilpotencyDegree_three_of_bijective`,
  `Subalgebra.laffeyProfile_le_finrank_of_nilpotencyDegree_three`,
  `Subalgebra.finrank_ge_of_nilpotencyDegree_three_of_sig_eq_one`,
  `Subalgebra.finrank_ge_local_nil3_bound`, `Subalgebra.first_courter_case_bounds`,
  `Subalgebra.finrank_ge_min_sigFreeBound_three`.
- `Subalgebra.laffey_constant_lt_three`, `Subalgebra.three_mul_rpow_le_quadratic_add`,
  `Subalgebra.saving_superadditive`,
  `Subalgebra.jacobson_pow_eq_bot_iff_forall_nilpotencyDegree_le`,
  `Subalgebra.finrank_ge_of_blockDiag_local`,
  `Subalgebra.finrank_ge_of_isMaximalCommutative_of_jacobson_cube_eq_bot`.

## Source correspondence

Corresponds to `Stack_simplified.tex` (`arXiv:2605.01387v4`,
Section 2.4, lines 578--674):
- Lines 584--620:
  `Subalgebra.centralizer_estimate_nil3`,
  `Subalgebra.finrank_ge_boundF_of_nilpotencyDegree_three`, `Subalgebra.laffeyExpr_eq_ceil`.
- Lines 622--642: `Subalgebra.laffeyExpr`, `Subalgebra.laffeyProfile`,
  `Subalgebra.laffeyProfile_le_finrank_of_nilpotencyDegree_three_of_bijective`,
  `Subalgebra.laffeyProfile_le_finrank_of_nilpotencyDegree_three`.
- Lines 644--654: `Subalgebra.laffeyExpr_eq_of_eq_one`,
  `Subalgebra.finrank_ge_of_nilpotencyDegree_three_of_sig_eq_one`.
- Lines 656--666: `Subalgebra.laffeyProfile_eq_self_of_le_thirteen`,
  `Subalgebra.laffeyProfile_fourteen`, `Subalgebra.laffeyProfile_eq_sigFreeBound_of_fourteen_le`,
  `Subalgebra.unique_admissible_three_fourteen_lt`, `Subalgebra.first_courter_case_bounds`,
  `Subalgebra.finrank_ge_of_isMaximalCommutative_of_jacobson_cube_eq_bot`.
-/

@[expose] public section

namespace Papers.arxiv_2605_01387

open _root_.Subalgebra _root_.Matrix _root_.IsLocalRing
open scoped Matrix

namespace Subalgebra

/-! ### 1. Combinatorial Bounds and Admissible Loewy Signatures -/

section CombinatorialBounds

/-- The combinatorial local lower-bound expression
$1 + n_1 n_r + \lceil (S(n_1 + n_r) + P) / (n_1 n_r + 1) \rceil$ for `sig : Fin r → ℕ`, where
$S = \sum_{1 \le i < r - 1} n_i$ and $P = \sum_{1 \le i < j < r - 1} n_i n_j$. -/
def boundF {r : ℕ} (sig : Fin r → ℕ) : ℕ :=
  let S : ℕ := ∑ i : Fin r, if 1 ≤ i.1 ∧ i.1 + 1 < r then sig i else 0
  let P : ℕ := ∑ i : Fin r, ∑ j : Fin r,
    if 1 ≤ i.1 ∧ i.1 < j.1 ∧ j.1 + 1 < r then sig i * sig j else 0
  let n₁ : ℕ := if h : 0 < r then sig ⟨0, h⟩ else 0
  let nᵣ : ℕ := if h : 0 < r then sig ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ else 0
  1 + n₁ * nᵣ + (S * (n₁ + nᵣ) + P + n₁ * nᵣ) / (n₁ * nᵣ + 1)

theorem boundF_def {r : ℕ} (sig : Fin r → ℕ) :
    boundF sig =
      let S : ℕ := ∑ i : Fin r, if 1 ≤ i.1 ∧ i.1 + 1 < r then sig i else 0
      let P : ℕ := ∑ i : Fin r, ∑ j : Fin r,
        if 1 ≤ i.1 ∧ i.1 < j.1 ∧ j.1 + 1 < r then sig i * sig j else 0
      let n₁ : ℕ := if h : 0 < r then sig ⟨0, h⟩ else 0
      let nᵣ : ℕ := if h : 0 < r then sig ⟨r - 1, Nat.sub_lt h Nat.one_pos⟩ else 0
      1 + n₁ * nᵣ + (S * (n₁ + nᵣ) + P + n₁ * nᵣ) / (n₁ * nᵣ + 1) := rfl

@[simp]
theorem boundF_three (a b c : ℕ) :
    boundF ![a, b, c] = 1 + a * c + (b * (a + c) + a * c) / (a * c + 1) := by
  simp [boundF_def, Fin.sum_univ_three]

/-- Admissibility of a Loewy signature `sig : Fin r → ℕ` for total size `n`: positive entries
summing to `n`, with both outer blocks `sig 0` and `sig (r - 1)` at least `2` when `0 < r`. -/
def IsAdmissibleLoewySig {r : ℕ} (n : ℕ) (sig : Fin r → ℕ) : Prop :=
  (∑ i, sig i = n) ∧ (∀ i, 1 ≤ sig i) ∧ (∀ hr : 0 < r, 2 ≤ sig ⟨0, hr⟩) ∧
    (∀ hr : 0 < r, 2 ≤ sig ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)

theorem isAdmissibleLoewySig_def {r : ℕ} (n : ℕ) (sig : Fin r → ℕ) :
    IsAdmissibleLoewySig n sig =
      ((∑ i, sig i = n) ∧ (∀ i, 1 ≤ sig i) ∧ (∀ hr : 0 < r, 2 ≤ sig ⟨0, hr⟩) ∧
        (∀ hr : 0 < r, 2 ≤ sig ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩)) := rfl

@[simp, grind =]
theorem isAdmissibleLoewySig_iff {r : ℕ} (n : ℕ) (sig : Fin r → ℕ) :
    IsAdmissibleLoewySig n sig ↔
      (∑ i, sig i = n) ∧ (∀ i, 1 ≤ sig i) ∧ (∀ hr : 0 < r, 2 ≤ sig ⟨0, hr⟩) ∧
        (∀ hr : 0 < r, 2 ≤ sig ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) := Iff.rfl

/-- The signature-free combinatorial lower bound $D_r(n) = \min \{ F_r(\sigma) \mid \sigma \}$
over admissible signatures `sig : Fin r → ℕ` of sum `n`. -/
noncomputable def sigFreeBound (r n : ℕ) : ℕ :=
  sInf (boundF '' { sig : Fin r → ℕ | IsAdmissibleLoewySig n sig })

theorem sigFreeBound_def (r n : ℕ) :
    sigFreeBound r n = sInf (boundF '' { sig : Fin r → ℕ | IsAdmissibleLoewySig n sig }) := rfl

/-- Any admissible signature `sig` of sum `n` gives an upper bound `sigFreeBound r n ≤ boundF sig`.
-/
theorem sigFreeBound_le {r n : ℕ} {sig : Fin r → ℕ} (hsig : IsAdmissibleLoewySig n sig) :
    sigFreeBound r n ≤ boundF sig :=
  Nat.sInf_le ⟨sig, hsig, rfl⟩

/-- When admissible signatures of sum `n` exist and every one satisfies `m ≤ boundF sig`,
`m ≤ sigFreeBound r n`. -/
theorem le_sigFreeBound {r n m : ℕ}
    (hne : { sig : Fin r → ℕ | IsAdmissibleLoewySig n sig }.Nonempty)
    (h : ∀ sig : Fin r → ℕ, IsAdmissibleLoewySig n sig → m ≤ boundF sig) :
    m ≤ sigFreeBound r n :=
  le_csInf (hne.image boundF) (by rintro _ ⟨sig, hsig, rfl⟩; exact h sig hsig)

/-- Whenever `2 ≤ r` and `r + 2 ≤ n`, the set of admissible Loewy signatures of length `r` and
sum `n` is nonempty. -/
theorem admissibleLoewySig_nonempty {r n : ℕ} (hr : 2 ≤ r) (hn : r + 2 ≤ n) :
    { sig : Fin r → ℕ | IsAdmissibleLoewySig n sig }.Nonempty := by
  let sig : Fin r → ℕ :=
    fun i ↦ if i.1 = 0 then 2 + (n - (r + 2)) else if i.1 + 1 = r then 2 else 1
  have hsum : ∑ i : Fin r, sig i = n := by
    have hsplit : ∑ i : Fin r, sig i = ∑ i : Fin r,
        (1 + (if i.1 = 0 then 1 + (n - (r + 2)) else 0) + (if i.1 + 1 = r then 1 else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [sig]; split_ifs <;> omega
    have h0_eq : ∑ i : Fin r, (if i.1 = 0 then 1 + (n - (r + 2)) else 0) = 1 + (n - (r + 2)) := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩] <;> simp [Fin.ext_iff]
    have h1_eq : ∑ i : Fin r, (if i.1 + 1 = r then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨r - 1, by omega⟩]
      · simp [show r - 1 + 1 = r by omega]
      · intro j _ hj; simp [show j.1 + 1 ≠ r from fun h ↦ hj (Fin.ext (by dsimp only; omega))]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, h0_eq, h1_eq]; omega
  refine ⟨sig, hsum, fun i ↦ by dsimp only [sig]; split_ifs <;> omega,
    fun _ ↦ by dsimp only [sig]; simp,
    fun _ ↦ by dsimp only [sig]; simp [show r - 1 ≠ 0 by omega, show r - 1 + 1 = r by omega]⟩

private lemma ceil_div_le_iff {x m k : ℕ} : (x + m) / (m + 1) ≤ k ↔ x ≤ k * (m + 1) := by
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos m), Nat.succ_eq_add_one, add_tsub_cancel_right,
    mul_comm k (m + 1)]; omega

private lemma le_ceil_div_iff {x m k : ℕ} (hk : 1 ≤ k) :
    k ≤ (x + m) / (m + 1) ↔ (k - 1) * (m + 1) < x := by
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos m), Nat.succ_eq_add_one]
  have hmul : (k - 1) * (m + 1) + (m + 1) = k * (m + 1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  rw [← hmul]; omega

private lemma sum_lt_mul_ge_of_finset {α : Type*} [LinearOrder α] (M : Finset α)
    (sig : α → ℕ) (h1 : ∀ i ∈ M, 1 ≤ sig i) :
    M.card * (M.card - 1) / 2 + (M.card - 1) * (∑ i ∈ M, sig i - M.card) ≤
      ∑ i ∈ M, ∑ j ∈ M, if i < j then sig i * sig j else 0 := by
  induction M using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
      have hm_notin : m ∉ s := fun h ↦ lt_irrefl m (hm m h)
      have hs1 : ∀ i ∈ s, 1 ≤ sig i := fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
      have ih' := ih hs1
      have hm_ge : 1 ≤ sig m := h1 m (Finset.mem_insert_self m s)
      have hcard_s : s.card ≤ ∑ i ∈ s, sig i := by
        simpa using Finset.sum_le_sum hs1
      have hsplit : ∑ i ∈ insert m s, ∑ j ∈ insert m s, (if i < j then sig i * sig j else 0) =
          (∑ i ∈ s, ∑ j ∈ s, if i < j then sig i * sig j else 0) + ∑ i ∈ s, sig i * sig m := by
        rw [Finset.sum_insert hm_notin]
        have hm0 : (∑ j ∈ insert m s, if m < j then sig m * sig j else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rcases Finset.mem_insert.mp hj with rfl | hjs <;> [simp; simp [(hm j hjs).le]]
        have hrow : ∀ i ∈ s, (∑ j ∈ insert m s, if i < j then sig i * sig j else 0) =
            sig i * sig m + ∑ j ∈ s, if i < j then sig i * sig j else 0 := fun i hi ↦ by
          rw [Finset.sum_insert hm_notin]; simp [hm i hi]
        rw [hm0, zero_add, Finset.sum_congr rfl hrow, Finset.sum_add_distrib, add_comm]
      have hcross : s.card + (∑ i ∈ s, sig i - s.card) + s.card * (sig m - 1) ≤
          ∑ i ∈ s, sig i * sig m := by
        have hpt : ∀ i ∈ s, 1 + (sig i - 1) + (sig m - 1) ≤ sig i * sig m := fun i hi ↦ by
          have hi1 := hs1 i hi; zify [hi1, hm_ge]; nlinarith
        have heq : s.card + (∑ i ∈ s, sig i - s.card) + s.card * (sig m - 1) =
            ∑ i ∈ s, (1 + (sig i - 1) + (sig m - 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            mul_one, Finset.sum_const, smul_eq_mul]
          have ha : ∑ i ∈ s, ((sig i - 1) + 1) = ∑ i ∈ s, sig i :=
            Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hs1 i hi)
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at ha; omega
        rw [heq]; exact Finset.sum_le_sum hpt
      have htri : s.card * (s.card - 1) / 2 + s.card = (s.card + 1) * s.card / 2 := by
        have hq : s.card * (s.card - 1) + 2 * s.card = (s.card + 1) * s.card := by
          rcases Nat.eq_zero_or_pos s.card with h0 | hpos <;> [simp [h0]; (zify [hpos]; ring)]
        omega
      have hlin : (s.card - 1) * (∑ i ∈ s, sig i - s.card) + (∑ i ∈ s, sig i - s.card) +
          s.card * (sig m - 1) = s.card * (sig m + ∑ i ∈ s, sig i - (s.card + 1)) := by
        rcases Nat.eq_zero_or_pos s.card with h0 | hpos <;> [simp [Finset.card_eq_zero.mp h0];
          (zify [hpos, hcard_s, hm_ge, show s.card + 1 ≤ sig m + ∑ i ∈ s, sig i by omega]; ring)]
      rw [hsplit, Finset.card_insert_of_notMem hm_notin, Finset.sum_insert hm_notin]
      simp only [Nat.add_sub_cancel]; omega

private lemma middle_sum_and_prod_bounds {r n : ℕ} {sig : Fin r → ℕ}
    (hr : 2 ≤ r) (hsig : IsAdmissibleLoewySig n sig) :
    let a := sig ⟨0, by omega⟩
    let b := sig ⟨r - 1, by omega⟩
    let S := ∑ i : Fin r, if 1 ≤ i.1 ∧ i.1 + 1 < r then sig i else 0
    let P := ∑ i : Fin r, ∑ j : Fin r,
      if 1 ≤ i.1 ∧ i.1 < j.1 ∧ j.1 + 1 < r then sig i * sig j else 0
    a + b + S = n ∧ r - 2 ≤ S ∧
      (r - 2) * (r - 3) / 2 + (r - 3) * (S - (r - 2)) ≤ P := by
  intro a b S P
  let M : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ 1 ≤ i.1 ∧ i.1 + 1 < r)
  have hM_card : M.card = r - 2 := by
    have himg : M = Finset.image (fun t : Fin (r - 2) ↦ ⟨t.1 + 1, by omega⟩) Finset.univ := by
      ext i; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by dsimp only; omega)⟩, ?_⟩
      rintro ⟨t, rfl⟩; have htl := t.isLt; exact ⟨by dsimp; omega, by dsimp; omega⟩
    rw [himg, Finset.card_image_of_injective _ fun x y hxy ↦
      Fin.ext (by have := congrArg Fin.val hxy; dsimp only at this; omega), Finset.card_fin]
  have hS_eq : S = ∑ i ∈ M, sig i := by dsimp only [S, M]; rw [← Finset.sum_filter]
  have hsum_split : a + b + S = n := by
    rw [← hsig.1, hS_eq]
    have hcov : insert ⟨0, by omega⟩ (insert ⟨r - 1, by omega⟩ M) = Finset.univ := by
      ext i; simp only [Finset.mem_insert, M, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, iff_true]; omega
    have hnot0 : (⟨0, by omega⟩ : Fin r) ∉ insert (⟨r - 1, by omega⟩ : Fin r) M := by
      simp [M, Fin.ext_iff]; omega
    have hnot1 : (⟨r - 1, by omega⟩ : Fin r) ∉ M := by
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_and]; omega
    rw [← hcov, Finset.sum_insert hnot0, Finset.sum_insert hnot1]; dsimp only [a, b]; omega
  have hS_lb : r - 2 ≤ S := by
    rw [hS_eq, ← hM_card]
    calc M.card = ∑ _ ∈ M, 1 := by simp
      _ ≤ ∑ i ∈ M, sig i := Finset.sum_le_sum fun i _ ↦ hsig.2.1 i
  have hP_eq : P = ∑ i ∈ M, ∑ j ∈ M, if i < j then sig i * sig j else 0 := by
    dsimp only [P, M]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.lt_def]
      by_cases hj : 1 ≤ j.1 ∧ j.1 + 1 < r <;> by_cases hij : i.1 < j.1
      · simp [hi.1, hij, hj.1, hj.2]
      · simp [hij]
      · simp only [hj, ↓reduceIte, ite_eq_right_iff]; intro h; exact absurd ⟨by omega, h.2.2⟩ hj
      · simp [hj, hij]
    · exact Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with h <;> [exact False.elim (hi ⟨h.1, by omega⟩); rfl]
  have hP_lb := sum_lt_mul_ge_of_finset M sig fun i _ ↦ hsig.2.1 i
  rw [hM_card, ← hS_eq, ← hP_eq] at hP_lb
  exact ⟨hsum_split, hS_lb, hP_lb⟩

/-- For `r = 3`, if `a = 1` or `c = 1` then `a + b + c ≤ boundF ![a, b, c]`. -/
theorem le_boundF_three_of_eq_one {a b c : ℕ} (h : a = 1 ∨ c = 1) :
    a + b + c ≤ boundF ![a, b, c] := by
  rw [boundF_three]
  rcases h with rfl | rfl
  · have hdiv : b ≤ (b * (1 + c) + 1 * c) / (1 * c + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]; nlinarith
    omega
  · have hdiv : b ≤ (b * (a + 1) + a * 1) / (a * 1 + 1) := by
      rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]; nlinarith
    omega

/-- For `n ≥ 13`, `boundF ![2, n - 4, 2] ≤ n`, hence `sigFreeBound 3 n ≤ n`. -/
theorem sigFreeBound_three_le_self {n : ℕ} (hn : 13 ≤ n) : sigFreeBound 3 n ≤ n := by
  have hadm : IsAdmissibleLoewySig n ![2, n - 4, 2] :=
    ⟨by simp [Fin.sum_univ_three]; omega, fun i ↦ by fin_cases i <;> dsimp <;> omega,
      fun _ ↦ by simp, fun _ ↦ by simp⟩
  refine (sigFreeBound_le hadm).trans ?_
  rw [boundF_three]
  have hdiv : ((n - 4) * (2 + 2) + 2 * 2) / (2 * 2 + 1) ≤ n - 5 := by
    rw [ceil_div_le_iff]; omega
  omega

end CombinatorialBounds

/-! ### 2. Degree-`3` Thresholds and the Numerical Laffey Profile -/

section Thresholds

private lemma linear_endpoint_ineq {r N m n a b P₀ : ℤ}
    (hr : 3 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn_lb : a + b + r - 2 ≤ n) (hn_ub : n ≤ N)
    (hm_le_n : m ≤ n) (hm_ub : m ≤ N - 1)
    (hmin : (a + b + r - 2 - 2 - a * b) * (a * b + 1) < (r - 2) * (a + b) + P₀)
    (hmax : (N - 1 - 2 - a * b) * (a * b + 1) <
      (N - 1 - a - b) * (a + b) + P₀ + (r - 3) * (N - 1 - a - b - (r - 2))) :
    (m - 2 - a * b) * (a * b + 1) <
      (n - a - b) * (a + b) + P₀ + (r - 3) * (n - a - b - (r - 2)) := by
  let lhs : ℤ → ℤ := fun t ↦ (t - 2 - a * b) * (a * b + 1)
  let rhs : ℤ → ℤ := fun t ↦ (t - a - b) * (a + b) + P₀ + (r - 3) * (t - a - b - (r - 2))
  change lhs m < rhs n
  have hab_nn : 0 ≤ a * b + 1 := by nlinarith
  have hL_mono : lhs m ≤ lhs (N - 1) := mul_le_mul_of_nonneg_right (by omega) hab_nn
  by_cases hn_le : n ≤ N - 1
  · have hmn : lhs m ≤ lhs n := mul_le_mul_of_nonneg_right (by omega) hab_nn
    rcases le_total (a * b + 1) (a + b + r - 3) with hc | hc
    · have hdiff : rhs n - lhs n - (rhs (a + b + r - 2) - lhs (a + b + r - 2)) =
          (n - (a + b + r - 2)) * (a + b + r - 3 - (a * b + 1)) := by dsimp only [lhs, rhs]; ring
      have hprod : 0 ≤ (n - (a + b + r - 2)) * (a + b + r - 3 - (a * b + 1)) :=
        mul_nonneg (by omega) (by omega)
      dsimp only [lhs, rhs] at *; linarith
    · have hdiff : rhs n - lhs n - (rhs (N - 1) - lhs (N - 1)) =
          (N - 1 - n) * ((a * b + 1) - (a + b + r - 3)) := by dsimp only [lhs, rhs]; ring
      have hprod : 0 ≤ (N - 1 - n) * ((a * b + 1) - (a + b + r - 3)) :=
        mul_nonneg (by omega) (by omega)
      dsimp only [lhs, rhs] at *; linarith
  · have hn_eq : n = N := by omega
    have hr_ub : rhs (N - 1) ≤ rhs N := by
      have : 0 ≤ a + b + r - 3 := by omega
      dsimp only [rhs]; nlinarith
    rw [hn_eq]; exact lt_of_le_of_lt hL_mono (lt_of_lt_of_le hmax hr_ub)

private lemma threshold_core_aux {r N m n : ℕ} {sig : Fin r → ℕ}
    (hr : 3 ≤ r) (hsig : IsAdmissibleLoewySig n sig) (hm_le_n : m ≤ n) (hm_lt : m ≤ N - 1)
    (hn_ub : n ≤ N)
    (hmin : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b →
      ((a : ℤ) + b + r - 2 - 2 - a * b) * (a * b + 1) <
        (r - 2) * (a + b) + ((r - 2) * (r - 3) / 2 : ℕ))
    (hmax : ∀ a b : ℕ, 2 ≤ a → a ≤ b → a * b ≤ N - 3 →
      ((N - 1 : ℤ) - 2 - (a : ℤ) * b) * ((a : ℤ) * b + 1) <
        ((N - 1 : ℤ) - a - b) * (a + b) + ((r - 2) * (r - 3) / 2 : ℕ) +
          ((r : ℤ) - 3) * ((N - 1 : ℤ) - a - b - (r - 2))) :
    m ≤ boundF sig := by
  let a := sig ⟨0, by omega⟩
  let b := sig ⟨r - 1, by omega⟩
  let S := ∑ i : Fin r, if 1 ≤ i.1 ∧ i.1 + 1 < r then sig i else 0
  let P := ∑ i : Fin r, ∑ j : Fin r,
    if 1 ≤ i.1 ∧ i.1 < j.1 ∧ j.1 + 1 < r then sig i * sig j else 0
  obtain ⟨hsum, hS_lb, hP_lb⟩ := middle_sum_and_prod_bounds (by omega) hsig
  have hr_pos : 0 < r := by omega
  have hbf : boundF sig = 1 + a * b + (S * (a + b) + P + a * b) / (a * b + 1) := by
    rw [boundF_def]; simp only [hr_pos, ↓reduceDIte]; rfl
  rw [hbf]
  by_cases hm_small : m ≤ 1 + a * b
  · exact hm_small.trans (Nat.le_add_right _ _)
  · have hm_ge : 2 + a * b ≤ m := by omega
    have ha := hsig.2.2.1 hr_pos; have hb := hsig.2.2.2 hr_pos
    have hmax_sym : ((N - 1 : ℤ) - 2 - (a : ℤ) * b) * ((a : ℤ) * b + 1) <
        ((N - 1 : ℤ) - a - b) * (a + b) + ((r - 2) * (r - 3) / 2 : ℕ) +
          ((r : ℤ) - 3) * ((N - 1 : ℤ) - a - b - (r - 2)) := by
      rcases le_total a b with hab | hba
      · exact hmax a b ha hab (by omega)
      · have hsym := hmax b a hb hba (by rw [mul_comm]; omega)
        linarith [mul_comm (a : ℤ) b, add_comm (a : ℤ) b]
    have hlt_z := linear_endpoint_ineq (r := r) (N := N) (m := m) (n := n) (a := a) (b := b)
      (P₀ := ((r - 2) * (r - 3) / 2 : ℕ)) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (hmin a b ha hb) hmax_sym
    have h_cast : (((m - (1 + a * b) - 1) * (a * b + 1) : ℕ) : ℤ) <
        ((S * (a + b) + (r - 2) * (r - 3) / 2 + (r - 3) * (S - (r - 2)) : ℕ) : ℤ) := by
      have h1 : ((m - (1 + a * b) - 1 : ℕ) : ℤ) = (m : ℤ) - 2 - a * b := by omega
      have h2 : (S : ℤ) = (n : ℤ) - a - b := by omega
      have h3 : ((S - (r - 2) : ℕ) : ℤ) = (n : ℤ) - a - b - (r - 2) := by omega
      have h4 : ((r - 3 : ℕ) : ℤ) = (r : ℤ) - 3 := by omega
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        h1, h2, h3, h4, Nat.cast_add, Nat.cast_one]
      exact hlt_z
    have hlt : (m - (1 + a * b) - 1) * (a * b + 1) <
        S * (a + b) + (r - 2) * (r - 3) / 2 + (r - 3) * (S - (r - 2)) :=
      Int.ofNat_lt.mp h_cast
    have hP_lb' : (r - 2) * (r - 3) / 2 + (r - 3) * (S - (r - 2)) ≤ P := hP_lb
    have hdiv : m - (1 + a * b) ≤ (S * (a + b) + P + a * b) / (a * b + 1) :=
      (le_ceil_div_iff (by omega : 1 ≤ m - (1 + a * b))).mpr (lt_of_lt_of_le hlt (by omega))
    omega

private lemma threshold_three_core {m n : ℕ} {sig : Fin 3 → ℕ}
    (hsig : IsAdmissibleLoewySig n sig) (hm_le_n : m ≤ n) (hm_lt : m ≤ 13) (hn_ub : n ≤ 14) :
    m ≤ boundF sig := by
  refine threshold_core_aux (by omega) hsig hm_le_n hm_lt hn_ub (fun a b ha hb ↦ ?_)
    (fun a b ha hab hprod ↦ ?_)
  · zify at ha hb
    have : ((a : ℤ) + b + 3 - 2 - 2 - a * b) * (a * b + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    norm_num; nlinarith
  · have ha_ub : a ≤ 3 := by have : a * a ≤ a * b := Nat.mul_le_mul_left a hab; nlinarith
    have hb_z : (2 : ℤ) ≤ b := by exact_mod_cast le_trans ha hab
    norm_num; interval_cases a <;> norm_num <;>
      nlinarith [sq_nonneg (6 * (b : ℤ) - 11), sq_nonneg (16 * (b : ℤ) - 23)]

/-- For `r = 3` and `n < 14`, every admissible Loewy signature satisfies `n ≤ boundF sig`. -/
theorem le_boundF_three_of_lt {n : ℕ} (hn : n < 14) (sig : Fin 3 → ℕ)
    (hsig : IsAdmissibleLoewySig n sig) : n ≤ boundF sig :=
  threshold_three_core hsig le_rfl (by omega) (by omega)

/-- For `r = 3` and `n = 14`, `sigFreeBound 3 14 = 13`. -/
theorem sigFreeBound_three_fourteen : sigFreeBound 3 14 = 13 := by
  have hadm : IsAdmissibleLoewySig 14 ![2, 10, 2] :=
    ⟨by simp [Fin.sum_univ_three], by decide, by decide, by decide⟩
  have hub : sigFreeBound 3 14 ≤ 13 := (sigFreeBound_le hadm).trans (by simp [boundF_three])
  have hlb : 13 ≤ sigFreeBound 3 14 :=
    le_sigFreeBound (admissibleLoewySig_nonempty (by omega) (by omega)) fun sig hsig ↦
      threshold_three_core hsig (by omega) le_rfl le_rfl
  omega

/-- At `r = 3` and `n = 14`, `![2, 10, 2]` is the unique admissible Loewy signature with
`boundF sig < 14`, and it attains `boundF ![2, 10, 2] = 13`. -/
theorem unique_admissible_three_fourteen_lt (sig : Fin 3 → ℕ)
    (hsig : IsAdmissibleLoewySig 14 sig) :
    boundF sig < 14 ↔ sig = ![2, 10, 2] := by
  constructor
  · intro hlt
    have heq : sig = ![sig 0, sig 1, sig 2] := by ext i; fin_cases i <;> rfl
    generalize ha_eq : sig 0 = a at *; generalize hb_eq : sig 1 = b at *
    generalize hc_eq : sig 2 = c at *
    rw [heq, boundF_three] at hlt
    have hsum : a + b + c = 14 := by
      have hs := hsig.1; rw [Fin.sum_univ_three, ha_eq, hb_eq, hc_eq] at hs; exact hs
    have h0 : 2 ≤ a := ha_eq ▸ hsig.2.2.1 (by omega)
    have h1 : 1 ≤ b := hb_eq ▸ hsig.2.1 1
    have h2 : 2 ≤ c := hc_eq ▸ hsig.2.2.2 (by omega)
    have hprod : a * c ≤ 12 := Nat.le_of_lt_succ (by
      linarith [Nat.zero_le ((b * (a + c) + a * c) / (a * c + 1))])
    have ha_ub : a ≤ 6 := by nlinarith
    have hc_ub : c ≤ 6 := by nlinarith
    have hrem : (b * (a + c) + a * c) / (a * c + 1) ≤ 12 - a * c := by omega
    rw [ceil_div_le_iff] at hrem
    have ha : a = 2 := by interval_cases a <;> interval_cases c <;> omega
    have hc : c = 2 := by subst ha; interval_cases c <;> omega
    have hb : b = 10 := by omega
    rw [heq, ha, hb, hc]
  · rintro rfl; simp [boundF_three]

/-- Laffey's three-layer signature bound expression
$1 + ac + \lceil b(a + c) / (ac + 1) \rceil$ for a Loewy signature `(a, b, c)`. -/
def laffeyExpr (a b c : ℕ) : ℕ :=
  1 + a * c + (b * (a + c) + a * c) / (a * c + 1)

theorem laffeyExpr_def (a b c : ℕ) :
    laffeyExpr a b c = 1 + a * c + (b * (a + c) + a * c) / (a * c + 1) := rfl

/-- `laffeyExpr a b c` agrees with the three-layer combinatorial bound `boundF ![a, b, c]`. -/
theorem laffeyExpr_eq_boundF (a b c : ℕ) : laffeyExpr a b c = boundF ![a, b, c] := by
  rw [laffeyExpr_def, boundF_three]

/-- Ceiling form of Laffey's signature bound expression:
`laffeyExpr a b c = 1 + a * c + ⌈b * (a + c) / (a * c + 1)⌉₊`. -/
theorem laffeyExpr_eq_ceil (a b c : ℕ) :
    laffeyExpr a b c = 1 + a * c + Nat.ceil ((b * (a + c) : ℚ) / (a * c + 1)) := by
  rw [laffeyExpr_def]
  congr 1
  have hpos : (0 : ℚ) < (a : ℚ) * c + 1 := by positivity
  have hiff : ∀ k : ℕ, (b * (a + c) + a * c) / (a * c + 1) ≤ k ↔
      Nat.ceil ((b * (a + c) : ℚ) / (a * c + 1)) ≤ k := fun k ↦ by
    rw [ceil_div_le_iff, Nat.ceil_le, div_le_iff₀ hpos]
    constructor <;> intro h <;> exact_mod_cast h
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- If either outer layer equals `1`, Laffey's signature bound equals `a + b + c`. -/
theorem laffeyExpr_eq_of_eq_one {a b c : ℕ} (h : a = 1 ∨ c = 1) :
    laffeyExpr a b c = a + b + c := by
  rw [laffeyExpr_def]
  rcases h with rfl | rfl
  · have hdiv : (b * (1 + c) + 1 * c) / (1 * c + 1) = b := by
      have h1 : b * (1 + c) + 1 * c = c + b * (c + 1) := by ring
      rw [h1, one_mul, Nat.add_mul_div_right _ _ (Nat.succ_pos c),
        Nat.div_eq_of_lt (Nat.lt_succ_self c), zero_add]
    omega
  · have hdiv : (b * (a + 1) + a * 1) / (a * 1 + 1) = b := by
      have h1 : b * (a + 1) + a * 1 = a + b * (a + 1) := by ring
      rw [h1, mul_one, Nat.add_mul_div_right _ _ (Nat.succ_pos a),
        Nat.div_eq_of_lt (Nat.lt_succ_self a), zero_add]
    omega

/-- The numerical Laffey profile $L_3(n) = \min \{ \mathrm{laffeyExpr}(a, b, c) \mid a + b + c = n,
a, b, c \ge 1 \}$ over all positive three-part numerical signatures of `n`. -/
noncomputable def laffeyProfile (n : ℕ) : ℕ :=
  sInf { m | ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = n ∧ m = laffeyExpr a b c }

theorem laffeyProfile_def (n : ℕ) :
    laffeyProfile n =
      sInf { m | ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = n ∧ m = laffeyExpr a b c } :=
  rfl

/-- Any positive three-part signature `(a, b, c)` summing to `n` bounds `laffeyProfile n` above. -/
theorem laffeyProfile_le {n a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hsum : a + b + c = n) : laffeyProfile n ≤ laffeyExpr a b c :=
  Nat.sInf_le ⟨a, b, c, ha, hb, hc, hsum, rfl⟩

/-- If `3 ≤ n` and `m ≤ laffeyExpr a b c` for every positive triple `(a, b, c)` summing to `n`,
then `m ≤ laffeyProfile n`. -/
theorem le_laffeyProfile {n m : ℕ} (hn : 3 ≤ n)
    (h : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = n → m ≤ laffeyExpr a b c) :
    m ≤ laffeyProfile n := by
  refine le_csInf
    ⟨laffeyExpr 1 (n - 2) 1, 1, n - 2, 1, le_rfl, by omega, le_rfl, by omega, rfl⟩ ?_
  rintro _ ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
  exact h a b c ha hb hc hsum

/-- For every `n ≥ 3`, there exists a positive triple `(a, b, c)` summing to `n` attaining
`laffeyProfile n`. -/
theorem exists_attaining_laffeyProfile {n : ℕ} (hn : 3 ≤ n) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = n ∧ laffeyExpr a b c = laffeyProfile n := by
  have hne : { m | ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = n ∧
      m = laffeyExpr a b c }.Nonempty :=
    ⟨laffeyExpr 1 (n - 2) 1, 1, n - 2, 1, le_rfl, by omega, le_rfl, by omega, rfl⟩
  obtain ⟨a, b, c, ha, hb, hc, hsum, hmem⟩ := Nat.sInf_mem hne
  exact ⟨a, b, c, ha, hb, hc, hsum, hmem.symm⟩

/-- For `3 ≤ n ≤ 13`, the numerical Laffey profile satisfies `laffeyProfile n = n`. -/
theorem laffeyProfile_eq_self_of_le_thirteen {n : ℕ} (hn3 : 3 ≤ n) (hn13 : n ≤ 13) :
    laffeyProfile n = n := by
  have hub : laffeyProfile n ≤ n := by
    calc laffeyProfile n ≤ laffeyExpr 1 (n - 2) 1 :=
        laffeyProfile_le le_rfl (by omega) le_rfl (by omega)
      _ = 1 + (n - 2) + 1 := laffeyExpr_eq_of_eq_one (Or.inl rfl)
      _ = n := by omega
  have hlb : n ≤ laffeyProfile n := le_laffeyProfile hn3 fun a b c ha hb hc hsum ↦ by
    by_cases h1 : a = 1 ∨ c = 1
    · rw [laffeyExpr_eq_of_eq_one h1, hsum]
    · have hadm : IsAdmissibleLoewySig n ![a, b, c] :=
        ⟨by simp [Fin.sum_univ_three, hsum], fun i ↦ by fin_cases i <;> dsimp <;> omega,
          fun _ ↦ by dsimp; omega, fun _ ↦ by dsimp; omega⟩
      rw [laffeyExpr_eq_boundF]
      exact le_boundF_three_of_lt (by omega) ![a, b, c] hadm
  omega

/-- At `n = 14`, the numerical Laffey profile drops to `laffeyProfile 14 = 13`, attained at the
Courter signature `(2, 10, 2)`. -/
theorem laffeyProfile_fourteen : laffeyProfile 14 = 13 := by
  have hub : laffeyProfile 14 ≤ 13 :=
    (laffeyProfile_le (a := 2) (b := 10) (c := 2) (by omega) (by omega) (by omega) rfl).trans
      (by simp [laffeyExpr_def])
  have hlb : 13 ≤ laffeyProfile 14 := le_laffeyProfile (by omega) fun a b c ha hb hc hsum ↦ by
    by_cases h1 : a = 1 ∨ c = 1
    · rw [laffeyExpr_eq_of_eq_one h1]; omega
    · have hadm : IsAdmissibleLoewySig 14 ![a, b, c] :=
        ⟨by simp [Fin.sum_univ_three, hsum], fun i ↦ by fin_cases i <;> dsimp <;> omega,
          fun _ ↦ by dsimp; omega, fun _ ↦ by dsimp; omega⟩
      rw [laffeyExpr_eq_boundF, ← sigFreeBound_three_fourteen]
      exact sigFreeBound_le hadm
  omega

/-- For `n ≥ 14`, the numerical Laffey profile coincides with `sigFreeBound 3 n`. -/
theorem laffeyProfile_eq_sigFreeBound_of_fourteen_le {n : ℕ} (hn : 14 ≤ n) :
    laffeyProfile n = sigFreeBound 3 n := by
  have hle : laffeyProfile n ≤ sigFreeBound 3 n :=
    le_sigFreeBound (admissibleLoewySig_nonempty (by omega) (by omega)) fun sig hsig ↦ by
      have hsum : sig 0 + sig 1 + sig 2 = n := by
        have hs := hsig.1; rw [Fin.sum_univ_three] at hs; exact hs
      have heq : sig = ![sig 0, sig 1, sig 2] := by ext i; fin_cases i <;> rfl
      rw [heq, ← laffeyExpr_eq_boundF]
      exact laffeyProfile_le (hsig.2.1 0) (hsig.2.1 1) (hsig.2.1 2) hsum
  have hge : sigFreeBound 3 n ≤ laffeyProfile n :=
    le_laffeyProfile (by omega) fun a b c ha hb hc hsum ↦ by
      by_cases h1 : a = 1 ∨ c = 1
      · rw [laffeyExpr_eq_of_eq_one h1, hsum]
        exact sigFreeBound_three_le_self (by omega)
      · have hadm : IsAdmissibleLoewySig n ![a, b, c] :=
          ⟨by simp [Fin.sum_univ_three, hsum], fun i ↦ by fin_cases i <;> dsimp <;> omega,
            fun _ ↦ by dsimp; omega, fun _ ↦ by dsimp; omega⟩
        rw [laffeyExpr_eq_boundF]
        exact sigFreeBound_le hadm
  omega

end Thresholds

/-! ### 3. Radical Nilpotency Degree `≤ 2` -/

section DegreeLeTwo

open scoped IsMulCommutative

private lemma isLocalRing_map_algEquiv {K B C : Type*} [Field K] [Ring B] [Ring C]
    [Algebra K B] [Algebra K C] (e : B ≃ₐ[K] C) (A : Subalgebra K B) [IsLocalRing A] :
    IsLocalRing (A.map e.toAlgHom) :=
  let _ : Nontrivial (A.map e.toAlgHom) := (e.subalgebraMap A).injective.nontrivial
  IsLocalRing.of_surjective' (e.subalgebraMap A).toRingHom (e.subalgebraMap A).surjective

private lemma bijective_residueField_map {K B C : Type*} [Field K] [Ring B] [Ring C]
    [Algebra K B] [Algebra K C] (e : B ≃ₐ[K] C) (A : Subalgebra K B)
    [IsMulCommutative A] [IsLocalRing A]
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A))) :
    let A' := A.map e.toAlgHom
    have : IsMulCommutative A' := (e.subalgebraMap A).surjective.isMulCommutative
    have : IsLocalRing A' := isLocalRing_map_algEquiv e A
    Function.Bijective (algebraMap K (IsLocalRing.ResidueField A')) := by
  intro A' _ _
  let ψ := IsLocalRing.ResidueField.mapAlgEquiv (e.subalgebraMap A)
  rw [show algebraMap K (IsLocalRing.ResidueField A') = ψ.toRingHom.comp (algebraMap K _) from
    RingHom.ext fun c ↦ (ψ.commutes c).symm]
  exact ψ.bijective.comp hbij

private lemma pos_of_isLocalRing_matrix {K : Type*} [Field K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsLocalRing A] : 0 < n := by
  by_contra! hn0; obtain rfl : n = 0 := Nat.le_zero.mp hn0
  exact @false_of_nontrivial_of_subsingleton A _ ⟨fun _ _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩

/-- For a local maximal commutative matrix algebra `A ≤ M_n(K)` with `K ≃+* ResidueField A` and
`nilpotencyDegree A = 2`, there exist positive integers `a, b` with `a + b = n` and
$\dim_K A = 1 + ab$. -/
theorem finrank_eq_one_add_mul_of_nilpotencyDegree_two {K : Type*} [Field K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsMulCommutative A] [IsLocalRing A]
    (hmax : IsMaximalCommutative A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    (hdeg : nilpotencyDegree A = 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = n ∧ Module.finrank K A = 1 + a * b := by
  obtain ⟨e, hloewy, -⟩ := exists_linearEquiv_isInLoewyForm_of_bijective A hbij
  let e_mat := Matrix.algEquivOfLinearEquiv e
  let A' := A.map e_mat.toAlgHom
  have hcomm' : IsMulCommutative A' := (e_mat.subalgebraMap A).surjective.isMulCommutative
  have hloc' : IsLocalRing A' := hloewy.isLocalRing
  obtain ⟨Λ, _, hΛ_disj, -, -, -, hstrict, hdim⟩ := exists_loewyForm_decomposition (by omega)
    ((AlgEquiv.isMaximalCommutative_map_iff e_mat A).mpr hmax) hloewy
    (bijective_residueField_map e_mat A hbij)
  have hΛ_bot : Λ = ⊥ := eq_bot_iff.mpr fun M hM ↦ hΛ_disj ▸ ⟨hM,
    (Matrix.mem_socleBlockSubmodule_iff (K := K)).mpr fun i j hne ↦ by
      have hlt : (Matrix.blockOfSig (loewySig A) j).1 < (Matrix.blockOfSig (loewySig A) i).1 :=
        (hstrict M hM).lt_of_ne_zero hne
      have hi_lt := (Matrix.blockOfSig (loewySig A) i).isLt
      omega⟩
  rw [hΛ_bot, _root_.finrank_bot, add_zero,
    (e_mat.subalgebraMap A).symm.toLinearEquiv.finrank_eq] at hdim
  let i₀ : Fin (nilpotencyDegree A) := ⟨0, by omega⟩
  let i₁ : Fin (nilpotencyDegree A) := ⟨1, by omega⟩
  have hsum_sig : loewySig A i₀ + loewySig A i₁ = n := by
    have hsum := sum_loewySig_eq A
    have hpair : Finset.univ = ({i₀, i₁} : Finset (Fin (nilpotencyDegree A))) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        true_iff, i₀, i₁]; omega
    rw [hpair, Finset.sum_pair (by simp [Fin.ext_iff, i₀, i₁])] at hsum; exact hsum
  refine ⟨loewySig A i₀, loewySig A i₁, one_le_loewySig A i₀, one_le_loewySig A i₁, hsum_sig, ?_⟩
  simpa [i₀, show (⟨nilpotencyDegree A - 1, by omega⟩ : Fin (nilpotencyDegree A)) = i₁ from
    Fin.ext (by dsimp [i₁]; omega)] using hdim

/-- **Degree `≤ 2` lower bound (general residue-bijective version).** Any local maximal
commutative matrix algebra `A ≤ M_n(K)` with `K ≃+* ResidueField A` and `nilpotencyDegree A ≤ 2`
satisfies `n ≤ dim_K A` and is not Courter-like. -/
theorem finrank_ge_of_nilpotencyDegree_le_two_of_bijective {K : Type*} [Field K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsMulCommutative A] [IsLocalRing A]
    (hmax : IsMaximalCommutative A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    (hdeg : nilpotencyDegree A ≤ 2) :
    n ≤ Module.finrank K A ∧ ¬ IsCourterLike A := by
  have hdeg_pos : 0 < nilpotencyDegree A := nilpotencyDegree_pos A (pos_of_isLocalRing_matrix A)
  have hle : n ≤ Module.finrank K A := by
    rcases Nat.lt_or_eq_of_le hdeg with hlt1 | h2
    · have hjac : Ring.jacobson A = ⊥ := by
        have hp := jacobson_pow_nilpotencyDegree_eq_bot A
        rwa [show nilpotencyDegree A = 1 by omega, Submodule.pow_one] at hp
      have hrankA : Module.finrank K A = 1 := by
        rw [finrank_eq_one_add_finrank_jacobson hbij, hjac,
          show (⊥ : Ideal A).restrictScalars K = ⊥ by ext; simp, _root_.finrank_bot, add_zero]
      have hA_bot : A = ⊥ := le_antisymm (fun M hM ↦ by
        obtain ⟨⟨c, R⟩, ⟨hR, hdecomp⟩, -⟩ := existsUnique_scalar_add_mem_jacobson hbij ⟨M, hM⟩
        rw [hjac, Submodule.mem_bot] at hR; rw [hR, add_zero] at hdecomp
        have hval : M = algebraMap K (Matrix (Fin n) (Fin n) K) c := congrArg Subtype.val hdecomp
        rw [hval]; exact (⊥ : Subalgebra K (Matrix (Fin n) (Fin n) K)).algebraMap_mem c) bot_le
      have hA_top : A = ⊤ := by
        rw [← hmax.2, hA_bot]
        refine eq_top_iff.mpr fun M _ ↦ (mem_centralizer_iff K).mpr fun x hx ↦ ?_
        obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx; exact Algebra.commutes c M
      have hrank_top : Module.finrank K A = n * n := by
        rw [hA_top, ← Subalgebra.finrank_toSubmodule,
          show (⊤ : Subalgebra K (Matrix (Fin n) (Fin n) K)).toSubmodule = ⊤ by ext; simp,
          _root_.finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
      have hn1 : n = 1 := by nlinarith
      omega
    · obtain ⟨a, b, ha, hb, hab, hdim⟩ :=
        finrank_eq_one_add_mul_of_nilpotencyDegree_two A hmax hbij h2
      nlinarith
  exact ⟨hle, fun ⟨_, hlt⟩ ↦ Nat.not_lt.mpr hle hlt⟩

/-- **Degree `≤ 2` lower bound.** Over an algebraically closed field `K`, any local maximal
commutative subalgebra `A ≤ M_n(K)` with `nilpotencyDegree A ≤ 2` satisfies `n ≤ dim_K A` and is
not Courter-like. -/
theorem finrank_ge_of_nilpotencyDegree_le_two {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsLocalRing A]
    (hmax : IsMaximalCommutative A) (hdeg : nilpotencyDegree A ≤ 2) :
    n ≤ Module.finrank K A ∧ ¬ IsCourterLike A := by
  have hcomm : IsMulCommutative A := hmax.1
  exact finrank_ge_of_nilpotencyDegree_le_two_of_bijective A hmax
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := IsLocalRing.ResidueField A)) hdeg

end DegreeLeTwo

/-! ### 4. Nilpotency Degree `3` Centralizer Estimate and Local Bounds -/

section DegreeThree

section AmbientSpace

variable {K : Type*} [Field K]

/-- Submodule of strictly lower block-triangular matrices with respect to signature `sig`. -/
def strictlyLowerBlockSubmodule {r : ℕ} (sig : Fin r → ℕ) :
    Submodule K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) where
  carrier := { M | Matrix.IsStrictlyLowerBlockTriangularBySig sig M }
  zero_mem' := Matrix.isStrictlyLowerBlockTriangularBySig_zero sig
  add_mem' hM hN := hM.add hN
  smul_mem' c _ hM := hM.smul c

@[simp, grind =]
theorem mem_strictlyLowerBlockSubmodule_iff {r : ℕ} (sig : Fin r → ℕ)
    {M : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K} :
    M ∈ strictlyLowerBlockSubmodule (K := K) sig ↔
      Matrix.IsStrictlyLowerBlockTriangularBySig sig M :=
  Iff.rfl

/-- The three-layer ambient subspace $\mathcal V = K \cdot I \oplus \mathrm{SLBT}(\sigma)$ of
scalars plus strictly lower block-triangular matrices for `sig : Fin 3 → ℕ`. -/
def threeLayerAmbientSubmodule (sig : Fin 3 → ℕ) :
    Submodule K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) :=
  (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊔
    strictlyLowerBlockSubmodule sig

theorem threeLayerAmbientSubmodule_def (sig : Fin 3 → ℕ) :
    threeLayerAmbientSubmodule (K := K) sig =
      (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊔
        strictlyLowerBlockSubmodule sig := rfl

@[simp, grind =]
theorem mem_threeLayerAmbientSubmodule_iff {sig : Fin 3 → ℕ}
    {X : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K} :
    X ∈ threeLayerAmbientSubmodule (K := K) sig ↔
      ∃ c : K, ∃ N : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K,
        Matrix.IsStrictlyLowerBlockTriangularBySig sig N ∧ X = c • 1 + N := by
  rw [threeLayerAmbientSubmodule_def, Submodule.mem_sup]
  constructor
  · rintro ⟨_, hx, N, hN, rfl⟩
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    exact ⟨c, N, hN, by simp [Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨c, N, hN, rfl⟩
    exact ⟨c • 1, Algebra.algebraMap_eq_smul_one
      (A := Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) c ▸
      (⊥ : Subalgebra K _).algebraMap_mem c, N, hN, rfl⟩

private lemma finrank_strictlyLowerBlockSubmodule_three (sig : Fin 3 → ℕ) :
    Module.finrank K (strictlyLowerBlockSubmodule (K := K) sig) =
      sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) := by
  classical
  let N := ∑ i : Fin 3, sig i
  let P : Fin N × Fin N → Prop := fun p ↦ Matrix.blockOfSig sig p.2 < Matrix.blockOfSig sig p.1
  let e_sub : strictlyLowerBlockSubmodule (K := K) sig ≃ₗ[K] ({ p : Fin N × Fin N // P p } → K) :=
    { toFun := fun M p ↦ M.1 p.1.1 p.1.2
      invFun := fun f ↦ ⟨Matrix.of fun i j ↦ if h : P (i, j) then f ⟨(i, j), h⟩ else 0, by
        rw [mem_strictlyLowerBlockSubmodule_iff, Matrix.isStrictlyLowerBlockTriangularBySig_iff]
        intro i j hij; dsimp only [Matrix.of_apply]
        simp [show ¬ P (i, j) from fun hlt ↦ (not_le_of_gt hlt) hij]⟩
      left_inv := fun M ↦ by
        ext i j; dsimp only [Matrix.of_apply]; split_ifs with hp
        · rfl
        · exact ((Matrix.isStrictlyLowerBlockTriangularBySig_iff).mp M.2 (not_lt.mp hp)).symm
      right_inv := fun f ↦ by ext p; simp [p.2]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let σ := Matrix.BlockScalar.blockIndexEquiv sig
  let e_idx : { p : Fin N × Fin N // P p } ≃
      { x : (Σ i : Fin 3, Fin (sig i)) × (Σ j : Fin 3, Fin (sig j)) // x.2.1 < x.1.1 } :=
    { toFun := fun ⟨(i, j), hij⟩ ↦
        ⟨(σ.symm i, σ.symm j), by simpa [P, Matrix.blockOfSig_def] using hij⟩
      invFun := fun ⟨(x, y), hxy⟩ ↦ ⟨(σ x, σ y), by
        dsimp only [P, σ]
        rw [Matrix.blockOfSig_blockIndexEquiv, Matrix.blockOfSig_blockIndexEquiv]; exact hxy⟩
      left_inv := fun ⟨(i, j), _⟩ ↦
        Subtype.ext (Prod.ext (σ.apply_symm_apply i) (σ.apply_symm_apply j))
      right_inv := fun ⟨(x, y), _⟩ ↦
        Subtype.ext (Prod.ext (σ.symm_apply_apply x) (σ.symm_apply_apply y)) }
  rw [e_sub.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_congr e_idx,
    Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have hstep : ∀ x : Σ i : Fin 3, Fin (sig i),
      (∑ y : Σ j : Fin 3, Fin (sig j), if y.1 < x.1 then 1 else 0) =
        ∑ j : Fin 3, if j < x.1 then sig j else 0 := fun x ↦ by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
  simp_rw [hstep]; rw [Fintype.sum_sigma]
  have hrow : ∀ i : Fin 3, (∑ _ : Fin (sig i), ∑ j : Fin 3, if j < i then sig j else 0) =
      sig i * ∑ j : Fin 3, if j < i then sig j else 0 := fun i ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_three]
  simp only [show (0 : Fin 3) < 1 by decide, show (0 : Fin 3) < 2 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬ ((0 : Fin 3) < 0) by decide,
    show ¬ ((1 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 0) by decide,
    show ¬ ((1 : Fin 3) < 1) by decide, show ¬ ((2 : Fin 3) < 1) by decide,
    show ¬ ((2 : Fin 3) < 2) by decide, ↓reduceIte]
  ring

/-- When `0 < ∑ i, sig i`, the three-layer ambient space has dimension
$1 + n_1 n_3 + n_2(n_1 + n_3)$. -/
theorem finrank_threeLayerAmbientSubmodule (sig : Fin 3 → ℕ) (hpos : 0 < ∑ i, sig i) :
    Module.finrank K (threeLayerAmbientSubmodule (K := K) sig) =
      1 + sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) := by
  have hdisj : (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule ⊓
      strictlyLowerBlockSubmodule sig = ⊥ := by
    rw [eq_bot_iff]; rintro X ⟨hxbot, hxlow⟩; obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hxbot
    change Matrix.IsStrictlyLowerBlockTriangularBySig sig (algebraMap K _ c) at hxlow
    rw [Matrix.isStrictlyLowerBlockTriangularBySig_iff] at hxlow
    have hc0 : c = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using hxlow (i := ⟨0, hpos⟩) (j := ⟨0, hpos⟩) le_rfl
    simp [hc0]
  have hnt : Nontrivial (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K) :=
    nontrivial_of_ne 0 1 fun h01 ↦ zero_ne_one (congrFun (congrFun h01 ⟨0, hpos⟩) ⟨0, hpos⟩)
  have hbot : Module.finrank K
      (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule = 1 :=
    (Subalgebra.toSubmoduleEquiv _).symm.finrank_eq.trans Subalgebra.finrank_bot
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (⊥ : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)).toSubmodule
    (strictlyLowerBlockSubmodule (K := K) sig)
  rw [← threeLayerAmbientSubmodule_def, hdisj, _root_.finrank_bot, add_zero, hbot,
    finrank_strictlyLowerBlockSubmodule_three] at hadd; omega

/-- Every matrix in `threeLayerAmbientSubmodule sig` commutes with scalars and with every matrix
in `Matrix.socleBlockSubmodule sig`. -/
theorem threeLayer_comm_socle (sig : Fin 3 → ℕ)
    {X S : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K}
    (hX : X ∈ threeLayerAmbientSubmodule (K := K) sig)
    (hS : S ∈ Matrix.socleBlockSubmodule (K := K) sig) :
    X * S = S * X := by
  obtain ⟨c, N, hN, rfl⟩ := (mem_threeLayerAmbientSubmodule_iff (K := K)).mp hX
  rw [add_mul, mul_add, Matrix.mul_eq_zero_of_isStrictlyLowerBlockTriangularBySig hN hS,
    Matrix.mul_eq_zero_of_mem_socleBlockSubmodule hS hN, add_zero, add_zero, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]

/-- For `sig : Fin 3 → ℕ`, the commutator `[X, R]` of `X ∈ threeLayerAmbientSubmodule sig` with
any strictly lower block-triangular matrix `R` lies in `Matrix.socleBlockSubmodule sig`. -/
theorem threeLayer_comm_mem_socle (sig : Fin 3 → ℕ)
    {X R : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K}
    (hX : X ∈ threeLayerAmbientSubmodule (K := K) sig)
    (hR : Matrix.IsStrictlyLowerBlockTriangularBySig sig R) :
    X * R - R * X ∈ Matrix.socleBlockSubmodule (K := K) sig := by
  obtain ⟨c, N, hN, rfl⟩ := (mem_threeLayerAmbientSubmodule_iff (K := K)).mp hX
  have hNR_eq : (c • 1 + N) * R - R * (c • 1 + N) = N * R - R * N := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
  have hprod {A B : Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K}
      (hA : Matrix.IsStrictlyLowerBlockTriangularBySig sig A)
      (hB : Matrix.IsStrictlyLowerBlockTriangularBySig sig B) :
      A * B ∈ Matrix.socleBlockSubmodule (K := K) sig := by
    rw [Matrix.mem_socleBlockSubmodule_iff]; intro i j hij; rw [Matrix.mul_apply] at hij
    obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    have hil : (Matrix.blockOfSig sig l).1 < (Matrix.blockOfSig sig i).1 :=
      hA.lt_of_ne_zero (left_ne_zero_of_mul hl)
    have hlj : (Matrix.blockOfSig sig j).1 < (Matrix.blockOfSig sig l).1 :=
      hB.lt_of_ne_zero (right_ne_zero_of_mul hl)
    have hi3 := (Matrix.blockOfSig sig i).isLt
    exact ⟨by omega, by omega⟩
  rw [hNR_eq]; exact Submodule.sub_mem _ (hprod hN hR) (hprod hR hN)

end AmbientSpace

section CentralizerAndBounds

open scoped IsMulCommutative

private lemma finrank_iInf_ker_add_le {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {m : ℕ} (T : Fin m → (V →ₗ[K] W)) :
    Module.finrank K V ≤ Module.finrank K (⨅ i : Fin m, LinearMap.ker (T i) : Submodule K V) +
      m * Module.finrank K W := by
  induction m with
  | zero =>
      have htop : (⨅ i : Fin 0, LinearMap.ker (T i) : Submodule K V) = ⊤ := by simp
      rw [htop, finrank_top, zero_mul, add_zero]
  | succ m ih =>
      let K_prev : Submodule K V := ⨅ i : Fin m, LinearMap.ker (T i.castSucc)
      have h_ih : Module.finrank K V ≤ Module.finrank K K_prev + m * Module.finrank K W :=
        ih (fun i ↦ T i.castSucc)
      let f : K_prev →ₗ[K] W := (T (Fin.last m)).domRestrict K_prev
      have hker_eq : (LinearMap.ker f).map K_prev.subtype =
          (⨅ i : Fin (m + 1), LinearMap.ker (T i) : Submodule K V) := by
        have hiInf : (⨅ i : Fin (m + 1), LinearMap.ker (T i) : Submodule K V) =
            K_prev ⊓ LinearMap.ker (T (Fin.last m)) :=
          le_antisymm (le_inf (le_iInf fun j ↦ iInf_le _ j.castSucc) (iInf_le _ (Fin.last m)))
            (le_iInf fun i ↦ Fin.lastCases inf_le_right
              (fun j ↦ inf_le_left.trans (iInf_le _ j)) i)
        rw [hiInf]; ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2, hy⟩, fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, hx1⟩, hx2, rfl⟩⟩
      have hker_dim : Module.finrank K (LinearMap.ker f) =
          Module.finrank K (⨅ i : Fin (m + 1), LinearMap.ker (T i) : Submodule K V) := by
        rw [← hker_eq]
        exact (Submodule.equivMapOfInjective K_prev.subtype Subtype.val_injective
          (LinearMap.ker f)).finrank_eq
      have hrk := f.finrank_range_add_finrank_ker
      have hrange : Module.finrank K (LinearMap.range f) ≤ Module.finrank K W :=
        Submodule.finrank_le _
      have hmul : (m + 1) * Module.finrank K W = Module.finrank K W + m * Module.finrank K W := by
        ring
      omega

/-- **Centralizer estimate for nilpotency degree `3` (Loewy form).** Given `A ≤ M_n(K)` in
Loewy form with signature `sig : Fin 3 → ℕ`, `K ≃+* ResidueField A`, and a complement `Λ` to
`Matrix.socleBlockSubmodule sig` in `rad(A)`, we have
`1 + sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) ≤ dim C(A) + dim Λ * (sig 0 * sig 2)`. -/
theorem centralizer_estimate_nil3_of_isInLoewyForm {K : Type*} [Field K] {sig : Fin 3 → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    [IsMulCommutative A] [IsLocalRing A] (hloewy : IsInLoewyForm sig A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    (Λ : Submodule K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))
    (hΛ_sup : Λ ⊔ Matrix.socleBlockSubmodule sig =
      ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap) :
    1 + sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) ≤
      Module.finrank K (Subalgebra.centralizer K
          (A : Set (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))) +
        Module.finrank K Λ * (sig 0 * sig 2) ∧
    (1 + (sig 0 : ℤ) * sig 2 + sig 1 * (sig 0 + sig 2) -
        (Module.finrank K Λ : ℤ) * (sig 0 * sig 2)) ≤
      Module.finrank K (Subalgebra.centralizer K
        (A : Set (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))) := by
  let V := threeLayerAmbientSubmodule (K := K) sig
  let S_blk := Matrix.socleBlockSubmodule (K := K) sig
  let b := Module.finBasis K Λ
  let d := Module.finrank K Λ
  have hstrict : ∀ M ∈ Λ, Matrix.IsStrictlyLowerBlockTriangularBySig sig M := fun M hM ↦ by
    obtain ⟨R, hR, rfl⟩ := le_sup_left.trans hΛ_sup.le hM
    exact hloewy.isStrictlyLowerBlockTriangularBySig hR
  let T : Fin d → (V →ₗ[K] S_blk) := fun i ↦
    { toFun := fun X ↦ ⟨X.1 * (b i).1 - (b i).1 * X.1,
        threeLayer_comm_mem_socle sig X.2 (hstrict (b i).1 (b i).2)⟩
      map_add' := fun X Y ↦ Subtype.ext (by simp only [Submodule.coe_add, add_mul, mul_add]; abel)
      map_smul' := fun c X ↦ Subtype.ext (by
        simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, smul_mul_assoc, mul_smul_comm]
        rw [smul_sub]) }
  have hker_dim := finrank_iInf_ker_add_le T
  have hpos : 0 < ∑ i : Fin 3, sig i := lt_of_lt_of_le (hloewy.one_le_sig 0)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))
  have hV_dim := finrank_threeLayerAmbientSubmodule (K := K) sig hpos
  have hSblk_dim : Module.finrank K S_blk = sig 0 * sig 2 := by
    simpa [S_blk] using Matrix.finrank_socleBlockSubmodule (K := K) sig (by omega)
  have hle_cent : (⨅ i : Fin d, LinearMap.ker (T i) : Submodule K V).map V.subtype ≤
      (Subalgebra.centralizer K
        (A : Set (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))).toSubmodule := by
    rintro X ⟨⟨X', hX'V⟩, hX'ker, rfl⟩
    rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]; intro a ha
    obtain ⟨⟨c, R⟩, ⟨hRJ, hdecomp⟩, -⟩ := existsUnique_scalar_add_mem_jacobson hbij ⟨a, ha⟩
    have ha_eq : a = c • 1 + (R : Matrix _ _ K) := by
      simpa [Algebra.algebraMap_eq_smul_one] using congrArg Subtype.val hdecomp
    have hR_mem : (R : Matrix _ _ K) ∈ Λ ⊔ S_blk := by rw [hΛ_sup]; exact ⟨R, hRJ, rfl⟩
    obtain ⟨M, hM, S, hS, hMS⟩ := Submodule.mem_sup.mp hR_mem
    have hM_comm : M * X' = X' * M := by
      have hcomm_sub : ∀ m : Λ, m ∈ Submodule.span K (Set.range b) → m.1 * X' = X' * m.1 := by
        intro m hm; induction hm using Submodule.span_induction with
        | mem _ hm =>
            obtain ⟨i, rfl⟩ := hm
            exact (sub_eq_zero.mp (congrArg Subtype.val ((Submodule.mem_iInf _).mp hX'ker i))).symm
        | zero => simp
        | add x y _ _ hx hy => simp only [Submodule.coe_add, add_mul, mul_add, hx, hy]
        | smul r x _ hx => simp only [SetLike.val_smul, smul_mul_assoc, mul_smul_comm, hx]
      exact hcomm_sub ⟨M, hM⟩ (b.span_eq ▸ Submodule.mem_top)
    have hR_comm : (R : Matrix _ _ K) * X' = X' * (R : Matrix _ _ K) := by
      rw [← hMS, add_mul, mul_add, hM_comm, (threeLayer_comm_socle sig hX'V hS).symm]
    rw [ha_eq]; change (c • 1 + (R : Matrix _ _ K)) * X' = X' * (c • 1 + (R : Matrix _ _ K))
    rw [add_mul, mul_add, hR_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hker_le_cent : Module.finrank K (⨅ i : Fin d, LinearMap.ker (T i) : Submodule K V) ≤
      Module.finrank K (Subalgebra.centralizer K
        (A : Set (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))) := by
    have h2 := Submodule.finrank_mono hle_cent
    rw [Subalgebra.finrank_toSubmodule] at h2
    exact (Submodule.equivMapOfInjective V.subtype Subtype.val_injective _).finrank_eq.trans_le h2
  have hnat : 1 + sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) ≤
      Module.finrank K (Subalgebra.centralizer K
        (A : Set (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))) + d * (sig 0 * sig 2) := by
    rw [hV_dim, hSblk_dim] at hker_dim; omega
  exact ⟨hnat, by zify at hnat; linarith⟩

/-- Maximal commutative Loewy-form centralizer estimate for nilpotency degree `3`, producing a
radical complement `Λ` and bounding `dim C(A)` from below. -/
theorem centralizer_estimate_nil3_of_isMaximalCommutative {K : Type*} [Field K] {sig : Fin 3 → ℕ}
    {A : Subalgebra K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)}
    [IsMulCommutative A] [IsLocalRing A]
    (hmax : IsMaximalCommutative A) (hloewy : IsInLoewyForm sig A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A))) :
    ∃ Λ : Submodule K (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K),
      Λ ⊔ Matrix.socleBlockSubmodule sig =
          ((Ring.jacobson A).restrictScalars K).map A.val.toLinearMap ∧
        Module.finrank K A = 1 + Module.finrank K Λ + sig 0 * sig 2 ∧
        1 + sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) ≤
          Module.finrank K (Subalgebra.centralizer K
            (A : Set (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))) +
            Module.finrank K Λ * (sig 0 * sig 2) := by
  obtain ⟨Λ, _, _, hΛ_sup, _, _, _, hdim⟩ :=
    exists_loewyForm_decomposition (by omega) hmax hloewy hbij
  exact ⟨Λ, hΛ_sup, by simpa using hdim,
    (centralizer_estimate_nil3_of_isInLoewyForm hloewy hbij Λ hΛ_sup).1⟩

private lemma exists_linearEquiv_isInLoewyForm_cast {K : Type*} [Field K] {n r₀ r : ℕ}
    (hr : r₀ = r) (sig₀ : Fin r₀ → ℕ) (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (h : ∃ e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, sig₀ i) → K),
      IsInLoewyForm sig₀ (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom)) :
    ∃ e : (Fin n → K) ≃ₗ[K] (Fin (∑ i : Fin r, sig₀ (Fin.cast hr.symm i)) → K),
      IsInLoewyForm (fun i : Fin r ↦ sig₀ (Fin.cast hr.symm i))
        (A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom) := by subst hr; exact h

/-- **Centralizer estimate for nilpotency degree `3` (general bijective-residue version).** For any
local maximal commutative subalgebra `A ≤ M_n(K)` with `K ≃+* ResidueField A` and
`nilpotencyDegree A = 3`, setting `sig i := loewySig A (Fin.cast hdeg.symm i)` and
`d := dim_K A - 1 - sig 0 * sig 2`, we have `1 + sig 0 * sig 2 ≤ dim_K A` and
`1 + sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) ≤ dim_K C(A) + d * (sig 0 * sig 2)`. -/
theorem centralizer_estimate_nil3_of_bijective {K : Type*} [Field K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsMulCommutative A] [IsLocalRing A]
    (hmax : IsMaximalCommutative A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    (hdeg : nilpotencyDegree A = 3) :
    let sig : Fin 3 → ℕ := fun i ↦ loewySig A (Fin.cast hdeg.symm i)
    let d := Module.finrank K A - 1 - sig 0 * sig 2
    1 + sig 0 * sig 2 ≤ Module.finrank K A ∧
      1 + sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) ≤
        Module.finrank K (Subalgebra.centralizer K (A : Set (Matrix (Fin n) (Fin n) K))) +
          d * (sig 0 * sig 2) ∧
      (1 + (sig 0 : ℤ) * sig 2 + sig 1 * (sig 0 + sig 2) -
          (d : ℤ) * (sig 0 * sig 2)) ≤
        Module.finrank K (Subalgebra.centralizer K (A : Set (Matrix (Fin n) (Fin n) K))) := by
  intro sig d
  obtain ⟨e, hloewy⟩ := exists_linearEquiv_isInLoewyForm_cast hdeg (loewySig A) A
    (exists_linearEquiv_isInLoewyForm A)
  let e_mat := Matrix.algEquivOfLinearEquiv e
  let A' := A.map e_mat.toAlgHom
  have hcomm' : IsMulCommutative A' := (e_mat.subalgebraMap A).surjective.isMulCommutative
  have hloc' : IsLocalRing A' := hloewy.isLocalRing
  obtain ⟨Λ, _, hdim', hnat'⟩ := centralizer_estimate_nil3_of_isMaximalCommutative
    ((AlgEquiv.isMaximalCommutative_map_iff e_mat A).mpr hmax) hloewy
    (bijective_residueField_map e_mat A hbij)
  have hrankA : Module.finrank K A' = Module.finrank K A :=
    (e_mat.subalgebraMap A).symm.toLinearEquiv.finrank_eq
  have hcent_eq : Module.finrank K (Subalgebra.centralizer K
      (A' : Set (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K))) =
      Module.finrank K (Subalgebra.centralizer K (A : Set (Matrix (Fin n) (Fin n) K))) := by
    have hmap : Subalgebra.centralizer K
        (A' : Set (Matrix (Fin (∑ i, sig i)) (Fin (∑ i, sig i)) K)) =
        (Subalgebra.centralizer K (A : Set (Matrix (Fin n) (Fin n) K))).map e_mat.toAlgHom := by
      simpa only [A', Subalgebra.coe_map, AlgEquiv.coe_toAlgHom] using
        (e_mat.map_centralizer (A : Set (Matrix (Fin n) (Fin n) K))).symm
    rw [hmap]
    exact (e_mat.subalgebraMap
      (Subalgebra.centralizer K (A : Set (Matrix (Fin n) (Fin n) K)))).symm.toLinearEquiv.finrank_eq
  have hdim_A : Module.finrank K A = 1 + Module.finrank K Λ + sig 0 * sig 2 :=
    hrankA.symm.trans hdim'
  have hd_eq : d = Module.finrank K Λ := by dsimp only [d]; omega
  have hnat : 1 + sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) ≤
      Module.finrank K (Subalgebra.centralizer K (A : Set (Matrix (Fin n) (Fin n) K))) +
        d * (sig 0 * sig 2) := by rw [hd_eq, ← hcent_eq]; exact hnat'
  exact ⟨by omega, hnat, by zify at hnat; linarith⟩

/-- **Centralizer estimate for nilpotency degree `3`.** Over an algebraically closed field `K`, for
any local maximal commutative `A ≤ M_n(K)` with `nilpotencyDegree A = 3`, setting
`sig i := loewySig A (Fin.cast hdeg.symm i)` and `d := dim_K A - 1 - sig 0 * sig 2`, we have
`1 + sig 0 * sig 2 ≤ dim_K A` and
`1 + sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) ≤ dim_K C(A) + d * (sig 0 * sig 2)`. -/
theorem centralizer_estimate_nil3 {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsLocalRing A]
    (hmax : IsMaximalCommutative A) (hdeg : nilpotencyDegree A = 3) :
    let sig : Fin 3 → ℕ := fun i ↦ loewySig A (Fin.cast hdeg.symm i)
    let d := Module.finrank K A - 1 - sig 0 * sig 2
    1 + sig 0 * sig 2 ≤ Module.finrank K A ∧
      1 + sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) ≤
        Module.finrank K (Subalgebra.centralizer K (A : Set (Matrix (Fin n) (Fin n) K))) +
          d * (sig 0 * sig 2) ∧
      (1 + (sig 0 : ℤ) * sig 2 + sig 1 * (sig 0 + sig 2) -
          (d : ℤ) * (sig 0 * sig 2)) ≤
        Module.finrank K (Subalgebra.centralizer K (A : Set (Matrix (Fin n) (Fin n) K))) := by
  have hcomm : IsMulCommutative A := hmax.1
  exact centralizer_estimate_nil3_of_bijective A hmax
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := IsLocalRing.ResidueField A)) hdeg

private lemma finrank_ge_boundF_of_nilpotencyDegree_three_of_bijective_aux {K : Type*} [Field K]
    {n : ℕ} (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsMulCommutative A] [IsLocalRing A]
    (hmax : IsMaximalCommutative A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    (hdeg : nilpotencyDegree A = 3) :
    boundF (fun i : Fin 3 ↦ loewySig A (Fin.cast hdeg.symm i)) ≤ Module.finrank K A := by
  let sig : Fin 3 → ℕ := fun i ↦ loewySig A (Fin.cast hdeg.symm i)
  let d := Module.finrank K A - 1 - sig 0 * sig 2
  obtain ⟨hle, hnat, _⟩ := centralizer_estimate_nil3_of_bijective A hmax hbij hdeg
  rw [hmax.2] at hnat
  change 1 + sig 0 * sig 2 ≤ Module.finrank K A at hle
  change 1 + sig 0 * sig 2 + sig 1 * (sig 0 + sig 2) ≤
    Module.finrank K A + d * (sig 0 * sig 2) at hnat
  have h1 : d + 1 + sig 0 * sig 2 = Module.finrank K A := by dsimp [d]; omega
  have hdiv : (sig 1 * (sig 0 + sig 2) + sig 0 * sig 2) / (sig 0 * sig 2 + 1) ≤ d :=
    ceil_div_le_iff.mpr (by nlinarith)
  have hsig_eq : (fun i : Fin 3 ↦ loewySig A (Fin.cast hdeg.symm i)) = ![sig 0, sig 1, sig 2] := by
    ext i; fin_cases i <;> rfl
  rw [hsig_eq, boundF_three]; dsimp only [d] at hdiv; omega

/-- **Laffey's signature bound for nilpotency degree `3`.** For any local maximal commutative
subalgebra `A ≤ M_n(K)` over an algebraically closed field `K` with `nilpotencyDegree A = 3`,
`boundF (fun i : Fin 3 ↦ loewySig A (Fin.cast hdeg.symm i)) ≤ Module.finrank K A`. -/
theorem finrank_ge_boundF_of_nilpotencyDegree_three {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsLocalRing A]
    (hmax : IsMaximalCommutative A) (hdeg : nilpotencyDegree A = 3) :
    boundF (fun i : Fin 3 ↦ loewySig A (Fin.cast hdeg.symm i)) ≤ Module.finrank K A := by
  have hcomm : IsMulCommutative A := hmax.1
  exact finrank_ge_boundF_of_nilpotencyDegree_three_of_bijective_aux A hmax
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := IsLocalRing.ResidueField A)) hdeg

private lemma sum_loewySig_three {K : Type*} [Field K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (hdeg : nilpotencyDegree A = 3) :
    let sig : Fin 3 → ℕ := fun i ↦ loewySig A (Fin.cast hdeg.symm i)
    sig 0 + sig 1 + sig 2 = n := by
  intro sig; have hsum := sum_loewySig_eq A
  have heq := Fintype.sum_equiv (finCongr hdeg.symm) sig (loewySig A) fun _ ↦ rfl
  rw [Fin.sum_univ_three] at heq; omega

/-- **Numerical Laffey profile lower bound (bijective-residue version).** Every local maximal
commutative subalgebra `A ≤ M_n(K)` with `K ≃+* ResidueField A` and `nilpotencyDegree A = 3`
satisfies `laffeyProfile n ≤ dim_K A`. -/
theorem laffeyProfile_le_finrank_of_nilpotencyDegree_three_of_bijective {K : Type*} [Field K]
    {n : ℕ} (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsMulCommutative A] [IsLocalRing A]
    (hmax : IsMaximalCommutative A)
    (hbij : Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)))
    (hdeg : nilpotencyDegree A = 3) :
    laffeyProfile n ≤ Module.finrank K A := by
  let sig : Fin 3 → ℕ := fun i ↦ loewySig A (Fin.cast hdeg.symm i)
  have hsig_eq : sig = ![sig 0, sig 1, sig 2] := by ext i; fin_cases i <;> rfl
  calc laffeyProfile n
      ≤ laffeyExpr (sig 0) (sig 1) (sig 2) :=
        laffeyProfile_le (one_le_loewySig A _) (one_le_loewySig A _) (one_le_loewySig A _)
          (sum_loewySig_three A hdeg)
    _ = boundF ![sig 0, sig 1, sig 2] := laffeyExpr_eq_boundF _ _ _
    _ = boundF sig := by rw [← hsig_eq]
    _ ≤ Module.finrank K A :=
        finrank_ge_boundF_of_nilpotencyDegree_three_of_bijective_aux A hmax hbij hdeg

/-- **Numerical Laffey profile lower bound.** Over an algebraically closed field `K`, every local
maximal commutative subalgebra `A ≤ M_n(K)` with `nilpotencyDegree A = 3` satisfies
`laffeyProfile n ≤ dim_K A`. -/
theorem laffeyProfile_le_finrank_of_nilpotencyDegree_three {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsLocalRing A]
    (hmax : IsMaximalCommutative A) (hdeg : nilpotencyDegree A = 3) :
    laffeyProfile n ≤ Module.finrank K A := by
  have hcomm : IsMulCommutative A := hmax.1
  exact laffeyProfile_le_finrank_of_nilpotencyDegree_three_of_bijective A hmax
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := IsLocalRing.ResidueField A)) hdeg

/-- **Numerical Laffey profile lower bound for cube-zero radical.** Over an algebraically closed
field `K`, every local maximal commutative subalgebra `A ≤ M_n(K)` with `Ring.jacobson A ^ 3 = ⊥`
satisfies `laffeyProfile n ≤ dim_K A`. -/
theorem laffeyProfile_le_finrank_of_jacobson_cube_eq_bot {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsLocalRing A]
    (hmax : IsMaximalCommutative A) (hcube : Ring.jacobson A ^ 3 = ⊥) :
    laffeyProfile n ≤ Module.finrank K A := by
  have hloewy3 : loewySubmodule A 3 = ⊥ :=
    (loewySubmodule_eq_bot_iff_jacobson_pow_eq_bot A 3).mpr hcube
  have hdeg_le : nilpotencyDegree A ≤ 3 := by
    by_contra! hlt
    exact loewySubmodule_ne_bot_of_lt A hlt hloewy3
  rcases eq_or_lt_of_le hdeg_le with hdeg | hlt
  · exact laffeyProfile_le_finrank_of_nilpotencyDegree_three A hmax hdeg
  · have hn_le : n ≤ Module.finrank K A :=
      (finrank_ge_of_nilpotencyDegree_le_two A hmax (Nat.lt_succ_iff.mp hlt)).1
    by_cases hn3 : 3 ≤ n
    · calc laffeyProfile n ≤ laffeyExpr 1 (n - 2) 1 :=
          laffeyProfile_le le_rfl (by omega) le_rfl (by omega)
        _ = 1 + (n - 2) + 1 := laffeyExpr_eq_of_eq_one (Or.inl rfl)
        _ = n := by omega
        _ ≤ Module.finrank K A := hn_le
    · have hempty : { m | ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = n ∧
          m = laffeyExpr a b c } = ∅ := by
        ext m; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨a, b, c, ha, hb, hc, hsum, _⟩; omega
      rw [laffeyProfile_def, hempty, Nat.sInf_empty]
      exact Nat.zero_le _

/-- **Outer-layer `= 1` bound for nilpotency degree `3`.** If `A ≤ M_n(K)` is local maximal
commutative over an algebraically closed field `K` with `nilpotencyDegree A = 3` and either outer
Loewy layer has dimension `1`, then `n ≤ dim_K A` and `A` is not Courter-like. -/
theorem finrank_ge_of_nilpotencyDegree_three_of_sig_eq_one {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsLocalRing A]
    (hmax : IsMaximalCommutative A) (hdeg : nilpotencyDegree A = 3)
    (hsig : loewySig A (Fin.cast hdeg.symm 0) = 1 ∨ loewySig A (Fin.cast hdeg.symm 2) = 1) :
    n ≤ Module.finrank K A ∧ ¬ IsCourterLike A := by
  let sig : Fin 3 → ℕ := fun i ↦ loewySig A (Fin.cast hdeg.symm i)
  have hsum : sig 0 + sig 1 + sig 2 = n := sum_loewySig_three A hdeg
  have hsig_eq : sig = ![sig 0, sig 1, sig 2] := by ext i; fin_cases i <;> rfl
  have hle : n ≤ Module.finrank K A :=
    calc n = sig 0 + sig 1 + sig 2 := hsum.symm
      _ ≤ boundF ![sig 0, sig 1, sig 2] := le_boundF_three_of_eq_one (b := sig 1) hsig
      _ = boundF sig := by rw [← hsig_eq]
      _ ≤ Module.finrank K A := finrank_ge_boundF_of_nilpotencyDegree_three A hmax hdeg
  exact ⟨hle, fun ⟨_, hlt⟩ ↦ Nat.not_lt.mpr hle hlt⟩

/-- **Piecewise local lower bound for nilpotency degree `3`.** Any local maximal commutative
`A ≤ M_n(K)` over an algebraically closed field `K` with `nilpotencyDegree A = 3` satisfies
`n ≤ dim_K A` when `n < 14`, and `sigFreeBound 3 n ≤ dim_K A` when `14 ≤ n`. -/
theorem finrank_ge_local_nil3_bound {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsLocalRing A]
    (hmax : IsMaximalCommutative A) (hdeg : nilpotencyDegree A = 3) :
    (if n < 14 then n else sigFreeBound 3 n) ≤ Module.finrank K A := by
  let sig : Fin 3 → ℕ := fun i ↦ loewySig A (Fin.cast hdeg.symm i)
  have hone : ∀ i, 1 ≤ sig i := fun i ↦ one_le_loewySig A (Fin.cast hdeg.symm i)
  by_cases h1 : sig 0 = 1 ∨ sig 2 = 1
  · have hle := (finrank_ge_of_nilpotencyDegree_three_of_sig_eq_one A hmax hdeg h1).1
    split_ifs with hn <;> [exact hle; exact (sigFreeBound_three_le_self (by omega)).trans hle]
  · have hadm : IsAdmissibleLoewySig n sig :=
      ⟨by rw [Fin.sum_univ_three]; exact sum_loewySig_three A hdeg, hone,
        fun _ ↦ by change 2 ≤ sig 0; have := hone 0; omega,
        fun _ ↦ by change 2 ≤ sig 2; have := hone 2; omega⟩
    have hbound := finrank_ge_boundF_of_nilpotencyDegree_three A hmax hdeg
    split_ifs with hn
    · exact (le_boundF_three_of_lt hn sig hadm).trans hbound
    · exact (sigFreeBound_le hadm).trans hbound

/-- **First Courter-like threshold for nilpotency degree `3`.** No local Courter-like algebra over
an algebraically closed field `K` with radical nilpotent of degree `3` exists in dimensions
`n ≤ 13` (in particular for `n ∈ [6, 13]`); for every `n < 14`, every admissible degree-`3`
signature gives `boundF sig ≥ n`; and at `n = 14`, `![2, 10, 2]` is the unique admissible signature
with `boundF sig < 14`, attaining `13`. -/
theorem first_courter_case_bounds (K : Type*) [Field K] [IsAlgClosed K] :
    (∀ {n : ℕ}, n ≤ 13 → ∀ (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsLocalRing A],
      IsMaximalCommutative A → nilpotencyDegree A = 3 →
        n ≤ Module.finrank K A ∧ ¬ IsCourterLike A) ∧
    (∀ {n : ℕ}, n < 14 → ∀ sig : Fin 3 → ℕ, IsAdmissibleLoewySig n sig → n ≤ boundF sig) ∧
    (sigFreeBound 3 14 = 13 ∧ 13 < 14) ∧
    (∀ sig : Fin 3 → ℕ, IsAdmissibleLoewySig 14 sig → (boundF sig < 14 ↔ sig = ![2, 10, 2])) ∧
    boundF ![2, 10, 2] = 13 := by
  refine ⟨fun {n} hn A _ hmax hdeg ↦ ?_, fun hn ↦ le_boundF_three_of_lt hn,
    ⟨sigFreeBound_three_fourteen, by omega⟩, unique_admissible_three_fourteen_lt,
    by simp [boundF_three]⟩
  have h := finrank_ge_local_nil3_bound A hmax hdeg
  rw [ite_eq_left (by omega)] at h
  exact ⟨h, fun ⟨_, hlt⟩ ↦ Nat.not_lt.mpr h hlt⟩

/-- **Signature-free degree-`3` local bound.** For any local maximal commutative `A ≤ M_n(K)` over
an algebraically closed field `K` with `nilpotencyDegree A = 3`,
`min n (sigFreeBound 3 n) ≤ dim_K A`; moreover, if both outer Loewy layers have dimension `≥ 2`
or `14 ≤ n`, then `sigFreeBound 3 n ≤ dim_K A`. -/
theorem finrank_ge_min_sigFreeBound_three {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsLocalRing A]
    (hmax : IsMaximalCommutative A) (hdeg : nilpotencyDegree A = 3) :
    min n (sigFreeBound 3 n) ≤ Module.finrank K A ∧
      (((2 ≤ loewySig A (Fin.cast hdeg.symm 0) ∧
          2 ≤ loewySig A (Fin.cast hdeg.symm 2)) ∨ 14 ≤ n) →
        sigFreeBound 3 n ≤ Module.finrank K A) := by
  let sig : Fin 3 → ℕ := fun i ↦ loewySig A (Fin.cast hdeg.symm i)
  have hone : ∀ i, 1 ≤ sig i := fun i ↦ one_le_loewySig A (Fin.cast hdeg.symm i)
  have hbound := finrank_ge_boundF_of_nilpotencyDegree_three A hmax hdeg
  have hmin : min n (sigFreeBound 3 n) ≤ Module.finrank K A := by
    by_cases h1 : sig 0 = 1 ∨ sig 2 = 1
    · exact (min_le_left _ _).trans
        (finrank_ge_of_nilpotencyDegree_three_of_sig_eq_one A hmax hdeg h1).1
    · have hadm : IsAdmissibleLoewySig n sig :=
        ⟨by rw [Fin.sum_univ_three]; exact sum_loewySig_three A hdeg, hone,
          fun _ ↦ by change 2 ≤ sig 0; have := hone 0; omega,
          fun _ ↦ by change 2 ≤ sig 2; have := hone 2; omega⟩
      exact (min_le_right _ _).trans ((sigFreeBound_le hadm).trans hbound)
  refine ⟨hmin, ?_⟩
  rintro (⟨h0, h2⟩ | hn14)
  · have hadm : IsAdmissibleLoewySig n sig :=
      ⟨by rw [Fin.sum_univ_three]; exact sum_loewySig_three A hdeg, hone, fun _ ↦ h0, fun _ ↦ h2⟩
    exact (sigFreeBound_le hadm).trans hbound
  · have h := finrank_ge_local_nil3_bound A hmax hdeg
    rwa [ite_eq_right (by omega)] at h

end CentralizerAndBounds

end DegreeThree

/-! ### 5. Asymptotic Comparisons and Direct-Sum Global Bound (`n ≤ 13`) -/

section AsymptoticsAndGlobal

open scoped IsMulCommutative

/-- The Laffey-bound comparison constant satisfies $2^{2/3} < 3$. -/
theorem laffey_constant_lt_three : (2 : ℝ) ^ ((2 : ℝ) / 3) < 3 := by
  rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 3),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- In the symmetric asymptotic regime `n₁ ≈ n₃ ≈ x`, `n₂ ≈ n - 2x`, the continuous estimate
`x^2 + 2n / x` is bounded below by `3 n^{2/3}` for all `n ≥ 0` and `x > 0`. -/
theorem three_mul_rpow_le_quadratic_add (n x : ℝ) (hn : 0 ≤ n) (hx : 0 < x) :
    3 * n ^ ((2 : ℝ) / 3) ≤ x ^ 2 + 2 * n / x := by
  let t : ℝ := n ^ ((1 : ℝ) / 3)
  have ht0 : 0 ≤ t := Real.rpow_nonneg hn _
  have ht3 : t ^ 3 = n := by dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
  have ht2 : t ^ 2 = n ^ ((2 : ℝ) / 3) := by
    dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
  rw [← ht2, ← ht3, ← sub_nonneg,
    show x ^ 2 + 2 * t ^ 3 / x - 3 * t ^ 2 = (x - t) ^ 2 * (x + 2 * t) / x by field_simp; ring]
  positivity

/-- The asymptotic saving $z(n) = n - 3 n^{2/3}$ is strictly superadditive:
$z(a + b) - z(a) - z(b) = 3(a^{2/3} + b^{2/3} - (a + b)^{2/3}) > 0$ for `a, b > 0`. -/
theorem saving_superadditive (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    3 * (a ^ ((2 : ℝ) / 3) + b ^ ((2 : ℝ) / 3) - (a + b) ^ ((2 : ℝ) / 3)) > 0 := by
  let s : ℝ := a + b
  have hs : 0 < s := add_pos ha hb
  have ha_pow := Real.self_lt_rpow_of_lt_one (div_pos ha hs)
    ((div_lt_one hs).mpr (lt_add_of_pos_right a hb)) (by norm_num : ((2 : ℝ) / 3) < 1)
  have hb_pow := Real.self_lt_rpow_of_lt_one (div_pos hb hs)
    ((div_lt_one hs).mpr (lt_add_of_pos_left b ha)) (by norm_num : ((2 : ℝ) / 3) < 1)
  have hsum : 1 < (a / s) ^ ((2 : ℝ) / 3) + (b / s) ^ ((2 : ℝ) / 3) := by
    linarith [show a / s + b / s = 1 by simp [s, ← add_div, div_self hs.ne']]
  rw [Real.div_rpow ha.le hs.le, Real.div_rpow hb.le hs.le] at hsum
  have hsp : 0 < s ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hs _
  have h1 := mul_lt_mul_of_pos_left hsum hsp
  have h2 : s ^ ((2 : ℝ) / 3) * (a ^ ((2 : ℝ) / 3) / s ^ ((2 : ℝ) / 3) +
      b ^ ((2 : ℝ) / 3) / s ^ ((2 : ℝ) / 3)) =
      a ^ ((2 : ℝ) / 3) + b ^ ((2 : ℝ) / 3) := by field_simp [hsp.ne']
  dsimp only [s] at h1 h2; linarith

private lemma nilpotencyDegree_le_iff_loewySubmodule_eq_bot {K : Type*} [Field K] {n : ℕ}
    (B : Subalgebra K (Matrix (Fin n) (Fin n) K)) (k : ℕ) :
    nilpotencyDegree B ≤ k ↔ loewySubmodule B k = ⊥ := by
  refine ⟨fun hk ↦ eq_bot_iff.mpr ((loewySubmodule_antitone B hk).trans
    (loewySubmodule_nilpotencyDegree_eq_bot B).le), fun hk ↦ ?_⟩
  by_contra! hlt; exact loewySubmodule_ne_bot_of_lt B hlt hk

/-- Under a block-diagonal decomposition `A ≃ blockDiagSubalgebra m B` of a commutative matrix
subalgebra, `(Ring.jacobson A) ^ k = ⊥` if and only if every block summand `B i` has
`nilpotencyDegree (B i) ≤ k`. -/
theorem jacobson_pow_eq_bot_iff_forall_nilpotencyDegree_le {K : Type*} [Field K] {n s : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) [IsMulCommutative A] (m : Fin s → ℕ)
    (B : ∀ i : Fin s, Subalgebra K (Matrix (Fin (m i)) (Fin (m i)) K))
    (e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, m i) → K))
    (hmap : A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom = Matrix.blockDiagSubalgebra m B)
    (k : ℕ) :
    Ring.jacobson A ^ k = ⊥ ↔ ∀ i : Fin s, nilpotencyDegree (B i) ≤ k := by
  classical
  let e_mat := Matrix.algEquivOfLinearEquiv e
  let heq₁ : Subalgebra.pi Set.univ B ≃ₐ[K] (∀ i : Fin s, B i) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i trivial⟩
      invFun := fun x ↦ ⟨fun i ↦ (x i).1, fun i _ ↦ (x i).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hinj : Function.Injective
      ((Matrix.blockDiagAlgHom m (K := K)).comp (Subalgebra.pi Set.univ B).val) :=
    (Matrix.blockDiagAlgHom_injective m).comp Subtype.val_injective
  let heq₂ : Subalgebra.pi Set.univ B ≃ₐ[K] Matrix.blockDiagSubalgebra m B :=
    (AlgEquiv.ofInjective _ hinj).trans (Subalgebra.equivOfEq _ _ (by
      rw [Matrix.blockDiagSubalgebra_def]; ext M; simp [Subalgebra.mem_pi]))
  let φ : A ≃ₐ[K] (∀ i : Fin s, B i) :=
    ((e_mat.subalgebraMap A).trans (Subalgebra.equivOfEq _ _ hmap)).trans (heq₂.symm.trans heq₁)
  have hsurj_eval (i : Fin s) : Function.Surjective (Pi.evalRingHom (fun j ↦ B j) i) :=
    fun b ↦ ⟨Function.update 0 i b, by simp⟩
  have hcomm_pi : IsMulCommutative (∀ i : Fin s, B i) := φ.surjective.isMulCommutative
  have hcomm_B (i : Fin s) : IsMulCommutative (B i) :=
    Function.Surjective.isMulCommutative (f := (Pi.evalAlgHom K (fun j ↦ B j) i).comp φ.toAlgHom)
      ((hsurj_eval i).comp φ.surjective)
  let f : A →+* (∀ i : Fin s, B i) := φ.toRingHom
  let g : (∀ i : Fin s, B i) →+* A := φ.symm.toRingHom
  have hsf : RingHomSurjective f := ⟨φ.surjective⟩
  have hsg : RingHomSurjective g := ⟨φ.symm.surjective⟩
  have hjac_map : Ideal.map f (Ring.jacobson A) = Ring.jacobson (∀ i : Fin s, B i) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (Ring.le_comap_jacobson f)) fun y hy ↦ ?_
    rw [← φ.apply_symm_apply y]; exact Ideal.mem_map_of_mem f (Ring.le_comap_jacobson g hy)
  have hpow_eq : Ring.jacobson A ^ k = ⊥ ↔ Ring.jacobson (∀ i : Fin s, B i) ^ k = ⊥ := by
    rw [← hjac_map, ← Ideal.map_pow f]
    refine ⟨fun h ↦ by rw [h, Ideal.map_bot], fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
    have hx' : f x ∈ Ideal.map f (Ring.jacobson A ^ k) := Ideal.mem_map_of_mem f hx
    rw [h, Submodule.mem_bot] at hx'
    exact (Submodule.mem_bot _).mpr (φ.injective (by simpa [f] using hx'))
  have hmap_pi (i : Fin s) : Ideal.map (Pi.evalRingHom (fun j ↦ B j) i)
      (Ring.jacobson (∀ j : Fin s, B j)) = Ring.jacobson (B i) := by
    let π := Pi.evalRingHom (fun j ↦ B j) i
    have hsπ : RingHomSurjective π := ⟨hsurj_eval i⟩
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (Ring.le_comap_jacobson π)) fun b hb ↦ ?_
    have hmem : Pi.single i b ∈ Ring.jacobson (∀ j : Fin s, B j) := by
      rw [Ring.mem_jacobson_iff]; intro y
      have hy : IsUnit (b * y i + 1) := (Ring.mem_jacobson_iff.mp hb) (y i)
      refine ⟨⟨Function.update (1 : ∀ j, B j) i hy.unit.1,
        Function.update (1 : ∀ j, B j) i hy.unit⁻¹.1, funext fun j ↦ ?_, funext fun j ↦ ?_⟩,
        funext fun j ↦ ?_⟩ <;> (by_cases hj : j = i <;> [subst hj; simp [hj]])
      · simp [hy.mul_val_inv]
      · simp [hy.val_inv_mul]
      · simp
    simpa [π] using Ideal.mem_map_of_mem π hmem
  rw [hpow_eq]; simp only [nilpotencyDegree_le_iff_loewySubmodule_eq_bot,
    loewySubmodule_eq_bot_iff_jacobson_pow_eq_bot]
  refine ⟨fun hpow i ↦ by
      rw [← hmap_pi i, ← Ideal.map_pow (Pi.evalRingHom (fun j ↦ B j) i), hpow, Ideal.map_bot],
    fun hpow ↦ eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot _).mpr <| funext fun i ↦ ?_⟩
  have hxi := Ideal.mem_map_of_mem (Pi.evalRingHom (fun j ↦ B j) i) hx
  rw [Ideal.map_pow, hmap_pi i, hpow i, Submodule.mem_bot] at hxi; exact hxi

/-- If a matrix subalgebra `A ≤ M_n(K)` is conjugate to a block-diagonal subalgebra
`Matrix.blockDiagSubalgebra m B` with `∑ i, m i = n` and each local summand satisfying
`m i ≤ dim_K (B i)`, then `n ≤ dim_K A`. -/
theorem finrank_ge_of_blockDiag_local {K : Type*} [Field K] {n s : ℕ}
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K)) (m : Fin s → ℕ)
    (B : ∀ i : Fin s, Subalgebra K (Matrix (Fin (m i)) (Fin (m i)) K))
    (e : (Fin n → K) ≃ₗ[K] (Fin (∑ i, m i) → K)) (hsum : ∑ i, m i = n)
    (hmap : A.map (Matrix.algEquivOfLinearEquiv e).toAlgHom = Matrix.blockDiagSubalgebra m B)
    (hB : ∀ i : Fin s, m i ≤ Module.finrank K (B i)) :
    n ≤ Module.finrank K A := by
  rw [((Matrix.algEquivOfLinearEquiv e).subalgebraMap A).toLinearEquiv.finrank_eq, hmap,
    Matrix.finrank_blockDiagSubalgebra, ← hsum]
  exact Finset.sum_le_sum fun i _ ↦ hB i

/-- **Global bound for `n ≤ 13` (Jacobson cube vanishing).** Over an algebraically closed field `K`,
if `n ≤ 13` and `A ≤ M_n(K)` is maximal commutative with `(Ring.jacobson A) ^ 3 = ⊥`, then
`n ≤ dim_K A` and `A` is not Courter-like. -/
theorem finrank_ge_of_isMaximalCommutative_of_jacobson_cube_eq_bot
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (hn : n ≤ 13)
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (hmax : IsMaximalCommutative A) (hJ3 : Ring.jacobson A ^ 3 = ⊥) :
    n ≤ Module.finrank K A ∧ ¬ IsCourterLike A := by
  have hcomm : IsMulCommutative A := hmax.1
  obtain ⟨s, m, B, e, hsum, -, hloc, hmaxB, hmap, -⟩ :=
    Matrix.exists_blockDiagSubalgebra_of_isMaximalCommutative hmax
  have hdeg := (jacobson_pow_eq_bot_iff_forall_nilpotencyDegree_le A m B e hmap 3).mp hJ3
  have hB : ∀ i : Fin s, m i ≤ Module.finrank K (B i) := fun i ↦ by
    have hmi : m i ≤ n := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hloc_i : IsLocalRing (B i) := hloc i
    rcases Nat.lt_or_ge 2 (nilpotencyDegree (B i)) with h3 | hle2
    · have hbd := finrank_ge_local_nil3_bound (B i) (hmaxB i) (by have := hdeg i; omega)
      rwa [ite_eq_left (by omega)] at hbd
    · exact (finrank_ge_of_nilpotencyDegree_le_two (B i) (hmaxB i) hle2).1
  have hle := finrank_ge_of_blockDiag_local A m B e hsum hmap hB
  exact ⟨hle, fun ⟨_, hlt⟩ ↦ Nat.not_lt.mpr hle hlt⟩

end AsymptoticsAndGlobal

end Subalgebra

end Papers.arxiv_2605_01387

end
