module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On the size
   of $h$-fold sumsets", arXiv:2607.29535, https://arxiv.org/abs/2607.29535. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for Exact Formulas of $h$-Fold Integer Sumsets

This module develops the shared definitions and elementary lemmas used throughout the formalization
of *On the size of $h$-fold sumsets*:

1. **Truncated binomial coefficients (`Int.truncChoose`)**: For `x : ℤ` and `j : ℕ`,
   `Int.truncChoose x j` equals `Nat.choose x.toNat j` when `(j : ℤ) ≤ x` and `0` otherwise,
   recovering `(x)_+ = max x 0` at `j = 1` and matching `[h] X^α / (1 - X)^(j + 1)` in
   `PowerSeries ℤ` via `PowerSeries.coeff_X_pow_mul_invOneSubPow`.
2. **Shortest representation length (`Finset.shortestRepLen` and `Finset.finiteRepLen`)**: For
   `A : Finset ℕ` and `n : ℕ`, `A.shortestRepLen n : WithTop ℕ` is the least `h : ℕ` with
   `n ∈ h • A` (or `⊤` when `n` is not representable), finite whenever `1 ∈ A`
   (`Finset.finiteRepLen`), together with exact characterizations on `Finset.Icc 0 s` and
   nonnegative linear combinations.
3. **Affine invariance and normalization**: Every nonempty finite set `B : Finset ℤ` satisfies
   `#(h • (u • B +ᵥ {v})) = #(h • B)` for `u ≠ 0` (`Finset.card_nsmul_image_affine`) and, when
   `1 < #B`, is affinely equivalent to a normalized `A : Finset ℕ` with `0 ∈ A` and `A.gcd id = 1`
   (`Finset.exists_normalized_of_card_gt_one`).

## Main declarations

* `Int.truncChoose`, `Int.truncChoose_def`, `Int.truncChoose_one`, `Int.coe_truncChoose_one`:
  truncated binomial coefficients and the positive-part specialization.
* `PowerSeries.coeff_X_pow_mul_invOneSubPow`: generating series coefficient formula for
  `X ^ α * (invOneSubPow ℤ (j + 1)).val`.
* `Finset.shortestRepLen`, `Finset.shortestRepLen_def`, `Finset.shortestRepLen_le_iff_mem_nsmul`,
  `Finset.shortestRepLen_le_iff_exists_coeffSum`, `Finset.shortestRepLen_Icc_zero`:
  shortest representation length `ℓ_A(n)` and its API.
* `Finset.finiteRepLen`, `Finset.coe_finiteRepLen`, `Finset.le_finiteRepLen_of_lt_bound`:
  finite-valued shortest representation length when `1 ∈ B`.
* `Finset.card_nsmul_image_affine`, `Finset.card_nsmul_image_natCast`,
  `Finset.exists_normalized_of_card_gt_one`: affine invariance and normalization of finite integer
  sumsets.

## Source correspondence

* Section 1 (`arXiv:2607.29535`, 2026-07-31): affine invariance, normalized sets, `ℓ_A(n)`, and
  truncated binomial coefficients.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

/-! ### Truncated binomial coefficients and power-series coefficients -/

namespace Int

/-- The truncated binomial coefficient `⟨x choose j⟩`: `Nat.choose x.toNat j` when `(j : ℤ) ≤ x`,
and `0` otherwise (including at `j = 0` when `x < 0`). -/
def truncChoose (x : ℤ) (j : ℕ) : ℕ :=
  if (j : ℤ) ≤ x then Nat.choose x.toNat j else 0

theorem truncChoose_def (x : ℤ) (j : ℕ) :
    truncChoose x j = if (j : ℤ) ≤ x then Nat.choose x.toNat j else 0 := rfl

@[simp]
theorem truncChoose_of_lt {x : ℤ} {j : ℕ} (h : x < j) : truncChoose x j = 0 := by
  rw [truncChoose_def]
  simp [not_le.mpr h]

@[simp]
theorem truncChoose_of_le {x : ℤ} {j : ℕ} (h : (j : ℤ) ≤ x) :
    truncChoose x j = Nat.choose x.toNat j := by
  rw [truncChoose_def]
  simp [h]

@[simp]
theorem truncChoose_natCast (n j : ℕ) : truncChoose n j = Nat.choose n j := by
  by_cases h : j ≤ n
  · rw [truncChoose_of_le (Int.ofNat_le.mpr h), Int.toNat_natCast]
  · rw [truncChoose_of_lt (Int.ofNat_lt.mpr (lt_of_not_ge h)),
      Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

@[simp]
theorem truncChoose_zero_right (x : ℤ) : truncChoose x 0 = if 0 ≤ x then 1 else 0 := by
  rw [truncChoose_def]
  simp only [Nat.cast_zero, Nat.choose_zero_right]

@[simp]
theorem truncChoose_one (x : ℤ) : truncChoose x 1 = x.toNat := by
  rw [truncChoose_def]
  split_ifs with h
  · simp
  · have hx0 : x ≤ 0 := by omega
    simp [Int.toNat_of_nonpos hx0]

/-- Integer coercion of `truncChoose x 1`: `(truncChoose x 1 : ℤ) = max x 0`. -/
theorem coe_truncChoose_one (x : ℤ) : (truncChoose x 1 : ℤ) = max x 0 := by
  rw [truncChoose_one]
  exact Int.toNat_eq_max x

end Int

namespace PowerSeries

/-- Coefficient extraction for `X ^ α / (1 - X) ^ (j + 1)` over `ℤ`:
`coeff h (X ^ α * (invOneSubPow ℤ (j + 1)).val) = (Int.truncChoose (h - α + j) j : ℤ)`. -/
theorem coeff_X_pow_mul_invOneSubPow (α j h : ℕ) :
    ((PowerSeries.X : PowerSeries ℤ) ^ α * (PowerSeries.invOneSubPow ℤ (j + 1)).val).coeff h =
      (Int.truncChoose ((h : ℤ) - α + j) j : ℤ) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hα
  · have hle : (j : ℤ) ≤ (h : ℤ) - α + j := by omega
    rw [Int.truncChoose_of_le hle, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk]
    have htoNat : ((h : ℤ) - α + j).toNat = j + (h - α) := by omega
    rw [htoNat]
  · have hlt : (h : ℤ) - α + j < j := by omega
    rw [Int.truncChoose_of_lt hlt, Int.ofNat_zero]

end PowerSeries

/-! ### Shortest representation length `ℓ_A(n)` -/

namespace Finset

/-- The shortest representation length `ℓ_A(n)` of `n : ℕ` by `A : Finset ℕ`, defined as the
smallest `h ≤ n` such that `n ∈ h • A` (or `⊤` when `n` is not representable). -/
def shortestRepLen (A : Finset ℕ) (n : ℕ) : WithTop ℕ :=
  ((Finset.range (n + 1)).filter fun h ↦ n ∈ h • A).min

theorem shortestRepLen_def (A : Finset ℕ) (n : ℕ) :
    A.shortestRepLen n = ((Finset.range (n + 1)).filter fun h ↦ n ∈ h • A).min := rfl

private lemma mem_nsmul_iff_exists_fin_sum {A : Finset ℕ} {h n : ℕ} :
    n ∈ h • A ↔ ∃ f : Fin h → ℕ, (∀ i, f i ∈ A) ∧ ∑ i, f i = n := by
  induction h generalizing n with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
    · rintro ⟨_, _, rfl⟩
      simp
  | succ h ih =>
    rw [succ_nsmul, Finset.mem_add]
    constructor
    · rintro ⟨m, hm, a, ha, rfl⟩
      obtain ⟨f, hfA, rfl⟩ := (ih (n := m)).mp hm
      refine ⟨Fin.snoc f a, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using ha
        · simpa using hfA j
      · rw [Fin.sum_univ_castSucc]
        simp [Fin.snoc_castSucc, Fin.snoc_last]
    · rintro ⟨f, hfA, rfl⟩
      refine ⟨∑ i : Fin h, f i.castSucc, (ih (n := _)).mpr
        ⟨fun i ↦ f i.castSucc, fun i ↦ hfA i.castSucc, rfl⟩,
        f (Fin.last h), hfA (Fin.last h), ?_⟩
      exact (Fin.sum_univ_castSucc f).symm

private lemma sum_pos_mem_nsmul {A : Finset ℕ} {n : ℕ} (f : Fin n → ℕ)
    (hf : ∀ i, f i ∈ A) (S : Finset (Fin n)) :
    ∑ i ∈ S, f i ∈ S.card • A := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.card_empty, zero_nsmul, Finset.sum_empty]
    exact Finset.mem_zero.mpr rfl
  | insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha, succ_nsmul, add_comm (S.card • A), Finset.sum_insert ha]
    exact Finset.add_mem_add (hf a) ih

private lemma mem_nsmul_reduce_le {A : Finset ℕ} {h n : ℕ} (hn : n ∈ h • A) :
    ∃ m ≤ min h n, n ∈ m • A := by
  classical
  obtain ⟨f, hfA, rfl⟩ := mem_nsmul_iff_exists_fin_sum.mp hn
  let S : Finset (Fin h) := Finset.univ.filter fun i ↦ f i ≠ 0
  have hsum : ∑ i ∈ S, f i = ∑ i, f i := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i ↦ f i ≠ 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ f i ≠ 0), f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ not_not.mp (Finset.mem_filter.mp hi).2
    rw [hzero, add_zero]
  have hcard_le_sum : S.card ≤ ∑ i ∈ S, f i := by
    calc S.card = ∑ _i ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, f i := Finset.sum_le_sum fun i hi ↦
        Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
  have hcard_le_h : S.card ≤ h :=
    (Finset.card_le_univ S).trans_eq (Fintype.card_fin h)
  refine ⟨S.card, le_min hcard_le_h (hsum ▸ hcard_le_sum), ?_⟩
  rw [← hsum]
  exact sum_pos_mem_nsmul f hfA S

private lemma nsmul_subset_nsmul_of_le_of_zero_mem {A : Finset ℕ} (h0 : 0 ∈ A)
    {m h : ℕ} (hmh : m ≤ h) : m • A ⊆ h • A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmh
  intro x hx
  rw [add_nsmul]
  exact Finset.add_mem_add hx (Finset.zero_mem_nsmul (n := d) h0)

@[simp]
theorem shortestRepLen_zero (A : Finset ℕ) : A.shortestRepLen 0 = (0 : ℕ) := by
  rw [shortestRepLen_def]
  apply le_antisymm
  · refine Finset.min_le (a := (0 : ℕ)) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr Nat.zero_lt_one, ?_⟩)
    rw [zero_nsmul]
    exact Finset.mem_zero.mpr rfl
  · refine Finset.le_min fun m _ ↦ ?_
    exact WithTop.coe_le_coe.mpr (Nat.zero_le m)

@[simp]
theorem shortestRepLen_le_iff_mem_nsmul {A : Finset ℕ} (h0 : 0 ∈ A) {h n : ℕ} :
    A.shortestRepLen n ≤ h ↔ n ∈ h • A := by
  rw [shortestRepLen_def]
  constructor
  · intro hle
    have hne : ((Finset.range (n + 1)).filter fun m ↦ n ∈ m • A).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hE
      rw [hE, Finset.min_empty] at hle
      exact not_le_of_gt (WithTop.coe_lt_top h) hle
    obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
    rw [hm] at hle
    have hm_mem := Finset.mem_filter.mp (Finset.mem_of_min hm)
    exact nsmul_subset_nsmul_of_le_of_zero_mem h0 (WithTop.coe_le_coe.mp hle) hm_mem.2
  · intro hn
    obtain ⟨m, hm_min, hm_mem⟩ := mem_nsmul_reduce_le hn
    have hm_range : m ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hm_min (min_le_right h n)))
    exact (Finset.min_le (Finset.mem_filter.mpr ⟨hm_range, hm_mem⟩)).trans
      (WithTop.coe_le_coe.mpr (le_trans hm_min (min_le_left h n)))

/-- Finiteness criterion: `A.shortestRepLen n ≠ ⊤` iff `n ∈ h • A` for some `h : ℕ`. -/
theorem shortestRepLen_ne_top_iff {A : Finset ℕ} {n : ℕ} :
    A.shortestRepLen n ≠ ⊤ ↔ ∃ h : ℕ, n ∈ h • A := by
  rw [shortestRepLen_def, ne_eq, Finset.min_eq_top, Finset.filter_eq_empty_iff]
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨m, _, hm⟩ := hnot
    exact ⟨m, hm⟩
  · rintro ⟨h, hh⟩ hall
    obtain ⟨m, hm_min, hm_mem⟩ := mem_nsmul_reduce_le hh
    exact hall (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hm_min (min_le_right h n))))
      hm_mem

/-- Exact value characterization when `0 ∈ A`: `A.shortestRepLen n = m` iff `n ∈ m • A` and
`n ∉ h • A` for all `h < m`. -/
theorem shortestRepLen_eq_iff {A : Finset ℕ} (h0 : 0 ∈ A) {n m : ℕ} :
    A.shortestRepLen n = m ↔ n ∈ m • A ∧ ∀ h < m, n ∉ h • A := by
  constructor
  · intro heq
    refine ⟨(shortestRepLen_le_iff_mem_nsmul h0).mp heq.le, fun h hlt hn ↦ ?_⟩
    have hle : A.shortestRepLen n ≤ h := (shortestRepLen_le_iff_mem_nsmul h0).mpr hn
    rw [heq] at hle
    exact not_lt_of_ge (WithTop.coe_le_coe.mp hle) hlt
  · rintro ⟨hm, hmin⟩
    apply le_antisymm ((shortestRepLen_le_iff_mem_nsmul h0).mpr hm)
    rw [shortestRepLen_def]
    refine Finset.le_min fun h hh ↦ WithTop.coe_le_coe.mpr (by_contra fun hlt ↦ ?_)
    push Not at hlt
    exact hmin h hlt (Finset.mem_filter.mp hh).2

/-- Monotonicity under set inclusion: if `A ⊆ B`, then `B.shortestRepLen n ≤ A.shortestRepLen n`.
-/
theorem shortestRepLen_mono_set {A B : Finset ℕ} (hAB : A ⊆ B) (n : ℕ) :
    B.shortestRepLen n ≤ A.shortestRepLen n := by
  rw [shortestRepLen_def, shortestRepLen_def]
  exact Finset.le_min fun h hh ↦ Finset.min_le (Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hh).1, Finset.nsmul_subset_nsmul_left hAB (Finset.mem_filter.mp hh).2⟩)

/-- Subadditivity of shortest representation lengths when `0 ∈ A`. -/
theorem shortestRepLen_le_add {A : Finset ℕ} (h0 : 0 ∈ A) (m n : ℕ) :
    A.shortestRepLen (m + n) ≤ A.shortestRepLen m + A.shortestRepLen n := by
  cases hm : A.shortestRepLen m with
  | top => simp
  | coe a =>
    cases hn : A.shortestRepLen n with
    | top => simp
    | coe b =>
      have hmem : m + n ∈ (a + b) • A := by
        rw [add_nsmul]
        exact Finset.add_mem_add
          ((shortestRepLen_le_iff_mem_nsmul h0).mp hm.le)
          ((shortestRepLen_le_iff_mem_nsmul h0).mp hn.le)
      exact le_trans ((shortestRepLen_le_iff_mem_nsmul h0).mpr hmem)
        (le_of_eq (WithTop.coe_add a b))

/-- Bridge between membership in `h • image a Finset.univ` (with `a 0 = 0`) and nonnegative
integer coefficient combinations `∑ j, x j ≤ h` summing to `n`. -/
theorem mem_nsmul_iff_exists_coeffSum {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha0 : a 0 = 0) (h n : ℕ) :
    n ∈ h • Finset.univ.image a ↔
      ∃ x : Fin k → ℕ, ∑ j, x j ≤ h ∧ n = ∑ j, a j.succ * x j := by
  classical
  constructor
  · intro hn
    obtain ⟨f, hfA, rfl⟩ := mem_nsmul_iff_exists_fin_sum.mp hn
    choose g hg using fun i : Fin h ↦ Finset.mem_image.mp (hfA i)
    let x : Fin k → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin h ↦ g i = j.succ).card
    refine ⟨x, ?_, ?_⟩
    · have hx_sum : ∑ j : Fin k, x j =
          ((Finset.univ.filter fun i : Fin h ↦ g i ≠ 0)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · rintro ⟨j, hj⟩
            rw [hj]
            exact Fin.succ_ne_zero j
          · intro hne
            obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne
            exact ⟨j, hj.symm⟩
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          exact hne (Fin.succ_inj.mp (h1.symm.trans h2))
      exact hx_sum ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin h)
    · have hsum_split : ∑ i : Fin h, f i =
          ∑ j : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ g i = j.succ), f i := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i ↦ g i ≠ 0)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ ¬ g i ≠ 0), f i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hgi : g i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
          rw [← (hg i).2, hgi, ha0]
        rw [hzero, add_zero, ← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro hne
            obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne
            exact ⟨j, hj.symm⟩
          · rintro ⟨j, hj⟩
            rw [hj]
            exact Fin.succ_ne_zero j
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          exact hne (Fin.succ_inj.mp (h1.symm.trans h2))
      rw [hsum_split]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : ∑ i ∈ Finset.univ.filter (fun i : Fin h ↦ g i = j.succ), f i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin h ↦ g i = j.succ), a j.succ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← (hg i).2, (Finset.mem_filter.mp hi).2]
      rw [hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  · rintro ⟨x, hle, rfl⟩
    have hmem_comb : ∑ j : Fin k, x j * a j.succ ∈ (∑ j : Fin k, x j) • Finset.univ.image a := by
      have hsum_step : ∀ s : Finset (Fin k),
          ∑ j ∈ s, x j * a j.succ ∈ (∑ j ∈ s, x j) • Finset.univ.image a := by
        intro s
        induction s using Finset.induction with
        | empty =>
          rw [Finset.sum_empty, Finset.sum_empty, zero_nsmul]
          exact Finset.mem_zero.mpr rfl
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, add_nsmul]
          refine Finset.add_mem_add ?_ ih
          simpa only [smul_eq_mul] using Finset.nsmul_mem_nsmul (n := x j)
            (Finset.mem_image_of_mem a (Finset.mem_univ j.succ))
      exact hsum_step Finset.univ
    have h0_mem : 0 ∈ Finset.univ.image a := by
      rw [← ha0]
      exact Finset.mem_image_of_mem a (Finset.mem_univ 0)
    have hsum_eq : ∑ j : Fin k, a j.succ * x j = ∑ j : Fin k, x j * a j.succ :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum_eq]
    exact nsmul_subset_nsmul_of_le_of_zero_mem h0_mem hle hmem_comb

/-- Bridge between `(Finset.univ.image a).shortestRepLen n ≤ h` (with `a 0 = 0`) and a
coefficient tuple `x : Fin k → ℕ` with `∑ j, x j ≤ h` and `n = ∑ j, a j.succ * x j`. -/
theorem shortestRepLen_le_iff_exists_coeffSum {k : ℕ} {a : Fin (k + 1) → ℕ}
    (ha0 : a 0 = 0) (h n : ℕ) :
    (Finset.univ.image a).shortestRepLen n ≤ h ↔
      ∃ x : Fin k → ℕ, ∑ j, x j ≤ h ∧ n = ∑ j, a j.succ * x j := by
  have h0 : 0 ∈ Finset.univ.image a := by
    rw [← ha0]
    exact Finset.mem_image_of_mem a (Finset.mem_univ 0)
  rw [shortestRepLen_le_iff_mem_nsmul h0, mem_nsmul_iff_exists_coeffSum ha0]

/-- Representability of every `n : ℕ` whenever `1 ∈ B`. -/
theorem shortestRepLen_ne_top_of_one_mem {B : Finset ℕ} (h1 : 1 ∈ B) (n : ℕ) :
    B.shortestRepLen n ≠ ⊤ := by
  rw [shortestRepLen_ne_top_iff]
  refine ⟨n, ?_⟩
  simpa only [smul_eq_mul, mul_one] using Finset.nsmul_mem_nsmul (n := n) h1

/-- Finite-valued shortest representation length on `B : Finset ℕ` when `1 ∈ B`. -/
def finiteRepLen {B : Finset ℕ} (h1 : 1 ∈ B) (n : ℕ) : ℕ :=
  (B.shortestRepLen n).untop (shortestRepLen_ne_top_of_one_mem h1 n)

@[simp]
theorem coe_finiteRepLen {B : Finset ℕ} (h1 : 1 ∈ B) (n : ℕ) :
    (B.finiteRepLen h1 n : WithTop ℕ) = B.shortestRepLen n :=
  WithTop.coe_untop _ _

/-- Optimal sumset membership witness: `n ∈ B.finiteRepLen h1 n • B` whenever `1 ∈ B`. -/
theorem mem_nsmul_finiteRepLen {B : Finset ℕ} (h1 : 1 ∈ B) (n : ℕ) :
    n ∈ B.finiteRepLen h1 n • B := by
  have hmem : B.finiteRepLen h1 n ∈
      (Finset.range (n + 1)).filter fun h ↦ n ∈ h • B := by
    have hdef : B.shortestRepLen n = (B.finiteRepLen h1 n : WithTop ℕ) :=
      (coe_finiteRepLen h1 n).symm
    rw [shortestRepLen_def] at hdef
    exact Finset.mem_of_min hdef
  exact (Finset.mem_filter.mp hmem).2

theorem finiteRepLen_le_iff {B : Finset ℕ} (h0 : 0 ∈ B) (h1 : 1 ∈ B) {n h : ℕ} :
    B.finiteRepLen h1 n ≤ h ↔ n ∈ h • B := by
  rw [← Nat.cast_le (α := WithTop ℕ), coe_finiteRepLen, shortestRepLen_le_iff_mem_nsmul h0]

theorem le_finiteRepLen_iff {B : Finset ℕ} (h1 : 1 ∈ B) {n h : ℕ} :
    h ≤ B.finiteRepLen h1 n ↔ ∀ m < h, n ∉ m • B := by
  constructor
  · intro hle m hm hmem
    obtain ⟨r, hr_min, hr_mem⟩ := mem_nsmul_reduce_le hmem
    have hr_lt : r < h := lt_of_le_of_lt (le_trans hr_min (min_le_left m n)) hm
    have hmin_le : B.shortestRepLen n ≤ r :=
      Finset.min_le (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hr_min (min_le_right m n))), hr_mem⟩)
    rw [← coe_finiteRepLen h1 n, Nat.cast_le] at hmin_le
    omega
  · intro hnot
    by_contra hlt
    push Not at hlt
    exact hnot (B.finiteRepLen h1 n) hlt (mem_nsmul_finiteRepLen h1 n)

@[simp]
theorem finiteRepLen_zero {B : Finset ℕ} (h1 : 1 ∈ B) : B.finiteRepLen h1 0 = 0 := by
  rw [← Nat.cast_inj (R := WithTop ℕ), coe_finiteRepLen, shortestRepLen_zero, Nat.cast_zero]

/-- Lower bound `j ≤ B.finiteRepLen h1 (v + j * b)` whenever `1 ∈ B` and `∀ x ∈ B, x < b`. -/
theorem le_finiteRepLen_of_lt_bound {B : Finset ℕ} (h1 : 1 ∈ B) {b : ℕ}
    (hmax : ∀ x ∈ B, x < b) (v j : ℕ) :
    j ≤ B.finiteRepLen h1 (v + j * b) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Nat.zero_le _
  · set h := B.finiteRepLen h1 (v + j * b)
    obtain ⟨f, hfB, hsum⟩ :=
      mem_nsmul_iff_exists_fin_sum.mp (mem_nsmul_finiteRepLen h1 (v + j * b))
    have hbpos : 1 < b := hmax 1 h1
    have hbound : v + j * b ≤ h * (b - 1) := by
      rw [← hsum]
      calc ∑ i : Fin h, f i ≤ ∑ _i : Fin h, (b - 1) :=
            Finset.sum_le_sum fun i _ ↦ Nat.le_sub_one_of_lt (hmax (f i) (hfB i))
        _ = h * (b - 1) := by simp
    have hpos : 0 < h := by
      by_contra h0
      have hh0 : h = 0 := by omega
      rw [hh0, zero_mul] at hbound
      have hjb : 0 < v + j * b := Nat.add_pos_right v (Nat.mul_pos hj (by omega))
      omega
    have hlt_hb : h * (b - 1) < h * b := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      exact Nat.sub_lt (Nat.mul_pos hpos (by omega)) hpos
    have hlt_jb : j * b ≤ h * b := by
      have : j * b < h * b :=
        lt_of_le_of_lt (Nat.le_add_left (j * b) v) (lt_of_le_of_lt hbound hlt_hb)
      omega
    by_contra hjh
    push Not at hjh
    have hlt_contra : h * b < j * b := Nat.mul_lt_mul_of_pos_right hjh (by omega)
    omega

/-- Natural-number identity `Nat.ceil ((n : ℚ) / s) = (n + s - 1) / s` for `1 ≤ s`. -/
theorem natCeil_div_eq_sub_div {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    Nat.ceil ((n : ℚ) / s) = (n + s - 1) / s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.div_eq_of_lt (by omega : s - 1 < s)]
  · have hdiv_eq : (n + s - 1) / s = (n - 1) / s + 1 := by
      rw [show n + s - 1 = (n - 1) + 1 * s by omega, Nat.add_mul_div_right _ _ hs]
    rw [hdiv_eq, Nat.ceil_eq_iff (Nat.add_one_ne_zero _), Nat.add_sub_cancel]
    have hmod : (n - 1) / s * s + (n - 1) % s = n - 1 := by
      rw [mul_comm]
      exact Nat.div_add_mod (n - 1) s
    have hmod_lt : (n - 1) % s < s := Nat.mod_lt (n - 1) hs
    have hmul_succ : ((n - 1) / s + 1) * s = (n - 1) / s * s + s := Nat.succ_mul _ _
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      norm_cast
      omega
    · rw [div_le_iff₀ (by positivity)]
      norm_cast
      omega

/-- Exact shortest representation length for `Finset.Icc 0 s` (`1 ≤ s`):
`(Finset.Icc 0 s).shortestRepLen n = ((n + s - 1) / s : ℕ)`. -/
theorem shortestRepLen_Icc_zero {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (Finset.Icc 0 s).shortestRepLen n = ((n + s - 1) / s : ℕ) := by
  have h0 : 0 ∈ Finset.Icc 0 s := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le s⟩
  rw [shortestRepLen_eq_iff h0]
  constructor
  · have hstep : ∀ m k : ℕ, k ≤ m * s → k ∈ m • Finset.Icc 0 s := by
      intro m
      induction m with
      | zero =>
        intro k hk
        have hk0 : k = 0 := by omega
        subst hk0
        rw [zero_nsmul]
        exact Finset.mem_zero.mpr rfl
      | succ m ih =>
        intro k hk
        rw [succ_nsmul, Finset.mem_add]
        by_cases hks : k ≤ s
        · exact ⟨0, Finset.zero_mem_nsmul (n := m) h0, k,
            Finset.mem_Icc.mpr ⟨Nat.zero_le k, hks⟩, zero_add k⟩
        · have hstep_mul : (m + 1) * s = m * s + s := Nat.succ_mul m s
          exact ⟨k - s, ih (k - s) (by omega), s, Finset.mem_Icc.mpr ⟨Nat.zero_le s, le_rfl⟩,
            by omega⟩
    refine hstep ((n + s - 1) / s) n ?_
    have hmod := Nat.div_add_mod (n + s - 1) s
    have hmod_lt : (n + s - 1) % s < s := Nat.mod_lt _ hs
    rw [mul_comm]
    omega
  · intro h hh hn
    obtain ⟨f, hf, hsum⟩ := mem_nsmul_iff_exists_fin_sum.mp hn
    have hns : n ≤ h * s := by
      rw [← hsum]
      calc ∑ i : Fin h, f i ≤ ∑ _i : Fin h, s :=
            Finset.sum_le_sum fun i _ ↦ (Finset.mem_Icc.mp (hf i)).2
        _ = h * s := by simp
    have hdiv_le : (n + s - 1) / s ≤ (s * h + (s - 1)) / s :=
      Nat.div_le_div_right (by rw [mul_comm s h]; omega)
    rw [Nat.mul_add_div hs, Nat.div_eq_of_lt (by omega : s - 1 < s), add_zero] at hdiv_le
    omega

/-- Finite-valued shortest representation length on `Finset.Icc 0 s` for `1 ≤ s`. -/
theorem finiteRepLen_Icc_zero {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (Finset.Icc 0 s).finiteRepLen (Finset.mem_Icc.mpr ⟨by omega, hs⟩) n =
      (n + s - 1) / s := by
  rw [← Nat.cast_inj (R := WithTop ℕ), coe_finiteRepLen, shortestRepLen_Icc_zero hs]

/-! ### Affine invariance and normalization of integer sumsets -/

/-- Equivariance of `h • ·` under integer affine transformations `a ↦ u * a + v`. -/
theorem nsmul_image_affine (h : ℕ) (u v : ℤ) (A : Finset ℤ) :
    h • (A.image fun a ↦ u * a + v) = (h • A).image fun x ↦ u * x + (h : ℤ) * v := by
  induction h with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    ext z
    simp [Finset.mem_zero]
  | succ h ih =>
    rw [succ_nsmul, succ_nsmul, ih]
    ext z
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨x₁, ⟨x, hx, rfl⟩, a₁, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨x + a, ⟨x, hx, a, ha, rfl⟩, by push_cast; ring⟩
    · rintro ⟨y, ⟨x, hx, a, ha, rfl⟩, rfl⟩
      exact ⟨u * x + h * v, ⟨x, hx, rfl⟩, u * a + v, ⟨a, ha, rfl⟩, by push_cast; ring⟩

/-- Affine invariance of sumset cardinality:
`#(h • A.image (fun a ↦ u * a + v)) = #(h • A)` whenever `u ≠ 0`. -/
theorem card_nsmul_image_affine (h : ℕ) {u : ℤ} (hu : u ≠ 0) (v : ℤ) (A : Finset ℤ) :
    #(h • (A.image fun a ↦ u * a + v)) = #(h • A) := by
  rw [nsmul_image_affine, Finset.card_image_of_injective]
  intro x y hxy
  exact mul_left_cancel₀ hu (add_right_cancel hxy)

/-- Sumset cardinality invariance under embedding `A : Finset ℕ` into `ℤ`. -/
theorem card_nsmul_image_natCast (h : ℕ) (A : Finset ℕ) :
    #(h • (A.image Nat.cast : Finset ℤ)) = #(h • A) := by
  have himg : (A.image Nat.cast : Finset ℤ) = A.image (Nat.castAddMonoidHom ℤ) := rfl
  rw [himg, ← Finset.image_nsmul (Nat.castAddMonoidHom ℤ) A h]
  exact Finset.card_image_of_injective (h • A) Nat.cast_injective

/-- Normalization theorem: every `B : Finset ℤ` with `1 < B.card` admits a normalized set
`A : Finset ℕ` with `0 ∈ A`, `A.card = B.card`, `A.gcd id = 1`, and `#(h • B) = #(h • A)`
for all `h : ℕ`. -/
theorem exists_normalized_of_card_gt_one {B : Finset ℤ} (hB : 1 < B.card) :
    ∃ A : Finset ℕ, (0 : ℕ) ∈ A ∧ A.card = B.card ∧ A.gcd id = 1 ∧
      ∀ h : ℕ, #(h • B) = #(h • A) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  let m₀ : ℤ := B.min' hBne
  let B₁ : Finset ℤ := B.image fun x ↦ x - m₀
  let B₂ : Finset ℕ := B₁.image Int.toNat
  have hB₁_nonneg : ∀ y ∈ B₁, 0 ≤ y := by
    rintro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact sub_nonneg.mpr (B.min'_le x hx)
  have hB₁_eq : B₁ = B₂.image Nat.cast := by
    ext y
    simp only [B₂, Finset.mem_image]
    constructor
    · intro hy
      exact ⟨y.toNat, ⟨y, hy, rfl⟩, Int.toNat_of_nonneg (hB₁_nonneg y hy)⟩
    · rintro ⟨n, ⟨z, hz, rfl⟩, rfl⟩
      rwa [Int.toNat_of_nonneg (hB₁_nonneg z hz)]
  have hB₂_card : B₂.card = B.card := by
    have h1 : B₁.card = B.card :=
      Finset.card_image_of_injective B (fun x y hxy ↦ by omega)
    rw [← h1, hB₁_eq]
    exact (Finset.card_image_of_injective B₂ Nat.cast_injective).symm
  have h0_mem₂ : 0 ∈ B₂ := by
    refine Finset.mem_image.mpr ⟨0, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨m₀, B.min'_mem hBne, sub_self m₀⟩
  have hnz_exists : ∃ x ∈ B₂, x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : B₂ ⊆ {0} := fun x hx ↦ Finset.mem_singleton.mpr (hall x hx)
    have hle : B₂.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hnz_exists
  let d : ℕ := B₂.gcd id
  have hd_ne : d ≠ 0 := by
    intro hd0
    exact hx₀_ne (Finset.gcd_eq_zero_iff.mp hd0 x₀ hx₀_mem)
  let A : Finset ℕ := B₂.image fun x ↦ x / d
  refine ⟨A, Finset.mem_image.mpr ⟨0, h0_mem₂, Nat.zero_div d⟩, ?_, ?_, ?_⟩
  · have hdiv_inj : Set.InjOn (fun x ↦ x / d) B₂ := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hdx : d ∣ x := Finset.gcd_dvd hx
      have hdy : d ∣ y := Finset.gcd_dvd hy
      rw [← Nat.mul_div_cancel' hdx, hxy, Nat.mul_div_cancel' hdy]
    rw [Finset.card_image_of_injOn hdiv_inj, hB₂_card]
  · rw [Finset.gcd_image]
    exact Finset.gcd_div_id_eq_one hx₀_mem hx₀_ne
  · intro h
    have hB_eq : B = (A.image Nat.cast : Finset ℤ).image fun x ↦ (d : ℤ) * x + m₀ := by
      ext z
      rw [Finset.mem_image]
      constructor
      · intro hz
        have hz₁ : z - m₀ ∈ B₁ := Finset.mem_image.mpr ⟨z, hz, rfl⟩
        have hz₂ : (z - m₀).toNat ∈ B₂ := Finset.mem_image.mpr ⟨z - m₀, hz₁, rfl⟩
        have hdvd : d ∣ (z - m₀).toNat := Finset.gcd_dvd hz₂
        refine ⟨(((z - m₀).toNat / d : ℕ) : ℤ),
          Finset.mem_image.mpr ⟨(z - m₀).toNat / d,
            Finset.mem_image.mpr ⟨(z - m₀).toNat, hz₂, rfl⟩, rfl⟩, ?_⟩
        have hmul : d * ((z - m₀).toNat / d) = (z - m₀).toNat := Nat.mul_div_cancel' hdvd
        have hcast : (d : ℤ) * (((z - m₀).toNat / d : ℕ) : ℤ) = z - m₀ := by
          norm_cast
          rw [hmul, Int.toNat_of_nonneg (sub_nonneg.mpr (B.min'_le z hz))]
        linarith
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨w, hw₂, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨u, hu₁, rfl⟩ := Finset.mem_image.mp hw₂
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu₁
        have hdvd : d ∣ (b - m₀).toNat := Finset.gcd_dvd (Finset.mem_image.mpr
          ⟨b - m₀, Finset.mem_image.mpr ⟨b, hb, rfl⟩, rfl⟩)
        have hmul : d * ((b - m₀).toNat / d) = (b - m₀).toNat := Nat.mul_div_cancel' hdvd
        have hcast : (d : ℤ) * (((b - m₀).toNat / d : ℕ) : ℤ) = b - m₀ := by
          norm_cast
          rw [hmul, Int.toNat_of_nonneg (sub_nonneg.mpr (B.min'_le b hb))]
        have hbeq : (d : ℤ) * (((b - m₀).toNat / d : ℕ) : ℤ) + m₀ = b := by
          rw [hcast]
          ring
        rw [hbeq]
        exact hb
    conv_lhs => rw [hB_eq]
    rw [card_nsmul_image_affine h (Int.natCast_ne_zero.mpr hd_ne) m₀ (A.image Nat.cast),
      card_nsmul_image_natCast]

end Finset
