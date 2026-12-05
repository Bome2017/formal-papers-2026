module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08799.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Operators for Conjugate `(m, q)`-ary Partitions

This file defines the four generating operators `raise` (`R`), `migrate` (`M`), `shift` (`S`), and
`jump` (`J`) on `Papers.arxiv_2609_08799.ConjAryPartition m q` from Definition 2.1 of Dietz,
Flowers, and Lockard (2026), *A study of m-ary partitions whose conjugates are q-ary*
(`arXiv:2609.08799`), together with their basic size, multiplicity, maximum-exponent,
total-multiplicity, and partial-sum APIs.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.partialSum_eq_sum`,
  `Papers.arxiv_2609_08799.ConjAryPartition.partialSum_maxExp`,
  `Papers.arxiv_2609_08799.ConjAryPartition.partialSum_eq_zero_of_gt`,
  `Papers.arxiv_2609_08799.ConjAryPartition.partialSum_le_partialSum`:
  multiplicity partial-sum helper lemmas.
- `Papers.arxiv_2609_08799.ConjAryPartition.raise`: the raise operator `R`, with `raise_size`,
  `raise_mult`, `raise_maxExp`, `raise_totalMult`, `raise_totalMultExp`, and `raise_partialSum`.
- `Papers.arxiv_2609_08799.ConjAryPartition.migrate`: the migration operator `M`, with
  `migrate_size_add`, `migrate_size`, `migrate_mult`, `migrate_mult_succ`, `migrate_mult_maxExp`,
  `migrate_mult_lt`, `migrate_maxExp`, `migrate_totalMult`, `migrate_totalMultExp`,
  `migrate_partialSum_le`, and `migrate_partialSum_succ`.
- `Papers.arxiv_2609_08799.ConjAryPartition.shift`: the shift operator `S`, with `shift_size`,
  `shift_mult_zero`, `shift_mult_succ`, `shift_maxExp`, `shift_totalMult`, `shift_totalMultExp`,
  `shift_partialSum_zero`, and `shift_partialSum_succ`.
- `Papers.arxiv_2609_08799.ConjAryPartition.jump`: the jump operator `J`, with `jump_size`,
  `jump_mult_zero`, `jump_mult_ne_zero`, `jump_maxExp`, `jump_totalMult`, `jump_totalMultExp`,
  `jump_partialSum_zero`, and `jump_partialSum_pos`.

## Source correspondence

- Definition 2.1: `Papers.arxiv_2609_08799.ConjAryPartition.raise`,
  `Papers.arxiv_2609_08799.ConjAryPartition.migrate`,
  `Papers.arxiv_2609_08799.ConjAryPartition.shift`,
  `Papers.arxiv_2609_08799.ConjAryPartition.jump`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section Helpers

/-- Express `μ.partialSum r` directly as the sum of `μ.mult` over `Finset.Icc r μ.maxExp`. -/
theorem partialSum_eq_sum {m q : ℕ} (μ : ConjAryPartition m q) (r : ℕ) :
    μ.partialSum r = ∑ i ∈ Finset.Icc r μ.maxExp, μ.mult i := by
  rw [partialSum_def, partialPowSum_def]
  exact Finset.sum_congr rfl fun i _ ↦ (mult_def μ i).symm

/-- At `μ.maxExp`, the partial sum `μ.partialSum μ.maxExp` equals `μ.mult μ.maxExp`. -/
@[simp]
theorem partialSum_maxExp {m q : ℕ} (μ : ConjAryPartition m q) :
    μ.partialSum μ.maxExp = μ.mult μ.maxExp := by
  rw [partialSum_eq_sum, Finset.Icc_self, Finset.sum_singleton]

/-- Every partial sum strictly above `μ.maxExp` is `0`. -/
theorem partialSum_eq_zero_of_gt {m q : ℕ} (μ : ConjAryPartition m q) {r : ℕ}
    (hr : μ.maxExp < r) : μ.partialSum r = 0 := by
  rw [partialSum_eq_sum, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Any partial sum `μ.partialSum r` is monotone decreasing in `r`. -/
theorem partialSum_le_partialSum {m q : ℕ} (μ : ConjAryPartition m q) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : μ.partialSum r₂ ≤ μ.partialSum r₁ := by
  rw [partialSum_eq_sum, partialSum_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc hr le_rfl)

private lemma ofPowMults_partialSum {m q : ℕ} (hm : 2 ≤ m) (k : ℕ) (a : ℕ → ℕ)
    (hak : 0 < a k) (hsum : ∀ r ≤ k, ∃ t : ℕ, ∑ i ∈ Finset.Icc r k, a i = q ^ t) (r : ℕ) :
    (ofPowMults hm k a hak hsum).partialSum r = ∑ i ∈ Finset.Icc r k, a i := by
  rw [partialSum_eq_sum, ofPowMults_maxExp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ofPowMults_mult]
  simp [(Finset.mem_Icc.mp hi).2]

end Helpers

section Operators

/-- The **raise** operator `R` on conjugate `(m, q)`-ary partitions, multiplying every multiplicity
by `q` and increasing the total size from `n` to `q * n`. -/
def raise {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    ConjAryPartition m q :=
  ofPowMults hm μ.maxExp (fun i ↦ q * μ.mult i)
    (Nat.mul_pos (by omega : 0 < q) (mult_maxExp_pos hm μ))
    (fun r hr ↦ by
      obtain ⟨t, ht⟩ := μ.exists_partialSum_eq_pow hm hr
      refine ⟨t + 1, ?_⟩
      rw [← Finset.mul_sum, ← partialSum_eq_sum, ht, pow_succ'])

/-- The **migration** operator `M` on conjugate `(m, q)`-ary partitions, moving one part from
`m ^ μ.maxExp` up to `m ^ (μ.maxExp + 1)`. -/
def migrate {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) : ConjAryPartition m q :=
  ofPowMults hm (μ.maxExp + 1)
    (fun i ↦ if i = μ.maxExp + 1 then 1
      else if i = μ.maxExp then μ.mult μ.maxExp - 1 else μ.mult i)
    (by simp)
    (fun r hr ↦ by
      by_cases hrtop : r = μ.maxExp + 1
      · subst hrtop
        exact ⟨0, by simp⟩
      · have hrle : r ≤ μ.maxExp := by omega
        obtain ⟨t, ht⟩ := μ.exists_partialSum_eq_pow hm hrle
        refine ⟨t, ?_⟩
        have hsplit1 : Finset.Icc r (μ.maxExp + 1) =
            insert (μ.maxExp + 1) (Finset.Icc r μ.maxExp) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsplit2 : Finset.Icc r μ.maxExp =
            insert μ.maxExp (Finset.Ico r μ.maxExp) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        have hnot1 : μ.maxExp + 1 ∉ Finset.Icc r μ.maxExp := by
          simp only [Finset.mem_Icc]; omega
        have hnot2 : μ.maxExp ∉ Finset.Ico r μ.maxExp := by
          simp only [Finset.mem_Ico]; omega
        have hcongr :
            ∑ i ∈ Finset.Ico r μ.maxExp,
              (if i = μ.maxExp + 1 then 1
                else if i = μ.maxExp then μ.mult μ.maxExp - 1 else μ.mult i) =
              ∑ i ∈ Finset.Ico r μ.maxExp, μ.mult i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          simp [show i ≠ μ.maxExp + 1 by omega, show i ≠ μ.maxExp by omega]
        have htop : 0 < μ.mult μ.maxExp := mult_maxExp_pos hm μ
        rw [hsplit1, Finset.sum_insert hnot1]
        simp only [↓reduceIte]
        rw [hsplit2, Finset.sum_insert hnot2]
        simp only [show μ.maxExp ≠ μ.maxExp + 1 by omega, ↓reduceIte, hcongr,
          ← add_assoc, Nat.add_sub_cancel' htop, ← Finset.sum_insert hnot2, ← hsplit2,
          ← partialSum_eq_sum, ht])

/-- The **shift** operator `S` on conjugate `(m, q)`-ary partitions, multiplying every part by `m`
and shifting multiplicities up by one index. -/
def shift {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) : ConjAryPartition m q :=
  ofPowMults hm (μ.maxExp + 1)
    (fun i ↦ if i = 0 then 0 else μ.mult (i - 1))
    (by simp [mult_maxExp_pos hm μ])
    (fun r hr ↦ by
      by_cases hr0 : r = 0
      · subst hr0
        obtain ⟨t, ht⟩ := μ.exists_partialSum_eq_pow hm (Nat.zero_le _)
        refine ⟨t, ?_⟩
        have hsplit : Finset.Icc 0 (μ.maxExp + 1) =
            insert 0 ((Finset.Icc 0 μ.maxExp).image (· + 1)) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨_, hi⟩
            cases i with
            | zero => exact Or.inl rfl
            | succ i => exact Or.inr ⟨i, ⟨Nat.zero_le i, by omega⟩, rfl⟩
          · rintro (rfl | ⟨a, ⟨_, ha⟩, rfl⟩) <;> omega
        have hnot : 0 ∉ (Finset.Icc 0 μ.maxExp).image (· + 1) := by simp
        rw [hsplit, Finset.sum_insert hnot]
        simp only [↓reduceIte, zero_add]
        rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
        simpa [partialSum_eq_sum] using ht
      · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
        obtain ⟨t, ht⟩ := μ.exists_partialSum_eq_pow hm (by omega : r - 1 ≤ μ.maxExp)
        refine ⟨t, ?_⟩
        have himg : Finset.Icc r (μ.maxExp + 1) = (Finset.Icc (r - 1) μ.maxExp).image (· + 1) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨hri, hik⟩
            refine ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
            omega
        rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
        have hcongr : ∑ x ∈ Finset.Icc (r - 1) μ.maxExp,
            (if x + 1 = 0 then 0 else μ.mult (x + 1 - 1)) =
            ∑ x ∈ Finset.Icc (r - 1) μ.maxExp, μ.mult x := by
          refine Finset.sum_congr rfl fun x _ ↦ by simp
        rw [hcongr, ← partialSum_eq_sum, ht])

/-- The **jump** operator `J` on conjugate `(m, q)`-ary partitions, adding `q ^ (t + 1) - q ^ t`
parts of size `1` (where `μ.totalMult = q ^ t`). -/
def jump {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    ConjAryPartition m q :=
  ofPowMults hm μ.maxExp
    (fun i ↦ if i = 0 then μ.mult 0 + q ^ (μ.totalMultExp hq + 1) - q ^ μ.totalMultExp hq
      else μ.mult i)
    (by
      have htop := mult_maxExp_pos hm μ
      split_ifs with h
      · have hqle : q ^ μ.totalMultExp hq ≤ q ^ (μ.totalMultExp hq + 1) :=
          Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ _)
        rw [h] at htop
        omega
      · exact htop)
    (fun r hr ↦ by
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨μ.totalMultExp hq + 1, ?_⟩
        have hsplit : Finset.Icc 0 μ.maxExp = insert 0 (Finset.Icc 1 μ.maxExp) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : 0 ∉ Finset.Icc 1 μ.maxExp := by simp
        have hcongr :
            ∑ i ∈ Finset.Icc 1 μ.maxExp,
              (if i = 0 then μ.mult 0 + q ^ (μ.totalMultExp hq + 1) - q ^ μ.totalMultExp hq
                else μ.mult i) =
              ∑ i ∈ Finset.Icc 1 μ.maxExp, μ.mult i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          simp [show i ≠ 0 by omega]
        have hfull : μ.mult 0 + ∑ i ∈ Finset.Icc 1 μ.maxExp, μ.mult i =
            q ^ μ.totalMultExp hq := by
          rw [← Finset.sum_insert hnot, ← hsplit, ← partialSum_eq_sum,
            ← totalMult_eq_partialSum_zero hm μ, pow_totalMultExp μ hq]
        have hqle : q ^ μ.totalMultExp hq ≤ q ^ (μ.totalMultExp hq + 1) :=
          Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ _)
        rw [hsplit, Finset.sum_insert hnot]
        simp only [↓reduceIte, hcongr]
        omega
      · obtain ⟨t, ht⟩ := μ.exists_partialSum_eq_pow hm hr
        refine ⟨t, ?_⟩
        have hcongr :
            ∑ i ∈ Finset.Icc r μ.maxExp,
              (if i = 0 then μ.mult 0 + q ^ (μ.totalMultExp hq + 1) - q ^ μ.totalMultExp hq
                else μ.mult i) =
              ∑ i ∈ Finset.Icc r μ.maxExp, μ.mult i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          simp [show i ≠ 0 by omega]
        rw [hcongr, ← partialSum_eq_sum, ht])

/-! ### Basic API for `raise`, `migrate`, `shift`, and `jump` -/

@[simp]
theorem raise_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (raise hm hq μ).size = q * μ.size := by
  rw [raise, ofPowMults_size]
  have hsum := sum_mult_mul_pow hm μ
  calc
    ∑ i ∈ Finset.range (μ.maxExp + 1), q * μ.mult i * m ^ i
        = ∑ i ∈ Finset.range (μ.maxExp + 1), q * (μ.mult i * m ^ i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    _ = q * ∑ i ∈ Finset.range (μ.maxExp + 1), μ.mult i * m ^ i := by
          rw [← Finset.mul_sum]
    _ = q * μ.size := by rw [hsum]

@[simp]
theorem raise_mult {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) (i : ℕ) :
    (raise hm hq μ).mult i = q * μ.mult i := by
  rw [raise, ofPowMults_mult]
  by_cases hi : i ≤ μ.maxExp
  · simp [hi]
  · simp [hi, mult_eq_zero_of_gt_maxExp hm μ (Nat.lt_of_not_ge hi)]

@[simp]
theorem raise_maxExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (raise hm hq μ).maxExp = μ.maxExp := by
  rw [raise, ofPowMults_maxExp]

@[simp]
theorem raise_totalMult {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (raise hm hq μ).totalMult = q * μ.totalMult := by
  rw [raise, ofPowMults_totalMult, ← Finset.mul_sum, sum_mult_eq_totalMult hm μ]

@[simp]
theorem raise_totalMultExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (raise hm hq μ).totalMultExp hq = μ.totalMultExp hq + 1 := by
  rw [totalMultExp_eq_iff _ hq, raise_totalMult, ← pow_totalMultExp μ hq, pow_succ']

@[simp]
theorem raise_partialSum {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q)
    (r : ℕ) : (raise hm hq μ).partialSum r = q * μ.partialSum r := by
  rw [partialSum_eq_sum, raise_maxExp, partialSum_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [raise_mult]

/-- Size relation `(M λ).size + m ^ λ.maxExp = λ.size + m ^ (λ.maxExp + 1)`. -/
theorem migrate_size_add {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (migrate hm μ).size + m ^ μ.maxExp = μ.size + m ^ (μ.maxExp + 1) := by
  rw [migrate, ofPowMults_size]
  have hsplit : Finset.range (μ.maxExp + 2) =
      insert (μ.maxExp + 1) (insert μ.maxExp (Finset.range μ.maxExp)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  have hnot1 : μ.maxExp + 1 ∉ insert μ.maxExp (Finset.range μ.maxExp) := by
    simp only [Finset.mem_insert, Finset.mem_range]
    omega
  have hnot2 : μ.maxExp ∉ Finset.range μ.maxExp := Finset.notMem_range_self
  have hcongr :
      ∑ i ∈ Finset.range μ.maxExp,
        (if i = μ.maxExp + 1 then 1
          else if i = μ.maxExp then μ.mult μ.maxExp - 1 else μ.mult i) * m ^ i =
        ∑ i ∈ Finset.range μ.maxExp, μ.mult i * m ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [show i ≠ μ.maxExp + 1 by omega, show i ≠ μ.maxExp by omega]
  have htop : 0 < μ.mult μ.maxExp := mult_maxExp_pos hm μ
  have hμ : μ.size =
      μ.mult μ.maxExp * m ^ μ.maxExp + ∑ i ∈ Finset.range μ.maxExp, μ.mult i * m ^ i := by
    rw [← sum_mult_mul_pow hm μ, Finset.sum_range_succ]
    ring
  rw [hsplit, Finset.sum_insert hnot1]
  simp only [↓reduceIte, one_mul]
  rw [Finset.sum_insert hnot2]
  simp only [show μ.maxExp ≠ μ.maxExp + 1 by omega, ↓reduceIte, hcongr, hμ]
  have hmul : (μ.mult μ.maxExp - 1) * m ^ μ.maxExp + m ^ μ.maxExp =
      μ.mult μ.maxExp * m ^ μ.maxExp := by
    calc
      (μ.mult μ.maxExp - 1) * m ^ μ.maxExp + m ^ μ.maxExp
          = (μ.mult μ.maxExp - 1 + 1) * m ^ μ.maxExp := by ring
      _ = μ.mult μ.maxExp * m ^ μ.maxExp := by rw [Nat.sub_add_cancel htop]
  omega

@[simp]
theorem migrate_size {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (migrate hm μ).size = μ.size + m ^ (μ.maxExp + 1) - m ^ μ.maxExp := by
  have h := migrate_size_add hm μ
  have hpow : m ^ μ.maxExp ≤ m ^ (μ.maxExp + 1) :=
    Nat.pow_le_pow_right (by omega : 0 < m) (Nat.le_succ _)
  omega

/-- Full multiplicity formula for `migrate hm μ`. -/
theorem migrate_mult {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) (i : ℕ) :
    (migrate hm μ).mult i =
      if i = μ.maxExp + 1 then 1
      else if i = μ.maxExp then μ.mult μ.maxExp - 1
      else μ.mult i := by
  rw [migrate, ofPowMults_mult]
  by_cases hle : i ≤ μ.maxExp + 1
  · simp [hle]
  · have hgt : μ.maxExp < i := by omega
    simp [hle, show i ≠ μ.maxExp + 1 by omega, show i ≠ μ.maxExp by omega,
      mult_eq_zero_of_gt_maxExp hm μ hgt]

@[simp]
theorem migrate_mult_succ {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (migrate hm μ).mult (μ.maxExp + 1) = 1 := by
  rw [migrate_mult]
  simp

@[simp]
theorem migrate_mult_maxExp {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (migrate hm μ).mult μ.maxExp = μ.mult μ.maxExp - 1 := by
  rw [migrate_mult]
  simp

/-- Below `μ.maxExp`, `migrate` preserves multiplicities. -/
theorem migrate_mult_lt {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) {i : ℕ}
    (hi : i < μ.maxExp) : (migrate hm μ).mult i = μ.mult i := by
  rw [migrate_mult]
  simp [show i ≠ μ.maxExp + 1 by omega, show i ≠ μ.maxExp by omega]

@[simp]
theorem migrate_maxExp {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (migrate hm μ).maxExp = μ.maxExp + 1 := by
  rw [migrate, ofPowMults_maxExp]

@[simp]
theorem migrate_totalMult {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (migrate hm μ).totalMult = μ.totalMult := by
  rw [← sum_mult_eq_totalMult hm, ← sum_mult_eq_totalMult hm, migrate_maxExp,
    Finset.sum_range_succ _ (μ.maxExp + 1), migrate_mult_succ,
    Finset.sum_range_succ _ μ.maxExp, migrate_mult_maxExp,
    Finset.sum_range_succ _ μ.maxExp]
  have hcongr : ∑ i ∈ Finset.range μ.maxExp, (migrate hm μ).mult i =
      ∑ i ∈ Finset.range μ.maxExp, μ.mult i :=
    Finset.sum_congr rfl fun i hi ↦ migrate_mult_lt hm μ (Finset.mem_range.mp hi)
  rw [hcongr]
  have htop := mult_maxExp_pos hm μ
  omega

@[simp]
theorem migrate_totalMultExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (migrate hm μ).totalMultExp hq = μ.totalMultExp hq := by
  rw [totalMultExp_eq_iff _ hq, migrate_totalMult, pow_totalMultExp]

/-- Partial sums at `r ≤ μ.maxExp` are preserved by `migrate`. -/
theorem migrate_partialSum_le {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) {r : ℕ}
    (hr : r ≤ μ.maxExp) : (migrate hm μ).partialSum r = μ.partialSum r := by
  rw [migrate, ofPowMults_partialSum]
  have hsplit1 : Finset.Icc r (μ.maxExp + 1) = insert (μ.maxExp + 1) (Finset.Icc r μ.maxExp) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplit2 : Finset.Icc r μ.maxExp = insert μ.maxExp (Finset.Ico r μ.maxExp) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  have hnot1 : μ.maxExp + 1 ∉ Finset.Icc r μ.maxExp := by simp
  have hnot2 : μ.maxExp ∉ Finset.Ico r μ.maxExp := by simp
  have hcongr : ∑ i ∈ Finset.Ico r μ.maxExp,
      (if i = μ.maxExp + 1 then 1
        else if i = μ.maxExp then μ.mult μ.maxExp - 1 else μ.mult i) =
      ∑ i ∈ Finset.Ico r μ.maxExp, μ.mult i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    simp [show i ≠ μ.maxExp + 1 by omega, show i ≠ μ.maxExp by omega]
  have htop := mult_maxExp_pos hm μ
  rw [hsplit1, Finset.sum_insert hnot1]
  simp only [↓reduceIte]
  rw [hsplit2, Finset.sum_insert hnot2]
  simp only [show μ.maxExp ≠ μ.maxExp + 1 by omega, ↓reduceIte, hcongr, ← add_assoc,
    Nat.add_sub_cancel' htop, ← Finset.sum_insert hnot2, ← hsplit2, partialSum_eq_sum]

@[simp]
theorem migrate_partialSum_succ {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (migrate hm μ).partialSum (μ.maxExp + 1) = 1 := by
  rw [← migrate_maxExp hm μ, partialSum_maxExp, migrate_maxExp, migrate_mult_succ]

@[simp]
theorem shift_size {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (shift hm μ).size = m * μ.size := by
  rw [shift, ofPowMults_size, Finset.sum_range_succ']
  simp only [↓reduceIte, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel]
  rw [← sum_mult_mul_pow hm μ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ']
  ring

@[simp]
theorem shift_mult_zero {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (shift hm μ).mult 0 = 0 := by
  rw [shift, ofPowMults_mult]
  simp

@[simp]
theorem shift_mult_succ {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) (i : ℕ) :
    (shift hm μ).mult (i + 1) = μ.mult i := by
  rw [shift, ofPowMults_mult]
  by_cases hi : i ≤ μ.maxExp
  · simp [hi]
  · simp [show ¬(i + 1 ≤ μ.maxExp + 1) by omega,
      mult_eq_zero_of_gt_maxExp hm μ (Nat.lt_of_not_ge hi)]

@[simp]
theorem shift_maxExp {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (shift hm μ).maxExp = μ.maxExp + 1 := by
  rw [shift, ofPowMults_maxExp]

@[simp]
theorem shift_totalMult {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (shift hm μ).totalMult = μ.totalMult := by
  rw [shift, ofPowMults_totalMult, Finset.sum_range_succ']
  simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
  exact sum_mult_eq_totalMult hm μ

@[simp]
theorem shift_totalMultExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (shift hm μ).totalMultExp hq = μ.totalMultExp hq := by
  rw [totalMultExp_eq_iff _ hq, shift_totalMult, pow_totalMultExp]

@[simp]
theorem shift_partialSum_zero {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) :
    (shift hm μ).partialSum 0 = μ.partialSum 0 := by
  rw [← totalMult_eq_partialSum_zero hm, shift_totalMult, totalMult_eq_partialSum_zero hm]

@[simp]
theorem shift_partialSum_succ {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) (r : ℕ) :
    (shift hm μ).partialSum (r + 1) = μ.partialSum r := by
  rw [partialSum_eq_sum, shift_maxExp, partialSum_eq_sum]
  have himg : Finset.Icc (r + 1) (μ.maxExp + 1) = (Finset.Icc r μ.maxExp).image (· + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨hri, hik⟩; exact ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩; omega
  rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  refine Finset.sum_congr rfl fun i _ ↦ shift_mult_succ hm μ i

@[simp]
theorem jump_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (jump hm hq μ).size = μ.size + q ^ (μ.totalMultExp hq + 1) - q ^ μ.totalMultExp hq := by
  rw [jump, ofPowMults_size, Finset.sum_range_succ']
  simp only [↓reduceIte, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  have hμ : μ.size = (∑ i ∈ Finset.range μ.maxExp, μ.mult (i + 1) * m ^ (i + 1)) + μ.mult 0 := by
    rw [← sum_mult_mul_pow hm μ, Finset.sum_range_succ']
    simp
  have hqle : q ^ μ.totalMultExp hq ≤ q ^ (μ.totalMultExp hq + 1) :=
    Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ _)
  rw [hμ]
  omega

@[simp]
theorem jump_mult_zero {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (jump hm hq μ).mult 0 =
      μ.mult 0 + q ^ (μ.totalMultExp hq + 1) - q ^ μ.totalMultExp hq := by
  rw [jump, ofPowMults_mult]
  simp

/-- At positive exponents `i ≠ 0`, `jump` preserves multiplicities. -/
theorem jump_mult_ne_zero {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q)
    {i : ℕ} (hi : i ≠ 0) : (jump hm hq μ).mult i = μ.mult i := by
  rw [jump, ofPowMults_mult]
  by_cases himax : i ≤ μ.maxExp
  · simp [himax, hi]
  · simp [himax, mult_eq_zero_of_gt_maxExp hm μ (Nat.lt_of_not_ge himax)]

@[simp]
theorem jump_maxExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (jump hm hq μ).maxExp = μ.maxExp := by
  rw [jump, ofPowMults_maxExp]

@[simp]
theorem jump_totalMult {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (jump hm hq μ).totalMult = q ^ (μ.totalMultExp hq + 1) := by
  rw [jump, ofPowMults_totalMult, Finset.sum_range_succ']
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
  have hfull : (∑ i ∈ Finset.range μ.maxExp, μ.mult (i + 1)) + μ.mult 0 =
      q ^ μ.totalMultExp hq := by
    rw [← Finset.sum_range_succ', sum_mult_eq_totalMult hm μ, pow_totalMultExp μ hq]
  have hqle : q ^ μ.totalMultExp hq ≤ q ^ (μ.totalMultExp hq + 1) :=
    Nat.pow_le_pow_right (by omega : 0 < q) (Nat.le_succ _)
  omega

@[simp]
theorem jump_totalMultExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (jump hm hq μ).totalMultExp hq = μ.totalMultExp hq + 1 := by
  rw [totalMultExp_eq_iff _ hq, jump_totalMult]

@[simp]
theorem jump_partialSum_zero {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    (jump hm hq μ).partialSum 0 = q ^ (μ.totalMultExp hq + 1) := by
  rw [← totalMult_eq_partialSum_zero hm, jump_totalMult]

/-- Positive-index partial sums are preserved by `jump`. -/
theorem jump_partialSum_pos {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q)
    {r : ℕ} (hr : 1 ≤ r) : (jump hm hq μ).partialSum r = μ.partialSum r := by
  rw [partialSum_eq_sum, jump_maxExp, partialSum_eq_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  exact jump_mult_ne_zero hm hq μ (by omega)

end Operators
end Papers.arxiv_2609_08799.ConjAryPartition
