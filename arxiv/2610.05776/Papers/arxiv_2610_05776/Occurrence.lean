module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Ashburn, "On three conjectures of
   Kimberling concerning the array $\lfloor k\varphi^n\rfloor$", arXiv:2610.05776,
   https://arxiv.org/abs/2610.05776. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2610_05776.Disjointness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Occurrence Counts, Odd-Indexed Lucas Numbers, and Proof of Kimberling's Third Conjecture

Section 4 of Alex Ashburn's paper
*On three conjectures of Kimberling concerning the array $\lfloor k\varphi^n\rfloor$*
(`arXiv:2610.05776`):

- Upper bound `1 ≤ occCount N ≤ ⌈log_φ (N + 1) / 2⌉₊` for $N \ge 1$ (`occCount_le_ceil_logb`).
- Odd-indexed Lucas row sets (`rowSet_lucas_odd`, `occCount_lucas_odd`,
  `occCount_lucas_four_mul_sub_five`, ): exact determination of
  $\mathcal{M}(L_m)$ and $a(L_m)$ for odd $m \ge 3$, giving $a(L_{4v-5}) = v$ for all $v \ge 2$.
- Stability lemma `one_sub_lt_fract_add_iff_of_lt_distInt` for open arc membership under small
  perturbations.
- Lucas shift invariance (`rowSet_add_lucas_eq`, `occCount_add_lucas_eq`, )
  and the exceptional $N + 1 = L_{2e}$ characterization (`rowSet_add_lucas_of_succ_eq_lucas`).
- Infinite occurrence theorem (`infinite_occCount_eq`, ) and concrete
  consequences `4 + L_b` and `29 + L_b`, settling Kimberling's third conjecture
  (`conjecture_occ`, ).

## Main declarations

- `Papers.arxiv_2610_05776.occCount_le_ceil_logb`
- `Papers.arxiv_2610_05776.rowSet_lucas_odd`, `Papers.arxiv_2610_05776.occCount_lucas_odd`,
  `Papers.arxiv_2610_05776.occCount_lucas_four_mul_sub_five`
- `Papers.arxiv_2610_05776.one_sub_lt_fract_add_iff_of_lt_distInt`
- `Papers.arxiv_2610_05776.rowSet_add_lucas_eq`,
  `Papers.arxiv_2610_05776.occCount_add_lucas_eq`,
  `Papers.arxiv_2610_05776.rowSet_add_lucas_of_succ_eq_lucas`
- `Papers.arxiv_2610_05776.infinite_occCount_eq`, `Papers.arxiv_2610_05776.conjecture_occ`

## Source correspondence

* `kimberling_golden_array.tex` (`arXiv:2610.05776`):
  * Section 4: `occCount_le_ceil_logb`.
  * Proposition : `rowSet_lucas_odd`, `occCount_lucas_odd`,
    `occCount_lucas_four_mul_sub_five`.
  * Lemma : `one_sub_lt_fract_add_iff_of_lt_distInt`,
    `rowSet_add_lucas_eq`, `occCount_add_lucas_eq`.
  * Remark after : `rowSet_add_lucas_of_succ_eq_lucas`.
  * Theorem  & Conjecture : `infinite_occCount_eq`,
    `conjecture_occ`, `occCount_four_add_lucas`, `occCount_twentyNine_add_lucas`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05776

open Real

/-! ### Logarithmic upper bound on `occCount` -/

section UpperBound

/-- For every $N \in \mathbb{N}$ (and in particular every $N \ge 1$, where also $1 \le a(N)$),
$a(N) \le \lceil \log_\varphi(N + 1) / 2 \rceil_+$. -/
theorem occCount_le_ceil_logb (N : ℕ) :
    occCount N ≤ ⌈Real.logb Real.goldenRatio ((N : ℝ) + 1) / 2⌉₊ := by
  set M := ⌈Real.logb Real.goldenRatio ((N : ℝ) + 1) / 2⌉₊
  set S := (finite_rowSet N).toFinset
  have hS_card : occCount N = S.card := occCount_eq_toFinset_card N
  have hsub : ∀ m ∈ S, (m - 1) / 2 ∈ Finset.range M := by
    intro m hm
    rw [Set.Finite.mem_toFinset, mem_rowSet_iff] at hm
    have hpow : Real.goldenRatio ^ m < (N : ℝ) + 1 :=
      pow_lt_of_mem_rowSet (mem_rowSet_iff.mpr hm)
    have hm_lt_log : (m : ℝ) < Real.logb Real.goldenRatio ((N : ℝ) + 1) := by
      have hNpos : 0 < (N : ℝ) + 1 := by positivity
      rw [Real.lt_logb_iff_rpow_lt Real.one_lt_goldenRatio hNpos, Real.rpow_natCast]
      exact hpow
    have hlog_le : Real.logb Real.goldenRatio ((N : ℝ) + 1) ≤ 2 * (M : ℝ) := by
      have hceil : Real.logb Real.goldenRatio ((N : ℝ) + 1) / 2 ≤ (M : ℝ) := Nat.le_ceil _
      linarith
    have hm_lt_2M : m < 2 * M := by
      have hm_lt_R : (m : ℝ) < ((2 * M : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hm_lt_R
    rw [Finset.mem_range]
    have hm1 : 1 ≤ m := hm.1
    omega
  have hinj : Set.InjOn (fun m ↦ (m - 1) / 2) (S : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_rowSet_iff] at hm₁ hm₂
    dsimp only at heq
    have hm₁1 : 1 ≤ m₁ := hm₁.1
    have hm₂1 : 1 ≤ m₂ := hm₂.1
    by_contra hne
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hlt
    · have hd₁ := Nat.div_add_mod (m₁ - 1) 2
      have hd₂ := Nat.div_add_mod (m₂ - 1) 2
      have hr₁ := Nat.mod_lt (m₁ - 1) (by omega : 0 < 2)
      have hr₂ := Nat.mod_lt (m₂ - 1) (by omega : 0 < 2)
      have hm₂_eq : m₂ = m₁ + 1 := by omega
      subst hm₂_eq
      exact Set.disjoint_left.mp (disjoint_row_succ hm₁.1) hm₁.2 hm₂.2
    · exact hne rfl
    · have hd₁ := Nat.div_add_mod (m₁ - 1) 2
      have hd₂ := Nat.div_add_mod (m₂ - 1) 2
      have hr₁ := Nat.mod_lt (m₁ - 1) (by omega : 0 < 2)
      have hr₂ := Nat.mod_lt (m₂ - 1) (by omega : 0 < 2)
      have hm₁_eq : m₁ = m₂ + 1 := by omega
      subst hm₁_eq
      exact Set.disjoint_left.mp (disjoint_row_succ hm₂.1) hm₂.2 hm₁.2
  calc occCount N
      = S.card := hS_card
    _ ≤ (Finset.range M).card := Finset.card_le_card_of_injOn _ hsub hinj
    _ = M := Finset.card_range M

end UpperBound

/-! ### Odd-indexed Lucas numbers -/

section LucasRows

private lemma one_sub_inv_goldenRatio_sq :
    1 - (Real.goldenRatio ^ 2)⁻¹ = Real.goldenRatio⁻¹ := by
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hsum : Real.goldenRatio⁻¹ + (Real.goldenRatio ^ 2)⁻¹ = 1 := by
    calc Real.goldenRatio⁻¹ + (Real.goldenRatio ^ 2)⁻¹
        = (Real.goldenRatio + 1) * (Real.goldenRatio ^ 2)⁻¹ := by
          rw [add_mul, one_mul, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      _ = Real.goldenRatio ^ 2 * (Real.goldenRatio ^ 2)⁻¹ := by rw [hsq]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hne)
  linarith

private lemma one_sub_inv_goldenRatio_pow_ge_two {i : ℕ} (hi : 2 ≤ i) :
    Real.goldenRatio⁻¹ ≤ 1 - (Real.goldenRatio ^ i)⁻¹ := by
  have hle : Real.goldenRatio ^ 2 ≤ Real.goldenRatio ^ i :=
    pow_le_pow_right₀ Real.one_lt_goldenRatio.le hi
  have hinv : (Real.goldenRatio ^ i)⁻¹ ≤ (Real.goldenRatio ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos Real.goldenRatio_pos 2) hle
  linarith [one_sub_inv_goldenRatio_sq]

private lemma inv_goldenRatio_add_inv_sq :
    Real.goldenRatio⁻¹ + (Real.goldenRatio ^ 2)⁻¹ = 1 := by
  linarith [one_sub_inv_goldenRatio_sq]

/-- For every odd $m \ge 3$,
$\mathcal{M}(L_m) = \{i \text{ odd} : 1 \le i \le (m - 1) / 2\} \cup \{m\}$. -/
theorem rowSet_lucas_odd {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    rowSet (Nat.lucas m) =
      ((insert m ((Finset.Icc 1 ((m - 1) / 2)).filter Odd) : Finset ℕ) : Set ℕ) := by
  have hLm_eq : (Nat.lucas m : ℝ) = Real.goldenRatio ^ m - (Real.goldenRatio ^ m)⁻¹ := by
    have h := goldenRatio_pow_eq_lucas_sub m
    rw [hm_odd.neg_one_pow] at h
    linarith
  have hm1 : 1 ≤ m := by omega
  have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  ext i
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, mem_rowSet_iff]
  constructor
  · rintro ⟨hi1, himem⟩
    rw [mem_row_iff_fract hi1] at himem
    have hprod : (Nat.lucas m : ℝ) * (Real.goldenRatio ^ i)⁻¹ =
        Real.goldenRatio ^ m * (Real.goldenRatio ^ i)⁻¹ -
          (Real.goldenRatio ^ m)⁻¹ * (Real.goldenRatio ^ i)⁻¹ := by
      rw [hLm_eq, sub_mul]
    rcases lt_trichotomy i m with him | rfl | hmi
    · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m - i by omega)
      have hk_def : m = i + (k + 1) := by omega
      have hpow_sub : Real.goldenRatio ^ m * (Real.goldenRatio ^ i)⁻¹ =
          Real.goldenRatio ^ (k + 1) := by
        rw [hk_def, pow_add, mul_comm (Real.goldenRatio ^ i),
          mul_inv_cancel_right₀ (pow_ne_zero i hφ_pos.ne')]
      have hpow_sum : (Real.goldenRatio ^ m)⁻¹ * (Real.goldenRatio ^ i)⁻¹ =
          (Real.goldenRatio ^ (m + i))⁻¹ := by
        rw [← mul_inv, ← pow_add]
      rw [hpow_sub, hpow_sum] at hprod
      rcases Nat.even_or_odd i with hi_even | hi_odd
      · exfalso
        have hk_odd : Odd (k + 1) := by
          obtain ⟨a, ha⟩ := hm_odd
          obtain ⟨b, hb⟩ := hi_even
          exact ⟨a - b, by omega⟩
        have hLk : Real.goldenRatio ^ (k + 1) =
            (Nat.lucas (k + 1) : ℝ) + (Real.goldenRatio ^ (k + 1))⁻¹ := by
          have h := goldenRatio_pow_eq_lucas_sub (k + 1)
          rw [hk_odd.neg_one_pow] at h
          linarith
        rw [hLk] at hprod
        have hrem_pos : 0 < (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹ := by
          have hlt : Real.goldenRatio ^ (k + 1) < Real.goldenRatio ^ (m + i) :=
            pow_lt_pow_right₀ hφ_gt (by omega)
          exact sub_pos.mpr (inv_strictAnti₀ (pow_pos hφ_pos _) hlt)
        have hrem_lt_inv :
            (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹ <
              Real.goldenRatio⁻¹ := by
          have h1 : (Real.goldenRatio ^ (k + 1))⁻¹ ≤ Real.goldenRatio⁻¹ := by
            have h1' : (Real.goldenRatio ^ (k + 1))⁻¹ ≤ (Real.goldenRatio ^ 1)⁻¹ :=
              inv_anti₀ (pow_pos hφ_pos 1) (pow_le_pow_right₀ hφ_gt.le (by omega : 1 ≤ k + 1))
            simpa only [pow_one] using h1'
          have h2 : 0 < (Real.goldenRatio ^ (m + i))⁻¹ := inv_pos.mpr (pow_pos hφ_pos _)
          linarith
        have hrem_lt_one :
            (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹ < 1 :=
          hrem_lt_inv.trans (inv_lt_one_of_one_lt₀ hφ_gt)
        have hfract : Int.fract ((Nat.lucas m : ℝ) * (Real.goldenRatio ^ i)⁻¹) =
            (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹ := by
          rw [hprod, show (Nat.lucas (k + 1) : ℝ) +
              (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹ =
              ((Nat.lucas (k + 1) : ℤ) : ℝ) +
                ((Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹) by
              push_cast; ring,
            add_comm, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hrem_pos.le, hrem_lt_one⟩]
        have hi2 : 2 ≤ i := by
          obtain ⟨b, hb⟩ := hi_even
          omega
        have hbound := one_sub_inv_goldenRatio_pow_ge_two hi2
        linarith
      · right
        refine ⟨⟨hi1, ?_⟩, hi_odd⟩
        have hk_even : Even (k + 1) := by
          obtain ⟨a, ha⟩ := hm_odd
          obtain ⟨b, hb⟩ := hi_odd
          exact ⟨a - b, by omega⟩
        have hLk : Real.goldenRatio ^ (k + 1) =
            (Nat.lucas (k + 1) : ℝ) - (Real.goldenRatio ^ (k + 1))⁻¹ := by
          have h := goldenRatio_pow_eq_lucas_sub (k + 1)
          rw [hk_even.neg_one_pow] at h
          linarith
        rw [hLk] at hprod
        have hk2 : 2 ≤ k + 1 := by
          obtain ⟨c, hc⟩ := hk_even
          omega
        have hsum_pos :
            0 < (Real.goldenRatio ^ (k + 1))⁻¹ + (Real.goldenRatio ^ (m + i))⁻¹ := by
          positivity
        have hsum_lt_one :
            (Real.goldenRatio ^ (k + 1))⁻¹ + (Real.goldenRatio ^ (m + i))⁻¹ < 1 := by
          have h1 : (Real.goldenRatio ^ (k + 1))⁻¹ ≤ (Real.goldenRatio ^ 2)⁻¹ :=
            inv_anti₀ (pow_pos hφ_pos _) (pow_le_pow_right₀ hφ_gt.le hk2)
          have h2 : (Real.goldenRatio ^ (m + i))⁻¹ ≤ (Real.goldenRatio ^ 4)⁻¹ :=
            inv_anti₀ (pow_pos hφ_pos _) (pow_le_pow_right₀ hφ_gt.le (by omega))
          have h4 : (Real.goldenRatio ^ 4)⁻¹ < Real.goldenRatio⁻¹ :=
            inv_strictAnti₀ hφ_pos (by
              simpa [pow_one] using pow_lt_pow_right₀ hφ_gt (by omega : 1 < 4))
          linarith [inv_goldenRatio_add_inv_sq]
        have hL_pos : 1 ≤ Nat.lucas (k + 1) := Nat.one_le_lucas (k + 1)
        have hfract : Int.fract ((Nat.lucas m : ℝ) * (Real.goldenRatio ^ i)⁻¹) =
            1 - (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹ := by
          rw [hprod, show (Nat.lucas (k + 1) : ℝ) - (Real.goldenRatio ^ (k + 1))⁻¹ -
              (Real.goldenRatio ^ (m + i))⁻¹ =
              (1 - (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹) +
                (((Nat.lucas (k + 1) : ℤ) - 1 : ℤ) : ℝ) by push_cast; ring,
            Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hfract] at himem
        have hcond : (Real.goldenRatio ^ (k + 1))⁻¹ + (Real.goldenRatio ^ (m + i))⁻¹ <
            (Real.goldenRatio ^ i)⁻¹ := by
          linarith
        by_contra hgt
        push Not at hgt
        have hi_ge : (m - 1) / 2 + 1 ≤ i := by omega
        have hk_lt_i : k + 1 < i := by
          obtain ⟨a, ha⟩ := hm_odd
          omega
        have hmono : (Real.goldenRatio ^ i)⁻¹ < (Real.goldenRatio ^ (k + 1))⁻¹ :=
          inv_strictAnti₀ (pow_pos hφ_pos _) (pow_lt_pow_right₀ hφ_gt hk_lt_i)
        have hpos2 : 0 < (Real.goldenRatio ^ (m + i))⁻¹ := inv_pos.mpr (pow_pos hφ_pos _)
        linarith
    · left
      rfl
    · exfalso
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i - m by omega)
      have hi_def : i = m + (k + 1) := by omega
      have hpow_sub : Real.goldenRatio ^ m * (Real.goldenRatio ^ i)⁻¹ =
          (Real.goldenRatio ^ (k + 1))⁻¹ := by
        rw [hi_def, pow_add, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero m hφ_pos.ne'), one_mul]
      have hpow_sum : (Real.goldenRatio ^ m)⁻¹ * (Real.goldenRatio ^ i)⁻¹ =
          (Real.goldenRatio ^ (m + i))⁻¹ := by
        rw [← mul_inv, ← pow_add]
      rw [hpow_sub, hpow_sum] at hprod
      have hpos : 0 < (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹ := by
        have hlt : Real.goldenRatio ^ (k + 1) < Real.goldenRatio ^ (m + i) :=
          pow_lt_pow_right₀ hφ_gt (by omega)
        exact sub_pos.mpr (inv_strictAnti₀ (pow_pos hφ_pos _) hlt)
      have hlt_inv :
          (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹ <
            Real.goldenRatio⁻¹ := by
        have h1 : (Real.goldenRatio ^ (k + 1))⁻¹ ≤ Real.goldenRatio⁻¹ := by
          have h1' : (Real.goldenRatio ^ (k + 1))⁻¹ ≤ (Real.goldenRatio ^ 1)⁻¹ :=
            inv_anti₀ (pow_pos hφ_pos 1) (pow_le_pow_right₀ hφ_gt.le (by omega : 1 ≤ k + 1))
          simpa only [pow_one] using h1'
        have h2 : 0 < (Real.goldenRatio ^ (m + i))⁻¹ := inv_pos.mpr (pow_pos hφ_pos _)
        linarith
      have hlt_one : (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹ < 1 :=
        hlt_inv.trans (inv_lt_one_of_one_lt₀ hφ_gt)
      have hfract : Int.fract ((Nat.lucas m : ℝ) * (Real.goldenRatio ^ i)⁻¹) =
          (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹ := by
        rw [hprod, Int.fract_eq_self.mpr ⟨hpos.le, hlt_one⟩]
      have hbound := one_sub_inv_goldenRatio_pow_ge_two (by omega : 2 ≤ i)
      linarith
  · rintro (hi_eq | ⟨⟨hi1, hi_le⟩, hi_odd⟩)
    · rw [hi_eq]
      refine ⟨hm1, ?_⟩
      rw [mem_row_iff_fract hm1]
      have hprod : (Nat.lucas m : ℝ) * (Real.goldenRatio ^ m)⁻¹ =
          1 - (Real.goldenRatio ^ (2 * m))⁻¹ := by
        rw [hLm_eq, sub_mul, mul_inv_cancel₀ (pow_ne_zero m hφ_pos.ne'), ← mul_inv, ← pow_add,
          ← two_mul]
      have hpos2m : 0 < (Real.goldenRatio ^ (2 * m))⁻¹ := inv_pos.mpr (pow_pos hφ_pos _)
      have hlt_m : (Real.goldenRatio ^ (2 * m))⁻¹ < (Real.goldenRatio ^ m)⁻¹ :=
        inv_strictAnti₀ (pow_pos hφ_pos _) (pow_lt_pow_right₀ hφ_gt (by omega))
      have hlt_one : (Real.goldenRatio ^ (2 * m))⁻¹ < 1 :=
        hlt_m.trans (inv_lt_one_of_one_lt₀ (one_lt_goldenRatio_pow hm1))
      have hfract : Int.fract ((Nat.lucas m : ℝ) * (Real.goldenRatio ^ m)⁻¹) =
          1 - (Real.goldenRatio ^ (2 * m))⁻¹ := by
        rw [hprod, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfract]
      linarith
    · refine ⟨hi1, ?_⟩
      rw [mem_row_iff_fract hi1]
      have him : i < m := by
        obtain ⟨a, ha⟩ := hm_odd
        omega
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m - i by omega)
      have hk_def : m = i + (k + 1) := by omega
      have hk_even : Even (k + 1) := by
        obtain ⟨a, ha⟩ := hm_odd
        obtain ⟨b, hb⟩ := hi_odd
        exact ⟨a - b, by omega⟩
      have hk2 : 2 ≤ k + 1 := by
        obtain ⟨c, hc⟩ := hk_even
        omega
      have hLk : Real.goldenRatio ^ (k + 1) =
          (Nat.lucas (k + 1) : ℝ) - (Real.goldenRatio ^ (k + 1))⁻¹ := by
        have h := goldenRatio_pow_eq_lucas_sub (k + 1)
        rw [hk_even.neg_one_pow] at h
        linarith
      have hprod : (Nat.lucas m : ℝ) * (Real.goldenRatio ^ i)⁻¹ =
          (Nat.lucas (k + 1) : ℝ) - (Real.goldenRatio ^ (k + 1))⁻¹ -
            (Real.goldenRatio ^ (m + i))⁻¹ := by
        have hpow_sub : Real.goldenRatio ^ m * (Real.goldenRatio ^ i)⁻¹ =
            Real.goldenRatio ^ (k + 1) := by
          rw [hk_def, pow_add, mul_comm (Real.goldenRatio ^ i),
            mul_inv_cancel_right₀ (pow_ne_zero i hφ_pos.ne')]
        have hpow_sum : (Real.goldenRatio ^ m)⁻¹ * (Real.goldenRatio ^ i)⁻¹ =
            (Real.goldenRatio ^ (m + i))⁻¹ := by
          rw [← mul_inv, ← pow_add]
        calc (Nat.lucas m : ℝ) * (Real.goldenRatio ^ i)⁻¹
            = Real.goldenRatio ^ m * (Real.goldenRatio ^ i)⁻¹ -
                (Real.goldenRatio ^ m)⁻¹ * (Real.goldenRatio ^ i)⁻¹ := by rw [hLm_eq, sub_mul]
          _ = Real.goldenRatio ^ (k + 1) - (Real.goldenRatio ^ (m + i))⁻¹ := by
              rw [hpow_sub, hpow_sum]
          _ = (Nat.lucas (k + 1) : ℝ) - (Real.goldenRatio ^ (k + 1))⁻¹ -
                (Real.goldenRatio ^ (m + i))⁻¹ := by nth_rw 1 [hLk]
      have hsum_pos : 0 < (Real.goldenRatio ^ (k + 1))⁻¹ + (Real.goldenRatio ^ (m + i))⁻¹ := by
        positivity
      have hsum_lt_one : (Real.goldenRatio ^ (k + 1))⁻¹ + (Real.goldenRatio ^ (m + i))⁻¹ < 1 := by
        have h1 : (Real.goldenRatio ^ (k + 1))⁻¹ ≤ (Real.goldenRatio ^ 2)⁻¹ :=
          inv_anti₀ (pow_pos hφ_pos _) (pow_le_pow_right₀ hφ_gt.le hk2)
        have h2 : (Real.goldenRatio ^ (m + i))⁻¹ ≤ (Real.goldenRatio ^ 4)⁻¹ :=
          inv_anti₀ (pow_pos hφ_pos _) (pow_le_pow_right₀ hφ_gt.le (by omega))
        have h4 : (Real.goldenRatio ^ 4)⁻¹ < Real.goldenRatio⁻¹ :=
          inv_strictAnti₀ hφ_pos (by
            simpa [pow_one] using pow_lt_pow_right₀ hφ_gt (by omega : 1 < 4))
        linarith [inv_goldenRatio_add_inv_sq]
      have hfract : Int.fract ((Nat.lucas m : ℝ) * (Real.goldenRatio ^ i)⁻¹) =
          1 - (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹ := by
        rw [hprod, show (Nat.lucas (k + 1) : ℝ) - (Real.goldenRatio ^ (k + 1))⁻¹ -
            (Real.goldenRatio ^ (m + i))⁻¹ =
            (1 - (Real.goldenRatio ^ (k + 1))⁻¹ - (Real.goldenRatio ^ (m + i))⁻¹) +
              (((Nat.lucas (k + 1) : ℤ) - 1 : ℤ) : ℝ) by push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfract]
      have h1 : i + 1 ≤ k + 1 := by
        obtain ⟨a, ha⟩ := hm_odd
        omega
      have hinv1 : (Real.goldenRatio ^ (k + 1))⁻¹ ≤ (Real.goldenRatio ^ (i + 1))⁻¹ :=
        inv_anti₀ (pow_pos hφ_pos _) (pow_le_pow_right₀ hφ_gt.le h1)
      have hinv2 : (Real.goldenRatio ^ (m + i))⁻¹ ≤ (Real.goldenRatio ^ (i + 2))⁻¹ :=
        inv_anti₀ (pow_pos hφ_pos _) (pow_le_pow_right₀ hφ_gt.le (by omega))
      have hstrict : (Real.goldenRatio ^ (m + i))⁻¹ < (Real.goldenRatio ^ (i + 2))⁻¹ :=
        inv_strictAnti₀ (pow_pos hφ_pos _) (pow_lt_pow_right₀ hφ_gt (by omega))
      have hsplit' : (Real.goldenRatio ^ (i + 1))⁻¹ + (Real.goldenRatio ^ (i + 2))⁻¹ =
          (Real.goldenRatio ^ i)⁻¹ := by
        have hid : Real.goldenRatio⁻¹ + (Real.goldenRatio ^ 2)⁻¹ = 1 := inv_goldenRatio_add_inv_sq
        calc (Real.goldenRatio ^ (i + 1))⁻¹ + (Real.goldenRatio ^ (i + 2))⁻¹
            = (Real.goldenRatio ^ i)⁻¹ * (Real.goldenRatio⁻¹ + (Real.goldenRatio ^ 2)⁻¹) := by
              simp only [pow_add, mul_inv, pow_one]; ring
          _ = (Real.goldenRatio ^ i)⁻¹ := by rw [hid, mul_one]
      linarith

private lemma card_filter_Icc_odd (n : ℕ) :
    ((Finset.Icc 1 n).filter Odd).card = (n + 1) / 2 := by
  have himg : (Finset.Icc 1 n).filter Odd =
      (Finset.range ((n + 1) / 2)).image (fun t ↦ 2 * t + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hi1, hin⟩, ⟨t, rfl⟩⟩
      exact ⟨t, by omega, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨t, rfl⟩⟩
  rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

/-- For every odd $m \ge 3$, $a(L_m) = \lfloor (m + 1) / 4 \rfloor + 1$. -/
theorem occCount_lucas_odd {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    occCount (Nat.lucas m) = (m + 1) / 4 + 1 := by
  rw [occCount_eq_finset_card (rowSet_lucas_odd hm_odd hm3)]
  have hm_not : m ∉ (Finset.Icc 1 ((m - 1) / 2)).filter Odd := by
    simp only [Finset.mem_filter, Finset.mem_Icc, not_and]
    intro h _
    omega
  rw [Finset.card_insert_of_notMem hm_not, card_filter_Icc_odd]
  obtain ⟨a, rfl⟩ := hm_odd
  omega

/-- For every $v \ge 2$, $a(L_{4v - 5}) = v$. -/
theorem occCount_lucas_four_mul_sub_five {v : ℕ} (hv : 2 ≤ v) :
    occCount (Nat.lucas (4 * v - 5)) = v := by
  have hm_odd : Odd (4 * v - 5) := ⟨2 * v - 3, by omega⟩
  have hm3 : 3 ≤ 4 * v - 5 := by omega
  rw [occCount_lucas_odd hm_odd hm3]
  omega

end LucasRows

/-! ### Lucas shift lemma and infinite occurrence counts -/

section LucasShiftAndConjecture

/-- Open-arc stability under small perturbation: if `|δ| < Real.distInt x` and
`|δ| < Real.distInt (x + ε)`, then `1 - ε < Int.fract (x + δ) ↔ 1 - ε < Int.fract x`. -/
theorem one_sub_lt_fract_add_iff_of_lt_distInt {x δ ε : ℝ}
    (hx : |δ| < Real.distInt x) (hxε : |δ| < Real.distInt (x + ε)) :
    1 - ε < Int.fract (x + δ) ↔ 1 - ε < Int.fract x := by
  set k : ℤ := ⌊x⌋
  have hk_le : (k : ℝ) ≤ x := Int.floor_le x
  have hlt_k1 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hk_dist : Real.distInt x ≤ |x - (k : ℝ)| := Real.distInt_le_abs_sub_int x k
  have hk1_dist : Real.distInt x ≤ |x - ((k + 1 : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int x (k + 1)
  have hlo : (k : ℝ) < x + δ := by
    have habs : |x - (k : ℝ)| = x - (k : ℝ) := abs_of_nonneg (sub_nonneg.mpr hk_le)
    have hgt : |δ| < x - (k : ℝ) := lt_of_lt_of_le hx (habs ▸ hk_dist)
    linarith [neg_le_abs δ]
  have hhi : x + δ < (k : ℝ) + 1 := by
    have habs : |x - ((k + 1 : ℤ) : ℝ)| = (k : ℝ) + 1 - x := by
      push_cast
      rw [abs_of_nonpos (by linarith)]
      ring
    have hgt : |δ| < (k : ℝ) + 1 - x := lt_of_lt_of_le hx (habs ▸ hk1_dist)
    linarith [le_abs_self δ]
  have hfl : ⌊x + δ⌋ = k := by
    rw [Int.floor_eq_iff]
    exact ⟨hlo.le, hhi⟩
  have hfr_x : Int.fract x = x - (k : ℝ) := (Int.self_sub_floor x).symm
  have hfr_xd : Int.fract (x + δ) = x + δ - (k : ℝ) := by
    rw [← Int.self_sub_floor, hfl]
  have hdist_k1 : Real.distInt (x + ε) ≤ |x + ε - ((k + 1 : ℤ) : ℝ)| :=
    Real.distInt_le_abs_sub_int (x + ε) (k + 1)
  rw [hfr_x, hfr_xd]
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have hnonpos : x + ε - ((k + 1 : ℤ) : ℝ) ≤ 0 := by
      push_cast
      linarith
    have habs : |x + ε - ((k + 1 : ℤ) : ℝ)| = (k : ℝ) + 1 - x - ε := by
      rw [abs_of_nonpos hnonpos]
      push_cast
      ring
    have hgt : |δ| < (k : ℝ) + 1 - x - ε := lt_of_lt_of_le hxε (habs ▸ hdist_k1)
    linarith [le_abs_self δ]
  · intro hlt
    have hpos : 0 < x + ε - ((k + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have habs : |x + ε - ((k + 1 : ℤ) : ℝ)| = x + ε - (k : ℝ) - 1 := by
      rw [abs_of_pos hpos]
      push_cast
      ring
    have hgt : |δ| < x + ε - (k : ℝ) - 1 := lt_of_lt_of_le hxε (habs ▸ hdist_k1)
    linarith [neg_le_abs δ]

private lemma inv_goldenRatio_add_inv_cube_add_inv_pow_four :
    (Real.goldenRatio ^ 3)⁻¹ + Real.goldenRatio⁻¹ + (Real.goldenRatio ^ 4)⁻¹ = 1 := by
  have h2_inv : (Real.goldenRatio ^ 2)⁻¹ = (Real.goldenRatio ^ 3)⁻¹ + (Real.goldenRatio ^ 4)⁻¹ := by
    have hsum : (Real.goldenRatio ^ 2)⁻¹ * (Real.goldenRatio⁻¹ + (Real.goldenRatio ^ 2)⁻¹) =
        (Real.goldenRatio ^ 3)⁻¹ + (Real.goldenRatio ^ 4)⁻¹ := by
      rw [mul_add, ← mul_inv, ← mul_inv,
        show Real.goldenRatio ^ 2 * Real.goldenRatio = Real.goldenRatio ^ 3 by ring,
        show Real.goldenRatio ^ 2 * Real.goldenRatio ^ 2 = Real.goldenRatio ^ 4 by ring]
    rw [inv_goldenRatio_add_inv_sq, mul_one] at hsum
    exact hsum
  have hsum : (Real.goldenRatio ^ 2)⁻¹ + Real.goldenRatio⁻¹ = 1 := by
    linarith [inv_goldenRatio_add_inv_sq]
  linarith

private lemma two_mul_inv_goldenRatio_sq_lt_one :
    2 * (Real.goldenRatio ^ 2)⁻¹ < 1 := by
  have hbounds := goldenRatio_bounds
  have hsq : 2 < Real.goldenRatio ^ 2 := by
    rw [Real.goldenRatio_sq]
    linarith
  rw [← div_eq_mul_inv, div_lt_one (pow_pos Real.goldenRatio_pos 2)]
  exact hsq

private lemma mem_rowSet_add_lucas_iff_aux {N b i : ℕ} (hN : 1 ≤ N) (hb_even : Even b)
    (hb_ge : 2 * (⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3) ≤ b)
    (hb_small : 6 * ((N : ℝ) + 1) *
      Real.goldenRatio ^ ((2 * ((⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3 : ℕ) : ℤ) -
        1 - (b : ℤ))) < 1) :
    i ∈ rowSet (N + Nat.lucas b) ↔
      i ∈ rowSet N ∨
        (Even i ∧ ∃ e : ℕ, 1 ≤ e ∧ N + 1 = Nat.lucas (2 * e) ∧ i = b / 2 + e) := by
  set R := ⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3
  set M := N + Nat.lucas b
  have hR3 : 3 ≤ R := by omega
  have hb6 : 6 ≤ b := by omega
  have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hLb_eq : (Nat.lucas b : ℝ) = Real.goldenRatio ^ b + (Real.goldenRatio ^ b)⁻¹ := by
    have h := goldenRatio_pow_eq_lucas_sub b
    rw [hb_even.neg_one_pow] at h
    linarith
  have hN1_lt_R : (N : ℝ) + 1 < Real.goldenRatio ^ (R - 2) := by
    have hlog : Real.logb Real.goldenRatio ((N : ℝ) + 1) < ((R - 2 : ℕ) : ℝ) := by
      have h1 : Real.logb Real.goldenRatio ((N : ℝ) + 1) <
          (⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hR2 : ((R - 2 : ℕ) : ℝ) = (⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ : ℝ) + 1 := by
        have : R - 2 = ⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 1 := by omega
        rw [this]
        push_cast
        rfl
      linarith
    rw [← Real.rpow_natCast, ← Real.logb_lt_iff_lt_rpow hφ_gt (by positivity)]
    exact hlog
  have hnotMem_N_of_gt : ∀ j : ℕ, R - 2 ≤ j → j ∉ rowSet N := by
    intro j hj hmem
    have hpow := pow_lt_of_mem_rowSet hmem
    have hmono : Real.goldenRatio ^ (R - 2) ≤ Real.goldenRatio ^ j :=
      pow_le_pow_right₀ hφ_gt.le hj
    linarith
  have hN1_lt_inv_cube : ∀ j : ℕ, R < j →
      ((N : ℝ) + 1) * (Real.goldenRatio ^ j)⁻¹ < (Real.goldenRatio ^ 3)⁻¹ := by
    intro j hj
    have hj_split : j = (R - 2) + (j - (R - 2)) := by omega
    have h3_le : 3 ≤ j - (R - 2) := by omega
    have hpow_ge : Real.goldenRatio ^ (R - 2) * Real.goldenRatio ^ 3 ≤ Real.goldenRatio ^ j := by
      calc Real.goldenRatio ^ (R - 2) * Real.goldenRatio ^ 3
          ≤ Real.goldenRatio ^ (R - 2) * Real.goldenRatio ^ (j - (R - 2)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hφ_gt.le h3_le) (by positivity)
        _ = Real.goldenRatio ^ j := by rw [← pow_add, ← hj_split]
    have hlt_mul : (N : ℝ) + 1 < Real.goldenRatio ^ j * (Real.goldenRatio ^ 3)⁻¹ := by
      have hpos3 : 0 < Real.goldenRatio ^ 3 := pow_pos hφ_pos 3
      rw [lt_mul_inv_iff₀ hpos3]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hN1_lt_R hpos3) hpow_ge
    exact (mul_inv_lt_iff₀ (pow_pos hφ_pos j)).mpr (by linarith)
  have hnot_ex_le : ∀ j : ℕ, j ≤ R →
      ¬ (Even j ∧ ∃ e : ℕ, 1 ≤ e ∧ N + 1 = Nat.lucas (2 * e) ∧ j = b / 2 + e) := by
    rintro j hj ⟨_, e, he1, _, rfl⟩
    omega
  have hnot_ex_gt : ∀ j : ℕ, b < j →
      ¬ (Even j ∧ ∃ e : ℕ, 1 ≤ e ∧ N + 1 = Nat.lucas (2 * e) ∧ j = b / 2 + e) := by
    rintro j hj ⟨_, e, he1, heq, rfl⟩
    have hL_gt : Real.goldenRatio ^ (2 * e) < (Nat.lucas (2 * e) : ℝ) := by
      have h := goldenRatio_pow_eq_lucas_sub (2 * e)
      have hev : (-1 : ℝ) ^ (2 * e) = 1 := (even_two_mul e).neg_one_pow
      rw [hev, one_mul] at h
      have hpos : 0 < (Real.goldenRatio ^ (2 * e))⁻¹ := inv_pos.mpr (pow_pos hφ_pos _)
      linarith
    have hcast : (Nat.lucas (2 * e) : ℝ) = (N : ℝ) + 1 := by exact_mod_cast heq.symm
    have hpow_lt : Real.goldenRatio ^ (2 * e) < Real.goldenRatio ^ (R - 2) := by linarith
    have he_lt : 2 * e < R - 2 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_right₀ hφ_gt.le hge
      linarith
    omega
  by_cases hi0 : i = 0
  · subst hi0
    rw [mem_rowSet_iff, mem_rowSet_iff]
    constructor
    · rintro ⟨h, _⟩
      omega
    · rintro (⟨h, _⟩ | ⟨_, e, _, _, heq⟩) <;> omega
  have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
  rcases le_or_gt i R with hiR | hRi
  · -- Range (A): 1 ≤ i ≤ R
    suffices h : i ∈ rowSet M ↔ i ∈ rowSet N by
      constructor
      · intro hm
        exact Or.inl (h.mp hm)
      · rintro (hn | hex)
        · exact h.mpr hn
        · exact (hnot_ex_le i hiR hex).elim
    rw [mem_rowSet_iff, mem_rowSet_iff, mem_row_iff_fract hi1, mem_row_iff_fract hi1]
    simp only [hi1, true_and]
    set k := b - i
    have hk_add : i + k = b := by omega
    have hLk : Real.goldenRatio ^ k =
        (Nat.lucas k : ℝ) - (-1 : ℝ) ^ k * (Real.goldenRatio ^ k)⁻¹ :=
      goldenRatio_pow_eq_lucas_sub k
    have hsign : (-1 : ℝ) ^ k = (-1 : ℝ) ^ i := by
      rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
      · obtain ⟨u, hu⟩ := hb_even
        have hk_ev : Even k := ⟨u - t, by omega⟩
        have hi_ev : Even i := ⟨t, ht⟩
        rw [hk_ev.neg_one_pow, hi_ev.neg_one_pow]
      · obtain ⟨u, hu⟩ := hb_even
        have hk_odd : Odd k := ⟨u - t - 1, by omega⟩
        have hi_odd : Odd i := ⟨t, ht⟩
        rw [hk_odd.neg_one_pow, hi_odd.neg_one_pow]
    rw [hsign] at hLk
    have hpow_split : Real.goldenRatio ^ b * (Real.goldenRatio ^ i)⁻¹ = Real.goldenRatio ^ k := by
      rw [← hk_add, pow_add, mul_comm (Real.goldenRatio ^ i), mul_inv_cancel_right₀
        (pow_ne_zero i hφ_pos.ne')]
    have hpow_sum : (Real.goldenRatio ^ b)⁻¹ * (Real.goldenRatio ^ i)⁻¹ =
        (Real.goldenRatio ^ (b + i))⁻¹ := by
      rw [← mul_inv, ← pow_add]
    set δ : ℝ := -((-1 : ℝ) ^ i * (Real.goldenRatio ^ k)⁻¹) + (Real.goldenRatio ^ (b + i))⁻¹
    have hM_eq : (M : ℝ) * (Real.goldenRatio ^ i)⁻¹ =
        ((N : ℝ) * (Real.goldenRatio ^ i)⁻¹ + δ) + ((Nat.lucas k : ℤ) : ℝ) := by
      have hM_cast : (M : ℝ) = (N : ℝ) + (Nat.lucas b : ℝ) := by
        dsimp only [M]
        rw [Nat.cast_add]
      rw [hM_cast, add_mul, hLb_eq, add_mul, hpow_split, hpow_sum, hLk]
      dsimp only [δ]
      push_cast
      ring
    rw [hM_eq, Int.fract_add_intCast]
    have hδ_abs : |δ| < 2 * (Real.goldenRatio ^ k)⁻¹ := by
      have htri : |δ| ≤ |-((-1 : ℝ) ^ i * (Real.goldenRatio ^ k)⁻¹)| +
          |(Real.goldenRatio ^ (b + i))⁻¹| := abs_add_le _ _
      have h1 : |-((-1 : ℝ) ^ i * (Real.goldenRatio ^ k)⁻¹)| = (Real.goldenRatio ^ k)⁻¹ := by
        rw [abs_neg, abs_mul]
        have hpow1 : |(-1 : ℝ) ^ i| = 1 := by
          rcases Nat.even_or_odd i with hev | hodd
          · rw [hev.neg_one_pow, abs_one]
          · rw [hodd.neg_one_pow, abs_neg, abs_one]
        rw [hpow1, one_mul, abs_of_pos (inv_pos.mpr (pow_pos hφ_pos k))]
      have h2 : |(Real.goldenRatio ^ (b + i))⁻¹| = (Real.goldenRatio ^ (b + i))⁻¹ :=
        abs_of_pos (inv_pos.mpr (pow_pos hφ_pos (b + i)))
      have hlt_inv : (Real.goldenRatio ^ (b + i))⁻¹ < (Real.goldenRatio ^ k)⁻¹ :=
        inv_strictAnti₀ (pow_pos hφ_pos k) (pow_lt_pow_right₀ hφ_gt (by omega))
      linarith
    have hfi_pos : 0 < (Nat.fib i : ℝ) := by exact_mod_cast Nat.fib_pos.mpr hi1
    have hδ_lt_dioph : |δ| < 1 / (3 * ((N : ℝ) + 1) * (Nat.fib i : ℝ)) := by
      have hFi_le : (Nat.fib i : ℝ) ≤ Real.goldenRatio ^ (i - 1) :=
        fib_le_goldenRatio_pow_sub_one hi1
      have hprod_lt : 2 * (Real.goldenRatio ^ k)⁻¹ * (3 * ((N : ℝ) + 1) * (Nat.fib i : ℝ)) < 1 := by
        have h1 : 2 * (Real.goldenRatio ^ k)⁻¹ * (3 * ((N : ℝ) + 1) * (Nat.fib i : ℝ)) ≤
            6 * ((N : ℝ) + 1) * (Real.goldenRatio ^ (i - 1) * (Real.goldenRatio ^ k)⁻¹) := by
          have hpos_coeff : 0 ≤ 6 * ((N : ℝ) + 1) * (Real.goldenRatio ^ k)⁻¹ := by positivity
          calc 2 * (Real.goldenRatio ^ k)⁻¹ * (3 * ((N : ℝ) + 1) * (Nat.fib i : ℝ))
              = (6 * ((N : ℝ) + 1) * (Real.goldenRatio ^ k)⁻¹) * (Nat.fib i : ℝ) := by ring
            _ ≤ (6 * ((N : ℝ) + 1) * (Real.goldenRatio ^ k)⁻¹) * Real.goldenRatio ^ (i - 1) :=
                mul_le_mul_of_nonneg_left hFi_le hpos_coeff
            _ = 6 * ((N : ℝ) + 1) * (Real.goldenRatio ^ (i - 1) * (Real.goldenRatio ^ k)⁻¹) := by
                ring
        have h2 : Real.goldenRatio ^ (i - 1) * (Real.goldenRatio ^ k)⁻¹ =
            Real.goldenRatio ^ ((2 * (i : ℤ) - 1 - (b : ℤ))) := by
          rw [← Real.rpow_natCast Real.goldenRatio (i - 1),
            ← Real.rpow_natCast Real.goldenRatio k, ← Real.rpow_neg hφ_pos.le (k : ℝ),
            ← Real.rpow_add hφ_pos, ← Real.rpow_intCast]
          congr 1
          have hi1' : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
            rw [Nat.cast_sub hi1, Nat.cast_one]
          have hk' : ((k : ℕ) : ℝ) = (b : ℝ) - (i : ℝ) := by
            rw [Nat.cast_sub (by omega)]
          push_cast
          linarith
        have h3 : Real.goldenRatio ^ ((2 * (i : ℤ) - 1 - (b : ℤ))) ≤
            Real.goldenRatio ^ ((2 * (R : ℤ) - 1 - (b : ℤ))) :=
          zpow_le_zpow_right₀ hφ_gt.le (by omega)
        have h4 : 6 * ((N : ℝ) + 1) * Real.goldenRatio ^ ((2 * (i : ℤ) - 1 - (b : ℤ))) ≤
            6 * ((N : ℝ) + 1) * Real.goldenRatio ^ ((2 * (R : ℤ) - 1 - (b : ℤ))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h4' : 6 * ((N : ℝ) + 1) * Real.goldenRatio ^ ((2 * (R : ℤ) - 1 - (b : ℤ))) < 1 :=
          hb_small
        rw [h2] at h1
        linarith
      have hden_pos : 0 < 3 * ((N : ℝ) + 1) * (Nat.fib i : ℝ) := by positivity
      have h2_lt : 2 * (Real.goldenRatio ^ k)⁻¹ < 1 / (3 * ((N : ℝ) + 1) * (Nat.fib i : ℝ)) :=
        (lt_div_iff₀ hden_pos).mpr hprod_lt
      exact hδ_abs.trans h2_lt
    have hx_dist : |δ| < Real.distInt ((N : ℝ) * (Real.goldenRatio ^ i)⁻¹) := by
      have hdiophN := one_div_three_mul_lt_distInt_mul_goldenRatio_inv_pow hN hi1
      have hle : 1 / (3 * ((N : ℝ) + 1) * (Nat.fib i : ℝ)) ≤
          1 / (3 * (N : ℝ) * (Nat.fib i : ℝ)) := by
        gcongr
        linarith
      exact hδ_lt_dioph.trans (hle.trans_lt hdiophN)
    have hxε_dist : |δ| <
        Real.distInt ((N : ℝ) * (Real.goldenRatio ^ i)⁻¹ + (Real.goldenRatio ^ i)⁻¹) := by
      have hsum : (N : ℝ) * (Real.goldenRatio ^ i)⁻¹ + (Real.goldenRatio ^ i)⁻¹ =
          ((N + 1 : ℕ) : ℝ) * (Real.goldenRatio ^ i)⁻¹ := by
        push_cast
        ring
      rw [hsum]
      have hdiophN1 :=
        one_div_three_mul_lt_distInt_mul_goldenRatio_inv_pow (by omega : 1 ≤ N + 1) hi1
      conv_lhs at hdiophN1 => rw [Nat.cast_add, Nat.cast_one]
      exact hδ_lt_dioph.trans hdiophN1
    exact one_sub_lt_fract_add_iff_of_lt_distInt hx_dist hxε_dist
  · rcases le_or_gt i b with hib | hbi
    · -- Range (B): R < i ≤ b
      have hiN : i ∉ rowSet N := hnotMem_N_of_gt i (by omega)
      have hiff_N : (i ∈ rowSet N ∨
            (Even i ∧ ∃ e : ℕ, 1 ≤ e ∧ N + 1 = Nat.lucas (2 * e) ∧ i = b / 2 + e)) ↔
          (Even i ∧ ∃ e : ℕ, 1 ≤ e ∧ N + 1 = Nat.lucas (2 * e) ∧ i = b / 2 + e) := by
        simp [hiN]
      rw [hiff_N]
      set k := b - i
      have hk_add : i + k = b := by omega
      have hLk : Real.goldenRatio ^ k =
          (Nat.lucas k : ℝ) - (-1 : ℝ) ^ k * (Real.goldenRatio ^ k)⁻¹ :=
        goldenRatio_pow_eq_lucas_sub k
      have hsign : (-1 : ℝ) ^ k = (-1 : ℝ) ^ i := by
        rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
        · obtain ⟨u, hu⟩ := hb_even
          have hk_ev : Even k := ⟨u - t, by omega⟩
          have hi_ev : Even i := ⟨t, ht⟩
          rw [hk_ev.neg_one_pow, hi_ev.neg_one_pow]
        · obtain ⟨u, hu⟩ := hb_even
          have hk_odd : Odd k := ⟨u - t - 1, by omega⟩
          have hi_odd : Odd i := ⟨t, ht⟩
          rw [hk_odd.neg_one_pow, hi_odd.neg_one_pow]
      rw [hsign] at hLk
      have hpow_split : Real.goldenRatio ^ b * (Real.goldenRatio ^ i)⁻¹ = Real.goldenRatio ^ k := by
        rw [← hk_add, pow_add, mul_comm (Real.goldenRatio ^ i), mul_inv_cancel_right₀
          (pow_ne_zero i hφ_pos.ne')]
      have hpow_sum : (Real.goldenRatio ^ b)⁻¹ * (Real.goldenRatio ^ i)⁻¹ =
          (Real.goldenRatio ^ (b + i))⁻¹ := by
        rw [← mul_inv, ← pow_add]
      set y : ℝ := (N : ℝ) * (Real.goldenRatio ^ i)⁻¹ -
          (-1 : ℝ) ^ i * (Real.goldenRatio ^ k)⁻¹ + (Real.goldenRatio ^ (b + i))⁻¹
      have hM_eq : (M : ℝ) * (Real.goldenRatio ^ i)⁻¹ = y + ((Nat.lucas k : ℤ) : ℝ) := by
        have hM_cast : (M : ℝ) = (N : ℝ) + (Nat.lucas b : ℝ) := by
          dsimp only [M]
          rw [Nat.cast_add]
        rw [hM_cast, add_mul, hLb_eq, add_mul, hpow_split, hpow_sum, hLk]
        dsimp only [y]
        push_cast
        ring
      have hfr_M : Int.fract ((M : ℝ) * (Real.goldenRatio ^ i)⁻¹) = Int.fract y := by
        rw [hM_eq, Int.fract_add_intCast]
      have hN1_inv : ((N : ℝ) + 1) * (Real.goldenRatio ^ i)⁻¹ < (Real.goldenRatio ^ 3)⁻¹ :=
        hN1_lt_inv_cube i hRi
      have hbi_inv : (Real.goldenRatio ^ (b + i))⁻¹ ≤ (Real.goldenRatio ^ 4)⁻¹ :=
        inv_anti₀ (pow_pos hφ_pos 4) (pow_le_pow_right₀ hφ_gt.le (by omega))
      rcases Nat.even_or_odd i with hi_even | hi_odd
      · -- Subcase i even
        have hsign_ev : (-1 : ℝ) ^ i = 1 := hi_even.neg_one_pow
        have hy_ev : y = (N : ℝ) * (Real.goldenRatio ^ i)⁻¹ -
            (Real.goldenRatio ^ k)⁻¹ + (Real.goldenRatio ^ (b + i))⁻¹ := by
          dsimp only [y]
          rw [hsign_ev, one_mul]
        have hpos_i : 0 < Real.goldenRatio ^ i := pow_pos hφ_pos i
        have hy_window : y < 0 ∧ -(Real.goldenRatio ^ i)⁻¹ < y ↔
            ((N : ℝ) + (Real.goldenRatio ^ b)⁻¹ < Real.goldenRatio ^ ((2 * (i : ℤ) - (b : ℤ))) ∧
              Real.goldenRatio ^ ((2 * (i : ℤ) - (b : ℤ))) <
                (N : ℝ) + 1 + (Real.goldenRatio ^ b)⁻¹) := by
          have hy_mul : y * Real.goldenRatio ^ i =
              (N : ℝ) - Real.goldenRatio ^ ((2 * (i : ℤ) - (b : ℤ))) +
                (Real.goldenRatio ^ b)⁻¹ := by
            have h1 : (Real.goldenRatio ^ k)⁻¹ * Real.goldenRatio ^ i =
                Real.goldenRatio ^ ((2 * (i : ℤ) - (b : ℤ))) := by
              rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
                ← Real.rpow_neg hφ_pos.le (k : ℝ), ← Real.rpow_add hφ_pos]
              congr 1
              rw [Nat.cast_sub hib]
              push_cast
              ring
            have h2 : (Real.goldenRatio ^ (b + i))⁻¹ * Real.goldenRatio ^ i =
                (Real.goldenRatio ^ b)⁻¹ := by
              rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ hpos_i.ne', mul_one]
            calc y * Real.goldenRatio ^ i
                = ((N : ℝ) * (Real.goldenRatio ^ i)⁻¹ - (Real.goldenRatio ^ k)⁻¹ +
                    (Real.goldenRatio ^ (b + i))⁻¹) * Real.goldenRatio ^ i := by rw [hy_ev]
              _ = (N : ℝ) * ((Real.goldenRatio ^ i)⁻¹ * Real.goldenRatio ^ i) -
                    (Real.goldenRatio ^ k)⁻¹ * Real.goldenRatio ^ i +
                    (Real.goldenRatio ^ (b + i))⁻¹ * Real.goldenRatio ^ i := by ring
              _ = (N : ℝ) - Real.goldenRatio ^ ((2 * (i : ℤ) - (b : ℤ))) +
                    (Real.goldenRatio ^ b)⁻¹ := by
                  rw [inv_mul_cancel₀ hpos_i.ne', mul_one, h1, h2]
          have hlt0_iff : y < 0 ↔ (N : ℝ) + (Real.goldenRatio ^ b)⁻¹ <
              Real.goldenRatio ^ ((2 * (i : ℤ) - (b : ℤ))) := by
            rw [← mul_lt_mul_iff_left₀ hpos_i, zero_mul, hy_mul]
            constructor <;> intro h <;> linarith
          have hgt_iff : -(Real.goldenRatio ^ i)⁻¹ < y ↔
              Real.goldenRatio ^ ((2 * (i : ℤ) - (b : ℤ))) <
                (N : ℝ) + 1 + (Real.goldenRatio ^ b)⁻¹ := by
            rw [← mul_lt_mul_iff_left₀ hpos_i, neg_mul, inv_mul_cancel₀ hpos_i.ne', hy_mul]
            constructor <;> intro h <;> linarith
          exact and_congr hlt0_iff hgt_iff
        have hmem_iff_window : i ∈ rowSet M ↔
            ((N : ℝ) + (Real.goldenRatio ^ b)⁻¹ < Real.goldenRatio ^ ((2 * (i : ℤ) - (b : ℤ))) ∧
              Real.goldenRatio ^ ((2 * (i : ℤ) - (b : ℤ))) <
                (N : ℝ) + 1 + (Real.goldenRatio ^ b)⁻¹) := by
          rw [mem_rowSet_iff, mem_row_iff_fract hi1, hfr_M]
          simp only [hi1, true_and]
          rw [← hy_window]
          constructor
          · intro hfr
            by_cases hy0 : 0 ≤ y
            · exfalso
              have hy_lt1 : y + (Real.goldenRatio ^ i)⁻¹ < 1 := by
                have h1 : (Real.goldenRatio ^ k)⁻¹ > 0 := inv_pos.mpr (pow_pos hφ_pos k)
                have hφ_inv_pos : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr hφ_pos
                have hy_le : y + (Real.goldenRatio ^ i)⁻¹ ≤
                    ((N : ℝ) + 1) * (Real.goldenRatio ^ i)⁻¹ + (Real.goldenRatio ^ (b + i))⁻¹ := by
                  rw [hy_ev]
                  linarith
                linarith [inv_goldenRatio_add_inv_cube_add_inv_pow_four]
              have hy_lt : y < 1 := by
                have : 0 < (Real.goldenRatio ^ i)⁻¹ := inv_pos.mpr hpos_i
                linarith
              rw [Int.fract_eq_self.mpr ⟨hy0, hy_lt⟩] at hfr
              linarith
            · push Not at hy0
              have hy_ge : -1 < y := by
                have h1 : (Real.goldenRatio ^ k)⁻¹ ≤ 1 :=
                  inv_le_one_of_one_le₀ (one_le_pow₀ hφ_gt.le)
                have h2 : 0 < (N : ℝ) * (Real.goldenRatio ^ i)⁻¹ := by positivity
                have h3 : 0 < (Real.goldenRatio ^ (b + i))⁻¹ := by positivity
                rcases eq_or_ne k 0 with hk0 | hk0
                · rw [hy_ev, hk0, pow_zero, inv_one]
                  linarith
                · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
                  have hk_lt1 : (Real.goldenRatio ^ k)⁻¹ < 1 :=
                    inv_lt_one_of_one_lt₀ (one_lt_goldenRatio_pow hk1)
                  linarith
              have h1y_pos : 0 ≤ 1 + y := by linarith
              have h1y_lt : 1 + y < 1 := by linarith
              have hfr1 : Int.fract y = 1 + y := by
                conv_lhs => rw [show y = (1 + y) + ((-1 : ℤ) : ℝ) by push_cast; ring]
                rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨h1y_pos, h1y_lt⟩]
              rw [hfr1] at hfr
              exact ⟨hy0, by linarith⟩
          · rintro ⟨hy0, hgt⟩
            have hy_ge : -1 < y := by
              have h1 : (Real.goldenRatio ^ i)⁻¹ < 1 :=
                inv_lt_one_of_one_lt₀ (one_lt_goldenRatio_pow hi1)
              linarith
            have hfr1 : Int.fract y = 1 + y := by
              conv_lhs => rw [show y = (1 + y) + ((-1 : ℤ) : ℝ) by push_cast; ring]
              rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
            rw [hfr1]
            linarith
        rw [hmem_iff_window]
        constructor
        · rintro ⟨hw_lo, hw_hi⟩
          have hb2i : b < 2 * i := by
            by_contra hle
            push Not at hle
            have hz : (2 * (i : ℤ) - (b : ℤ)) ≤ 0 := by omega
            have hpow_le : Real.goldenRatio ^ ((2 * (i : ℤ) - (b : ℤ))) ≤ 1 :=
              zpow_le_one_of_nonpos₀ hφ_gt.le hz
            have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            have hposb : 0 < (Real.goldenRatio ^ b)⁻¹ := inv_pos.mpr (pow_pos hφ_pos b)
            linarith
          obtain ⟨u, hu⟩ := hb_even
          set e := i - u
          have he1 : 1 ≤ e := by omega
          have he_eq : 2 * e = 2 * i - b := by omega
          have h2e_le : 2 * e ≤ b := by omega
          have hz_eq : ((2 * (i : ℤ) - (b : ℤ))) = ((2 * e : ℕ) : ℤ) := by omega
          rw [hz_eq, zpow_natCast] at hw_lo hw_hi
          have hL2e : (Nat.lucas (2 * e) : ℝ) =
              Real.goldenRatio ^ (2 * e) + (Real.goldenRatio ^ (2 * e))⁻¹ := by
            have h := goldenRatio_pow_eq_lucas_sub (2 * e)
            rw [(even_two_mul e).neg_one_pow] at h
            linarith
          have hinv_le : (Real.goldenRatio ^ b)⁻¹ ≤ (Real.goldenRatio ^ (2 * e))⁻¹ :=
            inv_anti₀ (pow_pos hφ_pos _) (pow_le_pow_right₀ hφ_gt.le h2e_le)
          have hinv_le2 : (Real.goldenRatio ^ (2 * e))⁻¹ ≤ (Real.goldenRatio ^ 2)⁻¹ :=
            inv_anti₀ (pow_pos hφ_pos _) (pow_le_pow_right₀ hφ_gt.le (by omega))
          have hL_gt : (N : ℝ) < (Nat.lucas (2 * e) : ℝ) := by
            have hpos1 : 0 < (Real.goldenRatio ^ b)⁻¹ := inv_pos.mpr (pow_pos hφ_pos b)
            have hpos2 : 0 < (Real.goldenRatio ^ (2 * e))⁻¹ := inv_pos.mpr (pow_pos hφ_pos _)
            linarith
          have hL_lt : (Nat.lucas (2 * e) : ℝ) < (N : ℝ) + 2 := by
            have h2inv := two_mul_inv_goldenRatio_sq_lt_one
            linarith
          have hL_nat_gt : N < Nat.lucas (2 * e) := by exact_mod_cast hL_gt
          have hL_nat_lt : Nat.lucas (2 * e) < N + 2 := by exact_mod_cast hL_lt
          exact ⟨hi_even, e, he1, by omega, by omega⟩
        · rintro ⟨_, e, he1, heq, rfl⟩
          have h2e_eq : 2 * ((b / 2 + e : ℕ) : ℤ) - (b : ℤ) = ((2 * e : ℕ) : ℤ) := by
            obtain ⟨u, rfl⟩ := hb_even
            push_cast
            omega
          rw [h2e_eq, zpow_natCast]
          have hL2e : (Nat.lucas (2 * e) : ℝ) =
              Real.goldenRatio ^ (2 * e) + (Real.goldenRatio ^ (2 * e))⁻¹ := by
            have h := goldenRatio_pow_eq_lucas_sub (2 * e)
            rw [(even_two_mul e).neg_one_pow] at h
            linarith
          have hcast : (Nat.lucas (2 * e) : ℝ) = (N : ℝ) + 1 := by exact_mod_cast heq.symm
          have h2e_le : 2 * e ≤ b := by
            obtain ⟨u, rfl⟩ := hb_even
            omega
          have hsum_lt1 : (Real.goldenRatio ^ b)⁻¹ + (Real.goldenRatio ^ (2 * e))⁻¹ < 1 := by
            have hinv_b : (Real.goldenRatio ^ b)⁻¹ ≤ (Real.goldenRatio ^ 6)⁻¹ :=
              inv_anti₀ (pow_pos hφ_pos 6) (pow_le_pow_right₀ hφ_gt.le hb6)
            have hinv_6 : (Real.goldenRatio ^ 6)⁻¹ < (Real.goldenRatio ^ 2)⁻¹ :=
              inv_strictAnti₀ (pow_pos hφ_pos 2) (pow_lt_pow_right₀ hφ_gt (by omega))
            have hinv_e : (Real.goldenRatio ^ (2 * e))⁻¹ ≤ (Real.goldenRatio ^ 2)⁻¹ :=
              inv_anti₀ (pow_pos hφ_pos 2) (pow_le_pow_right₀ hφ_gt.le (by omega))
            linarith [two_mul_inv_goldenRatio_sq_lt_one]
          have hpos_b : 0 < (Real.goldenRatio ^ b)⁻¹ := inv_pos.mpr (pow_pos hφ_pos b)
          have hpos_e : 0 < (Real.goldenRatio ^ (2 * e))⁻¹ := inv_pos.mpr (pow_pos hφ_pos _)
          exact ⟨by linarith, by linarith⟩
      · -- Subcase i odd
        have hfalse_ex : ¬ (Even i ∧ ∃ e : ℕ, 1 ≤ e ∧ N + 1 = Nat.lucas (2 * e) ∧ i = b / 2 + e) :=
          fun h ↦ (Nat.not_even_iff_odd.mpr hi_odd) h.1
        simp only [hfalse_ex, iff_false]
        have hsign_odd : (-1 : ℝ) ^ i = -1 := hi_odd.neg_one_pow
        have hy_odd : y = (N : ℝ) * (Real.goldenRatio ^ i)⁻¹ +
            (Real.goldenRatio ^ k)⁻¹ + (Real.goldenRatio ^ (b + i))⁻¹ := by
          dsimp only [y]
          rw [hsign_odd]
          ring
        have hk1 : 1 ≤ k := by
          obtain ⟨u, rfl⟩ := hb_even
          obtain ⟨t, rfl⟩ := hi_odd
          omega
        have hk_inv : (Real.goldenRatio ^ k)⁻¹ ≤ Real.goldenRatio⁻¹ :=
          inv_anti₀ hφ_pos (by simpa using pow_le_pow_right₀ hφ_gt.le hk1)
        have hy_pos : 0 < y := by
          rw [hy_odd]
          positivity
        have hy_add_lt : y + (Real.goldenRatio ^ i)⁻¹ < 1 := by
          have : y + (Real.goldenRatio ^ i)⁻¹ =
              ((N : ℝ) + 1) * (Real.goldenRatio ^ i)⁻¹ + (Real.goldenRatio ^ k)⁻¹ +
                (Real.goldenRatio ^ (b + i))⁻¹ := by
            rw [hy_odd]
            ring
          linarith [inv_goldenRatio_add_inv_cube_add_inv_pow_four]
        have hy_lt1 : y < 1 := by
          have : 0 < (Real.goldenRatio ^ i)⁻¹ := inv_pos.mpr (pow_pos hφ_pos i)
          linarith
        rw [mem_rowSet_iff, mem_row_iff_fract hi1, hfr_M, Int.fract_eq_self.mpr ⟨hy_pos.le, hy_lt1⟩]
        rintro ⟨_, hfr⟩
        linarith
    · -- Range (C): b < i
      have hiN : i ∉ rowSet N := hnotMem_N_of_gt i (by omega)
      have hex_false : ¬ (Even i ∧ ∃ e : ℕ, 1 ≤ e ∧ N + 1 = Nat.lucas (2 * e) ∧ i = b / 2 + e) :=
        hnot_ex_gt i hbi
      simp only [hiN, hex_false, or_self, iff_false]
      have hM_pos : 0 < (M : ℝ) * (Real.goldenRatio ^ i)⁻¹ := by positivity
      have hpow_b_lt : Real.goldenRatio ^ b * (Real.goldenRatio ^ i)⁻¹ ≤ Real.goldenRatio⁻¹ := by
        have hid : i = b + (i - b) := by omega
        rw [hid, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero b hφ_pos.ne'),
          one_mul]
        exact inv_anti₀ hφ_pos (by simpa using pow_le_pow_right₀ hφ_gt.le (by omega : 1 ≤ i - b))
      have hN1_inv : ((N : ℝ) + 1) * (Real.goldenRatio ^ i)⁻¹ < (Real.goldenRatio ^ 3)⁻¹ :=
        hN1_lt_inv_cube i (by omega)
      have hbi_inv : (Real.goldenRatio ^ (b + i))⁻¹ ≤ (Real.goldenRatio ^ 4)⁻¹ :=
        inv_anti₀ (pow_pos hφ_pos 4) (pow_le_pow_right₀ hφ_gt.le (by omega))
      have hM_add_lt : (M : ℝ) * (Real.goldenRatio ^ i)⁻¹ + (Real.goldenRatio ^ i)⁻¹ < 1 := by
        have hM_split : (M : ℝ) * (Real.goldenRatio ^ i)⁻¹ + (Real.goldenRatio ^ i)⁻¹ =
            ((N : ℝ) + 1) * (Real.goldenRatio ^ i)⁻¹ +
              Real.goldenRatio ^ b * (Real.goldenRatio ^ i)⁻¹ +
              (Real.goldenRatio ^ (b + i))⁻¹ := by
          have hM_cast : (M : ℝ) = (N : ℝ) + (Nat.lucas b : ℝ) := by
            dsimp only [M]
            rw [Nat.cast_add]
          rw [hM_cast, add_mul, hLb_eq, add_mul, ← mul_inv, ← pow_add]
          ring
        linarith [inv_goldenRatio_add_inv_cube_add_inv_pow_four]
      have hM_lt1 : (M : ℝ) * (Real.goldenRatio ^ i)⁻¹ < 1 := by
        have : 0 < (Real.goldenRatio ^ i)⁻¹ := inv_pos.mpr (pow_pos hφ_pos i)
        linarith
      rw [mem_rowSet_iff, mem_row_iff_fract hi1, Int.fract_eq_self.mpr ⟨hM_pos.le, hM_lt1⟩]
      rintro ⟨_, hfr⟩
      linarith

/-- Lucas shift lemma: let $N \ge 1$ satisfy $N + 1 \ne L_{2e}$ for every $e \ge 1$, put
$R = \lfloor \log_\varphi(N + 1) \rfloor_+ + 3$, and let $b$ be an even integer with $b \ge 2R$
and $6(N + 1)\varphi^{2R - 1 - b} < 1$. Then $\mathcal{M}(N + L_b) = \mathcal{M}(N)$. -/
theorem rowSet_add_lucas_eq {N b : ℕ} (hN : 1 ≤ N) (hN_ne : ∀ e ≥ 1, N + 1 ≠ Nat.lucas (2 * e))
    (hb_even : Even b)
    (hb_ge : 2 * (⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3) ≤ b)
    (hb_small : 6 * ((N : ℝ) + 1) *
      Real.goldenRatio ^ ((2 * ((⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3 : ℕ) : ℤ) -
        1 - (b : ℤ))) < 1) :
    rowSet (N + Nat.lucas b) = rowSet N := by
  ext i
  rw [mem_rowSet_add_lucas_iff_aux hN hb_even hb_ge hb_small]
  simp only [or_iff_left_iff_imp]
  rintro ⟨_, e, he1, heq, _⟩
  exact (hN_ne e he1 heq).elim

/-- Under the hypotheses of `rowSet_add_lucas_eq`, $a(N + L_b) = a(N)$. -/
theorem occCount_add_lucas_eq {N b : ℕ} (hN : 1 ≤ N) (hN_ne : ∀ e ≥ 1, N + 1 ≠ Nat.lucas (2 * e))
    (hb_even : Even b)
    (hb_ge : 2 * (⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3) ≤ b)
    (hb_small : 6 * ((N : ℝ) + 1) *
      Real.goldenRatio ^ ((2 * ((⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3 : ℕ) : ℤ) -
        1 - (b : ℤ))) < 1) :
    occCount (N + Nat.lucas b) = occCount N := by
  rw [occCount_def, occCount_def, rowSet_add_lucas_eq hN hN_ne hb_even hb_ge hb_small]

/-- Exceptional Lucas shift formula: if $N \ge 1$ satisfies $N + 1 = L_{2e}$ with $e \ge 1$,
and $b$ is an even integer satisfying the shift bounds, then
$\mathcal{M}(N + L_b) = \mathcal{M}(N) \cup \{b / 2 + e\}$ when $b / 2 + e$ is even, and
$\mathcal{M}(N + L_b) = \mathcal{M}(N)$ otherwise. -/
theorem rowSet_add_lucas_of_succ_eq_lucas {N b e : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e)
    (hN_eq : N + 1 = Nat.lucas (2 * e)) (hb_even : Even b)
    (hb_ge : 2 * (⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3) ≤ b)
    (hb_small : 6 * ((N : ℝ) + 1) *
      Real.goldenRatio ^ ((2 * ((⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3 : ℕ) : ℤ) -
        1 - (b : ℤ))) < 1) :
    rowSet (N + Nat.lucas b) =
      if Even (b / 2 + e) then insert (b / 2 + e) (rowSet N) else rowSet N := by
  ext i
  rw [mem_rowSet_add_lucas_iff_aux hN hb_even hb_ge hb_small]
  have hex_iff : ∀ e' : ℕ, 1 ≤ e' → N + 1 = Nat.lucas (2 * e') → e' = e := by
    intro e' he' hEq'
    have hL : Nat.lucas (2 * e') = Nat.lucas (2 * e) := by omega
    have hmono := Nat.lucas_strictMonoOn.injOn
    have he2 : 2 * e = 2 * e' :=
      (hmono (by omega : 1 ≤ 2 * e') (by omega : 1 ≤ 2 * e) hL).symm
    omega
  split_ifs with hev
  · simp only [Set.mem_insert_iff]
    constructor
    · rintro (hi | ⟨_, e', he', hEq', rfl⟩)
      · exact Or.inr hi
      · rw [hex_iff e' he' hEq']
        exact Or.inl rfl
    · rintro (rfl | hi)
      · exact Or.inr ⟨hev, e, he, hN_eq, rfl⟩
      · exact Or.inl hi
  · constructor
    · rintro (hi | ⟨hiev, e', he', hEq', rfl⟩)
      · exact hi
      · exfalso
        rw [hex_iff e' he' hEq'] at hiev
        exact hev hiev
    · exact Or.inl

private lemma exists_even_lucas_shift_bound (N : ℕ) :
    ∃ B : ℕ, ∀ b : ℕ, Even b → B ≤ b →
      2 * (⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3) ≤ b ∧
        6 * ((N : ℝ) + 1) *
          Real.goldenRatio ^ ((2 * ((⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3 : ℕ) : ℤ) -
            1 - (b : ℤ))) < 1 := by
  set R := ⌊Real.logb Real.goldenRatio ((N : ℝ) + 1)⌋₊ + 3
  have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have htend : Filter.Tendsto (fun b : ℕ ↦ Real.goldenRatio ^ b) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hφ_gt
  have hev : ∀ᶠ b : ℕ in Filter.atTop,
      6 * ((N : ℝ) + 1) * Real.goldenRatio ^ ((2 * R - 1 : ℕ)) < Real.goldenRatio ^ b :=
    htend.eventually_gt_atTop _
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max (2 * R) B₀, fun b _ hb ↦ ⟨le_trans (le_max_left _ _) hb, ?_⟩⟩
  have hb_ge_B₀ : B₀ ≤ b := le_trans (le_max_right _ _) hb
  have hb_ge_2R : 2 * R ≤ b := le_trans (le_max_left _ _) hb
  have hpow_lt := hB₀ b hb_ge_B₀
  have hpow_pos : 0 < Real.goldenRatio ^ b := pow_pos hφ_pos b
  have hz : (2 * (R : ℤ) - 1 - (b : ℤ)) = ((2 * R - 1 : ℕ) : ℤ) - (b : ℤ) := by
    have : 3 ≤ R := by omega
    omega
  rw [hz, zpow_sub₀ hφ_pos.ne', zpow_natCast, zpow_natCast, ← mul_div_assoc, div_lt_one hpow_pos]
  exact hpow_lt

/-- Every positive integer $v \ge 1$ occurs infinitely many times in the sequence
$(a(N))_{N \ge 1}$. -/
theorem infinite_occCount_eq {v : ℕ} (hv : 1 ≤ v) :
    {N : ℕ | 1 ≤ N ∧ occCount N = v}.Infinite := by
  obtain ⟨N₀, hN₀_pos, hN₀_occ, hN₀_ne⟩ :
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ occCount N₀ = v ∧ ∀ e ≥ 1, N₀ + 1 ≠ Nat.lucas (2 * e) := by
    rcases eq_or_lt_of_le hv with rfl | hv2
    · refine ⟨1, le_rfl, occCount_one, fun e he ↦ ?_⟩
      have hL2 : Nat.lucas 2 ≤ Nat.lucas (2 * e) := by
        rcases eq_or_lt_of_le he with rfl | he2
        · exact le_rfl
        · exact (Nat.lucas_strictMonoOn (Set.mem_Ici.mpr (by omega))
            (Set.mem_Ici.mpr (by omega)) (by omega)).le
      have h2 : Nat.lucas 2 = 3 := Nat.lucas_two
      omega
    · refine ⟨Nat.lucas (4 * v - 5), Nat.one_le_lucas _, occCount_lucas_four_mul_sub_five hv2,
        fun e he ↦ ?_⟩
      set m := 4 * v - 5
      have hm3 : 3 ≤ m := by omega
      have hLm_add : Nat.lucas (m + 1) = Nat.lucas (m - 1) + Nat.lucas m := by
        have := Nat.lucas_add_two (m - 1)
        rwa [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] at this
      have hLm1 : 3 ≤ Nat.lucas (m - 1) := by
        have h2 : Nat.lucas 2 ≤ Nat.lucas (m - 1) := by
          rcases eq_or_lt_of_le (show 2 ≤ m - 1 by omega) with h | h
          · rw [← h]
          · exact (Nat.lucas_strictMonoOn (Set.mem_Ici.mpr (by omega))
              (Set.mem_Ici.mpr (by omega)) h).le
        have hL2 : Nat.lucas 2 = 3 := Nat.lucas_two
        omega
      intro hEq
      have hnot_m : Nat.lucas (2 * e) ≠ Nat.lucas m := by omega
      have hnot_m1 : Nat.lucas (2 * e) ≠ Nat.lucas (m + 1) := by omega
      rcases lt_trichotomy (2 * e) m with hlt | heq | hgt
      · have : Nat.lucas (2 * e) < Nat.lucas m :=
          Nat.lucas_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hlt
        omega
      · exact hnot_m (congrArg Nat.lucas heq)
      · have hm1_le : m + 1 ≤ 2 * e := by omega
        rcases eq_or_lt_of_le hm1_le with heq1 | hlt1
        · exact hnot_m1 (congrArg Nat.lucas heq1.symm)
        · have : Nat.lucas (m + 1) < Nat.lucas (2 * e) :=
            Nat.lucas_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) hlt1
          omega
  obtain ⟨B, hB⟩ := exists_even_lucas_shift_bound N₀
  rw [Set.infinite_iff_exists_gt]
  intro K
  set b := 2 * (max B K + 1)
  have hb_even : Even b := even_two_mul _
  have hb_ge_B : B ≤ b := by omega
  obtain ⟨hb1, hb2⟩ := hB b hb_even hb_ge_B
  refine ⟨N₀ + Nat.lucas b, ⟨by omega, ?_⟩, ?_⟩
  · rw [occCount_add_lucas_eq hN₀_pos hN₀_ne hb_even hb1 hb2, hN₀_occ]
  · have hKb : K < b := by omega
    have hb_le_L : b ≤ Nat.lucas b := by
      have hfib_le : b ≤ Nat.fib b + 1 := Nat.le_fib_add_one b
      have hLb : Nat.lucas b = Nat.fib (b - 1) + Nat.fib (b + 1) := by
        have := Nat.lucas_succ_eq_fib_add_fib_add_two (b - 1)
        rwa [show b - 1 + 1 = b by omega, show b - 1 + 2 = b + 1 by omega] at this
      have hf1 : 2 ≤ Nat.fib (b - 1) := by
        have : Nat.fib 3 ≤ Nat.fib (b - 1) := Nat.fib_mono (by omega)
        have h3 : Nat.fib 3 = 2 := by decide
        omega
      have hf2 : Nat.fib b ≤ Nat.fib (b + 1) := Nat.fib_le_fib_succ
      omega
    omega

/-- Kimberling's occurrence conjecture: for every $v \ge 1$ and every bound $K$, there exists
$N > K$ with $a(N) = v$. -/
theorem conjecture_occ {v : ℕ} (hv : 1 ≤ v) (K : ℕ) : ∃ N > K, occCount N = v := by
  obtain ⟨N, hN, hK⟩ := (infinite_occCount_eq hv).exists_gt K
  exact ⟨N, hK, hN.2⟩

private lemma lucas_three_eq : Nat.lucas 3 = 4 := by
  simp only [Nat.lucas_add_two, Nat.lucas_one]
  norm_num

private lemma lucas_four_eq : Nat.lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, lucas_three_eq]

private lemma lucas_five_eq : Nat.lucas 5 = 11 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, Nat.lucas_add_two, lucas_three_eq, lucas_four_eq]

private lemma lucas_six_eq : Nat.lucas 6 = 18 := by
  rw [show (6 : ℕ) = 4 + 2 from rfl, Nat.lucas_add_two, lucas_four_eq, lucas_five_eq]

private lemma lucas_seven_eq : Nat.lucas 7 = 29 := by
  rw [show (7 : ℕ) = 5 + 2 from rfl, Nat.lucas_add_two, lucas_five_eq, lucas_six_eq]

private lemma lucas_eight_eq : Nat.lucas 8 = 47 := by
  rw [show (8 : ℕ) = 6 + 2 from rfl, Nat.lucas_add_two, lucas_six_eq, lucas_seven_eq]

/-- For every even $b \ge 20$, $a(4 + L_b) = 2$. -/
theorem occCount_four_add_lucas {b : ℕ} (hb_even : Even b) (hb : 20 ≤ b) :
    occCount (4 + Nat.lucas b) = 2 := by
  have hL3 : Nat.lucas 3 = 4 := lucas_three_eq
  have hocc4 : occCount 4 = 2 := by
    simpa [hL3] using occCount_lucas_four_mul_sub_five (v := 2) le_rfl
  have hne4 : ∀ e ≥ 1, 4 + 1 ≠ Nat.lucas (2 * e) := by
    intro e he hEq
    rcases lt_trichotomy e 2 with he1 | rfl | he3
    · have : e = 1 := by omega
      subst this
      simp only [Nat.mul_one, Nat.lucas_two] at hEq
      omega
    · simp only [Nat.reduceMul, lucas_four_eq] at hEq
      omega
    · have hlt : Nat.lucas 4 < Nat.lucas (2 * e) :=
        Nat.lucas_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
      have : Nat.lucas 4 = 7 := lucas_four_eq
      omega
  have hR_le : ⌊Real.logb Real.goldenRatio ((4 : ℝ) + 1)⌋₊ + 3 ≤ 6 := by
    have hbounds := goldenRatio_bounds
    have hpow2 : (2.6 : ℝ) ≤ Real.goldenRatio ^ 2 := by nlinarith
    have hpow4 : (6 : ℝ) < Real.goldenRatio ^ 4 := by
      rw [show Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 by ring]
      nlinarith
    have hlog4 : Real.logb Real.goldenRatio ((4 : ℝ) + 1) < ((4 : ℕ) : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow Real.one_lt_goldenRatio (by positivity), Real.rpow_natCast]
      linarith
    have hfl3 : ⌊Real.logb Real.goldenRatio ((4 : ℝ) + 1)⌋₊ ≤ 3 := by
      have hlt4 : ⌊Real.logb Real.goldenRatio ((4 : ℝ) + 1)⌋₊ < 4 :=
        (Nat.floor_lt' (by omega : 4 ≠ 0)).mpr hlog4
      omega
    omega
  set R := ⌊Real.logb Real.goldenRatio ((4 : ℝ) + 1)⌋₊ + 3
  have hb_ge : 2 * R ≤ b := by omega
  have hb_small : 6 * ((4 : ℝ) + 1) * Real.goldenRatio ^ ((2 * (R : ℤ) - 1 - (b : ℤ))) < 1 := by
    have hz_le : (2 * (R : ℤ) - 1 - (b : ℤ)) ≤ -9 := by omega
    have hpow_le : Real.goldenRatio ^ ((2 * (R : ℤ) - 1 - (b : ℤ))) ≤
        Real.goldenRatio ^ (-9 : ℤ) := zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le hz_le
    have h9 : (30 : ℝ) < Real.goldenRatio ^ 9 := by
      have hbounds := goldenRatio_bounds
      have h2 : (2.61 : ℝ) < Real.goldenRatio ^ 2 := by nlinarith
      have h4 : (6.8 : ℝ) < Real.goldenRatio ^ 4 := by
        rw [show Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 by ring]
        nlinarith
      have h8 : (46 : ℝ) < Real.goldenRatio ^ 8 := by
        rw [show Real.goldenRatio ^ 8 = (Real.goldenRatio ^ 4) ^ 2 by ring]
        nlinarith
      rw [show Real.goldenRatio ^ 9 = Real.goldenRatio ^ 8 * Real.goldenRatio by ring]
      nlinarith
    have hinv9 : Real.goldenRatio ^ (-9 : ℤ) < 1 / 30 := by
      rw [show (-9 : ℤ) = -(9 : ℕ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) h9
    have h65 : 6 * ((4 : ℝ) + 1) = 30 := by norm_num
    rw [h65]
    nlinarith
  rw [occCount_add_lucas_eq (by omega) hne4 hb_even hb_ge hb_small, hocc4]

/-- For every even $b \ge 30$, $a(29 + L_b) = 3$. -/
theorem occCount_twentyNine_add_lucas {b : ℕ} (hb_even : Even b) (hb : 30 ≤ b) :
    occCount (29 + Nat.lucas b) = 3 := by
  have hL7 : Nat.lucas 7 = 29 := lucas_seven_eq
  have hocc29 : occCount 29 = 3 := by
    simpa [hL7] using occCount_lucas_four_mul_sub_five (v := 3) (by omega)
  have hne29 : ∀ e ≥ 1, 29 + 1 ≠ Nat.lucas (2 * e) := by
    intro e he hEq
    rcases lt_trichotomy e 4 with he4 | rfl | he5
    · have : e = 1 ∨ e = 2 ∨ e = 3 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [Nat.mul_one, Nat.lucas_two] at hEq
        omega
      · simp only [Nat.reduceMul, lucas_four_eq] at hEq
        omega
      · simp only [Nat.reduceMul, lucas_six_eq] at hEq
        omega
    · simp only [Nat.reduceMul, lucas_eight_eq] at hEq
      omega
    · have hlt : Nat.lucas 8 < Nat.lucas (2 * e) :=
        Nat.lucas_strictMonoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (by omega)
      have : Nat.lucas 8 = 47 := lucas_eight_eq
      omega
  have hR_le : ⌊Real.logb Real.goldenRatio ((29 : ℝ) + 1)⌋₊ + 3 ≤ 10 := by
    have hbounds := goldenRatio_bounds
    have hpow2 : (2.61 : ℝ) < Real.goldenRatio ^ 2 := by nlinarith
    have hpow4 : (6.8 : ℝ) < Real.goldenRatio ^ 4 := by
      rw [show Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 by ring]
      nlinarith
    have hpow8 : (46 : ℝ) < Real.goldenRatio ^ 8 := by
      rw [show Real.goldenRatio ^ 8 = (Real.goldenRatio ^ 4) ^ 2 by ring]
      nlinarith
    have hlog8 : Real.logb Real.goldenRatio ((29 : ℝ) + 1) < ((8 : ℕ) : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow Real.one_lt_goldenRatio (by positivity), Real.rpow_natCast]
      linarith
    have hfl7 : ⌊Real.logb Real.goldenRatio ((29 : ℝ) + 1)⌋₊ ≤ 7 := by
      have hlt8 : ⌊Real.logb Real.goldenRatio ((29 : ℝ) + 1)⌋₊ < 8 :=
        (Nat.floor_lt' (by omega : 8 ≠ 0)).mpr hlog8
      omega
    omega
  set R := ⌊Real.logb Real.goldenRatio ((29 : ℝ) + 1)⌋₊ + 3
  have hb_ge : 2 * R ≤ b := by omega
  have hb_small : 6 * ((29 : ℝ) + 1) * Real.goldenRatio ^ ((2 * (R : ℤ) - 1 - (b : ℤ))) < 1 := by
    have hz_le : (2 * (R : ℤ) - 1 - (b : ℤ)) ≤ -11 := by omega
    have hpow_le : Real.goldenRatio ^ ((2 * (R : ℤ) - 1 - (b : ℤ))) ≤
        Real.goldenRatio ^ (-11 : ℤ) := zpow_le_zpow_right₀ Real.one_lt_goldenRatio.le hz_le
    have h11 : (180 : ℝ) < Real.goldenRatio ^ 11 := by
      have hbounds := goldenRatio_bounds
      have h2 : (2.61 : ℝ) < Real.goldenRatio ^ 2 := by nlinarith
      have h4 : (6.8 : ℝ) < Real.goldenRatio ^ 4 := by
        rw [show Real.goldenRatio ^ 4 = (Real.goldenRatio ^ 2) ^ 2 by ring]
        nlinarith
      have h8 : (46 : ℝ) < Real.goldenRatio ^ 8 := by
        rw [show Real.goldenRatio ^ 8 = (Real.goldenRatio ^ 4) ^ 2 by ring]
        nlinarith
      have h3 : (4.2 : ℝ) < Real.goldenRatio ^ 3 := by
        rw [show Real.goldenRatio ^ 3 = Real.goldenRatio ^ 2 * Real.goldenRatio by ring]
        nlinarith
      rw [show Real.goldenRatio ^ 11 = Real.goldenRatio ^ 8 * Real.goldenRatio ^ 3 by ring]
      nlinarith
    have hinv11 : Real.goldenRatio ^ (-11 : ℤ) < 1 / 180 := by
      rw [show (-11 : ℤ) = -(11 : ℕ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) h11
    have h630 : 6 * ((29 : ℝ) + 1) = 180 := by norm_num
    rw [h630]
    nlinarith
  rw [occCount_add_lucas_eq (by omega) hne29 hb_even hb_ge hb_small, hocc29]

end LucasShiftAndConjecture

end Papers.arxiv_2610_05776
