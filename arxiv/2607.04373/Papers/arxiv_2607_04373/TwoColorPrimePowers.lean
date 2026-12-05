module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collier Gaiser, Mojtaba Ramezanpour, "A
   sharp lower bound for some reciprocal Rado numbers", arXiv:2607.04373 (v1),
   https://arxiv.org/abs/2607.04373v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2607_04373.GeneralLowerBound

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Color Reciprocal Rado Lower Bounds for Odd Prime Powers and Finite Witnesses

This module formalizes the odd-prime-power predicate, the 2-color lower bound
$f_2(k) \ge 3k^2 + 1$ for odd prime powers $k = p^m$, the extended 2-coloring witnesses on
$\{1, \dots, 34\}$ ($k = 3$) and $\{1, \dots, 76\}$ ($k = 5$), and the divisor-set 2-coloring
counterexample on $\mathrm{div}(48)$ ($k = 4$) from Collier Gaiser and Mojtaba Ramezanpour,
*A sharp lower bound for some reciprocal Rado numbers* (`arXiv:2607.04373v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_04373.IsOddPrimePower`: predicate stating $k = p^m$ for an odd prime $p$
  and $m \ge 1$.
- `Papers.arxiv_2607_04373.primePowColoring`,
  `Papers.arxiv_2607_04373.not_hasMonoUnitFractionSol_primePowColoring`,
  `Papers.arxiv_2607_04373.three_mul_sq_add_one_le_recipRado_two_of_prime_pow`, and
  `Papers.arxiv_2607_04373.three_mul_sq_add_one_le_recipRado_two_of_isOddPrimePower`: explicit
  2-coloring of $\{1, \dots, 3k^2\}$ and proof that $3k^2 + 1 \le f_2(k)$ whenever $k$ is an odd
  prime power.
- `Papers.arxiv_2607_04373.remark32ColoringK3`,
  `Papers.arxiv_2607_04373.not_hasMonoUnitFractionSol_remark32ColoringK3`,
  `Papers.arxiv_2607_04373.thirty_five_le_recipRado_two_three`,
  `Papers.arxiv_2607_04373.remark32ColoringK5`,
  `Papers.arxiv_2607_04373.not_hasMonoUnitFractionSol_remark32ColoringK5`, and
  `Papers.arxiv_2607_04373.seventy_seven_le_recipRado_two_five`: explicit 2-colorings of
  $\{1, \dots, 34\}$ ($k = 3$) and $\{1, \dots, 76\}$ ($k = 5$) avoiding monochromatic solutions.
- `Papers.arxiv_2607_04373.divisors48_eq`,
  `Papers.arxiv_2607_04373.divisors48Coloring`, and
  `Papers.arxiv_2607_04373.not_exists_mono_unitFractionSol_divisors48Coloring`: explicit
  2-coloring of the divisor set $\{1, 2, 3, 4, 6, 8, 12, 16, 24, 48\}$ of $48$ avoiding
  monochromatic 4-term unit-fraction solutions.

## Source correspondence

Corresponds to `Lower_Bound_Unit_Fractions.tex`
(`arXiv:2607.04373v1`):
- Odd prime power definition (line 98): `IsOddPrimePower`, `isOddPrimePower_iff_ne_two`.
- `\label{Theorem:2-ColorPrimePowers}` (lines 329–353) and `\label{Theorem:2-ColoringsCombined}`
  (odd prime power part, lines 99–101): `primePowColoring`,
  `not_hasMonoUnitFractionSol_primePowColoring`,
  `three_mul_sq_add_one_le_recipRado_two_of_prime_pow`,
  `three_mul_sq_add_one_le_recipRado_two_of_isOddPrimePower`.
- Remark on extended 2-colorings for $k = 3$ and $k = 5$ (lines 354–356):
  `remark32ColoringK3`, `not_hasMonoUnitFractionSol_remark32ColoringK3`,
  `thirty_five_le_recipRado_two_three`, `remark32ColoringK5`,
  `not_hasMonoUnitFractionSol_remark32ColoringK5`, `seventy_seven_le_recipRado_two_five`.
- Remark on divisor-set 2-coloring of $48$ for $k = 4$ (lines 490–492): `divisors48_eq`,
  `divisors48Coloring`, `not_exists_mono_unitFractionSol_divisors48Coloring`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2607_04373

/-! ### 1. Odd Prime Powers and `3k² + 1 ≤ f₂(k)` -/

section OddPrimePowers

/-- An integer `k` is an odd prime power if `k = p ^ m` for an odd prime `p` and an integer
`1 ≤ m`. -/
def IsOddPrimePower (k : ℕ) : Prop :=
  ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ k = p ^ m

theorem isOddPrimePower_def (k : ℕ) :
    IsOddPrimePower k = (∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ k = p ^ m) := by rfl

@[simp, grind =] theorem isOddPrimePower_iff {k : ℕ} :
    IsOddPrimePower k ↔ ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ k = p ^ m := by rfl

private lemma prime_odd_iff_ne_two {p : ℕ} (hp : p.Prime) : Odd p ↔ p ≠ 2 := by
  refine ⟨fun ⟨q, hq⟩ h2 ↦ by omega, fun hp2 ↦ ?_⟩
  rcases Nat.even_or_odd p with ⟨q, hq⟩ | hodd
  · exfalso
    have hdvd : 2 ∣ p := ⟨q, by omega⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega
  · exact hodd

/-- Characterization of `IsOddPrimePower k` via `p.Prime ∧ p ≠ 2`. -/
theorem isOddPrimePower_iff_ne_two {k : ℕ} :
    IsOddPrimePower k ↔ ∃ p m : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ m ∧ k = p ^ m := by
  rw [isOddPrimePower_iff]
  refine exists_congr fun p ↦ exists_congr fun m ↦ and_congr_right fun hp ↦ ?_
  rw [prime_odd_iff_ne_two hp]

/-- Explicit 2-coloring of `{1, ..., 3 * k²}` assigning color `0` to
`{1, 2} ∪ {3k, ..., 3k² - 1}` and color `1` to `{3, ..., 3k - 1} ∪ {3k²}`. -/
def primePowColoring (k : ℕ) : Finset.Icc 1 (3 * k ^ 2) → Fin 2 :=
  fun z ↦ if (3 ≤ z.1 ∧ z.1 < 3 * k) ∨ z.1 = 3 * k ^ 2 then 1 else 0

theorem primePowColoring_def (k : ℕ) :
    primePowColoring k =
      fun z ↦ if (3 ≤ z.1 ∧ z.1 < 3 * k) ∨ z.1 = 3 * k ^ 2 then 1 else 0 := by rfl

private lemma not_sol_outer_red_class {k : ℕ} (hk3 : 3 ≤ k) {x : Fin k → ℕ} {y : ℕ}
    (hx_pos : ∀ i, 1 ≤ x i) (hy_pos : 1 ≤ y)
    (hxA : ∀ i, x i ≤ 2 ∨ (3 * k ≤ x i ∧ x i < 3 * k ^ 2))
    (hyA : y ≤ 2 ∨ (3 * k ≤ y ∧ y < 3 * k ^ 2))
    (hsol : Nat.IsUnitFractionSol k x y) : False := by
  have hpow : (2 ^ 2 - 1) * k ^ 2 = 3 * k ^ 2 := by norm_num
  have hmem_sub : ∀ z, 1 ≤ z → (z ≤ 2 ∨ (3 * k ≤ z ∧ z < 3 * k ^ 2)) →
      z ∈ Finset.Icc 1 ((2 ^ 2 - 1) * k ^ 2 - 1) := fun z hz1 hz ↦ by
    rw [hpow]
    have h2lt : 2 ≤ 3 * k ^ 2 - 1 := by
      have : 27 ≤ 3 * k ^ 2 := by nlinarith
      omega
    exact Finset.mem_Icc.mpr ⟨hz1, by rcases hz with h | ⟨_, h⟩ <;> omega⟩
  have havoid := not_hasMonoUnitFractionSol_recipRadoColoring (r := 2) (k := k) (by decide) hk3
  apply havoid
  rw [Nat.hasMonoUnitFractionSol_iff_exists_nat]
  refine ⟨x, y, ⟨1, by decide⟩,
    fun i ↦ hmem_sub (x i) (hx_pos i) (hxA i),
    hmem_sub y hy_pos hyA, fun i ↦ ?_, ?_, hsol⟩
  · exact recipRadoColoring_two_eq_one hk3 ⟨x i, hmem_sub (x i) (hx_pos i) (hxA i)⟩
      (by rcases hxA i with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h])
  · exact recipRadoColoring_two_eq_one hk3 ⟨y, hmem_sub y hy_pos hyA⟩
      (by rcases hyA with h | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h])

private lemma not_dvd_lcm_div_of_padic {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (hk : k = p ^ m) {s : Finset ℕ} (hs_pos : ∀ z ∈ s, 0 < z)
    (hs_lt : ∀ z ∈ s, z < 3 * k) :
    ¬ p ∣ (insert (3 * k ^ 2) s).lcm id / (3 * k ^ 2) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hnot_dvd_elem : ∀ z ∈ s, ¬ p ^ (m + 1) ∣ z := fun z hz hdiv ↦ by
    have hlt := hs_lt z hz
    have hpos := hs_pos z hz
    have hle := Nat.le_of_dvd hpos hdiv
    have h3k_le : 3 * k ≤ p ^ (m + 1) := by
      rw [hk, pow_succ']
      exact Nat.mul_le_mul_right (p ^ m) hp3
    omega
  let L : ℕ := (insert (3 * k ^ 2) s).lcm id
  have h3k2_pos : 0 < 3 * k ^ 2 := by
    rw [hk]; exact Nat.mul_pos (by omega) (pow_pos (pow_pos hp.pos m) 2)
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    obtain ⟨z, hz, hz0⟩ := Finset.lcm_eq_zero_iff.mp hL0
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · exact h3k2_pos.ne' hz0
    · exact (hs_pos z hzs).ne' hz0
  have hdvd_L : 3 * k ^ 2 ∣ L := Finset.dvd_lcm (Finset.mem_insert_self _ _)
  intro hpdvd
  have hpm_dvd : p ^ (2 * m + 1) ∣ L := by
    obtain ⟨q, hq⟩ := hpdvd
    have hmul : L = (L / (3 * k ^ 2)) * (3 * k ^ 2) := (Nat.div_mul_cancel hdvd_L).symm
    have hL_eq : L = p ^ (2 * m + 1) * (3 * q) := by
      rw [hmul, hq, hk, ← pow_mul]
      calc p * q * (3 * p ^ (m * 2)) = (p ^ (m * 2) * p) * (3 * q) := by ring
        _ = p ^ (2 * m + 1) * (3 * q) := by rw [← pow_succ, Nat.mul_comm m 2]
    exact ⟨3 * q, hL_eq⟩
  have hdiv_all : ∀ z ∈ insert (3 * k ^ 2) s, z ∣ L / p := by
    intro z hz
    have hzdvd : z ∣ L := Finset.dvd_lcm hz
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · obtain ⟨q, hq⟩ := hpdvd
      have hL_eq : L = p * ((3 * k ^ 2) * q) := by
        calc L = (L / (3 * k ^ 2)) * (3 * k ^ 2) := (Nat.div_mul_cancel hdvd_L).symm
          _ = (p * q) * (3 * k ^ 2) := by rw [hq]
          _ = p * ((3 * k ^ 2) * q) := by ring
      have hL_div : L / p = (3 * k ^ 2) * q := by
        rw [hL_eq, Nat.mul_div_right _ hp.pos]
      exact hL_div ▸ dvd_mul_right _ _
    · have hp_fac_lt : z.factorization p < 2 * m + 1 := by
        by_contra hge
        have h1 : 2 * m + 1 ≤ z.factorization p := not_lt.mp hge
        have hpow_dvd : p ^ (2 * m + 1) ∣ z := by
          rw [← Nat.factorization_le_iff_dvd (pow_ne_zero (2 * m + 1) hp.ne_zero)
            (hs_pos z hzs).ne']
          intro q
          rw [hp.factorization_pow]
          by_cases hqp : q = p
          · rw [hqp]; simp [h1]
          · simp [hqp]
        exact hnot_dvd_elem z hzs
          (dvd_trans (Nat.pow_dvd_pow p (by omega : m + 1 ≤ 2 * m + 1)) hpow_dvd)
      have hpL : p ∣ L := dvd_trans (dvd_pow_self p (by omega : 2 * m + 1 ≠ 0)) hpm_dvd
      have hLdiv_ne : L / p ≠ 0 := by
        intro h0
        have := Nat.mul_div_cancel' hpL
        rw [h0, mul_zero] at this
        exact hL_pos.ne' this.symm
      have hL_div_fac : (L / p).factorization p = L.factorization p - 1 := by
        have hmul_eq : p * (L / p) = L := Nat.mul_div_cancel' hpL
        have hfac : L.factorization p = (p * (L / p)).factorization p := by rw [hmul_eq]
        rw [Nat.factorization_mul hp.ne_zero hLdiv_ne] at hfac
        simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_self] at hfac
        omega
      have hL_fac_ge : 2 * m + 1 ≤ L.factorization p := by
        have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero (2 * m + 1) hp.ne_zero)
          hL_pos.ne').mpr hpm_dvd p
        simpa [hp.factorization_pow] using hle
      rw [← Nat.factorization_le_iff_dvd (hs_pos z hzs).ne' hLdiv_ne]
      intro q
      have hzL_fac := (Nat.factorization_le_iff_dvd (hs_pos z hzs).ne' hL_pos.ne').mpr hzdvd q
      by_cases hqp : q = p
      · rw [hqp, hL_div_fac]; omega
      · have hmul_eq : p * (L / p) = L := Nat.mul_div_cancel' hpL
        have hfac : L.factorization q = (p * (L / p)).factorization q := by rw [hmul_eq]
        rw [Nat.factorization_mul hp.ne_zero hLdiv_ne, hp.factorization] at hfac
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hqp, zero_add] at hfac
        omega
  have hL_dvd : L ∣ L / p := Finset.lcm_dvd hdiv_all
  have hp_dvd : p ∣ L := dvd_trans (dvd_pow_self p (by omega : 2 * m + 1 ≠ 0)) hpm_dvd
  have hle_L : L ≤ L / p :=
    Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hL_pos hp_dvd) hp.pos) hL_dvd
  have hlt_L : L / p < L := Nat.div_lt_self hL_pos hp.one_lt
  omega

private lemma not_sol_primePow_blue_class {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (hk : k = p ^ m) {x : Fin k → ℕ} {y : ℕ}
    (hxB : ∀ i, (3 ≤ x i ∧ x i < 3 * k) ∨ x i = 3 * k ^ 2)
    (hyB : (3 ≤ y ∧ y < 3 * k) ∨ y = 3 * k ^ 2)
    (hsol : Nat.IsUnitFractionSol k x y) : False := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hk3 : 3 ≤ k := by
    have : p ^ 1 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
    rw [pow_one] at this; omega
  have hy_lt : y < 3 * k := by
    have hlt0 := hsol.lt (by omega : 2 ≤ k) ⟨0, by omega⟩
    rcases hxB ⟨0, by omega⟩ with ⟨_, h0⟩ | h0
    · omega
    · rcases hyB with ⟨_, hy⟩ | rfl
      · exact hy
      · omega
  have hnot_all_lt : ¬ ∀ i : Fin k, x i < 3 * k := by
    intro hall
    have hterm_ge : ∀ i : Fin k, (1 : ℚ) / ((3 * k : ℕ) : ℚ) < 1 / (x i : ℚ) := fun i ↦
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr (hsol.pos_left i)) (Nat.cast_lt.mpr (hall i))
    have hsum_gt : ∑ _i : Fin k, (1 : ℚ) / ((3 * k : ℕ) : ℚ) <
        ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) :=
      Finset.sum_lt_sum (fun i _ ↦ (hterm_ge i).le)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, hterm_ge _⟩
    have hconst : ∑ _i : Fin k, (1 : ℚ) / ((3 * k : ℕ) : ℚ) = (1 : ℚ) / 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul]
      have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
      norm_num
    have hlt_y : (1 : ℚ) / 3 < 1 / (y : ℚ) := by
      rw [← hconst]; exact hsum_gt.trans_eq hsol.sum_eq
    have hy_lt3 : y < 3 := by
      have hq := (one_div_lt_one_div (by norm_num : (0 : ℚ) < 3)
        (Nat.cast_pos.mpr hsol.pos_right)).mp hlt_y
      exact_mod_cast hq
    rcases hyB with ⟨hy3, _⟩ | rfl
    · omega
    · have : 3 < 3 * k ^ 2 := by nlinarith
      omega
  let S_top : Finset (Fin k) := Finset.univ.filter (fun i ↦ x i = 3 * k ^ 2)
  let S_bot : Finset (Fin k) := Finset.univ.filter (fun i ↦ x i < 3 * k)
  have hpart : ∀ i : Fin k, i ∈ S_top ∨ i ∈ S_bot := fun i ↦ by
    rcases hxB i with ⟨_, hlt⟩ | heq
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
  have hdisj : Disjoint S_top S_bot := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have heq := (Finset.mem_filter.mp h1).2
    have hlt := (Finset.mem_filter.mp h2).2
    have : 3 * k < 3 * k ^ 2 := by nlinarith
    omega
  have hunion : S_top ∪ S_bot = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_univ, iff_true]; exact hpart i
  let ℓ : ℕ := #S_top
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    have hℓ0 : S_top = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hnot_all_lt
    intro i
    rcases hpart i with h | h
    · rw [hℓ0] at h; exact absurd h (Finset.notMem_empty _)
    · exact (Finset.mem_filter.mp h).2
  have hℓ_lt_k : ℓ < k := by
    have hle : ℓ ≤ k := by simpa [ℓ] using Finset.card_le_univ S_top
    by_contra hge
    have hℓk : ℓ = k := by omega
    have htop_eq : S_top = Finset.univ := Finset.eq_univ_of_card _ (by simpa [ℓ])
    have hall_top : ∀ i : Fin k, x i = 3 * k ^ 2 := fun i ↦
      (Finset.mem_filter.mp (show i ∈ S_top by rw [htop_eq]; exact Finset.mem_univ i)).2
    have hsum_eq : ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) = 1 / ((3 * k : ℕ) : ℚ) := by
      have h1 : ∀ i : Fin k, (1 : ℚ) / (x i : ℚ) = 1 / ((3 * k ^ 2 : ℕ) : ℚ) := fun i ↦ by
        rw [hall_top i]
      simp only [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
      have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hy_eq : (y : ℚ) = (3 * k : ℕ) := by
      have hdiv : (1 : ℚ) / (y : ℚ) = 1 / ((3 * k : ℕ) : ℚ) := hsol.sum_eq.symm.trans hsum_eq
      have hy_q : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsol.pos_right.ne'
      have h3k_q : ((3 * k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp at hdiv; linarith
    have : y = 3 * k := by exact_mod_cast hy_eq
    omega
  let s : Finset ℕ := S_bot.image x
  let L : ℕ := (insert (3 * k ^ 2) s).lcm id
  have hs_pos : ∀ z ∈ s, 0 < z := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact hsol.pos_left i
  have hs_lt : ∀ z ∈ s, z < 3 * k := fun z hz ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hi).2
  have hndvd_L : ¬ p ∣ L / (3 * k ^ 2) := not_dvd_lcm_div_of_padic hp hp2 hm hk hs_pos hs_lt
  have h3k2_dvd_L : 3 * k ^ 2 ∣ L := Finset.dvd_lcm (Finset.mem_insert_self _ _)
  have hL_pos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    obtain ⟨z, hz, hz0⟩ := Finset.lcm_eq_zero_iff.mp hL0
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · exact (Nat.mul_pos (by omega : 0 < 3) (pow_pos (by omega) 2)).ne' hz0
    · exact (hs_pos z hzs).ne' hz0
  have hz_dvd_L : ∀ i ∈ S_bot, x i ∣ L := fun i hi ↦
    Finset.dvd_lcm (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hi))
  have hpm1_ndvd : ∀ z, 0 < z → z < 3 * k → ¬ p ^ (m + 1) ∣ z := fun z hz_pos hz_lt hdiv ↦ by
    have hle := Nat.le_of_dvd hz_pos hdiv
    have h3k_le : 3 * k ≤ p ^ (m + 1) := by
      rw [hk, pow_succ']; exact Nat.mul_le_mul_right _ hp3
    omega
  have hpm_dvd_L : p ^ (2 * m) ∣ L := by
    have hk2_dvd : p ^ (2 * m) ∣ 3 * k ^ 2 := by
      rw [hk, ← pow_mul, Nat.mul_comm m 2]
      exact dvd_mul_left _ _
    exact dvd_trans hk2_dvd h3k2_dvd_L
  have hpm_dvd_bot_term : ∀ i ∈ S_bot, p ^ m ∣ L / x i := fun i hi ↦ by
    have hi_lt : x i < 3 * k := (Finset.mem_filter.mp hi).2
    have hi_pos : 0 < x i := hsol.pos_left i
    have hnot_m1 := hpm1_ndvd (x i) hi_pos hi_lt
    have hxdvd : x i ∣ L := hz_dvd_L i hi
    have hdiv_ne : L / x i ≠ 0 := by
      intro h0
      have := Nat.div_mul_cancel hxdvd
      rw [h0, zero_mul] at this
      exact hL_pos.ne' this.symm
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero m hp.ne_zero) hdiv_ne]
    intro q
    rw [hp.factorization_pow]
    by_cases hqp : q = p
    · rw [hqp, Finsupp.single_eq_same]
      have hx_fac_lt : (x i).factorization p < m + 1 := by
        by_contra hge
        apply hnot_m1
        rw [← Nat.factorization_le_iff_dvd (pow_ne_zero (m + 1) hp.ne_zero) hi_pos.ne']
        intro r
        rw [hp.factorization_pow]
        by_cases hrp : r = p
        · rw [hrp, Finsupp.single_eq_same]; exact not_lt.mp hge
        · rw [Finsupp.single_eq_of_ne hrp]; exact Nat.zero_le _
      have hL_fac_ge : 2 * m ≤ L.factorization p := by
        have := (Nat.factorization_le_iff_dvd (pow_ne_zero (2 * m) hp.ne_zero) hL_pos.ne').mpr
          hpm_dvd_L p
        simpa [hp.factorization_pow] using this
      have hmul_eq : x i * (L / x i) = L := Nat.mul_div_cancel' hxdvd
      have hfac : L.factorization p = (x i * (L / x i)).factorization p := by rw [hmul_eq]
      rw [Nat.factorization_mul hi_pos.ne' hdiv_ne] at hfac
      simp only [Finsupp.coe_add, Pi.add_apply] at hfac
      omega
    · rw [Finsupp.single_eq_of_ne hqp]; exact Nat.zero_le _
  let sum_bot : ℕ := ∑ i ∈ S_bot, L / x i
  have hpm_dvd_sum_bot : p ^ m ∣ sum_bot := Finset.dvd_sum hpm_dvd_bot_term
  let N : ℕ := ℓ * (L / (3 * k ^ 2)) + sum_bot
  have hN_rat : (N : ℚ) / (L : ℚ) = 1 / (y : ℚ) := by
    have hsplit : ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) =
        (∑ i ∈ S_top, (1 : ℚ) / (x i : ℚ)) + ∑ i ∈ S_bot, (1 : ℚ) / (x i : ℚ) := by
      rw [← Finset.sum_union hdisj, hunion]
    have htop_sum : ∑ i ∈ S_top, (1 : ℚ) / (x i : ℚ) =
        ((ℓ * (L / (3 * k ^ 2)) : ℕ) : ℚ) / (L : ℚ) := by
      have hterm : ∀ i ∈ S_top, (1 : ℚ) / (x i : ℚ) =
          ((L / (3 * k ^ 2) : ℕ) : ℚ) / (L : ℚ) := fun i hi ↦ by
        have heqi : x i = 3 * k ^ 2 := (Finset.mem_filter.mp hi).2
        have hmul : 3 * k ^ 2 * (L / (3 * k ^ 2)) = L := Nat.mul_div_cancel' h3k2_dvd_L
        have hL_q : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
        have h3k2_q : ((3 * k ^ 2 : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (pow_pos (by omega) 2)).ne'
        rw [heqi]; field_simp
        exact_mod_cast hmul.symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      push_cast [ℓ]; ring
    have hbot_sum : ∑ i ∈ S_bot, (1 : ℚ) / (x i : ℚ) = (sum_bot : ℚ) / (L : ℚ) := by
      have hterm : ∀ i ∈ S_bot, (1 : ℚ) / (x i : ℚ) = ((L / x i : ℕ) : ℚ) / (L : ℚ) :=
        fun i hi ↦ by
          have hmul : x i * (L / x i) = L := Nat.mul_div_cancel' (hz_dvd_L i hi)
          have hL_q : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
          have hxi_q : (x i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hsol.pos_left i).ne'
          field_simp; exact_mod_cast hmul.symm
      rw [Finset.sum_congr rfl hterm]
      push_cast [sum_bot]
      rw [← Finset.sum_div]
    rw [← hsol.sum_eq, hsplit, htop_sum, hbot_sum, ← add_div]
    push_cast [N]; rfl
  have hyN_eq : y * N = L := by
    have hy_q : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsol.pos_right.ne'
    have hL_q : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
    field_simp at hN_rat
    have : N * y = L := by exact_mod_cast hN_rat
    linarith
  have hpm_dvd_yN : p ^ (2 * m) ∣ y * N := hyN_eq ▸ hpm_dvd_L
  have hy_ndvd_m1 : ¬ p ^ (m + 1) ∣ y := hpm1_ndvd y hsol.pos_right hy_lt
  have hpm_dvd_N : p ^ m ∣ N := by
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, mul_zero] at hyN_eq
      exact hL_pos.ne' hyN_eq.symm
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero m hp.ne_zero) hN_pos.ne']
    intro q
    rw [hp.factorization_pow]
    by_cases hqp : q = p
    · rw [hqp, Finsupp.single_eq_same]
      have hy_fac_lt : y.factorization p < m + 1 := by
        by_contra hge
        apply hy_ndvd_m1
        rw [← Nat.factorization_le_iff_dvd (pow_ne_zero (m + 1) hp.ne_zero)
          hsol.pos_right.ne']
        intro r
        rw [hp.factorization_pow]
        by_cases hrp : r = p
        · rw [hrp, Finsupp.single_eq_same]; exact not_lt.mp hge
        · rw [Finsupp.single_eq_of_ne hrp]; exact Nat.zero_le _
      have hyN_fac : 2 * m ≤ (y * N).factorization p := by
        have := (Nat.factorization_le_iff_dvd (pow_ne_zero (2 * m) hp.ne_zero)
          (Nat.mul_pos hsol.pos_right hN_pos).ne').mpr hpm_dvd_yN p
        simpa [hp.factorization_pow] using this
      rw [Nat.factorization_mul hsol.pos_right.ne' hN_pos.ne'] at hyN_fac
      simp only [Finsupp.coe_add, Pi.add_apply] at hyN_fac
      omega
    · rw [Finsupp.single_eq_of_ne hqp]; exact Nat.zero_le _
  have hpm_dvd_top : p ^ m ∣ ℓ * (L / (3 * k ^ 2)) :=
    (Nat.dvd_add_left hpm_dvd_sum_bot).mp hpm_dvd_N
  have hcop : Nat.Coprime (p ^ m) (L / (3 * k ^ 2)) :=
    (hp.coprime_iff_not_dvd.mpr hndvd_L).pow_left m
  have hk_dvd_ℓ : k ∣ ℓ := by
    rw [hk]
    exact hcop.dvd_of_dvd_mul_right hpm_dvd_top
  have hk_le_ℓ : k ≤ ℓ := Nat.le_of_dvd hℓ_pos hk_dvd_ℓ
  omega

/-- The 2-coloring `primePowColoring k` avoids monochromatic solutions to
`∑ i : Fin k, 1 / x i = 1 / y` whenever `k = p ^ m` for an odd prime `p` and `1 ≤ m`. -/
theorem not_hasMonoUnitFractionSol_primePowColoring {p m k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hm : 1 ≤ m) (hk : k = p ^ m) :
    ¬ Nat.HasMonoUnitFractionSol 2 k (3 * k ^ 2) (primePowColoring k) := by
  have hp2 : p ≠ 2 := (prime_odd_iff_ne_two hp).mp hodd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hk3 : 3 ≤ k := by
    have : p ^ 1 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
    rw [pow_one] at this; omega
  rw [Nat.hasMonoUnitFractionSol_iff_exists_nat]
  rintro ⟨x, y, col, hx_mem, hy_mem, hcx, hcy, hsol⟩
  have hmem_cls : ∀ z (hz : z ∈ Finset.Icc 1 (3 * k ^ 2)),
      (primePowColoring k ⟨z, hz⟩ = 0 → z ≤ 2 ∨ (3 * k ≤ z ∧ z < 3 * k ^ 2)) ∧
      (primePowColoring k ⟨z, hz⟩ = 1 → (3 ≤ z ∧ z < 3 * k) ∨ z = 3 * k ^ 2) := fun z hz ↦ by
    have hz_le : z ≤ 3 * k ^ 2 := (Finset.mem_Icc.mp hz).2
    dsimp [primePowColoring]
    split_ifs with hB
    · exact ⟨fun h0 ↦ absurd h0 (by decide), fun _ ↦ hB⟩
    · exact ⟨fun _ ↦ by omega, fun h1 ↦ absurd h1 (by decide)⟩
  fin_cases col
  · exact not_sol_outer_red_class hk3
      (fun i ↦ (Finset.mem_Icc.mp (hx_mem i)).1) (Finset.mem_Icc.mp hy_mem).1
      (fun i ↦ (hmem_cls (x i) (hx_mem i)).1 (hcx i))
      ((hmem_cls y hy_mem).1 hcy) hsol
  · exact not_sol_primePow_blue_class hp hp2 hm hk
      (fun i ↦ (hmem_cls (x i) (hx_mem i)).2 (hcx i))
      ((hmem_cls y hy_mem).2 hcy) hsol

/-- Odd-prime-power 2-color lower bound: `3 * k² + 1 ≤ f₂(k)` whenever `k = p ^ m` for an odd
prime `p` and `1 ≤ m`. -/
theorem three_mul_sq_add_one_le_recipRado_two_of_prime_pow {p m k : ℕ} (hp : p.Prime)
    (hodd : Odd p) (hm : 1 ≤ m) (hk : k = p ^ m) :
    3 * k ^ 2 + 1 ≤ Nat.recipRado 2 k := by
  have hp2 : p ≠ 2 := (prime_odd_iff_ne_two hp).mp hodd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hk3 : 3 ≤ k := by
    have : p ^ 1 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
    rw [pow_one] at this; omega
  suffices hlt : 3 * k ^ 2 < Nat.recipRado 2 k by omega
  rw [Nat.lt_recipRado_iff (by omega), Nat.isRecipRadoRamsey_iff]
  push Not
  intro _
  exact ⟨primePowColoring k, not_hasMonoUnitFractionSol_primePowColoring hp hodd hm hk⟩

/-- Predicate formulation of the odd-prime-power 2-color lower bound:
`IsOddPrimePower k → 3 * k² + 1 ≤ f₂(k)`. -/
theorem three_mul_sq_add_one_le_recipRado_two_of_isOddPrimePower {k : ℕ}
    (hk : IsOddPrimePower k) :
    3 * k ^ 2 + 1 ≤ Nat.recipRado 2 k := by
  obtain ⟨p, m, hp, hodd, hm, rfl⟩ := hk
  exact three_mul_sq_add_one_le_recipRado_two_of_prime_pow hp hodd hm rfl

end OddPrimePowers

/-! ### 2. Extended 2-Coloring Witnesses for `k = 3` (`n = 34`) and `k = 5` (`n = 76`) -/

section ExtendedWitnesses

private lemma not_prime_dvd_finset_lcm {q : ℕ} (hq : q.Prime) {T : Finset ℕ}
    (hT : ∀ t ∈ T, ¬ q ∣ t) : ¬ q ∣ T.lcm id := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty]
    exact hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.lcm_insert]
    intro hdvd
    have hmul : q ∣ a * s.lcm id := dvd_trans hdvd (Nat.lcm_dvd_mul a (s.lcm id))
    rcases hq.dvd_mul.mp hmul with hqa | hqs
    · exact hT a (Finset.mem_insert_self a s) hqa
    · exact ih (fun t ht ↦ hT t (Finset.mem_insert_of_mem ht)) hqs

private lemma not_eq_of_prime_dvd_unique {k z₀ q y : ℕ} {x : Fin k → ℕ}
    (hsol : Nat.IsUnitFractionSol k x y) (hq : q.Prime) (hkq : k < q) (hz₀_pos : 0 < z₀)
    (hz₀_dvd : q ∣ z₀) (hy_ndvd : ¬ q ∣ y)
    (hx_ndvd : ∀ i : Fin k, x i ≠ z₀ → ¬ q ∣ x i) :
    ∀ i : Fin k, x i ≠ z₀ := by
  intro i₀ hi₀
  let S_eq : Finset (Fin k) := Finset.univ.filter (fun i ↦ x i = z₀)
  let S_ne : Finset (Fin k) := Finset.univ.filter (fun i ↦ x i ≠ z₀)
  have hdisj : Disjoint S_eq S_ne := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S_eq ∪ S_ne = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S_eq, S_ne]
    exact em (x i = z₀)
  let m : ℕ := #S_eq
  have hm_pos : 1 ≤ m :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hm_lt_q : m < q := lt_of_le_of_lt (by simpa [m] using Finset.card_le_univ S_eq) hkq
  have hm_ndvd : ¬ q ∣ m := fun hdvd ↦ not_le_of_gt hm_lt_q (Nat.le_of_dvd hm_pos hdvd)
  let T : Finset ℕ := insert y (S_ne.image x)
  let L' : ℕ := T.lcm id
  have hT_pos : ∀ t ∈ T, 0 < t := fun t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | hmem
    · exact hsol.pos_right
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
      exact hsol.pos_left i
  have hL'_pos : 0 < L' := by
    by_contra h0
    have hL0 : L' = 0 := by omega
    obtain ⟨t, ht, ht0⟩ := Finset.lcm_eq_zero_iff.mp hL0
    exact (hT_pos t ht).ne' ht0
  have hL'_ndvd : ¬ q ∣ L' := by
    refine not_prime_dvd_finset_lcm hq fun t ht ↦ ?_
    rcases Finset.mem_insert.mp ht with rfl | hmem
    · exact hy_ndvd
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hmem
      exact hx_ndvd i (Finset.mem_filter.mp hi).2
  have hy_dvd : y ∣ L' := Finset.dvd_lcm (Finset.mem_insert_self y _)
  have hx_dvd : ∀ i ∈ S_ne, x i ∣ L' := fun i hi ↦
    Finset.dvd_lcm (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x hi))
  have hrat_eq : ((m * L' + ∑ i ∈ S_ne, z₀ * (L' / x i) : ℕ) : ℚ) / ((z₀ * L' : ℕ) : ℚ) =
      ((z₀ * (L' / y) : ℕ) : ℚ) / ((z₀ * L' : ℕ) : ℚ) := by
    have hz₀_q : (z₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz₀_pos.ne'
    have hL'_q : (L' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL'_pos.ne'
    have hsplit : ∑ i : Fin k, (1 : ℚ) / (x i : ℚ) =
        (∑ i ∈ S_eq, (1 : ℚ) / (x i : ℚ)) + ∑ i ∈ S_ne, (1 : ℚ) / (x i : ℚ) := by
      rw [← Finset.sum_union hdisj, hunion]
    have heq_part : ∑ i ∈ S_eq, (1 : ℚ) / (x i : ℚ) =
        ((m * L' : ℕ) : ℚ) / ((z₀ * L' : ℕ) : ℚ) := by
      have hterm : ∀ i ∈ S_eq, (1 : ℚ) / (x i : ℚ) = (L' : ℚ) / ((z₀ * L' : ℕ) : ℚ) :=
        fun i hi ↦ by
          rw [(Finset.mem_filter.mp hi).2]
          push_cast; field_simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      push_cast [m]; ring
    have hne_part : ∑ i ∈ S_ne, (1 : ℚ) / (x i : ℚ) =
        ((∑ i ∈ S_ne, z₀ * (L' / x i) : ℕ) : ℚ) / ((z₀ * L' : ℕ) : ℚ) := by
      have hterm : ∀ i ∈ S_ne, (1 : ℚ) / (x i : ℚ) =
          ((z₀ * (L' / x i) : ℕ) : ℚ) / ((z₀ * L' : ℕ) : ℚ) := fun i hi ↦ by
        have hmul : x i * (L' / x i) = L' := Nat.mul_div_cancel' (hx_dvd i hi)
        have hxi_q : (x i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hsol.pos_left i).ne'
        push_cast; field_simp
        have hnat : L' = x i * (L' / x i) := hmul.symm
        exact_mod_cast hnat
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      push_cast; rfl
    have hrhs_part : (1 : ℚ) / (y : ℚ) =
        ((z₀ * (L' / y) : ℕ) : ℚ) / ((z₀ * L' : ℕ) : ℚ) := by
      have hmul : y * (L' / y) = L' := Nat.mul_div_cancel' hy_dvd
      have hy_q : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsol.pos_right.ne'
      push_cast; field_simp
      have hnat : L' = y * (L' / y) := hmul.symm
      exact_mod_cast hnat
    rw [← hrhs_part, ← hsol.sum_eq, hsplit, heq_part, hne_part, ← add_div]
    push_cast; rfl
  have hden_ne : ((z₀ * L' : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos hz₀_pos hL'_pos).ne'
  have hnat_eq : m * L' + ∑ i ∈ S_ne, z₀ * (L' / x i) = z₀ * (L' / y) := by
    exact_mod_cast (div_left_inj₀ hden_ne).mp hrat_eq
  have hq_sum : q ∣ ∑ i ∈ S_ne, z₀ * (L' / x i) :=
    Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left hz₀_dvd _
  have hq_rhs : q ∣ z₀ * (L' / y) := dvd_mul_of_dvd_left hz₀_dvd _
  have hq_mL : q ∣ m * L' := (Nat.dvd_add_left hq_sum).mp (hnat_eq.symm ▸ hq_rhs)
  rcases hq.dvd_mul.mp hq_mL with hqm | hqL
  · exact hm_ndvd hqm
  · exact hL'_ndvd hqL

/-- Explicit 2-coloring of `{1, ..., 34}` assigning color `0` (red) to
`{1, 2} ∪ {9, ..., 26}` and color `1` (blue) to `{3, ..., 8} ∪ {27, ..., 34}`. -/
def remark32ColoringK3 : Finset.Icc 1 34 → Fin 2 :=
  fun z ↦ if (3 ≤ z.1 ∧ z.1 ≤ 8) ∨ 27 ≤ z.1 then 1 else 0

theorem remark32ColoringK3_def :
    remark32ColoringK3 = fun z ↦ if (3 ≤ z.1 ∧ z.1 ≤ 8) ∨ 27 ≤ z.1 then 1 else 0 := by rfl

private lemma no_scaled_sum_remark32_k3 :
    ∀ u ∈ ([10080, 7560, 6048, 5040, 4320, 3780, 1120, 1080, 1008, 945] : List ℕ),
      ∀ v ∈ ([10080, 7560, 6048, 5040, 4320, 3780, 1120, 1080, 1008, 945] : List ℕ),
        ∀ w ∈ ([10080, 7560, 6048, 5040, 4320, 3780, 1120, 1080, 1008, 945] : List ℕ),
          u + v + w ∉ ([10080, 7560, 6048, 5040, 4320, 3780] : List ℕ) := by
  decide

private lemma dvd_30240_of_mem_remark32_y :
    ∀ y ∈ ([3, 4, 5, 6, 7, 8] : List ℕ),
      y ∣ 30240 ∧ 30240 / y ∈ ([10080, 7560, 6048, 5040, 4320, 3780] : List ℕ) := by
  decide

/-- The 2-coloring `remark32ColoringK3` on `{1, ..., 34}` has no monochromatic solution to
`1 / x₁ + 1 / x₂ + 1 / x₃ = 1 / y`. -/
theorem not_hasMonoUnitFractionSol_remark32ColoringK3 :
    ¬ Nat.HasMonoUnitFractionSol 2 3 34 remark32ColoringK3 := by
  rw [Nat.hasMonoUnitFractionSol_iff_exists_nat]
  rintro ⟨x, y, col, hx_mem, hy_mem, hcx, hcy, hsol⟩
  fin_cases col
  · have hxA : ∀ i : Fin 3, x i ≤ 2 ∨ (3 * 3 ≤ x i ∧ x i < 3 * 3 ^ 2) := fun i ↦ by
      have hz := Finset.mem_Icc.mp (hx_mem i)
      have hc := hcx i
      dsimp [remark32ColoringK3] at hc
      split_ifs at hc with hB
      · exact absurd hc (by decide)
      · omega
    have hyA : y ≤ 2 ∨ (3 * 3 ≤ y ∧ y < 3 * 3 ^ 2) := by
      have hz := Finset.mem_Icc.mp hy_mem
      dsimp [remark32ColoringK3] at hcy
      split_ifs at hcy with hB
      · exact absurd hcy (by decide)
      · omega
    exact not_sol_outer_red_class (by decide)
      (fun i ↦ (Finset.mem_Icc.mp (hx_mem i)).1) (Finset.mem_Icc.mp hy_mem).1 hxA hyA hsol
  · have hxB : ∀ i : Fin 3, (3 ≤ x i ∧ x i ≤ 8) ∨ (27 ≤ x i ∧ x i ≤ 34) := fun i ↦ by
      have hz := Finset.mem_Icc.mp (hx_mem i)
      have hc := hcx i
      dsimp [remark32ColoringK3] at hc
      split_ifs at hc with hB
      · omega
      · exact absurd hc (by decide)
    have hyB : (3 ≤ y ∧ y ≤ 8) ∨ (27 ≤ y ∧ y ≤ 34) := by
      have hz := Finset.mem_Icc.mp hy_mem
      dsimp [remark32ColoringK3] at hcy
      split_ifs at hcy with hB
      · omega
      · exact absurd hcy (by decide)
    have hy_le8 : 3 ≤ y ∧ y ≤ 8 := by
      rcases hyB with h | h
      · exact h
      · exfalso
        have hsum_ge : (3 : ℚ) / 34 ≤ ∑ i : Fin 3, (1 : ℚ) / (x i : ℚ) := by
          have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
              (1 : ℚ) / 34 ≤ 1 / (x i : ℚ) := fun i _ ↦
            one_div_le_one_div_of_le (Nat.cast_pos.mpr (hsol.pos_left i))
              (Nat.cast_le.mpr (Finset.mem_Icc.mp (hx_mem i)).2)
          calc (3 : ℚ) / 34 = ∑ _i : Fin 3, (1 : ℚ) / 34 := by norm_num
            _ ≤ ∑ i : Fin 3, (1 : ℚ) / (x i : ℚ) := Finset.sum_le_sum hterm
        have hy_ub : (1 : ℚ) / (y : ℚ) ≤ 1 / 27 :=
          one_div_le_one_div_of_le (by norm_num) (Nat.cast_le.mpr h.1)
        linarith [hsol.sum_eq]
    have hne34 : ∀ i : Fin 3, x i ≠ 34 :=
      not_eq_of_prime_dvd_unique hsol (q := 17) (by decide) (by decide) (by decide) (by decide)
        (by omega) fun i hi ↦ by have := hxB i; omega
    have hne33 : ∀ i : Fin 3, x i ≠ 33 :=
      not_eq_of_prime_dvd_unique hsol (q := 11) (by decide) (by decide) (by decide) (by decide)
        (by omega) fun i hi ↦ by have := hxB i; omega
    have hne31 : ∀ i : Fin 3, x i ≠ 31 :=
      not_eq_of_prime_dvd_unique hsol (q := 31) (by decide) (by decide) (by decide) (by decide)
        (by omega) fun i hi ↦ by have := hxB i; omega
    have hne29 : ∀ i : Fin 3, x i ≠ 29 :=
      not_eq_of_prime_dvd_unique hsol (q := 29) (by decide) (by decide) (by decide) (by decide)
        (by omega) fun i hi ↦ by have := hxB i; omega
    have hx_mem_reduced : ∀ i : Fin 3,
        x i ∈ ([3, 4, 5, 6, 7, 8, 27, 28, 30, 32] : List ℕ) := fun i ↦ by
      have hB := hxB i
      have h1 := hne34 i; have h2 := hne33 i; have h3 := hne31 i; have h4 := hne29 i
      rcases hB with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · interval_cases x i <;> decide
      · interval_cases x i <;> first | contradiction | decide
    have hdvd_elem : ∀ z ∈ ([3, 4, 5, 6, 7, 8, 27, 28, 30, 32] : List ℕ),
        z ∣ 30240 ∧ 30240 / z ∈
          ([10080, 7560, 6048, 5040, 4320, 3780, 1120, 1080, 1008, 945] : List ℕ) := by
      decide
    have hy_mem_list : y ∈ ([3, 4, 5, 6, 7, 8] : List ℕ) := by
      rcases hy_le8 with ⟨hlo, hhi⟩
      interval_cases y <;> decide
    have hy_dvd : y ∣ 30240 ∧ 30240 / y ∈ ([10080, 7560, 6048, 5040, 4320, 3780] : List ℕ) :=
      dvd_30240_of_mem_remark32_y y hy_mem_list
    have hterm_eq : ∀ i : Fin 3,
        (1 : ℚ) / (x i : ℚ) = ((30240 / x i : ℕ) : ℚ) / 30240 := fun i ↦ by
      have hd := (hdvd_elem (x i) (hx_mem_reduced i)).1
      have hmul : x i * (30240 / x i) = 30240 := Nat.mul_div_cancel' hd
      have hxi_q : (x i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hsol.pos_left i).ne'
      field_simp
      exact_mod_cast hmul.symm
    have hy_eq_q : (1 : ℚ) / (y : ℚ) = ((30240 / y : ℕ) : ℚ) / 30240 := by
      have hmul : y * (30240 / y) = 30240 := Nat.mul_div_cancel' hy_dvd.1
      have hy_q : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hsol.pos_right.ne'
      field_simp
      exact_mod_cast hmul.symm
    have hsum_nat : 30240 / x 0 + 30240 / x 1 + 30240 / x 2 = 30240 / y := by
      have hsum := hsol.sum_eq
      rw [Fin.sum_univ_three, hterm_eq 0, hterm_eq 1, hterm_eq 2, hy_eq_q,
        ← add_div, ← add_div] at hsum
      have hq : ((30240 / x 0 + 30240 / x 1 + 30240 / x 2 : ℕ) : ℚ) =
          ((30240 / y : ℕ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast hq
    exact no_scaled_sum_remark32_k3
      (30240 / x 0) (hdvd_elem (x 0) (hx_mem_reduced 0)).2
      (30240 / x 1) (hdvd_elem (x 1) (hx_mem_reduced 1)).2
      (30240 / x 2) (hdvd_elem (x 2) (hx_mem_reduced 2)).2
      (hsum_nat ▸ hy_dvd.2)

/-- Lower bound `35 ≤ f₂(3)` certified by `remark32ColoringK3`. -/
theorem thirty_five_le_recipRado_two_three : 35 ≤ Nat.recipRado 2 3 := by
  suffices hlt : 34 < Nat.recipRado 2 3 by omega
  rw [Nat.lt_recipRado_iff (by decide), Nat.isRecipRadoRamsey_iff]
  push Not
  intro _
  exact ⟨remark32ColoringK3, not_hasMonoUnitFractionSol_remark32ColoringK3⟩

/-- Explicit 2-coloring of `{1, ..., 76}` assigning color `0` (red) to
`{1, 2} ∪ {15, ..., 74}` and color `1` (blue) to `{3, ..., 14} ∪ {75, 76}`. -/
def remark32ColoringK5 : Finset.Icc 1 76 → Fin 2 :=
  fun z ↦ if (3 ≤ z.1 ∧ z.1 ≤ 14) ∨ 75 ≤ z.1 then 1 else 0

theorem remark32ColoringK5_def :
    remark32ColoringK5 = fun z ↦ if (3 ≤ z.1 ∧ z.1 ≤ 14) ∨ 75 ≤ z.1 then 1 else 0 := by rfl

/-- The 2-coloring `remark32ColoringK5` on `{1, ..., 76}` has no monochromatic solution to
`∑ i : Fin 5, 1 / x i = 1 / y`. -/
theorem not_hasMonoUnitFractionSol_remark32ColoringK5 :
    ¬ Nat.HasMonoUnitFractionSol 2 5 76 remark32ColoringK5 := by
  rw [Nat.hasMonoUnitFractionSol_iff_exists_nat]
  rintro ⟨x, y, col, hx_mem, hy_mem, hcx, hcy, hsol⟩
  fin_cases col
  · have hxA : ∀ i : Fin 5, x i ≤ 2 ∨ (3 * 5 ≤ x i ∧ x i < 3 * 5 ^ 2) := fun i ↦ by
      have hz := Finset.mem_Icc.mp (hx_mem i)
      have hc := hcx i
      dsimp [remark32ColoringK5] at hc
      split_ifs at hc with hB
      · exact absurd hc (by decide)
      · omega
    have hyA : y ≤ 2 ∨ (3 * 5 ≤ y ∧ y < 3 * 5 ^ 2) := by
      have hz := Finset.mem_Icc.mp hy_mem
      dsimp [remark32ColoringK5] at hcy
      split_ifs at hcy with hB
      · exact absurd hcy (by decide)
      · omega
    exact not_sol_outer_red_class (by decide)
      (fun i ↦ (Finset.mem_Icc.mp (hx_mem i)).1) (Finset.mem_Icc.mp hy_mem).1 hxA hyA hsol
  · have hxB : ∀ i : Fin 5, (3 ≤ x i ∧ x i ≤ 14) ∨ x i = 75 ∨ x i = 76 := fun i ↦ by
      have hz := Finset.mem_Icc.mp (hx_mem i)
      have hc := hcx i
      dsimp [remark32ColoringK5] at hc
      split_ifs at hc with hB
      · omega
      · exact absurd hc (by decide)
    have hyB : (3 ≤ y ∧ y ≤ 14) ∨ y = 75 ∨ y = 76 := by
      have hz := Finset.mem_Icc.mp hy_mem
      dsimp [remark32ColoringK5] at hcy
      split_ifs at hcy with hB
      · omega
      · exact absurd hcy (by decide)
    have hy_le14 : 3 ≤ y ∧ y ≤ 14 := by
      rcases hyB with h | h75 | h76
      · exact h
      · exfalso
        have hsum_ge : (5 : ℚ) / 76 ≤ ∑ i : Fin 5, (1 : ℚ) / (x i : ℚ) := by
          have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
              (1 : ℚ) / 76 ≤ 1 / (x i : ℚ) := fun i _ ↦
            one_div_le_one_div_of_le (Nat.cast_pos.mpr (hsol.pos_left i))
              (Nat.cast_le.mpr (Finset.mem_Icc.mp (hx_mem i)).2)
          calc (5 : ℚ) / 76 = ∑ _i : Fin 5, (1 : ℚ) / 76 := by norm_num
            _ ≤ ∑ i : Fin 5, (1 : ℚ) / (x i : ℚ) := Finset.sum_le_sum hterm
        rw [hsol.sum_eq, h75] at hsum_ge
        norm_num at hsum_ge
      · have hlt := hsol.lt (by decide : 2 ≤ 5) 0
        have hx0_le := (Finset.mem_Icc.mp (hx_mem 0)).2
        omega
    have hne76 : ∀ i : Fin 5, x i ≠ 76 :=
      not_eq_of_prime_dvd_unique hsol (q := 19) (by decide) (by decide) (by decide) (by decide)
        (by omega) fun i hi ↦ by have := hxB i; omega
    exact not_sol_primePow_blue_class (p := 5) (m := 1) (k := 5) (by decide) (by decide)
      le_rfl (by norm_num)
      (fun i ↦ by have := hxB i; have := hne76 i; omega)
      (Or.inl ⟨hy_le14.1, by omega⟩) hsol

/-- Lower bound `77 ≤ f₂(5)` certified by `remark32ColoringK5`. -/
theorem seventy_seven_le_recipRado_two_five : 77 ≤ Nat.recipRado 2 5 := by
  suffices hlt : 76 < Nat.recipRado 2 5 by omega
  rw [Nat.lt_recipRado_iff (by decide), Nat.isRecipRadoRamsey_iff]
  push Not
  intro _
  exact ⟨remark32ColoringK5, not_hasMonoUnitFractionSol_remark32ColoringK5⟩

end ExtendedWitnesses

/-! ### 3. Divisor-Set 2-Coloring Counterexample on `Nat.divisors 48` for `k = 4` -/

section Divisors48Counterexample

/-- Explicit enumeration of all positive divisors of `48`:
`Nat.divisors 48 = {1, 2, 3, 4, 6, 8, 12, 16, 24, 48}`. -/
theorem divisors48_eq :
    Nat.divisors 48 = ({1, 2, 3, 4, 6, 8, 12, 16, 24, 48} : Finset ℕ) := by
  decide

/-- Explicit 2-coloring of `Nat.divisors 48` assigning color `0` (red) to
`{1, 8, 12, 16, 24}` and color `1` (blue) to `{2, 3, 4, 6, 48}`. -/
def divisors48Coloring : ↥(Nat.divisors 48) → Fin 2 :=
  fun z ↦ if z.1 ∈ ({1, 8, 12, 16, 24} : Finset ℕ) then 0 else 1

theorem divisors48Coloring_def :
    divisors48Coloring =
      fun z ↦ if z.1 ∈ ({1, 8, 12, 16, 24} : Finset ℕ) then 0 else 1 := by rfl

/-- Characterization of the blue color class (`1 : Fin 2`) of `divisors48Coloring` as
`{2, 3, 4, 6, 48}`. -/
theorem divisors48Coloring_eq_one_iff (z : ↥(Nat.divisors 48)) :
    divisors48Coloring z = 1 ↔ z.1 ∈ ({2, 3, 4, 6, 48} : Finset ℕ) := by
  have hz_mem : z.1 ∈ ({1, 2, 3, 4, 6, 8, 12, 16, 24, 48} : Finset ℕ) := divisors48_eq ▸ z.2
  dsimp [divisors48Coloring]
  split_ifs with h
  · constructor
    · intro h0; exact absurd h0 (by decide)
    · intro h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h h1; omega
  · constructor
    · intro _; simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem h ⊢; omega
    · intro _; rfl

private lemma no_scaled_sum_divisors48 :
    (∀ a ∈ ([48, 6, 4, 3, 2] : List ℕ),
      ∀ b ∈ ([48, 6, 4, 3, 2] : List ℕ),
        ∀ c ∈ ([48, 6, 4, 3, 2] : List ℕ),
          ∀ d ∈ ([48, 6, 4, 3, 2] : List ℕ),
            a + b + c + d ∉ ([48, 6, 4, 3, 2] : List ℕ)) ∧
    (∀ a ∈ ([24, 16, 12, 8, 1] : List ℕ),
      ∀ b ∈ ([24, 16, 12, 8, 1] : List ℕ),
        ∀ c ∈ ([24, 16, 12, 8, 1] : List ℕ),
          ∀ d ∈ ([24, 16, 12, 8, 1] : List ℕ),
            a + b + c + d ∉ ([24, 16, 12, 8, 1] : List ℕ)) := by
  decide

/-- The 2-coloring `divisors48Coloring` of `Nat.divisors 48` has no monochromatic 4-term
unit-fraction solution `1 / x₁ + 1 / x₂ + 1 / x₃ + 1 / x₄ = 1 / y`, demonstrating that LCM
duality on divisor sets does not directly prove `f₂(4) = 48`. -/
theorem not_exists_mono_unitFractionSol_divisors48Coloring :
    ¬ ∃ (x : Fin 4 → ↥(Nat.divisors 48)) (y : ↥(Nat.divisors 48)) (col : Fin 2),
      (∀ i, divisors48Coloring (x i) = col) ∧ divisors48Coloring y = col ∧
        Nat.IsUnitFractionSol 4 (fun i ↦ (x i).1) y.1 := by
  rintro ⟨x, y, col, hcx, hcy, hsol⟩
  have hdiv : ∀ z : ↥(Nat.divisors 48), z.1 ∣ 48 := fun z ↦ (Nat.mem_divisors.mp z.2).1
  have hterm_eq : ∀ z : ↥(Nat.divisors 48), 0 < z.1 →
      (1 : ℚ) / (z.1 : ℚ) = ((48 / z.1 : ℕ) : ℚ) / 48 := fun z hz ↦ by
    have hmul : z.1 * (48 / z.1) = 48 := Nat.mul_div_cancel' (hdiv z)
    have hzq : (z.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
    field_simp
    exact_mod_cast hmul.symm
  have hsum_nat : 48 / (x 0).1 + 48 / (x 1).1 + 48 / (x 2).1 + 48 / (x 3).1 = 48 / y.1 := by
    have hsum := hsol.sum_eq
    have hx_eq : ∑ i : Fin 4, (1 : ℚ) / ((x i).1 : ℚ) =
        (1 : ℚ) / (x 0).1 + 1 / (x 1).1 + 1 / (x 2).1 + 1 / (x 3).1 := by
      simp [Fin.sum_univ_four, add_assoc]
    rw [hx_eq, hterm_eq (x 0) (hsol.pos_left 0), hterm_eq (x 1) (hsol.pos_left 1),
      hterm_eq (x 2) (hsol.pos_left 2), hterm_eq (x 3) (hsol.pos_left 3),
      hterm_eq y hsol.pos_right, ← add_div, ← add_div, ← add_div] at hsum
    have hq : ((48 / (x 0).1 + 48 / (x 1).1 + 48 / (x 2).1 + 48 / (x 3).1 : ℕ) : ℚ) =
        ((48 / y.1 : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq
  have hred_quot : ∀ z : ↥(Nat.divisors 48),
      divisors48Coloring z = 0 → 48 / z.1 ∈ ([48, 6, 4, 3, 2] : List ℕ) := by decide
  have hblue_quot : ∀ z : ↥(Nat.divisors 48),
      divisors48Coloring z = 1 → 48 / z.1 ∈ ([24, 16, 12, 8, 1] : List ℕ) := by decide
  fin_cases col
  · exact no_scaled_sum_divisors48.1
      (48 / (x 0).1) (hred_quot (x 0) (hcx 0))
      (48 / (x 1).1) (hred_quot (x 1) (hcx 1))
      (48 / (x 2).1) (hred_quot (x 2) (hcx 2))
      (48 / (x 3).1) (hred_quot (x 3) (hcx 3))
      (hsum_nat ▸ hred_quot y hcy)
  · exact no_scaled_sum_divisors48.2
      (48 / (x 0).1) (hblue_quot (x 0) (hcx 0))
      (48 / (x 1).1) (hblue_quot (x 1) (hcx 1))
      (48 / (x 2).1) (hblue_quot (x 2) (hcx 2))
      (48 / (x 3).1) (hblue_quot (x 3) (hcx 3))
      (hsum_nat ▸ hblue_quot y hcy)

end Divisors48Counterexample

end Papers.arxiv_2607_04373
