module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Hui Yan, Ya-Ting Xu, "A necessary
   condition for a Romanoff type theorem", arXiv:2610.28237, https://arxiv.org/abs/2610.28237.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Local Sieve Estimates Modulo Odd Prime Products

Elementary second-moment and residue-unit bounds on arithmetic progressions modulo
$Q = \prod_{q \in \mathcal{F}} q$ for a nonempty finite set $\mathcal{F}$ of odd primes:

* `Nat.chiMod4`: real-valued nontrivial quadratic character modulo $4$, equal to $1$ for
  $q \equiv 1 \pmod 4$ and $-1$ for $q \equiv 3 \pmod 4$.
* `Nat.sieveRecipSum`: prime-reciprocal sum $H = \sum_{q \in \mathcal{F}} 1 / q$.
* `Nat.sieveModulus`: squarefree odd modulus $Q = \prod_{q \in \mathcal{F}} q$.
* `Nat.sieveDeviation`: balanced divisor-sum character discrepancy
  $T(n) = \sum_{q \in \mathcal{F},\; q \mid n} \chi(q) - \sum_{q \in \mathcal{F}} \chi(q) / q$.
* `Nat.sieve_integer_bound` and `Nat.sieve_unit_bound`: the Chebyshev second-moment bounds
  $|\{1 \le n \le Q : T(n) \ge H / 2\}| \le 4 Q / H$ and
  $\varphi(Q)^{-2} |\{(u, v) : 1 \le u, v \le Q,\; \gcd(uv, Q) = 1,\;
  T(u^2 + v^2) < H / 2\}| \le 10 / H$.

## Main declarations

- `Nat.chiMod4`, `Nat.sieveRecipSum`, `Nat.sieveModulus`, `Nat.sieveDeviation`.
- `Nat.sieveDeviation_eq_of_modEq`, `Nat.sieve_integer_bound`, `Nat.sieve_unit_bound`.

## Source correspondence

- `romanoff_necessity_final_noAI.tex`:
  - Definition of $\chi(q)$ (Section 2): `Nat.chiMod4`.
  - `\label{lem:local}`: `Nat.sieveRecipSum`, `Nat.sieveModulus`, `Nat.sieveDeviation`,
    `Nat.sieve_integer_bound` (`\eqref{eq:integer-bound}`),
    `Nat.sieve_unit_bound` (`\eqref{eq:unit-bound}`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Nat

/-! ### 1. Quadratic Character Modulo 4 and Local Sieve Functions -/

/-- Real-valued nontrivial quadratic character $\chi$ modulo $4$: equals $1$ for
$q \equiv 1 \pmod 4$, $-1$ for $q \equiv 3 \pmod 4$, and $0$ for even $q$. -/
def chiMod4 (q : ℕ) : ℝ :=
  (ZMod.χ₄ q : ℝ)

/-- Definitional formula for `Nat.chiMod4`. -/
theorem chiMod4_def (q : ℕ) : chiMod4 q = (ZMod.χ₄ q : ℝ) := rfl

/-- Explicit congruence formula for `Nat.chiMod4`. -/
theorem chiMod4_eq_ite (q : ℕ) :
    chiMod4 q = if q % 2 = 0 then 0 else if q % 4 = 1 then 1 else -1 := by
  rw [chiMod4_def, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

@[simp, grind =]
theorem chiMod4_zero : chiMod4 0 = 0 := by simp [chiMod4_eq_ite]

@[simp, grind =]
theorem chiMod4_one : chiMod4 1 = 1 := by simp [chiMod4_eq_ite]

theorem chiMod4_two : chiMod4 2 = 0 := by simp [chiMod4_eq_ite]

theorem chiMod4_three : chiMod4 3 = -1 := by simp [chiMod4_eq_ite]

theorem chiMod4_five : chiMod4 5 = 1 := by simp [chiMod4_eq_ite]

/-- For $q \equiv 1 \pmod 4$, `Nat.chiMod4 q = 1`. -/
theorem chiMod4_eq_one_of_mod_four_eq_one {q : ℕ} (hq : q % 4 = 1) : chiMod4 q = 1 := by
  rw [chiMod4_def, ZMod.χ₄_nat_one_mod_four hq, Int.cast_one]

/-- For $q \equiv 3 \pmod 4$, `Nat.chiMod4 q = -1`. -/
theorem chiMod4_eq_neg_one_of_mod_four_eq_three {q : ℕ} (hq : q % 4 = 3) : chiMod4 q = -1 := by
  rw [chiMod4_def, ZMod.χ₄_nat_three_mod_four hq]
  norm_num

/-- For every odd natural number $q$, `chiMod4 q ^ 2 = 1`. -/
theorem chiMod4_sq_eq_one_of_odd {q : ℕ} (hq : Odd q) : chiMod4 q ^ 2 = 1 := by
  rw [chiMod4_eq_ite]
  have hmod2 : q % 2 = 1 := Nat.odd_iff.mp hq
  simp only [hmod2, Nat.one_ne_zero, ↓reduceIte]
  split_ifs <;> norm_num

/-- Nonnegativity of $1 + \chi(q)$ for every $q \in \mathbb{N}$. -/
theorem one_add_chiMod4_nonneg (q : ℕ) : 0 ≤ 1 + chiMod4 q := by
  rw [chiMod4_eq_ite]
  split_ifs <;> norm_num

/-- Upper bound $\chi(q) \le 1$ for every $q \in \mathbb{N}$. -/
theorem chiMod4_le_one (q : ℕ) : chiMod4 q ≤ 1 := by
  rw [chiMod4_eq_ite]
  split_ifs <;> norm_num

/-- Sum of reciprocals $H(\mathcal{F}) = \sum_{q \in \mathcal{F}} 1 / q$. -/
noncomputable def sieveRecipSum (F : Finset ℕ) : ℝ :=
  ∑ q ∈ F, (q : ℝ)⁻¹

/-- Definitional formula for `Nat.sieveRecipSum`. -/
theorem sieveRecipSum_def (F : Finset ℕ) : sieveRecipSum F = ∑ q ∈ F, (q : ℝ)⁻¹ := rfl

@[simp, grind =]
theorem sieveRecipSum_empty : sieveRecipSum ∅ = 0 := by simp [sieveRecipSum_def]

@[simp, grind =]
theorem sieveRecipSum_singleton (q : ℕ) : sieveRecipSum {q} = (q : ℝ)⁻¹ := by
  simp [sieveRecipSum_def]

/-- Product modulus $Q(\mathcal{F}) = \prod_{q \in \mathcal{F}} q$. -/
def sieveModulus (F : Finset ℕ) : ℕ :=
  ∏ q ∈ F, q

/-- Definitional formula for `Nat.sieveModulus`. -/
theorem sieveModulus_def (F : Finset ℕ) : sieveModulus F = ∏ q ∈ F, q := rfl

@[simp, grind =]
theorem sieveModulus_empty : sieveModulus ∅ = 1 := by simp [sieveModulus_def]

@[simp, grind =]
theorem sieveModulus_singleton (q : ℕ) : sieveModulus {q} = q := by simp [sieveModulus_def]

/-- Balanced divisor discrepancy
$T_{\mathcal{F}}(n) = \sum_{q \in \mathcal{F},\; q \mid n} \chi(q) -
\sum_{q \in \mathcal{F}} \chi(q) / q$. -/
noncomputable def sieveDeviation (F : Finset ℕ) (n : ℕ) : ℝ :=
  (∑ q ∈ F with q ∣ n, chiMod4 q) - ∑ q ∈ F, chiMod4 q / (q : ℝ)

/-- Definitional formula for `Nat.sieveDeviation`. -/
theorem sieveDeviation_def (F : Finset ℕ) (n : ℕ) :
    sieveDeviation F n = (∑ q ∈ F with q ∣ n, chiMod4 q) - ∑ q ∈ F, chiMod4 q / (q : ℝ) :=
  rfl

@[simp, grind =]
theorem sieveDeviation_empty (n : ℕ) : sieveDeviation ∅ n = 0 := by
  simp [sieveDeviation_def]

theorem sieveDeviation_singleton_three_one : sieveDeviation {3} 1 = 1 / 3 := by
  norm_num [sieveDeviation_def, Finset.filter_singleton, chiMod4_three]

theorem sieveDeviation_singleton_three_three : sieveDeviation {3} 3 = -(2 / 3) := by
  norm_num [sieveDeviation_def, Finset.filter_singleton, chiMod4_three]

/-- Nonnegativity of `Nat.sieveRecipSum`. -/
theorem sieveRecipSum_nonneg (F : Finset ℕ) : 0 ≤ sieveRecipSum F :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Positivity of `Nat.sieveRecipSum` on nonempty sets of positive integers. -/
theorem sieveRecipSum_pos {F : Finset ℕ} (hF_ne : F.Nonempty) (hF_pos : ∀ q ∈ F, 0 < q) :
    0 < sieveRecipSum F := by
  rcases hF_ne with ⟨q, hq⟩
  have hq_pos : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hF_pos q hq))
  exact lt_of_lt_of_le hq_pos
    (Finset.single_le_sum (f := fun r : ℕ ↦ (r : ℝ)⁻¹) (fun _ _ ↦ by positivity) hq)

/-- Positivity of `Nat.sieveModulus` on sets of positive integers. -/
theorem sieveModulus_pos {F : Finset ℕ} (hF_pos : ∀ q ∈ F, 0 < q) : 0 < sieveModulus F :=
  Finset.prod_pos fun q hq ↦ hF_pos q hq

/-- Every element of `F` divides `Nat.sieveModulus F`. -/
theorem dvd_sieveModulus {F : Finset ℕ} {q : ℕ} (hq : q ∈ F) : q ∣ sieveModulus F :=
  Finset.dvd_prod_of_mem _ hq

/-- Periodicity of `Nat.sieveDeviation F` modulo `Nat.sieveModulus F`. -/
theorem sieveDeviation_eq_of_modEq (F : Finset ℕ) {m n : ℕ}
    (hmn : m ≡ n [MOD sieveModulus F]) : sieveDeviation F m = sieveDeviation F n := by
  classical
  have hcongr : ∀ q ∈ F, q ∣ m ↔ q ∣ n := fun q hq ↦
    (hmn.of_dvd (dvd_sieveModulus hq)).dvd_iff dvd_rfl
  rw [sieveDeviation_def, sieveDeviation_def, Finset.filter_congr hcongr]

/-- On a finite set of primes, `Nat.totient (Nat.sieveModulus F) = ∏ q ∈ F, (q - 1)`. -/
theorem totient_sieveModulus {F : Finset ℕ} (hF : ∀ q ∈ F, q.Prime) :
    (sieveModulus F).totient = ∏ q ∈ F, (q - 1) := by
  classical
  have htot : (∏ q ∈ F, q).totient = ∏ q ∈ F, q.totient := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp]
      have hp_pr : p.Prime := hF p (Finset.mem_insert_self p s)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        refine Nat.Coprime.prod_right fun q hq ↦ ?_
        have hq_pr : q.Prime := hF q (Finset.mem_insert_of_mem hq)
        exact hp_pr.coprime_iff_not_dvd.mpr fun hd ↦
          hp ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hd ▸ hq)
      rw [Nat.totient_mul hcop, ih fun q hq ↦ hF q (Finset.mem_insert_of_mem hq)]
  rw [sieveModulus_def, htot]
  refine Finset.prod_congr rfl fun q hq ↦ Nat.totient_prime (hF q hq)

/-! ### 2. First and Second Moment Counts Over `[1, Q]` -/

private lemma card_Icc_filter_dvd {Q d : ℕ} (hd0 : 0 < d) (hd : d ∣ Q) :
    ((Finset.Icc 1 Q).filter (d ∣ ·)).card = Q / d := by
  have him :
      (Finset.Icc 1 (Q / d)).image (d * ·) = (Finset.Icc 1 Q).filter (d ∣ ·) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨m, ⟨hm1, hmQ⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos hd0 hm1, ?_⟩, dvd_mul_right d m⟩
      calc d * m ≤ d * (Q / d) := Nat.mul_le_mul_left d hmQ
        _ = Q := Nat.mul_div_cancel' hd
    · rintro ⟨⟨hn1, hnQ⟩, ⟨m, rfl⟩⟩
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp at hn1
        · exact hm0
      have hmQ : m ≤ Q / d := by
        rw [Nat.le_div_iff_mul_le hd0]
        simpa [mul_comm] using hnQ
      exact ⟨m, ⟨hm1, hmQ⟩, rfl⟩
  rw [← him, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.mul_left_cancel hd0 h),
    Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_Icc_sieveDeviation_sq_le (F : Finset ℕ)
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) :
    ∑ n ∈ Finset.Icc 1 (sieveModulus F), sieveDeviation F n ^ 2 ≤
      (sieveModulus F : ℝ) * sieveRecipSum F := by
  classical
  let Q : ℕ := sieveModulus F
  let S : ℕ → ℝ := fun n ↦ ∑ q ∈ F with q ∣ n, chiMod4 q
  let μ : ℝ := ∑ q ∈ F, chiMod4 q / (q : ℝ)
  have hdev : ∀ n : ℕ, sieveDeviation F n = S n - μ := fun _ ↦ rfl
  have hS_ite : ∀ n : ℕ, S n = ∑ q ∈ F, if q ∣ n then chiMod4 q else 0 := fun n ↦ by
    dsimp [S]
    rw [Finset.sum_filter]
  have hcard_one : ∀ q ∈ F, (((Finset.Icc 1 Q).filter (q ∣ ·)).card : ℝ) = (Q : ℝ) / (q : ℝ) := by
    intro q hq
    have hq_pr : q.Prime := (hF_pr q hq).1
    have hd : q ∣ Q := dvd_sieveModulus hq
    rw [card_Icc_filter_dvd hq_pr.pos hd,
      Nat.cast_div hd (Nat.cast_ne_zero.mpr hq_pr.ne_zero)]
  have hcard_two : ∀ p ∈ F, ∀ q ∈ F, p ≠ q →
      (((Finset.Icc 1 Q).filter (fun n ↦ p ∣ n ∧ q ∣ n)).card : ℝ) =
        (Q : ℝ) / ((p : ℝ) * (q : ℝ)) := by
    intro p hp q hq hpq
    have hp_pr : p.Prime := (hF_pr p hp).1
    have hq_pr : q.Prime := (hF_pr q hq).1
    have hcop : p.Coprime q :=
      hp_pr.coprime_iff_not_dvd.mpr fun hd ↦
        hpq ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hd)
    have hfilt : (Finset.Icc 1 Q).filter (fun n ↦ p ∣ n ∧ q ∣ n) =
        (Finset.Icc 1 Q).filter (p * q ∣ ·) := by
      ext n
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨hp_dvd, hq_dvd⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd,
          fun h ↦ ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩⟩
    have hd : p * q ∣ Q := hcop.mul_dvd_of_dvd_of_dvd (dvd_sieveModulus hp) (dvd_sieveModulus hq)
    rw [hfilt, card_Icc_filter_dvd (Nat.mul_pos hp_pr.pos hq_pr.pos) hd,
      Nat.cast_div hd (Nat.cast_ne_zero.mpr (Nat.mul_pos hp_pr.pos hq_pr.pos).ne')]
    push_cast
    rfl
  have hsum_S : ∑ n ∈ Finset.Icc 1 Q, S n = (Q : ℝ) * μ := by
    calc ∑ n ∈ Finset.Icc 1 Q, S n
        = ∑ n ∈ Finset.Icc 1 Q, ∑ q ∈ F, (if q ∣ n then chiMod4 q else 0) := by
            refine Finset.sum_congr rfl fun n _ ↦ hS_ite n
      _ = ∑ q ∈ F, ∑ n ∈ Finset.Icc 1 Q, (if q ∣ n then chiMod4 q else 0) := Finset.sum_comm
      _ = ∑ q ∈ F, (((Finset.Icc 1 Q).filter (q ∣ ·)).card : ℝ) * chiMod4 q := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ q ∈ F, ((Q : ℝ) / (q : ℝ)) * chiMod4 q := by
            refine Finset.sum_congr rfl fun q hq ↦ by rw [hcard_one q hq]
      _ = (Q : ℝ) * μ := by
            dsimp [μ]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            ring
  let offDiagS : ℝ :=
    ∑ p ∈ F, ∑ q ∈ F.erase p, chiMod4 p * chiMod4 q / ((p : ℝ) * (q : ℝ))
  have hsum_S_sq : ∑ n ∈ Finset.Icc 1 Q, S n ^ 2 =
      (Q : ℝ) * (∑ q ∈ F, (q : ℝ)⁻¹ + offDiagS) := by
    calc ∑ n ∈ Finset.Icc 1 Q, S n ^ 2
        = ∑ n ∈ Finset.Icc 1 Q, (∑ p ∈ F, (if p ∣ n then chiMod4 p else 0)) *
            (∑ q ∈ F, (if q ∣ n then chiMod4 q else 0)) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [hS_ite n, sq]
      _ = ∑ n ∈ Finset.Icc 1 Q, ∑ p ∈ F, ∑ q ∈ F,
            (if p ∣ n ∧ q ∣ n then chiMod4 p * chiMod4 q else 0) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq]
      _ = ∑ p ∈ F, ∑ q ∈ F, ∑ n ∈ Finset.Icc 1 Q,
            (if p ∣ n ∧ q ∣ n then chiMod4 p * chiMod4 q else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      _ = ∑ p ∈ F, ∑ q ∈ F,
            (((Finset.Icc 1 Q).filter (fun n ↦ p ∣ n ∧ q ∣ n)).card : ℝ) *
              (chiMod4 p * chiMod4 q) := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ F, ((((Finset.Icc 1 Q).filter (fun n ↦ p ∣ n ∧ p ∣ n)).card : ℝ) *
              (chiMod4 p * chiMod4 p) +
            ∑ q ∈ F.erase p, (((Finset.Icc 1 Q).filter (fun n ↦ p ∣ n ∧ q ∣ n)).card : ℝ) *
              (chiMod4 p * chiMod4 q)) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [← Finset.add_sum_erase F _ hp]
      _ = ∑ p ∈ F, ((Q : ℝ) * (p : ℝ)⁻¹ +
            ∑ q ∈ F.erase p, (Q : ℝ) * (chiMod4 p * chiMod4 q / ((p : ℝ) * (q : ℝ)))) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            congr 1
            · have hdiag : (Finset.Icc 1 Q).filter (fun n ↦ p ∣ n ∧ p ∣ n) =
                  (Finset.Icc 1 Q).filter (p ∣ ·) := by
                ext n; simp [and_self]
              rw [hdiag, hcard_one p hp, ← sq, chiMod4_sq_eq_one_of_odd (hF_pr p hp).2]
              ring
            · refine Finset.sum_congr rfl fun q hq ↦ ?_
              have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
              rw [hcard_two p hp q (Finset.mem_of_mem_erase hq) hpq]
              ring
      _ = (Q : ℝ) * (∑ q ∈ F, (q : ℝ)⁻¹ + offDiagS) := by
            rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
            congr 1
            dsimp [offDiagS]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
  have hμ_sq : μ ^ 2 = ∑ q ∈ F, (q : ℝ)⁻¹ ^ 2 + offDiagS := by
    calc μ ^ 2
        = (∑ p ∈ F, chiMod4 p / (p : ℝ)) * (∑ q ∈ F, chiMod4 q / (q : ℝ)) := by
            dsimp [μ]; rw [sq]
      _ = ∑ p ∈ F, ∑ q ∈ F, chiMod4 p * chiMod4 q / ((p : ℝ) * (q : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ p ∈ F, (chiMod4 p * chiMod4 p / ((p : ℝ) * (p : ℝ)) +
            ∑ q ∈ F.erase p, chiMod4 p * chiMod4 q / ((p : ℝ) * (q : ℝ))) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [← Finset.add_sum_erase F _ hp]
      _ = ∑ p ∈ F, (p : ℝ)⁻¹ ^ 2 + offDiagS := by
            rw [Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [← sq, chiMod4_sq_eq_one_of_odd (hF_pr p hp).2]
            ring
  have hcard_Icc : ((Finset.Icc 1 Q).card : ℝ) = Q := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hlin :
      (∑ n ∈ Finset.Icc 1 Q, S n ^ 2) - 2 * μ * ((Q : ℝ) * μ) + (Q : ℝ) * μ ^ 2 =
        (∑ n ∈ Finset.Icc 1 Q, S n ^ 2) - (Q : ℝ) * μ ^ 2 := by
    ring
  calc ∑ n ∈ Finset.Icc 1 Q, sieveDeviation F n ^ 2
      = ∑ n ∈ Finset.Icc 1 Q, (S n ^ 2 - 2 * μ * S n + μ ^ 2) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hdev n]; ring
    _ = ∑ n ∈ Finset.Icc 1 Q, S n ^ 2 - 2 * μ * ∑ n ∈ Finset.Icc 1 Q, S n +
          ((Finset.Icc 1 Q).card : ℝ) * μ ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
    _ = ∑ n ∈ Finset.Icc 1 Q, S n ^ 2 - (Q : ℝ) * μ ^ 2 := by
          rw [hsum_S, hcard_Icc, hlin]
    _ = (Q : ℝ) * (∑ q ∈ F, ((q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2)) := by
          rw [hsum_S_sq, hμ_sq, Finset.sum_sub_distrib]
          ring
    _ ≤ (Q : ℝ) * sieveRecipSum F := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [sieveRecipSum_def]
          refine Finset.sum_le_sum fun q _ ↦ sub_le_self _ (sq_nonneg _)

/-- **Local sieve integer bound**: for a nonempty finite set $\mathcal{F}$ of odd primes,
$|\{1 \le n \le Q : T(n) \ge H / 2\}| \le 4 Q / H$. -/
theorem sieve_integer_bound (F : Finset ℕ) (hF_ne : F.Nonempty)
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) :
    (((Finset.Icc 1 (sieveModulus F)).filter
        (fun n ↦ sieveRecipSum F / 2 ≤ sieveDeviation F n)).card : ℝ) ≤
      4 * (sieveModulus F : ℝ) / sieveRecipSum F := by
  have hH_pos : 0 < sieveRecipSum F := sieveRecipSum_pos hF_ne fun q hq ↦ (hF_pr q hq).1.pos
  let S : Finset ℕ := (Finset.Icc 1 (sieveModulus F)).filter
    (fun n ↦ sieveRecipSum F / 2 ≤ sieveDeviation F n)
  have hmarkov : (S.card : ℝ) * (sieveRecipSum F / 2) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 (sieveModulus F), sieveDeviation F n ^ 2 := by
    calc (S.card : ℝ) * (sieveRecipSum F / 2) ^ 2
        = ∑ _ ∈ S, (sieveRecipSum F / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, sieveDeviation F n ^ 2 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_ge : sieveRecipSum F / 2 ≤ sieveDeviation F n := (Finset.mem_filter.mp hn).2
          exact pow_le_pow_left₀ (by positivity) hn_ge 2
      _ ≤ ∑ n ∈ Finset.Icc 1 (sieveModulus F), sieveDeviation F n ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hsq : (S.card : ℝ) * (sieveRecipSum F / 2) ^ 2 ≤
      (sieveModulus F : ℝ) * sieveRecipSum F :=
    hmarkov.trans (sum_Icc_sieveDeviation_sq_le F hF_pr)
  rw [le_div_iff₀ hH_pos]
  nlinarith [sq_nonneg (sieveRecipSum F)]

/-! ### 3. Counting Coprime Solutions Modulo `q` and CRT Factorization -/

private def zmodCongr {m n : ℕ} (h : m = n) : ZMod m ≃+* ZMod n where
  toFun := ZMod.castHom h.symm.dvd (ZMod n)
  invFun := ZMod.castHom h.dvd (ZMod m)
  left_inv x := by subst h; simp
  right_inv y := by subst h; simp
  map_mul' := map_mul _
  map_add' := map_add _

private lemma card_zmod_sq_eq_neg_one {q : ℕ} [NeZero q] (hq : q.Prime) (hq_odd : Odd q) :
    (((Finset.univ : Finset (ZMod q)).filter (fun t : ZMod q ↦ t ^ 2 = -1)).card : ℝ) =
      1 + chiMod4 q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_mod2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  have h2_ne0 : ((2 : ℕ) : ZMod q) ≠ 0 := by
    intro h
    have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    have := hq.two_le
    omega
  have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · rw [chiMod4_eq_one_of_mod_four_eq_one h1]
    have hsq : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    rcases hsq with ⟨a, ha⟩
    have ha_sq : a ^ 2 = -1 := by rw [pow_two, ← ha]
    have ha_ne0 : a ≠ 0 := by
      intro h0
      rw [h0, sq, mul_zero] at ha_sq
      have : (1 : ZMod q) = 0 := by
        calc (1 : ZMod q) = -(-1) := by ring
          _ = -(0 : ZMod q) := by rw [← ha_sq]
          _ = 0 := neg_zero
      exact one_ne_zero this
    have ha_ne_neg : a ≠ -a := by
      intro h
      have h2a : ((2 : ℕ) : ZMod q) * a = 0 := by
        calc ((2 : ℕ) : ZMod q) * a = ((1 + 1 : ℕ) : ZMod q) * a := by norm_num
          _ = a + a := by push_cast; ring
          _ = a + (-a) := by nth_rw 2 [h]
          _ = 0 := add_neg_cancel a
      rcases eq_zero_or_eq_zero_of_mul_eq_zero h2a with h2 | ha0
      · exact h2_ne0 h2
      · exact ha_ne0 ha0
    have hfilt :
        (Finset.univ : Finset (ZMod q)).filter (fun t : ZMod q ↦ t ^ 2 = -1) = {a, -a} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro ht
        have hfac : (t - a) * (t + a) = 0 := by
          calc (t - a) * (t + a) = t ^ 2 - a ^ 2 := by ring
            _ = (-1) - (-1) := by rw [ht, ha_sq]
            _ = 0 := sub_self _
        rcases eq_zero_or_eq_zero_of_mul_eq_zero hfac with hta | hta
        · exact Or.inl (sub_eq_zero.mp hta)
        · exact Or.inr (eq_neg_of_add_eq_zero_left hta)
      · rintro (rfl | rfl)
        · exact ha_sq
        · rw [neg_sq, ha_sq]
    rw [hfilt, Finset.card_pair ha_ne_neg]
    norm_num
  · rw [chiMod4_eq_neg_one_of_mod_four_eq_three h3]
    have hnosq : ¬ IsSquare (-1 : ZMod q) := by
      rw [ZMod.exists_sq_eq_neg_one_iff]
      omega
    have hfilt :
        (Finset.univ : Finset (ZMod q)).filter (fun t : ZMod q ↦ t ^ 2 = -1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t _ ht
      exact hnosq ⟨t, by simpa [pow_two] using ht.symm⟩
    rw [hfilt]
    norm_num

private lemma card_units_zmod_sq_add_sq_eq_zero {q : ℕ} [NeZero q]
    (hq : q.Prime) (hq_odd : Odd q) :
    (((Finset.univ : Finset ((ZMod q)ˣ × (ZMod q)ˣ)).filter
        (fun uv ↦ (uv.1 : ZMod q) ^ 2 + (uv.2 : ZMod q) ^ 2 = 0)).card : ℝ) =
      ((q - 1 : ℕ) : ℝ) * (1 + chiMod4 q) := by
  have : Fact q.Prime := ⟨hq⟩
  let e : (ZMod q)ˣ × (ZMod q)ˣ ≃ (ZMod q)ˣ × (ZMod q)ˣ :=
    { toFun := fun uv ↦ (uv.1 * uv.2⁻¹, uv.2)
      invFun := fun tv ↦ (tv.1 * tv.2, tv.2)
      left_inv := fun uv ↦ by simp [mul_assoc]
      right_inv := fun tv ↦ by simp [mul_assoc] }
  let S₁ : Finset ((ZMod q)ˣ × (ZMod q)ˣ) :=
    (Finset.univ : Finset ((ZMod q)ˣ × (ZMod q)ˣ)).filter
      (fun uv ↦ (uv.1 : ZMod q) ^ 2 + (uv.2 : ZMod q) ^ 2 = 0)
  let S₂ : Finset ((ZMod q)ˣ × (ZMod q)ˣ) :=
    ((Finset.univ : Finset (ZMod q)ˣ).filter (fun t : (ZMod q)ˣ ↦ (t : ZMod q) ^ 2 = -1)) ×ˢ
      (Finset.univ : Finset (ZMod q)ˣ)
  have hbij : S₁.card = S₂.card := by
    refine Finset.card_bij (fun uv _ ↦ e uv) ?_ ?_ ?_
    · intro uv huv
      have huv0 : (uv.1 : ZMod q) ^ 2 + (uv.2 : ZMod q) ^ 2 = 0 :=
        (Finset.mem_filter.mp huv).2
      dsimp [S₂]
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_univ _⟩
      have hv_ne : (uv.2 : ZMod q) ≠ 0 := uv.2.ne_zero
      change ((uv.1 * uv.2⁻¹ : (ZMod q)ˣ) : ZMod q) ^ 2 = -1
      rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_pow, inv_pow,
        eq_neg_iff_add_eq_zero.mpr huv0]
      field_simp [hv_ne]
    · intro u₁ _ u₂ _ h
      exact e.injective h
    · intro tv htv
      dsimp [S₂] at htv
      rcases Finset.mem_product.mp htv with ⟨ht, _⟩
      have ht0 : (tv.1 : ZMod q) ^ 2 = -1 := (Finset.mem_filter.mp ht).2
      refine ⟨e.symm tv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply tv⟩
      change ((tv.1 * tv.2 : (ZMod q)ˣ) : ZMod q) ^ 2 + (tv.2 : ZMod q) ^ 2 = 0
      rw [Units.val_mul]
      calc ((tv.1 : ZMod q) * (tv.2 : ZMod q)) ^ 2 + (tv.2 : ZMod q) ^ 2
          = ((tv.1 : ZMod q) ^ 2 + 1) * (tv.2 : ZMod q) ^ 2 := by ring
        _ = (-1 + 1) * (tv.2 : ZMod q) ^ 2 := by rw [ht0]
        _ = 0 := by ring
  have ht_card :
      ((Finset.univ : Finset (ZMod q)ˣ).filter (fun t : (ZMod q)ˣ ↦ (t : ZMod q) ^ 2 = -1)).card =
        ((Finset.univ : Finset (ZMod q)).filter (fun t : ZMod q ↦ t ^ 2 = -1)).card := by
    refine Finset.card_bij (fun t _ ↦ (t : ZMod q)) ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
    · intro t₁ _ t₂ _ h
      exact Units.ext h
    · intro x hx
      have hx_sq : x ^ 2 = -1 := (Finset.mem_filter.mp hx).2
      have hmul : x * (-x) = 1 := by rw [mul_neg, ← sq, hx_sq, neg_neg]
      have hunit : IsUnit x :=
        ⟨⟨x, -x, hmul, by rw [mul_comm, hmul]⟩, rfl⟩
      rcases hunit with ⟨u, rfl⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_sq⟩, rfl⟩
  have hS2 : (S₂.card : ℝ) = ((q - 1 : ℕ) : ℝ) * (1 + chiMod4 q) := by
    dsimp [S₂]
    rw [Finset.card_product, Finset.card_univ, ZMod.card_units_eq_totient,
      Nat.totient_prime hq, ht_card]
    push_cast
    rw [card_zmod_sq_eq_neg_one hq hq_odd, mul_comm]
  rw [hbij, hS2]

private lemma card_units_sieveModulus_dvd_single {F : Finset ℕ} [NeZero (sieveModulus F)]
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) {q : ℕ} (hq : q ∈ F) :
    (((Finset.univ : Finset ((ZMod (sieveModulus F))ˣ × (ZMod (sieveModulus F))ˣ)).filter
        (fun uv ↦ ((uv.1 : ZMod (sieveModulus F)).val ^ 2 +
          (uv.2 : ZMod (sieveModulus F)).val ^ 2) % q = 0)).card : ℝ) /
      ((sieveModulus F).totient : ℝ) ^ 2 = (1 + chiMod4 q) / ((q : ℝ) - 1) := by
  let Q : ℕ := sieveModulus F
  let Q' : ℕ := sieveModulus (F.erase q)
  have hq_pr : q.Prime := (hF_pr q hq).1
  have hq_odd : Odd q := (hF_pr q hq).2
  have : NeZero Q' := ⟨(sieveModulus_pos fun r hr ↦
    (hF_pr r (Finset.mem_of_mem_erase hr)).1.pos).ne'⟩
  have : NeZero q := ⟨hq_pr.ne_zero⟩
  have hQ_eq : Q = q * Q' := (Finset.mul_prod_erase F id hq).symm
  have hcop : q.Coprime Q' := by
    refine Nat.Coprime.prod_right fun r hr ↦ ?_
    have hr_pr : r.Prime := (hF_pr r (Finset.mem_of_mem_erase hr)).1
    have hne : r ≠ q := Finset.ne_of_mem_erase hr
    exact hq_pr.coprime_iff_not_dvd.mpr fun hd ↦
      hne ((Nat.prime_dvd_prime_iff_eq hq_pr hr_pr).mp hd).symm
  let f : ZMod Q ≃+* ZMod q × ZMod Q' := (zmodCongr hQ_eq).trans (ZMod.chineseRemainder hcop)
  let e₁ : (ZMod Q)ˣ ≃* (ZMod q)ˣ × (ZMod Q')ˣ :=
    (Units.mapEquiv f.toMulEquiv).trans MulEquiv.prodUnits
  let e : (ZMod Q)ˣ × (ZMod Q)ˣ ≃ ((ZMod q)ˣ × (ZMod q)ˣ) × ((ZMod Q')ˣ × (ZMod Q')ˣ) :=
    { toFun := fun uv ↦ (((e₁ uv.1).1, (e₁ uv.2).1), ((e₁ uv.1).2, (e₁ uv.2).2))
      invFun := fun p ↦ (e₁.symm (p.1.1, p.2.1), e₁.symm (p.1.2, p.2.2))
      left_inv := fun uv ↦ by simp
      right_inv := fun p ↦ by simp }
  have hcast_eq : ∀ u : (ZMod Q)ˣ, ((e₁ u).1 : ZMod q) = ((u : ZMod Q).val : ZMod q) := by
    intro u
    have hval_eq : ((e₁ u).1 : ZMod q) = (f (u : ZMod Q)).1 := rfl
    rw [hval_eq]
    conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod Q), map_natCast]
    rfl
  have hcond : ∀ uv : (ZMod Q)ˣ × (ZMod Q)ˣ,
      ((uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2) % q = 0 ↔
        ((e uv).1.1 : ZMod q) ^ 2 + ((e uv).1.2 : ZMod q) ^ 2 = 0 := by
    intro uv
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    push_cast
    change ((uv.1 : ZMod Q).val : ZMod q) ^ 2 + ((uv.2 : ZMod Q).val : ZMod q) ^ 2 = 0 ↔
      ((e₁ uv.1).1 : ZMod q) ^ 2 + ((e₁ uv.2).1 : ZMod q) ^ 2 = 0
    rw [hcast_eq uv.1, hcast_eq uv.2]
  let Sq : Finset ((ZMod q)ˣ × (ZMod q)ˣ) :=
    (Finset.univ : Finset ((ZMod q)ˣ × (ZMod q)ˣ)).filter
      (fun uv ↦ (uv.1 : ZMod q) ^ 2 + (uv.2 : ZMod q) ^ 2 = 0)
  have hbij :
      ((Finset.univ : Finset ((ZMod Q)ˣ × (ZMod Q)ˣ)).filter
        (fun uv ↦ ((uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2) % q = 0)).card =
        (Sq ×ˢ (Finset.univ : Finset ((ZMod Q')ˣ × (ZMod Q')ˣ))).card := by
    refine Finset.card_bij (fun uv _ ↦ e uv) ?_ ?_ ?_
    · intro uv huv
      have h0 : ((uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2) % q = 0 :=
        (Finset.mem_filter.mp huv).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond uv).mp h0⟩,
        Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact e.injective h
    · intro x hx
      rcases Finset.mem_product.mp hx with ⟨hx1, _⟩
      have hx0 : (x.1.1 : ZMod q) ^ 2 + (x.1.2 : ZMod q) ^ 2 = 0 := (Finset.mem_filter.mp hx1).2
      refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond (e.symm x)).mpr ?_⟩,
        e.apply_symm_apply x⟩
      simpa [e.apply_symm_apply] using hx0
  have hcard_prod :
      ((Sq ×ˢ (Finset.univ : Finset ((ZMod Q')ˣ × (ZMod Q')ˣ))).card : ℝ) =
        (Sq.card : ℝ) * (Q'.totient : ℝ) ^ 2 := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient, ← sq]
    push_cast
    rfl
  have hQ_tot : (Q.totient : ℝ) = ((q - 1 : ℕ) : ℝ) * (Q'.totient : ℝ) := by
    rw [hQ_eq, Nat.totient_mul hcop, Nat.totient_prime hq_pr]
    push_cast
    rfl
  have hQ'_pos : (0 : ℝ) < Q'.totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos Q'))
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast hq_pr.one_lt
  have hqm1_eq : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq_pr.one_le, Nat.cast_one]
  rw [hbij, hcard_prod, card_units_zmod_sq_add_sq_eq_zero hq_pr hq_odd, hQ_tot, hqm1_eq]
  field_simp [hQ'_pos.ne', (by linarith : (q : ℝ) - 1 ≠ 0)]

private lemma card_units_sieveModulus_dvd_pair {F : Finset ℕ} [NeZero (sieveModulus F)]
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) {p q : ℕ} (hp : p ∈ F) (hq : q ∈ F) (hpq : p ≠ q) :
    (((Finset.univ : Finset ((ZMod (sieveModulus F))ˣ × (ZMod (sieveModulus F))ˣ)).filter
        (fun uv ↦ ((uv.1 : ZMod (sieveModulus F)).val ^ 2 +
            (uv.2 : ZMod (sieveModulus F)).val ^ 2) % p = 0 ∧
          ((uv.1 : ZMod (sieveModulus F)).val ^ 2 +
            (uv.2 : ZMod (sieveModulus F)).val ^ 2) % q = 0)).card : ℝ) /
      ((sieveModulus F).totient : ℝ) ^ 2 =
        ((1 + chiMod4 p) * (1 + chiMod4 q)) / (((p : ℝ) - 1) * ((q : ℝ) - 1)) := by
  let Q : ℕ := sieveModulus F
  let Q' : ℕ := sieveModulus ((F.erase p).erase q)
  have hp_pr : p.Prime := (hF_pr p hp).1
  have hp_odd : Odd p := (hF_pr p hp).2
  have hq_pr : q.Prime := (hF_pr q hq).1
  have hq_odd : Odd q := (hF_pr q hq).2
  have : NeZero Q' := ⟨(sieveModulus_pos fun r hr ↦
    (hF_pr r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).1.pos).ne'⟩
  have : NeZero p := ⟨hp_pr.ne_zero⟩
  have : NeZero q := ⟨hq_pr.ne_zero⟩
  have : NeZero (p * q) := ⟨(Nat.mul_pos hp_pr.pos hq_pr.pos).ne'⟩
  have hq_in : q ∈ F.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hQ_eq : Q = (p * q) * Q' := by
    have h1 : Q = p * sieveModulus (F.erase p) := (Finset.mul_prod_erase F id hp).symm
    have h2 : sieveModulus (F.erase p) = q * Q' := (Finset.mul_prod_erase (F.erase p) id hq_in).symm
    rw [h1, h2, mul_assoc]
  have hcop_pq : p.Coprime q :=
    hp_pr.coprime_iff_not_dvd.mpr fun hd ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hd)
  have hcop_pQ' : p.Coprime Q' := by
    refine Nat.Coprime.prod_right fun r hr ↦ ?_
    have hr_mem := Finset.mem_of_mem_erase hr
    have hr_pr : r.Prime := (hF_pr r (Finset.mem_of_mem_erase hr_mem)).1
    have hne : r ≠ p := Finset.ne_of_mem_erase hr_mem
    exact hp_pr.coprime_iff_not_dvd.mpr fun hd ↦
      hne ((Nat.prime_dvd_prime_iff_eq hp_pr hr_pr).mp hd).symm
  have hcop_qQ' : q.Coprime Q' := by
    refine Nat.Coprime.prod_right fun r hr ↦ ?_
    have hr_pr : r.Prime := (hF_pr r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))).1
    have hne : r ≠ q := Finset.ne_of_mem_erase hr
    exact hq_pr.coprime_iff_not_dvd.mpr fun hd ↦
      hne ((Nat.prime_dvd_prime_iff_eq hq_pr hr_pr).mp hd).symm
  have hcop_pq_Q' : (p * q).Coprime Q' := hcop_pQ'.mul_left hcop_qQ'
  let f_pq : ZMod (p * q) ≃+* ZMod p × ZMod q := ZMod.chineseRemainder hcop_pq
  let f : ZMod Q ≃+* (ZMod p × ZMod q) × ZMod Q' :=
    (zmodCongr hQ_eq).trans
      ((ZMod.chineseRemainder hcop_pq_Q').trans (f_pq.prodCongr (RingEquiv.refl _)))
  let e_pq : (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
    (Units.mapEquiv f_pq.toMulEquiv).trans MulEquiv.prodUnits
  let e₁ : (ZMod Q)ˣ ≃* ((ZMod p)ˣ × (ZMod q)ˣ) × (ZMod Q')ˣ :=
    (Units.mapEquiv ((zmodCongr hQ_eq).trans (ZMod.chineseRemainder hcop_pq_Q')).toMulEquiv).trans
      (MulEquiv.prodUnits.trans (e_pq.prodCongr (MulEquiv.refl _)))
  let e : (ZMod Q)ˣ × (ZMod Q)ˣ ≃
      (((ZMod p)ˣ × (ZMod p)ˣ) × ((ZMod q)ˣ × (ZMod q)ˣ)) × ((ZMod Q')ˣ × (ZMod Q')ˣ) :=
    { toFun := fun uv ↦
        ((((e₁ uv.1).1.1, (e₁ uv.2).1.1), ((e₁ uv.1).1.2, (e₁ uv.2).1.2)),
          ((e₁ uv.1).2, (e₁ uv.2).2))
      invFun := fun x ↦
        (e₁.symm ((x.1.1.1, x.1.2.1), x.2.1), e₁.symm ((x.1.1.2, x.1.2.2), x.2.2))
      left_inv := fun uv ↦ by simp
      right_inv := fun x ↦ by simp }
  have hcast_p : ∀ u : (ZMod Q)ˣ, ((e₁ u).1.1 : ZMod p) = ((u : ZMod Q).val : ZMod p) := by
    intro u
    have hval_eq : ((e₁ u).1.1 : ZMod p) = (f (u : ZMod Q)).1.1 := rfl
    rw [hval_eq]
    conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod Q), map_natCast]
    rfl
  have hcast_q : ∀ u : (ZMod Q)ˣ, ((e₁ u).1.2 : ZMod q) = ((u : ZMod Q).val : ZMod q) := by
    intro u
    have hval_eq : ((e₁ u).1.2 : ZMod q) = (f (u : ZMod Q)).1.2 := rfl
    rw [hval_eq]
    conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod Q), map_natCast]
    rfl
  have hcond : ∀ uv : (ZMod Q)ˣ × (ZMod Q)ˣ,
      (((uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2) % p = 0 ∧
        ((uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2) % q = 0) ↔
        (((e uv).1.1.1 : ZMod p) ^ 2 + ((e uv).1.1.2 : ZMod p) ^ 2 = 0 ∧
          ((e uv).1.2.1 : ZMod q) ^ 2 + ((e uv).1.2.2 : ZMod q) ^ 2 = 0) := by
    intro uv
    rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero,
      ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    push_cast
    change (((uv.1 : ZMod Q).val : ZMod p) ^ 2 + ((uv.2 : ZMod Q).val : ZMod p) ^ 2 = 0 ∧
        ((uv.1 : ZMod Q).val : ZMod q) ^ 2 + ((uv.2 : ZMod Q).val : ZMod q) ^ 2 = 0) ↔
      (((e₁ uv.1).1.1 : ZMod p) ^ 2 + ((e₁ uv.2).1.1 : ZMod p) ^ 2 = 0 ∧
        ((e₁ uv.1).1.2 : ZMod q) ^ 2 + ((e₁ uv.2).1.2 : ZMod q) ^ 2 = 0)
    rw [hcast_p uv.1, hcast_p uv.2, hcast_q uv.1, hcast_q uv.2]
  let Sp : Finset ((ZMod p)ˣ × (ZMod p)ˣ) :=
    (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).filter
      (fun uv ↦ (uv.1 : ZMod p) ^ 2 + (uv.2 : ZMod p) ^ 2 = 0)
  let Sq : Finset ((ZMod q)ˣ × (ZMod q)ˣ) :=
    (Finset.univ : Finset ((ZMod q)ˣ × (ZMod q)ˣ)).filter
      (fun uv ↦ (uv.1 : ZMod q) ^ 2 + (uv.2 : ZMod q) ^ 2 = 0)
  have hbij :
      ((Finset.univ : Finset ((ZMod Q)ˣ × (ZMod Q)ˣ)).filter
        (fun uv ↦ ((uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2) % p = 0 ∧
          ((uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2) % q = 0)).card =
        ((Sp ×ˢ Sq) ×ˢ (Finset.univ : Finset ((ZMod Q')ˣ × (ZMod Q')ˣ))).card := by
    refine Finset.card_bij (fun uv _ ↦ e uv) ?_ ?_ ?_
    · intro uv huv
      have h0 := (Finset.mem_filter.mp huv).2
      have h1 := (hcond uv).mp h0
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩⟩, Finset.mem_univ _⟩
    · intro u₁ _ u₂ _ h
      exact e.injective h
    · intro x hx
      rcases Finset.mem_product.mp hx with ⟨hx12, _⟩
      rcases Finset.mem_product.mp hx12 with ⟨hx1, hx2⟩
      have h0p : (x.1.1.1 : ZMod p) ^ 2 + (x.1.1.2 : ZMod p) ^ 2 = 0 :=
        (Finset.mem_filter.mp hx1).2
      have h0q : (x.1.2.1 : ZMod q) ^ 2 + (x.1.2.2 : ZMod q) ^ 2 = 0 :=
        (Finset.mem_filter.mp hx2).2
      refine ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond (e.symm x)).mpr ?_⟩,
        e.apply_symm_apply x⟩
      simpa [e.apply_symm_apply] using And.intro h0p h0q
  have hcard_prod :
      (((Sp ×ˢ Sq) ×ˢ (Finset.univ : Finset ((ZMod Q')ˣ × (ZMod Q')ˣ))).card : ℝ) =
        (Sp.card : ℝ) * (Sq.card : ℝ) * (Q'.totient : ℝ) ^ 2 := by
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      ZMod.card_units_eq_totient, ← sq]
    push_cast
    rfl
  have hQ_tot : (Q.totient : ℝ) =
      ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) * (Q'.totient : ℝ) := by
    rw [hQ_eq, Nat.totient_mul hcop_pq_Q', Nat.totient_mul hcop_pq,
      Nat.totient_prime hp_pr, Nat.totient_prime hq_pr]
    push_cast
    rfl
  have hQ'_pos : (0 : ℝ) < Q'.totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos Q'))
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp_pr.one_lt
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast hq_pr.one_lt
  have hpm1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp_pr.one_le, Nat.cast_one]
  have hqm1_eq : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq_pr.one_le, Nat.cast_one]
  rw [hbij, hcard_prod, card_units_zmod_sq_add_sq_eq_zero hp_pr hp_odd,
    card_units_zmod_sq_add_sq_eq_zero hq_pr hq_odd, hQ_tot, hpm1_eq, hqm1_eq]
  field_simp [hQ'_pos.ne', (by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (q : ℝ) - 1 ≠ 0)]

/-! ### 4. Variance on Unit Pairs and Proof of `Nat.sieve_unit_bound` -/

private lemma card_filter_uv_eq_units (F : Finset ℕ) [NeZero (sieveModulus F)]
    (hF_ne : F.Nonempty) (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) :
    ((Finset.Icc 1 (sieveModulus F) ×ˢ Finset.Icc 1 (sieveModulus F)).filter
        (fun uv ↦ Nat.Coprime (uv.1 * uv.2) (sieveModulus F) ∧
          sieveDeviation F (uv.1 ^ 2 + uv.2 ^ 2) < sieveRecipSum F / 2)).card =
      ((Finset.univ : Finset ((ZMod (sieveModulus F))ˣ × (ZMod (sieveModulus F))ˣ)).filter
        (fun uv ↦ sieveDeviation F ((uv.1 : ZMod (sieveModulus F)).val ^ 2 +
          (uv.2 : ZMod (sieveModulus F)).val ^ 2) < sieveRecipSum F / 2)).card := by
  let Q : ℕ := sieveModulus F
  have hQ_gt1 : 1 < Q := by
    rcases hF_ne with ⟨q₀, hq₀⟩
    have hq0_gt1 : 1 < q₀ := (hF_pr q₀ hq₀).1.one_lt
    have hdvd : q₀ ∣ Q := dvd_sieveModulus hq₀
    exact lt_of_lt_of_le hq0_gt1
      (Nat.le_of_dvd (sieveModulus_pos fun r hr ↦ (hF_pr r hr).1.pos) hdvd)
  have : Fact (1 < Q) := ⟨hQ_gt1⟩
  have hQ_nontriv : Nontrivial (ZMod Q) := ZMod.nontrivial_iff.mpr (by omega)
  have hval_ge1 : ∀ u : (ZMod Q)ˣ, 1 ≤ (u : ZMod Q).val := by
    intro u
    by_contra! h0
    have hval0 : (u : ZMod Q).val = 0 := by omega
    have hu0 : (u : ZMod Q) = 0 := by
      simpa [hval0] using (ZMod.natCast_zmod_val (u : ZMod Q)).symm
    exact absurd hu0 (@Units.ne_zero _ _ hQ_nontriv u)
  have hval_lt : ∀ u : (ZMod Q)ˣ, (u : ZMod Q).val < Q := fun u ↦ ZMod.val_lt _
  have hval_cop : ∀ u : (ZMod Q)ˣ, ((u : ZMod Q).val).Coprime Q := by
    intro u
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u.isUnit
  refine Finset.card_bij
    (fun uv h ↦
      (((ZMod.isUnit_iff_coprime uv.1 Q).mpr
          (Nat.coprime_mul_iff_left.mp (Finset.mem_filter.mp h).2.1).1).unit,
       ((ZMod.isUnit_iff_coprime uv.2 Q).mpr
          (Nat.coprime_mul_iff_left.mp (Finset.mem_filter.mp h).2.1).2).unit)) ?_ ?_ ?_
  · intro uv huv
    have huv_I : uv ∈ Finset.Icc 1 Q ×ˢ Finset.Icc 1 Q := (Finset.mem_filter.mp huv).1
    have hu_I : 1 ≤ uv.1 ∧ uv.1 ≤ Q := Finset.mem_Icc.mp (Finset.mem_product.mp huv_I).1
    have hv_I : 1 ≤ uv.2 ∧ uv.2 ≤ Q := Finset.mem_Icc.mp (Finset.mem_product.mp huv_I).2
    have hcop_uv : Nat.Coprime (uv.1 * uv.2) Q := (Finset.mem_filter.mp huv).2.1
    have hcop_u : uv.1.Coprime Q := (Nat.coprime_mul_iff_left.mp hcop_uv).1
    have hcop_v : uv.2.Coprime Q := (Nat.coprime_mul_iff_left.mp hcop_uv).2
    have hu_lt : uv.1 < Q := lt_of_le_of_ne hu_I.2 fun heq ↦ by
      rw [heq, Nat.coprime_self] at hcop_u; omega
    have hv_lt : uv.2 < Q := lt_of_le_of_ne hv_I.2 fun heq ↦ by
      rw [heq, Nat.coprime_self] at hcop_v; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hv1 : ((uv.1 : ZMod Q)).val = uv.1 := ZMod.val_natCast_of_lt hu_lt
    have hv2 : ((uv.2 : ZMod Q)).val = uv.2 := ZMod.val_natCast_of_lt hv_lt
    simpa [hv1, hv2] using (Finset.mem_filter.mp huv).2.2
  · intro u₁ hu₁ u₂ hu₂ h
    have huv₁ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₁).1).1
    have huv₂ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₁).1).2
    have hvw₁ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₂).1).1
    have hvw₂ := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hu₂).1).2
    have hc₁ := Nat.coprime_mul_iff_left.mp (Finset.mem_filter.mp hu₁).2.1
    have hc₂ := Nat.coprime_mul_iff_left.mp (Finset.mem_filter.mp hu₂).2.1
    have hlt₁ : u₁.1 < Q := lt_of_le_of_ne huv₁.2 fun heq ↦ by
      rw [heq, Nat.coprime_self] at hc₁; omega
    have hlt₂ : u₁.2 < Q := lt_of_le_of_ne huv₂.2 fun heq ↦ by
      rw [heq, Nat.coprime_self] at hc₁; omega
    have hlt₃ : u₂.1 < Q := lt_of_le_of_ne hvw₁.2 fun heq ↦ by
      rw [heq, Nat.coprime_self] at hc₂; omega
    have hlt₄ : u₂.2 < Q := lt_of_le_of_ne hvw₂.2 fun heq ↦ by
      rw [heq, Nat.coprime_self] at hc₂; omega
    have h1 : (u₁.1 : ZMod Q) = (u₂.1 : ZMod Q) := congr_arg (fun p ↦ (p.1 : ZMod Q)) h
    have h2 : (u₁.2 : ZMod Q) = (u₂.2 : ZMod Q) := congr_arg (fun p ↦ (p.2 : ZMod Q)) h
    ext
    · rw [← ZMod.val_natCast_of_lt hlt₁, ← ZMod.val_natCast_of_lt hlt₃, h1]
    · rw [← ZMod.val_natCast_of_lt hlt₂, ← ZMod.val_natCast_of_lt hlt₄, h2]
  · intro uv huv
    refine ⟨((uv.1 : ZMod Q).val, (uv.2 : ZMod Q).val), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hval_ge1 uv.1, (hval_lt uv.1).le⟩,
         Finset.mem_Icc.mpr ⟨hval_ge1 uv.2, (hval_lt uv.2).le⟩⟩,
        (hval_cop uv.1).mul_left (hval_cop uv.2), (Finset.mem_filter.mp huv).2⟩, ?_⟩
    ext <;> simp

private lemma units_valSq_mean_eq_and_ge (F : Finset ℕ) [NeZero (sieveModulus F)]
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) :
    let Q := sieveModulus F
    let U : Finset ((ZMod Q)ˣ × (ZMod Q)ˣ) := Finset.univ
    let α : ℕ → ℝ := fun q ↦ (1 + chiMod4 q) / ((q : ℝ) - 1)
    let m : ℝ := ∑ q ∈ F, (α q - chiMod4 q / (q : ℝ))
    ((U.card : ℝ)⁻¹ *
        ∑ uv ∈ U, ∑ q ∈ F with q ∣ ((uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2),
          chiMod4 q =
      ∑ q ∈ F, α q) ∧
    sieveRecipSum F ≤ m := by
  classical
  let Q : ℕ := sieveModulus F
  let U : Finset ((ZMod Q)ˣ × (ZMod Q)ˣ) := Finset.univ
  let valSq : (ZMod Q)ˣ × (ZMod Q)ˣ → ℕ :=
    fun uv ↦ (uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2
  let α : ℕ → ℝ := fun q ↦ (1 + chiMod4 q) / ((q : ℝ) - 1)
  have hU_card : (U.card : ℝ) = (Q.totient : ℝ) ^ 2 := by
    change ((Finset.univ : Finset ((ZMod Q)ˣ × (ZMod Q)ˣ)).card : ℝ) = (Q.totient : ℝ) ^ 2
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient, ← sq]
    push_cast
    rfl
  constructor
  · calc (U.card : ℝ)⁻¹ * ∑ uv ∈ U, ∑ q ∈ F with q ∣ valSq uv, chiMod4 q
        = (U.card : ℝ)⁻¹ * ∑ uv ∈ U, ∑ q ∈ F, if q ∣ valSq uv then chiMod4 q else 0 := by
            congr 1
            refine Finset.sum_congr rfl fun uv _ ↦ Finset.sum_filter _ _
      _ = (U.card : ℝ)⁻¹ * ∑ q ∈ F, ∑ uv ∈ U, if q ∣ valSq uv then chiMod4 q else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ q ∈ F, ((U.filter (fun uv ↦ valSq uv % q = 0)).card : ℝ) / (Q.totient : ℝ) ^ 2 *
            chiMod4 q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            have hfilt : U.filter (fun uv ↦ q ∣ valSq uv) =
                U.filter (fun uv ↦ valSq uv % q = 0) := by
              ext uv; simp [Nat.dvd_iff_mod_eq_zero]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt, hU_card]
            ring
      _ = ∑ q ∈ F, α q := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [card_units_sieveModulus_dvd_single hF_pr hq]
            have hsq : chiMod4 q * chiMod4 q = 1 := by
              rw [← sq]; exact chiMod4_sq_eq_one_of_odd (hF_pr q hq).2
            dsimp [α]
            calc (1 + chiMod4 q) / ((q : ℝ) - 1) * chiMod4 q
                = (chiMod4 q + chiMod4 q * chiMod4 q) / ((q : ℝ) - 1) := by ring
              _ = (1 + chiMod4 q) / ((q : ℝ) - 1) := by rw [hsq, add_comm]
  · rw [sieveRecipSum_def]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_pr : q.Prime := (hF_pr q hq).1
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq_pr.two_le
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hqm1 : 0 < (q : ℝ) - 1 := by linarith
    have hnn : 0 ≤ (1 + chiMod4 q) / ((q : ℝ) * ((q : ℝ) - 1)) :=
      div_nonneg (one_add_chiMod4_nonneg q) (by positivity)
    have hid : α q - chiMod4 q / (q : ℝ) =
        (q : ℝ)⁻¹ + (1 + chiMod4 q) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      dsimp [α]
      field_simp [hq0, hqm1.ne']
      ring
    linarith

private lemma units_valSq_variance_le (F : Finset ℕ) [NeZero (sieveModulus F)]
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) :
    let Q := sieveModulus F
    let U : Finset ((ZMod Q)ˣ × (ZMod Q)ˣ) := Finset.univ
    let m : ℝ := ∑ q ∈ F, ((1 + chiMod4 q) / ((q : ℝ) - 1) - chiMod4 q / (q : ℝ))
    (U.card : ℝ)⁻¹ *
        ∑ uv ∈ U, (sieveDeviation F ((uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2) - m) ^ 2 ≤
      (5 / 2 : ℝ) * sieveRecipSum F := by
  classical
  let Q : ℕ := sieveModulus F
  let U : Finset ((ZMod Q)ˣ × (ZMod Q)ˣ) := Finset.univ
  let valSq : (ZMod Q)ˣ × (ZMod Q)ˣ → ℕ :=
    fun uv ↦ (uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2
  let S : (ZMod Q)ˣ × (ZMod Q)ˣ → ℝ :=
    fun uv ↦ ∑ q ∈ F with q ∣ valSq uv, chiMod4 q
  let μ : ℝ := ∑ q ∈ F, chiMod4 q / (q : ℝ)
  let α : ℕ → ℝ := fun q ↦ (1 + chiMod4 q) / ((q : ℝ) - 1)
  let m : ℝ := ∑ q ∈ F, (α q - chiMod4 q / (q : ℝ))
  let αSum : ℝ := ∑ q ∈ F, α q
  let offDiagα : ℝ := ∑ p ∈ F, ∑ q ∈ F.erase p, α p * α q
  have hQ_pos : 0 < Q := sieveModulus_pos fun q hq ↦ (hF_pr q hq).1.pos
  have hφ_pos : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ_pos)
  have hU_card : (U.card : ℝ) = (Q.totient : ℝ) ^ 2 := by
    change ((Finset.univ : Finset ((ZMod Q)ˣ × (ZMod Q)ˣ)).card : ℝ) = (Q.totient : ℝ) ^ 2
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient, ← sq]
    push_cast
    rfl
  have hU_pos : (0 : ℝ) < U.card := by rw [hU_card]; positivity
  have hsum_S : (U.card : ℝ)⁻¹ * ∑ uv ∈ U, S uv = αSum := (units_valSq_mean_eq_and_ge F hF_pr).1
  have hsum_S_raw : ∑ uv ∈ U, S uv = (U.card : ℝ) * αSum := by
    calc ∑ uv ∈ U, S uv = (U.card : ℝ) * ((U.card : ℝ)⁻¹ * ∑ uv ∈ U, S uv) := by
          rw [← mul_assoc, mul_inv_cancel₀ hU_pos.ne', one_mul]
      _ = (U.card : ℝ) * αSum := by rw [hsum_S]
  have hT_sub_m : ∀ uv : (ZMod Q)ˣ × (ZMod Q)ˣ, sieveDeviation F (valSq uv) - m = S uv - αSum := by
    intro uv
    have h2 : m = αSum - μ := by dsimp [m, αSum, μ]; rw [Finset.sum_sub_distrib]
    change S uv - μ - m = S uv - αSum
    rw [h2]
    ring
  have hsum_S_sq : (U.card : ℝ)⁻¹ * ∑ uv ∈ U, S uv ^ 2 = αSum + offDiagα := by
    calc (U.card : ℝ)⁻¹ * ∑ uv ∈ U, S uv ^ 2
        = (U.card : ℝ)⁻¹ * ∑ uv ∈ U, (∑ p ∈ F, if p ∣ valSq uv then chiMod4 p else 0) *
            (∑ q ∈ F, if q ∣ valSq uv then chiMod4 q else 0) := by
            congr 1; refine Finset.sum_congr rfl fun uv _ ↦ ?_
            dsimp [S]; rw [Finset.sum_filter, sq]
      _ = (U.card : ℝ)⁻¹ * ∑ uv ∈ U, ∑ p ∈ F, ∑ q ∈ F,
            if p ∣ valSq uv ∧ q ∣ valSq uv then chiMod4 p * chiMod4 q else 0 := by
            congr 1; refine Finset.sum_congr rfl fun uv _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases hp : p ∣ valSq uv <;> by_cases hq : q ∣ valSq uv <;> simp [hp, hq]
      _ = ∑ p ∈ F, ∑ q ∈ F,
            ((U.filter (fun uv ↦ valSq uv % p = 0 ∧ valSq uv % q = 0)).card : ℝ) /
              (Q.totient : ℝ) ^ 2 * (chiMod4 p * chiMod4 q) := by
            have hcomm :
                ∑ uv ∈ U, ∑ p ∈ F, ∑ q ∈ F,
                  (if p ∣ valSq uv ∧ q ∣ valSq uv then chiMod4 p * chiMod4 q else 0) =
                ∑ p ∈ F, ∑ q ∈ F, ∑ uv ∈ U,
                  if p ∣ valSq uv ∧ q ∣ valSq uv then chiMod4 p * chiMod4 q else 0 := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            rw [hcomm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            have hfilt : U.filter (fun uv ↦ p ∣ valSq uv ∧ q ∣ valSq uv) =
                U.filter (fun uv ↦ valSq uv % p = 0 ∧ valSq uv % q = 0) := by
              ext uv; simp [Nat.dvd_iff_mod_eq_zero]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfilt, hU_card]; ring
      _ = ∑ p ∈ F, (((U.filter (fun uv ↦ valSq uv % p = 0)).card : ℝ) / (Q.totient : ℝ) ^ 2 *
              (chiMod4 p * chiMod4 p) +
            ∑ q ∈ F.erase p, ((U.filter (fun uv ↦ valSq uv % p = 0 ∧ valSq uv % q = 0)).card :
              ℝ) / (Q.totient : ℝ) ^ 2 * (chiMod4 p * chiMod4 q)) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [← Finset.add_sum_erase F _ hp]
            congr 1
            rw [show U.filter (fun uv ↦ valSq uv % p = 0 ∧ valSq uv % p = 0) =
                U.filter (fun uv ↦ valSq uv % p = 0) by ext uv; simp [and_self]]
      _ = ∑ p ∈ F, (α p + ∑ q ∈ F.erase p, α p * α q) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            congr 1
            · rw [card_units_sieveModulus_dvd_single hF_pr hp, ← sq,
                chiMod4_sq_eq_one_of_odd (hF_pr p hp).2, mul_one]
            · refine Finset.sum_congr rfl fun q hq ↦ ?_
              have hpq : p ≠ q := (Finset.ne_of_mem_erase hq).symm
              have hq_mem : q ∈ F := Finset.mem_of_mem_erase hq
              rw [card_units_sieveModulus_dvd_pair hF_pr hp hq_mem hpq]
              have hpsq : chiMod4 p * chiMod4 p = 1 := by
                rw [← sq]; exact chiMod4_sq_eq_one_of_odd (hF_pr p hp).2
              have hqsq : chiMod4 q * chiMod4 q = 1 := by
                rw [← sq]; exact chiMod4_sq_eq_one_of_odd (hF_pr q hq_mem).2
              dsimp [α]
              calc ((1 + chiMod4 p) * (1 + chiMod4 q)) / (((p : ℝ) - 1) * ((q : ℝ) - 1)) *
                    (chiMod4 p * chiMod4 q)
                  = ((chiMod4 p + chiMod4 p * chiMod4 p) * (chiMod4 q + chiMod4 q * chiMod4 q)) /
                      (((p : ℝ) - 1) * ((q : ℝ) - 1)) := by ring
                _ = ((1 + chiMod4 p) * (1 + chiMod4 q)) /
                      (((p : ℝ) - 1) * ((q : ℝ) - 1)) := by rw [hpsq, hqsq]; ring
                _ = ((1 + chiMod4 p) / ((p : ℝ) - 1)) * ((1 + chiMod4 q) / ((q : ℝ) - 1)) := by
                      simp only [div_eq_mul_inv, mul_inv]; ring
      _ = αSum + offDiagα := Finset.sum_add_distrib
  have hα_sq : αSum ^ 2 = ∑ q ∈ F, α q ^ 2 + offDiagα := by
    calc αSum ^ 2
        = (∑ p ∈ F, α p) * (∑ q ∈ F, α q) := by rw [sq]
      _ = ∑ p ∈ F, ∑ q ∈ F, α p * α q := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ Finset.mul_sum _ _ _
      _ = ∑ p ∈ F, (α p ^ 2 + ∑ q ∈ F.erase p, α p * α q) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [← Finset.add_sum_erase F _ hp, sq]
      _ = ∑ q ∈ F, α q ^ 2 + offDiagα := Finset.sum_add_distrib
  have hvar_eq : (U.card : ℝ)⁻¹ * ∑ uv ∈ U, (sieveDeviation F (valSq uv) - m) ^ 2 =
      ∑ q ∈ F, (α q - α q ^ 2) := by
    calc (U.card : ℝ)⁻¹ * ∑ uv ∈ U, (sieveDeviation F (valSq uv) - m) ^ 2
        = (U.card : ℝ)⁻¹ * ∑ uv ∈ U, (S uv ^ 2 - 2 * αSum * S uv + αSum ^ 2) := by
            congr 1; refine Finset.sum_congr rfl fun uv _ ↦ ?_; rw [hT_sub_m]; ring
      _ = (U.card : ℝ)⁻¹ * (∑ uv ∈ U, S uv ^ 2 - 2 * αSum * ∑ uv ∈ U, S uv +
            (U.card : ℝ) * αSum ^ 2) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul]
      _ = (U.card : ℝ)⁻¹ * ∑ uv ∈ U, S uv ^ 2 - αSum ^ 2 := by
            rw [hsum_S_raw]; field_simp [hU_pos.ne']; ring
      _ = ∑ q ∈ F, (α q - α q ^ 2) := by
            rw [hsum_S_sq, hα_sq, Finset.sum_sub_distrib]; ring
  dsimp only
  rw [hvar_eq, sieveRecipSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have hq_pr : q.Prime := (hF_pr q hq).1
  have hq_odd : Odd q := (hF_pr q hq).2
  have hstep1 : α q - α q ^ 2 ≤ α q := sub_le_self _ (sq_nonneg _)
  have hstep2 : α q ≤ (5 / 2 : ℝ) * (q : ℝ)⁻¹ := by
    dsimp [α]
    rcases eq_or_ne q 3 with rfl | hne3
    · norm_num [chiMod4_three]
    · have hq5 : 5 ≤ q := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_odd; omega
      have hq5r : (5 : ℝ) ≤ q := by exact_mod_cast hq5
      have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have h1add : 1 + chiMod4 q ≤ 2 := by linarith [chiMod4_le_one q]
      calc (1 + chiMod4 q) / ((q : ℝ) - 1)
          ≤ 2 / ((q : ℝ) - 1) := div_le_div_of_nonneg_right h1add hqm1.le
        _ ≤ (5 / 2 : ℝ) * (q : ℝ)⁻¹ := by
            rw [← one_div, mul_one_div, div_le_div_iff₀ hqm1 (by positivity)]
            linarith
  exact hstep1.trans hstep2

private lemma sieve_unit_bound_aux (F : Finset ℕ) [NeZero (sieveModulus F)]
    (hF_ne : F.Nonempty) (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) :
    (((Finset.Icc 1 (sieveModulus F) ×ˢ Finset.Icc 1 (sieveModulus F)).filter
        (fun uv ↦ Nat.Coprime (uv.1 * uv.2) (sieveModulus F) ∧
          sieveDeviation F (uv.1 ^ 2 + uv.2 ^ 2) < sieveRecipSum F / 2)).card : ℝ) /
      ((sieveModulus F).totient : ℝ) ^ 2 ≤ 10 / sieveRecipSum F := by
  classical
  let Q : ℕ := sieveModulus F
  let U : Finset ((ZMod Q)ˣ × (ZMod Q)ˣ) := Finset.univ
  let valSq : (ZMod Q)ˣ × (ZMod Q)ˣ → ℕ :=
    fun uv ↦ (uv.1 : ZMod Q).val ^ 2 + (uv.2 : ZMod Q).val ^ 2
  let m : ℝ := ∑ q ∈ F, ((1 + chiMod4 q) / ((q : ℝ) - 1) - chiMod4 q / (q : ℝ))
  have hQ_pos : 0 < Q := sieveModulus_pos fun q hq ↦ (hF_pr q hq).1.pos
  have hH_pos : 0 < sieveRecipSum F := sieveRecipSum_pos hF_ne fun q hq ↦ (hF_pr q hq).1.pos
  have hφ_pos : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ_pos)
  have hU_card : (U.card : ℝ) = (Q.totient : ℝ) ^ 2 := by
    change ((Finset.univ : Finset ((ZMod Q)ˣ × (ZMod Q)ˣ)).card : ℝ) = (Q.totient : ℝ) ^ 2
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient, ← sq]
    push_cast
    rfl
  have hm_ge_H : sieveRecipSum F ≤ m := (units_valSq_mean_eq_and_ge F hF_pr).2
  have hvar_le := units_valSq_variance_le F hF_pr
  let badU : Finset ((ZMod Q)ˣ × (ZMod Q)ˣ) :=
    U.filter (fun uv ↦ sieveDeviation F (valSq uv) < sieveRecipSum F / 2)
  have hcheb : (badU.card : ℝ) * (sieveRecipSum F / 2) ^ 2 ≤
      ∑ uv ∈ U, (sieveDeviation F (valSq uv) - m) ^ 2 := by
    calc (badU.card : ℝ) * (sieveRecipSum F / 2) ^ 2
        = ∑ _ ∈ badU, (sieveRecipSum F / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ uv ∈ badU, (sieveDeviation F (valSq uv) - m) ^ 2 := by
          refine Finset.sum_le_sum fun uv huv ↦ ?_
          have hlt : sieveDeviation F (valSq uv) < sieveRecipSum F / 2 :=
            (Finset.mem_filter.mp huv).2
          have hle : sieveRecipSum F / 2 ≤ m - sieveDeviation F (valSq uv) := by linarith
          calc (sieveRecipSum F / 2) ^ 2
              ≤ (m - sieveDeviation F (valSq uv)) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
            _ = (sieveDeviation F (valSq uv) - m) ^ 2 := by ring
      _ ≤ ∑ uv ∈ U, (sieveDeviation F (valSq uv) - m) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  rw [card_filter_uv_eq_units F hF_ne hF_pr]
  change (badU.card : ℝ) / (Q.totient : ℝ) ^ 2 ≤ 10 / sieveRecipSum F
  have hcomb : (badU.card : ℝ) / (Q.totient : ℝ) ^ 2 * (sieveRecipSum F / 2) ^ 2 ≤
      (5 / 2 : ℝ) * sieveRecipSum F := by
    calc (badU.card : ℝ) / (Q.totient : ℝ) ^ 2 * (sieveRecipSum F / 2) ^ 2
        = (U.card : ℝ)⁻¹ * ((badU.card : ℝ) * (sieveRecipSum F / 2) ^ 2) := by
            rw [hU_card]; ring
      _ ≤ (U.card : ℝ)⁻¹ * ∑ uv ∈ U, (sieveDeviation F (valSq uv) - m) ^ 2 :=
            mul_le_mul_of_nonneg_left hcheb (by positivity)
      _ ≤ (5 / 2 : ℝ) * sieveRecipSum F := hvar_le
  have hcomb' : ((badU.card : ℝ) / (Q.totient : ℝ) ^ 2 * sieveRecipSum F) * sieveRecipSum F ≤
      10 * sieveRecipSum F := by
    linarith
  rw [le_div_iff₀ hH_pos]
  exact (mul_le_mul_iff_left₀ hH_pos).mp hcomb'

/-- **Local sieve unit-pair bound**: for a nonempty finite set $\mathcal{F}$ of odd primes,
$\varphi(Q)^{-2} |\{(u, v) : 1 \le u, v \le Q,\; (uv, Q) = 1,\; T(u^2 + v^2) < H / 2\}|
\le 10 / H$. -/
theorem sieve_unit_bound (F : Finset ℕ) (hF_ne : F.Nonempty)
    (hF_pr : ∀ q ∈ F, q.Prime ∧ Odd q) :
    (((Finset.Icc 1 (sieveModulus F) ×ˢ Finset.Icc 1 (sieveModulus F)).filter
        (fun uv ↦ Nat.Coprime (uv.1 * uv.2) (sieveModulus F) ∧
          sieveDeviation F (uv.1 ^ 2 + uv.2 ^ 2) < sieveRecipSum F / 2)).card : ℝ) /
      ((sieveModulus F).totient : ℝ) ^ 2 ≤ 10 / sieveRecipSum F := by
  have : NeZero (sieveModulus F) := ⟨(sieveModulus_pos fun q hq ↦ (hF_pr q hq).1.pos).ne'⟩
  exact sieve_unit_bound_aux F hF_ne hF_pr

end Nat
