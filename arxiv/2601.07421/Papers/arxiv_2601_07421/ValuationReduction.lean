module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nat Sothanaphan, "Resolution of Erdős
   Problem #728: a writeup of Aristotle's Lean proof", arXiv:2601.07421,
   https://arxiv.org/abs/2601.07421. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.RadixCarry
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Data.Nat.Multiplicity

/-!
# Valuation Reduction and the Large-Prime Range for Erdős Problem #728

This module formalizes the reduction of the factorial divisibility `(m + k)! * m! ∣ (2 * m)! * k!`
to prime-by-prime `p`-adic valuation inequalities comparing the maximum valuation of `m + 1, ...,
m + k` against the central binomial valuation `κ_p(m) = v_p(choose (2 * m) m)`, together with the
unconditional handling of large primes `p > 2 * k`, proved in Lean with standard axioms.

## Main declarations

* `kappa`, `intervalProdVal`, `maxIntervalVal`: the central binomial `p`-adic valuation, the
  interval-product valuation `v_p(∏ i ∈ Icc 1 k, (m + i))`, and the maximum valuation
  `sup_{1 ≤ i ≤ k} v_p(m + i)`.
* `factorial_dvd_iff_choose_dvd`: equivalence between `(m + k)! * m! ∣ (2 * m)! * k!` and
  `(m + k).choose k ∣ (2 * m).choose m`.
* `choose_factorization_add_factorial`, `choose_factorization_le_kappa_iff`: exact valuation
  identity `v_p(choose (m + k) k) + v_p(k!) = W_p(m, k)` and valuation reduction equivalence.
* `kappa_eq_radixCarry`: Kummer's theorem identifying `kappa p m` with `Nat.radixCarry p m m`.
* `intervalProdVal_le_factorial_add_maxIntervalVal`: upper bound `W_p(m, k) ≤ v_p(k!) + V_p(m, k)`
  via Legendre's factorial valuation formula and counting multiples of `p ^ j` in `Icc 1 k`.
* `choose_factorization_le_maxIntervalVal`, `choose_dvd_of_forall_maxIntervalVal_le_kappa`:
  reduction of `(m + k).choose k ∣ (2 * m).choose m` to showing `V_p(m, k) ≤ κ_p(m)` for every
  prime `p`.
* `large_prime_kappa_ge`: for every prime `p > 2 * k`, `V_p(m, k) ≤ κ_p(m)` and
  `W_p(m, k) = V_p(m, k)`.

## Source correspondence

* `main.tex`:
  * Section :
    *  — `factorial_dvd_iff_choose_dvd`
    *  — `choose_factorization_add_factorial`
    *  — `choose_factorization_le_kappa_iff`
    *  — `kappa_eq_radixCarry`
    *  — `intervalProdVal_le_factorial_add_maxIntervalVal`
    * Reduction after  — `choose_factorization_le_maxIntervalVal`,
      `choose_dvd_of_forall_maxIntervalVal_le_kappa`
  * Section , Subsection "The range `p > 2k`":
    *  — `large_prime_kappa_ge`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_07421

open Finset
open scoped Nat

/-! ### Valuation Definitions and Basic API -/

/-- The `p`-adic valuation `v_p(choose (2 * m) m)` of the `m`-th central binomial coefficient. -/
def kappa (p m : ℕ) : ℕ := ((2 * m).choose m).factorization p

/-- Definitional expansion of `kappa`. -/
theorem kappa_def (p m : ℕ) : kappa p m = ((2 * m).choose m).factorization p := rfl

/-- At `m = 0`, the central binomial valuation `kappa p 0` is `0`. -/
@[simp]
theorem kappa_zero_right (p : ℕ) : kappa p 0 = 0 := by
  simp [kappa_def]

/-- The `p`-adic valuation of the consecutive product `∏ i ∈ Icc 1 k, (m + i)`. -/
def intervalProdVal (p m k : ℕ) : ℕ :=
  (∏ i ∈ Finset.Icc 1 k, (m + i)).factorization p

/-- Definitional expansion of `intervalProdVal`. -/
theorem intervalProdVal_def (p m k : ℕ) :
    intervalProdVal p m k = (∏ i ∈ Finset.Icc 1 k, (m + i)).factorization p := rfl

/-- Over an empty block `k = 0`, `intervalProdVal p m 0` is `0`. -/
@[simp]
theorem intervalProdVal_zero_right (p m : ℕ) : intervalProdVal p m 0 = 0 := by
  simp [intervalProdVal_def]

/-- The interval-product valuation `intervalProdVal p m k` equals the sum of the pointwise
valuations `(m + i).factorization p` for `1 ≤ i ≤ k`. -/
theorem intervalProdVal_eq_sum_factorization (p m k : ℕ) :
    intervalProdVal p m k = ∑ i ∈ Finset.Icc 1 k, (m + i).factorization p := by
  rw [intervalProdVal_def]
  refine Nat.factorization_prod_apply fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  omega

/-- The maximum `p`-adic valuation `sup_{1 ≤ i ≤ k} v_p(m + i)` over the block `m + 1, ...,
m + k` (`0` when `k = 0`). -/
def maxIntervalVal (p m k : ℕ) : ℕ :=
  (Finset.Icc 1 k).sup fun i ↦ (m + i).factorization p

/-- Definitional expansion of `maxIntervalVal`. -/
theorem maxIntervalVal_def (p m k : ℕ) :
    maxIntervalVal p m k = (Finset.Icc 1 k).sup fun i ↦ (m + i).factorization p := rfl

/-- Over an empty block `k = 0`, `maxIntervalVal p m 0` is `0`. -/
@[simp]
theorem maxIntervalVal_zero_right (p m : ℕ) : maxIntervalVal p m 0 = 0 := by
  simp [maxIntervalVal_def]

/-- Each factor's `p`-adic valuation `(m + i).factorization p` for `1 ≤ i ≤ k` is bounded above by
`maxIntervalVal p m k`. -/
theorem le_maxIntervalVal {p m k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (m + i).factorization p ≤ maxIntervalVal p m k :=
  Finset.le_sup (f := fun j ↦ (m + j).factorization p) (Finset.mem_Icc.mpr ⟨hi1, hik⟩)

/-- Upper-bound characterization of `maxIntervalVal p m k`: `maxIntervalVal p m k ≤ r` if and
only if `(m + i).factorization p ≤ r` for all `1 ≤ i ≤ k`. -/
theorem maxIntervalVal_le_iff {p m k r : ℕ} :
    maxIntervalVal p m k ≤ r ↔ ∀ i, 1 ≤ i → i ≤ k → (m + i).factorization p ≤ r := by
  rw [maxIntervalVal_def, Finset.sup_le_iff]
  simp only [Finset.mem_Icc, and_imp]

/-- Lower-bound characterization of `maxIntervalVal p m k` for positive thresholds `1 ≤ r`:
`r ≤ maxIntervalVal p m k` if and only if some `1 ≤ i ≤ k` satisfies
`r ≤ (m + i).factorization p`. -/
theorem le_maxIntervalVal_iff {p m k r : ℕ} (hr : 1 ≤ r) :
    r ≤ maxIntervalVal p m k ↔ ∃ i, 1 ≤ i ∧ i ≤ k ∧ r ≤ (m + i).factorization p := by
  constructor
  · intro hle
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [maxIntervalVal_zero_right] at hle
      omega
    · have hne : (Finset.Icc 1 k).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
      obtain ⟨i, hi, hsup⟩ :=
        Finset.exists_mem_eq_sup (Finset.Icc 1 k) hne fun j ↦ (m + j).factorization p
      rw [maxIntervalVal_def, hsup] at hle
      obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
      exact ⟨i, hi1, hik, hle⟩
  · rintro ⟨i, hi1, hik, hri⟩
    exact hri.trans (le_maxIntervalVal hi1 hik)

/-- Monotonicity of `maxIntervalVal p m k` in the block length `k`. -/
theorem maxIntervalVal_mono_right {p m k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    maxIntervalVal p m k₁ ≤ maxIntervalVal p m k₂ :=
  Finset.sup_mono (Finset.Icc_subset_Icc_right hk)

/-- The maximum valuation `maxIntervalVal p m k` is at most the interval-product valuation
`intervalProdVal p m k`. -/
theorem maxIntervalVal_le_intervalProdVal (p m k : ℕ) :
    maxIntervalVal p m k ≤ intervalProdVal p m k := by
  rw [maxIntervalVal_le_iff, intervalProdVal_eq_sum_factorization]
  intro i hi1 hik
  exact Finset.single_le_sum (f := fun j ↦ (m + j).factorization p)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hi1, hik⟩)

/-! ### Binomial Reformulation and Valuation Reduction -/

/-- The consecutive product `∏ i ∈ Icc 1 k, (m + i)` equals `(m + k).choose k * (k)!`. -/
theorem prod_Icc_add_eq_choose_mul_factorial (m k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, (m + i) = (m + k).choose k * (k)! := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnot, ih]
    calc
      (m + (k + 1)) * ((m + k).choose k * (k)!)
          = (m + k + 1) * (m + k).choose k * (k)! := by ring
      _ = ((m + k + 1).choose (k + 1) * (k + 1)) * (k)! := by rw [Nat.add_one_mul_choose_eq]
      _ = (m + (k + 1)).choose (k + 1) * (k + 1)! := by
        rw [Nat.factorial_succ, Nat.add_assoc]
        ring

/-- Binomial reformulation of the target factorial divisibility:
`(m + k)! * m! ∣ (2 * m)! * k!` if and only if `(m + k).choose k ∣ (2 * m).choose m`. -/
theorem factorial_dvd_iff_choose_dvd (m k : ℕ) :
    (m + k)! * (m)! ∣ (2 * m)! * (k)! ↔ (m + k).choose k ∣ (2 * m).choose m := by
  set C := (m)! * (m)! * (k)!
  have hC : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m)) (Nat.factorial_pos k)
  have hL : (m + k)! * (m)! = (m + k).choose k * C := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial m k]
    dsimp [C]
    ring
  have hR : (2 * m)! * (k)! = (2 * m).choose m * C := by
    have h2m : (2 * m).choose m * (m)! * (m)! = (2 * m)! := by
      rw [Nat.two_mul m]
      exact Nat.add_choose_mul_factorial_mul_factorial m m
    rw [← h2m]
    dsimp [C]
    ring
  rw [hL, hR]
  exact Nat.mul_dvd_mul_iff_right hC

/-- Exact valuation identity relating `((m + k).choose k).factorization p`, `(k!).factorization p`,
and `intervalProdVal p m k`. -/
theorem choose_factorization_add_factorial (p m k : ℕ) :
    ((m + k).choose k).factorization p + (k)!.factorization p = intervalProdVal p m k := by
  rw [intervalProdVal_def, prod_Icc_add_eq_choose_mul_factorial]
  have hc0 : (m + k).choose k ≠ 0 := Nat.choose_ne_zero (Nat.le_add_left k m)
  have hk0 : (k)! ≠ 0 := Nat.factorial_ne_zero k
  rw [Nat.factorization_mul hc0 hk0, Finsupp.coe_add, Pi.add_apply]

/-- Valuation reduction equivalence: for every prime `p`,
`((m + k).choose k).factorization p ≤ kappa p m` if and only if
`intervalProdVal p m k ≤ kappa p m + (k!).factorization p`. -/
theorem choose_factorization_le_kappa_iff {p : ℕ} (hp : p.Prime) (m k : ℕ) :
    ((m + k).choose k).factorization p ≤ kappa p m ↔
      intervalProdVal p m k ≤ kappa p m + (k)!.factorization p := by
  have hc_pos : 0 < (m + k).choose k := Nat.choose_pos (Nat.le_add_left k m)
  have hk_pos : 0 < (k)! := Nat.factorial_pos k
  have hprod_pos : 0 < ∏ i ∈ Finset.Icc 1 k, (m + i) := by
    rw [prod_Icc_add_eq_choose_mul_factorial]
    exact Nat.mul_pos hc_pos hk_pos
  have hc_fin : FiniteMultiplicity p ((m + k).choose k) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hc_pos⟩
  have hk_fin : FiniteMultiplicity p ((k)!) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hk_pos⟩
  have hprod_fin : FiniteMultiplicity p (∏ i ∈ Finset.Icc 1 k, (m + i)) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, hprod_pos⟩
  have hW_coe : (intervalProdVal p m k : ℕ∞) =
      (((m + k).choose k).factorization p + (k)!.factorization p : ℕ) := by
    rw [intervalProdVal_def, Nat.factorization_def _ hp,
      Nat.factorization_def ((m + k).choose k) hp, Nat.factorization_def ((k)!) hp,
      Nat.cast_add, ← hprod_fin.emultiplicity_eq_multiplicity,
      ← hc_fin.emultiplicity_eq_multiplicity, ← hk_fin.emultiplicity_eq_multiplicity,
      prod_Icc_add_eq_choose_mul_factorial, hp.emultiplicity_mul]
  have hW : intervalProdVal p m k = ((m + k).choose k).factorization p + (k)!.factorization p :=
    ENat.natCast_inj.mp hW_coe
  rw [hW]
  omega

/-- Kummer's theorem for `kappa`: for every prime `p`, `kappa p m` equals `Nat.radixCarry p m m`,
the number of base-`p` carries when adding `m` and `m`. -/
theorem kappa_eq_radixCarry {p : ℕ} (hp : p.Prime) (m : ℕ) :
    kappa p m = Nat.radixCarry p m m := by
  rw [kappa_def, Nat.two_mul m]
  exact Nat.factorization_choose_add_eq_radixCarry hp m m

/-! ### Interval Valuation Upper Bound and Reduction to `maxIntervalVal` -/

private lemma card_Icc_filter_dvd_add_le {d : ℕ} (hd : 0 < d) (m k : ℕ) :
    #{i ∈ Finset.Icc 1 k | d ∣ m + i} ≤ k / d + 1 := by
  let s := {i ∈ Finset.Icc 1 k | d ∣ m + i}
  have hinj : Set.InjOn (fun i ↦ (i - 1) / d) (s : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ hdiv
    simp only [s, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hi₁ hi₂
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · have hlt1 : i₁ - 1 < i₂ - 1 := by omega
      have hidvd : d ∣ i₂ - i₁ := by
        have hsub : (m + i₂) - (m + i₁) = i₂ - i₁ := by omega
        rw [← hsub]
        exact Nat.dvd_sub hi₂.2 hi₁.2
      have hdecomp₁ := (Nat.div_add_mod (i₁ - 1) d).symm
      have hdecomp₂ := (Nat.div_add_mod (i₂ - 1) d).symm
      have hmod₂ : (i₂ - 1) % d < d := Nat.mod_lt (i₂ - 1) hd
      have hdiff_lt : i₂ - i₁ < d := by
        dsimp only at hdiv
        rw [hdiv] at hdecomp₁
        omega
      have hdle : d ≤ i₂ - i₁ := Nat.le_of_dvd (by omega) hidvd
      omega
    · exact heq
    · have hidvd : d ∣ i₁ - i₂ := by
        have hsub : (m + i₁) - (m + i₂) = i₁ - i₂ := by omega
        rw [← hsub]
        exact Nat.dvd_sub hi₁.2 hi₂.2
      have hdecomp₁ := (Nat.div_add_mod (i₁ - 1) d).symm
      have hdecomp₂ := (Nat.div_add_mod (i₂ - 1) d).symm
      have hmod₁ : (i₁ - 1) % d < d := Nat.mod_lt (i₁ - 1) hd
      have hdiff_lt : i₁ - i₂ < d := by
        dsimp only at hdiv
        rw [hdiv] at hdecomp₁
        omega
      have hdle : d ≤ i₁ - i₂ := Nat.le_of_dvd (by omega) hidvd
      omega
  have hmap : Set.MapsTo (fun i ↦ (i - 1) / d) (s : Set ℕ) (Finset.range (k / d + 1) : Set ℕ) := by
    intro i hi
    simp only [s, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    have hdiv_le : (i - 1) / d ≤ k / d := Nat.div_le_div_right (by omega)
    omega
  calc
    #s ≤ #(Finset.range (k / d + 1)) := Finset.card_le_card_of_injOn _ hmap hinj
    _ = k / d + 1 := Finset.card_range _

/-- Interval valuation bound: for every prime `p` and all `m, k : ℕ`,
`intervalProdVal p m k ≤ (k!).factorization p + maxIntervalVal p m k`. -/
theorem intervalProdVal_le_factorial_add_maxIntervalVal {p : ℕ} (hp : p.Prime) (m k : ℕ) :
    intervalProdVal p m k ≤ (k)!.factorization p + maxIntervalVal p m k := by
  set V := maxIntervalVal p m k
  have hpoint : ∀ i ∈ Finset.Icc 1 k,
      (m + i).factorization p = #{j ∈ Finset.Icc 1 V | p ^ j ∣ m + i} := by
    intro i hi
    obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    have hmi_ne : m + i ≠ 0 := by omega
    have hleV : (m + i).factorization p ≤ V := le_maxIntervalVal hi1 hik
    have hset : Finset.Icc 1 ((m + i).factorization p) =
        {j ∈ Finset.Icc 1 V | p ^ j ∣ m + i} := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_filter, hp.pow_dvd_iff_le_factorization hmi_ne]
      exact ⟨fun ⟨hj1, hjf⟩ ↦ ⟨⟨hj1, hjf.trans hleV⟩, hjf⟩, fun ⟨⟨hj1, _⟩, hjf⟩ ↦ ⟨hj1, hjf⟩⟩
    rw [← hset, Nat.card_Icc]
    omega
  have hW : intervalProdVal p m k =
      ∑ j ∈ Finset.Icc 1 V, #{i ∈ Finset.Icc 1 k | p ^ j ∣ m + i} := by
    rw [intervalProdVal_eq_sum_factorization]
    calc
      ∑ i ∈ Finset.Icc 1 k, (m + i).factorization p
          = ∑ i ∈ Finset.Icc 1 k, #{j ∈ Finset.Icc 1 V | p ^ j ∣ m + i} :=
            Finset.sum_congr rfl hpoint
      _ = ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 V, (if p ^ j ∣ m + i then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ j ∈ Finset.Icc 1 V, ∑ i ∈ Finset.Icc 1 k, (if p ^ j ∣ m + i then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 V, #{i ∈ Finset.Icc 1 k | p ^ j ∣ m + i} := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.card_filter]
  have hsum_le :
      ∑ j ∈ Finset.Icc 1 V, #{i ∈ Finset.Icc 1 k | p ^ j ∣ m + i} ≤
        (∑ j ∈ Finset.Icc 1 V, k / p ^ j) + V := by
    calc
      ∑ j ∈ Finset.Icc 1 V, #{i ∈ Finset.Icc 1 k | p ^ j ∣ m + i}
          ≤ ∑ j ∈ Finset.Icc 1 V, (k / p ^ j + 1) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact card_Icc_filter_dvd_add_le (pow_pos hp.pos j) m k
      _ = (∑ j ∈ Finset.Icc 1 V, k / p ^ j) + ∑ _j ∈ Finset.Icc 1 V, 1 := Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.Icc 1 V, k / p ^ j) + V := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.mul_one]
          omega
  set B := max (Nat.log p k + 1) (V + 1)
  have hsub : Finset.Icc 1 V ⊆ Finset.Ico 1 B := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_Ico]
    exact ⟨hj.1, by omega⟩
  have hleg : ∑ j ∈ Finset.Icc 1 V, k / p ^ j ≤ (k)!.factorization p := by
    rw [Nat.factorization_factorial hp (by omega : Nat.log p k < B)]
    exact Finset.sum_le_sum_of_subset hsub
  rw [hW]
  exact hsum_le.trans (Nat.add_le_add_right hleg V)

/-- Prime valuation upper bound for `((m + k).choose m)`: for every prime `p`,
`((m + k).choose m).factorization p ≤ maxIntervalVal p m k`. -/
theorem choose_factorization_le_maxIntervalVal {p : ℕ} (hp : p.Prime) (m k : ℕ) :
    ((m + k).choose m).factorization p ≤ maxIntervalVal p m k := by
  rw [Nat.choose_symm_add]
  have hid := choose_factorization_add_factorial p m k
  have hbound := intervalProdVal_le_factorial_add_maxIntervalVal hp m k
  omega

/-- Reduction of binomial divisibility to the prime-by-prime bound
`maxIntervalVal p m k ≤ kappa p m`. If `maxIntervalVal p m k ≤ kappa p m` for all primes `p`,
then `(m + k).choose k ∣ (2 * m).choose m`. -/
theorem choose_dvd_of_forall_maxIntervalVal_le_kappa {m k : ℕ}
    (h : ∀ p : ℕ, p.Prime → maxIntervalVal p m k ≤ kappa p m) :
    (m + k).choose k ∣ (2 * m).choose m := by
  have hc1 : (m + k).choose k ≠ 0 := Nat.choose_ne_zero (Nat.le_add_left k m)
  have hc2 : (2 * m).choose m ≠ 0 := Nat.choose_ne_zero (by omega : m ≤ 2 * m)
  refine (Nat.factorization_prime_le_iff_dvd hc1 hc2).mp fun p hp ↦ ?_
  rw [← Nat.choose_symm_add]
  exact (choose_factorization_le_maxIntervalVal hp m k).trans (h p hp)

/-! ### The Large-Prime Range `p > 2 * k` -/

/-- Large prime lemma: if `p` is prime and `2 * k < p`, then for every `m : ℕ`,
`maxIntervalVal p m k ≤ kappa p m` and `intervalProdVal p m k = maxIntervalVal p m k`. -/
theorem large_prime_kappa_ge {p : ℕ} (hp : p.Prime) {m k : ℕ} (hpk : 2 * k < p) :
    maxIntervalVal p m k ≤ kappa p m ∧ intervalProdVal p m k = maxIntervalVal p m k := by
  have huniq : ∀ i₁ ∈ Finset.Icc 1 k, ∀ i₂ ∈ Finset.Icc 1 k,
      (m + i₁).factorization p ≠ 0 → (m + i₂).factorization p ≠ 0 → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ hf₁ hf₂
    obtain ⟨_, hi₁k⟩ := Finset.mem_Icc.mp hi₁
    obtain ⟨_, hi₂k⟩ := Finset.mem_Icc.mp hi₂
    have hd₁ : p ∣ m + i₁ := Nat.dvd_of_factorization_pos hf₁
    have hd₂ : p ∣ m + i₂ := Nat.dvd_of_factorization_pos hf₂
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · have hidvd : p ∣ i₂ - i₁ := by
        have hsub : (m + i₂) - (m + i₁) = i₂ - i₁ := by omega
        rw [← hsub]
        exact Nat.dvd_sub hd₂ hd₁
      have hle : p ≤ i₂ - i₁ := Nat.le_of_dvd (by omega) hidvd
      omega
    · exact heq
    · have hidvd : p ∣ i₁ - i₂ := by
        have hsub : (m + i₁) - (m + i₂) = i₁ - i₂ := by omega
        rw [← hsub]
        exact Nat.dvd_sub hd₁ hd₂
      have hle : p ≤ i₁ - i₂ := Nat.le_of_dvd (by omega) hidvd
      omega
  have heq : intervalProdVal p m k = maxIntervalVal p m k := by
    rw [intervalProdVal_eq_sum_factorization, maxIntervalVal_def]
    by_cases hex : ∃ i₀ ∈ Finset.Icc 1 k, (m + i₀).factorization p ≠ 0
    · obtain ⟨i₀, hi₀, hf₀⟩ := hex
      have hother : ∀ i ∈ Finset.Icc 1 k, i ≠ i₀ → (m + i).factorization p = 0 := by
        intro i hi hne
        by_contra hnz
        exact hne (huniq i hi i₀ hi₀ hnz hf₀)
      have hsum : ∑ i ∈ Finset.Icc 1 k, (m + i).factorization p = (m + i₀).factorization p :=
        Finset.sum_eq_single_of_mem i₀ hi₀ fun i hi hne ↦ hother i hi hne
      have hsup : (Finset.Icc 1 k).sup (fun i ↦ (m + i).factorization p) =
          (m + i₀).factorization p := by
        refine le_antisymm (Finset.sup_le fun i hi ↦ ?_)
          (Finset.le_sup (f := fun i ↦ (m + i).factorization p) hi₀)
        by_cases h : i = i₀
        · subst h; exact le_rfl
        · rw [hother i hi h]; exact Nat.zero_le _
      rw [hsum, hsup]
    · push Not at hex
      have hsum : ∑ i ∈ Finset.Icc 1 k, (m + i).factorization p = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hex i hi
      have hsup : (Finset.Icc 1 k).sup (fun i ↦ (m + i).factorization p) = 0 :=
        Nat.eq_zero_of_le_zero (Finset.sup_le fun i hi ↦ by rw [hex i hi])
      rw [hsum, hsup]
  refine ⟨?_, heq⟩
  set V := maxIntervalVal p m k
  rcases Nat.eq_zero_or_pos V with hV | hV
  · rw [hV]
    exact Nat.zero_le _
  · obtain ⟨i, hi1, hik, hVle⟩ := (le_maxIntervalVal_iff hV).mp le_rfl
    have hmi_ne : m + i ≠ 0 := by omega
    have hpow_dvd : p ^ V ∣ m + i := (hp.pow_dvd_iff_le_factorization hmi_ne).mpr hVle
    rw [kappa_eq_radixCarry hp m]
    set B := max (Nat.log p (m + m)) V + 1
    have hB : Nat.log p (m + m) < B := by omega
    rw [Nat.radixCarry_eq_card_Ico hp.two_le hB]
    have hcard : Finset.Icc 1 V ⊆ {j ∈ Finset.Ico 1 B | p ^ j ≤ m % p ^ j + m % p ^ j} := by
      intro j hj
      obtain ⟨hj1, hjV⟩ := Finset.mem_Icc.mp hj
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hj1, by omega⟩, ?_⟩
      set P := p ^ j
      have hpP : p ≤ P := by
        calc
          p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
      have h2iP : 2 * i < P := by omega
      have hdvdP : P ∣ m + i := (pow_dvd_pow p hjV).trans hpow_dvd
      obtain ⟨q, hq⟩ := hdvdP
      have hq0 : q ≠ 0 := by
        intro hq_zero
        rw [hq_zero, Nat.mul_zero] at hq
        omega
      obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      have hm_eq : m = P * q' + (P - i) := by
        rw [Nat.mul_succ] at hq
        omega
      have hmod : m % P = P - i := by
        rw [hm_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
    calc
      V = #(Finset.Icc 1 V) := by rw [Nat.card_Icc]; omega
      _ ≤ #{j ∈ Finset.Ico 1 B | p ^ j ≤ m % p ^ j + m % p ^ j} := Finset.card_le_card hcard

end Papers.arxiv_2601_07421
