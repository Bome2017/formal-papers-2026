module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Andrews, Manosij Ghosh Dastidar,
   "The Partition Pairing Theorems I", arXiv:2608.22291, https://arxiv.org/abs/2608.22291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Young.BoxGeneratingSeries
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2608_22291.Defs
public import Papers.arxiv_2608_22291.FinitePairingGF

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# The Partition Pairing Theorem, Joint Refinement, and Classical Specializations

This module formalizes the infinite pairing kernel product identity, the First Partition Pairing
Theorem, the Joint Pairing Theorem, the distinct-partition alternating-sum identity, and classical
specializations (Andrews--Deutsch, Bessenrodt, Euler, and Schmidt's theorem).

## Main declarations

- `pairingKernel`, `pairingKernelSeries`, `tendsto_finitePairingGF`,
  `tendsto_finitePairingGFSeries`, `pairingKernel_mul_qPochhammerInf`: the infinite pairing
  generating series, coefficientwise limits of the finite series, and the infinite $q$-Pochhammer
  product identity.
- `distinctAltSumSeries`, `distinctAltSumSeries_eq`, `distinctAltSumSeries_mul_qPochhammer`:
  generating series of distinct partitions with fixed alternating sum `pairingS`.
- `pairingKernel_self_mul_qPochhammerInf`, `pairingKernel_self_eq_lengthGenFun`,
  `card_filter_pairingIndex_eq_card_filter_length`: First Partition Pairing Theorem equating
  partitions of `n` with pairing index `k` and those with `k` parts.
- `pairingKernel_eq_evenOddGenFun`, `card_filter_pairingR_pairingS_eq`: Joint Pairing Theorem
  equating partitions with `(pairingR p, pairingS p) = (a, b)` and those with
  `(evenPartCount μ, oddPartCount μ) = (a, b)`.
- `andrews_deutsch_equidistribution`, `bessenrodt_odd_distinct_refinement`,
  `euler_distinct_eq_odds`, `oddIdxListSum`, `oddIndexedSum`, `schmidt_partition_count`,
  `card_sigma_distincts_oddIndexedSum_eq`: classical corollaries including Schmidt's theorem on
  odd-indexed parts of distinct partitions.

## Source correspondence

Formalizes Section "The partition pairing theorem" (First Partition Pairing Theorem, Joint Pairing
Theorem, and the remark on classical specializations) together with the alternating-sum
distinct-partition identity from Section "Simply paired partitions of negative pairing rank" of
`main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries

namespace Papers.arxiv_2608_22291

/-! ### Private Algebraic and Power-Series Helpers -/

private theorem coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {m n : ℕ}
    {f g : R⟦X⟧} (h : PowerSeries.X ^ (m + 1) ∣ f - g) (hn : n ≤ m) :
    f.coeff n = g.coeff n := by
  have hc := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_of_le hn)
  rw [map_sub, sub_eq_zero] at hc
  exact hc

private theorem map_qBinom_X_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d N t : ℕ) :
    PowerSeries.map φ (QAnalogue.qBinom (PowerSeries.X ^ d : R⟦X⟧) N t) =
      QAnalogue.qBinom (PowerSeries.X ^ d : S⟦X⟧) N t := by
  rw [QAnalogue.map_qBinom]; simp

private theorem qBinom_mul_qPochhammer_mul_qPochhammer {A : Type*} [CommRing A]
    (q : A) {N t : ℕ} (ht : t ≤ N) :
    QAnalogue.qBinom q N t * (TauCeti.qPochhammer q q t * TauCeti.qPochhammer q q (N - t)) =
      TauCeti.qPochhammer q q N := by
  have h1 : ∀ d, TauCeti.qPochhammer q q d = QAnalogue.qPochhammer q q d := fun _ ↦ rfl
  simp only [h1, QAnalogue.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  have hpow : (1 - q) ^ t * (1 - q) ^ (N - t) = (1 - q) ^ N := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  calc QAnalogue.qBinom q N t * ((1 - q) ^ t * QAnalogue.qFactorial q t *
          ((1 - q) ^ (N - t) * QAnalogue.qFactorial q (N - t)))
      = ((1 - q) ^ t * (1 - q) ^ (N - t)) *
          (QAnalogue.qBinom q N t * (QAnalogue.qFactorial q t * QAnalogue.qFactorial q (N - t))) :=
        by ring
    _ = (1 - q) ^ N * QAnalogue.qFactorial q N := by rw [hpow, QAnalogue.qBinom_mul_qFactorial q ht]

private theorem dvd_qPochhammer_sub_one {A : Type*} [CommRing A] (a q : A) (t : ℕ) :
    a ∣ TauCeti.qPochhammer a q t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [TauCeti.qPochhammer_succ, show TauCeti.qPochhammer a q t * (1 - a * q ^ t) - 1 =
      (TauCeti.qPochhammer a q t - 1) * (1 - a * q ^ t) - a * q ^ t by ring]
    exact dvd_sub (dvd_mul_of_dvd_left ih _) (dvd_mul_right a (q ^ t))

private theorem invQPochSeries_two_sub_prev {R : Type*} [CommRing R] (k : ℕ) :
    PowerSeries.X ^ (2 * (k + 1)) * PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ) =
      PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ) -
        PowerSeries.invQPochSeries R 2 (by decide) k := by
  have hk1 := PowerSeries.qPochhammer_mul_invQPochSeries R 2 (by decide)
    (Int.natCast_nonneg (k + 1))
  have hk := PowerSeries.qPochhammer_mul_invQPochSeries R 2 (by decide) (Int.natCast_nonneg k)
  simp only [Int.toNat_natCast] at hk1 hk
  have hsucc : TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (k + 1) =
      TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
        (1 - PowerSeries.X ^ (2 * (k + 1))) := by
    rw [TauCeti.qPochhammer_succ, show (PowerSeries.X ^ 2 : R⟦X⟧) * (PowerSeries.X ^ 2) ^ k =
      PowerSeries.X ^ (2 * (k + 1)) by ring]
  have hmul : (1 - PowerSeries.X ^ (2 * (k + 1))) *
      PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ) =
      PowerSeries.invQPochSeries R 2 (by decide) k := by
    calc (1 - PowerSeries.X ^ (2 * (k + 1))) *
          PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ)
        = (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) k *
              PowerSeries.invQPochSeries R 2 (by decide) k) *
            (1 - PowerSeries.X ^ (2 * (k + 1))) *
            PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ) := by rw [hk, one_mul]
      _ = (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (k + 1) *
              PowerSeries.invQPochSeries R 2 (by decide) (k + 1 : ℕ)) *
            PowerSeries.invQPochSeries R 2 (by decide) k := by rw [hsucc]; ring
      _ = PowerSeries.invQPochSeries R 2 (by decide) k := by rw [hk1, one_mul]
  rw [sub_mul, one_mul] at hmul
  rw [← hmul]; ring

/-! ### Infinite Pairing Kernel and Distinct-Partition Alternating-Sum Series -/

/-- The unrestricted bivariate pairing generating function
`∑_{λ} y ^ r(λ) * z ^ s(λ) * q ^ |λ|` in `R⟦X⟧`. -/
noncomputable def pairingKernel {R : Type*} [CommRing R] (y z : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ p : Nat.Partition n, y ^ pairingR p * z ^ pairingS p

/-- Definitional unfolding of `pairingKernel`. -/
theorem pairingKernel_def {R : Type*} [CommRing R] (y z : R) :
    pairingKernel y z =
      PowerSeries.mk fun n ↦ ∑ p : Nat.Partition n, y ^ pairingR p * z ^ pairingS p := rfl

/-- Coefficient extraction for `pairingKernel`. -/
@[simp, grind =] theorem coeff_pairingKernel {R : Type*} [CommRing R] (y z : R) (n : ℕ) :
    (pairingKernel y z).coeff n = ∑ p : Nat.Partition n, y ^ pairingR p * z ^ pairingS p :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `pairingKernel y z` is `1`. -/
@[simp] theorem constantCoeff_pairingKernel {R : Type*} [CommRing R] (y z : R) :
    (pairingKernel y z).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_pairingKernel, Fintype.sum_unique]; simp

/-- Ring homomorphisms commute coefficientwise with `pairingKernel`. -/
@[simp] theorem map_pairingKernel {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (y z : R) : PowerSeries.map φ (pairingKernel y z) = pairingKernel (φ y) (φ z) := by
  ext n; simp [map_sum]

/-- Series-weighted variant of `pairingKernel` taking `y z : R⟦X⟧`. -/
noncomputable def pairingKernelSeries {R : Type*} [CommRing R] (y z : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ ∑ n ∈ Finset.range (k + 1), PowerSeries.coeff (k - n)
    (∑ p : Nat.Partition n, y ^ pairingR p * z ^ pairingS p)

/-- Definitional unfolding of `pairingKernelSeries`. -/
theorem pairingKernelSeries_def {R : Type*} [CommRing R] (y z : R⟦X⟧) :
    pairingKernelSeries y z = PowerSeries.mk fun k ↦ ∑ n ∈ Finset.range (k + 1),
      PowerSeries.coeff (k - n) (∑ p : Nat.Partition n, y ^ pairingR p * z ^ pairingS p) := rfl

/-- Coefficient extraction for `pairingKernelSeries`. -/
@[simp, grind =] theorem coeff_pairingKernelSeries {R : Type*} [CommRing R] (y z : R⟦X⟧)
    (k : ℕ) : (pairingKernelSeries y z).coeff k = ∑ n ∈ Finset.range (k + 1),
      PowerSeries.coeff (k - n) (∑ p : Nat.Partition n, y ^ pairingR p * z ^ pairingS p) :=
  PowerSeries.coeff_mk k _

/-- Evaluating `pairingKernelSeries` at constant series `C y` and `C z` recovers `pairingKernel`. -/
@[simp] theorem pairingKernelSeries_C_C {R : Type*} [CommRing R] (y z : R) :
    pairingKernelSeries (PowerSeries.C y) (PowerSeries.C z) = pairingKernel y z := by
  ext k; rw [coeff_pairingKernelSeries, coeff_pairingKernel, Finset.sum_eq_single k]
  · simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_sum, map_mul, map_pow,
      PowerSeries.constantCoeff_C]
  · intro n hn _
    have hne : k - n ≠ 0 := by rw [Finset.mem_range] at hn; omega
    simp_rw [← map_pow, ← map_mul, ← map_sum, PowerSeries.coeff_C_of_ne_zero hne]
  · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))

private theorem restricted_eq_univ_of_le {n N : ℕ} (hn : n ≤ N) :
    Nat.Partition.restricted n (· ≤ N) = Finset.univ := by
  ext p; simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  intro a ha; exact (Nat.Partition.le_of_mem_parts ha).trans hn

/-- For `n ≤ N`, the `n`-th coefficient of `finitePairingGF N y z` equals that of
`pairingKernel y z`. -/
theorem coeff_finitePairingGF_eq_pairingKernel_of_le {R : Type*} [CommRing R] {n N : ℕ}
    (hn : n ≤ N) (y z : R) :
    (finitePairingGF N y z).coeff n = (pairingKernel y z).coeff n := by
  rw [coeff_finitePairingGF, coeff_pairingKernel, restricted_eq_univ_of_le hn]

/-- For `k ≤ N`, the `k`-th coefficient of `finitePairingGFSeries N y z` equals that of
`pairingKernelSeries y z`. -/
theorem coeff_finitePairingGFSeries_eq_pairingKernelSeries_of_le {R : Type*} [CommRing R]
    {k N : ℕ} (hk : k ≤ N) (y z : R⟦X⟧) :
    (finitePairingGFSeries N y z).coeff k = (pairingKernelSeries y z).coeff k := by
  rw [coeff_finitePairingGFSeries, coeff_pairingKernelSeries]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnle : n ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hk
  rw [restricted_eq_univ_of_le hnle]

section WithPiTopology

open scoped PowerSeries.WithPiTopology

/-- `finitePairingGF N y z` converges to `pairingKernel y z` in `PowerSeries.WithPiTopology`. -/
theorem tendsto_finitePairingGF {R : Type*} [CommRing R] [TopologicalSpace R] (y z : R) :
    Filter.Tendsto (fun N ↦ finitePairingGF N y z) Filter.atTop (nhds (pairingKernel y z)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  exact tendsto_atTop_of_eventually_const fun N (hN : n ≤ N) ↦
    coeff_finitePairingGF_eq_pairingKernel_of_le hN y z

/-- `finitePairingGFSeries N y z` converges to `pairingKernelSeries y z` in
`PowerSeries.WithPiTopology`. -/
theorem tendsto_finitePairingGFSeries {R : Type*} [CommRing R] [TopologicalSpace R]
    (y z : R⟦X⟧) :
    Filter.Tendsto (fun N ↦ finitePairingGFSeries N y z) Filter.atTop
      (nhds (pairingKernelSeries y z)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro k
  exact tendsto_atTop_of_eventually_const fun N (hN : k ≤ N) ↦
    coeff_finitePairingGFSeries_eq_pairingKernelSeries_of_le hN y z

private theorem X_pow_dvd_qBinom_X_sq_sub_invQPochSeries {R : Type*} [CommRing R]
    {N t : ℕ} (ht : t ≤ N) :
    PowerSeries.X ^ (2 * (N - t + 1)) ∣
      QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t -
        PowerSeries.invQPochSeries R 2 (by decide) t := by
  have hmul := qBinom_mul_qPochhammer_mul_qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) ht
  have hadd : TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) N =
      TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (N - t) *
        TauCeti.qPochhammer ((PowerSeries.X ^ 2) * (PowerSeries.X ^ 2) ^ (N - t))
          (PowerSeries.X ^ 2) t := by
    conv_lhs => rw [show N = (N - t) + t by omega, TauCeti.qPochhammer_add]
  rw [hadd] at hmul
  have hc1 := PowerSeries.constantCoeff_qPochhammer_X_pow_self R (d := 2) (by decide) (N - t)
  set invNt := (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2)
    (N - t)).invOfUnit 1
  have hcancel : QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t *
      TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) t =
      TauCeti.qPochhammer ((PowerSeries.X ^ 2) * (PowerSeries.X ^ 2) ^ (N - t))
        (PowerSeries.X ^ 2) t := by
    have h2 : TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (N - t) *
        invNt = 1 := PowerSeries.mul_invOfUnit _ 1 hc1
    calc QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t *
          TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) t
        = (QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t *
            (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) t *
              TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (N - t))) *
            invNt := by rw [mul_assoc _ _ invNt, mul_assoc _ _ invNt, h2, mul_one]
      _ = (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (N - t) *
            TauCeti.qPochhammer ((PowerSeries.X ^ 2) * (PowerSeries.X ^ 2) ^ (N - t))
              (PowerSeries.X ^ 2) t) * invNt := by rw [hmul]
      _ = TauCeti.qPochhammer ((PowerSeries.X ^ 2) * (PowerSeries.X ^ 2) ^ (N - t))
            (PowerSeries.X ^ 2) t *
            (TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) (N - t) *
              invNt) := by ring
      _ = TauCeti.qPochhammer ((PowerSeries.X ^ 2) * (PowerSeries.X ^ 2) ^ (N - t))
            (PowerSeries.X ^ 2) t := by rw [h2, mul_one]
  have hdvd : PowerSeries.X ^ (2 * (N - t + 1)) ∣
      QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t *
        TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) t - 1 := by
    rw [hcancel, show (PowerSeries.X ^ 2 : R⟦X⟧) * (PowerSeries.X ^ 2) ^ (N - t) =
      PowerSeries.X ^ (2 * (N - t + 1)) by ring]
    exact dvd_qPochhammer_sub_one _ _ _
  have hinv := dvd_mul_of_dvd_left hdvd (PowerSeries.invQPochSeries R 2 (by decide) t)
  have hprod := PowerSeries.qPochhammer_mul_invQPochSeries R 2 (by decide) (Int.natCast_nonneg t)
  rw [Int.toNat_natCast] at hprod
  rwa [sub_mul, one_mul, mul_assoc, hprod, mul_one] at hinv

private theorem X_pow_dvd_qPochhammer_mul_sum_invQPochSeries_sub_one {R : Type*} [CommRing R]
    {a : R⟦X⟧} (ha : PowerSeries.constantCoeff a = 0) (M : ℕ) :
    PowerSeries.X ^ (M + 1) ∣
      TauCeti.qPochhammer a (PowerSeries.X ^ 2) (M + 1) *
        (∑ m ∈ Finset.range (M + 1),
          a ^ m * PowerSeries.invQPochSeries R 2 (by decide) m) - 1 := by
  let S (b : R⟦X⟧) :=
    ∑ m ∈ Finset.range (M + 1), b ^ m * PowerSeries.invQPochSeries R 2 (by decide) m
  have hstep : ∀ (b : R⟦X⟧), PowerSeries.constantCoeff b = 0 →
      PowerSeries.X ^ (M + 1) ∣ (1 - b) * S b - S (b * PowerSeries.X ^ 2) := by
    intro b hb
    have hmul : (1 - b) * S b =
        1 + (∑ m ∈ Finset.range M,
          b ^ (m + 1) * (PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ) -
            PowerSeries.invQPochSeries R 2 (by decide) m)) -
          b ^ (M + 1) * PowerSeries.invQPochSeries R 2 (by decide) M := by
      rw [sub_mul, one_mul]
      have h1 : S b = 1 + ∑ m ∈ Finset.range M,
          b ^ (m + 1) * PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ) := by
        simp only [S, Finset.sum_range_succ', pow_zero, Nat.cast_zero,
          PowerSeries.invQPochSeries_zero, mul_one, add_comm]
      have h2 : b * S b = (∑ m ∈ Finset.range M,
          b ^ (m + 1) * PowerSeries.invQPochSeries R 2 (by decide) m) +
          b ^ (M + 1) * PowerSeries.invQPochSeries R 2 (by decide) M := by
        dsimp only [S]
        rw [Finset.mul_sum, Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [pow_succ']; ring
        · rw [pow_succ', mul_assoc]
      rw [h2, h1]
      have hsub :
          ∑ m ∈ Finset.range M, b ^ (m + 1) *
              (PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ) -
                PowerSeries.invQPochSeries R 2 (by decide) m) =
            (∑ m ∈ Finset.range M,
                b ^ (m + 1) * PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ)) -
              ∑ m ∈ Finset.range M,
                b ^ (m + 1) * PowerSeries.invQPochSeries R 2 (by decide) m := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hsub]; ring
    have hsum_eq :
        1 + ∑ m ∈ Finset.range M,
          b ^ (m + 1) * (PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ) -
            PowerSeries.invQPochSeries R 2 (by decide) m) =
        S (b * PowerSeries.X ^ 2) := by
      have htail : S (b * PowerSeries.X ^ 2) = 1 + ∑ m ∈ Finset.range M,
          (b * PowerSeries.X ^ 2) ^ (m + 1) *
            PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ) := by
        simp only [S, Finset.sum_range_succ', pow_zero, Nat.cast_zero,
          PowerSeries.invQPochSeries_zero, mul_one, add_comm]
      rw [htail]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← invQPochSeries_two_sub_prev, mul_pow, ← pow_mul]
      ring
    rw [hmul, hsum_eq, sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hb) _) _)
  have hind : ∀ k : ℕ, PowerSeries.X ^ (M + 1) ∣
      TauCeti.qPochhammer a (PowerSeries.X ^ 2) k * S a -
        S (a * (PowerSeries.X ^ 2) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk0 : PowerSeries.constantCoeff (a * (PowerSeries.X ^ 2) ^ k) = 0 := by simp [ha]
      have h1 := dvd_mul_of_dvd_right ih (1 - a * (PowerSeries.X ^ 2) ^ k)
      have h2 := hstep (a * (PowerSeries.X ^ 2) ^ k) hk0
      have hadd := dvd_add h1 h2
      have hleft : (1 - a * (PowerSeries.X ^ 2) ^ k) *
            (TauCeti.qPochhammer a (PowerSeries.X ^ 2) k * S a -
              S (a * (PowerSeries.X ^ 2) ^ k)) +
            ((1 - a * (PowerSeries.X ^ 2) ^ k) * S (a * (PowerSeries.X ^ 2) ^ k) -
              S (a * (PowerSeries.X ^ 2) ^ k * PowerSeries.X ^ 2)) =
          TauCeti.qPochhammer a (PowerSeries.X ^ 2) (k + 1) * S a -
            S (a * (PowerSeries.X ^ 2) ^ (k + 1)) := by
        rw [TauCeti.qPochhammer_succ, show a * (PowerSeries.X ^ 2) ^ (k + 1) =
          a * (PowerSeries.X ^ 2) ^ k * PowerSeries.X ^ 2 by rw [pow_succ, mul_assoc]]
        ring
      rwa [hleft] at hadd
  have hS_tail : PowerSeries.X ^ (M + 1) ∣ S (a * (PowerSeries.X ^ 2) ^ (M + 1)) - 1 := by
    have hsplit : S (a * (PowerSeries.X ^ 2) ^ (M + 1)) - 1 =
        ∑ m ∈ Finset.range M, (a * (PowerSeries.X ^ 2) ^ (M + 1)) ^ (m + 1) *
          PowerSeries.invQPochSeries R 2 (by decide) (m + 1 : ℕ) := by
      simp only [S, Finset.sum_range_succ', pow_zero, Nat.cast_zero,
        PowerSeries.invQPochSeries_zero, mul_one, add_sub_cancel_right]
    rw [hsplit]
    refine Finset.dvd_sum fun m _ ↦ dvd_mul_of_dvd_left ?_ _
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
    have hle : M + 1 ≤ 2 * (M + 1) * (m + 1) := by
      have : 1 ≤ 2 * (m + 1) := by omega
      nlinarith
    exact dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X hle) _
  have htotal := dvd_add (hind (M + 1)) hS_tail
  rwa [show TauCeti.qPochhammer a (PowerSeries.X ^ 2) (M + 1) * S a -
      S (a * (PowerSeries.X ^ 2) ^ (M + 1)) +
      (S (a * (PowerSeries.X ^ 2) ^ (M + 1)) - 1) =
    TauCeti.qPochhammer a (PowerSeries.X ^ 2) (M + 1) * S a - 1 by ring] at htotal

private theorem coeff_tprod_one_sub_mul_pow_eq_qPochhammer {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (a : R⟦X⟧) (n : ℕ) :
    PowerSeries.X ^ (n + 1) ∣
      (∏' j : ℕ, (1 - a * (PowerSeries.X ^ 2) ^ j)) -
        TauCeti.qPochhammer a (PowerSeries.X ^ 2) (n + 1) := by
  have hprod := PowerSeries.hasProd_one_sub_mul_pow a (q := (PowerSeries.X ^ 2 : R⟦X⟧)) (by simp)
  rw [PowerSeries.X_pow_dvd_iff]; intro k hk
  rw [map_sub, hprod.tprod_eq, PowerSeries.coeff_mk, sub_eq_zero, TauCeti.qPochhammer_def]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (by omega : k + 1 ≤ n + 1)) fun j hj ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
  rw [sub_sub_cancel_left]
  refine dvd_neg.mpr (dvd_mul_of_dvd_right ?_ a)
  rw [← pow_mul]
  exact pow_dvd_pow PowerSeries.X (by omega)

/-- Product identity for `pairingKernel y z` in `PowerSeries.WithPiTopology` over any Hausdorff
commutative topological ring `R`:
`P(y, z, q) * (yq^2; q^2)_∞ * (zq; q^2)_∞ = 1`. -/
theorem pairingKernel_mul_qPochhammerInf {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (y z : R) :
    pairingKernel y z *
      ((∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
        (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1)))) = 1 := by
  ext n
  have h1 : ∀ j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)) : R⟦X⟧) =
      1 - (PowerSeries.C y * PowerSeries.X ^ 2) * (PowerSeries.X ^ 2) ^ j := by
    intro j; rw [← pow_mul, mul_assoc, ← pow_add, show 2 + 2 * j = 2 * (j + 1) by omega]
  have h2 : ∀ j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1) : R⟦X⟧) =
      1 - (PowerSeries.C z * PowerSeries.X) * (PowerSeries.X ^ 2) ^ j := by
    intro j; rw [← pow_mul, mul_assoc, ← pow_succ']
  simp_rw [h1, h2]
  let ay : R⟦X⟧ := PowerSeries.C y * PowerSeries.X ^ 2
  let az : R⟦X⟧ := PowerSeries.C z * PowerSeries.X
  have hay : PowerSeries.constantCoeff ay = 0 := by simp [ay]
  have haz : PowerSeries.constantCoeff az = 0 := by simp [az]
  have hkernel : PowerSeries.X ^ (n + 1) ∣
      pairingKernel y z - finitePairingGF (2 * n) y z := by
    rw [PowerSeries.X_pow_dvd_iff]; intro k hk
    rw [map_sub, coeff_finitePairingGF_eq_pairingKernel_of_le (by omega) y z, sub_self]
  have hfin : PowerSeries.X ^ (n + 1) ∣
      finitePairingGF (2 * n) y z -
        (∑ m ∈ Finset.range (n + 1), ay ^ m * PowerSeries.invQPochSeries R 2 (by decide) m) *
          (∑ t ∈ Finset.range (n + 1), az ^ t * PowerSeries.invQPochSeries R 2 (by decide) t) := by
    rw [finite_pairing_gf_formula]
    have hprod_sum :
        (∑ m ∈ Finset.range (n + 1), ay ^ m * PowerSeries.invQPochSeries R 2 (by decide) m) *
          (∑ t ∈ Finset.range (n + 1), az ^ t * PowerSeries.invQPochSeries R 2 (by decide) t) =
          ∑ m ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1),
            PowerSeries.C (y ^ m * z ^ t) * PowerSeries.X ^ (2 * m + t) *
              PowerSeries.invQPochSeries R 2 (by decide) m *
              PowerSeries.invQPochSeries R 2 (by decide) t := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [ay, az, mul_pow, ← pow_mul, map_mul, map_pow]; ring
    rw [hprod_sum]
    have hsplit1 :
        ∑ m ∈ Finset.range (2 * n + 1), ∑ t ∈ Finset.range (2 * n + 1),
            PowerSeries.C (y ^ m * z ^ t) * PowerSeries.X ^ (2 * m + t) *
              PowerSeries.invQPochSeries R 2 (by decide) m *
              QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (2 * n) t =
          (∑ m ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (2 * n + 1),
              PowerSeries.C (y ^ m * z ^ t) * PowerSeries.X ^ (2 * m + t) *
                PowerSeries.invQPochSeries R 2 (by decide) m *
                QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (2 * n) t) +
            ∑ m ∈ Finset.Ico (n + 1) (2 * n + 1), ∑ t ∈ Finset.range (2 * n + 1),
              PowerSeries.C (y ^ m * z ^ t) * PowerSeries.X ^ (2 * m + t) *
                PowerSeries.invQPochSeries R 2 (by decide) m *
                QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (2 * n) t := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ 2 * n + 1)]
    rw [hsplit1]
    have hsplit2 :
        ∑ m ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (2 * n + 1),
            PowerSeries.C (y ^ m * z ^ t) * PowerSeries.X ^ (2 * m + t) *
              PowerSeries.invQPochSeries R 2 (by decide) m *
              QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (2 * n) t =
          (∑ m ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1),
              PowerSeries.C (y ^ m * z ^ t) * PowerSeries.X ^ (2 * m + t) *
                PowerSeries.invQPochSeries R 2 (by decide) m *
                QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (2 * n) t) +
            ∑ m ∈ Finset.range (n + 1), ∑ t ∈ Finset.Ico (n + 1) (2 * n + 1),
              PowerSeries.C (y ^ m * z ^ t) * PowerSeries.X ^ (2 * m + t) *
                PowerSeries.invQPochSeries R 2 (by decide) m *
                QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) (2 * n) t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ 2 * n + 1)]
    rw [hsplit2, add_sub_right_comm, add_sub_right_comm]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun m _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun t ht ↦ ?_
      have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ?_ _
      exact (pow_dvd_pow PowerSeries.X (by omega : n + 1 ≤ 2 * (2 * n - t + 1))).trans
        (X_pow_dvd_qBinom_X_sq_sub_invQPochSeries (by omega : t ≤ 2 * n))
    · refine Finset.dvd_sum fun m _ ↦ Finset.dvd_sum fun t ht ↦ ?_
      have htn : n + 1 ≤ t := (Finset.mem_Ico.mp ht).1
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow PowerSeries.X (by omega : n + 1 ≤ 2 * m + t)) _) _) _
    · refine Finset.dvd_sum fun m hm ↦ Finset.dvd_sum fun t _ ↦ ?_
      have hmn : n + 1 ≤ m := (Finset.mem_Ico.mp hm).1
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_pow PowerSeries.X (by omega : n + 1 ≤ 2 * m + t)) _) _) _
  have hK := dvd_add hkernel hfin
  rw [sub_add_sub_cancel] at hK
  set Sy := ∑ m ∈ Finset.range (n + 1), ay ^ m * PowerSeries.invQPochSeries R 2 (by decide) m
  set Sz := ∑ t ∈ Finset.range (n + 1), az ^ t * PowerSeries.invQPochSeries R 2 (by decide) t
  set Qy := TauCeti.qPochhammer ay (PowerSeries.X ^ 2) (n + 1)
  set Qz := TauCeti.qPochhammer az (PowerSeries.X ^ 2) (n + 1)
  set Py := ∏' j : ℕ, (1 - ay * (PowerSeries.X ^ 2) ^ j)
  set Pz := ∏' j : ℕ, (1 - az * (PowerSeries.X ^ 2) ^ j)
  have hPy := coeff_tprod_one_sub_mul_pow_eq_qPochhammer ay n
  have hPz := coeff_tprod_one_sub_mul_pow_eq_qPochhammer az n
  have hSy := X_pow_dvd_qPochhammer_mul_sum_invQPochSeries_sub_one hay n
  have hSz := X_pow_dvd_qPochhammer_mul_sum_invQPochSeries_sub_one haz n
  have hP_dvd : PowerSeries.X ^ (n + 1) ∣ Py * Pz - Qy * Qz := by
    rw [show Py * Pz - Qy * Qz = (Py - Qy) * Pz + Qy * (Pz - Qz) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hPy _) (dvd_mul_of_dvd_right hPz _)
  have hQS : PowerSeries.X ^ (n + 1) ∣ (Qy * Sy) * (Qz * Sz) - 1 := by
    rw [show (Qy * Sy) * (Qz * Sz) - 1 = (Qy * Sy - 1) * (Qz * Sz) + (Qz * Sz - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hSy _) hSz
  have hmain : PowerSeries.X ^ (n + 1) ∣ pairingKernel y z * (Py * Pz) - 1 := by
    rw [show pairingKernel y z * (Py * Pz) - 1 =
      (pairingKernel y z - Sy * Sz) * (Py * Pz) +
        (Sy * Sz) * (Py * Pz - Qy * Qz) + ((Qy * Sy) * (Qz * Sz) - 1) by ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left hK _) (dvd_mul_of_dvd_right hP_dvd _)) hQS
  exact coeff_eq_of_X_pow_dvd_sub hmain le_rfl

end WithPiTopology

/-- The generating series `∑_{δ distinct} [s(δ) = t] q ^ |δ|` in `R⟦X⟧`. -/
noncomputable def distinctAltSumSeries (R : Type*) [CommRing R] (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ((Finset.univ.filter fun δ : Nat.Partition n ↦
      δ ∈ Nat.Partition.distincts n ∧ pairingS δ = t).card : R)

/-- Definitional unfolding of `distinctAltSumSeries`. -/
theorem distinctAltSumSeries_def (R : Type*) [CommRing R] (t : ℕ) :
    distinctAltSumSeries R t = PowerSeries.mk fun n ↦
      ((Finset.univ.filter fun δ : Nat.Partition n ↦
        δ ∈ Nat.Partition.distincts n ∧ pairingS δ = t).card : R) := rfl

/-- Coefficient extraction for `distinctAltSumSeries`. -/
@[simp, grind =] theorem coeff_distinctAltSumSeries (R : Type*) [CommRing R] (t n : ℕ) :
    (distinctAltSumSeries R t).coeff n =
      ((Finset.univ.filter fun δ : Nat.Partition n ↦
        δ ∈ Nat.Partition.distincts n ∧ pairingS δ = t).card : R) :=
  PowerSeries.coeff_mk n _

/-- Exact product formula `distinctAltSumSeries R t = X ^ t * invQPochSeries R 2 _ t`. -/
theorem distinctAltSumSeries_eq (R : Type*) [CommRing R] (t : ℕ) :
    distinctAltSumSeries R t =
      PowerSeries.X ^ t * PowerSeries.invQPochSeries R 2 (by decide) t := by
  ext n
  let N := max n t + n
  have hnN : n ≤ N := le_trans (le_max_left n t) (Nat.le_add_right _ n)
  have htN : t ≤ N := le_trans (le_max_right n t) (Nat.le_add_right _ n)
  have hfin := congrArg (PowerSeries.coeff n)
    (finite_pairing_gf_formula (R := Polynomial R) N 0 Polynomial.X)
  rw [coeff_finitePairingGF, restricted_eq_univ_of_le hnN] at hfin
  have hlhs_poly : (∑ p : Nat.Partition n, (0 : Polynomial R) ^ pairingR p *
        Polynomial.X ^ pairingS p).coeff t =
      (distinctAltSumSeries R t).coeff n := by
    rw [coeff_distinctAltSumSeries, Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases Nat.eq_zero_or_pos (pairingR p) with h0 | hpos
    · have hdist : p ∈ Nat.Partition.distincts n := pairingR_eq_zero_iff.mp h0
      rw [h0, pow_zero, one_mul, Polynomial.coeff_X_pow]
      by_cases hs : pairingS p = t
      · simp [hdist, hs]
      · simp [hs, Ne.symm hs]
    · have hndist : p ∉ Nat.Partition.distincts n := mt pairingR_eq_zero_iff.mpr hpos.ne'
      rw [zero_pow hpos.ne', zero_mul, Polynomial.coeff_zero]
      simp [hndist]
  have hrhs_m0 :
      (∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          PowerSeries.C ((0 : Polynomial R) ^ m * Polynomial.X ^ k) * PowerSeries.X ^ (2 * m + k) *
            PowerSeries.invQPochSeries (Polynomial R) 2 (by decide) m *
            QAnalogue.qBinom (PowerSeries.X ^ 2 : (Polynomial R)⟦X⟧) N k) =
        ∑ k ∈ Finset.range (N + 1),
          PowerSeries.C (Polynomial.X ^ k : Polynomial R) *
            PowerSeries.map Polynomial.C
              (PowerSeries.X ^ k * QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N k) := by
    rw [Finset.sum_range_succ']
    have hrest :
        ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range (N + 1),
            PowerSeries.C ((0 : Polynomial R) ^ (m + 1) * Polynomial.X ^ k) *
              PowerSeries.X ^ (2 * (m + 1) + k) *
              PowerSeries.invQPochSeries (Polynomial R) 2 (by decide) (m + 1 : ℕ) *
              QAnalogue.qBinom (PowerSeries.X ^ 2 : (Polynomial R)⟦X⟧) N k = 0 :=
      Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp
    rw [hrest, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [pow_zero, one_mul, mul_zero, zero_add, Nat.cast_zero,
      PowerSeries.invQPochSeries_zero, mul_one, map_mul, map_pow, PowerSeries.map_X,
      map_qBinom_X_pow]
    ring
  rw [hrhs_m0, map_sum] at hfin
  have hrhs_poly :
      (∑ k ∈ Finset.range (N + 1), PowerSeries.coeff n
          (PowerSeries.C (Polynomial.X ^ k : Polynomial R) *
            PowerSeries.map Polynomial.C
              (PowerSeries.X ^ k * QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N k))).coeff t =
        (PowerSeries.X ^ t * QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t).coeff n := by
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single t]
    · rw [mul_comm, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro k _ hkt
      rw [mul_comm, Polynomial.coeff_C_mul_X_pow, ite_eq_right hkt.symm]
    · intro ht_not; exact False.elim (ht_not (Finset.mem_range.mpr (Nat.lt_succ_of_le htN)))
  have hfin_poly := congrArg (fun p : Polynomial R ↦ p.coeff t) hfin
  rw [hlhs_poly, hrhs_poly] at hfin_poly
  have hdvd : PowerSeries.X ^ (n + 1) ∣
      PowerSeries.X ^ t * QAnalogue.qBinom (PowerSeries.X ^ 2 : R⟦X⟧) N t -
        PowerSeries.X ^ t * PowerSeries.invQPochSeries R 2 (by decide) t := by
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    exact (pow_dvd_pow PowerSeries.X (by omega : n + 1 ≤ 2 * (N - t + 1))).trans
      (X_pow_dvd_qBinom_X_sq_sub_invQPochSeries htN)
  rw [hfin_poly]
  exact coeff_eq_of_X_pow_dvd_sub hdvd le_rfl

/-- Denominator-cleared identity `distinctAltSumSeries R t * (q^2; q^2)_t = q^t`. -/
theorem distinctAltSumSeries_mul_qPochhammer (R : Type*) [CommRing R] (t : ℕ) :
    distinctAltSumSeries R t *
        TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) t =
      PowerSeries.X ^ t := by
  have h := PowerSeries.invQPochSeries_mul_qPochhammer R 2 (by decide) (Int.natCast_nonneg t)
  rw [Int.toNat_natCast] at h
  rw [distinctAltSumSeries_eq, mul_assoc, h, mul_one]

/-! ### First Partition Pairing Theorem and Joint Pairing Theorem -/

private theorem prod_even_odd_weight_eq {R : Type*} [CommRing R] (y z : R) {n : ℕ}
    (μ : Nat.Partition n) :
    μ.parts.toFinsupp.prod (fun i c ↦ (if Even i then y else z) ^ c) =
      y ^ evenPartCount μ * z ^ oddPartCount μ := by
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  simp_rw [Multiset.toFinsupp_apply]
  have hsplit := Finset.prod_filter_mul_prod_filter_not μ.parts.toFinset Even
    (fun i ↦ (if Even i then y else z) ^ μ.parts.count i)
  rw [← hsplit]
  have hsum_filter (P : ℕ → Prop) [DecidablePred P] :
      ∑ i ∈ μ.parts.toFinset.filter P, μ.parts.count i = (μ.parts.filter P).card := by
    have hsub : ∀ a ∈ μ.parts.filter P, a ∈ μ.parts.toFinset.filter P := by simp
    rw [← Multiset.sum_count_eq_card hsub]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact (Multiset.count_filter_of_pos (Finset.mem_filter.mp hi).2).symm
  have h1 : ∏ i ∈ μ.parts.toFinset.filter Even,
        (if Even i then y else z) ^ μ.parts.count i = y ^ evenPartCount μ := by
    rw [Finset.prod_congr rfl (fun i hi ↦ by rw [ite_eq_left (Finset.mem_filter.mp hi).2]),
      Finset.prod_pow_eq_pow_sum, evenPartCount_def, hsum_filter]
  have h2 : ∏ i ∈ μ.parts.toFinset.filter (fun i ↦ ¬ Even i),
        (if Even i then y else z) ^ μ.parts.count i = z ^ oddPartCount μ := by
    rw [Finset.prod_congr rfl (fun i hi ↦ by rw [ite_eq_right (Finset.mem_filter.mp hi).2]),
      Finset.prod_pow_eq_pow_sum, oddPartCount_def]
    have hflt : μ.parts.filter Odd = μ.parts.filter fun i ↦ ¬ Even i :=
      Multiset.filter_congr fun i _ ↦ by simp [Nat.not_even_iff_odd]
    rw [hflt, hsum_filter]
  rw [h1, h2]

section WithPiTopologyPairing

open scoped PowerSeries.WithPiTopology

private theorem prod_range_two_mul {M : Type*} [CommMonoid M] (g : ℕ → M) (m : ℕ) :
    ∏ i ∈ Finset.range (2 * m), g i =
      (∏ j ∈ Finset.range m, g (2 * j + 1)) * (∏ j ∈ Finset.range m, g (2 * j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ]
    ac_rfl

private theorem tprod_even_mul_tprod_odd_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (y z : R) :
    (∏' j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)))) *
        (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1))) =
      ∏' i : ℕ, (1 - PowerSeries.C (if Even (i + 1) then y else z) * PowerSeries.X ^ (i + 1)) := by
  let g : ℕ → R⟦X⟧ := fun i ↦
    1 - PowerSeries.C (if Even (i + 1) then y else z) * PowerSeries.X ^ (i + 1)
  have hg_dvd : ∀ m i, i ∉ Finset.range m → PowerSeries.X ^ (m + 1) ∣ g i - 1 := by
    intro m i hi
    have hmi : m ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    rw [show g i - 1 = -(PowerSeries.C (if Even (i + 1) then y else z) *
      PowerSeries.X ^ (i + 1)) by simp [g]]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _)
  have hg_tprod : ∏' i : ℕ, g i =
      PowerSeries.mk fun k ↦ (∏ i ∈ Finset.range k, g i).coeff k :=
    (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range hg_dvd).tprod_eq
  ext n
  have h1 : ∀ j : ℕ, (1 - PowerSeries.C y * PowerSeries.X ^ (2 * (j + 1)) : R⟦X⟧) =
      1 - (PowerSeries.C y * PowerSeries.X ^ 2) * (PowerSeries.X ^ 2) ^ j := by
    intro j; rw [← pow_mul, mul_assoc, ← pow_add, show 2 + 2 * j = 2 * (j + 1) by omega]
  have h2 : ∀ j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1) : R⟦X⟧) =
      1 - (PowerSeries.C z * PowerSeries.X) * (PowerSeries.X ^ 2) ^ j := by
    intro j; rw [← pow_mul, mul_assoc, ← pow_succ']
  simp_rw [h1, h2]
  let ay : R⟦X⟧ := PowerSeries.C y * PowerSeries.X ^ 2
  let az : R⟦X⟧ := PowerSeries.C z * PowerSeries.X
  have hPy := coeff_tprod_one_sub_mul_pow_eq_qPochhammer ay n
  have hPz := coeff_tprod_one_sub_mul_pow_eq_qPochhammer az n
  set Py := ∏' j : ℕ, (1 - ay * (PowerSeries.X ^ 2) ^ j)
  set Pz := ∏' j : ℕ, (1 - az * (PowerSeries.X ^ 2) ^ j)
  set Qy := TauCeti.qPochhammer ay (PowerSeries.X ^ 2) (n + 1)
  set Qz := TauCeti.qPochhammer az (PowerSeries.X ^ 2) (n + 1)
  have hQg : ∏ i ∈ Finset.range (2 * (n + 1)), g i = Qy * Qz := by
    rw [prod_range_two_mul]
    congr 1
    · dsimp only [Qy]
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hev : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
      dsimp only [g, ay]
      rw [ite_eq_left hev, ← pow_mul, mul_assoc, ← pow_add, show 2 + 2 * j = 2 * j + 1 + 1 by omega]
    · dsimp only [Qz]
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hodd : ¬ Even (2 * j + 1) := by simp
      dsimp only [g, az]
      rw [ite_eq_right hodd, ← pow_mul, mul_assoc, ← pow_succ']
  have hPg : PowerSeries.X ^ (n + 1) ∣
      (∏' i : ℕ, g i) - ∏ i ∈ Finset.range (2 * (n + 1)), g i := by
    rw [PowerSeries.X_pow_dvd_iff]; intro k hk
    rw [map_sub, hg_tprod, PowerSeries.coeff_mk, sub_eq_zero]
    refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k ≤ 2 * (n + 1))) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
    exact hg_dvd k i (by simp [hi.2])
  have hdiff : PowerSeries.X ^ (n + 1) ∣ Py * Pz - ∏' i : ℕ, g i := by
    rw [show Py * Pz - ∏' i : ℕ, g i =
      (Py - Qy) * Pz + Qy * (Pz - Qz) -
        ((∏' i : ℕ, g i) - ∏ i ∈ Finset.range (2 * (n + 1)), g i) by rw [hQg]; ring]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left hPy _) (dvd_mul_of_dvd_right hPz _)) hPg
  exact coeff_eq_of_X_pow_dvd_sub hdiff le_rfl

/-- Product identity for `pairingKernel z z` in `PowerSeries.WithPiTopology` over any Hausdorff
commutative topological ring `R`: `P(z, z, q) * (zq; q)_∞ = 1`. -/
theorem pairingKernel_self_mul_qPochhammerInf {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (z : R) :
    pairingKernel z z * (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (j + 1))) = 1 := by
  have hprod : (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * (j + 1)))) *
      (∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (2 * j + 1))) =
      ∏' j : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ (j + 1)) := by
    simpa only [ite_self] using tprod_even_mul_tprod_odd_eq z z
  rw [← hprod]
  exact pairingKernel_mul_qPochhammerInf z z

/-- **Joint Pairing Theorem (generating-function form)**: over any commutative ring `R`,
`pairingKernel y z` equals `Nat.Partition.genFun` weighting even parts by `y` and odd parts by
`z`. -/
theorem pairingKernel_eq_evenOddGenFun {R : Type*} [CommRing R] (y z : R) :
    pairingKernel y z = Nat.Partition.genFun fun i c ↦ (if Even i then y else z) ^ c := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  let f : ℕ → ℕ → R := fun i c ↦ (if Even i then y else z) ^ c
  let g : ℕ → R⟦X⟧ := fun i ↦
    1 - PowerSeries.C (if Even (i + 1) then y else z) * PowerSeries.X ^ (i + 1)
  have hg_dvd : ∀ n i, i ∉ Finset.range n → PowerSeries.X ^ (n + 1) ∣ g i - 1 := by
    intro n i hi
    have hni : n ≤ i := Nat.le_of_not_lt (Finset.mem_range.not.mp hi)
    rw [show g i - 1 = -(PowerSeries.C (if Even (i + 1) then y else z) *
      PowerSeries.X ^ (i + 1)) by simp [g]]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _)
  have hg_prod : HasProd g (∏' i : ℕ, g i) :=
    (PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
      Finset.range hg_dvd).multipliable.hasProd
  have hgen : HasProd
      (fun i : ℕ ↦ 1 + ∑' j : ℕ,
        f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1)))
      (Nat.Partition.genFun f) :=
    Nat.Partition.hasProd_genFun f
  have hmul : HasProd (fun _ : ℕ ↦ (1 : R⟦X⟧)) (Nat.Partition.genFun f * ∏' i : ℕ, g i) := by
    have h := hgen.mul hg_prod
    have hfac : (fun i : ℕ ↦
        (1 + ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) * g i) =
        fun _ ↦ (1 : R⟦X⟧) := by
      ext1 i
      let a : R⟦X⟧ := PowerSeries.C (if Even (i + 1) then y else z) * PowerSeries.X ^ (i + 1)
      have ha0 : PowerSeries.constantCoeff a = 0 := by simp [a]
      have hterm : (1 + ∑' j : ℕ,
          f (i + 1) (j + 1) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1))) = ∑' j : ℕ, a ^ j := by
        have hsum := PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero ha0
        rw [hsum.tsum_eq_zero_add, pow_zero]
        congr 1; refine tsum_congr fun j ↦ ?_
        rw [PowerSeries.smul_eq_C_mul]
        simp only [f, a, mul_pow, ← pow_mul, map_pow]
      rw [hterm]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero ha0
    rwa [hfac] at h
  have h1 : Nat.Partition.genFun f * ∏' i : ℕ, g i = 1 := hmul.unique hasProd_one
  have h2 : pairingKernel y z * ∏' i : ℕ, g i = 1 := by
    rw [← tprod_even_mul_tprod_odd_eq y z]
    exact pairingKernel_mul_qPochhammerInf y z
  calc pairingKernel y z
      = pairingKernel y z * (Nat.Partition.genFun f * ∏' i : ℕ, g i) := by rw [h1, mul_one]
    _ = (pairingKernel y z * ∏' i : ℕ, g i) * Nat.Partition.genFun f := by ring
    _ = Nat.Partition.genFun f := by rw [h2, one_mul]

/-- **First Partition Pairing Theorem (generating-function form)**: over any commutative ring `R`,
`pairingKernel z z` equals `Nat.Partition.genFun (fun _ c ↦ z ^ c)`. -/
theorem pairingKernel_self_eq_lengthGenFun {R : Type*} [CommRing R] (z : R) :
    pairingKernel z z = Nat.Partition.genFun fun _ c ↦ z ^ c := by
  simpa only [ite_self] using pairingKernel_eq_evenOddGenFun z z

end WithPiTopologyPairing

/-- **First Partition Pairing Theorem**: for all `n k : ℕ`, the number of partitions of `n` with
pairing index `k` equals the number of partitions of `n` into `k` parts. -/
theorem card_filter_pairingIndex_eq_card_filter_length (n k : ℕ) :
    #{p : Nat.Partition n | pairingIndex p = k} = #{p : Nat.Partition n | p.parts.card = k} := by
  have h := congrArg (fun f ↦ ((f : (Polynomial ℤ)⟦X⟧).coeff n).coeff k)
    (pairingKernel_self_eq_lengthGenFun (Polynomial.X : Polynomial ℤ))
  simp only [coeff_pairingKernel, Nat.Partition.coeff_genFun, Polynomial.finsetSum_coeff] at h
  have hlhs : (∑ p : Nat.Partition n,
      ((Polynomial.X : Polynomial ℤ) ^ pairingR p *
        (Polynomial.X : Polynomial ℤ) ^ pairingS p).coeff k) =
      (#{p : Nat.Partition n | pairingIndex p = k} : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← pow_add, ← pairingIndex_def, Polynomial.coeff_X_pow]
    by_cases hp : pairingIndex p = k
    · simp [hp]
    · simp [hp, Ne.symm hp]
  have hrhs : (∑ p : Nat.Partition n,
      (p.parts.toFinsupp.prod fun _ c ↦ (Polynomial.X : Polynomial ℤ) ^ c).coeff k) =
      (#{p : Nat.Partition n | p.parts.card = k} : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    simp_rw [Multiset.toFinsupp_apply]
    rw [Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq, Polynomial.coeff_X_pow]
    by_cases hp : p.parts.card = k
    · simp [hp]
    · simp [hp, Ne.symm hp]
  rw [hlhs, hrhs] at h
  exact Int.natCast_inj.mp h

/-- **Joint Pairing Theorem**: for all `n a b : ℕ`, the number of partitions of `n` with
`pairingR p = a` and `pairingS p = b` equals the number of partitions of `n` with `a` even parts
and `b` odd parts. -/
theorem card_filter_pairingR_pairingS_eq (n a b : ℕ) :
    #{p : Nat.Partition n | pairingR p = a ∧ pairingS p = b} =
      #{μ : Nat.Partition n | evenPartCount μ = a ∧ oddPartCount μ = b} := by
  let y : Polynomial (Polynomial ℤ) := Polynomial.C (Polynomial.X : Polynomial ℤ)
  let z : Polynomial (Polynomial ℤ) := Polynomial.X
  have h := congrArg (fun f ↦ (((f : (Polynomial (Polynomial ℤ))⟦X⟧).coeff n).coeff b).coeff a)
    (pairingKernel_eq_evenOddGenFun y z)
  simp only [coeff_pairingKernel, Nat.Partition.coeff_genFun, Polynomial.finsetSum_coeff] at h
  have hcoeff (r s : ℕ) :
      ((y ^ r * z ^ s).coeff b).coeff a = if r = a ∧ s = b then (1 : ℤ) else 0 := by
    have hyz : y ^ r * z ^ s =
        Polynomial.C ((Polynomial.X : Polynomial ℤ) ^ r) * Polynomial.X ^ s := by
      simp only [y, z, ← map_pow]
    rw [hyz, Polynomial.coeff_C_mul_X_pow]
    by_cases hbs : s = b
    · by_cases har : r = a
      · simp [hbs, har]
      · simp [hbs, har, Ne.symm har]
    · simp [hbs, Ne.symm hbs]
  have hlhs : (∑ p : Nat.Partition n, ((y ^ pairingR p * z ^ pairingS p).coeff b).coeff a) =
      (#{p : Nat.Partition n | pairingR p = a ∧ pairingS p = b} : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hcoeff]
    split_ifs <;> simp
  have hrhs : (∑ μ : Nat.Partition n,
      ((μ.parts.toFinsupp.prod fun i c ↦ (if Even i then y else z) ^ c).coeff b).coeff a) =
      (#{μ : Nat.Partition n | evenPartCount μ = a ∧ oddPartCount μ = b} : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [prod_even_odd_weight_eq y z μ, hcoeff]
    split_ifs <;> simp
  rw [hlhs, hrhs] at h
  exact Int.natCast_inj.mp h

/-! ### Classical Specializations -/

private theorem parts_card_le {n : ℕ} (μ : Nat.Partition n) : μ.parts.card ≤ n := by
  have h := μ.parts.card_nsmul_le_sum (a := 1) fun _ hx ↦ μ.parts_pos hx
  simpa [μ.parts_sum] using h

private theorem oddPartCount_le {n : ℕ} (μ : Nat.Partition n) : oddPartCount μ ≤ n := by
  rw [oddPartCount_def]
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (parts_card_le μ)

private theorem evenPartCount_eq_zero_iff {n : ℕ} {μ : Nat.Partition n} :
    evenPartCount μ = 0 ↔ μ ∈ Nat.Partition.odds n := by
  rw [evenPartCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil, Nat.Partition.odds,
    Nat.Partition.restricted, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- **Andrews--Deutsch theorem**: for all `n a : ℕ`, the number of partitions of `n` with
`pairingR p = a` equals the number of partitions of `n` with `a` even parts. -/
theorem andrews_deutsch_equidistribution (n a : ℕ) :
    #{p : Nat.Partition n | pairingR p = a} = #{μ : Nat.Partition n | evenPartCount μ = a} := by
  have hlhs : #{p : Nat.Partition n | pairingR p = a} =
      ∑ b ∈ Finset.range (n + 1), #{p : Nat.Partition n | pairingR p = a ∧ pairingS p = b} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := pairingS) (t := Finset.range (n + 1))
      fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (pairingS_le p))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1; ext p; simp
  have hrhs : #{μ : Nat.Partition n | evenPartCount μ = a} =
      ∑ b ∈ Finset.range (n + 1),
        #{μ : Nat.Partition n | evenPartCount μ = a ∧ oddPartCount μ = b} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := oddPartCount) (t := Finset.range (n + 1))
      fun μ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (oddPartCount_le μ))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1; ext μ; simp
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun b _ ↦ card_filter_pairingR_pairingS_eq n a b

/-- **Bessenrodt's refinement of Euler's theorem**: for all `n b : ℕ`, distinct partitions of `n`
with alternating sum `pairingS δ = b` are equinumerous with partitions of `n` into `b` odd parts. -/
theorem bessenrodt_odd_distinct_refinement (n b : ℕ) :
    #{δ : Nat.Partition n | δ ∈ Nat.Partition.distincts n ∧ pairingS δ = b} =
      #{μ : Nat.Partition n | μ ∈ Nat.Partition.odds n ∧ μ.parts.card = b} := by
  have hlhs : (Finset.univ.filter fun δ : Nat.Partition n ↦
        δ ∈ Nat.Partition.distincts n ∧ pairingS δ = b) =
      Finset.univ.filter fun p : Nat.Partition n ↦ pairingR p = 0 ∧ pairingS p = b := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pairingR_eq_zero_iff]
  have hrhs : (Finset.univ.filter fun μ : Nat.Partition n ↦
        μ ∈ Nat.Partition.odds n ∧ μ.parts.card = b) =
      Finset.univ.filter fun μ : Nat.Partition n ↦ evenPartCount μ = 0 ∧ oddPartCount μ = b := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← evenPartCount_eq_zero_iff]
    constructor
    · rintro ⟨h0, hcard⟩
      have hsum := evenPartCount_add_oddPartCount μ
      rw [h0, zero_add] at hsum
      exact ⟨h0, hsum.trans hcard⟩
    · rintro ⟨h0, hodd⟩
      have hsum := evenPartCount_add_oddPartCount μ
      rw [h0, zero_add] at hsum
      exact ⟨h0, hsum.symm.trans hodd⟩
  rw [hlhs, hrhs]
  exact card_filter_pairingR_pairingS_eq n 0 b

/-- **Euler's odd--distinct theorem**: for every `n : ℕ`, the number of distinct-part partitions
of `n` equals the number of odd-part partitions of `n`. -/
theorem euler_distinct_eq_odds (n : ℕ) :
    #(Nat.Partition.distincts n) = #(Nat.Partition.odds n) := by
  have hdist : Nat.Partition.distincts n =
      Finset.univ.filter (fun δ : Nat.Partition n ↦ δ ∈ Nat.Partition.distincts n) := by
    ext δ; simp
  have hodds : Nat.Partition.odds n =
      Finset.univ.filter (fun μ : Nat.Partition n ↦ μ ∈ Nat.Partition.odds n) := by
    ext μ; simp
  have hlhs : #(Nat.Partition.distincts n) =
      ∑ b ∈ Finset.range (n + 1),
        #{δ : Nat.Partition n | δ ∈ Nat.Partition.distincts n ∧ pairingS δ = b} := by
    conv_lhs => rw [hdist]
    rw [Finset.card_eq_sum_card_fiberwise (f := pairingS) (t := Finset.range (n + 1))
      fun δ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (pairingS_le δ))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1; ext δ; simp
  have hrhs : #(Nat.Partition.odds n) =
      ∑ b ∈ Finset.range (n + 1),
        #{μ : Nat.Partition n | μ ∈ Nat.Partition.odds n ∧ μ.parts.card = b} := by
    conv_lhs => rw [hodds]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun μ : Nat.Partition n ↦ μ.parts.card)
      (t := Finset.range (n + 1))
      fun μ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (parts_card_le μ))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1; ext μ; simp
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun b _ ↦ bessenrodt_odd_distinct_refinement n b

/-- Sum of elements at even `0`-based indices (`1`st, `3`rd, `5`th, ...) of a list `l : List ℕ`. -/
def oddIdxListSum : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | a :: _ :: t => a + oddIdxListSum t

/-- Definitional unfolding of `oddIdxListSum`. -/
theorem oddIdxListSum_def (l : List ℕ) :
    oddIdxListSum l = match l with
      | [] => 0
      | [a] => a
      | a :: _ :: t => a + oddIdxListSum t := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a :: b :: t => rfl

/-- Base case of `oddIdxListSum`. -/
@[simp, grind =] theorem oddIdxListSum_nil : oddIdxListSum [] = 0 := rfl

/-- Singleton case of `oddIdxListSum`. -/
@[simp, grind =] theorem oddIdxListSum_singleton (a : ℕ) : oddIdxListSum [a] = a := rfl

/-- Step case of `oddIdxListSum` skipping the second element. -/
@[simp, grind =] theorem oddIdxListSum_cons_cons (a b : ℕ) (t : List ℕ) :
    oddIdxListSum (a :: b :: t) = a + oddIdxListSum t := rfl

/-- `oddIdxListSum l` equals the sum of `l[i]` over even `0`-based indices `i : Fin l.length`. -/
theorem oddIdxListSum_eq_sum_fin (l : List ℕ) :
    oddIdxListSum l = ∑ i : Fin l.length, if Even i.1 then l[i] else 0 := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: t =>
    rw [oddIdxListSum_cons_cons, oddIdxListSum_eq_sum_fin t]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Even.zero, ↓reduceIte,
      Fin.getElem_fin, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      Nat.not_even_one, zero_add]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Nat.even_add]

/-- For any weakly decreasing list `l : List ℕ`, `l.sum + altSumList l = 2 * oddIdxListSum l`. -/
theorem sum_add_altSumList_eq_two_mul_oddIdxListSum {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    l.sum + altSumList l = 2 * oddIdxListSum l := by
  match l with
  | [] => simp
  | [a] => simp; omega
  | a :: b :: t =>
    have hcons1 := List.pairwise_cons.mp hl
    have hcons2 := List.pairwise_cons.mp hcons1.2
    have hba : b ≤ a := hcons1.1 b (by simp)
    have halt_t : altSumList t ≤ b := altSumList_le_of_forall_le hcons2.1
    have ih := sum_add_altSumList_eq_two_mul_oddIdxListSum hcons2.2
    rw [List.sum_cons, List.sum_cons, altSumList_cons, altSumList_cons, oddIdxListSum_cons_cons]
    omega

/-- Sum of the parts at odd `1`-based positions (even `0`-based indices) of `p : Nat.Partition n`
arranged in weakly decreasing order. -/
def oddIndexedSum {n : ℕ} (p : Nat.Partition n) : ℕ :=
  oddIdxListSum (p.parts.sort (· ≥ ·))

/-- Definitional unfolding of `oddIndexedSum`. -/
theorem oddIndexedSum_def {n : ℕ} (p : Nat.Partition n) :
    oddIndexedSum p = oddIdxListSum (p.parts.sort (· ≥ ·)) := rfl

/-- The unique partition of `0` has `oddIndexedSum p = 0`. -/
@[simp] theorem oddIndexedSum_zero (p : Nat.Partition 0) : oddIndexedSum p = 0 := by
  simp [oddIndexedSum_def]

/-- For a distinct-part partition `δ : Nat.Partition n`, `unpairedPartsList δ` coincides with the
decreasingly sorted parts list `δ.parts.sort (· ≥ ·)`. -/
theorem unpairedPartsList_eq_sort_of_distincts {n : ℕ} {δ : Nat.Partition n}
    (hδ : δ ∈ Nat.Partition.distincts n) :
    unpairedPartsList δ = δ.parts.sort (· ≥ ·) := by
  rw [unpairedPartsList_def, unpairedFinset_distincts hδ]
  have hnodup : δ.parts.Nodup := (Finset.mem_filter.mp hδ).2
  change δ.parts.toFinset.val.sort (· ≥ ·) = δ.parts.sort (· ≥ ·)
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]

/-- For any distinct-part partition `δ : Nat.Partition n`,
`n + pairingS δ = 2 * oddIndexedSum δ`. -/
theorem add_pairingS_eq_two_mul_oddIndexedSum {n : ℕ} {δ : Nat.Partition n}
    (hδ : δ ∈ Nat.Partition.distincts n) :
    n + pairingS δ = 2 * oddIndexedSum δ := by
  have hsort : (δ.parts.sort (· ≥ ·)).sum = n := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, δ.parts_sum]
  have hpw : (δ.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort δ.parts (· ≥ ·)
  rw [oddIndexedSum_def, ← sum_add_altSumList_eq_two_mul_oddIdxListSum hpw, hsort, pairingS_def,
    unpairedPartsList_eq_sort_of_distincts hδ]

/-- For any distinct-part partition `δ : Nat.Partition n`, `n ≤ 2 * oddIndexedSum δ`. -/
theorem le_two_mul_oddIndexedSum {n : ℕ} {δ : Nat.Partition n}
    (hδ : δ ∈ Nat.Partition.distincts n) : n ≤ 2 * oddIndexedSum δ := by
  have h := add_pairingS_eq_two_mul_oddIndexedSum hδ
  omega

private theorem sum_X_pow_mul_invQPochSeries_two (R : Type*) [CommRing R] (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1),
        PowerSeries.X ^ (2 * m) * PowerSeries.invQPochSeries R 2 (by decide) m =
      PowerSeries.invQPochSeries R 2 (by decide) N := by
  induction N with
  | zero => rw [Finset.sum_range_one, mul_zero, pow_zero, one_mul, Nat.cast_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one, ← Nat.cast_add_one N,
      invQPochSeries_two_sub_prev, add_sub_cancel]

private theorem coeff_invQPochSeries_two_double (n : ℕ) :
    (PowerSeries.invQPochSeries ℤ 2 (by decide) n).coeff (2 * n) =
      (Fintype.card (Nat.Partition n) : ℤ) := by
  have h := congrArg (PowerSeries.coeff (2 * n))
    (PowerSeries.powerSeriesMk_rowLen_le_eq_invQPochSeries ℤ (by decide : 1 ≤ 2) (n : ℤ))
  simp only [PowerSeries.coeff_mk, show (2 : ℕ) ∣ 2 * n from dvd_mul_right 2 n, ↓reduceIte,
    Nat.mul_div_cancel_left n (by decide : 0 < 2)] at h
  rw [← h]; congr 1
  have hrow : ∀ μ : YoungDiagram, μ.card = n → (μ.rowLen 0 : ℤ) ≤ (n : ℤ) := fun μ hc ↦ by
    have hsub : μ.row 0 ⊆ μ.cells := Finset.filter_subset _ _
    have hle : #(μ.row 0) ≤ μ.card := Finset.card_le_card hsub
    rw [← μ.rowLen_eq_card, hc] at hle
    exact Int.ofNat_le.mpr hle
  let e1 : {μ : YoungDiagram // (μ.rowLen 0 : ℤ) ≤ (n : ℤ) ∧ μ.card = n} ≃
      {μ : YoungDiagram // μ.card = n} :=
    ⟨fun μ ↦ ⟨μ.1, μ.2.2⟩, fun μ ↦ ⟨μ.1, hrow μ.1 μ.2, μ.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr (e1.trans YoungDiagram.equivPartition), Nat.card_eq_fintype_card]

/-- **Schmidt's partition theorem**: for every `n : ℕ`, the total number of distinct-part
partitions `δ` (of any `m ≤ 2 * n`) with `oddIndexedSum δ = n` equals
`Fintype.card (Nat.Partition n)`. -/
theorem schmidt_partition_count (n : ℕ) :
    (Finset.range (2 * n + 1)).sum
        (fun m ↦ #{δ : Nat.Partition m | δ ∈ Nat.Partition.distincts m ∧ oddIndexedSum δ = n}) =
      Fintype.card (Nat.Partition n) := by
  have hseries :
      ∑ t ∈ Finset.range (n + 1), PowerSeries.X ^ t * distinctAltSumSeries ℤ t =
        PowerSeries.invQPochSeries ℤ 2 (by decide) n := by
    calc ∑ t ∈ Finset.range (n + 1), PowerSeries.X ^ t * distinctAltSumSeries ℤ t
        = ∑ t ∈ Finset.range (n + 1),
            PowerSeries.X ^ (2 * t) * PowerSeries.invQPochSeries ℤ 2 (by decide) t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [distinctAltSumSeries_eq, ← mul_assoc, ← pow_add, ← two_mul]
      _ = PowerSeries.invQPochSeries ℤ 2 (by decide) n :=
          sum_X_pow_mul_invQPochSeries_two ℤ n
  have hcoeff := congrArg (PowerSeries.coeff (2 * n)) hseries
  rw [map_sum, coeff_invQPochSeries_two_double n] at hcoeff
  have hleft :
      (∑ t ∈ Finset.range (n + 1),
        (PowerSeries.X ^ t * distinctAltSumSeries ℤ t).coeff (2 * n)) =
        ((∑ t ∈ Finset.range (n + 1),
          #{δ : Nat.Partition (2 * n - t) |
            δ ∈ Nat.Partition.distincts (2 * n - t) ∧ pairingS δ = t} : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htn : t ≤ 2 * n := by rw [Finset.mem_range] at ht; omega
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left htn, coeff_distinctAltSumSeries]
  rw [hleft, Int.natCast_inj] at hcoeff
  rw [← hcoeff, ← Finset.sum_range_add_sum_Ico _ (by omega : n ≤ 2 * n + 1)]
  have hzero : ∑ m ∈ Finset.range n,
      #{δ : Nat.Partition m | δ ∈ Nat.Partition.distincts m ∧ oddIndexedSum δ = n} = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro δ _ ⟨hdist, hsum⟩
    have hid := add_pairingS_eq_two_mul_oddIndexedSum hdist
    have hsle := pairingS_le δ
    omega
  rw [hzero, zero_add]
  refine Finset.sum_nbij' (fun m ↦ 2 * n - m) (fun t ↦ 2 * n - t) ?_ ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
  · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
  · intro m hm; rw [Finset.mem_Ico] at hm; omega
  · intro t ht; rw [Finset.mem_range] at ht; omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    have heq : 2 * n - (2 * n - m) = m := by omega
    rw [heq]
    congr 1; ext δ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
    intro hdist
    have hid := add_pairingS_eq_two_mul_oddIndexedSum hdist
    omega

/-- Sigma-type formulation of Schmidt's partition theorem: the number of pairs `(m, δ)` with
`m ≤ 2 * n`, `δ` a distinct-part partition of `m`, and `oddIndexedSum δ = n` equals
`Fintype.card (Nat.Partition n)`. -/
theorem card_sigma_distincts_oddIndexedSum_eq (n : ℕ) :
    Fintype.card
        {x : Σ m : Finset.Iic (2 * n), Nat.Partition m.1 //
          x.2 ∈ Nat.Partition.distincts x.1.1 ∧ oddIndexedSum x.2 = n} =
      Fintype.card (Nat.Partition n) := by
  let e :
      {x : Σ m : Finset.Iic (2 * n), Nat.Partition m.1 //
        x.2 ∈ Nat.Partition.distincts x.1.1 ∧ oddIndexedSum x.2 = n} ≃
      Σ m : Finset.Iic (2 * n),
        {δ : Nat.Partition m.1 // δ ∈ Nat.Partition.distincts m.1 ∧ oddIndexedSum δ = n} :=
    ⟨fun ⟨⟨m, δ⟩, h⟩ ↦ ⟨m, ⟨δ, h⟩⟩, fun ⟨m, ⟨δ, h⟩⟩ ↦ ⟨⟨m, δ⟩, h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_subtype]
  have hIic : Finset.Iic (2 * n) = Finset.range (2 * n + 1) := by ext; simp
  rw [Finset.sum_coe_sort (Finset.Iic (2 * n)) fun m ↦
    #{δ : Nat.Partition m | δ ∈ Nat.Partition.distincts m ∧ oddIndexedSum δ = n}, hIic]
  exact schmidt_partition_count n

end Papers.arxiv_2608_22291
