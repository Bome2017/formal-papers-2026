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

public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import Papers.arxiv_2608_22291.FiniteRankDeterminant

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Cauchy

/-!
# Limiting Toeplitz Determinant for the Pairing Rank and MacMahon Comparison

This module formalizes the formal and analytic limiting Toeplitz determinant identities for the
partition pairing rank `ρ(λ) = r(λ) - s(λ)` together with the comparison between the limiting
odd-exponent product `∏_{r ≥ 1} (1 - q^{2r+1})^{-r}` and MacMahon's classical plane-partition
generating function `∏_{r ≥ 1} (1 - q^r)^{-r}`.

## Main declarations

- `oddMacMahonAlpha`, `hasPolyWeightGrowth_oddMacMahonAlpha`, `oddMacMahonSeries`,
  `X_pow_dvd_oddMacMahonSeries_mul_prod_Icc_sub_one`, `hasProd_oddMacMahonSeries`,
  `oddMacMahonSeries_eq_tprod`: odd-exponent linear multiplicity sequence placing multiplicity `r`
  at `2 * r + 1` (`r ≥ 1`), its polynomial weight growth, and its formal generating series and
  infinite Euler product in `R⟦X⟧`.
- `card_pairs_add_eq`, `sum_schurEvenInf_mul_schurOddInf_coeff_eq_oddMacMahon`,
  `hasSum_schurEvenInf_mul_schurOddInf`, `tsum_schurEvenInf_mul_schurOddInf`,
  `coeff_toeplitz_pairingRankSeries_eq_oddMacMahon`,
  `X_pow_dvd_det_toeplitz_sub_oddMacMahonSeries`, `tendsto_toeplitz_pairingRankSeries_formal`,
  `tendsto_toeplitz_pairingRankSeries_tprod`: Cauchy-identity evaluation of
  `∑_λ s_λ(q^2, q^4, …) s_λ(q, q^3, …)`, exact `[q^n]` stabilization for `n / 3 ≤ k`, and formal
  coefficientwise limit of `det (R_{i - j}(q))_{1 ≤ i, j ≤ k}` as `k → ∞`.
- `evalPairingRank`, `evalSchurEven`, `evalSchurOdd`, `hasSum_det_toeplitz_evalPairingRank`,
  `summable_norm_evalSchurEven_mul_evalSchurOdd`, `det_toeplitz_evalPairingRank_eq_tsum_schur`,
  `tsum_evalSchurEven_mul_evalSchurOdd_eq_tprod`, `tendsto_det_toeplitz_evalPairingRank`,
  `complex_limiting_rank_determinant`, `real_limiting_rank_determinant`: absolute convergence on
  `‖q‖ < 1` over any complete normed field `𝕜` (with specializations to `ℂ` and `ℝ`) for the
  pairing-rank series, the Schur Cauchy sum, and the limiting Toeplitz determinant.
- `oddMacMahonAlpha_eq_id_at_odd`, `weightedPartitionCount_oddMacMahonAlpha_le_planePartition`,
  `oddMacMahonSeries_ne_macMahonSeries`, `macMahon_comparison_remark`,
  `analytic_oddMacMahon_half_lt_planePartition_half`: structural and numerical comparison with
  `PlanePartition.generatingSeries` and `PowerSeries.macMahonSeries`.

## Source correspondence

Formalizes the second half of "A Toeplitz determinant for the pairing rank" (lines 1654--1708 of
`main.tex`, `arXiv:2608.22291`) under standard Lean axioms:
- , formal power
  series identity and proof (lines 1654--1689): `card_pairs_add_eq`,
  `sum_schurEvenInf_mul_schurOddInf_coeff_eq_oddMacMahon`, `hasSum_schurEvenInf_mul_schurOddInf`,
  `tsum_schurEvenInf_mul_schurOddInf`, `coeff_toeplitz_pairingRankSeries_eq_oddMacMahon`,
  `tendsto_toeplitz_pairingRankSeries_formal`, `tendsto_toeplitz_pairingRankSeries_tprod`.
- , analytic convergence for `|q| < 1` and proof (lines
  1661, 1690--1698): `evalPairingRank`, `evalSchurEven`, `evalSchurOdd`,
  `norm_evalSchurEven_mul_evalSchurOdd_le`, `summable_norm_evalSchurEven_mul_evalSchurOdd`,
  `tsum_evalSchurEven_mul_evalSchurOdd_eq_tprod`, `tendsto_det_toeplitz_evalPairingRank`,
  `complex_limiting_rank_determinant`, `real_limiting_rank_determinant`.
- Closing remark comparing the limiting product with MacMahon's plane-partition product (lines
  1700--1707): `oddMacMahonAlpha_eq_id_at_odd`,
  `weightedPartitionCount_oddMacMahonAlpha_le_planePartition`,
  `oddMacMahonSeries_ne_macMahonSeries`, `macMahon_comparison_remark`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped BigOperators Finset Topology PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2608_22291

/-! ### Private Algebraic and Power-Series Helpers -/

private theorem coeff_eq_of_X_pow_dvd_sub_lim {R : Type*} [CommRing R] {m n : ℕ} {f g : R⟦X⟧}
    (h : PowerSeries.X ^ (m + 1) ∣ f - g) (hn : n ≤ m) : f.coeff n = g.coeff n := by
  have hc := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_of_le hn)
  rwa [map_sub, sub_eq_zero] at hc

private theorem dvd_prod_sub_prod_lim {C : Type*} [CommRing C] {ι : Type*} (s : Finset ι)
    {f g : ι → C} {d : C} (h : ∀ i ∈ s, d ∣ f i - g i) :
    d ∣ (∏ i ∈ s, f i) - ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      show f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h a (Finset.mem_insert_self a s)) _)
      (dvd_mul_of_dvd_right (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) _)

private theorem geom_sum_mul_one_sub {C : Type*} [CommRing C] (a : C) (k : ℕ) :
    (∑ m ∈ Finset.range k, a ^ m) * (1 - a) = 1 - a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

private theorem val_inv_oneSubXPowUnit_congr {R : Type*} [CommRing R] {m₁ m₂ : ℕ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (h : m₁ = m₂) :
    (((PowerSeries.oneSubXPowUnit R m₁ hm₁)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      (((PowerSeries.oneSubXPowUnit R m₂ hm₂)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  subst h; rfl

private theorem norm_natCast_le_real {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) :
    ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (k : 𝕜) 1).trans (by rw [norm_one]; linarith)

private theorem norm_intCast_le_of_nonneg {𝕜 : Type*} [NormedField 𝕜] {c : ℤ} (hc : 0 ≤ c) :
    ‖(c : 𝕜)‖ ≤ (c : ℝ) := by
  have heq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc
  rw [← heq, Int.cast_natCast, Int.cast_natCast]
  exact norm_natCast_le_real c.toNat

/-! ### 1. Odd-Exponent MacMahon Multiplicity `oddMacMahonAlpha` and `oddMacMahonSeries` -/

/-- Multiplicity sequence placing linear multiplicity `r` at each odd exponent `2 * r + 1 ≥ 3`
(`(m - 1) / 2` when `3 ≤ m ∧ Odd m`, and `0` otherwise). -/
def oddMacMahonAlpha (m : ℕ) : ℕ :=
  if 3 ≤ m ∧ Odd m then (m - 1) / 2 else 0

/-- Definitional unfolding of `oddMacMahonAlpha`. -/
theorem oddMacMahonAlpha_def (m : ℕ) :
    oddMacMahonAlpha m = if 3 ≤ m ∧ Odd m then (m - 1) / 2 else 0 := by rfl

@[simp, grind =] theorem oddMacMahonAlpha_zero : oddMacMahonAlpha 0 = 0 := by
  simp [oddMacMahonAlpha]

@[simp, grind =] theorem oddMacMahonAlpha_one : oddMacMahonAlpha 1 = 0 := by
  simp [oddMacMahonAlpha]

@[simp, grind =] theorem oddMacMahonAlpha_two : oddMacMahonAlpha 2 = 0 := by
  simp [oddMacMahonAlpha]

@[simp, grind =] theorem oddMacMahonAlpha_two_mul (k : ℕ) : oddMacMahonAlpha (2 * k) = 0 := by
  rw [oddMacMahonAlpha_def, ite_eq_right_iff]
  rintro ⟨_, hodd⟩
  exact False.elim ((Nat.not_odd_iff_even.mpr ⟨k, by ring⟩) hodd)

@[simp, grind =] theorem oddMacMahonAlpha_two_mul_add_one (r : ℕ) :
    oddMacMahonAlpha (2 * r + 1) = r := by
  rcases r with _ | r
  · simp
  · have hcond : 3 ≤ 2 * (r + 1) + 1 ∧ Odd (2 * (r + 1) + 1) := ⟨by omega, ⟨r + 1, rfl⟩⟩
    rw [oddMacMahonAlpha_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)]; omega

/-- Pointwise linear upper bound `oddMacMahonAlpha m ≤ m` for all `m : ℕ`. -/
theorem oddMacMahonAlpha_le (m : ℕ) : oddMacMahonAlpha m ≤ m := by
  rw [oddMacMahonAlpha_def]; split_ifs <;> omega

/-- `oddMacMahonAlpha` has polynomial weight growth (`oddMacMahonAlpha m ≤ 1 * m ^ 1`). -/
theorem hasPolyWeightGrowth_oddMacMahonAlpha :
    Combinatorics.HasPolyWeightGrowth oddMacMahonAlpha :=
  Combinatorics.hasPolyWeightGrowth_id.mono fun m _ ↦ oddMacMahonAlpha_le m

/-- Formal generating series `∏_{r ≥ 1} (1 - X^{2r+1})^{-r}` in `R⟦X⟧`, defined canonically as
`PowerSeries.weightedPartitionSeries R oddMacMahonAlpha`. -/
noncomputable def oddMacMahonSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.weightedPartitionSeries R oddMacMahonAlpha

/-- Definitional unfolding of `oddMacMahonSeries`. -/
theorem oddMacMahonSeries_def (R : Type*) [CommRing R] :
    oddMacMahonSeries R = PowerSeries.weightedPartitionSeries R oddMacMahonAlpha := by rfl

@[simp, grind =] theorem coeff_oddMacMahonSeries (R : Type*) [CommRing R] (n : ℕ) :
    (oddMacMahonSeries R).coeff n = (Combinatorics.weightedPartitionCount oddMacMahonAlpha n : R) :=
  PowerSeries.coeff_weightedPartitionSeries R oddMacMahonAlpha n

@[simp, grind =] theorem constantCoeff_oddMacMahonSeries (R : Type*) [CommRing R] :
    (oddMacMahonSeries R).constantCoeff = 1 :=
  PowerSeries.constantCoeff_weightedPartitionSeries R oddMacMahonAlpha

@[simp] theorem map_oddMacMahonSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (oddMacMahonSeries R) = oddMacMahonSeries S :=
  PowerSeries.map_weightedPartitionSeries φ oddMacMahonAlpha

/-- `oddMacMahonSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_oddMacMahonSeries (R : Type*) [CommRing R] : IsUnit (oddMacMahonSeries R) :=
  PowerSeries.isUnit_weightedPartitionSeries R oddMacMahonAlpha

private theorem not_mem_range_two_mul_succ {m : ℕ}
    (hm : m ∉ Set.range (fun r : ℕ ↦ 2 * (r + 1))) : oddMacMahonAlpha (m + 1) = 0 := by
  rw [oddMacMahonAlpha_def, ite_eq_right_iff]
  rintro ⟨h3, k, hk⟩
  rcases k with _ | r
  · omega
  · exact False.elim (hm ⟨r, by dsimp only; omega⟩)

private theorem prod_range_oddMacMahonAlpha_eq (R : Type*) [CommRing R] (N : ℕ) :
    (∏ m ∈ Finset.range (2 * N + 1),
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
          oddMacMahonAlpha (m + 1) : R⟦X⟧ˣ) : R⟦X⟧)) =
      ∏ r ∈ Finset.range N,
        (((PowerSeries.oneSubXPowUnit R (2 * (r + 1) + 1) (by omega))⁻¹ ^ (r + 1) : R⟦X⟧ˣ) :
          R⟦X⟧) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * N + 1))
    (fun m ↦ oddMacMahonAlpha (m + 1) ≠ 0)]
  have hzero : (∏ m ∈ (Finset.range (2 * N + 1)).filter (fun m ↦ ¬ oddMacMahonAlpha (m + 1) ≠ 0),
      (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
        oddMacMahonAlpha (m + 1) : R⟦X⟧ˣ) : R⟦X⟧)) = 1 :=
    Finset.prod_eq_one fun m hm ↦ by
      have h0 : oddMacMahonAlpha (m + 1) = 0 := not_not.mp (Finset.mem_filter.mp hm).2
      rw [h0, pow_zero, Units.val_one]
  rw [hzero, mul_one]; symm
  refine Finset.prod_nbij' (fun r ↦ 2 * (r + 1)) (fun m ↦ m / 2 - 1) ?_ ?_ ?_ ?_ ?_
  · intro r hr; rw [Finset.mem_range] at hr
    rw [Finset.mem_filter, Finset.mem_range, oddMacMahonAlpha_two_mul_add_one]; omega
  · intro m hm
    obtain ⟨hmr, hne⟩ := Finset.mem_filter.mp hm
    have ⟨r, hr⟩ : ∃ r : ℕ, m = 2 * (r + 1) := by
      by_contra hnr
      exact hne (not_mem_range_two_mul_succ fun ⟨r, hr'⟩ ↦ hnr ⟨r, hr'.symm⟩)
    subst hr; rw [Finset.mem_range] at hmr ⊢; omega
  · intro r _; omega
  · intro m hm
    have hne := (Finset.mem_filter.mp hm).2
    have ⟨r, hr⟩ : ∃ r : ℕ, m = 2 * (r + 1) := by
      by_contra hnr
      exact hne (not_mem_range_two_mul_succ fun ⟨r, hr'⟩ ↦ hnr ⟨r, hr'.symm⟩)
    subst hr; omega
  · intro r _; rw [oddMacMahonAlpha_two_mul_add_one]

/-- Finite odd-exponent product formula for `(oddMacMahonSeries R).coeff n` whenever
`n ≤ 2 * N + 1`. -/
theorem coeff_oddMacMahonSeries_eq_coeff_prod (R : Type*) [CommRing R] {n N : ℕ}
    (hn : n ≤ 2 * N + 1) :
    (oddMacMahonSeries R).coeff n =
      (∏ r ∈ Finset.range N,
        (((PowerSeries.oneSubXPowUnit R (2 * (r + 1) + 1) (by omega))⁻¹ ^ (r + 1) : R⟦X⟧ˣ) :
          R⟦X⟧)).coeff n := by
  rw [oddMacMahonSeries_def, PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod _ hn,
    prod_range_oddMacMahonAlpha_eq]

/-- Multiplying `oddMacMahonSeries R` by `∏ r ∈ Finset.Icc 1 n, (1 - X ^ (2 * r + 1)) ^ r` yields
`1` modulo `X ^ (n + 1)`. -/
theorem X_pow_dvd_oddMacMahonSeries_mul_prod_Icc_sub_one (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.X ^ (n + 1) ∣
      oddMacMahonSeries R *
          (∏ r ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r + 1)) ^ r) - 1 := by
  set U : R⟦X⟧ := ∏ r ∈ Finset.range n,
    (((PowerSeries.oneSubXPowUnit R (2 * (r + 1) + 1) (by omega))⁻¹ ^ (r + 1) : R⟦X⟧ˣ) : R⟦X⟧)
  set D : R⟦X⟧ := ∏ r ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r + 1)) ^ r
  have hD : D =
      ∏ r ∈ Finset.range n, (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (r + 1) + 1)) ^ (r + 1) := by
    dsimp only [D]
    rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl, Finset.prod_Ico_eq_prod_range]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [add_comm 1 r]
  have hUD : U * D = 1 := by
    rw [hD, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    have hval : (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * (r + 1) + 1)) ^ (r + 1) =
        (((PowerSeries.oneSubXPowUnit R (2 * (r + 1) + 1) (by omega)) ^ (r + 1) : R⟦X⟧ˣ) :
          R⟦X⟧) := by
      rw [Units.val_pow_eq_pow_val, PowerSeries.val_oneSubXPowUnit]
    rw [hval, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
  have hdvd : PowerSeries.X ^ (n + 1) ∣ oddMacMahonSeries R - U := by
    rw [PowerSeries.X_pow_dvd_iff]; intro k hk
    rw [map_sub, coeff_oddMacMahonSeries_eq_coeff_prod R (N := n) (by omega), sub_self]
  rw [← hUD, ← sub_mul]
  exact dvd_mul_of_dvd_left hdvd D

/-- Formal `HasProd` infinite-product expansion
`∏_{r ≥ 0} ((1 - X^{2(r+1)+1})^{-1})^{r+1} = oddMacMahonSeries R` in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_oddMacMahonSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun r : ℕ ↦
        (((PowerSeries.oneSubXPowUnit R (2 * (r + 1) + 1) (by omega))⁻¹ ^ (r + 1) : R⟦X⟧ˣ) : R⟦X⟧))
      (oddMacMahonSeries R) := by
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * (r + 1)) := fun a b h ↦ by
    dsimp only at h; omega
  have hp := (hinj.hasProd_iff (f := fun m : ℕ ↦
      (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
        oddMacMahonAlpha (m + 1) : R⟦X⟧ˣ) : R⟦X⟧))
    (fun m hm ↦ by rw [not_mem_range_two_mul_succ hm, pow_zero, Units.val_one])).mpr
    (PowerSeries.hasProd_weightedPartitionSeries (R := R) oddMacMahonAlpha)
  refine hp.congr_fun fun r ↦ ?_
  dsimp only [Function.comp_apply]
  rw [oddMacMahonAlpha_two_mul_add_one]

/-- Formal `tprod` infinite-product identity for `oddMacMahonSeries R` over any Hausdorff
commutative ring `R`. -/
theorem oddMacMahonSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    oddMacMahonSeries R =
      ∏' r : ℕ,
        (((PowerSeries.oneSubXPowUnit R (2 * (r + 1) + 1) (by omega))⁻¹ ^ (r + 1) : R⟦X⟧ˣ) :
          R⟦X⟧) :=
  (hasProd_oddMacMahonSeries R).tprod_eq.symm

/-! ### 2. Formal Cauchy Identity and the Limiting Rank Determinant Theorem -/

/-- For every `r < N`, there are exactly `r + 1` pairs `(i, j) : Fin N × Fin N` satisfying
`i.1 + j.1 = r` (corresponding to `1`-indexed pairs `(i', j') ∈ {1, …, N}^2` with
`i' + j' - 1 = r + 1`). -/
theorem card_pairs_add_eq (N r : ℕ) (hr : r < N) :
    #{p : Fin N × Fin N | p.1.1 + p.2.1 = r} = r + 1 := by
  rw [← Finset.card_range (r + 1)]
  refine Finset.card_bij (fun (p : Fin N × Fin N) _ ↦ p.1.1) ?_ ?_ ?_
  · intro p hp; have hsum := (Finset.mem_filter.mp hp).2; rw [Finset.mem_range]; omega
  · intro p₁ hp₁ p₂ hp₂ hfst
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (Fin.ext hfst) (Fin.ext (by omega))
  · intro a ha; rw [Finset.mem_range] at ha
    refine ⟨(⟨a, by omega⟩, ⟨r - a, by omega⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private theorem X_pow_dvd_prod_geom_sub_sum_aeval_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommRing R] (e : σ → ℕ) (he : ∀ i : σ, e i ≠ 0) (n : ℕ) :
    PowerSeries.X ^ (n + 1) ∣
      (∏ i : σ, ∑ m ∈ Finset.range (n + 1), ((PowerSeries.X : R⟦X⟧) ^ e i) ^ m) -
        ∑ d ∈ Finset.range (n + 1),
          MvPolynomial.aeval (fun i : σ ↦ (PowerSeries.X : R⟦X⟧) ^ e i)
            (MvPolynomial.hsymm σ R d) := by
  set ψ : σ → R⟦X⟧ := fun i ↦ (PowerSeries.X : R⟦X⟧) ^ e i
  set S_all : Finset (σ → ℕ) := Fintype.piFinset fun _ : σ ↦ Finset.range (n + 1)
  rw [Finset.prod_univ_sum, ← Finset.sum_filter_add_sum_filter_not S_all (fun γ ↦ ∑ i : σ, γ i ≤ n)]
  have hlow : ∑ γ ∈ S_all.filter (fun γ ↦ ∑ i : σ, γ i ≤ n), ∏ i : σ, ψ i ^ γ i =
      ∑ d ∈ Finset.range (n + 1), MvPolynomial.aeval ψ (MvPolynomial.hsymm σ R d) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : σ → ℕ ↦ ∑ i : σ, γ i)
      (t := Finset.range (n + 1))
      (fun _ hγ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hγ).2))]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hfib : ((S_all.filter fun γ : σ → ℕ ↦ ∑ i : σ, γ i ≤ n).filter
        fun γ ↦ ∑ i : σ, γ i = d) = Finset.piAntidiag Finset.univ d := by
      ext γ
      simp only [S_all, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
      refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨⟨fun i ↦ ?_, ?_⟩, hsum⟩⟩
      · have hle : γ i ≤ ∑ j : σ, γ j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
        have hdn := Finset.mem_range.mp hd; rw [hsum] at hle; omega
      · have hdn := Finset.mem_range.mp hd; rw [hsum]; omega
    rw [hfib, TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp [map_prod, map_pow]
  rw [hlow, add_sub_cancel_left]
  refine Finset.dvd_sum fun γ hγ ↦ ?_
  have hgt : n + 1 ≤ ∑ i : σ, γ i := by have := (Finset.mem_filter.mp hγ).2; omega
  have hprod : (∏ i : σ, ψ i ^ γ i) = (PowerSeries.X : R⟦X⟧) ^ (∑ i : σ, e i * γ i) := by
    dsimp only [ψ]; simp_rw [← pow_mul]; rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  refine pow_dvd_pow PowerSeries.X (hgt.trans (Finset.sum_le_sum fun i _ ↦ ?_))
  exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.pos_of_ne_zero (he i))

private theorem X_pow_dvd_prod_inv_oneSubXPowUnit_sub_prod_geom {σ R : Type*} [Fintype σ]
    [CommRing R] (e : σ → ℕ) (he : ∀ i : σ, e i ≠ 0) (n : ℕ) :
    PowerSeries.X ^ (n + 1) ∣
      (∏ i : σ, (((PowerSeries.oneSubXPowUnit R (e i) (he i))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) -
        ∏ i : σ, ∑ m ∈ Finset.range (n + 1), ((PowerSeries.X : R⟦X⟧) ^ e i) ^ m := by
  refine dvd_prod_sub_prod_lim Finset.univ fun i _ ↦ ?_
  set u : R⟦X⟧ := (((PowerSeries.oneSubXPowUnit R (e i) (he i))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  set g : R⟦X⟧ := ∑ m ∈ Finset.range (n + 1), ((PowerSeries.X : R⟦X⟧) ^ e i) ^ m
  have hu : (1 - (PowerSeries.X : R⟦X⟧) ^ e i) * u = 1 := by
    have hv : 1 - (PowerSeries.X : R⟦X⟧) ^ e i =
        ((PowerSeries.oneSubXPowUnit R (e i) (he i) : R⟦X⟧ˣ) : R⟦X⟧) :=
      (PowerSeries.val_oneSubXPowUnit (e i) (he i)).symm
    rw [hv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hdiff : (u - g) * (1 - (PowerSeries.X : R⟦X⟧) ^ e i) =
      ((PowerSeries.X : R⟦X⟧) ^ e i) ^ (n + 1) := by
    rw [sub_mul, mul_comm u _, hu, geom_sum_mul_one_sub]; ring
  have heq : u - g = (PowerSeries.X : R⟦X⟧) ^ (e i * (n + 1)) * u := by
    calc u - g = (u - g) * ((1 - (PowerSeries.X : R⟦X⟧) ^ e i) * u) := by rw [hu, mul_one]
      _ = ((u - g) * (1 - (PowerSeries.X : R⟦X⟧) ^ e i)) * u := by ring
      _ = (PowerSeries.X : R⟦X⟧) ^ (e i * (n + 1)) * u := by rw [hdiff, pow_mul]
  rw [heq]
  exact dvd_mul_of_dvd_left (pow_dvd_pow PowerSeries.X
    (le_mul_of_one_le_left (Nat.zero_le _) (Nat.pos_of_ne_zero (he i)))) u

private theorem coeff_prod_fin_pairs_eq_oddMacMahon (R : Type*) [CommRing R] {n N : ℕ}
    (hn : n ≤ N) :
    (∏ p : Fin N × Fin N,
        (((PowerSeries.oneSubXPowUnit R (2 * (p.1.1 + 1) + (2 * p.2.1 + 1)) (by omega))⁻¹ :
          R⟦X⟧ˣ) : R⟦X⟧)).coeff n = (oddMacMahonSeries R).coeff n := by
  classical
  set f : Fin N × Fin N → R⟦X⟧ := fun p ↦
    (((PowerSeries.oneSubXPowUnit R (2 * (p.1.1 + 1) + (2 * p.2.1 + 1)) (by omega))⁻¹ : R⟦X⟧ˣ) :
      R⟦X⟧)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun p : Fin N × Fin N ↦ p.1.1 + p.2.1 < N)]
  have hlow : (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1.1 + p.2.1 < N), f p) =
      ∏ r ∈ Finset.range N,
        (((PowerSeries.oneSubXPowUnit R (2 * (r + 1) + 1) (by omega))⁻¹ ^ (r + 1) : R⟦X⟧ˣ) :
          R⟦X⟧) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun p : Fin N × Fin N ↦ p.1.1 + p.2.1)
      (t := Finset.range N) (fun _ hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrN : r < N := Finset.mem_range.mp hr
    have hfilt : ((Finset.univ.filter fun p : Fin N × Fin N ↦ p.1.1 + p.2.1 < N).filter
        fun p ↦ p.1.1 + p.2.1 = r) =
        Finset.univ.filter fun p : Fin N × Fin N ↦ p.1.1 + p.2.1 = r := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
    rw [hfilt, Finset.prod_congr rfl (g := fun _ ↦
        (((PowerSeries.oneSubXPowUnit R (2 * (r + 1) + 1) (by omega))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
      (fun p hp ↦ by
        have hsum := (Finset.mem_filter.mp hp).2
        exact val_inv_oneSubXPowUnit_congr _ _ (by omega)),
      Finset.prod_const, card_pairs_add_eq N r hrN, Units.val_pow_eq_pow_val]
  have htail : PowerSeries.X ^ (n + 1) ∣
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1.1 + p.2.1 < N), f p) - 1 := by
    have h1 : (1 : R⟦X⟧) =
        ∏ _ ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1.1 + p.2.1 < N), (1 : R⟦X⟧) :=
      Finset.prod_const_one.symm
    rw [h1]
    refine dvd_prod_sub_prod_lim _ fun p hp ↦ ?_
    have hge : N ≤ p.1.1 + p.2.1 := not_lt.mp (Finset.mem_filter.mp hp).2
    have hdvd := PowerSeries.X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R)
      (2 * (p.1.1 + 1) + (2 * p.2.1 + 1)) (by omega) 1
    rw [zpow_one] at hdvd
    exact (pow_dvd_pow PowerSeries.X (by omega)).trans hdvd
  set P_low := ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1.1 + p.2.1 < N), f p
  set P_tail := ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ ¬ p.1.1 + p.2.1 < N), f p
  have hdvd_mul : PowerSeries.X ^ (n + 1) ∣ P_low * P_tail - P_low := by
    rw [show P_low * P_tail - P_low = P_low * (P_tail - 1) by ring]
    exact dvd_mul_of_dvd_right htail P_low
  rw [coeff_eq_of_X_pow_dvd_sub_lim hdvd_mul le_rfl, hlow,
    ← coeff_oddMacMahonSeries_eq_coeff_prod R (by omega : n ≤ 2 * N + 1)]

/-- **Formal Schur Cauchy Identity (coefficient form)**: for every commutative ring `R` and degree
`n : ℕ`, summing `[q^n] (s_μ(q^2, q^4, …) s_μ(q, q^3, …))` over all partitions `μ` of `m ≤ n / 3`
yields `(oddMacMahonSeries R).coeff n`. -/
theorem sum_schurEvenInf_mul_schurOddInf_coeff_eq_oddMacMahon (R : Type*) [CommRing R] (n : ℕ) :
    (∑ m ∈ Finset.range (n / 3 + 1), ∑ μ : m.Partition,
        (schurEvenInf R (YoungDiagram.ofPartition μ) *
          schurOddInf R (YoungDiagram.ofPartition μ)).coeff n) =
      (oddMacMahonSeries R).coeff n := by
  have hext : (∑ m ∈ Finset.range (n / 3 + 1), ∑ μ : m.Partition,
        (schurEvenInf R (YoungDiagram.ofPartition μ) *
          schurOddInf R (YoungDiagram.ofPartition μ)).coeff n) =
      ∑ m ∈ Finset.range (n + 1), ∑ μ : m.Partition,
        (schurEvenInf R (YoungDiagram.ofPartition μ) *
          schurOddInf R (YoungDiagram.ofPartition μ)).coeff n := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot ↦ ?_
    refine Finset.sum_eq_zero fun μ _ ↦ coeff_schurEvenInf_mul_schurOddInf_eq_zero_of_lt R ?_
    rw [YoungDiagram.card_ofPartition]; rw [Finset.mem_range] at hnot; omega
  have hfin : (∑ m ∈ Finset.range (n + 1), ∑ μ : m.Partition,
        (schurEvenInf R (YoungDiagram.ofPartition μ) *
          schurOddInf R (YoungDiagram.ofPartition μ)).coeff n) =
      (∑ m ∈ Finset.range (n + 1),
        MvPolynomial.aeval (fun p : Fin n × Fin n ↦
          (PowerSeries.X : R⟦X⟧) ^ (2 * (p.1.1 + 1) + (2 * p.2.1 + 1)))
          (MvPolynomial.hsymm (Fin n × Fin n) R m)).coeff n := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hprod_fun : (fun p : Fin n × Fin n ↦ evenAlphabet R n p.1 * oddAlphabet R n p.2) =
        fun p : Fin n × Fin n ↦ (PowerSeries.X : R⟦X⟧) ^ (2 * (p.1.1 + 1) + (2 * p.2.1 + 1)) := by
      funext p; rw [evenAlphabet_apply, oddAlphabet_apply, ← pow_add]
    rw [← hprod_fun, ← TauCeti.sum_aeval_schurPoly_mul_aeval_schurPoly, map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    exact coeff_eq_of_X_pow_dvd_sub_lim
      (X_pow_dvd_schurEvenInf_mul_schurOddInf_sub_aeval_schurPoly R n μ) (by omega)
  let e : Fin n × Fin n → ℕ := fun p ↦ 2 * (p.1.1 + 1) + (2 * p.2.1 + 1)
  have he : ∀ p : Fin n × Fin n, e p ≠ 0 := fun _ ↦ by dsimp only [e]; omega
  have hdvd := dvd_add (X_pow_dvd_prod_inv_oneSubXPowUnit_sub_prod_geom (R := R) e he n)
    (X_pow_dvd_prod_geom_sub_sum_aeval_hsymm (R := R) e he n)
  rw [sub_add_sub_cancel] at hdvd
  rw [hext, hfin, ← coeff_eq_of_X_pow_dvd_sub_lim hdvd le_rfl]
  exact coeff_prod_fin_pairs_eq_oddMacMahon R le_rfl

/-- Formal `HasSum` Cauchy identity `∑_μ s_μ(q^2, q^4, …) s_μ(q, q^3, …) = oddMacMahonSeries R` in
`PowerSeries.WithPiTopology` over all integer partitions. -/
theorem hasSum_schurEvenInf_mul_schurOddInf (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun μ : (Σ m : ℕ, m.Partition) ↦
      schurEvenInf R (YoungDiagram.ofPartition μ.2) *
        schurOddInf R (YoungDiagram.ofPartition μ.2))
      (oddMacMahonSeries R) := by
  classical
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  let S : Finset (Σ m : ℕ, m.Partition) := (Finset.range (n / 3 + 1)).sigma fun _ ↦ Finset.univ
  have hsupp : ∀ μ ∉ S, (schurEvenInf R (YoungDiagram.ofPartition μ.2) *
      schurOddInf R (YoungDiagram.ofPartition μ.2)).coeff n = 0 := by
    rintro ⟨m, μ⟩ hnot
    have hm : ¬ m < n / 3 + 1 := fun h ↦
      hnot (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h, Finset.mem_univ _⟩)
    apply coeff_schurEvenInf_mul_schurOddInf_eq_zero_of_lt R
    dsimp only; rw [YoungDiagram.card_ofPartition]; omega
  have hsum : ∑ x ∈ S, (schurEvenInf R (YoungDiagram.ofPartition x.2) *
      schurOddInf R (YoungDiagram.ofPartition x.2)).coeff n = (oddMacMahonSeries R).coeff n := by
    rw [Finset.sum_sigma, sum_schurEvenInf_mul_schurOddInf_coeff_eq_oddMacMahon]
  rw [← hsum]; exact hasSum_sum_of_ne_finset_zero hsupp

/-- Formal `tsum` Cauchy identity equating `∑' μ, s_μ(q^2, q^4, …) s_μ(q, q^3, …)` to
`oddMacMahonSeries R` over any Hausdorff commutative ring `R`. -/
theorem tsum_schurEvenInf_mul_schurOddInf (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (∑' μ : (Σ m : ℕ, m.Partition),
        schurEvenInf R (YoungDiagram.ofPartition μ.2) *
          schurOddInf R (YoungDiagram.ofPartition μ.2)) =
      oddMacMahonSeries R :=
  (hasSum_schurEvenInf_mul_schurOddInf R).tsum_eq

private theorem sigma_partition_ext {p q : Σ k : ℕ, k.Partition}
    (h : YoungDiagram.ofPartition p.2 = YoungDiagram.ofPartition q.2) : p = q := by
  rcases p with ⟨m₁, μ₁⟩; rcases q with ⟨m₂, μ₂⟩
  have hm : m₁ = m₂ := by
    rw [← YoungDiagram.card_ofPartition μ₁, h, YoungDiagram.card_ofPartition]
  subst hm; exact congrArg (Sigma.mk m₁) (YoungDiagram.ofPartition_injective h)

private def sigmaPartitionEquiv : (Σ m : ℕ, m.Partition) ≃ YoungDiagram where
  toFun p := YoungDiagram.ofPartition p.2
  invFun μ := ⟨μ.card, μ.toPartition rfl⟩
  left_inv _ := sigma_partition_ext (YoungDiagram.ofPartition_toPartition rfl)
  right_inv _ := YoungDiagram.ofPartition_toPartition rfl

/-- Formal `tsum` Cauchy identity indexed directly by `μ : YoungDiagram`. -/
theorem tsum_youngDiagram_schurEvenInf_mul_schurOddInf (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∑' μ : YoungDiagram, schurEvenInf R μ * schurOddInf R μ) = oddMacMahonSeries R := by
  rw [← sigmaPartitionEquiv.tsum_eq]
  exact tsum_schurEvenInf_mul_schurOddInf R

/-- **Coefficient stabilization of the Toeplitz determinant**: for every commutative ring `R` and
`n / 3 ≤ k`, `[q^n] det (R_{i - j}(q))_{1 ≤ i, j ≤ k} = [q^n] oddMacMahonSeries R`. -/
theorem coeff_toeplitz_pairingRankSeries_eq_oddMacMahon (R : Type*) [CommRing R] {k n : ℕ}
    (hk : n / 3 ≤ k) :
    ((Matrix.toeplitz k (pairingRankSeries R)).det).coeff n = (oddMacMahonSeries R).coeff n := by
  rw [finite_rank_determinant_coeff_of_div_le R hk,
    sum_schurEvenInf_mul_schurOddInf_coeff_eq_oddMacMahon]

/-- Exact `X`-adic approximation bound: `X ^ (3 * (k + 1))` divides the difference between the
`k × k` Toeplitz determinant and `oddMacMahonSeries R`. -/
theorem X_pow_dvd_det_toeplitz_sub_oddMacMahonSeries (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.X ^ (3 * (k + 1)) ∣
      (Matrix.toeplitz k (pairingRankSeries R)).det - oddMacMahonSeries R := by
  rw [PowerSeries.X_pow_dvd_iff]; intro n hn
  rw [map_sub, coeff_toeplitz_pairingRankSeries_eq_oddMacMahon R (by omega), sub_self]

/-- Unconditional coefficientwise domination over `ℤ` for all `k n : ℕ`:
`((Matrix.toeplitz k (pairingRankSeries ℤ)).det).coeff n` is bounded above by
`Combinatorics.weightedPartitionCount oddMacMahonAlpha n`. -/
theorem coeff_det_toeplitz_pairingRankSeries_int_le (k n : ℕ) :
    ((Matrix.toeplitz k (pairingRankSeries ℤ)).det).coeff n ≤
      (Combinatorics.weightedPartitionCount oddMacMahonAlpha n : ℤ) := by
  calc ((Matrix.toeplitz k (pairingRankSeries ℤ)).det).coeff n
      ≤ ((Matrix.toeplitz (max k (n / 3)) (pairingRankSeries ℤ)).det).coeff n :=
        coeff_det_toeplitz_pairingRankSeries_int_mono (le_max_left k (n / 3)) n
    _ = (oddMacMahonSeries ℤ).coeff n :=
        coeff_toeplitz_pairingRankSeries_eq_oddMacMahon ℤ (le_max_right k (n / 3))
    _ = (Combinatorics.weightedPartitionCount oddMacMahonAlpha n : ℤ) :=
        coeff_oddMacMahonSeries ℤ n

/-- **Limiting Rank Determinant Identity (formal `WithPiTopology` form)**: over any topological
commutative ring `R`, `det (R_{i - j}(q))_{1 ≤ i, j ≤ k}` converges coefficientwise as `k → ∞` to
`oddMacMahonSeries R`. -/
theorem tendsto_toeplitz_pairingRankSeries_formal (R : Type*) [CommRing R] [TopologicalSpace R] :
    Tendsto (fun k : ℕ ↦ (Matrix.toeplitz k (pairingRankSeries R)).det) atTop
      (𝓝 (oddMacMahonSeries R)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro n
  exact tendsto_atTop_of_eventually_const fun k (hk : n / 3 ≤ k) ↦
    coeff_toeplitz_pairingRankSeries_eq_oddMacMahon R hk

/-- **Limiting Rank Determinant Identity (formal `tprod` form)**: over any Hausdorff topological
commutative ring `R`, `det (R_{i - j}(q))_{1 ≤ i, j ≤ k}` converges coefficientwise as `k → ∞` to
`∏' r : ℕ, ((1 - X ^ (2 * (r + 1) + 1))⁻¹) ^ (r + 1)`. -/
theorem tendsto_toeplitz_pairingRankSeries_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    Tendsto (fun k : ℕ ↦ (Matrix.toeplitz k (pairingRankSeries R)).det) atTop
      (𝓝 (∏' r : ℕ,
        (((PowerSeries.oneSubXPowUnit R (2 * (r + 1) + 1) (by omega))⁻¹ ^ (r + 1) : R⟦X⟧ˣ) :
          R⟦X⟧))) := by
  rw [← oddMacMahonSeries_eq_tprod R]
  exact tendsto_toeplitz_pairingRankSeries_formal R

/-! ### 3. Analytic Convergence and Limiting Rank Determinant on `‖q‖ < 1` -/

private def HasAbsEval {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (f : 𝕜⟦X⟧) (v : 𝕜) : Prop :=
  HasSum (fun n : ℕ ↦ f.coeff n * q ^ n) v ∧ Summable (fun n : ℕ ↦ ‖f.coeff n * q ^ n‖)

private theorem hasAbsEval_zero {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) :
    HasAbsEval q (0 : 𝕜⟦X⟧) 0 := by
  simp only [HasAbsEval, map_zero, zero_mul, norm_zero]
  exact ⟨hasSum_zero, summable_zero⟩

private theorem hasAbsEval_one {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) :
    HasAbsEval q (1 : 𝕜⟦X⟧) 1 := by
  refine ⟨(hasSum_ite_eq 0 (1 : 𝕜)).congr_fun fun n ↦ ?_,
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_⟩
  · rw [PowerSeries.coeff_one]; split_ifs with h
    · subst h; simp
    · simp
  · rw [Finset.mem_singleton] at hn
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ False.elim (hn h), zero_mul, norm_zero]

private theorem hasAbsEval_X_pow {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (d : ℕ) :
    HasAbsEval q ((PowerSeries.X : 𝕜⟦X⟧) ^ d) (q ^ d) := by
  refine ⟨(hasSum_ite_eq d (q ^ d)).congr_fun fun n ↦ ?_,
    summable_of_ne_finset_zero (s := {d}) fun n hn ↦ ?_⟩
  · rw [PowerSeries.coeff_X_pow]; split_ifs with h
    · subst h; simp
    · simp
  · rw [Finset.mem_singleton] at hn
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ False.elim (hn h), zero_mul,
      norm_zero]

private theorem hasAbsEval_neg {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} {f : 𝕜⟦X⟧} {v : 𝕜}
    (hf : HasAbsEval q f v) : HasAbsEval q (-f) (-v) := by
  refine ⟨(hf.1.neg).congr_fun fun n ↦ by rw [map_neg, neg_mul],
    hf.2.congr fun n ↦ by rw [map_neg, neg_mul, norm_neg]⟩

private theorem hasAbsEval_sum {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} (s : Finset ι) {q : 𝕜}
    {f : ι → 𝕜⟦X⟧} {v : ι → 𝕜} (h : ∀ i ∈ s, HasAbsEval q (f i) (v i)) :
    HasAbsEval q (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasAbsEval_zero q
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨(ha'.1.add hs'.1).congr_fun fun n ↦ by rw [map_add, add_mul],
      (ha'.2.add hs'.2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
        rw [map_add, add_mul]; exact norm_add_le _ _⟩

private theorem hasSum_cauchy_seq {R : Type*} [NormedRing R] [CompleteSpace R] {a b : ℕ → R}
    {u v : R} (ha : HasSum a u) (hb : HasSum b v)
    (han : Summable fun n ↦ ‖a n‖) (hbn : Summable fun n ↦ ‖b n‖) :
    HasSum (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2) (u * v) := by
  have hsum := summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm han hbn)
  have heq : u * v = ∑' n, ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2 := by
    rw [← ha.tsum_eq, ← hb.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm han hbn
  rw [heq]; exact hsum.hasSum

private theorem summable_cauchy_nonneg {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ n, 0 ≤ b n)
    (ha : Summable a) (hb : Summable b) :
    Summable (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, a kl.1 * b kl.2) :=
  (hasSum_cauchy_seq ha.hasSum hb.hasSum
    (ha.congr fun n ↦ (Real.norm_of_nonneg (ha0 n)).symm)
    (hb.congr fun n ↦ (Real.norm_of_nonneg (hb0 n)).symm)).summable

private theorem hasAbsEval_mul {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    {f g : 𝕜⟦X⟧} {u v : 𝕜} (hf : HasAbsEval q f u) (hg : HasAbsEval q g v) :
    HasAbsEval q (f * g) (u * v) := by
  have hterm : ∀ n : ℕ, (f * g).coeff n * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n, (f.coeff kl.1 * q ^ kl.1) * (g.coeff kl.2 * q ^ kl.2) := by
    intro n; rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add, mul_mul_mul_comm]
  have hprod := hasSum_cauchy_seq hf.1 hg.1 hf.2 hg.2
  have hnorm_sum := summable_cauchy_nonneg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hf.2 hg.2
  refine ⟨hprod.congr_fun hterm,
    hnorm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_⟩
  rw [hterm n]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ le_of_eq (norm_mul _ _))

private theorem hasAbsEval_prod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {ι : Type*}
    (s : Finset ι) {q : 𝕜} {f : ι → 𝕜⟦X⟧} {v : ι → 𝕜} (h : ∀ i ∈ s, HasAbsEval q (f i) (v i)) :
    HasAbsEval q (∏ i ∈ s, f i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasAbsEval_one q
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact hasAbsEval_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem hasAbsEval_det {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {k : ℕ} {q : 𝕜}
    (M : Matrix (Fin k) (Fin k) 𝕜⟦X⟧) (E : Matrix (Fin k) (Fin k) 𝕜)
    (h : ∀ i j : Fin k, HasAbsEval q (M i j) (E i j)) :
    HasAbsEval q M.det E.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine hasAbsEval_sum Finset.univ fun σ _ ↦ ?_
  have hp := hasAbsEval_prod Finset.univ fun i _ ↦ h (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, Units.neg_smul, one_smul]; exact hasAbsEval_neg hp

/-- Analytic evaluation `R_m(q) = ∑' n : ℕ, [q^n] R_m(q) · q^n` in a normed field `𝕜`. -/
noncomputable def evalPairingRank (𝕜 : Type*) [NormedField 𝕜] (q : 𝕜) (m : ℤ) : 𝕜 :=
  ∑' n : ℕ, (pairingRankSeries 𝕜 m).coeff n * q ^ n

/-- Definitional unfolding of `evalPairingRank`. -/
theorem evalPairingRank_def (𝕜 : Type*) [NormedField 𝕜] (q : 𝕜) (m : ℤ) :
    evalPairingRank 𝕜 q m = ∑' n : ℕ, (pairingRankSeries 𝕜 m).coeff n * q ^ n := by rfl

@[simp] theorem evalPairingRank_zero (𝕜 : Type*) [NormedField 𝕜] (m : ℤ) :
    evalPairingRank 𝕜 0 m = if m = 0 then 1 else 0 := by
  rw [evalPairingRank_def, tsum_eq_single 0]
  · rw [pow_zero, mul_one, coeff_pairingRankSeries, pairingRankCount_zero_left]
    split_ifs <;> simp
  · intro n hn; rw [zero_pow hn, mul_zero]

/-- Absolute summability of `pairingRankSeries 𝕜 m` at `q` whenever `‖q‖ < 1`. -/
theorem summable_norm_pairingRankSeries {𝕜 : Type*} [NormedField 𝕜] (m : ℤ) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(pairingRankSeries 𝕜 m).coeff n * q ^ n‖) := by
  have hdom := Combinatorics.summable_real_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one (q := ‖q‖)
    (by rwa [abs_of_nonneg (norm_nonneg q)])
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [coeff_pairingRankSeries, norm_mul, norm_pow, Combinatorics.weightedPartitionCount_const_one]
  refine mul_le_mul_of_nonneg_right ((norm_natCast_le_real _).trans ?_)
    (pow_nonneg (norm_nonneg q) n)
  exact_mod_cast pairingRankCount_le_card n m

/-- Summability of `(pairingRankSeries 𝕜 m).coeff n * q ^ n` over `[CompleteSpace 𝕜]` when
`‖q‖ < 1`. -/
theorem summable_pairingRankSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (m : ℤ) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (pairingRankSeries 𝕜 m).coeff n * q ^ n) :=
  (summable_norm_pairingRankSeries m hq).of_norm

/-- `HasSum` expansion of `evalPairingRank 𝕜 q m` when `‖q‖ < 1`. -/
theorem hasSum_evalPairingRank {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (m : ℤ) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (pairingRankSeries 𝕜 m).coeff n * q ^ n) (evalPairingRank 𝕜 q m) :=
  (summable_pairingRankSeries m hq).hasSum

/-- For every `k : ℕ` and `‖q‖ < 1`, `(Matrix.toeplitz k (pairingRankSeries 𝕜)).det` evaluates via
`HasSum` to `(Matrix.toeplitz k (evalPairingRank 𝕜 q)).det`. -/
theorem hasSum_det_toeplitz_evalPairingRank {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((Matrix.toeplitz k (pairingRankSeries 𝕜)).det).coeff n * q ^ n)
      ((Matrix.toeplitz k (evalPairingRank 𝕜 q)).det) :=
  (hasAbsEval_det (Matrix.toeplitz k (pairingRankSeries 𝕜))
    (Matrix.toeplitz k (evalPairingRank 𝕜 q)) fun i j ↦ by
      rw [Matrix.toeplitz_apply, Matrix.toeplitz_apply]
      exact ⟨hasSum_evalPairingRank _ hq, summable_norm_pairingRankSeries _ hq⟩).1

/-- Series evaluation `(Matrix.toeplitz k (evalPairingRank 𝕜 q)).det = ∑' n, ...` for `‖q‖ < 1`. -/
theorem det_toeplitz_evalPairingRank_eq_tsum {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (Matrix.toeplitz k (evalPairingRank 𝕜 q)).det =
      ∑' n : ℕ, ((Matrix.toeplitz k (pairingRankSeries 𝕜)).det).coeff n * q ^ n :=
  (hasSum_det_toeplitz_evalPairingRank k hq).tsum_eq.symm

/-- Analytic evaluation `s_μ(q^2, q^4, …) = ∑' n : ℕ, [q^n] s_μ(q^2, q^4, …) · q^n` in `𝕜`. -/
noncomputable def evalSchurEven (𝕜 : Type*) [NormedField 𝕜] (q : 𝕜) (μ : YoungDiagram) : 𝕜 :=
  ∑' n : ℕ, (schurEvenInf 𝕜 μ).coeff n * q ^ n

/-- Definitional unfolding of `evalSchurEven`. -/
theorem evalSchurEven_def (𝕜 : Type*) [NormedField 𝕜] (q : 𝕜) (μ : YoungDiagram) :
    evalSchurEven 𝕜 q μ = ∑' n : ℕ, (schurEvenInf 𝕜 μ).coeff n * q ^ n := by rfl

/-- Analytic evaluation `s_μ(q, q^3, …) = ∑' n : ℕ, [q^n] s_μ(q, q^3, …) · q^n` in `𝕜`. -/
noncomputable def evalSchurOdd (𝕜 : Type*) [NormedField 𝕜] (q : 𝕜) (μ : YoungDiagram) : 𝕜 :=
  ∑' n : ℕ, (schurOddInf 𝕜 μ).coeff n * q ^ n

/-- Definitional unfolding of `evalSchurOdd`. -/
theorem evalSchurOdd_def (𝕜 : Type*) [NormedField 𝕜] (q : 𝕜) (μ : YoungDiagram) :
    evalSchurOdd 𝕜 q μ = ∑' n : ℕ, (schurOddInf 𝕜 μ).coeff n * q ^ n := by rfl

private theorem invQPochSeries_two_eq_prod (R : Type*) [CommRing R] (a : ℕ) :
    PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (a : ℤ) =
      ∏ j ∈ Finset.range a,
        (((PowerSeries.oneSubXPowUnit R (2 * (j + 1)) (by omega))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  set P : R⟦X⟧ := ∏ j ∈ Finset.range a,
    (((PowerSeries.oneSubXPowUnit R (2 * (j + 1)) (by omega))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  set Q : R⟦X⟧ := TauCeti.qPochhammer (PowerSeries.X ^ 2 : R⟦X⟧) (PowerSeries.X ^ 2) a
  have hIQ : PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (a : ℤ) * Q = 1 := by
    have h := PowerSeries.invQPochSeries_mul_qPochhammer R 2 Nat.one_le_ofNat
      (Int.natCast_nonneg a)
    rwa [Int.toNat_natCast] at h
  have hQP : Q * P = 1 := by
    dsimp only [Q, P]; rw [TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hv : 1 - (PowerSeries.X ^ 2 : R⟦X⟧) * (PowerSeries.X ^ 2) ^ j =
        ((PowerSeries.oneSubXPowUnit R (2 * (j + 1)) (by omega) : R⟦X⟧ˣ) : R⟦X⟧) := by
      rw [PowerSeries.val_oneSubXPowUnit]; ring
    rw [hv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (a : ℤ)
      = PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (a : ℤ) * (Q * P) := by rw [hQP, mul_one]
    _ = (PowerSeries.invQPochSeries R 2 Nat.one_le_ofNat (a : ℤ) * Q) * P := by ring
    _ = P := by rw [hIQ, one_mul]

private theorem exists_hasAbsEval_oneSubXPowUnit_inv {𝕜 : Type*} [NormedField 𝕜] {m : ℕ}
    (hm : m ≠ 0) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasAbsEval q (((PowerSeries.oneSubXPowUnit 𝕜 m hm)⁻¹ : 𝕜⟦X⟧ˣ) : 𝕜⟦X⟧) (1 - q ^ m)⁻¹ := by
  have hlt : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm
  have hgeom : HasSum (fun j : ℕ ↦ (q ^ m) ^ j) (1 - q ^ m)⁻¹ := by
    simpa only [Ring.inverse_eq_inv'] using hasSum_geometric_of_norm_lt_one hlt
  have hinj : Function.Injective (fun j : ℕ ↦ m * j) := mul_right_injective₀ hm
  have hcoeff : ∀ n : ℕ,
      (((PowerSeries.oneSubXPowUnit 𝕜 m hm)⁻¹ : 𝕜⟦X⟧ˣ) : 𝕜⟦X⟧).coeff n =
        if m ∣ n then 1 else 0 := fun n ↦ by
    rw [PowerSeries.val_inv_oneSubXPowUnit, PowerSeries.coeff_expand]
    by_cases hdvd : m ∣ n <;> simp [hdvd]
  have hsup : ∀ n : ℕ, n ∉ Set.range (fun j : ℕ ↦ m * j) →
      (((PowerSeries.oneSubXPowUnit 𝕜 m hm)⁻¹ : 𝕜⟦X⟧ˣ) : 𝕜⟦X⟧).coeff n * q ^ n = 0 := by
    intro n hn; have hnd : ¬ m ∣ n := fun ⟨j, hj⟩ ↦ hn ⟨j, hj.symm⟩
    rw [hcoeff n, ite_eq_right_iff.mpr fun h ↦ False.elim (hnd h), zero_mul]
  refine ⟨?_, (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_⟩
  · rw [← hinj.hasSum_iff hsup]
    refine hgeom.congr_fun fun j ↦ ?_
    rw [Function.comp_apply, hcoeff (m * j),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (dvd_mul_right m j)), one_mul, pow_mul]
  · rw [hcoeff n, norm_mul, norm_pow]; split_ifs <;> simp [pow_nonneg (norm_nonneg q) n]

private theorem exists_hasAbsEval_hSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (a : ℤ) :
    (∃ v : 𝕜, HasAbsEval q (hEvenSeries 𝕜 a) v) ∧
      ∃ w : 𝕜, HasAbsEval q (hOddSeries 𝕜 a) w := by
  by_cases ha : 0 ≤ a
  · have hinv : HasAbsEval q (PowerSeries.invQPochSeries 𝕜 2 Nat.one_le_ofNat a.toNat)
        (∏ j ∈ Finset.range a.toNat, (1 - q ^ (2 * (j + 1)))⁻¹) := by
      rw [invQPochSeries_two_eq_prod]
      exact hasAbsEval_prod _ fun j _ ↦ exists_hasAbsEval_oneSubXPowUnit_inv (by omega) hq
    rw [hEvenSeries_of_nonneg 𝕜 ha, hOddSeries_of_nonneg 𝕜 ha]
    exact ⟨⟨_, hasAbsEval_mul (hasAbsEval_X_pow q (2 * a.toNat)) hinv⟩,
      ⟨_, hasAbsEval_mul (hasAbsEval_X_pow q a.toNat) hinv⟩⟩
  · rw [hEvenSeries_of_neg 𝕜 (not_le.mp ha), hOddSeries_of_neg 𝕜 (not_le.mp ha)]
    exact ⟨⟨0, hasAbsEval_zero q⟩, ⟨0, hasAbsEval_zero q⟩⟩

private theorem hasAbsEval_schurEvenInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (μ : YoungDiagram) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasAbsEval q (schurEvenInf 𝕜 μ) (evalSchurEven 𝕜 q μ) := by
  have hex : ∃ v : 𝕜, HasAbsEval q (schurEvenInf 𝕜 μ) v := by
    rw [schurEvenInf_eq_det_hEvenSeries 𝕜 μ le_rfl]
    choose V hV using fun i j : Fin (μ.colLen 0) ↦
      (exists_hasAbsEval_hSeries hq ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).1
    exact ⟨(Matrix.of V).det, hasAbsEval_det _ (Matrix.of V) hV⟩
  obtain ⟨v, hv⟩ := hex
  rwa [evalSchurEven_def, hv.1.tsum_eq]

private theorem hasAbsEval_schurOddInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (μ : YoungDiagram) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasAbsEval q (schurOddInf 𝕜 μ) (evalSchurOdd 𝕜 q μ) := by
  have hex : ∃ v : 𝕜, HasAbsEval q (schurOddInf 𝕜 μ) v := by
    rw [schurOddInf_eq_det_hOddSeries 𝕜 μ le_rfl]
    choose V hV using fun i j : Fin (μ.colLen 0) ↦
      (exists_hasAbsEval_hSeries hq ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ))).2
    exact ⟨(Matrix.of V).det, hasAbsEval_det _ (Matrix.of V) hV⟩
  obtain ⟨v, hv⟩ := hex
  rwa [evalSchurOdd_def, hv.1.tsum_eq]

/-- Absolute summability of `schurEvenInf 𝕜 μ` at `q` for `‖q‖ < 1`. -/
theorem summable_norm_schurEvenInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (μ : YoungDiagram) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(schurEvenInf 𝕜 μ).coeff n * q ^ n‖) :=
  (hasAbsEval_schurEvenInf μ hq).2

/-- Absolute summability of `schurOddInf 𝕜 μ` at `q` for `‖q‖ < 1`. -/
theorem summable_norm_schurOddInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (μ : YoungDiagram) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(schurOddInf 𝕜 μ).coeff n * q ^ n‖) :=
  (hasAbsEval_schurOddInf μ hq).2

/-- Cauchy product `HasSum` evaluation of `schurEvenInf 𝕜 μ * schurOddInf 𝕜 μ` at `q`
(`‖q‖ < 1`). -/
theorem hasSum_schurEvenInf_mul_schurOddInf_eval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (μ : YoungDiagram) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (schurEvenInf 𝕜 μ * schurOddInf 𝕜 μ).coeff n * q ^ n)
      (evalSchurEven 𝕜 q μ * evalSchurOdd 𝕜 q μ) :=
  (hasAbsEval_mul (hasAbsEval_schurEvenInf μ hq) (hasAbsEval_schurOddInf μ hq)).1

private theorem intCast_coeff_schurEvenInf_mul_schurOddInf (S : Type*) [CommRing S]
    (μ : YoungDiagram) (n : ℕ) :
    (((schurEvenInf ℤ μ * schurOddInf ℤ μ).coeff n : ℤ) : S) =
      (schurEvenInf S μ * schurOddInf S μ).coeff n := by
  have hm := congrArg (PowerSeries.coeff n)
    (map_mul (PowerSeries.map (Int.castRingHom S)) (schurEvenInf ℤ μ) (schurOddInf ℤ μ))
  rwa [PowerSeries.coeff_map, map_schurEvenInf, map_schurOddInf, Int.coe_castRingHom] at hm

private theorem intCast_coeff_det_toeplitz (S : Type*) [CommRing S] (k n : ℕ) :
    (((Matrix.toeplitz k (pairingRankSeries ℤ)).det).coeff n : S) =
      ((Matrix.toeplitz k (pairingRankSeries S)).det).coeff n := by
  rw [← map_det_toeplitz_pairingRankSeries (Int.castRingHom S) k, PowerSeries.coeff_map,
    Int.coe_castRingHom]

/-- Termwise domination of `‖evalSchurEven 𝕜 q μ * evalSchurOdd 𝕜 q μ‖` by the real Schur product
evaluated at `‖q‖` for `‖q‖ < 1`. -/
theorem norm_evalSchurEven_mul_evalSchurOdd_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (μ : YoungDiagram) {q : 𝕜} (hq : ‖q‖ < 1) :
    ‖evalSchurEven 𝕜 q μ * evalSchurOdd 𝕜 q μ‖ ≤
      evalSchurEven ℝ ‖q‖ μ * evalSchurOdd ℝ ‖q‖ μ := by
  have hqn : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  have hK := hasAbsEval_mul (hasAbsEval_schurEvenInf μ hq) (hasAbsEval_schurOddInf μ hq)
  have hR := hasAbsEval_mul (hasAbsEval_schurEvenInf (𝕜 := ℝ) μ hqn)
    (hasAbsEval_schurOddInf (𝕜 := ℝ) μ hqn)
  rw [← hK.1.tsum_eq, ← hR.1.tsum_eq]
  refine (norm_tsum_le_tsum_norm hK.2).trans (hK.2.tsum_le_tsum (fun n ↦ ?_) hR.1.summable)
  rw [norm_mul, norm_pow, ← intCast_coeff_schurEvenInf_mul_schurOddInf 𝕜,
    ← intCast_coeff_schurEvenInf_mul_schurOddInf ℝ]
  exact mul_le_mul_of_nonneg_right
    (norm_intCast_le_of_nonneg (coeff_schurEvenInf_mul_schurOddInf_int_nonneg μ n))
    (pow_nonneg (norm_nonneg q) n)

private theorem summable_prod_schur_coeff_norm {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × (Σ m : ℕ, m.Partition) ↦
      ‖(schurEvenInf 𝕜 (YoungDiagram.ofPartition p.2.2) *
          schurOddInf 𝕜 (YoungDiagram.ofPartition p.2.2)).coeff p.1 * q ^ p.1‖) := by
  classical
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  have hsupp : ∀ (n : ℕ) (μ : Σ m : ℕ, m.Partition),
      μ ∉ ((Finset.range (n / 3 + 1)).sigma fun _ ↦ Finset.univ) →
        ‖(schurEvenInf 𝕜 (YoungDiagram.ofPartition μ.2) *
            schurOddInf 𝕜 (YoungDiagram.ofPartition μ.2)).coeff n * q ^ n‖ = 0 := by
    rintro n ⟨m, μ⟩ hnot
    have hm : ¬ m < n / 3 + 1 := fun h ↦
      hnot (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h, Finset.mem_univ _⟩)
    rw [coeff_schurEvenInf_mul_schurOddInf_eq_zero_of_lt 𝕜
      (by dsimp only; rw [YoungDiagram.card_ofPartition]; omega), zero_mul, norm_zero]
  refine ⟨fun n ↦ summable_of_ne_finset_zero (hsupp n), ?_⟩
  have hdom := Combinatorics.summable_real_weightedPartitionCount_mul_pow
    hasPolyWeightGrowth_oddMacMahonAlpha (q := ‖q‖) (by rwa [abs_of_nonneg (norm_nonneg q)])
  refine hdom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [tsum_eq_sum (hsupp n), Finset.sum_sigma, ← coeff_oddMacMahonSeries ℝ n,
    ← sum_schurEvenInf_mul_schurOddInf_coeff_eq_oddMacMahon ℝ n, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ ↦ ?_
  dsimp only
  rw [norm_mul, norm_pow, ← intCast_coeff_schurEvenInf_mul_schurOddInf 𝕜,
    ← intCast_coeff_schurEvenInf_mul_schurOddInf ℝ]
  exact mul_le_mul_of_nonneg_right
    (norm_intCast_le_of_nonneg (coeff_schurEvenInf_mul_schurOddInf_int_nonneg _ n))
    (pow_nonneg (norm_nonneg q) n)

/-- Absolute summability of the analytic Schur sum `∑' μ, ‖s_μ(q^2, …) s_μ(q, …)‖` on `‖q‖ < 1`. -/
theorem summable_norm_evalSchurEven_mul_evalSchurOdd {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun μ : (Σ m : ℕ, m.Partition) ↦
      ‖evalSchurEven 𝕜 q (YoungDiagram.ofPartition μ.2) *
        evalSchurOdd 𝕜 q (YoungDiagram.ofPartition μ.2)‖) := by
  have hprod := (summable_prod_schur_coeff_norm hq).comp_injective Prod.swap_injective
  have hswap : Summable (fun μ : (Σ m : ℕ, m.Partition) ↦
      ∑' n : ℕ, ‖(schurEvenInf 𝕜 (YoungDiagram.ofPartition μ.2) *
        schurOddInf 𝕜 (YoungDiagram.ofPartition μ.2)).coeff n * q ^ n‖) := by
    have := (summable_prod_of_nonneg (f := fun p : (Σ m : ℕ, m.Partition) × ℕ ↦
      ‖(schurEvenInf 𝕜 (YoungDiagram.ofPartition p.1.2) *
        schurOddInf 𝕜 (YoungDiagram.ofPartition p.1.2)).coeff p.2 * q ^ p.2‖)
      (fun _ ↦ norm_nonneg _)).mp hprod
    exact this.2
  refine hswap.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun μ ↦ ?_
  have hK := hasAbsEval_mul (hasAbsEval_schurEvenInf (YoungDiagram.ofPartition μ.2) hq)
    (hasAbsEval_schurOddInf (YoungDiagram.ofPartition μ.2) hq)
  rw [← hK.1.tsum_eq]
  exact norm_tsum_le_tsum_norm hK.2

private theorem tsum_comm_nat_sigma {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (F : ℕ → (Σ m : ℕ, m.Partition) → 𝕜) (g : (Σ m : ℕ, m.Partition) → 𝕜)
    (hFn : Summable fun p : ℕ × (Σ m : ℕ, m.Partition) ↦ ‖F p.1 p.2‖)
    (hg : Summable g)
    (hsupp : ∀ n : ℕ, ∀ μ ∉ ((Finset.range (n / 3 + 1)).sigma fun _ ↦ Finset.univ), F n μ = 0)
    (hcol : ∀ μ, HasSum (fun n ↦ F n μ) (g μ)) :
    (∑' m : ℕ, ∑ μ : m.Partition, g ⟨m, μ⟩) =
      ∑' n : ℕ, ∑ m ∈ Finset.range (n / 3 + 1), ∑ μ : m.Partition, F n ⟨m, μ⟩ := by
  have hF : Summable (Function.uncurry F) := hFn.of_norm
  have hrow : ∀ n : ℕ, Summable (F n) := fun n ↦ summable_of_ne_finset_zero (hsupp n)
  have hcomm := hF.tsum_comm' hrow (fun μ ↦ (hcol μ).summable)
  have heval : (fun μ ↦ ∑' n : ℕ, F n μ) = g := funext fun μ ↦ (hcol μ).tsum_eq
  have hlhs : (∑' μ : (Σ m : ℕ, m.Partition), ∑' n : ℕ, F n μ) =
      ∑' m : ℕ, ∑ μ : m.Partition, g ⟨m, μ⟩ := by
    rw [heval, hg.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
    exact tsum_congr fun _ ↦ tsum_fintype _
  have hrhs : (∑' n : ℕ, ∑' μ : (Σ m : ℕ, m.Partition), F n μ) =
      ∑' n : ℕ, ∑ m ∈ Finset.range (n / 3 + 1), ∑ μ : m.Partition, F n ⟨m, μ⟩ :=
    tsum_congr fun n ↦ by rw [tsum_eq_sum (hsupp n), Finset.sum_sigma]
  rw [← hlhs, hcomm, hrhs]

/-- Analytic finite Toeplitz determinant identity on `‖q‖ < 1`:
`det (R_{i - j}(q))_{1 ≤ i, j ≤ k}` equals the convergent sum of
`evalSchurEven 𝕜 q μ * evalSchurOdd 𝕜 q μ` over partitions `μ` with at most `k` parts. -/
theorem det_toeplitz_evalPairingRank_eq_tsum_schur {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (Matrix.toeplitz k (evalPairingRank 𝕜 q)).det =
      ∑' m : ℕ, ∑ μ : m.Partition,
        if μ.parts.card ≤ k then
          evalSchurEven 𝕜 q (YoungDiagram.ofPartition μ) *
            evalSchurOdd 𝕜 q (YoungDiagram.ofPartition μ)
        else 0 := by
  classical
  have hcomm := tsum_comm_nat_sigma
    (fun n μ ↦ if μ.2.parts.card ≤ k then
      (schurEvenInf 𝕜 (YoungDiagram.ofPartition μ.2) *
        schurOddInf 𝕜 (YoungDiagram.ofPartition μ.2)).coeff n * q ^ n else 0)
    (fun μ ↦ if μ.2.parts.card ≤ k then
      evalSchurEven 𝕜 q (YoungDiagram.ofPartition μ.2) *
        evalSchurOdd 𝕜 q (YoungDiagram.ofPartition μ.2) else 0)
    ((summable_prod_schur_coeff_norm hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ by
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _)
    (((summable_norm_evalSchurEven_mul_evalSchurOdd hq).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun μ ↦ by
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _).of_norm)
    (fun n μ hnot ↦ by
      split_ifs
      · have hm : ¬ μ.1 < n / 3 + 1 := fun h ↦
          hnot (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h, Finset.mem_univ _⟩)
        rw [coeff_schurEvenInf_mul_schurOddInf_eq_zero_of_lt 𝕜
          (by rw [YoungDiagram.card_ofPartition]; omega), zero_mul]
      · rfl)
    (fun μ ↦ by
      split_ifs
      · exact hasSum_schurEvenInf_mul_schurOddInf_eval _ hq
      · exact hasSum_zero)
  rw [hcomm, det_toeplitz_evalPairingRank_eq_tsum k hq]
  refine tsum_congr fun n ↦ ?_
  rw [finite_rank_determinant_coeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun μ _ ↦ by split_ifs <;> simp

/-- `HasProd` identity equating `∏' r, ((1 - q ^ (2*(r+1)+1))^(r+1))⁻¹` to the analytic generating
series of `oddMacMahonAlpha` on `‖q‖ < 1`. -/
theorem hasProd_oddMacMahon_eval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    HasProd (fun r : ℕ ↦ ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹)
      (∑' n : ℕ, (Combinatorics.weightedPartitionCount oddMacMahonAlpha n : 𝕜) * q ^ n) := by
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * (r + 1)) := fun a b h ↦ by
    dsimp only at h; omega
  have hp := (hinj.hasProd_iff (f := fun m : ℕ ↦
      ((1 - q ^ (m + 1)) ^ oddMacMahonAlpha (m + 1))⁻¹)
    (fun m hm ↦ by rw [not_mem_range_two_mul_succ hm, pow_zero, inv_one])).mpr
    (Combinatorics.hasProd_weightedPartitionCount hasPolyWeightGrowth_oddMacMahonAlpha hq)
  exact hp.congr_fun fun r ↦ by
    dsimp only [Function.comp_apply]; rw [oddMacMahonAlpha_two_mul_add_one]

/-- Unconditional convergence (`Multipliable`) of the odd-exponent MacMahon product on `‖q‖ < 1`. -/
theorem multipliable_inv_one_sub_odd_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Multipliable (fun r : ℕ ↦ ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹) :=
  (hasProd_oddMacMahon_eval hq).multipliable

/-- Analytic infinite-product identity for `oddMacMahonAlpha` on `‖q‖ < 1`. -/
theorem tsum_oddMacMahon_eq_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Combinatorics.weightedPartitionCount oddMacMahonAlpha n : 𝕜) * q ^ n) =
      ∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹ :=
  (hasProd_oddMacMahon_eval hq).tprod_eq.symm

/-- Non-vanishing of `∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹` on `‖q‖ < 1`. -/
theorem tprod_inv_one_sub_odd_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) :
    (∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹) ≠ 0 := by
  rw [← tsum_oddMacMahon_eq_tprod hq,
    Combinatorics.tsum_weightedPartitionCount_eq_tprod hasPolyWeightGrowth_oddMacMahonAlpha hq]
  exact Combinatorics.tprod_inv_one_sub_pow_ne_zero hasPolyWeightGrowth_oddMacMahonAlpha hq

/-- **Analytic Schur Cauchy Identity on `‖q‖ < 1`**: over any complete normed field `𝕜`,
`∑' m : ℕ, ∑ μ : m.Partition, s_μ(q^2, q^4, …) s_μ(q, q^3, …)` converges to
`∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹`. -/
theorem tsum_evalSchurEven_mul_evalSchurOdd_eq_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' m : ℕ, ∑ μ : m.Partition,
        evalSchurEven 𝕜 q (YoungDiagram.ofPartition μ) *
          evalSchurOdd 𝕜 q (YoungDiagram.ofPartition μ)) =
      ∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹ := by
  have hcomm := tsum_comm_nat_sigma
    (fun n μ ↦ (schurEvenInf 𝕜 (YoungDiagram.ofPartition μ.2) *
      schurOddInf 𝕜 (YoungDiagram.ofPartition μ.2)).coeff n * q ^ n)
    (fun μ ↦ evalSchurEven 𝕜 q (YoungDiagram.ofPartition μ.2) *
      evalSchurOdd 𝕜 q (YoungDiagram.ofPartition μ.2))
    (summable_prod_schur_coeff_norm hq)
    (summable_norm_evalSchurEven_mul_evalSchurOdd hq).of_norm
    (fun n μ hnot ↦ by
      have hm : ¬ μ.1 < n / 3 + 1 := fun h ↦
        hnot (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr h, Finset.mem_univ _⟩)
      rw [coeff_schurEvenInf_mul_schurOddInf_eq_zero_of_lt 𝕜
        (by rw [YoungDiagram.card_ofPartition]; omega), zero_mul])
    (fun _ ↦ hasSum_schurEvenInf_mul_schurOddInf_eval _ hq)
  rw [hcomm, ← tsum_oddMacMahon_eq_tprod hq]
  refine tsum_congr fun n ↦ ?_
  rw [← coeff_oddMacMahonSeries 𝕜 n, ← sum_schurEvenInf_mul_schurOddInf_coeff_eq_oddMacMahon 𝕜 n,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm

/-- Absolute summability of `‖evalSchurEven 𝕜 q μ * evalSchurOdd 𝕜 q μ‖` indexed directly by
`μ : YoungDiagram` when `‖q‖ < 1`. -/
theorem summable_youngDiagram_norm_evalSchurEven_mul_evalSchurOdd {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun μ : YoungDiagram ↦ ‖evalSchurEven 𝕜 q μ * evalSchurOdd 𝕜 q μ‖) := by
  rw [← sigmaPartitionEquiv.summable_iff]
  exact summable_norm_evalSchurEven_mul_evalSchurOdd hq

/-- Analytic Schur Cauchy identity indexed directly by `μ : YoungDiagram` on `‖q‖ < 1`. -/
theorem tsum_youngDiagram_evalSchurEven_mul_evalSchurOdd_eq_tprod {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' μ : YoungDiagram, evalSchurEven 𝕜 q μ * evalSchurOdd 𝕜 q μ) =
      ∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹ := by
  rw [← sigmaPartitionEquiv.tsum_eq]
  have hs := (summable_norm_evalSchurEven_mul_evalSchurOdd hq).of_norm
  have hsig : (∑' μ : (Σ m : ℕ, m.Partition),
      evalSchurEven 𝕜 q (YoungDiagram.ofPartition μ.2) *
        evalSchurOdd 𝕜 q (YoungDiagram.ofPartition μ.2)) =
      ∑' m : ℕ, ∑ μ : m.Partition,
        evalSchurEven 𝕜 q (YoungDiagram.ofPartition μ) *
          evalSchurOdd 𝕜 q (YoungDiagram.ofPartition μ) := by
    rw [hs.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
    exact tsum_congr fun _ ↦ tsum_fintype _
  dsimp only [sigmaPartitionEquiv, Equiv.coe_fn_mk, Function.comp_def]
  rw [hsig, tsum_evalSchurEven_mul_evalSchurOdd_eq_tprod hq]

/-- **Limiting Rank Determinant Identity (analytic form on `‖q‖ < 1`)**: over any complete normed
field `𝕜` and `q : 𝕜` with `‖q‖ < 1`, `det (R_{i - j}(q))_{1 ≤ i, j ≤ k}` converges as `k → ∞` to
`∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹`. -/
theorem tendsto_det_toeplitz_evalPairingRank {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Tendsto (fun k : ℕ ↦ (Matrix.toeplitz k (evalPairingRank 𝕜 q)).det) atTop
      (𝓝 (∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹)) := by
  have hbound := Combinatorics.summable_real_weightedPartitionCount_mul_pow
    hasPolyWeightGrowth_oddMacMahonAlpha (q := ‖q‖) (by rwa [abs_of_nonneg (norm_nonneg q)])
  have htend : Tendsto
      (fun k : ℕ ↦ ∑' n : ℕ, ((Matrix.toeplitz k (pairingRankSeries 𝕜)).det).coeff n * q ^ n)
      atTop
      (𝓝 (∑' n : ℕ, (Combinatorics.weightedPartitionCount oddMacMahonAlpha n : 𝕜) * q ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n ↦ ?_) (Eventually.of_forall ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (n / 3)] with k hk
      rw [coeff_toeplitz_pairingRankSeries_eq_oddMacMahon 𝕜 hk, coeff_oddMacMahonSeries]
    · intro k n
      rw [← intCast_coeff_det_toeplitz 𝕜 k n, norm_mul, norm_pow]
      have hle : (((Matrix.toeplitz k (pairingRankSeries ℤ)).det).coeff n : ℝ) ≤
          (Combinatorics.weightedPartitionCount oddMacMahonAlpha n : ℝ) := by
        exact_mod_cast coeff_det_toeplitz_pairingRankSeries_int_le k n
      have hnn := coeff_det_toeplitz_pairingRankSeries_int_nonneg k n
      exact mul_le_mul_of_nonneg_right ((norm_intCast_le_of_nonneg hnn).trans hle)
        (pow_nonneg (norm_nonneg q) n)
  rw [← tsum_oddMacMahon_eq_tprod hq]
  exact htend.congr fun k ↦ (det_toeplitz_evalPairingRank_eq_tsum k hq).symm

/-- **Complex analytic limiting rank determinant identity** for `q : ℂ` with `‖q‖ < 1`. -/
theorem complex_limiting_rank_determinant {q : ℂ} (hq : ‖q‖ < 1) :
    Tendsto (fun k : ℕ ↦ (Matrix.toeplitz k (evalPairingRank ℂ q)).det) atTop
      (𝓝 (∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹)) ∧
    (∑' m : ℕ, ∑ μ : m.Partition,
        evalSchurEven ℂ q (YoungDiagram.ofPartition μ) *
          evalSchurOdd ℂ q (YoungDiagram.ofPartition μ)) =
      ∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹ :=
  ⟨tendsto_det_toeplitz_evalPairingRank hq, tsum_evalSchurEven_mul_evalSchurOdd_eq_tprod hq⟩

/-- **Real analytic limiting rank determinant identity** for `q : ℝ` with `|q| < 1` (including
strict positivity of the limiting infinite product on `(-1, 1)`). -/
theorem real_limiting_rank_determinant {q : ℝ} (hq : |q| < 1) :
    Tendsto (fun k : ℕ ↦ (Matrix.toeplitz k (evalPairingRank ℝ q)).det) atTop
      (𝓝 (∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹)) ∧
    (∑' m : ℕ, ∑ μ : m.Partition,
        evalSchurEven ℝ q (YoungDiagram.ofPartition μ) *
          evalSchurOdd ℝ q (YoungDiagram.ofPartition μ)) =
      ∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹ ∧
    0 < ∏' r : ℕ, ((1 - q ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹ := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  refine ⟨tendsto_det_toeplitz_evalPairingRank hqn,
    tsum_evalSchurEven_mul_evalSchurOdd_eq_tprod hqn, ?_⟩
  rw [← tsum_oddMacMahon_eq_tprod hqn]
  exact Combinatorics.tsum_real_weightedPartitionCount_pos hasPolyWeightGrowth_oddMacMahonAlpha hq

/-! ### 4. Comparison with MacMahon's Plane-Partition Product and Small-Degree Benchmarks -/

/-- `oddMacMahonAlpha` retains the exact linear multiplicity `id r = r` of MacMahon's product,
placed at the odd exponent `2 * r + 1`. -/
theorem oddMacMahonAlpha_eq_id_at_odd (r : ℕ) :
    oddMacMahonAlpha (2 * r + 1) = id r :=
  oddMacMahonAlpha_two_mul_add_one r

/-- Every coefficient of `oddMacMahonSeries` is bounded above by the corresponding plane-partition
count `Nat.card {π : PlanePartition // π.volume = n}`. -/
theorem weightedPartitionCount_oddMacMahonAlpha_le_planePartition (n : ℕ) :
    Combinatorics.weightedPartitionCount oddMacMahonAlpha n ≤
      Nat.card {π : PlanePartition // π.volume = n} := by
  rw [← Combinatorics.weightedPartitionCount_id]
  exact Combinatorics.weightedPartitionCount_mono fun m _ _ ↦ oddMacMahonAlpha_le m

/-- At `n = 1`, `weightedPartitionCount oddMacMahonAlpha 1 = 0`. -/
theorem weightedPartitionCount_oddMacMahonAlpha_one :
    Combinatorics.weightedPartitionCount oddMacMahonAlpha 1 = 0 := by simp

@[simp] theorem weightedPartitionCount_oddMacMahonAlpha_two :
    Combinatorics.weightedPartitionCount oddMacMahonAlpha 2 = 0 := by
  rw [← Combinatorics.weightedPartitionCompute_eq]; decide

@[simp] theorem weightedPartitionCount_oddMacMahonAlpha_three :
    Combinatorics.weightedPartitionCount oddMacMahonAlpha 3 = 1 := by
  rw [← Combinatorics.weightedPartitionCompute_eq]; decide

@[simp] theorem weightedPartitionCount_oddMacMahonAlpha_four :
    Combinatorics.weightedPartitionCount oddMacMahonAlpha 4 = 0 := by
  rw [← Combinatorics.weightedPartitionCompute_eq]; decide

@[simp] theorem weightedPartitionCount_oddMacMahonAlpha_five :
    Combinatorics.weightedPartitionCount oddMacMahonAlpha 5 = 2 := by
  rw [← Combinatorics.weightedPartitionCompute_eq]; decide

@[simp] theorem weightedPartitionCount_oddMacMahonAlpha_six :
    Combinatorics.weightedPartitionCount oddMacMahonAlpha 6 = 1 := by
  rw [← Combinatorics.weightedPartitionCompute_eq]; decide

/-- Linear coefficient `[X^1] (oddMacMahonSeries R) = 0`. -/
theorem coeff_one_oddMacMahonSeries (R : Type*) [CommRing R] :
    (oddMacMahonSeries R).coeff 1 = 0 := by simp

/-- Quadratic coefficient `[X^2] (oddMacMahonSeries R) = 0`. -/
theorem coeff_two_oddMacMahonSeries (R : Type*) [CommRing R] :
    (oddMacMahonSeries R).coeff 2 = 0 := by simp

/-- Cubic coefficient `[X^3] (oddMacMahonSeries R) = 1`. -/
theorem coeff_three_oddMacMahonSeries (R : Type*) [CommRing R] :
    (oddMacMahonSeries R).coeff 3 = 1 := by simp

/-- Degree-`5` coefficient `[X^5] (oddMacMahonSeries R) = 2`. -/
theorem coeff_five_oddMacMahonSeries (R : Type*) [CommRing R] :
    (oddMacMahonSeries R).coeff 5 = 2 := by simp

/-- Over any nontrivial commutative ring `R`, `oddMacMahonSeries R` differs from
`PowerSeries.macMahonSeries R` (and at `n = 2` over `ℤ`, `0 ≠ 3`). -/
theorem oddMacMahonSeries_ne_macMahonSeries (R : Type*) [CommRing R] [Nontrivial R] :
    oddMacMahonSeries R ≠ PowerSeries.macMahonSeries R := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [coeff_one_oddMacMahonSeries, PowerSeries.coeff_one_macMahonSeries] at h1
  exact zero_ne_one h1

/-- **MacMahon Plane-Partition Comparison**: `PlanePartition.generatingSeries R` equals
`PowerSeries.macMahonSeries R = PowerSeries.weightedPartitionSeries R id` (with factor multiplicity
`r + 1` at exponent `r + 1`), whereas the limiting Toeplitz determinant `oddMacMahonSeries R =
PowerSeries.weightedPartitionSeries R oddMacMahonAlpha` places the same linear multiplicity `r + 1`
at the odd exponent `2 * (r + 1) + 1`, with `(macMahonSeries ℤ).coeff 2 = 3 ≠ 0 =
(oddMacMahonSeries ℤ).coeff 2`. -/
theorem macMahon_comparison_remark (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    PlanePartition.generatingSeries R = PowerSeries.macMahonSeries R ∧
    PowerSeries.macMahonSeries R = PowerSeries.weightedPartitionSeries R id ∧
    oddMacMahonSeries R = PowerSeries.weightedPartitionSeries R oddMacMahonAlpha ∧
    (∀ r : ℕ, oddMacMahonAlpha (2 * r + 1) = id r ∧ oddMacMahonAlpha (2 * r) = 0) ∧
    PowerSeries.macMahonSeries R =
      (∏' r : ℕ,
        (((PowerSeries.oneSubXPowUnit R (r + 1) r.succ_ne_zero)⁻¹ ^ (r + 1) : R⟦X⟧ˣ) : R⟦X⟧)) ∧
    oddMacMahonSeries R =
      (∏' r : ℕ,
        (((PowerSeries.oneSubXPowUnit R (2 * (r + 1) + 1) (by omega))⁻¹ ^ (r + 1) : R⟦X⟧ˣ) :
          R⟦X⟧)) ∧
    ((PowerSeries.macMahonSeries ℤ).coeff 2 = 3 ∧ (oddMacMahonSeries ℤ).coeff 2 = 0) :=
  ⟨PlanePartition.generatingSeries_eq_macMahonSeries R,
    (PowerSeries.weightedPartitionSeries_id_eq_macMahonSeries R).symm,
    oddMacMahonSeries_def R,
    fun r ↦ ⟨oddMacMahonAlpha_eq_id_at_odd r, oddMacMahonAlpha_two_mul r⟩,
    PowerSeries.macMahonSeries_eq_tprod,
    oddMacMahonSeries_eq_tprod R,
    ⟨PowerSeries.coeff_two_macMahonSeries ℤ, coeff_two_oddMacMahonSeries ℤ⟩⟩

/-- Concrete analytic benchmark at `q = 1 / 2`: the limiting Toeplitz determinant at `q = 1 / 2`
strictly exceeds `1` and is strictly bounded above by MacMahon's plane-partition series at
`q = 1 / 2`. -/
theorem analytic_oddMacMahon_half_lt_planePartition_half :
    (1 : ℝ) < ∏' r : ℕ, ((1 - (1 / 2 : ℝ) ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹ ∧
    (∏' r : ℕ, ((1 - (1 / 2 : ℝ) ^ (2 * (r + 1) + 1)) ^ (r + 1))⁻¹) <
      ∑' n : ℕ, (Nat.card {π : PlanePartition // π.volume = n} : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hodd_sum := Combinatorics.summable_real_weightedPartitionCount_mul_pow
    hasPolyWeightGrowth_oddMacMahonAlpha (q := (1 / 2 : ℝ)) (by norm_num)
  have hid_sum := Combinatorics.summable_real_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_id (q := (1 / 2 : ℝ)) (by norm_num)
  rw [← tsum_oddMacMahon_eq_tprod (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
  refine ⟨?_, ?_⟩
  · have hle := hodd_sum.sum_le_tsum ({0, 3} : Finset ℕ) fun _ _ ↦ by positivity
    rw [Finset.sum_pair (by decide), Combinatorics.weightedPartitionCount_zero,
      weightedPartitionCount_oddMacMahonAlpha_three] at hle
    norm_num at hle; linarith
  · simp_rw [← Combinatorics.weightedPartitionCount_id]
    refine hodd_sum.tsum_lt_tsum (i := 2) (fun n ↦ ?_) ?_ hid_sum
    · exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr
          (Combinatorics.weightedPartitionCount_mono fun m _ _ ↦ oddMacMahonAlpha_le m))
        (by positivity)
    · rw [weightedPartitionCount_oddMacMahonAlpha_two, Combinatorics.weightedPartitionCount_id_two]
      norm_num

end Papers.arxiv_2608_22291
