module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28186.Defs
public import Papers.arxiv_2610_28186.LatticeFactorization

import Papers.arxiv_2610_28186.SeriesTools
import Papers.arxiv_2610_28186.CoreCoordinates
import Papers.arxiv_2610_28186.ThetaKernel
import Papers.arxiv_2610_28186.OneFactorBoundary
import Papers.arxiv_2610_28186.LocalCompensation1
import Papers.arxiv_2610_28186.LocalCompensation2
import Papers.arxiv_2610_28186.CompensatedKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nine-Factor Positivity via Disjoint Lattice Slot Regrouping

Formalization of the positive direction of Section 6 (`sec:nine-factors`, Theorem
`thm:nine-factors`) of `arXiv:2610.28186`:

- **Lemma `lem:compensation-differences`**: $(1 - q^{10h})^r \mathsf{E} \ge 0$,
  $(1 - q^{10h})^r \mathsf{B} \ge 0$, and $(1 - q^{10h})^r \mathsf{C} \ge 0$ for all $h \ge 1$
  and $r \in \{1, 2\}$.
- **Shifted local compensations (`eq:shifted-local-compensations`)**:
  $\mathsf{B} + q^{3 + 10h} \mathsf{A} \ge 0$ and $\mathsf{C} + q^{3 + 10h} \mathsf{A}' \ge 0$
  for all $h \in \mathbb{N}$.
- **Theorem `thm:nine-factors` (positive direction)**:
  $\mathcal{G}_9 = \Omega / ([5]_z D) \in \mathbb{N}[u, u^{-1}, z, z^{-1}][[q]]$ and
  $D(q)^M \Psi(u, z, q) / [5]_z \in \mathbb{N}[u, u^{-1}, z, z^{-1}][[q]]$ for every
  $0 \le M \le 9$.

All results are proved under standard Lean axioms.

## Main declarations

- `isNonnegUQ_one_sub_mul_kernelE`, `isNonnegUQ_one_sub_mul_kernelB`,
  `isNonnegUQ_one_sub_mul_kernelC`: Lemma `lem:compensation-differences`.
- `isNonnegUQ_kernelB_add_shifted_kernelA`, `isNonnegUQ_kernelC_add_shifted_kernelA'`:
  shifted local compensations (`eq:shifted-local-compensations`).
- `isNonnegUZQ_nineFactorSeries`, `isNonnegUZQ_eulerDUZQ_pow_mul_quotientSeries`:
  positive direction of Theorem `thm:nine-factors`.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 6:
  Lemma `lem:compensation-differences`, Equation `eq:shifted-local-compensations`, Equation
  `eq:nine-slot-expansion`, and the positive direction of Theorem `thm:nine-factors`.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial Finset

/-! ### Lemma `lem:compensation-differences`: difference estimates -/

private lemma isNonnegZ_prod_eulerFactorInv (s : Finset ℕ) :
    IsNonnegZ (∏ k ∈ s, eulerFactorInv k) := by
  induction s using Finset.induction_on with
  | empty => simpa using isNonnegZ_one
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact isNonnegZ_mul (isNonnegZ_eulerFactorInv a) ih

private lemma coeff_zero_prod_eulerFactorInv (s : Finset ℕ) :
    (∏ k ∈ s, eulerFactorInv k).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_zero_eulerFactorInv k

private lemma isNonnegZ_sub_one_of_coeff_zero {f : SeriesZ} (hf : IsNonnegZ f)
    (h0 : 1 ≤ f.coeff 0) : IsNonnegZ (f - 1) :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [map_sub, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn; linarith
    · rw [sub_zero]; exact isNonnegZ_iff.mp hf n

private lemma isNonnegZ_prod_eulerFactorInv_sub {s₁ s₂ : Finset ℕ} (hsub : s₁ ⊆ s₂) :
    IsNonnegZ ((∏ k ∈ s₂, eulerFactorInv k) - ∏ k ∈ s₁, eulerFactorInv k) := by
  rw [← Finset.prod_sdiff hsub,
    show (∏ k ∈ s₂ \ s₁, eulerFactorInv k) * (∏ k ∈ s₁, eulerFactorInv k) -
        ∏ k ∈ s₁, eulerFactorInv k =
      (∏ k ∈ s₁, eulerFactorInv k) * ((∏ k ∈ s₂ \ s₁, eulerFactorInv k) - 1) by ring]
  exact isNonnegZ_mul (isNonnegZ_prod_eulerFactorInv s₁)
    (isNonnegZ_sub_one_of_coeff_zero (isNonnegZ_prod_eulerFactorInv _)
      (by rw [coeff_zero_prod_eulerFactorInv]))

private noncomputable def eulerSkipProd (d M : ℕ) : SeriesZ :=
  ∏ k ∈ (Icc 2 M).erase d, eulerFactorInv k

private lemma eulerSkipProd_telescope (d M : ℕ) :
    eulerSkipProd d M =
      1 + ∑ m ∈ (Icc 2 M).erase d, (PowerSeries.X : SeriesZ) ^ m * eulerSkipProd d m := by
  induction M with
  | zero =>
    simp [eulerSkipProd]
  | succ M ih =>
    by_cases hM : M = 0
    · subst hM; simp [eulerSkipProd]
    · by_cases hMd : M + 1 = d
      · have hset : (Icc 2 (M + 1)).erase d = (Icc 2 M).erase d := by
          ext k; simp only [mem_erase, mem_Icc]; omega
        simp only [eulerSkipProd, hset]
        exact ih
      · have hset : (Icc 2 (M + 1)).erase d = insert (M + 1) ((Icc 2 M).erase d) := by
          ext k; simp only [mem_erase, mem_Icc, mem_insert]; omega
        have hnot : M + 1 ∉ (Icc 2 M).erase d := by simp
        have hstep : eulerSkipProd d (M + 1) =
            eulerSkipProd d M + (PowerSeries.X : SeriesZ) ^ (M + 1) * eulerSkipProd d (M + 1) := by
          have hmul : eulerSkipProd d (M + 1) = eulerFactorInv (M + 1) * eulerSkipProd d M := by
            simp only [eulerSkipProd, hset, prod_insert hnot]
          calc eulerSkipProd d (M + 1)
              = (1 + PowerSeries.X ^ (M + 1) * eulerFactorInv (M + 1)) * eulerSkipProd d M := by
                rw [hmul, ← eulerFactorInv_eq_one_add_X_pow_mul (by omega)]
            _ = eulerSkipProd d M + PowerSeries.X ^ (M + 1) * eulerSkipProd d (M + 1) := by
                rw [hmul]; ring
        rw [hstep, ih, hset, sum_insert hnot]
        ring

private lemma one_sub_mul_one_sub_mul_eulerEInv {d : ℕ} (hd : 2 ≤ d) :
    (1 - PowerSeries.X ^ d) * (1 - PowerSeries.X) * eulerEInv =
      eulerProd (fun k ↦ if k = 1 ∨ k = d then 0 else 1) := by
  have hE : eulerEInv =
      eulerFactorInv 1 * eulerFactorInv d *
        eulerProd (fun k ↦ if k = 1 ∨ k = d then 0 else 1) := by
    rw [← eulerProd_const_one, ← pow_one (eulerFactorInv 1), ← eulerProd_single le_rfl 1,
      ← pow_one (eulerFactorInv d), ← eulerProd_single (by omega : 1 ≤ d) 1,
      ← eulerProd_add, ← eulerProd_add]
    exact eulerProd_congr fun k _ ↦ by
      by_cases hk1 : k = 1
      · subst hk1; simp [show (1 : ℕ) ≠ d by omega]
      · by_cases hkd : k = d
        · subst hkd; simp [hk1]
        · simp [hk1, hkd]
  rw [hE,
    show (1 - PowerSeries.X ^ d) * (1 - PowerSeries.X) *
        (eulerFactorInv 1 * eulerFactorInv d *
          eulerProd (fun k ↦ if k = 1 ∨ k = d then 0 else 1)) =
      ((1 - PowerSeries.X ^ d) * eulerFactorInv d) *
        ((1 - PowerSeries.X ^ 1) * eulerFactorInv 1) *
        eulerProd (fun k ↦ if k = 1 ∨ k = d then 0 else 1) by
      rw [pow_one]; ring,
    one_sub_X_pow_mul_eulerFactorInv (by omega),
    one_sub_X_pow_mul_eulerFactorInv le_rfl, one_mul, one_mul]

private lemma isNonnegZ_one_sub_mul_eulerSkipProd_limit {d : ℕ} (hd : 5 ≤ d) :
    IsNonnegZ ((1 - PowerSeries.X ^ d) * eulerProd (fun k ↦ if k = 1 ∨ k = d then 0 else 1)) := by
  set c : ℕ → ℕ := fun k ↦ if k = 1 ∨ k = d then 0 else 1
  have hcoeff : ∀ n M : ℕ, n ≤ M →
      (eulerProd c).coeff n = (eulerSkipProd d M).coeff n := fun n M hnM ↦ by
    rw [coeff_eulerProd_eq_prod_of_le c hnM, eulerSkipProd]
    congr 1
    have hsub : (Icc 2 M).erase d ⊆ Icc 1 M := fun k hk ↦ by
      simp only [mem_erase, mem_Icc] at hk ⊢; omega
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [mem_erase, mem_Icc] at hk
      simp [c, show k ≠ 1 by omega, hk.1]
    · intro k hk hnot
      simp only [mem_Icc] at hk
      simp only [mem_erase, mem_Icc, not_and_or, not_le, not_ne_iff] at hnot
      have h1d : k = 1 ∨ k = d := by omega
      simp [c, h1d]
  refine isNonnegZ_iff.mpr fun n ↦ ?_
  have hdiff_coeff :
      ((1 - PowerSeries.X ^ d) * eulerProd c).coeff n =
        (eulerSkipProd d (n + d) - PowerSeries.X ^ d * eulerSkipProd d n).coeff n := by
    rw [sub_mul, one_mul, map_sub, map_sub, hcoeff n (n + d) (by omega),
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    split_ifs with hdn
    · rw [hcoeff (n - d) n (by omega)]
    · rfl
  rw [hdiff_coeff]
  have hdiff_nn : IsNonnegZ (eulerSkipProd d (n + d) - PowerSeries.X ^ d * eulerSkipProd d n) := by
    let S : Finset ℕ := (Icc 2 (n + d)).erase d
    let A : Finset ℕ := ((Icc 2 n).erase d).image (· + d)
    have hA_sub : A ⊆ S := by
      intro k hk
      rcases mem_image.mp hk with ⟨m, hm, rfl⟩
      simp only [mem_erase, mem_Icc] at hm
      simp only [S, mem_erase, mem_Icc]
      omega
    have hd2_mem : d - 2 ∈ S \ A := by
      rw [mem_sdiff]
      refine ⟨by simp only [S, mem_erase, mem_Icc]; omega, fun hA ↦ ?_⟩
      rcases mem_image.mp hA with ⟨m, hm, hmeq⟩
      simp only [mem_erase, mem_Icc] at hm
      omega
    have hS_decomp :
        ∑ k ∈ S, (PowerSeries.X : SeriesZ) ^ k * eulerSkipProd d k =
          (∑ k ∈ A, (PowerSeries.X : SeriesZ) ^ k * eulerSkipProd d k) +
            (PowerSeries.X : SeriesZ) ^ (d - 2) * eulerSkipProd d (d - 2) +
            ∑ k ∈ (S \ A).erase (d - 2), (PowerSeries.X : SeriesZ) ^ k * eulerSkipProd d k := by
      rw [← Finset.sum_sdiff hA_sub, ← Finset.add_sum_erase _ _ hd2_mem]
      ring
    have hA_sum :
        ∑ k ∈ A, (PowerSeries.X : SeriesZ) ^ k * eulerSkipProd d k =
          ∑ m ∈ (Icc 2 n).erase d, (PowerSeries.X : SeriesZ) ^ (m + d) * eulerSkipProd d (m + d) :=
      Finset.sum_image fun _ _ _ _ h ↦ Nat.add_right_cancel h
    have hmul_sum :
        (PowerSeries.X : SeriesZ) ^ d * eulerSkipProd d n =
          PowerSeries.X ^ d +
            ∑ m ∈ (Icc 2 n).erase d,
              (PowerSeries.X : SeriesZ) ^ (m + d) * eulerSkipProd d m := by
      rw [eulerSkipProd_telescope d n, mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, ← pow_add, add_comm d m]
    have hEq :
        eulerSkipProd d (n + d) - PowerSeries.X ^ d * eulerSkipProd d n =
          1 + ((PowerSeries.X : SeriesZ) ^ (d - 2) * eulerSkipProd d (d - 2) - PowerSeries.X ^ d) +
            (∑ m ∈ (Icc 2 n).erase d,
              (PowerSeries.X : SeriesZ) ^ (m + d) * (eulerSkipProd d (m + d) - eulerSkipProd d m)) +
            ∑ k ∈ (S \ A).erase (d - 2), (PowerSeries.X : SeriesZ) ^ k * eulerSkipProd d k := by
      rw [eulerSkipProd_telescope d (n + d), show (Icc 2 (n + d)).erase d = S from rfl,
        hS_decomp, hA_sum, hmul_sum]
      have hsub_sum :
          (∑ m ∈ (Icc 2 n).erase d,
              (PowerSeries.X : SeriesZ) ^ (m + d) * (eulerSkipProd d (m + d) - eulerSkipProd d m)) =
            (∑ m ∈ (Icc 2 n).erase d,
                (PowerSeries.X : SeriesZ) ^ (m + d) * eulerSkipProd d (m + d)) -
              ∑ m ∈ (Icc 2 n).erase d, (PowerSeries.X : SeriesZ) ^ (m + d) * eulerSkipProd d m := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ mul_sub _ _ _
      rw [hsub_sum]
      ring
    rw [hEq]
    have h2_nn :
        IsNonnegZ ((PowerSeries.X : SeriesZ) ^ (d - 2) * eulerSkipProd d (d - 2) -
          PowerSeries.X ^ d) := by
      have h2mem : 2 ∈ (Icc 2 (d - 2)).erase d := by simp only [mem_erase, mem_Icc]; omega
      let R : SeriesZ := ∏ k ∈ ((Icc 2 (d - 2)).erase d).erase 2, eulerFactorInv k
      have hQ : eulerSkipProd d (d - 2) = eulerFactorInv 2 * R := by
        simp only [eulerSkipProd, R, Finset.mul_prod_erase _ _ h2mem]
      have hR_nn : IsNonnegZ R := isNonnegZ_prod_eulerFactorInv _
      have hQ_sub : eulerSkipProd d (d - 2) - PowerSeries.X ^ 2 =
          R + PowerSeries.X ^ 2 * (eulerSkipProd d (d - 2) - 1) := by
        calc eulerSkipProd d (d - 2) - PowerSeries.X ^ 2
            = (1 + PowerSeries.X ^ 2 * eulerFactorInv 2) * R - PowerSeries.X ^ 2 := by
              rw [hQ, ← eulerFactorInv_eq_one_add_X_pow_mul (by omega)]
          _ = R + PowerSeries.X ^ 2 * (eulerSkipProd d (d - 2) - 1) := by
              rw [hQ]; ring
      have hQ_sub_nn : IsNonnegZ (eulerSkipProd d (d - 2) - PowerSeries.X ^ 2) := by
        rw [hQ_sub]
        refine isNonnegZ_add hR_nn (isNonnegZ_mul (isNonnegZ_X_pow 2) ?_)
        exact isNonnegZ_sub_one_of_coeff_zero (isNonnegZ_prod_eulerFactorInv _)
          (by rw [eulerSkipProd, coeff_zero_prod_eulerFactorInv])
      have hpow : (PowerSeries.X : SeriesZ) ^ (d - 2) * PowerSeries.X ^ 2 = PowerSeries.X ^ d := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [show (PowerSeries.X : SeriesZ) ^ (d - 2) * eulerSkipProd d (d - 2) - PowerSeries.X ^ d =
          PowerSeries.X ^ (d - 2) * (eulerSkipProd d (d - 2) - PowerSeries.X ^ 2) by
        rw [mul_sub, hpow]]
      exact isNonnegZ_mul (isNonnegZ_X_pow _) hQ_sub_nn
    refine isNonnegZ_add (isNonnegZ_add (isNonnegZ_add isNonnegZ_one h2_nn) ?_) ?_
    · refine isNonnegZ_sum _ fun m _ ↦ isNonnegZ_mul (isNonnegZ_X_pow _) ?_
      refine isNonnegZ_prod_eulerFactorInv_sub fun k hk ↦ ?_
      simp only [mem_erase, mem_Icc] at hk ⊢
      omega
    · exact isNonnegZ_sum _ fun k _ ↦
        isNonnegZ_mul (isNonnegZ_X_pow _) (isNonnegZ_prod_eulerFactorInv _)
  exact isNonnegZ_iff.mp hdiff_nn n

private lemma liftZToUQ_expand2_one_sub_pow (m r : ℕ) :
    liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2) ((1 - PowerSeries.X ^ m) ^ r)) =
      (1 - PowerSeries.X ^ (2 * m)) ^ r := by
  simp only [map_pow, map_sub, map_one, PowerSeries.expand_X, liftZToUQ_X, ← pow_mul]

/-- **Lemma `lem:compensation-differences`** (part 1): for every $h \ge 1$ and $r \in \{1, 2\}$,
$(1 - q^{10h})^r \mathsf{E} \in \mathbb{N}[u, u^{-1}][[q]]$. -/
theorem isNonnegUQ_one_sub_mul_kernelE {h r : ℕ} (hh : 1 ≤ h) (hr : r = 1 ∨ r = 2) :
    IsNonnegUQ ((1 - PowerSeries.X ^ (10 * h)) ^ r * kernelE) := by
  have hd5 : 5 ≤ 5 * h := by omega
  have hscalar :
      IsNonnegZ ((1 - PowerSeries.X ^ (5 * h)) ^ r * (1 - PowerSeries.X) * eulerEInv) := by
    rcases hr with rfl | rfl
    · rw [pow_one, one_sub_mul_one_sub_mul_eulerEInv (by omega)]
      exact isNonnegZ_eulerProd _
    · rw [show (1 - PowerSeries.X ^ (5 * h)) ^ 2 * (1 - PowerSeries.X) * eulerEInv =
          (1 - PowerSeries.X ^ (5 * h)) *
            ((1 - PowerSeries.X ^ (5 * h)) * (1 - PowerSeries.X) * eulerEInv) by ring,
        one_sub_mul_one_sub_mul_eulerEInv (by omega)]
      exact isNonnegZ_one_sub_mul_eulerSkipProd_limit hd5
  have heq : (1 - PowerSeries.X ^ (10 * h)) ^ r * kernelE =
      thetaK 2 *
        liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2)
          ((1 - PowerSeries.X ^ (5 * h)) ^ r * (1 - PowerSeries.X) * eulerEInv)) := by
    rw [map_mul, map_mul, map_mul, map_mul, liftZToUQ_expand2_one_sub_pow (5 * h) r,
      show 2 * (5 * h) = 10 * h by ring,
      show (1 - PowerSeries.X : SeriesZ) = (1 - PowerSeries.X ^ 1) ^ 1 by simp,
      liftZToUQ_expand2_one_sub_pow 1 1, pow_one, mul_one, ← eulerDInv_def, ← eulerDInvUQ_def,
      kernelE_def]
    ring
  rw [heq]
  exact isNonnegUQ_mul (isNonnegUQ_thetaK 2)
    (isNonnegUQ_liftZToUQ (isNonnegZ_expand (NeZero.ne 2) hscalar))

private lemma isNonnegZ_one_sub_mul_oddEulerTailSq {h r : ℕ} (hh : 1 ≤ h) (hr : r = 1 ∨ r = 2) :
    IsNonnegZ ((1 - PowerSeries.X ^ (5 * h)) ^ r * oddEulerTailSq) := by
  obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' hh
  let tail : SeriesZ := eulerProd (fun k ↦ if Odd k ∧ 3 ≤ k ∧ k ≠ 5 then 2 else 0)
  have hsplit : oddEulerTailSq = eulerFactorInv 5 ^ 2 * tail := by
    rw [oddEulerTailSq_def, ← eulerProd_single (by omega : 1 ≤ 5) 2, ← eulerProd_add]
    exact eulerProd_congr fun k _ ↦ by
      by_cases hk5 : k = 5
      · subst hk5; simp [show Odd (5 : ℕ) by decide]
      · by_cases hodd : Odd k ∧ 3 ≤ k <;> simp [hk5, hodd]
  have hfac5 : IsNonnegZ ((1 - PowerSeries.X ^ (5 * (h' + 1))) * eulerFactorInv 5) := by
    rw [one_sub_X_pow_mul_eulerFactorInv_dvd (by omega) ⟨h' + 1, rfl⟩]
    exact isNonnegZ_sum _ fun _ _ ↦ isNonnegZ_X_pow _
  rw [hsplit]
  rcases hr with rfl | rfl
  · rw [show (1 - PowerSeries.X ^ (5 * (h' + 1))) ^ 1 * (eulerFactorInv 5 ^ 2 * tail) =
        ((1 - PowerSeries.X ^ (5 * (h' + 1))) * eulerFactorInv 5) *
          (eulerFactorInv 5 * tail) by ring]
    exact isNonnegZ_mul hfac5 (isNonnegZ_mul (isNonnegZ_eulerFactorInv 5) (isNonnegZ_eulerProd _))
  · rw [show (1 - PowerSeries.X ^ (5 * (h' + 1))) ^ 2 * (eulerFactorInv 5 ^ 2 * tail) =
        ((1 - PowerSeries.X ^ (5 * (h' + 1))) * eulerFactorInv 5) ^ 2 * tail by ring]
    exact isNonnegZ_mul (isNonnegZ_pow hfac5 2) (isNonnegZ_eulerProd _)

private lemma isNonnegUQ_one_sub_mul_oddEulerTailSq_UQ {h r : ℕ} (hh : 1 ≤ h)
    (hr : r = 1 ∨ r = 2) :
    IsNonnegUQ
      ((1 - PowerSeries.X ^ (10 * h)) ^ r *
        liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2) oddEulerTailSq)) := by
  rw [show (1 - PowerSeries.X ^ (10 * h)) ^ r *
        liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2) oddEulerTailSq) =
      liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2)
        ((1 - PowerSeries.X ^ (5 * h)) ^ r * oddEulerTailSq)) by
    rw [map_mul, map_mul, liftZToUQ_expand2_one_sub_pow (5 * h) r,
      show 2 * (5 * h) = 10 * h by ring]]
  exact isNonnegUQ_liftZToUQ (isNonnegZ_expand (NeZero.ne 2)
    (isNonnegZ_one_sub_mul_oddEulerTailSq hh hr))

/-- **Lemma `lem:compensation-differences`** (part 2): for every $h \ge 1$ and $r \in \{1, 2\}$,
$(1 - q^{10h})^r \mathsf{B} \in \mathbb{N}[u, u^{-1}][[q]]$. -/
theorem isNonnegUQ_one_sub_mul_kernelB {h r : ℕ} (hh : 1 ≤ h) (hr : r = 1 ∨ r = 2) :
    IsNonnegUQ ((1 - PowerSeries.X ^ (10 * h)) ^ r * kernelB) := by
  obtain ⟨⟨G, hG, hB⟩, _⟩ := kernelB_and_kernelC_factor_oddEulerTailSq
  rw [hB, show (1 - PowerSeries.X ^ (10 * h)) ^ r *
        (G * liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2) oddEulerTailSq)) =
      G * ((1 - PowerSeries.X ^ (10 * h)) ^ r *
        liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2) oddEulerTailSq)) by ring]
  exact isNonnegUQ_mul hG (isNonnegUQ_one_sub_mul_oddEulerTailSq_UQ hh hr)

/-- **Lemma `lem:compensation-differences`** (part 3): for every $h \ge 1$ and $r \in \{1, 2\}$,
$(1 - q^{10h})^r \mathsf{C} \in \mathbb{N}[u, u^{-1}][[q]]$. -/
theorem isNonnegUQ_one_sub_mul_kernelC {h r : ℕ} (hh : 1 ≤ h) (hr : r = 1 ∨ r = 2) :
    IsNonnegUQ ((1 - PowerSeries.X ^ (10 * h)) ^ r * kernelC) := by
  obtain ⟨_, ⟨G, hG, hC⟩⟩ := kernelB_and_kernelC_factor_oddEulerTailSq
  rw [hC, show (1 - PowerSeries.X ^ (10 * h)) ^ r *
        (G * liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2) oddEulerTailSq)) =
      G * ((1 - PowerSeries.X ^ (10 * h)) ^ r *
        liftZToUQ (PowerSeries.expand 2 (NeZero.ne 2) oddEulerTailSq)) by ring]
  exact isNonnegUQ_mul hG (isNonnegUQ_one_sub_mul_oddEulerTailSq_UQ hh hr)

/-! ### Shifted local compensations (`eq:shifted-local-compensations`) -/

/-- Shifted first local compensation (`eq:shifted-local-compensations`):
$\mathsf{B} + q^{3 + 10h} \mathsf{A} \in \mathbb{N}[u, u^{-1}][[q]]$ for every
$h \in \mathbb{N}$. -/
theorem isNonnegUQ_kernelB_add_shifted_kernelA (h : ℕ) :
    IsNonnegUQ (kernelB + PowerSeries.X ^ (3 + 10 * h) * kernelA) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simpa using isNonnegUQ_kernelB_add_X_cube_kernelA
  · rw [show kernelB + PowerSeries.X ^ (3 + 10 * h) * kernelA =
        PowerSeries.X ^ (10 * h) * (kernelB + PowerSeries.X ^ 3 * kernelA) +
          (1 - PowerSeries.X ^ (10 * h)) ^ 1 * kernelB by
      rw [pow_one, show (PowerSeries.X : SeriesUQ) ^ (3 + 10 * h) =
        PowerSeries.X ^ (10 * h) * PowerSeries.X ^ 3 by rw [← pow_add, add_comm]]; ring]
    exact isNonnegUQ_add
      (isNonnegUQ_mul (isNonnegUQ_X_pow _) isNonnegUQ_kernelB_add_X_cube_kernelA)
      (isNonnegUQ_one_sub_mul_kernelB hh (Or.inl rfl))

/-- Shifted second local compensation (`eq:shifted-local-compensations`):
$\mathsf{C} + q^{3 + 10h} \mathsf{A}' \in \mathbb{N}[u, u^{-1}][[q]]$ for every
$h \in \mathbb{N}$. -/
theorem isNonnegUQ_kernelC_add_shifted_kernelA' (h : ℕ) :
    IsNonnegUQ (kernelC + PowerSeries.X ^ (3 + 10 * h) * kernelA') := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simpa using isNonnegUQ_kernelC_add_X_cube_kernelA'
  · rw [show kernelC + PowerSeries.X ^ (3 + 10 * h) * kernelA' =
        PowerSeries.X ^ (10 * h) * (kernelC + PowerSeries.X ^ 3 * kernelA') +
          (1 - PowerSeries.X ^ (10 * h)) ^ 1 * kernelC by
      rw [pow_one, show (PowerSeries.X : SeriesUQ) ^ (3 + 10 * h) =
        PowerSeries.X ^ (10 * h) * PowerSeries.X ^ 3 by rw [← pow_add, add_comm]]; ring]
    exact isNonnegUQ_add
      (isNonnegUQ_mul (isNonnegUQ_X_pow _) isNonnegUQ_kernelC_add_X_cube_kernelA')
      (isNonnegUQ_one_sub_mul_kernelC hh (Or.inl rfl))

/-! ### Auxiliary kernel positivity for Case 1 and Case 2 groups -/

private lemma isNonnegUQ_kernelA_add_X_mul_kernelE :
    IsNonnegUQ (kernelA + PowerSeries.X * kernelE) := by
  have hinv : invertU (thetaKernel 1 1) =
      (PowerSeries.C (T (-1)) * thetaS ^ 2 - PowerSeries.X ^ 3 * thetaSInv ^ 2) * eulerDInvUQ := by
    rw [thetaKernel_def, pow_one, map_mul, map_sub, map_mul, map_mul, map_pow, map_pow, map_pow,
      invertU_X, eulerDInvUQ_def, invertU_liftZToUQ, thetaSInv_def, invertU_invertU, invertU_C_T]
  rw [show kernelA + PowerSeries.X * kernelE = thetaS ^ 3 * invertU (thetaKernel 1 1) by
    rw [kernelA_def, kernelE_def, thetaK_def, thetaK_def, thetaU_def, thetaU_def, hinv]
    simp only [Nat.cast_zero, Int.zero_ediv, zero_sub, Nat.sub_zero, pow_zero, mul_one,
      show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, T_zero, map_one, one_mul,
      show 5 - 2 = 3 by rfl]
    ring]
  exact isNonnegUQ_mul (isNonnegUQ_pow isNonnegUQ_thetaS 3)
    (isNonnegUQ_invertU ((isNonnegUQ_thetaKernel_iff 1 1).mpr (Or.inr ⟨rfl, le_rfl⟩)))

private lemma isNonnegUQ_one_sub_mul_kernelE_nat (h : ℕ) :
    IsNonnegUQ ((1 - PowerSeries.X ^ (10 * h)) * kernelE) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp
  · simpa [pow_one] using isNonnegUQ_one_sub_mul_kernelE hh (Or.inl rfl)

private lemma isNonnegUQ_case1ab_sum {qb qc h : ℕ} (hQ : (qc : ℤ) = (qb : ℤ) + 1 - 10 * (h : ℤ)) :
    IsNonnegUQ (PowerSeries.X ^ qb * kernelA + PowerSeries.X ^ qc * kernelE) := by
  have hexp : qb + 1 = qc + 10 * h := by omega
  rw [show PowerSeries.X ^ qb * kernelA + PowerSeries.X ^ qc * kernelE =
      PowerSeries.X ^ qb * (kernelA + PowerSeries.X * kernelE) +
        PowerSeries.X ^ qc * ((1 - PowerSeries.X ^ (10 * h)) * kernelE) by
    have hpow : (PowerSeries.X : SeriesUQ) ^ qb * PowerSeries.X =
        PowerSeries.X ^ qc * PowerSeries.X ^ (10 * h) := by
      rw [← pow_succ, ← pow_add, hexp]
    linear_combination -hpow * kernelE]
  exact isNonnegUQ_add
    (isNonnegUQ_mul (isNonnegUQ_X_pow _) isNonnegUQ_kernelA_add_X_mul_kernelE)
    (isNonnegUQ_mul (isNonnegUQ_X_pow _) (isNonnegUQ_one_sub_mul_kernelE_nat h))

private lemma isNonnegUQ_case2b_sum_of_le {qb q0 q1 : ℕ} {p r : ℤ}
    (hpr : 0 ≤ p + r) (hrp : r ≤ p)
    (h0 : (q0 : ℤ) = (qb : ℤ) + 6 - 10 * p) (h1 : (q1 : ℤ) = (qb : ℤ) + 6 - 10 * r) :
    IsNonnegUQ (PowerSeries.X ^ qb * kernelA' + PowerSeries.X ^ q0 * kernelE +
      PowerSeries.X ^ q1 * kernelE) := by
  by_cases hr0 : 0 ≤ r
  · set pn : ℕ := p.toNat
    set rn : ℕ := r.toNat
    have hp_eq : (pn : ℤ) = p := Int.toNat_of_nonneg (by omega)
    have hr_eq : (rn : ℤ) = r := Int.toNat_of_nonneg hr0
    have he0 : q0 + 10 * pn = qb + 6 := by omega
    have he1 : q1 + 10 * rn = qb + 6 := by omega
    rw [show PowerSeries.X ^ qb * kernelA' + PowerSeries.X ^ q0 * kernelE +
          PowerSeries.X ^ q1 * kernelE =
        PowerSeries.X ^ qb * (kernelA' + 2 * PowerSeries.X ^ 6 * kernelE) +
          PowerSeries.X ^ q0 * ((1 - PowerSeries.X ^ (10 * pn)) * kernelE) +
          PowerSeries.X ^ q1 * ((1 - PowerSeries.X ^ (10 * rn)) * kernelE) by
      have hp0 : (PowerSeries.X : SeriesUQ) ^ q0 * PowerSeries.X ^ (10 * pn) =
          PowerSeries.X ^ qb * PowerSeries.X ^ 6 := by rw [← pow_add, ← pow_add, he0]
      have hp1 : (PowerSeries.X : SeriesUQ) ^ q1 * PowerSeries.X ^ (10 * rn) =
          PowerSeries.X ^ qb * PowerSeries.X ^ 6 := by rw [← pow_add, ← pow_add, he1]
      linear_combination (hp0 + hp1) * kernelE]
    exact isNonnegUQ_add
      (isNonnegUQ_add
        (isNonnegUQ_mul (isNonnegUQ_X_pow _) isNonnegUQ_kernelA'_add_two_kernelE)
        (isNonnegUQ_mul (isNonnegUQ_X_pow _) (isNonnegUQ_one_sub_mul_kernelE_nat pn)))
      (isNonnegUQ_mul (isNonnegUQ_X_pow _) (isNonnegUQ_one_sub_mul_kernelE_nat rn))
  · set m : ℕ := p.toNat
    set n : ℕ := (-r).toNat
    have hn1 : 1 ≤ n := by omega
    have hnm : n ≤ m := by omega
    have hm_eq : (m : ℤ) = p := Int.toNat_of_nonneg (by omega)
    have hn_eq : (n : ℤ) = -r := Int.toNat_of_nonneg (by omega)
    set qm : ℕ := q0 + 10 * (m - n)
    have hqm1 : qm + 10 * n = qb + 6 := by omega
    have hqm2 : qm + 20 * n = q1 := by omega
    rw [show PowerSeries.X ^ qb * kernelA' + PowerSeries.X ^ q0 * kernelE +
          PowerSeries.X ^ q1 * kernelE =
        PowerSeries.X ^ qb * (kernelA' + 2 * PowerSeries.X ^ 6 * kernelE) +
          PowerSeries.X ^ q0 * ((1 - PowerSeries.X ^ (10 * (m - n))) * kernelE) +
          PowerSeries.X ^ qm * ((1 - PowerSeries.X ^ (10 * n)) ^ 2 * kernelE) by
      have hpa : (PowerSeries.X : SeriesUQ) ^ q0 * PowerSeries.X ^ (10 * (m - n)) =
          PowerSeries.X ^ qm := by rw [← pow_add]
      have hpb : (PowerSeries.X : SeriesUQ) ^ qm * PowerSeries.X ^ (10 * n) =
          PowerSeries.X ^ qb * PowerSeries.X ^ 6 := by rw [← pow_add, ← pow_add, hqm1]
      have hpc : (PowerSeries.X : SeriesUQ) ^ qm * (PowerSeries.X ^ (10 * n)) ^ 2 =
          PowerSeries.X ^ q1 := by
        rw [← pow_mul, ← pow_add, show qm + 10 * n * 2 = q1 by omega]
      linear_combination (hpa + 2 * hpb - hpc) * kernelE]
    exact isNonnegUQ_add
      (isNonnegUQ_add
        (isNonnegUQ_mul (isNonnegUQ_X_pow _) isNonnegUQ_kernelA'_add_two_kernelE)
        (isNonnegUQ_mul (isNonnegUQ_X_pow _) (isNonnegUQ_one_sub_mul_kernelE_nat (m - n))))
      (isNonnegUQ_mul (isNonnegUQ_X_pow _) (isNonnegUQ_one_sub_mul_kernelE hn1 (Or.inr rfl)))

private lemma isNonnegUQ_case2b_sum {qb q0 q1 : ℕ} {p r : ℤ}
    (hpr : 0 ≤ p + r)
    (h0 : (q0 : ℤ) = (qb : ℤ) + 6 - 10 * p) (h1 : (q1 : ℤ) = (qb : ℤ) + 6 - 10 * r) :
    IsNonnegUQ (PowerSeries.X ^ qb * kernelA' + PowerSeries.X ^ q0 * kernelE +
      PowerSeries.X ^ q1 * kernelE) := by
  rcases le_total r p with hrp | hpr'
  · exact isNonnegUQ_case2b_sum_of_le hpr hrp h0 h1
  · rw [show PowerSeries.X ^ qb * kernelA' + PowerSeries.X ^ q0 * kernelE +
        PowerSeries.X ^ q1 * kernelE =
      PowerSeries.X ^ qb * kernelA' + PowerSeries.X ^ q1 * kernelE +
        PowerSeries.X ^ q0 * kernelE by ring]
    exact isNonnegUQ_case2b_sum_of_le (by omega) hpr' h1 h0

/-! ### Lattice displacements, target slots, and disjointness (Section 6) -/

private def shiftW0 (b : LatticeA) : LatticeA :=
  ⟨![b.1 0, b.1 1 - 2, b.1 2, b.1 3 + 1, b.1 4 + 1], by
    have hb := b.2
    rw [Fin.sum_univ_five] at hb ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega⟩

private def shiftW1 (b : LatticeA) : LatticeA :=
  ⟨![b.1 0 + 1, b.1 1, b.1 2 - 2, b.1 3, b.1 4 + 1], by
    have hb := b.2
    rw [Fin.sum_univ_five] at hb ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega⟩

private def shiftNegV0 (b : LatticeA) : LatticeA :=
  ⟨![b.1 0 - 1, b.1 1 + 1, b.1 2 + 1, b.1 3 - 1, b.1 4], by
    have hb := b.2
    rw [Fin.sum_univ_five] at hb ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega⟩

private lemma shiftW0_inj {b₁ b₂ : LatticeA} (h : shiftW0 b₁ = shiftW0 b₂) : b₁ = b₂ := by
  apply Subtype.ext; ext i
  have hi := fun j : Fin 5 ↦ congrFun (congrArg Subtype.val h) j
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3; have h4 := hi 4
  simp only [shiftW0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

private lemma shiftW1_inj {b₁ b₂ : LatticeA} (h : shiftW1 b₁ = shiftW1 b₂) : b₁ = b₂ := by
  apply Subtype.ext; ext i
  have hi := fun j : Fin 5 ↦ congrFun (congrArg Subtype.val h) j
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3; have h4 := hi 4
  simp only [shiftW1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

private lemma shiftNegV0_inj {b₁ b₂ : LatticeA} (h : shiftNegV0 b₁ = shiftNegV0 b₂) : b₁ = b₂ := by
  apply Subtype.ext; ext i
  have hi := fun j : Fin 5 ↦ congrFun (congrArg Subtype.val h) j
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3; have h4 := hi 4
  simp only [shiftNegV0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3 h4
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

private lemma quadQ_shiftW0 (b : LatticeA) :
    quadQ (shiftW0 b).1 = quadQ b.1 + 6 - 5 * b.1 1 := by
  have hb := b.2; rw [Fin.sum_univ_five] at hb
  rw [quadQ_eq_sum, quadQ_eq_sum]
  simp only [shiftW0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

private lemma quadQ_shiftW1 (b : LatticeA) :
    quadQ (shiftW1 b).1 = quadQ b.1 + 6 - 5 * b.1 2 := by
  have hb := b.2; rw [Fin.sum_univ_five] at hb
  rw [quadQ_eq_sum, quadQ_eq_sum]
  simp only [shiftW1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

private lemma quadQ_shiftNegV0 (b : LatticeA) :
    quadQ (shiftNegV0 b).1 = quadQ b.1 + 7 - 5 * (b.1 0 + b.1 3) := by
  have hb := b.2; rw [Fin.sum_univ_five] at hb
  rw [quadQ_eq_sum, quadQ_eq_sum]
  simp only [shiftNegV0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith

private lemma linL_rotRho_shiftW0 (b : LatticeA) :
    linL (rotRho (shiftW0 b).1) = linL (rotRho b.1) := by
  rw [linL_eq_sum, linL_eq_sum]
  simp only [rotRho_one, rotRho_two, rotRho_three, rotRho_four, shiftW0, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma linL_rotRho_shiftW1 (b : LatticeA) :
    linL (rotRho (shiftW1 b).1) = linL (rotRho b.1) - 5 := by
  rw [linL_eq_sum, linL_eq_sum]
  simp only [rotRho_one, rotRho_two, rotRho_three, rotRho_four, shiftW1, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma linL_rotRho_shiftNegV0 (b : LatticeA) :
    linL (rotRho (shiftNegV0 b).1) = linL (rotRho b.1) := by
  rw [linL_eq_sum, linL_eq_sum]
  simp only [rotRho_one, rotRho_two, rotRho_three, rotRho_four, shiftNegV0, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma negSignCount_eq_sum_ite (a : Fin 5 → ℤ) :
    negSignCount a =
      (if (a 0 + a 1) % 2 = 0 then 0 else 1) +
      (if (a 1 + a 2) % 2 = 0 then 0 else 1) +
      (if (a 2 + a 3) % 2 = 0 then 0 else 1) +
      (if (a 3 + a 4) % 2 = 0 then 0 else 1) +
      (if (a 4 + a 0) % 2 = 0 then 0 else 1) := by
  have h1 : ∀ i : Fin 5,
      (if edgeSign a i = -1 then 1 else 0) =
        if (a i + a (i + 1)) % 2 = 0 then 0 else 1 := fun i ↦ by
    rw [edgeSign_def]; split_ifs <;> omega
  rw [negSignCount_def, Finset.card_filter, Fin.sum_univ_five]
  simp only [h1, Fin.reduceAdd]

private lemma pairedOneFactor_of_last_eq_two {c : LatticeA} (hc4 : c.1 4 = 2)
    (hk : negSignCount c.1 = 2) : pairedOneFactor c = kernelE := by
  have hev : Even (c.1 4) := ⟨1, by omega⟩
  rw [pairedOneFactor_of_pos (by omega), hc4, show (2 : ℤ).toNat = 2 by rfl,
    thetaOfA_invT_of_even hev, thetaOfA_def, hk, kernelE_def]
  ring

private lemma pairedOneFactor_shiftW0_eq_kernelE {b : LatticeA} (hb : b ∈ exceptionalSet) :
    pairedOneFactor (shiftW0 b) = kernelE := by
  rw [mem_exceptionalSet_iff_parity] at hb
  rcases hb with ⟨hb4, hall | ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩, _⟩⟩
  · obtain ⟨k0, hk0⟩ := hall 0; obtain ⟨k1, hk1⟩ := hall 1
    obtain ⟨k2, hk2⟩ := hall 2; obtain ⟨k3, hk3⟩ := hall 3
    refine pairedOneFactor_of_last_eq_two (by simp [shiftW0, hb4]) ?_
    rw [negSignCount_eq_sum_ite]
    simp only [shiftW0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (b.1 0 + (b.1 1 - 2)) % 2 = 0 by omega,
      show (b.1 1 - 2 + b.1 2) % 2 = 0 by omega,
      show (b.1 2 + (b.1 3 + 1)) % 2 ≠ 0 by omega,
      show (b.1 3 + 1 + (b.1 4 + 1)) % 2 = 0 by omega,
      show (b.1 4 + 1 + b.1 0) % 2 ≠ 0 by omega, ↓reduceIte]
  · refine pairedOneFactor_of_last_eq_two (by simp [shiftW0, hb4]) ?_
    rw [negSignCount_eq_sum_ite]
    simp only [shiftW0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (b.1 0 + (b.1 1 - 2)) % 2 ≠ 0 by omega,
      show (b.1 1 - 2 + b.1 2) % 2 = 0 by omega,
      show (b.1 2 + (b.1 3 + 1)) % 2 = 0 by omega,
      show (b.1 3 + 1 + (b.1 4 + 1)) % 2 = 0 by omega,
      show (b.1 4 + 1 + b.1 0) % 2 ≠ 0 by omega, ↓reduceIte]

private lemma pairedOneFactor_shiftW1_eq_kernelE {b : LatticeA} (hb : b ∈ exceptionalSet) :
    pairedOneFactor (shiftW1 b) = kernelE := by
  rw [mem_exceptionalSet_iff_parity] at hb
  rcases hb with ⟨hb4, hall | ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩, _⟩⟩
  · obtain ⟨k0, hk0⟩ := hall 0; obtain ⟨k1, hk1⟩ := hall 1
    obtain ⟨k2, hk2⟩ := hall 2; obtain ⟨k3, hk3⟩ := hall 3
    refine pairedOneFactor_of_last_eq_two (by simp [shiftW1, hb4]) ?_
    rw [negSignCount_eq_sum_ite]
    simp only [shiftW1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (b.1 0 + 1 + b.1 1) % 2 ≠ 0 by omega,
      show (b.1 1 + (b.1 2 - 2)) % 2 = 0 by omega,
      show (b.1 2 - 2 + b.1 3) % 2 = 0 by omega,
      show (b.1 3 + (b.1 4 + 1)) % 2 ≠ 0 by omega,
      show (b.1 4 + 1 + (b.1 0 + 1)) % 2 = 0 by omega, ↓reduceIte]
  · refine pairedOneFactor_of_last_eq_two (by simp [shiftW1, hb4]) ?_
    rw [negSignCount_eq_sum_ite]
    simp only [shiftW1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (b.1 0 + 1 + b.1 1) % 2 = 0 by omega,
      show (b.1 1 + (b.1 2 - 2)) % 2 = 0 by omega,
      show (b.1 2 - 2 + b.1 3) % 2 ≠ 0 by omega,
      show (b.1 3 + (b.1 4 + 1)) % 2 ≠ 0 by omega,
      show (b.1 4 + 1 + (b.1 0 + 1)) % 2 = 0 by omega, ↓reduceIte]

private lemma pairedOneFactor_shiftNegV0_eq_kernelB {b : LatticeA}
    (hb4 : b.1 4 = 1) (hall : ∀ i : Fin 5, Odd (b.1 i)) :
    pairedOneFactor (shiftNegV0 b) = kernelB := by
  obtain ⟨k0, hk0⟩ := hall 0; obtain ⟨k1, hk1⟩ := hall 1
  obtain ⟨k2, hk2⟩ := hall 2; obtain ⟨k3, hk3⟩ := hall 3
  have hc4 : (shiftNegV0 b).1 4 = 1 := by simp [shiftNegV0, hb4]
  have hk2 : negSignCount (shiftNegV0 b).1 = 2 := by
    rw [negSignCount_eq_sum_ite]
    simp only [shiftNegV0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (b.1 0 - 1 + (b.1 1 + 1)) % 2 = 0 by omega,
      show (b.1 1 + 1 + (b.1 2 + 1)) % 2 = 0 by omega,
      show (b.1 2 + 1 + (b.1 3 - 1)) % 2 = 0 by omega,
      show (b.1 3 - 1 + b.1 4) % 2 ≠ 0 by omega,
      show (b.1 4 + (b.1 0 - 1)) % 2 ≠ 0 by omega, ↓reduceIte]
  have hk4 : negSignCount (invT (shiftNegV0 b).1) = 4 := by
    rw [negSignCount_eq_sum_ite]
    simp only [invT_zero, invT_one, invT_two, invT_three, invT_four, shiftNegV0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (b.1 0 - 1 + (b.1 1 + 1 + b.1 4)) % 2 ≠ 0 by omega,
      show (b.1 1 + 1 + b.1 4 + (b.1 2 + 1 + b.1 4)) % 2 = 0 by omega,
      show (b.1 2 + 1 + b.1 4 + (b.1 3 - 1)) % 2 ≠ 0 by omega,
      show (b.1 3 - 1 + -b.1 4) % 2 ≠ 0 by omega,
      show (-b.1 4 + (b.1 0 - 1)) % 2 ≠ 0 by omega, ↓reduceIte]
  rw [pairedOneFactor_of_pos (by omega), hc4, show (1 : ℤ).toNat = 1 by rfl, pow_one,
    thetaOfA_def, thetaOfA_def, hk2, hk4, kernelB_def]

private lemma pairedOneFactor_shiftNegV0_eq_kernelC {b : LatticeA}
    (hb4 : b.1 4 = 1)
    (hpar : Odd (b.1 0) ∧ Even (b.1 1) ∧ Even (b.1 2) ∧ Odd (b.1 3) ∧ Odd (b.1 4)) :
    pairedOneFactor (shiftNegV0 b) = kernelC := by
  rcases hpar with ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩, _⟩
  have hc4 : (shiftNegV0 b).1 4 = 1 := by simp [shiftNegV0, hb4]
  have hk4 : negSignCount (shiftNegV0 b).1 = 4 := by
    rw [negSignCount_eq_sum_ite]
    simp only [shiftNegV0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (b.1 0 - 1 + (b.1 1 + 1)) % 2 ≠ 0 by omega,
      show (b.1 1 + 1 + (b.1 2 + 1)) % 2 = 0 by omega,
      show (b.1 2 + 1 + (b.1 3 - 1)) % 2 ≠ 0 by omega,
      show (b.1 3 - 1 + b.1 4) % 2 ≠ 0 by omega,
      show (b.1 4 + (b.1 0 - 1)) % 2 ≠ 0 by omega, ↓reduceIte]
  have hk2 : negSignCount (invT (shiftNegV0 b).1) = 2 := by
    rw [negSignCount_eq_sum_ite]
    simp only [invT_zero, invT_one, invT_two, invT_three, invT_four, shiftNegV0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (b.1 0 - 1 + (b.1 1 + 1 + b.1 4)) % 2 = 0 by omega,
      show (b.1 1 + 1 + b.1 4 + (b.1 2 + 1 + b.1 4)) % 2 = 0 by omega,
      show (b.1 2 + 1 + b.1 4 + (b.1 3 - 1)) % 2 = 0 by omega,
      show (b.1 3 - 1 + -b.1 4) % 2 ≠ 0 by omega,
      show (-b.1 4 + (b.1 0 - 1)) % 2 ≠ 0 by omega, ↓reduceIte]
  rw [pairedOneFactor_of_pos (by omega), hc4, show (1 : ℤ).toNat = 1 by rfl, pow_one,
    thetaOfA_def, thetaOfA_def, hk4, hk2, kernelC_def]

private def slotZExp (σ : LatticeA × ℕ) : ℤ :=
  linL (rotRho σ.1.1) + 5 * (σ.2 : ℤ)

private noncomputable def slotSeries (σ : LatticeA × ℕ) : SeriesUZQ :=
  PowerSeries.X ^ (quadQ σ.1.1).toNat * liftUQToUZQ (pairedOneFactor σ.1) *
    liftLaurentZToUZQ (LaurentPolynomial.T (slotZExp σ))

private def slotBox (M : ℕ) : Finset (LatticeA × ℕ) :=
  (latticeABox M).biUnion fun b ↦ (Finset.range (b.1 4).toNat).image fun v ↦ (b, v)

private lemma mem_slotBox_iff {M : ℕ} {σ : LatticeA × ℕ} :
    σ ∈ slotBox M ↔ σ.1 ∈ latticeABox M ∧ σ.2 < (σ.1.1 4).toNat := by
  simp only [slotBox, mem_biUnion, mem_image, mem_range]
  constructor
  · rintro ⟨b, hb, v, hv, rfl⟩; exact ⟨hb, hv⟩
  · rintro ⟨hb, hv⟩; exact ⟨σ.1, hb, σ.2, hv, rfl⟩

private lemma coeffQUZ_sum {ι : Type*} (s : Finset ι) (F : ι → SeriesUZQ) (n : ℕ) (j k : ℤ) :
    coeffQUZ n j k (∑ i ∈ s, F i) = ∑ i ∈ s, coeffQUZ n j k (F i) := by
  simp only [coeffQUZ_def, map_sum, laurent_coeff_sum_eq]

private lemma coeff_nineFactorSeries_eq_slotBox {n M : ℕ} (hM : n ≤ M) :
    nineFactorSeries.coeff n = ∑ σ ∈ slotBox M, (slotSeries σ).coeff n := by
  rw [nineFactorSeries_eq_paired, coeff_latticeSeries_eq_sum_of_le _ hM]
  have hbi :
      ∑ σ ∈ slotBox M, (slotSeries σ).coeff n =
        ∑ b ∈ latticeABox M, ∑ v ∈ Finset.range (b.1 4).toNat, (slotSeries (b, v)).coeff n := by
    rw [slotBox, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun b _ ↦
        Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      rcases mem_image.mp h1 with ⟨v₁, _, rfl⟩
      rcases mem_image.mp h2 with ⟨v₂, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  rw [hbi]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : 0 < b.1 4
  · simp only [hb, ↓reduceIte, geomZ5_def, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1
    simp only [slotSeries, slotZExp, LaurentPolynomial.T_add]
    ring
  · have h0 : (b.1 4).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    simp [hb, h0]

private def targetSlots (b : LatticeA) : Finset (LatticeA × ℕ) :=
  if b.1 1 % 2 = 1 then
    if 1 ≤ b.1 1 then {(shiftW0 b, 0)}
    else if 1 ≤ b.1 2 then {(shiftW1 b, 1)}
    else {(shiftNegV0 b, 0)}
  else
    if b.1 1 + b.1 2 ≤ -2 then {(shiftNegV0 b, 0)}
    else {(shiftW0 b, 0), (shiftW1 b, 1)}

private lemma mem_exceptionalSet_iff_mod2 {b : LatticeA} :
    b ∈ exceptionalSet ↔
      b.1 4 = 1 ∧
        ((b.1 0 % 2 = 1 ∧ b.1 1 % 2 = 1 ∧ b.1 2 % 2 = 1 ∧ b.1 3 % 2 = 1) ∨
          (b.1 0 % 2 = 1 ∧ b.1 1 % 2 = 0 ∧ b.1 2 % 2 = 0 ∧ b.1 3 % 2 = 1)) := by
  rw [mem_exceptionalSet_iff_parity]
  refine and_congr_right fun hb4 ↦ ?_
  have hodd : ∀ x : ℤ, Odd x ↔ x % 2 = 1 := fun x ↦
    ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ ⟨x / 2, by omega⟩⟩
  have heven : ∀ x : ℤ, Even x ↔ x % 2 = 0 := fun x ↦
    ⟨fun ⟨k, hk⟩ ↦ by omega, fun h ↦ ⟨x / 2, by omega⟩⟩
  constructor
  · rintro (hall | ⟨h0, h1, h2, h3, _⟩)
    · left; exact ⟨(hodd _).mp (hall 0), (hodd _).mp (hall 1),
        (hodd _).mp (hall 2), (hodd _).mp (hall 3)⟩
    · right; exact ⟨(hodd _).mp h0, (heven _).mp h1, (heven _).mp h2, (hodd _).mp h3⟩
  · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · left; intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> rw [hodd] <;> omega
    · right; exact ⟨(hodd _).mpr h0, (heven _).mpr h1, (heven _).mpr h2,
        (hodd _).mpr h3, (hodd _).mpr (by omega)⟩

private lemma targetSlots_valid_and_nonexceptional {b : LatticeA} (hb : b ∈ exceptionalSet)
    {σ : LatticeA × ℕ} (hσ : σ ∈ targetSlots b) :
    σ.2 < (σ.1.1 4).toNat ∧ σ.1 ∉ exceptionalSet := by
  rw [mem_exceptionalSet_iff_mod2] at hb
  rcases hb with ⟨hb4, ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩⟩
  · simp only [targetSlots, h1, ↓reduceIte] at hσ
    split_ifs at hσ <;> rw [mem_singleton] at hσ <;> subst hσ
    · refine ⟨by simp [shiftW0, hb4], fun h ↦ ?_⟩
      have := (mem_exceptionalSet_iff_mod2.mp h).1; simp [shiftW0] at this; omega
    · refine ⟨by simp [shiftW1, hb4], fun h ↦ ?_⟩
      have := (mem_exceptionalSet_iff_mod2.mp h).1; simp [shiftW1] at this; omega
    · refine ⟨by simp [shiftNegV0, hb4], fun h ↦ ?_⟩
      have h0' := (mem_exceptionalSet_iff_mod2.mp h).2
      simp only [shiftNegV0, Matrix.cons_val_zero] at h0'
      rcases h0' with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
  · simp only [targetSlots, show ¬ (b.1 1 % 2 = 1) by omega, ↓reduceIte] at hσ
    split_ifs at hσ
    · rw [mem_singleton] at hσ; subst hσ
      refine ⟨by simp [shiftNegV0, hb4], fun h ↦ ?_⟩
      have h0' := (mem_exceptionalSet_iff_mod2.mp h).2
      simp only [shiftNegV0, Matrix.cons_val_zero] at h0'
      rcases h0' with ⟨ha, _⟩ | ⟨ha, _⟩ <;> omega
    · rw [mem_insert, mem_singleton] at hσ
      rcases hσ with rfl | rfl
      · refine ⟨by simp [shiftW0, hb4], fun h ↦ ?_⟩
        have := (mem_exceptionalSet_iff_mod2.mp h).1; simp [shiftW0] at this; omega
      · refine ⟨by simp [shiftW1, hb4], fun h ↦ ?_⟩
        have := (mem_exceptionalSet_iff_mod2.mp h).1; simp [shiftW1] at this; omega

private lemma targetSlots_inj {b₁ b₂ : LatticeA} (hb₁ : b₁ ∈ exceptionalSet)
    (hb₂ : b₂ ∈ exceptionalSet) {σ : LatticeA × ℕ}
    (h1 : σ ∈ targetSlots b₁) (h2 : σ ∈ targetSlots b₂) : b₁ = b₂ := by
  have hsig : ∀ {b : LatticeA} (hb : b ∈ exceptionalSet) {τ : LatticeA × ℕ}
      (hτ : τ ∈ targetSlots b),
      (τ = (shiftW0 b, 0) ∧ τ.1.1 4 = 2 ∧ τ.2 = 0 ∧ τ.1.1 1 % 2 = 1) ∨
      (τ = (shiftW1 b, 1) ∧ τ.1.1 4 = 2 ∧ τ.2 = 1 ∧ τ.1.1 1 % 2 = 1) ∨
      (τ = (shiftNegV0 b, 0) ∧ τ.1.1 4 = 1 ∧ τ.2 = 0 ∧ τ.1.1 1 % 2 = 0) ∨
      (τ = (shiftNegV0 b, 0) ∧ τ.1.1 4 = 1 ∧ τ.2 = 0 ∧ τ.1.1 1 % 2 = 1) ∨
      (τ = (shiftW0 b, 0) ∧ τ.1.1 4 = 2 ∧ τ.2 = 0 ∧ τ.1.1 1 % 2 = 0) ∨
      (τ = (shiftW1 b, 1) ∧ τ.1.1 4 = 2 ∧ τ.2 = 1 ∧ τ.1.1 1 % 2 = 0) := by
    intro b hb τ hτ
    rw [mem_exceptionalSet_iff_mod2] at hb
    rcases hb with ⟨hb4, ⟨_, hb1, _, _⟩ | ⟨_, hb1, _, _⟩⟩
    · simp only [targetSlots, hb1, ↓reduceIte] at hτ
      split_ifs at hτ <;> rw [mem_singleton] at hτ <;> subst hτ
      · left; exact ⟨rfl, by simp [shiftW0, hb4], rfl, by simp [shiftW0]; omega⟩
      · right; left; exact ⟨rfl, by simp [shiftW1, hb4], rfl, by simp [shiftW1]; omega⟩
      · right; right; left; exact ⟨rfl, by simp [shiftNegV0, hb4], rfl, by simp [shiftNegV0]; omega⟩
    · simp only [targetSlots, show ¬ (b.1 1 % 2 = 1) by omega, ↓reduceIte] at hτ
      split_ifs at hτ
      · rw [mem_singleton] at hτ; subst hτ
        right; right; right; left
        exact ⟨rfl, by simp [shiftNegV0, hb4], rfl, by simp [shiftNegV0]; omega⟩
      · rw [mem_insert, mem_singleton] at hτ
        rcases hτ with rfl | rfl
        · right; right; right; right; left
          exact ⟨rfl, by simp [shiftW0, hb4], rfl, by simp [shiftW0]; omega⟩
        · right; right; right; right; right
          exact ⟨rfl, by simp [shiftW1, hb4], rfl, by simp [shiftW1]; omega⟩
  have s1 := hsig hb₁ h1
  have s2 := hsig hb₂ h2
  rcases s1 with ⟨e1, a1, v1, p1⟩ | ⟨e1, a1, v1, p1⟩ | ⟨e1, a1, v1, p1⟩ |
      ⟨e1, a1, v1, p1⟩ | ⟨e1, a1, v1, p1⟩ | ⟨e1, a1, v1, p1⟩ <;>
    rcases s2 with ⟨e2, a2, v2, p2⟩ | ⟨e2, a2, v2, p2⟩ | ⟨e2, a2, v2, p2⟩ |
      ⟨e2, a2, v2, p2⟩ | ⟨e2, a2, v2, p2⟩ | ⟨e2, a2, v2, p2⟩ <;>
    try omega
  · exact shiftW0_inj (Prod.mk.inj (e1.symm.trans e2)).1
  · exact shiftW1_inj (Prod.mk.inj (e1.symm.trans e2)).1
  · exact shiftNegV0_inj (Prod.mk.inj (e1.symm.trans e2)).1
  · exact shiftNegV0_inj (Prod.mk.inj (e1.symm.trans e2)).1
  · exact shiftW0_inj (Prod.mk.inj (e1.symm.trans e2)).1
  · exact shiftW1_inj (Prod.mk.inj (e1.symm.trans e2)).1

private lemma slotSeries_eq_lift (σ : LatticeA × ℕ) :
    slotSeries σ =
      liftUQToUZQ (PowerSeries.X ^ (quadQ σ.1.1).toNat * pairedOneFactor σ.1) *
        liftLaurentZToUZQ (LaurentPolynomial.T (slotZExp σ)) := by
  simp only [slotSeries, map_mul, map_pow, liftUQToUZQ_X]

private lemma isNonnegUZQ_group_sum {b : LatticeA} (hb : b ∈ exceptionalSet) :
    IsNonnegUZQ (∑ σ ∈ insert (b, 0) (targetSlots b), slotSeries σ) := by
  have hnotmem : (b, 0) ∉ targetSlots b := fun hm ↦
    (targetSlots_valid_and_nonexceptional hb hm).2 hb
  rw [Finset.sum_insert hnotmem]
  have hb_par := mem_exceptionalSet_iff_parity.mp hb
  have hb_mod := mem_exceptionalSet_iff_mod2.mp hb
  have hb4 : b.1 4 = 1 := hb_par.1
  have hQb : 1 ≤ quadQ b.1 := one_le_quadQ b
  have hqb_cast : ((quadQ b.1).toNat : ℤ) = quadQ b.1 := Int.toNat_of_nonneg (by omega)
  have hzW0 : slotZExp (shiftW0 b, 0) = slotZExp (b, 0) := by
    simp [slotZExp, linL_rotRho_shiftW0]
  have hzW1 : slotZExp (shiftW1 b, 1) = slotZExp (b, 0) := by
    simp [slotZExp, linL_rotRho_shiftW1]
  have hzV0 : slotZExp (shiftNegV0 b, 0) = slotZExp (b, 0) := by
    simp [slotZExp, linL_rotRho_shiftNegV0]
  have hcomb2 : ∀ (c : LatticeA) (v : ℕ), slotZExp (c, v) = slotZExp (b, 0) →
      IsNonnegUQ (PowerSeries.X ^ (quadQ b.1).toNat * pairedOneFactor b +
        PowerSeries.X ^ (quadQ c.1).toNat * pairedOneFactor c) →
      IsNonnegUZQ (slotSeries (b, 0) + slotSeries (c, v)) := fun c v hz hnn ↦ by
    rw [slotSeries_eq_lift, slotSeries_eq_lift, hz, ← add_mul, ← map_add]
    exact isNonnegUZQ_mul (isNonnegUZQ_liftUQToUZQ hnn)
      (isNonnegUZQ_liftLaurentZToUZQ (isNonnegLaurent_T _))
  rcases hb_par.2 with hall | hpar
  · have hA : pairedOneFactor b = kernelA := pairedOneFactor_eq_kernelA_of_all_odd hb4 hall
    have hb1_mod : b.1 1 % 2 = 1 := by obtain ⟨k, hk⟩ := hall 1; omega
    simp only [targetSlots, hb1_mod, ↓reduceIte]
    by_cases h1 : 1 ≤ b.1 1
    · simp only [h1, ↓reduceIte, Finset.sum_singleton]
      refine hcomb2 (shiftW0 b) 0 hzW0 ?_
      rw [hA, pairedOneFactor_shiftW0_eq_kernelE hb]
      obtain ⟨k, hk⟩ := hall 1
      have hQc := one_le_quadQ (shiftW0 b)
      have hQ := quadQ_shiftW0 b
      exact isNonnegUQ_case1ab_sum (h := k.toNat) (by omega)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 1 ≤ b.1 2
      · simp only [h2, ↓reduceIte, Finset.sum_singleton]
        refine hcomb2 (shiftW1 b) 1 hzW1 ?_
        rw [hA, pairedOneFactor_shiftW1_eq_kernelE hb]
        obtain ⟨k, hk⟩ := hall 2
        have hQc := one_le_quadQ (shiftW1 b)
        have hQ := quadQ_shiftW1 b
        exact isNonnegUQ_case1ab_sum (h := k.toNat) (by omega)
      · simp only [h2, ↓reduceIte, Finset.sum_singleton]
        refine hcomb2 (shiftNegV0 b) 0 hzV0 ?_
        rw [hA, pairedOneFactor_shiftNegV0_eq_kernelB hb4 hall]
        obtain ⟨k1, hk1⟩ := hall 1; obtain ⟨k2, hk2⟩ := hall 2
        have hsum := b.2; rw [Fin.sum_univ_five] at hsum
        have hQc := one_le_quadQ (shiftNegV0 b)
        have hQ := quadQ_shiftNegV0 b
        set h : ℕ := (-k1 - k2 - 2).toNat
        have hexp : (quadQ b.1).toNat = (quadQ (shiftNegV0 b).1).toNat + (3 + 10 * h) := by omega
        rw [hexp, pow_add,
          show PowerSeries.X ^ (quadQ (shiftNegV0 b).1).toNat * PowerSeries.X ^ (3 + 10 * h) *
              kernelA + PowerSeries.X ^ (quadQ (shiftNegV0 b).1).toNat * kernelB =
            PowerSeries.X ^ (quadQ (shiftNegV0 b).1).toNat *
              (kernelB + PowerSeries.X ^ (3 + 10 * h) * kernelA) by ring]
        exact isNonnegUQ_mul (isNonnegUQ_X_pow _) (isNonnegUQ_kernelB_add_shifted_kernelA h)
  · have hA' : pairedOneFactor b = kernelA' := pairedOneFactor_eq_kernelA'_of_parity10011 hb4 hpar
    have hC_shift : pairedOneFactor (shiftNegV0 b) = kernelC :=
      pairedOneFactor_shiftNegV0_eq_kernelC hb4 hpar
    obtain ⟨_, ⟨p, hp⟩, ⟨r, hr⟩, _, _⟩ := hpar
    have hb1_mod : b.1 1 % 2 = 0 := by omega
    simp only [targetSlots, show ¬ (b.1 1 % 2 = 1) by omega, ↓reduceIte]
    by_cases hpr : b.1 1 + b.1 2 ≤ -2
    · simp only [hpr, ↓reduceIte, Finset.sum_singleton]
      refine hcomb2 (shiftNegV0 b) 0 hzV0 ?_
      rw [hA', hC_shift]
      have hsum := b.2; rw [Fin.sum_univ_five] at hsum
      have hQc := one_le_quadQ (shiftNegV0 b)
      have hQ := quadQ_shiftNegV0 b
      set h : ℕ := (-p - r - 1).toNat
      have hexp : (quadQ b.1).toNat = (quadQ (shiftNegV0 b).1).toNat + (3 + 10 * h) := by omega
      rw [hexp, pow_add,
        show PowerSeries.X ^ (quadQ (shiftNegV0 b).1).toNat * PowerSeries.X ^ (3 + 10 * h) *
            kernelA' + PowerSeries.X ^ (quadQ (shiftNegV0 b).1).toNat * kernelC =
          PowerSeries.X ^ (quadQ (shiftNegV0 b).1).toNat *
            (kernelC + PowerSeries.X ^ (3 + 10 * h) * kernelA') by ring]
      exact isNonnegUQ_mul (isNonnegUQ_X_pow _) (isNonnegUQ_kernelC_add_shifted_kernelA' h)
    · have hpair_ne : (shiftW0 b, (0 : ℕ)) ≠ (shiftW1 b, 1) :=
        fun h ↦ absurd (Prod.mk.inj h).2 (by decide)
      simp only [hpr, ↓reduceIte, Finset.sum_pair hpair_ne]
      rw [slotSeries_eq_lift, slotSeries_eq_lift, slotSeries_eq_lift, hzW0, hzW1,
        ← add_assoc, ← add_mul, ← add_mul, ← map_add, ← map_add]
      refine isNonnegUZQ_mul (isNonnegUZQ_liftUQToUZQ ?_)
        (isNonnegUZQ_liftLaurentZToUZQ (isNonnegLaurent_T _))
      rw [hA', pairedOneFactor_shiftW0_eq_kernelE hb, pairedOneFactor_shiftW1_eq_kernelE hb]
      have hQ0 := quadQ_shiftW0 b
      have hQ1 := quadQ_shiftW1 b
      have hQ0_pos := one_le_quadQ (shiftW0 b)
      have hQ1_pos := one_le_quadQ (shiftW1 b)
      exact isNonnegUQ_case2b_sum (p := p) (r := r) (by omega)
        (by dsimp; omega) (by dsimp; omega)

/-! ### Theorem `thm:nine-factors` (positive direction) -/

/-- **Theorem `thm:nine-factors`** (positive direction, nine-factor series):
$\mathcal{G}_9(u, z, q) = \Omega(u, z, q) / ([5]_z D(q)) \in
\mathbb{N}[u, u^{-1}, z, z^{-1}][[q]]$. -/
theorem isNonnegUZQ_nineFactorSeries : IsNonnegUZQ nineFactorSeries := by
  refine isNonnegUZQ_iff.mpr fun N j k ↦ ?_
  let excN : Finset LatticeA :=
    (latticeABox N).filter fun b ↦
      b.1 4 = 1 ∧
        ((b.1 0 % 2 = 1 ∧ b.1 1 % 2 = 1 ∧ b.1 2 % 2 = 1 ∧ b.1 3 % 2 = 1) ∨
          (b.1 0 % 2 = 1 ∧ b.1 1 % 2 = 0 ∧ b.1 2 % 2 = 0 ∧ b.1 3 % 2 = 1))
  have mem_excN : ∀ b : LatticeA, b ∈ excN ↔ b ∈ latticeABox N ∧ b ∈ exceptionalSet := fun b ↦ by
    simp only [excN, mem_filter, mem_exceptionalSet_iff_mod2]
  let group : LatticeA → Finset (LatticeA × ℕ) := fun b ↦ insert (b, 0) (targetSlots b)
  let M : ℕ := max N ((excN.biUnion targetSlots).sup fun σ ↦ (quadQ σ.1.1).toNat)
  have hNM : N ≤ M := le_max_left _ _
  let used : Finset (LatticeA × ℕ) := excN.biUnion group
  have hused_sub : used ⊆ slotBox M := by
    intro σ hσ
    rcases mem_biUnion.mp hσ with ⟨b, hb, hσg⟩
    obtain ⟨hbN, hbE⟩ := (mem_excN b).mp hb
    rw [mem_slotBox_iff]
    rcases mem_insert.mp hσg with rfl | hσt
    · have hb4 : b.1 4 = 1 := (mem_exceptionalSet_iff_mod2.mp hbE).1
      exact ⟨latticeABox_mono hNM hbN, by dsimp; omega⟩
    · refine ⟨mem_latticeABox_iff.mpr ?_, (targetSlots_valid_and_nonexceptional hbE hσt).1⟩
      have hsup : (quadQ σ.1.1).toNat ≤ M :=
        le_trans (Finset.le_sup (f := fun τ : LatticeA × ℕ ↦ (quadQ τ.1.1).toNat)
          (mem_biUnion.mpr ⟨b, hb, hσt⟩)) (le_max_right _ _)
      have hQpos := one_le_quadQ σ.1
      omega
  have hdisj : Set.PairwiseDisjoint (excN : Set LatticeA) group := by
    intro b₁ hb₁ b₂ hb₂ hne
    have hb₁E := ((mem_excN b₁).mp hb₁).2
    have hb₂E := ((mem_excN b₂).mp hb₂).2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rcases mem_insert.mp h1 with rfl | h1t <;> rcases mem_insert.mp h2 with h2e | h2t
    · exact hne (Prod.mk.inj h2e).1
    · exact (targetSlots_valid_and_nonexceptional hb₂E h2t).2 hb₁E
    · rw [h2e] at h1t
      exact (targetSlots_valid_and_nonexceptional hb₁E h1t).2 hb₂E
    · exact hne (targetSlots_inj hb₁E hb₂E h1t h2t)
  rw [coeffQUZ_def, coeff_nineFactorSeries_eq_slotBox hNM, laurent_coeff_sum_eq,
    laurent_coeff_sum_eq]
  have hrewrite :
      ∑ σ ∈ slotBox M, (((slotSeries σ).coeff N).coeff j).coeff k =
        ∑ σ ∈ slotBox M, coeffQUZ N j k (slotSeries σ) :=
    Finset.sum_congr rfl fun σ _ ↦ (coeffQUZ_def N j k (slotSeries σ)).symm
  rw [hrewrite, ← Finset.sum_sdiff hused_sub]
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun σ hσ ↦ ?_
    obtain ⟨hσM, hσnot⟩ := mem_sdiff.mp hσ
    obtain ⟨hσbox, hσv⟩ := mem_slotBox_iff.mp hσM
    by_cases hE : σ.1 ∈ exceptionalSet
    · have hσ4 : σ.1.1 4 = 1 := (mem_exceptionalSet_iff_mod2.mp hE).1
      have hv0 : σ.2 = 0 := by omega
      have hnotN : σ.1 ∉ latticeABox N := fun hN ↦ by
        apply hσnot
        exact mem_biUnion.mpr ⟨σ.1, (mem_excN σ.1).mpr ⟨hN, hE⟩,
          mem_insert.mpr (Or.inl (Prod.ext rfl hv0))⟩
      rw [mem_latticeABox_iff] at hnotN
      have hQpos := one_le_quadQ σ.1
      have hcoeff0 : (slotSeries σ).coeff N = 0 := by
        rw [slotSeries, mul_assoc, PowerSeries.coeff_X_pow_mul']
        simp [show ¬ (quadQ σ.1.1).toNat ≤ N by omega]
      simp [coeffQUZ_def, hcoeff0]
    · have hpos : 0 < σ.1.1 4 := by omega
      have hnn : IsNonnegUZQ (slotSeries σ) := by
        rw [slotSeries_eq_lift]
        exact isNonnegUZQ_mul
          (isNonnegUZQ_liftUQToUZQ (isNonnegUQ_mul (isNonnegUQ_X_pow _)
            (isNonnegUQ_pairedOneFactor_of_not_mem hpos hE)))
          (isNonnegUZQ_liftLaurentZToUZQ (isNonnegLaurent_T _))
      exact isNonnegUZQ_iff.mp hnn N j k
  · rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_nonneg fun b hb ↦ ?_
    rw [← coeffQUZ_sum]
    exact isNonnegUZQ_iff.mp (isNonnegUZQ_group_sum ((mem_excN b).mp hb).2) N j k

/-- **Theorem `thm:nine-factors`** (positive direction for all $0 \le M \le 9$):
$D(q)^M \Psi(u, z, q) / [5]_z \in \mathbb{N}[u, u^{-1}, z, z^{-1}][[q]]$ for every $M \le 9$. -/
theorem isNonnegUZQ_eulerDUZQ_pow_mul_quotientSeries {M : ℕ} (hM : M ≤ 9) :
    IsNonnegUZQ (eulerDUZQ ^ M * quotientSeries) := by
  have heq : eulerDUZQ ^ M * quotientSeries = nineFactorSeries * eulerDInvUZQ ^ (9 - M) := by
    rw [quotientSeries_def, nineFactorSeries_def,
      show (10 : ℕ) = 1 + M + (9 - M) by omega, pow_add, pow_add]
    calc eulerDUZQ ^ M * (bareQuotientSeries * (eulerDInvUZQ ^ 1 * eulerDInvUZQ ^ M *
            eulerDInvUZQ ^ (9 - M)))
        = bareQuotientSeries * eulerDInvUZQ * (eulerDUZQ * eulerDInvUZQ) ^ M *
            eulerDInvUZQ ^ (9 - M) := by rw [pow_one, mul_pow]; ring
      _ = bareQuotientSeries * eulerDInvUZQ * eulerDInvUZQ ^ (9 - M) := by
            rw [eulerDUZQ_mul_eulerDInvUZQ, one_pow, mul_one]
  rw [heq]
  exact isNonnegUZQ_mul isNonnegUZQ_nineFactorSeries
    (isNonnegUZQ_pow isNonnegUZQ_eulerDInvUZQ (9 - M))

end Papers.arxiv_2610_28186
