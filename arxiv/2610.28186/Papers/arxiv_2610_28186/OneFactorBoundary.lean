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
public import Papers.arxiv_2610_28186.SeriesTools
public import Papers.arxiv_2610_28186.ThetaKernel
public import PaperLib.NumberTheory.QSeries.RamanujanTheta

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The One-Factor Boundary and Mixed Five-Theta Kernels

Formalization of Section 5.1 of `arXiv:2610.28186`: exact nonnegativity threshold for the
two-theta kernel $\mathcal{F}_{\ell, t}(u, q)$, the negative-coefficient locus of
$\mathcal{F}_{1, 0}$, mixed theta addition $S(u, q) S(u^{-1}, q) = \psi(q^2) \mathcal{T}(u, q)$,
Gauss's identity $\psi(x) / E(x) = 1 / O(x)^2$, mixed one-factor kernel positivity, and
nonnegativity of the five-theta kernels $\mathsf{B}$ and $\mathsf{C}$.

## Main declarations

- `one_factor_large_square_eq`, `one_factor_large_square`: factorization and nonnegativity of
  $(1 - x^d)^2 / E(x)$ for $d \ge 2$ (`eq:one-factor-large-square`).
- `exceptional_one_factor_square_coeff`, `exceptional_one_factor_square`: exact formula and
  unique negative coefficient of $(1 - x)^2 / E(x)$ (`eq:exceptional-one-factor-square`).
- `thetaKernel_one_zero_neg_locus`, `thetaKernel_zero_neg_infinitely_often`,
  `isNonnegUQ_thetaKernel_iff`: exact classification of nonnegativity of $\mathcal{F}_{\ell, t}$
  (Proposition `prop:kernel-exact-threshold`, Equation `eq:one-factor-negative-locus`).
- `thetaT`, `psiSeries`, `oddEulerInv`, `mixed_theta_addition`, `psi_mul_eulerEInv_eq`,
  `isNonnegUQ_mixed_thetaKernel`: mixed theta kernel positivity
  (Proposition `prop:mixed-theta-kernel`, Equations `eq:mixed-theta-kernel`,
  `eq:mixed-theta-addition`, `eq:psi-euler-specialization`).
- `isNonnegUQ_kernelC`, `isNonnegUQ_kernelB`: nonnegativity of $\mathsf{C}$ and $\mathsf{B}$
  (Corollary `cor:mixed-five-theta`).

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 5.1:
  Propositions `prop:kernel-exact-threshold` and `prop:mixed-theta-kernel`, and Corollary
  `cor:mixed-five-theta`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open PowerSeries LaurentPolynomial Finset

/-! ### One-factor boundary (`prop:kernel-exact-threshold`) -/

/-- Explicit product factorization for $(1 - x^d)^2 / E(x)$ when $d \ge 2$. -/
lemma one_factor_large_square_eq {d : ℕ} (hd : 2 ≤ d) :
    (1 - X ^ d) ^ 2 * eulerEInv =
      (∑ i ∈ range d, (X : SeriesZ) ^ i) *
        eulerProd (fun k ↦ if k = 1 ∨ k = d then 0 else 1) := by
  have heuler : eulerEInv = eulerFactorInv 1 * eulerFactorInv d *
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
  rw [heuler, show (1 - X ^ d) ^ 2 * (eulerFactorInv 1 * eulerFactorInv d *
        eulerProd (fun k ↦ if k = 1 ∨ k = d then 0 else 1)) =
      ((1 - X ^ d) * eulerFactorInv 1) * ((1 - X ^ d) * eulerFactorInv d) *
        eulerProd (fun k ↦ if k = 1 ∨ k = d then 0 else 1) by ring,
    one_sub_X_pow_mul_eulerFactorInv (by omega), mul_one]
  congr 1; simpa using one_sub_X_pow_mul_eulerFactorInv_dvd (d := 1) (m := d) le_rfl (one_dvd d)

/-- Nonnegativity of $(1 - x^d)^2 / E(x)$ for every $d \ge 2$. -/
lemma one_factor_large_square {d : ℕ} (hd : 2 ≤ d) : IsNonnegZ ((1 - X ^ d) ^ 2 * eulerEInv) := by
  rw [one_factor_large_square_eq hd]
  exact isNonnegZ_mul (isNonnegZ_sum _ fun _ _ ↦ isNonnegZ_X_pow _) (isNonnegZ_eulerProd _)

private lemma one_sub_X_mul_prod_Icc_two (M : ℕ) (hM : 1 ≤ M) :
    let P : ℕ → SeriesZ := fun m ↦ ∏ k ∈ Icc 2 m, eulerFactorInv k
    (1 - X) * P M =
      1 - X + X ^ 2 + (∑ d ∈ Icc 2 M, X ^ (2 * d) * P d) - X ^ (M + 1) * P M := by
  intro P; induction M, hM using Nat.le_induction with
  | base => simp [P]
  | succ M hM ih =>
    have hIcc : Icc 2 (M + 1) = insert (M + 1) (Icc 2 M) := by ext k; simp; omega
    have hnot : M + 1 ∉ Icc 2 M := by simp
    have hPM : P M = (1 - X ^ (M + 1)) * P (M + 1) := by
      have hst : P (M + 1) = P M * eulerFactorInv (M + 1) := by
        simp only [P, hIcc, prod_insert hnot, mul_comm]
      rw [hst, mul_left_comm, mul_comm (1 - X ^ (M + 1)), mul_comm (eulerFactorInv _),
        one_sub_X_pow_mul_eulerFactorInv (by omega), mul_one]
    have hX2 : (X : SeriesZ) ^ (M + 1) * X ^ (M + 1) = X ^ (2 * (M + 1)) := by
      rw [← pow_add]; congr 1; ring
    have hXs : (X : SeriesZ) * X ^ (M + 1) = X ^ (M + 1 + 1) := by rw [← pow_succ']
    rw [hIcc, sum_insert hnot]
    linear_combination ih - (1 - X + X ^ (M + 1)) * hPM + hX2 * P (M + 1) - hXs * P (M + 1)

/-- Explicit coefficient formula for the exceptional square $(1 - x)^2 / E(x)$. -/
lemma exceptional_one_factor_square_coeff {n M : ℕ} (hnM : n ≤ M) (hM1 : 1 ≤ M) :
    ((1 - X) ^ 2 * eulerEInv).coeff n =
      (1 - X + X ^ 2 +
        ∑ d ∈ Icc 2 M, X ^ (2 * d) * ∏ k ∈ Icc 2 d, eulerFactorInv k).coeff n := by
  let c2 : ℕ → ℕ := fun k ↦ if 2 ≤ k then 1 else 0
  have hmul : (1 - X) * eulerEInv = eulerProd c2 := by
    rw [← eulerProd_const_one, show (X : SeriesZ) = X ^ 1 by simp,
      one_sub_X_pow_mul_eulerProd le_rfl le_rfl]
    exact eulerProd_congr fun k hk ↦ by
      by_cases hk1 : k = 1
      · subst hk1; simp [Function.update, c2]
      · simp [Function.update, hk1, c2, show 2 ≤ k by omega]
  have hprod : ∀ m ≤ M,
      (eulerProd c2).coeff m = (∏ k ∈ Icc 2 M, eulerFactorInv k).coeff m := fun m hm ↦ by
    rw [coeff_eulerProd_eq_prod_of_le c2 hm]; congr 1
    rw [show Icc 1 M = insert 1 (Icc 2 M) by ext k; simp; omega, prod_insert (by simp)]
    simp only [c2, show ¬ 2 ≤ 1 by omega, ↓reduceIte, pow_zero, one_mul]
    exact prod_congr rfl fun k hk ↦ by simp [(mem_Icc.mp hk).1]
  rw [show (1 - X) ^ 2 * eulerEInv = eulerProd c2 * (1 - X) by rw [← hmul]; ring,
    coeff_mul_congr_left fun k hk ↦ hprod k (hk.trans hnM), mul_comm,
    one_sub_X_mul_prod_Icc_two M hM1, map_sub, coeff_X_pow_mul']
  simp [show ¬ M + 1 ≤ n by omega]

/-- The exceptional square $(1 - x)^2 / E(x)$ has coefficient $-1$ at $x^1$ and nonnegative
coefficients at all other degrees. -/
lemma exceptional_one_factor_square :
    IsNonnegZ ((1 - X) ^ 2 * eulerEInv + X) ∧ ((1 - X) ^ 2 * eulerEInv).coeff 1 = -1 := by
  refine ⟨isNonnegZ_iff.mpr fun n ↦ ?_, by
    rw [exceptional_one_factor_square_coeff le_rfl le_rfl]; simp [coeff_X_pow]⟩
  rw [map_add, exceptional_one_factor_square_coeff (le_max_left n 1) (le_max_right n 1),
    ← map_add, show (1 - X + X ^ 2 + ∑ d ∈ Icc 2 (max n 1),
          X ^ (2 * d) * ∏ k ∈ Icc 2 d, eulerFactorInv k) + X =
      1 + X ^ 2 + ∑ d ∈ Icc 2 (max n 1), X ^ (2 * d) * ∏ k ∈ Icc 2 d, eulerFactorInv k by ring]
  refine isNonnegZ_iff.mp (isNonnegZ_add (isNonnegZ_add isNonnegZ_one (isNonnegZ_X_pow 2))
    (isNonnegZ_sum _ fun d _ ↦ isNonnegZ_mul (isNonnegZ_X_pow _) ?_)) n
  induction (Icc 2 d) using Finset.induction_on with
  | empty => simpa using isNonnegZ_one
  | insert a s ha ih =>
    rw [prod_insert ha]; exact isNonnegZ_mul (isNonnegZ_eulerFactorInv a) ih

private lemma seriesR_one_even_nonneg (M : ℕ) :
    IsNonnegZ (∑ m ∈ Icc 1 M, X ^ (2 * m * (m - 1)) * seriesR 1 (2 * m) 2) :=
  isNonnegZ_sum _ fun m hm ↦ by
    rw [seriesR_def, pow_one]
    exact isNonnegZ_mul (isNonnegZ_X_pow _)
      (one_factor_large_square (by have := (mem_Icc.mp hm).1; omega))

private lemma seriesR_one_odd_props (M : ℕ) :
    let S : SeriesZ := ∑ m ∈ range (M + 1), X ^ (2 * m ^ 2) * seriesR 1 (2 * m + 1) 2
    IsNonnegZ (S + X) ∧ S.coeff 1 = -1 := by
  intro S
  set tail : SeriesZ :=
    ∑ m ∈ Icc 1 M, X ^ (2 * m ^ 2) * ((1 - X ^ (2 * m + 1)) ^ 2 * eulerEInv)
  have hsplit : S = (1 - X) ^ 2 * eulerEInv + tail := by
    simp only [S, tail]; rw [sum_range_eq_add_Ico _ (Nat.succ_pos M),
      show Ico 1 (M + 1) = Icc 1 M by ext k; simp]; simp [seriesR_def]
  have htnn : IsNonnegZ tail := isNonnegZ_sum _ fun m hm ↦ isNonnegZ_mul (isNonnegZ_X_pow _)
    (one_factor_large_square (by have := (mem_Icc.mp hm).1; omega))
  have ht1 : tail.coeff 1 = 0 := by
    simp only [tail, map_sum]; exact sum_eq_zero fun m hm ↦ by
      have := (mem_Icc.mp hm).1; rw [coeff_X_pow_mul']; simp [show ¬ 2 * m ^ 2 ≤ 1 by nlinarith]
  refine ⟨?_, by rw [hsplit, map_add, exceptional_one_factor_square.2, ht1, add_zero]⟩
  rw [hsplit, show (1 - X) ^ 2 * eulerEInv + tail + X = ((1 - X) ^ 2 * eulerEInv + X) + tail by
    ring]
  exact isNonnegZ_add exceptional_one_factor_square.1 htnn

/-- Exact negative-coefficient locus of $\mathcal{F}_{1, 0}(u, q)$:
$[u^J q^{J^2 - J + 2}] \mathcal{F}_{1, 0} = -1$ for odd $J$, and all other coefficients are
nonnegative. -/
theorem thetaKernel_one_zero_neg_locus (J : ℤ) (N : ℕ) :
    (Odd J ∧ N = (J ^ 2 - J).toNat + 2 → (coeffU J (thetaKernel 1 0)).coeff N = -1) ∧
      (¬ (Odd J ∧ N = (J ^ 2 - J).toNat + 2) → 0 ≤ (coeffU J (thetaKernel 1 0)).coeff N) := by
  refine ⟨fun ⟨hJ, hN⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · rw [coeff_coeffU_thetaKernel]
    simp only [Int.not_even_iff_odd.mpr hJ, ↓reduceIte, seriesU_zero, mul_zero, add_zero]
    rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))),
      show N - (J ^ 2 - J).toNat = 2 * 1 by omega, coeff_expand_mul]
    exact (seriesR_one_odd_props N).2
  · rw [coeff_coeffU_thetaKernel]
    by_cases hJ : Even J
    · simp only [hJ, ↓reduceIte, seriesU_zero, mul_zero, add_zero]
      exact isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_X_pow _)
        (isNonnegZ_expand (NeZero.ne 2) (seriesR_one_even_nonneg (N + 1)))) N
    · have hodd : Odd J := Int.not_even_iff_odd.mp hJ
      simp only [hJ, ↓reduceIte, seriesU_zero, mul_zero, add_zero]; rw [coeff_X_pow_mul']
      split_ifs with hle
      · by_cases h2 : 2 ∣ N - (J ^ 2 - J).toNat
        · obtain ⟨n, hn⟩ := h2; rw [hn, coeff_expand_mul]
          have h1 := isNonnegZ_iff.mp (seriesR_one_odd_props N).1 n
          rw [map_add, coeff_X] at h1
          simpa [show n ≠ 1 from fun h ↦ hnot ⟨hodd, by omega⟩] using h1
        · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
      · exact le_rfl

/-- For $\ell = 0$ and any $t \in \mathbb{N}$, $[u^0 q^{1 + 2t + 4r^2}] \mathcal{F}_{0, t} = -2$
for all $r > t$. -/
theorem thetaKernel_zero_neg_infinitely_often (t : ℕ) :
    ∀ r : ℕ, t < r → (coeffU 0 (thetaKernel 0 t)).coeff (1 + 2 * t + 4 * r ^ 2) = -2 := by
  intro r hr; rw [coeffU_thetaKernel_eq]
  simp only [show Even (0 : ℤ) from ⟨0, rfl⟩, ↓reduceIte, pow_zero, mul_one, zero_pow two_ne_zero,
    sub_self, Int.toNat_zero, zero_add, pow_one]
  rw [seriesU_eq_mul_eulerEInv, pow_zero, mul_one,
    show theta1 - theta0 + theta0 * (1 - X ^ t) = theta1 - X ^ t * theta0 by ring,
    show 1 + 2 * t + 4 * r ^ 2 = 2 * (t + 2 * r ^ 2) + 1 by ring, coeff_succ_X_mul,
    coeff_expand_mul, map_sub, coeff_X_pow_mul',
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega))), Nat.add_sub_cancel_left,
    coeff_theta0_two_mul_sq (by omega),
    coeff_theta1_eq_zero fun s hs ↦ by
      rcases lt_or_ge s r with hlt | hge
      · have : s + 1 ≤ r := hlt; nlinarith
      · nlinarith]
  ring

/-- Exact threshold for nonnegativity of $\mathcal{F}_{\ell, t}(u, q)$:
$\mathcal{F}_{\ell, t}(u, q) \in \mathbb{N}[u, u^{-1}][[q]] \iff \ell \ge 2 \lor
(\ell = 1 \land t \ge 1)$. -/
theorem isNonnegUQ_thetaKernel_iff (ℓ t : ℕ) :
    IsNonnegUQ (thetaKernel ℓ t) ↔ 2 ≤ ℓ ∨ (ℓ = 1 ∧ 1 ≤ t) := by
  constructor
  · intro hnn
    by_cases h2 : 2 ≤ ℓ
    · exact Or.inl h2
    · by_cases h1 : ℓ = 1
      · subst h1; right; refine ⟨rfl, ?_⟩
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · have hneg := (thetaKernel_one_zero_neg_locus 1 2).1 ⟨odd_one, by decide⟩
          have hge := isNonnegUQ_iff.mp hnn 2 1; rw [← coeff_coeffU] at hge; omega
        · exact ht
      · have h0 : ℓ = 0 := by omega
        subst h0
        have hneg := thetaKernel_zero_neg_infinitely_often t (t + 1) (Nat.lt_succ_self t)
        have hge := isNonnegUQ_iff.mp hnn (1 + 2 * t + 4 * (t + 1) ^ 2) 0
        rw [← coeff_coeffU] at hge; omega
  · rintro (h2 | ⟨rfl, ht⟩)
    · exact isNonnegUQ_thetaKernel h2 t
    · rw [isNonnegUQ_iff_forall_coeffU]
      intro J; refine isNonnegZ_iff.mpr fun N ↦ ?_; rw [coeff_coeffU_thetaKernel]
      by_cases hJ : Even J
      · simp only [hJ, ↓reduceIte]
        exact isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_X_pow _)
          (isNonnegZ_expand (NeZero.ne 2) (isNonnegZ_add (seriesR_one_even_nonneg (N + 1))
            (isNonnegZ_mul isNonnegZ_theta0 (isNonnegZ_seriesU le_rfl t))))) N
      · simp only [hJ, ↓reduceIte]
        have hcorr : IsNonnegZ (X * theta1 * seriesU 1 t - X) := by
          have hnn' := isNonnegZ_mul (isNonnegZ_mul isNonnegZ_X isNonnegZ_theta1)
            (isNonnegZ_seriesU le_rfl t)
          refine isNonnegZ_iff.mpr fun n ↦ ?_; rw [map_sub, coeff_X]
          by_cases hn : n = 1
          · subst hn
            rw [mul_assoc, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul,
              ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
              coeff_theta1_zero, seriesU_of_pos ht, seriesR_eq_eulerProd ht le_rfl,
              coeff_zero_eulerProd]; norm_num
          · simp only [hn, ↓reduceIte, sub_zero]; exact isNonnegZ_iff.mp hnn' n
        rw [show (∑ m ∈ range (N + 1), X ^ (2 * m ^ 2) * seriesR 1 (2 * m + 1) 2) +
              X * theta1 * seriesU 1 t =
            ((∑ m ∈ range (N + 1), X ^ (2 * m ^ 2) * seriesR 1 (2 * m + 1) 2) + X) +
              (X * theta1 * seriesU 1 t - X) by ring]
        exact isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_X_pow _)
          (isNonnegZ_expand (NeZero.ne 2) (isNonnegZ_add (seriesR_one_odd_props N).1 hcorr))) N

/-! ### Mixed theta kernel (`prop:mixed-theta-kernel`, `cor:mixed-five-theta`) -/

/-- Classical Jacobi theta series $\mathcal{T}(u, q) = \sum_{k \in \mathbb{Z}} u^k q^{k^2}$. -/
noncomputable def thetaT : SeriesUQ :=
  PowerSeries.mk fun n ↦ ∑ k ∈ Icc (-(n : ℤ)) (n : ℤ), if k ^ 2 = (n : ℤ) then T k else 0

/-- Definitional formula for `thetaT`. -/
lemma thetaT_def : thetaT = PowerSeries.mk fun n ↦
    ∑ k ∈ Icc (-(n : ℤ)) (n : ℤ), if k ^ 2 = (n : ℤ) then T k else 0 := by rfl

lemma coeff_coeff_thetaT (n : ℕ) (k : ℤ) :
    ((thetaT.coeff n).coeff k) = if k ^ 2 = (n : ℤ) then 1 else 0 := by
  rw [thetaT_def, PowerSeries.coeff_mk, laurent_coeff_sum_eq]
  have hsum : ∑ i ∈ Icc (-(n : ℤ)) (n : ℤ),
        (if i ^ 2 = (n : ℤ) then (T i : LaurentPolynomial ℤ) else 0).coeff k =
      ∑ i ∈ Icc (-(n : ℤ)) (n : ℤ), if i ^ 2 = (n : ℤ) ∧ i = k then (1 : ℤ) else 0 :=
    sum_congr rfl fun i _ ↦ by
      by_cases hi : i ^ 2 = (n : ℤ)
      · simp only [hi, ↓reduceIte, true_and]; exact T_apply k i
      · simp only [hi, ↓reduceIte, false_and]; rfl
  rw [hsum]
  by_cases hk : k ^ 2 = (n : ℤ)
  · simp only [hk, ↓reduceIte]
    rw [sum_eq_single k (fun i _ hik ↦ by simp [hik])
      (fun h ↦ False.elim (h (mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩)))]; simp [hk]
  · simp only [hk, ↓reduceIte]
    exact sum_eq_zero fun i _ ↦ by
      simp [show ¬ (i ^ 2 = (n : ℤ) ∧ i = k) from fun ⟨h1, h2⟩ ↦ hk (h2 ▸ h1)]

lemma coeffU_thetaT (k : ℤ) : coeffU k thetaT = X ^ (k ^ 2).toNat := by
  ext n; rw [coeff_coeffU, coeff_coeff_thetaT, coeff_X_pow]
  have := sq_nonneg k; simp [show k ^ 2 = (n : ℤ) ↔ n = (k ^ 2).toNat by omega]

lemma isNonnegUQ_thetaT : IsNonnegUQ thetaT :=
  isNonnegUQ_iff.mpr fun n k ↦ by rw [coeff_coeff_thetaT]; split_ifs <;> norm_num

/-- Ramanujan's triangular-number series $\psi(x) = \sum_{k \ge 0} x^{k(k+1)/2} = S(1, x)$. -/
noncomputable def psiSeries : SeriesZ := ramanujanPsi ℤ

/-- Definitional formula for `psiSeries`. -/
lemma psiSeries_def : psiSeries = ramanujanPsi ℤ := by rfl

lemma isNonnegZ_psiSeries : IsNonnegZ psiSeries :=
  isNonnegZ_iff.mpr fun n ↦ by
    rw [psiSeries_def, coeff_ramanujanPsi]; dsimp only; split_ifs <;> norm_num

/-- Inverse odd-part Euler product $O(x)^{-1} = \prod_{k \ge 1, k \text{ odd}} (1 - x^k)^{-1}$. -/
noncomputable def oddEulerInv : SeriesZ := eulerProd (fun k ↦ if Odd k then 1 else 0)

/-- Definitional formula for `oddEulerInv`. -/
lemma oddEulerInv_def : oddEulerInv = eulerProd (fun k ↦ if Odd k then 1 else 0) := by rfl

lemma isNonnegZ_oddEulerInv : IsNonnegZ oddEulerInv := by
  rw [oddEulerInv_def]; exact isNonnegZ_eulerProd _

private lemma eulerProd_even_eq_eulerDInv :
    eulerProd (fun k ↦ if Even k then 1 else 0) = eulerDInv := by
  have hexp : ∀ {k : ℕ}, 1 ≤ k →
      expand 2 (NeZero.ne 2) (eulerFactorInv k) = eulerFactorInv (2 * k) := fun {k} hk ↦ by
    ext n; rw [coeff_eulerFactorInv (by omega)]
    by_cases h2 : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h2; rw [coeff_expand_mul, coeff_eulerFactorInv hk]
      simp [show k ∣ m ↔ 2 * k ∣ 2 * m from
        ⟨fun ⟨q, hq⟩ ↦ ⟨q, by linarith⟩, fun ⟨q, hq⟩ ↦ ⟨q, by linarith⟩⟩]
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
      simp [show ¬ 2 * k ∣ n from fun ⟨q, hq⟩ ↦ h2 ⟨k * q, by linarith⟩]
  have hprod : ∀ n : ℕ, ∏ k ∈ Icc 1 n, eulerFactorInv k ^ (if Even k then 1 else 0) =
      expand 2 (NeZero.ne 2) (∏ k ∈ Icc 1 (n / 2), eulerFactorInv k) := fun n ↦ by
    have hfilt : ∏ k ∈ Icc 1 n, eulerFactorInv k ^ (if Even k then 1 else 0) =
        ∏ k ∈ (Icc 1 n).filter Even, eulerFactorInv k := by
      rw [prod_filter]; exact prod_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [map_prod, hfilt]
    exact (prod_bij (fun k _ ↦ 2 * k)
      (fun k hk ↦ mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; omega,
        by have := (mem_Icc.mp hk).2; omega⟩, ⟨k, by ring⟩⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        obtain ⟨hj1, ⟨k, hk⟩⟩ := mem_filter.mp hj
        exact ⟨k, mem_Icc.mpr ⟨by have := (mem_Icc.mp hj1).1; omega,
          by have := (mem_Icc.mp hj1).2; omega⟩, by omega⟩)
      (fun k hk ↦ hexp (mem_Icc.mp hk).1)).symm
  ext n; rw [eulerDInv_def, ← eulerProd_const_one, coeff_eulerProd_eq_prod_of_le _ le_rfl, hprod]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    rw [coeff_expand_mul, coeff_expand_mul, show 2 * m / 2 = m by omega,
      coeff_eulerProd_eq_prod_of_le _ le_rfl]; simp
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2,
      coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]

lemma eulerEInv_eq_oddEulerInv_mul_eulerDInv : eulerEInv = oddEulerInv * eulerDInv := by
  rw [oddEulerInv_def, ← eulerProd_even_eq_eulerDInv, ← eulerProd_add, ← eulerProd_const_one]
  exact eulerProd_congr fun k _ ↦ by
    rcases Nat.even_or_odd k with hk | hk
    · simp [hk, Nat.not_odd_iff_even.mpr hk]
    · simp [hk, Nat.not_even_iff_odd.mpr hk]

/-- Mixed theta addition identity: $S(u, q) S(u^{-1}, q) = \psi(q^2) \mathcal{T}(u, q)$. -/
theorem mixed_theta_addition :
    thetaS * thetaSInv = liftZToUQ (expand 2 (NeZero.ne 2) psiSeries) * thetaT := by
  refine PowerSeries.ext fun N ↦ LaurentPolynomial.ext fun k ↦ ?_
  rw [← coeff_coeffU, ← coeff_coeffU, coeffU_liftZToUQ_mul, coeffU_thetaT,
    mul_comm (expand 2 (NeZero.ne 2) psiSeries),
    coeff_coeffU_mul_of_support (fun _ hn _ hh ↦ thetaS_support_le hn hh) k,
    sum_congr rfl fun a _ ↦ by
      rw [thetaSInv_def, coeffU_invertU, show -(k - a) = a - k by ring, coeff_coeffU_thetaS_mul]]
  have hid : ∀ a : ℤ, a * (2 * a - 1) + (a - k) * (2 * (a - k) - 1) =
      k ^ 2 + (2 * a - k) * (2 * a - k - 1) := fun a ↦ by ring
  have huniq : ∀ a₁ a₂ : ℤ,
      a₁ * (2 * a₁ - 1) + (a₁ - k) * (2 * (a₁ - k) - 1) = (N : ℤ) →
      a₂ * (2 * a₂ - 1) + (a₂ - k) * (2 * (a₂ - k) - 1) = (N : ℤ) → a₁ = a₂ := fun a₁ a₂ h1 h2 ↦ by
    have : (2 * a₁ - 2 * a₂) * (2 * a₁ + 2 * a₂ - 2 * k - 1) = 0 := by
      have := hid a₁; have := hid a₂; linarith
    rcases mul_eq_zero.mp this with h | h <;> omega
  rw [coeff_X_pow_mul']; have hknn : 0 ≤ k ^ 2 := sq_nonneg k
  by_cases hsol : ∃ a : ℤ, a * (2 * a - 1) + (a - k) * (2 * (a - k) - 1) = (N : ℤ)
  · obtain ⟨a, ha⟩ := hsol
    have hmem : a ∈ Icc (-(N : ℤ)) (N : ℤ) := by
      have := quad_nonneg_2h (a - k); rw [mem_Icc]; constructor <;> nlinarith
    rw [sum_eq_single a
        (fun b _ hba ↦ by simp [show _ ≠ (N : ℤ) from fun hb ↦ hba (huniq b a hb ha)])
        (fun h ↦ False.elim (h hmem)), ite_eq_left_iff.mpr fun h ↦ False.elim (h ha)]
    have hza : 0 ≤ (2 * a - k) * (2 * a - k - 1) := by
      rcases le_or_gt (2 * a - k) 0 with hh | hh <;> nlinarith
    have hle : (k ^ 2).toNat ≤ N := by have := hid a; omega
    have hsub : ((N - (k ^ 2).toNat : ℕ) : ℤ) = (2 * a - k) * (2 * a - k - 1) := by
      have := hid a; omega
    obtain ⟨r, hr⟩ : ∃ r : ℕ, r * (r + 1) = N - (k ^ 2).toNat := by
      by_cases hp : 0 < 2 * a - k
      · refine ⟨(2 * a - k - 1).toNat, ?_⟩
        zify; rw [hsub, show ((2 * a - k - 1).toNat : ℤ) = 2 * a - k - 1 by omega]; ring
      · refine ⟨(k - 2 * a).toNat, ?_⟩
        zify; rw [hsub, show ((k - 2 * a).toNat : ℤ) = k - 2 * a by omega]; ring
    obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self r).two_dvd
    simp only [hle, ↓reduceIte]
    rw [show N - (k ^ 2).toNat = 2 * (r * (r + 1) / 2) by
        rw [← hr, hm, Nat.mul_div_cancel_left m (by omega)],
      coeff_expand_mul, psiSeries_def, coeff_ramanujanPsi_tri]
  · rw [sum_eq_zero fun a _ ↦ by simp [show _ ≠ (N : ℤ) from fun ha ↦ hsol ⟨a, ha⟩]]
    split_ifs with hle
    · by_cases h2 : 2 ∣ N - (k ^ 2).toNat
      · obtain ⟨m, hm⟩ := h2
        rw [hm, coeff_expand_mul, psiSeries_def, coeff_ramanujanPsi_eq_zero ℤ]
        intro r hr; obtain ⟨w, hw⟩ := (Nat.even_mul_succ_self r).two_dvd
        have h2m : r * (r + 1) = 2 * m := by
          rw [hw, Nat.mul_div_cancel_left w (by omega)] at hr; omega
        have hN : (N : ℤ) = k ^ 2 + (r : ℤ) * ((r : ℤ) + 1) := by
          have h1 : ((2 * m : ℕ) : ℤ) = (N : ℤ) - k ^ 2 := by omega
          have h2' : ((r * (r + 1) : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) := by exact_mod_cast h2m
          push_cast at h1 h2'; linarith
        rcases Int.even_or_odd (k + (r : ℤ) + 1) with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact hsol ⟨a, by rw [hid, show 2 * a - k = (r : ℤ) + 1 by omega, hN]; ring⟩
        · exact hsol ⟨a - (r : ℤ), by
            rw [hid, show 2 * (a - (r : ℤ)) - k = -(r : ℤ) by omega, hN]; ring⟩
      · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
    · rfl

/-- Specialization of Gauss's identity: $\psi(x) / E(x) = 1 / O(x)^2$. -/
theorem psi_mul_eulerEInv_eq : psiSeries * eulerEInv = oddEulerInv ^ 2 := by
  have hgauss : eulerE * psiSeries = eulerD ^ 2 := by
    rw [eulerE_def, psiSeries_def, eulerD_def, eulerE_def]
    exact pentagonalSeries_mul_ramanujanPsi (R := ℤ)
  calc psiSeries * eulerEInv
      = (eulerEInv * eulerE) * (psiSeries * eulerEInv) := by rw [eulerEInv_mul_eulerE, one_mul]
    _ = (oddEulerInv * eulerDInv) ^ 2 * eulerD ^ 2 := by
          rw [show (eulerEInv * eulerE) * (psiSeries * eulerEInv) =
              eulerEInv ^ 2 * (eulerE * psiSeries) by ring,
            eulerEInv_eq_oddEulerInv_mul_eulerDInv, hgauss]
    _ = oddEulerInv ^ 2 * (eulerDInv * eulerD) ^ 2 := by ring
    _ = oddEulerInv ^ 2 := by rw [eulerDInv_mul_eulerD, one_pow, mul_one]

/-- The tail product $R_{\mathrm{odd}}(x) = \prod_{k \ge 3, k \text{ odd}} (1 - x^k)^{-2}$
factoring out the size-$1$ factor from $O(x)^{-2}$. -/
noncomputable def oddEulerTailSq : SeriesZ :=
  eulerProd (fun k ↦ if Odd k ∧ 3 ≤ k then 2 else 0)

/-- Definitional formula for `oddEulerTailSq`. -/
lemma oddEulerTailSq_def :
    oddEulerTailSq = eulerProd (fun k ↦ if Odd k ∧ 3 ≤ k then 2 else 0) := by rfl

lemma isNonnegZ_oddEulerTailSq : IsNonnegZ oddEulerTailSq := by
  rw [oddEulerTailSq_def]; exact isNonnegZ_eulerProd _

lemma oddEulerInv_sq_eq :
    oddEulerInv ^ 2 = eulerFactorInv 1 ^ 2 * oddEulerTailSq := by
  rw [oddEulerInv_def, oddEulerTailSq_def, sq, ← eulerProd_add, ← eulerProd_single le_rfl 2,
    ← eulerProd_add]
  exact eulerProd_congr fun k _ ↦ by
    by_cases hk1 : k = 1
    · subst hk1; simp [odd_one]
    · by_cases hodd : Odd k
      · obtain ⟨m, hm⟩ := hodd
        simp [hk1, show Odd k from ⟨m, hm⟩, show 3 ≤ k by omega]
      · simp [hk1, hodd]

/-- Factorization of $S(u, q) S(u^{-1}, q) \mathcal{F}_{1, 0}(u, q)$ as a nonnegative series
times $R_{\mathrm{odd}}(q^2)$, used in Lemma `lem:compensation-differences`. -/
theorem mixed_thetaKernel_zero_factor :
    ∃ G : SeriesUQ, IsNonnegUQ G ∧
      thetaS * thetaSInv * thetaKernel 1 0 =
        G * liftZToUQ (expand 2 (NeZero.ne 2) oddEulerTailSq) := by
  let H : SeriesUQ :=
    (PowerSeries.C (T 1) * thetaSInv ^ 2 - X * thetaS ^ 2) *
      liftZToUQ (expand 2 (NeZero.ne 2) (eulerFactorInv 1 ^ 2))
  have hgeo : ∀ d : ℕ, (1 - (X : SeriesZ) ^ d) ^ 2 * eulerFactorInv 1 ^ 2 =
      (∑ i ∈ range d, (X : SeriesZ) ^ i) ^ 2 := fun d ↦ by
    rw [← mul_pow]
    congr 1
    simpa using one_sub_X_pow_mul_eulerFactorInv_dvd (d := 1) (m := d) le_rfl (one_dvd d)
  have hH_nn : IsNonnegUQ H := by
    rw [isNonnegUQ_iff_forall_coeffU]
    intro J
    have hnum := coeffU_thetaKernel_num 0 J
    simp only [mul_zero, zero_add, pow_one, pow_zero, sub_self, zero_mul, add_zero,
      mul_zero] at hnum
    rw [show coeffU J H =
        coeffU J (PowerSeries.C (T 1) * thetaSInv ^ 2 - X * thetaS ^ 2) *
          expand 2 (NeZero.ne 2) (eulerFactorInv 1 ^ 2) from coeffU_mul_liftZToUQ _ _ _, hnum]
    by_cases hJ : Even J <;> simp only [hJ, ↓reduceIte, mul_assoc, ← map_mul] <;>
      refine isNonnegZ_mul (isNonnegZ_X_pow _) (isNonnegZ_expand (NeZero.ne 2)
        (isNonnegZ_iff.mpr fun n ↦ ?_))
    · rw [coeff_theta1_sub_theta0_mul (eulerFactorInv 1 ^ 2) (M := n + 1) (by nlinarith)]
      refine isNonnegZ_iff.mp (isNonnegZ_sum _ fun m _ ↦ ?_) n
      rw [mul_assoc, hgeo (2 * m)]
      exact isNonnegZ_mul (isNonnegZ_X_pow _)
        (isNonnegZ_pow (isNonnegZ_sum _ fun _ _ ↦ isNonnegZ_X_pow _) 2)
    · rw [coeff_theta0_sub_X_mul_theta1_mul (eulerFactorInv 1 ^ 2) (M := n) (by nlinarith)]
      refine isNonnegZ_iff.mp (isNonnegZ_sum _ fun m _ ↦ ?_) n
      rw [mul_assoc, hgeo (2 * m + 1)]
      exact isNonnegZ_mul (isNonnegZ_X_pow _)
        (isNonnegZ_pow (isNonnegZ_sum _ fun _ _ ↦ isNonnegZ_X_pow _) 2)
  refine ⟨thetaT * H, isNonnegUQ_mul isNonnegUQ_thetaT hH_nn, ?_⟩
  dsimp only [H]
  have hfac : liftZToUQ (expand 2 (NeZero.ne 2) psiSeries) * eulerDInvUQ =
      liftZToUQ (expand 2 (NeZero.ne 2) (eulerFactorInv 1 ^ 2)) *
        liftZToUQ (expand 2 (NeZero.ne 2) oddEulerTailSq) := by
    rw [eulerDInvUQ_def, eulerDInv_def, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      psi_mul_eulerEInv_eq, oddEulerInv_sq_eq]
  rw [mixed_theta_addition, thetaKernel_def, mul_zero, zero_add, pow_one, pow_one]
  linear_combination (thetaT * (PowerSeries.C (T 1) * thetaSInv ^ 2 - X * thetaS ^ 2)) * hfac

private lemma isNonnegZ_one_sub_X_pow_mul_oddEulerInv (d : ℕ) :
    IsNonnegZ ((1 - X ^ d) * oddEulerInv) := by
  have hsplit : oddEulerInv =
      eulerFactorInv 1 * eulerProd (fun k ↦ if Odd k ∧ 3 ≤ k then 1 else 0) := by
    rw [oddEulerInv_def, ← pow_one (eulerFactorInv 1), ← eulerProd_single le_rfl 1,
      ← eulerProd_add]
    exact eulerProd_congr fun k _ ↦ by
      by_cases hk1 : k = 1
      · subst hk1; simp [odd_one]
      · by_cases hodd : Odd k
        · obtain ⟨m, hm⟩ := hodd; simp [hk1, show Odd k from ⟨m, hm⟩, show 3 ≤ k by omega]
        · simp [hk1, hodd]
  have hgeo : (1 - X ^ d) * eulerFactorInv 1 = ∑ i ∈ range d, (X : SeriesZ) ^ i := by
    simpa using one_sub_X_pow_mul_eulerFactorInv_dvd (d := 1) (m := d) le_rfl (one_dvd d)
  rw [hsplit, ← mul_assoc, hgeo]
  exact isNonnegZ_mul (isNonnegZ_sum _ fun _ _ ↦ isNonnegZ_X_pow _) (isNonnegZ_eulerProd _)

/-- Mixed theta kernel positivity: for every $t \in \mathbb{N}$, both
$S(u, q) S(u^{-1}, q) \mathcal{F}_{1, t}(u, q)$ and
$S(u, q) S(u^{-1}, q) \mathcal{F}_{1, t}(u^{-1}, q)$ have nonnegative coefficients. -/
theorem isNonnegUQ_mixed_thetaKernel (t : ℕ) :
    IsNonnegUQ (thetaS * thetaSInv * thetaKernel 1 t) ∧
      IsNonnegUQ (thetaS * thetaSInv * invertU (thetaKernel 1 t)) := by
  have hmain : IsNonnegUQ (thetaS * thetaSInv * thetaKernel 1 t) := by
    rw [show thetaS * thetaSInv * thetaKernel 1 t = thetaT *
        ((PowerSeries.C (T 1) * thetaSInv ^ 2 - X ^ (2 * t + 1) * thetaS ^ 2) *
          liftZToUQ (expand 2 (NeZero.ne 2) (oddEulerInv ^ 2))) by
      rw [mixed_theta_addition, thetaKernel_def, pow_one, eulerDInvUQ_def, eulerDInv_def,
        ← psi_mul_eulerEInv_eq, map_mul, map_mul]; ring]
    refine isNonnegUQ_mul isNonnegUQ_thetaT (isNonnegUQ_iff_forall_coeffU.mpr fun J ↦ ?_)
    rw [coeffU_mul_liftZToUQ, coeffU_thetaKernel_num]
    have hcorr : IsNonnegZ ((1 - X ^ t) * oddEulerInv ^ 2) := by
      rw [sq, ← mul_assoc]
      exact isNonnegZ_mul (isNonnegZ_one_sub_X_pow_mul_oddEulerInv t) isNonnegZ_oddEulerInv
    have hsq : ∀ d : ℕ, IsNonnegZ ((1 - X ^ d) ^ 2 * oddEulerInv ^ 2) := fun d ↦ by
      rw [← mul_pow]; exact isNonnegZ_pow (isNonnegZ_one_sub_X_pow_mul_oddEulerInv d) 2
    by_cases hJ : Even J <;> simp only [hJ, ↓reduceIte, mul_assoc, ← map_mul] <;>
      refine isNonnegZ_mul (isNonnegZ_X_pow _) (isNonnegZ_expand (NeZero.ne 2)
        (isNonnegZ_iff.mpr fun n ↦ ?_))
    · rw [show (theta1 - theta0 + (1 - X ^ t) * theta0) * oddEulerInv ^ 2 =
          (theta1 - theta0) * oddEulerInv ^ 2 + theta0 * ((1 - X ^ t) * oddEulerInv ^ 2) by ring,
        map_add, coeff_theta1_sub_theta0_mul (oddEulerInv ^ 2) (M := n + 1) (by nlinarith)]
      exact add_nonneg (isNonnegZ_iff.mp (isNonnegZ_sum _ fun m _ ↦ by
          rw [mul_assoc]; exact isNonnegZ_mul (isNonnegZ_X_pow _) (hsq (2 * m))) n)
        (isNonnegZ_iff.mp (isNonnegZ_mul isNonnegZ_theta0 hcorr) n)
    · rw [show (theta0 - X * theta1 + X * ((1 - X ^ t) * theta1)) * oddEulerInv ^ 2 =
          (theta0 - X * theta1) * oddEulerInv ^ 2 +
            X * theta1 * ((1 - X ^ t) * oddEulerInv ^ 2) by ring,
        map_add, coeff_theta0_sub_X_mul_theta1_mul (oddEulerInv ^ 2) (M := n) (by nlinarith)]
      exact add_nonneg (isNonnegZ_iff.mp (isNonnegZ_sum _ fun m _ ↦ by
          rw [mul_assoc]; exact isNonnegZ_mul (isNonnegZ_X_pow _) (hsq (2 * m + 1))) n)
        (isNonnegZ_iff.mp (isNonnegZ_mul (isNonnegZ_mul isNonnegZ_X isNonnegZ_theta1) hcorr) n)
  refine ⟨hmain, ?_⟩
  rw [show thetaS * thetaSInv * invertU (thetaKernel 1 t) =
      invertU (thetaS * thetaSInv * thetaKernel 1 t) by
    rw [map_mul, map_mul, thetaSInv_def, invertU_invertU]; ring]
  exact isNonnegUQ_invertU hmain

/-- Nonnegativity of $\mathsf{C} = (\Theta^{(4)} - q \Theta^{(2)}) / D(q)$. -/
theorem isNonnegUQ_kernelC : IsNonnegUQ kernelC := by
  rw [show kernelC = thetaSInv * (thetaS * thetaSInv * thetaKernel 1 0) by
    rw [kernelC_def, thetaK_def, thetaK_def, thetaU_def, thetaU_def, thetaKernel_def]
    simp only [show ((4 : ℕ) : ℤ) / 2 - 1 = 1 by decide,
      show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, T_zero, map_one, one_mul, pow_one,
      mul_zero, zero_add]; ring]
  exact isNonnegUQ_mul isNonnegUQ_thetaSInv (isNonnegUQ_mixed_thetaKernel 0).1

/-- Nonnegativity of $\mathsf{B} = (\Theta^{(2)} - q \Theta^{(4)}) / D(q)$. -/
theorem isNonnegUQ_kernelB : IsNonnegUQ kernelB := by
  have hinv : invertU (thetaKernel 1 0) =
      (PowerSeries.C (T (-1)) * thetaS ^ 2 - X * thetaSInv ^ 2) * eulerDInvUQ := by
    rw [thetaKernel_def, mul_zero, zero_add, pow_one, pow_one, map_mul, map_sub, map_mul, map_mul,
      map_pow, map_pow, invertU_X, eulerDInvUQ_def, invertU_liftZToUQ, thetaSInv_def,
      invertU_invertU, invertU_C_T]
  have hT : (PowerSeries.C (T 1) : SeriesUQ) * PowerSeries.C (T (-1)) = 1 := by
    rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
  rw [show kernelB = PowerSeries.C (T 1) * thetaSInv *
      (thetaS * thetaSInv * invertU (thetaKernel 1 0)) by
    rw [kernelB_def, thetaK_def, thetaK_def, thetaU_def, thetaU_def, hinv]
    simp only [show ((4 : ℕ) : ℤ) / 2 - 1 = 1 by decide,
      show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, show 5 - 2 = 3 by rfl, show 5 - 4 = 1 by rfl,
      pow_one, T_zero, map_one, one_mul]
    linear_combination -hT * thetaS ^ 3 * thetaSInv ^ 2 * eulerDInvUQ]
  exact isNonnegUQ_mul (isNonnegUQ_mul (isNonnegUQ_C (isNonnegLaurent_T 1)) isNonnegUQ_thetaSInv)
    (isNonnegUQ_mixed_thetaKernel 0).2

/-- Factorization of $\mathsf{B}$ and $\mathsf{C}$ as nonnegative series times
$R_{\mathrm{odd}}(q^2) = \prod_{k \ge 3, k \text{ odd}} (1 - q^{2k})^{-2}$
(used in Lemma `lem:compensation-differences`). -/
theorem kernelB_and_kernelC_factor_oddEulerTailSq :
    (∃ G : SeriesUQ, IsNonnegUQ G ∧
      kernelB = G * liftZToUQ (expand 2 (NeZero.ne 2) oddEulerTailSq)) ∧
    (∃ G : SeriesUQ, IsNonnegUQ G ∧
      kernelC = G * liftZToUQ (expand 2 (NeZero.ne 2) oddEulerTailSq)) := by
  obtain ⟨G0, hG0_nn, hG0_eq⟩ := mixed_thetaKernel_zero_factor
  have hC : kernelC = (thetaSInv * G0) * liftZToUQ (expand 2 (NeZero.ne 2) oddEulerTailSq) := by
    rw [show kernelC = thetaSInv * (thetaS * thetaSInv * thetaKernel 1 0) by
      rw [kernelC_def, thetaK_def, thetaK_def, thetaU_def, thetaU_def, thetaKernel_def]
      simp only [show ((4 : ℕ) : ℤ) / 2 - 1 = 1 by decide,
        show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, T_zero, map_one, one_mul, pow_one,
        mul_zero, zero_add]; ring, hG0_eq, mul_assoc]
  have hinv_eq : thetaS * thetaSInv * invertU (thetaKernel 1 0) =
      invertU G0 * liftZToUQ (expand 2 (NeZero.ne 2) oddEulerTailSq) := by
    have h := congrArg invertU hG0_eq
    rw [map_mul, map_mul, map_mul, thetaSInv_def, invertU_invertU, invertU_liftZToUQ] at h
    rw [thetaSInv_def, mul_comm thetaS (invertU thetaS)]
    exact h
  have hB : kernelB = (PowerSeries.C (T 1) * thetaSInv * invertU G0) *
      liftZToUQ (expand 2 (NeZero.ne 2) oddEulerTailSq) := by
    have hinv : invertU (thetaKernel 1 0) =
        (PowerSeries.C (T (-1)) * thetaS ^ 2 - X * thetaSInv ^ 2) * eulerDInvUQ := by
      rw [thetaKernel_def, mul_zero, zero_add, pow_one, pow_one, map_mul, map_sub, map_mul,
        map_mul, map_pow, map_pow, invertU_X, eulerDInvUQ_def, invertU_liftZToUQ, thetaSInv_def,
        invertU_invertU, invertU_C_T]
    have hT : (PowerSeries.C (T 1) : SeriesUQ) * PowerSeries.C (T (-1)) = 1 := by
      rw [← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]
    rw [show kernelB = PowerSeries.C (T 1) * thetaSInv *
        (thetaS * thetaSInv * invertU (thetaKernel 1 0)) by
      rw [kernelB_def, thetaK_def, thetaK_def, thetaU_def, thetaU_def, hinv]
      simp only [show ((4 : ℕ) : ℤ) / 2 - 1 = 1 by decide,
        show ((2 : ℕ) : ℤ) / 2 - 1 = 0 by decide, show 5 - 2 = 3 by rfl, show 5 - 4 = 1 by rfl,
        pow_one, T_zero, map_one, one_mul]
      linear_combination -hT * thetaS ^ 3 * thetaSInv ^ 2 * eulerDInvUQ, hinv_eq]
    ring
  exact ⟨⟨_, isNonnegUQ_mul (isNonnegUQ_mul (isNonnegUQ_C (isNonnegLaurent_T 1))
      isNonnegUQ_thetaSInv) (isNonnegUQ_invertU hG0_nn), hB⟩,
    ⟨_, isNonnegUQ_mul isNonnegUQ_thetaSInv hG0_nn, hC⟩⟩

end Papers.arxiv_2610_28186
