module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev ®, "A Lower Bound for
   Polynomial Calculus with Extension Rule", toc-v022a004, DOI:
   https://doi.org/10.4086/toc.2026.v022a004. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v022a004.Defs
public import Mathlib.NumberTheory.Primorial

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Chebyshev

/-!
# Integer Lower Bound for Extended Polynomial Calculus with Square Root

This module formalizes Section 3.1 (Theorem 3.2 and Claim 3.3) and Claim 4.13 of Yaroslav
Alekseev, *"A Lower Bound for Polynomial Calculus with Extension Rule"*, Theory of Computing,
Vol. 22, Article 4 (2026), `doi:10.4086/toc.2026.v022a004`.

## Main results

* `Papers.toc_v022a004.claim_3_3_dvd_prime`: in any `Ext-PC_ℤ^√` refutation of `BVP_n` ending
  with nonzero integer constant `M`, every prime `p < 2 ^ n` divides `M` (Claim 3.3).
* `Papers.toc_v022a004.primorial_bvp_bit_lower_bound`: via Chebyshev's lower bound on
  `θ(x) = log (primorial ⌊x⌋₊)`, any positive integer `M ≤ 2 ^ K` divisible by all primes
  `p < 2 ^ n` satisfies `K ≥ c * 2 ^ n` for an absolute constant `c > 0`.
* `Papers.toc_v022a004.theorem_3_2_extPCSqrt_int_lower_bound`: any `Ext-PC_ℤ^√` refutation of
  `BVP_n` requires bit size `Ω(2 ^ n)` (Theorem 3.2).
* `Papers.toc_v022a004.claim_4_13_dvd_prime`: in any `Ext-PC_ℤ` (square-root-free) derivation of
  `M * BVP_n` from `BVP_n ^ 2` and the Boolean axioms (`M ≠ 0`), every prime `p < 2 ^ n` divides
  `M` (Claim 4.13).
-/

public section

namespace Papers.toc_v022a004

open MvPolynomial

/-! ### Binary representation assignment -/

/-- Binary assignment `b : Fin n → ℤ` encoding `k : ℕ` in `{0, 1}^n` via its bits. -/
def binAssign (n k : ℕ) : Fin n → ℤ :=
  fun i => if k.testBit i.val then 1 else 0

theorem binAssign_sq_sub_self (n k : ℕ) (i : Fin n) :
    binAssign n k i ^ 2 - binAssign n k i = 0 := by
  unfold binAssign
  cases k.testBit i.val <;> norm_num

theorem eval_boolAxiom_binAssign (n k : ℕ) (i : Fin n) :
    eval (binAssign n k) (Cslib.Logic.PL.Algebraic.boolAxiom i : MvPolynomial (Fin n) ℤ) = 0 := by
  simp only [Cslib.Logic.PL.Algebraic.boolAxiom, map_sub, map_pow, eval_X]
  exact binAssign_sq_sub_self n k i

theorem sum_two_pow_mul_binAssign (n : ℕ) :
    ∀ k < 2 ^ n, ∑ i : Fin n, (2 : ℤ) ^ i.val * binAssign n k i = (k : ℤ) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    simp [hk0]
  | succ n ih =>
    intro k hk
    rw [Fin.sum_univ_succ]
    have hhalf : k / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
    have hbit0 : binAssign (n + 1) k 0 = ((k % 2 : ℕ) : ℤ) := by
      simp only [binAssign, Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
    have hshift :
        ∑ i : Fin n, (2 : ℤ) ^ (i.succ : ℕ) * binAssign (n + 1) k i.succ =
          2 * ∑ i : Fin n, (2 : ℤ) ^ i.val * binAssign n (k / 2) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htb : k.testBit (i.val + 1) = (k / 2).testBit i.val := by
        rw [Nat.testBit_succ]
      simp only [Fin.val_succ, binAssign, htb, pow_succ']
      ring
    rw [hshift, ih (k / 2) hhalf, Fin.val_zero, pow_zero, one_mul, hbit0]
    have hdiv : k % 2 + 2 * (k / 2) = k := Nat.mod_add_div k 2
    exact_mod_cast hdiv

theorem eval_bvpPoly_binAssign {n k : ℕ} (hk : k < 2 ^ n) :
    eval (binAssign n k) (bvpPoly n ℤ) = (k + 1 : ℤ) := by
  rw [eval_bvpPoly, sum_two_pow_mul_binAssign n k hk]
  ring

/-! ### Claim 3.3: Divisibility by all primes `< 2 ^ n` -/

/-- **Claim 3.3.** In any `Ext-PC_ℤ^√` refutation of `BVP_n` whose final line is a nonzero
integer constant `C M`, every prime `p < 2 ^ n` divides `M`. -/
theorem claim_3_3_dvd_prime {n m : ℕ} {ext : ExtSystem n m ℤ}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) ℤ)}
    (hderiv : IsExtPCDerivation true (bvpSystem n ℤ) ext ls)
    {M : ℤ} (hmem : C M ∈ ls) {p : ℕ} (hp : p.Prime) (hlt : p < 2 ^ n) :
    (p : ℤ) ∣ M := by
  have hk : p - 1 < 2 ^ n := by omega
  have hkp : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by
    have := hp.one_le
    omega
  let x : Fin n ⊕ Fin m → ℤ := evalExt ext (binAssign n (p - 1))
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hall : ∀ f ∈ ls, (p : ℤ) ∣ eval x f := by
    clear hmem
    rw [isExtPCDerivation_iff] at hderiv
    induction hderiv with
    | nil => simp
    | mem _ hax ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      rcases List.mem_append.mp hax with hax | hax
      · rcases mem_liftOrig.mp hax with ⟨g, hg, rfl⟩
        have hcomp : eval x (rename Sum.inl g) = eval (binAssign n (p - 1)) g := by
          simp [x, eval_rename, Function.comp_def]
        rw [hcomp]
        rcases mem_bvpSystem_iff.mp hg with rfl | ⟨i, rfl⟩
        · rw [eval_bvpPoly_binAssign hk, hkp]
        · rw [eval_boolAxiom_binAssign]
          exact dvd_zero _
      · rcases mem_extAxioms.mp hax with ⟨j, rfl⟩
        rw [evalExt_extAxiom]
        exact dvd_zero _
    | linear a b _ hp1 hp2 ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      simp only [map_add, map_mul, eval_C]
      exact dvd_add (dvd_mul_of_dvd_right (ih _ hp1) _) (dvd_mul_of_dvd_right (ih _ hp2) _)
    | mulVar v _ hp1 ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      simp only [map_mul, eval_X]
      exact dvd_mul_of_dvd_right (ih _ hp1) _
    | @sqrt _ _ q _ hp1 hsq _ ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      have hdvd : (p : ℤ) ∣ (eval x q) ^ 2 := by
        rw [← map_pow, hsq]
        exact ih _ hp1
      exact hpZ.dvd_of_dvd_pow hdvd
  simpa using hall (C M) hmem

/-- Natural-number version of Claim 3.3: every prime `p < 2 ^ n` divides `M.natAbs`. -/
theorem claim_3_3_dvd_natAbs {n m : ℕ} {ext : ExtSystem n m ℤ}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) ℤ)}
    (hderiv : IsExtPCDerivation true (bvpSystem n ℤ) ext ls)
    {M : ℤ} (hmem : C M ∈ ls) {p : ℕ} (hp : p.Prime) (hlt : p < 2 ^ n) :
    p ∣ M.natAbs :=
  Int.natCast_dvd.mp (claim_3_3_dvd_prime hderiv hmem hp hlt)

/-! ### Primorial divisibility and Chebyshev lower bound -/

/-- If every prime `p ≤ N` divides `m`, then `primorial N` divides `m`. -/
theorem primorial_dvd_of_forall_prime_dvd {N m : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≤ N → p ∣ m) : primorial N ∣ m := by
  unfold primorial
  refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) ?_
  intro p hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  exact h p hp.2 (Nat.lt_succ_iff.mp hp.1)

/-- Chebyshev's lower bound on `primorial (2 ^ n - 1)`: there exists `n₀` such that for every
`n ≥ n₀` and every positive `M ≤ 2 ^ K` divisible by all primes `< 2 ^ n`, we have
`(2 : ℝ) ^ n / 2 ≤ K`. -/
theorem exists_threshold_primorial_log_bound :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (M K : ℕ), 0 < M → primorial (2 ^ n - 1) ∣ M → M ≤ 2 ^ K →
      (2 : ℝ) ^ n / 2 ≤ (K : ℝ) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let Cpos : ℝ := max C 1
  have hCpos : 0 < Cpos := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 * Cpos / Real.log 2)
  refine ⟨max 4 (2 * k₀), fun n hn M K hMpos hdvd hMK => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnk : 2 * k₀ ≤ n := le_trans (le_max_right _ _) hn
  have h2n_ge : 8 ≤ 2 ^ n := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  let N : ℕ := 2 ^ n - 1
  have hN7 : 7 ≤ N := by omega
  have hpsi : (N : ℝ) * Real.log 2 ≤ Chebyshev.psi N := Chebyshev.psi_ge_of_seven_le hN7
  have hdiff : Chebyshev.psi N - Chebyshev.theta N ≤ C * Real.sqrt N := hC N
  have htheta_eq : Chebyshev.theta N = Real.log (primorial N) := by
    simpa [Nat.floor_natCast] using Chebyshev.theta_eq_log_primorial (N : ℝ)
  have hprim_le_M : (primorial N : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hMpos hdvd
  have hM_le_pow : (M : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hMK
  have hlog_le : Real.log (primorial N) ≤ (K : ℝ) * Real.log 2 := by
    calc Real.log (primorial N)
        ≤ Real.log (M : ℝ) := Real.log_le_log (by exact_mod_cast primorial_pos N) hprim_le_M
      _ ≤ Real.log ((2 : ℝ) ^ K) := Real.log_le_log (by exact_mod_cast hMpos) hM_le_pow
      _ = (K : ℝ) * Real.log 2 := Real.log_pow 2 K
  have hN_real : (N : ℝ) = (2 : ℝ) ^ n - 1 := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp [N, Nat.cast_sub h1]
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ (n / 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq1 : (Real.sqrt (N : ℝ) * (2 : ℝ) ^ (n / 2)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ n := by rw [hN_real]; linarith
      have hpow_le : (2 : ℝ) ^ (n / 2 * 2) ≤ (2 : ℝ) ^ n := by
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (N : ℝ) * (2 : ℝ) ^ (n / 2 * 2)
          ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n := by gcongr
        _ = ((2 : ℝ) ^ n) ^ 2 := (sq _).symm
    exact le_of_sq_le_sq hsq1 (by positivity)
  have hpow_half : 4 * Cpos / Real.log 2 < (2 : ℝ) ^ (n / 2) := by
    have hk_le : k₀ ≤ n / 2 := by omega
    have hlt1 : (k₀ : ℝ) < (2 : ℝ) ^ k₀ := by
      exact_mod_cast Nat.lt_two_pow_self (n := k₀)
    have hpow_mono : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (n / 2) :=
      pow_le_pow_right₀ (by norm_num) hk_le
    linarith
  have hCsqrt : C * Real.sqrt (N : ℝ) ≤ (Real.log 2 / 4) * (2 : ℝ) ^ n := by
    have h1 : C * Real.sqrt (N : ℝ) ≤ Cpos * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.sqrt_nonneg _)
    have h2 : Cpos * ((2 : ℝ) ^ n / (2 : ℝ) ^ (n / 2)) ≤ (Real.log 2 / 4) * (2 : ℝ) ^ n := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h3 : 4 * Cpos < Real.log 2 * (2 : ℝ) ^ (n / 2) := by
        have htmp := (div_lt_iff₀ hlog2).mp hpow_half
        linarith
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hsqrt_le hCpos.le).trans h2)
  have hone_le : Real.log 2 ≤ (Real.log 2 / 4) * (2 : ℝ) ^ n := by
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (by omega : 4 ≤ 2 ^ n)
    nlinarith
  have hpsi' : ((2 : ℝ) ^ n - 1) * Real.log 2 ≤ Chebyshev.psi N := by
    rwa [← hN_real]
  have hfinal : ((2 : ℝ) ^ n / 2) * Real.log 2 ≤ (K : ℝ) * Real.log 2 := by
    linarith
  exact (mul_le_mul_iff_left₀ hlog2).mp hfinal

/-- Global form of the primorial exponent lower bound valid for all `n : ℕ` (assuming `1 ≤ K`). -/
theorem primorial_bvp_bit_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n M K : ℕ), 0 < M → 1 ≤ K →
      primorial (2 ^ n - 1) ∣ M → M ≤ 2 ^ K → c * (2 : ℝ) ^ n ≤ (K : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := exists_threshold_primorial_log_bound
  refine ⟨min (1 / 2) (1 / (2 : ℝ) ^ n₀), by positivity, fun n M K hMpos hK1 hdvd hMK => ?_⟩
  by_cases hn : n₀ ≤ n
  · have h1 := hn₀ n hn M K hMpos hdvd hMK
    have hmin : min (1 / 2 : ℝ) (1 / (2 : ℝ) ^ n₀) ≤ 1 / 2 := min_le_left _ _
    have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  · have hlt : n ≤ n₀ := by omega
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n₀ := pow_le_pow_right₀ (by norm_num) hlt
    have hmin : min (1 / 2 : ℝ) (1 / (2 : ℝ) ^ n₀) ≤ 1 / (2 : ℝ) ^ n₀ := min_le_right _ _
    have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    calc min (1 / 2 : ℝ) (1 / (2 : ℝ) ^ n₀) * (2 : ℝ) ^ n
        ≤ (1 / (2 : ℝ) ^ n₀) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hmin (by positivity)
      _ ≤ (1 / (2 : ℝ) ^ n₀) * (2 : ℝ) ^ n₀ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 1 := by field_simp
      _ ≤ (K : ℝ) := hK_real

/-! ### Theorem 3.2: Exponential lower bound for `Ext-PC_ℤ^√` refutations of `BVP_n` -/

/-- **Theorem 3.2.** In any `Ext-PC_ℤ^√` refutation of `BVP_n`, the final nonzero integer
constant is divisible by every prime `< 2 ^ n`, and consequently any `Ext-PC_ℤ^√` refutation of
`BVP_n` requires bit size `Ω(2 ^ n)`. -/
theorem theorem_3_2_extPCSqrt_int_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ) (ext : ExtSystem n m ℤ)
      (ls : List (MvPolynomial (Fin n ⊕ Fin m) ℤ)),
      IsExtPCRefutation true (bvpSystem n ℤ) ext ls →
      c * (2 : ℝ) ^ n ≤ (intProofSize ls : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := primorial_bvp_bit_lower_bound
  refine ⟨c, hc, fun n m ext ls href => ?_⟩
  rcases isExtPCRefutation_iff.mp href with ⟨hderiv, M, hM, hhead⟩
  have hmem : C M ∈ ls := List.mem_of_head? hhead
  have hMpos : 0 < M.natAbs := Int.natAbs_pos.mpr hM
  have hdvd : primorial (2 ^ n - 1) ∣ M.natAbs := by
    refine primorial_dvd_of_forall_prime_dvd fun p hp hle => ?_
    have hlt : p < 2 ^ n := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    exact claim_3_3_dvd_natAbs hderiv hmem hp hlt
  have hS1 : 1 ≤ intProofSize ls :=
    (one_le_intPolySize (C M)).trans (intPolySize_le_intProofSize hmem)
  have hM_le : M.natAbs ≤ 2 ^ intProofSize ls := by
    have h1 : M.natAbs ≤ 2 ^ (intBinSize M - 1) :=
      (Nat.le_succ _).trans (natAbs_add_one_le_two_pow_intBinSize M)
    have h2 : intBinSize M - 1 ≤ intProofSize ls := by
      have := intPolySize_le_intProofSize hmem
      rw [intPolySize_C] at this
      omega
    exact h1.trans (Nat.pow_le_pow_right (by decide) h2)
  exact hbound n M.natAbs (intProofSize ls) hMpos hS1 hdvd hM_le

/-! ### Claim 4.13: Divisibility for square-root-free `Ext-PC_ℤ` derivations from `BVP_n ^ 2` -/

/-- The polynomial system `{(1 + ∑ 2^i x_i)^2 = 0, x_0^2 - x_0 = 0, ..., x_{n-1}^2 - x_{n-1} = 0}`
used in Theorem 4.12 and Claim 4.13. -/
noncomputable def bvpSqSystem (n : ℕ) (R : Type*) [CommRing R] : List (MvPolynomial (Fin n) R) :=
  (bvpPoly n R) ^ 2 :: Cslib.Logic.PL.Algebraic.boolAxioms (Fin n) R

theorem bvpSqSystem_eq (n : ℕ) (R : Type*) [CommRing R] :
    bvpSqSystem n R = (bvpPoly n R) ^ 2 :: Cslib.Logic.PL.Algebraic.boolAxioms (Fin n) R := by rfl

theorem bvpSqSystem_map_intCast (n : ℕ) :
    (bvpSqSystem n ℤ).map (MvPolynomial.map (Int.castRingHom ℚ)) = bvpSqSystem n ℚ := by
  simp only [bvpSqSystem, List.map_cons, map_pow, bvpPoly_map_intCast]
  congr 1
  simp only [Cslib.Logic.PL.Algebraic.boolAxioms, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp [Cslib.Logic.PL.Algebraic.boolAxiom]

/-- **Claim 4.13.** In any `Ext-PC_ℤ` (square-root-free) derivation of `M * BVP_n` (`M ≠ 0`) from
`BVP_n ^ 2` and the Boolean axioms, every integer `1 ≤ k + 1 ≤ 2 ^ n` (and in particular every
prime `p < 2 ^ n`) divides `M`. -/
theorem claim_4_13_dvd_range {n m : ℕ} {ext : ExtSystem n m ℤ}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) ℤ)}
    (hderiv : IsExtPCDerivation false (bvpSqSystem n ℤ) ext ls)
    {M : ℤ} (hmem : C M * rename Sum.inl (bvpPoly n ℤ) ∈ ls)
    {k : ℕ} (hk : k < 2 ^ n) :
    ((k + 1 : ℕ) : ℤ) ∣ M := by
  let x : Fin n ⊕ Fin m → ℤ := evalExt ext (binAssign n k)
  let d : ℤ := ((k + 1 : ℕ) : ℤ)
  have hd_ne : d ≠ 0 := by positivity
  have hall : ∀ f ∈ ls, d ^ 2 ∣ eval x f := by
    clear hmem
    rw [isExtPCDerivation_iff] at hderiv
    induction hderiv with
    | nil => simp
    | mem _ hax ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      rcases List.mem_append.mp hax with hax | hax
      · rcases mem_liftOrig.mp hax with ⟨g, hg, rfl⟩
        have hcomp : eval x (rename Sum.inl g) = eval (binAssign n k) g := by
          simp [x, eval_rename, Function.comp_def]
        rw [hcomp]
        rcases List.mem_cons.mp hg with rfl | hbool
        · rw [map_pow, eval_bvpPoly_binAssign hk]
          exact dvd_refl _
        · rcases Cslib.Logic.PL.Algebraic.mem_boolAxioms.mp hbool with ⟨i, rfl⟩
          rw [eval_boolAxiom_binAssign]
          exact dvd_zero _
      · rcases mem_extAxioms.mp hax with ⟨j, rfl⟩
        rw [evalExt_extAxiom]
        exact dvd_zero _
    | linear a b _ hp1 hp2 ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      simp only [map_add, map_mul, eval_C]
      exact dvd_add (dvd_mul_of_dvd_right (ih _ hp1) _) (dvd_mul_of_dvd_right (ih _ hp2) _)
    | mulVar v _ hp1 ih =>
      refine List.forall_mem_cons.mpr ⟨?_, ih⟩
      simp only [map_mul, eval_X]
      exact dvd_mul_of_dvd_right (ih _ hp1) _
    | sqrt _ _ _ hw => simp at hw
  have htarget := hall _ hmem
  have heval : eval x (C M * rename Sum.inl (bvpPoly n ℤ)) = M * d := by
    simp only [map_mul, eval_C, eval_rename, x, Function.comp_def, evalExt_inl]
    rw [eval_bvpPoly_binAssign hk]
    simp [d]
  rw [heval, sq] at htarget
  rcases htarget with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hcancel : (M - d * q) * d = 0 := by linarith
  rcases mul_eq_zero.mp hcancel with h0 | h0
  · linarith
  · exact absurd h0 hd_ne

/-- Prime divisibility form of Claim 4.13. -/
theorem claim_4_13_dvd_prime {n m : ℕ} {ext : ExtSystem n m ℤ}
    {ls : List (MvPolynomial (Fin n ⊕ Fin m) ℤ)}
    (hderiv : IsExtPCDerivation false (bvpSqSystem n ℤ) ext ls)
    {M : ℤ} (hmem : C M * rename Sum.inl (bvpPoly n ℤ) ∈ ls)
    {p : ℕ} (hp : p.Prime) (hlt : p < 2 ^ n) :
    (p : ℤ) ∣ M := by
  have hk : p - 1 < 2 ^ n := by omega
  have h := claim_4_13_dvd_range hderiv hmem hk
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  simpa [hp1] using h

end Papers.toc_v022a004
