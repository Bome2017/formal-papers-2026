module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung
   Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran, "Cyclotomic factors of rational necklace
   functions", arXiv:2606.02324 (v1), https://arxiv.org/abs/2606.02324. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.GroupTheory.FreeGroup.WittFormula
public import Papers.arxiv_2606_02324.Defs

import PaperLib.NumberTheory.Cyclotomic.Evaluation

/-!
# Classical Necklace Polynomials, Fekete Rational Functions, and Multiplicative Necklace Functions

This module connects the generalized necklace rational function framework of `arXiv:2606.02324v1`
to three motivating families from Section 1 and Section 2.1:

1. **Classical necklace polynomials**: `classicalNecklacePoly`
   $M_n^{\mathrm{cl}}(x) = \frac{1}{n} \sum_{d \mid n} \mu(d) x^{n / d} \in \mathbb{Q}[X]$, its
   evaluation bridge to `FreeGroup.wittRat` and `FreeGroup.wittNecklace`, and its identification
   with `posMahlerPolyAction (posPhi n) X` and `necklaceRatFunc n RatFunc.X` (up to $\mu(n)\,n$
   for squarefree $n$).
2. **Principal-character Fekete polynomials and modified Fekete rational functions**: `feketePoly`
   $F_n(x) = \sum_{0 \le a \le n-1,\,\gcd(a,n)=1} x^a$ and `modifiedFekete`
   $\tilde{F}_n(x) = F_n(x)/(1 - x^n)$, proving $\tilde{F}_n = M_n(x/(1-x))$ for all $n > 1$, the
   dual divisor form for squarefree $n > 1$, and the anti-inversion symmetry
   $f_0(x) + f_0(1/x) = -1$ of $f_0(x) = x / (1 - x)$.
3. **Multiplicative Mahler action and multiplicative necklace rational functions** (Remark 2.2):
   `mahlerMulAction` ($\alpha * f = \prod_m f(x^m)^{a_m}$) and `mulNecklaceRatFunc`
   ($P_n(f) = \psi_n * f$), module laws on $\mathbb{Q}(x)^\times$, the cyclotomic identities
   $\Phi_n = \varphi_n * (x - 1)$ for all $n \in \mathbb{N}$ and $\Phi_n = [P_n(x - 1)]^{\mu(n)}$
   for squarefree $n$, and the sharpness counterexample at $n = 4$.

## Main declarations

- `Papers.«arxiv-2606.02324».classicalNecklacePoly`,
  `Papers.«arxiv-2606.02324».classicalNecklacePoly_eval_natCast`,
  `Papers.«arxiv-2606.02324».posMahlerPolyAction_posPhi_X_map_rat`,
  `Papers.«arxiv-2606.02324».necklaceRatFunc_X_of_squarefree`
- `Papers.«arxiv-2606.02324».feketePoly`, `Papers.«arxiv-2606.02324».modifiedFekete`,
  `Papers.«arxiv-2606.02324».modifiedFekete_eq_sum_divisors`,
  `Papers.«arxiv-2606.02324».modifiedFekete_eq_necklaceRatFunc`,
  `Papers.«arxiv-2606.02324».modifiedFekete_eq_moebius_smul_sum_div_of_squarefree`,
  `Papers.«arxiv-2606.02324».feketeSeed_add_inv`
- `Papers.«arxiv-2606.02324».mahlerMulAction`, `Papers.«arxiv-2606.02324».mulNecklaceRatFunc`,
  `Papers.«arxiv-2606.02324».mahlerMulAction_add`,
  `Papers.«arxiv-2606.02324».mahlerMulAction_mul`,
  `Papers.«arxiv-2606.02324».algebraMap_cyclotomic_eq_mahlerMulAction_mahlerPhi`,
  `Papers.«arxiv-2606.02324».algebraMap_cyclotomic_eq_mulNecklaceRatFunc_zpow_moebius`,
  `Papers.«arxiv-2606.02324».mulNecklaceRatFunc_four_zpow_moebius_ne_cyclotomic`

## Source correspondence

- `REU2025_arxiv.tex` (`arXiv:2606.02324v1`):
  - Section 1 (lines 234–236, 253) & Section 2.1 (lines 321–329): `classicalNecklacePoly`,
    `classicalNecklacePoly_eval_natCast`, `posMahlerPolyAction_posPhi_X`,
    `posMahlerPolyAction_posPhi_X_map_rat`, `necklaceRatFunc_X_of_squarefree`.
  - Section 1 (lines 242–254, 263): `feketePoly`, `modifiedFekete`,
    `modifiedFekete_eq_sum_divisors`, `modifiedFekete_eq_necklaceRatFunc`,
    `modifiedFekete_eq_moebius_smul_sum_div_of_squarefree`, `modifiedFekete_one_ne_necklaceRatFunc`,
    `feketeSeed_add_inv`.
  - Section 2.1, Remark 2.2 (lines 332–336): `mahlerMulAction`, `mulNecklaceRatFunc`,
    `mahlerMulAction_zero`, `mahlerMulAction_one`, `mahlerMulAction_add`, `mahlerMulAction_mul`,
    `algebraMap_cyclotomic_eq_mahlerMulAction_mahlerPhi`,
    `algebraMap_cyclotomic_eq_mulNecklaceRatFunc_zpow_moebius`,
    `mulNecklaceRatFunc_four_zpow_moebius_ne_cyclotomic`.
-/

public section

namespace Papers.arxiv_2606_02324

open Polynomial
open scoped ArithmeticFunction.Moebius nonZeroDivisors

private lemma divisor_pos' {n d : ℕ} (hd : d ∈ n.divisors) : 0 < d := by
  rw [Nat.mem_divisors] at hd
  exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd.2 hd.1)

private lemma div_divisor_pos' {n d : ℕ} (hd : d ∈ n.divisors) : 0 < n / d := by
  have hd_pos : 0 < d := divisor_pos' hd
  rw [Nat.mem_divisors] at hd
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1) hd_pos

private lemma end_finset_sum_apply' {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : Finset ι) (L : ι → Module.End R M) (x : M) :
    (∑ i ∈ s, L i) x = ∑ i ∈ s, L i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-! ### Classical Necklace Polynomials -/

/-- The classical $n$-th necklace polynomial
$M_n^{\mathrm{cl}}(x) = \frac{1}{n} \sum_{d \mid n} \mu(d)\,x^{n / d} \in \mathbb{Q}[X]$. -/
noncomputable def classicalNecklacePoly (n : ℕ) : ℚ[X] :=
  (1 / (n : ℚ)) • ∑ d ∈ n.divisors, (μ d : ℚ) • X ^ (n / d)

theorem classicalNecklacePoly_def (n : ℕ) :
    classicalNecklacePoly n = (1 / (n : ℚ)) • ∑ d ∈ n.divisors, (μ d : ℚ) • X ^ (n / d) := by
  rfl

@[simp, grind =]
theorem classicalNecklacePoly_zero : classicalNecklacePoly 0 = 0 := by
  simp [classicalNecklacePoly]

@[simp, grind =]
theorem classicalNecklacePoly_one : classicalNecklacePoly 1 = X := by
  simp [classicalNecklacePoly]

/-- Evaluation of `classicalNecklacePoly n` at a natural number $q$ agrees with Witt's rational
necklace formula `FreeGroup.wittRat q n`. -/
theorem classicalNecklacePoly_eval_natCast (n q : ℕ) :
    (classicalNecklacePoly n).eval (q : ℚ) = FreeGroup.wittRat q n := by
  rw [classicalNecklacePoly_def, FreeGroup.wittRat_def, Polynomial.eval_smul, smul_eq_mul,
    ← Polynomial.coe_evalRingHom, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_pow,
    Polynomial.eval_X]

/-- Evaluation of `classicalNecklacePoly n` at a natural number $q$ agrees with the cast of Witt's
combinatorial necklace count `FreeGroup.wittNecklace q n`. -/
theorem classicalNecklacePoly_eval_natCast_eq_wittNecklace (n q : ℕ) :
    (classicalNecklacePoly n).eval (q : ℚ) = (FreeGroup.wittNecklace q n : ℚ) := by
  rw [classicalNecklacePoly_eval_natCast, FreeGroup.cast_wittNecklace_eq_wittRat]

/-- Action of $\varphi_n$ on $X$ in $\mathbb{Z}[X]$:
$\varphi_n X = \sum_{d \mid n} \mu(d)\,X^{n / d}$. -/
theorem posMahlerPolyAction_posPhi_X (n : ℕ) :
    posMahlerPolyAction (posPhi n) X = ∑ d ∈ n.divisors, μ d • (X : ℤ[X]) ^ (n / d) := by
  rw [posPhi_def, map_sum, end_finset_sum_apply']
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [dite_eq_left (div_divisor_pos' hd), posMahlerPolyAction_single, Polynomial.X_comp, coe_mkPNat]

/-- Rational cast of $\varphi_n X$ recovers $n \cdot M_n^{\mathrm{cl}}(X)$ for every $n > 0$. -/
theorem posMahlerPolyAction_posPhi_X_map_rat {n : ℕ} (hn : 0 < n) :
    (posMahlerPolyAction (posPhi n) X).map (Int.castRingHom ℚ) =
      (n : ℚ) • classicalNecklacePoly n := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [posMahlerPolyAction_posPhi_X, classicalNecklacePoly_def, smul_smul,
    mul_one_div_cancel hn0, one_smul, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  change Polynomial.mapRingHom (Int.castRingHom ℚ) (μ d • (X : ℤ[X]) ^ (n / d)) =
    (μ d : ℚ) • (X : ℚ[X]) ^ (n / d)
  rw [map_zsmul, Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X,
    ← Int.cast_smul_eq_zsmul ℚ]

/-- On a squarefree integer $n$, the normalized necklace rational function $M_n(X) = \psi_n X$
recovers the classical necklace polynomial up to the nonzero scalar $\mu(n)\,n$. -/
theorem necklaceRatFunc_X_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    necklaceRatFunc n RatFunc.X =
      (μ n : ℚ) * (n : ℚ) * algebraMap ℚ[X] (RatFunc ℚ) (classicalNecklacePoly n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  have hX : (RatFunc.X : RatFunc ℚ) =
      algebraMap ℚ[X] (RatFunc ℚ) ((X : ℤ[X]).map (Int.castRingHom ℚ)) := by
    simp
  rw [necklaceRatFunc_def, mahlerPsi_eq_moebius_smul_mahlerPhi_of_squarefree hsq, map_zsmul,
    LinearMap.smul_apply, mahlerPhi_def, hX, mahlerAction_posToMahler_intCast_poly,
    posMahlerPolyAction_posPhi_X_map_rat hn, Polynomial.smul_eq_C_mul, map_mul,
    RatFunc.algebraMap_C, zsmul_eq_mul, ← mul_assoc]
  congr 1
  simp

/-! ### Principal-Character Fekete Polynomials and Modified Fekete Rational Functions -/

/-- The $n$-th principal-character Fekete polynomial
$F_n(x) = \sum_{0 \le a \le n-1,\,\gcd(a, n) = 1} x^a \in \mathbb{Q}[X]$. -/
noncomputable def feketePoly (n : ℕ) : ℚ[X] :=
  ∑ a ∈ (Finset.range n).filter (fun a ↦ Nat.Coprime a n), X ^ a

theorem feketePoly_def (n : ℕ) :
    feketePoly n = ∑ a ∈ (Finset.range n).filter (fun a ↦ Nat.Coprime a n), X ^ a := by rfl

@[simp, grind =]
theorem feketePoly_zero : feketePoly 0 = 0 := by simp [feketePoly]

@[simp, grind =]
theorem feketePoly_one : feketePoly 1 = 1 := by simp [feketePoly]

/-- The modified Fekete rational function
$\tilde{F}_n(x) = F_n(x) / (1 - x^n) \in \mathbb{Q}(X)$. -/
noncomputable def modifiedFekete (n : ℕ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (feketePoly n) / (1 - RatFunc.X ^ n)

theorem modifiedFekete_def (n : ℕ) :
    modifiedFekete n = algebraMap ℚ[X] (RatFunc ℚ) (feketePoly n) / (1 - RatFunc.X ^ n) := by
  rfl

private lemma one_sub_X_pow_poly_ne_zero {k : ℕ} (hk : 0 < k) :
    (1 - (X : ℚ[X]) ^ k) ≠ 0 := by
  intro h
  have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff k) h
  simp [Polynomial.coeff_one, hk.ne'] at hcoeff

private lemma one_sub_ratFunc_X_pow_ne_zero {k : ℕ} (hk : 0 < k) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ k) ≠ 0 := by
  have hEq : (1 - (RatFunc.X : RatFunc ℚ) ^ k) =
      algebraMap ℚ[X] (RatFunc ℚ) (1 - (X : ℚ[X]) ^ k) := by simp
  rw [hEq]
  exact RatFunc.algebraMap_ne_zero (one_sub_X_pow_poly_ne_zero hk)

private lemma sum_moebius_divisors_eq_ite {g : ℕ} (hg : 0 < g) :
    ∑ d ∈ g.divisors, μ d = if g = 1 then 1 else 0 := by
  by_cases hg1 : g = 1
  · subst hg1; simp
  · rw [ite_eq_right hg1]
    have h1g : 1 < g := by omega
    have haug := posAugmentation_posPsi_of_one_lt h1g
    rw [posPsi_def, map_sum] at haug
    rw [← haug]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [dite_eq_left (divisor_pos' hd), posAugmentation_single]

private lemma one_sub_X_pow_mul_geom_div {n d : ℕ} (hd : d ∈ n.divisors) :
    (1 - (X : ℚ[X]) ^ d) * (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ d ∣ a), X ^ a) =
      (X : ℚ[X]) ^ d * (1 - (X : ℚ[X]) ^ n) := by
  have hd_pos : 0 < d := divisor_pos' hd
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hsum_eq :
      ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ d ∣ a), (X : ℚ[X]) ^ a =
        (X : ℚ[X]) ^ d * ∑ j ∈ Finset.range (n / d), ((X : ℚ[X]) ^ d) ^ j := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun j _ ↦ (j + 1) * d) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_left d (j + 1)⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (Nat.succ_ne_zero j) hd_pos.ne')
      · calc (j + 1) * d ≤ (n / d) * d := Nat.mul_le_mul_right d hj
          _ = n := Nat.div_mul_cancel hdvd
    · intro j₁ _ j₂ _ hEq
      have := Nat.eq_of_mul_eq_mul_right hd_pos hEq
      omega
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rcases ha.2 with ⟨k, rfl⟩
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0; simp at ha
      have hk_le : k ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact ha.1.2)
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel hk_pos, mul_comm]
    · intro j _
      rw [← pow_mul, ← pow_add, Nat.add_mul, one_mul, mul_comm d j, add_comm]
  rw [hsum_eq, ← mul_assoc, mul_comm (1 - (X : ℚ[X]) ^ d) ((X : ℚ[X]) ^ d), mul_assoc]
  congr 1
  have hgeom := geom_sum_mul ((X : ℚ[X]) ^ d) (n / d)
  rw [← pow_mul, Nat.mul_div_cancel' hdvd] at hgeom
  linear_combination -hgeom

private lemma sum_moebius_divisors_filter_Icc {n : ℕ} (hn : 1 < n) :
    ∑ d ∈ n.divisors, μ d • (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ d ∣ a), (X : ℚ[X]) ^ a) =
      feketePoly n := by
  have hn0 : n ≠ 0 := by omega
  have hswap :
      ∑ d ∈ n.divisors, μ d • (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ d ∣ a), (X : ℚ[X]) ^ a) =
        ∑ a ∈ Finset.Icc 1 n, (∑ d ∈ n.divisors.filter (fun d ↦ d ∣ a), μ d) • (X : ℚ[X]) ^ a := by
    calc ∑ d ∈ n.divisors,
            μ d • (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ d ∣ a), (X : ℚ[X]) ^ a)
        = ∑ d ∈ n.divisors, ∑ a ∈ Finset.Icc 1 n, if d ∣ a then μ d • (X : ℚ[X]) ^ a else 0 := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.smul_sum, Finset.sum_filter]
      _ = ∑ a ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors,
            if d ∣ a then μ d • (X : ℚ[X]) ^ a else 0 := Finset.sum_comm
      _ = ∑ a ∈ Finset.Icc 1 n,
            (∑ d ∈ n.divisors.filter (fun d ↦ d ∣ a), μ d) • (X : ℚ[X]) ^ a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_smul, Finset.sum_filter]
  rw [hswap]
  have hfilt : ∀ a ∈ Finset.Icc 1 n,
      n.divisors.filter (fun d ↦ d ∣ a) = (Nat.gcd a n).divisors := by
    intro a _
    have hgcd0 : Nat.gcd a n ≠ 0 := by
      intro h0
      exact hn0 (Nat.gcd_eq_zero_iff.mp h0).2
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  have hsum_cop :
      ∑ a ∈ Finset.Icc 1 n, (∑ d ∈ n.divisors.filter (fun d ↦ d ∣ a), μ d) • (X : ℚ[X]) ^ a =
        ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ Nat.Coprime a n), (X : ℚ[X]) ^ a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hgcd_pos : 0 < Nat.gcd a n := Nat.gcd_pos_of_pos_right a (by omega)
    rw [hfilt a ha, sum_moebius_divisors_eq_ite hgcd_pos]
    by_cases hcop : Nat.Coprime a n
    · have hg1 : Nat.gcd a n = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
      rw [ite_eq_left hg1, ite_eq_left hcop, one_zsmul]
    · have hgne : Nat.gcd a n ≠ 1 := mt Nat.coprime_iff_gcd_eq_one.mpr hcop
      rw [ite_eq_right hgne, ite_eq_right hcop, zero_zsmul]
  rw [hsum_cop, feketePoly_def]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, han⟩, hcop⟩
    refine ⟨lt_of_le_of_ne han fun heq ↦ ?_, hcop⟩
    rw [heq, Nat.coprime_iff_gcd_eq_one, Nat.gcd_self] at hcop
    omega
  · rintro ⟨han, hcop⟩
    refine ⟨⟨Nat.pos_of_ne_zero fun ha0 ↦ ?_, han.le⟩, hcop⟩
    rw [ha0, Nat.coprime_iff_gcd_eq_one, Nat.gcd_zero_left] at hcop
    omega

/-- Divisor-sum expansion of the modified Fekete rational function for every $n > 1$:
$\tilde{F}_n(x) = \sum_{d \mid n} \mu(d)\,\frac{x^d}{1 - x^d}$. -/
theorem modifiedFekete_eq_sum_divisors {n : ℕ} (hn : 1 < n) :
    modifiedFekete n = ∑ d ∈ n.divisors, μ d • (RatFunc.X ^ d / (1 - RatFunc.X ^ d)) := by
  have hn_pos : 0 < n := by omega
  have hden_n : (1 - (RatFunc.X : RatFunc ℚ) ^ n) ≠ 0 := one_sub_ratFunc_X_pow_ne_zero hn_pos
  rw [modifiedFekete_def, div_eq_iff hden_n, Finset.sum_mul]
  have hterm : ∀ d ∈ n.divisors,
      (μ d • ((RatFunc.X : RatFunc ℚ) ^ d / (1 - (RatFunc.X : RatFunc ℚ) ^ d))) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ n) =
        algebraMap ℚ[X] (RatFunc ℚ)
          (μ d • ∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ d ∣ a), (X : ℚ[X]) ^ a) := by
    intro d hd
    have hden_d : (1 - (RatFunc.X : RatFunc ℚ) ^ d) ≠ 0 :=
      one_sub_ratFunc_X_pow_ne_zero (divisor_pos' hd)
    have hmap := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) (one_sub_X_pow_mul_geom_div hd)
    simp only [map_mul, map_sub, map_one, map_pow, RatFunc.algebraMap_X] at hmap
    have hdiv : ((RatFunc.X : RatFunc ℚ) ^ d / (1 - (RatFunc.X : RatFunc ℚ) ^ d)) *
        (1 - (RatFunc.X : RatFunc ℚ) ^ n) =
        algebraMap ℚ[X] (RatFunc ℚ)
          (∑ a ∈ (Finset.Icc 1 n).filter (fun a ↦ d ∣ a), (X : ℚ[X]) ^ a) := by
      rw [div_mul_eq_mul_div, div_eq_iff hden_d, mul_comm _ (1 - (RatFunc.X : RatFunc ℚ) ^ d)]
      exact hmap.symm
    rw [smul_mul_assoc, hdiv, map_zsmul]
  rw [Finset.sum_congr rfl hterm, ← map_sum, sum_moebius_divisors_filter_Icc hn]

/-- Necklace rational function expansion of `RatFunc.X / (1 - RatFunc.X)` for all
$n \in \mathbb{N}$: $M_n(x / (1 - x)) = \sum_{d \mid n} \mu(d)\,\frac{x^d}{1 - x^d}$. -/
theorem necklaceRatFunc_feketeSeed (n : ℕ) :
    necklaceRatFunc n (RatFunc.X / (1 - RatFunc.X)) =
      ∑ d ∈ n.divisors, μ d • (RatFunc.X ^ d / (1 - RatFunc.X ^ d)) := by
  rw [necklaceRatFunc_def, mahlerPsi_eq_sum_divisors, map_sum, end_finset_sum_apply']
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [dite_eq_left (divisor_pos' hd), mahlerAction_single, map_div₀, map_sub, map_one,
    substZPow_X, zpow_natCast]

/-- For every $n > 1$, the modified Fekete rational function equals the $n$-th necklace rational
function of $x / (1 - x)$: $\tilde{F}_n(x) = M_n(x / (1 - x))$. -/
theorem modifiedFekete_eq_necklaceRatFunc {n : ℕ} (hn : 1 < n) :
    modifiedFekete n = necklaceRatFunc n (RatFunc.X / (1 - RatFunc.X)) := by
  rw [modifiedFekete_eq_sum_divisors hn, necklaceRatFunc_feketeSeed]

/-- For every squarefree $n > 1$, the dual divisor-sum identity
$\tilde{F}_n(x) = \mu(n) \sum_{d \mid n} \mu(d)\,\frac{x^{n / d}}{1 - x^{n / d}}$ holds. -/
theorem modifiedFekete_eq_moebius_smul_sum_div_of_squarefree {n : ℕ} (hsq : Squarefree n)
    (hn : 1 < n) :
    modifiedFekete n =
      μ n • ∑ d ∈ n.divisors, μ d • (RatFunc.X ^ (n / d) / (1 - RatFunc.X ^ (n / d))) := by
  rw [modifiedFekete_eq_necklaceRatFunc hn, necklaceRatFunc_def,
    mahlerPsi_eq_moebius_smul_mahlerPhi_of_squarefree hsq, map_zsmul, LinearMap.smul_apply,
    mahlerPhi_eq_sum_divisors, map_sum, end_finset_sum_apply']
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [dite_eq_left (div_divisor_pos' hd), mahlerAction_single, map_div₀, map_sub, map_one,
    substZPow_X, zpow_natCast]

/-- Sharpness witness for $n > 1$ in `modifiedFekete_eq_necklaceRatFunc`: at $n = 1$,
$\tilde{F}_1(x) = 1 / (1 - x) \neq x / (1 - x) = M_1(x / (1 - x))$. -/
theorem modifiedFekete_one_ne_necklaceRatFunc :
    modifiedFekete 1 ≠ necklaceRatFunc 1 (RatFunc.X / (1 - RatFunc.X)) := by
  have h1 : (1 - (RatFunc.X : RatFunc ℚ)) ≠ 0 := by
    simpa using one_sub_ratFunc_X_pow_ne_zero zero_lt_one
  rw [modifiedFekete_def, feketePoly_one, map_one, pow_one, necklaceRatFunc_one_left]
  intro hEq
  have hdiff : (1 : RatFunc ℚ) / (1 - RatFunc.X) - RatFunc.X / (1 - RatFunc.X) = 0 :=
    sub_eq_zero.mpr hEq
  rw [← sub_div, div_self h1] at hdiff
  exact one_ne_zero hdiff

/-- Anti-inversion symmetry of the Fekete seed $f_0(x) = x / (1 - x)$:
$f_0(x) + f_0(1 / x) = -1$. -/
theorem feketeSeed_add_inv :
    (RatFunc.X / (1 - RatFunc.X)) +
      substZPow negOneNonZeroInt (RatFunc.X / (1 - RatFunc.X)) = -1 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h1X : (1 - (RatFunc.X : RatFunc ℚ)) ≠ 0 := by
    simpa using one_sub_ratFunc_X_pow_ne_zero zero_lt_one
  have hsub : (RatFunc.X : RatFunc ℚ)⁻¹ / (1 - (RatFunc.X : RatFunc ℚ)⁻¹) =
      -1 / (1 - (RatFunc.X : RatFunc ℚ)) := by
    have hmul : (1 - (RatFunc.X : RatFunc ℚ)⁻¹) * (RatFunc.X : RatFunc ℚ) =
        -(1 - (RatFunc.X : RatFunc ℚ)) := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hX]
      ring
    have hinv0 : (1 - (RatFunc.X : RatFunc ℚ)⁻¹) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hmul
      exact h1X (neg_eq_zero.mp hmul.symm)
    rw [div_eq_div_iff hinv0 h1X]
    have h1 := congrArg (· * (RatFunc.X : RatFunc ℚ)⁻¹) hmul
    simp only [mul_assoc, mul_inv_cancel₀ hX, mul_one] at h1
    calc (RatFunc.X : RatFunc ℚ)⁻¹ * (1 - (RatFunc.X : RatFunc ℚ))
        = -((-(1 - (RatFunc.X : RatFunc ℚ))) * (RatFunc.X : RatFunc ℚ)⁻¹) := by ring
      _ = -(1 - (RatFunc.X : RatFunc ℚ)⁻¹) := by rw [← h1]
      _ = -1 * (1 - (RatFunc.X : RatFunc ℚ)⁻¹) := by ring
  rw [map_div₀, map_sub, map_one, substZPow_X, coe_negOneNonZeroInt, zpow_neg_one, hsub,
    ← add_div, div_eq_iff h1X]
  ring

/-! ### Multiplicative Mahler Action and Multiplicative Necklace Rational Functions -/

/-- Multiplicative action $\alpha * f = \prod_{m \in \mathrm{Supp}(\alpha)} f(x^m)^{\alpha(m)}$ of
the Mahler algebra $\mathbb{Z}[\mathbb{Z}^\circ]$ on $\mathbb{Q}(X)^\times$. -/
noncomputable def mahlerMulAction (α : MonoidAlgebra ℤ ℤ⁰) (f : RatFunc ℚ) : RatFunc ℚ :=
  ∏ m ∈ α.coeff.support, substZPow m f ^ (α.coeff m)

theorem mahlerMulAction_def (α : MonoidAlgebra ℤ ℤ⁰) (f : RatFunc ℚ) :
    mahlerMulAction α f = ∏ m ∈ α.coeff.support, substZPow m f ^ (α.coeff m) := by rfl

/-- The $n$-th multiplicative necklace rational function $P_n(f) = \psi_n * f \in \mathbb{Q}(X)$. -/
noncomputable def mulNecklaceRatFunc (n : ℕ) (f : RatFunc ℚ) : RatFunc ℚ :=
  mahlerMulAction (mahlerPsi n) f

theorem mulNecklaceRatFunc_def (n : ℕ) (f : RatFunc ℚ) :
    mulNecklaceRatFunc n f = mahlerMulAction (mahlerPsi n) f := by rfl

@[simp, grind =]
theorem mahlerMulAction_zero (f : RatFunc ℚ) : mahlerMulAction 0 f = 1 := by
  simp [mahlerMulAction]

@[simp, grind =]
theorem mahlerMulAction_single (m : ℤ⁰) (c : ℤ) (f : RatFunc ℚ) :
    mahlerMulAction (MonoidAlgebra.single m c) f = substZPow m f ^ c := by
  by_cases hc : c = 0
  · subst hc; simp [mahlerMulAction]
  · have hsupp : (MonoidAlgebra.single m c : MonoidAlgebra ℤ ℤ⁰).coeff.support = {m} := by
      ext x
      simp only [Finset.mem_singleton, Finsupp.mem_support_iff]
      change (Finsupp.single m c) x ≠ 0 ↔ x = m
      by_cases hx : x = m
      · subst hx; simp [hc]
      · simp [hx]
    rw [mahlerMulAction_def, hsupp, Finset.prod_singleton]
    change substZPow m f ^ ((Finsupp.single m c) m) = substZPow m f ^ c
    rw [Finsupp.single_eq_same]

@[simp, grind =]
theorem mahlerMulAction_one (f : RatFunc ℚ) : mahlerMulAction 1 f = f := by
  rw [MonoidAlgebra.one_def, mahlerMulAction_single, substZPow_one, AlgHom.id_apply, zpow_one]

@[simp]
theorem mulNecklaceRatFunc_zero_left (f : RatFunc ℚ) : mulNecklaceRatFunc 0 f = 1 := by
  simp [mulNecklaceRatFunc]

@[simp]
theorem mulNecklaceRatFunc_one_left (f : RatFunc ℚ) : mulNecklaceRatFunc 1 f = f := by
  simp [mulNecklaceRatFunc]

private lemma substZPow_ne_zero (m : ℤ⁰) {f : RatFunc ℚ} (hf : f ≠ 0) : substZPow m f ≠ 0 :=
  map_ne_zero (substZPow m) |>.mpr hf

theorem mahlerMulAction_ne_zero (α : MonoidAlgebra ℤ ℤ⁰) {f : RatFunc ℚ} (hf : f ≠ 0) :
    mahlerMulAction α f ≠ 0 := by
  rw [mahlerMulAction_def]
  exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ zpow_ne_zero _ (substZPow_ne_zero m hf)

/-- Additive-to-multiplicative law $(\alpha + \beta) * f = (\alpha * f) \cdot (\beta * f)$ for
$f \in \mathbb{Q}(X)^\times$. -/
theorem mahlerMulAction_add (α β : MonoidAlgebra ℤ ℤ⁰) {f : RatFunc ℚ} (hf : f ≠ 0) :
    mahlerMulAction (α + β) f = mahlerMulAction α f * mahlerMulAction β f := by
  classical
  let s := α.coeff.support ∪ β.coeff.support
  have hsub_add : (α + β).coeff.support ⊆ s := Finsupp.support_add
  have h1 : ∏ m ∈ (α + β).coeff.support, substZPow m f ^ ((α + β).coeff m) =
      ∏ m ∈ s, substZPow m f ^ ((α + β).coeff m) :=
    Finset.prod_subset hsub_add fun m _ hm ↦ by
      rw [Finsupp.notMem_support_iff.mp hm, zpow_zero]
  have h2 : ∏ m ∈ α.coeff.support, substZPow m f ^ (α.coeff m) =
      ∏ m ∈ s, substZPow m f ^ (α.coeff m) :=
    Finset.prod_subset Finset.subset_union_left fun m _ hm ↦ by
      rw [Finsupp.notMem_support_iff.mp hm, zpow_zero]
  have h3 : ∏ m ∈ β.coeff.support, substZPow m f ^ (β.coeff m) =
      ∏ m ∈ s, substZPow m f ^ (β.coeff m) :=
    Finset.prod_subset Finset.subset_union_right fun m _ hm ↦ by
      rw [Finsupp.notMem_support_iff.mp hm, zpow_zero]
  rw [mahlerMulAction_def, mahlerMulAction_def, mahlerMulAction_def, h1, h2, h3,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  change substZPow m f ^ (α.coeff m + β.coeff m) =
    substZPow m f ^ (α.coeff m) * substZPow m f ^ (β.coeff m)
  exact zpow_add₀ (substZPow_ne_zero m hf) (α.coeff m) (β.coeff m)

/-- Finite-sum law $(\sum_{i \in s} \alpha_i) * f = \prod_{i \in s} (\alpha_i * f)$ for
$f \in \mathbb{Q}(X)^\times$. -/
theorem mahlerMulAction_finset_sum {ι : Type*} (s : Finset ι) (g : ι → MonoidAlgebra ℤ ℤ⁰)
    {f : RatFunc ℚ} (hf : f ≠ 0) :
    mahlerMulAction (∑ i ∈ s, g i) f = ∏ i ∈ s, mahlerMulAction (g i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, mahlerMulAction_add _ _ hf, ih]

/-- Integer scalar law $(k \cdot \alpha) * f = (\alpha * f)^k$ for $f \in \mathbb{Q}(X)^\times$. -/
theorem mahlerMulAction_zsmul (k : ℤ) (α : MonoidAlgebra ℤ ℤ⁰) {f : RatFunc ℚ} (hf : f ≠ 0) :
    mahlerMulAction (k • α) f = mahlerMulAction α f ^ k := by
  conv_lhs => rw [monoidAlgebra_eq_sum_support α, Finset.smul_sum]
  rw [mahlerMulAction_finset_sum _ _ hf, mahlerMulAction_def, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hsmul : k • MonoidAlgebra.single m (α.coeff m) = MonoidAlgebra.single m (k * α.coeff m) := by
    ext x
    change k * (Finsupp.single m (α.coeff m)) x = (Finsupp.single m (k * α.coeff m)) x
    by_cases hx : m = x <;> simp [hx]
  rw [hsmul, mahlerMulAction_single, zpow_mul']

/-- Associativity law $(\alpha \beta) * f = \alpha * (\beta * f)$ making $\mathbb{Q}(X)^\times$ a
module over $\mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem mahlerMulAction_mul (α β : MonoidAlgebra ℤ ℤ⁰) {f : RatFunc ℚ} (hf : f ≠ 0) :
    mahlerMulAction (α * β) f = mahlerMulAction α (mahlerMulAction β f) := by
  have hprod : α * β = ∑ m ∈ α.coeff.support, ∑ n ∈ β.coeff.support,
      MonoidAlgebra.single (m * n) (α.coeff m * β.coeff n) := by
    conv_lhs => rw [monoidAlgebra_eq_sum_support α, monoidAlgebra_eq_sum_support β]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single]
  rw [hprod, mahlerMulAction_finset_sum _ _ hf, mahlerMulAction_def]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [mahlerMulAction_finset_sum _ _ hf, mahlerMulAction_def, map_prod, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [mahlerMulAction_single, map_zpow₀, substZPow_substZPow, zpow_mul']

/-- Coprime multiplicativity of multiplicative necklace rational functions:
$P_{m n}(f) = P_m(P_n(f))$ for $\gcd(m, n) = 1$ and $f \neq 0$. -/
theorem mulNecklaceRatFunc_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) {f : RatFunc ℚ}
    (hf : f ≠ 0) :
    mulNecklaceRatFunc (m * n) f = mulNecklaceRatFunc m (mulNecklaceRatFunc n f) := by
  rw [mulNecklaceRatFunc_def, mahlerPsi_mul_of_coprime hcop, mahlerMulAction_mul _ _ hf,
    ← mulNecklaceRatFunc_def, ← mulNecklaceRatFunc_def]

private lemma ratFunc_X_sub_one_ne_zero : (RatFunc.X - 1 : RatFunc ℚ) ≠ 0 := by
  have h : (RatFunc.X - 1 : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (X - 1) := by simp
  rw [h]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero 1)

/-- Cyclotomic polynomial via the multiplicative Mahler action of $\varphi_n$: for every
$n \in \mathbb{N}$, $\Phi_n(x) = \varphi_n * (x - 1)$ in $\mathbb{Q}(X)$. -/
theorem algebraMap_cyclotomic_eq_mahlerMulAction_mahlerPhi (n : ℕ) :
    algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic n ℚ) =
      mahlerMulAction (mahlerPhi n) (RatFunc.X - 1) := by
  rw [Polynomial.cyclotomic_eq_prod_divisors_X_pow_sub_one_pow_moebius,
    mahlerPhi_eq_sum_divisors, mahlerMulAction_finset_sum _ _ ratFunc_X_sub_one_ne_zero]
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  rw [dite_eq_left (div_divisor_pos' hd), mahlerMulAction_single]
  congr 1
  simp only [map_sub, map_pow, map_one, RatFunc.algebraMap_X, substZPow_X, zpow_natCast]

/-- For every squarefree $n$, $\Phi_n(x) = [P_n(x - 1)]^{\mu(n)}$ in $\mathbb{Q}(X)$. -/
theorem algebraMap_cyclotomic_eq_mulNecklaceRatFunc_zpow_moebius {n : ℕ} (hsq : Squarefree n) :
    algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic n ℚ) =
      mulNecklaceRatFunc n (RatFunc.X - 1) ^ (μ n) := by
  have hmu2 : μ n * μ n = 1 := by
    rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq) with h1 | h1 <;> simp [h1]
  rw [mulNecklaceRatFunc_def, mahlerPsi_eq_moebius_smul_mahlerPhi_of_squarefree hsq,
    mahlerMulAction_zsmul _ _ ratFunc_X_sub_one_ne_zero, ← zpow_mul, hmu2, zpow_one,
    algebraMap_cyclotomic_eq_mahlerMulAction_mahlerPhi n]

/-- At the non-squarefree integer $n = 4$, $[P_4(x - 1)]^{\mu(4)} = 1$ whereas
$\Phi_4(x) = x^2 + 1 \neq 1$. -/
theorem mulNecklaceRatFunc_four_zpow_moebius_ne_cyclotomic :
    mulNecklaceRatFunc 4 (RatFunc.X - 1) ^ (μ 4) = 1 ∧
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic 4 ℚ) ≠ 1 := by
  have hnsq : ¬ Squarefree (4 : ℕ) := by decide
  refine ⟨?_, ?_⟩
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zpow_zero]
  · intro h1
    rw [← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at h1
    have hpoly : Polynomial.cyclotomic 4 ℚ = 1 := RatFunc.algebraMap_injective ℚ h1
    have hdeg := congrArg Polynomial.natDegree hpoly
    rw [Polynomial.natDegree_cyclotomic, Polynomial.natDegree_one] at hdeg
    exact (by decide : Nat.totient 4 ≠ 0) hdeg

end Papers.arxiv_2606_02324
