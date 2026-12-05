module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pascal Jelinek, "Binomial coefficients coprime to 6", arXiv:2608.08098 (2026-08-08),
https://arxiv.org/abs/2608.08098. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.08098/README.md. -/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.Analytic.ErdosTuran
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Korobov Exponential-Sum Bound Modulo $3^k$ and Middle-Third Equidistribution

This module formalizes the multiplicative order of $2$ modulo $3^m$, Korobov's exponential-sum
bound for powers of $2$ modulo $3^k$, formal counterexamples to two intermediate claims in the
source argument, and the repaired quantitative middle-third count for residues $c \cdot 2^i \bmod
3^k$:

1. **Primitive root $2$ modulo $3^m$**: `ZMod.orderOf_two_zmod_three_pow` shows that for every
   $m \ge 1$, the multiplicative order of $2$ in $\mathbb{Z}/3^m\mathbb{Z}$ is
   $\varphi(3^m) = 2 \cdot 3^{m - 1}$.
2. **Korobov exponential-sum bound**: `CircleMethod.norm_sum_stdExp_pow_two_three_pow_le` and
   `CircleMethod.norm_sum_exp_pow_two_zmod_three_pow_le` prove that whenever
   $\gcd(a, 3^k) \le 3^{k - 2}$ and $L \le 2 \cdot 3^{k - 1}$,
   $\left\lVert \sum_{i < L} e(a \cdot 2^i / 3^k) \right\rVert \le 2 \sqrt{3^k}\,k$.
3. **Intermediate-step counterexamples**:
   - `CircleMethod.exists_korobov_erdosTuran_intermediate_counterexample` shows that for every
     $k \ge 3$, $a = 3^{k - 2}$, $x = 3 \in [1, 3^k]$, and $L = 2 \cdot 3^{k - 1}$, the sum
     $\sum_{i < L} e(a x \cdot 2^i / 3^k)$ has norm at least $(L - 1) / 2$ because
     $\gcd(a x, 3^k) = 3^{k - 1}$ exceeds the hypothesis $\gcd(\cdot, 3^k) \le 3^{k - 2}$.
   - `CircleMethod.card_filter_pow_two_mod_three_pow_of_exact_pred` shows that for $k \ge 2$,
     $a = 3^{k - 1}$, and $L = 6 q$, the half-open middle-third count on $(3^{k - 1}, 2 \cdot
     3^{k - 1}]$ equals $3 q = L / 2$ rather than $L / 3 + O(\sqrt{3^k}\,k^2)$.
4. **Repaired middle-third lower bound**: `CircleMethod.card_filter_pow_two_mem_middleThird_ge`
   handles the $3^{k - 1} \mid c$ regime directly on the closed interval $[3^{k - 1}, 2 \cdot
   3^{k - 1}]$ and reduces the remaining regime to a coprime modulus $3^m$ ($m \ge 2$), combining
   exact full-period counts ($2 \cdot 3^{m - 2}$ hits per period of length $2 \cdot 3^{m - 1}$)
   with the one-dimensional Erdős–Turán inequality and Korobov's bound while separating the three
   harmonics $x \in \{3^{m - 1}, 2 \cdot 3^{m - 1}, 3^m\}$.

## Main declarations

- `ZMod.orderOf_two_zmod_three_pow`: multiplicative order $2 \cdot 3^{m - 1}$ of $2$ in
  $\mathbb{Z}/3^m\mathbb{Z}$ for $m \ge 1$.
- `CircleMethod.norm_sum_stdExp_pow_two_three_pow_le`,
  `CircleMethod.norm_sum_exp_pow_two_zmod_three_pow_le`: Korobov exponential-sum bound modulo $3^k$.
- `CircleMethod.exists_korobov_erdosTuran_intermediate_counterexample`,
  `CircleMethod.card_filter_pow_two_mod_three_pow_of_exact_pred`: counterexamples to the
  unrestricted intermediate Erdős–Turán step and half-open middle-third asymptotic.
- `CircleMethod.card_filter_pow_two_mem_middleThird_ge`: repaired $> L / 4$ lower bound on the
  closed middle third $[3^{k - 1}, 2 \cdot 3^{k - 1}]$ for all $3^k \nmid c$ and
  $L > 300 \sqrt{3^k}\,k^2$.

## Source correspondence

- `main.tex` (arXiv:2608.08098):
  - `\label{lem_Kor}`: `CircleMethod.norm_sum_stdExp_pow_two_three_pow_le`,
    `CircleMethod.norm_sum_exp_pow_two_zmod_three_pow_le` (using
    `ZMod.orderOf_two_zmod_three_pow`).
  - Section 2, lines 193–211: `CircleMethod.exists_korobov_erdosTuran_intermediate_counterexample`,
    `CircleMethod.card_filter_pow_two_mod_three_pow_of_exact_pred`,
    `CircleMethod.card_filter_pow_two_mem_middleThird_ge`.
-/

public section

namespace Papers.arxiv_2608_08098

namespace ZMod

private lemma coprime_two_three_pow (m : ℕ) : Nat.Coprime 2 (3 ^ m) :=
  Nat.Coprime.pow_right m (by decide : Nat.Coprime 2 3)

private def unitTwo (m : ℕ) : (ZMod (3 ^ m))ˣ :=
  ZMod.unitOfCoprime 2 (coprime_two_three_pow m)

private lemma coe_unitTwo (m : ℕ) : ((unitTwo m : (ZMod (3 ^ m))ˣ) : ZMod (3 ^ m)) = 2 := rfl

/-- For every `m ≥ 1`, `2` is a primitive root modulo `3 ^ m`, i.e., its multiplicative order
in `ZMod (3 ^ m)` equals `2 * 3 ^ (m - 1)`. -/
theorem orderOf_two_zmod_three_pow {m : ℕ} (hm : 1 ≤ m) :
    orderOf (2 : ZMod (3 ^ m)) = 2 * 3 ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h4_ord : orderOf ((2 : ZMod (3 ^ (n + 1))) ^ 2) = 3 ^ n := by
      have h := ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide : 3 ≠ 2) 1
        (by decide : ¬ (3 : ℤ) ∣ 1) n
      simpa only [show (2 : ZMod (3 ^ (n + 1))) ^ 2 = (1 + (3 : ℕ) * (1 : ℤ)) by
        push_cast; norm_num] using h
    have hd_dvd : orderOf (2 : ZMod (3 ^ (n + 1))) ∣ 2 * 3 ^ n := by
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [pow_mul, ← h4_ord, pow_orderOf_eq_one]
    have h3_dvd : 3 ^ n ∣ orderOf (2 : ZMod (3 ^ (n + 1))) := by
      rw [← h4_ord]
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [pow_right_comm, pow_orderOf_eq_one, one_pow]
    obtain ⟨q, hq⟩ := h3_dvd
    have hq_dvd : q ∣ 2 := by
      rw [hq, mul_comm 2 (3 ^ n)] at hd_dvd
      exact (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) n)).mp hd_dvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hq_dvd with rfl | rfl
    · exfalso
      rw [mul_one] at hq
      have hpow1 : (2 : ZMod (3 ^ (n + 1))) ^ (3 ^ n) = 1 := by
        rw [← hq, pow_orderOf_eq_one]
      have hmod3 := congrArg (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3)) hpow1
      simp only [map_pow, map_ofNat, map_one] at hmod3
      have h2_eq : (2 : ZMod 3) = -1 := by decide
      have hodd : Odd (3 ^ n) := (by decide : Odd 3).pow
      rw [h2_eq, hodd.neg_one_pow] at hmod3
      exact (by decide : (-1 : ZMod 3) ≠ 1) hmod3
    · rw [hq, mul_comm]

end ZMod

namespace CircleMethod

open _root_.CircleMethod

private lemma unitTwo_zpowers_eq_top {m : ℕ} (hm : 1 ≤ m) :
    Subgroup.zpowers (ZMod.unitTwo m) = ⊤ := by
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hord : orderOf (ZMod.unitTwo m) = 2 * 3 ^ (m - 1) := by
    rw [← orderOf_units, ZMod.coe_unitTwo, ZMod.orderOf_two_zmod_three_pow hm]
  have hcard : Nat.card (ZMod (3 ^ m))ˣ = 2 * 3 ^ (m - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_three hm]
    ring
  exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])

private lemma unitTwo_mem_zpowers {m : ℕ} (hm : 1 ≤ m) (x : (ZMod (3 ^ m))ˣ) :
    x ∈ Subgroup.zpowers (ZMod.unitTwo m) := by
  rw [unitTwo_zpowers_eq_top hm]
  exact Subgroup.mem_top x

private lemma card_units_three_pow {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (ZMod (3 ^ m))ˣ = 2 * 3 ^ (m - 1) := by
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow Nat.prime_three hm]
  ring

private noncomputable def zmodUnitTwoMulEquiv {m : ℕ} (hm : 1 ≤ m) :
    Multiplicative (ZMod (2 * 3 ^ (m - 1))) ≃* (ZMod (3 ^ m))ˣ :=
  zmodMulEquivOfGenerator (unitTwo_mem_zpowers hm) (card_units_three_pow hm)

private lemma zmodUnitTwoMulEquiv_apply_ofAdd {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    zmodUnitTwoMulEquiv hm (Multiplicative.ofAdd (i : ZMod (2 * 3 ^ (m - 1)))) =
      ZMod.unitTwo m ^ i := by
  have h := zmodMulEquivOfGenerator_apply_ofAdd_intCast (unitTwo_mem_zpowers hm)
    (card_units_three_pow hm) (i : ℤ)
  simpa [zmodUnitTwoMulEquiv] using h

private lemma zmodUnitTwoMulEquiv_symm_apply_pow {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (zmodUnitTwoMulEquiv hm).symm (ZMod.unitTwo m ^ i) =
      Multiplicative.ofAdd (i : ZMod (2 * 3 ^ (m - 1))) := by
  have h := zmodMulEquivOfGenerator_symm_apply_zpow (unitTwo_mem_zpowers hm)
    (card_units_three_pow hm) (i : ℤ)
  simpa [zmodUnitTwoMulEquiv] using h

private lemma sum_range_pow_unitTwo_eq_sum_units {m : ℕ} (hm : 1 ≤ m) {M : Type*}
    [AddCommMonoid M] (F : (ZMod (3 ^ m))ˣ → M) :
    ∑ i ∈ Finset.range (2 * 3 ^ (m - 1)), F (ZMod.unitTwo m ^ i) =
      ∑ u : (ZMod (3 ^ m))ˣ, F u := by
  have : NeZero (2 * 3 ^ (m - 1)) := ⟨mul_ne_zero two_ne_zero (pow_ne_zero _ (by decide))⟩
  let e := zmodUnitTwoMulEquiv hm
  refine Finset.sum_nbij (fun i ↦ ZMod.unitTwo m ^ i) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      (fun _ _ ↦ rfl)
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    have heq' := congrArg e.symm heq
    dsimp [e] at heq'
    rw [zmodUnitTwoMulEquiv_symm_apply_pow hm i₁, zmodUnitTwoMulEquiv_symm_apply_pow hm i₂] at heq'
    have hmod := (ZMod.natCast_eq_natCast_iff' i₁ i₂ (2 * 3 ^ (m - 1))).mp
      (Multiplicative.ofAdd.injective heq')
    rwa [Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hmod
  · intro u _
    let k : ZMod (2 * 3 ^ (m - 1)) := (e.symm u).toAdd
    refine ⟨k.val, Finset.mem_coe.mpr (Finset.mem_range.mpr k.val_lt), ?_⟩
    have h1 := zmodUnitTwoMulEquiv_apply_ofAdd hm k.val
    rw [ZMod.natCast_zmod_val] at h1
    simpa [k, e] using h1.symm.trans (e.apply_symm_apply u)

private lemma not_dvd_three_pow_two (i : ℕ) : ¬ (3 : ℤ) ∣ (2 ^ i : ℤ) := by
  intro h3
  have h3_nat : 3 ∣ 2 ^ i := Int.ofNat_dvd.mp (by simpa using h3)
  have hcop : Nat.Coprime 3 (2 ^ i) := (by decide : Nat.Coprime 3 2).pow_right i
  have h31 : 3 ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using h3_nat)
  omega

private lemma three_pow_eq_three_mul {n : ℕ} (hn : 1 ≤ n) : 3 ^ n = 3 * 3 ^ (n - 1) := by
  nth_rw 1 [show n = n - 1 + 1 by omega]
  rw [pow_succ']

private lemma sum_range_periodic {M : Type*} [AddCommMonoid M] {T : ℕ} (f : ℕ → M)
    (hf : ∀ i, f (i + T) = f i) (q r : ℕ) :
    ∑ i ∈ Finset.range (T * q + r), f i =
      q • (∑ i ∈ Finset.range T, f i) + ∑ i ∈ Finset.range r, f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_right_comm, add_comm (T * q + r) T, Finset.sum_range_add]
    have hshift : ∑ i ∈ Finset.range (T * q + r), f (T + i) =
        ∑ i ∈ Finset.range (T * q + r), f i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [add_comm T i, hf i]
    rw [hshift, ih, succ_nsmul', add_assoc]

private lemma not_squarefree_three_pow {m : ℕ} (hm : 2 ≤ m) : ¬ Squarefree (3 ^ m) := by
  intro hsq
  have h9 : 3 * 3 ∣ 3 ^ m := by simpa only [pow_two] using pow_dvd_pow 3 hm
  exact (by decide : ¬ IsUnit 3) (hsq 3 h9)

private lemma sum_range_stdAddChar_pow_two_eq_zero {m : ℕ} (hm : 2 ≤ m) {a' : ℤ}
    (ha' : Int.gcd a' (3 ^ m : ℕ) = 1) :
    ∑ i ∈ Finset.range (2 * 3 ^ (m - 1)),
        ZMod.stdAddChar ((a' : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ i) = 0 := by
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hbij :
      ∑ i ∈ Finset.range (2 * 3 ^ (m - 1)),
          ZMod.stdAddChar ((a' : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ i) =
        ∑ u : (ZMod (3 ^ m))ˣ, ZMod.stdAddChar ((a' : ZMod (3 ^ m)) * (u : ZMod (3 ^ m))) := by
    rw [← sum_range_pow_unitTwo_eq_sum_units (by omega : 1 ≤ m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ZMod.coe_unitTwo]
  rw [hbij, ← ZMod.ramanujanSum_eq_sum_units, ZMod.ramanujanSum_intCast_eq_holder, ha', Nat.div_one,
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree (not_squarefree_three_pow hm),
    Int.cast_zero, zero_mul]

private lemma norm_dirichletCharacter_le_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (a : ZMod N) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · have hpow : (χ a) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← map_pow, ← ha.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one,
        map_one]
    exact (Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero).le
  · rw [MulChar.map_nonunit χ ha, norm_zero]
    exact zero_le_one

private lemma norm_gaussSum_mulShift_stdAddChar_le_sqrt {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ℤ) (ha : Int.gcd a (N : ℕ) = 1) :
    ‖gaussSum χ (ZMod.stdAddChar.mulShift (a : ZMod N))‖ ≤ Real.sqrt N := by
  rw [DirichletCharacter.gaussSum_mulShift_stdAddChar_intCast_eq_ite, ha, Nat.div_one]
  split_ifs with hf
  · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    rw [Nat.div_self (Nat.totient_pos.mpr (NeZero.pos N)), Nat.cast_one, one_mul, norm_mul,
      norm_mul, norm_mul, Complex.norm_intCast,
      χ.primitiveCharacter_isPrimitive.norm_gaussSum (ZMod.isPrimitive_stdAddChar χ.conductor)]
    have hmu : (|ArithmeticFunction.moebius (N / χ.conductor)| : ℝ) ≤ 1 := by
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := N / χ.conductor))
    have hc1 := norm_dirichletCharacter_le_one χ.primitiveCharacter ((N / χ.conductor : ℕ) : _)
    have hc2 := norm_dirichletCharacter_le_one χ.primitiveCharacter⁻¹ ((a / (1 : ℤ) : ℤ) : _)
    have hsqrt : Real.sqrt χ.conductor ≤ Real.sqrt N :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos N) χ.conductor_dvd_level))
    calc (|ArithmeticFunction.moebius (N / χ.conductor)| : ℝ) *
            ‖χ.primitiveCharacter ((N / χ.conductor : ℕ) : _)‖ *
            ‖χ.primitiveCharacter⁻¹ ((a / (1 : ℤ) : ℤ) : _)‖ * Real.sqrt χ.conductor
        ≤ 1 * 1 * 1 * Real.sqrt N := by gcongr
      _ = Real.sqrt N := by ring
  · rw [norm_zero]
    exact Real.sqrt_nonneg N

private lemma norm_sum_range_stdAddChar_neg_mul_le {T : ℕ} [NeZero T] (hT : 2 ≤ T) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ T - 1) (L' : ℕ) :
    ‖∑ j ∈ Finset.range L', ZMod.stdAddChar (-((t : ZMod T) * (j : ZMod T)))‖ ≤
      (1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / T))⁻¹ := by
  let β : ℝ := -((t : ℝ) / T)
  have hsum_eq :
      ∑ j ∈ Finset.range L', ZMod.stdAddChar (-((t : ZMod T) * (j : ZMod T))) =
        ∑ j ∈ Finset.range L', stdExp β ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← stdExp_nat_mul]
    have harg : (j : ℝ) * β = (((-(j : ℤ) * (t : ℤ) : ℤ) : ℝ) / T) := by
      dsimp [β]; push_cast; ring
    rw [harg, stdExp_div_eq_stdAddChar]
    congr 1
    push_cast
    ring
  rw [hsum_eq]
  have hdist_pos : 0 < Real.distInt β := by
    dsimp [β]
    rw [Real.distInt_neg]
    by_contra hle
    have h0 : Real.distInt ((t : ℝ) / T) = 0 :=
      le_antisymm (not_lt.mp hle) (Real.distInt_nonneg _)
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
    have hlt1 : (t : ℝ) / T < 1 := (div_lt_one hT_pos).mpr (by exact_mod_cast (by omega : t < T))
    have hgt0 : 0 < (t : ℝ) / T := div_pos (Nat.cast_pos.mpr (by omega)) hT_pos
    have hm_pos : 0 < m := Int.cast_pos.mp (hm ▸ hgt0)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
    linarith
  have h4 := four_mul_distInt_le_norm_stdExp_sub_one β
  have hne1 : stdExp β ≠ 1 := fun h1 ↦ by rw [h1, sub_self, norm_zero] at h4; linarith
  rw [geom_sum_eq hne1, norm_div]
  have hnum : ‖stdExp β ^ L' - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by norm_num [norm_pow])
  calc ‖stdExp β ^ L' - 1‖ / ‖stdExp β - 1‖
      ≤ 2 / (4 * Real.distInt β) := div_le_div₀ zero_le_two hnum (by positivity) h4
    _ = (1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / T))⁻¹ := by
        dsimp [β]; rw [Real.distInt_neg]; field_simp; norm_num

private lemma sum_Icc_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ a ∈ Finset.Icc (1 : ℕ) M, (a : ℝ)⁻¹ ≤ 1 + Real.log M := by
  induction M with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := by omega
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast; field_simp; ring
      linarith [ih hk1]

private lemma sum_Icc_inv_distInt_div_le {H : ℕ} (hH : 1 ≤ H) :
    ∑ t ∈ Finset.Icc (1 : ℕ) (2 * H - 1),
        (1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / ((2 * H : ℕ) : ℝ)))⁻¹ ≤
      (2 * H : ℝ) * (1 + Real.log H) := by
  let T : ℕ := 2 * H
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsplit : Finset.Icc 1 (T - 1) = Finset.Icc 1 H ∪ Finset.Icc (H + 1) (T - 1) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union, T]; omega
  have hdisj : Disjoint (Finset.Icc 1 H) (Finset.Icc (H + 1) (T - 1)) := by
    refine Finset.disjoint_left.mpr fun t h₁ h₂ ↦ ?_
    simp only [Finset.mem_Icc] at h₁ h₂; omega
  have hhalf_eq (t : ℕ) (ht1 : 1 ≤ t) (htH : t ≤ H) :
      Real.distInt ((t : ℝ) / T) = (t : ℝ) / T := by
    have ht0 : 0 ≤ (t : ℝ) / T := by positivity
    have ht_half : (t : ℝ) / T ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hT_pos two_pos]
      have : (t : ℝ) * 2 ≤ T := by exact_mod_cast (by omega : t * 2 ≤ T)
      linarith
    rw [Real.distInt_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith, ht_half⟩), abs_of_nonneg ht0]
  have hupper :
      ∑ t ∈ Finset.Icc (H + 1) (T - 1), (1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / T))⁻¹ ≤
        ∑ b ∈ Finset.Icc 1 H, (1 / 2 : ℝ) * (Real.distInt ((b : ℝ) / T))⁻¹ := by
    have hbij :
        ∑ t ∈ Finset.Icc (H + 1) (T - 1), (1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / T))⁻¹ =
          ∑ b ∈ Finset.Icc 1 (H - 1), (1 / 2 : ℝ) * (Real.distInt ((b : ℝ) / T))⁻¹ := by
      refine Finset.sum_nbij (fun t ↦ T - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc, T] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc, T] at ht₁ ht₂
        dsimp only at heq; omega
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_Icc] at hb
        exact ⟨T - b, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by
          dsimp only; omega⟩
      · intro t ht
        simp only [Finset.mem_Icc] at ht
        have hsub : ((T - t : ℕ) : ℝ) / T = 1 - (t : ℝ) / T := by
          rw [Nat.cast_sub (by omega)]
          field_simp [hT_pos.ne']
        rw [hsub, show (1 : ℝ) - (t : ℝ) / T = -((t : ℝ) / T - 1) by ring, Real.distInt_neg,
          Real.distInt_sub_one]
    rw [hbij]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun b hb ↦ by simp only [Finset.mem_Icc] at hb ⊢; omega)
      (fun b _ _ ↦ mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.distInt_nonneg _)))
  have hmain :
      ∑ t ∈ Finset.Icc 1 H, (1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / T))⁻¹ =
        ((T : ℝ) / 2) * ∑ t ∈ Finset.Icc 1 H, (t : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [Finset.mem_Icc] at ht
    rw [hhalf_eq t ht.1 ht.2, inv_div]
    ring
  have hTR : ((2 * H : ℕ) : ℝ) = (T : ℝ) := rfl
  rw [hTR]
  calc ∑ t ∈ Finset.Icc 1 (T - 1), (1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / T))⁻¹
      = (∑ t ∈ Finset.Icc 1 H, (1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / T))⁻¹) +
          ∑ t ∈ Finset.Icc (H + 1) (T - 1), (1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / T))⁻¹ := by
        rw [hsplit, Finset.sum_union hdisj]
    _ ≤ 2 * ∑ t ∈ Finset.Icc 1 H, (1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / T))⁻¹ := by linarith
    _ = (T : ℝ) * ∑ t ∈ Finset.Icc 1 H, (t : ℝ)⁻¹ := by rw [hmain]; ring
    _ ≤ (T : ℝ) * (1 + Real.log H) := by gcongr; exact sum_Icc_inv_le_one_add_log hH
    _ = (2 * H : ℝ) * (1 + Real.log H) := by dsimp [T]; push_cast; rfl

private noncomputable def unitTwoChar {m : ℕ} (hm : 1 ≤ m)
    (t : ZMod (2 * 3 ^ (m - 1))) : DirichletCharacter ℂ (3 ^ m) :=
  have : NeZero (2 * 3 ^ (m - 1)) := ⟨mul_ne_zero two_ne_zero (pow_ne_zero _ (by decide))⟩
  MulChar.ofUnitHom
    (Circle.toUnits.comp ((ZMod.toCircle.mulShift t).toMonoidHom.comp
      (zmodUnitTwoMulEquiv hm).symm.toMonoidHom))

private lemma unitTwoChar_apply_unit {m : ℕ} (hm : 1 ≤ m) (t : ZMod (2 * 3 ^ (m - 1)))
    (u : (ZMod (3 ^ m))ˣ) :
    unitTwoChar hm t (u : ZMod (3 ^ m)) =
      ((Circle.toUnits (ZMod.toCircle (t * ((zmodUnitTwoMulEquiv hm).symm u).toAdd)) : ℂˣ) : ℂ) :=
  MulChar.ofUnitHom_coe _ u

private lemma unitTwoChar_pow_two {m : ℕ} (hm : 1 ≤ m) (t : ZMod (2 * 3 ^ (m - 1))) (i : ℕ) :
    unitTwoChar hm t ((2 : ZMod (3 ^ m)) ^ i) =
      @ZMod.stdAddChar (2 * 3 ^ (m - 1)) ⟨mul_ne_zero two_ne_zero (pow_ne_zero _ (by decide))⟩
        (t * (i : ZMod (2 * 3 ^ (m - 1)))) := by
  have : NeZero (2 * 3 ^ (m - 1)) := ⟨mul_ne_zero two_ne_zero (pow_ne_zero _ (by decide))⟩
  have hpow : (2 : ZMod (3 ^ m)) ^ i =
      ((ZMod.unitTwo m ^ i : (ZMod (3 ^ m))ˣ) : ZMod (3 ^ m)) := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitTwo]
  rw [hpow, unitTwoChar_apply_unit, zmodUnitTwoMulEquiv_symm_apply_pow hm i, toAdd_ofAdd]
  rfl

private lemma unitTwoChar_zero {m : ℕ} (hm : 1 ≤ m) : unitTwoChar hm 0 = 1 := by
  have : NeZero (2 * 3 ^ (m - 1)) := ⟨mul_ne_zero two_ne_zero (pow_ne_zero _ (by decide))⟩
  ext u
  rw [unitTwoChar_apply_unit, MulChar.one_apply u.isUnit]
  simp

private lemma dft_sum_range_stdAddChar_pow_two {m : ℕ} (hm : 1 ≤ m) (a' : ℤ) {L' : ℕ}
    (hL' : L' < 2 * 3 ^ (m - 1)) :
    ∑ i ∈ Finset.range L', ZMod.stdAddChar ((a' : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ i) =
      ((2 * 3 ^ (m - 1) : ℕ) : ℂ)⁻¹ *
        ∑ t : ZMod (2 * 3 ^ (m - 1)),
          (∑ j ∈ Finset.range L', ZMod.stdAddChar (-(t * (j : ZMod (2 * 3 ^ (m - 1)))))) *
            gaussSum (unitTwoChar hm t) (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m))) := by
  let T : ℕ := 2 * 3 ^ (m - 1)
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have : NeZero T := ⟨mul_ne_zero two_ne_zero (pow_ne_zero _ (by decide))⟩
  have hT_neC : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  let f : ℕ → ℂ := fun i ↦ ZMod.stdAddChar ((a' : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ i)
  have hstep1 :
      ∑ i ∈ Finset.range L', f i =
        ∑ i ∈ Finset.range T, ∑ j ∈ Finset.range L',
          (if (i : ZMod T) = (j : ZMod T) then (1 : ℂ) else 0) * f i := by
    calc ∑ i ∈ Finset.range L', f i
        = ∑ i ∈ Finset.range L',
            (∑ j ∈ Finset.range L',
              if (i : ZMod T) = (j : ZMod T) then (1 : ℂ) else 0) * f i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hcongr : (∑ j ∈ Finset.range L',
                if (i : ZMod T) = (j : ZMod T) then (1 : ℂ) else 0) =
              ∑ j ∈ Finset.range L', if i = j then (1 : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hiff : (i : ZMod T) = (j : ZMod T) ↔ i = j := by
              rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hi.trans hL'),
                Nat.mod_eq_of_lt (hj.trans hL')]
            simp [hiff]
          rw [hcongr, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hi), one_mul]
      _ = ∑ i ∈ Finset.range L', ∑ j ∈ Finset.range L',
            (if (i : ZMod T) = (j : ZMod T) then (1 : ℂ) else 0) * f i :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
      _ = ∑ i ∈ Finset.range T, ∑ j ∈ Finset.range L',
            (if (i : ZMod T) = (j : ZMod T) then (1 : ℂ) else 0) * f i := by
          refine Finset.sum_subset (Finset.range_mono hL'.le) fun i hi hni ↦ ?_
          rw [Finset.mem_range] at hi hni
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hne : (i : ZMod T) ≠ (j : ZMod T) := fun heq ↦ by
            have hmod := (ZMod.natCast_eq_natCast_iff' i j T).mp heq
            rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (hj.trans hL')] at hmod
            omega
          rw [ite_eq_right hne, zero_mul]
  have horth (i j : ℕ) :
      (if (i : ZMod T) = (j : ZMod T) then (1 : ℂ) else 0) =
        (T : ℂ)⁻¹ * ∑ t : ZMod T, ZMod.stdAddChar (t * ((i : ZMod T) - (j : ZMod T))) := by
    have h := AddChar.sum_mulShift ((i : ZMod T) - (j : ZMod T)) (ZMod.isPrimitive_stdAddChar T)
    rw [ZMod.card] at h
    simp only [sub_eq_zero] at h
    rw [h]
    split_ifs <;> simp [hT_neC]
  have hswap :
      ∑ i ∈ Finset.range T, ∑ j ∈ Finset.range L',
          ((T : ℂ)⁻¹ * ∑ t : ZMod T, ZMod.stdAddChar (t * ((i : ZMod T) - (j : ZMod T)))) *
            f i =
        (T : ℂ)⁻¹ * ∑ t : ZMod T,
          (∑ j ∈ Finset.range L', ZMod.stdAddChar (-(t * (j : ZMod T)))) *
            ∑ i ∈ Finset.range T, ZMod.stdAddChar (t * (i : ZMod T)) * f i := by
    have h1 : ∀ i j : ℕ,
        ((T : ℂ)⁻¹ * ∑ t : ZMod T, ZMod.stdAddChar (t * ((i : ZMod T) - (j : ZMod T)))) * f i =
          (T : ℂ)⁻¹ * ∑ t : ZMod T,
            ZMod.stdAddChar (-(t * (j : ZMod T))) * (ZMod.stdAddChar (t * (i : ZMod T)) * f i) :=
      fun i j ↦ by
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [show t * ((i : ZMod T) - (j : ZMod T)) = -(t * (j : ZMod T)) + t * (i : ZMod T) by
          ring, AddChar.map_add_eq_mul, mul_assoc]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    have h2 : ∑ j ∈ Finset.range L', ∑ i ∈ Finset.range T, ∑ t : ZMod T,
          ZMod.stdAddChar (-(t * (j : ZMod T))) * (ZMod.stdAddChar (t * (i : ZMod T)) * f i) =
        ∑ j ∈ Finset.range L', ∑ t : ZMod T, ∑ i ∈ Finset.range T,
          ZMod.stdAddChar (-(t * (j : ZMod T))) * (ZMod.stdAddChar (t * (i : ZMod T)) * f i) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hgauss (t : ZMod T) :
      ∑ i ∈ Finset.range T, ZMod.stdAddChar (t * (i : ZMod T)) * f i =
        gaussSum (unitTwoChar hm t) (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m))) := by
    have hbij_u :
        ∑ i ∈ Finset.range T, ZMod.stdAddChar (t * (i : ZMod T)) * f i =
          ∑ u : (ZMod (3 ^ m))ˣ,
            unitTwoChar hm t (u : ZMod (3 ^ m)) *
              (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m))) (u : ZMod (3 ^ m)) := by
      rw [← sum_range_pow_unitTwo_eq_sum_units hm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitTwo, unitTwoChar_pow_two hm t i]
      simp [f, AddChar.mulShift_apply]
    rw [hbij_u, gaussSum]
    symm
    calc ∑ a : ZMod (3 ^ m), unitTwoChar hm t a * (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m))) a
        = ∑ a ∈ Finset.univ.filter (fun x : ZMod (3 ^ m) ↦ IsUnit x),
            unitTwoChar hm t a * (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m))) a := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [MulChar.map_nonunit (unitTwoChar hm t) hx, zero_mul]
      _ = ∑ u : (ZMod (3 ^ m))ˣ,
            unitTwoChar hm t (u : ZMod (3 ^ m)) *
              (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m))) (u : ZMod (3 ^ m)) := by
          symm
          refine Finset.sum_bij (fun (u : (ZMod (3 ^ m))ˣ) _ ↦ (u : ZMod (3 ^ m)))
            (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
            (fun _ _ _ _ h ↦ Units.ext h) ?_ (fun _ _ ↦ rfl)
          intro x hx
          obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hx).2
          exact ⟨u, Finset.mem_univ _, rfl⟩
  rw [hstep1]
  simp_rw [horth]
  rw [hswap]
  congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [hgauss t]

private lemma norm_sum_range_stdAddChar_pow_two_lt_period_le {m : ℕ} (hm : 2 ≤ m) {a' : ℤ}
    (ha' : Int.gcd a' (3 ^ m : ℕ) = 1) {L' : ℕ} (hL' : L' < 2 * 3 ^ (m - 1)) :
    ‖∑ i ∈ Finset.range L',
        ZMod.stdAddChar ((a' : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ i)‖ ≤
      Real.sqrt ((3 ^ m : ℕ) : ℝ) * (1 + ((m - 1 : ℕ) : ℝ) * Real.log 3) := by
  let T : ℕ := 2 * 3 ^ (m - 1)
  let H : ℕ := 3 ^ (m - 1)
  have hH_pos : 1 ≤ H := Nat.one_le_pow _ _ (by decide)
  have hT2 : 2 ≤ T := by dsimp [T, H]; omega
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have : NeZero T := ⟨by omega⟩
  rw [dft_sum_range_stdAddChar_pow_two (by omega : 1 ≤ m) a' hL', norm_mul, norm_inv,
    Complex.norm_natCast]
  have h0_zero :
      gaussSum (unitTwoChar (by omega : 1 ≤ m) 0)
        (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m))) = 0 := by
    rw [unitTwoChar_zero, ← ZMod.ramanujanSum_def, ZMod.ramanujanSum_intCast_eq_holder, ha',
      Nat.div_one,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree (not_squarefree_three_pow hm),
      Int.cast_zero, zero_mul]
  have hrange_eq :
      ∑ t : ZMod T,
          (∑ j ∈ Finset.range L', ZMod.stdAddChar (-(t * (j : ZMod T)))) *
            gaussSum (unitTwoChar (by omega : 1 ≤ m) t)
              (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m))) =
        ∑ t ∈ Finset.Icc 1 (T - 1),
          (∑ j ∈ Finset.range L', ZMod.stdAddChar (-((t : ZMod T) * (j : ZMod T)))) *
            gaussSum (unitTwoChar (by omega : 1 ≤ m) (t : ZMod T))
              (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m))) := by
    have hval :
        ∑ t : ZMod T,
            (∑ j ∈ Finset.range L', ZMod.stdAddChar (-(t * (j : ZMod T)))) *
              gaussSum (unitTwoChar (by omega : 1 ≤ m) t)
                (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m))) =
          ∑ t ∈ Finset.range T,
            (∑ j ∈ Finset.range L', ZMod.stdAddChar (-((t : ZMod T) * (j : ZMod T)))) *
              gaussSum (unitTwoChar (by omega : 1 ≤ m) (t : ZMod T))
                (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m))) := by
      refine Finset.sum_nbij ZMod.val (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
        (ZMod.val_lt _))) (fun _ _ _ _ h ↦ ZMod.val_injective T h) ?_ ?_
      · intro t ht
        exact ⟨(t : ZMod T), Finset.mem_coe.mpr (Finset.mem_univ _),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp ht))⟩
      · intro t _
        rw [ZMod.natCast_zmod_val]
    have hsplit : Finset.range T = insert 0 (Finset.Icc 1 (T - 1)) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hval, hsplit, Finset.sum_insert (by simp), Nat.cast_zero, h0_zero, mul_zero, zero_add]
  rw [hrange_eq]
  calc (T : ℝ)⁻¹ *
        ‖∑ t ∈ Finset.Icc 1 (T - 1),
          (∑ j ∈ Finset.range L', ZMod.stdAddChar (-((t : ZMod T) * (j : ZMod T)))) *
            gaussSum (unitTwoChar (by omega : 1 ≤ m) (t : ZMod T))
              (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m)))‖
      ≤ (T : ℝ)⁻¹ *
          ∑ t ∈ Finset.Icc 1 (T - 1),
            ‖(∑ j ∈ Finset.range L', ZMod.stdAddChar (-((t : ZMod T) * (j : ZMod T)))) *
              gaussSum (unitTwoChar (by omega : 1 ≤ m) (t : ZMod T))
                (ZMod.stdAddChar.mulShift (a' : ZMod (3 ^ m)))‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (T : ℝ)⁻¹ *
          ∑ t ∈ Finset.Icc 1 (T - 1),
            ((1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / T))⁻¹) * Real.sqrt ((3 ^ m : ℕ) : ℝ) := by
        gcongr with t ht
        rw [Finset.mem_Icc] at ht
        rw [norm_mul]
        exact mul_le_mul (norm_sum_range_stdAddChar_neg_mul_le hT2 ht.1 ht.2 L')
          (norm_gaussSum_mulShift_stdAddChar_le_sqrt _ a' ha')
          (norm_nonneg _) (mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.distInt_nonneg _)))
    _ = (T : ℝ)⁻¹ * Real.sqrt ((3 ^ m : ℕ) : ℝ) *
          ∑ t ∈ Finset.Icc 1 (T - 1), (1 / 2 : ℝ) * (Real.distInt ((t : ℝ) / T))⁻¹ := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ (T : ℝ)⁻¹ * Real.sqrt ((3 ^ m : ℕ) : ℝ) * ((2 * (H : ℝ)) * (1 + Real.log H)) := by
        gcongr
        exact sum_Icc_inv_distInt_div_le hH_pos
    _ = Real.sqrt ((3 ^ m : ℕ) : ℝ) * (1 + Real.log ((3 ^ (m - 1) : ℕ) : ℝ)) := by
        have hTH : (T : ℝ) = 2 * (H : ℝ) := by dsimp [T, H]; push_cast; rfl
        have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hH_eq : (H : ℝ) = ((3 ^ (m - 1) : ℕ) : ℝ) := rfl
        rw [← hH_eq, ← hTH]
        field_simp [hT_ne]
    _ = Real.sqrt ((3 ^ m : ℕ) : ℝ) * (1 + ((m - 1 : ℕ) : ℝ) * Real.log 3) := by
        push_cast; rw [Real.log_pow]

private lemma two_le_of_gcd_three_pow_le {k : ℕ} {a : ℤ}
    (ha : (Int.gcd a (3 ^ k : ℕ) : ℝ) ≤ (3 : ℝ) ^ ((k : ℤ) - 2)) : 2 ≤ k := by
  by_contra hlt
  have hk1 : k ≤ 1 := by omega
  have hk_neg : (k : ℤ) - 2 ≤ -1 := by omega
  have hpow_le : (3 : ℝ) ^ ((k : ℤ) - 2) ≤ (3 : ℝ) ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk_neg
  have hgcd_pos : 1 ≤ Int.gcd a (3 ^ k : ℕ) :=
    Nat.gcd_pos_of_pos_right a.natAbs (pow_pos (by decide : 0 < 3) k)
  have h1 : (1 : ℝ) ≤ (Int.gcd a (3 ^ k : ℕ) : ℝ) := by exact_mod_cast hgcd_pos
  have h3_inv : (3 : ℝ) ^ (-1 : ℤ) = 1 / 3 := by norm_num
  rw [h3_inv] at hpow_le
  linarith

private lemma exists_gcd_three_pow_factor {k : ℕ} (hk : 2 ≤ k) {a : ℤ}
    (ha : (Int.gcd a (3 ^ k : ℕ) : ℝ) ≤ (3 : ℝ) ^ ((k : ℤ) - 2)) :
    ∃ j : ℕ, j ≤ k - 2 ∧ Int.gcd a (3 ^ k : ℕ) = 3 ^ j := by
  have hdvd : Int.gcd a (3 ^ k : ℕ) ∣ 3 ^ k :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a (3 ^ k : ℕ))
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
  have hcast_eq : (3 : ℝ) ^ ((k : ℤ) - 2) = ((3 ^ (k - 2) : ℕ) : ℝ) := by
    rw [show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega, zpow_natCast, Nat.cast_pow]
    norm_num
  have hle : 3 ^ j ≤ 3 ^ (k - 2) := by
    rw [hj, hcast_eq] at ha
    exact_mod_cast ha
  exact ⟨j, (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hle, hj⟩

private lemma int_gcd_div_three_pow {k j : ℕ} (hjk : j ≤ k) {a : ℤ}
    (hgcd : Int.gcd a (3 ^ k : ℕ) = 3 ^ j) :
    a = (3 ^ j : ℤ) * (a / (3 ^ j : ℤ)) ∧ Int.gcd (a / (3 ^ j : ℤ)) (3 ^ (k - j) : ℕ) = 1 := by
  have hdvd : (3 ^ j : ℤ) ∣ a := by
    have h := Int.gcd_dvd_left a (3 ^ k : ℕ)
    rw [hgcd] at h
    exact h
  have ha_mul : a = (3 ^ j : ℤ) * (a / (3 ^ j : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
  refine ⟨ha_mul, ?_⟩
  have hmul : Int.gcd ((3 ^ j : ℤ) * (a / (3 ^ j : ℤ))) ((3 ^ j : ℤ) * (3 ^ (k - j) : ℕ)) =
      3 ^ j * Int.gcd (a / (3 ^ j : ℤ)) (3 ^ (k - j) : ℕ) := by
    simp [Int.gcd_def, Int.natAbs_mul, Nat.gcd_mul_left]
  have h3k : ((3 ^ k : ℕ) : ℤ) = (3 ^ j : ℤ) * (3 ^ (k - j) : ℕ) := by
    exact_mod_cast (show 3 ^ k = 3 ^ j * 3 ^ (k - j) by rw [← pow_add, Nat.add_sub_of_le hjk])
  rw [← ha_mul, ← h3k, hgcd] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) j) (by simpa using hmul.symm)

/-- **Korobov exponential-sum bound modulo $3^k$** (`CircleMethod.stdExp` form): whenever
$\gcd(a, 3^k) \le 3^{k - 2}$ and $L \le 2 \cdot 3^{k - 1}$,
$\left\lVert \sum_{i < L} e(a \cdot 2^i / 3^k) \right\rVert \le 2 \sqrt{3^k}\,k$. -/
theorem norm_sum_stdExp_pow_two_three_pow_le {k : ℕ} {a : ℤ} {L : ℕ}
    (ha : (Int.gcd a (3 ^ k) : ℝ) ≤ (3 : ℝ) ^ ((k : ℤ) - 2))
    (hL : L ≤ 2 * 3 ^ (k - 1)) :
    ‖∑ i ∈ Finset.range L, stdExp ((a : ℝ) * (2 ^ i : ℕ) / (3 ^ k : ℕ))‖ ≤
      2 * Real.sqrt (3 ^ k) * k := by
  have ha' : (Int.gcd a (3 ^ k : ℕ) : ℝ) ≤ (3 : ℝ) ^ ((k : ℤ) - 2) := by
    convert ha using 2
    norm_cast
  have hk2 : 2 ≤ k := two_le_of_gcd_three_pow_le ha'
  obtain ⟨j, hj_le, hgcd_eq⟩ := exists_gcd_three_pow_factor hk2 ha'
  let m : ℕ := k - j
  have hm2 : 2 ≤ m := by omega
  have hm_le : m ≤ k := Nat.sub_le k j
  have hjm : j + m = k := by omega
  obtain ⟨ha_mul, ha'_gcd⟩ := int_gcd_div_three_pow (by omega : j ≤ k) hgcd_eq
  let a' : ℤ := a / (3 ^ j : ℤ)
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  let T : ℕ := 2 * 3 ^ (m - 1)
  have hT_pos : 0 < T := mul_pos two_pos (pow_pos (by decide : 0 < 3) _)
  let f : ℕ → ℂ := fun i ↦ ZMod.stdAddChar ((a' : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ i)
  have hterm (i : ℕ) : stdExp ((a : ℝ) * (2 ^ i : ℕ) / (3 ^ k : ℕ)) = f i := by
    have h3j_ne : (3 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    have harg : (a : ℝ) * (2 ^ i : ℕ) / (3 ^ k : ℕ) =
        (((a' * (2 ^ i : ℤ) : ℤ) : ℝ) / (3 ^ m : ℕ)) := by
      have hk_pow : ((3 ^ k : ℕ) : ℝ) = ((3 ^ j : ℝ) * ((3 ^ m : ℕ) : ℝ)) := by
        rw [← hjm, pow_add]; push_cast; ring
      have ha_cast : (a : ℝ) = (3 ^ j : ℝ) * (a' : ℝ) := by exact_mod_cast ha_mul
      rw [ha_cast, hk_pow]
      push_cast
      field_simp [h3j_ne]
    rw [harg, stdExp_div_eq_stdAddChar]
    dsimp [f]
    congr 1
    push_cast
    ring
  have hf_per (i : ℕ) : f (i + T) = f i := by
    dsimp [f]
    have hT_eq : T = 2 * 3 ^ (m - 1) := rfl
    have hord : (2 : ZMod (3 ^ m)) ^ T = 1 := by
      rw [hT_eq, ← ZMod.orderOf_two_zmod_three_pow (by omega : 1 ≤ m), pow_orderOf_eq_one]
    rw [pow_add, hord, mul_one]
  have hlog3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hfactor : 1 + ((m - 1 : ℕ) : ℝ) * Real.log 3 ≤ 2 * (k : ℝ) := by
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hmn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : (m : ℝ) ≤ k := by exact_mod_cast hm_le
    nlinarith
  have hsqrt_le : Real.sqrt ((3 ^ m : ℕ) : ℝ) ≤ Real.sqrt (3 ^ k) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) hm_le)
  have hfinal (L' : ℕ) (hL' : L' < T) :
      ‖∑ i ∈ Finset.range L', f i‖ ≤ 2 * Real.sqrt (3 ^ k) * k := by
    have hrem := norm_sum_range_stdAddChar_pow_two_lt_period_le hm2 ha'_gcd hL'
    calc ‖∑ i ∈ Finset.range L', f i‖
        ≤ Real.sqrt ((3 ^ m : ℕ) : ℝ) * (1 + ((m - 1 : ℕ) : ℝ) * Real.log 3) := hrem
      _ ≤ Real.sqrt (3 ^ k) * (2 * (k : ℝ)) :=
          mul_le_mul hsqrt_le hfactor (by positivity) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (3 ^ k) * k := by ring
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i)]
  rcases eq_or_ne j 0 with hj0 | _
  · have hTk : T = 2 * 3 ^ (k - 1) := by dsimp [T, m]; rw [hj0, Nat.sub_zero]
    have hLT : L ≤ T := hTk ▸ hL
    rcases hLT.lt_or_eq with hlt | rfl
    · exact hfinal L hlt
    · rw [sum_range_stdAddChar_pow_two_eq_zero hm2 ha'_gcd, norm_zero]
      positivity
  · have hsplit : ∑ i ∈ Finset.range L, f i = ∑ i ∈ Finset.range (L % T), f i := by
      conv_lhs => rw [← Nat.div_add_mod L T]
      rw [sum_range_periodic f hf_per (L / T) (L % T),
        sum_range_stdAddChar_pow_two_eq_zero hm2 ha'_gcd, nsmul_zero, zero_add]
    rw [hsplit]
    exact hfinal (L % T) (Nat.mod_lt L hT_pos)

/-- **Korobov exponential-sum bound modulo $3^k$** (`Complex.exp` form): whenever
$\gcd(a, 3^k) \le 3^{k - 2}$ and $L \le 2 \cdot 3^{k - 1}$,
$\left\lVert \sum_{i < L} \exp(2\pi i\, a \cdot 2^i / 3^k) \right\rVert \le 2 \sqrt{3^k}\,k$. -/
theorem norm_sum_exp_pow_two_zmod_three_pow_le {k : ℕ} {a : ℤ} {L : ℕ}
    (ha : (Int.gcd a (3 ^ k) : ℝ) ≤ (3 : ℝ) ^ ((k : ℤ) - 2))
    (hL : L ≤ 2 * 3 ^ (k - 1)) :
    ‖∑ i ∈ Finset.range L,
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (2 ^ i : ℕ) / (3 ^ k : ℕ)))‖ ≤
      2 * Real.sqrt (3 ^ k) * k := by
  have heq :
      ∑ i ∈ Finset.range L,
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (2 ^ i : ℕ) / (3 ^ k : ℕ))) =
        ∑ i ∈ Finset.range L, stdExp ((a : ℝ) * (2 ^ i : ℕ) / (3 ^ k : ℕ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stdExp_def]
    congr 1
    push_cast
    ring
  rw [heq]
  exact norm_sum_stdExp_pow_two_three_pow_le ha hL

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), g i = ∑ r ∈ Finset.range n, (g (2 * r) + g (2 * r + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    abel

/-- Counterexample to the unrestricted intermediate Erdős–Turán harmonic bound: for every
$k \ge 3$, setting $a = 3^{k - 2}$, $x = 3 \in [1, 3^k]$, and $L = 2 \cdot 3^{k - 1}$ satisfies
$\gcd(a, 3^k) \le 3^{k - 2}$ and $L \le 2 \cdot 3^{k - 1}$, while
$(L - 1) / 2 \le \left\lVert \sum_{i < L} e(a x \cdot 2^i / 3^k) \right\rVert$. -/
theorem exists_korobov_erdosTuran_intermediate_counterexample {k : ℕ} (hk : 3 ≤ k) :
    ∃ (a : ℤ) (x L : ℕ),
      (Int.gcd a (3 ^ k) : ℝ) ≤ (3 : ℝ) ^ ((k : ℤ) - 2) ∧
        L ≤ 2 * 3 ^ (k - 1) ∧
        x ∈ Finset.Icc 1 (3 ^ k) ∧
        (L - 1 : ℝ) / 2 ≤
          ‖∑ i ∈ Finset.range L,
            stdExp (((a * (x : ℤ) : ℤ) : ℝ) * (2 ^ i : ℕ) / (3 ^ k : ℕ))‖ := by
  refine ⟨(3 ^ (k - 2) : ℤ), 3, 2 * 3 ^ (k - 1), ?_, le_rfl, ?_, ?_⟩
  · have hgcd : Int.gcd (3 ^ (k - 2) : ℤ) (3 ^ k : ℕ) = 3 ^ (k - 2) := by
      have hdvd : 3 ^ (k - 2) ∣ 3 ^ k := pow_dvd_pow 3 (by omega)
      have hnat1 : ((3 ^ (k - 2) : ℤ)).natAbs = 3 ^ (k - 2) := by norm_cast
      have hnat2 : (((3 ^ k : ℕ) : ℤ)).natAbs = 3 ^ k := by norm_cast
      rw [Int.gcd_def, hnat1, hnat2, Nat.gcd_eq_left hdvd]
    have hcast : ((3 ^ (k - 2) : ℕ) : ℝ) = (3 : ℝ) ^ ((k : ℤ) - 2) := by
      rw [show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega, zpow_natCast, Nat.cast_pow]
      norm_num
    rw [show (Int.gcd (3 ^ (k - 2) : ℤ) (3 ^ k) : ℝ) =
      (Int.gcd (3 ^ (k - 2) : ℤ) (3 ^ k : ℕ) : ℝ) by norm_cast, hgcd, hcast]
  · refine Finset.mem_Icc.mpr ⟨by norm_num, ?_⟩
    exact le_trans (by decide : 3 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 3) hk)
  · have hpair_eq : ZMod.stdAddChar (1 : ZMod 3) + ZMod.stdAddChar (2 : ZMod 3) = -1 := by
      have h0 : ∑ y : ZMod 3, ZMod.stdAddChar (y * 1) = 0 := by
        rw [AddChar.sum_mulShift 1 (ZMod.isPrimitive_stdAddChar 3)]
        simp
      have hsum3 : (∑ y : ZMod 3, ZMod.stdAddChar (y * 1)) =
          ZMod.stdAddChar (0 : ZMod 3) + ZMod.stdAddChar (1 : ZMod 3) +
            ZMod.stdAddChar (2 : ZMod 3) := by
        calc (∑ y : ZMod 3, ZMod.stdAddChar (y * 1))
            = ∑ i ∈ Finset.range 3, ZMod.stdAddChar ((i : ZMod 3) * 1) := by
              refine Finset.sum_nbij ZMod.val (fun y _ ↦ Finset.mem_coe.mpr
                (Finset.mem_range.mpr (ZMod.val_lt y)))
                (fun _ _ _ _ h ↦ ZMod.val_injective 3 h) ?_ ?_
              · intro i hi
                exact ⟨(i : ZMod 3), Finset.mem_coe.mpr (Finset.mem_univ _),
                  ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hi))⟩
              · intro y _; rw [ZMod.natCast_zmod_val]
          _ = ZMod.stdAddChar (0 : ZMod 3) + ZMod.stdAddChar (1 : ZMod 3) +
                ZMod.stdAddChar (2 : ZMod 3) := by
              simp [Finset.sum_range_succ, add_assoc]
      rw [hsum3, AddChar.map_zero_eq_one] at h0
      exact eq_neg_of_add_eq_zero_right (by linear_combination h0)
    have hpow_even (r : ℕ) : (2 : ZMod 3) ^ (2 * r) = 1 := by
      rw [pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
    have hpow_odd (r : ℕ) : (2 : ZMod 3) ^ (2 * r + 1) = 2 := by
      rw [pow_succ, hpow_even, one_mul]
    have hterm (i : ℕ) :
        stdExp (((((3 ^ (k - 2) : ℤ) * ((3 : ℕ) : ℤ) : ℤ) : ℝ) * (2 ^ i : ℕ) / (3 ^ k : ℕ))) =
          ZMod.stdAddChar ((2 : ZMod 3) ^ i) := by
      have hnum : (3 ^ (k - 2) : ℤ) * ((3 : ℕ) : ℤ) = (3 ^ (k - 1) : ℕ) := by
        rw [show (3 ^ (k - 2) : ℤ) = ((3 ^ (k - 2) : ℕ) : ℤ) by norm_cast,
          ← Int.natCast_mul, ← pow_succ, show k - 2 + 1 = k - 1 by omega]
      have hden : (3 ^ k : ℕ) = 3 ^ (k - 1) * 3 := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      have h3k1_ne : ((3 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have harg : (((3 ^ (k - 2) : ℤ) * ((3 : ℕ) : ℤ) : ℤ) : ℝ) * (2 ^ i : ℕ) / (3 ^ k : ℕ) =
          (((2 ^ i : ℕ) : ℤ) : ℝ) / (3 : ℕ) := by
        rw [hnum, hden]
        push_cast
        field_simp [h3k1_ne]
      rw [harg, stdExp_div_eq_stdAddChar]
      simp
    have hsum_val :
        ∑ i ∈ Finset.range (2 * 3 ^ (k - 1)),
            stdExp (((((3 ^ (k - 2) : ℤ) * ((3 : ℕ) : ℤ) : ℤ) : ℝ) *
              (2 ^ i : ℕ) / (3 ^ k : ℕ))) =
          -(3 ^ (k - 1) : ℂ) := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, sum_range_two_mul]
      have hpair (r : ℕ) :
          ZMod.stdAddChar ((2 : ZMod 3) ^ (2 * r)) +
            ZMod.stdAddChar ((2 : ZMod 3) ^ (2 * r + 1)) = -1 := by
        rw [hpow_even, hpow_odd]
        exact hpair_eq
      simp [hpair]
    rw [hsum_val, norm_neg, Complex.norm_pow, Complex.norm_ofNat]
    push_cast
    linarith

private lemma mod_three_pow_two_parity (i : ℕ) :
    ((2 ^ i : ℤ) % 3) = if Even i then 1 else 2 := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Int.mul_emod, ih]
    rcases Nat.even_or_odd n with hn | hn
    · have h1 : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr (hn.add_one)
      simp [hn, h1]
    · have h0 : ¬ Even n := Nat.not_even_iff_odd.mpr hn
      have h1 : Even (n + 1) := hn.add_one
      simp [h0, h1]

/-- Exact half-density count on the half-open middle third when $a = 3^{k - 1}$ ($k \ge 2$) and
$L = 6 q$: the residues $(a \cdot 2^i) \bmod 3^k$ lie in $(3^{k - 1}, 2 \cdot 3^{k - 1}]$ on
precisely the odd indices $i < 6 q$, giving $3 q = L / 2$ hits. -/
theorem card_filter_pow_two_mod_three_pow_of_exact_pred {k : ℕ} (hk : 2 ≤ k) (q : ℕ) :
    ((Finset.range (6 * q)).filter fun i ↦
      (((3 ^ (k - 1) : ℤ) * (2 ^ i : ℤ)) % (3 ^ k : ℤ)) ∈
        Set.Ioc (3 ^ (k - 1) : ℤ) (2 * 3 ^ (k - 1))).card = 3 * q := by
  have hk_pow : (3 ^ k : ℤ) = (3 ^ (k - 1) : ℤ) * 3 := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hpos : (0 : ℤ) < (3 ^ (k - 1) : ℤ) := pow_pos (by norm_num) _
  have hiff (i : ℕ) :
      (((3 ^ (k - 1) : ℤ) * (2 ^ i : ℤ)) % (3 ^ k : ℤ)) ∈
          Set.Ioc (3 ^ (k - 1) : ℤ) (2 * 3 ^ (k - 1)) ↔ Odd i := by
    rw [hk_pow, Int.mul_emod_mul_of_pos _ _ hpos, mod_three_pow_two_parity]
    rcases Nat.even_or_odd i with he | ho
    · simp only [he, ↓reduceIte, mul_one, Set.mem_Ioc, lt_self_iff_false, false_and, false_iff,
        Nat.not_odd_iff_even]
    · have hne : ¬ Even i := Nat.not_even_iff_odd.mpr ho
      simp only [hne, ↓reduceIte, Set.mem_Ioc]
      exact ⟨fun _ ↦ ho, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  have hfilt :
      (Finset.range (6 * q)).filter (fun i ↦
        (((3 ^ (k - 1) : ℤ) * (2 ^ i : ℤ)) % (3 ^ k : ℤ)) ∈
          Set.Ioc (3 ^ (k - 1) : ℤ) (2 * 3 ^ (k - 1))) =
        (Finset.range (2 * (3 * q))).filter Odd := by
    rw [show 2 * (3 * q) = 6 * q by ring]
    exact Finset.filter_congr fun i _ ↦ hiff i
  rw [hfilt]
  suffices h : ∀ n : ℕ, ((Finset.range (2 * n)).filter Odd).card = n from h (3 * q)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.range_add_one, Finset.range_add_one, Finset.filter_insert,
      Finset.filter_insert]
    have h1 : ¬ Odd (2 * n) := Nat.not_odd_iff_even.mpr (even_two_mul n)
    have h2 : Odd (2 * n + 1) := odd_two_mul_add_one n
    rw [ite_eq_right h1, ite_eq_left h2, Finset.card_insert_of_notMem (by simp), ih]

private lemma card_range_three_mul_filter_not_dvd (M : ℕ) :
    ((Finset.range (3 * M)).filter fun r ↦ ¬ 3 ∣ r).card = 2 * M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.mul_succ, Finset.range_add_one, Finset.range_add_one, Finset.range_add_one,
      Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
    have h0 : ¬ (¬ 3 ∣ 3 * M) := not_not.mpr (dvd_mul_right 3 M)
    have h1 : ¬ 3 ∣ 3 * M + 1 := by omega
    have h2 : ¬ 3 ∣ 3 * M + 2 := by omega
    rw [ite_eq_right h0, ite_eq_left h1, ite_eq_left h2, Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), ih]
    ring

private lemma fract_mul_pow_two_div_three_pow {m : ℕ} (c' : ℤ) (i : ℕ) :
    Int.fract (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)) =
      (((c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ) : ℤ) : ℝ) / (3 ^ m : ℕ) := by
  let r : ℤ := (c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ)
  have h3m_pos : (0 : ℤ) < (3 ^ m : ℤ) := pow_pos (by norm_num) m
  have hr0 : 0 ≤ r := Int.emod_nonneg _ h3m_pos.ne'
  have hrm : r < (3 ^ m : ℤ) := Int.emod_lt_of_pos _ h3m_pos
  have hid : (c' * (2 ^ i : ℤ) : ℤ) =
      (3 ^ m : ℤ) * (c' * (2 ^ i : ℤ) / (3 ^ m : ℤ)) + r := (Int.mul_ediv_add_emod _ _).symm
  have hidR : (c' : ℝ) * (2 ^ i : ℕ) =
      ((3 ^ m : ℕ) : ℝ) * ((c' * (2 ^ i : ℤ) / (3 ^ m : ℤ) : ℤ) : ℝ) + (r : ℝ) := by
    exact_mod_cast hid
  have h3m_ne : ((3 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  have hdiv : ((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ) =
      ((c' * (2 ^ i : ℤ) / (3 ^ m : ℤ) : ℤ) : ℝ) + (r : ℝ) / (3 ^ m : ℕ) := by
    rw [hidR]
    field_simp [h3m_ne]
  rw [hdiv, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr
    ⟨div_nonneg (by exact_mod_cast hr0) (by positivity),
      (div_lt_one (by positivity)).mpr (by exact_mod_cast hrm)⟩

private lemma mod_three_pow_not_dvd_three {m : ℕ} (hm : 1 ≤ m) {c' : ℤ}
    (hc' : Int.gcd c' (3 ^ m : ℕ) = 1) (i : ℕ) :
    ¬ (3 : ℤ) ∣ ((c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ)) := by
  intro h3r
  have h3m_dvd : (3 : ℤ) ∣ (3 ^ m : ℤ) := dvd_pow_self 3 (by omega)
  have hid : (3 ^ m : ℤ) * (c' * (2 ^ i : ℤ) / (3 ^ m : ℤ)) +
      (c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ) = c' * (2 ^ i : ℤ) := Int.mul_ediv_add_emod _ _
  have h3_prod : (3 : ℤ) ∣ c' * (2 ^ i : ℤ) := by
    rw [← hid]
    exact dvd_add (dvd_mul_of_dvd_left h3m_dvd _) h3r
  have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
  rcases hp3.dvd_or_dvd h3_prod with h3c' | h3_2i
  · have hm0 : m ≠ 0 := by omega
    have h3gcd : 3 ∣ Int.gcd c' (3 ^ m : ℕ) := by
      rw [Int.gcd_def]
      exact Nat.dvd_gcd (Int.natCast_dvd.mp h3c') (by simpa using hm0)
    rw [hc'] at h3gcd
    omega
  · exact not_dvd_three_pow_two i h3_2i

private lemma fract_mem_Ioo_middleThird_iff_mod_Ioo {m : ℕ} (hm : 1 ≤ m) (c' : ℤ)
    (i : ℕ) :
    Int.fract (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)) ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) ↔
      (c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ) ∈
        Set.Ioo ((3 ^ (m - 1) : ℕ) : ℤ) (2 * ((3 ^ (m - 1) : ℕ) : ℤ)) := by
  rw [fract_mul_pow_two_div_three_pow c' i, Set.mem_Ioo, Set.mem_Ioo]
  have h3m_eq : ((3 ^ m : ℕ) : ℝ) = 3 * ((3 ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast three_pow_eq_three_mul hm
  have h3m1_pos : (0 : ℝ) < ((3 ^ (m - 1) : ℕ) : ℝ) := by positivity
  let r : ℤ := (c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ)
  rw [h3m_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hr1 : ((3 ^ (m - 1) : ℕ) : ℝ) < (r : ℝ) := by
      rw [lt_div_iff₀ (by positivity)] at h1; linarith
    have hr2 : (r : ℝ) < 2 * ((3 ^ (m - 1) : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity)] at h2; linarith
    exact ⟨by exact_mod_cast hr1, by exact_mod_cast hr2⟩
  · rintro ⟨h1, h2⟩
    have hr1 : ((3 ^ (m - 1) : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast h1
    have hr2 : (r : ℝ) < 2 * ((3 ^ (m - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
      (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

private lemma card_period_pow_two_mem_Ioo {m : ℕ} (hm : 2 ≤ m) {c' : ℤ}
    (hc' : Int.gcd c' (3 ^ m : ℕ) = 1) :
    ((Finset.range (2 * 3 ^ (m - 1))).filter fun i ↦
        Int.fract (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)) ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)).card =
      2 * 3 ^ (m - 2) := by
  let T : ℕ := 2 * 3 ^ (m - 1)
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have : NeZero T := ⟨mul_ne_zero two_ne_zero (pow_ne_zero _ (by decide))⟩
  let e := zmodUnitTwoMulEquiv (by omega : 1 ≤ m)
  let uc' : (ZMod (3 ^ m))ˣ := ZMod.unitOfIsCoprime c' (by
    rw [Int.isCoprime_iff_gcd_eq_one]; simpa only [Int.natCast_pow] using hc')
  have hfilt_eq :
      ((Finset.range T).filter fun i ↦
          Int.fract (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)) ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)).card =
        ((Finset.Ioo (3 ^ (m - 1)) (2 * 3 ^ (m - 1))).filter (fun r ↦ ¬ 3 ∣ r)).card := by
    refine Finset.card_bij
      (fun i _ ↦ ((c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ)).toNat) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have hmem := (fract_mem_Ioo_middleThird_iff_mod_Ioo (by omega : 1 ≤ m) c' i).mp hi.2
      simp only [Set.mem_Ioo] at hmem
      have h3m_pos : (0 : ℤ) < (3 ^ m : ℤ) := pow_pos (by norm_num) m
      have htoNat : (((c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ)).toNat : ℤ) =
          (c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ h3m_pos.ne')
      have hlo : 3 ^ (m - 1) < ((c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ)).toNat :=
        Int.ofNat_lt.mp (by rw [htoNat]; simpa only [Int.natCast_pow, Int.cast_ofNat] using hmem.1)
      have hhi : ((c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ)).toNat < 2 * 3 ^ (m - 1) :=
        Int.ofNat_lt.mp (by
          rw [Int.natCast_mul]
          simpa only [Nat.cast_ofNat] using
            (show (((c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ)).toNat : ℤ) < 2 * ((3 ^ (m - 1) : ℕ) : ℤ)
              by rw [htoNat]; simpa only [Int.natCast_pow, Int.cast_ofNat] using hmem.2))
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo, hhi⟩, fun hdvd3 ↦ ?_⟩
      apply mod_three_pow_not_dvd_three (by omega : 1 ≤ m) hc' i
      rw [← htoNat]
      exact Int.natCast_dvd_natCast.mpr hdvd3
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      have h3m_pos : (0 : ℤ) < (3 ^ m : ℤ) := pow_pos (by norm_num) m
      have hmod1 : (c' * (2 ^ i₁ : ℤ)) % (3 ^ m : ℤ) = (c' * (2 ^ i₂ : ℤ)) % (3 ^ m : ℤ) := by
        have h1 := Int.toNat_of_nonneg (Int.emod_nonneg (c' * (2 ^ i₁ : ℤ)) h3m_pos.ne')
        have h2 := Int.toNat_of_nonneg (Int.emod_nonneg (c' * (2 ^ i₂ : ℤ)) h3m_pos.ne')
        omega
      have hzmod : ((c' * (2 ^ i₁ : ℤ) : ℤ) : ZMod (3 ^ m)) =
          ((c' * (2 ^ i₂ : ℤ) : ℤ) : ZMod (3 ^ m)) :=
        (ZMod.intCast_eq_intCast_iff' _ _ _).mpr hmod1
      have hunit_eq : uc' * ZMod.unitTwo m ^ i₁ = uc' * ZMod.unitTwo m ^ i₂ := by
        ext; simpa [uc', ZMod.coe_unitTwo] using hzmod
      have he' := congrArg e.symm (mul_left_cancel hunit_eq)
      dsimp [e] at he'
      rw [zmodUnitTwoMulEquiv_symm_apply_pow (by omega : 1 ≤ m) i₁,
        zmodUnitTwoMulEquiv_symm_apply_pow (by omega : 1 ≤ m) i₂] at he'
      have hmodeq := (ZMod.natCast_eq_natCast_iff' i₁ i₂ T).mp (Multiplicative.ofAdd.injective he')
      rwa [Nat.mod_eq_of_lt hi₁.1, Nat.mod_eq_of_lt hi₂.1] at hmodeq
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hr
      have h3m_eq : 3 ^ m = 3 * 3 ^ (m - 1) := three_pow_eq_three_mul (by omega : 1 ≤ m)
      have hr_lt : r < 3 ^ m := by omega
      have hrcop : r.Coprime (3 ^ m) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hr.2 |>.symm.pow_right m
      let ur : (ZMod (3 ^ m))ˣ := ZMod.unitOfCoprime r hrcop
      let w : (ZMod (3 ^ m))ˣ := uc'⁻¹ * ur
      let k : ZMod T := (e.symm w).toAdd
      have hk : ZMod.unitTwo m ^ k.val = w := by
        have h1 := zmodUnitTwoMulEquiv_apply_ofAdd (by omega : 1 ≤ m) k.val
        rw [ZMod.natCast_zmod_val] at h1
        simpa [k, e] using h1.symm.trans (e.apply_symm_apply w)
      have hprod_u : uc' * ZMod.unitTwo m ^ k.val = ur := by rw [hk]; simp [w]
      have hcast_eq : ((c' * (2 ^ k.val : ℤ) : ℤ) : ZMod (3 ^ m)) = (r : ZMod (3 ^ m)) := by
        have h := congrArg (Units.val : (ZMod (3 ^ m))ˣ → ZMod (3 ^ m)) hprod_u
        simpa [uc', ur, ZMod.coe_unitTwo] using h
      have hmod_eq : (c' * (2 ^ k.val : ℤ)) % (3 ^ m : ℤ) = (r : ℤ) := by
        have h1 := (ZMod.intCast_eq_intCast_iff' (c' * (2 ^ k.val : ℤ)) (r : ℤ) (3 ^ m)).mp
          (by simpa using hcast_eq)
        rwa [Int.emod_eq_of_lt (Int.natCast_nonneg r) (by exact_mod_cast hr_lt)] at h1
      refine ⟨k.val, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.val_lt,
        (fract_mem_Ioo_middleThird_iff_mod_Ioo (by omega : 1 ≤ m) c' k.val).mpr ?_⟩), ?_⟩
      · rw [hmod_eq, Set.mem_Ioo]
        exact ⟨by exact_mod_cast hr.1.1, by exact_mod_cast hr.1.2⟩
      · rw [hmod_eq, Int.toNat_natCast]
  rw [hfilt_eq]
  have hIco_eq :
      (Finset.Ioo (3 ^ (m - 1)) (2 * 3 ^ (m - 1))).filter (fun r ↦ ¬ 3 ∣ r) =
        (Finset.Ico (3 ^ (m - 1)) (2 * 3 ^ (m - 1))).filter (fun r ↦ ¬ 3 ∣ r) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1.le, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨?_, h2⟩, h3⟩⟩
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exfalso; exact h3 (dvd_pow_self 3 (by omega))
    · exact hlt
  have hshift_eq :
      ((Finset.Ico (3 ^ (m - 1)) (2 * 3 ^ (m - 1))).filter (fun r ↦ ¬ 3 ∣ r)).card =
        ((Finset.range (3 * 3 ^ (m - 2))).filter (fun t ↦ ¬ 3 ∣ t)).card := by
    have h3m1 : 3 ^ (m - 1) = 3 * 3 ^ (m - 2) := three_pow_eq_three_mul (by omega : 1 ≤ m - 1)
    have h3_dvd : 3 ∣ 3 ^ (m - 1) := dvd_pow_self 3 (by omega)
    refine Finset.card_bij (fun r _ ↦ r - 3 ^ (m - 1)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ico] at hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun hdvd ↦ ?_⟩
      exact hr.2 (by rw [← Nat.add_sub_of_le hr.1.1]; exact dvd_add h3_dvd hdvd)
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hr₁ hr₂
      omega
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨t + 3 ^ (m - 1), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, fun hdvd ↦ ht.2 ?_⟩), by omega⟩
      exact (Nat.dvd_add_left h3_dvd).mp hdvd
  rw [hIco_eq, hshift_eq, card_range_three_mul_filter_not_dvd]

private lemma middleThird_bad_harmonics_le {m L' : ℕ} (hm : 2 ≤ m) (c' : ℤ)
    (hL' : L' < 2 * 3 ^ (m - 1)) :
    (∑ x ∈ (Finset.Icc (1 : ℕ) (3 ^ m)).filter (fun x ↦ 3 ^ (m - 1) ∣ x),
      (1 / (x : ℝ)) *
        ‖∑ i ∈ Finset.range L',
          stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖) ≤ 6 := by
  let bad : Finset ℕ := (Finset.Icc (1 : ℕ) (3 ^ m)).filter (fun x ↦ 3 ^ (m - 1) ∣ x)
  have hbad_sub : bad ⊆ (Finset.Icc 1 3).image (fun y ↦ 3 ^ (m - 1) * y) := by
    intro x hx
    simp only [bad, Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx.2 with ⟨y, rfl⟩
    have h3m_eq : 3 ^ m = 3 ^ (m - 1) * 3 := by
      rw [mul_comm]; exact three_pow_eq_three_mul (by omega : 1 ≤ m)
    have h3m1_pos : 0 < 3 ^ (m - 1) := pow_pos (by decide : 0 < 3) _
    have hy1 : 1 ≤ y := Nat.pos_of_ne_zero fun hy0 ↦ by rw [hy0, mul_zero] at hx; omega
    have hy3 : y ≤ 3 := (mul_le_mul_iff_right₀ h3m1_pos).mp (h3m_eq ▸ hx.1.2)
    exact Finset.mem_image.mpr ⟨y, Finset.mem_Icc.mpr ⟨hy1, hy3⟩, rfl⟩
  have hbad_card : bad.card ≤ 3 :=
    (Finset.card_le_card hbad_sub).trans (Finset.card_image_le.trans (by decide))
  have hterm_le : ∀ x ∈ bad,
      (1 / (x : ℝ)) *
        ‖∑ i ∈ Finset.range L',
          stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖ ≤ 2 := by
    intro x hx
    simp only [bad, Finset.mem_filter, Finset.mem_Icc] at hx
    have h3m1_le_x : ((3 ^ (m - 1) : ℕ) : ℝ) ≤ x := by
      exact_mod_cast Nat.le_of_dvd hx.1.1 hx.2
    have h3m1_pos : (0 : ℝ) < ((3 ^ (m - 1) : ℕ) : ℝ) := by positivity
    have hinv_le : (1 / (x : ℝ)) ≤ 1 / ((3 ^ (m - 1) : ℕ) : ℝ) :=
      one_div_le_one_div_of_le h3m1_pos h3m1_le_x
    have hnorm_le :
        ‖∑ i ∈ Finset.range L',
          stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖ ≤
            (2 * 3 ^ (m - 1) : ℝ) := by
      have htri :
          ‖∑ i ∈ Finset.range L',
            stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖ ≤ L' := by
        calc ‖∑ i ∈ Finset.range L',
                stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖
            ≤ ∑ i ∈ Finset.range L',
                ‖stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖ :=
              norm_sum_le _ _
          _ = (L' : ℝ) := by simp
      have hL'R : (L' : ℝ) ≤ ((2 * 3 ^ (m - 1) : ℕ) : ℝ) := by exact_mod_cast hL'.le
      exact htri.trans (by push_cast at hL'R; exact hL'R)
    calc (1 / (x : ℝ)) *
            ‖∑ i ∈ Finset.range L',
              stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖
        ≤ (1 / ((3 ^ (m - 1) : ℕ) : ℝ)) * (2 * 3 ^ (m - 1) : ℝ) :=
          mul_le_mul hinv_le hnorm_le (norm_nonneg _) (by positivity)
      _ = 2 := by push_cast; field_simp [h3m1_pos.ne']
  calc (∑ x ∈ bad,
          (1 / (x : ℝ)) *
            ‖∑ i ∈ Finset.range L',
              stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖)
      ≤ ∑ _x ∈ bad, (2 : ℝ) := Finset.sum_le_sum hterm_le
    _ = (bad.card : ℝ) * 2 := by simp
    _ ≤ 3 * 2 := by gcongr; exact_mod_cast hbad_card
    _ = 6 := by norm_num

private lemma middleThird_good_harmonics_le {m L' : ℕ} (hm : 2 ≤ m) {c' : ℤ}
    (hc' : Int.gcd c' (3 ^ m : ℕ) = 1) (hL' : L' < 2 * 3 ^ (m - 1)) :
    (∑ x ∈ (Finset.Icc (1 : ℕ) (3 ^ m)).filter (fun x ↦ ¬ 3 ^ (m - 1) ∣ x),
      (1 / (x : ℝ)) *
        ‖∑ i ∈ Finset.range L',
          stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖) ≤
      5 * Real.sqrt (3 ^ m) * (m : ℝ) ^ 2 := by
  let good : Finset ℕ := (Finset.Icc (1 : ℕ) (3 ^ m)).filter (fun x ↦ ¬ 3 ^ (m - 1) ∣ x)
  have hterm_le : ∀ x ∈ good,
      ‖∑ i ∈ Finset.range L',
          stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖ ≤
        2 * Real.sqrt (3 ^ m) * m := by
    intro x hx
    simp only [good, Finset.mem_filter, Finset.mem_Icc] at hx
    have heq_sum :
        ∑ i ∈ Finset.range L',
            stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ))) =
          ∑ i ∈ Finset.range L',
            stdExp (((c' * (x : ℤ) : ℤ) : ℝ) * (2 ^ i : ℕ) / (3 ^ m : ℕ)) :=
      Finset.sum_congr rfl fun i _ ↦ by push_cast; ring_nf
    rw [heq_sum]
    have hgcd_x : Int.gcd (c' * (x : ℤ)) (3 ^ m : ℕ) = Nat.gcd x (3 ^ m) := by
      have hcop : Nat.Coprime c'.natAbs (3 ^ m) := by simpa [Int.gcd_def] using hc'
      simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast]
      exact hcop.gcd_mul_left_cancel x
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Nat.gcd_dvd_right x (3 ^ m))
    have hr_lt : r < m - 1 := by
      by_contra hge
      exact hx.2 ((pow_dvd_pow 3 (not_lt.mp hge)).trans (hr ▸ Nat.gcd_dvd_left x (3 ^ m)))
    have hgcd_bound : (Int.gcd (c' * (x : ℤ)) (3 ^ m) : ℝ) ≤ (3 : ℝ) ^ ((m : ℤ) - 2) := by
      have hcast : (3 : ℝ) ^ ((m : ℤ) - 2) = ((3 ^ (m - 2) : ℕ) : ℝ) := by
        rw [show (m : ℤ) - 2 = ((m - 2 : ℕ) : ℤ) by omega, zpow_natCast, Nat.cast_pow]; norm_num
      rw [show (Int.gcd (c' * (x : ℤ)) (3 ^ m) : ℝ) = (Int.gcd (c' * (x : ℤ)) (3 ^ m : ℕ) : ℝ)
        by norm_cast, hgcd_x, hr, hcast]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : r ≤ m - 2)
    exact norm_sum_stdExp_pow_two_three_pow_le hgcd_bound hL'.le
  have hsum_good :
      (∑ x ∈ good,
        (1 / (x : ℝ)) *
          ‖∑ i ∈ Finset.range L',
            stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖) ≤
        (∑ x ∈ Finset.Icc (1 : ℕ) (3 ^ m), (x : ℝ)⁻¹) * (2 * Real.sqrt (3 ^ m) * m) := by
    calc (∑ x ∈ good,
            (1 / (x : ℝ)) *
              ‖∑ i ∈ Finset.range L',
                stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖)
        ≤ ∑ x ∈ good, (x : ℝ)⁻¹ * (2 * Real.sqrt (3 ^ m) * m) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rw [one_div]
          exact mul_le_mul_of_nonneg_left (hterm_le x hx) (by positivity)
      _ = (∑ x ∈ good, (x : ℝ)⁻¹) * (2 * Real.sqrt (3 ^ m) * m) := by rw [← Finset.sum_mul]
      _ ≤ (∑ x ∈ Finset.Icc (1 : ℕ) (3 ^ m), (x : ℝ)⁻¹) * (2 * Real.sqrt (3 ^ m) * m) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity)
            (by positivity)
  have hharm : ∑ x ∈ Finset.Icc (1 : ℕ) (3 ^ m), (x : ℝ)⁻¹ ≤ (5 / 2 : ℝ) * (m : ℝ) := by
    have h1 := sum_Icc_inv_le_one_add_log (Nat.one_le_pow m 3 (by decide))
    have hlog3 : Real.log 3 ≤ 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    rw [Nat.cast_pow, Real.log_pow] at h1
    push_cast at h1
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  calc (∑ x ∈ good,
          (1 / (x : ℝ)) *
            ‖∑ i ∈ Finset.range L',
              stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖)
      ≤ ((5 / 2 : ℝ) * (m : ℝ)) * (2 * Real.sqrt (3 ^ m) * m) :=
        hsum_good.trans (mul_le_mul_of_nonneg_right hharm (by positivity))
    _ = 5 * Real.sqrt (3 ^ m) * (m : ℝ) ^ 2 := by ring

private lemma mod_three_pow_mem_Icc_iff_fract_Ioo {k j m : ℕ} (hm : 2 ≤ m) (hjm : j + m = k)
    {c c' : ℤ} (hc_mul : c = (3 ^ j : ℤ) * c') (hc'_gcd : Int.gcd c' (3 ^ m : ℕ) = 1) (i : ℕ) :
    ((c * (2 ^ i : ℤ)) % (3 ^ k : ℤ)) ∈ Set.Icc (3 ^ (k - 1) : ℤ) (2 * 3 ^ (k - 1)) ↔
      Int.fract (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)) ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
  have h3j_pos : (0 : ℤ) < (3 ^ j : ℤ) := pow_pos (by norm_num) j
  let r : ℤ := (c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ)
  have h3k_eq : (3 ^ k : ℤ) = (3 ^ j : ℤ) * (3 ^ m : ℤ) := by rw [← pow_add, hjm]
  have h3k1_eq : (3 ^ (k - 1) : ℤ) = (3 ^ j : ℤ) * (3 ^ (m - 1) : ℤ) := by
    rw [← pow_add, show j + (m - 1) = k - 1 by omega]
  have hmod_mul : (c * (2 ^ i : ℤ)) % (3 ^ k : ℤ) = (3 ^ j : ℤ) * r := by
    rw [hc_mul, mul_assoc, h3k_eq, Int.mul_emod_mul_of_pos _ _ h3j_pos]
  have hr_not_dvd3 : ¬ (3 : ℤ) ∣ r := mod_three_pow_not_dvd_three (by omega : 1 ≤ m) hc'_gcd i
  have h3_dvd_m1 : (3 : ℤ) ∣ (3 ^ (m - 1) : ℤ) := dvd_pow_self 3 (by omega)
  rw [fract_mem_Ioo_middleThird_iff_mod_Ioo (by omega : 1 ≤ m) c' i, Set.mem_Icc, hmod_mul,
    h3k1_eq, mul_left_comm (2 : ℤ) (3 ^ j) (3 ^ (m - 1)), mul_le_mul_iff_right₀ h3j_pos,
    mul_le_mul_iff_right₀ h3j_pos, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    have hne1 : (3 ^ (m - 1) : ℤ) ≠ r := fun heq ↦ hr_not_dvd3 (heq ▸ h3_dvd_m1)
    have hne2 : r ≠ 2 * (3 ^ (m - 1) : ℤ) := fun heq ↦
      hr_not_dvd3 (heq ▸ dvd_mul_of_dvd_right h3_dvd_m1 2)
    exact ⟨by exact_mod_cast lt_of_le_of_ne h1 hne1, by exact_mod_cast lt_of_le_of_ne h2 hne2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2.le⟩

private lemma card_filter_pow_two_mem_middleThird_case_not_dvd {k : ℕ} (hk : 2 ≤ k) {c : ℤ}
    (hc : ¬ (3 ^ k : ℤ) ∣ c) (hc1 : ¬ (3 ^ (k - 1) : ℤ) ∣ c) {L : ℕ}
    (hL : 300 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 < (L : ℝ)) :
    (L : ℝ) / 4 <
      (((Finset.range L).filter fun i ↦
        ((c * (2 ^ i : ℤ)) % (3 ^ k : ℤ)) ∈
          Set.Icc (3 ^ (k - 1) : ℤ) (2 * 3 ^ (k - 1))).card : ℝ) := by
  classical
  have hgcd_dvd : Int.gcd c (3 ^ k : ℕ) ∣ 3 ^ k :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right c (3 ^ k : ℕ))
  obtain ⟨j, hj_le_k, hgcd_eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hgcd_dvd
  have hj_lt : j < k - 1 := by
    by_contra hge
    have hge' : k - 1 ≤ j := not_lt.mp hge
    rcases eq_or_lt_of_le hj_le_k with rfl | hj_lt_k
    · have hd := Int.gcd_dvd_left c (3 ^ j : ℕ)
      rw [hgcd_eq] at hd
      exact hc (by simpa using hd)
    · have hj_eq : j = k - 1 := by omega
      subst hj_eq
      have hd := Int.gcd_dvd_left c (3 ^ k : ℕ)
      rw [hgcd_eq] at hd
      exact hc1 (by simpa using hd)
  let m : ℕ := k - j
  have hm2 : 2 ≤ m := by omega
  have hm_le : m ≤ k := Nat.sub_le k j
  have hjm : j + m = k := by omega
  obtain ⟨hc_mul, hc'_gcd⟩ := int_gcd_div_three_pow (by omega : j ≤ k) hgcd_eq
  let c' : ℤ := c / (3 ^ j : ℤ)
  let P : ℕ → Prop := fun i ↦
    Int.fract (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)) ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)
  have hfilt :
      ((Finset.range L).filter fun i ↦
        ((c * (2 ^ i : ℤ)) % (3 ^ k : ℤ)) ∈
          Set.Icc (3 ^ (k - 1) : ℤ) (2 * 3 ^ (k - 1))).card =
        ((Finset.range L).filter P).card :=
    congrArg Finset.card
      (Finset.filter_congr fun i _ ↦ mod_three_pow_mem_Icc_iff_fract_Ioo hm2 hjm hc_mul hc'_gcd i)
  rw [hfilt]
  let T : ℕ := 2 * 3 ^ (m - 1)
  have hT_pos : 0 < T := mul_pos two_pos (pow_pos (by decide : 0 < 3) _)
  let q : ℕ := L / T
  let L' : ℕ := L % T
  have hL_eq : L = T * q + L' := (Nat.div_add_mod L T).symm
  have hL'_lt : L' < T := Nat.mod_lt L hT_pos
  have hP_per (i : ℕ) : P (i + T) ↔ P i := by
    have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    have hT_eq : T = 2 * 3 ^ (m - 1) := rfl
    have h2T : (2 : ZMod (3 ^ m)) ^ T = 1 := by
      rw [hT_eq, ← ZMod.orderOf_two_zmod_three_pow (by omega : 1 ≤ m), pow_orderOf_eq_one]
    have hmod_eq : (c' * (2 ^ (i + T) : ℤ)) % (3 ^ m : ℤ) =
        (c' * (2 ^ i : ℤ)) % (3 ^ m : ℤ) := by
      refine (ZMod.intCast_eq_intCast_iff' _ _ _).mp ?_
      push_cast
      rw [pow_add, h2T, mul_one]
    dsimp [P]
    rw [fract_mul_pow_two_div_three_pow, fract_mul_pow_two_div_three_pow, hmod_eq]
  have hind_split :
      (((Finset.range L).filter P).card : ℝ) =
        (q : ℝ) * (((Finset.range T).filter P).card : ℝ) +
          (((Finset.range L').filter P).card : ℝ) := by
    let ind : ℕ → ℝ := fun i ↦ if P i then 1 else 0
    have hind_per (i : ℕ) : ind (i + T) = ind i := by simp [ind, hP_per i]
    have hcard_eq (n : ℕ) : (((Finset.range n).filter P).card : ℝ) = ∑ i ∈ Finset.range n, ind i :=
      by simp [ind, Finset.sum_boole]
    rw [hcard_eq L, hcard_eq T, hcard_eq L', hL_eq, sum_range_periodic ind hind_per q L',
      nsmul_eq_mul]
  have hT_card : (((Finset.range T).filter P).card : ℝ) = (T : ℝ) / 3 := by
    rw [card_period_pow_two_mem_Ioo hm2 hc'_gcd]
    have hnat : T = 3 * (2 * 3 ^ (m - 2)) := by
      dsimp [T]
      rw [three_pow_eq_three_mul (by omega : 1 ≤ m - 1), show m - 1 - 1 = m - 2 by omega]
      ring
    have h3 : (T : ℝ) = 3 * ((2 * 3 ^ (m - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hdiff_eq :
      (((Finset.range L).filter P).card : ℝ) - (L : ℝ) / 3 =
        (((Finset.range L').filter P).card : ℝ) - (2 / 3 - 1 / 3 : ℝ) * (L' : ℝ) := by
    have hLR : (L : ℝ) = (T : ℝ) * (q : ℝ) + (L' : ℝ) := by exact_mod_cast hL_eq
    rw [hind_split, hT_card, hLR]
    ring
  have het := abs_card_filter_fract_mem_Ioo_le_erdos_turan (Finset.range L')
    (fun i ↦ ((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)) (a := 1 / 3) (b := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num) (3 ^ m)
  rw [Finset.card_range] at het
  have hlead : (L' : ℝ) / (((3 ^ m : ℕ) : ℝ) + 1) ≤ 2 / 3 := by
    have hL'R : (L' : ℝ) ≤ 2 * ((3 ^ (m - 1) : ℕ) : ℝ) := by exact_mod_cast hL'_lt.le
    have h3m_eq : ((3 ^ m : ℕ) : ℝ) = 3 * ((3 ^ (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast three_pow_eq_three_mul (by omega : 1 ≤ m)
    rw [h3m_eq, div_le_iff₀ (by positivity)]
    linarith
  have hsum_split :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℕ) (3 ^ m)) (fun x ↦ 3 ^ (m - 1) ∣ x)
      (fun x ↦ (1 / (x : ℝ)) *
        ‖∑ i ∈ Finset.range L', stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖)).symm
  have hbad_le := middleThird_bad_harmonics_le hm2 c' hL'_lt
  have hgood_le := middleThird_good_harmonics_le hm2 hc'_gcd hL'_lt
  have hm_sq : (12 : ℝ) ≤ Real.sqrt (3 ^ m) * (m : ℝ) ^ 2 := by
    have h9 : (9 : ℝ) ≤ 3 ^ m := by
      exact_mod_cast (by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hm2)
    have hsqrt3 : 3 ≤ Real.sqrt (3 ^ m) := by
      simpa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using
        Real.sqrt_le_sqrt h9
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    nlinarith
  have hsqrt_k : Real.sqrt (3 ^ m) * (m : ℝ) ^ 2 ≤ Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 := by
    have hs : Real.sqrt (3 ^ m) ≤ Real.sqrt (3 ^ k) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) hm_le)
    exact mul_le_mul hs (pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hm_le) 2)
      (by positivity) (Real.sqrt_nonneg _)
  have herr_bound :
      |(((Finset.range L).filter P).card : ℝ) - (L : ℝ) / 3| < (L : ℝ) / 12 := by
    rw [hdiff_eq]
    have h1 : |(((Finset.range L').filter P).card : ℝ) - (2 / 3 - 1 / 3 : ℝ) * (L' : ℝ)| ≤
        3 * (2 / 3 + 6 + 5 * Real.sqrt (3 ^ m) * (m : ℝ) ^ 2) := by
      have htot :
          (L' : ℝ) / (((3 ^ m : ℕ) : ℝ) + 1) +
            ∑ x ∈ Finset.Icc (1 : ℕ) (3 ^ m),
              (1 / (x : ℝ)) *
                ‖∑ i ∈ Finset.range L',
                  stdExp ((x : ℝ) * (((c' : ℝ) * (2 ^ i : ℕ)) / (3 ^ m : ℕ)))‖ ≤
            2 / 3 + 6 + 5 * Real.sqrt (3 ^ m) * (m : ℝ) ^ 2 := by
        rw [hsum_split]
        linarith [hlead, hbad_le, hgood_le]
      exact het.trans (mul_le_mul_of_nonneg_left htot (by norm_num))
    have h2 : 3 * (2 / 3 + 6 + 5 * Real.sqrt (3 ^ m) * (m : ℝ) ^ 2) ≤
        17 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 := by nlinarith
    have h3 : 17 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 < (L : ℝ) / 12 := by
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hsqrt_pos : 0 < Real.sqrt (3 ^ k) := Real.sqrt_pos.mpr (pow_pos (by norm_num) k)
      have hpos : 0 < Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 := mul_pos hsqrt_pos (sq_pos_of_pos hkR)
      linarith
    exact (h1.trans h2).trans_lt h3
  linarith [(abs_lt.mp herr_bound).1]

/-- **Repaired middle-third lower bound**: for every $k \ge 2$, every integer $c$ not divisible by
$3^k$, and every $L > 300 \sqrt{3^k}\,k^2$, strictly more than $L / 4$ indices $i < L$ satisfy
$(c \cdot 2^i) \bmod 3^k \in [3^{k - 1}, 2 \cdot 3^{k - 1}]$. -/
theorem card_filter_pow_two_mem_middleThird_ge {k : ℕ} (hk : 2 ≤ k) {c : ℤ}
    (hc : ¬ (3 ^ k : ℤ) ∣ c) {L : ℕ}
    (hL : 300 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 < (L : ℝ)) :
    (L : ℝ) / 4 <
      (((Finset.range L).filter fun i ↦
        ((c * (2 ^ i : ℤ)) % (3 ^ k : ℤ)) ∈
          Set.Icc (3 ^ (k - 1) : ℤ) (2 * 3 ^ (k - 1))).card : ℝ) := by
  by_cases hc1 : (3 ^ (k - 1) : ℤ) ∣ c
  · rcases hc1 with ⟨d, rfl⟩
    have h3k_eq : (3 ^ k : ℤ) = (3 ^ (k - 1) : ℤ) * 3 := by
      rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hd3 : ¬ (3 : ℤ) ∣ d := fun h3d ↦ hc (by rw [h3k_eq]; exact mul_dvd_mul_left _ h3d)
    have hall : ∀ i ∈ Finset.range L,
        (((3 ^ (k - 1) : ℤ) * d * (2 ^ i : ℤ)) % (3 ^ k : ℤ)) ∈
          Set.Icc (3 ^ (k - 1) : ℤ) (2 * 3 ^ (k - 1)) := by
      intro i _
      have hpos : (0 : ℤ) < (3 ^ (k - 1) : ℤ) := pow_pos (by norm_num) _
      rw [mul_assoc, h3k_eq, Int.mul_emod_mul_of_pos _ _ hpos]
      have hndvd : ¬ (3 : ℤ) ∣ d * (2 ^ i : ℤ) := by
        intro h3
        have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_three
        rcases hp3.dvd_or_dvd h3 with h | h
        · exact hd3 h
        · exact not_dvd_three_pow_two i h
      have hmod1 : 1 ≤ (d * (2 ^ i : ℤ)) % 3 := by
        have h0 : 0 ≤ (d * (2 ^ i : ℤ)) % 3 := Int.emod_nonneg _ (by decide)
        have hne : (d * (2 ^ i : ℤ)) % 3 ≠ 0 := fun h0' ↦ hndvd (Int.dvd_of_emod_eq_zero h0')
        omega
      have hmod2 : (d * (2 ^ i : ℤ)) % 3 ≤ 2 := by
        have hlt : (d * (2 ^ i : ℤ)) % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
        omega
      exact Set.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
    rw [Finset.filter_true_of_mem hall, Finset.card_range]
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt (3 ^ k) := Real.sqrt_pos.mpr (pow_pos (by norm_num) k)
    have hpos : 0 < 300 * Real.sqrt (3 ^ k) * (k : ℝ) ^ 2 :=
      mul_pos (mul_pos (by norm_num) hsqrt_pos) (sq_pos_of_pos hkR)
    linarith
  · exact card_filter_pow_two_mem_middleThird_case_not_dvd hk hc hc1 hL

end CircleMethod

end Papers.arxiv_2608_08098
