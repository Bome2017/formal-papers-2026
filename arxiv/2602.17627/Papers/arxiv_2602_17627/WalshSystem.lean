module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph D. Lakey, "Towards direct
   $L^2$-bounds for maximal partial sums of Walsh--Fourier series: The case of dyadic partial
   sums", arXiv:2602.17627, https://arxiv.org/abs/2602.17627. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Bitwise

/-!
# Walsh System, Truncated Walsh–Hadamard Matrices, and Dyadic Partial Sums

This module formalizes the Paley–Walsh system on $L^2[0, 1]$, Walsh–Hadamard matrices
$\mathrm{WH}_N$, dyadic step subspaces $\mathcal{D}_N$, linearized Walsh–Fourier partial sum
operators $S_\Phi$, truncated Walsh–Hadamard (TWH) and dyadically truncated Walsh–Hadamard (DTWH)
matrices, column prefix orthogonality, and the dyadic and general uniform $L^2$-bound conjectures
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2602_17627.closedUnitIntervalVolume`,
  `Papers.arxiv_2602_17627.L2UnitInterval`,
  `Papers.arxiv_2602_17627.walshL2Icc`,
  `Papers.arxiv_2602_17627.walshHilbertBasisIcc`: Lebesgue measure on $[0, 1]$, $L^2[0, 1]$,
  and its orthonormal Walsh Hilbert basis.
* `Papers.arxiv_2602_17627.walshFun_two_mul`,
  `Papers.arxiv_2602_17627.walshFun_two_mul_sub_one`,
  `Papers.arxiv_2602_17627.walshFun_two_mul_add_one_left`,
  `Papers.arxiv_2602_17627.walshFun_two_mul_add_one_right`,
  `Papers.arxiv_2602_17627.walshFun_xor`: Paley recursion and bitwise XOR character law.
* `Papers.arxiv_2602_17627.walshHadamard`, `Papers.arxiv_2602_17627.haarRowPlus`,
  `Papers.arxiv_2602_17627.haarRowMinus`, `Papers.arxiv_2602_17627.walshHadamard_succ_top`,
  `Papers.arxiv_2602_17627.walshHadamard_succ_bottom`,
  `Papers.arxiv_2602_17627.opNorm_walshHadamard`: $\mathrm{WH}_N$, Kronecker block recursion,
  symmetry, orthogonality, and unit Euclidean operator norm.
* `Papers.arxiv_2602_17627.dyadicIndicatorL2`, `Papers.arxiv_2602_17627.dyadicStepSubspace`,
  `Papers.arxiv_2602_17627.dyadicStepCoeff`, `Papers.arxiv_2602_17627.dyadicStepFromVec`,
  `Papers.arxiv_2602_17627.dyadicStepSubspace_eq_walsh_span`,
  `Papers.arxiv_2602_17627.dense_iSup_dyadicStepSubspace`: dyadic step subspaces $\mathcal{D}_N$,
  finite Walsh–Fourier transform/inversion, and density in $L^2[0, 1]$.
* `Papers.arxiv_2602_17627.linearizedWalshPartialSum`,
  `Papers.arxiv_2602_17627.truncatedWalshHadamard`,
  `Papers.arxiv_2602_17627.dyadicTruncatedWH`,
  `Papers.arxiv_2602_17627.opNorm_linearizedWalshPartialSum_eq`,
  `Papers.arxiv_2602_17627.opNorm_truncatedWalshHadamard_comp_xorFin`: operators $S_\Phi$, TWH
  and DTWH matrices, exact norm identity $\|S_\Phi\| = \|W_{N, \Phi}\|$, and XOR column invariance.
* `Papers.arxiv_2602_17627.gram_dyadicTruncatedWH_apply`,
  `Papers.arxiv_2602_17627.dyadicTruncatedWH_col_orthogonal_or_eq`,
  `Papers.arxiv_2602_17627.DyadicUniformBoundConjecture`,
  `Papers.arxiv_2602_17627.dyadicUniformBoundConjecture_iff_dtwh`,
  `Papers.arxiv_2602_17627.GeneralUniformBoundConjecture`: DTWH Gram matrix formula, column
  prefix orthogonality, and the dyadic and general uniform $L^2$-bound conjectures.

## Source correspondence

* `\label{sect:walsh}`: `closedUnitIntervalVolume`, `L2UnitInterval`, `walshL2Icc`,
  `walshHilbertBasisIcc`, `MeasureTheory.walshFun_zero`, `walshFun_two_mul`,
  `walshFun_two_mul_sub_one`, `walshFun_two_mul_add_one_left`, `walshFun_two_mul_add_one_right`,
  `walshFun_xor`, `walshHadamard`, `walshHadamard_eq_sample`, `walshHadamard_succ_top`,
  `walshHadamard_succ_bottom`, `opNorm_walshHadamard`, `dyadicStepSubspace`, `dyadicStepCoeff`,
  `dyadicStepFromVec`, `inner_dyadicStepFromVec_walshL2Icc`, `dyadicStepSubspace_eq_walsh_span`,
  `dense_iSup_dyadicStepSubspace`, `walshHadamard_mulVec_transpose_mulVec`.
* `\label{eq:sphi}`: `IsBoundedMeasurableTruncation`, `linearizedWalshPartialSum`,
  `truncatedWalshHadamard`, `dyadicTruncatedWH`, `opNorm_linearizedWalshPartialSum_eq`,
  `opNorm_truncatedWalshHadamard_comp_xorFin`.
* `\label{thm:uniform_bound}`: `IsDyadicStepTruncation`, `dyadicStepNormSet`,
  `dyadicStepNormSet_nonempty`, `DyadicUniformBoundConjecture`,
  `dyadicUniformBoundConjecture_iff_dtwh`.
* `\label{lem:dyadic_orthgonal}`: `walshSign_prefix`, `gram_dyadicTruncatedWH_apply`,
  `gram_dyadicTruncatedWH_nonneg`, `dyadicTruncatedWH_col_orthogonal_or_eq`,
  `dyadicTruncatedWH_col_dotProduct_ne_zero_iff`.
* `\label{conj:uniform_bound_general}`: `boundedTruncationNormSet`,
  `boundedTruncationNormSet_nonempty`, `GeneralUniformBoundConjecture`,
  `generalUniformBoundConjecture_iff`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology WithLp
open scoped BigOperators InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator
  RealInnerProductSpace

namespace Papers.arxiv_2602_17627

/-! ### Section 2.1: $L^2[0, 1]$ and the Paley–Walsh System -/

/-- Lebesgue measure restricted to the closed unit interval `[0, 1]`. -/
noncomputable def closedUnitIntervalVolume : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Unfolding lemma for `closedUnitIntervalVolume`. -/
theorem closedUnitIntervalVolume_def :
    closedUnitIntervalVolume = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [closedUnitIntervalVolume]

/-- `closedUnitIntervalVolume` equals `MeasureTheory.unitIntervalVolume`. -/
theorem closedUnitIntervalVolume_eq_unitIntervalVolume :
    closedUnitIntervalVolume = unitIntervalVolume := by
  rw [closedUnitIntervalVolume_def, unitIntervalVolume_def]
  exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

/-- `closedUnitIntervalVolume` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_closedUnitIntervalVolume :
    IsProbabilityMeasure closedUnitIntervalVolume := by
  rw [closedUnitIntervalVolume_eq_unitIntervalVolume]; infer_instance

/-- The real Hilbert space `L²[0, 1]` with respect to Lebesgue measure on `[0, 1]`. -/
abbrev L2UnitInterval : Type := Lp ℝ 2 closedUnitIntervalVolume

/-- Every Walsh function belongs to `L²[0, 1]`. -/
theorem memLp_walshFun_closed (n : ℕ) : MemLp (walshFun n) 2 closedUnitIntervalVolume := by
  rw [closedUnitIntervalVolume_eq_unitIntervalVolume]; exact memLp_walshFun n

/-- The `n`-th Paley–Walsh function as an element of `L²[0, 1]`. -/
noncomputable def walshL2Icc (n : ℕ) : L2UnitInterval :=
  (memLp_walshFun_closed n).toLp (walshFun n)

/-- Unfolding lemma for `walshL2Icc`. -/
theorem walshL2Icc_def (n : ℕ) : walshL2Icc n = (memLp_walshFun_closed n).toLp (walshFun n) := by
  rw [walshL2Icc]

/-- Almost-everywhere evaluation of `walshL2Icc` on `[0, 1]`. -/
theorem coeFn_walshL2Icc (n : ℕ) :
    (⇑(walshL2Icc n) : ℝ → ℝ) =ᵐ[closedUnitIntervalVolume] walshFun n :=
  (memLp_walshFun_closed n).coeFn_toLp

private noncomputable def measureEqLpLIE {μ ν : Measure ℝ} (h : μ = ν) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 ν := by
  subst h; exact LinearIsometryEquiv.refl ℝ (Lp ℝ 2 μ)

private theorem coeFn_measureEqLpLIE {μ ν : Measure ℝ} (h : μ = ν) (f : Lp ℝ 2 μ) :
    (⇑(measureEqLpLIE h f) : ℝ → ℝ) = (⇑f : ℝ → ℝ) := by
  subst h; rfl

private theorem l2IccToIoo_walshL2Icc (n : ℕ) :
    measureEqLpLIE closedUnitIntervalVolume_eq_unitIntervalVolume (walshL2Icc n) = walshL2 n := by
  rw [Lp.ext_iff]
  have hae : (⇑(walshL2Icc n) : ℝ → ℝ) =ᵐ[unitIntervalVolume] walshFun n := by
    rw [← closedUnitIntervalVolume_eq_unitIntervalVolume]; exact coeFn_walshL2Icc n
  rw [coeFn_measureEqLpLIE]
  exact hae.trans (coeFn_walshL2 n).symm

/-- Inner product of two Walsh functions in `L²[0, 1]`. -/
theorem inner_walshL2Icc (m n : ℕ) :
    ⟪walshL2Icc m, walshL2Icc n⟫_ℝ = if m = n then 1 else 0 := by
  rw [← (measureEqLpLIE closedUnitIntervalVolume_eq_unitIntervalVolume).inner_map_map,
    l2IccToIoo_walshL2Icc, l2IccToIoo_walshL2Icc]
  exact inner_walshL2 m n

/-- The Paley–Walsh system is orthonormal in `L²[0, 1]`. -/
theorem orthonormal_walshL2Icc : Orthonormal ℝ walshL2Icc :=
  orthonormal_iff_ite.mpr inner_walshL2Icc

private theorem orthogonal_span_range_walshL2Icc_eq_bot :
    (Submodule.span ℝ (Set.range walshL2Icc))ᗮ = ⊥ := by
  let e := measureEqLpLIE closedUnitIntervalVolume_eq_unitIntervalVolume
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hmem : e f ∈ (Submodule.span ℝ (Set.range walshL2))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨n, rfl⟩
    rw [← l2IccToIoo_walshL2Icc, e.inner_map_map]
    exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨n, rfl⟩)
  rw [orthogonal_span_range_walshL2_eq_bot, Submodule.mem_bot] at hmem
  exact e.injective (hmem.trans (map_zero _).symm)

/-- The orthonormal Hilbert basis of `L²[0, 1]` formed by the Paley–Walsh functions. -/
noncomputable def walshHilbertBasisIcc : HilbertBasis ℕ ℝ L2UnitInterval :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_walshL2Icc orthogonal_span_range_walshL2Icc_eq_bot

/-- Coercion of `walshHilbertBasisIcc` recovers `walshL2Icc`. -/
@[simp, grind =]
theorem coe_walshHilbertBasisIcc : ⇑walshHilbertBasisIcc = walshL2Icc :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_walshL2Icc
    orthogonal_span_range_walshL2Icc_eq_bot

private theorem rademacherFun_succ_mul_two (i : ℕ) (t : ℝ) :
    rademacherFun (i + 2) t = rademacherFun (i + 1) (2 * t) := by
  rw [rademacherFun_def, rademacherFun_def]
  have hmul : (2 : ℝ) ^ (i + 2) * t = (2 : ℝ) ^ (i + 1) * (2 * t) := by rw [pow_succ]; ring
  rw [hmul]

private theorem rademacherFun_succ_two_mul_sub_one (i : ℕ) (t : ℝ) :
    rademacherFun (i + 2) t = rademacherFun (i + 1) (2 * t - 1) := by
  rw [rademacherFun_def, rademacherFun_def]
  let m : ℤ := -((2 ^ i * 2 : ℕ) : ℤ)
  have hexp : (2 : ℝ) ^ (i + 1) * (2 * t - 1) = (2 : ℝ) ^ (i + 2) * t + (m : ℝ) := by
    dsimp only [m]; push_cast; rw [pow_succ]; ring
  rw [hexp, Int.floor_add_intCast, zpow_add₀ (by norm_num)]
  have hm_even : (-1 : ℝ) ^ m = 1 := by
    simp only [m, zpow_neg, zpow_natCast]
    rw [mul_comm, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, inv_one]
  rw [hm_even, mul_one]

private theorem rademacherFun_one_left {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    rademacherFun 1 t = 1 := by
  rw [rademacherFun_def, pow_one]
  have hfl : ⌊(2 : ℝ) * t⌋ = 0 := by
    rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hfl, zpow_zero]

private theorem rademacherFun_one_right {t : ℝ} (ht : t ∈ Set.Ico (1 / 2 : ℝ) 1) :
    rademacherFun 1 t = -1 := by
  rw [rademacherFun_def, pow_one]
  have hfl : ⌊(2 : ℝ) * t⌋ = 1 := by
    rw [Int.floor_eq_iff]; norm_num; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [hfl, zpow_one]

private theorem walshFun_bit_decomp (n b : ℕ) (hb : b < 2) (t : ℝ) :
    walshFun (2 * n + b) t =
      rademacherFun 1 t ^ b * ∏ i ∈ Finset.range (Nat.log 2 n + 1),
        rademacherFun (i + 2) t ^ ((n / 2 ^ i) % 2) := by
  let m := Nat.log 2 n + 1
  have hn_lt : n < 2 ^ m := Nat.lt_pow_succ_log_self (by omega) n
  have h2nb_lt : 2 * n + b < 2 ^ (m + 1) := by rw [pow_succ]; omega
  rw [walshFun_eq_prod_range h2nb_lt, Finset.prod_range_succ']
  have h0 : ((2 * n + b) / 2 ^ 0) % 2 = b := by omega
  rw [h0, mul_comm]; congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdiv : (2 * n + b) / 2 ^ (i + 1) = n / 2 ^ i := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hstep : (2 * n + b) / 2 = n := by omega
    rw [hstep]
  rw [hdiv]

/-- Paley recursion for even-indexed Walsh functions (first form, matching `[0, 1/2)`). -/
theorem walshFun_two_mul (n : ℕ) (t : ℝ) : walshFun (2 * n) t = walshFun n (2 * t) := by
  have h := walshFun_bit_decomp n 0 (by omega) t
  rw [add_zero, pow_zero, one_mul] at h
  rw [h, walshFun_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [rademacherFun_succ_mul_two]

/-- Paley recursion for even-indexed Walsh functions (shifted form, matching `[1/2, 1)`). -/
theorem walshFun_two_mul_sub_one (n : ℕ) (t : ℝ) :
    walshFun (2 * n) t = walshFun n (2 * t - 1) := by
  have h := walshFun_bit_decomp n 0 (by omega) t
  rw [add_zero, pow_zero, one_mul] at h
  rw [h, walshFun_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [rademacherFun_succ_two_mul_sub_one]

/-- Paley recursion for odd-indexed Walsh functions on `[0, 1/2)`. -/
theorem walshFun_two_mul_add_one_left (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    walshFun (2 * n + 1) t = walshFun n (2 * t) := by
  rw [walshFun_bit_decomp n 1 (by omega) t, pow_one, rademacherFun_one_left ht, one_mul,
    walshFun_def]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [rademacherFun_succ_mul_two]

/-- Paley recursion for odd-indexed Walsh functions on `[1/2, 1)`. -/
theorem walshFun_two_mul_add_one_right (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (1 / 2 : ℝ) 1) :
    walshFun (2 * n + 1) t = -walshFun n (2 * t - 1) := by
  rw [walshFun_bit_decomp n 1 (by omega) t, pow_one, rademacherFun_one_right ht, neg_one_mul,
    walshFun_def]
  exact congrArg Neg.neg
    (Finset.prod_congr rfl fun i _ ↦ by rw [rademacherFun_succ_two_mul_sub_one])

private theorem xor_lt_two_pow {a b N : ℕ} (ha : a < 2 ^ N) (hb : b < 2 ^ N) :
    a ^^^ b < 2 ^ N := by
  refine Nat.lt_of_testBit N ?_ (by simp) fun j hj ↦ ?_
  · simp [Nat.testBit_xor, Nat.testBit_eq_false_of_lt ha, Nat.testBit_eq_false_of_lt hb]
  · have hpow : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj.le
    simp [Nat.testBit_xor, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha hpow),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb hpow),
      Nat.testBit_two_pow_of_ne (Nat.ne_of_lt hj)]

private theorem pow_xor_bit_eq_mul {r : ℝ} (hr : r ^ 2 = 1) (m n i : ℕ) :
    r ^ (((m ^^^ n) / 2 ^ i) % 2) = r ^ ((m / 2 ^ i) % 2) * r ^ ((n / 2 ^ i) % 2) := by
  have hbx : (((m ^^^ n) / 2 ^ i) % 2 == 1) =
      (((m / 2 ^ i) % 2 == 1) != ((n / 2 ^ i) % 2 == 1)) := by
    have htb : ∀ a : ℕ, a.testBit i = ((a / 2 ^ i) % 2 == 1) := fun a ↦ by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    rw [← htb, ← htb, ← htb]; exact Nat.testBit_xor m n i
  have hmul : r * r = 1 := by rwa [sq] at hr
  have hm : (m / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hn : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hmn : ((m ^^^ n) / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases ((m ^^^ n) / 2 ^ i) % 2 <;> interval_cases (m / 2 ^ i) % 2 <;>
    interval_cases (n / 2 ^ i) % 2
  all_goals
    simp only [Nat.reduceBEq, Bool.bne_true, Bool.bne_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, pow_zero, pow_one, mul_one, one_mul] at hbx ⊢
  · exact hmul.symm
  · contradiction
  · contradiction

/-- Bitwise XOR character law for Walsh functions: `W_{m ⊕ n}(t) = W_m(t) W_n(t)`. -/
theorem walshFun_xor (m n : ℕ) (t : ℝ) :
    walshFun (m ^^^ n) t = walshFun m t * walshFun n t := by
  let N := max (Nat.log 2 m) (Nat.log 2 n) + 1
  have hm : m < 2 ^ N := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) m)
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hn : n < 2 ^ N := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by omega) n)
    (Nat.pow_le_pow_right (by omega) (by omega))
  rw [walshFun_eq_prod_range (xor_lt_two_pow hm hn), walshFun_eq_prod_range hm,
    walshFun_eq_prod_range hn, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ pow_xor_bit_eq_mul (rademacherFun_sq (i + 1) t) m n i

/-- Bitwise XOR multiplicativity of `walshSign` in the right index. -/
theorem walshSign_xor_right (N k m n : ℕ) :
    walshSign N k (m ^^^ n) = walshSign N k m * walshSign N k n := by
  rw [walshSign_def, walshSign_def, walshSign_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ pow_xor_bit_eq_mul ?_ m n i
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Bitwise XOR multiplicativity of `walshSign` in the left index. -/
theorem walshSign_xor_left (N k l n : ℕ) :
    walshSign N (k ^^^ l) n = walshSign N k n * walshSign N l n := by
  rw [walshSign_comm N (k ^^^ l) n, walshSign_xor_right, walshSign_comm N n k,
    walshSign_comm N n l]

/-! ### Section 2.2: Walsh–Hadamard Matrices and Dyadic Step Subspaces -/

/-- The `2^N × 2^N` Paley Walsh–Hadamard matrix `WH_N` with entries `2^{-N/2} walshSign N k n`. -/
noncomputable def walshHadamard (N : ℕ) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  Matrix.of fun k n ↦ ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N k.val n.val

/-- Unfolding lemma for `walshHadamard`. -/
theorem walshHadamard_def (N : ℕ) :
    walshHadamard N = Matrix.of fun k n ↦ ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N k.val n.val := by
  rw [walshHadamard]

/-- Entrywise evaluation of `walshHadamard`. -/
@[simp, grind =]
theorem walshHadamard_apply (N : ℕ) (k n : Fin (2 ^ N)) :
    walshHadamard N k n = ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N k.val n.val := by
  rw [walshHadamard, Matrix.of_apply]

private theorem inv_two_pow_sqrt_eq_rpow (N : ℕ) :
    ((2 : ℝ) ^ N)⁻¹.sqrt = (2 : ℝ) ^ (-(N : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
    ← Real.rpow_mul (by positivity)]
  ring_nf

private theorem inv_two_pow_sqrt_mul_self (N : ℕ) :
    ((2 : ℝ) ^ N)⁻¹.sqrt * ((2 : ℝ) ^ N)⁻¹.sqrt = ((2 : ℝ) ^ N)⁻¹ :=
  Real.mul_self_sqrt (by positivity)

private theorem left_endpoint_mem_dyadicIco (N k : ℕ) : (k : ℝ) / 2 ^ N ∈ dyadicIco N k := by
  rw [dyadicIco_def, Set.mem_Ico]
  exact ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (by positivity)⟩

/-- Entries of `walshHadamard N` are normalized samples `2^{-N/2} W_n(k / 2^N)`. -/
theorem walshHadamard_eq_sample (N : ℕ) (k n : Fin (2 ^ N)) :
    walshHadamard N k n = (2 : ℝ) ^ (-(N : ℝ) / 2) * walshFun n.val ((k.val : ℝ) / 2 ^ N) := by
  rw [walshHadamard_apply, inv_two_pow_sqrt_eq_rpow,
    walshFun_on_dyadicIco (left_endpoint_mem_dyadicIco N k.val) n.isLt]

/-- Entrywise formula for `WH_1`, matching the `2 × 2` Haar matrix. -/
theorem walshHadamard_one_apply (k n : Fin (2 ^ 1)) :
    walshHadamard 1 k n =
      if k.val = 1 ∧ n.val = 1 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2 := by
  rw [walshHadamard_apply, pow_one, Real.sqrt_inv, one_div, walshSign_def, Finset.prod_range_one]
  fin_cases k <;> fin_cases n <;> norm_num

/-- The `1 × 2` Haar sum row `[1/√2, 1/√2]`. -/
noncomputable def haarRowPlus : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (Real.sqrt 2)⁻¹

/-- Entrywise evaluation of `haarRowPlus`. -/
@[simp, grind =]
theorem haarRowPlus_apply (i : Fin 1) (j : Fin 2) : haarRowPlus i j = (Real.sqrt 2)⁻¹ := by
  rw [haarRowPlus, Matrix.of_apply]

/-- The `1 × 2` Haar difference row `[1/√2, -1/√2]`. -/
noncomputable def haarRowMinus : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.val = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹

/-- Entrywise evaluation of `haarRowMinus`. -/
@[simp, grind =]
theorem haarRowMinus_apply (i : Fin 1) (j : Fin 2) :
    haarRowMinus i j = if j.val = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹ := by
  rw [haarRowMinus, Matrix.of_apply]

private theorem walshSign_succ_decomp (N k m b : ℕ) (hk : k < 2 ^ N) (hb : b < 2) :
    walshSign (N + 1) k (2 * m + b) = walshSign N k m := by
  rw [walshSign_def, Finset.prod_range_succ']
  have hexp0 : N + 1 - 1 - 0 = N := by omega
  rw [hexp0, Nat.div_eq_of_lt hk]
  simp only [pow_zero, one_pow, mul_one, walshSign_def]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsub : N + 1 - 1 - (i + 1) = N - 1 - i := by omega
  have hdiv : (2 * m + b) / 2 ^ (i + 1) = m / 2 ^ i := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hstep : (2 * m + b) / 2 = m := by omega
    rw [hstep]
  rw [hsub, hdiv]

private theorem walshSign_succ_bottom_decomp (N k m b : ℕ) (hk : k < 2 ^ N) (hb : b < 2) :
    walshSign (N + 1) (2 ^ N + k) (2 * m + b) = (-1 : ℝ) ^ b * walshSign N k m := by
  rw [walshSign_def, Finset.prod_range_succ', mul_comm]
  have htop : (2 ^ N + k) / 2 ^ (N + 1 - 1 - 0) = 1 := by
    have hexp : N + 1 - 1 - 0 = N := by omega
    rw [hexp, Nat.add_div_left _ (Nat.two_pow_pos N), Nat.div_eq_of_lt hk]
  have hbit0 : ((2 * m + b) / 2 ^ 0) % 2 = b := by omega
  rw [htop, hbit0, pow_one]; congr 1; rw [walshSign_def]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hsub : N + 1 - 1 - (i + 1) = N - 1 - i := by omega
  have hdiv_n : (2 * m + b) / 2 ^ (i + 1) = m / 2 ^ i := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hstep : (2 * m + b) / 2 = m := by omega
    rw [hstep]
  have hpow : 2 ^ N = 2 ^ (N - 1 - i) * (2 ^ i * 2) := by
    rw [← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
  have hdiv_k : (2 ^ N + k) / 2 ^ (N - 1 - i) = 2 ^ i * 2 + k / 2 ^ (N - 1 - i) := by
    rw [hpow, Nat.mul_add_div (Nat.two_pow_pos _)]
  have heven : (-1 : ℝ) ^ (2 ^ i * 2) = 1 := by
    rw [mul_comm, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]
  rw [hsub, hdiv_n, hdiv_k, pow_add, heven, one_mul]

/-- Recursive Kronecker block structure of `walshHadamard (N + 1)` on its top `2^N` rows. -/
theorem walshHadamard_succ_top (N : ℕ) (k m : Fin (2 ^ N)) (b : Fin 2) :
    walshHadamard (N + 1) ⟨k.val, by have := k.isLt; rw [pow_succ]; omega⟩
      ⟨2 * m.val + b.val, by have := m.isLt; have := b.isLt; rw [pow_succ]; omega⟩ =
      (walshHadamard N ⊗ₖ haarRowPlus) (k, 0) (m, b) := by
  simp only [walshHadamard_apply, Matrix.kroneckerMap_apply, haarRowPlus_apply]
  rw [walshSign_succ_decomp N k.val m.val b.val k.isLt b.isLt, pow_succ, mul_inv,
    Real.sqrt_mul (by positivity), Real.sqrt_inv (2 : ℝ)]
  ring

/-- Recursive Kronecker block structure of `walshHadamard (N + 1)` on its bottom `2^N` rows. -/
theorem walshHadamard_succ_bottom (N : ℕ) (k m : Fin (2 ^ N)) (b : Fin 2) :
    walshHadamard (N + 1) ⟨2 ^ N + k.val, by have := k.isLt; rw [pow_succ]; omega⟩
      ⟨2 * m.val + b.val, by have := m.isLt; have := b.isLt; rw [pow_succ]; omega⟩ =
      (walshHadamard N ⊗ₖ haarRowMinus) (k, 0) (m, b) := by
  simp only [walshHadamard_apply, Matrix.kroneckerMap_apply, haarRowMinus_apply]
  rw [walshSign_succ_bottom_decomp N k.val m.val b.val k.isLt b.isLt, pow_succ, mul_inv,
    Real.sqrt_mul (by positivity), Real.sqrt_inv (2 : ℝ)]
  fin_cases b <;> simp <;> ring

/-- Every Walsh–Hadamard matrix is symmetric. -/
theorem isSymm_walshHadamard (N : ℕ) : (walshHadamard N).IsSymm := by
  ext k n; simp [walshSign_comm]

/-- The transpose of `walshHadamard N` is `walshHadamard N`. -/
@[simp, grind =]
theorem transpose_walshHadamard (N : ℕ) : (walshHadamard N)ᵀ = walshHadamard N :=
  isSymm_walshHadamard N

/-- Column orthogonality of `walshHadamard N`: `(WH_N)ᵀ * WH_N = I`. -/
@[grind =]
theorem transpose_mul_walshHadamard (N : ℕ) : (walshHadamard N)ᵀ * walshHadamard N = 1 := by
  ext m n
  simp only [Matrix.mul_apply, Matrix.transpose_apply, walshHadamard_apply, Matrix.one_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N k m.val *
      (((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N k n.val))]
  have hpull : ∑ k ∈ Finset.range (2 ^ N),
      ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N k m.val *
        (((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N k n.val) =
      ((2 : ℝ) ^ N)⁻¹ * ∑ k ∈ Finset.range (2 ^ N), walshSign N k m.val * walshSign N k n.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq := inv_two_pow_sqrt_mul_self N
    linear_combination walshSign N k m.val * walshSign N k n.val * hsq
  rw [hpull, sum_walshSign_mul_left N m.val n.val m.isLt n.isLt]
  by_cases hmn : m = n
  · subst hmn; simp
  · simp [hmn, Fin.val_ne_of_ne hmn]

/-- Involutive property of `walshHadamard N`: `WH_N * WH_N = I`. -/
@[simp, grind =]
theorem walshHadamard_mul_self (N : ℕ) : walshHadamard N * walshHadamard N = 1 := by
  have h := transpose_mul_walshHadamard N
  rwa [transpose_walshHadamard] at h

/-- Row orthogonality of `walshHadamard N`: `WH_N * (WH_N)ᵀ = I`. -/
@[grind =]
theorem walshHadamard_mul_transpose (N : ℕ) : walshHadamard N * (walshHadamard N)ᵀ = 1 := by
  rw [transpose_walshHadamard, walshHadamard_mul_self]

/-- Discrete Walsh–Fourier inversion: `WH_N ((WH_N)ᵀ c) = c`. -/
theorem walshHadamard_mulVec_transpose_mulVec (N : ℕ) (c : Fin (2 ^ N) → ℝ) :
    walshHadamard N *ᵥ ((walshHadamard N)ᵀ *ᵥ c) = c := by
  rw [Matrix.mulVec_mulVec, walshHadamard_mul_transpose, Matrix.one_mulVec]

/-- Dual discrete Walsh–Fourier inversion: `(WH_N)ᵀ (WH_N c) = c`. -/
theorem transpose_walshHadamard_mulVec_mulVec (N : ℕ) (c : Fin (2 ^ N) → ℝ) :
    (walshHadamard N)ᵀ *ᵥ (walshHadamard N *ᵥ c) = c := by
  rw [Matrix.mulVec_mulVec, transpose_mul_walshHadamard, Matrix.one_mulVec]

/-- The Euclidean `ℓ² → ℓ²` operator norm of `walshHadamard N` equals `1`. -/
@[simp, grind =]
theorem opNorm_walshHadamard (N : ℕ) : ‖walshHadamard N‖ = 1 := by
  have hsq := Matrix.l2_opNorm_conjTranspose_mul_self (walshHadamard N)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul_walshHadamard] at hsq
  have hone : ‖(1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ)‖ = 1 := by
    have : Nonempty (Fin (2 ^ N)) := ⟨⟨0, Nat.two_pow_pos N⟩⟩
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
  rw [hone] at hsq
  nlinarith [norm_nonneg (walshHadamard N)]

private noncomputable def dyadicIndicatorFun (N : ℕ) (k : Fin (2 ^ N)) : ℝ → ℝ :=
  (dyadicIco N k.val).indicator (fun _ ↦ (2 : ℝ) ^ ((N : ℝ) / 2))

private theorem measurableSet_dyadicIco (N k : ℕ) : MeasurableSet (dyadicIco N k) := by
  rw [dyadicIco_def]; exact measurableSet_Ico

private theorem memLp_dyadicIndicatorFun (N : ℕ) (k : Fin (2 ^ N)) :
    MemLp (dyadicIndicatorFun N k) 2 closedUnitIntervalVolume := by
  have hm : Measurable (dyadicIndicatorFun N k) :=
    measurable_const.indicator (measurableSet_dyadicIco N k.val)
  refine MemLp.of_bound hm.aestronglyMeasurable ((2 : ℝ) ^ ((N : ℝ) / 2)) ?_
  filter_upwards with t
  unfold dyadicIndicatorFun
  by_cases ht : t ∈ dyadicIco N k.val
  · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)]
  · rw [Set.indicator_of_notMem ht, norm_zero]; positivity

/-- Normalized dyadic interval indicator `2^{N/2} 1_{[k/2^N, (k+1)/2^N)}` in `L²[0, 1]`. -/
noncomputable def dyadicIndicatorL2 (N : ℕ) (k : Fin (2 ^ N)) : L2UnitInterval :=
  (memLp_dyadicIndicatorFun N k).toLp (dyadicIndicatorFun N k)

/-- Almost-everywhere evaluation of `dyadicIndicatorL2 N k`. -/
theorem coeFn_dyadicIndicatorL2 (N : ℕ) (k : Fin (2 ^ N)) :
    (⇑(dyadicIndicatorL2 N k) : ℝ → ℝ) =ᵐ[closedUnitIntervalVolume]
      (dyadicIco N k.val).indicator (fun _ ↦ (2 : ℝ) ^ ((N : ℝ) / 2)) :=
  (memLp_dyadicIndicatorFun N k).coeFn_toLp

private theorem dyadicIndicatorFun_on_dyadicIco (N : ℕ) (j : Fin (2 ^ N)) (k : ℕ)
    {t : ℝ} (ht : t ∈ dyadicIco N k) :
    dyadicIndicatorFun N j t = if k = j.val then (2 : ℝ) ^ ((N : ℝ) / 2) else 0 := by
  unfold dyadicIndicatorFun
  have hiff : t ∈ dyadicIco N j.val ↔ k = j.val := by
    rw [mem_dyadicIco_iff] at ht ⊢; rw [ht, Nat.cast_inj]
  by_cases hkj : k = j.val
  · simp [hkj, hiff.mpr hkj]
  · simp [hkj, mt hiff.mp hkj]

/-- The normalized dyadic indicators `(dyadicIndicatorL2 N k)_{k < 2^N}` are orthonormal. -/
theorem orthonormal_dyadicIndicatorL2 (N : ℕ) : Orthonormal ℝ (dyadicIndicatorL2 N) := by
  rw [orthonormal_iff_ite]; intro j k; rw [L2.inner_def]
  have hae : (fun t ↦ ⟪dyadicIndicatorL2 N j t, dyadicIndicatorL2 N k t⟫_ℝ)
      =ᵐ[closedUnitIntervalVolume] fun t ↦ dyadicIndicatorFun N j t * dyadicIndicatorFun N k t := by
    filter_upwards [coeFn_dyadicIndicatorL2 N j, coeFn_dyadicIndicatorL2 N k] with t hj hk
    simp only [hj, hk, RCLike.inner_apply, conj_trivial, mul_comm, dyadicIndicatorFun]
  rw [integral_congr_ae hae, closedUnitIntervalVolume_eq_unitIntervalVolume,
    integral_dyadicStep_unitIntervalVolume N
      (fun t ↦ dyadicIndicatorFun N j t * dyadicIndicatorFun N k t)
      (fun m ↦ (if m = j.val then (2 : ℝ) ^ ((N : ℝ) / 2) else 0) *
        (if m = k.val then (2 : ℝ) ^ ((N : ℝ) / 2) else 0))]
  · split_ifs with hjk
    · subst hjk
      have hsum : ∑ m ∈ Finset.range (2 ^ N),
          (if m = j.val then (2 : ℝ) ^ ((N : ℝ) / 2) else 0) *
            (if m = j.val then (2 : ℝ) ^ ((N : ℝ) / 2) else 0) = (2 : ℝ) ^ N := by
        rw [Finset.sum_eq_single j.val]
        · simp only [↓reduceIte, ← Real.rpow_add zero_lt_two]
          rw [show (N : ℝ) / 2 + (N : ℝ) / 2 = (N : ℝ) by ring]
          exact Real.rpow_natCast 2 N
        · intro m _ hm; simp [hm]
        · intro hj'; exact False.elim (hj' (Finset.mem_range.mpr j.isLt))
      rw [hsum, div_self (by positivity)]
    · have hne : j.val ≠ k.val := Fin.val_ne_of_ne hjk
      have hsum : ∑ m ∈ Finset.range (2 ^ N),
          (if m = j.val then (2 : ℝ) ^ ((N : ℝ) / 2) else 0) *
            (if m = k.val then (2 : ℝ) ^ ((N : ℝ) / 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hmj : m = j.val
        · subst hmj; simp [hne]
        · simp [hmj]
      rw [hsum, zero_div]
  · intro m _ t ht
    rw [dyadicIndicatorFun_on_dyadicIco N j m ht, dyadicIndicatorFun_on_dyadicIco N k m ht]

/-- The finite-dimensional subspace `D_N ⊂ L²[0, 1]` of dyadic step functions at level `N`. -/
noncomputable def dyadicStepSubspace (N : ℕ) : Submodule ℝ L2UnitInterval :=
  Submodule.span ℝ (Set.range (dyadicIndicatorL2 N))

/-- Unfolding lemma for `dyadicStepSubspace`. -/
theorem dyadicStepSubspace_def (N : ℕ) :
    dyadicStepSubspace N = Submodule.span ℝ (Set.range (dyadicIndicatorL2 N)) := by
  rw [dyadicStepSubspace]

/-- The `k`-th normalized dyadic step coefficient `c_k(g) = ⟨g, 2^{N/2} 1_{I_{N,k}}⟩`. -/
noncomputable def dyadicStepCoeff (N : ℕ) (g : L2UnitInterval) (k : Fin (2 ^ N)) : ℝ :=
  ⟪g, dyadicIndicatorL2 N k⟫_ℝ

/-- Unfolding lemma for `dyadicStepCoeff`. -/
@[grind =]
theorem dyadicStepCoeff_apply (N : ℕ) (g : L2UnitInterval) (k : Fin (2 ^ N)) :
    dyadicStepCoeff N g k = ⟪g, dyadicIndicatorL2 N k⟫_ℝ := by rw [dyadicStepCoeff]

/-- Integral formula `c_k(g) = 2^{N/2} ∫_{I_{N,k}} g` for the dyadic step coefficients. -/
theorem dyadicStepCoeff_eq_setIntegral (N : ℕ) (g : L2UnitInterval) (k : Fin (2 ^ N)) :
    dyadicStepCoeff N g k =
      (2 : ℝ) ^ ((N : ℝ) / 2) * ∫ t in dyadicIco N k.val, g t ∂closedUnitIntervalVolume := by
  rw [dyadicStepCoeff_apply, L2.inner_def,
    ← integral_indicator (measurableSet_dyadicIco N k.val), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_dyadicIndicatorL2 N k] with t ht
  rw [ht]; by_cases htk : t ∈ dyadicIco N k.val <;> simp [htk]

/-- Synthesis map sending `c ∈ ℝ^{2^N}` to `∑_{k < 2^N} c_k (2^{N/2} 1_{I_{N,k}}) ∈ L²[0, 1]`. -/
noncomputable def dyadicStepFromVec (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 ^ N))) :
    L2UnitInterval := ∑ k : Fin (2 ^ N), c k • dyadicIndicatorL2 N k

/-- Unfolding lemma for `dyadicStepFromVec`. -/
theorem dyadicStepFromVec_def (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 ^ N))) :
    dyadicStepFromVec N c = ∑ k : Fin (2 ^ N), c k • dyadicIndicatorL2 N k := by
  rw [dyadicStepFromVec]

/-- `dyadicStepFromVec N` preserves addition. -/
theorem dyadicStepFromVec_add (N : ℕ) (c d : EuclideanSpace ℝ (Fin (2 ^ N))) :
    dyadicStepFromVec N (c + d) = dyadicStepFromVec N c + dyadicStepFromVec N d := by
  simp [dyadicStepFromVec_def, add_smul, Finset.sum_add_distrib]

/-- `dyadicStepFromVec N` preserves scalar multiplication. -/
theorem dyadicStepFromVec_smul (N : ℕ) (a : ℝ) (c : EuclideanSpace ℝ (Fin (2 ^ N))) :
    dyadicStepFromVec N (a • c) = a • dyadicStepFromVec N c := by
  simp [dyadicStepFromVec_def, mul_smul, Finset.smul_sum]

/-- `dyadicStepCoeff N` recovers the Euclidean coordinates of `dyadicStepFromVec N c`. -/
@[simp, grind =]
theorem dyadicStepCoeff_dyadicStepFromVec (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 ^ N)))
    (k : Fin (2 ^ N)) : dyadicStepCoeff N (dyadicStepFromVec N c) k = c k := by
  rw [dyadicStepCoeff_apply, dyadicStepFromVec_def]
  simpa using (orthonormal_dyadicIndicatorL2 N).inner_left_fintype (fun j ↦ c j) k

/-- `dyadicStepFromVec N` is an isometry from `EuclideanSpace ℝ (Fin (2^N))` into `L²[0, 1]`. -/
@[simp, grind =]
theorem norm_dyadicStepFromVec (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 ^ N))) :
    ‖dyadicStepFromVec N c‖ = ‖c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), EuclideanSpace.norm_sq_eq, dyadicStepFromVec_def,
    (orthonormal_dyadicIndicatorL2 N).inner_sum]
  simp [sq]

/-- Every vector synthesized by `dyadicStepFromVec N` lies in `dyadicStepSubspace N`. -/
theorem dyadicStepFromVec_mem_dyadicStepSubspace (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 ^ N))) :
    dyadicStepFromVec N c ∈ dyadicStepSubspace N := by
  rw [dyadicStepFromVec_def, dyadicStepSubspace_def]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Every `f ∈ dyadicStepSubspace N` is reconstructed from its `dyadicStepCoeff N f` coordinates. -/
theorem eq_dyadicStepFromVec_of_mem_dyadicStepSubspace {N : ℕ} {f : L2UnitInterval}
    (hf : f ∈ dyadicStepSubspace N) : f = dyadicStepFromVec N (toLp 2 (dyadicStepCoeff N f)) := by
  rw [dyadicStepSubspace_def] at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨j, rfl⟩
    rw [dyadicStepFromVec_def]; symm
    refine (Finset.sum_eq_single j ?_ ?_).trans ?_
    · intro k _ hkj
      have h0 : ⟪dyadicIndicatorL2 N j, dyadicIndicatorL2 N k⟫_ℝ = 0 := by
        rw [orthonormal_iff_ite.mp (orthonormal_dyadicIndicatorL2 N) j k]
        split_ifs with h
        · exact False.elim (hkj h.symm)
        · rfl
      change dyadicStepCoeff N (dyadicIndicatorL2 N j) k • dyadicIndicatorL2 N k = 0
      rw [dyadicStepCoeff_apply, h0, zero_smul]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · have h1 : ⟪dyadicIndicatorL2 N j, dyadicIndicatorL2 N j⟫_ℝ = 1 := by
        rw [orthonormal_iff_ite.mp (orthonormal_dyadicIndicatorL2 N) j j]; simp
      change dyadicStepCoeff N (dyadicIndicatorL2 N j) j • dyadicIndicatorL2 N j = _
      rw [dyadicStepCoeff_apply, h1, one_smul]
  · simp [dyadicStepFromVec_def, dyadicStepCoeff_apply]
  · intro x y _ _ hx hy
    have hadd : toLp 2 (dyadicStepCoeff N (x + y)) =
        toLp 2 (dyadicStepCoeff N x) + toLp 2 (dyadicStepCoeff N y) := by
      ext k; simp [dyadicStepCoeff_apply, inner_add_left]
    rw [hadd, dyadicStepFromVec_add, ← hx, ← hy]
  · intro a x _ hx
    have hsmul : toLp 2 (dyadicStepCoeff N (a • x)) = a • toLp 2 (dyadicStepCoeff N x) := by
      ext k; simp [dyadicStepCoeff_apply, inner_smul_left]
    rw [hsmul, dyadicStepFromVec_smul, ← hx]

/-- The range of `dyadicStepFromVec N` equals `dyadicStepSubspace N`. -/
theorem range_dyadicStepFromVec (N : ℕ) :
    Set.range (dyadicStepFromVec N) = (dyadicStepSubspace N : Set L2UnitInterval) := by
  ext f
  exact ⟨fun ⟨c, hc⟩ ↦ hc ▸ dyadicStepFromVec_mem_dyadicStepSubspace N c, fun hf ↦
    ⟨toLp 2 (dyadicStepCoeff N f), (eq_dyadicStepFromVec_of_mem_dyadicStepSubspace hf).symm⟩⟩

private theorem coeFn_finset_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (v : ι → L2UnitInterval) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, (⇑(v i) : ℝ → ℝ) =ᵐ[closedUnitIntervalVolume] g i) :
    (⇑(∑ i ∈ s, a i • v i) : ℝ → ℝ) =ᵐ[closedUnitIntervalVolume]
      fun t ↦ ∑ i ∈ s, a i * g i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 closedUnitIntervalVolume] with t ht
    rw [Finset.sum_empty, ht]; rfl
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (a j • v j) (∑ i ∈ s, a i • v i), Lp.coeFn_smul (a j) (v j),
      hg j (Finset.mem_insert_self j s), ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]
      with t hadd hsmul hjt hst
    simp only [Finset.sum_insert hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul ⊢
    rw [hadd, hsmul, hjt, hst]

private theorem inner_dyadicIndicatorL2_walshL2Icc_lt (N : ℕ) (k n : Fin (2 ^ N)) :
    ⟪dyadicIndicatorL2 N k, walshL2Icc n.val⟫_ℝ = walshHadamard N k n := by
  rw [L2.inner_def]
  have hae : (fun t ↦ ⟪dyadicIndicatorL2 N k t, walshL2Icc n.val t⟫_ℝ)
      =ᵐ[closedUnitIntervalVolume] fun t ↦ dyadicIndicatorFun N k t * walshFun n.val t := by
    filter_upwards [coeFn_dyadicIndicatorL2 N k, coeFn_walshL2Icc n.val] with t hk hn
    simp only [hk, hn, RCLike.inner_apply, conj_trivial, mul_comm, dyadicIndicatorFun]
  rw [integral_congr_ae hae, closedUnitIntervalVolume_eq_unitIntervalVolume,
    integral_dyadicStep_unitIntervalVolume N
      (fun t ↦ dyadicIndicatorFun N k t * walshFun n.val t)
      (fun j ↦ (if j = k.val then (2 : ℝ) ^ ((N : ℝ) / 2) else 0) * walshSign N j n.val)]
  · rw [Finset.sum_eq_single k.val]
    · simp only [↓reduceIte, walshHadamard_apply, inv_two_pow_sqrt_eq_rpow]
      rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
        mul_right_comm, ← Real.rpow_add zero_lt_two]
      have hexp : (N : ℝ) / 2 + -(N : ℝ) = -(N : ℝ) / 2 := by ring
      rw [hexp]
    · intro j _ hjk; simp [hjk]
    · intro hk'; exact False.elim (hk' (Finset.mem_range.mpr k.isLt))
  · intro j _ t ht
    rw [dyadicIndicatorFun_on_dyadicIco N k j ht, walshFun_on_dyadicIco ht n.isLt]

/-- For `f = dyadicStepFromVec N c ∈ D_N` and `n < 2^N`, `⟨f, W_n⟩ = ((WH_N)ᵀ c)_n`. -/
theorem inner_dyadicStepFromVec_walshL2Icc (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 ^ N)))
    (n : Fin (2 ^ N)) :
    ⟪dyadicStepFromVec N c, walshL2Icc n.val⟫_ℝ = ((walshHadamard N)ᵀ *ᵥ c.ofLp) n := by
  rw [dyadicStepFromVec_def, sum_inner, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, inner_dyadicIndicatorL2_walshL2Icc_lt]; simp [mul_comm]

private theorem walshL2Icc_mem_dyadicStepSubspace {N n : ℕ} (hn : n < 2 ^ N) :
    walshL2Icc n ∈ dyadicStepSubspace N := by
  let v : EuclideanSpace ℝ (Fin (2 ^ N)) := toLp 2 (fun k ↦ walshHadamard N k ⟨n, hn⟩)
  suffices h : walshL2Icc n = dyadicStepFromVec N v by
    rw [h]; exact dyadicStepFromVec_mem_dyadicStepSubspace N v
  rw [Lp.ext_iff, dyadicStepFromVec_def]
  have hae_rhs := coeFn_finset_sum_smul Finset.univ (fun k ↦ v k)
    (dyadicIndicatorL2 N) (dyadicIndicatorFun N) (fun k _ ↦ coeFn_dyadicIndicatorL2 N k)
  have hae_Ioo : ∀ᵐ t ∂closedUnitIntervalVolume, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [closedUnitIntervalVolume_eq_unitIntervalVolume, unitIntervalVolume_def]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [coeFn_walshL2Icc n, hae_rhs, hae_Ioo] with t hlhs hrhs ht
  rw [hlhs, hrhs]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hf0 : 0 ≤ ⌊(2 : ℝ) ^ N * t⌋ := Int.floor_nonneg.mpr (mul_nonneg hpos.le ht.1.le)
  have hf1 : ⌊(2 : ℝ) ^ N * t⌋ < (2 ^ N : ℕ) := by
    rw [Int.floor_lt]; push_cast; linarith [mul_lt_of_lt_one_right hpos ht.2]
  let k₀ : Fin (2 ^ N) := ⟨(⌊(2 : ℝ) ^ N * t⌋).toNat, (Int.toNat_lt hf0).mpr hf1⟩
  have hmem₀ : t ∈ dyadicIco N k₀.val :=
    (mem_dyadicIco_iff N k₀.val t).mpr (Int.toNat_of_nonneg hf0).symm
  rw [walshFun_on_dyadicIco hmem₀ hn, Finset.sum_eq_single k₀]
  · simp only [v, walshHadamard_apply, inv_two_pow_sqrt_eq_rpow,
      dyadicIndicatorFun_on_dyadicIco N k₀ k₀.val hmem₀, ↓reduceIte]
    have hcancel : (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ ((N : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add zero_lt_two, add_neg_cancel_left_comm_aux]; norm_num
    linear_combination walshSign N k₀.val n * hcancel.symm
  · intro k _ hk; simp [dyadicIndicatorFun_on_dyadicIco N k k₀.val hmem₀, Fin.val_ne_of_ne hk.symm]
  · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
  where
    add_neg_cancel_left_comm_aux : -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 := by ring

/-- `D_N` equals the linear span of the first `2^N` Walsh functions `W_0, …, W_{2^N - 1}`. -/
theorem dyadicStepSubspace_eq_walsh_span (N : ℕ) :
    dyadicStepSubspace N = Submodule.span ℝ (walshL2Icc '' ↑(Finset.range (2 ^ N))) := by
  refine le_antisymm ?_ ?_
  · rw [dyadicStepSubspace_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    let wSum : L2UnitInterval := ∑ n : Fin (2 ^ N), walshHadamard N k n • walshL2Icc n.val
    have hw_mem : wSum ∈ dyadicStepSubspace N := Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (walshL2Icc_mem_dyadicStepSubspace n.isLt)
    have hinv : dyadicIndicatorL2 N k = wSum := by
      rw [eq_dyadicStepFromVec_of_mem_dyadicStepSubspace hw_mem]
      have hcoeff : ∀ j : Fin (2 ^ N), dyadicStepCoeff N wSum j = if j = k then 1 else 0 := by
        intro j
        simp only [wSum, dyadicStepCoeff_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
        have hterm : ∀ n : Fin (2 ^ N),
            walshHadamard N k n * ⟪walshL2Icc n.val, dyadicIndicatorL2 N j⟫_ℝ =
              walshHadamard N j n * (walshHadamard N)ᵀ n k := fun n ↦ by
          rw [real_inner_comm, inner_dyadicIndicatorL2_walshL2Icc_lt, Matrix.transpose_apply]; ring
        simp_rw [hterm]
        have hmul := congrArg (fun M ↦ M j k) (walshHadamard_mul_transpose N)
        rw [Matrix.mul_apply, Matrix.one_apply] at hmul
        exact hmul
      rw [dyadicStepFromVec_def, Finset.sum_eq_single k]
      · change _ = dyadicStepCoeff N wSum k • dyadicIndicatorL2 N k
        rw [hcoeff k]; simp
      · intro j _ hjk
        change dyadicStepCoeff N wSum j • dyadicIndicatorL2 N j = 0
        rw [hcoeff j]
        split_ifs with h
        · exact False.elim (hjk h)
        · exact zero_smul _ _
      · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
    rw [hinv]
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨n.val, Finset.mem_coe.mpr (Finset.mem_range.mpr n.isLt), rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    exact walshL2Icc_mem_dyadicStepSubspace (Finset.mem_range.mp (Finset.mem_coe.mp hn))

/-- Every `f ∈ D_N` is orthogonal to all Walsh functions `W_m` of frequency `m ≥ 2^N`. -/
theorem inner_walshL2Icc_eq_zero_of_mem_dyadicStepSubspace {N m : ℕ} {f : L2UnitInterval}
    (hf : f ∈ dyadicStepSubspace N) (hm : 2 ^ N ≤ m) : ⟪f, walshL2Icc m⟫_ℝ = 0 := by
  rw [dyadicStepSubspace_eq_walsh_span] at hf
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hf
  rintro _ ⟨n, hn, rfl⟩
  rw [Finset.mem_coe, Finset.mem_range] at hn
  rw [inner_walshL2Icc]
  split_ifs with h
  · omega
  · rfl

/-- Finite Walsh–Fourier expansion on `D_N`:
`dyadicStepFromVec N c = ∑_{n < 2^N} ((WH_N)ᵀ c)_n W_n`. -/
theorem dyadicStepFromVec_eq_walsh_sum (N : ℕ) (c : EuclideanSpace ℝ (Fin (2 ^ N))) :
    dyadicStepFromVec N c =
      ∑ n : Fin (2 ^ N), ((walshHadamard N)ᵀ *ᵥ c.ofLp) n • walshL2Icc n.val := by
  let rhs : L2UnitInterval :=
    ∑ n : Fin (2 ^ N), ((walshHadamard N)ᵀ *ᵥ c.ofLp) n • walshL2Icc n.val
  have hrhs_mem : rhs ∈ dyadicStepSubspace N :=
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (walshL2Icc_mem_dyadicStepSubspace n.isLt)
  change dyadicStepFromVec N c = rhs
  rw [eq_dyadicStepFromVec_of_mem_dyadicStepSubspace hrhs_mem]
  congr 1; ext k
  simp only [dyadicStepCoeff_apply, rhs, sum_inner, inner_smul_left, RCLike.conj_to_real]
  have hmul : ∑ n : Fin (2 ^ N),
      ((walshHadamard N)ᵀ *ᵥ c.ofLp) n * ⟪walshL2Icc n.val, dyadicIndicatorL2 N k⟫_ℝ =
      (walshHadamard N *ᵥ ((walshHadamard N)ᵀ *ᵥ c.ofLp)) k := by
    simp_rw [real_inner_comm, inner_dyadicIndicatorL2_walshL2Icc_lt]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hmul, walshHadamard_mulVec_transpose_mulVec]

/-- The filtration `(dyadicStepSubspace N)_{N ∈ ℕ}` is monotone increasing. -/
theorem dyadicStepSubspace_mono : Monotone dyadicStepSubspace := fun _ _ hMN ↦ by
  rw [dyadicStepSubspace_eq_walsh_span, dyadicStepSubspace_eq_walsh_span]
  exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr
    (Finset.range_mono (Nat.pow_le_pow_right (by omega) hMN))))

/-- The union of dyadic step subspaces `⨆ N, D_N` is dense in `L²[0, 1]`. -/
theorem dense_iSup_dyadicStepSubspace : (⨆ N, dyadicStepSubspace N).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← walshHilbertBasisIcc.dense_span, coe_walshHilbertBasisIcc]
  refine Submodule.topologicalClosure_mono ?_
  rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
  exact SetLike.mem_coe.mpr (Submodule.mem_iSup_of_mem (n + 1)
    (walshL2Icc_mem_dyadicStepSubspace (lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self)))

/-! ### Section 2.3: Linearized Partial Sum Operators, TWH & DTWH Matrices, and Lemma 2 -/

/-- A truncation map `Φ : ℝ → ℕ` is bounded and measurable on `[0, 1)`. -/
def IsBoundedMeasurableTruncation (Φ : ℝ → ℕ) : Prop :=
  Measurable Φ ∧ ∃ B : ℕ, ∀ t ∈ Set.Ico (0 : ℝ) 1, Φ t ≤ B

/-- Unfolding lemma for `IsBoundedMeasurableTruncation`. -/
theorem isBoundedMeasurableTruncation_def (Φ : ℝ → ℕ) :
    IsBoundedMeasurableTruncation Φ ↔ Measurable Φ ∧ ∃ B : ℕ, ∀ t ∈ Set.Ico (0 : ℝ) 1, Φ t ≤ B := by
  rw [IsBoundedMeasurableTruncation]

private noncomputable def truncatedWalshTermFun (Φ : ℝ → ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  {s : ℝ | n < Φ s}.indicator (walshFun n) t

private theorem memLp_truncatedWalshTermFun {Φ : ℝ → ℕ} (hmeas : Measurable Φ) (n : ℕ) :
    MemLp (truncatedWalshTermFun Φ n) 2 closedUnitIntervalVolume := by
  have hm : Measurable (truncatedWalshTermFun Φ n) :=
    (measurable_walshFun n).indicator (hmeas (measurableSet_Ioi (a := n)))
  refine MemLp.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with t; unfold truncatedWalshTermFun; by_cases ht : n < Φ t <;> simp [ht]

private noncomputable def truncatedWalshTermL2 (Φ : ℝ → ℕ) (hmeas : Measurable Φ) (n : ℕ) :
    L2UnitInterval :=
  (memLp_truncatedWalshTermFun hmeas n).toLp (truncatedWalshTermFun Φ n)

/-- The linearized Walsh–Fourier partial sum operator `S_Φ` on `L²[0, 1]`. -/
noncomputable def linearizedWalshPartialSum (Φ : ℝ → ℕ) (hΦ : IsBoundedMeasurableTruncation Φ) :
    L2UnitInterval →L[ℝ] L2UnitInterval :=
  ∑ n ∈ Finset.range hΦ.2.choose,
    (innerSL ℝ (walshL2Icc n)).smulRight (truncatedWalshTermL2 Φ hΦ.1 n)

/-- Almost-everywhere pointwise formula `(S_Φ f)(t) = ∑_{n < Φ(t)} ⟨f, W_n⟩ W_n(t)` on `[0, 1]`. -/
theorem coeFn_linearizedWalshPartialSum (Φ : ℝ → ℕ) (hΦ : IsBoundedMeasurableTruncation Φ)
    (f : L2UnitInterval) :
    (⇑(linearizedWalshPartialSum Φ hΦ f) : ℝ → ℝ) =ᵐ[closedUnitIntervalVolume]
      fun t ↦ ∑ n ∈ Finset.range (Φ t), ⟪f, walshL2Icc n⟫_ℝ * walshFun n t := by
  let B := hΦ.2.choose
  have hexpand : linearizedWalshPartialSum Φ hΦ f =
      ∑ n ∈ Finset.range B, ⟪f, walshL2Icc n⟫_ℝ • truncatedWalshTermL2 Φ hΦ.1 n := by
    simp [linearizedWalshPartialSum, B, real_inner_comm]
  rw [hexpand]
  have hae_sum := coeFn_finset_sum_smul (Finset.range B) (fun n ↦ ⟪f, walshL2Icc n⟫_ℝ)
    (fun n ↦ truncatedWalshTermL2 Φ hΦ.1 n) (fun n ↦ truncatedWalshTermFun Φ n)
    (fun n _ ↦ (memLp_truncatedWalshTermFun hΦ.1 n).coeFn_toLp)
  have hae_Ioo : ∀ᵐ t ∂closedUnitIntervalVolume, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [closedUnitIntervalVolume_eq_unitIntervalVolume, unitIntervalVolume_def]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae_sum, hae_Ioo] with t hsum ht
  have hsub := Finset.range_mono (hΦ.2.choose_spec t (Set.Ioo_subset_Ico_self ht))
  rw [hsum, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn; simp [truncatedWalshTermFun, hn]
  · intro n _ hnt
    rw [Finset.mem_range, not_lt] at hnt
    have hnot : ¬ (n < Φ t) := by omega
    simp [truncatedWalshTermFun, hnot]

/-- The `2^N × 2^N` truncated Walsh–Hadamard (TWH) matrix `W_{N, Φ}`. -/
noncomputable def truncatedWalshHadamard (N : ℕ) (Φ : Fin (2 ^ N) → ℕ) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  Matrix.of fun n k ↦ if n.val < Φ k then walshHadamard N n k else 0

/-- Unfolding lemma for `truncatedWalshHadamard`. -/
theorem truncatedWalshHadamard_def (N : ℕ) (Φ : Fin (2 ^ N) → ℕ) :
    truncatedWalshHadamard N Φ =
      Matrix.of fun n k ↦ if n.val < Φ k then walshHadamard N n k else 0 := by
  rw [truncatedWalshHadamard]

/-- Entrywise evaluation of `truncatedWalshHadamard`. -/
@[simp, grind =]
theorem truncatedWalshHadamard_apply (N : ℕ) (Φ : Fin (2 ^ N) → ℕ) (n k : Fin (2 ^ N)) :
    truncatedWalshHadamard N Φ n k = if n.val < Φ k then walshHadamard N n k else 0 := by
  rw [truncatedWalshHadamard, Matrix.of_apply]

/-- The `2^N × 2^N` dyadically truncated Walsh–Hadamard (DTWH) matrix. -/
noncomputable def dyadicTruncatedWH (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
  truncatedWalshHadamard N (fun k ↦ 2 ^ (r k).val)

/-- Unfolding lemma for `dyadicTruncatedWH`. -/
theorem dyadicTruncatedWH_def (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) :
    dyadicTruncatedWH N r = truncatedWalshHadamard N (fun k ↦ 2 ^ (r k).val) := by
  rw [dyadicTruncatedWH]

/-- Entrywise evaluation of `dyadicTruncatedWH`. -/
@[simp, grind =]
theorem dyadicTruncatedWH_apply (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)) (n k : Fin (2 ^ N)) :
    dyadicTruncatedWH N r n k = if n.val < 2 ^ (r k).val then walshHadamard N n k else 0 := by
  rw [dyadicTruncatedWH, truncatedWalshHadamard_apply]

private theorem isBoundedMeasurable_of_dyadicStep {N : ℕ} {Φ : ℝ → ℕ} (hmeas : Measurable Φ)
    {Φ_N : Fin (2 ^ N) → ℕ} (hbound : ∀ k, Φ_N k ≤ 2 ^ N)
    (hstep : ∀ k : Fin (2 ^ N), ∀ t ∈ dyadicIco N k.val, Φ t = Φ_N k) :
    IsBoundedMeasurableTruncation Φ := by
  refine ⟨hmeas, 2 ^ N, fun t ht ↦ ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hf0 : 0 ≤ ⌊(2 : ℝ) ^ N * t⌋ := Int.floor_nonneg.mpr (mul_nonneg hpos.le ht.1)
  have hf1 : ⌊(2 : ℝ) ^ N * t⌋ < (2 ^ N : ℕ) := by
    rw [Int.floor_lt]; push_cast; linarith [mul_lt_of_lt_one_right hpos ht.2]
  let k : Fin (2 ^ N) := ⟨(⌊(2 : ℝ) ^ N * t⌋).toNat, (Int.toNat_lt hf0).mpr hf1⟩
  rw [hstep k t ((mem_dyadicIco_iff N k.val t).mpr (Int.toNat_of_nonneg hf0).symm)]
  exact hbound k

/-- Synthesis representation of `S_Φ f` when `Φ` is constant on level-`N` dyadic intervals. -/
theorem linearizedWalshPartialSum_eq_dyadicStepFromVec {N : ℕ} {Φ : ℝ → ℕ}
    (hΦ : IsBoundedMeasurableTruncation Φ) {Φ_N : Fin (2 ^ N) → ℕ}
    (hbound : ∀ k, Φ_N k ≤ 2 ^ N)
    (hstep : ∀ k : Fin (2 ^ N), ∀ t ∈ dyadicIco N k.val, Φ t = Φ_N k) (f : L2UnitInterval) :
    linearizedWalshPartialSum Φ hΦ f =
      dyadicStepFromVec N
        (toLp 2 ((truncatedWalshHadamard N Φ_N)ᵀ *ᵥ fun n ↦ ⟪f, walshL2Icc n.val⟫_ℝ)) := by
  let vec : Fin (2 ^ N) → ℝ :=
    (truncatedWalshHadamard N Φ_N)ᵀ *ᵥ fun n ↦ ⟪f, walshL2Icc n.val⟫_ℝ
  rw [Lp.ext_iff, dyadicStepFromVec_def]
  have hae_rhs := coeFn_finset_sum_smul Finset.univ vec (dyadicIndicatorL2 N)
    (dyadicIndicatorFun N) (fun k _ ↦ coeFn_dyadicIndicatorL2 N k)
  have hae_Ioo : ∀ᵐ t ∂closedUnitIntervalVolume, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [closedUnitIntervalVolume_eq_unitIntervalVolume, unitIntervalVolume_def]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [coeFn_linearizedWalshPartialSum Φ hΦ f, hae_rhs, hae_Ioo] with t hlhs hrhs ht
  rw [hlhs, hrhs]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hf0 : 0 ≤ ⌊(2 : ℝ) ^ N * t⌋ := Int.floor_nonneg.mpr (mul_nonneg hpos.le ht.1.le)
  have hf1 : ⌊(2 : ℝ) ^ N * t⌋ < (2 ^ N : ℕ) := by
    rw [Int.floor_lt]; push_cast; linarith [mul_lt_of_lt_one_right hpos ht.2]
  let k₀ : Fin (2 ^ N) := ⟨(⌊(2 : ℝ) ^ N * t⌋).toNat, (Int.toNat_lt hf0).mpr hf1⟩
  have hmem₀ : t ∈ dyadicIco N k₀.val :=
    (mem_dyadicIco_iff N k₀.val t).mpr (Int.toNat_of_nonneg hf0).symm
  rw [hstep k₀ t hmem₀, Finset.sum_eq_single k₀]
  · simp only [dyadicIndicatorFun_on_dyadicIco N k₀ k₀.val hmem₀, ↓reduceIte, vec,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, truncatedWalshHadamard_apply,
      walshHadamard_apply]
    rw [Fin.sum_univ_eq_sum_range
      (fun n ↦ (if n < Φ_N k₀ then ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N n k₀.val else 0) *
        ⟪f, walshL2Icc n⟫_ℝ), Finset.sum_mul,
      ← Finset.sum_subset (Finset.range_mono (hbound k₀))]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      simp only [hn, ↓reduceIte, walshFun_on_dyadicIco hmem₀ (lt_of_lt_of_le hn (hbound k₀)),
        walshSign_comm N k₀.val n, inv_two_pow_sqrt_eq_rpow]
      have hcancel : (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ ((N : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add zero_lt_two, show -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 by ring]; norm_num
      linear_combination ⟪f, walshL2Icc n⟫_ℝ * walshSign N n k₀.val * hcancel.symm
    · intro n _ hnk; rw [Finset.mem_range, not_lt] at hnk
      have hnot : ¬ (n < Φ_N k₀) := by omega
      simp [hnot]
  · intro k _ hk; simp [dyadicIndicatorFun_on_dyadicIco N k k₀.val hmem₀, Fin.val_ne_of_ne hk.symm]
  · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))

/-- When `Φ` is constant on level-`N` dyadic intervals with values `≤ 2^N`, `S_Φ` maps all of
`L²[0, 1]` into `dyadicStepSubspace N`. -/
theorem linearizedWalshPartialSum_mem_dyadicStepSubspace {N : ℕ} {Φ : ℝ → ℕ}
    (hΦ : IsBoundedMeasurableTruncation Φ) {Φ_N : Fin (2 ^ N) → ℕ}
    (hbound : ∀ k, Φ_N k ≤ 2 ^ N)
    (hstep : ∀ k : Fin (2 ^ N), ∀ t ∈ dyadicIco N k.val, Φ t = Φ_N k) (f : L2UnitInterval) :
    linearizedWalshPartialSum Φ hΦ f ∈ dyadicStepSubspace N := by
  rw [linearizedWalshPartialSum_eq_dyadicStepFromVec hΦ hbound hstep f]
  exact dyadicStepFromVec_mem_dyadicStepSubspace N _

/-- When `Φ` is constant on level-`N` dyadic intervals with values `≤ 2^N`, `S_Φ f` depends only on
the projection of `f` onto `dyadicStepSubspace N`. -/
theorem linearizedWalshPartialSum_eq_on_proj {N : ℕ} {Φ : ℝ → ℕ}
    (hΦ : IsBoundedMeasurableTruncation Φ) {Φ_N : Fin (2 ^ N) → ℕ}
    (hbound : ∀ k, Φ_N k ≤ 2 ^ N)
    (hstep : ∀ k : Fin (2 ^ N), ∀ t ∈ dyadicIco N k.val, Φ t = Φ_N k) (f : L2UnitInterval) :
    linearizedWalshPartialSum Φ hΦ f =
      linearizedWalshPartialSum Φ hΦ (dyadicStepFromVec N (toLp 2 (dyadicStepCoeff N f))) := by
  rw [linearizedWalshPartialSum_eq_dyadicStepFromVec hΦ hbound hstep f,
    linearizedWalshPartialSum_eq_dyadicStepFromVec hΦ hbound hstep]
  congr 3; ext n; rw [inner_dyadicStepFromVec_walshL2Icc]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, dyadicStepCoeff_apply]
  have hexp : walshL2Icc n.val =
      ∑ k : Fin (2 ^ N), walshHadamard N k n • dyadicIndicatorL2 N k := by
    rw [eq_dyadicStepFromVec_of_mem_dyadicStepSubspace (walshL2Icc_mem_dyadicStepSubspace n.isLt),
      dyadicStepFromVec_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [dyadicStepCoeff_apply, real_inner_comm, inner_dyadicIndicatorL2_walshL2Icc_lt]
  conv_lhs => rw [hexp, inner_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, mul_comm]

/-- Matrix representation of `S_Φ` on `dyadicStepSubspace N`. -/
theorem dyadicStepCoeff_linearizedWalshPartialSum {N : ℕ} {Φ : ℝ → ℕ}
    (hΦ : IsBoundedMeasurableTruncation Φ) {Φ_N : Fin (2 ^ N) → ℕ}
    (hbound : ∀ k, Φ_N k ≤ 2 ^ N)
    (hstep : ∀ k : Fin (2 ^ N), ∀ t ∈ dyadicIco N k.val, Φ t = Φ_N k)
    (c : EuclideanSpace ℝ (Fin (2 ^ N))) :
    dyadicStepCoeff N (linearizedWalshPartialSum Φ hΦ (dyadicStepFromVec N c)) =
      ((truncatedWalshHadamard N Φ_N)ᵀ * (walshHadamard N)ᵀ) *ᵥ c.ofLp := by
  rw [linearizedWalshPartialSum_eq_dyadicStepFromVec hΦ hbound hstep]; ext k
  rw [dyadicStepCoeff_dyadicStepFromVec]
  change ((truncatedWalshHadamard N Φ_N)ᵀ *ᵥ
      fun n ↦ ⟪dyadicStepFromVec N c, walshL2Icc n.val⟫_ℝ) k =
    (((truncatedWalshHadamard N Φ_N)ᵀ * (walshHadamard N)ᵀ) *ᵥ c.ofLp) k
  rw [← Matrix.mulVec_mulVec]
  exact congrFun (congrArg _ (funext fun n ↦ inner_dyadicStepFromVec_walshL2Icc N c n)) k

private theorem norm_dyadicStepCoeff_le (N : ℕ) (f : L2UnitInterval) :
    ‖toLp 2 (dyadicStepCoeff N f)‖ ≤ ‖f‖ := by
  let p := dyadicStepFromVec N (toLp 2 (dyadicStepCoeff N f))
  have horth : ⟪f - p, p⟫_ℝ = 0 := by
    have hp_def : p = ∑ k : Fin (2 ^ N), dyadicStepCoeff N f k • dyadicIndicatorL2 N k :=
      dyadicStepFromVec_def N _
    conv_rhs in ⟪f - p, p⟫_ℝ => rw [hp_def]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_smul_right, inner_sub_left]
    have hpk := dyadicStepCoeff_dyadicStepFromVec N (toLp 2 (dyadicStepCoeff N f)) k
    rw [dyadicStepCoeff_apply] at hpk
    change dyadicStepCoeff N f k * (⟪f, dyadicIndicatorL2 N k⟫_ℝ - ⟪p, dyadicIndicatorL2 N k⟫_ℝ) = 0
    rw [hpk, ← dyadicStepCoeff_apply, sub_self, mul_zero]
  have hpyth : ‖f‖ ^ 2 = ‖f - p‖ ^ 2 + ‖p‖ ^ 2 := by
    conv_lhs => rw [(sub_add_cancel f p).symm]
    rw [norm_add_sq_real, horth]; ring
  rw [← norm_dyadicStepFromVec N (toLp 2 (dyadicStepCoeff N f))]
  nlinarith [sq_nonneg ‖f - p‖, norm_nonneg f, norm_nonneg p]

private theorem opNorm_mul_walshHadamard_transpose {N : ℕ}
    (A : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ) : ‖A * (walshHadamard N)ᵀ‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · calc ‖A * (walshHadamard N)ᵀ‖ ≤ ‖A‖ * ‖(walshHadamard N)ᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖A‖ := by rw [transpose_walshHadamard, opNorm_walshHadamard, mul_one]
  · calc ‖A‖ = ‖A * (walshHadamard N)ᵀ * walshHadamard N‖ := by
          rw [Matrix.mul_assoc, transpose_mul_walshHadamard, Matrix.mul_one]
      _ ≤ ‖A * (walshHadamard N)ᵀ‖ * ‖walshHadamard N‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖A * (walshHadamard N)ᵀ‖ := by rw [opNorm_walshHadamard, mul_one]

/-- Exact `L² → L²` operator-norm representation `‖S_Φ‖ = ‖W_{N, Φ_N}‖`. -/
theorem opNorm_linearizedWalshPartialSum_eq {N : ℕ} {Φ : ℝ → ℕ}
    (hΦ : IsBoundedMeasurableTruncation Φ) {Φ_N : Fin (2 ^ N) → ℕ}
    (hbound : ∀ k, Φ_N k ≤ 2 ^ N)
    (hstep : ∀ k : Fin (2 ^ N), ∀ t ∈ dyadicIco N k.val, Φ t = Φ_N k) :
    ‖linearizedWalshPartialSum Φ hΦ‖ = ‖truncatedWalshHadamard N Φ_N‖ := by
  let M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℝ :=
    (truncatedWalshHadamard N Φ_N)ᵀ * (walshHadamard N)ᵀ
  have hM_norm : ‖M‖ = ‖truncatedWalshHadamard N Φ_N‖ := by
    rw [opNorm_mul_walshHadamard_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial (truncatedWalshHadamard N Φ_N),
      Matrix.l2_opNorm_conjTranspose]
  rw [← hM_norm]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun f ↦ ?_
    let c : EuclideanSpace ℝ (Fin (2 ^ N)) := toLp 2 (dyadicStepCoeff N f)
    rw [linearizedWalshPartialSum_eq_on_proj hΦ hbound hstep f]
    have hmem := linearizedWalshPartialSum_mem_dyadicStepSubspace hΦ hbound hstep
      (dyadicStepFromVec N c)
    rw [eq_dyadicStepFromVec_of_mem_dyadicStepSubspace hmem, norm_dyadicStepFromVec,
      dyadicStepCoeff_linearizedWalshPartialSum hΦ hbound hstep c]
    calc ‖toLp 2 (M *ᵥ c.ofLp)‖ ≤ ‖M‖ * ‖c‖ := M.l2_opNorm_mulVec c
      _ ≤ ‖M‖ * ‖f‖ := mul_le_mul_of_nonneg_left (norm_dyadicStepCoeff_le N f) (norm_nonneg M)
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c ↦ ?_
    have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) M c =
        toLp 2 (dyadicStepCoeff N (linearizedWalshPartialSum Φ hΦ (dyadicStepFromVec N c))) := by
      rw [dyadicStepCoeff_linearizedWalshPartialSum hΦ hbound hstep c]; rfl
    rw [heq, ← norm_dyadicStepFromVec N, ← eq_dyadicStepFromVec_of_mem_dyadicStepSubspace
      (linearizedWalshPartialSum_mem_dyadicStepSubspace hΦ hbound hstep (dyadicStepFromVec N c))]
    calc ‖linearizedWalshPartialSum Φ hΦ (dyadicStepFromVec N c)‖
        ≤ ‖linearizedWalshPartialSum Φ hΦ‖ * ‖dyadicStepFromVec N c‖ :=
          (linearizedWalshPartialSum Φ hΦ).le_opNorm _
      _ = ‖linearizedWalshPartialSum Φ hΦ‖ * ‖c‖ := by rw [norm_dyadicStepFromVec]

/-- Bitwise XOR operation on `Fin (2^N)`. -/
def xorFin (N : ℕ) (m j : Fin (2 ^ N)) : Fin (2 ^ N) :=
  ⟨j.val ^^^ m.val, xor_lt_two_pow j.isLt m.isLt⟩

/-- Coordinate value of `xorFin N m j`. -/
@[simp, grind =]
theorem val_xorFin (N : ℕ) (m j : Fin (2 ^ N)) : (xorFin N m j).val = j.val ^^^ m.val := by
  rw [xorFin]

/-- `xorFin N m` is an involution on `Fin (2^N)`. -/
@[simp, grind =]
theorem xorFin_xorFin (N : ℕ) (m j : Fin (2 ^ N)) : xorFin N m (xorFin N m j) = j := by
  ext; simp [Nat.xor_assoc, Nat.xor_self]

/-- Permutation of `Fin (2^N)` given by XOR translation `j ↦ j ⊕ m`. -/
def xorFinEquiv (N : ℕ) (m : Fin (2 ^ N)) : Equiv.Perm (Fin (2 ^ N)) where
  toFun := xorFin N m
  invFun := xorFin N m
  left_inv := xorFin_xorFin N m
  right_inv := xorFin_xorFin N m

/-- Gram matrix conjugation identity for XOR-permuted TWH matrices. -/
theorem gram_truncatedWalshHadamard_comp_xorFin (N : ℕ) (Φ : Fin (2 ^ N) → ℕ)
    (m j k : Fin (2 ^ N)) :
    ((truncatedWalshHadamard N (fun l ↦ Φ (xorFin N m l)))ᵀ *
      truncatedWalshHadamard N (fun l ↦ Φ (xorFin N m l))) j k =
      ((truncatedWalshHadamard N Φ)ᵀ * truncatedWalshHadamard N Φ)
        (xorFin N m j) (xorFin N m k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, truncatedWalshHadamard_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hnj : n.val < Φ (xorFin N m j) <;> by_cases hnk : n.val < Φ (xorFin N m k)
  · simp only [hnj, hnk, ↓reduceIte, walshHadamard_apply, val_xorFin]
    rw [walshSign_xor_right N n.val j.val m.val, walshSign_xor_right N n.val k.val m.val]
    have hsq : walshSign N n.val m.val * walshSign N n.val m.val = 1 := by
      rw [← walshFun_on_dyadicIco (left_endpoint_mem_dyadicIco N n.val) m.isLt, ← sq, walshFun_sq]
    linear_combination ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N n.val j.val *
      (((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N n.val k.val) * hsq.symm
  · simp [hnj, hnk]
  · simp [hnj, hnk]
  · simp [hnj, hnk]

/-- XOR column-equivalence preserves the operator norm of any TWH matrix. -/
theorem opNorm_truncatedWalshHadamard_comp_xorFin (N : ℕ) (Φ : Fin (2 ^ N) → ℕ)
    (m : Fin (2 ^ N)) :
    ‖truncatedWalshHadamard N (fun k ↦ Φ (xorFin N m k))‖ = ‖truncatedWalshHadamard N Φ‖ := by
  have hle : ∀ (Ψ : Fin (2 ^ N) → ℕ),
      ‖truncatedWalshHadamard N (fun k ↦ Ψ (xorFin N m k))‖ ≤ ‖truncatedWalshHadamard N Ψ‖ := by
    intro Ψ
    let A := truncatedWalshHadamard N (fun k ↦ Ψ (xorFin N m k))
    let B := truncatedWalshHadamard N Ψ
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
    let y : EuclideanSpace ℝ (Fin (2 ^ N)) := toLp 2 (fun k ↦ x (xorFin N m k))
    have hy_norm : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp (xorFinEquiv N m) (fun k ↦ ‖x k‖ ^ 2)
    have hnorm_eq : ‖toLp 2 (A *ᵥ x.ofLp)‖ = ‖toLp 2 (B *ᵥ y.ofLp)‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
      have hsign_sq : walshSign N n.val m.val * walshSign N n.val m.val = 1 := by
        rw [← walshFun_on_dyadicIco (left_endpoint_mem_dyadicIco N n.val) m.isLt, ← sq, walshFun_sq]
      have hterm : ∑ k : Fin (2 ^ N), A n k * x k =
          walshSign N n.val m.val * ∑ k : Fin (2 ^ N), B n k * y k := by
        rw [← Equiv.sum_comp (xorFinEquiv N m) (fun k ↦ B n k * y k), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change A n k * x k =
          walshSign N n.val m.val * (B n (xorFin N m k) * x (xorFin N m (xorFin N m k)))
        rw [xorFin_xorFin]
        simp only [A, B, truncatedWalshHadamard_apply, walshHadamard_apply, val_xorFin]
        split_ifs with hnk
        · rw [walshSign_xor_right N n.val k.val m.val]
          linear_combination ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N n.val k.val * x.ofLp k *
            hsign_sq.symm
        · ring
      change (∑ k : Fin (2 ^ N), A n k * x k) ^ 2 = (∑ k : Fin (2 ^ N), B n k * y k) ^ 2
      rw [hterm, mul_pow, sq, hsign_sq, one_mul]
    change ‖toLp 2 (A *ᵥ x.ofLp)‖ ≤ ‖B‖ * ‖x‖
    rw [hnorm_eq, ← hy_norm]; exact B.l2_opNorm_mulVec y
  refine le_antisymm (hle Φ) ?_
  have hinv : (fun k ↦ Φ (xorFin N m (xorFin N m k))) = Φ :=
    funext fun k ↦ congrArg Φ (xorFin_xorFin N m k)
  simpa [hinv] using hle (fun k ↦ Φ (xorFin N m k))

/-- Specialization of XOR column-equivalence to DTWH matrices. -/
theorem opNorm_dyadicTruncatedWH_comp_xorFin (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (m : Fin (2 ^ N)) :
    ‖dyadicTruncatedWH N (fun k ↦ r (xorFin N m k))‖ = ‖dyadicTruncatedWH N r‖ :=
  opNorm_truncatedWalshHadamard_comp_xorFin N (fun k ↦ 2 ^ (r k).val) m

/-- Prefix scaling property of `walshSign` for `m ≤ N` and `n < 2^m`. -/
theorem walshSign_prefix {N m n j : ℕ} (hm : m ≤ N) (hn : n < 2 ^ m) :
    walshSign N n j = walshSign m n (j / 2 ^ (N - m)) := by
  rw [walshSign_comm N n j, walshSign_comm m n (j / 2 ^ (N - m)), walshSign_def, walshSign_def,
    ← Finset.prod_subset (Finset.range_mono hm)]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hdiv : j / 2 ^ (N - m) / 2 ^ (m - 1 - i) = j / 2 ^ (N - 1 - i) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
    rw [hdiv]
  · intro i _ him; rw [Finset.mem_range, not_lt] at him
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) him))]; simp

/-- Explicit formula for every entry of the Gram matrix `(W)ᵀ * W` of a DTWH matrix. -/
theorem gram_dyadicTruncatedWH_apply (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (j k : Fin (2 ^ N)) :
    ((dyadicTruncatedWH N r)ᵀ * dyadicTruncatedWH N r) j k =
      if j.val / 2 ^ (N - min (r j).val (r k).val) =
          k.val / 2 ^ (N - min (r j).val (r k).val) then
        (min (2 ^ (r j).val) (2 ^ (r k).val) : ℝ) / (2 : ℝ) ^ N
      else 0 := by
  let m := min (r j).val (r k).val
  have hmN : m ≤ N := le_trans (min_le_left _ _) (Nat.lt_succ_iff.mp (r j).isLt)
  have hpow_min : min (2 ^ (r j).val) (2 ^ (r k).val) = 2 ^ m :=
    (Monotone.map_min (fun a b hab ↦ Nat.pow_le_pow_right (by omega) hab)).symm
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dyadicTruncatedWH_apply, walshHadamard_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun n ↦ (if n < 2 ^ (r j).val then ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N n j.val else 0) *
      (if n < 2 ^ (r k).val then ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N n k.val else 0)),
    ← Finset.sum_subset (Finset.range_mono (Nat.pow_le_pow_right (by omega) hmN))]
  · have hterm : ∀ n ∈ Finset.range (2 ^ m),
        (if n < 2 ^ (r j).val then ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N n j.val else 0) *
          (if n < 2 ^ (r k).val then ((2 : ℝ) ^ N)⁻¹.sqrt * walshSign N n k.val else 0) =
          ((2 : ℝ) ^ N)⁻¹ *
            (walshSign m (j.val / 2 ^ (N - m)) n * walshSign m (k.val / 2 ^ (N - m)) n) := by
      intro n hn; rw [Finset.mem_range] at hn
      have hnj := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (min_le_left _ _))
      have hnk := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (min_le_right _ _))
      simp only [hnj, hnk, ↓reduceIte, walshSign_prefix hmN hn, walshSign_comm m n]
      have hsq := inv_two_pow_sqrt_mul_self N
      linear_combination walshSign m (j.val / 2 ^ (N - m)) n *
        walshSign m (k.val / 2 ^ (N - m)) n * hsq
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hj_div : j.val / 2 ^ (N - m) < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show m + (N - m) = N by omega]
      exact j.isLt
    have hk_div : k.val / 2 ^ (N - m) < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show m + (N - m) = N by omega]
      exact k.isLt
    rw [sum_walshSign_mul m _ _ hj_div hk_div]
    have hpow_min_real : min ((2 : ℝ) ^ (r j).val) ((2 : ℝ) ^ (r k).val) = (2 : ℝ) ^ m :=
      (Monotone.map_min (fun a b hab ↦ pow_le_pow_right₀ (by norm_num) hab)).symm
    change _ = if j.val / 2 ^ (N - m) = k.val / 2 ^ (N - m) then
      min ((2 : ℝ) ^ (r j).val) ((2 : ℝ) ^ (r k).val) / (2 : ℝ) ^ N else 0
    rw [hpow_min_real]
    split_ifs
    · ring
    · simp
  · intro n _ hnm; rw [Finset.mem_range, not_lt, ← hpow_min] at hnm
    have hnot : ¬ (n < 2 ^ (r j).val ∧ n < 2 ^ (r k).val) := by rw [← lt_min_iff]; omega
    by_cases hnj : n < 2 ^ (r j).val
    · have hnk : ¬ (n < 2 ^ (r k).val) := fun hk ↦ hnot ⟨hnj, hk⟩
      simp [hnj, hnk]
    · simp [hnj]

/-- Every entry of the Gram matrix of a DTWH matrix is nonnegative. -/
theorem gram_dyadicTruncatedWH_nonneg (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (j k : Fin (2 ^ N)) : 0 ≤ ((dyadicTruncatedWH N r)ᵀ * dyadicTruncatedWH N r) j k := by
  rw [gram_dyadicTruncatedWH_apply]; split_ifs
  · positivity
  · exact le_rfl

/-- Prefix-equality characterization of non-orthogonality for two columns of a DTWH matrix. -/
theorem dyadicTruncatedWH_col_dotProduct_ne_zero_iff (N : ℕ)
    (r : Fin (2 ^ N) → Fin (N + 1)) (j k : Fin (2 ^ N)) :
    (fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) ≠ 0 ↔
      j.val / 2 ^ (N - min (r j).val (r k).val) =
        k.val / 2 ^ (N - min (r j).val (r k).val) := by
  have hgram : (fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) =
      ((dyadicTruncatedWH N r)ᵀ * dyadicTruncatedWH N r) j k := by
    simp [Matrix.mul_apply, dotProduct]
  rw [hgram, gram_dyadicTruncatedWH_apply]
  split_ifs with heq
  · simp only [heq, iff_true]
    have hmin_pos : (0 : ℝ) < (min (2 ^ (r j).val) (2 ^ (r k).val) : ℝ) := by
      exact_mod_cast lt_min (Nat.two_pow_pos _) (Nat.two_pow_pos _)
    positivity
  · simp [heq]

/-- Two columns of a DTWH matrix are either orthogonal or agree up to the shorter truncation. -/
theorem dyadicTruncatedWH_col_orthogonal_or_eq (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (j k : Fin (2 ^ N)) :
    ((fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) = 0) ∨
      (∀ n : Fin (2 ^ N), n.val < min (2 ^ (r j).val) (2 ^ (r k).val) →
        dyadicTruncatedWH N r n j = dyadicTruncatedWH N r n k) := by
  by_cases hdot : (fun n ↦ dyadicTruncatedWH N r n j) ⬝ᵥ (fun n ↦ dyadicTruncatedWH N r n k) = 0
  · exact Or.inl hdot
  · refine Or.inr fun n hn ↦ ?_
    have hdiv := (dyadicTruncatedWH_col_dotProduct_ne_zero_iff N r j k).mp hdot
    let m := min (r j).val (r k).val
    have hmN : m ≤ N := le_trans (min_le_left _ _) (Nat.lt_succ_iff.mp (r j).isLt)
    have hpow_min : min (2 ^ (r j).val) (2 ^ (r k).val) = 2 ^ m :=
      (Monotone.map_min (fun a b hab ↦ Nat.pow_le_pow_right (by omega) hab)).symm
    have hnm : n.val < 2 ^ m := by rwa [← hpow_min]
    simp only [dyadicTruncatedWH_apply, (lt_min_iff.mp hn).1, (lt_min_iff.mp hn).2, ↓reduceIte,
      walshHadamard_apply]
    rw [walshSign_prefix hmN hnm, walshSign_prefix hmN hnm, hdiv]

/-! ### Conjectures on Uniform $L^2$-Bounds for Linearized Partial Sum Operators -/

/-- A measurable truncation `Φ : ℝ → ℕ` belongs to the dyadic step truncation class `D`. -/
def IsDyadicStepTruncation (Φ : ℝ → ℕ) : Prop :=
  Measurable Φ ∧ ∃ M : ℕ, ∀ k : Fin (2 ^ M), ∃ r : Fin (M + 1),
    ∀ t ∈ dyadicIco M k.val, Φ t = 2 ^ r.val

/-- Unfolding lemma for `IsDyadicStepTruncation`. -/
theorem isDyadicStepTruncation_def (Φ : ℝ → ℕ) :
    IsDyadicStepTruncation Φ ↔ Measurable Φ ∧ ∃ M : ℕ, ∀ k : Fin (2 ^ M), ∃ r : Fin (M + 1),
      ∀ t ∈ dyadicIco M k.val, Φ t = 2 ^ r.val := by rw [IsDyadicStepTruncation]

/-- Every dyadic step truncation is a bounded measurable truncation on `[0, 1)`. -/
theorem IsDyadicStepTruncation.isBoundedMeasurableTruncation {Φ : ℝ → ℕ}
    (hΦ : IsDyadicStepTruncation Φ) : IsBoundedMeasurableTruncation Φ := by
  rcases hΦ with ⟨hmeas, M, hM⟩
  let r : Fin (2 ^ M) → Fin (M + 1) := fun k ↦ (hM k).choose
  exact isBoundedMeasurable_of_dyadicStep hmeas
    (fun k ↦ Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (r k).isLt))
    (fun k t ht ↦ (hM k).choose_spec t ht)

/-- Operator norms `‖S_Φ‖_{L² → L²}` over all dyadic step truncations `Φ ∈ D`. -/
def dyadicStepNormSet : Set ℝ :=
  { s : ℝ | ∃ (Φ : ℝ → ℕ) (hΦ : IsBoundedMeasurableTruncation Φ),
    IsDyadicStepTruncation Φ ∧ s = ‖linearizedWalshPartialSum Φ hΦ‖ }

/-- Unfolding lemma for `dyadicStepNormSet`. -/
theorem mem_dyadicStepNormSet_iff (s : ℝ) :
    s ∈ dyadicStepNormSet ↔ ∃ (Φ : ℝ → ℕ) (hΦ : IsBoundedMeasurableTruncation Φ),
      IsDyadicStepTruncation Φ ∧ s = ‖linearizedWalshPartialSum Φ hΦ‖ := by
  rw [dyadicStepNormSet, Set.mem_ofPred_eq]

private noncomputable def dyadicTruncationMap (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (t : ℝ) : ℕ := ∑ k : Fin (2 ^ N), (dyadicIco N k.val).indicator (fun _ ↦ 2 ^ (r k).val) t

private theorem dyadicTruncationMap_on_dyadicIco (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1))
    (k : Fin (2 ^ N)) {t : ℝ} (ht : t ∈ dyadicIco N k.val) :
    dyadicTruncationMap N r t = 2 ^ (r k).val := by
  unfold dyadicTruncationMap; rw [Finset.sum_eq_single k]
  · exact Set.indicator_of_mem ht _
  · intro j _ hjk
    refine Set.indicator_of_notMem (fun htj ↦ hjk ?_) _
    ext; exact_mod_cast ((mem_dyadicIco_iff N j.val t).mp htj).symm.trans
      ((mem_dyadicIco_iff N k.val t).mp ht)
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private theorem isDyadicStepTruncation_dyadicTruncationMap (N : ℕ)
    (r : Fin (2 ^ N) → Fin (N + 1)) : IsDyadicStepTruncation (dyadicTruncationMap N r) :=
  ⟨Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.indicator (measurableSet_dyadicIco N k.val),
    N, fun k ↦ ⟨r k, fun _ ht ↦ dyadicTruncationMap_on_dyadicIco N r k ht⟩⟩

/-- `dyadicStepNormSet` is nonempty. -/
theorem dyadicStepNormSet_nonempty : dyadicStepNormSet.Nonempty := by
  have hd := isDyadicStepTruncation_dyadicTruncationMap 0 (fun _ ↦ 0)
  exact ⟨_, _, hd.isBoundedMeasurableTruncation, hd, rfl⟩

/-- **Dyadic Uniform Bound Conjecture** (Joseph D. Lakey, *Towards direct $L^2$-bounds for maximal
partial sums of Walsh–Fourier series: The case of dyadic partial sums*, arXiv:2602.17627, 2026):
`sup_{Φ ∈ D} ‖S_Φ‖_{L² → L²} ≤ 1 + √2 / 2`. -/
def DyadicUniformBoundConjecture : Prop :=
  BddAbove dyadicStepNormSet ∧ sSup dyadicStepNormSet ≤ 1 + Real.sqrt 2 / 2

/-- Unfolding lemma for `DyadicUniformBoundConjecture`. -/
theorem dyadicUniformBoundConjecture_def :
    DyadicUniformBoundConjecture ↔
      BddAbove dyadicStepNormSet ∧ sSup dyadicStepNormSet ≤ 1 + Real.sqrt 2 / 2 := by
  rw [DyadicUniformBoundConjecture]

/-- Matrix characterization of `DyadicUniformBoundConjecture` over all DTWH matrices. -/
theorem dyadicUniformBoundConjecture_iff_dtwh :
    DyadicUniformBoundConjecture ↔
      ∀ (N : ℕ) (r : Fin (2 ^ N) → Fin (N + 1)), ‖dyadicTruncatedWH N r‖ ≤ 1 + Real.sqrt 2 / 2 := by
  constructor
  · rintro ⟨hbdd, hsup⟩ N r
    let Φ := dyadicTruncationMap N r
    have hd := isDyadicStepTruncation_dyadicTruncationMap N r
    have hΦ := hd.isBoundedMeasurableTruncation
    have hnorm := opNorm_linearizedWalshPartialSum_eq hΦ
      (fun k ↦ Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (r k).isLt))
      (fun k _ ht ↦ dyadicTruncationMap_on_dyadicIco N r k ht)
    exact le_trans (le_csSup hbdd ⟨Φ, hΦ, hd, hnorm.symm⟩) hsup
  · intro hall
    have hub : ∀ s ∈ dyadicStepNormSet, s ≤ 1 + Real.sqrt 2 / 2 := by
      rintro s ⟨Φ, hΦ, ⟨_, M, hM⟩, rfl⟩
      let r : Fin (2 ^ M) → Fin (M + 1) := fun k ↦ (hM k).choose
      rw [opNorm_linearizedWalshPartialSum_eq hΦ
        (fun k ↦ Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (r k).isLt))
        (fun k t ht ↦ (hM k).choose_spec t ht)]
      exact hall M r
    exact ⟨⟨1 + Real.sqrt 2 / 2, hub⟩, csSup_le dyadicStepNormSet_nonempty hub⟩

/-- Operator norms `‖S_Φ‖_{L² → L²}` over all bounded measurable truncations `Φ : ℝ → ℕ`. -/
def boundedTruncationNormSet : Set ℝ :=
  { s : ℝ | ∃ (Φ : ℝ → ℕ) (hΦ : IsBoundedMeasurableTruncation Φ),
    s = ‖linearizedWalshPartialSum Φ hΦ‖ }

/-- Unfolding lemma for `boundedTruncationNormSet`. -/
theorem mem_boundedTruncationNormSet_iff (s : ℝ) :
    s ∈ boundedTruncationNormSet ↔ ∃ (Φ : ℝ → ℕ) (hΦ : IsBoundedMeasurableTruncation Φ),
      s = ‖linearizedWalshPartialSum Φ hΦ‖ := by rw [boundedTruncationNormSet, Set.mem_ofPred_eq]

/-- `boundedTruncationNormSet` is nonempty. -/
theorem boundedTruncationNormSet_nonempty : boundedTruncationNormSet.Nonempty := by
  rcases dyadicStepNormSet_nonempty with ⟨_, Φ, hΦ, _, rfl⟩; exact ⟨_, Φ, hΦ, rfl⟩

/-- **General Uniform Bound Conjecture** (Joseph D. Lakey, *Towards direct $L^2$-bounds for maximal
partial sums of Walsh–Fourier series: The case of dyadic partial sums*, arXiv:2602.17627, 2026):
`sup_{Φ ∈ M} ‖S_Φ‖_{L² → L²} ≤ 2 + √2 / 2`. -/
def GeneralUniformBoundConjecture : Prop :=
  BddAbove boundedTruncationNormSet ∧ sSup boundedTruncationNormSet ≤ 2 + Real.sqrt 2 / 2

/-- Unfolding lemma for `GeneralUniformBoundConjecture`. -/
theorem generalUniformBoundConjecture_def :
    GeneralUniformBoundConjecture ↔
      BddAbove boundedTruncationNormSet ∧ sSup boundedTruncationNormSet ≤ 2 + Real.sqrt 2 / 2 := by
  rw [GeneralUniformBoundConjecture]

/-- Pointwise characterization of `GeneralUniformBoundConjecture`. -/
theorem generalUniformBoundConjecture_iff :
    GeneralUniformBoundConjecture ↔
      ∀ (Φ : ℝ → ℕ) (hΦ : IsBoundedMeasurableTruncation Φ),
        ‖linearizedWalshPartialSum Φ hΦ‖ ≤ 2 + Real.sqrt 2 / 2 := by
  constructor
  · rintro ⟨hbdd, hsup⟩ Φ hΦ; exact le_trans (le_csSup hbdd ⟨Φ, hΦ, rfl⟩) hsup
  · intro hall
    have hub : ∀ s ∈ boundedTruncationNormSet, s ≤ 2 + Real.sqrt 2 / 2 := by
      rintro s ⟨Φ, hΦ, rfl⟩; exact hall Φ hΦ
    exact ⟨⟨2 + Real.sqrt 2 / 2, hub⟩, csSup_le boundedTruncationNormSet_nonempty hub⟩

end Papers.arxiv_2602_17627
