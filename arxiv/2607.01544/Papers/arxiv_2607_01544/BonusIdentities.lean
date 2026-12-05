module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Seewoo Lee, Ken Ono, "Formalized
   $q$-series: The Rogers-Ramanujan Identities and Beyond", arXiv:2607.01544,
   https://arxiv.org/abs/2607.01544. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
public import Papers.arxiv_2607_01544.InfiniteQPochhammer
public import Papers.arxiv_2607_01544.JacobiTripleProduct
public import Papers.arxiv_2607_01544.StrongNonarchimedean

import PaperLib.RingTheory.HabiroRing.QAnalogue
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import Mathlib.Topology.UniformSpace.DiscreteUniformity

/-!
# Bonus Identities: Euler's Pentagonal Number Theorem and Jacobi's Identity

Formalization of Euler's Pentagonal Number Theorem and Jacobi's triangular-number identity as
corollaries of the general Jacobi triple product identity, following Section 1.1 and Section 6 of
Kenny Lau, Seewoo Lee, and Ken Ono, *Formalized $q$-series: The Rogers--Ramanujan Identities and
Beyond* (`arXiv:2607.01544`).

## Main declarations

- `hasSum_qPochhammerInf_self_strong`, `tsum_qPochhammerInf_self_strong`: Euler's pentagonal number
  theorem over complete Hausdorff strongly non-archimedean commutative rings, proved by splitting
  $(q; q)_\infty$ into three congruence classes modulo $3$ and applying `jacobi_triple_product'`.
- `hasSum_qPochhammerInf_self`, `tsum_qPochhammerInf_self`: Euler's pentagonal number theorem
  $\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2} = (q; q)_\infty$ over arbitrary complete
  Hausdorff non-archimedean commutative rings via `powerSeriesEvalInt`.
- `hasSum_qPochhammerInf_self_neg`, `tsum_qPochhammerInf_self_neg`: the sign-reindexed variant
  $\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k + 1)/2} = (q; q)_\infty$.
- `hasSum_qPochhammerInf_self_pow_three`, `tsum_qPochhammerInf_self_pow_three`: Jacobi's
  triangular-number identity $\sum_{k = 0}^\infty (-1)^k (2 k + 1) q^{\binom{k + 1}{2}} =
  (q; q)_\infty^3$ over arbitrary complete Hausdorff non-archimedean commutative rings, proved by
  adjoining a formal Laurent indeterminate $t$ in $\mathbb{Z}[t, t^{-1}]\llbracket X \rrbracket$,
  canceling $1 - t$, specializing $t = 1$, and evaluating via `powerSeriesEvalInt`.
- `hasSum_qPochhammerInf_self_pow_three_div_two`, `tsum_qPochhammerInf_self_pow_three_div_two`:
  equivalent formulation with exponent $k(k + 1)/2$.

## Source correspondence

All references are to `main.tex` (`arXiv:2607.01544`):

- Section 1.1 (lines 424–427): `hasSum_qPochhammerInf_self_neg`, `tsum_qPochhammerInf_self_neg`.
- Section 1.1 (lines 428–431): `hasSum_qPochhammerInf_self_pow_three_div_two`,
  `tsum_qPochhammerInf_self_pow_three_div_two`.
- Section 6, Theorem `thm:PNT` (lines 1870–1899): `hasSum_qPochhammerInf_self_strong`,
  `tsum_qPochhammerInf_self_strong`, `hasSum_qPochhammerInf_self`, `tsum_qPochhammerInf_self`.
- Section 6, Theorem `thm:jacobi-triangular` and Equation `eqn:jacobi-triangular`
  (lines 1901–1930): `hasSum_qPochhammerInf_self_pow_three`, `tsum_qPochhammerInf_self_pow_three`,
  `hasSum_qPochhammerInf_self_pow_three_div_two`, `tsum_qPochhammerInf_self_pow_three_div_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_01544

open Filter Topology

/-! ### Part A: Euler's Pentagonal Number Theorem (`thm:PNT`, §6) -/

section PentagonalNumberTheorem

private lemma two_mul_choose_two_int (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  cases n with
  | zero => simp
  | succ n =>
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    zify [h1] at h
    exact h

private lemma pentagonal_natCast (k : ℕ) :
    pentagonal (k : ℤ) = k + 3 * k.choose 2 := by
  have h1 := two_mul_natCast_pentagonal (k : ℤ)
  have h2 := two_mul_choose_two_int k
  zify
  linarith

private lemma pentagonal_negSucc (m : ℕ) :
    pentagonal (Int.negSucc m) = 2 * (m + 1) + 3 * (m + 1).choose 2 := by
  have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by
    rw [Int.negSucc_eq]
    push_cast
    ring
  have h1 := two_mul_natCast_pentagonal_neg ((m + 1 : ℕ) : ℤ)
  have h2 := two_mul_choose_two_int (m + 1)
  rw [hneg]
  zify
  push_cast at h1 h2 ⊢
  linarith

private lemma pentagonal_jtp_term {R : Type*} [CommRing R] (q : R) (n : ℤ) :
    abPow (-q) (-(q ^ 2)) n * (q ^ 3) ^ (n.natAbs.choose 2) =
      n.negOnePow • q ^ pentagonal n := by
  rw [Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow]
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast]
    rw [abPow_natCast, Int.natAbs_natCast, neg_pow, ← pow_mul, mul_assoc, ← pow_add,
      pentagonal_natCast]
  | negSucc m =>
    rw [abPow_negSucc, Int.natAbs_negSucc, neg_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
      pentagonal_negSucc]

/-- Theorem `thm:PNT` (`HasSum` form over strongly non-archimedean rings, `main.tex:1870–1890`):
for a topologically nilpotent element $q$ of a complete Hausdorff strongly non-archimedean
commutative ring, the pentagonal series $\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2}$ converges
unconditionally to $(q; q)_\infty$. -/
theorem hasSum_qPochhammerInf_self_strong {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [StrongNonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) :
    HasSum (fun k : ℤ ↦ k.negOnePow • q ^ pentagonal k) (qPochhammerInf q q) := by
  have hq3 : IsTopologicallyNilpotent (q ^ 3) := isTopologicallyNilpotent_pow hq (by norm_num)
  have hsplit : qPochhammerInf q q =
      qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf q (q ^ 3) *
        qPochhammerInf (q ^ 2) (q ^ 3) := by
    have h := qPochhammerInf_eq_prod_range (a := q) (m := 3) (by norm_num) hq
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
    simp only [pow_zero, mul_one, pow_one, ← pow_two, ← pow_succ'] at h
    rw [h]
    ring
  have hjtp := jacobi_triple_product' (a := q) (b := q ^ 2) hq3 (by ring)
  have hsum := (summable_abPow_mul_pow_choose_two (-q) (-(q ^ 2)) hq3).hasSum
  rw [← hjtp, ← hsplit] at hsum
  exact hsum.congr_fun fun k ↦ (pentagonal_jtp_term q k).symm

/-- Theorem `thm:PNT` (strongly non-archimedean case, `main.tex:1870–1890`): for a topologically
nilpotent element $q$ of a complete Hausdorff strongly non-archimedean commutative ring,
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2} = (q; q)_\infty$. -/
theorem tsum_qPochhammerInf_self_strong {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [StrongNonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) :
    (∑' k : ℤ, k.negOnePow • q ^ pentagonal k) = qPochhammerInf q q :=
  (hasSum_qPochhammerInf_self_strong hq).tsum_eq

section PentagonalGeneral

open scoped PowerSeries.WithPiTopology

private lemma isTopologicallyNilpotent_powerSeriesX (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    IsTopologicallyNilpotent (PowerSeries.X : PowerSeries R) :=
  PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero
    PowerSeries.constantCoeff_X

/-- Theorem `thm:PNT` (`HasSum` form over arbitrary complete Hausdorff non-archimedean rings,
`main.tex:1892–1899`): for any topologically nilpotent element $q$ of a complete Hausdorff
non-archimedean commutative ring, the pentagonal series
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2}$ converges unconditionally to $(q; q)_\infty$. -/
theorem hasSum_qPochhammerInf_self {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) :
    HasSum (fun k : ℤ ↦ k.negOnePow • q ^ pentagonal k) (qPochhammerInf q q) := by
  have hX := isTopologicallyNilpotent_powerSeriesX ℤ
  have hmap := (hasSum_qPochhammerInf_self_strong hX).map
    (powerSeriesEvalInt hq).toAddMonoidHom (continuous_powerSeriesEvalInt hq)
  rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    map_qPochhammerInf (powerSeriesEvalInt hq) (continuous_powerSeriesEvalInt hq) PowerSeries.X hX,
    powerSeriesEvalInt_X hq] at hmap
  refine hmap.congr_fun fun k ↦ ?_
  symm
  change powerSeriesEvalInt hq (k.negOnePow • PowerSeries.X ^ pentagonal k) = _
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_pow, powerSeriesEvalInt_X hq]

/-- Theorem `thm:PNT` (`main.tex:1870–1899`, Euler's Pentagonal Number Theorem): for any
topologically nilpotent element $q$ of a complete Hausdorff non-archimedean commutative ring,
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2} = (q; q)_\infty$. -/
theorem tsum_qPochhammerInf_self {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) :
    (∑' k : ℤ, k.negOnePow • q ^ pentagonal k) = qPochhammerInf q q :=
  (hasSum_qPochhammerInf_self hq).tsum_eq

/-- Sign-reindexed `HasSum` form of Euler's Pentagonal Number Theorem (`main.tex:426`):
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k + 1)/2}$ converges unconditionally to $(q; q)_\infty$. -/
theorem hasSum_qPochhammerInf_self_neg {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) :
    HasSum (fun k : ℤ ↦ k.negOnePow • q ^ pentagonal (-k)) (qPochhammerInf q q) := by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_qPochhammerInf_self hq)
  exact h.congr_fun fun k ↦ by
    symm
    change (-k).negOnePow • q ^ pentagonal (-k) = _
    rw [Int.negOnePow_neg]

/-- Sign-reindexed form of Euler's Pentagonal Number Theorem (`main.tex:426`):
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k + 1)/2} = (q; q)_\infty$. -/
theorem tsum_qPochhammerInf_self_neg {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) :
    (∑' k : ℤ, k.negOnePow • q ^ pentagonal (-k)) = qPochhammerInf q q :=
  (hasSum_qPochhammerInf_self_neg hq).tsum_eq

end PentagonalGeneral

end PentagonalNumberTheorem

/-! ### Part B: Jacobi's Triangular-Number Identity (`thm:jacobi-triangular`, §6) -/

section JacobiTriangular

private def jacobiPairEquiv : ℕ × Bool ≃ ℤ where
  toFun
    | (k, false) => -(k : ℤ)
    | (k, true) => ((k + 1 : ℕ) : ℤ)
  invFun
    | Int.ofNat 0 => (0, false)
    | Int.ofNat (k + 1) => (k, true)
    | Int.negSucc k => (k + 1, false)
  left_inv := by
    rintro ⟨k, b⟩
    cases b with
    | false =>
      cases k with
      | zero => rfl
      | succ m => rfl
    | true => rfl
  right_inv := by
    rintro (k | k)
    · cases k <;> rfl
    · rfl

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

private lemma jacobi_pair_sum {R : Type*} [CommRing R] {t tInv q : R}
    (ht : t * tInv = 1) (k : ℕ) :
    abPow (-t) (-(tInv * q)) (-(k : ℤ)) * q ^ ((-(k : ℤ)).natAbs.choose 2) +
        abPow (-t) (-(tInv * q)) ((k + 1 : ℕ) : ℤ) * q ^ (((k + 1 : ℕ) : ℤ).natAbs.choose 2) =
      (1 - t) * ((-1 : R) ^ k * tInv ^ k * QAnalogue.qInt t (2 * k + 1) *
        q ^ ((k + 1).choose 2)) := by
  rw [abPow_neg, abPow_natCast, abPow_natCast, Int.natAbs_neg, Int.natAbs_natCast,
    Int.natAbs_natCast, neg_pow (tInv * q), mul_pow, neg_pow t, pow_succ (-1 : R)]
  have hqexp : q ^ k * q ^ k.choose 2 = q ^ (k + 1).choose 2 := by
    rw [← pow_add, choose_two_succ]
  have hpow : t ^ (k + 1) = tInv ^ k * t ^ (2 * k + 1) := by
    have hsplit : t ^ (2 * k + 1) = t ^ k * t ^ (k + 1) := by
      rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega]
    rw [hsplit, ← mul_assoc, ← mul_pow, mul_comm tInv t, ht, one_pow, one_mul]
  have hqint := QAnalogue.one_sub_mul_qInt t (2 * k + 1)
  rw [hpow]
  linear_combination
    ((-1 : R) ^ k * tInv ^ k) * hqexp -
      ((-1 : R) ^ k * tInv ^ k * q ^ ((k + 1).choose 2)) * hqint

private lemma coeff_mul_X_pow_eq_zero_of_lt {R : Type*} [CommRing R] (P : PowerSeries R)
    {d N : ℕ} (hd : d < N) : PowerSeries.coeff d (P * PowerSeries.X ^ N) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  have h2 : ij.2 ≠ N := by
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    omega
  rw [PowerSeries.coeff_X_pow, ite_eq_right h2, mul_zero]

section LaurentPowerSeriesProof

open scoped PowerSeries.WithPiTopology

private lemma hasSum_jacobi_triangular_of_regular_unit {A : Type*} [CommRing A] [IsDomain A]
    [UniformSpace A] [DiscreteUniformity A] {t₀ tInv₀ : A} (ht₀ : t₀ * tInv₀ = 1)
    (h1t₀ : 1 - t₀ ≠ 0) (evalOne : A →+* ℤ) (heval_t₀ : evalOne t₀ = 1)
    (heval_tInv₀ : evalOne tInv₀ = 1) :
    HasSum
      (fun k : ℕ ↦
        (-1 : PowerSeries ℤ) ^ k * (2 * (k : PowerSeries ℤ) + 1) *
          PowerSeries.X ^ ((k + 1).choose 2))
      (qPochhammerInf (PowerSeries.X : PowerSeries ℤ) PowerSeries.X ^ 3) := by
  let t : PowerSeries A := PowerSeries.C t₀
  let tInv : PowerSeries A := PowerSeries.C tInv₀
  let q : PowerSeries A := PowerSeries.X
  have hq : IsTopologicallyNilpotent q := isTopologicallyNilpotent_powerSeriesX A
  have ht_inv : t * tInv = 1 := by
    change PowerSeries.C t₀ * PowerSeries.C tInv₀ = 1
    rw [← map_mul, ht₀, map_one]
  have h1t_ne : (1 : PowerSeries A) - t ≠ 0 := by
    intro h
    apply h1t₀
    have h0 := congrArg PowerSeries.constantCoeff h
    simpa only [t, map_sub, map_one, PowerSeries.constantCoeff_C, map_zero] using h0
  have htab : t * (tInv * q) = q := by rw [← mul_assoc, ht_inv, one_mul]
  have hjtp := jacobi_triple_product' (a := t) (b := tInv * q) hq htab
  have hshift : qPochhammerInf t q = (1 - t) * qPochhammerInf (t * q) q := by
    have h := qPochhammerInf_eq_qPochhammer_mul t hq 1
    simpa only [QAnalogue.qPochhammer_one, pow_one] using h
  let f : ℤ → PowerSeries A :=
    fun n ↦ abPow (-t) (-(tInv * q)) n * q ^ (n.natAbs.choose 2)
  let g : ℕ → PowerSeries A :=
    fun k ↦ (-1) ^ k * tInv ^ k * QAnalogue.qInt t (2 * k + 1) * q ^ ((k + 1).choose 2)
  have hf : Summable f := summable_abPow_mul_pow_choose_two (-t) (-(tInv * q)) hq
  have hf_pair : Summable (fun p : ℕ × Bool ↦ f (jacobiPairEquiv p)) :=
    jacobiPairEquiv.summable_iff.mpr hf
  have hg : Summable g := by
    rw [summable_iff_tendsto_atTop_zero, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro d
    refine tendsto_atTop_of_eventually_const (i₀ := d + 1) fun k hk ↦ ?_
    rw [map_zero]
    refine coeff_mul_X_pow_eq_zero_of_lt _ ?_
    rw [choose_two_succ]
    omega
  have htsum_eq :
      (1 - t) * (qPochhammerInf q q * qPochhammerInf (t * q) q * qPochhammerInf (tInv * q) q) =
        (1 - t) * ∑' k : ℕ, g k := by
    calc
      (1 - t) * (qPochhammerInf q q * qPochhammerInf (t * q) q * qPochhammerInf (tInv * q) q)
        = qPochhammerInf q q * qPochhammerInf t q * qPochhammerInf (tInv * q) q := by
            rw [hshift]; ring
      _ = ∑' n : ℤ, f n := hjtp
      _ = ∑' p : ℕ × Bool, f (jacobiPairEquiv p) := (jacobiPairEquiv.tsum_eq f).symm
      _ = ∑' k : ℕ, ∑' b : Bool, f (jacobiPairEquiv (k, b)) :=
            hf_pair.tsum_prod' fun _ ↦ Summable.of_finite
      _ = ∑' k : ℕ, (1 - t) * g k := by
            refine tsum_congr fun k ↦ ?_
            rw [tsum_fintype, Fintype.sum_bool, add_comm]
            exact jacobi_pair_sum ht_inv k
      _ = (1 - t) * ∑' k : ℕ, g k := hg.tsum_mul_left (1 - t)
  have hcancel :
      qPochhammerInf q q * qPochhammerInf (t * q) q * qPochhammerInf (tInv * q) q =
        ∑' k : ℕ, g k :=
    mul_left_cancel₀ h1t_ne htsum_eq
  have hsum_g :
      HasSum g (qPochhammerInf q q * qPochhammerInf (t * q) q * qPochhammerInf (tInv * q) q) :=
    hcancel ▸ hg.hasSum
  let Φ : PowerSeries A →+* PowerSeries ℤ := PowerSeries.map evalOne
  have hΦ : Continuous Φ := continuous_iff_continuousAt.mpr fun P ↦
    (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mpr fun d ↦ by
      have hcomp : (fun Q : PowerSeries A ↦ PowerSeries.coeff d (Φ Q)) =
          evalOne ∘ (PowerSeries.coeff (R := A) d) :=
        funext fun Q ↦ PowerSeries.coeff_map evalOne d Q
      rw [hcomp]
      exact (continuous_of_discreteTopology.comp
        (PowerSeries.WithPiTopology.continuous_coeff A d)).continuousAt
  have hΦt : Φ t = 1 := by
    change PowerSeries.map evalOne (PowerSeries.C t₀) = 1
    rw [PowerSeries.map_C, heval_t₀, map_one]
  have hΦtInv : Φ tInv = 1 := by
    change PowerSeries.map evalOne (PowerSeries.C tInv₀) = 1
    rw [PowerSeries.map_C, heval_tInv₀, map_one]
  have hΦq : Φ q = PowerSeries.X := PowerSeries.map_X evalOne
  have hmap := hsum_g.map Φ.toAddMonoidHom hΦ
  rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_mul, map_mul,
    map_qPochhammerInf Φ hΦ q hq, map_qPochhammerInf Φ hΦ (t * q) hq,
    map_qPochhammerInf Φ hΦ (tInv * q) hq, map_mul, map_mul, hΦt, hΦtInv, hΦq,
    one_mul, ← pow_two, ← pow_succ] at hmap
  refine hmap.congr_fun fun k ↦ ?_
  symm
  change Φ (g k) = _
  dsimp only [g]
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, map_one, hΦtInv,
    one_pow, mul_one, QAnalogue.map_qInt, hΦt, QAnalogue.qInt_one_left, hΦq]
  push_cast
  rfl

private lemma hasSum_jacobi_triangular_powerSeriesInt :
    HasSum
      (fun k : ℕ ↦
        (-1 : PowerSeries ℤ) ^ k * (2 * (k : PowerSeries ℤ) + 1) *
          PowerSeries.X ^ ((k + 1).choose 2))
      (qPochhammerInf (PowerSeries.X : PowerSeries ℤ) PowerSeries.X ^ 3) := by
  have ht : (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]
    simp
  have h1t : (1 : LaurentPolynomial ℤ) - LaurentPolynomial.T 1 ≠ 0 := by
    intro h
    have h0 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) h
    simp at h0
  let evalOne : LaurentPolynomial ℤ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
  exact @hasSum_jacobi_triangular_of_regular_unit (LaurentPolynomial ℤ) _ _ ⊥ inferInstance
    (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1)) ht h1t evalOne
    (by simp [evalOne]) (by simp [evalOne])

/-- Theorem `thm:jacobi-triangular` (`HasSum` form, `main.tex:1901–1930`): for any topologically
nilpotent element $q$ of a complete Hausdorff non-archimedean commutative ring, the triangular
series $\sum_{k = 0}^\infty (-1)^k (2 k + 1) q^{\binom{k + 1}{2}}$ converges unconditionally to
$(q; q)_\infty^3$. -/
theorem hasSum_qPochhammerInf_self_pow_three {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) :
    HasSum (fun k : ℕ ↦ (-1 : R) ^ k * (2 * k + 1) * q ^ ((k + 1).choose 2))
      (qPochhammerInf q q ^ 3) := by
  have hX := isTopologicallyNilpotent_powerSeriesX ℤ
  have hmap := hasSum_jacobi_triangular_powerSeriesInt.map
    (powerSeriesEvalInt hq).toAddMonoidHom (continuous_powerSeriesEvalInt hq)
  rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_pow,
    map_qPochhammerInf (powerSeriesEvalInt hq) (continuous_powerSeriesEvalInt hq) PowerSeries.X hX,
    powerSeriesEvalInt_X hq] at hmap
  refine hmap.congr_fun fun k ↦ ?_
  symm
  change powerSeriesEvalInt hq
    ((-1 : PowerSeries ℤ) ^ k * (2 * (k : PowerSeries ℤ) + 1) *
      PowerSeries.X ^ ((k + 1).choose 2)) = _
  simp only [map_mul, map_pow, map_neg, map_add, map_natCast, map_ofNat, map_one,
    powerSeriesEvalInt_X hq]

/-- Theorem `thm:jacobi-triangular` (`main.tex:1901–1930`, Jacobi's identity): for any
topologically nilpotent element $q$ of a complete Hausdorff non-archimedean commutative ring,
$\sum_{k = 0}^\infty (-1)^k (2 k + 1) q^{\binom{k + 1}{2}} = (q; q)_\infty^3$. -/
theorem tsum_qPochhammerInf_self_pow_three {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) :
    (∑' k : ℕ, (-1 : R) ^ k * (2 * k + 1) * q ^ ((k + 1).choose 2)) =
      qPochhammerInf q q ^ 3 :=
  (hasSum_qPochhammerInf_self_pow_three hq).tsum_eq

/-- Equation `eqn:jacobi-triangular` (`HasSum` form with explicit triangular-number exponent
$k(k + 1)/2$, `main.tex:430, 1905`):
$\sum_{k = 0}^\infty (-1)^k (2 k + 1) q^{k(k + 1)/2}$ converges unconditionally to
$(q; q)_\infty^3$. -/
theorem hasSum_qPochhammerInf_self_pow_three_div_two {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) :
    HasSum (fun k : ℕ ↦ (-1 : R) ^ k * (2 * k + 1) * q ^ (k * (k + 1) / 2))
      (qPochhammerInf q q ^ 3) :=
  (hasSum_qPochhammerInf_self_pow_three hq).congr_fun fun k ↦ by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm k (k + 1)]

/-- Equation `eqn:jacobi-triangular` (explicit triangular-number exponent $k(k + 1)/2$,
`main.tex:430, 1905`):
$\sum_{k = 0}^\infty (-1)^k (2 k + 1) q^{k(k + 1)/2} = (q; q)_\infty^3$. -/
theorem tsum_qPochhammerInf_self_pow_three_div_two {R : Type*} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [NonarchimedeanRing R] [CompleteSpace R] [T2Space R]
    {q : R} (hq : IsTopologicallyNilpotent q) :
    (∑' k : ℕ, (-1 : R) ^ k * (2 * k + 1) * q ^ (k * (k + 1) / 2)) =
      qPochhammerInf q q ^ 3 :=
  (hasSum_qPochhammerInf_self_pow_three_div_two hq).tsum_eq

end LaurentPowerSeriesProof

end JacobiTriangular

end Papers.arxiv_2607_01544
