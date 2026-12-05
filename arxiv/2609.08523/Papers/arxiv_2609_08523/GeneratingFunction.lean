module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Pietro Antonio Grassi, Helmuth
   Robert Malonek, "Arithmetic triangular structures in the transfer-matrix of finite
   Kronig-Penney models", arXiv:2609.08523 (v1), https://arxiv.org/abs/2609.08523v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Papers.arxiv_2609_08523.TransferMatrix

/-!
# Ordinary Generating Function and Bivariate Expansion (Sections 3 and 4)

This module formalizes Section 3 and the first half of Section 4 of Aceto–Grassi–Malonek
(`arXiv:2609.08523v1`):
* The ordinary generating function `G(t) = ∑_{N=0}^∞ P_N(α, β) t^N` of the entry sequence
  `P_N(α, β) = M_{11}^{(N)}` and its closed rational form
  `G(t) = (1 - β t) / (1 - (α + β) t + (α β + 1) t^2)` (Proposition 2, Eqs. 12–15), both as a
  formal power series over any commutative ring and analytically via `HasSum` over a complete
  normed field.
* The Pascal simplification of the unified single-sum bracket (Eq. 17) and the bivariate
  double-sum expansion of `M_{11}^{(N)}` in powers of `α` and `β` (Proposition 3, Eq. 16),
  derived via the negative-binomial Cauchy-product expansion of `G(t)`.
-/

namespace Papers.arxiv_2609_08523

@[expose] public section

open PowerSeries

section OrdinaryGeneratingFunction

/-- The ordinary generating function `G(t) = ∑_{N=0}^∞ M_{11}^{(N)} t^N` in `R⟦X⟧`. -/
noncomputable def transferMatrixEntry11OGF {R : Type*} [CommRing R] (α β : R) : PowerSeries R :=
  PowerSeries.mk (transferMatrixEntry11 α β)

/-- The characteristic denominator `D(t) = 1 - (α + β) t + (α β + 1) t^2` of the generating
function `G(t)` in `R⟦X⟧`. -/
noncomputable def transferMatrixCharacteristicPoly {R : Type*} [CommRing R] (α β : R) :
    PowerSeries R :=
  1 - C (α + β) * X + C (α * β + 1) * X ^ 2

@[simp]
theorem coeff_transferMatrixEntry11OGF {R : Type*} [CommRing R] (α β : R) (n : ℕ) :
    coeff n (transferMatrixEntry11OGF α β) = transferMatrixEntry11 α β n :=
  coeff_mk n (transferMatrixEntry11 α β)

theorem coeff_transferMatrixCharacteristicPoly {R : Type*} [CommRing R] (α β : R) (n : ℕ) :
    coeff n (transferMatrixCharacteristicPoly α β) =
      if n = 0 then 1 else if n = 1 then -(α + β) else if n = 2 then α * β + 1 else 0 := by
  dsimp only [transferMatrixCharacteristicPoly]
  have h1 : C (α + β) * X = C (α + β) * X ^ 1 := by rw [pow_one]
  rw [h1, map_add, map_sub, coeff_one, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  rcases n with _ | _ | _ | k <;> simp

@[simp]
theorem constantCoeff_transferMatrixCharacteristicPoly {R : Type*} [CommRing R] (α β : R) :
    constantCoeff (transferMatrixCharacteristicPoly α β) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_transferMatrixCharacteristicPoly]
  simp

/-- Clearing the denominator in the generating function relation (Eq. 14):
`G(t) * (1 - (α + β) t + (α β + 1) t^2) = 1 - β t` in `R⟦X⟧`. -/
theorem transferMatrixEntry11OGF_mul_denom {R : Type*} [CommRing R] (α β : R) :
    transferMatrixEntry11OGF α β * transferMatrixCharacteristicPoly α β = 1 - C β * X := by
  ext n
  have hβ : C β * X = C β * X ^ 1 := by rw [pow_one]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      coeff i (transferMatrixEntry11OGF α β) * coeff j (transferMatrixCharacteristicPoly α β)),
    hβ, map_sub, coeff_one, coeff_C_mul_X_pow]
  rcases n with _ | _ | k
  · simp [coeff_transferMatrixCharacteristicPoly]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.sub_zero, Nat.sub_self, zero_add, coeff_transferMatrixEntry11OGF,
      coeff_transferMatrixCharacteristicPoly, transferMatrixEntry11_zero,
      transferMatrixEntry11_one, one_ne_zero, ↓reduceIte]
    ring
  · have hsplit :
        ∑ i ∈ Finset.range (k + 3),
          coeff i (transferMatrixEntry11OGF α β) *
            coeff (k + 2 - i) (transferMatrixCharacteristicPoly α β) =
        (∑ i ∈ Finset.range k,
          coeff i (transferMatrixEntry11OGF α β) *
            coeff (k + 2 - i) (transferMatrixCharacteristicPoly α β)) +
          coeff k (transferMatrixEntry11OGF α β) *
            coeff 2 (transferMatrixCharacteristicPoly α β) +
          coeff (k + 1) (transferMatrixEntry11OGF α β) *
            coeff 1 (transferMatrixCharacteristicPoly α β) +
          coeff (k + 2) (transferMatrixEntry11OGF α β) *
            coeff 0 (transferMatrixCharacteristicPoly α β) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have e0 : k + 2 - (k + 2) = 0 := by omega
      have e1 : k + 2 - (k + 1) = 1 := by omega
      have e2 : k + 2 - k = 2 := by omega
      rw [e0, e1, e2]
    have hzero :
        ∑ i ∈ Finset.range k,
          coeff i (transferMatrixEntry11OGF α β) *
            coeff (k + 2 - i) (transferMatrixCharacteristicPoly α β) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      rw [coeff_transferMatrixCharacteristicPoly]
      have h0 : k + 2 - i ≠ 0 := by omega
      have h1 : k + 2 - i ≠ 1 := by omega
      have h2 : k + 2 - i ≠ 2 := by omega
      simp [h0, h1, h2]
    have h12 : (k + 2 = 0) = False := by simp
    have h13 : (k + 2 = 1) = False := by simp
    rw [hsplit, hzero, zero_add]
    simp only [h12, h13, ↓reduceIte, sub_zero, coeff_transferMatrixEntry11OGF,
      coeff_transferMatrixCharacteristicPoly, one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one, transferMatrixEntry11_add_two]
    ring

/-- Closed rational form of the ordinary generating function `G(t)` over any commutative ring `R`
(Proposition 2, Eq. 15):
`G(t) = (1 - β t) * (1 - (α + β) t + (α β + 1) t^2)⁻¹`. -/
theorem transferMatrixEntry11OGF_eq {R : Type*} [CommRing R] (α β : R) :
    transferMatrixEntry11OGF α β =
      (1 - C β * X) * PowerSeries.invOfUnit (transferMatrixCharacteristicPoly α β) 1 := by
  have hunit : constantCoeff (transferMatrixCharacteristicPoly α β) = (1 : Rˣ) := by
    simp
  calc
    transferMatrixEntry11OGF α β
      = transferMatrixEntry11OGF α β *
          (transferMatrixCharacteristicPoly α β *
            PowerSeries.invOfUnit (transferMatrixCharacteristicPoly α β) 1) := by
          rw [PowerSeries.mul_invOfUnit _ 1 hunit, mul_one]
    _ = (transferMatrixEntry11OGF α β * transferMatrixCharacteristicPoly α β) *
          PowerSeries.invOfUnit (transferMatrixCharacteristicPoly α β) 1 := by
          rw [mul_assoc]
    _ = (1 - C β * X) * PowerSeries.invOfUnit (transferMatrixCharacteristicPoly α β) 1 := by
          rw [transferMatrixEntry11OGF_mul_denom]

/-- Closed rational form of the ordinary generating function `G(t)` in `F⟦X⟧` over a field `F`
(Proposition 2, Eq. 15):
`G(t) = (1 - β t) * (1 - (α + β) t + (α β + 1) t^2)⁻¹`. -/
theorem transferMatrixEntry11OGF_eq_inv {F : Type*} [Field F] (α β : F) :
    transferMatrixEntry11OGF α β =
      (1 - C β * X) * (transferMatrixCharacteristicPoly α β)⁻¹ := by
  have hne : constantCoeff (transferMatrixCharacteristicPoly α β) ≠ 0 := by simp
  calc
    transferMatrixEntry11OGF α β
      = transferMatrixEntry11OGF α β *
          (transferMatrixCharacteristicPoly α β * (transferMatrixCharacteristicPoly α β)⁻¹) := by
          rw [PowerSeries.mul_inv_cancel _ hne, mul_one]
    _ = (transferMatrixEntry11OGF α β * transferMatrixCharacteristicPoly α β) *
          (transferMatrixCharacteristicPoly α β)⁻¹ := by
          rw [mul_assoc]
    _ = (1 - C β * X) * (transferMatrixCharacteristicPoly α β)⁻¹ := by
          rw [transferMatrixEntry11OGF_mul_denom]

/-- Analytic generating-function identity (Eqs. 13–14): whenever `G(t) = ∑_{N=0}^∞ P_N(α, β) t^N`
converges to `S` in a normed field `𝕜`, `S` satisfies
`(1 - (α + β) t + (α β + 1) t^2) * S = 1 - β t`. -/
theorem hasSum_transferMatrixEntry11_mul_denom {𝕜 : Type*} [NormedField 𝕜]
    {α β t S : 𝕜} (hS : HasSum (fun N : ℕ ↦ transferMatrixEntry11 α β N * t ^ N) S) :
    (1 - (α + β) * t + (α * β + 1) * t ^ 2) * S = 1 - β * t := by
  have hS2 : HasSum (fun k : ℕ ↦ transferMatrixEntry11 α β (k + 2) * t ^ (k + 2))
      (S - (transferMatrixEntry11 α β 0 * t ^ 0 + transferMatrixEntry11 α β 1 * t ^ 1)) := by
    refine (hasSum_nat_add_iff (f := fun N : ℕ ↦ transferMatrixEntry11 α β N * t ^ N) 2).mpr ?_
    have heq : S - (transferMatrixEntry11 α β 0 * t ^ 0 + transferMatrixEntry11 α β 1 * t ^ 1) +
        ∑ i ∈ Finset.range 2, transferMatrixEntry11 α β i * t ^ i = S := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rwa [heq]
  have hS1 : HasSum (fun k : ℕ ↦ transferMatrixEntry11 α β (k + 1) * t ^ (k + 2))
      (t * (S - transferMatrixEntry11 α β 0 * t ^ 0)) := by
    have hiff : HasSum (fun k : ℕ ↦ transferMatrixEntry11 α β (k + 1) * t ^ (k + 1))
        (S - transferMatrixEntry11 α β 0 * t ^ 0) := by
      refine (hasSum_nat_add_iff (f := fun N : ℕ ↦ transferMatrixEntry11 α β N * t ^ N) 1).mpr ?_
      have heq : S - transferMatrixEntry11 α β 0 * t ^ 0 +
          ∑ i ∈ Finset.range 1, transferMatrixEntry11 α β i * t ^ i = S := by
        rw [Finset.sum_range_one]
        ring
      rwa [heq]
    have hmul := hiff.mul_left t
    refine hmul.congr fun m ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only
    rw [pow_succ']
    ring
  have hS0 : HasSum (fun k : ℕ ↦ transferMatrixEntry11 α β k * t ^ (k + 2)) (t ^ 2 * S) := by
    have hmul := hS.mul_left (t ^ 2)
    refine hmul.congr fun m ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only
    rw [pow_add]
    ring
  have hcomb := hS2.sub ((hS1.mul_left (α + β)).sub (hS0.mul_left (α * β + 1)))
  have hzero : (fun k : ℕ ↦
      transferMatrixEntry11 α β (k + 2) * t ^ (k + 2) -
        ((α + β) * (transferMatrixEntry11 α β (k + 1) * t ^ (k + 2)) -
          (α * β + 1) * (transferMatrixEntry11 α β k * t ^ (k + 2)))) = fun _ ↦ 0 := by
    ext k
    rw [transferMatrixEntry11_add_two]
    ring
  rw [hzero] at hcomb
  have heq := hasSum_zero.unique hcomb
  simp only [transferMatrixEntry11_zero, transferMatrixEntry11_one, pow_zero, pow_one] at heq
  linear_combination -heq

/-- Analytic closed rational form of the generating function (Proposition 2, Eq. 15):
if `G(t) = ∑_{N=0}^∞ P_N(α, β) t^N` converges to `S` and `1 - (α + β) t + (α β + 1) t^2 ≠ 0`,
then `S = (1 - β t) / (1 - (α + β) t + (α β + 1) t^2)`. -/
theorem hasSum_transferMatrixEntry11_eq_div {𝕜 : Type*} [NormedField 𝕜]
    {α β t S : 𝕜} (hS : HasSum (fun N : ℕ ↦ transferMatrixEntry11 α β N * t ^ N) S)
    (hdenom : 1 - (α + β) * t + (α * β + 1) * t ^ 2 ≠ 0) :
    S = (1 - β * t) / (1 - (α + β) * t + (α * β + 1) * t ^ 2) := by
  rw [eq_div_iff hdenom, mul_comm]
  exact hasSum_transferMatrixEntry11_mul_denom hS

end OrdinaryGeneratingFunction

section BivariateExpansion

/-- Pascal simplification of the bracketed expression `𝓑_n` inside Proposition 1 (Section 4,
Eq. 17): for `1 ≤ n` and `2 * n + 1 ≤ N`,
`α C(N-1-n, n) (α+β)^{N-1-2n} + C(N-1-n, n-1) (α+β)^{N-2n} =`
`α C(N-n, n) (α+β)^{N-1-2n} + β C(N-1-n, n-1) (α+β)^{N-1-2n}`. -/
theorem unifiedBracket_pascal {R : Type*} [CommRing R] (α β : R) {N n : ℕ}
    (hn : 1 ≤ n) (hNn : 2 * n + 1 ≤ N) :
    α * (((N - 1 - n).choose n : ℕ) : R) * (α + β) ^ (N - 1 - 2 * n) +
        (((N - 1 - n).choose (n - 1) : ℕ) : R) * (α + β) ^ (N - 2 * n) =
      α * (((N - n).choose n : ℕ) : R) * (α + β) ^ (N - 1 - 2 * n) +
        β * (((N - 1 - n).choose (n - 1) : ℕ) : R) * (α + β) ^ (N - 1 - 2 * n) := by
  have hexp : N - 2 * n = (N - 1 - 2 * n) + 1 := by omega
  have hsub : N - n = (N - 1 - n) + 1 := by omega
  have hn1 : n = (n - 1) + 1 := by omega
  have hn2 : (n - 1).succ = n := by omega
  have hpas : (N - n).choose n = (N - 1 - n).choose (n - 1) + (N - 1 - n).choose n := by
    have h1 : (N - n).choose n = ((N - 1 - n) + 1).choose ((n - 1) + 1) := by
      rw [← hsub, ← hn1]
    rw [h1, Nat.choose_succ_succ, hn2]
  rw [hexp, pow_succ', hpas, Nat.cast_add]
  ring

/-- Denominator factorization identity used in Section 4 (Eq. 483):
`1 - (α + β) t + (α β + 1) t^2 = (1 - α t)(1 - β t) + t^2`. -/
theorem transferMatrixCharacteristicPoly_eq_factor_add_sq {R : Type*} [CommRing R] (α β : R) :
    transferMatrixCharacteristicPoly α β = (1 - C α * X) * (1 - C β * X) + X ^ 2 := by
  dsimp only [transferMatrixCharacteristicPoly]
  rw [map_add, map_add, map_mul, map_one]
  ring

/-- Negative binomial power series `(1 - a X)^{-m} = ∑_{j=0}^∞ C(j + m - 1, m - 1) a^j X^j`
for `m ≥ 1` in `R⟦X⟧`. -/
private noncomputable def negBinomSeries {R : Type*} [CommRing R] (a : R) (m : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun j : ℕ ↦ (((j + m - 1).choose (m - 1) : ℕ) : R) * a ^ j

private lemma coeff_negBinomSeries {R : Type*} [CommRing R] (a : R) (m j : ℕ) :
    coeff j (negBinomSeries a m) = (((j + m - 1).choose (m - 1) : ℕ) : R) * a ^ j :=
  coeff_mk j _

private lemma one_sub_C_mul_X_mul_negBinomSeries_succ {R : Type*} [CommRing R] (a : R)
    {m : ℕ} (hm : 1 ≤ m) :
    (1 - C a * X) * negBinomSeries a (m + 1) = negBinomSeries a m := by
  ext j
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_negBinomSeries, coeff_negBinomSeries]
  rcases j with _ | j'
  · have hzero : coeff 0 (C a * (X * negBinomSeries a (m + 1))) = 0 := by
      rw [coeff_C_mul, coeff_zero_X_mul, mul_zero]
    rw [hzero, sub_zero]
    simp
  · have hmul : coeff (j' + 1) (C a * (X * negBinomSeries a (m + 1))) =
        a * coeff j' (negBinomSeries a (m + 1)) := by
      rw [coeff_C_mul, coeff_succ_X_mul]
    rw [hmul, coeff_negBinomSeries]
    have e1 : j' + 1 + (m + 1) - 1 = (j' + m) + 1 := by omega
    have e2 : m + 1 - 1 = (m - 1) + 1 := by omega
    have e3 : j' + (m + 1) - 1 = j' + m := by omega
    have e4 : j' + 1 + m - 1 = j' + m := by omega
    have hm1 : (m - 1).succ = m := by omega
    have hm2 : m - 1 + 1 = m := by omega
    rw [e1, e2, e3, e4, Nat.choose_succ_succ, hm1, hm2, Nat.cast_add, pow_succ']
    ring

private lemma one_sub_C_mul_X_mul_negBinomSeries_one {R : Type*} [CommRing R] (a : R) :
    (1 - C a * X) * negBinomSeries a 1 = 1 := by
  ext j
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_one]
  rcases j with _ | j'
  · have hzero : coeff 0 (C a * (X * negBinomSeries a 1)) = 0 := by
      rw [coeff_C_mul, coeff_zero_X_mul, mul_zero]
    rw [hzero, coeff_negBinomSeries]
    simp
  · have hmul : coeff (j' + 1) (C a * (X * negBinomSeries a 1)) =
        a * coeff j' (negBinomSeries a 1) := by
      rw [coeff_C_mul, coeff_succ_X_mul]
    rw [hmul, coeff_negBinomSeries, coeff_negBinomSeries]
    simp [pow_succ']

private noncomputable def gfExpansionTerm {R : Type*} [CommRing R] (α β : R) (n : ℕ) :
    PowerSeries R :=
  (-1 : R) ^ n •
    (X ^ (2 * n) * (negBinomSeries α (n + 1) * (if n = 0 then 1 else negBinomSeries β n)))

private lemma gfExpansionTerm_zero {R : Type*} [CommRing R] (α β : R) :
    gfExpansionTerm α β 0 = negBinomSeries α 1 := by
  simp [gfExpansionTerm]

private lemma factor_mul_gfExpansionTerm_succ {R : Type*} [CommRing R] (α β : R) (n : ℕ) :
    ((1 - C α * X) * (1 - C β * X)) * gfExpansionTerm α β (n + 1) =
      -(X ^ 2 * gfExpansionTerm α β n) := by
  dsimp only [gfExpansionTerm]
  have hne : (n + 1 = 0) = False := by simp
  simp only [hne, ite_false]
  have hα : (1 - C α * X) * negBinomSeries α (n + 2) = negBinomSeries α (n + 1) :=
    one_sub_C_mul_X_mul_negBinomSeries_succ α (by omega)
  have hβ : (1 - C β * X) * negBinomSeries β (n + 1) =
      (if n = 0 then 1 else negBinomSeries β n) := by
    rcases n with _ | n'
    · simp [one_sub_C_mul_X_mul_negBinomSeries_one]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      exact one_sub_C_mul_X_mul_negBinomSeries_succ β (by omega)
  have hexp : 2 * (n + 1) = 2 + 2 * n := by omega
  calc
    ((1 - C α * X) * (1 - C β * X)) *
        ((-1 : R) ^ (n + 1) • (X ^ (2 * (n + 1)) *
          (negBinomSeries α (n + 1 + 1) * negBinomSeries β (n + 1))))
      = (-1 : R) ^ (n + 1) • (X ^ (2 * (n + 1)) *
          (((1 - C α * X) * negBinomSeries α (n + 2)) *
            ((1 - C β * X) * negBinomSeries β (n + 1)))) := by
          rw [Algebra.mul_smul_comm]
          congr 1
          ring
    _ = (-1 : R) ^ (n + 1) • (X ^ (2 + 2 * n) *
          (negBinomSeries α (n + 1) * (if n = 0 then 1 else negBinomSeries β n))) := by
          rw [hα, hβ, hexp]
    _ = -(X ^ 2 * ((-1 : R) ^ n • (X ^ (2 * n) *
          (negBinomSeries α (n + 1) * (if n = 0 then 1 else negBinomSeries β n))))) := by
          rw [pow_add, pow_add, pow_one, mul_neg_one, neg_smul, Algebra.mul_smul_comm, mul_assoc]

private lemma denom_mul_sum_gfExpansionTerm {R : Type*} [CommRing R] (α β : R) (M : ℕ) :
    transferMatrixCharacteristicPoly α β *
        (∑ n ∈ Finset.range (M + 1), gfExpansionTerm α β n) =
      (1 - C β * X) + X ^ 2 * gfExpansionTerm α β M := by
  rw [transferMatrixCharacteristicPoly_eq_factor_add_sq]
  induction M with
  | zero =>
    rw [Finset.sum_range_one, gfExpansionTerm_zero, add_mul, mul_assoc (1 - C α * X),
      mul_left_comm (1 - C α * X), one_sub_C_mul_X_mul_negBinomSeries_one, mul_one]
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, add_mul ((1 - C α * X) * (1 - C β * X)) (X ^ 2),
      factor_mul_gfExpansionTerm_succ]
    abel

private lemma coeff_gfExpansionTerm_of_pos {R : Type*} [CommRing R] (α β : R) {N n : ℕ}
    (hn : 1 ≤ n) (hNn : 2 * n ≤ N) :
    coeff N (gfExpansionTerm α β n) =
      (-1 : R) ^ n * ∑ s ∈ Finset.range (N - 2 * n + 1),
        (((N - n - s).choose n : ℕ) : R) * (((n + s - 1).choose (n - 1) : ℕ) : R) *
          α ^ (N - 2 * n - s) * β ^ s := by
  dsimp only [gfExpansionTerm]
  have hne : (n = 0) = False := eq_false (by omega)
  simp only [hne, ite_false, map_smul, smul_eq_mul]
  congr 1
  rw [mul_comm (negBinomSeries α (n + 1)), mul_comm (X ^ (2 * n)), coeff_mul_X_pow',
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hNn)),
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      coeff i (negBinomSeries β n) * coeff j (negBinomSeries α (n + 1)))]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsle : s ≤ N - 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [coeff_negBinomSeries, coeff_negBinomSeries]
  have e1 : N - 2 * n - s + (n + 1) - 1 = N - n - s := by omega
  have e2 : s + n - 1 = n + s - 1 := by omega
  have e3 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [e1, e2, e3]
  ring

/-- Bivariate double-sum expansion of `M_{11}^{(N)}` in powers of `α` and `β` (Section 4,
Proposition 3, Eq. 16): for any `N ≥ 2` over a commutative ring `R`,
`M_{11}^{(N)} = α^N + ∑_{n=1}^{⌊N/2⌋} (-1)^n ∑_{s=0}^{N-2n} C(N-n-s, n) C(n+s-1, n-1)`
`α^{N-2n-s} β^s`. -/
theorem transferMatrixEntry11_bivariate {R : Type*} [CommRing R] (α β : R) {N : ℕ} (hN : 2 ≤ N) :
    transferMatrixEntry11 α β N =
      α ^ N + ∑ n ∈ Finset.Icc 1 (N / 2), (-1 : R) ^ n *
        ∑ s ∈ Finset.range (N - 2 * n + 1),
          (((N - n - s).choose n : ℕ) : R) * (((n + s - 1).choose (n - 1) : ℕ) : R) *
            α ^ (N - 2 * n - s) * β ^ s := by
  rcases N with _ | _ | N
  · omega
  · omega
  · let M := N + 2
    change transferMatrixEntry11 α β M =
      α ^ M + ∑ n ∈ Finset.Icc 1 (M / 2), (-1 : R) ^ n *
        ∑ s ∈ Finset.range (M - 2 * n + 1),
          (((M - n - s).choose n : ℕ) : R) * (((n + s - 1).choose (n - 1) : ℕ) : R) *
            α ^ (M - 2 * n - s) * β ^ s
    let S : PowerSeries R := ∑ n ∈ Finset.range (M / 2 + 1), gfExpansionTerm α β n
    have hmul : transferMatrixCharacteristicPoly α β * S =
        (1 - C β * X) + X ^ 2 * gfExpansionTerm α β (M / 2) :=
      denom_mul_sum_gfExpansionTerm α β (M / 2)
    have hunit : constantCoeff (transferMatrixCharacteristicPoly α β) = (1 : Rˣ) := by simp
    have hinv := congrArg (fun f : PowerSeries R ↦
        PowerSeries.invOfUnit (transferMatrixCharacteristicPoly α β) 1 * f) hmul
    rw [← mul_assoc, mul_comm (PowerSeries.invOfUnit _ 1),
      PowerSeries.mul_invOfUnit _ 1 hunit, one_mul, mul_add, mul_comm (PowerSeries.invOfUnit _ 1),
      ← transferMatrixEntry11OGF_eq] at hinv
    have hvan : coeff M (PowerSeries.invOfUnit (transferMatrixCharacteristicPoly α β) 1 *
        (X ^ 2 * gfExpansionTerm α β (M / 2))) = 0 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        coeff i (PowerSeries.invOfUnit (transferMatrixCharacteristicPoly α β) 1) *
          coeff j (X ^ 2 * gfExpansionTerm α β (M / 2)))]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp only [gfExpansionTerm]
      have hnot : ¬ (2 + 2 * (M / 2) ≤ M - i) := by omega
      rw [Algebra.mul_smul_comm, ← mul_assoc, ← pow_add, mul_comm (X ^ (2 + 2 * (M / 2))),
        map_smul, coeff_mul_X_pow', ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
        smul_zero, mul_zero]
    have heq_coeff : coeff M S = transferMatrixEntry11 α β M := by
      have hc := congrArg (coeff M) hinv
      rw [map_add, hvan, add_zero, coeff_transferMatrixEntry11OGF] at hc
      exact hc
    rw [← heq_coeff]
    dsimp only [S]
    rw [map_sum, Finset.sum_range_succ']
    have hc0 : coeff M (gfExpansionTerm α β 0) = α ^ M := by
      rw [gfExpansionTerm_zero, coeff_negBinomSeries]
      simp
    rw [hc0, add_comm]
    congr 1
    have hIcc : Finset.Icc 1 (M / 2) = Finset.Ico 1 (M / 2 + 1) := rfl
    rw [hIcc]
    have hrange : Finset.range (M / 2) = Finset.Ico 0 (M / 2) := Finset.range_eq_Ico (M / 2)
    rw [hrange, Finset.sum_Ico_add' (fun n ↦ coeff M (gfExpansionTerm α β n)) 0 (M / 2) 1]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn2 : n ≤ M / 2 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
    exact coeff_gfExpansionTerm_of_pos α β hn1 (by omega)

end BivariateExpansion

end

end Papers.arxiv_2609_08523
