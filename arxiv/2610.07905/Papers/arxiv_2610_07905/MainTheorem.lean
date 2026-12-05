module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gábor P. Nagy, Douglas S. McNeil, Attila Vajda,
"Carlet's cyclic-additive conjecture for the Kasami monomials", arXiv:2610.07905,
https://arxiv.org/abs/2610.07905. Original paper copyright (c) 2026 Gábor P. Nagy,
Douglas S. McNeil, Attila Vajda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2610_07905.PhaseFormula
public import Papers.arxiv_2610_07905.RootExistence

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Normalized Slope Form, Main Kasami Triple-Count Theorem, and Concrete Specializations

This module assembles the analytic phase-to-root-count formulas and the geometric Fermat-cubic
root-existence theorem to prove the normalized slope-form theorem, the vanishing of the Fourier
correction, the exact twisted root-count corollaries, and Carlet's cyclic-additive conjecture for
the Kasami monomials from Sections 1 and 9 of Gábor P. Nagy, Douglas S. McNeil, and Attila Vajda,
*Carlet's cyclic-additive conjecture for the Kasami monomials* (`arXiv:2610.07905`), together
with explicit intended-domain specializations over `GaloisField 2 3`, `GaloisField 2 4`, and
`GaloisField 2 6`.

## Main declarations

- Normalized slope form and Fourier-correction vanishing:
  `walshPhaseTripleSum_re_nonneg_of_normalized`,
  `slopeCount_kasamiDerivSet_eq_card_sq_div_eight_and_walshPhaseTripleSum_eq_zero`,
  `slopeCount_kasamiDerivSet_eq_card_sq_div_eight`,
  `slopeCount_kasamiDerivSet_eq_two_pow`,
  `walshPhaseTripleSum_kasamiDerivSet_eq_zero`.
- Exactness of twisted root counts on admissible cube slopes:
  `sum_twistedRootCount_eq_ncard_mu3Set_sq`,
  `twistedRootCount_eq_one_of_normalized`,
  `sum_twistedRootCount_eq_nine_of_even`,
  `twistedRootCount_one_one_eq_one_of_odd`.
- Main theorem on Kasami triple counts and Singer-like cyclic-additive difference sets:
  `kasamiTripleCount_eq_two_pow`,
  `kasamiTripleCount_eq_two_pow_of_natCard`,
  `isSingerCyclicAdditiveDiffSet_kasamiDerivSet`,
  `isSingerCyclicAdditiveDiffSet_kasamiDerivSet_of_natCard`.
- Concrete finite-field specializations and non-vacuity checks:
  `exists_distinct_nonzero_galoisField_two`,
  `exists_admissible_cube_slope_galoisField_two_three`,
  `exists_admissible_cube_slope_galoisField_two_six`,
  `kasamiTripleCount_galoisField_two_three_two`,
  `kasamiTripleCount_galoisField_two_four_one`,
  `isSingerCyclicAdditiveDiffSet_galoisField_two_six_five`.

## Source correspondence

`conjecture-proof-v3.tex` (`arXiv:2610.07905`) under standard Lean
axioms:
- Section 1.3: `kasamiTripleCount_eq_two_pow`,
  `kasamiTripleCount_eq_two_pow_of_natCard`,
  `isSingerCyclicAdditiveDiffSet_kasamiDerivSet`,
  `isSingerCyclicAdditiveDiffSet_kasamiDerivSet_of_natCard`.
- Section 9:
  `walshPhaseTripleSum_re_nonneg_of_normalized`,
  `slopeCount_kasamiDerivSet_eq_card_sq_div_eight_and_walshPhaseTripleSum_eq_zero`,
  `slopeCount_kasamiDerivSet_eq_card_sq_div_eight`,
  `slopeCount_kasamiDerivSet_eq_two_pow`,
  `walshPhaseTripleSum_kasamiDerivSet_eq_zero`,
  `sum_twistedRootCount_eq_ncard_mu3Set_sq`,
  `twistedRootCount_eq_one_of_normalized`,
  `sum_twistedRootCount_eq_nine_of_even`,
  `twistedRootCount_one_one_eq_one_of_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_07905

open FiniteField

attribute [local instance] ZMod.algebra

/-! ### Normalized slope form and Fourier-correction vanishing -/

section NormalizedSlopeForm

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Pointwise nonnegativity of the Walsh phase triple sum for `kasamiDerivSet K k` at every
admissible slope `ρ` under normalized odd Kasami parameters (`Odd k`, `Nat.Coprime k n`,
`2 ^ k + 1 = 3 * m`, `Nat.Coprime m (2 ^ n - 1)`). -/
theorem walshPhaseTripleSum_re_nonneg_of_normalized {n k m : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hk : Odd k) (hcop : Nat.Coprime k n)
    (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1)) {ρ : K}
    (hρ : IsAdmissibleSlope ρ) :
    0 ≤ (walshPhaseTripleSum (FiniteField.traceAddChar 2 K) (kasamiDerivSet K k) ρ).re := by
  set ψ := FiniteField.traceAddChar 2 K
  set Δ := kasamiDerivSet K k
  have hψ : ψ.IsPrimitive := isPrimitive_traceAddChar 2 K
  have hm1 : 1 ≤ m := by have : 0 < 2 ^ k := (by positivity); omega
  obtain ⟨D, hD1, hmD⟩ := exists_pos_mod_inv_of_coprime (K := K) (hK ▸ hcopm)
  have hS : ∀ a : K, a ≠ 0 →
      2 * walshCoeff ψ Δ a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a := by
    intro a ha
    rw [← hm]
    exact two_mul_walshCoeff_kasamiDerivSet_eq hK hk hcop hm hcopm ha
  rw [walshPhaseTripleSum_def]
  by_cases hcub : (∃ A : K, A ^ 3 = ρ) ∧ (∃ B : K, B ^ 3 = 1 + ρ)
  · rcases hcub with ⟨⟨A, hA3⟩, ⟨B, hB3⟩⟩
    obtain ⟨hρ0, hρ1⟩ := isAdmissibleSlope_iff.mp hρ
    have hA0 : A ≠ 0 := fun h0 ↦ hρ0 (by rw [← hA3, h0, zero_pow three_ne_zero])
    have hA1 : A ^ 3 ≠ 1 := by rwa [hA3]
    have hAB : A ^ 3 + B ^ 3 = 1 := by
      rw [hA3, hB3, add_comm ρ, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hsolv : RootEqSolvable m K :=
      rootEqSolvable_of_kasami_params hK hcop hm fun _ ↦ hcopm
    rw [← hA3]
    exact phaseTripleSum_cube_one_add_re_nonneg_of_rootEqSolvable hψ hm1 hD1 hmD hS hsolv
      hA0 hAB hA1
  · have hnc : (¬ ∃ A : K, A ^ 3 = ρ) ∨ (¬ ∃ B : K, B ^ 3 = 1 + ρ) := not_and_or.mp hcub
    rw [phaseTripleSum_eq_zero_of_not_exists_cube hψ hS hnc, Complex.zero_re]

/-- Normalized slope-form rigidity: when `Fintype.card K = 2 ^ n`, `1 ≤ k`, `k < n`, `Odd k`,
`Nat.Coprime k n`, `2 ^ k + 1 = 3 * m`, and `Nat.Coprime m (2 ^ n - 1)`, every admissible slope
`ρ` satisfies `(slopeCount (kasamiDerivSet K k) ρ : ℝ) = (Fintype.card K : ℝ) ^ 2 / 8` and
`walshPhaseTripleSum (FiniteField.traceAddChar 2 K) (kasamiDerivSet K k) ρ = 0`. -/
theorem slopeCount_kasamiDerivSet_eq_card_sq_div_eight_and_walshPhaseTripleSum_eq_zero
    {n k m : ℕ} (hK : Fintype.card K = 2 ^ n) (hk₁ : 1 ≤ k) (hkn : k < n) (hk : Odd k)
    (hcop : Nat.Coprime k n) (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1))
    {ρ : K} (hρ : IsAdmissibleSlope ρ) :
    (slopeCount (kasamiDerivSet K k) ρ : ℝ) = (Fintype.card K : ℝ) ^ 2 / 8 ∧
      walshPhaseTripleSum (FiniteField.traceAddChar 2 K) (kasamiDerivSet K k) ρ = 0 := by
  classical
  set ψ := FiniteField.traceAddChar 2 K
  set Δ := kasamiDerivSet K k
  have hn2 : 2 ≤ n := by omega
  have hQ_gt_2 : 2 < Fintype.card K := by
    rw [hK]
    calc 2 < 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
  have hQ_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by positivity
  have hΔ : 2 * Δ.ncard = Fintype.card K :=
    two_mul_ncard_kasamiDerivSet_eq_card hK hk₁ hkn hcop
  have hψ : ψ.IsPrimitive := isPrimitive_traceAddChar 2 K
  have hSfin : (admissibleSlopeSet K).Finite := Set.toFinite _
  let S : Finset K := hSfin.toFinset
  have hρS : ρ ∈ S := (Set.Finite.mem_toFinset hSfin).mpr (mem_admissibleSlopeSet_iff.mpr hρ)
  have hSne : S.Nonempty := ⟨ρ, hρS⟩
  have hScard : (S.card : ℝ) = ((admissibleSlopeSet K).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hSfin]
  have havg :
      (S.card : ℝ)⁻¹ * ∑ x ∈ S, (slopeCount Δ x : ℝ) = (Fintype.card K : ℝ) ^ 2 / 8 := by
    rw [hScard, ← finsum_mem_eq_finite_toFinset_sum (fun x ↦ (slopeCount Δ x : ℝ)) hSfin]
    exact admissibleSlope_average_slopeCount hQ_gt_2 hΔ
  have hdecomp : ∀ x ∈ S,
      (slopeCount Δ x : ℝ) =
        (Fintype.card K : ℝ) ^ 2 / 8 + (walshPhaseTripleSum ψ Δ x).re / (Fintype.card K : ℝ) :=
    fun x _ ↦ slopeCount_eq_card_sq_div_eight_add_re_walshPhaseTripleSum hΔ hψ x
  have hnonneg : ∀ x ∈ S, 0 ≤ (walshPhaseTripleSum ψ Δ x).re := fun x hx ↦
    walshPhaseTripleSum_re_nonneg_of_normalized hK hk hcop hm hcopm
      (mem_admissibleSlopeSet_iff.mp ((Set.Finite.mem_toFinset hSfin).mp hx))
  obtain ⟨hNρ, hZρ_re⟩ :=
    eq_and_eq_zero_of_average_eq hSne hQ_pos hdecomp hnonneg havg ρ hρS
  refine ⟨hNρ, Complex.ext ?_ ?_⟩
  · simpa using hZρ_re
  · exact (walshPhaseTripleSum_traceAddChar_im_eq_zero Δ ρ).trans Complex.zero_im.symm

/-- Normalized slope-form theorem: under `Fintype.card K = 2 ^ n`, `1 ≤ k`, `k < n`, `Odd k`,
`Nat.Coprime k n`, `2 ^ k + 1 = 3 * m`, and `Nat.Coprime m (2 ^ n - 1)` (from which
`2 * (kasamiDerivSet K k).ncard = Fintype.card K` holds automatically), every admissible slope `ρ`
has `(slopeCount (kasamiDerivSet K k) ρ : ℝ) = (Fintype.card K : ℝ) ^ 2 / 8`. -/
theorem slopeCount_kasamiDerivSet_eq_card_sq_div_eight {n k m : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hk₁ : 1 ≤ k) (hkn : k < n) (hk : Odd k)
    (hcop : Nat.Coprime k n) (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1))
    {ρ : K} (hρ : IsAdmissibleSlope ρ) :
    (slopeCount (kasamiDerivSet K k) ρ : ℝ) = (Fintype.card K : ℝ) ^ 2 / 8 :=
  (slopeCount_kasamiDerivSet_eq_card_sq_div_eight_and_walshPhaseTripleSum_eq_zero
    hK hk₁ hkn hk hcop hm hcopm hρ).1

/-- Natural-number form of the normalized slope-form theorem: under normalized odd Kasami
parameters, `slopeCount (kasamiDerivSet K k) ρ = 2 ^ (2 * n - 3)` for every admissible slope `ρ`. -/
theorem slopeCount_kasamiDerivSet_eq_two_pow {n k m : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hk₁ : 1 ≤ k) (hkn : k < n) (hk : Odd k)
    (hcop : Nat.Coprime k n) (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1))
    {ρ : K} (hρ : IsAdmissibleSlope ρ) :
    slopeCount (kasamiDerivSet K k) ρ = 2 ^ (2 * n - 3) := by
  have hn2 : 2 ≤ n := by omega
  have hreal : (slopeCount (kasamiDerivSet K k) ρ : ℝ) = ((2 ^ (2 * n - 3) : ℕ) : ℝ) :=
    (slopeCount_kasamiDerivSet_eq_card_sq_div_eight hK hk₁ hkn hk hcop hm hcopm hρ).trans
      (card_sq_div_eight_eq_two_pow hK hn2)
  exact_mod_cast hreal

/-- Vanishing of the Walsh Fourier correction `walshPhaseTripleSum` across all admissible slopes
under normalized odd Kasami parameters. -/
theorem walshPhaseTripleSum_kasamiDerivSet_eq_zero {n k m : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hk₁ : 1 ≤ k) (hkn : k < n) (hk : Odd k)
    (hcop : Nat.Coprime k n) (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1))
    {ρ : K} (hρ : IsAdmissibleSlope ρ) :
    walshPhaseTripleSum (FiniteField.traceAddChar 2 K) (kasamiDerivSet K k) ρ = 0 :=
  (slopeCount_kasamiDerivSet_eq_card_sq_div_eight_and_walshPhaseTripleSum_eq_zero
    hK hk₁ hkn hk hcop hm hcopm hρ).2

/-! ### Exact twisted root counts on admissible cube slopes -/

/-- Exact total twisted root count: under normalized odd Kasami parameters and modular inverse `D`
(`1 ≤ D`, `m * D ≡ 1 [MOD Fintype.card K - 1]`), for any `A, B : K` with `A ≠ 0`, `A ^ 3 ≠ 1`,
and `A ^ 3 + B ^ 3 = 1`, the sum of `twistedRootCount D u v A B` over `u, v ∈ mu3Set K` equals
`(mu3Set K).ncard ^ 2`. -/
theorem sum_twistedRootCount_eq_ncard_mu3Set_sq {n k m D : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hk₁ : 1 ≤ k) (hkn : k < n) (hk : Odd k)
    (hcop : Nat.Coprime k n) (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1))
    (hD : 1 ≤ D) (hmD : m * D ≡ 1 [MOD Fintype.card K - 1])
    {A B : K} (hA : A ≠ 0) (hA1 : A ^ 3 ≠ 1) (hAB : A ^ 3 + B ^ 3 = 1) :
    (∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, twistedRootCount D u v A B) =
      (mu3Set K).ncard ^ 2 := by
  set ψ := FiniteField.traceAddChar 2 K
  set Δ := kasamiDerivSet K k
  have hm1 : 1 ≤ m := by have : 0 < 2 ^ k := (by positivity); omega
  have hψ : ψ.IsPrimitive := isPrimitive_traceAddChar 2 K
  have hρ : IsAdmissibleSlope (A ^ 3) := isAdmissibleSlope_iff.mpr ⟨pow_ne_zero 3 hA, hA1⟩
  have hZ0 : walshPhaseTripleSum ψ Δ (A ^ 3) = 0 :=
    walshPhaseTripleSum_kasamiDerivSet_eq_zero hK hk₁ hkn hk hcop hm hcopm hρ
  have hS : ∀ a : K, a ≠ 0 →
      2 * walshCoeff ψ Δ a = ((Fintype.card K : ℂ) / ((Fintype.card K - 1 : ℕ) : ℂ)) *
        ∑ᶠ χ : MulChar K ℂ, (gaussSum (χ ^ (3 * m)) ψ / gaussSum (χ ^ 3) ψ) * χ a := by
    intro a ha
    rw [← hm]
    exact two_mul_walshCoeff_kasamiDerivSet_eq hK hk hcop hm hcopm ha
  have hid := phaseTripleSum_cube_one_add_eq_twistedRootCount hψ hm1 hD hmD hS hA hAB hA1
  rw [← walshPhaseTripleSum_def, hZ0] at hid
  have hQne : ((Fintype.card K : ℂ) ^ 2 / 8) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (by norm_num)
  have hsub0 :
      (∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, (twistedRootCount D u v A B : ℂ)) -
        ((mu3Set K).ncard : ℂ) ^ 2 = 0 :=
    (mul_eq_zero.mp hid.symm).resolve_left hQne
  have hfin : (mu3Set K).Finite := Set.toFinite _
  have hcast :
      (((∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, twistedRootCount D u v A B : ℕ) : ℂ)) =
        ∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, (twistedRootCount D u v A B : ℂ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
        Nat.cast_sum]
  have heqC :
      (((∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, twistedRootCount D u v A B : ℕ) : ℂ)) =
        (((mu3Set K).ncard ^ 2 : ℕ) : ℂ) := by
    rw [hcast, Nat.cast_pow]
    exact sub_eq_zero.mp hsub0
  exact_mod_cast heqC

/-- Exactness on every twisted fibre: under normalized odd Kasami parameters and modular inverse
`D`, every pair `u, v ∈ mu3Set K` and admissible cube slope `(A ^ 3, B ^ 3)` (`A ≠ 0`, `A ^ 3 ≠ 1`,
`A ^ 3 + B ^ 3 = 1`) satisfies `twistedRootCount D u v A B = 1`. -/
theorem twistedRootCount_eq_one_of_normalized {n k m D : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hk₁ : 1 ≤ k) (hkn : k < n) (hk : Odd k)
    (hcop : Nat.Coprime k n) (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1))
    (hD : 1 ≤ D) (hmD : m * D ≡ 1 [MOD Fintype.card K - 1])
    {A B : K} (hA : A ≠ 0) (hA1 : A ^ 3 ≠ 1) (hAB : A ^ 3 + B ^ 3 = 1)
    {u v : K} (hu : u ∈ mu3Set K) (hv : v ∈ mu3Set K) :
    twistedRootCount D u v A B = 1 := by
  classical
  have hm1 : 1 ≤ m := by have : 0 < 2 ^ k := (by positivity); omega
  have hsolv : RootEqSolvable m K :=
    rootEqSolvable_of_kasami_params hK hcop hm fun _ ↦ hcopm
  have hfin : (mu3Set K).Finite := Set.toFinite _
  let M : Finset K := hfin.toFinset
  have hge : ∀ p ∈ M ×ˢ M, 1 ≤ twistedRootCount D p.1 p.2 A B := fun p hp ↦ by
    rcases Finset.mem_product.mp hp with ⟨hpu, hpv⟩
    exact one_le_twistedRootCount_of_rootEqSolvable hm1 hD hmD hsolv hA hA1 hAB
      ((Set.Finite.mem_toFinset hfin).mp hpu) ((Set.Finite.mem_toFinset hfin).mp hpv)
  have hsum_prod :
      ∑ p ∈ M ×ˢ M, twistedRootCount D p.1 p.2 A B = ∑ p ∈ M ×ˢ M, 1 := by
    rw [Finset.sum_product, Finset.sum_const, Finset.card_product, smul_eq_mul, mul_one, ← sq]
    have hMcard : M.card = (mu3Set K).ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
    rw [hMcard, ← sum_twistedRootCount_eq_ncard_mu3Set_sq hK hk₁ hkn hk hcop hm hcopm hD hmD
      hA hA1 hAB, finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact Finset.sum_congr rfl fun x _ ↦ (finsum_mem_eq_finite_toFinset_sum _ hfin).symm
  have hsub_zero : ∑ p ∈ M ×ˢ M, (twistedRootCount D p.1 p.2 A B - 1) = 0 := by
    have hadd :
        ∑ p ∈ M ×ˢ M, ((twistedRootCount D p.1 p.2 A B - 1) + 1) =
          ∑ p ∈ M ×ˢ M, 1 := by
      rw [Finset.sum_congr rfl fun p hp ↦ Nat.sub_add_cancel (hge p hp), hsum_prod]
    rw [Finset.sum_add_distrib] at hadd
    omega
  have hp_mem : (u, v) ∈ M ×ˢ M :=
    Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr hu,
      (Set.Finite.mem_toFinset hfin).mpr hv⟩
  have hzero : twistedRootCount D u v A B - 1 = 0 :=
    (Finset.sum_eq_zero_iff.mp hsub_zero) (u, v) hp_mem
  have h1 : 1 ≤ twistedRootCount D u v A B := hge (u, v) hp_mem
  omega

/-- In even dimension `n`, the sum of the nine twisted root counts `twistedRootCount D u v A B`
over `u, v ∈ mu3Set K` at any admissible cube slope `(A ^ 3, B ^ 3)` equals `9`. -/
theorem sum_twistedRootCount_eq_nine_of_even {n k m D : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hn : Even n) (hk₁ : 1 ≤ k) (hkn : k < n) (hk : Odd k)
    (hcop : Nat.Coprime k n) (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1))
    (hD : 1 ≤ D) (hmD : m * D ≡ 1 [MOD Fintype.card K - 1])
    {A B : K} (hA : A ≠ 0) (hA1 : A ^ 3 ≠ 1) (hAB : A ^ 3 + B ^ 3 = 1) :
    (∑ᶠ u ∈ mu3Set K, ∑ᶠ v ∈ mu3Set K, twistedRootCount D u v A B) = 9 := by
  have hn1 : 1 ≤ n := by omega
  rw [sum_twistedRootCount_eq_ncard_mu3Set_sq hK hk₁ hkn hk hcop hm hcopm hD hmD hA hA1 hAB,
    ncard_mu3Set_eq_three_of_even hK hn1 hn]
  norm_num

/-- In odd dimension `n`, the untwisted root count `twistedRootCount D 1 1 A B` at any admissible
cube slope `(A ^ 3, B ^ 3)` equals `1`. -/
theorem twistedRootCount_one_one_eq_one_of_odd {n k m D : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hn : Odd n) (hk₁ : 1 ≤ k) (hkn : k < n) (hk : Odd k)
    (hcop : Nat.Coprime k n) (hm : 2 ^ k + 1 = 3 * m) (hcopm : Nat.Coprime m (2 ^ n - 1))
    (hD : 1 ≤ D) (hmD : m * D ≡ 1 [MOD Fintype.card K - 1])
    {A B : K} (hA : A ≠ 0) (hA1 : A ^ 3 ≠ 1) (hAB : A ^ 3 + B ^ 3 = 1) :
    twistedRootCount D 1 1 A B = 1 := by
  have hcard : (mu3Set K).ncard = 1 := ncard_mu3Set_eq_one_of_odd hK hn
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
  have ha1 : a = 1 := by
    have h1 : (1 : K) ∈ ({a} : Set K) := ha ▸ one_mem_mu3Set K
    exact (Set.mem_singleton_iff.mp h1).symm
  have hmu : mu3Set K = {1} := ha1 ▸ ha
  have hsum := sum_twistedRootCount_eq_ncard_mu3Set_sq hK hk₁ hkn hk hcop hm hcopm hD hmD
    hA hA1 hAB
  rwa [hcard, one_pow, hmu, finsum_mem_singleton, finsum_mem_singleton] at hsum

end NormalizedSlopeForm

/-! ### Main theorem: Carlet's cyclic-additive conjecture for Kasami monomials -/

section MainTheorem

/-- Carlet's cyclic-additive conjecture for the Kasami monomials: for any finite field `K` of
characteristic `2` with `Fintype.card K = 2 ^ n`, any `k : ℕ` with `Nat.Coprime k n`, and all
distinct nonzero `v₁, v₂ : K`, the triple solution count `kasamiTripleCount k v₁ v₂` on
`kasamiDerivSet K k` equals `2 ^ (2 * n - 3)`. -/
theorem kasamiTripleCount_eq_two_pow {K : Type*} [Field K] [Fintype K] [CharP K 2] {n k : ℕ}
    (hK : Fintype.card K = 2 ^ n) (hk : Nat.Coprime k n)
    {v₁ v₂ : K} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) :
    kasamiTripleCount k v₁ v₂ = 2 ^ (2 * n - 3) := by
  have hn2 : 2 ≤ n := two_le_of_card_eq_two_pow_of_ne hK hv₁ hv₂ hne
  set r := k % n
  obtain ⟨hr1, hrn, hrcop⟩ := one_le_mod_and_lt_and_coprime hn2 hk
  rw [kasamiTripleCount_eq_mod hK k v₁ v₂]
  obtain ⟨k₀, m, hor, hk₀1, hk₀n, hk₀odd, hk₀cop, hm, hcopm⟩ :=
    exists_normalized_kasami_param_Ioo hr1 hrn hrcop
  have htrans :
      ∃ w₁ w₂ : K, w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ w₁ ≠ w₂ ∧
        kasamiTripleCount r v₁ v₂ = kasamiTripleCount k₀ w₁ w₂ := by
    rcases hor with rfl | rfl
    · exact ⟨v₁, v₂, hv₁, hv₂, hne, rfl⟩
    · exact exists_kasamiTripleCount_eq_sub hK hrn.le hv₁ hv₂ hne
  obtain ⟨w₁, w₂, hw₁, hw₂, hwne, hcount⟩ := htrans
  rw [hcount, kasamiTripleCount_eq_slopeCount k₀ hw₁ w₂]
  exact slopeCount_kasamiDerivSet_eq_two_pow hK hk₀1 hk₀n hk₀odd hk₀cop hm hcopm
    (isAdmissibleSlope_div hw₁ hw₂ hwne)

/-- `Nat.card` formulation of `kasamiTripleCount_eq_two_pow` for any finite field `[Field K]`
`[Finite K] [CharP K 2]` with `Nat.card K = 2 ^ n` and `Nat.Coprime k n`. -/
theorem kasamiTripleCount_eq_two_pow_of_natCard {K : Type*} [Field K] [Finite K] [CharP K 2]
    {n k : ℕ} (hK : Nat.card K = 2 ^ n) (hk : Nat.Coprime k n)
    {v₁ v₂ : K} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne : v₁ ≠ v₂) :
    kasamiTripleCount k v₁ v₂ = 2 ^ (2 * n - 3) := by
  let _ : Fintype K := Fintype.ofFinite K
  exact kasamiTripleCount_eq_two_pow (Nat.card_eq_fintype_card (α := K) ▸ hK) hk hv₁ hv₂ hne

/-- For any finite field `K` of characteristic `2` with `Fintype.card K = 2 ^ n` and any `k : ℕ`
with `Nat.Coprime k n`, the normalized Kasami derivative image `kasamiDerivSet K k` is a
cyclic-additive difference set with Singer-like parameters at degree `n`. -/
theorem isSingerCyclicAdditiveDiffSet_kasamiDerivSet {K : Type*} [Field K] [Fintype K] [CharP K 2]
    {n k : ℕ} (hK : Fintype.card K = 2 ^ n) (hk : Nat.Coprime k n) :
    IsSingerCyclicAdditiveDiffSet n (kasamiDerivSet K k) :=
  isSingerCyclicAdditiveDiffSet_iff.mpr fun _ _ hv₁ hv₂ hne ↦
    kasamiTripleCount_eq_two_pow hK hk hv₁ hv₂ hne

/-- `Nat.card` formulation of `isSingerCyclicAdditiveDiffSet_kasamiDerivSet` for any finite field
`[Field K] [Finite K] [CharP K 2]` with `Nat.card K = 2 ^ n` and `Nat.Coprime k n`. -/
theorem isSingerCyclicAdditiveDiffSet_kasamiDerivSet_of_natCard {K : Type*} [Field K] [Finite K]
    [CharP K 2] {n k : ℕ} (hK : Nat.card K = 2 ^ n) (hk : Nat.Coprime k n) :
    IsSingerCyclicAdditiveDiffSet n (kasamiDerivSet K k) := by
  let _ : Fintype K := Fintype.ofFinite K
  exact isSingerCyclicAdditiveDiffSet_kasamiDerivSet (Nat.card_eq_fintype_card (α := K) ▸ hK) hk

end MainTheorem

/-! ### Concrete finite-field specializations and intended-domain non-vacuity -/

section ConcreteSpecializations

/-- Every `GaloisField 2 n` with `2 ≤ n` possesses a pair of distinct nonzero elements `v₁, v₂`,
witnessing non-vacuity of the admissible coefficient hypotheses. -/
theorem exists_distinct_nonzero_galoisField_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ v₁ v₂ : GaloisField 2 n, v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ v₁ ≠ v₂ := by
  classical
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hK : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n (by omega)]
  have hcard : 4 ≤ Fintype.card (GaloisField 2 n) := by
    rw [hK]
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  let rest : Finset (GaloisField 2 n) := Finset.univ \ ({0, 1} : Finset (GaloisField 2 n))
  have hsub : 2 ≤ rest.card := by
    dsimp only [rest]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair zero_ne_one]
    omega
  obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by omega : 0 < rest.card)
  dsimp only [rest] at hv₂
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv₂
  exact ⟨1, v₂, one_ne_zero, hv₂.2.1, Ne.symm hv₂.2.2⟩

private lemma exists_admissible_cube_pair_of_seven_dvd {K : Type*} [Field K] [Fintype K]
    [CharP K 2] (hdvd : 7 ∣ Fintype.card K - 1) :
    ∃ A B : K, A ≠ 0 ∧ B ≠ 0 ∧ A ^ 3 ≠ 1 ∧ A ^ 3 + B ^ 3 = 1 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hdvd_units : 7 ∣ Fintype.card Kˣ := by rwa [Fintype.card_units]
  obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card 7 hdvd_units
  have hu7 : (u : K) ^ 7 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu_ord, pow_orderOf_eq_one, Units.val_one]
  have hu1 : (u : K) ≠ 1 := by
    intro h1
    have hu_eq : u = 1 := Units.ext h1
    rw [hu_eq, orderOf_one] at hu_ord
    omega
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  have h1u0 : 1 + (u : K) ≠ 0 := fun h0 ↦
    hu1 (by
      have h := add_eq_zero_iff_eq_neg.mp h0
      rw [CharTwo.neg_eq] at h
      exact h.symm)
  have hu8 : (u : K) ^ 8 = (u : K) := by
    calc (u : K) ^ 8 = (u : K) ^ 7 * (u : K) := by rw [pow_succ]
      _ = (u : K) := by rw [hu7, one_mul]
  have h1u8 : (1 + (u : K)) ^ 8 = 1 + (u : K) := by
    have hadd8 : ∀ x y : K, (x + y) ^ 8 = x ^ 8 + y ^ 8 := fun x y ↦ by
      calc (x + y) ^ 8 = (((x + y) ^ 2) ^ 2) ^ 2 := by ring
        _ = x ^ 8 + y ^ 8 := by
            rw [add_pow_char, add_pow_char, add_pow_char]; ring
    rw [hadd8, one_pow, hu8]
  have h1u7 : (1 + (u : K)) ^ 7 = 1 := by
    apply mul_right_cancel₀ h1u0
    rw [← pow_succ, h1u8, one_mul]
  refine ⟨(u : K) ^ 5, (1 + (u : K)) ^ 5, pow_ne_zero 5 hu0, pow_ne_zero 5 h1u0, ?_, ?_⟩
  · have hA3 : ((u : K) ^ 5) ^ 3 = (u : K) := by
      calc ((u : K) ^ 5) ^ 3 = ((u : K) ^ 7) ^ 2 * (u : K) := by ring
        _ = (u : K) := by rw [hu7, one_pow, one_mul]
    rwa [hA3]
  · have hA3 : ((u : K) ^ 5) ^ 3 = (u : K) := by
      calc ((u : K) ^ 5) ^ 3 = ((u : K) ^ 7) ^ 2 * (u : K) := by ring
        _ = (u : K) := by rw [hu7, one_pow, one_mul]
    have hB3 : ((1 + (u : K)) ^ 5) ^ 3 = 1 + (u : K) := by
      calc ((1 + (u : K)) ^ 5) ^ 3 = ((1 + (u : K)) ^ 7) ^ 2 * (1 + (u : K)) := by ring
        _ = 1 + (u : K) := by rw [h1u7, one_pow, one_mul]
    rw [hA3, hB3, add_comm (u : K), add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Non-vacuity in odd dimension (`GaloisField 2 3`, `#K = 8`): there exist nonzero `A, B` on the
affine Fermat cubic `A ^ 3 + B ^ 3 = 1` with admissible cube slope `A ^ 3 ≠ 1`, and at `k = 1`,
`m = 1`, `D = 1` the untwisted root count `twistedRootCount 1 1 1 A B` equals `1`. -/
theorem exists_admissible_cube_slope_galoisField_two_three :
    ∃ A B : GaloisField 2 3, A ≠ 0 ∧ B ≠ 0 ∧ A ^ 3 ≠ 1 ∧ A ^ 3 + B ^ 3 = 1 ∧
      twistedRootCount 1 1 1 A B = 1 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hK : Fintype.card (GaloisField 2 3) = 2 ^ 3 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
  obtain ⟨A, B, hA, hB, hA1, hAB⟩ :=
    exists_admissible_cube_pair_of_seven_dvd (K := GaloisField 2 3) (by rw [hK]; decide)
  refine ⟨A, B, hA, hB, hA1, hAB, ?_⟩
  exact twistedRootCount_one_one_eq_one_of_odd hK (by decide) (le_refl 1) (by decide)
    (by decide) (by decide) (m := 1) rfl (by decide) (le_refl 1)
    (by rw [mul_one]) hA hA1 hAB

/-- Non-vacuity in even dimension (`GaloisField 2 6`, `#K = 64`): there exist nonzero `A, B` on the
affine Fermat cubic `A ^ 3 + B ^ 3 = 1` with admissible cube slope `A ^ 3 ≠ 1`, and at `k = 1`,
`m = 1`, `D = 1` the sum of the nine twisted root counts over `mu3Set` equals `9`. -/
theorem exists_admissible_cube_slope_galoisField_two_six :
    ∃ A B : GaloisField 2 6, A ≠ 0 ∧ B ≠ 0 ∧ A ^ 3 ≠ 1 ∧ A ^ 3 + B ^ 3 = 1 ∧
      (∑ᶠ u ∈ mu3Set (GaloisField 2 6),
        ∑ᶠ v ∈ mu3Set (GaloisField 2 6), twistedRootCount 1 u v A B) = 9 := by
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite (GaloisField 2 6)
  have hK : Fintype.card (GaloisField 2 6) = 2 ^ 6 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
  obtain ⟨A, B, hA, hB, hA1, hAB⟩ :=
    exists_admissible_cube_pair_of_seven_dvd (K := GaloisField 2 6) (by rw [hK]; decide)
  refine ⟨A, B, hA, hB, hA1, hAB, ?_⟩
  exact sum_twistedRootCount_eq_nine_of_even hK (by decide) (le_refl 1) (by decide)
    (by decide) (by decide) (m := 1) rfl (by decide) (le_refl 1)
    (by rw [mul_one]) hA hA1 hAB

/-- Concrete specialization in odd dimension (`GaloisField 2 3`, even parameter `k = 2` exercising
Frobenius parameter normalization): there exist distinct nonzero `v₁, v₂` and every such pair
satisfies `kasamiTripleCount 2 v₁ v₂ = 8`. -/
theorem kasamiTripleCount_galoisField_two_three_two :
    (∃ v₁ v₂ : GaloisField 2 3, v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ v₁ ≠ v₂) ∧
      ∀ v₁ v₂ : GaloisField 2 3, v₁ ≠ 0 → v₂ ≠ 0 → v₁ ≠ v₂ →
        kasamiTripleCount 2 v₁ v₂ = 8 := by
  have hK : Nat.card (GaloisField 2 3) = 2 ^ 3 := GaloisField.card 2 3 (by decide)
  refine ⟨exists_distinct_nonzero_galoisField_two (by decide), fun v₁ v₂ hv₁ hv₂ hne ↦ ?_⟩
  simpa using kasamiTripleCount_eq_two_pow_of_natCard hK (n := 3) (k := 2) (by decide) hv₁ hv₂ hne

/-- Concrete specialization in even dimension (`GaloisField 2 4`, `#K = 16`, `k = 1`): there exist
distinct nonzero `v₁, v₂` and every such pair satisfies `kasamiTripleCount 1 v₁ v₂ = 32`. -/
theorem kasamiTripleCount_galoisField_two_four_one :
    (∃ v₁ v₂ : GaloisField 2 4, v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ v₁ ≠ v₂) ∧
      ∀ v₁ v₂ : GaloisField 2 4, v₁ ≠ 0 → v₂ ≠ 0 → v₁ ≠ v₂ →
        kasamiTripleCount 1 v₁ v₂ = 32 := by
  have hK : Nat.card (GaloisField 2 4) = 2 ^ 4 := GaloisField.card 2 4 (by decide)
  refine ⟨exists_distinct_nonzero_galoisField_two (by decide), fun v₁ v₂ hv₁ hv₂ hne ↦ ?_⟩
  simpa using kasamiTripleCount_eq_two_pow_of_natCard hK (n := 4) (k := 1) (by decide) hv₁ hv₂ hne

/-- Concrete Singer-like cyclic-additive difference set over `GaloisField 2 6` at `k = 5`
(`2 ^ 5 + 1 = 3 * 11`, nontrivial Kasami exponent `d₅ = 993`). -/
theorem isSingerCyclicAdditiveDiffSet_galoisField_two_six_five :
    IsSingerCyclicAdditiveDiffSet 6 (kasamiDerivSet (GaloisField 2 6) 5) ∧
      2 * (kasamiDerivSet (GaloisField 2 6) 5).ncard = 64 := by
  let _ : Fintype (GaloisField 2 6) := Fintype.ofFinite (GaloisField 2 6)
  have hK : Fintype.card (GaloisField 2 6) = 2 ^ 6 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 6 (by decide)]
  refine ⟨isSingerCyclicAdditiveDiffSet_kasamiDerivSet hK (by decide), ?_⟩
  simpa [hK] using
    two_mul_ncard_kasamiDerivSet_eq_card hK (n := 6) (k := 5) (by decide) (by decide) (by decide)

end ConcreteSpecializations

end Papers.arxiv_2610_07905
