module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import Papers.arxiv_2609_15757.Assignments
public import Papers.arxiv_2609_15757.BalancedGraph
public import Papers.arxiv_2609_15757.FourierWaves
public import Papers.arxiv_2609_15757.GraphSpectra
public import Papers.arxiv_2609_15757.PriorRegimes
public import Papers.arxiv_2609_15757.SourceCoding
public import Papers.arxiv_2609_15757.SwitchingBound
public import Papers.arxiv_2609_15757.SymmetricFourier

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quaternary `q = 4, 8 ∣ n` Spectral and Coding Deduction

This module formalizes the quaternary `q = 4, 8 ∣ n` spectral and coding deduction in
Appendix C (`\label{app:prior-regimes}`) from Julius A. Zeiss, *"Optimal entanglement-assisted
source coding under a balanced-difference promise"* (`arXiv:2609.15757v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2609.15757».normalizedEigenvalue_add_const_of_even`: constant-shift invariance of
  normalized eigenvalues in the even-parity regime.
* `Papers.«arxiv-2609.15757».normalizedEigenvalue_quaternary_odd_coordSum_eq_zero`: vanishing for
  odd `t₀ + t₂`.
* `Papers.«arxiv-2609.15757».normalizedEigenvalue_quaternary_even_parity`: explicit Krawtchouk /
  binomial-ratio formula and interior bound on `{0, 2}`-supported quaternary frequencies.
* `Papers.«arxiv-2609.15757».quaternary_eight_interior_ratios`: explicit interior binomial ratios
  at `n = 8`.
* `Papers.«arxiv-2609.15757».quaternaryAttainmentFreq`,
  `Papers.«arxiv-2609.15757».freqComp_quaternaryAttainmentFreq`,
  `Papers.«arxiv-2609.15757».normalizedEigenvalue_quaternary_attainment`: quaternary attainment at
  `-1 / (n - 1)`.
* `Papers.«arxiv-2609.15757».QuaternaryInteriorSpectralHypothesis`,
  `Papers.«arxiv-2609.15757».minAdjEigenvalue_quaternary_of_interior`,
  `Papers.«arxiv-2609.15757».quaternaryInteriorSpectralHypothesis_holds`, and
  `Papers.«arxiv-2609.15757».minAdjEigenvalue_quaternary_of_eight_dvd`.

## Source correspondence

* `\label{app:prior-regimes}` (quaternary `8 ∣ n` deduction): all declarations in this module.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset BigOperators

namespace Papers.arxiv_2609_15757

private lemma sum_balancedShift_eq_zero_of_even {q ℓ n : ℕ} (hpar : Even ((q - 1) * ℓ))
    [NeZero q] {s : Fin n → ZMod q} (hs : s ∈ balancedShiftsFinset q ℓ n) :
    (∑ j : Fin n, s j) = 0 := by
  rw [mem_balancedShiftsFinset_iff] at hs
  have hstep1 : ∑ j : Fin n, s j = ∑ c' : ZMod q, ℓ • c' := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := Finset.univ)
      (fun j _ ↦ Finset.mem_univ (s j))]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ s j = c'), s j =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ s j = c'), c' :=
      Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
    rw [hcongr, Finset.sum_const, ← letterCount_def, hs c']
  have hsum_zmod : (∑ c' : ZMod q, c') = ((∑ k ∈ Finset.range q, k : ℕ) : ZMod q) := by
    rw [Nat.cast_sum]
    refine Finset.sum_bij (fun (c' : ZMod q) _ ↦ c'.val)
      (fun c' _ ↦ Finset.mem_range.mpr (ZMod.val_lt c'))
      (fun _ _ _ _ h ↦ ZMod.val_injective q h)
      (fun k hk ↦ ⟨(k : ZMod q), Finset.mem_univ _, ZMod.val_natCast_of_lt
        (Finset.mem_range.mp hk)⟩)
      (fun c' _ ↦ (ZMod.natCast_zmod_val c').symm)
  rcases hpar with ⟨m, hm⟩
  have h2 : (∑ k ∈ Finset.range q, k) * 2 = q * (q - 1) := Finset.sum_range_id_mul_two q
  have hnat : ℓ * (∑ k ∈ Finset.range q, k) = q * m := by
    have hmul : (ℓ * (∑ k ∈ Finset.range q, k)) * 2 = (q * m) * 2 := by
      calc (ℓ * (∑ k ∈ Finset.range q, k)) * 2
        _ = ℓ * ((∑ k ∈ Finset.range q, k) * 2) := by ring
        _ = ℓ * (q * (q - 1)) := by rw [h2]
        _ = q * ((q - 1) * ℓ) := by ring
        _ = q * (m + m) := by rw [hm]
        _ = (q * m) * 2 := by ring
    exact Nat.mul_right_cancel two_pos hmul
  rw [hstep1, ← Finset.smul_sum, hsum_zmod, nsmul_eq_mul, ← Nat.cast_mul, hnat]
  push_cast
  simp

/-- Constant-shift invariance of normalized eigenvalues in the even-parity regime
(`app:prior-regimes`): because every balanced shift has zero coordinate sum when `(q - 1) * ℓ` is
even, shifting a frequency `a` by a constant word `fun _ ↦ c` preserves `normalizedEigenvalue`. -/
theorem normalizedEigenvalue_add_const_of_even {q ℓ n : ℕ} (hpar : Even ((q - 1) * ℓ))
    [NeZero q] (a : Fin n → ZMod q) (c : ZMod q) :
    normalizedEigenvalue q ℓ n (fun j ↦ a j + c) = normalizedEigenvalue q ℓ n a := by
  rw [normalizedEigenvalue_def, normalizedEigenvalue_def, fourierEigenvalue_def,
    fourierEigenvalue_def]
  congr 2
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [fourierWave_def, fourierWave_def]
  congr 1
  have hsum : (∑ j : Fin n, s j) = 0 := sum_balancedShift_eq_zero_of_even hpar hs
  calc (∑ j : Fin n, (a j + c) * s j)
    _ = (∑ j : Fin n, a j * s j) + c * ∑ j : Fin n, s j := by
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ j : Fin n, a j * s j := by rw [hsum, mul_zero, add_zero]

private lemma zmodPow_four_two : zmodPow 4 (2 : ZMod 4) = -1 := by
  have hsq : zmodPow 4 (2 : ZMod 4) ^ 2 = 1 := by
    rw [sq, ← zmodPow_add]
    have h22 : (2 : ZMod 4) + 2 = 0 := by decide
    rw [h22, zmodPow_zero]
  have hne : zmodPow 4 (2 : ZMod 4) ≠ 1 := by
    intro h
    exact (by decide : (2 : ZMod 4) ≠ 0) (zmodPow_eq_one_iff.mp h)
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact (hne h).elim
  · exact h

/-- Quaternary odd-`k` vanishing (`app:prior-regimes`): when `q = 4`, `1 ≤ ℓ`, `n = 4 * ℓ`, and
`k = freqComp a 0 + freqComp a 2` is odd, `normalizedEigenvalue 4 ℓ n a = 0`. -/
theorem normalizedEigenvalue_quaternary_odd_coordSum_eq_zero {ℓ n : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : n = 4 * ℓ) (a : Fin n → ZMod 4) (hodd : Odd (freqComp a 0 + freqComp a 2)) :
    normalizedEigenvalue 4 ℓ n a = 0 := by
  let shift2 : (Fin n → ZMod 4) → (Fin n → ZMod 4) := fun s j ↦ s j + 2
  have hinv : ∀ s : Fin n → ZMod 4, shift2 (shift2 s) = s := fun s ↦ by
    ext j
    have h4 : (2 : ZMod 4) + 2 = 0 := by decide
    simp only [shift2, add_assoc, h4, add_zero]
  have hmem : ∀ s ∈ balancedShiftsFinset 4 ℓ n, shift2 s ∈ balancedShiftsFinset 4 ℓ n := by
    intro s hs
    rw [mem_balancedShiftsFinset_iff] at hs ⊢
    intro c
    have hEq : #{j : Fin n | s j + 2 = c} = #{j : Fin n | s j = c - 2} := by
      congr 1; ext j; simp [eq_sub_iff_add_eq]
    rw [letterCount_def, hEq]
    simpa [letterCount_def] using hs (c - 2)
  have hsum_comp :
      freqComp a 0 + freqComp a 1 + freqComp a 2 + freqComp a 3 = n := by
    have hs := sum_freqComp a
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [Fintype.card_fin, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hs
    omega
  have hodd_13 : Odd (freqComp a 1 + freqComp a 3) := by
    rcases hodd with ⟨m, hm⟩
    refine ⟨2 * ℓ - m - 1, ?_⟩
    omega
  have hphase_shift : zmodPow 4 (∑ j : Fin n, a j * 2) = -1 := by
    have hfib : (∑ j : Fin n, a j * 2) =
        ∑ c : ZMod 4, (freqComp a c : ZMod 4) * (c * 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := Finset.univ)
        (fun j _ ↦ Finset.mem_univ (a j))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ a j = c), a j * 2 =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ a j = c), c * 2 :=
        Finset.sum_congr rfl fun j hj ↦ congrArg (· * 2) (Finset.mem_filter.mp hj).2
      rw [hcongr, Finset.sum_const, ← freqComp_apply, nsmul_eq_mul]
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    have h02 : (0 : ZMod 4) * 2 = 0 := by decide
    have h12 : (1 : ZMod 4) * 2 = 2 := by decide
    have h22 : (2 : ZMod 4) * 2 = 0 := by decide
    have h32 : (3 : ZMod 4) * 2 = 2 := by decide
    have hsum_val : (∑ c : ZMod 4, (freqComp a c : ZMod 4) * (c * 2)) =
        (((freqComp a 1 + freqComp a 3 : ℕ) : ZMod 4) * 2) := by
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, h02, h12, h22, h32]
      push_cast
      ring
    rcases hodd_13 with ⟨k, hk⟩
    have h4 : (4 : ZMod 4) = 0 := ZMod.natCast_self 4
    have hmod : (((freqComp a 1 + freqComp a 3 : ℕ) : ZMod 4) * 2) = (2 : ZMod 4) := by
      rw [hk]
      push_cast
      linear_combination k * h4
    rw [hfib, hsum_val, hmod, zmodPow_four_two]
  have hwave : ∀ s : Fin n → ZMod 4, fourierWave a (shift2 s) = -fourierWave a s := by
    intro s
    rw [fourierWave_def, fourierWave_def]
    have hadd : (∑ j : Fin n, a j * shift2 s j) =
        (∑ j : Fin n, a j * s j) + (∑ j : Fin n, a j * 2) := by
      simp_rw [shift2, mul_add, Finset.sum_add_distrib]
    rw [hadd, zmodPow_add, hphase_shift, mul_neg_one]
  have hbij :
      (∑ s ∈ balancedShiftsFinset 4 ℓ n, fourierWave a (shift2 s)) =
        ∑ s ∈ balancedShiftsFinset 4 ℓ n, fourierWave a s :=
    Finset.sum_bij (fun s _ ↦ shift2 s) hmem
      (fun s₁ _ s₂ _ h ↦ by simpa [hinv] using congrArg shift2 h)
      (fun t ht ↦ ⟨shift2 t, hmem t ht, hinv t⟩) (fun _ _ ↦ rfl)
  simp_rw [hwave, Finset.sum_neg_distrib] at hbij
  have hsum0 : (∑ s ∈ balancedShiftsFinset 4 ℓ n, fourierWave a s) = 0 := by
    have h2s : (∑ s ∈ balancedShiftsFinset 4 ℓ n, fourierWave a s) +
        (∑ s ∈ balancedShiftsFinset 4 ℓ n, fourierWave a s) = 0 := by
      nth_rw 1 [← hbij]
      ring
    simpa [two_mul] using mul_eq_zero.mp (by linear_combination h2s :
      (2 : ℂ) * (∑ s ∈ balancedShiftsFinset 4 ℓ n, fourierWave a s) = 0) |>.resolve_left
        (by norm_num)
  have hC : (normalizedEigenvalue 4 ℓ n a : ℂ) = 0 := by
    rw [coe_normalizedEigenvalue_eq_average (by omega) hℓ hn a, hsum0, mul_zero]
  exact Complex.ofReal_eq_zero.mp hC

private lemma isHomogeneous_phaseGenPoly (q ℓ : ℕ) [NeZero q] :
    (phaseGenPoly q ℓ).IsHomogeneous (q * ℓ) := by
  rw [phaseGenPoly_def]
  have hprod :
      (∏ t : ZMod q, ∑ c : ZMod q,
          MvPolynomial.C (zmodPow q (c * t)) *
            (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ)).IsHomogeneous q := by
    have hsum_deg := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (ZMod q))
      (fun t ↦ ∑ c : ZMod q,
        MvPolynomial.C (zmodPow q (c * t)) * (MvPolynomial.X c : MvPolynomial (ZMod q) ℂ))
      (fun _ ↦ 1)
      (fun t _ ↦ MvPolynomial.IsHomogeneous.sum _ _ 1 fun c _ ↦
        MvPolynomial.isHomogeneous_C_mul_X _ c)
    simpa [ZMod.card] using hsum_deg
  exact hprod.pow ℓ

/-- Quaternary `(0, 2)`-supported spectral formula (`app:prior-regimes`): for `1 ≤ ℓ`, `n = 4 * ℓ`,
and any frequency `a` with entries in `{0, 2}`, letting `b = freqComp a 2`, the normalized
eigenvalue vanishes when `b` is odd, equals `(-1) ^ m * quaternaryBinomRatio ℓ m` when
`b = 2 * m`, equals `1` when `b = 0` or `b = n`, and satisfies `|ρ(a)| ≤ 1 / (n - 1)` for all
interior even `b = 2 * m` (`1 ≤ m ≤ 2 * ℓ - 1`). -/
theorem normalizedEigenvalue_quaternary_even_parity {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : n = 4 * ℓ)
    (a : Fin n → ZMod 4) (ha : ∀ j : Fin n, a j = 0 ∨ a j = 2) :
    (Odd (freqComp a 2) → normalizedEigenvalue 4 ℓ n a = 0) ∧
    (∀ m : ℕ, freqComp a 2 = 2 * m →
      normalizedEigenvalue 4 ℓ n a = (-1 : ℝ) ^ m * quaternaryBinomRatio ℓ m) ∧
    ((freqComp a 2 = 0 ∨ freqComp a 2 = n) → normalizedEigenvalue 4 ℓ n a = 1) ∧
    (∀ m : ℕ, freqComp a 2 = 2 * m → 1 ≤ m → m ≤ 2 * ℓ - 1 →
      |normalizedEigenvalue 4 ℓ n a| ≤ 1 / ((n : ℝ) - 1)) := by
  let g₀ : ZMod 4 → Polynomial ℂ :=
    fun c ↦ if c = 0 then 1 else if c = 2 then Polynomial.X else 0
  let φ : MvPolynomial (ZMod 4) ℂ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C g₀
  have huniv4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h12 : (1 : ZMod 4) ≠ 2 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have hg0 : g₀ 0 = 1 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hg1 : g₀ 1 = 0 := by simp only [g₀, h10, h12, ↓reduceIte]
  have hg2 : g₀ 2 = Polynomial.X := by simp only [g₀, h20, ↓reduceIte]
  have hg3 : g₀ 3 = 0 := by simp only [g₀, h30, h32, ↓reduceIte]
  have h01 : ¬ ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by decide
  have h03 : ¬ ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by decide
  have hfac : ∀ t : ZMod 4,
      φ (∑ c : ZMod 4, MvPolynomial.C (zmodPow 4 (c * t)) * MvPolynomial.X c) =
        if t = 0 ∨ t = 2 then 1 + Polynomial.X else 1 - Polynomial.X := by
    intro t
    rw [map_sum, huniv4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [φ]
    simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    rw [hg0, hg1, hg2, hg3]
    simp only [zero_mul, zmodPow_zero, map_one, mul_one, mul_zero, add_zero]
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
      generalize t = z
      revert z
      decide
    rcases ht with rfl | rfl | rfl | rfl
    · rw [mul_zero, zmodPow_zero, map_one, ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim]
      ring
    · rw [show (2 : ZMod 4) * 1 = 2 by decide, zmodPow_four_two,
        ite_eq_right_iff.mpr fun h ↦ (h01 h).elim, map_neg, map_one]
      ring
    · rw [show (2 : ZMod 4) * 2 = 0 by decide, zmodPow_zero, map_one,
        ite_eq_left_iff.mpr fun h ↦ (h (Or.inr rfl)).elim]
      ring
    · rw [show (2 : ZMod 4) * 3 = 2 by decide, zmodPow_four_two,
        ite_eq_right_iff.mpr fun h ↦ (h03 h).elim, map_neg, map_one]
      ring
  have hφ_poly : φ (phaseGenPoly 4 ℓ) = (1 - Polynomial.X ^ 2) ^ (2 * ℓ) := by
    rw [phaseGenPoly_def, map_pow, map_prod]
    have hprod_eq :
        (∏ t : ZMod 4,
            φ (∑ c : ZMod 4, MvPolynomial.C (zmodPow 4 (c * t)) * MvPolynomial.X c)) =
          (1 - Polynomial.X ^ 2) ^ 2 := by
      simp_rw [hfac]
      rw [huniv4, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      rw [ite_eq_left_iff.mpr fun h ↦ (h (Or.inl rfl)).elim,
        ite_eq_right_iff.mpr fun h ↦ (h01 h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (Or.inr rfl)).elim,
        ite_eq_right_iff.mpr fun h ↦ (h03 h).elim]
      ring
    rw [hprod_eq, ← pow_mul, mul_comm 2 ℓ]
  have hpoly_coeff :
      (1 - Polynomial.X ^ 2 : Polynomial ℂ) ^ (2 * ℓ) =
        ∑ k ∈ Finset.range (2 * ℓ + 1),
          Polynomial.C (((-1 : ℂ) ^ k) * (((2 * ℓ).choose k : ℕ) : ℂ)) *
            Polynomial.X ^ (2 * k) := by
    rw [sub_eq_add_neg, add_comm 1 (-Polynomial.X ^ 2), add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm 2 k]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  have hfa1 : freqComp a 1 = 0 := by
    rw [freqComp_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    rcases ha j with hj | hj <;> rw [hj] <;> decide
  have hfa3 : freqComp a 3 = 0 := by
    rw [freqComp_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    rcases ha j with hj | hj <;> rw [hj] <;> decide
  have hsum_fa : freqComp a 0 + freqComp a 2 = n := by
    have hs := sum_freqComp a
    rw [Fintype.card_fin, huniv4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hfa1, hfa3] at hs
    omega
  have hfa_le : freqComp a 2 ≤ n := by omega
  have hfa0 : freqComp a 0 = n - freqComp a 2 := by omega
  have hcoeff_match :
      (φ (phaseGenPoly 4 ℓ)).coeff (freqComp a 2) =
        (phaseGenPoly 4 ℓ).coeff (compToFinsupp (freqComp a)) := by
    change ((phaseGenPoly 4 ℓ).eval₂ Polynomial.C g₀).coeff (freqComp a 2) = _
    rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
    have hhom := isHomogeneous_phaseGenPoly 4 ℓ
    have hterm : ∀ d ∈ (phaseGenPoly 4 ℓ).support,
        (Polynomial.C ((phaseGenPoly 4 ℓ).coeff d) * ∏ c : ZMod 4, g₀ c ^ d c).coeff
            (freqComp a 2) =
          if d = compToFinsupp (freqComp a) then (phaseGenPoly 4 ℓ).coeff d else 0 := by
      intro d hd
      have hdeg : d 0 + d 1 + d 2 + d 3 = n := by
        have hd_ne : (phaseGenPoly 4 ℓ).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        have hd_deg : Finsupp.weight 1 d = 4 * ℓ := hhom hd_ne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hd_deg
        rw [huniv4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton] at hd_deg
        simp only [smul_eq_mul] at hd_deg
        change d 0 * 1 + (d 1 * 1 + (d 2 * 1 + d 3 * 1)) = 4 * ℓ at hd_deg
        omega
      have hprod_d :
          (∏ c : ZMod 4, g₀ c ^ d c) =
            (0 ^ d 1 : Polynomial ℂ) * (0 ^ d 3 : Polynomial ℂ) * Polynomial.X ^ d 2 := by
        rw [huniv4, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_insert (by decide), Finset.prod_singleton]
        rw [hg0, hg1, hg2, hg3, one_pow, one_mul]
        ring
      rw [hprod_d]
      by_cases hd1 : d 1 = 0
      · by_cases hd3 : d 3 = 0
        · simp only [hd1, hd3, pow_zero, one_mul, Polynomial.coeff_C_mul_X_pow]
          by_cases hd2 : d 2 = freqComp a 2
          · have hd_eq : d = compToFinsupp (freqComp a) := by
              ext c
              rw [compToFinsupp_apply]
              have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
                generalize c = z
                revert z
                decide
              rcases hc with rfl | rfl | rfl | rfl
              · omega
              · exact hd1.trans hfa1.symm
              · exact hd2
              · exact hd3.trans hfa3.symm
            rw [ite_eq_left_iff.mpr fun h ↦ (h hd2.symm).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hd_eq).elim]
          · have hd_ne : d ≠ compToFinsupp (freqComp a) := by
              intro hEq
              have h2 := DFunLike.congr_fun hEq 2
              rw [compToFinsupp_apply] at h2
              exact hd2 h2
            rw [ite_eq_right_iff.mpr fun h ↦ (hd2 h.symm).elim,
              ite_eq_right_iff.mpr fun h ↦ (hd_ne h).elim]
        · have hd_ne : d ≠ compToFinsupp (freqComp a) := by
            intro hEq
            have h3 := DFunLike.congr_fun hEq 3
            rw [compToFinsupp_apply, hfa3] at h3
            exact hd3 h3
          simp only [hd1, pow_zero, zero_pow hd3, zero_mul, mul_zero,
            Polynomial.coeff_zero, hd_ne, ↓reduceIte]
      · have hd_ne : d ≠ compToFinsupp (freqComp a) := by
          intro hEq
          have h1 := DFunLike.congr_fun hEq 1
          rw [compToFinsupp_apply, hfa1] at h1
          exact hd1 h1
        simp only [zero_pow hd1, zero_mul, mul_zero, Polynomial.coeff_zero, hd_ne, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : compToFinsupp (freqComp a) ∈ (phaseGenPoly 4 ℓ).support
    · rw [Finset.sum_eq_single_of_mem _ hmem]
      · simp
      · intro d _ hne
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hne : d ≠ compToFinsupp (freqComp a) := fun h ↦ hmem (h ▸ hd)
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
  have hmult_eq : multinomialCount (freqComp a) = n.choose (freqComp a 2) := by
    rw [multinomialCount_def]
    have huniv_ins :
        (Finset.univ : Finset (ZMod 4)) =
          insert (3 : ZMod 4) (insert (1 : ZMod 4) (insert (2 : ZMod 4) {0})) := by
      decide
    rw [huniv_ins, Nat.multinomial_insert (by decide), Nat.multinomial_insert (by decide),
      Nat.multinomial_insert (by decide), Nat.multinomial_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hfa3, hfa1, hfa0]
    have hsum_ins : freqComp a 2 + (n - freqComp a 2) = n := by omega
    rw [hsum_ins, Nat.choose_zero_right, Nat.choose_zero_right, one_mul, one_mul, mul_one]
  have hcoeff_poly :
      (phaseGenPoly 4 ℓ).coeff (compToFinsupp (freqComp a)) =
        ∑ k ∈ Finset.range (2 * ℓ + 1),
          if freqComp a 2 = 2 * k then
            (-1 : ℂ) ^ k * (((2 * ℓ).choose k : ℕ) : ℂ)
          else 0 := by
    rw [← hcoeff_match, hφ_poly, hpoly_coeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow, eq_comm]
  have heig_formula : ∀ m : ℕ, freqComp a 2 = 2 * m →
      normalizedEigenvalue 4 ℓ n a = (-1 : ℝ) ^ m * quaternaryBinomRatio ℓ m := by
    intro m hm
    have hm_le : m ≤ 2 * ℓ := by omega
    have hm_mem : m ∈ Finset.range (2 * ℓ + 1) := Finset.mem_range.mpr (by omega)
    have hsum_m :
        (phaseGenPoly 4 ℓ).coeff (compToFinsupp (freqComp a)) =
          (-1 : ℂ) ^ m * (((2 * ℓ).choose m : ℕ) : ℂ) := by
      rw [hcoeff_poly, Finset.sum_eq_single_of_mem m hm_mem]
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
      · intro k _ hkm
        have hne : freqComp a 2 ≠ 2 * k := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    have hC := (normalizedEigenvalue_eq_sym_inner_and_coeff (q := 4) (ℓ := ℓ) (n := n)
      (by omega) hℓ hn a).2
    have hch : n.choose (2 * m) = (4 * ℓ).choose (2 * m) := congrArg (·.choose (2 * m)) hn
    rw [hsum_m, hmult_eq, hm, hch] at hC
    have hR : (normalizedEigenvalue 4 ℓ n a : ℂ) =
        (((-1 : ℝ) ^ m * quaternaryBinomRatio ℓ m : ℝ) : ℂ) := by
      rw [hC, quaternaryBinomRatio_def]
      push_cast
      ring
    exact Complex.ofReal_injective hR
  refine ⟨?_, heig_formula, ?_, ?_⟩
  · intro hodd
    have hsum0 : (phaseGenPoly 4 ℓ).coeff (compToFinsupp (freqComp a)) = 0 := by
      rw [hcoeff_poly]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : freqComp a 2 ≠ 2 * k := by
        rcases hodd with ⟨m, hm⟩
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    have hC := (normalizedEigenvalue_eq_sym_inner_and_coeff (q := 4) (ℓ := ℓ) (n := n)
      (by omega) hℓ hn a).2
    rw [hsum0, zero_div] at hC
    exact Complex.ofReal_eq_zero.mp hC
  · rintro (h0 | hn_eq)
    · rw [heig_formula 0 h0]
      simp [quaternaryBinomRatio_def]
    · rw [heig_formula (2 * ℓ) (by omega)]
      have hsq : (-1 : ℝ) ^ (2 * ℓ) = 1 := by
        rw [pow_mul, neg_one_sq, one_pow]
      have hrat : quaternaryBinomRatio ℓ (2 * ℓ) = 1 := by
        rw [quaternaryBinomRatio_def, show 2 * (2 * ℓ) = 4 * ℓ by ring, Nat.choose_self]
        simp
      rw [hsq, hrat, one_mul]
  · intro m hm hm1 hm2
    rw [heig_formula m hm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hn]
    have hle := quaternaryBinomRatio_le_inv_sub_one hℓ hm1 hm2
    have hnonneg : 0 ≤ quaternaryBinomRatio ℓ m := by
      rw [quaternaryBinomRatio_def]
      positivity
    rw [abs_of_nonneg hnonneg]
    push_cast
    exact hle

/-- Explicit interior quaternary binomial ratios at `n = 8` (`ℓ = 2`, `app:prior-regimes`):
`R₁ = 1/7`, `R₂ = 3/35`, and `R₃ = 1/7`, all at most `1 / (8 - 1)`. -/
theorem quaternary_eight_interior_ratios :
    quaternaryBinomRatio 2 1 = 1 / 7 ∧
      quaternaryBinomRatio 2 2 = 3 / 35 ∧
      quaternaryBinomRatio 2 3 = 1 / 7 ∧
      quaternaryBinomRatio 2 1 ≤ 1 / ((8 : ℝ) - 1) ∧
      quaternaryBinomRatio 2 2 ≤ 1 / ((8 : ℝ) - 1) ∧
      quaternaryBinomRatio 2 3 ≤ 1 / ((8 : ℝ) - 1) := by
  have h82 : Nat.choose 8 2 = 28 := by decide
  have h42 : Nat.choose 4 2 = 6 := by decide
  have h84 : Nat.choose 8 4 = 70 := by decide
  have h86 : Nat.choose 8 6 = 28 := by decide
  norm_num [quaternaryBinomRatio_def, h82, h42, h84, h86]

/-- Shifted quaternary attaining frequency vector `(1, -1, 0, ..., 0) + (2, ..., 2)` in
`ZMod 4`, having composition `(0, 1, n - 2, 1)`. -/
def quaternaryAttainmentFreq (n : ℕ) : Fin n → ZMod 4 :=
  fun j ↦ attainmentFreq 4 n j + 2

/-- Definitional expansion of `quaternaryAttainmentFreq`. -/
theorem quaternaryAttainmentFreq_def (n : ℕ) :
    quaternaryAttainmentFreq n = fun j ↦ attainmentFreq 4 n j + 2 :=
  rfl

/-- Evaluation of `quaternaryAttainmentFreq`. -/
@[simp]
theorem quaternaryAttainmentFreq_apply (n : ℕ) (j : Fin n) :
    quaternaryAttainmentFreq n j = attainmentFreq 4 n j + 2 :=
  rfl

/-- Frequency composition of `quaternaryAttainmentFreq n` for `3 ≤ n` is `(0, 1, n - 2, 1)`. -/
theorem freqComp_quaternaryAttainmentFreq {n : ℕ} (hn : 3 ≤ n) :
    freqComp (quaternaryAttainmentFreq n) = ![0, 1, n - 2, 1] := by
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have hj01 : j0 ≠ j1 := fun h ↦ by
    have := congrArg Fin.val h
    simp [j0, j1] at this
  ext c
  fin_cases c
  · change #{j : Fin n | attainmentFreq 4 n j + 2 = 0} = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    simp only [attainmentFreq_apply]
    split_ifs <;> decide
  · change #{j : Fin n | attainmentFreq 4 n j + 2 = 1} = 1
    have hf : Finset.univ.filter (fun j : Fin n ↦ attainmentFreq 4 n j + 2 = 1) = {j1} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun j hj ↦ ?_⟩
      · have hj1_ne0 : (j1 : ℕ) ≠ 0 := Nat.one_ne_zero
        have hj1_eq1 : (j1 : ℕ) = 1 := rfl
        rw [attainmentFreq_apply, ite_eq_right_iff.mpr fun h ↦ (hj1_ne0 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hj1_eq1).elim]
        decide
      · have hj' := (Finset.mem_filter.mp hj).2
        rw [attainmentFreq_apply] at hj'
        split_ifs at hj' with h0 h1
        · exact False.elim ((by decide : (1 : ZMod 4) + 2 ≠ 1) hj')
        · exact Fin.ext h1
        · exact False.elim ((by decide : (0 : ZMod 4) + 2 ≠ 1) hj')
    rw [hf, Finset.card_singleton]
  · change #{j : Fin n | attainmentFreq 4 n j + 2 = 2} = n - 2
    have hf : Finset.univ.filter (fun j : Fin n ↦ attainmentFreq 4 n j + 2 = 2) =
        Finset.univ \ {j0, j1} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or, attainmentFreq_apply]
      simp_rw [eq_true (Finset.mem_univ j), true_and]
      split_ifs with h0 h1
      · refine ⟨fun h ↦ False.elim ((by decide : (1 : ZMod 4) + 2 ≠ 2) h),
          fun ⟨hne0, _⟩ ↦ False.elim (hne0 (Fin.ext h0))⟩
      · refine ⟨fun h ↦ False.elim ((by decide : (-1 : ZMod 4) + 2 ≠ 2) h),
          fun ⟨_, hne1⟩ ↦ False.elim (hne1 (Fin.ext h1))⟩
      · have hne0 : j ≠ j0 := fun h ↦ h0 (congrArg Fin.val h)
        have hne1 : j ≠ j1 := fun h ↦ h1 (congrArg Fin.val h)
        refine ⟨fun _ ↦ ⟨hne0, hne1⟩, fun _ ↦ by decide⟩
    rw [hf, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hj01,
      Finset.card_univ, Fintype.card_fin]
  · change #{j : Fin n | attainmentFreq 4 n j + 2 = 3} = 1
    have hf : Finset.univ.filter (fun j : Fin n ↦ attainmentFreq 4 n j + 2 = 3) = {j0} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun j hj ↦ ?_⟩
      · have hj0_eq0 : (j0 : ℕ) = 0 := rfl
        rw [attainmentFreq_apply, ite_eq_left_iff.mpr fun h ↦ (h hj0_eq0).elim]
        decide
      · have hj' := (Finset.mem_filter.mp hj).2
        rw [attainmentFreq_apply] at hj'
        split_ifs at hj' with h0 h1
        · exact Fin.ext h0
        · exact False.elim ((by decide : (-1 : ZMod 4) + 2 ≠ 3) hj')
        · exact False.elim ((by decide : (0 : ZMod 4) + 2 ≠ 3) hj')
    rw [hf, Finset.card_singleton]

/-- Quaternary attainment (`app:prior-regimes`): for `1 ≤ ℓ`, `Even ℓ`, `n = 4 * ℓ`, any
frequency `a : Fin n → ZMod 4` of composition `(0, 1, n - 2, 1)` attains
`normalizedEigenvalue 4 ℓ n a = -1 / (n - 1)`. -/
theorem normalizedEigenvalue_quaternary_attainment {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓ_even : Even ℓ)
    (hn : n = 4 * ℓ) {a : Fin n → ZMod 4} (ha : freqComp a = ![0, 1, n - 2, 1]) :
    normalizedEigenvalue 4 ℓ n a = -1 / ((n : ℝ) - 1) := by
  have hn3 : 3 ≤ n := by
    rcases hℓ_even with ⟨m, hm⟩
    omega
  have hpar : Even ((4 - 1) * ℓ) := hℓ_even.mul_left 3
  have hcomp : freqComp a = freqComp (quaternaryAttainmentFreq n) :=
    ha.trans (freqComp_quaternaryAttainmentFreq hn3).symm
  rw [normalizedEigenvalue_eq_of_freqComp_eq hcomp, quaternaryAttainmentFreq_def,
    normalizedEigenvalue_add_const_of_even hpar]
  exact (normalizedEigenvalue_attainmentFreq (q := 4) (ℓ := ℓ) (n := n) (by omega) hℓ hn hn3).1

/-- Named `Prop` predicate capturing the quaternary interior spectral estimate (`0 < t₀ + t₂ < n`):
`|ρ(a)| ≤ 1 / (n - 1)` for all quaternary frequencies with `0 < freqComp a 0 + freqComp a 2 < n`.
-/
def QuaternaryInteriorSpectralHypothesis (ℓ n : ℕ) : Prop :=
  ∀ a : Fin n → ZMod 4, 0 < freqComp a 0 + freqComp a 2 → freqComp a 0 + freqComp a 2 < n →
    |normalizedEigenvalue 4 ℓ n a| ≤ 1 / ((n : ℝ) - 1)

/-- Definitional expansion of `QuaternaryInteriorSpectralHypothesis`. -/
theorem quaternaryInteriorSpectralHypothesis_def (ℓ n : ℕ) :
    QuaternaryInteriorSpectralHypothesis ℓ n =
      (∀ a : Fin n → ZMod 4, 0 < freqComp a 0 + freqComp a 2 →
        freqComp a 0 + freqComp a 2 < n →
        |normalizedEigenvalue 4 ℓ n a| ≤ 1 / ((n : ℝ) - 1)) :=
  rfl

/-- Logical characterization of `QuaternaryInteriorSpectralHypothesis`. -/
@[simp, grind =]
theorem quaternaryInteriorSpectralHypothesis_iff (ℓ n : ℕ) :
    QuaternaryInteriorSpectralHypothesis ℓ n ↔
      ∀ a : Fin n → ZMod 4, 0 < freqComp a 0 + freqComp a 2 →
        freqComp a 0 + freqComp a 2 < n →
        |normalizedEigenvalue 4 ℓ n a| ≤ 1 / ((n : ℝ) - 1) :=
  Iff.rfl

/-- Quaternary Appendix C spectral and coding deduction (`app:prior-regimes`): for `1 ≤ ℓ`,
`Even ℓ`, `n = 4 * ℓ`, assuming only the interior spectral bound
`QuaternaryInteriorSpectralHypothesis ℓ n`, the boundary parity cases (`k = 0, n`) and
quaternary attainment deduce `minAdjEigenvalue = -D / (n - 1)`, `lovaszTheta (Gᶜ) = n`, and
`entAssistedChromaticNumber = n`. -/
theorem minAdjEigenvalue_quaternary_of_interior {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓ_even : Even ℓ)
    (hn : n = 4 * ℓ) (hint : QuaternaryInteriorSpectralHypothesis ℓ n) :
    minAdjEigenvalue (balancedHadamardGraph 4 ℓ n) =
        -(balancedDegree 4 ℓ n : ℝ) / ((n : ℝ) - 1) ∧
      (balancedHadamardGraph 4 ℓ n)ᶜ.lovaszTheta = (n : ℝ) ∧
      entAssistedChromaticNumber (balancedHadamardGraph 4 ℓ n) = n := by
  have hpar : Even ((4 - 1) * ℓ) := hℓ_even.mul_left 3
  have hn3 : 3 ≤ n := three_le_of_even_balanced (q := 4) (by omega) hℓ hn hpar
  have hDpos : (0 : ℝ) < (balancedDegree 4 ℓ n : ℝ) := Nat.cast_pos.mpr (balancedDegree_pos hn)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hlow_all : ∀ a : Fin n → ZMod 4,
      -(1 / ((n : ℝ) - 1)) ≤ normalizedEigenvalue 4 ℓ n a := by
    intro a
    have huniv4 : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    have hsum_comp : freqComp a 0 + freqComp a 1 + freqComp a 2 + freqComp a 3 = n := by
      have hs := sum_freqComp a
      rw [Fintype.card_fin, huniv4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton] at hs
      omega
    let k := freqComp a 0 + freqComp a 2
    have hkle : k ≤ n := show freqComp a 0 + freqComp a 2 ≤ n from by omega
    have h02_case : ∀ b : Fin n → ZMod 4, (∀ j, b j = 0 ∨ b j = 2) →
        -(1 / ((n : ℝ) - 1)) ≤ normalizedEigenvalue 4 ℓ n b := by
      intro b hb
      have hspec := normalizedEigenvalue_quaternary_even_parity hℓ hn b hb
      by_cases hodd : Odd (freqComp b 2)
      · rw [hspec.1 hodd]
        linarith [div_nonneg zero_le_one hn1_pos.le]
      · rw [Nat.not_odd_iff_even] at hodd
        rcases hodd with ⟨m, hm⟩
        have hm_eq : freqComp b 2 = 2 * m := by omega
        have hb_le : freqComp b 2 ≤ n := by
          rw [freqComp_apply]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        by_cases hm0 : m = 0
        · have h1 := hspec.2.2.1 (Or.inl (by omega))
          rw [h1]
          linarith [div_nonneg zero_le_one hn1_pos.le]
        · by_cases hm_top : m = 2 * ℓ
          · have h1 := hspec.2.2.1 (Or.inr (by omega))
            rw [h1]
            linarith [div_nonneg zero_le_one hn1_pos.le]
          · have hm_int := hspec.2.2.2 m hm_eq (by omega) (by omega)
            exact (abs_le.mp hm_int).1
    by_cases hk0 : k = 0
    · have hk0' : freqComp a 0 + freqComp a 2 = 0 := hk0
      have ha_odd : ∀ j : Fin n, a j = 1 ∨ a j = 3 := by
        intro j
        have hc0 : freqComp a 0 = 0 := by omega
        have hc2 : freqComp a 2 = 0 := by omega
        have hj0 : a j ≠ 0 := by
          intro h
          have hpos : 0 < freqComp a 0 := by
            rw [freqComp_apply]
            exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
          omega
        have hj2 : a j ≠ 2 := by
          intro h
          have hpos : 0 < freqComp a 2 := by
            rw [freqComp_apply]
            exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
          omega
        have hmem : a j = 0 ∨ a j = 1 ∨ a j = 2 ∨ a j = 3 := by
          generalize a j = z
          revert z
          decide
        rcases hmem with hval | hval | hval | hval
        · exact (hj0 hval).elim
        · exact Or.inl hval
        · exact (hj2 hval).elim
        · exact Or.inr hval
      let b : Fin n → ZMod 4 := fun j ↦ a j + 1
      have hb : ∀ j : Fin n, b j = 0 ∨ b j = 2 := fun j ↦ by
        rcases ha_odd j with h1 | h3
        · exact Or.inr (by change a j + 1 = 2; rw [h1]; decide)
        · exact Or.inl (by change a j + 1 = 0; rw [h3]; decide)
      rw [← normalizedEigenvalue_add_const_of_even hpar a 1]
      exact h02_case b hb
    · by_cases hkn : k = n
      · have hkn' : freqComp a 0 + freqComp a 2 = n := hkn
        have ha02 : ∀ j : Fin n, a j = 0 ∨ a j = 2 := by
          intro j
          have hc1 : freqComp a 1 = 0 := by omega
          have hc3 : freqComp a 3 = 0 := by omega
          have hj1 : a j ≠ 1 := by
            intro h
            have hpos : 0 < freqComp a 1 := by
              rw [freqComp_apply]
              exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
            omega
          have hj3 : a j ≠ 3 := by
            intro h
            have hpos : 0 < freqComp a 3 := by
              rw [freqComp_apply]
              exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
            omega
          have hmem : a j = 0 ∨ a j = 1 ∨ a j = 2 ∨ a j = 3 := by
            generalize a j = z
            revert z
            decide
          rcases hmem with hval | hval | hval | hval
          · exact Or.inl hval
          · exact (hj1 hval).elim
          · exact Or.inr hval
          · exact (hj3 hval).elim
        exact h02_case a ha02
      · exact (abs_le.mp (hint a (by omega) (by omega))).1
  have hτ :
      minAdjEigenvalue (balancedHadamardGraph 4 ℓ n) =
        -(balancedDegree 4 ℓ n : ℝ) / ((n : ℝ) - 1) := by
    rw [minAdjEigenvalue_balancedHadamardGraph_eq_inf' (by omega) hℓ]
    refine le_antisymm ?_ ?_
    · have hatt := normalizedEigenvalue_quaternary_attainment hℓ hℓ_even hn
        (freqComp_quaternaryAttainmentFreq hn3)
      have heig : fourierEigenvalue ℓ (quaternaryAttainmentFreq n) =
          -(balancedDegree 4 ℓ n : ℝ) / ((n : ℝ) - 1) := by
        rw [normalizedEigenvalue_def, div_eq_iff hDpos.ne'] at hatt
        rw [hatt]
        ring
      rw [← heig]
      exact Finset.inf'_le _ (Finset.mem_univ (quaternaryAttainmentFreq n))
    · refine (Finset.le_inf'_iff _ _).mpr fun a _ ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (hlow_all a) hDpos.le
      rw [normalizedEigenvalue_def, mul_div_cancel₀ _ hDpos.ne'] at h1
      linarith [show (balancedDegree 4 ℓ n : ℝ) * -(1 / ((n : ℝ) - 1)) =
        -(balancedDegree 4 ℓ n : ℝ) / ((n : ℝ) - 1) by ring]
  have hcod := entAssistedChromaticNumber_eq_of_minAdjEigenvalue_eq (q := 4) (ℓ := ℓ) (n := n)
    (by omega) hℓ hn hn3 hτ
  exact ⟨hτ, hcod.1, hcod.2⟩

/-- Unconditional verification of `QuaternaryInteriorSpectralHypothesis ℓ n` for `1 ≤ ℓ`,
`Even ℓ`, `n = 4 * ℓ` via `normalizedEigenvalue_abs_le_of_not_isMonochromatic`. -/
theorem quaternaryInteriorSpectralHypothesis_holds {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hℓ_even : Even ℓ)
    (hn : n = 4 * ℓ) :
    QuaternaryInteriorSpectralHypothesis ℓ n := by
  intro a hk0 hkn
  have hpar : Even ((4 - 1) * ℓ) := hℓ_even.mul_left 3
  have hmono : ¬ IsMonochromatic n (freqComp a) := by
    rw [isMonochromatic_freqComp_iff]
    rintro ⟨c, rfl⟩
    have hself : ∀ d : ZMod 4, freqComp (fun _ : Fin n ↦ d) d = n := fun d ↦ by
      rw [freqComp_apply]
      simp
    have hdiff : ∀ x d : ZMod 4, x ≠ d → freqComp (fun _ : Fin n ↦ x) d = 0 := fun x d hxd ↦ by
      rw [freqComp_apply]
      simp [hxd]
    have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
      generalize c = z
      revert z
      decide
    rcases hc with rfl | rfl | rfl | rfl
    · rw [hself 0, hdiff 0 2 (by decide)] at hk0 hkn; omega
    · rw [hdiff 1 0 (by decide), hdiff 1 2 (by decide)] at hk0 hkn; omega
    · rw [hdiff 2 0 (by decide), hself 2] at hk0 hkn; omega
    · rw [hdiff 3 0 (by decide), hdiff 3 2 (by decide)] at hk0 hkn; omega
  exact (normalizedEigenvalue_abs_le_of_not_isMonochromatic (q := 4) (by omega) hℓ hn hpar
    hmono).1

/-- Unconditional quaternary `8 ∣ n` deduction (`app:prior-regimes`): for any positive `n`
divisible by `8`, `minAdjEigenvalue (balancedHadamardGraph 4 (n / 4) n) = -D / (n - 1)`,
`((balancedHadamardGraph 4 (n / 4) n)ᶜ).lovaszTheta = n`, and
`entAssistedChromaticNumber (balancedHadamardGraph 4 (n / 4) n) = n`. -/
theorem minAdjEigenvalue_quaternary_of_eight_dvd {n : ℕ} (hn_pos : 0 < n) (hdvd : 8 ∣ n) :
    minAdjEigenvalue (balancedHadamardGraph 4 (n / 4) n) =
        -(balancedDegree 4 (n / 4) n : ℝ) / ((n : ℝ) - 1) ∧
      (balancedHadamardGraph 4 (n / 4) n)ᶜ.lovaszTheta = (n : ℝ) ∧
      entAssistedChromaticNumber (balancedHadamardGraph 4 (n / 4) n) = n := by
  rcases hdvd with ⟨k, rfl⟩
  have hk_pos : 1 ≤ k := by omega
  have hℓ : 1 ≤ (8 * k) / 4 := by omega
  have hℓ_eq : (8 * k) / 4 = 2 * k := by omega
  have hℓ_even : Even ((8 * k) / 4) := ⟨k, by omega⟩
  have hn : 8 * k = 4 * ((8 * k) / 4) := by omega
  exact minAdjEigenvalue_quaternary_of_interior hℓ hℓ_even hn
    (quaternaryInteriorSpectralHypothesis_holds hℓ hℓ_even hn)

end Papers.arxiv_2609_15757
