module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.Defs

import Papers.arxiv_2610_20135.CPsiParityDivisors
import Papers.arxiv_2610_20135.CPsiParitySetup
import Papers.arxiv_2610_20135.CPsiParityWatson
import Papers.arxiv_2610_20135.MockThetaIdentities
import Papers.arxiv_2610_20135.OpenDiscEval
import Papers.arxiv_2610_20135.SquareClassSets

/-!
# Parity Characterization for $c_\psi(n)$

Formalization of Wang's parity lemma for the Fourier coefficients $c_\psi(n) = [q^n](\psi(q))$
(`\label{thm:d}`, lines 420–425) of `UnimodalcongruenceBL.tex`
(`arXiv:2610.20135`):

* `thm_d`: `Odd (cPsi n).natAbs ↔ ∃ (p k : ℕ) (m : ℤ), p.Prime ∧ ¬ ((p : ℤ) ∣ m) ∧
  24 * (n : ℤ) - 1 = (p : ℤ) ^ (4 * k + 1) * m ^ 2` for every `n ≥ 1`.
* `odd_cPsi_iff_mem_S2Set`: equivalent formulation `Odd (cPsi n).natAbs ↔ 24 * n - 1 ∈ S2Set`
  for every `n ≥ 1`.

## Main declarations

* `thm_d`: Wang's parity characterization of `cPsi n` (`\label{thm:d}`).
* `odd_cPsi_iff_mem_S2Set`: square-class set formulation `Odd (cPsi n).natAbs ↔ 24 * n - 1 ∈ S2Set`.

## Source correspondence

Section 2 (`\label{thm:d}`) and Section 3 (`\label{assistlem1}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).
-/

public section

namespace Papers.arxiv_2610_20135

open PowerSeries
open scoped NumberTheorySymbols

private theorem pentagonalSeries_mul_mockThetaPsi_zmod2 :
    let _ : TopologicalSpace (ZMod 2) := ⊥
    have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    pentagonalSeries (ZMod 2) * mockThetaPsi (ZMod 2) = rhsZ2 :=
  pentagonalSeries_mul_mockThetaPsi_zmod2_of_watson_W2 (watson_W2 ℤ)

private theorem mockThetaPsi_zmod2_eq_divPsiSeriesZ2 :
    let _ : TopologicalSpace (ZMod 2) := ⊥
    have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    mockThetaPsi (ZMod 2) = divPsiSeriesZ2 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  refine (isUnit_pentagonalSeries (ZMod 2)).mul_left_cancel ?_
  rw [pentagonalSeries_mul_mockThetaPsi_zmod2, pentagonalSeries_mul_divPsiSeriesZ2]

private theorem cPsi_modEq_card_divisors {n : ℕ} (hn : 1 ≤ n) :
    cPsi n ≡ (((24 * n - 1).divisors.filter (fun d ↦ d % 3 = 1)).card : ℤ) [ZMOD 2] := by
  let _ : TopologicalSpace ℤ := ⊥
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hcast : ((cPsi n : ℤ) : ZMod 2) = coeff n (mockThetaPsi (ZMod 2)) := by
    rw [cPsi_def]
    change Int.castRingHom (ZMod 2) (coeff n (mockThetaPsi ℤ)) = coeff n (mockThetaPsi (ZMod 2))
    rw [← coeff_map, map_mockThetaPsi]
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_eq_intCast_iff, hcast,
    mockThetaPsi_zmod2_eq_divPsiSeriesZ2, coeff_divPsiSeriesZ2,
    ite_eq_right_iff.mpr (by omega), Int.cast_natCast]

/-! ### Wang's Parity Characterization of `c_ψ(n)` (`\label{thm:d}`) -/

/-- Wang's parity lemma for `c_ψ(n)` (`\label{thm:d}`, lines 420–425): for every `n ≥ 1`,
`c_ψ(n)` is odd if and only if `24n - 1 = p^{4k+1} m^2` for some prime `p`, `k ≥ 0`, and
`m ∈ ℤ` with `p ∤ m`. -/
theorem thm_d {n : ℕ} (hn : 1 ≤ n) :
    Odd (cPsi n).natAbs ↔
      ∃ (p k : ℕ) (m : ℤ), p.Prime ∧ ¬ ((p : ℤ) ∣ m) ∧
        24 * (n : ℤ) - 1 = (p : ℤ) ^ (4 * k + 1) * m ^ 2 := by
  have hN3 : (24 * n - 1) % 3 = 2 := by omega
  have hN8 : (24 * n - 1) % 8 = 7 := by omega
  have hdiv2 := card_divisors_filter_mod_three_eq_one hN3
  have hcongr := cPsi_modEq_card_divisors hn
  rw [Int.natAbs_odd, Int.odd_iff]
  have hmod2 : cPsi n % 2 = (((24 * n - 1).divisors.filter (fun d ↦ d % 3 = 1)).card : ℤ) % 2 :=
    hcongr
  rw [← mem_S2SetEps_one_iff_exists_int_twenty_four_sub_one hn,
    ← card_divisors_modEq_two_iff_mem_S2SetEps_one hN8]
  omega

/-- Equivalent `S_2` formulation of Wang's parity lemma (`24n - 1` is odd, so
`24n - 1 ∉ S_2^{[2]}`). -/
theorem odd_cPsi_iff_mem_S2Set {n : ℕ} (hn : 1 ≤ n) :
    Odd (cPsi n).natAbs ↔ 24 * n - 1 ∈ S2Set := by
  rw [thm_d hn, ← mem_S2SetEps_one_iff_exists_int_twenty_four_sub_one hn,
    mem_S2Set_iff_mem_S2SetEps_one ⟨12 * n - 1, by omega⟩]

end Papers.arxiv_2610_20135
