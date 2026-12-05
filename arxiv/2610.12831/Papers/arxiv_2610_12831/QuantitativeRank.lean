module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Burgin, Anastasios Fragkos, David
   Kruzel, Michael Lacey, Amelia Stokolosa, "Reasonable bounds for Restricted Polynomial
   Progressions in $\mathbb F^n_p$", arXiv:2610.12831, https://arxiv.org/abs/2610.12831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12831.Defs
public import Papers.arxiv_2610_12831.QualitativeRank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Basic
import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.BlanksbyMontgomery
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Quantitative Torsion-Rank Bounds for Restricted Polynomial Progressions

This module formalizes the quantitative proof of Proposition `\ref{prop:uniformTorsionRank}`
from `arXiv:2610.12831` unconditionally under standard Lean axioms, replacing Dimitrov's theorem
with the effective Blanksby--Montgomery Kronecker gap theorem from
`PaperLib.NumberTheory.KroneckerPolynomial.BlanksbyMontgomery`.

## Main declarations

- `minorMatrix_det_zero_norm_le`: Lemma `\ref{lem:smallMinors}` bounding roots of trailing
  $\ell \times \ell$ minors of $A_{\ell,L}$.
- `quantD`, `quantM`, `quantN`, `quantP`, `quantM_growth`, `quantP_growth`: explicit parameters
  $d_\ell$, $M(\ell) = \exp(O(\ell \log \ell))$, $n_\ell$, and
  $P(\ell) = \exp(\exp(O(\ell^2 \log \ell)))$.
- `quantitative_rankDeficiency_implies_unity`, `quantitative_rankDeficiency_kappa`: unconditional
  Lemma `\ref{thm:quantitativeRankDeficiency}` via `BlanksbyMontgomery`.
- `exists_quantitative_bezout_of_rankDeficiency`: quantitative Bézout identity via Hadamard's
  determinant inequality.
- `quantitativeGoodCharacteristics`, `quantitativeExceptionalCharacteristics`:
  Lemmas `\ref{lem:quantitativeGoodCharacteristics}` and
  `\ref{lem:quantitativeExceptionalCharacteristics}`.
- `uniformTorsionRank_quantitative`, `uniformTorsionRank_quantitative_of_le`,
  `exists_uniformTorsionRank_quantitative`: quantitative Proposition
  `\ref{prop:uniformTorsionRank}`.

## Source correspondence

- `final_draft_with_quantitative_bounds.tex`, Section 5.3.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2610_12831

open PaperLib

/-! ### Small-Root Estimate for Trailing Minors (`lem:smallMinors`) -/

section SmallMinors

/-- Elementary factorial inequality $2^\ell \ell! \le (\ell + 1)^\ell$ proved via pairing
$r$ with $\ell + 1 - r$ in $(2^\ell \ell!)^2$. -/
theorem two_pow_mul_factorial_le (ℓ : ℕ) : 2 ^ ℓ * ℓ.factorial ≤ (ℓ + 1) ^ ℓ := by
  have hfac : ℓ.factorial = ∏ i ∈ Finset.range ℓ, (i + 1) := by
    induction ℓ with
    | zero => simp
    | succ n ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih, mul_comm]
  have href : ℓ.factorial = ∏ i ∈ Finset.range ℓ, (ℓ - i) := by
    rw [hfac, ← Finset.prod_range_reflect (fun i ↦ i + 1) ℓ]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i < ℓ := Finset.mem_range.mp hi
    omega
  have hprod_eq :
      (2 ^ ℓ * ℓ.factorial) ^ 2 = ∏ i ∈ Finset.range ℓ, 4 * (i + 1) * (ℓ - i) := by
    calc (2 ^ ℓ * ℓ.factorial) ^ 2
        = (2 ^ ℓ * 2 ^ ℓ) * (ℓ.factorial * ℓ.factorial) := by ring
      _ = (∏ _i ∈ Finset.range ℓ, 4) *
            ((∏ i ∈ Finset.range ℓ, (i + 1)) * (∏ i ∈ Finset.range ℓ, (ℓ - i))) := by
            rw [Finset.prod_const, Finset.card_range, show (4 : ℕ) = 2 * 2 from rfl, mul_pow,
              ← hfac, ← href]
      _ = ∏ i ∈ Finset.range ℓ, 4 * (i + 1) * (ℓ - i) := by
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ ↦ by ring
  have hsq : (2 ^ ℓ * ℓ.factorial) ^ 2 ≤ ((ℓ + 1) ^ ℓ) ^ 2 := by
    rw [hprod_eq, show ((ℓ + 1) ^ ℓ) ^ 2 = ∏ _i ∈ Finset.range ℓ, (ℓ + 1) ^ 2 by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul, mul_comm ℓ 2]]
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have hi_lt : i < ℓ := Finset.mem_range.mp hi
    zify [show i ≤ ℓ by omega]
    nlinarith [sq_nonneg ((i : ℤ) + 1 - ((ℓ : ℤ) - i))]
  exact le_of_pow_le_pow_left₀ (by omega : 2 ≠ 0) (Nat.zero_le _) hsq

/-- **Lemma (`lem:smallMinors`)**: If $\ell \ge 1$, $L \ge \ell + 1$, and $\alpha \in \mathbb{C}$
annihilates the trailing $\ell \times \ell$ minor of $A_{\ell,L}$ on rows
$L - \ell + 1, \dots, L$, then
$\|\alpha\| \le \exp\bigl(\frac{\ell \log(\ell + 1)}{L - \ell}\bigr)$. -/
theorem minorMatrix_det_zero_norm_le {ℓ L : ℕ} (hℓ : 1 ≤ ℓ) (hL : ℓ + 1 ≤ L)
    {α : ℂ} (hdet : (minorMatrix ℓ (fun r : Fin ℓ ↦ L - ℓ + r.1 + 1) α).det = 0) :
    ‖α‖ ≤ Real.exp ((ℓ : ℝ) * Real.log (ℓ + 1) / ((L : ℝ) - ℓ)) := by
  have hL_sub_pos : (0 : ℝ) < (L : ℝ) - ℓ := by
    have : (ℓ : ℝ) + 1 ≤ L := by exact_mod_cast hL
    linarith
  have hlog_nonneg : 0 ≤ (ℓ : ℝ) * Real.log (ℓ + 1) / ((L : ℝ) - ℓ) := by
    have hℓ1 : (1 : ℝ) ≤ ℓ + 1 := by exact_mod_cast (by omega : 1 ≤ ℓ + 1)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hℓ1)) hL_sub_pos.le
  by_cases hα1 : ‖α‖ ≤ 1
  · exact hα1.trans (Real.one_le_exp hlog_nonneg)
  · push Not at hα1
    have hα_pos : 0 < ‖α‖ := zero_lt_one.trans hα1
    let y : Fin ℓ → ℕ := fun r ↦ L - ℓ + r.1 + 1
    have hy0 : 2 ≤ y ⟨0, hℓ⟩ := by dsimp [y]; omega
    have hy_mono : StrictMono y := fun a b hab ↦ by dsimp [y]; omega
    let d : ℕ := ∑ r : Fin ℓ, (y r) ^ (r.1 + 1)
    let R : ℤ[X] := minorPoly ℓ y - Polynomial.X ^ d
    have htail := minorPoly_tail_bound hℓ hy0 hy_mono (Finset.range (R.natDegree + 1))
    have hR_deg : R.natDegree ≤ d - y ⟨0, hℓ⟩ := htail.1
    have hR_sum : ∑ k ∈ Finset.range (R.natDegree + 1), |R.coeff k| ≤
        (2 : ℤ) ^ ℓ * ℓ.factorial - 1 := htail.2
    have hmin_zero : (minorPoly ℓ y).eval₂ (Int.castRingHom ℂ) α = 0 := by
      rw [minorPoly_eval₂]; exact hdet
    have hsplit : α ^ d = - R.eval₂ (Int.castRingHom ℂ) α := by
      have hsub : (minorPoly ℓ y).eval₂ (Int.castRingHom ℂ) α =
          α ^ d + R.eval₂ (Int.castRingHom ℂ) α := by
        rw [show minorPoly ℓ y = Polynomial.X ^ d + R by dsimp [R]; ring,
          Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rw [hmin_zero] at hsub
      exact eq_neg_of_add_eq_zero_left hsub.symm
    have hy0_le_d : y ⟨0, hℓ⟩ ≤ d :=
      (show y ⟨0, hℓ⟩ ≤ (y ⟨0, hℓ⟩) ^ ((⟨0, hℓ⟩ : Fin ℓ).1 + 1) by simp).trans
        (Finset.single_le_sum (f := fun r : Fin ℓ ↦ (y r) ^ (r.1 + 1))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hℓ⟩ : Fin ℓ)))
    have hL_sub_le_d : L - ℓ ≤ d := (show L - ℓ ≤ y ⟨0, hℓ⟩ by dsimp [y]; omega).trans hy0_le_d
    have hR_deg_le : R.natDegree ≤ d - (L - ℓ) := hR_deg.trans (by dsimp [y]; omega)
    have hnorm_pow : ‖α‖ ^ d ≤ ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) * ‖α‖ ^ (d - (L - ℓ)) := by
      calc ‖α‖ ^ d = ‖α ^ d‖ := (norm_pow α d).symm
        _ = ‖R.eval₂ (Int.castRingHom ℂ) α‖ := by rw [hsplit, norm_neg]
        _ = ‖∑ k ∈ Finset.range (R.natDegree + 1), (R.coeff k : ℂ) * α ^ k‖ := by
              rw [Polynomial.eval₂_eq_sum_range]; rfl
        _ ≤ ∑ k ∈ Finset.range (R.natDegree + 1), ‖(R.coeff k : ℂ) * α ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range (R.natDegree + 1), |(R.coeff k : ℝ)| * ‖α‖ ^ k :=
              Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_pow, Complex.norm_intCast]
        _ ≤ ∑ k ∈ Finset.range (R.natDegree + 1), |(R.coeff k : ℝ)| * ‖α‖ ^ (d - (L - ℓ)) := by
              refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact pow_le_pow_right₀ hα1.le
                ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR_deg_le)
        _ = (∑ k ∈ Finset.range (R.natDegree + 1), |(R.coeff k : ℝ)|) * ‖α‖ ^ (d - (L - ℓ)) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) * ‖α‖ ^ (d - (L - ℓ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hα_pos.le _)
              have hcast : (∑ k ∈ Finset.range (R.natDegree + 1), |(R.coeff k : ℝ)|) ≤
                  (2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ) - 1 := by exact_mod_cast hR_sum
              linarith
    have hpow_fac : ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) ≤ ((ℓ : ℝ) + 1) ^ ℓ := by
      exact_mod_cast two_pow_mul_factorial_le ℓ
    have hpow_le : ‖α‖ ^ (L - ℓ) ≤ ((ℓ : ℝ) + 1) ^ ℓ := by
      have hmul : ‖α‖ ^ (L - ℓ) * ‖α‖ ^ (d - (L - ℓ)) ≤
          ((ℓ : ℝ) + 1) ^ ℓ * ‖α‖ ^ (d - (L - ℓ)) := by
        calc ‖α‖ ^ (L - ℓ) * ‖α‖ ^ (d - (L - ℓ))
            = ‖α‖ ^ d := by rw [← pow_add, Nat.add_sub_cancel' hL_sub_le_d]
          _ ≤ ((2 : ℝ) ^ ℓ * (ℓ.factorial : ℝ)) * ‖α‖ ^ (d - (L - ℓ)) := hnorm_pow
          _ ≤ ((ℓ : ℝ) + 1) ^ ℓ * ‖α‖ ^ (d - (L - ℓ)) :=
              mul_le_mul_of_nonneg_right hpow_fac (pow_nonneg hα_pos.le _)
      exact le_of_mul_le_mul_right hmul (pow_pos hα_pos _)
    have hlog_le : ((L : ℝ) - ℓ) * Real.log ‖α‖ ≤ (ℓ : ℝ) * Real.log ((ℓ : ℝ) + 1) := by
      have h1 := Real.log_le_log (pow_pos hα_pos _) hpow_le
      rwa [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : ℓ ≤ L)] at h1
    have hlog_div : Real.log ‖α‖ ≤ (ℓ : ℝ) * Real.log (ℓ + 1) / ((L : ℝ) - ℓ) :=
      (le_div_iff₀ hL_sub_pos).mpr (by simpa [mul_comm] using hlog_le)
    calc ‖α‖ = Real.exp (Real.log ‖α‖) := (Real.exp_log hα_pos).symm
      _ ≤ Real.exp ((ℓ : ℝ) * Real.log (ℓ + 1) / ((L : ℝ) - ℓ)) := Real.exp_le_exp.mpr hlog_div

end SmallMinors

/-! ### Explicit Quantitative Parameters and Asymptotic Growth Bounds -/

section Parameters

/-- Degree of the leading $\ell \times \ell$ minor on rows $2, 3, \dots, \ell + 1$:
$d_\ell = \sum_{r=1}^\ell (r + 1)^r$. -/
def quantD (ℓ : ℕ) : ℕ :=
  ∑ r : Fin ℓ, (r.1 + 2) ^ (r.1 + 1)

/-- Unfolding formula for `quantD`. -/
lemma quantD_def (ℓ : ℕ) : quantD ℓ = ∑ r : Fin ℓ, (r.1 + 2) ^ (r.1 + 1) := by
  simp [quantD]

/-- Explicit cutoff $M(\ell) = \exp(O(\ell \log \ell))$: $M(\ell) = 2$ for $\ell \le 1$, and
$M(\ell) = \ell^{20 \ell}$ for $\ell \ge 2$. -/
def quantM (ℓ : ℕ) : ℕ :=
  if ℓ ≤ 1 then 2 else ℓ ^ (20 * ℓ)

/-- Unfolding formula for `quantM`. -/
lemma quantM_def (ℓ : ℕ) : quantM ℓ = if ℓ ≤ 1 then 2 else ℓ ^ (20 * ℓ) := by
  simp [quantM]

/-- Explicit degree upper bound $n_\ell(M) = \sum_{r=1}^\ell (M - \ell + r)^r$ for the minors of
$A_{\ell,M}$. -/
def quantN (ℓ M : ℕ) : ℕ :=
  ∑ r : Fin ℓ, (M - ℓ + r.1 + 1) ^ (r.1 + 1)

/-- Unfolding formula for `quantN`. -/
lemma quantN_def (ℓ M : ℕ) : quantN ℓ M = ∑ r : Fin ℓ, (M - ℓ + r.1 + 1) ^ (r.1 + 1) := by
  simp [quantN]

/-- Explicit prime threshold $P(\ell) = \exp(\exp(O(\ell^2 \log \ell)))$: $P(\ell) = 2$ for
$\ell \le 1$, and $P(\ell) = (2^\ell \ell!)^{d_\ell (n_\ell(M(\ell)) + d_\ell)}$
for $\ell \ge 2$. -/
def quantP (ℓ : ℕ) : ℕ :=
  if ℓ ≤ 1 then 2 else (2 ^ ℓ * ℓ.factorial) ^ (quantD ℓ * (quantN ℓ (quantM ℓ) + quantD ℓ))

/-- Unfolding formula for `quantP`. -/
lemma quantP_def (ℓ : ℕ) :
    quantP ℓ =
      if ℓ ≤ 1 then 2
      else (2 ^ ℓ * ℓ.factorial) ^ (quantD ℓ * (quantN ℓ (quantM ℓ) + quantD ℓ)) := by
  simp [quantP]

/-- At $\ell = 1$, `quantM 1 = 2`. -/
lemma quantM_one : quantM 1 = 2 := by simp [quantM_def]

/-- For $\ell \ge 2$, `quantM ℓ = ℓ ^ (20 * ℓ)`. -/
lemma quantM_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : quantM ℓ = ℓ ^ (20 * ℓ) := by
  rw [quantM_def, ite_eq_right_iff]
  intro h; omega

/-- At $\ell = 1$, `quantP 1 = 2`. -/
lemma quantP_one : quantP 1 = 2 := by simp [quantP_def]

/-- For $\ell \ge 2$, `quantP ℓ = (2 ^ ℓ * ℓ!) ^ (quantD ℓ * (quantN ℓ (quantM ℓ) + quantD ℓ))`.
-/
lemma quantP_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    quantP ℓ = (2 ^ ℓ * ℓ.factorial) ^ (quantD ℓ * (quantN ℓ (quantM ℓ) + quantD ℓ)) := by
  rw [quantP_def, ite_eq_right_iff]
  intro h; omega

/-- Lower bound $(\ell + 1)^\ell \le d_\ell$ for $\ell \ge 1$. -/
lemma pow_le_quantD {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (ℓ + 1) ^ ℓ ≤ quantD ℓ := by
  rw [quantD_def]
  let last : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hlast : (ℓ + 1) ^ ℓ = (last.1 + 2) ^ (last.1 + 1) := by
    have h1 : last.1 + 2 = ℓ + 1 := by dsimp [last]; omega
    have h2 : last.1 + 1 = ℓ := by dsimp [last]; omega
    rw [h1, h2]
  rw [hlast]
  exact Finset.single_le_sum (f := fun r : Fin ℓ ↦ (r.1 + 2) ^ (r.1 + 1))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ last)

/-- Positivity $0 < d_\ell$ for $\ell \ge 1$. -/
lemma quantD_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 0 < quantD ℓ :=
  (pow_pos (by omega : 0 < ℓ + 1) ℓ).trans_le (pow_le_quantD hℓ)

/-- Upper bound $d_\ell \le 2 (\ell + 1)^\ell$ for $\ell \ge 1$. -/
lemma quantD_le_two_mul_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : quantD ℓ ≤ 2 * (ℓ + 1) ^ ℓ := by
  rw [quantD_def]
  have hle_sum : ∑ r : Fin ℓ, (r.1 + 2) ^ (r.1 + 1) ≤ ∑ r : Fin ℓ, (ℓ + 1) ^ (r.1 + 1) :=
    Finset.sum_le_sum fun r _ ↦ Nat.pow_le_pow_left (by omega) _
  let S : ℕ := ∑ r ∈ Finset.range ℓ, (ℓ + 1) ^ (r + 1)
  have hS_eq : (∑ r : Fin ℓ, (ℓ + 1) ^ (r.1 + 1)) = S :=
    Fin.sum_univ_eq_sum_range (fun r ↦ (ℓ + 1) ^ (r + 1)) ℓ
  have hS_tel : (ℓ + 1) * S = ∑ r ∈ Finset.range ℓ, (ℓ + 1) ^ (r + 2) := by
    dsimp [S]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ (pow_succ' _ _).symm
  have hS_shift :
      (∑ r ∈ Finset.range ℓ, (ℓ + 1) ^ (r + 2)) + (ℓ + 1) = S + (ℓ + 1) ^ (ℓ + 1) := by
    have h1 : (∑ r ∈ Finset.range ℓ, (ℓ + 1) ^ (r + 2)) + (ℓ + 1) =
        ∑ r ∈ Finset.range (ℓ + 1), (ℓ + 1) ^ (r + 1) := by
      rw [Finset.sum_range_succ' (fun r ↦ (ℓ + 1) ^ (r + 1)) ℓ]; simp
    have h2 : ∑ r ∈ Finset.range (ℓ + 1), (ℓ + 1) ^ (r + 1) = S + (ℓ + 1) ^ (ℓ + 1) :=
      Finset.sum_range_succ _ _
    linarith
  have hmul : ℓ * S + (ℓ + 1) = (ℓ + 1) ^ (ℓ + 1) := by
    have hadd : (ℓ + 1) * S = ℓ * S + S := by ring
    linarith
  have hle_mul : ℓ * S ≤ ℓ * (2 * (ℓ + 1) ^ ℓ) := by
    calc ℓ * S ≤ (ℓ + 1) ^ (ℓ + 1) := by omega
      _ = (ℓ + 1) * (ℓ + 1) ^ ℓ := pow_succ' _ _
      _ ≤ (2 * ℓ) * (ℓ + 1) ^ ℓ := Nat.mul_le_mul_right _ (by omega)
      _ = ℓ * (2 * (ℓ + 1) ^ ℓ) := by ring
  exact hle_sum.trans (hS_eq ▸ Nat.le_of_mul_le_mul_left hle_mul hℓ)

/-- For $\ell \ge 1$, $\ell + 1 \le M(\ell)$. -/
lemma add_one_le_quantM {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ℓ + 1 ≤ quantM ℓ := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · simp [quantM_one]
  · rw [quantM_of_two_le hℓ2]
    exact (show ℓ + 1 ≤ ℓ ^ 2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- For every $\ell$, $2 \le M(\ell)$. -/
lemma two_le_quantM (ℓ : ℕ) : 2 ≤ quantM ℓ := by
  by_cases h : ℓ ≤ 1
  · rw [quantM_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  · exact (show 2 ≤ ℓ + 1 by omega).trans (add_one_le_quantM (by omega))

/-- For $\ell \ge 2$, $\exp(20 \ell \log \ell) = M(\ell)$. -/
lemma exp_twenty_mul_log_eq_quantM {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Real.exp (20 * (ℓ : ℝ) * Real.log ℓ) = (quantM ℓ : ℝ) := by
  rw [quantM_of_two_le hℓ]
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have harg : 20 * (ℓ : ℝ) * Real.log ℓ = ((20 * ℓ : ℕ) : ℝ) * Real.log ℓ := by push_cast; ring
  rw [harg, ← Real.log_pow, Real.exp_log (pow_pos hℓ_pos _)]
  push_cast
  rfl

/-- Degree of the base minor `minorPoly ℓ (fun r ↦ r.1 + 2)` equals `quantD ℓ`. -/
lemma minorPoly_base_natDegree (ℓ : ℕ) :
    (minorPoly ℓ (fun r : Fin ℓ ↦ r.1 + 2)).natDegree = quantD ℓ := by
  rw [minorPoly_natDegree (fun r ↦ by omega)
      (fun _ _ h ↦ by simpa using Nat.add_lt_add_right h 2), quantD_def]

/-- Comparison $d_\ell \le n_\ell(M)$ whenever $\ell + 1 \le M$. -/
lemma quantD_le_quantN {ℓ M : ℕ} (hM : ℓ + 1 ≤ M) : quantD ℓ ≤ quantN ℓ M := by
  rw [quantD_def, quantN_def]
  exact Finset.sum_le_sum fun r _ ↦ Nat.pow_le_pow_left (by omega) _

/-- Upper bound $n_\ell(M) \le \ell M^\ell$ whenever $\ell \le M$. -/
lemma quantN_le_mul_pow {ℓ M : ℕ} (hℓM : ℓ ≤ M) : quantN ℓ M ≤ ℓ * M ^ ℓ := by
  rw [quantN_def]
  calc ∑ r : Fin ℓ, (M - ℓ + r.1 + 1) ^ (r.1 + 1)
      ≤ ∑ _r : Fin ℓ, M ^ ℓ := Finset.sum_le_sum fun r _ ↦ by
          have hr1 : M - ℓ + r.1 + 1 ≤ M := by omega
          have hr2 : r.1 + 1 ≤ ℓ := r.isLt
          exact (Nat.pow_le_pow_left hr1 _).trans (Nat.pow_le_pow_right (by omega) hr2)
    _ = ℓ * M ^ ℓ := by simp

/-- Every minor `minorPoly ℓ y` with $2 \le y_0 < \dots < y_{\ell-1} \le M$ has degree at most
`quantN ℓ M`. -/
lemma minorPoly_natDegree_le_quantN {ℓ M : ℕ} {y : Fin ℓ → ℕ}
    (hy2 : ∀ r : Fin ℓ, 2 ≤ y r) (hyM : ∀ r : Fin ℓ, y r ≤ M) (hy_mono : StrictMono y) :
    (minorPoly ℓ y).natDegree ≤ quantN ℓ M := by
  rw [minorPoly_natDegree hy2 hy_mono, quantN_def]
  refine Finset.sum_le_sum fun r _ ↦ Nat.pow_le_pow_left ?_ _
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact Fin.elim0 r
  · have hstep : ∀ k : ℕ, ∀ i j : Fin ℓ, i.1 + k = j.1 → y i + k ≤ y j := by
      intro k
      induction k with
      | zero =>
        intro i j hij
        obtain rfl : i = j := Fin.ext (by omega)
        exact le_rfl
      | succ k ih =>
        intro i j hij
        let m : Fin ℓ := ⟨i.1 + k, by omega⟩
        have h1 : y i + k ≤ y m := ih i m rfl
        have h2 : y m < y j := hy_mono (Fin.mk_lt_mk.mpr (by omega))
        omega
    have hlast := hstep (ℓ - 1 - r.1) r ⟨ℓ - 1, by omega⟩ (by dsimp; omega)
    have hle_M := hyM ⟨ℓ - 1, by omega⟩
    omega

/-- Explicit growth bound $M(\ell) \le \exp(c_1 \ell \log \ell)$ for $\ell \ge 2$. -/
theorem quantM_growth :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ℓ : ℕ, 2 ≤ ℓ → (quantM ℓ : ℝ) ≤ Real.exp (c₁ * (ℓ : ℝ) * Real.log ℓ) :=
  ⟨20, by norm_num, fun ℓ hℓ ↦ (exp_twenty_mul_log_eq_quantM hℓ).ge⟩

/-- For $\ell \ge 2$, $d_\ell + 1 \le P(\ell)$. -/
lemma quantD_add_one_le_quantP {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : quantD ℓ + 1 ≤ quantP ℓ := by
  rw [quantP_of_two_le hℓ]
  have hd_pos : 1 ≤ quantD ℓ := quantD_pos (by omega)
  have hdn_pos : 1 ≤ quantN ℓ (quantM ℓ) + quantD ℓ := by omega
  have hbase : 2 ≤ 2 ^ ℓ * ℓ.factorial := by
    have h1 : 2 ≤ 2 ^ ℓ := (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) hℓ)
    have h2 : 1 ≤ ℓ.factorial := Nat.factorial_pos ℓ
    nlinarith
  calc quantD ℓ + 1 ≤ 2 ^ quantD ℓ := Nat.lt_two_pow_self
    _ ≤ 2 ^ (quantD ℓ * (quantN ℓ (quantM ℓ) + quantD ℓ)) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ hdn_pos)
    _ ≤ (2 ^ ℓ * ℓ.factorial) ^ (quantD ℓ * (quantN ℓ (quantM ℓ) + quantD ℓ)) :=
        Nat.pow_le_pow_left hbase _

/-- Explicit double-exponential growth bound $P(\ell) \le \exp(\exp(c_2 \ell^2 \log \ell))$ for
$\ell \ge 2$. -/
theorem quantP_growth :
    ∃ c₂ : ℝ, 0 < c₂ ∧
      ∀ ℓ : ℕ, 2 ≤ ℓ →
        (quantP ℓ : ℝ) ≤ Real.exp (Real.exp (c₂ * (ℓ : ℝ) ^ 2 * Real.log ℓ)) := by
  refine ⟨23, by norm_num, fun ℓ hℓ ↦ ?_⟩
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
  have hℓ1 : ℓ + 1 ≤ ℓ ^ 2 := by nlinarith
  have hM_le : ℓ + 1 ≤ quantM ℓ := add_one_le_quantM (by omega)
  have hbase_le : 2 ^ ℓ * ℓ.factorial ≤ ℓ ^ (2 * ℓ) := by
    calc 2 ^ ℓ * ℓ.factorial ≤ (ℓ + 1) ^ ℓ := two_pow_mul_factorial_le ℓ
      _ ≤ (ℓ ^ 2) ^ ℓ := Nat.pow_le_pow_left hℓ1 ℓ
      _ = ℓ ^ (2 * ℓ) := by rw [← pow_mul]
  have hd_le : quantD ℓ ≤ ℓ ^ (2 * ℓ + 1) := by
    calc quantD ℓ ≤ 2 * (ℓ + 1) ^ ℓ := quantD_le_two_mul_pow (by omega)
      _ ≤ ℓ * (ℓ ^ 2) ^ ℓ := Nat.mul_le_mul hℓ (Nat.pow_le_pow_left hℓ1 ℓ)
      _ = ℓ ^ (2 * ℓ + 1) := by rw [← pow_mul, mul_comm, ← pow_succ]
  have hn_le : quantN ℓ (quantM ℓ) ≤ ℓ ^ (20 * ℓ ^ 2 + 1) := by
    calc quantN ℓ (quantM ℓ) ≤ ℓ * (quantM ℓ) ^ ℓ :=
          quantN_le_mul_pow ((by omega : ℓ ≤ ℓ + 1).trans hM_le)
      _ = ℓ * (ℓ ^ (20 * ℓ)) ^ ℓ := by rw [quantM_of_two_le hℓ]
      _ = ℓ ^ (20 * ℓ ^ 2 + 1) := by
          rw [← pow_mul, show 20 * ℓ * ℓ = 20 * ℓ ^ 2 by ring, mul_comm, ← pow_succ]
  have hdn_le : quantN ℓ (quantM ℓ) + quantD ℓ ≤ ℓ ^ (20 * ℓ ^ 2 + 2) := by
    have hd_le_n := quantD_le_quantN hM_le
    calc quantN ℓ (quantM ℓ) + quantD ℓ ≤ 2 * quantN ℓ (quantM ℓ) := by omega
      _ ≤ ℓ * ℓ ^ (20 * ℓ ^ 2 + 1) := Nat.mul_le_mul hℓ hn_le
      _ = ℓ ^ (20 * ℓ ^ 2 + 2) := by rw [mul_comm, ← pow_succ]
  have hexp_le : quantD ℓ * (quantN ℓ (quantM ℓ) + quantD ℓ) ≤ ℓ ^ (20 * ℓ ^ 2 + 2 * ℓ + 3) := by
    calc quantD ℓ * (quantN ℓ (quantM ℓ) + quantD ℓ)
        ≤ ℓ ^ (2 * ℓ + 1) * ℓ ^ (20 * ℓ ^ 2 + 2) := Nat.mul_le_mul hd_le hdn_le
      _ = ℓ ^ (20 * ℓ ^ 2 + 2 * ℓ + 3) := by rw [← pow_add]; congr 1; omega
  have hP_pos : (0 : ℝ) < (quantP ℓ : ℝ) := by rw [quantP_of_two_le hℓ]; positivity
  have hlog_ℓ : Real.log (ℓ : ℝ) ≤ (ℓ : ℝ) := by
    have := Real.log_le_sub_one_of_pos hℓ_pos; linarith
  have hlog_ℓ_nonneg : 0 ≤ Real.log (ℓ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ))
  have hpow_deg : 20 * ℓ ^ 2 + 2 * ℓ + 6 ≤ 23 * ℓ ^ 2 := by nlinarith
  have hlog_P : Real.log (quantP ℓ : ℝ) ≤ (ℓ : ℝ) ^ (23 * ℓ ^ 2) := by
    rw [quantP_of_two_le hℓ, Nat.cast_pow, Real.log_pow]
    have hlog_base : Real.log ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ 3 := by
      have hpos_b : (0 : ℝ) < ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) := by positivity
      have hle_b : ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ (2 * ℓ) := by
        exact_mod_cast hbase_le
      have hlog1 := Real.log_le_log hpos_b hle_b
      rw [Real.log_pow] at hlog1
      have h2ℓ_le : ((2 * ℓ : ℕ) : ℝ) * Real.log ℓ ≤ 2 * (ℓ : ℝ) ^ 2 := by push_cast; nlinarith
      have h2_le_ℓ : (2 : ℝ) * (ℓ : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 3 := by
        have hℓr : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
        nlinarith [sq_nonneg (ℓ : ℝ)]
      exact hlog1.trans (h2ℓ_le.trans h2_le_ℓ)
    have hexp_real : ((quantD ℓ * (quantN ℓ (quantM ℓ) + quantD ℓ) : ℕ) : ℝ) ≤
        (ℓ : ℝ) ^ (20 * ℓ ^ 2 + 2 * ℓ + 3) := by exact_mod_cast hexp_le
    calc ((quantD ℓ * (quantN ℓ (quantM ℓ) + quantD ℓ) : ℕ) : ℝ) *
          Real.log ((2 ^ ℓ * ℓ.factorial : ℕ) : ℝ)
        ≤ (ℓ : ℝ) ^ (20 * ℓ ^ 2 + 2 * ℓ + 3) * (ℓ : ℝ) ^ 3 := by gcongr
      _ = (ℓ : ℝ) ^ (20 * ℓ ^ 2 + 2 * ℓ + 6) := by rw [← pow_add]
      _ ≤ (ℓ : ℝ) ^ (23 * ℓ ^ 2) :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ ℓ)) hpow_deg
  have hℓ_exp : (ℓ : ℝ) ^ (23 * ℓ ^ 2) = Real.exp (23 * (ℓ : ℝ) ^ 2 * Real.log ℓ) := by
    have harg : 23 * (ℓ : ℝ) ^ 2 * Real.log ℓ = ((23 * ℓ ^ 2 : ℕ) : ℝ) * Real.log ℓ := by
      push_cast; ring
    rw [harg, ← Real.log_pow, Real.exp_log (pow_pos hℓ_pos _)]
  calc (quantP ℓ : ℝ) = Real.exp (Real.log (quantP ℓ : ℝ)) := (Real.exp_log hP_pos).symm
    _ ≤ Real.exp ((ℓ : ℝ) ^ (23 * ℓ ^ 2)) := Real.exp_le_exp.mpr hlog_P
    _ = Real.exp (Real.exp (23 * (ℓ : ℝ) ^ 2 * Real.log ℓ)) := by rw [hℓ_exp]

end Parameters

/-! ### Unconditional Quantitative Rank Deficiency via Blanksby--Montgomery -/

section QuantitativeRankDeficiency

private lemma eval₂_intCast_eq_aeval {R : Type*} [CommRing R] (P : ℤ[X]) (z : R) :
    P.eval₂ (Int.castRingHom R) z = P.aeval z := by
  rw [Polynomial.aeval_def]
  congr 1

private lemma exp_smallMinors_lt_blanksbyMontgomeryConst {ℓ M : ℕ} (hℓ : 2 ≤ ℓ)
    (hM : quantM ℓ ≤ M) :
    Real.exp ((ℓ : ℝ) * Real.log (ℓ + 1) / ((M : ℝ) - ℓ)) <
      Polynomial.blanksbyMontgomeryConst (quantD ℓ) := by
  let d : ℕ := quantD ℓ
  have hd_ge9 : 9 ≤ d := by
    have h1 : 9 ≤ (ℓ + 1) ^ ℓ := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ (ℓ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (ℓ + 1) ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ
    exact h1.trans (pow_le_quantD (by omega))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hlog6d_gt1 : 1 < Real.log (6 * (d : ℝ)) := by
    have hexp : Real.exp 1 < 6 * (d : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h54 : (54 : ℝ) ≤ 6 * (d : ℝ) := by
        have : (9 : ℝ) ≤ d := by exact_mod_cast hd_ge9
        linarith
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  let den : ℝ := 30 * (d : ℝ) ^ 2 * Real.log (6 * (d : ℝ))
  have hden_gt1 : 1 < den := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    dsimp [den]
    nlinarith
  let t : ℝ := 1 / den
  have ht_pos : 0 < t := one_div_pos.mpr (zero_lt_one.trans hden_gt1)
  have ht_lt1 : t < 1 := (div_lt_one (zero_lt_one.trans hden_gt1)).mpr hden_gt1
  have hlog_inv : Real.log ((1 + t)⁻¹) ≤ (1 + t)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
  have hlog_t : t / (1 + t) ≤ Real.log (1 + t) := by
    rw [Real.log_inv] at hlog_inv
    have h1 : - (t / (1 + t)) = (1 + t)⁻¹ - 1 := by
      field_simp
      ring
    linarith
  have ht_half_lt : t / 2 < Real.log (1 + t) := by
    have hlt : t / 2 < t / (1 + t) :=
      div_lt_div_of_pos_left ht_pos (by linarith) (by linarith)
    exact hlt.trans_le hlog_t
  have hbm_eq : Polynomial.blanksbyMontgomeryConst d = 1 + t := by
    rw [Polynomial.blanksbyMontgomeryConst_def]
  have hlog_bm : 1 / (2 * den) < Real.log (Polynomial.blanksbyMontgomeryConst d) := by
    rw [hbm_eq]
    simpa [t, div_eq_mul_inv, mul_comm, mul_assoc] using ht_half_lt
  have hℓr : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ1 : ℓ + 1 ≤ ℓ ^ 2 := by nlinarith
  have hd_le : d ≤ ℓ ^ (2 * ℓ + 1) := by
    calc d ≤ 2 * (ℓ + 1) ^ ℓ := quantD_le_two_mul_pow (by omega)
      _ ≤ ℓ * (ℓ ^ 2) ^ ℓ := Nat.mul_le_mul hℓ (Nat.pow_le_pow_left hℓ1 ℓ)
      _ = ℓ ^ (2 * ℓ + 1) := by rw [← pow_mul, mul_comm, ← pow_succ]
  have h360_le : 360 ≤ ℓ ^ 9 := by
    have : 360 ≤ 2 ^ 9 := by norm_num
    exact this.trans (Nat.pow_le_pow_left hℓ 9)
  have hpoly_le_M : 360 * ℓ ^ 2 * d ^ 3 + ℓ ≤ M := by
    have hexp_add : 9 + 2 + (2 * ℓ + 1) * 3 = 6 * ℓ + 14 := by ring
    have hpow1 : 360 * ℓ ^ 2 * d ^ 3 ≤ ℓ ^ (6 * ℓ + 14) := by
      calc 360 * ℓ ^ 2 * d ^ 3
          ≤ ℓ ^ 9 * ℓ ^ 2 * (ℓ ^ (2 * ℓ + 1)) ^ 3 :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ h360_le) (Nat.pow_le_pow_left hd_le 3)
        _ = ℓ ^ (9 + 2 + (2 * ℓ + 1) * 3) := by rw [← pow_mul, ← pow_add, ← pow_add]
        _ = ℓ ^ (6 * ℓ + 14) := by rw [hexp_add]
    have hpow2 : ℓ ≤ ℓ ^ (6 * ℓ + 14) :=
      Nat.le_self_pow (by omega) ℓ
    have hpow3 : 360 * ℓ ^ 2 * d ^ 3 + ℓ ≤ ℓ ^ (6 * ℓ + 15) := by
      calc 360 * ℓ ^ 2 * d ^ 3 + ℓ ≤ 2 * ℓ ^ (6 * ℓ + 14) := by omega
        _ ≤ ℓ * ℓ ^ (6 * ℓ + 14) := Nat.mul_le_mul_right _ hℓ
        _ = ℓ ^ (6 * ℓ + 15) := by rw [mul_comm, ← pow_succ]
    have hexp_cmp : 6 * ℓ + 15 ≤ 20 * ℓ := by omega
    calc 360 * ℓ ^ 2 * d ^ 3 + ℓ
        ≤ ℓ ^ (6 * ℓ + 15) := hpow3
      _ ≤ ℓ ^ (20 * ℓ) := Nat.pow_le_pow_right (by omega) hexp_cmp
      _ = quantM ℓ := (quantM_of_two_le hℓ).symm
      _ ≤ M := hM
  have hlog_ell1 : Real.log ((ℓ : ℝ) + 1) ≤ (ℓ : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (ℓ : ℝ) + 1)
    linarith
  have hlog_6d : Real.log (6 * (d : ℝ)) ≤ 6 * (d : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 6 * (d : ℝ))
    linarith
  have hden_cmp : ((ℓ : ℝ) * Real.log (ℓ + 1)) * (2 * den) ≤ (M : ℝ) - ℓ := by
    have hLHS : ((ℓ : ℝ) * Real.log (ℓ + 1)) * (2 * den) ≤ 360 * (ℓ : ℝ) ^ 2 * (d : ℝ) ^ 3 := by
      have hlog_nn : 0 ≤ Real.log ((ℓ : ℝ) + 1) :=
        Real.log_nonneg (by linarith : (1 : ℝ) ≤ (ℓ : ℝ) + 1)
      have h2den : 2 * den ≤ 360 * (d : ℝ) ^ 3 := by
        dsimp [den]
        have hsq_nn : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
        nlinarith
      calc ((ℓ : ℝ) * Real.log (ℓ + 1)) * (2 * den)
          ≤ ((ℓ : ℝ) * (ℓ : ℝ)) * (360 * (d : ℝ) ^ 3) := by gcongr
        _ = 360 * (ℓ : ℝ) ^ 2 * (d : ℝ) ^ 3 := by ring
    have hM_real : 360 * (ℓ : ℝ) ^ 2 * (d : ℝ) ^ 3 ≤ (M : ℝ) - ℓ := by
      have hcast : (360 * (ℓ : ℝ) ^ 2 * (d : ℝ) ^ 3 + (ℓ : ℝ)) ≤ (M : ℝ) := by
        exact_mod_cast hpoly_le_M
      linarith
    exact hLHS.trans hM_real
  have hM_sub_pos : (0 : ℝ) < (M : ℝ) - ℓ := by
    have hle : ℓ + 1 ≤ M := (add_one_le_quantM (by omega)).trans hM
    have hcast : (ℓ : ℝ) + 1 ≤ M := by exact_mod_cast hle
    linarith
  have hdiv_le : (ℓ : ℝ) * Real.log (ℓ + 1) / ((M : ℝ) - ℓ) ≤ 1 / (2 * den) := by
    rw [div_le_div_iff₀ hM_sub_pos (by linarith : (0 : ℝ) < 2 * den)]
    simpa [one_mul] using hden_cmp
  have hlt_log : (ℓ : ℝ) * Real.log (ℓ + 1) / ((M : ℝ) - ℓ) <
      Real.log (Polynomial.blanksbyMontgomeryConst d) :=
    hdiv_le.trans_lt hlog_bm
  calc Real.exp ((ℓ : ℝ) * Real.log (ℓ + 1) / ((M : ℝ) - ℓ))
      < Real.exp (Real.log (Polynomial.blanksbyMontgomeryConst d)) := Real.exp_lt_exp.mpr hlt_log
    _ = Polynomial.blanksbyMontgomeryConst d :=
        Real.exp_log (Polynomial.blanksbyMontgomeryConst_pos (quantD_pos (by omega)))

private lemma monic_gcd_isKronecker_of_endpoints {ℓ M t : ℕ} (hℓ : 2 ≤ ℓ) (hM : quantM ℓ ≤ M)
    {ys : Fin t → (Fin ℓ → ℕ)} (hys2 : ∀ i r, 2 ≤ ys i r) (hys_mono : ∀ i, StrictMono (ys i))
    (hi0 : ∃ i₀ : Fin t, ys i₀ = fun r : Fin ℓ ↦ r.1 + 2)
    (hi1 : ∃ i₁ : Fin t, ys i₁ = fun r : Fin ℓ ↦ M - ℓ + r.1 + 1) :
    ∃ (D : ℤ[X]) (U : Fin t → ℚ[X]),
      D.Monic ∧ D.natDegree ≤ quantD ℓ ∧ Polynomial.IsKronecker D ∧
      (∀ i : Fin t, D.map (Int.castRingHom ℚ) ∣ (minorPoly ℓ (ys i)).map (Int.castRingHom ℚ)) ∧
      (∑ i : Fin t, (minorPoly ℓ (ys i)).map (Int.castRingHom ℚ) * U i) =
        D.map (Int.castRingHom ℚ) := by
  classical
  obtain ⟨i₀, hi₀_eq⟩ := hi0
  obtain ⟨i₁, hi₁_eq⟩ := hi1
  let Δ : Fin t → ℤ[X] := fun i ↦ minorPoly ℓ (ys i)
  let Δℚ : Fin t → ℚ[X] := fun i ↦ (Δ i).map (Int.castRingHom ℚ)
  have hΔ_monic : ∀ i : Fin t, (Δ i).Monic := fun i ↦ minorPoly_monic (hys2 i) (hys_mono i)
  have hΔℚ_monic : ∀ i : Fin t, (Δℚ i).Monic := fun i ↦ (hΔ_monic i).map (Int.castRingHom ℚ)
  let Dℚ_raw : ℚ[X] := Finset.univ.gcd Δℚ
  have hDℚ_raw_ne : Dℚ_raw ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨i₀, Finset.mem_univ i₀, (hΔℚ_monic i₀).ne_zero⟩
  let Dℚ : ℚ[X] := Dℚ_raw * Polynomial.C (Dℚ_raw.leadingCoeff⁻¹)
  have hDℚ_monic : Dℚ.Monic := Polynomial.monic_mul_leadingCoeff_inv hDℚ_raw_ne
  have hDℚ_dvd : ∀ i : Fin t, Dℚ ∣ Δℚ i := fun i ↦ by
    have hu : IsUnit (Polynomial.C Dℚ_raw.leadingCoeff⁻¹) := Polynomial.isUnit_C.mpr
      (Ne.isUnit (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hDℚ_raw_ne)))
    exact hu.mul_right_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  obtain ⟨D, hD⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (R := ℤ) ℚ (hΔ_monic i₀) (hDℚ_dvd i₀)
  rw [hDℚ_monic.leadingCoeff, Polynomial.C_1, mul_one] at hD
  have hD_map : D.map (Int.castRingHom ℚ) = Dℚ := by
    simpa only [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl] using hD
  have hD_monic : D.Monic :=
    Polynomial.monic_of_injective Int.cast_injective (hD_map.symm ▸ hDℚ_monic)
  have hD_deg : D.natDegree ≤ quantD ℓ := by
    have h1 := Polynomial.natDegree_le_of_dvd (hDℚ_dvd i₀) (hΔℚ_monic i₀).ne_zero
    rw [← hD_map, hD_monic.natDegree_map, (hΔ_monic i₀).natDegree_map] at h1
    have hdeg0 : (Δ i₀).natDegree = quantD ℓ := by
      dsimp [Δ]; rw [hi₀_eq]; exact minorPoly_base_natDegree ℓ
    exact h1.trans_eq hdeg0
  have hD_kron : Polynomial.IsKronecker D := by
    rw [Polynomial.isKronecker_def]
    refine ⟨hD_monic, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · simp [hz0]
    · rcases Polynomial.exists_root_norm_ge_blanksbyMontgomery_of_monic_aeval_eq_zero
          hD_monic hD_deg hz0 hz with ⟨s, hs, hzs⟩ | ⟨β, hβ_root, hβ_norm⟩
      · by_contra hgt; push Not at hgt
        have hlt : (1 : ℝ) < ‖z‖ ^ s := one_lt_pow₀ hgt hs.ne'
        have h1 : ‖z‖ ^ s = 1 := by rw [← norm_pow, hzs, norm_one]
        linarith
      · exfalso
        have hβ_Q : Dℚ.aeval β = 0 := by
          rw [← hD_map, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
            Polynomial.aeval_map_algebraMap]
          exact hβ_root
        obtain ⟨Q, hQ⟩ := hDℚ_dvd i₁
        have hΔ₁_Q : (Δℚ i₁).aeval β = 0 := by rw [hQ, map_mul, hβ_Q, zero_mul]
        have hΔ₁_Z : (Δ i₁).aeval β = 0 := by
          dsimp [Δℚ] at hΔ₁_Q
          rwa [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
            Polynomial.aeval_map_algebraMap] at hΔ₁_Q
        have hdet : (minorMatrix ℓ (fun r : Fin ℓ ↦ M - ℓ + r.1 + 1) β).det = 0 := by
          rw [← minorPoly_eval₂, eval₂_intCast_eq_aeval, ← hi₁_eq]; exact hΔ₁_Z
        have hsm := minorMatrix_det_zero_norm_le (by omega)
          ((add_one_le_quantM (by omega)).trans hM) hdet
        have hgap := exp_smallMinors_lt_blanksbyMontgomeryConst hℓ hM
        linarith
  obtain ⟨U', hU'⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset (Fin t)) Δℚ
  let U : Fin t → ℚ[X] := fun i ↦ U' i * Polynomial.C (Dℚ_raw.leadingCoeff⁻¹)
  have hBez : (∑ i : Fin t, Δℚ i * U i) = D.map (Int.castRingHom ℚ) := by
    rw [hD_map]
    calc (∑ i : Fin t, Δℚ i * U i)
        = (∑ i : Fin t, Δℚ i * U' i) * Polynomial.C (Dℚ_raw.leadingCoeff⁻¹) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = Dℚ := by rw [← hU']
  exact ⟨D, U, hD_monic, hD_deg, hD_kron, fun i ↦ hD_map ▸ hDℚ_dvd i, hBez⟩

/-- **Theorem (`thm:quantitativeRankDeficiency`)**: Let $\ell \ge 1$ and $M \ge M(\ell)$, and let
$\alpha \in \overline{\mathbb{Q}}$. If $\mathrm{rank}\, A_{\ell, M}(\alpha) < \ell$, then
$\alpha = 0$ or $\alpha$ is a root of unity. -/
theorem quantitative_rankDeficiency_implies_unity {ℓ M : ℕ} (hℓ : 1 ≤ ℓ) (hM : quantM ℓ ≤ M)
    (α : AlgebraicClosure ℚ) (hrank : (rankMatrix ℓ M α).rank < ℓ) :
    α = 0 ∨ ∃ s : ℕ, 0 < s ∧ α ^ s = 1 := by
  by_cases hα0 : α = 0
  · exact Or.inl hα0
  · right
    rcases eq_or_lt_of_le hℓ with rfl | hℓ2
    · have hM2 : 2 ≤ M := (two_le_quantM 1).trans hM
      have hminor := (rankMatrix_rank_lt_iff_forall_minorPoly_eq_zero 1 M α).mp hrank
        (fun _ ↦ 2) (fun _ ↦ le_rfl) (fun _ ↦ hM2)
        (fun a b hab ↦ absurd hab (not_lt.mpr (by have := a.2; have := b.2; omega)))
      rw [minorPoly_eval₂, Matrix.det_fin_one, minorMatrix_apply] at hminor
      refine ⟨2, by norm_num, ?_⟩
      simpa using sub_eq_zero.mp hminor
    · have hM_ge : ℓ + 1 ≤ M := (add_one_le_quantM hℓ).trans hM
      let ys : Fin 2 → (Fin ℓ → ℕ) :=
        ![fun r : Fin ℓ ↦ r.1 + 2, fun r : Fin ℓ ↦ M - ℓ + r.1 + 1]
      have hys2 : ∀ i r, 2 ≤ ys i r := fun i r ↦ by
        fin_cases i <;> (dsimp [ys]; omega)
      have hysM : ∀ i r, ys i r ≤ M := fun i r ↦ by
        fin_cases i <;> (dsimp [ys]; omega)
      have hys_mono : ∀ i, StrictMono (ys i) := fun i ↦ by
        fin_cases i <;> (intro a b hab; dsimp [ys]; omega)
      obtain ⟨D, U, _, _, hD_kron, _, hBez⟩ :=
        monic_gcd_isKronecker_of_endpoints hℓ2 hM hys2 hys_mono ⟨0, rfl⟩ ⟨1, rfl⟩
      have hα_int : IsIntegral ℚ α := (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
      let p : ℚ[X] := minpoly ℚ α
      have hp_deg : (p.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
          Polynomial.degree_eq_natDegree (minpoly.ne_zero hα_int)]
        exact_mod_cast (minpoly.natDegree_pos hα_int).ne'
      obtain ⟨αC, hαC_root⟩ := Polynomial.Splits.exists_eval_eq_zero
        (IsAlgClosed.splits (p.map (algebraMap ℚ ℂ))) hp_deg
      have hαC_aeval : p.aeval αC = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hαC_root
      let K := IntermediateField.adjoin ℚ ({α} : Set (AlgebraicClosure ℚ))
      have hαK : α ∈ K := IntermediateField.mem_adjoin_simple_self ℚ α
      let φ : K →ₐ[ℚ] ℂ :=
        (IntermediateField.adjoin.powerBasis hα_int).lift αC <| by
          rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
          exact hαC_aeval
      have hφα : φ ⟨α, hαK⟩ = αC := (IntermediateField.adjoin.powerBasis hα_int).lift_gen αC _
      have hαC_ne : αC ≠ 0 := fun h0 ↦ hα0 <| congrArg Subtype.val <| φ.injective <| by
        have h : φ ⟨α, hαK⟩ = φ 0 := by rw [hφα, h0, map_zero]
        exact h
      have hP_bridge (P : ℤ[X]) :
          P.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) α = 0 → P.aeval αC = 0 := by
        intro hP
        have hPK : P.aeval (⟨α, hαK⟩ : K) = 0 := by
          apply FaithfulSMul.algebraMap_injective K (AlgebraicClosure ℚ)
          have hev := P.hom_eval₂ (algebraMap ℤ K) (algebraMap K (AlgebraicClosure ℚ)) ⟨α, hαK⟩
          have hcomm : (algebraMap K (AlgebraicClosure ℚ)).comp (algebraMap ℤ K) =
              Int.castRingHom (AlgebraicClosure ℚ) := RingHom.ext_int _ _
          rw [Polynomial.aeval_def, map_zero, hev, hcomm]
          exact hP
        have hev2 := P.hom_eval₂ (algebraMap ℤ K) (φ : K →+* ℂ) ⟨α, hαK⟩
        have hcomm2 : (φ : K →+* ℂ).comp (algebraMap ℤ K) = algebraMap ℤ ℂ := RingHom.ext_int _ _
        have h1 : (φ : K →+* ℂ) (P.eval₂ (algebraMap ℤ K) ⟨α, hαK⟩) = 0 := by
          rw [← Polynomial.aeval_def, hPK, map_zero]
        rw [hev2, hcomm2, show (φ : K →+* ℂ) ⟨α, hαK⟩ = αC from hφα, ← Polynomial.aeval_def] at h1
        exact h1
      have hmin_eq0 : ∀ i : Fin 2, (minorPoly ℓ (ys i)).aeval αC = 0 := fun i ↦
        hP_bridge _ ((rankMatrix_rank_lt_iff_forall_minorPoly_eq_zero ℓ M α).mp hrank
          (ys i) (hys2 i) (hysM i) (hys_mono i))
      have hD_aeval : D.aeval αC = 0 := by
        have h1 := congrArg (Polynomial.aeval αC) hBez
        rw [map_sum] at h1
        have hlhs : (∑ i : Fin 2,
            ((minorPoly ℓ (ys i)).map (Int.castRingHom ℚ) * U i).aeval αC) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [map_mul, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
            Polynomial.aeval_map_algebraMap, hmin_eq0 i, zero_mul]
        rw [hlhs, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
          Polynomial.aeval_map_algebraMap] at h1
        exact h1.symm
      obtain ⟨s, hs_pos, hαCs⟩ := hD_kron.exists_pow_eq_one_of_aeval_eq_zero hD_aeval hαC_ne
      have hpowφ : φ ((⟨α, hαK⟩ : K) ^ s) = φ 1 := by rw [map_pow, hφα, hαCs, map_one]
      exact ⟨s, hs_pos, congrArg Subtype.val (φ.injective hpowφ)⟩

/-- **Theorem (`thm:quantitativeRankDeficiency`, $\kappa$-exponential form)**: There exists an
absolute constant $\kappa > 0$ (specifically $\kappa = 20$) such that for all $\ell \ge 1$ and
$M \ge 2$ with $M \ge \exp(\kappa \ell \log \ell)$, any $\alpha \in \overline{\mathbb{Q}}$ with
$\mathrm{rank}\, A_{\ell, M}(\alpha) < \ell$ is $0$ or a root of unity. -/
theorem quantitative_rankDeficiency_kappa :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ ℓ M : ℕ, 1 ≤ ℓ → 2 ≤ M →
        Real.exp (κ * (ℓ : ℝ) * Real.log ℓ) ≤ (M : ℝ) →
          ∀ α : AlgebraicClosure ℚ, (rankMatrix ℓ M α).rank < ℓ →
            α = 0 ∨ ∃ s : ℕ, 0 < s ∧ α ^ s = 1 := by
  refine ⟨20, by norm_num, fun ℓ M hℓ hM2 hM_exp α hrank ↦ ?_⟩
  have hM : quantM ℓ ≤ M := by
    rcases eq_or_lt_of_le hℓ with rfl | hℓ2
    · simpa [quantM_one] using hM2
    · have hexp := exp_twenty_mul_log_eq_quantM hℓ2
      rw [hexp] at hM_exp
      exact_mod_cast hM_exp
  exact quantitative_rankDeficiency_implies_unity hℓ hM α hrank

end QuantitativeRankDeficiency

/-! ### Quantitative Bézout Identity via Hadamard's Inequality -/

section QuantitativeBezout

private lemma sum_sq_le_sq_sum_abs {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, |f i|) ^ 2 := by
  rw [Finset.sum_congr rfl fun i _ ↦ (sq_abs (f i)).symm]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)

private lemma bezout_degree_reduction {t' dℓ nℓ : ℕ} (Δℚ : Fin (t' + 1) → ℚ[X])
    (Dℚ : ℚ[X]) (U₀ : Fin (t' + 1) → ℚ[X])
    (hΔ₀_monic : (Δℚ 0).Monic) (hΔ₀_deg : (Δℚ 0).natDegree = dℓ)
    (hΔ_deg : ∀ k : Fin t', (Δℚ k.succ).natDegree ≤ nℓ)
    (hD_deg : Dℚ.natDegree ≤ dℓ) (hnℓ : 1 ≤ nℓ)
    (hBez : (∑ i : Fin (t' + 1), Δℚ i * U₀ i) = Dℚ) :
    ∃ U : Fin (t' + 1) → ℚ[X],
      (∑ i : Fin (t' + 1), Δℚ i * U i) = Dℚ ∧
      (U 0).degree < (nℓ : WithBot ℕ) ∧
      ∀ k : Fin t', (U k.succ).degree < (dℓ : WithBot ℕ) := by
  let U : Fin (t' + 1) → ℚ[X] := Fin.cases
    (U₀ 0 + ∑ k : Fin t', Δℚ k.succ * (U₀ k.succ /ₘ Δℚ 0))
    (fun k ↦ U₀ k.succ %ₘ Δℚ 0)
  have hU0 : U 0 = U₀ 0 + ∑ k : Fin t', Δℚ k.succ * (U₀ k.succ /ₘ Δℚ 0) := Fin.cases_zero
  have hUk : ∀ k : Fin t', U k.succ = U₀ k.succ %ₘ Δℚ 0 := fun k ↦ Fin.cases_succ k
  have hBezU : (∑ i : Fin (t' + 1), Δℚ i * U i) = Dℚ := by
    rw [← hBez, Fin.sum_univ_succ, Fin.sum_univ_succ, hU0, mul_add, Finset.mul_sum]
    simp_rw [hUk]
    calc Δℚ 0 * U₀ 0 + (∑ k : Fin t', Δℚ 0 * (Δℚ k.succ * (U₀ k.succ /ₘ Δℚ 0))) +
          ∑ k : Fin t', Δℚ k.succ * (U₀ k.succ %ₘ Δℚ 0)
        = Δℚ 0 * U₀ 0 + ∑ k : Fin t',
            Δℚ k.succ * (U₀ k.succ %ₘ Δℚ 0 + Δℚ 0 * (U₀ k.succ /ₘ Δℚ 0)) := by
            rw [add_assoc, ← Finset.sum_add_distrib]
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = Δℚ 0 * U₀ 0 + ∑ k : Fin t', Δℚ k.succ * U₀ k.succ := by
            refine congrArg (Δℚ 0 * U₀ 0 + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
            rw [Polynomial.modByMonic_add_div]
  have hUk_deg : ∀ k : Fin t', (U k.succ).degree < (dℓ : WithBot ℕ) := fun k ↦ by
    rw [hUk k]
    have h1 := Polynomial.degree_modByMonic_lt (U₀ k.succ) hΔ₀_monic
    rwa [Polynomial.degree_eq_natDegree hΔ₀_monic.ne_zero, hΔ₀_deg] at h1
  have hU0_deg : (U 0).degree < (nℓ : WithBot ℕ) := by
    by_cases hU0_zero : U 0 = 0
    · rw [hU0_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe nℓ
    · have heq : Δℚ 0 * U 0 = Dℚ - ∑ k : Fin t', Δℚ k.succ * U k.succ := by
        rw [Fin.sum_univ_succ] at hBezU; exact eq_sub_of_add_eq hBezU
      have hDℚ_deg : Dℚ.degree < ((nℓ + dℓ : ℕ) : WithBot ℕ) :=
        (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hD_deg)).trans_lt
          (Nat.cast_lt.mpr (by omega))
      have hsum_deg :
          (∑ k : Fin t', Δℚ k.succ * U k.succ).degree < ((nℓ + dℓ : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        have hbot : (⊥ : WithBot ℕ) < ((nℓ + dℓ : ℕ) : WithBot ℕ) := by simp
        rw [Finset.sup_lt_iff hbot]
        intro k _
        by_cases hΔ0 : Δℚ k.succ = 0
        · rw [hΔ0, zero_mul, Polynomial.degree_zero]; exact hbot
        · have h1 : (Δℚ k.succ).degree ≤ (nℓ : WithBot ℕ) :=
            Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr (hΔ_deg k))
          calc (Δℚ k.succ * U k.succ).degree
              ≤ (Δℚ k.succ).degree + (U k.succ).degree := Polynomial.degree_mul_le _ _
            _ < (nℓ : WithBot ℕ) + (dℓ : WithBot ℕ) :=
                WithBot.add_lt_add_of_le_of_lt (Polynomial.degree_ne_bot.mpr hΔ0) h1 (hUk_deg k)
            _ = ((nℓ + dℓ : ℕ) : WithBot ℕ) := by norm_cast
      have hrhs_deg : (Δℚ 0 * U 0).degree < ((nℓ + dℓ : ℕ) : WithBot ℕ) := by
        rw [heq]; exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hDℚ_deg hsum_deg)
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hΔ₀_monic.ne_zero, hΔ₀_deg,
        Polynomial.degree_eq_natDegree hU0_zero] at hrhs_deg
      norm_cast at hrhs_deg
      rw [Polynomial.degree_eq_natDegree hU0_zero]
      exact Nat.cast_lt.mpr (by omega)
  exact ⟨U, hBezU, hU0_deg, hUk_deg⟩

private lemma matrix_integer_solution_hadamard_bound {m : ℕ} {ι : Type*} [Fintype ι]
    (Cℤ : Matrix (Fin m) ι ℤ) (b : Fin m → ℤ) (uVec : ι → ℚ)
    (hsol : (Cℤ.map (Int.castRingHom ℚ)).mulVec uVec = fun r ↦ (b r : ℚ))
    {Mcol : ℕ} (hMcol : 1 ≤ Mcol) (hcol : ∀ c : ι, ∑ r : Fin m, |Cℤ r c| ≤ (Mcol : ℤ)) :
    ∃ (vℤ : ι → ℤ) (B : ℕ), 1 ≤ B ∧ B ≤ Mcol ^ m ∧ Cℤ.mulVec vℤ = (B : ℤ) • b := by
  classical
  let Cℚ : Matrix (Fin m) ι ℚ := Cℤ.map (Int.castRingHom ℚ)
  let bℚ : Fin m → ℚ := fun r ↦ (b r : ℚ)
  let ρ : ℕ := Cℚ.rank
  have hρ_le : ρ ≤ m := (Matrix.rank_le_card_height Cℚ).trans_eq (Fintype.card_fin m)
  obtain ⟨r₀, c₀, hA₀_det⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl ρ)
  let Aℚ : Matrix (Fin m) (Fin ρ) ℚ := Cℚ.submatrix id c₀
  let A₀ℚ : Matrix (Fin ρ) (Fin ρ) ℚ := Cℚ.submatrix r₀ c₀
  have hA_range_le : LinearMap.range Aℚ.mulVecLin ≤ LinearMap.range Cℚ.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    refine ⟨fun c ↦ ∑ k : Fin ρ, if c₀ k = c then w k else 0, ?_⟩
    ext r'
    change ∑ c : ι, Cℚ r' c * (∑ k : Fin ρ, if c₀ k = c then w k else 0) =
      ∑ k : Fin ρ, Cℚ r' (c₀ k) * w k
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (c₀ k)]
    · simp
    · intro c _ hc; simp [hc.symm]
    · simp
  have hA_rank : Aℚ.rank = ρ := by
    have hsub_rank : A₀ℚ.rank = ρ :=
      (Matrix.rank_of_det_ne_zero hA₀_det).trans (Fintype.card_fin ρ)
    exact le_antisymm ((Matrix.rank_le_card_width Aℚ).trans_eq (Fintype.card_fin ρ))
      (hsub_rank.symm.trans_le (Matrix.rank_submatrix_le Aℚ r₀ id))
  have hA_range_eq : LinearMap.range Aℚ.mulVecLin = LinearMap.range Cℚ.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hA_range_le hA_rank
  obtain ⟨w, hw⟩ : bℚ ∈ LinearMap.range Aℚ.mulVecLin := hA_range_eq ▸ ⟨uVec, hsol⟩
  have hA₀_mulVec : A₀ℚ.mulVec w = bℚ ∘ r₀ := funext fun i ↦ congrFun hw (r₀ i)
  let Aℤ : Matrix (Fin m) (Fin ρ) ℤ := Cℤ.submatrix id c₀
  let A₀ℤ : Matrix (Fin ρ) (Fin ρ) ℤ := Cℤ.submatrix r₀ c₀
  have hA₀_map : A₀ℤ.map (Int.castRingHom ℚ) = A₀ℚ := rfl
  have hdet_cast : (A₀ℤ.det : ℚ) = A₀ℚ.det := by
    change (Int.castRingHom ℚ) A₀ℤ.det = A₀ℚ.det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA₀_map]
  have hA₀ℤ_det_ne : A₀ℤ.det ≠ 0 := fun h0 ↦ hA₀_det <| by
    rw [← hdet_cast, h0, Int.cast_zero]
  let B : ℕ := Int.natAbs A₀ℤ.det
  have hB_pos : 1 ≤ B := Int.natAbs_pos.mpr hA₀ℤ_det_ne
  let s : ℤ := if 0 ≤ A₀ℤ.det then 1 else -1
  have hs_det : s * A₀ℤ.det = (B : ℤ) := by
    dsimp [s, B]; split_ifs with h
    · rw [one_mul, Int.natAbs_of_nonneg h]
    · rw [neg_one_mul, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)]
  let wℤ : Fin ρ → ℤ := s • A₀ℤ.adjugate.mulVec (b ∘ r₀)
  have hwℤ_cast : (fun k : Fin ρ ↦ (wℤ k : ℚ)) = (B : ℚ) • w := by
    have hadj_map : A₀ℤ.adjugate.map (Int.castRingHom ℚ) = A₀ℚ.adjugate := by
      have h := (Int.castRingHom ℚ).map_adjugate A₀ℤ
      simpa only [RingHom.mapMatrix_apply, hA₀_map] using h
    have hadj_vec : (fun k : Fin ρ ↦ (A₀ℤ.adjugate.mulVec (b ∘ r₀) k : ℚ)) =
        A₀ℚ.adjugate.mulVec (bℚ ∘ r₀) := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← hadj_map]; rfl
    have hs_cast : (s : ℚ) * (A₀ℤ.det : ℚ) = (B : ℚ) := by exact_mod_cast hs_det
    ext k
    simp only [wℤ, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    rw [congrFun hadj_vec k, ← hA₀_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    change (s : ℚ) * (A₀ℚ.det * w k) = (B : ℚ) * w k
    rw [← mul_assoc, ← hdet_cast, hs_cast]
  have hAℤ_mulVec : Aℤ.mulVec wℤ = (B : ℤ) • b := by
    ext r'
    apply Int.cast_injective (α := ℚ)
    have h1 : ((Aℤ.mulVec wℤ r' : ℤ) : ℚ) = (Aℚ.mulVec (fun k ↦ (wℤ k : ℚ))) r' := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]; rfl
    have hw' : Aℚ.mulVec w = bℚ := hw
    rw [h1, hwℤ_cast, Matrix.mulVec_smul, hw']
    simp only [Pi.smul_apply, smul_eq_mul, bℚ, Int.cast_mul, Int.cast_natCast]
  let vℤ : ι → ℤ := fun c ↦ ∑ k : Fin ρ, if c₀ k = c then wℤ k else 0
  have hCℤ_mulVec : Cℤ.mulVec vℤ = (B : ℤ) • b := by
    rw [← hAℤ_mulVec]
    ext r'
    change ∑ c : ι, Cℤ r' c * (∑ k : Fin ρ, if c₀ k = c then wℤ k else 0) =
      ∑ k : Fin ρ, Cℤ r' (c₀ k) * wℤ k
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (c₀ k)]
    · simp
    · intro c _ hc; simp [hc.symm]
    · simp
  have hB_le : B ≤ Mcol ^ m := by
    let A₀ℂ : Matrix (Fin ρ) (Fin ρ) ℂ := A₀ℤ.map (Int.castRingHom ℂ)
    have hdetℂ : ‖A₀ℂ.det‖ = (B : ℝ) := by
      have h : (A₀ℤ.det : ℂ) = A₀ℂ.det := by
        change (Int.castRingHom ℂ) A₀ℤ.det = A₀ℂ.det
        rw [RingHom.map_det, RingHom.mapMatrix_apply]
      have hB_abs : (B : ℝ) = |(A₀ℤ.det : ℝ)| := by
        dsimp [B]
        rw [← Int.cast_natCast (Int.natAbs A₀ℤ.det), Int.natCast_natAbs, Int.cast_abs]
      rw [← h, Complex.norm_intCast, hB_abs]
    have hcol_bound : ∀ j : Fin ρ, ∑ i : Fin ρ, ‖A₀ℂ i j‖ ^ 2 ≤ (Mcol : ℝ) ^ 2 := fun j ↦ by
      have hsum_eq : ∑ i : Fin ρ, ‖A₀ℂ i j‖ ^ 2 = ∑ i : Fin ρ, ((Cℤ (r₀ i) (c₀ j) : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by
          change ‖(Cℤ (r₀ i) (c₀ j) : ℂ)‖ ^ 2 = (Cℤ (r₀ i) (c₀ j) : ℝ) ^ 2
          rw [Complex.norm_intCast, sq_abs]
      have hsub_le : ∑ i : Fin ρ, ((Cℤ (r₀ i) (c₀ j) : ℝ) ^ 2) ≤
          ∑ r' : Fin m, ((Cℤ r' (c₀ j) : ℝ) ^ 2) := by
        have hinj : ∑ i : Fin ρ, ((Cℤ (r₀ i) (c₀ j) : ℝ) ^ 2) =
            ∑ r' ∈ Finset.univ.image r₀, ((Cℤ r' (c₀ j) : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun r' ↦ (Cℤ r' (c₀ j) : ℝ) ^ 2)
            (fun a _ b _ hab ↦ r₀.injective hab)).symm
        rw [hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ ↦ sq_nonneg _)
      have hl1_le : ∑ r' : Fin m, |(Cℤ r' (c₀ j) : ℝ)| ≤ (Mcol : ℝ) := by
        exact_mod_cast hcol (c₀ j)
      have hl1_sq : (∑ r' : Fin m, |(Cℤ r' (c₀ j) : ℝ)|) ^ 2 ≤ (Mcol : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hl1_le 2
      exact hsum_eq ▸ hsub_le.trans ((sum_sq_le_sq_sum_abs _ _).trans hl1_sq)
    have hhad := Matrix.norm_det_sq_le_prod_sum_norm_sq A₀ℂ
    rw [hdetℂ] at hhad
    have hprod_le : (∏ j : Fin ρ, ∑ i : Fin ρ, ‖A₀ℂ i j‖ ^ 2) ≤ ((Mcol : ℝ) ^ ρ) ^ 2 := by
      calc ∏ j : Fin ρ, ∑ i : Fin ρ, ‖A₀ℂ i j‖ ^ 2
          ≤ ∏ _j : Fin ρ, (Mcol : ℝ) ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (fun j _ ↦ hcol_bound j)
        _ = ((Mcol : ℝ) ^ 2) ^ ρ := by simp
        _ = ((Mcol : ℝ) ^ ρ) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 ρ]
    have hB_nat : B ≤ Mcol ^ ρ := by
      exact_mod_cast le_of_pow_le_pow_left₀ (by omega) (by positivity) (hhad.trans hprod_le)
    exact hB_nat.trans (Nat.pow_le_pow_right hMcol hρ_le)
  exact ⟨vℤ, B, hB_pos, hB_le, hCℤ_mulVec⟩

private lemma minorPoly_shift_abs_coeff_sum_le {ℓ n : ℕ} (y : Fin ℓ → ℕ) (shift : ℕ) :
    ∑ r' : Fin n, |(Polynomial.X ^ shift * minorPoly ℓ y).coeff r'.1| ≤
      (2 : ℤ) ^ ℓ * ℓ.factorial := by
  have hcoeff : ∀ r' : Fin n, |(Polynomial.X ^ shift * minorPoly ℓ y).coeff r'.1| =
      if shift ≤ r'.1 then |(minorPoly ℓ y).coeff (r'.1 - shift)| else 0 := fun r' ↦ by
    by_cases hs : shift ≤ r'.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), Polynomial.coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), Polynomial.coeff_X_pow_mul',
        ite_eq_right_iff.mpr (fun h ↦ absurd h hs), abs_zero]
  simp_rw [hcoeff]
  let S := (Finset.univ : Finset (Fin n)).filter (fun r' ↦ shift ≤ r'.1)
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun r' : Fin n ↦ r'.1 - shift) S := fun a ha b hb hab ↦ by
    have ha' : shift ≤ a.1 := (Finset.mem_filter.mp ha).2
    have hb' : shift ≤ b.1 := (Finset.mem_filter.mp hb).2
    exact Fin.ext (by dsimp only at hab; omega)
  have hmap : S.image (fun r' : Fin n ↦ r'.1 - shift) ⊆ Finset.range n := fun m hm ↦ by
    obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (by omega)
  calc ∑ r' ∈ S, |(minorPoly ℓ y).coeff (r'.1 - shift)|
      = ∑ m ∈ S.image (fun r' : Fin n ↦ r'.1 - shift), |(minorPoly ℓ y).coeff m| :=
        (Finset.sum_image (f := fun m ↦ |(minorPoly ℓ y).coeff m|) hinj).symm
    _ ≤ ∑ m ∈ Finset.range n, |(minorPoly ℓ y).coeff m| :=
        Finset.sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ (2 : ℤ) ^ ℓ * ℓ.factorial := minorPoly_abs_coeff_sum_le _

/-- **Quantitative Bézout identity**: For $\ell \ge 2$ and $M \ge M(\ell)$, all strictly
increasing $\ell$-row minors `ys : Fin t → (Fin ℓ → ℕ)` in $\{2, \dots, M\}$ admit integer Bézout
multipliers $V_i \in \mathbb{Z}[X]$ and a positive integer
$1 \le B \le (2^\ell \ell!)^{n_\ell(M) + d_\ell}$ satisfying
$\sum_i \Delta_{y_i}(X) V_i(X) = B D(X)$, where $D \in \mathbb{Z}[X]$ is monic of degree at most
$d_\ell$ and factors as $X^r \prod_{m \in E} \Phi_m(X)^{b(m)}$. -/
theorem exists_quantitative_bezout_of_rankDeficiency {ℓ M : ℕ} (hℓ : 2 ≤ ℓ)
    (hM : quantM ℓ ≤ M) :
    ∃ (t : ℕ) (ys : Fin t → (Fin ℓ → ℕ)) (V : Fin t → ℤ[X])
      (B r : ℕ) (E : Finset ℕ) (b : ℕ → ℕ) (D : ℤ[X]),
      0 < t ∧ 1 ≤ B ∧ B ≤ (2 ^ ℓ * ℓ.factorial) ^ (quantN ℓ M + quantD ℓ) ∧
      (∀ i r', 2 ≤ ys i r' ∧ ys i r' ≤ M) ∧
      (∀ i, StrictMono (ys i)) ∧
      (∀ y : Fin ℓ → ℕ, (∀ r', 2 ≤ y r' ∧ y r' ≤ M) → StrictMono y → ∃ i : Fin t, ys i = y) ∧
      D.Monic ∧ D.natDegree ≤ quantD ℓ ∧
      0 ∉ E ∧ (∀ m ∈ E, 0 < b m) ∧
      D = Polynomial.X ^ r * ∏ m ∈ E, Polynomial.cyclotomic m ℤ ^ b m ∧
      (∑ i : Fin t, minorPoly ℓ (ys i) * V i) = Polynomial.C (B : ℤ) * D := by
  classical
  have hM_ge : ℓ + 1 ≤ M := (add_one_le_quantM (by omega)).trans hM
  let y₀ : Fin ℓ → ℕ := fun r' ↦ r'.1 + 2
  let y₁ : Fin ℓ → ℕ := fun r' ↦ M - ℓ + r'.1 + 1
  let y₀Fin : Fin ℓ → Fin (M + 1) := fun r' ↦ ⟨r'.1 + 2, by omega⟩
  let F : Finset (Fin ℓ → Fin (M + 1)) :=
    Finset.univ.filter fun y ↦ (∀ r', 2 ≤ (y r').1) ∧ StrictMono y
  let F' : Finset (Fin ℓ → Fin (M + 1)) := F.erase y₀Fin
  let t : ℕ := F'.card + 1
  let eF' : F' ≃ Fin F'.card := Fintype.equivFinOfCardEq (Fintype.card_coe F')
  let ys : Fin t → (Fin ℓ → ℕ) := Fin.cases y₀ (fun k r' ↦ ((eF'.symm k).1 r').1)
  have hys_b : ∀ i r', 2 ≤ ys i r' ∧ ys i r' ≤ M := fun i r' ↦ by
    refine Fin.cases ?_ ?_ i
    · change 2 ≤ y₀ r' ∧ y₀ r' ≤ M; dsimp [y₀]; omega
    · intro k
      have hkF := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (eF'.symm k).2)).2
      exact ⟨hkF.1 r', Nat.le_of_lt_succ ((eF'.symm k).1 r').2⟩
  have hys_mono : ∀ i, StrictMono (ys i) := fun i ↦ by
    refine Fin.cases ?_ ?_ i
    · intro a b hab; change y₀ a < y₀ b; dsimp [y₀]; omega
    · intro k a b hab
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (eF'.symm k).2)).2.2 hab
  have hys_complete : ∀ y : Fin ℓ → ℕ, (∀ r', 2 ≤ y r' ∧ y r' ≤ M) → StrictMono y →
      ∃ i : Fin t, ys i = y := by
    intro y hy_b hy_mono
    let yFin : Fin ℓ → Fin (M + 1) := fun r' ↦ ⟨y r', Nat.lt_succ_of_le (hy_b r').2⟩
    have hyFin_mem : yFin ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun r' ↦ (hy_b r').1, fun _ _ hab ↦ Fin.mk_lt_mk.mpr (hy_mono hab)⟩
    by_cases heq : yFin = y₀Fin
    · exact ⟨0, funext fun r' ↦ (congrArg Fin.val (congrFun heq r')).symm⟩
    · let p' : F' := ⟨yFin, Finset.mem_erase.mpr ⟨heq, hyFin_mem⟩⟩
      exact ⟨(eF' p').succ, funext fun r' ↦ congrArg (fun x : F' ↦ (x.1 r').1)
        (eF'.symm_apply_apply p')⟩
  have hi1 : ∃ i₁ : Fin t, ys i₁ = y₁ :=
    hys_complete y₁ (fun r' ↦ ⟨by dsimp [y₁]; omega, by dsimp [y₁]; omega⟩)
      (fun a b hab ↦ by dsimp [y₁]; omega)
  obtain ⟨D, U₀, hD_monic, hD_deg, hD_kron, _, hBez₀⟩ :=
    monic_gcd_isKronecker_of_endpoints hℓ hM (fun i r' ↦ (hys_b i r').1) hys_mono ⟨0, rfl⟩ hi1
  let dℓ : ℕ := quantD ℓ
  let nℓ : ℕ := quantN ℓ M
  have hdℓ_pos : 1 ≤ dℓ := quantD_pos (by omega)
  have hnℓ_pos : 1 ≤ nℓ := hdℓ_pos.trans (quantD_le_quantN hM_ge)
  let Δ : Fin t → ℤ[X] := fun i ↦ minorPoly ℓ (ys i)
  let Δℚ : Fin t → ℚ[X] := fun i ↦ (Δ i).map (Int.castRingHom ℚ)
  have hΔ_monic : ∀ i : Fin t, (Δ i).Monic :=
    fun i ↦ minorPoly_monic (fun r' ↦ (hys_b i r').1) (hys_mono i)
  have hΔℚ_monic : ∀ i : Fin t, (Δℚ i).Monic := fun i ↦ (hΔ_monic i).map (Int.castRingHom ℚ)
  have hΔ₀_deg : (Δℚ 0).natDegree = dℓ := by
    rw [show (Δℚ 0).natDegree = (Δ 0).natDegree from
      (hΔ_monic 0).natDegree_map (Int.castRingHom ℚ)]
    exact minorPoly_base_natDegree ℓ
  have hΔ_deg_le : ∀ i : Fin t, (Δ i).natDegree ≤ nℓ := fun i ↦
    minorPoly_natDegree_le_quantN (fun r' ↦ (hys_b i r').1) (fun r' ↦ (hys_b i r').2) (hys_mono i)
  have hΔℚ_deg_le : ∀ i : Fin t, (Δℚ i).natDegree ≤ nℓ := fun i ↦ by
    rw [show (Δℚ i).natDegree = (Δ i).natDegree from
      (hΔ_monic i).natDegree_map (Int.castRingHom ℚ)]
    exact hΔ_deg_le i
  have hDℚ_deg : (D.map (Int.castRingHom ℚ)).natDegree ≤ dℓ := by
    rw [hD_monic.natDegree_map]; exact hD_deg
  obtain ⟨U, hBezU, hU0_deg, hUk_deg⟩ := bezout_degree_reduction Δℚ (D.map (Int.castRingHom ℚ)) U₀
    (hΔℚ_monic 0) hΔ₀_deg (fun k ↦ hΔℚ_deg_le k.succ) hDℚ_deg hnℓ_pos hBez₀
  let ι : Type := Fin nℓ ⊕ (Fin F'.card × Fin dℓ)
  let colPoly : ι → ℤ[X] :=
    Sum.elim (fun j ↦ Polynomial.X ^ j.1 * Δ 0) (fun p ↦ Polynomial.X ^ p.2.1 * Δ p.1.succ)
  have hcol_deg : ∀ c : ι, (colPoly c).natDegree < nℓ + dℓ := by
    rintro (j | ⟨k, j⟩)
    · change (Polynomial.X ^ j.1 * Δ 0).natDegree < nℓ + dℓ
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X ^ j.1) (q := Δ 0)
      rw [Polynomial.natDegree_X_pow] at h1
      have h2 : (Δ 0).natDegree = dℓ := minorPoly_base_natDegree ℓ
      omega
    · change (Polynomial.X ^ j.1 * Δ k.succ).natDegree < nℓ + dℓ
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X ^ j.1) (q := Δ k.succ)
      rw [Polynomial.natDegree_X_pow] at h1
      have h2 := hΔ_deg_le k.succ
      omega
  let Cℤ : Matrix (Fin (nℓ + dℓ)) ι ℤ := Matrix.of fun r' c ↦ (colPoly c).coeff r'.1
  let b : Fin (nℓ + dℓ) → ℤ := fun r' ↦ D.coeff r'.1
  let uVec : ι → ℚ := Sum.elim (fun j ↦ (U 0).coeff j.1) (fun p ↦ (U p.1.succ).coeff p.2.1)
  have hU0_sum : U 0 = ∑ j : Fin nℓ, Polynomial.C ((U 0).coeff j.1) * Polynomial.X ^ j.1 := by
    have hnd : (U 0).natDegree < nℓ := by
      by_cases h0 : U 0 = 0
      · rw [h0, Polynomial.natDegree_zero]; exact hnℓ_pos
      · rw [Polynomial.degree_eq_natDegree h0] at hU0_deg; exact Nat.cast_lt.mp hU0_deg
    conv_lhs => rw [Polynomial.as_sum_range' (U 0) nℓ hnd, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm
  have hUk_sum : ∀ k : Fin F'.card,
      U k.succ = ∑ j : Fin dℓ, Polynomial.C ((U k.succ).coeff j.1) * Polynomial.X ^ j.1 := by
    intro k
    have hnd : (U k.succ).natDegree < dℓ := by
      by_cases h0 : U k.succ = 0
      · rw [h0, Polynomial.natDegree_zero]; exact hdℓ_pos
      · have hk := hUk_deg k
        rw [Polynomial.degree_eq_natDegree h0] at hk
        exact Nat.cast_lt.mp hk
    conv_lhs => rw [Polynomial.as_sum_range' (U k.succ) dℓ hnd, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm
  have hBez_col : (∑ c : ι, Polynomial.C (uVec c) * (colPoly c).map (Int.castRingHom ℚ)) =
      D.map (Int.castRingHom ℚ) := by
    rw [← hBezU, Fin.sum_univ_succ, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hterm0 : Δℚ 0 * U 0 = ∑ j : Fin nℓ, Polynomial.C (uVec (Sum.inl j)) *
        (colPoly (Sum.inl j)).map (Int.castRingHom ℚ) := by
      conv_lhs => rw [hU0_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [uVec, colPoly, Δℚ]
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]; ring
    have htermk : ∀ k : Fin F'.card, Δℚ k.succ * U k.succ = ∑ j : Fin dℓ,
        Polynomial.C (uVec (Sum.inr (k, j))) *
          (colPoly (Sum.inr (k, j))).map (Int.castRingHom ℚ) :=
      fun k ↦ by
        conv_lhs => rw [hUk_sum k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [uVec, colPoly, Δℚ]
        rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]; ring
    simp_rw [hterm0, htermk]
  have hCℚ_mulVec : (Cℤ.map (Int.castRingHom ℚ)).mulVec uVec = fun r' ↦ (b r' : ℚ) := by
    ext r'
    change ∑ c : ι, (Cℤ r' c : ℚ) * uVec c = (b r' : ℚ)
    have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff r'.1) hBez_col
    rw [Polynomial.finsetSum_coeff] at hcoeff
    have hlhs :
        ∑ c : ι, (Polynomial.C (uVec c) * (colPoly c).map (Int.castRingHom ℚ)).coeff r'.1 =
        ∑ c : ι, (Cℤ r' c : ℚ) * uVec c := Finset.sum_congr rfl fun c _ ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Int.coe_castRingHom, mul_comm]; rfl
    rw [hlhs, Polynomial.coeff_map, Int.coe_castRingHom] at hcoeff
    exact hcoeff
  have hcol_l1 : ∀ c : ι, ∑ r' : Fin (nℓ + dℓ), |Cℤ r' c| ≤ ((2 ^ ℓ * ℓ.factorial : ℕ) : ℤ) := by
    rintro (j | ⟨k, j⟩)
    · exact_mod_cast minorPoly_shift_abs_coeff_sum_le (n := nℓ + dℓ) (ys 0) j.1
    · exact_mod_cast minorPoly_shift_abs_coeff_sum_le (n := nℓ + dℓ) (ys k.succ) j.1
  have hMcol_pos : 1 ≤ 2 ^ ℓ * ℓ.factorial :=
    Nat.mul_pos (pow_pos (by norm_num) _) (Nat.factorial_pos _)
  obtain ⟨vℤ, B, hB_pos, hB_le, hCℤ_mulVec⟩ :=
    matrix_integer_solution_hadamard_bound Cℤ b uVec hCℚ_mulVec hMcol_pos hcol_l1
  let V : Fin t → ℤ[X] := Fin.cases
    (∑ j : Fin nℓ, Polynomial.C (vℤ (Sum.inl j)) * Polynomial.X ^ j.1)
    (fun k ↦ ∑ j : Fin dℓ, Polynomial.C (vℤ (Sum.inr (k, j))) * Polynomial.X ^ j.1)
  have hBez_int : (∑ i : Fin t, Δ i * V i) = Polynomial.C (B : ℤ) * D := by
    have hsum_col : (∑ i : Fin t, Δ i * V i) = ∑ c : ι, Polynomial.C (vℤ c) * colPoly c := by
      rw [Fin.sum_univ_succ, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hV0 : V 0 = ∑ j : Fin nℓ, Polynomial.C (vℤ (Sum.inl j)) * Polynomial.X ^ j.1 :=
        Fin.cases_zero
      have hVk : ∀ k : Fin F'.card,
          V k.succ = ∑ j : Fin dℓ, Polynomial.C (vℤ (Sum.inr (k, j))) * Polynomial.X ^ j.1 :=
        fun k ↦ Fin.cases_succ k
      rw [hV0, Finset.mul_sum]
      have hterm0 : ∑ j : Fin nℓ, Δ 0 * (Polynomial.C (vℤ (Sum.inl j)) * Polynomial.X ^ j.1) =
          ∑ j : Fin nℓ, Polynomial.C (vℤ (Sum.inl j)) * colPoly (Sum.inl j) :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp [colPoly]; ring
      have htermk : ∀ k : Fin F'.card, Δ k.succ * V k.succ = ∑ j : Fin dℓ,
          Polynomial.C (vℤ (Sum.inr (k, j))) * colPoly (Sum.inr (k, j)) := fun k ↦ by
        rw [hVk k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp [colPoly]; ring
      rw [hterm0]; simp_rw [htermk]
    rw [hsum_col]
    ext m
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    simp_rw [Polynomial.coeff_C_mul]
    by_cases hm : m < nℓ + dℓ
    · let r' : Fin (nℓ + dℓ) := ⟨m, hm⟩
      have hrow := congrFun hCℤ_mulVec r'
      change (∑ c : ι, Cℤ r' c * vℤ c) = (B : ℤ) * b r' at hrow
      have hlhs : ∑ c : ι, vℤ c * (colPoly c).coeff m = ∑ c : ι, Cℤ r' c * vℤ c :=
        Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      rw [hlhs, hrow]
    · have hcol_zero : ∀ c : ι, (colPoly c).coeff m = 0 := fun c ↦
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hcol_deg c).trans_le (not_lt.mp hm))
      have hD_zero : D.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (hD_deg.trans_lt (by omega : dℓ < nℓ + dℓ) |>.trans_le (not_lt.mp hm))
      simp [hcol_zero, hD_zero]
  obtain ⟨r, E, bFac, hE0, hbFac_pos, hD_fac⟩ := hD_kron.exists_eq_X_pow_mul_prod_cyclotomic
  exact ⟨t, ys, V, B, r, E, bFac, D, Nat.succ_pos _, hB_pos, hB_le, hys_b, hys_mono,
    hys_complete, hD_monic, hD_deg, hE0, hbFac_pos, hD_fac, hBez_int⟩

end QuantitativeBezout

/-! ### Good Characteristics, Exceptional Characteristics, and Quantitative Rank Proposition -/

section QuantitativeProposition

/-- **Lemma (`lem:quantitativeGoodCharacteristics`)**: Suppose $q \nmid B$ is prime and
$\zeta \in \overline{\mathbb{F}}_q^\times$ is a common root of the reduced generating minors.
If $\zeta$ has prime multiplicative order $p$, then $p \le d_\ell + 1$. -/
theorem quantitativeGoodCharacteristics {ℓ t B r : ℕ} {ys : Fin t → (Fin ℓ → ℕ)}
    {V : Fin t → ℤ[X]} {E : Finset ℕ} {b : ℕ → ℕ} {D : ℤ[X]}
    (hD_monic : D.Monic) (hD_deg : D.natDegree ≤ quantD ℓ)
    (hE0 : 0 ∉ E) (hb_pos : ∀ m ∈ E, 0 < b m)
    (hD_fac : D = Polynomial.X ^ r * ∏ m ∈ E, Polynomial.cyclotomic m ℤ ^ b m)
    (hBez : (∑ i : Fin t, minorPoly ℓ (ys i) * V i) = Polynomial.C (B : ℤ) * D)
    {q : ℕ} [Fact (Nat.Prime q)] (hqB : ¬ q ∣ B)
    {ζ : AlgebraicClosure (ZMod q)} (hζ0 : ζ ≠ 0)
    (hroots : ∀ i : Fin t,
      (minorPoly ℓ (ys i)).eval₂ (Int.castRingHom (AlgebraicClosure (ZMod q))) ζ = 0)
    {p : ℕ} (hp : Nat.Prime p) (hord : orderOf ζ = p) :
    p ≤ quantD ℓ + 1 := by
  obtain ⟨m, hmE, hζm⟩ := goodCharacteristics hBez hD_fac hqB hζ0 hroots
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hE0 (hm0 ▸ hmE)
  have hpm : p ∣ m := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hζm
  have hcyc_dvd : Polynomial.cyclotomic m ℤ ∣ D := by
    rw [hD_fac, ← Finset.mul_prod_erase E _ hmE]
    have hpow : Polynomial.cyclotomic m ℤ ∣ Polynomial.cyclotomic m ℤ ^ b m :=
      dvd_pow_self _ (hb_pos m hmE).ne'
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpow _) _
  have htot_le_deg : m.totient ≤ D.natDegree := by
    rw [← Polynomial.natDegree_cyclotomic (R := ℤ) m]
    exact Polynomial.natDegree_le_of_dvd hcyc_dvd hD_monic.ne_zero
  have htot_dvd : p.totient ∣ m.totient := Nat.totient_dvd_of_dvd hpm
  have htot_pos : 0 < m.totient := Nat.totient_pos.mpr hm_pos
  have hp1_le : p - 1 ≤ m.totient := by
    rw [← Nat.totient_prime hp]
    exact Nat.le_of_dvd htot_pos htot_dvd
  omega

/-- **Lemma (`lem:quantitativeExceptionalCharacteristics`)**: Suppose $q \mid B$ is prime and
$\zeta \in \overline{\mathbb{F}}_q^\times$ is a common root of the reduced minors (including the
base minor on rows $2, \dots, \ell + 1$). Then the multiplicative order of $\zeta$ is at most
$(2^\ell \ell!)^{d_\ell (n_\ell(M) + d_\ell)} - 1$. -/
theorem quantitativeExceptionalCharacteristics {ℓ M t : ℕ}
    {ys : Fin t → (Fin ℓ → ℕ)} {B : ℕ} (hB_pos : 1 ≤ B)
    (hB_le : B ≤ (2 ^ ℓ * ℓ.factorial) ^ (quantN ℓ M + quantD ℓ))
    (hy0 : ∃ i₀ : Fin t, ys i₀ = fun r : Fin ℓ ↦ r.1 + 2)
    {q : ℕ} [Fact (Nat.Prime q)] (hqB : q ∣ B)
    {ζ : AlgebraicClosure (ZMod q)} (hζ0 : ζ ≠ 0)
    (hroots : ∀ i : Fin t,
      (minorPoly ℓ (ys i)).eval₂ (Int.castRingHom (AlgebraicClosure (ZMod q))) ζ = 0) :
    orderOf ζ ≤ (2 ^ ℓ * ℓ.factorial) ^ (quantD ℓ * (quantN ℓ M + quantD ℓ)) - 1 := by
  have hq : Nat.Prime q := Fact.out
  obtain ⟨i₀, hi₀⟩ := hy0
  let Δ₀q : (ZMod q)[X] := (minorPoly ℓ (ys i₀)).map (Int.castRingHom (ZMod q))
  have hys0_2 : ∀ r : Fin ℓ, 2 ≤ ys i₀ r := fun r ↦ by rw [hi₀]; dsimp; omega
  have hys0_mono : StrictMono (ys i₀) := by
    rw [hi₀]; intro a b hab; exact Nat.add_lt_add_right hab 2
  have hΔ₀q_ne : Δ₀q ≠ 0 := minorPoly_map_zmod_ne_zero hq hys0_2 hys0_mono
  have hΔ₀q_deg : Δ₀q.natDegree = quantD ℓ := by
    rw [minorPoly_map_zmod_natDegree hq hys0_2 hys0_mono]
    rw [← minorPoly_base_natDegree ℓ, ← hi₀]
    exact (minorPoly_natDegree hys0_2 hys0_mono).symm
  have hΔ₀q_root : Δ₀q.aeval ζ = 0 := by
    dsimp [Δ₀q]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))).comp (Int.castRingHom (ZMod q)) =
        Int.castRingHom (AlgebraicClosure (ZMod q)) by apply RingHom.ext; intro n; simp]
    exact hroots i₀
  have hζ_int : IsIntegral (ZMod q) ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have hmin_dvd : minpoly (ZMod q) ζ ∣ Δ₀q := minpoly.dvd (ZMod q) ζ hΔ₀q_root
  let r : ℕ := (minpoly (ZMod q) ζ).natDegree
  have hr_pos : 1 ≤ r := minpoly.natDegree_pos hζ_int
  have hr_le : r ≤ quantD ℓ :=
    (Polynomial.natDegree_le_of_dvd hmin_dvd hΔ₀q_ne).trans_eq hΔ₀q_deg
  let E := IntermediateField.adjoin (ZMod q) ({ζ} : Set (AlgebraicClosure (ZMod q)))
  have hfin_E : FiniteDimensional (ZMod q) E := IntermediateField.adjoin.finiteDimensional hζ_int
  have hfinrank_E : Module.finrank (ZMod q) E = r := IntermediateField.adjoin.finrank hζ_int
  have hfinite_E : Finite E := Module.finite_of_finite (ZMod q)
  have : Fintype E := Fintype.ofFinite E
  have hcard_E : Fintype.card E = q ^ r := by
    rw [Module.card_eq_pow_finrank (K := ZMod q) (V := E), ZMod.card, hfinrank_E]
  let ζE : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self (ZMod q) ζ⟩
  have hζE0 : ζE ≠ 0 := fun h0 ↦ hζ0 (congrArg Subtype.val h0)
  have hpow_qr : ζE ^ (q ^ r - 1) = 1 := by
    rw [← hcard_E]
    exact FiniteField.pow_card_sub_one_eq_one ζE hζE0
  have hζ_qr : ζ ^ (q ^ r - 1) = 1 := congrArg Subtype.val hpow_qr
  have hqr_pos : 0 < q ^ r - 1 := by
    have h1 : 2 ≤ q ^ r :=
      hq.two_le.trans ((pow_one q).symm.le.trans (Nat.pow_le_pow_right hq.pos hr_pos))
    omega
  have hord_le : orderOf ζ ≤ q ^ r - 1 :=
    Nat.le_of_dvd hqr_pos (orderOf_dvd_of_pow_eq_one hζ_qr)
  have hqB_le : q ≤ B := Nat.le_of_dvd hB_pos hqB
  have hpow_le : q ^ r ≤ (2 ^ ℓ * ℓ.factorial) ^ (quantD ℓ * (quantN ℓ M + quantD ℓ)) := by
    calc q ^ r ≤ B ^ r := Nat.pow_le_pow_left hqB_le r
      _ ≤ B ^ quantD ℓ := Nat.pow_le_pow_right hB_pos hr_le
      _ ≤ ((2 ^ ℓ * ℓ.factorial) ^ (quantN ℓ M + quantD ℓ)) ^ quantD ℓ :=
          Nat.pow_le_pow_left hB_le _
      _ = (2 ^ ℓ * ℓ.factorial) ^ (quantD ℓ * (quantN ℓ M + quantD ℓ)) := by
          rw [← pow_mul, mul_comm (quantN ℓ M + quantD ℓ) (quantD ℓ)]
  omega

/-- Increasing the row cutoff `M` preserves full column rank $\ell$ of `rankMatrix ℓ M z`. -/
lemma rankMatrix_rank_eq_of_le {ℓ M₀ M : ℕ} (hM : M₀ ≤ M) {K : Type*} [Field K] (z : K)
    (hfull : (rankMatrix ℓ M₀ z).rank = ℓ) : (rankMatrix ℓ M z).rank = ℓ := by
  have hle : (rankMatrix ℓ M z).rank ≤ ℓ := by
    simpa [Fintype.card_fin] using (rankMatrix ℓ M z).rank_le_card_width
  have hsub_le : M₀ - 1 ≤ M - 1 := by omega
  have hsub : (rankMatrix ℓ M z).submatrix (Fin.castLE hsub_le) id = rankMatrix ℓ M₀ z := by
    ext r j
    simp
  have hge : ℓ ≤ (rankMatrix ℓ M z).rank := by
    conv_lhs => rw [← hfull, ← hsub]
    exact Matrix.rank_submatrix_le (rankMatrix ℓ M z) (Fin.castLE hsub_le) id
  exact le_antisymm hle hge

/-- **Proposition (`prop:uniformTorsionRank`, quantitative)**: For every $\ell \ge 1$, all
distinct primes $p > P(\ell)$ and $q \neq p$, and every $\zeta \in \overline{\mathbb{F}}_q^\times$
of multiplicative order $p$, the matrix $A_{\ell, M(\ell)}(\zeta)$ has full column rank $\ell$. -/
theorem uniformTorsionRank_quantitative {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {p q : ℕ} (hp : Nat.Prime p) [Fact (Nat.Prime q)] :
    p ≠ q → quantP ℓ < p → ∀ {ζ : AlgebraicClosure (ZMod q)}, ζ ≠ 0 →
      orderOf ζ = p → (rankMatrix ℓ (quantM ℓ) ζ).rank = ℓ := by
  intro _ hpP ζ hζ0 hord
  rcases eq_or_lt_of_le hℓ with rfl | hℓ2
  · rw [quantM_one]
    rw [quantP_one] at hpP
    have hdet : (rankMatrix 1 2 ζ).det ≠ 0 := by
      rw [Matrix.det_fin_one, rankMatrix_apply]
      intro h0
      have hpow : ζ ^ 2 = 1 := by simpa using sub_eq_zero.mp h0
      have hdvd : p ∣ 2 := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hpow
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  · have hle : (rankMatrix ℓ (quantM ℓ) ζ).rank ≤ ℓ := by
      simpa [Fintype.card_fin] using (rankMatrix ℓ (quantM ℓ) ζ).rank_le_card_width
    by_contra hne
    have hlt : (rankMatrix ℓ (quantM ℓ) ζ).rank < ℓ := lt_of_le_of_ne hle hne
    obtain ⟨t, ys, V, B, r, E, b, D, _, hB_pos, hB_le, hys_b, hys_mono, hys_complete,
        hD_monic, hD_deg, hE0, hb_pos, hD_fac, hBez⟩ :=
      exists_quantitative_bezout_of_rankDeficiency hℓ2 (le_refl (quantM ℓ))
    have hroots : ∀ i : Fin t,
        (minorPoly ℓ (ys i)).eval₂ (Int.castRingHom (AlgebraicClosure (ZMod q))) ζ = 0 := by
      intro i
      exact (rankMatrix_rank_lt_iff_forall_minorPoly_eq_zero ℓ (quantM ℓ) ζ).mp hlt
        (ys i) (fun r' ↦ (hys_b i r').1) (fun r' ↦ (hys_b i r').2) (hys_mono i)
    by_cases hqB : q ∣ B
    · have hy0 : ∃ i₀ : Fin t, ys i₀ = fun r' : Fin ℓ ↦ r'.1 + 2 :=
        hys_complete (fun r' ↦ r'.1 + 2)
          (fun r' ↦ ⟨by omega, by have := add_one_le_quantM hℓ; omega⟩)
          (fun a b hab ↦ Nat.add_lt_add_right hab 2)
      have hord_le := quantitativeExceptionalCharacteristics hB_pos hB_le hy0 hqB hζ0 hroots
      rw [hord, ← quantP_of_two_le hℓ2] at hord_le
      omega
    · have hp_le := quantitativeGoodCharacteristics hD_monic hD_deg hE0 hb_pos hD_fac hBez
        hqB hζ0 hroots hp hord
      have hdP := quantD_add_one_le_quantP hℓ2
      omega

/-- Quantitative `prop:uniformTorsionRank` for every row cutoff $M \ge M(\ell)$. -/
theorem uniformTorsionRank_quantitative_of_le {ℓ M : ℕ} (hℓ : 1 ≤ ℓ) (hM : quantM ℓ ≤ M)
    {p q : ℕ} (hp : Nat.Prime p) [Fact (Nat.Prime q)] (hpq : p ≠ q)
    (hpP : quantP ℓ < p) {ζ : AlgebraicClosure (ZMod q)} (hζ0 : ζ ≠ 0)
    (hord : orderOf ζ = p) :
    (rankMatrix ℓ M ζ).rank = ℓ :=
  rankMatrix_rank_eq_of_le hM ζ (uniformTorsionRank_quantitative hℓ hp hpq hpP hζ0 hord)

/-- Existential quantitative **Proposition (`prop:uniformTorsionRank`)** with explicit
$M(\ell) \le \exp(c_1 \ell \log \ell)$ and $P(\ell) \le \exp(\exp(c_2 \ell^2 \log \ell))$ growth
bounds for $\ell \ge 2$ (and $M(1) = P(1) = 2$). -/
theorem exists_uniformTorsionRank_quantitative :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        ∃ M P : ℕ, ℓ + 1 ≤ M ∧
          (2 ≤ ℓ → (M : ℝ) ≤ Real.exp (c₁ * (ℓ : ℝ) * Real.log ℓ)) ∧
          (2 ≤ ℓ → (P : ℝ) ≤ Real.exp (Real.exp (c₂ * (ℓ : ℝ) ^ 2 * Real.log ℓ))) ∧
          ∀ (p q : ℕ), Nat.Prime p → ∀ [Fact (Nat.Prime q)], p ≠ q → P < p →
            ∀ ζ : AlgebraicClosure (ZMod q), ζ ≠ 0 → orderOf ζ = p →
              (rankMatrix ℓ M ζ).rank = ℓ := by
  obtain ⟨c₁, hc₁, hM_growth⟩ := quantM_growth
  obtain ⟨c₂, hc₂, hP_growth⟩ := quantP_growth
  refine ⟨c₁, c₂, hc₁, hc₂, fun ℓ hℓ ↦ ⟨quantM ℓ, quantP ℓ, add_one_le_quantM hℓ,
    hM_growth ℓ, hP_growth ℓ, fun p q hp _ hpq hpP ζ hζ0 hord ↦
      uniformTorsionRank_quantitative hℓ hp hpq hpP hζ0 hord⟩⟩

end QuantitativeProposition

end Papers.arxiv_2610_12831
