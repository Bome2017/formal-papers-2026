module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiqi Cao, Huihua Gao, Sergey Kitaev,
   Yitian Li, "Counting permutations avoiding two flat partially ordered patterns",
   arXiv:2603.03474, https://arxiv.org/abs/2603.03474. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03474.FunctionalSystem

import Papers.arxiv_2603_03474.StankovaDecomp
import Mathlib.Tactic

/-!
# Generating Function System of Theorem 4.2 and Specialization at `v = 1`

Formalization of the full generating-function system of Theorem 4.2 of
`main.tex` — equations `\eqref{eq:5.2}` (`sepFlatLeftGF_eq`),
`\eqref{eq:5.3}` (`sepFlatRightGF_eq`), the combined functional equation
`sepFlatGF_eq_add_mul_evalV1`, the `v = 1` specialization `\eqref{eq:5.13}`–`\eqref{eq:5.16}`, and
the cleared-denominator/rational solution `sepFlatGF_rational_system` — for all `3 ≤ j` and
`3 ≤ \ell ≤ 5` (noting that the structural proof requires only `3 ≤ j` and `3 ≤ \ell ≤ 5`, which
is strictly stronger than `3 ≤ j, \ell ≤ 5`), proved under standard Lean axioms.

## Main declarations

- **Theorem 4.2 functional equations**: `sepFlatLeftGF_eq` (`\eqref{eq:5.2}`),
  `sepFlatRightGF_eq` (`\eqref{eq:5.3}`).
- **Assembled functional system**: `stankovaLeftP`, `stankovaLeftQ`, `stankovaRightP`,
  `stankovaRightQ`, `stankovaSysP`, `stankovaSysQ`, `sepFlatGF_eq_add_mul_evalV1`, and
  `sepFlatGF_rational_system`.
- **Specialization at `v = 1` (`\eqref{eq:5.13}`–`\eqref{eq:5.16}`)**:
  `seriesEvalV1_sepFlatLeftGF_zero`, `seriesEvalV1_sepFlatRightGF_zero`,
  `seriesEvalV1_sepFlatLeftGF_eq`, `seriesEvalV1_sepFlatRightGF_eq`,
  `seriesEvalV1_sepFlatGF_eq`.

## Source correspondence

Corresponds to `main.tex`, Section 4:
- Theorem~\ref{thm jll} (`\eqref{eq:5.2}`, `\eqref{eq:5.3}`): `sepFlatLeftGF_eq`,
  `sepFlatRightGF_eq`.
- Equations `\eqref{eq:5.13}`–`\eqref{eq:5.16}` and rational reduction:
  `seriesEvalV1_sepFlatGF_eq`, `seriesEvalV1_sepFlatLeftGF_eq`,
  `seriesEvalV1_sepFlatRightGF_eq`, `seriesEvalV1_sepFlatLeftGF_zero`,
  `sepFlatGF_rational_system`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03474

open Finset

/-! ### 1. Series Coefficient Helpers -/

section SeriesHelpers

private lemma coeff_C_mul_xInd_pow (c : CoeffPoly) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * xInd ^ k) = if n = k then c else 0 := by
  rw [xInd_def, PowerSeries.coeff_C_mul_X_pow]

private lemma coeff_C_mul_xInd_pow_mul (c : CoeffPoly) (k : ℕ) (f : StatSeries) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * xInd ^ k * f) =
      if k ≤ n then c * PowerSeries.coeff (n - k) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, xInd_def, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

private lemma coeff_evalV1_sepFlatGF_sub_one {j l d : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) :
    PowerSeries.coeff d (seriesEvalV1 (sepFlatGF j l) - 1) =
      if d = 0 then 0 else evalV1 (PowerSeries.coeff d (sepFlatGF j l)) := by
  rw [map_sub, seriesEvalV1_def, coeff_liftSeriesHom, PowerSeries.coeff_one]
  split_ifs with hd
  · subst hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_sepFlatGF hj hl, map_one, sub_self]
  · rw [sub_zero]

private lemma coeff_C_mul_xInd_pow_mul_sub {j l : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l)
    (c : CoeffPoly) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C c * xInd ^ k * (seriesEvalV1 (sepFlatGF j l) - 1)) =
      if k < n then c * evalV1 (PowerSeries.coeff (n - k) (sepFlatGF j l)) else 0 := by
  rw [coeff_C_mul_xInd_pow_mul, coeff_evalV1_sepFlatGF_sub_one hj hl]
  by_cases hkn : k < n
  · rw [ite_eq_left hkn, ite_eq_left (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right hkn]
    split_ifs with h1 h2
    · simp
    · omega
    · rfl

private lemma evalV1_evalVars (a b c d e f x : CoeffPoly) :
    evalV1 (evalVars a b c d e f x) =
      evalVars (evalV1 a) (evalV1 b) (evalV1 c) (evalV1 d) (evalV1 e) (evalV1 f) x := by
  have hhom : evalV1.comp (evalVars a b c d e f) =
      evalVars (evalV1 a) (evalV1 b) (evalV1 c) (evalV1 d) (evalV1 e) (evalV1 f) := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ ?_
    fin_cases i <;> simp [evalVars_def]
  exact RingHom.congr_fun hhom x

end SeriesHelpers

/-! ### 2. Generating-Function Identities of Theorem 4.2 (`\eqref{eq:5.2}` & `\eqref{eq:5.3}`) -/

section TheoremFourTwo

/-- Stankova Case 1 inhomogeneous part (`P`-term of `f_{j,\ell,i}`). -/
noncomputable def stankovaLeftP (j l i : ℕ) : StatSeries :=
  PowerSeries.C (varP * varQ * varU * varV) * xInd *
    ∑ a ∈ Finset.Icc 1 (l - 3),
      PowerSeries.C (evalVars varP varQ varU 1 varS 1 (UPoly j i a)) * xInd ^ a *
        (PowerSeries.C (evalVars varP varQ 1 varV varS varT (VPoly l a i)) * xInd ^ i)

/-- Stankova Case 1 `F_{j,\ell}(v=1)-1` coefficient (`Q`-term of `f_{j,\ell,i}`). -/
noncomputable def stankovaLeftQ (j l i : ℕ) : StatSeries :=
  PowerSeries.C (varP ^ 2 * varQ * varU * varV) * xInd *
    ∑ a ∈ Finset.Icc 1 (l - 3),
      PowerSeries.C (evalVars varP varQ varU 1 1 1 (UPoly j i a)) * xInd ^ a *
        (PowerSeries.C (evalVars varP varQ 1 varV 1 varT (VPoly l a i)) * xInd ^ i)

/-- Stankova Case 2 inhomogeneous part (`P`-term of `g_{j,\ell,i}`). -/
noncomputable def stankovaRightP (j l i : ℕ) : StatSeries :=
  PowerSeries.C (varQ * varU * varV * varS) * xInd *
      (PowerSeries.C (evalVars varP varQ 1 varV varS varT (WPoly l i)) * xInd ^ i) +
    ∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
      PowerSeries.C (varP * varQ ^ 2 * varU * varV) * xInd *
          (PowerSeries.C (evalVars varP varQ 1 varV 1 1 (XPoly h)) * xInd ^ h) *
        ∑ m ∈ Finset.Icc 1 (l - h - 3),
          PowerSeries.C (evalVars varP varQ varU 1 varS 1 (ZPoly j i h m)) * xInd ^ m *
            (PowerSeries.C (evalVars varP varQ 1 varV varS varT (YPoly l m h (i - h))) *
              xInd ^ (i - h))

/-- Stankova Case 2 `F_{j,\ell}(v=1)-1` coefficient (`Q`-term of `g_{j,\ell,i}`). -/
noncomputable def stankovaRightQ (j l i : ℕ) : StatSeries :=
  PowerSeries.C (varP * varQ * varU * varV) * xInd *
      (PowerSeries.C (evalVars varP varQ 1 varV 1 varT (WPoly l i)) * xInd ^ i) +
    ∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
      PowerSeries.C (varP ^ 2 * varQ ^ 2 * varU * varV) * xInd *
          (PowerSeries.C (evalVars varP varQ 1 varV 1 1 (XPoly h)) * xInd ^ h) *
        ∑ m ∈ Finset.Icc 1 (l - h - 3),
          PowerSeries.C (evalVars varP varQ varU 1 1 1 (ZPoly j i h m)) * xInd ^ m *
            (PowerSeries.C (evalVars varP varQ 1 varV 1 varT (YPoly l m h (i - h))) *
              xInd ^ (i - h))

theorem stankovaLeftP_def (j l i : ℕ) :
    stankovaLeftP j l i =
      PowerSeries.C (varP * varQ * varU * varV) * xInd *
        ∑ a ∈ Finset.Icc 1 (l - 3),
          PowerSeries.C (evalVars varP varQ varU 1 varS 1 (UPoly j i a)) * xInd ^ a *
            (PowerSeries.C (evalVars varP varQ 1 varV varS varT (VPoly l a i)) * xInd ^ i) := rfl

theorem stankovaLeftQ_def (j l i : ℕ) :
    stankovaLeftQ j l i =
      PowerSeries.C (varP ^ 2 * varQ * varU * varV) * xInd *
        ∑ a ∈ Finset.Icc 1 (l - 3),
          PowerSeries.C (evalVars varP varQ varU 1 1 1 (UPoly j i a)) * xInd ^ a *
            (PowerSeries.C (evalVars varP varQ 1 varV 1 varT (VPoly l a i)) * xInd ^ i) := rfl

theorem stankovaRightP_def (j l i : ℕ) :
    stankovaRightP j l i =
      PowerSeries.C (varQ * varU * varV * varS) * xInd *
          (PowerSeries.C (evalVars varP varQ 1 varV varS varT (WPoly l i)) * xInd ^ i) +
        ∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
          PowerSeries.C (varP * varQ ^ 2 * varU * varV) * xInd *
              (PowerSeries.C (evalVars varP varQ 1 varV 1 1 (XPoly h)) * xInd ^ h) *
            ∑ m ∈ Finset.Icc 1 (l - h - 3),
              PowerSeries.C (evalVars varP varQ varU 1 varS 1 (ZPoly j i h m)) * xInd ^ m *
                (PowerSeries.C (evalVars varP varQ 1 varV varS varT (YPoly l m h (i - h))) *
                  xInd ^ (i - h)) := rfl

theorem stankovaRightQ_def (j l i : ℕ) :
    stankovaRightQ j l i =
      PowerSeries.C (varP * varQ * varU * varV) * xInd *
          (PowerSeries.C (evalVars varP varQ 1 varV 1 varT (WPoly l i)) * xInd ^ i) +
        ∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
          PowerSeries.C (varP ^ 2 * varQ ^ 2 * varU * varV) * xInd *
              (PowerSeries.C (evalVars varP varQ 1 varV 1 1 (XPoly h)) * xInd ^ h) *
            ∑ m ∈ Finset.Icc 1 (l - h - 3),
              PowerSeries.C (evalVars varP varQ varU 1 1 1 (ZPoly j i h m)) * xInd ^ m *
                (PowerSeries.C (evalVars varP varQ 1 varV 1 varT (YPoly l m h (i - h))) *
                  xInd ^ (i - h)) := rfl

private lemma coeff_stankovaLeftP (j l i n : ℕ) :
    PowerSeries.coeff n (stankovaLeftP j l i) =
      ∑ a ∈ Finset.Icc 1 (l - 3),
        if n = a + i + 1 then
          varP * varQ * varU * varV *
            evalVars varP varQ varU 1 varS 1 (UPoly j i a) *
            evalVars varP varQ 1 varV varS varT (VPoly l a i)
        else 0 := by
  rw [stankovaLeftP_def, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm :
      PowerSeries.C (varP * varQ * varU * varV) * xInd *
          (PowerSeries.C (evalVars varP varQ varU 1 varS 1 (UPoly j i a)) * xInd ^ a *
            (PowerSeries.C (evalVars varP varQ 1 varV varS varT (VPoly l a i)) * xInd ^ i)) =
        PowerSeries.C (varP * varQ * varU * varV *
          evalVars varP varQ varU 1 varS 1 (UPoly j i a) *
          evalVars varP varQ 1 varV varS varT (VPoly l a i)) * xInd ^ (a + i + 1) := by
    simp only [map_mul, pow_add, pow_one]; ring
  rw [hterm, coeff_C_mul_xInd_pow]

private lemma coeff_stankovaLeftQ_mul {j l i : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) (n : ℕ) :
    PowerSeries.coeff n (stankovaLeftQ j l i * (seriesEvalV1 (sepFlatGF j l) - 1)) =
      ∑ a ∈ Finset.Icc 1 (l - 3),
        if a + i + 1 < n then
          varP ^ 2 * varQ * varU * varV *
            evalVars varP varQ varU 1 1 1 (UPoly j i a) *
            evalVars varP varQ 1 varV 1 varT (VPoly l a i) *
            evalV1 (PowerSeries.coeff (n - (a + i + 1)) (sepFlatGF j l))
        else 0 := by
  rw [stankovaLeftQ_def, Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hterm :
      PowerSeries.C (varP ^ 2 * varQ * varU * varV) * xInd *
          (PowerSeries.C (evalVars varP varQ varU 1 1 1 (UPoly j i a)) * xInd ^ a *
            (PowerSeries.C (evalVars varP varQ 1 varV 1 varT (VPoly l a i)) * xInd ^ i)) =
        PowerSeries.C (varP ^ 2 * varQ * varU * varV *
          evalVars varP varQ varU 1 1 1 (UPoly j i a) *
          evalVars varP varQ 1 varV 1 varT (VPoly l a i)) * xInd ^ (a + i + 1) := by
    simp only [map_mul, pow_add, pow_one]; ring
  rw [hterm, coeff_C_mul_xInd_pow_mul_sub hj hl]

private lemma coeff_stankovaRightP (j l i n : ℕ) :
    PowerSeries.coeff n (stankovaRightP j l i) =
      (if n = i + 1 then
        varQ * varU * varV * varS * evalVars varP varQ 1 varV varS varT (WPoly l i)
      else 0) +
      ∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
        ∑ m ∈ Finset.Icc 1 (l - h - 3),
          if n = m + i + 1 then
            varP * varQ ^ 2 * varU * varV *
              evalVars varP varQ 1 varV 1 1 (XPoly h) *
              evalVars varP varQ varU 1 varS 1 (ZPoly j i h m) *
              evalVars varP varQ 1 varV varS varT (YPoly l m h (i - h))
          else 0 := by
  rw [stankovaRightP_def, map_add, map_sum]
  congr 1
  · have hterm :
        PowerSeries.C (varQ * varU * varV * varS) * xInd *
            (PowerSeries.C (evalVars varP varQ 1 varV varS varT (WPoly l i)) * xInd ^ i) =
          PowerSeries.C (varQ * varU * varV * varS *
            evalVars varP varQ 1 varV varS varT (WPoly l i)) * xInd ^ (i + 1) := by
      simp only [map_mul, pow_add, pow_one]; ring
    rw [hterm, coeff_C_mul_xInd_pow]
  · refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hh' := Finset.mem_Icc.mp hh
    have hhi : h ≤ i := le_trans hh'.2 (le_trans (min_le_left _ _) (Nat.sub_le _ _))
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : 1 + h + m + (i - h) = m + i + 1 := by omega
    have hterm :
        PowerSeries.C (varP * varQ ^ 2 * varU * varV) * xInd *
            (PowerSeries.C (evalVars varP varQ 1 varV 1 1 (XPoly h)) * xInd ^ h) *
            (PowerSeries.C (evalVars varP varQ varU 1 varS 1 (ZPoly j i h m)) * xInd ^ m *
              (PowerSeries.C (evalVars varP varQ 1 varV varS varT (YPoly l m h (i - h))) *
                xInd ^ (i - h))) =
          PowerSeries.C (varP * varQ ^ 2 * varU * varV *
            evalVars varP varQ 1 varV 1 1 (XPoly h) *
            evalVars varP varQ varU 1 varS 1 (ZPoly j i h m) *
            evalVars varP varQ 1 varV varS varT (YPoly l m h (i - h))) * xInd ^ (m + i + 1) := by
      rw [← hexp]
      simp only [map_mul, pow_add, pow_one]; ring
    rw [hterm, coeff_C_mul_xInd_pow]

private lemma coeff_stankovaRightQ_mul {j l i : ℕ} (hj : 1 ≤ j) (hl : 1 ≤ l) (n : ℕ) :
    PowerSeries.coeff n (stankovaRightQ j l i * (seriesEvalV1 (sepFlatGF j l) - 1)) =
      (if i + 1 < n then
        varP * varQ * varU * varV *
          evalVars varP varQ 1 varV 1 varT (WPoly l i) *
          evalV1 (PowerSeries.coeff (n - (i + 1)) (sepFlatGF j l))
      else 0) +
      ∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
        ∑ m ∈ Finset.Icc 1 (l - h - 3),
          if m + i + 1 < n then
            varP ^ 2 * varQ ^ 2 * varU * varV *
              evalVars varP varQ 1 varV 1 1 (XPoly h) *
              evalVars varP varQ varU 1 1 1 (ZPoly j i h m) *
              evalVars varP varQ 1 varV 1 varT (YPoly l m h (i - h)) *
              evalV1 (PowerSeries.coeff (n - (m + i + 1)) (sepFlatGF j l))
          else 0 := by
  rw [stankovaRightQ_def, add_mul, map_add, Finset.sum_mul, map_sum]
  congr 1
  · have hterm :
        PowerSeries.C (varP * varQ * varU * varV) * xInd *
            (PowerSeries.C (evalVars varP varQ 1 varV 1 varT (WPoly l i)) * xInd ^ i) =
          PowerSeries.C (varP * varQ * varU * varV *
            evalVars varP varQ 1 varV 1 varT (WPoly l i)) * xInd ^ (i + 1) := by
      simp only [map_mul, pow_add, pow_one]; ring
    rw [hterm, coeff_C_mul_xInd_pow_mul_sub hj hl]
  · refine Finset.sum_congr rfl fun h hh ↦ ?_
    have hh' := Finset.mem_Icc.mp hh
    have hhi : h ≤ i := le_trans hh'.2 (le_trans (min_le_left _ _) (Nat.sub_le _ _))
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : 1 + h + m + (i - h) = m + i + 1 := by omega
    have hterm :
        PowerSeries.C (varP ^ 2 * varQ ^ 2 * varU * varV) * xInd *
            (PowerSeries.C (evalVars varP varQ 1 varV 1 1 (XPoly h)) * xInd ^ h) *
            (PowerSeries.C (evalVars varP varQ varU 1 1 1 (ZPoly j i h m)) * xInd ^ m *
              (PowerSeries.C (evalVars varP varQ 1 varV 1 varT (YPoly l m h (i - h))) *
                xInd ^ (i - h))) =
          PowerSeries.C (varP ^ 2 * varQ ^ 2 * varU * varV *
            evalVars varP varQ 1 varV 1 1 (XPoly h) *
            evalVars varP varQ varU 1 1 1 (ZPoly j i h m) *
            evalVars varP varQ 1 varV 1 varT (YPoly l m h (i - h))) * xInd ^ (m + i + 1) := by
      rw [← hexp]
      simp only [map_mul, pow_add, pow_one]; ring
    rw [hterm, coeff_C_mul_xInd_pow_mul_sub hj hl]

/-- Case 1 functional equation for `f_{j,\ell,i}` with `3 ≤ j`, `3 ≤ \ell ≤ 5`, `1 ≤ i ≤ j - 2`. -/
theorem sepFlatLeftGF_eq {j l i : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) :
    sepFlatLeftGF j l i =
      stankovaLeftP j l i + stankovaLeftQ j l i * (seriesEvalV1 (sepFlatGF j l) - 1) := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [sepFlatLeftGF_def, coeff_permGF_filter, sum_filter_sepFlatLeftPred_eq hj3 hl3 hl5 hi1 hij n,
    map_add, coeff_stankovaLeftP, coeff_stankovaLeftQ_mul (by omega) (by omega)]

/-- Case 2 functional equation for `g_{j,\ell,i}` with `3 ≤ j`, `3 ≤ \ell ≤ 5`, `1 ≤ i ≤ j - 2`. -/
theorem sepFlatRightGF_eq {j l i : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) :
    sepFlatRightGF j l i =
      stankovaRightP j l i + stankovaRightQ j l i * (seriesEvalV1 (sepFlatGF j l) - 1) := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [sepFlatRightGF_def, coeff_permGF_filter,
    sum_filter_sepFlatRightPred_eq hj3 hl3 hl5 hi1 hij n, map_add, coeff_stankovaRightP,
    coeff_stankovaRightQ_mul (by omega) (by omega)]
  ring

/-- Assembled inhomogeneous part `P_{j,\ell}` of the Stankova functional system. -/
noncomputable def stankovaSysP (j l : ℕ) : StatSeries :=
  1 + PowerSeries.C (varU * varV * varS * varT) * xInd +
    ∑ i ∈ Finset.Icc 1 (j - 2), (stankovaLeftP j l i + stankovaRightP j l i)

/-- Assembled linear kernel `Q_{j,\ell}` multiplying `F_{j,\ell}(v=1) - 1`. -/
noncomputable def stankovaSysQ (j l : ℕ) : StatSeries :=
  PowerSeries.C (varP * varU * varV * varT) * xInd +
    ∑ i ∈ Finset.Icc 1 (j - 2), (stankovaLeftQ j l i + stankovaRightQ j l i)

theorem stankovaSysP_def (j l : ℕ) :
    stankovaSysP j l =
      1 + PowerSeries.C (varU * varV * varS * varT) * xInd +
        ∑ i ∈ Finset.Icc 1 (j - 2), (stankovaLeftP j l i + stankovaRightP j l i) := rfl

theorem stankovaSysQ_def (j l : ℕ) :
    stankovaSysQ j l =
      PowerSeries.C (varP * varU * varV * varT) * xInd +
        ∑ i ∈ Finset.Icc 1 (j - 2), (stankovaLeftQ j l i + stankovaRightQ j l i) := rfl

/-- Constant term of `seriesEvalV1 (stankovaSysQ j l)` is `0`. -/
@[simp, grind =] theorem constantCoeff_seriesEvalV1_stankovaSysQ (j l : ℕ) :
    PowerSeries.constantCoeff (seriesEvalV1 (stankovaSysQ j l)) = 0 := by
  simp only [stankovaSysQ_def, stankovaLeftQ_def, stankovaRightQ_def, map_add, map_mul, map_sum,
    seriesEvalV1_X]
  simp [xInd_def]

/-- Assembled Stankova functional equation
`F_{j,\ell} = P_{j,\ell} + Q_{j,\ell} (F_{j,\ell}(v=1) - 1)` for `3 ≤ j` and `3 ≤ \ell ≤ 5`. -/
theorem sepFlatGF_eq_add_mul_evalV1 {j l : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5) :
    sepFlatGF j l =
      stankovaSysP j l + stankovaSysQ j l * (seriesEvalV1 (sepFlatGF j l) - 1) := by
  conv_lhs => rw [sepFlatGF_eq_one_add_sum (by omega) (by omega)]
  have hIcc : Finset.Icc 0 (j - 2) = insert 0 (Finset.Icc 1 (j - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  rw [sepFlatLeftGF_zero (by omega) (by omega), sepFlatRightGF_zero, add_zero]
  have hsum :
      (∑ i ∈ Finset.Icc 1 (j - 2), (sepFlatLeftGF j l i + sepFlatRightGF j l i)) =
        (∑ i ∈ Finset.Icc 1 (j - 2), (stankovaLeftP j l i + stankovaRightP j l i)) +
          (∑ i ∈ Finset.Icc 1 (j - 2), (stankovaLeftQ j l i + stankovaRightQ j l i)) *
            (seriesEvalV1 (sepFlatGF j l) - 1) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, hij⟩ := Finset.mem_Icc.mp hi
    rw [sepFlatLeftGF_eq hj3 hl3 hl5 hi1 hij, sepFlatRightGF_eq hj3 hl3 hl5 hi1 hij]
    ring
  rw [hsum, stankovaSysP_def, stankovaSysQ_def]
  ring

/-- Cleared-denominator and rational representation of `F_{j,\ell}` for `3 ≤ j`, `3 ≤ \ell ≤ 5`
from the `v = 1` specialization of the Stankova functional system. -/
theorem sepFlatGF_rational_system {j l : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5) :
    let D := seriesEvalV1 (stankovaSysQ j l) - 1
    let N := D * stankovaSysP j l + stankovaSysQ j l * (1 - seriesEvalV1 (stankovaSysP j l))
    D * sepFlatGF j l = N ∧ sepFlatGF j l = N * PowerSeries.invOfUnit D (-1) :=
  solve_functional_eq_of_evalV1 (sepFlatGF_eq_add_mul_evalV1 hj3 hl3 hl5) rfl rfl
    (by simp)

end TheoremFourTwo

/-! ### 3. Specialization at `v = 1` (`\eqref{eq:5.13}`--`\eqref{eq:5.16}`) -/

section SpecializationAtV1

/-- Initial condition at `v = 1`:
`f_{j,\ell,0}(v=1) = u s t x + p u t x (F_{j,\ell}(v=1) - 1)` for `j, \ell ≥ 2`. -/
theorem seriesEvalV1_sepFlatLeftGF_zero {j l : ℕ} (hj : 2 ≤ j) (hl : 2 ≤ l) :
    seriesEvalV1 (sepFlatLeftGF j l 0) =
      PowerSeries.C (varU * varS * varT) * xInd +
        PowerSeries.C (varP * varU * varT) * xInd * (seriesEvalV1 (sepFlatGF j l) - 1) := by
  have h := congrArg seriesEvalV1 (sepFlatLeftGF_zero hj hl)
  simpa only [map_add, map_mul, map_sub, map_one, seriesEvalV1_C, seriesEvalV1_X,
    seriesEvalV1_seriesEvalV1, evalV1_varP, evalV1_varU, evalV1_varV, evalV1_varS,
    evalV1_varT, mul_one, one_mul] using h

/-- Initial condition at `v = 1`: `g_{j,\ell,0}(v=1) = 0`. -/
theorem seriesEvalV1_sepFlatRightGF_zero (j l : ℕ) :
    seriesEvalV1 (sepFlatRightGF j l 0) = 0 := by
  rw [sepFlatRightGF_zero, map_zero]

/-- Specialization of the total generating function at `v = 1`:
`F_{j,\ell}(v=1) = 1 + ∑_{i=0}^{j-2} (f_{j,\ell,i}(v=1) + g_{j,\ell,i}(v=1))`
for `j, \ell ≥ 2`. -/
theorem seriesEvalV1_sepFlatGF_eq {j l : ℕ} (hj : 2 ≤ j) (hl : 2 ≤ l) :
    seriesEvalV1 (sepFlatGF j l) =
      1 + ∑ i ∈ Finset.Icc 0 (j - 2),
        (seriesEvalV1 (sepFlatLeftGF j l i) + seriesEvalV1 (sepFlatRightGF j l i)) := by
  have h := congrArg seriesEvalV1 (sepFlatGF_eq_one_add_sum hj hl)
  simpa only [map_add, map_one, map_sum] using h

/-- Case 1 functional equation specialized at `v = 1` for `3 ≤ j`, `3 ≤ \ell ≤ 5`,
`1 ≤ i ≤ j - 2`. -/
theorem seriesEvalV1_sepFlatLeftGF_eq {j l i : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) :
    seriesEvalV1 (sepFlatLeftGF j l i) =
      PowerSeries.C (varP * varQ * varU) * xInd *
          (∑ a ∈ Finset.Icc 1 (l - 3),
            PowerSeries.C (evalVars varP varQ varU 1 varS 1 (UPoly j i a)) * xInd ^ a *
              (PowerSeries.C (evalVars varP varQ 1 1 varS varT (VPoly l a i)) * xInd ^ i)) +
        PowerSeries.C (varP ^ 2 * varQ * varU) * xInd *
          (∑ a ∈ Finset.Icc 1 (l - 3),
            PowerSeries.C (evalVars varP varQ varU 1 1 1 (UPoly j i a)) * xInd ^ a *
              (PowerSeries.C (evalVars varP varQ 1 1 1 varT (VPoly l a i)) * xInd ^ i)) *
          (seriesEvalV1 (sepFlatGF j l) - 1) := by
  have h := congrArg seriesEvalV1 (sepFlatLeftGF_eq hj3 hl3 hl5 hi1 hij)
  simpa only [stankovaLeftP_def, stankovaLeftQ_def, map_add, map_mul, map_sub, map_one, map_pow,
    map_sum, seriesEvalV1_C, seriesEvalV1_X, seriesEvalV1_seriesEvalV1, evalV1_evalVars,
    evalV1_varP, evalV1_varQ, evalV1_varU, evalV1_varV, evalV1_varS, evalV1_varT, mul_one] using h

/-- Case 2 functional equation specialized at `v = 1` for `3 ≤ j`, `3 ≤ \ell ≤ 5`,
`1 ≤ i ≤ j - 2`. -/
theorem seriesEvalV1_sepFlatRightGF_eq {j l i : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    (hi1 : 1 ≤ i) (hij : i ≤ j - 2) :
    seriesEvalV1 (sepFlatRightGF j l i) =
      PowerSeries.C (varQ * varU * varS) * xInd *
          (PowerSeries.C (evalVars varP varQ 1 1 varS varT (WPoly l i)) * xInd ^ i) +
        (∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
          PowerSeries.C (varP * varQ ^ 2 * varU) * xInd *
              (PowerSeries.C (evalVars varP varQ 1 1 1 1 (XPoly h)) * xInd ^ h) *
            ∑ m ∈ Finset.Icc 1 (l - h - 3),
              PowerSeries.C (evalVars varP varQ varU 1 varS 1 (ZPoly j i h m)) * xInd ^ m *
                (PowerSeries.C (evalVars varP varQ 1 1 varS varT (YPoly l m h (i - h))) *
                  xInd ^ (i - h))) +
        (PowerSeries.C (varP * varQ * varU) * xInd *
            (PowerSeries.C (evalVars varP varQ 1 1 1 varT (WPoly l i)) * xInd ^ i) +
          ∑ h ∈ Finset.Icc 1 (min (i - 1) (l - 4)),
            PowerSeries.C (varP ^ 2 * varQ ^ 2 * varU) * xInd *
                (PowerSeries.C (evalVars varP varQ 1 1 1 1 (XPoly h)) * xInd ^ h) *
              ∑ m ∈ Finset.Icc 1 (l - h - 3),
                PowerSeries.C (evalVars varP varQ varU 1 1 1 (ZPoly j i h m)) * xInd ^ m *
                  (PowerSeries.C (evalVars varP varQ 1 1 1 varT (YPoly l m h (i - h))) *
                    xInd ^ (i - h))) *
          (seriesEvalV1 (sepFlatGF j l) - 1) := by
  have h := congrArg seriesEvalV1 (sepFlatRightGF_eq hj3 hl3 hl5 hi1 hij)
  simpa only [stankovaRightP_def, stankovaRightQ_def, map_add, map_mul, map_sub, map_one, map_pow,
    map_sum, seriesEvalV1_C, seriesEvalV1_X, seriesEvalV1_seriesEvalV1, evalV1_evalVars,
    evalV1_varP, evalV1_varQ, evalV1_varU, evalV1_varV, evalV1_varS, evalV1_varT, mul_one] using h

end SpecializationAtV1

end Papers.arxiv_2603_03474
