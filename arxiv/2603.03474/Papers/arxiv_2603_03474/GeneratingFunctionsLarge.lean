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

public import Papers.arxiv_2603_03474.StankovaSystem
public import Papers.arxiv_2603_03474.SparsePoly7

import Mathlib.Tactic

/-!
# Explicit Generating Functions for `F_{4,5}` and `F_{5,5}`

Formalization of the explicit rational generating functions for separable permutations avoiding
`(P_4, \widetilde{P}_5)` (Theorem~\ref{45-thm} and its univariate corollary) and `(P_5,
\widetilde{P}_5)` (Theorem~\ref{55-thm} and its repaired univariate corollary), together with
Lean counterexamples refuting the two discrepancies in the final corollary of Section 5.6 of
`main.tex`, proved under standard Lean axioms.

## Main declarations

- **Six-statistic rational formula for `(4, 5)` and `(5, 4)`**: `polyFi`, `polyFj`,
  `constantCoeff_polyFj`, `sepFlatGF_four_five`, `sepFlatGF_five_four`.
- **Univariate g.f. for `(4, 5)`**: `sepFlatCountGF_four_five`, `sepFlatCountGF_five_four`,
  `sepFlatCountGF_four_five_coeffs`.
- **Six-statistic rational formula for `(5, 5)`**: `polyFm`, `polyF1to5`,
  `constantCoeff_polyFm`, `sepFlatGF_five_five`.
- **Repaired univariate g.f. for `(5, 5)` and erratum disproofs**: `sepFlatCountGF_five_five`,
  `sepFlatCountGF_five_five_coeffs`, `card_sepFlatPred_four_five_four`,
  `card_sepFlatPred_five_five_four`, `card_sepFlatPred_five_five_five`,
  `cor512_disproof_four_five`, `cor512_disproof_five_five_coeffs`,
  `cor512_disproof_invOfUnit_coeffs`.

## Source correspondence

Corresponds to `main.tex`, Sections 5.5--5.6:
- Theorem~\ref{45-thm} (`L1905`--`1938`): `polyFi`, `polyFj`, `constantCoeff_polyFj`,
  `sepFlatGF_four_five`.
- Section 5.5 univariate corollary (`L2030`--`2039`): `sepFlatCountGF_four_five`,
  `sepFlatCountGF_four_five_coeffs`.
- Theorem~\ref{55-thm} (`L2041`--`2124`): `polyFm`, `polyF1to5`, `constantCoeff_polyFm`,
  `sepFlatGF_five_five`.
- Repaired Section 5.6 univariate corollary (`L2247`--`2255`): `sepFlatCountGF_five_five`,
  `sepFlatCountGF_five_five_coeffs`.

## Formalization Notes

In `main.tex` (`arXiv:2603.03474`, Section 5.6, `L2247`--`2252`),
the final corollary contains two discrepancies:
1. It states a formula for `F_{4,5}(x)` instead of `F_{5,5}(x)` (its proof specializes
   Theorem~\ref{55-thm}, which determines `F_{5,5}(x)`). Indeed,
   `|S_4(2413, 3142, P_4, \widetilde{P}_5)| = 16 \neq 22` (`card_sepFlatPred_four_five_four`,
   `cor512_disproof_four_five`).
2. Even for `F_{5,5}(x) = (1 - x - x^2 - 3 x^3 - 11 x^4 - 7 x^5 - x^6)^{-1}`, its truncated
   Taylor expansion reports `58 x^5 + 137 x^6 + 385 x^7` instead of the actual expansion
   `52 x^5 + 122 x^6 + 321 x^7` (`sepFlatCountGF_five_five_coeffs`,
   `cor512_disproof_five_five_coeffs`, `cor512_disproof_invOfUnit_coeffs`).
-/

@[expose] public section

namespace Papers.arxiv_2603_03474

open Finset

/-! ### 1. Initial Coefficient `SparsePoly7` Bridge for `(4, 5)` and `(5, 5)` -/

section SparseSystemBridge

private lemma sepBotGF_two_eq_idPermSeries : sepBotGF 2 = idPermSeries := by
  rw [sepBotGF_def]
  refine permGF_eq_idPermSeries fun n σ ↦ ?_
  rw [sepBotPred_def]
  constructor
  · rintro ⟨_, hbot⟩
    have hle : ∀ i : Fin n, i.val ≤ (σ i).val := fun i ↦ by
      have hi := (avoidsPOP_flatBotPOP_iff_le_sub le_rfl σ).mp hbot i
      omega
    have hsum : ∑ i : Fin n, i.val = ∑ i : Fin n, (σ i).val :=
      (Equiv.sum_comp σ (fun i : Fin n ↦ i.val)).symm
    have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), i.val = (σ i).val :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle i).mp hsum
    ext i
    exact (heq i (Finset.mem_univ i)).symm
  · rintro rfl
    have h := (sepFlatPred_def 2 2 n 1).mp ((sepFlatPred_two_right_iff le_rfl 1).mpr rfl)
    exact ⟨h.1, h.2.2⟩

private lemma sepBotCoeff_two_three :
    sepBotCoeff 2 3 = varP ^ 2 * varU ^ 3 * varV * varS * varT ^ 3 := by
  rw [sepBotCoeff_def, sepBotGF_two_eq_idPermSeries, coeff_idPermSeries]
  simp

private lemma evalVars_varU1 (c : CoeffPoly) :
    evalVars varP varQ 1 varV varS varT c = evalU1 c := rfl

private lemma evalVars_varVT1 (c : CoeffPoly) :
    evalVars varP varQ varU 1 varS 1 c = evalT1 (evalV1 c) := by
  have h : evalVars varP varQ varU 1 varS 1 = evalT1.comp evalV1 := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ ?_
    fin_cases i <;> simp [evalVars_def, evalT1_def, evalV1_def, varP_def, varQ_def, varU_def,
      varV_def, varS_def, varT_def]
  exact RingHom.congr_fun h c

private lemma evalVars_varVST1 (c : CoeffPoly) :
    evalVars varP varQ varU 1 1 1 c = evalT1 (evalS1 (evalV1 c)) := by
  have h : evalVars varP varQ varU 1 1 1 = evalT1.comp (evalS1.comp evalV1) := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ ?_
    fin_cases i <;> simp [evalVars_def, evalT1_def, evalS1_def, evalV1_def, varP_def, varQ_def,
      varU_def, varV_def, varS_def, varT_def]
  exact RingHom.congr_fun h c

private lemma evalVars_varUS1 (c : CoeffPoly) :
    evalVars varP varQ 1 varV 1 varT c = evalS1 (evalU1 c) := by
  have h : evalVars varP varQ 1 varV 1 varT = evalS1.comp evalU1 := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ ?_
    fin_cases i <;> simp [evalVars_def, evalS1_def, evalU1_def, varP_def, varQ_def, varU_def,
      varV_def, varS_def, varT_def]
  exact RingHom.congr_fun h c

private lemma evalVars_varUST1 (c : CoeffPoly) :
    evalVars varP varQ 1 varV 1 1 c = evalT1 (evalS1 (evalU1 c)) := by
  have h : evalVars varP varQ 1 varV 1 1 = evalT1.comp (evalS1.comp evalU1) := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ ?_
    fin_cases i <;> simp [evalVars_def, evalT1_def, evalS1_def, evalU1_def, varP_def, varQ_def,
      varU_def, varV_def, varS_def, varT_def]
  exact RingHom.congr_fun h c

private lemma series_evalVars_U1 {c : CoeffPoly} {A : SparsePoly7}
    (h : PowerSeries.C c = A.toSeries) :
    PowerSeries.C (evalVars varP varQ 1 varV varS varT c) = A.evalU1.toSeries := by
  rw [evalVars_varU1, ← seriesEvalU1_C, h, SparsePoly7.toSeries_evalU1]

private lemma series_evalVars_VT1 {c : CoeffPoly} {A : SparsePoly7}
    (h : PowerSeries.C c = A.toSeries) :
    PowerSeries.C (evalVars varP varQ varU 1 varS 1 c) = A.evalV1.evalT1.toSeries := by
  rw [evalVars_varVT1, ← seriesEvalT1_C, ← seriesEvalV1_C, h,
    ← SparsePoly7.toSeries_evalV1, ← SparsePoly7.toSeries_evalT1]

private lemma series_evalVars_VST1 {c : CoeffPoly} {A : SparsePoly7}
    (h : PowerSeries.C c = A.toSeries) :
    PowerSeries.C (evalVars varP varQ varU 1 1 1 c) = A.evalV1.evalS1.evalT1.toSeries := by
  rw [evalVars_varVST1, ← seriesEvalT1_C, ← seriesEvalS1_C, ← seriesEvalV1_C, h,
    ← SparsePoly7.toSeries_evalV1, ← SparsePoly7.toSeries_evalS1, ← SparsePoly7.toSeries_evalT1]

private lemma series_evalVars_US1 {c : CoeffPoly} {A : SparsePoly7}
    (h : PowerSeries.C c = A.toSeries) :
    PowerSeries.C (evalVars varP varQ 1 varV 1 varT c) = A.evalU1.evalS1.toSeries := by
  rw [evalVars_varUS1, ← seriesEvalS1_C, ← seriesEvalU1_C, h,
    ← SparsePoly7.toSeries_evalU1, ← SparsePoly7.toSeries_evalS1]

private lemma series_evalVars_UST1 {c : CoeffPoly} {A : SparsePoly7}
    (h : PowerSeries.C c = A.toSeries) :
    PowerSeries.C (evalVars varP varQ 1 varV 1 1 c) = A.evalU1.evalS1.evalT1.toSeries := by
  rw [evalVars_varUST1, ← seriesEvalT1_C, ← seriesEvalS1_C, ← seriesEvalU1_C, h,
    ← SparsePoly7.toSeries_evalU1, ← SparsePoly7.toSeries_evalS1, ← SparsePoly7.toSeries_evalT1]

private def m6 (p q u v s t : ℕ) : SparsePoly7 :=
  SparsePoly7.monom 1 0 p q u v s t

private lemma toSeries_m6 (p q u v s t : ℕ) :
    (m6 p q u v s t).toSeries =
      PowerSeries.C (varP ^ p * varQ ^ q * varU ^ u * varV ^ v * varS ^ s * varT ^ t) := by
  simp [m6, monomial6_def]

private def spM1 : SparsePoly7 := m6 0 0 1 1 1 1
private def spM2a : SparsePoly7 := m6 1 0 2 1 1 2
private def spM2 : SparsePoly7 := m6 1 0 2 1 1 2 + m6 0 1 1 2 2 1
private def spM3_2 : SparsePoly7 := m6 2 0 3 1 1 3
private def spM3_3 : SparsePoly7 :=
  m6 1 1 1 2 2 2 + m6 1 1 2 1 2 2 + m6 1 1 2 2 1 2 + m6 2 0 3 1 1 3
private def spM3_4 : SparsePoly7 :=
  m6 2 0 3 1 1 3 + m6 1 1 2 2 1 2 + m6 1 1 2 1 2 2 + m6 1 1 2 2 2 1 +
    m6 1 1 1 2 2 2 + m6 0 2 1 3 3 1

private lemma series_sepCoeff_one : PowerSeries.C (sepCoeff 1) = spM1.toSeries := by
  rw [sepCoeff_init.2.1]; simp [spM1, toSeries_m6]

private lemma series_sepTopCoeff_two_one :
    PowerSeries.C (sepTopCoeff 2 1) = spM1.toSeries := by
  rw [sepTopCoeff_two_init.2.1]; simp [spM1, toSeries_m6]

private lemma series_sepTopCoeff_two_two :
    PowerSeries.C (sepTopCoeff 2 2) = spM2a.toSeries := by
  rw [sepTopCoeff_two_init.2.2]; simp [spM2a, toSeries_m6]

private lemma series_sepTopCoeff_three_one :
    PowerSeries.C (sepTopCoeff 3 1) = spM1.toSeries := by
  rw [sepTopCoeff_three_init.2.1]; simp [spM1, toSeries_m6]

private lemma series_sepTopCoeff_three_two :
    PowerSeries.C (sepTopCoeff 3 2) = spM2.toSeries := by
  rw [sepTopCoeff_three_init.2.2.1]; simp [spM2, toSeries_m6]

private lemma series_sepTopCoeff_four_one :
    PowerSeries.C (sepTopCoeff 4 1) = spM1.toSeries := by
  rw [sepTopCoeff_four_init.2.1]; simp [spM1, toSeries_m6]

private lemma series_sepTopCoeff_four_two :
    PowerSeries.C (sepTopCoeff 4 2) = spM2.toSeries := by
  rw [sepTopCoeff_four_init.2.2.1]; simp [spM2, toSeries_m6]

private lemma series_sepBotCoeff_two_one :
    PowerSeries.C (sepBotCoeff 2 1) = spM1.toSeries := by
  rw [sepBotCoeff_two_init.2.1]; simp [spM1, toSeries_m6]

private lemma series_sepBotCoeff_two_two :
    PowerSeries.C (sepBotCoeff 2 2) = spM2a.toSeries := by
  rw [sepBotCoeff_two_init.2.2]; simp [spM2a, toSeries_m6]

private lemma series_sepBotCoeff_two_three :
    PowerSeries.C (sepBotCoeff 2 3) = spM3_2.toSeries := by
  rw [sepBotCoeff_two_three]; simp [spM3_2, toSeries_m6]

private lemma series_sepBotCoeff_three_one :
    PowerSeries.C (sepBotCoeff 3 1) = spM1.toSeries := by
  rw [sepBotCoeff_three_init.2.1]; simp [spM1, toSeries_m6]

private lemma series_sepBotCoeff_three_two :
    PowerSeries.C (sepBotCoeff 3 2) = spM2.toSeries := by
  rw [sepBotCoeff_three_init.2.2.1]; simp [spM2, toSeries_m6]

private lemma series_sepBotCoeff_three_three :
    PowerSeries.C (sepBotCoeff 3 3) = spM3_3.toSeries := by
  rw [sepBotCoeff_three_init.2.2.2]; simp [spM3_3, toSeries_m6]

private lemma series_sepBotCoeff_four_one :
    PowerSeries.C (sepBotCoeff 4 1) = spM1.toSeries := by
  rw [sepBotCoeff_four_init.2.1]; simp [spM1, toSeries_m6]

private lemma series_sepBotCoeff_four_two :
    PowerSeries.C (sepBotCoeff 4 2) = spM2.toSeries := by
  rw [sepBotCoeff_four_init.2.2.1]; simp [spM2, toSeries_m6]

private lemma series_sepBotCoeff_four_three :
    PowerSeries.C (sepBotCoeff 4 3) = spM3_4.toSeries := by
  rw [sepBotCoeff_four_init.2.2.2]; simp [spM3_4, toSeries_m6]

private def spLeftP_five (u1 u2 v1 v2 : SparsePoly7) (i : ℕ) : SparsePoly7 :=
  SparsePoly7.varP * SparsePoly7.varQ * SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varX *
    (u1.evalV1.evalT1 * SparsePoly7.varX * (v1.evalU1 * SparsePoly7.varX ^ i) +
      u2.evalV1.evalT1 * SparsePoly7.varX ^ 2 * (v2.evalU1 * SparsePoly7.varX ^ i))

private def spLeftQ_five (u1 u2 v1 v2 : SparsePoly7) (i : ℕ) : SparsePoly7 :=
  SparsePoly7.varP ^ 2 * SparsePoly7.varQ * SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varX *
    (u1.evalV1.evalS1.evalT1 * SparsePoly7.varX * (v1.evalU1.evalS1 * SparsePoly7.varX ^ i) +
      u2.evalV1.evalS1.evalT1 * SparsePoly7.varX ^ 2 * (v2.evalU1.evalS1 * SparsePoly7.varX ^ i))

private lemma toSeries_spLeftP_five {j i : ℕ} {u1 u2 v1 v2 : SparsePoly7}
    (hu1 : PowerSeries.C (UPoly j i 1) = u1.toSeries)
    (hu2 : PowerSeries.C (UPoly j i 2) = u2.toSeries)
    (hv1 : PowerSeries.C (VPoly 5 1 i) = v1.toSeries)
    (hv2 : PowerSeries.C (VPoly 5 2 i) = v2.toSeries) :
    stankovaLeftP j 5 i = (spLeftP_five u1 u2 v1 v2 i).toSeries := by
  rw [stankovaLeftP_def, show Finset.Icc 1 (5 - 3) = {1, 2} from by decide,
    Finset.sum_pair (by decide)]
  simp only [pow_one, spLeftP_five, SparsePoly7.toSeries_mul, SparsePoly7.toSeries_add,
    SparsePoly7.toSeries_pow, SparsePoly7.toSeries_varP, SparsePoly7.toSeries_varQ,
    SparsePoly7.toSeries_varU, SparsePoly7.toSeries_varV, SparsePoly7.toSeries_varX,
    ← map_mul, ← series_evalVars_VT1 hu1, ← series_evalVars_VT1 hu2,
    ← series_evalVars_U1 hv1, ← series_evalVars_U1 hv2]

private lemma toSeries_spLeftQ_five {j i : ℕ} {u1 u2 v1 v2 : SparsePoly7}
    (hu1 : PowerSeries.C (UPoly j i 1) = u1.toSeries)
    (hu2 : PowerSeries.C (UPoly j i 2) = u2.toSeries)
    (hv1 : PowerSeries.C (VPoly 5 1 i) = v1.toSeries)
    (hv2 : PowerSeries.C (VPoly 5 2 i) = v2.toSeries) :
    stankovaLeftQ j 5 i = (spLeftQ_five u1 u2 v1 v2 i).toSeries := by
  rw [stankovaLeftQ_def, show Finset.Icc 1 (5 - 3) = {1, 2} from by decide,
    Finset.sum_pair (by decide)]
  simp only [pow_one, spLeftQ_five, SparsePoly7.toSeries_mul, SparsePoly7.toSeries_add,
    SparsePoly7.toSeries_pow, SparsePoly7.toSeries_varP, SparsePoly7.toSeries_varQ,
    SparsePoly7.toSeries_varU, SparsePoly7.toSeries_varV, SparsePoly7.toSeries_varX,
    ← map_mul, ← map_pow, ← series_evalVars_VST1 hu1, ← series_evalVars_VST1 hu2,
    ← series_evalVars_US1 hv1, ← series_evalVars_US1 hv2]

private def spRightP_five_one (w : SparsePoly7) : SparsePoly7 :=
  SparsePoly7.varQ * SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varS * SparsePoly7.varX *
    (w.evalU1 * SparsePoly7.varX)

private def spRightQ_five_one (w : SparsePoly7) : SparsePoly7 :=
  SparsePoly7.varP * SparsePoly7.varQ * SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varX *
    (w.evalU1.evalS1 * SparsePoly7.varX)

private def spRightP_five_ge2 (w z y : SparsePoly7) (i : ℕ) : SparsePoly7 :=
  SparsePoly7.varQ * SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varS * SparsePoly7.varX *
    (w.evalU1 * SparsePoly7.varX ^ i) +
  SparsePoly7.varP * SparsePoly7.varQ ^ 2 * SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varX *
    (spM1.evalU1.evalS1.evalT1 * SparsePoly7.varX) *
    (z.evalV1.evalT1 * SparsePoly7.varX * (y.evalU1 * SparsePoly7.varX ^ (i - 1)))

private def spRightQ_five_ge2 (w z y : SparsePoly7) (i : ℕ) : SparsePoly7 :=
  SparsePoly7.varP * SparsePoly7.varQ * SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varX *
    (w.evalU1.evalS1 * SparsePoly7.varX ^ i) +
  SparsePoly7.varP ^ 2 * SparsePoly7.varQ ^ 2 * SparsePoly7.varU * SparsePoly7.varV *
    SparsePoly7.varX * (spM1.evalU1.evalS1.evalT1 * SparsePoly7.varX) *
    (z.evalV1.evalS1.evalT1 * SparsePoly7.varX * (y.evalU1.evalS1 * SparsePoly7.varX ^ (i - 1)))

private lemma toSeries_spRightP_five_one {j : ℕ} {w : SparsePoly7}
    (hw : PowerSeries.C (WPoly 5 1) = w.toSeries) :
    stankovaRightP j 5 1 = (spRightP_five_one w).toSeries := by
  rw [stankovaRightP_def, show min (1 - 1) (5 - 4) = 0 from rfl,
    show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, add_zero]
  simp only [pow_one, spRightP_five_one, SparsePoly7.toSeries_mul,
    SparsePoly7.toSeries_varQ, SparsePoly7.toSeries_varU, SparsePoly7.toSeries_varV,
    SparsePoly7.toSeries_varS, SparsePoly7.toSeries_varX, ← map_mul, ← series_evalVars_U1 hw]

private lemma toSeries_spRightQ_five_one {j : ℕ} {w : SparsePoly7}
    (hw : PowerSeries.C (WPoly 5 1) = w.toSeries) :
    stankovaRightQ j 5 1 = (spRightQ_five_one w).toSeries := by
  rw [stankovaRightQ_def, show min (1 - 1) (5 - 4) = 0 from rfl,
    show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, add_zero]
  simp only [pow_one, spRightQ_five_one, SparsePoly7.toSeries_mul,
    SparsePoly7.toSeries_varP, SparsePoly7.toSeries_varQ, SparsePoly7.toSeries_varU,
    SparsePoly7.toSeries_varV, SparsePoly7.toSeries_varX, ← map_mul, ← series_evalVars_US1 hw]

private lemma toSeries_spRightP_five_ge2 {j i : ℕ} (hi : 2 ≤ i) {w z y : SparsePoly7}
    (hw : PowerSeries.C (WPoly 5 i) = w.toSeries)
    (hz : PowerSeries.C (ZPoly j i 1 1) = z.toSeries)
    (hy : PowerSeries.C (YPoly 5 1 1 (i - 1)) = y.toSeries) :
    stankovaRightP j 5 i = (spRightP_five_ge2 w z y i).toSeries := by
  rw [stankovaRightP_def, show min (i - 1) (5 - 4) = 1 from by omega,
    show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
    show Finset.Icc 1 (5 - 1 - 3) = {1} from rfl, Finset.sum_singleton]
  have hx1 : PowerSeries.C (XPoly 1) = spM1.toSeries := by
    rw [XPoly_def, series_sepCoeff_one]
  simp only [pow_one, spRightP_five_ge2, SparsePoly7.toSeries_add, SparsePoly7.toSeries_mul,
    SparsePoly7.toSeries_pow, SparsePoly7.toSeries_varP, SparsePoly7.toSeries_varQ,
    SparsePoly7.toSeries_varU, SparsePoly7.toSeries_varV, SparsePoly7.toSeries_varS,
    SparsePoly7.toSeries_varX, ← map_mul, ← map_pow, ← series_evalVars_U1 hw,
    ← series_evalVars_UST1 hx1, ← series_evalVars_VT1 hz, ← series_evalVars_U1 hy]

private lemma toSeries_spRightQ_five_ge2 {j i : ℕ} (hi : 2 ≤ i) {w z y : SparsePoly7}
    (hw : PowerSeries.C (WPoly 5 i) = w.toSeries)
    (hz : PowerSeries.C (ZPoly j i 1 1) = z.toSeries)
    (hy : PowerSeries.C (YPoly 5 1 1 (i - 1)) = y.toSeries) :
    stankovaRightQ j 5 i = (spRightQ_five_ge2 w z y i).toSeries := by
  rw [stankovaRightQ_def, show min (i - 1) (5 - 4) = 1 from by omega,
    show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
    show Finset.Icc 1 (5 - 1 - 3) = {1} from rfl, Finset.sum_singleton]
  have hx1 : PowerSeries.C (XPoly 1) = spM1.toSeries := by
    rw [XPoly_def, series_sepCoeff_one]
  simp only [pow_one, spRightQ_five_ge2, SparsePoly7.toSeries_add, SparsePoly7.toSeries_mul,
    SparsePoly7.toSeries_pow, SparsePoly7.toSeries_varP, SparsePoly7.toSeries_varQ,
    SparsePoly7.toSeries_varU, SparsePoly7.toSeries_varV, SparsePoly7.toSeries_varX,
    ← map_mul, ← map_pow, ← series_evalVars_US1 hw, ← series_evalVars_UST1 hx1,
    ← series_evalVars_VST1 hz, ← series_evalVars_US1 hy]

private def spSysP45 : SparsePoly7 :=
  1 + SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varS * SparsePoly7.varT * SparsePoly7.varX +
    (spLeftP_five spM1 spM2 spM1 spM1 1 + spRightP_five_one spM1) +
    (spLeftP_five spM1 spM2a spM2 spM2a 2 + spRightP_five_ge2 spM2 spM1 spM1 2)

private def spSysQ45 : SparsePoly7 :=
  SparsePoly7.varP * SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varT * SparsePoly7.varX +
    (spLeftQ_five spM1 spM2 spM1 spM1 1 + spRightQ_five_one spM1) +
    (spLeftQ_five spM1 spM2a spM2 spM2a 2 + spRightQ_five_ge2 spM2 spM1 spM1 2)

private def spSysP55 : SparsePoly7 :=
  1 + SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varS * SparsePoly7.varT * SparsePoly7.varX +
    (spLeftP_five spM1 spM2 spM1 spM1 1 + spRightP_five_one spM1) +
    (spLeftP_five spM1 spM2 spM2 spM2a 2 + spRightP_five_ge2 spM2 spM1 spM1 2) +
    (spLeftP_five spM1 spM2a spM3_3 spM3_2 3 + spRightP_five_ge2 spM3_4 spM1 spM2a 3)

private def spSysQ55 : SparsePoly7 :=
  SparsePoly7.varP * SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varT * SparsePoly7.varX +
    (spLeftQ_five spM1 spM2 spM1 spM1 1 + spRightQ_five_one spM1) +
    (spLeftQ_five spM1 spM2 spM2 spM2a 2 + spRightQ_five_ge2 spM2 spM1 spM1 2) +
    (spLeftQ_five spM1 spM2a spM3_3 spM3_2 3 + spRightQ_five_ge2 spM3_4 spM1 spM2a 3)

private lemma stankovaSysP_45_eq : stankovaSysP 4 5 = spSysP45.toSeries := by
  rw [stankovaSysP_def, show Finset.Icc 1 (4 - 2) = {1, 2} from by decide,
    Finset.sum_pair (by decide)]
  rw [toSeries_spLeftP_five (by rw [UPoly_def]; exact series_sepTopCoeff_three_one)
    (by rw [UPoly_def]; exact series_sepTopCoeff_three_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_three_one)
    (by rw [VPoly_def]; exact series_sepBotCoeff_two_one)]
  rw [toSeries_spRightP_five_one (by rw [WPoly_def]; exact series_sepBotCoeff_four_one)]
  rw [toSeries_spLeftP_five (by rw [UPoly_def]; exact series_sepTopCoeff_two_one)
    (by rw [UPoly_def]; exact series_sepTopCoeff_two_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_three_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_two_two)]
  rw [toSeries_spRightP_five_ge2 le_rfl
    (by rw [WPoly_def]; exact series_sepBotCoeff_four_two)
    (by rw [ZPoly_def]; exact series_sepTopCoeff_three_one)
    (by rw [YPoly_def]; exact series_sepBotCoeff_two_one)]
  simp only [spSysP45, SparsePoly7.toSeries_add, SparsePoly7.toSeries_one, SparsePoly7.toSeries_mul,
    SparsePoly7.toSeries_varU, SparsePoly7.toSeries_varV, SparsePoly7.toSeries_varS,
    SparsePoly7.toSeries_varT, SparsePoly7.toSeries_varX, ← map_mul]
  ring

private lemma stankovaSysQ_45_eq : stankovaSysQ 4 5 = spSysQ45.toSeries := by
  rw [stankovaSysQ_def, show Finset.Icc 1 (4 - 2) = {1, 2} from by decide,
    Finset.sum_pair (by decide)]
  rw [toSeries_spLeftQ_five (by rw [UPoly_def]; exact series_sepTopCoeff_three_one)
    (by rw [UPoly_def]; exact series_sepTopCoeff_three_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_three_one)
    (by rw [VPoly_def]; exact series_sepBotCoeff_two_one)]
  rw [toSeries_spRightQ_five_one (by rw [WPoly_def]; exact series_sepBotCoeff_four_one)]
  rw [toSeries_spLeftQ_five (by rw [UPoly_def]; exact series_sepTopCoeff_two_one)
    (by rw [UPoly_def]; exact series_sepTopCoeff_two_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_three_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_two_two)]
  rw [toSeries_spRightQ_five_ge2 le_rfl
    (by rw [WPoly_def]; exact series_sepBotCoeff_four_two)
    (by rw [ZPoly_def]; exact series_sepTopCoeff_three_one)
    (by rw [YPoly_def]; exact series_sepBotCoeff_two_one)]
  simp only [spSysQ45, SparsePoly7.toSeries_add, SparsePoly7.toSeries_mul,
    SparsePoly7.toSeries_varP, SparsePoly7.toSeries_varU, SparsePoly7.toSeries_varV,
    SparsePoly7.toSeries_varT, SparsePoly7.toSeries_varX, ← map_mul]
  ring

private lemma stankovaSysP_55_eq : stankovaSysP 5 5 = spSysP55.toSeries := by
  rw [stankovaSysP_def, show Finset.Icc 1 (5 - 2) = {1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [toSeries_spLeftP_five (by rw [UPoly_def]; exact series_sepTopCoeff_four_one)
    (by rw [UPoly_def]; exact series_sepTopCoeff_four_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_three_one)
    (by rw [VPoly_def]; exact series_sepBotCoeff_two_one)]
  rw [toSeries_spRightP_five_one (by rw [WPoly_def]; exact series_sepBotCoeff_four_one)]
  rw [toSeries_spLeftP_five (by rw [UPoly_def]; exact series_sepTopCoeff_three_one)
    (by rw [UPoly_def]; exact series_sepTopCoeff_three_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_three_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_two_two)]
  rw [toSeries_spRightP_five_ge2 le_rfl
    (by rw [WPoly_def]; exact series_sepBotCoeff_four_two)
    (by rw [ZPoly_def]; exact series_sepTopCoeff_four_one)
    (by rw [YPoly_def]; exact series_sepBotCoeff_two_one)]
  rw [toSeries_spLeftP_five (by rw [UPoly_def]; exact series_sepTopCoeff_two_one)
    (by rw [UPoly_def]; exact series_sepTopCoeff_two_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_three_three)
    (by rw [VPoly_def]; exact series_sepBotCoeff_two_three)]
  rw [toSeries_spRightP_five_ge2 (by decide)
    (by rw [WPoly_def]; exact series_sepBotCoeff_four_three)
    (by rw [ZPoly_def]; exact series_sepTopCoeff_three_one)
    (by rw [YPoly_def]; exact series_sepBotCoeff_two_two)]
  simp only [spSysP55, SparsePoly7.toSeries_add, SparsePoly7.toSeries_one, SparsePoly7.toSeries_mul,
    SparsePoly7.toSeries_varU, SparsePoly7.toSeries_varV, SparsePoly7.toSeries_varS,
    SparsePoly7.toSeries_varT, SparsePoly7.toSeries_varX, ← map_mul]
  ring

private lemma stankovaSysQ_55_eq : stankovaSysQ 5 5 = spSysQ55.toSeries := by
  rw [stankovaSysQ_def, show Finset.Icc 1 (5 - 2) = {1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  rw [toSeries_spLeftQ_five (by rw [UPoly_def]; exact series_sepTopCoeff_four_one)
    (by rw [UPoly_def]; exact series_sepTopCoeff_four_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_three_one)
    (by rw [VPoly_def]; exact series_sepBotCoeff_two_one)]
  rw [toSeries_spRightQ_five_one (by rw [WPoly_def]; exact series_sepBotCoeff_four_one)]
  rw [toSeries_spLeftQ_five (by rw [UPoly_def]; exact series_sepTopCoeff_three_one)
    (by rw [UPoly_def]; exact series_sepTopCoeff_three_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_three_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_two_two)]
  rw [toSeries_spRightQ_five_ge2 le_rfl
    (by rw [WPoly_def]; exact series_sepBotCoeff_four_two)
    (by rw [ZPoly_def]; exact series_sepTopCoeff_four_one)
    (by rw [YPoly_def]; exact series_sepBotCoeff_two_one)]
  rw [toSeries_spLeftQ_five (by rw [UPoly_def]; exact series_sepTopCoeff_two_one)
    (by rw [UPoly_def]; exact series_sepTopCoeff_two_two)
    (by rw [VPoly_def]; exact series_sepBotCoeff_three_three)
    (by rw [VPoly_def]; exact series_sepBotCoeff_two_three)]
  rw [toSeries_spRightQ_five_ge2 (by decide)
    (by rw [WPoly_def]; exact series_sepBotCoeff_four_three)
    (by rw [ZPoly_def]; exact series_sepTopCoeff_three_one)
    (by rw [YPoly_def]; exact series_sepBotCoeff_two_two)]
  simp only [spSysQ55, SparsePoly7.toSeries_add, SparsePoly7.toSeries_mul,
    SparsePoly7.toSeries_varP, SparsePoly7.toSeries_varU, SparsePoly7.toSeries_varV,
    SparsePoly7.toSeries_varT, SparsePoly7.toSeries_varX, ← map_mul]
  ring

private def spD45 : SparsePoly7 := spSysQ45.evalV1 - 1
private def spN45 : SparsePoly7 := spD45 * spSysP45 + spSysQ45 * (1 - spSysP45.evalV1)
private def spD55 : SparsePoly7 := spSysQ55.evalV1 - 1
private def spN55 : SparsePoly7 := spD55 * spSysP55 + spSysQ55 * (1 - spSysP55.evalV1)

end SparseSystemBridge

/-! ### 2. Explicit Polynomials and Generating Functions for `(4, 5)` and `(5, 5)` -/

section ExplicitPolynomials

/-- Numerator `F_i` for `F_{4,5}` (`93` terms). -/
def polyFi : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (-1) 1 0 0 1 1 1 1,
      SparsePoly7.term (1) 1 1 0 1 0 0 1, SparsePoly7.term (-1) 2 0 1 1 2 2 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (-1) 3 0 2 1 3 3 1,
      SparsePoly7.term (-1) 3 1 1 1 2 2 2, SparsePoly7.term (1) 3 1 1 2 1 1 2,
      SparsePoly7.term (-1) 3 1 1 2 1 2 2, SparsePoly7.term (-1) 3 1 1 2 2 1 2,
      SparsePoly7.term (-1) 3 1 1 2 2 2 1, SparsePoly7.term (1) 3 1 1 2 2 2 2,
      SparsePoly7.term (1) 3 1 2 1 0 0 1, SparsePoly7.term (1) 3 2 1 1 0 0 2,
      SparsePoly7.term (1) 3 2 1 2 0 0 1, SparsePoly7.term (1) 4 1 2 2 1 1 2,
      SparsePoly7.term (-1) 4 1 2 2 1 3 2, SparsePoly7.term (-1) 4 1 2 2 2 3 1,
      SparsePoly7.term (-1) 4 1 2 2 3 1 2, SparsePoly7.term (-1) 4 1 2 2 3 2 1,
      SparsePoly7.term (-1) 4 1 2 2 3 3 1, SparsePoly7.term (1) 4 1 2 2 3 3 2,
      SparsePoly7.term (1) 4 2 1 2 1 1 3, SparsePoly7.term (-1) 4 2 1 2 1 2 3,
      SparsePoly7.term (-1) 4 2 1 2 2 1 3, SparsePoly7.term (-1) 4 2 1 2 2 2 2,
      SparsePoly7.term (1) 4 2 1 2 2 2 3, SparsePoly7.term (1) 4 2 1 3 1 1 2,
      SparsePoly7.term (-1) 4 2 1 3 1 2 2, SparsePoly7.term (-1) 4 2 1 3 2 1 2,
      SparsePoly7.term (-1) 4 2 1 3 2 2 1, SparsePoly7.term (1) 4 2 1 3 2 2 2,
      SparsePoly7.term (3) 4 2 2 2 0 0 1, SparsePoly7.term (1) 4 3 1 2 0 0 2,
      SparsePoly7.term (1) 4 3 1 3 0 0 1, SparsePoly7.term (1) 5 1 3 2 2 2 2,
      SparsePoly7.term (-1) 5 1 3 2 2 3 2, SparsePoly7.term (-1) 5 1 3 2 3 2 2,
      SparsePoly7.term (1) 5 1 3 2 3 3 2, SparsePoly7.term (3) 5 2 2 3 1 1 2,
      SparsePoly7.term (-1) 5 2 2 3 1 2 2, SparsePoly7.term (-2) 5 2 2 3 1 3 2,
      SparsePoly7.term (-1) 5 2 2 3 2 1 2, SparsePoly7.term (1) 5 2 2 3 2 3 2,
      SparsePoly7.term (-2) 5 2 2 3 3 1 2, SparsePoly7.term (1) 5 2 2 3 3 2 2,
      SparsePoly7.term (1) 5 2 2 3 3 3 2, SparsePoly7.term (1) 5 3 1 3 1 1 3,
      SparsePoly7.term (-1) 5 3 1 3 1 2 3, SparsePoly7.term (-1) 5 3 1 3 2 1 3,
      SparsePoly7.term (-1) 5 3 1 3 2 2 2, SparsePoly7.term (1) 5 3 1 3 2 2 3,
      SparsePoly7.term (1) 5 3 1 4 1 1 2, SparsePoly7.term (-1) 5 3 1 4 1 2 2,
      SparsePoly7.term (-1) 5 3 1 4 2 1 2, SparsePoly7.term (1) 5 3 1 4 2 2 2,
      SparsePoly7.term (1) 5 4 1 3 0 0 2, SparsePoly7.term (1) 6 2 3 2 2 2 3,
      SparsePoly7.term (-1) 6 2 3 2 2 3 3, SparsePoly7.term (-1) 6 2 3 2 3 2 3,
      SparsePoly7.term (1) 6 2 3 2 3 3 3, SparsePoly7.term (2) 6 2 3 3 2 2 2,
      SparsePoly7.term (-2) 6 2 3 3 2 3 2, SparsePoly7.term (-2) 6 2 3 3 3 2 2,
      SparsePoly7.term (2) 6 2 3 3 3 3 2, SparsePoly7.term (1) 6 4 1 4 1 1 3,
      SparsePoly7.term (-1) 6 4 1 4 1 2 3, SparsePoly7.term (-1) 6 4 1 4 2 1 3,
      SparsePoly7.term (1) 6 4 1 4 2 2 3, SparsePoly7.term (2) 7 3 3 3 2 2 3,
      SparsePoly7.term (-2) 7 3 3 3 2 3 3, SparsePoly7.term (-2) 7 3 3 3 3 2 3,
      SparsePoly7.term (2) 7 3 3 3 3 3 3, SparsePoly7.term (2) 7 3 3 4 2 2 2,
      SparsePoly7.term (-2) 7 3 3 4 2 3 2, SparsePoly7.term (-2) 7 3 3 4 3 2 2,
      SparsePoly7.term (2) 7 3 3 4 3 3 2, SparsePoly7.term (-1) 8 3 4 4 2 2 2,
      SparsePoly7.term (1) 8 3 4 4 2 3 2, SparsePoly7.term (1) 8 3 4 4 3 2 2,
      SparsePoly7.term (-1) 8 3 4 4 3 3 2, SparsePoly7.term (2) 8 4 3 4 2 2 3,
      SparsePoly7.term (-2) 8 4 3 4 2 3 3, SparsePoly7.term (-2) 8 4 3 4 3 2 3,
      SparsePoly7.term (2) 8 4 3 4 3 3 3, SparsePoly7.term (1) 8 4 3 5 2 2 2,
      SparsePoly7.term (-1) 8 4 3 5 2 3 2, SparsePoly7.term (-1) 8 4 3 5 3 2 2,
      SparsePoly7.term (1) 8 4 3 5 3 3 2, SparsePoly7.term (1) 9 5 3 5 2 2 3,
      SparsePoly7.term (-1) 9 5 3 5 2 3 3, SparsePoly7.term (-1) 9 5 3 5 3 2 3,
      SparsePoly7.term (1) 9 5 3 5 3 3 3]

/-- Denominator `F_j` for `F_{4,5}` (`10` terms). -/
def polyFj : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (1) 1 1 0 1 0 0 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (1) 3 1 2 1 0 0 1,
      SparsePoly7.term (1) 3 2 1 1 0 0 2, SparsePoly7.term (1) 3 2 1 2 0 0 1,
      SparsePoly7.term (3) 4 2 2 2 0 0 1, SparsePoly7.term (1) 4 3 1 2 0 0 2,
      SparsePoly7.term (1) 4 3 1 3 0 0 1, SparsePoly7.term (1) 5 4 1 3 0 0 2]

/-- Denominator `F_m` for `F_{5,5}` (`17` terms). -/
def polyFm : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (1) 1 1 0 1 0 0 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (1) 3 1 2 1 0 0 1,
      SparsePoly7.term (1) 3 2 1 1 0 0 2, SparsePoly7.term (1) 3 2 1 2 0 0 1,
      SparsePoly7.term (1) 4 1 3 1 0 0 1, SparsePoly7.term (1) 4 2 2 1 0 0 1,
      SparsePoly7.term (3) 4 2 2 1 0 0 2, SparsePoly7.term (3) 4 2 2 2 0 0 1,
      SparsePoly7.term (1) 4 3 1 1 0 0 3, SparsePoly7.term (1) 4 3 1 2 0 0 2,
      SparsePoly7.term (1) 4 3 1 3 0 0 1, SparsePoly7.term (5) 5 3 2 2 0 0 2,
      SparsePoly7.term (1) 5 4 1 2 0 0 3, SparsePoly7.term (1) 5 4 1 3 0 0 2,
      SparsePoly7.term (1) 6 5 1 3 0 0 3]

/-- Numerator `F_1 + F_2 + F_3 + F_4 + F_5` for `F_{5,5}` (`293` terms). -/
def polyF1to5 : SparsePoly7 :=
  let partA := SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (-1) 1 0 0 1 1 1 1,
      SparsePoly7.term (1) 1 1 0 1 0 0 1, SparsePoly7.term (-1) 2 0 1 1 2 2 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (-1) 3 0 2 1 3 3 1,
      SparsePoly7.term (-1) 3 1 1 1 2 2 2, SparsePoly7.term (1) 3 1 1 2 1 1 2,
      SparsePoly7.term (-1) 3 1 1 2 1 2 2, SparsePoly7.term (-1) 3 1 1 2 2 1 2,
      SparsePoly7.term (-1) 3 1 1 2 2 2 1, SparsePoly7.term (1) 3 1 1 2 2 2 2,
      SparsePoly7.term (1) 3 1 2 1 0 0 1, SparsePoly7.term (1) 3 2 1 1 0 0 2,
      SparsePoly7.term (1) 3 2 1 2 0 0 1, SparsePoly7.term (-1) 4 0 3 1 4 4 1,
      SparsePoly7.term (-1) 4 1 2 1 2 3 2, SparsePoly7.term (-1) 4 1 2 1 3 2 2,
      SparsePoly7.term (-1) 4 1 2 1 3 3 1, SparsePoly7.term (-1) 4 1 2 1 3 3 2,
      SparsePoly7.term (1) 4 1 2 2 1 1 2, SparsePoly7.term (-1) 4 1 2 2 1 3 2,
      SparsePoly7.term (-1) 4 1 2 2 2 3 1, SparsePoly7.term (-1) 4 1 2 2 3 1 2,
      SparsePoly7.term (-1) 4 1 2 2 3 2 1, SparsePoly7.term (-1) 4 1 2 2 3 3 1,
      SparsePoly7.term (1) 4 1 2 2 3 3 2, SparsePoly7.term (1) 4 1 3 1 0 0 1,
      SparsePoly7.term (-1) 4 2 1 1 2 2 3, SparsePoly7.term (1) 4 2 1 2 1 1 3,
      SparsePoly7.term (-1) 4 2 1 2 1 2 3, SparsePoly7.term (-1) 4 2 1 2 2 1 3,
      SparsePoly7.term (-1) 4 2 1 2 2 2 2, SparsePoly7.term (1) 4 2 1 2 2 2 3,
      SparsePoly7.term (1) 4 2 1 3 1 1 2, SparsePoly7.term (-1) 4 2 1 3 1 2 2,
      SparsePoly7.term (-1) 4 2 1 3 2 1 2, SparsePoly7.term (-1) 4 2 1 3 2 2 1,
      SparsePoly7.term (1) 4 2 1 3 2 2 2, SparsePoly7.term (1) 4 2 2 1 0 0 1,
      SparsePoly7.term (3) 4 2 2 1 0 0 2, SparsePoly7.term (3) 4 2 2 2 0 0 1,
      SparsePoly7.term (1) 4 3 1 1 0 0 3, SparsePoly7.term (1) 4 3 1 2 0 0 2,
      SparsePoly7.term (1) 4 3 1 3 0 0 1, SparsePoly7.term (1) 5 1 3 2 1 1 2,
      SparsePoly7.term (-1) 5 1 3 2 1 4 2, SparsePoly7.term (1) 5 1 3 2 2 2 2,
      SparsePoly7.term (-1) 5 1 3 2 2 3 2, SparsePoly7.term (-1) 5 1 3 2 3 2 2,
      SparsePoly7.term (1) 5 1 3 2 3 3 2, SparsePoly7.term (-1) 5 1 3 2 4 1 2,
      SparsePoly7.term (1) 5 1 3 2 4 4 2, SparsePoly7.term (1) 5 2 2 2 1 1 2,
      SparsePoly7.term (3) 5 2 2 2 1 1 3, SparsePoly7.term (-1) 5 2 2 2 1 2 3,
      SparsePoly7.term (-1) 5 2 2 2 1 3 2, SparsePoly7.term (-2) 5 2 2 2 1 3 3,
      SparsePoly7.term (-1) 5 2 2 2 2 1 3, SparsePoly7.term (-2) 5 2 2 2 2 3 2]
  let partB := SparsePoly7.ofList
    [ SparsePoly7.term (1) 5 2 2 2 2 3 3, SparsePoly7.term (-1) 5 2 2 2 3 1 2,
      SparsePoly7.term (-2) 5 2 2 2 3 1 3, SparsePoly7.term (-2) 5 2 2 2 3 2 2,
      SparsePoly7.term (1) 5 2 2 2 3 2 3, SparsePoly7.term (1) 5 2 2 2 3 3 3,
      SparsePoly7.term (3) 5 2 2 3 1 1 2, SparsePoly7.term (-1) 5 2 2 3 1 2 2,
      SparsePoly7.term (-2) 5 2 2 3 1 3 2, SparsePoly7.term (-1) 5 2 2 3 2 1 2,
      SparsePoly7.term (1) 5 2 2 3 2 3 2, SparsePoly7.term (-2) 5 2 2 3 3 1 2,
      SparsePoly7.term (1) 5 2 2 3 3 2 2, SparsePoly7.term (1) 5 2 2 3 3 3 2,
      SparsePoly7.term (1) 5 3 1 2 1 1 4, SparsePoly7.term (-1) 5 3 1 2 1 2 4,
      SparsePoly7.term (-1) 5 3 1 2 2 1 4, SparsePoly7.term (-1) 5 3 1 2 2 2 3,
      SparsePoly7.term (1) 5 3 1 2 2 2 4, SparsePoly7.term (1) 5 3 1 3 1 1 3,
      SparsePoly7.term (-1) 5 3 1 3 1 2 3, SparsePoly7.term (-1) 5 3 1 3 2 1 3,
      SparsePoly7.term (-1) 5 3 1 3 2 2 2, SparsePoly7.term (1) 5 3 1 3 2 2 3,
      SparsePoly7.term (1) 5 3 1 4 1 1 2, SparsePoly7.term (-1) 5 3 1 4 1 2 2,
      SparsePoly7.term (-1) 5 3 1 4 2 1 2, SparsePoly7.term (1) 5 3 1 4 2 2 2,
      SparsePoly7.term (5) 5 3 2 2 0 0 2, SparsePoly7.term (1) 5 4 1 2 0 0 3,
      SparsePoly7.term (1) 5 4 1 3 0 0 2, SparsePoly7.term (1) 6 1 4 2 2 2 2,
      SparsePoly7.term (-1) 6 1 4 2 2 4 2, SparsePoly7.term (-1) 6 1 4 2 4 2 2,
      SparsePoly7.term (1) 6 1 4 2 4 4 2, SparsePoly7.term (1) 6 2 3 2 2 2 2,
      SparsePoly7.term (2) 6 2 3 2 2 2 3, SparsePoly7.term (-1) 6 2 3 2 2 3 2,
      SparsePoly7.term (-2) 6 2 3 2 2 3 3, SparsePoly7.term (-1) 6 2 3 2 3 2 2,
      SparsePoly7.term (-2) 6 2 3 2 3 2 3, SparsePoly7.term (1) 6 2 3 2 3 3 2,
      SparsePoly7.term (2) 6 2 3 2 3 3 3, SparsePoly7.term (2) 6 2 3 3 2 2 2,
      SparsePoly7.term (-2) 6 2 3 3 2 3 2, SparsePoly7.term (-2) 6 2 3 3 3 2 2,
      SparsePoly7.term (2) 6 2 3 3 3 3 2, SparsePoly7.term (5) 6 3 2 3 1 1 3,
      SparsePoly7.term (-2) 6 3 2 3 1 2 3, SparsePoly7.term (-3) 6 3 2 3 1 3 3,
      SparsePoly7.term (-2) 6 3 2 3 2 1 3, SparsePoly7.term (2) 6 3 2 3 2 3 3,
      SparsePoly7.term (-3) 6 3 2 3 3 1 3, SparsePoly7.term (2) 6 3 2 3 3 2 3,
      SparsePoly7.term (1) 6 3 2 3 3 3 3, SparsePoly7.term (1) 6 4 1 3 1 1 4,
      SparsePoly7.term (-1) 6 4 1 3 1 2 4, SparsePoly7.term (-1) 6 4 1 3 2 1 4,
      SparsePoly7.term (-1) 6 4 1 3 2 2 3, SparsePoly7.term (1) 6 4 1 3 2 2 4]
  let partC := SparsePoly7.ofList
    [ SparsePoly7.term (1) 6 4 1 4 1 1 3, SparsePoly7.term (-1) 6 4 1 4 1 2 3,
      SparsePoly7.term (-1) 6 4 1 4 2 1 3, SparsePoly7.term (1) 6 4 1 4 2 2 3,
      SparsePoly7.term (1) 6 5 1 3 0 0 3, SparsePoly7.term (1) 7 1 5 2 3 3 2,
      SparsePoly7.term (-1) 7 1 5 2 3 4 2, SparsePoly7.term (-1) 7 1 5 2 4 3 2,
      SparsePoly7.term (1) 7 1 5 2 4 4 2, SparsePoly7.term (1) 7 2 4 2 2 2 3,
      SparsePoly7.term (-1) 7 2 4 2 2 4 3, SparsePoly7.term (-1) 7 2 4 2 4 2 3,
      SparsePoly7.term (1) 7 2 4 2 4 4 3, SparsePoly7.term (1) 7 2 4 3 2 2 2,
      SparsePoly7.term (-1) 7 2 4 3 2 4 2, SparsePoly7.term (-1) 7 2 4 3 4 2 2,
      SparsePoly7.term (1) 7 2 4 3 4 4 2, SparsePoly7.term (1) 7 3 3 2 2 2 3,
      SparsePoly7.term (2) 7 3 3 2 2 2 4, SparsePoly7.term (-1) 7 3 3 2 2 3 3,
      SparsePoly7.term (-2) 7 3 3 2 2 3 4, SparsePoly7.term (-1) 7 3 3 2 3 2 3,
      SparsePoly7.term (-2) 7 3 3 2 3 2 4, SparsePoly7.term (1) 7 3 3 2 3 3 3,
      SparsePoly7.term (2) 7 3 3 2 3 3 4, SparsePoly7.term (1) 7 3 3 3 2 2 2,
      SparsePoly7.term (4) 7 3 3 3 2 2 3, SparsePoly7.term (-1) 7 3 3 3 2 3 2,
      SparsePoly7.term (-4) 7 3 3 3 2 3 3, SparsePoly7.term (-1) 7 3 3 3 3 2 2,
      SparsePoly7.term (-4) 7 3 3 3 3 2 3, SparsePoly7.term (1) 7 3 3 3 3 3 2,
      SparsePoly7.term (4) 7 3 3 3 3 3 3, SparsePoly7.term (2) 7 3 3 4 2 2 2,
      SparsePoly7.term (-2) 7 3 3 4 2 3 2, SparsePoly7.term (-2) 7 3 3 4 3 2 2,
      SparsePoly7.term (2) 7 3 3 4 3 3 2, SparsePoly7.term (1) 7 5 1 4 1 1 4,
      SparsePoly7.term (-1) 7 5 1 4 1 2 4, SparsePoly7.term (-1) 7 5 1 4 2 1 4,
      SparsePoly7.term (1) 7 5 1 4 2 2 4, SparsePoly7.term (1) 8 2 5 2 2 3 3,
      SparsePoly7.term (-1) 8 2 5 2 2 4 3, SparsePoly7.term (1) 8 2 5 2 3 2 3,
      SparsePoly7.term (1) 8 2 5 2 3 3 2, SparsePoly7.term (1) 8 2 5 2 3 3 3,
      SparsePoly7.term (-1) 8 2 5 2 3 4 2, SparsePoly7.term (-2) 8 2 5 2 3 4 3,
      SparsePoly7.term (-1) 8 2 5 2 4 2 3, SparsePoly7.term (-1) 8 2 5 2 4 3 2,
      SparsePoly7.term (-2) 8 2 5 2 4 3 3, SparsePoly7.term (1) 8 2 5 2 4 4 2,
      SparsePoly7.term (3) 8 2 5 2 4 4 3, SparsePoly7.term (1) 8 2 5 3 2 3 2,
      SparsePoly7.term (-1) 8 2 5 3 2 4 2, SparsePoly7.term (1) 8 2 5 3 3 2 2,
      SparsePoly7.term (1) 8 2 5 3 3 3 2, SparsePoly7.term (-2) 8 2 5 3 3 4 2,
      SparsePoly7.term (-1) 8 2 5 3 4 2 2, SparsePoly7.term (-2) 8 2 5 3 4 3 2]
  let partD := SparsePoly7.ofList
    [ SparsePoly7.term (3) 8 2 5 3 4 4 2, SparsePoly7.term (1) 8 3 4 2 2 3 4,
      SparsePoly7.term (-1) 8 3 4 2 2 4 4, SparsePoly7.term (1) 8 3 4 2 3 2 4,
      SparsePoly7.term (-1) 8 3 4 2 3 3 4, SparsePoly7.term (-1) 8 3 4 2 4 2 4,
      SparsePoly7.term (1) 8 3 4 2 4 4 4, SparsePoly7.term (-1) 8 3 4 3 2 2 3,
      SparsePoly7.term (2) 8 3 4 3 2 3 3, SparsePoly7.term (-1) 8 3 4 3 2 4 3,
      SparsePoly7.term (2) 8 3 4 3 3 2 3, SparsePoly7.term (-2) 8 3 4 3 3 3 3,
      SparsePoly7.term (-1) 8 3 4 3 4 2 3, SparsePoly7.term (1) 8 3 4 3 4 4 3,
      SparsePoly7.term (1) 8 3 4 4 2 3 2, SparsePoly7.term (-1) 8 3 4 4 2 4 2,
      SparsePoly7.term (1) 8 3 4 4 3 2 2, SparsePoly7.term (-1) 8 3 4 4 3 3 2,
      SparsePoly7.term (-1) 8 3 4 4 4 2 2, SparsePoly7.term (1) 8 3 4 4 4 4 2,
      SparsePoly7.term (1) 8 4 3 2 2 2 4, SparsePoly7.term (1) 8 4 3 2 2 2 5,
      SparsePoly7.term (-1) 8 4 3 2 2 3 4, SparsePoly7.term (-1) 8 4 3 2 2 3 5,
      SparsePoly7.term (-1) 8 4 3 2 3 2 4, SparsePoly7.term (-1) 8 4 3 2 3 2 5,
      SparsePoly7.term (1) 8 4 3 2 3 3 4, SparsePoly7.term (1) 8 4 3 2 3 3 5,
      SparsePoly7.term (1) 8 4 3 3 2 2 3, SparsePoly7.term (4) 8 4 3 3 2 2 4,
      SparsePoly7.term (-1) 8 4 3 3 2 3 3, SparsePoly7.term (-4) 8 4 3 3 2 3 4,
      SparsePoly7.term (-1) 8 4 3 3 3 2 3, SparsePoly7.term (-4) 8 4 3 3 3 2 4,
      SparsePoly7.term (1) 8 4 3 3 3 3 3, SparsePoly7.term (4) 8 4 3 3 3 3 4,
      SparsePoly7.term (1) 8 4 3 4 2 2 2, SparsePoly7.term (4) 8 4 3 4 2 2 3,
      SparsePoly7.term (-1) 8 4 3 4 2 3 2, SparsePoly7.term (-4) 8 4 3 4 2 3 3,
      SparsePoly7.term (-1) 8 4 3 4 3 2 2, SparsePoly7.term (-4) 8 4 3 4 3 2 3,
      SparsePoly7.term (1) 8 4 3 4 3 3 2, SparsePoly7.term (4) 8 4 3 4 3 3 3,
      SparsePoly7.term (1) 8 4 3 5 2 2 2, SparsePoly7.term (-1) 8 4 3 5 2 3 2,
      SparsePoly7.term (-1) 8 4 3 5 3 2 2, SparsePoly7.term (1) 8 4 3 5 3 3 2,
      SparsePoly7.term (2) 9 3 5 3 2 3 3, SparsePoly7.term (-2) 9 3 5 3 2 4 3,
      SparsePoly7.term (2) 9 3 5 3 3 2 3, SparsePoly7.term (1) 9 3 5 3 3 3 3,
      SparsePoly7.term (-3) 9 3 5 3 3 4 3, SparsePoly7.term (-2) 9 3 5 3 4 2 3,
      SparsePoly7.term (-3) 9 3 5 3 4 3 3, SparsePoly7.term (5) 9 3 5 3 4 4 3,
      SparsePoly7.term (-3) 9 4 4 3 2 2 4, SparsePoly7.term (4) 9 4 4 3 2 3 4,
      SparsePoly7.term (-1) 9 4 4 3 2 4 4, SparsePoly7.term (4) 9 4 4 3 3 2 4]
  let partE := SparsePoly7.ofList
    [ SparsePoly7.term (-4) 9 4 4 3 3 3 4, SparsePoly7.term (-1) 9 4 4 3 4 2 4,
      SparsePoly7.term (1) 9 4 4 3 4 4 4, SparsePoly7.term (-3) 9 4 4 4 2 2 3,
      SparsePoly7.term (4) 9 4 4 4 2 3 3, SparsePoly7.term (-1) 9 4 4 4 2 4 3,
      SparsePoly7.term (4) 9 4 4 4 3 2 3, SparsePoly7.term (-4) 9 4 4 4 3 3 3,
      SparsePoly7.term (-1) 9 4 4 4 4 2 3, SparsePoly7.term (1) 9 4 4 4 4 4 3,
      SparsePoly7.term (1) 9 5 3 3 2 2 4, SparsePoly7.term (2) 9 5 3 3 2 2 5,
      SparsePoly7.term (-1) 9 5 3 3 2 3 4, SparsePoly7.term (-2) 9 5 3 3 2 3 5,
      SparsePoly7.term (-1) 9 5 3 3 3 2 4, SparsePoly7.term (-2) 9 5 3 3 3 2 5,
      SparsePoly7.term (1) 9 5 3 3 3 3 4, SparsePoly7.term (2) 9 5 3 3 3 3 5,
      SparsePoly7.term (1) 9 5 3 4 2 2 3, SparsePoly7.term (4) 9 5 3 4 2 2 4,
      SparsePoly7.term (-1) 9 5 3 4 2 3 3, SparsePoly7.term (-4) 9 5 3 4 2 3 4,
      SparsePoly7.term (-1) 9 5 3 4 3 2 3, SparsePoly7.term (-4) 9 5 3 4 3 2 4,
      SparsePoly7.term (1) 9 5 3 4 3 3 3, SparsePoly7.term (4) 9 5 3 4 3 3 4,
      SparsePoly7.term (2) 9 5 3 5 2 2 3, SparsePoly7.term (-2) 9 5 3 5 2 3 3,
      SparsePoly7.term (-2) 9 5 3 5 3 2 3, SparsePoly7.term (2) 9 5 3 5 3 3 3,
      SparsePoly7.term (-3) 10 5 4 4 2 2 4, SparsePoly7.term (4) 10 5 4 4 2 3 4,
      SparsePoly7.term (-1) 10 5 4 4 2 4 4, SparsePoly7.term (4) 10 5 4 4 3 2 4,
      SparsePoly7.term (-4) 10 5 4 4 3 3 4, SparsePoly7.term (-1) 10 5 4 4 4 2 4,
      SparsePoly7.term (1) 10 5 4 4 4 4 4, SparsePoly7.term (1) 10 6 3 4 2 2 4,
      SparsePoly7.term (2) 10 6 3 4 2 2 5, SparsePoly7.term (-1) 10 6 3 4 2 3 4,
      SparsePoly7.term (-2) 10 6 3 4 2 3 5, SparsePoly7.term (-1) 10 6 3 4 3 2 4,
      SparsePoly7.term (-2) 10 6 3 4 3 2 5, SparsePoly7.term (1) 10 6 3 4 3 3 4,
      SparsePoly7.term (2) 10 6 3 4 3 3 5, SparsePoly7.term (2) 10 6 3 5 2 2 4,
      SparsePoly7.term (-2) 10 6 3 5 2 3 4, SparsePoly7.term (-2) 10 6 3 5 3 2 4,
      SparsePoly7.term (2) 10 6 3 5 3 3 4, SparsePoly7.term (1) 11 7 3 5 2 2 5,
      SparsePoly7.term (-1) 11 7 3 5 2 3 5, SparsePoly7.term (-1) 11 7 3 5 3 2 5,
      SparsePoly7.term (1) 11 7 3 5 3 3 5]
  partA + partB + partC + partD + partE

private lemma spD45_equiv_polyFj : spD45.equiv polyFj = true := by decide
private lemma spN45_equiv_polyFi : spN45.equiv polyFi = true := by decide
private lemma spD55_equiv_polyFm : spD55.equiv polyFm = true := by decide
private lemma spN55_equiv_polyF1to5 : spN55.equiv polyF1to5 = true := by decide

/-- Constant term of `polyFj.toSeries` is `-1`. -/
@[simp, grind =] theorem constantCoeff_polyFj :
    PowerSeries.constantCoeff polyFj.toSeries = -1 :=
  SparsePoly7.constantCoeff_toSeries_eq_neg_one (by decide)

/-- Constant term of `polyFm.toSeries` is `-1`. -/
@[simp, grind =] theorem constantCoeff_polyFm :
    PowerSeries.constantCoeff polyFm.toSeries = -1 :=
  SparsePoly7.constantCoeff_toSeries_eq_neg_one (by decide)

/-- Six-statistic generating function for separable `(P_4, \widetilde{P}_5)`-avoiding
permutations: `F_j * F_{4,5} = F_i` and `F_{4,5} = F_i * F_j⁻¹`. -/
theorem sepFlatGF_four_five :
    polyFj.toSeries * sepFlatGF 4 5 = polyFi.toSeries ∧
      sepFlatGF 4 5 = polyFi.toSeries * PowerSeries.invOfUnit polyFj.toSeries (-1) := by
  have h := sepFlatGF_rational_system (j := 4) (l := 5) (by decide) (by decide) (by decide)
  dsimp only at h
  have hD : seriesEvalV1 (stankovaSysQ 4 5) - 1 = polyFj.toSeries := by
    rw [stankovaSysQ_45_eq, ← SparsePoly7.toSeries_evalV1, ← SparsePoly7.toSeries_one,
      ← SparsePoly7.toSeries_sub]
    exact SparsePoly7.toSeries_eq_of_equiv spD45_equiv_polyFj
  have hN :
      (seriesEvalV1 (stankovaSysQ 4 5) - 1) * stankovaSysP 4 5 +
          stankovaSysQ 4 5 * (1 - seriesEvalV1 (stankovaSysP 4 5)) =
        polyFi.toSeries := by
    simp only [stankovaSysP_45_eq, stankovaSysQ_45_eq, ← SparsePoly7.toSeries_evalV1,
      ← SparsePoly7.toSeries_one, ← SparsePoly7.toSeries_sub, ← SparsePoly7.toSeries_mul,
      ← SparsePoly7.toSeries_add]
    exact SparsePoly7.toSeries_eq_of_equiv spN45_equiv_polyFi
  rw [hN, hD] at h
  exact h

/-- Reverse-complement six-statistic generating function for `(5, 4)` obtained by swapping
`(u, v, s, t) ↔ (t, s, v, u)` in `sepFlatGF_four_five`. -/
theorem sepFlatGF_five_four :
    polyFj.swapUSTV.toSeries * sepFlatGF 5 4 = polyFi.swapUSTV.toSeries ∧
      sepFlatGF 5 4 =
        polyFi.swapUSTV.toSeries * PowerSeries.invOfUnit polyFj.swapUSTV.toSeries (-1) := by
  have hmul : polyFj.swapUSTV.toSeries * sepFlatGF 5 4 = polyFi.swapUSTV.toSeries := by
    have h1 := congrArg seriesSwapUSTV sepFlatGF_four_five.1
    simpa only [map_mul, sepFlatGF_symm 4 5, SparsePoly7.toSeries_swapUSTV] using h1
  have hc : PowerSeries.constantCoeff polyFj.swapUSTV.toSeries = -1 :=
    SparsePoly7.constantCoeff_toSeries_eq_neg_one (by decide)
  exact ⟨hmul, (eq_mul_invOfUnit_neg_one_iff hc).mpr hmul⟩

/-- Six-statistic generating function for separable `(P_5, \widetilde{P}_5)`-avoiding
permutations: `F_m * F_{5,5} = F_1 + F_2 + F_3 + F_4 + F_5` and
`F_{5,5} = (F_1 + F_2 + F_3 + F_4 + F_5) * F_m⁻¹`. -/
theorem sepFlatGF_five_five :
    polyFm.toSeries * sepFlatGF 5 5 = polyF1to5.toSeries ∧
      sepFlatGF 5 5 = polyF1to5.toSeries * PowerSeries.invOfUnit polyFm.toSeries (-1) := by
  have h := sepFlatGF_rational_system (j := 5) (l := 5) (by decide) (by decide) (by decide)
  dsimp only at h
  have hD : seriesEvalV1 (stankovaSysQ 5 5) - 1 = polyFm.toSeries := by
    rw [stankovaSysQ_55_eq, ← SparsePoly7.toSeries_evalV1, ← SparsePoly7.toSeries_one,
      ← SparsePoly7.toSeries_sub]
    exact SparsePoly7.toSeries_eq_of_equiv spD55_equiv_polyFm
  have hN :
      (seriesEvalV1 (stankovaSysQ 5 5) - 1) * stankovaSysP 5 5 +
          stankovaSysQ 5 5 * (1 - seriesEvalV1 (stankovaSysP 5 5)) =
        polyF1to5.toSeries := by
    simp only [stankovaSysP_55_eq, stankovaSysQ_55_eq, ← SparsePoly7.toSeries_evalV1,
      ← SparsePoly7.toSeries_one, ← SparsePoly7.toSeries_sub, ← SparsePoly7.toSeries_mul,
      ← SparsePoly7.toSeries_add]
    exact SparsePoly7.toSeries_eq_of_equiv spN55_equiv_polyF1to5
  rw [hN, hD] at h
  exact h

end ExplicitPolynomials

/-! ### 3. Univariate Generating Functions, Initial Coefficients, and Erratum Disproofs -/

section UnivariateAndErrata

private def spDenom45 : SparsePoly7 :=
  -(1 - SparsePoly7.varX - SparsePoly7.varX ^ 2 -
    SparsePoly7.const 3 * SparsePoly7.varX ^ 3 -
    SparsePoly7.const 5 * SparsePoly7.varX ^ 4 - SparsePoly7.varX ^ 5)

private def spDenom55 : SparsePoly7 :=
  -(1 - SparsePoly7.varX - SparsePoly7.varX ^ 2 -
    SparsePoly7.const 3 * SparsePoly7.varX ^ 3 -
    SparsePoly7.const 11 * SparsePoly7.varX ^ 4 -
    SparsePoly7.const 7 * SparsePoly7.varX ^ 5 - SparsePoly7.varX ^ 6)

private lemma polyFj_evalAllOne_equiv : polyFj.evalAllOne.equiv spDenom45 = true := by decide
private lemma polyFi_evalAllOne_equiv : polyFi.evalAllOne.equiv (-1) = true := by decide
private lemma polyFm_evalAllOne_equiv : polyFm.evalAllOne.equiv spDenom55 = true := by decide
private lemma polyF1to5_evalAllOne_equiv : polyF1to5.evalAllOne.equiv (-1) = true := by decide

/-- Univariate enumerative generating function for `(4, 5)`:
`F_{4,5}(x) = (1 - x - x^2 - 3 x^3 - 5 x^4 - x^5)⁻¹`. -/
theorem sepFlatCountGF_four_five :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
        5 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5) * sepFlatCountGF 4 5 = 1 ∧
      sepFlatCountGF 4 5 =
        PowerSeries.invOfUnit
          (1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
            5 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5) 1 := by
  have h1 := congrArg seriesEvalAllOne sepFlatGF_four_five.1
  rw [map_mul, SparsePoly7.seriesEvalAllOne_eq_of_evalAllOne_equiv polyFj_evalAllOne_equiv,
    SparsePoly7.seriesEvalAllOne_eq_of_evalAllOne_equiv polyFi_evalAllOne_equiv] at h1
  have hD : seriesEvalAllOne spDenom45.toSeries =
      -(1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
        5 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5) := by
    simp [spDenom45, map_ofNat]
  have hN : seriesEvalAllOne (-1 : SparsePoly7).toSeries = -1 := by simp
  rw [hD, hN, sepFlatGF_def, ← countGF_def, ← sepFlatCountGF_def] at h1
  have hmul :
      (1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
          5 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5) * sepFlatCountGF 4 5 = 1 := by
    rwa [neg_mul, neg_inj] at h1
  refine ⟨hmul, ?_⟩
  have hinv := (eq_mul_invOfUnit_one_iff (by simp)).mpr hmul
  simpa only [one_mul] using hinv

/-- Univariate enumerative generating function equality `F_{5,4}(x) = F_{4,5}(x)`. -/
theorem sepFlatCountGF_five_four : sepFlatCountGF 5 4 = sepFlatCountGF 4 5 :=
  sepFlatCountGF_symm 5 4

/-- Repaired univariate enumerative generating function for `(5, 5)`:
`F_{5,5}(x) = (1 - x - x^2 - 3 x^3 - 11 x^4 - 7 x^5 - x^6)⁻¹`
(in the source paper, the final corollary of Section 5.6 inadvertently writes `F_{4,5}(x)` instead
of `F_{5,5}(x)`). -/
theorem sepFlatCountGF_five_five :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
        11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) *
          sepFlatCountGF 5 5 = 1 ∧
      sepFlatCountGF 5 5 =
        PowerSeries.invOfUnit
          (1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
            11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) 1 := by
  have h1 := congrArg seriesEvalAllOne sepFlatGF_five_five.1
  rw [map_mul, SparsePoly7.seriesEvalAllOne_eq_of_evalAllOne_equiv polyFm_evalAllOne_equiv,
    SparsePoly7.seriesEvalAllOne_eq_of_evalAllOne_equiv polyF1to5_evalAllOne_equiv] at h1
  have hD : seriesEvalAllOne spDenom55.toSeries =
      -(1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
        11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) := by
    simp [spDenom55, map_ofNat]
  have hN : seriesEvalAllOne (-1 : SparsePoly7).toSeries = -1 := by simp
  rw [hD, hN, sepFlatGF_def, ← countGF_def, ← sepFlatCountGF_def] at h1
  have hmul :
      (1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
          11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) *
            sepFlatCountGF 5 5 = 1 := by
    rwa [neg_mul, neg_inj] at h1
  refine ⟨hmul, ?_⟩
  have hinv := (eq_mul_invOfUnit_one_iff (by simp)).mpr hmul
  simpa only [one_mul] using hinv

private lemma coeff_X_mul_apply (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * f) =
      if 1 ≤ n then PowerSeries.coeff (n - 1) f else 0 := by
  rw [← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_X_pow_mul']

private lemma coeff_denom_mul (c1 c2 c3 c4 c5 c6 : ℤ) (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.C c1 * PowerSeries.X -
      PowerSeries.C c2 * PowerSeries.X ^ 2 - PowerSeries.C c3 * PowerSeries.X ^ 3 -
      PowerSeries.C c4 * PowerSeries.X ^ 4 - PowerSeries.C c5 * PowerSeries.X ^ 5 -
      PowerSeries.C c6 * PowerSeries.X ^ 6) * f) =
      PowerSeries.coeff n f
        - (if 1 ≤ n then c1 * PowerSeries.coeff (n - 1) f else 0)
        - (if 2 ≤ n then c2 * PowerSeries.coeff (n - 2) f else 0)
        - (if 3 ≤ n then c3 * PowerSeries.coeff (n - 3) f else 0)
        - (if 4 ≤ n then c4 * PowerSeries.coeff (n - 4) f else 0)
        - (if 5 ≤ n then c5 * PowerSeries.coeff (n - 5) f else 0)
        - (if 6 ≤ n then c6 * PowerSeries.coeff (n - 6) f else 0) := by
  simp only [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, coeff_X_mul_apply,
    PowerSeries.coeff_X_pow_mul']
  split_ifs <;> ring

private lemma coeff_denom45_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
      5 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5) * f) =
      PowerSeries.coeff n f
        - (if 1 ≤ n then PowerSeries.coeff (n - 1) f else 0)
        - (if 2 ≤ n then PowerSeries.coeff (n - 2) f else 0)
        - (if 3 ≤ n then 3 * PowerSeries.coeff (n - 3) f else 0)
        - (if 4 ≤ n then 5 * PowerSeries.coeff (n - 4) f else 0)
        - (if 5 ≤ n then PowerSeries.coeff (n - 5) f else 0) := by
  have h := coeff_denom_mul 1 1 3 5 1 0 f n
  simpa only [map_one, map_zero, map_ofNat, one_mul, zero_mul, sub_zero, ite_self] using h

private lemma coeff_denom55_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
      11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) * f) =
      PowerSeries.coeff n f
        - (if 1 ≤ n then PowerSeries.coeff (n - 1) f else 0)
        - (if 2 ≤ n then PowerSeries.coeff (n - 2) f else 0)
        - (if 3 ≤ n then 3 * PowerSeries.coeff (n - 3) f else 0)
        - (if 4 ≤ n then 11 * PowerSeries.coeff (n - 4) f else 0)
        - (if 5 ≤ n then 7 * PowerSeries.coeff (n - 5) f else 0)
        - (if 6 ≤ n then PowerSeries.coeff (n - 6) f else 0) := by
  have h := coeff_denom_mul 1 1 3 11 7 1 f n
  simpa only [map_one, map_ofNat, one_mul] using h

/-- Exact Taylor coefficients `[x^n] F_{4,5}(x)` for `n = 0, ..., 7`:
`1 + x + 2 x^2 + 6 x^3 + 16 x^4 + 34 x^5 + 79 x^6 + 193 x^7 + O(x^8)`. -/
theorem sepFlatCountGF_four_five_coeffs :
    PowerSeries.coeff 0 (sepFlatCountGF 4 5) = 1 ∧
    PowerSeries.coeff 1 (sepFlatCountGF 4 5) = 1 ∧
    PowerSeries.coeff 2 (sepFlatCountGF 4 5) = 2 ∧
    PowerSeries.coeff 3 (sepFlatCountGF 4 5) = 6 ∧
    PowerSeries.coeff 4 (sepFlatCountGF 4 5) = 16 ∧
    PowerSeries.coeff 5 (sepFlatCountGF 4 5) = 34 ∧
    PowerSeries.coeff 6 (sepFlatCountGF 4 5) = 79 ∧
    PowerSeries.coeff 7 (sepFlatCountGF 4 5) = 193 := by
  have hstep : ∀ n : ℕ, PowerSeries.coeff n ((1 - PowerSeries.X - PowerSeries.X ^ 2 -
      3 * PowerSeries.X ^ 3 - 5 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5) *
        sepFlatCountGF 4 5) = PowerSeries.coeff n 1 :=
    fun n ↦ congrArg (PowerSeries.coeff n) sepFlatCountGF_four_five.1
  have h0' : PowerSeries.constantCoeff (sepFlatCountGF 4 5) = 1 := by
    have := hstep 0; rw [coeff_denom45_mul] at this
    norm_num [PowerSeries.coeff_one] at this; exact this
  have h0 : PowerSeries.coeff 0 (sepFlatCountGF 4 5) = 1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0'
  have h1 : PowerSeries.coeff 1 (sepFlatCountGF 4 5) = 1 := by
    have := hstep 1; rw [coeff_denom45_mul] at this
    norm_num [PowerSeries.coeff_one, h0'] at this; linarith
  have h2 : PowerSeries.coeff 2 (sepFlatCountGF 4 5) = 2 := by
    have := hstep 2; rw [coeff_denom45_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1] at this; linarith
  have h3 : PowerSeries.coeff 3 (sepFlatCountGF 4 5) = 6 := by
    have := hstep 3; rw [coeff_denom45_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1, h2] at this; linarith
  have h4 : PowerSeries.coeff 4 (sepFlatCountGF 4 5) = 16 := by
    have := hstep 4; rw [coeff_denom45_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1, h2, h3] at this; linarith
  have h5 : PowerSeries.coeff 5 (sepFlatCountGF 4 5) = 34 := by
    have := hstep 5; rw [coeff_denom45_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1, h2, h3, h4] at this; linarith
  have h6 : PowerSeries.coeff 6 (sepFlatCountGF 4 5) = 79 := by
    have := hstep 6; rw [coeff_denom45_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1, h2, h3, h4, h5] at this; linarith
  have h7 : PowerSeries.coeff 7 (sepFlatCountGF 4 5) = 193 := by
    have := hstep 7; rw [coeff_denom45_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1, h2, h3, h4, h5, h6] at this; linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- Exact Taylor coefficients `[x^n] F_{5,5}(x)` for `n = 0, ..., 7`:
`1 + x + 2 x^2 + 6 x^3 + 22 x^4 + 52 x^5 + 122 x^6 + 321 x^7 + O(x^8)`. -/
theorem sepFlatCountGF_five_five_coeffs :
    PowerSeries.coeff 0 (sepFlatCountGF 5 5) = 1 ∧
    PowerSeries.coeff 1 (sepFlatCountGF 5 5) = 1 ∧
    PowerSeries.coeff 2 (sepFlatCountGF 5 5) = 2 ∧
    PowerSeries.coeff 3 (sepFlatCountGF 5 5) = 6 ∧
    PowerSeries.coeff 4 (sepFlatCountGF 5 5) = 22 ∧
    PowerSeries.coeff 5 (sepFlatCountGF 5 5) = 52 ∧
    PowerSeries.coeff 6 (sepFlatCountGF 5 5) = 122 ∧
    PowerSeries.coeff 7 (sepFlatCountGF 5 5) = 321 := by
  have hstep : ∀ n : ℕ, PowerSeries.coeff n ((1 - PowerSeries.X - PowerSeries.X ^ 2 -
      3 * PowerSeries.X ^ 3 - 11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 -
        PowerSeries.X ^ 6) * sepFlatCountGF 5 5) = PowerSeries.coeff n 1 :=
    fun n ↦ congrArg (PowerSeries.coeff n) sepFlatCountGF_five_five.1
  have h0' : PowerSeries.constantCoeff (sepFlatCountGF 5 5) = 1 := by
    have := hstep 0; rw [coeff_denom55_mul] at this
    norm_num [PowerSeries.coeff_one] at this; exact this
  have h0 : PowerSeries.coeff 0 (sepFlatCountGF 5 5) = 1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0'
  have h1 : PowerSeries.coeff 1 (sepFlatCountGF 5 5) = 1 := by
    have := hstep 1; rw [coeff_denom55_mul] at this
    norm_num [PowerSeries.coeff_one, h0'] at this; linarith
  have h2 : PowerSeries.coeff 2 (sepFlatCountGF 5 5) = 2 := by
    have := hstep 2; rw [coeff_denom55_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1] at this; linarith
  have h3 : PowerSeries.coeff 3 (sepFlatCountGF 5 5) = 6 := by
    have := hstep 3; rw [coeff_denom55_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1, h2] at this; linarith
  have h4 : PowerSeries.coeff 4 (sepFlatCountGF 5 5) = 22 := by
    have := hstep 4; rw [coeff_denom55_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1, h2, h3] at this; linarith
  have h5 : PowerSeries.coeff 5 (sepFlatCountGF 5 5) = 52 := by
    have := hstep 5; rw [coeff_denom55_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1, h2, h3, h4] at this; linarith
  have h6 : PowerSeries.coeff 6 (sepFlatCountGF 5 5) = 122 := by
    have := hstep 6; rw [coeff_denom55_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1, h2, h3, h4, h5] at this; linarith
  have h7 : PowerSeries.coeff 7 (sepFlatCountGF 5 5) = 321 := by
    have := hstep 7; rw [coeff_denom55_mul] at this
    norm_num [PowerSeries.coeff_one, h0', h1, h2, h3, h4, h5, h6] at this; linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- Exact permutation count `|S_4(2413, 3142, P_4, \widetilde{P}_5)| = 16`. -/
theorem card_sepFlatPred_four_five_four :
    (Finset.univ.filter (SepFlatPred 4 5 4)).card = 16 := by
  have hc := sepFlatCountGF_four_five_coeffs.2.2.2.2.1
  rw [sepFlatCountGF_def, coeff_countGF] at hc
  omega

/-- Exact permutation count `|S_4(2413, 3142, P_5, \widetilde{P}_5)| = 22`. -/
theorem card_sepFlatPred_five_five_four :
    (Finset.univ.filter (SepFlatPred 5 5 4)).card = 22 := by
  have hc := sepFlatCountGF_five_five_coeffs.2.2.2.2.1
  rw [sepFlatCountGF_def, coeff_countGF] at hc
  omega

/-- Exact permutation count `|S_5(2413, 3142, P_5, \widetilde{P}_5)| = 52`. -/
theorem card_sepFlatPred_five_five_five :
    (Finset.univ.filter (SepFlatPred 5 5 5)).card = 52 := by
  have hc := sepFlatCountGF_five_five_coeffs.2.2.2.2.2.1
  rw [sepFlatCountGF_def, coeff_countGF] at hc
  omega

/-- Direct counterexample showing the final corollary of Section 5.6 cannot hold for `F_{4,5}(x)`:
`[x^4] F_{4,5}(x) = 16 ≠ 22`, hence `F_{4,5}(x)` differs from the claimed rational series and
does not cancel `1 - x - x^2 - 3 x^3 - 11 x^4 - 7 x^5 - x^6`. -/
theorem cor512_disproof_four_five :
    PowerSeries.coeff 4 (sepFlatCountGF 4 5) ≠ 22 ∧
      sepFlatCountGF 4 5 ≠
        PowerSeries.invOfUnit
          (1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
            11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) 1 ∧
      (1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
          11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) *
            sepFlatCountGF 4 5 ≠ 1 := by
  have h45 : PowerSeries.coeff 4 (sepFlatCountGF 4 5) = 16 :=
    sepFlatCountGF_four_five_coeffs.2.2.2.2.1
  have h55 : PowerSeries.coeff 4 (sepFlatCountGF 5 5) = 22 :=
    sepFlatCountGF_five_five_coeffs.2.2.2.2.1
  have hne4 : PowerSeries.coeff 4 (sepFlatCountGF 4 5) ≠ 22 := by omega
  have hneSeries : sepFlatCountGF 4 5 ≠ sepFlatCountGF 5 5 := fun heq ↦ by
    rw [heq] at h45; omega
  have hneInv :
      sepFlatCountGF 4 5 ≠
        PowerSeries.invOfUnit
          (1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
            11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) 1 := by
    rw [← sepFlatCountGF_five_five.2]
    exact hneSeries
  have hneMul :
      (1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
          11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) *
            sepFlatCountGF 4 5 ≠ 1 := by
    intro hmul
    have hinv := (eq_mul_invOfUnit_one_iff (R := ℤ) (by simp)).mpr hmul
    rw [one_mul] at hinv
    exact hneInv hinv
  exact ⟨hne4, hneInv, hneMul⟩

/-- Disproof of the claimed Taylor coefficients `58 x^5 + 137 x^6 + 385 x^7` for `F_{5,5}(x)`
(whose actual coefficients are `52, 122, 321`). -/
theorem cor512_disproof_five_five_coeffs :
    PowerSeries.coeff 5 (sepFlatCountGF 5 5) ≠ 58 ∧
      PowerSeries.coeff 6 (sepFlatCountGF 5 5) ≠ 137 ∧
      PowerSeries.coeff 7 (sepFlatCountGF 5 5) ≠ 385 := by
  rcases sepFlatCountGF_five_five_coeffs with ⟨_, _, _, _, _, h5, h6, h7⟩
  omega

/-- Disproof of the claimed Taylor coefficients `58 x^5 + 137 x^6 + 385 x^7` directly for the
rational generating function `(1 - x - x^2 - 3 x^3 - 11 x^4 - 7 x^5 - x^6)⁻¹`. -/
theorem cor512_disproof_invOfUnit_coeffs :
    PowerSeries.coeff 5
        (PowerSeries.invOfUnit
          ((1 : PowerSeries ℤ) - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
            11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) 1) ≠ 58 ∧
      PowerSeries.coeff 6
        (PowerSeries.invOfUnit
          ((1 : PowerSeries ℤ) - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
            11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) 1) ≠ 137 ∧
      PowerSeries.coeff 7
        (PowerSeries.invOfUnit
          ((1 : PowerSeries ℤ) - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 -
            11 * PowerSeries.X ^ 4 - 7 * PowerSeries.X ^ 5 - PowerSeries.X ^ 6) 1) ≠ 385 := by
  rw [← sepFlatCountGF_five_five.2]
  exact cor512_disproof_five_five_coeffs

end UnivariateAndErrata

end Papers.arxiv_2603_03474
