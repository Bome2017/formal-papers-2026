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
# Explicit Rational Generating Functions for Small Parameters

Formalization of the explicit six-statistic rational generating functions and univariate enumerative
corollaries in Section 5 of `main.tex` for
`(j, \ell) \in \{(3,3), (3,4), (3,5), (4,4)\}` (plus the symmetric cases `(4,3)` and `(5,3)` and
the Proposition 4.1 unconstrained flat-POP bridge), proved under standard Lean axioms.

## Main declarations

- **Sparse polynomial numerators and denominators**: `polyFa`, `polyFb` (`F_{3,3}`), `polyFc`,
  `polyFd` (`F_{3,4}`), `polyFe`, `polyFf` (`F_{3,5}`), `polyFg`, `polyFh` (`F_{4,4}`), together
  with their `v = 1` numerators `polyFaV1`, `polyFcV1`, `polyFeV1`, `polyFgV1` and unit
  constant-term theorems (`constantCoeff_polyFb`, `constantCoeff_polyFd`, `constantCoeff_polyFf`,
  `constantCoeff_polyFh`).
- **Six-statistic rational generating functions**: `sepFlatGF_three_three`, `sepFlatGF_three_four`,
  `sepFlatGF_three_five`, `sepFlatGF_four_four`, symmetric `sepFlatGF_four_three`,
  `sepFlatGF_five_three`, and `v = 1` specializations `seriesEvalV1_sepFlatGF_three_three`,
  `seriesEvalV1_sepFlatGF_three_four`, `seriesEvalV1_sepFlatGF_three_five`,
  `seriesEvalV1_sepFlatGF_four_four`.
- **Proposition 4.1 bridge and univariate enumerative corollaries**:
  `sepFlatPred_flatBot3_iff`, `sepFlatPred_flatTop3_iff`, `countGF_avoid_flatTop_flatBot3`,
  `countGF_avoid_flatTop3_flatBot`, `sepFlatCountGF_three_three`, `countGF_avoid_three_three`,
  `sepFlatCountGF_three_four`, `countGF_avoid_three_four`, `sepFlatCountGF_three_five`,
  `countGF_avoid_three_five`, `sepFlatCountGF_four_four`, `sepFlatCountGF_four_three`,
  `sepFlatCountGF_five_three`, and `k`-Fibonacci coefficient identities.

## Source correspondence

Corresponds to `main.tex`:
- Proposition~\ref{Proposition1} (Section 4): `sepFlatPred_flatBot3_iff`,
  `sepFlatPred_flatTop3_iff`, `countGF_avoid_flatTop_flatBot3`, `countGF_avoid_flatTop3_flatBot`.
- Theorem~\ref{33-thm}, `\eqref{338}`, and Corollary 5.2: `sepFlatGF_three_three`,
  `seriesEvalV1_sepFlatGF_three_three`, `sepFlatCountGF_three_three`, `countGF_avoid_three_three`.
- Theorem~\ref{34-thm} and Corollary 5.4: `sepFlatGF_three_four`,
  `seriesEvalV1_sepFlatGF_three_four` (giving the exact `v = 1` numerator rather than the dropped
  exponents in `\eqref{348}`), `sepFlatCountGF_three_four`, `countGF_avoid_three_four`.
- Theorem~\ref{35-thm}, `\eqref{eq:3.6}`, and Corollary 5.6: `sepFlatGF_three_five`,
  `seriesEvalV1_sepFlatGF_three_five`, `sepFlatCountGF_three_five`, `countGF_avoid_three_five`.
- Theorem~\ref{44-thm}, `\eqref{eq:3.3}`, and Corollary 5.8: `sepFlatGF_four_four`,
  `seriesEvalV1_sepFlatGF_four_four`, `sepFlatCountGF_four_four`.

## Formalization Notes

None for the theorem and corollary statements formalized in this module (note that `\eqref{348}`
inside the proof of Theorem~\ref{34-thm} omits squares on `u` and `s`;
`seriesEvalV1_sepFlatGF_three_four` records the exact `v = 1` numerator).
-/

@[expose] public section

namespace Papers.arxiv_2603_03474

open Finset

/-! ### 1. Explicit Sparse Polynomial Numerators and Denominators -/

section ExplicitPolynomials

/-- Numerator `F_a` for `F_{3,3}` (`9` terms). -/
def polyFa : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (-1) 1 0 0 1 1 1 1,
      SparsePoly7.term (1) 1 1 0 1 0 0 1, SparsePoly7.term (-1) 2 0 1 1 2 2 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (1) 3 1 1 2 1 1 2,
      SparsePoly7.term (-1) 3 1 1 2 1 2 2, SparsePoly7.term (-1) 3 1 1 2 2 1 2,
      SparsePoly7.term (1) 3 1 1 2 2 2 2]

/-- Denominator `F_b` for `F_{3,3}` (`3` terms). -/
def polyFb : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (1) 1 1 0 1 0 0 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1]

/-- Numerator `F_c` for `F_{3,4}` (`15` terms). -/
def polyFc : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (-1) 1 0 0 1 1 1 1,
      SparsePoly7.term (1) 1 1 0 1 0 0 1, SparsePoly7.term (-1) 2 0 1 1 2 2 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (1) 3 1 1 2 1 1 2,
      SparsePoly7.term (-1) 3 1 1 2 1 2 2, SparsePoly7.term (-1) 3 1 1 2 2 1 2,
      SparsePoly7.term (-1) 3 1 1 2 2 2 1, SparsePoly7.term (1) 3 1 1 2 2 2 2,
      SparsePoly7.term (1) 3 2 1 2 0 0 1, SparsePoly7.term (1) 4 2 1 3 1 1 2,
      SparsePoly7.term (-1) 4 2 1 3 1 2 2, SparsePoly7.term (-1) 4 2 1 3 2 1 2,
      SparsePoly7.term (1) 4 2 1 3 2 2 2]

/-- Denominator `F_d` for `F_{3,4}` (`4` terms). -/
def polyFd : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (1) 1 1 0 1 0 0 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (1) 3 2 1 2 0 0 1]

/-- Numerator `F_e` for `F_{3,5}` (`21` terms). -/
def polyFe : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (-1) 1 0 0 1 1 1 1,
      SparsePoly7.term (1) 1 1 0 1 0 0 1, SparsePoly7.term (-1) 2 0 1 1 2 2 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (1) 3 1 1 2 1 1 2,
      SparsePoly7.term (-1) 3 1 1 2 1 2 2, SparsePoly7.term (-1) 3 1 1 2 2 1 2,
      SparsePoly7.term (-1) 3 1 1 2 2 2 1, SparsePoly7.term (1) 3 1 1 2 2 2 2,
      SparsePoly7.term (1) 3 2 1 2 0 0 1, SparsePoly7.term (1) 4 2 1 3 1 1 2,
      SparsePoly7.term (-1) 4 2 1 3 1 2 2, SparsePoly7.term (-1) 4 2 1 3 2 1 2,
      SparsePoly7.term (-1) 4 2 1 3 2 2 1, SparsePoly7.term (1) 4 2 1 3 2 2 2,
      SparsePoly7.term (1) 4 3 1 3 0 0 1, SparsePoly7.term (1) 5 3 1 4 1 1 2,
      SparsePoly7.term (-1) 5 3 1 4 1 2 2, SparsePoly7.term (-1) 5 3 1 4 2 1 2,
      SparsePoly7.term (1) 5 3 1 4 2 2 2]

/-- Denominator `F_f` for `F_{3,5}` (`5` terms). -/
def polyFf : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (1) 1 1 0 1 0 0 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (1) 3 2 1 2 0 0 1,
      SparsePoly7.term (1) 4 3 1 3 0 0 1]

/-- Numerator `F_g` for `F_{4,4}` (`49` terms). -/
def polyFg : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (-1) 1 0 0 1 1 1 1,
      SparsePoly7.term (1) 1 1 0 1 0 0 1, SparsePoly7.term (-1) 2 0 1 1 2 2 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (-1) 3 0 2 1 3 3 1,
      SparsePoly7.term (-1) 3 1 1 1 2 2 2, SparsePoly7.term (1) 3 1 1 2 1 1 2,
      SparsePoly7.term (-1) 3 1 1 2 1 2 2, SparsePoly7.term (-1) 3 1 1 2 2 1 2,
      SparsePoly7.term (-1) 3 1 1 2 2 2 1, SparsePoly7.term (1) 3 1 1 2 2 2 2,
      SparsePoly7.term (1) 3 1 2 1 0 0 1, SparsePoly7.term (1) 3 2 1 1 0 0 2,
      SparsePoly7.term (1) 3 2 1 2 0 0 1, SparsePoly7.term (1) 4 1 2 2 1 1 2,
      SparsePoly7.term (-1) 4 1 2 2 1 3 2, SparsePoly7.term (-1) 4 1 2 2 3 1 2,
      SparsePoly7.term (1) 4 1 2 2 3 3 2, SparsePoly7.term (1) 4 2 1 2 1 1 3,
      SparsePoly7.term (-1) 4 2 1 2 1 2 3, SparsePoly7.term (-1) 4 2 1 2 2 1 3,
      SparsePoly7.term (-1) 4 2 1 2 2 2 2, SparsePoly7.term (1) 4 2 1 2 2 2 3,
      SparsePoly7.term (1) 4 2 1 3 1 1 2, SparsePoly7.term (-1) 4 2 1 3 1 2 2,
      SparsePoly7.term (-1) 4 2 1 3 2 1 2, SparsePoly7.term (1) 4 2 1 3 2 2 2,
      SparsePoly7.term (1) 4 3 1 2 0 0 2, SparsePoly7.term (1) 5 1 3 2 2 2 2,
      SparsePoly7.term (-1) 5 1 3 2 2 3 2, SparsePoly7.term (-1) 5 1 3 2 3 2 2,
      SparsePoly7.term (1) 5 1 3 2 3 3 2, SparsePoly7.term (1) 5 3 1 3 1 1 3,
      SparsePoly7.term (-1) 5 3 1 3 1 2 3, SparsePoly7.term (-1) 5 3 1 3 2 1 3,
      SparsePoly7.term (1) 5 3 1 3 2 2 3, SparsePoly7.term (1) 6 2 3 2 2 2 3,
      SparsePoly7.term (-1) 6 2 3 2 2 3 3, SparsePoly7.term (-1) 6 2 3 2 3 2 3,
      SparsePoly7.term (1) 6 2 3 2 3 3 3, SparsePoly7.term (1) 6 2 3 3 2 2 2,
      SparsePoly7.term (-1) 6 2 3 3 2 3 2, SparsePoly7.term (-1) 6 2 3 3 3 2 2,
      SparsePoly7.term (1) 6 2 3 3 3 3 2, SparsePoly7.term (1) 7 3 3 3 2 2 3,
      SparsePoly7.term (-1) 7 3 3 3 2 3 3, SparsePoly7.term (-1) 7 3 3 3 3 2 3,
      SparsePoly7.term (1) 7 3 3 3 3 3 3]

/-- Denominator `F_h` for `F_{4,4}` (`7` terms). -/
def polyFh : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (1) 1 1 0 1 0 0 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (1) 3 1 2 1 0 0 1,
      SparsePoly7.term (1) 3 2 1 1 0 0 2, SparsePoly7.term (1) 3 2 1 2 0 0 1,
      SparsePoly7.term (1) 4 3 1 2 0 0 2]

/-- Numerator for `F_{3,3}(x, p, q, u, 1, s, t)` (`5` terms). -/
def polyFaV1 : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (-1) 1 0 0 1 0 1 1,
      SparsePoly7.term (1) 1 1 0 1 0 0 1, SparsePoly7.term (-1) 2 0 1 1 0 2 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1]

/-- Numerator for `F_{3,4}(x, p, q, u, 1, s, t)` (`7` terms). -/
def polyFcV1 : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (-1) 1 0 0 1 0 1 1,
      SparsePoly7.term (1) 1 1 0 1 0 0 1, SparsePoly7.term (-1) 2 0 1 1 0 2 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (-1) 3 1 1 2 0 2 1,
      SparsePoly7.term (1) 3 2 1 2 0 0 1]

/-- Numerator `M_1` for `F_{3,5}(x, p, q, u, 1, s, t)` (`9` terms). -/
def polyFeV1 : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (-1) 1 0 0 1 0 1 1,
      SparsePoly7.term (1) 1 1 0 1 0 0 1, SparsePoly7.term (-1) 2 0 1 1 0 2 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (-1) 3 1 1 2 0 2 1,
      SparsePoly7.term (1) 3 2 1 2 0 0 1, SparsePoly7.term (-1) 4 2 1 3 0 2 1,
      SparsePoly7.term (1) 4 3 1 3 0 0 1]

/-- Numerator `G_1` for `F_{4,4}(x, p, q, u, 1, s, t)` (`13` terms). -/
def polyFgV1 : SparsePoly7 :=
  SparsePoly7.ofList
    [ SparsePoly7.term (-1) 0 0 0 0 0 0 0, SparsePoly7.term (-1) 1 0 0 1 0 1 1,
      SparsePoly7.term (1) 1 1 0 1 0 0 1, SparsePoly7.term (-1) 2 0 1 1 0 2 1,
      SparsePoly7.term (1) 2 1 1 1 0 0 1, SparsePoly7.term (-1) 3 0 2 1 0 3 1,
      SparsePoly7.term (-1) 3 1 1 1 0 2 2, SparsePoly7.term (-1) 3 1 1 2 0 2 1,
      SparsePoly7.term (1) 3 1 2 1 0 0 1, SparsePoly7.term (1) 3 2 1 1 0 0 2,
      SparsePoly7.term (1) 3 2 1 2 0 0 1, SparsePoly7.term (-1) 4 2 1 2 0 2 2,
      SparsePoly7.term (1) 4 3 1 2 0 0 2]

/-- The constant coefficient of `polyFb.toSeries` is `-1`. -/
@[simp] theorem constantCoeff_polyFb : PowerSeries.constantCoeff polyFb.toSeries = -1 :=
  SparsePoly7.constantCoeff_toSeries_eq_neg_one (by decide)

/-- The constant coefficient of `polyFd.toSeries` is `-1`. -/
@[simp] theorem constantCoeff_polyFd : PowerSeries.constantCoeff polyFd.toSeries = -1 :=
  SparsePoly7.constantCoeff_toSeries_eq_neg_one (by decide)

/-- The constant coefficient of `polyFf.toSeries` is `-1`. -/
@[simp] theorem constantCoeff_polyFf : PowerSeries.constantCoeff polyFf.toSeries = -1 :=
  SparsePoly7.constantCoeff_toSeries_eq_neg_one (by decide)

/-- The constant coefficient of `polyFh.toSeries` is `-1`. -/
@[simp] theorem constantCoeff_polyFh : PowerSeries.constantCoeff polyFh.toSeries = -1 :=
  SparsePoly7.constantCoeff_toSeries_eq_neg_one (by decide)

end ExplicitPolynomials

/-! ### 2. Computable `SparsePoly7` Bridge for the Stankova Functional System -/

section SparseSystemBridge

private lemma fin6_cases_small (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  rcases i with ⟨n, hn⟩; simp only [Fin.ext_iff]; omega

private lemma evalVars_u_s_eq (c : CoeffPoly) :
    evalVars varP varQ varU 1 varS 1 c = evalT1 (evalV1 c) := by
  have h : evalVars varP varQ varU 1 varS 1 = evalT1.comp evalV1 := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ ?_
    rcases fin6_cases_small i with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [RingHom.comp_apply, ← varP_def, evalVars_varP, evalV1_varP, evalT1_varP]
    · simp only [RingHom.comp_apply, ← varQ_def, evalVars_varQ, evalV1_varQ, evalT1_varQ]
    · simp only [RingHom.comp_apply, ← varU_def, evalVars_varU, evalV1_varU, evalT1_varU]
    · simp only [RingHom.comp_apply, ← varV_def, evalVars_varV, evalV1_varV, map_one]
    · simp only [RingHom.comp_apply, ← varS_def, evalVars_varS, evalV1_varS, evalT1_varS]
    · simp only [RingHom.comp_apply, ← varT_def, evalVars_varT, evalV1_varT, evalT1_varT]
  exact RingHom.congr_fun h c

private lemma evalVars_u_eq (c : CoeffPoly) :
    evalVars varP varQ varU 1 1 1 c = evalT1 (evalS1 (evalV1 c)) := by
  have h : evalVars varP varQ varU 1 1 1 = evalT1.comp (evalS1.comp evalV1) := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ ?_
    rcases fin6_cases_small i with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [RingHom.comp_apply, ← varP_def, evalVars_varP, evalV1_varP, evalS1_varP,
        evalT1_varP]
    · simp only [RingHom.comp_apply, ← varQ_def, evalVars_varQ, evalV1_varQ, evalS1_varQ,
        evalT1_varQ]
    · simp only [RingHom.comp_apply, ← varU_def, evalVars_varU, evalV1_varU, evalS1_varU,
        evalT1_varU]
    · simp only [RingHom.comp_apply, ← varV_def, evalVars_varV, evalV1_varV, map_one]
    · simp only [RingHom.comp_apply, ← varS_def, evalVars_varS, evalV1_varS, evalS1_varS, map_one]
    · simp only [RingHom.comp_apply, ← varT_def, evalVars_varT, evalV1_varT, evalS1_varT,
        evalT1_varT]
  exact RingHom.congr_fun h c

private lemma evalVars_v_t_eq (c : CoeffPoly) :
    evalVars varP varQ 1 varV 1 varT c = evalS1 (evalU1 c) := by
  have h : evalVars varP varQ 1 varV 1 varT = evalS1.comp evalU1 := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ ?_
    rcases fin6_cases_small i with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [RingHom.comp_apply, ← varP_def, evalVars_varP, evalU1_varP, evalS1_varP]
    · simp only [RingHom.comp_apply, ← varQ_def, evalVars_varQ, evalU1_varQ, evalS1_varQ]
    · simp only [RingHom.comp_apply, ← varU_def, evalVars_varU, evalU1_varU, map_one]
    · simp only [RingHom.comp_apply, ← varV_def, evalVars_varV, evalU1_varV, evalS1_varV]
    · simp only [RingHom.comp_apply, ← varS_def, evalVars_varS, evalU1_varS, evalS1_varS]
    · simp only [RingHom.comp_apply, ← varT_def, evalVars_varT, evalU1_varT, evalS1_varT]
  exact RingHom.congr_fun h c

private lemma C_evalVars_u_s (c : CoeffPoly) :
    PowerSeries.C (evalVars varP varQ varU 1 varS 1 c) =
      seriesEvalT1 (seriesEvalV1 (PowerSeries.C c)) := by
  rw [evalVars_u_s_eq, seriesEvalV1_C, seriesEvalT1_C]

private lemma C_evalVars_u (c : CoeffPoly) :
    PowerSeries.C (evalVars varP varQ varU 1 1 1 c) =
      seriesEvalT1 (seriesEvalS1 (seriesEvalV1 (PowerSeries.C c))) := by
  rw [evalVars_u_eq, seriesEvalV1_C, seriesEvalS1_C, seriesEvalT1_C]

private lemma C_evalVars_vst (c : CoeffPoly) :
    PowerSeries.C (evalVars varP varQ 1 varV varS varT c) =
      seriesEvalU1 (PowerSeries.C c) := by
  rw [← evalU1_def, seriesEvalU1_C]

private lemma C_evalVars_v_t (c : CoeffPoly) :
    PowerSeries.C (evalVars varP varQ 1 varV 1 varT c) =
      seriesEvalS1 (seriesEvalU1 (PowerSeries.C c)) := by
  rw [evalVars_v_t_eq, seriesEvalU1_C, seriesEvalS1_C]

private def spUVST : SparsePoly7 :=
  SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varS * SparsePoly7.varT

private def spPUVT : SparsePoly7 :=
  SparsePoly7.varP * SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varT

private def spPQUV : SparsePoly7 :=
  SparsePoly7.varP * SparsePoly7.varQ * SparsePoly7.varU * SparsePoly7.varV

private def spP2QUV : SparsePoly7 :=
  SparsePoly7.varP ^ 2 * SparsePoly7.varQ * SparsePoly7.varU * SparsePoly7.varV

private def spQUVS : SparsePoly7 :=
  SparsePoly7.varQ * SparsePoly7.varU * SparsePoly7.varV * SparsePoly7.varS

private def spBot22 : SparsePoly7 :=
  SparsePoly7.varP * SparsePoly7.varU ^ 2 * SparsePoly7.varV * SparsePoly7.varS *
    SparsePoly7.varT ^ 2

private def spBot32 : SparsePoly7 :=
  spBot22 +
    SparsePoly7.varQ * SparsePoly7.varU * SparsePoly7.varV ^ 2 * SparsePoly7.varS ^ 2 *
      SparsePoly7.varT

private def spTopCoeff : ℕ → ℕ → SparsePoly7
  | 2, 1 => spUVST
  | 2, 2 => spBot22
  | 3, 1 => spUVST
  | _, _ => 0

private def spBotCoeff : ℕ → ℕ → SparsePoly7
  | 2, 1 => spUVST
  | 2, 2 => spBot22
  | 3, 1 => spUVST
  | 3, 2 => spBot32
  | 4, 1 => spUVST
  | _, _ => 0

private lemma toSeries_spUVST : spUVST.toSeries = PowerSeries.C (varU * varV * varS * varT) := by
  simp [spUVST]

private lemma toSeries_spPUVT : spPUVT.toSeries = PowerSeries.C (varP * varU * varV * varT) := by
  simp [spPUVT]

private lemma toSeries_spPQUV : spPQUV.toSeries = PowerSeries.C (varP * varQ * varU * varV) := by
  simp [spPQUV]

private lemma toSeries_spP2QUV :
    spP2QUV.toSeries = PowerSeries.C (varP ^ 2 * varQ * varU * varV) := by
  simp [spP2QUV]

private lemma toSeries_spQUVS : spQUVS.toSeries = PowerSeries.C (varQ * varU * varV * varS) := by
  simp [spQUVS]

private lemma toSeries_spBot22 :
    spBot22.toSeries = PowerSeries.C (varP * varU ^ 2 * varV * varS * varT ^ 2) := by
  simp [spBot22]

private lemma toSeries_spBot32 :
    spBot32.toSeries =
      PowerSeries.C (varP * varU ^ 2 * varV * varS * varT ^ 2 +
        varQ * varU * varV ^ 2 * varS ^ 2 * varT) := by
  simp [spBot32, toSeries_spBot22]

private def spSumIcc1 : ℕ → (ℕ → SparsePoly7) → SparsePoly7
  | 0, _ => 0
  | n + 1, f => spSumIcc1 n f + f (n + 1)

private lemma toSeries_spSumIcc1 (n : ℕ) (f : ℕ → SparsePoly7) :
    (spSumIcc1 n f).toSeries = ∑ k ∈ Finset.Icc 1 n, (f k).toSeries := by
  induction n with
  | zero => simp [spSumIcc1]
  | succ n ih =>
    rw [spSumIcc1, SparsePoly7.toSeries_add, ih, Finset.sum_Icc_succ_top (by omega)]

private def spLeftP (j l i : ℕ) : SparsePoly7 :=
  spPQUV * SparsePoly7.varX *
    spSumIcc1 (l - 3) fun a ↦
      (spTopCoeff (j - i) a).evalV1.evalT1 * SparsePoly7.varX ^ a *
        ((spBotCoeff (l - a - 1) i).evalU1 * SparsePoly7.varX ^ i)

private def spLeftQ (j l i : ℕ) : SparsePoly7 :=
  spP2QUV * SparsePoly7.varX *
    spSumIcc1 (l - 3) fun a ↦
      (spTopCoeff (j - i) a).evalV1.evalS1.evalT1 * SparsePoly7.varX ^ a *
        ((spBotCoeff (l - a - 1) i).evalU1.evalS1 * SparsePoly7.varX ^ i)

private def spRightP (l i : ℕ) : SparsePoly7 :=
  spQUVS * SparsePoly7.varX * ((spBotCoeff (l - 1) i).evalU1 * SparsePoly7.varX ^ i)

private def spRightQ (l i : ℕ) : SparsePoly7 :=
  spPQUV * SparsePoly7.varX * ((spBotCoeff (l - 1) i).evalU1.evalS1 * SparsePoly7.varX ^ i)

private def spSysP (j l : ℕ) : SparsePoly7 :=
  1 + spUVST * SparsePoly7.varX +
    spSumIcc1 (j - 2) fun i ↦ spLeftP j l i + spRightP l i

private def spSysQ (j l : ℕ) : SparsePoly7 :=
  spPUVT * SparsePoly7.varX +
    spSumIcc1 (j - 2) fun i ↦ spLeftQ j l i + spRightQ l i

private lemma toSeries_spSys_of_small {j l : ℕ}
    (hH : ∀ i ∈ Finset.Icc 1 (j - 2), min (i - 1) (l - 4) = 0)
    (hUV : ∀ i ∈ Finset.Icc 1 (j - 2), ∀ a ∈ Finset.Icc 1 (l - 3),
      (spTopCoeff (j - i) a).toSeries = PowerSeries.C (UPoly j i a) ∧
      (spBotCoeff (l - a - 1) i).toSeries = PowerSeries.C (VPoly l a i))
    (hW : ∀ i ∈ Finset.Icc 1 (j - 2),
      (spBotCoeff (l - 1) i).toSeries = PowerSeries.C (WPoly l i)) :
    (spSysP j l).toSeries = stankovaSysP j l ∧ (spSysQ j l).toSeries = stankovaSysQ j l := by
  have hLP : ∀ i ∈ Finset.Icc 1 (j - 2), (spLeftP j l i).toSeries = stankovaLeftP j l i := by
    intro i hi
    rw [spLeftP, SparsePoly7.toSeries_mul, SparsePoly7.toSeries_mul, toSeries_spPQUV,
      SparsePoly7.toSeries_varX, toSeries_spSumIcc1, stankovaLeftP_def]
    refine congrArg (PowerSeries.C (varP * varQ * varU * varV) * xInd * ·) ?_
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨hU, hV⟩ := hUV i hi a ha
    rw [SparsePoly7.toSeries_mul, SparsePoly7.toSeries_mul, SparsePoly7.toSeries_mul,
      SparsePoly7.toSeries_pow, SparsePoly7.toSeries_pow, SparsePoly7.toSeries_varX,
      SparsePoly7.toSeries_evalT1, SparsePoly7.toSeries_evalV1, SparsePoly7.toSeries_evalU1,
      hU, hV, C_evalVars_u_s, C_evalVars_vst]
  have hLQ : ∀ i ∈ Finset.Icc 1 (j - 2), (spLeftQ j l i).toSeries = stankovaLeftQ j l i := by
    intro i hi
    rw [spLeftQ, SparsePoly7.toSeries_mul, SparsePoly7.toSeries_mul, toSeries_spP2QUV,
      SparsePoly7.toSeries_varX, toSeries_spSumIcc1, stankovaLeftQ_def]
    refine congrArg (PowerSeries.C (varP ^ 2 * varQ * varU * varV) * xInd * ·) ?_
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨hU, hV⟩ := hUV i hi a ha
    rw [SparsePoly7.toSeries_mul, SparsePoly7.toSeries_mul, SparsePoly7.toSeries_mul,
      SparsePoly7.toSeries_pow, SparsePoly7.toSeries_pow, SparsePoly7.toSeries_varX,
      SparsePoly7.toSeries_evalT1, SparsePoly7.toSeries_evalS1, SparsePoly7.toSeries_evalV1,
      SparsePoly7.toSeries_evalS1, SparsePoly7.toSeries_evalU1, hU, hV, C_evalVars_u,
      C_evalVars_v_t]
  have hRP : ∀ i ∈ Finset.Icc 1 (j - 2), (spRightP l i).toSeries = stankovaRightP j l i := by
    intro i hi
    rw [spRightP, stankovaRightP_def, hH i hi, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.sum_empty, add_zero]
    rw [SparsePoly7.toSeries_mul, SparsePoly7.toSeries_mul, SparsePoly7.toSeries_mul,
      SparsePoly7.toSeries_pow, SparsePoly7.toSeries_varX, toSeries_spQUVS,
      SparsePoly7.toSeries_evalU1, hW i hi, C_evalVars_vst]
  have hRQ : ∀ i ∈ Finset.Icc 1 (j - 2), (spRightQ l i).toSeries = stankovaRightQ j l i := by
    intro i hi
    rw [spRightQ, stankovaRightQ_def, hH i hi, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
      Finset.sum_empty, add_zero]
    rw [SparsePoly7.toSeries_mul, SparsePoly7.toSeries_mul, SparsePoly7.toSeries_mul,
      SparsePoly7.toSeries_pow, SparsePoly7.toSeries_varX, toSeries_spPQUV,
      SparsePoly7.toSeries_evalS1, SparsePoly7.toSeries_evalU1, hW i hi, C_evalVars_v_t]
  refine ⟨?_, ?_⟩
  · rw [spSysP, stankovaSysP_def, SparsePoly7.toSeries_add, SparsePoly7.toSeries_add,
      SparsePoly7.toSeries_one, SparsePoly7.toSeries_mul, toSeries_spUVST,
      SparsePoly7.toSeries_varX, toSeries_spSumIcc1]
    refine congrArg (1 + PowerSeries.C (varU * varV * varS * varT) * xInd + ·) ?_
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [SparsePoly7.toSeries_add, hLP i hi, hRP i hi]
  · rw [spSysQ, stankovaSysQ_def, SparsePoly7.toSeries_add, SparsePoly7.toSeries_mul,
      toSeries_spPUVT, SparsePoly7.toSeries_varX, toSeries_spSumIcc1]
    refine congrArg (PowerSeries.C (varP * varU * varV * varT) * xInd + ·) ?_
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [SparsePoly7.toSeries_add, hLQ i hi, hRQ i hi]

private lemma toSeries_spSys_33 :
    (spSysP 3 3).toSeries = stankovaSysP 3 3 ∧ (spSysQ 3 3).toSeries = stankovaSysQ 3 3 := by
  refine toSeries_spSys_of_small (fun i hi ↦ ?_) (fun i hi a ha ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_Icc] at hi; omega
  · simp only [Finset.mem_Icc] at ha; omega
  · simp only [Finset.mem_Icc] at hi
    obtain rfl : i = 1 := by omega
    rw [WPoly_def]
    change (spBotCoeff 2 1).toSeries = PowerSeries.C (sepBotCoeff 2 1)
    rw [sepBotCoeff_two_init.2.1]
    exact toSeries_spUVST

private lemma toSeries_spSys_34 :
    (spSysP 3 4).toSeries = stankovaSysP 3 4 ∧ (spSysQ 3 4).toSeries = stankovaSysQ 3 4 := by
  refine toSeries_spSys_of_small (fun i hi ↦ ?_) (fun i hi a ha ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_Icc] at hi; omega
  · simp only [Finset.mem_Icc] at hi ha
    obtain rfl : i = 1 := by omega
    obtain rfl : a = 1 := by omega
    rw [UPoly_def, VPoly_def]
    change (spTopCoeff 2 1).toSeries = PowerSeries.C (sepTopCoeff 2 1) ∧
      (spBotCoeff 2 1).toSeries = PowerSeries.C (sepBotCoeff 2 1)
    rw [sepTopCoeff_two_init.2.1, sepBotCoeff_two_init.2.1]
    exact ⟨toSeries_spUVST, toSeries_spUVST⟩
  · simp only [Finset.mem_Icc] at hi
    obtain rfl : i = 1 := by omega
    rw [WPoly_def]
    change (spBotCoeff 3 1).toSeries = PowerSeries.C (sepBotCoeff 3 1)
    rw [sepBotCoeff_three_init.2.1]
    exact toSeries_spUVST

private lemma toSeries_spSys_35 :
    (spSysP 3 5).toSeries = stankovaSysP 3 5 ∧ (spSysQ 3 5).toSeries = stankovaSysQ 3 5 := by
  refine toSeries_spSys_of_small (fun i hi ↦ ?_) (fun i hi a ha ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_Icc] at hi; omega
  · simp only [Finset.mem_Icc] at hi ha
    obtain rfl : i = 1 := by omega
    rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl
    · rw [UPoly_def, VPoly_def]
      change (spTopCoeff 2 1).toSeries = PowerSeries.C (sepTopCoeff 2 1) ∧
        (spBotCoeff 3 1).toSeries = PowerSeries.C (sepBotCoeff 3 1)
      rw [sepTopCoeff_two_init.2.1, sepBotCoeff_three_init.2.1]
      exact ⟨toSeries_spUVST, toSeries_spUVST⟩
    · rw [UPoly_def, VPoly_def]
      change (spTopCoeff 2 2).toSeries = PowerSeries.C (sepTopCoeff 2 2) ∧
        (spBotCoeff 2 1).toSeries = PowerSeries.C (sepBotCoeff 2 1)
      rw [sepTopCoeff_two_init.2.2, sepBotCoeff_two_init.2.1]
      exact ⟨toSeries_spBot22, toSeries_spUVST⟩
  · simp only [Finset.mem_Icc] at hi
    obtain rfl : i = 1 := by omega
    rw [WPoly_def]
    change (spBotCoeff 4 1).toSeries = PowerSeries.C (sepBotCoeff 4 1)
    rw [sepBotCoeff_four_init.2.1]
    exact toSeries_spUVST

private lemma toSeries_spSys_44 :
    (spSysP 4 4).toSeries = stankovaSysP 4 4 ∧ (spSysQ 4 4).toSeries = stankovaSysQ 4 4 := by
  refine toSeries_spSys_of_small (fun i hi ↦ ?_) (fun i hi a ha ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_Icc] at hi; omega
  · simp only [Finset.mem_Icc] at hi ha
    obtain rfl : a = 1 := by omega
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [UPoly_def, VPoly_def]
      change (spTopCoeff 3 1).toSeries = PowerSeries.C (sepTopCoeff 3 1) ∧
        (spBotCoeff 2 1).toSeries = PowerSeries.C (sepBotCoeff 2 1)
      rw [sepTopCoeff_three_init.2.1, sepBotCoeff_two_init.2.1]
      exact ⟨toSeries_spUVST, toSeries_spUVST⟩
    · rw [UPoly_def, VPoly_def]
      change (spTopCoeff 2 1).toSeries = PowerSeries.C (sepTopCoeff 2 1) ∧
        (spBotCoeff 2 2).toSeries = PowerSeries.C (sepBotCoeff 2 2)
      rw [sepTopCoeff_two_init.2.1, sepBotCoeff_two_init.2.2]
      exact ⟨toSeries_spUVST, toSeries_spBot22⟩
  · simp only [Finset.mem_Icc] at hi
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [WPoly_def]
      change (spBotCoeff 3 1).toSeries = PowerSeries.C (sepBotCoeff 3 1)
      rw [sepBotCoeff_three_init.2.1]
      exact toSeries_spUVST
    · rw [WPoly_def]
      change (spBotCoeff 3 2).toSeries = PowerSeries.C (sepBotCoeff 3 2)
      rw [sepBotCoeff_three_init.2.2.1]
      exact toSeries_spBot32

private lemma rational_of_spSys {j l : ℕ} (hj3 : 3 ≤ j) (hl3 : 3 ≤ l) (hl5 : l ≤ 5)
    {polyN polyD : SparsePoly7}
    (hSysSP : (spSysP j l).toSeries = stankovaSysP j l ∧
      (spSysQ j l).toSeries = stankovaSysQ j l)
    (hDeq : ((spSysQ j l).evalV1 - 1).equiv polyD = true)
    (hNeq : (((spSysQ j l).evalV1 - 1) * spSysP j l +
      spSysQ j l * (1 - (spSysP j l).evalV1)).equiv polyN = true) :
    polyD.toSeries * sepFlatGF j l = polyN.toSeries ∧
      sepFlatGF j l = polyN.toSeries * PowerSeries.invOfUnit polyD.toSeries (-1) := by
  have hSys := sepFlatGF_rational_system (j := j) (l := l) hj3 hl3 hl5
  have hD : seriesEvalV1 (stankovaSysQ j l) - 1 = polyD.toSeries := by
    rw [← hSysSP.2, ← SparsePoly7.toSeries_evalV1, ← SparsePoly7.toSeries_one,
      ← SparsePoly7.toSeries_sub]
    exact SparsePoly7.toSeries_eq_of_equiv hDeq
  have hN : (seriesEvalV1 (stankovaSysQ j l) - 1) * stankovaSysP j l +
      stankovaSysQ j l * (1 - seriesEvalV1 (stankovaSysP j l)) = polyN.toSeries := by
    rw [← hSysSP.1, ← hSysSP.2, ← SparsePoly7.toSeries_evalV1, ← SparsePoly7.toSeries_evalV1,
      ← SparsePoly7.toSeries_one, ← SparsePoly7.toSeries_sub, ← SparsePoly7.toSeries_sub,
      ← SparsePoly7.toSeries_mul, ← SparsePoly7.toSeries_mul, ← SparsePoly7.toSeries_add]
    exact SparsePoly7.toSeries_eq_of_equiv hNeq
  dsimp only at hSys
  rw [hN, hD] at hSys
  exact hSys

private lemma evalV1_of_rational {j l : ℕ} {polyN polyD polyNV1 : SparsePoly7}
    (h : polyD.toSeries * sepFlatGF j l = polyN.toSeries)
    (hDv : polyD.evalV1.equiv polyD = true) (hNv : polyN.evalV1.equiv polyNV1 = true)
    (hD0 : PowerSeries.constantCoeff polyD.toSeries = -1) :
    polyD.toSeries * seriesEvalV1 (sepFlatGF j l) = polyNV1.toSeries ∧
      seriesEvalV1 (sepFlatGF j l) =
        polyNV1.toSeries * PowerSeries.invOfUnit polyD.toSeries (-1) := by
  have h1 := congrArg seriesEvalV1 h
  rw [map_mul, ← SparsePoly7.toSeries_evalV1, SparsePoly7.toSeries_eq_of_equiv hDv,
    ← SparsePoly7.toSeries_evalV1, SparsePoly7.toSeries_eq_of_equiv hNv] at h1
  exact ⟨h1, (eq_mul_invOfUnit_neg_one_iff hD0).mpr h1⟩

private lemma symm_of_rational {j l : ℕ} {polyN polyD : SparsePoly7}
    (h : polyD.toSeries * sepFlatGF j l = polyN.toSeries)
    (hD0 : polyD.swapUSTV.xZeroTerms.equiv (-1) = true) :
    polyD.swapUSTV.toSeries * sepFlatGF l j = polyN.swapUSTV.toSeries ∧
      sepFlatGF l j =
        polyN.swapUSTV.toSeries * PowerSeries.invOfUnit polyD.swapUSTV.toSeries (-1) := by
  have h1 := congrArg seriesSwapUSTV h
  rw [map_mul, sepFlatGF_symm, ← SparsePoly7.toSeries_swapUSTV,
    ← SparsePoly7.toSeries_swapUSTV] at h1
  exact ⟨h1, (eq_mul_invOfUnit_neg_one_iff
    (SparsePoly7.constantCoeff_toSeries_eq_neg_one hD0)).mpr h1⟩

end SparseSystemBridge

/-! ### 3. Six-Statistic Rational Generating Functions -/

section SixStatisticRationalGFs

/-- Six-statistic rational generating function for `S_n(2413, 3142, P_3, \widetilde{P}_3)`:
`F_b \cdot F_{3,3} = F_a` and `F_{3,3} = F_a \cdot F_b^{-1}`. -/
theorem sepFlatGF_three_three :
    polyFb.toSeries * sepFlatGF 3 3 = polyFa.toSeries ∧
      sepFlatGF 3 3 = polyFa.toSeries * PowerSeries.invOfUnit polyFb.toSeries (-1) :=
  rational_of_spSys (j := 3) (l := 3) le_rfl le_rfl (by decide) toSeries_spSys_33
    (by decide) (by decide)

/-- Specialization at `v = 1` of `F_{3,3}`:
`F_b \cdot F_{3,3}(x, p, q, u, 1, s, t) = F_{a,v=1}`. -/
theorem seriesEvalV1_sepFlatGF_three_three :
    polyFb.toSeries * seriesEvalV1 (sepFlatGF 3 3) = polyFaV1.toSeries ∧
      seriesEvalV1 (sepFlatGF 3 3) =
        polyFaV1.toSeries * PowerSeries.invOfUnit polyFb.toSeries (-1) :=
  evalV1_of_rational sepFlatGF_three_three.1 (by decide) (by decide) constantCoeff_polyFb

/-- Six-statistic rational generating function for `S_n(2413, 3142, P_3, \widetilde{P}_4)`:
`F_d \cdot F_{3,4} = F_c` and `F_{3,4} = F_c \cdot F_d^{-1}`. -/
theorem sepFlatGF_three_four :
    polyFd.toSeries * sepFlatGF 3 4 = polyFc.toSeries ∧
      sepFlatGF 3 4 = polyFc.toSeries * PowerSeries.invOfUnit polyFd.toSeries (-1) :=
  rational_of_spSys (j := 3) (l := 4) le_rfl (by decide) (by decide) toSeries_spSys_34
    (by decide) (by decide)

/-- Specialization at `v = 1` of `F_{3,4}`:
`F_d \cdot F_{3,4}(x, p, q, u, 1, s, t) = F_{c,v=1}`. -/
theorem seriesEvalV1_sepFlatGF_three_four :
    polyFd.toSeries * seriesEvalV1 (sepFlatGF 3 4) = polyFcV1.toSeries ∧
      seriesEvalV1 (sepFlatGF 3 4) =
        polyFcV1.toSeries * PowerSeries.invOfUnit polyFd.toSeries (-1) :=
  evalV1_of_rational sepFlatGF_three_four.1 (by decide) (by decide) constantCoeff_polyFd

/-- Six-statistic rational generating function for `S_n(2413, 3142, P_4, \widetilde{P}_3)`
by reverse-complement symmetry from `(3, 4)`. -/
theorem sepFlatGF_four_three :
    polyFd.swapUSTV.toSeries * sepFlatGF 4 3 = polyFc.swapUSTV.toSeries ∧
      sepFlatGF 4 3 =
        polyFc.swapUSTV.toSeries * PowerSeries.invOfUnit polyFd.swapUSTV.toSeries (-1) :=
  symm_of_rational sepFlatGF_three_four.1 (by decide)

/-- Six-statistic rational generating function for `S_n(2413, 3142, P_3, \widetilde{P}_5)`:
`F_f \cdot F_{3,5} = F_e` and `F_{3,5} = F_e \cdot F_f^{-1}`. -/
theorem sepFlatGF_three_five :
    polyFf.toSeries * sepFlatGF 3 5 = polyFe.toSeries ∧
      sepFlatGF 3 5 = polyFe.toSeries * PowerSeries.invOfUnit polyFf.toSeries (-1) :=
  rational_of_spSys (j := 3) (l := 5) le_rfl (by decide) le_rfl toSeries_spSys_35
    (by decide) (by decide)

/-- Specialization at `v = 1` of `F_{3,5}`:
`F_f \cdot F_{3,5}(x, p, q, u, 1, s, t) = M_1`. -/
theorem seriesEvalV1_sepFlatGF_three_five :
    polyFf.toSeries * seriesEvalV1 (sepFlatGF 3 5) = polyFeV1.toSeries ∧
      seriesEvalV1 (sepFlatGF 3 5) =
        polyFeV1.toSeries * PowerSeries.invOfUnit polyFf.toSeries (-1) :=
  evalV1_of_rational sepFlatGF_three_five.1 (by decide) (by decide) constantCoeff_polyFf

/-- Six-statistic rational generating function for `S_n(2413, 3142, P_5, \widetilde{P}_3)`
by reverse-complement symmetry from `(3, 5)`. -/
theorem sepFlatGF_five_three :
    polyFf.swapUSTV.toSeries * sepFlatGF 5 3 = polyFe.swapUSTV.toSeries ∧
      sepFlatGF 5 3 =
        polyFe.swapUSTV.toSeries * PowerSeries.invOfUnit polyFf.swapUSTV.toSeries (-1) :=
  symm_of_rational sepFlatGF_three_five.1 (by decide)

/-- Six-statistic rational generating function for `S_n(2413, 3142, P_4, \widetilde{P}_4)`:
`F_h \cdot F_{4,4} = F_g` and `F_{4,4} = F_g \cdot F_h^{-1}`. -/
theorem sepFlatGF_four_four :
    polyFh.toSeries * sepFlatGF 4 4 = polyFg.toSeries ∧
      sepFlatGF 4 4 = polyFg.toSeries * PowerSeries.invOfUnit polyFh.toSeries (-1) :=
  rational_of_spSys (j := 4) (l := 4) (by decide) (by decide) (by decide) toSeries_spSys_44
    (by decide) (by decide)

/-- Specialization at `v = 1` of `F_{4,4}`:
`F_h \cdot F_{4,4}(x, p, q, u, 1, s, t) = G_1`. -/
theorem seriesEvalV1_sepFlatGF_four_four :
    polyFh.toSeries * seriesEvalV1 (sepFlatGF 4 4) = polyFgV1.toSeries ∧
      seriesEvalV1 (sepFlatGF 4 4) =
        polyFgV1.toSeries * PowerSeries.invOfUnit polyFh.toSeries (-1) :=
  evalV1_of_rational sepFlatGF_four_four.1 (by decide) (by decide) constantCoeff_polyFh

end SixStatisticRationalGFs

/-! ### 4. Proposition 4.1 Bridge and Univariate Enumerative Corollaries -/

section EnumerativeCorollaries

/-- Every permutation avoiding `\widetilde{P}_3` is separable, so `SepFlatPred j 3` coincides with
unconstrained avoidance of `(P_j, \widetilde{P}_3)`. -/
theorem sepFlatPred_flatBot3_iff {j n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SepFlatPred j 3 n σ ↔ AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP 3) := by
  rw [sepFlatPred_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isSeparablePerm_of_avoidsPOP_flatBotPOP_three h.2, h⟩⟩

/-- Every permutation avoiding `P_3` is separable, so `SepFlatPred 3 \ell` coincides with
unconstrained avoidance of `(P_3, \widetilde{P}_\ell)`. -/
theorem sepFlatPred_flatTop3_iff {l n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SepFlatPred 3 l n σ ↔ AvoidsPOP σ (flatTopPOP 3) ∧ AvoidsPOP σ (flatBotPOP l) := by
  rw [sepFlatPred_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isSeparablePerm_of_avoidsPOP_flatTopPOP_three h.1, h⟩⟩

/-- The ordinary generating function for all permutations avoiding `(P_j, \widetilde{P}_3)` equals
`sepFlatCountGF j 3`. -/
theorem countGF_avoid_flatTop_flatBot3 (j : ℕ) :
    countGF (fun n (σ : Equiv.Perm (Fin n)) ↦
      AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP 3)) = sepFlatCountGF j 3 := by
  rw [sepFlatCountGF_def]
  exact countGF_congr fun _ σ ↦ (sepFlatPred_flatBot3_iff σ).symm

/-- The ordinary generating function for all permutations avoiding `(P_3, \widetilde{P}_\ell)`
equals `sepFlatCountGF 3 \ell`. -/
theorem countGF_avoid_flatTop3_flatBot (l : ℕ) :
    countGF (fun n (σ : Equiv.Perm (Fin n)) ↦
      AvoidsPOP σ (flatTopPOP 3) ∧ AvoidsPOP σ (flatBotPOP l)) = sepFlatCountGF 3 l := by
  rw [sepFlatCountGF_def]
  exact countGF_congr fun _ σ ↦ (sepFlatPred_flatTop3_iff σ).symm

/-- For `j ≥ 3`, the `x^n` coefficient of `sepFlatCountGF j 3` equals `kFib (j - 1) (n + 1)`. -/
theorem coeff_sepFlatCountGF_flatBot3 {j : ℕ} (hj : 3 ≤ j) (n : ℕ) :
    PowerSeries.coeff n (sepFlatCountGF j 3) = (kFib (j - 1) (n + 1) : ℤ) := by
  classical
  have hfilt :
      Finset.univ.filter (SepFlatPred j 3 n) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          σ.IsSeparablePerm ∧ AvoidsPOP σ (flatTopPOP j) ∧ AvoidsPOP σ (flatBotPOP 3) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sepFlatPred_def]
  rw [sepFlatCountGF_def, coeff_countGF, hfilt,
    card_filter_separable_avoid_flatTop_flatBot3 n j hj]

/-- For `\ell ≥ 3`, the `x^n` coefficient of `sepFlatCountGF 3 \ell` equals
`kFib (\ell - 1) (n + 1)`. -/
theorem coeff_sepFlatCountGF_flatTop3 {l : ℕ} (hl : 3 ≤ l) (n : ℕ) :
    PowerSeries.coeff n (sepFlatCountGF 3 l) = (kFib (l - 1) (n + 1) : ℤ) := by
  rw [← sepFlatCountGF_symm, coeff_sepFlatCountGF_flatBot3 hl n]

/-- For all `n`, the `x^n` coefficient of `sepFlatCountGF 3 3` equals `Nat.fib (n + 1)`. -/
theorem coeff_sepFlatCountGF_three_three_eq_fib (n : ℕ) :
    PowerSeries.coeff n (sepFlatCountGF 3 3) = (Nat.fib (n + 1) : ℤ) := by
  rw [coeff_sepFlatCountGF_flatBot3 (by decide) n, show 3 - 1 = 2 from rfl, kFib_two_eq_fib]

private def spUniDeg4 (c1 c2 c3 c4 : ℤ) : SparsePoly7 :=
  -1 + SparsePoly7.const c1 * SparsePoly7.varX +
    SparsePoly7.const c2 * SparsePoly7.varX ^ 2 +
    SparsePoly7.const c3 * SparsePoly7.varX ^ 3 +
    SparsePoly7.const c4 * SparsePoly7.varX ^ 4

private lemma seriesEvalAllOne_spUniDeg4 (c1 c2 c3 c4 : ℤ) :
    seriesEvalAllOne (spUniDeg4 c1 c2 c3 c4).toSeries =
      -(1 - PowerSeries.C c1 * PowerSeries.X - PowerSeries.C c2 * PowerSeries.X ^ 2 -
        PowerSeries.C c3 * PowerSeries.X ^ 3 - PowerSeries.C c4 * PowerSeries.X ^ 4) := by
  have hC : ∀ c : ℤ, (PowerSeries.C c : PowerSeries ℤ) = (c : PowerSeries ℤ) := by
    intro c
    change PowerSeries.C (Int.cast c) = Int.cast c
    exact map_intCast PowerSeries.C c
  simp only [spUniDeg4, SparsePoly7.toSeries_add, SparsePoly7.toSeries_neg,
    SparsePoly7.toSeries_one, SparsePoly7.toSeries_mul, SparsePoly7.toSeries_const,
    SparsePoly7.toSeries_varX, SparsePoly7.toSeries_pow, map_add, map_neg, map_one, map_mul,
    map_pow, seriesEvalAllOne_X, map_intCast, hC]
  ring

private lemma one_sub_deg4_mul_sepFlatCountGF {j l : ℕ} {polyN polyD : SparsePoly7}
    (hEq : polyD.toSeries * sepFlatGF j l = polyN.toSeries) (c1 c2 c3 c4 : ℤ)
    (hD : polyD.evalAllOne.equiv (spUniDeg4 c1 c2 c3 c4) = true)
    (hN : polyN.evalAllOne.equiv (-1) = true) :
    let D : PowerSeries ℤ :=
      1 - PowerSeries.C c1 * PowerSeries.X - PowerSeries.C c2 * PowerSeries.X ^ 2 -
        PowerSeries.C c3 * PowerSeries.X ^ 3 - PowerSeries.C c4 * PowerSeries.X ^ 4
    D * sepFlatCountGF j l = 1 ∧ sepFlatCountGF j l = PowerSeries.invOfUnit D 1 := by
  intro D
  have hS := congrArg seriesEvalAllOne hEq
  rw [map_mul, show seriesEvalAllOne (sepFlatGF j l) = sepFlatCountGF j l by
      rw [sepFlatCountGF_def, countGF_def, sepFlatGF_def],
    SparsePoly7.seriesEvalAllOne_eq_of_evalAllOne_equiv hD,
    SparsePoly7.seriesEvalAllOne_eq_of_evalAllOne_equiv hN,
    seriesEvalAllOne_spUniDeg4] at hS
  have hN1 : seriesEvalAllOne (-1 : SparsePoly7).toSeries = (-1 : PowerSeries ℤ) := by
    simp only [SparsePoly7.toSeries_neg, SparsePoly7.toSeries_one, map_neg, map_one]
  rw [hN1] at hS
  have hMul : D * sepFlatCountGF j l = 1 := by
    calc D * sepFlatCountGF j l = -((-D) * sepFlatCountGF j l) := by ring
      _ = -(-1) := by rw [hS]
      _ = 1 := by ring
  have hD0 : PowerSeries.constantCoeff D = 1 := by simp [D]
  exact ⟨hMul, by simpa using (eq_mul_invOfUnit_one_iff hD0).mpr hMul⟩

private lemma coeff_eq_rec4 {c1 c2 c3 c4 : ℤ} {F : PowerSeries ℤ}
    (h : (1 - PowerSeries.C c1 * PowerSeries.X - PowerSeries.C c2 * PowerSeries.X ^ 2 -
      PowerSeries.C c3 * PowerSeries.X ^ 3 - PowerSeries.C c4 * PowerSeries.X ^ 4) * F = 1)
    (n : ℕ) :
    PowerSeries.coeff n F =
      (if n = 0 then (1 : ℤ) else 0) +
      (if 1 ≤ n then c1 * PowerSeries.coeff (n - 1) F else 0) +
      (if 2 ≤ n then c2 * PowerSeries.coeff (n - 2) F else 0) +
      (if 3 ≤ n then c3 * PowerSeries.coeff (n - 3) F else 0) +
      (if 4 ≤ n then c4 * PowerSeries.coeff (n - 4) F else 0) := by
  have hF : F = 1 +
      (PowerSeries.C c1 * PowerSeries.X ^ 1 * F + PowerSeries.C c2 * PowerSeries.X ^ 2 * F +
        PowerSeries.C c3 * PowerSeries.X ^ 3 * F +
        PowerSeries.C c4 * PowerSeries.X ^ 4 * F) := by
    calc F = (1 - PowerSeries.C c1 * PowerSeries.X - PowerSeries.C c2 * PowerSeries.X ^ 2 -
          PowerSeries.C c3 * PowerSeries.X ^ 3 - PowerSeries.C c4 * PowerSeries.X ^ 4) * F +
          (PowerSeries.C c1 * PowerSeries.X ^ 1 * F + PowerSeries.C c2 * PowerSeries.X ^ 2 * F +
            PowerSeries.C c3 * PowerSeries.X ^ 3 * F +
            PowerSeries.C c4 * PowerSeries.X ^ 4 * F) := by ring
      _ = _ := by rw [h]
  conv_lhs => rw [hF]
  rw [map_add, map_add, map_add, map_add, PowerSeries.coeff_one]
  have hc : ∀ (c : ℤ) (k : ℕ),
      PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k * F) =
        if k ≤ n then c * PowerSeries.coeff (n - k) F else 0 := by
    intro c k
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  rw [hc c1 1, hc c2 2, hc c3 3, hc c4 4]
  ring

private lemma coeff_eq_rec4_pos {c1 c2 c3 c4 : ℤ} {F : PowerSeries ℤ}
    (h : (1 - PowerSeries.C c1 * PowerSeries.X - PowerSeries.C c2 * PowerSeries.X ^ 2 -
      PowerSeries.C c3 * PowerSeries.X ^ 3 - PowerSeries.C c4 * PowerSeries.X ^ 4) * F = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n F =
      c1 * PowerSeries.coeff (n - 1) F +
      (if 2 ≤ n then c2 * PowerSeries.coeff (n - 2) F else 0) +
      (if 3 ≤ n then c3 * PowerSeries.coeff (n - 3) F else 0) +
      (if 4 ≤ n then c4 * PowerSeries.coeff (n - 4) F else 0) := by
  rw [coeff_eq_rec4 h n, ite_eq_right (by omega : n ≠ 0), zero_add, ite_eq_left hn]

private lemma coeffs_0_to_7_of_deg4_mul_eq_one {c1 c2 c3 c4 : ℤ} {F : PowerSeries ℤ}
    (h : (1 - PowerSeries.C c1 * PowerSeries.X - PowerSeries.C c2 * PowerSeries.X ^ 2 -
      PowerSeries.C c3 * PowerSeries.X ^ 3 - PowerSeries.C c4 * PowerSeries.X ^ 4) * F = 1) :
    let a0 : ℤ := 1
    let a1 : ℤ := c1 * a0
    let a2 : ℤ := c1 * a1 + c2 * a0
    let a3 : ℤ := c1 * a2 + c2 * a1 + c3 * a0
    let a4 : ℤ := c1 * a3 + c2 * a2 + c3 * a1 + c4 * a0
    let a5 : ℤ := c1 * a4 + c2 * a3 + c3 * a2 + c4 * a1
    let a6 : ℤ := c1 * a5 + c2 * a4 + c3 * a3 + c4 * a2
    let a7 : ℤ := c1 * a6 + c2 * a5 + c3 * a4 + c4 * a3
    PowerSeries.coeff 0 F = a0 ∧ PowerSeries.coeff 1 F = a1 ∧
    PowerSeries.coeff 2 F = a2 ∧ PowerSeries.coeff 3 F = a3 ∧
    PowerSeries.coeff 4 F = a4 ∧ PowerSeries.coeff 5 F = a5 ∧
    PowerSeries.coeff 6 F = a6 ∧ PowerSeries.coeff 7 F = a7 := by
  have h0 : PowerSeries.coeff 0 F = 1 := by
    rw [coeff_eq_rec4 h 0, ite_eq_left rfl, ite_eq_right (by decide : ¬ 1 ≤ 0),
      ite_eq_right (by decide : ¬ 2 ≤ 0), ite_eq_right (by decide : ¬ 3 ≤ 0),
      ite_eq_right (by decide : ¬ 4 ≤ 0)]
    ring
  have h1 : PowerSeries.coeff 1 F = c1 * 1 := by
    rw [coeff_eq_rec4_pos h (by decide), ite_eq_right (by decide : ¬ 2 ≤ 1),
      ite_eq_right (by decide : ¬ 3 ≤ 1), ite_eq_right (by decide : ¬ 4 ≤ 1),
      show (1 - 1 : ℕ) = 0 from rfl, h0]
    ring
  have h2 : PowerSeries.coeff 2 F = c1 * (c1 * 1) + c2 * 1 := by
    rw [coeff_eq_rec4_pos h (by decide), ite_eq_left (by decide : 2 ≤ 2),
      ite_eq_right (by decide : ¬ 3 ≤ 2), ite_eq_right (by decide : ¬ 4 ≤ 2),
      show (2 - 1 : ℕ) = 1 from rfl, show (2 - 2 : ℕ) = 0 from rfl, h1, h0]
    ring
  have h3 : PowerSeries.coeff 3 F = c1 * (c1 * (c1 * 1) + c2 * 1) + c2 * (c1 * 1) + c3 * 1 := by
    rw [coeff_eq_rec4_pos h (by decide), ite_eq_left (by decide : 2 ≤ 3),
      ite_eq_left (by decide : 3 ≤ 3), ite_eq_right (by decide : ¬ 4 ≤ 3),
      show (3 - 1 : ℕ) = 2 from rfl, show (3 - 2 : ℕ) = 1 from rfl,
      show (3 - 3 : ℕ) = 0 from rfl, h2, h1, h0]
    ring
  have h4 : PowerSeries.coeff 4 F =
      c1 * (c1 * (c1 * (c1 * 1) + c2 * 1) + c2 * (c1 * 1) + c3 * 1) +
        c2 * (c1 * (c1 * 1) + c2 * 1) + c3 * (c1 * 1) + c4 * 1 := by
    rw [coeff_eq_rec4_pos h (by decide), ite_eq_left (by decide : 2 ≤ 4),
      ite_eq_left (by decide : 3 ≤ 4), ite_eq_left (by decide : 4 ≤ 4),
      show (4 - 1 : ℕ) = 3 from rfl, show (4 - 2 : ℕ) = 2 from rfl,
      show (4 - 3 : ℕ) = 1 from rfl, show (4 - 4 : ℕ) = 0 from rfl, h3, h2, h1, h0]
  have h5 : PowerSeries.coeff 5 F =
      c1 * PowerSeries.coeff 4 F + c2 * PowerSeries.coeff 3 F +
        c3 * PowerSeries.coeff 2 F + c4 * PowerSeries.coeff 1 F := by
    rw [coeff_eq_rec4_pos h (by decide), ite_eq_left (by decide : 2 ≤ 5),
      ite_eq_left (by decide : 3 ≤ 5), ite_eq_left (by decide : 4 ≤ 5),
      show (5 - 1 : ℕ) = 4 from rfl, show (5 - 2 : ℕ) = 3 from rfl,
      show (5 - 3 : ℕ) = 2 from rfl, show (5 - 4 : ℕ) = 1 from rfl]
  have h6 : PowerSeries.coeff 6 F =
      c1 * PowerSeries.coeff 5 F + c2 * PowerSeries.coeff 4 F +
        c3 * PowerSeries.coeff 3 F + c4 * PowerSeries.coeff 2 F := by
    rw [coeff_eq_rec4_pos h (by decide), ite_eq_left (by decide : 2 ≤ 6),
      ite_eq_left (by decide : 3 ≤ 6), ite_eq_left (by decide : 4 ≤ 6),
      show (6 - 1 : ℕ) = 5 from rfl, show (6 - 2 : ℕ) = 4 from rfl,
      show (6 - 3 : ℕ) = 3 from rfl, show (6 - 4 : ℕ) = 2 from rfl]
  have h7 : PowerSeries.coeff 7 F =
      c1 * PowerSeries.coeff 6 F + c2 * PowerSeries.coeff 5 F +
        c3 * PowerSeries.coeff 4 F + c4 * PowerSeries.coeff 3 F := by
    rw [coeff_eq_rec4_pos h (by decide), ite_eq_left (by decide : 2 ≤ 7),
      ite_eq_left (by decide : 3 ≤ 7), ite_eq_left (by decide : 4 ≤ 7),
      show (7 - 1 : ℕ) = 6 from rfl, show (7 - 2 : ℕ) = 5 from rfl,
      show (7 - 3 : ℕ) = 4 from rfl, show (7 - 4 : ℕ) = 3 from rfl]
  rw [h4, h3, h2, h1] at h5
  rw [h5, h4, h3, h2] at h6
  rw [h6, h5, h4, h3] at h7
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- Ordinary generating function for `S_n(2413, 3142, P_3, \widetilde{P}_3)`:
`F_{3,3}(x) = (1 - x - x^2)^{-1} = 1 + x + 2x^2 + 3x^3 + 5x^4 + 8x^5 + 13x^6 + 21x^7 + O(x^8)`. -/
theorem sepFlatCountGF_three_three :
    let D : PowerSeries ℤ := 1 - PowerSeries.X - PowerSeries.X ^ 2
    D * sepFlatCountGF 3 3 = 1 ∧
      sepFlatCountGF 3 3 = PowerSeries.invOfUnit D 1 ∧
      PowerSeries.coeff 0 (sepFlatCountGF 3 3) = 1 ∧
      PowerSeries.coeff 1 (sepFlatCountGF 3 3) = 1 ∧
      PowerSeries.coeff 2 (sepFlatCountGF 3 3) = 2 ∧
      PowerSeries.coeff 3 (sepFlatCountGF 3 3) = 3 ∧
      PowerSeries.coeff 4 (sepFlatCountGF 3 3) = 5 ∧
      PowerSeries.coeff 5 (sepFlatCountGF 3 3) = 8 ∧
      PowerSeries.coeff 6 (sepFlatCountGF 3 3) = 13 ∧
      PowerSeries.coeff 7 (sepFlatCountGF 3 3) = 21 := by
  have hGF := one_sub_deg4_mul_sepFlatCountGF sepFlatGF_three_three.1 1 1 0 0
    (by decide) (by decide)
  rcases coeffs_0_to_7_of_deg4_mul_eq_one hGF.1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hD : (1 - PowerSeries.C (1 : ℤ) * PowerSeries.X - PowerSeries.C 1 * PowerSeries.X ^ 2 -
      PowerSeries.C 0 * PowerSeries.X ^ 3 - PowerSeries.C 0 * PowerSeries.X ^ 4) =
      (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℤ) := by
    simp only [map_zero, map_one, zero_mul, one_mul, sub_zero]
  rw [hD] at hGF
  refine ⟨hGF.1, hGF.2, h0, by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num,
    by rw [h4]; norm_num, by rw [h5]; norm_num, by rw [h6]; norm_num, by rw [h7]; norm_num⟩

/-- Unconstrained ordinary generating function for `S_n(P_3, \widetilde{P}_3)` matching
`sepFlatCountGF 3 3` via `countGF_avoid_flatTop_flatBot3`. -/
theorem countGF_avoid_three_three :
    let F := countGF (fun n (σ : Equiv.Perm (Fin n)) ↦
      AvoidsPOP σ (flatTopPOP 3) ∧ AvoidsPOP σ (flatBotPOP 3))
    let D : PowerSeries ℤ := 1 - PowerSeries.X - PowerSeries.X ^ 2
    F = sepFlatCountGF 3 3 ∧ D * F = 1 ∧ F = PowerSeries.invOfUnit D 1 ∧
      PowerSeries.coeff 0 F = 1 ∧ PowerSeries.coeff 1 F = 1 ∧
      PowerSeries.coeff 2 F = 2 ∧ PowerSeries.coeff 3 F = 3 ∧
      PowerSeries.coeff 4 F = 5 ∧ PowerSeries.coeff 5 F = 8 ∧
      PowerSeries.coeff 6 F = 13 ∧ PowerSeries.coeff 7 F = 21 := by
  intro F D
  have hEq : F = sepFlatCountGF 3 3 := countGF_avoid_flatTop_flatBot3 3
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact sepFlatCountGF_three_three

/-- Ordinary generating function for `S_n(2413, 3142, P_3, \widetilde{P}_4)`:
`F_{3,4}(x) = (1 - x - x^2 - x^3)^{-1}` with initial coefficients
`1, 1, 2, 4, 7, 13, 24, 44`. -/
theorem sepFlatCountGF_three_four :
    let D : PowerSeries ℤ := 1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3
    D * sepFlatCountGF 3 4 = 1 ∧
      sepFlatCountGF 3 4 = PowerSeries.invOfUnit D 1 ∧
      PowerSeries.coeff 0 (sepFlatCountGF 3 4) = 1 ∧
      PowerSeries.coeff 1 (sepFlatCountGF 3 4) = 1 ∧
      PowerSeries.coeff 2 (sepFlatCountGF 3 4) = 2 ∧
      PowerSeries.coeff 3 (sepFlatCountGF 3 4) = 4 ∧
      PowerSeries.coeff 4 (sepFlatCountGF 3 4) = 7 ∧
      PowerSeries.coeff 5 (sepFlatCountGF 3 4) = 13 ∧
      PowerSeries.coeff 6 (sepFlatCountGF 3 4) = 24 ∧
      PowerSeries.coeff 7 (sepFlatCountGF 3 4) = 44 := by
  have hGF := one_sub_deg4_mul_sepFlatCountGF sepFlatGF_three_four.1 1 1 1 0
    (by decide) (by decide)
  rcases coeffs_0_to_7_of_deg4_mul_eq_one hGF.1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hD : (1 - PowerSeries.C (1 : ℤ) * PowerSeries.X - PowerSeries.C 1 * PowerSeries.X ^ 2 -
      PowerSeries.C 1 * PowerSeries.X ^ 3 - PowerSeries.C 0 * PowerSeries.X ^ 4) =
      (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries ℤ) := by
    simp only [map_zero, map_one, zero_mul, one_mul, sub_zero]
  rw [hD] at hGF
  refine ⟨hGF.1, hGF.2, h0, by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num,
    by rw [h4]; norm_num, by rw [h5]; norm_num, by rw [h6]; norm_num, by rw [h7]; norm_num⟩

/-- Unconstrained ordinary generating function for `S_n(P_3, \widetilde{P}_4)` matching
`sepFlatCountGF 3 4` via `countGF_avoid_flatTop3_flatBot`. -/
theorem countGF_avoid_three_four :
    let F := countGF (fun n (σ : Equiv.Perm (Fin n)) ↦
      AvoidsPOP σ (flatTopPOP 3) ∧ AvoidsPOP σ (flatBotPOP 4))
    let D : PowerSeries ℤ := 1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3
    F = sepFlatCountGF 3 4 ∧ D * F = 1 ∧ F = PowerSeries.invOfUnit D 1 ∧
      PowerSeries.coeff 0 F = 1 ∧ PowerSeries.coeff 1 F = 1 ∧
      PowerSeries.coeff 2 F = 2 ∧ PowerSeries.coeff 3 F = 4 ∧
      PowerSeries.coeff 4 F = 7 ∧ PowerSeries.coeff 5 F = 13 ∧
      PowerSeries.coeff 6 F = 24 ∧ PowerSeries.coeff 7 F = 44 := by
  intro F D
  have hEq : F = sepFlatCountGF 3 4 := countGF_avoid_flatTop3_flatBot 4
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact sepFlatCountGF_three_four

/-- Symmetric ordinary generating function for `S_n(2413, 3142, P_4, \widetilde{P}_3)` and
`S_n(P_4, \widetilde{P}_3)`. -/
theorem sepFlatCountGF_four_three :
    let D : PowerSeries ℤ := 1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3
    sepFlatCountGF 4 3 = sepFlatCountGF 3 4 ∧
      countGF (fun n (σ : Equiv.Perm (Fin n)) ↦
        AvoidsPOP σ (flatTopPOP 4) ∧ AvoidsPOP σ (flatBotPOP 3)) = sepFlatCountGF 4 3 ∧
      D * sepFlatCountGF 4 3 = 1 ∧
      sepFlatCountGF 4 3 = PowerSeries.invOfUnit D 1 := by
  intro D
  have hS : sepFlatCountGF 4 3 = sepFlatCountGF 3 4 := sepFlatCountGF_symm 4 3
  have hU := countGF_avoid_flatTop_flatBot3 4
  refine ⟨hS, hU, ?_⟩
  rw [hS]
  exact ⟨sepFlatCountGF_three_four.1, sepFlatCountGF_three_four.2.1⟩

/-- Ordinary generating function for `S_n(2413, 3142, P_3, \widetilde{P}_5)`:
`F_{3,5}(x) = (1 - x - x^2 - x^3 - x^4)^{-1}` with initial coefficients
`1, 1, 2, 4, 8, 15, 29, 56`. -/
theorem sepFlatCountGF_three_five :
    let D : PowerSeries ℤ :=
      1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4
    D * sepFlatCountGF 3 5 = 1 ∧
      sepFlatCountGF 3 5 = PowerSeries.invOfUnit D 1 ∧
      PowerSeries.coeff 0 (sepFlatCountGF 3 5) = 1 ∧
      PowerSeries.coeff 1 (sepFlatCountGF 3 5) = 1 ∧
      PowerSeries.coeff 2 (sepFlatCountGF 3 5) = 2 ∧
      PowerSeries.coeff 3 (sepFlatCountGF 3 5) = 4 ∧
      PowerSeries.coeff 4 (sepFlatCountGF 3 5) = 8 ∧
      PowerSeries.coeff 5 (sepFlatCountGF 3 5) = 15 ∧
      PowerSeries.coeff 6 (sepFlatCountGF 3 5) = 29 ∧
      PowerSeries.coeff 7 (sepFlatCountGF 3 5) = 56 := by
  have hGF := one_sub_deg4_mul_sepFlatCountGF sepFlatGF_three_five.1 1 1 1 1
    (by decide) (by decide)
  rcases coeffs_0_to_7_of_deg4_mul_eq_one hGF.1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hD : (1 - PowerSeries.C (1 : ℤ) * PowerSeries.X - PowerSeries.C 1 * PowerSeries.X ^ 2 -
      PowerSeries.C 1 * PowerSeries.X ^ 3 - PowerSeries.C 1 * PowerSeries.X ^ 4) =
      (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4 :
        PowerSeries ℤ) := by
    simp only [map_one, one_mul]
  rw [hD] at hGF
  refine ⟨hGF.1, hGF.2, h0, by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num,
    by rw [h4]; norm_num, by rw [h5]; norm_num, by rw [h6]; norm_num, by rw [h7]; norm_num⟩

/-- Unconstrained ordinary generating function for `S_n(P_3, \widetilde{P}_5)` matching
`sepFlatCountGF 3 5` via `countGF_avoid_flatTop3_flatBot`. -/
theorem countGF_avoid_three_five :
    let F := countGF (fun n (σ : Equiv.Perm (Fin n)) ↦
      AvoidsPOP σ (flatTopPOP 3) ∧ AvoidsPOP σ (flatBotPOP 5))
    let D : PowerSeries ℤ :=
      1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4
    F = sepFlatCountGF 3 5 ∧ D * F = 1 ∧ F = PowerSeries.invOfUnit D 1 ∧
      PowerSeries.coeff 0 F = 1 ∧ PowerSeries.coeff 1 F = 1 ∧
      PowerSeries.coeff 2 F = 2 ∧ PowerSeries.coeff 3 F = 4 ∧
      PowerSeries.coeff 4 F = 8 ∧ PowerSeries.coeff 5 F = 15 ∧
      PowerSeries.coeff 6 F = 29 ∧ PowerSeries.coeff 7 F = 56 := by
  intro F D
  have hEq : F = sepFlatCountGF 3 5 := countGF_avoid_flatTop3_flatBot 5
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact sepFlatCountGF_three_five

/-- Symmetric ordinary generating function for `S_n(2413, 3142, P_5, \widetilde{P}_3)` and
`S_n(P_5, \widetilde{P}_3)`. -/
theorem sepFlatCountGF_five_three :
    let D : PowerSeries ℤ :=
      1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 - PowerSeries.X ^ 4
    sepFlatCountGF 5 3 = sepFlatCountGF 3 5 ∧
      countGF (fun n (σ : Equiv.Perm (Fin n)) ↦
        AvoidsPOP σ (flatTopPOP 5) ∧ AvoidsPOP σ (flatBotPOP 3)) = sepFlatCountGF 5 3 ∧
      D * sepFlatCountGF 5 3 = 1 ∧
      sepFlatCountGF 5 3 = PowerSeries.invOfUnit D 1 := by
  intro D
  have hS : sepFlatCountGF 5 3 = sepFlatCountGF 3 5 := sepFlatCountGF_symm 5 3
  have hU := countGF_avoid_flatTop_flatBot3 5
  refine ⟨hS, hU, ?_⟩
  rw [hS]
  exact ⟨sepFlatCountGF_three_five.1, sepFlatCountGF_three_five.2.1⟩

/-- Ordinary generating function for `S_n(2413, 3142, P_4, \widetilde{P}_4)`:
`F_{4,4}(x) = (1 - x - x^2 - 3x^3 - x^4)^{-1}` with initial coefficients
`1, 1, 2, 6, 12, 25, 57, 124`. -/
theorem sepFlatCountGF_four_four :
    let D : PowerSeries ℤ :=
      1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4
    D * sepFlatCountGF 4 4 = 1 ∧
      sepFlatCountGF 4 4 = PowerSeries.invOfUnit D 1 ∧
      PowerSeries.coeff 0 (sepFlatCountGF 4 4) = 1 ∧
      PowerSeries.coeff 1 (sepFlatCountGF 4 4) = 1 ∧
      PowerSeries.coeff 2 (sepFlatCountGF 4 4) = 2 ∧
      PowerSeries.coeff 3 (sepFlatCountGF 4 4) = 6 ∧
      PowerSeries.coeff 4 (sepFlatCountGF 4 4) = 12 ∧
      PowerSeries.coeff 5 (sepFlatCountGF 4 4) = 25 ∧
      PowerSeries.coeff 6 (sepFlatCountGF 4 4) = 57 ∧
      PowerSeries.coeff 7 (sepFlatCountGF 4 4) = 124 := by
  have hGF := one_sub_deg4_mul_sepFlatCountGF sepFlatGF_four_four.1 1 1 3 1
    (by decide) (by decide)
  rcases coeffs_0_to_7_of_deg4_mul_eq_one hGF.1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hD : (1 - PowerSeries.C (1 : ℤ) * PowerSeries.X - PowerSeries.C 1 * PowerSeries.X ^ 2 -
      PowerSeries.C 3 * PowerSeries.X ^ 3 - PowerSeries.C 1 * PowerSeries.X ^ 4) =
      (1 - PowerSeries.X - PowerSeries.X ^ 2 - 3 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 :
        PowerSeries ℤ) := by
    simp only [map_one, map_ofNat, one_mul]
  rw [hD] at hGF
  refine ⟨hGF.1, hGF.2, h0, by rw [h1]; norm_num, by rw [h2]; norm_num, by rw [h3]; norm_num,
    by rw [h4]; norm_num, by rw [h5]; norm_num, by rw [h6]; norm_num, by rw [h7]; norm_num⟩

end EnumerativeCorollaries

end Papers.arxiv_2603_03474
