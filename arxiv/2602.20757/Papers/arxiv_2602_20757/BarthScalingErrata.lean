module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.BarthScaling

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix C.2 Printed Matrix Refutations for the GLM-CGL System

Formalization of the Appendix C.2 source discrepancies (`cas-sc-main.tex:1728-1852`) for Singh,
Kumar,
Bhoriya, and Balsara (`arXiv:2602.20757v2`), under standard Lean axioms:

* `cas-sc-main.tex:1801-1813` omits the leading `1/2` factor in $\tilde{R}_{v_y \pm c_h}$
  (`erratum_scaledRevY_missing_half`).
* `cas-sc-main.tex:1839-1851` mislabels $\tilde{R}_{v_y \pm c_s}$ as $\tilde{R}_{v_y \pm c_f}$
  (`erratum_scaledRevY_label_typo`).
* `cas-sc-main.tex:1728-1764` and `cas-sc-main.tex:1815-1851` omit the $\mathrm{sgn}(B_d)$
  factors in the transverse entries (`erratum_scaledRev_missing_sgn_x`,
  `erratum_scaledRev_missing_sgn_y`).
-/

public section

namespace Papers.arxiv_2602_20757

open scoped Matrix

private lemma fin10_val_3 : ((3 : Fin 10) : ℕ) = 3 := rfl
private lemma fin10_val_4 : ((4 : Fin 10) : ℕ) = 4 := rfl
private lemma fin10_val_5 : ((5 : Fin 10) : ℕ) = 5 := rfl
private lemma fin10_val_6 : ((6 : Fin 10) : ℕ) = 6 := rfl
private lemma fin10_val_7 : ((7 : Fin 10) : ℕ) = 7 := rfl
private lemma fin10_val_8 : ((8 : Fin 10) : ℕ) = 8 := rfl
private lemma fin10_val_9 : ((9 : Fin 10) : ℕ) = 9 := rfl

section AppendixCErrata

/-- Literal printed $x$-direction scaled primitive right eigenvector matrix from Appendix C.2,
omitting the $\mathrm{sgn}(B_x)$ sign factors. -/
noncomputable def scaledPrimRightEigXPrinted (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    let af := alphaFX U; let as_ := alphaSX U; let by_ := betaTransYX U
    let bz_ := betaTransZX U; let sr := Real.sqrt (U 0); let a2 := perpSoundSq U
    let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 6))
    let cs := Real.sqrt (symSlowSq U (U 6)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
    let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
    let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
    match j.1, i.1 with
    | 0, 0 => af * sr / c2 | 0, 1 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
    | 0, 2 => as_ * cs * by_ / sr / c2 | 0, 3 => as_ * cs * bz_ / sr / c2
    | 0, 5 => af * sr * a2 / c2 | 0, 7 => as_ * a * by_ / c2 | 0, 8 => as_ * a * bz_ / c2
    | 1, 0 => as_ * sr / c2 | 1, 1 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
    | 1, 2 => -(af * cf * by_ / sr) / c2 | 1, 3 => -(af * cf * bz_ / sr) / c2
    | 1, 5 => as_ * sr * a2 / c2 | 1, 7 => -(af * a * by_) / c2 | 1, 8 => -(af * a * bz_) / c2
    | 2, 6 => -(sp / 2) | 2, 9 => sp / 2 | 7, 6 => sp / 2 | 7, 9 => sp / 2
    | 3, 2 => -(rp * bz_) / 2 | 3, 3 => rp * by_ / 2
    | 3, 7 => -(sp * bz_) / 2 | 3, 8 => sp * by_ / 2
    | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
    | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
    | 6, 2 => rp * bz_ / 2 | 6, 3 => -(rp * by_) / 2
    | 6, 7 => -(sp * bz_) / 2 | 6, 8 => sp * by_ / 2
    | 8, 0 => as_ * sr / c2 | 8, 1 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
    | 8, 2 => af * cf * by_ / sr / c2 | 8, 3 => af * cf * bz_ / sr / c2
    | 8, 5 => as_ * sr * a2 / c2 | 8, 7 => -(af * a * by_) / c2 | 8, 8 => -(af * a * bz_) / c2
    | 9, 0 => af * sr / c2 | 9, 1 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
    | 9, 2 => -(as_ * cs * by_ / sr) / c2 | 9, 3 => -(as_ * cs * bz_ / sr) / c2
    | 9, 5 => af * sr * a2 / c2 | 9, 7 => as_ * a * by_ / c2 | 9, 8 => as_ * a * bz_ / c2
    | _, _ => 0

/-- Definitional characterization of `scaledPrimRightEigXPrinted`. -/
theorem scaledPrimRightEigXPrinted_def (U : Fin 10 → ℝ) :
    scaledPrimRightEigXPrinted U = Matrix.of fun i j ↦
      let af := alphaFX U; let as_ := alphaSX U; let by_ := betaTransYX U
      let bz_ := betaTransZX U; let sr := Real.sqrt (U 0); let a2 := perpSoundSq U
      let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 6))
      let cs := Real.sqrt (symSlowSq U (U 6)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
      let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
      let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
      match j.1, i.1 with
      | 0, 0 => af * sr / c2 | 0, 1 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
      | 0, 2 => as_ * cs * by_ / sr / c2 | 0, 3 => as_ * cs * bz_ / sr / c2
      | 0, 5 => af * sr * a2 / c2 | 0, 7 => as_ * a * by_ / c2 | 0, 8 => as_ * a * bz_ / c2
      | 1, 0 => as_ * sr / c2 | 1, 1 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
      | 1, 2 => -(af * cf * by_ / sr) / c2 | 1, 3 => -(af * cf * bz_ / sr) / c2
      | 1, 5 => as_ * sr * a2 / c2 | 1, 7 => -(af * a * by_) / c2 | 1, 8 => -(af * a * bz_) / c2
      | 2, 6 => -(sp / 2) | 2, 9 => sp / 2 | 7, 6 => sp / 2 | 7, 9 => sp / 2
      | 3, 2 => -(rp * bz_) / 2 | 3, 3 => rp * by_ / 2
      | 3, 7 => -(sp * bz_) / 2 | 3, 8 => sp * by_ / 2
      | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
      | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
      | 6, 2 => rp * bz_ / 2 | 6, 3 => -(rp * by_) / 2
      | 6, 7 => -(sp * bz_) / 2 | 6, 8 => sp * by_ / 2
      | 8, 0 => as_ * sr / c2 | 8, 1 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
      | 8, 2 => af * cf * by_ / sr / c2 | 8, 3 => af * cf * bz_ / sr / c2
      | 8, 5 => as_ * sr * a2 / c2 | 8, 7 => -(af * a * by_) / c2 | 8, 8 => -(af * a * bz_) / c2
      | 9, 0 => af * sr / c2 | 9, 1 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
      | 9, 2 => -(as_ * cs * by_ / sr) / c2 | 9, 3 => -(as_ * cs * bz_ / sr) / c2
      | 9, 5 => af * sr * a2 / c2 | 9, 7 => as_ * a * by_ / c2 | 9, 8 => as_ * a * bz_ / c2
      | _, _ => 0 := by rfl

/-- Entrywise characterization of `scaledPrimRightEigXPrinted`. -/
@[simp] theorem scaledPrimRightEigXPrinted_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    scaledPrimRightEigXPrinted U i j =
      let af := alphaFX U; let as_ := alphaSX U; let by_ := betaTransYX U
      let bz_ := betaTransZX U; let sr := Real.sqrt (U 0); let a2 := perpSoundSq U
      let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 6))
      let cs := Real.sqrt (symSlowSq U (U 6)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
      let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
      let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
      match j.1, i.1 with
      | 0, 0 => af * sr / c2 | 0, 1 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
      | 0, 2 => as_ * cs * by_ / sr / c2 | 0, 3 => as_ * cs * bz_ / sr / c2
      | 0, 5 => af * sr * a2 / c2 | 0, 7 => as_ * a * by_ / c2 | 0, 8 => as_ * a * bz_ / c2
      | 1, 0 => as_ * sr / c2 | 1, 1 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
      | 1, 2 => -(af * cf * by_ / sr) / c2 | 1, 3 => -(af * cf * bz_ / sr) / c2
      | 1, 5 => as_ * sr * a2 / c2 | 1, 7 => -(af * a * by_) / c2 | 1, 8 => -(af * a * bz_) / c2
      | 2, 6 => -(sp / 2) | 2, 9 => sp / 2 | 7, 6 => sp / 2 | 7, 9 => sp / 2
      | 3, 2 => -(rp * bz_) / 2 | 3, 3 => rp * by_ / 2
      | 3, 7 => -(sp * bz_) / 2 | 3, 8 => sp * by_ / 2
      | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
      | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
      | 6, 2 => rp * bz_ / 2 | 6, 3 => -(rp * by_) / 2
      | 6, 7 => -(sp * bz_) / 2 | 6, 8 => sp * by_ / 2
      | 8, 0 => as_ * sr / c2 | 8, 1 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
      | 8, 2 => af * cf * by_ / sr / c2 | 8, 3 => af * cf * bz_ / sr / c2
      | 8, 5 => as_ * sr * a2 / c2 | 8, 7 => -(af * a * by_) / c2 | 8, 8 => -(af * a * bz_) / c2
      | 9, 0 => af * sr / c2 | 9, 1 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
      | 9, 2 => -(as_ * cs * by_ / sr) / c2 | 9, 3 => -(as_ * cs * bz_ / sr) / c2
      | 9, 5 => af * sr * a2 / c2 | 9, 7 => as_ * a * by_ / c2 | 9, 8 => as_ * a * bz_ / c2
      | _, _ => 0 := by rfl

/-- Literal printed $y$-direction scaled primitive right eigenvector matrix from Appendix C.2,
omitting the `1/2` factor on columns `2, 7`, omitting $\mathrm{sgn}(B_y)$, and mislabeling
columns `1, 8`. -/
noncomputable def scaledPrimRightEigYPrinted (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    let af := alphaFY U; let as_ := alphaSY U; let bx_ := betaTransXY U
    let bz_ := betaTransZY U; let sr := Real.sqrt (U 0); let a2 := perpSoundSq U
    let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 7))
    let cs := Real.sqrt (symSlowSq U (U 7)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
    let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
    let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
    match j.1, i.1 with
    | 0, 0 => af * sr / c2 | 0, 2 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
    | 0, 1 => as_ * cs * bx_ / sr / c2 | 0, 3 => as_ * cs * bz_ / sr / c2
    | 0, 5 => af * sr * a2 / c2 | 0, 6 => as_ * a * bx_ / c2 | 0, 8 => as_ * a * bz_ / c2
    | 1, 0 => as_ * sr / c2 | 1, 2 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
    | 1, 1 => -(af * cf * bx_ / sr) / c2 | 1, 3 => -(af * cf * bz_ / sr) / c2
    | 1, 5 => as_ * sr * a2 / c2 | 1, 6 => -(af * a * bx_) / c2 | 1, 8 => -(af * a * bz_) / c2
    | 2, 7 => -sp | 2, 9 => sp | 7, 7 => sp | 7, 9 => sp
    | 3, 1 => -(rp * bz_) / 2 | 3, 3 => rp * bx_ / 2
    | 3, 6 => -(sp * bz_) / 2 | 3, 8 => sp * bx_ / 2
    | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
    | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
    | 6, 1 => rp * bz_ / 2 | 6, 3 => -(rp * bx_) / 2
    | 6, 6 => -(sp * bz_) / 2 | 6, 8 => sp * bx_ / 2
    | 8, 0 => as_ * sr / c2 | 8, 2 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
    | 8, 1 => af * cf * bx_ / sr / c2 | 8, 3 => af * cf * bz_ / sr / c2
    | 8, 5 => as_ * sr * a2 / c2 | 8, 6 => -(af * a * bx_) / c2 | 8, 8 => -(af * a * bz_) / c2
    | 9, 0 => af * sr / c2 | 9, 2 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
    | 9, 1 => -(as_ * cs * bx_ / sr) / c2 | 9, 3 => -(as_ * cs * bz_ / sr) / c2
    | 9, 5 => af * sr * a2 / c2 | 9, 6 => as_ * a * bx_ / c2 | 9, 8 => as_ * a * bz_ / c2
    | _, _ => 0

/-- Definitional characterization of `scaledPrimRightEigYPrinted`. -/
theorem scaledPrimRightEigYPrinted_def (U : Fin 10 → ℝ) :
    scaledPrimRightEigYPrinted U = Matrix.of fun i j ↦
      let af := alphaFY U; let as_ := alphaSY U; let bx_ := betaTransXY U
      let bz_ := betaTransZY U; let sr := Real.sqrt (U 0); let a2 := perpSoundSq U
      let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 7))
      let cs := Real.sqrt (symSlowSq U (U 7)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
      let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
      let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
      match j.1, i.1 with
      | 0, 0 => af * sr / c2 | 0, 2 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
      | 0, 1 => as_ * cs * bx_ / sr / c2 | 0, 3 => as_ * cs * bz_ / sr / c2
      | 0, 5 => af * sr * a2 / c2 | 0, 6 => as_ * a * bx_ / c2 | 0, 8 => as_ * a * bz_ / c2
      | 1, 0 => as_ * sr / c2 | 1, 2 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
      | 1, 1 => -(af * cf * bx_ / sr) / c2 | 1, 3 => -(af * cf * bz_ / sr) / c2
      | 1, 5 => as_ * sr * a2 / c2 | 1, 6 => -(af * a * bx_) / c2 | 1, 8 => -(af * a * bz_) / c2
      | 2, 7 => -sp | 2, 9 => sp | 7, 7 => sp | 7, 9 => sp
      | 3, 1 => -(rp * bz_) / 2 | 3, 3 => rp * bx_ / 2
      | 3, 6 => -(sp * bz_) / 2 | 3, 8 => sp * bx_ / 2
      | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
      | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
      | 6, 1 => rp * bz_ / 2 | 6, 3 => -(rp * bx_) / 2
      | 6, 6 => -(sp * bz_) / 2 | 6, 8 => sp * bx_ / 2
      | 8, 0 => as_ * sr / c2 | 8, 2 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
      | 8, 1 => af * cf * bx_ / sr / c2 | 8, 3 => af * cf * bz_ / sr / c2
      | 8, 5 => as_ * sr * a2 / c2 | 8, 6 => -(af * a * bx_) / c2 | 8, 8 => -(af * a * bz_) / c2
      | 9, 0 => af * sr / c2 | 9, 2 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
      | 9, 1 => -(as_ * cs * bx_ / sr) / c2 | 9, 3 => -(as_ * cs * bz_ / sr) / c2
      | 9, 5 => af * sr * a2 / c2 | 9, 6 => as_ * a * bx_ / c2 | 9, 8 => as_ * a * bz_ / c2
      | _, _ => 0 := by rfl

/-- Entrywise characterization of `scaledPrimRightEigYPrinted`. -/
@[simp] theorem scaledPrimRightEigYPrinted_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    scaledPrimRightEigYPrinted U i j =
      let af := alphaFY U; let as_ := alphaSY U; let bx_ := betaTransXY U
      let bz_ := betaTransZY U; let sr := Real.sqrt (U 0); let a2 := perpSoundSq U
      let a := Real.sqrt a2; let cf := Real.sqrt (symFastSq U (U 7))
      let cs := Real.sqrt (symSlowSq U (U 7)); let q := 5 * U 4 ^ 2 + 4 * U 4 * U 0 + U 0 ^ 2
      let rq := 2 * Real.sqrt q; let c2 := 2 * Real.sqrt 2
      let sp := Real.sqrt (pPerp U / U 0); let rp := Real.sqrt (pPerp U) / U 0
      match j.1, i.1 with
      | 0, 0 => af * sr / c2 | 0, 2 => -(af * cf / sr) / c2 | 0, 4 => af * (U 4 / sr) / c2
      | 0, 1 => as_ * cs * bx_ / sr / c2 | 0, 3 => as_ * cs * bz_ / sr / c2
      | 0, 5 => af * sr * a2 / c2 | 0, 6 => as_ * a * bx_ / c2 | 0, 8 => as_ * a * bz_ / c2
      | 1, 0 => as_ * sr / c2 | 1, 2 => -(as_ * cs / sr) / c2 | 1, 4 => as_ * (U 4 / sr) / c2
      | 1, 1 => -(af * cf * bx_ / sr) / c2 | 1, 3 => -(af * cf * bz_ / sr) / c2
      | 1, 5 => as_ * sr * a2 / c2 | 1, 6 => -(af * a * bx_) / c2 | 1, 8 => -(af * a * bz_) / c2
      | 2, 7 => -sp | 2, 9 => sp | 7, 7 => sp | 7, 9 => sp
      | 3, 1 => -(rp * bz_) / 2 | 3, 3 => rp * bx_ / 2
      | 3, 6 => -(sp * bz_) / 2 | 3, 8 => sp * bx_ / 2
      | 4, 0 => sr * (2 * U 4 + U 0) / rq | 4, 4 => U 4 * sr / rq | 5, 0 => U 4 * sr / rq
      | 5, 4 => U 4 * (5 * U 4 + 2 * U 0) / (2 * Real.sqrt (U 0 * q))
      | 6, 1 => rp * bz_ / 2 | 6, 3 => -(rp * bx_) / 2
      | 6, 6 => -(sp * bz_) / 2 | 6, 8 => sp * bx_ / 2
      | 8, 0 => as_ * sr / c2 | 8, 2 => as_ * cs / sr / c2 | 8, 4 => as_ * (U 4 / sr) / c2
      | 8, 1 => af * cf * bx_ / sr / c2 | 8, 3 => af * cf * bz_ / sr / c2
      | 8, 5 => as_ * sr * a2 / c2 | 8, 6 => -(af * a * bx_) / c2 | 8, 8 => -(af * a * bz_) / c2
      | 9, 0 => af * sr / c2 | 9, 2 => af * cf / sr / c2 | 9, 4 => af * (U 4 / sr) / c2
      | 9, 1 => -(as_ * cs * bx_ / sr) / c2 | 9, 3 => -(as_ * cs * bz_ / sr) / c2
      | 9, 5 => af * sr * a2 / c2 | 9, 6 => as_ * a * bx_ / c2 | 9, 8 => as_ * a * bz_ / c2
      | _, _ => 0 := by rfl

/-- Refutation of Barth's factorization for the literal printed $y$-direction matrix across
every positive state: omitting the leading `1/2` factor scales entry `(7, 7)` by `4`, violating
both the primitive metric identity and the conservative entropy-Hessian identity. -/
theorem erratum_scaledRevY_missing_half {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    (scaledPrimRightEigYPrinted U * (scaledPrimRightEigYPrinted U)ᵀ) 7 7 =
        4 * primSymmMetric U 7 7 ∧
      scaledPrimRightEigYPrinted U * (scaledPrimRightEigYPrinted U)ᵀ ≠ primSymmMetric U ∧
      (dUdW U * scaledPrimRightEigYPrinted U) * (dUdW U * scaledPrimRightEigYPrinted U)ᵀ ≠
        dUdV U := by
  obtain ⟨hρ, _, hpp⟩ := isPositiveState_iff.mp hpos
  have hsq : Real.sqrt (pPerp U / U 0) ^ 2 = pPerp U / U 0 :=
    Real.sq_sqrt (div_nonneg hpp.le hρ.le)
  have h77 : (scaledPrimRightEigYPrinted U * (scaledPrimRightEigYPrinted U)ᵀ) 7 7 =
      4 * primSymmMetric U 7 7 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_fin10,
      scaledPrimRightEigYPrinted_apply, primSymmMetric_apply, Fin.val_zero, Fin.val_one,
      Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8,
      fin10_val_9, mul_zero, add_zero, zero_add]
    rw [show -Real.sqrt (pPerp U / U 0) * -Real.sqrt (pPerp U / U 0) +
        Real.sqrt (pPerp U / U 0) * Real.sqrt (pPerp U / U 0) =
        2 * Real.sqrt (pPerp U / U 0) ^ 2 by ring, hsq]; ring
  have hm77 : 0 < primSymmMetric U 7 7 := by
    simp only [primSymmMetric_apply, fin10_val_7]; exact div_pos hpp (by linarith)
  have hprim : scaledPrimRightEigYPrinted U * (scaledPrimRightEigYPrinted U)ᵀ ≠
      primSymmMetric U := fun heq ↦ by
    have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 7 7) heq; linarith [h77, hm77]
  refine ⟨h77, hprim, fun hcons ↦ hprim ?_⟩
  rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (dUdW U), dUdV_def] at hcons
  have h1 :
      dWdU U * (dUdW U * (scaledPrimRightEigYPrinted U * (scaledPrimRightEigYPrinted U)ᵀ) *
          (dUdW U)ᵀ) * (dWdU U)ᵀ =
        dWdU U * (dUdW U * primSymmMetric U * (dUdW U)ᵀ) * (dWdU U)ᵀ :=
    congrArg (fun M ↦ dWdU U * M * (dWdU U)ᵀ) hcons
  have hinvL : dWdU U * dUdW U = 1 := dWdU_mul_dUdW hρ.ne'
  have hinvR : (dUdW U)ᵀ * (dWdU U)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinvL, Matrix.transpose_one]
  have hcancel : ∀ X : Matrix (Fin 10) (Fin 10) ℝ,
      dWdU U * (dUdW U * X * (dUdW U)ᵀ) * (dWdU U)ᵀ = X := fun X ↦ by
    calc
      dWdU U * (dUdW U * X * (dUdW U)ᵀ) * (dWdU U)ᵀ
          = (dWdU U * dUdW U) * X * ((dUdW U)ᵀ * (dWdU U)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hinvL, hinvR, Matrix.one_mul, Matrix.mul_one]
  simpa only [hcancel] using h1

private def errataWitnessX : Fin 10 → ℝ := fun i ↦
  match i.1 with | 0 => 1 | 4 => 4 | 5 => 7 | 6 => -2 | 7 => 2 | _ => 0

private def errataWitnessY : Fin 10 → ℝ := fun i ↦
  match i.1 with | 0 => 1 | 4 => 4 | 5 => 7 | 6 => 2 | 7 => -2 | _ => 0

private def errataWitnessYPos : Fin 10 → ℝ := fun i ↦
  match i.1 with | 0 => 1 | 4 => 4 | 5 => 7 | 6 => 2 | 7 => 2 | _ => 0

private lemma errataWitness_isKatoRegime3_aux {bx by_ : ℝ} (hb : bx ^ 2 + by_ ^ 2 = 8) :
    IsKatoRegime3 fun i : Fin 10 ↦
      match i.1 with | 0 => 1 | 4 => 4 | 5 => 7 | 6 => bx | 7 => by_ | _ => 0 := by
  set U : Fin 10 → ℝ := fun i ↦
    match i.1 with | 0 => 1 | 4 => 4 | 5 => 7 | 6 => bx | 7 => by_ | _ => 0
  have hmag : magSq U = 8 := by rw [magSq_apply]; simp [U]; linarith
  have hpp : pPerp U = 1 := by rw [pPerp_apply]; simp [U]; linarith
  have hpmin : pMin U = 1 / 30 := by rw [pMin_apply, hpp, hmag]; norm_num
  have hpmax : pMax U = 9 := by rw [pMax_apply, hpp, hmag]; norm_num
  rw [isKatoRegime3_iff, isAdmissibleDomain_iff, isPositiveState_iff]
  simp only [U, hpp, hpmin, hpmax]; norm_num

private lemma witness_speeds_pos {U : Fin 10 → ℝ}
    (hρ : U 0 = 1) (hpp : pPerp U = 1) (hmag : magSq U = 8) (Bd : ℝ) (hBd : Bd ^ 2 = 4) :
    0 < alphaF U Bd ∧ 0 < alphaS U Bd ∧ symSlowSq U Bd < symFastSq U Bd ∧
      0 < Real.sqrt (symFastSq U Bd) := by
  have ha2 : perpSoundSq U = 2 := by rw [perpSoundSq_apply, hρ, hpp]; norm_num
  have hva2 : totalAlfvenSq U = 8 := by rw [totalAlfvenSq_apply, hρ, hmag]; norm_num
  have hvd2 : dirAlfvenSq U Bd = 4 := by rw [dirAlfvenSq_apply, hρ, hBd]; norm_num
  have hcf : symFastSq U Bd = (10 + Real.sqrt 68) / 2 := by
    rw [symFastSq_apply, hva2, ha2, hvd2]; norm_num; ring
  have hcs : symSlowSq U Bd = (10 - Real.sqrt 68) / 2 := by
    rw [symSlowSq_apply, hva2, ha2, hvd2]; norm_num; ring
  have hrt68_lo : (6 : ℝ) < Real.sqrt 68 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt : symSlowSq U Bd < symFastSq U Bd := by linarith
  have haf : 0 < alphaF U Bd := by
    rw [alphaF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne']
    exact Real.sqrt_pos.mpr (div_pos (by linarith) (sub_pos.mpr hlt))
  have has_ : 0 < alphaS U Bd := by
    rw [alphaS_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne']
    exact Real.sqrt_pos.mpr (div_pos (by linarith) (sub_pos.mpr hlt))
  exact ⟨haf, has_, hlt, Real.sqrt_pos.mpr (by linarith)⟩

/-- Refutation of the duplicated fast-wave label in Appendix C.2: on an explicit state in
`IsKatoRegime3`, columns `1` and `8` of `scaledPrimRightEigYPrinted` differ from the fast-wave
columns `0` and `9` and fail to satisfy the fast-wave eigenvalue equations. -/
theorem erratum_scaledRevY_label_typo (ch : ℝ) :
    ∃ U : Fin 10 → ℝ, IsKatoRegime3 U ∧
      (fun i ↦ scaledPrimRightEigYPrinted U i 1) ≠
        (fun i ↦ scaledPrimRightEigYPrinted U i 0) ∧
      (fun i ↦ scaledPrimRightEigYPrinted U i 8) ≠
        (fun i ↦ scaledPrimRightEigYPrinted U i 9) ∧
      primJacY ch U *ᵥ (fun i ↦ scaledPrimRightEigYPrinted U i 1) ≠
        symEigY ch U 0 • (fun i ↦ scaledPrimRightEigYPrinted U i 1) ∧
      primJacY ch U *ᵥ (fun i ↦ scaledPrimRightEigYPrinted U i 8) ≠
        symEigY ch U 9 • (fun i ↦ scaledPrimRightEigYPrinted U i 8) := by
  have hk3 : IsKatoRegime3 errataWitnessYPos := errataWitness_isKatoRegime3_aux (by norm_num)
  have hpos : IsPositiveState errataWitnessYPos := (isKatoRegime3_iff.mp hk3).1.isPositiveState
  have hρ : errataWitnessYPos 0 = 1 := rfl
  have h7 : errataWitnessYPos 7 = 2 := rfl
  have hpp : pPerp errataWitnessYPos = 1 := by rw [pPerp_apply]; simp [errataWitnessYPos]; norm_num
  have hmag : magSq errataWitnessYPos = 8 := by rw [magSq_apply]; simp [errataWitnessYPos]; norm_num
  obtain ⟨_, has_, hlt, _⟩ :=
    witness_speeds_pos hρ hpp hmag (errataWitnessYPos 7) (by rw [h7]; norm_num)
  have ha_ne : alphaSY errataWitnessYPos ≠ alphaFY errataWitnessYPos := by
    intro heq
    have hsq := congrArg (· ^ 2) heq
    have hBd_le : errataWitnessYPos 7 ^ 2 ≤ magSq errataWitnessYPos := by rw [h7, hmag]; norm_num
    rw [alphaSY_def, alphaFY_def,
      alphaS_sq_eq (by rw [hρ]; norm_num) (by linarith) hBd_le hlt.ne',
      alphaF_sq_eq (by rw [hρ]; norm_num) (by linarith) hBd_le hlt.ne'] at hsq
    have hnum := (div_left_inj₀ (sub_ne_zero.mpr hlt.ne')).mp hsq
    have hsum := symFastSq_add_symSlowSq errataWitnessYPos (errataWitnessYPos 7)
    have ha2 : perpSoundSq errataWitnessYPos = 2 := by rw [perpSoundSq_apply, hρ, hpp]; norm_num
    rw [totalAlfvenSq_apply, hρ, hmag, ha2] at hsum; rw [ha2] at hnum; linarith
  have hc2 : 2 * Real.sqrt 2 ≠ 0 := by positivity
  have hsgn : sgnNonneg (errataWitnessYPos 7) = 1 := by rw [sgnNonneg_apply, h7]; norm_num
  have hcol1 : (fun i ↦ scaledPrimRightEigYPrinted errataWitnessYPos i 1) =
      (fun i ↦ scaledPrimRightEigY errataWitnessYPos i 1) := by
    ext i; fin_cases i <;>
      simp only [scaledPrimRightEigYPrinted_apply, scaledPrimRightEigY_apply, Fin.val_one, hsgn,
        mul_one]
  have hcol8 : (fun i ↦ scaledPrimRightEigYPrinted errataWitnessYPos i 8) =
      (fun i ↦ scaledPrimRightEigY errataWitnessYPos i 8) := by
    ext i; fin_cases i <;>
      simp only [scaledPrimRightEigYPrinted_apply, scaledPrimRightEigY_apply, fin10_val_8, hsgn,
        mul_one]
  have hcs_lt_cf : Real.sqrt (symSlowSq errataWitnessYPos 2) <
      Real.sqrt (symFastSq errataWitnessYPos 2) :=
    Real.sqrt_lt_sqrt (symSlowSq_nonneg (by rw [hρ]; norm_num) (by linarith))
      (by simpa only [h7] using hlt)
  have hpos0 : 0 < alphaSY errataWitnessYPos / (2 * Real.sqrt 2) := by
    rw [alphaSY_def, h7]; exact div_pos has_ (by positivity)
  refine ⟨errataWitnessYPos, hk3, ?_, ?_, ?_, ?_⟩
  · intro heq; have h0 := congrFun heq 0
    simp only [scaledPrimRightEigYPrinted_apply, Fin.val_zero, Fin.val_one, hρ, Real.sqrt_one,
      mul_one] at h0
    exact ha_ne ((div_left_inj₀ hc2).mp h0)
  · intro heq; have h0 := congrFun heq 0
    simp only [scaledPrimRightEigYPrinted_apply, Fin.val_zero, fin10_val_8, fin10_val_9, hρ,
      Real.sqrt_one, mul_one] at h0
    exact ha_ne ((div_left_inj₀ hc2).mp h0)
  · rw [hcol1, scaledPrimRightEigY_col_eig hpos 1]
    intro heq; have h0 := congrFun heq 0
    simp only [Pi.smul_apply, smul_eq_mul, scaledPrimRightEigY_apply, Fin.val_zero, Fin.val_one,
      hρ, Real.sqrt_one, mul_one] at h0
    have heig := mul_right_cancel₀ hpos0.ne' h0
    simp only [symEigY_apply, Fin.val_zero, Fin.val_one, h7] at heig; linarith
  · rw [hcol8, scaledPrimRightEigY_col_eig hpos 8]
    intro heq; have h0 := congrFun heq 0
    simp only [Pi.smul_apply, smul_eq_mul, scaledPrimRightEigY_apply, Fin.val_zero, fin10_val_8,
      hρ, Real.sqrt_one, mul_one] at h0
    have heig := mul_right_cancel₀ hpos0.ne' h0
    simp only [symEigY_apply, fin10_val_8, fin10_val_9, h7] at heig; linarith

/-- Refutation of the missing $\mathrm{sgn}(B_x)$ sign factor in Appendix C.2: at an explicit
state in `IsKatoRegime3` with $B_x < 0$, `scaledPrimRightEigXPrinted` disagrees with
`scaledPrimRightEigX` and its first column is not an eigenvector of `primJacX ch U`. -/
theorem erratum_scaledRev_missing_sgn_x (ch : ℝ) :
    ∃ U : Fin 10 → ℝ, IsKatoRegime3 U ∧ U 6 < 0 ∧
      scaledPrimRightEigXPrinted U ≠ scaledPrimRightEigX U ∧
      ¬ (∃ lam : ℝ,
        primJacX ch U *ᵥ (fun i ↦ scaledPrimRightEigXPrinted U i 0) =
          lam • (fun i ↦ scaledPrimRightEigXPrinted U i 0)) := by
  have hρ : errataWitnessX 0 = 1 := rfl
  have h1v : errataWitnessX 1 = 0 := rfl
  have h6v : errataWitnessX 6 = -2 := rfl
  have hpp : pPerp errataWitnessX = 1 := by rw [pPerp_apply]; simp [errataWitnessX]; norm_num
  have hmag : magSq errataWitnessX = 8 := by rw [magSq_apply]; simp [errataWitnessX]; norm_num
  have hby : betaTransYX errataWitnessX = 1 := by
    rw [betaTransYX_apply, betaPair1_apply]; simp [errataWitnessX]
  refine ⟨errataWitnessX, errataWitness_isKatoRegime3_aux (by norm_num),
    by rw [h6v]; norm_num, ?_, ?_⟩
  · intro heq
    have h83 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 8 3) heq
    have hsgn : sgnNonneg (errataWitnessX 6) = -1 := by rw [sgnNonneg_apply, h6v]; norm_num
    simp only [scaledPrimRightEigXPrinted_apply, scaledPrimRightEigX_apply, fin10_val_3,
      fin10_val_8, hρ, hpp, hby, hsgn] at h83
    norm_num at h83
  · rintro ⟨lam, hlam⟩
    obtain ⟨haf, has_, _, hcf⟩ :=
      witness_speeds_pos hρ hpp hmag (errataWitnessX 6) (by rw [h6v]; norm_num)
    have ha : perpSoundSq errataWitnessX = 2 := by rw [perpSoundSq_apply, hρ, hpp]; norm_num
    have hvx : vx errataWitnessX = 0 := by rw [vx_apply, hρ, h1v]; norm_num
    have h0 := congrFun hlam 0; have h2 := congrFun hlam 2
    rw [primJacX_mulVec] at h0 h2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_7, Pi.smul_apply, smul_eq_mul,
      hvx, hρ, h6v, scaledPrimRightEigXPrinted_apply, ha, hby, Real.sqrt_one, mul_one,
      div_one] at h0 h2
    have hlam_eq : lam = -Real.sqrt (symFastSq errataWitnessX (-2)) := by
      have haf0 : alphaFX errataWitnessX / (2 * Real.sqrt 2) ≠ 0 := by
        rw [alphaFX_def, h6v]; exact (div_pos haf (by positivity)).ne'
      apply mul_right_cancel₀ haf0; rw [← h0]; ring
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have hlhs : 0 * (alphaSX errataWitnessX * Real.sqrt (symSlowSq errataWitnessX (-2)) /
          (2 * Real.sqrt 2)) - -2 * (alphaSX errataWitnessX * Real.sqrt 2 / (2 * Real.sqrt 2)) =
        alphaSX errataWitnessX := by field_simp [hne]; ring
    have has_pos : 0 < alphaSX errataWitnessX := by rw [alphaSX_def, h6v]; exact has_
    have hrhs : -Real.sqrt (symFastSq errataWitnessX (-2)) *
        (alphaSX errataWitnessX * Real.sqrt (symSlowSq errataWitnessX (-2)) /
          (2 * Real.sqrt 2)) ≤ 0 := by
      have hsqrt_nn : 0 ≤ Real.sqrt (symSlowSq errataWitnessX (-2)) :=
        Real.sqrt_nonneg _
      nlinarith [div_nonneg (mul_nonneg has_pos.le hsqrt_nn)
        (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2), by rwa [h6v] at hcf]
    rw [hlam_eq, hlhs] at h2; linarith

/-- Refutation of the missing $\mathrm{sgn}(B_y)$ sign factor in Appendix C.2: at an explicit
state in `IsKatoRegime3` with $B_y < 0$, `scaledPrimRightEigYPrinted` disagrees with
`scaledPrimRightEigY` and its first column is not an eigenvector of `primJacY ch U`. -/
theorem erratum_scaledRev_missing_sgn_y (ch : ℝ) :
    ∃ U : Fin 10 → ℝ, IsKatoRegime3 U ∧ U 7 < 0 ∧
      scaledPrimRightEigYPrinted U ≠ scaledPrimRightEigY U ∧
      ¬ (∃ lam : ℝ,
        primJacY ch U *ᵥ (fun i ↦ scaledPrimRightEigYPrinted U i 0) =
          lam • (fun i ↦ scaledPrimRightEigYPrinted U i 0)) := by
  have hρ : errataWitnessY 0 = 1 := rfl
  have h2v : errataWitnessY 2 = 0 := rfl
  have h7v : errataWitnessY 7 = -2 := rfl
  have hpp : pPerp errataWitnessY = 1 := by rw [pPerp_apply]; simp [errataWitnessY]; norm_num
  have hmag : magSq errataWitnessY = 8 := by rw [magSq_apply]; simp [errataWitnessY]; norm_num
  have hbx : betaTransXY errataWitnessY = 1 := by
    rw [betaTransXY_apply, betaPair1_apply]; simp [errataWitnessY]
  refine ⟨errataWitnessY, errataWitness_isKatoRegime3_aux (by norm_num),
    by rw [h7v]; norm_num, ?_, ?_⟩
  · intro heq
    have h83 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M 8 3) heq
    have hsgn : sgnNonneg (errataWitnessY 7) = -1 := by rw [sgnNonneg_apply, h7v]; norm_num
    simp only [scaledPrimRightEigYPrinted_apply, scaledPrimRightEigY_apply, fin10_val_3,
      fin10_val_8, hρ, hpp, hbx, hsgn] at h83
    norm_num at h83
  · rintro ⟨lam, hlam⟩
    obtain ⟨haf, has_, _, hcf⟩ :=
      witness_speeds_pos hρ hpp hmag (errataWitnessY 7) (by rw [h7v]; norm_num)
    have ha : perpSoundSq errataWitnessY = 2 := by rw [perpSoundSq_apply, hρ, hpp]; norm_num
    have hvy : vy errataWitnessY = 0 := by rw [vy_apply, hρ, h2v]; norm_num
    have h0 := congrFun hlam 0; have h1 := congrFun hlam 1
    rw [primJacY_mulVec] at h0 h1
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_6, Pi.smul_apply, smul_eq_mul,
      hvy, hρ, h7v, scaledPrimRightEigYPrinted_apply, ha, hbx, Real.sqrt_one, mul_one,
      div_one] at h0 h1
    have hlam_eq : lam = -Real.sqrt (symFastSq errataWitnessY (-2)) := by
      have haf0 : alphaFY errataWitnessY / (2 * Real.sqrt 2) ≠ 0 := by
        rw [alphaFY_def, h7v]; exact (div_pos haf (by positivity)).ne'
      apply mul_right_cancel₀ haf0; rw [← h0]; ring
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    have hlhs : 0 * (alphaSY errataWitnessY * Real.sqrt (symSlowSq errataWitnessY (-2)) /
          (2 * Real.sqrt 2)) - -2 * (alphaSY errataWitnessY * Real.sqrt 2 / (2 * Real.sqrt 2)) =
        alphaSY errataWitnessY := by field_simp [hne]; ring
    have has_pos : 0 < alphaSY errataWitnessY := by rw [alphaSY_def, h7v]; exact has_
    have hrhs : -Real.sqrt (symFastSq errataWitnessY (-2)) *
        (alphaSY errataWitnessY * Real.sqrt (symSlowSq errataWitnessY (-2)) /
          (2 * Real.sqrt 2)) ≤ 0 := by
      have hsqrt_nn : 0 ≤ Real.sqrt (symSlowSq errataWitnessY (-2)) :=
        Real.sqrt_nonneg _
      nlinarith [div_nonneg (mul_nonneg has_pos.le hsqrt_nn)
        (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2), by rwa [h7v] at hcf]
    rw [hlam_eq, hlhs] at h1; linarith

end AppendixCErrata

end Papers.arxiv_2602_20757
