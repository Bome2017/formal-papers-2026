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

public import PaperLib.Combinatorics.PermutationPattern.RecordStatistics
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Tactic.Ring

/-!
# Six-Variable Generating Function Ring, Symmetries, and Rational Solvers

Algebraic infrastructure for six-statistic permutation generating functions over
`MvPolynomial (Fin 6) ℤ`, specialization and dihedral swap homomorphisms, unit/rational formal
power series solvers, general reverse-complement symmetry, and identity-permutation series formulas.

## Main declarations

- **Coefficient and series rings**: `CoeffPoly`, `StatSeries`, `varP`, `varQ`, `varU`, `varV`,
  `varS`, `varT`, `xInd`, `evalVars`, `evalV1`, `evalU1`, `evalS1`, `evalT1`, `swapUSTV`,
  `evalAllOne`, `liftSeriesHom`, `seriesEvalV1`, `seriesEvalU1`, `seriesEvalS1`, `seriesEvalT1`,
  `seriesSwapUSTV`, `seriesEvalAllOne`.
- **Six-statistic weights and generating functions**: `monomial6`, `statWeight`, `permGF`,
  `countGF`, `swapUSTV_statWeight`, `statWeight_one_pos`, `permGF_revComplement`,
  `countGF_revComplement`, `idPermSeries`, `permGF_eq_idPermSeries`,
  `idPermSeries_mul_one_sub`, `idPermSeries_eq_one_add_mul_inv`.
- **Power series unit-division solvers**: `eq_mul_invOfUnit_iff`,
  `eq_mul_invOfUnit_neg_one_iff`, `eq_mul_invOfUnit_one_iff`, `solve_functional_eq_of_evalV1`.

## Source correspondence

- `main.tex`, Section 1:
  - Definition of six-statistic generating function `F_{j,\ell}(x,p,q,u,v,s,t)` (`statWeight`,
    `permGF`).
  - Reverse-complement symmetry (`\eqref{inv-com}`): general predicate form
    `permGF_revComplement` via `swapUSTV_statWeight` and `swapUSTV`.
  - Base case `j = 2` or `\ell = 2` (`\eqref{eq:1.1}`): general identity-permutation form
    `permGF_eq_idPermSeries`, `idPermSeries_mul_one_sub`, and `idPermSeries_eq_one_add_mul_inv`.
  - Rational series solver infrastructure for Sections 4--5 (`solve_functional_eq_of_evalV1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03474

/-! ### 1. Six-variable coefficient ring and evaluation homomorphisms -/

section RingAndHoms

/-- Six-variable integer polynomial ring `ℤ[p, q, u, v, s, t]` with variable indexing
`0 ↦ p`, `1 ↦ q`, `2 ↦ u`, `3 ↦ v`, `4 ↦ s`, `5 ↦ t`. -/
abbrev CoeffPoly := MvPolynomial (Fin 6) ℤ

/-- Formal power series ring `ℤ[p, q, u, v, s, t]⟦x⟧` for six-statistic generating functions. -/
abbrev StatSeries := PowerSeries CoeffPoly

/-- Indeterminate `p` tracking `asc`. -/ noncomputable def varP : CoeffPoly := MvPolynomial.X 0
/-- Indeterminate `q` tracking `des`. -/ noncomputable def varQ : CoeffPoly := MvPolynomial.X 1
/-- Indeterminate `u` tracking `lmax`. -/ noncomputable def varU : CoeffPoly := MvPolynomial.X 2
/-- Indeterminate `v` tracking `rmax`. -/ noncomputable def varV : CoeffPoly := MvPolynomial.X 3
/-- Indeterminate `s` tracking `lmin`. -/ noncomputable def varS : CoeffPoly := MvPolynomial.X 4
/-- Indeterminate `t` tracking `rmin`. -/ noncomputable def varT : CoeffPoly := MvPolynomial.X 5
/-- Formal series indeterminate `x` tracking length. -/ noncomputable def xInd : StatSeries :=
  PowerSeries.X

theorem varP_def : varP = MvPolynomial.X 0 := rfl
theorem varQ_def : varQ = MvPolynomial.X 1 := rfl
theorem varU_def : varU = MvPolynomial.X 2 := rfl
theorem varV_def : varV = MvPolynomial.X 3 := rfl
theorem varS_def : varS = MvPolynomial.X 4 := rfl
theorem varT_def : varT = MvPolynomial.X 5 := rfl
theorem xInd_def : xInd = PowerSeries.X := rfl

/-- Six-tuple assignment function on `Fin 6` ordering `(p, q, u, v, s, t)`. -/
def varsVec {R : Type*} (fp fq fu fv fs ft : R) : Fin 6 → R
  | 0 => fp | 1 => fq | 2 => fu | 3 => fv | 4 => fs | 5 => ft

@[simp, grind =] theorem varsVec_zero {R : Type*} (a b c d e f : R) : varsVec a b c d e f 0 = a :=
  rfl
@[simp, grind =] theorem varsVec_one {R : Type*} (a b c d e f : R) : varsVec a b c d e f 1 = b :=
  rfl
@[simp, grind =] theorem varsVec_two {R : Type*} (a b c d e f : R) : varsVec a b c d e f 2 = c :=
  rfl
@[simp, grind =] theorem varsVec_three {R : Type*} (a b c d e f : R) :
    varsVec a b c d e f 3 = d := rfl
@[simp, grind =] theorem varsVec_four {R : Type*} (a b c d e f : R) :
    varsVec a b c d e f 4 = e := rfl
@[simp, grind =] theorem varsVec_five {R : Type*} (a b c d e f : R) :
    varsVec a b c d e f 5 = f := rfl

/-- Ring endomorphism of `CoeffPoly` substituting `(fp, fq, fu, fv, fs, ft)` for
`(p, q, u, v, s, t)`. -/
noncomputable def evalVars (fp fq fu fv fs ft : CoeffPoly) : CoeffPoly →+* CoeffPoly :=
  MvPolynomial.eval₂Hom (Int.castRingHom CoeffPoly) (varsVec fp fq fu fv fs ft)

theorem evalVars_def (fp fq fu fv fs ft : CoeffPoly) :
    evalVars fp fq fu fv fs ft =
      MvPolynomial.eval₂Hom (Int.castRingHom CoeffPoly) (varsVec fp fq fu fv fs ft) := rfl

@[simp, grind =] theorem evalVars_varP (a b c d e f : CoeffPoly) :
    evalVars a b c d e f varP = a := by simp [evalVars_def, varP_def]
@[simp, grind =] theorem evalVars_varQ (a b c d e f : CoeffPoly) :
    evalVars a b c d e f varQ = b := by simp [evalVars_def, varQ_def]
@[simp, grind =] theorem evalVars_varU (a b c d e f : CoeffPoly) :
    evalVars a b c d e f varU = c := by simp [evalVars_def, varU_def]
@[simp, grind =] theorem evalVars_varV (a b c d e f : CoeffPoly) :
    evalVars a b c d e f varV = d := by simp [evalVars_def, varV_def]
@[simp, grind =] theorem evalVars_varS (a b c d e f : CoeffPoly) :
    evalVars a b c d e f varS = e := by simp [evalVars_def, varS_def]
@[simp, grind =] theorem evalVars_varT (a b c d e f : CoeffPoly) :
    evalVars a b c d e f varT = f := by simp [evalVars_def, varT_def]

/-- Coefficient specialization setting `v = 1`. -/
noncomputable def evalV1 : CoeffPoly →+* CoeffPoly := evalVars varP varQ varU 1 varS varT
/-- Coefficient specialization setting `u = 1`. -/
noncomputable def evalU1 : CoeffPoly →+* CoeffPoly := evalVars varP varQ 1 varV varS varT
/-- Coefficient specialization setting `s = 1`. -/
noncomputable def evalS1 : CoeffPoly →+* CoeffPoly := evalVars varP varQ varU varV 1 varT
/-- Coefficient specialization setting `t = 1`. -/
noncomputable def evalT1 : CoeffPoly →+* CoeffPoly := evalVars varP varQ varU varV varS 1
/-- Coefficient specialization swapping `u ↔ t` and `v ↔ s` under reverse-complement. -/
noncomputable def swapUSTV : CoeffPoly →+* CoeffPoly := evalVars varP varQ varT varS varV varU
/-- Coefficient specialization setting all six variables `p = q = u = v = s = t = 1`. -/
noncomputable def evalAllOne : CoeffPoly →+* ℤ := MvPolynomial.eval (fun _ ↦ (1 : ℤ))

theorem evalV1_def : evalV1 = evalVars varP varQ varU 1 varS varT := rfl
theorem evalU1_def : evalU1 = evalVars varP varQ 1 varV varS varT := rfl
theorem evalS1_def : evalS1 = evalVars varP varQ varU varV 1 varT := rfl
theorem evalT1_def : evalT1 = evalVars varP varQ varU varV varS 1 := rfl
theorem swapUSTV_def : swapUSTV = evalVars varP varQ varT varS varV varU := rfl
theorem evalAllOne_def : evalAllOne = MvPolynomial.eval (fun _ ↦ (1 : ℤ)) := rfl

@[simp, grind =] theorem evalV1_varP : evalV1 varP = varP := evalVars_varP ..
@[simp, grind =] theorem evalV1_varQ : evalV1 varQ = varQ := evalVars_varQ ..
@[simp, grind =] theorem evalV1_varU : evalV1 varU = varU := evalVars_varU ..
@[simp, grind =] theorem evalV1_varV : evalV1 varV = 1 := evalVars_varV ..
@[simp, grind =] theorem evalV1_varS : evalV1 varS = varS := evalVars_varS ..
@[simp, grind =] theorem evalV1_varT : evalV1 varT = varT := evalVars_varT ..

@[simp, grind =] theorem evalU1_varP : evalU1 varP = varP := evalVars_varP ..
@[simp, grind =] theorem evalU1_varQ : evalU1 varQ = varQ := evalVars_varQ ..
@[simp, grind =] theorem evalU1_varU : evalU1 varU = 1 := evalVars_varU ..
@[simp, grind =] theorem evalU1_varV : evalU1 varV = varV := evalVars_varV ..
@[simp, grind =] theorem evalU1_varS : evalU1 varS = varS := evalVars_varS ..
@[simp, grind =] theorem evalU1_varT : evalU1 varT = varT := evalVars_varT ..

@[simp, grind =] theorem evalS1_varP : evalS1 varP = varP := evalVars_varP ..
@[simp, grind =] theorem evalS1_varQ : evalS1 varQ = varQ := evalVars_varQ ..
@[simp, grind =] theorem evalS1_varU : evalS1 varU = varU := evalVars_varU ..
@[simp, grind =] theorem evalS1_varV : evalS1 varV = varV := evalVars_varV ..
@[simp, grind =] theorem evalS1_varS : evalS1 varS = 1 := evalVars_varS ..
@[simp, grind =] theorem evalS1_varT : evalS1 varT = varT := evalVars_varT ..

@[simp, grind =] theorem evalT1_varP : evalT1 varP = varP := evalVars_varP ..
@[simp, grind =] theorem evalT1_varQ : evalT1 varQ = varQ := evalVars_varQ ..
@[simp, grind =] theorem evalT1_varU : evalT1 varU = varU := evalVars_varU ..
@[simp, grind =] theorem evalT1_varV : evalT1 varV = varV := evalVars_varV ..
@[simp, grind =] theorem evalT1_varS : evalT1 varS = varS := evalVars_varS ..
@[simp, grind =] theorem evalT1_varT : evalT1 varT = 1 := evalVars_varT ..

@[simp, grind =] theorem swapUSTV_varP : swapUSTV varP = varP := evalVars_varP ..
@[simp, grind =] theorem swapUSTV_varQ : swapUSTV varQ = varQ := evalVars_varQ ..
@[simp, grind =] theorem swapUSTV_varU : swapUSTV varU = varT := evalVars_varU ..
@[simp, grind =] theorem swapUSTV_varV : swapUSTV varV = varS := evalVars_varV ..
@[simp, grind =] theorem swapUSTV_varS : swapUSTV varS = varV := evalVars_varS ..
@[simp, grind =] theorem swapUSTV_varT : swapUSTV varT = varU := evalVars_varT ..

@[simp, grind =] theorem evalAllOne_varP : evalAllOne varP = 1 := by simp [evalAllOne_def, varP_def]
@[simp, grind =] theorem evalAllOne_varQ : evalAllOne varQ = 1 := by simp [evalAllOne_def, varQ_def]
@[simp, grind =] theorem evalAllOne_varU : evalAllOne varU = 1 := by simp [evalAllOne_def, varU_def]
@[simp, grind =] theorem evalAllOne_varV : evalAllOne varV = 1 := by simp [evalAllOne_def, varV_def]
@[simp, grind =] theorem evalAllOne_varS : evalAllOne varS = 1 := by simp [evalAllOne_def, varS_def]
@[simp, grind =] theorem evalAllOne_varT : evalAllOne varT = 1 := by simp [evalAllOne_def, varT_def]

private lemma coeffPoly_ringHom_ext {R : Type*} [CommRing R] (f g : CoeffPoly →+* R)
    (hX : ∀ i : Fin 6, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.ringHom_ext (fun c ↦ by simp) hX

private lemma fin6_cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  rcases i with ⟨n, hn⟩; simp only [Fin.ext_iff]; omega

/-- The reverse-complement variable swap `swapUSTV` is an involution. -/
theorem swapUSTV_comp_swapUSTV : swapUSTV.comp swapUSTV = RingHom.id CoeffPoly := by
  refine coeffPoly_ringHom_ext _ _ fun i ↦ ?_
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [swapUSTV_def, evalVars_def, varP_def, varQ_def, varU_def, varV_def, varS_def, varT_def]

/-- Applying `swapUSTV` twice returns the original polynomial. -/
@[simp, grind =] theorem swapUSTV_swapUSTV (c : CoeffPoly) : swapUSTV (swapUSTV c) = c :=
  RingHom.congr_fun swapUSTV_comp_swapUSTV c

/-- Setting `v = 1` is idempotent on `CoeffPoly`. -/
theorem evalV1_comp_evalV1 : evalV1.comp evalV1 = evalV1 := by
  refine coeffPoly_ringHom_ext _ _ fun i ↦ ?_
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalV1_def, evalVars_def, varP_def, varQ_def, varU_def, varS_def, varT_def]

/-- Applying `evalV1` twice is the same as applying `evalV1` once. -/
@[simp, grind =] theorem evalV1_evalV1 (c : CoeffPoly) : evalV1 (evalV1 c) = evalV1 c :=
  RingHom.congr_fun evalV1_comp_evalV1 c

/-- `evalAllOne` is invariant under the reverse-complement swap `swapUSTV`. -/
theorem evalAllOne_comp_swapUSTV : evalAllOne.comp swapUSTV = evalAllOne := by
  refine coeffPoly_ringHom_ext _ _ fun i ↦ ?_
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [evalAllOne_def, swapUSTV_def, evalVars_def, varP_def, varQ_def, varU_def, varV_def,
      varS_def, varT_def]

/-- Evaluating all variables to `1` after `swapUSTV` equals evaluating directly to `1`. -/
@[simp, grind =] theorem evalAllOne_swapUSTV (c : CoeffPoly) :
    evalAllOne (swapUSTV c) = evalAllOne c :=
  RingHom.congr_fun evalAllOne_comp_swapUSTV c

/-- Lift a coefficient ring homomorphism `φ : CoeffPoly →+* R` coefficientwise to `StatSeries`. -/
noncomputable def liftSeriesHom {R : Type*} [CommRing R] (φ : CoeffPoly →+* R) :
    StatSeries →+* PowerSeries R := PowerSeries.map φ

theorem liftSeriesHom_def {R : Type*} [CommRing R] (φ : CoeffPoly →+* R) :
    liftSeriesHom φ = PowerSeries.map φ := rfl

@[simp, grind =] theorem coeff_liftSeriesHom {R : Type*} [CommRing R] (φ : CoeffPoly →+* R)
    (n : ℕ) (f : StatSeries) :
    PowerSeries.coeff n (liftSeriesHom φ f) = φ (PowerSeries.coeff n f) := PowerSeries.coeff_map ..

@[simp, grind =] theorem liftSeriesHom_C {R : Type*} [CommRing R] (φ : CoeffPoly →+* R)
    (c : CoeffPoly) :
    liftSeriesHom φ (PowerSeries.C c) = PowerSeries.C (φ c) := PowerSeries.map_C ..

@[simp, grind =] theorem liftSeriesHom_X {R : Type*} [CommRing R] (φ : CoeffPoly →+* R) :
    liftSeriesHom φ xInd = (PowerSeries.X : PowerSeries R) := PowerSeries.map_X ..

/-- Series specialization setting `v = 1`. -/
noncomputable def seriesEvalV1 : StatSeries →+* StatSeries := liftSeriesHom evalV1
/-- Series specialization setting `u = 1`. -/
noncomputable def seriesEvalU1 : StatSeries →+* StatSeries := liftSeriesHom evalU1
/-- Series specialization setting `s = 1`. -/
noncomputable def seriesEvalS1 : StatSeries →+* StatSeries := liftSeriesHom evalS1
/-- Series specialization setting `t = 1`. -/
noncomputable def seriesEvalT1 : StatSeries →+* StatSeries := liftSeriesHom evalT1
/-- Series involution swapping `u ↔ t` and `v ↔ s`. -/
noncomputable def seriesSwapUSTV : StatSeries →+* StatSeries := liftSeriesHom swapUSTV
/-- Series specialization setting `p = q = u = v = s = t = 1` in `PowerSeries ℤ`. -/
noncomputable def seriesEvalAllOne : StatSeries →+* PowerSeries ℤ := liftSeriesHom evalAllOne

theorem seriesEvalV1_def : seriesEvalV1 = liftSeriesHom evalV1 := rfl
theorem seriesEvalU1_def : seriesEvalU1 = liftSeriesHom evalU1 := rfl
theorem seriesEvalS1_def : seriesEvalS1 = liftSeriesHom evalS1 := rfl
theorem seriesEvalT1_def : seriesEvalT1 = liftSeriesHom evalT1 := rfl
theorem seriesSwapUSTV_def : seriesSwapUSTV = liftSeriesHom swapUSTV := rfl
theorem seriesEvalAllOne_def : seriesEvalAllOne = liftSeriesHom evalAllOne := rfl

@[simp, grind =] theorem seriesEvalV1_seriesEvalV1 (f : StatSeries) :
    seriesEvalV1 (seriesEvalV1 f) = seriesEvalV1 f := by
  refine PowerSeries.ext fun n ↦ ?_; simp [seriesEvalV1_def]
@[simp, grind =] theorem seriesSwapUSTV_seriesSwapUSTV (f : StatSeries) :
    seriesSwapUSTV (seriesSwapUSTV f) = f := by
  refine PowerSeries.ext fun n ↦ ?_; simp [seriesSwapUSTV_def]
@[simp, grind =] theorem seriesEvalAllOne_seriesSwapUSTV (f : StatSeries) :
    seriesEvalAllOne (seriesSwapUSTV f) = seriesEvalAllOne f := by
  refine PowerSeries.ext fun n ↦ ?_; simp [seriesEvalAllOne_def, seriesSwapUSTV_def]

@[simp, grind =] theorem seriesEvalV1_C (c : CoeffPoly) :
    seriesEvalV1 (PowerSeries.C c) = PowerSeries.C (evalV1 c) := PowerSeries.map_C ..
@[simp, grind =] theorem seriesEvalV1_X : seriesEvalV1 xInd = xInd := PowerSeries.map_X ..
@[simp, grind =] theorem seriesEvalU1_C (c : CoeffPoly) :
    seriesEvalU1 (PowerSeries.C c) = PowerSeries.C (evalU1 c) := PowerSeries.map_C ..
@[simp, grind =] theorem seriesEvalU1_X : seriesEvalU1 xInd = xInd := PowerSeries.map_X ..
@[simp, grind =] theorem seriesEvalS1_C (c : CoeffPoly) :
    seriesEvalS1 (PowerSeries.C c) = PowerSeries.C (evalS1 c) := PowerSeries.map_C ..
@[simp, grind =] theorem seriesEvalS1_X : seriesEvalS1 xInd = xInd := PowerSeries.map_X ..
@[simp, grind =] theorem seriesEvalT1_C (c : CoeffPoly) :
    seriesEvalT1 (PowerSeries.C c) = PowerSeries.C (evalT1 c) := PowerSeries.map_C ..
@[simp, grind =] theorem seriesEvalT1_X : seriesEvalT1 xInd = xInd := PowerSeries.map_X ..
@[simp, grind =] theorem seriesSwapUSTV_C (c : CoeffPoly) :
    seriesSwapUSTV (PowerSeries.C c) = PowerSeries.C (swapUSTV c) := PowerSeries.map_C ..
@[simp, grind =] theorem seriesSwapUSTV_X : seriesSwapUSTV xInd = xInd := PowerSeries.map_X ..
@[simp, grind =] theorem seriesEvalAllOne_C (c : CoeffPoly) :
    seriesEvalAllOne (PowerSeries.C c) = PowerSeries.C (evalAllOne c) := PowerSeries.map_C ..
@[simp, grind =] theorem seriesEvalAllOne_X :
    seriesEvalAllOne xInd = (PowerSeries.X : PowerSeries ℤ) := PowerSeries.map_X ..

end RingAndHoms

/-! ### 2. Six-statistic weights, generating functions, symmetries, and base case -/

section StatGeneratingFunctions

/-- Six-statistic monomial `p^ap * q^aq * u^au * v^av * s^as_ * t^at_` in `CoeffPoly`. -/
noncomputable def monomial6 (ap aq au av as_ at_ : ℕ) : CoeffPoly :=
  varP ^ ap * varQ ^ aq * varU ^ au * varV ^ av * varS ^ as_ * varT ^ at_

theorem monomial6_def (ap aq au av as_ at_ : ℕ) :
    monomial6 ap aq au av as_ at_ =
      varP ^ ap * varQ ^ aq * varU ^ au * varV ^ av * varS ^ as_ * varT ^ at_ := rfl

@[simp, grind =] theorem monomial6_zero : monomial6 0 0 0 0 0 0 = 1 := by simp [monomial6_def]

theorem monomial6_mul (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℕ) :
    monomial6 a1 a2 a3 a4 a5 a6 * monomial6 b1 b2 b3 b4 b5 b6 =
      monomial6 (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) := by
  simp only [monomial6_def, pow_add]; ring

@[simp, grind =] theorem evalVars_monomial6 (fp fq fu fv fs ft : CoeffPoly)
    (ap aq au av as_ at_ : ℕ) :
    evalVars fp fq fu fv fs ft (monomial6 ap aq au av as_ at_) =
      fp ^ ap * fq ^ aq * fu ^ au * fv ^ av * fs ^ as_ * ft ^ at_ := by simp [monomial6_def]

@[simp, grind =] theorem evalV1_monomial6 (ap aq au av as_ at_ : ℕ) :
    evalV1 (monomial6 ap aq au av as_ at_) = monomial6 ap aq au 0 as_ at_ := by
  simp [evalV1_def, monomial6_def]
@[simp, grind =] theorem evalU1_monomial6 (ap aq au av as_ at_ : ℕ) :
    evalU1 (monomial6 ap aq au av as_ at_) = monomial6 ap aq 0 av as_ at_ := by
  simp [evalU1_def, monomial6_def]
@[simp, grind =] theorem evalS1_monomial6 (ap aq au av as_ at_ : ℕ) :
    evalS1 (monomial6 ap aq au av as_ at_) = monomial6 ap aq au av 0 at_ := by
  simp [evalS1_def, monomial6_def]
@[simp, grind =] theorem evalT1_monomial6 (ap aq au av as_ at_ : ℕ) :
    evalT1 (monomial6 ap aq au av as_ at_) = monomial6 ap aq au av as_ 0 := by
  simp [evalT1_def, monomial6_def]
@[simp, grind =] theorem swapUSTV_monomial6 (ap aq au av as_ at_ : ℕ) :
    swapUSTV (monomial6 ap aq au av as_ at_) = monomial6 ap aq at_ as_ av au := by
  simp [swapUSTV_def, monomial6_def]; ring
@[simp, grind =] theorem evalAllOne_monomial6 (ap aq au av as_ at_ : ℕ) :
    evalAllOne (monomial6 ap aq au av as_ at_) = 1 := by simp [monomial6_def]

/-- Joint six-statistic monomial weight
`p^asc(σ) * q^des(σ) * u^lmax(σ) * v^rmax(σ) * s^lmin(σ) * t^rmin(σ)` of `σ : Perm (Fin n)`. -/
noncomputable def statWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) : CoeffPoly :=
  monomial6 σ.ascentCount σ.descentCount σ.lmax σ.rmax σ.lmin σ.rmin

theorem statWeight_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    statWeight σ = monomial6 σ.ascentCount σ.descentCount σ.lmax σ.rmax σ.lmin σ.rmin := rfl

@[simp, grind =] theorem statWeight_zero (σ : Equiv.Perm (Fin 0)) : statWeight σ = 1 := by
  simp [statWeight_def]

@[simp, grind =] theorem evalAllOne_statWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    evalAllOne (statWeight σ) = 1 := evalAllOne_monomial6 ..

/-- Under reverse-complement `Fin.revPerm * σ * Fin.revPerm`, `swapUSTV` transforms
`statWeight σ` into `statWeight (Fin.revPerm * σ * Fin.revPerm)`. -/
@[simp, grind =] theorem swapUSTV_statWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    swapUSTV (statWeight σ) = statWeight (Fin.revPerm * σ * Fin.revPerm) := by
  rw [statWeight_def, statWeight_def, swapUSTV_monomial6,
    Equiv.Perm.ascentCount_revPerm_mul_revPerm, Equiv.Perm.descentCount_revPerm_mul_revPerm,
    Equiv.Perm.lmax_revPerm_mul_revPerm, Equiv.Perm.rmax_revPerm_mul_revPerm,
    Equiv.Perm.lmin_revPerm_mul_revPerm, Equiv.Perm.rmin_revPerm_mul_revPerm]

/-- Left-to-right maximum finset of the identity permutation `1 : Perm (Fin n)`. -/
theorem lmaxSet_perm_one (n : ℕ) : (1 : Equiv.Perm (Fin n)).lmaxSet = Finset.univ := by
  ext i; simp [Equiv.Perm.mem_lmaxSet_iff, Equiv.Perm.isLeftToRightMaxAt_iff]

/-- Left-to-right maximum count of the identity permutation `1 : Perm (Fin n)` is `n`. -/
@[simp, grind =] theorem lmax_perm_one (n : ℕ) : (1 : Equiv.Perm (Fin n)).lmax = n := by
  rw [Equiv.Perm.lmax_def, lmaxSet_perm_one, Finset.card_univ, Fintype.card_fin]

/-- Right-to-left minimum finset of the identity permutation `1 : Perm (Fin n)`. -/
theorem rminSet_perm_one (n : ℕ) : (1 : Equiv.Perm (Fin n)).rminSet = Finset.univ := by
  ext i; simp [Equiv.Perm.mem_rminSet_iff, Equiv.Perm.isRightToLeftMinAt_iff]

/-- Right-to-left minimum count of the identity permutation `1 : Perm (Fin n)` is `n`. -/
@[simp, grind =] theorem rmin_perm_one (n : ℕ) : (1 : Equiv.Perm (Fin n)).rmin = n := by
  rw [Equiv.Perm.rmin_def, rminSet_perm_one, Finset.card_univ, Fintype.card_fin]

/-- For `0 < n`, the unique right-to-left maximum of `1 : Perm (Fin n)` is `n - 1`. -/
theorem rmaxSet_perm_one {n : ℕ} (hn : 0 < n) :
    (1 : Equiv.Perm (Fin n)).rmaxSet = {⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩} := by
  ext i
  simp only [Equiv.Perm.mem_rmaxSet_iff, Equiv.Perm.isRightToLeftMaxAt_iff,
    Equiv.Perm.one_apply, Finset.mem_singleton, Fin.ext_iff]
  refine ⟨fun h ↦ ?_, fun hi j hj ↦ ?_⟩
  · by_contra hne
    have hlt : i.val + 1 < n := by have := i.isLt; omega
    have h1 := Fin.lt_def.mp (h ⟨i.val + 1, hlt⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)))
    dsimp at h1; omega
  · have := Fin.lt_def.mp hj; have := j.isLt; omega

/-- For `0 < n`, `rmax (1 : Perm (Fin n)) = 1`. -/
@[simp, grind =] theorem rmax_perm_one {n : ℕ} (hn : 0 < n) :
    (1 : Equiv.Perm (Fin n)).rmax = 1 := by
  rw [Equiv.Perm.rmax_def, rmaxSet_perm_one hn, Finset.card_singleton]

/-- For `0 < n`, the unique left-to-right minimum of `1 : Perm (Fin n)` is `0`. -/
theorem lminSet_perm_one {n : ℕ} (hn : 0 < n) :
    (1 : Equiv.Perm (Fin n)).lminSet = {⟨0, hn⟩} := by
  ext i
  simp only [Equiv.Perm.mem_lminSet_iff, Equiv.Perm.isLeftToRightMinAt_iff,
    Equiv.Perm.one_apply, Finset.mem_singleton, Fin.ext_iff]
  refine ⟨fun h ↦ ?_, fun hi j hj ↦ ?_⟩
  · by_contra hne
    have h1 := Fin.lt_def.mp (h ⟨0, hn⟩ (Fin.lt_def.mpr (Nat.pos_of_ne_zero hne)))
    dsimp at h1; omega
  · have := Fin.lt_def.mp hj; omega

/-- For `0 < n`, `lmin (1 : Perm (Fin n)) = 1`. -/
@[simp, grind =] theorem lmin_perm_one {n : ℕ} (hn : 0 < n) :
    (1 : Equiv.Perm (Fin n)).lmin = 1 := by
  rw [Equiv.Perm.lmin_def, lminSet_perm_one hn, Finset.card_singleton]

/-- Weight of the identity permutation `1 : Perm (Fin n)` for `0 < n`. -/
theorem statWeight_one_pos {n : ℕ} (hn : 0 < n) :
    statWeight (1 : Equiv.Perm (Fin n)) =
      varP ^ (n - 1) * varU ^ n * varV * varS * varT ^ n := by
  rw [statWeight_def, Equiv.Perm.ascentCount_perm_one, Equiv.Perm.descentCount_perm_one,
    lmax_perm_one, rmax_perm_one hn, lmin_perm_one hn, rmin_perm_one, monomial6_def]
  simp

/-- Six-statistic generating function `∑ n, x^n * ∑_{P n σ} statWeight σ` for a permutation
family `P : ∀ n, Equiv.Perm (Fin n) → Prop`. -/
noncomputable def permGF (P : ∀ n, Equiv.Perm (Fin n) → Prop) : StatSeries :=
  PowerSeries.mk fun n ↦
    ∑ σ : Equiv.Perm (Fin n),
      @ite CoeffPoly (P n σ) (Classical.propDecidable (P n σ)) (statWeight σ) 0

theorem permGF_def (P : ∀ n, Equiv.Perm (Fin n) → Prop) :
    permGF P = PowerSeries.mk fun n ↦
      ∑ σ : Equiv.Perm (Fin n),
        @ite CoeffPoly (P n σ) (Classical.propDecidable (P n σ)) (statWeight σ) 0 := rfl

/-- Ordinary enumerative generating function `∑ n, |{σ ∈ S_n | P n σ}| x^n` over `ℤ`. -/
noncomputable def countGF (P : ∀ n, Equiv.Perm (Fin n) → Prop) : PowerSeries ℤ :=
  seriesEvalAllOne (permGF P)

theorem countGF_def (P : ∀ n, Equiv.Perm (Fin n) → Prop) :
    countGF P = seriesEvalAllOne (permGF P) := rfl

/-- Coefficient of `x^n` in `permGF P` for any `DecidablePred (P n)`. -/
theorem coeff_permGF (P : ∀ n, Equiv.Perm (Fin n) → Prop) (n : ℕ) [DecidablePred (P n)] :
    PowerSeries.coeff n (permGF P) =
      ∑ σ : Equiv.Perm (Fin n), if P n σ then statWeight σ else 0 := by
  rw [permGF_def, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases h : P n σ <;> simp [h]

/-- Filtered sum formula for the `x^n` coefficient of `permGF P`. -/
theorem coeff_permGF_filter (P : ∀ n, Equiv.Perm (Fin n) → Prop) (n : ℕ) [DecidablePred (P n)] :
    PowerSeries.coeff n (permGF P) = ∑ σ ∈ Finset.univ.filter (P n), statWeight σ := by
  rw [coeff_permGF, Finset.sum_filter]

/-- Coefficient of `x^n` in `countGF P` equals the cardinality of `{σ : Perm (Fin n) | P n σ}`. -/
theorem coeff_countGF (P : ∀ n, Equiv.Perm (Fin n) → Prop) (n : ℕ) [DecidablePred (P n)] :
    PowerSeries.coeff n (countGF P) = ((Finset.univ.filter (P n)).card : ℤ) := by
  rw [countGF_def, seriesEvalAllOne_def, coeff_liftSeriesHom, coeff_permGF_filter, map_sum]
  simp [evalAllOne_statWeight]

/-- Constant term of `permGF P` is `1` whenever the empty permutation satisfies `P 0 1`. -/
theorem constantCoeff_permGF_of_zero {P : ∀ n, Equiv.Perm (Fin n) → Prop} (h0 : P 0 1) :
    PowerSeries.constantCoeff (permGF P) = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_permGF]
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext σ; simp [Subsingleton.elim σ 1]
  rw [h1, Finset.sum_singleton, ite_eq_left h0, statWeight_zero]

/-- Constant term of `countGF P` is `1` whenever the empty permutation satisfies `P 0 1`. -/
theorem constantCoeff_countGF_of_zero {P : ∀ n, Equiv.Perm (Fin n) → Prop} (h0 : P 0 1) :
    PowerSeries.constantCoeff (countGF P) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, countGF_def, seriesEvalAllOne_def,
    coeff_liftSeriesHom, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_permGF_of_zero h0, map_one]

/-- Pointwise equivalent permutation predicates yield equal generating functions. -/
theorem permGF_congr {P Q : ∀ n, Equiv.Perm (Fin n) → Prop}
    (hPQ : ∀ n (σ : Equiv.Perm (Fin n)), P n σ ↔ Q n σ) : permGF P = permGF Q := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_permGF, coeff_permGF]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [hPQ n σ]

/-- Pointwise equivalent permutation predicates yield equal ordinary generating functions. -/
theorem countGF_congr {P Q : ∀ n, Equiv.Perm (Fin n) → Prop}
    (hPQ : ∀ n (σ : Equiv.Perm (Fin n)), P n σ ↔ Q n σ) : countGF P = countGF Q :=
  congrArg seriesEvalAllOne (permGF_congr hPQ)

private def revConjEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun σ := Fin.revPerm * σ * Fin.revPerm
  invFun σ := Fin.revPerm * σ * Fin.revPerm
  left_inv σ := by ext i; simp [Equiv.Perm.mul_apply]
  right_inv σ := by ext i; simp [Equiv.Perm.mul_apply]

/-- General reverse-complement symmetry for six-statistic generating functions:
if `P n (Fin.revPerm * σ * Fin.revPerm) ↔ Q n σ` for all `n` and `σ`, then swapping
`(u, v, s, t) ↔ (t, s, v, u)` maps `permGF P` to `permGF Q`. -/
theorem permGF_revComplement {P Q : ∀ n, Equiv.Perm (Fin n) → Prop}
    (hPQ : ∀ n (σ : Equiv.Perm (Fin n)), P n (Fin.revPerm * σ * Fin.revPerm) ↔ Q n σ) :
    seriesSwapUSTV (permGF P) = permGF Q := by
  classical
  refine PowerSeries.ext fun n ↦ ?_
  rw [seriesSwapUSTV_def, coeff_liftSeriesHom, coeff_permGF, coeff_permGF, map_sum]
  have hterm :
      (∑ σ : Equiv.Perm (Fin n), swapUSTV (if P n σ then statWeight σ else 0)) =
        ∑ σ : Equiv.Perm (Fin n),
          if P n σ then statWeight (Fin.revPerm * σ * Fin.revPerm) else 0 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h : P n σ
    · rw [ite_eq_left h, ite_eq_left h, swapUSTV_statWeight]
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
  rw [hterm]
  refine Fintype.sum_equiv (revConjEquiv n) _ _ fun σ ↦ ?_
  change (if P n σ then statWeight (Fin.revPerm * σ * Fin.revPerm) else 0) =
    if Q n (Fin.revPerm * σ * Fin.revPerm) then statWeight (Fin.revPerm * σ * Fin.revPerm) else 0
  have hinv : Fin.revPerm * (Fin.revPerm * σ * Fin.revPerm) * Fin.revPerm = σ :=
    (revConjEquiv n).left_inv σ
  have heqv : P n σ ↔ Q n (Fin.revPerm * σ * Fin.revPerm) := by
    have h := hPQ n (Fin.revPerm * σ * Fin.revPerm)
    rwa [hinv] at h
  simp only [heqv]

/-- Reverse-complement dual predicates have identical ordinary generating functions. -/
theorem countGF_revComplement {P Q : ∀ n, Equiv.Perm (Fin n) → Prop}
    (hPQ : ∀ n (σ : Equiv.Perm (Fin n)), P n (Fin.revPerm * σ * Fin.revPerm) ↔ Q n σ) :
    countGF P = countGF Q := by
  rw [countGF_def, ← seriesEvalAllOne_seriesSwapUSTV (permGF P), permGF_revComplement hPQ,
    ← countGF_def]

/-- Closed-form power series `1 + ∑_{n ≥ 1} p^(n-1) u^n v s t^n x^n` for the identity
permutation family. -/
noncomputable def idPermSeries : StatSeries :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else varP ^ (n - 1) * varU ^ n * varV * varS * varT ^ n

theorem idPermSeries_def :
    idPermSeries =
      PowerSeries.mk fun n ↦
        if n = 0 then 1 else varP ^ (n - 1) * varU ^ n * varV * varS * varT ^ n := rfl

@[simp, grind =] theorem coeff_idPermSeries (n : ℕ) :
    PowerSeries.coeff n idPermSeries =
      if n = 0 then 1 else varP ^ (n - 1) * varU ^ n * varV * varS * varT ^ n :=
  PowerSeries.coeff_mk n _

/-- Any predicate selecting solely the identity permutation `1` at every length has generating
function equal to `idPermSeries`. -/
theorem permGF_eq_idPermSeries {P : ∀ n, Equiv.Perm (Fin n) → Prop}
    (hP : ∀ n (σ : Equiv.Perm (Fin n)), P n σ ↔ σ = 1) : permGF P = idPermSeries := by
  classical
  refine PowerSeries.ext fun n ↦ ?_; rw [coeff_permGF, coeff_idPermSeries]
  have hsum :
      (∑ σ : Equiv.Perm (Fin n), if P n σ then statWeight σ else 0) =
        statWeight (1 : Equiv.Perm (Fin n)) := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · rw [ite_eq_left ((hP n 1).mpr rfl)]
    · intro σ _ hne; rw [ite_eq_right (fun h ↦ hne ((hP n σ).mp h))]
    · intro hmem; exact absurd (Finset.mem_univ (1 : Equiv.Perm (Fin n))) hmem
  rw [hsum]; rcases n with _ | m
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero m), statWeight_one_pos (Nat.succ_pos m)]

/-- Cleared-denominator identity `(1 - p u t x) * idPermSeries = (1 - p u t x) + u v s t x`. -/
theorem idPermSeries_mul_one_sub :
    (1 - PowerSeries.C (varP * varU * varT) * xInd) * idPermSeries =
      1 - PowerSeries.C (varP * varU * varT) * xInd +
        PowerSeries.C (varU * varV * varS * varT) * xInd := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, map_add, map_sub]
  rcases n with _ | m
  · simp [xInd_def]
  · rw [xInd_def, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m)]
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]; rcases m with _ | k
    · simp only [coeff_idPermSeries, ite_true, ite_eq_right (Nat.succ_ne_zero 0), Nat.sub_self,
        pow_zero, mul_one, one_mul]; ring
    · simp only [coeff_idPermSeries, ite_eq_right (Nat.succ_ne_zero _), add_tsub_cancel_right]
      have hk : k + 1 + 1 ≠ 1 := by omega
      rw [ite_eq_right hk, mul_zero, sub_zero, pow_succ varP k, pow_succ varU (k + 1),
        pow_succ varT (k + 1)]; ring

/-- Explicit rational formula `idPermSeries = 1 + (u v s t x) * (1 - p u t x)⁻¹`. -/
theorem idPermSeries_eq_one_add_mul_inv :
    idPermSeries =
      1 + PowerSeries.C (varU * varV * varS * varT) * xInd *
        PowerSeries.invOfUnit (1 - PowerSeries.C (varP * varU * varT) * xInd) 1 := by
  let d : StatSeries := 1 - PowerSeries.C (varP * varU * varT) * xInd
  have hd0 : PowerSeries.constantCoeff d = ((1 : CoeffPolyˣ) : CoeffPoly) := by simp [d, xInd_def]
  have hmul : d * (idPermSeries - 1) = PowerSeries.C (varU * varV * varS * varT) * xInd := by
    have h1 := idPermSeries_mul_one_sub
    change d * idPermSeries = d + PowerSeries.C (varU * varV * varS * varT) * xInd at h1
    rw [mul_sub, mul_one, h1, add_sub_cancel_left]
  calc idPermSeries = 1 + (idPermSeries - 1) * (d * PowerSeries.invOfUnit d 1) := by
        rw [PowerSeries.mul_invOfUnit d 1 hd0, mul_one, add_sub_cancel]
    _ = 1 + (d * (idPermSeries - 1)) * PowerSeries.invOfUnit d 1 := by ring
    _ = 1 + PowerSeries.C (varU * varV * varS * varT) * xInd * PowerSeries.invOfUnit d 1 := by
        rw [hmul]

/-- Specialization of `idPermSeries` at `p = q = u = v = s = t = 1` satisfies
`(1 - x) * seriesEvalAllOne idPermSeries = 1`. -/
theorem one_sub_X_mul_seriesEvalAllOne_idPermSeries :
    (1 - (PowerSeries.X : PowerSeries ℤ)) * seriesEvalAllOne idPermSeries = 1 := by
  have h := congrArg seriesEvalAllOne idPermSeries_mul_one_sub
  simp only [map_mul, map_sub, map_add, map_one, seriesEvalAllOne_C, seriesEvalAllOne_X,
    evalAllOne_varP, evalAllOne_varU, evalAllOne_varV, evalAllOne_varS,
    evalAllOne_varT, mul_one, one_mul] at h
  rwa [show 1 - (PowerSeries.X : PowerSeries ℤ) + PowerSeries.X = 1 by ring] at h

end StatGeneratingFunctions

/-! ### 3. Unit and rational equation solvers for formal power series -/

section SeriesSolvers

variable {R : Type*} [CommRing R]

/-- When `constantCoeff D = (u : R)`, solving `F = N * invOfUnit D u` is equivalent to
`D * F = N`. -/
theorem eq_mul_invOfUnit_iff {F N D : PowerSeries R} {u : Rˣ}
    (hD : PowerSeries.constantCoeff D = u) :
    F = N * PowerSeries.invOfUnit D u ↔ D * F = N := by
  constructor
  · intro h; rw [h]
    calc D * (N * PowerSeries.invOfUnit D u) = N * (D * PowerSeries.invOfUnit D u) := by ring
      _ = N := by rw [PowerSeries.mul_invOfUnit D u hD, mul_one]
  · intro h
    calc F = F * (D * PowerSeries.invOfUnit D u) := by
          rw [PowerSeries.mul_invOfUnit D u hD, mul_one]
      _ = (D * F) * PowerSeries.invOfUnit D u := by ring
      _ = N * PowerSeries.invOfUnit D u := by rw [h]

/-- Specialization of `eq_mul_invOfUnit_iff` to `constantCoeff D = -1`. -/
theorem eq_mul_invOfUnit_neg_one_iff {F N D : PowerSeries R}
    (hD : PowerSeries.constantCoeff D = -1) :
    F = N * PowerSeries.invOfUnit D (-1) ↔ D * F = N :=
  eq_mul_invOfUnit_iff (u := (-1 : Rˣ)) (by simpa using hD)

/-- Specialization of `eq_mul_invOfUnit_iff` to `constantCoeff D = 1`. -/
theorem eq_mul_invOfUnit_one_iff {F N D : PowerSeries R}
    (hD : PowerSeries.constantCoeff D = 1) :
    F = N * PowerSeries.invOfUnit D 1 ↔ D * F = N :=
  eq_mul_invOfUnit_iff (u := (1 : Rˣ)) (by simpa using hD)

/-- Left cancellation by a power series whose constant term is a unit. -/
theorem mul_left_cancel_of_constantCoeff_eq_unit {D F₁ F₂ : PowerSeries R} {u : Rˣ}
    (hD : PowerSeries.constantCoeff D = u) (h : D * F₁ = D * F₂) : F₁ = F₂ := by
  have h1 := (eq_mul_invOfUnit_iff hD).mpr (rfl : D * F₁ = D * F₁)
  have h2 := (eq_mul_invOfUnit_iff hD).mpr (rfl : D * F₂ = D * F₂)
  rw [h1, h2, h]

/-- Cross-multiplication reduction: if `D₁ * F = N₁` with `constantCoeff D₁ = u₁` and
`N₁ * D₂ = D₁ * N₂` with `constantCoeff D₂ = u₂`, then `F = N₂ * invOfUnit D₂ u₂`. -/
theorem eq_mul_invOfUnit_of_cross_mul {F N₁ D₁ N₂ D₂ : PowerSeries R} {u₁ u₂ : Rˣ}
    (hD₁ : PowerSeries.constantCoeff D₁ = u₁) (hD₂ : PowerSeries.constantCoeff D₂ = u₂)
    (hEq : D₁ * F = N₁) (hCross : N₁ * D₂ = D₁ * N₂) :
    F = N₂ * PowerSeries.invOfUnit D₂ u₂ := by
  refine (eq_mul_invOfUnit_iff hD₂).mpr (mul_left_cancel_of_constantCoeff_eq_unit hD₁ ?_)
  calc D₁ * (D₂ * F) = (D₁ * F) * D₂ := by ring
    _ = N₁ * D₂ := by rw [hEq]
    _ = D₁ * N₂ := hCross

/-- Master Section 5 rational solver: if `F = P + Q * (seriesEvalV1 F - 1)` and
`D = seriesEvalV1 Q - 1`, `N = D * P + Q * (1 - seriesEvalV1 P)` with `constantCoeff D = -1`,
then `D * F = N` and `F = N * PowerSeries.invOfUnit D (-1)`. -/
theorem solve_functional_eq_of_evalV1 {F P Q N D : StatSeries}
    (hF : F = P + Q * (seriesEvalV1 F - 1)) (hD : D = seriesEvalV1 Q - 1)
    (hN : N = D * P + Q * (1 - seriesEvalV1 P)) (hD0 : PowerSeries.constantCoeff D = -1) :
    D * F = N ∧ F = N * PowerSeries.invOfUnit D (-1) := by
  have hV1 : seriesEvalV1 F = seriesEvalV1 P + seriesEvalV1 Q * (seriesEvalV1 F - 1) := by
    have h := congrArg seriesEvalV1 hF
    simpa only [map_add, map_mul, map_sub, map_one, seriesEvalV1_seriesEvalV1] using h
  have hStep : D * (seriesEvalV1 F - 1) = 1 - seriesEvalV1 P := by
    rw [hD]
    calc
      (seriesEvalV1 Q - 1) * (seriesEvalV1 F - 1)
          = (seriesEvalV1 Q * (seriesEvalV1 F - 1) + seriesEvalV1 P) - seriesEvalV1 F
            + (1 - seriesEvalV1 P) := by ring
      _ = 1 - seriesEvalV1 P := by rw [add_comm _ (seriesEvalV1 P), ← hV1, sub_self, zero_add]
  have hMul : D * F = N := by
    calc D * F = D * (P + Q * (seriesEvalV1 F - 1)) := by nth_rw 1 [hF]
      _ = D * P + Q * (D * (seriesEvalV1 F - 1)) := by ring
      _ = D * P + Q * (1 - seriesEvalV1 P) := by rw [hStep]
      _ = N := hN.symm
  exact ⟨hMul, (eq_mul_invOfUnit_neg_one_iff hD0).mpr hMul⟩

end SeriesSolvers

end Papers.arxiv_2603_03474
