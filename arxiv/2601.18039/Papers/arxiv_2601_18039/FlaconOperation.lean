module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
public import Papers.arxiv_2601_18039.MatrixEmbed
public import Papers.arxiv_2601_18039.RationalCorrespondences
public import Papers.arxiv_2601_18039.TripleOperation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-Parametric Upper Diagonal Case (`\label{flacon}`, §10)

This module formalizes Section 10 of the paper under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) (the 12-coordinate birational coincidence and `IsGoodAffineCorr`
of the full sonnet paths live in `FlaconSonnet.lean`):

1. **Matrix & $6$-coordinate correspondence (`L2904–2973`)**: the two-parameter upper-triangular
   matrix `flaconMat a x`, `121`/`212` triple products, the correspondence `FlaconR6`, open locus
   `FlaconROpen`, $7$-parameter parametrization `flaconRParam`, `isGoodAffineCorr_flaconROpen`,
   Zariski irreducibility `isIrreducible_affineZariski_flaconROpen`, and the Lusztig and repaired
   Sergeev $(\beta)$ specializations.
2. **$12$-coordinate paths and factorizations (`L2976–3058`)**: elementary `flaconR12Open`,
   `flaconL12`, composite paths `flaconCPlusOpen` and `flaconCMinusOpen`, closed upper/lower
   formulas, `flaconUpper_eq_flaconLower`, and explicit `(upper2)`/`(lower2)` factorizations via
   rational invariants `flaconUpperP` ($P_1..P_6$) and `flaconLowerR` ($R_1..R_6$).

## Main declarations

* `Papers.arxiv_2601_18039.flaconMat`, `flaconTriple121`, `flaconTriple212`, `flaconR`,
  `flaconTriple_eq`, `flaconR_lusztig`, `flaconR_sergeevBeta_repaired`.
* `Papers.arxiv_2601_18039.FlaconR6`, `FlaconROpen`, `flaconRParam`, `flaconRParamDom`,
  `flaconROpen_eq_image_flaconRParam`, `isGoodAffineCorr_flaconROpen`,
  `isIrreducible_affineZariski_flaconROpen`.
* `Papers.arxiv_2601_18039.flaconR12Open`, `flaconL12`, `flaconL5L2`, `flaconL1L4`,
  `flaconCPlusOpen`, `flaconCMinusOpen`, `isGoodAffineCorr_flaconL12`,
  `isGoodAffineCorr_flaconR12Open`, `flaconUpper_eq_flaconLower`.
* `Papers.arxiv_2601_18039.flaconUpperP`, `flaconLowerR`, `flaconUpper_tail_eq`,
  `flaconLower_tail_eq`, `flaconUpperP_eq_flaconLowerR`.

## Source correspondence

* Section 10 (`bz-wronskians6.tex:2900-3058`).

## Formalization Notes

* Section 10 (`bz-wronskians6.tex:2970-2972`): states that `x = y = z = 1` and `c' = a + b/c`
  gives `(bc/(a + bc), ac, a + b/c, 1, 1, 1)`; in `flaconR`, `b / c'` at `c' = a + b/c` is
  `bc / (ac + b)`, and `(x', y', z') = (1, 1, 1)` requires `c' = ab / (ac + b)`
  (`flaconR_sergeevBeta_repaired`). Minor notation slips in `L2983`, `L2991`, `L3012`, `L3022`
  (`d'` vs `\bar d`, `e'_1` vs `e_1`, `c_1` vs `d_1`) are resolved in `flaconUpper_eq_flaconLower`,
  and `L3040`/`L3050` swap the 3rd and 4th prefactors (`f'/(e'^2 \bar d)` vs `f'`, and
  `f_1 d_1 / (e_1 \bar f_1)` vs `f_1 d_1`), while `P_i = R_i` holds verbatim (`flaconUpper_tail_eq`,
  `flaconLower_tail_eq`, `flaconUpperP_eq_flaconLowerR`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open AlgebraicGeometry Matrix

section FlaconSection

/-- Upper-triangular two-parameter matrix $M(a, x) = \begin{pmatrix} a^{-1} & x \\ 0 & a
\end{pmatrix}$ (`L2904`). -/
def flaconMat {K : Type*} [Field K] (a x : K) : Matrix (Fin 2) (Fin 2) K :=
  !![a⁻¹, x; 0, a]

/-- Explicit $3 \times 3$ product for decomposition `121` (`delta1`, `L2907–2926`). -/
theorem flaconTriple121 {K : Type*} [Field K] {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (x y z : K) :
    phiEmbed 3 0 (flaconMat a x) * phiEmbed 3 1 (flaconMat b y) *
        phiEmbed 3 0 (flaconMat c z) =
      !![(a * c)⁻¹, c * x / b + z / a, x * y;
         0, a * c / b, a * y;
         0, 0, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flaconMat, phiEmbed_def, Matrix.mul_apply, Fin.sum_univ_three]
  · field_simp
  · field_simp; ring
  · field_simp

/-- Explicit $3 \times 3$ product for decomposition `212` (`delta2`, `L2931–2953`). -/
theorem flaconTriple212 {K : Type*} [Field K] {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (x y z : K) :
    phiEmbed 3 1 (flaconMat a x) * phiEmbed 3 0 (flaconMat b y) *
        phiEmbed 3 1 (flaconMat c z) =
      !![b⁻¹, y / c, y * z;
         0, b / (a * c), b * z / a + c * x;
         0, 0, a * c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flaconMat, phiEmbed_def, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals field_simp

/-- The $121 \to 212$ correspondence formula `bzL1` (`L2961`). -/
def flaconR {K : Type*} [Field K] (a b c x y z c' : K) : Fin 6 → K :=
  let den := z * a⁻¹ * b + x * c
  of6 (b / c') (a * c) c'
    (z * y * b / (c' * den)) (c' / b * den) (x * y * b / (c' * den))

/-- Definitional formula for `flaconR`. -/
theorem flaconR_def {K : Type*} [Field K] (a b c x y z c' : K) :
    flaconR a b c x y z c' =
      let den := z * a⁻¹ * b + x * c
      of6 (b / c') (a * c) c'
        (z * y * b / (c' * den)) (c' / b * den) (x * y * b / (c' * den)) :=
  rfl

/-- Equality of `121` and `212` triple products at `flaconR` (`L2921–2962`). -/
theorem flaconTriple_eq {K : Type*} [Field K] {a b c c' x y z : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hden : z * a⁻¹ * b + x * c ≠ 0) :
    let out := flaconR a b c x y z c'
    phiEmbed 3 0 (flaconMat a x) * phiEmbed 3 1 (flaconMat b y) *
        phiEmbed 3 0 (flaconMat c z) =
      phiEmbed 3 1 (flaconMat (out 0) (out 3)) * phiEmbed 3 0 (flaconMat (out 1) (out 4)) *
        phiEmbed 3 1 (flaconMat (out 2) (out 5)) := by
  intro out
  have ha' : out 0 ≠ 0 := div_ne_zero hb hc'
  have hb' : out 1 ≠ 0 := mul_ne_zero ha hc
  have hc'' : out 2 ≠ 0 := hc'
  rw [flaconTriple121 ha hb hc, flaconTriple212 ha' hb' hc'']
  set den := z * a⁻¹ * b + x * c
  have hden_eq : a * c * x + b * z = a * den := by dsimp only [den]; field_simp; ring
  have hden_nz : a * c * x + b * z ≠ 0 := hden_eq.symm ▸ mul_ne_zero ha hden
  have h0 : out 0 = b / c' := rfl
  have h1 : out 1 = a * c := rfl
  have h2 : out 2 = c' := rfl
  have h3 : out 3 = z * y * b / (c' * den) := rfl
  have h4 : out 4 = c' / b * den := rfl
  have h5 : out 5 = x * y * b / (c' * den) := rfl
  rw [h0, h1, h2, h3, h4, h5]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val]
  · dsimp only [den]; field_simp; ring
  · field_simp
  · field_simp
  · rw [show den = (a * c * x + b * z) / a by rw [hden_eq]; field_simp]
    field_simp
  · field_simp

/-- Specialization `a = b = c = c' = 1` recovers the Lusztig $R$-matrix (`L2966–2969`). -/
theorem flaconR_lusztig {K : Type*} [Field K] (x y z : K) :
    flaconR 1 1 1 x y z 1 = of6 1 1 1 (z * y / (x + z)) (x + z) (x * y / (x + z)) := by
  ext i
  fin_cases i
  · change (1 : K) / 1 = 1; simp
  · change (1 : K) * 1 = 1; simp
  · rfl
  · change z * y * 1 / (1 * (z * 1⁻¹ * 1 + x * 1)) = z * y / (x + z)
    simp [add_comm]
  · change (1 : K) / 1 * (z * 1⁻¹ * 1 + x * 1) = x + z
    simp [add_comm]
  · change x * y * 1 / (1 * (z * 1⁻¹ * 1 + x * 1)) = x * y / (x + z)
    simp [add_comm]

/-- Repaired specialization (`L2970–2973`): setting `x = y = z = 1` and `c' = a b / (a c + b)`
produces `(c + b / a, a c, a b / (a c + b), 1, 1, 1)` (the paper writes `c' = a + b/c` and
`bc/(a + bc)`). -/
theorem flaconR_sergeevBeta_repaired {K : Type*} [Field K] {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hac : a * c + b ≠ 0) :
    flaconR a b c 1 1 1 (a * b / (a * c + b)) =
      of6 (c + b / a) (a * c) (a * b / (a * c + b)) 1 1 1 := by
  have h1 : (1 : K) * a⁻¹ * b + 1 * c = (a * c + b) / a := by field_simp; ring
  have hden : (1 : K) * a⁻¹ * b + 1 * c ≠ 0 := by
    rw [h1]
    exact div_ne_zero hac ha
  ext i
  fin_cases i
  · change b / (a * b / (a * c + b)) = c + b / a; field_simp
  · rfl
  · rfl
  · change 1 * 1 * b / (a * b / (a * c + b) * ((1 : K) * a⁻¹ * b + 1 * c)) = 1
    rw [h1]; field_simp
  · change a * b / (a * c + b) / b * ((1 : K) * a⁻¹ * b + 1 * c) = 1
    rw [h1]; field_simp
  · change 1 * 1 * b / (a * b / (a * c + b) * ((1 : K) * a⁻¹ * b + 1 * c)) = 1
    rw [h1]; field_simp

/-- Swap `(k, k + 1)` in both the `(a..f)` and `(x..w)` 6-tuples of `Fin 12 → K`. -/
def flaconSwap {K : Type*} (k : Fin 5) (p : Fin 12 → K) : Fin 12 → K :=
  fun i ↦
    if h : i.val < 6 then swap6 k (fun t ↦ p ⟨t.val, by omega⟩) ⟨i.val, h⟩
    else swap6 k (fun t ↦ p ⟨6 + t.val, by omega⟩) ⟨i.val - 6, by omega⟩

/-- Definitional formula for `flaconSwap`. -/
theorem flaconSwap_def {K : Type*} (k : Fin 5) (p : Fin 12 → K) :
    flaconSwap k p = fun i ↦
      if h : i.val < 6 then swap6 k (fun t ↦ p ⟨t.val, by omega⟩) ⟨i.val, h⟩
      else swap6 k (fun t ↦ p ⟨6 + t.val, by omega⟩) ⟨i.val - 6, by omega⟩ :=
  rfl

/-- Apply `flaconR` with parameter `param` at offset `i : Fin 4` in `Fin 12 → K`. -/
def flaconStep {K : Type*} [Field K] (i : Fin 4) (p : Fin 12 → K) (param : K) :
    Fin 12 → K :=
  let out := flaconR (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩)
    (p ⟨i.val + 2, by omega⟩) (p ⟨6 + i.val, by omega⟩) (p ⟨7 + i.val, by omega⟩)
    (p ⟨8 + i.val, by omega⟩) param
  fun m ↦
    if m.val = i.val then out 0
    else if m.val = i.val + 1 then out 1
    else if m.val = i.val + 2 then out 2
    else if m.val = 6 + i.val then out 3
    else if m.val = 7 + i.val then out 4
    else if m.val = 8 + i.val then out 5
    else p m

/-- Upper path $L(3) R(1) R(3) L(5) L(2) R(3) R(1)$ in $\mathbb{A}^{12}$ (`§10`, `L2981–3042`). -/
def flaconUpper {K : Type*} [Field K] (p : Fin 12 → K) (cp ep fp db : K) : Fin 12 → K :=
  let s1 := flaconStep 0 p cp
  let s2 := flaconStep 2 s1 ep
  let s3 := flaconSwap 4 (flaconSwap 1 s2)
  let s4 := flaconStep 2 s3 fp
  let s5 := flaconStep 0 s4 db
  flaconSwap 2 s5

/-- Definitional formula for `flaconUpper`. -/
theorem flaconUpper_def {K : Type*} [Field K] (p : Fin 12 → K) (cp ep fp db : K) :
    flaconUpper p cp ep fp db =
      flaconSwap 2 (flaconStep 0 (flaconStep 2 (flaconSwap 4 (flaconSwap 1
        (flaconStep 2 (flaconStep 0 p cp) ep))) fp) db) :=
  rfl

/-- Lower path $R(4) R(2) L(1) L(4) R(2) R(4) L(3)$ in $\mathbb{A}^{12}$ (`§10`, `L2989–3052`). -/
def flaconLower {K : Type*} [Field K] (p : Fin 12 → K) (f1 e1 d1 fb1 : K) : Fin 12 → K :=
  let s1 := flaconSwap 2 p
  let s2 := flaconStep 3 s1 f1
  let s3 := flaconStep 1 s2 e1
  let s4 := flaconSwap 0 (flaconSwap 3 s3)
  let s5 := flaconStep 1 s4 d1
  flaconStep 3 s5 fb1

/-- Definitional formula for `flaconLower`. -/
theorem flaconLower_def {K : Type*} [Field K] (p : Fin 12 → K) (f1 e1 d1 fb1 : K) :
    flaconLower p f1 e1 d1 fb1 =
      flaconStep 3 (flaconStep 1 (flaconSwap 0 (flaconSwap 3
        (flaconStep 1 (flaconStep 3 (flaconSwap 2 p) f1) e1))) d1) fb1 :=
  rfl

/-- Construct a vector in `Fin 12 → α` from twelve scalar coordinates. -/
def flaconOf12 {α : Type*}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) : Fin 12 → α :=
  fun i ↦ match i.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5
    | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | 10 => x10 | _ => x11

/-- Definitional formula for `flaconOf12`. -/
theorem flaconOf12_def {α : Type*}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    flaconOf12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 =
      fun i ↦ match i.val with
        | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5
        | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | 10 => x10 | _ => x11 :=
  rfl

private abbrev of12 := @flaconOf12

@[simp] private theorem of12_0 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 0 = x0 := rfl
@[simp] private theorem of12_1 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 1 = x1 := rfl
@[simp] private theorem of12_2 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 2 = x2 := rfl
@[simp] private theorem of12_3 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 3 = x3 := rfl
@[simp] private theorem of12_4 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 4 = x4 := rfl
@[simp] private theorem of12_5 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 5 = x5 := rfl
@[simp] private theorem of12_6 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 6 = x6 := rfl
@[simp] private theorem of12_7 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 7 = x7 := rfl
@[simp] private theorem of12_8 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 8 = x8 := rfl
@[simp] private theorem of12_9 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 9 = x9 := rfl
@[simp] private theorem of12_10 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 10 = x10 := rfl
@[simp] private theorem of12_11 {α : Type*} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : α) :
    of12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 11 = x11 := rfl

private lemma flaconStep0_eq {K : Type*} [Field K] (p : Fin 12 → K) (param : K) :
    flaconStep 0 p param =
      let d := p 8 * (p 0)⁻¹ * p 1 + p 6 * p 2
      of12 (p 1 / param) (p 0 * p 2) param
        (p 3) (p 4) (p 5)
        (p 8 * p 7 * p 1 / (param * d)) (param / p 1 * d) (p 6 * p 7 * p 1 / (param * d))
        (p 9) (p 10) (p 11) := by
  ext i; fin_cases i <;> rfl

private lemma flaconStep1_eq {K : Type*} [Field K] (p : Fin 12 → K) (param : K) :
    flaconStep 1 p param =
      let d := p 9 * (p 1)⁻¹ * p 2 + p 7 * p 3
      of12 (p 0) (p 2 / param) (p 1 * p 3) param (p 4) (p 5)
        (p 6)
        (p 9 * p 8 * p 2 / (param * d)) (param / p 2 * d) (p 7 * p 8 * p 2 / (param * d))
        (p 10) (p 11) := by
  ext i; fin_cases i <;> rfl

private lemma flaconStep2_eq {K : Type*} [Field K] (p : Fin 12 → K) (param : K) :
    flaconStep 2 p param =
      let d := p 10 * (p 2)⁻¹ * p 3 + p 8 * p 4
      of12 (p 0) (p 1) (p 3 / param) (p 2 * p 4) param (p 5)
        (p 6) (p 7)
        (p 10 * p 9 * p 3 / (param * d)) (param / p 3 * d) (p 8 * p 9 * p 3 / (param * d))
        (p 11) := by
  ext i; fin_cases i <;> rfl

private lemma flaconStep3_eq {K : Type*} [Field K] (p : Fin 12 → K) (param : K) :
    flaconStep 3 p param =
      let d := p 11 * (p 3)⁻¹ * p 4 + p 9 * p 5
      of12 (p 0) (p 1) (p 2) (p 4 / param) (p 3 * p 5) param
        (p 6) (p 7) (p 8)
        (p 11 * p 10 * p 4 / (param * d)) (param / p 4 * d) (p 9 * p 10 * p 4 / (param * d)) := by
  ext i; fin_cases i <;> rfl

private lemma flaconSwap14_eq {K : Type*} (p : Fin 12 → K) :
    flaconSwap 4 (flaconSwap 1 p) =
      of12 (p 0) (p 2) (p 1) (p 3) (p 5) (p 4)
        (p 6) (p 8) (p 7) (p 9) (p 11) (p 10) := by
  ext i; fin_cases i <;> rfl

private lemma flaconSwap03_eq {K : Type*} (p : Fin 12 → K) :
    flaconSwap 0 (flaconSwap 3 p) =
      of12 (p 1) (p 0) (p 2) (p 4) (p 3) (p 5)
        (p 7) (p 6) (p 8) (p 10) (p 9) (p 11) := by
  ext i; fin_cases i <;> rfl

private lemma flaconSwap2_eq {K : Type*} (p : Fin 12 → K) :
    flaconSwap 2 p =
      of12 (p 0) (p 1) (p 3) (p 2) (p 4) (p 5)
        (p 6) (p 7) (p 9) (p 8) (p 10) (p 11) := by
  ext i; fin_cases i <;> rfl

private lemma flaconUpper_eq_closed {K : Type*} [Field K] {p : Fin 12 → K}
    {cp ep fp db : K}
    (ha : p 0 ≠ 0) (hb : p 1 ≠ 0) (hc : p 2 ≠ 0)
    (hd : p 3 ≠ 0) (he : p 4 ≠ 0)
    (hcp : cp ≠ 0) (hep : ep ≠ 0) (hfp : fp ≠ 0) (hdb : db ≠ 0)
    (hU1 : p 0 * p 2 * p 6 + p 1 * p 8 ≠ 0)
    (hden1 : p 1 * p 11 * p 4 * p 7 + p 1 * p 2 * p 5 * p 7 * p 8 +
      p 2 * p 3 * p 10 * p 11 ≠ 0)
    (hden2 : p 0 * p 2 ^ 2 * p 5 * p 6 + p 1 * p 11 * p 4 + p 1 * p 2 * p 5 * p 8 ≠ 0)
    (hden3 : p 0 * p 1 * p 4 * p 6 * p 7 + p 0 * p 2 * p 3 * p 10 * p 6 +
      p 1 * p 3 * p 10 * p 8 ≠ 0) :
    let D1 := p 1 * p 11 * p 4 * p 7 + p 1 * p 2 * p 5 * p 7 * p 8 + p 2 * p 3 * p 10 * p 11
    let D2 := p 0 * p 2 ^ 2 * p 5 * p 6 + p 1 * p 11 * p 4 + p 1 * p 2 * p 5 * p 8
    let D3 := p 0 * p 1 * p 4 * p 6 * p 7 + p 0 * p 2 * p 3 * p 10 * p 6 + p 1 * p 3 * p 10 * p 8
    flaconUpper p cp ep fp db =
      of12 (p 3 / (db * ep)) (p 1 * p 4 / fp) (p 0 * p 2 * p 5) db fp ep
        (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (db * ep * D1))
        (db * ep * p 0 * p 4 * D1 / (fp * p 3 * D2))
        (fp * D2 / (p 0 * p 1 * p 2 * p 4))
        (fp * p 1 * p 10 * p 3 ^ 2 * p 7 * p 8 * p 9 * D2 / (db * ep ^ 2 * p 4 * D1 * D3))
        (ep * p 2 * p 4 * D3 / (fp * p 3 * D2))
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (ep * D3)) := by
  intro D1 D2 D3
  let d1 := p 0 * p 2 * p 6 + p 1 * p 8
  have hd1_ne : d1 ≠ 0 := hU1
  have hD1_ne : D1 ≠ 0 := hden1
  have hD2_ne : D2 ≠ 0 := hden2
  have hD3_ne : D3 ≠ 0 := hden3
  have hd_s0 : p 8 * (p 0)⁻¹ * p 1 + p 6 * p 2 = d1 / p 0 := by
    calc
      p 8 * (p 0)⁻¹ * p 1 + p 6 * p 2 = (p 0 * p 2 * p 6 + p 1 * p 8) / p 0 := by
        field_simp; ring
      _ = d1 / p 0 := rfl
  have hU1' : p 8 * (p 0)⁻¹ * p 1 + p 6 * p 2 ≠ 0 := by
    rw [hd_s0]; exact div_ne_zero hd1_ne ha
  have hs1 : flaconStep 0 p cp =
      of12 (p 1 / cp) (p 0 * p 2) cp (p 3) (p 4) (p 5)
        (p 0 * p 1 * p 7 * p 8 / (cp * d1)) (cp * d1 / (p 0 * p 1))
        (p 0 * p 1 * p 6 * p 7 / (cp * d1)) (p 9) (p 10) (p 11) := by
    rw [flaconStep0_eq]
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      (rw [hd_s0]; field_simp)
  have hd2_eq :
      p 10 * cp⁻¹ * p 3 + p 0 * p 1 * p 6 * p 7 / (cp * d1) * p 4 =
        D3 / (cp * d1) := by
    calc
      p 10 * cp⁻¹ * p 3 + p 0 * p 1 * p 6 * p 7 / (cp * d1) * p 4 =
          (p 10 * p 3 * d1 + p 0 * p 1 * p 6 * p 7 * p 4) / (cp * d1) := by field_simp
      _ = D3 / (cp * d1) := by congr 1; dsimp only [D3, d1]; ring
  have hs2 : flaconStep 2 (flaconStep 0 p cp) ep =
      of12 (p 1 / cp) (p 0 * p 2) (p 3 / ep) (cp * p 4) ep (p 5)
        (p 0 * p 1 * p 7 * p 8 / (cp * d1)) (cp * d1 / (p 0 * p 1))
        (cp * d1 * p 3 * p 9 * p 10 / (ep * D3)) (ep * D3 / (cp * p 3 * d1))
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (ep * D3)) (p 11) := by
    rw [hs1, flaconStep2_eq]
    have hd2' : p 10 * cp⁻¹ * p 3 + p 0 * p 1 * p 6 * p 7 / (cp * d1) * p 4 ≠ 0 := by
      rw [hd2_eq]; exact div_ne_zero hD3_ne (mul_ne_zero hcp hd1_ne)
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      (rw [hd2_eq]; field_simp)
  have hs3 : flaconSwap 4 (flaconSwap 1 (flaconStep 2 (flaconStep 0 p cp) ep)) =
      of12 (p 1 / cp) (p 3 / ep) (p 0 * p 2) (cp * p 4) (p 5) ep
        (p 0 * p 1 * p 7 * p 8 / (cp * d1)) (cp * d1 * p 3 * p 9 * p 10 / (ep * D3))
        (cp * d1 / (p 0 * p 1)) (ep * D3 / (cp * p 3 * d1)) (p 11)
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (ep * D3)) := by
    rw [flaconSwap14_eq, hs2]
    ext i; fin_cases i <;> rfl
  have hd3_eq :
      p 11 * (p 0 * p 2)⁻¹ * (cp * p 4) + cp * d1 / (p 0 * p 1) * p 5 =
        cp * D2 / (p 0 * p 1 * p 2) := by
    calc
      p 11 * (p 0 * p 2)⁻¹ * (cp * p 4) + cp * d1 / (p 0 * p 1) * p 5 =
          cp * (p 11 * p 1 * p 4 + p 2 * p 5 * d1) / (p 0 * p 1 * p 2) := by field_simp
      _ = cp * D2 / (p 0 * p 1 * p 2) := by congr 2; dsimp only [D2, d1]; ring
  have hs4 : flaconStep 2 (flaconSwap 4 (flaconSwap 1 (flaconStep 2 (flaconStep 0 p cp) ep))) fp =
      of12 (p 1 / cp) (p 3 / ep) (cp * p 4 / fp) (p 0 * p 2 * p 5) fp ep
        (p 0 * p 1 * p 7 * p 8 / (cp * d1)) (cp * d1 * p 3 * p 9 * p 10 / (ep * D3))
        (ep * p 0 * p 1 * p 11 * p 2 * p 4 * D3 / (cp * fp * p 3 * d1 * D2))
        (fp * D2 / (p 0 * p 1 * p 2 * p 4))
        (ep * p 2 * p 4 * D3 / (fp * p 3 * D2))
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (ep * D3)) := by
    rw [hs3, flaconStep2_eq]
    have hd3' : p 11 * (p 0 * p 2)⁻¹ * (cp * p 4) + cp * d1 / (p 0 * p 1) * p 5 ≠ 0 := by
      rw [hd3_eq]
      exact div_ne_zero (mul_ne_zero hcp hD2_ne) (mul_ne_zero (mul_ne_zero ha hb) hc)
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      (rw [hd3_eq]; field_simp)
  have hd4_eq :
      ep * p 0 * p 1 * p 11 * p 2 * p 4 * D3 / (cp * fp * p 3 * d1 * D2) * (p 1 / cp)⁻¹ *
          (p 3 / ep) +
        p 0 * p 1 * p 7 * p 8 / (cp * d1) * (cp * p 4 / fp) =
        p 0 * p 4 * D1 / (fp * D2) := by
    have hpoly : p 11 * p 2 * D3 + p 1 * p 7 * p 8 * D2 = d1 * D1 := by
      dsimp only [D3, D2, d1, D1]; ring
    calc
      ep * p 0 * p 1 * p 11 * p 2 * p 4 * D3 / (cp * fp * p 3 * d1 * D2) * (p 1 / cp)⁻¹ *
            (p 3 / ep) +
          p 0 * p 1 * p 7 * p 8 / (cp * d1) * (cp * p 4 / fp) =
          p 0 * p 4 * (p 11 * p 2 * D3 + p 1 * p 7 * p 8 * D2) / (fp * d1 * D2) := by
        field_simp
      _ = p 0 * p 4 * (d1 * D1) / (fp * d1 * D2) := by rw [hpoly]
      _ = p 0 * p 4 * D1 / (fp * D2) := by field_simp
  have hs5 :
      flaconStep 0
          (flaconStep 2 (flaconSwap 4 (flaconSwap 1 (flaconStep 2 (flaconStep 0 p cp) ep))) fp)
          db =
        of12 (p 3 / (db * ep)) (p 1 * p 4 / fp) db (p 0 * p 2 * p 5) fp ep
          (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (db * ep * D1))
          (db * ep * p 0 * p 4 * D1 / (fp * p 3 * D2))
          (fp * p 1 * p 10 * p 3 ^ 2 * p 7 * p 8 * p 9 * D2 / (db * ep ^ 2 * p 4 * D1 * D3))
          (fp * D2 / (p 0 * p 1 * p 2 * p 4))
          (ep * p 2 * p 4 * D3 / (fp * p 3 * D2))
          (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (ep * D3)) := by
    rw [hs4, flaconStep0_eq]
    have hd4' :
        ep * p 0 * p 1 * p 11 * p 2 * p 4 * D3 / (cp * fp * p 3 * d1 * D2) * (p 1 / cp)⁻¹ *
            (p 3 / ep) +
          p 0 * p 1 * p 7 * p 8 / (cp * d1) * (cp * p 4 / fp) ≠ 0 := by
      rw [hd4_eq]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero ha he) hD1_ne) (mul_ne_zero hfp hD2_ne)
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      first | (rw [hd4_eq]; field_simp) | field_simp
  rw [flaconUpper, hs5, flaconSwap2_eq]
  ext i
  fin_cases i <;> rfl

private lemma flaconLower_eq_closed {K : Type*} [Field K] {p : Fin 12 → K}
    {f1 e1 d1 fb1 : K}
    (ha : p 0 ≠ 0) (hb : p 1 ≠ 0) (hc : p 2 ≠ 0)
    (hd : p 3 ≠ 0) (he : p 4 ≠ 0)
    (hf1 : f1 ≠ 0) (he1 : e1 ≠ 0) (hd1 : d1 ≠ 0) (hfb1 : fb1 ≠ 0)
    (hL2 : p 2 * p 5 * p 8 + p 4 * p 11 ≠ 0)
    (hden1 : p 1 * p 11 * p 4 * p 7 + p 1 * p 2 * p 5 * p 7 * p 8 +
      p 2 * p 3 * p 10 * p 11 ≠ 0)
    (hden2 : p 0 * p 2 ^ 2 * p 5 * p 6 + p 1 * p 11 * p 4 + p 1 * p 2 * p 5 * p 8 ≠ 0)
    (hden3 : p 0 * p 1 * p 4 * p 6 * p 7 + p 0 * p 2 * p 3 * p 10 * p 6 +
      p 1 * p 3 * p 10 * p 8 ≠ 0) :
    let D1 := p 1 * p 11 * p 4 * p 7 + p 1 * p 2 * p 5 * p 7 * p 8 + p 2 * p 3 * p 10 * p 11
    let D2 := p 0 * p 2 ^ 2 * p 5 * p 6 + p 1 * p 11 * p 4 + p 1 * p 2 * p 5 * p 8
    let D3 := p 0 * p 1 * p 4 * p 6 * p 7 + p 0 * p 2 * p 3 * p 10 * p 6 + p 1 * p 3 * p 10 * p 8
    flaconLower p f1 e1 d1 fb1 =
      of12 (p 3 / e1) (p 1 * p 4 / (d1 * f1)) (p 0 * p 2 * p 5) (e1 / fb1) (d1 * f1) fb1
        (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (e1 * D1))
        (e1 * p 0 * p 4 * D1 / (d1 * f1 * p 3 * D2))
        (d1 * f1 * D2 / (p 0 * p 1 * p 2 * p 4))
        (d1 * f1 * p 1 * p 10 * p 3 ^ 2 * p 7 * p 8 * p 9 * D2 / (e1 * fb1 * p 4 * D1 * D3))
        (fb1 * p 2 * p 4 * D3 / (d1 * f1 * p 3 * D2))
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (fb1 * D3)) := by
  intro D1 D2 D3
  let l2 := p 11 * p 4 + p 2 * p 5 * p 8
  have hl2_ne : l2 ≠ 0 := by dsimp only [l2]; convert hL2 using 1; ring
  have hD1_ne : D1 ≠ 0 := hden1
  have hD2_ne : D2 ≠ 0 := hden2
  have hD3_ne : D3 ≠ 0 := hden3
  have hl2_eq : p 11 * (p 2)⁻¹ * p 4 + p 8 * p 5 = l2 / p 2 := by
    calc
      p 11 * (p 2)⁻¹ * p 4 + p 8 * p 5 = (p 11 * p 4 + p 2 * p 5 * p 8) / p 2 := by field_simp
      _ = l2 / p 2 := rfl
  have hl2' : p 11 * (p 2)⁻¹ * p 4 + p 8 * p 5 ≠ 0 := by
    rw [hl2_eq]; exact div_ne_zero hl2_ne hc
  have hs2 : flaconStep 3 (flaconSwap 2 p) f1 =
      of12 (p 0) (p 1) (p 3) (p 4 / f1) (p 2 * p 5) f1
        (p 6) (p 7) (p 9)
        (p 10 * p 11 * p 2 * p 4 / (f1 * l2)) (f1 * l2 / (p 2 * p 4))
        (p 10 * p 2 * p 4 * p 8 / (f1 * l2)) := by
    rw [flaconSwap2_eq, flaconStep3_eq]
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      (rw [hl2_eq]; field_simp)
  have hd_l3 :
      p 10 * p 11 * p 2 * p 4 / (f1 * l2) * (p 1)⁻¹ * p 3 + p 7 * (p 4 / f1) =
        p 4 * D1 / (f1 * p 1 * l2) := by
    calc
      p 10 * p 11 * p 2 * p 4 / (f1 * l2) * (p 1)⁻¹ * p 3 + p 7 * (p 4 / f1) =
          p 4 * (p 10 * p 11 * p 2 * p 3 + p 1 * p 7 * l2) / (f1 * p 1 * l2) := by field_simp
      _ = p 4 * D1 / (f1 * p 1 * l2) := by congr 2; dsimp only [D1, l2]; ring
  have hs3 : flaconStep 1 (flaconStep 3 (flaconSwap 2 p) f1) e1 =
      of12 (p 0) (p 3 / e1) (p 1 * p 4 / f1) e1 (p 2 * p 5) f1
        (p 6)
        (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (e1 * D1))
        (e1 * p 4 * D1 / (f1 * p 1 * p 3 * l2))
        (f1 * p 1 * p 3 * p 7 * p 9 * l2 / (e1 * p 4 * D1))
        (f1 * l2 / (p 2 * p 4))
        (p 10 * p 2 * p 4 * p 8 / (f1 * l2)) := by
    rw [hs2, flaconStep1_eq]
    have hl3' :
        p 10 * p 11 * p 2 * p 4 / (f1 * l2) * (p 1)⁻¹ * p 3 + p 7 * (p 4 / f1) ≠ 0 := by
      rw [hd_l3]
      exact div_ne_zero (mul_ne_zero he hD1_ne) (mul_ne_zero (mul_ne_zero hf1 hb) hl2_ne)
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      first | (rw [hd_l3]; field_simp) | field_simp
  have hs4 : flaconSwap 0 (flaconSwap 3 (flaconStep 1 (flaconStep 3 (flaconSwap 2 p) f1) e1)) =
      of12 (p 3 / e1) (p 0) (p 1 * p 4 / f1) (p 2 * p 5) e1 f1
        (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (e1 * D1))
        (p 6)
        (e1 * p 4 * D1 / (f1 * p 1 * p 3 * l2))
        (f1 * l2 / (p 2 * p 4))
        (f1 * p 1 * p 3 * p 7 * p 9 * l2 / (e1 * p 4 * D1))
        (p 10 * p 2 * p 4 * p 8 / (f1 * l2)) := by
    rw [flaconSwap03_eq, hs3]
    ext i; fin_cases i <;> rfl
  have hd_l5 :
      f1 * l2 / (p 2 * p 4) * (p 0)⁻¹ * (p 1 * p 4 / f1) + p 6 * (p 2 * p 5) =
        D2 / (p 0 * p 2) := by
    calc
      f1 * l2 / (p 2 * p 4) * (p 0)⁻¹ * (p 1 * p 4 / f1) + p 6 * (p 2 * p 5) =
          (p 1 * l2 + p 0 * p 2 ^ 2 * p 5 * p 6) / (p 0 * p 2) := by field_simp
      _ = D2 / (p 0 * p 2) := by congr 1; dsimp only [D2, l2]; ring
  have hs5 :
      flaconStep 1
          (flaconSwap 0 (flaconSwap 3 (flaconStep 1 (flaconStep 3 (flaconSwap 2 p) f1) e1)))
          d1 =
        of12 (p 3 / e1) (p 1 * p 4 / (d1 * f1)) (p 0 * p 2 * p 5) d1 e1 f1
          (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (e1 * D1))
          (e1 * p 0 * p 4 * D1 / (d1 * f1 * p 3 * D2))
          (d1 * f1 * D2 / (p 0 * p 1 * p 2 * p 4))
          (e1 * p 0 * p 2 * p 4 ^ 2 * p 6 * D1 / (d1 * f1 ^ 2 * p 3 * l2 * D2))
          (f1 * p 1 * p 3 * p 7 * p 9 * l2 / (e1 * p 4 * D1))
          (p 10 * p 2 * p 4 * p 8 / (f1 * l2)) := by
    rw [hs4, flaconStep1_eq]
    have hl5' : f1 * l2 / (p 2 * p 4) * (p 0)⁻¹ * (p 1 * p 4 / f1) + p 6 * (p 2 * p 5) ≠ 0 := by
      rw [hd_l5]; exact div_ne_zero hD2_ne (mul_ne_zero ha hc)
    ext i
    fin_cases i <;>
      simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
        of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
      first | (rw [hd_l5]; field_simp) | field_simp
  have hd_l6 :
      p 10 * p 2 * p 4 * p 8 / (f1 * l2) * d1⁻¹ * e1 +
          e1 * p 0 * p 2 * p 4 ^ 2 * p 6 * D1 / (d1 * f1 ^ 2 * p 3 * l2 * D2) * f1 =
        e1 * p 2 * p 4 * D3 / (d1 * f1 * p 3 * D2) := by
    have hpoly : p 10 * p 3 * p 8 * D2 + p 0 * p 4 * p 6 * D1 = l2 * D3 := by
      dsimp only [D2, D1, l2, D3]; ring
    calc
      p 10 * p 2 * p 4 * p 8 / (f1 * l2) * d1⁻¹ * e1 +
            e1 * p 0 * p 2 * p 4 ^ 2 * p 6 * D1 / (d1 * f1 ^ 2 * p 3 * l2 * D2) * f1 =
          e1 * p 2 * p 4 * (p 10 * p 3 * p 8 * D2 + p 0 * p 4 * p 6 * D1) /
            (d1 * f1 * p 3 * l2 * D2) := by
        field_simp
      _ = e1 * p 2 * p 4 * (l2 * D3) / (d1 * f1 * p 3 * l2 * D2) := by rw [hpoly]
      _ = e1 * p 2 * p 4 * D3 / (d1 * f1 * p 3 * D2) := by field_simp
  rw [flaconLower, hs5, flaconStep3_eq]
  have hl6' :
      p 10 * p 2 * p 4 * p 8 / (f1 * l2) * d1⁻¹ * e1 +
          e1 * p 0 * p 2 * p 4 ^ 2 * p 6 * D1 / (d1 * f1 ^ 2 * p 3 * l2 * D2) * f1 ≠ 0 := by
    rw [hd_l6]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero he1 hc) he) hD3_ne)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hf1) hd) hD2_ne)
  ext i
  fin_cases i <;>
    simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
      of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
    (rw [hd_l6]; field_simp)

/-- **Theorem (§10, `L2998–3058`)**: Under the matching equations `fp = d1 * f1`, `ep = fb1`,
`db = e1 / fb1` (`uppersep1`, with `cp` and `f1` remaining completely free parameters), ALL $12$
coordinates of `flaconUpper` and `flaconLower` agree ($P_i = R_i$, $1 \le i \le 6$), on the
nonvanishing locus of all step denominators. -/
theorem flaconUpper_eq_flaconLower {K : Type*} [Field K] {p : Fin 12 → K}
    {cp ep fp db f1 e1 d1 fb1 : K}
    (ha : p 0 ≠ 0) (hb : p 1 ≠ 0) (hc : p 2 ≠ 0)
    (hd : p 3 ≠ 0) (he : p 4 ≠ 0)
    (hcp : cp ≠ 0) (hep : ep ≠ 0) (hfp : fp ≠ 0) (hdb : db ≠ 0)
    (hf1 : f1 ≠ 0) (he1 : e1 ≠ 0) (hd1 : d1 ≠ 0) (hfb1 : fb1 ≠ 0)
    (hU1 : p 0 * p 2 * p 6 + p 1 * p 8 ≠ 0)
    (hL2 : p 2 * p 5 * p 8 + p 4 * p 11 ≠ 0)
    (hden1 : p 1 * p 11 * p 4 * p 7 + p 1 * p 2 * p 5 * p 7 * p 8 +
      p 2 * p 3 * p 10 * p 11 ≠ 0)
    (hden2 : p 0 * p 2 ^ 2 * p 5 * p 6 + p 1 * p 11 * p 4 + p 1 * p 2 * p 5 * p 8 ≠ 0)
    (hden3 : p 0 * p 1 * p 4 * p 6 * p 7 + p 0 * p 2 * p 3 * p 10 * p 6 +
      p 1 * p 3 * p 10 * p 8 ≠ 0)
    (h_fp : fp = d1 * f1) (h_ep : ep = fb1) (h_db : db = e1 / fb1) :
    flaconUpper p cp ep fp db = flaconLower p f1 e1 d1 fb1 := by
  rw [flaconUpper_eq_closed ha hb hc hd he hcp hep hfp hdb hU1 hden1 hden2 hden3,
    flaconLower_eq_closed ha hb hc hd he hf1 he1 hd1 hfb1 hL2 hden1 hden2 hden3]
  subst h_fp h_ep h_db
  ext i
  fin_cases i <;>
    simp only [of12_0, of12_1, of12_2, of12_3, of12_4, of12_5, of12_6, of12_7, of12_8,
      of12_9, of12_10, of12_11, Fin.isValue, Fin.reduceFinMk] <;>
    field_simp

/-- The $6$-coordinate flacon correspondence in $\mathbb{A}^6 \times \mathbb{A}^6$ defined by the
matrix product equality `121 = 212` (`L2907–2962`). -/
def FlaconR6 (K : Type*) [Field K] : Set ((Fin 6 → K) × (Fin 6 → K)) :=
  {p | (∀ i : Fin 3, p.1 ⟨i.val, by omega⟩ ≠ 0) ∧
    (∀ i : Fin 3, p.2 ⟨i.val, by omega⟩ ≠ 0) ∧
    phiEmbed 3 0 (flaconMat (p.1 0) (p.1 3)) *
        phiEmbed 3 1 (flaconMat (p.1 1) (p.1 4)) *
        phiEmbed 3 0 (flaconMat (p.1 2) (p.1 5)) =
      phiEmbed 3 1 (flaconMat (p.2 0) (p.2 3)) *
        phiEmbed 3 0 (flaconMat (p.2 1) (p.2 4)) *
        phiEmbed 3 1 (flaconMat (p.2 2) (p.2 5))}

/-- Generic nonzero open locus of `FlaconR6 K` (`L2961`). -/
def FlaconROpen (K : Type*) [Field K] : Set ((Fin 6 → K) × (Fin 6 → K)) :=
  {p ∈ FlaconR6 K | (∀ i, p.1 i ≠ 0) ∧ (∀ i, p.2 i ≠ 0)}

/-- Explicit characterization of `FlaconROpen K` via `flaconR` (`L2961`). -/
theorem mem_flaconROpen_iff {K : Type*} [Field K] {x y : Fin 6 → K} :
    (x, y) ∈ FlaconROpen K ↔
      (∀ i, x i ≠ 0) ∧ y 2 ≠ 0 ∧
      x 5 * (x 0)⁻¹ * x 1 + x 3 * x 2 ≠ 0 ∧
      y = flaconR (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (y 2) := by
  constructor
  · rintro ⟨⟨_, _, hmat⟩, hx, hy⟩
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
    have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy4 := hy 4
    rw [flaconTriple121 hx0 hx1 hx2, flaconTriple212 hy0 hy1 hy2] at hmat
    have h00 : (x 0 * x 2)⁻¹ = (y 1)⁻¹ := by
      simpa using congrFun (congrFun hmat 0) 0
    have hy1_eq : y 1 = x 0 * x 2 := inv_inj.mp h00.symm
    have h22 : x 1 = y 0 * y 2 := by
      simpa using congrFun (congrFun hmat 2) 2
    have hy0_eq : y 0 = x 1 / y 2 := (eq_div_iff hy2).mpr h22.symm
    have h01 : x 2 * x 3 / x 1 + x 5 / x 0 = y 4 / y 2 := by
      simpa using congrFun (congrFun hmat 0) 1
    have hden_eq : x 5 * (x 0)⁻¹ * x 1 + x 3 * x 2 = x 1 * y 4 / y 2 := by
      calc x 5 * (x 0)⁻¹ * x 1 + x 3 * x 2 = x 1 * (x 2 * x 3 / x 1 + x 5 / x 0) := by
            field_simp; ring
        _ = x 1 * (y 4 / y 2) := by rw [h01]
        _ = x 1 * y 4 / y 2 := by ring
    have hden : x 5 * (x 0)⁻¹ * x 1 + x 3 * x 2 ≠ 0 := by
      rw [hden_eq]; exact div_ne_zero (mul_ne_zero hx1 hy4) hy2
    have hy4_eq : y 4 = y 2 / x 1 * (x 5 * (x 0)⁻¹ * x 1 + x 3 * x 2) := by
      rw [hden_eq]; field_simp
    have h02 : x 3 * x 4 = y 4 * y 5 := by
      simpa using congrFun (congrFun hmat 0) 2
    have hy5_eq : y 5 = x 3 * x 4 * x 1 / (y 2 * (x 5 * (x 0)⁻¹ * x 1 + x 3 * x 2)) := by
      rw [eq_div_iff (mul_ne_zero hy2 hden), hden_eq]
      calc y 5 * (y 2 * (x 1 * y 4 / y 2)) = y 4 * y 5 * x 1 := by field_simp
        _ = x 3 * x 4 * x 1 := by rw [h02]
    have h12 : x 0 * x 4 = y 1 * y 5 / y 0 + y 2 * y 3 := by
      simpa using congrFun (congrFun hmat 1) 2
    have hpoly : x 1 * x 5 + x 0 * x 2 * x 3 ≠ 0 := by
      rw [show x 1 * x 5 + x 0 * x 2 * x 3 = x 0 * (x 5 * (x 0)⁻¹ * x 1 + x 3 * x 2) by
        field_simp]
      exact mul_ne_zero hx0 hden
    have hy3_eq : y 3 = x 5 * x 4 * x 1 / (y 2 * (x 5 * (x 0)⁻¹ * x 1 + x 3 * x 2)) := by
      rw [hy0_eq, hy1_eq, hy5_eq] at h12
      apply eq_div_of_mul_eq (mul_ne_zero hy2 hden)
      field_simp at h12 ⊢
      linear_combination -h12
    refine ⟨hx, hy2, hden, ?_⟩
    ext i
    fin_cases i <;>
      simp only [flaconR_def, of6_0, of6_1, of6_2, of6_3, of6_4, of6_5,
        Fin.isValue, Fin.reduceFinMk]
    · exact hy0_eq
    · exact hy1_eq
    · exact hy3_eq
    · exact hy4_eq
    · exact hy5_eq
  · rintro ⟨hx, hy2, hden, hy_eq⟩
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
    have hx3 := hx 3; have hx4 := hx 4; have hx5 := hx 5
    have hy_nz' : ∀ i, flaconR (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (y 2) i ≠ 0 := by
      intro i
      fin_cases i <;>
        simp only [flaconR_def, of6_0, of6_1, of6_2, of6_3, of6_4, of6_5,
          Fin.isValue, Fin.reduceFinMk]
      · exact div_ne_zero hx1 hy2
      · exact mul_ne_zero hx0 hx2
      · exact hy2
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx5 hx4) hx1) (mul_ne_zero hy2 hden)
      · exact mul_ne_zero (div_ne_zero hy2 hx1) hden
      · exact div_ne_zero (mul_ne_zero (mul_ne_zero hx3 hx4) hx1) (mul_ne_zero hy2 hden)
    have hy_nz : ∀ i, y i ≠ 0 := fun i ↦ hy_eq ▸ hy_nz' i
    refine ⟨⟨fun i ↦ hx _, fun i ↦ hy_nz _, ?_⟩, hx, hy_nz⟩
    rw [hy_eq]
    exact flaconTriple_eq hx0 hx1 hx2 hy2 hden

/-- $7$-parameter rational parametrization of `FlaconROpen K` (`L2961`). -/
def flaconRParam {K : Type*} [Field K] (u : Fin 7 → K) : (Fin 6 → K) × (Fin 6 → K) :=
  (fun i ↦ u ⟨i.val, by omega⟩, flaconR (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6))

/-- Polynomial open domain for `flaconRParam`. -/
def flaconRParamDom (K : Type*) [Field K] : Set (Fin 7 → K) :=
  {u | (∀ i, u i ≠ 0) ∧ u 5 * u 1 + u 3 * u 2 * u 0 ≠ 0}

/-- Exact image identification `FlaconROpen K = flaconRParam '' flaconRParamDom K`. -/
theorem flaconROpen_eq_image_flaconRParam (K : Type*) [Field K] :
    FlaconROpen K = flaconRParam '' flaconRParamDom K := by
  ext ⟨x, y⟩
  rw [mem_flaconROpen_iff]
  constructor
  · rintro ⟨hx, hy2, hden, hy_eq⟩
    let u : Fin 7 → K := fun i ↦ if h : i.val < 6 then x ⟨i.val, h⟩ else y 2
    have hu : u ∈ flaconRParamDom K := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i <;> simp [u, hx, hy2]
      · change x 5 * x 1 + x 3 * x 2 * x 0 ≠ 0
        have hx0 := hx 0
        rw [show x 5 * x 1 + x 3 * x 2 * x 0 = x 0 * (x 5 * (x 0)⁻¹ * x 1 + x 3 * x 2) by
          field_simp]
        exact mul_ne_zero hx0 hden
    refine ⟨u, hu, Prod.ext (funext fun i ↦ ?_) hy_eq.symm⟩
    dsimp [flaconRParam, u]
    split_ifs <;> first | rfl | omega
  · rintro ⟨u, ⟨hu, hdet⟩, hxy⟩
    have hx' : x = (flaconRParam u).1 := (congrArg Prod.fst hxy).symm
    have hy' : y = (flaconRParam u).2 := (congrArg Prod.snd hxy).symm
    rw [hx', hy']
    have hu0 := hu 0
    have hden : u 5 * (u 0)⁻¹ * u 1 + u 3 * u 2 ≠ 0 := by
      rw [show u 5 * (u 0)⁻¹ * u 1 + u 3 * u 2 = (u 5 * u 1 + u 3 * u 2 * u 0) / u 0 by
        field_simp]
      exact div_ne_zero hdet hu0
    exact ⟨fun i ↦ hu _, hu 6, hden, rfl⟩

private def flaconRInv6 {K : Type*} [Field K] (s : Fin 6 → K) : Fin 6 → K :=
  of6 (s 1) (s 0 * s 2) 1
    (s 0 * s 1 * s 4 * s 5 / (s 0 * s 2 * s 3 + s 1 * s 5))
    ((s 0 * s 2 * s 3 + s 1 * s 5) / (s 0 * s 1))
    (s 0 * s 1 * s 3 * s 4 / (s 0 * s 2 * s 3 + s 1 * s 5))

private lemma flaconRInv6_mem_flaconROpen {K : Type*} [Field K] {s : Fin 6 → K}
    (hs : ∀ i, s i ≠ 0) (hdet : s 0 * s 2 * s 3 + s 1 * s 5 ≠ 0) :
    (flaconRInv6 s, s) ∈ FlaconROpen K := by
  have s0 := hs 0; have s1 := hs 1; have s2 := hs 2
  have s3 := hs 3; have s4 := hs 4; have s5 := hs 5
  have hdet' : s 0 * s 3 * s 2 + s 1 * s 5 ≠ 0 := fun h ↦ hdet (by linear_combination h)
  have hdet1 : s 3 * s 0 * s 2 + s 1 * s 5 ≠ 0 := fun h ↦ hdet (by linear_combination h)
  have hdet2 : s 2 * s 0 * s 3 + s 1 * s 5 ≠ 0 := fun h ↦ hdet (by linear_combination h)
  have hdet3 : s 0 * s 2 * s 3 + s 5 * s 1 ≠ 0 := fun h ↦ hdet (by linear_combination h)
  have hinv_nz : ∀ i, flaconRInv6 s i ≠ 0 := by
    intro i
    fin_cases i <;>
      simp only [flaconRInv6, of6_0, of6_1, of6_2, of6_3, of6_4, of6_5,
        Fin.isValue, Fin.reduceFinMk]
    · exact s1
    · exact mul_ne_zero s0 s2
    · exact one_ne_zero
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero s0 s1) s4) s5) hdet
    · exact div_ne_zero hdet (mul_ne_zero s0 s1)
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero s0 s1) s3) s4) hdet
  have hden : flaconRInv6 s 5 * (flaconRInv6 s 0)⁻¹ * flaconRInv6 s 1 +
      flaconRInv6 s 3 * flaconRInv6 s 2 ≠ 0 := by
    have heq : flaconRInv6 s 5 * (flaconRInv6 s 0)⁻¹ * flaconRInv6 s 1 +
        flaconRInv6 s 3 * flaconRInv6 s 2 = s 0 * s 4 := by
      simp only [flaconRInv6, of6_0, of6_1, of6_2, of6_3, of6_5]
      field_simp
    rw [heq]; exact mul_ne_zero s0 s4
  rw [mem_flaconROpen_iff]
  refine ⟨hinv_nz, s2, hden, ?_⟩
  ext i
  fin_cases i <;>
    simp only [flaconR_def, flaconRInv6, of6_0, of6_1, of6_2, of6_3, of6_4, of6_5,
      Fin.isValue, Fin.reduceFinMk] <;>
    field_simp

/-- Over any infinite field `K`, `FlaconROpen K` is a good affine correspondence. -/
theorem isGoodAffineCorr_flaconROpen (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (FlaconROpen K) := by
  let X := MvPolynomial.X (R := K) (σ := Fin 6)
  let U : Set (Fin 6 → K) := {x | (∀ i, x i ≠ 0) ∧ x 5 * x 1 + x 3 * x 2 * x 0 ≠ 0}
  let V : Set (Fin 6 → K) := {y | (∀ i, y i ≠ 0) ∧ y 0 * y 2 * y 3 + y 1 * y 5 ≠ 0}
  have hU_open : @IsOpen (Fin 6 → K) (affineZariskiTopology K (Fin 6)) U := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 6, X i) * (X 5 * X 1 + X 3 * X 2 * X 0)) using 1
    ext x; simp [U, X, Finset.prod_ne_zero_iff]
  have hV_open : @IsOpen (Fin 6 → K) (affineZariskiTopology K (Fin 6)) V := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 6, X i) * (X 0 * X 2 * X 3 + X 1 * X 5)) using 1
    ext y; simp [V, X, Finset.prod_ne_zero_iff]
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  have hU_ne : U.Nonempty := by
    refine ⟨of6 1 1 1 1 1 t, fun i ↦ by fin_cases i <;> simp [ht0], ?_⟩
    simp only [of6_0, of6_1, of6_2, of6_3, of6_5]
    exact fun h ↦ ht1 (by linear_combination h)
  have hV_ne : V.Nonempty := by
    refine ⟨of6 1 1 1 1 1 t, fun i ↦ by fin_cases i <;> simp [ht0], ?_⟩
    simp only [of6_0, of6_1, of6_2, of6_3, of6_5]
    exact fun h ↦ ht1 (by linear_combination h)
  refine ⟨⟨U, hU_open, hU_ne, fun x ⟨hx, hdet⟩ ↦ ?_⟩,
    ⟨V, hV_open, hV_ne, fun y ⟨hy, hdet⟩ ↦ ⟨(flaconRInv6 y, y),
      flaconRInv6_mem_flaconROpen hy hdet, rfl⟩⟩⟩
  have hden : x 5 * (x 0)⁻¹ * x 1 + x 3 * x 2 ≠ 0 := by
    rw [show x 5 * (x 0)⁻¹ * x 1 + x 3 * x 2 = (x 5 * x 1 + x 3 * x 2 * x 0) / x 0 by
      have hx0 := hx 0; field_simp]
    exact div_ne_zero hdet (hx 0)
  exact ⟨(x, flaconR (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) 1),
    (mem_flaconROpen_iff).mpr ⟨hx, one_ne_zero, hden, rfl⟩, rfl⟩

private noncomputable def flaconRNum (K : Type*) [Field K] : Fin 12 → MvPolynomial (Fin 7) K :=
  let X := MvPolynomial.X (R := K)
  let den := X 5 * X 1 + X 3 * X 2 * X 0
  fun i ↦
    if _ : i.val < 6 then X ⟨i.val, by omega⟩
    else of6 (X 1) (X 0 * X 2) (X 6) (X 5 * X 4 * X 1 * X 0)
      (X 6 * den) (X 3 * X 4 * X 1 * X 0) ⟨i.val - 6, by omega⟩

private noncomputable def flaconRDen (K : Type*) [Field K] : Fin 12 → MvPolynomial (Fin 7) K :=
  let X := MvPolynomial.X (R := K)
  let den := X 5 * X 1 + X 3 * X 2 * X 0
  fun i ↦
    if _ : i.val < 6 then 1
    else of6 (X 6) 1 1 (X 6 * den) (X 1 * X 0) (X 6 * den) ⟨i.val - 6, by omega⟩

private lemma pairFinEquiv_6_6_apply {K : Type*} (p : (Fin 6 → K) × (Fin 6 → K)) (i : Fin 12) :
    pairFinEquiv 6 6 K p i =
      if h : i.val < 6 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 6, by omega⟩ :=
  pairFinEquiv_apply p i

/-- Over any infinite field `K`, `FlaconROpen K` (viewed in `Fin 12 → K`) is Zariski
irreducible. -/
theorem isIrreducible_affineZariski_flaconROpen (K : Type*) [Field K] [Infinite K] :
    @IsIrreducible (Fin 12 → K) (affineZariskiTopology K (Fin 12))
      (pairFinEquiv 6 6 K '' FlaconROpen K) := by
  let X := MvPolynomial.X (R := K) (σ := Fin 7)
  have hdom_open : @IsOpen (Fin 7 → K) (affineZariskiTopology K (Fin 7))
      (flaconRParamDom K) := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 7, X i) * (X 5 * X 1 + X 3 * X 2 * X 0)) using 1
    ext u; simp [flaconRParamDom, X, Finset.prod_ne_zero_iff]
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  have hdom_ne : (flaconRParamDom K).Nonempty := by
    let u : Fin 7 → K := fun i ↦ if i.val = 5 then t else 1
    refine ⟨u, fun i ↦ by fin_cases i <;> simp [u, ht0], ?_⟩
    change u 5 * u 1 + u 3 * u 2 * u 0 ≠ 0
    have hval : u 5 * u 1 + u 3 * u 2 * u 0 = t + 1 := by
      have hu0 : u 0 = 1 := rfl
      have hu1 : u 1 = 1 := rfl
      have hu2 : u 2 = 1 := rfl
      have hu3 : u 3 = 1 := rfl
      have hu5 : u 5 = t := rfl
      rw [hu0, hu1, hu2, hu3, hu5]; ring
    rw [hval]; exact fun h ↦ ht1 (by linear_combination h)
  have hdom_irr := isIrreducible_affineZariski_open_nonempty hdom_open hdom_ne
  have hQ : ∀ u ∈ flaconRParamDom K, ∀ i : Fin 12,
      MvPolynomial.aeval u (flaconRDen K i) ≠ 0 := by
    intro u ⟨hu, hdet⟩ i
    fin_cases i <;> simp [flaconRDen, of6_def, hu, hdet]
  have himg : pairFinEquiv 6 6 K '' FlaconROpen K =
      (fun u i ↦ MvPolynomial.aeval u (flaconRNum K i) /
        MvPolynomial.aeval u (flaconRDen K i)) '' flaconRParamDom K := by
    rw [flaconROpen_eq_image_flaconRParam, Set.image_image]
    refine Set.image_congr fun u ⟨hu, hdet⟩ ↦ ?_
    have hu0 := hu 0; have hu1 := hu 1; have hu6 := hu 6
    have hden : u 5 * (u 0)⁻¹ * u 1 + u 3 * u 2 ≠ 0 := by
      rw [show u 5 * (u 0)⁻¹ * u 1 + u 3 * u 2 = (u 5 * u 1 + u 3 * u 2 * u 0) / u 0 by
        field_simp]
      exact div_ne_zero hdet hu0
    have hdet' : u 1 * u 5 + u 0 * u 2 * u 3 ≠ 0 := fun h ↦ hdet (by linear_combination h)
    ext i
    fin_cases i
    · simp [pairFinEquiv_6_6_apply, flaconRParam, flaconRNum, flaconRDen]
    · simp [pairFinEquiv_6_6_apply, flaconRParam, flaconRNum, flaconRDen]
    · simp [pairFinEquiv_6_6_apply, flaconRParam, flaconRNum, flaconRDen]
    · simp [pairFinEquiv_6_6_apply, flaconRParam, flaconRNum, flaconRDen]
    · simp [pairFinEquiv_6_6_apply, flaconRParam, flaconRNum, flaconRDen]
    · simp [pairFinEquiv_6_6_apply, flaconRParam, flaconRNum, flaconRDen]
    · have ha : MvPolynomial.aeval u (flaconRNum K 6) / MvPolynomial.aeval u (flaconRDen K 6) =
          u 1 / u 6 := by simp [flaconRNum, flaconRDen, of6_def]
      have hb : pairFinEquiv 6 6 K (flaconRParam u) 6 = u 1 / u 6 := by
        simp [pairFinEquiv_6_6_apply, flaconRParam, flaconR_def, of6_def]
      change pairFinEquiv 6 6 K (flaconRParam u) 6 =
        MvPolynomial.aeval u (flaconRNum K 6) / MvPolynomial.aeval u (flaconRDen K 6)
      rw [hb, ha]
    · have ha : MvPolynomial.aeval u (flaconRNum K 7) / MvPolynomial.aeval u (flaconRDen K 7) =
          u 0 * u 2 / 1 := by simp [flaconRNum, flaconRDen, of6_def]
      have hb : pairFinEquiv 6 6 K (flaconRParam u) 7 = u 0 * u 2 := by
        simp [pairFinEquiv_6_6_apply, flaconRParam, flaconR_def, of6_def]
      change pairFinEquiv 6 6 K (flaconRParam u) 7 =
        MvPolynomial.aeval u (flaconRNum K 7) / MvPolynomial.aeval u (flaconRDen K 7)
      rw [hb, ha]; simp
    · have ha : MvPolynomial.aeval u (flaconRNum K 8) / MvPolynomial.aeval u (flaconRDen K 8) =
          u 6 / 1 := by simp [flaconRNum, flaconRDen, of6_def]
      have hb : pairFinEquiv 6 6 K (flaconRParam u) 8 = u 6 := by
        simp [pairFinEquiv_6_6_apply, flaconRParam, flaconR_def, of6_def]
      change pairFinEquiv 6 6 K (flaconRParam u) 8 =
        MvPolynomial.aeval u (flaconRNum K 8) / MvPolynomial.aeval u (flaconRDen K 8)
      rw [hb, ha]; simp
    · have ha : MvPolynomial.aeval u (flaconRNum K 9) / MvPolynomial.aeval u (flaconRDen K 9) =
          u 5 * u 4 * u 1 * u 0 / (u 6 * (u 5 * u 1 + u 3 * u 2 * u 0)) := by
        simp [flaconRNum, flaconRDen, of6_def]
      have hb : pairFinEquiv 6 6 K (flaconRParam u) 9 =
          u 5 * u 4 * u 1 / (u 6 * (u 5 * (u 0)⁻¹ * u 1 + u 3 * u 2)) := by
        simp [pairFinEquiv_6_6_apply, flaconRParam, flaconR_def, of6_def]
      change pairFinEquiv 6 6 K (flaconRParam u) 9 =
        MvPolynomial.aeval u (flaconRNum K 9) / MvPolynomial.aeval u (flaconRDen K 9)
      rw [hb, ha]; field_simp
    · have ha : MvPolynomial.aeval u (flaconRNum K 10) / MvPolynomial.aeval u (flaconRDen K 10) =
          u 6 * (u 5 * u 1 + u 3 * u 2 * u 0) / (u 1 * u 0) := by
        simp [flaconRNum, flaconRDen, of6_def]
      have hb : pairFinEquiv 6 6 K (flaconRParam u) 10 =
          u 6 / u 1 * (u 5 * (u 0)⁻¹ * u 1 + u 3 * u 2) := by
        simp [pairFinEquiv_6_6_apply, flaconRParam, flaconR_def, of6_def]
      change pairFinEquiv 6 6 K (flaconRParam u) 10 =
        MvPolynomial.aeval u (flaconRNum K 10) / MvPolynomial.aeval u (flaconRDen K 10)
      rw [hb, ha]; field_simp
    · have ha : MvPolynomial.aeval u (flaconRNum K 11) / MvPolynomial.aeval u (flaconRDen K 11) =
          u 3 * u 4 * u 1 * u 0 / (u 6 * (u 5 * u 1 + u 3 * u 2 * u 0)) := by
        simp [flaconRNum, flaconRDen, of6_def]
      have hb : pairFinEquiv 6 6 K (flaconRParam u) 11 =
          u 3 * u 4 * u 1 / (u 6 * (u 5 * (u 0)⁻¹ * u 1 + u 3 * u 2)) := by
        simp [pairFinEquiv_6_6_apply, flaconRParam, flaconR_def, of6_def]
      change pairFinEquiv 6 6 K (flaconRParam u) 11 =
        MvPolynomial.aeval u (flaconRNum K 11) / MvPolynomial.aeval u (flaconRDen K 11)
      rw [hb, ha]; field_simp
  rw [himg]
  exact isIrreducible_affineZariski_image_rat (flaconRNum K) (flaconRDen K) hdom_irr hQ

/-- Extract the $6$-coordinate slice `(k, k+1, k+2, 6+k, 7+k, 8+k)` from `Fin 12 → K`. -/
def flaconSlice6 {K : Type*} (k : Fin 4) (p : Fin 12 → K) : Fin 6 → K :=
  of6 (p ⟨k.val, by omega⟩) (p ⟨k.val + 1, by omega⟩) (p ⟨k.val + 2, by omega⟩)
    (p ⟨6 + k.val, by omega⟩) (p ⟨7 + k.val, by omega⟩) (p ⟨8 + k.val, by omega⟩)

/-- Elementary $12$-coordinate step correspondence `flaconR12Open K k` (`k : Fin 4`, `§10`). -/
def flaconR12Open (K : Type*) [Field K] (k : Fin 4) : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  {q | (flaconSlice6 k q.1, flaconSlice6 k q.2) ∈ FlaconROpen K ∧
    (∀ j : Fin 12, j.val ≠ k.val → j.val ≠ k.val + 1 → j.val ≠ k.val + 2 →
      j.val ≠ 6 + k.val → j.val ≠ 7 + k.val → j.val ≠ 8 + k.val → q.1 j = q.2 j) ∧
    (∀ j, q.1 j ≠ 0) ∧ (∀ j, q.2 j ≠ 0)}

/-- Explicit step characterization of `flaconR12Open K k`. -/
theorem mem_flaconR12Open_iff {K : Type*} [Field K] (k : Fin 4) {x y : Fin 12 → K} :
    (x, y) ∈ flaconR12Open K k ↔
      (∀ i, x i ≠ 0) ∧ y ⟨k.val + 2, by omega⟩ ≠ 0 ∧
      x ⟨8 + k.val, by omega⟩ * (x ⟨k.val, by omega⟩)⁻¹ * x ⟨k.val + 1, by omega⟩ +
        x ⟨6 + k.val, by omega⟩ * x ⟨k.val + 2, by omega⟩ ≠ 0 ∧
      y = flaconStep k x (y ⟨k.val + 2, by omega⟩) := by
  constructor
  · rintro ⟨hR, hout, hx, hy⟩
    rw [mem_flaconROpen_iff] at hR
    rcases hR with ⟨_, hy2, hden, hslice⟩
    refine ⟨hx, hy2, hden, ?_⟩
    have hfl : ∀ m : Fin 6, flaconSlice6 k y m =
        flaconR (x ⟨k.val, by omega⟩) (x ⟨k.val + 1, by omega⟩) (x ⟨k.val + 2, by omega⟩)
          (x ⟨6 + k.val, by omega⟩) (x ⟨7 + k.val, by omega⟩) (x ⟨8 + k.val, by omega⟩)
          (y ⟨k.val + 2, by omega⟩) m := congrFun hslice
    ext j
    dsimp only [flaconStep]
    split_ifs with hj0 hj1 hj2 hj3 hj4 hj5
    · exact (congrArg y (Fin.ext hj0)).trans (hfl 0)
    · exact (congrArg y (Fin.ext hj1)).trans (hfl 1)
    · exact (congrArg y (Fin.ext hj2)).trans (hfl 2)
    · exact (congrArg y (Fin.ext hj3)).trans (hfl 3)
    · exact (congrArg y (Fin.ext hj4)).trans (hfl 4)
    · exact (congrArg y (Fin.ext hj5)).trans (hfl 5)
    · exact (hout j hj0 hj1 hj2 hj3 hj4 hj5).symm
  · rintro ⟨hx, hy2, hden, hy_eq⟩
    have hslice2 :
        flaconSlice6 k (flaconStep k x (y ⟨k.val + 2, by omega⟩)) 2 =
          y ⟨k.val + 2, by omega⟩ := by
      fin_cases k <;> rfl
    have hstep_slice : flaconSlice6 k (flaconStep k x (y ⟨k.val + 2, by omega⟩)) =
        flaconR (flaconSlice6 k x 0) (flaconSlice6 k x 1) (flaconSlice6 k x 2)
          (flaconSlice6 k x 3) (flaconSlice6 k x 4) (flaconSlice6 k x 5)
          (y ⟨k.val + 2, by omega⟩) := by
      fin_cases k <;> ext m <;> fin_cases m <;> rfl
    have hR : (flaconSlice6 k x, flaconSlice6 k y) ∈ FlaconROpen K := by
      rw [mem_flaconROpen_iff, hy_eq]
      refine ⟨fun i ↦ by fin_cases i <;> exact hx _, by simpa [hslice2] using hy2, hden, ?_⟩
      rw [hslice2]; exact hstep_slice
    have hy_nz' : ∀ j, flaconStep k x (y ⟨k.val + 2, by omega⟩) j ≠ 0 := by
      intro j
      dsimp only [flaconStep]
      have hx0 := hx ⟨k.val, by omega⟩
      have hx1 := hx ⟨k.val + 1, by omega⟩
      have hx2 := hx ⟨k.val + 2, by omega⟩
      have hx3 := hx ⟨6 + k.val, by omega⟩
      have hx4 := hx ⟨7 + k.val, by omega⟩
      have hx5 := hx ⟨8 + k.val, by omega⟩
      split_ifs
      · simp only [flaconR_def, of6_0]; exact div_ne_zero hx1 hy2
      · simp only [flaconR_def, of6_1]; exact mul_ne_zero hx0 hx2
      · simp only [flaconR_def, of6_2]; exact hy2
      · simp only [flaconR_def, of6_3]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero hx5 hx4) hx1) (mul_ne_zero hy2 hden)
      · simp only [flaconR_def, of6_4]; exact mul_ne_zero (div_ne_zero hy2 hx1) hden
      · simp only [flaconR_def, of6_5]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero hx3 hx4) hx1) (mul_ne_zero hy2 hden)
      · exact hx j
    have hy_nz : ∀ j, y j ≠ 0 := fun j ↦ hy_eq ▸ hy_nz' j
    refine ⟨hR, fun j hj0 hj1 hj2 hj3 hj4 hj5 ↦ ?_, hx, hy_nz⟩
    rw [hy_eq]
    dsimp only [flaconStep]
    split_ifs <;> first | contradiction | rfl

/-- Elementary transposition correspondence `flaconL12 K i` (`i : Fin 5`, `§10`). -/
def flaconL12 (K : Type*) (i : Fin 5) : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  {q | q.2 = flaconSwap i q.1}

/-- Definitional formula for `flaconL12`. -/
theorem flaconL12_def (K : Type*) (i : Fin 5) :
    flaconL12 K i = {q | q.2 = flaconSwap i q.1} :=
  rfl

/-- Coordinate equivalence on `Fin 12` underlying `flaconSwap i`. -/
def flaconSwapEquiv (i : Fin 5) : Fin 12 ≃ Fin 12 where
  toFun j :=
    if _ : j.val = i.val then ⟨i.val + 1, by omega⟩
    else if _ : j.val = i.val + 1 then ⟨i.val, by omega⟩
    else if _ : j.val = 6 + i.val then ⟨7 + i.val, by omega⟩
    else if _ : j.val = 7 + i.val then ⟨6 + i.val, by omega⟩
    else j
  invFun j :=
    if _ : j.val = i.val then ⟨i.val + 1, by omega⟩
    else if _ : j.val = i.val + 1 then ⟨i.val, by omega⟩
    else if _ : j.val = 6 + i.val then ⟨7 + i.val, by omega⟩
    else if _ : j.val = 7 + i.val then ⟨6 + i.val, by omega⟩
    else j
  left_inv j := by fin_cases i <;> fin_cases j <;> decide
  right_inv j := by fin_cases i <;> fin_cases j <;> decide

/-- Composite swap correspondence $\mathbf{L}(5)\mathbf{L}(2)$ in `Fin 12 → K`. -/
def flaconL5L2 (K : Type*) : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  corrComp (flaconL12 K 4) (flaconL12 K 1)

/-- Definitional formula for `flaconL5L2`. -/
theorem flaconL5L2_def (K : Type*) :
    flaconL5L2 K = corrComp (flaconL12 K 4) (flaconL12 K 1) :=
  rfl

/-- Composite swap correspondence $\mathbf{L}(1)\mathbf{L}(4)$ in `Fin 12 → K`. -/
def flaconL1L4 (K : Type*) : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  corrComp (flaconL12 K 0) (flaconL12 K 3)

/-- Definitional formula for `flaconL1L4`. -/
theorem flaconL1L4_def (K : Type*) :
    flaconL1L4 K = corrComp (flaconL12 K 0) (flaconL12 K 3) :=
  rfl

/-- Upper path correspondence $\mathbf{C}_+^f = \mathbf{L}(3)\mathbf{R}(1)\mathbf{R}(3)
\mathbf{L}(5)\mathbf{L}(2)\mathbf{R}(3)\mathbf{R}(1)$ (`§10`). -/
def flaconCPlusOpen (K : Type*) [Field K] : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  corrComp (flaconL12 K 2)
    (corrComp (flaconR12Open K 0)
      (corrComp (flaconR12Open K 2)
        (corrComp (flaconL5L2 K)
          (corrComp (flaconR12Open K 2) (flaconR12Open K 0)))))

/-- Lower path correspondence $\mathbf{C}_-^f = \mathbf{R}(4)\mathbf{R}(2)\mathbf{L}(1)
\mathbf{L}(4)\mathbf{R}(2)\mathbf{R}(4)\mathbf{L}(3)$ (`§10`). -/
def flaconCMinusOpen (K : Type*) [Field K] : Set ((Fin 12 → K) × (Fin 12 → K)) :=
  corrComp (flaconR12Open K 3)
    (corrComp (flaconR12Open K 1)
      (corrComp (flaconL1L4 K)
        (corrComp (flaconR12Open K 1)
          (corrComp (flaconR12Open K 3) (flaconL12 K 2)))))

/-- Every elementary swap correspondence `flaconL12 K i` is a good affine correspondence. -/
theorem isGoodAffineCorr_flaconL12 (K : Type*) [Field K] (i : Fin 5) :
    IsGoodAffineCorr K (flaconL12 K i) := by
  have hgr : flaconL12 K i = {q | q.2 = q.1 ∘ flaconSwapEquiv i} := by
    ext ⟨x, y⟩
    simp only [flaconL12, Set.mem_ofPred_eq]
    have hcomp : flaconSwap i x = x ∘ flaconSwapEquiv i := by
      fin_cases i <;> ext j <;> fin_cases j <;> rfl
    rw [hcomp]
  rw [hgr]
  exact isGoodAffineCorr_of_equiv (flaconSwapEquiv i)

private def flaconR12Back {K : Type*} [Field K] (k : Fin 4) (y : Fin 12 → K) : Fin 12 → K :=
  let b := flaconRInv6 (flaconSlice6 k y)
  fun j ↦
    if j.val = k.val then b 0
    else if j.val = k.val + 1 then b 1
    else if j.val = k.val + 2 then b 2
    else if j.val = 6 + k.val then b 3
    else if j.val = 7 + k.val then b 4
    else if j.val = 8 + k.val then b 5
    else y j

/-- Over any infinite field `K`, every elementary step correspondence `flaconR12Open K k` is a
good affine correspondence. -/
theorem isGoodAffineCorr_flaconR12Open (K : Type*) [Field K] [Infinite K] (k : Fin 4) :
    IsGoodAffineCorr K (flaconR12Open K k) := by
  let X := MvPolynomial.X (R := K) (σ := Fin 12)
  let U : Set (Fin 12 → K) :=
    {x | (∀ i, x i ≠ 0) ∧
      x ⟨8 + k.val, by omega⟩ * x ⟨k.val + 1, by omega⟩ +
        x ⟨6 + k.val, by omega⟩ * x ⟨k.val + 2, by omega⟩ * x ⟨k.val, by omega⟩ ≠ 0}
  let V : Set (Fin 12 → K) :=
    {y | (∀ i, y i ≠ 0) ∧
      y ⟨k.val, by omega⟩ * y ⟨k.val + 2, by omega⟩ * y ⟨6 + k.val, by omega⟩ +
        y ⟨k.val + 1, by omega⟩ * y ⟨8 + k.val, by omega⟩ ≠ 0}
  have hU_open : @IsOpen (Fin 12 → K) (affineZariskiTopology K (Fin 12)) U := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 12, X i) *
        (X ⟨8 + k.val, by omega⟩ * X ⟨k.val + 1, by omega⟩ +
          X ⟨6 + k.val, by omega⟩ * X ⟨k.val + 2, by omega⟩ * X ⟨k.val, by omega⟩)) using 1
    ext x; simp [U, X, Finset.prod_ne_zero_iff]
  have hV_open : @IsOpen (Fin 12 → K) (affineZariskiTopology K (Fin 12)) V := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 12, X i) *
        (X ⟨k.val, by omega⟩ * X ⟨k.val + 2, by omega⟩ * X ⟨6 + k.val, by omega⟩ +
          X ⟨k.val + 1, by omega⟩ * X ⟨8 + k.val, by omega⟩)) using 1
    ext y; simp [V, X, Finset.prod_ne_zero_iff]
  obtain ⟨t, ht0, ht1⟩ := exists_ne_zero_ne_neg_one K
  have hU_ne : U.Nonempty := by
    let x₀ : Fin 12 → K := fun j ↦ if j.val = 8 + k.val then t else 1
    refine ⟨x₀, fun i ↦ by dsimp [x₀]; split_ifs <;> simp [ht0], ?_⟩
    have e0 : x₀ ⟨k.val, by omega⟩ = 1 := by dsimp [x₀]; split_ifs <;> first | rfl | omega
    have e1 : x₀ ⟨k.val + 1, by omega⟩ = 1 := by dsimp [x₀]; split_ifs <;> first | rfl | omega
    have e2 : x₀ ⟨k.val + 2, by omega⟩ = 1 := by dsimp [x₀]; split_ifs <;> first | rfl | omega
    have e6 : x₀ ⟨6 + k.val, by omega⟩ = 1 := by dsimp [x₀]; split_ifs <;> first | rfl | omega
    have e8 : x₀ ⟨8 + k.val, by omega⟩ = t := by dsimp [x₀]; split_ifs <;> first | rfl | omega
    rw [e0, e1, e2, e6, e8]; exact fun h ↦ ht1 (by linear_combination h)
  have hV_ne : V.Nonempty := by
    let y₀ : Fin 12 → K := fun j ↦ if j.val = 8 + k.val then t else 1
    refine ⟨y₀, fun i ↦ by dsimp [y₀]; split_ifs <;> simp [ht0], ?_⟩
    have e0 : y₀ ⟨k.val, by omega⟩ = 1 := by dsimp [y₀]; split_ifs <;> first | rfl | omega
    have e1 : y₀ ⟨k.val + 1, by omega⟩ = 1 := by dsimp [y₀]; split_ifs <;> first | rfl | omega
    have e2 : y₀ ⟨k.val + 2, by omega⟩ = 1 := by dsimp [y₀]; split_ifs <;> first | rfl | omega
    have e6 : y₀ ⟨6 + k.val, by omega⟩ = 1 := by dsimp [y₀]; split_ifs <;> first | rfl | omega
    have e8 : y₀ ⟨8 + k.val, by omega⟩ = t := by dsimp [y₀]; split_ifs <;> first | rfl | omega
    rw [e0, e1, e2, e6, e8]; exact fun h ↦ ht1 (by linear_combination h)
  refine ⟨⟨U, hU_open, hU_ne, fun x ⟨hx, hdet⟩ ↦ ?_⟩,
    ⟨V, hV_open, hV_ne, fun y ⟨hy, hdet⟩ ↦ ?_⟩⟩
  · have hparam_eq : flaconStep k x 1 ⟨k.val + 2, by omega⟩ = 1 := by fin_cases k <;> rfl
    have hden : x ⟨8 + k.val, by omega⟩ * (x ⟨k.val, by omega⟩)⁻¹ * x ⟨k.val + 1, by omega⟩ +
        x ⟨6 + k.val, by omega⟩ * x ⟨k.val + 2, by omega⟩ ≠ 0 := by
      have hx0 := hx ⟨k.val, by omega⟩
      rw [show x ⟨8 + k.val, by omega⟩ * (x ⟨k.val, by omega⟩)⁻¹ * x ⟨k.val + 1, by omega⟩ +
          x ⟨6 + k.val, by omega⟩ * x ⟨k.val + 2, by omega⟩ =
          (x ⟨8 + k.val, by omega⟩ * x ⟨k.val + 1, by omega⟩ +
            x ⟨6 + k.val, by omega⟩ * x ⟨k.val + 2, by omega⟩ * x ⟨k.val, by omega⟩) /
            x ⟨k.val, by omega⟩ by field_simp]
      exact div_ne_zero hdet hx0
    exact ⟨(x, flaconStep k x 1), (mem_flaconR12Open_iff k).mpr
      ⟨hx, by simp [hparam_eq], hden, by rw [hparam_eq]⟩, rfl⟩
  · have hs : (flaconRInv6 (flaconSlice6 k y), flaconSlice6 k y) ∈ FlaconROpen K :=
      flaconRInv6_mem_flaconROpen (fun i ↦ by fin_cases i <;> exact hy _) hdet
    have hback_slice : flaconSlice6 k (flaconR12Back k y) = flaconRInv6 (flaconSlice6 k y) := by
      fin_cases k <;> ext i <;> fin_cases i <;> rfl
    have hback_nz : ∀ j, flaconR12Back k y j ≠ 0 := by
      intro j
      dsimp only [flaconR12Back]
      split_ifs
      · exact hs.2.1 0
      · exact hs.2.1 1
      · exact hs.2.1 2
      · exact hs.2.1 3
      · exact hs.2.1 4
      · exact hs.2.1 5
      · exact hy j
    refine ⟨(flaconR12Back k y, y), ⟨hback_slice ▸ hs, fun j hj0 hj1 hj2 hj3 hj4 hj5 ↦ ?_,
      hback_nz, hy⟩, rfl⟩
    dsimp only [flaconR12Back]
    split_ifs <;> first | contradiction | rfl

/-- Polynomial $U_1 = a c x + b z$ in 12 coordinates (`§10`). -/
def flaconU1 {K : Type*} [Ring K] (p : Fin 12 → K) : K :=
  p 0 * p 2 * p 6 + p 1 * p 8

/-- Definitional formula for `flaconU1`. -/
theorem flaconU1_def {K : Type*} [Ring K] (p : Fin 12 → K) :
    flaconU1 p = p 0 * p 2 * p 6 + p 1 * p 8 :=
  rfl

/-- Polynomial $L_2 = c f z + e w$ in 12 coordinates (`§10`). -/
def flaconL2 {K : Type*} [Ring K] (p : Fin 12 → K) : K :=
  p 2 * p 5 * p 8 + p 4 * p 11

/-- Definitional formula for `flaconL2`. -/
theorem flaconL2_def {K : Type*} [Ring K] (p : Fin 12 → K) :
    flaconL2 p = p 2 * p 5 * p 8 + p 4 * p 11 :=
  rfl

/-- First quartic polynomial denominator $D_1$ in 12 coordinates (`§10`). -/
def flaconD1 {K : Type*} [Ring K] (p : Fin 12 → K) : K :=
  p 1 * p 11 * p 4 * p 7 + p 1 * p 2 * p 5 * p 7 * p 8 + p 2 * p 3 * p 10 * p 11

/-- Definitional formula for `flaconD1`. -/
theorem flaconD1_def {K : Type*} [Ring K] (p : Fin 12 → K) :
    flaconD1 p =
      p 1 * p 11 * p 4 * p 7 + p 1 * p 2 * p 5 * p 7 * p 8 + p 2 * p 3 * p 10 * p 11 :=
  rfl

/-- Second quartic polynomial denominator $D_2$ in 12 coordinates (`§10`). -/
def flaconD2 {K : Type*} [Ring K] (p : Fin 12 → K) : K :=
  p 0 * p 2 ^ 2 * p 5 * p 6 + p 1 * p 11 * p 4 + p 1 * p 2 * p 5 * p 8

/-- Definitional formula for `flaconD2`. -/
theorem flaconD2_def {K : Type*} [Ring K] (p : Fin 12 → K) :
    flaconD2 p = p 0 * p 2 ^ 2 * p 5 * p 6 + p 1 * p 11 * p 4 + p 1 * p 2 * p 5 * p 8 :=
  rfl

/-- Third quartic polynomial denominator $D_3$ in 12 coordinates (`§10`). -/
def flaconD3 {K : Type*} [Ring K] (p : Fin 12 → K) : K :=
  p 0 * p 1 * p 4 * p 6 * p 7 + p 0 * p 2 * p 3 * p 10 * p 6 + p 1 * p 3 * p 10 * p 8

/-- Definitional formula for `flaconD3`. -/
theorem flaconD3_def {K : Type*} [Ring K] (p : Fin 12 → K) :
    flaconD3 p =
      p 0 * p 1 * p 4 * p 6 * p 7 + p 0 * p 2 * p 3 * p 10 * p 6 + p 1 * p 3 * p 10 * p 8 :=
  rfl

/-- Public closed formula for `flaconUpper` (`§10`). -/
def flaconUpperClosed {K : Type*} [Field K] (p : Fin 12 → K) (_cp ep fp db : K) : Fin 12 → K :=
  let D1 := flaconD1 p; let D2 := flaconD2 p; let D3 := flaconD3 p
  flaconOf12 (p 3 / (db * ep)) (p 1 * p 4 / fp) (p 0 * p 2 * p 5) db fp ep
    (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (db * ep * D1))
    (db * ep * p 0 * p 4 * D1 / (fp * p 3 * D2))
    (fp * D2 / (p 0 * p 1 * p 2 * p 4))
    (fp * p 1 * p 10 * p 3 ^ 2 * p 7 * p 8 * p 9 * D2 / (db * ep ^ 2 * p 4 * D1 * D3))
    (ep * p 2 * p 4 * D3 / (fp * p 3 * D2))
    (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (ep * D3))

/-- Definitional formula for `flaconUpperClosed`. -/
theorem flaconUpperClosed_def {K : Type*} [Field K] (p : Fin 12 → K) (cp ep fp db : K) :
    flaconUpperClosed p cp ep fp db =
      flaconOf12 (p 3 / (db * ep)) (p 1 * p 4 / fp) (p 0 * p 2 * p 5) db fp ep
        (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (db * ep * flaconD1 p))
        (db * ep * p 0 * p 4 * flaconD1 p / (fp * p 3 * flaconD2 p))
        (fp * flaconD2 p / (p 0 * p 1 * p 2 * p 4))
        (fp * p 1 * p 10 * p 3 ^ 2 * p 7 * p 8 * p 9 * flaconD2 p /
          (db * ep ^ 2 * p 4 * flaconD1 p * flaconD3 p))
        (ep * p 2 * p 4 * flaconD3 p / (fp * p 3 * flaconD2 p))
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (ep * flaconD3 p)) :=
  rfl

/-- Public closed formula for `flaconLower` (`§10`). -/
def flaconLowerClosed {K : Type*} [Field K] (p : Fin 12 → K) (f1 e1 d1 fb1 : K) : Fin 12 → K :=
  let D1 := flaconD1 p; let D2 := flaconD2 p; let D3 := flaconD3 p
  flaconOf12 (p 3 / e1) (p 1 * p 4 / (d1 * f1)) (p 0 * p 2 * p 5) (e1 / fb1) (d1 * f1) fb1
    (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (e1 * D1))
    (e1 * p 0 * p 4 * D1 / (d1 * f1 * p 3 * D2))
    (d1 * f1 * D2 / (p 0 * p 1 * p 2 * p 4))
    (d1 * f1 * p 1 * p 10 * p 3 ^ 2 * p 7 * p 8 * p 9 * D2 / (e1 * fb1 * p 4 * D1 * D3))
    (fb1 * p 2 * p 4 * D3 / (d1 * f1 * p 3 * D2))
    (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (fb1 * D3))

/-- Definitional formula for `flaconLowerClosed`. -/
theorem flaconLowerClosed_def {K : Type*} [Field K] (p : Fin 12 → K) (f1 e1 d1 fb1 : K) :
    flaconLowerClosed p f1 e1 d1 fb1 =
      flaconOf12 (p 3 / e1) (p 1 * p 4 / (d1 * f1)) (p 0 * p 2 * p 5) (e1 / fb1) (d1 * f1) fb1
        (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / (e1 * flaconD1 p))
        (e1 * p 0 * p 4 * flaconD1 p / (d1 * f1 * p 3 * flaconD2 p))
        (d1 * f1 * flaconD2 p / (p 0 * p 1 * p 2 * p 4))
        (d1 * f1 * p 1 * p 10 * p 3 ^ 2 * p 7 * p 8 * p 9 * flaconD2 p /
          (e1 * fb1 * p 4 * flaconD1 p * flaconD3 p))
        (fb1 * p 2 * p 4 * flaconD3 p / (d1 * f1 * p 3 * flaconD2 p))
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / (fb1 * flaconD3 p)) :=
  rfl

/-- Closed formula agreement for `flaconUpper`. -/
theorem flaconUpper_eq_flaconUpperClosed {K : Type*} [Field K] {p : Fin 12 → K}
    {cp ep fp db : K}
    (ha : p 0 ≠ 0) (hb : p 1 ≠ 0) (hc : p 2 ≠ 0) (hd : p 3 ≠ 0) (he : p 4 ≠ 0)
    (hcp : cp ≠ 0) (hep : ep ≠ 0) (hfp : fp ≠ 0) (hdb : db ≠ 0)
    (hU1 : flaconU1 p ≠ 0) (hden1 : flaconD1 p ≠ 0) (hden2 : flaconD2 p ≠ 0)
    (hden3 : flaconD3 p ≠ 0) :
    flaconUpper p cp ep fp db = flaconUpperClosed p cp ep fp db :=
  flaconUpper_eq_closed ha hb hc hd he hcp hep hfp hdb hU1 hden1 hden2 hden3

/-- Closed formula agreement for `flaconLower`. -/
theorem flaconLower_eq_flaconLowerClosed {K : Type*} [Field K] {p : Fin 12 → K}
    {f1 e1 d1 fb1 : K}
    (ha : p 0 ≠ 0) (hb : p 1 ≠ 0) (hc : p 2 ≠ 0) (hd : p 3 ≠ 0) (he : p 4 ≠ 0)
    (hf1 : f1 ≠ 0) (he1 : e1 ≠ 0) (hd1 : d1 ≠ 0) (hfb1 : fb1 ≠ 0)
    (hL2 : flaconL2 p ≠ 0) (hden1 : flaconD1 p ≠ 0) (hden2 : flaconD2 p ≠ 0)
    (hden3 : flaconD3 p ≠ 0) :
    flaconLower p f1 e1 d1 fb1 = flaconLowerClosed p f1 e1 d1 fb1 :=
  flaconLower_eq_closed ha hb hc hd he hf1 he1 hd1 hfb1 hL2 hden1 hden2 hden3

/-- Parameter-independent rational invariants $P_1, \dots, P_6$ on the upper path (`L3040–3042`). -/
def flaconUpperP {K : Type*} [Field K] (p : Fin 12 → K) : Fin 6 → K :=
  let D1 := flaconD1 p; let D2 := flaconD2 p; let D3 := flaconD3 p
  of6 (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / D1)
    (p 0 * p 4 * D1 / (p 3 * D2))
    (D2 / (p 0 * p 1 * p 2 * p 4))
    (p 1 * p 10 * p 3 ^ 2 * p 7 * p 8 * p 9 * D2 / (p 4 * D1 * D3))
    (p 2 * p 4 * D3 / (p 3 * D2))
    (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / D3)

/-- Definitional formula for `flaconUpperP`. -/
theorem flaconUpperP_def {K : Type*} [Field K] (p : Fin 12 → K) :
    flaconUpperP p =
      of6 (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / flaconD1 p)
        (p 0 * p 4 * flaconD1 p / (p 3 * flaconD2 p))
        (flaconD2 p / (p 0 * p 1 * p 2 * p 4))
        (p 1 * p 10 * p 3 ^ 2 * p 7 * p 8 * p 9 * flaconD2 p /
          (p 4 * flaconD1 p * flaconD3 p))
        (p 2 * p 4 * flaconD3 p / (p 3 * flaconD2 p))
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / flaconD3 p) :=
  rfl

/-- Parameter-independent rational invariants $R_1, \dots, R_6$ on the lower path (`L3050–3052`). -/
def flaconLowerR {K : Type*} [Field K] (p : Fin 12 → K) : Fin 6 → K :=
  let D1 := flaconD1 p; let D2 := flaconD2 p; let D3 := flaconD3 p
  of6 (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / D1)
    (p 0 * p 4 * D1 / (p 3 * D2))
    (D2 / (p 0 * p 1 * p 2 * p 4))
    (p 1 * p 10 * p 3 ^ 2 * p 7 * p 8 * p 9 * D2 / (p 4 * D1 * D3))
    (p 2 * p 4 * D3 / (p 3 * D2))
    (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / D3)

/-- Definitional formula for `flaconLowerR`. -/
theorem flaconLowerR_def {K : Type*} [Field K] (p : Fin 12 → K) :
    flaconLowerR p =
      of6 (p 1 * p 10 * p 11 * p 2 * p 3 * p 9 / flaconD1 p)
        (p 0 * p 4 * flaconD1 p / (p 3 * flaconD2 p))
        (flaconD2 p / (p 0 * p 1 * p 2 * p 4))
        (p 1 * p 10 * p 3 ^ 2 * p 7 * p 8 * p 9 * flaconD2 p /
          (p 4 * flaconD1 p * flaconD3 p))
        (p 2 * p 4 * flaconD3 p / (p 3 * flaconD2 p))
        (p 0 * p 1 * p 3 * p 6 * p 7 * p 9 / flaconD3 p) :=
  rfl

/-- Exact identity $P_i = R_i$ (`1 ≤ i ≤ 6`) (`L3056–3058`). -/
theorem flaconUpperP_eq_flaconLowerR {K : Type*} [Field K] (p : Fin 12 → K) :
    flaconUpperP p = flaconLowerR p :=
  rfl

/-- Explicit prefactor factorization `(upper2)` (`L3040`) of the tail coordinates `(x'..w')` of
`flaconUpper` in terms of `flaconUpperP` (correcting the swapped 3rd/4th prefactors in `L3040`). -/
theorem flaconUpper_tail_eq {K : Type*} [Field K] {p : Fin 12 → K} {cp ep fp db : K}
    (ha : p 0 ≠ 0) (hb : p 1 ≠ 0) (hc : p 2 ≠ 0) (hd : p 3 ≠ 0) (he : p 4 ≠ 0)
    (hcp : cp ≠ 0) (hep : ep ≠ 0) (hfp : fp ≠ 0) (hdb : db ≠ 0)
    (hU1 : flaconU1 p ≠ 0) (hden1 : flaconD1 p ≠ 0) (hden2 : flaconD2 p ≠ 0)
    (hden3 : flaconD3 p ≠ 0) :
    (fun j : Fin 6 ↦ flaconUpper p cp ep fp db ⟨6 + j.val, by omega⟩) =
      of6 ((ep * db)⁻¹ * flaconUpperP p 0) ((db * ep / fp) * flaconUpperP p 1)
        (fp * flaconUpperP p 2) ((fp / (db * ep ^ 2)) * flaconUpperP p 3)
        ((ep / fp) * flaconUpperP p 4) (ep⁻¹ * flaconUpperP p 5) := by
  rw [flaconUpper_eq_flaconUpperClosed ha hb hc hd he hcp hep hfp hdb hU1 hden1 hden2 hden3]
  ext j
  fin_cases j
  · change flaconUpperClosed p cp ep fp db 6 = (ep * db)⁻¹ * flaconUpperP p 0
    simp only [flaconUpperClosed, flaconUpperP, of12_6, of6_0]; field_simp
  · change flaconUpperClosed p cp ep fp db 7 = (db * ep / fp) * flaconUpperP p 1
    simp only [flaconUpperClosed, flaconUpperP, of12_7, of6_1]; field_simp
  · change flaconUpperClosed p cp ep fp db 8 = fp * flaconUpperP p 2
    simp only [flaconUpperClosed, flaconUpperP, of12_8, of6_2]; field_simp
  · change flaconUpperClosed p cp ep fp db 9 = (fp / (db * ep ^ 2)) * flaconUpperP p 3
    simp only [flaconUpperClosed, flaconUpperP, of12_9, of6_3]; field_simp
  · change flaconUpperClosed p cp ep fp db 10 = (ep / fp) * flaconUpperP p 4
    simp only [flaconUpperClosed, flaconUpperP, of12_10, of6_4]; field_simp
  · change flaconUpperClosed p cp ep fp db 11 = ep⁻¹ * flaconUpperP p 5
    simp only [flaconUpperClosed, flaconUpperP, of12_11, of6_5]; field_simp

/-- Explicit prefactor factorization `(lower2)` (`L3050`) of the tail coordinates `(x'..w')` of
`flaconLower` in terms of `flaconLowerR` (correcting the swapped 3rd/4th prefactors in `L3050`). -/
theorem flaconLower_tail_eq {K : Type*} [Field K] {p : Fin 12 → K} {f1 e1 d1 fb1 : K}
    (ha : p 0 ≠ 0) (hb : p 1 ≠ 0) (hc : p 2 ≠ 0) (hd : p 3 ≠ 0) (he : p 4 ≠ 0)
    (hf1 : f1 ≠ 0) (he1 : e1 ≠ 0) (hd1 : d1 ≠ 0) (hfb1 : fb1 ≠ 0)
    (hL2 : flaconL2 p ≠ 0) (hden1 : flaconD1 p ≠ 0) (hden2 : flaconD2 p ≠ 0)
    (hden3 : flaconD3 p ≠ 0) :
    (fun j : Fin 6 ↦ flaconLower p f1 e1 d1 fb1 ⟨6 + j.val, by omega⟩) =
      of6 (e1⁻¹ * flaconLowerR p 0) ((e1 / (d1 * f1)) * flaconLowerR p 1)
        ((d1 * f1) * flaconLowerR p 2) ((d1 * f1 / (e1 * fb1)) * flaconLowerR p 3)
        ((fb1 / (d1 * f1)) * flaconLowerR p 4) (fb1⁻¹ * flaconLowerR p 5) := by
  rw [flaconLower_eq_flaconLowerClosed ha hb hc hd he hf1 he1 hd1 hfb1 hL2 hden1 hden2 hden3]
  ext j
  fin_cases j
  · change flaconLowerClosed p f1 e1 d1 fb1 6 = e1⁻¹ * flaconLowerR p 0
    simp only [flaconLowerClosed, flaconLowerR, of12_6, of6_0]; field_simp
  · change flaconLowerClosed p f1 e1 d1 fb1 7 = (e1 / (d1 * f1)) * flaconLowerR p 1
    simp only [flaconLowerClosed, flaconLowerR, of12_7, of6_1]; field_simp
  · change flaconLowerClosed p f1 e1 d1 fb1 8 = (d1 * f1) * flaconLowerR p 2
    simp only [flaconLowerClosed, flaconLowerR, of12_8, of6_2]; field_simp
  · change flaconLowerClosed p f1 e1 d1 fb1 9 = (d1 * f1 / (e1 * fb1)) * flaconLowerR p 3
    simp only [flaconLowerClosed, flaconLowerR, of12_9, of6_3]; field_simp
  · change flaconLowerClosed p f1 e1 d1 fb1 10 = (fb1 / (d1 * f1)) * flaconLowerR p 4
    simp only [flaconLowerClosed, flaconLowerR, of12_10, of6_4]; field_simp
  · change flaconLowerClosed p f1 e1 d1 fb1 11 = fb1⁻¹ * flaconLowerR p 5
    simp only [flaconLowerClosed, flaconLowerR, of12_11, of6_5]; field_simp

end FlaconSection

end Papers.arxiv_2601_18039
