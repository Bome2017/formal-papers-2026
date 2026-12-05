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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2601_18039.Combinatorics
public import Papers.arxiv_2601_18039.MatrixEmbed
public import Papers.arxiv_2601_18039.Quaternity
public import Papers.arxiv_2601_18039.RationalCorrespondences

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Triple Operations and Explicit Tetrahedron Equations

This module formalizes Sections 9 and 11 of the paper under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) (Section 10 lives in `FlaconOperation.lean`):

1. **Section 9 (`Another triple operation`)**: the `(1,3)` block embedding `embed13`, the
   general triangularity lemma for $c$-upper triangular triple products `A₁₂ B₁₃ C₂₃` and
   `A₂₃ B₁₃ C₁₂`, the Lusztig $R$-matrix `lusztigR`, idempotence $R^2 = \mathrm{Id}$, the six-step
   tetrahedron/sonnet equation `C_+ = C_-` on its Zariski-open domain, and `BirationalEq` of
   their graphs over infinite fields.
2. **Section 11 (`Tetrahedron equations for some particular cases`)**: both the Lusztig flip
   proof via cubical identities (`lusztig_cubic1`, `lusztig_cubic2`,
   `lusztig_evolution1_eq_evolution2`) and the Sergeev $(\alpha)$ flip proof via the $3 \times 3$
   determinant `γ` (`sergeevGamma_eq_det`, `sergeev_evolution1_eq_evolution2`).

## Main declarations

* `Papers.arxiv_2601_18039.embed13`, `isCUpperTriangular_triple12_13_23`,
  `isCUpperTriangular_triple23_13_12`, `lusztigR`, `lusztigR_involutive`,
  `lusztigCPlus_eq_lusztigCMinus`, `lusztig_graph_birationalEq`.
* `Papers.arxiv_2601_18039.lusztig_evolution1_eq_evolution2`,
  `sergeevR`, `sergeevGamma_eq_det`, `sergeev_evolution1_eq_evolution2`.

## Source correspondence

* Section 9 (`bz-wronskians6.tex:2452-2866`): `embed13`, triangularity lemma, `lusztigR`,
  `lusztigCPlus`, `lusztigCMinus`, `lusztigCPlus_eq_lusztigCMinus`, `lusztig_graph_birationalEq`.
* Section 11 (`bz-wronskians6.tex:3066-3318`): `lusztig_cubic1`, `lusztig_cubic2`,
  `lusztig_evolution1_eq_evolution2`, `sergeevR`, `sergeevGamma_eq_det`,
  `sergeev_evolution1_eq_evolution2`.

## Formalization Notes

* Section 9 (`bz-wronskians6.tex:2846-2850`): writes $a_4 a_6$ in place of $a_4 a_5$ in three
  occurrences of the denominator $a_1 a_2 + a_1 a_5 + a_4 a_5$; the true identity `C_+ = C_-`
  holds verbatim with $a_4 a_5$ (`lusztigCMinus_eq`, `lusztigCPlus_eq_lusztigCMinus`).
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open AlgebraicGeometry Matrix

/-! ### 1. Another Triple Operation and Lusztig $R$-Matrix (§9) -/

section LusztigSection

/-- Block embedding `M₁₃` of a $2 \times 2$ matrix into $M_3(R)$ acting on coordinates `(0, 2)`
and fixing coordinate `1` (`L2461–2468`). -/
def embed13 {R : Type*} [Zero R] [One R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![M 0 0, 0, M 0 1; 0, 1, 0; M 1 0, 0, M 1 1]

/-- Definitional formula for `embed13`. -/
theorem embed13_def {R : Type*} [Zero R] [One R] (M : Matrix (Fin 2) (Fin 2) R) :
    embed13 M = !![M 0 0, 0, M 0 1; 0, 1, 0; M 1 0, 0, M 1 1] :=
  rfl

/-- General triangularity lemma (§9.2, `L2470–2472`): if `A, B, C` are $c$-upper triangular
$2 \times 2$ matrices, then `A₁₂ B₁₃ C₂₃` is $c$-upper triangular. -/
theorem isCUpperTriangular_triple12_13_23 {R : Type*} [CommRing R]
    {A B C : Matrix (Fin 2) (Fin 2) R}
    (hA : IsCUpperTriangular A) (hB : IsCUpperTriangular B) (hC : IsCUpperTriangular C) :
    IsCUpperTriangular (phiEmbed 3 0 A * embed13 B * phiEmbed 3 1 C) := by
  have hA11 : A 1 1 = 0 := hA 1 1 (by decide)
  have hB11 : B 1 1 = 0 := hB 1 1 (by decide)
  have hC11 : C 1 1 = 0 := hC 1 1 (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [phiEmbed_def, embed13_def, Matrix.mul_apply, Fin.sum_univ_three,
      hA11, hB11, hC11] at hij ⊢

/-- General triangularity lemma (§9.2, `L2470–2472`): if `A, B, C` are $c$-upper triangular
$2 \times 2$ matrices, then `A₂₃ B₁₃ C₁₂` is $c$-upper triangular. -/
theorem isCUpperTriangular_triple23_13_12 {R : Type*} [CommRing R]
    {A B C : Matrix (Fin 2) (Fin 2) R}
    (hA : IsCUpperTriangular A) (hB : IsCUpperTriangular B) (hC : IsCUpperTriangular C) :
    IsCUpperTriangular (phiEmbed 3 1 A * embed13 B * phiEmbed 3 0 C) := by
  have hA11 : A 1 1 = 0 := hA 1 1 (by decide)
  have hB11 : B 1 1 = 0 := hB 1 1 (by decide)
  have hC11 : C 1 1 = 0 := hC 1 1 (by decide)
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [phiEmbed_def, embed13_def, Matrix.mul_apply, Fin.sum_univ_three,
      hA11, hB11, hC11] at hij ⊢

/-- The single-parameter $c$-upper triangular matrix $A(a) = \begin{pmatrix} a & 1 \\ 1 & 0
\end{pmatrix}$ (`L2475–2480`). -/
def unitAntiMat {R : Type*} [Zero R] [One R] (a : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, 1; 1, 0]

/-- Explicit $3 \times 3$ product `A(a₁)₁₂ A(a₂)₁₃ A(a₃)₂₃` (`L2483–2488`). -/
theorem lusztigTriple12_13_23 {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) :
    phiEmbed 3 0 (unitAntiMat a₁) * embed13 (unitAntiMat a₂) *
        phiEmbed 3 1 (unitAntiMat a₃) =
      !![a₁ * a₂, a₁ + a₃, 1; a₂, 1, 0; 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitAntiMat, phiEmbed_def, embed13_def, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Explicit $3 \times 3$ product `A(a₁)₂₃ A(a₂)₁₃ A(a₃)₁₂` (`L2492–2497`). -/
theorem lusztigTriple23_13_12 {R : Type*} [CommRing R] (a₁ a₂ a₃ : R) :
    phiEmbed 3 1 (unitAntiMat a₁) * embed13 (unitAntiMat a₂) *
        phiEmbed 3 0 (unitAntiMat a₃) =
      !![a₂ * a₃, a₂, 1; a₁ + a₃, 1, 0; 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitAntiMat, phiEmbed_def, embed13_def, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- The Lusztig $R$-matrix `(a₁, a₂, a₃) ↦ (a₂ a₃ / (a₁ + a₃), a₁ + a₃, a₁ a₂ / (a₁ + a₃))`
(`L2515`). -/
def lusztigR {K : Type*} [Field K] (x : Fin 3 → K) : Fin 3 → K :=
  fun i ↦ match i.val with
    | 0 => x 1 * x 2 / (x 0 + x 2)
    | 1 => x 0 + x 2
    | _ => x 0 * x 1 / (x 0 + x 2)

@[simp] theorem lusztigR_0 {K : Type*} [Field K] (x : Fin 3 → K) :
    lusztigR x 0 = x 1 * x 2 / (x 0 + x 2) := rfl
@[simp] theorem lusztigR_1 {K : Type*} [Field K] (x : Fin 3 → K) :
    lusztigR x 1 = x 0 + x 2 := rfl
@[simp] theorem lusztigR_2 {K : Type*} [Field K] (x : Fin 3 → K) :
    lusztigR x 2 = x 0 * x 1 / (x 0 + x 2) := rfl

/-- Characterization of `lusztigR` via equality of triple $3 \times 3$ products (`L2501–2515`). -/
theorem lusztigTriple_eq_iff {K : Type*} [Field K] {x y : Fin 3 → K}
    (hx : x 0 + x 2 ≠ 0) :
    phiEmbed 3 0 (unitAntiMat (x 0)) * embed13 (unitAntiMat (x 1)) *
        phiEmbed 3 1 (unitAntiMat (x 2)) =
      phiEmbed 3 1 (unitAntiMat (y 0)) * embed13 (unitAntiMat (y 1)) *
        phiEmbed 3 0 (unitAntiMat (y 2)) ↔
      y = lusztigR x := by
  rw [lusztigTriple12_13_23, lusztigTriple23_13_12]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    dsimp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h10
    have hy1 : y 1 = x 0 + x 2 := h01.symm
    have hy2 : y 2 = x 0 * x 1 / (x 0 + x 2) := by
      rw [← hy1]
      exact eq_div_of_mul_eq (hy1 ▸ hx) (by linear_combination -h00)
    have hy0 : y 0 = x 1 * x 2 / (x 0 + x 2) := by
      refine eq_div_of_mul_eq hx ?_
      have hy02 : y 0 + y 2 = x 1 := h10.symm
      rw [hy2] at hy02
      have hmul := congrArg (· * (x 0 + x 2)) hy02
      field_simp at hmul
      linear_combination hmul
    ext i
    fin_cases i <;> simp [lusztigR, hy0, hy1, hy2]
  · intro hy
    rw [hy]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lusztigR]
    all_goals field_simp
    ring

/-- Idempotence $R^2 = \mathrm{Id}$ of the Lusztig $R$-matrix whenever $a_1 + a_3 \ne 0$ and
$a_2 \ne 0$ (`L2518`). -/
theorem lusztigR_involutive {K : Type*} [Field K] {x : Fin 3 → K}
    (h02 : x 0 + x 2 ≠ 0) (h1 : x 1 ≠ 0) :
    lusztigR (lusztigR x) = x := by
  have hsum : x 1 * x 2 / (x 0 + x 2) + x 0 * x 1 / (x 0 + x 2) = x 1 := by
    field_simp
    ring
  have hsum' : x 1 * x 2 / (x 0 + x 2) + x 0 * x 1 / (x 0 + x 2) ≠ 0 := by
    rw [hsum]
    exact h1
  ext i
  fin_cases i
  · change (x 0 + x 2) * (x 0 * x 1 / (x 0 + x 2)) /
        (x 1 * x 2 / (x 0 + x 2) + x 0 * x 1 / (x 0 + x 2)) = x 0
    rw [hsum]
    field_simp
  · exact hsum
  · change (x 1 * x 2 / (x 0 + x 2)) * (x 0 + x 2) /
        (x 1 * x 2 / (x 0 + x 2) + x 0 * x 1 / (x 0 + x 2)) = x 2
    rw [hsum]
    field_simp

/-- Swap entries `k` and `k + 1` in `Fin 6 → K` (1-based `L(k + 1)`). -/
def swap6 {K : Type*} (k : Fin 5) (x : Fin 6 → K) : Fin 6 → K :=
  fun i ↦
    if i.val = k.val then x ⟨k.val + 1, by omega⟩
    else if i.val = k.val + 1 then x ⟨k.val, by omega⟩
    else x i

/-- Definitional formula for `swap6`. -/
theorem swap6_def {K : Type*} (k : Fin 5) (x : Fin 6 → K) :
    swap6 k x = fun i ↦
      if i.val = k.val then x ⟨k.val + 1, by omega⟩
      else if i.val = k.val + 1 then x ⟨k.val, by omega⟩
      else x i :=
  rfl

/-- Apply `lusztigR` to coordinates `(i, j, k)` of a vector in `Fin 6 → K`. -/
def lusztigOn {K : Type*} [Field K] (i j k : Fin 6) (x : Fin 6 → K) : Fin 6 → K :=
  let y := lusztigR (fun t : Fin 3 ↦ match t.val with | 0 => x i | 1 => x j | _ => x k)
  fun m ↦ if m = i then y 0 else if m = j then y 1 else if m = k then y 2 else x m

/-- $C_{++} = L(1) L(4) R(134) R(234)$ (`L2597`). -/
def lusztigCPlusPlus {K : Type*} [Field K] (x : Fin 6 → K) : Fin 6 → K :=
  swap6 3 (swap6 0 (lusztigOn 1 2 3 (lusztigOn 3 4 5 x)))

/-- $C_{+-} = L(3) R(123) R(124)$ (`L2654`). -/
def lusztigCPlusMinus {K : Type*} [Field K] (x : Fin 6 → K) : Fin 6 → K :=
  swap6 2 (lusztigOn 3 4 5 (lusztigOn 1 2 3 x))

/-- Left-hand side $C_+ = C_{+-} C_{++}$ of the §9 sonnet equation (`L2671`). -/
def lusztigCPlus {K : Type*} [Field K] (x : Fin 6 → K) : Fin 6 → K :=
  lusztigCPlusMinus (lusztigCPlusPlus x)

/-- $C_{-+} = R(124) R(123) L(3)$ (`L2768`). -/
def lusztigCMinusPlus {K : Type*} [Field K] (x : Fin 6 → K) : Fin 6 → K :=
  lusztigOn 2 3 4 (lusztigOn 0 1 2 (swap6 2 x))

/-- $C_{--} = R(234) R(134) L(5) L(2)$ (`L2822`). -/
def lusztigCMinusMinus {K : Type*} [Field K] (x : Fin 6 → K) : Fin 6 → K :=
  lusztigOn 0 1 2 (lusztigOn 2 3 4 (swap6 4 (swap6 1 x)))

/-- Right-hand side $C_- = C_{--} C_{-+}$ of the §9 sonnet equation (`L2837`). -/
def lusztigCMinus {K : Type*} [Field K] (x : Fin 6 → K) : Fin 6 → K :=
  lusztigCMinusMinus (lusztigCMinusPlus x)

/-- Construct a length-6 vector from explicit scalar coordinates. -/
def of6 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) : Fin 6 → α :=
  fun i ↦ match i.val with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5

/-- Definitional formula for `of6`. -/
theorem of6_def {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    of6 x0 x1 x2 x3 x4 x5 = fun i ↦ match i.val with
      | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | _ => x5 :=
  rfl

@[simp] theorem of6_0 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    of6 x0 x1 x2 x3 x4 x5 0 = x0 := rfl
@[simp] theorem of6_1 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    of6 x0 x1 x2 x3 x4 x5 1 = x1 := rfl
@[simp] theorem of6_2 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    of6 x0 x1 x2 x3 x4 x5 2 = x2 := rfl
@[simp] theorem of6_3 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    of6 x0 x1 x2 x3 x4 x5 3 = x3 := rfl
@[simp] theorem of6_4 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    of6 x0 x1 x2 x3 x4 x5 4 = x4 := rfl
@[simp] theorem of6_5 {α : Type*} (x0 x1 x2 x3 x4 x5 : α) :
    of6 x0 x1 x2 x3 x4 x5 5 = x5 := rfl

private lemma lusztigOn012_of6 {K : Type*} [Field K] (x0 x1 x2 x3 x4 x5 : K) :
    lusztigOn 0 1 2 (of6 x0 x1 x2 x3 x4 x5) =
      of6 (x1 * x2 / (x0 + x2)) (x0 + x2) (x0 * x1 / (x0 + x2)) x3 x4 x5 := by
  ext i; fin_cases i <;> rfl

private lemma lusztigOn123_of6 {K : Type*} [Field K] (x0 x1 x2 x3 x4 x5 : K) :
    lusztigOn 1 2 3 (of6 x0 x1 x2 x3 x4 x5) =
      of6 x0 (x2 * x3 / (x1 + x3)) (x1 + x3) (x1 * x2 / (x1 + x3)) x4 x5 := by
  ext i; fin_cases i <;> rfl

private lemma lusztigOn234_of6 {K : Type*} [Field K] (x0 x1 x2 x3 x4 x5 : K) :
    lusztigOn 2 3 4 (of6 x0 x1 x2 x3 x4 x5) =
      of6 x0 x1 (x3 * x4 / (x2 + x4)) (x2 + x4) (x2 * x3 / (x2 + x4)) x5 := by
  ext i; fin_cases i <;> rfl

private lemma lusztigOn345_of6 {K : Type*} [Field K] (x0 x1 x2 x3 x4 x5 : K) :
    lusztigOn 3 4 5 (of6 x0 x1 x2 x3 x4 x5) =
      of6 x0 x1 x2 (x4 * x5 / (x3 + x5)) (x3 + x5) (x3 * x4 / (x3 + x5)) := by
  ext i; fin_cases i <;> rfl

private lemma swap6_2_of6 {K : Type*} (x0 x1 x2 x3 x4 x5 : K) :
    swap6 2 (of6 x0 x1 x2 x3 x4 x5) = of6 x0 x1 x3 x2 x4 x5 := by
  ext i; fin_cases i <;> rfl

private lemma swap6_14_of6 {K : Type*} (x0 x1 x2 x3 x4 x5 : K) :
    swap6 4 (swap6 1 (of6 x0 x1 x2 x3 x4 x5)) = of6 x0 x2 x1 x3 x5 x4 := by
  ext i; fin_cases i <;> rfl

private lemma swap6_03_of6 {K : Type*} (x0 x1 x2 x3 x4 x5 : K) :
    swap6 3 (swap6 0 (of6 x0 x1 x2 x3 x4 x5)) = of6 x1 x0 x2 x4 x3 x5 := by
  ext i; fin_cases i <;> rfl

private lemma lusztig_cubic_id1 {R : Type*} [CommRing R] (a₁ a₂ a₄ a₅ a₆ : R) :
    a₁ * a₂ * a₄ + a₁ * a₂ * a₆ + a₁ * a₅ * a₆ + a₁ * a₄ * a₅ + a₄ * a₄ * a₅ +
        a₄ * a₅ * a₆ =
      (a₄ + a₆) * (a₁ * a₂ + a₁ * a₅ + a₄ * a₅) := by
  ring

private lemma lusztig_cubic_id2 {R : Type*} [CommRing R] (a₁ a₂ a₄ a₅ a₆ : R) :
    a₁ * a₂ * a₄ + a₂ * a₄ * a₄ + a₂ * a₄ * a₆ + a₁ * a₂ * a₆ + a₁ * a₅ * a₆ +
        a₄ * a₅ * a₆ =
      (a₁ + a₄) * (a₂ * a₄ + a₂ * a₆ + a₅ * a₆) := by
  ring

/-- Explicit rational formula for `lusztigCPlusPlus` (`L2601–2608`). -/
theorem lusztigCPlusPlus_eq {K : Type*} [Field K] {x : Fin 6 → K}
    (h35 : x 3 + x 5 ≠ 0) (hD1 : x 1 * x 3 + x 1 * x 5 + x 4 * x 5 ≠ 0) :
    lusztigCPlusPlus x =
      of6 (x 2 * x 4 * x 5 / (x 1 * x 3 + x 1 * x 5 + x 4 * x 5))
        (x 0)
        ((x 1 * x 3 + x 1 * x 5 + x 4 * x 5) / (x 3 + x 5))
        (x 3 + x 5)
        (x 1 * x 2 * (x 3 + x 5) / (x 1 * x 3 + x 1 * x 5 + x 4 * x 5))
        (x 3 * x 4 / (x 3 + x 5)) := by
  set S35 := x 3 + x 5
  set D1 := x 1 * x 3 + x 1 * x 5 + x 4 * x 5
  have hS35 : S35 ≠ 0 := h35
  have hD1' : D1 ≠ 0 := hD1
  have hd : x 1 + x 4 * x 5 / S35 = D1 / S35 := by
    calc
      x 1 + x 4 * x 5 / S35 = (x 1 * S35 + x 4 * x 5) / S35 := by field_simp
      _ = D1 / S35 := by congr 1; dsimp only [S35, D1]; ring
  have hd_ne : x 1 + x 4 * x 5 / S35 ≠ 0 := by
    rw [hd]
    exact div_ne_zero hD1' hS35
  have hs1 : lusztigOn 3 4 5 x =
      of6 (x 0) (x 1) (x 2) (x 4 * x 5 / S35) S35 (x 3 * x 4 / S35) := by
    ext i; fin_cases i <;> rfl
  rw [lusztigCPlusPlus, hs1, lusztigOn123_of6, swap6_03_of6]
  ext i
  fin_cases i
  · dsimp only [of6]; rw [hd]; field_simp
  · rfl
  · dsimp only [of6]; exact hd
  · rfl
  · dsimp only [of6]; rw [hd]; field_simp
  · rfl

/-- Explicit rational formula for the LHS `lusztigCPlus` (`L2675–2686`). -/
theorem lusztigCPlus_eq {K : Type*} [Field K] {x : Fin 6 → K}
    (h35 : x 3 + x 5 ≠ 0) (hL1 : x 0 + x 3 + x 5 ≠ 0)
    (hD1 : x 1 * x 3 + x 1 * x 5 + x 4 * x 5 ≠ 0)
    (hD2 : x 0 * x 1 + x 0 * x 4 + x 3 * x 4 ≠ 0) :
    lusztigCPlus x =
      of6 (x 2 * x 4 * x 5 / (x 1 * x 3 + x 1 * x 5 + x 4 * x 5))
        ((x 1 * x 3 + x 1 * x 5 + x 4 * x 5) / (x 0 + x 3 + x 5))
        (x 1 * x 2 * x 3 * x 4 * (x 0 + x 3 + x 5) /
          ((x 0 * x 1 + x 0 * x 4 + x 3 * x 4) * (x 1 * x 3 + x 1 * x 5 + x 4 * x 5)))
        (x 0 + x 3 + x 5)
        ((x 0 * x 1 + x 0 * x 4 + x 3 * x 4) / (x 0 + x 3 + x 5))
        (x 0 * x 1 * x 2 / (x 0 * x 1 + x 0 * x 4 + x 3 * x 4)) := by
  set S35 := x 3 + x 5
  set L1 := x 0 + x 3 + x 5
  set D1 := x 1 * x 3 + x 1 * x 5 + x 4 * x 5
  set D2 := x 0 * x 1 + x 0 * x 4 + x 3 * x 4
  have hS35 : S35 ≠ 0 := h35
  have hL1' : L1 ≠ 0 := hL1
  have hD1' : D1 ≠ 0 := hD1
  have hD2' : D2 ≠ 0 := hD2
  have hs13 : x 0 + S35 = L1 := by dsimp only [S35, L1]; ring
  have hs13_ne : x 0 + S35 ≠ 0 := hs13 ▸ hL1'
  have hs35 : x 0 * (D1 / S35) / L1 + x 3 * x 4 / S35 = D2 / L1 := by
    calc
      x 0 * (D1 / S35) / L1 + x 3 * x 4 / S35 =
          (x 0 * D1 + x 3 * x 4 * L1) / (S35 * L1) := by field_simp
      _ = (S35 * D2) / (S35 * L1) := by congr 1; dsimp only [S35, L1, D1, D2]; ring
      _ = D2 / L1 := by field_simp
  have hs35_ne : x 0 * (D1 / S35) / L1 + x 3 * x 4 / S35 ≠ 0 := by
    rw [hs35]; exact div_ne_zero hD2' hL1'
  have hcpp := lusztigCPlusPlus_eq h35 hD1
  have hstep : lusztigCPlusMinus (lusztigCPlusPlus x) =
      lusztigCPlusMinus (of6 (x 2 * x 4 * x 5 / D1) (x 0) (D1 / S35) S35
        (x 1 * x 2 * S35 / D1) (x 3 * x 4 / S35)) :=
    congrArg lusztigCPlusMinus hcpp
  rw [lusztigCPlus, hstep, lusztigCPlusMinus, lusztigOn123_of6, hs13, lusztigOn345_of6, swap6_2_of6]
  ext i
  fin_cases i
  · rfl
  · dsimp only [of6]; field_simp
  · dsimp only [of6]; rw [hs35]; field_simp
  · rfl
  · dsimp only [of6]; exact hs35
  · dsimp only [of6]; rw [hs35]; field_simp

/-- Explicit rational formula for `lusztigCMinusPlus` (`L2772–2777`). -/
theorem lusztigCMinusPlus_eq {K : Type*} [Field K] {x : Fin 6 → K}
    (h03 : x 0 + x 3 ≠ 0) (hD2 : x 0 * x 1 + x 0 * x 4 + x 3 * x 4 ≠ 0) :
    lusztigCMinusPlus x =
      of6 (x 1 * x 3 / (x 0 + x 3))
        (x 0 + x 3)
        (x 2 * x 4 * (x 0 + x 3) / (x 0 * x 1 + x 0 * x 4 + x 3 * x 4))
        ((x 0 * x 1 + x 0 * x 4 + x 3 * x 4) / (x 0 + x 3))
        (x 0 * x 1 * x 2 / (x 0 * x 1 + x 0 * x 4 + x 3 * x 4))
        (x 5) := by
  set S03 := x 0 + x 3
  set D2 := x 0 * x 1 + x 0 * x 4 + x 3 * x 4
  have hS03 : S03 ≠ 0 := h03
  have hD2' : D2 ≠ 0 := hD2
  have hd : x 0 * x 1 / S03 + x 4 = D2 / S03 := by
    calc
      x 0 * x 1 / S03 + x 4 = (x 0 * x 1 + x 4 * S03) / S03 := by field_simp
      _ = D2 / S03 := by congr 1; dsimp only [S03, D2]; ring
  have hd_ne : x 0 * x 1 / S03 + x 4 ≠ 0 := by
    rw [hd]; exact div_ne_zero hD2' hS03
  have hs1 : lusztigOn 0 1 2 (swap6 2 x) =
      of6 (x 1 * x 3 / S03) S03 (x 0 * x 1 / S03) (x 2) (x 4) (x 5) := by
    ext i; fin_cases i <;> rfl
  rw [lusztigCMinusPlus, hs1, lusztigOn234_of6]
  ext i
  fin_cases i
  · rfl
  · rfl
  · dsimp only [of6]; rw [hd]; field_simp
  · dsimp only [of6]; exact hd
  · dsimp only [of6]; rw [hd]; field_simp
  · rfl

/-- Explicit rational formula for the RHS `lusztigCMinus` (`L2837–2864`, correcting the
$a_4 a_6$ typo at `L2846–2850` to $a_4 a_5$). -/
theorem lusztigCMinus_eq {K : Type*} [Field K] {x : Fin 6 → K}
    (h03 : x 0 + x 3 ≠ 0) (hL1 : x 0 + x 3 + x 5 ≠ 0)
    (hD1 : x 1 * x 3 + x 1 * x 5 + x 4 * x 5 ≠ 0)
    (hD2 : x 0 * x 1 + x 0 * x 4 + x 3 * x 4 ≠ 0) :
    lusztigCMinus x =
      of6 (x 2 * x 4 * x 5 / (x 1 * x 3 + x 1 * x 5 + x 4 * x 5))
        ((x 1 * x 3 + x 1 * x 5 + x 4 * x 5) / (x 0 + x 3 + x 5))
        (x 1 * x 2 * x 3 * x 4 * (x 0 + x 3 + x 5) /
          ((x 0 * x 1 + x 0 * x 4 + x 3 * x 4) * (x 1 * x 3 + x 1 * x 5 + x 4 * x 5)))
        (x 0 + x 3 + x 5)
        ((x 0 * x 1 + x 0 * x 4 + x 3 * x 4) / (x 0 + x 3 + x 5))
        (x 0 * x 1 * x 2 / (x 0 * x 1 + x 0 * x 4 + x 3 * x 4)) := by
  set S03 := x 0 + x 3
  set L1 := x 0 + x 3 + x 5
  set D1 := x 1 * x 3 + x 1 * x 5 + x 4 * x 5
  set D2 := x 0 * x 1 + x 0 * x 4 + x 3 * x 4
  have hS03 : S03 ≠ 0 := h03
  have hL1' : L1 ≠ 0 := hL1
  have hD1' : D1 ≠ 0 := hD1
  have hD2' : D2 ≠ 0 := hD2
  have hs25 : S03 + x 5 = L1 := rfl
  have hd1 : x 1 * x 3 / S03 + (D2 / S03) * x 5 / L1 = D1 / L1 := by
    calc
      x 1 * x 3 / S03 + (D2 / S03) * x 5 / L1 =
          (x 1 * x 3 * L1 + D2 * x 5) / (S03 * L1) := by field_simp
      _ = (S03 * D1) / (S03 * L1) := by congr 1; dsimp only [S03, L1, D1, D2]; ring
      _ = D1 / L1 := by field_simp
  have hd1_ne : x 1 * x 3 / S03 + (D2 / S03) * x 5 / L1 ≠ 0 := by
    rw [hd1]; exact div_ne_zero hD1' hL1'
  have hcmp := lusztigCMinusPlus_eq h03 hD2
  have hstep : lusztigCMinusMinus (lusztigCMinusPlus x) =
      lusztigCMinusMinus (of6 (x 1 * x 3 / S03) S03 (x 2 * x 4 * S03 / D2)
        (D2 / S03) (x 0 * x 1 * x 2 / D2) (x 5)) :=
    congrArg lusztigCMinusMinus hcmp
  rw [lusztigCMinus, hstep, lusztigCMinusMinus, swap6_14_of6, lusztigOn234_of6, hs25,
    lusztigOn012_of6]
  ext i
  fin_cases i
  · dsimp only [of6]; rw [hd1]; field_simp
  · dsimp only [of6]; exact hd1
  · dsimp only [of6]; rw [hd1]; field_simp
  · rfl
  · dsimp only [of6]; field_simp
  · rfl

/-- **Theorem (§9 Sonnet Equation, `L2866`)**: on the Zariski-open locus where all intermediate
denominators do not vanish, `lusztigCPlus x = lusztigCMinus x`. -/
theorem lusztigCPlus_eq_lusztigCMinus {K : Type*} [Field K] {x : Fin 6 → K}
    (h03 : x 0 + x 3 ≠ 0) (h35 : x 3 + x 5 ≠ 0) (hL1 : x 0 + x 3 + x 5 ≠ 0)
    (hD1 : x 1 * x 3 + x 1 * x 5 + x 4 * x 5 ≠ 0)
    (hD2 : x 0 * x 1 + x 0 * x 4 + x 3 * x 4 ≠ 0) :
    lusztigCPlus x = lusztigCMinus x :=
  (lusztigCPlus_eq h35 hL1 hD1 hD2).trans (lusztigCMinus_eq h03 hL1 hD1 hD2).symm

/-- Open regularity domain for `lusztigCPlus` in $\mathbb{A}^6$. -/
def lusztigPlusDom (K : Type*) [Field K] : Set (Fin 6 → K) :=
  {x | x 3 + x 5 ≠ 0 ∧ x 0 + x 3 + x 5 ≠ 0 ∧
    x 1 * x 3 + x 1 * x 5 + x 4 * x 5 ≠ 0 ∧
    x 0 * x 1 + x 0 * x 4 + x 3 * x 4 ≠ 0}

/-- Open regularity domain for `lusztigCMinus` in $\mathbb{A}^6$. -/
def lusztigMinusDom (K : Type*) [Field K] : Set (Fin 6 → K) :=
  {x | x 0 + x 3 ≠ 0 ∧ x 0 + x 3 + x 5 ≠ 0 ∧
    x 1 * x 3 + x 1 * x 5 + x 4 * x 5 ≠ 0 ∧
    x 0 * x 1 + x 0 * x 4 + x 3 * x 4 ≠ 0}

/-- Coordinate equivalence between `(Fin 6 → K) × (Fin 6 → K)` and `Fin 12 → K`. -/
def pair6Equiv (K : Type*) : ((Fin 6 → K) × (Fin 6 → K)) ≃ (Fin 12 → K) where
  toFun p i := if h : i.val < 6 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 6, by omega⟩
  invFun x := (fun i ↦ x ⟨i.val, by omega⟩, fun i ↦ x ⟨6 + i.val, by omega⟩)
  left_inv p := by ext i <;> simp
  right_inv x := by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · exact congrArg x (Fin.ext (by dsimp; omega))

private noncomputable def lusztigOutNum (K : Type*) [Field K] :
    Fin 12 → MvPolynomial (Fin 6) K :=
  let X := MvPolynomial.X (R := K)
  fun i ↦
    let D1 := X 1 * X 3 + X 1 * X 5 + X 4 * X 5
    let D2 := X 0 * X 1 + X 0 * X 4 + X 3 * X 4
    let L1 := X 0 + X 3 + X 5
    if h : i.val < 6 then X ⟨i.val, h⟩
    else of6 (X 2 * X 4 * X 5) D1 (X 1 * X 2 * X 3 * X 4 * L1) L1 D2 (X 0 * X 1 * X 2)
      ⟨i.val - 6, by omega⟩

private noncomputable def lusztigOutDen (K : Type*) [Field K] :
    Fin 12 → MvPolynomial (Fin 6) K :=
  let X := MvPolynomial.X (R := K)
  fun i ↦
    let D1 := X 1 * X 3 + X 1 * X 5 + X 4 * X 5
    let D2 := X 0 * X 1 + X 0 * X 4 + X 3 * X 4
    let L1 := X 0 + X 3 + X 5
    if _ : i.val < 6 then 1
    else of6 D1 L1 (D2 * D1) 1 L1 D2 ⟨i.val - 6, by omega⟩

private lemma exists_lusztig_common_pt (K : Type*) [Field K] [Infinite K] :
    ∃ x ∈ lusztigPlusDom K ∩ lusztigMinusDom K, True := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, -1, -2} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rcases ht with ⟨ht0, ht1, ht2⟩
  refine ⟨of6 1 1 1 t 1 1, ?_, trivial⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [of6_0, of6_1, of6_3, of6_4, of6_5] <;>
    intro h
  · exact ht1 (by linear_combination h)
  · exact ht2 (by linear_combination h)
  · exact ht2 (by linear_combination h)
  · exact ht2 (by linear_combination h)
  · exact ht1 (by linear_combination h)
  · exact ht2 (by linear_combination h)
  · exact ht2 (by linear_combination h)
  · exact ht2 (by linear_combination h)

/-- The graphs of `lusztigCPlus` and `lusztigCMinus` over their open domains coincide birationally
(`BirationalEq`) in $\mathbb{A}^{12}_K$ over any infinite field `K`. -/
theorem lusztig_graph_birationalEq (K : Type*) [Field K] [Infinite K] :
    BirationalEq K
      (pair6Equiv K '' {p : (Fin 6 → K) × (Fin 6 → K) |
        p.1 ∈ lusztigPlusDom K ∧ p.2 = lusztigCPlus p.1})
      (pair6Equiv K '' {p : (Fin 6 → K) × (Fin 6 → K) |
        p.1 ∈ lusztigMinusDom K ∧ p.2 = lusztigCMinus p.1}) := by
  let S₁ := pair6Equiv K '' {p : (Fin 6 → K) × (Fin 6 → K) |
    p.1 ∈ lusztigPlusDom K ∧ p.2 = lusztigCPlus p.1}
  let S₂ := pair6Equiv K '' {p : (Fin 6 → K) × (Fin 6 → K) |
    p.1 ∈ lusztigMinusDom K ∧ p.2 = lusztigCMinus p.1}
  let U : Set (Fin 12 → K) :=
    {z | z 0 + z 3 ≠ 0 ∧ z 3 + z 5 ≠ 0 ∧ z 0 + z 3 + z 5 ≠ 0 ∧
      z 1 * z 3 + z 1 * z 5 + z 4 * z 5 ≠ 0 ∧
      z 0 * z 1 + z 0 * z 4 + z 3 * z 4 ≠ 0}
  let X12 := MvPolynomial.X (R := K) (σ := Fin 12)
  have hU_open : @IsOpen (Fin 12 → K) (affineZariskiTopology K (Fin 12)) U := by
    refine AlgebraicGeometry.isOpen_affineZariski_iff.2 ⟨Ideal.span
      {(X12 0 + X12 3) * (X12 3 + X12 5) * (X12 0 + X12 3 + X12 5) *
        (X12 1 * X12 3 + X12 1 * X12 5 + X12 4 * X12 5) *
        (X12 0 * X12 1 + X12 0 * X12 4 + X12 3 * X12 4)}, ?_⟩
    ext z
    simp [U, MvPolynomial.zeroLocus_span, X12, mul_eq_zero]; tauto
  have hplus_open : @IsOpen (Fin 6 → K) (affineZariskiTopology K (Fin 6))
      (lusztigPlusDom K) := by
    let X6 := MvPolynomial.X (R := K) (σ := Fin 6)
    refine AlgebraicGeometry.isOpen_affineZariski_iff.2 ⟨Ideal.span
      {(X6 3 + X6 5) * (X6 0 + X6 3 + X6 5) *
        (X6 1 * X6 3 + X6 1 * X6 5 + X6 4 * X6 5) *
        (X6 0 * X6 1 + X6 0 * X6 4 + X6 3 * X6 4)}, ?_⟩
    ext z
    simp [lusztigPlusDom, MvPolynomial.zeroLocus_span, X6, mul_eq_zero]; tauto
  have hminus_open : @IsOpen (Fin 6 → K) (affineZariskiTopology K (Fin 6))
      (lusztigMinusDom K) := by
    let X6 := MvPolynomial.X (R := K) (σ := Fin 6)
    refine AlgebraicGeometry.isOpen_affineZariski_iff.2 ⟨Ideal.span
      {(X6 0 + X6 3) * (X6 0 + X6 3 + X6 5) *
        (X6 1 * X6 3 + X6 1 * X6 5 + X6 4 * X6 5) *
        (X6 0 * X6 1 + X6 0 * X6 4 + X6 3 * X6 4)}, ?_⟩
    ext z
    simp [lusztigMinusDom, MvPolynomial.zeroLocus_span, X6, mul_eq_zero]; tauto
  obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, -⟩ := exists_lusztig_common_pt K
  have hplus_irr : @IsIrreducible (Fin 6 → K) (affineZariskiTopology K (Fin 6))
      (lusztigPlusDom K) :=
    AlgebraicGeometry.isIrreducible_affineZariski_open_nonempty hplus_open ⟨x₀, hx₀1⟩
  have hminus_irr : @IsIrreducible (Fin 6 → K) (affineZariskiTopology K (Fin 6))
      (lusztigMinusDom K) :=
    AlgebraicGeometry.isIrreducible_affineZariski_open_nonempty hminus_open ⟨x₀, hx₀2⟩
  have hQ_plus : ∀ u ∈ lusztigPlusDom K, ∀ i : Fin 12,
      MvPolynomial.aeval u (lusztigOutDen K i) ≠ 0 := by
    intro u ⟨_, hu2, hu3, hu4⟩ i
    fin_cases i
    · simp [lusztigOutDen]
    · simp [lusztigOutDen]
    · simp [lusztigOutDen]
    · simp [lusztigOutDen]
    · simp [lusztigOutDen]
    · simp [lusztigOutDen]
    · simpa [lusztigOutDen, of6] using hu3
    · simpa [lusztigOutDen, of6] using hu2
    · simpa [lusztigOutDen, of6] using mul_ne_zero hu4 hu3
    · simp [lusztigOutDen, of6]
    · simpa [lusztigOutDen, of6] using hu2
    · simpa [lusztigOutDen, of6] using hu4
  have hQ_minus : ∀ u ∈ lusztigMinusDom K, ∀ i : Fin 12,
      MvPolynomial.aeval u (lusztigOutDen K i) ≠ 0 := by
    intro u ⟨_, hu2, hu3, hu4⟩ i
    fin_cases i
    · simp [lusztigOutDen]
    · simp [lusztigOutDen]
    · simp [lusztigOutDen]
    · simp [lusztigOutDen]
    · simp [lusztigOutDen]
    · simp [lusztigOutDen]
    · simpa [lusztigOutDen, of6] using hu3
    · simpa [lusztigOutDen, of6] using hu2
    · simpa [lusztigOutDen, of6] using mul_ne_zero hu4 hu3
    · simp [lusztigOutDen, of6]
    · simpa [lusztigOutDen, of6] using hu2
    · simpa [lusztigOutDen, of6] using hu4
  have hS1_img : S₁ = (fun u i ↦ MvPolynomial.aeval u (lusztigOutNum K i) /
      MvPolynomial.aeval u (lusztigOutDen K i)) '' lusztigPlusDom K := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      dsimp only at hx hy
      refine ⟨x, hx, ?_⟩
      rw [hy, lusztigCPlus_eq hx.1 hx.2.1 hx.2.2.1 hx.2.2.2]
      ext i
      fin_cases i <;> simp [pair6Equiv, lusztigOutNum, lusztigOutDen, of6]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(x, lusztigCPlus x), ⟨hx, rfl⟩, ?_⟩
      rw [lusztigCPlus_eq hx.1 hx.2.1 hx.2.2.1 hx.2.2.2]
      ext i
      fin_cases i <;> simp [pair6Equiv, lusztigOutNum, lusztigOutDen, of6]
  have hS2_img : S₂ = (fun u i ↦ MvPolynomial.aeval u (lusztigOutNum K i) /
      MvPolynomial.aeval u (lusztigOutDen K i)) '' lusztigMinusDom K := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      dsimp only at hx hy
      refine ⟨x, hx, ?_⟩
      rw [hy, lusztigCMinus_eq hx.1 hx.2.1 hx.2.2.1 hx.2.2.2]
      ext i
      fin_cases i <;> simp [pair6Equiv, lusztigOutNum, lusztigOutDen, of6]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(x, lusztigCMinus x), ⟨hx, rfl⟩, ?_⟩
      rw [lusztigCMinus_eq hx.1 hx.2.1 hx.2.2.1 hx.2.2.2]
      ext i
      fin_cases i <;> simp [pair6Equiv, lusztigOutNum, lusztigOutDen, of6]
  have hS1_irr : @IsIrreducible (Fin 12 → K) (affineZariskiTopology K (Fin 12)) S₁ := by
    rw [hS1_img]
    exact AlgebraicGeometry.isIrreducible_affineZariski_image_rat
      (lusztigOutNum K) (lusztigOutDen K) hplus_irr hQ_plus
  have hS2_irr : @IsIrreducible (Fin 12 → K) (affineZariskiTopology K (Fin 12)) S₂ := by
    rw [hS2_img]
    exact AlgebraicGeometry.isIrreducible_affineZariski_image_rat
      (lusztigOutNum K) (lusztigOutDen K) hminus_irr hQ_minus
  have heq : S₁ ∩ U = S₂ ∩ U := by
    ext z
    constructor
    · rintro ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, hzU⟩
      dsimp only at hx hy
      have hx0 : x 0 + x 3 ≠ 0 := hzU.1
      have hx_minus : x ∈ lusztigMinusDom K := ⟨hx0, hx.2.1, hx.2.2.1, hx.2.2.2⟩
      refine ⟨⟨(x, lusztigCMinus x), ⟨hx_minus, rfl⟩, ?_⟩, hzU⟩
      rw [hy, lusztigCPlus_eq_lusztigCMinus hx0 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2]
    · rintro ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, hzU⟩
      dsimp only at hx hy
      have hx35 : x 3 + x 5 ≠ 0 := hzU.2.1
      have hx_plus : x ∈ lusztigPlusDom K := ⟨hx35, hx.2.1, hx.2.2.1, hx.2.2.2⟩
      refine ⟨⟨(x, lusztigCPlus x), ⟨hx_plus, rfl⟩, ?_⟩, hzU⟩
      rw [hy, ← lusztigCPlus_eq_lusztigCMinus hx.1 hx35 hx.2.1 hx.2.2.1 hx.2.2.2]
  have hne1 : (S₁ ∩ U).Nonempty := by
    refine ⟨pair6Equiv K (x₀, lusztigCPlus x₀), ⟨(x₀, lusztigCPlus x₀), ⟨hx₀1, rfl⟩, rfl⟩, ?_⟩
    exact ⟨hx₀2.1, hx₀1.1, hx₀1.2.1, hx₀1.2.2.1, hx₀1.2.2.2⟩
  have hne2 : (S₂ ∩ U).Nonempty := heq ▸ hne1
  have hd1 : S₁ ⊆ MvPolynomial.zariskiClosure K (S₁ ∩ U) := by
    let _ : TopologicalSpace (Fin 12 → K) := affineZariskiTopology K (Fin 12)
    rw [← AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure]
    intro z hz
    rw [mem_closure_iff]
    intro O hO hzO
    obtain ⟨w, hwS, hwO, hwU⟩ := hS1_irr.isPreirreducible O U hO hU_open ⟨z, hz, hzO⟩ hne1
    exact ⟨w, hwO, hwS, hwU⟩
  have hd2 : S₂ ⊆ MvPolynomial.zariskiClosure K (S₂ ∩ U) := by
    let _ : TopologicalSpace (Fin 12 → K) := affineZariskiTopology K (Fin 12)
    rw [← AlgebraicGeometry.closure_affineZariski_eq_zariskiClosure]
    intro z hz
    rw [mem_closure_iff]
    intro O hO hzO
    obtain ⟨w, hwS, hwO, hwU⟩ := hS2_irr.isPreirreducible O U hO hU_open ⟨z, hz, hzO⟩ hne2
    exact ⟨w, hwO, hwS, hwU⟩
  exact ⟨U, hU_open, heq, hd1, hd2⟩

/-- Generic nonzero open graph of the Lusztig $R$-matrix in $\mathbb{A}^3_K \times \mathbb{A}^3_K$
(`§9.4`). -/
def lusztigROpen (K : Type*) [Field K] : Set ((Fin 3 → K) × (Fin 3 → K)) :=
  {p | (∀ i, p.1 i ≠ 0) ∧ (∀ i, p.2 i ≠ 0) ∧ p.1 0 + p.1 2 ≠ 0 ∧ p.2 = lusztigR p.1}

/-- Graph of the upper Lusztig sonnet map `lusztigCPlus` on `lusztigPlusDom K` (`§9.5`). -/
def lusztigCPlusGraph (K : Type*) [Field K] : Set ((Fin 6 → K) × (Fin 6 → K)) :=
  {p | p.1 ∈ lusztigPlusDom K ∧ p.2 = lusztigCPlus p.1}

/-- Graph of the lower Lusztig sonnet map `lusztigCMinus` on `lusztigMinusDom K` (`§9.8`). -/
def lusztigCMinusGraph (K : Type*) [Field K] : Set ((Fin 6 → K) × (Fin 6 → K)) :=
  {p | p.1 ∈ lusztigMinusDom K ∧ p.2 = lusztigCMinus p.1}

/-- Over any infinite field `K`, `lusztigROpen K` is a good affine correspondence. -/
theorem isGoodAffineCorr_lusztigROpen (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (lusztigROpen K) := by
  let X := MvPolynomial.X (R := K) (σ := Fin 3)
  let U : Set (Fin 3 → K) := {x | (∀ i, x i ≠ 0) ∧ x 0 + x 2 ≠ 0}
  have hU_open : @IsOpen (Fin 3 → K) (affineZariskiTopology K (Fin 3)) U := by
    convert isOpen_affineZariski_aeval_ne_zero ((∏ i : Fin 3, X i) * (X 0 + X 2)) using 1
    ext x; simp [U, X, Finset.prod_ne_zero_iff]
  obtain ⟨t, ht⟩ := by
    classical
    exact Infinite.exists_notMem_finset ({0, -1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rcases ht with ⟨ht0, ht1⟩
  have htp : t + 1 ≠ 0 := fun h ↦ ht1 (by linear_combination h)
  have hU_ne : U.Nonempty := by
    let x₀ : Fin 3 → K := ![t, 1, 1]
    refine ⟨x₀, fun i ↦ by fin_cases i <;> simp [x₀, ht0], ?_⟩
    simpa [x₀] using htp
  have hfwd : ∀ x ∈ U, (x, lusztigR x) ∈ lusztigROpen K := by
    rintro x ⟨hx, h02⟩
    refine ⟨hx, fun i ↦ ?_, h02, rfl⟩
    fin_cases i
    · exact div_ne_zero (mul_ne_zero (hx 1) (hx 2)) h02
    · exact h02
    · exact div_ne_zero (mul_ne_zero (hx 0) (hx 1)) h02
  refine ⟨⟨U, hU_open, hU_ne, fun x hx ↦ ⟨(x, lusztigR x), hfwd x hx, rfl⟩⟩,
    ⟨U, hU_open, hU_ne, fun y hy ↦ ?_⟩⟩
  refine ⟨(lusztigR y, y), ⟨(hfwd y hy).2.1, hy.1, ?_, (lusztigR_involutive hy.2 (hy.1 1)).symm⟩,
    rfl⟩
  change lusztigR y 0 + lusztigR y 2 ≠ 0
  have h02 := hy.2
  rw [show lusztigR y 0 + lusztigR y 2 = y 1 by
    simp only [lusztigR_0, lusztigR_2]; field_simp; ring]
  exact hy.1 1

private lemma lusztig_back_mem_and_eq {K : Type*} [Field K] {y : Fin 6 → K}
    (hy : ∀ i, y i ≠ 0) (hy02 : y 0 + y 2 ≠ 0) (hy25 : y 2 + y 5 ≠ 0)
    (hL1 : y 0 + y 2 + y 5 ≠ 0) (hD1 : y 1 * y 2 + y 1 * y 5 + y 4 * y 5 ≠ 0)
    (hD2 : y 0 * y 1 + y 0 * y 4 + y 2 * y 4 ≠ 0) :
    let x := swap6 2 (lusztigCPlus (swap6 2 y))
    x ∈ lusztigPlusDom K ∧ x ∈ lusztigMinusDom K ∧
      lusztigCPlus x = y ∧ lusztigCMinus x = y := by
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2
  have hy3 := hy 3; have hy4 := hy 4; have hy5 := hy 5
  have hsy : swap6 2 y = of6 (y 0) (y 1) (y 3) (y 2) (y 4) (y 5) := by
    ext i; fin_cases i <;> rfl
  have hsy_plus : swap6 2 y 3 + swap6 2 y 5 ≠ 0 := by rw [hsy]; simpa using hy25
  have hsy_L1 : swap6 2 y 0 + swap6 2 y 3 + swap6 2 y 5 ≠ 0 := by rw [hsy]; simpa using hL1
  have hsy_D1 : swap6 2 y 1 * swap6 2 y 3 + swap6 2 y 1 * swap6 2 y 5 +
      swap6 2 y 4 * swap6 2 y 5 ≠ 0 := by rw [hsy]; simpa using hD1
  have hsy_D2 : swap6 2 y 0 * swap6 2 y 1 + swap6 2 y 0 * swap6 2 y 4 +
      swap6 2 y 3 * swap6 2 y 4 ≠ 0 := by rw [hsy]; simpa using hD2
  set L1 := y 0 + y 2 + y 5
  set D1 := y 1 * y 2 + y 1 * y 5 + y 4 * y 5
  set D2 := y 0 * y 1 + y 0 * y 4 + y 2 * y 4
  have hx_eq : swap6 2 (lusztigCPlus (swap6 2 y)) =
      of6 (y 3 * y 4 * y 5 / D1) (D1 / L1) L1
        (y 1 * y 2 * y 3 * y 4 * L1 / (D2 * D1)) (D2 / L1) (y 0 * y 1 * y 3 / D2) := by
    rw [lusztigCPlus_eq hsy_plus hsy_L1 hsy_D1 hsy_D2, hsy]
    simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5]
    rw [swap6_2_of6]
    ext j
    fin_cases j <;>
      simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5, Fin.isValue, Fin.reduceFinMk,
        L1, D1, D2]
    ring
  let x := swap6 2 (lusztigCPlus (swap6 2 y))
  have hx35 : x 3 + x 5 = y 1 * y 3 * (y 2 + y 5) / D1 := by
    dsimp only [x]; rw [hx_eq]
    simp only [of6_3, of6_5]; field_simp; dsimp only [L1, D1, D2]; ring
  have hxL1 : x 0 + x 3 + x 5 = y 3 := by
    dsimp only [x]; rw [hx_eq]
    simp only [of6_0, of6_3, of6_5]; field_simp; dsimp only [L1, D1, D2]; ring
  have hxD1 : x 1 * x 3 + x 1 * x 5 + x 4 * x 5 = y 1 * y 3 := by
    dsimp only [x]; rw [hx_eq]
    simp only [of6_1, of6_3, of6_4, of6_5]; field_simp; dsimp only [L1, D1, D2]; ring
  have hxD2 : x 0 * x 1 + x 0 * x 4 + x 3 * x 4 = y 3 * y 4 := by
    dsimp only [x]; rw [hx_eq]
    simp only [of6_0, of6_1, of6_3, of6_4]; field_simp; dsimp only [L1, D1, D2]; ring
  have hx03 : x 0 + x 3 = y 3 * y 4 * (y 0 + y 2) / D2 := by
    dsimp only [x]; rw [hx_eq]
    simp only [of6_0, of6_3]; field_simp; dsimp only [L1, D1, D2]; ring
  have h35_ne : x 3 + x 5 ≠ 0 := by
    rw [hx35]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hy1 hy3) hy25) hD1
  have hL1_ne : x 0 + x 3 + x 5 ≠ 0 := by rw [hxL1]; exact hy3
  have hD1_ne : x 1 * x 3 + x 1 * x 5 + x 4 * x 5 ≠ 0 := by rw [hxD1]; exact mul_ne_zero hy1 hy3
  have hD2_ne : x 0 * x 1 + x 0 * x 4 + x 3 * x 4 ≠ 0 := by rw [hxD2]; exact mul_ne_zero hy3 hy4
  have h03_ne : x 0 + x 3 ≠ 0 := by
    rw [hx03]; exact div_ne_zero (mul_ne_zero (mul_ne_zero hy3 hy4) hy02) hD2
  have hcplus : lusztigCPlus x = y := by
    rw [lusztigCPlus_eq h35_ne hL1_ne hD1_ne hD2_ne, hxL1, hxD1, hxD2]
    dsimp only [x]
    rw [hx_eq]
    ext i
    fin_cases i <;>
      simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5, Fin.isValue, Fin.reduceFinMk] <;>
      field_simp
  have hcminus : lusztigCMinus x = y :=
    (lusztigCPlus_eq_lusztigCMinus h03_ne h35_ne hL1_ne hD1_ne hD2_ne).symm.trans hcplus
  exact ⟨⟨h35_ne, hL1_ne, hD1_ne, hD2_ne⟩, ⟨h03_ne, hL1_ne, hD1_ne, hD2_ne⟩, hcplus, hcminus⟩

private lemma isGoodAffineCorr_lusztigGraphs (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (lusztigCPlusGraph K) ∧ IsGoodAffineCorr K (lusztigCMinusGraph K) := by
  let X := MvPolynomial.X (R := K) (σ := Fin 6)
  let U : Set (Fin 6 → K) := lusztigPlusDom K ∩ lusztigMinusDom K
  have hU_open : @IsOpen (Fin 6 → K) (affineZariskiTopology K (Fin 6)) U := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((X 0 + X 3) * (X 3 + X 5) * (X 0 + X 3 + X 5) *
        (X 1 * X 3 + X 1 * X 5 + X 4 * X 5) * (X 0 * X 1 + X 0 * X 4 + X 3 * X 4)) using 1
    ext x
    simp [U, lusztigPlusDom, lusztigMinusDom, X]; tauto
  obtain ⟨x₀, hx₀, -⟩ := exists_lusztig_common_pt K
  have hU_ne : U.Nonempty := ⟨x₀, hx₀⟩
  let V : Set (Fin 6 → K) :=
    {y | (∀ i, y i ≠ 0) ∧ y 0 + y 2 ≠ 0 ∧ y 2 + y 5 ≠ 0 ∧ y 0 + y 2 + y 5 ≠ 0 ∧
      y 1 * y 2 + y 1 * y 5 + y 4 * y 5 ≠ 0 ∧ y 0 * y 1 + y 0 * y 4 + y 2 * y 4 ≠ 0}
  have hV_open : @IsOpen (Fin 6 → K) (affineZariskiTopology K (Fin 6)) V := by
    convert isOpen_affineZariski_aeval_ne_zero
      ((∏ i : Fin 6, X i) * (X 0 + X 2) * (X 2 + X 5) * (X 0 + X 2 + X 5) *
        (X 1 * X 2 + X 1 * X 5 + X 4 * X 5) * (X 0 * X 1 + X 0 * X 4 + X 2 * X 4)) using 1
    ext y
    simp [V, X, Finset.prod_ne_zero_iff, and_assoc]
  obtain ⟨t, ht⟩ := by
    classical
    exact Infinite.exists_notMem_finset ({0, -1, -(2 : K)⁻¹} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
  rcases ht with ⟨ht0, htm1, ht2⟩
  have htp1 : t + 1 ≠ 0 := fun h ↦ htm1 (by linear_combination h)
  have h2tp1 : 2 * t + 1 ≠ 0 := by
    by_cases h2 : (2 : K) = 0
    · simp [h2]
    · intro h
      apply ht2
      have hmul : 2 * t = -1 := by linear_combination h
      calc t = 2⁻¹ * (2 * t) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
        _ = -(2 : K)⁻¹ := by rw [hmul]; ring
  let y₀ : Fin 6 → K := of6 t 1 1 1 1 t
  have hV_ne : V.Nonempty := by
    refine ⟨y₀, fun i ↦ by fin_cases i <;> simp [y₀, ht0], ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [y₀, of6_0, of6_1, of6_2, of6_4, of6_5]
    · exact htp1
    · simpa [add_comm] using htp1
    · rw [show t + 1 + t = 2 * t + 1 by ring]; exact h2tp1
    · rw [show (1 : K) * 1 + 1 * t + 1 * t = 2 * t + 1 by ring]; exact h2tp1
    · rw [show t * 1 + t * 1 + 1 * 1 = 2 * t + 1 by ring]; exact h2tp1
  refine ⟨⟨⟨U, hU_open, hU_ne, fun x hx ↦ ⟨(x, lusztigCPlus x), ⟨hx.1, rfl⟩, rfl⟩⟩,
      ⟨V, hV_open, hV_ne, fun y hy ↦ ?_⟩⟩,
    ⟨⟨U, hU_open, hU_ne, fun x hx ↦ ⟨(x, lusztigCMinus x), ⟨hx.2, rfl⟩, rfl⟩⟩,
      ⟨V, hV_open, hV_ne, fun y hy ↦ ?_⟩⟩⟩
  · have hb := lusztig_back_mem_and_eq hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2
    exact ⟨(swap6 2 (lusztigCPlus (swap6 2 y)), y), ⟨hb.1, hb.2.2.1.symm⟩, rfl⟩
  · have hb := lusztig_back_mem_and_eq hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2
    exact ⟨(swap6 2 (lusztigCPlus (swap6 2 y)), y), ⟨hb.2.1, hb.2.2.2.symm⟩, rfl⟩

/-- Over any infinite field `K`, `lusztigCPlusGraph K` is a good affine correspondence. -/
theorem isGoodAffineCorr_lusztigCPlusGraph (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (lusztigCPlusGraph K) :=
  (isGoodAffineCorr_lusztigGraphs K).1

/-- Over any infinite field `K`, `lusztigCMinusGraph K` is a good affine correspondence. -/
theorem isGoodAffineCorr_lusztigCMinusGraph (K : Type*) [Field K] [Infinite K] :
    IsGoodAffineCorr K (lusztigCMinusGraph K) :=
  (isGoodAffineCorr_lusztigGraphs K).2

end LusztigSection

/-! ### 2. Tetrahedron Equations for Lusztig and Sergeev $(\alpha)$ Flips (§11) -/

section TetrahedronParticular

/-- Linear invariant $\alpha = a_1 + a_3$ in §11(a) (`L3082–3090`). -/
def lusztigAlpha {R : Type*} [Add R] (a : Fin 6 → R) : R := a 0 + a 2

/-- Linear invariant $\gamma = a_3 + a_6$ in §11(a) (`L3082–3090`). -/
def lusztigGamma {R : Type*} [Add R] (a : Fin 6 → R) : R := a 2 + a 5

/-- Linear invariant $\beta = a_1 + a_3 + a_6$ in §11(a) (`L3082–3090`). -/
def lusztigBeta {R : Type*} [Add R] (a : Fin 6 → R) : R := a 0 + a 2 + a 5

/-- Quadratic invariant $\delta = a_2 a_3 + a_2 a_6 + a_5 a_6$ in §11(a) (`L3082–3090`). -/
def lusztigDelta {R : Type*} [Mul R] [Add R] (a : Fin 6 → R) : R :=
  a 1 * a 2 + a 1 * a 5 + a 4 * a 5

/-- Quadratic invariant $\epsilon = a_1 a_2 + a_1 a_5 + a_3 a_5$ in §11(a) (`L3082–3090`). -/
def lusztigEpsilon {R : Type*} [Mul R] [Add R] (a : Fin 6 → R) : R :=
  a 0 * a 1 + a 0 * a 4 + a 2 * a 4

/-- First cubical identity (`L3094`): $a_6 \epsilon + a_2 a_3 \beta = \alpha \delta$. -/
theorem lusztig_cubic1 {R : Type*} [CommRing R] (a : Fin 6 → R) :
    a 5 * lusztigEpsilon a + a 1 * a 2 * lusztigBeta a =
      lusztigAlpha a * lusztigDelta a := by
  simp only [lusztigAlpha, lusztigBeta, lusztigDelta, lusztigEpsilon]
  ring

/-- Second cubical identity (`L3097`): $a_1 \delta + a_3 a_5 \beta = \gamma \epsilon$. -/
theorem lusztig_cubic2 {R : Type*} [CommRing R] (a : Fin 6 → R) :
    a 0 * lusztigDelta a + a 2 * a 4 * lusztigBeta a =
      lusztigGamma a * lusztigEpsilon a := by
  simp only [lusztigGamma, lusztigBeta, lusztigDelta, lusztigEpsilon]
  ring

/-- Evolution 1 for the Lusztig flip (`L3103–3137`): `R(1) R(3) L(2)L(5) R(3) R(1) L(3)` applied
to `(a₆, a₅, a₄, a₃, a₂, a₁)` gives `(a₁ a₂ a₄ / ε, ε / β, a₂ a₃ a₄ a₅ β / (δ ε), β, δ / β,
a₄ a₅ a₆ / δ)`. -/
theorem lusztig_evolution1_eq {K : Type*} [Field K] {a : Fin 6 → K}
    (hg : lusztigGamma a ≠ 0) (hd : lusztigDelta a ≠ 0)
    (hb : lusztigBeta a ≠ 0) (he : lusztigEpsilon a ≠ 0) :
    let s0 := of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0)
    let s1 := swap6 2 s0
    let s2 := lusztigOn 0 1 2 s1
    let s3 := lusztigOn 2 3 4 s2
    let s4 := swap6 4 (swap6 1 s3)
    let s5 := lusztigOn 2 3 4 s4
    let s6 := lusztigOn 0 1 2 s5
    s6 = of6 (a 0 * a 1 * a 3 / lusztigEpsilon a)
      (lusztigEpsilon a / lusztigBeta a)
      (a 1 * a 2 * a 3 * a 4 * lusztigBeta a / (lusztigDelta a * lusztigEpsilon a))
      (lusztigBeta a)
      (lusztigDelta a / lusztigBeta a)
      (a 3 * a 4 * a 5 / lusztigDelta a) := by
  set γ := lusztigGamma a
  set δ := lusztigDelta a
  set β := lusztigBeta a
  set ε := lusztigEpsilon a
  have h52 : a 5 + a 2 = γ := by dsimp only [γ, lusztigGamma]; ring
  have hd_s3 : a 5 * a 4 / γ + a 1 = δ / γ := by
    calc
      a 5 * a 4 / γ + a 1 = (a 5 * a 4 + a 1 * γ) / γ := by field_simp
      _ = δ / γ := by congr 1; dsimp only [δ, γ, lusztigDelta, lusztigGamma]; ring
  have hb_s5 : γ + a 0 = β := by dsimp only [γ, β, lusztigGamma, lusztigBeta]; ring
  have hcubic : a 2 * a 4 / γ + a 0 * δ / (γ * β) = ε / β := by
    have h2 := lusztig_cubic2 a
    change a 0 * δ + a 2 * a 4 * β = γ * ε at h2
    calc
      a 2 * a 4 / γ + a 0 * δ / (γ * β) = (a 0 * δ + a 2 * a 4 * β) / (γ * β) := by
        field_simp; ring
      _ = (γ * ε) / (γ * β) := by rw [h2]
      _ = ε / β := by field_simp
  have hs1 : swap6 2 (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0)) =
      of6 (a 5) (a 4) (a 2) (a 3) (a 1) (a 0) := swap6_2_of6 _ _ _ _ _ _
  have hs2 : lusztigOn 0 1 2 (swap6 2 (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0))) =
      of6 (a 4 * a 2 / γ) γ (a 5 * a 4 / γ) (a 3) (a 1) (a 0) := by
    rw [hs1, lusztigOn012_of6, h52]
  have hs3 : lusztigOn 2 3 4 (lusztigOn 0 1 2 (swap6 2 (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0)))) =
      of6 (a 4 * a 2 / γ) γ (a 3 * a 1 * γ / δ) (δ / γ) (a 5 * a 4 * a 3 / δ) (a 0) := by
    rw [hs2, lusztigOn234_of6, hd_s3]
    ext i
    fin_cases i <;>
      simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5, Fin.isValue, Fin.reduceFinMk] <;>
      field_simp
  have hs4 : swap6 4 (swap6 1 (lusztigOn 2 3 4 (lusztigOn 0 1 2
      (swap6 2 (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0)))))) =
      of6 (a 4 * a 2 / γ) (a 3 * a 1 * γ / δ) γ (δ / γ) (a 0) (a 5 * a 4 * a 3 / δ) := by
    rw [hs3, swap6_14_of6]
  have hs5 : lusztigOn 2 3 4 (swap6 4 (swap6 1 (lusztigOn 2 3 4 (lusztigOn 0 1 2
      (swap6 2 (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0))))))) =
      of6 (a 4 * a 2 / γ) (a 3 * a 1 * γ / δ) (a 0 * δ / (γ * β))
        β (δ / β) (a 5 * a 4 * a 3 / δ) := by
    rw [hs4, lusztigOn234_of6, hb_s5]
    ext i
    fin_cases i <;>
      simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5, Fin.isValue, Fin.reduceFinMk] <;>
      field_simp
  dsimp only
  rw [hs5, lusztigOn012_of6, show a 4 * a 2 / γ + a 0 * δ / (γ * β) = ε / β by
    convert hcubic using 1; ring]
  ext i
  fin_cases i <;>
    simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5, Fin.isValue, Fin.reduceFinMk] <;>
    field_simp

/-- Evolution 2 for the Lusztig flip (`L3139–3183`): `L(3) R(4) R(2) L(1)L(4) R(2) R(4)` applied
to `(a₆, a₅, a₄, a₃, a₂, a₁)` yields the exact same vector as Evolution 1. -/
theorem lusztig_evolution2_eq {K : Type*} [Field K] {a : Fin 6 → K}
    (ha : lusztigAlpha a ≠ 0) (he : lusztigEpsilon a ≠ 0)
    (hb : lusztigBeta a ≠ 0) (hd : lusztigDelta a ≠ 0) :
    let t0 := of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0)
    let t1 := lusztigOn 3 4 5 t0
    let t2 := lusztigOn 1 2 3 t1
    let t3 := swap6 3 (swap6 0 t2)
    let t4 := lusztigOn 1 2 3 t3
    let t5 := lusztigOn 3 4 5 t4
    let t6 := swap6 2 t5
    t6 = of6 (a 0 * a 1 * a 3 / lusztigEpsilon a)
      (lusztigEpsilon a / lusztigBeta a)
      (a 1 * a 2 * a 3 * a 4 * lusztigBeta a / (lusztigDelta a * lusztigEpsilon a))
      (lusztigBeta a)
      (lusztigDelta a / lusztigBeta a)
      (a 3 * a 4 * a 5 / lusztigDelta a) := by
  set α := lusztigAlpha a
  set δ := lusztigDelta a
  set β := lusztigBeta a
  set ε := lusztigEpsilon a
  have h20 : a 2 + a 0 = α := by dsimp only [α, lusztigAlpha]; ring
  have he_t2 : a 4 + a 1 * a 0 / α = ε / α := by
    calc
      a 4 + a 1 * a 0 / α = (a 4 * α + a 1 * a 0) / α := by field_simp
      _ = ε / α := by congr 1; dsimp only [ε, α, lusztigEpsilon, lusztigAlpha]; ring
  have hb_t4 : a 5 + α = β := by dsimp only [α, β, lusztigAlpha, lusztigBeta]; ring
  have hcubic : a 5 * ε / (α * β) + a 2 * a 1 / α = δ / β := by
    have h1 := lusztig_cubic1 a
    change a 5 * ε + a 1 * a 2 * β = α * δ at h1
    calc
      a 5 * ε / (α * β) + a 2 * a 1 / α = (a 5 * ε + a 1 * a 2 * β) / (α * β) := by
        field_simp
      _ = (α * δ) / (α * β) := by rw [h1]
      _ = δ / β := by field_simp
  have ht1 : lusztigOn 3 4 5 (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0)) =
      of6 (a 5) (a 4) (a 3) (a 1 * a 0 / α) α (a 2 * a 1 / α) := by
    rw [lusztigOn345_of6, h20]
  have ht2 : lusztigOn 1 2 3 (lusztigOn 3 4 5 (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0))) =
      of6 (a 5) (a 3 * a 1 * a 0 / ε) (ε / α) (a 4 * a 3 * α / ε) α (a 2 * a 1 / α) := by
    rw [ht1, lusztigOn123_of6, he_t2]
    ext i
    fin_cases i <;>
      simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5, Fin.isValue, Fin.reduceFinMk] <;>
      field_simp
  have ht3 : swap6 3 (swap6 0 (lusztigOn 1 2 3 (lusztigOn 3 4 5
      (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0))))) =
      of6 (a 3 * a 1 * a 0 / ε) (a 5) (ε / α) α (a 4 * a 3 * α / ε) (a 2 * a 1 / α) := by
    rw [ht2, swap6_03_of6]
  have ht4 : lusztigOn 1 2 3 (swap6 3 (swap6 0 (lusztigOn 1 2 3 (lusztigOn 3 4 5
      (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0)))))) =
      of6 (a 3 * a 1 * a 0 / ε) (ε / β) β (a 5 * ε / (α * β))
        (a 4 * a 3 * α / ε) (a 2 * a 1 / α) := by
    rw [ht3, lusztigOn123_of6, hb_t4]
    ext i
    fin_cases i <;>
      simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5, Fin.isValue, Fin.reduceFinMk] <;>
      field_simp
  have ht5 : lusztigOn 3 4 5 (lusztigOn 1 2 3 (swap6 3 (swap6 0 (lusztigOn 1 2 3 (lusztigOn 3 4 5
      (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0))))))) =
      of6 (a 3 * a 1 * a 0 / ε) (ε / β) β
        (a 1 * a 2 * a 3 * a 4 * β / (δ * ε)) (δ / β) (a 3 * a 4 * a 5 / δ) := by
    rw [ht4, lusztigOn345_of6, hcubic]
    ext i
    fin_cases i <;>
      simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5, Fin.isValue, Fin.reduceFinMk] <;>
      field_simp
  dsimp only
  rw [ht5, swap6_2_of6]
  ext i
  fin_cases i <;>
    simp only [of6_0, of6_1, of6_2, of6_3, of6_4, of6_5, Fin.isValue, Fin.reduceFinMk] ;
    field_simp

/-- **Theorem (§11(a), `L3071–3184`)**: Evolution 1 and Evolution 2 for the Lusztig flip coincide
on `(a₆, a₅, a₄, a₃, a₂, a₁)`. -/
theorem lusztig_evolution1_eq_evolution2 {K : Type*} [Field K] {a : Fin 6 → K}
    (ha : lusztigAlpha a ≠ 0) (hg : lusztigGamma a ≠ 0) (hb : lusztigBeta a ≠ 0)
    (hd : lusztigDelta a ≠ 0) (he : lusztigEpsilon a ≠ 0) :
    lusztigOn 0 1 2 (lusztigOn 2 3 4 (swap6 4 (swap6 1
        (lusztigOn 2 3 4 (lusztigOn 0 1 2 (swap6 2
          (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0)))))))) =
      swap6 2 (lusztigOn 3 4 5 (lusztigOn 1 2 3 (swap6 3 (swap6 0
        (lusztigOn 1 2 3 (lusztigOn 3 4 5
          (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0)))))))) :=
  (lusztig_evolution1_eq hg hd hb he).trans (lusztig_evolution2_eq ha he hb hd).symm

/-- Polynomial Sergeev $(\alpha)$ flip `(a, b, c) ↦ (c, a c - b, a)` over any commutative ring
(`L3199`). -/
def sergeevR {R : Type*} [CommRing R] (x : Fin 3 → R) : Fin 3 → R :=
  fun i ↦ match i.val with
    | 0 => x 2
    | 1 => x 0 * x 2 - x 1
    | _ => x 0

/-- Involution property `sergeevR (sergeevR x) = x` (`L3193`). -/
@[simp]
theorem sergeevR_involutive {R : Type*} [CommRing R] (x : Fin 3 → R) :
    sergeevR (sergeevR x) = x := by
  ext i
  fin_cases i <;> simp [sergeevR] ; ring

/-- Apply `sergeevR` to coordinates `(i, j, k)` in `Fin 6 → R`. -/
def sergeevOn {R : Type*} [CommRing R] (i j k : Fin 6) (x : Fin 6 → R) : Fin 6 → R :=
  let y := sergeevR (fun t : Fin 3 ↦ match t.val with | 0 => x i | 1 => x j | _ => x k)
  fun m ↦ if m = i then y 0 else if m = j then y 1 else if m = k then y 2 else x m

/-- Quantity $\alpha = a_1 a_3 - a_2$ in §11(b) (`L3203`). -/
def sergeevAlpha {R : Type*} [CommRing R] (a : Fin 6 → R) : R := a 0 * a 2 - a 1

/-- Quantity $\delta = a_3 a_6 - a_5$ in §11(b) (`L3204`). -/
def sergeevDelta {R : Type*} [CommRing R] (a : Fin 6 → R) : R := a 2 * a 5 - a 4

/-- Quantity $\beta = a_1 a_5 - a_4$ in §11(b) (`L3205`). -/
def sergeevBeta {R : Type*} [CommRing R] (a : Fin 6 → R) : R := a 0 * a 4 - a 3

/-- Quantity $\beta' = a_2 a_6 - a_4$ in §11(b) (`L3206`). -/
def sergeevBeta' {R : Type*} [CommRing R] (a : Fin 6 → R) : R := a 1 * a 5 - a 3

/-- Quantity $\gamma = a_1 a_3 a_6 - a_1 a_5 - a_2 a_6 + a_4$ in §11(b) (`L3214–3215`). -/
def sergeevGamma {R : Type*} [CommRing R] (a : Fin 6 → R) : R :=
  a 0 * a 2 * a 5 - a 0 * a 4 - a 1 * a 5 + a 3

/-- Cubical relation (`L3218`): $a_6 \alpha - \beta = a_1 \delta - \beta' = \gamma$. -/
theorem sergeev_cubical {R : Type*} [CommRing R] (a : Fin 6 → R) :
    a 5 * sergeevAlpha a - sergeevBeta a = sergeevGamma a ∧
    a 0 * sergeevDelta a - sergeevBeta' a = sergeevGamma a := by
  simp only [sergeevAlpha, sergeevBeta, sergeevBeta', sergeevDelta, sergeevGamma]
  constructor <;> ring

/-- **Lemma (§11.12, `L3222–3230`)**: determinant identity
$\gamma = \det \begin{pmatrix} a_1 & a_2 & a_4 \\ 1 & a_3 & a_5 \\ 0 & 1 & a_6 \end{pmatrix}$. -/
theorem sergeevGamma_eq_det {R : Type*} [CommRing R] (a : Fin 6 → R) :
    sergeevGamma a =
      Matrix.det !![a 0, a 1, a 3; 1, a 2, a 4; 0, 1, a 5] := by
  rw [Matrix.det_fin_three]
  simp [sergeevGamma]

/-- **Theorem (§11(b), `L3232–3314`)**: Over any commutative ring `R`, Sergeev Evolution 1 and
Evolution 2 arrive at `(a₁, α, a₃, γ, δ, a₆)`. -/
theorem sergeev_evolution1_eq_evolution2 {R : Type*} [CommRing R] (a : Fin 6 → R) :
    let e1 := sergeevOn 0 1 2 (sergeevOn 2 3 4 (swap6 4 (swap6 1
      (sergeevOn 2 3 4 (sergeevOn 0 1 2 (swap6 2
        (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0))))))))
    let e2 := swap6 2 (sergeevOn 3 4 5 (sergeevOn 1 2 3 (swap6 3 (swap6 0
      (sergeevOn 1 2 3 (sergeevOn 3 4 5
        (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0))))))))
    e1 = of6 (a 0) (sergeevAlpha a) (a 2) (sergeevGamma a) (sergeevDelta a) (a 5) ∧
    e2 = of6 (a 0) (sergeevAlpha a) (a 2) (sergeevGamma a) (sergeevDelta a) (a 5) ∧
    e1 = e2 := by
  have he1 : sergeevOn 0 1 2 (sergeevOn 2 3 4 (swap6 4 (swap6 1
      (sergeevOn 2 3 4 (sergeevOn 0 1 2 (swap6 2
        (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0)))))))) =
      of6 (a 0) (sergeevAlpha a) (a 2) (sergeevGamma a) (sergeevDelta a) (a 5) := by
    ext i
    fin_cases i <;>
      simp [sergeevOn, sergeevR, swap6, sergeevAlpha, sergeevGamma, sergeevDelta] <;>
      ring
  have he2 : swap6 2 (sergeevOn 3 4 5 (sergeevOn 1 2 3 (swap6 3 (swap6 0
      (sergeevOn 1 2 3 (sergeevOn 3 4 5
        (of6 (a 5) (a 4) (a 3) (a 2) (a 1) (a 0)))))))) =
      of6 (a 0) (sergeevAlpha a) (a 2) (sergeevGamma a) (sergeevDelta a) (a 5) := by
    ext i
    fin_cases i <;>
      simp [sergeevOn, sergeevR, swap6, sergeevAlpha, sergeevGamma, sergeevDelta] <;>
      ring
  exact ⟨he1, he2, he1.trans he2.symm⟩

end TetrahedronParticular

end Papers.arxiv_2601_18039
