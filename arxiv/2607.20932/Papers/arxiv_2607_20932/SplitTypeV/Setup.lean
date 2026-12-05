module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Tambara, "The space of
   two-dimensional vectors over a four-dimensional division algebra over $F_2$",
   arXiv:2607.20932, https://arxiv.org/abs/2607.20932. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20932.Defs

import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Split Type V Cofactor and Quotient Matrices, Basic Lemmas, and Case (1)

Foundational matrix setup for solving $M_{c,d}^{-1} M_{a,b} = M_{c',d'}^{-1} M_{a',b'}$ in
the split algebra of type V (`arXiv:2607.20932`, Section 4).

## Main declarations

- `splitTypeVCofactor`, `splitTypeVKMat`, `splitTypeVHMat`: the adjugate matrix $\tilde{M}_{c,d}$,
  the product $K = \tilde{M}_{c,d} M_{a,b}$, and $H = M_{c,d}^{-1} M_{a,b}$.
- `splitTypeVKMat_0_0`..`splitTypeVKMat_3_3`: all 16 explicit polynomial formulas `(1)` for the
  entries $k_{ij}$ of $K$.
- `SplitTypeVCond1`..`SplitTypeVCond4`: the four solution conditions `(i)`–`(iv)` of Theorem 4.1.
- `k21_ne_zero_iff`, `k12_ne_zero_iff`, `k41_ne_zero_iff`, `k32_ne_zero_iff`: nonvanishing
  criteria for key entries of $K$ (Lemma 4.2).
- `h12_ne_zero_h21_eq_zero_imp`, `h21_eq_zero_c'_zero_imp_h23_zero`,
  `h21_eq_zero_d'_zero_imp_h23_zero`: structural consequences under condition $(\star)$
  (Lemmas 4.3 and 4.4).
- `splitTypeVHMat_eq_of_cond`: sufficiency of conditions `(i)`–`(iv)` in Theorem 4.1.
- `splitTypeV_necessity_case1`: necessity of condition `(i)` when $h_{21} \ne 0$ and $h_{12} \ne 0$
  (Case (1) of Theorem 4.1).

## Source correspondence

- `fddaf2.tex`, Section 4 (`Computation in the split algebra of
  type V`, lines 369–778): Theorem 4.1 sufficiency, equations `(1)`–`(15)`, Lemmas 4.2–4.4,
  and Case (1) of Theorem 4.1 necessity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_20932

section CofactorAndHMat

variable {F : Type*} [Field F]

/-- The adjugate (cofactor) matrix $\tilde{M}_{c,d}$ of $M_{c,d}$ (`fddaf2.tex:489-490`). -/
def splitTypeVCofactor (c d : F × F) : Matrix (Fin 4) (Fin 4) F :=
  (splitTypeVMat c d).adjugate

theorem splitTypeVCofactor_def (c d : F × F) :
    splitTypeVCofactor c d = (splitTypeVMat c d).adjugate := by
  unfold splitTypeVCofactor
  rfl

/-- The matrix $K = \tilde{M}_{c,d} M_{a,b}$ (`fddaf2.tex:493`). -/
def splitTypeVKMat (a b c d : F × F) : Matrix (Fin 4) (Fin 4) F :=
  splitTypeVCofactor c d * splitTypeVMat a b

theorem splitTypeVKMat_def (a b c d : F × F) :
    splitTypeVKMat a b c d = splitTypeVCofactor c d * splitTypeVMat a b := by
  unfold splitTypeVKMat
  rfl

/-- The matrix $H = M_{c,d}^{-1} M_{a,b}$ (`fddaf2.tex:493`). -/
noncomputable def splitTypeVHMat (a b c d : F × F) : Matrix (Fin 4) (Fin 4) F :=
  (splitTypeVMat c d)⁻¹ * splitTypeVMat a b

theorem splitTypeVHMat_def (a b c d : F × F) :
    splitTypeVHMat a b c d = (splitTypeVMat c d)⁻¹ * splitTypeVMat a b := by
  unfold splitTypeVHMat
  rfl

/-- Relation $H = (\det M_{c,d})^{-1} K$ (`fddaf2.tex:500`). -/
theorem splitTypeVHMat_eq_smul_kMat (a b c d : F × F) :
    splitTypeVHMat a b c d = (splitTypeVMat c d).det⁻¹ • splitTypeVKMat a b c d := by
  rw [splitTypeVHMat_def, splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.inv_def,
    Ring.inverse_eq_inv, smul_mul_assoc]

@[simp]
theorem splitTypeVHMat_apply (a b c d : F × F) (i j : Fin 4) :
    splitTypeVHMat a b c d i j = (splitTypeVMat c d).det⁻¹ * splitTypeVKMat a b c d i j := by
  rw [splitTypeVHMat_eq_smul_kMat, Matrix.smul_apply, smul_eq_mul]

/-- `IsUnit (splitTypeVMat c d)` holds if and only if its determinant is nonzero. -/
theorem isUnit_splitTypeVMat_iff_det_ne_zero (c d : F × F) :
    IsUnit (splitTypeVMat c d) ↔ (splitTypeVMat c d).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- When $M_{c,d}$ is invertible, $h_{ij} = 0 \iff k_{ij} = 0$. -/
theorem splitTypeVHMat_entry_eq_zero_iff {c d : F × F} (hc : IsUnit (splitTypeVMat c d))
    (a b : F × F) (i j : Fin 4) :
    splitTypeVHMat a b c d i j = 0 ↔ splitTypeVKMat a b c d i j = 0 := by
  have hdet : (splitTypeVMat c d).det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  simp [inv_ne_zero hdet]

/-- When $M_{c,d}$ is invertible, $h_{ij} \ne 0 \iff k_{ij} \ne 0$. -/
theorem splitTypeVHMat_entry_ne_zero_iff {c d : F × F} (hc : IsUnit (splitTypeVMat c d))
    (a b : F × F) (i j : Fin 4) :
    splitTypeVHMat a b c d i j ≠ 0 ↔ splitTypeVKMat a b c d i j ≠ 0 :=
  not_congr (splitTypeVHMat_entry_eq_zero_iff hc a b i j)

/-- Ratios of entries in $H$ equal ratios of corresponding entries in $K$. -/
theorem splitTypeVHMat_entry_div_eq (a b c d : F × F) (i₁ j₁ i₂ j₂ : Fin 4)
    (h : splitTypeVHMat a b c d i₂ j₂ ≠ 0) :
    splitTypeVHMat a b c d i₁ j₁ / splitTypeVHMat a b c d i₂ j₂ =
      splitTypeVKMat a b c d i₁ j₁ / splitTypeVKMat a b c d i₂ j₂ := by
  simp only [splitTypeVHMat_apply] at h ⊢
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul h)

/-- Formula `(1)` for $k_{11}$ (`fddaf2.tex:554`). -/
@[simp] theorem splitTypeVKMat_0_0 (a b c d : F × F) :
    splitTypeVKMat a b c d 0 0 = a.1 * c.1 * c.2 ^ 2 - b.1 * c.1 * c.2 * d.2 -
      2 * a.1 * c.2 * d.1 * d.2 + b.1 * d.1 * d.2 ^ 2 := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{21}$ (`fddaf2.tex:555`). -/
@[simp] theorem splitTypeVKMat_1_0 (a b c d : F × F) :
    splitTypeVKMat a b c d 1 0 = -d.1 ^ 2 * (a.1 * d.1 - b.1 * c.1) := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{31}$ (`fddaf2.tex:556`). -/
@[simp] theorem splitTypeVKMat_2_0 (a b c d : F × F) :
    splitTypeVKMat a b c d 2 0 = c.2 * d.1 * (a.1 * d.1 - b.1 * c.1) := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{41}$ (`fddaf2.tex:557`). -/
@[simp] theorem splitTypeVKMat_3_0 (a b c d : F × F) :
    splitTypeVKMat a b c d 3 0 = -(a.1 * d.1 - b.1 * c.1) * (c.1 * c.2 - d.1 * d.2) := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{12}$ (`fddaf2.tex:560`). -/
@[simp] theorem splitTypeVKMat_0_1 (a b c d : F × F) :
    splitTypeVKMat a b c d 0 1 = -d.2 ^ 2 * (a.2 * d.2 - b.2 * c.2) := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{22}$ (`fddaf2.tex:561`). -/
@[simp] theorem splitTypeVKMat_1_1 (a b c d : F × F) :
    splitTypeVKMat a b c d 1 1 = a.2 * c.1 ^ 2 * c.2 - b.2 * c.1 * c.2 * d.1 -
      2 * a.2 * c.1 * d.1 * d.2 + b.2 * d.1 ^ 2 * d.2 := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{32}$ (`fddaf2.tex:562`). -/
@[simp] theorem splitTypeVKMat_2_1 (a b c d : F × F) :
    splitTypeVKMat a b c d 2 1 = -(a.2 * d.2 - b.2 * c.2) * (c.1 * c.2 - d.1 * d.2) := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{42}$ (`fddaf2.tex:563`, misprinted as $k_{24}$ in the source). -/
@[simp] theorem splitTypeVKMat_3_1 (a b c d : F × F) :
    splitTypeVKMat a b c d 3 1 = c.1 * d.2 * (a.2 * d.2 - b.2 * c.2) := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{13}$ (`fddaf2.tex:566`). -/
@[simp] theorem splitTypeVKMat_0_2 (a b c d : F × F) :
    splitTypeVKMat a b c d 0 2 =
      d.2 * (-b.2 * c.1 * c.2 + a.1 * c.2 * d.2 - b.1 * d.2 ^ 2 + b.2 * d.1 * d.2) := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{23}$ (`fddaf2.tex:567-568`). -/
@[simp] theorem splitTypeVKMat_1_2 (a b c d : F × F) :
    splitTypeVKMat a b c d 1 2 = b.1 * c.1 ^ 2 * c.2 - a.1 * c.1 * c.2 * d.1 -
      2 * b.1 * c.1 * d.1 * d.2 + b.2 * c.1 * d.1 ^ 2 + a.1 * d.1 ^ 2 * d.2 := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{33}$ (`fddaf2.tex:569-570`). -/
@[simp] theorem splitTypeVKMat_2_2 (a b c d : F × F) :
    splitTypeVKMat a b c d 2 2 = a.1 * c.1 * c.2 ^ 2 - b.1 * c.1 * c.2 * d.2 -
      b.2 * c.1 * c.2 * d.1 - a.1 * c.2 * d.1 * d.2 + b.1 * d.1 * d.2 ^ 2 := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{43}$ (`fddaf2.tex:571`). -/
@[simp] theorem splitTypeVKMat_3_2 (a b c d : F × F) :
    splitTypeVKMat a b c d 3 2 =
      -c.1 * (-b.2 * c.1 * c.2 + a.1 * c.2 * d.2 - b.1 * d.2 ^ 2 + b.2 * d.1 * d.2) := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{14}$ (`fddaf2.tex:574-575`). -/
@[simp] theorem splitTypeVKMat_0_3 (a b c d : F × F) :
    splitTypeVKMat a b c d 0 3 = b.2 * c.1 * c.2 ^ 2 - a.2 * c.1 * c.2 * d.2 +
      b.1 * c.2 * d.2 ^ 2 - 2 * b.2 * c.2 * d.1 * d.2 + a.2 * d.1 * d.2 ^ 2 := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{24}$ (`fddaf2.tex:576`). -/
@[simp] theorem splitTypeVKMat_1_3 (a b c d : F × F) :
    splitTypeVKMat a b c d 1 3 =
      d.1 * (-b.1 * c.1 * c.2 + a.2 * c.1 * d.1 + b.1 * d.1 * d.2 - b.2 * d.1 ^ 2) := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{34}$ (`fddaf2.tex:577`). -/
@[simp] theorem splitTypeVKMat_2_3 (a b c d : F × F) :
    splitTypeVKMat a b c d 2 3 =
      -c.2 * (-b.1 * c.1 * c.2 + a.2 * c.1 * d.1 + b.1 * d.1 * d.2 - b.2 * d.1 ^ 2) := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

/-- Formula `(1)` for $k_{44}$ (`fddaf2.tex:578`). -/
@[simp] theorem splitTypeVKMat_3_3 (a b c d : F × F) :
    splitTypeVKMat a b c d 3 3 = a.2 * c.1 ^ 2 * c.2 - b.1 * c.1 * c.2 * d.2 -
      b.2 * c.1 * c.2 * d.1 - a.2 * c.1 * d.1 * d.2 + b.2 * d.1 ^ 2 * d.2 := by
  simp only [splitTypeVKMat_def, splitTypeVCofactor_def, Matrix.mul_apply, Matrix.adjugate_apply,
    Fin.sum_univ_four, splitTypeVMat_apply]
  simp only [Matrix.det_fin_four, Matrix.updateRow_apply, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false, splitTypeVMat_apply]
  ring

end CofactorAndHMat

section SolutionConditions

variable {F : Type*} [Field F]

/-- Condition `(i)` of Theorem 4.1 (`fddaf2.tex:390`): $(a',b',c',d') = t(a,b,c,d)$ for some
$t \in F^\times$. -/
@[expose] def SplitTypeVCond1 (a b c d a' b' c' d' : F × F) : Prop :=
  ∃ t : Fˣ, a' = (t : F) • a ∧ b' = (t : F) • b ∧ c' = (t : F) • c ∧ d' = (t : F) • d

/-- Condition `(ii)` of Theorem 4.1 (`fddaf2.tex:392`): $(a,b,a',b') = m(c,d,c',d')$ for some
$m \in F$. -/
@[expose] def SplitTypeVCond2 (a b c d a' b' c' d' : F × F) : Prop :=
  ∃ m : F, a = m • c ∧ b = m • d ∧ a' = m • c' ∧ b' = m • d'

/-- Condition `(iii)` of Theorem 4.1 (`fddaf2.tex:394`): $b = b' = 0$, $d = d' = 0$, and
$(a_i', c_i') = t_i (a_i, c_i)$ for $t_1, t_2 \in F^\times$. -/
@[expose] def SplitTypeVCond3 (a b c d a' b' c' d' : F × F) : Prop :=
  b = 0 ∧ b' = 0 ∧ d = 0 ∧ d' = 0 ∧
    ∃ t₁ t₂ : Fˣ,
      a'.1 = (t₁ : F) * a.1 ∧ c'.1 = (t₁ : F) * c.1 ∧
      a'.2 = (t₂ : F) * a.2 ∧ c'.2 = (t₂ : F) * c.2

/-- Condition `(iv)` of Theorem 4.1 (`fddaf2.tex:396-403`). -/
@[expose] def SplitTypeVCond4 (a b c d a' b' c' d' : F × F) : Prop :=
  ∃ l l' t₁ t₂ : Fˣ,
    (a.2 = (l : F) * b.2 ∧ b.1 = (l : F) * a.1 ∧
      c.2 = (l : F) * d.2 ∧ d.1 = (l : F) * c.1) ∧
    (a'.2 = (l' : F) * b'.2 ∧ b'.1 = (l' : F) * a'.1 ∧
      c'.2 = (l' : F) * d'.2 ∧ d'.1 = (l' : F) * c'.1) ∧
    (a'.1 = (t₁ : F) * a.1 ∧ b'.2 = (t₁ : F) * b.2 ∧
      c'.1 = (t₁ : F) * c.1 ∧ d'.2 = (t₁ : F) * d.2) ∧
    (a'.2 = (t₂ : F) * a.2 ∧ b'.1 = (t₂ : F) * b.1 ∧
      c'.2 = (t₂ : F) * c.2 ∧ d'.1 = (t₂ : F) * d.1)

/-- In Condition `(iv)`, when $M_{c,d}$ is invertible, $l t_2 = l' t_1$ (`fddaf2.tex:403`). -/
theorem splitTypeVCond4_mul_eq {c d c' d' : F × F} (hc : IsUnit (splitTypeVMat c d))
    {l l' t₁ t₂ : Fˣ}
    (hcd : c.2 = (l : F) * d.2 ∧ d.1 = (l : F) * c.1)
    (hcd' : c'.2 = (l' : F) * d'.2 ∧ d'.1 = (l' : F) * c'.1)
    (ht₁ : c'.1 = (t₁ : F) * c.1 ∧ d'.2 = (t₁ : F) * d.2)
    (ht₂ : c'.2 = (t₂ : F) * c.2 ∧ d'.1 = (t₂ : F) * d.1) :
    l * t₂ = l' * t₁ := by
  have hdet : (splitTypeVMat c d).det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  have hc1_ne : c.1 ≠ 0 := by
    intro h0
    apply hdet
    simp [det_splitTypeVMat, hcd.1, hcd.2, h0]
  ext
  have h2 : (t₂ : F) * ((l : F) * c.1) = (l' : F) * ((t₁ : F) * c.1) := by
    rw [← hcd.2, ← ht₂.2, hcd'.2, ht₁.1]
  have h3 : ((l : F) * (t₂ : F) - (l' : F) * (t₁ : F)) * c.1 = 0 := by
    linear_combination h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hc1_ne)

end SolutionConditions

section Lemmas42To44

variable {F : Type*} [Field F]

/-- Lemma 4.2 (`fddaf2.tex:586`): $k_{21} \ne 0 \iff a_1 d_1 - b_1 c_1 \ne 0$ and $d_1 \ne 0$. -/
theorem k21_ne_zero_iff (a b c d : F × F) :
    splitTypeVKMat a b c d 1 0 ≠ 0 ↔ a.1 * d.1 - b.1 * c.1 ≠ 0 ∧ d.1 ≠ 0 := by
  rw [splitTypeVKMat_1_0, mul_ne_zero_iff, neg_ne_zero, pow_ne_zero_iff (by decide), and_comm]

/-- Lemma 4.2 (`fddaf2.tex:587`): $k_{12} \ne 0 \iff a_2 d_2 - b_2 c_2 \ne 0$ and $d_2 \ne 0$. -/
theorem k12_ne_zero_iff (a b c d : F × F) :
    splitTypeVKMat a b c d 0 1 ≠ 0 ↔ a.2 * d.2 - b.2 * c.2 ≠ 0 ∧ d.2 ≠ 0 := by
  rw [splitTypeVKMat_0_1, mul_ne_zero_iff, neg_ne_zero, pow_ne_zero_iff (by decide), and_comm]

/-- Lemma 4.2 (`fddaf2.tex:588`):
$k_{41} \ne 0 \iff a_1 d_1 - b_1 c_1 \ne 0$ and $c_1 c_2 - d_1 d_2 \ne 0$. -/
theorem k41_ne_zero_iff (a b c d : F × F) :
    splitTypeVKMat a b c d 3 0 ≠ 0 ↔
      a.1 * d.1 - b.1 * c.1 ≠ 0 ∧ c.1 * c.2 - d.1 * d.2 ≠ 0 := by
  rw [splitTypeVKMat_3_0, mul_ne_zero_iff, neg_ne_zero]

/-- Lemma 4.2 (`fddaf2.tex:589`):
$k_{32} \ne 0 \iff a_2 d_2 - b_2 c_2 \ne 0$ and $c_1 c_2 - d_1 d_2 \ne 0$. -/
theorem k32_ne_zero_iff (a b c d : F × F) :
    splitTypeVKMat a b c d 2 1 ≠ 0 ↔
      a.2 * d.2 - b.2 * c.2 ≠ 0 ∧ c.1 * c.2 - d.1 * d.2 ≠ 0 := by
  rw [splitTypeVKMat_2_1, mul_ne_zero_iff, neg_ne_zero]

/-- Lemma 4.3 (`fddaf2.tex:593-596`): under condition $(\star)$, $h_{12} \ne 0$ and $h_{21} = 0$
imply $c_1, c_2, d_1, d_2, c'_1, c'_2, d'_1, d'_2$ are all nonzero. -/
theorem h12_ne_zero_h21_eq_zero_imp
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (ha : starCond a) (hc_star : starCond c) (hd : starCond d)
    (ha' : starCond a') (hc'_star : starCond c') (hd' : starCond d')
    (hh12 : splitTypeVHMat a b c d 0 1 ≠ 0) (hh21 : splitTypeVHMat a b c d 1 0 = 0) :
    c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ d.1 ≠ 0 ∧ d.2 ≠ 0 ∧
      c'.1 ≠ 0 ∧ c'.2 ≠ 0 ∧ d'.1 ≠ 0 ∧ d'.2 ≠ 0 := by
  have hk12 : splitTypeVKMat a b c d 0 1 ≠ 0 :=
    (splitTypeVHMat_entry_ne_zero_iff hc a b 0 1).mp hh12
  have hk12' : splitTypeVKMat a' b' c' d' 0 1 ≠ 0 :=
    (splitTypeVHMat_entry_ne_zero_iff hc' a' b' 0 1).mp (hH ▸ hh12)
  have hk21 : splitTypeVKMat a b c d 1 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc a b 1 0).mp hh21
  have hk21' : splitTypeVKMat a' b' c' d' 1 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 1 0).mp (hH ▸ hh21)
  obtain ⟨ha2d2, hd2⟩ := (k12_ne_zero_iff a b c d).mp hk12
  obtain ⟨ha2d2', hd2'⟩ := (k12_ne_zero_iff a' b' c' d').mp hk12'
  have hd1 : d.1 ≠ 0 := by
    rcases hd with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd h2 hd2
  have hd1' : d'.1 ≠ 0 := by
    rcases hd' with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd h2 hd2'
  have ha1d1 : a.1 * d.1 - b.1 * c.1 = 0 := by
    by_contra hne
    exact ((k21_ne_zero_iff a b c d).mpr ⟨hne, hd1⟩) hk21
  have ha1d1' : a'.1 * d'.1 - b'.1 * c'.1 = 0 := by
    by_contra hne
    exact ((k21_ne_zero_iff a' b' c' d').mpr ⟨hne, hd1'⟩) hk21'
  have hc12 : c.1 ≠ 0 ∧ c.2 ≠ 0 := by
    rcases hc_star with hne | ⟨hc1, hc2⟩
    · exact hne
    · exfalso
      have ha1 : a.1 = 0 := by
        have : a.1 * d.1 = 0 := by linear_combination ha1d1 + b.1 * hc1
        exact (mul_eq_zero.mp this).resolve_right hd1
      have ha2 : a.2 = 0 := by
        rcases ha with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd ha1 h1
        · exact h2
      apply ha2d2
      simp [ha2, hc2]
  have hc12' : c'.1 ≠ 0 ∧ c'.2 ≠ 0 := by
    rcases hc'_star with hne | ⟨hc1', hc2'⟩
    · exact hne
    · exfalso
      have ha1' : a'.1 = 0 := by
        have : a'.1 * d'.1 = 0 := by linear_combination ha1d1' + b'.1 * hc1'
        exact (mul_eq_zero.mp this).resolve_right hd1'
      have ha2' : a'.2 = 0 := by
        rcases ha' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd ha1' h1
        · exact h2
      apply ha2d2'
      simp [ha2', hc2']
  exact ⟨hc12.1, hc12.2, hd1, hd2, hc12'.1, hc12'.2, hd1', hd2'⟩

/-- Lemma 4.4, first part (`fddaf2.tex:619`):
$h_{21} = 0$, $c'_1 = c'_2 = 0$, $d'_1 d'_2 \ne 0 \implies h_{23} = 0$. -/
theorem h21_eq_zero_c'_zero_imp_h23_zero
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc' : IsUnit (splitTypeVMat c' d'))
    (hh21 : splitTypeVHMat a b c d 1 0 = 0)
    (hc'1 : c'.1 = 0) (hd'1 : d'.1 ≠ 0) :
    splitTypeVHMat a b c d 1 2 = 0 := by
  have hk21' : splitTypeVKMat a' b' c' d' 1 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 1 0).mp (hH ▸ hh21)
  rw [splitTypeVKMat_1_0, hc'1] at hk21'
  have ha'1 : a'.1 = 0 := by
    have hmul : d'.1 ^ 3 * a'.1 = 0 := by linear_combination -hk21'
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hd'1)
  have hk23' : splitTypeVKMat a' b' c' d' 1 2 = 0 := by simp [hc'1, ha'1]
  have hh23' : splitTypeVHMat a' b' c' d' 1 2 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 1 2).mpr hk23'
  exact hH.symm ▸ hh23'

/-- Lemma 4.4, second part (`fddaf2.tex:620`):
$h_{21} = 0$, $d_1 d_2 \ne 0$, $c'_1 c'_2 \ne 0$, $d'_1 = d'_2 = 0 \implies h_{23} = 0$. -/
theorem h21_eq_zero_d'_zero_imp_h23_zero
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hh21 : splitTypeVHMat a b c d 1 0 = 0)
    (hd1 : d.1 ≠ 0)
    (hc'1 : c'.1 ≠ 0) (hc'2 : c'.2 ≠ 0) (hd'1 : d'.1 = 0) (hd'2 : d'.2 = 0) :
    splitTypeVHMat a b c d 1 2 = 0 := by
  have hk21 : splitTypeVKMat a b c d 1 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc a b 1 0).mp hh21
  have ha1d1 : a.1 * d.1 - b.1 * c.1 = 0 := by
    by_contra hne
    exact ((k21_ne_zero_iff a b c d).mpr ⟨hne, hd1⟩) hk21
  have hh41 : splitTypeVHMat a b c d 3 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc a b 3 0).mpr (by simp [ha1d1])
  have hk41' : splitTypeVKMat a' b' c' d' 3 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 3 0).mp (hH ▸ hh41)
  rw [splitTypeVKMat_3_0, hd'1, hd'2] at hk41'
  have hb'1 : b'.1 = 0 := by
    have hmul : b'.1 * c'.1 ^ 2 * c'.2 = 0 := by linear_combination hk41'
    have h1 : b'.1 * c'.1 ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_right hc'2
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hc'1)
  have hh23' : splitTypeVHMat a' b' c' d' 1 2 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 1 2).mpr (by simp [hd'1, hd'2, hb'1])
  exact hH.symm ▸ hh23'

end Lemmas42To44

section SufficiencyAndCase1

variable {F : Type*} [Field F]

private theorem splitTypeVHMat_eq_of_mul_eq
    {a b c d a' b' c' d' : F × F}
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (H₀ : Matrix (Fin 4) (Fin 4) F)
    (h1 : splitTypeVMat c d * H₀ = splitTypeVMat a b)
    (h2 : splitTypeVMat c' d' * H₀ = splitTypeVMat a' b') :
    splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d' := by
  have hdet : (splitTypeVMat c d).det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  have hdet' : (splitTypeVMat c' d').det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c' d').mp hc'
  have hL : splitTypeVHMat a b c d = H₀ := by
    rw [splitTypeVHMat_def, ← h1, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.one_mul]
  have hR : splitTypeVHMat a' b' c' d' = H₀ := by
    rw [splitTypeVHMat_def, ← h2, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet'.isUnit, Matrix.one_mul]
  rw [hL, hR]

private noncomputable def splitTypeVCond4H₀ (a b c d : F × F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a.1 / c.1
    | 0, 3 => -(a.1 * d.2 - b.2 * c.1) / c.1 ^ 2
    | 1, 1 => b.2 / d.2
    | 1, 2 => (a.1 * d.2 - b.2 * c.1) / d.2 ^ 2
    | 2, 2 => b.2 / d.2
    | 3, 3 => a.1 / c.1
    | _, _ => 0

private theorem splitTypeVMat_mul_cond4H₀
    {a b c d : F × F} {l : F}
    (hab : a.2 = l * b.2 ∧ b.1 = l * a.1)
    (hcd : c.2 = l * d.2 ∧ d.1 = l * c.1)
    (hc1 : c.1 ≠ 0) (hd2 : d.2 ≠ 0) :
    splitTypeVMat c d * splitTypeVCond4H₀ a b c d = splitTypeVMat a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitTypeVCond4H₀, Matrix.mul_apply, Fin.sum_univ_four,
      hab.1, hab.2, hcd.1, hcd.2] <;>
    field_simp <;> ring

/-- Sufficiency direction of Theorem 4.1 (`fddaf2.tex:410-486`): any of conditions `(i)`–`(iv)`
implies $M_{c,d}^{-1} M_{a,b} = M_{c',d'}^{-1} M_{a',b'}$. -/
theorem splitTypeVHMat_eq_of_cond
    {a b c d a' b' c' d' : F × F}
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hcond : SplitTypeVCond1 a b c d a' b' c' d' ∨
      SplitTypeVCond2 a b c d a' b' c' d' ∨
      SplitTypeVCond3 a b c d a' b' c' d' ∨
      SplitTypeVCond4 a b c d a' b' c' d') :
    splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d' := by
  have hdet : (splitTypeVMat c d).det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  have hdet' : (splitTypeVMat c' d').det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c' d').mp hc'
  rcases hcond with h1 | h2 | h3 | h4
  · obtain ⟨t, ha', hb', hc_eq, hd_eq⟩ := h1
    have hMab : splitTypeVMat a' b' = (t : F) • splitTypeVMat a b := by
      rw [ha', hb', splitTypeVMat_smul]
    have hMcd : splitTypeVMat c' d' = (t : F) • splitTypeVMat c d := by
      rw [hc_eq, hd_eq, splitTypeVMat_smul]
    have hmul : splitTypeVMat c' d' * splitTypeVHMat a b c d = splitTypeVMat a' b' := by
      rw [hMcd, hMab, splitTypeVHMat_def, smul_mul_assoc, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mul]
    rw [splitTypeVHMat_def (a := a') (b := b') (c := c') (d := d'), ← hmul,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet'.isUnit, Matrix.one_mul]
  · obtain ⟨m, ha, hb, ha', hb'⟩ := h2
    refine splitTypeVHMat_eq_of_mul_eq hc hc' (m • 1) ?_ ?_
    · rw [Matrix.mul_smul, Matrix.mul_one, ← splitTypeVMat_smul, ha, hb]
    · rw [Matrix.mul_smul, Matrix.mul_one, ← splitTypeVMat_smul, ha', hb']
  · obtain ⟨hb, hb', hd, hd', t₁, t₂, ha1', hc1', ha2', hc2'⟩ := h3
    have hc1 : c.1 ≠ 0 := by
      intro h0; apply hdet; simp [det_splitTypeVMat, hd, h0]
    have hc2 : c.2 ≠ 0 := by
      intro h0; apply hdet; simp [det_splitTypeVMat, hd, h0]
    let H₀ : Matrix (Fin 4) (Fin 4) F :=
      Matrix.diagonal ![a.1 / c.1, a.2 / c.2, a.1 / c.1, a.2 / c.2]
    refine splitTypeVHMat_eq_of_mul_eq hc hc' H₀ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [H₀, Matrix.mul_apply, Fin.sum_univ_four, hb, hd] <;> field_simp
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [H₀, Matrix.mul_apply, Fin.sum_univ_four, hb', hd', ha1', hc1', ha2', hc2'] <;>
        field_simp
  · obtain ⟨l, l', t₁, _, h_unp, h_pri, ht₁, _⟩ := h4
    have hc1 : c.1 ≠ 0 := by
      intro h0; apply hdet; simp [det_splitTypeVMat, h_unp.2.2.1, h_unp.2.2.2, h0]
    have hd2 : d.2 ≠ 0 := by
      intro h0; apply hdet; simp [det_splitTypeVMat, h_unp.2.2.1, h_unp.2.2.2, h0]
    have hc1' : c'.1 ≠ 0 := by rw [ht₁.2.2.1]; exact mul_ne_zero t₁.ne_zero hc1
    have hd2' : d'.2 ≠ 0 := by rw [ht₁.2.2.2]; exact mul_ne_zero t₁.ne_zero hd2
    have hH₀_eq : splitTypeVCond4H₀ a' b' c' d' = splitTypeVCond4H₀ a b c d := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [splitTypeVCond4H₀, ht₁.1, ht₁.2.1, ht₁.2.2.1, ht₁.2.2.2] <;> field_simp
    refine splitTypeVHMat_eq_of_mul_eq hc hc' (splitTypeVCond4H₀ a b c d) ?_ ?_
    · exact splitTypeVMat_mul_cond4H₀ ⟨h_unp.1, h_unp.2.1⟩ ⟨h_unp.2.2.1, h_unp.2.2.2⟩ hc1 hd2
    · rw [← hH₀_eq]
      exact splitTypeVMat_mul_cond4H₀ ⟨h_pri.1, h_pri.2.1⟩ ⟨h_pri.2.2.1, h_pri.2.2.2⟩ hc1' hd2'

private theorem splitTypeVCond1_of_cd_proportional
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d))
    (t : Fˣ)
    (hc' : c' = (t : F) • c) (hd' : d' = (t : F) • d) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  have hdet : (splitTypeVMat c d).det ≠ 0 :=
    (isUnit_splitTypeVMat_iff_det_ne_zero c d).mp hc
  have hMcd : splitTypeVMat c' d' = (t : F) • splitTypeVMat c d := by
    rw [hc', hd', splitTypeVMat_smul]
  have hMab : splitTypeVMat a' b' = (t : F) • splitTypeVMat a b := by
    calc splitTypeVMat a' b'
        = splitTypeVMat c' d' * splitTypeVHMat a' b' c' d' := by
            rw [splitTypeVHMat_def, ← Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ (by
                rw [hMcd, Matrix.det_smul, Fintype.card_fin]
                exact (mul_ne_zero (pow_ne_zero 4 t.ne_zero) hdet).isUnit),
              Matrix.one_mul]
      _ = ((t : F) • splitTypeVMat c d) * splitTypeVHMat a b c d := by rw [hMcd, hH]
      _ = (t : F) • splitTypeVMat a b := by
            rw [smul_mul_assoc, splitTypeVHMat_def, ← Matrix.mul_assoc,
              Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.one_mul]
  refine ⟨t, ?_, ?_, hc', hd'⟩
  · ext
    · simpa using congrFun (congrFun hMab 0) 0
    · simpa using congrFun (congrFun hMab 1) 1
  · ext
    · simpa using congrFun (congrFun hMab 1) 2
    · simpa using congrFun (congrFun hMab 0) 3

private theorem splitTypeV_necessity_case1_1
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d))
    (hd1 : d.1 ≠ 0) (hd2 : d.2 ≠ 0) (hd1' : d'.1 ≠ 0)
    (heq2 : c.1 * d'.2 = c'.1 * d.2) (heq3 : c.2 * d'.1 = c'.2 * d.1)
    (heq4 : (c.1 * c.2 - d.1 * d.2) * d'.1 ^ 2 = (c'.1 * c'.2 - d'.1 * d'.2) * d.1 ^ 2)
    (heq5 : (c.1 * c.2 - d.1 * d.2) * d'.2 ^ 2 = (c'.1 * c'.2 - d'.1 * d'.2) * d.2 ^ 2)
    (hcd : c.1 * c.2 - d.1 * d.2 ≠ 0) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  have hsq : (d.2 * d'.1) ^ 2 = (d'.2 * d.1) ^ 2 := by
    have hmul : (c.1 * c.2 - d.1 * d.2) * ((d.2 * d'.1) ^ 2 - (d'.2 * d.1) ^ 2) = 0 := by
      linear_combination d.2 ^ 2 * heq4 - d.1 ^ 2 * heq5
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcd)
  have hpos_branch : d.2 * d'.1 = d'.2 * d.1 → SplitTypeVCond1 a b c d a' b' c' d' := by
    intro h6
    let t : Fˣ := Units.mk0 (d'.1 / d.1) (div_ne_zero hd1' hd1)
    have ht_d1 : d'.1 = (t : F) * d.1 := by simp [t, div_mul_cancel₀ _ hd1]
    have ht_d2 : d'.2 = (t : F) * d.2 := by
      have : (d'.2 - (t : F) * d.2) * d.1 = 0 := by linear_combination -h6 + d.2 * ht_d1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd1)
    have ht_c1 : c'.1 = (t : F) * c.1 := by
      have : (c'.1 - (t : F) * c.1) * d.2 = 0 := by linear_combination -heq2 + c.1 * ht_d2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd2)
    have ht_c2 : c'.2 = (t : F) * c.2 := by
      have : (c'.2 - (t : F) * c.2) * d.1 = 0 := by linear_combination -heq3 + c.2 * ht_d1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd1)
    refine splitTypeVCond1_of_cd_proportional hH hc t ?_ ?_
    · ext <;> simp [ht_c1, ht_c2]
    · ext <;> simp [ht_d1, ht_d2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h6 | h7
  · exact hpos_branch h6
  · by_cases htwo : (2 : F) = 0
    · apply hpos_branch
      have hneg : -(d'.2 * d.1) = d'.2 * d.1 := by
        calc -(d'.2 * d.1) = -(d'.2 * d.1) + (2 : F) * (d'.2 * d.1) := by simp [htwo]
          _ = d'.2 * d.1 := by ring
      rw [h7, hneg]
    · exfalso
      set t : F := d'.1 / d.1
      have ht_d1 : d'.1 = t * d.1 := (div_mul_cancel₀ _ hd1).symm
      have ht_d2 : d'.2 = -t * d.2 := by
        have hzero : (d'.2 + t * d.2) * d.1 = 0 := by
          calc (d'.2 + t * d.2) * d.1 = d'.2 * d.1 + d.2 * (t * d.1) := by ring
            _ = d'.2 * d.1 + d.2 * d'.1 := by rw [← ht_d1]
            _ = 0 := by linear_combination h7
        rw [neg_mul]
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hzero).resolve_right hd1)
      have ht_c1 : c'.1 = -t * c.1 := by
        have : (c'.1 + t * c.1) * d.2 = 0 := by linear_combination -heq2 + c.1 * ht_d2
        rw [neg_mul]
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_right hd2)
      have ht_c2 : c'.2 = t * c.2 := by
        have : (c'.2 - t * c.2) * d.1 = 0 := by linear_combination -heq3 + c.2 * ht_d1
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hd1)
      have hcontra : (2 : F) * (c.1 * c.2 - d.1 * d.2) * d'.1 ^ 2 = 0 := by
        calc (2 : F) * (c.1 * c.2 - d.1 * d.2) * d'.1 ^ 2
            = (c.1 * c.2 - d.1 * d.2) * d'.1 ^ 2 +
                (c'.1 * c'.2 - d'.1 * d'.2) * d.1 ^ 2 := by rw [← heq4]; ring
          _ = (c.1 * c.2 - d.1 * d.2) * (t * d.1) ^ 2 +
                ((-t * c.1) * (t * c.2) - (t * d.1) * (-t * d.2)) * d.1 ^ 2 := by
                  rw [ht_d1, ht_d2, ht_c1, ht_c2]
          _ = 0 := by ring
      have h1 : (2 : F) * (c.1 * c.2 - d.1 * d.2) = 0 :=
        (mul_eq_zero.mp hcontra).resolve_right (pow_ne_zero 2 hd1')
      exact hcd ((mul_eq_zero.mp h1).resolve_left htwo)

private theorem splitTypeVHMat_case1_2_entries
    {a b c d : F × F} {l : F}
    (hl : l ≠ 0) (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0)
    (hcd : d.1 * d.2 = c.1 * c.2)
    (hd2_eq : d.2 = l * c.1) (hc2_eq : c.2 = l * d.1) :
    splitTypeVHMat a b c d 0 0 = a.1 / c.1 ∧
      splitTypeVHMat a b c d 1 1 = a.2 / c.2 ∧
      splitTypeVHMat a b c d 2 2 - splitTypeVHMat a b c d 0 0 = -(a.1 - l⁻¹ * b.2) / c.1 ∧
      splitTypeVHMat a b c d 3 3 - splitTypeVHMat a b c d 1 1 = -(a.2 - l * b.1) / c.2 ∧
      splitTypeVHMat a b c d 1 0 =
        l⁻¹ ^ 3 * (a.1 / c.1 - l * (b.1 / c.2)) * (c.2 / c.1) := by
  have hd1_eq : d.1 = l⁻¹ * c.2 := by rw [hc2_eq]; field_simp
  have hdet_eq : (splitTypeVMat c d).det = -c.1 ^ 2 * c.2 ^ 2 := by
    rw [det_splitTypeVMat]
    calc c.1 ^ 2 * c.2 ^ 2 - 3 * c.1 * c.2 * d.1 * d.2 + d.1 ^ 2 * d.2 ^ 2
        = c.1 ^ 2 * c.2 ^ 2 - 3 * c.1 * c.2 * (d.1 * d.2) + (d.1 * d.2) ^ 2 := by ring
      _ = c.1 ^ 2 * c.2 ^ 2 - 3 * c.1 * c.2 * (c.1 * c.2) + (c.1 * c.2) ^ 2 := by rw [hcd]
      _ = -c.1 ^ 2 * c.2 ^ 2 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hk00 : splitTypeVKMat a b c d 0 0 = -a.1 * c.1 * c.2 ^ 2 := by
      rw [splitTypeVKMat_0_0]
      calc a.1 * c.1 * c.2 ^ 2 - b.1 * c.1 * c.2 * d.2 -
            2 * a.1 * c.2 * d.1 * d.2 + b.1 * d.1 * d.2 ^ 2
          = a.1 * c.1 * c.2 ^ 2 - b.1 * c.1 * c.2 * d.2 -
              2 * a.1 * c.2 * (d.1 * d.2) + b.1 * (d.1 * d.2) * d.2 := by ring
        _ = a.1 * c.1 * c.2 ^ 2 - b.1 * c.1 * c.2 * d.2 -
              2 * a.1 * c.2 * (c.1 * c.2) + b.1 * (c.1 * c.2) * d.2 := by rw [hcd]
        _ = -a.1 * c.1 * c.2 ^ 2 := by ring
    rw [splitTypeVHMat_apply, hdet_eq, hk00]; field_simp
  · have hk11 : splitTypeVKMat a b c d 1 1 = -a.2 * c.1 ^ 2 * c.2 := by
      rw [splitTypeVKMat_1_1]
      calc a.2 * c.1 ^ 2 * c.2 - b.2 * c.1 * c.2 * d.1 -
            2 * a.2 * c.1 * d.1 * d.2 + b.2 * d.1 ^ 2 * d.2
          = a.2 * c.1 ^ 2 * c.2 - b.2 * c.1 * c.2 * d.1 -
              2 * a.2 * c.1 * (d.1 * d.2) + b.2 * d.1 * (d.1 * d.2) := by ring
        _ = a.2 * c.1 ^ 2 * c.2 - b.2 * c.1 * c.2 * d.1 -
              2 * a.2 * c.1 * (c.1 * c.2) + b.2 * d.1 * (c.1 * c.2) := by rw [hcd]
        _ = -a.2 * c.1 ^ 2 * c.2 := by ring
    rw [splitTypeVHMat_apply, hdet_eq, hk11]; field_simp
  · have hk_sub : splitTypeVKMat a b c d 2 2 - splitTypeVKMat a b c d 0 0 =
        c.1 * c.2 ^ 2 * (a.1 - l⁻¹ * b.2) := by
      rw [splitTypeVKMat_2_2, splitTypeVKMat_0_0]
      calc a.1 * c.1 * c.2 ^ 2 - b.1 * c.1 * c.2 * d.2 - b.2 * c.1 * c.2 * d.1 -
            a.1 * c.2 * d.1 * d.2 + b.1 * d.1 * d.2 ^ 2 -
            (a.1 * c.1 * c.2 ^ 2 - b.1 * c.1 * c.2 * d.2 -
              2 * a.1 * c.2 * d.1 * d.2 + b.1 * d.1 * d.2 ^ 2)
          = -b.2 * (c.1 * c.2) * d.1 + a.1 * c.2 * (d.1 * d.2) := by ring
        _ = -b.2 * (c.1 * c.2) * d.1 + a.1 * c.2 * (c.1 * c.2) := by rw [hcd]
        _ = c.1 * c.2 ^ 2 * (a.1 - l⁻¹ * b.2) := by rw [hd1_eq]; ring
    rw [splitTypeVHMat_apply, splitTypeVHMat_apply, ← mul_sub, hdet_eq, hk_sub]; field_simp
  · have hk_sub : splitTypeVKMat a b c d 3 3 - splitTypeVKMat a b c d 1 1 =
        c.1 ^ 2 * c.2 * (a.2 - l * b.1) := by
      rw [splitTypeVKMat_3_3, splitTypeVKMat_1_1]
      calc a.2 * c.1 ^ 2 * c.2 - b.1 * c.1 * c.2 * d.2 - b.2 * c.1 * c.2 * d.1 -
            a.2 * c.1 * d.1 * d.2 + b.2 * d.1 ^ 2 * d.2 -
            (a.2 * c.1 ^ 2 * c.2 - b.2 * c.1 * c.2 * d.1 -
              2 * a.2 * c.1 * d.1 * d.2 + b.2 * d.1 ^ 2 * d.2)
          = -b.1 * (c.1 * c.2) * d.2 + a.2 * c.1 * (d.1 * d.2) := by ring
        _ = -b.1 * (c.1 * c.2) * d.2 + a.2 * c.1 * (c.1 * c.2) := by rw [hcd]
        _ = c.1 ^ 2 * c.2 * (a.2 - l * b.1) := by rw [hd2_eq]; ring
    rw [splitTypeVHMat_apply, splitTypeVHMat_apply, ← mul_sub, hdet_eq, hk_sub]; field_simp
  · rw [splitTypeVHMat_apply, hdet_eq, splitTypeVKMat_1_0, hd1_eq]; field_simp

private theorem splitTypeV_necessity_case1_2
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hh21 : splitTypeVHMat a b c d 1 0 ≠ 0)
    (ha1d1 : a.1 * d.1 - b.1 * c.1 ≠ 0) (ha1d1' : a'.1 * d'.1 - b'.1 * c'.1 ≠ 0)
    (hd1 : d.1 ≠ 0) (hd2 : d.2 ≠ 0) (hd1' : d'.1 ≠ 0) (hd2' : d'.2 ≠ 0)
    (heq2 : c.1 * d'.2 = c'.1 * d.2)
    (hh41 : splitTypeVHMat a b c d 3 0 = 0) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  have hk41 : splitTypeVKMat a b c d 3 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc a b 3 0).mp hh41
  have hk41' : splitTypeVKMat a' b' c' d' 3 0 = 0 :=
    (splitTypeVHMat_entry_eq_zero_iff hc' a' b' 3 0).mp (hH ▸ hh41)
  have hcd : d.1 * d.2 = c.1 * c.2 := by
    by_contra hne
    have hne' : c.1 * c.2 - d.1 * d.2 ≠ 0 := fun h ↦ hne (sub_eq_zero.mp h).symm
    exact ((k41_ne_zero_iff a b c d).mpr ⟨ha1d1, hne'⟩) hk41
  have hcd' : d'.1 * d'.2 = c'.1 * c'.2 := by
    by_contra hne
    have hne' : c'.1 * c'.2 - d'.1 * d'.2 ≠ 0 := fun h ↦ hne (sub_eq_zero.mp h).symm
    exact ((k41_ne_zero_iff a' b' c' d').mpr ⟨ha1d1', hne'⟩) hk41'
  have hc1 : c.1 ≠ 0 := by
    intro h0; have : d.1 * d.2 = 0 := by rw [hcd, h0, zero_mul]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd1
    · exact absurd h hd2
  have hc2 : c.2 ≠ 0 := by
    intro h0; have : d.1 * d.2 = 0 := by rw [hcd, h0, mul_zero]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd1
    · exact absurd h hd2
  have hc1' : c'.1 ≠ 0 := by
    intro h0; have : d'.1 * d'.2 = 0 := by rw [hcd', h0, zero_mul]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd1'
    · exact absurd h hd2'
  have hc2' : c'.2 ≠ 0 := by
    intro h0; have : d'.1 * d'.2 = 0 := by rw [hcd', h0, mul_zero]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd1'
    · exact absurd h hd2'
  let l : F := d.2 / c.1
  have hl : l ≠ 0 := div_ne_zero hd2 hc1
  have hd2_eq : d.2 = l * c.1 := (div_mul_cancel₀ _ hc1).symm
  have hc2_eq : c.2 = l * d.1 := by
    have : (c.2 - l * d.1) * c.1 = 0 := by linear_combination -hcd + d.1 * hd2_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hc1)
  have hd2'_eq : d'.2 = l * c'.1 := by
    have : (d'.2 - l * c'.1) * c.1 = 0 := by linear_combination heq2 + c'.1 * hd2_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hc1)
  have hc2'_eq : c'.2 = l * d'.1 := by
    have : (c'.2 - l * d'.1) * c'.1 = 0 := by linear_combination -hcd' + d'.1 * hd2'_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hc1')
  obtain ⟨hh00, hh11, hh22_sub, hh33_sub, hh10⟩ :=
    splitTypeVHMat_case1_2_entries (a := a) (b := b) hl hc1 hc2 hcd hd2_eq hc2_eq
  obtain ⟨hh00', hh11', hh22_sub', hh33_sub', hh10'⟩ :=
    splitTypeVHMat_case1_2_entries (a := a') (b := b') hl hc1' hc2' hcd' hd2'_eq hc2'_eq
  have heq8 : a.1 / c.1 = a'.1 / c'.1 := by rw [← hh00, ← hh00', hH]
  have heq9 : a.2 / c.2 = a'.2 / c'.2 := by rw [← hh11, ← hh11', hH]
  have heq10 : (a.1 - l⁻¹ * b.2) / c.1 = (a'.1 - l⁻¹ * b'.2) / c'.1 := by
    have hsub : -(a.1 - l⁻¹ * b.2) / c.1 = -(a'.1 - l⁻¹ * b'.2) / c'.1 := by
      rw [← hh22_sub, ← hh22_sub', hH]
    rw [neg_div, neg_div] at hsub
    exact neg_inj.mp hsub
  have heq11 : (a.2 - l * b.1) / c.2 = (a'.2 - l * b'.1) / c'.2 := by
    have hsub : -(a.2 - l * b.1) / c.2 = -(a'.2 - l * b'.1) / c'.2 := by
      rw [← hh33_sub, ← hh33_sub', hH]
    rw [neg_div, neg_div] at hsub
    exact neg_inj.mp hsub
  have heq13 : b.2 / c.1 = b'.2 / c'.1 := by
    have hdiff : l⁻¹ * (b.2 / c.1) = l⁻¹ * (b'.2 / c'.1) := by
      calc l⁻¹ * (b.2 / c.1) = a.1 / c.1 - (a.1 - l⁻¹ * b.2) / c.1 := by ring
        _ = a'.1 / c'.1 - (a'.1 - l⁻¹ * b'.2) / c'.1 := by rw [heq8, heq10]
        _ = l⁻¹ * (b'.2 / c'.1) := by ring
    exact mul_left_cancel₀ (inv_ne_zero hl) hdiff
  have heq14 : b.1 / c.2 = b'.1 / c'.2 := by
    have hdiff : l * (b.1 / c.2) = l * (b'.1 / c'.2) := by
      calc l * (b.1 / c.2) = a.2 / c.2 - (a.2 - l * b.1) / c.2 := by ring
        _ = a'.2 / c'.2 - (a'.2 - l * b'.1) / c'.2 := by rw [heq9, heq11]
        _ = l * (b'.1 / c'.2) := by ring
    exact mul_left_cancel₀ hl hdiff
  have heq12 : l⁻¹ ^ 3 * (a.1 / c.1 - l * (b.1 / c.2)) * (c.2 / c.1) =
      l⁻¹ ^ 3 * (a'.1 / c'.1 - l * (b'.1 / c'.2)) * (c'.2 / c'.1) := by
    rw [← hh10, ← hh10', hH]
  have hfac_ne : l⁻¹ ^ 3 * (a.1 / c.1 - l * (b.1 / c.2)) ≠ 0 := by
    intro h0; apply hh21; rw [hh10, h0, zero_mul]
  have heq15 : c.2 / c.1 = c'.2 / c'.1 := by
    rw [← heq8, ← heq14] at heq12
    exact mul_left_cancel₀ hfac_ne heq12
  let t : Fˣ := Units.mk0 (c'.1 / c.1) (div_ne_zero hc1' hc1)
  have ht_c1 : c'.1 = (t : F) * c.1 := by simp [t, div_mul_cancel₀ _ hc1]
  have ht_c2 : c'.2 = (t : F) * c.2 := by
    have : c'.2 = (c.2 / c.1) * c'.1 := by rw [heq15]; exact (div_mul_cancel₀ _ hc1').symm
    rw [this, ht_c1]; field_simp [hc1]
  have ht_d2 : d'.2 = (t : F) * d.2 := by rw [hd2'_eq, hd2_eq, ht_c1]; ring
  have ht_d1 : d'.1 = (t : F) * d.1 := by
    have : d'.1 = l⁻¹ * c'.2 := by rw [hc2'_eq]; field_simp
    have h1 : d.1 = l⁻¹ * c.2 := by rw [hc2_eq]; field_simp
    rw [this, h1, ht_c2]; ring
  have ht_a1 : a'.1 = (t : F) * a.1 := by
    have : a'.1 = (a.1 / c.1) * c'.1 := by rw [heq8]; exact (div_mul_cancel₀ _ hc1').symm
    rw [this, ht_c1]; field_simp [hc1]
  have ht_a2 : a'.2 = (t : F) * a.2 := by
    have : a'.2 = (a.2 / c.2) * c'.2 := by rw [heq9]; exact (div_mul_cancel₀ _ hc2').symm
    rw [this, ht_c2]; field_simp [hc2]
  have ht_b2 : b'.2 = (t : F) * b.2 := by
    have : b'.2 = (b.2 / c.1) * c'.1 := by rw [heq13]; exact (div_mul_cancel₀ _ hc1').symm
    rw [this, ht_c1]; field_simp [hc1]
  have ht_b1 : b'.1 = (t : F) * b.1 := by
    have : b'.1 = (b.1 / c.2) * c'.2 := by rw [heq14]; exact (div_mul_cancel₀ _ hc2').symm
    rw [this, ht_c2]; field_simp [hc2]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · ext <;> simp [ht_a1, ht_a2]
  · ext <;> simp [ht_b1, ht_b2]
  · ext <;> simp [ht_c1, ht_c2]
  · ext <;> simp [ht_d1, ht_d2]

/-- Necessity Case (1) of Theorem 4.1 (`fddaf2.tex:647-778`): if $M_{c,d}^{-1} M_{a,b} =
M_{c',d'}^{-1} M_{a',b'}$ with $h_{21} \ne 0$ and $h_{12} \ne 0$, then Condition `(i)` holds. -/
theorem splitTypeV_necessity_case1
    {a b c d a' b' c' d' : F × F}
    (hH : splitTypeVHMat a b c d = splitTypeVHMat a' b' c' d')
    (hc : IsUnit (splitTypeVMat c d)) (hc' : IsUnit (splitTypeVMat c' d'))
    (hh21 : splitTypeVHMat a b c d 1 0 ≠ 0) (hh12 : splitTypeVHMat a b c d 0 1 ≠ 0) :
    SplitTypeVCond1 a b c d a' b' c' d' := by
  have hk21 : splitTypeVKMat a b c d 1 0 ≠ 0 :=
    (splitTypeVHMat_entry_ne_zero_iff hc a b 1 0).mp hh21
  have hk21' : splitTypeVKMat a' b' c' d' 1 0 ≠ 0 :=
    (splitTypeVHMat_entry_ne_zero_iff hc' a' b' 1 0).mp (hH ▸ hh21)
  have hk12 : splitTypeVKMat a b c d 0 1 ≠ 0 :=
    (splitTypeVHMat_entry_ne_zero_iff hc a b 0 1).mp hh12
  have hk12' : splitTypeVKMat a' b' c' d' 0 1 ≠ 0 :=
    (splitTypeVHMat_entry_ne_zero_iff hc' a' b' 0 1).mp (hH ▸ hh12)
  obtain ⟨ha1d1, hd1⟩ := (k21_ne_zero_iff a b c d).mp hk21
  obtain ⟨ha1d1', hd1'⟩ := (k21_ne_zero_iff a' b' c' d').mp hk21'
  obtain ⟨ha2d2, hd2⟩ := (k12_ne_zero_iff a b c d).mp hk12
  obtain ⟨ha2d2', hd2'⟩ := (k12_ne_zero_iff a' b' c' d').mp hk12'
  have hdiv2 : splitTypeVKMat a b c d 3 1 / splitTypeVKMat a b c d 0 1 =
      splitTypeVKMat a' b' c' d' 3 1 / splitTypeVKMat a' b' c' d' 0 1 := by
    rw [← splitTypeVHMat_entry_div_eq a b c d 3 1 0 1 hh12,
      ← splitTypeVHMat_entry_div_eq a' b' c' d' 3 1 0 1 (hH ▸ hh12), hH]
  have hdiv3 : splitTypeVKMat a b c d 2 0 / splitTypeVKMat a b c d 1 0 =
      splitTypeVKMat a' b' c' d' 2 0 / splitTypeVKMat a' b' c' d' 1 0 := by
    rw [← splitTypeVHMat_entry_div_eq a b c d 2 0 1 0 hh21,
      ← splitTypeVHMat_entry_div_eq a' b' c' d' 2 0 1 0 (hH ▸ hh21), hH]
  have hdiv4 : splitTypeVKMat a b c d 3 0 / splitTypeVKMat a b c d 1 0 =
      splitTypeVKMat a' b' c' d' 3 0 / splitTypeVKMat a' b' c' d' 1 0 := by
    rw [← splitTypeVHMat_entry_div_eq a b c d 3 0 1 0 hh21,
      ← splitTypeVHMat_entry_div_eq a' b' c' d' 3 0 1 0 (hH ▸ hh21), hH]
  have hdiv5 : splitTypeVKMat a b c d 2 1 / splitTypeVKMat a b c d 0 1 =
      splitTypeVKMat a' b' c' d' 2 1 / splitTypeVKMat a' b' c' d' 0 1 := by
    rw [← splitTypeVHMat_entry_div_eq a b c d 2 1 0 1 hh12,
      ← splitTypeVHMat_entry_div_eq a' b' c' d' 2 1 0 1 (hH ▸ hh12), hH]
  have heq2 : c.1 * d'.2 = c'.1 * d.2 := by
    simp only [splitTypeVKMat_3_1, splitTypeVKMat_0_1] at hdiv2
    have hmul : c.1 * d.2 * (a.2 * d.2 - b.2 * c.2) * (-d'.2 ^ 2 * (a'.2 * d'.2 - b'.2 * c'.2)) =
        c'.1 * d'.2 * (a'.2 * d'.2 - b'.2 * c'.2) * (-d.2 ^ 2 * (a.2 * d.2 - b.2 * c.2)) :=
      (div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd2)) ha2d2)
        (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd2')) ha2d2')).mp hdiv2
    have hfac : (c.1 * d'.2 - c'.1 * d.2) *
        (d.2 * d'.2 * (a.2 * d.2 - b.2 * c.2) * (a'.2 * d'.2 - b'.2 * c'.2)) = 0 := by
      linear_combination -hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hd2 hd2') ha2d2) ha2d2'))
  have heq3 : c.2 * d'.1 = c'.2 * d.1 := by
    simp only [splitTypeVKMat_2_0, splitTypeVKMat_1_0] at hdiv3
    have hmul : c.2 * d.1 * (a.1 * d.1 - b.1 * c.1) * (-d'.1 ^ 2 * (a'.1 * d'.1 - b'.1 * c'.1)) =
        c'.2 * d'.1 * (a'.1 * d'.1 - b'.1 * c'.1) * (-d.1 ^ 2 * (a.1 * d.1 - b.1 * c.1)) :=
      (div_eq_div_iff (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd1)) ha1d1)
        (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hd1')) ha1d1')).mp hdiv3
    have hfac : (c.2 * d'.1 - c'.2 * d.1) *
        (d.1 * d'.1 * (a.1 * d.1 - b.1 * c.1) * (a'.1 * d'.1 - b'.1 * c'.1)) = 0 := by
      linear_combination -hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd1') ha1d1) ha1d1'))
  have heq4 : (c.1 * c.2 - d.1 * d.2) * d'.1 ^ 2 = (c'.1 * c'.2 - d'.1 * d'.2) * d.1 ^ 2 := by
    simp only [splitTypeVKMat_3_0, splitTypeVKMat_1_0] at hdiv4
    field_simp at hdiv4
    linear_combination hdiv4
  have heq5 : (c.1 * c.2 - d.1 * d.2) * d'.2 ^ 2 = (c'.1 * c'.2 - d'.1 * d'.2) * d.2 ^ 2 := by
    simp only [splitTypeVKMat_2_1, splitTypeVKMat_0_1] at hdiv5
    field_simp at hdiv5
    linear_combination hdiv5
  by_cases hh41 : splitTypeVHMat a b c d 3 0 = 0
  · exact splitTypeV_necessity_case1_2 hH hc hc' hh21 ha1d1 ha1d1' hd1 hd2 hd1' hd2' heq2 hh41
  · have hk41 : splitTypeVKMat a b c d 3 0 ≠ 0 :=
      (splitTypeVHMat_entry_ne_zero_iff hc a b 3 0).mp hh41
    obtain ⟨_, hcd⟩ := (k41_ne_zero_iff a b c d).mp hk41
    exact splitTypeV_necessity_case1_1 hH hc hd1 hd2 hd1' heq2 heq3 heq4 heq5 hcd

end SufficiencyAndCase1

end Papers.arxiv_2607_20932
