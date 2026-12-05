module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Keshari, Taher I. Mayassi, Madeti
   Prabhakar, Mohamad N. Nasser, "Presentations and Representations of the Multi-Virtual Twin
   Group and Associated Subgroups", arXiv:2605.13090, https://arxiv.org/abs/2605.13090. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13090.Classification
public import Papers.arxiv_2605_13090.PureConjugation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Complex Representations of the Pure Three-Strand Group $M_2VPT_3$

This module formalizes Section 5 of Keshari, Mayassi, Prabhakar, and Nasser (`arXiv:2605.13090`,
lines 1384–1768):

1. **Generators and subgroup relations of $M_2VPT_3$ (`main.tex` lines 1384–1402)**:
   - Explicit pure generators $\lambda_{12}^0, \lambda_{23}^0, \lambda_{13}^0, \lambda_{12}^1,
     \lambda_{23}^1, \lambda_{13}^1$ (and their inverses $\lambda_{21}^0, \lambda_{32}^0,
     \lambda_{31}^0, \lambda_{21}^1, \lambda_{32}^1, \lambda_{31}^1$) inside
     `MultiVirtualTwinGroup.pureSubgroup 2 3`.
   - Verification of all ten displayed subgroup relations (`m2vpt3_rel_1`..`m2vpt3_rel_10`) and
     generation `closure_six_pureGens_eq_top : Subgroup.closure sixPureGensSet = ⊤`.
2. **Definition 5.1 (`main.tex` lines 1405–1458)**:
   - The three non-trivial families of complex homogeneous $2$-local representations of $M_2VT_3$
     (`def5_1_case1`, `def5_1_case2`, `def5_1_case3`) and their exact identifications with
     `zeta2`..`zeta8` at $(k, n) = (2, 3)$.
3. **Definition 5.2 (`main.tex` lines 1462–1615)**:
   - Restrictions `pureThreeRepCase1`, `pureThreeRepCase2`, `pureThreeRepCase3` to
     `MultiVirtualTwinGroup.pureSubgroup 2 3`, together with explicit $3 \times 3$ matrix formulas
     on all six generators $\lambda_{12}^0, \lambda_{23}^0, \lambda_{13}^0, \lambda_{12}^1,
     \lambda_{23}^1, \lambda_{13}^1$.
4. **Theorems 5.3 and 5.4 (`main.tex` lines 1618–1768)**:
   - `theorem_5_3`: `pureThreeRepZeta2 y₀ y₁` is irreducible if and only if `y₀ ≠ y₁`.
   - `theorem_5_4`: assuming `y₀ ≠ y₁`, `pureThreeRepZeta8 a b y₀ y₁` is irreducible if and only if
     `a ≠ 0`.

## Main declarations

* `Papers.arxiv_2605_13090.mat3`: explicit $3 \times 3$ complex matrix constructor via
  `Matrix.of`.
* `Papers.arxiv_2605_13090.lam12_0`, `Papers.arxiv_2605_13090.lam23_0`,
  `Papers.arxiv_2605_13090.lam13_0`, `Papers.arxiv_2605_13090.lam12_1`,
  `Papers.arxiv_2605_13090.lam23_1`, `Papers.arxiv_2605_13090.lam13_1`,
  `Papers.arxiv_2605_13090.m2vpt3_rel_1`..`Papers.arxiv_2605_13090.m2vpt3_rel_10`,
  `Papers.arxiv_2605_13090.sixPureGensSet`,
  `Papers.arxiv_2605_13090.closure_six_pureGens_eq_top`: generators, relations, and generation of
  $M_2VPT_3$.
* `Papers.arxiv_2605_13090.def5_1_case1`, `Papers.arxiv_2605_13090.def5_1_case2`,
  `Papers.arxiv_2605_13090.def5_1_case3`: Definition 5.1 families on $M_2VT_3$.
* `Papers.arxiv_2605_13090.pureThreeRepCase1`, `Papers.arxiv_2605_13090.pureThreeRepCase2`,
  `Papers.arxiv_2605_13090.pureThreeRepCase3`: Definition 5.2 families on $M_2VPT_3$.
* `Papers.arxiv_2605_13090.pureThreeRepZeta2`, `Papers.arxiv_2605_13090.theorem_5_3`,
  `Papers.arxiv_2605_13090.pureThreeRepZeta8`, `Papers.arxiv_2605_13090.theorem_5_4`:
  irreducibility characterizations of Theorems 5.3 and 5.4.

## Source correspondence

* `main.tex` (`arXiv:2605.13090`, Section 5, lines 1384–1768):
  - Generators and relations of $M_2VPT_3$ (lines 1385–1401).
  - Definition 5.1 (`\label{thm 51}`, lines 1405–1458).
  - Definition 5.2 (lines 1462–1615).
  - Theorem 5.3 (lines 1618–1688).
  - Theorem 5.4 (lines 1690–1768).

## Formalization Notes

All definitions and theorem statements in Section 5 hold as stated. Minor typographical slips in
intermediate proof prose are corrected in the Lean proofs:
* In the proofs of Theorems 5.3 (`main.tex` line 1668) and 5.4 (`main.tex` line 1745), the diagonal
  entries of $\zeta(\lambda_{12}^1) = \mathrm{diag}(y_1/y_0, y_0/y_1, 1)$ correspond to
  $(e_1, e_2, e_3)$ in the order $(y_1/y_0, y_0/y_1, 1)$ rather than $(y_0/y_1, 1, y_1/y_0)$ or
  $(y_0/y_1, y_1/y_0, 1)$.
* In the proof of Theorem 5.4 (`main.tex` lines 1757–1758), $\zeta(\lambda_{23}^0)(e_2) =
  (b/y_0)e_2 - a y_0 e_3$ (not $-(b/y_0)e_2 - a y_0 e_3$) and $\zeta(\lambda_{12}^0)(e_2) =
  (a/y_0)e_1 + ((1 - a^2)y_0/b)e_2$ (with $e_2$ rather than $e_3$).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2605_13090

open MultiVirtualTwinGroup TauCeti

/-! ### Explicit $3 \times 3$ complex matrix constructor -/

section MatrixThree

/-- Explicit `3 × 3` complex matrix constructed via `Matrix.of` without nested array literals. -/
def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then a00 else if (j : ℕ) = 1 then a01 else a02
    else if (i : ℕ) = 1 then
      if (j : ℕ) = 0 then a10 else if (j : ℕ) = 1 then a11 else a12
    else
      if (j : ℕ) = 0 then a20 else if (j : ℕ) = 1 then a21 else a22

@[simp] theorem mat3_00 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 0 = a00 := by rfl
@[simp] theorem mat3_01 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 1 = a01 := by rfl
@[simp] theorem mat3_02 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 0 2 = a02 := by rfl
@[simp] theorem mat3_10 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 0 = a10 := by rfl
@[simp] theorem mat3_11 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 1 = a11 := by rfl
@[simp] theorem mat3_12 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 1 2 = a12 := by rfl
@[simp] theorem mat3_20 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 0 = a20 := by rfl
@[simp] theorem mat3_21 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 1 = a21 := by rfl
@[simp] theorem mat3_22 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 2 2 = a22 := by rfl

private lemma blockTwo_three_zero_eq (a b c d : ℂ) :
    Matrix.blockTwo 3 0 (mat2 a b c d) = mat3 a b 0 c d 0 0 0 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [Matrix.blockTwo_def]

private lemma blockTwo_three_one_eq (a b c d : ℂ) :
    Matrix.blockTwo 3 1 (mat2 a b c d) = mat3 1 0 0 0 a b 0 c d := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [Matrix.blockTwo_def]

private lemma mat3_mul_eq (a00 a01 a02 a10 a11 a12 a20 a21 a22
    b00 b01 b02 b10 b11 b12 b20 b21 b22 : ℂ) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 *
      mat3 b00 b01 b02 b10 b11 b12 b20 b21 b22 =
    mat3
      (a00 * b00 + a01 * b10 + a02 * b20)
      (a00 * b01 + a01 * b11 + a02 * b21)
      (a00 * b02 + a01 * b12 + a02 * b22)
      (a10 * b00 + a11 * b10 + a12 * b20)
      (a10 * b01 + a11 * b11 + a12 * b21)
      (a10 * b02 + a11 * b12 + a12 * b22)
      (a20 * b00 + a21 * b10 + a22 * b20)
      (a20 * b01 + a21 * b11 + a22 * b21)
      (a20 * b02 + a21 * b12 + a22 * b22) := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

end MatrixThree

/-! ### Six generators, ten subgroup relations, and generation of $M_2VPT_3$ (`main.tex:1384-1402`)
-/

section PureThreeGeneratorsAndRelations

/-- Lift `MultiVirtualTwinGroup.pureGen 2 3` directly into `MultiVirtualTwinGroup.pureSubgroup 2 3`.
-/
def mkPure3Gen (α : Fin 2) (a b : Fin 3) (hab : a ≠ b) :
    MultiVirtualTwinGroup.pureSubgroup 2 3 :=
  ⟨pureGen 2 3 (by decide) α a b hab, pureGen_mem_pureSubgroup 2 3 (by decide) α a b hab⟩

@[simp]
theorem coe_mkPure3Gen (α : Fin 2) (a b : Fin 3) (hab : a ≠ b) :
    (mkPure3Gen α a b hab : MultiVirtualTwinGroup 2 3) = pureGen 2 3 (by decide) α a b hab := by
  rfl

@[simp]
theorem mkPure3Gen_inv (α : Fin 2) (a b : Fin 3) (hab : a ≠ b) :
    (mkPure3Gen α a b hab)⁻¹ = mkPure3Gen α b a hab.symm :=
  Subtype.ext (pureGen_inv_eq 2 3 (by decide) α a b hab)

/-- Pure generator $\lambda_{12}^0 = \rho_1^0 s_1 \in M_2VPT_3$. -/
def lam12_0 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 0 0 1 (by decide)

/-- Pure generator $\lambda_{23}^0 = \rho_2^0 s_2 \in M_2VPT_3$. -/
def lam23_0 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 0 1 2 (by decide)

/-- Pure generator $\lambda_{13}^0 = \rho_2^0 \rho_1^0 s_1 \rho_2^0 \in M_2VPT_3$. -/
def lam13_0 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 0 0 2 (by decide)

/-- Reversed pure generator $\lambda_{21}^0 = (\lambda_{12}^0)^{-1} \in M_2VPT_3$. -/
def lam21_0 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 0 1 0 (by decide)

/-- Reversed pure generator $\lambda_{32}^0 = (\lambda_{23}^0)^{-1} \in M_2VPT_3$. -/
def lam32_0 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 0 2 1 (by decide)

/-- Reversed pure generator $\lambda_{31}^0 = (\lambda_{13}^0)^{-1} \in M_2VPT_3$. -/
def lam31_0 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 0 2 0 (by decide)

/-- Pure generator $\lambda_{12}^1 = \rho_1^0 \rho_1^1 \in M_2VPT_3$. -/
def lam12_1 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 1 0 1 (by decide)

/-- Pure generator $\lambda_{23}^1 = \rho_2^0 \rho_2^1 \in M_2VPT_3$. -/
def lam23_1 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 1 1 2 (by decide)

/-- Pure generator $\lambda_{13}^1 = \rho_2^0 \rho_1^0 \rho_1^1 \rho_2^0 \in M_2VPT_3$. -/
def lam13_1 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 1 0 2 (by decide)

/-- Reversed pure generator $\lambda_{21}^1 = (\lambda_{12}^1)^{-1} \in M_2VPT_3$. -/
def lam21_1 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 1 1 0 (by decide)

/-- Reversed pure generator $\lambda_{32}^1 = (\lambda_{23}^1)^{-1} \in M_2VPT_3$. -/
def lam32_1 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 1 2 1 (by decide)

/-- Reversed pure generator $\lambda_{31}^1 = (\lambda_{13}^1)^{-1} \in M_2VPT_3$. -/
def lam31_1 : MultiVirtualTwinGroup.pureSubgroup 2 3 := mkPure3Gen 1 2 0 (by decide)

private lemma pureGen_congr3 {α α' : Fin 2} {a a' b b' : Fin 3}
    (hα : α = α') (ha : a = a') (hb : b = b') (hab : a ≠ b) (hab' : a' ≠ b') :
    pureGen 2 3 (by decide) α a b hab = pureGen 2 3 (by decide) α' a' b' hab' := by
  subst hα ha hb
  rfl

theorem coe_lam12_0 :
    (lam12_0 : MultiVirtualTwinGroup 2 3) = virtualGen 0 0 * twinGen 0 := by
  exact (pureGen_congr3 (α := 0) (α' := ⟨0, by decide⟩)
    (a := 0) (a' := BraidGroup.strand (0 : Fin 2))
    (b := 1) (b' := BraidGroup.strandSucc (0 : Fin 2))
    rfl (Fin.ext (by simp)) (Fin.ext (by simp)) _
    (BraidGroup.strand_ne_strandSucc 0)).trans (pureGen_zero_adj_right (by decide) 0)

theorem coe_lam23_0 :
    (lam23_0 : MultiVirtualTwinGroup 2 3) = virtualGen 0 1 * twinGen 1 := by
  exact (pureGen_congr3 (α := 0) (α' := ⟨0, by decide⟩)
    (a := 1) (a' := BraidGroup.strand (1 : Fin 2))
    (b := 2) (b' := BraidGroup.strandSucc (1 : Fin 2))
    rfl (Fin.ext (by simp)) (Fin.ext (by simp)) _
    (BraidGroup.strand_ne_strandSucc 1)).trans (pureGen_zero_adj_right (by decide) 1)

theorem coe_lam13_0 :
    (lam13_0 : MultiVirtualTwinGroup 2 3) =
      virtualGen 0 1 * virtualGen 0 0 * twinGen 0 * virtualGen 0 1 := by
  have haj : (0 : Fin 3) < BraidGroup.strand (1 : Fin 2) := Fin.lt_def.mpr (by simp)
  have h1 : (lam13_0 : MultiVirtualTwinGroup 2 3) =
      pureGen 2 3 (by decide) 0 0 (BraidGroup.strandSucc (1 : Fin 2))
        (ne_of_lt (lt_trans haj (Fin.lt_def.mpr (by simp)))) :=
    pureGen_congr3 rfl rfl (Fin.ext (by simp)) _ _
  have h2 : pureGen 2 3 (by decide) 0 0 (BraidGroup.strand (1 : Fin 2)) (ne_of_lt haj) =
      (lam12_0 : MultiVirtualTwinGroup 2 3) :=
    pureGen_congr3 rfl rfl (Fin.ext (by simp)) _ _
  have h0 : virtualGen (k := 2) (n := 3) ⟨0, by decide⟩ 1 = virtualGen 0 1 := rfl
  rw [h1, pureGen_step_right (by decide) 0 haj, h2, coe_lam12_0, h0]
  simp only [mul_assoc]

theorem coe_lam12_1 :
    (lam12_1 : MultiVirtualTwinGroup 2 3) = virtualGen 0 0 * virtualGen 1 0 := by
  have hp : posFin (k := 2) (by decide) (0 : Fin 1) = 1 := Fin.ext (by simp)
  have h1 : (lam12_1 : MultiVirtualTwinGroup 2 3) =
      pureGen 2 3 (by decide) (posFin (k := 2) (by decide) (0 : Fin 1))
        (BraidGroup.strand (0 : Fin 2)) (BraidGroup.strandSucc (0 : Fin 2))
        (BraidGroup.strand_ne_strandSucc 0) :=
    pureGen_congr3 hp.symm (Fin.ext (by simp)) (Fin.ext (by simp)) _ _
  rw [h1, pureGen_pos_adj_right (k := 2) (n := 3) (by decide) 0 0, hp]
  rfl

theorem coe_lam23_1 :
    (lam23_1 : MultiVirtualTwinGroup 2 3) = virtualGen 0 1 * virtualGen 1 1 := by
  have hp : posFin (k := 2) (by decide) (0 : Fin 1) = 1 := Fin.ext (by simp)
  have h1 : (lam23_1 : MultiVirtualTwinGroup 2 3) =
      pureGen 2 3 (by decide) (posFin (k := 2) (by decide) (0 : Fin 1))
        (BraidGroup.strand (1 : Fin 2)) (BraidGroup.strandSucc (1 : Fin 2))
        (BraidGroup.strand_ne_strandSucc 1) :=
    pureGen_congr3 hp.symm (Fin.ext (by simp)) (Fin.ext (by simp)) _ _
  rw [h1, pureGen_pos_adj_right (k := 2) (n := 3) (by decide) 0 1, hp]
  rfl

theorem coe_lam13_1 :
    (lam13_1 : MultiVirtualTwinGroup 2 3) =
      virtualGen 0 1 * virtualGen 0 0 * virtualGen 1 0 * virtualGen 0 1 := by
  have haj : (0 : Fin 3) < BraidGroup.strand (1 : Fin 2) := Fin.lt_def.mpr (by simp)
  have h1 : (lam13_1 : MultiVirtualTwinGroup 2 3) =
      pureGen 2 3 (by decide) 1 0 (BraidGroup.strandSucc (1 : Fin 2))
        (ne_of_lt (lt_trans haj (Fin.lt_def.mpr (by simp)))) :=
    pureGen_congr3 rfl rfl (Fin.ext (by simp)) _ _
  have h2 : pureGen 2 3 (by decide) 1 0 (BraidGroup.strand (1 : Fin 2)) (ne_of_lt haj) =
      (lam12_1 : MultiVirtualTwinGroup 2 3) :=
    pureGen_congr3 rfl rfl (Fin.ext (by simp)) _ _
  have h0 : virtualGen (k := 2) (n := 3) ⟨0, by decide⟩ 1 = virtualGen 0 1 := rfl
  rw [h1, pureGen_step_right (by decide) 1 haj, h2, coe_lam12_1, h0]
  simp only [mul_assoc]

@[simp] theorem lam21_0_eq_inv : lam21_0 = lam12_0⁻¹ := (mkPure3Gen_inv 0 0 1 (by decide)).symm
@[simp] theorem lam32_0_eq_inv : lam32_0 = lam23_0⁻¹ := (mkPure3Gen_inv 0 1 2 (by decide)).symm
@[simp] theorem lam31_0_eq_inv : lam31_0 = lam13_0⁻¹ := (mkPure3Gen_inv 0 0 2 (by decide)).symm
@[simp] theorem lam21_1_eq_inv : lam21_1 = lam12_1⁻¹ := (mkPure3Gen_inv 1 0 1 (by decide)).symm
@[simp] theorem lam32_1_eq_inv : lam32_1 = lam23_1⁻¹ := (mkPure3Gen_inv 1 1 2 (by decide)).symm
@[simp] theorem lam31_1_eq_inv : lam31_1 = lam13_1⁻¹ := (mkPure3Gen_inv 1 0 2 (by decide)).symm

private lemma commute_of_mul_eq {G : Type*} [Mul G] {a b : G} (h : a * b = b * a) :
    Commute a b :=
  h

private lemma lam13_1_alt :
    (lam13_1 : MultiVirtualTwinGroup 2 3) =
      virtualGen 0 0 * virtualGen 0 1 * virtualGen 1 1 * virtualGen 0 0 := by
  let r₀ := virtualGen (k := 2) (n := 3) 0 0
  let r₁ := virtualGen (k := 2) (n := 3) 0 1
  let p₀ := virtualGen (k := 2) (n := 3) 1 0
  let p₁ := virtualGen (k := 2) (n := 3) 1 1
  have hr₀ : r₀ * r₀ = 1 := virtualGen_mul_self 0 0
  have hr₁ : r₁ * r₁ = 1 := virtualGen_mul_self 0 1
  have hb0 : r₀ * r₁ * r₀ = r₁ * r₀ * r₁ :=
    virtualGen_braid (k := 2) (n := 3) 0 (i := 0) (j := 1) rfl
  have hmixL : r₀ * r₁ * p₀ = p₁ * r₀ * r₁ :=
    virtualGen_mixed_braid_left (k := 2) (n := 3) (α := 0) (β := 1) (by decide)
      (i := 0) (j := 1) rfl
  have hr1p0r1 : r₁ * p₀ * r₁ = r₀ * p₁ * r₀ := by
    calc r₁ * p₀ * r₁
        = (r₀ * r₀) * (r₁ * p₀ * r₁) := by rw [hr₀, one_mul]
      _ = r₀ * (r₀ * r₁ * p₀) * r₁ := by group
      _ = r₀ * (p₁ * r₀ * r₁) * r₁ := by rw [hmixL]
      _ = r₀ * p₁ * r₀ * (r₁ * r₁) := by group
      _ = r₀ * p₁ * r₀ := by rw [hr₁, mul_one]
  rw [coe_lam13_1]
  change r₁ * r₀ * p₀ * r₁ = r₀ * r₁ * p₁ * r₀
  calc r₁ * r₀ * p₀ * r₁
      = r₁ * r₀ * (r₁ * r₁) * p₀ * r₁ := by rw [hr₁, mul_one]
    _ = (r₁ * r₀ * r₁) * (r₁ * p₀ * r₁) := by group
    _ = (r₀ * r₁ * r₀) * (r₀ * p₁ * r₀) := by rw [← hb0, hr1p0r1]
    _ = r₀ * r₁ * (r₀ * r₀) * p₁ * r₀ := by group
    _ = r₀ * r₁ * p₁ * r₀ := by rw [hr₀, mul_one]

/-- Displayed relation 3 of `main.tex` line 1389: $\lambda_{12}^1 \lambda_{13}^1 = \lambda_{13}^1
\lambda_{12}^1$. -/
theorem m2vpt3_rel_3 : lam12_1 * lam13_1 = lam13_1 * lam12_1 := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_lam12_1, lam13_1_alt]
  let r₀ := virtualGen (k := 2) (n := 3) 0 0
  let r₁ := virtualGen (k := 2) (n := 3) 0 1
  let p₀ := virtualGen (k := 2) (n := 3) 1 0
  let p₁ := virtualGen (k := 2) (n := 3) 1 1
  have hr₀ : r₀ * r₀ = 1 := virtualGen_mul_self 0 0
  have hr₁ : r₁ * r₁ = 1 := virtualGen_mul_self 0 1
  have hb0 : r₀ * r₁ * r₀ = r₁ * r₀ * r₁ :=
    virtualGen_braid (k := 2) (n := 3) 0 (i := 0) (j := 1) rfl
  have hmixR : r₀ * p₁ * p₀ = p₁ * p₀ * r₁ :=
    virtualGen_mixed_braid_right (k := 2) (n := 3) (α := 0) (β := 1) (by decide)
      (i := 0) (j := 1) rfl
  have hmixL : r₀ * r₁ * p₀ = p₁ * r₀ * r₁ :=
    virtualGen_mixed_braid_left (k := 2) (n := 3) (α := 0) (β := 1) (by decide)
      (i := 0) (j := 1) rfl
  have hr1p0r1 : r₁ * p₀ * r₁ = r₀ * p₁ * r₀ := by
    calc r₁ * p₀ * r₁
        = (r₀ * r₀) * (r₁ * p₀ * r₁) := by rw [hr₀, one_mul]
      _ = r₀ * (r₀ * r₁ * p₀) * r₁ := by group
      _ = r₀ * (p₁ * r₀ * r₁) * r₁ := by rw [hmixL]
      _ = r₀ * p₁ * r₀ * (r₁ * r₁) := by group
      _ = r₀ * p₁ * r₀ := by rw [hr₁, mul_one]
  change (r₀ * p₀) * (r₀ * r₁ * p₁ * r₀) = (r₀ * r₁ * p₁ * r₀) * (r₀ * p₀)
  apply mul_left_cancel (a := r₀ * r₁ * r₀)
  have hlhs : (r₀ * r₁ * r₀) * ((r₀ * p₀) * (r₀ * r₁ * p₁ * r₀)) = p₁ * p₀ * r₁ := by
    calc (r₀ * r₁ * r₀) * ((r₀ * p₀) * (r₀ * r₁ * p₁ * r₀))
        = r₀ * r₁ * (r₀ * r₀) * p₀ * (r₁ * r₁) * r₀ * r₁ * p₁ * r₀ := by rw [hr₁, mul_one]; group
      _ = r₀ * (r₁ * p₀ * r₁) * (r₁ * r₀ * r₁) * p₁ * r₀ := by rw [hr₀, mul_one]; group
      _ = r₀ * (r₀ * p₁ * r₀) * (r₀ * r₁ * r₀) * p₁ * r₀ := by rw [hr1p0r1, ← hb0]
      _ = (r₀ * r₀) * p₁ * (r₀ * r₀) * r₁ * (r₀ * p₁ * r₀) := by group
      _ = p₁ * r₁ * (r₀ * p₁ * r₀) := by rw [hr₀, one_mul, mul_one]
      _ = p₁ * r₁ * (r₁ * p₀ * r₁) := by rw [← hr1p0r1]
      _ = p₁ * (r₁ * r₁) * p₀ * r₁ := by group
      _ = p₁ * p₀ * r₁ := by rw [hr₁, mul_one]
  have hrhs : (r₀ * r₁ * r₀) * ((r₀ * r₁ * p₁ * r₀) * (r₀ * p₀)) = p₁ * p₀ * r₁ := by
    calc (r₀ * r₁ * r₀) * ((r₀ * r₁ * p₁ * r₀) * (r₀ * p₀))
        = (r₀ * r₁ * r₀) * (r₀ * r₁ * p₁ * (r₀ * r₀) * p₀) := by group
      _ = (r₁ * r₀ * r₁) * (r₀ * r₁ * p₁ * p₀) := by rw [hr₀, mul_one, hb0]
      _ = r₁ * (r₀ * r₁ * r₀) * r₁ * p₁ * p₀ := by group
      _ = r₁ * (r₁ * r₀ * r₁) * r₁ * p₁ * p₀ := by rw [hb0]
      _ = (r₁ * r₁) * r₀ * (r₁ * r₁) * p₁ * p₀ := by group
      _ = r₀ * p₁ * p₀ := by rw [hr₁, one_mul, mul_one]
      _ = p₁ * p₀ * r₁ := hmixR
  exact hlhs.trans hrhs.symm

private lemma permSection_conj_mkPure3Gen (π : Equiv.Perm (Fin 3))
    (α : Fin 2) (a b : Fin 3) (hab : a ≠ b) :
    MonoidHom.sectionConjHom (permHom 2 3) (permSection 2 3 (by decide)) π
        (mkPure3Gen α a b hab) =
      mkPure3Gen α (π a) (π b) (π.injective.ne hab) :=
  Subtype.ext (permSection_conj_pureGen 2 3 (by decide) π α a b hab)

/-- Displayed relation 1 of `main.tex` line 1387: $\lambda_{12}^1 \lambda_{32}^1 = \lambda_{32}^1
\lambda_{12}^1$. -/
theorem m2vpt3_rel_1 : lam12_1 * lam32_1 = lam32_1 * lam12_1 := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let φ := MonoidHom.sectionConjHom (permHom 2 3) (permSection 2 3 (by decide)) π
  have h := congrArg φ m2vpt3_rel_3
  simp only [map_mul, φ, lam12_1, lam13_1, permSection_conj_mkPure3Gen] at h
  have h1 : mkPure3Gen 1 (π 0) (π 1) (π.injective.ne (by decide)) = lam21_1 := rfl
  have h2 : mkPure3Gen 1 (π 0) (π 2) (π.injective.ne (by decide)) = lam23_1 := rfl
  rw [h1, h2, lam21_1_eq_inv] at h
  rw [lam32_1_eq_inv]
  exact (Commute.inv_right (Commute.inv_left_iff.mp (commute_of_mul_eq h))).eq

/-- Displayed relation 2 of `main.tex` line 1388: $\lambda_{13}^1 \lambda_{23}^1 = \lambda_{23}^1
\lambda_{13}^1$. -/
theorem m2vpt3_rel_2 : lam13_1 * lam23_1 = lam23_1 * lam13_1 := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let φ := MonoidHom.sectionConjHom (permHom 2 3) (permSection 2 3 (by decide)) π
  have h := congrArg φ m2vpt3_rel_3
  simp only [map_mul, φ, lam12_1, lam13_1, permSection_conj_mkPure3Gen] at h
  have h1 : mkPure3Gen 1 (π 0) (π 1) (π.injective.ne (by decide)) = lam32_1 := rfl
  have h2 : mkPure3Gen 1 (π 0) (π 2) (π.injective.ne (by decide)) = lam31_1 := rfl
  rw [h1, h2, lam32_1_eq_inv, lam31_1_eq_inv] at h
  exact (Commute.inv_inv_iff.mp (commute_of_mul_eq h)).symm.eq

/-- Displayed relation 4 of `main.tex` line 1390:
$\lambda_{12}^1 \lambda_{13}^1 \lambda_{23}^1 = \lambda_{23}^1 \lambda_{13}^1 \lambda_{12}^1$. -/
theorem m2vpt3_rel_4 : lam12_1 * lam13_1 * lam23_1 = lam23_1 * lam13_1 * lam12_1 := by
  have h12_32 : lam12_1 * lam23_1⁻¹ = lam23_1⁻¹ * lam12_1 := by
    simpa only [lam32_1_eq_inv] using m2vpt3_rel_1
  have h12_23 : lam12_1 * lam23_1 = lam23_1 * lam12_1 :=
    (Commute.inv_right_iff.mp (commute_of_mul_eq h12_32)).eq
  calc lam12_1 * lam13_1 * lam23_1
      = lam13_1 * (lam12_1 * lam23_1) := by rw [m2vpt3_rel_3, mul_assoc]
    _ = (lam13_1 * lam23_1) * lam12_1 := by rw [h12_23, mul_assoc]
    _ = lam23_1 * lam13_1 * lam12_1 := by rw [m2vpt3_rel_2]

private lemma lam12_0_comm_lam13_1_mul_lam23_1 :
    lam12_0 * (lam13_1 * lam23_1) = (lam13_1 * lam23_1) * lam12_0 := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_lam12_0, coe_lam13_1, coe_lam23_1]
  let r₀ := virtualGen (k := 2) (n := 3) 0 0
  let r₁ := virtualGen (k := 2) (n := 3) 0 1
  let p₀ := virtualGen (k := 2) (n := 3) 1 0
  let p₁ := virtualGen (k := 2) (n := 3) 1 1
  let s₀ := twinGen (k := 2) (n := 3) 0
  let s₁ := twinGen (k := 2) (n := 3) 1
  have hr₁ : r₁ * r₁ = 1 := virtualGen_mul_self 0 1
  have hb0 : r₀ * r₁ * r₀ = r₁ * r₀ * r₁ :=
    virtualGen_braid (k := 2) (n := 3) 0 (i := 0) (j := 1) rfl
  have htb0 : s₀ * r₁ * r₀ = r₁ * r₀ * s₁ := by
    have h := congrArg Inv.inv
      (virtualGen_twinGen_braid (k := 2) (n := 3) 0 (i := 0) (j := 1) rfl)
    simpa only [mul_inv_rev, twinGen_inv, virtualGen_inv, mul_assoc] using h
  have htb1 : s₁ * p₀ * p₁ = p₀ * p₁ * s₀ :=
    (virtualGen_twinGen_braid (k := 2) (n := 3) 1 (i := 0) (j := 1) rfl).symm
  have hmixR_inv : p₀ * p₁ * r₀ = r₁ * p₀ * p₁ := by
    have h := congrArg Inv.inv (virtualGen_mixed_braid_right (k := 2) (n := 3)
      (α := 0) (β := 1) (by decide) (i := 0) (j := 1) rfl)
    simpa only [mul_inv_rev, virtualGen_inv, mul_assoc] using h
  have hprod : (r₁ * r₀ * p₀ * r₁) * (r₁ * p₁) = r₁ * r₀ * p₀ * p₁ := by
    calc (r₁ * r₀ * p₀ * r₁) * (r₁ * p₁)
        = r₁ * r₀ * p₀ * (r₁ * r₁) * p₁ := by group
      _ = r₁ * r₀ * p₀ * p₁ := by rw [hr₁, mul_one]
  change (r₀ * s₀) * ((r₁ * r₀ * p₀ * r₁) * (r₁ * p₁)) =
    ((r₁ * r₀ * p₀ * r₁) * (r₁ * p₁)) * (r₀ * s₀)
  rw [hprod]
  calc (r₀ * s₀) * (r₁ * r₀ * p₀ * p₁)
      = r₀ * (s₀ * r₁ * r₀) * p₀ * p₁ := by group
    _ = (r₀ * r₁ * r₀) * (s₁ * p₀ * p₁) := by rw [htb0]; group
    _ = (r₁ * r₀ * r₁) * (p₀ * p₁ * s₀) := by rw [hb0, htb1]
    _ = r₁ * r₀ * (r₁ * p₀ * p₁) * s₀ := by group
    _ = r₁ * r₀ * (p₀ * p₁ * r₀) * s₀ := by rw [← hmixR_inv]
    _ = (r₁ * r₀ * p₀ * p₁) * (r₀ * s₀) := by group

/-- Displayed relation 9 of `main.tex` line 1395:
$\lambda_{31}^1 \lambda_{32}^1 \lambda_{12}^0 = \lambda_{12}^0 \lambda_{32}^1 \lambda_{31}^1$. -/
theorem m2vpt3_rel_9 : lam31_1 * lam32_1 * lam12_0 = lam12_0 * lam32_1 * lam31_1 := by
  have hcomm : Commute (lam13_1 * lam23_1) lam12_0 :=
    (commute_of_mul_eq lam12_0_comm_lam13_1_mul_lam23_1).symm
  have hinv : Commute (lam13_1 * lam23_1)⁻¹ lam12_0 := hcomm.inv_left
  have h31_32 : lam31_1 * lam32_1 = lam32_1 * lam31_1 := by
    rw [lam31_1_eq_inv, lam32_1_eq_inv]
    exact (Commute.inv_inv (commute_of_mul_eq m2vpt3_rel_2)).eq
  have heq_inv : (lam13_1 * lam23_1)⁻¹ = lam32_1 * lam31_1 := by
    rw [mul_inv_rev, lam32_1_eq_inv, lam31_1_eq_inv]
  have hc : (lam32_1 * lam31_1) * lam12_0 = lam12_0 * (lam32_1 * lam31_1) := by
    rw [← heq_inv]
    exact hinv.eq
  rw [h31_32, hc, mul_assoc]

/-- Displayed relation 5 of `main.tex` line 1391:
$\lambda_{12}^1 \lambda_{13}^1 \lambda_{23}^0 = \lambda_{23}^0 \lambda_{13}^1 \lambda_{12}^1$. -/
theorem m2vpt3_rel_5 : lam12_1 * lam13_1 * lam23_0 = lam23_0 * lam13_1 * lam12_1 := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  have h := congrArg
    (MonoidHom.sectionConjHom (permHom 2 3) (permSection 2 3 (by decide)) π) m2vpt3_rel_9
  simp only [map_mul, lam31_1, lam32_1, lam12_0, permSection_conj_mkPure3Gen] at h
  have h1 : mkPure3Gen 1 (π 2) (π 0) (π.injective.ne (by decide)) = lam12_1 := rfl
  have h2 : mkPure3Gen 1 (π 2) (π 1) (π.injective.ne (by decide)) = lam13_1 := rfl
  have h3 : mkPure3Gen 0 (π 0) (π 1) (π.injective.ne (by decide)) = lam23_0 := rfl
  rw [h1, h2, h3] at h
  exact h

/-- Displayed relation 6 of `main.tex` line 1392:
$\lambda_{21}^1 \lambda_{23}^1 \lambda_{13}^0 = \lambda_{13}^0 \lambda_{23}^1 \lambda_{21}^1$. -/
theorem m2vpt3_rel_6 : lam21_1 * lam23_1 * lam13_0 = lam13_0 * lam23_1 * lam21_1 := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h := congrArg
    (MonoidHom.sectionConjHom (permHom 2 3) (permSection 2 3 (by decide)) π) m2vpt3_rel_9
  simp only [map_mul, lam31_1, lam32_1, lam12_0, permSection_conj_mkPure3Gen] at h
  have h1 : mkPure3Gen 1 (π 2) (π 0) (π.injective.ne (by decide)) = lam21_1 := rfl
  have h2 : mkPure3Gen 1 (π 2) (π 1) (π.injective.ne (by decide)) = lam23_1 := rfl
  have h3 : mkPure3Gen 0 (π 0) (π 1) (π.injective.ne (by decide)) = lam13_0 := rfl
  rw [h1, h2, h3] at h
  exact h

/-- Displayed relation 7 of `main.tex` line 1393:
$\lambda_{13}^1 \lambda_{12}^1 \lambda_{32}^0 = \lambda_{32}^0 \lambda_{12}^1 \lambda_{13}^1$. -/
theorem m2vpt3_rel_7 : lam13_1 * lam12_1 * lam32_0 = lam32_0 * lam12_1 * lam13_1 := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have h := congrArg
    (MonoidHom.sectionConjHom (permHom 2 3) (permSection 2 3 (by decide)) π) m2vpt3_rel_9
  simp only [map_mul, lam31_1, lam32_1, lam12_0, permSection_conj_mkPure3Gen] at h
  have h1 : mkPure3Gen 1 (π 2) (π 0) (π.injective.ne (by decide)) = lam13_1 := rfl
  have h2 : mkPure3Gen 1 (π 2) (π 1) (π.injective.ne (by decide)) = lam12_1 := rfl
  have h3 : mkPure3Gen 0 (π 0) (π 1) (π.injective.ne (by decide)) = lam32_0 := rfl
  rw [h1, h2, h3] at h
  exact h

/-- Displayed relation 8 of `main.tex` line 1394:
$\lambda_{23}^1 \lambda_{21}^1 \lambda_{31}^0 = \lambda_{31}^0 \lambda_{21}^1 \lambda_{23}^1$. -/
theorem m2vpt3_rel_8 : lam23_1 * lam21_1 * lam31_0 = lam31_0 * lam21_1 * lam23_1 := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
  have h := congrArg
    (MonoidHom.sectionConjHom (permHom 2 3) (permSection 2 3 (by decide)) π) m2vpt3_rel_9
  simp only [map_mul, lam31_1, lam32_1, lam12_0, permSection_conj_mkPure3Gen] at h
  have h1 : mkPure3Gen 1 (π 2) (π 0) (π.injective.ne (by decide)) = lam23_1 := rfl
  have h2 : mkPure3Gen 1 (π 2) (π 1) (π.injective.ne (by decide)) = lam21_1 := rfl
  have h3 : mkPure3Gen 0 (π 0) (π 1) (π.injective.ne (by decide)) = lam31_0 := rfl
  rw [h1, h2, h3] at h
  exact h

/-- Displayed relation 10 of `main.tex` line 1396:
$\lambda_{32}^1 \lambda_{31}^1 \lambda_{21}^0 = \lambda_{21}^0 \lambda_{31}^1 \lambda_{32}^1$. -/
theorem m2vpt3_rel_10 : lam32_1 * lam31_1 * lam21_0 = lam21_0 * lam31_1 * lam32_1 := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have h := congrArg
    (MonoidHom.sectionConjHom (permHom 2 3) (permSection 2 3 (by decide)) π) m2vpt3_rel_9
  simp only [map_mul, lam31_1, lam32_1, lam12_0, permSection_conj_mkPure3Gen] at h
  have h1 : mkPure3Gen 1 (π 2) (π 0) (π.injective.ne (by decide)) = lam32_1 := rfl
  have h2 : mkPure3Gen 1 (π 2) (π 1) (π.injective.ne (by decide)) = lam31_1 := rfl
  have h3 : mkPure3Gen 0 (π 0) (π 1) (π.injective.ne (by decide)) = lam21_0 := rfl
  rw [h1, h2, h3] at h
  exact h

/-- The six generating elements $\{\lambda_{12}^0, \lambda_{13}^0, \lambda_{23}^0, \lambda_{12}^1,
\lambda_{13}^1, \lambda_{23}^1\} \subseteq M_2VPT_3$ (`main.tex` line 1385). -/
def sixPureGensSet : Set (MultiVirtualTwinGroup.pureSubgroup 2 3) :=
  {lam12_0, lam13_0, lam23_0, lam12_1, lam13_1, lam23_1}

private lemma mkPure3Gen_mem_closure_six (α : Fin 2) (a b : Fin 3) (hab : a ≠ b) :
    mkPure3Gen α a b hab ∈ Subgroup.closure sixPureGensSet := by
  have h12_0 : lam12_0 ∈ Subgroup.closure sixPureGensSet :=
    Subgroup.subset_closure (by simp [sixPureGensSet])
  have h13_0 : lam13_0 ∈ Subgroup.closure sixPureGensSet :=
    Subgroup.subset_closure (by simp [sixPureGensSet])
  have h23_0 : lam23_0 ∈ Subgroup.closure sixPureGensSet :=
    Subgroup.subset_closure (by simp [sixPureGensSet])
  have h12_1 : lam12_1 ∈ Subgroup.closure sixPureGensSet :=
    Subgroup.subset_closure (by simp [sixPureGensSet])
  have h13_1 : lam13_1 ∈ Subgroup.closure sixPureGensSet :=
    Subgroup.subset_closure (by simp [sixPureGensSet])
  have h23_1 : lam23_1 ∈ Subgroup.closure sixPureGensSet :=
    Subgroup.subset_closure (by simp [sixPureGensSet])
  fin_cases α <;> fin_cases a <;> fin_cases b <;> dsimp only at hab ⊢
  · exact absurd rfl hab
  · exact h12_0
  · exact h13_0
  · rw [← mkPure3Gen_inv _ _ _ hab.symm]; exact Subgroup.inv_mem _ h12_0
  · exact absurd rfl hab
  · exact h23_0
  · rw [← mkPure3Gen_inv _ _ _ hab.symm]; exact Subgroup.inv_mem _ h13_0
  · rw [← mkPure3Gen_inv _ _ _ hab.symm]; exact Subgroup.inv_mem _ h23_0
  · exact absurd rfl hab
  · exact absurd rfl hab
  · exact h12_1
  · exact h13_1
  · rw [← mkPure3Gen_inv _ _ _ hab.symm]; exact Subgroup.inv_mem _ h12_1
  · exact absurd rfl hab
  · exact h23_1
  · rw [← mkPure3Gen_inv _ _ _ hab.symm]; exact Subgroup.inv_mem _ h13_1
  · rw [← mkPure3Gen_inv _ _ _ hab.symm]; exact Subgroup.inv_mem _ h23_1
  · exact absurd rfl hab

private lemma sectionConj_mem_closure_six (π : Equiv.Perm (Fin 3))
    {x : MultiVirtualTwinGroup.pureSubgroup 2 3} (hx : x ∈ Subgroup.closure sixPureGensSet) :
    MonoidHom.sectionConjHom (permHom 2 3) (permSection 2 3 (by decide)) π x ∈
      Subgroup.closure sixPureGensSet := by
  let φ := MonoidHom.sectionConjHom (permHom 2 3) (permSection 2 3 (by decide)) π
  refine Subgroup.closure_induction (fun y hy ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [map_mul]; exact Subgroup.mul_mem _ ha hb)
    (fun a _ ha ↦ by rw [map_inv]; exact Subgroup.inv_mem _ ha) hx
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp [φ, lam12_0, lam13_0, lam23_0, lam12_1, lam13_1, lam23_1];
     rw [permSection_conj_mkPure3Gen];
     exact mkPure3Gen_mem_closure_six _ _ _ _)

/-- The six elements $\lambda_{12}^0, \lambda_{13}^0, \lambda_{23}^0, \lambda_{12}^1,
\lambda_{13}^1, \lambda_{23}^1$ generate `MultiVirtualTwinGroup.pureSubgroup 2 3` (`main.tex`
line 1385). -/
theorem closure_six_pureGens_eq_top : Subgroup.closure sixPureGensSet = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let sec := permSection 2 3 (by decide)
  have hdecomp : ∀ x : MultiVirtualTwinGroup 2 3,
      ∃ c ∈ Subgroup.closure sixPureGensSet, x = c.1 * sec (permHom 2 3 x) := by
    intro x
    induction x using MultiVirtualTwinGroup.induction_on with
    | twin i =>
      fin_cases i
      · refine ⟨lam12_0⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure
          (by simp [sixPureGensSet])), ?_⟩
        simp [sec, coe_lam12_0, mul_assoc]
      · refine ⟨lam23_0⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure
          (by simp [sixPureGensSet])), ?_⟩
        simp [sec, coe_lam23_0, mul_assoc]
    | virtual α i =>
      fin_cases α <;> fin_cases i
      · refine ⟨1, Subgroup.one_mem _, ?_⟩
        simp [sec]
      · refine ⟨1, Subgroup.one_mem _, ?_⟩
        simp [sec]
      · refine ⟨lam12_1⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure
          (by simp [sixPureGensSet])), ?_⟩
        simp [sec, coe_lam12_1, mul_assoc]
      · refine ⟨lam23_1⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure
          (by simp [sixPureGensSet])), ?_⟩
        simp [sec, coe_lam23_1, mul_assoc]
    | one =>
      exact ⟨1, Subgroup.one_mem _, by simp⟩
    | mul x y ihx ihy =>
      obtain ⟨cx, hcx, hx_eq⟩ := ihx
      obtain ⟨cy, hcy, hy_eq⟩ := ihy
      let πx := permHom 2 3 x
      let πy := permHom 2 3 y
      let cy' := MonoidHom.sectionConjHom (permHom 2 3) sec πx cy
      have hcy' : cy' ∈ Subgroup.closure sixPureGensSet := sectionConj_mem_closure_six πx hcy
      refine ⟨cx * cy', Subgroup.mul_mem _ hcx hcy', ?_⟩
      have hperm_mul : permHom 2 3 (x * y) = πx * πy := map_mul (permHom 2 3) x y
      have hconj : cy'.1 = sec πx * cy.1 * (sec πx)⁻¹ := rfl
      rw [hperm_mul, map_mul, Subgroup.coe_mul, hconj]
      calc x * y
          = (cx.1 * sec πx) * (cy.1 * sec πy) := congrArg₂ (· * ·) hx_eq hy_eq
        _ = cx.1 * (sec πx * cy.1 * (sec πx)⁻¹) * (sec πx * sec πy) := by group
    | inv x ihx =>
      obtain ⟨cx, hcx, hx_eq⟩ := ihx
      let πx := permHom 2 3 x
      let c' := MonoidHom.sectionConjHom (permHom 2 3) sec πx⁻¹ cx⁻¹
      have hc' : c' ∈ Subgroup.closure sixPureGensSet :=
        sectionConj_mem_closure_six πx⁻¹ (Subgroup.inv_mem _ hcx)
      refine ⟨c', hc', ?_⟩
      have hperm_inv : permHom 2 3 x⁻¹ = πx⁻¹ := map_inv (permHom 2 3) x
      have hx_inv : x⁻¹ = (sec πx)⁻¹ * (cx.1)⁻¹ := by
        have h1 : x = cx.1 * sec πx := hx_eq
        rw [h1, mul_inv_rev]
      have hconj : c'.1 = sec πx⁻¹ * (cx.1)⁻¹ * (sec πx⁻¹)⁻¹ := rfl
      rw [hperm_inv, hconj, hx_inv, map_inv, inv_inv]
      group
  obtain ⟨c, hc, hg_eq⟩ := hdecomp g.1
  have hperm : permHom 2 3 g.1 = 1 := g.2
  rw [hperm, map_one, mul_one] at hg_eq
  have hge : g = c := Subtype.ext hg_eq
  exact hge ▸ hc

/-- Including the inverse elements $\lambda_{21}^0, \lambda_{31}^0, \lambda_{32}^0$ also yields
closure `⊤`. -/
theorem closure_nine_pureGens_eq_top :
    Subgroup.closure
      ({lam12_0, lam13_0, lam23_0, lam21_0, lam31_0, lam32_0,
        lam12_1, lam13_1, lam23_1} : Set (MultiVirtualTwinGroup.pureSubgroup 2 3)) = ⊤ := by
  rw [eq_top_iff, ← closure_six_pureGens_eq_top]
  refine Subgroup.closure_mono ?_
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

end PureThreeGeneratorsAndRelations

/-! ### Definition 5.1: Three non-trivial homogeneous $2$-local families on $M_2VT_3$
(`main.tex:1405-1458`) -/

section Definition51

/-- The `2 × 2` diagonal sign block `mat2 δ 0 0 ε` in `GL (Fin 2) ℂ` for `ε, δ : ℤˣ`
(`{t, w} ⊂ {1, -1}` in Definition 5.1 Case 1, with `t = δ` and `w = ε`). -/
def def51BlockCase1 (ε δ : ℤˣ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  mkInvolTwo (δ : ℂ) 0 0 (ε : ℂ)
    (by rcases Int.units_eq_one_or δ with rfl | rfl <;> norm_num)
    (by ring)
    (by ring)
    (by rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num)

@[simp]
theorem coe_def51BlockCase1 (ε δ : ℤˣ) :
    (def51BlockCase1 ε δ : Matrix (Fin 2) (Fin 2) ℂ) = mat2 (δ : ℂ) 0 0 (ε : ℂ) := by
  unfold def51BlockCase1
  exact coe_mkInvolTwo _ _ _ _ _ _ _ _

@[simp]
theorem def51BlockCase1_mul_self (ε δ : ℤˣ) :
    def51BlockCase1 ε δ * def51BlockCase1 ε δ = 1 :=
  mkInvolTwo_mul_self _ _ _ _ _ _ _ _

/-- The `2 × 2` upper-triangular block `mat2 σ z 0 (-σ)` in `GL (Fin 2) ℂ` for `σ : ℤˣ` and
`z : ℂˣ` (`t = -w = ±1, u = z, v = 0` in Definition 5.1 Case 2). -/
def def51BlockCase2 (σ : ℤˣ) (z : ℂˣ) : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  mkInvolTwo (σ : ℂ) (z : ℂ) 0 (-(σ : ℂ))
    (by rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num)
    (by ring)
    (by ring)
    (by rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num)

@[simp]
theorem coe_def51BlockCase2 (σ : ℤˣ) (z : ℂˣ) :
    (def51BlockCase2 σ z : Matrix (Fin 2) (Fin 2) ℂ) = mat2 (σ : ℂ) (z : ℂ) 0 (-(σ : ℂ)) := by
  unfold def51BlockCase2
  exact coe_mkInvolTwo _ _ _ _ _ _ _ _

@[simp]
theorem def51BlockCase2_mul_self (σ : ℤˣ) (z : ℂˣ) :
    def51BlockCase2 σ z * def51BlockCase2 σ z = 1 :=
  mkInvolTwo_mul_self _ _ _ _ _ _ _ _

/-- **Definition 5.1, Case 1** (`main.tex` line 1454): homogeneous `2`-local representation of
`M_2VT_3` with `t = δ ∈ {-1, 1}`, `w = ε ∈ {-1, 1}`, `u = v = 0`, and virtual parameters
`y₀, y₁ ∈ ℂˣ`. -/
noncomputable def def5_1_case1 (ε δ : ℤˣ) (y₀ y₁ : ℂˣ) :
    MultiVirtualTwinGroup 2 3 →* Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  mkSwapTwoLocal 2 3 (def51BlockCase1 ε δ) (def51BlockCase1_mul_self ε δ) ![y₀, y₁]

/-- **Definition 5.1, Case 2** (`main.tex` line 1455): homogeneous `2`-local representation of
`M_2VT_3` with `t = -w = σ ∈ {-1, 1}`, `u = z ∈ ℂˣ`, `v = 0`, and `y₀, y₁ ∈ ℂˣ`. -/
noncomputable def def5_1_case2 (σ : ℤˣ) (z y₀ y₁ : ℂˣ) :
    MultiVirtualTwinGroup 2 3 →* Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  mkSwapTwoLocal 2 3 (def51BlockCase2 σ z) (def51BlockCase2_mul_self σ z) ![y₀, y₁]

/-- **Definition 5.1, Case 3** (`main.tex` line 1456): homogeneous `2`-local representation of
`M_2VT_3` with `t = -a`, `u = -(a^2 - 1)/b`, `v = b`, `w = a`, and `y₀, y₁ ∈ ℂˣ`. -/
noncomputable def def5_1_case3 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    MultiVirtualTwinGroup 2 3 →* Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  zeta8 2 3 a b ![y₀, y₁]

theorem def5_1_case1_one_one (y₀ y₁ : ℂˣ) :
    def5_1_case1 1 1 y₀ y₁ = zeta2 2 3 ![y₀, y₁] := by
  refine MultiVirtualTwinGroup.hom_ext (fun i ↦ ?_) (fun α i ↦ ?_)
  · have hblk : def51BlockCase1 1 1 = 1 := by
      apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
    simp [def5_1_case1, hblk]
  · simp [def5_1_case1]

theorem def5_1_case1_negOne_one (y₀ y₁ : ℂˣ) :
    def5_1_case1 (-1) 1 y₀ y₁ = zeta3 2 3 ![y₀, y₁] := by
  refine MultiVirtualTwinGroup.hom_ext (fun i ↦ ?_) (fun α i ↦ ?_)
  · have hblk : def51BlockCase1 (-1) 1 = twinMat3 := by
      apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
    simp [def5_1_case1, hblk]
  · simp [def5_1_case1]

theorem def5_1_case1_one_negOne (y₀ y₁ : ℂˣ) :
    def5_1_case1 1 (-1) y₀ y₁ = zeta4 2 3 ![y₀, y₁] := by
  refine MultiVirtualTwinGroup.hom_ext (fun i ↦ ?_) (fun α i ↦ ?_)
  · have hblk : def51BlockCase1 1 (-1) = twinMat4 := by
      apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
    simp [def5_1_case1, hblk]
  · simp [def5_1_case1]

theorem def5_1_case1_negOne_negOne (y₀ y₁ : ℂˣ) :
    def5_1_case1 (-1) (-1) y₀ y₁ = zeta5 2 3 ![y₀, y₁] := by
  refine MultiVirtualTwinGroup.hom_ext (fun i ↦ ?_) (fun α i ↦ ?_)
  · have hblk : def51BlockCase1 (-1) (-1) = twinMat5 := by
      apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
    simp [def5_1_case1, hblk]
  · simp [def5_1_case1]

theorem def5_1_case2_one (z y₀ y₁ : ℂˣ) :
    def5_1_case2 1 z y₀ y₁ = zeta6 2 3 z ![y₀, y₁] := by
  refine MultiVirtualTwinGroup.hom_ext (fun i ↦ ?_) (fun α i ↦ ?_)
  · have hblk : def51BlockCase2 1 z = twinMat6 z := by
      apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
    simp [def5_1_case2, hblk]
  · simp [def5_1_case2]

theorem def5_1_case2_negOne (z y₀ y₁ : ℂˣ) :
    def5_1_case2 (-1) z y₀ y₁ = zeta7 2 3 z ![y₀, y₁] := by
  refine MultiVirtualTwinGroup.hom_ext (fun i ↦ ?_) (fun α i ↦ ?_)
  · have hblk : def51BlockCase2 (-1) z = twinMat7 z := by
      apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;> simp
    simp [def5_1_case2, hblk]
  · simp [def5_1_case2]

theorem def5_1_case3_eq_zeta8 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    def5_1_case3 a b y₀ y₁ = zeta8 2 3 a b ![y₀, y₁] := by
  rfl

end Definition51

/-! ### Definition 5.2: Restrictions to $M_2VPT_3$ and explicit $3 \times 3$ matrices
(`main.tex:1462-1615`) -/

section Definition52

/-- **Definition 5.2, Case 1** (`main.tex` lines 1467–1514): restriction of `def5_1_case1` to
`MultiVirtualTwinGroup.pureSubgroup 2 3`. -/
noncomputable def pureThreeRepCase1 (ε δ : ℤˣ) (y₀ y₁ : ℂˣ) :
    MultiVirtualTwinGroup.pureSubgroup 2 3 →* Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  (def5_1_case1 ε δ y₀ y₁).comp (MultiVirtualTwinGroup.pureSubgroup 2 3).subtype

/-- **Definition 5.2, Case 2** (`main.tex` lines 1516–1564): restriction of `def5_1_case2` to
`MultiVirtualTwinGroup.pureSubgroup 2 3`. -/
noncomputable def pureThreeRepCase2 (σ : ℤˣ) (z y₀ y₁ : ℂˣ) :
    MultiVirtualTwinGroup.pureSubgroup 2 3 →* Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  (def5_1_case2 σ z y₀ y₁).comp (MultiVirtualTwinGroup.pureSubgroup 2 3).subtype

/-- **Definition 5.2, Case 3** (`main.tex` lines 1566–1614): restriction of `def5_1_case3` to
`MultiVirtualTwinGroup.pureSubgroup 2 3`. -/
noncomputable def pureThreeRepCase3 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    MultiVirtualTwinGroup.pureSubgroup 2 3 →* Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  (def5_1_case3 a b y₀ y₁).comp (MultiVirtualTwinGroup.pureSubgroup 2 3).subtype

private lemma mkSwapTwoLocal_lam12_1 (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1)
    (y₀ y₁ : ℂˣ) :
    (mkSwapTwoLocal 2 3 S hS ![y₀, y₁] (lam12_1 : MultiVirtualTwinGroup 2 3) :
        Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) 0 0 0 1 := by
  rw [coe_lam12_1, map_mul, Units.val_mul]
  simp only [mkSwapTwoLocal_virtualGen, Matrix.GeneralLinearGroup.coe_blockTwo, coe_virtualSwapTwo,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, blockTwo_three_zero_eq,
    mat3_mul_eq]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [div_eq_mul_inv, mul_comm]

private lemma mkSwapTwoLocal_lam23_1 (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1)
    (y₀ y₁ : ℂˣ) :
    (mkSwapTwoLocal 2 3 S hS ![y₀, y₁] (lam23_1 : MultiVirtualTwinGroup 2 3) :
        Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) := by
  rw [coe_lam23_1, map_mul, Units.val_mul]
  simp only [mkSwapTwoLocal_virtualGen, Matrix.GeneralLinearGroup.coe_blockTwo, coe_virtualSwapTwo,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, blockTwo_three_one_eq,
    mat3_mul_eq]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [div_eq_mul_inv, mul_comm]

private lemma mkSwapTwoLocal_lam13_1 (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1)
    (y₀ y₁ : ℂˣ) :
    (mkSwapTwoLocal 2 3 S hS ![y₀, y₁] (lam13_1 : MultiVirtualTwinGroup 2 3) :
        Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 1 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) := by
  have hy₀ : (y₀ : ℂ) ≠ 0 := y₀.ne_zero
  have hy₁ : (y₁ : ℂ) ≠ 0 := y₁.ne_zero
  rw [coe_lam13_1]
  simp only [map_mul, Units.val_mul, mkSwapTwoLocal_virtualGen,
    Matrix.GeneralLinearGroup.coe_blockTwo, coe_virtualSwapTwo, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, blockTwo_three_zero_eq, blockTwo_three_one_eq,
    mat3_mul_eq]
  congr 1
  · field_simp; ring
  · ring
  · ring
  · ring
  · field_simp; ring
  · ring
  · ring
  · ring
  · field_simp; ring

private lemma mkSwapTwoLocal_lam12_0 (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1)
    (t u v w : ℂ) (hmat : (S : Matrix (Fin 2) (Fin 2) ℂ) = mat2 t u v w) (y₀ y₁ : ℂˣ) :
    (mkSwapTwoLocal 2 3 S hS ![y₀, y₁] (lam12_0 : MultiVirtualTwinGroup 2 3) :
        Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 (v / (y₀ : ℂ)) (w / (y₀ : ℂ)) 0 (t * (y₀ : ℂ)) (u * (y₀ : ℂ)) 0 0 0 1 := by
  rw [coe_lam12_0, map_mul, Units.val_mul]
  simp only [mkSwapTwoLocal_virtualGen, mkSwapTwoLocal_twinGen,
    Matrix.GeneralLinearGroup.coe_blockTwo, coe_virtualSwapTwo, hmat,
    Matrix.cons_val_zero, blockTwo_three_zero_eq, mat3_mul_eq]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [div_eq_mul_inv, mul_comm]

private lemma mkSwapTwoLocal_lam23_0 (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1)
    (t u v w : ℂ) (hmat : (S : Matrix (Fin 2) (Fin 2) ℂ) = mat2 t u v w) (y₀ y₁ : ℂˣ) :
    (mkSwapTwoLocal 2 3 S hS ![y₀, y₁] (lam23_0 : MultiVirtualTwinGroup 2 3) :
        Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 (v / (y₀ : ℂ)) (w / (y₀ : ℂ)) 0 (t * (y₀ : ℂ)) (u * (y₀ : ℂ)) := by
  rw [coe_lam23_0, map_mul, Units.val_mul]
  simp only [mkSwapTwoLocal_virtualGen, mkSwapTwoLocal_twinGen,
    Matrix.GeneralLinearGroup.coe_blockTwo, coe_virtualSwapTwo, hmat,
    Matrix.cons_val_zero, blockTwo_three_one_eq, mat3_mul_eq]
  ext r s
  fin_cases r <;> fin_cases s <;> simp [div_eq_mul_inv, mul_comm]

private lemma mkSwapTwoLocal_lam13_0 (S : Matrix.GeneralLinearGroup (Fin 2) ℂ) (hS : S * S = 1)
    (t u v w : ℂ) (hmat : (S : Matrix (Fin 2) (Fin 2) ℂ) = mat2 t u v w) (y₀ y₁ : ℂˣ) :
    (mkSwapTwoLocal 2 3 S hS ![y₀, y₁] (lam13_0 : MultiVirtualTwinGroup 2 3) :
        Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 (v / (y₀ : ℂ)) 0 (w / (y₀ : ℂ) ^ 2) 0 1 0 (t * (y₀ : ℂ) ^ 2) 0 (u * (y₀ : ℂ)) := by
  have hy₀ : (y₀ : ℂ) ≠ 0 := y₀.ne_zero
  rw [coe_lam13_0]
  simp only [map_mul, Units.val_mul, mkSwapTwoLocal_virtualGen, mkSwapTwoLocal_twinGen,
    Matrix.GeneralLinearGroup.coe_blockTwo, coe_virtualSwapTwo, hmat,
    Matrix.cons_val_zero, blockTwo_three_zero_eq, blockTwo_three_one_eq, mat3_mul_eq]
  congr 1
  · field_simp; ring
  · ring
  · field_simp; ring
  · ring
  · field_simp; ring
  · ring
  · field_simp; ring
  · ring
  · field_simp; ring

/-! #### Explicit $3 \times 3$ matrix evaluations for Definition 5.2, Case 1 -/

theorem pureThreeRepCase1_lam12_0 (ε δ : ℤˣ) (y₀ y₁ : ℂˣ) :
    (pureThreeRepCase1 ε δ y₀ y₁ lam12_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 0 ((ε : ℂ) * (1 / (y₀ : ℂ))) 0 ((δ : ℂ) * (y₀ : ℂ)) 0 0 0 0 1 := by
  dsimp only [pureThreeRepCase1, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case1]
  rw [mkSwapTwoLocal_lam12_0 _ _ (δ : ℂ) 0 0 (ε : ℂ) (coe_def51BlockCase1 ε δ) y₀ y₁]
  ext r s; fin_cases r <;> fin_cases s <;> simp [div_eq_mul_inv]

theorem pureThreeRepCase1_lam23_0 (ε δ : ℤˣ) (y₀ y₁ : ℂˣ) :
    (pureThreeRepCase1 ε δ y₀ y₁ lam23_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 0 ((ε : ℂ) * (1 / (y₀ : ℂ))) 0 ((δ : ℂ) * (y₀ : ℂ)) 0 := by
  dsimp only [pureThreeRepCase1, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case1]
  rw [mkSwapTwoLocal_lam23_0 _ _ (δ : ℂ) 0 0 (ε : ℂ) (coe_def51BlockCase1 ε δ) y₀ y₁]
  ext r s; fin_cases r <;> fin_cases s <;> simp [div_eq_mul_inv]

theorem pureThreeRepCase1_lam13_0 (ε δ : ℤˣ) (y₀ y₁ : ℂˣ) :
    (pureThreeRepCase1 ε δ y₀ y₁ lam13_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 0 0 ((ε : ℂ) * (1 / (y₀ : ℂ) ^ 2)) 0 1 0 ((δ : ℂ) * (y₀ : ℂ) ^ 2) 0 0 := by
  dsimp only [pureThreeRepCase1, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case1]
  rw [mkSwapTwoLocal_lam13_0 _ _ (δ : ℂ) 0 0 (ε : ℂ) (coe_def51BlockCase1 ε δ) y₀ y₁]
  ext r s; fin_cases r <;> fin_cases s <;> simp [div_eq_mul_inv]

theorem pureThreeRepCase1_lam12_1 (ε δ : ℤˣ) (y₀ y₁ : ℂˣ) :
    (pureThreeRepCase1 ε δ y₀ y₁ lam12_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) 0 0 0 1 :=
  mkSwapTwoLocal_lam12_1 _ _ y₀ y₁

theorem pureThreeRepCase1_lam23_1 (ε δ : ℤˣ) (y₀ y₁ : ℂˣ) :
    (pureThreeRepCase1 ε δ y₀ y₁ lam23_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) :=
  mkSwapTwoLocal_lam23_1 _ _ y₀ y₁

theorem pureThreeRepCase1_lam13_1 (ε δ : ℤˣ) (y₀ y₁ : ℂˣ) :
    (pureThreeRepCase1 ε δ y₀ y₁ lam13_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 1 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) :=
  mkSwapTwoLocal_lam13_1 _ _ y₀ y₁

/-! #### Explicit $3 \times 3$ matrix evaluations for Definition 5.2, Case 2 -/

theorem pureThreeRepCase2_lam12_0 (σ : ℤˣ) (z y₀ y₁ : ℂˣ) :
    (pureThreeRepCase2 σ z y₀ y₁ lam12_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 0 (-(σ : ℂ) / (y₀ : ℂ)) 0 ((σ : ℂ) * (y₀ : ℂ)) ((y₀ : ℂ) * (z : ℂ)) 0 0 0 1 := by
  dsimp only [pureThreeRepCase2, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case2]
  rw [mkSwapTwoLocal_lam12_0 _ _ (σ : ℂ) (z : ℂ) 0 (-(σ : ℂ)) (coe_def51BlockCase2 σ z) y₀ y₁]
  ext r s; fin_cases r <;> fin_cases s <;> simp [mul_comm]

theorem pureThreeRepCase2_lam23_0 (σ : ℤˣ) (z y₀ y₁ : ℂˣ) :
    (pureThreeRepCase2 σ z y₀ y₁ lam23_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 0 (-(σ : ℂ) / (y₀ : ℂ)) 0 ((σ : ℂ) * (y₀ : ℂ)) ((y₀ : ℂ) * (z : ℂ)) := by
  dsimp only [pureThreeRepCase2, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case2]
  rw [mkSwapTwoLocal_lam23_0 _ _ (σ : ℂ) (z : ℂ) 0 (-(σ : ℂ)) (coe_def51BlockCase2 σ z) y₀ y₁]
  ext r s; fin_cases r <;> fin_cases s <;> simp [mul_comm]

theorem pureThreeRepCase2_lam13_0 (σ : ℤˣ) (z y₀ y₁ : ℂˣ) :
    (pureThreeRepCase2 σ z y₀ y₁ lam13_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 0 0 (-(σ : ℂ) / (y₀ : ℂ) ^ 2) 0 1 0 ((σ : ℂ) * (y₀ : ℂ) ^ 2) 0
        ((y₀ : ℂ) * (z : ℂ)) := by
  dsimp only [pureThreeRepCase2, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case2]
  rw [mkSwapTwoLocal_lam13_0 _ _ (σ : ℂ) (z : ℂ) 0 (-(σ : ℂ)) (coe_def51BlockCase2 σ z) y₀ y₁]
  ext r s; fin_cases r <;> fin_cases s <;> simp [mul_comm]

theorem pureThreeRepCase2_lam12_1 (σ : ℤˣ) (z y₀ y₁ : ℂˣ) :
    (pureThreeRepCase2 σ z y₀ y₁ lam12_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) 0 0 0 1 :=
  mkSwapTwoLocal_lam12_1 _ _ y₀ y₁

theorem pureThreeRepCase2_lam23_1 (σ : ℤˣ) (z y₀ y₁ : ℂˣ) :
    (pureThreeRepCase2 σ z y₀ y₁ lam23_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) :=
  mkSwapTwoLocal_lam23_1 _ _ y₀ y₁

theorem pureThreeRepCase2_lam13_1 (σ : ℤˣ) (z y₀ y₁ : ℂˣ) :
    (pureThreeRepCase2 σ z y₀ y₁ lam13_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 1 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) :=
  mkSwapTwoLocal_lam13_1 _ _ y₀ y₁

/-! #### Explicit $3 \times 3$ matrix evaluations for Definition 5.2, Case 3 -/

theorem pureThreeRepCase3_lam12_0 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepCase3 a b y₀ y₁ lam12_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((b : ℂ) / (y₀ : ℂ)) (a / (y₀ : ℂ)) 0 (-a * (y₀ : ℂ))
        ((1 - a ^ 2) * (y₀ : ℂ) / (b : ℂ)) 0 0 0 1 := by
  dsimp only [pureThreeRepCase3, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case3]
  rw [zeta8_def,
    mkSwapTwoLocal_lam12_0 _ _ (-a) (-(a ^ 2 - 1) / (b : ℂ)) (b : ℂ) a (coe_twinMat8 a b) y₀ y₁]
  congr 1; ring

theorem pureThreeRepCase3_lam23_0 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepCase3 a b y₀ y₁ lam23_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 ((b : ℂ) / (y₀ : ℂ)) (a / (y₀ : ℂ)) 0 (-a * (y₀ : ℂ))
        ((1 - a ^ 2) * (y₀ : ℂ) / (b : ℂ)) := by
  dsimp only [pureThreeRepCase3, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case3]
  rw [zeta8_def,
    mkSwapTwoLocal_lam23_0 _ _ (-a) (-(a ^ 2 - 1) / (b : ℂ)) (b : ℂ) a (coe_twinMat8 a b) y₀ y₁]
  congr 1; ring

theorem pureThreeRepCase3_lam13_0 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepCase3 a b y₀ y₁ lam13_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((b : ℂ) / (y₀ : ℂ)) 0 (a / (y₀ : ℂ) ^ 2) 0 1 0 (-a * (y₀ : ℂ) ^ 2) 0
        ((1 - a ^ 2) * (y₀ : ℂ) / (b : ℂ)) := by
  dsimp only [pureThreeRepCase3, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case3]
  rw [zeta8_def,
    mkSwapTwoLocal_lam13_0 _ _ (-a) (-(a ^ 2 - 1) / (b : ℂ)) (b : ℂ) a (coe_twinMat8 a b) y₀ y₁]
  congr 1; ring

theorem pureThreeRepCase3_lam12_1 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepCase3 a b y₀ y₁ lam12_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) 0 0 0 1 := by
  dsimp only [pureThreeRepCase3, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case3]
  rw [zeta8_def]
  exact mkSwapTwoLocal_lam12_1 _ _ y₀ y₁

theorem pureThreeRepCase3_lam23_1 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepCase3 a b y₀ y₁ lam23_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) := by
  dsimp only [pureThreeRepCase3, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case3]
  rw [zeta8_def]
  exact mkSwapTwoLocal_lam23_1 _ _ y₀ y₁

theorem pureThreeRepCase3_lam13_1 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepCase3 a b y₀ y₁ lam13_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 1 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) := by
  dsimp only [pureThreeRepCase3, MonoidHom.comp_apply, Subgroup.coe_subtype, def5_1_case3]
  rw [zeta8_def]
  exact mkSwapTwoLocal_lam13_1 _ _ y₀ y₁

end Definition52

/-! ### Theorems 5.3 and 5.4: Irreducibility of complex representations of $M_2VPT_3$
(`main.tex:1618-1768`) -/

section IrreducibilityTheorems

private lemma exists_mem_single_of_typeOne_diag
    (ζ : MultiVirtualTwinGroup.pureSubgroup 2 3 →* Matrix.GeneralLinearGroup (Fin 3) ℂ)
    {y₀ y₁ : ℂˣ} (hy : y₀ ≠ y₁)
    (h12 : (ζ lam12_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) 0 0 0 1)
    (h23 : (ζ lam23_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)))
    (h13 : (ζ lam13_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 1 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)))
    (W : Submodule ℂ (Fin 3 → ℂ))
    (hW : ∀ g : MultiVirtualTwinGroup.pureSubgroup 2 3,
      ∀ w ∈ W, (ζ g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w ∈ W)
    (hne : W ≠ ⊥) :
    ∃ r : Fin 3, Pi.single r (1 : ℂ) ∈ W := by
  have hy₀ : (y₀ : ℂ) ≠ 0 := y₀.ne_zero
  have hy₁ : (y₁ : ℂ) ≠ 0 := y₁.ne_zero
  have hval_ne : (y₀ : ℂ) ≠ (y₁ : ℂ) := fun h ↦ hy (Units.ext h)
  let q : ℂ := (y₁ : ℂ) / (y₀ : ℂ)
  have hq_ne_one : q ≠ 1 := by
    intro hq1
    have : (y₁ : ℂ) = (y₀ : ℂ) := (div_eq_one_iff_eq hy₀).mp hq1
    exact hval_ne this.symm
  by_cases hq_neg : q = -1
  · -- Eigenvalues `(-1, -1, 1)` case (`y₁ = -y₀`)
    have hq_inv : (y₀ : ℂ) / (y₁ : ℂ) = -1 := by
      have hy1_eq : (y₁ : ℂ) = -(y₀ : ℂ) := by
        have h1 : (y₁ : ℂ) = (-1) * (y₀ : ℂ) := (div_eq_iff hy₀).mp hq_neg
        linear_combination h1
      rw [hy1_eq, div_neg, div_self hy₀]
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨r, hr0⟩ : ∃ r : Fin 3, w r ≠ 0 := Function.ne_iff.mp hw0
    have htwo : (2 : ℂ) ≠ 0 := by norm_num
    fin_cases r
    · refine ⟨0, ?_⟩
      have hw0_ne : w 0 ≠ 0 := hr0
      let v := (ζ lam23_1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w + w
      have hv_mem : v ∈ W := W.add_mem (hW lam23_1 w hw) hw
      have hv_eq : v = (2 * w 0) • Pi.single 0 (1 : ℂ) := by
        ext s
        fin_cases s <;>
          simp [v, h23, show (y₁ : ℂ) / (y₀ : ℂ) = -1 from hq_neg, hq_inv,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      have hsmul : (2 * w 0)⁻¹ • v ∈ W := W.smul_mem (2 * w 0)⁻¹ hv_mem
      rw [hv_eq, smul_smul, inv_mul_cancel₀ (mul_ne_zero htwo hw0_ne), one_smul] at hsmul
      exact hsmul
    · refine ⟨1, ?_⟩
      have hw1_ne : w 1 ≠ 0 := hr0
      let v := (ζ lam13_1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w + w
      have hv_mem : v ∈ W := W.add_mem (hW lam13_1 w hw) hw
      have hv_eq : v = (2 * w 1) • Pi.single 1 (1 : ℂ) := by
        ext s
        fin_cases s <;>
          simp [v, h13, show (y₁ : ℂ) / (y₀ : ℂ) = -1 from hq_neg, hq_inv,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      have hsmul : (2 * w 1)⁻¹ • v ∈ W := W.smul_mem (2 * w 1)⁻¹ hv_mem
      rw [hv_eq, smul_smul, inv_mul_cancel₀ (mul_ne_zero htwo hw1_ne), one_smul] at hsmul
      exact hsmul
    · refine ⟨2, ?_⟩
      have hw2_ne : w 2 ≠ 0 := hr0
      let v := (ζ lam12_1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w + w
      have hv_mem : v ∈ W := W.add_mem (hW lam12_1 w hw) hw
      have hv_eq : v = (2 * w 2) • Pi.single 2 (1 : ℂ) := by
        ext s
        fin_cases s <;>
          simp [v, h12, show (y₁ : ℂ) / (y₀ : ℂ) = -1 from hq_neg, hq_inv,
            Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        ring
      have hsmul : (2 * w 2)⁻¹ • v ∈ W := W.smul_mem (2 * w 2)⁻¹ hv_mem
      rw [hv_eq, smul_smul, inv_mul_cancel₀ (mul_ne_zero htwo hw2_ne), one_smul] at hsmul
      exact hsmul
  · -- Three distinct eigenvalues `(q, q⁻¹, 1)` case (`y₀² ≠ y₁²`)
    let d : Fin 3 → ℂ := ![q, (y₀ : ℂ) / (y₁ : ℂ), 1]
    have hdiag : (ζ lam12_1 : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal d := by
      rw [h12]
      ext r s
      fin_cases r <;> fin_cases s <;> simp [d, q, Matrix.diagonal]
    have hq_ne_inv : q ≠ (y₀ : ℂ) / (y₁ : ℂ) := by
      intro heq
      have hsq : q ^ 2 = 1 := by
        dsimp only [q] at heq ⊢
        field_simp at heq ⊢
        linear_combination heq
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact hq_ne_one h1
      · exact hq_neg hm1
    have hinv_ne_one : (y₀ : ℂ) / (y₁ : ℂ) ≠ 1 := by
      intro heq
      exact hval_ne ((div_eq_one_iff_eq hy₁).mp heq)
    have hd_inj : Function.Injective d := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hq_ne_inv
      · exact absurd hij hq_ne_one
      · exact absurd hij.symm hq_ne_inv
      · rfl
      · exact absurd hij hinv_ne_one
      · exact absurd hij.symm hq_ne_one
      · exact absurd hij.symm hinv_ne_one
      · rfl
    exact Representation.exists_mem_single_of_diagonal ζ lam12_1 d hd_inj hdiag W hW hne

/-- The representation $\zeta : M_2VPT_3 \to^* \mathrm{GL}_3(\mathbb{C})$ of Theorem 5.3
(`main.tex` lines 1618–1662), obtained by restricting `zeta2 2 3 ![y₀, y₁]` to
`MultiVirtualTwinGroup.pureSubgroup 2 3`. -/
noncomputable def pureThreeRepZeta2 (y₀ y₁ : ℂˣ) :
    MultiVirtualTwinGroup.pureSubgroup 2 3 →* Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  (zeta2 2 3 ![y₀, y₁]).comp (MultiVirtualTwinGroup.pureSubgroup 2 3).subtype

theorem pureThreeRepZeta2_eq_case1 (y₀ y₁ : ℂˣ) :
    pureThreeRepZeta2 y₀ y₁ = pureThreeRepCase1 1 1 y₀ y₁ := by
  rw [pureThreeRepCase1, def5_1_case1_one_one, pureThreeRepZeta2]

theorem pureThreeRepZeta2_lam12_0 (y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta2 y₀ y₁ lam12_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 0 (1 / (y₀ : ℂ)) 0 (y₀ : ℂ) 0 0 0 0 1 := by
  rw [pureThreeRepZeta2_eq_case1, pureThreeRepCase1_lam12_0]
  ext r s; fin_cases r <;> fin_cases s <;> simp

theorem pureThreeRepZeta2_lam23_0 (y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta2 y₀ y₁ lam23_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 0 (1 / (y₀ : ℂ)) 0 (y₀ : ℂ) 0 := by
  rw [pureThreeRepZeta2_eq_case1, pureThreeRepCase1_lam23_0]
  ext r s; fin_cases r <;> fin_cases s <;> simp

theorem pureThreeRepZeta2_lam13_0 (y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta2 y₀ y₁ lam13_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 0 0 (1 / (y₀ : ℂ) ^ 2) 0 1 0 ((y₀ : ℂ) ^ 2) 0 0 := by
  rw [pureThreeRepZeta2_eq_case1, pureThreeRepCase1_lam13_0]
  ext r s; fin_cases r <;> fin_cases s <;> simp

theorem pureThreeRepZeta2_lam12_1 (y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta2 y₀ y₁ lam12_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) 0 0 0 1 := by
  rw [pureThreeRepZeta2_eq_case1, pureThreeRepCase1_lam12_1]

theorem pureThreeRepZeta2_lam23_1 (y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta2 y₀ y₁ lam23_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) := by
  rw [pureThreeRepZeta2_eq_case1, pureThreeRepCase1_lam23_1]

theorem pureThreeRepZeta2_lam13_1 (y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta2 y₀ y₁ lam13_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 1 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) := by
  rw [pureThreeRepZeta2_eq_case1, pureThreeRepCase1_lam13_1]

/-- **Theorem 5.3** (`main.tex` lines 1618–1688): the representation
`pureThreeRepZeta2 y₀ y₁ : M_2VPT_3 →* GL_3(ℂ)` is irreducible if and only if `y₀ ≠ y₁`. -/
theorem theorem_5_3 (y₀ y₁ : ℂˣ) :
    Representation.IsIrreducibleMatrixRep (pureThreeRepZeta2 y₀ y₁) ↔ y₀ ≠ y₁ := by
  constructor
  · intro hirr heq
    subst heq
    let v : Fin 3 → ℂ := ![1, (y₀ : ℂ), (y₀ : ℂ) ^ 2]
    have hv0 : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hfix_all : ∀ g : MultiVirtualTwinGroup 2 3,
        (zeta2 2 3 ![y₀, y₀] g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ v = v := by
      intro g
      induction g using MultiVirtualTwinGroup.induction_on with
      | twin i =>
        simp
      | virtual α i =>
        fin_cases α <;> fin_cases i <;>
          (ext r; fin_cases r <;>
            simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.blockTwo_def, pow_two])
      | one =>
        simp
      | mul x y ihx ihy =>
        rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ihy, ihx]
      | inv x ihx =>
        have h1 := congrArg
          (fun w ↦ ((zeta2 2 3 ![y₀, y₀] x⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w)) ihx
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel,
          map_one, Units.val_one, Matrix.one_mulVec] at h1
        exact h1.symm
    refine Representation.not_isIrreducibleMatrixRep_of_common_eigenvector (by decide)
      (pureThreeRepZeta2 y₀ y₀) ⟨v, hv0, fun g ↦ ⟨1, ?_⟩⟩ hirr
    rw [one_smul]
    exact hfix_all g.1
  · intro hy
    refine Representation.isIrreducibleMatrixRep_of_swap_and_diag_action (by decide)
      (pureThreeRepZeta2 y₀ y₁) ?_ (fun W hW hne ↦
        exists_mem_single_of_typeOne_diag (pureThreeRepZeta2 y₀ y₁) hy
          (pureThreeRepZeta2_lam12_1 y₀ y₁)
          (pureThreeRepZeta2_lam23_1 y₀ y₁)
          (pureThreeRepZeta2_lam13_1 y₀ y₁) W hW hne)
    intro i
    fin_cases i
    · refine ⟨lam12_0, y₀, y₀⁻¹, ?_, ?_⟩
      · ext r; fin_cases r <;> simp [pureThreeRepZeta2_lam12_0]
      · ext r; fin_cases r <;> simp [pureThreeRepZeta2_lam12_0]
    · refine ⟨lam23_0, y₀, y₀⁻¹, ?_, ?_⟩
      · ext r; fin_cases r <;> simp [pureThreeRepZeta2_lam23_0]
      · ext r; fin_cases r <;> simp [pureThreeRepZeta2_lam23_0]

/-- The representation $\zeta : M_2VPT_3 \to^* \mathrm{GL}_3(\mathbb{C})$ of Theorem 5.4
(`main.tex` lines 1690–1738), obtained by restricting `zeta8 2 3 a b ![y₀, y₁]` to
`MultiVirtualTwinGroup.pureSubgroup 2 3`. -/
noncomputable def pureThreeRepZeta8 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    MultiVirtualTwinGroup.pureSubgroup 2 3 →* Matrix.GeneralLinearGroup (Fin 3) ℂ :=
  (zeta8 2 3 a b ![y₀, y₁]).comp (MultiVirtualTwinGroup.pureSubgroup 2 3).subtype

theorem pureThreeRepZeta8_eq_case3 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    pureThreeRepZeta8 a b y₀ y₁ = pureThreeRepCase3 a b y₀ y₁ := by
  rfl

theorem pureThreeRepZeta8_lam12_0 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta8 a b y₀ y₁ lam12_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((b : ℂ) / (y₀ : ℂ)) (a / (y₀ : ℂ)) 0 (-a * (y₀ : ℂ))
        ((1 - a ^ 2) * (y₀ : ℂ) / (b : ℂ)) 0 0 0 1 :=
  pureThreeRepCase3_lam12_0 a b y₀ y₁

theorem pureThreeRepZeta8_lam23_0 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta8 a b y₀ y₁ lam23_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 ((b : ℂ) / (y₀ : ℂ)) (a / (y₀ : ℂ)) 0 (-a * (y₀ : ℂ))
        ((1 - a ^ 2) * (y₀ : ℂ) / (b : ℂ)) :=
  pureThreeRepCase3_lam23_0 a b y₀ y₁

theorem pureThreeRepZeta8_lam13_0 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta8 a b y₀ y₁ lam13_0 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((b : ℂ) / (y₀ : ℂ)) 0 (a / (y₀ : ℂ) ^ 2) 0 1 0 (-a * (y₀ : ℂ) ^ 2) 0
        ((1 - a ^ 2) * (y₀ : ℂ) / (b : ℂ)) :=
  pureThreeRepCase3_lam13_0 a b y₀ y₁

theorem pureThreeRepZeta8_lam12_1 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta8 a b y₀ y₁ lam12_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) 0 0 0 1 :=
  pureThreeRepCase3_lam12_1 a b y₀ y₁

theorem pureThreeRepZeta8_lam23_1 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta8 a b y₀ y₁ lam23_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 1 0 0 0 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) :=
  pureThreeRepCase3_lam23_1 a b y₀ y₁

theorem pureThreeRepZeta8_lam13_1 (a : ℂ) (b y₀ y₁ : ℂˣ) :
    (pureThreeRepZeta8 a b y₀ y₁ lam13_1 : Matrix (Fin 3) (Fin 3) ℂ) =
      mat3 ((y₁ : ℂ) / (y₀ : ℂ)) 0 0 0 1 0 0 0 ((y₀ : ℂ) / (y₁ : ℂ)) :=
  pureThreeRepCase3_lam13_1 a b y₀ y₁

/-- **Theorem 5.4** (`main.tex` lines 1690–1768): assuming `y₀ ≠ y₁`, the representation
`pureThreeRepZeta8 a b y₀ y₁ : M_2VPT_3 →* GL_3(ℂ)` is irreducible if and only if `a ≠ 0`. -/
theorem theorem_5_4 (a : ℂ) (b y₀ y₁ : ℂˣ) (hy : y₀ ≠ y₁) :
    Representation.IsIrreducibleMatrixRep (pureThreeRepZeta8 a b y₀ y₁) ↔ a ≠ 0 := by
  constructor
  · intro hirr ha0
    subst ha0
    let e₀ : Fin 3 → ℂ := Pi.single (0 : Fin 3) (1 : ℂ)
    have he₀ : e₀ ≠ 0 := fun h ↦
      (one_ne_zero (α := ℂ)) (by simpa [e₀] using congrFun h (0 : Fin 3))
    -- At `a = 0`, the subgroup of elements having `e₀` as an eigenvector contains all 6 generators.
    let S : Subgroup (MultiVirtualTwinGroup.pureSubgroup 2 3) :=
      { carrier := {g | ∃ c : ℂ,
          (pureThreeRepZeta8 0 b y₀ y₁ g : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ e₀ = c • e₀}
        one_mem' := ⟨1, by simp⟩
        mul_mem' := by
          rintro x y ⟨cx, hcx⟩ ⟨cy, hcy⟩
          refine ⟨cx * cy, ?_⟩
          rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hcy, Matrix.mulVec_smul, hcx,
            smul_smul, mul_comm]
        inv_mem' := by
          rintro x ⟨cx, hcx⟩
          have hcx_ne : cx ≠ 0 := by
            intro h0
            rw [h0, zero_smul] at hcx
            have h1 := congrArg
              (fun w ↦ (pureThreeRepZeta8 0 b y₀ y₁ x⁻¹ : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w) hcx
            rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel,
              map_one, Units.val_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
            exact he₀ h1
          refine ⟨cx⁻¹, ?_⟩
          have h1 := congrArg
            (fun w ↦ cx⁻¹ • ((pureThreeRepZeta8 0 b y₀ y₁ x⁻¹ :
              Matrix (Fin 3) (Fin 3) ℂ) *ᵥ w)) hcx
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel,
            map_one, Units.val_one, Matrix.one_mulVec, Matrix.mulVec_smul,
            smul_smul, inv_mul_cancel₀ hcx_ne, one_smul] at h1
          exact h1.symm }
    have hS_top : S = ⊤ := by
      rw [eq_top_iff, ← closure_six_pureGens_eq_top, Subgroup.closure_le]
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl)
      · refine ⟨(b : ℂ) / (y₀ : ℂ), ?_⟩
        ext r; fin_cases r <;> simp [e₀, pureThreeRepZeta8_lam12_0]
      · refine ⟨(b : ℂ) / (y₀ : ℂ), ?_⟩
        ext r; fin_cases r <;> simp [e₀, pureThreeRepZeta8_lam13_0]
      · refine ⟨1, ?_⟩
        ext r; fin_cases r <;> simp [e₀, pureThreeRepZeta8_lam23_0]
      · refine ⟨(y₁ : ℂ) / (y₀ : ℂ), ?_⟩
        ext r; fin_cases r <;> simp [e₀, pureThreeRepZeta8_lam12_1]
      · refine ⟨(y₁ : ℂ) / (y₀ : ℂ), ?_⟩
        ext r; fin_cases r <;> simp [e₀, pureThreeRepZeta8_lam13_1]
      · refine ⟨1, ?_⟩
        ext r; fin_cases r <;> simp [e₀, pureThreeRepZeta8_lam23_1]
    refine Representation.not_isIrreducibleMatrixRep_of_common_eigenvector (by decide)
      (pureThreeRepZeta8 0 b y₀ y₁) ⟨e₀, he₀, fun g ↦ ?_⟩ hirr
    have hg : g ∈ S := by rw [hS_top]; exact Subgroup.mem_top g
    exact hg
  · intro ha
    have hy₀ : (y₀ : ℂ) ≠ 0 := y₀.ne_zero
    refine Representation.isIrreducibleMatrixRep_of_span_basis (by decide)
      (pureThreeRepZeta8 a b y₀ y₁) fun W hW hne ↦ ?_
    -- Helper: if `e₀ ∈ W`, then `e₁ ∈ W` and `e₂ ∈ W`.
    have he0_to_all : Pi.single 0 (1 : ℂ) ∈ W →
        Pi.single 1 (1 : ℂ) ∈ W ∧ Pi.single 2 (1 : ℂ) ∈ W := by
      intro he0
      have he1 : Pi.single 1 (1 : ℂ) ∈ W := by
        let v := (pureThreeRepZeta8 a b y₀ y₁ lam12_0 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
          Pi.single 0 (1 : ℂ) - ((b : ℂ) / (y₀ : ℂ)) • Pi.single 0 (1 : ℂ)
        have hv_mem : v ∈ W := W.sub_mem (hW lam12_0 _ he0) (W.smul_mem _ he0)
        have hv_eq : v = (-a * (y₀ : ℂ)) • Pi.single 1 (1 : ℂ) := by
          ext r; fin_cases r <;> simp [v, pureThreeRepZeta8_lam12_0]
        have hc_ne : -a * (y₀ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) hy₀
        have hsmul := W.smul_mem (-a * (y₀ : ℂ))⁻¹ hv_mem
        rw [hv_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsmul
        exact hsmul
      have he2 : Pi.single 2 (1 : ℂ) ∈ W := by
        let v := (pureThreeRepZeta8 a b y₀ y₁ lam13_0 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
          Pi.single 0 (1 : ℂ) - ((b : ℂ) / (y₀ : ℂ)) • Pi.single 0 (1 : ℂ)
        have hv_mem : v ∈ W := W.sub_mem (hW lam13_0 _ he0) (W.smul_mem _ he0)
        have hv_eq : v = (-a * (y₀ : ℂ) ^ 2) • Pi.single 2 (1 : ℂ) := by
          ext r; fin_cases r <;> simp [v, pureThreeRepZeta8_lam13_0]
        have hc_ne : -a * (y₀ : ℂ) ^ 2 ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr ha) (pow_ne_zero 2 hy₀)
        have hsmul := W.smul_mem (-a * (y₀ : ℂ) ^ 2)⁻¹ hv_mem
        rw [hv_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsmul
        exact hsmul
      exact ⟨he1, he2⟩
    obtain ⟨r, hr⟩ := exists_mem_single_of_typeOne_diag (pureThreeRepZeta8 a b y₀ y₁) hy
      (pureThreeRepZeta8_lam12_1 a b y₀ y₁)
      (pureThreeRepZeta8_lam23_1 a b y₀ y₁)
      (pureThreeRepZeta8_lam13_1 a b y₀ y₁) W hW hne
    have he0 : Pi.single 0 (1 : ℂ) ∈ W := by
      fin_cases r
      · exact hr
      · let v := (pureThreeRepZeta8 a b y₀ y₁ lam12_0 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
          Pi.single 1 (1 : ℂ) -
          ((1 - a ^ 2) * (y₀ : ℂ) / (b : ℂ)) • Pi.single 1 (1 : ℂ)
        have hv_mem : v ∈ W := W.sub_mem (hW lam12_0 _ hr) (W.smul_mem _ hr)
        have hv_eq : v = (a / (y₀ : ℂ)) • Pi.single 0 (1 : ℂ) := by
          ext t; fin_cases t <;> simp [v, pureThreeRepZeta8_lam12_0]
        have hc_ne : a / (y₀ : ℂ) ≠ 0 := div_ne_zero ha hy₀
        have hsmul := W.smul_mem (a / (y₀ : ℂ))⁻¹ hv_mem
        rw [hv_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsmul
        exact hsmul
      · let v := (pureThreeRepZeta8 a b y₀ y₁ lam13_0 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
          Pi.single 2 (1 : ℂ) -
          ((1 - a ^ 2) * (y₀ : ℂ) / (b : ℂ)) • Pi.single 2 (1 : ℂ)
        have hv_mem : v ∈ W := W.sub_mem (hW lam13_0 _ hr) (W.smul_mem _ hr)
        have hv_eq : v = (a / (y₀ : ℂ) ^ 2) • Pi.single 0 (1 : ℂ) := by
          ext t; fin_cases t <;> simp [v, pureThreeRepZeta8_lam13_0]
        have hc_ne : a / (y₀ : ℂ) ^ 2 ≠ 0 := div_ne_zero ha (pow_ne_zero 2 hy₀)
        have hsmul := W.smul_mem (a / (y₀ : ℂ) ^ 2)⁻¹ hv_mem
        rw [hv_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsmul
        exact hsmul
    obtain ⟨he1, he2⟩ := he0_to_all he0
    intro s
    fin_cases s
    · exact he0
    · exact he1
    · exact he2

end IrreducibilityTheorems

end Papers.arxiv_2605_13090
