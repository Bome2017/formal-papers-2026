module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Sengoku, Haruki Watanabe, "Absence
   of nontrivial local conserved quantities in a class of $U(1)$-symmetric spin-1 chains",
   arXiv:2608.17548 (v1), https://arxiv.org/abs/2608.17548v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.LatticeOperator
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic

/-!
# Spin-1 Dipolar/Quadrupolar Operator Basis and $U(1)$-Symmetric Spin-1 Chain Models

This module formalizes Section II, Appendix C.1, and the periodic Motzkin Hamiltonian setup of
Appendix D of Shunsuke Sengoku and Haruki Watanabe, *Absence of nontrivial local
conserved quantities in a class of $U(1)$-symmetric spin-1 chains* (`arXiv:2608.17548v1`).

## Main declarations

- `spinSx`, `spinSy`, `spinSz`, `opE0`, `opEp1`, `opEm1`, `opF0`, `opFp1`, `opFm1`, `opFp2`,
  `opFm2`: single-site spin-$1$ matrices and dipolar/quadrupolar basis matrices on `Fin 3`.
- `Spin1Tag`, `spin1TagMatrix`, `spin1Coord`, `spin1Basis`, `spin1Comm`, `spin1Anticomm`:
  traceless tag type, 9-element basis of `Matrix (Fin 3) (Fin 3) ℂ`, and Tables I & II.
- `U1Couplings`, `u1H2`, `u1H1`, `u1Hamiltonian`, `totalSz`, `VanishingPattern`, `spin1Len`,
  `IsKLocalConserved`: general $U(1)$-symmetric chain, total $S^z$, and patterns (i)--(vi).
- `frustrationFreeCouplings`, `frustrationFreeLocal`, `frustrationFreeHamiltonian`: the
  frustration-free spin-$1$ chain and its decomposition up to an explicit scalar shift.
- `twoSiteProj`, `motzkinKetU`, `motzkinKetD`, `motzkinKetF`, `motzkinProjU`, `motzkinProjD`,
  `motzkinProjF`, `motzkinLocal`, `motzkinHamiltonian`, `motzkinPBC`: periodic Motzkin chains.

## Source correspondence

- `ffspin_abs_v4.tex` (`arXiv:2608.17548v1`):
  - `\label{eq:Horig}`: `frustrationFreeLocal`, `frustrationFreeHamiltonian`
  - `\label{eq:basis}`: `opE0`..`opFm2`, `opE0_eq_spinSz`, `opEp1_eq_spinSx_spinSy`,
    `opF0_eq_spin_sq`, `opFp1_eq_anticomm`, `opFp2_eq_opEp1_sq`, `spin1Basis`
  - `\label{eq:weight-def}`: `Spin1Tag.weight`, `optionWeight`, `commutator_opE0_spin1Basis`
  - `\label{tab:comm}`, `\label{tab:anticomm}`: `spin1Comm`, `commutator_spin1TagMatrix`,
    `spin1Anticomm`, `anticommutator_spin1TagMatrix`
  - `\label{eq:Hgen}`, `\label{eq:H2H1-def}`: `U1Couplings`, `u1H2`,
    `u1H1`, `u1Hamiltonian`, `totalSz`, `commutator_totalSz_u1Hamiltonian`, `VanishingPattern`
  - `\label{eq:H}`, `\label{eq:coup}`: `frustrationFreeCouplings`,
    `frustrationFreeHamiltonian_eq_u1Hamiltonian`, `vanishingPattern_p1_frustrationFreeCouplings`
  - `\label{eq:Q-expand}`: `spin1Len`, `IsKLocalConserved`
  - `\label{eq:Ht-def}`, `\label{eq:Hpbc}`: `motzkinProjU`, `motzkinProjD`,
    `motzkinProjF`, `motzkinLocal`, `motzkinHamiltonian`, `motzkinPBC`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17548

open QuantumInformation
open scoped Matrix

section Spin1Basis

/-- Single-site spin-$1$ operator $S^z = \mathrm{diag}(1, 0, -1)$ on `Fin 3`. -/
def spinSz : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun | 0, 0 => 1 | 2, 2 => -1 | _, _ => 0
theorem spinSz_def : spinSz = Matrix.of fun | 0, 0 => 1 | 2, 2 => -1 | _, _ => 0 := by rfl

/-- Single-site spin-$1$ operator $S^x$ in the $\{|+1\rangle, |0\rangle, |-1\rangle\}$ basis. -/
noncomputable def spinSx : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 : ℂ) / (Real.sqrt 2 : ℂ)) •
    (Matrix.of fun | 0, 1 => 1 | 1, 0 => 1 | 1, 2 => 1 | 2, 1 => 1 | _, _ => 0 :
      Matrix (Fin 3) (Fin 3) ℂ)

theorem spinSx_def :
    spinSx = ((1 : ℂ) / (Real.sqrt 2 : ℂ)) •
      (Matrix.of fun | 0, 1 => 1 | 1, 0 => 1 | 1, 2 => 1 | 2, 1 => 1 | _, _ => 0 :
        Matrix (Fin 3) (Fin 3) ℂ) := by rfl

/-- Single-site spin-$1$ operator $S^y$ in the $\{|+1\rangle, |0\rangle, |-1\rangle\}$ basis. -/
noncomputable def spinSy : Matrix (Fin 3) (Fin 3) ℂ :=
  ((-Complex.I) / (Real.sqrt 2 : ℂ)) •
    (Matrix.of fun | 0, 1 => 1 | 1, 0 => -1 | 1, 2 => 1 | 2, 1 => -1 | _, _ => 0 :
      Matrix (Fin 3) (Fin 3) ℂ)

theorem spinSy_def :
    spinSy = ((-Complex.I) / (Real.sqrt 2 : ℂ)) •
      (Matrix.of fun | 0, 1 => 1 | 1, 0 => -1 | 1, 2 => 1 | 2, 1 => -1 | _, _ => 0 :
        Matrix (Fin 3) (Fin 3) ℂ) := by rfl

/-- Dipolar spin-$1$ basis operator $E_0 = \mathrm{diag}(1, 0, -1)$. -/
def opE0 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun | 0, 0 => 1 | 2, 2 => -1 | _, _ => 0
theorem opE0_def : opE0 = Matrix.of fun | 0, 0 => 1 | 2, 2 => -1 | _, _ => 0 := by rfl

/-- Dipolar raising operator $E_{+1}$ with $+1$ on entries $(0, 1)$ and $(1, 2)$. -/
def opEp1 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun | 0, 1 => 1 | 1, 2 => 1 | _, _ => 0
theorem opEp1_def : opEp1 = Matrix.of fun | 0, 1 => 1 | 1, 2 => 1 | _, _ => 0 := by rfl

/-- Dipolar lowering operator $E_{-1}$ with $+1$ on entries $(1, 0)$ and $(2, 1)$. -/
def opEm1 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0
theorem opEm1_def : opEm1 = Matrix.of fun | 1, 0 => 1 | 2, 1 => 1 | _, _ => 0 := by rfl

/-- Quadrupolar diagonal operator $F_0 = \mathrm{diag}(1, -2, 1)$. -/
def opF0 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun | 0, 0 => 1 | 1, 1 => -2 | 2, 2 => 1 | _, _ => 0
theorem opF0_def :
    opF0 = Matrix.of fun | 0, 0 => 1 | 1, 1 => -2 | 2, 2 => 1 | _, _ => 0 := by rfl

/-- Quadrupolar weight-$+1$ operator $F_{+1}$ with $+1$ at $(0, 1)$ and $-1$ at $(1, 2)$. -/
def opFp1 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun | 0, 1 => 1 | 1, 2 => -1 | _, _ => 0
theorem opFp1_def : opFp1 = Matrix.of fun | 0, 1 => 1 | 1, 2 => -1 | _, _ => 0 := by rfl

/-- Quadrupolar weight-$-1$ operator $F_{-1}$ with $+1$ at $(1, 0)$ and $-1$ at $(2, 1)$. -/
def opFm1 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun | 1, 0 => 1 | 2, 1 => -1 | _, _ => 0
theorem opFm1_def : opFm1 = Matrix.of fun | 1, 0 => 1 | 2, 1 => -1 | _, _ => 0 := by rfl

/-- Quadrupolar weight-$+2$ operator $F_{+2}$ with $+1$ at $(0, 2)$. -/
def opFp2 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun | 0, 2 => 1 | _, _ => 0
theorem opFp2_def : opFp2 = Matrix.of fun | 0, 2 => 1 | _, _ => 0 := by rfl

/-- Quadrupolar weight-$-2$ operator $F_{-2}$ with $+1$ at $(2, 0)$. -/
def opFm2 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun | 2, 0 => 1 | _, _ => 0
theorem opFm2_def : opFm2 = Matrix.of fun | 2, 0 => 1 | _, _ => 0 := by rfl

private lemma fin3_ext {M N : Matrix (Fin 3) (Fin 3) ℂ}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma csqrt2_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  norm_cast; exact Real.sq_sqrt (by norm_num)

private lemma csqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)

private lemma spinSx_eq_ep1_add_em1 :
    spinSx = ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • (opEp1 + opEm1) := by
  refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [spinSx_def, opEp1_def, opEm1_def]

private lemma spinSy_eq_ep1_sub_em1 :
    spinSy = ((-Complex.I) / (Real.sqrt 2 : ℂ)) • (opEp1 - opEm1) := by
  refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [spinSy_def, opEp1_def, opEm1_def]

/-- Spin-operator expression $E_0 = S^z$. -/
theorem opE0_eq_spinSz : opE0 = spinSz := by rfl

/-- Spin-operator expression $E_{+1} = (S^x + i S^y) / \sqrt{2}$. -/
theorem opEp1_eq_spinSx_spinSy :
    opEp1 = ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • (spinSx + Complex.I • spinSy) := by
  have hs := csqrt2_sq; have hne := csqrt2_ne_zero
  have hc1 : ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    field_simp [hne]; exact hs.symm
  have hc2 : ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * Complex.I * ((-Complex.I) / (Real.sqrt 2 : ℂ)) =
      1 / 2 := by field_simp [hne]; rw [Complex.I_sq, hs]; ring
  rw [spinSx_eq_ep1_add_em1, spinSy_eq_ep1_sub_em1, smul_add, smul_smul, smul_smul, smul_smul,
    hc1, hc2]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Spin-operator expression $F_0 = -(S^x)^2 - (S^y)^2 + 2(S^z)^2$. -/
theorem opF0_eq_spin_sq :
    opF0 = -(spinSx ^ 2) - spinSy ^ 2 + (2 : ℂ) • spinSz ^ 2 := by
  have hs := csqrt2_sq; have hne := csqrt2_ne_zero
  have hc1 : ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    field_simp [hne]; exact hs.symm
  have hc2 : ((-Complex.I) / (Real.sqrt 2 : ℂ)) * ((-Complex.I) / (Real.sqrt 2 : ℂ)) = -1 / 2 := by
    field_simp [hne]; rw [Complex.I_sq, hs]; ring
  rw [show spinSx ^ 2 = ((1 : ℂ) / 2) • ((opEp1 + opEm1) * (opEp1 + opEm1)) by
        rw [sq, spinSx_eq_ep1_add_em1, smul_mul_smul_comm, hc1],
      show spinSy ^ 2 = ((-1 : ℂ) / 2) • ((opEp1 - opEm1) * (opEp1 - opEm1)) by
        rw [sq, spinSy_eq_ep1_sub_em1, smul_mul_smul_comm, hc2]]
  refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [opF0_def, spinSz_def, opEp1_def, opEm1_def, sq, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      smul_eq_mul]; norm_num)

/-- Spin-operator anticommutator expression $F_{+1} = \{S^z, E_{+1}\}$. -/
theorem opFp1_eq_anticomm : opFp1 = spinSz * opEp1 + opEp1 * spinSz := by
  refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [opFp1_def, spinSz_def, opEp1_def, Matrix.mul_apply, Fin.sum_univ_three]

/-- Spin-operator square expression $F_{+2} = E_{+1}^2$. -/
theorem opFp2_eq_opEp1_sq : opFp2 = opEp1 ^ 2 := by
  refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [opFp2_def, opEp1_def, sq, Matrix.mul_apply, Fin.sum_univ_three]

@[simp] theorem opEp1_conjTranspose : opEp1ᴴ = opEm1 := by
  refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [opEp1_def, opEm1_def]
@[simp] theorem opEm1_conjTranspose : opEm1ᴴ = opEp1 := by
  rw [← opEp1_conjTranspose, Matrix.conjTranspose_conjTranspose]
/-- Conjugate-transpose relation $E_{-1} = E_{+1}^\dagger$. -/
theorem opEm1_eq_conjTranspose : opEm1 = opEp1ᴴ := by exact opEp1_conjTranspose.symm

@[simp] theorem opFp1_conjTranspose : opFp1ᴴ = opFm1 := by
  refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [opFp1_def, opFm1_def]
@[simp] theorem opFm1_conjTranspose : opFm1ᴴ = opFp1 := by
  rw [← opFp1_conjTranspose, Matrix.conjTranspose_conjTranspose]
/-- Conjugate-transpose relation $F_{-1} = F_{+1}^\dagger$. -/
theorem opFm1_eq_conjTranspose : opFm1 = opFp1ᴴ := by exact opFp1_conjTranspose.symm

@[simp] theorem opFp2_conjTranspose : opFp2ᴴ = opFm2 := by
  refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [opFp2_def, opFm2_def]
@[simp] theorem opFm2_conjTranspose : opFm2ᴴ = opFp2 := by
  rw [← opFp2_conjTranspose, Matrix.conjTranspose_conjTranspose]
/-- Conjugate-transpose relation $F_{-2} = F_{+2}^\dagger$. -/
theorem opFm2_eq_conjTranspose : opFm2 = opFp2ᴴ := by exact opFp2_conjTranspose.symm

@[simp] theorem opE0_conjTranspose : opE0ᴴ = opE0 := by
  refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [opE0_def]
@[simp] theorem opF0_conjTranspose : opF0ᴴ = opF0 := by
  refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [opF0_def]

/-- Spin-$1$ single-site identity decomposition $(S^z)^2 = \frac{2}{3} I + \frac{1}{3} F_0$. -/
theorem spinSz_sq_eq : spinSz ^ 2 = ((2 : ℂ) / 3) • 1 + ((1 : ℂ) / 3) • opF0 := by
  refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [spinSz_def, opF0_def, sq, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul];
      norm_num)

/-- Dipolar raising-lowering identity $S^x \otimes S^x + S^y \otimes S^y =
E_{+1} \otimes E_{-1} + E_{-1} \otimes E_{+1}$ on any lattice bond `(i, j)`. -/
theorem bondOp_spinSx_add_spinSy {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    bondOp i j spinSx spinSx + bondOp i j spinSy spinSy =
      bondOp i j opEp1 opEm1 + bondOp i j opEm1 opEp1 := by
  have hs := csqrt2_sq; have hne := csqrt2_ne_zero
  have hc1 : ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    field_simp [hne]; exact hs.symm
  have hc2 : ((-Complex.I) / (Real.sqrt 2 : ℂ)) * ((-Complex.I) / (Real.sqrt 2 : ℂ)) = -1 / 2 := by
    field_simp [hne]; rw [Complex.I_sq, hs]; ring
  rw [spinSx_eq_ep1_add_em1, spinSy_eq_ep1_sub_em1]
  simp only [bondOp_def, Matrix.subsystemLift_smul, Matrix.subsystemLift_add,
    Matrix.subsystemLift_sub, smul_mul_smul_comm, hc1, hc2]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Eight-element index type for the traceless single-site dipolar ($E_m$) and quadrupolar ($F_m$)
spin-$1$ basis operators, ordered to match Tables I and II. -/
inductive Spin1Tag : Type
  | ep1 | e0 | em1 | fp2 | fp1 | f0 | fm1 | fm2
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `Spin1Tag` for fast finite case analysis and summation. -/
instance instFintypeSpin1Tag : Fintype Spin1Tag where
  elems := {.ep1, .e0, .em1, .fp2, .fp1, .f0, .fm1, .fm2}
  complete x := by cases x <;> decide

private lemma sum_spin1Tag {M : Type*} [AddCommMonoid M] (f : Spin1Tag → M) :
    ∑ a : Spin1Tag, f a =
      f .ep1 + f .e0 + f .em1 + f .fp2 + f .fp1 + f .f0 + f .fm1 + f .fm2 := by
  have huniv : (Finset.univ : Finset Spin1Tag) =
      {.ep1, .e0, .em1, .fp2, .fp1, .f0, .fm1, .fm2} := rfl
  rw [huniv]; simp [add_assoc]

/-- Hermitian-conjugate involution on `Spin1Tag`, sending $+m \leftrightarrow -m$. -/
@[expose] def Spin1Tag.adj : Spin1Tag → Spin1Tag
  | .ep1 => .em1 | .e0 => .e0 | .em1 => .ep1 | .fp2 => .fm2
  | .fp1 => .fm1 | .f0 => .f0 | .fm1 => .fp1 | .fm2 => .fp2

@[simp] theorem Spin1Tag.adj_ep1 : Spin1Tag.ep1.adj = .em1 := by rfl
@[simp] theorem Spin1Tag.adj_e0 : Spin1Tag.e0.adj = .e0 := by rfl
@[simp] theorem Spin1Tag.adj_em1 : Spin1Tag.em1.adj = .ep1 := by rfl
@[simp] theorem Spin1Tag.adj_fp2 : Spin1Tag.fp2.adj = .fm2 := by rfl
@[simp] theorem Spin1Tag.adj_fp1 : Spin1Tag.fp1.adj = .fm1 := by rfl
@[simp] theorem Spin1Tag.adj_f0 : Spin1Tag.f0.adj = .f0 := by rfl
@[simp] theorem Spin1Tag.adj_fm1 : Spin1Tag.fm1.adj = .fp1 := by rfl
@[simp] theorem Spin1Tag.adj_fm2 : Spin1Tag.fm2.adj = .fp2 := by rfl
@[simp] theorem Spin1Tag.adj_adj (a : Spin1Tag) : a.adj.adj = a := by cases a <;> rfl

/-- $U(1)$ magnetization weight $w(O) \in \{0, \pm 1, \pm 2\}$ of a traceless spin-$1$ basis tag. -/
@[expose] def Spin1Tag.weight : Spin1Tag → ℤ
  | .ep1 => 1 | .e0 => 0 | .em1 => -1 | .fp2 => 2
  | .fp1 => 1 | .f0 => 0 | .fm1 => -1 | .fm2 => -2

@[simp] theorem Spin1Tag.weight_ep1 : Spin1Tag.ep1.weight = 1 := by rfl
@[simp] theorem Spin1Tag.weight_e0 : Spin1Tag.e0.weight = 0 := by rfl
@[simp] theorem Spin1Tag.weight_em1 : Spin1Tag.em1.weight = -1 := by rfl
@[simp] theorem Spin1Tag.weight_fp2 : Spin1Tag.fp2.weight = 2 := by rfl
@[simp] theorem Spin1Tag.weight_fp1 : Spin1Tag.fp1.weight = 1 := by rfl
@[simp] theorem Spin1Tag.weight_f0 : Spin1Tag.f0.weight = 0 := by rfl
@[simp] theorem Spin1Tag.weight_fm1 : Spin1Tag.fm1.weight = -1 := by rfl
@[simp] theorem Spin1Tag.weight_fm2 : Spin1Tag.fm2.weight = -2 := by rfl
@[simp] theorem Spin1Tag.weight_adj (a : Spin1Tag) : a.adj.weight = -a.weight := by
  cases a <;> rfl

/-- $U(1)$ magnetization weight $w(O)$ extended to `Option Spin1Tag` with $w(I) = 0$. -/
@[expose] def optionWeight : Option Spin1Tag → ℤ | none => 0 | some a => a.weight
@[simp] theorem optionWeight_none : optionWeight none = 0 := by rfl
@[simp] theorem optionWeight_some (a : Spin1Tag) : optionWeight (some a) = a.weight := by rfl

/-- Interpretation of a traceless `Spin1Tag` as its `3 × 3` complex matrix in `Eq. (3)`. -/
def spin1TagMatrix : Spin1Tag → Matrix (Fin 3) (Fin 3) ℂ
  | .ep1 => opEp1 | .e0 => opE0 | .em1 => opEm1 | .fp2 => opFp2
  | .fp1 => opFp1 | .f0 => opF0 | .fm1 => opFm1 | .fm2 => opFm2

@[simp] theorem spin1TagMatrix_ep1 : spin1TagMatrix .ep1 = opEp1 := by rfl
@[simp] theorem spin1TagMatrix_e0 : spin1TagMatrix .e0 = opE0 := by rfl
@[simp] theorem spin1TagMatrix_em1 : spin1TagMatrix .em1 = opEm1 := by rfl
@[simp] theorem spin1TagMatrix_fp2 : spin1TagMatrix .fp2 = opFp2 := by rfl
@[simp] theorem spin1TagMatrix_fp1 : spin1TagMatrix .fp1 = opFp1 := by rfl
@[simp] theorem spin1TagMatrix_f0 : spin1TagMatrix .f0 = opF0 := by rfl
@[simp] theorem spin1TagMatrix_fm1 : spin1TagMatrix .fm1 = opFm1 := by rfl
@[simp] theorem spin1TagMatrix_fm2 : spin1TagMatrix .fm2 = opFm2 := by rfl
@[simp] theorem spin1TagMatrix_conjTranspose (a : Spin1Tag) :
    (spin1TagMatrix a)ᴴ = spin1TagMatrix a.adj := by cases a <;> simp

private def tagInt : Spin1Tag → Fin 3 → Fin 3 → ℤ
  | .ep1, 0, 1 => 1 | .ep1, 1, 2 => 1
  | .e0, 0, 0 => 1 | .e0, 2, 2 => -1
  | .em1, 1, 0 => 1 | .em1, 2, 1 => 1
  | .fp2, 0, 2 => 1
  | .fp1, 0, 1 => 1 | .fp1, 1, 2 => -1
  | .f0, 0, 0 => 1 | .f0, 1, 1 => -2 | .f0, 2, 2 => 1
  | .fm1, 1, 0 => 1 | .fm1, 2, 1 => -1
  | .fm2, 2, 0 => 1
  | _, _, _ => 0

private lemma spin1TagMatrix_apply_int (a : Spin1Tag) (i j : Fin 3) :
    spin1TagMatrix a i j = (tagInt a i j : ℂ) := by
  cases a <;> fin_cases i <;> fin_cases j <;>
    simp [spin1TagMatrix, tagInt, opEp1_def, opE0_def, opEm1_def, opFp2_def, opFp1_def,
      opF0_def, opFm1_def, opFm2_def]

@[simp] theorem spin1TagMatrix_trace (a : Spin1Tag) : (spin1TagMatrix a).trace = 0 := by
  have htr : ∀ a : Spin1Tag, ∑ i : Fin 3, tagInt a i i = 0 := by decide
  simp only [Matrix.trace, Matrix.diag, spin1TagMatrix_apply_int, ← Int.cast_sum, htr,
    Int.cast_zero]

/-- Closed-form coordinate functional mapping `M : Matrix (Fin 3) (Fin 3) ℂ` to its coefficients in
the $\{I, E_0, E_{\pm 1}, F_0, F_{\pm 1}, F_{\pm 2}\}$ basis. -/
noncomputable def spin1Coord (M : Matrix (Fin 3) (Fin 3) ℂ) : Option Spin1Tag → ℂ
  | none => (M 0 0 + M 1 1 + M 2 2) / 3
  | some .ep1 => (M 0 1 + M 1 2) / 2 | some .e0 => (M 0 0 - M 2 2) / 2
  | some .em1 => (M 1 0 + M 2 1) / 2 | some .fp2 => M 0 2
  | some .fp1 => (M 0 1 - M 1 2) / 2 | some .f0 => (M 0 0 - 2 * M 1 1 + M 2 2) / 6
  | some .fm1 => (M 1 0 - M 2 1) / 2 | some .fm2 => M 2 0

@[simp] theorem spin1Coord_none (M : Matrix (Fin 3) (Fin 3) ℂ) :
    spin1Coord M none = (M 0 0 + M 1 1 + M 2 2) / 3 := by rfl
@[simp] theorem spin1Coord_ep1 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    spin1Coord M (some .ep1) = (M 0 1 + M 1 2) / 2 := by rfl
@[simp] theorem spin1Coord_e0 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    spin1Coord M (some .e0) = (M 0 0 - M 2 2) / 2 := by rfl
@[simp] theorem spin1Coord_em1 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    spin1Coord M (some .em1) = (M 1 0 + M 2 1) / 2 := by rfl
@[simp] theorem spin1Coord_fp2 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    spin1Coord M (some .fp2) = M 0 2 := by rfl
@[simp] theorem spin1Coord_fp1 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    spin1Coord M (some .fp1) = (M 0 1 - M 1 2) / 2 := by rfl
@[simp] theorem spin1Coord_f0 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    spin1Coord M (some .f0) = (M 0 0 - 2 * M 1 1 + M 2 2) / 6 := by rfl
@[simp] theorem spin1Coord_fm1 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    spin1Coord M (some .fm1) = (M 1 0 - M 2 1) / 2 := by rfl
@[simp] theorem spin1Coord_fm2 (M : Matrix (Fin 3) (Fin 3) ℂ) :
    spin1Coord M (some .fm2) = M 2 0 := by rfl

private def spin1Elem : Option Spin1Tag → Matrix (Fin 3) (Fin 3) ℂ
  | none => 1 | some a => spin1TagMatrix a

private lemma spin1Coord_left_inv (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (∑ x : Option Spin1Tag, spin1Coord M x • spin1Elem x) = M := by
  rw [Fintype.sum_option, sum_spin1Tag]
  (refine fin3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [spin1Elem, spin1TagMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      opEp1_def, opE0_def, opEm1_def, opFp2_def, opFp1_def, opF0_def, opFm1_def, opFm2_def,
      Matrix.of_apply, spin1Coord, smul_eq_mul, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      one_ne_zero, zero_ne_one]) <;> ring

private lemma spin1Coord_right_inv (c : Option Spin1Tag → ℂ) :
    spin1Coord (∑ x : Option Spin1Tag, c x • spin1Elem x) = c := by
  funext y; rw [Fintype.sum_option, sum_spin1Tag]; rcases y with _ | a
  · simp only [spin1Elem, spin1TagMatrix, spin1Coord_none, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, opEp1_def, opE0_def, opEm1_def, opFp2_def, opFp1_def, opF0_def, opFm1_def,
      opFm2_def, Matrix.of_apply, smul_eq_mul, ↓reduceIte, Fin.isValue]; ring
  · (cases a <;>
      simp only [spin1Elem, spin1TagMatrix, spin1Coord, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, opEp1_def, opE0_def, opEm1_def, opFp2_def, opFp1_def, opF0_def, opFm1_def,
        opFm2_def, Matrix.of_apply, smul_eq_mul, ↓reduceIte, Fin.isValue, Fin.reduceEq,
        one_ne_zero, zero_ne_one]) <;> ring

/-- Nine-element single-site operator basis $\{I, E_0, E_{\pm 1}, F_0, F_{\pm 1}, F_{\pm 2}\}$ of
`Matrix (Fin 3) (Fin 3) ℂ` indexed by `Option Spin1Tag`. -/
noncomputable def spin1Basis : Module.Basis (Option Spin1Tag) ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := spin1Coord
      map_add' := fun M N ↦ by
        funext x; rcases x with _ | a
        · simp only [spin1Coord_none, Matrix.add_apply, Pi.add_apply]; ring
        · (cases a <;> simp only [spin1Coord, Matrix.add_apply, Pi.add_apply]) <;> ring
      map_smul' := fun r M ↦ by
        funext x; rcases x with _ | a
        · simp only [spin1Coord_none, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,
            smul_eq_mul]; ring
        · (cases a <;> simp only [spin1Coord, Matrix.smul_apply, Pi.smul_apply,
            RingHom.id_apply, smul_eq_mul]) <;> ring
      invFun := fun c ↦ ∑ x : Option Spin1Tag, c x • spin1Elem x
      left_inv := spin1Coord_left_inv
      right_inv := spin1Coord_right_inv }

@[simp] theorem spin1Basis_none : spin1Basis none = 1 := by
  rw [spin1Basis, Module.Basis.coe_ofEquivFun]; dsimp only [LinearEquiv.coe_symm_mk]
  rw [Finset.sum_eq_single none]
  · simp [spin1Elem]
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

@[simp] theorem spin1Basis_some (a : Spin1Tag) : spin1Basis (some a) = spin1TagMatrix a := by
  rw [spin1Basis, Module.Basis.coe_ofEquivFun]; dsimp only [LinearEquiv.coe_symm_mk]
  rw [Finset.sum_eq_single (some a)]
  · simp [spin1Elem]
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

theorem spin1Basis_trace_some (a : Spin1Tag) : (spin1Basis (some a)).trace = 0 := by simp

@[simp] theorem spin1Basis_repr_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (x : Option Spin1Tag) :
    spin1Basis.repr M x = spin1Coord M x := by
  rw [spin1Basis, Module.Basis.ofEquivFun_repr_apply]; rfl

end Spin1Basis

section WeightAndTables

/-- Single-site weight commutation law $[E_0, A] = w(A) A$ on traceless spin-$1$ basis tags. -/
@[simp] theorem commutator_opE0_spin1TagMatrix (a : Spin1Tag) :
    ⁅opE0, spin1TagMatrix a⁆ = (a.weight : ℂ) • spin1TagMatrix a := by
  have hint : ∀ (a : Spin1Tag) (i j : Fin 3),
      (∑ k : Fin 3, tagInt .e0 i k * tagInt a k j) -
        (∑ k : Fin 3, tagInt a i k * tagInt .e0 k j) = a.weight * tagInt a i j := by decide
  ext i j
  rw [ ← spin1TagMatrix_e0, Ring.lie_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.mul_apply]
  simp only [spin1TagMatrix_apply_int, smul_eq_mul]
  exact_mod_cast hint a i j

/-- Single-site weight commutation law $[E_0, O] = w(O) O$ across `spin1Basis` (`Eq. (4)`). -/
@[simp] theorem commutator_opE0_spin1Basis (x : Option Spin1Tag) :
    ⁅opE0, spin1Basis x⁆ = (optionWeight x : ℂ) • spin1Basis x := by
  rcases x with _ | a
  · simp [Ring.lie_def]
  · simp

/-- Integer-valued Table I structure map assigning `(c, d)` to `(a, b)` such that
`⁅spin1TagMatrix a, spin1TagMatrix b⁆ = (c : ℂ) • spin1TagMatrix d` (using `(0, .e0)` when zero). -/
@[expose] def spin1CommInt : Spin1Tag → Spin1Tag → ℤ × Spin1Tag
  | .ep1, .e0 => (-1, .ep1) | .ep1, .em1 => (1, .e0) | .ep1, .fp1 => (-2, .fp2)
  | .ep1, .f0 => (-3, .fp1) | .ep1, .fm1 => (1, .f0) | .ep1, .fm2 => (1, .fm1)
  | .e0, .ep1 => (1, .ep1) | .e0, .em1 => (-1, .em1) | .e0, .fp2 => (2, .fp2)
  | .e0, .fp1 => (1, .fp1) | .e0, .fm1 => (-1, .fm1) | .e0, .fm2 => (-2, .fm2)
  | .em1, .ep1 => (-1, .e0) | .em1, .e0 => (1, .em1) | .em1, .fp2 => (-1, .fp1)
  | .em1, .fp1 => (-1, .f0) | .em1, .f0 => (3, .fm1) | .em1, .fm1 => (2, .fm2)
  | .fp2, .e0 => (-2, .fp2) | .fp2, .em1 => (1, .fp1) | .fp2, .fm1 => (-1, .ep1)
  | .fp2, .fm2 => (1, .e0)
  | .fp1, .ep1 => (2, .fp2) | .fp1, .e0 => (-1, .fp1) | .fp1, .em1 => (1, .f0)
  | .fp1, .f0 => (-3, .ep1) | .fp1, .fm1 => (1, .e0) | .fp1, .fm2 => (-1, .em1)
  | .f0, .ep1 => (3, .fp1) | .f0, .em1 => (-3, .fm1) | .f0, .fp1 => (3, .ep1)
  | .f0, .fm1 => (-3, .em1)
  | .fm1, .ep1 => (-1, .f0) | .fm1, .e0 => (1, .fm1) | .fm1, .em1 => (-2, .fm2)
  | .fm1, .fp2 => (1, .ep1) | .fm1, .fp1 => (-1, .e0) | .fm1, .f0 => (3, .em1)
  | .fm2, .ep1 => (-1, .fm1) | .fm2, .e0 => (2, .fm2) | .fm2, .fp2 => (-1, .e0)
  | .fm2, .fp1 => (1, .em1)
  | _, _ => (0, .e0)

/-- Table I structure map assigning to `(a, b)` a scalar-and-tag pair `(c, d)` such that
`⁅spin1TagMatrix a, spin1TagMatrix b⁆ = c • spin1TagMatrix d` (using `(0, .e0)` when zero). -/
@[expose] def spin1Comm : Spin1Tag → Spin1Tag → ℂ × Spin1Tag
  | .ep1, .e0 => (-1, .ep1) | .ep1, .em1 => (1, .e0) | .ep1, .fp1 => (-2, .fp2)
  | .ep1, .f0 => (-3, .fp1) | .ep1, .fm1 => (1, .f0) | .ep1, .fm2 => (1, .fm1)
  | .e0, .ep1 => (1, .ep1) | .e0, .em1 => (-1, .em1) | .e0, .fp2 => (2, .fp2)
  | .e0, .fp1 => (1, .fp1) | .e0, .fm1 => (-1, .fm1) | .e0, .fm2 => (-2, .fm2)
  | .em1, .ep1 => (-1, .e0) | .em1, .e0 => (1, .em1) | .em1, .fp2 => (-1, .fp1)
  | .em1, .fp1 => (-1, .f0) | .em1, .f0 => (3, .fm1) | .em1, .fm1 => (2, .fm2)
  | .fp2, .e0 => (-2, .fp2) | .fp2, .em1 => (1, .fp1) | .fp2, .fm1 => (-1, .ep1)
  | .fp2, .fm2 => (1, .e0)
  | .fp1, .ep1 => (2, .fp2) | .fp1, .e0 => (-1, .fp1) | .fp1, .em1 => (1, .f0)
  | .fp1, .f0 => (-3, .ep1) | .fp1, .fm1 => (1, .e0) | .fp1, .fm2 => (-1, .em1)
  | .f0, .ep1 => (3, .fp1) | .f0, .em1 => (-3, .fm1) | .f0, .fp1 => (3, .ep1)
  | .f0, .fm1 => (-3, .em1)
  | .fm1, .ep1 => (-1, .f0) | .fm1, .e0 => (1, .fm1) | .fm1, .em1 => (-2, .fm2)
  | .fm1, .fp2 => (1, .ep1) | .fm1, .fp1 => (-1, .e0) | .fm1, .f0 => (3, .em1)
  | .fm2, .ep1 => (-1, .fm1) | .fm2, .e0 => (2, .fm2) | .fm2, .fp2 => (-1, .e0)
  | .fm2, .fp1 => (1, .em1)
  | _, _ => (0, .e0)

/-- Characterization of `spin1Comm` in terms of the integer table `spin1CommInt`. -/
theorem spin1Comm_eq_int (a b : Spin1Tag) :
    spin1Comm a b = (((spin1CommInt a b).1 : ℂ), (spin1CommInt a b).2) := by
  cases a <;> cases b <;> simp [spin1Comm, spin1CommInt]

/-- Verification of every entry of Table I: every commutator $[a, b]$ of
traceless spin-$1$ basis elements equals `(spin1Comm a b).1 • spin1TagMatrix (spin1Comm a b).2`. -/
theorem commutator_spin1TagMatrix (a b : Spin1Tag) :
    ⁅spin1TagMatrix a, spin1TagMatrix b⁆ =
      (spin1Comm a b).1 • spin1TagMatrix (spin1Comm a b).2 := by
  have hint : ∀ b : Spin1Tag, ∀ i j : Fin 3,
      (∑ k : Fin 3, tagInt a i k * tagInt b k j) -
        (∑ k : Fin 3, tagInt b i k * tagInt a k j) =
          (spin1CommInt a b).1 * tagInt (spin1CommInt a b).2 i j := by
    cases a <;> decide
  ext i j
  rw [spin1Comm_eq_int, Ring.lie_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.mul_apply]
  simp only [spin1TagMatrix_apply_int, smul_eq_mul]
  exact_mod_cast hint b i j

/-- Table II anticommutator formula $\{a, b\} = ab + ba$ in the spin-$1$ basis. -/
noncomputable def spin1Anticomm : Spin1Tag → Spin1Tag → Matrix (Fin 3) (Fin 3) ℂ
  | .ep1, .ep1 => (2 : ℂ) • opFp2 | .ep1, .e0 => opFp1
  | .ep1, .em1 => ((4 : ℂ) / 3) • 1 - ((1 : ℂ) / 3) • opF0
  | .ep1, .f0 => -opEp1 | .ep1, .fm1 => opE0 | .ep1, .fm2 => opEm1
  | .e0, .ep1 => opFp1 | .e0, .e0 => ((4 : ℂ) / 3) • 1 + ((2 : ℂ) / 3) • opF0
  | .e0, .em1 => opFm1 | .e0, .fp1 => opEp1 | .e0, .f0 => (2 : ℂ) • opE0 | .e0, .fm1 => opEm1
  | .em1, .ep1 => ((4 : ℂ) / 3) • 1 - ((1 : ℂ) / 3) • opF0
  | .em1, .e0 => opFm1 | .em1, .em1 => (2 : ℂ) • opFm2
  | .em1, .fp2 => opEp1 | .em1, .fp1 => opE0 | .em1, .f0 => -opEm1
  | .fp2, .em1 => opEp1 | .fp2, .f0 => (2 : ℂ) • opFp2 | .fp2, .fm1 => -opFp1
  | .fp2, .fm2 => ((2 : ℂ) / 3) • 1 + ((1 : ℂ) / 3) • opF0
  | .fp1, .e0 => opEp1 | .fp1, .em1 => opE0 | .fp1, .fp1 => (-2 : ℂ) • opFp2
  | .fp1, .f0 => -opFp1 | .fp1, .fm1 => ((4 : ℂ) / 3) • 1 - ((1 : ℂ) / 3) • opF0
  | .fp1, .fm2 => -opFm1
  | .f0, .ep1 => -opEp1 | .f0, .e0 => (2 : ℂ) • opE0 | .f0, .em1 => -opEm1
  | .f0, .fp2 => (2 : ℂ) • opFp2 | .f0, .fp1 => -opFp1
  | .f0, .f0 => (4 : ℂ) • 1 - (2 : ℂ) • opF0
  | .f0, .fm1 => -opFm1 | .f0, .fm2 => (2 : ℂ) • opFm2
  | .fm1, .ep1 => opE0 | .fm1, .e0 => opEm1 | .fm1, .fp2 => -opFp1
  | .fm1, .fp1 => ((4 : ℂ) / 3) • 1 - ((1 : ℂ) / 3) • opF0
  | .fm1, .f0 => -opFm1 | .fm1, .fm1 => (-2 : ℂ) • opFm2
  | .fm2, .ep1 => opEm1 | .fm2, .fp2 => ((2 : ℂ) / 3) • 1 + ((1 : ℂ) / 3) • opF0
  | .fm2, .fp1 => -opFm1 | .fm2, .f0 => (2 : ℂ) • opFm2
  | _, _ => 0

private def spin1Anticomm3 : Spin1Tag → Spin1Tag → Fin 3 → Fin 3 → ℤ
  | .ep1, .ep1, i, j => 6 * tagInt .fp2 i j
  | .ep1, .e0, i, j => 3 * tagInt .fp1 i j
  | .ep1, .em1, i, j => (if i = j then 4 else 0) - tagInt .f0 i j
  | .ep1, .f0, i, j => -3 * tagInt .ep1 i j
  | .ep1, .fm1, i, j => 3 * tagInt .e0 i j
  | .ep1, .fm2, i, j => 3 * tagInt .em1 i j
  | .e0, .ep1, i, j => 3 * tagInt .fp1 i j
  | .e0, .e0, i, j => (if i = j then 4 else 0) + 2 * tagInt .f0 i j
  | .e0, .em1, i, j => 3 * tagInt .fm1 i j
  | .e0, .fp1, i, j => 3 * tagInt .ep1 i j
  | .e0, .f0, i, j => 6 * tagInt .e0 i j
  | .e0, .fm1, i, j => 3 * tagInt .em1 i j
  | .em1, .ep1, i, j => (if i = j then 4 else 0) - tagInt .f0 i j
  | .em1, .e0, i, j => 3 * tagInt .fm1 i j
  | .em1, .em1, i, j => 6 * tagInt .fm2 i j
  | .em1, .fp2, i, j => 3 * tagInt .ep1 i j
  | .em1, .fp1, i, j => 3 * tagInt .e0 i j
  | .em1, .f0, i, j => -3 * tagInt .em1 i j
  | .fp2, .em1, i, j => 3 * tagInt .ep1 i j
  | .fp2, .f0, i, j => 6 * tagInt .fp2 i j
  | .fp2, .fm1, i, j => -3 * tagInt .fp1 i j
  | .fp2, .fm2, i, j => (if i = j then 2 else 0) + tagInt .f0 i j
  | .fp1, .e0, i, j => 3 * tagInt .ep1 i j
  | .fp1, .em1, i, j => 3 * tagInt .e0 i j
  | .fp1, .fp1, i, j => -6 * tagInt .fp2 i j
  | .fp1, .f0, i, j => -3 * tagInt .fp1 i j
  | .fp1, .fm1, i, j => (if i = j then 4 else 0) - tagInt .f0 i j
  | .fp1, .fm2, i, j => -3 * tagInt .fm1 i j
  | .f0, .ep1, i, j => -3 * tagInt .ep1 i j
  | .f0, .e0, i, j => 6 * tagInt .e0 i j
  | .f0, .em1, i, j => -3 * tagInt .em1 i j
  | .f0, .fp2, i, j => 6 * tagInt .fp2 i j
  | .f0, .fp1, i, j => -3 * tagInt .fp1 i j
  | .f0, .f0, i, j => (if i = j then 12 else 0) - 6 * tagInt .f0 i j
  | .f0, .fm1, i, j => -3 * tagInt .fm1 i j
  | .f0, .fm2, i, j => 6 * tagInt .fm2 i j
  | .fm1, .ep1, i, j => 3 * tagInt .e0 i j
  | .fm1, .e0, i, j => 3 * tagInt .em1 i j
  | .fm1, .fp2, i, j => -3 * tagInt .fp1 i j
  | .fm1, .fp1, i, j => (if i = j then 4 else 0) - tagInt .f0 i j
  | .fm1, .f0, i, j => -3 * tagInt .fm1 i j
  | .fm1, .fm1, i, j => -6 * tagInt .fm2 i j
  | .fm2, .ep1, i, j => 3 * tagInt .em1 i j
  | .fm2, .fp2, i, j => (if i = j then 2 else 0) + tagInt .f0 i j
  | .fm2, .fp1, i, j => -3 * tagInt .fm1 i j
  | .fm2, .f0, i, j => 6 * tagInt .fm2 i j
  | _, _, _, _ => 0

private lemma spin1Anticomm_entry (a b : Spin1Tag) (i j : Fin 3) :
    3 * spin1Anticomm a b i j = (spin1Anticomm3 a b i j : ℂ) := by
  have h1 : ∀ t : Spin1Tag, (spin1TagMatrix t i j : ℂ) = (tagInt t i j : ℂ) :=
    fun t ↦ spin1TagMatrix_apply_int t i j
  have h43 :
      3 * ((((4 : ℂ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          ((1 : ℂ) / 3) • opF0) i j) =
        (((if i = j then 4 else 0) - tagInt .f0 i j : ℤ) : ℂ) := by
    have hf0 := h1 .f0
    simp only [spin1TagMatrix_f0] at hf0
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hf0, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have h423 :
      3 * ((((4 : ℂ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
          ((2 : ℂ) / 3) • opF0) i j) =
        (((if i = j then 4 else 0) + 2 * tagInt .f0 i j : ℤ) : ℂ) := by
    have hf0 := h1 .f0
    simp only [spin1TagMatrix_f0] at hf0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hf0, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have h213 :
      3 * ((((2 : ℂ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
          ((1 : ℂ) / 3) • opF0) i j) =
        (((if i = j then 2 else 0) + tagInt .f0 i j : ℤ) : ℂ) := by
    have hf0 := h1 .f0
    simp only [spin1TagMatrix_f0] at hf0
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hf0, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hf00 :
      3 * (((4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (2 : ℂ) • opF0) i j) =
        (((if i = j then 12 else 0) - 6 * tagInt .f0 i j : ℤ) : ℂ) := by
    have hf0 := h1 .f0
    simp only [spin1TagMatrix_f0] at hf0
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hf0, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  cases a <;> cases b <;>
    simp only [spin1Anticomm, spin1Anticomm3,
      ← spin1TagMatrix_ep1, ← spin1TagMatrix_e0, ← spin1TagMatrix_em1,
      ← spin1TagMatrix_fp2, ← spin1TagMatrix_fp1, ← spin1TagMatrix_fm1, ← spin1TagMatrix_fm2]
  all_goals
    first
    | exact h43
    | exact h423
    | exact h213
    | exact hf00
    | (simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul, mul_zero,
        mul_neg, ← mul_assoc, h1]; push_cast; ring)

/-- Verification of every entry of Table II: every anticommutator
$\{a, b\} = ab + ba$ of traceless spin-$1$ basis elements equals `spin1Anticomm a b`. -/
theorem anticommutator_spin1TagMatrix (a b : Spin1Tag) :
    spin1TagMatrix a * spin1TagMatrix b + spin1TagMatrix b * spin1TagMatrix a =
      spin1Anticomm a b := by
  have hint : ∀ (a : Spin1Tag) (i j : Fin 3),
      3 * ((∑ k : Fin 3, tagInt a i k * tagInt b k j) +
        (∑ k : Fin 3, tagInt b i k * tagInt a k j)) = spin1Anticomm3 a b i j := by
    cases b <;> decide
  ext i j
  apply mul_left_cancel₀ (three_ne_zero' ℂ)
  rw [spin1Anticomm_entry, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [spin1TagMatrix_apply_int]
  exact_mod_cast hint a i j

end WeightAndTables

section U1ChainAndPatterns

/-- Coupling constants $(e_0, e_{\pm 1}, f_0, f_{\pm 1}, f_{\pm 2}, h)$ of the Hermitian
$U(1)$-symmetric nearest-neighbor spin-$1$ Hamiltonian `Eq. (5)`. -/
@[ext]
structure U1Couplings where
  /-- Real dipolar longitudinal coupling $e_0 \in \mathbb{R}$. -/
  e0 : ℝ
  /-- Complex dipolar transverse coupling $e_{+1} \in \mathbb{C}$. -/
  ep1 : ℂ
  /-- Real quadrupolar diagonal coupling $f_0 \in \mathbb{R}$. -/
  f0 : ℝ
  /-- Complex quadrupolar weight-$1$ coupling $f_{+1} \in \mathbb{C}$. -/
  fp1 : ℂ
  /-- Complex quadrupolar weight-$2$ coupling $f_{+2} \in \mathbb{C}$. -/
  fp2 : ℂ
  /-- Real single-ion anisotropy $h \in \mathbb{R}$. -/
  h : ℝ

/-- Derived dipolar lowering coupling $e_{-1} := e_{+1}^*$. -/
def U1Couplings.em1 (J : U1Couplings) : ℂ := star J.ep1
/-- Derived quadrupolar weight-$-1$ coupling $f_{-1} := f_{+1}^*$. -/
def U1Couplings.fm1 (J : U1Couplings) : ℂ := star J.fp1
/-- Derived quadrupolar weight-$-2$ coupling $f_{-2} := f_{+2}^*$. -/
def U1Couplings.fm2 (J : U1Couplings) : ℂ := star J.fp2

@[simp] theorem U1Couplings.em1_def (J : U1Couplings) : J.em1 = star J.ep1 := by rfl
@[simp] theorem U1Couplings.fm1_def (J : U1Couplings) : J.fm1 = star J.fp1 := by rfl
@[simp] theorem U1Couplings.fm2_def (J : U1Couplings) : J.fm2 = star J.fp2 := by rfl

/-- Two-site coupling $c(A) \in \mathbb{C}$ multiplying $A_i A_{i+1}^\dagger$ in $H^{(2)}_i$. -/
def U1Couplings.coeff (J : U1Couplings) : Spin1Tag → ℂ
  | .ep1 => J.ep1 | .e0 => J.e0 | .em1 => J.em1 | .fp2 => J.fp2
  | .fp1 => J.fp1 | .f0 => J.f0 | .fm1 => J.fm1 | .fm2 => J.fm2

@[simp] theorem U1Couplings.coeff_ep1 (J : U1Couplings) : J.coeff .ep1 = J.ep1 := by rfl
@[simp] theorem U1Couplings.coeff_e0 (J : U1Couplings) : J.coeff .e0 = J.e0 := by rfl
@[simp] theorem U1Couplings.coeff_em1 (J : U1Couplings) : J.coeff .em1 = star J.ep1 := by rfl
@[simp] theorem U1Couplings.coeff_fp2 (J : U1Couplings) : J.coeff .fp2 = J.fp2 := by rfl
@[simp] theorem U1Couplings.coeff_fp1 (J : U1Couplings) : J.coeff .fp1 = J.fp1 := by rfl
@[simp] theorem U1Couplings.coeff_f0 (J : U1Couplings) : J.coeff .f0 = J.f0 := by rfl
@[simp] theorem U1Couplings.coeff_fm1 (J : U1Couplings) : J.coeff .fm1 = star J.fp1 := by rfl
@[simp] theorem U1Couplings.coeff_fm2 (J : U1Couplings) : J.coeff .fm2 = star J.fp2 := by rfl
@[simp] theorem U1Couplings.coeff_adj (J : U1Couplings) (a : Spin1Tag) :
    J.coeff a.adj = star (J.coeff a) := by cases a <;> simp

/-- Nearest-neighbor two-site interaction $H^{(2)}_i = \sum_a c_a A_i A_{i+1}^\dagger$
(`Eq. (6)`). -/
def u1H2 (N : ℕ) [NeZero N] (J : U1Couplings) (i : ZMod N) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  ∑ a : Spin1Tag, J.coeff a • bondOp i (i + 1) (spin1TagMatrix a) (spin1TagMatrix a.adj)

theorem u1H2_def (N : ℕ) [NeZero N] (J : U1Couplings) (i : ZMod N) :
    u1H2 N J i =
      ∑ a : Spin1Tag, J.coeff a • bondOp i (i + 1) (spin1TagMatrix a) (spin1TagMatrix a.adj) := by
  rfl

/-- Single-site anisotropy term $H^{(1)}_i = h F_{0, i}$ (`Eq. (6)`). -/
def u1H1 (N : ℕ) [NeZero N] (J : U1Couplings) (i : ZMod N) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ := (J.h : ℂ) • Matrix.subsystemLift i opF0

theorem u1H1_def (N : ℕ) [NeZero N] (J : U1Couplings) (i : ZMod N) :
    u1H1 N J i = (J.h : ℂ) • Matrix.subsystemLift i opF0 := by rfl

/-- Full periodic $U(1)$-symmetric spin-$1$ Hamiltonian $H = \sum_{i=1}^N (H^{(2)}_i + H^{(1)}_i)$
on `ZMod N` (`Eqs. (5)--(6)`). -/
def u1Hamiltonian (N : ℕ) [NeZero N] (J : U1Couplings) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ := ∑ i : ZMod N, (u1H2 N J i + u1H1 N J i)

theorem u1Hamiltonian_def (N : ℕ) [NeZero N] (J : U1Couplings) :
    u1Hamiltonian N J = ∑ i : ZMod N, (u1H2 N J i + u1H1 N J i) := by rfl

/-- Total magnetization $S^z = \sum_{i=1}^N E_{0, i}$ generating the $U(1)$ symmetry. -/
def totalSz (N : ℕ) [NeZero N] : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  ∑ i : ZMod N, Matrix.subsystemLift i opE0

theorem totalSz_def (N : ℕ) [NeZero N] :
    totalSz N = ∑ i : ZMod N, Matrix.subsystemLift i opE0 := by rfl

private lemma site_ne_add_one {N : ℕ} (hN : 2 ≤ N) (i : ZMod N) : i ≠ i + 1 := by
  intro h
  have h1 : (1 : ZMod N) = 0 := by linear_combination -h
  have hdvd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h1)
  have hle := Nat.le_of_dvd Nat.one_pos hdvd
  omega

/-- Hermiticity of each nearest-neighbor interaction term $H^{(2)}_i$ when $N \ge 2$. -/
theorem u1H2_conjTranspose {N : ℕ} [NeZero N] (hN : 2 ≤ N) (J : U1Couplings) (i : ZMod N) :
    (u1H2 N J i)ᴴ = u1H2 N J i := by
  have hij := site_ne_add_one hN i
  rw [u1H2_def, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, bondOp_conjTranspose hij, spin1TagMatrix_conjTranspose,
    Spin1Tag.adj_adj, ← U1Couplings.coeff_adj]
  exact Fintype.sum_equiv
    { toFun := Spin1Tag.adj, invFun := Spin1Tag.adj,
      left_inv := Spin1Tag.adj_adj, right_inv := Spin1Tag.adj_adj } _ _ fun a ↦ by simp

@[simp] theorem u1H1_conjTranspose (N : ℕ) [NeZero N] (J : U1Couplings) (i : ZMod N) :
    (u1H1 N J i)ᴴ = u1H1 N J i := by
  simp [u1H1_def, ← Matrix.subsystemLift_conjTranspose]

/-- Hermiticity of the full $U(1)$-symmetric Hamiltonian $H$ when $N \ge 2$. -/
theorem u1Hamiltonian_conjTranspose {N : ℕ} [NeZero N] (hN : 2 ≤ N) (J : U1Couplings) :
    (u1Hamiltonian N J)ᴴ = u1Hamiltonian N J := by
  rw [u1Hamiltonian_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_add, u1H2_conjTranspose hN, u1H1_conjTranspose]

@[simp] theorem totalSz_conjTranspose (N : ℕ) [NeZero N] : (totalSz N)ᴴ = totalSz N := by
  simp [totalSz_def, Matrix.conjTranspose_sum, ← Matrix.subsystemLift_conjTranspose]

private lemma lie_M_sum {ι α : Type*} [Fintype ι] [Fintype α]
    (X : Matrix α α ℂ) (f : ι → Matrix α α ℂ) : ⁅X, ∑ i, f i⁆ = ∑ i, ⁅X, f i⁆ := by
  simp [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

private lemma sum_M_lie {ι α : Type*} [Fintype ι] [Fintype α]
    (f : ι → Matrix α α ℂ) (X : Matrix α α ℂ) : ⁅∑ i, f i, X⁆ = ∑ i, ⁅f i, X⁆ := by
  simp [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

private lemma lie_M_smul {α : Type*} [Fintype α]
    (X : Matrix α α ℂ) (c : ℂ) (Y : Matrix α α ℂ) : ⁅X, c • Y⁆ = c • ⁅X, Y⁆ := by
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma lie_M_mul {α : Type*} [Fintype α]
    (X Y Z : Matrix α α ℂ) : ⁅X, Y * Z⁆ = ⁅X, Y⁆ * Z + Y * ⁅X, Z⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

/-- Commutator of total magnetization $S^z$ with a single-site basis operator $A_i$. -/
@[simp] theorem commutator_totalSz_subsystemLift (N : ℕ) [NeZero N] (i : ZMod N) (a : Spin1Tag) :
    ⁅totalSz N, Matrix.subsystemLift (α := fun _ ↦ Fin 3) i (spin1TagMatrix a)⁆ =
      (a.weight : ℂ) • Matrix.subsystemLift (α := fun _ ↦ Fin 3) i (spin1TagMatrix a) := by
  rw [totalSz_def, sum_M_lie, Finset.sum_eq_single i]
  · rw [subsystemLift_commutator (α := fun _ ↦ Fin 3), commutator_opE0_spin1TagMatrix,
      Matrix.subsystemLift_smul]
  · intro j _ hji
    exact commutator_subsystemLift_of_ne (α := fun _ ↦ Fin 3) hji _ _
  · simp

/-- Commutator of total magnetization $S^z$ with a two-site basis operator $A_i B_j$. -/
@[simp] theorem commutator_totalSz_bondOp (N : ℕ) [NeZero N] (i j : ZMod N) (a b : Spin1Tag) :
    ⁅totalSz N, bondOp i j (spin1TagMatrix a) (spin1TagMatrix b)⁆ =
      ((a.weight + b.weight : ℤ) : ℂ) • bondOp i j (spin1TagMatrix a) (spin1TagMatrix b) := by
  rw [bondOp_def, lie_M_mul, commutator_totalSz_subsystemLift, commutator_totalSz_subsystemLift,
    smul_mul_assoc, mul_smul_comm, ← add_smul]
  push_cast; rfl

@[simp] theorem commutator_totalSz_u1H2 (N : ℕ) [NeZero N] (J : U1Couplings) (i : ZMod N) :
    ⁅totalSz N, u1H2 N J i⁆ = 0 := by
  rw [u1H2_def, lie_M_sum]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [lie_M_smul, commutator_totalSz_bondOp]; simp

@[simp] theorem commutator_totalSz_u1H1 (N : ℕ) [NeZero N] (J : U1Couplings) (i : ZMod N) :
    ⁅totalSz N, u1H1 N J i⁆ = 0 := by
  rw [u1H1_def, lie_M_smul]
  simpa using congr_arg ((J.h : ℂ) • ·) (commutator_totalSz_subsystemLift N i .f0)

/-- Global $U(1)$ magnetization conservation $[S^z, H] = 0$. -/
@[simp] theorem commutator_totalSz_u1Hamiltonian (N : ℕ) [NeZero N] (J : U1Couplings) :
    ⁅totalSz N, u1Hamiltonian N J⁆ = 0 := by
  rw [u1Hamiltonian_def, lie_M_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Ring.lie_def, mul_add, add_mul, add_sub_add_comm, ← Ring.lie_def, ← Ring.lie_def,
    commutator_totalSz_u1H2, commutator_totalSz_u1H1, add_zero]

@[simp] theorem translateOp_u1H2 (N : ℕ) [NeZero N] (J : U1Couplings) (r i : ZMod N) :
    translateOp r (u1H2 N J i) = u1H2 N J (i + r) := by
  rw [u1H2_def, u1H2_def, ← translateAlgEquiv_apply N, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, translateAlgEquiv_apply N, translateOp_bondOp]; ring_nf

@[simp] theorem translateOp_u1H1 (N : ℕ) [NeZero N] (J : U1Couplings) (r i : ZMod N) :
    translateOp r (u1H1 N J i) = u1H1 N J (i + r) := by
  rw [u1H1_def, u1H1_def, ← translateAlgEquiv_apply N, map_smul, translateAlgEquiv_apply N,
    translateOp_subsystemLift]

@[simp] theorem translateOp_u1Hamiltonian (N : ℕ) [NeZero N] (J : U1Couplings) (r : ZMod N) :
    translateOp r (u1Hamiltonian N J) = u1Hamiltonian N J := by
  rw [u1Hamiltonian_def, ← translateAlgEquiv_apply N, map_sum]
  simp_rw [map_add, translateAlgEquiv_apply N, translateOp_u1H2, translateOp_u1H1]
  exact Fintype.sum_equiv (Equiv.addRight r) _ _ fun _ ↦ rfl

@[simp] theorem translateOp_totalSz (N : ℕ) [NeZero N] (r : ZMod N) :
    translateOp r (totalSz N) = totalSz N := by
  rw [totalSz_def, ← translateAlgEquiv_apply N, map_sum]
  simp only [translateAlgEquiv_apply N, translateOp_subsystemLift]
  exact Fintype.sum_equiv (Equiv.addRight r) _ _ fun _ ↦ rfl

/-- The six vanishing patterns (i)--(vi) of quadrupolar couplings $(f_0, f_{\pm 1}, f_{\pm 2})$
studied in Section II (`lines 250--257`). -/
inductive VanishingPattern : Type
  | p1 | p2 | p3 | p4 | p5 | p6
  deriving DecidableEq, Repr

/-- Predicate specifying that `J : U1Couplings` belongs to pattern `p` among (i)--(vi). -/
def VanishingPattern.Holds : VanishingPattern → U1Couplings → Prop
  | .p1, J => J.fp1 = 0 ∧ J.fp2 = 0 ∧ J.f0 ≠ 0 | .p2, J => J.fp1 = 0 ∧ J.f0 ≠ 0 ∧ J.fp2 ≠ 0
  | .p3, J => J.f0 = 0 ∧ J.fp1 ≠ 0 ∧ J.fp2 ≠ 0 | .p4, J => J.fp2 = 0 ∧ J.f0 ≠ 0 ∧ J.fp1 ≠ 0
  | .p5, J => J.fp1 = 0 ∧ J.f0 = 0 ∧ J.fp2 ≠ 0 | .p6, J => J.fp2 = 0 ∧ J.f0 = 0 ∧ J.fp1 ≠ 0

@[simp] theorem VanishingPattern.holds_p1 (J : U1Couplings) :
    VanishingPattern.p1.Holds J ↔ J.fp1 = 0 ∧ J.fp2 = 0 ∧ J.f0 ≠ 0 := by rfl
@[simp] theorem VanishingPattern.holds_p2 (J : U1Couplings) :
    VanishingPattern.p2.Holds J ↔ J.fp1 = 0 ∧ J.f0 ≠ 0 ∧ J.fp2 ≠ 0 := by rfl
@[simp] theorem VanishingPattern.holds_p3 (J : U1Couplings) :
    VanishingPattern.p3.Holds J ↔ J.f0 = 0 ∧ J.fp1 ≠ 0 ∧ J.fp2 ≠ 0 := by rfl
@[simp] theorem VanishingPattern.holds_p4 (J : U1Couplings) :
    VanishingPattern.p4.Holds J ↔ J.fp2 = 0 ∧ J.f0 ≠ 0 ∧ J.fp1 ≠ 0 := by rfl
@[simp] theorem VanishingPattern.holds_p5 (J : U1Couplings) :
    VanishingPattern.p5.Holds J ↔ J.fp1 = 0 ∧ J.f0 = 0 ∧ J.fp2 ≠ 0 := by rfl
@[simp] theorem VanishingPattern.holds_p6 (J : U1Couplings) :
    VanishingPattern.p6.Holds J ↔ J.fp2 = 0 ∧ J.f0 = 0 ∧ J.fp1 ≠ 0 := by rfl

/-- Patterns (i)--(vi) exhaustively partition the regime where at least one of $(f_0, f_{+1},
f_{+2})$ vanishes without all three vanishing simultaneously. -/
theorem exists_vanishingPattern_holds_iff (J : U1Couplings) :
    (∃ p : VanishingPattern, p.Holds J) ↔
      (J.f0 = 0 ∨ J.fp1 = 0 ∨ J.fp2 = 0) ∧ ¬ (J.f0 = 0 ∧ J.fp1 = 0 ∧ J.fp2 = 0) := by
  constructor
  · rintro ⟨p, hp⟩; cases p <;> simp only [VanishingPattern.Holds] at hp <;> tauto
  · rintro ⟨hvan, hnotall⟩
    by_cases hf0 : J.f0 = 0 <;> by_cases hfp1 : J.fp1 = 0 <;> by_cases hfp2 : J.fp2 = 0
    · exact False.elim (hnotall ⟨hf0, hfp1, hfp2⟩)
    · exact ⟨.p5, hfp1, hf0, hfp2⟩
    · exact ⟨.p6, hfp2, hf0, hfp1⟩
    · exact ⟨.p3, hf0, hfp1, hfp2⟩
    · exact ⟨.p1, hfp1, hfp2, hf0⟩
    · exact ⟨.p2, hfp1, hf0, hfp2⟩
    · exact ⟨.p4, hfp2, hf0, hfp1⟩
    · rcases hvan with h | h | h <;> contradiction

/-- Coupling parameters `Eq. (8)` of the frustration-free spin-$1$ chain. -/
noncomputable def frustrationFreeCouplings (Δ : ℝ) : U1Couplings :=
  ⟨-Δ, -1, (1 - Δ) ^ 2 / (9 * Δ), 0, 0, -2 * (1 + 2 * Δ) * (1 - Δ) / (9 * Δ)⟩

@[simp] theorem frustrationFreeCouplings_e0 (Δ : ℝ) :
    (frustrationFreeCouplings Δ).e0 = -Δ := by rfl
@[simp] theorem frustrationFreeCouplings_ep1 (Δ : ℝ) :
    (frustrationFreeCouplings Δ).ep1 = -1 := by rfl
@[simp] theorem frustrationFreeCouplings_f0 (Δ : ℝ) :
    (frustrationFreeCouplings Δ).f0 = (1 - Δ) ^ 2 / (9 * Δ) := by rfl
@[simp] theorem frustrationFreeCouplings_fp1 (Δ : ℝ) :
    (frustrationFreeCouplings Δ).fp1 = 0 := by rfl
@[simp] theorem frustrationFreeCouplings_fp2 (Δ : ℝ) :
    (frustrationFreeCouplings Δ).fp2 = 0 := by rfl
@[simp] theorem frustrationFreeCouplings_h (Δ : ℝ) :
    (frustrationFreeCouplings Δ).h = -2 * (1 + 2 * Δ) * (1 - Δ) / (9 * Δ) := by rfl

/-- Local bond term $H_i$ of the frustration-free spin-$1$ chain `Eq. (2)`. -/
noncomputable def frustrationFreeLocal (N : ℕ) [NeZero N] (Δ : ℝ) (i : ZMod N) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  -(bondOp i (i + 1) spinSx spinSx + bondOp i (i + 1) spinSy spinSy +
      (Δ : ℂ) • bondOp i (i + 1) spinSz spinSz) +
    ((1 : ℂ) / (Δ : ℂ)) •
      ((1 - (1 - (Δ : ℂ)) • Matrix.subsystemLift i (spinSz ^ 2)) *
        (1 - (1 - (Δ : ℂ)) • Matrix.subsystemLift (i + 1) (spinSz ^ 2)))

theorem frustrationFreeLocal_def (N : ℕ) [NeZero N] (Δ : ℝ) (i : ZMod N) :
    frustrationFreeLocal N Δ i =
      -(bondOp i (i + 1) spinSx spinSx + bondOp i (i + 1) spinSy spinSy +
          (Δ : ℂ) • bondOp i (i + 1) spinSz spinSz) +
        ((1 : ℂ) / (Δ : ℂ)) •
          ((1 - (1 - (Δ : ℂ)) • Matrix.subsystemLift i (spinSz ^ 2)) *
            (1 - (1 - (Δ : ℂ)) • Matrix.subsystemLift (i + 1) (spinSz ^ 2))) := by rfl

/-- Full frustration-free spin-$1$ chain Hamiltonian $H = \sum_{i=1}^N H_i$ (`Eq. (2)`). -/
noncomputable def frustrationFreeHamiltonian (N : ℕ) [NeZero N] (Δ : ℝ) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ := ∑ i : ZMod N, frustrationFreeLocal N Δ i

theorem frustrationFreeHamiltonian_def (N : ℕ) [NeZero N] (Δ : ℝ) :
    frustrationFreeHamiltonian N Δ = ∑ i : ZMod N, frustrationFreeLocal N Δ i := by rfl

/-- Exact rewriting `Eqs. (7)--(8)` of the frustration-free
Hamiltonian as `u1Hamiltonian N (frustrationFreeCouplings Δ)` plus $N(1 + 2\Delta)^2 / (9\Delta) I$
for all $\Delta \neq 0$. -/
theorem frustrationFreeHamiltonian_eq_u1Hamiltonian (N : ℕ) [NeZero N] {Δ : ℝ} (hΔ : Δ ≠ 0) :
    frustrationFreeHamiltonian N Δ =
      u1Hamiltonian N (frustrationFreeCouplings Δ) +
        ((N : ℂ) * (1 + 2 * (Δ : ℂ)) ^ 2 / (9 * (Δ : ℂ))) • 1 := by
  have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ
  have hprod : ∀ (a b : ℂ) (X Y : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ),
      (a • 1 - b • X) * (a • 1 - b • Y) =
        (a ^ 2) • 1 - (a * b) • (X + Y) + (b ^ 2) • (X * Y) := fun a b X Y ↦ by
    rw [sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, one_mul, mul_one, one_mul, smul_add, ← sq, ← sq, mul_comm b a]
    abel
  have h1site : ∀ i : ZMod N,
      (1 : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) -
          (1 - (Δ : ℂ)) • Matrix.subsystemLift i (spinSz ^ 2) =
        (((1 + 2 * (Δ : ℂ)) / 3) • 1) -
          (((1 - (Δ : ℂ)) / 3) • Matrix.subsystemLift i opF0) := fun i ↦ by
    rw [spinSz_sq_eq, Matrix.subsystemLift_add, Matrix.subsystemLift_smul,
      Matrix.subsystemLift_smul, Matrix.subsystemLift_one]
    ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hbond : ∀ i : ZMod N,
      frustrationFreeLocal N Δ i =
        u1H2 N (frustrationFreeCouplings Δ) i +
          (-((1 + 2 * (Δ : ℂ)) * (1 - (Δ : ℂ)) / (9 * (Δ : ℂ)))) •
            (Matrix.subsystemLift (α := fun _ ↦ Fin 3) i opF0 +
              Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) opF0) +
          (((1 + 2 * (Δ : ℂ)) ^ 2 / (9 * (Δ : ℂ))) • 1) := fun i ↦ by
    rw [frustrationFreeLocal_def, h1site i, h1site (i + 1), hprod, ← bondOp_def,
      bondOp_spinSx_add_spinSy, ← opE0_eq_spinSz, u1H2_def, sum_spin1Tag]
    simp only [spin1TagMatrix, Spin1Tag.adj, frustrationFreeCouplings, U1Couplings.coeff,
      U1Couplings.em1, U1Couplings.fm1, U1Couplings.fm2, star_neg, star_one, star_zero,
      zero_smul, add_zero]
    push_cast; ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    field_simp [hΔc]; ring
  have hshift :
      (∑ i : ZMod N, Matrix.subsystemLift (α := fun _ ↦ Fin 3) (i + 1) opF0) =
        ∑ i : ZMod N, Matrix.subsystemLift (α := fun _ ↦ Fin 3) i opF0 :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
  have hcard : (∑ _i : ZMod N, (1 : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ)) =
      (N : ℂ) • 1 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [frustrationFreeHamiltonian_def, u1Hamiltonian_def]
  simp only [hbond, Finset.sum_add_distrib, ← Finset.smul_sum, hcard, smul_smul]
  rw [hshift, ← two_smul ℂ (∑ i : ZMod N, Matrix.subsystemLift (α := fun _ ↦ Fin 3) i opF0),
    smul_smul]
  congr 1
  · rw [Finset.smul_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [u1H1_def, frustrationFreeCouplings_h]; push_cast; congr 1; field_simp [hΔc]
  · congr 1; field_simp [hΔc]

/-- For $\Delta > 0$ with $\Delta \neq 1$, `frustrationFreeCouplings Δ` has $e_0, e_{+1} \neq 0$
and belongs to pattern (i) (`VanishingPattern.p1`). -/
theorem vanishingPattern_p1_frustrationFreeCouplings {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≠ 1) :
    (frustrationFreeCouplings Δ).e0 ≠ 0 ∧
      (frustrationFreeCouplings Δ).ep1 ≠ 0 ∧
      VanishingPattern.p1.Holds (frustrationFreeCouplings Δ) := by
  refine ⟨by simp [ne_of_gt hΔ0], by simp, ⟨rfl, rfl, ?_⟩⟩
  simp only [frustrationFreeCouplings_f0]
  exact div_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hΔ1.symm)) (by positivity)

/-- Support length $\mathrm{len}(Q)$ of an operator $Q$ on the periodic `N`-site spin-$1$ chain in
the product basis induced by `spin1Basis`. -/
noncomputable def spin1Len (N : ℕ) [NeZero N]
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) : ℕ := opLen spin1Basis Q

theorem spin1Len_def (N : ℕ) [NeZero N] (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    spin1Len N Q = opLen spin1Basis Q := by rfl

/-- Predicate stating that $Q$ is a $k$-local conserved quantity of $H$: $\mathrm{len}(Q) = k$ and
$[Q, H] = 0$ (`Section II.B`, line 290). -/
def IsKLocalConserved (N : ℕ) [NeZero N]
    (H : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (k : ℕ)
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) : Prop :=
  spin1Len N Q = k ∧ ⁅Q, H⁆ = 0

@[simp] theorem isKLocalConserved_iff (N : ℕ) [NeZero N]
    (H : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) (k : ℕ)
    (Q : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ) :
    IsKLocalConserved N H k Q ↔ spin1Len N Q = k ∧ ⁅Q, H⁆ = 0 := by rfl

end U1ChainAndPatterns

section MotzkinChain

/-- Embedding on lattice sites `(i, j)` of the rank-$1$ unnormalized outer-product operator
$|v\rangle\langle v|_{i, j}$ associated with a two-site state vector `v : Fin 3 → Fin 3 → ℂ`. -/
def twoSiteProj (N : ℕ) [NeZero N] (i j : ZMod N) (v : Fin 3 → Fin 3 → ℂ) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
    (v a b * star (v c d)) • bondOp i j (Matrix.single a c 1) (Matrix.single b d 1)

theorem twoSiteProj_def (N : ℕ) [NeZero N] (i j : ZMod N) (v : Fin 3 → Fin 3 → ℂ) :
    twoSiteProj N i j v =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        (v a b * star (v c d)) • bondOp i j (Matrix.single a c 1) (Matrix.single b d 1) := by rfl

/-- Entrywise formula for `twoSiteProj N i j v` on configurations `x, y : ZMod N → Fin 3` when
`i ≠ j`. -/
theorem twoSiteProj_apply {N : ℕ} [NeZero N] {i j : ZMod N} (hij : i ≠ j)
    (v : Fin 3 → Fin 3 → ℂ) (x y : ZMod N → Fin 3) :
    twoSiteProj N i j v x y =
      if ∀ k : ZMod N, k ≠ i → k ≠ j → x k = y k then
        v (x i) (x j) * star (v (y i) (y j))
      else 0 := by
  have hbond : ∀ a b c d : Fin 3,
      bondOp i j (Matrix.single a c (1 : ℂ)) (Matrix.single b d (1 : ℂ)) x y =
        if a = x i ∧ c = y i ∧ b = x j ∧ d = y j ∧
            ∀ k : ZMod N, k ≠ i → k ≠ j → x k = y k then 1 else 0 := fun a b c d ↦ by
    rw [bondOp_def, subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
      Matrix.piKronecker_mul, Matrix.piKronecker_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl, rfl, rfl, hspec⟩
      refine Finset.prod_eq_one fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj, hspec k hki hkj]
    · push Not at h
      by_cases ha : a = x i
      · by_cases hc : c = y i
        · by_cases hb : b = x j
          · by_cases hd : d = y j
            · obtain ⟨k, hki, hkj, hxy⟩ := h ha hc hb hd
              exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hki, hkj, hxy])
            · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hij.symm, Matrix.single, hd])
          · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hij.symm, Matrix.single, hb])
        · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij, Matrix.single, hc])
      · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij, Matrix.single, ha])
  rw [twoSiteProj_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, hbond, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (x i)]
  · rw [Finset.sum_eq_single (x j)]
    · rw [Finset.sum_eq_single (y i)]
      · rw [Finset.sum_eq_single (y j)]
        · simp
        · intro d _ hd; simp [hd]
        · simp
      · intro c _ hc; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hc]
      · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hb]
    · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [ha]
  · simp

private lemma twoSiteProj_two_ket {N : ℕ} [NeZero N] (i j : ZMod N) (t : ℝ)
    (a₁ b₁ a₂ b₂ : Fin 3) (hne : (a₁, b₁) ≠ (a₂, b₂)) (v : Fin 3 → Fin 3 → ℂ)
    (hv : ∀ a b, v a b =
      if a = a₁ ∧ b = b₁ then 1 else if a = a₂ ∧ b = b₂ then -(t : ℂ) else 0) :
    twoSiteProj N i j v =
      bondOp i j (Matrix.single a₁ a₁ 1) (Matrix.single b₁ b₁ 1) -
        (t : ℂ) • bondOp i j (Matrix.single a₁ a₂ 1) (Matrix.single b₁ b₂ 1) -
        (t : ℂ) • bondOp i j (Matrix.single a₂ a₁ 1) (Matrix.single b₂ b₁ 1) +
        ((t : ℂ) ^ 2) • bondOp i j (Matrix.single a₂ a₂ 1) (Matrix.single b₂ b₂ 1) := by
  let S : Finset (Fin 3 × Fin 3) := {(a₁, b₁), (a₂, b₂)}
  have hzero : ∀ p : Fin 3 × Fin 3, p ∉ S → v p.1 p.2 = 0 := fun ⟨a, b⟩ hp ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hp
    rw [hv]; simp [hp.1, hp.2]
  rw [twoSiteProj_def]
  trans ∑ p : Fin 3 × Fin 3, ∑ q : Fin 3 × Fin 3,
      (v p.1 p.2 * star (v q.1 q.2)) •
        bondOp i j (Matrix.single p.1 q.1 1) (Matrix.single p.2 q.2 1)
  · rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun _ _ ↦ (Fintype.sum_prod_type' _).symm
  · rw [← Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ by simp [hzero p hp]]
    rw [Finset.sum_pair hne]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun q _ hq ↦ by simp [hzero q hq]]
    rw [← Finset.sum_subset (Finset.subset_univ S) fun q _ hq ↦ by simp [hzero q hq]]
    rw [Finset.sum_pair hne, Finset.sum_pair hne]
    have h21 : ¬ (a₂ = a₁ ∧ b₂ = b₁) := fun h ↦ hne (Prod.ext h.1.symm h.2.symm)
    have hstar : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    simp only [hv, and_self, ↓reduceIte, h21, star_one, star_neg, hstar, one_mul, mul_one,
      mul_neg, ← sq, neg_smul]
    module

/-- Area-weighted Motzkin two-site ket $|\Phi_t\rangle = |u, 0\rangle - t|0, u\rangle$
(`Eq. (C2)`). -/
@[expose] def motzkinKetU (t : ℝ) : Fin 3 → Fin 3 → ℂ
  | 0, 1 => 1 | 1, 0 => -(t : ℂ) | _, _ => 0

/-- Area-weighted Motzkin two-site ket $|\Psi_t\rangle = |0, d\rangle - t|d, 0\rangle$
(`Eq. (C2)`). -/
@[expose] def motzkinKetD (t : ℝ) : Fin 3 → Fin 3 → ℂ
  | 1, 2 => 1 | 2, 1 => -(t : ℂ) | _, _ => 0

/-- Area-weighted Motzkin two-site ket $|\Theta_t\rangle = |u, d\rangle - t|0, 0\rangle$
(`Eq. (C2)`). -/
@[expose] def motzkinKetF (t : ℝ) : Fin 3 → Fin 3 → ℂ
  | 0, 2 => 1 | 1, 1 => -(t : ℂ) | _, _ => 0

theorem motzkinKetU_apply (t : ℝ) (a b : Fin 3) :
    motzkinKetU t a b =
      if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -(t : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

theorem motzkinKetD_apply (t : ℝ) (a b : Fin 3) :
    motzkinKetD t a b =
      if a = 1 ∧ b = 2 then 1 else if a = 2 ∧ b = 1 then -(t : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

theorem motzkinKetF_apply (t : ℝ) (a b : Fin 3) :
    motzkinKetF t a b =
      if a = 0 ∧ b = 2 then 1 else if a = 1 ∧ b = 1 then -(t : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Unnormalized bond projector $\Pi^{(t)}_{U, i} = |\Phi_t\rangle\langle\Phi_t|_{i, i+1}$. -/
def motzkinProjU (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ := twoSiteProj N i (i + 1) (motzkinKetU t)

/-- Unnormalized bond projector $\Pi^{(t)}_{D, i} = |\Psi_t\rangle\langle\Psi_t|_{i, i+1}$. -/
def motzkinProjD (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ := twoSiteProj N i (i + 1) (motzkinKetD t)

/-- Unnormalized bond projector $\Pi^{(t)}_{F, i} = |\Theta_t\rangle\langle\Theta_t|_{i, i+1}$. -/
def motzkinProjF (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ := twoSiteProj N i (i + 1) (motzkinKetF t)

theorem motzkinProjU_def (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinProjU N t i = twoSiteProj N i (i + 1) (motzkinKetU t) := by rfl
theorem motzkinProjD_def (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinProjD N t i = twoSiteProj N i (i + 1) (motzkinKetD t) := by rfl
theorem motzkinProjF_def (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinProjF N t i = twoSiteProj N i (i + 1) (motzkinKetF t) := by rfl

/-- Explicit `bondOp` expansion of $\Pi^{(t)}_{U, i}$. -/
theorem motzkinProjU_eq_bondOp (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinProjU N t i =
      bondOp i (i + 1) (Matrix.single 0 0 1) (Matrix.single 1 1 1) -
        (t : ℂ) • bondOp i (i + 1) (Matrix.single 0 1 1) (Matrix.single 1 0 1) -
        (t : ℂ) • bondOp i (i + 1) (Matrix.single 1 0 1) (Matrix.single 0 1 1) +
        ((t : ℂ) ^ 2) • bondOp i (i + 1) (Matrix.single 1 1 1) (Matrix.single 0 0 1) := by
  exact twoSiteProj_two_ket i (i + 1) t 0 1 1 0 (by decide) (motzkinKetU t) (motzkinKetU_apply t)

/-- Explicit `bondOp` expansion of $\Pi^{(t)}_{D, i}$. -/
theorem motzkinProjD_eq_bondOp (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinProjD N t i =
      bondOp i (i + 1) (Matrix.single 1 1 1) (Matrix.single 2 2 1) -
        (t : ℂ) • bondOp i (i + 1) (Matrix.single 1 2 1) (Matrix.single 2 1 1) -
        (t : ℂ) • bondOp i (i + 1) (Matrix.single 2 1 1) (Matrix.single 1 2 1) +
        ((t : ℂ) ^ 2) • bondOp i (i + 1) (Matrix.single 2 2 1) (Matrix.single 1 1 1) := by
  exact twoSiteProj_two_ket i (i + 1) t 1 2 2 1 (by decide) (motzkinKetD t) (motzkinKetD_apply t)

/-- Explicit `bondOp` expansion of $\Pi^{(t)}_{F, i}$. -/
theorem motzkinProjF_eq_bondOp (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinProjF N t i =
      bondOp i (i + 1) (Matrix.single 0 0 1) (Matrix.single 2 2 1) -
        (t : ℂ) • bondOp i (i + 1) (Matrix.single 0 1 1) (Matrix.single 2 1 1) -
        (t : ℂ) • bondOp i (i + 1) (Matrix.single 1 0 1) (Matrix.single 1 2 1) +
        ((t : ℂ) ^ 2) • bondOp i (i + 1) (Matrix.single 1 1 1) (Matrix.single 1 1 1) := by
  exact twoSiteProj_two_ket i (i + 1) t 0 2 1 1 (by decide) (motzkinKetF t) (motzkinKetF_apply t)

/-- Nearest-neighbor Motzkin interaction $H^{(t)}_i = \Pi^{(t)}_{U, i} + \Pi^{(t)}_{D, i} +
\Pi^{(t)}_{F, i}$ (`Eq. (C1)` `\label{eq:Ht-def}`). -/
def motzkinLocal (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  motzkinProjU N t i + motzkinProjD N t i + motzkinProjF N t i

theorem motzkinLocal_def (N : ℕ) [NeZero N] (t : ℝ) (i : ZMod N) :
    motzkinLocal N t i = motzkinProjU N t i + motzkinProjD N t i + motzkinProjF N t i := by rfl

/-- Area-weighted periodic Motzkin Hamiltonian $H^{(t)} = \sum_{i=1}^N H^{(t)}_i$ (`Eq. (C1)`). -/
def motzkinHamiltonian (N : ℕ) [NeZero N] (t : ℝ) :
    Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ := ∑ i : ZMod N, motzkinLocal N t i

theorem motzkinHamiltonian_def (N : ℕ) [NeZero N] (t : ℝ) :
    motzkinHamiltonian N t = ∑ i : ZMod N, motzkinLocal N t i := by rfl

/-- Standard undeformed periodic Motzkin Hamiltonian $H^{\mathrm{PBC}} = H^{(1)}$ (`Eq. (D3)`). -/
def motzkinPBC (N : ℕ) [NeZero N] : Matrix (ZMod N → Fin 3) (ZMod N → Fin 3) ℂ :=
  motzkinHamiltonian N 1

theorem motzkinPBC_def (N : ℕ) [NeZero N] : motzkinPBC N = motzkinHamiltonian N 1 := by rfl

@[simp] theorem translateOp_twoSiteProj (N : ℕ) [NeZero N] (r i j : ZMod N)
    (v : Fin 3 → Fin 3 → ℂ) :
    translateOp r (twoSiteProj N i j v) = twoSiteProj N (i + r) (j + r) v := by
  rw [twoSiteProj_def, twoSiteProj_def, ← translateAlgEquiv_apply N]
  simp_rw [map_sum, map_smul, translateAlgEquiv_apply N, translateOp_bondOp]

@[simp] theorem translateOp_motzkinLocal (N : ℕ) [NeZero N] (t : ℝ) (r i : ZMod N) :
    translateOp r (motzkinLocal N t i) = motzkinLocal N t (i + r) := by
  rw [motzkinLocal_def, motzkinLocal_def, motzkinProjU_def, motzkinProjD_def, motzkinProjF_def,
    motzkinProjU_def, motzkinProjD_def, motzkinProjF_def, ← translateAlgEquiv_apply N]
  simp_rw [map_add, translateAlgEquiv_apply N, translateOp_twoSiteProj]; ring_nf

@[simp] theorem translateOp_motzkinHamiltonian (N : ℕ) [NeZero N] (t : ℝ) (r : ZMod N) :
    translateOp r (motzkinHamiltonian N t) = motzkinHamiltonian N t := by
  rw [motzkinHamiltonian_def, ← translateAlgEquiv_apply N, map_sum]
  simp only [translateAlgEquiv_apply N, translateOp_motzkinLocal]
  exact Fintype.sum_equiv (Equiv.addRight r) _ _ fun _ ↦ rfl

end MotzkinChain

end Papers.arxiv_2608_17548
