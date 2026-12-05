module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayne Waldron, "The quaternionic systems
   of imprimitivity for the reflection groups of rank two", arXiv:2601.17075,
   https://arxiv.org/abs/2601.17075. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ComplexReflectionGroup.RankTwoPrimitive
public import Papers.arxiv_2601_17075.ComplexImprimitive
public import Papers.arxiv_2601_17075.QuaternionicPolyhedral

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primitive Complex Reflection Groups $G_4, \dots, G_{22}$: Setup, Lattice, and Common Subgroup

Lifts the 19 rank-two primitive Shephard–Todd complex reflection groups $G_4, \dots, G_{22}$ from
`PaperLib.GroupTheory.ComplexReflectionGroup.RankTwoPrimitive` into $\mathrm{GL}_2(\mathbb{C})$
and $\mathrm{GL}_2(\mathbb{H})$, verifies the explicit $2 \times 2$ matrix formulas for the
generators of Section 4.2, establishes all subgroup inclusions of Figure `GjInclusions`, proves
unitarity over $\mathbb{C}$ and $\mathbb{H}$, and embeds the common imprimitive subgroup
$H_0 = \langle \mathrm{diag}(i, -i), \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix} \rangle$
into all 19 primitive groups.

## Main declarations

* `primGroupC`, `primGroupQ`, `groupG4C`–`groupG22C`, `groupG4Q`–`groupG22Q`: the 19 primitive
  complex reflection groups embedded in $\mathrm{GL}_2(\mathbb{C})$ and
  $\mathrm{GL}_2(\mathbb{H})$.
* `isUnitarySubgroup_groupG4Q`–`isUnitarySubgroup_groupG22Q`,
  `isUnitarySubgroup_groupG4C`–`isUnitarySubgroup_groupG22C`: unitarity over $\mathbb{H}$ and
  $\mathbb{C}$.
* `val_fourierC`, `val_phaseC`, `val_zaunerC`, `val_phaseSqC`, `val_icosahedralC`,
  `val_fourierConjZC`, `val_fourierConjZSqC`, `val_phaseSqConjZC`, `val_phaseSqConjMC`: explicit
  $2 \times 2$ generator matrices matching Section 4.2.
* `groupG4Q_le_groupG5Q`, ..., `groupG16Q_le_groupG18Q`: all subgroup inclusions of Figure
  `GjInclusions`.
* `diagIGL`, `swapIGL`, `commonPrimSubgroup`, `commonPrimSubgroupC`, `commonPrimSubgroupQ`,
  `commonPrimSubgroup_le_groupG4`–`commonPrimSubgroup_le_groupG22`: the common subgroup $H_0$
  contained in all 19 primitive groups.

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`, Section 4.2):
  - Generator matrices (lines 1143–1165), Eq. `\label{G12G13G22defn}`, Figure `\label{GjInclusions}`
    (lines 1238–1264), Lemma `\label{G4..G22sys}` (lines 1269–1294).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix ComplexReflectionGroup

namespace Papers.arxiv_2601_17075

/-- Shorthand for complex linear automorphisms $\mathrm{GL}(\mathbb{C}^2)$. -/
abbrev GL2C := (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)

private lemma mul_apply_gl2c (g h : GL2C) (v : Fin 2 → ℂ) : (g * h) v = g (h v) := rfl

/-! ### 1. Lifted Primitive Groups $G_4, \dots, G_{22}$ and Unitarity -/

section LiftedGroups

/-- Lift a subgroup of $\mathrm{GL}(\mathbb{C}^2)$ to $\mathrm{GL}_2(\mathbb{C})$. -/
noncomputable def primGroupC (G : Subgroup GL2C) : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  G.map complexLinEquivToComplexGL

/-- Lift a subgroup of $\mathrm{GL}(\mathbb{C}^2)$ to $\mathrm{GL}_2(\mathbb{H})$. -/
noncomputable def primGroupQ (G : Subgroup GL2C) : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  G.map complexLinEquivToQuatUnit

/-- Complex matrix realization of $G_4 \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG4C := primGroupC ComplexReflectionGroup.groupG4
/-- Complex matrix realization of $G_5 \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG5C := primGroupC ComplexReflectionGroup.groupG5
/-- Complex matrix realization of $G_6 \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG6C := primGroupC ComplexReflectionGroup.groupG6
/-- Complex matrix realization of $G_7 \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG7C := primGroupC ComplexReflectionGroup.groupG7
/-- Complex matrix realization of $G_8 \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG8C := primGroupC ComplexReflectionGroup.groupG8
/-- Complex matrix realization of $G_9 \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG9C := primGroupC ComplexReflectionGroup.groupG9
/-- Complex matrix realization of $G_{10} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG10C := primGroupC ComplexReflectionGroup.groupG10
/-- Complex matrix realization of $G_{11} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG11C := primGroupC ComplexReflectionGroup.groupG11
/-- Complex matrix realization of $G_{12} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG12C := primGroupC ComplexReflectionGroup.groupG12
/-- Complex matrix realization of $G_{13} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG13C := primGroupC ComplexReflectionGroup.groupG13
/-- Complex matrix realization of $G_{14} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG14C := primGroupC ComplexReflectionGroup.groupG14
/-- Complex matrix realization of $G_{15} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG15C := primGroupC ComplexReflectionGroup.groupG15
/-- Complex matrix realization of $G_{16} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG16C := primGroupC ComplexReflectionGroup.groupG16
/-- Complex matrix realization of $G_{17} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG17C := primGroupC ComplexReflectionGroup.groupG17
/-- Complex matrix realization of $G_{18} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG18C := primGroupC ComplexReflectionGroup.groupG18
/-- Complex matrix realization of $G_{19} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG19C := primGroupC ComplexReflectionGroup.groupG19
/-- Complex matrix realization of $G_{20} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG20C := primGroupC ComplexReflectionGroup.groupG20
/-- Complex matrix realization of $G_{21} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG21C := primGroupC ComplexReflectionGroup.groupG21
/-- Complex matrix realization of $G_{22} \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable abbrev groupG22C := primGroupC ComplexReflectionGroup.groupG22

/-- Quaternionic-embedded realization of $G_4 \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG4Q := primGroupQ ComplexReflectionGroup.groupG4
/-- Quaternionic-embedded realization of $G_5 \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG5Q := primGroupQ ComplexReflectionGroup.groupG5
/-- Quaternionic-embedded realization of $G_6 \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG6Q := primGroupQ ComplexReflectionGroup.groupG6
/-- Quaternionic-embedded realization of $G_7 \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG7Q := primGroupQ ComplexReflectionGroup.groupG7
/-- Quaternionic-embedded realization of $G_8 \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG8Q := primGroupQ ComplexReflectionGroup.groupG8
/-- Quaternionic-embedded realization of $G_9 \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG9Q := primGroupQ ComplexReflectionGroup.groupG9
/-- Quaternionic-embedded realization of $G_{10} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG10Q := primGroupQ ComplexReflectionGroup.groupG10
/-- Quaternionic-embedded realization of $G_{11} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG11Q := primGroupQ ComplexReflectionGroup.groupG11
/-- Quaternionic-embedded realization of $G_{12} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG12Q := primGroupQ ComplexReflectionGroup.groupG12
/-- Quaternionic-embedded realization of $G_{13} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG13Q := primGroupQ ComplexReflectionGroup.groupG13
/-- Quaternionic-embedded realization of $G_{14} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG14Q := primGroupQ ComplexReflectionGroup.groupG14
/-- Quaternionic-embedded realization of $G_{15} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG15Q := primGroupQ ComplexReflectionGroup.groupG15
/-- Quaternionic-embedded realization of $G_{16} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG16Q := primGroupQ ComplexReflectionGroup.groupG16
/-- Quaternionic-embedded realization of $G_{17} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG17Q := primGroupQ ComplexReflectionGroup.groupG17
/-- Quaternionic-embedded realization of $G_{18} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG18Q := primGroupQ ComplexReflectionGroup.groupG18
/-- Quaternionic-embedded realization of $G_{19} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG19Q := primGroupQ ComplexReflectionGroup.groupG19
/-- Quaternionic-embedded realization of $G_{20} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG20Q := primGroupQ ComplexReflectionGroup.groupG20
/-- Quaternionic-embedded realization of $G_{21} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG21Q := primGroupQ ComplexReflectionGroup.groupG21
/-- Quaternionic-embedded realization of $G_{22} \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable abbrev groupG22Q := primGroupQ ComplexReflectionGroup.groupG22

theorem primGroupC_def (G : Subgroup GL2C) : primGroupC G = G.map complexLinEquivToComplexGL := rfl
theorem primGroupQ_def (G : Subgroup GL2C) : primGroupQ G = G.map complexLinEquivToQuatUnit := rfl

theorem primGroupQ_eq_map_complexToQuatGL (G : Subgroup GL2C) :
    primGroupQ G = (primGroupC G).map complexToQuatGL := by
  rw [primGroupQ_def, primGroupC_def, Subgroup.map_map]; rfl

theorem isUnitarySubgroup_primGroupC {G : Subgroup GL2C} (hG : ∀ g ∈ G, g.IsUnitary) :
    IsUnitarySubgroup (primGroupC G) := by
  rintro _ ⟨g, hg, rfl⟩; exact complexLinEquivToComplexGL_mem_unitary (hG g hg)

theorem isUnitarySubgroup_primGroupQ {G : Subgroup GL2C} (hG : ∀ g ∈ G, g.IsUnitary) :
    IsUnitarySubgroup (primGroupQ G) :=
  isUnitarySubgroup_map_complexLinEquivToQuatUnit hG

theorem isUnitarySubgroup_groupG4Q : IsUnitarySubgroup groupG4Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG4 h
theorem isUnitarySubgroup_groupG5Q : IsUnitarySubgroup groupG5Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG5 h
theorem isUnitarySubgroup_groupG6Q : IsUnitarySubgroup groupG6Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG6 h
theorem isUnitarySubgroup_groupG7Q : IsUnitarySubgroup groupG7Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG7 h
theorem isUnitarySubgroup_groupG8Q : IsUnitarySubgroup groupG8Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG8 h
theorem isUnitarySubgroup_groupG9Q : IsUnitarySubgroup groupG9Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG9 h
theorem isUnitarySubgroup_groupG10Q : IsUnitarySubgroup groupG10Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG10 h
theorem isUnitarySubgroup_groupG11Q : IsUnitarySubgroup groupG11Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG11 h
theorem isUnitarySubgroup_groupG12Q : IsUnitarySubgroup groupG12Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG12 h
theorem isUnitarySubgroup_groupG13Q : IsUnitarySubgroup groupG13Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG13 h
theorem isUnitarySubgroup_groupG14Q : IsUnitarySubgroup groupG14Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG14 h
theorem isUnitarySubgroup_groupG15Q : IsUnitarySubgroup groupG15Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG15 h
theorem isUnitarySubgroup_groupG16Q : IsUnitarySubgroup groupG16Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG16 h
theorem isUnitarySubgroup_groupG17Q : IsUnitarySubgroup groupG17Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG17 h
theorem isUnitarySubgroup_groupG18Q : IsUnitarySubgroup groupG18Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG18 h
theorem isUnitarySubgroup_groupG19Q : IsUnitarySubgroup groupG19Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG19 h
theorem isUnitarySubgroup_groupG20Q : IsUnitarySubgroup groupG20Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG20 h
theorem isUnitarySubgroup_groupG21Q : IsUnitarySubgroup groupG21Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG21 h
theorem isUnitarySubgroup_groupG22Q : IsUnitarySubgroup groupG22Q :=
  isUnitarySubgroup_primGroupQ fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG22 h

theorem isUnitarySubgroup_groupG4C : IsUnitarySubgroup groupG4C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG4 h
theorem isUnitarySubgroup_groupG5C : IsUnitarySubgroup groupG5C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG5 h
theorem isUnitarySubgroup_groupG6C : IsUnitarySubgroup groupG6C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG6 h
theorem isUnitarySubgroup_groupG7C : IsUnitarySubgroup groupG7C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG7 h
theorem isUnitarySubgroup_groupG8C : IsUnitarySubgroup groupG8C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG8 h
theorem isUnitarySubgroup_groupG9C : IsUnitarySubgroup groupG9C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG9 h
theorem isUnitarySubgroup_groupG10C : IsUnitarySubgroup groupG10C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG10 h
theorem isUnitarySubgroup_groupG11C : IsUnitarySubgroup groupG11C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG11 h
theorem isUnitarySubgroup_groupG12C : IsUnitarySubgroup groupG12C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG12 h
theorem isUnitarySubgroup_groupG13C : IsUnitarySubgroup groupG13C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG13 h
theorem isUnitarySubgroup_groupG14C : IsUnitarySubgroup groupG14C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG14 h
theorem isUnitarySubgroup_groupG15C : IsUnitarySubgroup groupG15C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG15 h
theorem isUnitarySubgroup_groupG16C : IsUnitarySubgroup groupG16C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG16 h
theorem isUnitarySubgroup_groupG17C : IsUnitarySubgroup groupG17C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG17 h
theorem isUnitarySubgroup_groupG18C : IsUnitarySubgroup groupG18C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG18 h
theorem isUnitarySubgroup_groupG19C : IsUnitarySubgroup groupG19C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG19 h
theorem isUnitarySubgroup_groupG20C : IsUnitarySubgroup groupG20C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG20 h
theorem isUnitarySubgroup_groupG21C : IsUnitarySubgroup groupG21C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG21 h
theorem isUnitarySubgroup_groupG22C : IsUnitarySubgroup groupG22C :=
  isUnitarySubgroup_primGroupC fun _ h ↦ ComplexReflectionGroup.isUnitary_of_mem_groupG22 h

end LiftedGroups

/-! ### 2. Explicit Generator Matrices (Section 4.2, lines 1143–1165) -/

section GeneratorMatrices

private lemma toMatrix'_eq_mat2 (g : GL2C) (a b c d : ℂ)
    (h00 : g (Pi.single 0 1) 0 = a) (h01 : g (Pi.single 1 1) 0 = b)
    (h10 : g (Pi.single 0 1) 1 = c) (h11 : g (Pi.single 1 1) 1 = d) :
    (complexLinEquivToComplexGL g).1 = mat2 a b c d := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [LinearMap.toMatrix'_apply, h00, h01, h10, h11]

/-- Explicit matrix of $F = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
theorem val_fourierC :
    (complexLinEquivToComplexGL ComplexReflectionGroup.fourierMatrix).1 =
      ComplexReflectionGroup.cSqrt2⁻¹ • mat2 (1 : ℂ) 1 1 (-1) := by
  rw [toMatrix'_eq_mat2 _ ComplexReflectionGroup.cSqrt2⁻¹ ComplexReflectionGroup.cSqrt2⁻¹
    ComplexReflectionGroup.cSqrt2⁻¹ (-ComplexReflectionGroup.cSqrt2⁻¹)
    (by simp) (by simp) (by simp) (by simp)]
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

/-- Explicit matrix of $R = \begin{pmatrix} 1 & 0 \\ 0 & -i \end{pmatrix}$. -/
theorem val_phaseC :
    (complexLinEquivToComplexGL ComplexReflectionGroup.phaseMatrix).1 =
      mat2 (1 : ℂ) 0 0 (-Complex.I) :=
  toMatrix'_eq_mat2 _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)

/-- Explicit matrix of $A = R^2 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
theorem val_phaseSqC :
    (complexLinEquivToComplexGL (ComplexReflectionGroup.phaseMatrix ^ 2)).1 =
      mat2 (1 : ℂ) 0 0 (-1) := by
  rw [ComplexReflectionGroup.phaseMatrix_sq_eq_modReflection]
  exact toMatrix'_eq_mat2 _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)

/-- Explicit matrix of $Z = \frac{1 + \sqrt{3} + (\sqrt{3} - 1) i}{4}
\begin{pmatrix} 1 & 1 \\ -i & i \end{pmatrix}$ (line 1145). -/
theorem val_zaunerC :
    (complexLinEquivToComplexGL ComplexReflectionGroup.zaunerMatrix).1 =
      (((1 + ComplexReflectionGroup.cSqrt3 +
          (ComplexReflectionGroup.cSqrt3 - 1) * Complex.I) / 4) : ℂ) •
        mat2 (1 : ℂ) 1 (-Complex.I) Complex.I := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [val_complexLinEquivToComplexGL, LinearMap.toMatrix'_apply,
      LinearEquiv.coe_toLinearMap, ComplexReflectionGroup.zaunerMatrix_apply_zero,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.smul_apply, mat2_00, smul_eq_mul]; ring
  · simp only [val_complexLinEquivToComplexGL, LinearMap.toMatrix'_apply,
      LinearEquiv.coe_toLinearMap, ComplexReflectionGroup.zaunerMatrix_apply_zero,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.smul_apply, mat2_01, smul_eq_mul]; ring
  · simp only [val_complexLinEquivToComplexGL, LinearMap.toMatrix'_apply,
      LinearEquiv.coe_toLinearMap, ComplexReflectionGroup.zaunerMatrix_apply_one,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.smul_apply, mat2_10, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring
  · simp only [val_complexLinEquivToComplexGL, LinearMap.toMatrix'_apply,
      LinearEquiv.coe_toLinearMap, ComplexReflectionGroup.zaunerMatrix_apply_one,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.smul_apply, mat2_11, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring

/-- Explicit matrix of $F^Z = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & i \\ -i & -1 \end{pmatrix}$
(line 1160). -/
theorem val_fourierConjZC :
    (complexLinEquivToComplexGL ComplexReflectionGroup.fourierConjZ).1 =
      ComplexReflectionGroup.cSqrt2⁻¹ • mat2 (1 : ℂ) Complex.I (-Complex.I) (-1) := by
  refine mat2_ext ?_ ?_ ?_ ?_
  · simp only [val_complexLinEquivToComplexGL, LinearMap.toMatrix'_apply,
      LinearEquiv.coe_toLinearMap, ComplexReflectionGroup.fourierConjZ_apply_zero,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.smul_apply, mat2_00, smul_eq_mul]; ring
  · simp only [val_complexLinEquivToComplexGL, LinearMap.toMatrix'_apply,
      LinearEquiv.coe_toLinearMap, ComplexReflectionGroup.fourierConjZ_apply_zero,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.smul_apply, mat2_01, smul_eq_mul]; ring
  · simp only [val_complexLinEquivToComplexGL, LinearMap.toMatrix'_apply,
      LinearEquiv.coe_toLinearMap, ComplexReflectionGroup.fourierConjZ_apply_one,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.smul_apply, mat2_10, smul_eq_mul]; ring
  · simp only [val_complexLinEquivToComplexGL, LinearMap.toMatrix'_apply,
      LinearEquiv.coe_toLinearMap, ComplexReflectionGroup.fourierConjZ_apply_one,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.smul_apply, mat2_11, smul_eq_mul]
    ring_nf; simp only [Complex.I_sq]; ring

/-- Explicit matrix of $F^{Z^2} = \frac{1}{\sqrt{2}} \begin{pmatrix} 0 & 1 + i \\ 1 - i & 0
\end{pmatrix}$ (line 1161). -/
theorem val_fourierConjZSqC :
    (complexLinEquivToComplexGL ComplexReflectionGroup.fourierConjZSq).1 =
      ComplexReflectionGroup.cSqrt2⁻¹ • mat2 (0 : ℂ) (1 + Complex.I) (1 - Complex.I) 0 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [val_complexLinEquivToComplexGL, LinearMap.toMatrix'_apply,
      LinearEquiv.coe_toLinearMap, ComplexReflectionGroup.fourierConjZSq_apply_zero,
      ComplexReflectionGroup.fourierConjZSq_apply_one, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.smul_apply, mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul]
     ring)

/-- Explicit matrix of $A^Z = (R^2)^Z = \begin{pmatrix} 0 & i \\ -i & 0 \end{pmatrix}$
(line 1162). -/
theorem val_phaseSqConjZC :
    (complexLinEquivToComplexGL ComplexReflectionGroup.phaseSqConjZ).1 =
      mat2 (0 : ℂ) Complex.I (-Complex.I) 0 :=
  toMatrix'_eq_mat2 _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)

/-- Explicit matrix of $M = \lambda_{\mathrm{icos}} \begin{pmatrix} -\tau + i & \sigma \\
-\sigma & -\tau - i \end{pmatrix}$ (line 1147). -/
theorem val_icosahedralC :
    (complexLinEquivToComplexGL ComplexReflectionGroup.icosahedralMatrix).1 =
      ComplexReflectionGroup.icosahedralScale •
        mat2 (-ComplexReflectionGroup.goldenRatio + Complex.I)
             (1 - ComplexReflectionGroup.goldenRatio)
             (ComplexReflectionGroup.goldenRatio - 1)
             (-ComplexReflectionGroup.goldenRatio - Complex.I) := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [val_complexLinEquivToComplexGL, LinearMap.toMatrix'_apply,
      LinearEquiv.coe_toLinearMap, ComplexReflectionGroup.icosahedralMatrix_apply_zero,
      ComplexReflectionGroup.icosahedralMatrix_apply_one, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.smul_apply, mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul]
     ring)

/-- Explicit matrix of $A^M = (R^2)^M = \begin{pmatrix} \tau/2 & (-1 - \sigma i)/2 \\
(-1 + \sigma i)/2 & -\tau/2 \end{pmatrix}$ (line 1164). -/
theorem val_phaseSqConjMC :
    (complexLinEquivToComplexGL ComplexReflectionGroup.phaseSqConjM).1 =
      mat2 (ComplexReflectionGroup.goldenRatio / 2)
           ((-1 - (1 - ComplexReflectionGroup.goldenRatio) * Complex.I) / 2)
           ((-1 + (1 - ComplexReflectionGroup.goldenRatio) * Complex.I) / 2)
           (-ComplexReflectionGroup.goldenRatio / 2) := by
  have hM : ComplexReflectionGroup.phaseSqConjM =
      ComplexReflectionGroup.icosahedralCore * ComplexReflectionGroup.modReflection ℂ *
        ComplexReflectionGroup.icosahedralCore⁻¹ := by
    rw [ComplexReflectionGroup.phaseSqConjM_def, ComplexReflectionGroup.icosahedralMatrix_conj_eq,
      ComplexReflectionGroup.phaseMatrix_sq_eq_modReflection]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [val_complexLinEquivToComplexGL, LinearMap.toMatrix'_apply,
      LinearEquiv.coe_toLinearMap, hM, mul_apply_gl2c,
      ComplexReflectionGroup.icosahedralCore_apply_zero,
      ComplexReflectionGroup.icosahedralCore_apply_one,
      ComplexReflectionGroup.icosahedralCore_inv_apply_zero,
      ComplexReflectionGroup.icosahedralCore_inv_apply_one,
      ComplexReflectionGroup.modReflection_apply_zero,
      ComplexReflectionGroup.modReflection_apply_one, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mat2_00, mat2_01, mat2_10, mat2_11]
     ring_nf
     simp only [Complex.I_sq, ComplexReflectionGroup.goldenRatio_sq]
     ring)

/-- Explicit matrix of $R^F = \frac{1}{2} \begin{pmatrix} 1 - i & 1 + i \\ 1 + i & 1 - i
\end{pmatrix}$. -/
theorem val_phaseConjFC :
    (complexLinEquivToComplexGL ComplexReflectionGroup.phaseConjF).1 =
      (2⁻¹ : ℂ) • mat2 (1 - Complex.I) (1 + Complex.I) (1 + Complex.I) (1 - Complex.I) := by
  have hsq : ComplexReflectionGroup.cSqrt2⁻¹ * ComplexReflectionGroup.cSqrt2⁻¹ = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← sq, ComplexReflectionGroup.cSqrt2_sq]
  have h1 : complexLinEquivToComplexGL ComplexReflectionGroup.phaseConjF =
      complexLinEquivToComplexGL ComplexReflectionGroup.fourierMatrix *
        complexLinEquivToComplexGL ComplexReflectionGroup.phaseMatrix *
        complexLinEquivToComplexGL ComplexReflectionGroup.fourierMatrix := by
    rw [ComplexReflectionGroup.phaseConjF_def, ComplexReflectionGroup.fourierMatrix_inv,
      map_mul, map_mul]
  rw [h1, Units.val_mul, Units.val_mul, val_fourierC, val_phaseC, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, mat2_mul, mat2_mul]
  congr 1; refine mat2_ext ?_ ?_ ?_ ?_ <;> (simp only [mat2_00, mat2_01, mat2_10, mat2_11]; ring)

end GeneratorMatrices

/-! ### 3. Subgroup Inclusion Lattice (Figure `GjInclusions`, lines 1238–1264) -/

section InclusionLattice

theorem groupG4Q_le_groupG5Q : groupG4Q ≤ groupG5Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG4_le_groupG5
theorem groupG5Q_le_groupG7Q : groupG5Q ≤ groupG7Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG5_le_groupG7
theorem groupG7Q_le_groupG10Q : groupG7Q ≤ groupG10Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG7_le_groupG10
theorem groupG10Q_le_groupG11Q : groupG10Q ≤ groupG11Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG10_le_groupG11
theorem groupG4Q_le_groupG6Q : groupG4Q ≤ groupG6Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG4_le_groupG6
theorem groupG6Q_le_groupG7Q : groupG6Q ≤ groupG7Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG6_le_groupG7
theorem groupG7Q_le_groupG15Q : groupG7Q ≤ groupG15Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG7_le_groupG15
theorem groupG15Q_le_groupG11Q : groupG15Q ≤ groupG11Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG15_le_groupG11
theorem groupG5Q_le_groupG14Q : groupG5Q ≤ groupG14Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG5_le_groupG14
theorem groupG14Q_le_groupG15Q : groupG14Q ≤ groupG15Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG14_le_groupG15
theorem groupG12Q_le_groupG14Q : groupG12Q ≤ groupG14Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG12_le_groupG14
theorem groupG12Q_le_groupG13Q : groupG12Q ≤ groupG13Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG12_le_groupG13
theorem groupG13Q_le_groupG15Q : groupG13Q ≤ groupG15Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG13_le_groupG15
theorem groupG13Q_le_groupG9Q : groupG13Q ≤ groupG9Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG13_le_groupG9
theorem groupG9Q_le_groupG11Q : groupG9Q ≤ groupG11Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG9_le_groupG11
theorem groupG8Q_le_groupG9Q : groupG8Q ≤ groupG9Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG8_le_groupG9
theorem groupG8Q_le_groupG10Q : groupG8Q ≤ groupG10Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG8_le_groupG10
theorem groupG4Q_le_groupG20Q : groupG4Q ≤ groupG20Q :=
  Subgroup.map_mono
    (ComplexReflectionGroup.groupG4_le_groupG5.trans ComplexReflectionGroup.groupG5_le_groupG20)
theorem groupG20Q_le_groupG21Q : groupG20Q ≤ groupG21Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG20_le_groupG21
theorem groupG21Q_le_groupG19Q : groupG21Q ≤ groupG19Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG21_le_groupG19
theorem groupG20Q_le_groupG18Q : groupG20Q ≤ groupG18Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG20_le_groupG18
theorem groupG18Q_le_groupG19Q : groupG18Q ≤ groupG19Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG18_le_groupG19
theorem groupG22Q_le_groupG21Q : groupG22Q ≤ groupG21Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG22_le_groupG21
theorem groupG22Q_le_groupG17Q : groupG22Q ≤ groupG17Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG22_le_groupG17
theorem groupG17Q_le_groupG19Q : groupG17Q ≤ groupG19Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG17_le_groupG19
theorem groupG16Q_le_groupG17Q : groupG16Q ≤ groupG17Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG16_le_groupG17
theorem groupG16Q_le_groupG18Q : groupG16Q ≤ groupG18Q :=
  Subgroup.map_mono ComplexReflectionGroup.groupG16_le_groupG18

theorem groupG4C_le_groupG5C : groupG4C ≤ groupG5C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG4_le_groupG5
theorem groupG5C_le_groupG7C : groupG5C ≤ groupG7C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG5_le_groupG7
theorem groupG7C_le_groupG10C : groupG7C ≤ groupG10C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG7_le_groupG10
theorem groupG10C_le_groupG11C : groupG10C ≤ groupG11C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG10_le_groupG11
theorem groupG4C_le_groupG6C : groupG4C ≤ groupG6C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG4_le_groupG6
theorem groupG6C_le_groupG7C : groupG6C ≤ groupG7C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG6_le_groupG7
theorem groupG7C_le_groupG15C : groupG7C ≤ groupG15C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG7_le_groupG15
theorem groupG15C_le_groupG11C : groupG15C ≤ groupG11C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG15_le_groupG11
theorem groupG5C_le_groupG14C : groupG5C ≤ groupG14C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG5_le_groupG14
theorem groupG14C_le_groupG15C : groupG14C ≤ groupG15C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG14_le_groupG15
theorem groupG12C_le_groupG14C : groupG12C ≤ groupG14C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG12_le_groupG14
theorem groupG12C_le_groupG13C : groupG12C ≤ groupG13C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG12_le_groupG13
theorem groupG13C_le_groupG15C : groupG13C ≤ groupG15C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG13_le_groupG15
theorem groupG13C_le_groupG9C : groupG13C ≤ groupG9C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG13_le_groupG9
theorem groupG9C_le_groupG11C : groupG9C ≤ groupG11C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG9_le_groupG11
theorem groupG8C_le_groupG9C : groupG8C ≤ groupG9C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG8_le_groupG9
theorem groupG8C_le_groupG10C : groupG8C ≤ groupG10C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG8_le_groupG10
theorem groupG4C_le_groupG20C : groupG4C ≤ groupG20C :=
  Subgroup.map_mono
    (ComplexReflectionGroup.groupG4_le_groupG5.trans ComplexReflectionGroup.groupG5_le_groupG20)
theorem groupG20C_le_groupG21C : groupG20C ≤ groupG21C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG20_le_groupG21
theorem groupG21C_le_groupG19C : groupG21C ≤ groupG19C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG21_le_groupG19
theorem groupG20C_le_groupG18C : groupG20C ≤ groupG18C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG20_le_groupG18
theorem groupG18C_le_groupG19C : groupG18C ≤ groupG19C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG18_le_groupG19
theorem groupG22C_le_groupG21C : groupG22C ≤ groupG21C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG22_le_groupG21
theorem groupG22C_le_groupG17C : groupG22C ≤ groupG17C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG22_le_groupG17
theorem groupG17C_le_groupG19C : groupG17C ≤ groupG19C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG17_le_groupG19
theorem groupG16C_le_groupG17C : groupG16C ≤ groupG17C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG16_le_groupG17
theorem groupG16C_le_groupG18C : groupG16C ≤ groupG18C :=
  Subgroup.map_mono ComplexReflectionGroup.groupG16_le_groupG18

end InclusionLattice

/-! ### 4. Common Subgroup $H_0 = \langle \mathrm{diag}(i, -i), \begin{pmatrix} 0 & i \\ i & 0
\end{pmatrix} \rangle$ -/

section CommonSubgroup

/-- The element $\mathrm{diag}(i, -i) \in \mathrm{GL}(\mathbb{C}^2)$. -/
noncomputable def diagIGL : GL2C where
  toFun v j := if j = 0 then Complex.I * v 0 else -Complex.I * v 1
  invFun v j := if j = 0 then -Complex.I * v 0 else Complex.I * v 1
  map_add' _ _ := by ext j; dsimp; split_ifs <;> ring
  map_smul' _ _ := by ext j; dsimp; split_ifs <;> ring
  left_inv _ := vec2_ext (by dsimp; ring_nf; simp only [Complex.I_sq]; ring)
    (by dsimp; ring_nf; simp only [Complex.I_sq]; ring)
  right_inv _ := vec2_ext (by dsimp; ring_nf; simp only [Complex.I_sq]; ring)
    (by dsimp; ring_nf; simp only [Complex.I_sq]; ring)

/-- The element $\begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix} \in \mathrm{GL}(\mathbb{C}^2)$. -/
noncomputable def swapIGL : GL2C where
  toFun v j := if j = 0 then Complex.I * v 1 else Complex.I * v 0
  invFun v j := if j = 0 then -Complex.I * v 1 else -Complex.I * v 0
  map_add' _ _ := by ext j; dsimp; split_ifs <;> ring
  map_smul' _ _ := by ext j; dsimp; split_ifs <;> ring
  left_inv _ := vec2_ext (by dsimp; ring_nf; simp only [Complex.I_sq]; ring)
    (by dsimp; ring_nf; simp only [Complex.I_sq]; ring)
  right_inv _ := vec2_ext (by dsimp; ring_nf; simp only [Complex.I_sq]; ring)
    (by dsimp; ring_nf; simp only [Complex.I_sq]; ring)

@[simp] theorem diagIGL_apply_zero (v : Fin 2 → ℂ) : diagIGL v 0 = Complex.I * v 0 := rfl
@[simp] theorem diagIGL_apply_one (v : Fin 2 → ℂ) : diagIGL v 1 = -Complex.I * v 1 := rfl
@[simp] theorem swapIGL_apply_zero (v : Fin 2 → ℂ) : swapIGL v 0 = Complex.I * v 1 := rfl
@[simp] theorem swapIGL_apply_one (v : Fin 2 → ℂ) : swapIGL v 1 = Complex.I * v 0 := rfl

theorem val_diagIGL_complex :
    (complexLinEquivToComplexGL diagIGL).1 = mat2 Complex.I 0 0 (-Complex.I) :=
  toMatrix'_eq_mat2 _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)

theorem val_swapIGL_complex :
    (complexLinEquivToComplexGL swapIGL).1 = mat2 0 Complex.I Complex.I 0 :=
  toMatrix'_eq_mat2 _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)

theorem val_diagIGL_quat :
    (complexLinEquivToQuatUnit diagIGL).1 =
      mat2 (Quaternion.unitI : ℍ[ℝ]) 0 0 (-(Quaternion.unitI : ℍ[ℝ])) := by
  have hofI : Quaternion.ofComplex Complex.I = (Quaternion.unitI : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.ofComplex_I, Quaternion.coe_unitI]
  change (complexLinEquivToComplexGL diagIGL).1.map Quaternion.ofComplex = _
  rw [val_diagIGL_complex, mat2_map, map_zero, map_neg, hofI]

theorem val_swapIGL_quat :
    (complexLinEquivToQuatUnit swapIGL).1 =
      mat2 0 (Quaternion.unitI : ℍ[ℝ]) (Quaternion.unitI : ℍ[ℝ]) 0 := by
  have hofI : Quaternion.ofComplex Complex.I = (Quaternion.unitI : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.ofComplex_I, Quaternion.coe_unitI]
  change (complexLinEquivToComplexGL swapIGL).1.map Quaternion.ofComplex = _
  rw [val_swapIGL_complex, mat2_map, map_zero, hofI]

theorem diagIGL_mem_unitary_quat :
    (complexLinEquivToQuatUnit diagIGL).1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, val_diagIGL_quat, mat2_conjTranspose,
    mat2_mul, mat2_mul, mat2_one]
  refine ⟨mat2_ext ?_ (by simp) (by simp) ?_, mat2_ext ?_ (by simp) (by simp) ?_⟩ <;>
    (ext <;> simp)

theorem swapIGL_mem_unitary_quat :
    (complexLinEquivToQuatUnit swapIGL).1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, val_swapIGL_quat, mat2_conjTranspose,
    mat2_mul, mat2_mul, mat2_one]
  refine ⟨mat2_ext ?_ (by simp) (by simp) ?_, mat2_ext ?_ (by simp) (by simp) ?_⟩ <;>
    (ext <;> simp)

/-- Common imprimitive subgroup $H_0 = \langle \mathrm{diag}(i, -i),
\begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix} \rangle$ of Lemma `G4..G22sys`. -/
noncomputable def commonPrimSubgroup : Subgroup GL2C := Subgroup.closure {diagIGL, swapIGL}
/-- Complex matrix realization of `commonPrimSubgroup`. -/
noncomputable abbrev commonPrimSubgroupC := primGroupC commonPrimSubgroup
/-- Quaternionic-embedded realization of `commonPrimSubgroup`. -/
noncomputable abbrev commonPrimSubgroupQ := primGroupQ commonPrimSubgroup

theorem commonPrimSubgroup_def : commonPrimSubgroup = Subgroup.closure {diagIGL, swapIGL} := rfl

theorem commonPrimSubgroupQ_eq_closure :
    commonPrimSubgroupQ =
      Subgroup.closure {complexLinEquivToQuatUnit diagIGL, complexLinEquivToQuatUnit swapIGL} := by
  rw [commonPrimSubgroupQ, primGroupQ_def, commonPrimSubgroup_def, MonoidHom.map_closure,
    Set.image_pair]

private lemma gl2c_eq_of_val_eq {g₁ g₂ : GL2C}
    (h : (complexLinEquivToComplexGL g₁).1 = (complexLinEquivToComplexGL g₂).1) : g₁ = g₂ := by
  exact LinearEquiv.toLinearMap_injective (LinearMap.toMatrix'.injective h)

private lemma diagI_eq_word_G4 :
    diagIGL = ComplexReflectionGroup.zaunerMatrix⁻¹ * ComplexReflectionGroup.zaunerConjS := by
  have hinv : ComplexReflectionGroup.zaunerMatrix⁻¹ = ComplexReflectionGroup.zaunerMatrix ^ 2 := by
    apply mul_left_cancel (a := ComplexReflectionGroup.zaunerMatrix)
    rw [mul_inv_cancel, ← pow_succ', ComplexReflectionGroup.zaunerMatrix_cubed]
  rw [hinv, sq]
  refine LinearEquiv.ext fun v ↦ vec2_ext ?_ ?_ <;>
    (simp only [diagIGL_apply_zero, diagIGL_apply_one, ComplexReflectionGroup.zaunerConjS_def,
      ComplexReflectionGroup.shiftReflection_inv, mul_apply_gl2c,
      ComplexReflectionGroup.shiftReflection_apply_zero,
      ComplexReflectionGroup.shiftReflection_apply_one,
      ComplexReflectionGroup.zaunerMatrix_apply_zero,
      ComplexReflectionGroup.zaunerMatrix_apply_one]
     ring_nf
     simp only [Complex.I_sq, Complex.I_pow_three,
       ComplexReflectionGroup.cSqrt3_sq, ComplexReflectionGroup.cSqrt3_cubed]
     ring)

private lemma swapI_eq_word_G4 :
    swapIGL = ComplexReflectionGroup.zaunerMatrix * ComplexReflectionGroup.zaunerConjS *
      ComplexReflectionGroup.zaunerMatrix := by
  refine LinearEquiv.ext fun v ↦ vec2_ext ?_ ?_ <;>
    (simp only [swapIGL_apply_zero, swapIGL_apply_one, ComplexReflectionGroup.zaunerConjS_def,
      ComplexReflectionGroup.shiftReflection_inv, mul_apply_gl2c,
      ComplexReflectionGroup.shiftReflection_apply_zero,
      ComplexReflectionGroup.shiftReflection_apply_one,
      ComplexReflectionGroup.zaunerMatrix_apply_zero,
      ComplexReflectionGroup.zaunerMatrix_apply_one]
     ring_nf
     simp only [Complex.I_sq, Complex.I_pow_three,
       ComplexReflectionGroup.cSqrt3_sq, ComplexReflectionGroup.cSqrt3_cubed]
     ring)

theorem commonPrimSubgroup_le_groupG4 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG4 := by
  rw [commonPrimSubgroup_def, Subgroup.closure_le]
  have hZ : ComplexReflectionGroup.zaunerMatrix ∈ ComplexReflectionGroup.groupG4 :=
    Subgroup.subset_closure (by simp)
  have hZS : ComplexReflectionGroup.zaunerConjS ∈ ComplexReflectionGroup.groupG4 :=
    Subgroup.subset_closure (by simp)
  rintro g (rfl | rfl)
  · rw [diagI_eq_word_G4]; exact mul_mem (inv_mem hZ) hZS
  · rw [swapI_eq_word_G4]; exact mul_mem (mul_mem hZ hZS) hZ

private lemma diagI_eq_word_G8 :
    diagIGL = ComplexReflectionGroup.phaseConjF⁻¹ * ComplexReflectionGroup.phaseMatrix ^ 2 *
      ComplexReflectionGroup.phaseConjF⁻¹ := by
  have hpF_inv_mat : (complexLinEquivToComplexGL ComplexReflectionGroup.phaseConjF⁻¹).1 =
      (2⁻¹ : ℂ) • mat2 (1 + Complex.I) (1 - Complex.I) (1 - Complex.I) (1 + Complex.I) := by
    have hmul : (complexLinEquivToComplexGL ComplexReflectionGroup.phaseConjF).1 *
        ((2⁻¹ : ℂ) • mat2 (1 + Complex.I) (1 - Complex.I) (1 - Complex.I) (1 + Complex.I)) = 1 := by
      rw [val_phaseConjFC, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mat2_mul, mat2_one]
      refine mat2_ext ?_ ?_ ?_ ?_ <;>
        (simp only [Matrix.smul_apply, mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul]
         ring_nf; simp only [Complex.I_sq]; norm_num)
    calc (complexLinEquivToComplexGL ComplexReflectionGroup.phaseConjF⁻¹).1
        = (complexLinEquivToComplexGL ComplexReflectionGroup.phaseConjF⁻¹).1 *
            ((complexLinEquivToComplexGL ComplexReflectionGroup.phaseConjF).1 * _) := by
          rw [hmul, Matrix.mul_one]
      _ = ((complexLinEquivToComplexGL ComplexReflectionGroup.phaseConjF⁻¹).1 *
            (complexLinEquivToComplexGL ComplexReflectionGroup.phaseConjF).1) * _ := by
          rw [Matrix.mul_assoc]
      _ = _ := by
          rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mul]
  apply gl2c_eq_of_val_eq
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, val_diagIGL_complex, hpF_inv_mat,
    val_phaseSqC, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mat2_mul, mat2_mul]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.smul_apply, mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul]
     ring)

private lemma swapI_eq_word_G8 :
    swapIGL = ComplexReflectionGroup.phaseMatrix⁻¹ * ComplexReflectionGroup.phaseConjF ^ 2 *
      ComplexReflectionGroup.phaseMatrix⁻¹ := by
  rw [ComplexReflectionGroup.phaseConjF_sq_eq_shiftReflection]
  refine LinearEquiv.ext fun v ↦ vec2_ext ?_ ?_ <;>
    simp only [swapIGL_apply_zero, swapIGL_apply_one, mul_apply_gl2c,
      ComplexReflectionGroup.phaseMatrix_inv_apply_zero,
      ComplexReflectionGroup.phaseMatrix_inv_apply_one,
      ComplexReflectionGroup.shiftReflection_apply_zero,
      ComplexReflectionGroup.shiftReflection_apply_one]

theorem commonPrimSubgroup_le_groupG8 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG8 := by
  rw [commonPrimSubgroup_def, Subgroup.closure_le]
  have hR : ComplexReflectionGroup.phaseMatrix ∈ ComplexReflectionGroup.groupG8 :=
    Subgroup.subset_closure (by simp)
  have hpF : ComplexReflectionGroup.phaseConjF ∈ ComplexReflectionGroup.groupG8 :=
    Subgroup.subset_closure (by simp)
  rintro g (rfl | rfl)
  · rw [diagI_eq_word_G8]; exact mul_mem (mul_mem (inv_mem hpF) (pow_mem hR 2)) (inv_mem hpF)
  · rw [swapI_eq_word_G8]; exact mul_mem (mul_mem (inv_mem hR) (pow_mem hpF 2)) (inv_mem hR)

private lemma diagI_eq_word_G12 :
    diagIGL = (ComplexReflectionGroup.fourierMatrix * ComplexReflectionGroup.fourierConjZ *
      ComplexReflectionGroup.fourierMatrix * ComplexReflectionGroup.fourierConjZSq)⁻¹ := by
  rw [ComplexReflectionGroup.fourier_mul_fourierConjZ_mul_fourier_mul_fourierConjZSq,
    ComplexReflectionGroup.phaseMatrix_sq_eq_modReflection, mul_inv_rev,
    ComplexReflectionGroup.modReflection_inv]
  have h6 : (((ComplexReflectionGroup.zeta24Unit ^ 6 : ℂˣ) : ℂ)) = Complex.I := by
    rw [Units.val_pow_eq_pow_val, ComplexReflectionGroup.val_zeta24Unit,
      ComplexReflectionGroup.zeta24_pow_six]
  refine LinearEquiv.ext fun v ↦ vec2_ext ?_ ?_ <;>
    simp only [diagIGL_apply_zero, diagIGL_apply_one, mul_apply_gl2c, ← map_inv, inv_inv,
      ComplexReflectionGroup.modReflection_apply_zero,
      ComplexReflectionGroup.modReflection_apply_one,
      ComplexReflectionGroup.scalarLinearEquiv_apply, Pi.smul_apply, smul_eq_mul, h6, neg_mul]

private lemma swapI_eq_word_G12 :
    swapIGL = ComplexReflectionGroup.fourierMatrix * ComplexReflectionGroup.fourierConjZSq *
      ComplexReflectionGroup.fourierMatrix * ComplexReflectionGroup.fourierConjZ := by
  have hsq : ComplexReflectionGroup.cSqrt2⁻¹ ^ 2 = (2⁻¹ : ℂ) := by
    rw [inv_pow, ComplexReflectionGroup.cSqrt2_sq]
  have h4 : ComplexReflectionGroup.cSqrt2⁻¹ ^ 4 = (4⁻¹ : ℂ) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]; norm_num
  refine LinearEquiv.ext fun v ↦ vec2_ext ?_ ?_ <;>
    (simp only [swapIGL_apply_zero, swapIGL_apply_one, mul_apply_gl2c,
      ComplexReflectionGroup.fourierMatrix_apply_zero,
      ComplexReflectionGroup.fourierMatrix_apply_one,
      ComplexReflectionGroup.fourierConjZ_apply_zero,
      ComplexReflectionGroup.fourierConjZ_apply_one,
      ComplexReflectionGroup.fourierConjZSq_apply_zero,
      ComplexReflectionGroup.fourierConjZSq_apply_one]
     ring_nf
     simp only [Complex.I_sq, Complex.I_pow_three, h4]
     ring)

theorem commonPrimSubgroup_le_groupG12 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG12 := by
  rw [commonPrimSubgroup_def, Subgroup.closure_le]
  have hF : ComplexReflectionGroup.fourierMatrix ∈ ComplexReflectionGroup.groupG12 :=
    Subgroup.subset_closure (by simp)
  have hfZ : ComplexReflectionGroup.fourierConjZ ∈ ComplexReflectionGroup.groupG12 :=
    Subgroup.subset_closure (by simp)
  have hfZ2 : ComplexReflectionGroup.fourierConjZSq ∈ ComplexReflectionGroup.groupG12 :=
    Subgroup.subset_closure (by simp)
  rintro g (rfl | rfl)
  · rw [diagI_eq_word_G12]; exact inv_mem (mul_mem (mul_mem (mul_mem hF hfZ) hF) hfZ2)
  · rw [swapI_eq_word_G12]; exact mul_mem (mul_mem (mul_mem hF hfZ2) hF) hfZ

private lemma swapI_eq_word_G22 :
    swapIGL = ComplexReflectionGroup.phaseMatrix ^ 2 * ComplexReflectionGroup.phaseSqConjZ := by
  apply gl2c_eq_of_val_eq
  rw [map_mul, Units.val_mul, val_swapIGL_complex, val_phaseSqC, val_phaseSqConjZC, mat2_mul]
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

private lemma diagI_eq_word_G22 :
    diagIGL = ComplexReflectionGroup.phaseSqConjZ * ComplexReflectionGroup.phaseSqConjM *
      ComplexReflectionGroup.phaseMatrix ^ 2 * ComplexReflectionGroup.phaseSqConjZ *
      ComplexReflectionGroup.phaseSqConjM * ComplexReflectionGroup.phaseSqConjZ *
      ComplexReflectionGroup.phaseMatrix ^ 2 * ComplexReflectionGroup.phaseSqConjM := by
  have hI5 : Complex.I ^ 5 = Complex.I := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_add, Complex.I_pow_four, one_mul, pow_one]
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, Complex.I_pow_four, one_mul, Complex.I_sq]
  apply gl2c_eq_of_val_eq
  simp only [map_mul, Units.val_mul, val_diagIGL_complex, val_phaseSqC, val_phaseSqConjZC,
    val_phaseSqConjMC, mat2_mul]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    (simp only [mat2_00, mat2_01, mat2_10, mat2_11]
     ring_nf
     simp only [Complex.I_pow_three, Complex.I_pow_four, hI5, hI6,
       ComplexReflectionGroup.goldenRatio_sq, ComplexReflectionGroup.goldenRatio_pow_three]
     ring)

theorem commonPrimSubgroup_le_groupG22 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG22 := by
  rw [commonPrimSubgroup_def, Subgroup.closure_le]
  have hA : ComplexReflectionGroup.phaseMatrix ^ 2 ∈ ComplexReflectionGroup.groupG22 :=
    Subgroup.subset_closure (by simp)
  have hAZ : ComplexReflectionGroup.phaseSqConjZ ∈ ComplexReflectionGroup.groupG22 :=
    Subgroup.subset_closure (by simp)
  have hAM : ComplexReflectionGroup.phaseSqConjM ∈ ComplexReflectionGroup.groupG22 :=
    Subgroup.subset_closure (by simp)
  rintro g (rfl | rfl)
  · rw [diagI_eq_word_G22]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem hAZ hAM) hA) hAZ) hAM)
      hAZ) hA) hAM
  · rw [swapI_eq_word_G22]; exact mul_mem hA hAZ

private lemma swapI_eq_word_G16 :
    swapIGL = ComplexReflectionGroup.icosahedralConjR2 ^ 2 *
      ComplexReflectionGroup.icosahedralMatrix⁻¹ *
      ComplexReflectionGroup.icosahedralConjR2 *
      (ComplexReflectionGroup.icosahedralMatrix⁻¹) ^ 2 := by
  let A₀ := ComplexReflectionGroup.icosahedralCore
  let B₀ := ComplexReflectionGroup.modReflection ℂ * A₀ * ComplexReflectionGroup.modReflection ℂ
  let sc := ComplexReflectionGroup.scalarLinearEquiv ℂ (Fin 2 → ℂ)
    ComplexReflectionGroup.icosahedralScaleUnit
  have hcomm : ∀ x : GL2C, sc * x = x * sc := fun x ↦
    (ComplexReflectionGroup.commute_scalarLinearEquiv _ x).eq
  have hcomm_inv : ∀ x : GL2C, sc⁻¹ * x = x * sc⁻¹ := fun x ↦
    (ComplexReflectionGroup.commute_scalarLinearEquiv _ x).inv_left.eq
  have hM : ComplexReflectionGroup.icosahedralMatrix = sc * A₀ := rfl
  have hmR2 : ComplexReflectionGroup.icosahedralConjR2 = sc * B₀ := by
    rw [ComplexReflectionGroup.icosahedralConjR2_def,
      ComplexReflectionGroup.phaseMatrix_sq_eq_modReflection,
      ComplexReflectionGroup.modReflection_inv, hM]
    calc ComplexReflectionGroup.modReflection ℂ * (sc * A₀) *
          ComplexReflectionGroup.modReflection ℂ
        = (ComplexReflectionGroup.modReflection ℂ * sc) * A₀ *
          ComplexReflectionGroup.modReflection ℂ := by group
      _ = (sc * ComplexReflectionGroup.modReflection ℂ) * A₀ *
          ComplexReflectionGroup.modReflection ℂ := by rw [← hcomm]
      _ = sc * B₀ := by simp only [B₀]; group
  have hred : ComplexReflectionGroup.icosahedralConjR2 ^ 2 *
      ComplexReflectionGroup.icosahedralMatrix⁻¹ *
      ComplexReflectionGroup.icosahedralConjR2 *
      (ComplexReflectionGroup.icosahedralMatrix⁻¹) ^ 2 =
      B₀ * B₀ * A₀⁻¹ * B₀ * A₀⁻¹ * A₀⁻¹ := by
    let X : GL2C := B₀ * B₀ * A₀⁻¹ * B₀ * A₀⁻¹ * A₀⁻¹
    rw [hmR2, hM, sq, sq, mul_inv_rev]
    calc (sc * B₀) * (sc * B₀) * (A₀⁻¹ * sc⁻¹) * (sc * B₀) * ((A₀⁻¹ * sc⁻¹) * (A₀⁻¹ * sc⁻¹))
        = sc * (B₀ * sc) * (B₀ * A₀⁻¹) * (sc⁻¹ * sc) * (B₀ * A₀⁻¹) * (sc⁻¹ * A₀⁻¹) * sc⁻¹ := by
          group
      _ = sc * (sc * B₀) * (B₀ * A₀⁻¹) * 1 * (B₀ * A₀⁻¹) * (A₀⁻¹ * sc⁻¹) * sc⁻¹ := by
          rw [← hcomm, inv_mul_cancel, hcomm_inv]
      _ = sc * (sc * X) * (sc⁻¹ * sc⁻¹) := by simp only [X]; group
      _ = sc * (X * sc) * (sc⁻¹ * sc⁻¹) := by rw [hcomm X]
      _ = (sc * X) * (sc * sc⁻¹) * sc⁻¹ := by group
      _ = (X * sc) * 1 * sc⁻¹ := by rw [hcomm X, mul_inv_cancel]
      _ = X := by group
  rw [hred]
  apply mul_right_cancel (b := A₀ * A₀)
  have hrhs : B₀ * B₀ * A₀⁻¹ * B₀ * A₀⁻¹ * A₀⁻¹ * (A₀ * A₀) = B₀ * B₀ * A₀⁻¹ * B₀ := by group
  rw [hrhs]
  refine LinearEquiv.ext fun v ↦ vec2_ext ?_ ?_ <;>
    (simp only [B₀, A₀, mul_apply_gl2c, swapIGL_apply_zero, swapIGL_apply_one,
      ComplexReflectionGroup.icosahedralCore_apply_zero,
      ComplexReflectionGroup.icosahedralCore_apply_one,
      ComplexReflectionGroup.icosahedralCore_inv_apply_zero,
      ComplexReflectionGroup.icosahedralCore_inv_apply_one,
      ComplexReflectionGroup.modReflection_apply_zero,
      ComplexReflectionGroup.modReflection_apply_one]
     ring_nf
     simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four,
       ComplexReflectionGroup.goldenRatio_sq, ComplexReflectionGroup.goldenRatio_pow_three,
       ComplexReflectionGroup.goldenRatio_pow_four]
     ring)

private lemma diagI_eq_conj_swapI_G16 :
    diagIGL = (ComplexReflectionGroup.icosahedralMatrix ^ 2 *
      ComplexReflectionGroup.icosahedralConjR2⁻¹) * swapIGL *
      (ComplexReflectionGroup.icosahedralMatrix ^ 2 *
        ComplexReflectionGroup.icosahedralConjR2⁻¹)⁻¹ := by
  let A₀ := ComplexReflectionGroup.icosahedralCore
  let B₀ := ComplexReflectionGroup.modReflection ℂ * A₀ * ComplexReflectionGroup.modReflection ℂ
  let sc := ComplexReflectionGroup.scalarLinearEquiv ℂ (Fin 2 → ℂ)
    ComplexReflectionGroup.icosahedralScaleUnit
  have hcomm : ∀ x : GL2C, sc * x = x * sc := fun x ↦
    (ComplexReflectionGroup.commute_scalarLinearEquiv _ x).eq
  have hM : ComplexReflectionGroup.icosahedralMatrix = sc * A₀ := rfl
  have hmR2 : ComplexReflectionGroup.icosahedralConjR2 = sc * B₀ := by
    rw [ComplexReflectionGroup.icosahedralConjR2_def,
      ComplexReflectionGroup.phaseMatrix_sq_eq_modReflection,
      ComplexReflectionGroup.modReflection_inv, hM]
    calc ComplexReflectionGroup.modReflection ℂ * (sc * A₀) *
          ComplexReflectionGroup.modReflection ℂ
        = (ComplexReflectionGroup.modReflection ℂ * sc) * A₀ *
          ComplexReflectionGroup.modReflection ℂ := by group
      _ = (sc * ComplexReflectionGroup.modReflection ℂ) * A₀ *
          ComplexReflectionGroup.modReflection ℂ := by rw [← hcomm]
      _ = sc * B₀ := by simp only [B₀]; group
  have hU : ComplexReflectionGroup.icosahedralMatrix ^ 2 *
      ComplexReflectionGroup.icosahedralConjR2⁻¹ = sc * (A₀ * A₀ * B₀⁻¹) := by
    let Y : GL2C := A₀ * A₀ * B₀⁻¹
    rw [hM, hmR2, sq, mul_inv_rev]
    calc (sc * A₀) * (sc * A₀) * (B₀⁻¹ * sc⁻¹)
        = sc * (A₀ * sc) * (A₀ * B₀⁻¹) * sc⁻¹ := by group
      _ = sc * (sc * A₀) * (A₀ * B₀⁻¹) * sc⁻¹ := by rw [← hcomm]
      _ = sc * (sc * Y) * sc⁻¹ := by simp only [Y]; group
      _ = sc * (Y * sc) * sc⁻¹ := by rw [hcomm Y]
      _ = sc * Y := by group
  rw [hU, ComplexReflectionGroup.scalarLinearEquiv_mul_conj]
  apply mul_right_cancel (b := A₀ * A₀ * B₀⁻¹)
  rw [inv_mul_cancel_right]
  have hBinv : B₀⁻¹ = ComplexReflectionGroup.modReflection ℂ * A₀⁻¹ *
      ComplexReflectionGroup.modReflection ℂ := by
    simp only [B₀, mul_inv_rev, ComplexReflectionGroup.modReflection_inv]; group
  rw [hBinv]
  refine LinearEquiv.ext fun v ↦ vec2_ext ?_ ?_ <;>
    (simp only [A₀, mul_apply_gl2c, diagIGL_apply_zero, diagIGL_apply_one, swapIGL_apply_zero,
      swapIGL_apply_one, ComplexReflectionGroup.icosahedralCore_apply_zero,
      ComplexReflectionGroup.icosahedralCore_apply_one,
      ComplexReflectionGroup.icosahedralCore_inv_apply_zero,
      ComplexReflectionGroup.icosahedralCore_inv_apply_one,
      ComplexReflectionGroup.modReflection_apply_zero,
      ComplexReflectionGroup.modReflection_apply_one]
     ring_nf
     simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four,
       ComplexReflectionGroup.goldenRatio_sq, ComplexReflectionGroup.goldenRatio_pow_three]
     ring)

theorem commonPrimSubgroup_le_groupG16 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG16 := by
  rw [commonPrimSubgroup_def, Subgroup.closure_le]
  have hM : ComplexReflectionGroup.icosahedralMatrix ∈ ComplexReflectionGroup.groupG16 :=
    Subgroup.subset_closure (by simp)
  have hmR2 : ComplexReflectionGroup.icosahedralConjR2 ∈ ComplexReflectionGroup.groupG16 :=
    Subgroup.subset_closure (by simp)
  have hswap : swapIGL ∈ ComplexReflectionGroup.groupG16 := by
    rw [swapI_eq_word_G16]
    exact mul_mem (mul_mem (mul_mem (pow_mem hmR2 2) (inv_mem hM)) hmR2) (pow_mem (inv_mem hM) 2)
  rintro g (rfl | rfl)
  · rw [diagI_eq_conj_swapI_G16]
    have hU : ComplexReflectionGroup.icosahedralMatrix ^ 2 *
        ComplexReflectionGroup.icosahedralConjR2⁻¹ ∈ ComplexReflectionGroup.groupG16 :=
      mul_mem (pow_mem hM 2) (inv_mem hmR2)
    exact mul_mem (mul_mem hU hswap) (inv_mem hU)
  · exact hswap

theorem commonPrimSubgroup_le_groupG5 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG5 :=
  commonPrimSubgroup_le_groupG4.trans ComplexReflectionGroup.groupG4_le_groupG5
theorem commonPrimSubgroup_le_groupG6 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG6 :=
  commonPrimSubgroup_le_groupG4.trans ComplexReflectionGroup.groupG4_le_groupG6
theorem commonPrimSubgroup_le_groupG7 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG7 :=
  commonPrimSubgroup_le_groupG5.trans ComplexReflectionGroup.groupG5_le_groupG7
theorem commonPrimSubgroup_le_groupG9 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG9 :=
  commonPrimSubgroup_le_groupG8.trans ComplexReflectionGroup.groupG8_le_groupG9
theorem commonPrimSubgroup_le_groupG10 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG10 :=
  commonPrimSubgroup_le_groupG8.trans ComplexReflectionGroup.groupG8_le_groupG10
theorem commonPrimSubgroup_le_groupG11 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG11 :=
  commonPrimSubgroup_le_groupG9.trans ComplexReflectionGroup.groupG9_le_groupG11
theorem commonPrimSubgroup_le_groupG13 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG13 :=
  commonPrimSubgroup_le_groupG12.trans ComplexReflectionGroup.groupG12_le_groupG13
theorem commonPrimSubgroup_le_groupG14 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG14 :=
  commonPrimSubgroup_le_groupG12.trans ComplexReflectionGroup.groupG12_le_groupG14
theorem commonPrimSubgroup_le_groupG15 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG15 :=
  commonPrimSubgroup_le_groupG13.trans ComplexReflectionGroup.groupG13_le_groupG15
theorem commonPrimSubgroup_le_groupG17 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG17 :=
  commonPrimSubgroup_le_groupG16.trans ComplexReflectionGroup.groupG16_le_groupG17
theorem commonPrimSubgroup_le_groupG18 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG18 :=
  commonPrimSubgroup_le_groupG16.trans ComplexReflectionGroup.groupG16_le_groupG18
theorem commonPrimSubgroup_le_groupG19 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG19 :=
  commonPrimSubgroup_le_groupG17.trans ComplexReflectionGroup.groupG17_le_groupG19
theorem commonPrimSubgroup_le_groupG20 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG20 :=
  commonPrimSubgroup_le_groupG5.trans ComplexReflectionGroup.groupG5_le_groupG20
theorem commonPrimSubgroup_le_groupG21 : commonPrimSubgroup ≤ ComplexReflectionGroup.groupG21 :=
  commonPrimSubgroup_le_groupG20.trans ComplexReflectionGroup.groupG20_le_groupG21

end CommonSubgroup

end Papers.arxiv_2601_17075
end
