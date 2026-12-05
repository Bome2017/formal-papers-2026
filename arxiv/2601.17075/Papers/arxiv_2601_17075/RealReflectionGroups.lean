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

public import PaperLib.GroupTheory.ComplexReflectionGroup.RootReflection
public import Papers.arxiv_2601_17075.GeneralCriteria

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Systems of Imprimitivity of the Real Reflection Groups

Formalizes Section 3 and the dihedral portion of Example `leftrightmult` for the irreducible real
reflection groups $D_n$ ($n \ge 3$) of rank two:

* **Dihedral groups $D_n$ (Eq. `Dihedraldefn`)**: Real rotation $R_n$ (`dihedralRot`), reflection
  $S$ (`dihedralRefl`), and subgroups `dihedralGroupReal`, `dihedralGroupComplex`,
  `dihedralGroupQuat`, together with unitarity (`isUnitarySubgroup_dihedralGroup*`) and
  irreducibility for $n \ge 3$ (`isIrreducible_dihedralGroup*`).
* **Eqs. `DihedeqnI`, `DihedeqnII`, and `quat_sq_eq_neg_one_iff`**: Exact algebraic equivalences of
  Eq. `abcdqeqns` for $R_n$ and $S$, and $q^2 = -1 \iff |q|^2 = 1 \land \Re(q) = 0$.
* **Theorem `realreflectsystems` & Table `RealSystems-table`**: Complete classification of real,
  complex, and quaternionic systems of imprimitivity for $D_n$ ($n \ge 3$)
  (`realreflectsystems_quat`, `realreflectsystems_complex`, `realreflectsystems_real`,
  `realreflectsystems_orthSystem`), plus `isImprimitivitySystem_map_complexToQuatGL_orthSystem_iff`.
* **Complex imprimitive groups $G(n, p, 2)$ in $\mathrm{GL}_2(\mathbb{C})$, Eq. `dihedralUbasis`,
  Example `leftrightmult` (Eq. `Uscale`), and $D_n \cong_{\mathbb{C}} G(n, n, 2)$,
  $D_4 = G(2, 1, 2) \cong_{\mathbb{C}} G(4, 4, 2)$**: Conjugation of $D_n$ by $U_{\mathrm{dih}} =
  U_i$ and $V_{\mathrm{dih}}$ onto $G(n, n, 2)$, equality $D_4 = G(2, 1, 2)$, and complex conjugacy
  $G(2, 1, 2) \cong_{\mathbb{C}} G(4, 4, 2)$.

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`):
  - Section 3: Eqs. `\label{Dihedraldefn}`,
    Theorem `\label{realreflectsystems}`, Table `\label{RealSystems-table}`,
    Eq. `\label{dihedralUbasis}`, Example `\label{leftrightmult}` (Eq. `\label{Uscale}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix ComplexReflectionGroup

namespace Papers.arxiv_2601_17075

/-! ### 1. Dihedral Groups $D_n$, Unitarity, and Irreducibility -/

section DihedralGroup

/-- Trigonometric positivity helper: for $n \ge 3$, $\sin(2\pi/n) \neq 0$. -/
private lemma sin_two_pi_div_ne_zero {n : ℕ} (hn : 3 ≤ n) :
    Real.sin (2 * Real.pi / n) ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hgt : 0 < 2 * Real.pi / n := div_pos (by positivity) hn_pos
  have hlt : 2 * Real.pi / n < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have hn3 : (3 : ℝ) ≤ n := mod_cast hn
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hgt hlt).ne'

/-- Trigonometric helper: for $n \ge 3$, $\cos(2\pi/n) = 0 \iff n = 4$. -/
private lemma cos_two_pi_div_eq_zero_iff {n : ℕ} (hn : 3 ≤ n) :
    Real.cos (2 * Real.pi / n) = 0 ↔ n = 4 := by
  constructor
  · intro hcos
    by_contra hne4
    have hn_pos : (0 : ℝ) < n := by positivity
    rcases lt_or_gt_of_ne hne4 with hlt4 | hgt4
    · have hn3 : n = 3 := by omega
      subst hn3
      have hval : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
      rw [hval, Real.cos_pi_sub, Real.cos_pi_div_three] at hcos
      norm_num at hcos
    · have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hgt4
      have hlt : 2 * Real.pi / n < Real.pi / 2 := by
        rw [div_lt_div_iff₀ hn_pos (by norm_num)]
        nlinarith [Real.pi_pos]
      have hpos0 : 0 < 2 * Real.pi / n := div_pos (by positivity) hn_pos
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩).ne' hcos
  · rintro rfl
    have hval : 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
    rw [hval, Real.cos_pi_div_two]

/-- Rotation $R_n$ by $2\pi/n$ in $\mathrm{GL}_2(\mathbb{R})$ (Eq. `Dihedraldefn`). -/
noncomputable def dihedralRot (n : ℕ) : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
  unitOfUnitary
    (mat2 (Real.cos (2 * Real.pi / n)) (-Real.sin (2 * Real.pi / n))
          (Real.sin (2 * Real.pi / n)) (Real.cos (2 * Real.pi / n)))
    (by
      rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_conjTranspose, mat2_mul, mat2_mul,
        mat2_one]
      have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi / n)
      refine ⟨mat2_ext (by simp; linarith) (by simp; ring) (by simp; ring) (by simp; linarith),
              mat2_ext (by simp; linarith) (by simp; ring) (by simp; ring) (by simp; linarith)⟩)

@[simp] theorem val_dihedralRot (n : ℕ) :
    (dihedralRot n : Matrix (Fin 2) (Fin 2) ℝ) =
      mat2 (Real.cos (2 * Real.pi / n)) (-Real.sin (2 * Real.pi / n))
           (Real.sin (2 * Real.pi / n)) (Real.cos (2 * Real.pi / n)) := by rfl

theorem dihedralRot_mem_unitary (n : ℕ) :
    (dihedralRot n).1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, val_dihedralRot, mat2_conjTranspose, mat2_mul,
    mat2_mul, mat2_one]
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi / n)
  exact ⟨mat2_ext (by simp; linarith) (by simp; ring) (by simp; ring) (by simp; linarith),
         mat2_ext (by simp; linarith) (by simp; ring) (by simp; ring) (by simp; linarith)⟩

/-- Reflection $S = \mathrm{diag}(1, -1)$ in the $x$-axis in $\mathrm{GL}_2(\mathbb{R})$
(Eq. `Dihedraldefn`). -/
def dihedralRefl : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
  unitOfUnitary (mat2 1 0 0 (-1)) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_conjTranspose, mat2_mul, mat2_one]
    simp)

@[simp] theorem val_dihedralRefl :
    (dihedralRefl : Matrix (Fin 2) (Fin 2) ℝ) = mat2 1 0 0 (-1) := by rfl

@[simp] theorem dihedralRefl_mul_self : dihedralRefl * dihedralRefl = 1 :=
  Units.ext (by simp [mat2_one])

@[simp] theorem dihedralRefl_inv : dihedralRefl⁻¹ = dihedralRefl :=
  inv_eq_of_mul_eq_one_right dihedralRefl_mul_self

theorem dihedralRefl_mem_unitary :
    dihedralRefl.1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, val_dihedralRefl, mat2_conjTranspose,
    mat2_mul, mat2_one]
  simp

/-- The real dihedral reflection group $D_n = \langle R_n, S \rangle \le \mathrm{GL}_2(\mathbb{R})$
(Eq. `Dihedraldefn`). -/
noncomputable def dihedralGroupReal (n : ℕ) : Subgroup (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
  Subgroup.closure {dihedralRot n, dihedralRefl}

theorem dihedralGroupReal_def (n : ℕ) :
    dihedralGroupReal n = Subgroup.closure {dihedralRot n, dihedralRefl} := by rfl

/-- Complexified dihedral group $D_n \le \mathrm{GL}_2(\mathbb{C})$. -/
noncomputable def dihedralGroupComplex (n : ℕ) : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  (dihedralGroupReal n).map realToComplexGL

/-- Quaternionic-embedded dihedral group $D_n \le \mathrm{GL}_2(\mathbb{H})$. -/
noncomputable def dihedralGroupQuat (n : ℕ) : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  (dihedralGroupReal n).map realToQuatGL

theorem dihedralGroupComplex_eq_closure (n : ℕ) :
    dihedralGroupComplex n =
      Subgroup.closure {realToComplexGL (dihedralRot n), realToComplexGL dihedralRefl} := by
  rw [dihedralGroupComplex, dihedralGroupReal_def, MonoidHom.map_closure, Set.image_pair]

theorem dihedralGroupQuat_eq_closure (n : ℕ) :
    dihedralGroupQuat n =
      Subgroup.closure {realToQuatGL (dihedralRot n), realToQuatGL dihedralRefl} := by
  rw [dihedralGroupQuat, dihedralGroupReal_def, MonoidHom.map_closure, Set.image_pair]

theorem dihedralGroupQuat_eq_map_complexToQuatGL (n : ℕ) :
    dihedralGroupQuat n = (dihedralGroupComplex n).map complexToQuatGL := by
  rw [dihedralGroupQuat, dihedralGroupComplex, Subgroup.map_map,
    complexToQuatGL_comp_realToComplexGL]

/-- `realToComplexGL` sends orthogonal real units to unitary complex matrices. -/
private lemma realToComplexGL_mem_unitary {g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ}
    (hg : g.1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ)) :
    (realToComplexGL g).1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  have hstar : (realToComplexGL g).1ᴴ = (g.1ᴴ).map (algebraMap ℝ ℂ) := by
    apply Matrix.ext; intro i j
    simp only [Matrix.conjTranspose_apply, val_realToComplexGL, Matrix.map_apply]
    simp
  have hmul_map (A B : Matrix (Fin 2) (Fin 2) ℝ) :
      A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) = (A * B).map (algebraMap ℝ ℂ) := by
    apply Matrix.ext; intro i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hstar, val_realToComplexGL, hmul_map,
    hmul_map, unitary_conjTranspose_mul hg, unitary_mul_conjTranspose hg]
  exact ⟨mat2_ext (by simp) (by simp) (by simp) (by simp),
         mat2_ext (by simp) (by simp) (by simp) (by simp)⟩

/-- `dihedralGroupReal n` is an orthogonal (unitary) subgroup of $\mathrm{GL}_2(\mathbb{R})$. -/
theorem isUnitarySubgroup_dihedralGroupReal (n : ℕ) :
    IsUnitarySubgroup (dihedralGroupReal n) := by
  rw [dihedralGroupReal_def, isUnitarySubgroup_closure_iff]
  rintro g (rfl | rfl)
  · exact dihedralRot_mem_unitary n
  · exact dihedralRefl_mem_unitary

/-- `dihedralGroupComplex n` is a unitary subgroup of $\mathrm{GL}_2(\mathbb{C})$. -/
theorem isUnitarySubgroup_dihedralGroupComplex (n : ℕ) :
    IsUnitarySubgroup (dihedralGroupComplex n) := by
  rintro _ ⟨g, hg, rfl⟩
  exact realToComplexGL_mem_unitary (isUnitarySubgroup_dihedralGroupReal n g hg)

/-- `dihedralGroupQuat n` is a unitary subgroup of $\mathrm{GL}_2(\mathbb{H})$. -/
theorem isUnitarySubgroup_dihedralGroupQuat (n : ℕ) :
    IsUnitarySubgroup (dihedralGroupQuat n) := by
  rintro _ ⟨g, hg, rfl⟩
  exact matRealToQuat_mem_unitary (isUnitarySubgroup_dihedralGroupReal n g hg)

/-- Generic irreducibility of $\langle \iota(R_n), \iota(S) \rangle$ over any $\mathbb{R}$-division
algebra $K$ when $n \ge 3$. -/
private lemma isIrreducible_dihedral_aux {K : Type*} [DivisionRing K] [Algebra ℝ K]
    {n : ℕ} (hn : 3 ≤ n)
    {G : Subgroup (Matrix (Fin 2) (Fin 2) K)ˣ}
    {r s : (Matrix (Fin 2) (Fin 2) K)ˣ} (hr : r ∈ G) (hs : s ∈ G)
    (hr_val : r.1 = (dihedralRot n).1.map (algebraMap ℝ K))
    (hs_val : s.1 = dihedralRefl.1.map (algebraMap ℝ K)) :
    IsIrreducible G := by
  intro V hV
  by_cases hbot : V = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have htwo_ne : (algebraMap ℝ K 2) ≠ 0 := fun h ↦
    (by norm_num : (2 : ℝ) ≠ 0) ((algebraMap ℝ K).injective (h.trans (map_zero _).symm))
  have hsin_ne : algebraMap ℝ K (Real.sin (2 * Real.pi / n)) ≠ 0 := fun h ↦
    sin_two_pi_div_ne_zero hn ((algebraMap ℝ K).injective (h.trans (map_zero _).symm))
  have hS_act : ∀ w ∈ V, ![w 0, -w 1] ∈ V := fun w hw ↦ by
    have h := hV s hs ⟨w, hw, rfl⟩
    simpa [hs_val, val_dihedralRefl] using h
  have hR_act : ∀ w ∈ V,
      ![algebraMap ℝ K (Real.cos (2 * Real.pi / n)) * w 0 -
          algebraMap ℝ K (Real.sin (2 * Real.pi / n)) * w 1,
        algebraMap ℝ K (Real.sin (2 * Real.pi / n)) * w 0 +
          algebraMap ℝ K (Real.cos (2 * Real.pi / n)) * w 1] ∈ V := fun w hw ↦ by
    have h := hV r hr ⟨w, hw, rfl⟩
    simpa [hr_val, val_dihedralRot, sub_eq_add_neg, neg_mul] using h
  have hproj0 : ∀ w ∈ V, ![w 0, 0] ∈ V := fun w hw ↦ by
    have hadd := V.add_mem hw (hS_act w hw)
    have hsc : MulOpposite.op (algebraMap ℝ K 2)⁻¹ • (w + ![w 0, -w 1]) = ![w 0, 0] := by
      refine vec2_ext ?_ ?_
      · simp only [Pi.smul_apply, Pi.add_apply, Matrix.cons_val_zero,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        have h2 : w 0 + w 0 = w 0 * algebraMap ℝ K 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one, mul_add, mul_one]
        rw [h2, mul_assoc, mul_inv_cancel₀ htwo_ne, mul_one]
      · simp only [Pi.smul_apply, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          add_neg_cancel, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_mul]
    exact hsc ▸ V.smul_mem _ hadd
  have hproj1 : ∀ w ∈ V, ![0, w 1] ∈ V := fun w hw ↦ by
    have hsub := V.sub_mem hw (hproj0 w hw)
    convert hsub using 1
    exact vec2_ext (by simp) (by simp)
  have he0_top : (![1, 0] : Fin 2 → K) ∈ V → V = ⊤ := fun he0 ↦ by
    have hre0 := hR_act ![1, 0] he0
    have hp1 := hproj1 _ hre0
    have he1 : (![0, 1] : Fin 2 → K) ∈ V := by
      have hsc : MulOpposite.op (algebraMap ℝ K (Real.sin (2 * Real.pi / n)))⁻¹ •
          (![0, algebraMap ℝ K (Real.sin (2 * Real.pi / n)) * 1 +
                algebraMap ℝ K (Real.cos (2 * Real.pi / n)) * 0] : Fin 2 → K) = ![0, 1] :=
        vec2_ext (by simp) (by simp [mul_inv_cancel₀ hsin_ne])
      exact hsc ▸ V.smul_mem _ hp1
    rw [eq_top_iff]; intro x _
    have hx : x = MulOpposite.op (x 0) • (![1, 0] : Fin 2 → K) +
        MulOpposite.op (x 1) • (![0, 1] : Fin 2 → K) :=
      vec2_ext (by simp) (by simp)
    rw [hx]; exact V.add_mem (V.smul_mem _ he0) (V.smul_mem _ he1)
  by_cases hv0_z : v 0 ≠ 0
  · apply he0_top
    have hp0 := hproj0 v hv
    have hsc : MulOpposite.op (v 0)⁻¹ • (![v 0, 0] : Fin 2 → K) = ![1, 0] :=
      vec2_ext (by simp [hv0_z]) (by simp)
    exact hsc ▸ V.smul_mem _ hp0
  · push Not at hv0_z
    have hv1_ne : v 1 ≠ 0 := fun h ↦ hv0 (vec2_ext hv0_z h)
    have he1 : (![0, 1] : Fin 2 → K) ∈ V := by
      have hp1 := hproj1 v hv
      have hsc : MulOpposite.op (v 1)⁻¹ • (![0, v 1] : Fin 2 → K) = ![0, 1] :=
        vec2_ext (by simp) (by simp [hv1_ne])
      exact hsc ▸ V.smul_mem _ hp1
    apply he0_top
    have hre1 := hR_act ![0, 1] he1
    have hp0 := hproj0 _ hre1
    have hsc : MulOpposite.op (-algebraMap ℝ K (Real.sin (2 * Real.pi / n)))⁻¹ •
        (![algebraMap ℝ K (Real.cos (2 * Real.pi / n)) * 0 -
           algebraMap ℝ K (Real.sin (2 * Real.pi / n)) * 1, 0] : Fin 2 → K) = ![1, 0] := by
      refine vec2_ext ?_ (by simp)
      simp only [Matrix.cons_val_zero, mul_zero, mul_one, zero_sub, Pi.smul_apply,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      exact mul_inv_cancel₀ (neg_ne_zero.mpr hsin_ne)
    exact hsc ▸ V.smul_mem _ hp0

/-- For $n \ge 3$, `dihedralGroupReal n` is irreducible over $\mathbb{R}$. -/
theorem isIrreducible_dihedralGroupReal {n : ℕ} (hn : 3 ≤ n) :
    IsIrreducible (dihedralGroupReal n) :=
  isIrreducible_dihedral_aux hn
    (r := dihedralRot n) (s := dihedralRefl)
    (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp))
    (by simp) (by simp)

/-- For $n \ge 3$, `dihedralGroupComplex n` is irreducible over $\mathbb{C}$. -/
theorem isIrreducible_dihedralGroupComplex {n : ℕ} (hn : 3 ≤ n) :
    IsIrreducible (dihedralGroupComplex n) :=
  isIrreducible_dihedral_aux hn
    (r := realToComplexGL (dihedralRot n)) (s := realToComplexGL dihedralRefl)
    ⟨dihedralRot n, Subgroup.subset_closure (by simp), rfl⟩
    ⟨dihedralRefl, Subgroup.subset_closure (by simp), rfl⟩
    rfl rfl

/-- For $n \ge 3$, `dihedralGroupQuat n` is irreducible over $\mathbb{H}$. -/
theorem isIrreducible_dihedralGroupQuat {n : ℕ} (hn : 3 ≤ n) :
    IsIrreducible (dihedralGroupQuat n) :=
  isIrreducible_dihedral_aux hn
    (r := realToQuatGL (dihedralRot n)) (s := realToQuatGL dihedralRefl)
    ⟨dihedralRot n, Subgroup.subset_closure (by simp), rfl⟩
    ⟨dihedralRefl, Subgroup.subset_closure (by simp), rfl⟩
    rfl rfl

end DihedralGroup

/-! ### 2. Equations `DihedeqnI`, `DihedeqnII`, and Theorem `realreflectsystems` -/

section RealReflectSystems

/-- A quaternion satisfies $q^2 = -1$ if and only if $|q|^2 = 1$ and $\Re(q) = 0$. -/
theorem quat_sq_eq_neg_one_iff (q : ℍ[ℝ]) :
    q * q = -1 ↔ Quaternion.normSq q = 1 ∧ q.re = 0 := by
  have hns : Quaternion.normSq q =
      q.re * q.re + q.imI * q.imI + q.imJ * q.imJ + q.imK * q.imK := by
    simp [Quaternion.normSq_def', sq]
  constructor
  · intro hsq
    have hre := congrArg QuaternionAlgebra.re hsq
    have himI := congrArg QuaternionAlgebra.imI hsq
    have himJ := congrArg QuaternionAlgebra.imJ hsq
    have himK := congrArg QuaternionAlgebra.imK hsq
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_neg, Quaternion.re_one, Quaternion.imI_neg, Quaternion.imI_one,
      Quaternion.imJ_neg, Quaternion.imJ_one, Quaternion.imK_neg, Quaternion.imK_one,
      neg_zero] at hre himI himJ himK
    have hre0 : q.re = 0 := by
      by_contra hne
      have hi : q.imI = 0 :=
        (mul_eq_zero.mp (show (2 * q.re) * q.imI = 0 by linear_combination himI)).resolve_left
          (mul_ne_zero two_ne_zero hne)
      have hj : q.imJ = 0 :=
        (mul_eq_zero.mp (show (2 * q.re) * q.imJ = 0 by linear_combination himJ)).resolve_left
          (mul_ne_zero two_ne_zero hne)
      have hk : q.imK = 0 :=
        (mul_eq_zero.mp (show (2 * q.re) * q.imK = 0 by linear_combination himK)).resolve_left
          (mul_ne_zero two_ne_zero hne)
      rw [hi, hj, hk] at hre
      have hpos : 0 ≤ q.re * q.re := mul_self_nonneg q.re
      linarith
    refine ⟨?_, hre0⟩
    rw [hns]
    linear_combination -hre + 2 * hre0 * q.re
  · rintro ⟨hnq, hre⟩
    ext
    · simp only [Quaternion.re_mul, hre, zero_mul, zero_sub, Quaternion.re_neg, Quaternion.re_one]
      rw [hns, hre] at hnq; linear_combination -hnq
    · simp [hre]; ring
    · simp [hre]; ring
    · simp [hre]; ring

/-- Helper avoiding unification unfolding of `realToQuatGL` when rewriting with
`unitary_preserves_orthSystem_iff`. -/
private lemma realToQuatGL_preserves_orthSystem_iff (q : ℍ[ℝ])
    {g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ} (hg : g.1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ)) :
    (∀ V ∈ orthSystem q, V.map (mulVecRightLinear ℍ[ℝ] (realToQuatGL g).1) ∈ orthSystem q) ↔
      (((g.1 0 0 : ℝ) : ℍ[ℝ]) + ((g.1 0 1 : ℝ) : ℍ[ℝ]) * q +
          star q * ((g.1 1 0 : ℝ) : ℍ[ℝ]) + star q * ((g.1 1 1 : ℝ) : ℍ[ℝ]) * q = 0 ∨
       q * ((g.1 0 0 : ℝ) : ℍ[ℝ]) + q * ((g.1 0 1 : ℝ) : ℍ[ℝ]) * q -
          ((g.1 1 0 : ℝ) : ℍ[ℝ]) - ((g.1 1 1 : ℝ) : ℍ[ℝ]) * q = 0) := by
  let h : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ := realToQuatGL g
  have hh : h.1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := matRealToQuat_mem_unitary hg
  have heq := unitary_preserves_orthSystem_iff q hh
  have hm (i j : Fin 2) : h.1 i j = ((g.1 i j : ℝ) : ℍ[ℝ]) := rfl
  rw [hm 0 0, hm 0 1, hm 1 0, hm 1 1] at heq
  exact heq

/-- **Eq. `DihedeqnI`**: The preservation condition of `abcdq-lemma` for the rotation $R_n$ reduces
to $c_n(1 + |q|^2) + s_n(\overline{q} - q) = 0$ or $s_n(q^2 + 1) = 0$. -/
theorem dihedEqnI_iff (n : ℕ) (q : ℍ[ℝ]) :
    (∀ V ∈ orthSystem q, V.map (mulVecRightLinear ℍ[ℝ] (realToQuatGL (dihedralRot n)).1) ∈
      orthSystem q) ↔
      Real.cos (2 * Real.pi / n) • (1 + (↑(Quaternion.normSq q) : ℍ[ℝ])) +
        Real.sin (2 * Real.pi / n) • (star q - q) = 0 ∨
      Real.sin (2 * Real.pi / n) • (q * q + 1) = 0 := by
  rw [realToQuatGL_preserves_orthSystem_iff q (dihedralRot_mem_unitary n)]
  simp only [val_dihedralRot, mat2_00, mat2_01, mat2_10, mat2_11]
  let c : ℝ := Real.cos (2 * Real.pi / n)
  let s : ℝ := Real.sin (2 * Real.pi / n)
  change ((c : ℍ[ℝ]) + ((-s : ℝ) : ℍ[ℝ]) * q + star q * (s : ℍ[ℝ]) +
      star q * (c : ℍ[ℝ]) * q = 0 ∨
    q * (c : ℍ[ℝ]) + q * ((-s : ℝ) : ℍ[ℝ]) * q - (s : ℍ[ℝ]) - (c : ℍ[ℝ]) * q = 0) ↔
    c • (1 + (↑(Quaternion.normSq q) : ℍ[ℝ])) + s • (star q - q) = 0 ∨
    s • (q * q + 1) = 0
  have hcomm (r : ℝ) (x : ℍ[ℝ]) : x * (r : ℍ[ℝ]) = (r : ℍ[ℝ]) * x :=
    (Algebra.commutes r x).symm
  have h1 : (c : ℍ[ℝ]) + ((-s : ℝ) : ℍ[ℝ]) * q + star q * (s : ℍ[ℝ]) +
      star q * (c : ℍ[ℝ]) * q =
      c • (1 + (↑(Quaternion.normSq q) : ℍ[ℝ])) + s • (star q - q) := by
    rw [show star q * (c : ℍ[ℝ]) * q = (c : ℍ[ℝ]) * (star q * q) by
      rw [hcomm c (star q), mul_assoc], Quaternion.star_mul_self]
    ext <;> simp <;> ring
  have h2 : q * (c : ℍ[ℝ]) + q * ((-s : ℝ) : ℍ[ℝ]) * q - (s : ℍ[ℝ]) - (c : ℍ[ℝ]) * q =
      -(s • (q * q + 1)) := by
    rw [hcomm c q, show q * ((-s : ℝ) : ℍ[ℝ]) * q = ((-s : ℝ) : ℍ[ℝ]) * (q * q) by
      rw [hcomm (-s) q, mul_assoc]]
    ext <;> simp; ring
  rw [h1, h2, neg_eq_zero]

/-- **Eq. `DihedeqnII`**: The preservation condition of `abcdq-lemma` for the reflection $S$ reduces
to $|q|^2 = 1$ or $q = 0$. -/
theorem dihedEqnII_iff (q : ℍ[ℝ]) :
    (∀ V ∈ orthSystem q, V.map (mulVecRightLinear ℍ[ℝ] (realToQuatGL dihedralRefl).1) ∈
      orthSystem q) ↔
      Quaternion.normSq q = 1 ∨ q = 0 := by
  rw [realToQuatGL_preserves_orthSystem_iff q dihedralRefl_mem_unitary]
  simp only [val_dihedralRefl, mat2_00, mat2_01, mat2_10, mat2_11,
    Quaternion.coe_one, Quaternion.coe_zero, Quaternion.coe_neg, zero_mul, add_zero, mul_zero,
    mul_one, mul_neg, neg_mul, sub_zero, sub_neg_eq_add]
  rw [show (1 : ℍ[ℝ]) + -(star q * q) = 1 - (↑(Quaternion.normSq q) : ℍ[ℝ]) by
    rw [Quaternion.star_mul_self, sub_eq_add_neg]]
  constructor
  · rintro (h1 | h2)
    · left
      have hre := congrArg QuaternionAlgebra.re h1
      simp at hre; linarith
    · right
      ext
      · simpa using congrArg QuaternionAlgebra.re h2
      · simpa using congrArg QuaternionAlgebra.imI h2
      · simpa using congrArg QuaternionAlgebra.imJ h2
      · simpa using congrArg QuaternionAlgebra.imK h2
  · rintro (h1 | rfl)
    · left; rw [h1]; simp
    · right; simp

/-- **Theorem (`realreflectsystems`, parameterized `orthSystem q` form)**: For $n \ge 3$ and
$q \in \mathbb{H}$, `orthSystem q` is a system of imprimitivity for $D_n$ if and only if one of
the three disjoint cases (a), (b), (c) of Theorem `realreflectsystems` holds. -/
theorem realreflectsystems_orthSystem {n : ℕ} (hn : 3 ≤ n) (q : ℍ[ℝ]) :
    IsImprimitivitySystem (dihedralGroupQuat n) (orthSystem q) ↔
      (n = 4 ∧ (q = 0 ∨ q = 1 ∨ q = -1)) ∨
      (q = (Quaternion.unitI : ℍ[ℝ]) ∨ q = -(Quaternion.unitI : ℍ[ℝ])) ∨
      (Quaternion.normSq q = 1 ∧ q.re = 0 ∧ (q.imJ ≠ 0 ∨ q.imK ≠ 0)) := by
  have hsys : IsImprimitivitySystem (dihedralGroupQuat n) (orthSystem q) ↔
      (∀ V ∈ orthSystem q, V.map (mulVecRightLinear ℍ[ℝ] (realToQuatGL (dihedralRot n)).1) ∈
        orthSystem q) ∧
      (∀ V ∈ orthSystem q, V.map (mulVecRightLinear ℍ[ℝ] (realToQuatGL dihedralRefl).1) ∈
        orthSystem q) := by
    rw [dihedralGroupQuat_eq_closure, isImprimitivitySystem_closure_iff]
    simp [(isOrthogonalSystem_orthSystem_quat q).isDecomposition]
  rw [hsys, dihedEqnI_iff, dihedEqnII_iff]
  have hsn : Real.sin (2 * Real.pi / n) ≠ 0 := sin_two_pi_div_ne_zero hn
  have hcos4 : Real.cos (2 * Real.pi / ((4 : ℕ) : ℝ)) = 0 :=
    (cos_two_pi_div_eq_zero_iff (by norm_num)).mpr rfl
  have hcore : ((Real.cos (2 * Real.pi / n) • (1 + (↑(Quaternion.normSq q) : ℍ[ℝ])) +
        Real.sin (2 * Real.pi / n) • (star q - q) = 0 ∨
      Real.sin (2 * Real.pi / n) • (q * q + 1) = 0) ∧
      (Quaternion.normSq q = 1 ∨ q = 0)) ↔
      (n = 4 ∧ (q = 0 ∨ q = 1 ∨ q = -1)) ∨ (Quaternion.normSq q = 1 ∧ q.re = 0) := by
    constructor
    · rintro ⟨(hI1 | hI2), (hnq1 | rfl)⟩
      · have hre := congrArg QuaternionAlgebra.re hI1
        simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_one, Quaternion.re_coe,
          Quaternion.re_sub, Quaternion.re_star, sub_self, smul_eq_mul, mul_zero, add_zero,
          Quaternion.re_zero, hnq1] at hre
        have hcos0 : Real.cos (2 * Real.pi / n) = 0 := by linarith
        have hn4 : n = 4 := (cos_two_pi_div_eq_zero_iff hn).mp hcos0
        rw [hcos0, zero_smul, zero_add, smul_eq_zero] at hI1
        have hst : star q = q := sub_eq_zero.mp (hI1.resolve_left hsn)
        have hi : q.imI = 0 := by have h := congrArg QuaternionAlgebra.imI hst; simp at h; linarith
        have hj : q.imJ = 0 := by have h := congrArg QuaternionAlgebra.imJ hst; simp at h; linarith
        have hk : q.imK = 0 := by have h := congrArg QuaternionAlgebra.imK hst; simp at h; linarith
        have hre_sq : q.re * q.re = 1 := by
          simpa [Quaternion.normSq_def', hi, hj, hk, sq] using hnq1
        left; refine ⟨hn4, Or.inr ?_⟩
        rcases mul_self_eq_one_iff.mp hre_sq with h1 | hm1
        · left; ext <;> simp [h1, hi, hj, hk]
        · right; ext <;> simp [hm1, hi, hj, hk]
      · have hre := congrArg QuaternionAlgebra.re hI1
        simp only [map_zero, Quaternion.coe_zero, add_zero, star_zero, sub_self, smul_zero,
          Quaternion.re_smul, Quaternion.re_one, smul_eq_mul, mul_one, Quaternion.re_zero] at hre
        exact Or.inl ⟨(cos_two_pi_div_eq_zero_iff hn).mp hre, Or.inl rfl⟩
      · right
        have hq2 : q * q = -1 :=
          eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hI2).resolve_left hsn)
        exact (quat_sq_eq_neg_one_iff q).mp hq2
      · exfalso
        have h10 : (1 : ℍ[ℝ]) = 0 := by
          simpa using (smul_eq_zero.mp hI2).resolve_left hsn
        exact one_ne_zero h10
    · rintro (⟨rfl, (rfl | rfl | rfl)⟩ | ⟨hnq1, hre0⟩)
      · refine ⟨Or.inl ?_, Or.inr rfl⟩
        rw [hcos4]; simp
      · refine ⟨Or.inl ?_, Or.inl (by simp)⟩
        rw [hcos4]; simp
      · refine ⟨Or.inl ?_, Or.inl (by simp)⟩
        rw [hcos4]; simp
      · refine ⟨Or.inr ?_, Or.inl hnq1⟩
        have hq2 : q * q = -1 := (quat_sq_eq_neg_one_iff q).mpr ⟨hnq1, hre0⟩
        rw [hq2, neg_add_cancel, smul_zero]
  rw [hcore]
  constructor
  · rintro (h4 | ⟨hnq1, hre0⟩)
    · exact Or.inl h4
    · by_cases hjk : q.imJ = 0 ∧ q.imK = 0
      · right; left
        have hi_sq : q.imI * q.imI = 1 := by
          simpa [Quaternion.normSq_def', hre0, hjk.1, hjk.2, sq] using hnq1
        rcases mul_self_eq_one_iff.mp hi_sq with hi1 | him1
        · left; ext <;> simp [hre0, hi1, hjk.1, hjk.2]
        · right; ext <;> simp [hre0, him1, hjk.1, hjk.2]
      · right; right
        push Not at hjk
        exact ⟨hnq1, hre0, if hj : q.imJ = 0 then Or.inr (hjk hj) else Or.inl hj⟩
  · rintro (h4 | (rfl | rfl) | ⟨hnq1, hre0, _⟩)
    · exact Or.inl h4
    · exact Or.inr ⟨by simp [Quaternion.normSq_def'], by simp⟩
    · exact Or.inr ⟨by simp [Quaternion.normSq_def'], by simp⟩
    · exact Or.inr ⟨hnq1, hre0⟩

/-- **Theorem (`realreflectsystems`, all decompositions over $\mathbb{H}$)**: Complete
classification of all quaternionic systems of imprimitivity of $D_n$ ($n \ge 3$). -/
theorem realreflectsystems_quat {n : ℕ} (hn : 3 ≤ n)
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem (dihedralGroupQuat n) S ↔
      (n = 4 ∧ (S = orthSystem (0 : ℍ[ℝ]) ∨ S = orthSystem (1 : ℍ[ℝ]))) ∨
      S = orthSystem (Quaternion.unitI : ℍ[ℝ]) ∨
      (∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ q.re = 0 ∧ (q.imJ ≠ 0 ∨ q.imK ≠ 0) ∧
        S = orthSystem q) := by
  constructor
  · intro hS
    have horth := isOrthogonalSystem_of_isIrreducible_unitary_quat
      (isUnitarySubgroup_dihedralGroupQuat n) (isIrreducible_dihedralGroupQuat hn) hS
    obtain ⟨q, _, rfl⟩ := doublecountinprop_quat.1 S horth
    rcases (realreflectsystems_orthSystem hn q).mp hS with
      ⟨rfl, (rfl | rfl | rfl)⟩ | (rfl | rfl) | ⟨hnq1, hre0, hjk⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · left; refine ⟨rfl, Or.inr ?_⟩
      exact (orthSystem_eq_iff_quat (-1) 1).mpr (Or.inr (by simp))
    · exact Or.inr (Or.inl rfl)
    · right; left
      exact (orthSystem_eq_iff_quat (-(Quaternion.unitI : ℍ[ℝ])) (Quaternion.unitI : ℍ[ℝ])).mpr
        (Or.inr (by ext <;> simp))
    · exact Or.inr (Or.inr ⟨q, hnq1, hre0, hjk, rfl⟩)
  · rintro (⟨rfl, (rfl | rfl)⟩ | rfl | ⟨q, hnq1, hre0, hjk, rfl⟩)
    · exact (realreflectsystems_orthSystem hn 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact (realreflectsystems_orthSystem hn 1).mpr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
    · exact (realreflectsystems_orthSystem hn _).mpr (Or.inr (Or.inl (Or.inl rfl)))
    · exact (realreflectsystems_orthSystem hn q).mpr (Or.inr (Or.inr ⟨hnq1, hre0, hjk⟩))

/-- Generic `abcdq`-type criterion over any real star division algebra $K$ ($\mathbb{R}$ or
$\mathbb{C}$). -/
private lemma unitary_preserves_orthSystem_field_iff {K : Type*} [Field K] [StarRing K]
    [Algebra ℝ K]
    (hnorm : K → ℝ) (hnorm_nonneg : ∀ x, 0 ≤ hnorm x)
    (hnorm_star_mul : ∀ x, star x * x = algebraMap ℝ K (hnorm x))
    (hstar_alg : ∀ r : ℝ, star (algebraMap ℝ K r) = algebraMap ℝ K r)
    (z : K) {g : (Matrix (Fin 2) (Fin 2) K)ˣ}
    (hg : g.1 ∈ unitary (Matrix (Fin 2) (Fin 2) K)) :
    (∀ V ∈ orthSystem z, V.map (mulVecRightLinear K g.1) ∈ orthSystem z) ↔
      (g.1 0 0 + g.1 0 1 * z + star z * g.1 1 0 + star z * g.1 1 1 * z = 0 ∨
       z * g.1 0 0 + z * g.1 0 1 * z - g.1 1 0 - g.1 1 1 * z = 0) := by
  have hpos : 0 < 1 + hnorm z := by linarith [hnorm_nonneg z]
  let c : ℝ := (Real.sqrt (1 + hnorm z))⁻¹
  have hc_real : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hpos)
  have hc_ne : algebraMap ℝ K c ≠ 0 := fun h ↦
    hc_real ((algebraMap ℝ K).injective (h.trans (map_zero _).symm))
  let Uz_mat : Matrix (Fin 2) (Fin 2) K := algebraMap ℝ K c • mat2 1 (star z) z (-1)
  have hUz_sq : Uz_mat * Uz_mat = 1 := by
    have hcsq : algebraMap ℝ K c * algebraMap ℝ K c = algebraMap ℝ K ((1 + hnorm z)⁻¹) := by
      rw [← map_mul, ← mul_inv, Real.mul_self_sqrt hpos.le]
    have hinv : algebraMap ℝ K ((1 + hnorm z)⁻¹) * (1 + algebraMap ℝ K (hnorm z)) = 1 := by
      rw [← map_one (algebraMap ℝ K), ← map_add, ← map_mul, inv_mul_cancel₀ hpos.ne']
    simp only [Uz_mat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcsq, mat2_mul, mat2_one]
    refine mat2_ext ?_ ?_ ?_ ?_
    · simp only [mat2_00, Matrix.smul_apply, mul_one, hnorm_star_mul, smul_eq_mul, hinv]
    · simp only [mat2_01, Matrix.smul_apply, one_mul, mul_neg, mul_one, add_neg_cancel, smul_zero]
    · simp only [mat2_10, Matrix.smul_apply, mul_one, neg_mul, one_mul, add_neg_cancel, smul_zero]
    · simp only [mat2_11, Matrix.smul_apply, mul_neg, mul_one, neg_neg, mul_comm z (star z),
        hnorm_star_mul, smul_eq_mul, add_comm _ (1 : K), hinv]
  have hUz_herm : Uz_matᴴ = Uz_mat := by
    simp only [Uz_mat, mat2_smul, mat2_conjTranspose]
    exact mat2_ext (by simp [hstar_alg]) (by simp [hstar_alg])
      (by simp [hstar_alg]) (by simp [hstar_alg])
  have hUz_unit : Uz_mat ∈ unitary (Matrix (Fin 2) (Fin 2) K) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hUz_herm, hUz_sq]; exact ⟨rfl, rfl⟩
  let Uz : (Matrix (Fin 2) (Fin 2) K)ˣ := unitOfUnitary Uz_mat hUz_unit
  have hUz_inv : Uz⁻¹ = Uz := Units.ext (by change Uz_matᴴ = Uz_mat; exact hUz_herm)
  have himg : (fun V ↦ V.map (mulVecRightLinear K Uz.1)) '' orthSystem (0 : K) =
      orthSystem z := by
    have h0 : (Kᵐᵒᵖ ∙ (![1, 0] : Fin 2 → K)).map (mulVecRightLinear K Uz.1) =
        Kᵐᵒᵖ ∙ (![1, z] : Fin 2 → K) := by
      rw [Submodule.map_span, Set.image_singleton]
      have hv : mulVecRightLinear K Uz.1 ![1, 0] =
          MulOpposite.op (algebraMap ℝ K c) • (![1, z] : Fin 2 → K) := by
        change Uz_mat *ᵥ ![1, 0] = MulOpposite.op (algebraMap ℝ K c) • (![1, z] : Fin 2 → K)
        refine vec2_ext ?_ ?_ <;>
          (simp only [Uz_mat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mat2_mulVec,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      rw [hv]
      exact Submodule.span_singleton_smul_eq
        (IsUnit.mk0 _ fun h ↦ hc_ne (congrArg MulOpposite.unop h)) _
    have h1 : (Kᵐᵒᵖ ∙ (![0, 1] : Fin 2 → K)).map (mulVecRightLinear K Uz.1) =
        Kᵐᵒᵖ ∙ (![-star z, 1] : Fin 2 → K) := by
      rw [Submodule.map_span, Set.image_singleton]
      have hv : mulVecRightLinear K Uz.1 ![0, 1] =
          MulOpposite.op (-algebraMap ℝ K c) • (![-star z, 1] : Fin 2 → K) := by
        change Uz_mat *ᵥ ![0, 1] = MulOpposite.op (-algebraMap ℝ K c) • (![-star z, 1] : Fin 2 → K)
        refine vec2_ext ?_ ?_ <;>
          (simp only [Uz_mat, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mat2_mulVec,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      rw [hv]
      exact Submodule.span_singleton_smul_eq
        (IsUnit.mk0 _ fun h ↦ hc_ne (neg_eq_zero.mp (congrArg MulOpposite.unop h))) _
    rw [orthSystem_zero, orthSystem_def, Set.image_pair, h0, h1]
  have hconj := isImprimitivitySystem_conj_iff Uz (Subgroup.zpowers (Uz⁻¹ * g * Uz))
    (orthSystem (0 : K))
  rw [himg, MonoidHom.map_zpowers] at hconj
  have hcz : (MulAut.conj Uz).toMonoidHom (Uz⁻¹ * g * Uz) = g := by
    simp [MulAut.conj_apply, mul_assoc]
  rw [hcz, Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure,
    isImprimitivitySystem_closure_iff, isImprimitivitySystem_closure_iff] at hconj
  have h1z : (1 : K) + star z * z ≠ 0 := by
    rw [hnorm_star_mul, ← map_one (algebraMap ℝ K), ← map_add]
    exact fun h ↦ hpos.ne' ((algebraMap ℝ K).injective (h.trans (map_zero _).symm))
  have hdec0 : IsDecomposition K (orthSystem (0 : K)) :=
    (isOrthogonalSystem_orthSystem (0 : K) (by simp) (by simp)).isDecomposition
  have hdecZ : IsDecomposition K (orthSystem z) :=
    (isOrthogonalSystem_orthSystem z h1z (by rwa [mul_comm])).isDecomposition
  have hconj' : (∀ V ∈ orthSystem z, V.map (mulVecRightLinear K g.1) ∈ orthSystem z) ↔
      (∀ V ∈ orthSystem (0 : K),
        V.map (mulVecRightLinear K (Uz⁻¹ * g * Uz).1) ∈ orthSystem (0 : K)) := by
    simpa [hdec0, hdecZ] using hconj
  rw [hconj', preserves_orthSystem_zero_iff_isMonomialMatrix]
  have hgu : (Uz⁻¹ * g * Uz).1 ∈ unitary (Matrix (Fin 2) (Fin 2) K) := by
    rw [Units.val_mul, Units.val_mul, hUz_inv]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hUz_unit hg) hUz_unit
  rw [isMonomialMatrix_of_unitary_iff hgu]
  have hprod (a b d e : K) :
      Uz_mat * mat2 a b d e * Uz_mat =
        (algebraMap ℝ K c * algebraMap ℝ K c) •
          ((mat2 1 (star z) z (-1) * mat2 a b d e) * mat2 1 (star z) z (-1)) := by
    change (algebraMap ℝ K c • mat2 1 (star z) z (-1)) * mat2 a b d e *
        (algebraMap ℝ K c • mat2 1 (star z) z (-1)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hval : (Uz⁻¹ * g * Uz).1 =
      Uz_mat * mat2 (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) * Uz_mat := by
    rw [Units.val_mul, Units.val_mul, hUz_inv, ← eq_mat2 g.1]; rfl
  rw [hval, hprod, mat2_mul, mat2_mul]
  have hc2_ne : algebraMap ℝ K c * algebraMap ℝ K c ≠ 0 := mul_ne_zero hc_ne hc_ne
  simp only [Matrix.smul_apply, mat2_00, mat2_10, smul_eq_mul, mul_eq_zero, hc2_ne, false_or]
  exact or_congr ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Bridge helper: for $z \in \mathbb{C}$, `orthSystem z` is a complex system of imprimitivity for a
unitary subgroup $G \le \mathrm{GL}_2(\mathbb{C})$ iff `orthSystem (Quaternion.ofComplex z)` is a
quaternionic system of imprimitivity for `G.map complexToQuatGL`. -/
theorem isImprimitivitySystem_map_complexToQuatGL_orthSystem_iff
    {G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ} (hU : IsUnitarySubgroup G) (z : ℂ) :
    IsImprimitivitySystem (G.map complexToQuatGL) (orthSystem (Quaternion.ofComplex z)) ↔
      IsImprimitivitySystem G (orthSystem z) := by
  have hdecC : IsDecomposition ℂ (orthSystem z) :=
    (isOrthogonalSystem_orthSystem_complex z).isDecomposition
  have hdecH : IsDecomposition ℍ[ℝ] (orthSystem (Quaternion.ofComplex z)) :=
    (isOrthogonalSystem_orthSystem_quat _).isDecomposition
  rw [isImprimitivitySystem_iff, isImprimitivitySystem_iff]
  simp only [hdecC, hdecH, true_and, Subgroup.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall_congr' fun g ↦ imp_congr_right fun hg ↦ ?_
  let h : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ := complexToQuatGL g
  have hh : h.1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :=
    matComplexToQuat_mem_unitary (hU g hg)
  change (∀ V ∈ orthSystem (Quaternion.ofComplex z),
      V.map (mulVecRightLinear ℍ[ℝ] h.1) ∈ orthSystem (Quaternion.ofComplex z)) ↔ _
  rw [unitary_preserves_orthSystem_iff _ hh,
    unitary_preserves_orthSystem_field_iff Complex.normSq Complex.normSq_nonneg
      (fun x ↦ by rw [mul_comm, Complex.star_def, Complex.mul_conj]; rfl) (fun _ ↦ by simp) z
      (hU g hg)]
  have hmap_entry (i j : Fin 2) : h.1 i j = Quaternion.ofComplex (g.1 i j) := rfl
  simp only [hmap_entry, star_ofComplex, ← map_mul, ← map_add, ← map_sub]
  have hinj : ∀ w : ℂ, Quaternion.ofComplex w = 0 ↔ w = 0 := fun w ↦
    ⟨fun h ↦ Quaternion.ofComplex.injective (h.trans (map_zero _).symm), fun h ↦ by simp [h]⟩
  rw [hinj, hinj]

/-- **Table `RealSystems-table` (complex column)**: Complete classification of complex systems of
imprimitivity of $D_n$ ($n \ge 3$). -/
theorem realreflectsystems_complex {n : ℕ} (hn : 3 ≤ n)
    (S : Set (Submodule ℂᵐᵒᵖ (Fin 2 → ℂ))) :
    IsImprimitivitySystem (dihedralGroupComplex n) S ↔
      S = orthSystem Complex.I ∨
      (n = 4 ∧ (S = orthSystem (0 : ℂ) ∨ S = orthSystem (1 : ℂ))) := by
  have hofI : Quaternion.ofComplex Complex.I = (Quaternion.unitI : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.ofComplex_I, Quaternion.coe_unitI]
  have hiff : ∀ z : ℂ,
      IsImprimitivitySystem (dihedralGroupQuat n) (orthSystem (Quaternion.ofComplex z)) ↔
        IsImprimitivitySystem (dihedralGroupComplex n) (orthSystem z) := fun z ↦ by
    rw [dihedralGroupQuat_eq_map_complexToQuatGL]
    exact isImprimitivitySystem_map_complexToQuatGL_orthSystem_iff
      (isUnitarySubgroup_dihedralGroupComplex n) z
  constructor
  · intro hS
    have horth := isOrthogonalSystem_of_isIrreducible_unitary_complex
      (isUnitarySubgroup_dihedralGroupComplex n) (isIrreducible_dihedralGroupComplex hn) hS
    obtain ⟨z, _, rfl⟩ := doublecountinprop_complex.1 S horth
    have hquat := (hiff z).mpr hS
    rcases (realreflectsystems_orthSystem hn (Quaternion.ofComplex z)).mp hquat with
      ⟨rfl, (hz0 | hz1 | hzm1)⟩ | (hzI | hzmI) | ⟨_, _, hjk⟩
    · right; refine ⟨rfl, Or.inl ?_⟩
      have : z = 0 := Quaternion.ofComplex.injective (hz0.trans (map_zero _).symm)
      rw [this]
    · right; refine ⟨rfl, Or.inr ?_⟩
      have : z = 1 := Quaternion.ofComplex.injective (hz1.trans (map_one _).symm)
      rw [this]
    · right; refine ⟨rfl, Or.inr ?_⟩
      have hneg1 : Quaternion.ofComplex (-1) = -1 := by rw [map_neg, map_one]
      have : z = -1 := Quaternion.ofComplex.injective (hzm1.trans hneg1.symm)
      rw [this]
      exact (doublecountinprop_complex.2.1 (-1) 1).mpr (Or.inr (by simp))
    · left
      have : z = Complex.I := Quaternion.ofComplex.injective (hzI.trans hofI.symm)
      rw [this]
    · left
      have hnegI : Quaternion.ofComplex (-Complex.I) = -(Quaternion.unitI : ℍ[ℝ]) := by
        rw [map_neg, hofI]
      have : z = -Complex.I := Quaternion.ofComplex.injective (hzmI.trans hnegI.symm)
      rw [this]
      exact (doublecountinprop_complex.2.1 (-Complex.I) Complex.I).mpr (Or.inr (by simp))
    · exfalso
      simp [Quaternion.coe_ofComplex, Quaternion.coeComplex] at hjk
  · rintro (rfl | ⟨rfl, (rfl | rfl)⟩)
    · rw [← hiff Complex.I, hofI]
      exact (realreflectsystems_orthSystem hn _).mpr (Or.inr (Or.inl (Or.inl rfl)))
    · rw [← hiff 0, map_zero]
      exact (realreflectsystems_orthSystem hn 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · rw [← hiff 1, map_one]
      exact (realreflectsystems_orthSystem hn 1).mpr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)

/-- **Table `RealSystems-table` (real column)**: Complete classification of real systems of
imprimitivity of $D_n$ ($n \ge 3$). Only $D_4$ is imprimitive over $\mathbb{R}$ (with two systems
`orthSystem 0` and `orthSystem 1`), while $D_n$ for $n \ge 3, n \neq 4$ is primitive over
$\mathbb{R}$. -/
theorem realreflectsystems_real {n : ℕ} (hn : 3 ≤ n)
    (S : Set (Submodule ℝᵐᵒᵖ (Fin 2 → ℝ))) :
    IsImprimitivitySystem (dihedralGroupReal n) S ↔
      n = 4 ∧ (S = orthSystem (0 : ℝ) ∨ S = orthSystem (1 : ℝ)) := by
  have hsingle (r : ℝ) (g : (Matrix (Fin 2) (Fin 2) ℝ)ˣ)
      (hg : g.1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℝ)) :
      (∀ V ∈ orthSystem r, V.map (mulVecRightLinear ℝ g.1) ∈ orthSystem r) ↔
      (∀ V ∈ orthSystem (r : ℍ[ℝ]),
        V.map (mulVecRightLinear ℍ[ℝ] (realToQuatGL g).1) ∈ orthSystem (r : ℍ[ℝ])) := by
    rw [unitary_preserves_orthSystem_field_iff (fun x ↦ x * x) mul_self_nonneg
        (fun _ ↦ by simp) (fun _ ↦ by simp) r hg,
      realToQuatGL_preserves_orthSystem_iff (r : ℍ[ℝ]) hg, star_trivial, Quaternion.star_coe]
    have h1 : (((g.1 0 0 : ℝ) : ℍ[ℝ]) + ((g.1 0 1 : ℝ) : ℍ[ℝ]) * (r : ℍ[ℝ]) +
        (r : ℍ[ℝ]) * ((g.1 1 0 : ℝ) : ℍ[ℝ]) +
        (r : ℍ[ℝ]) * ((g.1 1 1 : ℝ) : ℍ[ℝ]) * (r : ℍ[ℝ]) = 0) ↔
        g.1 0 0 + g.1 0 1 * r + r * g.1 1 0 + r * g.1 1 1 * r = 0 := by
      constructor
      · intro h; simpa using congrArg QuaternionAlgebra.re h
      · intro h; ext <;> simp [h]
    have h2 : ((r : ℍ[ℝ]) * ((g.1 0 0 : ℝ) : ℍ[ℝ]) +
        (r : ℍ[ℝ]) * ((g.1 0 1 : ℝ) : ℍ[ℝ]) * (r : ℍ[ℝ]) -
        ((g.1 1 0 : ℝ) : ℍ[ℝ]) - ((g.1 1 1 : ℝ) : ℍ[ℝ]) * (r : ℍ[ℝ]) = 0) ↔
        r * g.1 0 0 + r * g.1 0 1 * r - g.1 1 0 - g.1 1 1 * r = 0 := by
      constructor
      · intro h; simpa using congrArg QuaternionAlgebra.re h
      · intro h; ext <;> simp [h]
    rw [h1, h2]
  have hreal_iff (r : ℝ) :
      IsImprimitivitySystem (dihedralGroupReal n) (orthSystem r) ↔
        IsImprimitivitySystem (dihedralGroupQuat n) (orthSystem (r : ℍ[ℝ])) := by
    have hdecR : IsDecomposition ℝ (orthSystem r) :=
      (isOrthogonalSystem_orthSystem_real r).isDecomposition
    have hdecH : IsDecomposition ℍ[ℝ] (orthSystem (r : ℍ[ℝ])) :=
      (isOrthogonalSystem_orthSystem_quat (r : ℍ[ℝ])).isDecomposition
    rw [dihedralGroupReal_def, dihedralGroupQuat_eq_closure,
      isImprimitivitySystem_closure_iff, isImprimitivitySystem_closure_iff]
    simp only [hdecR, hdecH, true_and, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    rw [hsingle r (dihedralRot n) (dihedralRot_mem_unitary n),
        hsingle r dihedralRefl dihedralRefl_mem_unitary]
  constructor
  · intro hS
    have horth := isOrthogonalSystem_of_isIrreducible_unitary_real
      (isUnitarySubgroup_dihedralGroupReal n) (isIrreducible_dihedralGroupReal hn) hS
    obtain ⟨r, _, rfl⟩ := doublecountinprop_real.1 S horth
    rcases (realreflectsystems_orthSystem hn (r : ℍ[ℝ])).mp ((hreal_iff r).mp hS) with
      ⟨rfl, (hr0 | hr1 | hrm1)⟩ | (hrI | hrmI) | ⟨_, _, hjk⟩
    · refine ⟨rfl, Or.inl ?_⟩
      have : r = 0 := by simpa using congrArg QuaternionAlgebra.re hr0
      rw [this]
    · refine ⟨rfl, Or.inr ?_⟩
      have : r = 1 := by simpa using congrArg QuaternionAlgebra.re hr1
      rw [this]
    · refine ⟨rfl, Or.inr ?_⟩
      have : r = -1 := by simpa using congrArg QuaternionAlgebra.re hrm1
      rw [this]
      exact (doublecountinprop_real.2.1 (-1) 1).mpr (Or.inr (by ring))
    · exfalso; have := congrArg QuaternionAlgebra.imI hrI; simp at this
    · exfalso; have := congrArg QuaternionAlgebra.imI hrmI; simp at this
    · exfalso; simp at hjk
  · rintro ⟨rfl, (rfl | rfl)⟩
    · rw [hreal_iff 0, Quaternion.coe_zero]
      exact (realreflectsystems_orthSystem hn 0).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · rw [hreal_iff 1, Quaternion.coe_one]
      exact (realreflectsystems_orthSystem hn 1).mpr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)

end RealReflectSystems

/-! ### 3. Complex Imprimitive Group $G(n, p, 2)$ in $\mathrm{GL}_2(\mathbb{C})$,
Eq. `dihedralUbasis`, Eq. `Uscale`, and $D_n \cong_{\mathbb{C}} G(n, n, 2)$ -/

section DihedralConjugacy

/-- Complex $n$-th root of unity $\omega_n = \cos(2\pi/n) + i \sin(2\pi/n) \in
\mathrm{unitary}(\mathbb{C})$. -/
noncomputable def rootOfUnityC (n : ℕ) : unitary ℂ :=
  ⟨⟨Real.cos (2 * Real.pi / n), Real.sin (2 * Real.pi / n)⟩, by
    rw [Unitary.mem_iff]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi / n)
    refine ⟨?_, ?_⟩ <;> (apply Complex.ext <;> simp <;> linarith)⟩

@[simp] theorem coe_rootOfUnityC (n : ℕ) :
    (rootOfUnityC n : ℂ) = ⟨Real.cos (2 * Real.pi / n), Real.sin (2 * Real.pi / n)⟩ := by rfl

theorem ofComplex_rootOfUnityC (n : ℕ) :
    Quaternion.ofComplex (rootOfUnityC n : ℂ) = (rootOfUnity n : ℍ[ℝ]) := by
  ext <;> simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]

theorem rootOfUnityC_eq_primRootComplex (n : ℕ) :
    (rootOfUnityC n : ℂ) = ComplexReflectionGroup.primRootComplex n := by
  have hexp : ComplexReflectionGroup.primRootComplex n =
      Complex.exp (((2 * Real.pi / n : ℝ) : ℂ) * Complex.I) := by
    change Complex.exp (2 * Real.pi * Complex.I / n) = _
    congr 1; push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, coe_rootOfUnityC]
  apply Complex.ext
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Complex type-1 monomial reflection
$M_b = \begin{pmatrix} 0 & b \\ \overline{b} & 0 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{C})$. -/
def swapReflC (b : unitary ℂ) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  unitOfUnitary (mat2 0 (b : ℂ) (star (b : ℂ)) 0) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_conjTranspose, mat2_mul, mat2_mul,
      mat2_one]
    exact ⟨mat2_ext (by simpa using b.2.2) (by simp) (by simp) (by simpa using b.2.1),
           mat2_ext (by simpa using b.2.2) (by simp) (by simp) (by simpa using b.2.1)⟩)

@[simp] theorem val_swapReflC (b : unitary ℂ) :
    (swapReflC b : Matrix (Fin 2) (Fin 2) ℂ) = mat2 0 (b : ℂ) (star (b : ℂ)) 0 := by rfl

theorem swapReflC_mem_unitary (b : unitary ℂ) :
    (swapReflC b).1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, val_swapReflC, mat2_conjTranspose, mat2_mul,
    mat2_mul, mat2_one]
  exact ⟨mat2_ext (by simpa using b.2.2) (by simp) (by simp) (by simpa using b.2.1),
         mat2_ext (by simpa using b.2.2) (by simp) (by simp) (by simpa using b.2.1)⟩

/-- Complex type-2 diagonal monomial reflection $D_h = \begin{pmatrix} h & 0 \\ 0 & 1 \end{pmatrix}
\in \mathrm{GL}_2(\mathbb{C})$. -/
def diagReflC (h : unitary ℂ) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  unitOfUnitary (mat2 (h : ℂ) 0 0 1) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_conjTranspose, mat2_mul, mat2_mul,
      mat2_one]
    exact ⟨mat2_ext (by simpa using h.2.1) (by simp) (by simp) (by simp),
           mat2_ext (by simpa using h.2.2) (by simp) (by simp) (by simp)⟩)

@[simp] theorem val_diagReflC (h : unitary ℂ) :
    (diagReflC h : Matrix (Fin 2) (Fin 2) ℂ) = mat2 (h : ℂ) 0 0 1 := by rfl

theorem diagReflC_mem_unitary (h : unitary ℂ) :
    (diagReflC h).1 ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, val_diagReflC, mat2_conjTranspose, mat2_mul,
    mat2_mul, mat2_one]
  exact ⟨mat2_ext (by simpa using h.2.1) (by simp) (by simp) (by simp),
         mat2_ext (by simpa using h.2.2) (by simp) (by simp) (by simp)⟩

/-- The imprimitive complex reflection group $G(n, p, 2)$ in $\mathrm{GL}_2(\mathbb{C})$ generated
by $M_1, M_{\omega_n}, D_{\omega_n^p}$ (Eq. `Gnp2defn`). -/
noncomputable def complexImprimitiveGroupC (n p : ℕ) : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  Subgroup.closure {swapReflC 1, swapReflC (rootOfUnityC n), diagReflC (rootOfUnityC n ^ p)}

theorem complexImprimitiveGroupC_def (n p : ℕ) :
    complexImprimitiveGroupC n p =
      Subgroup.closure {swapReflC 1, swapReflC (rootOfUnityC n), diagReflC (rootOfUnityC n ^ p)} :=
  rfl

/-- Mapping `complexImprimitiveGroupC n p` along `complexToQuatGL` yields
`complexImprimitiveGroup n p`. -/
theorem map_complexToQuatGL_complexImprimitiveGroupC (n p : ℕ) :
    (complexImprimitiveGroupC n p).map complexToQuatGL = complexImprimitiveGroup n p := by
  rw [complexImprimitiveGroupC_def, MonoidHom.map_closure, complexImprimitiveGroup_def,
    imprimitiveReflGroup_def]
  congr 1
  have h1 : complexToQuatGL (swapReflC 1) = swapRefl 1 :=
    Units.ext (by simp [val_swapReflC, val_swapRefl])
  have hw : complexToQuatGL (swapReflC (rootOfUnityC n)) = swapRefl (rootOfUnity n) := by
    apply Units.ext
    rw [val_complexToQuatGL, val_swapReflC, mat2_map, map_zero, ← star_ofComplex,
      ofComplex_rootOfUnityC, val_swapRefl]
  have hd : complexToQuatGL (diagReflC (rootOfUnityC n ^ p)) = diagRefl (rootOfUnity n ^ p) := by
    apply Units.ext
    have hpow : Quaternion.ofComplex ((rootOfUnityC n ^ p : unitary ℂ) : ℂ) =
        ((rootOfUnity n ^ p : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
      rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, map_pow, ofComplex_rootOfUnityC]
    rw [val_complexToQuatGL, val_diagReflC, mat2_map, map_zero, map_one, hpow, val_diagRefl]
  ext g
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
    exists_eq_left, Set.mem_union, h1, hw, hd]
  tauto

/-- Helper: `(↑((Real.sqrt 2)⁻¹) : ℂ) * (↑((Real.sqrt 2)⁻¹) : ℂ) = (2⁻¹ : ℂ)`. -/
private lemma csqrt2_inv_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The self-adjoint unitary change-of-basis matrix
$U_{\mathrm{dih}} = U_i = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & -i \\ i & -1 \end{pmatrix} \in
\mathrm{GL}_2(\mathbb{C})$ corresponding to Eq. `Uqdefn` at $q = i$ (see Eq. `dihedralUbasis`). -/
noncomputable def dihedralBasisU : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  unitOfUnitary ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 (-Complex.I) Complex.I (-1)) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_smul, mat2_conjTranspose]
    have hstar : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp
    have hprod : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 (-Complex.I) Complex.I (-1)) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 (-Complex.I) Complex.I (-1)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, csqrt2_inv_mul_self, mat2_mul, mat2_one]
      refine mat2_ext (by simp; norm_num) (by simp) (by simp) (by simp; norm_num)
    simpa [hstar, mat2_smul] using And.intro hprod hprod)

@[simp] theorem val_dihedralBasisU :
    (dihedralBasisU : Matrix (Fin 2) (Fin 2) ℂ) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 (-Complex.I) Complex.I (-1)) := by rfl

@[simp] theorem dihedralBasisU_inv : dihedralBasisU⁻¹ = dihedralBasisU := by
  apply Units.ext
  change ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 (-Complex.I) Complex.I (-1))ᴴ =
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 (-Complex.I) Complex.I (-1))
  rw [mat2_smul, mat2_conjTranspose]
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

/-- `complexToQuatGL dihedralBasisU` coincides with `orthBasisUnit Quaternion.unitI`. -/
theorem complexToQuatGL_dihedralBasisU :
    complexToQuatGL dihedralBasisU = orthBasisUnit (Quaternion.unitI : ℍ[ℝ]) := by
  apply Units.ext
  have hnormI : Quaternion.normSq (Quaternion.unitI : ℍ[ℝ]) = 1 := by simp [Quaternion.normSq_def']
  have hofR (r : ℝ) : Quaternion.ofComplex (r : ℂ) = (r : ℍ[ℝ]) := by
    ext <;> simp
  have hofI : Quaternion.ofComplex Complex.I = (Quaternion.unitI : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.ofComplex_I, Quaternion.coe_unitI]
  rw [val_complexToQuatGL, val_dihedralBasisU, val_orthBasisUnit, orthBasisMat_def, hnormI,
    show (1 : ℝ) + 1 = 2 by norm_num]
  generalize (Real.sqrt 2)⁻¹ = c
  rw [mat2_smul, mat2_map, mat2_smul]
  simp only [smul_eq_mul, map_mul, map_one, map_neg, hofR, hofI]
  exact mat2_ext (by ext <;> simp) (by ext <;> simp) (by ext <;> simp) (by ext <;> simp)

/-- **Eq. `dihedralUbasis` (rotation)**:
$U_{\mathrm{dih}}^{-1} R_n U_{\mathrm{dih}} = \mathrm{diag}(\overline{\omega_n}, \omega_n)$. -/
theorem dihedralUbasis_rot (n : ℕ) :
    (dihedralBasisU⁻¹ * realToComplexGL (dihedralRot n) * dihedralBasisU).1 =
      mat2 (star (rootOfUnityC n : ℂ)) 0 0 (rootOfUnityC n : ℂ) := by
  let cr : ℝ := Real.cos (2 * Real.pi / n)
  let sr : ℝ := Real.sin (2 * Real.pi / n)
  have hrotC : (realToComplexGL (dihedralRot n)).1 =
      mat2 (cr : ℂ) (-(sr : ℂ)) (sr : ℂ) (cr : ℂ) := by
    rw [val_realToComplexGL, val_dihedralRot, mat2_map]
    exact mat2_ext rfl (by simp [sr]) rfl rfl
  have hroot : (rootOfUnityC n : ℂ) = ⟨cr, sr⟩ := rfl
  rw [Units.val_mul, Units.val_mul, dihedralBasisU_inv, val_dihedralBasisU, hrotC, hroot,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    csqrt2_inv_mul_self, mat2_mul, mat2_mul]
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    (apply Complex.ext <;> simp <;> ring)

/-- **Eq. `dihedralUbasis` (reflection)**:
$U_{\mathrm{dih}}^{-1} S U_{\mathrm{dih}} = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
theorem dihedralUbasis_refl :
    (dihedralBasisU⁻¹ * realToComplexGL dihedralRefl * dihedralBasisU).1 =
      mat2 0 (-Complex.I) Complex.I 0 := by
  have hreflC : (realToComplexGL dihedralRefl).1 = mat2 1 0 0 (-1) := by
    simp [val_dihedralRefl]
  rw [Units.val_mul, Units.val_mul, dihedralBasisU_inv, val_dihedralBasisU, hreflC,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    csqrt2_inv_mul_self, mat2_mul, mat2_mul]
  refine mat2_ext (by simp) ?_ ?_ (by simp)
  · apply Complex.ext
    · simp
    · simp; norm_num
  · apply Complex.ext
    · simp
    · simp; norm_num

/-- **Example `leftrightmult` (reflection powers)**:
$U_{\mathrm{dih}}^{-1} (S R_n^k) U_{\mathrm{dih}} = \begin{pmatrix} 0 & -i \omega_n^k \\
i \overline{\omega_n}^k & 0 \end{pmatrix}$. -/
theorem dihedralUbasis_refl_mul_rot_pow (n k : ℕ) :
    (dihedralBasisU⁻¹ * realToComplexGL (dihedralRefl * dihedralRot n ^ k) * dihedralBasisU).1 =
      mat2 0 (-Complex.I * (rootOfUnityC n : ℂ) ^ k)
           (Complex.I * star (rootOfUnityC n : ℂ) ^ k) 0 := by
  have hU_sq : dihedralBasisU * dihedralBasisU = 1 := by
    nth_rw 1 [← dihedralBasisU_inv]; exact inv_mul_cancel dihedralBasisU
  have hrot_pow : ∀ j : ℕ,
      (dihedralBasisU⁻¹ * realToComplexGL (dihedralRot n) ^ j * dihedralBasisU).1 =
        mat2 (star (rootOfUnityC n : ℂ) ^ j) 0 0 ((rootOfUnityC n : ℂ) ^ j) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, mul_one, inv_mul_cancel, Units.val_one, pow_zero, pow_zero, mat2_one]
    | succ j ih =>
      have hmul : dihedralBasisU⁻¹ * realToComplexGL (dihedralRot n) ^ (j + 1) * dihedralBasisU =
          (dihedralBasisU⁻¹ * realToComplexGL (dihedralRot n) ^ j * dihedralBasisU) *
          (dihedralBasisU⁻¹ * realToComplexGL (dihedralRot n) * dihedralBasisU) := by
        rw [pow_succ, dihedralBasisU_inv]
        calc dihedralBasisU * (realToComplexGL (dihedralRot n) ^ j *
              realToComplexGL (dihedralRot n)) * dihedralBasisU
            = dihedralBasisU * realToComplexGL (dihedralRot n) ^ j *
                (dihedralBasisU * dihedralBasisU) *
                realToComplexGL (dihedralRot n) * dihedralBasisU := by
              rw [hU_sq, mul_one]; simp [mul_assoc]
          _ = (dihedralBasisU * realToComplexGL (dihedralRot n) ^ j * dihedralBasisU) *
              (dihedralBasisU * realToComplexGL (dihedralRot n) * dihedralBasisU) := by
              simp [mul_assoc]
      rw [hmul, Units.val_mul, ih, dihedralUbasis_rot, mat2_mul]
      simp [pow_succ]
  have hsplit : dihedralBasisU⁻¹ * realToComplexGL (dihedralRefl * dihedralRot n ^ k) *
      dihedralBasisU =
      (dihedralBasisU⁻¹ * realToComplexGL dihedralRefl * dihedralBasisU) *
      (dihedralBasisU⁻¹ * realToComplexGL (dihedralRot n) ^ k * dihedralBasisU) := by
    rw [map_mul, map_pow, dihedralBasisU_inv]
    calc dihedralBasisU * (realToComplexGL dihedralRefl *
          realToComplexGL (dihedralRot n) ^ k) * dihedralBasisU
        = dihedralBasisU * realToComplexGL dihedralRefl *
            (dihedralBasisU * dihedralBasisU) *
            realToComplexGL (dihedralRot n) ^ k * dihedralBasisU := by
          rw [hU_sq, mul_one]; simp [mul_assoc]
      _ = (dihedralBasisU * realToComplexGL dihedralRefl * dihedralBasisU) *
          (dihedralBasisU * realToComplexGL (dihedralRot n) ^ k * dihedralBasisU) := by
          simp [mul_assoc]
  rw [hsplit, Units.val_mul, dihedralUbasis_refl, hrot_pow k, mat2_mul]
  simp

/-- Also record the alternate symmetric unitary matrix
$U_{\mathrm{sym}} = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & i \\ i & 1 \end{pmatrix}$ used in
Example `G442conjexample` (line 1096). -/
noncomputable def symBasisI : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  unitOfUnitary ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 Complex.I Complex.I 1) (by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, mat2_smul, mat2_conjTranspose]
    have hstar : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp
    have h1 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 (-Complex.I) (-Complex.I) 1) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 Complex.I Complex.I 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, csqrt2_inv_mul_self, mat2_mul, mat2_one]
      exact mat2_ext (by simp; norm_num) (by simp) (by simp) (by simp; norm_num)
    have h2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 Complex.I Complex.I 1) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 (-Complex.I) (-Complex.I) 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, csqrt2_inv_mul_self, mat2_mul, mat2_one]
      exact mat2_ext (by simp; norm_num) (by simp) (by simp) (by simp; norm_num)
    simpa [hstar, mat2_smul] using And.intro h1 h2)

@[simp] theorem val_symBasisI :
    (symBasisI : Matrix (Fin 2) (Fin 2) ℂ) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 Complex.I Complex.I 1) := by rfl

theorem val_inv_symBasisI :
    (symBasisI⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ).1 =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 (-Complex.I) (-Complex.I) 1) := by
  change ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 1 Complex.I Complex.I 1)ᴴ = _
  rw [mat2_smul, mat2_conjTranspose, mat2_smul]
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

/-- The scaled unitary change-of-basis matrix
$V_{\mathrm{dih}} = U_{\mathrm{dih}} \mathrm{diag}(-i, 1) = \frac{1}{\sqrt{2}}
\begin{pmatrix} -i & -i \\ 1 & -1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{C})$ from
Eq. `Uscale` (line 948). -/
noncomputable def dihedralScaleV : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  dihedralBasisU * diagReflC ⟨-Complex.I, by simp [Unitary.mem_iff]⟩

theorem val_dihedralScaleV :
    (dihedralScaleV : Matrix (Fin 2) (Fin 2) ℂ) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • mat2 (-Complex.I) (-Complex.I) 1 (-1)) := by
  simp only [dihedralScaleV, Units.val_mul, val_dihedralBasisU, val_diagReflC, Matrix.smul_mul,
    mat2_mul]
  refine congrArg _ (mat2_ext (by simp) (by simp) (by simp) (by simp))

/-- **Eq. `Uscale` (first generator)**: $V_{\mathrm{dih}}^{-1} S V_{\mathrm{dih}} = M_1$. -/
theorem dihedralScaleV_refl :
    dihedralScaleV⁻¹ * realToComplexGL dihedralRefl * dihedralScaleV = swapReflC 1 := by
  apply Units.ext
  have hinv : (diagReflC ⟨-Complex.I, by simp [Unitary.mem_iff]⟩)⁻¹.1 =
      mat2 Complex.I 0 0 1 := by
    rw [unitary_inv_val (diagReflC_mem_unitary _), val_diagReflC, mat2_conjTranspose]
    simp
  have hcalc : dihedralScaleV⁻¹ * realToComplexGL dihedralRefl * dihedralScaleV =
      (diagReflC ⟨-Complex.I, by simp [Unitary.mem_iff]⟩)⁻¹ *
      (dihedralBasisU⁻¹ * realToComplexGL dihedralRefl * dihedralBasisU) *
      diagReflC ⟨-Complex.I, by simp [Unitary.mem_iff]⟩ := by
    simp [dihedralScaleV, mul_assoc]
  rw [hcalc, Units.val_mul, Units.val_mul, hinv, dihedralUbasis_refl, val_diagReflC, mat2_mul,
    mat2_mul, val_swapReflC]
  exact mat2_ext (by simp) (by simp) (by simp) (by simp)

/-- **Eq. `Uscale` (second generator)**: $V_{\mathrm{dih}}^{-1} (S R_n) V_{\mathrm{dih}} =
M_{\omega_n}$. -/
theorem dihedralScaleV_refl_mul_rot (n : ℕ) :
    dihedralScaleV⁻¹ * realToComplexGL (dihedralRefl * dihedralRot n) * dihedralScaleV =
      swapReflC (rootOfUnityC n) := by
  apply Units.ext
  have hinv : (diagReflC ⟨-Complex.I, by simp [Unitary.mem_iff]⟩)⁻¹.1 =
      mat2 Complex.I 0 0 1 := by
    rw [unitary_inv_val (diagReflC_mem_unitary _), val_diagReflC, mat2_conjTranspose]
    simp
  have hcalc : dihedralScaleV⁻¹ * realToComplexGL (dihedralRefl * dihedralRot n) * dihedralScaleV =
      (diagReflC ⟨-Complex.I, by simp [Unitary.mem_iff]⟩)⁻¹ *
      (dihedralBasisU⁻¹ * realToComplexGL (dihedralRefl * dihedralRot n ^ 1) * dihedralBasisU) *
      diagReflC ⟨-Complex.I, by simp [Unitary.mem_iff]⟩ := by
    simp [dihedralScaleV, mul_assoc]
  rw [hcalc, Units.val_mul, Units.val_mul, hinv, dihedralUbasis_refl_mul_rot_pow n 1, val_diagReflC,
    mat2_mul, mat2_mul, val_swapReflC, pow_one, pow_one]
  refine mat2_ext (by simp) ?_ ?_ (by simp)
  · simp only [mat2_01, zero_mul, add_zero, mul_one]
    rw [← mul_assoc]; simp
  · simp only [mat2_10, zero_mul, zero_add, one_mul, mul_zero, add_zero]
    calc Complex.I * star (rootOfUnityC n : ℂ) * (-Complex.I)
        = (Complex.I * (-Complex.I)) * star (rootOfUnityC n : ℂ) := by ring
      _ = star (rootOfUnityC n : ℂ) := by simp

/-- **Example `leftrightmult`**: $\omega_n^n = 1$ in `unitary ℂ`, so $D_{\omega_n^n} = I_2$. -/
theorem rootOfUnityC_pow_self (n : ℕ) : rootOfUnityC n ^ n = 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · apply Subtype.ext
    rw [SubmonoidClass.coe_pow, rootOfUnityC_eq_primRootComplex,
      (ComplexReflectionGroup.isPrimitiveRoot_primRootComplex hn).pow_eq_one, Submonoid.coe_one]

/-- **Conjugacy $D_n \cong_{\mathbb{C}} G(n, n, 2)$**: Over $\mathbb{C}$, the dihedral group $D_n$
is conjugate via $V_{\mathrm{dih}}^{-1}$ to the Shephard–Todd imprimitive reflection group
$G(n, n, 2)$. -/
theorem areConjugate_dihedralGroupComplex_complexImprimitiveGroupC (n : ℕ) :
    AreConjugate ℂ (dihedralGroupComplex n) (complexImprimitiveGroupC n n) := by
  refine ⟨dihedralScaleV⁻¹, ?_⟩
  have hgenD : dihedralGroupReal n =
      Subgroup.closure {dihedralRefl, dihedralRefl * dihedralRot n} := by
    rw [dihedralGroupReal_def]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · have hs : dihedralRefl ∈ Subgroup.closure {dihedralRefl, dihedralRefl * dihedralRot n} :=
          Subgroup.subset_closure (by simp)
        have hsr : dihedralRefl * dihedralRot n ∈
            Subgroup.closure {dihedralRefl, dihedralRefl * dihedralRot n} :=
          Subgroup.subset_closure (by simp)
        have hmul := Subgroup.mul_mem _ hs hsr
        simpa [← mul_assoc, dihedralRefl_mul_self] using hmul
      · exact Subgroup.subset_closure (by simp)
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))
  have hgenG : complexImprimitiveGroupC n n =
      Subgroup.closure {swapReflC 1, swapReflC (rootOfUnityC n)} := by
    rw [complexImprimitiveGroupC_def, rootOfUnityC_pow_self]
    have hd1 : diagReflC 1 = 1 := Units.ext (by simp [mat2_one])
    rw [hd1]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.one_mem _
    · exact Subgroup.closure_mono (by intro x hx; simp at hx ⊢; tauto)
  rw [dihedralGroupComplex, hgenD, MonoidHom.map_closure, Set.image_pair, MonoidHom.map_closure,
    Set.image_pair, hgenG]
  congr 1
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, dihedralScaleV_refl,
    dihedralScaleV_refl_mul_rot]

/-- Quaternionic corollary: $D_n \cong_{\mathbb{H}} G(n, n, 2)$. -/
theorem areConjugate_dihedralGroupQuat_complexImprimitiveGroup (n : ℕ) :
    AreConjugate ℍ[ℝ] (dihedralGroupQuat n) (complexImprimitiveGroup n n) := by
  obtain ⟨U, hU⟩ := areConjugate_dihedralGroupComplex_complexImprimitiveGroupC n
  refine ⟨complexToQuatGL U, ?_⟩
  rw [dihedralGroupQuat_eq_map_complexToQuatGL, ← map_complexToQuatGL_complexImprimitiveGroupC,
    ← hU, Subgroup.map_map, Subgroup.map_map]
  congr 1
  apply MonoidHom.ext; intro x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]

/-- **Identity $D_4 = G(2, 1, 2)$**: The complexified dihedral group $D_4$ coincides on the nose
with both `complexImprimitiveGroupC 2 1` and the canonical `PaperLib` group
`ComplexReflectionGroup.dihedralG212 ℂ`. -/
theorem dihedralGroupComplex_four_eq_dihedralG212 :
    dihedralGroupComplex 4 = complexImprimitiveGroupC 2 1 ∧
    dihedralGroupComplex 4 =
      (ComplexReflectionGroup.dihedralG212 ℂ).map complexLinEquivToComplexGL := by
  have hcos4 : Real.cos (2 * Real.pi / ((4 : ℕ) : ℝ)) = 0 :=
    (cos_two_pi_div_eq_zero_iff (by norm_num)).mpr rfl
  have hsin4 : Real.sin (2 * Real.pi / ((4 : ℕ) : ℝ)) = 1 := by
    have h : 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
    rw [h, Real.sin_pi_div_two]
  have hR4 : (realToComplexGL (dihedralRot 4)).1 = mat2 0 (-1) 1 0 := by
    rw [val_realToComplexGL, val_dihedralRot, mat2_map, hcos4, hsin4]
    simp
  have hS : (realToComplexGL dihedralRefl).1 = mat2 1 0 0 (-1) := by
    simp [val_dihedralRefl]
  have hcoe_neg1 : ((-1 : unitary ℂ) : ℂ) = -1 := rfl
  have hw2 : rootOfUnityC 2 = -1 := by
    apply Subtype.ext
    rw [coe_rootOfUnityC, hcoe_neg1]
    have h : 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
    rw [h, Real.cos_pi, Real.sin_pi]
    apply Complex.ext <;> simp
  have hshift : complexLinEquivToComplexGL (ComplexReflectionGroup.shiftReflection ℂ) =
      swapReflC 1 := by
    apply Units.ext
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [LinearMap.toMatrix'_apply]
  have hmod : complexLinEquivToComplexGL (ComplexReflectionGroup.modReflection ℂ) =
      realToComplexGL dihedralRefl := by
    apply Units.ext
    refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [LinearMap.toMatrix'_apply, hS]
  have h1 : dihedralGroupComplex 4 =
      Subgroup.closure {swapReflC 1, realToComplexGL dihedralRefl} := by
    rw [dihedralGroupComplex_eq_closure]
    have hRS : realToComplexGL (dihedralRot 4) * realToComplexGL dihedralRefl = swapReflC 1 :=
      Units.ext (by rw [Units.val_mul, hR4, hS, mat2_mul, val_swapReflC]; simp)
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · have hs1 : swapReflC 1 ∈ Subgroup.closure {swapReflC 1, realToComplexGL dihedralRefl} :=
          Subgroup.subset_closure (by simp)
        have hs2 : realToComplexGL dihedralRefl ∈
            Subgroup.closure {swapReflC 1, realToComplexGL dihedralRefl} :=
          Subgroup.subset_closure (by simp)
        have hm := Subgroup.mul_mem _ hs1 hs2
        have hSS : realToComplexGL dihedralRefl * realToComplexGL dihedralRefl = 1 := by
          rw [← map_mul, dihedralRefl_mul_self, map_one]
        have heq : swapReflC 1 * realToComplexGL dihedralRefl =
            realToComplexGL (dihedralRot 4) := by
          rw [← hRS, mul_assoc, hSS, mul_one]
        rwa [heq] at hm
      · exact Subgroup.subset_closure (by simp)
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · rw [← hRS]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))
      · exact Subgroup.subset_closure (by simp)
  refine ⟨?_, ?_⟩
  · rw [h1, complexImprimitiveGroupC_def, hw2, pow_one]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · have hconj : swapReflC 1 * diagReflC (-1) * swapReflC 1 = realToComplexGL dihedralRefl :=
          Units.ext (by simp [Units.val_mul, val_swapReflC, val_diagReflC, hcoe_neg1, hS])
        rw [← hconj]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · have hconj : realToComplexGL dihedralRefl * swapReflC 1 * realToComplexGL dihedralRefl =
            swapReflC (-1) :=
          Units.ext (by simp [Units.val_mul, hS, val_swapReflC, hcoe_neg1])
        rw [← hconj]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
      · have hconj : swapReflC 1 * realToComplexGL dihedralRefl * swapReflC 1 =
            diagReflC (-1) :=
          Units.ext (by simp [Units.val_mul, hS, val_swapReflC, val_diagReflC, hcoe_neg1])
        rw [← hconj]
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
  · rw [h1, ComplexReflectionGroup.dihedralG212_def, MonoidHom.map_closure, Set.image_pair,
      hshift, hmod]

/-- **Isomorphism $G(2, 1, 2) \cong_{\mathbb{C}} G(4, 4, 2)$** (lines 776–780): Over $\mathbb{C}$,
the Shephard–Todd groups $G(2, 1, 2)$ and $G(4, 4, 2)$ are conjugate. -/
theorem areConjugate_G212_G442 :
    AreConjugate ℂ (complexImprimitiveGroupC 2 1) (complexImprimitiveGroupC 4 4) := by
  rw [← dihedralGroupComplex_four_eq_dihedralG212.1]
  exact areConjugate_dihedralGroupComplex_complexImprimitiveGroupC 4

end DihedralConjugacy

end Papers.arxiv_2601_17075
end
