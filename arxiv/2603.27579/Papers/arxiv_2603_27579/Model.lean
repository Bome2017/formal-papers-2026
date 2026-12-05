module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihao Tang, Hongjin He, "A Robust Low-Rank
   Prior Model for Structured Cartoon-Texture Image Decomposition with Heavy-Tailed Noise",
   arXiv:2603.27579 (v1), https://arxiv.org/abs/2603.27579. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_27579/README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixShrinkage
public import Papers.arxiv_2603_27579.HuberProximal

import Mathlib.Topology.Compactness.Compact

/-!
# The Robust Low-Rank Prior (RLRP) Model, Operators, and Existence of Minimizers

Formalizes the discrete image gradient and divergence operators, isotropic and anisotropic Total
Variation norms, and the Robust Low-Rank Prior (RLRP) variational model
(`\eqref{RLRP}`) with joint convexity and global minimizer existence from Sections 2 and 3.1 of
Tang and He (`arXiv:2603.27579v1`).

## Main declarations

- **Discrete gradient, adjoint, and Total Variation**: `GradField`,
  `gradInner`, `gradNormSq`, `gradX`, `gradY`, `gradLin`, `gradXAdj`, `gradYAdj`, `gradAdjLin`,
  `inner_gradLin_eq_inner_gradAdjLin`, `gradNormSq_gradLin_le_eight`, `isotropicNormField`,
  `tvIsotropic`, `anisotropicNormField`, `tvAnisotropic`, `convexOn_isotropicNormField`,
  `convexOn_tvIsotropic`.
- **RLRP objective & properties (`\eqref{RLRP}`)**: `rlrpObjective`, `rlrpObjective_nonneg`,
  `convexOn_rlrpObjective`, `exists_isMinOn_rlrpObjective_id`.

## Source correspondence

Corresponds to `RLRP_0329.tex` (`arXiv:2603.27579v1`):
- Section 2: `gradLin`, `gradAdjLin`, `isotropicNormField`, `tvIsotropic`.
- Section 3.1 (`\eqref{RLRP}`): `rlrpObjective`, `rlrpObjective_nonneg`, `convexOn_rlrpObjective`,
  `exists_isMinOn_rlrpObjective_id`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_27579

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Discrete Finite-Difference Gradient, Adjoint, and Total Variation -/

section DiscreteOperators

/-- A two-component discrete gradient field $(\nabla_x u, \nabla_y u)$ on an $m \times n$ grid. -/
abbrev GradField (m n : ℕ) :=
  Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ

/-- Frobenius inner product on two-component gradient fields `GradField m n`. -/
noncomputable def gradInner {m n : ℕ} (y z : GradField m n) : ℝ :=
  ⟪y.1, z.1⟫_ℝ + ⟪y.2, z.2⟫_ℝ

/-- Squared Frobenius norm `‖y‖² = ⟪y.1, y.1⟫ + ⟪y.2, y.2⟫` on `GradField m n`. -/
noncomputable def gradNormSq {m n : ℕ} (y : GradField m n) : ℝ :=
  gradInner y y

theorem gradInner_def {m n : ℕ} (y z : GradField m n) :
    gradInner y z = ⟪y.1, z.1⟫_ℝ + ⟪y.2, z.2⟫_ℝ := rfl

theorem gradNormSq_def {m n : ℕ} (y : GradField m n) :
    gradNormSq y = gradInner y y := rfl

theorem gradInner_symm {m n : ℕ} (y z : GradField m n) :
    gradInner y z = gradInner z y := by
  simp only [gradInner, real_inner_comm]

theorem gradNormSq_nonneg {m n : ℕ} (y : GradField m n) :
    0 ≤ gradNormSq y := by
  simp only [gradNormSq, gradInner, real_inner_self_eq_norm_sq]
  positivity

/-- Discrete forward difference in the vertical ($x$) direction with zero Neumann boundary. -/
def gradX {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ j - u i j else 0

/-- Discrete forward difference in the horizontal ($y$) direction with zero Neumann boundary. -/
def gradY {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ if h : j.1 + 1 < n then u i ⟨j.1 + 1, h⟩ - u i j else 0

theorem gradX_def {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) :
    gradX u = fun i j ↦ if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ j - u i j else 0 := rfl

theorem gradY_def {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) :
    gradY u = fun i j ↦ if h : j.1 + 1 < n then u i ⟨j.1 + 1, h⟩ - u i j else 0 := rfl

/-- Discrete first-order derivative operator $\nabla = (\nabla_x, \nabla_y)$. -/
def gradLin (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] GradField m n where
  toFun u := (gradX u, gradY u)
  map_add' u v := by
    ext i j <;> simp only [gradX, gradY, Matrix.add_apply, Prod.fst_add, Prod.snd_add] <;>
      split_ifs <;> ring
  map_smul' r u := by
    ext i j <;> simp only [gradX, gradY, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Prod.smul_fst, Prod.smul_snd] <;> split_ifs <;> ring

/-- Discrete backward divergence in the $x$ direction, adjoint to `gradX`. -/
def gradXAdj {m n : ℕ} (p : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦
    (if h : 0 < i.1 then p ⟨i.1 - 1, by omega⟩ j else 0) - (if i.1 + 1 < m then p i j else 0)

/-- Discrete backward divergence in the $y$ direction, adjoint to `gradY`. -/
def gradYAdj {m n : ℕ} (q : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦
    (if h : 0 < j.1 then q i ⟨j.1 - 1, by omega⟩ else 0) - (if j.1 + 1 < n then q i j else 0)

theorem gradXAdj_def {m n : ℕ} (p : Matrix (Fin m) (Fin n) ℝ) :
    gradXAdj p = fun i j ↦
      (if h : 0 < i.1 then p ⟨i.1 - 1, by omega⟩ j else 0) - (if i.1 + 1 < m then p i j else 0) :=
  rfl

theorem gradYAdj_def {m n : ℕ} (q : Matrix (Fin m) (Fin n) ℝ) :
    gradYAdj q = fun i j ↦
      (if h : 0 < j.1 then q i ⟨j.1 - 1, by omega⟩ else 0) - (if j.1 + 1 < n then q i j else 0) :=
  rfl

/-- Adjoint operator $\nabla^\top = (\nabla_x^\top, \nabla_y^\top)$ mapping `GradField m n` back to
$m \times n$ matrices. -/
def gradAdjLin (m n : ℕ) : GradField m n →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun y := gradXAdj y.1 + gradYAdj y.2
  map_add' y z := by
    ext i j
    simp only [gradXAdj, gradYAdj, Prod.fst_add, Prod.snd_add, Matrix.add_apply]
    split_ifs <;> ring
  map_smul' r y := by
    ext i j
    simp only [gradXAdj, gradYAdj, Prod.smul_fst, Prod.smul_snd, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma frobenius_inner_gradX_eq {m n : ℕ}
    (u p : Matrix (Fin m) (Fin n) ℝ) :
    ⟪gradX u, p⟫_ℝ = ⟪u, gradXAdj p⟫_ℝ := by
  simp only [Matrix.frobenius_inner_def, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [gradX, gradXAdj]
  have hsplit : ∑ i : Fin m, p i j * (if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ j - u i j else 0) =
      (∑ i : Fin m, if h : i.1 + 1 < m then p i j * u ⟨i.1 + 1, h⟩ j else 0) -
        ∑ i : Fin m, if i.1 + 1 < m then p i j * u i j else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hshift : (∑ i : Fin m, if h : i.1 + 1 < m then p i j * u ⟨i.1 + 1, h⟩ j else 0) =
      ∑ i : Fin m, if h : 0 < i.1 then p ⟨i.1 - 1, by omega⟩ j * u i j else 0 := by
    refine Finset.sum_bij_ne_zero (fun i _ hne ↦ ⟨i.1 + 1, by
      by_contra hge
      simp [hge] at hne⟩) ?_ ?_ ?_ ?_
    · intro i _ _; exact Finset.mem_univ _
    · intro i₁ _ _ i₂ _ _ heq
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro k _ hkne
      have hk0 : 0 < k.1 := by
        by_contra h0
        simp [h0] at hkne
      refine ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
      · intro h0
        have hlt : (k.1 - 1) + 1 < m := by omega
        simp only [hlt, ↓reduceDIte] at h0
        have hksub : (⟨(k.1 - 1) + 1, hlt⟩ : Fin m) = k := Fin.ext (by dsimp; omega)
        rw [hksub] at h0
        simp [hk0, h0] at hkne
      · exact Fin.ext (by dsimp; omega)
    · intro i _ hne
      have hlt : i.1 + 1 < m := by
        by_contra hge
        simp [hge] at hne
      have hpos : 0 < (⟨i.1 + 1, hlt⟩ : Fin m).1 := by dsimp; omega
      simp only [hlt, hpos, ↓reduceDIte]
      congr 2
  rw [hsplit, hshift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

private lemma frobenius_inner_gradY_eq {m n : ℕ}
    (u q : Matrix (Fin m) (Fin n) ℝ) :
    ⟪gradY u, q⟫_ℝ = ⟪u, gradYAdj q⟫_ℝ := by
  simp only [Matrix.frobenius_inner_def, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [gradY, gradYAdj]
  have hsplit : ∑ j : Fin n, q i j * (if h : j.1 + 1 < n then u i ⟨j.1 + 1, h⟩ - u i j else 0) =
      (∑ j : Fin n, if h : j.1 + 1 < n then q i j * u i ⟨j.1 + 1, h⟩ else 0) -
        ∑ j : Fin n, if j.1 + 1 < n then q i j * u i j else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hshift : (∑ j : Fin n, if h : j.1 + 1 < n then q i j * u i ⟨j.1 + 1, h⟩ else 0) =
      ∑ j : Fin n, if h : 0 < j.1 then q i ⟨j.1 - 1, by omega⟩ * u i j else 0 := by
    refine Finset.sum_bij_ne_zero (fun j _ hne ↦ ⟨j.1 + 1, by
      by_contra hge
      simp [hge] at hne⟩) ?_ ?_ ?_ ?_
    · intro j _ _; exact Finset.mem_univ _
    · intro j₁ _ _ j₂ _ _ heq
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro k _ hkne
      have hk0 : 0 < k.1 := by
        by_contra h0
        simp [h0] at hkne
      refine ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
      · intro h0
        have hlt : (k.1 - 1) + 1 < n := by omega
        simp only [hlt, ↓reduceDIte] at h0
        have hksub : (⟨(k.1 - 1) + 1, hlt⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rw [hksub] at h0
        simp [hk0, h0] at hkne
      · exact Fin.ext (by dsimp; omega)
    · intro j _ hne
      have hlt : j.1 + 1 < n := by
        by_contra hge
        simp [hge] at hne
      have hpos : 0 < (⟨j.1 + 1, hlt⟩ : Fin n).1 := by dsimp; omega
      simp only [hlt, hpos, ↓reduceDIte]
      congr 2
  rw [hsplit, hshift, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Exact discrete integration-by-parts adjoint identity (`\eqref{u_update}`,
`\eqref{primal_update-1}`): $\langle \nabla u, y \rangle = \langle u, \nabla^\top y \rangle$. -/
theorem inner_gradLin_eq_inner_gradAdjLin {m n : ℕ}
    (u : Matrix (Fin m) (Fin n) ℝ) (y : GradField m n) :
    gradInner (gradLin m n u) y = ⟪u, gradAdjLin m n y⟫_ℝ := by
  simp only [gradInner, gradLin, gradAdjLin, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right]
  rw [frobenius_inner_gradX_eq, frobenius_inner_gradY_eq]

private lemma sum_fin_shift_le {m : ℕ} (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i : Fin m, if h : i.1 + 1 < m then f ⟨i.1 + 1, h⟩ else 0) ≤ ∑ i : Fin m, f i := by
  cases m with
  | zero => simp
  | succ m' =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hcast :
        (∑ i : Fin m', if h : i.castSucc.1 + 1 < m' + 1 then f ⟨i.castSucc.1 + 1, h⟩ else 0) =
          ∑ i : Fin m', f i.succ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlt : i.castSucc.1 + 1 < m' + 1 := Nat.succ_lt_succ i.isLt
      simp only [hlt, ↓reduceDIte]
      rfl
    have hlast :
        (if h : (Fin.last m').1 + 1 < m' + 1 then f ⟨(Fin.last m').1 + 1, h⟩ else 0) = 0 := by
      simp
    rw [hcast, hlast, add_zero]
    linarith [hf 0]

/-- Squared Frobenius norm bound `‖∇u‖² ≤ 8 ‖u‖²` for the discrete gradient operator. -/
theorem gradNormSq_gradLin_le_eight {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) :
    gradNormSq (gradLin m n u) ≤ 8 * ‖u‖ ^ 2 := by
  have hnorm_u : ‖u‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, u i j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def]
    simp only [RCLike.inner_apply, conj_trivial, sq]
  have hnorm_gx : ‖gradX u‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def, hnorm_u, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, ← sq, gradX]
    have hsplit : ∑ i : Fin m, (if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ j - u i j else 0) ^ 2 ≤
        (∑ i : Fin m, 2 * u i j ^ 2) +
          ∑ i : Fin m, (if h : i.1 + 1 < m then 2 * u ⟨i.1 + 1, h⟩ j ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with h
      · nlinarith [sq_nonneg (u ⟨i.1 + 1, h⟩ j + u i j)]
      · nlinarith [sq_nonneg (u i j)]
    have hshift := sum_fin_shift_le (fun i : Fin m ↦ 2 * u i j ^ 2) (fun _ ↦ by positivity)
    calc ∑ i : Fin m, (if h : i.1 + 1 < m then u ⟨i.1 + 1, h⟩ j - u i j else 0) ^ 2
        ≤ (∑ i : Fin m, 2 * u i j ^ 2) + ∑ k : Fin m, 2 * u k j ^ 2 :=
          hsplit.trans (add_le_add_right hshift _)
      _ = 4 * ∑ i : Fin m, u i j ^ 2 := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_gy : ‖gradY u‖ ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_def, hnorm_u, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, ← sq, gradY]
    have hsplit : ∑ j : Fin n, (if h : j.1 + 1 < n then u i ⟨j.1 + 1, h⟩ - u i j else 0) ^ 2 ≤
        (∑ j : Fin n, 2 * u i j ^ 2) +
          ∑ j : Fin n, (if h : j.1 + 1 < n then 2 * u i ⟨j.1 + 1, h⟩ ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with h
      · nlinarith [sq_nonneg (u i ⟨j.1 + 1, h⟩ + u i j)]
      · nlinarith [sq_nonneg (u i j)]
    have hshift := sum_fin_shift_le (fun j : Fin n ↦ 2 * u i j ^ 2) (fun _ ↦ by positivity)
    calc ∑ j : Fin n, (if h : j.1 + 1 < n then u i ⟨j.1 + 1, h⟩ - u i j else 0) ^ 2
        ≤ (∑ j : Fin n, 2 * u i j ^ 2) + ∑ k : Fin n, 2 * u i k ^ 2 :=
          hsplit.trans (add_le_add_right hshift _)
      _ = 4 * ∑ j : Fin n, u i j ^ 2 := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [gradNormSq, gradInner, gradLin, LinearMap.coe_mk, AddHom.coe_mk,
    real_inner_self_eq_norm_sq]
  linarith

/-- Isotropic $\ell_{2,1}$ norm $\||y|\|_1 = \sum_{i,j} \sqrt{y_{1,ij}^2 + y_{2,ij}^2}$
(`\label{sec_pre}`, line 168). -/
noncomputable def isotropicNormField {m n : ℕ} (y : GradField m n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, Real.sqrt (y.1 i j ^ 2 + y.2 i j ^ 2)

theorem isotropicNormField_def {m n : ℕ} (y : GradField m n) :
    isotropicNormField y = ∑ i : Fin m, ∑ j : Fin n, Real.sqrt (y.1 i j ^ 2 + y.2 i j ^ 2) := rfl

/-- Isotropic Total Variation semi-norm $\||\nabla u|\|_1$ (`\label{sec_pre}`, line 168). -/
noncomputable def tvIsotropic {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  isotropicNormField (gradLin m n u)

theorem tvIsotropic_def {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) :
    tvIsotropic u = isotropicNormField (gradLin m n u) := rfl

/-- Separable anisotropic $\ell_1$ norm $\sum_{i,j} (|y_{1,ij}| + |y_{2,ij}|)$ on gradient
fields. -/
def anisotropicNormField {m n : ℕ} (y : GradField m n) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (|y.1 i j| + |y.2 i j|)

theorem anisotropicNormField_def {m n : ℕ} (y : GradField m n) :
    anisotropicNormField y = ∑ i : Fin m, ∑ j : Fin n, (|y.1 i j| + |y.2 i j|) := rfl

/-- Anisotropic Total Variation semi-norm on $m \times n$ images. -/
def tvAnisotropic {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  anisotropicNormField (gradLin m n u)

theorem tvAnisotropic_def {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) :
    tvAnisotropic u = anisotropicNormField (gradLin m n u) := rfl

theorem isotropicNormField_nonneg {m n : ℕ} (y : GradField m n) :
    0 ≤ isotropicNormField y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

theorem tvIsotropic_nonneg {m n : ℕ} (u : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ tvIsotropic u :=
  isotropicNormField_nonneg _

private lemma sqrt_sq_add_sq_triangle (a₁ a₂ b₁ b₂ : ℝ) :
    Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  have h1 : 0 ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := Real.sqrt_nonneg _
  rw [Real.sqrt_le_left (by positivity)]
  have hcs : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  have hprod_sq : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤
      (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact hcs
  have hprod : a₁ * b₁ + a₂ * b₂ ≤
      Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
    nlinarith [mul_nonneg h1 h2]
  calc (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2
      = (a₁ ^ 2 + a₂ ^ 2) + (b₁ ^ 2 + b₂ ^ 2) + 2 * (a₁ * b₁ + a₂ * b₂) := by ring
    _ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) ^ 2 + Real.sqrt (b₁ ^ 2 + b₂ ^ 2) ^ 2 +
          2 * (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        linarith
    _ = (Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2)) ^ 2 := by ring

/-- Convexity of the isotropic $\ell_{2,1}$ norm on `GradField m n`. -/
theorem convexOn_isotropicNormField (m n : ℕ) :
    ConvexOn ℝ (Set.univ : Set (GradField m n)) isotropicNormField := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [isotropicNormField, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc Real.sqrt ((a * x.1 i j + b * y.1 i j) ^ 2 + (a * x.2 i j + b * y.2 i j) ^ 2)
      ≤ Real.sqrt ((a * x.1 i j) ^ 2 + (a * x.2 i j) ^ 2) +
          Real.sqrt ((b * y.1 i j) ^ 2 + (b * y.2 i j) ^ 2) :=
        sqrt_sq_add_sq_triangle _ _ _ _
    _ = a * Real.sqrt (x.1 i j ^ 2 + x.2 i j ^ 2) +
          b * Real.sqrt (y.1 i j ^ 2 + y.2 i j ^ 2) := by
        have ha_sq : (a * x.1 i j) ^ 2 + (a * x.2 i j) ^ 2 =
            a ^ 2 * (x.1 i j ^ 2 + x.2 i j ^ 2) := by ring
        have hb_sq : (b * y.1 i j) ^ 2 + (b * y.2 i j) ^ 2 =
            b ^ 2 * (y.1 i j ^ 2 + y.2 i j ^ 2) := by ring
        rw [ha_sq, hb_sq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_mul (sq_nonneg b),
          Real.sqrt_sq ha, Real.sqrt_sq hb]

/-- Convexity of the isotropic Total Variation semi-norm `tvIsotropic`. -/
theorem convexOn_tvIsotropic (m n : ℕ) :
    ConvexOn ℝ (Set.univ : Set (Matrix (Fin m) (Fin n) ℝ)) tvIsotropic := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  unfold tvIsotropic
  rw [map_add, map_smul, map_smul]
  exact (convexOn_isotropicNormField m n).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

end DiscreteOperators

/-! ### 2. The Robust Low-Rank Prior (RLRP) Variational Model (`\eqref{RLRP}`) -/

section RLRPModel

/-- The Robust Low-Rank Prior (RLRP) objective (`\eqref{RLRP}`, line 224):
$J_{\mathrm{RLRP}}(u, v) = \tau \||\nabla u|\|_1 + \mu \|v\|_* + \rho_c(\Phi(u + v) - b_0)$. -/
noncomputable def rlrpObjective {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) (τ μ c : ℝ)
    (uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  τ * tvIsotropic uv.1 + μ * Matrix.nuclearNorm uv.2 + huberMatrix c (Φ (uv.1 + uv.2) - b₀)

theorem rlrpObjective_def {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) (τ μ c : ℝ)
    (uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) :
    rlrpObjective Φ b₀ τ μ c uv =
      τ * tvIsotropic uv.1 + μ * Matrix.nuclearNorm uv.2 + huberMatrix c (Φ (uv.1 + uv.2) - b₀) :=
  rfl

/-- Nonnegativity of the RLRP objective for $\tau \ge 0$, $\mu \ge 0$, and $c > 0$. -/
theorem rlrpObjective_nonneg {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) {τ μ c : ℝ} (hτ : 0 ≤ τ) (hμ : 0 ≤ μ) (hc : 0 < c)
    (uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ rlrpObjective Φ b₀ τ μ c uv := by
  unfold rlrpObjective
  have h1 : 0 ≤ τ * tvIsotropic uv.1 := mul_nonneg hτ (tvIsotropic_nonneg _)
  have h2 : 0 ≤ μ * Matrix.nuclearNorm uv.2 := mul_nonneg hμ (Matrix.nuclearNorm_nonneg _)
  have h3 : 0 ≤ huberMatrix c (Φ (uv.1 + uv.2) - b₀) := huberMatrix_nonneg hc.le _
  linarith

private lemma huberFn_support_le {c : ℝ} (hc : 0 < c) {w : ℝ} (hw : |w| ≤ c) (u : ℝ) :
    w * u - w ^ 2 / 2 ≤ huberFn c u := by
  have hconj := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
    (fun t : ℝ ↦ (huberFn c t : EReal)) u w
  rw [fenchelConjugate_huberFn hc, huberConj_of_abs_le hw] at hconj
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hconj
  linarith

private lemma huberFn_eq_clip_support {c : ℝ} (hc : 0 < c) (z : ℝ) :
    huberFn c z = clipScalar c z * z - (clipScalar c z) ^ 2 / 2 := by
  by_cases hz : |z| ≤ c
  · rw [huberFn_of_abs_le hc.ne' hz, clipScalar_eq_self_of_abs_le hz]
    ring
  · have hgt : c < |z| := lt_of_not_ge hz
    rw [huberFn_of_lt_abs hgt]
    rcases lt_or_ge z 0 with hz0 | hz0
    · have hlt : z < -c := by linarith [abs_of_neg hz0]
      rw [clipScalar_eq_of_lt_neg hc.le hlt, abs_of_neg hz0]
      ring
    · have hgt' : c < z := by linarith [abs_of_nonneg hz0]
      rw [clipScalar_eq_of_lt hc.le hgt', abs_of_nonneg hz0]

/-- Joint convexity of the entrywise matrix Huber loss `huberMatrix c` for `c > 0`. -/
theorem convexOn_huberMatrix {p q : ℕ} {c : ℝ} (hc : 0 < c) :
    ConvexOn ℝ (Set.univ : Set (Matrix (Fin p) (Fin q) ℝ)) (huberMatrix c) := by
  have hfn : ConvexOn ℝ (Set.univ : Set ℝ) (huberFn c) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    set w : ℝ := clipScalar c (a * x + b * y)
    have hw : |w| ≤ c := abs_clipScalar_le hc.le _
    have hx := mul_le_mul_of_nonneg_left (huberFn_support_le hc hw x) ha
    have hy := mul_le_mul_of_nonneg_left (huberFn_support_le hc hw y) hb
    have hz := huberFn_eq_clip_support hc (a * x + b * y)
    have hid : w * (a * x + b * y) - w ^ 2 / 2 =
        a * (w * x - w ^ 2 / 2) + b * (w * y - w ^ 2 / 2) := by
      calc w * (a * x + b * y) - w ^ 2 / 2
          = w * (a * x + b * y) - (a + b) * (w ^ 2 / 2) := by rw [hab, one_mul]
        _ = a * (w * x - w ^ 2 / 2) + b * (w * y - w ^ 2 / 2) := by ring
    dsimp [w] at hz hid hx hy
    linarith
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [huberMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [smul_eq_mul] using
    hfn.2 (Set.mem_univ (X i j)) (Set.mem_univ (Y i j)) ha hb hab

/-- Joint convexity of the RLRP objective (`\eqref{RLRP}`) in $(u, v)$ for $\tau, \mu \ge 0$
and $c > 0$. -/
theorem convexOn_rlrpObjective {m n p q : ℕ}
    (Φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ)
    (b₀ : Matrix (Fin p) (Fin q) ℝ) {τ μ c : ℝ} (hτ : 0 ≤ τ) (hμ : 0 ≤ μ) (hc : 0 < c) :
    ConvexOn ℝ Set.univ (rlrpObjective Φ b₀ τ μ c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  unfold rlrpObjective
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have htv : tvIsotropic (a • x.1 + b • y.1) ≤ a * tvIsotropic x.1 + b * tvIsotropic y.1 :=
    (convexOn_tvIsotropic m n).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hnn : Matrix.nuclearNorm (a • x.2 + b • y.2) ≤
      a * Matrix.nuclearNorm x.2 + b * Matrix.nuclearNorm y.2 :=
    Matrix.convexOn_nuclearNorm.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hlin : Φ ((a • x.1 + b • y.1) + (a • x.2 + b • y.2)) - b₀ =
      a • (Φ (x.1 + x.2) - b₀) + b • (Φ (y.1 + y.2) - b₀) := by
    have hsum : (a • x.1 + b • y.1) + (a • x.2 + b • y.2) =
        a • (x.1 + x.2) + b • (y.1 + y.2) := by
      rw [smul_add, smul_add]; abel
    rw [hsum, map_add, map_smul, map_smul]
    calc (a • Φ (x.1 + x.2) + b • Φ (y.1 + y.2)) - b₀
        = (a • Φ (x.1 + x.2) + b • Φ (y.1 + y.2)) - (a + b) • b₀ := by rw [hab, one_smul]
      _ = a • (Φ (x.1 + x.2) - b₀) + b • (Φ (y.1 + y.2) - b₀) := by
          rw [add_smul, smul_sub, smul_sub]; abel
  have hhub : huberMatrix c (Φ ((a • x.1 + b • y.1) + (a • x.2 + b • y.2)) - b₀) ≤
      a * huberMatrix c (Φ (x.1 + x.2) - b₀) + b * huberMatrix c (Φ (y.1 + y.2) - b₀) := by
    rw [hlin]
    exact (convexOn_huberMatrix hc).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have h1 := mul_le_mul_of_nonneg_left htv hτ
  have h2 := mul_le_mul_of_nonneg_left hnn hμ
  linarith

private lemma huberMatrix_ge_frobenius {m n : ℕ} {c : ℝ} (hc : 0 < c)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    c * ‖W‖ - (m * n : ℝ) * (c ^ 2 / 2) ≤ huberMatrix c W := by
  have hpt : ∀ w : ℝ, c * |w| - c ^ 2 / 2 ≤ huberFn c w := fun w ↦ by
    by_cases hw : |w| ≤ c
    · rw [huberFn_of_abs_le hc.ne' hw]
      have hsq : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
      nlinarith [sq_nonneg (|w| - c)]
    · rw [huberFn_of_lt_abs (lt_of_not_ge hw)]
  have hsum_pt : c * (∑ i : Fin m, ∑ j : Fin n, |W i j|) - (m * n : ℝ) * (c ^ 2 / 2) ≤
      huberMatrix c W := by
    rw [huberMatrix_def]
    have hcard : ∑ i : Fin m, ∑ j : Fin n, (c ^ 2 / 2) = (m * n : ℝ) * (c ^ 2 / 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    calc c * (∑ i : Fin m, ∑ j : Fin n, |W i j|) - (m * n : ℝ) * (c ^ 2 / 2)
        = ∑ i : Fin m, ∑ j : Fin n, (c * |W i j| - c ^ 2 / 2) := by
          rw [Finset.mul_sum, ← hcard, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, huberFn c (W i j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt (W i j)
  have hnorm_le_l1 : ‖W‖ ≤ ∑ i : Fin m, ∑ j : Fin n, |W i j| := by
    have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, |W i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [← sq_le_sq₀ (norm_nonneg _) hnonneg, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_inner_def]
    have hsq : ∀ t : ℝ, t * t = |t| ^ 2 := fun t ↦ by rw [← sq, sq_abs]
    simp only [RCLike.inner_apply, conj_trivial, hsq]
    let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
    have hsq1 : ∑ i : Fin m, ∑ j : Fin n, |W i j| ^ 2 =
        ∑ k : Fin (m * n), |W (e.symm k).1 (e.symm k).2| ^ 2 := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e _ _ fun x ↦ by simp
    have hsq2 : ∑ i : Fin m, ∑ j : Fin n, |W i j| =
        ∑ k : Fin (m * n), |W (e.symm k).1 (e.symm k).2| := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv e _ _ fun x ↦ by simp
    rw [hsq1, hsq2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith

private lemma continuous_sum_fin {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : α ↦ (0 : ℝ)))
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

/-- Existence of a global minimizer for the RLRP model (`\eqref{RLRP}`) in the pure decomposition
case $\Phi = I$ whenever $\tau \ge 0$, $\mu > 0$, and $c > 0$. -/
theorem exists_isMinOn_rlrpObjective_id {m n : ℕ}
    (b₀ : Matrix (Fin m) (Fin n) ℝ) {τ μ c : ℝ} (hτ : 0 ≤ τ) (hμ : 0 < μ) (hc : 0 < c) :
    ∃ uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ,
      IsMinOn (rlrpObjective LinearMap.id b₀ τ μ c) Set.univ uv := by
  let J := rlrpObjective LinearMap.id b₀ τ μ c
  set J0 : ℝ := J (0, 0)
  set Rv : ℝ := J0 / μ + 1
  set Ru : ℝ := (J0 + (m * n : ℝ) * (c ^ 2 / 2)) / c + Rv + ‖b₀‖ + 1
  set R : ℝ := max Ru Rv + 1
  have hR_pos : 0 < R := by
    have hRv_pos : 0 < Rv := by
      have : 0 ≤ J0 := rlrpObjective_nonneg LinearMap.id b₀ hτ hμ.le hc (0, 0)
      positivity
    linarith [le_max_right Ru Rv]
  have hcont : Continuous J := by
    have hJ_eq : J = fun uv ↦
        τ * ∑ i : Fin m, ∑ j : Fin n,
            Real.sqrt ((gradLin m n uv.1).1 i j ^ 2 + (gradLin m n uv.1).2 i j ^ 2) +
          μ * Matrix.nuclearNorm uv.2 +
          ∑ i : Fin m, ∑ j : Fin n, huberFn c ((uv.1 + uv.2 - b₀) i j) := by
      funext uv
      simp [J, rlrpObjective_def, tvIsotropic_def, isotropicNormField_def, huberMatrix_def]
    rw [hJ_eq]
    refine ((continuous_const.mul ?_).add
      (continuous_const.mul (Matrix.continuous_nuclearNorm.comp continuous_snd))).add ?_
    · refine continuous_sum_fin _ _ fun i _ ↦ continuous_sum_fin _ _ fun j _ ↦ ?_
      have hg : Continuous (gradLin m n) := LinearMap.continuous_of_finiteDimensional _
      have h1 : Continuous fun uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
          ((gradLin m n uv.1).1 i j) ^ 2 :=
        ((continuous_apply j).comp ((continuous_apply i).comp
          (continuous_fst.comp (hg.comp continuous_fst)))).pow 2
      have h2 : Continuous fun uv : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
          ((gradLin m n uv.1).2 i j) ^ 2 :=
        ((continuous_apply j).comp ((continuous_apply i).comp
          (continuous_snd.comp (hg.comp continuous_fst)))).pow 2
      exact (h1.add h2).sqrt
    · refine continuous_sum_fin _ _ fun i _ ↦ continuous_sum_fin _ _ fun j _ ↦ ?_
      have hhub_eq : huberFn c = fun x ↦ if |x| ≤ c then x ^ 2 / 2 else c * |x| - c ^ 2 / 2 := by
        ext x
        by_cases hx : |x| ≤ c
        · simp [hx, huberFn_of_abs_le hc.ne' hx]
        · simp [hx, huberFn_of_lt_abs (lt_of_not_ge hx)]
      have hhub_c : Continuous (huberFn c) := by
        rw [hhub_eq]
        refine Continuous.if_le ((continuous_pow 2).div_const 2)
          ((continuous_const.mul continuous_abs).sub continuous_const)
          continuous_abs continuous_const fun x hxc ↦ ?_
        have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        rw [hsq, hxc]
        ring
      refine hhub_c.comp ?_
      exact (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_fst.add continuous_snd).sub continuous_const))
  let B := Metric.closedBall (0 : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) R
  obtain ⟨uv₀, huv₀_mem, huv₀_min⟩ :=
    (isCompact_closedBall
      (0 : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) R).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hR_pos.le) hcont.continuousOn
  refine ⟨uv₀, isMinOn_univ_iff.mpr fun uv ↦ ?_⟩
  by_cases huv_in : uv ∈ B
  · exact huv₀_min huv_in
  · have h0_in : (0 : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) ∈ B :=
      Metric.mem_closedBall_self hR_pos.le
    have hmin_le_J0 : J uv₀ ≤ J0 := huv₀_min h0_in
    have hgt_R : R < ‖uv‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at huv_in
      exact huv_in
    have hv_bound : J uv ≤ J0 → ‖uv.2‖ ≤ Rv := fun hle ↦ by
      have h1 : μ * ‖uv.2‖ ≤ J uv := by
        have hnn := Matrix.frobenius_norm_le_nuclearNorm uv.2
        have htv : 0 ≤ τ * tvIsotropic uv.1 := mul_nonneg hτ (tvIsotropic_nonneg _)
        have hhub : 0 ≤ huberMatrix c (uv.1 + uv.2 - b₀) := huberMatrix_nonneg hc.le _
        have hmul := mul_le_mul_of_nonneg_left hnn hμ.le
        dsimp [J, rlrpObjective]
        linarith
      have hdiv : ‖uv.2‖ ≤ J0 / μ := (le_div_iff₀' hμ).mpr (by linarith)
      linarith
    have hu_bound : J uv ≤ J0 → ‖uv.1‖ ≤ Ru := fun hle ↦ by
      have hv := hv_bound hle
      have h1 : c * ‖uv.1 + uv.2 - b₀‖ - (m * n : ℝ) * (c ^ 2 / 2) ≤ J uv := by
        have hhub := huberMatrix_ge_frobenius hc (uv.1 + uv.2 - b₀)
        have htv : 0 ≤ τ * tvIsotropic uv.1 := mul_nonneg hτ (tvIsotropic_nonneg _)
        have hnn : 0 ≤ μ * Matrix.nuclearNorm uv.2 :=
          mul_nonneg hμ.le (Matrix.nuclearNorm_nonneg _)
        dsimp [J, rlrpObjective]
        linarith
      have hdiv : ‖uv.1 + uv.2 - b₀‖ ≤ (J0 + (m * n : ℝ) * (c ^ 2 / 2)) / c :=
        (le_div_iff₀' hc).mpr (by linarith)
      have htri : ‖uv.1‖ ≤ ‖uv.1 + uv.2 - b₀‖ + ‖uv.2‖ + ‖b₀‖ := by
        calc ‖uv.1‖ = ‖(uv.1 + uv.2 - b₀) - uv.2 + b₀‖ := by congr 1; abel
          _ ≤ ‖(uv.1 + uv.2 - b₀) - uv.2‖ + ‖b₀‖ := norm_add_le _ _
          _ ≤ ‖uv.1 + uv.2 - b₀‖ + ‖uv.2‖ + ‖b₀‖ := by
              linarith [norm_sub_le (uv.1 + uv.2 - b₀) uv.2]
      linarith
    by_contra hlt
    push Not at hlt
    have hle : J uv ≤ J0 := le_trans hlt.le hmin_le_J0
    have hprod_norm : ‖uv‖ = max ‖uv.1‖ ‖uv.2‖ := rfl
    have hle_R : ‖uv‖ ≤ R := by
      rw [hprod_norm]
      have hmax : max ‖uv.1‖ ‖uv.2‖ ≤ max Ru Rv := max_le_max (hu_bound hle) (hv_bound hle)
      linarith
    linarith

end RLRPModel

end Papers.arxiv_2603_27579
